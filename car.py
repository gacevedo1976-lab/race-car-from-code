"""MIXAR VANTA 63: a race car built entirely by this one script.

Paste and run (Blender 5.0 or newer):
  1. File > New > General.  The script empties the file it runs in.
  2. Scripting tab > Text > New, paste this whole file, press Run Script (Alt+P).
  3. The car appears in a studio, seen through the hero camera.  F12 renders it.

Command line (renders every still, saves car.blend and car.glb to ./out):
  blender -b -t 4 --python car.py -- --out out
  Put Poly Haven's studio_small_09.hdr and mall_parking_lot.hdr (CC0) in ./hdri
  for the original lighting; without them Blender's own studio light is used.

Coordinates in metres: longitudinal stations increase towards the nose.
The seven vehicle collections can be exported independently of the photo studio.
"""
import argparse
import base64
import bisect
import colorsys
import json
import math
import struct
import sys
import time
import traceback
from tempfile import TemporaryDirectory
import zlib
from functools import lru_cache, wraps
from math import sin, cos, pi, sqrt
from pathlib import Path

import bpy
import numpy as np
from mathutils import Vector
from mathutils.geometry import tessellate_polygon

# Livery when pasted into Blender: 'works', 'blanc', 'volt' or 'ember' (the command line uses --livery).
PASTE_LIVERY = 'works'

FRONT, REAR = 1.35, -1.60
RADIUS = .355
TRACK = (1.700, 1.660)
TREAD = (.310, .340)
SPAN = 1.94  # outside faces of the two endplates
WING_TOP = 1.280
# Side elevation of the blueprint at 1536x1024: overall x=24..960,
# axle centres 264,855; roof rises past (320,175),(390,139),(475,123).
# Top plan centreline v=704; fender v=509, door v=520. Re-anchor the
# axle stations to the printed wheelbase, and heights to the specified tyre.
# y, centre-deck z, fender root |x|, valley z, shoulder |x|, fender peak, wing-side edge z
SECTIONS = [
 (-2.33,.585,.544,.555,.901,.609,.520),(-2.18,.648,.555,.604,.954,.707,.561),
 (-1.98,.695,.550,.643,.982,.811,.636),(-1.79,.715,.543,.666,.997,.858,.723),
 (-1.60,.726,.547,.673,1.0,.865,.770),(-1.40,.719,.553,.652,.997,.830,.730),
 (-1.19,.701,.568,.630,.985,.750,.645),(-.96,.680,.569,.614,.968,.684,.592),
 (-.69,.650,.549,.606,.948,.654,.575),(-.39,.645,.546,.599,.944,.648,.564),
 (-.10,.647,.555,.601,.946,.639,.548),(.23,.645,.569,.595,.950,.635,.549),
 (.57,.635,.580,.585,.960,.620,.538),(.84,.618,.601,.573,.980,.645,.568),
 (1.04,.595,.575,.560,.991,.748,.660),(1.21,.568,.559,.548,.999,.832,.742),
 (1.35,.549,.548,.535,1.0,.857,.768),(1.51,.529,.545,.522,1.0,.853,.752),
 (1.68,.507,.549,.494,.998,.831,.680),(1.84,.486,.553,.465,.993,.773,.621),
 (2.00,.465,.554,.445,.986,.696,.554),(2.15,.440,.553,.422,.966,.582,.482),
 (2.32,.411,.548,.411,.927,.458,.447)]
# Cockpit section at y: half width at coaming, belt height, crown height.
CABIN = [
 (-1.73,.13,.715,.758),(-1.48,.293,.708,.812),(-1.17,.396,.674,.878),
 (-.87,.465,.638,.936),(-.65,.499,.622,.979),(-.46,.516,.626,1.026),
 (-.24,.527,.629,1.064),(-.04,.530,.629,1.080),(.15,.525,.630,1.075),
 (.34,.509,.628,1.058),(.54,.478,.621,1.018),(.72,.433,.616,.955),
 (.88,.372,.611,.879),(1.01,.290,.606,.784),(1.105,.175,.601,.686),
 (1.15,.015,.601,.604)]
# Normalized distance across fender -> fraction of valley-to-crown rise.
FENDER_CURVE = [(0,0),(.09,.13),(.21,.56),(.34,.86),(.47,.97),
                (.60,1),(.73,.98),(.84,.91),(.92,.72),(1,.0)]
GROUPS = ('Body','Aero','Glass','Lights','Wheels','Interior','Livery')
COL, MAT, FAILURES = {}, {}, []
LEFT_OPEN = []
CAMERAS = {}
MESH_CACHE = {}
REAR_GROUPS = set()
TAU = 2*pi
# The diagonal swatch has eight warp/weft cycles per UV axis.
WEAVE_REPEATS = 1 / (.003 * 8 * sqrt(2))
PARKING_ROTATION = 166.0  # Mapping node rotation about +Z, in degrees
PAPER_LIGHT = (.66, .675, .69, 1)

# Pigment, vinyl, lamp and decal colours are linear sRGB.
CHALK=(.863,.880,.888)
INK_BLACK=(.007,.009,.012)
MIDNIGHT=(.008,.016,.060)
CRIMSON=(.55,.02,.03)
LIME=(.70,.90,.02)
COPPER=(.66,.245,.093)
HOT_ORANGE=(1.,.155,.012)
LIVERIES = {
    'works': dict(finish='Prepreg • satin graphite', base=(.0159,.0163,.0167),
                  metal=0., rough=.30, coat=1., coat_rough=.06,
                  primary=(1.,.22,.02), secondary=(0.,.55,.62), pin=(1.,.22,.02),
                  trim=(0.,.55,.62), blade=(.81,.91,1.),
                  team=CHALK, sponsor=CHALK, roundel=CHALK, number=INK_BLACK),
    'blanc': dict(finish='Pearl white gloss', base=(.82,.805,.79),
                  metal=.10, rough=.19, coat=1., coat_rough=.04,
                  primary=CRIMSON, secondary=INK_BLACK, pin=CRIMSON,
                  trim=CRIMSON, blade=(1.,.88,.81),
                  team=INK_BLACK, sponsor=INK_BLACK, roundel=INK_BLACK, number=CHALK),
    'volt': dict(finish='Midnight blue metallic', base=MIDNIGHT,
                 metal=.70, rough=.245, coat=1., coat_rough=.03,
                 primary=LIME, secondary=(.46,.70,.012), pin=LIME,
                 trim=LIME, blade=(.80,1.,.56),
                 team=CHALK, sponsor=CHALK, roundel=CHALK, number=MIDNIGHT),
    'ember': dict(finish='Satin black', base=(.012,.012,.013),
                  metal=.12, rough=.43, coat=.65, coat_rough=.25,
                  primary=HOT_ORANGE, secondary=(.45,.009,.026), pin=COPPER,
                  trim=HOT_ORANGE, blade=(1.,.63,.39),
                  team=CHALK, sponsor=CHALK, roundel=COPPER, number=INK_BLACK),
}
LIVERY=LIVERIES['works']
TURN_FRAMES=480
BAND='Ember / flank fade'
TRIM='Rear trim vinyl'
PIN='Character line vinyl'

def woven_keys():
    return (CARBON,PAINT) if LIVERY is LIVERIES['works'] else (CARBON,)

def outer_finish():
    return CARBON if LIVERY is LIVERIES['works'] else PAINT

def print_liveries(selected):
    print('Livery | finish | base (linear) | coat weight / roughness | primary | secondary | pinstripe',flush=True)
    for name,look in LIVERIES.items():
        print(f"{'*' if name==selected else ' '} {name} | {look['finish']} | {look['base']} | "
              f"{look['coat']} / {look['coat_rough']} | {look['primary']} | {look['secondary']} | {look['pin']}",flush=True)

def opt(label, fn, *args, **kwargs):
    try:
        return fn(*args,**kwargs)
    except Exception as exc:
        FAILURES.append((label, str(exc)))
        print(f'[detail failed] {label}: {exc}', flush=True)
        traceback.print_exc()
        return None

def optional_feature(fn):
    @wraps(fn)
    def guarded(name,*args,**kwargs):
        return opt(f'{fn.__name__} / {name}',fn,name,*args,**kwargs)
    return guarded

def rear_group(label, fn, *args, **kwargs):
    # Keep the seven export collections. Tag actual objects, including linked hardware.
    REAR_GROUPS.add(label)
    before=set(bpy.data.objects.keys())
    result=opt(label,fn,*args,**kwargs)
    for name in set(bpy.data.objects.keys())-before:
        ob=bpy.data.objects[name]
        if 'rear_part' not in ob:
            ob['rear_part']=label
    return result

def lerp(a,b,t): return a+(b-a)*t
def clamp(x): return max(0.,min(1.,x))
def uniform(n): return [i/n for i in range(n+1)]
def mix3(a,b,t): return tuple(lerp(x,y,t) for x,y in zip(a,b))
def ramp(x): return x*x*(3-2*x)

@lru_cache(maxsize=256000)
def profile(key, x):
    """Shape-preserving cubic Hermite interpolation; flat at local extrema."""
    table = {'body':SECTIONS,'cab':CABIN,'fender':FENDER_CURVE}[key]
    if x<=table[0][0]: return table[0][1:]
    if x>=table[-1][0]: return table[-1][1:]
    i=bisect.bisect_right([r[0] for r in table],x)-1
    a,b=table[i:i+2]; h=b[0]-a[0]; t=(x-a[0])/h
    def slope(k,j):
        if k==0: return (table[1][j]-table[0][j])/(table[1][0]-table[0][0])
        if k==len(table)-1: return (table[k][j]-table[k-1][j])/(table[k][0]-table[k-1][0])
        p,q,r=table[k-1:k+2]
        d=(q[j]-p[j])/(q[0]-p[0]); e=(r[j]-q[j])/(r[0]-q[0])
        return 2*d*e/(d+e) if d*e>0 else 0.
    return tuple(lerp(a[j],b[j],ramp(t))+h*t*(1-t)*((1-t)*slope(i,j)-t*slope(i+1,j)) for j in range(1,len(a)))

# Run from Blender's Text Editor (no "--" arguments): build in the open file,
# with no files read or written.
PASTE = '--' not in sys.argv

def clear_file():
    """Empty the open file the way a factory reset would, keeping the window."""
    sc=bpy.context.scene
    for s in list(bpy.data.scenes):
        if s!=sc:bpy.data.scenes.remove(s)
    for data in (bpy.data.objects,bpy.data.collections,bpy.data.meshes,bpy.data.curves,
                 bpy.data.materials,bpy.data.cameras,bpy.data.lights,bpy.data.worlds,
                 bpy.data.node_groups,bpy.data.textures,bpy.data.images):
        for item in list(data):
            try:data.remove(item)
            except Exception:pass

def initialize():
    if PASTE:clear_file()
    else:bpy.ops.wm.read_factory_settings(use_empty=True)
    for name in GROUPS+('Studio','Parking','Cameras'):
        c=bpy.data.collections.new(name)
        bpy.context.scene.collection.children.link(c); COL[name]=c
    bpy.context.scene.unit_settings.system='METRIC'

def set_input(node, name, value=None, *, source=None):
    """Set a constant or connect a socket across Principled shader versions."""
    if name in node.inputs:
        socket = node.inputs[name]
        if source is None:
            socket.default_value = value
        else:
            node.id_data.links.new(source, socket)
        return True
    print(f'[socket skipped] {node.id_data.name} / {node.name} / {name}', flush=True)
    return False

def mat(name, rgb, metal=0., rough=.4, coat=0., emit=0., trans=0., alpha=1.):
    m=bpy.data.materials.new(name); m.use_nodes=True
    m.diffuse_color=(*rgb,alpha)
    p=m.node_tree.nodes.get('Principled BSDF')
    for n,val in [('Base Color',(*rgb,1)),('Metallic',metal),('Roughness',rough),
                  ('Coat Weight',coat),('Transmission Weight',trans),('Alpha',alpha)]:
        set_input(p,n,val)
    if emit:
        set_input(p,'Emission Color',(*rgb,1))
        set_input(p,'Emission Strength',emit)
    MAT[name]=m
    return m

def finish_materials():
    paint=mat(PAINT,LIVERY['base'],LIVERY['metal'],LIVERY['rough'],LIVERY['coat'])
    carbon=mat(CARBON,(.0181,.0190,.0198),0,.31,1.0)
    for substrate,roughness in ((paint,LIVERY['coat_rough']),(carbon,.07)):
        bs=substrate.node_tree.nodes.get('Principled BSDF')
        set_input(bs,'Coat Roughness',roughness)
        set_input(bs,'Coat IOR',1.46)
        set_input(bs,'IOR',1.44)
    mat('Black anodise',(.017,.020,.023),.68,.32)
    mat('Duct black',(.0025,.0030,.0037),.04,.64)
    mat('Slick compound',(.009,.010,.012),.02,.47)
    mat('Scrubbed tread',(.014,.015,.016),0,.58)
    mat('Hot rolled steel',(.19,.21,.23),.87,.29)
    mat('Machined titanium',(.44,.47,.49),.88,.23)
    mat('Ceramic rotor',(.085,.081,.076),.54,.54)
    mat('Safety vermilion',(.56,.012,.012),.26,.28)
    for name,colour in [(PRIMARY,LIVERY['primary']),(SECONDARY,LIVERY['secondary']),
                        (TRIM,LIVERY['trim']),(PIN,LIVERY['pin'])]:
        vinyl=mat(name,colour,0,.25,.22)
        if LIVERY is not LIVERIES['works'] and name in (PRIMARY,SECONDARY):
            role='primary' if name==PRIMARY else 'secondary'
            vinyl.name=f"{LIVERY['finish']} / {role} vinyl"
        bs=vinyl.node_tree.nodes.get('Principled BSDF')
        set_input(bs,'Coat Roughness',.12)
        set_input(bs,'Coat IOR',1.5)
    mat('Warm white',(.88,.91,.94),.09,.32)
    mat('Headlamp phosphor',(.81,.91,1.),.02,.22,.10,5.2)
    mat('Light blade phosphor',LIVERY['blade'],.02,.22,.10,5.2)
    mat('Tail phosphor',(1,.0009,.003),.1,.20,.24,6.)
    opt('rear arm emitter',mat,'Arm phosphor',(.88,.004,.002),0,.33,0,3.45)
    opt('rear arm lens',mat,'Smoked red lens',(.40,.014,.009),0,.19,.02,trans=.96)
    mat('Lamp cover / clear',(.96,.982,1),0,.09,.08,trans=1.)
    for name,colour in [(GLASS,(.12,.13,.14)),(INNER_GLASS,(.96,.97,.98))]:
        glass=mat(name,colour,0,0,0,trans=1.)
        set_input(glass.node_tree.nodes.get('Principled BSDF'),'IOR',1.50)
    mat('Optical black',(.012,.021,.032),.40,.17,.55)
    mat('Mirror',(.66,.72,.78),1.,.08)
    mat('Harness textile',(.032,.033,.038),0.,.87)
    mat('Suede',(.012,.014,.018),0.,.90)
    mat('Amber',(.96,.62,.018),.20,.34)
    mat('Badge blue',(.018,.064,.21),.2,.34)
    mat('LCD',(.021,.112,.165),.28,.25,.3,.65)
    mat('Signal green',(.02,.79,.13),.12,.28,.1,2.)
    mat('Floor',(.38,.39,.40),0,.64)
    mat('Recovery webbing',(.72,.008,.013),0,.76)
    mat('Cast magnesium',(.18,.158,.125),.61,.50)
    opt('carbon laminate end grain',mat,'Cut carbon plies',(.048,.051,.055),.04,.43,.24)
    opt('transaxle finish',mat,'Graphite magnesium',(.046,.043,.039),.42,.61)
    opt('exhaust ceramic finish',mat,'Black exhaust ceramic',(.036,.038,.041),.30,.30,.20)
    opt('cyclorama background falloff',floor_finish)
    opt('packed carbon twill finish',woven_finish)
    if LIVERY is LIVERIES['blanc']:
        pearl=paint.node_tree.nodes['Principled BSDF']
        set_input(pearl,'Sheen Weight',.12)
        set_input(pearl,'Thin Film Thickness',195.)
    elif LIVERY is LIVERIES['volt']:
        opt('metallic flake clearcoat substrate',metallic_flakes,paint)
    elif LIVERY is LIVERIES['ember']:
        # Keep a valid satin fallback if optional artwork cannot be packed.
        MAT[BAND]=paint.copy()
        MAT[BAND].name=BAND
        opt('packed flank fade and copper edge',ember_fade,MAT[BAND])
    for compound in (RUBBER,'Scrubbed tread'):
        opt(compound+' microtexture',rubber_finish,compound)
    opt('rear wheelhouse finishes',rear_wheelhouse_finishes)

def rear_wheelhouse_finishes():
    mat('Inner shoulder rubber',(.026,.027,.028),0,.54)
    rubber_finish('Inner shoulder rubber')
    liner=mat('Graphite arch liner',(.024,.026,.028),0,.56)
    nt=liner.node_tree
    tex=nt.nodes.new('ShaderNodeTexNoise')
    tex.inputs['Scale'].default_value=95
    coords=nt.nodes.new('ShaderNodeTexCoord')
    nt.links.new(coords.outputs['Object'],tex.inputs['Vector'])
    rough=nt.nodes.new('ShaderNodeMapRange')
    rough.inputs['To Min'].default_value=.44
    rough.inputs['To Max'].default_value=.68
    nt.links.new(tex.outputs['Fac'],rough.inputs['Value'])
    set_input(nt.nodes['Principled BSDF'],'Roughness',source=rough.outputs['Result'])

def floor_finish():
    # Lift the distant paper only along camera rays. The softboxes still
    # determine the contact shadow and the reflections in the clearcoat.
    nt=MAT['Floor'].node_tree; ground=nt.nodes.get('Principled BSDF')
    geo=nt.nodes.new('ShaderNodeNewGeometry'); dist=nt.nodes.new('ShaderNodeVectorMath')
    dist.operation='LENGTH';nt.links.new(geo.outputs['Position'],dist.inputs[0])
    fade=nt.nodes.new('ShaderNodeMapRange')
    for n,val in [('From Min',2.8),('From Max',15.),('To Min',.0),('To Max',1.)]:
        fade.inputs[n].default_value=val
    nt.links.new(dist.outputs['Value'],fade.inputs['Value'])
    rays=nt.nodes.new('ShaderNodeLightPath')
    camera_fade=nt.nodes.new('ShaderNodeMath');camera_fade.operation='MULTIPLY'
    nt.links.new(fade.outputs['Result'],camera_fade.inputs[0])
    nt.links.new(rays.outputs['Is Camera Ray'],camera_fade.inputs[1])
    paper=nt.nodes.new('ShaderNodeEmission');paper.inputs['Color'].default_value=PAPER_LIGHT
    blend=nt.nodes.new('ShaderNodeMixShader')
    nt.links.new(camera_fade.outputs[0],blend.inputs[0])
    nt.links.new(ground.outputs[0],blend.inputs[1]);nt.links.new(paper.outputs[0],blend.inputs[2])
    nt.links.new(blend.outputs[0],nt.nodes.get('Material Output').inputs['Surface'])

@lru_cache(maxsize=1)
def twill_swatch():
    # Physical UVs (metres) drive a packed, tileable photograph-like swatch.
    # Over-two / under-two diagonal crossings alternate warp and weft.
    N=512
    y,x=(np.mgrid[:N,:N].astype(np.float32)+.5)/N
    s=8*(x+y); t=8*(x-y)
    a=s%1; b=t%1
    warp=((np.floor(s)-np.floor(t))%4)<2
    bundle=np.where(warp,a,b)
    # A tow rises once over its two-cell float, then dives below the crossing.
    phase=np.where(warp, (np.floor(s)-np.floor(t)-b+1)%4, (np.floor(s)-np.floor(t)+a-2)%4)
    h=(np.sin(pi*bundle)**.58)*(.60+.40*np.sin(pi*.5*phase))
    # Tileable value noise with eight samples across a tow and one per
    # two cells lengthwise. Swap both axes at each twill crossing.
    rng=np.random.default_rng(63)
    def fibres(across,along):
        lattice=rng.random((64,4))
        i,j=np.floor(across*8).astype(int),np.floor(along*.5).astype(int)
        u,v=ramp(across*8-i),ramp(along*.5-j)
        return lerp(lerp(lattice[i%64,j%4],lattice[(i+1)%64,j%4],u),
                    lerp(lattice[i%64,(j+1)%4],lattice[(i+1)%64,(j+1)%4],u),v)
    grain=np.where(warp,fibres(s,t),fibres(t,s))
    relief=h*(.78+.22*grain)
    tone=np.where(warp,1.125,.90)*(.54+.70*h)*(.80+.40*grain)
    return tone,warp,relief

def twill_colour(key,tone):
    # Limit the full tow-to-tow swing to 15 percent of the pigment mean.
    weight=(tone-tone.min())/np.ptp(tone)-.5
    linear=np.asarray(MAT[key].diffuse_color[:3])*(1+.15*weight[...,None])
    # Byte images store sRGB code values. Both packed render and delivery
    # images get the same single encoding from the linear pigment colour.
    srgb=1.055*linear**(1/2.4)-.055
    return np.dstack((srgb,np.ones(tone.shape)))

def twill_roughness(key):
    return (.294,.306) if key==CARBON else (.296,.304)

def woven_finish():
    tone,warp,relief=twill_swatch()
    tow_map=make_image('Prepreg / relief and tow direction',
                       np.stack((relief,warp,np.zeros_like(relief),np.ones_like(relief)),axis=-1))
    for key in woven_keys():
        im=make_image(key+' / weave tile',twill_colour(key,tone),'sRGB')
        m=MAT[key]; nt=m.node_tree; p=nt.nodes.get('Principled BSDF')
        uv=nt.nodes.new('ShaderNodeTexCoord')
        # UVs already in physical repeats for all unlabelled meshes.
        tex=nt.nodes.new('ShaderNodeTexImage'); tex.image=im
        nt.links.new(uv.outputs['UV'],tex.inputs['Vector'])
        set_input(p,'Base Color',source=tex.outputs['Color'])
        relief_tex=nt.nodes.new('ShaderNodeTexImage');relief_tex.image=tow_map
        nt.links.new(uv.outputs['UV'],relief_tex.inputs['Vector'])
        bump=nt.nodes.new('ShaderNodeBump'); bump.inputs['Strength'].default_value=.28 if key==CARBON else .16
        bump.inputs['Distance'].default_value=.00027
        channels=nt.nodes.new('ShaderNodeSeparateColor')
        nt.links.new(relief_tex.outputs['Color'],channels.inputs[0])
        nt.links.new(channels.outputs['Red'],bump.inputs['Height'])
        set_input(p,'Normal',source=bump.outputs['Normal'])
        if key==PAINT:
            smooth=nt.nodes.new('ShaderNodeNewGeometry')
            set_input(p,'Coat Normal',source=smooth.outputs['Normal'])
        else:
            # The resin partly levels the fibre relief on exposed laminate.
            resin=nt.nodes.new('ShaderNodeBump')
            resin.inputs['Strength'].default_value=.10
            resin.inputs['Distance'].default_value=.00018
            nt.links.new(channels.outputs['Red'],resin.inputs['Height'])
            set_input(p,'Coat Normal',source=resin.outputs['Normal'])
        # Use the same warp/weft mask for the satin response and its orientation.
        rough=nt.nodes.new('ShaderNodeMapRange')
        rough.inputs['To Min'].default_value,rough.inputs['To Max'].default_value=twill_roughness(key)
        nt.links.new(channels.outputs['Green'],rough.inputs['Value'])
        set_input(p,'Roughness',source=rough.outputs['Result'])
        turn=nt.nodes.new('ShaderNodeMath');turn.operation='MULTIPLY_ADD'
        turn.inputs[1].default_value=.25;turn.inputs[2].default_value=.125
        nt.links.new(channels.outputs['Green'],turn.inputs[0])
        set_input(p,'Anisotropic Rotation',source=turn.outputs[0])
        if not set_input(p,'Anisotropic IOR Level',.17 if key==CARBON else .08):
            set_input(p,'Anisotropic',.17 if key==CARBON else .08)

def rubber_finish(compound):
    nt=MAT[compound].node_tree; p=nt.nodes.get('Principled BSDF')
    tc=nt.nodes.new('ShaderNodeTexCoord'); noise=nt.nodes.new('ShaderNodeTexNoise')
    noise.inputs['Scale'].default_value=1400; noise.inputs['Detail'].default_value=2
    nt.links.new(tc.outputs['Object'],noise.inputs['Vector'])
    bump=nt.nodes.new('ShaderNodeBump'); bump.inputs['Strength'].default_value=.13; bump.inputs['Distance'].default_value=.00018
    nt.links.new(noise.outputs['Fac'],bump.inputs['Height']); set_input(p,'Normal',source=bump.outputs['Normal'])
    rough=nt.nodes.new('ShaderNodeMapRange')
    worn=compound=='Scrubbed tread'
    rough.inputs['To Min'].default_value=.49 if worn else .40
    rough.inputs['To Max'].default_value=.70 if worn else .58
    if worn:
        # Stretched grain wraps circumferentially around the slick.
        stretch=nt.nodes.new('ShaderNodeVectorMath')
        stretch.operation='MULTIPLY'
        stretch.inputs[1].default_value=(1.8,.11,.11)
        nt.links.new(tc.outputs['Object'],stretch.inputs[0])
        nt.links.new(stretch.outputs[0],noise.inputs['Vector'])
        shade=nt.nodes.new('ShaderNodeValToRGB')
        for stop,c in zip(shade.color_ramp.elements,(.008,.023)):
            stop.color=(c,c*1.04,c*1.08,1)
        nt.links.new(noise.outputs['Fac'],shade.inputs['Fac'])
        set_input(p,'Base Color',source=shade.outputs['Color'])
    nt.links.new(noise.outputs['Fac'],rough.inputs['Value']);set_input(p,'Roughness',source=rough.outputs['Result'])

PAINT=LIVERY['finish']; CARBON='Exposed 2x2 twill'; BLACK='Black anodise'
DUCT='Duct black'; RUBBER='Slick compound'; STEEL='Hot rolled steel'; TI='Machined titanium'
WHITE='Warm white'; PRIMARY='Daylight orange'; SECONDARY='Lagoon'; RED='Safety vermilion'
GLASS='Glass • smoked polycarbonate'; INNER_GLASS='Glass • clear inner ply'; OPTIC='Optical black'
def make_image(name,rgba,space='Non-Color'):
    H,W=rgba.shape[:2]
    im=bpy.data.images.new(name,width=W,height=H,alpha=True)
    im.colorspace_settings.name=space
    im.pixels.foreach_set(np.asarray(rgba,dtype=np.float32,order='C').ravel())
    im.update(); im.pack(); return im

def srgb(linear):
    linear=np.asarray(linear)
    return np.where(linear<=.0031308,12.92*linear,1.055*linear**(1/2.4)-.055)

def metallic_flakes(paint):
    # The existing physical UVs repeat every 34 mm. Vary the substrate
    # roughness at sub-millimetre scale beneath an uninterrupted clear coat.
    rng=np.random.default_rng(63)
    grain=rng.uniform(.22,.31,(192,192))
    grain[rng.random(grain.shape)<.11]=.095
    rgba=np.stack((grain,grain,grain,np.ones_like(grain)),axis=-1)
    nt=paint.node_tree
    tex=nt.nodes.new('ShaderNodeTexImage')
    tex.image=make_image('Midnight / flake roughness',rgba)
    set_input(nt.nodes['Principled BSDF'],'Roughness',source=tex.outputs['Color'])

def ember_fade(paint):
    # One car-space atlas spans separate skins on both flanks. All masks
    # and the longitudinal orange-to-crimson blend are baked for glTF.
    ny,nz=2048,512
    y=((np.arange(ny)+.5)/ny*4.8-2.4)[None,:]
    z=((np.arange(nz)+.5)/nz*1.4)[:,None]
    stations=[-2.22,-1.62,-1.10,-.55,.15,.77,1.34,1.82,2.26]
    centre=np.interp(y,stations,[.63,.79,.50,.32,.31,.54,.82,.72,.44])
    width=np.interp(y,stations,[0,.052,.082,.075,.062,.080,.085,.063,0])
    along=np.clip((y+1.66)/3.55,0,1)[...,None]
    colour=np.asarray(LIVERY['secondary'])*(1-along)+np.asarray(LIVERY['primary'])*along
    edge=z-centre
    mask=np.clip((width-np.abs(edge))/.003,0,1)[...,None]
    base=np.asarray(LIVERY['base'])
    rgb=base+(colour-base)*mask
    stripe=np.clip((.0038-np.abs(edge-width-.012))/.002,0,1)*np.clip(width/.017,0,1)
    rgb+=(np.asarray(LIVERY['pin'])-rgb)*stripe[...,None]
    rgba=np.dstack((srgb(rgb),np.ones((nz,ny))))
    nt=paint.node_tree
    tex=nt.nodes.new('ShaderNodeTexImage')
    tex.extension='EXTEND'
    tex.image=make_image('Ember / mirrored flank band',rgba,'sRGB')
    set_input(nt.nodes['Principled BSDF'],'Base Color',source=tex.outputs['Color'])

def mesh(name, vs, fs, material, group, smooth=False, uv=None):
    me=bpy.data.meshes.new(name); me.from_pydata(vs,[],fs); me.update()
    ob=bpy.data.objects.new(name,me); COL[group].objects.link(ob)
    me.materials.append(MAT[material] if isinstance(material,str) else material)
    if smooth: me.polygons.foreach_set('use_smooth',np.ones(len(me.polygons),dtype=bool))
    if material==BAND:
        uv=[((y+2.4)/4.8,(z+.90*(1-abs(x)))/1.4) for x,y,z in vs]
    if uv is not None or material in (CARBON,PAINT):
        layer=me.uv_layers.new(name='Surface')
        if uv is not None:
            vals=np.asarray(uv,dtype=np.float32)
            if len(vals)==len(vs):
                idx=np.empty(len(me.loops),dtype=np.int32)
                me.loops.foreach_get('vertex_index',idx)
                vals=vals[idx]
            # Otherwise the caller supplied one UV per face corner (a seam).
        else:
            # Dominant-axis cubic projection in world metres; no collapsed side UVs.
            coords=np.asarray(vs,dtype=np.float32); vals=[]
            for f in me.polygons:
                axis=max(range(3),key=lambda j:abs(f.normal[j]))
                ij=((1,2),(0,2),(0,1))[axis]
                for k in f.vertices: vals.append(coords[k,list(ij)]*WEAVE_REPEATS)
        values=np.asarray(vals,dtype=np.float32).ravel()
        if hasattr(layer,'uv'):layer.uv.foreach_set('vector',values)
        else:layer.data.foreach_set('uv',values)
    return ob

def bevel(ob,width,segments=3):
    if width:
        m=ob.modifiers.new('Edge radii','BEVEL');m.width=width;m.segments=segments
        m=ob.modifiers.new('Corner normals','WEIGHTED_NORMAL');m.keep_sharp=True
    return ob

def solid(ob,thickness):
    if thickness:
        m=ob.modifiers.new('Rolled panel return','SOLIDIFY');m.thickness=thickness;m.offset=-1
    return ob

def patch(name,fn,us,vs,material,group,normal=None,thick=0,tex=False,sub=False):
    us=list(us);vs=list(vs); nv=len(vs)
    pts=[tuple(fn(u,v)) for u in us for v in vs]
    fs=[(a,a+nv,a+nv+1,a+1) for i in range(len(us)-1) for j in range(nv-1) for a in (i*nv+j,)]
    if normal:
        f=fs[len(fs)//2]; a,b,c=[Vector(pts[k]) for k in f[:3]]
        if (b-a).cross(c-a).dot(Vector(normal))<0: fs=[f[::-1] for f in fs]
    uv=None
    if tex:
        uv=[(u,v) for u in us for v in vs]
    elif material in (CARBON,PAINT):
        grid=np.asarray(pts).reshape(len(us),nv,3)
        # Lay the cloth along each surface, including the fender shoulders.
        uv=np.zeros((len(us),nv,2))
        for axis in (0,1):
            lengths=np.linalg.norm(np.diff(grid,axis=axis),axis=-1)
            dst=uv[1:,:,0] if axis==0 else uv[:,1:,1]
            dst[:]=np.cumsum(lengths,axis=axis)*WEAVE_REPEATS
        uv=uv.reshape(-1,2)
    ob=mesh(name,pts,fs,material,group,True,uv)
    if sub:
        m=ob.modifiers.new('Coachwork subdivision','SUBSURF');m.levels=1;m.render_levels=1
        m.boundary_smooth='PRESERVE_CORNERS'
    return solid(ob,thick)

def shell(name,points,delta,material,group,r=.001):
    n=len(points);vs=list(points)+[tuple(a+b for a,b in zip(p,delta)) for p in points]
    fs=[tuple(reversed(range(n))),tuple(range(n,2*n))]+[(i,(i+1)%n,(i+1)%n+n,i+n) for i in range(n)]
    # Orient consistently even for mirrored profiles.
    p=np.asarray(points); area=np.cross(p,np.roll(p,-1,axis=0)).sum(axis=0)
    if np.dot(area,delta)<0: fs=[f[::-1] for f in fs]
    return bevel(mesh(name,vs,fs,material,group),r)

def box(name,center,dims,material,group,r=0.):
    x,y,z=center; a,b,c=[q/2 for q in dims]
    return shell(name,[(x-a,y-b,z-c),(x+a,y-b,z-c),(x+a,y+b,z-c),(x-a,y+b,z-c)],(0,0,2*c),material,group,r)

def tube(name,points,r,material,group,sides=10,closed=False):
    path=[Vector(x) for x in points]; vs=[]; fs=[]
    for i,p in enumerate(path):
        t=(path[(i+1)%len(path)]-path[(i-1)%len(path)] if closed else path[min(i+1,len(path)-1)]-path[max(i-1,0)]).normalized()
        if i==0: n=t.cross(Vector((0,0,1)) if abs(t.z)<.85 else Vector((1,0,0))).normalized()
        else: n=(n-t*n.dot(t)).normalized()
        b=t.cross(n)
        vs.extend(tuple(p+r*(n*cos(TAU*k/sides)+b*sin(TAU*k/sides))) for k in range(sides))
    for i in range(len(path) if closed else len(path)-1):
        for j in range(sides):
            a=i*sides+j;b=i*sides+(j+1)%sides; k=((i+1)%len(path))*sides
            fs.append((a,b,k+(j+1)%sides,k+j))
    if not closed: fs.extend([tuple(reversed(range(sides))),tuple(range(len(vs)-sides,len(vs)))])
    return mesh(name,vs,fs,material,group,True)

def cylinder(name,a,b,r,material,group,n=32):
    return tube(name,[a,b],r,material,group,n)

@optional_feature
def bolt(name,pos,axis,size=.009,group='Aero'):
    # Linked socket caps: annular rim, bevel, recessed six-sided drive.
    key=('socket',size)
    if key not in MESH_CACHE:
        vs=[];fs=[];n=24
        for rad,height,hexagon in [(1,0,False),(1,.24,False),(.82,.43,False),(.48,.43,True),(.45,.08,True)]:
            for k in range(n):
                a=TAU*k/n; rr=rad*(cos(pi/6)/cos((a%(pi/3))-pi/6) if hexagon else 1)
                vs.append((size*rr*cos(a),size*rr*sin(a),size*height))
        for i in range(4):
            for j in range(n): fs.append((i*n+j,i*n+(j+1)%n,(i+1)*n+(j+1)%n,(i+1)*n+j))
        fs.append(tuple(range(4*n,5*n))); ob=mesh(name,vs,fs,TI,group)
        ob.data.materials.append(MAT[DUCT]);ob.data.polygons[-1].material_index=1;MESH_CACHE[key]=ob.data
    else:
        ob=bpy.data.objects.new(name,MESH_CACHE[key]);COL[group].objects.link(ob)
    ob.location=pos;ob.rotation_euler=Vector(axis).to_track_quat('Z','Y').to_euler()
    return ob

def displaced(fn,u,v,d,axis):
    a=Vector(fn(u,v)); return tuple(a+Vector(axis)*d)

@optional_feature
def dzus(name,pos,normal,r=.007,group='Body'):
    key=('quarter turn',r)
    if key not in MESH_CACHE:
        vs=[];fs=[]
        def disc(radius,z):
            return [(radius*cos(a),radius*sin(a),z) for a in seq(0,TAU,32)[:-1]]
        def band(low,high):
            k=len(vs);n=len(low);vs.extend(low+high)
            fs.extend((k+j,k+(j+1)%n,k+n+(j+1)%n,k+n+j) for j in range(n))
            return tuple(range(k+n,k+2*n))
        base=band(disc(r,-.0014),disc(r,.0004));fs.append(base)
        slot_floor=len(fs)-1
        # Two machined cheeks leave a true, recessed screwdriver slot.
        for sign in (1,-1):
            def cheek(radius,z):
                a=math.asin(.11*r/radius)
                return [(sign*radius*cos(t),sign*radius*sin(t),z) for t in seq(a,pi-a,18)]
            fs.append(band(cheek(.94*r,.0004),cheek(.81*r,.0016)))
        ob=mesh(name,vs,fs,TI,group)
        ob.data.materials.append(MAT[BLACK]);ob.data.polygons[slot_floor].material_index=1
        MESH_CACHE[key]=ob.data
    else:
        ob=bpy.data.objects.new(name,MESH_CACHE[key]);COL[group].objects.link(ob)
    ob.location=pos;ob.rotation_euler=Vector(normal).to_track_quat('Z','Y').to_euler()
    return ob

def surface_normal(fn,u,v,outward):
    du=Vector(fn(u+.0001,v))-Vector(fn(u-.0001,v))
    dv=Vector(fn(u,v+.0001))-Vector(fn(u,v-.0001))
    n=du.cross(dv).normalized()
    return n if n.dot(Vector(outward))>=0 else -n

@optional_feature
def graphic(name,fn,outline,material,normal=(0,0,1),density=30):
    """Conform a vector vinyl polygon to a curved physical panel, including its interior."""
    coords=[Vector((float(a),float(b),0)) for a,b in outline]
    triangles=tessellate_polygon([coords]); verts=[];faces=[]
    for tri in triangles:
        a,b,c=[coords[int(k)] if isinstance(k,int) else k for k in tri]
        n=max(2,min(55,math.ceil(max((a-b).length,(b-c).length,(c-a).length)*density)))
        ids={}
        for i in range(n+1):
            for j in range(n+1-i):
                q=a+(b-a)*(i/n)+(c-a)*(j/n)
                ids[i,j]=len(verts);verts.append(tuple(fn(q.x,q.y)))
        for i in range(n):
            for j in range(n-i):
                faces.append((ids[i,j],ids[i+1,j],ids[i,j+1]))
                if i+j<n-1: faces.append((ids[i+1,j],ids[i+1,j+1],ids[i,j+1]))
    if not faces: return
    a,b,c=[Vector(verts[k]) for k in faces[0]]
    if (b-a).cross(c-a).dot(Vector(normal))<0: faces=[f[::-1] for f in faces]
    return mesh(name,verts,faces,material,'Livery',True)

def arch(y):
    d=min(abs(y-FRONT),abs(y-REAR))
    if d<.371: return .355+sqrt(max(0,.371**2-d*d))
    return lerp(.355,.125,clamp((d-.371)/.025))
def station_y(y,x):
    # Bows give both ends a real plan radius.
    return y-.176*(abs(x)/.98)**2*clamp((y-1.92)/.40)**2+.065*abs(x)**2*ramp(clamp((-y-2.05)/.28))
def end_crown(x,y,z):
    # The wing crowns dissolve into a single continuous transom at each end.
    bow=ramp(clamp((y-2.055)/.265))
    tail=ramp(clamp((-y-2.04)/.29))
    z=lerp(z,.411+.036*(x/.927)**2,bow)
    return lerp(z,.585-.009*(x/.901)**4,tail)

def aft_blend(y):
    # Leave several original control rings ahead of the new loft.
    return ramp(clamp((-1.46-y)/.16))

def cubic(t,a,b,c,d):
    return (1-t)**3*a+3*t*(1-t)**2*b+3*t*t*(1-t)*c+t**3*d

@lru_cache(maxsize=4096)
def aft_levels(y):
    t=clamp((y+2.33)/.93)
    # Single longitudinal Bezier rails for the spine, valley, arch crown and lip.
    return (cubic(t,.585,.738,.735,.719),cubic(t,.582,.672,.705,.652),
            cubic(t,.678,.902,.925,.830),cubic(t,.615,.749,.845,.730))

def bonnet_joint(y):
    return .329+.067*clamp((2.32-y)/1.37)

def central(s,y,u):  # outward coordinate u=0..1
    h,root,low,w,peak,edge=profile('body',y)
    x=u*root
    z=end_crown(x,y,lerp(h,low,ramp(u)))
    if y>.953:
        join=bonnet_joint(y)
        # A planar number field ends at a tight fold. The narrow shoulder
        # drops back into the valley before the pressure-relief openings.
        plane=.425+.158*(2.32-station_y(y,x))
        shoulder=1-ramp(clamp((x-join+.008)/.059))
        ends=ramp(clamp((y-.953)/.22))*ramp(clamp((2.32-y)/.085))
        z=lerp(z,plane,shoulder*ends)
    if y < -1.46:
        spine,valley,_,_=aft_levels(y)
        z=lerp(z,lerp(spine,valley,ramp(u)),aft_blend(y))
    if y < -1.94:
        z=lerp(z,upper_edge(x),ramp(clamp((-1.94-y)/.39)))
    return s*x,station_y(y,x),z
def fender(s,y,u):
    h,root,low,w,peak,edge=profile('body',y); x=lerp(root,w,u)
    edge=max(edge,arch(y)+.012)
    crown=max(peak,edge+.021)
    # Cross-crown eases into the outboard shoulder, not a hemispherical wheel hump.
    if u<=.60: z=lerp(low,crown,profile('fender',u)[0])
    else:
        t=(u-.60)/.4; z=lerp(crown,edge,t**2.65)
    if y>.814:
        # The wide, almost planar crown breaks at the outboard chine. The
        # flatter outer face still meets the original wheel opening exactly.
        crest=.845
        if u<.34:
            section=lerp(low,crown-.020,ramp(u/.34))
        elif u<crest:
            section=crown-.020+.020*(u-.34)/(crest-.34)
        else:
            section=lerp(crown,edge,(u-crest)/(1-crest))
        z=lerp(z,section,ramp(clamp((y-.814)/.29)))
    z=end_crown(x,y,z)
    if y < -1.46:
        _,valley,high,lip=aft_levels(y)
        # Zero tangents at the valley and crown, then a tighter outer shoulder.
        t=clamp(u/.60)
        fair=(lerp(valley,high,t**3*(10-15*t+6*t*t)) if u<=.60 else
              lerp(high,lip,((u-.60)/.40)**2.45))
        z=lerp(z,fair,aft_blend(y))
    if y < -1.94:
        z=lerp(z,upper_edge(x),ramp(clamp((-1.94-y)/.39)))
    return s*x,station_y(y,x),z
def side(s,y,v):
    x,yy,top=fender(s,y,1); low=arch(y)
    if y<REAR:
        # Lift the rear clip hem behind the wheel; daylight around the tyre
        # survives in elevation as well as in the three-quarter view.
        low=max(low,.125+.423*ramp(clamp((REAR-y-.23)/.19)))
        low=lerp(low,top-.014,ramp(clamp((-1.80-y)/.27)))
    waist=(.024+.045*math.exp(-((y-.1)/.77)**2))*sin(pi*v)
    clearance=clamp((min(abs(y-FRONT),abs(y-REAR))-.34)/.13)
    return (x-s*(waist+.012*(1-v))*clearance,yy,lerp(low,top,v))
def cab(s,y,t): # t=0 crown, 1 coaming
    w,b,h=profile('cab',y);theta=t*pi/2
    # Draw the shoulders in while keeping the deck bond and central roof datum.
    return (s*w*sin(theta)*(1-.047*sin(pi*t)),y,b+(h-b)*max(0,cos(theta))**.98)
def seq(a,b,n): return [lerp(a,b,t) for t in uniform(n)]
def y_samples(lo,hi,step=.033):
    vals=list(np.linspace(lo,hi,max(2,math.ceil((hi-lo)/step)+1)))
    for yc in (FRONT,REAR):
        for off in [-.396,-.386,-.376,-.371,-.370,-.367,-.36,-.35,.35,.36,.367,.370,.371,.376,.386,.396]:
            if lo<yc+off<hi: vals.append(yc+off)
    return sorted(set(round(float(x),7) for x in vals))
def halfname(s): return 'LH' if s<0 else 'RH'

def deck(s):
    tag=halfname(s)
    for i,(ya,yb) in enumerate([(-2.33,-1.15),(-1.147,-.48),(-.477,.95),(.953,2.32)]):
        def skin(y,t):
            root=profile('body',y)[1]; w=profile('cab',y)[0] if CABIN[0][0]<y<CABIN[-1][0] else 0.
            # The cockpit is an actual hole through the deck.
            if i==0 and -1.83<y<=-1.73:
                w=profile('cab',-1.73)[0]*ramp((y+1.83)/.10)
            return central(s,y,lerp(max(0,w-.013)/root,1,t))
        if i==3:
            nose_panels(s,ya,yb)
            continue
        if i==0:
            ys=sorted(set(y_samples(ya,yb)+seq(ya,-1.49,58)))
            rear_group('Engine deck',patch,tag+' Tail panel',skin,ys,uniform(14),PAINT,'Body',(0,0,1),.006,sub=True)
            continue
        patch(tag+' '+['Tail panel','Engine lid','Cockpit gorge','Bonnet'][i],skin,y_samples(ya,yb),uniform(14),PAINT,'Body',(0,0,1),.006,sub=True)

def nose_panels(s,ya,yb):
    tag=halfname(s)
    def base(y):
        return max(0.,profile('cab',y)[0]-.013) if y<1.15 else 0.
    joint=bonnet_joint
    def root(y):return profile('body',y)[1]
    def plate(name,a,b,left,right):
        patch(tag+' '+name,lambda y,t:top_point(s*lerp(left(y),right(y),t),y),y_samples(a,b,.018),uniform(22),PAINT,'Body',(0,0,1),.004,sub=True)
    inner=lambda y:joint(y)-.0013
    outer=lambda y:joint(y)+.0013
    for a,b in [(ya,1.176),(1.310,yb)]:
        plate('Bonnet removable spine',a,b,base,inner)
    plate('Scuttle centre mullion',1.176,1.310,base,lambda y:.037)
    plate('Scuttle outer flange',1.176,1.310,lambda y:.207,inner)
    a,b=1.319,1.696
    wall=lambda y:lerp(.532,.446,clamp((y-a)/(b-a)))
    for start,end in [(ya,a),(b,yb)]:
        plate('Bonnet outer blade',start,end,outer,root)
    plate('Duct inboard shoulder',a,b,outer,wall)
    plate('Duct outboard shoulder',a,b,lambda y:root(y)-.010,root)
    def pocket(name,start,end,lo,hi,depth):
        def edge(u,v):
            yy=lerp(start,end,u);return top_point(s*lerp(lo(yy),hi(yy),v),yy)
        patch(tag+' '+name+' well',lambda u,v:displaced(edge,u,v,-depth,(0,0,1)),uniform(17),uniform(6),DUCT,'Aero',(0,0,1))
        for j in range(4):
            def wallfun(u,v):
                q,r=[(u,0),(1,u),(1-u,1),(0,1-u)][j]
                return displaced(edge,q,r,-depth*v,(0,0,1))
            patch(tag+' '+name+' rolled return',wallfun,uniform(16),uniform(3),CARBON,'Aero',thick=.002)
    opt(tag+' scuttle pocket',pocket,'rectangular nostril',1.176,1.310,lambda y:.037,lambda y:.207,.048)
    opt(tag+' bonnet duct',pocket,'triangular outlet',a,b,wall,lambda y:root(y)-.010,.043)
    pts=[top_point(s*joint(y),y) for y in seq(ya,yb,60)]
    tube(tag+' bonnet shut line',[(x,y,z-.0022) for x,y,z in pts],.0016,DUCT,'Body',8)

def flank_finish():
    return BAND if LIVERY is LIVERIES['ember'] else PAINT

def fender_panels(s):
    tag=halfname(s)
    for ya,yb,title,opening in [(-2.33,-1.11,'Rear haunch',(-1.92,-1.46)),(-1.106,.81,'Sidepod bridge',None),(.814,2.32,'Front clip',(1.41,1.94))]:
        def part(a,b,c,d,name):
            ys=y_samples(a,b)
            count=max(3,round((d-c)*26))
            if title=='Rear haunch':
                # Use common longitudinal and transverse stations on both
                # sides of the extractor to keep the reflection fair at joins.
                ys=y_samples(a,b,.017)
                us=sorted({c,d,*[u for u in uniform(56) if c<u<d]})
                rear_group('Haunch skins',patch,tag+' '+title+' / '+name,lambda y,u:fender(s,y,u),
                           ys,us,flank_finish(),'Body',(0,0,1),.006,sub=True)
            elif title=='Front clip':
                us=sorted(set(seq(c,d,max(6,round((d-c)*48)))+
                              [u for u in (.334,.340,.346,.838,.845,.852) if c<u<d]))
                patch(tag+' '+title+' / '+name,lambda y,u:fender(s,y,u),
                      y_samples(a,b,.017),us,flank_finish(),'Body',(0,0,1),.006,sub=True)
            else:
                patch(tag+' '+title+' / '+name,lambda y,u:fender(s,y,u),ys,seq(c,d,count),flank_finish(),'Body',(0,0,1),.006,sub=True)
        if opening:
            a,b=opening; l,r=(.38,.84) if a>0 else (.36,.80)
            part(ya,a,0,1,'fore closure');part(b,yb,0,1,'aft closure')
            part(a,b,0,l,'inboard rib');part(a,b,r,1,'outboard rib')
            if a<0:
                rear_group('Haunch louvres',vent,s,a,b,l,r,title)
            else:
                opt(tag+' '+title+' vent',vent,s,a,b,l,r,title)
        else: part(ya,yb,0,1,'upper skin')
def vent(s,a,b,l,r,title):
    fn=lambda y,u: fender(s,y,u)
    if a>0:
        tag=halfname(s)+' fender extractor'
        def seat(y,u,drop):
            x,yy,z=fn(y,u)
            return x,yy,z-drop
        patch(tag+' recessed well',lambda y,u:seat(y,u,.043),seq(a,b,28),
              seq(l,r,5),DUCT,'Aero',(0,0,1),.002)
        # Four broad flange strips turn down into a single rectangular well.
        corners=[(a,l),(b,l),(b,r),(a,r)]
        inner=[(a+.009,l+.016),(b-.009,l+.016),(b-.009,r-.016),(a+.009,r-.016)]
        for j in range(4):
            k=(j+1)%4
            def frame(t,v):
                y,u=[lerp(lerp(corners[j][d],corners[k][d],t),
                          lerp(inner[j][d],inner[k][d],t),v) for d in range(2)]
                return seat(y,u,.0002+.004*v)
            patch(tag+' machined flange',frame,uniform(32),[0,1],CARBON,'Aero',(0,0,1),.002)
            patch(tag+' reveal',lambda t,v:displaced(frame,t,1,-.039*v,(0,0,1)),
                  uniform(32),[0,1],DUCT,'Aero',thick=.002)
        for i in range(7):
            y=lerp(a+.033,b-.034,i/6)
            # Straight cut blades span both jambs. Only the four mm leading
            # edge and the tilted top facet catch the overhead strip.
            pts=[seat(y+dy,u,drop) for dy,u,drop in
                 [(-.019,l+.014,.025),(-.019,r-.014,.025),
                  (.012,r-.014,.009),(.012,l+.014,.009)]]
            shell(tag+' slat %02d'%(i+1),pts,(0,0,-.004),CARBON,'Aero',.00075)
        return
    uv=[(a,l),(b,l),(b,r),(a,r)]
    lip=[]
    for i in range(4):
        p,q=uv[i],uv[(i+1)%4]
        lip.extend(fn(lerp(p[0],q[0],t),lerp(p[1],q[1],t)) for t in uniform(12)[:-1])
    tube(halfname(s)+' '+title+' vent rolled rim',lip,.0033,BLACK,'Body',8,True)
    patch(title+' louvre well',lambda y,u:displaced(fn,y,u,-.041,(0,0,1)),seq(a,b,18),seq(l,r,7),DUCT,'Aero',(0,0,1))
    mesh(title+' louvre throat',lip+[(x,y,z-.043) for x,y,z in lip],[(i,(i+1)%len(lip),(i+1)%len(lip)+len(lip),i+len(lip)) for i in range(len(lip))],DUCT,'Aero',True)
    n=6
    for i in range(n):
        yy=a+(i+.12)*(b-a)/n
        def blade(u,v):
            y=yy+v*(b-a)/n*.69+.010*(u-.55)
            x,y,z=fn(y,u)
            return x,y,z+.003-.021*v+.003*sin(pi*v)
        patch(title+' extractor vane %02d'%i,blade,seq(l,r,24),uniform(6),CARBON,'Aero',(0,0,1),.003)

def intake_bounds(v):
    return lerp(-1.185,-1.05,v),lerp(-.625,-.115,v)

def wake_bounds(v):
    return lerp(.675,.734,v),lerp(.944,.941,v)
def flanks(s):
    tag=halfname(s)
    regions=[('Rear clip',lambda v:-2.33,lambda v:intake_bounds(v)[0]),
             ('Door outer',lambda v:intake_bounds(v)[1],lambda v:lerp(.459,.474,v)),
             ('Door forward return',lambda v:lerp(.462,.477,v),lambda v:wake_bounds(v)[0]),
             ('Front clip return',lambda v:wake_bounds(v)[1],lambda v:2.32)]
    for title,low,high in regions:
        # Sample actual arch stations, then shear the aperture edges only near each end.
        a,b=low(.5),high(.5)
        def skin(y,v):
            t=(y-a)/(b-a); yy=y+(low(v)-a)*clamp(1-t*5)**2+(high(v)-b)*clamp(5*t-4)**2
            return side(s,yy,v)
        patch(tag+' '+title,skin,y_samples(a,b,.022),uniform(10),flank_finish(),'Body',(s,0,0),.006,sub=True)
    def wake(u,v):
        return side(s,lerp(*wake_bounds(v),u),v)
    for v0,v1 in [(0,.10),(.92,1.)]:
        patch(tag+' wheel wake outlet bridge',wake,uniform(6),seq(v0,v1,6),flank_finish(),'Body',(s,0,0),.004)
    def wheelvent(u,v):
        return wake(u,lerp(.10,.92,v))
    def wake_duct(u,v,d):
        x,y,z=wheelvent(u,v)
        return x-s*.155*d,y-.061*d,lerp(z,.35,.24*d)
    for j in range(4):
        def throat(t,d):
            u,v=[(t,0),(1,t),(1-t,1),(0,1-t)][j]
            return wake_duct(u,v,d)
        patch(tag+' wheel wake outlet return',throat,uniform(16),uniform(4),CARBON,'Aero',thick=.002)
    patch(tag+' wheel wake exit grille',lambda u,v:wake_duct(u,v,1),uniform(6),uniform(16),DUCT,'Aero',(s,0,0))
    opt(tag+' wake protection mesh',honey,tag+' wake stone guard',lambda u,v:wake_duct(u,v,.97),11,15,.00055)
    def edge(u,v):
        lo,hi=intake_bounds(v);return side(s,lerp(lo,hi,u),v)
    # A broad diagonal pillar forms the upstream boundary of the scoop.
    def jamb(v,t):
        lo,hi=intake_bounds(v);y=hi+.078*t
        return displaced(lambda a,b:side(s,a,b),y,v,.003+.008*sin(pi*t),(s,0,0))
    patch(tag+' diagonal inlet jamb',jamb,uniform(28),uniform(7),CARBON,'Body',(s,0,0),.004)
    tube(tag+' inlet leading radius',[jamb(v,0) for v in uniform(32)],.0037,BLACK,'Aero',8)
    # A rolled inlet with four narrowing walls and a recessed perforated core.
    def duct(u,v,d):
        x,y,z=edge(u,v)
        return x-s*.245*d,y-.110*d,lerp(z,.345,.34*d)
    for i in range(4):
        def wall(t,d):
            u,v=[(t,.0),(1.,t),(1.-t,1.),(0.,1.-t)][i]
            return duct(u,v,d)
        patch(tag+' brake cooler tunnel '+str(i),wall,uniform(24),uniform(5),CARBON,'Aero',thick=.003)
    patch(tag+' cooler matrix shadow',lambda u,v:duct(u,v,1),uniform(16),uniform(8),DUCT,'Aero',(s,0,0))
    opt(tag+' side radiator mesh',honey,tag+' cooler matrix',lambda u,v:duct(u,v,.95),30,15,.0009)
    for yc in [FRONT,REAR]:
        ys=y_samples(yc-.396,yc+.396,.013)
        path=[side(s,y,0) for y in ys]
        tube(tag+' wheelarch rolled bead',path,.0032,BLACK,'Body',8)
        patch(tag+' wheelhouse return',lambda y,t: tuple(Vector(side(s,y,0))+Vector((-s*.041*t,0,.005*t))),ys,uniform(2),CARBON,'Body',(0,0,-1))
        # Terminate the inboard liner at the inside shoulder of the tyre.
        inner=.680 if yc==FRONT else .658
        def inboard(y,t):
            crown=arch(y)
            base=.087
            if yc==REAR and y<REAR:
                # Scallop the aft liner up into the arch so the tyre's
                # inboard face and the outboard pivots have a clear sightline.
                base=lerp(base,crown-.026,ramp(clamp((REAR-y)/.125)))
            return s*inner,y,lerp(base,crown,t)
        closure_ys=ys if yc==FRONT else sorted({REAR,*(y for y in ys if y>=REAR-.235)})
        wall=patch(tag+' wheelhouse inboard closure',inboard,closure_ys,uniform(4),DUCT,'Body',(s,0,0))
        angles=seq(-.52,pi+.52,65)
        if yc==REAR:
            # The tyre is visible down the arch exit. End the liner at the
            # rear-upper quadrant, preserving all forward liner stations.
            angles=sorted({pi/2,*(a for a in angles if a<=2.04)})
        liner=patch(tag+' wheelhouse liner',lambda a,t:(s*lerp(inner,.969,t),yc+.371*cos(a),.355+.371*sin(a)),angles,uniform(3),DUCT,'Body',thick=.002)
        if yc==REAR:
            for part in (wall,liner):
                part.data.materials.append(MAT['Graphite arch liner'])
                for face in part.data.polygons:
                    if all(part.data.vertices[k].co.y<=REAR+1e-6 for k in face.vertices):
                        face.material_index=1

@optional_feature
def honey(name,fn,nu,nv,rad):
    # Flat expanded hexagonal wire in one mesh. Share edges implicitly by
    # drawing only three of six per interior cell. Clip at aperture boundary.
    vs=[];fs=[]
    for j in range(nv):
        for i in range(nu):
            cx=(i+.5+.5*(j%2))/nu;cy=(j+.52)/nv
            ring=[(cx+sin(k*pi/3)/nu*.57735,cy+cos(k*pi/3)/nv*.66667) for k in range(6)]
            for k in (0,1,2):
                a,b=ring[k],ring[(k+1)%6]
                if not all(0<=q<=1 for q in a+b):continue
                p,q=Vector(fn(*a)),Vector(fn(*b))
                tangent=q-p
                norm=(Vector(fn(min(1,a[0]+.0002),a[1]))-p).cross(Vector(fn(a[0],min(1,a[1]+.0002)))-p).normalized()
                d=tangent.cross(norm).normalized()*rad
                idx=len(vs);vs.extend([p-d,p+d,q+d,q-d]);fs.append(tuple(range(idx,idx+4)))
    if fs:return mesh(name,vs,fs,BLACK,'Aero')

def top_point(x,y):
    root=profile('body',y)[1]; width=profile('body',y)[3]; s=1 if x>=0 else -1
    if abs(x)<=root: return central(s,y,abs(x)/root)
    return fender(s,y,(abs(x)-root)/(width-root))

def fascia(x,v):
    p=top_point(x,2.32)
    return (x,p[1]+.005*sin(pi*v),p[2]-.053*(1-v))
def splitter_z(x):
    a=abs(x)
    return .057+.010*ramp(clamp((a-.38)/.10))-.009*ramp(clamp((a-.65)/.12))
def splitter_y(x):
    a=abs(x)
    return float(np.interp(a,(0,.32,.66,.85,1.02,1.065),
                            (2.495,2.457,2.485,2.371,2.289,2.251)))

@optional_feature
def splitter_hardware(tag,s):
    for x in (.16,.53,.88):
        x*=s
        box(tag+' titanium wear pad',(x,splitter_y(x)-.031,splitter_z(x)-.008),
            (.057,.048,.008),TI,'Aero',.002)
    for a in (.09,.28,.47,.66,.85,1.015):
        x=s*a
        dzus(tag+' lip countersink',(x,splitter_y(x)-.014,splitter_z(x)+.0007),
             (0,0,1),.0044,'Aero')
    
def front_capsule(name,points,radius):
    # Share a frame with the adjacent ring at a smoothly capped endpoint.
    points=[Vector(p) for p in points]
    r=radius.copy()
    d=(points[1]-points[0]).normalized()
    e=(points[-1]-points[-2]).normalized()
    ends=seq(.001,pi/2,5)[:-1]
    path=([points[0]-d*r[0]*cos(a) for a in ends]+points+
          [points[-1]+e*r[-1]*cos(a) for a in reversed(ends)])
    radii=[r[0]*sin(a) for a in ends]+r+[r[-1]*sin(a) for a in reversed(ends)]
    vs=[];fs=[];n=16
    for i,p in enumerate(path):
        tangent=(path[min(i+1,len(path)-1)]-path[max(i-1,0)]).normalized()
        up=tangent.cross(Vector((0,1,0))).normalized()
        front=tangent.cross(up)
        vs.extend(tuple(p+radii[i]*(up*cos(a)+front*sin(a))) for a in seq(0,TAU,n)[:-1])
        if i:
            k=(i-1)*n
            fs.extend((k+j,k+(j+1)%n,k+n+(j+1)%n,k+n+j) for j in range(n))
    fs.extend([tuple(reversed(range(n))),tuple(range(len(vs)-n,len(vs)))])
    return mesh(name,vs,fs,'Light blade phosphor','Lights',True)

def blade_axis(x,drop=0):
    px,py,pz=fascia(x,.72)
    return px,py+.010-.020*drop,pz-drop

@optional_feature
def nose_lightguide(name):
    # One extrusion includes both elbows and the outer drop on each side.
    bend=.024
    def elbow(s,a):
        return blade_axis(s*(.884+bend*sin(a)),bend*(1-cos(a)))
    def ends(s):
        return [blade_axis(s*.908,.22)]+[elbow(s,a) for a in seq(pi/2,0,15)]
    left=ends(-1);right=ends(1)[::-1]
    line=left+[blade_axis(x) for x in seq(-.884,.884,120)[1:-1]]+right
    radius=[.005+.002*ramp(clamp((fascia(p[0],.72)[2]-p[2])/bend)) for p in line]
    front_capsule(name,line,radius)
    for s in (-1,1):
        pts=[blade_axis(s*.845,d) for d in seq(.020,.228,6)]
        front_capsule(halfname(s)+' inboard DRL capsule',pts,[.007]*len(pts))

@optional_feature
def splitter_fold(tag,s):
    # The dark lower openings are bounded by a folded upper sheet. The five
    # adjoining faces have independent normals and meet along exact fold lines.
    stations=[(.015,.128,.026),(.303,.129,.019),(.416,.157,.027),
              (.593,.157,.030),(.755,.092,.041),(.889,.095,.043),(.977,.147,.057)]
    def cross(row,t):
        x,z,setback=row
        return (s*x,lerp(splitter_y(x)-setback,fascia(s*x,0)[1]-.075,t),
                z+t*(.065+.024*(x/.977)**2))
    # One manifold cover with crisp folds, thickened towards its front edge.
    vs=[cross(row,t) for row in stations for t in (0,1)]
    faces=[(k,k+2,k+3,k+1) for k in range(0,len(vs)-2,2)]
    if s>0:faces=[f[::-1] for f in faces]
    panel=mesh(tag+' folded splitter cascade',vs,faces,CARBON,'Aero')
    bevel(solid(panel,.010),.0025,3)
    for label,xa,xb in [('inboard',.015,.288),('outboard',.572,.783)]:
        # A folded ramp rises from the cascade into the bumper return. The
        # outboard fold climbs higher; the space above the inner facet is open.
        lip_a=s*xa;lip_b=s*xb
        z_a=float(np.interp(xa,[row[0] for row in stations],[row[1] for row in stations]))
        z_b=float(np.interp(xb,[row[0] for row in stations],[row[1] for row in stations]))
        pts=[(lip_a,splitter_y(xa)-.059,z_a+.004),(lip_b,splitter_y(xb)-.078,z_b+.008),
             (lip_b,fascia(lip_b,0)[1]-.086,fascia(lip_b,0)[2]-.005),
             (lip_a,fascia(lip_a,0)[1]-.094,.207)]
        faces=[(0,1,2),(0,2,3)]
        if s>0:faces=[f[::-1] for f in faces]
        bevel(solid(mesh(tag+' '+label+' intake ramp',pts,faces,CARBON,'Aero'),.006),.0016)
    for i,(a,b) in enumerate([(.315,.239),(.594,.488),(.755,.718)]):
        # A broad triangular cheek faces partly forward. Its cut edge tapers
        # back into the bumper, where the vane actually bolts to the roof.
        z=float(np.interp(a,[row[0] for row in stations],[row[1] for row in stations]))
        x2=s*b
        y2=fascia(x2,0)[1]
        pts=[(s*a,splitter_y(a)-.036,z-.005),
             (s*(a-.026),y2-.096,z+.044),(x2,y2-.055,fascia(x2,0)[2]-.003)]
        shell(tag+' triangular turning vane '+str(i+1),pts,(s*.009,0,0),CARBON,'Aero',.0017)
    for a,b,z in [(.327,.303,.129),(.780,.755,.092)]:
        pts=[(s*a,splitter_y(a)-.008,splitter_z(a)),
             (s*a,2.054,splitter_z(a)+.010),(s*b,2.054,z+.060),
             (s*b,splitter_y(b)-.031,z)]
        shell(tag+' lower splitter divider',pts,(s*.007,0,0),CARBON,'Aero',.0013)

@optional_feature
def dive_planes(tag,s):
    for j in range(2):
        z=.13+.087*j
        # Folded root, positive incidence at the back, clipped outboard tip.
        rails=[(.937,2.220-.027*j,1.848,z+.024),
               (.980,2.242-.027*j,1.846,z),
               (1.048-.012*j,2.198-.029*j,1.902,z+.017)]
        vs=[(s*x,yf,h) if front else (s*x,yr,h+.037)
            for x,yf,yr,h in rails for front in (True,False)]
        fs=[(0,2,3,1),(2,4,5,3)]
        if s>0:fs=[f[::-1] for f in fs]
        bevel(solid(mesh(tag+' folded dive plane '+str(j+1),vs,fs,CARBON,'Aero'),.010),.0023)
    # Raked endplate physically keys both planes to the splitter lip.
    pts=[(s*1.036,2.244,.058),(s*1.036,1.886,.072),
         (s*1.026,1.907,.268),(s*1.026,2.023,.247),(s*1.036,2.199,.147)]
    shell(tag+' splitter endplate',pts,(s*.006,0,0),CARBON,'Aero',.002)

@optional_feature
def fender_cheek(tag,s):
    # The outer return carries the upper canard into the fender. Keep the
    # broad side facet flat and fold the top face inward onto the clip.
    rails=[((s*1.034,2.193,.146),(s*1.032,1.909,.247)),
           ((s*1.039,2.187,.254),(s*1.041,1.864,.384)),
           ((s*1.012,2.151,.344),(s*1.037,1.846,.495)),
           (side(s,2.284,.89),side(s,1.830,.98))]
    vs=[p for rail in rails for p in rail]
    faces=[(0,2,3,1),(2,4,5,3),(4,6,5),(5,6,7)]
    # Turn both ends back behind the original side skin so the canards grow
    # out of a closed shoulder. The upper edge meets the original clip.
    for end in (0,1):
        rim=[2*i+end for i in range(4)]
        inside=[]
        for k,depth in zip(rim,(.124,.124,.094,.005)):
            x,y,z=vs[k]
            inside.append(len(vs))
            vs.append((x-s*depth,y-.016*(1-2*end),z))
        for i in range(3):
            face=(rim[i+1],rim[i],inside[i],inside[i+1])
            faces.append(face if end==0 else face[::-1])
    if s<0:faces=[f[::-1] for f in faces]
    cheek=mesh(tag+' front clip outboard return',vs,faces,outer_finish(),'Body')
    bevel(solid(cheek,.006),.0024)
    def film(t,u):
        # The vinyl follows the same triangulation as the upper folded face.
        a,b=rails[2];c,d=rails[3]
        if t+u<=1:
            q=Vector(a)+(Vector(b)-Vector(a))*t+(Vector(c)-Vector(a))*u
        else:
            q=Vector(d)+(Vector(c)-Vector(d))*(1-t)+(Vector(b)-Vector(d))*(1-u)
        return tuple(q+Vector((s*.0017,0,0)))
    graphic(tag+' outer cheek orange cut',film,[(.03,.16),(.36,.49),(.84,.83),
            (.67,.56),(.76,.58),(.28,.27)],PRIMARY,(s,0,0),42)
    cheek.data.calc_loop_triangles()
    diag=any(tri.polygon_index==1 and {2,5}.issubset(tri.vertices) for tri in cheek.data.loop_triangles)
    a,b,c,d=map(Vector,vs[2:6])
    def cheek_label(u,v):
        # Match the actual diagonal of the twisted middle quad under the ink.
        t=.48-s*(u-.5)*.70
        h=.65+(v-.5)*.40
        cross=min(t,h) if diag else max(0,t+h-1)
        x,y,z=a+t*(b-a)+h*(c-a)+cross*(a-b-c+d)
        return x+s*.0018,y,z
    sticker(tag+' QUILLON nose cheek',cheek_label,'QUILLON',30,8,(s,0,0))

@optional_feature
def front_optics(tag,s):
    def tower(u,v):
        x=s*lerp(.786,.931,u)
        _,y,z=fascia(x,.72)
        return x,y-.007*(1-v),lerp(.143+.012*(u-.45)**2,z,v)
    patch(tag+' corner lamp housing',tower,uniform(18),uniform(8),OPTIC,'Lights',(0,1,0),.012)
    def brow(u,v):
        y=lerp(2.305,2.025,u)
        x=lerp(.772+.063*u,.894-.021*u,v)
        return displaced(top_point,s*x,y,.0026,(0,0,1))
    patch(tag+' upper lamp smoked lens',brow,uniform(32),uniform(12),OPTIC,'Lights',(0,0,1),.002)
    pts=[displaced(brow,u,.77,.0028,(0,0,1)) for u in seq(.15,.72,18)]
    front_capsule(tag+' fender eye position tick',pts,[.004]*len(pts))

def nose_structure():
    folds=(0,.32,.66,.85,1.02,1.065)
    xs=sorted(set(seq(-1.065,1.065,100)+list(folds)+[-x for x in folds]))
    plate=patch('Chevron splitter skid plate',lambda x,t:(x,lerp(1.95,splitter_y(x),t),
                splitter_z(x)+.011*(1-t)),xs,uniform(8),CARBON,'Aero',(0,0,1),.010)
    bevel(plate,.002)
    patch('Nose bridge • rolled leading edge',fascia,seq(-.927,.927,120),uniform(5),PAINT,'Body',(0,1,0),.009)
    nose_lightguide('Continuous nose blade and returns')
    for s in (-1,1):
        tag=halfname(s)
        splitter_hardware(tag,s)
        splitter_fold(tag,s)
        dive_planes(tag,s)
        fender_cheek(tag,s)
        front_optics(tag,s)
        nose_intake(tag,s)
    nose_keel('Under-nose central keel')

@optional_feature
def nose_intake(tag,s):
    # Grille follows the bow 150 mm behind the light blade.
    def grille(u,v):
        x=s*lerp(.016,.916,u)
        _,y,z=fascia(x,0)
        return x,y-.150,lerp(.112,z-.014,v)
    def mouth_roof(u,t):
        x=s*lerp(.016,.916,u)
        return mix3(fascia(x,0),grille(u,1),t)
    patch(tag+' intake carbon ceiling',mouth_roof,uniform(28),uniform(6),CARBON,'Aero',(0,0,-1),.004)
    patch(tag+' radiator tank shadow',lambda u,v:displaced(grille,u,v,-.048,(0,1,0)),
          uniform(20),uniform(4),DUCT,'Aero',(0,1,0))
    opt(tag+' cooling core',cooling_core,tag,grille)
    honey(tag+' front stone guard',grille,51,13,.00076)
    opt(tag+' brake duct',brake_duct,s)

@optional_feature
def nose_keel(name):
    keel_y=fascia(0,0)[1]
    shell(name,[(-.015,2.138,.065),(-.015,splitter_y(0)-.013,.06),
          (-.015,keel_y+.004,.350),(-.015,keel_y+.001,fascia(0,.72)[2]),
          (-.015,keel_y-.159,.374)],(.030,0,0),CARBON,'Aero',.0028)
    opt('keel recovery eye',keel_eye,keel_y)

def keel_eye(y):
    # Short forged eye pinned to the keel, just below the lamp.
    z=.337
    box('Nose tow eye clevis',(0,y+.011,z+.012),(.032,.023,.018),BLACK,'Aero',.002)
    ring=[(.019*cos(a),y+.025,z+.017*sin(a)) for a in seq(0,TAU,32)[:-1]]
    tube('Nose recovery eye',ring,.0036,RED,'Aero',12,True)
    bolt('Recovery cross pin',(.017,y+.011,z+.012),(1,0,0),.004,'Aero')

def cooling_core(tag,grille):
    # Folded aluminium fin stock catches light at the back of the stone guard.
    vs=[];fs=[]
    for j in range(39):
        for i in range(91):
            u=i/90
            for d in (0,1):
                x,y,z=grille(u,(j+.48)/39)
                vs.append((x,y-.041+.010*d,z+.0021*(i%2)+.0008*d))
            if i:
                k=len(vs)-4;fs.append((k,k+2,k+3,k+1))
    mesh(tag+' louvred radiator fin pack',vs,fs,STEEL,'Aero')
    for j in range(7):
        tube(tag+' radiator flat tube',[displaced(grille,u,(j+.5)/7,-.033,(0,1,0))
             for u in uniform(16)],.0026,'Cast magnesium','Aero',6)

def brake_duct(s):
    # Bellmouth between the splitter fence and the inboard edge of the DRL.
    rings=[]
    for y,w,h,cx,cz in [(2.128,.065,.046,.652,.279),(2.152,.063,.045,.652,.279),
                          (2.152,.057,.038,.652,.279),(2.024,.040,.032,.671,.273),
                          (1.948,.031,.028,.689,.266)]:
        ring=[]
        for a in seq(0,TAU,32)[:-1]:
            ring.append((s*(cx+w*math.copysign(abs(cos(a))**.72,cos(a))),y,
                         cz+h*math.copysign(abs(sin(a))**.72,sin(a))))
        rings.append(ring)
    n=len(rings[0])
    fs=[(i*n+j,i*n+(j+1)%n,(i+1)*n+(j+1)%n,(i+1)*n+j) for i in range(len(rings)-1) for j in range(n)]
    mesh(halfname(s)+' carbon brake bellmouth',sum(rings,[]),fs,CARBON,'Aero',True)
    mesh('Brake duct shadow',rings[-1],[tuple(range(n))],DUCT,'Aero')
    tube('Brake duct mounting bracket',[(s*.681,2.136,.383),(s*.684,2.136,.313)],.004,BLACK,'Aero')

@optional_feature
def tow(name,center,end):
    x,y,z=center
    pts=[(x+dx,y,z+dz) for dx,dz in [(-.025,.027),(.025,.027),(.024,-.012),(.017,-.026),(-.014,-.026),(-.024,-.015)]]
    tube(name,pts,.006,RED,'Aero',12,True)
    box(name+' clevis',(x,y-.014 if end=='front' else y+.014,z+.031),(.063,.033,.022),BLACK,'Aero',.004)
    cylinder(name+' attachment pin',(x,y,z+.030),(x,y,z+.067),.008,STEEL,'Aero')

def recovery_loop(tag,anchor,facing,length):
    x,y,z=anchor
    # Doubled, folded belt with an open centre and a stitched mounting tab.
    def web(a,v):
        drop=.5*(1-cos(a))
        return (x+.016*drop+.014*v,y+facing*(.030*drop+.013*sin(a)),
                z-length*drop+.003*v*sin(a))
    patch(tag+' fabric tow loop',web,seq(0,TAU,42),seq(-1,1,4),
          'Recovery webbing','Aero',thick=.0025)
    for v in (-.76,.76):
        for j in range(4):
            a=.28+j*.16
            tube(tag+' strap lock stitch',[web(a,v),web(a+.081,v)],.00065,'Amber','Aero',5)

def sill_blade(s,y,v):
    t=clamp((.962-y)/2.176)
    # Rising lower blade rolls outboard below the mouths of both coolers.
    w=profile('body',y)[3]+.012
    h=.056+.062*sin(pi*t)**2+.056*t**4
    return (s*(w-.043*v+.020*sin(pi*v)*sin(pi*t)),y,.070+.009*abs(y)+h*v)

def skirt(s):
    tag=halfname(s)
    def foot(y,v):
        w=profile('body',y)[3]; return (s*lerp(.66,w+.010,v),y,.065+.010*(1-v)+.008*abs(y))
    patch(tag+' floor edge / venturi sill',foot,seq(-1.214,.962,52),uniform(6),CARBON,'Aero',(0,0,1),.008)
    patch(tag+' swept rocker blade',lambda y,v:sill_blade(s,y,v),seq(-1.214,.962,68),uniform(10),CARBON,'Aero',(s,0,0),.005)
    patch(tag+' blade upper return',lambda y,t:mix3(sill_blade(s,y,1),side(s,y,.11),t),seq(-1.214,.962,68),uniform(4),CARBON,'Aero',(0,0,1),.003)
    for k,y in enumerate([-.93,-.57,-.17,.21,.56,.81]):
        shell(tag+' floor turning vane '+str(k),[(s*.74,y+.07,.055),(s*.96,y,.057),(s*.947,y+.004,.128),(s*.74,y+.07,.119)],(0,.006,0),CARBON,'Aero')
    if s<0:
        box('Keel / underbody',(0,.37,.068),(1.36,3.44,.060),CARBON,'Body',.014)
        # The flat floor ends at the diffuser inlet. The lower sacrificial
        # skid plank and its radiused edges are visible in the elevations.
        box('Underfloor skid plank',(0,.23,.034),(1.24,3.04,.022),CARBON,'Aero',.008)

def cabin_panel(name,s,func,material,group,opened=False):
    ob=patch(halfname(s)+' '+name,func,uniform(44),uniform(18),material,group,(s*.35,0,1),.003)
    if material==GLASS:
        # One dyed surface per pane keeps the cockpit legible through the
        # solid laminate. Separate material slots also survive GLB export.
        ob.data.materials.append(MAT[INNER_GLASS])
        ob.modifiers[-1].material_offset=1
        ob.modifiers[-1].material_offset_rim=1
    if s<0 and opened: LEFT_OPEN.append(ob)
    return ob
def wind_end(t): return .245+.47*t**2.25
def cab_rear(t): return -.460+.070*t
def vented_fairing(s, aft_edge):
    """Cut a submerged inlet into the sail, with a floor descending rearward."""
    tag=halfname(s)+' sail'
    fore,aft=-.818,-1.044
    mid=.37
    def skin(name,start,end,t0,t1):
        patch(tag+' '+name,lambda u,t:cab(s,lerp(start(t),end(t),u),t),
              uniform(32),seq(t0,t1,12),PAINT,'Body',(s,0,1),.003)
    skin('aft fairing',lambda t:-1.73,lambda t:aft,0,1)
    skin('front fairing',lambda t:fore,lambda t:aft_edge(t)-.002,0,1)
    def width(u):
        return .011+.080*ramp(u)**1.5
    for edge in (-1,1):
        def flank(u,v):
            return cab(s,lerp(fore,aft,u),lerp(mid+edge*width(u),0 if edge<0 else 1,v))
        patch(tag+' duct shoulder',flank,uniform(30),uniform(18),PAINT,'Body',(s,0,1),.003)
    def floor(u,v,depth):
        t=mid+width(u)*v
        p=Vector(cab(s,lerp(fore,aft,u),t))
        return p-Vector((s*.90,0,.44))*(.001+.025*u**1.55)*depth
    patch(tag+' NACA ramp',lambda u,v:floor(u,v,1),uniform(28),seq(-1,1,6),
          CARBON,'Aero',(s,0,1))
    for edge in (-1,1):
        patch(tag+' duct sidewall',lambda u,d:floor(u,edge,d),uniform(28),[0,1],DUCT,'Aero')
    patch(tag+' inlet throat',lambda v,d:floor(1,v,d),seq(-1,1,8),[0,1],DUCT,'Aero')
    tube(tag+' inlet return lip',[floor(1,v,0) for v in seq(-1,1,15)],.0023,CARBON,'Aero',8)
    return True

def canopy(s):
    tag=halfname(s)
    # Separate glazing, roof rail, broad windscreen print band and rear quarter panel.
    def quarter_back(t):
        return -.525-.255*ramp(clamp((t-.49)/.46))
    def aft_edge(t):
        t=clamp((t-.475)/.485)
        return quarter_back(.475+t*.485)
    if not opt(tag+' submerged canopy inlet',vented_fairing,s,aft_edge):
        cabin_panel('Engine spine fairing',s,lambda u,t:cab(s,lerp(-1.73,aft_edge(t)-.002,u),t),PAINT,'Body')
    patch(tag+' fairing tail return',lambda t,d:mix3(cab(s,-1.73,t),top_point(cab(s,-1.73,t)[0],-1.83),d),
          uniform(20),uniform(6),PAINT,'Body',(0,-1,1),.003)
    for ta,tb,material,title in [(0,.475,PAINT,'Sail roof shoulder'),(.475,.960,GLASS,'Rear quarter glass'),(.960,1,BLACK,'Quarter window sill')]:
        def quarter(u,v):
            t=lerp(ta,tb,v);return cab(s,lerp(aft_edge(t),cab_rear(t)-.003,u),t)
        cabin_panel(title,s,quarter,material,'Glass' if material==GLASS else 'Body',True)
    pts=[cab(s,aft_edge(t),t) for t in seq(.475,.96,28)]
    gasket=tube(tag+' quarterlight trailing seal',pts,.0045,BLACK,'Glass',8)
    if s<0:LEFT_OPEN.append(gasket)
    cabin_panel('Roof dome',s,lambda u,v:cab(s,lerp(cab_rear(v*.413),wind_end(v*.413),u),v*.413),PAINT,'Body',True)
    cabin_panel('Door top rail',s,lambda u,v:cab(s,lerp(cab_rear(.413+v*.042),wind_end(.413+v*.042),u),.413+v*.042),BLACK,'Glass',True)
    def doorwin(u,v):
        t=lerp(.455,.933,v)
        return cab(s,lerp(cab_rear(t)+.026,wind_end(t)-.039,u),t)
    cabin_panel('Side window',s,doorwin,GLASS,'Glass',True)
    for title,fun in [
        ('B pillar',lambda u,t:cab(s,lerp(cab_rear(t),cab_rear(t)+.026,u),t)),
        ('A pillar',lambda u,t:cab(s,lerp(wind_end(t)-.039,wind_end(t)+.014,u),t))]:
        cabin_panel(title,s,lambda u,v,fun=fun:fun(u,lerp(.450,1,v)),CARBON,'Body',True)
    cabin_panel('Window sill frame',s,lambda u,v:cab(s,lerp(cab_rear(.933+v*.067),wind_end(.933+v*.067),u),.933+v*.067),BLACK,'Glass',True)
    # Front bonded screen full-width halves meet at the car centreline.
    cabin_panel('Windscreen',s,lambda u,t:cab(s,lerp(wind_end(t)+.004,1.15,u),t),GLASS,'Glass')
    if s<0:
        tube('Bonded windscreen centre seam',[displaced(lambda y,t:cab(1,y,t),y,0,.002,(0,0,1))
             for y in seq(wind_end(0),1.15,58)],.003,OPTIC,'Glass',8)
    tube(tag+' windscreen header seal',[cab(s,wind_end(t)+.004,t) for t in uniform(48)],.0035,OPTIC,'Glass',8)
    for side_idx in (0,1):
        v=side_idx
        pts=[doorwin(u,v) for u in uniform(42)]
        ob=tube(tag+' window rubber extrudate',pts,.0040,DUCT,'Glass',8)
        if s<0: LEFT_OPEN.append(ob)
    # Coaming has a front bow, clear perimeter and flush rivets.
    pts=[cab(s,y,.988) for y in seq(-.48,1.15,78)]
    ob=tube(tag+' screen bonding flange',pts,.009,BLACK,'Glass')
    if s<0: LEFT_OPEN.append(ob)
    for y in seq(-.44,.66,10):
        opt(tag+' canopy rivet',bolt,tag+' glazing rivet',cab(s,y,.957),(s,0,.28),.005,'Glass')

def engine_extractors(s):
    for j in range(7):
        yy=-1.60+j*.106
        x=.270+.024*j
        p=top_point(s*x,yy)
        patch('Engine heat extractor',lambda u,v,p=p:(p[0]+s*.103*u,p[1]+.026*v,p[2]+.005+.009*v),uniform(3),uniform(2),BLACK,'Aero',(0,0,1),.004)

def scoop_fin():
    # A tapered carbon airbox with raked cheeks, chamfered corners and a
    # rectangular rolled throat. Its crest stays below the wing endplates.
    stations=[(-.68,.034,.965,1.095),(-.49,.052,1.006,1.210),
              (-.395,.062,1.025,1.263),(.119,.067,1.069,1.267),(.159,.074,1.069,1.265)]
    section=[(-.82,0),(.82,0),(1,.12),(.86,.90),(.71,1),(-.71,1),(-.86,.90),(-1,.12)]
    def ring(st,shrink=1):
        y,w,b,t=st
        return [(w*x*shrink,y+.016*(v-.5),lerp(b,t,.5+(v-.5)*shrink)) for x,v in section]
    rings=[ring(st) for st in stations]
    r=rings[-1];inner=ring(stations[-1],.93)
    rings.extend([inner,[(x*.68,y-.056,1.163+(z-1.163)*.76) for x,y,z in inner],
                  [(x*.59,y-.164,1.160+(z-1.163)*.72) for x,y,z in inner]])
    vs=sum(rings,[]);n=len(r)
    fs=[(i*n+j,(i+1)*n+j,(i+1)*n+(j+1)%n,i*n+(j+1)%n) for i in range(len(rings)-1) for j in range(n)]
    bevel(mesh('Roof induction / faceted airbox',vs,fs,CARBON,'Body'),.0017,2)
    mesh('Airbox deep throat',rings[-1],[tuple(reversed(range(n)))],DUCT,'Aero')
    tube('Intake mouth edge',r,.0021,'Cut carbon plies','Aero',8,True)
    # Fair the fin into the engine lid with a broad root and narrow dorsal ridge.
    # y, root half-width, root z, crest z
    spine=[(-2.15,.075,.635,.681),(-1.85,.116,.703,.889),(-1.52,.153,.732,1.049),
           (-1.17,.170,.793,1.101),(-.87,.147,.870,1.132),(-.66,.119,.934,1.176),
           (-.45,.093,1.003,1.260),(-.35,.072,1.038,1.263)]
    def fin_side(s,y,v):
        widths,base,crest=[np.interp(y,[p[0] for p in spine],[p[j] for p in spine]) for j in (1,2,3)]
        x=lerp(widths,.012,v**.65)
        z=lerp(base,crest,v)
        if y < -1.46:
            blend=aft_blend(y)
            t=clamp((y+2.15)/.69)
            # Bury one narrow root in the carrier. Its crown runs out into
            # the deck before the heel, eliminating the two exposed feet.
            carrier=central(1,y,0)[2]
            if y>=-1.73:
                carrier=max(carrier,cab(1,y,0)[2])
            elif y>-1.83:
                carrier=lerp(central(1,-1.83,0)[2],cab(1,-1.73,0)[2],(y+1.83)/.10)
            heel=carrier-.010
            x=lerp(x,.010+(.007+.043*t)*(1-v)**3.4,blend)
            z=lerp(z,lerp(heel,lerp(heel-.002,crest,ramp(clamp(t/.23))),v),blend)
        return s*x,y,z
    ys=sorted(set(seq(spine[0][0],spine[-1][0],54)+[p[0] for p in spine]))
    ys=sorted(set(ys+seq(-2.15,-1.51,48)))
    rear_group('Shark fin',patch,'Dorsal ridge cap',lambda y,t:mix3(fin_side(-1,y,1),fin_side(1,y,1),t),ys,[0,1],CARBON,'Aero',(0,0,1),.002)
    def crest_ink(y,u):
        x,yy,z=mix3(fin_side(-1,y,1),fin_side(1,y,1),u)
        return x,yy,z+.0011
    rear_group('Shark fin',graphic,'Dorsal orange trailing edge',crest_ink,
               [(-2.119,.50),(-2.056,.18),(-1.703,.27),(-1.614,.50),(-1.703,.73),(-2.056,.82)],PRIMARY)
    for s in (-1,1):
        rear_group('Shark fin',patch,halfname(s)+' dorsal fin fairing',lambda y,v:fin_side(s,y,v),ys,uniform(16),PAINT,'Body',(s,0,1),.003)
        # Scoop sides carry their own split flash, above the fairing.
        def cheek(y,v):
            # Map directly onto the flat cheek between the two bevels.
            yvals=[row[0] for row in stations]
            w,b,t=[np.interp(y,yvals,[row[j] for row in stations]) for j in (1,2,3)]
            return (s*(lerp(w,.86*w,v)+.001),y+.016*(lerp(.12,.90,v)-.5),lerp(b,t,lerp(.12,.90,v)))
        graphic('Airbox orange blade',cheek,[(.132,0),(.058,1),(-.040,1),(.052,0)],PRIMARY,(s,0,0))
        graphic('Airbox teal blade',cheek,[(.029,0),(-.064,.76),(-.070,.28),(-.190,0)],SECONDARY,(s,0,0))
        def fin_ink(y,v):
            return displaced(lambda a,b:fin_side(s,a,b),y,v,.0017,(s,0,0))
        rear_group('Shark fin',graphic,'Dorsal trailing flash',fin_ink,
                   [(-2.115,.48),(-2.077,.93),(-1.650,.992),(-1.744,.958),(-2.033,.83)],
                   PRIMARY,(s,0,0),58)
        graphic('Shark fin orange bolt',fin_ink,[(-.49,.96),(-.67,.73),(-.99,.28),(-.85,.31),(-1.05,.09),(-.66,.41)],PRIMARY,(s,0,0))
        graphic('Shark fin teal bolt',fin_ink,[(-.83,.39),(-1.05,.23),(-1.34,.08),(-1.12,.31),(-.98,.40)],SECONDARY,(s,0,0))

def wiper_mirrors(s):
    tag=halfname(s)
    # Swept mounting shoe in the valley between the fender and screen.
    cx,cy,cz=top_point(s*.552,.706)
    shell(tag+' mirror mounting shoe',[(cx-s*.015,cy+.035,cz),(cx+s*.010,cy+.044,cz),
          (cx+s*.065,cy-.018,cz+.041),(cx+s*.042,cy-.043,cz+.041)],(0,-.012,0),CARBON,'Glass',.002)
    def ring(u,v):
        a=TAU*v
        k=sqrt(max(.002,1-u*u))*(1-.27*u)
        return (cx+s*(.060+.079*k*cos(a)-.019*u),
                cy-.072+.162*u+.012*k*cos(a),cz+.053+.022*k*sin(a)-.007*u)
    patch(tag+' carbon mirror nacelle',ring,uniform(24),uniform(36),outer_finish(),'Glass',thick=.0018)
    def mirror_label(u,v):
        return displaced(ring,.45+s*(u-.5)*.59,.16+(v-.5)*.13,.0015,(s,0,1))
    sticker(tag+' HALCYRA mirror',mirror_label,'HALCYRA',24,8,(s,0,1))
    ringpts=[ring(0,t) for t in uniform(36)[:-1]]
    mesh(tag+' rearview silver',[(x,y-.001,z) for x,y,z in ringpts],[tuple(range(len(ringpts)))],'Mirror','Glass')
    tube(tag+' mirror lip',ringpts,.0024,BLACK,'Glass',8,True)
    if s<0:
        pts=[cab(-1,y,lerp(.043,.095,t)) for t,y in zip(uniform(30),seq(1.095,.397,30))]
        pts=[(x,y,z+.011) for x,y,z in pts]
        tube('Monoblade wiper rubber',pts,.005,DUCT,'Glass')
        tube('Monoblade bowed spring',[(x-.003,y,z+.006) for x,y,z in pts[3:-3]],.004,BLACK,'Glass')
        pivot=cab(-1,1.104,.060)
        tube('Pantograph arm',[pivot,pts[8],tuple(Vector(pts[16])+Vector((0,0,.009)))],.0065,BLACK,'Glass')
        bolt('Wiper spindle',pivot,(0,0,1),.012,'Glass')

def wing():
    half=SPAN/2-.006
    def surface(x,t,upper=True):
        # Single closed section. Its aft face turns down towards the spectator,
        # so the upper-surface lettering follows the dipped trailing edge.
        q=abs(x/half)
        y=-1.504-.856*t-.018*q*q
        span=-.070*(1-ramp(clamp((q-.36)/.51)))
        if t<.42:
            camber=cubic(t/.42,1.100,1.102,1.108,1.120)
        elif t<.74:
            camber=cubic((t-.42)/.32,1.120,1.129,1.198,1.186)
        else:
            camber=cubic((t-.74)/.26,1.186,1.176,1.129,1.080)
        thickness=.044*sqrt(max(0,t))*(1-t)*(1.8-.5*t)
        # Keep the leading strip ahead of the axle and fair it into the new
        # section. The main chord has a closed 39 mm NACA thickness profile.
        fair=ramp(clamp((REAR-y)/.155))
        span=lerp(span,-.049*(1-q*q)**3,fair)
        camber=lerp(camber,1.100+.30*t*t*(1-t)+.025*t-.033*t**5,fair)
        foil=.195*(.2969*sqrt(t)-.1260*t-.3516*t*t+.2843*t**3-.1036*t**4)
        thickness=lerp(thickness,foil,ramp(clamp((REAR-y)/.035)))
        return x,y,span+camber+(thickness if upper else -thickness)
    def mainplane():
        # Common leading and trailing vertices keep the foil watertight.
        n=144; rings=[]
        for x in seq(-half,half,192):
            rings.append([surface(x,(1-cos(TAU*i/n))/2,i<=n//2) for i in range(n)])
        vs=sum(rings,[])
        faces=[(i*n+j,(i+1)*n+j,(i+1)*n+(j+1)%n,i*n+(j+1)%n)
               for i in range(len(rings)-1) for j in range(n)]
        faces.extend([tuple(range(n)),tuple(reversed(range(len(vs)-n,len(vs))))])
        # Increasing chord runs towards -Y on the upper surface.
        faces=[f[::-1] for f in faces]
        arc=np.r_[0,np.cumsum(np.linalg.norm(np.diff(rings[0],axis=0,append=rings[0][:1]),axis=1))]
        uv=[]
        for k,face in enumerate(faces[:-2]):
            j=k%n
            uv.extend((vs[a][0],arc[j if a%n==j else j+1]) for a in face)
        for face in faces[-2:]:
            uv.extend((vs[a][1],vs[a][2]) for a in face)
        ob=mesh('Rear wing / mainplane',vs,faces,CARBON,'Aero',True,np.asarray(uv)*WEAVE_REPEATS)
        if outer_finish()==PAINT:
            ob.data.materials.append(MAT[PAINT])
            for face in ob.data.polygons:
                if face.index<len(faces)-2 and face.index%n<n//2:
                    face.material_index=1
        for face in list(ob.data.polygons)[-2:]:face.use_smooth=False
    rear_group('Wing element',mainplane)
    def wordmark(u,v):
        x,y,z=surface(lerp(-.84,.84,u),lerp(.991,.750,v))
        return x,y,z+.0013
    rear_group('Wing lettering',sticker,'Wing upper surface / MIXAR',wordmark,'wordmark',128,24,(0,0,1))
    # The hook clears the leading edge and bears on top of the centre section.
    def mounting():
        mid=surface(0,.158)
        heel=surface(0,.222)
        yz=[(-1.385,.975),(-1.395,1.079),(-1.448,1.101),(-1.516,1.105),
            (mid[1],mid[2]+.022),(heel[1],heel[2]+.016),
            (heel[1],heel[2]+.002),(mid[1],mid[2]+.002),
            (-1.543,1.081),(-1.490,1.084),(-1.454,1.069),(-1.480,1.025)]
        shell('Central swan-neck / fin clevis',[(-.016,y,z) for y,z in yz],(.032,0,0),CARBON,'Aero',.0035)
        patch('Central swan-neck / bonded saddle',
              lambda t,x:(x,surface(x,t)[1],surface(x,t)[2]+.0035),
              seq(.148,.226,14),seq(-.032,.032,5),CARBON,'Aero',(0,0,1),.005)
        for x in (-.024,.024):
            x,y,z=surface(x,.19)
            bolt('Wing saddle screw',(x,y,z+.004),(0,0,1),.0045)
    rear_group('Central swan-neck',mounting)
    for s in (-1,1):
        rear_group('Wing endplates',wing_endplate,halfname(s),s)

def endplate_point(s,inset,y,z):
    # Retain the leading tab. Trim the aft panel and carry its graphics and
    # fasteners with it. The outboard face stays on the wing-span datum.
    aft=max(0.,REAR-y)
    fit=ramp(clamp(aft/.22))
    return (s*(SPAN/2-inset*(1-fit*4/11)),y+.020*aft,
            z+.075*(WING_TOP-z)*fit)

def wing_endplate(tag,s):
    endplate_louvres(tag,s)
    # Tapered endplate with rounded top corners, lower rear corner clipped.
    yz=[(-1.498,1.076),(-1.500,1.130),(-1.880,1.153),(-1.925,1.243),(-1.950,1.269),
        (-2.376,WING_TOP),(-2.399,1.267),(-2.399,.778),(-2.342,.667),(-1.921,.684),(-1.897,1.054)]
    contour=[]
    for a,b in zip(yz,yz[1:]+yz[:1]):
        contour.append(a)
        for t in sorted((y-a[0])/(b[0]-a[0]) for y in (REAR,REAR-.11,REAR-.22)
                        if min(a[0],b[0])<y<max(a[0],b[0])):
            contour.append((lerp(a[0],b[0],t),lerp(a[1],b[1],t)))
    inside=[endplate_point(s,.011,y,z) for y,z in contour]
    outside=[endplate_point(s,0,y,z) for y,z in contour]
    n=len(contour)
    # Split each skin at the gauge transitions so the aft inner face is
    # planar under the decals, even after tessellation.
    stations=[min(y for y,z in contour),REAR-.22,REAR-.11,REAR,max(y for y,z in contour)]
    faces=[]
    for lo,hi in zip(stations,stations[1:]):
        panel=[j for j,(y,z) in enumerate(contour) if lo-1e-8<=y<=hi+1e-8]
        faces.extend([tuple(reversed(panel)),tuple(j+n for j in panel)])
    faces.extend((j,(j+1)%n,(j+1)%n+n,j+n) for j in range(n))
    if s<0:faces=[f[::-1] for f in faces]
    bevel(mesh(tag+' wing endplate',inside+outside,faces,outer_finish(),'Aero'),.002)
    for face in [-1,1]:
        inset=-.001 if face==1 else .012
        fn=lambda y,z:endplate_point(s,inset,y,z)
        graphic(tag+' endplate orange chevron',fn,[(-1.950,1.250),(-1.962,1.018),(-2.389,.843),(-2.387,.781),(-2.215,.826),(-1.922,.947)],PRIMARY,(s*face,0,0))
        graphic(tag+' endplate lower teal',fn,[(-1.958,.889),(-2.127,.845),(-2.336,.676),(-2.190,.678)],SECONDARY,(s*face,0,0))
        sticker(tag+' MIXAR wing signature',lambda u,v:fn(-2.172+s*face*(u-.5)*.203,
                1.113+(v-.5)*.195),'wing',4,4,(s*face,0,0))
        if face<0:
            sticker(tag+' HALCYRA inner endplate',lambda u,v:fn(-2.18-s*(u-.5)*.242,
                    .953+(v-.5)*.036),'HALCYRA',16,5,(-s,0,0))
        sticker(tag+' wing scrutineering 63',lambda u,v:fn(-2.332+s*face*(u-.5)*.045,
                1.227+(v-.5)*.029),'digits',3,3,(s*face,0,0))
    for yy,zz in [(-1.962,1.245),(-2.369,1.252),(-1.950,.708),(-2.323,.698),(-1.941,.978),(-2.361,.897)]:
        bolt(tag+' endplate countersink',endplate_point(s,-.001,yy,zz),(s,0,0),.0058)
    for y,z in [(-1.540,1.101),(-2.268,1.138)]:
        bolt(tag+' wing pivot',endplate_point(s,-.001,y,z),(s,0,0),.008)

# The rear deck, lamp faces and diffuser share their trailing-edge datums.
TAIL_WIDTH=.901
DIFFUSER_WIDTH=.754
THROAT_Y=-1.986

def upper_edge(x):
    # A straight diagonal with a rounded shoulder that turns over the tyre.
    if x<.195:
        return .710+.016*sin(pi*x/.195)**2
    if x<.728:
        return .710+.273*(x-.195)
    t=clamp((x-.728)/(TAIL_WIDTH-.728))
    return cubic(t,.855509,.87125,.862,.779)

def lower_edge(x):
    q=x/DIFFUSER_WIDTH
    return .400-.082*q*q-.032*q**4-.229*q**16

def lower_y(x):
    return -2.359+.060*(x/DIFFUSER_WIDTH)**2

def lower_band(x):
    # 56 mm measured perpendicular to the trailing lip, including at its toe.
    q=x/DIFFUSER_WIDTH
    slope=-(.164*q+.128*q**3+3.664*q**15)/DIFFUSER_WIDTH
    width=.056/sqrt(1+slope*slope)
    return -width*slope,width

def tail_frame(s):
    tag=halfname(s)
    def upper(x,v):
        return s*x,station_y(-2.33,x),upper_edge(x)-.059*v
    def lower(x,v):
        dx,dz=lower_band(x)
        return s*(x+dx*v),lower_y(x),lower_edge(x)+dz*v
    def tint(fn,a,b):
        def strip(u,v):
            x,y,z=fn(u,lerp(a,b,v))
            return x,y-.0011,z
        return strip
    def light(fn,xs):
        # Measure across the arm face, including the tapered inboard bend.
        def band(x,v,width,stand):
            a=np.asarray(fn(x,0)); b=np.asarray(fn(x,1))
            p=a+(.485+(v-.5)*width/np.linalg.norm(b-a))*(b-a)
            return p[0],p[1]-stand,p[2]
        patch(tag+' arm lens surround',lambda x,v:band(x,v,.016,.0010),
              xs,[0,1],BLACK,'Lights',(0,-1,0))
        patch(tag+' arm lightguide',lambda x,v:band(x,v,.010,.0016),
              xs,[0,1],'Arm phosphor','Lights',(0,-1,0))
        def lens(x,v):
            return band(x,v,.012,.0032+.00065*sin(pi*v))
        patch(tag+' arm lens',lens,xs,uniform(6),'Smoked red lens','Lights',(0,-1,0),.0006)
    root=.255
    # At the spine, the same two edges turn through radiused corners.
    # v=0 is the exterior of the frame, v=1 the edge facing the aperture.
    def corner(top,t,v):
        x,y,z=(upper if top else lower)(root,v)
        xi=.153+.056*v
        end_z=.608 if top else .501
        zi=cubic(t,z,z+(-.006 if top else .004),end_z+(.039 if top else -.036),end_z)
        xx=cubic(t,s*x,s*x-.051,xi,xi)
        return s*xx,lerp(y,-2.346,ramp(t)),zi
    def waist(t,v):
        return mix3(corner(True,1,v),corner(False,1,v),t)
    def moulding(label,section,steps):
        n=(0,-1,0)
        patch(tag+' '+label,section,steps,uniform(3),outer_finish(),'Aero',n,.006)
        patch(tag+' '+label+' / teal reveal',tint(section,.79,.998),
              steps,[0,1],TRIM,'Livery',n)
        def reveal(u,d):
            x,y,z=section(u,1)
            return x,y+d,z
        patch(tag+' '+label+' / return edge',reveal,steps,[0,.016],CARBON,'Aero',thick=.002)
        patch(tag+' '+label+' / inner return',reveal,steps,[.016,.062],'Graphite arch liner','Aero',thick=.002)
    for name,fn,extent in [('upper arm',upper,TAIL_WIDTH),('lower arm',lower,DIFFUSER_WIDTH)]:
        opt(tag+' '+name,moulding,name,fn,seq(root,extent,100))
        top=name=='upper arm'
        def guide(x,v):
            return corner(top,(root-x)/.10,v) if x<root else fn(x,v)
        # Include the tangent station once. Each complete lens and guide is
        # a single mesh, all the way from the pod to the outboard shoulder.
        xs=seq(root-.057,root,24)+seq(root,.813 if top else .668,84)[1:]
        opt(tag+' '+name+' lamp',light,guide,xs)
    def knuckle_return(top,t,v):
        a=corner(top,t,0)
        x=abs(a[0])
        seat=(a[0],station_y(-2.33,x),upper_edge(x)) if top else (a[0],lower_y(x),lower_edge(x))
        return mix3(a,seat,v)
    for top,name in [(True,'upper knuckle'),(False,'lower knuckle')]:
        opt(tag+' '+name,moulding,name,lambda t,v:corner(top,t,v),uniform(24))
        opt(tag+' '+name+' outer return',patch,tag+' '+name+' outer return',
            lambda t,v:knuckle_return(top,t,v),uniform(24),[0,1],outer_finish(),'Aero',(0,-1,0),.003)
    opt(tag+' spine jamb',moulding,'spine jamb',waist,uniform(8))

    # Recess the outboard return behind the inner shoulder of the slick.
    # Its forward vertical portion is on the wheelhouse side of the tyre.
    head=upper(TAIL_WIDTH,1); toe=lower(DIFFUSER_WIDTH,1)
    controls=[head,(s*.892,-2.078,.742),(s*.687,-1.869,.725),(s*.650,-1.796,.687),
              (s*.641,-1.674,.547),(s*.641,-1.657,.291),(s*.642,-1.765,.157),
              (s*.651,-1.837,.077),(s*.780,-2.087,.061),toe]
    path=[]
    for j in (0,3,6):
        p=np.asarray(controls[j:j+4])
        path.extend(cubic(t,*p) for t in uniform(24)[int(j>0):])
    tube(tag+' wheelhouse aperture return',path,.011,CARBON,'Aero',10)
    tube(tag+' outboard teal piping',[(x,y-.007,z) for x,y,z in path],.0058,TRIM,'Livery',10)
    # A tapered outer sail grows from the haunch into the upper arm.
    def sail(t,v):
        y=lerp(-2.33,-1.442,t)
        x,yy,z=fender(s,y,1)
        gain=sin(pi*t)**.85
        return x-s*(.006+.027*v)*gain,yy,z+.005*v+gain*(.190*v-.004)
    patch(tag+' haunch sail',sail,uniform(64),uniform(6),outer_finish(),'Aero',(s,0,0),.006)
    def film(t,v):
        x,y,z=sail(t,v)
        return x+s*.0015,y,z
    graphic(tag+' sail orange cut',film,[(.19,.38),(.34,.89),(.53,.88),(.37,.72)],PRIMARY,(s,0,0))
    graphic(tag+' sail teal cut',film,[(.26,.24),(.38,.62),(.50,.67),(.41,.51)],SECONDARY,(s,0,0))
    for mat_key,x0 in [(PRIMARY,.831),(SECONDARY,.850)]:
        graphic(tag+' arm corner flash',tint(upper,.03,.75),
                [(x0,0),(x0+.015,0),(x0-.002,.85),(x0-.011,1)],mat_key,(0,-1,0))

def diffuser():
    def inlet(t,v):
        return .652*v,lerp(-1.35,THROAT_Y,t),lerp(.084,.062,ramp(t))
    patch('Venturi inlet pan',inlet,uniform(24),seq(-1,1,32),CARBON,'Aero',(0,0,1),.006)
    def ramp_skin(t,v):
        x=lerp(.652,DIFFUSER_WIDTH,ramp(t))*v
        exit_x=abs(v)*DIFFUSER_WIDTH
        return x,lerp(THROAT_Y,lower_y(exit_x),t),lerp(.062,lower_edge(exit_x),t*(.5+.5*t))
    patch('Diffuser / gull-wing ramp',ramp_skin,uniform(36),seq(-1,1,160),CARBON,'Aero',(0,0,1),.006)
    def fin(x):
        # Intersect the fin's straight longitudinal plane with the loft.
        def top(t):
            return ramp_skin(t,x/lerp(.652,DIFFUSER_WIDTH,ramp(t)))
        _,y,z=top(1)
        yz=[(top(t)[1],top(t)[2]-.002) for t in seq(.12,1,32)]
        heel=(y-.023,.069)
        tip=(y-.019,.043)
        sole=(y+.045,.042)
        yz.extend([(y-.010,z-.030),heel,tip,sole,(yz[0][0],.057)])
        shell('Diffuser / vertical strake',[(x-.003,yy,zz) for yy,zz in yz],
              (.006,0,0),CARBON,'Aero',.001)
        # Edge binding follows the exposed rear tip and wraps beneath it.
        edge_start=lerp(heel[0],y-.010,(.146-heel[1])/(z-.030-heel[1]))
        trim=[(edge_start-.0005,.146),(heel[0]-.0005,heel[1]),
              (tip[0]-.0005,tip[1]-.0005),(sole[0],sole[1]-.0005)]
        for (ya,za),(yb,zb) in zip(trim,trim[1:]):
            patch('Diffuser fin / teal tip',lambda t,u:(x+lerp(-.003,.003,u),lerp(ya,yb,t),lerp(za,zb,t)),
                  [0,1],[0,1],TRIM,'Livery',(0,-1,-.2))
    for x in (-.584,-.335,0,.335,.584):
        opt(f'Diffuser fin {x:+.3f}',fin,x)

def rain_light():
    y=lower_y(0)-.013
    box('FIA rain light / housing',(0,y,.346),(.069,.030,.091),BLACK,'Lights',.005)
    box('FIA rain light / mask',(0,y-.016,.346),(.056,.003,.077),DUCT,'Lights',.003)
    for row in range(5):
        for col in range(4):
            x=(col-1.5)*.013;z=.346+(row-2)*.0145
            cylinder('FIA rain LED',(x,y-.018,z),(x,y-.020,z),.0045,'Tail phosphor','Lights',16)

def exhaust_stack(s):
    x=s*.0875
    mid=.560
    face_y=-2.354
    n=96
    angles=seq(0,TAU,n)[:-1]

    def face_depth(dx,z):
        # Crown the weave across the pod and rake its face towards the sky.
        return face_y+.009*(dx/.075)**2+.12*(z-mid)

    def perimeter(row,a,inset):
        # A radial sample of one half of the 150 x 300 mm rounded rectangle.
        # Only the two corners away from the common waist have a radius.
        u,v=cos(a),sin(a)
        w=.075-inset
        h=w if row*v>0 else .075
        radius=.032-inset
        d=min(w/max(abs(u),1e-10),h/max(abs(v),1e-10))
        if row*v>0 and abs(d*u)>w-radius and abs(d*v)>h-radius:
            proj=(w-radius)*abs(u)+(h-radius)*abs(v)
            d=proj+sqrt(max(0,proj**2-(w-radius)**2-(h-radius)**2+radius**2))
        return d*u,mid+.075*row+d*v

    def housing():
        verts=[]; faces=[]; index={}
        def point(dx,z,depth):
            return x+dx,face_depth(dx,z)+depth,z
        def vertex(point):
            key=tuple(round(k,9) for k in point)
            if key not in index:
                index[key]=len(verts); verts.append(point)
            return index[key]
        for row in (-1,1):
            z=mid+.075*row
            # A short socket inside each cutout, a woven face, a rolled outer
            # shoulder and a deep cheek. Weld both face halves along the waist.
            rim=[]
            for radius,depth in ((.066,.026),(.066,0)):
                rim.append([point(radius*cos(a),z+radius*sin(a),depth) for a in angles])
            for inset,depth in ((.005,0),(.002,.001),(.0005,.003),(0,.006),(0,.137)):
                rim.append([point(*perimeter(row,a,inset),depth) for a in angles])
            for k,(ra,rb) in enumerate(zip(rim,rim[1:])):
                for i in range(n):
                    j=(i+1)%n
                    # No internal cheek or bevel across the shared face seam.
                    if k>=2 and all(abs(ra[t][2]-mid)<1e-8 for t in (i,j)):
                        continue
                    faces.append(tuple(vertex(p) for p in (ra[i],rb[i],rb[j],ra[j])))
        mesh(halfname(s)+' exhaust housing / woven carbon',verts,faces,CARBON,'Aero',True)

    opt(halfname(s)+' exhaust housing',housing)
    axis=Vector((s*.075,-1,.095)).normalized()
    across=Vector((1,s*.075,0)).normalized()
    up=axis.cross(across)
    def exhaust(z):
        base=Vector((x,face_depth(0,z),z))
        # The shell necks slightly towards the mouth. Its shallow outward and
        # upward cant exposes a strip of barrel even from the straight camera.
        profile=[(-.040,.062),(-.006,.064),(.012,.064),(.066,.0615),(.078,.062)]
        profile.extend((.078+.004*sin(a),.058+.004*cos(a)) for a in seq(0,pi,12)[1:])
        profile.extend([(.072,.054),(.053,.053),(.049,.0525),
                        (.047,.0500),(.045,.0495),(.042,.0500),(-.061,.047)])
        loops=[[tuple(base+axis*d+r*(across*cos(a)+up*sin(a))) for a in angles]
               for d,r in profile]
        faces=[(k*n+i,k*n+(i+1)%n,(k+1)*n+(i+1)%n,(k+1)*n+i)
               for k in range(len(loops)-1) for i in range(n)]
        pipe=mesh('Ceramic exhaust / barrel and rolled lip',sum(loops,[]),faces,
                  'Black exhaust ceramic','Aero',True)
        pipe.data.materials.append(MAT[DUCT])
        pipe.data.materials.append(MAT[STEEL])
        # The bright inner step is about 34 mm behind the rolled edge.
        for face in pipe.data.polygons:
            k=face.index//n
            if k>=len(profile)-7:
                face.material_index=2 if .045<=profile[k][0]<=.049 else 1
        mesh('Exhaust / bore termination',loops[-1],[tuple(range(n))],DUCT,'Aero')
    for z in (mid-.075,mid+.075):
        opt(f'{halfname(s)} exhaust at {z}',exhaust,z)

def rear():
    rear_group('Gull-wing diffuser',diffuser)
    rear_group('FIA rain light',rain_light)
    rear_group('Tail mechanics',tail_mechanics)
    for s in (-1,1):
        rear_group('X-frame and lights',tail_frame,s)
        rear_group('Exhaust stacks',exhaust_stack,s)

def tail_mechanics():
    # Recessed transaxle and cover flange inside the X-frame.
    vs=[];fs=[];n=12
    for y,w,h in [(-1.78,.153,.113),(-1.923,.172,.117),(-2.037,.132,.083),(-2.070,.109,.069)]:
        vs.extend((.80*w*cos(a),y-.007,.468+.82*h*sin(a)) for a in seq(0,TAU,n)[:-1])
    for i in range(3):
        fs.extend((i*n+j,i*n+(j+1)%n,(i+1)*n+(j+1)%n,(i+1)*n+j) for j in range(n))
    fs.append(tuple(range(3*n,4*n)))
    bevel(mesh('Sequential transaxle casting',vs,fs,'Graphite magnesium','Aero'),.005,2)
    for i in range(8):
        a=TAU*i/8
        tube('Cast gearbox stiffening rib',[(.121*cos(a),-1.917,.468+.091*sin(a)),
             (.089*cos(a),-2.061,.468+.061*sin(a))],.0055,'Graphite magnesium','Aero',7)
        bolt('Final drive cover screw',(.077*cos(a),-2.078,.468+.047*sin(a)),(0,-1,0),.006)
    for s in (-1,1):
        # Bearing carriers sit deep in the bay, outboard of the rain lamp.
        c=Vector((s*.115,-2.033,.471))
        cylinder('Differential bearing boss',c,c+Vector((s*.057,0,0)),.057,'Graphite magnesium','Aero',28)
        for z in (.358,.527):
            tube('Cast wishbone pickup web',[c+Vector((s*.014,0,0)),(s*.209,-2.068,z)],
                 .014,'Graphite magnesium','Aero',8)
            bolt('Pickup through bolt',(s*.220,-2.078,z),(0,-1,0),.009)
        start=Vector((s*.106,-2.001,.448));end=Vector((s*.704,REAR,.355))
        cylinder('Inboard halfshaft',start,end,.015,'Graphite magnesium','Aero',20)
        for t in (.12,.80):
            for j in range(5):
                q=t+j*.016
                cylinder('CV gaiter rib',start.lerp(end,q),start.lerp(end,q+.013),
                         .030+.005*sin(pi*j/4),RUBBER,'Aero',18)
        for z in (.358,.527):
            peak=(s*.683,REAR,z-.035)
            for yy in (-2.068,-1.860):
                joint=(s*.209,yy,z)
                tube('Rear wishbone',[joint,peak],.011,'Graphite magnesium','Aero',12)
                cylinder('Wishbone pickup',joint,(s*.232,yy,z),.017,BLACK,'Aero',16)

def drilled_rotor(tag,pt,off,s):
    # Four annular tracks of real through-bores, with an oxidised inner wall.
    vs=[];fs=[];walls=[];count=32;n=16
    for j in range(4):
        r0=lerp(.086,.203,j/4);r1=lerp(.086,.203,(j+1)/4);rm=(r0+r1)/2
        for i in range(count):
            a0=TAU*(i+.17*j)/count;a1=a0+TAU/count;am=(a0+a1)/2
            outer=[]; hole=[]; back=[]
            for k in range(n):
                theta=TAU*k/n;u=cos(theta);v=sin(theta);mx=max(abs(u),abs(v))
                outer.append(pt(off,rm+v/mx*(r1-r0)/2,am+u/mx*(a1-a0)/2))
                r=rm+v*.00215;angle=am+u*.00215/rm
                hole.append(pt(off,r,angle));back.append(pt(off-.007,r,angle))
            idx=len(vs);vs.extend(outer+hole+back)
            for k in range(n):
                q=(k+1)%n
                fs.append((idx+k,idx+q,idx+n+q,idx+n+k))
                walls.append((idx+n+k,idx+n+q,idx+2*n+q,idx+2*n+k))
    ob=mesh(tag+' perforated carbon ceramic friction face',vs,fs+walls,'Ceramic rotor','Wheels')
    ob.data.materials.append(MAT[DUCT])
    for poly in list(ob.data.polygons)[len(fs):]:poly.material_index=1

def wheel(s,front):
    yc=FRONT if front else REAR; w=TREAD[0 if front else 1]; xc=TRACK[0 if front else 1]/2
    tag=halfname(s)+(' front' if front else ' rear')
    def pt(off,r,a):
        return (s*(xc+off),yc+s*r*sin(a),RADIUS+r*cos(a))
    def revolved(title,section,material,n=128):
        vs=[pt(off,r,a) for off,r in section for a in seq(0,TAU,n)[:-1]]
        fs=[(j*n+k,j*n+(k+1)%n,(j+1)*n+(k+1)%n,(j+1)*n+k) for j in range(len(section)-1) for k in range(n)]
        # ring profile progresses counterclockwise in offset/radius space for tyre.
        ob=mesh(tag+' '+title,vs,[f[::-1] for f in fs],material,'Wheels',True)
        return ob
    h=w/2
    # 18-inch bead seat; pronounced shoulder fillets over a broad slick tread.
    sec=[(-h+.014,.223),(-h+.003,.239),(-h,.274),(-h+.001,.305),(-h+.005,.326),
         (-h+.013,.341),(-h+.026,.351),(-h+.044,.354),(-h+.068,.355),
         (h-.068,.355),(h-.044,.354),(h-.026,.351),(h-.013,.341),(h-.005,.326),
         (h-.001,.305),(h,.274),(h-.003,.239),(h-.014,.223),(-h+.014,.223)]
    # Keep the measured radius and section, assigning a narrow scrubbed shoulder
    # on the existing tread. The sidewalls keep their finer mould grain.
    sec[9:9]=[(h-.100,.355),(h-.072,.355)]
    tyre=revolved('moulded racing slick',sec,RUBBER,160)
    tyre.data.materials.append(MAT['Scrubbed tread'])
    if not front:
        tyre.data.materials.append(MAT['Inner shoulder rubber'])
    for face in tyre.data.polygons:
        if face.index//160==9:face.material_index=1
        if not front and face.index//160<=8 and face.center.y<REAR:
            face.material_index=2
    for r,off in [(.238,h-.002),(.315,h-.0025),(.322,h-.0035)]:
        revolved('sidewall mould seam',[(off-.0005,r-.0007),(off+.0002,r),(off-.0005,r+.0007)],RUBBER)
    revolved('18 in rim barrel',[(-h+.018,.215),(-h+.018,.230),(h-.012,.231),(h-.005,.235),(h,.233),(h,.225),(h-.013,.222),(-h+.018,.215)],BLACK)
    revolved('diamond turned rim lip',[(h-.0003,.233),(h+.0004,.2335),(h,.2340)],STEEL)
    def axial(name,off,length,r,mt,n=48):return cylinder(tag+' '+name,pt(off,0,0),pt(off+length,0,0),r,mt,'Wheels',n)
    revolved('carbon ceramic disc / ventilated barrel',[(h-.093,.086),(h-.093,.203),(h-.065,.203)],'Ceramic rotor')
    opt(tag+' cross-drilled brake face',drilled_rotor,tag,pt,h-.065,s)
    axial('rotor bell',h-.093,.031,.104,BLACK)
    for i in range(14):
        a=TAU*i/14
        bolt(tag+' rotor bobbin',pt(h-.063,.101,a),(s,0,0),.005,'Wheels')
    def cal(u,v):
        return pt(h-.044,.150+.065*v,lerp(-1.97,-1.16,u))
    patch(tag+' monobloc brake caliper',cal,uniform(24),uniform(5),STEEL,'Wheels',(s,0,0),.024)
    # Separate wheel fan vanes can be seen inside the cover's open centre.
    for i in range(14):
        a=TAU*i/14
        p=[pt(h-.035,.041,a),pt(h-.030,.096,a+.076),pt(h-.019,.097,a+.134),pt(h-.019,.041,a+.087)]
        shell(tag+' hub impeller vane',p,(-s*.014,0,0),BLACK,'Wheels',.0008)
    face=h+.001
    def cover(r,a):
        return pt(face-.022*(1-clamp((r-.076)/.181))**1.8,r,a)
    # Six independently removable sectors. Rectangular radial slots are true holes.
    for i in range(6):
        a=i*TAU/6;b=(i+1)*TAU/6
        def sector(r0,r1,t0,t1):
            patch(tag+' wheel disc sector '+str(i+1),lambda u,v:cover(lerp(r0,r1,v),lerp(a+.001,b-.001,lerp(t0,t1,u))),uniform(max(4,round(22*(t1-t0)))),uniform(5),CARBON,'Wheels',(s,0,0),.0024)
        sector(.076,.183,0,1);sector(.213,.256,0,1)
        sector(.183,.213,0,.145);sector(.183,.213,.80,1)
        def vent_lip(r,angle,t):
            return tuple(Vector(cover(r,angle))+Vector((-s*.008*t,0,0)))
        for radius in (.183,.213):
            patch(tag+' cover extraction slot return',lambda u,t:vent_lip(radius,lerp(a+.001,b-.001,u),t),
                  seq(.145,.80,18),[0,1],BLACK,'Wheels')
        for u in (.145,.80):
            patch(tag+' slot end return',lambda r,t:vent_lip(r,lerp(a+.001,b-.001,u),t),
                  [.183,.213],[0,1],BLACK,'Wheels')
        pts=[tuple(Vector(cover(r,a))+Vector((s*.0009,0,0))) for r in seq(.082,.253,14)]
        tube(tag+' turquoise sector index',pts,.00065,SECONDARY,'Wheels',6)
        dzus(tag+' aero cover quarter turn',cover(.247,a+.098),(s,0,0),.0045,'Wheels')
    revolved('aero disc edge protector',[(face-.002,.254),(face+.001,.256),(face-.001,.258),(face-.005,.256)],BLACK)
    revolved('hub lock collar',[(h-.041,.024),(h-.041,.048),(h-.028,.050),(h-.019,.043),(h-.019,.025)],BLACK)
    wheel_fittings(tag,s,cover,pt,h)
    axial('orange centre lock',h-.019,.013,.033,PRIMARY,12)
    axial('lock insert',h-.006,.001,.023,BLACK)
    revolved('safety circlip',[(h-.005,.016),(h-.004,.017),(h-.006,.018)],TI,48)
    for k in [0,pi]:
        def label(u,v):
            r=lerp(.278,.307,v)
            return pt(h+.0003,r,k+lerp(-.50,.50,u))
        sticker(tag+' ORIVANE sidewall stencil',label,'tyre',nu=52,nv=5,normal=(s,0,0))
    sticker(tag+' pressure stencil',lambda u,v:pt(h+.0004,lerp(.284,.299,v),lerp(.55,1.24,u)),'pressure',nu=30,normal=(s,0,0))
    sticker(tag+' compound index',lambda u,v:pt(h+.0004,lerp(.278,.294,v),lerp(-1.75,-1.40,u)),'compound',nu=18,normal=(s,0,0))
    sticker(tag+' caliper stencil',lambda u,v:pt(h-.042,lerp(.198,.210,v),lerp(-1.90,-1.34,u)),'brake',normal=(s,0,0))

# Compact outline subset for the printed markings. The script rasterises the
# outlines with NumPy; no system font paths or external images at build time.
GLYPHS=json.loads(zlib.decompress(base64.b85decode(
    'c-qCC*^=x!Zbkp4Bm7onix^1CZ=Pqj=jn#O#NmH8Ni0&7GV7e`XouYojZ;;b5=D`~#>NKkfBotYe)apmobvI@Fa7_I|NQu+gvs_HsaYx5'
    'WBfY)U-QQ)&ANBn{_%^~56$f#<{xEzLi^9{e;>d4!|M+5E#uq9&z`XQaVD-hY{8ykbHWPNKF%>z$7XE#sAsn|Y&kw^?KWZMqn2*<qxLZu'
    '`>5WnWAjI~ZrgPf+s9Yh^~MaHALYdM>(%3<^y}61Q8L!BitXdA5_8jRKCyf+JC^TdiR<Qs<-T5H9A08v&UoEo{I2mlF7bSx;(7gud9X1r'
    'XV^9$R^xM4;(M0kdggH-v$(HmjKd_xZR0uGJ08zrA6l^E`Tau;J3gO3^av{_wqPBrSc&h+5jJuC#Pw5-`zDKVB*jY1TRLK#ydGwY$;!+T'
    'j~Y*|F%cT`Be85GR#S?_HH?0+^oEIT&=&m>>vfpeIBiuQu@Qzz!}Q<vZ6Y<6NVDVB*@0E8V|lghV#7M0YxfANm(4MRuo+vhES0u}maXvs'
    'Vbh17@m$l6rPdxd^Vnl4cB@#6tv8lzw;5abd&Qn%3)d^m-?9?-A6sPEBeqT(XYm++*n-V5f9-k08dkA_Wh=J%3tO;!-uRr3_raSPi@Mpw'
    'n@GHg#2W~kViC4GCPtE&`NYg8W<Km0wmsQc#O+D%wyh{;EUd+%@BSC(COEg@hclZbvuT>M6T><-V+*!o&#=n%l<O(iQ;qwL&AV*d)V%4j'
    'xwBrD@hi`xtgK<%a}Vdx1H&2f64tRA^WEmt*fwD^cKm$=kUv@hq;1XcEIA&kdkPDWAb8k>M;<S$xq#sr+U6ggp?msph#7y#j4<)>9Bl1R'
    'Vo}%>*4pnShBtoJ6C2xI)9@W_5%o)o4QC^1+%>fo(Lb6z+*jg_rxb7Wj2Bnq{S>A>W&@9$ap<wRYwXc8wqm=?*lO*vV+*z0jHuLZTN9&T'
    'P!$(6qM=Ge%^uTJxTJ{AExIaET8Yj|RA$SL&-Eyrwy3+JEcfZrREeH~TgFRA^kgem#@)PpAqr%oMP@;VD=N64j0?)R9>?|AtIOG4O?NG}'
    'yOyU*(U`aHN=j_}VcVMzo3VV(a5ajnQCwA95#xRh361+J??;aqr=0Oz?L7?F+JM$@y^_OK3sGG>qIa_+I(IAa_p#Bs_4vNB_QpmR)>FIR'
    '*dxj^YvUOXrHyYazc$|Ch!jWFo+lBKmLs%y{;+3Q=X1{Ink!DeJHi^*?G6yfkO(ot`w`ZU;CO`hxg6JYSSiAC+xx>I{P7E-)CaPx7qU!0'
    'L6%31Ev$eXE!J=wOV|oxJV1yEgs7}-i#^uY`Vs!7OzcrWiq4vUAi`MV3KBFBpn(8A!g9ADCddB`N6_p*a25a1?L=Jcoj_(!L}nl|!;dOR'
    'Oh94@e|p5bE3A#e8fecskXJ)f!=<%(I04o%J0)Odj=AHt&TvB1h<O*52%(dR8t;twu%oIH#=b&Tv1H|S3C~!bS<0E1p7)q8kJt|I>?0~H'
    '?ZQASOPp9YmiDy$v5s&#f(weJ&h+-B&twR(HDb22^qr;uCPw4>6ql&PcEbf5n85hE@ptF%BSC22cizcZR^4*H4CW12>!7}g_7qpla_wjl'
    '6d7m_7uQi7+iSSK?rH@Tr?_0h<r*jsS5m-O1<Y0a9g52jH1~AD<L|>&{7G{aZPgD~5liL-5KKE)&cfxSgwsw`cteMMLtp_Zf7));w#Unj'
    'WZ9P+@hYbsJ67tlT=>u0h0}5LE4TGI-hZ<rfjcidw&QukcC06fQ2D@n6r4=#>6zTc4%Qf+#Fk~9Kmo9d0|GrEkphK)K<%xBl?9E!6^XDD'
    '(MXxkh-G6kbodQ9V%Qxh_0OgZPy%9iz|@~7v7OQp+vg;mT);`glpB81FgajU{4&zzg{F=$8rL36J+ZVCC?eSdU6tSh+SmhS$%V3r$|G{L'
    '=N^$|p)F98mIvw*P?uvXsEgmXt#jfzPh80fDjL@*M6w>4P9hSKsKQND5OXEMRC4n`W1ynS)@@5_JpY+uK00(}!Hh^%=I;+&!ig)WxPk%-'
    '%b+k&QDz=HI&)kH=~5w$D!AUTc1LC1B|OpCbOlagXSf25`5xm?IGBcp77FukqOb(|Dp&=5o!ATtV}Xy=C@jv7zC7+9D2(*3?~W7n1)7Wy'
    'HA7d%Zm7!$QMk^qe9mXOii668xJ+p4X(k~i;rbIHA}k@S5W?E~6<9$b(hJ<uL}P!xp|Q>LNnO^V2&Nssue$8+Y+fBMe(*2aZQ5+T+@>tc'
    '2mi8r;?zHAINz13B;scxt|oHhMEnIRcbm32J|XPP<sBH*CtH~O2`^czu~Y#Uyg-c*CLoe{%Nt3gI9SDz>dY~ZaJ20a$Is2Te3H@OE)TqA'
    'I4BLjWw^27)W&0md-Vtwz;%*P5@?B4Dlsq3sl_5b*3V-x3yxQqFCn!M@Q$!(nll`WNw|rCrv!&CELvgF&gj}6IFYi1Ww9%ZUBPq8_Z3{H'
    ';JUS$fUidCVT{Wdr-8?e$L_X-9namZ#G?AEwa8O&f9ZH#=3u82$9c-e$ic4Xcv+p@z)i%=u4Vq$3rB1>O57;z5X6?{tA8_)LV4LDS{A=9'
    '?Clt0U6zD==H-CZ4QdPiyIJn`w?CVa&LADzj8s{6+wjZbuKoM#3-B!3BY5kewE?dMG8~RP!Vx)jB5Ey8BoV!Z=nc?ZQJm=4qIo@b&g3AP'
    '6E%Bu_nkxWi0(bg6HOw@6NOi__bb{<EYN$jpIi&viWA)(6yWEBYpFzeA-ZR{mXqi%G5*T)Ria^Alw&?-G(VwvPkeK?{A~O@yzmJL*gmg('
    'e>lu`y<qG~gsNZ6eA+1Z9FUWw4}Kkoe>_kn&d&JRj^z}Y(eD#%uz~5g5p0tHeI?jNF8QQc{0i`n#ThS}rR+4zR{_3WJ}K`x>Xw@tIq5CH'
    '^LMYW0ln;eaVF=i1Zc+7131O5*!&jbFTB#i^A(=A@caeZsaqo>qDYhhn3>wi08j;5>jn5tzz4mTkBiyQJHXQi-39<O{yrId<NKXvvj@#~'
    '19$+^1@H<0FFybtMYB82HXPC4z0V!>NjgpUdOXM`2vx^%=i@44LV(TkWrgT^A)E4#$R?)@Imsq+*-knsq!XJkQxD4|fSJE%{_gzUA*-D0'
    '#G9{_6JZew?zlic6~D@dPC3zHyBjOSSdqa}!1QM-0yFjP@d5%@%U)qf*drizuPl%vC@V-|4;1!b*p@me5L#h_l$x7@Hl}?o&Vk1qxZnhB'
    'r?lsgQ4TldxUR5*)tI<tsmnS`&PhOfu?{%tY>j2}kBWB(v<>y)Oue{U!ICRxwq6G2W+pTPYcup!q4rVIZVU7cxztYE*iPHXD}8e-!qo?j'
    '1LMBuZciqit@!sBCg{~)GS?f)5g4~exIkMoo^=!P=M2)J1+ULDK00hmbw9bnXN?PfLaKg3o_<2kep09iE0?8w|4F(0lYKKHSpm+MC?S_L'
    'tITPuGC!ymC>76ls-;(<Zox7AUj@f}Ri6N~WmTU*T!FOY>*|yJCe<f@kA(8^|A&P1fr!cj8Oe^2NF`44{*IJ%M@%Oghl!l1!c<b4u60nf'
    '4xzA_fxWp;(MN#yJ<yZ9t$?qQ?Cycz9sr;`fWYwp1oj0m&~E~RvIB$s00#2E3=HaT4h-bmz~BxH>ra4Teg_P{sK31cLz3MI3>O1*JeVN)'
    'f)Vno9(QAg@}syxa^A03x&9g6T8MH&VP2?&D?Uj9?qkLKtk*#n^kPTeiyRqpWvt`j)&Jo=bF`{=a;eO2Kq_7Oue9sFrY|@im1w;x(q;D%'
    'g=$^}Se<a92b^dMfK}lfD{=0nQccCVSM4e`V-=g?drq}4s(C^+F9j~B;D=7l1MIBqJ5K>v2{yaNO3YOK8elTwzfsLJfTmK_RH~Xvg;lB0'
    'g||QP3<nf?!ec;(ERRB&s-WL$;}qskn76T#rl1h96bVXun=;u5P=m0)$JIMgb^zai*JCu6FKe;?m3^`-XhPXXT6PPJ?C_6z_n3|5FO+>4'
    'mb$vKzq^u=NTpCUS|6~{VUZl_-l6WD5av+$VeNu{w!=U0c87U5MEBh$2voT&IC)v{v!A<l;Gus}-E-ifQ{{7DqCbQc2r`zy0!n=eEp!n_'
    'OVee$oeutuwkv-}+x3;E%kP@5fbqk@{Nu{ta8g2;7M5~@Bf)6mqy#~cpt4%(*9wyf6RfDW6k1)W7%yfLXRA1E!&w_ndWkAF=YCU}$t9}D'
    'j|z0fnWL_n47C6p1?VrjGunWJ3`p25sl;^NdOR%GRoQKg&A4o#GRfv#IhkF#85MTrT`CoLMO>o<_p!N*&1bl-zG=^xSEGDpP~*mXGJ>^1'
    ')ENx50YgWwn#f%f@GfcW#gt-?B~q(%6$2%VhpAzP7e~SoiycuBOEaNuN<@$Z3Qbhq+U+YSc|@SjJ7&-_1bgs_=urf!K!}7wwNEA`L8Mf8'
    'M5RioXt&z(JMo<_nl9O>iWeOW{AOl+8C2aPD^;KZsZ@wm1${_?D#%a;nJvF8DST!*M+VCGx(guk7yTmBe7c0U8ZD3a&@;?RhFQrl@%aUx'
    'KR&NKhZ6C1W~8_-!F353QxG&Pd$Hu>Id%)S%#ev0?3l~LQbk<YbXF&AuTq|26{UC^?{Mu323JURh1%(%iEZUnPo3?!<ioy&qD;u@A%<*g'
    '7B`lV1jJ=j6b$8$k%Qc+AgZO^P6`Q~lv15mC?`c$p&$x{q7o=7fua&Vw~z<ODS@04qVI%4J~56&4wT3m&u<Hs@T+MPen;Bv`l=C4Wa+T{'
    '!>;-s^*c=;tMU;cC=z82PvGINa`+3}NaXMb$swvN7~q%-57<2d-Ux#Kv?@wU_XfO-PIE$2OnYZ*R%z;=pR&8H_GNMxuMBT4$aSSIX`&vx'
    'MDePA2`QPd%_3zYiYZC6Qnyp;ii#kl*9C!W5tZ|6J<uQ0M%z=Ye3v+`6iXfw$2VH<@*}BZ`lb#HDBLYbPSAuaNK4s<OOu^<Ku<JWrS+@Q'
    'X0|tM5Php40~8uEfZ$#BM?xYrR0t)(Xv9FnzNw!QOjn{&Cb7K}6v4Tvu0wy+yHRizkin!N<cOOTTW^Z&$Pt|)xU-2IwNY0gkuH29Uk*Dd'
    'vbu!Yv$%e2doYAg5(>nQ0%J!iSRytih=NFs{0CTZ!mUw*PlWj~FG(-XEn`c-gQWmJHYIohwRH=e81D)21^<n}el+Kd{rN8o?ecK5AbYHW'
    'g`hP%VNhqD%?|(9PP59;PKfN6NE2v)oBg=U+bTOb9sHtSWiKw5a}t~*@Y%ZMzpX(Z^MzQwyps4Dd)}oSbBVWQV34$=x-j+OaMo@9{W&)Z'
    'vYc}y>pt%LR?2IRqOD<F@jtFYeU!iP0XWxLjA5Q^*+Rat0uz?Y9!tHVJi6j#4cfz?J$l`V@<U~46{%E(=&4hE3AP_Y$`r#_uZ}I1r<Xm*'
    'JJol;=mS1Cy_1mVEw4u&n;@@i3<sz|qQfptm$=~F9tGBX0&_pp6d#0~1oa8f{%xdWC#8@G1}*?D@Blmy4JoU|0+B%pl3Oq2k0vfLksZ|^'
    'pm~iU1e%{H9{y>e_k5xDw4?UbMXCP4q0{OsE`8$DyyMd+POT4|T3&GK9hX7@2-JX}M;9msfh8BHjAo7B8~O-CsiX*hl;11Y2><|-Bz~pe'
    'x~Jc8MgqhURBA%N6#~4Rmz@G4-vva|$|Wd56?nI3qZEC6PvdVEfUwf~<FYq^kuENGs`*eUCi0QsSP=;r&9(+NX3!7@m@_&j4MF(gz~HKS'
    '(-glqN}k5&oxIPvj`RD>=QH=oP$?r1Y2(R^uQ0xXUajCI3zS!}O?A2KadGmqqF3PN3whVg&irev|KSJI@`HX%hmFZB`IQn8C^DL}k?JIh'
    'rU|)F&-96@uDe8t7L3HB_QF*{*h}OqNPuE1ftrP_DpLS_MvC8szWA=nQX8qW(o&*+6})6c((%Z$9ytRvGhJojCBt)unlKcGAA$P=bgi5K'
    'hj&93Q!)+DmFNykkgaXj6#hinNJd4`AQlW>%OFn;UdB<<`3#>3njD1fc~3mI1xRrr6U#CJs0=TbQN?6<p}-9g1x7+`B-{p3uq=duK^Uwe'
    'QMwjp`O(7kFC6f6ynJ8IhpeCGFQLOhD47d{hOm)@)h3h-gpP`C9UIA9P_jhoxCr-P$cbu2f|KbS)8v*i5S3RwIi-_ZpU1`}>9HVQ*!-$h'
    'o0VCz-0^*<+Tv7MoclV}m4@3ZRAim~c(XM)?@Dl63h{hCXlQ>lqmU%z<3V==OB|(hAUSCFOqC_0=E!uzxA7UxJjS>U_+(U`Z6Zw)j=&2v'
    'yzUgH?{x~pSCeEJbupcFK^k_Ix|kCCx^Qel?X+9^=2r5XE?aj?lBT1cI2?;!z7%?!+MG<iFA1rj?v^PBMqDP;Duo1FNPq?5?bM_Sad8*$'
    'Dr5duoPEaC^xDux<4=O$OT@o)ZZ*nYvjk?!R9zzp65iE#7X~3=^cb#MQ@P^ne5Ylnr43q|CT1hSZsRpn494CuAiSZ(HJ<-&Q5Up#ZL+&v'
    'q*IILJ}<f(Bstc)QW{d$zT$S3xZm#UxH-q|Il^d17@c{JWr_FUmTCJp8o`VTr`h-M0zTwDZaD6^VJU#>*Epf#o~hB5`VJp|*G>Cn!LxUF'
    '&2a{z4|gp$|6JnfK@MPVZh0<m9TkDiYbSCE-Mu$S+=~}SH?zEXqC)WW>R(j~(!<N!7fB`}M$1={iPx*B1}e;PrHDC`%?evnND2#urq$;&'
    'i-YOWLP&DDG;3(l#!7Wy+$x?XfCmh;Pj4=Gb9ezqoanSfI%k@6@6R|)zNnRx4C_pS=kW-$6>}cTKuulv-0W&jM7br`r4W~9=P|WU_;*4J'
    'mGIvtN1jb0N34$&%Y}|Q78m&|EL8AFA*+MZW7w1#sV?^DF(QgxJvM>PXRC!w6aI6uG-X+})yo|sxVksg7HaCf-bWya!wt^WZsZqACYZsV'
    '3iOuHP%iTXBTmo|j*}5;s8U{&$hX}mGkEFOK};S&OqmkhYrk^UfTzF*Y@EQx35>f0I4p6YXeX0Gq39JsYziiz2MrmA!4n#S1%sWpawUrZ'
    'Is>p6<1>P;ftd}=ys&@SbAgOy%k|)e^EI5V;dIUS8m$q`B*s%?7^ytu(Wq_oST#4N*TU(w$l#(p6GS#hMjM&gIGMK8oc0*U=ZpqWCnh>_'
    '3MX}0>fH0fld#k_NqF$8!DTO*^Hkf|exAX0FpKX8y5x26%Q_GS9Gi6aAR&15(6+ix*O9h1d41`j_>@OuS-Llt&9<$LUn?J^6Qt24TnAAs'
    'g$VRfkBV$1iXO{p<UPO5Eb$B;n?D!uSm8Me=Q<R4i~?V=tnZEBdPzabZovb4+K2XM)q%fC`!cxVSqHxHYKQ@(Ts#`QR%Xe6$)7=9_*~om'
    'z;)mohdgkaNt~P_Pi6W^n$0{qxrvuA>b&$7IVBe3Y!0KT#E=9{h1rto&w~f_ewa{b{ql8|$FX;rQUJ-&vN=xZ@+hLrB^>1zk4mdWMaJ^`'
    'l}wdqE2YkrJY7Ak22>D?&QBTQ`Ynd|RR)cqftHJuu0FF0ii1>&ell7+gq&Gu0g?0S8%v8B-g5ACoy{}PJDIsS73h<Sbfpuu;v_2Q=bn?N'
    '*POh3nUm8Vr8B7B7+mm=umYr90;=PkfNEx`Fr`X{_tNT_Um4gR2H9t6*RD1z7|;Zvln9D<wJQQDJFlQi`>vpzSSm%zj>_kBw)vJvuswdu'
    'pi3rX`CZUO8>&Q~o<ZU{3@~H1SvgnZ>B=OJM<09L``N+2;uk@f!kw3mRS0#?;}}MoDl^V`7kU%GrsyZ5_sckd6^N%;MfY|a9@$8m4MN7!'
    ')!##)7o2<$EamFR%lp!zkwoJ#3XKynIM8c0S0l%$oKOKzAr!_XUAzkZU2UJ$dc6hmR0m2rP%5*}^Ne4|igRPO>zZvL)#+~S2&WQSHcD3s'
    '{pn)7IWsUp5_C%{>gT0(JC`HVtDp8#zLi}7_fWp!`Rbn6$}1b`@7T!nP`KqUlx=T{q4GsBbmplQPe_JUiF}nJWhD|-3e%--=TIyWt32{l'
    'xsJX8m1QE^tWRem>g>t#y7zF^>wrezMZkWEgJ;he9^H>eemjrPt6$`|cz7d^HpVqI;d<`Pb(@sL_WTw<zm6i>jwa%Bg5+c!U-%ZKMhCFR'
    '>6?AD8(59p)apDi^Lc#Cr#wKb{1mj#L^sa#dw|w265Ti_CUmq94b^ZUzIvkM!UUYp2e>E2qH2=pbW8~K6FQtk6(#Y~66Z4|swuIvN0^0J'
    '6Nomk3rN}yC`n!<Ulvl|aXc$oBJ4V0*U8o16NmmvAQFb0u;gX80M#WloPZRP-t0=Y2!C1k0we-aBNi9{+F;i9dJosR*M01pb)TOl0>rEz'
    '5sdY>tOMQZLB8ri`P}P4<Nc47Fwf#pD0{tF54}_Mca~#P_5hxrQuSZ498Y%RD**O}-S~>-IQO=q@?bfL*4^eiRWATFP4C)6%0<<4KZTlp'
    'Pub6NN7<{L)kqJjp1`vzpigRkD$vt@U`@Gz)D2M0%IYSC;619|I}>K7f<WxH=N}N@+?lWRSOfBIEzI(bJ<2y<oxegig5VqXHKOmzId9g='
    '1nc&YOZeX6hE~etRSq#_5c-fm)Ls5C-!*f+ziW2=WDk`!tGr94q^4wz%DbCMji&uw@cjf`nOIv1aySu8r@x=)WzTlmh|~mh4s^yp;ts?6'
    '(O`owz-5$$t7g66RwuAmJoT&tq#spxVPx&N_<kI0Js+Ynz<H&?qt4#&x;6DIoHUOHwAEy^L}mQEShC}O%&?rhBzB$>dR#{?&7+o%?TjT3'
    'R|@&)JXI;Ai`&t>pA=9(DWbhUPAR@7L7}BO8FQwad>#Z1fCf**%MT6gBF+~FHVEx0c*s`(oXQ)2r@Z0d?3c<J%);t+z4gjJl{DWIFqB8&'
    '!Zj3sRK_4}3od6?#tQH&v;J<CF`=F#;9}vxaiMulNKS-|NH{A&IBQ`k%RHcxkoQWt$YsLWJ>N}OpqG+oE97&}pGgW0S7pqn`IdJZ9SufZ'
    'sfQ0-l>=-%?M;6$dFGemsxHCHaO1!Ga*)|7N7UOvNWat7xNYSPhaZ{<=ot1KO*eF_MnXe}PJ&@d)aw!*J&F2YBF{?YF7OpPg@n_dg^nTN'
    '973fZfA2Vwt$$xpg(&{WxWC~?jC`=oTV)^AWAEnX*_N;;FTu|OhPt!%&iqcH5lQb7B*D^8!IIJlwihknpA3fAd|y}jQZ%xjje?X>mkrDH'
    'x}&H-eomlrS~fghPqh3_@-QST<cyR)sf13-Epa?Yx48N|mFSR(nP`=9U=Ataq}Xe#O$(A-mPfo>LYCx*og{UASV-$dUe8=(vtVaOxUvd2'
    'vx$kNl{qRglcQvg&RmWBe6IMT=s&SJg`rBj%T1Xl=fl$ez3e1u^TYaewCBz0WvOS~ZMu%Y;Qh=aLkp+s6`KBvZ;Hb-$>ejc1m$FrUgM>m'
    'X>7(ijtv`!M1ZE(e-!`}ok7nT+A_}uE6&0xG)WiA-}Bttg0QrJhSz@z1ov8L@Tzd*m2GpfjZWO}iTgbfRh^*h6V#oKG*jn=sV2xepdiyh'
    '>OKAu-{Q=H@sH?~sIzr~>S_N62c3X&$3KMY1f6$;RK4FSb8llX!st?r_K3j`z;MD$w1@lDc-T+Q_!zIJA1K4*d@@;|Ox`D5Yo8pf^qFQ8'
    'Ks2Y(ZBHv5r)bcC$tj)m-=%q&jPIv-mWeyoN#3Z#D$u*4ta|xxsL*28&mG~v@xp(CrQS^0&K1r#6HL!EHOv`*3p3B?!NmDA(?nr$8l}F-'
    'nLj59$4PQ|q60fga84446A8eH-1Vf*`=qgIozg-gaMBQUB7<#%S(ejcZnnbqFN^lCmWRy`JI`UaSIcQH%knmqbK;c-F5xY%hAoaB+Rkks'
    ';Ni1@hZYPQcEA;|gH4v5b=lurfMgytD)%<xG^n@szyJOpIU*lk'
)))

class Ink:
    """Antialiased sign painter. Coordinates are in artwork space, bottom-up."""
    def __init__(self,w,h):
        self.w=w;self.h=h
        self.buf=np.zeros((2*h,2*w,4),dtype=np.uint8)
    def shape(self,paths,color):
        coords=[np.asarray(p,dtype=float)*2 for p in paths]
        a=max(0,int(min(p[:,1].min() for p in coords))); b=min(2*self.h,math.ceil(max(p[:,1].max() for p in coords)))
        for row in range(a,b):
            y=row+.5;xs=[]
            for p in coords:
                q=np.roll(p,-1,axis=0)
                ok=(p[:,1]>y)!=(q[:,1]>y)
                if np.any(ok):
                    l,r=p[ok],q[ok];xs.extend(l[:,0]+(y-l[:,1])*(r[:,0]-l[:,0])/(r[:,1]-l[:,1]))
            xs.sort()
            for left,right in zip(xs[::2],xs[1::2]):
                self.buf[row,max(0,math.ceil(left-.5)):max(0,math.ceil(right-.5))]=(*color,255)
    def poly(self,pts,col): self.shape([pts],col)
    def rect(self,x,y,w,h,col):
        self.buf[max(0,int(2*y)):max(0,int(2*(y+h))),max(0,int(2*x)):max(0,int(2*(x+w)))]=(*col,255)
    def circle(self,x,y,r,col):
        self.poly([(x+r*cos(a),y+r*sin(a)) for a in seq(0,TAU,180)[:-1]],col)
    def text(self,word,x,y,w,h,col,spacing=9,slant=0):
        paths=[]; advance=0
        for ch in word:
            if ch==' ':advance+=42+spacing;continue
            wid,contours=GLYPHS[ch]
            for contour in contours:
                arr=np.asarray(contour,dtype=float);arr[:,0]+=advance+slant*arr[:,1];paths.append(arr)
            advance+=wid+spacing
        if not paths:return
        total=np.concatenate(paths);lo=total.min(axis=0);ext=total.max(axis=0)-lo
        for cont in paths:cont[:]=(cont-lo)/ext*np.array([w,h])+np.array([x,y])
        self.shape(paths,col)
    def rgba(self):
        a=self.buf.astype(np.float32)/255.
        # Straight-alpha edges retain ink colour after antialiasing.
        v=a.reshape(self.h,2,self.w,2,4).mean(axis=(1,3))
        v[:,:,:3]/=np.maximum(v[:,:,3:4],.001)
        return v

PAPER=(239,241,242); INK=(20,23,28); CYAN=(56,212,235); GOLD=(251,196,27)
def ink_colour(role):
    return tuple(np.rint(255*srgb(LIVERY[role])).astype(int))

def emblem(p,x,y,w,h,col):
    # Two folded peaks share a valley to form the manufacturer's M.
    path=[(0,.04),(.19,.96),(.32,.96),(.51,.53),(.71,.96),(.83,.96),
          (1,.04),(.81,.04),(.70,.61),(.52,.23),(.47,.23),(.29,.61),(.18,.04)]
    p.poly([(x+w*u,y+h*v) for u,v in path],col)

SPONSOR_MARKS={
    # Split lightning, stepped signal, a cut quill, and a split hourglass.
    'ZEPHRYN': [[(.04,.51),(.52,.97),(.94,.97),(.56,.59),(.76,.59),
                 (.22,.03),(.34,.43),(.04,.43)]],
    'TORVALE': [[(.04,.08),(.23,.08),(.23,.43),(.04,.33)],
                [(.35,.08),(.54,.08),(.54,.70),(.35,.58)],
                [(.66,.08),(.91,.08),(.91,.97),(.66,.83)]],
    'QUILLON': [[(.06,.04),(.26,.59),(.95,.97),(.69,.46),(.39,.31),(.64,.64)]],
    'HALCYRA': [[(.02,.94),(.98,.94),(.55,.51),(.40,.61),(.61,.78),(.18,.78)],
                [(.02,.06),(.98,.06),(.77,.22),(.39,.22),(.59,.41),(.46,.50)]],
    'ORIVANE': [[(a,.06),(a+.14,.06),(a+.34,.94),(a+.20,.94)] for a in (0,.30,.60)],
}

def sponsor(p,name,w,h):
    ink=ink_colour('sponsor')
    for path in SPONSOR_MARKS[name]:
        p.poly([(5+x*h*.98,5+y*(h-10)) for x,y in path],ink)
    p.text(name,h*1.18,h*.17,w-h*1.18-8,h*.66,ink,12,.07)

def brand(p,x,y,w,h):
    # Wide, tracked, slightly oblique manufacturer wordmark.
    ink=ink_colour('team')
    p.text('MIXAR',x,y+.49*h,w,.48*h,ink,26,.14)
    p.text('RACING',x+.12*w,y+.02*h,.76*w,.26*h,ink,45,.12)
    p.rect(x+.012*w,y+.136*h,.075*w,h*.025,ink);p.rect(x+.913*w,y+.136*h,.075*w,h*.025,ink)
@lru_cache(None)
def art(key):
    dims={'race':(640,640),'brand':(768,200),'wing':(448,448),'emblem':(192,200),
        'tyre':(672,84),'pressure':(416,56),'compound':(190,60),'digits':(160,100),
        'jack':(208,68),'brake':(240,60),'screen':(480,246),
        'belt':(200,70),'switch':(350,400),'service':(380,74),'fuel':(188,80),'fire':(260,80),
        'crew':(768,164),'cutoff':(288,256),'extinguisher':(256,256),'barcode':(504,208),
        'wordmark':(1536,256),'tow':(256,240),'tow_aft':(256,240),'lamp63':(256,192)}
    w,h=(704,100) if key in SPONSOR_MARKS or key=='driver' else dims[key]
    p=Ink(w,h)
    if key=='race':
        p.circle(w/2,h/2,w*.492,ink_colour('roundel'))
        p.text('63',w*.142,h*.207,w*.712,h*.586,ink_colour('number'),-4,-.035)
    elif key=='brand':brand(p,8,8,w-16,h-16)
    elif key in SPONSOR_MARKS:sponsor(p,key,w,h)
    elif key=='driver':p.text('SATYAM',8,9,w-16,h-18,ink_colour('team'),16)
    elif key=='wing':
        emblem(p,w*.23,h*.33,w*.54,h*.57,ink_colour('team'))
        p.text('MIXAR',w*.055,h*.050,w*.89,h*.173,ink_colour('team'),20,.05)
    elif key=='emblem':emblem(p,3,3,w-6,h-6,ink_colour('team'))
    elif key=='tyre':
        if LIVERY is LIVERIES['blanc']:
            p.rect(0,0,w,h,PAPER)
        for x in (8,32,56):
            p.poly([(x,14),(x+13,14),(x+35,67),(x+22,67)],ink_colour('sponsor') if LIVERY is LIVERIES['blanc'] else GOLD)
        p.text('ORIVANE',105,17,540,48,ink_colour('sponsor'),13,.15)
    elif key=='pressure':p.text('COLD 1.65 BAR',4,6,w-8,h-12,GOLD,9)
    elif key=='compound':p.text('S2  /  DRY',3,8,w-6,h-16,PAPER,8)
    elif key=='digits':p.text('63',3,3,w-6,h-6,PAPER,0,.08)
    elif key=='crew':
        p.rect(0,0,w,h,INK)
        p.rect(0,0,8,h,ink_colour('primary'))
        p.text('63',24,30,143,103,PAPER,0,.06)
        p.rect(188,20,3,124,PAPER)
        p.text('SATYAM',216,34,521,95,PAPER,12)
    elif key in ('tow','tow_aft'):
        red=(228,39,37)
        p.rect(17,145,222,89,PAPER)
        p.text('TOW',34,160,187,58,red,2)
        arrow=[(104,151),(152,151),(152,79),(193,79),(128,9),(63,79),(104,79)]
        if key=='tow_aft':
            arrow=[(x-.63*(151-y),y) for x,y in arrow]
        p.poly(arrow,red)
    elif key=='cutoff':
        p.poly([(144,251),(284,5),(4,5)],PAPER)
        p.poly([(144,232),(267,15),(21,15)],(12,64,168))
        p.poly([(159,185),(107,103),(140,103),(110,35),(186,129),(152,129)],(251,51,40))
    elif key=='extinguisher':
        red=(217,31,39)
        p.circle(128,128,125,PAPER);p.circle(128,128,120,red);p.circle(128,128,102,PAPER)
        p.text('E',78,58,101,140,red)
    elif key=='barcode':
        p.rect(0,0,w,h,PAPER)
        p.text('TECH  /  63',22,153,238,37,INK,9)
        # Code 39 narrow/wide elements for *63*, with a quiet zone at each end.
        x=58
        for pattern in ('nwnnwnwnn','nnwwwnnnn','wnwwnnnnn','nwnnwnwnn'):
            for i,ch in enumerate(pattern):
                width=14 if ch=='w' else 6
                if i%2==0:p.rect(x,44,width,94,INK)
                x+=width
            x+=6
        p.text('VANTA  0063',22,10,171,23,INK)
    elif key=='wordmark':p.text('MIXAR',7,6,w-14,h-12,ink_colour('team'),19,.08)
    elif key=='lamp63':
        p.rect(0,0,w,h,INK)
        p.text('63',44,43,168,126,PAPER,0,.06)
        p.rect(15,13,w-30,9,(202,233,255))
    elif key=='jack':p.text('AIR JACK',3,5,w-6,h-10,PAPER,9)
    elif key=='brake':p.text('CC  /  63',3,5,w-6,h-10,PAPER,2)
    elif key=='screen':
        p.rect(0,0,w,h,(10,22,31));p.rect(8,8,w-16,h-16,(20,41,58))
        for i in range(17):p.rect(18+26*i,211,18,12,(51,227,121) if i<10 else ((253,183,21) if i<14 else (239,46,56)))
        for x in [144,334]:p.rect(x,30,2,151,(61,100,117))
        for y in [104,190]:p.rect(14,y,452,2,(61,100,117))
        p.text('N',185,54,105,112,PAPER)
        for txt,x,y,ww in [('RPM',25,162,56),('0',26,120,22),('SPEED',25,78,71),('0',26,40,23),('FUEL',352,162,71),('24.8',350,119,89),('TC',352,78,40),('3.5',350,38,69)]:
            p.text(txt,x,y,ww,17 if y in [162,78] else 29,CYAN if y in [162,78] else PAPER)
    elif key=='belt':
        p.rect(0,0,w,h,(38,38,39));p.text('6 POINT',7,10,w-14,h-20,GOLD,5,.16)
    elif key=='switch':
        for row,words in enumerate([('FUEL','IGN','FIRE'),('HEAT','WIPER','RESET'),('RAIN','LIGHT','FAN')]):
            for i,word in enumerate(words):p.text(word,i*112+15,70+row*113,81,21,PAPER,5)
    elif key=='service':p.text('VANTA  /  LMH  63',3,10,w-6,h-20,PAPER,15,.08)
    elif key=='fire':p.text('FIRE SYS',5,12,w-10,h-24,PAPER,10,.13)
    elif key=='fuel':p.text('FUEL',4,7,w-8,h-14,PAPER,10)
    im=make_image('Silkscreen / '+key,p.rgba(),'sRGB')
    m=mat('Ink / '+key,(.9,.9,.9),0,.25,.12)
    nt=m.node_tree;bs=nt.nodes.get('Principled BSDF')
    set_input(bs,'Coat Roughness',.12)
    node=nt.nodes.new('ShaderNodeTexImage');node.image=im;node.extension='CLIP'
    set_input(bs,'Base Color',source=node.outputs['Color']);set_input(bs,'Alpha',source=node.outputs['Alpha'])
    if key=='screen':
        set_input(bs,'Emission Color',source=node.outputs['Color']);set_input(bs,'Emission Strength',.55)
    elif key=='lamp63':
        # Only the narrow light guide along the lower edge emits.
        uv=nt.nodes.new('ShaderNodeTexCoord')
        split=nt.nodes.new('ShaderNodeSeparateXYZ')
        nt.links.new(uv.outputs['UV'],split.inputs[0])
        strip=nt.nodes.new('ShaderNodeMath');strip.operation='LESS_THAN'
        nt.links.new(split.outputs['Y'],strip.inputs[0])
        strip.inputs[1].default_value=23/h
        set_input(bs,'Emission Strength',source=strip.outputs[0])
        set_input(bs,'Emission Color',source=node.outputs['Color'])
    return m

@optional_feature
def sticker(name,fn,key,nu=24,nv=10,normal=None,group='Livery'):
    return patch(name,fn,uniform(nu),uniform(nv),art(key),group,normal,tex=True)
def badge_on_plane(name,x,y,z,w,h,s):
    sticker(name,lambda u,v:(x,y+s*(u-.5)*w,z+(v-.5)*h),'wing',4,4,(s,0,0))

def side_at_z(s,y,z,offset=.002):
    p=side(s,y,0);q=side(s,y,1);v=clamp((z-p[2])/max(.002,q[2]-p[2]))
    x,yy,zz=side(s,y,v)
    return (x+s*offset,yy,zz)

def liveries(s):
    tag=halfname(s)
    def flash(name,points,col):
        # The teal vinyl overlaps the orange at several forks. Separate
        # the layers and stop the applique at the crown-to-flank seam.
        def upper(x,y):
            w=profile('body',y)[3]
            return displaced(top_point,s*min(x,w-.001),y,.0031 if col==SECONDARY else .0017,(0,0,1))
        graphic(tag+' '+name,upper,points,col,density=50)
    # Each colour has a single sweep per panel. Leave the louvres,
    # triangular pressure outlets and side radiator mouth physically open.
    flash('bonnet orange blade',[(.224,2.296),(.257,1.883),(.309,1.693),(.326,1.561),
                                 (.492,1.151),(.393,1.546),(.367,1.595),(.383,1.579),(.315,1.882)],PRIMARY)
    flash('bonnet teal lightning',[(.260,2.222),(.330,1.860),(.403,1.552),(.494,1.328),
                                  (.519,1.208),(.469,1.562),(.429,1.602),
                                  (.459,1.590),(.373,1.848)],SECONDARY)
    def crown(y,t):
        return displaced(lambda a,b:fender(s,a,b),y,t,.0018,(0,0,1))
    # Short oblique cuts across the nose cap, and a separate narrow flash on
    # the inboard rail. No vinyl bridges the recessed extractor.
    graphic(tag+' light blade to canopy shard',crown,
            [(2.252,.135),(2.029,.439),(1.969,.943),(2.045,.787),(2.095,.495)],
            PRIMARY,density=64)
    graphic(tag+' fender top orange spear',crown,
            [(1.902,.308),(1.585,.208),(1.129,.134),(1.403,.248),(1.352,.243),(1.680,.336)],
            PRIMARY,density=56)
    graphic(tag+' extractor edge teal sliver',crown,
            [(1.986,.934),(1.728,.908),(1.394,.869),(1.332,.782),
             (1.415,.852),(1.806,.852)],SECONDARY,density=52)
    flash('sidepod shoulder lightning',[(.568,.792),(.662,.683),(.814,.146),
                                        (.759,.191),(.936,-.790),(.953,-1.035),
                                        (.785,-.442),(.680,.090)],SECONDARY)
    if LIVERY is LIVERIES['volt'] or LIVERY is LIVERIES['ember']:
        def shoulder_pin(y,v):
            return displaced(lambda a,b:fender(s,a,b),y,.865+.017*v,.0016,(s*.4,0,1))
        opt(tag+' shoulder pinstripe',patch,tag+' shoulder pinstripe',shoulder_pin,
            seq(-1.08,.78,80),[0,1],PIN,'Livery',(s,0,1))
    flash('haunch orange blade',[(.752,-.515),(.908,-.808),(.975,-1.215),
                                 (.879,-1.127),(.832,-.910)],PRIMARY)
    flash('haunch inside crest',[(.599,-2.082),(.647,-1.765),(.686,-1.462),
                                 (.852,-1.292),(.720,-1.369),(.616,-1.641)],PRIMARY)
    def sail(y,t): return displaced(lambda a,b:cab(s,a,b),y,t,.0022,(s*.55,0,1))
    graphic(tag+' engine cover orange blade',sail,[(-.552,.444),(-.740,.467),(-1.342,.878),
            (-1.120,.807),(-.793,.652)],PRIMARY,(s,0,1))
    graphic(tag+' engine cover teal blade',sail,[(-.866,.459),(-1.090,.547),(-1.536,.915),
            (-1.269,.785)],SECONDARY,(s,0,1))
    def flank(y,v):return displaced(lambda a,b:side(s,a,b),y,v,.0027,(s,0,0))
    def sideflash(name,points,col):graphic(tag+' '+name,flank,points,col,(s,0,0))
    sideflash('door number surround',[(.666,.988),(.503,.966),(.279,.766),
                                      (.458,.787),(.396,.219),(.660,.010),(.520,.371)],PRIMARY)
    sideflash('beltline teal blade',[(.491,.986),(.196,.898),(-.106,.786),
                                     (.023,.926),(-.071,.973)],SECONDARY)
    sideflash('nose cheek orange',[(1.785,.940),(1.940,.720),(2.304,.515),(2.145,.738)],PRIMARY)
    sideflash('nose cheek teal',[(1.805,.508),(1.905,.215),(2.299,.061),(2.075,.266)],SECONDARY)
    sideflash('haunch fold', [(-1.078,.983),(-1.225,.961),(-1.235,.281),(-1.156,.526)],PRIMARY)
    def rail(y,v):
        return displaced(lambda a,b:sill_blade(s,a,b),y,v,.0017,(s,0,0))
    graphic(tag+' rocker teal blade',rail,[(.489,.95),(.004,.91),(-1.112,.11),(-.737,.12)],SECONDARY,(s,0,0))
    sticker(tag+' door roundel',lambda u,v:side_at_z(s,.479+s*(u-.5)*.365,.353+(v-.5)*.365,.0044),'race',44,36,(s,0,0))
    sticker(tag+' door MIXAR RACING',lambda u,v:side_at_z(s,-.010+s*(u-.5)*.492,.300+(v-.5)*.112,.0041),'brand',42,16,(s,0,0))
    for label,key,y,z,w,h in [('door energy sponsor','ZEPHRYN',-.012,.198,.410,.061),
                               ('door tyre partner','ORIVANE',-.030,.412,.162,.029),
                               ('driver below window','driver',.125,.497,.145,.024)]:
        sticker(tag+' '+label,lambda u,v:side_at_z(s,y+s*(u-.5)*w,z+(v-.5)*h,.0046),
                key,36,10,(s,0,0))
    def haunch_label(u,v):
        return displaced(lambda y,t:fender(s,y,t),-1.312+s*(u-.5)*.270,
                         .832-(v-.5)*.096,.0051,(s*.65,0,1))
    sticker(tag+' TORVALE rear haunch',haunch_label,'TORVALE',36,10,(s,0,1))
    sticker(tag+' haunch badge',lambda u,v:flank(-1.257+s*(u-.5)*.078,.77+(v-.5)*.39),'emblem',12,12,(s,0,0))
    sticker(tag+' sail badge',lambda u,v:sail(-.55+s*(u-.5)*.080,.797-(v-.5)*.158),'emblem',12,12,(s,0,1))
    crew=sticker(tag+' canopy driver panel',lambda u,v:sail(-.194+s*(u-.5)*.309,.845-(v-.5)*.098),
                 'crew',22,8,(s,0,1))
    if s<0 and crew is not None:LEFT_OPEN.append(crew)
    # Coaming decals on the solid deck just outside the screen bond.
    for label,key,station in [('master switch','cutoff',.952),('fire system','extinguisher',.871)]:
        def coaming(u,v):
            return displaced(top_point,s*(.464-(v-.5)*.058),station+s*(u-.5)*.061,
                             .0015,(0,0,1))
        sticker(tag+' '+label+' symbol',coaming,key,8,8,(0,0,1))
    sticker(tag+' scrutineering seal',lambda u,v:side_at_z(s,.157+s*(u-.5)*.093,
            .415+(v-.5)*.038,.0031),'barcode',10,5,(s,0,0))
    if s<0:
        sticker('Bonnet roundel / 63',lambda u,v:displaced(top_point,(.5-u)*.418,1.700+(.5-v)*.418,.0014,(0,0,1)),'race',42,42,(0,0,1))
        sticker('Bonnet MIXAR RACING',lambda u,v:displaced(top_point,(.5-u)*.384,2.098+(.5-v)*.177,.0014,(0,0,1)),'brand',36,20,(0,0,1))
        roof_ink=PRIMARY if LIVERY is LIVERIES['works'] else PIN
        patch('Roof centre pinstripe',lambda y,u:displaced(lambda a,b:cab(1 if b>=0 else -1,a,abs(b)),y,u,.0015,(0,0,1)),seq(-.126,.241,30),seq(-.017,.017,6),roof_ink,'Livery',(0,0,1))

def surface_details(s):
    tag=halfname(s)
    # Bonnet triangular pressure bleed and twin rectangular vents under screen.
    def triangle(x,y): return displaced(top_point,s*x,y,.0021,(0,0,1))

    for i in range(4):
        y=1.51+.043*i; x0=lerp(.532,.446,clamp((y-1.319)/.377))
        path=[tuple(Vector(triangle(x,y))+Vector((0,0,-.017))) for x in seq(x0,profile('body',y)[1]-.010,7)]
        tube(tag+' bonnet bleed fin',path,.0024,BLACK,'Aero',8)
    # A sloped carbon inlet floor leaves a dark slot below the scuttle edge.
    def nostril(u,v):
        x=s*lerp(.037,.207,u)
        y=lerp(1.176,1.310,v)
        return displaced(top_point,x,y,-.042+.039*v,(0,0,1))
    patch(tag+' nostril intake ramp',nostril,uniform(8),uniform(8),CARBON,'Aero',(0,0,1),.003)
    def shoulder(y,u):return fender(s,y,u)
    def bonnet(y,x):return top_point(s*x,y)
    def captive(fn,u,v,r=.007):
        normal=surface_normal(fn,u,v,(s*.2,0,1))
        dzus(tag+' captive panel latch',Vector(fn(u,v))+normal*.0014,normal,r)
    for y in [1.00,1.205,1.865,2.035,2.246,-1.163,-1.42,-1.94,-2.19]:
        for u in ([.23,.89] if y<2.2 else [.18]):
            captive(shoulder,y,u)
    for y in [1.24,1.705,2.220,-1.185,-1.71,-2.20]:
        captive(bonnet,y,.305 if y>1.9 else (.362 if y>0 else .467))
    opt(tag+' shut lines',panel_gaps,s)
    # Flush door release on shoulder.
    p=fender(s,.352,.24)
    box(tag+' release pocket',(p[0],p[1],p[2]+.003),(.031,.099,.007),DUCT,'Body',.004)
    box(tag+' door pull',(p[0],p[1]-.003,p[2]+.007),(.013,.073,.006),STEEL,'Body',.002)
    n=surface_normal(lambda y,u:fender(s,y,u),.352,.24,(s,0,1))
    c=Vector(p)+Vector((0,.032,.010))
    cylinder(tag+' door release bezel',c,c+n*.002,.0095,BLACK,'Body',24)
    cylinder(tag+' release plunger',c+n*.002,c+n*.003,.0066,RED,'Body',20)
    if s>0:
        fn=lambda y,v:side(s,y,v)
        p=Vector(fn(-1.207,.72))
        n=surface_normal(fn,-1.207,.72,(s,0,0))
        cylinder('Dry break fuel socket',p-n*.005,p+n*.005,.037,BLACK,'Body',48)
        cylinder('Filler sprung cap',p+n*.005,p+n*.007,.029,STEEL,'Body',36)
        along=n.cross(Vector((0,0,1))).normalized()
        up=n.cross(along)
        for j in range(4):
            a=TAU*j/4+.35
            bolt('filler cap screw',p+n*.005+.033*(along*cos(a)+up*sin(a)),n,.0026,'Body')

def panel_gaps(s):
    tag=halfname(s)
    def seam(name,fn,ts):
        tube(tag+' '+name,[fn(t) for t in ts],.00165,DUCT,'Body',8)
    for y in (.812,-1.108):
        seam('clip joint across shoulder',lambda u:fender(s,y,u),uniform(40))
    seam('door forward joint',lambda v:side(s,lerp(.4605,.4755,v),v),uniform(24))
    seam('door sill joint',lambda y:side(s,y,.125),seq(-.551,.463,45))
    seam('door rear joint',lambda v:side(s,intake_bounds(v)[1]+.080,v),seq(.125,1,32))
    seam('engine lid to haunch',lambda y:fender(s,y,.008),seq(-2.308,-.797,68))
    seam('bonnet to fender',lambda y:fender(s,y,.008),seq(.825,2.308,64))
    seam('engine cover header',lambda t:cab(s,-.811-.048*t,t),seq(.04,.98,36))
    for yy in (-1.149,.9515):
        w=profile('cab',yy)[0]
        seam('deck service joint',lambda x:top_point(s*x,yy),seq(w,profile('body',yy)[1],22))

@optional_feature
def canopy_hinge(tag,s):
    # Two exposed knuckles on the roof rail and the joint that swings with them.
    def rail(y,t):
        return cab(s,y,t)
    line=[displaced(rail,y,.413,.0014,(s*.6,0,.8)) for y in seq(-.415,.275,32)]
    joint=tube(tag+' hinged canopy shut line',line,.0019,DUCT,'Glass',8)
    moving=[joint]
    for y in (-.285,.155):
        a=Vector(rail(y-.024,.413))
        b=Vector(rail(y+.024,.413))
        n=surface_normal(rail,y,.413,(s,0,1))
        a+=.003*n
        b+=.003*n
        moving.append(cylinder(tag+' hinge spindle',a,b,.0033,TI,'Glass',12))
        for u,v in [(0,.25),(.29,.71),(.75,1)]:
            moving.append(cylinder(tag+' hinge knuckle',a.lerp(b,u),a.lerp(b,v),.005,BLACK,'Glass',14))
        for t in (.392,.435):
            pos=Vector(rail(y,t))+n*.001
            moving.append(dzus(tag+' hinge leaf screw',pos,n,.004,'Glass'))
    if s<0:LEFT_OPEN.extend(ob for ob in moving if ob is not None)

@optional_feature
def shoulder_camera(tag,s):
    p=Vector(fender(s,-1.324,.73))
    base=p+Vector((0,0,.012))
    cylinder(tag+' rear camera stalk',p-Vector((0,0,.006)),base,.014,BLACK,'Body',16)
    c=base+Vector((0,0,.012))
    box(tag+' rear camera pod',c,(.041,.064,.032),CARBON,'Body',.007)
    for offset,r,depth,material in [(.031,.012,.005,BLACK),(.036,.008,.0018,OPTIC)]:
        q=c+Vector((0,-offset,0))
        cylinder(tag+' aft facing objective',q,q+Vector((0,-depth,0)),r,material,'Glass',24)

@optional_feature
def data_port(tag,s):
    fn=lambda y,v:side(s,y,v)
    y,v=-1.206,.76
    p=Vector(fn(y,v))
    n=surface_normal(fn,y,v,(s,0,0))
    along=Vector((0,1,0))
    along=(along-n*along.dot(n)).normalized()
    up=n.cross(along)
    def disc(label,offset,r,start,end,material,count):
        c=p+offset
        cylinder(tag+' '+label,c+start*n,c+end*n,r,material,'Body',count)
    disc('diagnostic receptacle',Vector((0,0,0)),.019,-.004,.004,BLACK,24)
    disc('data port insulating face',Vector((0,0,0)),.014,.004,.0048,DUCT,24)
    for j in range(5):
        a=TAU*j/5
        disc('diagnostic contact',.007*(along*cos(a)+up*sin(a)),.0014,.0048,.007,'Amber',10)
    for j in (-1,1):
        bolt(tag+' port flange screw',p+along*j*.016+n*.004,n,.0023,'Body')

@optional_feature
def endplate_louvres(tag,s):
    # Formed caps stand off the face over an open aft-facing slot.
    for j in range(3):
        y=-2.328
        z=.944+j*.022
        def cowl(u,v):
            lift=.0055*sin(pi*u)**.65*v
            return endplate_point(s,-.0006-lift,y+.12*u-.012*v,z+.009*v+.003*u)
        patch(tag+' endplate louvre lip',cowl,uniform(16),[0,1],CARBON,'Aero',(s,0,0),.0008)
        patch(tag+' endplate outlet shadow',lambda u,v:endplate_point(s,-.0006,y+.12*u-.012,z+.009+.003*u+.003*v),
              uniform(12),[0,1],DUCT,'Aero',(s,0,0))

@optional_feature
def wheel_fittings(tag,s,cover,pt,h):
    a=.37
    base=Vector(cover(.229,a))
    tip=base+Vector((s*.014,.003,0))
    cylinder(tag+' valve grommet',base,base.lerp(tip,.25),.0065,RUBBER,'Wheels',16)
    cylinder(tag+' valve stem',base.lerp(tip,.24),tip,.0031,TI,'Wheels',12)
    cylinder(tag+' valve cap',base.lerp(tip,.74),tip,.004,BLACK,'Wheels',8)
    # Hairpin passes through the centre-lock insert, with a sprung return leg.
    centre=Vector(pt(h-.005,0,0))
    path=[(-.020,-.007),(.013,.005),(.020,.010),(.019,.015),(.014,.017),
          (.010,.013),(.010,.009),(-.016,-.002)]
    tube(tag+' centre-lock retainer',[(centre.x+s*.0014,centre.y+y,centre.z+z) for y,z in path],
         .0015,TI,'Wheels',9)

def service_hardware(s):
    tag=halfname(s)
    canopy_hinge(tag,s)
    shoulder_camera(tag,s)
    if s<0:data_port(tag,s)
    # Flush annular air-jack coupling on the rear clip beside the cooler.
    if s<0:
        def socket_plane(u,v):
            return side_at_z(s,-1.182+s*(u-.5)*.067,.382+(v-.5)*.067,.0025)
        p=Vector(socket_plane(.5,.5));axis=surface_normal(socket_plane,.5,.5,(s,0,0))
        cylinder('Pneumatic lift fitting / surround',p-axis*.003,p+axis*.002,.024,BLACK,'Body',36)
        def ring(off,r):
            q=axis.cross(Vector((0,0,1))).normalized();v=axis.cross(q)
            return [p+axis*off+r*(q*cos(a)+v*sin(a)) for a in seq(0,TAU,36)[:-1]]
        rings=[ring(.002,.019),ring(.008,.016),ring(.008,.010),ring(.002,.009)]
        fs=[(i*36+j,i*36+(j+1)%36,(i+1)*36+(j+1)%36,(i+1)*36+j) for i in range(3) for j in range(36)]
        mesh('Air jack / quick connect ferrule',sum(rings,[]),fs,TI,'Body',True)
        sticker('Lift point stencil',lambda u,v:side_at_z(s,-1.182+s*(u-.5)*.075,.425+(v-.5)*.017,.002),
                'jack',10,4,(s,0,0))
    # Downward-facing lamp in a shallow shroud just over the race number.
    p=Vector(side_at_z(s,.48,.544,.003))
    box(tag+' number light shroud',p,(.019,.058,.014),BLACK,'Lights',.004)
    box(tag+' number light diffuser',p+Vector((s*.007,0,-.006)),(.010,.043,.003),
        'Warm white','Lights',.0015)
    tube(tag+' number panel LEDs',[p+Vector((s*.009,dy,-.007)) for dy in (-.016,.016)],
         .0013,'Headlamp phosphor','Lights',8)
    # Match the slim A-pillar: small lens, stepped bezel and a flush bracket.
    y=wind_end(.57)-.014;p=Vector(cab(s,y,.57))
    q=p+Vector((s*.007,.003,.003))
    box(tag+' canopy sensor shoe',q,(.018,.046,.015),BLACK,'Glass',.003)
    cylinder(tag+' sensor barrel',q,q+Vector((0,.025,.002)),.0085,BLACK,'Glass',20)
    cylinder(tag+' sensor objective',q+Vector((0,.025,.002)),q+Vector((0,.026,.002)),.0062,OPTIC,'Glass',20)
    if s<0:
        # Root on the painted roof shoulder. Tip remains within the fin height.
        p=Vector(cab(-1,-.205,.146))
        cylinder('Telemetry antenna ferrule',p,p+Vector((0,0,.012)),.010,BLACK,'Body',20)
        tube('Telemetry whip',[p+Vector((0,0,.010)),p+Vector((0,-.014,.059)),
             p+Vector((0,-.048,.124))],.0018,BLACK,'Body',8)

def cockpit_tub():
    box('Survival cell / floor',(0,.083,.178),(.990,1.68,.086),CARBON,'Interior',.034)
    for s in [-1,1]:
        def inner_wall(y,t):
            x,_,z=cab(s,y,1)
            return (lerp(x*.81,x,t),y,lerp(.196,z-.010,t))
        patch(halfname(s)+' monocoque inner sill',inner_wall,seq(-.64,1.11,53),uniform(10),CARBON,'Interior',(-s,0,0),.006)
        def bond(y,v):
            w,b,h=profile('cab',y);root=profile('body',y)[1]
            low=central(s,y,clamp((w-.013)/root))[2]
            return (s*(w-.005*(1-v)),y,lerp(low-.008,b,v))
        patch(halfname(s)+' bonded canopy land',bond,seq(-1.73,1.15,92),uniform(4),PAINT,'Body',(s,0,0),.004)
    box('Front footwell bulkhead',(0,.902,.375),(.69,.045,.38),CARBON,'Interior',.021)
    box('Seat bulkhead',(0,-.534,.488),(.845,.038,.51),CARBON,'Interior',.026)
    # Door hoops trace the inside of the glazing.
    pts=[tuple(Vector(cab(-1,-.334,t))+Vector((.017,0,-.023))) for t in seq(.99,0,24)]
    pts+= [tuple(Vector(cab(1,-.334,t))+Vector((-.017,0,-.023))) for t in seq(.027,.99,24)]
    tube('Main rollover hoop / continuous',pts,.018,STEEL,'Interior',14)
    for s in [-1,1]:
        tube('Main hoop foot',[(s*.495,-.334,.636),(s*.418,-.395,.225)],.019,CARBON,'Interior')
        rail=[(s*.409,.709,.265)]
        for y,t in [(.706,.85),(.396,.49),(-.334,.36)]:
            rail.append(tuple(Vector(cab(s,y,t))+Vector((-s*.022,0,-.032))))
        tube('Front cage diagonal',rail,.014,BLACK,'Interior')
    # Contoured bucket with flared shoulders and a raised thigh bolster.
    cx=-.125
    rows=[(-.391,.808,.090,.028),(-.380,.766,.123,.040),(-.329,.698,.197,.065),
          (-.301,.650,.185,.087),(-.254,.558,.144,.081),(-.209,.403,.148,.075),
          (-.145,.298,.161,.082),(-.074,.258,.167,.099),(.056,.251,.162,.101),
          (.189,.280,.145,.080),(.259,.309,.127,.037)]
    def seat_point(row,a):
        y,z,w,lip=row
        return (cx+w*a,y+lip*abs(a)**3*.71,z+lip*abs(a)**3)
    verts=[seat_point(row,a) for row in rows for a in seq(-1,1,22)]
    faces=[(i*23+j,(i+1)*23+j,(i+1)*23+j+1,i*23+j+1) for i in range(len(rows)-1) for j in range(22)]
    ob=mesh('Deep carbon competition seat',verts,faces,CARBON,'Interior',True)
    mod=ob.modifiers.new('Seat mould','SUBSURF');mod.levels=2;solid(ob,.006)
    for s in [-1,1]:
        tube('Seat edge piping',[seat_point(row,s) for row in rows],.005,'Suede','Interior')
    for i in range(2,10):
        aa,bb=rows[i],rows[i+1]
        patch('Seat upholstered pad '+str(i),lambda u,v:tuple(Vector(mix3(seat_point(aa,(u-.5)*1.69),seat_point(bb,(u-.5)*1.69),v))+Vector((0,.007,.010))),uniform(12),seq(.04,.96,4),'Suede','Interior',(0,1,1),.004)
    for s in [-1,1]:
        belt=[(cx+s*.078,-.356,.742),(cx+s*.088,-.272,.650),(cx+s*.075,-.190,.464),(cx+s*.039,-.088,.329),(cx+s*.015,-.049,.304)]
        path=[]
        for a,b in zip(belt,belt[1:]):path.extend(mix3(a,b,t) for t in uniform(5)[:-1])
        path.append(belt[-1])
        def web(u,v):
            p=path[min(len(path)-1,round(u*(len(path)-1)))];return (p[0]+.043*(v-.5),p[1],p[2])
        patch('Shoulder harness webbing',web,uniform(len(path)-1),uniform(3),'Harness textile','Interior',(0,1,1),.002)
        sticker('Harness woven label',lambda u,v:(cx+s*.085+(u-.5)*.038,-.257-(v-.5)*.014,.621+(v-.5)*.040),'belt',4,4,(0,1,1),'Interior')
        for edge in [-.019,.019]:
            tube('Seatbelt selvedge',[(x+edge,y+.0008,z+.0008) for x,y,z in path],.0008,BLACK,'Interior',5)
        tube('Lap harness anchor',[(cx+s*.158,-.123,.285),(cx+s*.073,-.046,.299)],.013,'Harness textile','Interior')
    cylinder('Harness rotary buckle',(cx,-.044,.293),(cx,-.043,.312),.026,TI,'Interior',36)

def instrumentation():
    cx=-.125
    # Low binnacle leaves the upper windscreen clear.
    def dash(u,v):
        x=lerp(-.447,.447,u);return (x,lerp(.415,.777-.16*abs(2*u-1)**2,v),.594+.023*sin(pi*v)-.042*abs(2*u-1)**2)
    patch('Instrument scuttle',dash,uniform(40),uniform(12),CARBON,'Interior',(0,0,1),.049)
    tube('Steering column',[(cx,.498,.530),(cx,.227,.491)],.025,BLACK,'Interior')
    shell('Wheel carbon front plate',[(cx+x,.221,z) for x,z in [(-.130,.570),(-.103,.606),(.105,.606),(.130,.575),(.107,.448),(.070,.405),(-.074,.405),(-.113,.448)]],(0,.028,0),CARBON,'Interior',.008)
    for s in [-1,1]:
        pts=[(cx+s*x,.231,z) for x,z in [(.087,.578),(.126,.580),(.145,.549),(.151,.493),(.144,.448),(.122,.431),(.089,.444)]]
        tube('Suede wheel grip',pts,.016,'Suede','Interior',16)
        box('Paddle shifter',(cx+s*.119,.268,.494),(.042,.009,.103),CARBON,'Interior',.004)
    for title,y,z,w,h in [('Wheel telemetry',.218,.538,.139,.070),('Dash repeater',.457,.649,.183,.084)]:
        box(title+' bezel',(cx,y+.008,z),(w+.015,.017,h+.016),DUCT,'Interior',.006)
        sticker(title+' TFT',lambda u,v,y=y,z=z,w=w,h=h:(cx+(u-.5)*w,y-.001,z+(v-.5)*h),'screen',4,4,(0,-1,0),'Interior')
        for i in range(13):
            x=cx+(i-6)*w/14;zz=z+h/2+.006
            cylinder(title+' shift LED',(x,y,zz),(x,y-.002,zz),.0028,'Signal green' if i<8 else ('Amber' if i<11 else 'Tail phosphor'),'Interior',10)
    for s in [-1,1]:
        for i,col in enumerate(['Safety vermilion','Amber','Signal green','Badge blue']):
            x=cx+s*.095;z=.572-i*.030
            cylinder('Wheel button surround',(x,.226,z),(x,.214,z),.009,TI,'Interior',18)
            cylinder('Wheel push button',(x,.214,z),(x,.210,z),.0066,col,'Interior',16)
        x=cx+s*.061;z=.440
        cylinder('Map selector',(x,.224,z),(x,.208,z),.014,TI,'Interior',14)
        cylinder('Knurled control',(x,.211,z),(x,.203,z),.0114,BLACK,'Interior',12)
        box('Selector index',(x,.202,z+.005),(.002,.002,.009),WHITE,'Interior',.0005)
    sticker('Wheel manufacturer mark',lambda u,v:(cx+(u-.5)*.036,.219,.461+(v-.5)*.028),'emblem',3,3,(0,-1,0),'Interior')
    # Switchboard faces the driver, next to the raised passenger-side sill.
    def switch(u,v):
        return (.220+(u-.5)*.198,.342+(v-.5)*.080,.448+(v-.5)*.206)
    patch('Service switchboard',switch,uniform(4),uniform(4),CARBON,'Interior',(0,-1,1),.014)
    sticker('Switchboard legends',lambda u,v:displaced(switch,u,v,.001,(0,-1,0)),'switch',4,4,(0,-1,0),'Interior')
    for j in range(3):
        for i in range(3):
            x,y,z=switch((i+.5)/3,(j+.38)/3)
            cylinder('Toggle bezel',(x,y,z),(x,y-.007,z+.002),.009,TI,'Interior',14)
            tube('Toggle paddle',[(x,y-.005,z),(x,y-.016,z+.009)],.0029,RED if i==2 and j==0 else BLACK,'Interior',8)
    for i in range(3):
        x=cx-.091+.082*i
        tube('Pedal arm',[(x,.756,.228),(x,.729,.314)],.008,STEEL,'Interior')
        box('Pedal foot plate',(x,.724,.317),(.048,.009,.083),TI,'Interior',.005)
        for j in range(3):
            for k in range(2):
                xx=x+(k-.5)*.019;zz=.316+(j-1)*.020
                cylinder('Pedal grip inset',(xx,.719,zz),(xx,.717,zz),.0043,DUCT,'Interior',10)
    cylinder('Extinguisher bottle',(.249,-.160,.266),(.249,.179,.266),.049,RED,'Interior',48)
    for y in [-.096,.102]:
        cylinder('Bottle restraint band',(.249,y,.266),(.249,y+.011,.266),.050,TI,'Interior',48)
    cylinder('Bottle head',(.249,.179,.266),(.249,.210,.266),.019,TI,'Interior')
    tube('Fire system hard line',[(.249,.209,.266),(.251,.235,.287),(.311,.295,.292),(.339,.495,.401)],.004,STEEL,'Interior')
    sticker('Bottle stencil',lambda u,v:(.249+.050*sin(lerp(-.99,.70,v)),.014+(u-.5)*.107,.266+.050*cos(lerp(-.99,.70,v))),'fire',10,12,(0,0,1),'Interior')

def cycles_devices(sc):
    sc.cycles.device='CPU'
    prefs=bpy.context.preferences.addons['cycles'].preferences
    for backend in ('OPTIX','CUDA','METAL','HIP','ONEAPI'):
        try:
            prefs.compute_device_type=backend
            devices=prefs.get_devices_for_type(backend)
            if any(d.type==backend for d in devices):
                # GPU only: a CPU in the mix makes the GPU wait for slow CPU tiles (8-vCPU cloud workers).
                for device in devices:
                    device.use=device.type==backend
                sc.cycles.device='GPU'
                # Denoiser and compositor on the GPU too (CPU OIDN left a cloud GPU idle ~75% of each frame).
                for owner,attr,value in ((sc.cycles,'denoising_use_gpu',True),(sc.render,'compositor_device','GPU')):
                    try:setattr(owner,attr,value)
                    except (AttributeError,TypeError):pass
                print(f'Cycles {backend}: '+', '.join(d.name for d in devices if d.use),flush=True)
                return
        except (TypeError,ValueError,RuntimeError):
            continue
    print('Cycles using CPU',flush=True)

def lamp_glow(sc):
    tree=bpy.data.node_groups.new('Studio / lamp halation','CompositorNodeTree')
    tree.interface.new_socket(name='Image',in_out='OUTPUT',socket_type='NodeSocketColor')
    layers=tree.nodes.new('CompositorNodeRLayers')
    layers.scene=sc
    glare=tree.nodes.new('CompositorNodeGlare')
    glare.inputs['Type'].default_value='Bloom'
    glare.inputs['Threshold'].default_value=1.65
    glare.inputs['Strength'].default_value=.23
    glare.inputs['Size'].default_value=.055
    output=tree.nodes.new('NodeGroupOutput')
    tree.links.new(layers.outputs['Image'],glare.inputs['Image'])
    tree.links.new(glare.outputs['Image'],output.inputs['Image'])
    sc.compositing_node_group=tree

def environment(filename, rotation, strength, paper=False, sun_lamp=False):
    path=Path(__file__).resolve().parent/'hdri'/filename if not PASTE else Path(filename)
    if not path.is_file():
        # Without the Poly Haven file, light with the studio HDRI that ships with Blender.
        path=Path(bpy.utils.system_resource('DATAFILES',path='studiolights/world'))/'studio.exr'
        print(f'[lighting] {filename} not found; using Blender\'s {path.name}',flush=True)
    world=bpy.data.worlds.new(Path(filename).stem)
    world.use_fake_user=True
    world.use_nodes=True
    nt=world.node_tree
    tex=nt.nodes.new('ShaderNodeTexEnvironment')
    tex.image=bpy.data.images.load(str(path),check_existing=True)
    tc=nt.nodes.new('ShaderNodeTexCoord')
    mapping=nt.nodes.new('ShaderNodeMapping')
    mapping.inputs['Rotation'].default_value[2]=math.radians(rotation)
    nt.links.new(tc.outputs['Generated'],mapping.inputs['Vector'])
    nt.links.new(mapping.outputs['Vector'],tex.inputs['Vector'])
    bg=nt.nodes.get('Background')
    nt.links.new(tex.outputs['Color'],bg.inputs['Color'])
    bg.inputs['Strength'].default_value=strength
    nt.links.new(bg.outputs[0],nt.nodes.get('World Output').inputs['Surface'])
    if sun_lamp:
        # Retain the photographed sky for the camera. On lighting rays the
        # aligned Sun supplies the energy of the disc, including in the coat.
        sky=nt.nodes.new('ShaderNodeVectorMath');sky.operation='MINIMUM'
        sky.inputs[1].default_value=(12,12,12)
        nt.links.new(tex.outputs['Color'],sky.inputs[0])
        nt.links.new(sky.outputs['Vector'],bg.inputs['Color'])
        photo=nt.nodes.new('ShaderNodeBackground')
        nt.links.new(tex.outputs['Color'],photo.inputs['Color'])
        rays=nt.nodes.new('ShaderNodeLightPath')
        mix=nt.nodes.new('ShaderNodeMixShader')
        nt.links.new(rays.outputs['Is Camera Ray'],mix.inputs[0])
        nt.links.new(bg.outputs[0],mix.inputs[1]);nt.links.new(photo.outputs[0],mix.inputs[2])
        nt.links.new(mix.outputs[0],nt.nodes.get('World Output').inputs['Surface'])
    if paper:
        # Match the sweep at the horizon and below the floor in level elevations.
        backdrop=nt.nodes.new('ShaderNodeBackground')
        backdrop.inputs['Color'].default_value=PAPER_LIGHT
        rays=nt.nodes.new('ShaderNodeLightPath')
        mix=nt.nodes.new('ShaderNodeMixShader')
        nt.links.new(rays.outputs['Is Camera Ray'],mix.inputs[0])
        nt.links.new(bg.outputs[0],mix.inputs[1])
        nt.links.new(backdrop.outputs[0],mix.inputs[2])
        nt.links.new(mix.outputs[0],nt.nodes.get('World Output').inputs['Surface'])
    return world

def parking_sun():
    # Measured Rec.709 luminance maximum in the supplied 4096x2048
    # Radiance file, indexed from its top-left corner at pixel centres.
    u,v=(2458+.5)/4096,(801+.5)/2048
    az=pi-TAU*u-math.radians(PARKING_ROTATION)
    el=pi*(.5-v)
    direction=Vector((cos(el)*cos(az),cos(el)*sin(az),sin(el)))
    data=bpy.data.lights.new('Late afternoon sun','SUN')
    # Disc-integrated HDR radiance is (5.41, 4.78, 2.78) at unit strength.
    data.energy=6.5
    data.color=(1.,.884,.514)
    data.angle=math.radians(.56)
    ob=bpy.data.objects.new(data.name,data);COL['Parking'].objects.link(ob)
    ob.location=direction*10
    ob.rotation_euler=(-direction).to_track_quat('-Z','Y').to_euler()
    print(f'Parking sun: azimuth {math.degrees(az)%360:.2f}, elevation {math.degrees(el):.2f} deg')
    return ob

def parking_ground():
    material=mat('Parking / fine asphalt',(.165,.143,.122),0,.80)
    extent=256.  # metres from centre to edge
    mesh('Parking contact surface',[(x*extent,y*extent,-.0015) for x,y in
         [(-1,-1),(1,-1),(1,1),(-1,1)]],
         [(0,1,2,3)],material,'Parking')
    nt=material.node_tree
    bs=nt.nodes.get('Principled BSDF')
    set_input(bs,'IOR',1.44)
    tc=nt.nodes.new('ShaderNodeTexCoord')
    def noise(scale,detail):
        node=nt.nodes.new('ShaderNodeTexNoise')
        node.inputs['Scale'].default_value=scale
        node.inputs['Detail'].default_value=detail
        nt.links.new(tc.outputs['Object'],node.inputs['Vector'])
        return node.outputs['Fac']
    stone=noise(260,2)  # 3.8 mm aggregate with finer grain in the octaves
    pigment=nt.nodes.new('ShaderNodeValToRGB')
    for stop,pos,col in zip(pigment.color_ramp.elements,(.23,.78),
                            ((.086,.075,.064,1),(.239,.207,.178,1))):
        stop.position=pos
        stop.color=col
    nt.links.new(stone,pigment.inputs['Fac'])
    set_input(bs,'Base Color',source=pigment.outputs['Color'])
    # Only the upper tail of this metre-scale field makes damp islands.
    # The aggregate supplies all of the relief, even inside a damp patch.
    rough=nt.nodes.new('ShaderNodeMapRange')
    rough.interpolation_type='SMOOTHSTEP'
    for key,value in [('From Min',.56),('From Max',.71),('To Min',.79),('To Max',.53)]:
        rough.inputs[key].default_value=value
    nt.links.new(noise(.36,1.7),rough.inputs['Value'])
    set_input(bs,'Roughness',source=rough.outputs['Result'])
    bump=nt.nodes.new('ShaderNodeBump')
    bump.inputs['Strength'].default_value=.15
    bump.inputs['Distance'].default_value=.00045
    nt.links.new(stone,bump.inputs['Height'])
    set_input(bs,'Normal',source=bump.outputs['Normal'])
    opt('asphalt tyre marks',parking_scuffs,nt,bs,pigment.outputs['Color'],stone)
    opt('old oil spots',parking_oil,nt,bs,tc.outputs['Object'])
    opt('asphalt repair seam',parking_repair)
    opt('photographed far pavement',parking_fade,nt,bs,tc.outputs['Object'])

def parking_fade(nt,bs,position):
    radius=nt.nodes.new('ShaderNodeVectorMath');radius.operation='LENGTH'
    nt.links.new(position,radius.inputs[0])
    fade=nt.nodes.new('ShaderNodeMapRange');fade.interpolation_type='SMOOTHSTEP'
    fade.inputs['From Min'].default_value=13.
    fade.inputs['From Max'].default_value=52.
    nt.links.new(radius.outputs['Value'],fade.inputs['Value'])
    mix=nt.nodes.new('ShaderNodeMixShader')
    nt.links.new(fade.outputs['Result'],mix.inputs[0])
    nt.links.new(bs.outputs[0],mix.inputs[1])
    nt.links.new(nt.nodes.new('ShaderNodeBsdfTransparent').outputs[0],mix.inputs[2])
    nt.links.new(mix.outputs[0],nt.nodes.get('Material Output').inputs['Surface'])

def parking_oil(nt,bs,position):
    # Absorbed oil leaves a dark, feathered mark in the binder.
    noise=nt.nodes.new('ShaderNodeTexNoise')
    noise.inputs['Scale'].default_value=9.
    nt.links.new(position,noise.inputs['Vector'])
    base=bs.inputs['Base Color'].links[0].from_socket
    for centre,axes in [((-1.72,-2.96,0),(.18,.33,1)),((1.74,1.20,0),(.12,.16,1))]:
        delta=nt.nodes.new('ShaderNodeVectorMath');delta.operation='SUBTRACT'
        nt.links.new(position,delta.inputs[0]);delta.inputs[1].default_value=centre
        oval=nt.nodes.new('ShaderNodeVectorMath');oval.operation='DIVIDE'
        nt.links.new(delta.outputs[0],oval.inputs[0]);oval.inputs[1].default_value=axes
        radius=nt.nodes.new('ShaderNodeVectorMath');radius.operation='LENGTH'
        nt.links.new(oval.outputs[0],radius.inputs[0])
        edge=nt.nodes.new('ShaderNodeMath');edge.operation='ADD'
        nt.links.new(radius.outputs['Value'],edge.inputs[0]);nt.links.new(noise.outputs['Fac'],edge.inputs[1])
        mask=nt.nodes.new('ShaderNodeMapRange');mask.interpolation_type='SMOOTHSTEP'
        for k,v in [('From Min',.74),('From Max',1.52),('To Min',.49),('To Max',0.)]:
            mask.inputs[k].default_value=v
        nt.links.new(edge.outputs[0],mask.inputs['Value'])
        ink=nt.nodes.new('ShaderNodeMixRGB');ink.blend_type='MULTIPLY'
        nt.links.new(mask.outputs['Result'],ink.inputs[0]);nt.links.new(base,ink.inputs[1])
        ink.inputs[2].default_value=(.28,.24,.21,1)
        base=ink.outputs[0]
    set_input(bs,'Base Color',source=base)

def parking_repair():
    seal=mat('Parking / aged bitumen',(.052,.045,.039),0,.71)
    path=[(-2.32,-3.44),(-2.25,-3.27),(-2.29,-3.16),(-2.12,-2.88),(-2.14,-2.70),
          (-2.02,-2.53),(-2.04,-2.37),(-1.87,-2.12),(-1.89,-1.98),(-1.76,-1.74)]
    verts=[]
    for i,(x,y) in enumerate(path):
        hw=.0003 if i in (0,len(path)-1) else .0024+.0008*sin(i*4)
        verts.extend([(x-hw,y,-.00128),(x+hw,y,-.00128)])
    mesh('Hairline sealed crack',verts,[(i,i+1,i+3,i+2) for i in range(0,len(verts)-2,2)],
         seal,'Parking')

def parking_scuffs(nt,bs,base,mottle):
    # Two faint tracks from a turning axle. Fade the arcs into the asphalt
    # outside the adjoining bays and break them up with the aggregate.
    geo=nt.nodes.new('ShaderNodeNewGeometry')
    def distance(center):
        d=nt.nodes.new('ShaderNodeVectorMath');d.operation='DISTANCE'
        nt.links.new(geo.outputs['Position'],d.inputs[0]);d.inputs[1].default_value=center
        return d.outputs['Value']
    def fade(source,stops):
        n=nt.nodes.new('ShaderNodeValToRGB')
        for i,(pos,value) in enumerate(stops):
            elem=n.color_ramp.elements[i] if i<2 else n.color_ramp.elements.new(pos)
            elem.position=pos;elem.color=(value,value,value,1)
        nt.links.new(source,n.inputs[0])
        return n.outputs['Color']
    d=distance((-9.7,-4.4,0))
    scale=nt.nodes.new('ShaderNodeMath');scale.operation='DIVIDE'
    nt.links.new(d,scale.inputs[0]);scale.inputs[1].default_value=16.
    mask=fade(scale.outputs[0],[(r/16,a) for r,a in
              [(8.9,0),(8.98,.85),(9.10,1),(9.19,0),(10.52,0),(10.6,.85),(10.72,1),(10.81,0)]])
    local=nt.nodes.new('ShaderNodeMapRange')
    local.inputs['From Min'].default_value=1.2;local.inputs['From Max'].default_value=6.
    local.inputs['To Min'].default_value=.44;local.inputs['To Max'].default_value=0.
    nt.links.new(distance((-.6,-2.4,0)),local.inputs['Value'])
    def product(a,b):
        n=nt.nodes.new('ShaderNodeMath');n.operation='MULTIPLY'
        nt.links.new(a,n.inputs[0]);nt.links.new(b,n.inputs[1]);return n.outputs[0]
    ink=nt.nodes.new('ShaderNodeMixRGB')
    nt.links.new(product(product(mask,local.outputs['Result']),mottle),ink.inputs[0])
    nt.links.new(base,ink.inputs[1]);ink.inputs[2].default_value=(.022,.020,.017,1)
    set_input(bs,'Base Color',source=ink.outputs[0])

def parking_bays():
    paint=mat('Parking / worn white traffic paint',(.56,.55,.50),0,.74)
    nt=paint.node_tree;bs=nt.nodes.get('Principled BSDF')
    tex=nt.nodes.new('ShaderNodeTexNoise');tex.inputs['Scale'].default_value=105.
    coord=nt.nodes.new('ShaderNodeTexCoord')
    nt.links.new(coord.outputs['Object'],tex.inputs['Vector'])
    shade=nt.nodes.new('ShaderNodeValToRGB')
    for stop,pos,col in zip(shade.color_ramp.elements,(.38,.59),
                            ((.15,.14,.12,1),(.67,.64,.55,1))):
        stop.position=pos;stop.color=col
    nt.links.new(tex.outputs['Fac'],shade.inputs[0])
    set_input(bs,'Base Color',source=shade.outputs[0])
    def line(name,x0,y0,x1,y1):
        mesh(name,[(x0,y0,-.0011),(x1,y0,-.0011),(x1,y1,-.0011),(x0,y1,-.0011)],
             [(0,1,2,3)],paint,'Parking')
    for x in (-6.5,-3.9,-1.3,1.3,3.9,6.5):
        line('Bay divider',x-.046,-2.65,x+.046,2.60)
    line('Bay head line',-6.546,2.60,6.546,2.692)

@optional_feature
def parking_beams(tag,s):
    for label,x,station,direction,z,watts,color,spread in [
        ('low beam',.83,2.32,1,.408,38,(.82,.91,1),62),
        ('tail spill',.50,-2.33,-1,.557,3,(1,.012,.007),92)]:
        data=bpy.data.lights.new(tag+' '+label,'SPOT')
        data.energy=watts
        data.color=color
        data.spot_size=math.radians(spread)
        data.spot_blend=.88
        data.shadow_soft_size=.027
        ob=bpy.data.objects.new(data.name,data)
        COL['Parking'].objects.link(ob)
        ob.location=(s*x,top_point(s*x,station)[1]+direction*.030,z)
        ob.rotation_euler=Vector((s*.04,direction,-.24)).to_track_quat('-Z','Y').to_euler()

# Principled inputs that differ between the two sets, in studio / parking order.
SET_FINISHES = {
    PRIMARY: {
        'Base Color': ((1., .22, .02, 1.), (.24, .034, 0., 1.)),
        'Roughness': (.25, .39),
        'Specular IOR Level': (.5, .25),
        'Coat Roughness': (.12, .12),
        'Coat IOR': (1.5, 1.38),
    },
    'Headlamp phosphor': {'Emission Strength': (5.2, 7.2)},
    'Light blade phosphor': {'Emission Strength': (5.2, 7.2)},
    'Tail phosphor': {'Emission Strength': (6., 6.4)},
}

def select_set(name, worlds, sc=None, materials=None):
    if sc is None:sc=bpy.context.scene
    if materials is None:materials=MAT
    for material_name, inputs in SET_FINISHES.items():
        if material_name==PRIMARY and LIVERY is not LIVERIES['works']:
            continue
        shader=materials[material_name].node_tree.nodes['Principled BSDF']
        for key, (studio, parking) in inputs.items():
            shader.inputs[key].default_value=parking if name=='parking' else studio
    sc.world=worlds[name]
    sc.view_settings.exposure=.08 if name=='parking' else -.35
    for stage in ('Studio','Parking'):
        # Local to the scene so the saved studio and parking sets can share a car.
        layer=sc.view_layers[0].layer_collection.children[stage]
        hidden=stage.lower()!=name
        if layer.exclude!=hidden:layer.exclude=hidden
    print(f"\n{name.title()} set materials", flush=True)
    material_report(sc,materials)

def configure_render(sc,args):
    sc.render.engine='CYCLES' if args.engine=='cycles' else 'BLENDER_EEVEE'
    sc.render.resolution_x,sc.render.resolution_y=args.res or (1600,900)
    sc.render.resolution_percentage=100
    if args.engine=='cycles':
        opt('Cycles compute devices',cycles_devices,sc)
        sc.cycles.samples=args.samples or 128
        sc.cycles.use_adaptive_sampling=True
        sc.cycles.adaptive_min_samples=min(12,sc.cycles.samples)
        sc.cycles.adaptive_threshold=.043
        sc.cycles.use_denoising=True
        sc.cycles.denoiser='OPENIMAGEDENOISE'
        sc.cycles.max_bounces=6
        sc.cycles.diffuse_bounces=2
        sc.cycles.glossy_bounces=3
        sc.cycles.transmission_bounces=4
        sc.cycles.caustics_reflective=False
        sc.cycles.caustics_refractive=False
        sc.cycles.time_limit=24
        sc.render.use_persistent_data=True
    else:
        sc.eevee.taa_render_samples=args.samples
    sc.render.image_settings.file_format='PNG';sc.render.image_settings.color_mode='RGB'
    sc.render.film_transparent=False
    sc.view_settings.look='None'
    sc.view_settings.view_transform='Khronos PBR Neutral'
    opt('lamp glow',lamp_glow,sc)

def studio(args):
    sc=bpy.context.scene
    configure_render(sc,args)
    rim=[(16*cos(a),16*sin(a),-.0015) for a in seq(0,TAU,144)[:-1]]
    mesh('Studio contact floor',rim,[tuple(range(len(rim)))],'Floor','Studio')
    rs=[(16,-.0015)]+[(16+4*sin(a),4*(1-cos(a))-.0015) for a in seq(.025,pi/2,36)]+[(20,20)]
    pts=[(r*cos(t),r*sin(t),z) for r,z in rs for t in seq(0,TAU,144)[:-1]]
    faces=[(i*144+k,(i+1)*144+k,(i+1)*144+(k+1)%144,i*144+(k+1)%144) for i in range(len(rs)-1) for k in range(144)]
    sweep=mesh('Cyclorama sweep',pts,faces,'Floor','Studio',True)
    # Let the environment illuminate the car through the photographic backdrop.
    for ray in ('diffuse','glossy','transmission','volume_scatter','shadow'):
        setattr(sweep,'visible_'+ray,False)
    def light(name,pos,aim,power,a,b,col):
        data=bpy.data.lights.new(name,'AREA');data.energy=power;data.shape='RECTANGLE';data.size=a;data.size_y=b;data.color=col
        ob=bpy.data.objects.new(name,data);COL['Studio'].objects.link(ob);ob.location=pos
        ob.rotation_euler=(Vector(aim)-Vector(pos)).to_track_quat('-Z','Y').to_euler()
        return ob
    # The long dimension of each side strip follows the longitudinal axis.
    for name,pos,aim,power,length,width,col in [
        ('Left strip',(-2.2,.4,3.5),(0,.4,.45),255,5.6,.38,(1,.967,.931)),
        ('Right strip',(2.5,-.1,2.9),(0,-.1,.53),205,5.2,.31,(.92,.96,1)),
        ('Low door strip',(-2.20,.0,.73),(0,.0,.32),64,7.4,.24,(.95,.97,1))]:
        ob=opt(name,light,name,pos,aim,power,length,width,col)
        if ob is None:continue
        from mathutils import Matrix
        normal=(Vector(pos)-Vector(aim)).normalized()
        along=Vector((0,1,0))
        ob.rotation_euler=Matrix([along,normal.cross(along),normal]).transposed().to_euler()
    light('Trailing strip',(-1.46,-4.1,2.90),(0,-1.1,.38),85,1.9,.48,(1,.95,.90))
    diffuse=light('Front silk',(0,3.9,3.25),(0,.45,.32),225,3.8,2.6,(1,.984,.967))
    diffuse.visible_glossy=False
    diffuse.visible_transmission=False
    # Low returned light reaches the cores below the overhanging bodywork.
    for name,y,power in [('Mouth floor bounce',3.65,26),('Tail floor bounce',-3.68,27)]:
        # Off-axis cards graze the roof ramps and the bevels on the ledges.
        # The narrower source leaves a gradient across the width of each bay.
        bounce=light(name,(.51,y,.24),(0,.56*y,.31),power,1.30,.32,(.95,.97,1))
        bounce.visible_transmission=False
    cabin=light('Cockpit instrument bounce',(.27,.23,.897),(-.11,-.24,.59),2.6,.22,.12,(.94,.97,1))
    cabin.visible_glossy=False;cabin.visible_transmission=False
    # A small, shot-specific bounce card opens the shadows in the cabin.
    fill=light('Cockpit bounce',(-.48,-.38,1.06),(-.04,.28,.48),5.5,.40,.20,(1,.968,.92))
    fill.hide_render=True
    return fill

def camera(name,pos,target,lens=55,scale=None,up=None):
    data=bpy.data.cameras.new(name);data.lens=lens; data.sensor_width=36; data.clip_start=.012;data.clip_end=150
    if scale is not None:data.type='ORTHO';data.ortho_scale=scale
    ob=bpy.data.objects.new(name,data);COL['Cameras'].objects.link(ob);ob.location=pos
    if up is None:ob.rotation_euler=(Vector(target)-Vector(pos)).to_track_quat('-Z','Y').to_euler()
    else:
        from mathutils import Matrix
        z=(Vector(pos)-Vector(target)).normalized();x=Vector(up).cross(z).normalized();y=z.cross(x)
        ob.rotation_euler=Matrix([x,y,z]).transposed().to_euler()
    CAMERAS[name]=ob
    return ob

def cameras():
    scale=5.64
    camera('side',(-9,0,.557),(0,0,.557),scale=scale)
    camera('top',(0,0,9),(0,0,0),scale=scale,up=(1,0,0))
    camera('front',(0,9,.557),(0,0,.557),scale=scale)
    camera('rear',(0,-9,.557),(0,0,.557),scale=scale)
    # Distances and optical shifts fitted to projected round-3 GLB vertices.
    azimuth=math.radians(35)
    for name,distance,facing,height,shift_x,shift_y in [
        ('front34',8.706,1,.72,-.0588,.0007),('rear34',8.757,-1,1.65,.0676,-.0344)]:
        hero=camera(name,(-distance*sin(azimuth),facing*distance*cos(azimuth),height),
                    (0,0,.53),60)
        hero.data.shift_x=shift_x
        hero.data.shift_y=shift_y
    camera('detail_nose',(-1.15,5.85,1.48),(0,1.79,.378),64)
    camera('detail_wing',(-3.16,.21,1.69),(-.187,-1.78,.972),61)
    opt('straight rear beauty camera',camera,'rear_review',(0,-7.67,1.00),(0,-2.34,.641),78)
    opt('owner rear camera',camera,'rear_target',(0,-5.176,.550),(0,-2.33,.654),50)
    camera('detail_rear',(-.78,-5.92,.74),(-.02,-2.03,.597),57)
    camera('detail_wheel',(-3.00,1.96,.783),(-.947,1.384,.355),55)
    camera('detail_sidepod',(-3.35,1.49,1.020),(-.78,.59,.483),48)
    camera('detail_cockpit',(-.535,-.287,.844),(-.030,.246,.496),22)
    opt('low parking camera',camera,'side_low',(-11.80,-4.95,.37),(0,-.03,.54),85)
    # With this pitch and optical shift the geometric horizon is 33% from the top.
    cam=opt('parking rear camera',camera,'parking_rear34',(-4.703,-6.717,.98),(0,0,.58),60)
    if cam:
        cam.data.shift_x=.0776
        cam.data.shift_y=-.0114

def final_cameras():
    # Shifts centre the projected body, including splitter and endplates.
    for name,pos,target,lens,shift in [
        ('hero',(-3.465,6.516,1.02),(0,0,.58),60,(-.0938,-.0376)),
        ('front_low',(0,8.15,.245),(0,0,.50),85,(0,.0341)),
        ('deck',(-7.2,1.2,7.95),(0,0,.55),62,(.0264,-.0034)),
        ('turntable',(-5.704,10.728,1.02),(0,0,.58),70,(0,0))]:
        cam=camera(name,pos,target,lens)
        cam.data.shift_x,cam.data.shift_y=shift
    # Focus and aim coincide. The decal camera looks across the LH coaming,
    # with the driver plate and both safety symbols at nearly equal axial depth.
    for name,pos,target,lens in [
        ('lightblade',(-1.54,3.85,.87),(-.71,2.24,.41),92),
        ('wheel',(-4.51,2.14,.84),(-.996,1.35,.355),90),
        ('wing_endplate',(-3.99,-2.98,1.51),(-.971,-2.02,.975),93),
        ('diffuser',(-1.38,-6.15,.41),(-.221,-2.399,.192),90),
        ('cockpit',(-.96,-.46,1.18),(-.125,.217,.538),85),
        ('decals',(-3.62,.80,2.94),(-.483,.37,.66),88),
        ('carbon',(-.70,2.77,.28),(-.575,splitter_y(-.575)-.020,splitter_z(-.575)),100)]:
        opt('detail camera '+name,focused_camera,'close_'+name,pos,target,lens)

def focused_camera(name,pos,target,lens):
    cam=camera(name,pos,target,lens)
    cam.data.dof.use_dof=True
    cam.data.dof.aperture_fstop=2.8
    cam.data.dof.focus_distance=(Vector(target)-cam.location).length

def scene_for_camera(name,fill):
    bpy.context.scene.camera=CAMERAS[name]
    open_door=name in ('detail_cockpit','close_cockpit')
    for ob in LEFT_OPEN:ob.hide_render=open_door
    fill.hide_render=not open_door

def bounds(objects,deps):
    pts=[]
    for ob in objects:
        if ob.type!='MESH':continue
        ev=ob.evaluated_get(deps);pts.extend(tuple(ev.matrix_world@Vector(v)) for v in ev.bound_box)
    p=np.asarray(pts);return p.min(axis=0),p.max(axis=0)
def report():
    deps=bpy.context.evaluated_depsgraph_get()
    objs=[ob for g in GROUPS for ob in COL[g].objects]
    lo,hi=bounds(objs,deps);w,l,h=hi-lo
    print(f'\nMIXAR VANTA 63 • evaluated L × W × H = {l:.4f} × {w:.4f} × {h:.4f} m')
    lo,hi=bounds(COL['Body'].objects,deps)
    print(f'Body width {hi[0]-lo[0]:.4f} m. Canopy crown {max(r[3] for r in CABIN):.4f} m.')
    centres=[]
    for end in ('front','rear'):
        halves=[]
        for tag in ('LH','RH'):
            lo,hi=bounds([bpy.data.objects[tag+' '+end+' moulded racing slick']],deps);halves.append((hi+lo)/2)
        centres.append(halves[0][1])
        print(f'{end} track {halves[1][0]-halves[0][0]:.4f} m, tyre OD {hi[2]-lo[2]:.4f} m, width {hi[0]-lo[0]:.4f} m')
    print(f'Wheelbase {centres[0]-centres[1]:.4f} m')
    plates=[o for o in COL['Aero'].objects if o.name.endswith('wing endplate')]
    if plates:
        lo,hi=bounds(plates,deps);print(f'Wing span {hi[0]-lo[0]:.4f} m, height {hi[2]:.4f} m')
    total=0
    for g in GROUPS:
        count=0
        for ob in COL[g].objects:
            ev=ob.evaluated_get(deps)
            if ev.type!='MESH': continue
            me=ev.data;me.calc_loop_triangles();count+=len(me.loop_triangles)
        total+=count;print(f'{g:12s} {count:9,d} triangles')
    print(f'Car total    {total:9,d} triangles',flush=True)
    for label in sorted(REAR_GROUPS):
        count=sum(ob.get('rear_part')==label for ob in objs)
        print(f'Rear / {label:32s} {count:4d} objects',flush=True)

def material_report(sc,materials):
    """Audit actual object slots, including shared meshes and the wing."""
    users={m:[] for m in materials.values()}
    # Manufactured metal parts intentionally grouped with the removable bodywork.
    hardware={
        'wheelarch rolled bead':(BLACK,), 'Rear haunch vent rolled rim':(BLACK,),
        'Quarter window sill':(BLACK,), 'door pull':(STEEL,), 'Filler sprung cap':(STEEL,),
        'Dry break fuel socket':(BLACK,), 'Pneumatic lift fitting / surround':(BLACK,),
        'Air jack / quick connect ferrule':(TI,), 'Telemetry whip':(BLACK,),
        'Telemetry antenna ferrule':(BLACK,), 'release plunger':(RED,),
        'door release bezel':(BLACK,), 'rear camera stalk':(BLACK,),
        'diagnostic receptacle':(BLACK,), 'captive panel latch':(TI,BLACK),
        'port flange screw':(TI,), 'filler cap screw':(TI,),
    }
    issues=[]
    wings={'Rear wing / mainplane','LH wing endplate','RH wing endplate'}
    for ob in sc.objects:
        if ob.type!='MESH':continue
        check=COL['Body'] in ob.users_collection or ob.name in wings
        label=ob.name.removeprefix('LH ').removeprefix('RH ')
        stem,dot,suffix=label.rpartition('.')
        if dot and suffix.isdecimal():label=stem
        if check and not ob.material_slots:issues.append(ob.name+' has no material')
        for slot in ob.material_slots:
            m=slot.material
            if m is None:
                if check:issues.append(ob.name+' has an empty material slot')
                continue
            users.setdefault(m,[]).append(ob.name)
            if check:
                bs=m.node_tree.nodes.get('Principled BSDF') if m.node_tree else None
                metal=bs.inputs.get('Metallic') if bs else None
                if metal is None or metal.is_linked:
                    issues.append(ob.name+' has unverified metallic')
                elif m!=MAT[PAINT] and metal.default_value>float(np.float32(.2)) and m.name not in hardware.get(label,()):
                    issues.append(f'{ob.name} uses {m.name} at metallic {metal.default_value:.3f}')
    def describe(bs,key):
        socket=bs.inputs.get(key) if bs else None
        if socket is None:return 'missing'
        v=socket.default_value
        value=f'{v:.3f}' if isinstance(v,(int,float)) else '('+', '.join(f'{n:.3f}' for n in v[:3])+')'
        if socket.is_linked:
            node=socket.links[0].from_node
            if node.type=='TEX_IMAGE':return f'{value} base / {node.image.name}'
            if node.type=='MAP_RANGE':
                lo=node.inputs.get('To Min').default_value
                hi=node.inputs.get('To Max').default_value
                return f'{lo:.3f}..{hi:.3f}'
            return f'{value} base / {node.name}'
        return value
    print('\nMaterial | Base Color (linear RGB) | Metallic | Roughness | Coat Weight | Coat Roughness | Coat IOR | Specular IOR Level | Emission Strength | Objects')
    for m,objects in sorted(users.items(),key=lambda item:item[0].name):
        bs=m.node_tree.nodes.get('Principled BSDF') if m.node_tree else None
        values=[describe(bs,k) for k in ('Base Color','Metallic','Roughness','Coat Weight','Coat Roughness','Coat IOR','Specular IOR Level','Emission Strength')]
        print(' | '.join([m.name,*values,', '.join(sorted(objects)) or '(unused)']))
    # Also catch an interrupted finish or missing hero panel before export.
    hero_panels={name:outer_finish() for name in wings if name!='Rear wing / mainplane'}
    plane=bpy.data.objects.get('Rear wing / mainplane')
    if plane is None or {slot.material for slot in plane.material_slots}!={MAT[CARBON],MAT[outer_finish()]}:
        issues.append('Rear wing / mainplane surface finishes')
    for side_name in ('LH','RH'):
        for panel in ('Bonnet removable spine','Bonnet outer blade','Front clip / fore closure',
                      'Front clip / aft closure','Front clip / inboard rib','Front clip / outboard rib','Door outer'):
            hero_panels[side_name+' '+panel]=PAINT if panel.startswith('Bonnet') else flank_finish()
    for name,key in hero_panels.items():
        obj=bpy.data.objects.get(name)
        if obj is None or obj.active_material!=MAT[key]:issues.append(name+' requires '+key)
    for key in woven_keys():
        bs=MAT[key].node_tree.nodes.get('Principled BSDF')
        for k in ('Base Color','Roughness'):
            sock=bs.inputs.get(k)
            if sock is None or not sock.is_linked:issues.append(key+' missing woven '+k)
    assert not issues, 'Body finish audit failed: '+'; '.join(issues)

def resolution(value):
    try:
        w,h=map(int,value.lower().split('x'))
        if w<4 or h<4:
            raise ValueError
        return w,h
    except ValueError:
        raise argparse.ArgumentTypeError('expected WIDTHxHEIGHT, at least 4 pixels per dimension')

def measure_orange(sc,path,subject):
    """Sample the displayed PNG at visible physical vinyl, including its highlights."""
    from bpy_extras.object_utils import world_to_camera_view
    ob=bpy.data.objects[subject]
    cam=sc.camera
    deps=bpy.context.evaluated_depsgraph_get()
    coords=set()
    im=bpy.data.images.load(str(path),check_existing=False)
    try:
        # The PNG already contains the display transform. HSV needs its encoded RGB.
        im.colorspace_settings.name='Non-Color'
        w,h=im.size
        faces=ob.data.polygons
        for i in range(0,len(faces),max(1,len(faces)//120)):
            pt=ob.matrix_world @ faces[i].center
            ray=pt-cam.matrix_world.translation
            hit,_,_,_,hit_ob,_=sc.ray_cast(deps,cam.matrix_world.translation,ray.normalized(),
                                            distance=ray.length+.004)
            if not hit or hit_ob.original!=ob:continue
            p=world_to_camera_view(sc,cam,pt)
            if p.z>0 and 0<=p.x<1 and 0<=p.y<1:
                coords.add((int(p.x*w),int(p.y*h)))
        if not coords:raise ValueError('no visible samples on '+subject)
        pixels=np.empty(len(im.pixels),dtype=np.float32)
        im.pixels.foreach_get(pixels)
        rgba=pixels.reshape(h,w,-1)
        hsv=[colorsys.rgb_to_hsv(*rgba[y,x,:3]) for x,y in coords]
        # Unwrap at cyan so reds on either side of zero share the same median.
        hue=np.median([(v[0]*360+180)%360-180 for v in hsv])%360
        sat,val=np.median(hsv,axis=0)[1:]
        print(f'{path.name} | {subject} | {len(coords)} vinyl pixels | '
              f'median HSV {hue:.1f} deg / {sat:.1%} / {val:.1%}',flush=True)
    finally:
        bpy.data.images.remove(im)

def measure_red_bars(sc,path):
    """Measure display-encoded pixels in the four arm-lens regions of the saved PNG."""
    from bpy_extras.object_utils import world_to_camera_view
    lenses=[ob for ob in COL['Lights'].objects if ob.name.split('.')[0].endswith(' arm lens')]
    if len(lenses)!=4:raise ValueError(f'expected four arm lenses, found {len(lenses)}')
    im=bpy.data.images.load(str(path),check_existing=False)
    try:
        im.colorspace_settings.name='Non-Color'
        w,h=im.size
        pixels=np.empty(len(im.pixels),dtype=np.float32)
        im.pixels.foreach_get(pixels)
        rgb=pixels.reshape(h,w,-1)[:,:,:3]
        sampled=[]
        for ob in lenses:
            # Sample a ribbon around each projected lens, including the edge
            # pixels and halo. The rain light and corner flashes are excluded.
            points=[world_to_camera_view(sc,sc.camera,ob.matrix_world@v.co)
                    for v in ob.data.vertices]
            xy=np.asarray([(p.x*w,p.y*h) for p in points])
            quads=xy[[tuple(face.vertices) for face in ob.data.polygons]]
            starts=np.clip(np.floor(quads.min(axis=1)-2).astype(int),(0,0),(w,h))
            ends=np.clip(np.ceil(quads.max(axis=1)+2).astype(int),(0,0),(w,h))
            lo=starts.min(axis=0);hi=ends.max(axis=0)
            mask=np.zeros((hi[1]-lo[1],hi[0]-lo[0]),bool)
            for (x0,y0),(x1,y1) in zip(starts-lo,ends-lo):
                mask[y0:y1,x0:x1]=True
            sampled.append(rgb[lo[1]:hi[1],lo[0]:hi[0]][mask])
        r,g,b=np.concatenate(sampled).T
        chroma=r-np.minimum(g,b)
        # Red within 12 degrees of zero, S >= 30%, V >= 50%. The mask is
        # deliberately wider than the colour target so pink/clipping is counted.
        red=(r>=.5)&(chroma>=.30*r)&(np.abs(g-b)<=.20*chroma)
        if not np.any(red):raise ValueError('no red bar pixels above the sampling floor')
        hue=np.median(60*(g[red]-b[red])/chroma[red])%360
        sat=np.median(chroma[red]/r[red]); val=np.median(r[red])
        print(f'{path.name} | four red bars | {red.sum()} red pixels ({red.sum()/(w*h):.3%} of image) | '
              f'median HSV {hue:.1f} deg / {sat:.1%} / {val:.1%}',flush=True)
    finally:
        bpy.data.images.remove(im)

def render_to_disk(sc,path,animation=False):
    sc.render.filepath=str(path)
    bpy.context.view_layer.update()
    start=time.perf_counter()
    def render():
        result=bpy.ops.render.render(animation=animation,write_still=not animation)
        if 'FINISHED' not in result:raise RuntimeError('render cancelled')
    try:
        render()
    except RuntimeError as exc:
        if sc.render.engine!='CYCLES' or sc.cycles.device!='GPU':raise
        print(f'{path.name} GPU render failed ({exc}), retrying on CPU',flush=True)
        sc.cycles.device='CPU'
        render()
    elapsed=time.perf_counter()-start
    label=f'Turntable frames {sc.frame_start}–{sc.frame_end}' if animation else path.name+' render'
    print(f'{label}: {elapsed:.1f} s',flush=True)

def final_quality(sc,args,turning=False):
    sc.render.resolution_x,sc.render.resolution_y=args.res or ((1920,1080) if turning else (3200,1800))
    sc.render.resolution_percentage=100
    sc.cycles.samples=args.samples or (64 if turning else 384)
    sc.cycles.use_adaptive_sampling=turning
    sc.cycles.adaptive_min_samples=min(8,sc.cycles.samples)
    sc.cycles.adaptive_threshold=getattr(args,'noise_threshold',None) or .045
    sc.cycles.use_denoising=True
    sc.cycles.time_limit=0
    sc.render.use_persistent_data=True
    sc.render.image_settings.compression=15

def prepare_delivery(sc,args,worlds,out):
    final_cameras()
    root=bpy.data.objects.new('MIXAR VANTA 63',None)
    COL['Body'].objects.link(root)
    for group in GROUPS:
        for ob in COL[group].objects:
            if ob!=root and ob.parent is None:ob.parent=root
    # Frame 241 repeats frame 1 and is deliberately outside the sequence.
    sc.frame_start,sc.frame_end,sc.frame_step=1,TURN_FRAMES,1
    sc.render.fps,sc.render.fps_base=30,1.
    driver=root.driver_add('rotation_euler',2).driver
    driver.expression=f'(frame - 1) * {TAU:.17g} / {TURN_FRAMES}'
    sc.frame_set(1)
    final_quality(sc,args)
    if args.skip_save:
        return
    # The scene selector switches world, exposure and set visibility together.
    # Both scenes use the same meshes, root, cameras and packed HDR images.
    sc.name='Studio'
    parking=bpy.data.scenes.new('Parking')
    # Only objects using a set-specific finish need their own material slots.
    # Object-linked slots keep all mesh data shared in the two saved scenes.
    parking_materials=MAT.copy()
    replacements={}
    for name in SET_FINISHES:
        if name==PRIMARY and LIVERY is not LIVERIES['works']:continue
        variant=MAT[name].copy()
        variant.name=name+' (Parking)'
        parking_materials[name]=variant
        replacements[MAT[name]]=variant
    for coll in COL.values():
        affected=[ob for ob in coll.objects
                  if any(slot.material in replacements for slot in ob.material_slots)]
        if affected:
            coll=coll.copy()
            for ob in affected:
                variant=ob.copy()
                for slot in variant.material_slots:
                    material=replacements.get(slot.material)
                    if material is not None:
                        slot.link='OBJECT'
                        slot.material=material
                coll.objects.unlink(ob)
                coll.objects.link(variant)
        parking.collection.children.link(coll)
    configure_render(parking,args)
    parking.frame_start,parking.frame_end=1,TURN_FRAMES
    parking.render.fps,parking.render.fps_base=30,1.
    parking.unit_settings.system='METRIC'
    parking.view_layers[0].update()
    select_set('parking',worlds,parking,parking_materials)
    for scene,name in [(sc,'hero_studio'),(parking,'hero_parking')]:
        scene.camera=CAMERAS['hero']
        scene.render.filepath=str(out/(name+'.png'))
        final_quality(scene,args)

ORANGE_SWATCH={'front34':'RH light blade to canopy shard','hero':'RH light blade to canopy shard',
               'front_low':'RH light blade to canopy shard','parking_rear34':'LH endplate orange chevron.001',
               'side_low':'LH nose cheek orange'}

FINAL_SHOTS={
    'studio': [('hero_studio','hero'),('top_studio','deck'),('rear34_studio','rear34'),
               ('beauty_rear','rear_review'),('beauty_rear_target','rear_target')]+
              [('detail_'+s,'close_'+s) for s in ('lightblade','wheel','wing_endplate','diffuser',
                                                  'cockpit','decals','carbon')],
    'parking': [('hero_parking','hero'),('rear34_parking','parking_rear34'),
                ('side_low_parking','side_low'),('front_low_parking','front_low')],
}
SHOT_NAMES=frozenset(name for group in FINAL_SHOTS.values() for name,_ in group)

def shot_selection(value):
    if value=='all':return SHOT_NAMES
    if value=='none':return frozenset()
    names=frozenset(part.strip() for part in value.split(','))
    if not names<=SHOT_NAMES:
        raise argparse.ArgumentTypeError('choose still names from '+', '.join(sorted(SHOT_NAMES)))
    return names

def turntable_range(value):
    if value=='none':return None
    try:
        first,last=map(int,value.split('-'))
        if 1<=first<=last<=TURN_FRAMES:return first,last
    except ValueError:
        pass
    raise argparse.ArgumentTypeError(f'expected inclusive A-B within 1-{TURN_FRAMES}, or none')

def final_renders(sc,lighting,worlds,out,args):
    def shoot(filename,cam,stage):
        path=out/(filename+'.png')
        scene_for_camera(cam,lighting)
        old_y=sc.render.resolution_y
        try:
            if cam=='rear_target' and args.res is None:
                sc.render.resolution_y=round(sc.render.resolution_x*.65)
            render_to_disk(sc,path)
            if cam=='rear_target':opt('red bar measurement',measure_red_bars,sc,path)
        finally:
            sc.render.resolution_y=old_y
        if stage=='parking' and LIVERY is LIVERIES['works']:opt('orange measurement '+filename,measure_orange,sc,path,ORANGE_SWATCH[cam])
    for stage,catalogue in FINAL_SHOTS.items():
        shots=[(name,cam) for name,cam in catalogue if name in args.shots]
        if not shots:continue
        select_set(stage,worlds)
        for filename,cam in shots:
            opt('render '+filename,shoot,filename,cam,stage)
    if args.turntable is None:return
    select_set('studio',worlds)
    scene_for_camera('turntable',lighting)
    final_quality(sc,args,turning=True)
    (out/'turntable').mkdir(parents=True,exist_ok=True)
    try:
        # Render the sequence in one Cycles session to amortize scene setup.
        sc.frame_start,sc.frame_end=args.turntable
        sc.frame_set(sc.frame_start)
        render_to_disk(sc,out/'turntable'/'frame_',animation=True)
    finally:
        sc.frame_start,sc.frame_end=1,TURN_FRAMES
        sc.frame_set(1)
        final_quality(sc,args)

def delivery_carbon_maps(key):
    tone,warp,relief=twill_swatch()
    lo,hi=twill_roughness(key)
    ones=np.ones_like(relief)
    mr=np.stack((ones,np.where(warp,hi,lo),np.zeros_like(relief),ones),axis=-1)
    # Central differences wrap on both sides of the tile. Convert the physical
    # height field to a unit tangent-space normal before byte encoding.
    scale=.00027*WEAVE_REPEATS*relief.shape[0]/2
    slopes=[(np.roll(relief,1,axis)-np.roll(relief,-1,axis))*scale for axis in (1,0)]
    normal=np.stack((*slopes,ones),axis=-1)
    normal/=np.linalg.norm(normal,axis=-1,keepdims=True)
    return twill_colour(key,tone),mr,np.dstack((.5+.5*normal,ones))

def delivery_material(key,variant,images):
    nt=variant.node_tree
    nt.nodes.clear()
    p=nt.nodes.new('ShaderNodeBsdfPrincipled')
    output=nt.nodes.new('ShaderNodeOutputMaterial')
    nt.links.new(p.outputs['BSDF'],output.inputs['Surface'])
    source=MAT[key].node_tree.nodes['Principled BSDF']
    for name in ('Base Color','Metallic','Roughness','IOR','Coat Weight','Coat Roughness','Coat IOR'):
        set_input(p,name,source.inputs[name].default_value)
    if key not in (CARBON,PAINT):
        # Rubber grain uses object coordinates in Cycles. Preserve the mean
        # response of the compound in the portable material.
        set_input(p,'Roughness',.595 if key=='Scrubbed tread' else .49)
        return
    maps=delivery_carbon_maps(key)
    textures=[]
    for (label,space),rgba in zip([('base pigment','sRGB'),('metal rough','Non-Color'),
                                   ('tangent normal','Non-Color')],maps):
        im=make_image(key+' / GLB '+label,rgba,space)
        images.append(im)
        tex=nt.nodes.new('ShaderNodeTexImage')
        tex.image=im
        textures.append(tex.outputs['Color'])
    base,mr,normal=textures
    set_input(p,'Base Color',source=base)
    split=nt.nodes.new('ShaderNodeSeparateColor')
    nt.links.new(mr,split.inputs['Color'])
    set_input(p,'Roughness',source=split.outputs['Green'])
    set_input(p,'Metallic',source=split.outputs['Blue'])
    decode=nt.nodes.new('ShaderNodeNormalMap')
    decode.inputs['Strength'].default_value=.30
    nt.links.new(normal,decode.inputs['Color'])
    set_input(p,'Normal',source=decode.outputs['Normal'])

def audit_glb(path):
    # Check the serialized material bindings before replacing the previous GLB.
    with path.open('rb') as f:
        magic,version,size,n,kind=struct.unpack('<4sIII4s',f.read(20))
        if (magic,version,kind)!=(b'glTF',2,b'JSON') or size!=path.stat().st_size:
            raise ValueError('Incomplete GLB')
        doc=json.loads(f.read(n))
        bin_size,bin_type=struct.unpack('<I4s',f.read(8))
        if bin_type!=b'BIN\x00':raise ValueError('Missing embedded GLB buffer')
        binary=f.tell()
    def samples(binding):
        tex=doc['textures'][binding['index']]
        img=doc['images'][tex['source']]
        view=doc['bufferViews'][img['bufferView']]
        offset=view.get('byteOffset',0)
        if offset+view['byteLength']>bin_size:raise ValueError('Truncated GLB texture')
        # Decode the actual embedded bytes, including any exporter repacking.
        # Read the PNG as data to inspect the stored sRGB or unorm code values.
        scratch=path.with_name('carbon-audit.png')
        with path.open('rb') as f:
            f.seek(binary+offset)
            scratch.write_bytes(f.read(view['byteLength']))
        im=bpy.data.images.load(str(scratch),check_existing=False)
        try:
            im.colorspace_settings.name='Non-Color'
            pixels=np.empty(len(im.pixels),np.float32)
            im.pixels.foreach_get(pixels)
            return pixels.reshape(-1,4)[:,:3]
        finally:
            bpy.data.images.remove(im)
    for key in woven_keys():
        m=next(m for m in doc['materials'] if m['name']==key)
        pbr=m['pbrMetallicRoughness']
        pigment=samples(pbr['baseColorTexture'])
        linear=((pigment+.055)/1.055)**2.4
        linear*=pbr.get('baseColorFactor',[1,1,1,1])[:3]
        mr=samples(pbr['metallicRoughnessTexture'])
        normal=samples(m['normalTexture'])
        rough=mr[:,1]*pbr.get('roughnessFactor',1.)
        lo,hi=twill_roughness(key)
        print(f'GLB {key} baked linear RGB min/mean/max = '
              f'{linear.min():.5f} / {linear.mean():.5f} / {linear.max():.5f}',flush=True)
        channel_contrast=(linear.max(axis=0)-linear.min(axis=0))/linear.mean(axis=0)
        if not (.014<=linear.min()<linear.max()<=.024 and
                np.all((channel_contrast>.075)&(channel_contrast<.16)) and
                abs(m['normalTexture'].get('scale',1.)-.30)<.001 and
                abs(rough.min()-lo)<.005 and abs(rough.max()-hi)<.005 and
                mr[:,2].max()<.002 and normal[:,2].min()>.50 and np.ptp(normal[:,0])>.01):
            raise ValueError(f'{key} GLB pigment, roughness, metallic or tangent normal failed')
        print(f'GLB {key} | linear RGB {linear.min():.3f}..{linear.max():.3f} | '
              f'roughness {rough.min():.3f}..{rough.max():.3f} | metallic B {mr[:,2].max():.3f}')
        coat=m['extensions']['KHR_materials_clearcoat']
        if not math.isclose(coat['clearcoatFactor'],1) or not math.isclose(
                coat['clearcoatRoughnessFactor'],MAT[key].node_tree.nodes['Principled BSDF'].inputs['Coat Roughness'].default_value,
                abs_tol=.0001):
            raise ValueError(f'{key} GLB clearcoat: {coat}')


def export_car_glb(path,animations):
    replaced=[];variants={};images=[];original_names={}
    try:
        for key in (*woven_keys(),RUBBER,'Scrubbed tread'):
            source=MAT[key]
            original_names[source]=source.name
            source.name=key+' (render)'
            variant=bpy.data.materials.new(key)
            variants[source]=variant
            variant.use_nodes=True
            variant.diffuse_color=source.diffuse_color
            delivery_material(key,variant,images)
        # Data-linked slots can be shared by many objects. Once rewritten
        # their material no longer matches a source, so each is restored once.
        for ob in bpy.context.selected_objects:
            for slot in ob.material_slots:
                material=slot.material
                if material in variants:
                    replaced.append((slot,material))
                    slot.material=variants[material]
        bpy.context.view_layer.update()
        with TemporaryDirectory(dir=path.parent) as directory:
            candidate=Path(directory)/path.name
            result=bpy.ops.export_scene.gltf(filepath=str(candidate),export_format='GLB',
                                             use_selection=True,use_active_scene=True,export_apply=True,
                                             export_cameras=False,export_lights=False,export_yup=True,
                                             export_animations=animations)
            if 'FINISHED' not in result:raise RuntimeError(f'glTF export returned {result}')
            audit_glb(candidate)
            candidate.replace(path)
    finally:
        for slot,material in reversed(replaced):slot.material=material
        for variant in variants.values():bpy.data.materials.remove(variant)
        for material,name in original_names.items():material.name=name
        for im in images:bpy.data.images.remove(im)

def build():
    global LIVERY,PAINT
    parser=argparse.ArgumentParser()
    parser.add_argument('--out',default='out')
    parser.add_argument('--final',action='store_true',
                        help='deliver both sets in Cycles, full-resolution stills and a sixteen-second turntable')
    parser.add_argument('--livery',choices=LIVERIES,default=PASTE_LIVERY)
    parser.add_argument('--shots',type=shot_selection,default=SHOT_NAMES,
                        help='final still filenames without .png, comma separated, or none (default: all)')
    parser.add_argument('--turntable',type=turntable_range,default=(1,TURN_FRAMES),
                        help='inclusive global frame range A-B, or none (default: 1-480)')
    parser.add_argument('--skip-save',action='store_true',help='skip writing car.blend and car.glb')
    parser.add_argument('--engine',choices=('cycles','eevee'),default='cycles')
    parser.add_argument('--set',choices=('all','studio','parking'),default='all',
                        help='default: studio catalogue and beauties, then parking beauties')
    parser.add_argument('--samples',type=int)
    parser.add_argument('--res',type=resolution)
    parser.add_argument('--noise-threshold',type=float,help='Cycles adaptive noise threshold for the turntable (default .045)')
    argv=sys.argv[sys.argv.index('--')+1:] if '--' in sys.argv else []
    args=parser.parse_args(argv)
    if args.samples is not None and args.samples<1: parser.error('--samples must be a positive integer')
    if args.final:
        args.engine,args.set='cycles','all'
        if args.skip_save:
            stages={stage for stage,shots in FINAL_SHOTS.items()
                    if any(name in args.shots for name,_ in shots)}
            if args.turntable:stages.add('studio')
            if len(stages)<2:args.set=next(iter(stages),'studio')
    else:
        args.res=args.res or (1600,900)
        args.samples=args.samples or 128
    LIVERY=LIVERIES[args.livery]
    PAINT=LIVERY['finish']
    print_liveries(args.livery)
    if PASTE:
        args.set,args.skip_save='studio',True
        out=Path(bpy.app.tempdir or '.')
    else:
        out=(Path(__file__).resolve().parent/args.out).resolve();out.mkdir(parents=True,exist_ok=True)
    initialize();finish_materials()
    for s in [-1,1]:
        for part in (deck,fender_panels,flanks,canopy):
            opt(halfname(s)+' '+part.__name__,part,s)
        for detail in [skirt,engine_extractors,wiper_mirrors,surface_details,service_hardware,liveries]:
            opt(halfname(s)+' '+detail.__name__,detail,s)
        for front in [True,False]:
            opt(halfname(s)+(' front wheel' if front else ' rear wheel'),wheel,s,front)
    for detail in [nose_structure,scoop_fin,rear,wing,cockpit_tub,instrumentation]:opt(detail.__name__,detail)
    lighting=studio(args)
    worlds={}
    if args.set in ('all','studio'):
        worlds['studio']=environment('studio_small_09.hdr',-27,.34,paper=True)
    if args.set in ('all','parking'):
        sun=opt('aligned parking sun',parking_sun)
        worlds['parking']=environment('mall_parking_lot.hdr',PARKING_ROTATION,1.18,sun_lamp=sun is not None)
        opt('parking pavement',parking_ground)
        opt('painted parking bays',parking_bays)
        for s in (-1,1):parking_beams(halfname(s),s)
    initial_set='parking' if args.set=='parking' else 'studio'
    select_set(initial_set,worlds)
    cameras()
    scene_for_camera('front34',lighting)
    bpy.context.view_layer.update()
    opt('geometry report',report)
    bpy.ops.object.select_all(action='DESELECT')
    sc=bpy.context.scene;sc.render.filepath=str(out/'front34.png')
    if args.final:prepare_delivery(sc,args,worlds,out)
    # The saved scene opens on the intact, closed car in the hero camera.
    for screen in bpy.data.screens:
        for area in screen.areas:
            if area.type=='VIEW_3D':
                space=area.spaces.active
                space.region_3d.view_perspective='CAMERA'
                space.shading.type='MATERIAL';space.overlay.show_overlays=False
                space.shading.use_scene_world=space.shading.use_scene_lights=True
                space.clip_end=max(space.clip_end,200)
    if not args.skip_save:
        bpy.ops.file.pack_all()
        bpy.ops.wm.save_as_mainfile(filepath=str(out/'car.blend'))
        for g in GROUPS:
            for ob in COL[g].objects:ob.select_set(True)
        bpy.context.view_layer.objects.active=next(iter(COL['Body'].objects))
        opt('GLB export',export_car_glb,out/'car.glb',not args.final)
    def shoot(name,beauty=False,stage='studio'):
        cam=name
        if stage=='parking' and name=='rear34':cam='parking_rear34'
        if stage=='studio' and beauty and name=='rear':cam='rear_review'
        scene_for_camera(cam,lighting)
        prefix='beauty_parking_' if stage=='parking' else ('beauty_' if beauty else '')
        filename=prefix+name+'.png'
        sc.render.resolution_x,sc.render.resolution_y=(2400,1350) if beauty else args.res
        if name=='rear_target':sc.render.resolution_y=1560
        if args.engine=='cycles':
            sc.cycles.samples=256 if beauty else args.samples
            sc.cycles.use_adaptive_sampling=not beauty
            sc.cycles.time_limit=0 if beauty else 24
        else:
            sc.eevee.taa_render_samples=256 if beauty else args.samples
        render_to_disk(sc,out/filename)
        if cam=='rear_target':opt('red bar measurement',measure_red_bars,sc,out/filename)
        if stage=='parking' and LIVERY is LIVERIES['works']:opt('orange measurement '+filename,measure_orange,sc,out/filename,ORANGE_SWATCH[cam])
    if PASTE:
        sc.render.filepath='//'
        print('Car built. Press F12 to render it (Cycles); the cameras are in the Cameras collection.',flush=True)
    elif args.final:
        opt('delivery renders',final_renders,sc,lighting,worlds,out,args)
    elif 'studio' in worlds:
        for name in (key for key in CAMERAS if key not in ('side_low','parking_rear34','rear_review','rear_target')):
            opt('render '+name,shoot,name)
        for name in ('front34','rear34','rear','rear_target'):
            opt('studio beauty '+name,shoot,name,True)
    if not PASTE and not args.final and 'parking' in worlds:
        select_set('parking',worlds)
        for name in ('front34','rear34','side_low'):
            opt('parking beauty '+name,shoot,name,True,'parking')
    select_set(initial_set,worlds)
    scene_for_camera('hero' if args.final else 'front34',lighting)
    if FAILURES:
        print('\nFailures during build:',flush=True)
        for label,msg in FAILURES:print('  '+label+' — '+msg,flush=True)
    else:print('Completed all details and photographs.',flush=True)

if __name__=='__main__':build()
