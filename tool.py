"""Si TORC MXTA Hydraulic Torque Wrench: built entirely by this one script.

Based on the architecture of car.py (MIXAR VANTA 63).

Paste and run (Blender 4.0 or newer, including Blender 5.0+):
  1. File > New > General.  The script empties the file it runs in.
  2. Scripting tab > Text > New, paste this whole file, press Run Script (Alt+P).
  3. The wrench appears in a clean product studio, seen through the hero camera.
     Press F12 to render it in Cycles.

Command line (renders studio stills, saves tool.blend and tool.glb to ./out):
  blender -b -t 4 --python tool.py -- --out out
  blender -b -t 4 --python tool.py -- --out out --livery sitorc --final

Coordinates in metres:
  -X : front nose (torque chart nameplate)
  +X : rear reaction arm & foot
  -Y : square drive anvil side (left side)
  +Y : drive retainer side (right side)
  +Z : up (ground plane at z = 0.0)
"""
import argparse
import bisect
import math
import sys
import time
import traceback
from math import sin, cos, pi, sqrt, atan2
from pathlib import Path

import bpy
import numpy as np
from mathutils import Vector, Matrix

# Livery when pasted into Blender: 'sitorc', 'titanium', or 'safety'
PASTE_LIVERY = 'sitorc'

# User-editable parameters
PARAMS = {
    'SHOW_BRANDING': True,
    'LOGO_PATH': 'assets/logo_sitorc.png',
    'LOGO_SCALE': 1.0,
    'EXPLODED': False,
}

TAU = 2.0 * pi
GROUPS = ('Cuerpo', 'Cilindro', 'Cabezal', 'Acoples', 'Tornilleria', 'Branding')
COL, MAT, FAILURES = {}, {}, []
CAMERAS = {}
MESH_CACHE = {}

PAPER_LIGHT = (1.0, 1.0, 1.0, 1.0)
PAPER_STRENGTH = 2.6
TURN_FRAMES = 180

# Linear sRGB colours (tuned for rich saturation under AgX / Khronos PBR Neutral)
LIVERIES = {
    'sitorc': dict(
        finish='Black anodised alloy',
        body=(.007, .008, .010), body_metal=.52, body_rough=.25, body_coat=.38,
        accent=(.42, .003, .004), accent_metal=.18, accent_rough=.22, accent_coat=.55,
        cap=(.46, .005, .004),
        drive=(.42, .18, .072),
    ),
    'titanium': dict(
        finish='Bead-blasted titanium',
        body=(.24, .26, .28), body_metal=.88, body_rough=.32, body_coat=.10,
        accent=(.012, .09, .48), accent_metal=.32, accent_rough=.24, accent_coat=.45,
        cap=(.016, .12, .56),
        drive=(.14, .15, .17),
    ),
    'safety': dict(
        finish='Satin black alloy',
        body=(.008, .009, .011), body_metal=.50, body_rough=.27, body_coat=.30,
        accent=(.78, .44, .006), accent_metal=.15, accent_rough=.24, accent_coat=.45,
        cap=(.82, .48, .008),
        drive=(.42, .18, .072),
    ),
}
LIVERY = LIVERIES[PASTE_LIVERY]

# Material keys
BODY = 'Housing anodised'
COLLAR = 'Spline collar dark'
ACCENT = 'Accent crimson anodised'
BOOT_SOLE = 'Wear pad black'
DRIVE_BRONZE = 'Machined bronze drive'
DRIVE_DARK = 'Retainer steel'
CHROME = 'Machined stainless'
KNURL = 'Knurled stainless'
BRASS = 'Machined brass'
CAP_RED = 'Elastomer dust cap'
BOLT_BLACK = 'Black oxide steel'
BOLT_RECESS = 'Dark bore interior'
RIVET_SILVER = 'Brushed aluminium rivet'
FLOOR = 'Studio paper floor'

PASTE = '--' not in sys.argv


# ---------------------------------------------------------------------------
# Utilities (matching car.py patterns)
# ---------------------------------------------------------------------------

def opt(label, fn, *args, **kwargs):
    try:
        return fn(*args, **kwargs)
    except Exception as exc:
        FAILURES.append((label, str(exc)))
        print(f'[detail failed] {label}: {exc}', flush=True)
        traceback.print_exc()
        return None


def lerp(a, b, t):
    return a + (b - a) * t


def clamp(x, lo=0.0, hi=1.0):
    return max(lo, min(hi, x))


def seq(a, b, n):
    return [a + (b - a) * i / n for i in range(n + 1)]


def uniform(n):
    return [i / n for i in range(n + 1)]


def srgb(linear):
    linear = np.clip(np.asarray(linear, dtype=np.float32), 0.0, 1.0)
    return np.where(linear <= .0031308, 12.92 * linear, 1.055 * np.power(linear, 1.0 / 2.4) - .055)


def clear_file():
    """Empty the open file the way a factory reset would, keeping the window."""
    sc = bpy.context.scene
    for s in list(bpy.data.scenes):
        if s != sc:
            bpy.data.scenes.remove(s)
    for data in (bpy.data.objects, bpy.data.collections, bpy.data.meshes, bpy.data.curves,
                 bpy.data.materials, bpy.data.cameras, bpy.data.lights, bpy.data.worlds,
                 bpy.data.node_groups, bpy.data.textures, bpy.data.images):
        for item in list(data):
            try:
                data.remove(item)
            except Exception:
                pass


def initialize():
    if PASTE:
        clear_file()
    else:
        bpy.ops.wm.read_factory_settings(use_empty=True)
    for name in GROUPS + ('Studio', 'Camaras'):
        c = bpy.data.collections.new(name)
        bpy.context.scene.collection.children.link(c)
        COL[name] = c
    bpy.context.scene.unit_settings.system = 'METRIC'


def set_input(node, name, value=None, *, source=None):
    """Set a constant or connect a socket across Principled BSDF versions."""
    if name in node.inputs:
        socket = node.inputs[name]
        if source is None:
            socket.default_value = value
        else:
            node.id_data.links.new(source, socket)
        return True
    return False


def make_image(name, rgba, space='sRGB'):
    H, W = rgba.shape[:2]
    im = bpy.data.images.new(name, width=W, height=H, alpha=True)
    im.colorspace_settings.name = space
    # Blender images are bottom-to-top; callers pass top-to-bottom arrays.
    flipped = np.ascontiguousarray(rgba[::-1], dtype=np.float32)
    im.pixels.foreach_set(flipped.ravel())
    im.update()
    im.pack()
    return im


# ---------------------------------------------------------------------------
# Materials
# ---------------------------------------------------------------------------

def mat(name, rgb, metal=0.0, rough=.4, coat=0.0, coat_rough=.12, aniso=0.0, alpha=1.0):
    m = bpy.data.materials.new(name)
    m.use_nodes = True
    m.diffuse_color = (*rgb, alpha)
    p = m.node_tree.nodes.get('Principled BSDF')
    for k, v in [('Base Color', (*rgb, 1.0)), ('Metallic', metal), ('Roughness', rough),
                 ('Coat Weight', coat), ('Coat Roughness', coat_rough),
                 ('Anisotropic', aniso), ('Alpha', alpha)]:
        set_input(p, k, v)
    MAT[name] = m
    return m


def add_anodised_grain(material, scale=900.0, rough_lo=.23, rough_hi=.33, bump_strength=.045):
    """Subtle bead-blasted / finely machined micro-grain for anodised aluminium."""
    nt = material.node_tree
    p = nt.nodes.get('Principled BSDF')
    tc = nt.nodes.new('ShaderNodeTexCoord')
    noise = nt.nodes.new('ShaderNodeTexNoise')
    noise.inputs['Scale'].default_value = scale
    noise.inputs['Detail'].default_value = 6.0
    noise.inputs['Roughness'].default_value = .65
    nt.links.new(tc.outputs['Object'], noise.inputs['Vector'])

    mr = nt.nodes.new('ShaderNodeMapRange')
    mr.inputs['To Min'].default_value = rough_lo
    mr.inputs['To Max'].default_value = rough_hi
    nt.links.new(noise.outputs['Fac'], mr.inputs['Value'])
    set_input(p, 'Roughness', source=mr.outputs['Result'])

    bump = nt.nodes.new('ShaderNodeBump')
    bump.inputs['Strength'].default_value = bump_strength
    bump.inputs['Distance'].default_value = .00008
    nt.links.new(noise.outputs['Fac'], bump.inputs['Height'])
    set_input(p, 'Normal', source=bump.outputs['Normal'])


def add_knurl_bump(material):
    """Fine diamond-pattern knurling bump for the hydraulic coupler locking sleeve."""
    nt = material.node_tree
    p = nt.nodes.get('Principled BSDF')
    tc = nt.nodes.new('ShaderNodeTexCoord')
    sep = nt.nodes.new('ShaderNodeSeparateXYZ')
    nt.links.new(tc.outputs['Object'], sep.inputs['Vector'])

    # Combine diagonal waves in X and Y+Z for diamond knurl micro-relief
    def wave(rot_scale, offset=0.0):
        w = nt.nodes.new('ShaderNodeTexWave')
        w.wave_type = 'BANDS'
        w.bands_direction = 'DIAGONAL'
        w.wave_profile = 'SAW'
        w.inputs['Scale'].default_value = rot_scale
        w.inputs['Distortion'].default_value = 0.0
        w.inputs['Phase Offset'].default_value = offset
        nt.links.new(tc.outputs['Object'], w.inputs['Vector'])
        return w.outputs['Fac']

    w1 = wave(115.0, 0.0)
    w2 = wave(115.0, 1.57)
    mul = nt.nodes.new('ShaderNodeMath')
    mul.operation = 'MULTIPLY'
    nt.links.new(w1, mul.inputs[0])
    nt.links.new(w2, mul.inputs[1])

    bump = nt.nodes.new('ShaderNodeBump')
    bump.inputs['Strength'].default_value = .45
    bump.inputs['Distance'].default_value = .00045
    nt.links.new(mul.outputs['Value'], bump.inputs['Height'])
    set_input(p, 'Normal', source=bump.outputs['Normal'])


def add_bronze_machining(material):
    """Subtle turned/milled sheen on the bronze square drive anvil."""
    nt = material.node_tree
    p = nt.nodes.get('Principled BSDF')
    tc = nt.nodes.new('ShaderNodeTexCoord')
    noise = nt.nodes.new('ShaderNodeTexNoise')
    noise.inputs['Scale'].default_value = 320.0
    noise.inputs['Detail'].default_value = 4.0
    nt.links.new(tc.outputs['Object'], noise.inputs['Vector'])
    mr = nt.nodes.new('ShaderNodeMapRange')
    mr.inputs['To Min'].default_value = .19
    mr.inputs['To Max'].default_value = .30
    nt.links.new(noise.outputs['Fac'], mr.inputs['Value'])
    set_input(p, 'Roughness', source=mr.outputs['Result'])
    bump = nt.nodes.new('ShaderNodeBump')
    bump.inputs['Strength'].default_value = .035
    bump.inputs['Distance'].default_value = .00006
    nt.links.new(noise.outputs['Fac'], bump.inputs['Height'])
    set_input(p, 'Normal', source=bump.outputs['Normal'])


def floor_finish():
    """Seamless white product-photography cyclorama falloff along camera rays."""
    nt = MAT[FLOOR].node_tree
    ground = nt.nodes.get('Principled BSDF')
    geo = nt.nodes.new('ShaderNodeNewGeometry')
    dist = nt.nodes.new('ShaderNodeVectorMath')
    dist.operation = 'LENGTH'
    nt.links.new(geo.outputs['Position'], dist.inputs[0])

    fade = nt.nodes.new('ShaderNodeMapRange')
    for k, v in [('From Min', .28), ('From Max', 1.35), ('To Min', 0.0), ('To Max', 1.0)]:
        fade.inputs[k].default_value = v
    nt.links.new(dist.outputs['Value'], fade.inputs['Value'])

    rays = nt.nodes.new('ShaderNodeLightPath')
    cam_fade = nt.nodes.new('ShaderNodeMath')
    cam_fade.operation = 'MULTIPLY'
    nt.links.new(fade.outputs['Result'], cam_fade.inputs[0])
    nt.links.new(rays.outputs['Is Camera Ray'], cam_fade.inputs[1])

    paper = nt.nodes.new('ShaderNodeEmission')
    paper.inputs['Color'].default_value = PAPER_LIGHT
    paper.inputs['Strength'].default_value = PAPER_STRENGTH

    blend = nt.nodes.new('ShaderNodeMixShader')
    nt.links.new(cam_fade.outputs[0], blend.inputs[0])
    nt.links.new(ground.outputs[0], blend.inputs[1])
    nt.links.new(paper.outputs[0], blend.inputs[2])
    nt.links.new(blend.outputs[0], nt.nodes.get('Material Output').inputs['Surface'])


def finish_materials():
    body = mat(BODY, LIVERY['body'], LIVERY['body_metal'], LIVERY['body_rough'],
               LIVERY['body_coat'], .16)
    add_anodised_grain(body, scale=850.0, rough_lo=.22, rough_hi=.32, bump_strength=.04)

    collar = mat(COLLAR, (.019, .020, .023), .78, .24, .18, .14)
    add_anodised_grain(collar, scale=1100.0, rough_lo=.19, rough_hi=.27, bump_strength=.03)

    accent = mat(ACCENT, LIVERY['accent'], LIVERY['accent_metal'], LIVERY['accent_rough'],
                 LIVERY['accent_coat'], .10)
    add_anodised_grain(accent, scale=950.0, rough_lo=.20, rough_hi=.29, bump_strength=.03)

    mat(BOOT_SOLE, (.008, .009, .010), .35, .44, .05)

    bronze = mat(DRIVE_BRONZE, LIVERY['drive'], .92, .24, .08, .12, aniso=.25)
    add_bronze_machining(bronze)

    mat(DRIVE_DARK, (.022, .024, .027), .82, .28)
    mat(CHROME, (.76, .78, .80), .96, .16, aniso=.20)

    knurl = mat(KNURL, (.72, .74, .76), .95, .26)
    add_knurl_bump(knurl)

    mat(BRASS, (.74, .54, .18), .93, .22)
    mat(CAP_RED, LIVERY['cap'], .02, .36, .18, .22)
    mat(BOLT_BLACK, (.018, .020, .022), .85, .28)
    mat(BOLT_RECESS, (.004, .004, .005), .20, .65)
    mat(RIVET_SILVER, (.68, .70, .72), .90, .24)

    mat(FLOOR, (.86, .87, .88), 0.0, .62)
    opt('cyclorama falloff', floor_finish)


# ---------------------------------------------------------------------------
# Mesh & Geometry Builders
# ---------------------------------------------------------------------------

def mesh(name, vs, fs, material, group, smooth=False, uv=None):
    me = bpy.data.meshes.new(name)
    me.from_pydata(vs, [], fs)
    me.update()
    ob = bpy.data.objects.new(name, me)
    COL[group].objects.link(ob)
    me.materials.append(MAT[material] if isinstance(material, str) else material)
    if smooth:
        me.polygons.foreach_set('use_smooth', np.ones(len(me.polygons), dtype=bool))
    if uv is not None:
        layer = me.uv_layers.new(name='UVMap')
        vals = np.asarray(uv, dtype=np.float32)
        if len(vals) == len(vs):
            idx = np.empty(len(me.loops), dtype=np.int32)
            me.loops.foreach_get('vertex_index', idx)
            vals = vals[idx]
        flat = np.asarray(vals, dtype=np.float32).ravel()
        if hasattr(layer, 'uv'):
            layer.uv.foreach_set('vector', flat)
        else:
            layer.data.foreach_set('uv', flat)
    return ob


def bevel(ob, width, segments=3):
    if width and width > 0:
        m = ob.modifiers.new('Bevel', 'BEVEL')
        m.width = width
        m.segments = segments
        m.limit_method = 'ANGLE'
        m.angle_limit = math.radians(28)
        m.harden_normals = False
        wn = ob.modifiers.new('WeightedNormal', 'WEIGHTED_NORMAL')
        wn.keep_sharp = True
    return ob


def solid(ob, thickness, offset=-1.0):
    if thickness:
        m = ob.modifiers.new('Solidify', 'SOLIDIFY')
        m.thickness = thickness
        m.offset = offset
    return ob


def extrude_xz(name, profile_xz, y0, y1, material, group, bevel_w=.0025, segs=4):
    """Extrude a 2D (x, z) polygon along Y from y0 to y1."""
    n = len(profile_xz)
    # Ensure consistent winding in (x, z)
    pts = np.asarray(profile_xz, dtype=np.float64)
    area = np.sum(pts[:, 0] * np.roll(pts[:, 1], -1) - np.roll(pts[:, 0], -1) * pts[:, 1])
    if area < 0:
        profile_xz = list(reversed(profile_xz))
    vs = [(x, y0, z) for x, z in profile_xz] + [(x, y1, z) for x, z in profile_xz]
    fs = [tuple(range(n)), tuple(reversed(range(n, 2 * n)))]
    for i in range(n):
        j = (i + 1) % n
        fs.append((i, i + n, j + n, j))
    ob = mesh(name, vs, fs, material, group, smooth=True)
    return bevel(ob, bevel_w, segs)


def box(name, center, dims, material, group, r=.0015, segs=3):
    cx, cy, cz = center
    dx, dy, dz = [d * 0.5 for d in dims]
    prof = [(cx - dx, cz - dz), (cx + dx, cz - dz), (cx + dx, cz + dz), (cx - dx, cz + dz)]
    return extrude_xz(name, prof, cy - dy, cy + dy, material, group, r, segs)


def lathe(name, profile_rz, origin, axis, material, group, n=48, cap_ends=True):
    """Revolve a list of (radius, axial_offset) points around an arbitrary axis."""
    ax = Vector(axis).normalized()
    ref = Vector((0, 0, 1)) if abs(ax.z) < 0.85 else Vector((1, 0, 0))
    u = ax.cross(ref).normalized()
    v = ax.cross(u).normalized()
    orig = Vector(origin)

    vs, fs = [], []
    m = len(profile_rz)
    for r, h in profile_rz:
        c = orig + ax * h
        for k in range(n):
            a = TAU * k / n
            p = c + (u * cos(a) + v * sin(a)) * r
            vs.append(tuple(p))
    for i in range(m - 1):
        for k in range(n):
            kn = (k + 1) % n
            fs.append((i * n + k, i * n + kn, (i + 1) * n + kn, (i + 1) * n + k))
    if cap_ends:
        if profile_rz[0][0] > 1e-6:
            fs.append(tuple(reversed(range(n))))
        if profile_rz[-1][0] > 1e-6:
            fs.append(tuple(range((m - 1) * n, m * n)))
    return mesh(name, vs, fs, material, group, smooth=True)


def cylinder(name, a, b, r, material, group, n=36, chamfer=0.0):
    va, vb = Vector(a), Vector(b)
    d = vb - va
    L = d.length
    if chamfer > 0 and 2 * chamfer < L:
        prof = [(r - chamfer, 0.0), (r, chamfer), (r, L - chamfer), (r - chamfer, L)]
    else:
        prof = [(r, 0.0), (r, L)]
    return lathe(name, prof, va, d, material, group, n=n, cap_ends=True)


def hex_prism(name, origin, axis, flats_r, length, material, group, chamfer=.0006):
    """6-sided hex fitting (brass or chrome hydraulic nut)."""
    # circumradius from across-flats radius
    R = flats_r / cos(pi / 6.0)
    if chamfer > 0 and 2 * chamfer < length:
        prof = [(R * .94, 0.0), (R, chamfer), (R, length - chamfer), (R * .94, length)]
    else:
        prof = [(R, 0.0), (R, length)]
    ob = lathe(name, prof, origin, axis, material, group, n=6, cap_ends=True)
    # Flat-shaded hex faces with bevel look crisp
    ob.data.polygons.foreach_set('use_smooth', np.zeros(len(ob.data.polygons), dtype=bool))
    return bevel(ob, .00035, 2)


def tube(name, points, r, material, group, sides=16, closed=False):
    path = [Vector(p) for p in points]
    vs, fs = [], []
    n_pts = len(path)
    n_vec = None
    for i, p in enumerate(path):
        if closed:
            t = (path[(i + 1) % n_pts] - path[(i - 1) % n_pts]).normalized()
        else:
            t = (path[min(i + 1, n_pts - 1)] - path[max(i - 1, 0)]).normalized()
        if n_vec is None:
            ref = Vector((0, 0, 1)) if abs(t.z) < .85 else Vector((1, 0, 0))
            n_vec = t.cross(ref).normalized()
        else:
            n_vec = (n_vec - t * n_vec.dot(t)).normalized()
        b_vec = t.cross(n_vec)
        for k in range(sides):
            a = TAU * k / sides
            vs.append(tuple(p + (n_vec * cos(a) + b_vec * sin(a)) * r))
    segs = n_pts if closed else n_pts - 1
    for i in range(segs):
        i_next = (i + 1) % n_pts
        for j in range(sides):
            jn = (j + 1) % sides
            fs.append((i * sides + j, i * sides + jn, i_next * sides + jn, i_next * sides + j))
    if not closed:
        fs.append(tuple(reversed(range(sides))))
        fs.append(tuple(range((n_pts - 1) * sides, n_pts * sides)))
    return mesh(name, vs, fs, material, group, smooth=True)


def patch(name, fn, us, vs, material, group, normal=None, thick=0.0, tex=False):
    us, vs = list(us), list(vs)
    nv = len(vs)
    pts = [tuple(fn(u, v)) for u in us for v in vs]
    fs = [(i * nv + j, (i + 1) * nv + j, (i + 1) * nv + j + 1, i * nv + j + 1)
          for i in range(len(us) - 1) for j in range(nv - 1)]
    if normal is not None:
        f = fs[len(fs) // 2]
        a, b, c = [Vector(pts[k]) for k in f[:3]]
        if (b - a).cross(c - a).dot(Vector(normal)) < 0:
            fs = [f[::-1] for f in fs]
    uv = [(u, v) for u in us for v in vs] if tex else None
    ob = mesh(name, pts, fs, material, group, smooth=True, uv=uv)
    return solid(ob, thick) if thick else ob


def socket_bolt(name, pos, axis, r=.0052, recessed=True, group='Tornilleria'):
    """Detailed M6/M8 black-oxide socket head cap screw with optional counterbore pocket."""
    key = ('shcs', round(r, 5), recessed)
    if key not in MESH_CACHE:
        vs, fs = [], []
        n = 24
        # Outer counterbore collar + bolt head + chamfer + hex socket cavity
        rings = []
        if recessed:
            rings.extend([
                (r * 1.24, -.0003, False),
                (r * 1.24, .0002, False),
                (r * 1.06, .0002, False),
                (r * 1.04, -.0016, False),
            ])
        rings.extend([
            (r * .96, -.0016 if recessed else 0.0, False),
            (r * .96, .0010, False),
            (r * .84, .0016, False),
            (r * .50, .0016, True),
            (r * .47, -.0008, True),
        ])
        for rad, h, is_hex in rings:
            for k in range(n):
                a = TAU * k / n
                rr = rad * (cos(pi / 6.0) / cos((a % (pi / 3.0)) - pi / 6.0) if is_hex else 1.0)
                vs.append((rr * cos(a), rr * sin(a), h))
        for i in range(len(rings) - 1):
            for k in range(n):
                kn = (k + 1) % n
                fs.append((i * n + k, i * n + kn, (i + 1) * n + kn, (i + 1) * n + k))
        fs.append(tuple(range((len(rings) - 1) * n, len(rings) * n)))
        ob = mesh(name, vs, fs, BOLT_BLACK, group, smooth=True)
        ob.data.materials.append(MAT[BOLT_RECESS])
        # Darken the hex socket floor and counterbore shadow ring
        ob.data.polygons[-1].material_index = 1
        if recessed:
            for idx in range(2 * n, 3 * n):
                ob.data.polygons[idx].material_index = 1
        MESH_CACHE[key] = ob.data
    else:
        ob = bpy.data.objects.new(name, MESH_CACHE[key])
        COL[group].objects.link(ob)
    ob.location = pos
    ob.rotation_euler = Vector(axis).normalized().to_track_quat('Z', 'Y').to_euler()
    return ob


# ---------------------------------------------------------------------------
# Component 1: Main Drive Head Housing & Spline Collar
# ---------------------------------------------------------------------------

def housing_profile():
    """Outer side-elevation (x, z) profile of the main drive head housing."""
    pts = []
    # Top flat deck from rear collar to upper-front tangent
    pts.append((-0.002, 0.1255))
    pts.append((-0.056, 0.1255))

    # Upper-front sweeping arc from (-0.056, 0.1255) down to nose (-0.115, 0.062)
    for t in seq(0.0, 1.0, 22)[1:]:
        ang = lerp(pi / 2.0, pi, t)
        x = -0.056 + 0.059 * cos(ang)
        z = 0.062 + 0.0635 * sin(ang)
        pts.append((x, z))

    # Lower-front nose wrapping around the square drive center (-0.073, 0.036)
    for t in seq(0.0, 1.0, 20)[1:]:
        ang = lerp(pi, 1.56 * pi, t)
        x = -0.073 + 0.042 * cos(ang) * (1.0 - 0.14 * t)
        z = 0.036 + 0.036 * sin(ang)
        pts.append((x, max(0.0, z)))

    # Bottom-rear diagonal slope rising cleanly toward the spline collar
    p0 = Vector(pts[-1])
    p1 = Vector((-0.042, 0.011))
    p2 = Vector((-0.018, 0.040))
    p3 = Vector((-0.002, 0.061))
    for t in seq(0.0, 1.0, 14)[1:]:
        u = 1.0 - t
        q = (u ** 3) * p0 + 3 * (u ** 2) * t * p1 + 3 * u * (t ** 2) * p2 + (t ** 3) * p3
        pts.append((q.x, q.y))
    return pts


def build_housing():
    # Main drive head body (width 64 mm, y in [-0.032, +0.032])
    prof = housing_profile()
    extrude_xz('Main drive housing', prof, -0.032, 0.032, BODY, 'Cuerpo', bevel_w=.0045, segs=5)

    # Anti-reverse pawl / release shroud boss on lower-rear corner (both sides)
    shroud_prof = [
        (-0.043, 0.044),
        (-0.019, 0.041),
        (-0.002, 0.057),
        (-0.002, 0.071),
        (-0.025, 0.061),
        (-0.041, 0.052),
    ]
    for s, tag in ((-1, 'LH'), (1, 'RH')):
        y_in = s * 0.0305
        y_out = s * 0.0342
        extrude_xz(f'{tag} pawl shroud boss', shroud_prof,
                   min(y_in, y_out), max(y_in, y_out), COLLAR, 'Cuerpo', bevel_w=.0014, segs=3)

    # Rear stepped cylindrical spline collar connecting main body to reaction arm
    collar_axis = (1.0, 0.0, 0.0)
    collar_origin = (-0.003, 0.0, 0.0925)
    collar_prof = [
        (0.0325, 0.000),
        (0.0342, 0.0015),
        (0.0342, 0.0075),
        (0.0330, 0.0082),
        (0.0330, 0.0098),
        (0.0342, 0.0105),
        (0.0342, 0.0145),
        (0.0325, 0.0160),
    ]
    lathe('Spline collar', collar_prof, collar_origin, collar_axis, COLLAR, 'Cuerpo', n=64)


# ---------------------------------------------------------------------------
# Component 2: Reaction Arm & Red Anodised Reaction Boot
# ---------------------------------------------------------------------------

def reaction_arm_profile():
    """Side-elevation (x, z) profile of the reaction arm + cylindrical hub."""
    pts = []
    # Top horizontal crest of cylindrical hub
    pts.append((0.012, 0.1275))
    pts.append((0.070, 0.1275))

    # Rounded rear shoulder transitioning onto angled rear spine
    p0 = Vector((0.070, 0.1275))
    p1 = Vector((0.086, 0.1275))
    p2 = Vector((0.091, 0.114))
    p3 = Vector((0.095, 0.095))
    for t in seq(0.0, 1.0, 12)[1:]:
        u = 1.0 - t
        q = (u ** 3) * p0 + 3 * (u ** 2) * t * p1 + 3 * u * (t ** 2) * p2 + (t ** 3) * p3
        pts.append((q.x, q.y))

    # Angled rear spine down to top of red boot
    pts.append((0.111, 0.022))

    # Horizontal bottom seat for the red boot
    pts.append((0.056, 0.022))

    # Smooth concave inner arch sweeping up to underside of cylinder hub
    q0 = Vector((0.056, 0.022))
    q1 = Vector((0.048, 0.042))
    q2 = Vector((0.032, 0.058))
    q3 = Vector((0.012, 0.058))
    for t in seq(0.0, 1.0, 18)[1:]:
        u = 1.0 - t
        q = (u ** 3) * q0 + 3 * (u ** 2) * t * q1 + 3 * u * (t ** 2) * q2 + (t ** 3) * q3
        pts.append((q.x, q.y))
    return pts


def build_reaction_arm():
    # Build the reaction arm with realistic Y-taper (wider cylindrical hub, narrower foot)
    # Matching HydTorqueWrench03.png where the cylinder hub is ~70 mm wide and foot is ~54 mm wide.
    prof = reaction_arm_profile()
    n = len(prof)

    def half_width(x, z):
        # Smoothly taper from 0.0345 at hub (z >= 0.088) to 0.0268 at boot (z <= 0.025)
        t = clamp((z - 0.024) / (0.092 - 0.024))
        t_smooth = t * t * (3.0 - 2.0 * t)
        w = lerp(0.0268, 0.0348, t_smooth)
        # Slightly round the top cylindrical crest of the hub
        if z > 0.118 and x < 0.080:
            dz = clamp((z - 0.0925) / 0.0355)
            cyl_w = 0.0355 * sqrt(max(0.06, 1.0 - dz * dz * 0.55))
            w = min(w, cyl_w)
        return w

    # Create tapered solid mesh
    pts_np = np.asarray(prof, dtype=np.float64)
    area = np.sum(pts_np[:, 0] * np.roll(pts_np[:, 1], -1) - np.roll(pts_np[:, 0], -1) * pts_np[:, 1])
    if area < 0:
        prof = list(reversed(prof))

    # Multi-slice cross-section along Y so the top hub looks truly cylindrical!
    slices = [-1.0, -0.82, -0.45, 0.45, 0.82, 1.0]
    vs, fs = [], []
    for s_idx, sy in enumerate(slices):
        for x, z in prof:
            hw = half_width(x, z)
            # Round the top edge into a barrel near z > 0.115
            z_mod = z
            if z > 0.112 and x < 0.084:
                drop = (1.0 - sqrt(max(0.0, 1.0 - sy * sy * 0.48))) * 0.011
                z_mod = z - drop * clamp((z - 0.112) / 0.0155)
            vs.append((x, sy * hw, z_mod))

    # End caps
    fs.append(tuple(range(n)))
    fs.append(tuple(reversed(range((len(slices) - 1) * n, len(slices) * n))))
    for s_idx in range(len(slices) - 1):
        a0 = s_idx * n
        b0 = (s_idx + 1) * n
        for i in range(n):
            j = (i + 1) % n
            fs.append((a0 + i, b0 + i, b0 + j, a0 + j))

    arm = mesh('Reaction arm body', vs, fs, BODY, 'Cilindro', smooth=True)
    bevel(arm, .0025, 4)

    # Red anodised reaction boot / foot pad (z = 0.002..0.0225)
    boot_prof = [
        (0.0545, 0.0020),
        (0.1150, 0.0020),
        (0.1112, 0.0222),
        (0.0545, 0.0222),
    ]
    extrude_xz('Reaction boot red', boot_prof, -0.0278, 0.0278, ACCENT, 'Cilindro',
               bevel_w=.0016, segs=3)

    # Thin black wear sole beneath the red boot (resting cleanly on z = 0.000)
    sole_prof = [
        (0.0550, 0.0000),
        (0.1145, 0.0000),
        (0.1145, 0.0022),
        (0.0550, 0.0022),
    ]
    extrude_xz('Reaction boot sole', sole_prof, -0.0272, 0.0272, BOOT_SOLE, 'Cilindro',
               bevel_w=.0005, segs=2)


# ---------------------------------------------------------------------------
# Component 3: Bronze Square Drive Assembly
# ---------------------------------------------------------------------------

def rounded_square_pts(cx, cz, half_size, corner_r, n_corner=8):
    """2D (x, z) rounded square profile for the heavy-duty square drive anvil."""
    pts = []
    centers = [
        (cx + half_size - corner_r, cz + half_size - corner_r, 0.0, pi / 2.0),
        (cx - half_size + corner_r, cz + half_size - corner_r, pi / 2.0, pi),
        (cx - half_size + corner_r, cz - half_size + corner_r, pi, 1.5 * pi),
        (cx + half_size - corner_r, cz - half_size + corner_r, 1.5 * pi, TAU),
    ]
    for ox, oz, a0, a1 in centers:
        for a in seq(a0, a1, n_corner)[:-1]:
            pts.append((ox + corner_r * cos(a), oz + corner_r * sin(a)))
    return pts


def build_square_drive():
    cx, cz = -0.073, 0.036

    # Retaining bezel / snap ring on LH (-Y) side
    lathe('LH drive retaining ring',
          [(0.0225, 0.0), (0.0268, 0.0), (0.0268, 0.0022), (0.0258, 0.0030),
           (0.0228, 0.0030), (0.0225, 0.0022)],
          (cx, -0.0315, cz), (0.0, -1.0, 0.0), DRIVE_DARK, 'Cabezal', n=64, cap_ends=False)

    # Stepped bronze circular drive hub / bushing on LH (-Y) side
    lathe('LH bronze drive hub',
          [(0.0230, 0.0), (0.0230, 0.0048), (0.0218, 0.0062),
           (0.0185, 0.0062), (0.0185, 0.0040)],
          (cx, -0.0315, cz), (0.0, -1.0, 0.0), DRIVE_BRONZE, 'Cabezal', n=64, cap_ends=True)

    # Protruding bronze square drive anvil (31 mm flat-to-flat, rounded machined corners)
    sq = rounded_square_pts(cx, cz, half_size=0.0162, corner_r=0.0052, n_corner=8)
    extrude_xz('Square drive anvil', sq, -0.0675, -0.0360, DRIVE_BRONZE, 'Cabezal',
               bevel_w=.0022, segs=4)

    # Central blind retaining bore flush/recessed in the front face of the square drive
    cylinder('Drive center bore', (cx, -0.0676, cz), (cx, -0.0600, cz),
             .0030, BOLT_RECESS, 'Cabezal', n=32)

    # Cross-hole for socket locking pin flush on the top flat of the square drive
    cylinder('Drive locking pin hole', (cx, -0.052, cz + 0.0163), (cx, -0.052, cz + 0.0100),
             .0028, BOLT_RECESS, 'Cabezal', n=24)

    # Opposite side (+Y) stepped drive retainer cap & push-through release button
    lathe('RH drive retaining ring',
          [(0.0225, 0.0), (0.0268, 0.0), (0.0268, 0.0022), (0.0258, 0.0030),
           (0.0228, 0.0030), (0.0225, 0.0022)],
          (cx, 0.0315, cz), (0.0, 1.0, 0.0), DRIVE_DARK, 'Cabezal', n=64, cap_ends=False)
    lathe('RH bronze retainer bushing',
          [(0.0226, 0.0), (0.0226, 0.0050), (0.0205, 0.0068),
           (0.0125, 0.0068), (0.0115, 0.0055)],
          (cx, 0.0315, cz), (0.0, 1.0, 0.0), DRIVE_BRONZE, 'Cabezal', n=64, cap_ends=True)
    lathe('RH release button',
          [(0.0108, 0.0), (0.0108, 0.0022), (0.0096, 0.0034), (0.0001, 0.0036)],
          (cx, 0.0368, cz), (0.0, 1.0, 0.0), DRIVE_DARK, 'Cabezal', n=40, cap_ends=True)


# ---------------------------------------------------------------------------
# Component 4: Top 360x180 Hydraulic Swivel Manifold & Twin Couplers
# ---------------------------------------------------------------------------

def build_coupler(tag, y_off):
    """Single hydraulic quick-disconnect coupler with brass adapter, knurled sleeve,
    red ribbed dust cap, and flexible red tether lanyard."""
    tilt = math.radians(7.5)
    axis = Vector((cos(tilt), 0.0, sin(tilt)))
    origin = Vector((-0.001, y_off, 0.1485))

    def pt(u):
        return origin + axis * u

    # 1. Dark port collar
    cylinder(f'{tag} port boss', pt(0.0), pt(0.0045), .0084, COLLAR, 'Acoples', n=28)

    # 2. Red tether anchor collar ring
    lathe(f'{tag} tether ring',
          [(0.0085, 0.0), (0.0112, 0.0), (0.0112, 0.0026), (0.0085, 0.0026)],
          pt(0.0030), axis, CAP_RED, 'Acoples', n=32, cap_ends=False)

    # 3. Brass hex adapter fitting
    hex_prism(f'{tag} brass hex adapter', pt(0.0045), axis, .0090, .0115, BRASS, 'Acoples')
    cylinder(f'{tag} brass neck', pt(0.0155), pt(0.0185), .0080, BRASS, 'Acoples', n=28)

    # 4. Machined chrome/stainless coupler body & hex flats
    hex_prism(f'{tag} coupler hex body', pt(0.0185), axis, .0102, .0145, CHROME, 'Acoples')
    lathe(f'{tag} coupler shoulder',
          [(0.0098, 0.0), (0.0112, 0.001), (0.0112, 0.0045), (0.0096, 0.0052)],
          pt(0.0325), axis, CHROME, 'Acoples', n=40)

    # 5. Knurled sliding locking sleeve (with real micro-flutes + diamond bump)
    lathe(f'{tag} knurled sleeve',
          [(0.0108, 0.0), (0.0119, 0.0012), (0.0119, 0.0205), (0.0108, 0.0218)],
          pt(0.0365), axis, KNURL, 'Acoples', n=48)
    # Subtle circumferential relief groove on the chrome sleeve
    lathe(f'{tag} sleeve groove',
          [(0.0114, 0.0), (0.0114, 0.0016)],
          pt(0.0350), axis, DRIVE_DARK, 'Acoples', n=36, cap_ends=False)

    # 6. Front chrome nose ring
    cylinder(f'{tag} coupler nose', pt(0.0580), pt(0.0620), .0102, CHROME, 'Acoples', n=36)

    # 7. Red molded plastic dust cap with axial grip ribs
    lathe(f'{tag} red dust cap',
          [(0.0110, 0.0), (0.0124, 0.0014), (0.0124, 0.0155),
           (0.0112, 0.0172), (0.0095, 0.0178), (0.0001, 0.0180)],
          pt(0.0600), axis, CAP_RED, 'Acoples', n=44, cap_ends=True)

    # Axial grip ribs around the red dust cap
    ref_u = Vector((0.0, 1.0, 0.0))
    ref_v = axis.cross(ref_u).normalized()
    for k in range(8):
        ang = TAU * k / 8.0
        rad_dir = ref_u * cos(ang) + ref_v * sin(ang)
        p_a = pt(0.0625) + rad_dir * 0.0122
        p_b = pt(0.0750) + rad_dir * 0.0122
        cylinder(f'{tag} cap rib {k}', p_a, p_b, .0010, CAP_RED, 'Acoples', n=10)

    # 8. Red flexible tether loop / lanyard drooping gracefully beneath the coupler
    side_sign = -1.0 if y_off < 0 else 1.0
    p_start = pt(0.0042) + Vector((0.0, side_sign * 0.002, -0.0105))
    p_end = pt(0.0690) + Vector((0.0, side_sign * 0.002, -0.0118))
    c1 = pt(0.012) + Vector((0.0, side_sign * 0.006, -0.0255))
    c2 = pt(0.048) + Vector((0.0, side_sign * 0.006, -0.0250))
    lanyard_pts = []
    for t in seq(0.0, 1.0, 24):
        u = 1.0 - t
        q = (u ** 3) * p_start + 3 * (u ** 2) * t * c1 + 3 * u * (t ** 2) * c2 + (t ** 3) * p_end
        lanyard_pts.append(q)
    tube(f'{tag} red tether lanyard', lanyard_pts, .00155, CAP_RED, 'Acoples', sides=14)


def build_hydraulics():
    sx = -0.034

    # Stepped circular 360-degree swivel base collar sitting on top deck (z = 0.1255)
    lathe('Swivel base collar',
          [(0.0205, 0.000), (0.0205, 0.0038), (0.0185, 0.0048),
           (0.0176, 0.0052), (0.0176, 0.0085), (0.0190, 0.0095),
           (0.0190, 0.0118), (0.0160, 0.0125)],
          (sx, 0.0, 0.1250), (0.0, 0.0, 1.0), BODY, 'Acoples', n=56)

    # Swivel yoke / clevis cheeks rising from the base collar
    yoke_prof = [
        (sx - 0.0125, 0.1355),
        (sx + 0.0125, 0.1355),
        (sx + 0.0125, 0.1510),
    ]
    for a in seq(0.0, pi, 14):
        yoke_prof.append((sx + 0.0125 * cos(a), 0.1510 + 0.0115 * sin(a)))
    extrude_xz('Swivel clevis block', yoke_prof, -0.0115, 0.0115, BODY, 'Acoples',
               bevel_w=.0018, segs=3)

    # Horizontal 180-degree pivot barrel & side ears
    cylinder('Swivel pivot barrel', (sx, -0.0245, 0.1495), (sx, 0.0245, 0.1495),
             .0108, COLLAR, 'Acoples', n=40, chamfer=.0015)

    # Rectangular manifold extension block carrying the two hydraulic ports
    box('Hydraulic manifold block', (-0.019, 0.0, 0.1490), (0.036, 0.048, 0.0225),
        BODY, 'Acoples', r=.0022, segs=3)

    # Twin parallel quick-disconnect couplers (LH and RH)
    for tag, y_off in (('LH', -0.0156), ('RH', 0.0156)):
        opt(f'{tag} hydraulic coupler', build_coupler, tag, y_off)


# ---------------------------------------------------------------------------
# Component 5: Fasteners & Hardware
# ---------------------------------------------------------------------------

def build_hardware():
    # Side housing socket head cap screws (both sides, matching HydTorqueWrench01/02)
    housing_bolts = [
        ('upper', -0.075, 0.089, .0052),
        ('nose',  -0.105, 0.056, .0042),
        ('mid',   -0.047, 0.059, .0042),
        ('shroud', -0.024, 0.053, .0050),
    ]
    for s, tag in ((-1, 'LH'), (1, 'RH')):
        for label, bx, bz, br in housing_bolts:
            by = s * (0.0342 if label == 'shroud' else 0.0320)
            socket_bolt(f'{tag} housing bolt {label}', (bx, by, bz), (0, s, 0), r=br)

    # Reaction arm hub roll-pin / set-screw (upper rear side)
    for s, tag in ((-1, 'LH'), (1, 'RH')):
        socket_bolt(f'{tag} hub set screw', (0.073, s * 0.0322, 0.102), (0, s, 0), r=.0026)

    # Red reaction boot socket head cap screws (2 per side + 2 on rear face)
    for s, tag in ((-1, 'LH'), (1, 'RH')):
        for i, bx in enumerate((0.071, 0.097)):
            socket_bolt(f'{tag} boot side bolt {i + 1}', (bx, s * 0.0278, 0.0122),
                        (0, s, 0), r=.0046)
    for i, by in enumerate((-0.0135, 0.0135)):
        # Rear face of red boot tilts slightly with the spine
        socket_bolt(f'Rear boot bolt {i + 1}', (0.1131, by, 0.0122),
                    (1.0, 0.0, 0.18), r=.0046)

    # Swivel pivot bolts (both sides) and top manifold plug
    for s, tag in ((-1, 'LH'), (1, 'RH')):
        socket_bolt(f'{tag} swivel pivot bolt', (-0.034, s * 0.0245, 0.1495),
                    (0, s, 0), r=.0048)
    socket_bolt('Swivel top plug', (-0.034, 0.0, 0.1625), (0, 0, 1), r=.0034)
    socket_bolt('Manifold top set screw', (-0.014, 0.0, 0.1603), (0, 0, 1), r=.0026)


# ---------------------------------------------------------------------------
# Component 6: Livery (Red S-Curve Stripe, Si TORC Logo, Front Nameplate)
# ---------------------------------------------------------------------------

def build_red_scurve():
    """Sweeping crimson-red S-curve inlay stripe on both sides of the main housing."""
    # Spine points (x, z) and half-width along the S-curve from top-rear around the drive
    spine = [
        (-0.016, 0.118, 0.0075),
        (-0.017, 0.102, 0.0078),
        (-0.023, 0.088, 0.0075),
        (-0.036, 0.077, 0.0068),
        (-0.056, 0.070, 0.0058),
        (-0.078, 0.064, 0.0052),
        (-0.094, 0.054, 0.0048),
        (-0.102, 0.039, 0.0046),
        (-0.100, 0.023, 0.0046),
        (-0.090, 0.010, 0.0044),
        (-0.078, 0.005, 0.0034),
    ]
    # Smoothly resample via Catmull-Rom / cubic interpolation
    t_in = np.linspace(0.0, 1.0, len(spine))
    xs = [p[0] for p in spine]
    zs = [p[1] for p in spine]
    ws = [p[2] for p in spine]

    # Sample smooth curve using simple quadratic B-spline subdivision
    def smooth_pts(arr, n_out=48):
        pts = np.asarray(arr, dtype=np.float64)
        out = []
        m = len(pts) - 1
        for u in np.linspace(0.0, 1.0, n_out):
            s_val = u * m
            i = min(int(s_val), m - 1)
            f = s_val - i
            p0 = pts[max(0, i - 1)]
            p1 = pts[i]
            p2 = pts[min(m, i + 1)]
            p3 = pts[min(m, i + 2)]
            # Catmull-Rom spline
            v = 0.5 * ((2 * p1) + (-p0 + p2) * f +
                       (2 * p0 - 5 * p1 + 4 * p2 - p3) * f * f +
                       (-p0 + 3 * p1 - 3 * p2 + p3) * f * f * f)
            out.append(float(v))
        return out

    sx = smooth_pts(xs, 52)
    sz = smooth_pts(zs, 52)
    sw = smooth_pts(ws, 52)

    upper, lower = [], []
    for i in range(len(sx)):
        i0, i1 = max(0, i - 1), min(len(sx) - 1, i + 1)
        tx, tz = sx[i1] - sx[i0], sz[i1] - sz[i0]
        L = max(1e-6, sqrt(tx * tx + tz * tz))
        nx, nz = -tz / L, tx / L
        upper.append((sx[i] + nx * sw[i], sz[i] + nz * sw[i]))
        lower.append((sx[i] - nx * sw[i], sz[i] - nz * sw[i]))

    ribbon = upper + list(reversed(lower))
    for s, tag in ((-1, 'LH'), (1, 'RH')):
        y0 = s * 0.0314
        y1 = s * 0.0326
        extrude_xz(f'{tag} red S-curve inlay', ribbon, min(y0, y1), max(y0, y1),
                   ACCENT, 'Cuerpo', bevel_w=.0004, segs=2)


# --- Simple crisp 5x7 vector-raster font for self-contained procedural decals ---
_FONT = {
    'A': ['01110', '10001', '10001', '11111', '10001', '10001', '10001'],
    'B': ['11110', '10001', '10001', '11110', '10001', '10001', '11110'],
    'C': ['01111', '10000', '10000', '10000', '10000', '10000', '01111'],
    'D': ['11110', '10001', '10001', '10001', '10001', '10001', '11110'],
    'E': ['11111', '10000', '10000', '11110', '10000', '10000', '11111'],
    'F': ['11111', '10000', '10000', '11110', '10000', '10000', '10000'],
    'G': ['01111', '10000', '10000', '10111', '10001', '10001', '01110'],
    'H': ['10001', '10001', '10001', '11111', '10001', '10001', '10001'],
    'I': ['11111', '00100', '00100', '00100', '00100', '00100', '11111'],
    'L': ['10000', '10000', '10000', '10000', '10000', '10000', '11111'],
    'M': ['10001', '11011', '10101', '10001', '10001', '10001', '10001'],
    'N': ['10001', '11001', '10101', '10011', '10001', '10001', '10001'],
    'O': ['01110', '10001', '10001', '10001', '10001', '10001', '01110'],
    'P': ['11110', '10001', '10001', '11110', '10000', '10000', '10000'],
    'Q': ['01110', '10001', '10001', '10001', '10101', '10010', '01101'],
    'R': ['11110', '10001', '10001', '11110', '10100', '10010', '10001'],
    'S': ['01111', '10000', '10000', '01110', '00001', '00001', '11110'],
    'T': ['11111', '00100', '00100', '00100', '00100', '00100', '00100'],
    'U': ['10001', '10001', '10001', '10001', '10001', '10001', '01110'],
    'V': ['10001', '10001', '10001', '10001', '10001', '01010', '00100'],
    'W': ['10001', '10001', '10001', '10001', '10101', '11011', '10001'],
    'X': ['10001', '10001', '01010', '00100', '01010', '10001', '10001'],
    'Y': ['10001', '10001', '01010', '00100', '00100', '00100', '00100'],
    '0': ['01110', '10011', '10101', '10101', '11001', '10001', '01110'],
    '1': ['00100', '01100', '00100', '00100', '00100', '00100', '01110'],
    '2': ['01110', '10001', '00001', '00110', '01000', '10000', '11111'],
    '3': ['11110', '00001', '00001', '01110', '00001', '00001', '11110'],
    '4': ['00010', '00110', '01010', '10010', '11111', '00010', '00010'],
    '5': ['11111', '10000', '11110', '00001', '00001', '10001', '01110'],
    '6': ['01110', '10000', '11110', '10001', '10001', '10001', '01110'],
    '7': ['11111', '00001', '00010', '00100', '01000', '01000', '01000'],
    '8': ['01110', '10001', '10001', '01110', '10001', '10001', '01110'],
    '9': ['01110', '10001', '10001', '01111', '00001', '00001', '01110'],
    '-': ['00000', '00000', '00000', '11111', '00000', '00000', '00000'],
    '.': ['00000', '00000', '00000', '00000', '00000', '01100', '01100'],
    ' ': ['00000'] * 7,
}


def draw_text(img, text, x0, y0, scale, color, spacing=1):
    H, W = img.shape[:2]
    cx = int(x0)
    for ch in text.upper():
        glyph = _FONT.get(ch, _FONT[' '])
        for ry, row in enumerate(glyph):
            for rx, bit in enumerate(row):
                if bit == '1':
                    y1 = int(y0 + ry * scale)
                    y2 = int(y0 + (ry + 1) * scale)
                    x1 = int(cx + rx * scale)
                    x2 = int(cx + (rx + 1) * scale)
                    if 0 <= y1 < H and 0 <= x1 < W:
                        img[max(0, y1):min(H, y2), max(0, x1):min(W, x2)] = color
        cx += int((5 + spacing) * scale)


def resolve_logo_path():
    raw = Path(PARAMS['LOGO_PATH'])
    if raw.is_absolute() and raw.is_file():
        return raw
    candidates = []
    if '__file__' in globals():
        candidates.append(Path(__file__).resolve().parent / raw)
    candidates.append(Path.cwd() / raw)
    for c in candidates:
        if c.is_file():
            return c
    raise FileNotFoundError(f"Logo image not found: {PARAMS['LOGO_PATH']}")


def make_logo_material():
    """Load the official Si TORC PNG with true alpha transparency via Transparent BSDF."""
    logo_path = resolve_logo_path()
    im = bpy.data.images.load(str(logo_path), check_existing=True)
    im.colorspace_settings.name = 'sRGB'
    im.alpha_mode = 'STRAIGHT'
    try:
        im.pack()
    except Exception:
        pass

    m = bpy.data.materials.new('SiTORC Logo Decal')
    m.use_nodes = True
    if hasattr(m, 'blend_method'):
        m.blend_method = 'BLEND'
    if hasattr(m, 'shadow_method'):
        m.shadow_method = 'NONE'
    nt = m.node_tree
    nt.nodes.clear()

    out = nt.nodes.new('ShaderNodeOutputMaterial')
    mix = nt.nodes.new('ShaderNodeMixShader')
    transp = nt.nodes.new('ShaderNodeBsdfTransparent')
    bsdf = nt.nodes.new('ShaderNodeBsdfPrincipled')
    set_input(bsdf, 'Metallic', 0.0)
    set_input(bsdf, 'Roughness', .30)
    set_input(bsdf, 'Coat Weight', .15)
    set_input(bsdf, 'Specular IOR Level', .35)

    tex = nt.nodes.new('ShaderNodeTexImage')
    tex.image = im
    tex.extension = 'CLIP'
    tex.interpolation = 'Linear'

    nt.links.new(tex.outputs['Color'], bsdf.inputs['Base Color'])
    nt.links.new(tex.outputs['Alpha'], mix.inputs['Fac'])
    nt.links.new(transp.outputs['BSDF'], mix.inputs[1])
    nt.links.new(bsdf.outputs['BSDF'], mix.inputs[2])
    nt.links.new(mix.outputs['Shader'], out.inputs['Surface'])

    MAT['SiTORC Logo Decal'] = m
    aspect = (im.size[0] / im.size[1]) if im.size[1] > 0 else 1.8858
    return m, aspect


def make_nameplate_material():
    """Procedural brushed-aluminium torque conversion chart nameplate (front curved nose)."""
    H, W = 512, 320
    rng = np.random.default_rng(42)
    # Brushed silver aluminium base
    brush = rng.uniform(-0.025, 0.025, (H, 1)).astype(np.float32)
    img = np.ones((H, W, 4), dtype=np.float32)
    img[:, :, 0] = np.clip(0.84 + brush, 0.0, 1.0)
    img[:, :, 1] = np.clip(0.85 + brush, 0.0, 1.0)
    img[:, :, 2] = np.clip(0.87 + brush, 0.0, 1.0)

    ink = np.array([0.10, 0.11, 0.12, 1.0], dtype=np.float32)
    gray_line = np.array([0.38, 0.40, 0.42, 1.0], dtype=np.float32)
    red = np.array([0.74, 0.08, 0.08, 1.0], dtype=np.float32)

    # Outer border
    img[10:14, 10:W - 10] = ink
    img[H - 14:H - 10, 10:W - 10] = ink
    img[10:H - 10, 10:14] = ink
    img[10:H - 10, W - 14:W - 10] = ink

    # Header
    img[32:74, 152:268] = red
    draw_text(img, 'SI', 64, 38, scale=4.2, color=ink, spacing=1.2)
    draw_text(img, 'TORC', 162, 41, scale=3.6, color=np.array([0.96, 0.96, 0.97, 1.0]), spacing=1.2)
    draw_text(img, 'TORQUE CHART MXTA-3', 32, 92, scale=2.1, color=ink, spacing=1.1)

    # Table header divider
    img[122:126, 20:W - 20] = ink
    draw_text(img, 'PSI', 30, 134, scale=2.0, color=ink, spacing=1.0)
    draw_text(img, 'BAR', 102, 134, scale=2.0, color=ink, spacing=1.0)
    draw_text(img, 'FT-LB', 168, 134, scale=2.0, color=ink, spacing=1.0)
    draw_text(img, 'NM', 255, 134, scale=2.0, color=ink, spacing=1.0)
    img[156:159, 20:W - 20] = ink

    # Vertical column lines
    for cx in (92, 158, 240):
        img[124:476, cx:cx + 2] = gray_line

    # Torque conversion rows
    rows = [
        ('1000', '70',  '320',  '434'),
        ('2000', '140', '640',  '868'),
        ('3000', '210', '960',  '1302'),
        ('4000', '280', '1280', '1735'),
        ('5000', '350', '1600', '2169'),
        ('6000', '415', '1920', '2603'),
        ('7000', '480', '2240', '3037'),
        ('8000', '550', '2560', '3471'),
        ('9000', '620', '2880', '3905'),
        ('10000', '690', '3200', '4339'),
    ]
    for idx, (psi, bar, ftlb, nm) in enumerate(rows):
        ry = 168 + idx * 30
        if idx > 0:
            img[ry - 6:ry - 5, 20:W - 20] = gray_line
        draw_text(img, psi, 24, ry, scale=1.9, color=ink, spacing=1.0)
        draw_text(img, bar, 100, ry, scale=1.9, color=ink, spacing=1.0)
        draw_text(img, ftlb, 166, ry, scale=1.9, color=ink, spacing=1.0)
        draw_text(img, nm, 246, ry, scale=1.9, color=ink, spacing=1.0)

    im = make_image('Torque_Chart_Nameplate', img, 'sRGB')
    m = bpy.data.materials.new('Torque Chart Nameplate')
    m.use_nodes = True
    nt = m.node_tree
    p = nt.nodes.get('Principled BSDF')
    set_input(p, 'Metallic', .72)
    set_input(p, 'Roughness', .28)
    set_input(p, 'Coat Weight', .15)
    tex = nt.nodes.new('ShaderNodeTexImage')
    tex.image = im
    nt.links.new(tex.outputs['Color'], p.inputs['Base Color'])
    MAT['Torque Chart Nameplate'] = m
    return m


def build_livery():
    # Red S-curve stripe and front torque-chart nameplate stay in Cuerpo
    opt('red S-curve inlay', build_red_scurve)

    # Curved front torque-chart nameplate on the rounded nose (matching WrenchTorqueMXTA.jpeg)
    plate_mat = make_nameplate_material()

    def nose_point(u, v, offset=0.0007):
        # Conforms to the upper-front elliptical nose arc; +Y is viewer-left from -X
        ang = lerp(1.06 * pi, 0.72 * pi, v)
        nx = cos(ang)
        nz = sin(ang)
        x = -0.056 + (0.059 + offset) * nx
        z = 0.062 + (0.0635 + offset) * nz
        y = lerp(0.020, -0.020, u)
        return (x, y, z)

    patch('Front torque nameplate', nose_point, uniform(8), uniform(20), plate_mat, 'Cuerpo',
          normal=(-1, 0, 0.4), thick=.0006, tex=True)

    # Four small silver dome rivets pinning the corners of the nameplate
    for ru in (0.09, 0.91):
        for rv in (0.07, 0.93):
            p = Vector(nose_point(ru, rv, offset=0.0007))
            p_out = Vector(nose_point(ru, rv, offset=0.0022))
            n_dir = (p_out - p).normalized()
            lathe(f'Nameplate rivet {ru:.1f}_{rv:.1f}',
                  [(0.0017, 0.0), (0.0017, 0.0005), (0.0012, 0.0011), (0.0001, 0.0012)],
                  p, n_dir, RIVET_SILVER, 'Tornilleria', n=18, cap_ends=True)


def build_branding():
    """Create ONLY the Si TORC logo decals in the Branding collection, glued to Cuerpo."""
    if not PARAMS.get('SHOW_BRANDING', True):
        return

    logo_mat, logo_aspect = make_logo_material()
    logo_w = 0.047 * PARAMS['LOGO_SCALE']
    logo_h = logo_w / logo_aspect
    logo_cx, logo_cz = -0.0505, 0.1060
    housing_ob = bpy.data.objects.get('Main drive housing')

    for s, tag in ((-1, 'LH'), (1, 'RH')):
        y_pos = s * (0.0320 + 0.0002)  # 0.2 mm outside the housing side face
        # Same left-to-right reading orientation on both sides (not mirrored):
        # Viewing LH (-Y): left is -X, right is +X. Viewing RH (+Y): left is +X, right is -X.
        def logo_fn(u, v, sign=s, yp=y_pos):
            dx = (u - 0.5) * logo_w
            x = (logo_cx + dx) if sign < 0 else (logo_cx - dx)
            z = logo_cz + (v - 0.5) * logo_h
            return (x, yp, z)
        ob = patch(f'{tag} SiTORC logo decal', logo_fn, uniform(1), uniform(1),
                   logo_mat, 'Branding', normal=(0, s, 0), tex=True)
        for ray in ('shadow', 'diffuse', 'glossy', 'transmission', 'volume_scatter'):
            setattr(ob, 'visible_' + ray, False)
        # Parent directly to Main drive housing so the logo always stays attached to Cuerpo
        if housing_ob is not None:
            ob.parent = housing_ob
            ob.matrix_parent_inverse = housing_ob.matrix_world.inverted()


# ---------------------------------------------------------------------------
# Studio, Lighting, Cameras & Render Pipeline
# ---------------------------------------------------------------------------

def cycles_devices(sc):
    sc.cycles.device = 'CPU'
    try:
        prefs = bpy.context.preferences.addons['cycles'].preferences
        for backend in ('OPTIX', 'CUDA', 'METAL', 'HIP', 'ONEAPI'):
            try:
                prefs.compute_device_type = backend
                devices = prefs.get_devices_for_type(backend)
                if any(d.type == backend for d in devices):
                    for d in devices:
                        d.use = (d.type == backend)
                    sc.cycles.device = 'GPU'
                    print(f'Cycles {backend}: ' + ', '.join(d.name for d in devices if d.use), flush=True)
                    return
            except (TypeError, ValueError, RuntimeError):
                continue
    except Exception:
        pass
    print('Cycles using CPU', flush=True)


def configure_render(sc, args):
    sc.render.engine = 'CYCLES' if args.engine == 'cycles' else 'BLENDER_EEVEE'
    sc.render.resolution_x, sc.render.resolution_y = args.res or (1200, 900)
    sc.render.resolution_percentage = 100
    if args.engine == 'cycles':
        opt('Cycles compute devices', cycles_devices, sc)
        sc.cycles.samples = args.samples or 96
        sc.cycles.use_adaptive_sampling = True
        sc.cycles.adaptive_min_samples = min(12, sc.cycles.samples)
        sc.cycles.adaptive_threshold = .035
        sc.cycles.use_denoising = False
        if getattr(bpy.app.build_options, 'cycles_openimagedenoise', True):
            try:
                sc.cycles.denoiser = 'OPENIMAGEDENOISE'
                sc.cycles.use_denoising = True
            except Exception:
                sc.cycles.use_denoising = False
        sc.cycles.max_bounces = 6
        sc.cycles.diffuse_bounces = 3
        sc.cycles.glossy_bounces = 4
        sc.cycles.caustics_reflective = False
        sc.cycles.caustics_refractive = False
        sc.render.use_persistent_data = True
    sc.render.image_settings.file_format = 'PNG'
    sc.render.image_settings.color_mode = 'RGB'
    sc.render.film_transparent = False

    # Portable colour management across Blender 4.0 and 5.0+
    for vt in ('Khronos PBR Neutral', 'AgX', 'Standard'):
        try:
            sc.view_settings.view_transform = vt
            break
        except TypeError:
            continue
    sc.view_settings.look = 'None'
    sc.view_settings.exposure = -0.18


def environment():
    """Studio HDRI environment using Blender's built-in studio.exr with white paper backdrop."""
    world = bpy.data.worlds.new('Product Studio')
    world.use_fake_user = True
    world.use_nodes = True
    nt = world.node_tree
    bg = nt.nodes.get('Background')

    path = Path(bpy.utils.system_resource('DATAFILES', path='studiolights/world')) / 'studio.exr'
    if path.is_file():
        tex = nt.nodes.new('ShaderNodeTexEnvironment')
        tex.image = bpy.data.images.load(str(path), check_existing=True)
        tc = nt.nodes.new('ShaderNodeTexCoord')
        mapping = nt.nodes.new('ShaderNodeMapping')
        mapping.inputs['Rotation'].default_value[2] = math.radians(-35.0)
        nt.links.new(tc.outputs['Generated'], mapping.inputs['Vector'])
        nt.links.new(mapping.outputs['Vector'], tex.inputs['Vector'])
        nt.links.new(tex.outputs['Color'], bg.inputs['Color'])
        bg.inputs['Strength'].default_value = .55
    else:
        bg.inputs['Color'].default_value = (.85, .87, .90, 1.0)
        bg.inputs['Strength'].default_value = .65

    # Clean white studio paper visible to camera rays
    backdrop = nt.nodes.new('ShaderNodeBackground')
    backdrop.inputs['Color'].default_value = PAPER_LIGHT
    backdrop.inputs['Strength'].default_value = PAPER_STRENGTH
    rays = nt.nodes.new('ShaderNodeLightPath')
    mix = nt.nodes.new('ShaderNodeMixShader')
    nt.links.new(rays.outputs['Is Camera Ray'], mix.inputs[0])
    nt.links.new(bg.outputs[0], mix.inputs[1])
    nt.links.new(backdrop.outputs[0], mix.inputs[2])
    nt.links.new(mix.outputs[0], nt.nodes.get('World Output').inputs['Surface'])
    bpy.context.scene.world = world
    return world


def studio(args):
    sc = bpy.context.scene
    configure_render(sc, args)
    environment()

    # Circular contact floor + smooth cyclorama sweep (scaled for tabletop product)
    rim = [(1.8 * cos(a), 1.8 * sin(a), -.0002) for a in seq(0, TAU, 96)[:-1]]
    mesh('Studio floor', rim, [tuple(range(len(rim)))], FLOOR, 'Studio')

    def area_light(name, pos, aim, power, sx, sy, col=(1.0, 1.0, 1.0)):
        data = bpy.data.lights.new(name, 'AREA')
        data.energy = power
        data.shape = 'RECTANGLE'
        data.size = sx
        data.size_y = sy
        data.color = col
        ob = bpy.data.objects.new(name, data)
        COL['Studio'].objects.link(ob)
        ob.location = pos
        ob.rotation_euler = (Vector(aim) - Vector(pos)).to_track_quat('-Z', 'Y').to_euler()
        return ob

    # Tabletop softbox rig for crisp metallic bevels and clean contact shadow
    area_light('Overhead softbox', (0.0, -0.06, 0.72), (0.0, 0.0, 0.07), 24.0, 0.55, 0.32, (1.0, .99, .97))
    area_light('Key left strip', (-0.42, -0.45, 0.34), (-0.02, 0.0, 0.07), 22.0, 0.42, 0.24, (1.0, .975, .95))
    area_light('Fill right strip', (0.38, 0.48, 0.30), (0.02, 0.0, 0.07), 16.0, 0.45, 0.22, (.94, .97, 1.0))
    area_light('Front rim card', (-0.52, 0.08, 0.20), (-0.06, 0.0, 0.07), 10.0, 0.28, 0.18, (.97, .98, 1.0))
    area_light('Rear rim card', (0.50, -0.22, 0.24), (0.05, 0.0, 0.07), 12.0, 0.30, 0.18, (1.0, .98, .96))


def camera(name, pos, target, lens=75, ortho_scale=None):
    data = bpy.data.cameras.new(name)
    data.lens = lens
    data.sensor_width = 36.0
    data.clip_start = .005
    data.clip_end = 50.0
    if ortho_scale is not None:
        data.type = 'ORTHO'
        data.ortho_scale = ortho_scale
    ob = bpy.data.objects.new(name, data)
    COL['Camaras'].objects.link(ob)
    ob.location = pos
    ob.rotation_euler = (Vector(target) - Vector(pos)).to_track_quat('-Z', 'Y').to_euler()
    CAMERAS[name] = ob
    return ob


def cameras():
    target = (0.0, 0.0, 0.084)
    # Hero 3/4 view matching WrenchTorqueMXTA.jpeg
    camera('hero', (-0.34, -0.36, 0.22), (-0.012, -0.005, 0.078), lens=72)
    # Orthographic / studio elevation views matching HydTorqueWrench01..04.png
    camera('left',  (0.0, -0.85, 0.088), (0.0, 0.0, 0.088), ortho_scale=0.31)
    camera('right', (0.0,  0.85, 0.088), (0.0, 0.0, 0.088), ortho_scale=0.31)
    camera('rear',  (0.85, 0.0,  0.090), (0.0, 0.0, 0.090), ortho_scale=0.25)
    camera('front', (-0.85, 0.0, 0.090), (0.0, 0.0, 0.090), ortho_scale=0.25)
    # Rear 3/4 beauty angle
    camera('rear34', (0.36, -0.34, 0.21), (0.005, 0.0, 0.082), lens=75)
    # Close-up logo verification cameras
    camera('hero_logo', (-0.155, -0.175, 0.142), (-0.050, -0.032, 0.102), lens=85)
    camera('left_logo', (-0.052, -0.45, 0.103), (-0.052, 0.0, 0.103), ortho_scale=0.105)
    camera('right_logo', (-0.052, 0.45, 0.103), (-0.052, 0.0, 0.103), ortho_scale=0.105)
    # Turntable camera
    camera('turntable', (-0.38, -0.38, 0.22), target, lens=72)


def bounds(objects, deps):
    pts = []
    for ob in objects:
        if ob.type != 'MESH':
            continue
        ev = ob.evaluated_get(deps)
        pts.extend(tuple(ev.matrix_world @ Vector(v)) for v in ev.bound_box)
    p = np.asarray(pts)
    return p.min(axis=0), p.max(axis=0)


def report():
    deps = bpy.context.evaluated_depsgraph_get()
    objs = [ob for g in GROUPS for ob in COL[g].objects]
    lo, hi = bounds(objs, deps)
    dx, dy, dz = hi - lo
    tris = sum(len(ob.evaluated_get(deps).to_mesh().loop_triangles)
               for ob in objs if ob.type == 'MESH')
    print(f'\nSi TORC MXTA Hydraulic Torque Wrench • L × W × H = '
          f'{dx * 1000:.1f} × {dy * 1000:.1f} × {dz * 1000:.1f} mm ({len(objs)} parts, {tris:,} tris)',
          flush=True)


def render_to_disk(sc, path, animation=False):
    sc.render.filepath = str(path)
    bpy.context.view_layer.update()
    t0 = time.perf_counter()
    try:
        res = bpy.ops.render.render(animation=animation, write_still=not animation)
    except RuntimeError as exc:
        if sc.render.engine == 'CYCLES' and sc.cycles.use_denoising and 'Denois' in str(exc):
            print(f'[render] {exc}; retrying without denoising', flush=True)
            sc.cycles.use_denoising = False
            res = bpy.ops.render.render(animation=animation, write_still=not animation)
        else:
            raise
    if 'FINISHED' not in res:
        raise RuntimeError('render cancelled')
    print(f'{path.name} rendered in {time.perf_counter() - t0:.1f} s', flush=True)


def resolution(value):
    try:
        w, h = map(int, value.lower().split('x'))
        if w < 16 or h < 16:
            raise ValueError
        return w, h
    except ValueError:
        raise argparse.ArgumentTypeError('expected WIDTHxHEIGHT')


def apply_exploded_view():
    """Explode subassemblies outward while keeping Branding glued to Cuerpo."""
    # Cuerpo (and Branding parented to Main drive housing) stays anchored at origin.
    for ob in COL['Cilindro'].objects:
        ob.location += Vector((0.055, 0.0, 0.0))
    for ob in COL['Cabezal'].objects:
        if ob.name.startswith('RH '):
            ob.location += Vector((0.0, 0.032, 0.0))
        else:
            ob.location += Vector((0.0, -0.045, 0.0))
    for ob in COL['Acoples'].objects:
        ob.location += Vector((0.0, 0.0, 0.045))
    for ob in COL['Tornilleria'].objects:
        if 'boot' in ob.name or 'hub' in ob.name:
            ob.location += Vector((0.055, 0.0, 0.0))
        elif 'swivel' in ob.name.lower() or 'manifold' in ob.name.lower():
            ob.location += Vector((0.0, 0.0, 0.045))
        elif 'rivet' not in ob.name.lower():
            out_dir = ob.matrix_world.to_3x3() @ Vector((0.0, 0.0, 1.0))
            ob.location += out_dir.normalized() * 0.018


# ---------------------------------------------------------------------------
# Explainer Video Mode (75 s, 4:5, 5 scenes, smooth Bézier easing, MP4 export)
# ---------------------------------------------------------------------------

def _set_bezier_ease(obj):
    """Apply smooth ease-in/ease-out (AUTO_CLAMPED Bézier) to all F-curves on obj."""
    if not obj.animation_data or not obj.animation_data.action:
        return
    for fc in obj.animation_data.action.fcurves:
        for kp in fc.keyframe_points:
            kp.interpolation = 'BEZIER'
            kp.handle_left_type = 'AUTO_CLAMPED'
            kp.handle_right_type = 'AUTO_CLAMPED'


def _kf(obj, data_path, frame, value):
    """Set property value and insert keyframe at integer frame."""
    setattr(obj, data_path, value)
    obj.keyframe_insert(data_path=data_path, frame=frame)


def _kf_vis(obj, frame_on, frame_off, total_frames):
    """Key hide_render / hide_viewport on obj AND all its descendants so visibility is exact."""
    targets = [obj] + list(obj.children_recursive)
    for t in targets:
        for prop in ('hide_render', 'hide_viewport'):
            if frame_on > 1:
                _kf(t, prop, 1, True)
                _kf(t, prop, max(1, frame_on - 1), True)
            _kf(t, prop, frame_on, False)
            if frame_off < total_frames:
                _kf(t, prop, frame_off, False)
                _kf(t, prop, min(total_frames, frame_off + 1), True)


def _emissive_mat(name, rgb, strength=1.25):
    m = bpy.data.materials.new(name)
    m.use_nodes = True
    nt = m.node_tree
    nt.nodes.clear()
    out = nt.nodes.new('ShaderNodeOutputMaterial')
    em = nt.nodes.new('ShaderNodeEmission')
    em.inputs['Color'].default_value = (*rgb, 1.0)
    em.inputs['Strength'].default_value = strength
    nt.links.new(em.outputs['Emission'], out.inputs['Surface'])
    MAT[name] = m
    return m


def _make_3d_label(name, text, pos, cam_ob, col, bg_mat, txt_mat, size=.013):
    """Floating 3D label with dark pill backing that tracks the explainer camera."""
    anchor = bpy.data.objects.new(f'LabelAnchor_{name}', None)
    col.objects.link(anchor)
    anchor.location = pos
    con = anchor.constraints.new('TRACK_TO')
    con.target = cam_ob
    con.track_axis = 'TRACK_Z'
    con.up_axis = 'UP_Y'

    cu = bpy.data.curves.new(f'LabelText_{name}', 'FONT')
    cu.body = text
    cu.size = size
    cu.align_x = 'CENTER'
    cu.align_y = 'CENTER'
    cu.extrude = 0.0004
    txt_ob = bpy.data.objects.new(f'Label_{name}', cu)
    col.objects.link(txt_ob)
    txt_ob.data.materials.append(txt_mat)
    txt_ob.location = (0.0, 0.0, 0.0012)
    txt_ob.parent = anchor
    for ray in ('shadow', 'diffuse', 'glossy'):
        setattr(txt_ob, 'visible_' + ray, False)

    # Dark rounded pill backing sized proportionally to text length
    bw = max(0.036, len(text) * size * 0.68 + 0.012)
    bh = size * 1.85
    verts = [(-bw / 2, -bh / 2, 0), (bw / 2, -bh / 2, 0),
             (bw / 2, bh / 2, 0), (-bw / 2, bh / 2, 0)]
    me = bpy.data.meshes.new(f'LabelBg_{name}')
    me.from_pydata(verts, [], [(0, 1, 2, 3)])
    me.materials.append(bg_mat)
    bg_ob = bpy.data.objects.new(f'LabelBg_{name}', me)
    col.objects.link(bg_ob)
    bg_ob.parent = anchor
    for ray in ('shadow', 'diffuse', 'glossy'):
        setattr(bg_ob, 'visible_' + ray, False)
    return anchor


def _make_hud_banner(name, title, subtitle, cam_ob, col, bg_mat, title_mat, sub_mat, y_offset=-0.056):
    """Camera-parented on-screen HUD title card (clean 4:5 lower-third, always in front of tool)."""
    anchor = bpy.data.objects.new(f'HUD_{name}', None)
    col.objects.link(anchor)
    anchor.parent = cam_ob
    # Place at z = -0.22 m in camera space (always cleanly in front of the wrench)
    anchor.location = (0.0, y_offset, -0.22)

    s = 0.44
    bw = 0.265 * s
    bh = (0.044 if subtitle else 0.028) * s
    verts = [(-bw / 2, -bh / 2, 0), (bw / 2, -bh / 2, 0),
             (bw / 2, bh / 2, 0), (-bw / 2, bh / 2, 0)]
    me = bpy.data.meshes.new(f'HUDBg_{name}')
    me.from_pydata(verts, [], [(0, 1, 2, 3)])
    me.materials.append(bg_mat)
    bg_ob = bpy.data.objects.new(f'HUDBg_{name}', me)
    col.objects.link(bg_ob)
    bg_ob.parent = anchor
    for ray in ('shadow', 'diffuse', 'glossy'):
        setattr(bg_ob, 'visible_' + ray, False)

    # Crimson left accent bar on HUD card
    acc_mat = _emissive_mat(f'HUDAccent_{name}', (.82, .04, .05), strength=1.2)
    averts = [(-bw / 2, -bh / 2, 0.0002), (-bw / 2 + 0.0045 * s, -bh / 2, 0.0002),
              (-bw / 2 + 0.0045 * s, bh / 2, 0.0002), (-bw / 2, bh / 2, 0.0002)]
    ame = bpy.data.meshes.new(f'HUDAcc_{name}')
    ame.from_pydata(averts, [], [(0, 1, 2, 3)])
    ame.materials.append(acc_mat)
    acc_ob = bpy.data.objects.new(f'HUDAcc_{name}', ame)
    col.objects.link(acc_ob)
    acc_ob.parent = anchor
    for ray in ('shadow', 'diffuse', 'glossy'):
        setattr(acc_ob, 'visible_' + ray, False)

    # Main title text
    cu1 = bpy.data.curves.new(f'HUDTitle_{name}', 'FONT')
    cu1.body = title
    cu1.size = (0.0115 if len(title) < 28 else 0.0076) * s
    cu1.align_x = 'CENTER'
    cu1.align_y = 'CENTER'
    t1 = bpy.data.objects.new(f'HUDTitle_{name}', cu1)
    col.objects.link(t1)
    t1.data.materials.append(title_mat)
    t1.location = (0.0, (0.0075 if subtitle else 0.0) * s, 0.0005)
    t1.parent = anchor
    for ray in ('shadow', 'diffuse', 'glossy'):
        setattr(t1, 'visible_' + ray, False)

    if subtitle:
        cu2 = bpy.data.curves.new(f'HUDSub_{name}', 'FONT')
        cu2.body = subtitle
        cu2.size = 0.0082 * s
        cu2.align_x = 'CENTER'
        cu2.align_y = 'CENTER'
        t2 = bpy.data.objects.new(f'HUDSub_{name}', cu2)
        col.objects.link(t2)
        t2.data.materials.append(sub_mat)
        t2.location = (0.0, -0.0095 * s, 0.0005)
        t2.parent = anchor
        for ray in ('shadow', 'diffuse', 'glossy'):
            setattr(t2, 'visible_' + ray, False)
    return anchor


def _build_hex_nut_assembly(col):
    """Large machined steel hex nut engaged on the square drive for Scene 3."""
    cx, cz = -0.073, 0.036
    pivot = bpy.data.objects.new('Explainer_HexNut_Pivot', None)
    col.objects.link(pivot)
    pivot.location = (cx, -0.056, cz)

    nut_mat = mat('Explainer Steel Nut', (.42, .45, .49), .92, .22)
    flange_mat = mat('Explainer Flange Washer', (.18, .20, .23), .88, .28)

    # Heavy hex nut (50 mm across flats, crisp 6-sided silhouette clearly visible from camera)
    R = 0.026 / cos(pi / 6.0)
    nut = lathe('Large hex nut',
                [(R * .92, 0.0), (R, 0.0025), (R, 0.022), (R * .92, 0.025)],
                (0.0, 0.0, 0.0), (0.0, -1.0, 0.0), nut_mat, col.name, n=6, cap_ends=True)
    nut.data.polygons.foreach_set('use_smooth', np.zeros(len(nut.data.polygons), dtype=bool))
    bevel(nut, .0010, 2)
    nut.parent = pivot

    # Flange washer BEHIND the hex nut (+Y side) so the hexagonal flats face the camera cleanly
    washer = lathe('Hex nut flange',
                   [(0.033, 0.0), (0.033, 0.004), (0.031, 0.005)],
                   (0.0, 0.005, 0.0), (0.0, -1.0, 0.0), flange_mat, col.name, n=48, cap_ends=True)
    washer.parent = pivot

    # Threaded stud protruding cleanly from the center of the hex nut
    stud = cylinder('Bolt stud', (0.0, -0.022, 0.0), (0.0, -0.034, 0.0),
                    0.012, flange_mat, col.name, n=32, chamfer=.0015)
    stud.parent = pivot

    # Crisp golden radial index bar on the front face of the hex nut so each 30° turn is unmistakable
    mark_mat = _emissive_mat('Nut Index Marker', (1.0, .68, .05), strength=1.5)
    marker = box('Nut index stripe', (0.0, -0.0258, 0.019), (0.005, 0.002, 0.014),
                 mark_mat, col.name, r=.0003, segs=1)
    marker.parent = pivot
    return pivot


def _build_oil_flow_arrow(col):
    """Curved glowing hydraulic oil-flow arrow from couplers into the cylinder for Scene 3."""
    arrow_mat = _emissive_mat('Hydraulic Oil Arrow', (1.0, .42, .02), strength=2.2)
    anchor = bpy.data.objects.new('Explainer_OilArrow', None)
    col.objects.link(anchor)

    # Curved tube from couplers down toward cylinder inlet (y = -0.042 cleanly in front of hub)
    pts = [
        (0.068, -0.042, 0.168),
        (0.030, -0.042, 0.165),
        (-0.005, -0.042, 0.156),
        (-0.022, -0.042, 0.136),
        (0.008, -0.042, 0.118),
        (0.038, -0.042, 0.106),
    ]
    shaft = tube('Oil flow shaft', pts, 0.0032, arrow_mat, col.name, sides=14)
    shaft.parent = anchor
    shaft.visible_shadow = False

    # Conical arrowhead pointing into the cylinder
    p_end = Vector(pts[-1])
    p_dir = (Vector(pts[-1]) - Vector(pts[-2])).normalized()
    head = lathe('Oil flow head',
                 [(0.0085, 0.0), (0.0002, 0.016)],
                 p_end, p_dir, arrow_mat, col.name, n=20, cap_ends=True)
    head.parent = anchor
    head.visible_shadow = False
    return anchor


def _build_piston_indicator(col):
    """Subtle chrome hydraulic piston rod indicator sliding smoothly along cylinder axis in Scene 3."""
    piston_mat = _emissive_mat('Piston Pressure Rod', (.15, .75, 1.0), strength=1.5)
    anchor = bpy.data.objects.new('Explainer_Piston', None)
    col.objects.link(anchor)
    rod = cylinder('Hydraulic piston indicator', (0.052, -0.0365, 0.0925), (0.002, -0.0365, 0.0925),
                   0.0042, piston_mat, col.name, n=24, chamfer=.001)
    rod.parent = anchor
    rod.visible_shadow = False
    return anchor


def build_explainer_video(quality='preview', out_path=None, render=True, frame_range=None):
    """Build and render the 75-second 4:5 explainer video (5 scenes, smooth easing).

    Parameters:
        quality     : 'preview' (720x900 @ 12 fps) or 'final' (1080x1350 @ 24 fps)
        out_path    : output MP4 path (defaults to <repo>/output/explainer/tool_explainer.mp4)
        render      : if True, renders the MP4 directly to disk
        frame_range : optional (start, end) frame override for quick spot checks
    """
    sc = bpy.context.scene
    is_final = (quality == 'final')
    fps = 24 if is_final else 12
    res_x, res_y = (1080, 1350) if is_final else (720, 900)
    duration_sec = 75.0
    total_frames = int(round(duration_sec * fps))

    def f(sec):
        return max(1, min(total_frames, int(round(sec * fps)) + 1))

    # Dedicated helper collection for explainer-only rigs/HUD/props
    exp_col = bpy.data.collections.new('Explainer')
    sc.collection.children.link(exp_col)
    COL['Explainer'] = exp_col

    # Ensure branding is ON for the explainer
    if not COL['Branding'].objects:
        PARAMS['SHOW_BRANDING'] = True
        opt('branding', build_branding)

    # Create dedicated 4:5 Explainer Camera + Track-To Target
    target_empty = bpy.data.objects.new('Explainer_Target', None)
    exp_col.objects.link(target_empty)
    target_empty.location = (-0.005, 0.0, 0.085)

    cam_data = bpy.data.cameras.new('Explainer_Cam')
    cam_data.lens = 50.0
    cam_data.sensor_width = 36.0
    cam_data.clip_start = 0.005
    cam_data.clip_end = 50.0
    cam_ob = bpy.data.objects.new('Explainer_Cam', cam_data)
    COL['Camaras'].objects.link(cam_ob)
    con = cam_ob.constraints.new('TRACK_TO')
    con.target = target_empty
    con.track_axis = 'TRACK_NEGATIVE_Z'
    con.up_axis = 'UP_Y'
    sc.camera = cam_ob

    # Helper to reparent objects cleanly to animation pivots (preserving world transform)
    def make_pivot(name, loc=(0.0, 0.0, 0.0)):
        p = bpy.data.objects.new(name, None)
        exp_col.objects.link(p)
        p.location = loc
        bpy.context.view_layer.update()
        return p

    def reparent(obs, pivot):
        for ob in obs:
            mw = ob.matrix_world.copy()
            ob.parent = pivot
            ob.matrix_parent_inverse = pivot.matrix_world.inverted()
            ob.matrix_world = mw

    # Subassembly pivots (Cuerpo + Branding stay anchored at origin!)
    drive_center = (-0.073, 0.0, 0.036)
    piv_cabezal_lh = make_pivot('Pivot_Cabezal_LH', drive_center)
    piv_cabezal_rh = make_pivot('Pivot_Cabezal_RH', drive_center)
    piv_cilindro = make_pivot('Pivot_Cilindro', (0.0, 0.0, 0.0))
    piv_bloque = make_pivot('Pivot_BloqueAcoples', (0.0, 0.0, 0.0))
    piv_acoples = make_pivot('Pivot_Acoples', (0.0, 0.0, 0.0))

    reparent([o for o in COL['Cabezal'].objects if not o.name.startswith('RH ')], piv_cabezal_lh)
    reparent([o for o in COL['Cabezal'].objects if o.name.startswith('RH ')], piv_cabezal_rh)
    reparent(list(COL['Cilindro'].objects), piv_cilindro)

    bloque_names = {'Swivel base collar', 'Swivel clevis block', 'Swivel pivot barrel', 'Hydraulic manifold block'}
    reparent([o for o in COL['Acoples'].objects if o.name in bloque_names], piv_bloque)
    reparent([o for o in COL['Acoples'].objects if o.name not in bloque_names], piv_acoples)

    # Track bolts for Scene 2 step 5 (lateral outward slide)
    bolt_base = {}
    for ob in COL['Tornilleria'].objects:
        if 'rivet' in ob.name.lower():
            continue
        bolt_base[ob] = ob.location.copy()

    # Materials for 3D labels & HUD
    bg_mat = _emissive_mat('Explainer Dark Pill', (.03, .035, .045), strength=0.95)
    txt_white = _emissive_mat('Explainer White Text', (1.0, 1.0, 1.0), strength=1.35)
    txt_sub = _emissive_mat('Explainer Sub Text', (.82, .85, .90), strength=1.15)

    # =========================================================================
    # ESCENA 1 — HERO (0s - 8s): Slow 360° 3/4 orbit around complete wrench
    # =========================================================================
    orbit_r = 0.48
    orbit_z = 0.21
    orbit_steps = 16
    for i in range(orbit_steps + 1):
        t = i / orbit_steps
        sec = 0.0 + 8.0 * t
        ang = math.radians(-135.0) + TAU * t
        _kf(cam_ob, 'location', f(sec), (orbit_r * cos(ang), orbit_r * sin(ang), orbit_z))
        _kf(target_empty, 'location', f(sec), (-0.005, 0.0, 0.085))

    # =========================================================================
    # ESCENA 2 — PARTES / EXPLOTADO (8s - 28s): Sequential separation + 3D labels
    # =========================================================================
    # Camera moves smoothly to wide exploded framing
    _kf(cam_ob, 'location', f(9.0), (-0.42, -0.56, 0.28))
    _kf(target_empty, 'location', f(9.0), (0.015, 0.0, 0.105))
    _kf(cam_ob, 'location', f(25.0), (-0.34, -0.60, 0.25))
    _kf(target_empty, 'location', f(25.0), (0.015, 0.0, 0.105))

    # Anchor all pivots at rest before Scene 2 starts
    for piv, rest in [
        (piv_cabezal_lh, Vector(drive_center)),
        (piv_cabezal_rh, Vector(drive_center)),
        (piv_cilindro, Vector((0, 0, 0))),
        (piv_bloque, Vector((0, 0, 0))),
        (piv_acoples, Vector((0, 0, 0))),
    ]:
        _kf(piv, 'location', f(0.0), rest)
        _kf(piv, 'location', f(8.8), rest)

    # 1. Cabezal / drive cuadrado outward (9.0s - 10.6s), 1s pause
    _kf(piv_cabezal_lh, 'location', f(9.0), Vector(drive_center))
    _kf(piv_cabezal_lh, 'location', f(10.6), Vector(drive_center) + Vector((0.0, -0.062, 0.0)))
    _kf(piv_cabezal_lh, 'location', f(25.8), Vector(drive_center) + Vector((0.0, -0.062, 0.0)))
    _kf(piv_cabezal_lh, 'location', f(27.8), Vector(drive_center))

    _kf(piv_cabezal_rh, 'location', f(9.0), Vector(drive_center))
    _kf(piv_cabezal_rh, 'location', f(10.6), Vector(drive_center) + Vector((0.0, 0.036, 0.0)))
    _kf(piv_cabezal_rh, 'location', f(25.8), Vector(drive_center) + Vector((0.0, 0.036, 0.0)))
    _kf(piv_cabezal_rh, 'location', f(27.8), Vector(drive_center))

    # 2. Cilindro hidráulico backward (11.6s - 13.2s), 1s pause
    _kf(piv_cilindro, 'location', f(11.6), Vector((0.0, 0.0, 0.0)))
    _kf(piv_cilindro, 'location', f(13.2), Vector((0.068, 0.0, 0.0)))
    _kf(piv_cilindro, 'location', f(25.8), Vector((0.068, 0.0, 0.0)))
    _kf(piv_cilindro, 'location', f(27.8), Vector((0.0, 0.0, 0.0)))

    # 3. Bloque de acoples upward (14.2s - 15.8s), 1s pause
    _kf(piv_bloque, 'location', f(14.2), Vector((0.0, 0.0, 0.0)))
    _kf(piv_bloque, 'location', f(15.8), Vector((0.0, 0.0, 0.042)))
    _kf(piv_bloque, 'location', f(25.8), Vector((0.0, 0.0, 0.042)))
    _kf(piv_bloque, 'location', f(27.8), Vector((0.0, 0.0, 0.0)))

    # 4. Acoples upward-diagonal (16.8s - 18.4s), 1s pause
    _kf(piv_acoples, 'location', f(16.8), Vector((0.0, 0.0, 0.0)))
    _kf(piv_acoples, 'location', f(18.4), Vector((0.036, 0.0, 0.072)))
    _kf(piv_acoples, 'location', f(25.8), Vector((0.036, 0.0, 0.072)))
    _kf(piv_acoples, 'location', f(27.8), Vector((0.0, 0.0, 0.0)))

    # 5. Tornillería outward laterally (19.4s - 21.0s)
    for ob, base_loc in bolt_base.items():
        if 'boot' in ob.name or 'hub' in ob.name:
            delta = Vector((0.068, -0.022 if ob.name.startswith('LH') else (0.022 if ob.name.startswith('RH') else 0.0), 0.0))
        elif 'swivel' in ob.name.lower() or 'manifold' in ob.name.lower():
            delta = Vector((0.0, -0.020 if ob.name.startswith('LH') else (0.020 if ob.name.startswith('RH') else 0.0), 0.042))
        else:
            delta = Vector((0.0, -0.024 if ob.name.startswith('LH') else 0.024, 0.0))
        _kf(ob, 'location', f(0.0), base_loc)
        _kf(ob, 'location', f(19.4), base_loc)
        _kf(ob, 'location', f(21.0), base_loc + delta)
        _kf(ob, 'location', f(25.8), base_loc + delta)
        _kf(ob, 'location', f(27.8), base_loc)
        _set_bezier_ease(ob)

    # 3D floating labels in Scene 2: CUERPO, CILINDRO, CABEZAL, ACOPLES, DRIVE
    label_specs = [
        ('CUERPO',   (-0.065, -0.055, 0.148), 9.2),
        ('DRIVE',    (-0.073, -0.142, 0.005), 10.2),
        ('CABEZAL',  (-0.118, -0.095, 0.062), 10.6),
        ('CILINDRO', (0.148,  -0.055, 0.135), 12.8),
        ('ACOPLES',  (0.062,  -0.045, 0.258), 18.0),
    ]
    for text, pos, t_show in label_specs:
        lbl = _make_3d_label(text, text, pos, cam_ob, exp_col, bg_mat, txt_white, size=.0135)
        _kf_vis(lbl, f(t_show), f(26.0), total_frames)
        _kf(lbl, 'scale', f(t_show), (0.01, 0.01, 0.01))
        _kf(lbl, 'scale', f(t_show + 0.5), (1.0, 1.0, 1.0))
        _kf(lbl, 'scale', f(25.5), (1.0, 1.0, 1.0))
        _kf(lbl, 'scale', f(26.0), (0.01, 0.01, 0.01))
        _set_bezier_ease(lbl)

    # =========================================================================
    # ESCENA 3 — CÓMO FUNCIONA (28s - 55s): Side view + 3 hydraulic loops + Hex nut
    # =========================================================================
    _kf(cam_ob, 'location', f(28.5), (-0.03, -0.54, 0.082))
    _kf(target_empty, 'location', f(28.5), (-0.015, 0.0, 0.078))
    _kf(cam_ob, 'location', f(54.5), (-0.01, -0.54, 0.088))
    _kf(target_empty, 'location', f(54.5), (-0.015, 0.0, 0.078))

    nut_piv = _build_hex_nut_assembly(exp_col)
    oil_arrow = _build_oil_flow_arrow(exp_col)
    piston_ind = _build_piston_indicator(exp_col)
    _kf_vis(nut_piv, f(28.5), f(54.8), total_frames)
    _kf_vis(oil_arrow, f(29.2), f(54.5), total_frames)
    _kf_vis(piston_ind, f(29.2), f(54.5), total_frames)

    # HUD text for Scene 3
    hud_s3 = _make_hud_banner(
        'HowItWorks',
        'PRESIÓN > PISTÓN > TRINQUETE > APRIETE PRECISO',
        None, cam_ob, exp_col, bg_mat, txt_white, txt_sub, y_offset=-0.060
    )
    _kf_vis(hud_s3, f(28.8), f(54.8), total_frames)

    # Initialize drive & nut rotation at 0°
    _kf(piv_cabezal_lh, 'rotation_euler', f(0.0), (0.0, 0.0, 0.0))
    _kf(piv_cabezal_lh, 'rotation_euler', f(29.8), (0.0, 0.0, 0.0))
    _kf(nut_piv, 'rotation_euler', f(28.5), (0.0, 0.0, 0.0))
    _kf(nut_piv, 'rotation_euler', f(29.8), (0.0, 0.0, 0.0))
    _kf(piston_ind, 'location', f(29.2), (0.0, 0.0, 0.0))
    _kf(oil_arrow, 'scale', f(29.2), (0.85, 0.85, 0.85))

    # 3 full hydraulic tightening cycles (each 7.8s: 30.0..53.4s)
    # Each power stroke advances piston, pulses oil arrow, and rotates drive + hex nut by +30°
    # Return stroke retracts piston with ratchet click while hex nut stays locked!
    for cycle in range(3):
        t0 = 30.0 + cycle * 7.8
        a_start = math.radians(30.0 * cycle)
        a_end = math.radians(30.0 * (cycle + 1))

        # Power stroke (t0 -> t0 + 3.4s): oil flows in, piston advances (-X), drive & nut turn 30°
        _kf(piston_ind, 'location', f(t0), (0.0, 0.0, 0.0))
        _kf(piston_ind, 'location', f(t0 + 3.4), (-0.028, 0.0, 0.0))
        _kf(oil_arrow, 'scale', f(t0), (0.90, 0.90, 0.90))
        _kf(oil_arrow, 'scale', f(t0 + 1.7), (1.12, 1.12, 1.12))
        _kf(oil_arrow, 'scale', f(t0 + 3.4), (0.92, 0.92, 0.92))

        _kf(piv_cabezal_lh, 'rotation_euler', f(t0), (0.0, a_start, 0.0))
        _kf(piv_cabezal_lh, 'rotation_euler', f(t0 + 3.4), (0.0, a_end, 0.0))
        _kf(nut_piv, 'rotation_euler', f(t0), (0.0, a_start, 0.0))
        _kf(nut_piv, 'rotation_euler', f(t0 + 3.4), (0.0, a_end, 0.0))

        # Hold peak torque (0.5s)
        _kf(piston_ind, 'location', f(t0 + 3.9), (-0.028, 0.0, 0.0))
        _kf(piv_cabezal_lh, 'rotation_euler', f(t0 + 3.9), (0.0, a_end, 0.0))
        _kf(nut_piv, 'rotation_euler', f(t0 + 3.9), (0.0, a_end, 0.0))

        # Return stroke (t0 + 3.9s -> t0 + 6.9s): piston retracts, ratchet clicks, nut stays locked!
        _kf(piston_ind, 'location', f(t0 + 6.9), (0.0, 0.0, 0.0))
        _kf(oil_arrow, 'scale', f(t0 + 5.4), (0.65, 0.65, 0.65))
        _kf(oil_arrow, 'scale', f(t0 + 6.9), (0.85, 0.85, 0.85))
        # Subtle ratchet click pulse on drive without moving the locked hex nut
        _kf(piv_cabezal_lh, 'rotation_euler', f(t0 + 5.3), (0.0, a_end - math.radians(2.0), 0.0))
        _kf(piv_cabezal_lh, 'rotation_euler', f(t0 + 5.7), (0.0, a_end, 0.0))
        _kf(piv_cabezal_lh, 'rotation_euler', f(t0 + 7.4), (0.0, a_end, 0.0))
        _kf(nut_piv, 'rotation_euler', f(t0 + 7.4), (0.0, a_end, 0.0))

    # Reset drive rotation smoothly after Scene 3
    _kf(piv_cabezal_lh, 'rotation_euler', f(55.0), (0.0, 0.0, 0.0))

    # =========================================================================
    # ESCENA 4 — APLICACIONES (55s - 68s): 4 dynamic shots (~3.25s each) + HUD
    # =========================================================================
    app_shots = [
        ('MINERÍA', 'Chancadores, molinos y correas',
         55.0, 58.25, (-0.36, -0.34, 0.14), (-0.28, -0.32, 0.18), (-0.01, 0.0, 0.080)),
        ('ENERGÍA', 'Torres eólicas y estructuras',
         58.25, 61.5, (-0.18, -0.44, 0.36), (0.14, -0.42, 0.32), (0.00, 0.0, 0.085)),
        ('PETRÓLEO Y GAS', 'Bridas y tuberías',
         61.5, 64.75, (-0.24, -0.26, 0.25), (0.10, -0.28, 0.24), (0.00, 0.0, 0.135)),
        ('INDUSTRIA', 'Plantas y montaje pesado',
         64.75, 68.0, (0.36, -0.36, 0.20), (0.28, -0.40, 0.16), (0.01, 0.0, 0.075)),
    ]
    for idx, (title, sub, t_a, t_b, p0, p1, tgt) in enumerate(app_shots):
        _kf(cam_ob, 'location', f(t_a), p0)
        _kf(cam_ob, 'location', f(t_b - 0.15), p1)
        _kf(target_empty, 'location', f(t_a), tgt)
        _kf(target_empty, 'location', f(t_b - 0.15), tgt)
        hud = _make_hud_banner(f'App_{idx}', title, sub, cam_ob, exp_col, bg_mat, txt_white, txt_sub, y_offset=-0.056)
        _kf_vis(hud, f(t_a), f(t_b - 0.1), total_frames)

    # =========================================================================
    # ESCENA 5 — CIERRE (68s - 75s): Slow hero orbit + large Si TORC logo + tagline
    # =========================================================================
    close_steps = 10
    for i in range(close_steps + 1):
        t = i / close_steps
        sec = 68.0 + 7.0 * t
        ang = math.radians(-145.0) + math.radians(55.0) * t
        _kf(cam_ob, 'location', f(sec), (0.48 * cos(ang), 0.48 * sin(ang), 0.20))
        _kf(target_empty, 'location', f(sec), (-0.005, 0.0, 0.115))

    # Large closing Si TORC logo card in upper 4:5 frame (at z = -0.22 m, cleanly in front of wrench)
    logo_mat, logo_aspect = make_logo_material()
    cw = 0.088
    ch = cw / logo_aspect
    logo_card = patch(
        'Closing_SiTORC_Logo',
        lambda u, v: ((u - 0.5) * cw, (v - 0.5) * ch, 0.0),
        uniform(1), uniform(1), logo_mat, 'Explainer', normal=(0, 0, 1), tex=True
    )
    for ray in ('shadow', 'diffuse', 'glossy', 'transmission', 'volume_scatter'):
        setattr(logo_card, 'visible_' + ray, False)
    logo_card.parent = cam_ob
    logo_card.location = (0.0, 0.056, -0.22)
    _kf_vis(logo_card, f(68.4), total_frames, total_frames)
    _kf(logo_card, 'scale', f(68.4), (0.01, 0.01, 0.01))
    _kf(logo_card, 'scale', f(69.3), (1.0, 1.0, 1.0))
    _set_bezier_ease(logo_card)

    hud_close = _make_hud_banner(
        'Closing',
        'SITORC - ALWAYS SOLUTIONS',
        None, cam_ob, exp_col, bg_mat, txt_white, txt_sub, y_offset=-0.060
    )
    _kf_vis(hud_close, f(68.8), total_frames, total_frames)

    # Apply smooth Bézier ease-in/out to all animated rigs
    for animated in (cam_ob, target_empty, piv_cabezal_lh, piv_cabezal_rh,
                     piv_cilindro, piv_bloque, piv_acoples, nut_piv, piston_ind, oil_arrow):
        _set_bezier_ease(animated)

    # Configure scene timeline & 4:5 MP4 video output
    sc.frame_start = frame_range[0] if frame_range else 1
    sc.frame_end = frame_range[1] if frame_range else total_frames
    sc.frame_step = 1
    sc.render.fps = fps
    sc.render.fps_base = 1.0
    sc.render.resolution_x = res_x
    sc.render.resolution_y = res_y
    sc.render.resolution_percentage = 100

    # Keep studio lighting identical to stills; tune Cycles samples for preview vs final
    if sc.render.engine == 'CYCLES':
        sc.cycles.samples = 48 if is_final else 6
        sc.cycles.use_adaptive_sampling = True
        sc.cycles.adaptive_min_samples = min(4, sc.cycles.samples)
        sc.cycles.adaptive_threshold = 0.04 if is_final else 0.08
        sc.cycles.max_bounces = 6 if is_final else 3
        sc.cycles.diffuse_bounces = 3 if is_final else 1
        sc.cycles.glossy_bounces = 4 if is_final else 2
        sc.render.use_persistent_data = True
    else:
        sc.eevee.taa_render_samples = 32 if is_final else 8

    # Output path: <repo>/output/explainer/tool_explainer.mp4
    if out_path is None:
        base_dir = Path(__file__).resolve().parent if '__file__' in globals() else Path.cwd()
        mp4_path = base_dir / 'output' / 'explainer' / 'tool_explainer.mp4'
    else:
        mp4_path = Path(out_path)
    mp4_path.parent.mkdir(parents=True, exist_ok=True)

    sc.render.image_settings.file_format = 'FFMPEG'
    sc.render.ffmpeg.format = 'MPEG4'
    sc.render.ffmpeg.codec = 'H264'
    sc.render.ffmpeg.constant_rate_factor = 'HIGH' if is_final else 'MEDIUM'
    sc.render.ffmpeg.ffmpeg_preset = 'GOOD' if is_final else 'REALTIME'
    sc.render.filepath = str(mp4_path)

    print(f'Explainer video configured: {res_x}x{res_y} @ {fps}fps '
          f'({sc.frame_start}..{sc.frame_end} / {total_frames} frames) -> {mp4_path}', flush=True)

    if render:
        render_to_disk(sc, mp4_path, animation=True)
    return mp4_path


def build():
    global LIVERY
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', default='out')
    parser.add_argument('--livery', choices=LIVERIES, default=PASTE_LIVERY)
    parser.add_argument('--engine', choices=('cycles', 'eevee'), default='cycles')
    parser.add_argument('--samples', type=int)
    parser.add_argument('--res', type=resolution)
    parser.add_argument('--shots', default='hero,left,right,rear,front,rear34',
                        help='comma-separated camera names to render, or none')
    parser.add_argument('--skip-save', action='store_true',
                        help='skip writing tool.blend and tool.glb')
    parser.add_argument('--final', action='store_true',
                        help='high-resolution stills + turntable root rig')
    parser.add_argument('--no-branding', action='store_true',
                        help='override PARAMS[SHOW_BRANDING] to False')
    parser.add_argument('--exploded', action='store_true',
                        help='override PARAMS[EXPLODED] to True')
    parser.add_argument('--explainer', action='store_true',
                        help='build and render the 75-second 4:5 explainer video')
    parser.add_argument('--explainer-quality', choices=('preview', 'final'), default='preview',
                        help='preview (720x900 @ 12fps) or final (1080x1350 @ 24fps)')
    parser.add_argument('--explainer-out', default=None,
                        help='custom output MP4 path (default: output/explainer/tool_explainer.mp4)')
    parser.add_argument('--explainer-frames', default=None,
                        help='optional frame range A-B for partial test render')
    argv = sys.argv[sys.argv.index('--') + 1:] if '--' in sys.argv else []
    args = parser.parse_args(argv)

    if args.no_branding:
        PARAMS['SHOW_BRANDING'] = False
    if args.exploded:
        PARAMS['EXPLODED'] = True

    LIVERY = LIVERIES[args.livery]
    if args.final:
        args.res = args.res or (2000, 1500)
        args.samples = args.samples or 256
    else:
        args.res = args.res or (1000, 1000)
        args.samples = args.samples or 64

    if PASTE:
        args.skip_save = True
        out = Path(bpy.app.tempdir or '.')
    else:
        out = (Path(__file__).resolve().parent / args.out).resolve()
        out.mkdir(parents=True, exist_ok=True)

    initialize()
    finish_materials()

    for label, fn in [
        ('housing', build_housing),
        ('reaction arm', build_reaction_arm),
        ('square drive', build_square_drive),
        ('hydraulics', build_hydraulics),
        ('hardware', build_hardware),
        ('livery', build_livery),
        ('branding', build_branding),
    ]:
        opt(label, fn)

    studio(args)
    cameras()

    if args.explainer:
        fr = None
        if args.explainer_frames:
            a, b = map(int, args.explainer_frames.split('-'))
            fr = (a, b)
        quality = 'final' if (args.final or args.explainer_quality == 'final') else 'preview'
        opt('explainer video', build_explainer_video, quality=quality,
            out_path=args.explainer_out, render=True, frame_range=fr)
        if not args.skip_save:
            bpy.ops.file.pack_all()
            bpy.ops.wm.save_as_mainfile(filepath=str(out / 'tool_explainer.blend'))
        if FAILURES:
            print('\nFailures during explainer build:', flush=True)
            for label, msg in FAILURES:
                print(f'  {label} — {msg}', flush=True)
        else:
            print('Completed hydraulic torque wrench explainer video.', flush=True)
        return

    if PARAMS.get('EXPLODED', False):
        opt('exploded view', apply_exploded_view)

    # Parent all top-level tool parts under a single root Empty for clean export / turntable
    root = bpy.data.objects.new('SiTORC_MXTA_Wrench', None)
    COL['Cuerpo'].objects.link(root)
    for g in GROUPS:
        for ob in COL[g].objects:
            if ob != root and ob.parent is None:
                ob.parent = root

    sc = bpy.context.scene
    sc.camera = CAMERAS['hero']
    bpy.context.view_layer.update()
    opt('geometry report', report)

    # Set viewport to hero camera in Material Preview when opened interactively
    for screen in bpy.data.screens:
        for area in screen.areas:
            if area.type == 'VIEW_3D':
                space = area.spaces.active
                space.region_3d.view_perspective = 'CAMERA'
                space.shading.type = 'MATERIAL'
                space.overlay.show_overlays = False

    if not args.skip_save:
        bpy.ops.file.pack_all()
        bpy.ops.wm.save_as_mainfile(filepath=str(out / 'tool.blend'))
        bpy.ops.object.select_all(action='DESELECT')
        for g in GROUPS:
            for ob in COL[g].objects:
                ob.select_set(True)
        bpy.context.view_layer.objects.active = root
        opt('GLB export', bpy.ops.export_scene.gltf,
            filepath=str(out / 'tool.glb'), export_format='GLB',
            use_selection=True, export_apply=True,
            export_cameras=False, export_lights=False, export_yup=True)

    if PASTE:
        sc.render.filepath = '//'
        print('Hydraulic torque wrench built. Press F12 to render (Cycles); cameras are in Camaras.', flush=True)
    elif args.shots.lower() != 'none':
        shot_list = [s.strip() for s in args.shots.split(',') if s.strip() in CAMERAS]
        for cam_name in shot_list:
            sc.camera = CAMERAS[cam_name]
            opt(f'render {cam_name}', render_to_disk, sc, out / f'{cam_name}.png')

    if FAILURES:
        print('\nFailures during build:', flush=True)
        for label, msg in FAILURES:
            print(f'  {label} — {msg}', flush=True)
    else:
        print('Completed hydraulic torque wrench build and renders.', flush=True)


if __name__ == '__main__':
    build()
