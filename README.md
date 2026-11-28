# MIXAR VANTA 63: a race car from one Python script

![The car as it comes out of a paste-and-run in Blender](images/paste-run.jpg)

One Blender Python script builds this whole car: body, aero, wheels, cockpit, lights, glass and livery.
No image-to-3D, no downloaded model, no hand modelling. gpt-6.2-astra wrote every line;
Claude directed each round and judged the renders.

## Try it: copy, paste, run

1. Open **Blender 5.0 or newer** (tested on 5.1). Choose **File › New › General**.
   The script empties the file it runs in, so use a new one.
2. Open the **Scripting** tab, then **Text › New**.
3. Paste all of [`car.py`](car.py) ([raw](https://raw.githubusercontent.com/satyam-fp/race-car-from-code/main/car.py)) and press **Run Script** (Alt+P).
4. After a few seconds the car is in a studio, seen through the hero camera. Press **F12** to render it in Cycles.

To change the colours, edit `PASTE_LIVERY` near the top of the script: `'works'`, `'blanc'`, `'volt'` or `'ember'`.

![The volt livery](images/volt.jpg)

## What you get

- 1,435,408 triangles after modifiers, 88% of faces quads. This is a high-poly mesh for rendering, not a game-ready one (no retopology or LODs).
- Seven collections you can export on their own: Body, Aero, Glass, Lights, Wheels, Interior, Livery. Plus a Studio set and a Cameras collection.
- Every part is generated: lofted body sections, cut openings, aerofoil wings, lathed wheels and tyres, a cockpit, light blades and decals.

## Command line: the full photo set

```sh
blender -b -t 4 --python car.py -- --out out                 # stills, car.blend, car.glb
blender -b -t 4 --python car.py -- --out out --livery volt --final   # full-resolution set and turntable
```

For the original lighting, put these CC0 HDRIs from Poly Haven in a `hdri/` folder next to the script:
[studio_small_09](https://polyhaven.com/a/studio_small_09) and [mall_parking_lot](https://polyhaven.com/a/mall_parking_lot).
Without them, the script lights the car with the studio HDRI that ships with Blender.

## Notes

- This is the 3,693-line script from the post, plus a few dozen lines so it runs pasted into Blender:
  it clears the open file instead of resetting Blender, reads and writes no files, and falls back to Blender's own studio light.
- The sponsor names on the car are invented.
