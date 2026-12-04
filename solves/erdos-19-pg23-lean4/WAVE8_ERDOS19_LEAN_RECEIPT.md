# Wave 8 · Erdős 19 Lean verification

Lean 4.35.0 proves the exact chromatic index for all 8,192 labeled intact/all-pairs refinements of PG(2,3). The self-contained [Lake package](lean/lakefile.toml) has no external dependencies.

For a split mask `m : Fin 8192`, let `t` count the split lines and let `Δ` be the maximum point degree after refinement. Each point starts with degree four and gains two for each incident split line. [`Erdos19.exact_chromatic_index`](lean/Erdos19.lean) proves

```text
χ′(m) = max(13 − t, Δ, ⌈(13 + 2t)/3⌉).
```

The theorem supplies a partition into that many or fewer matching classes and proves that every such partition needs at least that many classes. Intact lines form a clique, as do the edges through any point. A matching uses an even number of vertices and hence at most 12. The 30 representative colorings attain these bounds. Lean checks their partitions and transports optimality in both directions along a verified forest covering all masks.

## Geometry and certificates

- `Erdos19.pg23_coordinates` identifies the cyclic points and lines with normalized triples over the field of three elements and checks incidence by the dot product. `Erdos19.pg23_structure` proves four points per line, four lines per point, unique joins, and unique intersections. [Coordinates](lean/Erdos19/Coordinates.lean) · [Incidence](lean/Erdos19/Plane.lean)
- `Erdos19.block_specification` checks the intact line and its six distinct pairs. `Erdos19.mem_edges_iff` connects the edge list to the mask predicate. `Erdos19.refinements_linear` proves distinct active edges meet in at most one point.
- The Python replay matched the checked-in output byte for byte. It found **234, 3,991, 91, 3,861, and 15** masks of index **9, 10, 11, 12, and 13**, respectively. The C++ binary-family branch (`prepare(); expand(0,0,0,1);`) independently checked 13-colorability and pair coverage for all 8,192 masks. [Python verifier](verify_plane_indices.py) · [Color witnesses](plane_split_indices.txt) · [C++ verifier](plane_refinements.cpp)

## Clean build and axiom checks

Run from ``lean/`` with `~/.elan/bin` on `PATH`. The package passes `-DwarningAsError=true` to Lean. A whole-word scan of all 12 package Lean source files found zero occurrences of `sorry`, `admit`, `axiom`, or `native_decide`. The six transitive axiom reports below contain only standard Lean axioms.

```text
$ lake clean && lake build
✔ [2/14] Built Erdos19.Plane (15s)
✔ [3/14] Built Erdos19.Symmetry (217ms)
✔ [4/14] Built Erdos19.Coordinates (2.8s)
✔ [5/14] Built Erdos19.Bounds (3.0s)
✔ [6/14] Built Erdos19.Index (157ms)
✔ [7/14] Built Erdos19.Generators (3.3s)
✔ [8/14] Built Erdos19.OrbitData (719ms)
✔ [9/14] Built Erdos19.MaskAction (923ms)
✔ [10/14] Built Erdos19.Invariance (962ms)
✔ [11/14] Built Erdos19.Representatives (3.4s)
✔ [12/14] Built Erdos19.Orbit (10s)
ℹ [13/14] Built Erdos19 (165ms)
info: Erdos19.lean:30:0: 'Erdos19.pg23_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Erdos19.lean:31:0: 'Erdos19.block_specification' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Erdos19.lean:32:0: 'Erdos19.mem_edges_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Erdos19.lean:33:0: 'Erdos19.pg23_structure' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Erdos19.lean:34:0: 'Erdos19.refinements_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Erdos19.lean:35:0: 'Erdos19.exact_chromatic_index' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (14 jobs).
```
