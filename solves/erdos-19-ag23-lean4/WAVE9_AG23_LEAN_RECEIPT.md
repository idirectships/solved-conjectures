# Wave 9 · Exact chromatic indices for refinements of AG(2,3)

For each of the 4,096 choices of which affine lines to split, let \(s\) count the split lines and let \(r_p\) count those through point \(p\). The exact chromatic index is

\[
\chi'(m)=\max\!\left(4+\max_p r_p,\ \left\lceil\frac{12+2s}{4}\right\rceil\right)+\varepsilon(m).
\]

The correction \(\varepsilon\) is one in the four cases below and zero elsewhere. The mask uses bit \(3d+b\) for the line \(y=dx+b\) over the field of three elements when \(d<3\), and for \(x=b\) when \(d=3\). A set bit replaces the line by all three unordered pairs. [Formula](lean/Erdos19AG23/Index.lean) · [Affine coordinates and pair coverage](lean/Erdos19AG23/Geometry.lean)

| Split-line condition | Least mask in orbit | Labeled masks | Exact index |
|---|---:|---:|---:|
| One split line | 1 | 12 | 6 |
| Two parallel split lines | 3 | 12 | 6 |
| Four split lines, with exactly five points on two split lines each | 78 | 108 | 7 |
| Seven split lines leave a point untouched | 750 | 72 | 8 |

## Labeled distribution

| Chromatic index | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|
| Number of masks | 1 | 4 | 390 | 2,079 | 1,609 | 13 |

The Python verifier constructs all 432 invertible affine maps, partitions the masks into 51 orbits, and searches for the smallest feasible palette on each representative. It checks the geometric formula on every labeled mask and weights each optimum by its orbit size. The 13 masks requiring nine colors consist of the fully split plane and the 12 choices of a single intact line. [Python verifier](verify_ag23.py)

## Proof

Each point starts at degree four and gains one for each split line through it. Each split adds two edges, and every color class uses at least two distinct points per edge, so at most four edges fit on nine points. These two bounds suffice on 47 representatives. For the four exceptions in table order, integer edge weights have total weight 16, 16, 19, and 36, with respective maximum allowed weights per color of 3, 3, 3, and 5. Lean checks each capacity by extending disjoint positive-weight edges up to length four. [Lower bounds](lean/Erdos19AG23/Lower.lean)

For every representative, Lean checks an explicit partition of all active edges into matchings. A verified predecessor forest transports a representative coloring forward to any mask and transports any proposed smaller coloring backward. The formula depends only on the split count and the multiset of point degrees, both preserved by the relabelings. The theorem quantifies over every mask of type `Fin 4096` and every candidate palette size. [Colorings](lean/Erdos19AG23/Upper.lean) · [Forest check](lean/Erdos19AG23/Orbit.lean) · [Exact-index theorem](lean/Erdos19AG23.lean)

## Reproduction

Run from the repository root with the pinned Lean 4.35.0 toolchain installed.

```sh
python3 verify_ag23.py
cd lean
lake clean && lake build
lake env lean -DwarningAsError=true Erdos19AG23.lean
```

Lake 5.0.0 rejects the literal command `lake build -DwarningAsError=true` with `unknown short option '-D'`. The package sets `moreLeanArgs = ["-DwarningAsError=true"]` so the clean build passes that flag to Lean for every module. The manifest lists zero dependency packages. [Lake configuration](lean/lakefile.toml) · [Manifest](lean/lake-manifest.json)

The clean build passed all 14 Lake jobs with Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. A whole-word scan of the package Lean sources found zero occurrences of `sorry`, `admit`, `native_decide`, or `axiom`. For the exact-index theorem and each of the five supporting geometry theorems printed by the entry module, Lean reported precisely `[propext, Classical.choice, Quot.sound]`.

Nanoda 0.4.19 independently checked the same six declarations and their transitive dependencies with only those three axioms permitted. Its result was `Checked 3255 declarations with no errors`. To repeat the check from the package directory using Bash and the external checker:

```sh
set -o pipefail
config=$(mktemp)
cat > "$config" <<'JSON'
{"use_stdin":true,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"num_threads":4,"print_success_message":true,"pp_to_stdout":true}
JSON
lake env leanexport Erdos19AG23 -- Erdos19AG23.exact_chromatic_index \
  Erdos19AG23.ag23_coordinates Erdos19AG23.block_specification \
  Erdos19AG23.mem_edges_iff Erdos19AG23.ag23_structure \
  Erdos19AG23.refinements_linear | lake env nanoda_bin "$config"
rm "$config"
```
