# An upper bound h^(2−ε) for the energy of a crumpled elastic sheet

[![Verify](https://github.com/ssong26/Crumpled_Sheet_Energy/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/ssong26/Crumpled_Sheet_Energy/actions/workflows/verify.yml?query=branch%3Amain)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25799122-blue)](https://doi.org/10.5281/zenodo.25799122)

Siyuan Song. Paper: [`paper/crumpling_2_en.pdf`](paper/crumpling_2_en.pdf). Supplement: [`supplement/supplement_en.pdf`](supplement/supplement_en.pdf).

Cite as: Siyuan Song, An upper bound h^(2−ε) for the energy of a crumpled elastic sheet, Zenodo (2026), [doi:10.5281/zenodo.25799122](https://doi.org/10.5281/zenodo.25799122).

## Result

A thin elastic sheet Ω ⊂ R² of thickness h is confined to a ball of radius r. For u : Ω → R³ let

    I_h(u) = ∫_Ω |DuᵀDu − Id|² + h² |D²u|² dx.

**Theorem.** For every ε > 0, every bounded open Ω and every r > 0 there are C, h₀ > 0 such that for 0 < h < h₀ some injective u_h with
u_h(Ω) ⊂ B_r has I_h(u_h) ≤ C h^(2−ε). The same bound holds for the three-dimensional elastic energy per unit thickness, with an injective and
orientation preserving deformation of the sheet of thickness h.

The earlier upper bound was C h^(5/3) (Conti and Maggi, 2008). The exponent 2 itself is not proved to be attained.

## What is verified, and how

| Statement | Support |
|---|---|
| The theorem above | written proof in the paper; Lemma 5 uses the program `programs/certify_mu1.py` (ball arithmetic) |
| Upper bound for the two-dimensional energy, **without** the injectivity constraint | also formalized in Lean 4, by a different proof; described in the supplement |

The Lean proof does not cover the injectivity, the three-dimensional energy, or the lemmas of the paper.

## Contents

| Folder | Content |
|---|---|
| `paper/` | the paper |
| `supplement/` | the route of the Lean proof in ordinary mathematical language |
| `lean/` | the Lean proof; see [`lean/README.md`](lean/README.md) for the exact scope |
| `programs/` | `certify_mu1.py` is part of the proof; `check_mu1_float.py` repeats it in floating point and is not |
| `programs/checks/` | numerical tests (floating point, not part of the proof), with the output in `logs/` |

## Reproduce

Lean, with [elan](https://github.com/leanprover/elan) installed:

    cd lean
    lake exe cache get
    lake build
    lake env lean Axioms.lean

Programs (Python 3, `pip install -r requirements.txt`), run in `programs/`:

    python certify_mu1.py                                                  # part of the proof; ends with ALL CHECKS PASSED
    python check_mu1_float.py
    python checks/cone_exists.py
    python checks/row_curvature.py 30 8 10 8 1e-5 3                        # fold angle (degrees), folds, rows, first row with defects, s, row length
    python checks/aniso_hole.py
    python checks/aniso_kappa.py
    python checks/shear_check.py noN                                       # or Miura, P0, P1, B1, B2
    python checks/oblique.py B1 1                                          # vertex, random seed
    python checks/nested_holes.py 1 8 1e-4 2 Miura 1                       # seed, folds per crease, rho, depth, vertex type, branches
    python checks/three_level/assemble3.py 65 35 1 1 4,4,4 1e-2,1e-3,1e-4  # angles, patch, folds per level, scale per level
    python checks/three_level/control.py

## AI use and review status

The author chose the problem and the direction of the work. The mathematics was found by AI systems. Claude Opus 5.6 found the construction and the
proof, wrote the programs and the Lean proof, and drafted the paper and the supplement. The proof was reviewed by Claude in separate sessions, by
Gemini Helium (Medium) and, in seven rounds, by GPT-6.3 Astra Light (through Codex); four of these rounds found real gaps, which were repaired. The author
compared the formal statement and its definitions with the statement in the paper. The author read the whole paper for its line of argument and, with the assistance of GPT-6.2 Sol Light, checked whether the claims agree with it. The author did
not check the details of the calculations.
The paper has a full statement. It has not been peer reviewed.

## Licence

Code (`lean/`, `programs/`): Apache-2.0, see [`LICENSE`](LICENSE). Paper and supplement: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
