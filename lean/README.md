# Lean 4 proof of the two-dimensional upper bound, without the injectivity constraint

Lean 4.37.1, Mathlib v4.37.1. Main file: `Crumple2/Main2.lean`. The proof was written by Claude Opus 5.6.
The author compared the formal statement and its definitions with the statement in Section 13 of the paper, but did not check the proof code.

## What is proved

`Crumple.crumpling_two_minus`: let `Ω` be a bounded set in R², `r > 0`, `ε > 0`. There are `C > 0` and `h₀ > 0` such that for every `0 < h < h₀`
some C^∞ map `u : R² → R³` has `u(Ω) ⊂ B_r` (open ball around 0) and `energy h u Ω ≤ C h^(2-ε)`.

Energy (`Crumple/Energy.lean`, `Crumple2/EnergyI.lean`):
`dens h u x = Σ_ij (∂_i u · ∂_j u − δ_ij)² + h² Σ_ij |∂_i ∂_j u|²`, `energy h u Ω = ∫_Ω dens h u`.
`energy_integrable` shows that the integral converges.
There is no other hypothesis. Axioms: propext, Classical.choice, Quot.sound.

`Plain.lean` states the same result again with every definition written out (ordinary partial derivatives of the three component functions)
and derives it from the theorem above.

## What is NOT proved

- Self-intersection is not excluded: the maps are not claimed to be injective.
- Only the two-dimensional energy is treated, not the three-dimensional energy of a sheet of thickness h.
- `C` and `h₀` are not explicit (they depend on `Ω`, `r`, `ε`). Nothing is said about the exponent 2 itself, and there is no lower bound.
- The proof is different from the proof in the paper; the lemmas of the paper are not verified.

## Route of the proof

The supplement (`../supplement/supplement_en.pdf`) describes the proof in ordinary mathematical language, with a table of Lean names. In short:

1. `Reduce`, `Point`, `Mollify`, `Assemble`: it is enough to find isometric Lipschitz maps with small mean square oscillation of the gradient at scale `h`.
2. `Star`, `Cone`, `Iter`: `Good M e` = energy exponent `e` for all origami vertices of a class, uniformly. `good_one`: exponent 1 (sharp folds).
   `good_of_unit`: exponent `e` gives `2 - (2-e)/(3-e)`, provided that a surface of unit width exists for every vertex. From 1 this gives `2 - 1/(n+1)`.
3. `Net*`: in an isometric surface with sharp folds all vertices, also infinitely many, can be replaced at once.
4. `Casc*`, `Str*`, `Lad*`, `Sur*`, `Reg*`, `Out*`: the surface of unit width of a vertex. `surf_ex` (`RegZ`) is the existence theorem.
5. `Mi1` to `Mi4`: the base fold is a steep Miura pattern, which puts a disc into a small ball.
6. `Main2`: the final theorem.

## Check

    lake exe cache get
    lake build
    lake env lean Axioms.lean
