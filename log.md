# Work log

Times are UTC. The log was put together on 30 December 2026 from working notes, review reports and file dates. Unless stated otherwise the work was done by Claude Opus 5.6. "Author" is Siyuan Song. Excerpts of the session records are in `trace/`; the full records are kept privately.

I_h is the two-dimensional energy of the paper, m(r,h) its infimum over maps into a ball of radius r. The conjecture is m(r,h) ≥ c h^(5/3) for small r (Conti and Maggi 2008, Section 1.4).

## 24 December 2026: the conjectured lower bound fails
- Idea: replace each crease of a Miura origami by k parallel creases of angle φ/k. The ridge energy is then multiplied by about k^(-4/3). The replacement closes up if the crease pattern has a positive equilibrium stress.
- Result: m(r,h) = o(h^(5/3)) for every r > 0, first with self-intersections allowed, on the same day also for injective maps, with an explicit fan that fills the hole at each vertex. Reviewed by a separate Claude session.
- Literature search: nobody found who says that h^(5/3) is not the lower bound. Splitting a crease into parallel creases is known in origami geometry (Hull and Tachi, Lang and Bateman).

## 28 December 2026: Lean for the first result, first explicit exponents
- The author passed on a review by Gemini Neon of the paper of 24 December; the text was made more explicit. No gap was left.
- Lean 4: "m(r,h) = o(h^(5/3))", self-intersections allowed, proved with the standard axioms only. This code is not in the repository, because the later theorem is stronger.
- Exponent 19/11 for the two- and three-dimensional energies. An earlier rough estimate, 12/7, was dropped.
- Limit of this scheme: about k short creases of angle of order 1 remain at the boundary of each hole.

## 29 December 2026: 7/4, 9/5 and 2 - ε
- Exponent 7/4: bundles in which the number of creases doubles from row to row away from the hole. The first doubling unit, with length ratio 8 per doubling, cannot be repeated often enough; units with ratios 3/2 and then 1 replaced it.
- Exponent 9/5: the replacement done twice.
- 05:26: start on arbitrary repetition. Repeating the 9/5 scheme literally fails: with one global equilibrium stress the second-level holes grow along the rows. Remedy: every vertex chooses its own forces, conical bundles carry the mismatch, and small angle defects are prescribed.
- 06:05: first short draft with exponent 2 - ε. 06:29: self-contained version. Three-level assembly in high precision (`programs/checks/three_level/`): no self-intersection.
- Adversarial tests by GPT-6.3 Astra Light in Codex, run by the author. Each of the first four found a real gap that the reviews by Claude and Gemini Helium (Medium) had missed:
  1. the condition (N) was missing in Lemma 11; without it the lemma is false (`programs/checks/shear_check.py noN`);
  2. a wrong bound for the fold angles in Proposition 9;
  3. the tips of old holes in the proof of the bi-Lipschitz bound (Lemma 19);
  4. an error in the repair of that proof. Section 8 was then rewritten from scratch.
- Test 5: no false statement, three incomplete arguments, completed.

## 29 to 30 December 2026: Lean
- Started on 29 December in the evening. The Lean proof uses another route, because the energy bound alone is much easier when self-intersections are allowed: an iteration of the exponent, e → 2 - (2-e)/(3-e), starting from sharp creases.
- 30 December, 09:00: `Crumple.crumpling_two_minus` proved without further hypotheses, standard axioms only.
- The supplement was written from the Lean source.

## 30 December 2026: last reviews and publication
- Test 6 (paper, supplement and Lean source together): no false statement in the paper, incomplete arguments completed; two lemmas of the supplement did not agree with the Lean code and were corrected.
- Test 7 (changes only): no false statement, some incomplete arguments, completed. A separate Claude session reviewed all changes.
- The author compared the Lean statement and its definitions with the theorem, with the assistance of Gemini Neon and GPT-6.2 Sol Light.
- English version; formulas and numbering compared with the Chinese original by a script, the text by a separate Claude session.
- 15:52: GitHub Actions compiled the Lean proof from scratch and ran `certify_mu1.py`; both passed. Tag v1.0.0. Zenodo: https://doi.org/10.5281/zenodo.25799122

## Not done
- The whole sheet with doubling rows and conical bundles, and the smoothed surface, were not checked numerically.
- The exponent 2 itself (h^2 up to logarithms) is not proved.
