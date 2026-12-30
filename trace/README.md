# AI session record (excerpts)

Record of the work behind "An upper bound h^(2-ε) for the energy of a crumpled elastic sheet" (problem PC-90690) in the format `pc-trace/1`. `session.jsonl` has one event per line, in time order, with the original UTC times. The field `agent` tells the sessions apart, because some ran at the same time. What was left out is listed in `manifest.json`.

Nothing was reworded. Failed attempts, wrong versions and statements that were later corrected are still there; the paper and the programs in this repository are the final versions. Notes, drafts and progress lists are in Chinese, the working language. The model names are those in the logs.

## Where to look

| `seq` | UTC | Session | What happens |
|---|---|---|---|
| 1 to 56 | 24 Dec, 22:46 to 23:00 | Claude: counterexample | Reading of Conti and Maggi and of Conti and Dondl; first idea (wide ridges); splitting of each crease into parallel creases, first note |
| 57 to 164 | 24 Dec, 23:01 to 23:13 | Claude: counterexample | First filled holes, literature, repair of a gap found in review |
| 165 to 277 | 24 Dec, 23:21 to 23:51 | Claude: counterexample | Holes without self-intersection: several searches fail, then the one-point fan, checked for many k and proved |
| 439 to 713 | 28 Dec, 19:49 to 20:54 | Claude: counterexample | Lean proof that the h^(5/3) lower bound fails (energy only) |
| 453 to 610 | 28 Dec, 19:57 to 20:33 | Claude: explicit exponents | Exponent 19/11 |
| 611 to 833 | 28 Dec, 20:34 to 29 Dec, 00:16 | Claude: explicit exponents | Bundles with a doubling number of creases; exponent 7/4 |
| 834 to 1080 | 29 Dec, 00:17 to 05:09 | Claude: explicit exponents | Shorter doubling unit, interval arithmetic, second replacement; exponent 9/5 |
| 1082 to 1274 | 29 Dec, 05:10 to 05:41 | Claude: 2-eps | Main idea: no global equilibrium stress, every vertex balanced on its own, arbitrary repetition; `certify_mu1.py`; first draft |
| 1275 to 1470 | 29 Dec, 05:41 to 06:33 | Claude: 2-eps | Errors found and repaired; three-level assembly; self-contained text |
| 1477 to 1562 | 29 Dec, 06:46 to 07:04 | Gemini: review | Two reviews of the manuscript |
| 1605 to 1782 | 29 Dec, 14:42 to 16:57 | Codex: review | Round 1: counterexample to Lemma 11 of that version |
| 1785 to 1825 | 29 Dec, 17:07 to 17:16 | Claude: 2-eps | Recomputation of the counterexample; condition (N) |
| 1831 to 2014 | 29 Dec, 17:49 to 18:04 | Codex: review | Round 2: wrong bound for the fold angles |
| 2042 to 2144 | 29 Dec, 18:50 to 18:59 | Codex: review | Round 3: tips of old holes |
| 2191 to 2262 | 29 Dec, 19:25 to 22:02 | Codex: review | Round 4: error in the repair |
| 2272 to 2289 | 29 Dec, 22:08 to 22:25 | Claude: 2-eps | Section 8 rewritten |
| 2294 to 2363 | 29 Dec, 22:31 to 22:39 | Codex: review | Round 5: no false statement, incomplete arguments |
| 2407 to 2607 | 30 Dec, 13:56 to 14:15 | Codex: review | Round 6: paper, supplement and Lean source |
| 2608 to 2746 | 30 Dec, 14:42 to 14:57 | Codex: review | Round 7: changes since round 6 |

`log.md` in the main folder gives the dates of the whole work, including the Lean proof of the final theorem.
