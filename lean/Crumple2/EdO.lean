import Crumple2.StripV
import Crumple2.EdS
/-! # The edges of all bends of a ray system -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc Vt
namespace Sys
variable {S : Star} {Y : Sys S} {M : ℕ} {c₀ c B lam θ l : ℝ} {hS : S.Cls c θ l}
/-- the edges of the bends of a ray system, with all that is needed about them -/
structure EF (Y : Sys S) (M : ℕ) (c₀ : ℝ) (E : S.V → E2 → E2 → Prop) : Prop where
  o : EO Y E
  rv : ∀ v, RV (Y.b v) (Y.k v) (fun _ => True) (Y.K v) (E v) (Y.n v) (Y.R v)
  re : ∀ v x y, E v x y → S.real v
  s : ∀ v, S.real v → Y.b v = Y.φ v/(8*M) ∧ ∃ S0 : Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2), SP c₀ M (Y.φ v) (Y.k v) S0 ∧ LowS (Y.φ v/(8*M)) (Y.k v) S0 ∧
    Y.K v = KZ M (Y.φ v) (Y.k v) S0 ∧ Y.T v = TS M (Y.φ v) (Y.k v) S0 ∧ E v = EZ M (Y.φ v) (Y.k v) S0
theorem Ok.edges (H : Y.Ok M c₀ c B lam θ l hS) : ∃ E, EF Y M c₀ E := by
  have key : ∀ v, ∃ E : E2 → E2 → Prop, RV (Y.b v) (Y.k v) (fun _ => True) (Y.K v) E (Y.n v) (Y.R v) ∧ (∀ x y, E x y → E y x) ∧ (∀ x y, E x y → ∃ z, Y.T v x y z) ∧
      LE (Y.k v) E (Y.n v) (Y.R v) ∧ (∀ x y, E x y → S.real v) ∧ (S.real v → Y.b v = Y.φ v/(8*M) ∧ ∃ S0 : Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2), SP c₀ M (Y.φ v) (Y.k v) S0 ∧ LowS (Y.φ v/(8*M)) (Y.k v) S0 ∧
    Y.K v = KZ M (Y.φ v) (Y.k v) S0 ∧ Y.T v = TS M (Y.φ v) (Y.k v) S0 ∧ E = EZ M (Y.φ v) (Y.k v) S0) := fun v => by
    by_cases r : S.real v
    · obtain ⟨-, hb, hn, S0, P, L, hK, hT, hR⟩ := H.real v r
      refine ⟨EZ M (Y.φ v) (Y.k v) S0, ?_, fun x y h => EZ_symm h, fun x y h => ?_, ?_, fun _ _ _ => r, fun _ => ⟨hb, S0, P, L, hK, hT, rfl⟩⟩
      · rw [hb, hK, hn, hR]; exact ZL_rv P L
      · rw [hT]; exact EZ_tri P L h
      · rw [hn, hR]; exact ZL_le P L
    · obtain ⟨-, hn, hK, hT, hR⟩ := H.flat v r
      refine ⟨fun _ _ => False, ?_, fun _ _ h => h, fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim, fun h => absurd h r⟩
      rw [hR]; exact ⟨fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ h => h.elim⟩
  choose E h1 h2 h3 h4 h5 h6 using key
  exact ⟨E, ⟨fun {v x y} h => h2 v x y h, fun {v x y} h => h3 v x y h, fun {v x y} h hx => by
    obtain ⟨i, hi, r, a, b⟩ := h4 v x y h hx; exact ⟨⟨i, hi⟩, r, a, b⟩, fun {v} i r => (h1 v).e i i.2 r⟩, h1, h5, h6⟩
end Sys
end Crumple
