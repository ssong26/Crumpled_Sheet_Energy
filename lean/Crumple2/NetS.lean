import Crumple2.FrB
import Crumple2.ApV6
import Crumple2.HjB
import Crumple2.Hat
/-! # The net of the glued surface -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
def Vd.toLn {Ln : Prop} {c : ℝ} {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {Ed : E2 → E2 → Prop} {w : E2} {t θ l : ℝ} (V : Vd c K T Ed w t θ l) : VdL Ln c K T Ed w t θ l :=
  ⟨V.X, V.or, V.ht, V.hθ, V.hl, V.cb, .inl V.kind, V.e1, V.e2⟩
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {H : Y.Ok M c₀ c B lam θ l hS} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
/-- common constant of the classes -/
def cU (c₀ B lam : ℝ) : ℝ := min (min (cA lam) (cG B lam)) (min (cH B) c₀)
lemma cU_le (c₀ B lam : ℝ) : cU c₀ B lam ≤ cA lam ∧ cU c₀ B lam ≤ cG B lam ∧ cU c₀ B lam ≤ cH B ∧ cU c₀ B lam ≤ c₀ :=
  ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
lemma cU_pos (B0 : 0 < B) (l0 : 0 < lam) (h : 0 < c₀) : 0 < cU c₀ B lam := by
  have := Lgp B0 l0
  have : 0 < Bh B := by unfold Bh; positivity
  unfold cU cA cG cH
  refine lt_min (lt_min ?_ ?_) (lt_min ?_ h) <;> positivity
/-- the place of a vertex and its scales -/
inductive Ki (H : Y.Ok M c₀ c B lam θ l hS) (E : S.V → E2 → E2 → Prop) (S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)) (D : E2 →L[ℝ] E3) : E2 → ℝ → ℝ → ℝ → Prop
  | O : Ki H E S0 D 0 1 θ l
  | G (j : Y.J) : Ki H E S0 D (xG θ l j) 1 (Y.b j.1) (Y.k j.1)
  | H (j : Y.J) (r : rr j) (ed : ∀ y, ES H E (xH j) y → y = xW j ∨ y = xG θ l j) : Ki H E S0 D (xH j) ((Y.A j.1).t/2) (Y.b j.1) (Y.k j.1)
  | B (x : E2) (v : S.V) (r : ℕ) (k : Fin 3) (w : Vt) (rv : S.real v) (e : ∃ y, E v ((Y.A v).z x) ((Y.A v).z y)) (hx : Y.k v/8 < ((Y.A v).z x) 0) (n : Nam (S0 v) ((Y.A v).z x) r k w) (d : ‖D - Gam Y M v (((Y.A v).z x) 1)‖ ≤ Cf c₀ * (Y.b v/2^r)) :
      Ki H E S0 D x ((Y.A v).t * (2^r)⁻¹) (Y.b v/2^r) ((5/3)^r*Y.k v)
/-- stars that may be a straight fold -/
def Lnn (θ l : ℝ) (x : E2) : Prop := (∃ j : Y.J, x = xG θ l j ∧ ¬ rr j) ∨ ∃ j : Y.J, x = xH j ∧ rr j
/-- data of a vertex -/
structure Dt (H : Y.Ok M c₀ c B lam θ l hS) (K : E2 → E3) (E : S.V → E2 → E2 → Prop) (S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)) (cc : ℝ) (x : E2) where
  t : ℝ
  θ' : ℝ
  l' : ℝ
  V : VdL (Lnn (Y := Y) θ l x) cc K (ST H) (ES H E) x t θ' l'
  ki : Ki H E S0 V.X.A.D x t θ' l'
theorem Ok.dt (H : Y.Ok M c₀ c B lam θ l hS) (hc : 0 < c₀) (hL : Big B lam) (Q : Glu H K A F) (h : EF Y M c₀ E) {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)}
    (s : ∀ v, S.real v → Sv Y M c₀ E v (S0 v)) (x : E2) (hx : ∃ y, ES H E x y) : Nonempty (Dt H K E S0 (cU c₀ B lam) x) := by
  obtain ⟨u1, u2, u3, u4⟩ := cU_le c₀ B lam
  have u0 := cU_pos H.B0 H.lam0 hc
  have O : Nonempty (Dt H K E S0 (cU c₀ B lam) 0) := by
    obtain ⟨V⟩ := H.vdO hL Q h.o; exact ⟨_, _, _, V.toLn.mono u0 u1 id, .O⟩
  have G : ∀ j, Nonempty (Dt H K E S0 (cU c₀ B lam) (xG θ l j)) := fun j => by
    obtain ⟨V⟩ := H.vdG hL Q h.o j; exact ⟨_, _, _, V.mono u0 u2 fun r => .inl ⟨j, rfl, r⟩, .G j⟩
  have HH : ∀ j, rr j → Nonempty (Dt H K E S0 (cU c₀ B lam) (xH j)) := fun j r => by
    obtain ⟨⟨V⟩, ed⟩ := H.vdH hL Q h r; exact ⟨_, _, _, V.mono u0 u3 fun _ => .inr ⟨j, rfl, r⟩, .H j r ed⟩
  obtain ⟨y, ⟨j, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩ | ⟨j, r, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩ | ⟨j, r, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩ | ⟨v, e⟩⟩ := hx
  · exact G _
  · exact G _
  · exact O
  · exact G _
  · exact G _
  · exact HH _ r
  · rcases le_or_gt (((Y.A v).z x) 0) (Y.k v/8) with k | k
    · obtain ⟨i, r, e1, -⟩ := h.o.left e k
      have : x = xH ⟨v, i⟩ := by rw [← (Y.A v).zinv_z x, e1]; rfl
      rw [this]; exact HH _ r
    · obtain ⟨r, k', w, n, V, d⟩ := H.vfB hc hL Q h (s v (h.re _ _ _ e)) e k
      exact ⟨_, _, _, V.toLn.mono u0 u4 id, .B x v r k' w (h.re _ _ _ e) ⟨_, e⟩ k n d⟩
end Sys
end Crumple
