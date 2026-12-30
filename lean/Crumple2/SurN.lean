import Crumple2.NetS
import Crumple2.StripG
/-! # Triangles through a point with a positive hat; scales near a point -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
/-- the triangles at a vertex cover the support of its hat -/
lemma VxE.sup {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {w : E2} (G : TgE K T) (X : VxE K T w) (h : X.S.Val X.θ X.l) {p : E2} (hp : h.gau (X.A.z p) ≤ 1) :
    ∃ a b f, T w a b ∧ Rp w a b f p := by
  obtain ⟨v, α, a, β, b, ab, -, -, e⟩ := (X.vx G).rep (h := h) hp
  exact ⟨_, _, _, X.tri v, 1-α-β, α, β, by linarith, a, b, by ring, e, rfl⟩
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
namespace Ok
variable (H : Y.Ok M c₀ c B lam θ l hS)
include H
lemma kp (v : S.V) : 1 ≤ Y.k v := (H.blk v).k1
lemma zH (j : Y.J) : ((Y.A j.1).z (xH j)) 0 = Y.k j.1/8 := by
  show ((Y.A j.1).z ((Y.A j.1).zinv (ph (Y.k j.1) (U j)))) 0 = _
  rw [Sim.z_zinv]; show _ * (U j).a = _; rw [show (U j).a = 1/8 from (H.blk j.1).ok.Ua _ j.2.isLt]; ring
/-- the other cells of a point in a strip -/
theorem only3 (hL : Big B lam) {j : Y.J} (hj : j.2.1+1 < Y.n j.1) {p : E2} (hp : p ∈ CE H (j,3)) (h0 : Y.k j.1/8 < ((Y.A j.1).z p) 0) {i : Y.J × Fin 4} (hi : p ∈ CE H i) :
    i.2 = 3 ∧ (i.1.2.1+1 < Y.n i.1.1 → i.1.1 = j.1) := by
  have L := H.lad hL; have T := H.ltile hL
  by_cases ne : i = (j,3)
  · subst ne; exact ⟨rfl, fun _ => rfl⟩
  have e := H.suj j hj
  rcases L.meet T ne hp hi with ⟨a, -⟩ | ⟨-, m, e', hm⟩
  · exfalso
    simp only [Lad.crn, Set.mem_insert_iff, Set.mem_singleton_iff] at a
    rcases a with rfl | rfl
    · rw [H.zH j] at h0; exact lt_irrefl _ h0
    · have := H.zH (H.su j); rw [show (H.su j).1 = j.1 by rw [e]] at this; rw [this] at h0; exact lt_irrefl _ h0
  · fin_cases m
    · change i = (H.su.symm j, 3) at e'; subst e'
      refine ⟨rfl, fun q => ?_⟩
      have := H.suj (H.su.symm j) q; rw [Equiv.apply_symm_apply] at this
      show (H.su.symm j).1 = j.1
      exact (congrArg Sigma.fst this).symm
    · exact absurd ((H.cell3 hj).1.1 hm) h0.ne'
    · change i = (H.su j, 3) at e'; subst e'; exact ⟨rfl, fun _ => by show (H.su j).1 = _; rw [e]⟩
/-- points beyond the edge of the hole between the outer rungs -/
lemma mem3 {v : S.V} (n2 : 2 ≤ Y.n v) {p : E2} (h0 : Y.k v/8 ≤ ((Y.A v).z p) 0) (h1 : ((Y.R v).U 0).b ≤ ((Y.A v).z p) 1) (h2 : ((Y.A v).z p) 1 ≤ ((Y.R v).U (Y.n v - 1)).b) :
    ∃ j : Y.J, j.1 = v ∧ j.2.1+1 < Y.n j.1 ∧ p ∈ CE H (j,3) := by
  obtain ⟨i, hi, i1, i2⟩ := dIVT (f := fun i => ((Y.R v).U i).b) (y := ((Y.A v).z p) 1) (Y.n v - 1) (by omega) h1 h2
  have hi' : i+1 < Y.n v := by omega
  set j : Y.J := ⟨v, ⟨i, by omega⟩⟩ with hj
  have U2 : U (H.su j) = (Y.R v).U (i+1) := by rw [H.suj j hi']; rfl
  exact ⟨j, rfl, hi', (H.cell3 (j := j) hi').2 h0 i1 (by rw [U2]; exact i2)⟩
/-- a strip: number of rungs and heights of the outer ones -/
lemma str {v : S.V} (r : S.real v) : 2 ≤ Y.n v ∧ ((Y.R v).U 0).b = -Prof.WW M (Y.φ v) - 2 ∧ ((Y.R v).U (Y.n v - 1)).b = Prof.WW M (Y.φ v) + 2 := by
  obtain ⟨-, -, n, S0, P, L, -, -, R⟩ := H.real v r
  obtain ⟨a, -, -, -, b, -⟩ := ZL_ends P L
  rw [n, R, a, b]; exact ⟨by unfold nZ; omega, rfl, rfl⟩
/-- cells of a triangle -/
lemma tri_c (hL : Big B lam) {x y z p : E2} {f : E2 →₀ ℝ} (t : ST H x y z) (hp : Rp x y z f p) :
    (∃ (j : Y.J) (i : Fin 3), x ∈ CE H (j, i.castSucc) ∧ p ∈ CE H (j, i.castSucc)) ∨ ∃ v, Y.T v ((Y.A v).z x) ((Y.A v).z y) ((Y.A v).z z) ∧
      ∃ j j' : Y.J, j.1 = v ∧ j.2.1+1 < Y.n j.1 ∧ x ∈ CE H (j,3) ∧ j'.1 = v ∧ j'.2.1+1 < Y.n j'.1 ∧ p ∈ CE H (j',3) := by
  have L := H.lad hL
  rcases t with ⟨j, i, t⟩ | ⟨v, t⟩
  · exact .inl ⟨j, i, (L.loc_l (t.rp (Rp.v1 x y z))).c, (L.loc_l (t.rp hp)).c⟩
  · obtain ⟨j, e, h, F⟩ := H.loc_b t (Rp.v1 x y z)
    obtain ⟨j', e', h', F'⟩ := H.loc_b t hp
    exact .inr ⟨v, t, j, j', e, h, F.c, e', h', F'.c⟩
/-- a triangle whose vertex or point lies in the inner part of a strip belongs to this strip -/
lemma tri_v (hL : Big B lam) {j : Y.J} (hj : j.2.1+1 < Y.n j.1) {x y z p q : E2} {f : E2 →₀ ℝ} (t : ST H x y z) (hp : Rp x y z f p) (hq : q = x ∨ q = p)
    (hc : q ∈ CE H (j,3)) (h0 : Y.k j.1/8 < ((Y.A j.1).z q) 0) : Y.T j.1 ((Y.A j.1).z x) ((Y.A j.1).z y) ((Y.A j.1).z z) := by
  rcases H.tri_c hL t hp with ⟨j', i, a, b⟩ | ⟨v, t', j1, j2, e1, h1, m1, e2, h2, m2⟩
  · have : q ∈ CE H (j', i.castSucc) := by rcases hq with rfl | rfl <;> assumption
    exact absurd (H.only3 hL hj hc h0 this).1 (Fin.castSucc_lt_last i).ne
  · have : v = j.1 := by
      rcases hq with rfl | rfl
      · rw [← e1]; exact (H.only3 hL hj hc h0 m1).2 h1
      · rw [← e2]; exact (H.only3 hL hj hc h0 m2).2 h2
    rw [← this]; exact t'
end Ok
end Sys
end Crumple
