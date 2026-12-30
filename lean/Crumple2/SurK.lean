import Crumple2.LadK
/-! # The glued surface of a system -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL
namespace Sys
variable {S : Star} {Y : Sys S}
namespace Ok
variable {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} (H : Y.Ok M c₀ c B lam θ l hS)
include H
lemma hv_q (v : S.V) : ∃ p : ℝ, 0 < p ∧ ph l (Qs' S c v) = p • (Y.A v).g.symm (pt 1 0) := by
  obtain ⟨p, p1, p2, e⟩ := (H.fr v).dir
  refine ⟨p, by have := H.B0; have := H.rs.l0; by_contra c; push Not at c; nlinarith, ?_⟩
  rw [← map_smul]; apply (Y.A v).g.injective; rw [(Y.A v).g.apply_symm_apply, e]; ext i; fin_cases i <;> simp [pt]
theorem ltile (hL : Big B lam) : Tile (fun i => cell (Lad.ed H.su (xG θ l) xH hh i)) (Lad.Vs (xG θ l) (xH (Y := Y))) := by
  have L := H.lad hL
  choose p p0 pq using H.hv_q
  obtain ⟨w, v0, a1, a2, a3⟩ := H.rs.w
  have dl : ∀ (r : ℝ) (x y : E2), det2 (r • x) y = r * det2 x y := fun r x y => by simp [det2]; ring
  have dr : ∀ (r : ℝ) (x y : E2), det2 x (r • y) = r * det2 x y := fun r x y => by simp [det2]; ring
  simp only [pq, dl, dr] at a1 a2 a3
  have P : ∀ v x, 0 < p v * x ↔ 0 < x := fun v x => mul_pos_iff_of_pos_left (p0 v)
  have N : ∀ v x, p v * x < 0 ↔ x < 0 := fun v x => by constructor <;> intro h <;> nlinarith [p0 v]
  simp only [P, N] at a1 a2 a3
  obtain ⟨w, b0, b1, b2, b3⟩ := w_gen (q := fun v => (Y.A v).g.symm (pt 1 0)) (q' := fun v => (Y.A (S.nx v)).g.symm (pt 1 0)) (fun v h => by
    have := H.hh_det v; simp only [h] at this; simp [det2] at this) a1 a2 a3
  have n1 := fun v => (H.blk v).n1
  have la : ∀ v, ¬ (Y.n v - 1) + 1 < Y.n v := fun v => by have := n1 v; omega
  let k0 : Y.J := ⟨v0, ⟨Y.n v0 - 1, by have := n1 v0; omega⟩⟩
  have e0 : H.su k0 = _ := H.suj' k0 (la v0)
  refine L.tile (w := w) (k0 := k0) b1 (by rw [e0]; exact b2) (by rw [e0]; exact H.hh_det v0) fun k hk => ?_
  by_cases h : k.2.1+1 < Y.n k.1
  · rw [H.suj k h]
    show det2 ((Y.A k.1).g.symm (pt 1 0)) w < 0 ∨ det2 w ((Y.A k.1).g.symm (pt 1 0)) < 0
    have := b0 k.1
    rcases lt_or_gt_of_ne this with q | q
    · exact .inl q
    · right; have : det2 w ((Y.A k.1).g.symm (pt 1 0)) = - det2 ((Y.A k.1).g.symm (pt 1 0)) w := by simp [det2]; ring
      rw [this]; linarith
  · rw [H.suj' k h]
    refine b3 k.1 fun e => hk ?_
    obtain ⟨v, i, hi⟩ := k
    obtain rfl : v = v0 := e
    have : i = Y.n v - 1 := by simp only at h; omega
    subst this; rfl
end Ok
/-- the maps on the cells, and the glued surface -/
structure Glu (H : Y.Ok M c₀ c B lam θ l hS) (K : E2 → E3) (A F : Y.J → AI) : Prop where
  A0 : ∀ j, A j 0 = lam • Casc.sp θ l Y.C ∧ A j (xG θ l j) = yG θ l j ∧ A j (xG θ l (H.su j)) = yG θ l (H.su j)
  F0 : ∀ j, F j (xG θ l j) = yG θ l j ∧ F j (xH j) = yH j ∧ F j (xH (H.su j)) = yH (H.su j) ∧ F j (xG θ l (H.su j)) = yG θ l (H.su j)
  k0 : ∀ j, ∀ x ∈ cell (Lad.ed H.su (xG θ l) xH hh (j,0)), K x = A j x
  k1 : ∀ j, ∀ x ∈ cell (Lad.ed H.su (xG θ l) xH hh (j,1)), K x = F j x
  k2 : ∀ j, ∀ x ∈ cell (Lad.ed H.su (xG θ l) xH hh (j,2)), K x = F j x
  k3 : ∀ j, ∀ x ∈ cell (Lad.ed H.su (xG θ l) xH hh (j,3)), K x = Bm θ l Y hS.val j x
  lip : ∀ x y, ‖K x - K y‖ ≤ ‖x - y‖
instance (Y : Sys S) : Finite Y.J := by unfold Sys.J; infer_instance
theorem Ok.glu {M : ℕ} {c₀ c B lam θ l : ℝ} {hS : S.Cls c θ l} (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) : ∃ K A F, Glu H K A F := by
  obtain ⟨A, F, Q, a, f⟩ := H.ladF hL
  obtain ⟨K, k, kl⟩ := Q.glue (H.lad hL) (H.ltile hL)
  exact ⟨K, A, F, a, f, fun j => (k j).1, fun j => (k j).2.1, fun j => (k j).2.2.1, fun j => (k j).2.2.2, kl⟩
end Sys
end Crumple
