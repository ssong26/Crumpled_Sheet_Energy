import Crumple2.SurL
import Crumple2.RuZ
/-! # The surface near rungs without fold -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
lemma cr_bary (x y z p : E2) : cr x y z • p = cr y z p • x + cr z x p • y + cr x y p • z := by
  ext i; fin_cases i <;> simp [cr, det2] <;> ring
lemma cr_sum (x y z p : E2) : cr y z p + cr z x p + cr x y p = cr x y z := by simp [cr, det2]; ring
/-- two flat maps equal in three points -/
lemma AI.ext3 {F F' : AI} {x y z : E2} (h : cr x y z ≠ 0) (hx : F x = F' x) (hy : F y = F' y) (hz : F z = F' z) (p : E2) : F p = F' p := by
  have s := cr_sum x y z p; have b := cr_bary x y z p
  have e : p = (cr y z p/cr x y z) • x + (cr z x p/cr x y z) • y + (cr x y p/cr x y z) • z := by
    have h1 : p = (cr x y z)⁻¹ • (cr x y z • p) := by rw [smul_smul, inv_mul_cancel₀ h, one_smul]
    refine h1.trans ?_
    rw [b, smul_add, smul_add, smul_smul, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul]
  have s' : cr y z p/cr x y z + cr z x p/cr x y z + cr x y p/cr x y z = 1 := by rw [← add_div, ← add_div, s, div_self h]
  rw [e, F.comb s', F'.comb s', hx, hy, hz]
lemma AI.L_eq {F F' : AI} (h : ∀ p, F p = F' p) : F.L = F'.L := by
  ext1 x
  have a := h x; have b := h 0
  rw [AI.ap, AI.ap] at a b; rw [map_zero, map_zero, add_zero, add_zero] at b
  rw [b] at a; exact add_left_cancel a
/-- a short map equal to a flat map in two points is equal to it between them -/
lemma rig_F {K : E2 → E3} (hK : ∀ x y, ‖K x - K y‖ ≤ ‖x - y‖) (F : AI) {x y : E2} (hx : K x = F x) (hy : K y = F y) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    K (x + t • (y - x)) = F (x + t • (y - x)) := by
  rw [F.lin, ← hx, ← hy]
  have := Cas.rigid (x := x) (y := y) (z := x + t • (y - x)) (A := K x) (B := K y) (Q := K (x + t • (y - x))) (D := ‖y - x‖) (hK _ _) (hK _ _) t0 (sub_nonneg.2 t1) (by ring) ?_ ?_ ?_
  · rw [this]; module
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg t0]
  · rw [show y - (x + t • (y - x)) = (1-t) • (y - x) by module, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  · rw [hx, hy, F.dist]
/-- the same on a triangle -/
lemma rig_T {K : E2 → E3} (hK : ∀ x y, ‖K x - K y‖ ≤ ‖x - y‖) (F : AI) {x y z : E2} (hx : K x = F x) (hy : K y = F y) (hz : K z = F z) {α β γ : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (c : 0 ≤ γ) (s : α + β + γ = 1) :
    K (α • x + β • y + γ • z) = F (α • x + β • y + γ • z) := by
  rcases (add_nonneg b c).eq_or_lt with h | h
  · obtain rfl : β = 0 := by linarith
    obtain rfl : γ = 0 := by linarith
    obtain rfl : α = 1 := by linarith
    simpa using hx
  have h1 := rig_F hK F hy hz (t := γ/(β+γ)) (by positivity) (by rw [div_le_one h]; linarith)
  have h2 := rig_F hK F hx h1 (t := β+γ) h.le (by linarith)
  have e : x + (β+γ) • (y + (γ/(β+γ)) • (z - y) - x) = α • x + β • y + γ • z := by
    have : (β+γ) • (γ/(β+γ)) • (z - y) = γ • (z - y) := by rw [smul_smul, mul_div_cancel₀ _ h.ne']
    rw [smul_sub, smul_add, this]; obtain rfl : α = 1 - β - γ := by linarith
    module
  rwa [e] at h2
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
/-- linear part of the plate above a rung -/
def Fl (F : Y.J → AI) (j : Y.J) : E2 →L[ℝ] E3 := (F j).L.toContinuousLinearMap
section
variable (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (Q : Glu H K A F)
include H hL Q
lemma Ok.Fx (j : Y.J) {s h : ℝ} {x : E2} {y : E3} (e : LI j (pp (U j) s (D j) h (N j)) x y) : F j x = y := by
  obtain ⟨F', hF⟩ := H.F_ex j
  rw [← hF _ _ _ _ e]
  obtain ⟨s1, h1, s2, h2, s3, h3, s4, h4, P⟩ := H.at_ex hL j
  obtain ⟨a, b, c', -⟩ := Q.F0 j
  exact AI.ext3 ((H.lad hL).g2 j).ne' (a.trans (hF _ _ _ _ (H.LI_G j _)).symm) (b.trans (hF _ _ _ _ (H.LI_H j _)).symm) (c'.trans (hF _ _ _ _ P.uH).symm) x
/-- an unfolded rung: the plates below and above are one plate -/
lemma Ok.FF {j : Y.J} (r : ¬ rr j) (p : E2) : F (H.su.symm j) p = F j p := by
  obtain ⟨s1, h1, s2, h2, s3, h3, s4, h4, P⟩ := H.at_ex hL j
  have n : N j = N' j := (H.blk j.1).ok.f0 _ j.2.isLt r
  have e1 : F j (xH (H.su.symm j)) = yH (H.su.symm j) := H.Fx hL Q j (by rw [n]; exact P.dH)
  obtain ⟨a, b, -, -⟩ := Q.F0 j
  obtain ⟨-, a', b', c'⟩ := Q.F0 (H.su.symm j)
  rw [Equiv.apply_symm_apply] at b' c'
  have g := (H.lad hL).g2 (H.su.symm j)
  have g3 := (H.lad hL).g3 (H.su.symm j)
  rw [Equiv.apply_symm_apply] at g g3
  have B0 := H.B0
  have t0 : tq θ l j ≠ 0 := fun h => by
    have := (H.LI_G j (N j)).1; rw [h, ← (H.LI_H j (N j)).1] at this; exact H.GnH hL j j this
  have h0 : 0 < h3 := ps B0 P.lh3
  have t : _root_.Crumple.cr (xH (H.su.symm j)) (xG θ l j) (xH j) ≠ 0 := by
    have q := H.cr_dn j s3 (-h3) (tq θ l j) 0 0 0
    have a1 : xH (H.su.symm j) = _ := P.dH.1
    have a2 : xG θ l j = _ := (H.LI_G j (N' j)).1
    have a3 : xH j = _ := (H.LI_H j (N' j)).1
    rw [a1, a2, a3]
    refine (q.trans ?_).trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (Y.A j.1).t0.ne') (H.k0 j.1).ne') (mul_ne_zero t0 h0.ne'))
    ring
  exact AI.ext3 t (a'.trans e1.symm) (c'.trans a.symm) (b'.trans b.symm) p
lemma Ok.FFl {j : Y.J} (r : ¬ rr j) : Fl F (H.su.symm j) = Fl F j := by unfold Fl; rw [AI.L_eq (H.FF hL Q r)]
/-- the linear part from the angle of the facet -/
lemma Ok.Fang (j : Y.J) {ψ d : ℝ} (hD : D j = eN d (gN (Y.b j.1) ψ)) (hN : N j = gN (Y.b j.1) ψ) : Fl F j = (Y.A j.1).cj (RJ ψ) := by
  have b0 := (H.blk j.1).b0; have k0 := H.k0 j.1; have t0 := (Y.A j.1).t0
  ext1 w
  set v := (Y.A j.1).g w with hv
  have e := H.Fx hL Q j (s := v 0/Y.k j.1) (h := v 1 - v 0/Y.k j.1*d) ⟨rfl, rfl⟩
  have e0 := H.Fx hL Q j (s := 0) (h := 0) ⟨rfl, rfl⟩
  have h := congrArg₂ (· - ·) e e0
  simp only [AI.ap, add_sub_add_left_eq_sub] at h
  rw [← map_sub, ← smul_sub, ← map_sub] at h
  have z : ∀ x y : E2, (Y.A j.1).zinv x - (Y.A j.1).zinv y = (Y.A j.1).t • (Y.A j.1).g.symm (x - y) := fun x y => by
    unfold Sim.zinv; rw [add_sub_add_left_eq_sub, ← map_sub, ← smul_sub, map_smul]
  rw [z, map_smul] at h
  have h := smul_right_injective E3 t0.ne' h
  have e1 : ph (Y.k j.1) (pp (U j) (v 0/Y.k j.1) (D j) (v 1 - v 0/Y.k j.1*d) (N j)) - ph (Y.k j.1) (pp (U j) 0 (D j) 0 (N j)) = v := by
    rw [ph_pp, ph_pp, hD, hN]; ext i; fin_cases i <;> simp [ph, pt, eN, gN, cb, pl]
    · field_simp
  have e2 : Casc.sp (Y.b j.1) (Y.k j.1) (pp (U j) (v 0/Y.k j.1) (D j) (v 1 - v 0/Y.k j.1*d) (N j)) - Casc.sp (Y.b j.1) (Y.k j.1) (pp (U j) 0 (D j) 0 (N j)) = RJ ψ v := by
    rw [sp_pp, sp_pp, hD, hN, RJ_apply]; ext i; fin_cases i <;> simp [Casc.sp, eN, gN, cb, pl] <;> field_simp <;> ring
  rw [e1, e2, hv, LinearIsometryEquiv.symm_apply_apply] at h
  exact h
end
end Sys
end Crumple
