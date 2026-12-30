import Crumple2.SysH
/-! # Points in physical position and their lifts in the frames of the rays -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

/-- the point `x` on paper, `y` in space, is the lifted point `P` in the frame `A` -/
def Li (A : Sim) (b k : ℝ) (P : L5) (x : E2) (y : E3) : Prop := x = A.zinv (ph k P) ∧ y = A.t • A.G (Casc.sp b k P)

lemma sp_q {b k : ℝ} (k0 : k ≠ 0) (P o : L5) (a : o.a = 0) (b' : o.b = 0) : ‖Casc.sp b k P - Casc.sp b k o‖^2 - ‖ph k P‖^2 = b^2 * NN (b^2) (b^2/k^2) P o := by
  have h := NN_meaning b k 1 k0 P o
  rw [show b^2 * (1/k)^2 = b^2/k^2 by field_simp] at h
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Casc.sp, ph, pt, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [a, b'] at h ⊢
  linear_combination h
/-- the power of a point with respect to the apex, in a frame -/
lemma Li.q {A : Sim} {b k : ℝ} {P o : L5} {x : E2} {y C : E3} (h : Li A b k P x y) (k0 : k ≠ 0) (a : o.a = 0) (b' : o.b = 0) (A0 : A.a = 0)
    (ho : C = A.t • A.G (Casc.sp b k o)) : ‖y - C‖^2 - ‖x‖^2 = A.t^2*b^2 * NN (b^2) (b^2/k^2) P o := by
  obtain ⟨rfl, rfl⟩ := h
  rw [ho, ← smul_sub, ← map_sub, norm_smul, LinearIsometryEquiv.norm_map, Sim.zinv, A0, zero_add, LinearIsometryEquiv.norm_map, norm_smul, mul_pow, mul_pow, ← mul_sub, sp_q k0 _ _ a b',
    Real.norm_eq_abs, sq_abs]; ring
/-- a point of the plane in the frame of a ray, seen on a plate -/
def plP (b k ψ : ℝ) (z : E2) : L5 := cb (z 0/k) (pl 1 0) (z 1) (gN b ψ)
lemma ph_plP {b k ψ : ℝ} (k0 : k ≠ 0) (z : E2) : ph k (plP b k ψ z) = z := by
  unfold ph plP cb pl gN pt; ext i; fin_cases i <;> simp; field_simp
lemma Li_plate {A : Sim} {b k ψ : ℝ} (k0 : k ≠ 0) (b0 : b ≠ 0) (A0 : A.a = 0) {L : E2 →ₗᵢ[ℝ] E3} (hL : ∀ x, L x = A.G (Pl ψ (A.g x))) (x : E2) : Li A b k (plP b k ψ (A.z x)) x (L x) := by
  refine ⟨by rw [ph_plP k0, A.zinv_z], ?_⟩
  have e : Casc.sp b k (plP b k ψ (A.z x)) = Pl ψ (ph k (plP b k ψ (A.z x))) := sp_pl b0 k ψ _ _
  rw [e, ph_plP k0, hL, Sim.z, A0, sub_zero, ← map_smul]
  congr 1
  have t0 := A.t0.ne'
  unfold Pl; ext i; fin_cases i <;> simp <;> field_simp
/-- a point of the plate relative to a rung -/
lemma plP_rung {b k ψ d h : ℝ} (z : E2) {U D : L5} (hU : U = cb (1/8) (pl 1 0) h (gN b ψ)) (hD : D = eN d (gN b ψ)) :
    plP b k ψ z = pp U (z 0/k - 1/8) D (z 1 - h - (z 0/k - 1/8)*d) (gN b ψ) := by
  subst hU hD; unfold plP eN pp cb pl gN; ext <;> simp <;> ring
end Crumple
