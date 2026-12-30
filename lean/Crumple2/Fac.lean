import Crumple2.Idx
import Crumple2.Hol
/-! # The flat facets of the ladder -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

lemma sp_n {b k : ℝ} (k0 : k ≠ 0) {P Q : L5} (h : NN (b^2) (b^2/k^2) P Q = 0) : ‖ph k P - ph k Q‖ = ‖Casc.sp b k P - Casc.sp b k Q‖ := by
  have := Casc.sp_dist k0 P Q h
  simpa [Dl_apply, ph, pt] using this
lemma ph_z (k : ℝ) : ph k (Casc.pl 0 0) = 0 := by ext i; fin_cases i <;> simp [ph, pt, Casc.pl]
lemma sp_z (b k : ℝ) : Casc.sp b k (Casc.pl 0 0) = 0 := by ext i; fin_cases i <;> simp [Casc.sp, Casc.pl]
lemma ph_pp (k : ℝ) (U D N : L5) (s h : ℝ) : ph k (pp U s D h N) = ph k U + s • ph k D + h • ph k N := by
  unfold ph pp; ext i; fin_cases i <;> simp [pt] <;> ring
lemma sp_pp (b k : ℝ) (U D N : L5) (s h : ℝ) : Casc.sp b k (pp U s D h N) = Casc.sp b k U + s • Casc.sp b k D + h • Casc.sp b k N := by
  unfold Casc.sp pp; ext i; fin_cases i <;> simp <;> ring
/-- the plane of a facet -/
lemma fac_ex (A : Sim) {b k : ℝ} (k0 : 0 < k) {U D N : L5} (Da : D.a = 1) (Na : N.a = 0) (Nb : N.b = 1) (qD : bf (b^2) (b^2/k^2) D D = 0) (qN : bf (b^2) (b^2/k^2) N N = 0)
    (DN : bf (b^2) (b^2/k^2) D N = 0) : ∃ F : AI, ∀ s h x y, Li A b k (pp U s D h N) x y → F x = y := by
  have n0 : ∀ P : L5, NN (b^2) (b^2/k^2) P (Casc.pl 0 0) = bf (b^2) (b^2/k^2) P P := fun P => by unfold NN bf Casc.pl; ring
  have g : Gram (ph k D) (ph k N) (Casc.sp b k D) (Casc.sp b k N) := by
    refine ⟨?_, ?_, ?_, sp_n k0.ne' (by rw [NN_bf, qD, qN, DN]; ring)⟩
    · have : det2 (ph k D) (ph k N) = k := by simp [det2, ph, pt, Da, Na, Nb]
      rw [this]; exact k0.ne'
    · have := sp_n k0.ne' (P := D) (Q := Casc.pl 0 0) ((n0 D).trans qD); rwa [ph_z, sp_z, sub_zero, sub_zero] at this
    · have := sp_n k0.ne' (P := N) (Q := Casc.pl 0 0) ((n0 N).trans qN); rwa [ph_z, sp_z, sub_zero, sub_zero] at this
  refine ⟨⟨A.t • A.G (Casc.sp b k U) - (A.G.toLinearIsometry.comp (g.L.comp A.g.toLinearIsometry)) (A.zinv (ph k U)), A.G.toLinearIsometry.comp (g.L.comp A.g.toLinearIsometry)⟩, ?_⟩
  rintro s h x y ⟨rfl, rfl⟩
  rw [AI.ap, sub_add, ← map_sub]
  have e : A.zinv (ph k U) - A.zinv (ph k (pp U s D h N)) = -(A.g.symm (A.t • (s • ph k D + h • ph k N))) := by
    unfold Sim.zinv; rw [ph_pp, add_sub_add_left_eq_sub, ← map_sub, ← map_neg]; congr 1; module
  rw [e, map_neg]
  show _ - -(A.G (g.L (A.g (A.g.symm _)))) = _
  rw [A.g.apply_symm_apply, map_smul, map_add, map_smul, map_smul, map_smul, g.Lp, g.Lq, sp_pp]
  simp only [map_add, map_smul]; module
/-- the plane of an apex triangle -/
lemma apx_ex {p q : E2} {p' q' C : E3} (h : det2 p q ≠ 0) (h1 : ‖p' - C‖ = ‖p‖) (h2 : ‖q' - C‖ = ‖q‖) (h3 : ‖p' - q'‖ = ‖p - q‖) : ∃ F : AI, F 0 = C ∧ F p = p' ∧ F q = q' := by
  have g : Gram p q (p' - C) (q' - C) := ⟨h, h1.symm, h2.symm, by rw [sub_sub_sub_cancel_right]; exact h3.symm⟩
  refine ⟨⟨C, g.L⟩, ?_, ?_, ?_⟩
  · rw [AI.ap, map_zero, add_zero]
  · rw [AI.ap]; show C + g.L p = _; rw [g.Lp]; abel
  · rw [AI.ap]; show C + g.L q = _; rw [g.Lq]; abel
/-- areas in coordinates of a rung -/
lemma cr_pp {A : Sim} (hA : A.Or) (k : ℝ) {U D N : L5} (Da : D.a = 1) (Na : N.a = 0) (Nb : N.b = 1) (s1 h1 s2 h2 s3 h3 : ℝ) :
    cr (A.zinv (ph k (pp U s1 D h1 N))) (A.zinv (ph k (pp U s2 D h2 N))) (A.zinv (ph k (pp U s3 D h3 N))) = A.t^2*k*((s2-s1)*(h3-h1) - (h2-h1)*(s3-s1)) := by
  have e : ∀ x y, A.zinv x - A.zinv y = A.t • A.g.symm (x - y) := fun x y => by unfold Sim.zinv; rw [add_sub_add_left_eq_sub, ← map_sub, ← smul_sub, map_smul]
  have d : ∀ x y, det2 (A.g.symm x) (A.g.symm y) = det2 x y := fun x y => by rw [← hA.det, A.g.apply_symm_apply, A.g.apply_symm_apply]
  unfold cr; rw [e, e]
  have m : ∀ x y : E2, det2 (A.t • x) (A.t • y) = A.t^2*det2 x y := fun x y => by simp [det2]; ring
  rw [m, d, ph_pp, ph_pp, ph_pp]
  simp [det2, ph, pt, Da, Na, Nb]; ring
end Crumple
