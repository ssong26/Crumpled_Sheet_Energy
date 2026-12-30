import Crumple2.Glue
/-! # The reference field of gradients on the cells -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
set_option maxHeartbeats 1000000 in
/-- Lipschitz bound along a segment from pieces that agree -/
theorem chain {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Finite ι] {C : ι → Set E} (hc : ∀ i, IsClosed (C i)) {Φ : ι → E → F} {L : ℝ} (L0 : 0 ≤ L)
    (lip : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ‖Φ i x - Φ i y‖ ≤ L * ‖x - y‖) {x y : E} {I : Set ι} (cov : ∀ p ∈ segment ℝ x y, ∃ i ∈ I, p ∈ C i)
    (ag : ∀ p ∈ segment ℝ x y, ∀ i ∈ I, ∀ i' ∈ I, p ∈ C i → p ∈ C i' → Φ i p = Φ i' p) {i i' : ι} (hi : i ∈ I) (hi' : i' ∈ I) (mx : x ∈ C i) (my : y ∈ C i') : ‖Φ i x - Φ i' y‖ ≤ L * ‖x - y‖ := by
  classical
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  set q := L * ‖x - y‖ + ε with hq
  have q0 : 0 < q := by positivity
  let pj : ℝ → ℝ := fun t => max 0 (min 1 t)
  have pj0 : ∀ t, 0 ≤ pj t := fun t => le_max_left _ _
  have pj1 : ∀ t, pj t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  have pjl : ∀ s t, |pj s - pj t| ≤ |s - t| := fun s t => by
    show |max 0 _ - max 0 _| ≤ _
    rw [max_comm 0, max_comm 0]; exact (abs_max_sub_max_le_abs _ _ _).trans (by simpa using abs_min_sub_min_le_max 1 s 1 t)
  have pjc : Continuous pj := by fun_prop
  let γ : ℝ → E := fun t => x + pj t • (y - x)
  have γc : Continuous γ := by fun_prop
  have mem : ∀ t, γ t ∈ segment ℝ x y := fun t => by
    rw [segment_eq_image']; exact ⟨pj t, ⟨pj0 t, pj1 t⟩, rfl⟩
  choose f fI fC using fun t => cov _ (mem t)
  let C' : I → Set ℝ := fun i => {t | γ t ∈ C i.1}
  have e : ∀ (i : ι) (hi : i ∈ I) (t : ℝ), γ t ∈ C i → Φ (f t) (γ t) = Φ i (γ t) := fun i hi t h => ag _ (mem t) _ (fI t) _ hi (fC t) h
  have := lip_cover (C := C') (fun i => (hc i.1).preimage γc) (fun t => ⟨⟨f t, fI t⟩, fC t⟩) (K := fun t => q⁻¹ • Φ (f t) (γ t)) (fun i s hs t ht => by
    beta_reduce
    rw [e _ i.2 s hs, e _ i.2 t ht, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 q0), inv_mul_le_iff₀ q0, Real.norm_eq_abs]
    refine (lip i.1 _ hs _ ht).trans ?_
    have : γ s - γ t = (pj t - pj s) • (x - y) := by show x + _ • _ - (x + _ • _) = _; module
    rw [this, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    have a := pjl s t
    calc L * (|pj s - pj t| * ‖x-y‖) = (L * ‖x-y‖) * |pj s - pj t| := by ring
      _ ≤ q * |s - t| := mul_le_mul (by linarith) a (abs_nonneg _) q0.le) 0 1
  have g0 : γ 0 = x := by simp [γ, pj]
  have g1 : γ 1 = y := by simp [γ, pj]
  have a0 := e i hi 0 (by rw [g0]; exact mx); have a1 := e i' hi' 1 (by rw [g1]; exact my)
  beta_reduce at this
  rw [a0, a1, g0, g1, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 q0), inv_mul_le_iff₀ q0] at this
  simpa using this
end Crumple
