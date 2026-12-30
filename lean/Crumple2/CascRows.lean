import Crumple2.Bulk
/-! # The cascade: exact bulk edges, and existence of the edge vertices in all rows -/
open Real Set Filter Topology
noncomputable section
namespace Crumple.Casc

/-- For small first-row data, all rows of the cascade (half fold angles `b/2^j`, row lengths `l (5/6)^j`)
have edge vertices within `r₀` of the rational limit solution, and the four edges of each row are isometric. -/
theorem cascade_exists {r₀ : ℝ} (hr₀ : 0 < r₀) : ∃ β > 0, ∀ b ν : ℝ, 0 < b → b ≤ β → 0 ≤ ν → ν ≤ β →
    ∃ s : ℕ → Fin 4 → ℝ, ∀ j, let p := rowPar (b/2^j) (ν * (9/100)^j)
      ‖s j‖ ≤ r₀ ∧ e1 p (s j) = 0 ∧ e2 p (s j) = 0 ∧ e3 p (s j) = 0 ∧ e4 p (s j) (s (j+1)) = 0 := by
  obtain ⟨β, β0, H⟩ := cascade_edge hr₀
  have h := rowPar_lim.eventually (Metric.closedBall_mem_nhds (0 : Par) β0)
  rw [eventually_prod_iff] at h
  obtain ⟨pa, ha, pb, hb, hab⟩ := h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ha
  rw [Metric.eventually_nhds_iff] at hb
  obtain ⟨δ, δ0, hδ⟩ := ha
  obtain ⟨δ', δ0', hδ'⟩ := hb
  refine ⟨min (δ/2) (δ'/2), by positivity, fun b ν b0 b1 n0 n1 => H _ fun j => ?_⟩
  have q1 : b / 2^j ≤ b := div_le_self b0.le (one_le_pow₀ (by norm_num))
  have q2 : ν * (9/100:ℝ)^j ≤ ν := mul_le_of_le_one_right n0 (pow_le_one₀ (by norm_num) (by norm_num))
  have q0 : 0 < b / 2^j := by positivity
  have q3 : 0 ≤ ν * (9/100:ℝ)^j := by positivity
  have k := hab (x := b/2^j) (hδ (by
      rw [dist_zero_right, Real.norm_of_nonneg q0.le]; linarith [b1.trans (min_le_left _ _)]) q0)
    (y := ν * (9/100)^j) (hδ' (by
      rw [dist_zero_right, Real.norm_of_nonneg q3]; linarith [n1.trans (min_le_right _ _)]))
  simpa using k

/-- the edge `A1 A2` is isometric, by the choice of the length of the doubling -/
lemma bulk_AA (b ν : ℝ) : NN (b^2) ν (A1 (hh1 b + 1/2) (ww1 b - 5/6))
    (A2 ((ν + b^2 * (hh1 b - hh2 b)^2 + (ww1 b - ww2 b)^2) / 2 - 9/128) (hh2 b + 1/8) (ww2 b - 11/24)) = 0 := by
  unfold NN A1 A2; ring
end Crumple.Casc
#print axioms Crumple.Casc.cascade_exists
