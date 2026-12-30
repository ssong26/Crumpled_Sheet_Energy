import Crumple2.Reduce
import Crumple2.EnergyI
/-! # From weakly isometric maps with small gradient oscillation to the energy bound -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple

/-- What the construction has to provide (NOT proved in this file): confined weakly isometric maps whose
gradient has mean square oscillation `C h^(2-ε)` at scale `h`. -/
def Construction : Prop :=
  ∀ R r ε : ℝ, 0 < R → 0 < r → 0 < ε → ∃ C > 0, ∃ h₀ > 0, ∀ h, 0 < h → h < h₀ → ∃ U : E2 → E3, WIso U ∧
    (∀ x ∈ Metric.ball (0:E2) R, ‖U x‖ ≤ r) ∧
    ∫⁻ x in Metric.ball (0:E2) R, ENNReal.ofReal (oscs h U x) ≤ ENNReal.ofReal (C * h ^ (2 - ε))

/-- the energy bound with exponent `2 - ε` for every `ε > 0`, conditional on `Construction` -/
theorem upper_bound_of_construction (H : Construction) {Ω : Set E2} (hΩ : Bornology.IsBounded Ω) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) :
    ∃ C > 0, ∃ h₀ > 0, ∀ h, 0 < h → h < h₀ → ∃ u : E2 → E3, ContDiff ℝ (⊤:ℕ∞) u ∧
      (∀ x ∈ Ω, u x ∈ Metric.ball (0:E3) r) ∧ energy h u Ω ≤ C * h ^ (2 - ε) := by
  obtain ⟨K, K0, HK⟩ := exists_mollified
  obtain ⟨R, R0, hR⟩ := hΩ.subset_ball_lt 0 (0:E2)
  obtain ⟨C, C0, h₀, h0, HC⟩ := H R (r/2) ε R0 (by positivity) hε
  refine ⟨K * C, by positivity, min h₀ (r/4), by positivity, fun h hh hl => ?_⟩
  obtain ⟨U, hU, hb, hE⟩ := HC h hh (hl.trans_le (min_le_left _ _))
  obtain ⟨u, hu, hc, hd⟩ := HK U hU h hh
  refine ⟨u, hu, fun x hx => ?_, ?_⟩
  · have h1 := hb x (hR hx)
    have h2 := hc x
    have h3 := hl.trans_le (min_le_right _ _)
    have h4 : ‖u x‖ ≤ ‖u x - U x‖ + ‖U x‖ := by simpa using norm_add_le (u x - U x) (U x)
    rw [mem_ball_zero_iff]; linarith
  · have hp : 0 ≤ K * C * h ^ (2 - ε) := by positivity
    rw [energy_eq h hu]
    refine ENNReal.toReal_le_of_le_ofReal hp ?_
    unfold En
    calc ∫⁻ x in Ω, ENNReal.ofReal (dens h u x) ≤ ∫⁻ x in Metric.ball (0:E2) R, ENNReal.ofReal (dens h u x) :=
          lintegral_mono_set hR
      _ ≤ ∫⁻ x in Metric.ball (0:E2) R, ENNReal.ofReal K * ENNReal.ofReal (oscs h U x) := by
          refine lintegral_mono_ae (ae_restrict_of_ae ?_)
          filter_upwards [hd] with x hx
          rw [← ENNReal.ofReal_mul K0.le]; exact ENNReal.ofReal_le_ofReal hx
      _ = ENNReal.ofReal K * ∫⁻ x in Metric.ball (0:E2) R, ENNReal.ofReal (oscs h U x) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal (C * h ^ (2 - ε)) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul K0.le, mul_assoc]
end Crumple
#print axioms Crumple.upper_bound_of_construction
