import Crumple.Energy
/-! # The energy as an ordinary integral (the same definitions as in `Crumple/Final.lean` of stage 1) -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
/-- `∫_Ω |DuᵀDu − I|² + h² |D²u|²`, for smooth `u : ℝ² → ℝ³` -/
def energy (h : ℝ) (u : E2 → E3) (Ω : Set E2) : ℝ := ∫ x in Ω, dens h u x

lemma dens_cont (h : ℝ) {u : E2 → E3} (hu : ContDiff ℝ (⊤:ℕ∞) u) : Continuous (dens h u) := by
  have h1 : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ u)) := (hu.fderiv_right (m := (⊤:ℕ∞)) (by simp)).continuous_fderiv (by simp)
  unfold dens; fun_prop

lemma energy_eq (h : ℝ) {u : E2 → E3} (hu : ContDiff ℝ (⊤:ℕ∞) u) (Ω : Set E2) : energy h u Ω = (En h u Ω).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => dens_nonneg h u x) (dens_cont h hu).aestronglyMeasurable

/-- the integral defining the energy converges, so `energy` is never a junk value here -/
lemma energy_integrable (h : ℝ) {u : E2 → E3} (hu : ContDiff ℝ (⊤:ℕ∞) u) {Ω : Set E2} (hΩ : Bornology.IsBounded Ω) :
    IntegrableOn (dens h u) Ω :=
  ((dens_cont h hu).continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
end Crumple
