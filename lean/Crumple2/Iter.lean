import Crumple2.Net5
/-! # The iteration, conditional on the construction at unit width -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Crumple.Star
/-- exponents `2 - 1/(n+1)` -/
theorem good_all {M : ℝ} (hM : 0 < M) (H : ∀ e, 1 ≤ e → e < 2 → Good M e → UnitStep M e) (n : ℕ) : Good M (2 - 1/(n+1)) := by
  induction n with
  | zero => have := good_one M; norm_num; exact this
  | succ n ih =>
    have n0 : (0:ℝ) < n + 1 := by positivity
    have e1 : (1:ℝ) ≤ 2 - 1/(n+1) := by
      have : (1:ℝ)/(n+1) ≤ 1 := (div_le_one n0).2 (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      linarith
    have e2 : 2 - 1/((n:ℝ)+1) < 2 := by have : 0 < 1/((n:ℝ)+1) := by positivity
                                        linarith
    have := good_of_unit hM e1 e2 (H _ e1 e2 ih)
    have k : 2 - (2 - (2 - 1/((n:ℝ)+1))) / (3 - (2 - 1/((n:ℝ)+1))) = 2 - 1/(((n+1 : ℕ):ℝ)+1) := by
      have a : 3 - (2 - 1/((n:ℝ)+1)) = (n+2)/(n+1) := by field_simp; ring
      have b : 2 - (2 - 1/((n:ℝ)+1)) = 1/(n+1) := by ring
      rw [a, b]; push_cast
      have : (n:ℝ) + 1 + 1 = n + 2 := by ring
      rw [this]; field_simp
    rwa [k] at this

/-- the surface of unit width of one star, with its net -/
def Surf (M e : ℝ) : Prop := ∀ c > 0, ∀ R0 : ℝ, ∃ R ≥ R0, ∃ c' > 0, c' ≤ 1 ∧ ∀ (θ l : ℝ) (S : Star) (hS : S.Cls c θ l),
  ∃ (K : E2 → E3) (Λ : Set E2) (N : Net c' θ K Λ), N.Reg e l ∧ hS.val.Out M 1 (R/2) K ∧ ∀ x ∉ box l (R/2), ∀ w, N.b w x ≤ 0
theorem unit_of_surf {M e : ℝ} (hM : 0 < M) (e2 : e < 2) (H : Surf M e) (G : Good M e) : UnitStep M e := by
  intro c hc R0
  obtain ⟨R, hR, c', hc', c1, H⟩ := H c hc (max R0 0)
  obtain ⟨C, C0, T⟩ := Net.thm hM e2 G c' hc' c1
  have R1 : 0 ≤ R := (le_max_right _ _).trans hR
  refine ⟨R, (le_max_left _ _).trans hR, C * (1 + R^2), by positivity, fun θ l S hS h hh h1 => ?_⟩
  obtain ⟨K, Λ, N, Q, O, F⟩ := H θ l S hS
  have t0 := hS.val.θ0
  obtain ⟨U, U1, U2, U3, U4⟩ := T θ K Λ N l R h Q hS.val.l0.le R1 hh h1
  refine ⟨U, U1, fun v x hx hb => by rw [U2 x (F x hb)]; exact O v x hx hb, ?_, U4⟩
  filter_upwards [U3] with x hx
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ t0.le)
  nlinarith [sq_nonneg R]
end Crumple
