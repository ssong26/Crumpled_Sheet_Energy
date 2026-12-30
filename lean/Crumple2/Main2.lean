import Crumple2.Mi4
import Crumple2.RegZ
import Crumple2.Iter
import Crumple2.Assemble
/-! # The energy bound with exponent `2 - ε`, without hypotheses -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Mi
/-- all exponents below `2` for all vertices -/
theorem good_ex : ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, Good M (2 - 1/(n+1)) := by
  obtain ⟨M, hM, H⟩ := surf_ex
  have M0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  exact ⟨M, M0, good_all M0 fun e _ e2 G => unit_of_surf M0 e2 (H e e2.le) G⟩
theorem construction : Construction := by
  intro R r ε R0 r0 ε0
  obtain ⟨M, M0, G⟩ := good_ex
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ε0
  have e2 : 2 - 1/((n:ℝ)+1) < 2 := by have : 0 < 1/((n:ℝ)+1) := by positivity
                                      linarith
  -- the parameters of the base fold
  obtain ⟨η, h0, h1, hη⟩ : ∃ η > 0, η < 1 ∧ 2*η*R ≤ r/2 := by
    refine ⟨min (1/2) (r/(4*R)), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    calc _ ≤ 2*(r/(4*R))*R := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp; norm_num
  obtain ⟨τ, t0, t1, hτ⟩ : ∃ τ > 0, τ ≤ 1 ∧ 11*τ ≤ r/2 := ⟨min 1 (r/22), by positivity, min_le_left _ _, by linarith [min_le_right 1 (r/22)]⟩
  have q : 0 < 1 - η^2 := by nlinarith
  set H := √(1 - η^2) with hHd
  have H0 : 0 < H := sqrt_pos.2 q
  have hH : H^2 = 1 - η^2 := sq_sqrt q.le
  have H1 : H ≤ 1 := by nlinarith
  obtain ⟨c, hc, c1, c2, c3, c4, cs, c0⟩ := (((clsM h0 h1 H0 hH).and ((big 1).and ((big 2).and ((big (2*τ⁻¹)).and ((big (50 + 8*τ⁻¹^2)).and ((small one_pos).and self_mem_nhdsWithin))))))).exists
  have c0 : 0 < c := c0
  obtain ⟨C, C0, T⟩ := Net.thm M0 e2 (G n) c c0 cs
  have V0 : 0 ≤ V1 := measureReal_nonneg
  refine ⟨V1*(C*(1+R^2)) + 1, by positivity, 1, one_pos, fun h hh hh1 => ?_⟩
  obtain ⟨U, U1, U2, -, U4⟩ := T 1 _ _ (NM t0 hc c1) 1 R h (regM hc c1 h0 h1 hH t0 t1 c2 c3 c4 e2.le) zero_le_one R0.le hh hh1.le
  have hU := U1.lip
  have hs : ∀ x y, ‖U x - U y‖ ≤ ‖x - y‖ := fun x y => by simpa [dist_eq_norm] using hU.dist_le_mul x y
  refine ⟨U, U1, fun x hx => ?_, ?_⟩
  · obtain ⟨y, y1, y2⟩ := mid hc c1 x h0 h1 t0
    have a := U2 y y2
    have b1 := hs x y; have b2 := KT_lip hH t0 y x
    rw [norm_sub_rev x y] at b1
    have x0 : ‖x‖ < R := by simpa using hx
    have k : ‖KT η H τ x‖ ≤ 2*η*R + 3*τ := by
      have it : 0 < τ⁻¹ := inv_pos.2 t0
      have cx : ∀ i, |(τ⁻¹ • x) i| ≤ τ⁻¹*R := fun i => by
        show |τ⁻¹ * x i| ≤ _; rw [abs_mul, abs_of_pos it]
        exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le x i).trans x0.le) it.le
      have X := Xs_le h0.le h1.le (τ⁻¹ • x)
      have t2 := tw_nn ((τ⁻¹ • x) 1); have t3 := tw_nn (Xs η (τ⁻¹ • x))
      have n : ∀ v : E3, ‖v‖ ≤ |v 0| + |v 1| + |v 2| := fun v => by
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
        rw [n3, ← sq_abs (v 0), ← sq_abs (v 1), ← sq_abs (v 2)]
        have := abs_nonneg (v 0); have := abs_nonneg (v 1); have := abs_nonneg (v 2)
        nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)), mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2)), mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2))]
      have m : ‖KM η H (τ⁻¹ • x)‖ ≤ 2*η*(τ⁻¹*R) + 3 := by
        refine (n _).trans ?_
        have k0 : |(KM η H (τ⁻¹ • x)) 0| ≤ η*(τ⁻¹*R+1) + 1 := by
          show |η * Xs η (τ⁻¹ • x) + tw ((τ⁻¹ • x) 1)| ≤ _
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos h0, abs_of_nonneg t2.1]
          have := mul_le_mul_of_nonneg_left (X.trans (add_le_add_left (cx 0) 1)) h0.le
          linarith [t2.2]
        have k1 : |(KM η H (τ⁻¹ • x)) 1| ≤ η*(τ⁻¹*R) := by
          show |η * (τ⁻¹ • x) 1| ≤ _; rw [abs_mul, abs_of_pos h0]; exact mul_le_mul_of_nonneg_left (cx 1) h0.le
        have k2 : |(KM η H (τ⁻¹ • x)) 2| ≤ 1 := by
          show |H * tw (Xs η (τ⁻¹ • x))| ≤ _; rw [abs_mul, abs_of_pos H0, abs_of_nonneg t3.1]; nlinarith [t3.1, t3.2]
        nlinarith
      unfold KT; rw [norm_smul, Real.norm_eq_abs, abs_of_pos t0]
      calc _ ≤ τ*(2*η*(τ⁻¹*R) + 3) := mul_le_mul_of_nonneg_left m t0.le
        _ = _ := by field_simp
    have t : U x = (U x - U y) + (KT η H τ y - KT η H τ x) + KT η H τ x := by rw [a]; abel
    rw [t]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    linarith
  · have sub : Metric.ball (0:E2) R ⊆ box 1 R := fun x hx => by
      have x0 : ‖x‖ < R := by simpa using hx
      exact ⟨by rw [one_mul]; exact (PiLp.norm_apply_le x 0).trans x0.le, (PiLp.norm_apply_le x 1).trans x0.le⟩
    have pe : h^(2 - 1/((n:ℝ)+1)) ≤ h^(2-ε) := rpow_le_rpow_of_exponent_ge hh hh1.le (by linarith)
    have p0 : 0 ≤ h^(2-ε) := rpow_nonneg hh.le _
    calc _ ≤ ENNReal.ofReal V1 * Eo h U (Metric.ball (0:E2) R) := oscs_int hh hU _
      _ ≤ ENNReal.ofReal V1 * ENNReal.ofReal (C * (1 + R^2) * 1^2 * 1 * h^(2 - 1/((n:ℝ)+1))) := mul_le_mul_right ((Eo_mono sub).trans U4) _
      _ = ENNReal.ofReal (V1*(C*(1+R^2)) * h^(2 - 1/((n:ℝ)+1))) := by rw [← ENNReal.ofReal_mul V0]; congr 1; ring
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_left pe (by positivity : 0 ≤ V1*(C*(1+R^2)))
        linarith
/-- **Theorem.** For every bounded plane set `Ω`, every radius `r > 0` and every `ε > 0` there are `C, h₀ > 0` such that for all `0 < h < h₀`
some smooth map `u : ℝ² → ℝ³` has `u(Ω) ⊂ B_r` and `∫_Ω |DuᵀDu − I|² + h² |D²u|² ≤ C h^{2−ε}`. Self-intersection is not excluded. -/
theorem crumpling_two_minus {Ω : Set E2} (hΩ : Bornology.IsBounded Ω) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ C > 0, ∃ h₀ > 0, ∀ h, 0 < h → h < h₀ → ∃ u : E2 → E3, ContDiff ℝ (⊤:ℕ∞) u ∧
      (∀ x ∈ Ω, u x ∈ Metric.ball (0:E3) r) ∧ energy h u Ω ≤ C * h ^ (2 - ε) :=
  upper_bound_of_construction construction hΩ hr hε
end Crumple
