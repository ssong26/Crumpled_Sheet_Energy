import Crumple2.Mi3
/-! # The base fold: the net is regular -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple.Mi
open Crumple Crumple.Star Casc
variable {η H τ : ℝ} (t0 : 0 < τ) {c : ℝ} (hc : (SM η H).Cls c 1 1) (c1 : 1 ≤ c⁻¹)
lemma KT_wiso (hH : H^2 = 1 - η^2) (t0 : 0 < τ) : WIso (KT η H τ) := by
  refine WIso.of (LipschitzWith.of_dist_le_mul fun x y => by rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]; exact KT_lip hH t0 x y) ?_
  filter_upwards [(ae_off (η := η) t0).1] with x hx v
  obtain ⟨s, r, hs, hr, h⟩ := plateM (H := H) t0 hx
  rw [h.self_of_nhds.fderiv, DM_n hH hs hr]
lemma Xs_le (h0 : 0 ≤ η) (h1 : η ≤ 1) (y : E2) : |Xs η y| ≤ |y 0| + 1 := by
  have := tw_nn (y 1)
  unfold Xs
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg h0 this.1)]; nlinarith
theorem regM (h0 : 0 < η) (h1 : η < 1) (hH : H^2 = 1 - η^2) (t0 : 0 < τ) (t1 : τ ≤ 1) (c2 : 2 ≤ c⁻¹) (c3 : 2*τ⁻¹ ≤ c⁻¹) (c4 : 50 + 8*τ⁻¹^2 ≤ c⁻¹) {e : ℝ} (he : e ≤ 2) :
    (NM t0 hc c1).Reg e 1 := by
  classical
  have ic : 0 < c⁻¹ := by linarith
  have W := KT_wiso (H := H) hH t0
  have nf : ∀ x, ‖fderiv ℝ (KT η H τ) x‖ ≤ 1 := fun x => by simpa using norm_fderiv_le_of_lipschitz ℝ W.lip (x₀ := x)
  have nJ : ‖Jm.toContinuousLinearMap‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have Lb : ∀ w, ((NM t0 hc c1).A w).t = τ := fun _ => rfl
  have two : 2 ≤ c⁻¹ * τ := by
    have := mul_le_mul_of_nonneg_right c3 t0.le; rwa [mul_assoc, inv_mul_cancel₀ t0.ne', mul_one] at this
  have ccX : Continuous fun x : E2 => Xs η (τ⁻¹ • x) := by
    have ct : Continuous tw := (LipschitzWith.of_dist_le_mul (K := 1) fun s t => by rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]; exact tw_lip s t).continuous
    unfold Xs; fun_prop
  have ccY : Continuous fun x : E2 => (τ⁻¹ • x) 1 := by fun_prop
  refine ⟨one_pos, fun w => ?_, fun w => ?_, fun w => .inl hc, W, .of_forall fun x => ?_, isClosed_empty, measure_empty,
    fun x _ => ⟨FI 2 (Xs η (τ⁻¹ • x)) ((τ⁻¹ • x) 1), ?_⟩, fun x hx => hx.elim, fun x hx => hx.elim, fun w u x y _ _ => ?_, ?_, fun x _ h => ?_, fun ρ => ?_⟩
  · rw [Lb]; linarith
  · show (1:ℝ) ≤ c⁻¹ * 1 * τ; linarith
  · have := norm_sub_le (fderiv ℝ (KT η H τ) x) Jm.toContinuousLinearMap; linarith [nf x]
  · have a := ccX.continuousAt.eventually (Metric.ball_mem_nhds (Xs η (τ⁻¹ • x)) one_pos)
    have b := ccY.continuousAt.eventually (Metric.ball_mem_nhds ((τ⁻¹ • x) 1) one_pos)
    filter_upwards [a, b] with y ha hb w hw
    have hw := hw.trans_eq (NM_b t0 hc c1 w y)
    obtain ⟨p, q⟩ := ga_pos (by linarith : ga η w (τ⁻¹ • y) ≤ 1)
    have ha : |Xs η (τ⁻¹ • x) - Xs η (τ⁻¹ • y)| < 1 := by rw [abs_sub_comm]; exact ha
    have hb : |(τ⁻¹ • x) 1 - (τ⁻¹ • y) 1| < 1 := by rw [abs_sub_comm]; exact hb
    exact mem_FI ((abs_sub_le _ _ _).trans (by linarith)) ((abs_sub_le _ _ _).trans (by linarith))
  · rw [Lb, Lb]; have := norm_nonneg (x-y); nlinarith
  · refine ⟨fun x => if ∃ w : ℤ × ℤ, 0 < (NM t0 hc c1).b w x then τ else 0, fun x => ?_, fun x hx => ?_, ?_⟩
    · dsimp only; split_ifs; exacts [t0.le, le_rfl]
    · dsimp only at hx ⊢
      by_cases k : ∃ w : ℤ × ℤ, 0 < (NM t0 hc c1).b w x
      · obtain ⟨w, hw⟩ := k; exact ⟨w, hw, by rw [if_pos ⟨w, hw⟩]; exact le_rfl⟩
      · rw [if_neg k] at hx; exact absurd hx (lt_irrefl _)
    · filter_upwards [hat_ae hc c1 t0] with x hx
      refine .of_forall fun t => ?_
      have a := norm_sub_le (fderiv ℝ (KT η H τ) t) (fderiv ℝ (KT η H τ) x)
      show _ ≤ c⁻¹ * 1 * (‖t-x‖ + (if ∃ w : ℤ × ℤ, 0 < (NM t0 hc c1).b w x then τ else 0) + (if ∃ w : ℤ × ℤ, 0 < (NM t0 hc c1).b w t then τ else 0))
      rw [if_pos hx]
      have z : 0 ≤ if ∃ w : ℤ × ℤ, 0 < (NM t0 hc c1).b w t then τ else 0 := by split_ifs; exacts [t0.le, le_rfl]
      have n := norm_nonneg (t - x)
      calc _ ≤ c⁻¹ * 1 * τ := by linarith [nf x, nf t]
        _ ≤ _ := by gcongr; linarith
  · obtain ⟨s, r, -, -, k⟩ := plateM (H := H) t0 (off_of t0 hc c1 x h)
    filter_upwards [k] with y hy
    rw [hy.fderiv, k.self_of_nhds.fderiv, sub_self, norm_zero]; positivity
  · set I := FI (|ρ| * τ⁻¹ + 2) 0 0 with hI
    have it : 0 < τ⁻¹ := inv_pos.2 t0
    set g : ℤ × ℤ → ENNReal := {w | ∃ x ∈ box 1 ρ, 1/4 ≤ (NM t0 hc c1).b w x}.indicator (fun w => ENNReal.ofReal (((NM t0 hc c1).A w).t ^ (4 - e) * (NM t0 hc c1).l' w)) with hg
    have z : ∀ w ∉ I, g w = 0 := fun w hw => by
      refine indicator_of_notMem (fun h => hw ?_) _
      obtain ⟨x, hx, h⟩ := h
      have h := h.trans_eq (NM_b t0 hc c1 w x)
      obtain ⟨p, q⟩ := ga_pos (by linarith : ga η w (τ⁻¹ • x) ≤ 1)
      have xx : ∀ i, |x i| ≤ |ρ| → |(τ⁻¹ • x) i| ≤ |ρ| * τ⁻¹ := fun i hi => by
        show |τ⁻¹ * x i| ≤ _; rw [abs_mul, abs_of_pos it, mul_comm]; gcongr
      have x0 := xx 0 (by have := hx.1; rw [one_mul] at this; exact this.trans (le_abs_self ρ))
      have x1 := xx 1 (hx.2.trans (le_abs_self ρ))
      have X := Xs_le h0.le h1.le (τ⁻¹ • x)
      refine mem_FI ?_ ?_
      · have := abs_sub_le 0 (Xs η (τ⁻¹ • x)) (w.1:ℝ); simp only [zero_sub, abs_neg] at this ⊢; linarith
      · have := abs_sub_le 0 ((τ⁻¹ • x) 1) (w.2:ℝ); simp only [zero_sub, abs_neg] at this ⊢; linarith
    have g1 : ∀ w, g w ≤ 1 := fun w => by
      refine (indicator_le_self _ _ w).trans ?_
      show ENNReal.ofReal (τ ^ (4-e) * 1) ≤ 1
      rw [mul_one]; exact ENNReal.ofReal_le_one.2 (rpow_le_one t0.le t1 (by linarith))
    show ∑' w, g w ≤ _
    rw [tsum_eq_sum z]
    calc ∑ w ∈ I, g w ≤ ∑ _w ∈ I, 1 := Finset.sum_le_sum fun w _ => g1 w
      _ = ENNReal.ofReal (I.card : ℝ) := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal ?_
    refine (card_FI (by positivity)).trans ?_
    have sq := sq_abs ρ
    have : (2 * (|ρ| * τ⁻¹ + 2) + 1)^2 ≤ (50 + 8*τ⁻¹^2) * (1 + ρ^2) := by
      have a1 : (2 * (|ρ| * τ⁻¹ + 2) + 1)^2 ≤ 2*(4*(ρ^2*τ⁻¹^2)) + 50 := by
        rw [← sq]; nlinarith [sq_nonneg (2*(|ρ| * τ⁻¹) - 5)]
      have : 0 ≤ ρ^2 := sq_nonneg _; have : 0 ≤ τ⁻¹^2 := sq_nonneg _
      nlinarith
    refine this.trans ?_
    rw [mul_one]; gcongr
/-- the middle of a cell is not reached by the hats, and every point is close to such a middle -/
lemma mid (x : E2) (h0 : 0 < η) (h1 : η < 1) (t0 : 0 < τ) : ∃ y : E2, ‖y - x‖ ≤ 4*τ ∧ ∀ w : ℤ × ℤ, (NM t0 hc c1).b w y ≤ 0 := by
  set j := ⌊(τ⁻¹ • x) 1⌋ with hj
  set i := ⌊Xs η (τ⁻¹ • x)⌋ with hi
  set Y : E2 := pt (i + 1/2 + η * tw (j + 1/2)) (j + 1/2) with hY
  have XY : Xs η Y = i + 1/2 := by simp [Xs, hY, pt]
  refine ⟨τ • Y, ?_, fun w => ?_⟩
  · have e : τ • Y - x = τ • (Y - τ⁻¹ • x) := by rw [smul_sub, smul_smul, mul_inv_cancel₀ t0.ne', one_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos t0, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ t0.le
    have a1 := Int.floor_le ((τ⁻¹ • x) 1); have a2 := Int.lt_floor_add_one ((τ⁻¹ • x) 1)
    have b1 := Int.floor_le (Xs η (τ⁻¹ • x)); have b2 := Int.lt_floor_add_one (Xs η (τ⁻¹ • x))
    rw [← hj] at a1 a2; rw [← hi] at b1 b2
    have t1 := tw_nn (j + 1/2); have t2 := tw_nn ((τ⁻¹ • x) 1)
    have q0 : |(Y - τ⁻¹ • x) 0| ≤ 2 := by
      have : (Y - τ⁻¹ • x) 0 = (i + 1/2 - Xs η (τ⁻¹ • x)) + η * (tw (j+1/2) - tw ((τ⁻¹ • x) 1)) := by simp [Xs, hY, pt]; ring
      rw [this, abs_le]; constructor <;> nlinarith
    have q1 : |(Y - τ⁻¹ • x) 1| ≤ 2 := by
      have : (Y - τ⁻¹ • x) 1 = j + 1/2 - (τ⁻¹ • x) 1 := by simp [hY, pt]
      rw [this, abs_le]; constructor <;> linarith
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [n2]; have := sq_le_sq' (abs_le.1 q0).1 (abs_le.1 q0).2; have := sq_le_sq' (abs_le.1 q1).1 (abs_le.1 q1).2; linarith
  · refine (NM_b t0 hc c1 w _).trans_le ?_
    rw [smul_smul, inv_mul_cancel₀ t0.ne', one_smul]
    have half : ∀ a b : ℤ, (1/2:ℝ) ≤ |(a:ℝ) + 1/2 - b| := fun a b => by
      rcases le_or_gt b a with c | c
      · have : (b:ℝ) ≤ a := by exact_mod_cast c
        exact le_trans (by linarith) (le_abs_self _)
      · have : (a:ℝ) + 1 ≤ b := by exact_mod_cast c
        exact le_trans (by linarith) (neg_le_abs _)
    have Y1 : Y 1 = j + 1/2 := rfl
    by_cases k : |Y 1 - w.2| ≤ 1
    · rw [ga_near k, XY, Y1]; have := half j w.2; have := half i w.1; linarith
    · by_contra q; push Not at q; exact k (ga_pos (by linarith)).1
end Crumple.Mi
