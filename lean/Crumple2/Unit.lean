import Crumple2.Far
/-! # From the construction at unit width to arbitrary width -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple

lemma Fold.BE_scale (F : Fold) (hx : F.x0 = 0) (hy : F.y0 = 0) {M w s : ℝ} (hs : 0 < s) (x : E2) :
    F.BE M (s * w) x = s • F.BE M w (s⁻¹ • x) := by
  have e1 : F.y (s⁻¹ • x) = s⁻¹ * F.y x := by unfold Fold.y; rw [hx, sub_zero, sub_zero, real_inner_smul_left]
  have e2 : F.s (s⁻¹ • x) = s⁻¹ * F.s x := by unfold Fold.s; rw [hx, sub_zero, sub_zero, real_inner_smul_left]
  unfold Fold.BE
  by_cases h : w = 0
  · rw [h, mul_zero, ite_eq_left rfl, ite_eq_left rfl]
    unfold Fold.corner; rw [hy, hx, zero_add, zero_add, e1, sub_zero, sub_zero, map_smul, map_smul]
    by_cases k : 0 ≤ F.y x
    · rw [ite_eq_left k, ite_eq_left (by positivity), smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    · have : ¬ 0 ≤ s⁻¹ * F.y x := by rw [not_le] at *; exact mul_neg_of_pos_of_neg (inv_pos.2 hs) k
      rw [ite_eq_right k, ite_eq_right this, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  · rw [ite_eq_right h, ite_eq_right (mul_ne_zero hs.ne' h), hy, zero_add, zero_add, e1, e2,
      show s⁻¹ * F.y x / w = F.y x / (s * w) by field_simp]
    simp only [smul_add, smul_smul]
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, mul_assoc, mul_assoc]
lemma Fold.hw_scale (F : Fold) (M w s : ℝ) : F.hw M (s * w) = s * F.hw M w := by unfold Fold.hw; ring

/-- the trivial bound of the energy -/
lemma Eo_triv {U : E2 → E3} {K : ℝ} (hU : ∀ᵐ x, ‖fderiv ℝ U x - Jm.toContinuousLinearMap‖ ≤ K) (h : ℝ) (A : Set E2) :
    Eo h U A ≤ ENNReal.ofReal (2 * K) ^ 2 * volume A := by
  unfold Eo
  rw [← setLIntegral_const]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [hU] with x hx
  refine pow_le_pow_left₀ zero_le (eo_le ?_) 2
  filter_upwards [hU] with t ht _
  rw [← sub_sub_sub_cancel_right _ _ Jm.toContinuousLinearMap]
  refine (norm_sub_le _ _).trans ?_; linarith

/-- the scaling by `s` -/
def scl (s : ℝ) (hs : 0 < s) : Sim := ⟨s, hs, .refl ℝ _, 0, .refl ℝ _, 0⟩
lemma scl_z (s : ℝ) (hs : 0 < s) (x : E2) : (scl s hs).z x = s⁻¹ • x := by
  show s⁻¹ • (x - 0) = _; rw [sub_zero]
lemma scl_act (s : ℝ) (hs : 0 < s) (U : E2 → E3) (x : E2) : (scl s hs).act U x = s • U (s⁻¹ • x) := by
  show (0:E3) + s • U ((scl s hs).z x) = _; rw [zero_add, scl_z]
lemma box_scale {l r s : ℝ} (hs : 0 < s) (x : E2) : s⁻¹ • x ∈ box l r ↔ x ∈ box l (s * r) := by
  have : ∀ t a : ℝ, |s⁻¹ * t| ≤ a ↔ |t| ≤ s * a := fun t a => by rw [abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs]
  show (|s⁻¹ * x 0| ≤ _ ∧ |s⁻¹ * x 1| ≤ _) ↔ (|x 0| ≤ _ ∧ |x 1| ≤ _)
  rw [this, this, show s * (l * r) = l * (s * r) by ring]
lemma box_vol {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) : volume (box l r) = ENNReal.ofReal (4 * l * r^2) := by
  have : box l r = {z : E2 | |z 0| ≤ l * r ∧ |z 1| ≤ r} := rfl
  rw [this, vol_box, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

namespace Star
/-- the construction at unit width -/
def _root_.Crumple.UnitStep (M e : ℝ) : Prop :=
  ∀ c > 0, ∀ R0 : ℝ, ∃ R ≥ R0, ∃ C > 0, ∀ (θ l : ℝ) (S : Star) (hS : S.Cls c θ l) (h : ℝ), 0 < h → h ≤ 1 →
    ∃ U : E2 → E3, WIso U ∧ hS.val.Out M 1 (R/2) U ∧
      (∀ᵐ x, ‖fderiv ℝ U x - Jm.toContinuousLinearMap‖ ≤ C * θ) ∧ Eo h U (box l R) ≤ ENNReal.ofReal (C * θ^2 * l * h ^ e)

lemma Val.Out.scale {S : Star} {θ l : ℝ} {h : S.Val θ l} {M r s ω : ℝ} (hs : 0 < s) {U : E2 → E3} (H : h.Out M ω r U) :
    h.Out M (s * ω) (s * r) ((scl s hs).act U) := by
  intro v x hx hb
  have hx' : s⁻¹ • x ∈ S.Sec l v := by
    obtain ⟨α, a, β, b, rfl⟩ := hx
    have := inv_pos.2 hs
    exact ⟨s⁻¹ * α, by positivity, s⁻¹ * β, by positivity, by rw [smul_add, smul_smul, smul_smul]⟩
  have hb' : s⁻¹ • x ∉ box l r := fun k => hb ((box_scale hs x).1 k)
  obtain ⟨o1, o2, o3⟩ := H v _ hx' hb'
  have ey : ∀ w, (h.F w).y (s⁻¹ • x) = s⁻¹ * (h.F w).y x := fun w => by
    show ⟪s⁻¹ • x - 0, _⟫_ℝ = s⁻¹ * ⟪x - 0, _⟫_ℝ
    rw [sub_zero, sub_zero, real_inner_smul_left]
  have eh : ∀ w, (h.F w).hw M (s * ω * S.κ w) = s * (h.F w).hw M (ω * S.κ w) := fun w => by rw [mul_assoc, Fold.hw_scale]
  have eb : ∀ w, (h.F w).BE M (s * ω * S.κ w) x = s • (h.F w).BE M (ω * S.κ w) (s⁻¹ • x) := fun w => by
    rw [mul_assoc]; exact Fold.BE_scale _ rfl rfl hs x
  have le : ∀ w, |(h.F w).y (s⁻¹ • x)| ≤ (h.F w).hw M (ω * S.κ w) ↔ |(h.F w).y x| ≤ (h.F w).hw M (s * ω * S.κ w) := fun w => by
    rw [ey, eh, abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs]
  have lt : ∀ w, (h.F w).hw M (ω * S.κ w) < |(h.F w).y (s⁻¹ • x)| ↔ (h.F w).hw M (s * ω * S.κ w) < |(h.F w).y x| := fun w => by
    rw [← not_le, ← not_le, le]
  rw [le] at o1 o2
  rw [lt, lt] at o3
  rw [scl_act]
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [o1 a b, eb]
  · rw [o2 a b, eb]
  · rw [o3 a b, map_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

theorem _root_.Crumple.good_of_unit {M e : ℝ} (hM : 0 < M) (e1 : 1 ≤ e) (e2 : e < 2) (H : UnitStep M e) : Good M (2 - (2-e)/(3-e)) := by
  have d3 : 0 < 3 - e := by linarith
  set γ := (2-e)/(3-e) with hγ
  have g0 : 0 < γ := div_pos (by linarith) d3
  have g1 : γ < 1 := (div_lt_one d3).2 (by linarith)
  have ge : γ * (3 - e) = 2 - e := div_mul_cancel₀ _ d3.ne'
  refine ⟨γ, g0.le, g1, fun c hc => ?_⟩
  have ic : 0 < c⁻¹ := by positivity
  obtain ⟨R, hR, C, C0, H⟩ := H c hc (max 2 (8 * c⁻¹ * c⁻¹ * c⁻¹ * (36 * M)))
  have R2 : 2 ≤ R := (le_max_left _ _).trans hR
  have R3 : 8 * c⁻¹ * c⁻¹ * c⁻¹ * (36 * M) ≤ R := (le_max_right _ _).trans hR
  have R0 : 0 < R := by linarith
  set δ := (2 * R)⁻¹ with hδ
  have δ0 : 0 < δ := by positivity
  have δR : δ * R = 1/2 := by rw [hδ]; field_simp
  have δ1 : δ ≤ 1 := by nlinarith
  set C1 := c⁻¹ * ((48 * c⁻¹ * c⁻¹ * c⁻¹ / (M * c))^2 * (8 * 1 * (36 * M + 1))) with hC1
  have C10 : 0 < C1 := by positivity
  set q := δ ^ ((2-γ)/(1-γ)) with hq
  have q0 : 0 < q := rpow_pos_of_pos δ0 _
  refine ⟨C + C1 * δ⁻¹ + 16 * C^2 * q⁻¹, by positivity, δ, δ0.le, Or.inr ⟨δ0, by linarith⟩, ?_, fun θ l S hS h hh h1 => ?_⟩
  · have : 4 * c⁻¹ * c⁻¹ * c⁻¹ * (36 * M * δ) = (8 * c⁻¹ * c⁻¹ * c⁻¹ * (36 * M)) * δ / 2 := by ring
    rw [this]; nlinarith
  have t0 := hS.val.θ0; have l0 := hS.val.l0; have l1 := hS.l1
  set s := δ * h^γ with hs
  have hγ0 : 0 < h^γ := rpow_pos_of_pos hh _
  have hγ1 : h^γ ≤ 1 := rpow_le_one hh.le h1 g0.le
  have s0 : 0 < s := by positivity
  have sR : s * R ≤ 1/2 := by rw [← δR, hs]; nlinarith
  obtain ⟨U, U1, U2, U3, U4⟩ := H θ l S hS (min (h/s) 1) (lt_min (by positivity) one_pos) (min_le_right _ _)
  have O := U2.scale s0
  rw [mul_one] at O
  have G : ∀ᵐ x, ‖fderiv ℝ ((scl s s0).act U) x - Jm.toContinuousLinearMap‖ ≤ C * θ := by
    filter_upwards [(scl s s0).z_ae U3] with x hx
    rw [Sim.act_fderiv]; exact hx
  have hp : 0 < h ^ (2-γ) := rpow_pos_of_pos hh _
  refine ⟨(scl s s0).act U, (scl s s0).wiso U1, fun v x hx hb => O v x hx fun k => hb ?_, ?_, ?_⟩
  · have a : s * (R/2) ≤ 1/2 := by linarith [mul_pos s0 R0]
    exact ⟨k.1.trans (mul_le_mul_of_nonneg_left a l0.le), k.2.trans a⟩
  · filter_upwards [G] with x hx
    refine hx.trans (mul_le_mul_of_nonneg_right ?_ t0.le)
    have : 0 ≤ C1 * δ⁻¹ := by positivity
    have : 0 ≤ 16 * C^2 * q⁻¹ := by positivity
    linarith
  · rcases le_or_gt h s with hc1 | hc1
    · rw [min_eq_left ((div_le_one s0).2 hc1)] at U4
      have n : box l 1 ⊆ (scl s s0).z ⁻¹' (box l R) ∪ (box l 1 \ box l (s * R)) := by
        intro x hx
        by_cases k : x ∈ box l (s * R)
        · left; show (scl s s0).z x ∈ box l R; rw [scl_z]; exact (box_scale s0 x).2 k
        · exact Or.inr ⟨hx, k⟩
      refine (Eo_mono n).trans ((Eo_union _ _ _ _).trans ?_)
      have E1 := (scl s s0).Eo_act U1.1 h (box l R)
      have E2 := hS.E_far hc hM s0 (r := s * (R/2)) (by nlinarith) O hh.le (Λ := 1) zero_le_one (by linarith) ((box_meas l 1).diff (box_meas l (s*R))) sdiff_subset (by
        intro x hx t ht k
        refine hx.2 ?_
        rw [Metric.mem_closedBall, dist_eq_norm] at ht
        have c0 : ∀ i, |x i| ≤ |t i| + h := fun i => by
          have a1 : |t i - x i| ≤ h := (PiLp.norm_apply_le (t - x) i).trans ht
          have a2 := abs_sub_abs_le_abs_sub (x i) (t i)
          rw [abs_sub_comm (x i) (t i)] at a2; linarith
        have sR' : s ≤ s * (R/2) := le_mul_of_one_le_right s0.le (by linarith)
        have sl : s * (R/2) ≤ l * (s * (R/2)) := le_mul_of_one_le_left (by positivity) l1
        constructor
        · linarith [c0 0, k.1]
        · linarith [c0 1, k.2])
      refine (add_le_add (E1.trans (mul_le_mul_right U4 _)) E2).trans ?_
      have st : (scl s s0).t = s := rfl
      rw [st, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have p1 : s^2 * (h/s)^e ≤ h^(2-γ) := by
        have : s^2 * (h/s)^e = s^(2-e) * h^e := by
          rw [div_rpow hh.le s0.le, rpow_sub s0, rpow_two]; ring
        rw [this, hs, mul_rpow δ0.le hγ0.le, ← rpow_mul hh.le]
        have e3 : h^(2-γ) = h^(γ*(2-e)) * h^e := by rw [← rpow_add hh]; congr 1; linarith
        rw [e3]
        have : δ^(2-e) ≤ 1 := rpow_le_one δ0.le δ1 (by linarith)
        have a : 0 < h^(γ*(2-e)) * h^e := by positivity
        nlinarith
      have p2 : h^2/s = δ⁻¹ * h^(2-γ) := by rw [hs, rpow_sub hh, rpow_two]; field_simp
      rw [p2]
      have a : 0 ≤ C * θ^2 * l := by positivity
      have := mul_le_mul_of_nonneg_left p1 a
      have : 0 ≤ 16 * C^2 * q⁻¹ * θ^2 * l * h^(2-γ) := by positivity
      nlinarith
    · refine (Eo_triv G h _).trans ?_
      rw [box_vol l0.le zero_le_one, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have k1 : δ < h^(1-γ) := by
        rw [rpow_sub hh, rpow_one, lt_div_iff₀ hγ0]; exact hc1
      have k2 : q ≤ h^(2-γ) := by
        have g1' : 0 < 1 - γ := by linarith
        have := rpow_le_rpow δ0.le k1.le (show 0 ≤ (2-γ)/(1-γ) by apply div_nonneg <;> linarith)
        rwa [← rpow_mul hh.le, mul_div_cancel₀ _ g1'.ne'] at this
      have k3 : 1 ≤ q⁻¹ * h^(2-γ) := by rw [inv_mul_eq_div, one_le_div q0]; exact k2
      have a : 0 ≤ 16 * C^2 * θ^2 * l := by positivity
      have := mul_le_mul_of_nonneg_left k3 a
      have : 0 ≤ (C + C1 * δ⁻¹) * θ^2 * l * h^(2-γ) := by positivity
      nlinarith
end Star
end Crumple
#print axioms Crumple.good_of_unit
