import Crumple2.Net3
/-! # Replacement of all vertices: the energy -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple
open Crumple.Star
namespace Net
variable {c θ : ℝ} {K : E2 → E3} {Λ : Set E2} {N : Net c θ K Λ}
variable {M η : ℝ} {ω : N.W → ℝ} {U : N.W → E2 → E3} {e l : ℝ}
namespace Rpl
variable (R : N.Rpl M η ω U)
include R

/-- energy near one vertex which is large compared with `h` -/
lemma E_vertex (hU : ∀ w, WIso (U w)) (Q : N.Reg e l) {C h ξ : ℝ} (hC : 0 ≤ C) (hh : 0 < h) (hξ : 4 * c⁻¹ * c⁻¹ * ξ ≤ 1/32) {w : N.W} (hw : h ≤ ξ * (N.A w).t)
    (hE : Eo (h/(N.A w).t) (U w) (box (N.l' w) c⁻¹) ≤ ENNReal.ofReal (C * N.θ' w^2 * N.l' w * (h/(N.A w).t)^e)) :
    Eo h (N.new U) {x | 1/4 ≤ N.b w x} ≤ ENNReal.ofReal (C * c⁻¹^2 * θ^2 * h^e) * ENNReal.ofReal ((N.A w).t^(4-e) * N.l' w) := by
  have hc := R.hc
  have ic : 0 < c⁻¹ := by positivity
  have t0 := (N.A w).t0
  have l0 := (N.cb w).val.l0
  have e1 : Eo h (N.new U) {x | 1/4 ≤ N.b w x} = Eo h ((N.A w).act (U w)) {x | 1/4 ≤ N.b w x} := by
    refine Eo_congr hh.le (O := {x | 3/16 < N.b w x}) (isOpen_lt continuous_const (N.b_cont hc w)) (isClosed_le continuous_const (N.b_cont hc w)).measurableSet
      (fun x hx => R.new1 hx) fun x hx t ht => ?_
    have a := N.b_lip hc w t x
    rw [Metric.mem_closedBall, dist_eq_norm] at ht
    have a2 : (N.A w).t⁻¹ * ‖t - x‖ ≤ ξ := by rw [inv_mul_le_iff₀ t0]; linarith
    have a3 := a.trans ((mul_le_mul_of_nonneg_left a2 (by positivity)).trans hξ)
    have a4 := (abs_le.1 a3).1
    have hx' : 1/4 ≤ N.b w x := hx
    show 3/16 < N.b w t; linarith
  have sub : {x | 1/4 ≤ N.b w x} ⊆ (N.A w).z ⁻¹' (box (N.l' w) c⁻¹) := fun x hx => by
    have hx' : 1/4 ≤ N.b w x := hx
    exact (N.cb w).fan_box (by unfold b at hx'; linarith)
  rw [e1]
  refine (Eo_mono sub).trans (((N.A w).Eo_act (hU w).1 h _).trans ((mul_le_mul_right hE _).trans ?_))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have th0 := (N.cb w).val.θ0
  have b1 : N.θ' w^2 ≤ (c⁻¹ * θ * (N.A w).t)^2 := by have := Q.θ_le w; gcongr
  have b2 : (h/(N.A w).t)^e = h^e * (N.A w).t^(-e) := by rw [div_rpow hh.le t0.le, rpow_neg t0.le]; rfl
  have b3 : (N.A w).t^(4-e) = (N.A w).t^4 * (N.A w).t^(-e) := by rw [sub_eq_add_neg, rpow_add t0]; norm_cast
  rw [b2, b3]
  have p1 : 0 < h^e := rpow_pos_of_pos hh _
  have p2 : 0 < (N.A w).t^(-e) := rpow_pos_of_pos t0 _
  calc _ ≤ (N.A w).t^2 * (C * (c⁻¹ * θ * (N.A w).t)^2 * N.l' w * (h^e * (N.A w).t^(-e))) := by gcongr
    _ = _ := by ring

/-- oscillation elsewhere -/
lemma osc_rest (Q : N.Reg e l) {C h ξ : ℝ} (hC0 : 0 ≤ C) (hC : ∀ w, ∀ᵐ x, ‖fderiv ℝ (U w) x - Jm.toContinuousLinearMap‖ ≤ C * N.θ' w) (hh : 0 < h) (hξ0 : 0 < ξ)
    (hξ : 4 * c⁻¹ * c⁻¹ * ξ ≤ 1/32) : ∀ᵐ x, (∀ w, h ≤ ξ * (N.A w).t → N.b w x < 1/4) →
      eo h (N.new U) x ≤ ENNReal.ofReal ((2 * ((C + 12 * c⁻¹ * c⁻¹ * c⁻¹) * c⁻¹) * (c⁻¹ * (2 + ξ⁻¹)) + c⁻¹ * (1 + 2 * (c⁻¹ * (2 + ξ⁻¹)))) * θ * h) := by
  have hc := R.hc
  have ic : 0 < c⁻¹ := by positivity
  have t0 := Q.θ0
  obtain ⟨sz, sz0, sz1, G⟩ := Q.grad
  set C2 := (C + 12 * c⁻¹ * c⁻¹ * c⁻¹) * c⁻¹ with hC2
  have C20 : 0 ≤ C2 := by positivity
  set B := c⁻¹ * (2 + ξ⁻¹) with hB
  have B0 : 0 < B := by positivity
  have gr := R.new_grad Q hC hC0
  filter_upwards [gr, G] with x h1 h2 hx
  by_cases k : ∀ w y, y ∈ Metric.closedBall x h → 0 < N.b w y → (N.A w).t ≤ B * h
  · -- all vertices close to the point are small
    refine eo_le ?_
    have dU : ∀ y ∈ Metric.closedBall x h, ((fderiv ℝ (N.new U) y = fderiv ℝ K y) ∨
        ∃ w, 0 < N.b w y ∧ ‖fderiv ℝ (N.new U) y - fderiv ℝ K y‖ ≤ C2 * θ * (N.A w).t) → ‖fderiv ℝ (N.new U) y - fderiv ℝ K y‖ ≤ C2 * θ * (B * h) := by
      rintro y hy (a | ⟨w, a, b⟩)
      · rw [a, sub_self, norm_zero]; positivity
      · refine b.trans ?_; have := k w y hy a; gcongr
    have ds : ∀ y ∈ Metric.closedBall x h, sz y ≤ B * h := fun y hy => by
      rcases (sz0 y).eq_or_lt with a | a
      · rw [← a]; positivity
      · obtain ⟨w, b, d⟩ := sz1 y a; exact d.trans (k w y hy b)
    have xx : x ∈ Metric.closedBall x h := Metric.mem_closedBall_self hh.le
    filter_upwards [gr, h2] with t h3 h4 ht
    have a1 := dU t ht h3
    have a2 := dU x xx h1
    have a3 := ds t ht
    have a4 := ds x xx
    have a5 : ‖t - x‖ ≤ h := by rw [← dist_eq_norm]; exact ht
    have e : fderiv ℝ (N.new U) t - fderiv ℝ (N.new U) x = (fderiv ℝ (N.new U) t - fderiv ℝ K t) + (fderiv ℝ K t - fderiv ℝ K x) - (fderiv ℝ (N.new U) x - fderiv ℝ K x) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    have a6 : c⁻¹ * θ * (‖t - x‖ + sz x + sz t) ≤ c⁻¹ * θ * (h + B * h + B * h) := by gcongr
    calc _ ≤ C2 * θ * (B * h) + c⁻¹ * θ * (h + B * h + B * h) + C2 * θ * (B * h) := by linarith
      _ = _ := by ring
  · -- all vertices close to the point are large
    push Not at k
    obtain ⟨w0, y0, hy0, b0, tb⟩ := k
    have big : ∀ u y, y ∈ Metric.closedBall x h → 0 < N.b u y → h ≤ ξ * (N.A u).t := fun u y hy hb => by
      have a := Q.grow w0 u y0 y b0 hb
      have a1 : ‖y0 - y‖ ≤ 2 * h := by
        have := dist_triangle_right y0 y x
        rw [Metric.mem_closedBall] at hy hy0; rw [← dist_eq_norm]; linarith
      have a2 : c⁻¹ * (2 * h + ξ⁻¹ * h) < c⁻¹ * ((N.A u).t + 2 * h) := by
        have : B * h = c⁻¹ * (2 * h + ξ⁻¹ * h) := by rw [hB]; ring
        rw [← this]; refine tb.trans_le (a.trans ?_); gcongr
      have a3 := lt_of_mul_lt_mul_left a2 ic.le
      have a4 : ξ⁻¹ * h < (N.A u).t := by linarith
      rw [inv_mul_lt_iff₀ hξ0] at a4; exact a4.le
    have xx : x ∈ Metric.closedBall x h := Metric.mem_closedBall_self hh.le
    have small : ∀ u z, z ∈ Metric.closedBall x h → N.b u z < 3/8 := fun u z hz => by
      by_cases k : 0 < N.b u z
      · have a := big u z hz k
        have a1 := hx u a
        have a2 := N.b_lip hc u z x
        have tu := (N.A u).t0
        have a3 : (N.A u).t⁻¹ * ‖z - x‖ ≤ ξ := by rw [inv_mul_le_iff₀ tu, ← dist_eq_norm]; rw [Metric.mem_closedBall] at hz; linarith
        have a4 := (abs_le.1 (a2.trans ((mul_le_mul_of_nonneg_left a3 (by positivity)).trans hξ))).2
        linarith
      · linarith [not_lt.1 k]
    have noΛ : ∀ z ∈ Metric.closedBall x h, z ∉ Λ := fun z hz hz' => by
      have a := Q.acc1 z hz' y0 w0 b0
      have a1 : ‖z - y0‖ ≤ 2 * h := by
        have := dist_triangle_right z y0 x
        rw [Metric.mem_closedBall] at hz hy0; rw [← dist_eq_norm]; linarith
      have a3 : c⁻¹ * ‖z - y0‖ ≤ c⁻¹ * (2 * h) := by gcongr
      have a4 : B * h = c⁻¹ * (2 * h) + c⁻¹ * ξ⁻¹ * h := by rw [hB]; ring
      have : 0 < c⁻¹ * ξ⁻¹ * h := by positivity
      linarith
    refine eo_le (Eventually.of_forall fun t ht => ?_)
    refine (seg_lip (K := c⁻¹ * θ) fun z hz => ?_).trans ?_
    · have hz' := (convex_closedBall x h).segment_subset xx ht hz
      have a := R.ev2 Q (noΛ z hz') fun u => small u z hz'
      filter_upwards [eventually_eventually_nhds.2 a, Q.smooth z (noΛ z hz') fun u => (small u z hz').le] with z' b1 b2
      rw [Filter.EventuallyEq.fderiv_eq b1, a.fderiv_eq]; exact b2
    · have a5 : ‖t - x‖ ≤ h := by rw [← dist_eq_norm]; exact ht
      have : 0 ≤ (2 * C2 * B + c⁻¹ * (2 * B)) * θ * h := by positivity
      have a6 : c⁻¹ * θ * ‖t - x‖ ≤ c⁻¹ * θ * h := by gcongr
      calc _ ≤ c⁻¹ * θ * h + (2 * C2 * B + c⁻¹ * (2 * B)) * θ * h := by linarith
        _ = _ := by ring

theorem new_energy (hU : ∀ w, WIso (U w)) (Q : N.Reg e l) {C h ξ ρ : ℝ} (hC0 : 0 ≤ C) (hC : ∀ w, ∀ᵐ x, ‖fderiv ℝ (U w) x - Jm.toContinuousLinearMap‖ ≤ C * N.θ' w)
    (hh : 0 < h) (hh1 : h ≤ 1) (he : e ≤ 2) (hl : 0 ≤ l) (hρ : 0 ≤ ρ) (hξ0 : 0 < ξ) (hξ : 4 * c⁻¹ * c⁻¹ * ξ ≤ 1/32)
    (hE : ∀ w, h ≤ ξ * (N.A w).t → Eo (h/(N.A w).t) (U w) (box (N.l' w) c⁻¹) ≤ ENNReal.ofReal (C * N.θ' w^2 * N.l' w * (h/(N.A w).t)^e)) :
    Eo h (N.new U) (box l ρ) ≤ ENNReal.ofReal ((C * c⁻¹^3 * (1 + ρ^2) + 4 * ρ^2 *
      (2 * ((C + 12 * c⁻¹ * c⁻¹ * c⁻¹) * c⁻¹) * (c⁻¹ * (2 + ξ⁻¹)) + c⁻¹ * (1 + 2 * (c⁻¹ * (2 + ξ⁻¹))))^2) * θ^2 * l * h^e) := by
  classical
  have hc := R.hc
  have ic : 0 < c⁻¹ := by positivity
  have t0 := Q.θ0
  set C3 := 2 * ((C + 12 * c⁻¹ * c⁻¹ * c⁻¹) * c⁻¹) * (c⁻¹ * (2 + ξ⁻¹)) + c⁻¹ * (1 + 2 * (c⁻¹ * (2 + ξ⁻¹))) with hC3
  have C30 : 0 ≤ C3 := by positivity
  let P : N.W → Set E2 := fun w => if h ≤ ξ * (N.A w).t then {x | 1/4 ≤ N.b w x} else ∅
  have Pm : ∀ w, MeasurableSet (P w) := fun w => by
    show MeasurableSet (if _ then _ else _)
    split_ifs
    · exact (isClosed_le continuous_const (N.b_cont hc w)).measurableSet
    · exact MeasurableSet.empty
  have Zm : MeasurableSet (⋃ w, P w) := MeasurableSet.iUnion Pm
  have sub : box l ρ ⊆ (box l ρ ∩ ⋃ w, P w) ∪ (box l ρ \ ⋃ w, P w) := by rw [inter_union_sdiff]
  refine (Eo_mono sub).trans ((Eo_union _ _ _ _).trans ?_)
  have p1 : 0 < h^e := rpow_pos_of_pos hh _
  have E1 : Eo h (N.new U) (box l ρ ∩ ⋃ w, P w) ≤ ENNReal.ofReal (C * c⁻¹^3 * (1 + ρ^2) * θ^2 * l * h^e) := by
    rw [inter_iUnion]
    refine (Eo_iUnion _ _ _).trans ?_
    let g : N.W → ENNReal := {w | ∃ x ∈ box l ρ, 1/4 ≤ N.b w x}.indicator (fun w => ENNReal.ofReal ((N.A w).t ^ (4 - e) * N.l' w))
    have one : ∀ w, Eo h (N.new U) (box l ρ ∩ P w) ≤ ENNReal.ofReal (C * c⁻¹^2 * θ^2 * h^e) * g w := fun w => by
      have em : Eo h (N.new U) ∅ = 0 := by unfold Eo; simp
      by_cases k : h ≤ ξ * (N.A w).t
      · have e0 : P w = {x | 1/4 ≤ N.b w x} := ite_eq_left k
        by_cases m : ∃ x ∈ box l ρ, 1/4 ≤ N.b w x
        · have : g w = ENNReal.ofReal ((N.A w).t ^ (4 - e) * N.l' w) := indicator_of_mem (s := {w | ∃ x ∈ box l ρ, 1/4 ≤ N.b w x}) m _
          rw [this, e0]; exact (Eo_mono inter_subset_right).trans (R.E_vertex hU Q hC0 hh hξ k (hE w k))
        · have : box l ρ ∩ P w = ∅ := by
            rw [e0]; exact eq_empty_of_forall_notMem fun x hx => m ⟨x, hx.1, hx.2⟩
          rw [this, em]; exact zero_le
      · have e0 : P w = ∅ := ite_eq_right k
        rw [e0, inter_empty, em]; exact zero_le
    calc _ ≤ ∑' w, ENNReal.ofReal (C * c⁻¹^2 * θ^2 * h^e) * g w := tsum_le_tsum one
      _ ≤ ENNReal.ofReal (C * c⁻¹^2 * θ^2 * h^e) * ENNReal.ofReal (c⁻¹ * l * (1 + ρ^2)) := by
          rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (Q.sum ρ) _
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have E2 : Eo h (N.new U) (box l ρ \ ⋃ w, P w) ≤ ENNReal.ofReal (4 * ρ^2 * C3^2 * θ^2 * l * h^e) := by
    have Am : MeasurableSet (box l ρ \ ⋃ w, P w) := (box_meas l ρ).diff Zm
    calc _ ≤ ∫⁻ x in (box l ρ \ ⋃ w, P w), ENNReal.ofReal (C3 * θ * h)^2 := by
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' Am]
          filter_upwards [R.osc_rest Q hC0 hC hh hξ0 hξ] with x hx hxA
          refine pow_le_pow_left₀ zero_le (hx fun w hw => ?_) 2
          by_contra k
          refine hxA.2 (mem_iUnion.2 ⟨w, ?_⟩)
          show x ∈ (if _ then _ else _)
          rw [ite_eq_left hw]; exact not_lt.1 k
      _ ≤ ENNReal.ofReal (C3 * θ * h)^2 * volume (box l ρ) := by
          rw [setLIntegral_const]; exact mul_le_mul_right (measure_mono sdiff_subset) _
      _ ≤ _ := by
          rw [box_vol hl hρ, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : h^2 ≤ h^e := by
            have := rpow_le_rpow_of_exponent_ge hh hh1 he; rwa [rpow_two] at this
          calc _ = 4 * ρ^2 * C3^2 * θ^2 * l * h^2 := by ring
            _ ≤ _ := by gcongr
  refine (add_le_add E1 E2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); ring
end Rpl
end Net
end Crumple
