import Crumple2.Net2
/-! # Replacement of all vertices: the new map is weakly isometric -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple
open Crumple.Star

/-- gluing across a closed set on which nothing changes -/
lemma lip_half {F : Type*} [NormedAddCommGroup F] {U : E2 → F} {Λ : Set E2} (loc : ∀ x ∉ Λ, ∀ᶠ y in 𝓝 x, ‖U y - U x‖ ≤ ‖y - x‖) {x y : E2} (hy : ContinuousAt U y)
    (hs : ∀ s : ℝ, 0 ≤ s → s < 1 → x + s • (y - x) ∉ Λ) : ‖U y - U x‖ ≤ ‖y - x‖ := by
  have γc : Continuous fun s : ℝ => x + s • (y - x) := by fun_prop
  have e1 : x + (1:ℝ) • (y - x) = y := by module
  have lim : Tendsto (fun s : ℝ => x + s • (y - x)) (𝓝[<] 1) (𝓝 y) := by
    have := γc.tendsto 1; rw [e1] at this; exact this.mono_left nhdsWithin_le_nhds
  have l1 : Tendsto (fun s : ℝ => ‖U (x + s • (y - x)) - U x‖) (𝓝[<] 1) (𝓝 ‖U y - U x‖) := ((hy.tendsto.comp lim).sub_const _).norm
  refine le_of_tendsto l1 ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with s hs'
  have := seg_lip (G := U) (K := 1) (x := x) (y := x + s • (y - x)) (fun z hz => by
    rw [segment_eq_image'] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    have e : x + r • (x + s • (y - x) - x) = x + (r * s) • (y - x) := by module
    simp only [e]
    simpa using loc _ (hs (r*s) (mul_nonneg hr.1 hs'.1.le) (by nlinarith [hr.1, hr.2, hs'.1, hs'.2])))
  refine this.trans ?_
  rw [one_mul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs'.1]
  nlinarith [norm_nonneg (y - x), hs'.2]
lemma lip_across {F : Type*} [NormedAddCommGroup F] {U K : E2 → F} {Λ : Set E2} (hΛ : IsClosed Λ) (loc : ∀ x ∉ Λ, ∀ᶠ y in 𝓝 x, ‖U y - U x‖ ≤ ‖y - x‖)
    (hK : ∀ x y, ‖K y - K x‖ ≤ ‖y - x‖) (he : ∀ x ∈ Λ, U x = K x) (hc : ∀ x ∈ Λ, ContinuousAt U x) (x y : E2) : ‖U y - U x‖ ≤ ‖y - x‖ := by
  set γ : ℝ → E2 := fun s => x + s • (y - x) with hγ
  have γc : Continuous γ := by fun_prop
  have dγ : ∀ s s', ‖γ s' - γ s‖ = |s' - s| * ‖y - x‖ := fun s s' => by
    show ‖x + s' • (y - x) - (x + s • (y - x))‖ = _
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have g0 : γ 0 = x := by simp [hγ]
  have g1 : γ 1 = y := by simp [hγ]
  set Z : Set ℝ := Icc 0 1 ∩ γ ⁻¹' Λ with hZ
  by_cases ne : Z.Nonempty
  swap
  · have := seg_lip (G := U) (K := 1) (x := x) (y := y) (fun z hz => by
      rw [segment_eq_image'] at hz
      obtain ⟨r, hr, rfl⟩ := hz
      simpa using loc _ (fun k => ne ⟨r, hr, k⟩))
    rwa [one_mul] at this
  have Zc : IsCompact Z := isCompact_Icc.inter_right (hΛ.preimage γc)
  obtain ⟨s1, m1, b1⟩ := Zc.exists_isLeast ne
  obtain ⟨s2, m2, b2⟩ := Zc.exists_isGreatest ne
  have h12 : s1 ≤ s2 := b1 m2
  have a1 : ‖U (γ s1) - U x‖ ≤ s1 * ‖y - x‖ := by
    rcases m1.1.1.eq_or_lt with e | e
    · rw [← e, g0, sub_self, norm_zero, zero_mul]
    have := lip_half loc (x := x) (y := γ s1) (hc _ m1.2) (fun s h0 h1 k => by
      have e2 : x + s • (γ s1 - x) = γ (s * s1) := by simp only [hγ]; module
      rw [e2] at k
      have : s * s1 < s1 := by nlinarith
      have := b1 (a := s * s1) ⟨⟨by positivity, by linarith [m1.1.2]⟩, k⟩
      linarith)
    refine this.trans (le_of_eq ?_)
    have := dγ 0 s1; rw [g0, sub_zero, abs_of_pos e] at this; exact this
  have a2 : ‖U (γ s2) - U y‖ ≤ (1 - s2) * ‖y - x‖ := by
    rcases m2.1.2.eq_or_lt with e | e
    · rw [e, g1, sub_self, norm_zero, sub_self, zero_mul]
    have := lip_half loc (x := y) (y := γ s2) (hc _ m2.2) (fun s h0 h1 k => by
      have e2 : y + s • (γ s2 - y) = γ (1 - s * (1 - s2)) := by simp only [hγ]; module
      rw [e2] at k
      have p : 0 < 1 - s2 := by linarith
      have : s * (1 - s2) < 1 - s2 := by nlinarith
      have := b2 (a := 1 - s * (1 - s2)) ⟨⟨by linarith [m2.1.1], by nlinarith⟩, k⟩
      linarith)
    refine this.trans (le_of_eq ?_)
    have := dγ 1 s2; rw [g1, abs_sub_comm, abs_of_pos (by linarith)] at this; exact this
  have a3 : ‖U (γ s2) - U (γ s1)‖ ≤ (s2 - s1) * ‖y - x‖ := by
    rw [he _ m1.2, he _ m2.2]
    refine (hK _ _).trans (le_of_eq ?_)
    rw [dγ, abs_of_nonneg (by linarith)]
  have : U y - U x = -(U (γ s2) - U y) + (U (γ s2) - U (γ s1)) + (U (γ s1) - U x) := by abel
  rw [this]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_neg]; linarith

namespace Net
variable {c θ : ℝ} {K : E2 → E3} {Λ : Set E2} (N : Net c θ K Λ)
/-- regularity of the net -/
structure Reg (e l : ℝ) : Prop where
  θ0 : 0 < θ
  t_le : ∀ w, (N.A w).t ≤ c⁻¹
  θ_le : ∀ w, N.θ' w ≤ c⁻¹ * θ * (N.A w).t
  kind : ∀ w, (N.T w).Cls c (N.θ' w) (N.l' w) ∨ ((N.cb w).val.Line ∧ ∀ v, (N.T w).real v → (N.A w).t ≤ (N.A (N.nb w v)).t)
  Kw : WIso K
  Kg : ∀ᵐ x, ‖fderiv ℝ K x - Jm.toContinuousLinearMap‖ ≤ c⁻¹ * θ
  Λc : IsClosed Λ
  Λ0 : volume Λ = 0
  fin : ∀ x ∉ Λ, ∃ I : Finset N.W, ∀ᶠ y in 𝓝 x, ∀ w, 0 < N.b w y → w ∈ I
  acc : ∀ x ∈ Λ, ∃ A : ℝ, 0 ≤ A ∧ ∀ y w, 0 < N.b w y → (N.A w).t * N.l' w ≤ A * ‖x - y‖
  acc1 : ∀ x ∈ Λ, ∀ y w, 0 < N.b w y → (N.A w).t ≤ c⁻¹ * ‖x - y‖
  grow : ∀ w u x y, 0 < N.b w x → 0 < N.b u y → (N.A w).t ≤ c⁻¹ * ((N.A u).t + ‖x - y‖)
  grad : ∃ sz : E2 → ℝ, (∀ x, 0 ≤ sz x) ∧ (∀ x, 0 < sz x → ∃ w, 0 < N.b w x ∧ sz x ≤ (N.A w).t) ∧
    ∀ᵐ x, ∀ᵐ t, ‖fderiv ℝ K t - fderiv ℝ K x‖ ≤ c⁻¹ * θ * (‖t - x‖ + sz x + sz t)
  smooth : ∀ x ∉ Λ, (∀ w, N.b w x ≤ 3/8) → ∀ᶠ y in 𝓝 x, ‖fderiv ℝ K y - fderiv ℝ K x‖ ≤ c⁻¹ * θ * ‖y - x‖
  /-- the vertices in a window -/
  sum : ∀ ρ : ℝ, ∑' w, {w | ∃ x ∈ box l ρ, 1/4 ≤ N.b w x}.indicator (fun w => ENNReal.ofReal ((N.A w).t ^ (4 - e) * N.l' w)) w ≤ ENNReal.ofReal (c⁻¹ * l * (1 + ρ^2))

variable {N} {M η : ℝ} {ω : N.W → ℝ} {U : N.W → E2 → E3} {e l : ℝ}
lemma Reg.evb (Q : N.Reg e l) (hc : 0 < c) {x : E2} (hx : x ∉ Λ) {r : ℝ} (hr : 0 < r) (h : ∀ w, N.b w x < r) : ∀ᶠ y in 𝓝 x, ∀ w, N.b w y < r := by
  obtain ⟨I, hI⟩ := Q.fin x hx
  have : ∀ᶠ y in 𝓝 x, ∀ w ∈ I, N.b w y < r := by
    rw [Filter.eventually_all_finset]; intro w _
    exact (N.b_cont hc w).continuousAt.eventually_lt continuousAt_const (h w)
  filter_upwards [hI, this] with y h1 h2 w
  by_cases k : 0 < N.b w y
  · exact h2 w (h1 w k)
  · linarith [not_lt.1 k]

open Classical in
/-- the new map -/
def new (N : Net c θ K Λ) (U : N.W → E2 → E3) (x : E2) : E3 := if h : ∃ w, 3/16 < N.b w x then (N.A h.choose).act (U h.choose) x else K x

namespace Rpl
variable (R : N.Rpl M η ω U)
include R
lemma new1 {w : N.W} {x : E2} (h : 3/16 < N.b w x) : N.new U x = (N.A w).act (U w) x := by
  have h' : ∃ w, 3/16 < N.b w x := ⟨w, h⟩
  unfold new; rw [dite_eq_left h']; exact R.agree _ _ h'.choose_spec.le h.le
lemma new2 {x : E2} (h : ∀ w, N.b w x ≤ 3/8) : N.new U x = K x := by
  by_cases k : ∃ w, 3/16 < N.b w x
  · obtain ⟨w, hw⟩ := k
    rw [R.new1 hw]; exact R.eqK hw.le h
  · unfold new; rw [dite_eq_right k]
lemma ev1 {w : N.W} {x : E2} (h : 3/16 < N.b w x) : N.new U =ᶠ[𝓝 x] (N.A w).act (U w) := by
  filter_upwards [continuousAt_const.eventually_lt (N.b_cont R.hc w).continuousAt h] with y hy using R.new1 hy
lemma ev2 (Q : N.Reg e l) {x : E2} (hx : x ∉ Λ) (h : ∀ w, N.b w x < 3/8) : N.new U =ᶠ[𝓝 x] K := by
  filter_upwards [Q.evb R.hc hx (by norm_num) h] with y hy using R.new2 fun w => (hy w).le
lemma loc (Q : N.Reg e l) {x : E2} (hx : x ∉ Λ) : (∃ w, 3/16 < N.b w x ∧ N.new U =ᶠ[𝓝 x] (N.A w).act (U w)) ∨ N.new U =ᶠ[𝓝 x] K := by
  by_cases k : ∃ w, 3/16 < N.b w x
  · obtain ⟨w, hw⟩ := k; exact Or.inl ⟨w, hw, R.ev1 hw⟩
  · push Not at k
    exact Or.inr (R.ev2 Q hx fun w => (k w).trans_lt (by norm_num))

lemma dist_K (hU : ∀ w, WIso (U w)) {w : N.W} {x : E2} (hx : 0 ≤ N.b w x) : ‖(N.A w).act (U w) x - K x‖ ≤ 8 * c⁻¹ * ((N.A w).t * N.l' w) := by
  have H := N.cb w
  have h := H.val
  have hc := R.hc
  have ic : 0 < c⁻¹ := by positivity
  have t0 := (N.A w).t0; have l0 := h.l0; have l1 := H.l1
  have S := R.small w
  set z := (N.A w).z x with hz
  have g1 : h.gau z ≤ 1 := by unfold b at hx; linarith
  have zb := H.fan_box g1
  rw [N.cone w x g1]
  unfold Sim.act
  rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos t0, ← hz]
  set v := h.sec 0
  set p := ph (N.l' w) ((N.T w).P v) with hp
  set q := ph (N.l' w) ((N.T w).P ((N.T w).nx v)) with hq
  set z1 := (1/2:ℝ) • p + (1/2:ℝ) • q with hz1
  have mem : z1 ∈ (N.T w).Sec (N.l' w) v := ⟨1/2, by norm_num, 1/2, by norm_num, rfl⟩
  have gz : h.gau z1 = 1 := by rw [h.gau_eq mem, lg_of h hz1]; norm_num
  have W0 : 0 ≤ 36 * M * ω w := by have := R.ω0 w; have := R.hM; positivity
  have nb : z1 ∉ box (N.l' w) η := fun k => by
    have := H.gau_box hc S.η0 k; have := S.e; rw [gz] at *; linarith
  have d0 : N.l' w * c ≤ det2 p q := by rw [hp, hq, det_ph]; exact mul_le_mul_of_nonneg_left (H.ar v) l0.le
  have p0 : 0 < ‖p‖ := norm_pos_iff.2 (h.p0 v)
  have q0 : 0 < ‖q‖ := norm_pos_iff.2 (h.p0 _)
  have W1 : 36 * M * ω w < c^2/4 := by
    have := S.b'
    have a : 36 * M * ω w = (4 * c⁻¹ * c⁻¹ * (36 * M * ω w)) * (c^2/4) := by field_simp
    rw [a]; have : 0 < c^2/4 := by positivity
    nlinarith
  have far : ∀ r : E2, 0 < ‖r‖ → ‖r‖ ≤ 2 * c⁻¹ * N.l' w → c^2/4 ≤ ‖r‖⁻¹ * (1/2 * det2 p q) := fun r r0 r1 => by
    rw [inv_mul_eq_div, le_div_iff₀ r0]
    refine (mul_le_mul_of_nonneg_left r1 (by positivity)).trans ?_
    have : c^2/4 * (2 * c⁻¹ * N.l' w) = 1/2 * (N.l' w * c) := by field_simp; ring
    rw [this]; linarith
  have o := (R.out w v z1 mem nb).2.2 (fun r => by
      refine ((H.hw_le hc R.hM (R.ω0 w) r).trans_lt W1).trans_le ?_
      rw [F_y, (det2_lin _ _ _ _).1, abs_mul, abs_of_pos (inv_pos.2 p0), abs_of_nonneg (by linarith [mul_pos l0 hc])]
      exact far p p0 (H.ph_le hc v)) (fun r => by
      refine ((H.hw_le hc R.hM (R.ω0 w) r).trans_lt W1).trans_le ?_
      have e : det2 q z1 = - (1/2 * det2 p q) := by rw [hz1]; simp [det2]; ring
      rw [F_y, ← hq, e, abs_mul, abs_of_pos (inv_pos.2 q0), abs_neg, abs_of_nonneg (by linarith [mul_pos l0 hc])]
      exact far q q0 (H.ph_le hc _))
  rw [← h.cone_eq mem] at o
  have b1 : ‖z - z1‖ ≤ 4 * c⁻¹ * N.l' w := by
    have a1 : ‖z‖ ≤ 2 * c⁻¹ * N.l' w := by
      refine (nle2 z).trans ?_
      have := zb.1; have := zb.2
      have := mul_le_mul_of_nonneg_left l1 ic.le
      linarith
    have a2 : ‖z1‖ ≤ 2 * c⁻¹ * N.l' w := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      have := H.ph_le hc v; have := H.ph_le hc ((N.T w).nx v); linarith
    refine (norm_sub_le _ _).trans (by linarith)
  have c1 := (hU w).1.dist_le_mul z z1
  have c2 := h.cone_lip.dist_le_mul z z1
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at c1 c2
  have e : U w z - h.cone z = (U w z - U w z1) - (h.cone z - h.cone z1) := by rw [o]; abel
  have : ‖U w z - h.cone z‖ ≤ 8 * c⁻¹ * N.l' w := by rw [e]; refine (norm_sub_le _ _).trans (by linarith)
  calc _ ≤ (N.A w).t * (8 * c⁻¹ * N.l' w) := mul_le_mul_of_nonneg_left this t0.le
    _ = _ := by ring

theorem new_wiso (Q : N.Reg e l) (hU : ∀ w, WIso (U w)) : WIso (N.new U) := by
  have hc := R.hc
  have ic : 0 < c⁻¹ := by positivity
  have onΛ : ∀ x ∈ Λ, ∀ w, N.b w x ≤ 0 := fun x hx w => by
    by_contra k
    obtain ⟨A, -, hA⟩ := Q.acc x hx
    have := hA x w (not_le.1 k)
    rw [sub_self, norm_zero, mul_zero] at this
    exact absurd this (not_le.2 (mul_pos (N.A w).t0 (N.cb w).val.l0))
  have eΛ : ∀ x ∈ Λ, N.new U x = K x := fun x hx => R.new2 fun w => (onΛ x hx w).trans (by norm_num)
  have Kl : ∀ x y, ‖K y - K x‖ ≤ ‖y - x‖ := fun x y => by
    have := Q.Kw.1.dist_le_mul y x; rwa [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at this
  have Vl : ∀ w x y, ‖(N.A w).act (U w) y - (N.A w).act (U w) x‖ ≤ ‖y - x‖ := fun w x y => by
    have := ((N.A w).wiso (hU w)).1.dist_le_mul y x; rwa [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at this
  have lip := lip_across (U := N.new U) (K := K) Q.Λc (fun x hx => by
      rcases R.loc Q hx with ⟨w, -, k⟩ | k
      · filter_upwards [k] with y hy; rw [hy, k.self_of_nhds]; exact Vl w x y
      · filter_upwards [k] with y hy; rw [hy, k.self_of_nhds]; exact Kl x y) Kl eΛ (fun x hx => by
      obtain ⟨A, A0, hA⟩ := Q.acc x hx
      have bd : ∀ y, ‖N.new U y - K y‖ ≤ 8 * c⁻¹ * (A * ‖x - y‖) := fun y => by
        by_cases k : ∃ w, 3/16 < N.b w y
        · obtain ⟨w, hw⟩ := k
          rw [R.new1 hw]
          refine (R.dist_K hU (by linarith)).trans ?_
          have := hA y w (by linarith)
          gcongr
        · push Not at k
          rw [R.new2 fun w => (k w).trans (by norm_num), sub_self, norm_zero]; positivity
      rw [ContinuousAt, eΛ x hx, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (g := fun y => 8 * c⁻¹ * (A * ‖x - y‖) + ‖y - x‖) (fun y => ?_) ?_
      · have : N.new U y - K x = (N.new U y - K y) + (K y - K x) := by abel
        rw [this]; exact (norm_add_le _ _).trans (add_le_add (bd y) (Kl x y))
      · have : Continuous fun y => 8 * c⁻¹ * (A * ‖x - y‖) + ‖y - x‖ := by fun_prop
        simpa using this.tendsto x)
  have a0 : ∀ᵐ x, x ∉ Λ := by rw [ae_iff]; simpa using Q.Λ0
  have a1 : ∀ᵐ x, ∀ w, ∀ a b : E2, ⟪fderiv ℝ ((N.A w).act (U w)) x a, fderiv ℝ ((N.A w).act (U w)) x b⟫_ℝ = ⟪a, b⟫_ℝ := by
    rw [ae_all_iff]; exact fun w => ((N.A w).wiso (hU w)).2
  refine ⟨LipschitzWith.of_dist_le_mul fun x y => ?_, ?_⟩
  · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]; exact lip y x
  · filter_upwards [a0, a1, Q.Kw.2] with x h0 h1 h2 a b
    rcases R.loc Q h0 with ⟨w, -, k⟩ | k
    · rw [k.fderiv_eq]; exact h1 w a b
    · rw [k.fderiv_eq]; exact h2 a b

/-- distance of the gradients -/
theorem new_grad (Q : N.Reg e l) {C : ℝ} (hC : ∀ w, ∀ᵐ x, ‖fderiv ℝ (U w) x - Jm.toContinuousLinearMap‖ ≤ C * N.θ' w) (hC0 : 0 ≤ C) :
    ∀ᵐ x, (fderiv ℝ (N.new U) x = fderiv ℝ K x) ∨
      ∃ w, 0 < N.b w x ∧ ‖fderiv ℝ (N.new U) x - fderiv ℝ K x‖ ≤ (C + 12 * c⁻¹ * c⁻¹ * c⁻¹) * c⁻¹ * θ * (N.A w).t := by
  have hc := R.hc
  have ic : 0 < c⁻¹ := by positivity
  have a0 : ∀ᵐ x, x ∉ Λ := by rw [ae_iff]; simpa using Q.Λ0
  have a1 : ∀ᵐ x, ∀ w, ‖fderiv ℝ (U w) ((N.A w).z x) - Jm.toContinuousLinearMap‖ ≤ C * N.θ' w := by
    rw [ae_all_iff]; exact fun w => (N.A w).z_ae (P := fun y => ‖fderiv ℝ (U w) y - Jm.toContinuousLinearMap‖ ≤ C * N.θ' w) (hC w)
  have a2 : ∀ᵐ x, ∀ w, ‖fderiv ℝ (N.cb w).val.cone ((N.A w).z x) - Jm.toContinuousLinearMap‖ ≤ 12 * c⁻¹ * c⁻¹ * c⁻¹ * N.θ' w := by
    rw [ae_all_iff]; intro w
    refine (N.A w).z_ae (P := fun y => ‖fderiv ℝ (N.cb w).val.cone y - Jm.toContinuousLinearMap‖ ≤ 12 * c⁻¹ * c⁻¹ * c⁻¹ * N.θ' w) ?_
    filter_upwards [(N.cb w).ae_off] with y hy
    rw [((N.cb w).cone_deriv hy.1 hy.2).fderiv]; exact (N.cb w).L_le hc _
  filter_upwards [a0, a1, a2] with x h0 h1 h2
  rcases R.loc Q h0 with ⟨w, hw, k⟩ | k
  · right
    refine ⟨w, by linarith, ?_⟩
    have kK : K =ᶠ[𝓝 x] (N.A w).act (N.cb w).val.cone := by
      filter_upwards [continuousAt_const.eventually_lt (N.b_cont hc w).continuousAt (show (0:ℝ) < N.b w x by linarith)] with y hy
      exact N.cone w y (by unfold b at hy; linarith)
    rw [k.fderiv_eq, kK.fderiv_eq, Sim.act_fderiv, Sim.act_fderiv, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    refine ((N.A w).op_le _).trans ?_
    rw [← sub_sub_sub_cancel_right _ _ Jm.toContinuousLinearMap]
    refine (norm_sub_le _ _).trans ((add_le_add (h1 w) (h2 w)).trans ?_)
    have := mul_le_mul_of_nonneg_left (Q.θ_le w) (show 0 ≤ C + 12 * c⁻¹ * c⁻¹ * c⁻¹ by positivity)
    linarith
  · left; rw [k.fderiv_eq]
end Rpl
end Net
end Crumple
