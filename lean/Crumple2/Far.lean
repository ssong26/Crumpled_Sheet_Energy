import Crumple2.Sim
/-! # A star whose real rays carry bundles: local form away from the center -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple
namespace Star
variable {S : Star} {θ l c : ℝ}

lemma F_y (h : S.Val θ l) (w : S.V) (x : E2) : (h.F w).y x = ‖ph l (S.P w)‖⁻¹ * det2 (ph l (S.P w)) x := by
  show ⟪x - 0, rot (‖ph l (S.P w)‖⁻¹ • ph l (S.P w))⟫_ℝ = _
  rw [inner2]; simp [rot, pt, det2]; ring
lemma y_sec (h : S.Val θ l) {v : S.V} {x : E2} (hx : x ∈ S.Sec l v) : 0 ≤ (h.F v).y x := by
  rw [F_y]; exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) ((sec_iff h v x).1 hx).1
lemma y_sec' (h : S.Val θ l) {v : S.V} {x : E2} (hx : x ∈ S.Sec l (S.pv v)) : (h.F v).y x ≤ 0 := by
  have := ((sec_iff h _ x).1 hx).2
  rw [nx_pv] at this
  have e : det2 (ph l (S.P v)) x = - det2 x (ph l (S.P v)) := by unfold det2; ring
  rw [F_y, e]; nlinarith [mul_nonneg (inv_nonneg.2 (norm_nonneg (ph l (S.P v)))) this]

/-- the sectors which contain a given point -/
lemma Val.near (h : S.Val θ l) {x : E2} (h0 : x ≠ 0) {v u : S.V} (a : x ∈ S.Sec l v) (a' : x ∈ S.Sec l u) :
    u = v ∨ ((∃ α ≥ (0:ℝ), x = α • ph l (S.P v)) ∧ u = S.pv v) ∨ ((∃ α ≥ (0:ℝ), x = α • ph l (S.P (S.nx v))) ∧ u = S.nx v) := by
  obtain ⟨α, a, β, b, e⟩ := a
  obtain ⟨α', a', β', b', e'⟩ := a'
  have k := h.one v u α a β b α' a' β' b' (e.symm.trans e')
  have n := nx_ne h v
  have n' := nx_ne h u
  have ev : ∀ w, (if v = w then α else 0) + (if S.nx v = w then β else 0) = (if u = w then α' else 0) + (if S.nx u = w then β' else 0) := fun w => by
    have := DFunLike.congr_fun k w
    simpa [Finsupp.single_apply, @eq_comm _ w] using this
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := by rintro rfl; exact h0 (by rw [e, hα]; simp)
    have h1 := ev (S.nx v)
    rw [ite_eq_right n.symm, ite_eq_left rfl, zero_add] at h1
    by_cases c1 : u = S.nx v
    · exact Or.inr (Or.inr ⟨⟨β, b, by rw [e, hα]; simp⟩, c1⟩)
    · by_cases c2 : S.nx u = S.nx v
      · exact Or.inl (S.nx.injective c2)
      · rw [ite_eq_right c1, ite_eq_right c2, add_zero] at h1; exact absurd h1 hβ
  · by_cases hβ : β = 0
    · have h1 := ev v
      rw [ite_eq_left rfl, ite_eq_right n, add_zero] at h1
      by_cases c1 : u = v
      · exact Or.inl c1
      · by_cases c2 : S.nx u = v
        · exact Or.inr (Or.inl ⟨⟨α, a, by rw [e, hβ]; simp⟩, by rw [← c2, pv_nx]⟩)
        · rw [ite_eq_right c1, ite_eq_right c2, add_zero] at h1; exact absurd h1 hα
    · have h1 := ev v
      have h2 := ev (S.nx v)
      rw [ite_eq_left rfl, ite_eq_right n, add_zero] at h1
      rw [ite_eq_right n.symm, ite_eq_left rfl, zero_add] at h2
      by_cases c1 : u = v
      · exact Or.inl c1
      · exfalso
        rw [ite_eq_right c1, zero_add] at h1
        have c2 : S.nx u = v := by by_contra c; rw [ite_eq_right c] at h1; exact hα h1
        rw [c2] at h2
        rw [ite_eq_right (show v ≠ S.nx v from n.symm), add_zero] at h2
        have c3 : u = S.nx v := by by_contra c; rw [ite_eq_right c] at h2; exact hβ h2
        have p := h.ar v; have p' := h.ar u
        rw [c2, c3] at p'; linarith

/-- the strips of the two rays of a sector are disjoint away from the center -/
lemma CB.sep (H : S.CB c θ l) (hc : 0 < c) {v : S.V} {x : E2} (hx : x ∈ S.Sec l v) {W r : ℝ} (hW : 4 * c⁻¹ * c⁻¹ * c⁻¹ * W ≤ r)
    (h1 : |(H.val.F v).y x| ≤ W) (h2 : |(H.val.F (S.nx v)).y x| ≤ W) : x ∈ box l r := by
  have l0 := H.val.l0
  have ic : 0 < c⁻¹ := by positivity
  have W0 : 0 ≤ W := (abs_nonneg _).trans h1
  obtain ⟨α, a, β, b, rfl⟩ := hx
  set p := ph l (S.P v) with hp
  set q := ph l (S.P (S.nx v)) with hq
  have d0 : l * c ≤ det2 p q := by rw [hp, hq, det_ph]; exact mul_le_mul_of_nonneg_left (H.ar v) l0.le
  have dp : 0 < det2 p q := lt_of_lt_of_le (by positivity) d0
  have p0 : 0 < ‖p‖ := norm_pos_iff.2 (H.val.p0 v)
  have q0 : 0 < ‖q‖ := norm_pos_iff.2 (H.val.p0 _)
  rw [F_y, (det2_lin p q α β).1, abs_of_nonneg (by positivity), inv_mul_le_iff₀ p0] at h1
  have e : det2 q (α • p + β • q) = - (α * det2 p q) := by simp [det2]; ring
  rw [F_y, e, mul_neg, abs_neg, abs_of_nonneg (by positivity), inv_mul_le_iff₀ q0] at h2
  have key : ∀ γ n, 0 ≤ γ → n ≤ 2 * c⁻¹ * l → γ * det2 p q ≤ n * W → γ ≤ 2 * c⁻¹ * c⁻¹ * W := fun γ n g hn k => by
    have a1 : γ * (l * c) ≤ 2 * c⁻¹ * l * W := (mul_le_mul_of_nonneg_left d0 g).trans (k.trans (mul_le_mul_of_nonneg_right hn W0))
    have : 2 * c⁻¹ * l * W = (2 * c⁻¹ * c⁻¹ * W) * (l * c) := by field_simp
    rw [this] at a1; exact le_of_mul_le_mul_right a1 (by positivity)
  have b1 := key β _ b (H.ph_le hc v) h1
  have a1 := key α _ a (H.ph_le hc _) h2
  have two : ∀ s s' : ℝ, |s| ≤ c⁻¹ → |s'| ≤ c⁻¹ → |α * s + β * s'| ≤ r := fun s s' hs hs' => by
    refine (abs_add_le _ _).trans (le_trans ?_ hW)
    rw [abs_mul, abs_mul, abs_of_nonneg a, abs_of_nonneg b]
    have := mul_le_mul a1 hs (abs_nonneg _) (by positivity)
    have := mul_le_mul b1 hs' (abs_nonneg _) (by positivity)
    linarith
  obtain ⟨u1, u2, -⟩ := H.bd v
  obtain ⟨w1, w2, -⟩ := H.bd (S.nx v)
  constructor
  · have : (α • p + β • q) 0 = l * (α * (S.P v).a + β * (S.P (S.nx v)).a) := by simp [hp, hq, ph, pt]; ring
    rw [this, abs_mul, abs_of_pos l0]; exact mul_le_mul_of_nonneg_left (two _ _ u1 w1) l0.le
  · have : (α • p + β • q) 1 = α * (S.P v).b + β * (S.P (S.nx v)).b := by simp [hp, hq, ph, pt]
    rw [this]; exact two _ _ u2 w2

lemma CB.ok (H : S.CB c θ l) (hc : 0 < c) {v : S.V} (hv : S.real v) : (H.val.F v).Ok := by
  have := H.fold v hv; have := H.val.θ0
  exact ⟨lt_of_lt_of_le (by positivity) (H.fold v hv).1, by linarith [(H.fold v hv).2]⟩
/-- the fold angles are of order `θ` -/
lemma _root_.Crumple.Fold.φ_le (F : Fold) : F.φ ≤ π/2 * ‖F.Lp.toContinuousLinearMap - F.Lm.toContinuousLinearMap‖ := by
  have a : ‖F.Lp F.n - F.Lm F.n‖ ≤ ‖F.Lp.toContinuousLinearMap - F.Lm.toContinuousLinearMap‖ := by
    have := (F.Lp.toContinuousLinearMap - F.Lm.toContinuousLinearMap).le_opNorm F.n
    rwa [F.hn, mul_one] at this
  have p0 : 0 ≤ F.φ := arccos_nonneg _
  have p1 : F.φ ≤ π := arccos_le_pi _
  have b : (2 * sin (F.φ/2))^2 = ‖F.Lp F.n - F.Lm F.n‖^2 := by
    rw [norm_sub_sq_real, F.Lp.norm_map, F.Lm.norm_map, F.hn, ← Fold.cosφ, Fold.half F]
    linear_combination 4 * (sin_sq_add_cos_sq (F.φ/2))
  have s0 : 0 ≤ sin (F.φ/2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have b' := (sq_eq_sq₀ (by positivity) (norm_nonneg _)).1 b
  have k := mul_le_sin (x := F.φ/2) (by linarith) (by linarith)
  have pp := pi_pos
  have : F.φ = π/2 * (2 * (2/π * (F.φ/2))) := by field_simp
  rw [this]; gcongr; linarith
lemma CB.φ_le (H : S.CB c θ l) (hc : 0 < c) (v : S.V) : (H.val.F v).φ ≤ 48 * c⁻¹ * c⁻¹ * c⁻¹ * θ := by
  refine (Fold.φ_le _).trans ?_
  have t0 := H.val.θ0
  have a := H.L_le hc v
  have b := H.L_le hc (S.pv v)
  have : ‖(H.val.F v).Lp.toContinuousLinearMap - (H.val.F v).Lm.toContinuousLinearMap‖ ≤ 24 * c⁻¹ * c⁻¹ * c⁻¹ * θ := by
    show ‖(H.val.L v).toContinuousLinearMap - (H.val.L (S.pv v)).toContinuousLinearMap‖ ≤ _
    rw [← sub_sub_sub_cancel_right _ _ Jm.toContinuousLinearMap]
    refine (norm_sub_le _ _).trans ?_; linarith
  have p := pi_lt_four
  have : 0 ≤ c⁻¹ * c⁻¹ * c⁻¹ * θ := by positivity
  have pp := pi_pos
  calc _ ≤ 2 * (24 * c⁻¹ * c⁻¹ * c⁻¹ * θ) := mul_le_mul (by linarith) ‹_› (norm_nonneg _) (by norm_num)
    _ = _ := by ring
variable {M ω r : ℝ}
lemma CB.hw_le (H : S.CB c θ l) (hc : 0 < c) (hM : 0 < M) (hω : 0 ≤ ω) {v : S.V} (hv : S.real v) :
    (H.val.F v).hw M (ω * S.κ v) ≤ 36 * M * ω := by
  have o := H.ok hc hv
  have a := Prof.WW_le hM o.pos o.lt
  have b := H.κ0 v
  have := Fold.WW_pos hM o
  unfold Fold.hw
  calc _ ≤ (ω * 1) * (36 * M) := by gcongr; exact b.2
    _ = _ := by ring

/-- local form of the map away from the center -/
theorem CB.loc (H : S.CB c θ l) (hc : 0 < c) (hM : 0 < M) (hω : 0 ≤ ω) (hr : 4 * c⁻¹ * c⁻¹ * c⁻¹ * (36 * M * ω) ≤ r) {U : E2 → E3}
    (hU : H.val.Out M ω r U) {x : E2} (hx : x ∉ box l r) :
    (∃ v, S.real v ∧ |(H.val.F v).y x| ≤ (H.val.F v).hw M (ω * S.κ v) ∧ U =ᶠ[𝓝 x] (H.val.F v).BE M (ω * S.κ v)) ∨
    ∃ v, U =ᶠ[𝓝 x] H.val.L v := by
  have h := H.val
  have ic : 0 < c⁻¹ := by positivity
  have r0 : 0 ≤ r := le_trans (by positivity) hr
  have x0 : x ≠ 0 := by rintro rfl; exact hx ⟨by simp; exact mul_nonneg h.l0.le r0, by simpa using r0⟩
  have ev : ∀ᶠ y in 𝓝 x, ∀ v, y ∈ S.Sec l v → x ∈ S.Sec l v := by
    rw [Filter.eventually_all]; intro v
    by_cases c : x ∈ S.Sec l v
    · exact Eventually.of_forall fun _ _ => c
    · filter_upwards [(sec_closed h v).isOpen_compl.mem_nhds c] with y hy hy' using absurd hy' hy
  have boxc : IsClosed (box l r) := by
    have c0 : Continuous fun z : E2 => z 0 := by fun_prop
    have c1 : Continuous fun z : E2 => z 1 := by fun_prop
    exact (isClosed_le c0.abs continuous_const).inter (isClosed_le c1.abs continuous_const)
  have evb : ∀ᶠ y in 𝓝 x, y ∉ box l r := boxc.isOpen_compl.mem_nhds hx
  -- strict inequalities persist
  have evs : ∀ᶠ y in 𝓝 x, ∀ w, (h.F w).hw M (ω * S.κ w) < |(h.F w).y x| → (h.F w).hw M (ω * S.κ w) < |(h.F w).y y| := by
    rw [Filter.eventually_all]; intro w
    by_cases c : (h.F w).hw M (ω * S.κ w) < |(h.F w).y x|
    · filter_upwards [(isOpen_lt continuous_const (cont_y (h.F w)).abs).mem_nhds c] with y hy _ using hy
    · exact Eventually.of_forall fun _ k => absurd k c
  have κn : ∀ v, 0 ≤ ω * S.κ v := fun v => mul_nonneg hω (hc.le.trans (H.κ0 v).1)
  have z0 : ∀ (L : E2 →ₗᵢ[ℝ] E3) (y : E2), (0:E3) + L (y - 0) = L y := fun L y => by rw [sub_zero, zero_add]
  have ray0 : ∀ (w : S.V) (α : ℝ), (h.F w).y (α • ph l (S.P w)) = 0 := fun w α => by
    rw [F_y]; have : det2 (ph l (S.P w)) (α • ph l (S.P w)) = 0 := by simp [det2]; ring
    rw [this, mul_zero]
  have sepA : ∀ v, x ∈ S.Sec l v → S.real v → S.real (S.nx v) → |(h.F v).y x| ≤ (h.F v).hw M (ω * S.κ v) →
      (h.F (S.nx v)).hw M (ω * S.κ (S.nx v)) < |(h.F (S.nx v)).y x| := fun v hv r1 r2 a => by
    by_contra k
    exact hx (H.sep hc hv hr (a.trans (H.hw_le hc hM hω r1)) ((not_lt.1 k).trans (H.hw_le hc hM hω r2)))
  by_cases A : ∃ v, S.real v ∧ (x ∈ S.Sec l v ∨ x ∈ S.Sec l (S.pv v)) ∧ |(h.F v).y x| ≤ (h.F v).hw M (ω * S.κ v)
  · obtain ⟨v, rv, hv, a⟩ := A
    refine Or.inl ⟨v, rv, a, ?_⟩
    have o := H.ok hc rv
    have aw := a.trans (H.hw_le hc hM hω rv)
    have W0 := (abs_nonneg _).trans aw
    filter_upwards [ev, evb, evs] with y hy hb hs
    have hyu := h.sec_mem y
    set u := h.sec y
    have hxu := hy _ hyu
    have uv : u = v ∨ u = S.pv v := by
      rcases hv with hv | hv
      · rcases h.near x0 hv hxu with k | ⟨-, k⟩ | ⟨⟨α, -, e⟩, -⟩
        · exact Or.inl k
        · exact Or.inr k
        · exact absurd (H.sep hc hv hr aw (by rw [e, ray0, abs_zero]; exact W0)) hx
      · rcases h.near x0 hv hxu with k | ⟨⟨α, -, e⟩, -⟩ | ⟨-, k⟩
        · exact Or.inr k
        · exact absurd (H.sep hc hv hr (by rw [e, ray0, abs_zero]; exact W0) (by rw [nx_pv]; exact aw)) hx
        · left; rw [k, nx_pv]
    rcases uv with e | e
    · rw [e] at hyu hxu
      obtain ⟨o1, -, o3⟩ := hU v y hyu hb
      rcases le_or_gt |(h.F v).y y| ((h.F v).hw M (ω * S.κ v)) with k | k
      · exact o1 rv k
      · rw [o3 (fun _ => k) (fun r2 => hs _ (sepA v hxu rv r2 a)), Fold.BE_far hM (κn v) o k.le, Fold.corner_p (y_sec h hyu)]
        exact (z0 _ _).symm
    · rw [e] at hyu hxu
      obtain ⟨-, o2, o3⟩ := hU (S.pv v) y hyu hb
      rw [nx_pv] at o2 o3
      rcases le_or_gt |(h.F v).y y| ((h.F v).hw M (ω * S.κ v)) with k | k
      · exact o2 rv k
      · have sB : S.real (S.pv v) → (h.F (S.pv v)).hw M (ω * S.κ (S.pv v)) < |(h.F (S.pv v)).y x| := fun r1 => by
          by_contra k'
          exact hx (H.sep hc hxu hr ((not_lt.1 k').trans (H.hw_le hc hM hω r1)) (by rw [nx_pv]; exact aw))
        rw [o3 (fun r1 => hs _ (sB r1)) (fun _ => k), Fold.BE_far hM (κn v) o k.le, Fold.corner_m (y_sec' h hyu)]
        exact (z0 _ _).symm
  · push Not at A
    refine Or.inr ⟨h.sec x, ?_⟩
    filter_upwards [ev, evb, evs] with y hy hb hs
    have hyu := h.sec_mem y
    have hxu := hy _ hyu
    rw [(hU _ y hyu hb).2.2 (fun r1 => hs _ (A _ r1 (Or.inl hxu))) (fun r2 => hs _ (A _ r2 (Or.inr (by rw [pv_nx]; exact hxu))))]
    rw [h.same H.flat ?_ x0 hxu (h.sec_mem x)]
    intro w rw' α ha e
    have : x ∈ S.Sec l w := ⟨α, ha, 0, le_rfl, by rw [e]; simp⟩
    have k := A w rw' (Or.inl this)
    rw [e, ray0, abs_zero] at k
    have := (Fold.WW_pos hM (H.ok hc rw')).le
    exact absurd k (not_lt.2 (mul_nonneg (κn w) this))

/-- no oscillation away from the strips -/
theorem CB.osc_zero (H : S.CB c θ l) (hc : 0 < c) (hM : 0 < M) (hω : 0 ≤ ω) (hr : 4 * c⁻¹ * c⁻¹ * c⁻¹ * (36 * M * ω) ≤ r) {U : E2 → E3}
    (hU : H.val.Out M ω r U) {x : E2} {h : ℝ} (hx : ∀ t ∈ Metric.closedBall x h, t ∉ box l r)
    (far : ∀ v, S.real v → 36 * M * ω + h < |(H.val.F v).y x|) : eo h U x = 0 := by
  refine le_antisymm ?_ zero_le
  rw [← ENNReal.ofReal_zero]
  refine eo_le (Eventually.of_forall fun t ht => ?_)
  refine (seg_lip (K := 0) fun z hz => ?_).trans (by rw [zero_mul])
  have : 0 ≤ h := dist_nonneg.trans ht
  have hz' := (convex_closedBall x h).segment_subset (Metric.mem_closedBall_self this) ht hz
  rcases H.loc hc hM hω hr hU (hx z hz') with ⟨v, rv, a, -⟩ | ⟨v, e⟩
  · exfalso
    have k := y_lip (H.val.F v) z x
    have k' : ‖x - z‖ ≤ h := by rw [← dist_eq_norm, dist_comm]; exact hz'
    have := far v rv
    have := a.trans (H.hw_le hc hM hω rv)
    have := abs_sub_abs_le_abs_sub ((H.val.F v).y x) ((H.val.F v).y z)
    linarith
  · have d : ∀ {z'}, U =ᶠ[𝓝 z'] H.val.L v → fderiv ℝ U z' = (H.val.L v).toContinuousLinearMap := fun e => by
      rw [e.fderiv_eq]; exact (H.val.L v).toContinuousLinearMap.fderiv
    filter_upwards [eventually_eventually_nhds.2 e] with z' hz'
    rw [d hz', d e, sub_self, norm_zero, zero_mul]
/-- oscillation of the gradient away from the center -/
theorem CB.osc_far (H : S.CB c θ l) (hc : 0 < c) (hM : 0 < M) (hω : 0 < ω) (hr : 4 * c⁻¹ * c⁻¹ * c⁻¹ * (36 * M * ω) ≤ r) {U : E2 → E3}
    (hU : H.val.Out M ω r U) {x : E2} {h : ℝ} (hx : ∀ t ∈ Metric.closedBall x h, t ∉ box l r) :
    eo h U x ≤ ENNReal.ofReal (48 * c⁻¹ * c⁻¹ * c⁻¹ * θ / (M * (ω * c)) * h) ∧
    ((∀ v, S.real v → 36 * M * ω + h < |(H.val.F v).y x|) → eo h U x = 0) := by
  have t0 := H.val.θ0
  have ic : 0 < c⁻¹ := by positivity
  set K := 48 * c⁻¹ * c⁻¹ * c⁻¹ * θ / (M * (ω * c)) with hK
  have K0 : 0 ≤ K := by positivity
  have flatc : ∀ {z : E2} {v : S.V}, U =ᶠ[𝓝 z] H.val.L v → ∀ K' ≥ 0, ∀ᶠ z' in 𝓝 z, ‖fderiv ℝ U z' - fderiv ℝ U z‖ ≤ K' * ‖z' - z‖ := by
    intro z v e K' hK'
    have d : ∀ {z'}, U =ᶠ[𝓝 z'] H.val.L v → fderiv ℝ U z' = (H.val.L v).toContinuousLinearMap := fun e => by
      rw [e.fderiv_eq]; exact (H.val.L v).toContinuousLinearMap.fderiv
    filter_upwards [eventually_eventually_nhds.2 e] with z' hz'
    rw [d hz', d e, sub_self, norm_zero]; positivity
  have seg : ∀ t ∈ Metric.closedBall x h, segment ℝ x t ⊆ Metric.closedBall x h := fun t ht => by
    have : 0 ≤ h := dist_nonneg.trans ht
    exact (convex_closedBall x h).segment_subset (Metric.mem_closedBall_self this) ht
  constructor
  · refine eo_le (Eventually.of_forall fun t ht => ?_)
    refine (seg_lip (K := K) fun z hz => ?_).trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact ht) K0)
    rcases H.loc hc hM hω.le hr hU (hx z (seg t ht hz)) with ⟨v, rv, -, e⟩ | ⟨v, e⟩
    · have o := H.ok hc rv
      have w0 : 0 < ω * S.κ v := mul_pos hω (hc.trans_le (H.κ0 v).1)
      filter_upwards [eventually_eventually_nhds.2 e] with z' hz'
      rw [Filter.EventuallyEq.fderiv_eq hz', e.fderiv_eq, (Fold.BE_deriv w0 z').fderiv, (Fold.BE_deriv w0 z).fderiv]
      refine (Fold.D_dist o _ _).trans ((Prof.psi_lip hM o.pos _ _).trans ?_)
      rw [← sub_div, abs_div, abs_of_pos w0]
      have a1 := H.φ_le hc v
      have a2 := y_lip (H.val.F v) z z'
      have a3 : ω * c ≤ ω * S.κ v := mul_le_mul_of_nonneg_left (H.κ0 v).1 hω.le
      have e : K * ‖z' - z‖ = 48 * c⁻¹ * c⁻¹ * c⁻¹ * θ / M * (‖z' - z‖ / (ω * c)) := by rw [hK]; field_simp
      rw [e]
      gcongr
    · exact flatc e K K0
  · intro far
    refine le_antisymm ?_ zero_le
    rw [← ENNReal.ofReal_zero]
    refine eo_le (Eventually.of_forall fun t ht => ?_)
    refine (seg_lip (K := 0) fun z hz => ?_).trans (by rw [zero_mul])
    have hz' := seg t ht hz
    rcases H.loc hc hM hω.le hr hU (hx z hz') with ⟨v, rv, a, -⟩ | ⟨v, e⟩
    · exfalso
      have k := y_lip (H.val.F v) z x
      have k' : ‖x - z‖ ≤ h := by rw [← dist_eq_norm, dist_comm]; exact hz'
      have := far v rv
      have := a.trans (H.hw_le hc hM hω.le rv)
      have := abs_sub_abs_le_abs_sub ((H.val.F v).y x) ((H.val.F v).y z)
      linarith
    · exact flatc e 0 le_rfl

/-- energy away from the center -/
theorem CB.E_far (H : S.CB c θ l) (hc : 0 < c) (hM : 0 < M) (hω : 0 < ω) (hr : 4 * c⁻¹ * c⁻¹ * c⁻¹ * (36 * M * ω) ≤ r) {U : E2 → E3}
    (hU : H.val.Out M ω r U) {h : ℝ} (hh : 0 ≤ h) {Λ ρ : ℝ} (hρ : 0 ≤ ρ) (hhω : h ≤ Λ * ω) {A : Set E2} (hA : MeasurableSet A) (hAb : A ⊆ box l ρ)
    (hx : ∀ x ∈ A, ∀ t ∈ Metric.closedBall x h, t ∉ box l r) :
    Eo h U A ≤ ENNReal.ofReal (c⁻¹ * ((48 * c⁻¹ * c⁻¹ * c⁻¹ / (M * c))^2 * (8 * ρ * (36 * M + Λ))) * θ^2 * l * (h^2/ω)) := by
  have l0 := H.val.l0; have t0 := H.val.θ0; have l1 := H.l1
  have ic : 0 < c⁻¹ := by positivity
  set W := 36 * M * ω + h with hW
  have W0 : 0 ≤ W := by positivity
  set K := 48 * c⁻¹ * c⁻¹ * c⁻¹ * θ / (M * (ω * c)) with hK
  let Z : Set E2 := (⋃ v, (H.val.F v).strip (2*(l*ρ)) W)
  have Zm : MeasurableSet Z := MeasurableSet.iUnion fun v => Fold.strip_meas _ _ _
  have sub : A ⊆ (⋃ v, (H.val.F v).strip (2*(l*ρ)) W ∩ A) ∪ (A \ Z) := by
    intro x hx
    by_cases a : x ∈ Z
    · obtain ⟨v, hv⟩ := mem_iUnion.1 a
      exact Or.inl (mem_iUnion.2 ⟨v, hv, hx⟩)
    · exact Or.inr ⟨hx, a⟩
  have z : Eo h U (A \ Z) = 0 := by
    refine Eo_zero (hA.diff Zm) fun x hxA => (H.osc_far hc hM hω hr hU (hx x hxA.1)).2 fun v _ => ?_
    by_contra k
    refine hxA.2 (mem_iUnion.2 ⟨v, ?_, not_lt.1 k⟩)
    have : |(H.val.F v).s x| ≤ ‖x‖ := by
      have := abs_real_inner_le_norm (x - (H.val.F v).x0) (H.val.F v).e
      rw [(H.val.F v).he, mul_one] at this
      have e0 : x - (H.val.F v).x0 = x := sub_zero x
      rw [e0] at this; unfold Fold.s; rw [e0]; exact this
    refine this.trans ((nle2 x).trans ?_)
    have a := (hAb hxA.1).1; have b := (hAb hxA.1).2
    have := mul_le_mul_of_nonneg_right l1 hρ
    linarith
  refine (Eo_mono sub).trans ((Eo_union _ _ _ _).trans ?_)
  rw [z, add_zero]
  refine (Eo_iUnion _ _ _).trans ?_
  rw [tsum_fintype]
  have each : ∀ v, Eo h U ((H.val.F v).strip (2*(l*ρ)) W ∩ A) ≤ ENNReal.ofReal ((K * h)^2 * (8 * ρ * l * W)) := by
    intro v
    refine (Eo_const (m := K * h) ((Fold.strip_meas _ _ _).inter hA) fun x hxA => (H.osc_far hc hM hω hr hU (hx x hxA.2)).1).trans ?_
    refine (mul_le_mul_right (measure_mono inter_subset_left) _).trans ?_
    rw [Fold.strip_vol, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); ring
  refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => each v).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have w1 : W ≤ (36 * M + Λ) * ω := by rw [hW]; linarith
  calc _ ≤ c⁻¹ * ((K * h)^2 * (8 * ρ * l * ((36 * M + Λ) * ω))) := by
        have := H.card
        change (Fintype.card S.V : ℝ) * _ ≤ _
        gcongr
    _ = _ := by rw [hK]; field_simp
end Star
end Crumple
