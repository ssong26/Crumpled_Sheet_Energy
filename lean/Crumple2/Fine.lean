import Crumple2.FoldTr
/-! # The refinement of one vertex: small center, thin strips, arbitrary box -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple
namespace Star
variable {S : Star} {θ l c : ℝ} {M ω r : ℝ}

lemma F_s (h : S.Val θ l) (v : S.V) (x : E2) : (h.F v).s x * ‖ph l (S.P v)‖ = ⟪x, ph l (S.P v)⟫_ℝ := by
  have : ‖ph l (S.P v)‖ ≠ 0 := norm_ne_zero_iff.2 (h.p0 v)
  show ⟪x - 0, ‖ph l (S.P v)‖⁻¹ • ph l (S.P v)⟫_ℝ * _ = _
  rw [sub_zero, real_inner_smul_right]; field_simp
lemma F_dec (h : S.Val θ l) (v : S.V) (x : E2) : x = (h.F v).s x • (h.F v).e + (h.F v).y x • (h.F v).n := by
  have := (h.F v).decomp x
  have e0 : x - (h.F v).x0 = x := sub_zero x
  rwa [e0] at this
/-- a point of a thin strip off the center is far along the ray -/
lemma CB.strip_s (H : S.CB c θ l) (hc : 0 < c) {v : S.V} (hv : S.real v) {x : E2} {W : ℝ} (hW : W ≤ r)
    (h1 : |(H.val.F v).y x| ≤ W) (hx : x ∉ box l r) : l * c^2 * (r - W) ≤ |(H.val.F v).s x| := by
  have l1 := H.l1; have l0 := H.val.l0
  have p0 : 0 < ‖ph l (S.P v)‖ := norm_pos_iff.2 (H.val.p0 v)
  have ic : 0 < c⁻¹ := by positivity
  have c1 : c ≤ 1 := by
    have a := H.a0 v hv; have b := (H.bd v).1
    have : c * c ≤ 1 := by have := mul_le_mul_of_nonneg_right (a.trans b) hc.le; rwa [inv_mul_cancel₀ hc.ne'] at this
    nlinarith
  have en := (H.val.F v).he
  have nn := (H.val.F v).hn
  have d := F_dec H.val v x
  set s := (H.val.F v).s x
  set y := (H.val.F v).y x
  have co : ∀ i, x i = s * (H.val.F v).e i + y * (H.val.F v).n i := fun i => by
    have := congrArg (fun z : E2 => z i) d; simpa using this
  have n1 : ∀ i, |(H.val.F v).n i| ≤ 1 := fun i => by have := PiLp.norm_apply_le (H.val.F v).n i; rwa [nn] at this
  have e1 : ∀ i, |(H.val.F v).e i| ≤ 1 := fun i => by have := PiLp.norm_apply_le (H.val.F v).e i; rwa [en] at this
  have up : ∀ i, |x i| ≤ |s| * |(H.val.F v).e i| + W := fun i => by
    rw [co i]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul h1 (n1 i) (abs_nonneg _) ((abs_nonneg _).trans h1)
    linarith
  by_contra k
  rw [not_le] at k
  have rW : 0 ≤ r - W := by linarith
  apply hx
  constructor
  · refine (up 0).trans ?_
    have a1 : |s| * |(H.val.F v).e 0| ≤ |s| * 1 := mul_le_mul_of_nonneg_left (e1 0) (abs_nonneg _)
    have a2 : l * c^2 * (r - W) ≤ l * 1 * (r - W) := by gcongr; nlinarith
    have W0 : 0 ≤ W := (abs_nonneg _).trans h1
    nlinarith
  · refine (up 1).trans ?_
    have e2 : |(H.val.F v).e 1| * (l * c) ≤ c⁻¹ := by
      have q : (H.val.F v).e 1 = ‖ph l (S.P v)‖⁻¹ * (S.P v).b := rfl
      have g : l * c ≤ ‖ph l (S.P v)‖ := by
        have := PiLp.norm_apply_le (ph l (S.P v)) 0
        refine le_trans ?_ this
        show _ ≤ |l * (S.P v).a|
        rw [abs_mul, abs_of_pos l0]; exact mul_le_mul_of_nonneg_left (H.a0 v hv) l0.le
      rw [q, abs_mul, abs_of_pos (inv_pos.2 p0)]
      calc _ = (‖ph l (S.P v)‖⁻¹ * (l * c)) * |(S.P v).b| := by ring
        _ ≤ 1 * |(S.P v).b| := by gcongr; rw [inv_mul_le_iff₀ p0, mul_one]; exact g
        _ ≤ _ := by rw [one_mul]; exact (H.bd v).2.1
    have a3 : |s| * |(H.val.F v).e 1| ≤ (l * c^2 * (r - W)) * |(H.val.F v).e 1| := mul_le_mul_of_nonneg_right k.le (abs_nonneg _)
    have a4 : (l * c^2 * (r - W)) * |(H.val.F v).e 1| = (c * (r - W)) * (|(H.val.F v).e 1| * (l * c)) := by ring
    have a5 := mul_le_mul_of_nonneg_left e2 (mul_nonneg hc.le rW)
    have a6 : c * (r - W) * c⁻¹ = r - W := by field_simp
    linarith

/-- points close to a ray lie in one of its two sectors -/
lemma CB.strip_sec' (H : S.CB c θ l) (hc : 0 < c) {v : S.V} {x : E2} {W : ℝ} (h1 : |(H.val.F v).y x| ≤ W)
    (h2 : 4 * c⁻¹ * c⁻¹ * c⁻¹ * l * W ≤ (H.val.F v).s x) : x ∈ S.Sec l v ∨ x ∈ S.Sec l (S.pv v) := by
  have l0 := H.val.l0; have l1 := H.l1
  have p0 : 0 < ‖ph l (S.P v)‖ := norm_pos_iff.2 (H.val.p0 v)
  have ic : 0 < c⁻¹ := by positivity
  have W0 : 0 ≤ W := (abs_nonneg _).trans h1
  have d := F_dec H.val v x
  set s := (H.val.F v).s x
  set y := (H.val.F v).y x
  have s0 : 0 ≤ s := le_trans (by positivity) h2
  have y1 : ‖y • (H.val.F v).n‖ ≤ W := by rw [norm_smul, (H.val.F v).hn, mul_one]; exact h1
  have d2 : ∀ q q' : E2, ∀ a : ℝ, det2 (a • q) q' = a * det2 q q' ∧ det2 q (a • q') = a * det2 q q' := fun q q' a => by constructor <;> simp [det2] <;> ring
  have da : ∀ q q' q'' : E2, det2 (q + q') q'' = det2 q q'' + det2 q' q'' ∧ det2 q'' (q + q') = det2 q'' q + det2 q'' q' := fun q q' q'' => by constructor <;> simp [det2] <;> ring
  have ee : (H.val.F v).e = ‖ph l (S.P v)‖⁻¹ • ph l (S.P v) := rfl
  -- the main estimate
  have key : ∀ (D : ℝ) (q : E2), l * c ≤ D → ‖q‖ ≤ 2 * c⁻¹ * l → W * ‖q‖ ≤ s * (‖ph l (S.P v)‖⁻¹ * D) := fun D q hD hq => by
    have g := H.ph_le hc v
    have a1 : c^2/2 ≤ ‖ph l (S.P v)‖⁻¹ * D := by
      rw [inv_mul_eq_div, le_div_iff₀ p0]
      refine le_trans (mul_le_mul_of_nonneg_left g (by positivity)) (le_trans (le_of_eq ?_) hD)
      field_simp
    have a2 : W * ‖q‖ ≤ W * (2 * c⁻¹ * l) := mul_le_mul_of_nonneg_left hq W0
    have a3 := mul_le_mul h2 a1 (by positivity) s0
    refine a2.trans (le_trans (le_of_eq ?_) a3)
    field_simp; ring
  have dp : det2 (ph l (S.P v)) x = ‖ph l (S.P v)‖ * y := by
    show _ = _ * (H.val.F v).y x
    rw [F_y, ← mul_assoc, mul_inv_cancel₀ p0.ne', one_mul]
  rcases le_total 0 y with k | k
  · left
    rw [sec_iff H.val]
    refine ⟨by rw [dp]; positivity, ?_⟩
    have D0 := mul_le_mul_of_nonneg_left (H.ar v) l0.le
    rw [← det_ph] at D0
    have := key _ _ D0 (H.ph_le hc (S.nx v))
    rw [d, (da _ _ _).1, (d2 _ _ _).1, ee, (d2 _ _ _).1]
    have a := (abs_le.1 ((det_le (y • (H.val.F v).n) (ph l (S.P (S.nx v)))).trans (mul_le_mul_of_nonneg_right y1 (norm_nonneg _)))).1
    linarith
  · right
    rw [sec_iff H.val, nx_pv]
    have as : ∀ p q : E2, det2 p q = - det2 q p := fun p q => by unfold det2; ring
    refine ⟨?_, by rw [as, dp]; nlinarith⟩
    have D0 := mul_le_mul_of_nonneg_left (H.ar (S.pv v)) l0.le
    rw [← det_ph, nx_pv] at D0
    have := key _ _ D0 (H.ph_le hc (S.pv v))
    rw [d, (da _ _ _).2, (d2 _ _ _).2, ee, (d2 _ _ _).2]
    have a := (abs_le.1 ((det_le (ph l (S.P (S.pv v))) (y • (H.val.F v).n)).trans (mul_le_mul_of_nonneg_left y1 (norm_nonneg _)))).1
    linarith

/-- crude energy bound away from the center -/
theorem CB.E_far0 (H : S.CB c θ l) (hc : 0 < c) (hM : 0 < M) (hω : 0 ≤ ω) (hr : 4 * c⁻¹ * c⁻¹ * c⁻¹ * (36 * M * ω) ≤ r) {U : E2 → E3}
    (hU : H.val.Out M ω r U) {h K ρ : ℝ} (hh : 0 ≤ h) (hK : 0 ≤ K) (hG : ∀ᵐ x, ‖fderiv ℝ U x - Jm.toContinuousLinearMap‖ ≤ K) (hρ : 0 ≤ ρ)
    {A : Set E2} (hA : MeasurableSet A) (hAb : A ⊆ box l ρ) (hx : ∀ x ∈ A, ∀ t ∈ Metric.closedBall x h, t ∉ box l r) :
    Eo h U A ≤ ENNReal.ofReal (c⁻¹ * ((2 * K)^2 * (8 * ρ * l * (36 * M * ω + h)))) := by
  have l0 := H.val.l0; have l1 := H.l1
  have ic : 0 < c⁻¹ := by positivity
  set W := 36 * M * ω + h with hW
  have W0 : 0 ≤ W := by positivity
  let Z : Set E2 := (⋃ v, (H.val.F v).strip (2*(l*ρ)) W)
  have Zm : MeasurableSet Z := MeasurableSet.iUnion fun v => Fold.strip_meas _ _ _
  have sub : A ⊆ (⋃ v, (H.val.F v).strip (2*(l*ρ)) W ∩ A) ∪ (A \ Z) := by
    intro x hx
    by_cases a : x ∈ Z
    · obtain ⟨v, hv⟩ := mem_iUnion.1 a
      exact Or.inl (mem_iUnion.2 ⟨v, hv, hx⟩)
    · exact Or.inr ⟨hx, a⟩
  have z : Eo h U (A \ Z) = 0 := by
    refine Eo_zero (hA.diff Zm) fun x hxA => H.osc_zero hc hM hω hr hU (hx x hxA.1) fun v _ => ?_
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
  have each : ∀ v, Eo h U ((H.val.F v).strip (2*(l*ρ)) W ∩ A) ≤ ENNReal.ofReal ((2 * K)^2 * (8 * ρ * l * W)) := by
    intro v
    refine (Eo_triv hG h _).trans ?_
    refine (mul_le_mul_right (measure_mono inter_subset_left) _).trans ?_
    rw [Fold.strip_vol, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); ring
  refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => each v).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := H.card
  change (Fintype.card S.V : ℝ) * _ ≤ _
  gcongr

/-- a star which is one straight fold -/
def Val.Line (h : S.Val θ l) : Prop :=
  ∃ v0 v1, S.real v0 ∧ S.real v1 ∧ (∀ v, S.real v → v = v0 ∨ v = v1) ∧ S.κ v0 = S.κ v1 ∧ (h.F v0).Rev (h.F v1) ∧ ∀ x, h.cone x = (h.F v0).corner x

/-- the relation between the thickness of the strips and the size of the center -/
def Thin (c W r : ℝ) : Prop := 4 * c⁻¹ * c⁻¹ * c⁻¹ * W ≤ r ∧ W < r ∧ 4 * c⁻¹ * c⁻¹ * c⁻¹ * W ≤ c^2 * (r - W)

/-- near a real ray and off the center: one is in a sector of this ray, or on the other side -/
lemma CB.strip_sec (H : S.CB c θ l) (hc : 0 < c) {v : S.V} (hv : S.real v) {x : E2} {W : ℝ} (hT : Thin c W r)
    (h1 : |(H.val.F v).y x| ≤ W) (hx : x ∉ box l r) (hs : 0 ≤ (H.val.F v).s x) : x ∈ S.Sec l v ∨ x ∈ S.Sec l (S.pv v) := by
  refine H.strip_sec' hc h1 ?_
  have a := H.strip_s hc hv hT.2.1.le h1 hx
  rw [abs_of_nonneg hs] at a
  have := mul_le_mul_of_nonneg_left hT.2.2 H.val.l0.le
  linarith

lemma CB.line_out (H : S.CB c θ l) (hc : 0 < c) (hM : 0 < M) (hω : 0 ≤ ω) (hT : Thin c (36 * M * ω) r) {v0 v1 : S.V}
    (r0 : S.real v0) (r1 : S.real v1) (ro : ∀ v, S.real v → v = v0 ∨ v = v1) (hκ : S.κ v0 = S.κ v1) (hR : (H.val.F v0).Rev (H.val.F v1))
    (hC : ∀ x, H.val.cone x = (H.val.F v0).corner x) : H.val.Out M ω r ((H.val.F v0).BE M (ω * S.κ v0)) := by
  have h := H.val
  have B : ∀ v, S.real v → ∀ x, (h.F v0).BE M (ω * S.κ v0) x = (h.F v).BE M (ω * S.κ v) x := fun v hv x => by
    rcases ro v hv with rfl | rfl
    · rfl
    · rw [hR.BE hM.le, hκ]
  have o := H.ok hc r0
  have κn : 0 ≤ ω * S.κ v0 := mul_nonneg hω (hc.le.trans (H.κ0 v0).1)
  have ray0 : ∀ (w : S.V) (α : ℝ), (h.F w).y (α • ph l (S.P w)) = 0 := fun w α => by
    rw [F_y]; have : det2 (ph l (S.P w)) (α • ph l (S.P w)) = 0 := by simp [det2]; ring
    rw [this, mul_zero]
  have W0 : 0 ≤ 36 * M * ω := by positivity
  have x0 : ∀ {x}, x ∉ box l r → x ≠ 0 := by
    rintro x hx rfl
    have := W0.trans hT.2.1.le
    exact hx ⟨by simp; exact mul_nonneg h.l0.le this, by simpa using this⟩
  -- a thin strip meets only the sectors of its ray
  have main : ∀ w, S.real w → ∀ v x, x ∈ S.Sec l v → x ∉ box l r → 0 ≤ (h.F w).s x → |(h.F w).y x| ≤ 36 * M * ω → v = w ∨ v = S.pv w := by
    intro w hw v x hxv hx hs a
    have a0 : ∀ u, |(h.F u).y ((0:ℝ) • ph l (S.P u))| ≤ 36 * M * ω := fun u => by rw [ray0, abs_zero]; exact W0
    rcases H.strip_sec hc hw hT a hx hs with k | k
    · rcases h.near (x0 hx) k hxv with q | ⟨-, q⟩ | ⟨⟨α, -, e⟩, -⟩
      · exact Or.inl q
      · exact Or.inr q
      · exact absurd (H.sep hc k hT.1 a (by rw [e, ray0, abs_zero]; exact W0)) hx
    · rcases h.near (x0 hx) k hxv with q | ⟨⟨α, -, e⟩, -⟩ | ⟨-, q⟩
      · exact Or.inr q
      · exact absurd (H.sep hc k hT.1 (by rw [e, ray0, abs_zero]; exact W0) (by rw [nx_pv]; exact a)) hx
      · left; rw [q, nx_pv]
  intro v x hxv hx
  refine ⟨fun hv _ => B v hv x, fun hv _ => B _ hv x, fun f1 f2 => ?_⟩
  rw [← h.cone_eq hxv, hC]
  refine Fold.BE_far hM κn o ?_
  by_contra k
  rw [not_le] at k
  have kk : ∀ w, S.real w → |(h.F w).y x| < (h.F w).hw M (ω * S.κ w) := fun w hw => by
    rcases ro w hw with rfl | rfl
    · exact k
    · rw [hR.ey, abs_neg]; unfold Fold.hw; rw [hR.φ, ← hκ]; exact k
  have fin : ∀ w, S.real w → 0 ≤ (h.F w).s x → False := fun w hw hs => by
    rcases main w hw v x hxv hx hs ((kk w hw).le.trans (H.hw_le hc hM hω hw)) with q | q
    · rw [q] at f1; exact absurd (f1 hw) (not_lt.2 (kk w hw).le)
    · rw [q, nx_pv] at f2; exact absurd (f2 hw) (not_lt.2 (kk w hw).le)
  rcases le_total 0 ((h.F v0).s x) with q | q
  · exact fin v0 r0 q
  · refine fin v1 r1 ?_
    rw [hR.es]
    have : (h.F v0).s (h.F v1).x0 = 0 := by
      show ⟪(0:E2) - 0, _⟫_ℝ = 0; rw [sub_zero, inner_zero_left]
    linarith

lemma CB.line_grad (H : S.CB c θ l) (hc : 0 < c) (hM : 0 < M) {w : ℝ} (hw : 0 ≤ w) {v : S.V} (r0 : S.real v) :
    ∀ᵐ x, ‖fderiv ℝ ((H.val.F v).BE M w) x - Jm.toContinuousLinearMap‖ ≤ 108 * c⁻¹ * c⁻¹ * c⁻¹ * θ := by
  have o := H.ok hc r0
  filter_upwards [ae_y (H.val.F v)] with x hx
  rw [(Fold.BE_deriv' o hw (Or.inr hx)).fderiv, ← sub_add_sub_cancel _ (H.val.F v).Lm.toContinuousLinearMap]
  refine (norm_add_le _ _).trans ?_
  have a := H.L_le hc (S.pv v)
  have b := H.φ_le hc v
  have d := Fold.D_dist o ((H.val.F v).ang M w x) ((H.val.F v).φ/2)
  rw [← Fold.Lm_D o] at d
  have e := abs_le.1 (Fold.abs_ang (w := w) hM o x)
  have f : |(H.val.F v).ang M w x - (H.val.F v).φ/2| ≤ 2 * (H.val.F v).φ := by rw [abs_le]; constructor <;> linarith [o.pos]
  have a' : ‖(H.val.F v).Lm.toContinuousLinearMap - Jm.toContinuousLinearMap‖ ≤ 12 * c⁻¹ * c⁻¹ * c⁻¹ * θ := a
  linarith

lemma thin_ex (hc : 0 < c) (hr : 0 < r) : ∃ τ > 0, ∀ W, 0 ≤ W → W ≤ τ → Thin c W r := by
  have ic : 0 < c⁻¹ := by positivity
  refine ⟨min (r/2) (min (c^3/4 * r) (c^3/4 * (c^2 * (r/2)))), by positivity, fun W h0 h1 => ?_⟩
  have a := h1.trans (min_le_left _ _)
  have b := h1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d := h1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have e : ∀ t, W ≤ c^3/4 * t → 4 * c⁻¹ * c⁻¹ * c⁻¹ * W ≤ t := fun t ht => by
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans (le_of_eq ?_); field_simp
  refine ⟨e _ b, by linarith, (e _ d).trans ?_⟩
  have := mul_le_mul_of_nonneg_left a (sq_nonneg c)
  nlinarith

set_option maxHeartbeats 1600000 in
/-- the refinement of one vertex -/
theorem _root_.Crumple.fine {M e : ℝ} (hM : 0 < M) (e2 : e < 2) (H : Good M e) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ ∀ c > 0, ∀ η > 0, ∀ ρ > 0, ∀ σ > 0, ∃ C > 0, ∃ δ ≥ 0, ∃ h0 > 0, h0 ≤ 1 ∧
      36 * M * (δ * h0 ^ γ) ≤ σ ∧ ∀ (θ l : ℝ) (S : Star) (hS : S.CB c θ l), (S.Cls c θ l ∨ hS.val.Line) → ∀ h, 0 < h → h ≤ h0 →
        ∃ U : E2 → E3, WIso U ∧ hS.val.Out M (δ * h ^ γ) η U ∧
          (∀ᵐ x, ‖fderiv ℝ U x - Jm.toContinuousLinearMap‖ ≤ C * θ) ∧ Eo h U (box l ρ) ≤ ENNReal.ofReal (C * θ^2 * l * h ^ e) := by
  obtain ⟨γ, g0, g1, H⟩ := H
  refine ⟨γ, g0, g1, fun c hc η hη ρ hρ σ hσ => ?_⟩
  have ic : 0 < c⁻¹ := by positivity
  obtain ⟨C0, hC0, δ0, hδ0, alt, small, H⟩ := H c hc
  obtain ⟨τ, τ0, hτ⟩ := thin_ex hc hη
  obtain ⟨s, s0, s1, s2, s3⟩ : ∃ s > 0, s ≤ 1 ∧ s ≤ η ∧ 36 * M * δ0 * s ≤ min σ τ := by
    refine ⟨min 1 (min η (min σ τ / (36 * M * δ0 + 1))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have : 0 < min σ τ := lt_min hσ τ0
    have a : 0 < 36 * M * δ0 + 1 := by positivity
    calc _ ≤ (36 * M * δ0 + 1) * (min σ τ / (36 * M * δ0 + 1)) := by
          gcongr
          · linarith
          · exact (min_le_right _ _).trans (min_le_right _ _)
      _ = _ := by field_simp
  have g1' : 0 < 1 - γ := by linarith
  set δ := δ0 * s^(1-γ) with hδ
  have sp : 0 < s^(1-γ) := rpow_pos_of_pos s0 _
  have δn : 0 ≤ δ := by positivity
  -- the width in terms of the relative thickness
  have wid : ∀ h, 0 < h → δ * h^γ = s * (δ0 * (h/s)^γ) := fun h hh => by
    rw [hδ, div_rpow hh.le s0.le, rpow_sub s0, rpow_one]; field_simp
  have widle : ∀ h, 0 < h → h ≤ s → 36 * M * (δ * h^γ) ≤ min σ τ := fun h hh hs => by
    rw [wid h hh]
    have : (h/s)^γ ≤ 1 := rpow_le_one (by positivity) ((div_le_one s0).2 hs) g0
    refine le_trans ?_ s3
    calc _ = 36 * M * δ0 * s * (h/s)^γ := by ring
      _ ≤ 36 * M * δ0 * s * 1 := by gcongr
      _ = _ := by ring
  have hΛ : ∀ h, 0 < h → h ≤ s → 0 < δ0 → h ≤ δ0⁻¹ * (δ * h^γ) := fun h hh hs hd => by
    rw [wid h hh]
    have a : h/s ≤ (h/s)^γ := by
      have := rpow_le_rpow_of_exponent_ge (show 0 < h/s by positivity) ((div_le_one s0).2 hs) g1.le
      rwa [rpow_one] at this
    calc h = s * (h/s) := by field_simp
      _ ≤ s * (h/s)^γ := by gcongr
      _ = _ := by field_simp
  set K1 := (48 * c⁻¹ * c⁻¹ * c⁻¹ / (M * c))^2 * (8 * ρ * (36 * M + δ0⁻¹)) with hK1
  have K10 : 0 ≤ K1 := by positivity
  set K3 := (48 * c⁻¹ * c⁻¹ * c⁻¹)^2 * (8 * ρ) with hK3
  have K30 : 0 ≤ K3 := by positivity
  refine ⟨C0 + (c⁻¹ + 1) * K1 * δ⁻¹ + 32 * c⁻¹ * C0^2 * ρ + K3 + 108 * c⁻¹ * c⁻¹ * c⁻¹, by positivity, δ, δn, s/2, by positivity, by linarith,
    (widle _ (by positivity) (by linarith)).trans (min_le_left _ _), fun θ l S hS alt2 h hh hh0 => ?_⟩
  set CC := C0 + (c⁻¹ + 1) * K1 * δ⁻¹ + 32 * c⁻¹ * C0^2 * ρ + K3 + 108 * c⁻¹ * c⁻¹ * c⁻¹ with hCC
  have p1 : 0 ≤ (c⁻¹ + 1) * K1 * δ⁻¹ := by positivity
  have p2 : 0 ≤ 32 * c⁻¹ * C0^2 * ρ := by positivity
  have p3 : 0 ≤ 108 * c⁻¹ * c⁻¹ * c⁻¹ := by positivity
  have t0 := hS.val.θ0; have l0 := hS.val.l0; have l1 := hS.l1
  have hs : h ≤ s := by linarith
  have h1 : h ≤ 1 := hs.trans s1
  have he : 0 < h^e := rpow_pos_of_pos hh _
  have ω0 : 0 ≤ δ * h^γ := by positivity
  -- the two bounds of the energy of the strips
  have b1 : 0 < δ0 → γ ≤ 2 - e → 0 < δ ∧ 0 < δ * h^γ ∧ h^2/(δ * h^γ) ≤ δ⁻¹ * h^e := fun hd hg => by
    have hg0 : 0 < h^γ := rpow_pos_of_pos hh _
    refine ⟨by positivity, by positivity, ?_⟩
    have : h^2/(δ * h^γ) = δ⁻¹ * h^(2-γ) := by rw [rpow_sub hh, rpow_two]; field_simp
    rw [this]
    have := rpow_le_rpow_of_exponent_ge hh h1 (show e ≤ 2 - γ by linarith)
    gcongr
  have b2 : e ≤ 1 → h ≤ h^e := fun he1 => by
    have := rpow_le_rpow_of_exponent_ge hh h1 he1; rwa [rpow_one] at this
  rcases alt2 with hC | ⟨v0, v1, r0, r1, ro, hκ, hR, hL⟩
  · obtain ⟨U, U1, U2, U3, U4⟩ := H θ l S hC (h/s) (by positivity) ((div_le_one s0).2 hs)
    have O : hS.val.Out M (δ * h^γ) (s * (1/2)) ((scl s s0).act U) := by
      have := Val.Out.scale (ω := δ0 * (h/s)^γ) s0 U2
      rwa [← wid h hh] at this
    have G : ∀ᵐ x, ‖fderiv ℝ ((scl s s0).act U) x - Jm.toContinuousLinearMap‖ ≤ C0 * θ := by
      filter_upwards [(scl s s0).z_ae U3] with x hx
      rw [Sim.act_fderiv]; exact hx
    refine ⟨(scl s s0).act U, (scl s s0).wiso U1, fun v x hx hb => O v x hx fun k => hb ?_, ?_, ?_⟩
    · have a : s * (1/2) ≤ η := by linarith
      exact ⟨k.1.trans (mul_le_mul_of_nonneg_left a l0.le), k.2.trans a⟩
    · filter_upwards [G] with x hx
      refine hx.trans (mul_le_mul_of_nonneg_right ?_ t0.le)
      linarith
    · have n : box l ρ ⊆ (scl s s0).z ⁻¹' (box l 1) ∪ (box l ρ \ box l (s * 1)) := by
        intro x hx
        by_cases k : x ∈ box l (s * 1)
        · left; show (scl s s0).z x ∈ box l 1; rw [scl_z]; exact (box_scale s0 x).2 k
        · exact Or.inr ⟨hx, k⟩
      refine (Eo_mono n).trans ((Eo_union _ _ _ _).trans ?_)
      have E1 := (scl s s0).Eo_act U1.1 h (box l 1)
      have off : ∀ x ∈ box l ρ \ box l (s * 1), ∀ t ∈ Metric.closedBall x h, t ∉ box l (s * (1/2)) := by
        intro x hx t ht k
        refine hx.2 ?_
        rw [Metric.mem_closedBall, dist_eq_norm] at ht
        have c0 : ∀ i, |x i| ≤ |t i| + h := fun i => by
          have a1 : |t i - x i| ≤ h := (PiLp.norm_apply_le (t - x) i).trans ht
          have a2 := abs_sub_abs_le_abs_sub (x i) (t i)
          rw [abs_sub_comm (x i) (t i)] at a2; linarith
        have sl : s * (1/2) ≤ l * (s * (1/2)) := le_mul_of_one_le_left (by positivity) l1
        constructor
        · linarith [c0 0, k.1]
        · linarith [c0 1, k.2]
      have sep : 4 * c⁻¹ * c⁻¹ * c⁻¹ * (36 * M * (δ * h^γ)) ≤ s * (1/2) := by
        rw [wid h hh]
        have : (h/s)^γ ≤ 1 := rpow_le_one (by positivity) ((div_le_one s0).2 hs) g0
        calc _ = s * (4 * c⁻¹ * c⁻¹ * c⁻¹ * (36 * M * δ0)) * (h/s)^γ := by ring
          _ ≤ s * (1/2) * 1 := by gcongr
          _ = _ := by ring
      have Am : MeasurableSet (box l ρ \ box l (s * 1)) := (box_meas l ρ).diff (box_meas l _)
      have E2 : Eo h ((scl s s0).act U) (box l ρ \ box l (s * 1)) ≤ ENNReal.ofReal (((c⁻¹ + 1) * K1 * δ⁻¹ + 32 * c⁻¹ * C0^2 * ρ) * θ^2 * l * h^e) := by
        rcases alt with ⟨d0, he1⟩ | ⟨d0, hg⟩
        · refine (hS.E_far0 hc hM ω0 sep O hh.le (by positivity) G hρ.le Am sdiff_subset off).trans (ENNReal.ofReal_le_ofReal ?_)
          have dz : δ = 0 := by rw [hδ, d0, zero_mul]
          rw [dz, inv_zero, mul_zero, zero_mul, mul_zero, zero_add, zero_add]
          have := mul_le_mul_of_nonneg_left (b2 he1) (show 0 ≤ 32 * c⁻¹ * C0^2 * ρ * θ^2 * l by positivity)
          refine le_trans (le_of_eq ?_) this; ring
        · obtain ⟨d1, d2, d3⟩ := b1 d0 hg
          refine (hS.E_far hc hM d2 sep O hh.le hρ.le (hΛ h hh hs d0) Am sdiff_subset off).trans (ENNReal.ofReal_le_ofReal ?_)
          rw [← hK1]
          have := mul_le_mul_of_nonneg_left d3 (show 0 ≤ c⁻¹ * K1 * θ^2 * l by positivity)
          refine this.trans ?_
          have q1 : 0 ≤ K1 * δ⁻¹ * θ^2 * l * h^e := by positivity
          have q2 : 0 ≤ 32 * c⁻¹ * C0^2 * ρ * θ^2 * l * h^e := by positivity
          nlinarith
      refine (add_le_add (E1.trans (mul_le_mul_right U4 _)) E2).trans ?_
      have st : (scl s s0).t = s := rfl
      rw [st, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have p1' : s^2 * (h/s)^e ≤ h^e := by
        have : s^2 * (h/s)^e = s^(2-e) * h^e := by
          rw [div_rpow hh.le s0.le, rpow_sub s0, rpow_two]; ring
        rw [this]
        have : s^(2-e) ≤ 1 := rpow_le_one s0.le s1 (by linarith)
        nlinarith
      have := mul_le_mul_of_nonneg_left p1' (show 0 ≤ C0 * θ^2 * l by positivity)
      have : 0 ≤ (K3 + 108 * c⁻¹ * c⁻¹ * c⁻¹) * θ^2 * l * h^e := by positivity
      rw [hCC]; linarith
  · have κ1 := hS.κ0 v0
    have wn : 0 ≤ δ * h^γ * S.κ v0 := mul_nonneg ω0 (hc.le.trans κ1.1)
    have o := hS.ok hc r0
    have φ0 := o.pos
    have φ1 := hS.φ_le hc v0
    refine ⟨(hS.val.F v0).BE M (δ * h^γ * S.κ v0), BE_wiso hM wn o,
      hS.line_out hc hM ω0 (hτ _ (by positivity) ((widle h hh hs).trans (min_le_right _ _))) r0 r1 ro hκ hR hL, ?_, ?_⟩
    · filter_upwards [hS.line_grad hc hM wn r0] with x hx
      refine hx.trans (mul_le_mul_of_nonneg_right ?_ t0.le)
      linarith
    · have sub : box l ρ ⊆ {x | |(hS.val.F v0).s x| ≤ 2 * (l * ρ)} := fun x hx => by
        have : |(hS.val.F v0).s x| ≤ ‖x‖ := by
          have := abs_real_inner_le_norm (x - (hS.val.F v0).x0) (hS.val.F v0).e
          rw [(hS.val.F v0).he, mul_one] at this
          have e0 : x - (hS.val.F v0).x0 = x := sub_zero x
          rw [e0] at this; unfold Fold.s; rw [e0]; exact this
        refine this.trans ((nle2 x).trans ?_)
        have a := hx.1; have b := hx.2
        have := mul_le_mul_of_nonneg_right l1 hρ.le
        linarith
      refine (Eo_mono sub).trans ?_
      have L0 : 0 ≤ 2 * (l * ρ) := by positivity
      rcases alt with ⟨d0, he1⟩ | ⟨d0, hg⟩
      · have dz : δ = 0 := by rw [hδ, d0, zero_mul]
        rw [dz, zero_mul, zero_mul]
        refine (BE_energy0 hh o L0).trans (ENNReal.ofReal_le_ofReal ?_)
        have a1 : (hS.val.F v0).φ^2 ≤ (48 * c⁻¹ * c⁻¹ * c⁻¹ * θ)^2 := by gcongr
        have a2 : (hS.val.F v0).φ^2 * (4 * (2 * (l * ρ)) * h) ≤ K3 * θ^2 * l * h^e := by
          calc _ ≤ (48 * c⁻¹ * c⁻¹ * c⁻¹ * θ)^2 * (4 * (2 * (l * ρ)) * h^e) := by gcongr; exact b2 he1
            _ = _ := by rw [hK3]; ring
        refine a2.trans ?_
        gcongr
        linarith
      · obtain ⟨d1, d2, d3⟩ := b1 d0 hg
        set ω := δ * h^γ with hω
        have wp : 0 < ω * S.κ v0 := mul_pos d2 (hc.trans_le κ1.1)
        refine (BE_energy hM wp hh o L0).trans (ENNReal.ofReal_le_ofReal ?_)
        have a1 : (hS.val.F v0).φ/M * (h/(ω * S.κ v0)) ≤ (48 * c⁻¹ * c⁻¹ * c⁻¹ * θ)/M * (h/(ω * c)) := by gcongr; exact κ1.1
        have a2 : (hS.val.F v0).hw M (ω * S.κ v0) + h ≤ (36 * M + δ0⁻¹) * ω := by
          have := hS.hw_le hc hM d2.le r0
          have := hΛ h hh hs d0
          linarith
        have a3 : 0 ≤ (hS.val.F v0).hw M (ω * S.κ v0) + h := by
          have := (Fold.WW_pos hM o).le
          unfold Fold.hw; positivity
        calc _ ≤ ((48 * c⁻¹ * c⁻¹ * c⁻¹ * θ)/M * (h/(ω * c)))^2 * (4 * (2 * (l * ρ)) * ((36 * M + δ0⁻¹) * ω)) := by gcongr
          _ = K1 * θ^2 * l * (h^2/ω) := by rw [hK1]; field_simp; ring
          _ ≤ K1 * θ^2 * l * (δ⁻¹ * h^e) := by gcongr
          _ = (K1 * δ⁻¹) * θ^2 * l * h^e := by ring
          _ ≤ _ := by
            gcongr
            have : 0 ≤ c⁻¹ * (K1 * δ⁻¹) := by positivity
            have e : (c⁻¹ + 1) * K1 * δ⁻¹ = c⁻¹ * (K1 * δ⁻¹) + K1 * δ⁻¹ := by ring
            rw [hCC, e]; linarith
end Star
end Crumple
#print axioms Crumple.fine
