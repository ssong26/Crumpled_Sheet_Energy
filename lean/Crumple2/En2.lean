import Crumple2.Bun2
/-! # Oscillation of the gradient in the sup sense, and the energy of a bundle -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple

/-- essential oscillation of the gradient on the ball of radius `h` -/
def eo (h : ℝ) (U : E2 → E3) (x : E2) : ℝ≥0∞ :=
  essSup (fun t => ‖fderiv ℝ U t - fderiv ℝ U x‖ₑ) (volume.restrict (Metric.closedBall x h))
def Eo (h : ℝ) (U : E2 → E3) (A : Set E2) : ℝ≥0∞ := ∫⁻ x in A, eo h U x ^ 2

lemma eo_le {h m : ℝ} {U : E2 → E3} {x : E2} (H : ∀ᵐ t, t ∈ Metric.closedBall x h → ‖fderiv ℝ U t - fderiv ℝ U x‖ ≤ m) :
    eo h U x ≤ ENNReal.ofReal m := by
  refine essSup_le_of_ae_le _ ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
  filter_upwards [H] with t ht hm
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (ht hm)
lemma le_eo (h : ℝ) (U : E2 → E3) (x : E2) : ∀ᵐ t, t ∈ Metric.closedBall x h → ‖fderiv ℝ U t - fderiv ℝ U x‖ₑ ≤ eo h U x := by
  have := ENNReal.ae_le_essSup (μ := volume.restrict (Metric.closedBall x h)) (fun t => ‖fderiv ℝ U t - fderiv ℝ U x‖ₑ)
  rwa [ae_restrict_iff' Metric.isClosed_closedBall.measurableSet] at this
lemma eo_le2 {h : ℝ} {U : E2 → E3} (hU : LipschitzWith 1 U) (x : E2) : eo h U x ≤ ENNReal.ofReal 2 :=
  eo_le (Eventually.of_forall fun t _ => osc_bdd hU x t)
/-- the mean square oscillation is controlled by the essential one -/
lemma oscs_le_eo {h : ℝ} (hh : 0 < h) {U : E2 → E3} (hU : LipschitzWith 1 U) (x : E2) :
    ENNReal.ofReal (oscs h U x) ≤ ENNReal.ofReal V1 * eo h U x ^ 2 := by
  have ft : eo h U x ≠ ⊤ := ((eo_le2 hU x).trans_lt ENNReal.ofReal_lt_top).ne
  have := oscs_le_of (m := (eo h U x).toReal) hh (U := U) (x := x) (by
    filter_upwards [le_eo h U x] with t ht hm
    rw [← toReal_eNorm]; exact ENNReal.toReal_mono ft (ht hm))
  refine (ENNReal.ofReal_le_ofReal this).trans ?_
  rw [ENNReal.ofReal_mul V1_nn, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ft]
lemma oscs_int {h : ℝ} (hh : 0 < h) {U : E2 → E3} (hU : LipschitzWith 1 U) (A : Set E2) :
    ∫⁻ x in A, ENNReal.ofReal (oscs h U x) ≤ ENNReal.ofReal V1 * Eo h U A := by
  unfold Eo; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun x => oscs_le_eo hh hU x

lemma Eo_mono {h : ℝ} {U : E2 → E3} {A B : Set E2} (hAB : A ⊆ B) : Eo h U A ≤ Eo h U B := lintegral_mono_set hAB
lemma Eo_union (h : ℝ) (U : E2 → E3) (A B : Set E2) : Eo h U (A ∪ B) ≤ Eo h U A + Eo h U B := lintegral_union_le _ _ _
lemma Eo_iUnion {ι : Type*} [Countable ι] (h : ℝ) (U : E2 → E3) (A : ι → Set E2) : Eo h U (⋃ i, A i) ≤ ∑' i, Eo h U (A i) :=
  lintegral_iUnion_le _ _
lemma Eo_const {h m : ℝ} {U : E2 → E3} {A : Set E2} (hA : MeasurableSet A) (H : ∀ x ∈ A, eo h U x ≤ ENNReal.ofReal m) :
    Eo h U A ≤ ENNReal.ofReal m ^ 2 * volume A := by
  unfold Eo
  calc _ ≤ ∫⁻ _ in A, ENNReal.ofReal m ^ 2 := setLIntegral_mono' hA fun x hx => pow_le_pow_left₀ (zero_le) (H x hx) 2
    _ = _ := by rw [setLIntegral_const]
lemma Eo_zero {h : ℝ} {U : E2 → E3} {A : Set E2} (hA : MeasurableSet A) (H : ∀ x ∈ A, eo h U x = 0) : Eo h U A = 0 := by
  have := Eo_const (m := 0) hA (fun x hx => by rw [H x hx]; simp) (h := h) (U := U)
  simpa using this

/-- locality -/
lemma eo_congr {h : ℝ} (hh : 0 ≤ h) {U V : E2 → E3} {O : Set E2} (hO : IsOpen O) (e : EqOn U V O) {x : E2} (hx : Metric.closedBall x h ⊆ O) :
    eo h U x = eo h V x := by
  have f : ∀ t ∈ O, fderiv ℝ U t = fderiv ℝ V t := fun t ht => (e.eventuallyEq_of_mem (hO.mem_nhds ht)).fderiv_eq
  refine essSup_congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
  exact Eventually.of_forall fun t ht => by simp only [f t (hx ht), f x (hx (Metric.mem_closedBall_self hh))]
lemma Eo_congr {h : ℝ} (hh : 0 ≤ h) {U V : E2 → E3} {O A : Set E2} (hO : IsOpen O) (hA : MeasurableSet A) (e : EqOn U V O)
    (hx : ∀ x ∈ A, Metric.closedBall x h ⊆ O) : Eo h U A = Eo h V A :=
  setLIntegral_congr_fun hA fun x hxA => by simp only [eo_congr hh hO e (hx x hxA)]

/-- the strip along a fold -/
def Fold.strip (F : Fold) (L r : ℝ) : Set E2 := {x | |F.s x| ≤ L ∧ |F.y x| ≤ r}
def Fold.co (F : Fold) (x : E2) : E2 := pt (F.s x) (F.y x)
lemma Fold.co_iso (F : Fold) : Isometry F.co := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Fold.nsq F (x - y), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have a : ∀ v : E2, ⟪x - F.x0, v⟫_ℝ - ⟪y - F.x0, v⟫_ℝ = ⟪x - y, v⟫_ℝ := fun v => by rw [← inner_sub_left]; congr 1; abel
  simp [Fold.co, pt, Fold.s, Fold.y, a, sq_abs]
lemma vol_box (L r : ℝ) : volume {z : E2 | |z 0| ≤ L ∧ |z 1| ≤ r} = ENNReal.ofReal (2*L) * ENNReal.ofReal (2*r) := by
  have e : {z : E2 | |z 0| ≤ L ∧ |z 1| ≤ r} = (WithLp.ofLp : E2 → (Fin 2 → ℝ)) ⁻¹' (Set.univ.pi fun i => Icc (-(![L, r] i)) (![L, r] i)) := by
    ext z; simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, Fin.forall_fin_two, abs_le, mem_Icc]; rfl
  rw [e, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage (MeasurableSet.univ_pi fun i => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  rw [Fin.prod_univ_two, Real.volume_Icc, Real.volume_Icc]; congr 2 <;> simp <;> ring
/-- the flat reference embedding -/
def Jm : E2 →ₗᵢ[ℝ] E3 where
  toFun v := !₂[v 0, v 1, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    show ∑ i, ‖(!₂[v 0, v 1, 0] : E3) i‖^2 = _
    simp [Fin.sum_univ_three]
/-- coordinates along a unit vector -/
def frm (e : E2) (he : ‖e‖ = 1) : E2 ≃ₗᵢ[ℝ] E2 where
  toFun v := pt ⟪v, e⟫_ℝ ⟪v, rot e⟫_ℝ
  invFun z := z 0 • e + z 1 • rot e
  map_add' x y := by ext i; fin_cases i <;> simp [pt, inner_add_left]
  map_smul' c x := by ext i; fin_cases i <;> simp [pt, real_inner_smul_left]
  left_inv v := (rot_decomp he v).symm
  right_inv z := by
    have a : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    have b : ⟪rot e, rot e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, rot_norm, he, one_pow]
    have c := rot_inner e
    have d : ⟪rot e, e⟫_ℝ = 0 := by rw [real_inner_comm, c]
    simp only [inner_add_left, real_inner_smul_left, a, b, c, d]
    rw [← pt_eta z]; congr 1 <;> simp [pt]
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have := Fold.nsq ⟨0, 0, e, Jm, Jm, he, rfl⟩ v
    rw [this, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    show ‖⟪v, e⟫_ℝ‖^2 + ‖⟪v, rot e⟫_ℝ‖^2 = _
    simp [sq_abs, Fold.n]
lemma Fold.strip_vol (F : Fold) (L r : ℝ) : volume (F.strip L r) = ENNReal.ofReal (2*L) * ENNReal.ofReal (2*r) := by
  rw [← vol_box]
  have h1 := (measurePreserving_sub_right (volume : Measure E2) F.x0)
  have h2 := (frm F.e F.he).measurePreserving.comp h1
  have : F.strip L r = (fun x => frm F.e F.he (x - F.x0)) ⁻¹' {z : E2 | |z 0| ≤ L ∧ |z 1| ≤ r} := rfl
  rw [this]
  refine h2.measure_preimage ?_
  have c0 : Continuous fun z : E2 => z 0 := by fun_prop
  have c1 : Continuous fun z : E2 => z 1 := by fun_prop
  exact (((isClosed_le c0.abs continuous_const).inter (isClosed_le c1.abs continuous_const)).measurableSet).nullMeasurableSet

lemma cont_y (F : Fold) : Continuous F.y := continuous_iff_continuousAt.2 fun x => (Fold.y_deriv x).continuousAt
lemma cont_s (F : Fold) : Continuous F.s := continuous_iff_continuousAt.2 fun x => (Fold.s_deriv x).continuousAt
lemma Fold.strip_meas (F : Fold) (L r : ℝ) : MeasurableSet (F.strip L r) :=
  ((isClosed_le (cont_s F).abs continuous_const).inter (isClosed_le (cont_y F).abs continuous_const)).measurableSet
lemma y_lip (F : Fold) (x t : E2) : |F.y t - F.y x| ≤ ‖t - x‖ := by
  have e : F.y t - F.y x = ⟪t - x, F.n⟫_ℝ := by unfold Fold.y; rw [← inner_sub_left]; congr 1; abel
  rw [e]; refine (abs_real_inner_le_norm _ _).trans ?_; rw [F.hn, mul_one]

/-- energy of a bundle per length -/
lemma BE_energy {F : Fold} {M w h L : ℝ} (hM : 0 < M) (hw : 0 < w) (hh : 0 < h) (hF : F.Ok) (hL : 0 ≤ L) :
    Eo h (F.BE M w) {x | |F.s x| ≤ L} ≤ ENNReal.ofReal ((F.φ/M * (h/w))^2 * (4 * L * (F.hw M w + h))) := by
  have wp := Fold.WW_pos hM hF
  have hwp : 0 ≤ F.hw M w := by unfold Fold.hw; positivity
  have sub : {x | |F.s x| ≤ L} ⊆ F.strip L (F.hw M w + h) ∪ {x | F.hw M w + h < |F.y x|} := by
    intro x hx
    rcases le_or_gt |F.y x| (F.hw M w + h) with a | a
    · exact Or.inl ⟨hx, a⟩
    · exact Or.inr a
  refine (Eo_mono sub).trans ((Eo_union _ _ _ _).trans ?_)
  have z : Eo h (F.BE M w) {x | F.hw M w + h < |F.y x|} = 0 := by
    refine Eo_zero (isOpen_lt continuous_const (cont_y F).abs).measurableSet fun x hx => ?_
    refine le_antisymm ?_ zero_le
    rw [← ENNReal.ofReal_zero]
    refine eo_le (Eventually.of_forall fun t ht => ?_)
    have hx' : F.hw M w + h < |F.y x| := hx
    have k := y_lip F x t
    have k' : ‖t - x‖ ≤ h := by rw [← dist_eq_norm]; exact ht
    -- same side, outside the strip
    have side : Prof.psi M F.φ (F.y t / w) = Prof.psi M F.φ (F.y x / w) := by
      have hd : 0 ≤ Prof.dd M F.φ := (by positivity : (0:ℝ) ≤ 4*M/15).trans (Prof.dd_ge hM.le hF.pos hF.lt)
      unfold Fold.hw at hx'
      rw [abs_le] at k
      rcases le_total 0 (F.y x) with a | a
      · rw [abs_of_nonneg a] at hx'
        rw [Prof.psi4 hM hd ((le_div_iff₀ hw).2 (by linarith [k.1])), Prof.psi4 hM hd ((le_div_iff₀ hw).2 (by linarith))]
      · rw [abs_of_nonpos a] at hx'
        have e : ∀ z, F.y z ≤ -(w * Prof.WW M F.φ) → Prof.psi M F.φ (F.y z / w) = F.φ/2 := fun z hz => by
          have := Prof.psi_odd (φ := F.φ) hM.le (-(F.y z / w))
          have h4 := Prof.psi4 (φ := F.φ) hM hd (y := -(F.y z / w)) (by rw [← neg_div, le_div_iff₀ hw]; linarith)
          rw [neg_neg, h4, neg_neg] at this; exact this
        rw [e t (by linarith [k.2]), e x (by linarith)]
    rw [(Fold.BE_deriv hw t).fderiv, (Fold.BE_deriv hw x).fderiv, side, sub_self, norm_zero]
  rw [z, add_zero]
  refine (Eo_const (m := F.φ/M * (h/w)) (F.strip_meas _ _) fun x _ => eo_le (Eventually.of_forall fun t ht => ?_)).trans ?_
  · rw [(Fold.BE_deriv hw t).fderiv, (Fold.BE_deriv hw x).fderiv]
    refine (Fold.D_dist hF _ _).trans ((Prof.psi_lip hM hF.pos _ _).trans ?_)
    have := hF.pos
    gcongr
    rw [← sub_div, abs_div, abs_of_pos hw]
    gcongr
    refine (y_lip F x t).trans ?_
    rw [← dist_eq_norm]; exact ht
  · have := hF.pos
    rw [F.strip_vol, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); ring
lemma ae_y (F : Fold) : ∀ᵐ x, F.y x ≠ 0 := by
  have h : ∀ L : ℕ, volume (F.strip L 0) = 0 := fun L => by rw [F.strip_vol]; simp
  have : volume {x | F.y x = 0} = 0 := by
    refine measure_mono_null (t := ⋃ L : ℕ, F.strip L 0) (fun x hx => ?_) (measure_iUnion_null h)
    obtain ⟨n, hn⟩ := exists_nat_ge |F.s x|
    exact mem_iUnion.2 ⟨n, hn, by rw [show F.y x = 0 from hx, abs_zero]⟩
  rw [ae_iff]; simpa using this
/-- energy of a sharp fold per length -/
lemma BE_energy0 {F : Fold} {M h L : ℝ} (hh : 0 < h) (hF : F.Ok) (hL : 0 ≤ L) :
    Eo h (F.BE M 0) {x | |F.s x| ≤ L} ≤ ENNReal.ofReal (F.φ^2 * (4 * L * h)) := by
  have sub : {x | |F.s x| ≤ L} ⊆ {x | F.y x = 0} ∪ ((F.strip L h ∩ {x | F.y x ≠ 0}) ∪ {x | h < |F.y x|}) := by
    intro x hx
    rcases le_or_gt |F.y x| h with a | a
    · by_cases b : F.y x = 0
      · exact Or.inl b
      · exact Or.inr (Or.inl ⟨⟨hx, a⟩, b⟩)
    · exact Or.inr (Or.inr a)
  refine (Eo_mono sub).trans ((Eo_union _ _ _ _).trans ?_)
  have z0 : Eo h (F.BE M 0) {x | F.y x = 0} = 0 := setLIntegral_measure_zero _ _ (by simpa [ae_iff] using ae_y F)
  have fd : ∀ x, F.y x ≠ 0 → fderiv ℝ (F.BE M 0) x = Fold.D F (F.ang M 0 x) := fun x hx =>
    (Fold.BE_deriv' hF le_rfl (Or.inr hx)).fderiv
  have z : Eo h (F.BE M 0) {x | h < |F.y x|} = 0 := by
    refine Eo_zero (isOpen_lt continuous_const (cont_y F).abs).measurableSet fun x hx => ?_
    refine le_antisymm ?_ zero_le
    rw [← ENNReal.ofReal_zero]
    refine eo_le (Eventually.of_forall fun t ht => ?_)
    have hx' : h < |F.y x| := hx
    have k := y_lip F x t
    have k' : ‖t - x‖ ≤ h := by rw [← dist_eq_norm]; exact ht
    rw [abs_le] at k
    have x0 : F.y x ≠ 0 := by intro e; rw [e, abs_zero] at hx'; linarith
    have side : F.y t ≠ 0 ∧ F.ang M 0 t = F.ang M 0 x := by
      unfold Fold.ang; rw [ite_eq_left rfl, ite_eq_left rfl]
      rcases le_total 0 (F.y x) with a | a
      · rw [abs_of_nonneg a] at hx'
        have : 0 < F.y t := by linarith [k.1]
        rw [ite_eq_left this, ite_eq_left (by linarith)]; exact ⟨this.ne', rfl⟩
      · rw [abs_of_nonpos a] at hx'
        have : F.y t < 0 := by linarith [k.2]
        rw [ite_eq_right (not_lt.2 this.le), ite_eq_right (not_lt.2 a)]; exact ⟨this.ne, rfl⟩
    rw [fd t side.1, fd x x0, side.2, sub_self, norm_zero]
  refine (add_le_add_right (Eo_union _ _ _ _) _).trans ?_
  rw [z0, z, zero_add, add_zero]
  have p := hF.pos
  refine (Eo_const (m := F.φ) ((F.strip_meas _ _).inter ((isClosed_singleton.preimage (cont_y F)).isOpen_compl.measurableSet)) fun x hx => eo_le ?_).trans ?_
  · filter_upwards [ae_y F] with t ht _
    rw [fd t ht, fd x hx.2]
    refine (Fold.D_dist hF _ _).trans ?_
    unfold Fold.ang; rw [ite_eq_left rfl, ite_eq_left rfl]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · refine (mul_le_mul_right (measure_mono inter_subset_left) _).trans ?_
    rw [F.strip_vol, ← ENNReal.ofReal_pow p.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); ring

/-- an isometric derivative almost everywhere -/
lemma WIso.of {U : E2 → E3} (h : LipschitzWith 1 U) (hd : ∀ᵐ x, ∀ v, ‖fderiv ℝ U x v‖ = ‖v‖) : WIso U := by
  refine ⟨h, ?_⟩
  filter_upwards [hd] with x hx a b
  exact (LinearMap.toLinearIsometry (fderiv ℝ U x).toLinearMap (AddMonoidHomClass.isometry_of_norm _ hx)).inner_map_map a b
lemma BE_wiso {F : Fold} {M w : ℝ} (hM : 0 < M) (hw : 0 ≤ w) (hF : F.Ok) : WIso (F.BE M w) :=
  WIso.of (Fold.BE_lip hM hw hF) (by
    filter_upwards [ae_y F] with x hx v
    rw [(Fold.BE_deriv' hF hw (Or.inr hx)).fderiv, Fold.D_iso hF])
end Crumple
