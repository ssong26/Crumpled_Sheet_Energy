import Crumple.Lens

/-! # The width function of a smoothed crease -/

open Real Set Filter Topology
noncomputable section
namespace Crumple

local notation "st" => Real.smoothTransition

def sg (t : ℝ) : ℝ := t * (1 - st (8*t - 1)) + st (8*t - 1) / 4
/-- `tau t = t` near `0`, `1-t` near `1`, constant in the middle -/
def tau (t : ℝ) : ℝ := 4 * sg t * sg (1 - t)

lemma smooth_sg : ContDiff ℝ (⊤:ℕ∞) sg := by
  have h : ContDiff ℝ (⊤:ℕ∞) fun t : ℝ => st (8*t - 1) := contDiff_st.comp (by fun_prop)
  unfold sg
  exact (contDiff_id.mul (contDiff_const.sub h)).add (h.div_const 4)
lemma smooth_tau : ContDiff ℝ (⊤:ℕ∞) tau := by
  unfold tau
  exact (contDiff_const.mul smooth_sg).mul (smooth_sg.comp (by fun_prop))

lemma sg_big {t : ℝ} (h : 1/4 ≤ t) : sg t = 1/4 := by
  unfold sg; rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring
lemma sg_bd {t : ℝ} (h : 0 < t) (h' : t ≤ 1/4) : t ≤ sg t ∧ sg t ≤ 2*t := by
  have a := Real.smoothTransition.nonneg (8*t-1)
  have b := Real.smoothTransition.le_one (8*t-1)
  unfold sg
  refine ⟨by nlinarith, ?_⟩
  by_cases h2 : t ≤ 1/8
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; linarith
  · push Not at h2; nlinarith

lemma tau_mid {t : ℝ} (h : 1/4 ≤ t) (h' : t ≤ 3/4) : tau t = 1/4 := by
  unfold tau; rw [sg_big h, sg_big (by linarith)]; norm_num
lemma tau_symm (t : ℝ) : tau (1 - t) = tau t := by unfold tau; rw [sub_sub_cancel]; ring

/-- `tau` is comparable with the distance to the ends -/
lemma tau_bd {t : ℝ} (h : 0 < t) (h' : t < 1) : min t (1-t) / 2 ≤ tau t ∧ tau t ≤ 2 * min t (1-t) := by
  wlog H : t ≤ 1/2 generalizing t with K
  · have := K (t := 1-t) (by linarith) (by linarith) (by linarith)
    rwa [tau_symm, sub_sub_cancel, min_comm] at this
  rw [min_eq_left (by linarith)]
  by_cases h2 : t ≤ 1/4
  · have := sg_bd h h2
    unfold tau; rw [sg_big (t := 1-t) (by linarith)]; constructor <;> linarith [this.1, this.2]
  · push Not at h2; rw [tau_mid h2.le (by linarith)]; constructor <;> linarith

lemma tau_pos {t : ℝ} (h : 0 < t) (h' : t < 1) : 0 < tau t := by
  have := (tau_bd h h').1
  have : 0 < min t (1-t) := lt_min h (by linarith)
  linarith
lemma tau_le_one {t : ℝ} (h : 0 < t) (h' : t < 1) : tau t ≤ 1 := by
  have := (tau_bd h h').2
  have : min t (1-t) ≤ 1/2 := by rcases le_total t (1/2) with h | h
                                 · exact (min_le_left _ _).trans h
                                 · exact (min_le_right _ _).trans (by linarith)
  linarith

def tau1 := deriv tau
def tau2 := deriv tau1
def tau3 := deriv tau2
lemma smooth_tau1 : ContDiff ℝ (⊤:ℕ∞) tau1 := smooth_deriv smooth_tau
lemma smooth_tau2 : ContDiff ℝ (⊤:ℕ∞) tau2 := smooth_deriv smooth_tau1
lemma smooth_tau3 : ContDiff ℝ (⊤:ℕ∞) tau3 := smooth_deriv smooth_tau2

def g0 (t : ℝ) : ℝ := tau t ^ (3/4:ℝ)
def g1 (t : ℝ) : ℝ := 3/4 * (tau1 t * tau t ^ (-(1/4):ℝ))
def g2 (t : ℝ) : ℝ := 3/4 * (tau2 t * tau t ^ (-(1/4):ℝ) - 1/4 * (tau1 t ^2 * tau t ^ (-(5/4):ℝ)))
def g3 (t : ℝ) : ℝ := 3/4 * (tau3 t * tau t ^ (-(1/4):ℝ) - 1/4 * (tau2 t * tau1 t * tau t ^ (-(5/4):ℝ))
  - 1/4 * (2 * tau1 t * tau2 t * tau t ^ (-(5/4):ℝ) - 5/4 * (tau1 t ^3 * tau t ^ (-(9/4):ℝ))))

section
variable {t : ℝ}
lemma dtau_rpow (h : 0 < t) (h' : t < 1) (q q' : ℝ) (hq : q - 1 = q') :
    HasDerivAt (fun t => tau t ^ q) (tau1 t * q * tau t ^ q') t := by
  subst hq
  exact (hasDerivAt_d smooth_tau t).rpow_const (Or.inl (tau_pos h h').ne')

lemma dg0 (h : 0 < t) (h' : t < 1) : HasDerivAt g0 (g1 t) t := by
  refine (dtau_rpow h h' (3/4) (-(1/4)) (by norm_num)).congr_deriv ?_
  unfold g1; ring
lemma dg1 (h : 0 < t) (h' : t < 1) : HasDerivAt g1 (g2 t) t := by
  refine (((hasDerivAt_d smooth_tau1 t).mul (dtau_rpow h h' (-(1/4)) (-(5/4)) (by norm_num))).const_mul (3/4)).congr_deriv ?_
  unfold g2 tau2; ring
lemma dg2 (h : 0 < t) (h' : t < 1) : HasDerivAt g2 (g3 t) t := by
  have a := (hasDerivAt_d smooth_tau2 t).mul (dtau_rpow h h' (-(1/4)) (-(5/4)) (by norm_num))
  have b := ((hasDerivAt_d smooth_tau1 t).pow 2).mul (dtau_rpow h h' (-(5/4)) (-(9/4)) (by norm_num))
  refine ((a.sub (b.const_mul (1/4))).const_mul (3/4)).congr_deriv ?_
  unfold g3; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
  show _ = _
  rw [show deriv tau2 t = tau3 t from rfl, show deriv tau1 t = tau2 t from rfl]; ring
end

/-- bounds of the profile in terms of `tau` -/
theorem g_bounds : ∃ M : ℝ, 1 ≤ M ∧ ∀ t, 0 < t → t < 1 →
    |g1 t| ≤ M * tau t ^ (-(1/4):ℝ) ∧ |g0 t * g2 t| ≤ M * tau t ^ (-(1/2):ℝ) ∧
    |g0 t ^ 2 * g3 t| ≤ M * tau t ^ (-(3/4):ℝ) := by
  have c1 := smooth_tau1.continuous.abs
  have c2 := smooth_tau2.continuous.abs
  have c3 := smooth_tau3.continuous.abs
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((c1.add (c2.add c3)).continuousOn)
  set M := max K 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  refine ⟨4 * M^3, by nlinarith [pow_le_pow_right₀ hM1 (show 0 ≤ 3 by norm_num)], fun t h h' => ?_⟩
  have hb := (hK t ⟨h.le, h'.le⟩)
  have a1 := abs_nonneg (tau1 t); have a2 := abs_nonneg (tau2 t); have a3 := abs_nonneg (tau3 t)
  have hb' : |tau1 t| + (|tau2 t| + |tau3 t|) ≤ M := ((le_abs_self _).trans hb).trans (le_max_left _ _)
  have b1 : |tau1 t| ≤ M := by linarith
  have b2 : |tau2 t| ≤ M := by linarith
  have b3 : |tau3 t| ≤ M := by linarith
  have p := tau_pos h h'
  have p1 := tau_le_one h h'
  have hM0 : 0 ≤ M := by linarith
  have M2 : M ≤ M^2 := by nlinarith
  have M3 : M^2 ≤ M^3 := by nlinarith [sq_nonneg M]
  have pr : ∀ {y z m n : ℝ}, |y| ≤ m → |z| ≤ n → |y*z| ≤ m*n := fun {y z m n} h1 h2 => by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have mono : ∀ {a b : ℝ}, b ≤ a → tau t ^ a ≤ tau t ^ b := fun hab =>
    Real.rpow_le_rpow_of_exponent_ge p p1 hab
  have nn : ∀ a : ℝ, 0 ≤ tau t ^ a := fun a => Real.rpow_nonneg p.le a
  refine ⟨?_, ?_, ?_⟩
  · unfold g1
    rw [abs_mul, abs_mul, abs_of_nonneg (nn _), abs_of_pos (by norm_num : (0:ℝ) < 3/4)]
    have := mul_le_mul_of_nonneg_right b1 (nn (-(1/4)))
    nlinarith [nn (-(1/4)), mul_nonneg (show 0 ≤ M^3 - M by linarith) (nn (-(1/4)))]
  · have e : g0 t * g2 t = 3/4 * (tau2 t * tau t ^ (1/2:ℝ) - 1/4 * (tau1 t * tau1 t * tau t ^ (-(1/2):ℝ))) := by
      unfold g0 g2
      have e1 : tau t ^ (3/4:ℝ) * tau t ^ (-(1/4):ℝ) = tau t ^ (1/2:ℝ) := by rw [← rpow_add p]; norm_num
      have e2 : tau t ^ (3/4:ℝ) * tau t ^ (-(5/4):ℝ) = tau t ^ (-(1/2):ℝ) := by rw [← rpow_add p]; norm_num
      rw [← e1, ← e2]; ring
    rw [e]
    set T := tau t ^ (-(1/2):ℝ) with hT
    have hT0 : 0 ≤ T := nn _
    have t1 : |tau2 t * tau t ^ (1/2:ℝ)| ≤ M * T := pr b2 (by rw [abs_of_nonneg (nn _)]; exact mono (by norm_num))
    have t2 : |tau1 t * tau1 t * T| ≤ M*M*T := pr (pr b1 b1) (by rw [abs_of_nonneg hT0])
    have := mul_nonneg (show 0 ≤ M^3 - M by linarith) hT0
    have := mul_nonneg (show 0 ≤ M^3 - M*M by nlinarith) hT0
    have := mul_nonneg (pow_nonneg hM0 3) hT0
    rw [abs_le] at *; constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]
  · have e : g0 t ^ 2 * g3 t = 3/4 * (tau3 t * tau t ^ (5/4:ℝ) - 3/4 * (tau2 t * tau1 t * tau t ^ (1/4:ℝ))
        + 5/16 * (tau1 t * tau1 t * tau1 t * tau t ^ (-(3/4):ℝ))) := by
      unfold g0 g3
      have e1 : tau t ^ (3/4:ℝ) * tau t ^ (3/4:ℝ) * tau t ^ (-(1/4):ℝ) = tau t ^ (5/4:ℝ) := by
        rw [← rpow_add p, ← rpow_add p]; norm_num
      have e2 : tau t ^ (3/4:ℝ) * tau t ^ (3/4:ℝ) * tau t ^ (-(5/4):ℝ) = tau t ^ (1/4:ℝ) := by
        rw [← rpow_add p, ← rpow_add p]; norm_num
      have e3 : tau t ^ (3/4:ℝ) * tau t ^ (3/4:ℝ) * tau t ^ (-(9/4):ℝ) = tau t ^ (-(3/4):ℝ) := by
        rw [← rpow_add p, ← rpow_add p]; norm_num
      rw [← e1, ← e2, ← e3]; ring
    rw [e]
    set T := tau t ^ (-(3/4):ℝ) with hT
    have hT0 : 0 ≤ T := nn _
    have t1 : |tau3 t * tau t ^ (5/4:ℝ)| ≤ M * T := pr b3 (by rw [abs_of_nonneg (nn _)]; exact mono (by norm_num))
    have t2 : |tau2 t * tau1 t * tau t ^ (1/4:ℝ)| ≤ M*M*T := pr (pr b2 b1) (by rw [abs_of_nonneg (nn _)]; exact mono (by norm_num))
    have t3 : |tau1 t * tau1 t * tau1 t * T| ≤ M*M*M*T := pr (pr (pr b1 b1) b1) (by rw [abs_of_nonneg hT0])
    have := mul_nonneg (show 0 ≤ M^3 - M by linarith) hT0
    have := mul_nonneg (show 0 ≤ M^3 - M*M by nlinarith) hT0
    have := mul_nonneg (pow_nonneg hM0 3) hT0
    have : M*M*M*T = M^3*T := by ring
    rw [abs_le] at *; constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]

/-- the width function of a crease of length `l`, `η = (h/l)^{1/3}`, and its derivatives -/
def wf (η l X : ℝ) : ℝ := η * l * g0 (X / l)
def wf1 (η l X : ℝ) : ℝ := η * g1 (X / l)
def wf2 (η l X : ℝ) : ℝ := η / l * g2 (X / l)
def wf3 (η l X : ℝ) : ℝ := η / l^2 * g3 (X / l)

section
variable {η l X : ℝ}
lemma div_mem (hl : 0 < l) (hX : X ∈ Ioo 0 l) : 0 < X / l ∧ X / l < 1 :=
  ⟨div_pos hX.1 hl, (div_lt_one hl).mpr hX.2⟩
lemma g0_pos {t : ℝ} (h : 0 < t) (h' : t < 1) : 0 < g0 t := Real.rpow_pos_of_pos (tau_pos h h') _
lemma wf_pos (hη : 0 < η) (hl : 0 < l) (hX : X ∈ Ioo 0 l) : 0 < wf η l X := by
  have := g0_pos (div_mem hl hX).1 (div_mem hl hX).2
  unfold wf; positivity
lemma ddiv : HasDerivAt (fun X => X / l) (1 / l) X := (hasDerivAt_id X).div_const l
lemma dwf (hl : 0 < l) (hX : X ∈ Ioo 0 l) : HasDerivAt (wf η l) (wf1 η l X) X := by
  have := ((dg0 (div_mem hl hX).1 (div_mem hl hX).2).comp X ddiv).const_mul (η * l)
  refine this.congr_deriv ?_
  unfold wf1; field_simp
lemma dwf1 (hl : 0 < l) (hX : X ∈ Ioo 0 l) : HasDerivAt (wf1 η l) (wf2 η l X) X := by
  have := ((dg1 (div_mem hl hX).1 (div_mem hl hX).2).comp X ddiv).const_mul η
  refine this.congr_deriv ?_
  unfold wf2; field_simp
lemma dwf2 (hl : 0 < l) (hX : X ∈ Ioo 0 l) : HasDerivAt (wf2 η l) (wf3 η l X) X := by
  have := ((dg2 (div_mem hl hX).1 (div_mem hl hX).2).comp X ddiv).const_mul (η / l)
  refine this.congr_deriv ?_
  unfold wf3; field_simp
lemma smoothAt_g0 {t : ℝ} (h : 0 < t) (h' : t < 1) : ContDiffAt ℝ (⊤:ℕ∞) g0 t :=
  (smooth_tau.contDiffAt).rpow_const_of_ne (tau_pos h h').ne'
lemma smoothAt_wf (hl : 0 < l) (hX : X ∈ Ioo 0 l) : ContDiffAt ℝ (⊤:ℕ∞) (wf η l) X := by
  have h := smoothAt_g0 (div_mem hl hX).1 (div_mem hl hX).2
  unfold wf
  exact contDiffAt_const.mul (h.comp X (contDiffAt_id.div_const l))
lemma smoothAt_wf1 (hl : 0 < l) (hX : X ∈ Ioo 0 l) : ContDiffAt ℝ (⊤:ℕ∞) (wf1 η l) X := by
  have h : ContDiffAt ℝ (⊤:ℕ∞) g1 (X/l) := by
    unfold g1
    exact contDiffAt_const.mul (smooth_tau1.contDiffAt.mul
      ((smooth_tau.contDiffAt).rpow_const_of_ne (tau_pos (div_mem hl hX).1 (div_mem hl hX).2).ne'))
  exact contDiffAt_const.mul (ContDiffAt.comp (g := g1) X h (contDiffAt_id.div_const l))
/-- in the middle the width is constant -/
lemma wf_mid (hl : 0 < l) (h : l/4 ≤ X) (h' : X ≤ 3*l/4) : wf η l X = η * l * (1/4:ℝ)^(3/4:ℝ) := by
  unfold wf g0
  rw [tau_mid (by rw [le_div_iff₀ hl]; linarith) (by rw [div_le_iff₀ hl]; linarith)]
lemma wf1_mid (hl : 0 < l) (h : l/4 < X) (h' : X < 3*l/4) : wf1 η l X = 0 := by
  have h1 : HasDerivAt (wf η l) (wf1 η l X) X := dwf hl ⟨by linarith, by linarith⟩
  have h2 : wf η l =ᶠ[𝓝 X] fun _ => η * l * (1/4:ℝ)^(3/4:ℝ) := by
    filter_upwards [Ioo_mem_nhds h h'] with Y hY using wf_mid hl hY.1.le hY.2.le
  exact h1.unique ((hasDerivAt_const X _).congr_of_eventuallyEq h2)

/-- `ζ = η τ^{-1/4}` controls everything -/
lemma zeta_small (hη : 0 < η) (hl : 0 < l) (hX : X ∈ Ioo 0 l) (h1 : η^3*l/4 ≤ X) (h2 : η^3*l/4 ≤ l - X) :
    η * tau (X/l) ^ (-(1/4):ℝ) ≤ 2 * η ^ (1/4:ℝ) := by
  have hd := div_mem hl hX
  have t1 := (tau_bd hd.1 hd.2).1
  have t2 : η^3/8 ≤ tau (X/l) := by
    have a : η^3/4 ≤ X/l := by rw [le_div_iff₀ hl]; linarith
    have b : η^3/4 ≤ 1 - X/l := by
      rw [show 1 - X/l = (l-X)/l by field_simp, le_div_iff₀ hl]; linarith
    have := le_min a b; linarith
  have t3 : tau (X/l) ^ (-(1/4):ℝ) ≤ (η^3/16) ^ (-(1/4):ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by have := pow_pos hη 3; linarith) (by norm_num)
  have t4 : (η^3/16) ^ (-(1/4):ℝ) = 2 * η ^ (-(3/4):ℝ) := by
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast η 3, ← Real.rpow_mul hη.le,
      show (16:ℝ) = 2 ^ (4:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg]
    ring
  calc _ ≤ η * (2 * η ^ (-(3/4):ℝ)) := by rw [← t4]; gcongr
    _ = 2 * (η ^ (1:ℝ) * η ^ (-(3/4):ℝ)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hη]; norm_num

lemma wf_facts {M : ℝ} (hM : ∀ t, 0 < t → t < 1 →
    |g1 t| ≤ M * tau t ^ (-(1/4):ℝ) ∧ |g0 t * g2 t| ≤ M * tau t ^ (-(1/2):ℝ) ∧
    |g0 t ^ 2 * g3 t| ≤ M * tau t ^ (-(3/4):ℝ)) (hη : 0 < η) (hl : 0 < l) (hX : X ∈ Ioo 0 l) :
    wf η l X ≤ 2 * (η * tau (X/l) ^ (-(1/4):ℝ)) * min X (l - X) ∧
    |wf1 η l X| ≤ M * (η * tau (X/l) ^ (-(1/4):ℝ)) ∧
    |wf η l X * wf2 η l X| ≤ M * (η * tau (X/l) ^ (-(1/4):ℝ)) ^ 2 ∧
    |wf η l X ^ 2 * wf3 η l X| ≤ M * (η * tau (X/l) ^ (-(1/4):ℝ)) ^ 3 := by
  have hd := div_mem hl hX
  obtain ⟨a, b, c⟩ := hM _ hd.1 hd.2
  have p := tau_pos hd.1 hd.2
  set T := tau (X/l) with hT
  have hz := Real.rpow_nonneg p.le (-(1/4))
  have e2 : (T ^ (-(1/4):ℝ)) ^ 2 = T ^ (-(1/2):ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul p.le]; norm_num
  have e3 : (T ^ (-(1/4):ℝ)) ^ 3 = T ^ (-(3/4):ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul p.le]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have t1 := (tau_bd hd.1 hd.2).2
    have e : g0 (X/l) = T * T ^ (-(1/4):ℝ) := by
      conv_rhs => rw [← Real.rpow_one T, ← Real.rpow_mul p.le, ← Real.rpow_add p]
      unfold g0; norm_num [hT]
    have m : l * min (X/l) (1 - X/l) = min X (l - X) := by
      rw [mul_min_of_nonneg _ _ hl.le]; congr 1 <;> field_simp
    unfold wf; rw [e, ← m]
    calc η * l * (T * T ^ (-(1/4):ℝ)) = T * (η * l * T ^ (-(1/4):ℝ)) := by ring
      _ ≤ (2 * min (X/l) (1 - X/l)) * (η * l * T ^ (-(1/4):ℝ)) := by gcongr
      _ = _ := by ring
  · unfold wf1; rw [abs_mul, abs_of_pos hη]
    calc _ ≤ η * (M * T ^ (-(1/4):ℝ)) := by gcongr
      _ = _ := by ring
  · have : wf η l X * wf2 η l X = η^2 * (g0 (X/l) * g2 (X/l)) := by unfold wf wf2; field_simp
    rw [this, abs_mul, abs_of_pos (by positivity), mul_pow, e2]
    calc _ ≤ η^2 * (M * T ^ (-(1/2):ℝ)) := by gcongr
      _ = _ := by ring
  · have : wf η l X ^2 * wf3 η l X = η^3 * (g0 (X/l)^2 * g3 (X/l)) := by unfold wf wf3; field_simp
    rw [this, abs_mul, abs_of_pos (by positivity), mul_pow, e3]
    calc _ ≤ η^3 * (M * T ^ (-(3/4):ℝ)) := by gcongr
      _ = _ := by ring
end

end Crumple
