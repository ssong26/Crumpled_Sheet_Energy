import Crumple.Section2

/-! # The smoothed crease: pointwise bounds for strain and second derivatives -/

open Real Set Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace Crumple

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- orthonormal frame of the paper plane at a crease: `d` along the crease, `e` across it -/
structure Frame2 (d e : V) : Prop where
  dd : ⟪d, d⟫_ℝ = 1
  ee : ⟪e, e⟫_ℝ = 1
  de : ⟪d, e⟫_ℝ = 0
  span : ∀ v : V, v = ⟪d, v⟫_ℝ • d + ⟪e, v⟫_ℝ • e

/-- orthonormal triple in space -/
structure Frame3 (D N B : W) : Prop where
  DD : ⟪D, D⟫_ℝ = 1
  NN : ⟪N, N⟫_ℝ = 1
  BB : ⟪B, B⟫_ℝ = 1
  DN : ⟪D, N⟫_ℝ = 0
  DB : ⟪D, B⟫_ℝ = 0
  NB : ⟪N, B⟫_ℝ = 0

lemma norm_one_of_inner {x : V} (h : ⟪x, x⟫_ℝ = 1) : ‖x‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg x]

lemma Frame2.inner_eq {d e : V} (h : Frame2 d e) (a b : V) :
    ⟪a, b⟫_ℝ = ⟪d, a⟫_ℝ * ⟪d, b⟫_ℝ + ⟪e, a⟫_ℝ * ⟪e, b⟫_ℝ := by
  conv_lhs => rw [h.span a]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]

lemma Frame3.inner_eq {D N B : W} (h : Frame3 D N B) (a b c a' b' c' : ℝ) :
    ⟪a • D + b • N + c • B, a' • D + b' • N + c' • B⟫_ℝ = a*a' + b*b' + c*c' := by
  have hND : ⟪N, D⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.DN
  have hBD : ⟪B, D⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.DB
  have hBN : ⟪B, N⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.NB
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h.DD, h.NN, h.BB, h.DN, h.DB, h.NB, hND, hBD, hBN]
  ring

/-- rank one maps `v ↦ ⟪d,v⟫ D` -/
def rk (d : V) (D : W) : V →L[ℝ] W := (innerSL ℝ d).smulRight D

@[simp] lemma rk_apply (d : V) (D : W) (v : V) : rk d D v = ⟪d, v⟫_ℝ • D := by simp [rk]
lemma rk_norm {d : V} {D : W} (hd : ‖d‖ = 1) (hD : ‖D‖ = 1) : ‖rk d D‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [rk_apply, norm_smul, hD, mul_one, one_mul]
  simpa [hd] using norm_inner_le_norm (𝕜 := ℝ) d v

/-- derivative of `A(X) w(Y/f(X))` -/
lemma hasFDerivAt_block {p d e : V} {A f w : ℝ → ℝ} {A' f' w' : ℝ} {x : V}
    (hA : HasDerivAt A A' ⟪d, x - p⟫_ℝ) (hf : HasDerivAt f f' ⟪d, x - p⟫_ℝ)
    (hw : HasDerivAt w w' (⟪e, x - p⟫_ℝ / f ⟪d, x - p⟫_ℝ)) (h0 : f ⟪d, x - p⟫_ℝ ≠ 0) :
    HasFDerivAt (fun x => A ⟪d, x - p⟫_ℝ * w (⟪e, x - p⟫_ℝ / f ⟪d, x - p⟫_ℝ))
      ((A' * w (⟪e, x - p⟫_ℝ / f ⟪d, x - p⟫_ℝ) - A ⟪d, x - p⟫_ℝ * f' / f ⟪d, x - p⟫_ℝ *
          ((⟪e, x - p⟫_ℝ / f ⟪d, x - p⟫_ℝ) * w')) • innerSL ℝ d +
        (A ⟪d, x - p⟫_ℝ / f ⟪d, x - p⟫_ℝ * w') • innerSL ℝ e) x := by
  have hX : HasFDerivAt (fun x => ⟪d, x - p⟫_ℝ) (innerSL ℝ d) x := by
    simpa [Function.comp_def] using (innerSL ℝ d).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
  have hY : HasFDerivAt (fun x => ⟪e, x - p⟫_ℝ) (innerSL ℝ e) x := by
    simpa [Function.comp_def] using (innerSL ℝ e).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
  have h1 := hA.comp_hasFDerivAt x hX
  have h2 := hf.comp_hasFDerivAt x hX
  have h3 : HasFDerivAt (fun x => ⟪e, x - p⟫_ℝ * (f ⟪d, x - p⟫_ℝ)⁻¹) _ x :=
    hY.mul ((hasDerivAt_inv h0).comp_hasFDerivAt x h2)
  have h4 := (show HasDerivAt w w' (⟪e, x - p⟫_ℝ * (f ⟪d, x - p⟫_ℝ)⁻¹) from hw).comp_hasFDerivAt x h3
  refine (h1.mul h4).congr_fderiv ?_
  ext v
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, innerSL_apply_apply,
    Function.comp_def]
  field_simp
  ring

/-- size of the derivative of a block -/
lemma block_norm {d e : V} (hd : ‖d‖ = 1) (he : ‖e‖ = 1) {a b M A A' φ f' w w' s : ℝ} (hφ : 0 < φ)
    (h1 : |f'| ≤ 1) (hA' : |A'| ≤ a / φ) (hA : |A| ≤ b) (hw : |w| ≤ M) (hw' : |w'| ≤ M) (hsw : |s * w'| ≤ M) :
    ‖(A' * w - A * f' / φ * (s * w')) • innerSL ℝ d + (A / φ * w') • innerSL ℝ e‖ ≤ (a + 2*b) * M / φ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hw
  have hb : 0 ≤ b := (abs_nonneg _).trans hA
  have ha : 0 ≤ a / φ := (abs_nonneg _).trans hA'
  have t1 : |A' * w| ≤ a / φ * M := by rw [abs_mul]; exact mul_le_mul hA' hw (abs_nonneg _) ha
  have t2 : |A * f' / φ * (s * w')| ≤ b / φ * M := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hφ]
    refine mul_le_mul ?_ hsw (abs_nonneg _) (by positivity)
    gcongr
    nlinarith [abs_nonneg A, abs_nonneg f']
  have t3 : |A / φ * w'| ≤ b / φ * M := by
    rw [abs_mul, abs_div, abs_of_pos hφ]
    exact mul_le_mul (by gcongr) hw' (abs_nonneg _) (by positivity)
  calc _ ≤ ‖(A' * w - A * f' / φ * (s * w')) • innerSL ℝ d‖ + ‖(A / φ * w') • innerSL ℝ e‖ := norm_add_le _ _
    _ = |A' * w - A * f' / φ * (s * w')| + |A / φ * w'| := by
        rw [norm_smul, norm_smul, innerSL_apply_norm, innerSL_apply_norm, hd, he, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (a / φ * M + b / φ * M) + b / φ * M := add_le_add ((abs_sub _ _).trans (add_le_add t1 t2)) t3
    _ = _ := by ring

/-- the smoothed crease with width function `f`; `f₁` plays the role of `f'` -/
def lens (β₁ β₂ f f₁ : ℝ → ℝ) (p d e : V) (P D N B : W) (x : V) : W :=
  P + (⟪d, x - p⟫_ℝ + f ⟪d, x - p⟫_ℝ * f₁ ⟪d, x - p⟫_ℝ * psi β₁ β₂ (⟪e, x - p⟫_ℝ / f ⟪d, x - p⟫_ℝ)) • D
    + (f ⟪d, x - p⟫_ℝ * β₁ (⟪e, x - p⟫_ℝ / f ⟪d, x - p⟫_ℝ)) • N
    + (f ⟪d, x - p⟫_ℝ * β₂ (⟪e, x - p⟫_ℝ / f ⟪d, x - p⟫_ℝ)) • B

/-- its derivative, written out -/
def dlens (β₁ β₂ f f₁ f₂ : ℝ → ℝ) (p d e : V) (D N B : W) (x : V) : V →L[ℝ] W :=
  let X := ⟪d, x - p⟫_ℝ
  let s := ⟪e, x - p⟫_ℝ / f X
  rk d D + ((f₁ X ^ 2 + f X * f₂ X) * psi β₁ β₂ s) • rk d D - (f₁ X ^ 2 * sig β₁ β₂ s) • rk d D
    + (f₁ X * psi1 β₁ β₂ s) • rk e D
    + (f₁ X * gam β₁ s) • rk d N + ((1:ℝ) * deriv β₁ s) • rk e N
    + (f₁ X * gam β₂ s) • rk d B + ((1:ℝ) * deriv β₂ s) • rk e B

variable {β₁ β₂ f f₁ f₂ f₃ : ℝ → ℝ} {p d e : V} {P D N B : W} {C θ K : ℝ} {U : Set ℝ}

lemma hasFDerivAt_lens (h : Section C θ β₁ β₂)
    {x : V} (h0 : f ⟪d, x - p⟫_ℝ ≠ 0) (hf : HasDerivAt f (f₁ ⟪d, x - p⟫_ℝ) ⟪d, x - p⟫_ℝ)
    (hf₁ : HasDerivAt f₁ (f₂ ⟪d, x - p⟫_ℝ) ⟪d, x - p⟫_ℝ) :
    HasFDerivAt (lens β₁ β₂ f f₁ p d e P D N B) (dlens β₁ β₂ f f₁ f₂ p d e D N B x) x := by
  have hX : HasFDerivAt (fun x => ⟪d, x - p⟫_ℝ) (innerSL ℝ d) x := by
    simpa [Function.comp_def] using (innerSL ℝ d).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
  have a := hasFDerivAt_block (e := e) (hf.mul hf₁) hf (h.dpsi _) h0
  have b := hasFDerivAt_block (e := e) hf hf (hasDerivAt_d h.smooth₁ _) h0
  have c := hasFDerivAt_block (e := e) hf hf (hasDerivAt_d h.smooth₂ _) h0
  refine ((((hX.add a).smul_const D).const_add P).add (b.smul_const N) |>.add (c.smul_const B)).congr_fderiv ?_
  ext v
  simp only [dlens, rk, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, smul_eq_mul, innerSL_apply_apply, ContinuousLinearMap.smulRight_apply,
    Pi.mul_apply]
  set X := ⟪d, x - p⟫_ℝ
  set s := ⟪e, x - p⟫_ℝ / f X
  have e1 : f X * f₁ X * f₁ X / f X = f₁ X ^ 2 := by field_simp
  have e2 : f X * f₁ X / f X = f₁ X := by field_simp
  have e3 : f X / f X = 1 := by field_simp
  rw [e1, e2, e3]
  simp only [sig, gam]
  module

lemma norm_smul_const_fderiv {c : V → ℝ} {c' : V →L[ℝ] ℝ} {x : V} (T : V →L[ℝ] W) (hT : ‖T‖ ≤ 1) {M : ℝ}
    (h : HasFDerivAt c c' x) (hM : ‖c'‖ ≤ M) :
    ∃ L : V →L[ℝ] V →L[ℝ] W, HasFDerivAt (fun x => c x • T) L x ∧ ‖L‖ ≤ M := by
  refine ⟨_, h.smul_const T, ?_⟩
  rw [ContinuousLinearMap.norm_smulRight_apply]
  nlinarith [norm_nonneg c', norm_nonneg T]

lemma tri7 {E : Type*} [SeminormedAddCommGroup E] (a b c d e f g : E) :
    ‖0 + a - b + c + d + e + f + g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
  rw [zero_add]
  have h1 := norm_sub_le a b
  have h2 := norm_add_le (a - b) c
  have h3 := norm_add_le (a - b + c) d
  have h4 := norm_add_le (a - b + c + d) e
  have h5 := norm_add_le (a - b + c + d + e) f
  have h6 := norm_add_le (a - b + c + d + e + f) g
  linarith

/-- second derivatives of the smoothed crease are `O(θ/f)` -/
lemma lens_second (h : Section C θ β₁ β₂) (hb : Section.Bds K θ β₁ β₂) (hK : 0 ≤ K) (h0θ : 0 ≤ θ) (h2 : θ ≤ 2)
    (hd : ‖d‖ = 1) (he : ‖e‖ = 1) (hD : ‖D‖ = 1) (hN : ‖N‖ = 1) (hB : ‖B‖ = 1)
    (hU : IsOpen U) (pos : ∀ t ∈ U, 0 < f t) (hf : ∀ t ∈ U, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ U, HasDerivAt f₁ (f₂ t) t) (hf₂ : ∀ t ∈ U, HasDerivAt f₂ (f₃ t) t)
    {x : V} (hx : ⟪d, x - p⟫_ℝ ∈ U) (b1 : |f₁ ⟪d, x - p⟫_ℝ| ≤ 1) (b2 : |f ⟪d, x - p⟫_ℝ * f₂ ⟪d, x - p⟫_ℝ| ≤ 1)
    (b3 : |f ⟪d, x - p⟫_ℝ ^ 2 * f₃ ⟪d, x - p⟫_ℝ| ≤ 1) :
    ‖fderiv ℝ (fderiv ℝ (lens β₁ β₂ f f₁ p d e P D N B)) x‖ ≤ 40 * K * θ / f ⟪d, x - p⟫_ℝ := by
  have ev : fderiv ℝ (lens β₁ β₂ f f₁ p d e P D N B) =ᶠ[𝓝 x] dlens β₁ β₂ f f₁ f₂ p d e D N B := by
    have : ∀ᶠ y in 𝓝 x, ⟪d, y - p⟫_ℝ ∈ U := by
      have hc : Continuous fun y : V => ⟪d, y - p⟫_ℝ := by fun_prop
      exact hc.continuousAt.eventually (hU.mem_nhds hx)
    filter_upwards [this] with y hy
    exact (hasFDerivAt_lens h (pos _ hy).ne' (hf _ hy) (hf₁ _ hy)).fderiv
  rw [ev.fderiv_eq]
  have p0 := pos _ hx
  have d0 := hf _ hx
  have d1 := hf₁ _ hx
  have d2 := hf₂ _ hx
  set X := ⟪d, x - p⟫_ℝ with hX
  have hθθ : θ^2 ≤ 2*θ := by nlinarith
  have B1 : |f₂ X| ≤ 1 / f X := by
    rw [le_div_iff₀ p0]; rwa [abs_mul, abs_of_pos p0, mul_comm] at b2
  have B2 : |f X * f₃ X| ≤ 1 / f X := by
    rw [le_div_iff₀ p0, ← abs_of_pos p0, ← abs_mul, abs_of_pos p0]
    convert b3 using 2; ring
  have q1 : |f₁ X ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) b1
  have q2 : |f₁ X ^ 2 + f X * f₂ X| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have q3 : |2 * f₁ X * f₂ X| ≤ 2 / f X := by
    rw [abs_mul, abs_mul, abs_two]
    have : |f₁ X| * |f₂ X| ≤ 1 * (1 / f X) := mul_le_mul b1 B1 (abs_nonneg _) zero_le_one
    calc _ = 2 * (|f₁ X| * |f₂ X|) := by ring
      _ ≤ 2 * (1 * (1 / f X)) := by gcongr
      _ = _ := by ring
  have q4 : |2 * f₁ X * f₂ X + (f₁ X * f₂ X + f X * f₃ X)| ≤ 4 / f X := by
    have : |f₁ X * f₂ X| ≤ 1 / f X := by
      rw [abs_mul]; calc _ ≤ 1 * (1 / f X) := mul_le_mul b1 B1 (abs_nonneg _) zero_le_one
        _ = _ := by ring
    calc _ ≤ |2 * f₁ X * f₂ X| + (|f₁ X * f₂ X| + |f X * f₃ X|) :=
          (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ 2 / f X + (1 / f X + 1 / f X) := by gcongr
      _ = _ := by ring
  have dsq : HasDerivAt (fun t => f₁ t ^ 2) (2 * f₁ X * f₂ X) X := (d1.pow 2).congr_deriv (by simp)
  have dA : HasDerivAt (fun t => f₁ t ^ 2 + f t * f₂ t) (2 * f₁ X * f₂ X + (f₁ X * f₂ X + f X * f₃ X)) X :=
    dsq.add (d0.mul d2)
  have r1 : ∀ {d : V} {D : W}, ‖d‖ = 1 → ‖D‖ = 1 → ‖rk d D‖ ≤ 1 := rk_norm
  have gs : ∀ {β : ℝ → ℝ} {M s : ℝ}, |gam1 β s| ≤ M → |s * deriv (deriv β) s| ≤ M := by
    intro β M s h; rwa [gam1, abs_neg] at h
  obtain ⟨L1, l1, n1⟩ := norm_smul_const_fderiv _ (r1 hd hD)
    (hasFDerivAt_block (e := e) dA d0 (h.dpsi _) p0.ne') (block_norm hd he p0 b1 q4 q2 (hb.b0 _) (hb.b1 _) (hb.b3 _))
  obtain ⟨L2, l2, n2⟩ := norm_smul_const_fderiv _ (r1 hd hD)
    (hasFDerivAt_block (e := e) dsq d0 (h.dsig _) p0.ne') (block_norm hd he p0 b1 q3 q1 (hb.b3 _) (hb.b4 _) (hb.b4' _))
  obtain ⟨L3, l3, n3⟩ := norm_smul_const_fderiv _ (r1 he hD)
    (hasFDerivAt_block (e := e) d1 d0 (h.dpsi1 _) p0.ne') (block_norm hd he p0 b1 B1 b1 (hb.b1 _) (hb.b2 _) (hb.b4'' _))
  obtain ⟨L4, l4, n4⟩ := norm_smul_const_fderiv _ (r1 hd hN)
    (hasFDerivAt_block (e := e) d1 d0 (hasDerivAt_gam h.smooth₁ _) p0.ne')
    (block_norm hd he p0 b1 B1 b1 (hb.g1 _) (hb.g1' _) (hb.g1'' _))
  obtain ⟨L6, l6, n6⟩ := norm_smul_const_fderiv _ (r1 hd hB)
    (hasFDerivAt_block (e := e) d1 d0 (hasDerivAt_gam h.smooth₂ _) p0.ne')
    (block_norm hd he p0 b1 B1 b1 (hb.g2 _) (hb.g2' _) (hb.g2'' _))
  have cst : HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 X := hasDerivAt_const X 1
  -- blocks with coefficient one: the bound does not use the size of `β'`
  have one : ∀ {β : ℝ → ℝ} (s : ℝ), |deriv (deriv β) s| ≤ K*θ → |s * deriv (deriv β) s| ≤ K*θ →
      ‖(0 * deriv β s - 1 * f₁ X / f X * (s * deriv (deriv β) s)) • innerSL ℝ d
        + (1 / f X * deriv (deriv β) s) • innerSL ℝ e‖ ≤ (0 + 2*1) * (K*θ) / f X := by
    intro β s h1 h2
    have := block_norm hd he (a := 0) (b := 1) (A := 1) (A' := 0) (w := 0) (w' := deriv (deriv β) s) (s := s)
      (M := K*θ) p0 b1 (by simp) (by simp) (by simpa using mul_nonneg hK h0θ) h1 h2
    simpa using this
  obtain ⟨L5, l5, n5⟩ := norm_smul_const_fderiv _ (r1 he hN)
    (hasFDerivAt_block (e := e) cst d0 (hasDerivAt_d (smooth_deriv h.smooth₁) _) p0.ne')
    (one _ (hb.e1 _) (gs (hb.g1' _)))
  obtain ⟨L7, l7, n7⟩ := norm_smul_const_fderiv _ (r1 he hB)
    (hasFDerivAt_block (e := e) cst d0 (hasDerivAt_d (smooth_deriv h.smooth₂) _) p0.ne')
    (one _ (hb.e2 _) (gs (hb.g2' _)))
  have tot := (((((((hasFDerivAt_const (rk d D) x).add l1).sub l2).add l3).add l4).add l5).add l6).add l7
  have tot' : HasFDerivAt (dlens β₁ β₂ f f₁ f₂ p d e D N B) (0 + L1 - L2 + L3 + L4 + L5 + L6 + L7) x := tot
  rw [tot'.fderiv]
  have tri := tri7 L1 L2 L3 L4 L5 L6 L7
  refine tri.trans ?_
  have key : (4 + 2*2) * (K*θ^2) / f X + (2+2*1) * (K*θ^2) / f X + (1+2*1) * (K*θ^2) / f X
      + (1+2*1) * (K*θ) / f X + (0+2*1) * (K*θ) / f X + (1+2*1) * (K*θ) / f X + (0+2*1) * (K*θ) / f X
      ≤ 40 * K * θ / f X := by
    rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ p0.le
    nlinarith [mul_le_mul_of_nonneg_left hθθ hK]
  linarith

set_option maxHeartbeats 800000 in
/-- the strain of the smoothed crease is `O(θ² (f'² + |f f''|))` -/
lemma lens_strain (h : Section C θ β₁ β₂) (hb : Section.Bds K θ β₁ β₂) (hK : 1 ≤ K) (h0θ : 0 ≤ θ) (h2 : θ ≤ 2)
    (fr : Frame2 d e) (fr' : Frame3 D N B) {x : V} (h0 : f ⟪d, x - p⟫_ℝ ≠ 0)
    (hf : HasDerivAt f (f₁ ⟪d, x - p⟫_ℝ) ⟪d, x - p⟫_ℝ) (hf₁ : HasDerivAt f₁ (f₂ ⟪d, x - p⟫_ℝ) ⟪d, x - p⟫_ℝ)
    (b1 : |f₁ ⟪d, x - p⟫_ℝ| ≤ 1) (b2 : |f ⟪d, x - p⟫_ℝ * f₂ ⟪d, x - p⟫_ℝ| ≤ 1) (a b : V) :
    |⟪fderiv ℝ (lens β₁ β₂ f f₁ p d e P D N B) x a, fderiv ℝ (lens β₁ β₂ f f₁ p d e P D N B) x b⟫_ℝ - ⟪a, b⟫_ℝ|
      ≤ 100 * K^2 * θ^2 * (f₁ ⟪d, x - p⟫_ℝ ^ 2 + |f ⟪d, x - p⟫_ℝ * f₂ ⟪d, x - p⟫_ℝ|) * ‖a‖ * ‖b‖ := by
  rw [(hasFDerivAt_lens h h0 hf hf₁).fderiv, fr.inner_eq a b]
  have na1 : |⟪d, a⟫_ℝ| ≤ ‖a‖ := by simpa [norm_one_of_inner fr.dd] using abs_real_inner_le_norm d a
  have na2 : |⟪e, a⟫_ℝ| ≤ ‖a‖ := by simpa [norm_one_of_inner fr.ee] using abs_real_inner_le_norm e a
  have nb1 : |⟪d, b⟫_ℝ| ≤ ‖b‖ := by simpa [norm_one_of_inner fr.dd] using abs_real_inner_le_norm d b
  have nb2 : |⟪e, b⟫_ℝ| ≤ ‖b‖ := by simpa [norm_one_of_inner fr.ee] using abs_real_inner_le_norm e b
  set X := ⟪d, x - p⟫_ℝ
  set s := ⟪e, x - p⟫_ℝ / f X with hs
  set a1 := ⟪d, a⟫_ℝ
  set a2 := ⟪e, a⟫_ℝ
  set c1 := ⟪d, b⟫_ℝ
  set c2 := ⟪e, b⟫_ℝ
  set δ := f₁ X ^ 2 + |f X * f₂ X| with hδ
  set Q := (f₁ X ^ 2 + f X * f₂ X) * psi β₁ β₂ s - f₁ X ^ 2 * sig β₁ β₂ s with hQ
  have form : ∀ v : V, dlens β₁ β₂ f f₁ f₂ p d e D N B x v =
      ((1 + Q) * ⟪d, v⟫_ℝ + f₁ X * psi1 β₁ β₂ s * ⟪e, v⟫_ℝ) • D
      + (f₁ X * gam β₁ s * ⟪d, v⟫_ℝ + deriv β₁ s * ⟪e, v⟫_ℝ) • N
      + (f₁ X * gam β₂ s * ⟪d, v⟫_ℝ + deriv β₂ s * ⟪e, v⟫_ℝ) • B := by
    intro v
    simp only [dlens, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, rk_apply, hQ]
    module
  rw [form a, form b, fr'.inner_eq]
  have u := h.unit s
  have g : gam β₁ s * deriv β₁ s + gam β₂ s * deriv β₂ s = - psi1 β₁ β₂ s := by
    unfold gam psi1; linear_combination -s * u
  have expand : ((1 + Q) * a1 + f₁ X * psi1 β₁ β₂ s * a2) * ((1 + Q) * c1 + f₁ X * psi1 β₁ β₂ s * c2)
      + (f₁ X * gam β₁ s * a1 + deriv β₁ s * a2) * (f₁ X * gam β₁ s * c1 + deriv β₁ s * c2)
      + (f₁ X * gam β₂ s * a1 + deriv β₂ s * a2) * (f₁ X * gam β₂ s * c1 + deriv β₂ s * c2) - (a1*c1 + a2*c2)
      = (2*Q + Q^2 + f₁ X^2 * (gam β₁ s^2 + gam β₂ s^2)) * (a1*c1)
        + (f₁ X * psi1 β₁ β₂ s * Q) * (a1*c2 + a2*c1) + (f₁ X^2 * psi1 β₁ β₂ s^2) * (a2*c2) := by
    linear_combination (a2*c2) * u + f₁ X * (a1*c2 + a2*c1) * g
  rw [expand]
  have hδ0 : 0 ≤ δ := by positivity
  have f12 : f₁ X ^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) b1
  have hδ2 : δ ≤ 2 := by linarith
  have f1δ : f₁ X ^2 ≤ δ := by rw [hδ]; linarith [abs_nonneg (f X * f₂ X)]
  have hθ4 : θ^2 ≤ 4 := by nlinarith
  have hKK : K ≤ K^2 := by nlinarith
  have z : 0 ≤ K*θ^2 := by positivity
  have hQb : |Q| ≤ 2 * K * θ^2 * δ := by
    have t1 : |f₁ X ^ 2 + f X * f₂ X| ≤ δ := (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)])
    calc |Q| ≤ |(f₁ X ^ 2 + f X * f₂ X) * psi β₁ β₂ s| + |f₁ X ^ 2 * sig β₁ β₂ s| := abs_sub _ _
      _ ≤ δ * (K*θ^2) + δ * (K*θ^2) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (f₁ X))]
          exact add_le_add (mul_le_mul t1 (hb.b0 _) (abs_nonneg _) hδ0) (mul_le_mul f1δ (hb.b3 _) (abs_nonneg _) hδ0)
      _ = _ := by ring
  set M := K^2 * θ^2 * δ with hM
  have hM0 : 0 ≤ M := by positivity
  have hQM : |Q| ≤ 2 * M := hQb.trans (by rw [hM]; nlinarith [mul_nonneg (sq_nonneg θ) hδ0])
  have hQ16 : |Q| ≤ 16 * K := hQb.trans (by
    have : θ^2*δ ≤ 4*2 := mul_le_mul hθ4 hδ2 hδ0 (by norm_num)
    nlinarith)
  have hQ2 : Q^2 ≤ 32 * M := by
    rw [← sq_abs]
    calc |Q|^2 = |Q| * |Q| := sq _
      _ ≤ (16*K) * (2 * K * θ^2 * δ) := mul_le_mul hQ16 hQb (abs_nonneg _) (by positivity)
      _ = _ := by rw [hM]; ring
  have sqb : ∀ {y m : ℝ}, |y| ≤ m → y^2 ≤ m^2 := fun {y m} h => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have G : f₁ X^2 * (gam β₁ s^2 + gam β₂ s^2) ≤ 2 * M := by
    have := sqb (hb.g1 s); have := sqb (hb.g2 s)
    calc _ ≤ δ * ((K*θ)^2 + (K*θ)^2) := by gcongr
      _ = _ := by rw [hM]; ring
  have p1b : psi1 β₁ β₂ s ^2 ≤ 4 * (K^2*θ^2) := by
    refine (sqb (hb.b1 s)).trans ?_
    have : (K*θ^2)^2 = K^2*θ^2*θ^2 := by ring
    rw [this]; nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg θ)]
  have p1a : |psi1 β₁ β₂ s| ≤ 4 * K := (hb.b1 s).trans (by nlinarith)
  have T1 : |2*Q + Q^2 + f₁ X^2 * (gam β₁ s^2 + gam β₂ s^2)| ≤ 38 * M := by
    have := abs_le.mp hQM
    have g0 : 0 ≤ f₁ X^2 * (gam β₁ s^2 + gam β₂ s^2) := by positivity
    have q0 := sq_nonneg Q
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have T2 : |f₁ X * psi1 β₁ β₂ s * Q| ≤ 8 * M := by
    rw [abs_mul, abs_mul]
    have : |f₁ X| * |psi1 β₁ β₂ s| ≤ 1 * (4*K) := mul_le_mul b1 p1a (abs_nonneg _) zero_le_one
    calc _ ≤ (1*(4*K)) * (2 * K * θ^2 * δ) := mul_le_mul this hQb (abs_nonneg _) (by positivity)
      _ = _ := by rw [hM]; ring
  have T3 : |f₁ X^2 * psi1 β₁ β₂ s^2| ≤ 4 * M := by
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ δ * (4 * (K^2*θ^2)) := by gcongr
      _ = _ := by rw [hM]; ring
  have pr : ∀ {y z m n : ℝ}, |y| ≤ m → |z| ≤ n → |y*z| ≤ m*n := fun {y z m n} h1 h2 => by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have R := pr T1 (pr na1 nb1)
  have R2 := pr T2 ((abs_add_le _ _).trans (add_le_add (pr na1 nb2) (pr na2 nb1)))
  have R3 := pr T3 (pr na2 nb2)
  have hab : 0 ≤ M * (‖a‖*‖b‖) := by positivity
  calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add R R2)) R3)
    _ = 58 * (M * (‖a‖*‖b‖)) := by ring
    _ ≤ 100 * (M * (‖a‖*‖b‖)) := by linarith
    _ = _ := by rw [hM]; ring

end Crumple
