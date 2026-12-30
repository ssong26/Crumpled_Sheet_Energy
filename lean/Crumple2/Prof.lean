import Crumple2.Mirror
/-! # Profile of a bundle: a fold of angle `φ` replaced by three bends `-φ/4, 3φ/2, -φ/4`
of the same radius, with straight pieces between them whose length makes the shift zero.
Unit of length: width of a cell; `6M` cells in the middle bend, `M` in each half of the two others -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
namespace Prof

/-- numerator and denominator of the length of the straight pieces -/
def num (φ : ℝ) : ℝ := 2 * sin (3*φ/4) - sin (φ/2) - φ * cos (φ/2)
def den (φ : ℝ) : ℝ := cos (φ/2) - cos (3*φ/4)

lemma den_eq (φ : ℝ) : den φ = 2 * sin (5*φ/8) * sin (φ/8) := by
  unfold den
  have h1 : φ/2 = 5*φ/8 - φ/8 := by ring
  have h2 : 3*φ/4 = 5*φ/8 + φ/8 := by ring
  rw [h1, h2, cos_sub, cos_add]; ring
lemma den_pos {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) : 0 < den φ := by
  rw [den_eq]
  have := sin_pos_of_pos_of_lt_pi (x := 5*φ/8) (by linarith) (by linarith [pi_pos])
  have := sin_pos_of_pos_of_lt_pi (x := φ/8) (by linarith) (by linarith [pi_pos])
  positivity
lemma den_le {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) : den φ ≤ 5/32 * φ^2 := by
  rw [den_eq]
  have a := sin_pos_of_pos_of_lt_pi (x := 5*φ/8) (by linarith) (by linarith [pi_pos])
  have b := sin_pos_of_pos_of_lt_pi (x := φ/8) (by linarith) (by linarith [pi_pos])
  have := mul_le_mul (sin_le (x := 5*φ/8) (by linarith)) (sin_le (x := φ/8) (by linarith)) b.le (by linarith)
  nlinarith

lemma num_deriv (φ : ℝ) : HasDerivAt num (3/2 * (cos (3*φ/4) - cos (φ/2)) + φ/2 * sin (φ/2)) φ := by
  have a : HasDerivAt (fun φ : ℝ => 3*φ/4) (3/4) φ := by simpa using ((hasDerivAt_id φ).const_mul 3).div_const 4
  have b : HasDerivAt (fun φ : ℝ => φ/2) (1/2) φ := (hasDerivAt_id φ).div_const 2
  have := ((a.sin.const_mul 2).sub b.sin).sub ((hasDerivAt_id φ).mul b.cos)
  refine this.congr_deriv ?_; simp only [id]; ring

lemma num_deriv_ge {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ π) : φ^2/64 ≤ 3/2 * (cos (3*φ/4) - cos (φ/2)) + φ/2 * sin (φ/2) := by
  have hd := den_eq φ
  unfold den at hd
  obtain ⟨u, rfl⟩ : ∃ u, φ = 8 * u := ⟨φ/8, by ring⟩
  have u0 : 0 ≤ u := by linarith
  have u1 : u ≤ 0.3927 := by have := pi_lt_d4; linarith
  have e : 3/2 * (cos (3*(8*u)/4) - cos (8*u/2)) = - 3 * sin (5*(8*u)/8) * sin (8*u/8) := by linarith
  rw [e, show 5*(8*u)/8 = 5*u by ring, show 8*u/8 = u by ring, show 8*u/2 = 4*u by ring]
  have a1 := sin_ge_sub_cube (x := 4*u) (by linarith)
  have a2 : sin (5*u) ≤ 5*u - (5*u)^3/6 + (5*u)^5/120 := sin_le_sub_cube_add_pow_five (by linarith)
  have a3 := sin_le u0
  have a4 : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi u0 (by linarith [pi_gt_three])
  have a5 : 0 ≤ 5*u - (5*u)^3/6 + (5*u)^5/120 := by nlinarith [pow_nonneg u0 3, pow_nonneg u0 5, mul_nonneg u0 u0]
  have a6 := mul_le_mul a2 a3 a4 a5
  have a7 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 4*u by linarith)
  have u2 : u^2 ≤ 0.155 := by nlinarith
  have : 0 ≤ u^4 * (19.8 - 78.2 * u^2) := mul_nonneg (by positivity) (by linarith)
  nlinarith [pow_nonneg u0 4]

lemma num_ge {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ π) : φ^3/192 ≤ num φ := by
  have m : MonotoneOn (fun x => num x - x^3/192) (Icc 0 π) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 3/2 * (cos (3*x/4) - cos (x/2)) + x/2 * sin (x/2) - x^2/64) (convex_Icc _ _) ?_ ?_ ?_
    · intro x _
      exact ((num_deriv x).continuousAt.sub (by fun_prop)).continuousWithinAt
    · intro x _
      have h := ((hasDerivAt_pow 3 x).div_const 192)
      have := (num_deriv x).sub h
      convert this.hasDerivWithinAt using 1; push_cast; ring
    · intro x hx
      rw [interior_Icc] at hx
      have := num_deriv_ge hx.1.le hx.2.le; linarith
  have := m ⟨le_rfl, pi_pos.le⟩ ⟨h0, h1⟩ h0
  simp [num] at this ⊢; linarith

/-- length of the straight pieces -/
def dd (M φ : ℝ) : ℝ := 8*M/φ * (num φ / den φ)
lemma dd_ge {M : ℝ} (hM : 0 ≤ M) {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) : 4*M/15 ≤ dd M φ := by
  have a := num_ge h0.le h1.le
  have b := den_le h0 h1
  have c := den_pos h0 h1
  have : φ/30 ≤ num φ / den φ := by
    rw [le_div_iff₀ c]; nlinarith
  have k : 0 ≤ 8*M/φ := by positivity
  calc 4*M/15 = 8*M/φ * (φ/30) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this k

/-- the angle of the tangent -/
def psi (M φ y : ℝ) : ℝ := φ/(8*M) * (max 0 (min (2*M) (y - 6*M - dd M φ)) + min 0 (max (-(2*M)) (y + 6*M + dd M φ)) - max (-(6*M)) (min (6*M) y))
def gx (M φ y : ℝ) : ℝ := ∫ t in (0:ℝ)..y, cos (psi M φ t)
def gz0 (M φ y : ℝ) : ℝ := ∫ t in (0:ℝ)..y, sin (psi M φ t)
/-- half width -/
def WW (M φ : ℝ) : ℝ := 8*M + dd M φ
def gz (M φ y : ℝ) : ℝ := gz0 M φ y - gz0 M φ (WW M φ) - sin (φ/2) * WW M φ

variable {M φ : ℝ}
@[fun_prop] lemma psi_cont : Continuous (psi M φ) := by unfold psi; fun_prop
lemma psi_odd (hM : 0 ≤ M) (y : ℝ) : psi M φ (-y) = - psi M φ y := by
  have e1 : min 0 (max (-(2*M)) (-y + 6*M + dd M φ)) = - max 0 (min (2*M) (y - 6*M - dd M φ)) := by
    rw [max_def, min_def, max_def, min_def]; split_ifs <;> linarith
  have e2 : max 0 (min (2*M) (-y - 6*M - dd M φ)) = - min 0 (max (-(2*M)) (y + 6*M + dd M φ)) := by
    rw [max_def, min_def, max_def, min_def]; split_ifs <;> linarith
  have e3 : max (-(6*M)) (min (6*M) (-y)) = - max (-(6*M)) (min (6*M) y) := by
    rw [max_def, min_def, max_def, min_def]; split_ifs <;> linarith
  unfold psi; rw [e1, e2, e3]; ring
lemma gx_deriv (y : ℝ) : HasDerivAt (gx M φ) (cos (psi M φ y)) y :=
  intervalIntegral.integral_hasDerivAt_right (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.stronglyMeasurableAtFilter (by fun_prop) _ _) (by fun_prop)
lemma gz0_deriv (y : ℝ) : HasDerivAt (gz0 M φ) (sin (psi M φ y)) y :=
  intervalIntegral.integral_hasDerivAt_right (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.stronglyMeasurableAtFilter (by fun_prop) _ _) (by fun_prop)
lemma gz_deriv (y : ℝ) : HasDerivAt (gz M φ) (sin (psi M φ y)) y := ((gz0_deriv y).sub_const _).sub_const _

/-- functions with the same derivative on an interval -/
lemma eq_of_deriv {f g f' : ℝ → ℝ} {a b : ℝ} (hf : ∀ y ∈ Icc a b, HasDerivAt f (f' y) y) (hg : ∀ y ∈ Icc a b, HasDerivAt g (f' y) y)
    {y : ℝ} (hy : y ∈ Icc a b) : f y - f a = g y - g a := by
  have := constant_of_has_deriv_right_zero (f := fun x => f x - g x) (a := a) (b := b)
    (fun x hx => ((hf x hx).continuousAt.sub (hg x hx).continuousAt).continuousWithinAt)
    (fun x hx => by
      have := ((hf x (Ico_subset_Icc_self hx)).sub (hg x (Ico_subset_Icc_self hx))).hasDerivWithinAt (s := Ici x)
      rw [sub_self] at this; exact this) y hy
  linarith

lemma psi1 (hM : 0 < M) (hd : 0 ≤ dd M φ) {y : ℝ} (hy : y ∈ Icc 0 (6*M)) : psi M φ y = -(φ/(8*M)) * y := by
  obtain ⟨a, b⟩ := hy
  unfold psi
  rw [min_eq_right (by linarith), max_eq_left (by linarith), max_eq_right (by linarith), min_eq_left (by linarith), min_eq_right b, max_eq_right (by linarith)]; ring
lemma psi2 (hM : 0 < M) (hd : 0 ≤ dd M φ) {y : ℝ} (hy : y ∈ Icc (6*M) (6*M + dd M φ)) : psi M φ y = -(3*φ/4) := by
  obtain ⟨a, b⟩ := hy
  unfold psi
  rw [min_eq_right (by linarith), max_eq_left (by linarith), max_eq_right (by linarith), min_eq_left (by linarith), min_eq_left a, max_eq_right (by linarith)]
  field_simp; ring
lemma psi3 (hM : 0 < M) (hd : 0 ≤ dd M φ) {y : ℝ} (hy : y ∈ Icc (6*M + dd M φ) (WW M φ)) :
    psi M φ y = φ/(8*M) * (y - 6*M - dd M φ) - 3*φ/4 := by
  obtain ⟨a, b⟩ := hy; unfold WW at b
  unfold psi
  rw [min_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]
  field_simp; ring
lemma psi4 (hM : 0 < M) (hd : 0 ≤ dd M φ) {y : ℝ} (hy : WW M φ ≤ y) : psi M φ y = -(φ/2) := by
  unfold WW at hy
  unfold psi
  rw [min_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]
  field_simp; ring

open Casc (arc)
lemma arc_deriv {θ : ℝ} (hθ : 0 < θ) (y : ℝ) : HasDerivAt (fun y => (arc θ y).1) (cos (θ * max y 0)) y ∧
    HasDerivAt (fun y => (arc θ y).2) (sin (θ * max y 0)) y := by
  have m : ∀ y : ℝ, HasDerivAt (fun y => θ*y) θ y := fun y => by simpa using (hasDerivAt_id y).const_mul θ
  have p1 : ∀ y : ℝ, HasDerivAt (fun y => sin (θ*y)/θ) (cos (θ*y)) y := fun y => by
    refine ((m y).sin.div_const θ).congr_deriv ?_; field_simp
  have p2 : ∀ y : ℝ, HasDerivAt (fun y => (1 - cos (θ*y))/θ) (sin (θ*y)) y := fun y => by
    refine (((m y).cos.const_sub 1).div_const θ).congr_deriv ?_; field_simp
  rcases lt_trichotomy y 0 with h | h | h
  · rw [max_eq_right h.le, mul_zero, cos_zero, sin_zero]
    have e : ∀ᶠ x in 𝓝 y, arc θ x = (x, 0) := by
      filter_upwards [gt_mem_nhds h] with x hx; unfold arc; rw [ite_eq_left hx.le]
    exact ⟨(hasDerivAt_id y).congr_of_eventuallyEq (e.mono fun x hx => by simp [hx]), (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq (e.mono fun x hx => by simp [hx])⟩
  · subst h
    have q1 := p1 0; have q2 := p2 0
    simp only [mul_zero, cos_zero, sin_zero, max_self] at q1 q2 ⊢
    constructor
    · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0:ℝ))]
      refine HasDerivWithinAt.union ((hasDerivAt_id 0).hasDerivWithinAt.congr (fun x hx => by simp [arc, show x ≤ 0 from hx]) (by simp [arc])) (q1.hasDerivWithinAt.congr (fun x hx => ?_) (by simp [arc]))
      unfold arc; split_ifs with h
      · simp [le_antisymm h hx]
      · rfl
    · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0:ℝ))]
      refine HasDerivWithinAt.union ((hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr (fun x hx => by simp [arc, show x ≤ 0 from hx]) (by simp [arc])) (q2.hasDerivWithinAt.congr (fun x hx => ?_) (by simp [arc]))
      unfold arc; split_ifs with h
      · simp [le_antisymm h hx]
      · rfl
  · rw [max_eq_left h.le]
    have e : ∀ᶠ x in 𝓝 y, arc θ x = (sin (θ*x)/θ, (1 - cos (θ*x))/θ) := by
      filter_upwards [lt_mem_nhds h] with x hx; unfold arc; rw [ite_eq_right (not_le.2 hx)]
    exact ⟨(p1 y).congr_of_eventuallyEq (e.mono fun x hx => by simp [hx]), (p2 y).congr_of_eventuallyEq (e.mono fun x hx => by simp [hx])⟩

/-- a piece "straight, then arc" of the profile is a rigid copy of `arc`; `τ` = direction, `σ` = sense of the bend -/
lemma piece {β ψ₀ σ τ y₀ a c : ℝ} (hβ : 0 < β) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (h0 : y₀ ∈ Icc a c)
    (h : ∀ y ∈ Icc a c, psi M φ y = ψ₀ + σ * (β * max (τ * (y - y₀)) 0)) {y : ℝ} (hy : y ∈ Icc a c) :
    gx M φ y = gx M φ y₀ + τ * cos ψ₀ * (arc β (τ*(y-y₀))).1 - σ * τ * sin ψ₀ * (arc β (τ*(y-y₀))).2 ∧
    gz M φ y = gz M φ y₀ + τ * sin ψ₀ * (arc β (τ*(y-y₀))).1 + σ * τ * cos ψ₀ * (arc β (τ*(y-y₀))).2 := by
  have in1 : ∀ y : ℝ, HasDerivAt (fun y => τ * (y - y₀)) τ y := fun y => by simpa using ((hasDerivAt_id y).sub_const y₀).const_mul τ
  have t2 : τ * τ = 1 := by rcases hτ with h | h <;> rw [h] <;> norm_num
  have A : ∀ y, HasDerivAt (fun y => (arc β (τ*(y-y₀))).1) (cos (β * max (τ*(y-y₀)) 0) * τ) y := fun y =>
    HasDerivAt.comp y (h₂ := fun y => (arc β y).1) (arc_deriv hβ (τ*(y-y₀))).1 (in1 y)
  have B : ∀ y, HasDerivAt (fun y => (arc β (τ*(y-y₀))).2) (sin (β * max (τ*(y-y₀)) 0) * τ) y := fun y =>
    HasDerivAt.comp y (h₂ := fun y => (arc β y).2) (arc_deriv hβ (τ*(y-y₀))).2 (in1 y)
  have cs : ∀ x, cos (ψ₀ + σ * x) = cos ψ₀ * cos x - σ * sin ψ₀ * sin x := by
    intro x; rcases hσ with h | h <;> rw [h, cos_add] <;> simp
  have sn : ∀ x, sin (ψ₀ + σ * x) = sin ψ₀ * cos x + σ * cos ψ₀ * sin x := by
    intro x; rcases hσ with h | h <;> rw [h, sin_add] <;> simp
  have a0 : arc β (τ * (y₀ - y₀)) = (0, 0) := by simp [arc]
  constructor
  · have k1 : ∀ x ∈ Icc a c, HasDerivAt (fun y => τ * cos ψ₀ * (arc β (τ*(y-y₀))).1 - σ * τ * sin ψ₀ * (arc β (τ*(y-y₀))).2) (cos (psi M φ x)) x := by
      intro x hx
      refine (((A x).const_mul (τ * cos ψ₀)).sub ((B x).const_mul (σ * τ * sin ψ₀))).congr_deriv ?_
      rw [h x hx, cs]; linear_combination (cos ψ₀ * cos (β * max (τ*(x-y₀)) 0) - σ * sin ψ₀ * sin (β * max (τ*(x-y₀)) 0)) * t2
    have e1 := eq_of_deriv (fun x _ => gx_deriv x) k1 hy
    have e2 := eq_of_deriv (fun x _ => gx_deriv x) k1 h0
    simp only [a0] at e2; linarith
  · have k1 : ∀ x ∈ Icc a c, HasDerivAt (fun y => τ * sin ψ₀ * (arc β (τ*(y-y₀))).1 + σ * τ * cos ψ₀ * (arc β (τ*(y-y₀))).2) (sin (psi M φ x)) x := by
      intro x hx
      refine (((A x).const_mul (τ * sin ψ₀)).add ((B x).const_mul (σ * τ * cos ψ₀))).congr_deriv ?_
      rw [h x hx, sn]; linear_combination (sin ψ₀ * cos (β * max (τ*(x-y₀)) 0) + σ * cos ψ₀ * sin (β * max (τ*(x-y₀)) 0)) * t2
    have e1 := eq_of_deriv (fun x _ => gz_deriv x) k1 hy
    have e2 := eq_of_deriv (fun x _ => gz_deriv x) k1 h0
    simp only [a0] at e2; linarith

lemma gx_zero : gx M φ 0 = 0 := by simp [gx]
/-- zero shift -/
lemma gx_W (hM : 0 < M) (h0 : 0 < φ) (h1 : φ < π) : gx M φ (WW M φ) = cos (φ/2) * WW M φ := by
  have hd : 0 ≤ dd M φ := (by positivity : (0:ℝ) ≤ 4*M/15).trans (dd_ge hM.le h0 h1)
  set β := φ/(8*M) with hβ
  have b0 : 0 < β := by positivity
  have L : ∀ c x : ℝ, HasDerivAt (fun y => sin (β*y + c)/β) (cos (β*x + c)) x := fun c x => by
    have m : HasDerivAt (fun y => β*y + c) β x := by simpa using ((hasDerivAt_id x).const_mul β).add_const c
    refine (m.sin.div_const β).congr_deriv ?_; field_simp
  have e1 := eq_of_deriv (a := 0) (b := 6*M) (fun x _ => gx_deriv (M := M) (φ := φ) x) (g := fun y => sin (β*y + 0)/β)
    (fun x hx => by rw [psi1 hM hd hx, neg_mul, cos_neg]; simpa using L 0 x) (y := 6*M) ⟨by linarith, le_rfl⟩
  have e2 := eq_of_deriv (a := 6*M) (b := 6*M + dd M φ) (fun x _ => gx_deriv (M := M) (φ := φ) x) (g := fun y => y * cos (3*φ/4))
    (fun x hx => by rw [psi2 hM hd hx, cos_neg]; simpa using (hasDerivAt_id x).mul_const (cos (3*φ/4))) (y := 6*M + dd M φ) ⟨by linarith, le_rfl⟩
  have e3 := eq_of_deriv (a := 6*M + dd M φ) (b := WW M φ) (fun x _ => gx_deriv (M := M) (φ := φ) x) (g := fun y => sin (β*y + (-β*(6*M + dd M φ) - 3*φ/4))/β)
    (fun x hx => by
      rw [psi3 hM hd hx]; refine (L _ x).congr_deriv ?_; congr 1; ring) (y := WW M φ) ⟨by unfold WW; linarith, le_rfl⟩
  have k1 : β * (6*M) = 3*φ/4 := by rw [hβ]; field_simp; ring
  have k2 : β * (6*M + dd M φ) + (-β*(6*M + dd M φ) - 3*φ/4) = -(3*φ/4) := by ring
  have k3 : β * WW M φ + (-β*(6*M + dd M φ) - 3*φ/4) = -(φ/2) := by unfold WW; rw [hβ]; field_simp; ring
  simp only [add_zero, mul_zero, sin_zero, zero_div, k1, k2, k3, gx_zero, sin_neg] at e1 e2 e3
  have key : β * dd M φ * den φ = num φ := by
    have := (den_pos h0 h1).ne'
    unfold dd; rw [hβ]; field_simp
  unfold num den at key
  have k4 : β * (8*M) = φ := by rw [hβ]; field_simp
  have : β * gx M φ (WW M φ) = β * (cos (φ/2) * WW M φ) := by
    have : gx M φ (WW M φ) = 2 * sin (3*φ/4)/β + dd M φ * cos (3*φ/4) - sin (φ/2)/β := by linear_combination e1 + e2 + e3
    rw [this]; unfold WW; field_simp
    linear_combination -key - cos (φ/2) * k4
  exact mul_left_cancel₀ b0.ne' this

lemma gx_far (hM : 0 < M) (h0 : 0 < φ) (h1 : φ < π) {y : ℝ} (hy : WW M φ ≤ y) : gx M φ y = cos (φ/2) * y := by
  have hd : 0 ≤ dd M φ := (by positivity : (0:ℝ) ≤ 4*M/15).trans (dd_ge hM.le h0 h1)
  have := eq_of_deriv (a := WW M φ) (b := y) (fun x _ => gx_deriv (M := M) (φ := φ) x) (g := fun y => cos (φ/2) * y)
    (fun x hx => by rw [psi4 hM hd hx.1, cos_neg]; simpa using (hasDerivAt_id x).const_mul (cos (φ/2))) (y := y) ⟨hy, le_rfl⟩
  rw [gx_W hM h0 h1] at this; linarith
lemma gz_far (hM : 0 < M) (h0 : 0 < φ) (h1 : φ < π) {y : ℝ} (hy : WW M φ ≤ y) : gz M φ y = - sin (φ/2) * y := by
  have hd : 0 ≤ dd M φ := (by positivity : (0:ℝ) ≤ 4*M/15).trans (dd_ge hM.le h0 h1)
  have := eq_of_deriv (a := WW M φ) (b := y) (fun x _ => gz_deriv (M := M) (φ := φ) x) (g := fun y => - sin (φ/2) * y)
    (fun x hx => by rw [psi4 hM hd hx.1, sin_neg]; simpa using (hasDerivAt_id x).const_mul (-sin (φ/2))) (y := y) ⟨hy, le_rfl⟩
  have e : gz M φ (WW M φ) = - sin (φ/2) * WW M φ := by unfold gz; ring
  rw [e] at this; linarith
lemma gx_odd (hM : 0 ≤ M) (y : ℝ) : gx M φ (-y) = - gx M φ y := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := y) (f := fun t => cos (psi M φ t))
  simp only [neg_zero, psi_odd hM, cos_neg] at h
  unfold gx; rw [h, intervalIntegral.integral_symm]
lemma gz_even (hM : 0 ≤ M) (y : ℝ) : gz M φ (-y) = gz M φ y := by
  have : gz0 M φ (-y) = gz0 M φ y := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := y) (f := fun t => sin (psi M φ t))
    simp only [neg_zero, psi_odd hM, sin_neg, intervalIntegral.integral_neg] at h
    unfold gz0; rw [intervalIntegral.integral_symm, ← h, neg_neg]
  unfold gz; rw [this]

lemma num_le {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ π) : num φ ≤ φ^3/12 := by
  have m : MonotoneOn (fun x => x^3/12 - num x) (Icc 0 π) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x^2/4 - (3/2 * (cos (3*x/4) - cos (x/2)) + x/2 * sin (x/2))) (convex_Icc _ _) ?_ ?_ ?_
    · intro x _
      exact (ContinuousAt.sub (by fun_prop) (num_deriv x).continuousAt).continuousWithinAt
    · intro x _
      have h := ((hasDerivAt_pow 3 x).div_const 12)
      have := h.sub (num_deriv x)
      convert this.hasDerivWithinAt using 1; push_cast; ring
    · intro x hx
      rw [interior_Icc] at hx
      have a := den_pos hx.1 hx.2
      unfold den at a
      have b := mul_le_mul_of_nonneg_left (sin_le (x := x/2) (by linarith [hx.1])) (show 0 ≤ x/2 by linarith [hx.1])
      nlinarith
  have := m ⟨le_rfl, pi_pos.le⟩ ⟨h0, h1⟩ h0
  simp [num] at this ⊢; linarith
lemma den_ge {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) : φ^2/40 ≤ den φ := by
  rw [den_eq]
  have p := pi_lt_d2
  have a : φ/16 ≤ sin (φ/8) := by
    have := mul_le_sin (x := φ/8) (by linarith) (by linarith)
    refine le_trans ?_ this
    rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]; nlinarith
  have b : φ/5 ≤ sin (5*φ/8) := by
    rcases le_total (5*φ/8) (π/2) with k | k
    · have := mul_le_sin (x := 5*φ/8) (by linarith) k
      refine le_trans ?_ this
      rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]; nlinarith
    · have := mul_le_sin (x := π - 5*φ/8) (by linarith) (by linarith)
      rw [sin_pi_sub] at this
      refine le_trans ?_ this
      rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]; nlinarith [pi_gt_three]
  have := mul_le_mul b a (by linarith) (by linarith)
  nlinarith
lemma WW_le {M : ℝ} (hM : 0 < M) {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π) : WW M φ ≤ 36 * M := by
  have a := num_le h0.le h1.le
  have b := den_ge h0 h1
  have c := den_pos h0 h1
  have : num φ / den φ ≤ 7/2 * φ := by
    rw [div_le_iff₀ c]; nlinarith
  have k : 0 ≤ 8*M/φ := by positivity
  have := mul_le_mul_of_nonneg_left this k
  have e : 8*M/φ * (7/2*φ) = 28 * M := by field_simp; ring
  unfold WW dd; linarith
end Prof
end Crumple
