import Crumple2.BdE
import Crumple2.Prof
/-! # Three bends in a row: cross-section, plates -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Casc

def fz : E3 ≃ₗᵢ[ℝ] E3 where
  toFun v := !₂[v 0, v 1, -v 2]
  invFun v := !₂[v 0, v 1, -v 2]
  map_add' v w := by ext i; fin_cases i <;> simp; ring
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
def bsg (σ : Bool) : ℝ := if σ then 1 else -1
lemma bsg_or (σ : Bool) : bsg σ = 1 ∨ bsg σ = -1 := by cases σ <;> simp [bsg]
def Gs (σ : Bool) (ψ : ℝ) : E3 ≃ₗᵢ[ℝ] E3 := if σ then RX ψ else fz.trans (RX ψ)
lemma Gs_apply (σ : Bool) (ψ : ℝ) (v : E3) : Gs σ ψ v = !₂[v 0, cos ψ * v 1 - bsg σ * sin ψ * v 2, sin ψ * v 1 + bsg σ * cos ψ * v 2] := by
  cases σ
  · show RX ψ (fz v) = _; rw [RX_apply]; ext i; fin_cases i <;> simp [fz, bsg]
  · show RX ψ v = _; rw [RX_apply]; simp [bsg]

/-- cross-section of the bend with `N` cells in each half -/
def cvB (N b t : ℝ) : ℝ × ℝ := if t ≤ 2*N then arc b t else (sin (2*N*b)/b + (t-2*N) * cos (2*N*b), (1 - cos (2*N*b))/b + (t-2*N) * sin (2*N*b))

namespace Prof
variable {M φ : ℝ}
lemma pieceB {β ψ₀ y₀ a c N : ℝ} {σ : Bool} (hβ : 0 < β) (hN : 0 ≤ N) (h0 : a ≤ y₀) (h1 : y₀ + 2*N ≤ c)
    (h : ∀ y ∈ Icc a c, psi M φ y = ψ₀ + bsg σ * (β * max 0 (min (2*N) (y - y₀)))) {y : ℝ} (hy : y ∈ Icc a c) :
    gx M φ y = gx M φ y₀ + cos ψ₀ * (cvB N β (y-y₀)).1 - bsg σ * sin ψ₀ * (cvB N β (y-y₀)).2 ∧
    gz M φ y = gz M φ y₀ + sin ψ₀ * (cvB N β (y-y₀)).1 + bsg σ * cos ψ₀ * (cvB N β (y-y₀)).2 := by
  have A : ∀ y ∈ Icc a (y₀+2*N), gx M φ y = gx M φ y₀ + cos ψ₀ * (arc β (y-y₀)).1 - bsg σ * sin ψ₀ * (arc β (y-y₀)).2 ∧
    gz M φ y = gz M φ y₀ + sin ψ₀ * (arc β (y-y₀)).1 + bsg σ * cos ψ₀ * (arc β (y-y₀)).2 := fun y hy => by
    have := piece (M := M) (φ := φ) (ψ₀ := ψ₀) (σ := bsg σ) (τ := 1) (y₀ := y₀) (a := a) (c := y₀+2*N) hβ (bsg_or σ) (.inl rfl) ⟨h0, by linarith⟩
      (fun x hx => by rw [h x ⟨hx.1, hx.2.trans h1⟩, one_mul, min_eq_right (by linarith [hx.2]), max_comm]) hy
    simpa using this
  rcases le_or_gt (y - y₀) (2*N) with k | k
  · unfold cvB; rw [ite_eq_left k]; exact A y ⟨hy.1, by linarith⟩
  · unfold cvB; rw [ite_eq_right (not_le.2 k)]
    obtain ⟨a1, a2⟩ := A (y₀+2*N) ⟨by linarith, le_rfl⟩
    have ea : arc β (y₀ + 2*N - y₀) = (sin (2*N*β)/β, (1 - cos (2*N*β))/β) := by
      rw [add_sub_cancel_left]; unfold arc; split_ifs with q
      · have : N = 0 := by linarith
        subst this; simp
      · rw [mul_comm β]
    rw [ea] at a1 a2; simp only at a1 a2 ⊢
    have ps : ∀ x ∈ Icc (y₀+2*N) y, psi M φ x = ψ₀ + bsg σ * (2*N*β) := fun x hx => by
      rw [h x ⟨by linarith [hx.1], hx.2.trans hy.2⟩, min_eq_left (by linarith [hx.1]), max_eq_right (by linarith)]; ring
    have cs : cos (ψ₀ + bsg σ * (2*N*β)) = cos ψ₀ * cos (2*N*β) - bsg σ * sin ψ₀ * sin (2*N*β) := by
      rcases bsg_or σ with q | q <;> rw [q, cos_add] <;> simp
    have sn : sin (ψ₀ + bsg σ * (2*N*β)) = sin ψ₀ * cos (2*N*β) + bsg σ * cos ψ₀ * sin (2*N*β) := by
      rcases bsg_or σ with q | q <;> rw [q, sin_add] <;> simp
    have e1 := eq_of_deriv (a := y₀+2*N) (b := y) (fun x _ => gx_deriv (M := M) (φ := φ) x) (g := fun y => y * cos (ψ₀ + bsg σ * (2*N*β)))
      (fun x hx => by rw [ps x hx]; simpa using (hasDerivAt_id x).mul_const (cos (ψ₀ + bsg σ * (2*N*β)))) (y := y) ⟨by linarith, le_rfl⟩
    have e2 := eq_of_deriv (a := y₀+2*N) (b := y) (fun x _ => gz_deriv (M := M) (φ := φ) x) (g := fun y => y * sin (ψ₀ + bsg σ * (2*N*β)))
      (fun x hx => by rw [ps x hx]; simpa using (hasDerivAt_id x).mul_const (sin (ψ₀ + bsg σ * (2*N*β)))) (y := y) ⟨by linarith, le_rfl⟩
    simp only [cs, sn] at e1 e2
    constructor
    · linear_combination e1 + a1
    · linear_combination e2 + a2
/-- the angle in the three pieces -/
lemma psi_a (hM : 0 < M) (hdd : 0 ≤ dd M φ) {y : ℝ} (hy : y ≤ -(6*M)) : psi M φ y = φ/2 + φ/(8*M) * max 0 (min (2*M) (y + WW M φ)) := by
  have e : φ/2 = φ/(8*M) * (4*M) := by field_simp; ring
  rw [e, ← mul_add]; unfold psi WW; congr 1
  rw [max_eq_left (min_le_of_right_le (by linarith) : min (2*M) (y - 6*M - dd M φ) ≤ 0), max_eq_left (min_le_of_right_le (by linarith) : min (6*M) y ≤ -(6*M)),
    min_def, max_def, max_def, min_def]
  split_ifs <;> linarith
lemma psi_b (hM : 0 < M) {y : ℝ} (h1 : -(6*M + dd M φ) ≤ y) (h2 : y ≤ 6*M + dd M φ) : psi M φ y = 3*φ/4 - φ/(8*M) * max 0 (min (2*(6*M)) (y + 6*M)) := by
  have e : 3*φ/4 = φ/(8*M) * (6*M) := by field_simp; ring
  rw [e, ← mul_sub]; unfold psi; congr 1
  rw [max_eq_left (min_le_of_right_le (by linarith) : min (2*M) (y - 6*M - dd M φ) ≤ 0), min_eq_left (le_max_of_le_right (by linarith) : 0 ≤ max (-(2*M)) (y + 6*M + dd M φ)),
    min_def, max_def, max_def, min_def]
  split_ifs <;> linarith
lemma psi_c (hM : 0 < M) (hdd : 0 ≤ dd M φ) {y : ℝ} (hy : 6*M ≤ y) : psi M φ y = -(3*φ/4) + φ/(8*M) * max 0 (min (2*M) (y - (6*M + dd M φ))) := by
  have e : 3*φ/4 = φ/(8*M) * (6*M) := by field_simp; ring
  rw [e, ← mul_neg, ← mul_add]; unfold psi; congr 1
  rw [min_eq_left (le_max_of_le_right (by linarith) : 0 ≤ max (-(2*M)) (y + 6*M + dd M φ)), min_eq_left hy, max_eq_right (by linarith : -(6*M) ≤ 6*M), sub_sub]
  ring
end Prof

namespace Casc.Cas
variable {c b l : ℝ} {S : Cas b (b^2/l^2)}
lemma arc_nonneg {b t : ℝ} (h : 0 ≤ t) : arc b t = (sin (b*t)/b, (1 - cos (b*t))/b) := by
  unfold arc; split_ifs with k
  · obtain rfl : t = 0 := le_antisymm k h
    simp
  · rfl
/-- far away the bend is a cylinder over the cross-section -/
lemma KB_far (D : BD c b l S) {N : ℕ} (hN : 0 < N) {x : E2} (h : l * (69/32) ≤ x 0) : S.KB N x = !₂[x 0, (cvB N b (x 1)).1, (cvB N b (x 1)).2] := by
  have l0 : 0 < l := by linarith [D.l1]
  have b0 := D.b0.ne'
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have g0 : ¬ x 0 / l < 69/32 := by rw [not_lt, le_div_iff₀ l0]; linarith
  have ps : ∀ y, S.Ψ (pt (x 0/l) y) = !₂[x 0, (arc b y).1, (arc b y).2] := fun y => by
    unfold Ψ; rw [ite_eq_right (show ¬ (pt (x 0/l) y) 0 < 69/32 from g0)]
    show !₂[l * (x 0/l), (arc b y).1, (arc b y).2] = _; rw [mul_div_cancel₀ _ l0.ne']
  unfold KB bend mext cvB
  show (if x 1 ≤ N then S.Ψ (pt (x 0/l) (x 1)) else rflS _ _ (S.Ψ (pt (x 0/l) (2*N - x 1)))) = _
  rw [ps, ps]
  split_ifs with h1 h2 h2
  · rfl
  · linarith
  · rw [arc_nonneg (show 0 ≤ 2*N - x 1 by linarith), arc_nonneg (show 0 ≤ x 1 by linarith)]
    have := rfl_ring b0 (b*N) (b*(2*N - x 1)) 1 (x 0)
    simp only [one_mul] at this; simp only; rw [this, show 2*(b*N) - b*(2*N - x 1) = b * x 1 by ring]
  · have e : arc b (2*N - x 1) = (2*N - x 1, 0) := by unfold arc; rw [ite_eq_left (by linarith)]
    rw [e]; unfold rflS; rw [nrm_inner]
    have e1 : sin (2*N*b) = 2 * sin (b*N) * cos (b*N) := by rw [← sin_two_mul]; congr 1; ring
    have e2 : cos (2*N*b) = 2 * cos (b*N)^2 - 1 := by rw [← cos_two_mul]; congr 1; ring
    have q := sin_sq_add_cos_sq (b*N)
    rw [e1, e2]
    ext i; fin_cases i
    · simp [nrm]
    · simp [nrm]; field_simp; ring
    · simp [nrm]; field_simp; linear_combination 2 * q

/-- two points at the full distance fix the segment between them -/
lemma rigid {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {A B Q : F} {x y z : E} (h1 : ‖Q - A‖ ≤ ‖z - x‖) (h2 : ‖B - Q‖ ≤ ‖y - z‖)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s = 1) {D : ℝ} (e1 : ‖z - x‖ = r * D) (e2 : ‖y - z‖ = s * D) (hAB : ‖B - A‖ = D) : Q = s • A + r • B := by
  have D0 : 0 ≤ D := hAB ▸ norm_nonneg _
  rw [e1] at h1; rw [e2] at h2
  have k1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have k2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have key : ‖Q - (s • A + r • B)‖^2 = s * ‖Q - A‖^2 + r * ‖B - Q‖^2 - r * s * ‖B - A‖^2 := by
    obtain rfl : s = 1 - r := by linarith
    have e1 : Q - ((1-r) • A + r • B) = (Q - A) - r • (B - A) := by module
    have e2 : B - Q = (B - A) - (Q - A) := by abel
    rw [e1, e2]; generalize Q - A = u; generalize B - A = v
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm u v]; ring
  have : ‖Q - (s • A + r • B)‖^2 ≤ 0 := by
    rw [key, hAB]
    have := mul_le_mul_of_nonneg_left k1 hs; have := mul_le_mul_of_nonneg_left k2 hr
    have : s * (r*D)^2 + r * (s*D)^2 - r*s*D^2 = 0 := by
      have : s = 1 - r := by linarith
      subst this; ring
    linarith
  have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 this)
end Casc.Cas
end Crumple
