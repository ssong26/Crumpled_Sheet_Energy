import Crumple2.ApV1
/-! # The apex vertex: coordinates of the edge points -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc
/-- lifted coordinates of a point of the plane and one of space -/
def cO (θ l : ℝ) (x : E2) (y : E3) : L5 := ⟨x 0/l, x 1, (y 0 - x 0)*l/θ^2, (y 1 - x 1)/θ^2, y 2/θ⟩
lemma ph_cO {θ l : ℝ} (l0 : l ≠ 0) (x : E2) (y : E3) : ph l (cO θ l x y) = x := by
  ext i; fin_cases i <;> simp [ph, pt, cO]; field_simp
lemma sp_cO {θ l : ℝ} (θ0 : θ ≠ 0) (l0 : l ≠ 0) (x : E2) (y : E3) : sp θ l (cO θ l x y) = y := by
  ext i; fin_cases i <;> simp [sp, cO] <;> field_simp <;> ring
section
variable {B θ l lam b k t p a0 : ℝ}
lemma cs_bd {φ : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1) (B1 : 1 ≤ B) (h0 : 0 ≤ φ) (hB : φ ≤ B*θ) : |1 - cos (-(φ/2))| ≤ B^2*θ^2 ∧ |sin (-(φ/2))| ≤ B*θ := by
  rw [cos_neg, sin_neg, abs_neg]
  constructor
  · rw [abs_of_nonneg (by linarith [cos_le_one (φ/2)])]
    have := one_sub_sq_div_two_le_cos (x := φ/2)
    have : φ^2 ≤ (B*θ)^2 := pow_le_pow_left₀ h0 hB 2
    nlinarith
  · have := abs_sin_le_abs (x := φ/2); rw [abs_of_nonneg (by linarith : 0 ≤ φ/2)] at this; linarith
end
structure CrB (B lam θ l b k t p : ℝ) : Prop where
  B2 : 2 ≤ B
  hl : B^20 ≤ lam
  θ0 : 0 < θ
  θ1 : θ ≤ 1
  l1 : 1 ≤ l
  b0 : 0 < b
  bB : b ≤ B*θ
  k1 : lam*l ≤ B*k
  k2 : k ≤ B*(lam*l)
  t0 : 1 ≤ B*t
  t1 : t ≤ 1
  p1 : l ≤ B*p
  p2 : p ≤ B*l
namespace CrB
variable {B lam θ l b k t p : ℝ} (H : CrB B lam θ l b k t p)
include H
lemma B0 : 0 < B := by linarith [H.B2]
lemma B1 : 1 ≤ B := by linarith [H.B2]
lemma l0 : 0 < l := by linarith [H.l1]
lemma lam0 : 0 < lam := (pow_pos H.B0 20).trans_le H.hl
lemma p0 : 0 < p := by have := H.p1; have := H.l0; have := H.B0; by_contra c; push Not at c; nlinarith
lemma tp : 0 < t := by have := H.t0; have := H.B0; by_contra c; push Not at c; nlinarith
lemma k0 : 0 < k := by have := H.k1; have := H.B0; have := mul_pos H.lam0 H.l0; by_contra c; push Not at c; nlinarith
lemma kl : l ≤ k := by
  have B0 := H.B0; have l0 := H.l0
  refine le_of_mul_le_mul_left (a := B) ((mul_le_mul_of_nonneg_right ?_ l0.le).trans H.k1) B0
  exact (le_self_pow₀ H.B1 (by norm_num)).trans H.hl
lemma ip : p⁻¹ ≤ B/l := by
  have := H.p1; have := H.l0; have := H.B0; have := H.p0
  rw [inv_le_comm₀ H.p0 (by positivity), inv_div, div_le_iff₀ H.B0]; linarith
/-- the total bound -/
lemma tot : (B^2*lam + 4*B^5)*B + 4*B^3*B + lam*B + 23*B^7 ≤ lam^2 := by
  have B0 := H.B0; have B1 := H.B1; have B2 := H.B2; have l0 := H.lam0; have hl := H.hl
  have e1 : 2*B^3 ≤ B^4 := by nlinarith [pow_pos B0 3]
  have e2 : 32*B^7 ≤ B^12 := by
    have : (2:ℝ)^5 ≤ B^5 := pow_le_pow_left₀ (by norm_num) B2 5
    nlinarith [pow_pos B0 7, mul_le_mul_of_nonneg_left this (pow_pos B0 7).le]
  have q1 : B ≤ B^3 := le_self_pow₀ B1 (by norm_num)
  have q2 : B^4 ≤ B^7 := pow_le_pow_right₀ B1 (by norm_num)
  have q3 : B^6 ≤ B^7 := pow_le_pow_right₀ B1 (by norm_num)
  have q4 : B^12 ≤ B^20 := pow_le_pow_right₀ B1 (by norm_num)
  have q5 : B^4 + 1 ≤ B^20 := by
    have : B^4*2 ≤ B^4*B := by nlinarith [pow_pos B0 4]
    have : B^4*B ≤ B^20 := by rw [← pow_succ]; exact pow_le_pow_right₀ B1 (by norm_num)
    have : 1 ≤ B^4 := one_le_pow₀ B1
    linarith
  have := mul_le_mul_of_nonneg_right (e1) l0.le
  have := mul_le_mul_of_nonneg_right q1 l0.le
  have := mul_le_mul_of_nonneg_right (q5.trans hl) l0.le
  nlinarith
/-- bounds of the coordinates of a combination and a remainder -/
lemma fin5 {A1 A2 x x' c r : ℝ} (h1 : |A1| ≤ B^2*lam + 4*B^5) (h2 : |A2| ≤ 4*B^3) (hx : |x| ≤ B) (hx' : |x'| ≤ B) (hc : |c| ≤ B) (hr : |r| ≤ 23*B^7) :
    |A1*x + A2*x' - lam*c + r| ≤ lam^2 := by
  have B0 := H.B0; have l0 := H.lam0
  have a1 : |A1*x| ≤ (B^2*lam + 4*B^5)*B := by rw [abs_mul]; exact mul_le_mul h1 hx (abs_nonneg _) (by positivity)
  have a2 : |A2*x'| ≤ 4*B^3*B := by rw [abs_mul]; exact mul_le_mul h2 hx' (abs_nonneg _) (by positivity)
  have a3 : |lam*c| ≤ lam*B := by rw [abs_mul, abs_of_pos l0]; exact mul_le_mul_of_nonneg_left hc l0.le
  have := H.tot
  rw [abs_le] at *; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, hr.1, hr.2]
lemma A1b {ga gb α : ℝ} (ha : |ga| ≤ 1) (hb : |gb| ≤ 2*B) (hα : |α| ≤ 2*B^4) : |t*(k*ga)*p⁻¹ + t*gb*α| ≤ B^2*lam + 4*B^5 := by
  have B0 := H.B0; have l0 := H.l0; have lam0 := H.lam0; have t0 := H.tp; have k0 := H.k0; have p0 := inv_pos.2 H.p0
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_mul, abs_of_pos t0, abs_of_pos k0, abs_of_pos p0]
    calc _ ≤ 1*(B*(lam*l)*1)*(B/l) := by gcongr; exacts [H.t1, H.k2, H.ip]
      _ = _ := by field_simp
  · rw [abs_mul, abs_mul, abs_of_pos t0]
    calc _ ≤ 1*(2*B)*(2*B^4) := by gcongr; exact H.t1
      _ = _ := by ring
lemma A2b {gb β : ℝ} (hb : |gb| ≤ 2*B) (hβ : |β| ≤ 2*B^2) : |t*gb*β| ≤ 4*B^3 := by
  have B0 := H.B0; have t0 := H.tp
  rw [abs_mul, abs_mul, abs_of_pos t0]
  calc _ ≤ 1*(2*B)*(2*B^2) := by gcongr; exact H.t1
    _ = _ := by ring
/-- the first coordinate is not small -/
lemma a0b {ga gb a d : ℝ} (ga0 : 2/25 ≤ ga) (hb : |gb| ≤ 2*B) (ha : 1 ≤ B*|a|) (hdd : |d| ≤ B) : l ≤ |t*(k*ga)*(p⁻¹*(l*a)) - t*gb*(p⁻¹*d)| := by
  have B0 := H.B0; have l0 := H.l0; have lam0 := H.lam0; have t0 := H.tp; have k0 := H.k0; have p0 := H.p0; have pi := inv_pos.2 H.p0
  have g0 : 0 < ga := by linarith
  have h2 : |t*gb*(p⁻¹*d)| ≤ 2*B^3*l := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos t0, abs_of_pos pi]
    calc _ ≤ 1*(2*B)*(B/l*B) := by gcongr; exacts [H.t1, H.ip]
      _ = 2*B^3/l := by ring
      _ ≤ 2*B^3 := div_le_self (by positivity) H.l1
      _ ≤ _ := le_mul_of_one_le_right (by positivity) H.l1
  have h1 : 2*lam*l ≤ 25*B^4*|t*(k*ga)*(p⁻¹*(l*a))| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos t0, abs_of_pos k0, abs_of_pos g0, abs_of_pos pi, abs_of_pos l0]
    have e : l ≤ (B*l*p⁻¹) * l := by
      refine le_mul_of_one_le_left l0.le ?_
      rw [← div_eq_mul_inv, le_div_iff₀ p0, one_mul]; exact H.p2
    calc 2*lam*l = 1 * (lam*l*(2*1)) := by ring
      _ ≤ (B*t) * ((B*k)*(25*ga*(B*|a|))) := mul_le_mul H.t0 (mul_le_mul H.k1 (mul_le_mul (by linarith) ha zero_le_one (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = 25*B^3*(t*(k*ga)*|a|) * 1 := by ring
      _ ≤ 25*B^3*(t*(k*ga)*|a|) * (B*l*p⁻¹) := by
        gcongr; rw [← div_eq_mul_inv, le_div_iff₀ p0, one_mul]; exact H.p2
      _ = _ := by ring
  have B2 := H.B2; have B1 := H.B1
  have k3 : 25*B^4*(2*B^3 + 1) ≤ 2*lam := by
    have : (2:ℝ)^6 ≤ B^6 := pow_le_pow_left₀ (by norm_num) B2 6
    have b3 : 1 ≤ B^3 := one_le_pow₀ B1
    calc 25*B^4*(2*B^3+1) ≤ 25*B^4*(3*B^3) := by gcongr; linarith
      _ = 75*B^7 := by ring
      _ ≤ 2*(2^6*B^7) := by nlinarith [pow_pos B0 7]
      _ ≤ 2*(B^6*B^7) := by gcongr
      _ = 2*B^13 := by ring
      _ ≤ 2*B^20 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B1 (by norm_num)) (by norm_num)
      _ ≤ _ := by linarith [H.hl]
  have k4 : 25*B^4*((2*B^3+1)*l) ≤ 25*B^4*|t*(k*ga)*(p⁻¹*(l*a))| := by nlinarith
  have k5 := le_of_mul_le_mul_left k4 (by positivity)
  have := abs_sub_abs_le_abs_sub (t*(k*ga)*(p⁻¹*(l*a))) (t*gb*(p⁻¹*d))
  linarith
end CrB
end Crumple
