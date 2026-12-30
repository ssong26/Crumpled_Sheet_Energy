import Crumple2.FrmS
/-! # The functionals of the apex vector are not degenerate -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc

/-- the apex vector in the units of a strip -/
def oL (lam κ b k : ℝ) (c : E3) : L5 := ⟨0, 0, lam*k*c 0/(κ*b^2), lam*c 1/(κ*b^2), lam*c 2/(κ*b)⟩
lemma oL_sp {lam κ b k : ℝ} (κ0 : κ ≠ 0) (b0 : b ≠ 0) (k0 : k ≠ 0) (c : E3) : Casc.sp b k (oL lam κ b k c) = (lam/κ) • c := by
  unfold Casc.sp oL; ext i; fin_cases i <;> simp <;> field_simp
section
variable {B θ l : ℝ} {Lm Lp : E2 →ₗᵢ[ℝ] E3} {q : E2} {C : E3} {A : Sim} {φ : ℝ} (H : Frm B θ l Lm Lp q C A φ)
/-- the scaled vector `(x/l, y, z)` -/
def dv (θ l : ℝ) (x : ℝ × ℝ × ℝ) : E3 := !₂[θ^2/l*x.1, θ^2*x.2.1, θ*x.2.2]
lemma sym_dot (G : E3 ≃ₗᵢ[ℝ] E3) (g h : ℝ) (D : E3) : g * (G.symm D) 1 + h * (G.symm D) 2 = ⟪G !₂[0,g,h], D⟫_ℝ := by
  have : ⟪G !₂[0,g,h], D⟫_ℝ = ⟪!₂[0,g,h], G.symm D⟫_ℝ := by rw [← G.inner_map_map _ (G.symm D), G.apply_symm_apply]
  rw [this, inner3]; simp
include H
lemma tv_col {g h : ℝ} (r : 1/2 ≤ g^2+h^2) (g1 : |g| ≤ 1) (l1 : 1 ≤ l) :
    1 ≤ 8*B * (|(A.G !₂[0,g,h]) 0|/l + |(A.G !₂[0,g,h]) 1| + |(A.G !₂[0,g,h]) 2|) := by
  have B1 := H.B1
  set T := A.G !₂[0,g,h] with hT
  set E := A.G !₂[1,0,0] with hE
  have nT : 1/2 ≤ T 0^2 + T 1^2 + T 2^2 := by
    have : ⟪T, T⟫_ℝ = g^2+h^2 := by rw [hT, A.G.inner_map_map, inner3]; simp; ring
    rw [inner3] at this; linarith
  have nE : E 0^2 + E 1^2 + E 2^2 = 1 := by
    have : ⟪E, E⟫_ℝ = 1 := by rw [hE, A.G.inner_map_map, inner3]; simp
    rw [inner3] at this; linarith
  have eT : E 0 * T 0 + E 1 * T 1 + E 2 * T 2 = 0 := by rw [← inner3, hE, hT, A.G.inner_map_map, inner3]; simp
  have s : 1/2 ≤ |T 0| + |T 1| + |T 2| := by
    by_contra k; push Not at k
    have a := abs_nonneg (T 0); have b := abs_nonneg (T 1); have c := abs_nonneg (T 2)
    have : T 0^2 + T 1^2 + T 2^2 ≤ (|T 0| + |T 1| + |T 2|)^2 := by rw [← sq_abs (T 0), ← sq_abs (T 1), ← sq_abs (T 2)]; nlinarith [mul_nonneg a b, mul_nonneg a c, mul_nonneg b c]
    nlinarith
  by_cases hl : B ≤ l
  · have e0 := H.e0 hl
    rw [← hE] at e0
    have h1 : |E 1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (E 0), sq_nonneg (E 2)]
    have h2 : |E 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (E 0), sq_nonneg (E 1)]
    have : |E 0| * |T 0| ≤ |T 1| + |T 2| := by
      rw [← abs_mul, show E 0 * T 0 = -(E 1 * T 1 + E 2 * T 2) by linarith, abs_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]; nlinarith [abs_nonneg (T 1), abs_nonneg (T 2)]
    have k : |T 0| ≤ B * (|T 1| + |T 2|) := by
      calc |T 0| ≤ (B * |E 0|) * |T 0| := le_mul_of_one_le_left (abs_nonneg _) e0
        _ = B * (|E 0| * |T 0|) := by ring
        _ ≤ _ := by gcongr
    have : 0 ≤ |T 0|/l := by positivity
    nlinarith [abs_nonneg (T 1), abs_nonneg (T 2), mul_nonneg (by linarith : 0 ≤ B) this]
  · push Not at hl
    have : |T 0| ≤ B * (|T 0|/l) := by rw [← mul_div_assoc, le_div_iff₀ (by linarith)]; nlinarith [abs_nonneg (T 0)]
    nlinarith [abs_nonneg (T 1), abs_nonneg (T 2)]
lemma row2 (g h : ℝ) : (A.G !₂[0,g,h]) 2^2 + (A.G !₂[0,-h,g]) 2^2 = (g^2+h^2) * (1 - (A.G !₂[1,0,0]) 2^2) ∧ |(A.G !₂[0,g,h]) 2| ≤ |g| * (B*θ) + |h| := by
  set z : E3 := !₂[0,0,1] with hz
  have e : ∀ x : E3, (A.G x) 2 = x 0 * (A.G.symm z) 0 + x 1 * (A.G.symm z) 1 + x 2 * (A.G.symm z) 2 := fun x => by
    have : ⟪A.G x, z⟫_ℝ = ⟪x, A.G.symm z⟫_ℝ := by rw [← A.G.inner_map_map x, A.G.apply_symm_apply]
    rw [inner3, inner3] at this; simpa [hz] using this
  have n : (A.G.symm z) 0^2 + (A.G.symm z) 1^2 + (A.G.symm z) 2^2 = 1 := by
    have : ⟪A.G.symm z, A.G.symm z⟫_ℝ = 1 := by rw [A.G.symm.inner_map_map, inner3]; simp [hz]
    rw [inner3] at this; linarith
  have z1 := H.z1; rw [e] at z1; simp at z1
  constructor
  · rw [e, e, e]; simp; linear_combination (g^2+h^2) * n
  · rw [e]; simp
    have k : |(A.G.symm z) 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((A.G.symm z) 0), sq_nonneg ((A.G.symm z) 1)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (by gcongr) (mul_le_of_le_one_right (abs_nonneg _) k)
lemma tn_col {g h : ℝ} (r : 1/2 ≤ g^2+h^2) (r1 : g^2+h^2 ≤ 1) (hh : |h| ≤ B*θ) (l1 : 1 ≤ l) (θ0 : 0 < θ) (θ1 : θ ≤ 1) :
    1 ≤ 64*B^2 * (θ*|(A.G !₂[0,-h,g]) 0|/l + θ*|(A.G !₂[0,-h,g]) 1| + |(A.G !₂[0,-h,g]) 2|) := by
  have B1 := H.B1
  by_cases k : θ ≤ 1/(8*B)
  · obtain ⟨a, b⟩ := row2 H g h
    have hB : B * θ ≤ 1/8 := by rw [le_div_iff₀ (by positivity)] at k; linarith
    have g1 : |g| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg h]
    have b' : |(A.G !₂[0,g,h]) 2| ≤ 1/4 := by
      have : |g| * (B*θ) ≤ 1*(1/8) := by gcongr
      linarith
    have z0 := H.z0.trans hB
    have x1 : (A.G !₂[0,g,h]) 2^2 ≤ (1/4)^2 := sq_le_sq' (abs_le.1 b').1 (abs_le.1 b').2
    have x2 : (A.G !₂[1,0,0]) 2^2 ≤ (1/8)^2 := sq_le_sq' (abs_le.1 z0).1 (abs_le.1 z0).2
    have x3 : (1/4:ℝ)^2 ≤ (A.G !₂[0,-h,g]) 2^2 := by nlinarith
    have x4 : 1/4 ≤ |(A.G !₂[0,-h,g]) 2| := by rw [← sq_abs ((A.G !₂[0,-h,g]) 2)] at x3; exact (sq_le_sq₀ (by norm_num) (abs_nonneg _)).1 x3
    have l0 : 0 < l := by linarith
    have : 0 ≤ θ*|(A.G !₂[0,-h,g]) 0|/l + θ*|(A.G !₂[0,-h,g]) 1| := by positivity
    nlinarith
  · push Not at k
    have t : 1 ≤ 8*B*θ := by rw [div_lt_iff₀ (by positivity)] at k; linarith
    have a := tv_col H (g := -h) (h := g) (by linarith) (by rw [abs_neg, abs_le]; constructor <;> nlinarith [sq_nonneg g]) l1
    have l0 : 0 < l := by linarith
    generalize |(A.G !₂[0,-h,g]) 0| = x at *
    have x0 : 0 ≤ |(A.G !₂[0,-h,g]) 1| := abs_nonneg _
    have y0 : 0 ≤ |(A.G !₂[0,-h,g]) 2| := abs_nonneg _
    generalize |(A.G !₂[0,-h,g]) 1| = y at *
    generalize |(A.G !₂[0,-h,g]) 2| = z at *
    have : 0 ≤ 8*B*(x/l+y+z) := by linarith
    have a2 := mul_le_mul t a zero_le_one (by linarith)
    calc (1:ℝ) = 1*1 := by ring
      _ ≤ _ := a2
      _ = 64*B^2*(θ*x/l+θ*y+θ*z) := by ring
      _ ≤ _ := by
        have : θ * z ≤ z := mul_le_of_le_one_left y0 θ1
        gcongr
omit H in
lemma dv_lin (θ l δ : ℝ) (x : ℝ × ℝ × ℝ) (T : E3) : ⟪T, dv θ l (δ*x.1, δ*x.2.1, δ*x.2.2)⟫_ℝ = δ*θ^2*(T 0/l*x.1 + T 1*x.2.1 + T 2/θ*x.2.2) ∧
    ⟪T, dv θ l (δ*x.1, δ*x.2.1, δ*x.2.2)⟫_ℝ = δ*θ*(θ*T 0/l*x.1 + θ*T 1*x.2.1 + T 2*x.2.2) := by
  constructor <;> rw [inner3] <;> simp [dv]
  · by_cases h : θ = 0
    · rw [h]; simp
    · field_simp
  · ring
omit H in
lemma third {a b c D : ℝ} (hD : 0 ≤ D) (h : 1 ≤ D*(|a|+|b|+|c|)) : 1 ≤ 3*D*|a| ∨ 1 ≤ 3*D*|b| ∨ 1 ≤ 3*D*|c| := by
  by_contra k; push Not at k; nlinarith [k.1, k.2.1, k.2.2]
omit H in
lemma absG (G : E3 ≃ₗᵢ[ℝ] E3) {g h : ℝ} (r1 : g^2+h^2 ≤ 1) (i : Fin 3) : |(G !₂[0,g,h]) i| ≤ 1 := by
  have a : |(G !₂[0,g,h]) i| ≤ ‖G !₂[0,g,h]‖ := by simpa using PiLp.norm_apply_le (G !₂[0,g,h]) i
  refine a.trans ?_
  rw [G.norm_map, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp
  linarith
/-- the two functionals as functions of a perturbation -/
lemma fun_af (C1 : E3) {g h : ℝ} (r : 1/2 ≤ g^2+h^2) (r1 : g^2+h^2 ≤ 1) (hh : |h| ≤ B*θ) (l1 : 1 ≤ l) (θ0 : 0 < θ) (θ1 : θ ≤ 1) {δ : ℝ} (δ0 : 0 < δ) :
    (∃ p, okf (192*B^2) p ∧ ∀ x : ℝ × ℝ × ℝ, g * (A.G.symm (C1 + dv θ l (δ*x.1, δ*x.2.1, δ*x.2.2))) 1 + h * (A.G.symm (C1 + dv θ l (δ*x.1, δ*x.2.1, δ*x.2.2))) 2 = δ*θ^2 * af p x) ∧
    (∃ p, okf (192*B^2) p ∧ ∀ x : ℝ × ℝ × ℝ, g * (A.G.symm (C1 + dv θ l (δ*x.1, δ*x.2.1, δ*x.2.2))) 2 - h * (A.G.symm (C1 + dv θ l (δ*x.1, δ*x.2.1, δ*x.2.2))) 1 = δ*θ * af p x) := by
  have B1 := H.B1
  have l0 : 0 < l := by linarith
  have BB : B ≤ B^2 := by nlinarith
  have big : (1:ℝ) ≤ 192*B^2 := by nlinarith
  have r' : (-h)^2+g^2 ≤ 1 := by nlinarith
  have g1 : |g| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg h]
  have dl : ∀ x : ℝ, |x| ≤ 1 → |x/l| ≤ 1 := fun x hx => by
    rw [abs_div, abs_of_pos l0]; exact (div_le_self (abs_nonneg _) l1).trans hx
  have dt : ∀ x : ℝ, |x| ≤ 1 → |θ*x| ≤ 1 := fun x hx => by
    rw [abs_mul, abs_of_pos θ0]; exact (mul_le_mul θ1 hx (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
  constructor
  · set T := A.G !₂[0,g,h] with hT
    have a0 := absG A.G r1 0; have a1 := absG A.G r1 1; have a2 := (row2 H g h).2
    rw [← hT] at a0 a1 a2
    have a3 : |T 2/θ| ≤ 2*B := by
      rw [abs_div, abs_of_pos θ0, div_le_iff₀ θ0]
      have : |g| * (B*θ) ≤ 1*(B*θ) := by gcongr
      linarith
    refine ⟨(⟪T, C1⟫_ℝ/(δ*θ^2), T 0/l, T 1, T 2/θ), ⟨⟨(dl _ a0).trans big, a1.trans big, a3.trans (by nlinarith)⟩, ?_⟩, fun x => ?_⟩
    · have c := tv_col H r g1 l1
      rw [← hT] at c
      have e : |T 2| ≤ |T 2/θ| := by rw [abs_div, abs_of_pos θ0]; exact le_div_self (abs_nonneg _) θ0 θ1
      have e' : |T 0/l| = |T 0|/l := by rw [abs_div, abs_of_pos l0]
      have := third (a := T 0/l) (b := T 1) (c := T 2/θ) (D := 64*B^2) (by positivity) (c.trans (by rw [e']; gcongr; linarith))
      rw [show 3*(64*B^2) = 192*B^2 by ring] at this; exact this
    · rw [sym_dot, ← hT, inner_add_right, (dv_lin θ l δ x T).1]; unfold af; simp only; field_simp
  · set T := A.G !₂[0,-h,g] with hT
    have a0 := absG A.G r' 0; have a1 := absG A.G r' 1; have a2 := absG A.G r' 2
    rw [← hT] at a0 a1 a2
    refine ⟨(⟪T, C1⟫_ℝ/(δ*θ), θ*T 0/l, θ*T 1, T 2), ⟨⟨(dl _ (dt _ a0)).trans big, (dt _ a1).trans big, a2.trans big⟩, ?_⟩, fun x => ?_⟩
    · have c := tn_col H r r1 hh l1 θ0 θ1
      rw [← hT] at c
      have e' : |θ*T 0/l| = θ*|T 0|/l := by rw [abs_div, abs_of_pos l0, abs_mul, abs_of_pos θ0]
      have e : |θ*T 1| = θ*|T 1| := by rw [abs_mul, abs_of_pos θ0]
      have := third (a := θ*T 0/l) (b := θ*T 1) (c := T 2) (D := 64*B^2) (by positivity) (by rw [e', e]; exact c)
      rw [show 3*(64*B^2) = 192*B^2 by ring] at this; exact this
    · rw [show ∀ u v : ℝ, g*u - h*v = (-h)*v + g*u by intros; ring, sym_dot, ← hT, inner_add_right, (dv_lin θ l δ x T).2]; unfold af; simp only; field_simp
omit H in
/-- the functionals of the star at a point of the edge of the hole -/
lemma Ft_oL {lam κ b k : ℝ} (κ0 : κ ≠ 0) (b0 : b ≠ 0) (N : L5) (c : E3) : Ft (b^2) N (oL lam κ b k c) = lam/(κ*b^2) * ((1+b^2*N.Y) * c 1 + b*N.Z * c 2) ∧
    Fn (b^2) N (oL lam κ b k c) = lam/(κ*b) * ((1+b^2*N.Y) * c 2 - b*N.Z * c 1) := by
  unfold Ft Fn oL; simp only; constructor <;> field_simp
end
end Crumple
