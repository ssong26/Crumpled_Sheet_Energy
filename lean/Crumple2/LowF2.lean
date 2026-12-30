import Crumple2.LowF
/-! # The folds of the rungs are not folded back -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple.Casc
open Crumple Crumple.Star Vt
variable {c b l : ℝ} {S : Cas b (b^2/l^2)}
lemma f2_gN (b0 : 0 < b) (b1 : b ≤ 1/10) (ψ x : ℝ) : (b^2 + x * (pl 1 0).b^2) * et (b^2) x (gN b (ψ+b)) (gN b ψ) ≤ 3 := by
  have e : et (b^2) x (gN b (ψ+b)) (gN b ψ) = (2 - 2*cos b)/b^2 := by
    unfold et gN; rw [cos_add, sin_add]; simp only; field_simp
    linear_combination (1 - 2*cos b + cos b^2 + sin b^2) * sin_sq_add_cos_sq ψ + sin_sq_add_cos_sq b
  rw [e]; unfold pl; simp only; rw [show (b^2 + x*0^2) * ((2 - 2*cos b)/b^2) = 2 - 2*cos b by field_simp; ring]
  have := neg_one_le_cos b
  have := one_sub_sq_div_two_le_cos (x := b); nlinarith
/-- end points of a rung: the facets are close to the limits -/
lemma f2_near {D N N' : L5} {x y : L5} {nd : ℝ} (b0 : 0 < b) (b1 : b ≤ 1/10) (l1 : 1 ≤ l) (hD : |D.b - nd| ≤ 1/1000) (hd' : |nd| ≤ 6) (h : Near (1/50) N x) (h' : Near (1/50) N' y)
    (e : |x.X - y.X| ≤ 2 ∧ |x.Y - y.Y| ≤ 1 ∧ |x.Z - y.Z| ≤ 3/2) : (b^2 + b^2/l^2 * D.b^2) * et (b^2) (b^2/l^2) N N' ≤ 3 := by
  obtain ⟨-, -, a1, a2, a3⟩ := h; obtain ⟨-, -, a1', a2', a3'⟩ := h'; obtain ⟨e1, e2, e3⟩ := e
  have t : ∀ {u v u' v' m : ℝ}, |u-u'| ≤ 1/50 → |v-v'| ≤ 1/50 → |u'-v'| ≤ m → (u-v)^2 ≤ (m+1/25)^2 := fun {u v u' v' m} p q r => by
    refine sq_le_sq' ?_ ?_ <;> rw [abs_le] at * <;> linarith [p.1, p.2, q.1, q.2, r.1, r.2]
  have b2 : b^2 ≤ 1/100 := by nlinarith
  have n1 : b^2/l^2 ≤ b^2 := div_le_self (sq_nonneg _) (one_le_pow₀ l1)
  have n0 : 0 ≤ b^2/l^2 := by positivity
  have x1 := t a1 a1' e1; have x2 := t a2 a2' e2; have x3 := t a3 a3' e3
  have d : D.b^2 ≤ 37 := by
    have : |D.b| ≤ 6.001 := by rw [abs_le] at *; constructor <;> linarith [hD.1, hD.2, hd'.1, hd'.2]
    rw [← sq_abs]; nlinarith [abs_nonneg D.b]
  have f : b^2 + b^2/l^2 * D.b^2 ≤ 38/100 := by nlinarith [mul_le_mul n1 d (sq_nonneg _) (sq_nonneg b)]
  have g : et (b^2) (b^2/l^2) N N' ≤ 3 := by
    unfold et
    have y1 := mul_le_mul b2 x2 (sq_nonneg _) (by norm_num); have y2 := mul_le_mul (n1.trans b2) x1 (sq_nonneg _) (by norm_num)
    linarith
  have g0 : 0 ≤ et (b^2) (b^2/l^2) N N' := by unfold et; positivity
  nlinarith [mul_le_mul f g g0 (by norm_num)]
lemma _root_.Crumple.Casc.LowS.nn (L : LowS b l S) (i : ℕ) (h : i ≤ 6) : Near (1/50) (cN (S.V (Lf i)) (S.V (Lf (i+1)))) (if i = 6 then ⟨0, 1, 0, -9/8, 3/2⟩ else Nl i) := by
  by_cases k : i = 6
  · subst k; rw [if_pos rfl]
    have g := L.gNN 0; change cN (S.V (Lf 6)) (S.V (Lf 7)) = _ at g
    show Near _ (cN (S.V (Lf 6)) (S.V (Lf 7))) _; rw [g]
    have b0 := L.b0; have b1 := L.b1
    set x := (((0:ℕ):ℝ)+1+1/2)*b with hx
    have ex : x = 3/2*b := by rw [hx]; push_cast; ring
    have x0 : 0 < x := by rw [ex]; positivity
    have x1 : x ≤ 1 := by rw [ex]; linarith
    have bb : b^2 ≤ 1/100 := by nlinarith
    have s1 := sin_lt x0; have s2 := sin_gt_sub_cube x0
    have c1 := one_sub_sq_div_two_le_cos (x := x); have c2 := cos_bound (x := x) (by rw [abs_of_pos x0]; exact x1)
    rw [abs_of_pos x0] at c2; have c2 := (abs_le.1 c2).2
    have p2 : 0 < b^2 := by positivity
    refine ⟨by show |(0:ℝ)-0| ≤ _; norm_num, by show |(1:ℝ)-1| ≤ _; norm_num, by show |(0:ℝ)-0| ≤ _; norm_num, ?_, ?_⟩
    · show |(cos x - 1)/b^2 - -9/8| ≤ _
      rw [show (cos x - 1)/b^2 - -9/8 = (cos x - 1 + 9/8*b^2)/b^2 by field_simp; ring, abs_div, abs_of_pos p2, div_le_iff₀ p2, abs_le]
      rw [ex] at c1 c2 ⊢
      constructor <;> nlinarith [mul_pos p2 p2]
    · show |sin x/b - 3/2| ≤ _
      rw [show sin x/b - 3/2 = (sin x - 3/2*b)/b by field_simp, abs_div, abs_of_pos b0, div_le_iff₀ b0, abs_le]
      rw [ex] at s1 s2 ⊢
      constructor <;> nlinarith [mul_pos p2 b0]
  · rw [if_neg k]; exact (L.N i (by omega)).mono (by norm_num)
end Crumple.Casc
