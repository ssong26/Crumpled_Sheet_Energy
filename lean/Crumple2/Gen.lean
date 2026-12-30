import Crumple2.Frm
/-! # A small generic vector on which finitely many affine functions do not vanish -/
open Real Set
noncomputable section
namespace Crumple
/-- an affine function `(f, u)` on `R³` -/
def af (p : ℝ × ℝ × ℝ × ℝ) (x : ℝ × ℝ × ℝ) : ℝ := p.1 + (p.2.1 * x.1 + p.2.2.1 * x.2.1 + p.2.2.2 * x.2.2)
def okf (B : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : Prop := (|p.2.1| ≤ B ∧ |p.2.2.1| ≤ B ∧ |p.2.2.2| ≤ B) ∧ (1 ≤ B * |p.2.1| ∨ 1 ≤ B * |p.2.2.1| ∨ 1 ≤ B * |p.2.2.2|)
lemma two_val {t s D : ℝ} (h : 2*D ≤ |s|) : D ≤ |t| ∨ D ≤ |t+s| := by
  by_contra k; push Not at k
  have := abs_sub (t+s) t; rw [add_sub_cancel_left] at this; linarith [k.1, k.2]
theorem gen {B : ℝ} (B1 : 1 ≤ B) (n : ℕ) : ∃ η > 0, η ≤ 1 ∧ ∀ L : List (ℝ × ℝ × ℝ × ℝ), L.length ≤ n → (∀ p ∈ L, okf B p) →
    ∃ x : ℝ × ℝ × ℝ, (|x.1| ≤ n ∧ |x.2.1| ≤ n ∧ |x.2.2| ≤ n) ∧ ∀ p ∈ L, η ≤ |af p x| := by
  induction n with
  | zero => exact ⟨1, one_pos, le_rfl, fun L h _ => ⟨0, by simp, by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]; simp⟩⟩
  | succ n ih =>
    obtain ⟨η, η0, η1, H⟩ := ih
    have B0 : 0 < B := by linarith
    refine ⟨η/(4*B^2), by positivity, ?_, fun L hL ok => ?_⟩
    · rw [div_le_iff₀ (by positivity)]; nlinarith
    have hs : η/(4*B^2) ≤ η/2 := by gcongr; nlinarith
    match L with
    | [] => exact ⟨0, by simp; positivity, by simp⟩
    | q :: L =>
      obtain ⟨x, ⟨x1, x2, x3⟩, h⟩ := H L (by simpa using hL) (fun p hp => ok p (List.mem_cons_of_mem _ hp))
      set r := η/(2*B) with hr
      have r0 : 0 < r := by positivity
      have r1 : r ≤ 1 := by rw [hr, div_le_iff₀ (by positivity)]; linarith
      have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have rB : B * r = η/2 := by rw [hr]; field_simp
      have up : ∀ a : ℝ, |a| ≤ n → |a + r| ≤ (n+1:ℕ) := fun a ha => by
        push_cast; rw [abs_le] at *; constructor <;> linarith [ha.1, ha.2]
      have up0 : ∀ a : ℝ, |a| ≤ n → |a| ≤ (n+1:ℕ) := fun a ha => by push_cast; linarith
      -- one direction in which `q` varies
      have key : ∀ y : ℝ × ℝ × ℝ, (|y.1| ≤ (n+1:ℕ) ∧ |y.2.1| ≤ (n+1:ℕ) ∧ |y.2.2| ≤ (n+1:ℕ)) → (∀ p, okf B p → |af p y - af p x| ≤ B * r) → 1 ≤ B * (|af q y - af q x|/r) →
          ∃ x : ℝ × ℝ × ℝ, (|x.1| ≤ (n+1:ℕ) ∧ |x.2.1| ≤ (n+1:ℕ) ∧ |x.2.2| ≤ (n+1:ℕ)) ∧ ∀ p ∈ q :: L, η/(4*B^2) ≤ |af p x| := fun y yb h1 h2 => by
        have h3 : 2*(η/(4*B^2)) ≤ |af q y - af q x| := by
          have : r ≤ B * |af q y - af q x| := by
            have := mul_le_mul_of_nonneg_right h2 r0.le
            rw [one_mul] at this; exact this.trans (le_of_eq (by field_simp))
          rw [show 2*(η/(4*B^2)) = r/B by rw [hr]; field_simp; ring, div_le_iff₀ B0]; linarith
        rcases two_val (t := af q x) h3 with k | k
        · refine ⟨x, ⟨up0 _ x1, up0 _ x2, up0 _ x3⟩, fun p hp => ?_⟩
          rcases List.mem_cons.1 hp with rfl | hp
          · exact k
          · exact hs.trans ((by linarith : η/2 ≤ η).trans (h p hp))
        · rw [add_sub_cancel] at k
          refine ⟨y, yb, fun p hp => ?_⟩
          rcases List.mem_cons.1 hp with rfl | hp
          · exact k
          · have a := h p hp; have b := h1 p (ok p (List.mem_cons_of_mem _ hp))
            rw [rB] at b
            have := abs_sub_abs_le_abs_sub (af p x) (af p y); rw [abs_sub_comm] at this
            linarith
      obtain ⟨-, o⟩ := ok q List.mem_cons_self
      rcases o with o | o | o
      · refine key (x.1 + r, x.2.1, x.2.2) ⟨up _ x1, up0 _ x2, up0 _ x3⟩ (fun p hp => ?_) ?_
        · rw [show af p (x.1 + r, x.2.1, x.2.2) - af p x = p.2.1 * r by unfold af; ring, abs_mul, abs_of_pos r0]; gcongr; exact hp.1.1
        · rw [show af q (x.1 + r, x.2.1, x.2.2) - af q x = q.2.1 * r by unfold af; ring, abs_mul, abs_of_pos r0, mul_div_cancel_right₀ _ r0.ne']; exact o
      · refine key (x.1, x.2.1 + r, x.2.2) ⟨up0 _ x1, up _ x2, up0 _ x3⟩ (fun p hp => ?_) ?_
        · rw [show af p (x.1, x.2.1 + r, x.2.2) - af p x = p.2.2.1 * r by unfold af; ring, abs_mul, abs_of_pos r0]; gcongr; exact hp.1.2.1
        · rw [show af q (x.1, x.2.1 + r, x.2.2) - af q x = q.2.2.1 * r by unfold af; ring, abs_mul, abs_of_pos r0, mul_div_cancel_right₀ _ r0.ne']; exact o
      · refine key (x.1, x.2.1, x.2.2 + r) ⟨up0 _ x1, up0 _ x2, up _ x3⟩ (fun p hp => ?_) ?_
        · rw [show af p (x.1, x.2.1, x.2.2 + r) - af p x = p.2.2.2 * r by unfold af; ring, abs_mul, abs_of_pos r0]; gcongr; exact hp.1.2.2
        · rw [show af q (x.1, x.2.1, x.2.2 + r) - af q x = q.2.2.2 * r by unfold af; ring, abs_mul, abs_of_pos r0, mul_div_cancel_right₀ _ r0.ne']; exact o
end Crumple
