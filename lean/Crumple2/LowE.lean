import Crumple2.LowD
/-! # The lower half of a bend is a list of rungs -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple.Casc
open Crumple Crumple.Star Vt
variable {c b l : ℝ} {S : Cas b (b^2/l^2)}

lemma cD_gr {b r a a' n : ℝ} : cD (gr b r a n) (gr b r a' n) = pl 1 0 := by unfold cD gr pl; simp
section
variable {b : ℝ} (b0 : 0 < b) (b1 : b ≤ 1/10)
include b0 b1
lemma gr_Q (a n : ℝ) : pp (gr b (ρr b) (1/8) n) (15/64) (pl 1 0) (1/2) (gN b ((n+1/2)*b)) = gr b (ρr b * cos (b/2)) (23/64) (n+1/2) := by
  have h := ρ_sin b0 b1
  have e1 : n*b = (n+1/2)*b - b/2 := by ring
  unfold pp gr gN pl; ext <;> simp only
  · norm_num
  · ring
  · ring
  · rw [e1, sin_sub]; generalize (n+1/2)*b = ψ
    rw [show ∀ r S C : ℝ, (r*(sin ψ*C - cos ψ*S) - (ψ-b/2))/b^3 = (r*C*sin ψ - cos ψ*(r*S) - (ψ-b/2))/b^3 from fun _ _ _ => by ring, h]; field_simp; ring
  · rw [e1, cos_sub]; generalize (n+1/2)*b = ψ
    rw [show ∀ r S C : ℝ, (1 - r*(cos ψ*C + sin ψ*S))/b^2 = (1 - r*C*cos ψ - sin ψ*(r*S))/b^2 from fun _ _ _ => by ring, h]; field_simp; ring
lemma gr_step (a n : ℝ) : gr b (ρr b) a (n+1) = pp (gr b (ρr b) a n) 0 (pl 1 0) 1 (gN b ((n+1/2)*b)) := by
  have h := pp_U (U := gr b (ρr b) a n) (U' := gr b (ρr b) a (n+1)) (by simp [gr]) rfl (pl 1 0)
  rw [cN_gr b0 b1] at h; rw [← h]; congr 1; simp [gr]
lemma gr_Q' (a n : ℝ) : pp (gr b (ρr b) (1/8) (n+1)) (15/64) (pl 1 0) (-(1/2)) (gN b ((n+1/2)*b)) = gr b (ρr b * cos (b/2)) (23/64) (n+1/2) := by
  rw [← gr_Q b0 b1 a, gr_step b0 b1]; unfold pp; ext <;> simp only <;> ring
/-- bound for the points of the cylinder -/
lemma gr_B (h1 : Lb 3 1 1 0 (gr b (ρr b) (1/8) 1)) (j : ℕ) : Lb (3 + j*(1+(j+1:ℝ)^2)) 1 1 0 (gr b (ρr b) (1/8) (j+1)) := by
  induction j with
  | zero => simpa using h1
  | succ j ih =>
    have g := gN_B b0 (k := (j+1)+1/2) (by positivity)
    have s := gr_step b0 b1 (1/8) ((j:ℝ)+1)
    have big : 3 + j*(1+(j+1:ℝ)^2) + (1 + ((j+1)+1/2:ℝ)^2) ≤ 3 + ((j+1:ℕ):ℝ)*(1+(((j+1:ℕ):ℝ)+1)^2) := by push_cast; nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    push_cast at big ⊢
    rw [s]
    unfold Lb Ob at *; simp only [pow_one, one_pow, mul_one, pow_zero] at *
    have k : ∀ {x y : ℝ}, |x| ≤ 3 + j*(1+(j+1:ℝ)^2) → |y| ≤ 1 + ((j+1)+1/2:ℝ)^2 → |x + (0*(0:ℝ) + 1*y)| ≤ 3 + ((j:ℝ)+1)*(1+((j:ℝ)+1+1)^2) := fun {x y} hx hy => by
      rw [zero_mul, zero_add, one_mul]; exact (abs_add_le _ _).trans (by linarith)
    refine ⟨?_, k ih.2.1 g.2.1, k ih.2.2.1 g.2.2.1, k ih.2.2.2.1 g.2.2.2.1, k ih.2.2.2.2 g.2.2.2.2⟩
    have := k ih.1 g.1; simpa [pp, pl] using this
end
lemma near_Lb {P Q : L5} {q : ℝ} (h : Near (1/1000) P Q) (k : |Q.a| ≤ q ∧ |Q.b| ≤ q ∧ |Q.X| ≤ q ∧ |Q.Y| ≤ q ∧ |Q.Z| ≤ q) : Lb (q+1) 1 1 0 P := by
  have t : ∀ {x y : ℝ}, |x-y| ≤ 1/1000 → |y| ≤ q → |x| ≤ q+1 := fun {x y} h k => by
    have := abs_add_le (x-y) y; rw [sub_add_cancel] at this; linarith
  unfold Lb Ob; simp only [pow_one, one_pow, mul_one, pow_zero]
  exact ⟨t h.1 k.1, t h.2.1 k.2.1, t h.2.2.1 k.2.2.1, t h.2.2.2.1 k.2.2.2.1, t h.2.2.2.2 k.2.2.2.2⟩
lemma Ul_B : ∀ i ≤ 6, |(Ul i).a| ≤ 2 ∧ |(Ul i).b| ≤ 2 ∧ |(Ul i).X| ≤ 2 ∧ |(Ul i).Y| ≤ 2 ∧ |(Ul i).Z| ≤ 2 := by
  intro i h; interval_cases i <;> unfold Ul <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [abs_le]
lemma Dl_B : ∀ i ≤ 6, |(Dl i).a| ≤ 6 ∧ |(Dl i).b| ≤ 6 ∧ |(Dl i).X| ≤ 6 ∧ |(Dl i).Y| ≤ 6 ∧ |(Dl i).Z| ≤ 6 := by
  intro i h; interval_cases i <;> unfold Dl <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [abs_le]
lemma Nl_B : ∀ i ≤ 5, |(Nl i).a| ≤ 2 ∧ |(Nl i).b| ≤ 2 ∧ |(Nl i).X| ≤ 2 ∧ |(Nl i).Y| ≤ 2 ∧ |(Nl i).Z| ≤ 2 := by
  intro i h; interval_cases i <;> unfold Nl <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [abs_le]
def Bl (M : ℕ) : ℝ := (2*M+10)^3
namespace LowS
variable (L : LowS b l S)
include L
lemma U6 : S.V (Lf 6) = gr b (ρr b) (1/8) 1 := by have := L.gU 0; simpa using this
lemma bU (M i : ℕ) (hi : i ≤ 2*M+5) : Lb (Bl M) 1 1 0 (S.V (Lf i)) := by
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have B3 : (3:ℝ) ≤ Bl M := by unfold Bl; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) (by linarith : (10:ℝ) ≤ 2*M+10) 3]
  rcases Nat.lt_or_ge i 6 with h | h
  · refine (near_Lb (L.U i (by omega)) (Ul_B i (by omega))).up1 (by linarith)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h1 : Lb 3 1 1 0 (gr b (ρr b) (1/8) 1) := by rw [← L.U6]; exact (near_Lb (L.U 6 le_rfl) (Ul_B 6 le_rfl)).up1 (by norm_num)
    rw [L.gU]; refine (gr_B L.b0 L.b1 h1 j).up1 ?_
    have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have jM : (j:ℝ) ≤ 2*M := by have : j ≤ 2*M := by omega
                                exact_mod_cast this
    unfold Bl; calc 3 + (j:ℝ)*(1+(j+1)^2) ≤ 3 + (2*M)*(1+(2*M+1)^2) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg M0 M0]
lemma gD (j : ℕ) : cD (S.V (Lf (j+6))) (S.V (Rt (j+6))) = pl 1 0 := by
  obtain ⟨x, -, hx⟩ := L.gW
  rw [L.gU, show S.V (Rt (j+6)) = gr b (ρr b) x (j+1) from (hx (j+1)).trans (by push_cast; rfl), cD_gr]
lemma gNN (j : ℕ) : cN (S.V (Lf (j+6))) (S.V (Lf (j+6+1))) = gN b (((j+1:ℝ)+1/2)*b) := by
  rw [show j+6+1 = (j+1)+6 by ring, L.gU, L.gU, ← cN_gr L.b0 L.b1 (1/8)]; push_cast; rfl
lemma bD (M i : ℕ) : Lb (Bl M) 1 1 0 (cD (S.V (Lf i)) (S.V (Rt i))) := by
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have B3 : (7:ℝ) ≤ Bl M := by unfold Bl; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) (by linarith : (10:ℝ) ≤ 2*M+10) 3]
  rcases Nat.lt_or_ge i 6 with h | h
  · exact (near_Lb (L.D i (by omega)) (Dl_B i (by omega))).up1 (by linarith)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [L.gD]; unfold Lb Ob pl; simp only [pow_one, one_pow, mul_one, pow_zero, abs_zero, abs_one]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
lemma bN (M i : ℕ) (hi : i ≤ 2*M+5) : Lb (Bl M) 1 1 0 (cN (S.V (Lf i)) (S.V (Lf (i+1)))) := by
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have B3 : (3:ℝ) ≤ Bl M := by unfold Bl; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) (by linarith : (10:ℝ) ≤ 2*M+10) 3]
  rcases Nat.lt_or_ge i 6 with h | h
  · exact (near_Lb (L.N i (by omega)) (Nl_B i (by omega))).up1 (by linarith)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [L.gNN]; refine (gN_B L.b0 (by positivity)).up1 ?_
    have jM : (j:ℝ) ≤ 2*M := by have : j ≤ 2*M := by omega
                                exact_mod_cast this
    unfold Bl; calc 1 + ((j:ℝ)+1+1/2)^2 ≤ 1 + (2*M+1+1/2)^2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg M0 M0, mul_nonneg (mul_nonneg M0 M0) M0]
end LowS
end Crumple.Casc
