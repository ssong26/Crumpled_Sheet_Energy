import Crumple2.RdA
/-! # Rigid motion and gluing of lists of rungs -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Casc Crumple.Star
/-- rotation (`s = 1`) or reflection (`s = -1`) in space, in lifted form -/
def ro (b s ψ : ℝ) (P : L5) : L5 := ⟨P.a, P.b, P.X, (cos ψ*(P.b+b^2*P.Y) - s*sin ψ*(b*P.Z) - P.b)/b^2, (sin ψ*(P.b+b^2*P.Y) + s*cos ψ*(b*P.Z))/b⟩
def tr (y v w : ℝ) (P : L5) : L5 := ⟨P.a, P.b+y, P.X, P.Y+v, P.Z+w⟩
lemma bf_ro {b s : ℝ} (b0 : b ≠ 0) (hs : s^2 = 1) (ψ ν : ℝ) (P Q : L5) : bf (b^2) ν (ro b s ψ P) (ro b s ψ Q) = bf (b^2) ν P Q := by
  have h := sin_sq_add_cos_sq ψ
  unfold bf ro; simp only; field_simp
  linear_combination ((P.b+b^2*P.Y)*(Q.b+b^2*Q.Y) + s^2*(b*P.Z)*(b*Q.Z)) * h + (b^2*P.Z*Q.Z) * hs
lemma pp_ro (b s ψ y v z : ℝ) (U : L5) (t : ℝ) (D : L5) (h : ℝ) (N : L5) : pp (tr y v z (ro b s ψ U)) t (ro b s ψ D) h (ro b s ψ N) = tr y v z (ro b s ψ (pp U t D h N)) := by
  unfold pp ro tr; ext <;> simp only <;> ring
def rS (s ψ : ℝ) (x : E3) : E3 := !₂[x 0, cos ψ * x 1 - s * sin ψ * x 2, sin ψ * x 1 + s * cos ψ * x 2]
lemma ph_ro (l b s ψ y v z : ℝ) (P : L5) : ph l (tr y v z (ro b s ψ P)) = ph l P + pt 0 y := by unfold ph tr ro; ext i; fin_cases i <;> simp [pt]
lemma sp_ro {b : ℝ} (b0 : b ≠ 0) (l s ψ y v z : ℝ) (P : L5) : sp b l (tr y v z (ro b s ψ P)) = !₂[0, y+b^2*v, b*z] + rS s ψ (sp b l P) := by
  unfold sp tr ro rS; ext i; fin_cases i <;> simp <;> field_simp <;> ring
lemma ro_B {B b s ψ Q : ℝ} {P : L5} (b0 : 0 < b) (b1 : b ≤ 1) (hs : |s| = 1) (hψ : |ψ| ≤ Q * b) (h : Lb B 1 1 0 P) : Lb (B*(1+3*Q+Q^2)) 1 1 0 (ro b s ψ P) := by
  unfold Lb Ob at *; simp only [pow_one, one_pow, mul_one, pow_zero] at *
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have B0 : 0 ≤ B := (abs_nonneg _).trans h1
  have Q0 : 0 ≤ Q := by by_contra k; push_neg at k; nlinarith [abs_nonneg ψ]
  have big : B ≤ B*(1+3*Q+Q^2) := by nlinarith [mul_nonneg B0 Q0, mul_nonneg B0 (sq_nonneg Q)]
  have s1 : |sin ψ| ≤ Q * b := abs_sin_le_abs.trans hψ
  have c1 : |cos ψ| ≤ 1 := abs_cos_le_one _
  have c2 : |cos ψ - 1| ≤ Q^2 * b^2 := by
    have a := one_sub_sq_div_two_le_cos (x := ψ); have a' := cos_le_one ψ
    have : ψ^2 ≤ (Q*b)^2 := by rw [← sq_abs ψ]; exact pow_le_pow_left₀ (abs_nonneg _) hψ 2
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg (sq_nonneg Q) (sq_nonneg b)]
  refine ⟨h1.trans big, h2.trans big, h3.trans big, ?_, ?_⟩
  · have e : (ro b s ψ P).Y = (cos ψ - 1)/b^2 * P.b + cos ψ * P.Y - s * (sin ψ/b) * P.Z := by unfold ro; simp only; field_simp; ring
    have q1 : |(cos ψ - 1)/b^2| ≤ Q^2 := by rw [abs_div, abs_of_pos (by positivity : 0 < b^2), div_le_iff₀ (by positivity)]; exact c2
    have q2 : |sin ψ/b| ≤ Q := by rw [abs_div, abs_of_pos b0, div_le_iff₀ b0]; exact s1
    rw [e]
    calc _ ≤ |(cos ψ - 1)/b^2| * |P.b| + |cos ψ| * |P.Y| + |s| * |sin ψ/b| * |P.Z| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul (s * _), abs_mul s]; gcongr; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ Q^2 * B + 1 * B + 1 * Q * B := by rw [hs]; gcongr
      _ ≤ _ := by nlinarith [mul_nonneg B0 Q0]
  · have e : (ro b s ψ P).Z = (sin ψ/b) * P.b + b * sin ψ * P.Y + s * cos ψ * P.Z := by unfold ro; simp only; field_simp
    have q2 : |sin ψ/b| ≤ Q := by rw [abs_div, abs_of_pos b0, div_le_iff₀ b0]; exact s1
    have q3 : |b * sin ψ| ≤ Q := by
      rw [abs_mul, abs_of_pos b0]; calc b * |sin ψ| ≤ 1 * (Q*1) := mul_le_mul b1 (s1.trans (by gcongr)) (abs_nonneg _) zero_le_one
        _ = Q := by ring
    rw [e]
    calc _ ≤ |sin ψ/b| * |P.b| + |b * sin ψ| * |P.Y| + |s| * |cos ψ| * |P.Z| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul (s * _), abs_mul s]; gcongr; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul (b * _)]
      _ ≤ Q * B + Q * B + 1 * 1 * B := by rw [hs]; gcongr
      _ ≤ _ := by nlinarith [mul_nonneg B0 Q0, mul_nonneg B0 (sq_nonneg Q)]
namespace RD
variable {B b l : ℝ} {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {n : ℕ} {U D N : ℕ → L5} {w g m : ℕ → ℝ} {r : ℕ → Prop} {qa qb : ℕ → Option (ℝ × ℝ)}
theorem rot (H : RD B b l K T n U D N w g m r qa qb) {K' : E2 → E3} {T' : E2 → E2 → E2 → Prop} {s ψ y v z Q B' : ℝ} (b0 : 0 < b) (b1 : b ≤ 1) (hs : |s| = 1)
    (hψ : |ψ| ≤ Q * b) (hy : |y| ≤ Q) (hv : |v| ≤ Q) (hz : |z| ≤ Q) (hB : B*(1+3*Q+Q^2) + Q ≤ B')
    (hK : ∀ i, i < n → ∀ x, x = ph l (U i) ∨ (i+1 < n ∧ ∃ t ∈ Icc (0:ℝ) 1, x = ph l (pp (U i) 0 (D i) (t * g i) (N (i+1)))) →
      K' (x + pt 0 y) = !₂[0, y+b^2*v, b*z] + rS s ψ (K x))
    (hT : ∀ p q o, T p q o → T' (p + pt 0 y) (q + pt 0 y) (o + pt 0 y)) :
    RD B' b l K' T' n (fun i => tr y v z (ro b s ψ (U i))) (fun i => ro b s ψ (D i)) (fun i => ro b s ψ (N i)) w g m r qa qb := by
  have s2 : s^2 = 1 := by rw [← sq_abs, hs, one_pow]
  have Q0 : 0 ≤ Q := (abs_nonneg _).trans hy
  have B0 : 0 < B := by linarith [H.B2]
  have B1 : B ≤ B*(1+3*Q+Q^2) := by nlinarith [mul_nonneg B0.le Q0, mul_nonneg B0.le (sq_nonneg Q)]
  have B2 : B*(1+3*Q+Q^2) ≤ B' := by linarith
  have M := H.mono (B1.trans B2)
  have et' : ∀ i < n, et (b^2) (b^2/l^2) (ro b s ψ (N (i+1))) (ro b s ψ (N i)) = et (b^2) (b^2/l^2) (N (i+1)) (N i) := fun i h => by
    rw [et_bf (H.Na _ (by omega)) (H.Nb _ (by omega)) (H.Na _ (by omega)) (H.Nb _ (by omega)) (H.qN _ (by omega)) (H.qN _ (by omega)),
      et_bf (N := ro b s ψ (N (i+1))) (N' := ro b s ψ (N i)) (H.Na _ (by omega)) (H.Nb _ (by omega)) (H.Na _ (by omega)) (H.Nb _ (by omega))
        (by rw [bf_ro b0.ne' s2]; exact H.qN _ (by omega)) (by rw [bf_ro b0.ne' s2]; exact H.qN _ (by omega)), bf_ro b0.ne' s2]
  exact
  { M with
    UB := fun i h => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := ro_B b0 b1 hs hψ (H.UB i h)
      unfold Ob at *; simp only [pow_one, one_pow, mul_one, pow_zero] at *
      unfold Lb Ob; simp only [pow_one, one_pow, mul_one, pow_zero]
      exact ⟨h1.trans B2, (abs_add_le _ _).trans (by linarith), h3.trans B2, (abs_add_le _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith)⟩
    DB := fun i h => (ro_B b0 b1 hs hψ (H.DB i h)).up1 B2
    NB := fun i h => (ro_B b0 b1 hs hψ (H.NB i h)).up1 B2
    qD := fun i h => by rw [bf_ro b0.ne' s2]; exact H.qD i h
    qN := fun i h => by rw [bf_ro b0.ne' s2]; exact H.qN i h
    DN := fun i h => by rw [bf_ro b0.ne' s2]; exact H.DN i h
    DN' := fun i h => by rw [bf_ro b0.ne' s2]; exact H.DN' i h
    f1 := fun i h k => by rw [et' i h]; exact M.f1 i h k
    f0 := fun i h k => by rw [H.f0 i h k]
    f2 := fun i h => by rw [et' i h]; exact H.f2 i h
    nU := fun i h => by rw [pp_ro, H.nU i h]
    nD := fun i h => by rw [H.nD i h]; unfold ro cb; ext <;> simp only <;> ring
    kU := fun i h => by rw [ph_ro, sp_ro b0.ne', hK i h _ (.inl rfl), H.kU i h]
    kS := fun i h t ht => by rw [pp_ro, ph_ro, sp_ro b0.ne', hK i (by omega) _ (.inr ⟨h, t, ht, rfl⟩), H.kS i h t ht]
    ta0 := fun i h k q => by rw [pp_ro, ph_ro, ph_ro, ph_ro]; exact hT _ _ _ (H.ta0 i h k q)
    ta1 := fun i h k s' h' q => by
      rw [pp_ro, pp_ro, ph_ro, ph_ro, ph_ro, ph_ro]; exact ⟨(M.ta1 i h k s' h' q).1, hT _ _ _ (H.ta1 i h k s' h' q).2.1, hT _ _ _ (H.ta1 i h k s' h' q).2.2⟩
    tb0 := fun i h k q => by rw [pp_ro, ph_ro, ph_ro, ph_ro]; exact hT _ _ _ (H.tb0 i h k q)
    tb1 := fun i h k s' h' q => by
      rw [pp_ro, pp_ro, ph_ro, ph_ro, ph_ro, ph_ro]; exact ⟨(M.tb1 i h k s' h' q).1, hT _ _ _ (H.tb1 i h k s' h' q).2.1, hT _ _ _ (H.tb1 i h k s' h' q).2.2⟩ }
end RD
end Crumple
