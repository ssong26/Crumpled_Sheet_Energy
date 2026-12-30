import Crumple2.RdC
/-! # A list of rungs from the end points of the creases -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Casc Crumple.Star

lemma pp_W {U W : L5} (h : W.a - U.a ≠ 0) (N : L5) : pp U (W.a-U.a) (cD U W) 0 N = W := by
  unfold pp cD; ext <;> simp only [zero_mul, add_zero, mul_one] <;> (try field_simp) <;> ring
lemma pp_U {U U' : L5} (h : U'.b - U.b ≠ 0) (a : U.a = U'.a) (D : L5) : pp U 0 D (U'.b-U.b) (cN U U') = U' := by
  unfold pp cN; ext <;> simp only [zero_mul, zero_add, mul_one, mul_zero, add_zero, a] <;> (try field_simp) <;> ring
lemma et_ub {μ ν B : ℝ} {N N' : L5} (m0 : 0 ≤ μ) (m1 : μ ≤ 1) (n0 : 0 ≤ ν) (n1 : ν ≤ 1) (h : Lb B 1 1 0 N) (h' : Lb B 1 1 0 N') : et μ ν N N' ≤ 12*B^2 := by
  unfold Lb Ob at *; simp only [pow_one, one_pow, mul_one, pow_zero] at *
  have k : ∀ {x y : ℝ}, |x| ≤ B → |y| ≤ B → (x-y)^2 ≤ 4*B^2 := fun {x y} hx hy => by
    have : |x-y| ≤ 2*B := (abs_sub _ _).trans (by linarith)
    rw [← sq_abs (x-y)]; calc |x-y|^2 ≤ (2*B)^2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = _ := by ring
  have a := k h.2.2.2.2 h'.2.2.2.2; have c := k h.2.2.2.1 h'.2.2.2.1; have d := k h.2.2.1 h'.2.2.1
  unfold et
  have c' : μ*(N.Y-N'.Y)^2 ≤ 1*(4*B^2) := mul_le_mul m1 c (sq_nonneg _) zero_le_one
  have d' : ν*(N.X-N'.X)^2 ≤ 1*(4*B^2) := mul_le_mul n1 d (sq_nonneg _) zero_le_one
  linarith
/-- the list belonging to the end points -/
def ofUW (U W : ℕ → L5) (r : ℕ → Prop) (qa qb : ℕ → Option (ℝ × ℝ)) : RL where
  U := U
  D := fun i => cD (U i) (W i)
  N := fun i => match i with | 0 => pl 0 1 | j+1 => cN (U j) (U (j+1))
  w := fun i => (W i).a - (U i).a
  g := fun i => (U (i+1)).b - (U i).b
  m := fun i => (cD (U (i+1)) (W (i+1))).b - (cD (U i) (W i)).b
  r := r
  qa := qa
  qb := qb
variable {B b l : ℝ} {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {n : ℕ} {U W : ℕ → L5} {r : ℕ → Prop} {qa qb : ℕ → Option (ℝ × ℝ)}
theorem ofUW_ok (G : TgE K T) (B2 : 2 ≤ B) (b0 : 0 < b) (b1 : b ≤ 1) (l1 : 1 ≤ l) (f2 : ∀ i ≤ n, (b^2 + b^2/l^2 * (cD (U i) (W i)).b^2) * et (b^2) (b^2/l^2) ((ofUW U W r qa qb).N (i+1)) ((ofUW U W r qa qb).N i) ≤ 3) (q : ∀ i ≤ n, Q4 (b^2) (b^2/l^2) (U i) (W i) (U (i+1)) (W (i+1)))
    (Ua : (U 0).a = 1/8) (d0 : bf (b^2) (b^2/l^2) (cD (U 0) (W 0)) (pl 0 1) = 0) (bU : ∀ i ≤ n, Lb B 1 1 0 (U i)) (bD : ∀ i ≤ n, Lb B 1 1 0 (cD (U i) (W i)))
    (bN : ∀ i ≤ n, Lb B 1 1 0 (cN (U i) (U (i+1)))) (f1 : ∀ i < n, r i → 1 ≤ B * et (b^2) (b^2/l^2) ((ofUW U W r qa qb).N (i+1)) ((ofUW U W r qa qb).N i))
    (f0 : ∀ i < n, ¬ r i → (ofUW U W r qa qb).N (i+1) = (ofUW U W r qa qb).N i)
    (w0 : ∀ i ≤ n, 1 ≤ B * ((W i).a - (U i).a)) (wB : ∀ i ≤ n, (W i).a - (U i).a ≤ B) (gB : ∀ i, i+1 < n → (U (i+1)).b - (U i).b ≤ B)
    (mB : ∀ i, i+1 < n → |(ofUW U W r qa qb).m i| ≤ B)
    (win : ∀ i, i+1 < n → ∀ t ∈ Icc (-1/25:ℝ) 0, 1 ≤ B * (((U (i+1)).b - (U i).b) + t * (ofUW U W r qa qb).m i))
    (kU : ∀ i < n, K (ph l (U i)) = sp b l (U i)) (seg : ∀ i, i+1 < n → ∃ z, T (ph l (U i)) z (ph l (U (i+1))) ∨ T (ph l (U (i+1))) (ph l (U i)) z)
    (ta0 : ∀ i, i+1 < n → r i → qa i = none → T (ph l (U i)) (ph l (W i)) (ph l (U (i+1))))
    (ta1 : ∀ i, i+1 < n → r i → ∀ s h, qa i = some (s, h) → (1 ≤ B * s ∧ s ≤ B ∧ 1 ≤ B * h ∧ h ≤ B) ∧ ∃ Q, pp (U i) s (cD (U i) (W i)) h (cN (U i) (U (i+1))) = Q ∧
      T (ph l (U i)) (ph l (W i)) (ph l Q) ∧ T (ph l (U i)) (ph l Q) (ph l (U (i+1))))
    (tb0 : ∀ i, i+1 < n → r (i+1) → qb (i+1) = none → T (ph l (U (i+1))) (ph l (U i)) (ph l (W (i+1))))
    (tb1 : ∀ i, i+1 < n → r (i+1) → ∀ s h, qb (i+1) = some (s, h) → (1 ≤ B * s ∧ s ≤ B ∧ 1 ≤ B * h ∧ h ≤ B) ∧
      ∃ Q, pp (U (i+1)) s (cD (U (i+1)) (W (i+1))) (-h) (cN (U i) (U (i+1))) = Q ∧ T (ph l (U (i+1))) (ph l (U i)) (ph l Q) ∧ T (ph l (U (i+1))) (ph l Q) (ph l (W (i+1)))) :
    (ofUW U W r qa qb).ok B b l K T n := by
  have l0 : 0 < l := by linarith
  have B4 : 4 ≤ B^2 := by nlinarith
  have μ0 : 0 < b^2 := by positivity
  have μ1 : b^2 ≤ 1 := pow_le_one₀ b0.le b1
  have ν0 : 0 < b^2/l^2 := by positivity
  have ν1 : b^2/l^2 ≤ b^2 := div_le_self μ0.le (one_le_pow₀ l1)
  have cs : ∀ {Q : ℕ → Prop}, Q 0 → (∀ i < n, Q (i+1)) → ∀ i ≤ n, Q i := fun h h' i hi => by
    rcases i with _ | i
    exacts [h, h' i (by omega)]
  have aU : ∀ i ≤ n, (U i).a = 1/8 := fun i => by
    induction i with
    | zero => exact fun _ => Ua
    | succ i ih => exact fun h => (q i (by omega)).aU.symm.trans (ih (by omega))
  have bN' : ∀ i ≤ n, Lb B 1 1 0 ((ofUW U W r qa qb).N i) := cs (by
    unfold Lb Ob; simp only [ofUW, pl, pow_one, one_pow, mul_one, pow_zero, abs_zero, abs_one]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith) fun i h => bN i (by omega)
  have hW : ∀ i ≤ n, ∀ N, pp ((ofUW U W r qa qb).U i) ((ofUW U W r qa qb).w i) ((ofUW U W r qa qb).D i) 0 N = W i := fun i h N => pp_W (q i h).p.ne' N
  exact
  { B2 := B2
    Ua := fun i h => aU i h.le
    UB := fun i h => bU i h.le
    Da := fun _ _ => rfl
    DB := fun i h => bD i h.le
    Na := cs rfl fun _ _ => rfl
    Nb := cs rfl fun _ _ => rfl
    NB := bN'
    qD := fun i h => (q i h.le).DD
    qN := cs (by simp [ofUW, bf, pl]) fun i h => (q i h.le).NN
    DN := fun i h => by
      rcases i with _ | i
      · exact d0
      · exact (q i (by omega)).D'N
    DN' := fun i h => (q i h.le).DN
    f1 := f1
    f0 := f0
    f2 := fun i h => f2 i h.le
    w0 := fun i h => w0 i h.le
    wB := fun i h => wB i h.le
    gB := gB
    mB := mB
    win := win
    nU := fun i h => (pp_U (q i (by omega)).g.ne' (q i (by omega)).aU _).symm
    nD := fun i h => (q i (by omega)).link μ0 ν0
    kU := kU
    kS := fun i h t ht => by
      have Q := q i (by omega)
      have e : ∀ {F : Type} [AddCommGroup F] [Module ℝ F] (f : L5 → F) (_ : ∀ (P N : L5) (h : ℝ), f (pp P 0 (cD (U i) (W i)) h N) = f P + h • f N),
          f (pp (U i) 0 (cD (U i) (W i)) (t * ((U (i+1)).b - (U i).b)) (cN (U i) (U (i+1)))) = (1-t) • f (U i) + t • f (U (i+1)) := fun f hf => by
        have := hf (U i) (cN (U i) (U (i+1))) ((U (i+1)).b - (U i).b)
        rw [pp_U Q.g.ne' Q.aU] at this
        rw [hf, this]; module
      have e1 := e (ph l) (fun P N h => by unfold ph pp; ext i; fin_cases i <;> simp [pt]; ring)
      have e2 := e (sp b l) (fun P N h => by unfold sp pp; ext i; fin_cases i <;> simp <;> ring)
      change K (ph l (pp (U i) 0 (cD (U i) (W i)) (t * ((U (i+1)).b - (U i).b)) (cN (U i) (U (i+1))))) = _
      refine Eq.trans ?_ e2.symm
      rw [e1, ← kU i (by omega), ← kU (i+1) h]
      obtain ⟨z, hz | hz⟩ := seg i h
      · have := G.aff hz (1-t) 0 t (by linarith [ht.2]) le_rfl ht.1 (by ring); simpa using this
      · have := G.aff hz t (1-t) 0 ht.1 (by linarith [ht.2]) le_rfl (by ring)
        rw [zero_smul, zero_smul, add_zero, add_zero] at this; rw [add_comm, this, add_comm]
    ta0 := fun i h k e => by rw [hW i (by omega)]; exact ta0 i h k e
    ta1 := fun i h k s h' e => by
      obtain ⟨a, Q, e1, e2, e3⟩ := ta1 i h k s h' e
      refine ⟨a, ?_, ?_⟩
      · rw [hW i (by omega)]; change T _ _ (ph l (pp (U i) s (cD (U i) (W i)) h' (cN (U i) (U (i+1))))); rw [e1]; exact e2
      · change T _ (ph l (pp (U i) s (cD (U i) (W i)) h' (cN (U i) (U (i+1))))) _; rw [e1]; exact e3
    tb0 := fun i h k e => by rw [hW (i+1) (by omega)]; exact tb0 i h k e
    tb1 := fun i h k s h' e => by
      obtain ⟨a, Q, e1, e2, e3⟩ := tb1 i h k s h' e
      refine ⟨a, ?_, ?_⟩
      · change T _ _ (ph l (pp (U (i+1)) s (cD (U (i+1)) (W (i+1))) (-h') (cN (U i) (U (i+1))))); rw [e1]; exact e2
      · rw [hW (i+1) (by omega)]; change T _ (ph l (pp (U (i+1)) s (cD (U (i+1)) (W (i+1))) (-h') (cN (U i) (U (i+1))))) _; rw [e1]; exact e3 }
end Crumple
