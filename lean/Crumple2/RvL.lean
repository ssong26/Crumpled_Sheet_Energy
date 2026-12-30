import Crumple2.BlT
/-! # Values and edges at the left ends of a bend -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc Vt
/-- values at the further points of a list of rungs, and the edges there -/
structure RV (b l : ℝ) (Rg : E2 → Prop) (K : E2 → E3) (E : E2 → E2 → Prop) (n : ℕ) (L : RL) : Prop where
  kw : ∀ i < n, L.r i → Rg (ph l (pp (L.U i) (L.w i) (L.D i) 0 (L.N i))) ∧ K (ph l (pp (L.U i) (L.w i) (L.D i) 0 (L.N i))) = sp b l (pp (L.U i) (L.w i) (L.D i) 0 (L.N i))
  ka : ∀ i, i+1 < n → L.r i → ∀ s h, L.qa i = some (s, h) → Rg (ph l (pp (L.U i) s (L.D i) h (L.N (i+1)))) ∧ K (ph l (pp (L.U i) s (L.D i) h (L.N (i+1)))) = sp b l (pp (L.U i) s (L.D i) h (L.N (i+1)))
  kb : ∀ i, 0 < i → i < n → L.r i → ∀ s h, L.qb i = some (s, h) → Rg (ph l (pp (L.U i) s (L.D i) (-h) (L.N i))) ∧ K (ph l (pp (L.U i) s (L.D i) (-h) (L.N i))) = sp b l (pp (L.U i) s (L.D i) (-h) (L.N i))
  e : ∀ i < n, L.r i → E (ph l (L.U i)) (ph l (pp (L.U i) (L.w i) (L.D i) 0 (L.N i)))
namespace Casc
variable {c b l : ℝ} {S : Cas b (b^2/l^2)}
/-- region of a bend -/
def Rg (l : ℝ) (M : ℕ) (x : E2) : Prop := l/8 ≤ x 0 ∧ -2 ≤ x 1 ∧ x 1 ≤ 2*M+2
def Pv (S : Cas b (b^2/l^2)) (M : ℕ) (u : Vt) : Prop := Rg l M (ph l (S.V u)) ∧ S.KB M (ph l (S.V u)) = sp b l (S.V u)
structure LV (S : Cas b (b^2/l^2)) (M : ℕ) : Prop where
  P1 : Pv S M (P 1)
  C1 : Pv S M (C 1)
  A0 : Pv S M (A 1 0)
  B1 : ∀ j, j+7 ≤ 2*M+5 → Pv S M (B 1 (j+1))
  A1 : ∀ j, j+7 < 2*M+5 → Pv S M (A 1 (j+1))
theorem low_val (D : BD c b l S) (L : LowS b l S) {M : ℕ} (hM : 2 ≤ M) : LV S M := by
  have M2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨x, x1, hx⟩ := L.gW
  have hU : ∀ i ≤ 6, (S.V (Lf i)).b ≤ 2*M-1 := fun i h => by
    have := abs_le.1 (L.near_lt h); interval_cases i <;> simp only [Ul] at this <;> linarith [this.2]
  have hP1 : (S.V (P 1)).b ≤ 2*M-1 := by obtain ⟨y, h, -, h2⟩ := S.hP 1; rw [h]; show y ≤ _; linarith
  have hC1 : (S.V (C 1)).b ≤ 2*M-1 := by linarith [(D.ht.C 1).2]
  have hA1 : ∀ n : ℕ, (S.V (A 1 n)).b = n + 1/2 := fun n => by rw [L.gQ]; rfl
  have hB1 : ∀ n : ℕ, (S.V (B 1 n)).b = n := fun n => by rw [hx]; rfl
  have hA10 : (S.V (A 1 0)).b ≤ 2*M-1 := by rw [hA1]; push_cast; linarith
  have hB11 : (S.V (B 1 1)).b ≤ 2*M-1 := by rw [hB1]; push_cast; linarith
  have hg : ∀ j, (S.V (Lf (j+6))).b = j+1 := fun j => by rw [L.gU]; rfl
  have kr : ∀ {u v w : Vt}, Tr u v w → S.ok u v → S.ok v w → S.ok w u → (S.V u).b ≤ 2*M-1 → (S.V v).b ≤ 2*M-1 → (S.V w).b ≤ 2*M-1 →
      Pv S M v ∧ Pv S M w := by
    intro u v w f o1 o2 o3 h1 h2 h3
    obtain ⟨-, -, -, -, g2, g3⟩ := Cas.TL_v D hM ⟨u, v, w, f, ⟨o1, o2, o3⟩, ⟨h1, h2, h3⟩, rfl, rfl, rfl⟩
    exact ⟨⟨⟨g2, b_ge D.ht v (Tr_F f).2.1, by show (S.V v).b ≤ _; linarith⟩, kv D hM f.rot o2 o3 o1 h2 h3 h1⟩, ⟨g3, b_ge D.ht w (Tr_F f).2.2, by show (S.V w).b ≤ _; linarith⟩, kv D hM f.rot.rot o3 o1 o2 h3 h1 h2⟩
  have tg : ∀ j, j+7 < 2*M+5 → Pv S M (B 1 (j+1)) ∧ Pv S M (A 1 (j+1)) ∧
      Pv S M (B 1 (j+1+1)) := fun j hj => by
    have jM : (j:ℝ)+3 ≤ 2*M := by have : j+3 ≤ 2*M := by omega
                                  exact_mod_cast this
    have h1 : (S.V (Lf (j+6))).b ≤ 2*M-1 := by rw [hg]; linarith
    have h2 : (S.V (Lf (j+7))).b ≤ 2*M-1 := by rw [show j+7 = (j+1)+6 by ring, hg]; push_cast; linarith
    have h3 : (S.V (B 1 (j+1))).b ≤ 2*M-1 := by rw [hB1]; push_cast; linarith
    have h4 : (S.V (B 1 (j+1+1))).b ≤ 2*M-1 := by rw [hB1]; push_cast; linarith
    have h5 : (S.V (A 1 (j+1))).b ≤ 2*M-1 := by rw [hA1]; push_cast; linarith
    rcases Nat.mod_two_eq_zero_or_one j with e | e
    · obtain ⟨k, rfl⟩ : ∃ k, j = 2*k := ⟨j/2, by omega⟩
      have e1 : Lf (2*k+6) = A' 0 k := by simp [Lf]
      have e2 : Lf (2*k+7) = B' 0 (k+1) := by rw [show 2*k+7 = (2*k+1)+6 by ring]; simp [Lf, Nat.add_mod]; omega
      rw [e1] at h1; rw [e2] at h2
      have a := kr (.inl (.b1o 0 k)) (S.A'B 0 k) (S.ok_symm _ _ (S.AB0 0 _)) (S.ok_symm _ _ (S.A'A1 0 k)) h1 h3 h5
      have a' := kr (.inl (.b3o 0 k)) (S.B'A0 0 k) (S.AB1 0 _) (S.ok_symm _ _ (S.B'B 0 (k+1))) h2 h5 h4
      exact ⟨a.1, a.2, a'.2⟩
    · obtain ⟨k, rfl⟩ : ∃ k, j = 2*k+1 := ⟨j/2, by omega⟩
      have e1 : Lf (2*k+1+6) = B' 0 (k+1) := by simp [Lf, Nat.add_mod]; omega
      have e2 : Lf (2*k+1+7) = A' 0 (k+1) := by rw [show 2*k+1+7 = (2*(k+1))+6 by ring]; simp [Lf]
      rw [e1] at h1; rw [e2] at h2
      have a := kr (.inl (.b1e 0 k)) (S.B'B 0 (k+1)) (S.ok_symm _ _ (S.AB0 0 _)) (S.ok_symm _ _ (S.B'A1 0 (k+1))) h1 h3 h5
      have a' := kr (.inl (.b3e 0 (k+1) (.inr (by omega)))) (S.A'A0 0 (k+1)) (S.AB1 0 _) (S.ok_symm _ _ (S.A'B 0 (k+1))) h2 h5 h4
      exact ⟨a.1, a.2, a'.2⟩
  refine ⟨?_, ?_, ?_, fun j hj => ?_, fun j hj => (tg j hj).2.1⟩
  · exact (kr Tr.f_z3 (S.k2 0 1) (S.PC 0) (S.ok_symm _ _ (S.PnC 0)) (hU 1 (by omega)) hP1 hC1).1
  · exact (kr Tr.f_z3 (S.k2 0 1) (S.PC 0) (S.ok_symm _ _ (S.PnC 0)) (hU 1 (by omega)) hP1 hC1).2
  · exact (kr Tr.f_z6 (S.c2A 0) (S.ok_symm _ _ (S.a2A 0)) (S.ok_symm _ _ (S.c2a2 0)) (hU 4 (by omega)) hA10 (hU 5 (by omega))).1
  · rcases Nat.lt_or_ge (j+7) (2*M+5) with h | h
    · exact (tg j h).1
    · obtain ⟨j, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
      exact (tg j (by omega)).2.2
theorem low_rv (D : BD c b l S) (L : LowS b l S) {M : ℕ} (hM : 2 ≤ M) : RV b l (Rg l M) (S.KB M) (S.EB M) (2*M+5) (lowL S) := by
  have M2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  have μ0 : 0 < b^2 := by have := L.b0; positivity
  have l0 : 0 < l := by linarith [D.l1]
  have ν0 : 0 < b^2/l^2 := by positivity
  have V := low_val D L hM
  have q := L.q4
  have hW : ∀ i, pp ((lowL S).U i) ((lowL S).w i) ((lowL S).D i) 0 ((lowL S).N i) = S.V (Rt i) := fun i => pp_W (q i).p.ne' _
  obtain ⟨x, x1, hx⟩ := L.gW
  have hB1 : ∀ n : ℕ, (S.V (B 1 n)).b = n := fun n => by rw [hx]; rfl
  have hA1 : ∀ n : ℕ, (S.V (A 1 n)).b = n + 1/2 := fun n => by rw [L.gQ]; rfl
  have hg : ∀ j, (S.V (Lf (j+6))).b = j+1 := fun j => by rw [L.gU]; rfl
  have w8 : ∀ i ≤ 6, (S.V (Rt i)).a - 1/8 = (S.V (Rt i)).a - (S.V (Lf i)).a := fun i h => by
    rcases Nat.lt_or_ge i 6 with h' | h'
    · rw [L.Ua i (by omega)]
    · obtain rfl : i = 6 := by omega
      rw [L.U6]; rfl
  have nq : ∀ j, pp (S.V (Lf (j+6))) (15/64) (cD (S.V (Lf (j+6))) (S.V (Rt (j+6)))) (1/2) (cN (S.V (Lf (j+6))) (S.V (Lf (j+6+1)))) = S.V (A 1 (j+1)) := fun j => by
    rw [L.gD, L.gNN, L.gU, gr_Q L.b0 L.b1 0, L.gQ]; push_cast; rfl
  have nq' : ∀ j, pp (S.V (Lf (j+7))) (15/64) (cD (S.V (Lf (j+7))) (S.V (Rt (j+7)))) (-(1/2)) (cN (S.V (Lf (j+6))) (S.V (Lf (j+7)))) = S.V (A 1 (j+1)) := fun j => by
    rw [show j+7 = (j+1)+6 by ring, L.gD, show (j+1)+6 = j+6+1 by ring, L.gNN, show j+6+1 = (j+1)+6 by ring, L.gU]; push_cast; rw [gr_Q' L.b0 L.b1 0, L.gQ]; push_cast; rfl
  refine ⟨fun i hi h0 => ?_, fun i hi h0 s h' hq => ?_, fun i i0 hi h0 s h' hq => ?_, fun i hi h0 => ?_⟩
  · rw [hW]; show Pv S M (Rt i)
    rcases Nat.lt_or_ge i 6 with h | h
    · interval_cases i
      exacts [absurd rfl h0, V.P1, V.C1, V.C1, V.A0, V.A0]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      exact V.B1 j (by omega)
  · have key : ∃ u, Pv S M u ∧ pp ((lowL S).U i) s ((lowL S).D i) h' ((lowL S).N (i+1)) = S.V u := by
      rcases Nat.lt_or_ge i 6 with h | h
      · rw [show (lowL S).qa = lqa S from rfl] at hq; interval_cases i <;> simp only [lqa, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hq
        · obtain ⟨rfl, rfl⟩ := hq; rw [w8 2 (by omega)]; exact ⟨_, V.C1, pp_up μ0 ν0 (q 1)⟩
        · obtain ⟨rfl, rfl⟩ := hq; rw [w8 6 (by omega)]; exact ⟨_, V.B1 0 (by omega), pp_up μ0 ν0 (q 5)⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
        rw [show (lowL S).qa = lqa S from rfl] at hq
        simp only [lqa, Option.some.injEq, Prod.mk.injEq] at hq; obtain ⟨rfl, rfl⟩ := hq
        exact ⟨_, V.A1 j hi, nq j⟩
    obtain ⟨u, h1, h2⟩ := key; rw [h2]; exact h1
  · have key : ∃ u, Pv S M u ∧ pp ((lowL S).U i) s ((lowL S).D i) (-h') ((lowL S).N i) = S.V u := by
      rcases Nat.lt_or_ge i 7 with h | h
      · rw [show (lowL S).qb = lqb S from rfl] at hq; interval_cases i <;> simp only [lqb, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hq
        obtain ⟨rfl, rfl⟩ := hq; rw [w8 3 (by omega)]; exact ⟨_, V.C1, pp_dn μ0 ν0 (q 3)⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
        rw [show (lowL S).qb = lqb S from rfl] at hq
        simp only [lqb, Option.some.injEq, Prod.mk.injEq] at hq; obtain ⟨rfl, rfl⟩ := hq
        exact ⟨_, V.A1 j hi, nq' j⟩
    obtain ⟨u, h1, h2⟩ := key; rw [h2]; exact h1
  · rw [hW]
    have hU : ∀ i ≤ 6, (S.V (Lf i)).b ≤ 2*M-1 := fun i h => by
      have := abs_le.1 (L.near_lt h); interval_cases i <;> simp only [Ul] at this <;> linarith [this.2]
    have hP1 : (S.V (P 1)).b ≤ 2*M-1 := by obtain ⟨y, h, -, h2⟩ := S.hP 1; rw [h]; show y ≤ _; linarith
    have hC1 : (S.V (C 1)).b ≤ 2*M-1 := by linarith [(D.ht.C 1).2]
    have hA10 : (S.V (A 1 0)).b ≤ 2*M-1 := by rw [hA1]; push_cast; linarith
    refine .inl ⟨Lf i, Rt i, .inl ?_, ⟨?_, ?_⟩, rfl, rfl⟩
    · rcases Nat.lt_or_ge i 6 with h | h
      · interval_cases i
        · exact absurd rfl h0
        all_goals simp [Lf, Rt, eV]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
        rcases Nat.mod_two_eq_zero_or_one j with e | e
        · simp [Lf, Rt, eV, e]; omega
        · simp [Lf, Rt, eV, e]; omega
    · rcases Nat.lt_or_ge i 6 with h | h
      · exact hU i (by omega)
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
        rw [hg]; have : j+2 ≤ 2*M := by omega
        have : (j:ℝ)+2 ≤ 2*M := by exact_mod_cast this
        linarith
    · rcases Nat.lt_or_ge i 6 with h | h
      · interval_cases i
        exacts [absurd rfl h0, hP1, hC1, hC1, hA10, hA10]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
        show (S.V (B 1 (j+1))).b ≤ _
        rw [hB1]; have : j+2 ≤ 2*M := by omega
        have : (j:ℝ)+2 ≤ 2*M := by exact_mod_cast this
        push_cast; linarith
end Casc
end Crumple
