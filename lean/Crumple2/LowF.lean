import Crumple2.LowE
/-! # The lower half of a bend is a list of rungs (end) -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple.Casc
open Crumple Crumple.Star Vt
variable {c b l : ℝ} {S : Cas b (b^2/l^2)}
lemma Bl_50 (M : ℕ) : (50:ℝ) ≤ Bl M := by
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
  unfold Bl; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) (by linarith : (10:ℝ) ≤ 2*M+10) 3]
lemma low1 {M : ℕ} {x : ℝ} (h : 1/50 ≤ x) : 1 ≤ Bl M * x := by
  have := Bl_50 M; calc (1:ℝ) = 50 * (1/50) := by norm_num
    _ ≤ _ := mul_le_mul this h (by norm_num) (by linarith)
lemma et_Z {μ ν : ℝ} {N N' : L5} (m : 0 ≤ μ) (n : 0 ≤ ν) (h : 1/6 ≤ |N.Z - N'.Z|) : 1/50 ≤ et μ ν N N' := by
  have : (1/6:ℝ)^2 ≤ (N.Z-N'.Z)^2 := by rw [← sq_abs (N.Z-N'.Z)]; exact pow_le_pow_left₀ (by norm_num) h 2
  unfold et; have := mul_nonneg m (sq_nonneg (N.Y-N'.Y)); have := mul_nonneg n (sq_nonneg (N.X-N'.X)); norm_num at *; linarith
lemma kv (D : BD c b l S) {M : ℕ} (hM : 2 ≤ M) {u v w : Vt} (f : Tr u v w) (o1 : S.ok u v) (o2 : S.ok v w) (o3 : S.ok w u) (h1 : (S.V u).b ≤ 2*M-1) (h2 : (S.V v).b ≤ 2*M-1) (h3 : (S.V w).b ≤ 2*M-1) :
    S.KB M (ph l (S.V u)) = sp b l (S.V u) :=
  (Cas.TL_v D hM ⟨u, v, w, f, ⟨o1, o2, o3⟩, ⟨h1, h2, h3⟩, rfl, rfl, rfl⟩).1.trans (Cas.KK_vert (by linarith [D.l1]) (f.full D.h0))
/-- the triangles at the left ends -/
structure LT (S : Cas b (b^2/l^2)) (M : ℕ) : Prop where
  t0 : S.TB M (ph l (S.V (E 0))) (ph l (S.V (P 1))) (ph l (S.V (P 0)))
  t1 : S.TB M (ph l (S.V (P 0))) (ph l (S.V (P 1))) (ph l (S.V (C 1)))
  t1' : S.TB M (ph l (S.V (P 0))) (ph l (S.V (C 1))) (ph l (S.V P'))
  t2 : S.TB M (ph l (S.V P')) (ph l (S.V (C 1))) (ph l (S.V (C 0)))
  t3 : S.TB M (ph l (S.V (C 0))) (ph l (S.V (C 1))) (ph l (S.V C'))
  t3' : S.TB M (ph l (S.V C')) (ph l (S.V (C 1))) (ph l (S.V (A 1 0)))
  t4 : S.TB M (ph l (S.V C')) (ph l (S.V (A 1 0))) (ph l (S.V A''))
  t5 : S.TB M (ph l (S.V A'')) (ph l (S.V (A 1 0))) (ph l (S.V (B 1 1)))
  t5' : S.TB M (ph l (S.V A'')) (ph l (S.V (B 1 1))) (ph l (S.V (A' 0 0)))
  k : ∀ i ≤ 5, S.KB M (ph l (S.V (Lf i))) = sp b l (S.V (Lf i))
  tg : ∀ j, j+7 < 2*M+5 → S.TB M (ph l (S.V (Lf (j+6)))) (ph l (S.V (Rt (j+6)))) (ph l (S.V (A 1 (j+1)))) ∧ S.TB M (ph l (S.V (Lf (j+6)))) (ph l (S.V (A 1 (j+1)))) (ph l (S.V (Lf (j+7)))) ∧ S.TB M (ph l (S.V (Lf (j+7)))) (ph l (S.V (A 1 (j+1)))) (ph l (S.V (Rt (j+7)))) ∧
    S.KB M (ph l (S.V (Lf (j+6)))) = sp b l (S.V (Lf (j+6))) ∧ S.KB M (ph l (S.V (Lf (j+7)))) = sp b l (S.V (Lf (j+7)))
theorem low_tri (D : BD c b l S) (L : LowS b l S) {M : ℕ} (hM : 2 ≤ M) : LT S M := by
  have l0 : 0 < l := by linarith [D.l1]
  have M2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  have μ0 : 0 < b^2 := by have := L.b0; positivity
  have ν0 : 0 < b^2/l^2 := by positivity
  obtain ⟨x, x1, hx⟩ := L.gW
  have x2 := abs_le.1 x1; simp only [Wl] at x2
  -- heights
  have hU : ∀ i ≤ 6, (S.V (Lf i)).b ≤ 2*M-1 := fun i h => by
    have := abs_le.1 (L.near_lt h); interval_cases i <;> simp only [Ul] at this <;> linarith [this.2]
  have hP1 : (S.V (P 1)).b ≤ 2*M-1 := by obtain ⟨y, h, -, h2⟩ := S.hP 1; rw [h]; show y ≤ _; linarith
  have hC1 : (S.V (C 1)).b ≤ 2*M-1 := by linarith [(D.ht.C 1).2]
  have hA1 : ∀ n : ℕ, (S.V (A 1 n)).b = n + 1/2 := fun n => by rw [L.gQ]; rfl
  have hB1 : ∀ n : ℕ, (S.V (B 1 n)).b = n := fun n => by rw [hx]; rfl
  have hA10 : (S.V (A 1 0)).b ≤ 2*M-1 := by rw [hA1]; push_cast; linarith
  have hB11 : (S.V (B 1 1)).b ≤ 2*M-1 := by rw [hB1]; push_cast; linarith
  -- triangles
  have q := L.q4
  have t0 : S.TB M (ph l (S.V (E 0))) (ph l (S.V (P 1))) (ph l (S.V (P 0))) := L.tri hM Tr.f_z2 (S.k1 0 1) (S.k2 1 0) (S.kPE 0 0) (hU 0 (by omega)) hP1 (hU 1 (by omega))
  have t1 : S.TB M (ph l (S.V (P 0))) (ph l (S.V (P 1))) (ph l (S.V (C 1))) := L.tri hM Tr.f_z3 (S.k2 0 1) (S.PC 0) (S.ok_symm _ _ (S.PnC 0)) (hU 1 (by omega)) hP1 hC1
  have t1' : S.TB M (ph l (S.V (P 0))) (ph l (S.V (C 1))) (ph l (S.V P')) := L.tri hM Tr.f_z4a (S.PnC 0) (S.ok_symm _ _ S.P'C1) (S.ok_symm _ _ S.PP') (hU 1 (by omega)) hC1 (hU 2 (by omega))
  have t2 : S.TB M (ph l (S.V P')) (ph l (S.V (C 1))) (ph l (S.V (C 0))) := L.tri hM Tr.f_z4b S.P'C1 (S.ok_symm _ _ (S.CnC 0)) (S.ok_symm _ _ S.P'C0) (hU 2 (by omega)) hC1 (hU 3 (by omega))
  have t3 : S.TB M (ph l (S.V (C 0))) (ph l (S.V (C 1))) (ph l (S.V C')) := L.tri hM Tr.f_z5a (S.CnC 0) (S.ok_symm _ _ (S.c2C 0)) (S.ok_symm _ _ S.CC') (hU 3 (by omega)) hC1 (hU 4 (by omega))
  have t3' : S.TB M (ph l (S.V C')) (ph l (S.V (C 1))) (ph l (S.V (A 1 0))) := L.tri hM Tr.f_z5b (S.c2C 0) (S.CA 0) (S.ok_symm _ _ (S.c2A 0)) (hU 4 (by omega)) hC1 hA10
  have t4 : S.TB M (ph l (S.V C')) (ph l (S.V (A 1 0))) (ph l (S.V A'')) := L.tri hM Tr.f_z6 (S.c2A 0) (S.ok_symm _ _ (S.a2A 0)) (S.ok_symm _ _ (S.c2a2 0)) (hU 4 (by omega)) hA10 (hU 5 (by omega))
  have t5 : S.TB M (ph l (S.V A'')) (ph l (S.V (A 1 0))) (ph l (S.V (B 1 1))) := L.tri hM Tr.f_z7a (S.a2A 0) (S.AB1 0 0) (S.ok_symm _ _ (S.a2B 0)) (hU 5 (by omega)) hA10 hB11
  have t5' : S.TB M (ph l (S.V A'')) (ph l (S.V (B 1 1))) (ph l (S.V (A' 0 0))) := L.tri hM Tr.f_z7b (S.a2B 0) (S.ok_symm _ _ (S.A'B 0 0)) (S.ok_symm _ _ S.A''A') (hU 5 (by omega)) hB11 (hU 6 (by omega))
  have k0 := kv D hM Tr.f_z2 (S.k1 0 1) (S.k2 1 0) (S.kPE 0 0) (hU 0 (by omega)) hP1 (hU 1 (by omega))
  have k1 := kv D hM Tr.f_z3 (S.k2 0 1) (S.PC 0) (S.ok_symm _ _ (S.PnC 0)) (hU 1 (by omega)) hP1 hC1
  have k2 := kv D hM Tr.f_z4b S.P'C1 (S.ok_symm _ _ (S.CnC 0)) (S.ok_symm _ _ S.P'C0) (hU 2 (by omega)) hC1 (hU 3 (by omega))
  have k3 := kv D hM Tr.f_z5a (S.CnC 0) (S.ok_symm _ _ (S.c2C 0)) (S.ok_symm _ _ S.CC') (hU 3 (by omega)) hC1 (hU 4 (by omega))
  have k4 := kv D hM Tr.f_z6 (S.c2A 0) (S.ok_symm _ _ (S.a2A 0)) (S.ok_symm _ _ (S.c2a2 0)) (hU 4 (by omega)) hA10 (hU 5 (by omega))
  have k5 := kv D hM Tr.f_z7a (S.a2A 0) (S.AB1 0 0) (S.ok_symm _ _ (S.a2B 0)) (hU 5 (by omega)) hA10 hB11
  have hg : ∀ j, (S.V (Lf (j+6))).b = j+1 := fun j => by rw [L.gU]; rfl
  have tg : ∀ j, j+7 < 2*M+5 → S.TB M (ph l (S.V (Lf (j+6)))) (ph l (S.V (Rt (j+6)))) (ph l (S.V (A 1 (j+1)))) ∧
      S.TB M (ph l (S.V (Lf (j+6)))) (ph l (S.V (A 1 (j+1)))) (ph l (S.V (Lf (j+7)))) ∧ S.TB M (ph l (S.V (Lf (j+7)))) (ph l (S.V (A 1 (j+1)))) (ph l (S.V (Rt (j+7)))) ∧
      S.KB M (ph l (S.V (Lf (j+6)))) = sp b l (S.V (Lf (j+6))) ∧ S.KB M (ph l (S.V (Lf (j+7)))) = sp b l (S.V (Lf (j+7))) := fun j hj => by
    have jM : (j:ℝ)+3 ≤ 2*M := by have : j+3 ≤ 2*M := by omega
                                  exact_mod_cast this
    have h1 : (S.V (Lf (j+6))).b ≤ 2*M-1 := by rw [hg]; linarith
    have h2 : (S.V (Lf (j+7))).b ≤ 2*M-1 := by rw [show j+7 = (j+1)+6 by ring, hg]; push_cast; linarith
    have h3 : (S.V (B 1 (j+1))).b ≤ 2*M-1 := by rw [hB1]; push_cast; linarith
    have h4 : (S.V (B 1 (j+1+1))).b ≤ 2*M-1 := by rw [hB1]; push_cast; linarith
    have h5 : (S.V (A 1 (j+1))).b ≤ 2*M-1 := by rw [hA1]; push_cast; linarith
    show S.TB M _ (ph l (S.V (B 1 (j+1)))) _ ∧ _ ∧ S.TB M _ _ (ph l (S.V (B 1 (j+1+1)))) ∧ _
    rcases Nat.mod_two_eq_zero_or_one j with e | e
    · obtain ⟨k, rfl⟩ : ∃ k, j = 2*k := ⟨j/2, by omega⟩
      have e1 : Lf (2*k+6) = A' 0 k := by simp [Lf]
      have e2 : Lf (2*k+7) = B' 0 (k+1) := by rw [show 2*k+7 = (2*k+1)+6 by ring]; simp [Lf, Nat.add_mod]; omega
      rw [e1] at h1 ⊢; rw [e2] at h2 ⊢
      exact ⟨L.tri hM (.inl (.b1o 0 k)) (S.A'B 0 k) (S.ok_symm _ _ (S.AB0 0 _)) (S.ok_symm _ _ (S.A'A1 0 k)) h1 h3 h5,
        L.tri hM (.inl (.b2o 0 k)) (S.A'A1 0 k) (S.ok_symm _ _ (S.B'A0 0 k)) (S.ok_symm _ _ (S.A'B'1 0 k)) h1 h5 h2,
        L.tri hM (.inl (.b3o 0 k)) (S.B'A0 0 k) (S.AB1 0 _) (S.ok_symm _ _ (S.B'B 0 (k+1))) h2 h5 h4,
        kv D hM (.inl (.b2o 0 k)) (S.A'A1 0 k) (S.ok_symm _ _ (S.B'A0 0 k)) (S.ok_symm _ _ (S.A'B'1 0 k)) h1 h5 h2,
        kv D hM (.inl (.b3o 0 k)) (S.B'A0 0 k) (S.AB1 0 _) (S.ok_symm _ _ (S.B'B 0 (k+1))) h2 h5 h4⟩
    · obtain ⟨k, rfl⟩ : ∃ k, j = 2*k+1 := ⟨j/2, by omega⟩
      have e1 : Lf (2*k+1+6) = B' 0 (k+1) := by simp [Lf, Nat.add_mod]; omega
      have e2 : Lf (2*k+1+7) = A' 0 (k+1) := by rw [show 2*k+1+7 = (2*(k+1))+6 by ring]; simp [Lf]
      rw [e1] at h1 ⊢; rw [e2] at h2 ⊢
      exact ⟨L.tri hM (.inl (.b1e 0 k)) (S.B'B 0 (k+1)) (S.ok_symm _ _ (S.AB0 0 _)) (S.ok_symm _ _ (S.B'A1 0 (k+1))) h1 h3 h5,
        L.tri hM (.inl (.b2e 0 k)) (S.B'A1 0 (k+1)) (S.ok_symm _ _ (S.A'A0 0 (k+1))) (S.A'B'0 0 (k+1)) h1 h5 h2,
        L.tri hM (.inl (.b3e 0 (k+1) (.inr (by omega)))) (S.A'A0 0 (k+1)) (S.AB1 0 _) (S.ok_symm _ _ (S.A'B 0 (k+1))) h2 h5 h4,
        kv D hM (.inl (.b2e 0 k)) (S.B'A1 0 (k+1)) (S.ok_symm _ _ (S.A'A0 0 (k+1))) (S.A'B'0 0 (k+1)) h1 h5 h2,
        kv D hM (.inl (.b3e 0 (k+1) (.inr (by omega)))) (S.A'A0 0 (k+1)) (S.AB1 0 _) (S.ok_symm _ _ (S.A'B 0 (k+1))) h2 h5 h4⟩
  exact ⟨t0, t1, t1', t2, t3, t3', t4, t5, t5', fun i hi => by interval_cases i; exacts [k0, k1, k2, k3, k4, k5], tg⟩
end Crumple.Casc
