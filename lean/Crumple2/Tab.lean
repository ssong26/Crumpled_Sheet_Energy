import Crumple2.Left
import Crumple2.ColL
/-! # The windows of the cascade -/
open Real Set Filter Topology
noncomputable section
namespace Crumple.Casc
open Vt
namespace Cas
variable {b ν : ℝ} (S : Cas b ν)

/-- position on paper (scaled) -/
def p (v : Vt) : E2 := pt (S.V v).a (S.V v).b
/-- same length on paper and in space -/
def ok (u v : Vt) : Prop := NN (b^2) ν (S.V u) (S.V v) = 0
lemma ok_symm (u v : Vt) (h : S.ok u v) : S.ok v u := by
  unfold ok at *; rw [← h]; unfold NN; ring
lemma ok_refl (u : Vt) : S.ok u u := by unfold ok NN; ring
lemma p0 (v : Vt) : S.p v 0 = (S.V v).a := rfl
lemma p1 (v : Vt) : S.p v 1 = (S.V v).b := rfl
lemma area_eq (u v w : Vt) : area (S.p u) (S.p v) (S.p w) = ar (S.V u) (S.V v) (S.V w) := rfl

lemma xCA' (j) : S.xC (j+1) < S.xA' (j+1) := (S.o1 j).trans ((S.o2 j).trans ((S.o3 j).trans ((S.o4 j).trans (S.o5 j))))
lemma xA'm (j) : S.xA' j < S.xA' (j+1) := (S.o6 j).trans (S.xCA' _)
lemma aA'le (j i) : (S.V (A' j i)).a ≤ S.xA' j := by rcases j with _ | j; exacts [S.wA' i, (S.aA' _ _).le]
lemma aB'le (j i) : (S.V (B' j i)).a ≤ S.xA' j := by
  rcases j with _ | j; exacts [S.wB' i, (S.aB' _ _).trans_le ((S.o3 j).trans ((S.o4 j).trans (S.o5 j))).le]

section
variable {S}
lemma L {u v w : Vt} (h : 0 < ar (S.V u) (S.V v) (S.V w)) (k : S.ok v w) : Adj S.p S.ok (u, v) (u, w) := Adj.left h k
lemma R {u v w : Vt} (h : 0 < ar (S.V u) (S.V w) (S.V v)) (k : S.ok u v) : Adj S.p S.ok (u, w) (v, w) := Adj.right h k
end
lemma rot (P Q R : L5) : ar P Q R = ar Q R P := by unfold ar; ring

/-! ### pairs of the edge strip -/
lemma okFF (j k : ℕ) : S.ok (F j) (F k) := by unfold ok; rw [S.hF, S.hF, pl_pl]
lemma okFE (j k : ℕ) : S.ok (F j) (E k) := by unfold ok; rw [S.hF, S.hE, pl_pl]
lemma okE (j k : ℕ) : S.ok (E j) (E k) := by unfold ok; rw [S.hE, S.hE, pl_pl]
lemma okEP (j k : ℕ) : S.ok (E j) (P k) := by
  obtain ⟨y, h, -⟩ := S.hP k; unfold ok; rw [S.hE, h, pl_pl]
lemma okP (j k : ℕ) : S.ok (P j) (P k) := by
  obtain ⟨y, h, -⟩ := S.hP j; obtain ⟨y', h', -⟩ := S.hP k; unfold ok; rw [h, h', pl_pl]

lemma xAP (j) : S.xA j < S.xP (j+1) := (S.wA j).trans_lt ((S.o6 j).trans ((S.o1 _).trans ((S.o2 _).trans (S.o3 _))))
lemma xAm (j) : S.xA j < S.xA (j+1) := (S.xAP j).trans (S.o4 _)
lemma pE (j : ℕ) : (-3:ℝ) < -2/2^j ∧ (-2:ℝ)/2^j < -2/2^(j+1) := by
  have p1 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_succ]; linarith
lemma xFm (j) : S.xF j < S.xF (j+1) := (S.wF j).trans_lt (by rw [S.xF']; exact S.xA'm j)
lemma ff1 (j : ℕ) : 0 < ar (S.V (F j)) (S.V (F (j+1))) (S.V (E (j+1))) := by
  rw [S.hF, S.hF, S.hE]; unfold ar pl; simp only
  have := mul_pos (sub_pos.2 (S.xFm j)) (sub_pos.2 (pE (j+1)).1)
  linarith
lemma ff2 (j : ℕ) : 0 < ar (S.V (F j)) (S.V (E (j+1))) (S.V (E j)) := by
  rw [S.hF, S.hE, S.hE]; unfold ar pl; simp only
  have h1 := mul_pos (sub_pos.2 ((S.wF j).trans_lt ((S.o6 j).trans ((S.o1 _).trans ((S.o2 _).trans ((S.o3 _).trans (S.o4 _))))))) (sub_pos.2 (pE j).1)
  have h2 := mul_nonneg (sub_nonneg.2 (S.wE j)) (sub_pos.2 (pE (j+1)).1).le
  linarith
lemma f1 (j : ℕ) : Adj S.p S.ok (F j, F (j+1)) (F j, E (j+1)) := L (S.ff1 j) (S.okFE _ _)
lemma f2 (j : ℕ) : Adj S.p S.ok (F j, E (j+1)) (E j, E (j+1)) := R (S.ff2 j) (S.okFE _ _)
lemma f3 (j : ℕ) : Adj S.p S.ok (F j, F (j+1)) (E (j+1), F (j+1)) := R (S.ff1 j) (S.okFE _ _)
lemma f4 (j : ℕ) : Adj S.p S.ok (E j, F j) (E j, E (j+1)) := L (by rw [rot]; exact S.ff2 j) (S.okFE _ _)
lemma aa1 (j : ℕ) : 0 < ar (S.V (E j)) (S.V (E (j+1))) (S.V (P (j+1))) := by
  obtain ⟨y, h, h1, -⟩ := S.hP (j+1)
  rw [S.hE, S.hE, h]; unfold ar pl; simp only
  have h1 := mul_pos (sub_pos.2 (S.xAm j)) (sub_pos.2 h1)
  have h2 := mul_pos (sub_pos.2 (S.o4 j)) (sub_pos.2 (pE j).2)
  linarith
lemma a1 (j : ℕ) : Adj S.p S.ok (E j, E (j+1)) (E j, P (j+1)) := L (S.aa1 j) (S.okEP _ _)
lemma a2 (j : ℕ) : Adj S.p S.ok (E j, P (j+1)) (P j, P (j+1)) := R (S.tE j) (S.okEP _ _)
lemma a2' (j : ℕ) : Adj S.p S.ok (E j, E (j+1)) (P (j+1), E (j+1)) := R (S.aa1 j) (S.okEP _ _)
lemma a3' (j : ℕ) : Adj S.p S.ok (P j, E j) (P j, P (j+1)) := L (by rw [rot]; exact S.tE j) (S.okEP _ _)
lemma a3 (j : ℕ) : Adj S.p S.ok (P j, P (j+1)) (P j, C (j+1)) := L (S.t1 j) (S.PC _)
lemma a4 (j : ℕ) : Adj S.p S.ok (P (j+1), C (j+1+1)) (C (j+1), C (j+1+1)) := R (S.t2 j) (S.PC _)
lemma a4a : Adj S.p S.ok (P 0, C 1) (P', C 1) := R S.t2a S.PP'
lemma a4b : Adj S.p S.ok (P', C 1) (C 0, C 1) := R S.t2b S.P'C0
lemma a5 (j : ℕ) : Adj S.p S.ok (C j, C (j+1)) (C j, A (j+1) 0) := L (S.t3 j) (S.CA _)
lemma a5' : Adj S.p S.ok (C 0, C 1) (C', C 1) := R S.t3a S.CC'
lemma a5'' : Adj S.p S.ok (C', C 1) (C', A 1 0) := L (by rw [rot]; exact S.t3' 0) (S.CA 0)
lemma a6 (j : ℕ) : Adj S.p S.ok (lc j, A (j+1) 0) (la j, A (j+1) 0) := R (S.t4 j) (S.c2a2 _)
lemma a6' (j : ℕ) : Adj S.p S.ok (C (j+1), A (j+1+1) 0) (C (j+1), A' (j+1) 0) := L (S.t4 (j+1)) (S.ok_symm _ _ (S.A'A0 (j+1) 0))
lemma a7 (j : ℕ) : Adj S.p S.ok (P j, P (j+1)) (C (j+1), P (j+1)) := R (S.t1 j) (S.PnC _)
lemma a8 (j : ℕ) : Adj S.p S.ok (C (j+1), P (j+1)) (C (j+1), C (j+1+1)) := L (by rw [rot]; exact S.t2 j) (S.PnC _)
lemma a9 (j : ℕ) : Adj S.p S.ok (C (j+1), A' (j+1) 0) (C (j+1), A (j+1) 0) := L (S.t5 j) (S.ok_symm _ _ (S.AA' j 0))
lemma a9' (j : ℕ) : Adj S.p S.ok (C (j+1), A' (j+1) 0) (A (j+1) 0, A' (j+1) 0) := R (S.t5 j) (S.CA _)
lemma a10 (j : ℕ) : Adj S.p S.ok (C (j+1), A (j+1) 0) (lc j, A (j+1) 0) := R (S.t3' j) (S.ok_symm _ _ (S.c2C j))
lemma a11 (j : ℕ) : Adj S.p S.ok (la j, A (j+1) 0) (la j, B (j+1) 1) := L (S.t6 j) (S.AB1 _ 0)
lemma a12 : Adj S.p S.ok (A'', B 1 1) (A' 0 0, B 1 1) := R S.t6a S.A''A'
lemma a13 (j : ℕ) : Adj S.p S.ok (la j, A (j+1) 0) (B (j+1) 1, A (j+1) 0) := R (S.t6 j) (S.a2B j)

/-! ### pairs of the bulk -/
section bulk
/-- areas in terms of abscissae -/
lemma arV {u v w : Vt} {a a' a'' y y' y'' : ℝ} (h1 : (S.V u).a = a) (h2 : (S.V v).a = a') (h3 : (S.V w).a = a'')
    (k1 : (S.V u).b = y) (k2 : (S.V v).b = y') (k3 : (S.V w).b = y'') :
    ar (S.V u) (S.V v) (S.V w) = (a' - a) * (y'' - y) - (y' - y) * (a'' - a) := by unfold ar; rw [h1, h2, h3, k1, k2, k3]

/-- the vertex of row `j` at height `m` on the left side of the strips of row `j+1` -/
def q (j m : ℕ) : Vt := if m % 2 = 0 then B' j (m/2) else A' j (m/2)
def xq (j m : ℕ) : ℝ := (S.V (q j m)).a
lemma aq (j m : ℕ) : (S.V (q j m)).a = S.xq j m := rfl
lemma bq (j m : ℕ) : (S.V (q j m)).b = m/2^j := by
  unfold q; split_ifs with h
  · rw [S.bB']; congr 1; have := Nat.div_add_mod m 2; rw [h] at this; exact_mod_cast this
  · rw [S.bA']; congr 1; have := Nat.div_add_mod m 2; rw [show m % 2 = 1 by omega] at this; exact_mod_cast this
lemma xq_le (j m : ℕ) : S.xq j m ≤ S.xA' j := by
  unfold xq q; split_ifs; exacts [S.aB'le _ _, S.aA'le _ _]
lemma okqB (j m : ℕ) : S.ok (q j m) (B (j+1) m) := by
  unfold q; split_ifs with h
  · have := S.B'B j (m/2); rwa [show 2 * (m/2) = m by omega] at this
  · have := S.A'B j (m/2); rwa [show 2 * (m/2) + 1 = m by omega] at this
lemma okqA (j m : ℕ) : S.ok (q j m) (A (j+1) m) := by
  unfold q; split_ifs with h
  · have := S.B'A1 j (m/2); rwa [show 2 * (m/2) = m by omega] at this
  · have := S.A'A1 j (m/2); rwa [show 2 * (m/2) + 1 = m by omega] at this
lemma okqA' (j m : ℕ) : S.ok (q j (m+1)) (A (j+1) m) := by
  unfold q; split_ifs with h
  · have := S.B'A0 j ((m+1)/2 - 1)
    rwa [show 2 * ((m+1)/2 - 1) + 1 = m by omega, show (m+1)/2 - 1 + 1 = (m+1)/2 by omega] at this
  · have := S.A'A0 j ((m+1)/2); rwa [show 2 * ((m+1)/2) = m by omega] at this
lemma okqq (j m : ℕ) : S.ok (q j m) (q j (m+1)) := by
  unfold q; split_ifs with h h' h'
  · omega
  · have := S.ok_symm _ _ (S.A'B'0 j (m/2)); rwa [show (m+1)/2 = m/2 by omega]
  · have := S.A'B'1 j (m/2); rwa [show (m+1)/2 = m/2 + 1 by omega]
  · omega

lemma pw (j : ℕ) : (0:ℝ) < 1/2^j := by positivity
lemma xqB (j m : ℕ) : S.xq j m < S.xB (j+1) := (S.xq_le j m).trans_lt ((S.o6 j).trans (S.o1 _))
lemma xBA (j : ℕ) : S.xB (j+1) < S.xA (j+1) := (S.o2 j).trans ((S.o3 j).trans (S.o4 j))
lemma xB'A (j : ℕ) : S.xB' (j+1) < S.xA (j+1) := (S.o3 j).trans (S.o4 j)
lemma xA'B (j : ℕ) : S.xA' j < S.xB (j+1) := (S.o6 j).trans (S.o1 _)
lemma two (j : ℕ) : (1:ℝ)/2^j = 2/2^(j+1) := by rw [pow_succ]; field_simp

lemma b1 (j m : ℕ) : Adj S.p S.ok (q j m, B (j+1) m) (q j m, A (j+1) m) := L (by
  rw [S.arV (S.aq _ _) (S.aB _ _) (S.aA _ _) (S.bq _ _) (S.bB _ _) (S.bA _ _)]
  have e : (m:ℝ)/2^j = 2*m/2^(j+1) := by rw [pow_succ]; field_simp
  have := mul_pos (sub_pos.2 (S.xqB j m)) (pw (j+1))
  rw [e]; convert this using 1; ring) (S.ok_symm _ _ (S.AB0 _ _))
lemma b2 (j m : ℕ) : Adj S.p S.ok (q j m, A (j+1) m) (q j (m+1), A (j+1) m) := R (by
  rw [S.arV (S.aq _ _) (S.aA _ _) (S.aq _ _) (S.bq _ _) (S.bA _ _) (S.bq _ _)]
  have e : (m:ℝ)/2^j = 2*m/2^(j+1) := by rw [pow_succ]; field_simp
  have e' : ((m+1:ℕ):ℝ)/2^j = (2*m+2)/2^(j+1) := by rw [pow_succ]; push_cast; field_simp
  have h1 := (S.xqB j m).trans (S.xBA _)
  have h2 := (S.xqB j (m+1)).trans (S.xBA _)
  have := mul_pos (add_pos (sub_pos.2 h1) (sub_pos.2 h2)) (pw (j+1))
  rw [e, e']; convert this using 1; ring) (S.okqq _ _)
lemma b3 (j m : ℕ) : Adj S.p S.ok (q j (m+1), A (j+1) m) (q j (m+1), B (j+1) (m+1)) := L (by
  rw [S.arV (S.aq _ _) (S.aA _ _) (S.aB _ _) (S.bq _ _) (S.bA _ _) (S.bB _ _)]
  have e' : ((m+1:ℕ):ℝ)/2^j = (2*m+2)/2^(j+1) := by rw [pow_succ]; push_cast; field_simp
  have := mul_pos (sub_pos.2 (S.xqB j (m+1))) (pw (j+1))
  rw [e']; convert this using 1; push_cast; ring) (S.AB1 _ _)
lemma b4 (j m : ℕ) : Adj S.p S.ok (B (j+1) m, B' (j+1) m) (B (j+1) m, A (j+1) m) := L (by
  rw [S.arV (S.aB _ _) (S.aB' _ _) (S.aA _ _) (S.bB _ _) (S.bB' _ _) (S.bA _ _)]
  have := mul_pos (sub_pos.2 (S.o2 j)) (pw (j+1))
  convert this using 1; ring) (S.ok_symm _ _ (S.AB'0 _ _))
lemma b5 (j m : ℕ) : Adj S.p S.ok (B (j+1) m, A (j+1) m) (q j m, A (j+1) m) := R (by
  rw [S.arV (S.aB _ _) (S.aA _ _) (S.aq _ _) (S.bB _ _) (S.bA _ _) (S.bq _ _)]
  have e : (m:ℝ)/2^j = 2*m/2^(j+1) := by rw [pow_succ]; field_simp
  have := mul_pos (sub_pos.2 (S.xqB j m)) (pw (j+1))
  rw [e]; convert this using 1; ring) (S.ok_symm _ _ (S.okqB _ _))
lemma b6 (j m : ℕ) : Adj S.p S.ok (q j (m+1), A (j+1) m) (B (j+1) (m+1), A (j+1) m) := R (by
  rw [S.arV (S.aq _ _) (S.aA _ _) (S.aB _ _) (S.bq _ _) (S.bA _ _) (S.bB _ _)]
  have e' : ((m+1:ℕ):ℝ)/2^j = (2*m+2)/2^(j+1) := by rw [pow_succ]; push_cast; field_simp
  have := mul_pos (sub_pos.2 (S.xqB j (m+1))) (pw (j+1))
  rw [e']; convert this using 1; push_cast; ring) (S.okqB _ _)
lemma b7 (j m : ℕ) : Adj S.p S.ok (B (j+1) (m+1), A (j+1) m) (B (j+1) (m+1), B' (j+1) (m+1)) := L (by
  rw [S.arV (S.aB _ _) (S.aA _ _) (S.aB' _ _) (S.bB _ _) (S.bA _ _) (S.bB' _ _)]
  have := mul_pos (sub_pos.2 (S.o2 j)) (pw (j+1))
  convert this using 1; push_cast; ring) (S.AB'1 _ _)
lemma b8 (j m : ℕ) : Adj S.p S.ok (B' (j+1) m, B (j+1+1) (2*m)) (B' (j+1) m, A (j+1+1) (2*m)) := L (by
  rw [S.arV (S.aB' _ _) (S.aB _ _) (S.aA _ _) (S.bB' _ _) (S.bB _ _) (S.bA _ _)]
  have := mul_pos (sub_pos.2 (((S.xB'A j).trans (S.o5 j)).trans (S.xA'B (j+1)))) (pw (j+1+1))
  have e : (2*m:ℝ)/2^(j+1) = 2*(2*m)/2^(j+1+1) := by rw [pow_succ _ (j+1)]; field_simp
  rw [e]; convert this using 1; push_cast; ring) (S.ok_symm _ _ (S.AB0 _ _))
lemma b9 (j m : ℕ) : Adj S.p S.ok (B' (j+1) m, A (j+1+1) (2*m)) (B' (j+1) m, A' (j+1) m) := L (by
  rw [S.arV (S.aB' _ _) (S.aA _ _) (S.aA' _ _) (S.bB' _ _) (S.bA _ _) (S.bA' _ _)]
  have h1 := (S.xB'A j).trans (S.o5 j)
  have h2 := (S.xA'B (j+1)).trans (S.xBA _)
  have := mul_pos (add_pos (sub_pos.2 h2) (sub_pos.2 (h1.trans h2))) (pw (j+1+1))
  have e : (2*m:ℝ)/2^(j+1) = 2*(2*m)/2^(j+1+1) := by rw [pow_succ _ (j+1)]; field_simp
  have e' : (2*m+1:ℝ)/2^(j+1) = 2*(2*m+1)/2^(j+1+1) := by rw [pow_succ _ (j+1)]; field_simp
  rw [e, e']; convert this using 1; push_cast; ring) (S.ok_symm _ _ (S.A'A0 _ _))
lemma b10 (j m : ℕ) : Adj S.p S.ok (B' (j+1) m, A' (j+1) m) (B' (j+1) m, A (j+1) m) := L (by
  rw [S.arV (S.aB' _ _) (S.aA' _ _) (S.aA _ _) (S.bB' _ _) (S.bA' _ _) (S.bA _ _)]
  have := mul_pos (sub_pos.2 (S.o5 j)) (pw (j+1))
  convert this using 1; ring) (S.ok_symm _ _ (S.AA' _ _))
lemma b10' (j m : ℕ) : Adj S.p S.ok (B' (j+1) m, A' (j+1) m) (A (j+1) m, A' (j+1) m) := R (by
  rw [S.arV (S.aB' _ _) (S.aA' _ _) (S.aA _ _) (S.bB' _ _) (S.bA' _ _) (S.bA _ _)]
  have := mul_pos (sub_pos.2 (S.o5 j)) (pw (j+1))
  convert this using 1; ring) (S.ok_symm _ _ (S.AB'0 _ _))
lemma b11 (j m : ℕ) : Adj S.p S.ok (B' (j+1) m, A (j+1) m) (B (j+1) m, A (j+1) m) := R (by
  rw [S.arV (S.aB' _ _) (S.aA _ _) (S.aB _ _) (S.bB' _ _) (S.bA _ _) (S.bB _ _)]
  have := mul_pos (sub_pos.2 (S.o2 j)) (pw (j+1))
  convert this using 1; ring) (S.ok_symm _ _ (S.BB' _ _))
lemma b12 (j m : ℕ) : Adj S.p S.ok (B (j+1) (m+1), A (j+1) m) (B' (j+1) (m+1), A (j+1) m) := R (by
  rw [S.arV (S.aB _ _) (S.aA _ _) (S.aB' _ _) (S.bB _ _) (S.bA _ _) (S.bB' _ _)]
  have := mul_pos (sub_pos.2 (S.o2 j)) (pw (j+1))
  convert this using 1; push_cast; ring) (S.BB' _ _)
lemma b13 (j m : ℕ) : Adj S.p S.ok (B' (j+1) (m+1), A (j+1) m) (B' (j+1) (m+1), A' (j+1) m) := L (by
  rw [S.arV (S.aB' _ _) (S.aA _ _) (S.aA' _ _) (S.bB' _ _) (S.bA _ _) (S.bA' _ _)]
  have := mul_pos (sub_pos.2 (S.o5 j)) (pw (j+1))
  convert this using 1; push_cast; ring) (S.AA' _ _)
lemma b13' (j m : ℕ) : Adj S.p S.ok (A (j+1) m, A' (j+1) m) (B' (j+1) (m+1), A' (j+1) m) := R (by
  rw [S.arV (S.aA _ _) (S.aA' _ _) (S.aB' _ _) (S.bA _ _) (S.bA' _ _) (S.bB' _ _)]
  have := mul_pos (sub_pos.2 (S.o5 j)) (pw (j+1))
  convert this using 1; push_cast; ring) (S.AB'1 _ _)
lemma b14 (j m : ℕ) : Adj S.p S.ok (B' (j+1) (m+1), A' (j+1) m) (B' (j+1) (m+1), A (j+1+1) (2*m+1)) := L (by
  rw [S.arV (S.aB' _ _) (S.aA' _ _) (S.aA _ _) (S.bB' _ _) (S.bA' _ _) (S.bA _ _)]
  have h1 := (S.xB'A j).trans (S.o5 j)
  have h2 := (S.xA'B (j+1)).trans (S.xBA _)
  have := mul_pos (add_pos (sub_pos.2 h2) (sub_pos.2 (h1.trans h2))) (pw (j+1+1))
  have e : (2*((m+1:ℕ):ℝ))/2^(j+1) = 2*(2*m+2)/2^(j+1+1) := by rw [pow_succ _ (j+1)]; push_cast; field_simp
  have e' : (2*m+1:ℝ)/2^(j+1) = 2*(2*m+1)/2^(j+1+1) := by rw [pow_succ _ (j+1)]; field_simp
  rw [e, e']; convert this using 1; push_cast; ring) (S.A'A1 _ _)
lemma b15 (j m : ℕ) : Adj S.p S.ok (B' (j+1) (m+1), A (j+1+1) (2*m+1)) (B' (j+1) (m+1), B (j+1+1) (2*m+2)) := L (by
  rw [S.arV (S.aB' _ _) (S.aA _ _) (S.aB _ _) (S.bB' _ _) (S.bA _ _) (S.bB _ _)]
  have := mul_pos (sub_pos.2 (((S.xB'A j).trans (S.o5 j)).trans (S.xA'B (j+1)))) (pw (j+1+1))
  have e : (2*((m+1:ℕ):ℝ))/2^(j+1) = 2*(2*m+2)/2^(j+1+1) := by rw [pow_succ _ (j+1)]; push_cast; field_simp
  rw [e]; convert this using 1; push_cast; ring) (S.AB1 _ (2*m+1))
end bulk
end Cas
end Crumple.Casc
