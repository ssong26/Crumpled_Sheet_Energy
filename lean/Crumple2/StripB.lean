import Crumple2.StripA
/-! # The rungs of a strip: the three bends -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc Vt Prof

section ends
variable {b l : ℝ} (S : Cas b (b^2/l^2)) (N : ℕ)
def d0 : ℝ := (cD (S.V (Lf 0)) (S.V (Rt 0))).b
lemma hE0 (L : LowS b l S) : S.V (Lf 0) = ⟨1/8, -2, 0, 0, 0⟩ := by
  have := L.Ua 0 (by omega); show S.V (E 0) = _; rw [S.hE]
  have : S.xA 0 = 1/8 := by change (S.V (E 0)).a = 1/8 at this; rw [S.hE] at this; exact this
  rw [this]; unfold pl; norm_num
lemma hD0 : cD (S.V (Lf 0)) (S.V (Rt 0)) = eN (d0 S) (pl 0 1) := by
  unfold d0; show cD (S.V (E 0)) (S.V (E 1)) = eN (cD (S.V (E 0)) (S.V (E 1))).b _; rw [S.hE, S.hE]; unfold eN cD cb pl; ext <;> simp
lemma ben0 (L : LowS b l S) : (benL S N).U 0 = ⟨1/8, -2, 0, 0, 0⟩ ∧ (benL S N).D 0 = eN (d0 S) (gN b 0) ∧ (benL S N).N 0 = gN b 0 ∧ ¬ (benL S N).r 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (if 0 < 2*N+5 then S.V (Lf 0) else (upL S N).U (0+1-(2*N+5))) = _; rw [if_pos (by omega), hE0 S L]
  · show (if 0 < 2*N+5 then cD (S.V (Lf 0)) (S.V (Rt 0)) else (upL S N).D (0+1-(2*N+5))) = _; rw [if_pos (by omega), hD0, gN0]
  · show (if 0 ≤ 2*N+5 then pl 0 1 else (upL S N).N (0+1-(2*N+5))) = _; rw [if_pos (by omega), gN0]
  · show ¬ (if 0 < 2*N+5 then (0 ≠ 0) else (upL S N).r (0+1-(2*N+5))); rw [if_pos (by omega)]; simp
lemma benE (L : LowS b l S) : (benL S N).U (2*N+10) = tr (2*N) ((sin (2*N*b)/b - 2*N)/b^2) ((1-cos (2*N*b))/b^2) (ro b (-1) (2*N*b) (ng ⟨1/8, -2, 0, 0, 0⟩)) ∧
    (benL S N).D (2*N+10) = eN (-d0 S) (gN b (2*N*b)) ∧ (benL S N).N (2*N+11) = gN b (2*N*b) ∧ ¬ (benL S N).r (2*N+10) := by
  have b0 := L.b0.ne'
  have e : 2*N+10+1-(2*N+5) = 6 := by omega
  have e' : 2*N+11+1-(2*N+5) = 7 := by omega
  have h := ro_gN' b0 false (2*N*b) 0
  rw [mul_zero, add_zero, show bsg false = -1 from rfl] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (if 2*N+10 < 2*N+5 then S.V _ else (upL S N).U (2*N+10+1-(2*N+5))) = _
    rw [if_neg (by omega), e]; show tr _ _ _ (ro _ _ _ (ng (S.V (Lf 0)))) = _; rw [hE0 S L]
  · show (if 2*N+10 < 2*N+5 then (lowL S).D (2*N+10) else (upL S N).D (2*N+10+1-(2*N+5))) = _
    rw [if_neg (by omega), e]; show ro _ _ _ (ng (cD (S.V (Lf 0)) (S.V (Rt 0)))) = _
    rw [hD0, ng_eN, ro_eN, ← gN0 b, nn2_gN, h]
  · show (if 2*N+11 ≤ 2*N+5 then (lowL S).N (2*N+11) else (upL S N).N (2*N+11+1-(2*N+5))) = _
    rw [if_neg (by omega), e']; show ro _ _ _ (Crumple.nn2 (pl 0 1)) = _
    rw [← gN0 b, nn2_gN, h]
  · show ¬ (if 2*N+10 < 2*N+5 then (lowL S).r (2*N+10) else (upL S N).r (2*N+10+1-(2*N+5)))
    rw [if_neg (by omega), e]; show ¬ (0 ≠ 0); simp
end ends
/-- constants -/
def Qs (M : ℕ) : ℝ := 2400*(M:ℝ)^3
def Bs (M : ℕ) : ℝ := Bu (6*M)*(1+3*Qs M+Qs M^2) + Qs M
section strip
variable {c : ℝ} {M : ℕ} {φ l : ℝ} {S : Cas (φ/(8*M)) ((φ/(8*M))^2/l^2)}
/-- the rungs of bend `k` in the strip -/
def sL (M : ℕ) (φ l : ℝ) (S : Cas (φ/(8*M)) ((φ/(8*M))^2/l^2)) (k : Fin 3) : RL where
  U := fun i => tr (Yk M φ k) ((Prof.gx M φ (Yk M φ k) - Yk M φ k)/(φ/(8*M))^2) (Prof.gz M φ (Yk M φ k)/(φ/(8*M))) (ro (φ/(8*M)) (bsg (sk k)) (pk φ k) ((benL S (Nk M k)).U i))
  D := fun i => ro (φ/(8*M)) (bsg (sk k)) (pk φ k) ((benL S (Nk M k)).D i)
  N := fun i => ro (φ/(8*M)) (bsg (sk k)) (pk φ k) ((benL S (Nk M k)).N i)
  w := (benL S (Nk M k)).w
  g := (benL S (Nk M k)).g
  m := (benL S (Nk M k)).m
  r := (benL S (Nk M k)).r
  qa := (benL S (Nk M k)).qa
  qb := (benL S (Nk M k)).qb
/-- the triangles of the strip -/
def TS (M : ℕ) (φ l : ℝ) (S : Cas (φ/(8*M)) ((φ/(8*M))^2/l^2)) (x y z : E2) : Prop :=
  ∃ k, S.TB (Nk M k) (x - pt 0 (Yk M φ k)) (y - pt 0 (Yk M φ k)) (z - pt 0 (Yk M φ k))
lemma _root_.Crumple.RD.mono_b {B b l : ℝ} {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {n : ℕ} {U D N : ℕ → L5} {w g m : ℕ → ℝ} {r : ℕ → Prop} {qa qb : ℕ → Option (ℝ × ℝ)}
    (H : RD B b l K T n U D N w g m r qa qb) {i j : ℕ} (h : i ≤ j) (hj : j < n) : (U i).b ≤ (U j).b := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    refine (ih (by omega)).trans ?_
    have h := H.win j hj 0 ⟨by norm_num, le_rfl⟩
    have B0 : 0 < B := by linarith [H.B2]
    have : 0 < g j := by rw [zero_mul, add_zero] at h; by_contra k; push Not at k; nlinarith
    rw [H.nU j hj]; show _ ≤ (U j).b + (0*_ + g j * (N (j+1)).b); rw [H.Nb _ (by omega)]; linarith
variable (P : SP c M φ l S) (L : LowS (φ/(8*M)) l S)
include P
lemma dd_ub : dd M φ ≤ 28*M ∧ 0 ≤ dd M φ := by
  have := Prof.WW_le (M := M) (by linarith [P.M0]) P.φ0 P.φ1; unfold WW at this; exact ⟨by linarith, by linarith [P.d6]⟩
lemma Yk_bd (k) : |Yk M φ k| ≤ 36*M := by
  have m := P.M0; have d := dd_ub P
  rw [abs_le]
  fin_cases k <;> simp [Yk, WW] <;> (try constructor) <;> linarith [d.1, d.2]
lemma pk_bd (k) : |pk φ k| ≤ φ := by
  have := P.φ0; rw [abs_le]; fin_cases k <;> simp [pk] <;> (try constructor) <;> linarith
include L in
theorem sL_ok (k : Fin 3) : (sL M φ l S k).ok (Bs M) (φ/(8*M)) l (KZ M φ l S) (TS M φ l S) (2*Nk M k+11) := by
  have m := P.M0
  have M0 : (0:ℝ) < M := by linarith
  have φ0 := P.φ0
  have b0 := P.bd.b0
  have Nk6 : Nk M k ≤ 6*M := by fin_cases k <;> simp [Nk] <;> omega
  have hN : 2 ≤ Nk M k := by have := P.M23; fin_cases k <;> simp [Nk] <;> omega
  have Bm : Bl (Nk M k) ≤ Bl (6*M) := by
    have : ((Nk M k : ℕ):ℝ) ≤ ((6*M:ℕ):ℝ) := by exact_mod_cast Nk6
    unfold Bl; gcongr
  have Bm' : Bu (Nk M k) ≤ Bu (6*M) := by
    have : ((Nk M k : ℕ):ℝ) ≤ ((6*M:ℕ):ℝ) := by exact_mod_cast Nk6
    unfold Bu Bl Bq; gcongr
  have Bp := Bl_50 (Nk M k)
  have H := (ben_ok P.bd L hN).mono Bm'
  have φb : φ = 8*M*(φ/(8*M)) := by field_simp
  have dU := dd_ub P
  have M3 : (M:ℝ) ≤ M^3 := by nlinarith [mul_pos M0 M0, mul_pos (mul_pos M0 M0) M0]
  have M23 : (M:ℝ)^2 ≤ M^3 := by nlinarith [mul_pos M0 M0, mul_pos (mul_pos M0 M0) M0]
  refine H.rot b0 (by linarith [L.b1]) (Q := Qs M) (by rcases bsg_or (sk k) with q | q <;> rw [q] <;> norm_num) ?_ ?_ ?_ ?_ le_rfl ?_ ?_
  · refine (pk_bd P k).trans ?_
    nth_rw 1 [φb]; unfold Qs; gcongr; linarith
  · refine (Yk_bd P k).trans ?_; unfold Qs; linarith
  · rw [abs_div, abs_of_pos (by positivity : 0 < (φ/(8*M))^2), div_le_iff₀ (by positivity)]
    refine (Prof.gx_bd M0 φ0 dU.2 _).trans ((mul_le_mul_of_nonneg_left (Yk_bd P k) (sq_nonneg _)).trans ?_)
    have : φ^2 = 64*M^2*(φ/(8*M))^2 := by nth_rw 1 [φb]; ring
    rw [this]; unfold Qs; nlinarith [mul_pos (pow_pos M0 3) (pow_pos b0 2)]
  · rw [abs_div, abs_of_pos b0, div_le_iff₀ b0]
    refine (Prof.gz_bd M0 φ0 P.φ1 dU.2 _).trans ?_
    have h1 : |Yk M φ k - WW M φ| ≤ 72*M := by
      have := abs_le.1 (Yk_bd P k); rw [abs_le]; unfold WW at *; constructor <;> linarith [this.1, this.2, dU.1, dU.2]
    have h2 : WW M φ ≤ 36*M := by unfold WW; linarith [dU.1]
    calc _ ≤ 5/4*φ*(72*M) + φ*(36*M) := by gcongr
      _ = 1008*M^2*(φ/(8*M)) := by nth_rw 1 2 [φb]; ring
      _ ≤ _ := by unfold Qs; gcongr; linarith
  · intro i hi x hx
    have hU : ∀ i < 2*Nk M k+11, -2 ≤ ((benL S (Nk M k)).U i).b ∧ ((benL S (Nk M k)).U i).b ≤ 2*Nk M k+2 := fun i hi => by
      have h1 := H.mono_b (Nat.zero_le i) hi; have h2 := H.mono_b (show i ≤ 2*Nk M k+10 by omega) (by omega)
      rw [(ben0 S (Nk M k) L).1] at h1; rw [(benE S (Nk M k) L).1] at h2
      exact ⟨h1, h2.trans (le_of_eq (by simp only [tr, ro, ng]; ring))⟩
    have hx1 : -2 ≤ x 1 ∧ x 1 ≤ 2*Nk M k+2 := by
      rcases hx with rfl | ⟨h, t, ht, rfl⟩
      · exact hU i hi
      · have a := hU i hi; have a' := hU (i+1) h
        rw [H.nU i h] at a'
        have nb := H.Nb (i+1) (by omega)
        change -2 ≤ ((benL S (Nk M k)).U i).b + (0*_ + _ * ((benL S (Nk M k)).N (i+1)).b) ∧ ((benL S (Nk M k)).U i).b + (0*_ + _ * ((benL S (Nk M k)).N (i+1)).b) ≤ _ at a'
        show -2 ≤ ((benL S (Nk M k)).U i).b + (0*_ + _ * ((benL S (Nk M k)).N (i+1)).b) ∧ ((benL S (Nk M k)).U i).b + (0*_ + _ * ((benL S (Nk M k)).N (i+1)).b) ≤ _
        rw [nb, zero_mul, zero_add, mul_one] at a' ⊢
        obtain ⟨t0, t1⟩ := ht
        constructor <;> nlinarith [a.1, a.2, a'.1, a'.2, mul_nonneg t0 (sub_nonneg.2 a'.1), mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 a.1), mul_nonneg t0 (sub_nonneg.2 a'.2), mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 a.2)]
    rw [P.KS_band (k := k) (by show (x 1 + Yk M φ k) ∈ Icc _ _; constructor <;> linarith [hx1.1, hx1.2]), SB_act]
    have e : pt ((x + pt 0 (Yk M φ k)) 0) ((x + pt 0 (Yk M φ k)) 1 - Yk M φ k) = x := by ext i; fin_cases i <;> simp [pt]
    rw [e, Gs_apply]; congr 1
    ext i; fin_cases i
    · simp
    · simp; field_simp; ring
    · simp; field_simp
  · intro p q o h; exact ⟨k, by simpa using h⟩
end strip
end Crumple
