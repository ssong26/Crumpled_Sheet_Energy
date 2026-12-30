import Crumple2.AdjB
/-! # Neighbouring rungs in the coordinates of a rung -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

lemma Lb.up' {B B' : ℝ} {P : L5} (h : Lb B 1 1 0 P) (hB : B ≤ B') : Lb B' 1 1 0 P := h.up1 hB
lemma Ap.mono {B B' L μ ν : ℝ} {o : L5} (H : Ap B L μ ν o) (h : B ≤ B') : Ap B' L μ ν o := by
  have L1 := H.L1; have X := H.Xp
  exact { H with
    B2 := H.B2.trans h
    X0 := H.X0.trans (by gcongr)
    X1 := H.X1.trans (by gcongr)
    Y := H.Y.trans (by gcongr)
    Z := H.Z.trans (by gcongr)
    νX := H.νX.trans h }
lemma NN_sb (μ ν : ℝ) (P o : L5) : NN μ ν P o = bf μ ν (sb o P) (sb o P) := by unfold NN bf sb; ring
namespace Sys
variable {S : Star} (Y : Sys S) (θ l : ℝ)
/-- the hole parameter at a rung -/
def tt (v : S.V) (i : ℕ) : ℝ := tG (Y.b v^2) (Y.b v^2/Y.k v^2) ((Y.R v).U i) ((Y.R v).D i) (Y.o θ l v)
def gg (v : S.V) (i : ℕ) : L5 := gG (Y.b v^2) (Y.b v^2/Y.k v^2) ((Y.R v).U i) ((Y.R v).D i) (Y.o θ l v)
/-- positions on paper and in space of a lifted point -/
def xx (v : S.V) (P : L5) : E2 := (Y.A v).zinv (ph (Y.k v) P)
def yy (v : S.V) (P : L5) : E3 := (Y.A v).t • (Y.A v).G (Casc.sp (Y.b v) (Y.k v) P)
namespace Ok
variable {Y θ l} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} (H : Y.Ok M c₀ c B lam θ l hS)
include H
lemma pB {n m : ℕ} (h : n ≤ m) : B^n ≤ B^m := pow_le_pow_right₀ H.B1 h
lemma lB {n : ℕ} (h : 1 ≤ n) : B ≤ B^n := by simpa using H.pB h
lemma UB (v : S.V) {i : ℕ} (hi : i < Y.n v) : Lb B 1 1 0 ((Y.R v).U i) := (H.blk v).ok.UB i hi
lemma DB (v : S.V) {i : ℕ} (hi : i < Y.n v) : Lb B 1 1 0 ((Y.R v).D i) := (H.blk v).ok.DB i hi
lemma hl3 (hl : B^32 ≤ lam) : 10^5*(B^5)^3 ≤ lam := by
  have := pow_le_pow_left₀ (by norm_num) H.B2 17
  have B0 := H.B0
  calc 10^5*(B^5)^3 ≤ B^17*B^15 := by rw [← pow_mul]; gcongr; linarith
    _ = B^32 := by ring
    _ ≤ _ := hl
lemma tt_bd (hl : 10^5*(B^5)^3 ≤ lam) (v : S.V) {i : ℕ} (hi : i < Y.n v) : -1/25 ≤ Y.tt θ l v i ∧ Y.tt θ l v i ≤ -1/100 :=
  (H.ap v).t_bd ((H.UB v hi).up' (H.lB (by norm_num))) ((H.DB v hi).up' (H.lB (by norm_num))) ((H.blk v).ok.Ua i hi) ((H.blk v).ok.Da i hi) hl
lemma gg0 (hl : 10^5*(B^5)^3 ≤ lam) (v : S.V) {i : ℕ} (hi : i < Y.n v) : NN (Y.b v^2) (Y.b v^2/Y.k v^2) (Y.gg θ l v i) (Y.o θ l v) = 0 := by
  rw [NN_sb]
  exact (H.ap v).g0 ((H.UB v hi).up' (H.lB (by norm_num))) ((H.DB v hi).up' (H.lB (by norm_num))) ((H.blk v).ok.Ua i hi) ((H.blk v).ok.Da i hi) hl ((H.blk v).ok.qD i hi)
lemma U_pow (hl : 10^5*(B^5)^3 ≤ lam) (v : S.V) {i : ℕ} (hi : i < Y.n v) : lam^2 ≤ 27*B^5 * -NN (Y.b v^2) (Y.b v^2/Y.k v^2) ((Y.R v).U i) (Y.o θ l v) := by
  rw [NN_sb]
  have h := ((H.ap v).nd ((H.UB v hi).up' (H.lB (by norm_num))) ((H.DB v hi).up' (H.lB (by norm_num))) ((H.blk v).ok.Ua i hi) ((H.blk v).ok.Da i hi) hl).1
  have X := (H.ap v).X0
  have b := pow_pos H.B0 5
  rw [abs_le] at h
  calc lam^2 ≤ B^5*(Y.o θ l v).X := X
    _ ≤ B^5*(27 * -bf (Y.b v^2) (Y.b v^2/Y.k v^2) (sb (Y.o θ l v) ((Y.R v).U i)) (sb (Y.o θ l v) ((Y.R v).U i))) := by
        gcongr; have := (H.ap v).Xp; linarith [h.2]
    _ = _ := by ring
omit H in
lemma gg_eq (v : S.V) (i : ℕ) : Y.gg θ l v i = cb 1 ((Y.R v).U i) (Y.tt θ l v i) ((Y.R v).D i) := rfl
omit H in
lemma pp_up {U D N U' D' : L5} {g m : ℝ} (h1 : U' = pp U 0 D g N) (h2 : D' = cb 1 D m N) (t : ℝ) : cb 1 U' t D' = pp U t D (g+t*m) N ∧ cb 1 U t D = pp U' t D' (-(g+t*m)) N := by
  subst h1 h2; unfold pp cb; constructor <;> ext <;> simp only <;> ring
/-- neighbours in the same block -/
lemma nb_int (hl : 10^5*(B^5)^3 ≤ lam) (v : S.V) {i : ℕ} (hi : i+1 < Y.n v) :
    Nbh (B^16) lam (Y.b v^2) (Y.b v^2/Y.k v^2) ((Y.R v).U i) ((Y.R v).D i) ((Y.R v).N (i+1)) (Y.o θ l v) 0 ((Y.R v).g i) (Y.tt θ l v (i+1)) ((Y.R v).g i + Y.tt θ l v (i+1) * (Y.R v).m i) ∧
    Nbl (B^16) lam (Y.b v^2) (Y.b v^2/Y.k v^2) ((Y.R v).U (i+1)) ((Y.R v).D (i+1)) ((Y.R v).N (i+1)) (Y.o θ l v) (Y.tt θ l v i) ((Y.R v).g i + Y.tt θ l v i * (Y.R v).m i) := by
  have R := (H.blk v).ok
  have B0 := H.B0; have B1 := H.B1; have B2 := H.B2; have lam0 := H.lam0
  have b16 : B*B ≤ B^16 := by rw [← sq]; exact H.pB (by norm_num)
  have b1 : 1 ≤ B^16 := one_le_pow₀ B1
  have lam1 : 1 ≤ lam := B1.trans H.ll
  have up : ∀ t, -1/25 ≤ t → t ≤ -1/100 → |t| ≤ B^16 ∧ 1 ≤ B^16*((Y.R v).g i + t * (Y.R v).m i) ∧ (Y.R v).g i + t*(Y.R v).m i ≤ B^16*lam := fun t h1 h2 => by
    have w := R.win i hi t ⟨h1, by linarith⟩
    have p : 0 < (Y.R v).g i + t * (Y.R v).m i := by by_contra c; push Not at c; nlinarith
    refine ⟨by rw [abs_le]; constructor <;> linarith, w.trans (by gcongr; exact H.lB (by norm_num)), ?_⟩
    have h3 := R.gB i hi
    have h4 : |t*(Y.R v).m i| ≤ 1*B := by rw [abs_mul]; exact mul_le_mul (by rw [abs_le]; constructor <;> linarith) (R.mB i hi) (abs_nonneg _) zero_le_one
    calc _ ≤ 2*B := by linarith [le_abs_self (t*(Y.R v).m i)]
      _ ≤ B*B := by gcongr
      _ ≤ B^16 := b16
      _ ≤ _ := le_mul_of_one_le_right (by positivity) lam1
  obtain ⟨a1, a2⟩ := H.tt_bd hl v hi
  obtain ⟨a1', a2'⟩ := H.tt_bd hl v (i := i) (by omega)
  obtain ⟨u1, u2, u3⟩ := up _ a1 a2
  obtain ⟨u1', u2', u3'⟩ := up _ a1' a2'
  have w0 := R.win i hi 0 ⟨by norm_num, le_rfl⟩
  rw [zero_mul, add_zero] at w0
  have g0 : 0 < (Y.R v).g i := by by_contra c; push Not at c; nlinarith
  refine ⟨⟨by rw [abs_zero]; positivity, w0.trans (by gcongr; exact H.lB (by norm_num)), ?_, u1, u2, u3, ?_, ?_⟩, ⟨u1', u2', u3', ?_⟩⟩
  · calc _ ≤ B := R.gB i hi
      _ ≤ B^16*1 := by rw [mul_one]; exact H.lB (by norm_num)
      _ ≤ _ := by gcongr
  · rw [← R.nU i hi]
    have h := H.U_pow hl v hi
    have p : 0 < -NN (Y.b v^2) (Y.b v^2/Y.k v^2) ((Y.R v).U (i+1)) (Y.o θ l v) := by
      by_contra c; push Not at c; nlinarith [mul_nonneg (pow_pos B0 5).le (neg_nonneg.2 c), pow_pos lam0 2]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ p.le)
    calc 27*B^5 ≤ 2^5*B^5 := by gcongr; norm_num
      _ ≤ B^5*B^5 := by gcongr
      _ = B^10 := by ring
      _ ≤ _ := H.pB (by norm_num)
  · rw [← (pp_up (R.nU i hi) (R.nD i hi) _).1]; exact H.gg0 hl v hi
  · rw [← (pp_up (R.nU i hi) (R.nD i hi) _).2]; exact H.gg0 hl v (by omega)
end Ok
end Sys
end Crumple
