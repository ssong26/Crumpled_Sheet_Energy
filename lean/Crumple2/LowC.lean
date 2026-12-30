import Crumple2.LowA
import Crumple2.LowB
/-! # The creases of the cascade that cross the edge of the hole, from below -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple.Casc
open Crumple Crumple.Star Vt

/-- end points on the cylinder, in the coordinates of row `0` -/
def gr (b r a n : ℝ) : L5 := ⟨a, n, 3/37, (r*sin (n*b) - n*b)/b^3, (1 - r*cos (n*b))/b^2⟩
lemma up_ring' {b : ℝ} (hb : b ≠ 0) (r a k : ℝ) : up^[1] (ring (b/2) r (k*(b/2)) a k (40/37)) = gr b r (23/64 + 5/6*a) (k/2) := by
  show up _ = _
  have e : k*(b/2) = k/2*b := by ring
  unfold up ring gr; rw [e]; ext <;> simp only <;> field_simp <;> ring
lemma cut_ring (b r f a a' y X : ℝ) (h : a' - a ≠ 0) : cut (ring b r f a y X) (ring b r f a' y X) = ring b r f (-9/32) y X := by
  unfold cut lp ring; ext <;> simp only <;> field_simp <;> ring
lemma cutA (z : ZZ) (k : ℝ) (h : (pA' z k).a < (qB z k).a) : cut (pA' z k) (qB z k) = ring z.1 (rv z.1) (k*z.1) (-9/32) k (40/37) := by
  unfold pA' qB at *; exact cut_ring _ _ _ _ _ _ _ (sub_pos.2 h).ne'
lemma cutB (z : ZZ) (k : ℝ) (h : (pB' z k).a < (qB z k).a) : cut (pB' z k) (qB z k) = ring z.1 (rv z.1) (k*z.1) (-9/32) k (40/37) := by
  unfold pB' qB at *; exact cut_ring _ _ _ _ _ _ _ (sub_pos.2 h).ne'
/-- names of the end points, from below -/
def Lf : ℕ → Vt
  | 0 => E 0 | 1 => P 0 | 2 => P' | 3 => C 0 | 4 => C' | 5 => A'' | j+6 => if j % 2 = 0 then A' 0 (j/2) else B' 0 (j/2+1)
def Rt : ℕ → Vt
  | 0 => E 1 | 1 => P 1 | 2 => C 1 | 3 => C 1 | 4 => A 1 0 | 5 => A 1 0 | j+6 => B 1 (j+1)
/-- radius of the cylinder -/
def ρr (b : ℝ) : ℝ := rv (b/2)
/-- what is needed about the end points -/
structure LowS (b l : ℝ) (S : Cas b (b^2/l^2)) : Prop where
  b0 : 0 < b
  b1 : b ≤ 1/10
  U : ∀ i ≤ 6, Near (1/1000) (S.V (Lf i)) (Ul i)
  W : ∀ i ≤ 6, |(S.V (Rt i)).a - Wl i| ≤ 1/1000
  D : ∀ i ≤ 6, Near (1/1000) (cD (S.V (Lf i)) (S.V (Rt i))) (Dl i)
  N : ∀ i ≤ 5, Near (1/1000) (cN (S.V (Lf i)) (S.V (Lf (i+1)))) (Nl i)
  Ua : ∀ i ≤ 5, (S.V (Lf i)).a = 1/8
  gU : ∀ j : ℕ, S.V (Lf (j+6)) = gr b (ρr b) (1/8) (j+1)
  gW : ∃ x, |x - Wl 6| ≤ 1/1000 ∧ ∀ n : ℕ, S.V (B 1 n) = gr b (ρr b) x n
  gQ : ∀ n : ℕ, S.V (A 1 n) = gr b (ρr b * cos (b/2)) (23/64) (n+1/2)
  q1 : NN (b^2) (b^2/l^2) (S.V (P 1)) (S.V P') = 0
theorem low_ev {b l : ℝ} {s : ℕ → V4} {S₀ : Cas0 b (b^2/l^2)} {D : LD S₀} (b0 : 0 < b) (b1 : b ≤ 1/10) (R : Rowed D.cas s) (h0 : D.cas.V0) (x0 : D.cas.xA' 0 = 1/8)
    (H : LN (zz b (b^2/l^2) s 1)) (Pz1 : ∀ k, (pA' (zz b (b^2/l^2) s 1) k).a < (qB (zz b (b^2/l^2) s 1) k).a ∧ (pB' (zz b (b^2/l^2) s 1) k).a < (qB (zz b (b^2/l^2) s 1) k).a) :
    LowS b l D.cas := by
  have eU' : ∀ i ≤ 6, D.cas.V (Lf i) = up (eU (zz b (b^2/l^2) s 1) i) := fun i hi => by
    interval_cases i
    exacts [R.eE, R.eP, R.eP', R.eC, R.eC', R.eA'', (R.eA' 0).trans (by simp [eU])]
  have eW' : ∀ i ≤ 6, D.cas.V (Rt i) = up (eW (zz b (b^2/l^2) s 1) i) := fun i hi => by
    interval_cases i
    exacts [R.E 0, R.P 0, R.C 0, R.C 0, (R.A 0 0).trans (by simp [eW]), (R.A 0 0).trans (by simp [eW]), (R.B 0 1).trans (by simp [eW])]
  have z1 : (zz b (b^2/l^2) s 1).1 = b/2 := by simp [zz]
  have gB : ∀ n : ℕ, D.cas.V (B 1 n) = gr b (ρr b) (23/64 + 5/6 * aB (b/2) (zz b (b^2/l^2) s 1).2.1) n := fun n => by
    refine (R.B 0 n).trans ?_
    unfold qB; rw [zero_add, z1, up_ring' b0.ne']; congr 1; ring
  exact
  { b0 := b0
    b1 := b1
    U := fun i hi => by rw [eU' i hi]; exact H.U i hi
    W := fun i hi => by rw [eW' i hi]; exact H.W i hi
    D := fun i hi => by rw [eU' i hi, eW' i hi]; exact H.D i hi
    N := fun i hi => by rw [eU' i (by omega), eU' (i+1) (by omega)]; exact H.N i hi
    Ua := fun i hi => by
      interval_cases i
      · show (D.cas.V (E 0)).a = _; rw [D.cas.hE, ← x0]; exact h0.E
      exacts [h0.P.trans x0, h0.P'.trans x0, h0.C.trans x0, h0.C'.trans x0, h0.A''.trans x0]
    gU := fun j => by
      rcases Nat.mod_two_eq_zero_or_one j with h | h
      · have e : Lf (j+6) = A' 0 (j/2) := by simp [Lf, h]
        rw [e]; refine (R.eA' _).trans ?_
        unfold eA'; rw [cutA _ _ (Pz1 _).1, z1, up_ring' b0.ne']
        have : (j:ℝ) = 2*((j/2:ℕ):ℝ) := by exact_mod_cast (by omega : j = 2*(j/2))
        unfold ρr; congr 1
        · norm_num
        · rw [this]; push_cast; ring
      · have e : Lf (j+6) = B' 0 (j/2+1) := by simp [Lf, h]
        rw [e]; refine (R.eB' _).trans ?_
        unfold eB'; rw [cutB _ _ (Pz1 _).2, z1, up_ring' b0.ne']
        have : (j:ℝ) = 2*((j/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : j = 2*(j/2)+1)
        unfold ρr; congr 1
        · norm_num
        · rw [this]; push_cast; ring
    gW := ⟨_, by have := H.W 6 le_rfl; simp only [eW, qB, up, ring, z1] at this; exact this, gB⟩
    gQ := fun n => by
      refine (R.A 0 n).trans ?_
      unfold qA; rw [zero_add, z1, up_ring' b0.ne']; congr 1
      · unfold ρr rm rv; ring
      · ring
      · ring
    q1 := by
      show NN _ _ (S₀.V (P 1)) (lp _ (S₀.V (P 0)) (S₀.V (C 1))) = 0
      exact NN_lp0' (sy (P01 S₀)) (S₀.PC 1) (S₀.PnC 0) }
end Crumple.Casc
