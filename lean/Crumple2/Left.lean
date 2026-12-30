import Crumple2.Vert
/-! # The cascade with row `0` replaced by left end points on its creases (they will lie on the boundary of the hole) -/
open Real Set Filter Topology
noncomputable section
namespace Crumple.Casc

/-- point on the segment -/
def lp (s : ℝ) (u w : L5) : L5 :=
  ⟨(1-s)*u.a + s*w.a, (1-s)*u.b + s*w.b, (1-s)*u.X + s*w.X, (1-s)*u.Y + s*w.Y, (1-s)*u.Z + s*w.Z⟩
lemma NN_lp (μ ν s : ℝ) (u w v : L5) : NN μ ν (lp s u w) v = (1-s) * NN μ ν u v + s * NN μ ν w v - s*(1-s) * NN μ ν u w := by
  unfold NN lp; ring
lemma NN_symm (μ ν : ℝ) (u w : L5) : NN μ ν u w = NN μ ν w u := by unfold NN; ring
lemma NN_self (μ ν : ℝ) (u : L5) : NN μ ν u u = 0 := by unfold NN; ring
lemma NN_lp0 {μ ν s : ℝ} {u w v : L5} (h1 : NN μ ν u v = 0) (h2 : NN μ ν w v = 0) (h3 : NN μ ν u w = 0) : NN μ ν (lp s u w) v = 0 := by
  rw [NN_lp, h1, h2, h3]; ring
lemma NN_lp0' {μ ν s : ℝ} {u w v : L5} (h1 : NN μ ν v u = 0) (h2 : NN μ ν v w = 0) (h3 : NN μ ν u w = 0) : NN μ ν v (lp s u w) = 0 := by
  rw [NN_symm] at h1 h2 ⊢; exact NN_lp0 h1 h2 h3
lemma ar_lp1 (s : ℝ) (u w v v' : L5) : ar (lp s u w) v v' = (1-s) * ar u v v' + s * ar w v v' := by unfold ar lp; ring
lemma ar_lp3 (s : ℝ) (u w v v' : L5) : ar v v' (lp s u w) = (1-s) * ar v v' u + s * ar v v' w := by unfold ar lp; ring
lemma ar_12 (v v' : L5) : ar v v v' = 0 := by unfold ar; ring
lemma ar_13 (v v' : L5) : ar v v' v = 0 := by unfold ar; ring
lemma ar_23 (v v' : L5) : ar v v' v' = 0 := by unfold ar; ring
lemma lp_pl (s a b a' b' : ℝ) : lp s (pl a b) (pl a' b') = pl ((1-s)*a + s*a') ((1-s)*b + s*b') := by unfold lp pl; simp

/-- left ends of the creases which start at `C j`, `A' j 0` for `j ≥ 1` and are separate for `j = 0` -/
def lc : ℕ → Vt
  | 0 => .C'
  | j+1 => .C (j+1)
def la : ℕ → Vt
  | 0 => .A''
  | j+1 => .A' (j+1) 0

/-- a cascade: rows `j ≥ 1` complete, row `0` only left end points -/
structure Cas (b ν : ℝ) where
  V : Vt → L5
  xC : ℕ → ℝ
  xP : ℕ → ℝ
  xA : ℕ → ℝ
  xA' : ℕ → ℝ
  xB : ℕ → ℝ
  xB' : ℕ → ℝ
  xF : ℕ → ℝ
  xF' : ∀ j, xF (j+1) = xA' (j+1)
  wF : ∀ j, xF j ≤ xA' j
  wE : ∀ j, xA j ≤ xF j
  o1 : ∀ j, xC (j+1) < xB (j+1)
  o2 : ∀ j, xB (j+1) < xB' (j+1)
  o3 : ∀ j, xB' (j+1) < xP (j+1)
  o4 : ∀ j, xP (j+1) < xA (j+1)
  o5 : ∀ j, xA (j+1) < xA' (j+1)
  o6 : ∀ j, xA' j < xC (j+1)
  wC : ∀ j, xC j ≤ xA' j
  wP : ∀ j, xP j ≤ xA' j
  wA : ∀ j, xA j ≤ xA' j
  wP' : (V .P').a ≤ xA' 0
  wc2 : ∀ j, (V (lc j)).a ≤ xA' j
  wa2 : ∀ j, (V (la j)).a ≤ xA' j
  aC : ∀ j, (V (.C j)).a = xC j
  aP : ∀ j, (V (.P j)).a = xP j
  aA : ∀ j i, (V (.A (j+1) i)).a = xA (j+1)
  aA' : ∀ j i, (V (.A' (j+1) i)).a = xA' (j+1)
  aB : ∀ j i, (V (.B (j+1) i)).a = xB (j+1)
  aB' : ∀ j i, (V (.B' (j+1) i)).a = xB' (j+1)
  wA' : ∀ i, (V (.A' 0 i)).a ≤ xA' 0
  wB' : ∀ i, (V (.B' 0 i)).a ≤ xA' 0
  bA : ∀ j i, (V (.A (j+1) i)).b = (2*i+1)/2^(j+1)
  bA' : ∀ j i, (V (.A' j i)).b = (2*i+1)/2^j
  bB : ∀ j i, (V (.B (j+1) i)).b = (2*i)/2^(j+1)
  bB' : ∀ j i, (V (.B' j i)).b = (2*i)/2^j
  hE : ∀ j, V (.E j) = pl (xA j) (-2/2^j)
  hF : ∀ j, V (.F j) = pl (xF j) (-3)
  hP : ∀ j, ∃ y, V (.P j) = pl (xP j) y ∧ -2/2^j < y ∧ y < 0
  tE : ∀ j, 0 < ar (V (.E j)) (V (.P (j+1))) (V (.P j))
  t1 : ∀ j, 0 < ar (V (.P j)) (V (.P (j+1))) (V (.C (j+1)))
  t2 : ∀ j, 0 < ar (V (.P (j+1))) (V (.C (j+1+1))) (V (.C (j+1)))
  t2a : 0 < ar (V (.P 0)) (V (.C 1)) (V .P')
  t2b : 0 < ar (V .P') (V (.C 1)) (V (.C 0))
  t3 : ∀ j, 0 < ar (V (.C j)) (V (.C (j+1))) (V (.A (j+1) 0))
  t3' : ∀ j, 0 < ar (V (.C (j+1))) (V (.A (j+1) 0)) (V (lc j))
  t4 : ∀ j, 0 < ar (V (lc j)) (V (.A (j+1) 0)) (V (la j))
  t6 : ∀ j, 0 < ar (V (la j)) (V (.A (j+1) 0)) (V (.B (j+1) 1))
  t3a : 0 < ar (V (.C 0)) (V (.C 1)) (V .C')
  t6a : 0 < ar (V .A'') (V (.B 1 1)) (V (.A' 0 0))
  t5 : ∀ j, 0 < ar (V (.C (j+1))) (V (.A' (j+1) 0)) (V (.A (j+1) 0))
  CA : ∀ j, NN (b^2) ν (V (.C (j+1))) (V (.A (j+1) 0)) = 0
  CA' : ∀ j, NN (b^2) ν (V (.C (j+1))) (V (.A' (j+1) 0)) = 0
  c2C : ∀ j, NN (b^2) ν (V (lc j)) (V (.C (j+1))) = 0
  c2A : ∀ j, NN (b^2) ν (V (lc j)) (V (.A (j+1) 0)) = 0
  c2a2 : ∀ j, NN (b^2) ν (V (lc j)) (V (la j)) = 0
  a2A : ∀ j, NN (b^2) ν (V (la j)) (V (.A (j+1) 0)) = 0
  a2B : ∀ j, NN (b^2) ν (V (la j)) (V (.B (j+1) 1)) = 0
  CC' : NN (b^2) ν (V (.C 0)) (V .C') = 0
  A''A' : NN (b^2) ν (V .A'') (V (.A' 0 0)) = 0
  CnA : ∀ j, NN (b^2) ν (V (.C j)) (V (.A (j+1) 0)) = 0
  CnC : ∀ j, NN (b^2) ν (V (.C j)) (V (.C (j+1))) = 0
  PC : ∀ j, NN (b^2) ν (V (.P (j+1))) (V (.C (j+1))) = 0
  PnC : ∀ j, NN (b^2) ν (V (.P j)) (V (.C (j+1))) = 0
  PP' : NN (b^2) ν (V (.P 0)) (V .P') = 0
  P'C1 : NN (b^2) ν (V .P') (V (.C 1)) = 0
  P'C0 : NN (b^2) ν (V .P') (V (.C 0)) = 0
  AB0 : ∀ j i, NN (b^2) ν (V (.A (j+1) i)) (V (.B (j+1) i)) = 0
  AB1 : ∀ j i, NN (b^2) ν (V (.A (j+1) i)) (V (.B (j+1) (i+1))) = 0
  AB'0 : ∀ j i, NN (b^2) ν (V (.A (j+1) i)) (V (.B' (j+1) i)) = 0
  AB'1 : ∀ j i, NN (b^2) ν (V (.A (j+1) i)) (V (.B' (j+1) (i+1))) = 0
  A'B'0 : ∀ j i, NN (b^2) ν (V (.A' j i)) (V (.B' j i)) = 0
  A'B'1 : ∀ j i, NN (b^2) ν (V (.A' j i)) (V (.B' j (i+1))) = 0
  BB' : ∀ j i, NN (b^2) ν (V (.B (j+1) i)) (V (.B' (j+1) i)) = 0
  AA' : ∀ j i, NN (b^2) ν (V (.A (j+1) i)) (V (.A' (j+1) i)) = 0
  A'B : ∀ j i, NN (b^2) ν (V (.A' j i)) (V (.B (j+1) (2*i+1))) = 0
  B'B : ∀ j i, NN (b^2) ν (V (.B' j i)) (V (.B (j+1) (2*i))) = 0
  A'A1 : ∀ j i, NN (b^2) ν (V (.A' j i)) (V (.A (j+1) (2*i+1))) = 0
  A'A0 : ∀ j i, NN (b^2) ν (V (.A' j i)) (V (.A (j+1) (2*i))) = 0
  B'A1 : ∀ j i, NN (b^2) ν (V (.B' j i)) (V (.A (j+1) (2*i))) = 0
  B'A0 : ∀ j i, NN (b^2) ν (V (.B' j (i+1))) (V (.A (j+1) (2*i+1))) = 0

lemma sy {μ ν : ℝ} {u w : L5} (h : NN μ ν u w = 0) : NN μ ν w u = 0 := by rw [NN_symm]; exact h
lemma ar_rot (P Q R : L5) : ar P Q R = ar Q R P := by unfold ar; ring
lemma P01 {b ν : ℝ} (S : Cas0 b ν) : NN (b^2) ν (S.V (.P 0)) (S.V (.P 1)) = 0 := by
  obtain ⟨y, h, -⟩ := S.hP 0; obtain ⟨y', h', -⟩ := S.hP 1; rw [h, h', pl_pl]
lemma Cas0.t6 {b ν : ℝ} (S : Cas0 b ν) (j : ℕ) : 0 < ar (S.V (.A' j 0)) (S.V (.A (j+1) 0)) (S.V (.B (j+1) 1)) := by
  have h : S.xA' j < S.xB (j+1) := (S.o6 j).trans (S.o1 _)
  have e : ar (S.V (.A' j 0)) (S.V (.A (j+1) 0)) (S.V (.B (j+1) 1)) = (S.xB (j+1) - S.xA' j) * (1/2^(j+1)) := by
    unfold ar; rw [S.aA', S.aA, S.aB, S.bA', S.bA, S.bB, pow_succ]; push_cast; field_simp; ring
  rw [e]; exact mul_pos (sub_pos.2 h) (by positivity)

/-- positions of the left end points on their creases (parameters in `[0,1)`) -/
structure LD {b ν : ℝ} (S : Cas0 b ν) where
  sA' : ℕ → ℝ
  sB' : ℕ → ℝ
  sC : ℝ
  sP : ℝ
  sP' : ℝ
  sC' : ℝ
  sA'' : ℝ
  /-- abscissa of the two plate points -/
  e : ℝ
  /-- right of all left end points -/
  xv : ℝ
  hC : sC < 1
  hC' : 0 < sC' ∧ sC' < 1
  hA'' : 0 < sA'' ∧ sA'' < 1
  hA' : sA' 0 < 1
  hP : 0 < sP ∧ sP < 1
  hP' : sP' < 1
  v1 : xv < S.xC 1
  v2 : e ≤ xv
  v3 : (lp sC (S.V (.C 0)) (S.V (.C 1))).a ≤ xv
  v4 : (lp sP (S.V (.P 0)) (S.V (.P 1))).a ≤ xv
  v5 : (lp sP' (S.V (.P 0)) (S.V (.C 1))).a ≤ xv
  v6 : ∀ i, (lp (sA' i) (S.V (.A' 0 i)) (S.V (.B 1 (2*i+1)))).a ≤ xv
  v7 : ∀ i, (lp (sB' i) (S.V (.B' 0 i)) (S.V (.B 1 (2*i)))).a ≤ xv
  g1 : 0 < ar (pl e (-2)) (S.V (.P 1)) (lp sP (S.V (.P 0)) (S.V (.P 1)))
  v8 : (lp sC' (S.V (.C 0)) (S.V (.A 1 0))).a ≤ xv
  v9 : (lp sA'' (S.V (.A' 0 0)) (S.V (.A 1 0))).a ≤ xv

namespace LD
variable {b ν : ℝ} {S : Cas0 b ν} (D : LD S)
/-- new vertices: rows `≥ 1` unchanged -/
def V : Vt → L5
  | .F 0 => pl D.e (-3)
  | .E 0 => pl D.e (-2)
  | .F (j+1) => pl (S.xA' (j+1)) (-3)
  | .E (j+1) => pl (S.xA (j+1)) (-2/2^(j+1))
  | .P' => lp D.sP' (S.V (.P 0)) (S.V (.C 1))
  | .C' => lp D.sC' (S.V (.C 0)) (S.V (.A 1 0))
  | .A'' => lp D.sA'' (S.V (.A' 0 0)) (S.V (.A 1 0))
  | .P 0 => lp D.sP (S.V (.P 0)) (S.V (.P 1))
  | .C 0 => lp D.sC (S.V (.C 0)) (S.V (.C 1))
  | .A' 0 i => lp (D.sA' i) (S.V (.A' 0 i)) (S.V (.B 1 (2*i+1)))
  | .B' 0 i => lp (D.sB' i) (S.V (.B' 0 i)) (S.V (.B 1 (2*i)))
  | v => S.V v
/-- replace the value at `0` -/
def z0 (x : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | j+1 => f (j+1)

def cas : Cas b ν where
  V := D.V
  xC := z0 (lp D.sC (S.V (.C 0)) (S.V (.C 1))).a S.xC
  xP := z0 (lp D.sP (S.V (.P 0)) (S.V (.P 1))).a S.xP
  xA := z0 D.e S.xA
  xA' := z0 D.xv S.xA'
  xB := S.xB
  xB' := S.xB'
  xF := z0 D.e S.xA'
  xF' := fun _ => rfl
  wF := fun j => by rcases j with _ | j; exacts [D.v2, le_rfl]
  wE := fun j => by rcases j with _ | j; exacts [le_rfl, (S.o5 _).le]
  o1 := fun j => S.o1 _
  o2 := fun j => S.o2 _
  o3 := fun j => S.o3 _
  o4 := fun j => S.o4 _
  o5 := fun j => S.o5 _
  o6 := fun j => by rcases j with _ | j; exacts [D.v1, S.o6 _]
  wC := fun j => by rcases j with _ | j; exacts [D.v3, ((S.o1 _).trans ((S.o2 _).trans ((S.o3 _).trans ((S.o4 _).trans (S.o5 _))))).le]
  wP := fun j => by rcases j with _ | j; exacts [D.v4, ((S.o4 _).trans (S.o5 _)).le]
  wA := fun j => by rcases j with _ | j; exacts [D.v2, (S.o5 _).le]
  wP' := D.v5
  wc2 := fun j => by
    rcases j with _ | j
    · exact D.v8
    · show (S.V (.C (j+1))).a ≤ S.xA' (j+1)
      rw [S.aC]; exact ((S.o1 _).trans ((S.o2 _).trans ((S.o3 _).trans ((S.o4 _).trans (S.o5 _))))).le
  wa2 := fun j => by rcases j with _ | j; exacts [D.v9, (S.aA' _ _).le]
  aC := fun j => by rcases j with _ | j; exacts [rfl, S.aC _]
  aP := fun j => by rcases j with _ | j; exacts [rfl, S.aP _]
  aA := fun j => S.aA _
  aA' := fun j => S.aA' _
  aB := fun j => S.aB _
  aB' := fun j => S.aB' _
  wA' := D.v6
  wB' := D.v7
  bA := fun j => S.bA _
  bA' := fun j i => by
    rcases j with _ | j
    · show (1 - D.sA' i) * (S.V (.A' 0 i)).b + D.sA' i * (S.V (.B 1 (2*i+1))).b = _
      rw [S.bA', S.bB]; push_cast; ring
    · exact S.bA' _ _
  bB := fun j => S.bB _
  bB' := fun j i => by
    rcases j with _ | j
    · show (1 - D.sB' i) * (S.V (.B' 0 i)).b + D.sB' i * (S.V (.B 1 (2*i))).b = _
      rw [S.bB', S.bB]; push_cast; ring
    · exact S.bB' _ _
  hE := fun j => by rcases j with _ | j <;> simp [V, z0]
  hF := fun j => by rcases j with _ | j <;> rfl
  hP := fun j => by
    rcases j with _ | j
    · obtain ⟨y, h, h1, h2⟩ := S.hP 0
      obtain ⟨y', h', h1', h2'⟩ := S.hP 1
      refine ⟨(1 - D.sP) * y + D.sP * y', ?_, ?_, ?_⟩
      · show lp _ _ _ = pl (lp _ _ _).a _
        rw [h, h', lp_pl]; rfl
      · have a := D.hP.1; have b := D.hP.2
        have := mul_pos (sub_pos.2 b) (sub_pos.2 h1); have := mul_pos a (sub_pos.2 h1')
        norm_num at *; nlinarith
      · have a := D.hP.1; have b := D.hP.2
        have := mul_pos (sub_pos.2 b) (neg_pos.2 h2); have := mul_pos a (neg_pos.2 h2')
        nlinarith
    · exact S.hP _
  tE := fun j => by
    rcases j with _ | j
    · exact D.g1
    · obtain ⟨y, h, h1, -⟩ := S.hP (j+1)
      obtain ⟨y', h', h1', -⟩ := S.hP (j+1+1)
      show 0 < ar (pl (S.xA (j+1)) (-2/2^(j+1))) (S.V (.P (j+1+1))) (S.V (.P (j+1)))
      have o : S.xA (j+1) < S.xP (j+1+1) := (S.o5 _).trans ((S.o6 _).trans ((S.o1 _).trans ((S.o2 _).trans (S.o3 _))))
      have e : (-2:ℝ)/2^(j+1) ≤ -2/2^(j+1+1) := by
        rw [neg_div, neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      rw [h, h']; unfold ar pl; simp only
      have h1 := mul_pos (sub_pos.2 o) (sub_pos.2 h1)
      have h2 := mul_pos (sub_pos.2 (S.o4 (j+1))) (sub_pos.2 (e.trans_lt h1'))
      linarith
  t1 := fun j => by
    rcases j with _ | j
    · show 0 < ar (lp _ _ _) (S.V (.P 1)) (S.V (.C 1))
      rw [ar_lp1, ar_12]; have := mul_pos (sub_pos.2 D.hP.2) (S.t1 0); simpa using this
    · exact S.t1 _
  t2 := fun j => S.t2 _
  t2a := by
    show 0 < ar (lp _ _ _) (S.V (.C 1)) (lp _ _ _)
    rw [ar_lp3, ar_23, ar_lp1, ar_13]
    have := mul_pos (mul_pos (sub_pos.2 D.hP') D.hP.1) (S.t1 0)
    have e : ar (S.V (.P 1)) (S.V (.C 1)) (S.V (.P 0)) = ar (S.V (.P 0)) (S.V (.P 1)) (S.V (.C 1)) := by unfold ar; ring
    rw [e]; simp only [mul_zero, add_zero, zero_add]; convert this using 1; ring
  t2b := by
    show 0 < ar (lp _ _ _) (S.V (.C 1)) (lp _ _ _)
    rw [ar_lp3, ar_23, ar_lp1, ar_12]
    have := mul_pos (mul_pos (sub_pos.2 D.hC) (sub_pos.2 D.hP')) (S.t2 0)
    simp only [mul_zero, add_zero]; convert this using 1; ring
  t3 := fun j => by
    rcases j with _ | j
    · show 0 < ar (lp _ _ _) (S.V (.C 1)) (S.V (.A 1 0))
      rw [ar_lp1, ar_12]; have := mul_pos (sub_pos.2 D.hC) (S.t3 0); simpa using this
    · exact S.t3 _
  t3' := fun j => by
    rcases j with _ | j
    · show 0 < ar (S.V (.C 1)) (S.V (.A 1 0)) (lp _ _ _)
      rw [ar_lp3, ar_23]; have := mul_pos (sub_pos.2 D.hC'.2) (S.t3 0)
      rw [ar_rot] at this; simpa using this
    · show 0 < ar (S.V (.C (j+1+1))) (S.V (.A (j+1+1) 0)) (S.V (.C (j+1)))
      rw [← ar_rot]; exact S.t3 _
  t4 := fun j => by
    rcases j with _ | j
    · show 0 < ar (lp _ _ _) (S.V (.A 1 0)) (lp _ _ _)
      rw [ar_lp3, ar_23, ar_lp1, ar_12]
      have := mul_pos (mul_pos (sub_pos.2 D.hA''.2) (sub_pos.2 D.hC'.2)) (S.t4 0)
      simp only [mul_zero, add_zero]; convert this using 1; ring
    · exact S.t4 _
  t6 := fun j => by
    rcases j with _ | j
    · show 0 < ar (lp _ _ _) (S.V (.A 1 0)) (S.V (.B 1 1))
      rw [ar_lp1, ar_12]; have := mul_pos (sub_pos.2 D.hA''.2) (S.t6 0); simpa using this
    · exact S.t6 _
  t3a := by
    show 0 < ar (lp _ _ _) (S.V (.C 1)) (lp _ _ _)
    rw [ar_lp3, ar_lp1, ar_lp1, ar_13, ar_12, ar_12]
    have := mul_pos (mul_pos (sub_pos.2 D.hC) D.hC'.1) (S.t3 0)
    simp only [mul_zero, add_zero, zero_add]; convert this using 1; ring
  t6a := by
    show 0 < ar (lp _ _ _) (S.V (.B 1 1)) (lp _ _ _)
    rw [ar_lp3, ar_23, ar_lp1, ar_13]
    have := mul_pos (mul_pos (sub_pos.2 D.hA') D.hA''.1) (S.t6 0)
    rw [ar_rot] at this
    simp only [mul_zero, add_zero, zero_add]; convert this using 1; ring
  t5 := fun j => S.t5 _
  CA := fun j => S.CA _
  CA' := fun j => S.CA' _
  c2C := fun j => by rcases j with _ | j; exacts [NN_lp0 (S.CnC 0) (sy (S.CA 1)) (S.CnA 0), S.CnC _]
  c2A := fun j => by rcases j with _ | j; exacts [NN_lp0 (S.CnA 0) (NN_self _ _ _) (S.CnA 0), S.CnA _]
  c2a2 := fun j => by
    rcases j with _ | j
    · exact NN_lp0 (NN_lp0' (S.CA' 0) (S.CnA 0) (S.A'A0 0 0)) (NN_lp0' (sy (S.A'A0 0 0)) (NN_self _ _ _) (S.A'A0 0 0)) (S.CnA 0)
    · exact S.CA' _
  a2A := fun j => by rcases j with _ | j; exacts [NN_lp0 (S.A'A0 0 0) (NN_self _ _ _) (S.A'A0 0 0), S.A'A0 _ 0]
  a2B := fun j => by rcases j with _ | j; exacts [NN_lp0 (S.A'B 0 0) (S.AB1 _ 0) (S.A'A0 0 0), S.A'B _ 0]
  CC' := NN_lp0 (NN_lp0' (NN_self _ _ _) (S.CnA 0) (S.CnA 0)) (NN_lp0' (sy (S.CnC 0)) (S.CA 1) (S.CnA 0)) (S.CnC 0)
  A''A' := NN_lp0 (NN_lp0' (NN_self _ _ _) (S.A'B 0 0) (S.A'B 0 0)) (NN_lp0' (sy (S.A'A0 0 0)) (S.AB1 _ 0) (S.A'B 0 0)) (S.A'A0 0 0)
  CnA := fun j => by rcases j with _ | j; exacts [NN_lp0 (S.CnA 0) (S.CA 1) (S.CnC 0), S.CnA _]
  CnC := fun j => by rcases j with _ | j; exacts [NN_lp0 (S.CnC 0) (NN_self _ _ _) (S.CnC 0), S.CnC _]
  PC := fun j => S.PC _
  PnC := fun j => by rcases j with _ | j; exacts [NN_lp0 (S.PnC 0) (S.PC 1) (P01 S), S.PnC _]
  PP' := NN_lp0 (NN_lp0' (NN_self _ _ _) (S.PnC 0) (S.PnC 0)) (NN_lp0' (sy (P01 S)) (S.PC 1) (S.PnC 0)) (P01 S)
  P'C1 := NN_lp0 (S.PnC 0) (NN_self _ _ _) (S.PnC 0)
  P'C0 := NN_lp0 (NN_lp0' (S.PC 0) (S.PnC 0) (S.CnC 0)) (NN_lp0' (by rw [NN_symm]; exact S.CnC 0) (NN_self _ _ _) (S.CnC 0)) (S.PnC 0)
  AB0 := fun j => S.AB0 _
  AB1 := fun j => S.AB1 _
  AB'0 := fun j => S.AB'0 _
  AB'1 := fun j => S.AB'1 _
  A'B'0 := fun j i => by
    rcases j with _ | j
    · exact NN_lp0 (NN_lp0' (S.A'B'0 0 i) (S.A'Ba 0 i) (S.B'B 0 i)) (NN_lp0' (sy (S.B'Ba 0 i)) (sy (S.BB 0 (2*i))) (S.B'B 0 i)) (S.A'B 0 i)
    · exact S.A'B'0 _ _
  A'B'1 := fun j i => by
    rcases j with _ | j
    · exact NN_lp0 (NN_lp0' (S.A'B'1 0 i) (S.A'Bb 0 i) (S.B'B 0 (i+1))) (NN_lp0' (sy (S.B'Bb 0 i)) (S.BB 0 (2*i+1)) (S.B'B 0 (i+1))) (S.A'B 0 i)
    · exact S.A'B'1 _ _
  BB' := fun j => S.BB' _
  AA' := fun j => S.AA' _
  A'B := fun j i => by rcases j with _ | j; exacts [NN_lp0 (S.A'B 0 i) (NN_self _ _ _) (S.A'B 0 i), S.A'B _ _]
  B'B := fun j i => by rcases j with _ | j; exacts [NN_lp0 (S.B'B 0 i) (NN_self _ _ _) (S.B'B 0 i), S.B'B _ _]
  A'A1 := fun j i => by
    rcases j with _ | j
    · exact NN_lp0 (S.A'A1 0 i) (by rw [NN_symm]; exact S.AB0 _ _) (S.A'B 0 i)
    · exact S.A'A1 _ _
  A'A0 := fun j i => by
    rcases j with _ | j
    · exact NN_lp0 (S.A'A0 0 i) (by rw [NN_symm]; exact S.AB1 _ _) (S.A'B 0 i)
    · exact S.A'A0 _ _
  B'A1 := fun j i => by
    rcases j with _ | j
    · exact NN_lp0 (S.B'A1 0 i) (by rw [NN_symm]; exact S.AB0 _ _) (S.B'B 0 i)
    · exact S.B'A1 _ _
  B'A0 := fun j i => by
    rcases j with _ | j
    · exact NN_lp0 (S.B'A0 0 i) (by rw [NN_symm]; exact S.AB1 _ (2*i+1)) (S.B'B 0 (i+1))
    · exact S.B'A0 _ _
end LD
end Crumple.Casc
