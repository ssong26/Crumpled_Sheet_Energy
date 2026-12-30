import Crumple2.Seq
/-! # Named vertices of the cascade (all strips) -/
open Real Set Filter Topology
noncomputable section
namespace Crumple.Casc

instance : Zero L5 := ⟨⟨0,0,0,0,0⟩⟩

inductive Vt
  | F (j : ℕ) | E (j : ℕ) | P' | C' | A'' | P (j : ℕ) | C (j : ℕ) | A (j i : ℕ) | A' (j i : ℕ) | B (j i : ℕ) | B' (j i : ℕ)
  deriving DecidableEq

section gen
variable {b : ℝ} (hb : b ≠ 0) (ν : ℝ) {e : ℝ} (he : e = 1 ∨ e = -1)
include he
omit hb in
lemma cos_e (f b : ℝ) : cos (f - (f + e * b)) = cos b := by
  have : f - (f + e * b) = -(e * b) := by ring
  rw [this, cos_neg]; rcases he with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, cos_neg]
omit hb in
lemma sq_e : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
include hb
lemma g1 (h1 : sin b ≠ 0) (f a y X a' : ℝ) :
    NN (b^2) ν (ring b (rm b) f a y X) (ring b (rv b) (f + e * b) a' (y + e) X) = 0 := by
  have c := ch1 h1
  have e2 := sq_e he
  rw [show cos (b - 2*b) = cos b by rw [← cos_neg]; congr 1; ring] at c
  rw [NN_ring hb, cos_e he, c]; ring_nf; rw [e2]; ring
lemma g2 (h2 : sin (b/2) ≠ 0) (f a y X a' : ℝ) :
    NN (b^2) ν (ring b (rv (b/2)) f a y X) (ring b (rv (b/2)) (f + e * b) a' (y + e) X) = 0 := by
  have c := ch2 h2
  have e2 := sq_e he
  rw [show cos (b - 2*b) = cos b by rw [← cos_neg]; congr 1; ring] at c
  rw [NN_ring hb, cos_e he, c]; ring_nf; rw [e2]; ring
lemma g3 (h2 : sin (b/2) ≠ 0) (f a y X a' : ℝ) :
    NN (b^2) ν (ring b (rv (b/2)) f a y X) (ring b (rm (b/2)) (f + e * (b/2)) a' (y + e/2) X) = 0 := by
  have c := ch3 h2
  have e2 := sq_e he
  rw [show cos (b - b/2) = cos (b/2) by congr 1; ring] at c
  rw [NN_ring hb, cos_e he, c]; ring_nf; rw [e2]; ring
lemma g4 (f y : ℝ) :
    NN (b^2) ν (ring b (rm b) f 0 y (40/37)) (ring b (rv (b/2)) (f + e * b) (aB' b ν) (y + e) (3/37)) = 0 := by
  have e2 := sq_e he
  rw [NN_ring hb, cos_e he]
  have : (rm b ^ 2 + rv (b/2) ^ 2 - 2 * rm b * rv (b/2) * cos b - b ^ 2 * (y - (y+e))^2) / b ^ 4 = q1 b := by
    unfold q1
    rw [show cos (b - 2*b) = cos b by rw [← cos_neg]; congr 1; ring, show (y - (y+e))^2 = 1 by rw [← e2]; ring]; ring
  rw [this]; unfold aB'; ring
end gen
lemma g5 {b : ℝ} (hb : b ≠ 0) (ν r f a a' y X : ℝ) : NN (b^2) ν (ring b r f a y X) (ring b r f a' y X) = 0 := by
  rw [NN_ring hb, sub_self f, cos_zero]; ring

/-- abscissa of `A'` -/
def aA' (b ν : ℝ) : ℝ := 9/128 + ((ν + b^2 * (hh1 b - hh2 b)^2 + (ww1 b - ww2 b)^2) / 2 - 9/128)

lemma NN_rot {b : ℝ} (hb : b ≠ 0) (ν r r' f f' a a' y y' X X' : ℝ) :
    NN (b^2) ν (ring b r f a y X) (ring b r' f a' y X') = NN (b^2) ν (ring b r f' a y' X) (ring b r' f' a' y' X') := by
  rw [NN_ring hb, NN_ring hb, sub_self, sub_self, sub_self, sub_self]

/-- vertices in the coordinates of row `j`, `b` the half angle of the row -/
def rA (b : ℝ) (i : ℕ) : L5 := ring b (rm b) ((2*i+1) * b) 0 (2*i+1) (40/37)
def rA' (b ν : ℝ) (i : ℕ) : L5 := ring b (rv (b/2)) ((2*i+1) * b) (aA' b ν) (2*i+1) (3/37)
def rB (b ν : ℝ) (i : ℕ) : L5 := ring b (rv b) ((2*i) * b) (aB b ν) (2*i) (40/37)
def rB' (b ν : ℝ) (i : ℕ) : L5 := ring b (rv (b/2)) ((2*i) * b) (aB' b ν) (2*i) (3/37)

section
variable {b : ℝ} (hb : b ≠ 0) (h1 : sin b ≠ 0) (h2 : sin (b/2) ≠ 0) (ν : ℝ) (i : ℕ)
include hb
lemma ring_congr {b r f f' a a' y y' X X' : ℝ} (e1 : f = f') (e2 : a = a') (e3 : y = y') (e4 : X = X') :
    ring b r f a y X = ring b r f' a' y' X' := by rw [e1, e2, e3, e4]
lemma up_rA : up (rA (b/2) i) = ring b (rm (b/2)) ((2*i+1) * (b/2)) (23/64) ((2*i+1)/2) (3/37) := by
  unfold rA; rw [up_ring hb]; exact ring_congr hb rfl (by ring) rfl (by ring)
lemma up_rB : up (rB (b/2) (9/100*ν) i) = ring b (rv (b/2)) (i * b) (23/64 + 5/6 * aB (b/2) (9/100*ν)) i (3/37) := by
  unfold rB; rw [up_ring hb]; exact ring_congr hb (by ring) rfl (by ring) (by ring)
include h1 in
lemma e_AB0 : NN (b^2) ν (rA b i) (rB b ν i) = 0 := by
  have := g1 hb ν (e := -1) (Or.inr rfl) h1 ((2*i+1) * b) 0 (2*i+1) (40/37) (aB b ν)
  unfold rA rB; refine Eq.trans ?_ this; congr 1; exact ring_congr hb (by ring) rfl (by ring) rfl
include h1 in
lemma e_AB1 : NN (b^2) ν (rA b i) (rB b ν (i+1)) = 0 := by
  have := g1 hb ν (e := 1) (Or.inl rfl) h1 ((2*i+1) * b) 0 (2*i+1) (40/37) (aB b ν)
  unfold rA rB; refine Eq.trans ?_ this; congr 1; exact ring_congr hb (by push_cast; ring) rfl (by push_cast; ring) rfl
lemma e_AB'0 : NN (b^2) ν (rA b i) (rB' b ν i) = 0 := by
  have := g4 hb ν (e := -1) (Or.inr rfl) ((2*i+1) * b) (2*i+1)
  unfold rA rB'; refine Eq.trans ?_ this; congr 1; exact ring_congr hb (by ring) rfl (by ring) rfl
lemma e_AB'1 : NN (b^2) ν (rA b i) (rB' b ν (i+1)) = 0 := by
  have := g4 hb ν (e := 1) (Or.inl rfl) ((2*i+1) * b) (2*i+1)
  unfold rA rB'; refine Eq.trans ?_ this; congr 1; exact ring_congr hb (by push_cast; ring) rfl (by push_cast; ring) rfl
include h2 in
lemma e_A'B'0 : NN (b^2) ν (rA' b ν i) (rB' b ν i) = 0 := by
  have := g2 hb ν (e := -1) (Or.inr rfl) h2 ((2*i+1) * b) (aA' b ν) (2*i+1) (3/37) (aB' b ν)
  unfold rA' rB'; refine Eq.trans ?_ this; congr 1; exact ring_congr hb (by ring) rfl (by ring) rfl
include h2 in
lemma e_A'B'1 : NN (b^2) ν (rA' b ν i) (rB' b ν (i+1)) = 0 := by
  have := g2 hb ν (e := 1) (Or.inl rfl) h2 ((2*i+1) * b) (aA' b ν) (2*i+1) (3/37) (aB' b ν)
  unfold rA' rB'; refine Eq.trans ?_ this; congr 1; exact ring_congr hb (by push_cast; ring) rfl (by push_cast; ring) rfl
include h1 h2 in
lemma e_BB' : NN (b^2) ν (rB b ν i) (rB' b ν i) = 0 := by
  have := b_BB' (b := b) hb h1 h2 (ν := ν)
  unfold Bp Bp' at this; unfold rB rB'; refine Eq.trans ?_ this; exact NN_rot hb _ _ _ _ _ _ _ _ _ _ _
include h1 h2 in
lemma e_AA' : NN (b^2) ν (rA b i) (rA' b ν i) = 0 := by
  have := bulk_AA b ν
  rw [(A1_ring hb).resolve_right h1, A2_ring hb h2] at this
  unfold rA rA' aA'; refine Eq.trans ?_ this; exact NN_rot hb _ _ _ _ _ _ _ _ _ _ _
lemma e_A'B : NN (b^2) ν (rA' b ν i) (up (rB (b/2) (9/100*ν) (2*i+1))) = 0 := by
  rw [up_rB hb]; unfold rA'
  rw [ring_congr hb (show ((2*i+1 : ℕ):ℝ) * b = (2*i+1)*b by push_cast; ring) rfl (show ((2*i+1 : ℕ):ℝ) = 2*i+1 by push_cast; ring) rfl]
  exact g5 hb _ _ _ _ _ _ _
lemma e_B'B : NN (b^2) ν (rB' b ν i) (up (rB (b/2) (9/100*ν) (2*i))) = 0 := by
  rw [up_rB hb]; unfold rB'
  rw [ring_congr hb (show ((2*i : ℕ):ℝ) * b = (2*i)*b by push_cast; ring) rfl (show ((2*i : ℕ):ℝ) = 2*i by push_cast; ring) rfl]
  exact g5 hb _ _ _ _ _ _ _
include h2 in
lemma e_x (f y X a a' : ℝ) (k k' : ℕ) (h : k' = k + 1 ∨ k = k' + 1) :
    NN (b^2) ν (ring b (rv (b/2)) (k*b) a k X) (ring b (rv (b/2)) (k'*b) a' k' X) = 0 := by
  rcases h with rfl | rfl
  · refine Eq.trans ?_ (g2 hb ν (e := 1) (Or.inl rfl) h2 (k*b) a k X a')
    congr 1; exact ring_congr hb (by push_cast; ring) rfl (by push_cast; ring) rfl
  · refine Eq.trans ?_ (g2 hb ν (e := -1) (Or.inr rfl) h2 ((k'+1:ℕ)*b) a ((k'+1:ℕ)) X a')
    congr 1; exact ring_congr hb (by push_cast; ring) rfl (by push_cast; ring) rfl
include h2 in
lemma e_A'x (k : ℕ) (h : k = 2*i+1+1 ∨ 2*i+1 = k+1) : NN (b^2) ν (rA' b ν i) (up (rB (b/2) (9/100*ν) k)) = 0 := by
  rw [up_rB hb]; refine Eq.trans ?_ (e_x hb h2 ν 0 0 (3/37) (aA' b ν) (23/64 + 5/6 * aB (b/2) (9/100*ν)) (2*i+1) k h)
  unfold rA'; congr 1; exact ring_congr hb (by push_cast; ring) rfl (by push_cast; ring) rfl
include h2 in
lemma e_B'x (k : ℕ) (h : k = 2*i+1 ∨ 2*i = k+1) : NN (b^2) ν (rB' b ν i) (up (rB (b/2) (9/100*ν) k)) = 0 := by
  rw [up_rB hb]; refine Eq.trans ?_ (e_x hb h2 ν 0 0 (3/37) (aB' b ν) (23/64 + 5/6 * aB (b/2) (9/100*ν)) (2*i) k h)
  unfold rB'; congr 1; exact ring_congr hb (by push_cast; ring) rfl (by push_cast; ring) rfl
include h2 in
lemma e_BBx : NN (b^2) ν (up (rB (b/2) (9/100*ν) i)) (up (rB (b/2) (9/100*ν) (i+1))) = 0 := by
  rw [up_rB hb, up_rB hb]; exact e_x hb h2 ν 0 0 (3/37) _ _ i (i+1) (Or.inl rfl)
include h2
lemma e_A'A1 : NN (b^2) ν (rA' b ν i) (up (rA (b/2) (2*i+1))) = 0 := by
  have := g3 hb ν (e := 1) (Or.inl rfl) h2 ((2*i+1) * b) (aA' b ν) (2*i+1) (3/37) (23/64)
  rw [up_rA hb]; unfold rA'; refine Eq.trans ?_ this; congr 1; exact ring_congr hb (by push_cast; ring) rfl (by push_cast; ring) rfl
lemma e_A'A0 : NN (b^2) ν (rA' b ν i) (up (rA (b/2) (2*i))) = 0 := by
  have := g3 hb ν (e := -1) (Or.inr rfl) h2 ((2*i+1) * b) (aA' b ν) (2*i+1) (3/37) (23/64)
  rw [up_rA hb]; unfold rA'; refine Eq.trans ?_ this; congr 1; exact ring_congr hb (by push_cast; ring) rfl (by push_cast; ring) rfl
lemma e_B'A1 : NN (b^2) ν (rB' b ν i) (up (rA (b/2) (2*i))) = 0 := by
  have := g3 hb ν (e := 1) (Or.inl rfl) h2 ((2*i) * b) (aB' b ν) (2*i) (3/37) (23/64)
  rw [up_rA hb]; unfold rB'; refine Eq.trans ?_ this; congr 1; exact ring_congr hb (by push_cast; ring) rfl (by push_cast; ring) rfl
lemma e_B'A0 : NN (b^2) ν (rB' b ν (i+1)) (up (rA (b/2) (2*i+1))) = 0 := by
  have := g3 hb ν (e := -1) (Or.inr rfl) h2 ((2*((i+1:ℕ):ℝ)) * b) (aB' b ν) (2*((i+1:ℕ):ℝ)) (3/37) (23/64)
  rw [up_rA hb]; unfold rB'; refine Eq.trans ?_ this; congr 1; exact ring_congr hb (by push_cast; ring) rfl (by push_cast; ring) rfl
end
/-- `u` and `v` are at the same distance on paper and in space -/
structure Cas0 (b ν : ℝ) where
  V : Vt → L5
  xC : ℕ → ℝ
  xP : ℕ → ℝ
  xA : ℕ → ℝ
  xA' : ℕ → ℝ
  xB : ℕ → ℝ
  xB' : ℕ → ℝ
  o1 : ∀ j, xC j < xB j
  o2 : ∀ j, xB j < xB' j
  o3 : ∀ j, xB' j < xP j
  o4 : ∀ j, xP j < xA j
  o5 : ∀ j, xA j < xA' j
  o6 : ∀ j, xA' j < xC (j+1)
  aC : ∀ j, (V (.C j)).a = xC j
  aP : ∀ j, (V (.P j)).a = xP j
  aA : ∀ j i, (V (.A j i)).a = xA j
  aA' : ∀ j i, (V (.A' j i)).a = xA' j
  aB : ∀ j i, (V (.B j i)).a = xB j
  aB' : ∀ j i, (V (.B' j i)).a = xB' j
  bA : ∀ j i, (V (.A j i)).b = (2*i+1)/2^j
  bA' : ∀ j i, (V (.A' j i)).b = (2*i+1)/2^j
  bB : ∀ j i, (V (.B j i)).b = (2*i)/2^j
  bB' : ∀ j i, (V (.B' j i)).b = (2*i)/2^j
  hP : ∀ j, ∃ y, V (.P j) = pl (xP j) y ∧ -2/2^j < y ∧ y < 0
  t1 : ∀ j, 0 < ar (V (.P j)) (V (.P (j+1))) (V (.C (j+1)))
  t2 : ∀ j, 0 < ar (V (.P j)) (V (.C (j+1))) (V (.C j))
  t3 : ∀ j, 0 < ar (V (.C j)) (V (.C (j+1))) (V (.A (j+1) 0))
  t4 : ∀ j, 0 < ar (V (.C j)) (V (.A (j+1) 0)) (V (.A' j 0))
  t5 : ∀ j, 0 < ar (V (.C j)) (V (.A' j 0)) (V (.A j 0))
  CA : ∀ j, NN (b^2) ν (V (.C j)) (V (.A j 0)) = 0
  CA' : ∀ j, NN (b^2) ν (V (.C j)) (V (.A' j 0)) = 0
  CnA : ∀ j, NN (b^2) ν (V (.C j)) (V (.A (j+1) 0)) = 0
  CnC : ∀ j, NN (b^2) ν (V (.C j)) (V (.C (j+1))) = 0
  PC : ∀ j, NN (b^2) ν (V (.P j)) (V (.C j)) = 0
  PnC : ∀ j, NN (b^2) ν (V (.P j)) (V (.C (j+1))) = 0
  AB0 : ∀ j i, NN (b^2) ν (V (.A j i)) (V (.B j i)) = 0
  AB1 : ∀ j i, NN (b^2) ν (V (.A j i)) (V (.B j (i+1))) = 0
  AB'0 : ∀ j i, NN (b^2) ν (V (.A j i)) (V (.B' j i)) = 0
  AB'1 : ∀ j i, NN (b^2) ν (V (.A j i)) (V (.B' j (i+1))) = 0
  A'B'0 : ∀ j i, NN (b^2) ν (V (.A' j i)) (V (.B' j i)) = 0
  A'B'1 : ∀ j i, NN (b^2) ν (V (.A' j i)) (V (.B' j (i+1))) = 0
  BB' : ∀ j i, NN (b^2) ν (V (.B j i)) (V (.B' j i)) = 0
  AA' : ∀ j i, NN (b^2) ν (V (.A j i)) (V (.A' j i)) = 0
  A'B : ∀ j i, NN (b^2) ν (V (.A' j i)) (V (.B (j+1) (2*i+1))) = 0
  B'B : ∀ j i, NN (b^2) ν (V (.B' j i)) (V (.B (j+1) (2*i))) = 0
  A'A1 : ∀ j i, NN (b^2) ν (V (.A' j i)) (V (.A (j+1) (2*i+1))) = 0
  A'A0 : ∀ j i, NN (b^2) ν (V (.A' j i)) (V (.A (j+1) (2*i))) = 0
  B'A1 : ∀ j i, NN (b^2) ν (V (.B' j i)) (V (.A (j+1) (2*i))) = 0
  B'A0 : ∀ j i, NN (b^2) ν (V (.B' j (i+1))) (V (.A (j+1) (2*i+1))) = 0
  A'Ba : ∀ j i, NN (b^2) ν (V (.A' j i)) (V (.B (j+1) (2*i))) = 0
  A'Bb : ∀ j i, NN (b^2) ν (V (.A' j i)) (V (.B (j+1) (2*(i+1)))) = 0
  B'Ba : ∀ j i, NN (b^2) ν (V (.B' j i)) (V (.B (j+1) (2*i+1))) = 0
  B'Bb : ∀ j i, NN (b^2) ν (V (.B' j (i+1))) (V (.B (j+1) (2*i+1))) = 0
  BB : ∀ j i, NN (b^2) ν (V (.B (j+1) i)) (V (.B (j+1) (i+1))) = 0

/-- vertices from the row solutions -/
def VV (b ν : ℝ) (s : ℕ → V4) : Vt → L5
  | .F j => pl (up^[j] (rA (b/2^j) 0)).a (-2)
  | .E j => pl (up^[j] (rA (b/2^j) 0)).a (-2/2^j)
  | .P' => 0
  | .C' => 0
  | .A'' => 0
  | .P j => gl (fun j => PP ((b/2^j)^2) ((9/100)^j * ν) (CC (s j)) (up (CC (s (j+1))))) j
  | .C j => gl (fun j => CC (s j)) j
  | .A j i => up^[j] (rA (b/2^j) i)
  | .A' j i => up^[j] (rA' (b/2^j) ((9/100)^j * ν) i)
  | .B j i => up^[j] (rB (b/2^j) ((9/100)^j * ν) i)
  | .B' j i => up^[j] (rB' (b/2^j) ((9/100)^j * ν) i)

lemma it_a_congr (j : ℕ) {P Q : L5} (h : P.a = Q.a) : (up^[j] P).a = (up^[j] Q).a := by
  have := it_a j P Q; rw [h, sub_self, mul_zero] at this; linarith

theorem Cas0_of_rows {b ν : ℝ} (b0 : 0 < b) (s : ℕ → V4)
    (h1 : ∀ j, sin (b/2^j) ≠ 0 ∧ sin (b/2^j/2) ≠ 0)
    (h2 : ∀ j, let p := rowPar (b/2^j) ((9/100)^j * ν)
      e1 p (s j) = 0 ∧ e2 p (s j) = 0 ∧ e3 p (s j) = 0 ∧ e4 p (s j) (s (j+1)) = 0)
    (h3 : ∀ j, let z := rowDat (b/2^j) ((9/100)^j * ν) (s j) (s (j+1)) (s (j+2)); (∀ i, 0 < pos z.1 i) ∧ ∀ i, 0 < pos2 z i) :
    ∃ S : Cas0 b ν, S.V = VV b ν s := by
  obtain ⟨S, -, eC, eA, eA', eB, eB', -, eP⟩ := CS_of_rows b0 s h1 h2 h3
  have eb : ∀ j : ℕ, b / 2^(j+1) = b/2^j/2 := fun j => by rw [pow_succ]; field_simp
  have en : ∀ j : ℕ, (9/100:ℝ)^(j+1) * ν = 9/100 * ((9/100)^j * ν) := fun j => by rw [pow_succ]; ring
  have bj : ∀ j : ℕ, b / 2^j ≠ 0 := fun j => by positivity
  have N : ∀ (j : ℕ) (P Q : L5), NN ((b/2^j)^2) ((9/100)^j * ν) P Q = 0 → NN (b^2) ν (up^[j] P) (up^[j] Q) = 0 := by
    intro j P Q h
    rw [it_NN, show b^2 / 4^j = (b/2^j)^2 by rw [div_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num, h, mul_zero]
  have hA : ∀ j, VV b ν s (.A j 0) = S.A j := fun j => by
    rw [eA]; show up^[j] _ = up^[j] _
    beta_reduce; rw [A1b_ring (bj j) (h1 j).1 (h1 j).2]; congr 1
    exact ring_congr (bj j) (by push_cast; ring) rfl (by push_cast; ring) rfl
  have hA' : ∀ j, VV b ν s (.A' j 0) = S.A' j := fun j => by
    rw [eA']; show up^[j] _ = up^[j] _
    beta_reduce; rw [A2b_ring (bj j) (h1 j).2]; congr 1
    exact ring_congr (bj j) (by push_cast; ring) rfl (by push_cast; ring) rfl
  have hC : ∀ j, VV b ν s (.C j) = S.C j := fun j => by rw [eC]; rfl
  have hP : ∀ j, VV b ν s (.P j) = S.P j := fun j => by rw [eP]; rfl
  have xA : ∀ j i, (VV b ν s (.A j i)).a = (S.A j).a := fun j i => by rw [← hA]; exact it_a_congr j rfl
  have xA' : ∀ j i, (VV b ν s (.A' j i)).a = (S.A' j).a := fun j i => by rw [← hA']; exact it_a_congr j rfl
  have xB : ∀ j i, (VV b ν s (.B j i)).a = (S.B j).a := fun j i => by rw [eB]; exact it_a_congr j rfl
  have xB' : ∀ j i, (VV b ν s (.B' j i)).a = (S.B' j).a := fun j i => by rw [eB']; exact it_a_congr j rfl
  have sA : ∀ j i, VV b ν s (.A (j+1) i) = up^[j] (up (rA (b/2^j/2) i)) := fun j i => by
    show up^[j+1] _ = _; rw [Function.iterate_succ_apply, eb]
  have sB : ∀ j i, VV b ν s (.B (j+1) i) = up^[j] (up (rB (b/2^j/2) (9/100 * ((9/100)^j * ν)) i)) := fun j i => by
    show up^[j+1] _ = _; rw [Function.iterate_succ_apply, eb, en]
  exact ⟨{
    V := VV b ν s
    xC := fun j => (S.C j).a
    xP := fun j => (S.P j).a
    xA := fun j => (S.A j).a
    xA' := fun j => (S.A' j).a
    xB := fun j => (S.B j).a
    xB' := fun j => (S.B' j).a
    o1 := S.o1, o2 := S.o2, o3 := S.o3, o4 := S.o4, o5 := S.o5, o6 := S.o6
    aC := fun j => by rw [hC]
    aP := fun j => by rw [hP]
    aA := xA, aA' := xA', aB := xB, aB' := xB'
    bA := fun j i => it_b j _
    bA' := fun j i => it_b j _
    bB := fun j i => it_b j _
    bB' := fun j i => it_b j _
    hP := fun j => by
      obtain ⟨a, y, h, h'⟩ := S.Pp j
      refine ⟨y, ?_, h'⟩
      rw [hP, h]; rfl
    t1 := fun j => by rw [hP, hP, hC]; exact S.t1 j
    t2 := fun j => by rw [hP, hC, hC]; exact S.t2 j
    t3 := fun j => by rw [hA, hC, hC]; exact S.t3 j
    t4 := fun j => by rw [hA, hC, hA']; exact S.t4 j
    t5 := fun j => by rw [hA, hC, hA']; exact S.t5 j
    CA := fun j => by rw [hA, hC]; exact S.CA j
    CA' := fun j => by rw [hA', hC]; exact S.CA' j
    CnA := fun j => by rw [hA, hC]; exact S.CnA j
    CnC := fun j => by rw [hC, hC]; exact S.CnC j
    PC := fun j => by rw [hP, hC]; exact S.PC j
    PnC := fun j => by rw [hP, hC]; exact S.PnC j
    AB0 := fun j i => N j _ _ (e_AB0 (bj j) (h1 j).1 _ i)
    AB1 := fun j i => N j _ _ (e_AB1 (bj j) (h1 j).1 _ i)
    AB'0 := fun j i => N j _ _ (e_AB'0 (bj j) _ i)
    AB'1 := fun j i => N j _ _ (e_AB'1 (bj j) _ i)
    A'B'0 := fun j i => N j _ _ (e_A'B'0 (bj j) (h1 j).2 _ i)
    A'B'1 := fun j i => N j _ _ (e_A'B'1 (bj j) (h1 j).2 _ i)
    BB' := fun j i => N j _ _ (e_BB' (bj j) (h1 j).1 (h1 j).2 _ i)
    AA' := fun j i => N j _ _ (e_AA' (bj j) (h1 j).1 (h1 j).2 _ i)
    A'B := fun j i => by rw [sB]; exact N j _ _ (e_A'B (bj j) _ i)
    B'B := fun j i => by rw [sB]; exact N j _ _ (e_B'B (bj j) _ i)
    A'A1 := fun j i => by rw [sA]; exact N j _ _ (e_A'A1 (bj j) (h1 j).2 _ i)
    A'A0 := fun j i => by rw [sA]; exact N j _ _ (e_A'A0 (bj j) (h1 j).2 _ i)
    B'A1 := fun j i => by rw [sA]; exact N j _ _ (e_B'A1 (bj j) (h1 j).2 _ i)
    B'A0 := fun j i => by rw [sA]; exact N j _ _ (e_B'A0 (bj j) (h1 j).2 _ i)
    A'Ba := fun j i => by rw [sB]; exact N j _ _ (e_A'x (bj j) (h1 j).2 _ i _ (Or.inr rfl))
    A'Bb := fun j i => by rw [sB]; exact N j _ _ (e_A'x (bj j) (h1 j).2 _ i _ (Or.inl (by ring)))
    B'Ba := fun j i => by rw [sB]; exact N j _ _ (e_B'x (bj j) (h1 j).2 _ i _ (Or.inl rfl))
    B'Bb := fun j i => by rw [sB]; exact N j _ _ (e_B'x (bj j) (h1 j).2 _ (i+1) _ (Or.inr (by ring)))
    BB := fun j i => by rw [sB, sB]; exact N j _ _ (e_BBx (bj j) (h1 j).2 _ i) }, rfl⟩
end Crumple.Casc
#print axioms Crumple.Casc.Cas0_of_rows
