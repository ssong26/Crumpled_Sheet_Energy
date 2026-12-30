import Crumple2.Cover
/-! # Cells given by finitely many points with equal mutual distances; a window of cells between graphs -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple

section cell
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- equal mutual distances give equal norms of all balanced combinations -/
lemma cell_norm {ι : Type*} [Fintype ι] {p : ι → E} {u : ι → F} (h : ∀ k l, ‖p k - p l‖ = ‖u k - u l‖)
    {c : ι → ℝ} (hc : ∑ k, c k = 0) : ‖∑ k, c k • p k‖ = ‖∑ k, c k • u k‖ := by
  have a := inner_sum_smul_sum_smul_of_sum_eq_zero (s₁ := Finset.univ) (s₂ := Finset.univ) p hc p hc
  have b := inner_sum_smul_sum_smul_of_sum_eq_zero (s₁ := Finset.univ) (s₂ := Finset.univ) u hc u hc
  simp_rw [h] at a
  rw [← b, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at a
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 a

/-- the relation "`y` is the image of `x`" of a cell -/
def CellRel {ι : Type*} [Fintype ι] (p : ι → E) (u : ι → F) (x : E) (y : F) : Prop :=
  ∃ c : ι → ℝ, ∑ k, c k = 1 ∧ x = ∑ k, c k • p k ∧ y = ∑ k, c k • u k

lemma CellRel.dist {ι : Type*} [Fintype ι] {p : ι → E} {u : ι → F} (h : ∀ k l, ‖p k - p l‖ = ‖u k - u l‖)
    {x x' : E} {y y' : F} (h1 : CellRel p u x y) (h2 : CellRel p u x' y') : ‖y - y'‖ = ‖x - x'‖ := by
  obtain ⟨c, c1, rfl, rfl⟩ := h1
  obtain ⟨d, d1, rfl, rfl⟩ := h2
  have := cell_norm h (c := fun k => c k - d k) (by rw [Finset.sum_sub_distrib, c1, d1, sub_self])
  simp only [sub_smul, Finset.sum_sub_distrib] at this
  exact this.symm

/-- two cells with a common part agree on it -/
lemma CellRel.unique {ι : Type*} [Fintype ι] {p : ι → E} {u : ι → F} (h : ∀ k l, ‖p k - p l‖ = ‖u k - u l‖)
    {x : E} {y y' : F} (h1 : CellRel p u x y) (h2 : CellRel p u x y') : y = y' := by
  have := CellRel.dist h h1 h2
  rwa [sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at this
end cell

/-- the point `(x, y)` -/
def pt (x y : ℝ) : E2 := !₂[x, y]
lemma pt_eta (z : E2) : pt (z 0) (z 1) = z := by ext i; fin_cases i <;> rfl

/-- A window `x₀ ≤ x ≤ x₁` divided by the graphs of `n+1` affine functions, given by the heights and the images at both ends. -/
structure Window (n : ℕ) where
  x₀ : ℝ
  x₁ : ℝ
  lt : x₀ < x₁
  l : ℕ → ℝ
  r : ℕ → ℝ
  ul : ℕ → E3
  ur : ℕ → E3
  hl : ∀ i < n, l i ≤ l (i+1)
  hr : ∀ i < n, r i ≤ r (i+1)
  iso : ∀ i < n, ∀ k k' : Fin 4, ‖![pt x₀ (l i), pt x₀ (l (i+1)), pt x₁ (r i), pt x₁ (r (i+1))] k
      - ![pt x₀ (l i), pt x₀ (l (i+1)), pt x₁ (r i), pt x₁ (r (i+1))] k'‖
    = ‖![ul i, ul (i+1), ur i, ur (i+1)] k - ![ul i, ul (i+1), ur i, ur (i+1)] k'‖

namespace Window
variable {n : ℕ} (W : Window n)

def lam (x : ℝ) : ℝ := (x - W.x₀) / (W.x₁ - W.x₀)
def hgt (i : ℕ) (x : ℝ) : ℝ := (1 - W.lam x) * W.l i + W.lam x * W.r i
def val (i : ℕ) (x : ℝ) : E3 := (1 - W.lam x) • W.ul i + W.lam x • W.ur i
/-- closed trapezoid between two consecutive graphs -/
def trap (i : ℕ) : Set E2 := {z | W.x₀ ≤ z 0 ∧ z 0 ≤ W.x₁ ∧ W.hgt i (z 0) ≤ z 1 ∧ z 1 ≤ W.hgt (i+1) (z 0)}
def region : Set E2 := {z | W.x₀ ≤ z 0 ∧ z 0 ≤ W.x₁ ∧ W.hgt 0 (z 0) ≤ z 1 ∧ z 1 ≤ W.hgt n (z 0)}
def pp (i : ℕ) : Fin 4 → E2 := ![pt W.x₀ (W.l i), pt W.x₀ (W.l (i+1)), pt W.x₁ (W.r i), pt W.x₁ (W.r (i+1))]
def uu (i : ℕ) : Fin 4 → E3 := ![W.ul i, W.ul (i+1), W.ur i, W.ur (i+1)]

lemma hgt_cont (i : ℕ) : Continuous (W.hgt i) := by unfold hgt lam; fun_prop
lemma lam_eq (x : ℝ) : (1 - W.lam x) * W.x₀ + W.lam x * W.x₁ = x := by
  have := sub_ne_zero.2 W.lt.ne'
  unfold lam; field_simp; ring
lemma lam_mem {x : ℝ} (h0 : W.x₀ ≤ x) (h1 : x ≤ W.x₁) : 0 ≤ W.lam x ∧ W.lam x ≤ 1 := by
  have := sub_pos.2 W.lt
  unfold lam; exact ⟨div_nonneg (by linarith) this.le, (div_le_one this).2 (by linarith)⟩
lemma hgt_le {i : ℕ} (hi : i < n) {x : ℝ} (h0 : W.x₀ ≤ x) (h1 : x ≤ W.x₁) : W.hgt i x ≤ W.hgt (i+1) x := by
  obtain ⟨a, b⟩ := W.lam_mem h0 h1
  unfold hgt
  exact add_le_add (mul_le_mul_of_nonneg_left (W.hl i hi) (by linarith)) (mul_le_mul_of_nonneg_left (W.hr i hi) a)

lemma trap_closed (i : ℕ) : IsClosed (W.trap i) := by
  have h0 : Continuous fun z : E2 => z 0 := by fun_prop
  have h1 : Continuous fun z : E2 => z 1 := by fun_prop
  exact (isClosed_le continuous_const h0).inter ((isClosed_le h0 continuous_const).inter
    ((isClosed_le ((W.hgt_cont i).comp h0) h1).inter (isClosed_le h1 ((W.hgt_cont (i+1)).comp h0))))

lemma cover (hn : 0 < n) {z : E2} (hz : z ∈ W.region) : ∃ i < n, z ∈ W.trap i := by
  classical
  have ex : ∃ i, z 1 ≤ W.hgt (i+1) (z 0) := ⟨n - 1, by rw [Nat.sub_add_cancel hn]; exact hz.2.2.2⟩
  have hs := Nat.find_spec ex
  have hle : Nat.find ex ≤ n - 1 := Nat.find_min' ex (by rw [Nat.sub_add_cancel hn]; exact hz.2.2.2)
  refine ⟨Nat.find ex, by omega, hz.1, hz.2.1, ?_, hs⟩
  rcases Nat.eq_zero_or_pos (Nat.find ex) with h0 | h0
  · rw [h0]; exact hz.2.2.1
  · have := Nat.find_min ex (m := Nat.find ex - 1) (by omega)
    rw [Nat.sub_add_cancel h0] at this
    exact (not_le.1 this).le

/-- a point at height parameter `s` in cell `i` -/
lemma rel_param (i : ℕ) (x s : ℝ) : CellRel (W.pp i) (W.uu i) (pt x (W.hgt i x + s * (W.hgt (i+1) x - W.hgt i x)))
    (W.val i x + s • (W.val (i+1) x - W.val i x)) := by
  refine ⟨![(1 - W.lam x) * (1 - s), (1 - W.lam x) * s, W.lam x * (1 - s), W.lam x * s], ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four]; ring
  · have e := W.lam_eq x
    ext k; fin_cases k
    · simp [Fin.sum_univ_four, pp, pt]; linear_combination (-1:ℝ) * e
    · simp [Fin.sum_univ_four, pp, pt, hgt]; ring
  · simp only [Fin.sum_univ_four, uu, val]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module

lemma rel_low (i : ℕ) (x : ℝ) : CellRel (W.pp i) (W.uu i) (pt x (W.hgt i x)) (W.val i x) := by
  simpa using W.rel_param i x 0
lemma rel_high (i : ℕ) (x : ℝ) : CellRel (W.pp i) (W.uu i) (pt x (W.hgt (i+1) x)) (W.val (i+1) x) := by
  simpa using W.rel_param i x 1

lemma iso' {i : ℕ} (hi : i < n) (k k') : ‖W.pp i k - W.pp i k'‖ = ‖W.uu i k - W.uu i k'‖ := W.iso i hi k k'

lemma rel_exists {i : ℕ} {z : E2} (hz : z ∈ W.trap i) : ∃ y, CellRel (W.pp i) (W.uu i) z y := by
  by_cases h : W.hgt (i+1) (z 0) = W.hgt i (z 0)
  · have : z 1 = W.hgt i (z 0) := le_antisymm (h ▸ hz.2.2.2) hz.2.2.1
    have k := W.rel_low i (z 0)
    rw [← this, pt_eta] at k
    exact ⟨_, k⟩
  · have h' : W.hgt (i+1) (z 0) - W.hgt i (z 0) ≠ 0 := sub_ne_zero.2 h
    have := W.rel_param i (z 0) ((z 1 - W.hgt i (z 0)) / (W.hgt (i+1) (z 0) - W.hgt i (z 0)))
    rw [div_mul_cancel₀ _ h', add_sub_cancel, pt_eta] at this
    exact ⟨_, this⟩

lemma val_eq {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) {x : ℝ} (h0 : W.x₀ ≤ x) (h1 : x ≤ W.x₁) (h : W.hgt k x ≤ W.hgt i x) :
    W.hgt i x = W.hgt k x ∧ W.val i x = W.val k x := by
  induction k, hik using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ k hik ih =>
    have a := W.hgt_le (show k < n by omega) h0 h1
    obtain ⟨b, c⟩ := ih (by omega) (a.trans h)
    have e : W.hgt k x = W.hgt (k+1) x := le_antisymm a (b ▸ h)
    refine ⟨b.trans e, c.trans ?_⟩
    have := W.rel_high k x
    rw [← e] at this
    exact CellRel.unique (W.iso' (by omega)) (W.rel_low k x) this

lemma rel_agree {i k : ℕ} (hik : i ≤ k) (hk : k < n) {z : E2} (hi : z ∈ W.trap i) (hz : z ∈ W.trap k) {y y' : E3}
    (h : CellRel (W.pp i) (W.uu i) z y) (h' : CellRel (W.pp k) (W.uu k) z y') : y = y' := by
  rcases hik.eq_or_lt with rfl | hlt
  · exact CellRel.unique (W.iso' hk) h h'
  · have mono : W.hgt k (z 0) ≤ W.hgt (i+1) (z 0) := hz.2.2.1.trans hi.2.2.2
    obtain ⟨a, b⟩ := W.val_eq (show i + 1 ≤ k from hlt) hk.le hi.1 hi.2.1 mono
    have z1 : z 1 = W.hgt (i+1) (z 0) := le_antisymm hi.2.2.2 (a ▸ hz.2.2.1)
    have e1 := W.rel_high i (z 0)
    rw [← z1, pt_eta] at e1
    have e2 := W.rel_low k (z 0)
    rw [← a, ← z1, pt_eta] at e2
    rw [CellRel.unique (W.iso' (by omega)) h e1, CellRel.unique (W.iso' hk) h' e2, b]

open Classical in
/-- the map of the window -/
def map (z : E2) : E3 := if h : ∃ i, i < n ∧ z ∈ W.trap i then (W.rel_exists h.choose_spec.2).choose else 0

lemma map_rel {i : ℕ} (hi : i < n) {z : E2} (hz : z ∈ W.trap i) : CellRel (W.pp i) (W.uu i) z (W.map z) := by
  have h : ∃ i, i < n ∧ z ∈ W.trap i := ⟨i, hi, hz⟩
  obtain ⟨y, hy⟩ := W.rel_exists hz
  have c := h.choose_spec
  have m : W.map z = (W.rel_exists c.2).choose := by unfold map; rw [dite_eq_left h]
  have hm := (W.rel_exists c.2).choose_spec
  rw [← m] at hm
  have : y = W.map z := by
    rcases le_total i h.choose with k | k
    · exact W.rel_agree k c.1 hz c.2 hy hm
    · exact (W.rel_agree k hi c.2 hz hm hy).symm
  rwa [← this]

lemma map_dist {i : ℕ} (hi : i < n) {z w : E2} (hz : z ∈ W.trap i) (hw : w ∈ W.trap i) :
    ‖W.map z - W.map w‖ = ‖z - w‖ := CellRel.dist (W.iso' hi) (W.map_rel hi hz) (W.map_rel hi hw)

lemma map_lip {i : ℕ} (hi : i < n) : LipschitzOnWith 1 W.map (W.trap i) :=
  LipschitzOnWith.of_dist_le_mul fun z hz w hw => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, W.map_dist hi hz hw]

lemma map_val {i : ℕ} (hi : i ≤ n) (hn : 0 < n) {x : ℝ} (h0 : W.x₀ ≤ x) (h1 : x ≤ W.x₁) :
    W.map (pt x (W.hgt i x)) = W.val i x := by
  rcases hi.eq_or_lt with rfl | hi
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact CellRel.unique (W.iso' (Nat.lt_succ_self m))
      (W.map_rel (Nat.lt_succ_self m) ⟨h0, h1, W.hgt_le (Nat.lt_succ_self m) h0 h1, le_rfl⟩) (W.rel_high m x)
  · exact CellRel.unique (W.iso' hi) (W.map_rel hi ⟨h0, h1, le_rfl, W.hgt_le hi h0 h1⟩) (W.rel_low i x)

lemma map_cont (hn : 0 < n) : ContinuousOn W.map W.region := by
  have hs : W.region ⊆ ⋃ i : Fin n, W.trap i := fun z hz => by
    obtain ⟨i, hi, h⟩ := W.cover hn hz
    exact mem_iUnion.2 ⟨⟨i, hi⟩, h⟩
  refine ContinuousOn.mono ?_ hs
  exact (locallyFinite_of_finite _).continuousOn_iUnion (fun i => W.trap_closed i)
    fun i => (W.map_lip i.2).continuousOn
end Window
end Crumple
#print axioms Crumple.Window.map_cont
