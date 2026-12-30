import Crumple2.Crease
/-! # Triangulated regions: barycentric coordinates with named vertices, and columns of creases

A cell is a closed piece of a triangle with named vertices; the barycentric coordinates of a point (a finitely supported
function on the names) must not depend on the cell. This gives at once all piecewise affine maps and the hat functions. -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Finsupp (single)

section rep
variable {W : Type*} (p : W → E2)

/-- `β` are the barycentric coordinates of `z` with respect to the triangle with names `T` -/
def Rep (T : Fin 3 → W) (z : E2) (β : W →₀ ℝ) : Prop :=
  ∃ c : Fin 3 → ℝ, ∑ k, c k = 1 ∧ z = ∑ k, c k • p (T k) ∧ β = ∑ k, c k • single (T k) (1:ℝ)

/-- the point of the line `vw` with parameter `s` -/
def ept (v w : W) (s : ℝ) : E2 := (1 - s) • p v + s • p w
def erep (v w : W) (s : ℝ) : W →₀ ℝ := (1 - s) • single v (1:ℝ) + s • single w (1:ℝ)

variable {p}
lemma Rep.edge {T : Fin 3 → W} {v w : W} (hv : v ∈ range T) (hw : w ∈ range T) (s : ℝ) :
    Rep p T (ept p v w s) (erep v w s) := by
  obtain ⟨k, rfl⟩ := hv
  obtain ⟨l, rfl⟩ := hw
  refine ⟨fun m => (if m = k then 1 - s else 0) + (if m = l then s else 0), ?_, ?_, ?_⟩
  · simp [Finset.sum_add_distrib]
  · simp [Finset.sum_add_distrib, add_smul, ite_smul, ept]
  · simp only [Finset.sum_add_distrib, add_smul, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, erep]

lemma Rep.comb {T : Fin 3 → W} {z z' : E2} {β β' : W →₀ ℝ} (h : Rep p T z β) (h' : Rep p T z' β') (s : ℝ) :
    Rep p T ((1 - s) • z + s • z') ((1 - s) • β + s • β') := by
  obtain ⟨c, c1, rfl, rfl⟩ := h
  obtain ⟨d, d1, rfl, rfl⟩ := h'
  refine ⟨fun k => (1 - s) * c k + s * d k, ?_, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, c1, d1]; ring
  · simp only [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
  · simp only [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]

/-- signed area of a named triangle -/
def tar (p : W → E2) (T : Fin 3 → W) : ℝ := area (p (T 0)) (p (T 1)) (p (T 2))

lemma Rep.unique {T : Fin 3 → W} (h0 : tar p T ≠ 0) {z : E2} {β β' : W →₀ ℝ} (h : Rep p T z β) (h' : Rep p T z β') : β = β' := by
  obtain ⟨c, c1, hz, rfl⟩ := h
  obtain ⟨d, d1, hz', rfl⟩ := h'
  rw [hz] at hz'
  have a0 := congrFun (congrArg (fun v : E2 => (v : Fin 2 → ℝ)) hz') 0
  have a1 := congrFun (congrArg (fun v : E2 => (v : Fin 2 → ℝ)) hz') 1
  simp [Fin.sum_univ_three] at a0 a1 c1 d1
  unfold tar area at h0
  have e : ∀ k, c k = d k := by
    have e1 : c 1 - d 1 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right h0
      have c0 : c 0 = 1 - c 1 - c 2 := by linarith
      have d0 : d 0 = 1 - d 1 - d 2 := by linarith
      rw [c0, d0] at a0 a1
      linear_combination (p (T 2) 1 - p (T 0) 1) * a0 - (p (T 2) 0 - p (T 0) 0) * a1
    have e2 : c 2 - d 2 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right h0
      have c0 : c 0 = 1 - c 1 - c 2 := by linarith
      have d0 : d 0 = 1 - d 1 - d 2 := by linarith
      rw [c0, d0] at a0 a1
      linear_combination -(p (T 1) 1 - p (T 0) 1) * a0 + (p (T 1) 0 - p (T 0) 0) * a1
    intro k; fin_cases k
    · show c 0 = d 0; linarith
    · show c 1 = d 1; linarith
    · show c 2 = d 2; linarith
  simp only [e]

/-- barycentric coordinates by areas -/
def bc (p : W → E2) (T : Fin 3 → W) (z : E2) : Fin 3 → ℝ :=
  ![area z (p (T 1)) (p (T 2)) / tar p T, area (p (T 0)) z (p (T 2)) / tar p T, area (p (T 0)) (p (T 1)) z / tar p T]
def tb (p : W → E2) (T : Fin 3 → W) (z : E2) : W →₀ ℝ := ∑ k, bc p T z k • single (T k) (1:ℝ)

lemma bc_comb (T : Fin 3 → W) (z w : E2) (s : ℝ) (k : Fin 3) :
    bc p T ((1 - s) • z + s • w) k = (1 - s) * bc p T z k + s * bc p T w k := by
  fin_cases k <;> simp [bc, area] <;> ring
lemma bc_vert {T : Fin 3 → W} (h0 : tar p T ≠ 0) (l k : Fin 3) : 0 ≤ bc p T (p (T l)) k := by
  have h1 : tar p T / tar p T = 1 := div_self h0
  fin_cases l <;> fin_cases k <;> simp only [bc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  all_goals first
    | (change 0 ≤ tar p T / tar p T; rw [h1]; exact zero_le_one)
    | (refine le_of_eq ?_; symm; rw [div_eq_zero_iff]; left; unfold area; ring)
lemma tb_rep {T : Fin 3 → W} (h0 : tar p T ≠ 0) (z : E2) : Rep p T z (tb p T z) := by
  refine ⟨bc p T z, ?_, ?_, rfl⟩
  · simp only [Fin.sum_univ_three, bc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← add_div, ← add_div, div_eq_one_iff_eq h0]; unfold tar area; ring
  · ext i
    have : ∀ x : ℝ, x = x * tar p T / tar p T := fun x => (mul_div_cancel_right₀ x h0).symm
    fin_cases i
    all_goals
      simp [Fin.sum_univ_three, bc]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, eq_div_iff h0]
      unfold tar area; ring
end rep

/-- A triangulated closed region. -/
structure Cx {W : Type*} (p : W → E2) (S : Set E2) where
  ι : Type
  T : ι → Fin 3 → W
  K : ι → Set E2
  closed : ∀ i, IsClosed (K i)
  convex : ∀ i, Convex ℝ (K i)
  area : ∀ i, tar p (T i) ≠ 0
  nonneg : ∀ i, ∀ z ∈ K i, ∀ k, 0 ≤ bc p (T i) z k
  cover : S = ⋃ i, K i
  agree : ∀ i j, ∀ z ∈ K i, z ∈ K j → tb p (T i) z = tb p (T j) z

namespace Cx
variable {W : Type*} {p : W → E2} {S : Set E2} (X : Cx p S)
open Classical in
/-- barycentric coordinates in the region -/
def β (z : E2) : W →₀ ℝ := if h : ∃ i, z ∈ X.K i then tb p (X.T h.choose) z else 0
lemma β_eq {i : X.ι} {z : E2} (h : z ∈ X.K i) : X.β z = tb p (X.T i) z := by
  have h' : ∃ i, z ∈ X.K i := ⟨i, h⟩
  unfold β; rw [dite_eq_left h']; exact X.agree _ _ z h'.choose_spec h
/-- the piecewise affine map with values `u` at the vertices -/
def map {V : Type*} [AddCommGroup V] [Module ℝ V] (u : W → V) (z : E2) : V := Finsupp.linearCombination ℝ u (X.β z)

lemma map_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (u : W → V) {i : X.ι} {z : E2} (h : z ∈ X.K i) :
    X.map u z = ∑ k, bc p (X.T i) z k • u (X.T i k) := by
  unfold map; rw [X.β_eq h]; unfold tb
  rw [map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Finsupp.linearCombination_single, one_smul]

/-- isometric edges give an isometric cell -/
lemma iso {u : W → E3} {i : X.ι} (h : ∀ k l, ‖p (X.T i k) - p (X.T i l)‖ = ‖u (X.T i k) - u (X.T i l)‖) {z w : E2}
    (hz : z ∈ X.K i) (hw : w ∈ X.K i) : ‖X.map u z - X.map u w‖ = ‖z - w‖ := by
  have r : ∀ z ∈ X.K i, CellRel (fun k => p (X.T i k)) (fun k => u (X.T i k)) z (X.map u z) := by
    intro z hz
    obtain ⟨c, c1, e1, e2⟩ := tb_rep (X.area i) z
    refine ⟨c, c1, e1, ?_⟩
    unfold map; rw [X.β_eq hz, e2, map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Finsupp.linearCombination_single, one_smul]
  exact CellRel.dist h (r z hz) (r w hw)

lemma map_contOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (u : W → V) (i : X.ι) : ContinuousOn (X.map u) (X.K i) := by
  have : Continuous fun z => ∑ k, bc p (X.T i) z k • u (X.T i k) := by
    refine continuous_finsetSum _ fun k _ => Continuous.smul ?_ continuous_const
    fin_cases k <;> simp [bc, Crumple.area] <;> fun_prop
  exact this.continuousOn.congr fun z hz => X.map_eq u hz

/-- two regions which agree on the common part -/
def union {S' : Set E2} (Y : Cx p S') (h : ∀ i j, ∀ z ∈ X.K i, z ∈ Y.K j → tb p (X.T i) z = tb p (Y.T j) z) : Cx p (S ∪ S') where
  ι := X.ι ⊕ Y.ι
  T := Sum.elim X.T Y.T
  K := Sum.elim X.K Y.K
  closed := by rintro (i | i) <;> [exact X.closed i; exact Y.closed i]
  convex := by rintro (i | i) <;> [exact X.convex i; exact Y.convex i]
  area := by rintro (i | i) <;> [exact X.area i; exact Y.area i]
  nonneg := by rintro (i | i) <;> [exact X.nonneg i; exact Y.nonneg i]
  cover := (congrArg₂ (· ∪ ·) X.cover Y.cover).trans (iUnion_sum (s := Sum.elim X.K Y.K)).symm
  agree := by
    rintro (i | i) (j | j) z h1 h2
    · exact X.agree i j z h1 h2
    · exact h i j z h1 h2
    · exact (h j i z h2 h1).symm
    · exact Y.agree i j z h1 h2

/-- union of a family of regions which agree pairwise -/
def iUnion {A : Type} {S : A → Set E2} (X : ∀ a, Cx p (S a))
    (h : ∀ a b, a ≠ b → ∀ i j, ∀ z ∈ (X a).K i, z ∈ (X b).K j → tb p ((X a).T i) z = tb p ((X b).T j) z) : Cx p (⋃ a, S a) where
  ι := Σ a, (X a).ι
  T := fun i => (X i.1).T i.2
  K := fun i => (X i.1).K i.2
  closed := fun i => (X i.1).closed i.2
  convex := fun i => (X i.1).convex i.2
  area := fun i => (X i.1).area i.2
  nonneg := fun i => (X i.1).nonneg i.2
  cover := by
    ext z; simp only [mem_iUnion, Sigma.exists]
    refine exists_congr fun a => ?_
    conv_lhs => rw [(X a).cover]
    simp
  agree := by
    rintro ⟨a, i⟩ ⟨b, j⟩ z h1 h2
    by_cases e : a = b
    · subst e; exact (X a).agree i j z h1 h2
    · exact h a b e i j z h1 h2
end Cx

/-! ## columns -/
section col
variable {W : Type*} (p : W → E2)

/-- parameter and height at abscissa `x` on the crease `e` -/
def es (e : W × W) (x : ℝ) : ℝ := (x - p e.1 0) / (p e.2 0 - p e.1 0)
def eh (e : W × W) (x : ℝ) : ℝ := (1 - es p e x) * p e.1 1 + es p e x * p e.2 1

/-- the list of creases met by the vertical lines of a window `x₀ ≤ x ≤ x₁` and the triangles between them -/
structure Col (n : ℕ) (x₀ x₁ : ℝ) where
  c : ℕ → W × W
  T : ℕ → Fin 3 → W
  pos : 0 < n
  lt : x₀ < x₁
  cl : ∀ i ≤ n, p (c i).1 0 ≤ x₀
  cr : ∀ i ≤ n, x₁ ≤ p (c i).2 0
  area : ∀ i < n, tar p (T i) ≠ 0
  mem : ∀ i < n, ((c i).1 ∈ range (T i) ∧ (c i).2 ∈ range (T i)) ∧ (c (i+1)).1 ∈ range (T i) ∧ (c (i+1)).2 ∈ range (T i)
  le : ∀ i < n, ∀ x ∈ Icc x₀ x₁, eh p (c i) x ≤ eh p (c (i+1)) x

namespace Col
variable {p} {n : ℕ} {x₀ x₁ : ℝ} (Q : Col p n x₀ x₁)

def trap (i : ℕ) : Set E2 := {z | x₀ ≤ z 0 ∧ z 0 ≤ x₁ ∧ eh p (Q.c i) (z 0) ≤ z 1 ∧ z 1 ≤ eh p (Q.c (i+1)) (z 0)}
def region : Set E2 := {z | x₀ ≤ z 0 ∧ z 0 ≤ x₁ ∧ eh p (Q.c 0) (z 0) ≤ z 1 ∧ z 1 ≤ eh p (Q.c n) (z 0)}

lemma ltc {i : ℕ} (hi : i ≤ n) : p (Q.c i).1 0 < p (Q.c i).2 0 := (Q.cl i hi).trans_lt (Q.lt.trans_le (Q.cr i hi))

lemma _root_.Crumple.ept_es {e : W × W} (h : p e.1 0 < p e.2 0) (x : ℝ) : ept p e.1 e.2 (es p e x) = pt x (eh p e x) := by
  have := (sub_pos.2 h).ne'
  ext i; fin_cases i
  · simp [ept, pt, es]; field_simp; ring
  · simp [ept, pt, eh]

lemma es_mem {i : ℕ} (hi : i ≤ n) {x : ℝ} (hx : x ∈ Icc x₀ x₁) : es p (Q.c i) x ∈ Icc 0 1 := by
  have := sub_pos.2 (Q.ltc hi)
  have a := Q.cl i hi
  have b := Q.cr i hi
  exact ⟨div_nonneg (by linarith [hx.1]) this.le, (div_le_one this).2 (by linarith [hx.2])⟩

lemma mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) {x : ℝ} (hx : x ∈ Icc x₀ x₁) : eh p (Q.c i) x ≤ eh p (Q.c k) x := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (ih (by omega)).trans (Q.le m (by omega) x hx)

lemma cover {z : E2} (hz : z ∈ Q.region) : ∃ i < n, z ∈ Q.trap i := by
  classical
  have ex : ∃ i, z 1 ≤ eh p (Q.c (i+1)) (z 0) := ⟨n - 1, by rw [Nat.sub_add_cancel Q.pos]; exact hz.2.2.2⟩
  have hs := Nat.find_spec ex
  have hn : Nat.find ex ≤ n - 1 := Nat.find_min' ex (by rw [Nat.sub_add_cancel Q.pos]; exact hz.2.2.2)
  have := Q.pos
  refine ⟨Nat.find ex, by omega, hz.1, hz.2.1, ?_, hs⟩
  rcases Nat.eq_zero_or_pos (Nat.find ex) with h | h
  · rw [h]; exact hz.2.2.1
  · have := Nat.find_min ex (m := Nat.find ex - 1) (by omega)
    rw [Nat.sub_add_cancel h] at this; exact (not_le.1 this).le

/-- on a crease the coordinates are those of the crease -/
lemma on_low {i : ℕ} (hi : i < n) {z : E2} (h : z 1 = eh p (Q.c i) (z 0)) :
    tb p (Q.T i) z = erep (Q.c i).1 (Q.c i).2 (es p (Q.c i) (z 0)) := by
  refine (tb_rep (Q.area i hi) z).unique (Q.area i hi) ?_
  have := Rep.edge (p := p) (Q.mem i hi).1.1 (Q.mem i hi).1.2 (es p (Q.c i) (z 0))
  rwa [ept_es (Q.ltc hi.le), ← h, pt_eta] at this
lemma on_high {i : ℕ} (hi : i < n) {z : E2} (h : z 1 = eh p (Q.c (i+1)) (z 0)) :
    tb p (Q.T i) z = erep (Q.c (i+1)).1 (Q.c (i+1)).2 (es p (Q.c (i+1)) (z 0)) := by
  refine (tb_rep (Q.area i hi) z).unique (Q.area i hi) ?_
  have := Rep.edge (p := p) (Q.mem i hi).2.1 (Q.mem i hi).2.2 (es p (Q.c (i+1)) (z 0))
  rwa [ept_es (Q.ltc hi), ← h, pt_eta] at this

lemma chain {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) {z : E2} (hx : z 0 ∈ Icc x₀ x₁) (h : z 1 = eh p (Q.c i) (z 0))
    (h' : z 1 = eh p (Q.c k) (z 0)) :
    erep (Q.c i).1 (Q.c i).2 (es p (Q.c i) (z 0)) = erep (Q.c k).1 (Q.c k).2 (es p (Q.c k) (z 0)) := by
  induction k, hik using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hm' : z 1 = eh p (Q.c m) (z 0) :=
      le_antisymm (h.trans_le (Q.mono hm (by omega) hx)) ((Q.le m (by omega) _ hx).trans h'.ge)
    rw [ih (by omega) hm', ← Q.on_low (by omega) hm', ← Q.on_high (by omega) h']

lemma agree' {i k : ℕ} (hik : i ≤ k) (hk : k < n) {z : E2} (h1 : z ∈ Q.trap i) (h2 : z ∈ Q.trap k) : tb p (Q.T i) z = tb p (Q.T k) z := by
  rcases hik.eq_or_lt with rfl | hlt
  · rfl
  have hx : z 0 ∈ Icc x₀ x₁ := ⟨h1.1, h1.2.1⟩
  have m := Q.mono (i := i+1) (k := k) hlt hk.le hx
  have e1 : z 1 = eh p (Q.c (i+1)) (z 0) := le_antisymm h1.2.2.2 (m.trans h2.2.2.1)
  have e2 : z 1 = eh p (Q.c k) (z 0) := le_antisymm (h1.2.2.2.trans m) h2.2.2.1
  rw [Q.on_high (hlt.trans hk) e1, Q.on_low hk e2]; exact Q.chain hlt hk.le hx e1 e2

lemma trap_nonneg {i : ℕ} (hi : i < n) {z : E2} (hz : z ∈ Q.trap i) (k : Fin 3) : 0 ≤ bc p (Q.T i) z k := by
  have hx : z 0 ∈ Icc x₀ x₁ := ⟨hz.1, hz.2.1⟩
  have E : ∀ j ≤ n, (Q.c j).1 ∈ range (Q.T i) → (Q.c j).2 ∈ range (Q.T i) → 0 ≤ bc p (Q.T i) (pt (z 0) (eh p (Q.c j) (z 0))) k := by
    rintro j hj ⟨l, hl⟩ ⟨m, hm⟩
    obtain ⟨s0, s1⟩ := Q.es_mem hj hx
    rw [← ept_es (Q.ltc hj)]; unfold ept
    rw [bc_comb, ← hl, ← hm]
    exact add_nonneg (mul_nonneg (by linarith) (bc_vert (Q.area i hi) _ _)) (mul_nonneg s0 (bc_vert (Q.area i hi) _ _))
  have m := Q.mem i hi
  have a := E i hi.le m.1.1 m.1.2
  have b := E (i+1) hi m.2.1 m.2.2
  obtain ⟨-, -, h1, h2⟩ := hz
  rcases (h1.trans h2).eq_or_lt with e | e
  · have : z = pt (z 0) (eh p (Q.c i) (z 0)) := by
      have e1 : z 1 = eh p (Q.c i) (z 0) := le_antisymm (h2.trans e.ge) h1
      rw [← e1]; exact (pt_eta z).symm
    rw [this]; exact a
  · have d := sub_pos.2 e
    set u := eh p (Q.c i) (z 0)
    set v := eh p (Q.c (i+1)) (z 0)
    have : z = (1 - (z 1 - u)/(v - u)) • pt (z 0) u + ((z 1 - u)/(v - u)) • pt (z 0) v := by
      have := d.ne'
      ext i; fin_cases i
      · simp [pt]; ring
      · simp [pt]; field_simp; ring
    rw [this, bc_comb]
    have s1 : (z 1 - u)/(v - u) ≤ 1 := (div_le_one d).2 (by linarith)
    exact add_nonneg (mul_nonneg (by linarith) a) (mul_nonneg (div_nonneg (by linarith) d.le) b)

/-- the triangulated region of a column -/
def cx : Cx p Q.region where
  ι := Fin n
  T := fun i => Q.T i
  K := fun i => Q.trap i
  closed := fun i => by
    have h0 : Continuous fun z : E2 => z 0 := by fun_prop
    have h1 : Continuous fun z : E2 => z 1 := by fun_prop
    have h2 : ∀ e : W × W, Continuous fun z : E2 => eh p e (z 0) := fun e => by unfold eh es; fun_prop
    exact (isClosed_le continuous_const h0).inter ((isClosed_le h0 continuous_const).inter
      ((isClosed_le (h2 _) h1).inter (isClosed_le h1 (h2 _))))
  convex := fun i => by
    have h2 : ∀ (e : W × W) (z w : E2) (a b : ℝ), a + b = 1 → eh p e ((a • z + b • w) 0) = a * eh p e (z 0) + b * eh p e (w 0) := by
      intro e z w a b hab
      obtain rfl : a = 1 - b := by linarith
      simp [eh, es]; ring
    intro z hz w hw a b ha hb hab
    have k0 : (a • z + b • w) 0 = a * z 0 + b * w 0 := by simp
    have k1 : (a • z + b • w) 1 = a * z 1 + b * w 1 := by simp
    obtain ⟨z1, z2, z3, z4⟩ := hz
    obtain ⟨w1, w2, w3, w4⟩ := hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [k0]; have : a * x₀ + b * x₀ = x₀ := by rw [← add_mul, hab, one_mul]
      nlinarith
    · rw [k0]; have : a * x₁ + b * x₁ = x₁ := by rw [← add_mul, hab, one_mul]
      nlinarith
    · rw [h2 _ _ _ _ _ hab, k1]; nlinarith
    · rw [h2 _ _ _ _ _ hab, k1]; nlinarith
  area := fun i => Q.area i i.2
  nonneg := fun i z hz k => Q.trap_nonneg i.2 hz k
  cover := by
    ext z; rw [mem_iUnion]
    refine ⟨fun h => ?_, fun ⟨i, h⟩ => ?_⟩
    · obtain ⟨i, hi, h⟩ := Q.cover h; exact ⟨⟨i, hi⟩, h⟩
    · have hx : z 0 ∈ Icc x₀ x₁ := ⟨h.1, h.2.1⟩
      exact ⟨h.1, h.2.1, (Q.mono (Nat.zero_le _) i.2.le hx).trans h.2.2.1, h.2.2.2.trans (Q.mono i.2 le_rfl hx)⟩
  agree := fun i j z h1 h2 => by
    rcases le_total i.1 j.1 with h | h
    · exact Q.agree' h j.2 h1 h2
    · exact (Q.agree' h i.2 h2 h1).symm
end Col
end col
end Crumple
#print axioms Crumple.Col.cx
