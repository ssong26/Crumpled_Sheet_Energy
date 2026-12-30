import Crumple2.Rung
/-! # Lists of rungs: the creases that cross the edge of the hole, in order, with bounds; operations on them -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Casc Crumple.Star

/-- the point `U + s D + h N` -/
def pp (U : L5) (s : ℝ) (D : L5) (h : ℝ) (N : L5) : L5 := ⟨U.a+(s*D.a+h*N.a), U.b+(s*D.b+h*N.b), U.X+(s*D.X+h*N.X), U.Y+(s*D.Y+h*N.Y), U.Z+(s*D.Z+h*N.Z)⟩

/-- `n` rungs; `N i`, `N (i+1)`: facets below and above rung `i`; `qa i`, `qb i`: further vertex of the family `T` seen from rung `i` above, below -/
structure RD (B b l : ℝ) (K : E2 → E3) (T : E2 → E2 → E2 → Prop) (n : ℕ) (U D N : ℕ → L5) (w g m : ℕ → ℝ) (r : ℕ → Prop) (qa qb : ℕ → Option (ℝ × ℝ)) : Prop where
  B2 : 2 ≤ B
  Ua : ∀ i < n, (U i).a = 1/8
  UB : ∀ i < n, Lb B 1 1 0 (U i)
  Da : ∀ i < n, (D i).a = 1
  DB : ∀ i < n, Lb B 1 1 0 (D i)
  Na : ∀ i ≤ n, (N i).a = 0
  Nb : ∀ i ≤ n, (N i).b = 1
  NB : ∀ i ≤ n, Lb B 1 1 0 (N i)
  qD : ∀ i < n, bf (b^2) (b^2/l^2) (D i) (D i) = 0
  qN : ∀ i ≤ n, bf (b^2) (b^2/l^2) (N i) (N i) = 0
  DN : ∀ i < n, bf (b^2) (b^2/l^2) (D i) (N i) = 0
  DN' : ∀ i < n, bf (b^2) (b^2/l^2) (D i) (N (i+1)) = 0
  f1 : ∀ i < n, r i → 1 ≤ B * et (b^2) (b^2/l^2) (N (i+1)) (N i)
  f0 : ∀ i < n, ¬ r i → N (i+1) = N i
  f2 : ∀ i < n, (b^2 + b^2/l^2*(D i).b^2) * et (b^2) (b^2/l^2) (N (i+1)) (N i) ≤ 3
  w0 : ∀ i < n, 1 ≤ B * w i
  wB : ∀ i < n, w i ≤ B
  gB : ∀ i, i+1 < n → g i ≤ B
  mB : ∀ i, i+1 < n → |m i| ≤ B
  win : ∀ i, i+1 < n → ∀ t ∈ Icc (-1/25:ℝ) 0, 1 ≤ B * (g i + t * m i)
  nU : ∀ i, i+1 < n → U (i+1) = pp (U i) 0 (D i) (g i) (N (i+1))
  nD : ∀ i, i+1 < n → D (i+1) = cb 1 (D i) (m i) (N (i+1))
  kU : ∀ i < n, K (ph l (U i)) = sp b l (U i)
  kS : ∀ i, i+1 < n → ∀ t ∈ Icc (0:ℝ) 1, K (ph l (pp (U i) 0 (D i) (t * g i) (N (i+1)))) = sp b l (pp (U i) 0 (D i) (t * g i) (N (i+1)))
  ta0 : ∀ i, i+1 < n → r i → qa i = none → T (ph l (U i)) (ph l (pp (U i) (w i) (D i) 0 (N i))) (ph l (U (i+1)))
  ta1 : ∀ i, i+1 < n → r i → ∀ s h, qa i = some (s, h) → (1 ≤ B * s ∧ s ≤ B ∧ 1 ≤ B * h ∧ h ≤ B) ∧
    T (ph l (U i)) (ph l (pp (U i) (w i) (D i) 0 (N i))) (ph l (pp (U i) s (D i) h (N (i+1)))) ∧ T (ph l (U i)) (ph l (pp (U i) s (D i) h (N (i+1)))) (ph l (U (i+1)))
  tb0 : ∀ i, i+1 < n → r (i+1) → qb (i+1) = none → T (ph l (U (i+1))) (ph l (U i)) (ph l (pp (U (i+1)) (w (i+1)) (D (i+1)) 0 (N (i+1))))
  tb1 : ∀ i, i+1 < n → r (i+1) → ∀ s h, qb (i+1) = some (s, h) → (1 ≤ B * s ∧ s ≤ B ∧ 1 ≤ B * h ∧ h ≤ B) ∧
    T (ph l (U (i+1))) (ph l (U i)) (ph l (pp (U (i+1)) s (D (i+1)) (-h) (N (i+1)))) ∧
    T (ph l (U (i+1))) (ph l (pp (U (i+1)) s (D (i+1)) (-h) (N (i+1)))) (ph l (pp (U (i+1)) (w (i+1)) (D (i+1)) 0 (N (i+1))))

lemma Lb.up1 {B B' : ℝ} {P : L5} (h : Lb B 1 1 0 P) (hB : B ≤ B') : Lb B' 1 1 0 P := by
  unfold Lb Ob at *; simp only [pow_one, one_pow, mul_one, pow_zero] at *
  exact ⟨h.1.trans hB, h.2.1.trans hB, h.2.2.1.trans hB, h.2.2.2.1.trans hB, h.2.2.2.2.trans hB⟩
lemma one_up {B B' x : ℝ} (B0 : 0 < B) (h : 1 ≤ B * x) (hB : B ≤ B') : 1 ≤ B' * x := by
  have : 0 < x := by by_contra k; push_neg at k; nlinarith [mul_nonneg B0.le (neg_nonneg.2 k)]
  exact h.trans (mul_le_mul_of_nonneg_right hB this.le)

namespace RD
variable {B b l : ℝ} {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {n : ℕ} {U D N : ℕ → L5} {w g m : ℕ → ℝ} {r : ℕ → Prop} {qa qb : ℕ → Option (ℝ × ℝ)}
lemma mono (H : RD B b l K T n U D N w g m r qa qb) {B' : ℝ} (hB : B ≤ B') : RD B' b l K T n U D N w g m r qa qb := by
  have B0 : 0 < B := by linarith [H.B2]
  exact { H with
    B2 := H.B2.trans hB
    UB := fun i h => (H.UB i h).up1 hB
    DB := fun i h => (H.DB i h).up1 hB
    NB := fun i h => (H.NB i h).up1 hB
    f1 := fun i h k => one_up B0 (H.f1 i h k) hB
    w0 := fun i h => one_up B0 (H.w0 i h) hB
    wB := fun i h => (H.wB i h).trans hB
    gB := fun i h => (H.gB i h).trans hB
    mB := fun i h => (H.mB i h).trans hB
    win := fun i h t ht => one_up B0 (H.win i h t ht) hB
    ta1 := fun i h k s h' e => by
      obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := H.ta1 i h k s h' e
      exact ⟨⟨one_up B0 a1 hB, a2.trans hB, one_up B0 a3 hB, a4.trans hB⟩, a5⟩
    tb1 := fun i h k s h' e => by
      obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := H.tb1 i h k s h' e
      exact ⟨⟨one_up B0 a1 hB, a2.trans hB, one_up B0 a3 hB, a4.trans hB⟩, a5⟩ }
/-- the first rungs -/
lemma trunc (H : RD B b l K T n U D N w g m r qa qb) {n' : ℕ} (h : n' ≤ n) : RD B b l K T n' U D N w g m r qa qb where
  B2 := H.B2
  Ua := fun i k => H.Ua i (by omega)
  UB := fun i k => H.UB i (by omega)
  Da := fun i k => H.Da i (by omega)
  DB := fun i k => H.DB i (by omega)
  Na := fun i k => H.Na i (by omega)
  Nb := fun i k => H.Nb i (by omega)
  NB := fun i k => H.NB i (by omega)
  qD := fun i k => H.qD i (by omega)
  qN := fun i k => H.qN i (by omega)
  DN := fun i k => H.DN i (by omega)
  DN' := fun i k => H.DN' i (by omega)
  f1 := fun i k => H.f1 i (by omega)
  f0 := fun i k => H.f0 i (by omega)
  f2 := fun i k => H.f2 i (by omega)
  w0 := fun i k => H.w0 i (by omega)
  wB := fun i k => H.wB i (by omega)
  gB := fun i k => H.gB i (by omega)
  mB := fun i k => H.mB i (by omega)
  win := fun i k => H.win i (by omega)
  nU := fun i k => H.nU i (by omega)
  nD := fun i k => H.nD i (by omega)
  kU := fun i k => H.kU i (by omega)
  kS := fun i k => H.kS i (by omega)
  ta0 := fun i k => H.ta0 i (by omega)
  ta1 := fun i k => H.ta1 i (by omega)
  tb0 := fun i k => H.tb0 i (by omega)
  tb1 := fun i k => H.tb1 i (by omega)
end RD

/-- reversal of the transverse direction, in the plane and in space -/
def ng (P : L5) : L5 := ⟨P.a, -P.b, P.X, -P.Y, -P.Z⟩
lemma bf_ng (μ ν : ℝ) (P Q : L5) : bf μ ν (ng P) (ng Q) = bf μ ν P Q := by unfold bf ng; ring
/-- a facet direction is reversed twice -/
def nn2 (P : L5) : L5 := ⟨-P.a, P.b, -P.X, P.Y, P.Z⟩
lemma bf_nn2 (μ ν : ℝ) (P Q : L5) : bf μ ν (nn2 P) (nn2 Q) = bf μ ν P Q := by unfold bf nn2; ring
lemma bf_ng2 (μ ν : ℝ) (P Q : L5) : bf μ ν (ng P) (nn2 Q) = -bf μ ν P Q := by unfold bf nn2 ng; ring
lemma et_nn2 (μ ν : ℝ) (P Q : L5) : et μ ν (nn2 P) (nn2 Q) = et μ ν Q P := by unfold et nn2; ring
lemma Lb.ng {B lam : ℝ} {k j : ℕ} {P : L5} (h : Lb B lam k j P) : Lb B lam k j (ng P) := ⟨h.1, h.2.1.neg, h.2.2.1, h.2.2.2.1.neg, h.2.2.2.2.neg⟩
lemma Lb.nn2 {B lam : ℝ} {k j : ℕ} {P : L5} (h : Lb B lam k j P) : Lb B lam k j (nn2 P) := ⟨h.1.neg, h.2.1, h.2.2.1.neg, h.2.2.2.1, h.2.2.2.2⟩
/-- the reflection of the plane, the half turn of space -/
def r2 (x : E2) : E2 := pt (x 0) (-(x 1))
def r3 (x : E3) : E3 := !₂[x 0, -(x 1), -(x 2)]
lemma ph_ng (l : ℝ) (P : L5) : ph l (ng P) = r2 (ph l P) := by unfold ph ng r2; ext i; fin_cases i <;> simp [pt]
lemma sp_ng (b l : ℝ) (P : L5) : sp b l (ng P) = r3 (sp b l P) := by unfold sp ng r3; ext i; fin_cases i <;> simp <;> ring
lemma pp_ng (U : L5) (s : ℝ) (D : L5) (h : ℝ) (N : L5) : pp (ng U) s (ng D) h (nn2 N) = ng (pp U s D (-h) N) := by
  unfold pp ng nn2; ext <;> simp only <;> ring
lemma pp_0 (U : L5) (s : ℝ) (D N N' : L5) : pp U s D 0 N = pp U s D 0 N' := by unfold pp; ext <;> simp only <;> ring
end Crumple
