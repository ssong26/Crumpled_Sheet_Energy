import Crumple2.CascLim
import Crumple2.CascMap
import Crumple2.Tri
/-! # Whole triangles of a triangulated region -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
variable {W : Type*} {p : W → E2}

namespace Cx
variable {S : Set E2} (X : Cx p S)
/-- the whole triangle `x y z` belongs to the region, with its own coordinates -/
def Full (x y z : W) : Prop := ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
  (∃ i, α • p x + β • p y + γ • p z ∈ X.K i) ∧ X.β (α • p x + β • p y + γ • p z) = bc3 x y z α β γ
variable {X}
lemma Full.rot {x y z : W} (h : X.Full x y z) : X.Full y z x := fun α β γ a b c s => by
  have := h γ α β c a b (by linarith)
  rw [show α • p y + β • p z + γ • p x = γ • p x + α • p y + β • p z by abel, show bc3 y z x α β γ = bc3 x y z γ α β by unfold bc3; abel]
  exact this
end Cx

/-- the family of the whole triangles, after stretching the first coordinate by `l` -/
def Cx.tg {S : Set E2} (X : Cx p S) {l : ℝ} (hl : l ≠ 0) (u : W → E3) : Tg W where
  p v := Dl l (p v)
  u := u
  K z := X.map u (pt (z 0 / l) (z 1))
  T := X.Full
  aff := by
    intro x y z h α β γ a b c s
    have e : pt ((α • Dl l (p x) + β • Dl l (p y) + γ • Dl l (p z)) 0 / l) ((α • Dl l (p x) + β • Dl l (p y) + γ • Dl l (p z)) 1) =
        α • p x + β • p y + γ • p z := by
      ext i; fin_cases i
      · simp [Dl_apply, pt]; field_simp
      · simp [Dl_apply, pt]
    rw [e]; unfold Cx.map; rw [(h α β γ a b c s).2]; unfold bc3
    simp [Finsupp.linearCombination_single]
  coh := by
    intro x y z x' y' z' h h' α β γ α' β' γ' a b c s a' b' c' s' e
    rw [← (h α β γ a b c s).2, ← (h' α' β' γ' a' b' c' s').2]
    congr 1
    have inj : ∀ v w : E2, Dl l v = Dl l w → v = w := fun v w h => by
      have h0 := congrArg (fun v : E2 => v 0) h; have h1 := congrArg (fun v : E2 => v 1) h
      simp [Dl_apply, pt, hl] at h0 h1
      ext i; fin_cases i; exacts [h0, h1]
    apply inj; simpa only [map_add, map_smul] using e

variable [DecidableEq W]
lemma eh_aff (c : W × W) (α β γ : ℝ) (s : α + β + γ = 1) (x y z : ℝ) :
    eh p c (α * x + β * y + γ * z) = α * eh p c x + β * eh p c y + γ * eh p c z := by
  obtain rfl : α = 1 - β - γ := by linarith
  unfold eh es; ring
lemma eh_le_of_area {c : W × W} {v : W} (hc : p c.1 0 < p c.2 0) (h : 0 ≤ area (p c.1) (p c.2) (p v)) : eh p c (p v 0) ≤ p v 1 := by
  have d := sub_pos.2 hc
  unfold area at h
  have e : p v 1 - eh p c (p v 0) = ((p c.2 0 - p c.1 0) * (p v 1 - p c.1 1) - (p c.2 1 - p c.1 1) * (p v 0 - p c.1 0)) / (p c.2 0 - p c.1 0) := by
    unfold eh es; have := d.ne'; field_simp; ring
  have := div_nonneg h d.le
  linarith
lemma le_eh_of_area {c : W × W} {v : W} (hc : p c.1 0 < p c.2 0) (h : area (p c.1) (p c.2) (p v) ≤ 0) : p v 1 ≤ eh p c (p v 0) := by
  have d := sub_pos.2 hc
  unfold area at h
  have e : eh p c (p v 0) - p v 1 = -((p c.2 0 - p c.1 0) * (p v 1 - p c.1 1) - (p c.2 1 - p c.1 1) * (p v 0 - p c.1 0)) / (p c.2 0 - p c.1 0) := by
    unfold eh es; have := d.ne'; field_simp; ring
  have := div_nonneg (neg_nonneg.2 h) d.le
  linarith
namespace Win
variable {ok : W → W → Prop}
lemma ends_low {c d : W × W} (h : Adj p ok c d) (hc : p c.1 0 < p c.2 0) (hd : p d.1 0 < p d.2 0) {v : W} (hv : v ∈ ends c d) :
    eh p c (p v 0) ≤ p v 1 := by
  refine eh_le_of_area hc ?_
  have z1 : area (p c.1) (p c.2) (p c.1) = 0 := by unfold area; ring
  have z2 : area (p c.1) (p c.2) (p c.2) = 0 := by unfold area; ring
  rcases h with ⟨e, h, -⟩ | ⟨e, -, h, -⟩ <;> rcases hv with rfl | rfl | rfl | rfl
  · exact z1.ge
  · exact z2.ge
  · rw [← e]; exact z1.ge
  · exact h.le
  · exact z1.ge
  · exact z2.ge
  · exact h.le
  · rw [← e]; exact z2.ge
lemma ends_high {c d : W × W} (h : Adj p ok c d) (hc : p c.1 0 < p c.2 0) (hd : p d.1 0 < p d.2 0) {v : W} (hv : v ∈ ends c d) :
    p v 1 ≤ eh p d (p v 0) := by
  refine le_eh_of_area hd ?_
  have z1 : area (p d.1) (p d.2) (p d.1) = 0 := by unfold area; ring
  have z2 : area (p d.1) (p d.2) (p d.2) = 0 := by unfold area; ring
  rcases h with ⟨e, h, -⟩ | ⟨e, -, h, -⟩ <;> rcases hv with rfl | rfl | rfl | rfl
  · rw [e]; exact z1.le
  · have : area (p d.1) (p d.2) (p c.2) = - area (p c.1) (p c.2) (p d.2) := by rw [e]; unfold area; ring
    linarith
  · exact z1.le
  · exact z2.le
  · have : area (p d.1) (p d.2) (p c.1) = - area (p c.1) (p c.2) (p d.1) := by rw [e]; unfold area; ring
    linarith
  · rw [e]; exact z2.le
  · exact z1.le
  · exact z2.le

variable (Q : Win p ok)
/-- the part of a triangle in the slab of a window -/
lemma piece {i : ℕ} (hi : i < Q.L.length) {x y z : W} (hx : x ∈ ends (Q.e i) (Q.e (i+1))) (hy : y ∈ ends (Q.e i) (Q.e (i+1)))
    (hz : z ∈ ends (Q.e i) (Q.e (i+1))) {α β γ : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (c : 0 ≤ γ) (s : α + β + γ = 1)
    (h0 : Q.x₀ ≤ α * p x 0 + β * p y 0 + γ * p z 0) (h1 : α * p x 0 + β * p y 0 + γ * p z 0 ≤ Q.x₁) :
    α • p x + β • p y + γ • p z ∈ Q.col.cx.K ⟨i, hi⟩ ∧ tb p (Q.col.cx.T ⟨i, hi⟩) (α • p x + β • p y + γ • p z) = bc3 x y z α β γ := by
  have A := Q.e_adj hi
  have l1 := Q.e_lt i; have l2 := Q.e_lt (i+1)
  have e0 : (α • p x + β • p y + γ • p z) 0 = α * p x 0 + β * p y 0 + γ * p z 0 := by simp
  have e1 : (α • p x + β • p y + γ • p z) 1 = α * p x 1 + β * p y 1 + γ * p z 1 := by simp
  constructor
  · refine ⟨by rw [e0]; exact h0, by rw [e0]; exact h1, ?_, ?_⟩
    · show eh p (Q.e i) _ ≤ _
      rw [e0, e1, eh_aff _ _ _ _ s]
      have := mul_le_mul_of_nonneg_left (ends_low A l1 l2 hx) a
      have := mul_le_mul_of_nonneg_left (ends_low A l1 l2 hy) b
      have := mul_le_mul_of_nonneg_left (ends_low A l1 l2 hz) c
      linarith
    · show _ ≤ eh p (Q.e (i+1)) _
      rw [e0, e1, eh_aff _ _ _ _ s]
      have := mul_le_mul_of_nonneg_left (ends_high A l1 l2 hx) a
      have := mul_le_mul_of_nonneg_left (ends_high A l1 l2 hy) b
      have := mul_le_mul_of_nonneg_left (ends_high A l1 l2 hz) c
      linarith
  · have ar := A.tar_pos.ne'
    refine (tb_rep ar _).unique ar ?_
    have r : Rep p ![x, y, z] (α • p x + β • p y + γ • p z) (bc3 x y z α β γ) :=
      ⟨![α, β, γ], by simp [Fin.sum_univ_three, s], by simp [Fin.sum_univ_three], by
        unfold bc3; simp [Fin.sum_univ_three]⟩
    refine r.mono ?_
    rw [A.ends]
    rintro v ⟨k, rfl⟩; fin_cases k; exacts [hx, hy, hz]
end Win
namespace Casc
namespace Cas
variable {b ν : ℝ} (S : Cas b ν)
/-- the part of a triangle in the slab of a window of the cascade -/
lemma piece (a : Ix) {i : ℕ} (hi : i < (S.st a.1 a.2.1 a.2.2).L.length) {x y z : Vt}
    (h : {x, y, z} ⊆ Win.ends ((S.st a.1 a.2.1 a.2.2).e i) ((S.st a.1 a.2.1 a.2.2).e (i+1)))
    {α β γ : ℝ} (a0 : 0 ≤ α) (b0 : 0 ≤ β) (c0 : 0 ≤ γ) (s : α + β + γ = 1)
    (h0 : (S.st a.1 a.2.1 a.2.2).x₀ ≤ α * S.p x 0 + β * S.p y 0 + γ * S.p z 0) (h1 : α * S.p x 0 + β * S.p y 0 + γ * S.p z 0 ≤ (S.st a.1 a.2.1 a.2.2).x₁) :
    (∃ i, α • S.p x + β • S.p y + γ • S.p z ∈ S.cx.K i) ∧ S.cx.β (α • S.p x + β • S.p y + γ • S.p z) = bc3 x y z α β γ := by
  obtain ⟨k1, k2⟩ := (S.st a.1 a.2.1 a.2.2).piece hi (h (by simp)) (h (by simp)) (h (by simp)) a0 b0 c0 s h0 h1
  have k1' : α • S.p x + β • S.p y + γ • S.p z ∈ S.cx.K ⟨a, ⟨i, hi⟩⟩ := k1
  exact ⟨⟨_, k1'⟩, (S.cx.β_eq k1').trans k2⟩
end Cas
end Casc
end Crumple
