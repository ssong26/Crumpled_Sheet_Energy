import Crumple2.NbrB
/-! # The cyclic list of all rungs -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

def suF {V : Type} (nx : Equiv.Perm V) (n : V → ℕ) (hn : ∀ v, 1 ≤ n v) (j : Σ v, Fin (n v)) : Σ v, Fin (n v) :=
  if h : j.2.1+1 < n j.1 then ⟨j.1, ⟨j.2.1+1, h⟩⟩ else ⟨nx j.1, ⟨0, hn _⟩⟩
def prF {V : Type} (nx : Equiv.Perm V) (n : V → ℕ) (hn : ∀ v, 1 ≤ n v) (j : Σ v, Fin (n v)) : Σ v, Fin (n v) :=
  if j.2.1 = 0 then ⟨nx.symm j.1, ⟨n (nx.symm j.1) - 1, by have := hn (nx.symm j.1); omega⟩⟩ else ⟨j.1, ⟨j.2.1-1, by omega⟩⟩
/-- the next rung: in the same block, or the first one of the next block -/
def suP {V : Type} (nx : Equiv.Perm V) (n : V → ℕ) (hn : ∀ v, 1 ≤ n v) : Equiv.Perm (Σ v, Fin (n v)) where
  toFun := suF nx n hn
  invFun := prF nx n hn
  left_inv := by
    rintro ⟨v, i, hi⟩
    by_cases h : i+1 < n v
    · have e : suF nx n hn ⟨v, ⟨i, hi⟩⟩ = ⟨v, ⟨i+1, h⟩⟩ := by unfold suF; rw [dif_pos h]
      rw [e]; unfold prF; rw [if_neg (by simp)]; rfl
    · have e : suF nx n hn ⟨v, ⟨i, hi⟩⟩ = ⟨nx v, ⟨0, hn _⟩⟩ := by unfold suF; rw [dif_neg h]
      rw [e]; unfold prF; rw [if_pos rfl]
      have e : ∀ v', v' = v → ∀ (h' : n v' - 1 < n v'), (⟨v', ⟨n v' - 1, h'⟩⟩ : Σ v, Fin (n v)) = ⟨v, ⟨i, hi⟩⟩ := by
        rintro v' rfl h'; congr 2; omega
      exact e _ (nx.symm_apply_apply v) _
  right_inv := by
    rintro ⟨v, i, hi⟩
    by_cases h : i = 0
    · subst h
      have e : prF nx n hn ⟨v, ⟨0, hi⟩⟩ = ⟨nx.symm v, ⟨n (nx.symm v) - 1, by have := hn (nx.symm v); omega⟩⟩ := by unfold prF; rw [if_pos rfl]
      rw [e]; unfold suF; rw [dif_neg (by have := hn (nx.symm v); simp only; omega)]
      have e : ∀ v', v' = v → ∀ (h' : 0 < n v'), (⟨v', ⟨0, h'⟩⟩ : Σ v, Fin (n v)) = ⟨v, ⟨0, hi⟩⟩ := by
        rintro v' rfl h'; rfl
      exact e _ (nx.apply_symm_apply v) _
    · have e : prF nx n hn ⟨v, ⟨i, hi⟩⟩ = ⟨v, ⟨i-1, by omega⟩⟩ := by unfold prF; rw [if_neg h]
      rw [e]; unfold suF; rw [dif_pos (by simp only; omega)]
      congr 2; simp only; omega
lemma suP_in {V : Type} {nx : Equiv.Perm V} {n : V → ℕ} {hn : ∀ v, 1 ≤ n v} {v : V} {i : ℕ} (hi : i < n v) (h : i+1 < n v) : suP nx n hn ⟨v, ⟨i, hi⟩⟩ = ⟨v, ⟨i+1, h⟩⟩ := by
  show (if h : _ then _ else _) = _; rw [dif_pos h]
lemma suP_bd {V : Type} {nx : Equiv.Perm V} {n : V → ℕ} {hn : ∀ v, 1 ≤ n v} {v : V} {i : ℕ} (hi : i < n v) (h : ¬ i+1 < n v) : suP nx n hn ⟨v, ⟨i, hi⟩⟩ = ⟨nx v, ⟨0, hn _⟩⟩ := by
  show (if h : _ then _ else _) = _; rw [dif_neg h]
namespace Sys
variable {S : Star} (Y : Sys S) (θ l : ℝ)
abbrev J := Σ v, Fin (Y.n v)
variable {Y}
def U (j : Y.J) : L5 := (Y.R j.1).U j.2
def D (j : Y.J) : L5 := (Y.R j.1).D j.2
/-- facet above -/
def N (j : Y.J) : L5 := (Y.R j.1).N (j.2+1)
/-- facet below -/
def N' (j : Y.J) : L5 := (Y.R j.1).N j.2
def oo (j : Y.J) : L5 := Y.o θ l j.1
def tq (j : Y.J) : ℝ := Y.tt θ l j.1 j.2
def g (j : Y.J) : L5 := Y.gg θ l j.1 j.2
abbrev μ (j : Y.J) : ℝ := Y.b j.1^2
abbrev ν (j : Y.J) : ℝ := Y.b j.1^2/Y.k j.1^2
def xH (j : Y.J) : E2 := Y.xx j.1 (U j)
def yH (j : Y.J) : E3 := Y.yy j.1 (U j)
def xG (j : Y.J) : E2 := Y.xx j.1 (g θ l j)
def yG (j : Y.J) : E3 := Y.yy j.1 (g θ l j)
abbrev LI (j : Y.J) (P : L5) (x : E2) (y : E3) : Prop := Li (Y.A j.1) (Y.b j.1) (Y.k j.1) P x y
namespace Ok
variable {θ l} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} (H : Y.Ok M c₀ c B lam θ l hS)
include H
def su : Equiv.Perm Y.J := suP S.nx Y.n fun v => (H.blk v).n1
/-- the positions of the rung `j'` above `j` -/
theorem up_ex (h32 : B^32 ≤ lam) (j : Y.J) : ∃ s1 h1 s2 h2, Nbh (B^16) lam (μ j) (ν j) (U j) (D j) (N j) (oo θ l j) s1 h1 s2 h2 ∧ 0 < s1*(D j).b + h1 ∧
    LI j (pp (U j) s1 (D j) h1 (N j)) (xH (H.su j)) (yH (H.su j)) ∧ LI j (pp (U j) s2 (D j) h2 (N j)) (xG θ l (H.su j)) (yG θ l (H.su j)) := by
  have hl := H.hl3 h32
  have h20 : B^20 ≤ lam := (H.pB (by norm_num)).trans h32
  obtain ⟨v, i, hi⟩ := j
  by_cases h : i+1 < Y.n v
  · have e : H.su ⟨v, ⟨i, hi⟩⟩ = ⟨v, ⟨i+1, h⟩⟩ := suP_in hi h
    rw [e]
    have B0 := H.B0
    refine ⟨_, _, _, _, (H.nb_int hl v h).1, by have := (H.nb_int hl v h).1.lh1; by_contra c; push Not at c; rw [zero_mul, zero_add] at c; nlinarith [pow_pos B0 16], ?_, ?_⟩
    · show Li _ _ _ (pp ((Y.R v).U i) 0 ((Y.R v).D i) ((Y.R v).g i) ((Y.R v).N (i+1))) _ _
      rw [← (H.blk v).ok.nU i h]; exact ⟨rfl, rfl⟩
    · show Li _ _ _ (pp ((Y.R v).U i) _ ((Y.R v).D i) _ ((Y.R v).N (i+1))) _ _
      rw [← (pp_up ((H.blk v).ok.nU i h) ((H.blk v).ok.nD i h) _).1]; exact ⟨rfl, rfl⟩
  · have e : H.su ⟨v, ⟨i, hi⟩⟩ = ⟨S.nx v, ⟨0, (H.blk _).n1⟩⟩ := suP_bd hi h
    rw [e]
    obtain rfl : i = Y.n v - 1 := by omega
    have hn : Y.n v - 1 + 1 = Y.n v := by omega
    obtain ⟨t1, t2⟩ := H.tt_bd hl (S.nx v) (H.blk (S.nx v)).n1
    obtain ⟨s1, h1, a1, a2, a3, a0, a4⟩ := H.bd_up h20 v (t := 0) (by norm_num) le_rfl
    obtain ⟨s2, h2, b1, b2, b3, -, b4⟩ := H.bd_up h20 v t1 (by linarith)
    have L0 := fun t => H.Li0 (S.nx v) t
    simp only [Equiv.symm_apply_apply] at L0
    have eU : cb 1 ((Y.R (S.nx v)).U 0) 0 ((Y.R (S.nx v)).D 0) = (Y.R (S.nx v)).U 0 := by unfold cb; ext <;> simp
    have B16 : 1 ≤ B^16 := one_le_pow₀ H.B1
    have y1 := (L0 0).2; have y2 := (L0 (Y.tt θ l (S.nx v) 0)).2
    have q1 := H.pow1 a4 (L0 0) (by rw [eU]; exact H.U_pow hl (S.nx v) (H.blk (S.nx v)).n1)
    have q2 := H.pow0 b4 (L0 (Y.tt θ l (S.nx v) 0)) (H.gg0 hl (S.nx v) (H.blk (S.nx v)).n1)
    rw [y1, eU] at a4; rw [y2] at b4
    rw [← hn] at a4 b4 q1 q2
    exact ⟨s1, h1, s2, h2, ⟨a1, by nlinarith, a3, b1, by nlinarith, b3, q1, q2⟩, a0, a4, b4⟩
/-- the positions of the rung `j` below `j'` -/
theorem dn_ex (h32 : B^32 ≤ lam) (j : Y.J) : ∃ s1 h1 s2 h2, (|s1| ≤ B^16 ∧ 1 ≤ B^16*h1 ∧ h1 ≤ B^16*lam ∧ 0 < h1 - s1*(D (H.su j)).b) ∧
    Nbl (B^16) lam (μ (H.su j)) (ν (H.su j)) (U (H.su j)) (D (H.su j)) (N' (H.su j)) (oo θ l (H.su j)) s2 h2 ∧
    LI (H.su j) (pp (U (H.su j)) s1 (D (H.su j)) (-h1) (N' (H.su j))) (xH j) (yH j) ∧ LI (H.su j) (pp (U (H.su j)) s2 (D (H.su j)) (-h2) (N' (H.su j))) (xG θ l j) (yG θ l j) := by
  have hl := H.hl3 h32
  have h20 : B^20 ≤ lam := (H.pB (by norm_num)).trans h32
  obtain ⟨v, i, hi⟩ := j
  have B16 : 1 ≤ B^16 := one_le_pow₀ H.B1
  by_cases h : i+1 < Y.n v
  · have e : H.su ⟨v, ⟨i, hi⟩⟩ = ⟨v, ⟨i+1, h⟩⟩ := suP_in hi h
    rw [e]
    obtain ⟨n1, n2⟩ := H.nb_int hl v h
    refine ⟨0, (Y.R v).g i, _, _, ⟨n1.bs1, n1.lh1, n1.uh1, by have := n1.lh1; have B0 := H.B0; by_contra c; push Not at c; rw [zero_mul, sub_zero] at c; nlinarith [pow_pos B0 16]⟩, n2, ?_, ?_⟩
    · show Li _ _ _ (pp ((Y.R v).U (i+1)) 0 ((Y.R v).D (i+1)) (-(Y.R v).g i) ((Y.R v).N (i+1))) _ _
      have : pp ((Y.R v).U (i+1)) 0 ((Y.R v).D (i+1)) (-(Y.R v).g i) ((Y.R v).N (i+1)) = (Y.R v).U i := by
        rw [(H.blk v).ok.nU i h]; unfold pp; ext <;> simp only <;> ring
      rw [this]; exact ⟨rfl, rfl⟩
    · show Li _ _ _ (pp ((Y.R v).U (i+1)) _ ((Y.R v).D (i+1)) _ ((Y.R v).N (i+1))) _ _
      rw [← (pp_up ((H.blk v).ok.nU i h) ((H.blk v).ok.nD i h) _).2]; exact ⟨rfl, rfl⟩
  · have e : H.su ⟨v, ⟨i, hi⟩⟩ = ⟨S.nx v, ⟨0, (H.blk _).n1⟩⟩ := suP_bd hi h
    rw [e]
    obtain rfl : i = Y.n v - 1 := by omega
    obtain ⟨t1, t2⟩ := H.tt_bd hl v hi
    obtain ⟨s1, h1, a1, a2, a3, a0, a4⟩ := H.bd_dn h20 v (t := 0) (by norm_num) le_rfl
    obtain ⟨s2, h2, b1, b2, b3, -, b4⟩ := H.bd_dn h20 v t1 (by linarith)
    have L0 := fun t => H.Lin v t
    have eU : cb 1 ((Y.R v).U (Y.n v-1)) 0 ((Y.R v).D (Y.n v-1)) = (Y.R v).U (Y.n v-1) := by unfold cb; ext <;> simp
    have y1 := (L0 0).2; have y2 := (L0 (Y.tt θ l v (Y.n v-1))).2
    have q2 := H.pow0 b4 (L0 (Y.tt θ l v (Y.n v-1))) (H.gg0 hl v hi)
    rw [y1, eU] at a4; rw [y2] at b4
    exact ⟨s1, h1, s2, h2, ⟨a1, by nlinarith, a3, a0⟩, ⟨b1, by nlinarith, b3, q2⟩, a4, b4⟩
end Ok
end Sys
end Crumple
