import Crumple2.Scl
/-! # The vertices at the edge of the hole -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL
lemma Lad.lcell {κ : Type*} {nx : Equiv.Perm κ} {G H h : κ → E2} (L : Lad nx G H h) (k : κ) (i : Fin 3) {α β γ : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (c : 0 ≤ γ) (s : α + β + γ = 1) :
    α • (Lad.lv nx G H k i).1 + β • (Lad.lv nx G H k i).2.1 + γ • (Lad.lv nx G H k i).2.2 ∈ cell (Lad.ed nx G H h (k, i.castSucc)) :=
  (L.loc_l ⟨α, β, γ, a, b, c, s, rfl, rfl⟩).c
lemma Lad.lcell1 {κ : Type*} {nx : Equiv.Perm κ} {G H h : κ → E2} (L : Lad nx G H h) (k : κ) (i : Fin 3) :
    (Lad.lv nx G H k i).1 ∈ cell (Lad.ed nx G H h (k, i.castSucc)) ∧ (Lad.lv nx G H k i).2.1 ∈ cell (Lad.ed nx G H h (k, i.castSucc)) ∧ (Lad.lv nx G H k i).2.2 ∈ cell (Lad.ed nx G H h (k, i.castSucc)) := by
  have a := L.lcell k i (α := 1) (β := 0) (γ := 0) (by norm_num) le_rfl le_rfl (by norm_num)
  have b := L.lcell k i (α := 0) (β := 1) (γ := 0) le_rfl (by norm_num) le_rfl (by norm_num)
  have c := L.lcell k i (α := 0) (β := 0) (γ := 1) le_rfl le_rfl (by norm_num) (by norm_num)
  simp only [one_smul, zero_smul, add_zero, zero_add] at a b c
  exact ⟨a, b, c⟩
/-- a chart with the linear part of `A`, at the point `x`, `y`, of size `t` -/
def Sim.mv (A : Sim) {t : ℝ} (t0 : 0 < t) (x : E2) (y : E3) : Sim := ⟨t, t0, A.g, x, A.G, y⟩
lemma Sim.mv_x (A : Sim) {τ : ℝ} (t0 : 0 < τ) (k : ℝ) (P g : L5) (y : E3) : (A.mv t0 (A.zinv (ph k g)) y).zinv (ph k (sc (A.t/τ) (sb P g))) = A.zinv (ph k P) := by
  unfold Sim.zinv Sim.mv; simp only
  rw [ph_sc, ph_sb, smul_smul, mul_div_cancel₀ _ t0.ne', smul_sub, map_sub]; abel
lemma Sim.mv_y (A : Sim) {τ : ℝ} (t0 : 0 < τ) (b k : ℝ) (P g : L5) (x : E2) : (A.mv t0 x (A.t • A.G (sp b k g))).b + τ • (A.mv t0 x (A.t • A.G (sp b k g))).G (sp b k (sc (A.t/τ) (sb P g))) = A.t • A.G (sp b k P) := by
  unfold Sim.mv; simp only
  rw [sp_sc, sp_sb, map_smul, smul_smul, mul_div_cancel₀ _ t0.ne', map_sub, smul_sub]; abel
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {H : Y.Ok M c₀ c B lam θ l hS} {K : E2 → E3} {A F : Y.J → AI}
section
variable (θ l)
/-- the five rays at an edge point -/
def QG (j : Y.J) (s1 h1 s2 h2 s4 h4 : ℝ) : Fin 5 → L5 := gQ (D j) (N j) (N' j) (sc (Y.A j.1).t (g θ l j)) (sc (Y.A j.1).t (oo θ l j)) ((Y.A j.1).t*(-tq θ l j)) ((Y.A j.1).t*(s1 - tq θ l j)) ((Y.A j.1).t*h1)
  ((Y.A j.1).t*(s2 - tq θ l j)) ((Y.A j.1).t*h2) ((Y.A j.1).t*(s4 - tq θ l j)) ((Y.A j.1).t*h4)
def AG (j : Y.J) : Sim := (Y.A j.1).mv one_pos (xG θ l j) (yG θ l j)
end
lemma pp_g (U D N : L5) (s h t : ℝ) : cb (s-t) D h N = sb (pp U s D h N) (cb 1 U t D) := by unfold cb sb pp; ext <;> simp only <;> ring
lemma QG_eq (j : Y.J) (s1 h1 s2 h2 s4 h4 : ℝ) (i : Fin 5) : QG θ l j s1 h1 s2 h2 s4 h4 i = sc (Y.A j.1).t (sb ((![U j, pp (U j) s1 (D j) h1 (N j), pp (U j) s2 (D j) h2 (N j), oo θ l j, pp (U j) s4 (D j) (-h4) (N' j)] : Fin 5 → L5) i) (g θ l j)) := by
  unfold QG; rw [gQ_sc]; congr 1
  have e : g θ l j = cb 1 (U j) (tq θ l j) (D j) := rfl
  fin_cases i
  · show cb _ (D j) 0 (N j) = sb (U j) (g θ l j)
    rw [e]; unfold cb sb; ext <;> simp only <;> ring
  · show cb _ (D j) _ (N j) = _; rw [pp_g (U j)]; rfl
  · show cb _ (D j) _ (N j) = _; rw [pp_g (U j)]; rfl
  · rfl
  · show cb _ (D j) _ (N' j) = _; rw [pp_g (U j)]; rfl
/-- the ends of the five rays -/
def qG (H : Y.Ok M c₀ c B lam θ l hS) (j : Y.J) : Fin 5 → E2 := ![xH j, xH (H.su j), xG θ l (H.su j), 0, xG θ l (H.su.symm j)]
section
variable (hL : Big B lam) (Q : Glu H K A F)
include hL Q
lemma Glu.K0 (j : Y.J) : K 0 = lam • sp θ l Y.C := (Q.k0 j _ ((H.lad hL).lcell1 j 0).1).trans (Q.A0 j).1
lemma Glu.KG (j : Y.J) : K (xG θ l j) = yG θ l j := (Q.k0 j _ ((H.lad hL).lcell1 j 0).2.1).trans (Q.A0 j).2.1
lemma Glu.KH (j : Y.J) : K (xH j) = yH j := (Q.k1 j _ ((H.lad hL).lcell1 j 1).2.1).trans (Q.F0 j).2.1
end
lemma xx_o (H : Y.Ok M c₀ c B lam θ l hS) (j : Y.J) : Y.xx j.1 (oo θ l j) = 0 := by
  unfold xx Sim.zinv; rw [(H.fr j.1).a]
  have : ph (Y.k j.1) (oo θ l j) = 0 := by unfold oo Sys.o oL ph; ext i; fin_cases i <;> simp [pt]
  rw [this]; simp
lemma AG_q (j : Y.J) {s1 h1 s2 h2 s3 h3 s4 h4 : ℝ} (P : At θ l B lam j (H.su j) (H.su.symm j) s1 h1 s2 h2 s3 h3 s4 h4) (i : Fin 5) :
    (AG θ l j).zinv (ph (Y.k j.1) (QG θ l j s1 h1 s2 h2 s4 h4 i)) = qG H j i := by
  rw [QG_eq]
  have := (Y.A j.1).mv_x one_pos (Y.k j.1) ((![U j, pp (U j) s1 (D j) h1 (N j), pp (U j) s2 (D j) h2 (N j), oo θ l j, pp (U j) s4 (D j) (-h4) (N' j)] : Fin 5 → L5) i) (g θ l j) (yG θ l j)
  rw [div_one] at this
  refine this.trans ?_
  fin_cases i
  exacts [rfl, P.uH.1.symm, P.uG.1.symm, xx_o H j, P.dG.1.symm]
lemma AG_y (hL : Big B lam) (Q : Glu H K A F) (j : Y.J) {s1 h1 s2 h2 s3 h3 s4 h4 : ℝ} (P : At θ l B lam j (H.su j) (H.su.symm j) s1 h1 s2 h2 s3 h3 s4 h4) (i : Fin 5) :
    K (qG H j i) = (AG θ l j).b + (AG θ l j).t • (AG θ l j).G (sp (Y.b j.1) (Y.k j.1) (QG θ l j s1 h1 s2 h2 s4 h4 i)) := by
  rw [QG_eq]
  have := (Y.A j.1).mv_y one_pos (Y.b j.1) (Y.k j.1) ((![U j, pp (U j) s1 (D j) h1 (N j), pp (U j) s2 (D j) h2 (N j), oo θ l j, pp (U j) s4 (D j) (-h4) (N' j)] : Fin 5 → L5) i) (g θ l j) (xG θ l j)
  rw [div_one] at this
  refine Eq.trans ?_ this.symm
  fin_cases i
  exacts [Q.KH hL j, (Q.KH hL _).trans P.uH.2, (Q.KG hL _).trans P.uG.2, (Q.K0 hL j).trans (H.oC j.1), (Q.KG hL _).trans P.dG.2]
lemma Ok.grs (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (j : Y.J) {s1 h1 s2 h2 s3 h3 s4 h4 : ℝ} (P : At θ l B lam j (H.su j) (H.su.symm j) s1 h1 s2 h2 s3 h3 s4 h4) :
    GR (rr j) (G1 B*B^2) (Lg B lam) (μ j) (ν j) (D j) (N j) (N' j) (sc (Y.A j.1).t (g θ l j)) (sc (Y.A j.1).t (oo θ l j)) ((Y.A j.1).t*(-tq θ l j)) ((Y.A j.1).t*(s1 - tq θ l j)) ((Y.A j.1).t*h1)
      ((Y.A j.1).t*(s2 - tq θ l j)) ((Y.A j.1).t*h2) ((Y.A j.1).t*(s4 - tq θ l j)) ((Y.A j.1).t*h4) := by
  refine P.gr.scl H.B1 (H.fr j.1).t0 (H.fr j.1).t1 ?_
  have B0 := H.B0; have B1 := H.B1
  unfold G1 Lg; rw [le_div_iff₀ (by positivity)]
  calc (B^128*B^2)^60*B^16 = B^7816 := by rw [← pow_add, ← pow_mul, ← pow_add]
    _ ≤ B^8000 := pow_le_pow_right₀ B1 (by norm_num)
    _ ≤ _ := hL.h
lemma fin5_2 (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide
/-- the vertex -/
def VG (hL : Big B lam) (Q : Glu H K A F) (j : Y.J) {s1 h1 s2 h2 s3 h3 s4 h4 : ℝ} (P : At θ l B lam j (H.su j) (H.su.symm j) s1 h1 s2 h2 s3 h3 s4 h4) : VxE K (ST H) (xG θ l j) where
  A := AG θ l j
  S := stq (gre (rr j)) (QG θ l j s1 h1 s2 h2 s4 h4)
  θ := Y.b j.1
  l := Y.k j.1
  θ0 := (H.blk j.1).b0
  l0 := H.k0 j.1
  ne := ⟨(0 : Fin 5)⟩
  ar := fun v => lt_of_lt_of_le (by have := Lgp H.B0 H.lam0; positivity) ((gst_mg (H.grs hL j P) (H.blk j.1).b1 (H.blk j.1).k1).ar v)
  inj := inj5 fun v => lt_of_lt_of_le (by have := Lgp H.B0 H.lam0; positivity) ((gst_mg (H.grs hL j P) (H.blk j.1).b1 (H.blk j.1).k1).ar v)
  aw := rfl
  bw := (Q.KG hL j).symm
  hq := fun i => (congrArg K (AG_q j P i)).trans (AG_y hL Q j P i)
  tri := fun (i : Fin 5) => by
    show ST H _ ((AG θ l j).zinv (ph (Y.k j.1) (QG θ l j s1 h1 s2 h2 s4 h4 i))) ((AG θ l j).zinv (ph (Y.k j.1) (QG θ l j s1 h1 s2 h2 s4 h4 (i+1))))
    rw [AG_q j P, AG_q j P]
    have sp := H.su.apply_symm_apply j
    fin_cases i
    · exact .inl ⟨j, 1, .inl ⟨rfl, rfl, rfl⟩⟩
    · exact .inl ⟨j, 2, .inl ⟨rfl, rfl, rfl⟩⟩
    · exact .inl ⟨j, 0, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
    · refine .inl ⟨H.su.symm j, 0, .inr (.inr ⟨?_, rfl, rfl⟩)⟩
      show xG θ l j = xG θ l (H.su (H.su.symm j)); rw [sp]
    · refine .inl ⟨H.su.symm j, 2, .inr (.inr ⟨?_, rfl, ?_⟩)⟩
      · show xG θ l j = xG θ l (H.su (H.su.symm j)); rw [sp]
      · show xH j = xH (H.su (H.su.symm j)); rw [sp]
end Sys
end Crumple
