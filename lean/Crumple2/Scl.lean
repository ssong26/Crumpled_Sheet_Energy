import Crumple2.LineOf
import Crumple2.NbJ
/-! # Change of the size of the chart at a vertex -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Crumple.Star Casc
def sc (ρ : ℝ) (P : L5) : L5 := ⟨ρ*P.a, ρ*P.b, ρ*P.X, ρ*P.Y, ρ*P.Z⟩
lemma ph_sc (l ρ : ℝ) (P : L5) : ph l (sc ρ P) = ρ • ph l P := by ext i; fin_cases i <;> simp [ph, pt, sc]; ring
lemma sp_sc (θ l ρ : ℝ) (P : L5) : sp θ l (sc ρ P) = ρ • sp θ l P := by ext i; fin_cases i <;> simp [sp, sc] <;> ring
lemma ph_sb (l : ℝ) (P Q : L5) : ph l (sb P Q) = ph l P - ph l Q := by ext i; fin_cases i <;> simp [ph, pt, sb]; ring
lemma sp_sb (θ l : ℝ) (P Q : L5) : sp θ l (sb P Q) = sp θ l P - sp θ l Q := by ext i; fin_cases i <;> simp [sp, sb] <;> ring
lemma sc_cb (ρ s h : ℝ) (D N : L5) : sc ρ (cb s D h N) = cb (ρ*s) D (ρ*h) N := by unfold sc cb; ext <;> simp only <;> ring
lemma sc_sb (ρ : ℝ) (P Q : L5) : sb (sc ρ P) (sc ρ Q) = sc ρ (sb P Q) := by unfold sc sb; ext <;> simp only <;> ring
lemma bf_sc (μ ν ρ : ℝ) (P Q : L5) : bf μ ν P (sc ρ Q) = ρ * bf μ ν P Q := by unfold bf sc; simp only; ring
lemma bf_sc' (μ ν ρ : ℝ) (P Q : L5) : bf μ ν (sc ρ P) (sc ρ Q) = ρ^2 * bf μ ν P Q := by unfold bf sc; simp only; ring
lemma Ob.scl {B b lam ρ x : ℝ} {k j : ℕ} (hB : 1 ≤ B) (hb : 1 ≤ b) (hl : 1 ≤ lam) (r0 : 0 ≤ ρ) (r1 : ρ ≤ 1) (h : Ob B lam k j x) : Ob (B*b^2) lam k j (ρ*x) := by
  unfold Ob at *
  have : B ≤ B*b^2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hb)
  rw [abs_mul, abs_of_nonneg r0]
  calc ρ*|x| ≤ 1*|x| := by gcongr
    _ = |x| := one_mul _
    _ ≤ B^k*lam^j := h
    _ ≤ _ := by gcongr
theorem GR.scl {r : Prop} {B lam μ ν b ρ : ℝ} {D N N' g o : L5} {s s1 h1 s2 h2 s4 h4 : ℝ} (H : GR r B lam μ ν D N N' g o s s1 h1 s2 h2 s4 h4)
    (hb : 1 ≤ b) (r0 : 1 ≤ b*ρ) (r1 : ρ ≤ 1) (lb : (B*b^2)^60 ≤ lam) : GR r (B*b^2) lam μ ν D N N' (sc ρ g) (sc ρ o) (ρ*s) (ρ*s1) (ρ*h1) (ρ*s2) (ρ*h2) (ρ*s4) (ρ*h4) := by
  have b1 := H.B1; have l1 := H.l1
  have ρ0 : 0 < ρ := by by_contra c; push Not at c; nlinarith
  have O : ∀ {k j x}, Ob B lam k j x → Ob (B*b^2) lam k j (ρ*x) := fun h => h.scl b1 hb l1 ρ0.le r1
  have hB : B ≤ B*b^2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hb)
  have O1 : ∀ {k j x}, Ob B lam k j x → Ob (B*b^2) lam k j x := fun h => by have := h.scl b1 hb l1 zero_le_one le_rfl; rwa [one_mul] at this
  have L1 : ∀ {k j P}, Lb B lam k j P → Lb (B*b^2) lam k j P := fun h => ⟨O1 h.1, O1 h.2.1, O1 h.2.2.1, O1 h.2.2.2.1, O1 h.2.2.2.2⟩
  have L : ∀ {k j P}, Lb B lam k j P → Lb (B*b^2) lam k j (sc ρ P) := fun h => ⟨O h.1, O h.2.1, O h.2.2.1, O h.2.2.2.1, O h.2.2.2.2⟩
  have u1 : ∀ {x y : ℝ}, 0 ≤ x → x ≤ B*y → x ≤ (B*b^2)*(ρ*y) := fun {x y} x0 h => by
    have h0 : 0 ≤ B*y := x0.trans h
    calc x ≤ B*y := h
      _ ≤ (b*(b*ρ))*(B*y) := le_mul_of_one_le_left h0 (one_le_mul_of_one_le_of_one_le hb r0)
      _ = _ := by ring
  have u2 : ∀ {x y : ℝ}, 0 ≤ x → x ≤ B*y → x ≤ (B*b^2)*(ρ^2*y) := fun {x y} x0 h => by
    have h0 : 0 ≤ B*y := x0.trans h
    calc x ≤ B*y := h
      _ ≤ ((b*ρ)*(b*ρ))*(B*y) := le_mul_of_one_le_left h0 (one_le_mul_of_one_le_of_one_le r0 r0)
      _ = _ := by ring
  have u3 : ∀ {x : ℝ}, 1 ≤ B*x → 1 ≤ (B*b^2)*x := fun {x} h => by
    have : 0 < x := by by_contra c; push Not at c; nlinarith
    exact h.trans (by gcongr)
  have l0 : 0 ≤ lam := by linarith
  have F1 : ∀ F : L5, Ft μ F (sc ρ o) = ρ * Ft μ F o := fun F => by unfold Ft sc; simp only; ring
  have F2 : ∀ F : L5, Fn μ F (sc ρ o) = ρ * Fn μ F o := fun F => by unfold Fn sc; simp only; ring
  exact {
    B2 := H.B2.trans hB
    lb := lb
    μ0 := H.μ0, μ1 := H.μ1, ν0 := H.ν0, ν1 := H.ν1, Da := H.Da, Na := H.Na, Nb := H.Nb, Na' := H.Na', Nb' := H.Nb'
    bD := L1 H.bD, bN := L1 H.bN, bN' := L1 H.bN', bg := L H.bg
    qD := H.qD, qN := H.qN, qN' := H.qN', DN := H.DN, DN' := H.DN'
    ga := u1 zero_le_one H.ga
    oa := by show ρ*o.a = 0; rw [H.oa, mul_zero]
    ob := by show ρ*o.b = 0; rw [H.ob, mul_zero]
    oX := u1 (by positivity) H.oX
    oX' := by
      show ρ*o.X ≤ _
      have X0 : 0 ≤ o.X := by have := H.oX; by_contra c; push Not at c; have : 0 ≤ lam^2 := by positivity
                              nlinarith
      calc ρ*o.X ≤ 1*o.X := by gcongr
        _ ≤ B*lam^2 := by rw [one_mul]; exact H.oX'
        _ ≤ _ := by gcongr
    oY := O H.oY, oZ := O H.oZ
    qo := by rw [sc_sb, bf_sc', H.qo, mul_zero]
    t1 := by rw [F1, abs_mul, abs_of_pos ρ0]; exact u1 l0 H.t1
    t2 := by rw [F1, abs_mul, abs_of_pos ρ0]; exact u1 l0 H.t2
    n1 := by rw [F2, abs_mul, abs_of_pos ρ0]; exact u1 l0 H.n1
    n2 := by rw [F2, abs_mul, abs_of_pos ρ0]; exact u1 l0 H.n2
    s0 := u1 zero_le_one H.s0
    sB := O H.sB, s1B := O H.s1B
    h10 := u1 zero_le_one H.h10, h1B := O H.h1B
    h20 := u1 zero_le_one H.h20, h2B := O H.h2B
    h40 := u1 zero_le_one H.h40, h4B := O H.h4B
    e2 := by rw [sc_sb, bf_sc, bf_sc]; linear_combination ρ^2 * H.e2
    e4 := by rw [sc_sb, bf_sc, bf_sc]; linear_combination ρ^2 * H.e4
    p1 := by
      rw [sc_sb, bf_sc, bf_sc]; have := u2 (by positivity) H.p1; refine this.trans (le_of_eq ?_); ring
    fl := H.fl
    f1 := fun h => u3 (H.f1 h)
    f2 := fun h => u3 (H.f2 h) }
lemma gQ_sc (ρ : ℝ) (D N N' g o : L5) (s s1 h1 s2 h2 s4 h4 : ℝ) (i : Fin 5) :
    gQ D N N' (sc ρ g) (sc ρ o) (ρ*s) (ρ*s1) (ρ*h1) (ρ*s2) (ρ*h2) (ρ*s4) (ρ*h4) i = sc ρ (gQ D N N' g o s s1 h1 s2 h2 s4 h4 i) := by
  fin_cases i
  · show cb (ρ*s) D 0 N = sc ρ (cb s D 0 N); rw [sc_cb, mul_zero]
  · show cb _ _ _ _ = sc ρ (cb _ _ _ _); rw [sc_cb]
  · show cb _ _ _ _ = sc ρ (cb _ _ _ _); rw [sc_cb]
  · exact sc_sb _ _ _
  · show cb _ _ _ _ = sc ρ (cb _ _ _ _); rw [sc_cb, mul_neg]
lemma inj5 {P : Fin 5 → L5} (ar : ∀ i, 0 < d2 (P i) (P (i+1))) (u v : Fin 5) (a : (P u).a = (P v).a) (b : (P u).b = (P v).b) : u = v := by
  have k1 : ∀ i, ¬ ((P i).a = (P (i+1)).a ∧ (P i).b = (P (i+1)).b) := fun i ⟨h, h'⟩ => by
    have := ar i; unfold d2 at this; rw [h, h'] at this; linarith
  have k2 : ∀ i, ¬ ((P i).a = (P (i+1+1)).a ∧ (P i).b = (P (i+1+1)).b) := fun i ⟨h, h'⟩ => by
    have := ar i; have t := ar (i+1); unfold d2 at this t; rw [← h, ← h'] at t; linarith
  have c : ∀ u v : Fin 5, u = v ∨ v = u+1 ∨ u = v+1 ∨ v = u+1+1 ∨ u = v+1+1 := by decide
  rcases c u v with h | rfl | rfl | rfl | rfl
  exacts [h, (k1 _ ⟨a, b⟩).elim, (k1 _ ⟨a.symm, b.symm⟩).elim, (k2 _ ⟨a, b⟩).elim, (k2 _ ⟨a.symm, b.symm⟩).elim]
end Crumple
