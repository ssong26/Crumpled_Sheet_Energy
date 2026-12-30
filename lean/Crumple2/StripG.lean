import Crumple2.StripZ
import Crumple2.FrA
/-! # Distances to the limit line and heights in a triangle of a strip -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc Vt
namespace Casc
variable {c b l : ℝ} {S : Cas b (b^2/l^2)}
/-- row -/
def ro : Vt → ℕ
  | .E j => j | u => rw' u
def gg (n : ℕ) : ℝ := 69/32*(5/6)^n
lemma gg_pos (n) : 0 < gg n := by unfold gg; positivity
lemma gg_s (n) : gg (n+1) = 5/6 * gg n := by unfold gg; rw [pow_succ]; ring
lemma gg_0 : gg 0 = 69/32 := by unfold gg; norm_num
lemma gap_b (D : BD c b l S) (u : Vt) (h : Gd u) : gg (ro u + 1) ≤ 69/32 - (S.V u).a ∧ 69/32 - (S.V u).a ≤ 6/5 * gg (ro u) := by
  obtain ⟨s, hV⟩ := D.hV
  have x0 := D.x0
  have xA : ∀ j, S.xA (j+1) = 69/32 - gg (j+1) := fun j => by rw [S.xA_eq hV j]; unfold gg; ring
  have x1 : S.xA 1 = 69/32 - 5/6*(69/32) := by rw [xA 0, gg_s, gg_0]
  have lo : ∀ j, 69/32 - 6/5 * gg (j+1) ≤ S.xA' j := fun j => by
    rcases j with _ | j
    · rw [x0, gg_s, gg_0]; norm_num
    · have := S.wA (j+1); rw [xA, ] at this; rw [gg_s (j+1)]; linarith
  have hi : ∀ j, S.xA' j ≤ 69/32 - gg (j+1) := fun j => by
    rw [← xA]; exact (((((S.o6 j).trans (S.o1 j)).trans (S.o2 j)).trans (S.o3 j)).trans (S.o4 j)).le
  have z : ∀ {a : ℝ}, a = S.xA' 0 → gg (0+1) ≤ 69/32 - a ∧ 69/32 - a ≤ 6/5 * gg 0 := fun h => by
    rw [h, x0, gg_s, gg_0]; norm_num
  have mid : ∀ {j a}, S.xA' j ≤ a → a ≤ S.xA' (j+1) → gg (j+1+1) ≤ 69/32 - a ∧ 69/32 - a ≤ 6/5 * gg (j+1) := fun {j a} h1 h2 => by
    have := lo j; have := hi (j+1); constructor <;> linarith
  have o : ∀ j, S.xA' j < S.xC (j+1) ∧ S.xC (j+1) < S.xB (j+1) ∧ S.xB (j+1) < S.xB' (j+1) ∧ S.xB' (j+1) < S.xP (j+1) ∧ S.xP (j+1) < S.xA (j+1) ∧ S.xA (j+1) < S.xA' (j+1) := fun j =>
    ⟨S.o6 j, S.o1 j, S.o2 j, S.o3 j, S.o4 j, S.o5 j⟩
  cases u with
  | F j => exact h.elim
  | P' => exact z D.h0.P'
  | C' => exact z D.h0.C'
  | A'' => exact z D.h0.A''
  | E j => rcases j with _ | j
           · exact z ((S.aE 0).trans D.h0.E)
           · rw [S.aE]; obtain ⟨a1, a2, a3, a4, a5, a6⟩ := o j; exact mid (by linarith) (by linarith)
  | P j => rcases j with _ | j
           · exact z D.h0.P
           · rw [S.aP]; obtain ⟨a1, a2, a3, a4, a5, a6⟩ := o j; exact mid (by linarith) (by linarith)
  | C j => rcases j with _ | j
           · exact z D.h0.C
           · rw [S.aC]; obtain ⟨a1, a2, a3, a4, a5, a6⟩ := o j; exact mid (by linarith) (by linarith)
  | A j i => rcases j with _ | j
             · exact h.elim
             · rw [S.aA]; obtain ⟨a1, a2, a3, a4, a5, a6⟩ := o j; exact mid (by linarith) (by linarith)
  | B j i => rcases j with _ | j
             · exact h.elim
             · rw [S.aB]; obtain ⟨a1, a2, a3, a4, a5, a6⟩ := o j; exact mid (by linarith) (by linarith)
  | A' j i => rcases j with _ | j
              · exact z (D.h0.A' i)
              · rw [S.aA']; obtain ⟨a1, a2, a3, a4, a5, a6⟩ := o j; exact mid (by linarith) (by linarith)
  | B' j i => rcases j with _ | j
              · exact z (D.h0.B' i)
              · rw [S.aB']; obtain ⟨a1, a2, a3, a4, a5, a6⟩ := o j; exact mid (by linarith) (by linarith)
/-- heights of the vertices near the edge -/
def hC (c : ℝ) : ℝ := 2 + c⁻¹
lemma C_bd (D : BD c b l S) (hc : 0 < c) (j : ℕ) : |(S.V (C j)).b| ≤ hC c * (2^j)⁻¹ := by
  have ic : 0 < c⁻¹ := by positivity
  rcases j with _ | n
  · have := D.ht.C 0; rw [abs_le]; unfold hC; simp; constructor <;> linarith
  · obtain ⟨φ, hφ, V, hg, hG⟩ := D.vq (C (n+1)) (A (n+1) 0) (.inl ⟨by omega, rfl, .inl rfl⟩) (by simp only [rk]; omega)
    have ed : S.Ed (ph l (S.V (C (n+1)))) (ph l (S.V (A (n+1) 0))) := ⟨C (n+1), A (n+1) 0, .inl ⟨by omega, rfl, .inl rfl⟩, rfl, rfl⟩
    obtain ⟨i, -, hi⟩ := V.e2 _ ed
    have h1 := congrArg (fun z : E2 => z 1) hi
    have h2 := (V.cb.bd i).2.1
    have e1 : (V.X.q i) 1 = (S.V (C (n+1))).b + ((2:ℝ)^(n+1))⁻¹ * (V.X.S.P i).b := by
      show (V.X.A.a + V.X.A.g.symm (V.X.A.t • ph V.X.l (V.X.S.P i))) 1 = _
      rw [V.X.aw, hg, V.ht]; rfl
    simp only at h1; rw [e1] at h1
    have h3 : (ph l (S.V (A (n+1) 0))) 1 = 1/2^(n+1) := by show (S.V _).b = _; rw [S.bA]; push_cast; ring
    rw [h3] at h1
    have q : (0:ℝ) < (2^(n+1))⁻¹ := by positivity
    have a1 := mul_le_mul_of_nonneg_left (abs_le.1 h2).1 q.le
    have a2 := mul_le_mul_of_nonneg_left (abs_le.1 h2).2 q.le
    rw [one_div] at h1
    unfold hC; rw [abs_le]; constructor <;> nlinarith
lemma PE_bd (j : ℕ) : |(S.V (P j)).b| ≤ 2*(2^j)⁻¹ ∧ |(S.V (E j)).b| ≤ 2*(2^j)⁻¹ := by
  have p : (0:ℝ) < (2^j)⁻¹ := by positivity
  constructor
  · obtain ⟨y, e, h1, h2⟩ := S.hP j
    rw [e, abs_le]; rw [neg_div, div_eq_mul_inv] at h1
    constructor
    · show _ ≤ y; linarith
    · show y ≤ _; linarith
  · rw [S.hE, abs_le]; show -(2*(2^j)⁻¹) ≤ -2/2^j ∧ -2/2^j ≤ _
    rw [neg_div, div_eq_mul_inv]; constructor <;> linarith
/-- rows and heights in a triangle -/
def hD (c : ℝ) : ℝ := 4 + c⁻¹
def RoH (S : Cas b (b^2/l^2)) (c : ℝ) (n : ℕ) (m : ℝ) (u : Vt) : Prop := (ro u = n ∨ ro u = n+1) ∧ |(S.V u).b - m| ≤ hD c * (2^n)⁻¹
lemma ro_tri (D : BD c b l S) (hc : 0 < c) {u v w : Vt} (h : Tr0 u v w) : ∃ n, ∃ m : ℝ, 0 ≤ m ∧ RoH S c n m u ∧ RoH S c n m v ∧ RoH S c n m w := by
  have ic : 0 < c⁻¹ := by positivity
  have half : ∀ n : ℕ, (2^(n+1) : ℝ)⁻¹ = (2^n)⁻¹/2 := fun n => by rw [pow_succ, mul_inv]; ring
  have p : ∀ n : ℕ, (0:ℝ) < (2^n)⁻¹ := fun n => by positivity
  have up : ∀ {n k : ℕ} {x C : ℝ}, (k = n ∨ k = n+1) → C ≤ hD c → 0 ≤ C → |x| ≤ C * (2^k)⁻¹ → |x - 0| ≤ hD c * (2^n)⁻¹ := fun {n k x C} hk h1 h0 h2 => by
    rw [sub_zero]; refine h2.trans (mul_le_mul h1 ?_ (p _).le (h0.trans h1))
    rcases hk with rfl | rfl
    · exact le_rfl
    · rw [half]; linarith [p n]
  have hC0 : hC c ≤ hD c := by unfold hC hD; linarith
  have hC1 : 0 ≤ hC c := by unfold hC; linarith
  have h2 : 2 ≤ hD c := by unfold hD; linarith
  have rC : ∀ {n k}, (k = n ∨ k = n+1) → RoH S c n 0 (C k) := fun {n k} h => ⟨h, up h hC0 hC1 (C_bd D hc k)⟩
  have rP : ∀ {n k}, (k = n ∨ k = n+1) → RoH S c n 0 (P k) := fun {n k} h => ⟨h, up h h2 (by norm_num) (PE_bd k).1⟩
  have rE : ∀ {n k}, (k = n ∨ k = n+1) → RoH S c n 0 (E k) := fun {n k} h => ⟨h, up h h2 (by norm_num) (PE_bd k).2⟩
  have r0 : ∀ {t : Vt}, ro t = 0 → -2 ≤ (S.V t).b ∧ (S.V t).b < 1 → RoH S c 0 0 t := fun h k => ⟨.inl h, by
    rw [sub_zero, abs_le]; unfold hD; simp; constructor <;> linarith⟩
  have rA : ∀ (n j i : ℕ) (m : ℝ), (j+1 = n ∨ j+1 = n+1) → |(2*i+1) * (2^(j+1))⁻¹ - m| ≤ 4 * (2^n)⁻¹ → RoH S c n m (A (j+1) i) := fun n j i m h k => ⟨h, by
    rw [S.bA, div_eq_mul_inv]; exact k.trans (mul_le_mul_of_nonneg_right (by unfold hD; linarith) (p n).le)⟩
  have rA' : ∀ (n j i : ℕ) (m : ℝ), (j = n ∨ j = n+1) → |(2*i+1) * (2^j)⁻¹ - m| ≤ 4 * (2^n)⁻¹ → RoH S c n m (A' j i) := fun n j i m h k => ⟨h, by
    rw [S.bA', div_eq_mul_inv]; exact k.trans (mul_le_mul_of_nonneg_right (by unfold hD; linarith) (p n).le)⟩
  have rB : ∀ (n j i : ℕ) (m : ℝ), (j+1 = n ∨ j+1 = n+1) → |(2*i) * (2^(j+1))⁻¹ - m| ≤ 4 * (2^n)⁻¹ → RoH S c n m (B (j+1) i) := fun n j i m h k => ⟨h, by
    rw [S.bB, div_eq_mul_inv]; exact k.trans (mul_le_mul_of_nonneg_right (by unfold hD; linarith) (p n).le)⟩
  have rB' : ∀ (n j i : ℕ) (m : ℝ), (j = n ∨ j = n+1) → |(2*i) * (2^j)⁻¹ - m| ≤ 4 * (2^n)⁻¹ → RoH S c n m (B' j i) := fun n j i m h k => ⟨h, by
    rw [S.bB', div_eq_mul_inv]; exact k.trans (mul_le_mul_of_nonneg_right (by unfold hD; linarith) (p n).le)⟩
  have ab : ∀ {x y : ℝ} (n : ℕ), (∃ k : ℝ, x = k * (2^n)⁻¹ ∧ |k| ≤ 4) → |x| ≤ 4 * (2^n)⁻¹ := fun {x y} n ⟨k, e, h⟩ => by
    rw [e, abs_mul, abs_of_pos (p n)]; exact mul_le_mul_of_nonneg_right h (p n).le
  cases h
  case t1 j => exact ⟨j, 0, le_rfl, rE (by omega), rE (by omega), rP (by omega)⟩
  case t2 j => exact ⟨j, 0, le_rfl, rE (by omega), rP (by omega), rP (by omega)⟩
  case t3 j => exact ⟨j, 0, le_rfl, rP (by omega), rP (by omega), rC (by omega)⟩
  case t4 j => exact ⟨j+1, 0, le_rfl, rP (by omega), rC (by omega), rC (by omega)⟩
  case z4a => exact ⟨0, 0, le_rfl, rP (by omega), rC (by omega), r0 rfl D.ht.P'⟩
  case z4b => exact ⟨0, 0, le_rfl, r0 rfl D.ht.P', rC (by omega), rC (by omega)⟩
  case z5a => exact ⟨0, 0, le_rfl, rC (by omega), rC (by omega), r0 rfl D.ht.C'⟩
  case z5b => exact ⟨0, 0, le_rfl, r0 rfl D.ht.C', rC (by omega), rA _ _ _ _ (by omega) (by norm_num)⟩
  case z6 => exact ⟨0, 0, le_rfl, r0 rfl D.ht.C', rA _ _ _ _ (by omega) (by norm_num), r0 rfl D.ht.A''⟩
  case z7a => exact ⟨0, 0, le_rfl, r0 rfl D.ht.A'', rA _ _ _ _ (by omega) (by norm_num), rB _ _ _ _ (by omega) (by norm_num)⟩
  case z7b => exact ⟨0, 0, le_rfl, r0 rfl D.ht.A'', rB _ _ _ _ (by omega) (by norm_num), rA' _ _ _ _ (by omega) (by norm_num)⟩
  case t5 j => exact ⟨j+1, 0, le_rfl, rC (by omega), rC (by omega), rA _ _ _ _ (by omega) (by rw [half (j+1)]; have := p (j+1); rw [abs_le]; push_cast; constructor <;> linarith)⟩
  case t6 j => exact ⟨j+1, 0, le_rfl, rC (by omega), rA _ _ _ _ (by omega) (by rw [half (j+1)]; have := p (j+1); rw [abs_le]; push_cast; constructor <;> linarith),
      rA' _ _ _ _ (by omega) (by have := p (j+1); rw [abs_le]; push_cast; constructor <;> linarith)⟩
  case r1 j => exact ⟨j+1, 0, le_rfl, rC (by omega), rA' _ _ _ _ (by omega) (by have := p (j+1); rw [abs_le]; push_cast; constructor <;> linarith),
      rA _ _ _ _ (by omega) (by have := p (j+1); rw [abs_le]; push_cast; constructor <;> linarith)⟩
  case b4 j m => exact ⟨j+1, (2*m)*(2^(j+1))⁻¹, by positivity, rB _ _ _ _ (by omega) (by have := p (j+1); rw [abs_le]; push_cast; constructor <;> nlinarith), rB' _ _ _ _ (by omega) (by have := p (j+1); rw [abs_le]; push_cast; constructor <;> nlinarith), rA _ _ _ _ (by omega) (by have := p (j+1); rw [abs_le]; push_cast; constructor <;> nlinarith)⟩
  case b5 j m => exact ⟨j+1, (2*m)*(2^(j+1))⁻¹, by positivity, rB' _ _ _ _ (by omega) (by have := p (j+1); rw [abs_le]; push_cast; constructor <;> nlinarith), rA' _ _ _ _ (by omega) (by have := p (j+1); rw [abs_le]; push_cast; constructor <;> nlinarith), rA _ _ _ _ (by omega) (by have := p (j+1); rw [abs_le]; push_cast; constructor <;> nlinarith)⟩
  case b6 j m => exact ⟨j+1, (2*m)*(2^(j+1))⁻¹, by positivity, rA _ _ _ _ (by omega) (by have := p (j+1); rw [abs_le]; push_cast; constructor <;> nlinarith), rA' _ _ _ _ (by omega) (by have := p (j+1); rw [abs_le]; push_cast; constructor <;> nlinarith), rB' _ _ _ _ (by omega) (by have := p (j+1); rw [abs_le]; push_cast; constructor <;> nlinarith)⟩
  case b7 j m => exact ⟨j+1, (2*m)*(2^(j+1))⁻¹, by positivity, rA _ _ _ _ (by omega) (by have := p (j+1); rw [abs_le]; push_cast; constructor <;> nlinarith), rB' _ _ _ _ (by omega) (by have := p (j+1); rw [abs_le]; push_cast; constructor <;> nlinarith), rB _ _ _ _ (by omega) (by have := p (j+1); rw [abs_le]; push_cast; constructor <;> nlinarith)⟩
  case b1e j m => exact ⟨j, (2*m)*(2^j)⁻¹, by positivity, rB' _ _ _ _ (by omega) (by have := p j; rw [abs_le]; push_cast; constructor <;> nlinarith), rB _ _ _ _ (by omega) (by have := p j; rw [half, abs_le]; push_cast; constructor <;> nlinarith), rA _ _ _ _ (by omega) (by have := p j; rw [half, abs_le]; push_cast; constructor <;> nlinarith)⟩
  case b2e j m => exact ⟨j, (2*m)*(2^j)⁻¹, by positivity, rB' _ _ _ _ (by omega) (by have := p j; rw [abs_le]; push_cast; constructor <;> nlinarith), rA _ _ _ _ (by omega) (by have := p j; rw [half, abs_le]; push_cast; constructor <;> nlinarith), rA' _ _ _ _ (by omega) (by have := p j; rw [abs_le]; push_cast; constructor <;> nlinarith)⟩
  case b3e j m _ => exact ⟨j, (2*m)*(2^j)⁻¹, by positivity, rA' _ _ _ _ (by omega) (by have := p j; rw [abs_le]; push_cast; constructor <;> nlinarith), rA _ _ _ _ (by omega) (by have := p j; rw [half, abs_le]; push_cast; constructor <;> nlinarith), rB _ _ _ _ (by omega) (by have := p j; rw [half, abs_le]; push_cast; constructor <;> nlinarith)⟩
  case b1o j m => exact ⟨j, (2*m)*(2^j)⁻¹, by positivity, rA' _ _ _ _ (by omega) (by have := p j; rw [abs_le]; push_cast; constructor <;> nlinarith), rB _ _ _ _ (by omega) (by have := p j; rw [half, abs_le]; push_cast; constructor <;> nlinarith), rA _ _ _ _ (by omega) (by have := p j; rw [half, abs_le]; push_cast; constructor <;> nlinarith)⟩
  case b2o j m => exact ⟨j, (2*m)*(2^j)⁻¹, by positivity, rA' _ _ _ _ (by omega) (by have := p j; rw [abs_le]; push_cast; constructor <;> nlinarith), rA _ _ _ _ (by omega) (by have := p j; rw [half, abs_le]; push_cast; constructor <;> nlinarith), rB' _ _ _ _ (by omega) (by have := p j; rw [abs_le]; push_cast; constructor <;> nlinarith)⟩
  case b3o j m => exact ⟨j, (2*m)*(2^j)⁻¹, by positivity, rB' _ _ _ _ (by omega) (by have := p j; rw [abs_le]; push_cast; constructor <;> nlinarith), rA _ _ _ _ (by omega) (by have := p j; rw [half, abs_le]; push_cast; constructor <;> nlinarith), rB _ _ _ _ (by omega) (by have := p j; rw [half, abs_le]; push_cast; constructor <;> nlinarith)⟩
lemma ro_tr (D : BD c b l S) (hc : 0 < c) {u v w : Vt} (h : Tr u v w) : ∃ n, ∃ m : ℝ, 0 ≤ m ∧ RoH S c n m u ∧ RoH S c n m v ∧ RoH S c n m w := by
  rcases h with h | h | h <;> obtain ⟨n, m, a, b, c, d⟩ := ro_tri D hc h
  exacts [⟨n, m, a, b, c, d⟩, ⟨n, m, a, d, b, c⟩, ⟨n, m, a, c, d, b⟩]
lemma gg_anti {n m : ℕ} (h : n ≤ m) : gg m ≤ gg n := by unfold gg; exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (by norm_num)
/-- place of a point: row `n`, height near `m` -/
structure Sg (c l : ℝ) (n : ℕ) (m : ℝ) (p : E2) : Prop where
  g1 : l * gg (n+2) ≤ l * (69/32) - p 0
  g2 : l * (69/32) - p 0 ≤ l * (6/5 * gg n)
  h : |p 1 - m| ≤ hD c * (2^n)⁻¹
lemma Sg.of (D : BD c b l S) {n : ℕ} {m : ℝ} {u : Vt} (h : RoH S c n m u) (g : Gd u) : Sg c l n m (ph l (S.V u)) := by
  have l0 : 0 < l := by linarith [D.l1]
  obtain ⟨a, b'⟩ := gap_b D u g
  have k1 : gg (n+2) ≤ gg (ro u + 1) := gg_anti (by rcases h.1 with e | e <;> omega)
  have k2 : gg (ro u) ≤ gg n := gg_anti (by rcases h.1 with e | e <;> omega)
  have e : (ph l (S.V u)) 0 = l * (S.V u).a := rfl
  refine ⟨?_, ?_, h.2⟩
  · rw [e, ← mul_sub]; exact mul_le_mul_of_nonneg_left (by linarith) l0.le
  · rw [e, ← mul_sub]; exact mul_le_mul_of_nonneg_left (by linarith) l0.le
lemma Sg.comb {n : ℕ} {m : ℝ} {x y z : E2} (hx : Sg c l n m x) (hy : Sg c l n m y) (hz : Sg c l n m z) {α β γ : ℝ} (a : 0 ≤ α) (b' : 0 ≤ β) (c' : 0 ≤ γ) (s : α + β + γ = 1) :
    Sg c l n m (α • x + β • y + γ • z) := by
  obtain rfl : α = 1 - β - γ := by linarith
  have e : ∀ i, ((1-β-γ) • x + β • y + γ • z : E2) i = (1-β-γ) * x i + β * y i + γ * z i := fun i => by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; nlinarith [mul_le_mul_of_nonneg_left hx.g1 a, mul_le_mul_of_nonneg_left hy.g1 b', mul_le_mul_of_nonneg_left hz.g1 c']
  · rw [e]; nlinarith [mul_le_mul_of_nonneg_left hx.g2 a, mul_le_mul_of_nonneg_left hy.g2 b', mul_le_mul_of_nonneg_left hz.g2 c']
  · rw [e, abs_le]
    obtain ⟨x1, x2⟩ := abs_le.1 hx.h; obtain ⟨y1, y2⟩ := abs_le.1 hy.h; obtain ⟨z1, z2⟩ := abs_le.1 hz.h
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left x1 a, mul_le_mul_of_nonneg_left y1 b', mul_le_mul_of_nonneg_left z1 c']
    · nlinarith [mul_le_mul_of_nonneg_left x2 a, mul_le_mul_of_nonneg_left y2 b', mul_le_mul_of_nonneg_left z2 c']
lemma TL_sg (D : BD c b l S) (hc : 0 < c) {M : ℕ} {x y z : E2} (h : S.TL M x y z) : ∃ n, ∃ m : ℝ, 0 ≤ m ∧ m ≤ 2*M ∧ Sg c l n m x ∧ Sg c l n m y ∧ Sg c l n m z := by
  obtain ⟨u, v, w, f, o, ⟨h1, h2, h3⟩, rfl, rfl, rfl⟩ := h
  obtain ⟨n, m, m0, a, b', c'⟩ := ro_tr D hc f
  obtain ⟨g1, g2, g3⟩ := Tr_F f
  have key : ∀ {u : Vt}, RoH S c n m u → (S.V u).b ≤ 2*M-1 → RoH S c n (min m (2*M)) u := fun {u} k r => ⟨k.1, by
    rcases le_total m (2*M) with q | q
    · rw [min_eq_left q]; exact k.2
    · rw [min_eq_right q]; refine le_trans ?_ k.2
      rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]; linarith⟩
  exact ⟨n, min m (2*M), le_min m0 (by positivity), min_le_right _ _, .of D (key a h1) g1, .of D (key b' h2) g2, .of D (key c' h3) g3⟩
lemma Sg.rfl {n : ℕ} {m : ℝ} {p : E2} {M : ℝ} (h : Sg c l n m (rflP M p)) : Sg c l n (2*M-m) p :=
  ⟨h.g1, h.g2, by have := h.h; rwa [show (rflP M p) 1 = 2*M - p 1 from _root_.rfl, show 2*M - p 1 - m = -(p 1 - (2*M-m)) by ring, abs_neg] at this⟩
lemma TB_sg (D : BD c b l S) (hc : 0 < c) {M : ℕ} {x y z : E2} (h : S.TB M x y z) : ∃ n, ∃ m : ℝ, 0 ≤ m ∧ m ≤ 2*M ∧ Sg c l n m x ∧ Sg c l n m y ∧ Sg c l n m z := by
  rcases h with h | h
  · exact TL_sg D hc h
  · obtain ⟨n, m, m0, m1, a, b', c'⟩ := TL_sg D hc h
    exact ⟨n, 2*M-m, by linarith, by linarith, c'.rfl, b'.rfl, a.rfl⟩
lemma Sg.sh {n : ℕ} {m y : ℝ} {p : E2} (h : Sg c l n m (p - pt 0 y)) : Sg c l n (m+y) p := by
  have e0 : (p - pt 0 y) 0 = p 0 := by simp [pt]
  have e1 : (p - pt 0 y) 1 = p 1 - y := by simp [pt]
  have a := h.g1; have b := h.g2; have c := h.h; rw [e0] at a b; rw [e1, sub_sub, add_comm y] at c
  exact ⟨a, b, c⟩
lemma row_le {n r : ℕ} (h : gg n ≤ 6/5 * gg r) : r ≤ n + 1 := by
  by_contra k; push Not at k
  have a := gg_anti (show n+2 ≤ r by omega); have := gg_pos n; rw [gg_s, gg_s] at a; linarith
end Casc
section strip
variable {c : ℝ} {M : ℕ} {φ l : ℝ} {S : Cas (φ/(8*M)) ((φ/(8*M))^2/l^2)}
variable (P : SP c M φ l S)
include P
lemma Yk_wd (k : Fin 3) : -Prof.WW M φ ≤ Yk M φ k ∧ Yk M φ k + 2*Nk M k ≤ Prof.WW M φ := by
  have m := P.M0; have d := P.d6
  fin_cases k <;> simp [Nk, Yk, Prof.WW] <;> constructor <;> linarith
theorem TS_sg (hc : 0 < c) {x y z : E2} (h : TS M φ l S x y z) : ∃ n, ∃ m : ℝ, |m| ≤ Prof.WW M φ ∧ Sg c l n m x ∧ Sg c l n m y ∧ Sg c l n m z := by
  obtain ⟨k, h⟩ := h
  obtain ⟨n, m, m0, m1, a, b, c'⟩ := TB_sg P.bd hc h
  obtain ⟨y0, y1⟩ := Yk_wd P k
  exact ⟨n, m + Yk M φ k, abs_le.2 ⟨by linarith, by linarith⟩, a.sh, b.sh, c'.sh⟩
end strip
end Crumple
