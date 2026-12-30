import Crumple2.SurK
/-! # The triangles of a block -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL Vt

/-- the triangles of a block: coherent, to the right of the edge of the hole, between the first and the last rung -/
structure BT (k : ℝ) (K : E2 → E3) (T : E2 → E2 → E2 → Prop) (n : ℕ) (R : RL) : Prop where
  G : TgE K T
  lo : ∀ {x y z}, T x y z → k/8 ≤ x 0 ∧ (R.U 0).b ≤ x 1 ∧ x 1 ≤ (R.U (n-1)).b
  rot : ∀ {x y z}, T x y z → T y z x
  n2 : ∀ {x y z}, T x y z → 2 ≤ n
  gap : ∀ p : E2, p 0 = k/8 → ∀ {x y z}, T x y z → ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 → p = α • x + β • y + γ • z →
    ∃ i, i+1 < n ∧ (R.r i ∨ R.r (i+1)) ∧ (R.U i).b ≤ p 1 ∧ p 1 ≤ (R.U (i+1)).b
lemma bt_flat (k : ℝ) (K : E2 → E3) (n : ℕ) (R : RL) : BT k K (fun _ _ _ => False) n R :=
  ⟨⟨fun h => h.elim, fun h => h.elim, fun h => h.elim⟩, fun h => h.elim, fun h => h.elim, fun h => h.elim, fun _ _ _ _ _ h => h.elim⟩
lemma dIVT {f : ℕ → ℝ} {y : ℝ} : ∀ m, 0 < m → f 0 ≤ y → y ≤ f m → ∃ i < m, f i ≤ y ∧ y ≤ f (i+1)
  | 0, h, _, _ => absurd h (lt_irrefl _)
  | m+1, _, h0, h1 => by
    by_cases c : f m ≤ y
    · exact ⟨m, by omega, c, h1⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact absurd h0 c
      · obtain ⟨i, a, b⟩ := dIVT m hm h0 (not_le.1 c).le; exact ⟨i, by omega, b⟩
def Gd : Vt → Prop
  | .F _ => False | .A 0 _ => False | .B 0 _ => False | _ => True
lemma b_ge {b l : ℝ} {S : Cas b (b^2/l^2)} (H : Ht S) (u : Vt) (h : Gd u) : -2 ≤ (S.V u).b := by
  cases u with
  | F j => exact h.elim
  | P j => exact (Cas.PE j).1.1
  | E j => exact (Cas.PE j).2.1
  | C j => exact (H.C j).1
  | P' => exact H.P'.1
  | C' => exact H.C'.1
  | A'' => exact H.A''.1
  | A j i => rcases j with _ | j
             · exact h.elim
             · rw [S.bA]; have : (0:ℝ) ≤ (2*i+1)/2^(j+1) := by positivity
               linarith
  | A' j i => rw [S.bA']; have : (0:ℝ) ≤ (2*i+1)/2^j := by positivity
              linarith
  | B j i => rcases j with _ | j
             · exact h.elim
             · rw [S.bB]; have : (0:ℝ) ≤ (2*i)/2^(j+1) := by positivity
               linarith
  | B' j i => rw [S.bB']; have : (0:ℝ) ≤ (2*i)/2^j := by positivity
              linarith
lemma Tr_F {u v w : Vt} (h : Tr u v w) : Gd u ∧ Gd v ∧ Gd w := by
  rcases h with h | h | h <;> cases h <;> exact ⟨trivial, trivial, trivial⟩
lemma TB_b {c b l : ℝ} {S : Cas b (b^2/l^2)} (D : BD c b l S) {M : ℕ} (hM : 2 ≤ M) {x y z : E2} (h : S.TB M x y z) : l/8 ≤ x 0 ∧ -2 ≤ x 1 ∧ x 1 ≤ 2*M+2 := by
  rcases h with h | h
  · obtain ⟨-, -, -, g, -⟩ := Cas.TL_v D hM h
    obtain ⟨u, v, w, f, o, hh, rfl, -⟩ := h
    exact ⟨g, b_ge D.ht u (Tr_F f).1, by have := hh.1; show (S.V u).b ≤ _; linarith⟩
  · obtain ⟨-, -, -, -, -, g⟩ := Cas.TL_v D hM h
    obtain ⟨u, v, w, f, o, hh, -, -, e⟩ := h
    have q := congrArg (fun z : E2 => z 1) e; change 2*(M:ℝ) - x 1 = (S.V w).b at q
    have := b_ge D.ht w (Tr_F f).2.2
    exact ⟨g, by linarith [hh.2.2], by linarith⟩
section
variable {c : ℝ} {M : ℕ} {φ k : ℝ} {S : Cas (φ/(8*M)) ((φ/(8*M))^2/k^2)} (P : SP c M φ k S) (L : LowS (φ/(8*M)) k S)
lemma benr (N : ℕ) {i : ℕ} (h : 0 < i) (h' : i < 2*N+10) : (benL S N).r i := by
  show (if i < 2*N+5 then (i ≠ 0) else 7-1-(i+1-(2*N+5)) ≠ 0)
  split_ifs <;> omega
/-- number of the first rung of a bend -/
def of0 (M : ℕ) : Fin 3 → ℕ := ![0, 2*Nk M 0+11, 2*Nk M 0+11+(2*Nk M 1+11)]
lemma ZL_of (j : Fin 3) {i : ℕ} (h : i < 2*Nk M j+11) : of0 M j + i < nZ M ∧ (ZL M φ k S).U (of0 M j + i) = (sL M φ k S j).U i ∧ ((ZL M φ k S).r (of0 M j + i) ↔ (sL M φ k S j).r i) := by
  fin_cases j
  · refine ⟨by simp [of0, nZ] at *; omega, ?_, ?_⟩ <;> simp [of0] at * <;> simp [ZL, jn, h]
  · refine ⟨by simp [of0, nZ] at *; omega, ?_, ?_⟩ <;> simp [of0] at * <;> simp [ZL, jn, h]
  · have e1 : ¬ (2*Nk M 0+11+(2*Nk M 1+11) + i < 2*Nk M 0+11) := by omega
    have e2 : ¬ (2*Nk M 0+11+(2*Nk M 1+11) + i - (2*Nk M 0+11) < 2*Nk M 1+11) := by omega
    have e3 : 2*Nk M 0+11+(2*Nk M 1+11) + i - (2*Nk M 0+11) - (2*Nk M 1+11) = i := by omega
    refine ⟨by show 2*Nk M 0+11+(2*Nk M 1+11) + i < _; change i < 2*Nk M 2+11 at h; unfold nZ; omega, ?_, ?_⟩
    · show (if 2*Nk M 0+11+(2*Nk M 1+11) + i < 2*Nk M 0+11 then _ else if 2*Nk M 0+11+(2*Nk M 1+11) + i - (2*Nk M 0+11) < 2*Nk M 1+11 then _ else (sL M φ k S 2).U (2*Nk M 0+11+(2*Nk M 1+11) + i - (2*Nk M 0+11) - (2*Nk M 1+11))) = _
      rw [if_neg e1, if_neg e2, e3]; rfl
    · show (if 2*Nk M 0+11+(2*Nk M 1+11) + i < 2*Nk M 0+11 then _ else if 2*Nk M 0+11+(2*Nk M 1+11) + i - (2*Nk M 0+11) < 2*Nk M 1+11 then _ else (sL M φ k S 2).r (2*Nk M 0+11+(2*Nk M 1+11) + i - (2*Nk M 0+11) - (2*Nk M 1+11))) ↔ _
      rw [if_neg e1, if_neg e2, e3]; rfl
include P L
theorem bt_strip : BT k (KZ M φ k S) (TS M φ k S) (nZ M) (ZL M φ k S) := by
  have hN : ∀ j, 2 ≤ Nk M j := fun j => by have := P.M23; fin_cases j <;> simp [Nk] <;> omega
  have H := ZL_ok P L
  have zz : ∀ j (x : E2), (SB M φ j).z x = x - pt 0 (Yk M φ j) := fun j x => by rw [SB_z]; ext i; fin_cases i <;> simp [pt]
  have tb : ∀ {j x y z}, S.TB (Nk M j) (x - pt 0 (Yk M φ j)) (y - pt 0 (Yk M φ j)) (z - pt 0 (Yk M φ j)) → k/8 ≤ x 0 ∧ Yk M φ j - 2 ≤ x 1 ∧ x 1 ≤ Yk M φ j + 2*Nk M j + 2 := fun {j x y z} h => by
    obtain ⟨a, b, c⟩ := TB_b P.bd (hN j) h
    simp [pt] at a b c; exact ⟨a, by linarith, by linarith⟩
  have cv : ∀ {j x y z}, S.TB (Nk M j) (x - pt 0 (Yk M φ j)) (y - pt 0 (Yk M φ j)) (z - pt 0 (Yk M φ j)) → ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      Yk M φ j - 2 ≤ (α • x + β • y + γ • z) 1 ∧ (α • x + β • y + γ • z) 1 ≤ Yk M φ j + 2*Nk M j + 2 := fun {j x y z} h α β γ a b c s => by
    obtain ⟨-, a1, a2⟩ := tb h; obtain ⟨-, b1, b2⟩ := tb (Cas.TB_rot h); obtain ⟨-, c1, c2⟩ := tb (Cas.TB_rot (Cas.TB_rot h))
    have e : (α • x + β • y + γ • z) 1 = α * x 1 + β * y 1 + γ * z 1 := by simp
    rw [e]; obtain rfl : α = 1 - β - γ := by linarith
    constructor <;> nlinarith
  have bd : ∀ {j} {x : E2}, Yk M φ j - 2 ≤ x 1 → x 1 ≤ Yk M φ j + 2*Nk M j + 2 → x ∈ Bd M φ j := fun h h' => ⟨by linarith, by linarith⟩
  have GG : ∀ j, TgE ((SB M φ j).act (S.KB (Nk M j))) fun x y z => S.TB (Nk M j) (x - pt 0 (Yk M φ j)) (y - pt 0 (Yk M φ j)) (z - pt 0 (Yk M φ j)) := fun j => by
    have := (Cas.TB_tge P.bd (hN j)).act (SB M φ j); simp only [zz] at this; exact this
  have rot : ∀ {x y z}, TS M φ k S x y z → TS M φ k S y z x := fun ⟨j, h⟩ => ⟨j, Cas.TB_rot h⟩
  have kv : ∀ {j x y z}, S.TB (Nk M j) (x - pt 0 (Yk M φ j)) (y - pt 0 (Yk M φ j)) (z - pt 0 (Yk M φ j)) → KZ M φ k S x = (SB M φ j).act (S.KB (Nk M j)) x := fun h =>
    P.KS_band (bd (tb h).2.1 (tb h).2.2)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, rot, fun _ => by unfold nZ; omega, ?_⟩
  · rintro x y z ⟨j, h⟩ α β γ a b c s
    obtain ⟨c1, c2⟩ := cv h α β γ a b c s
    rw [P.KS_band (bd c1 c2), kv h, kv (Cas.TB_rot h), kv (Cas.TB_rot (Cas.TB_rot h))]
    exact (GG j).aff h α β γ a b c s
  · rintro x y z x' y' z' ⟨j, h⟩ ⟨j', h'⟩ α β γ α' β' γ' a b c s a' b' c' s' e
    obtain ⟨c1, c2⟩ := cv h α β γ a b c s
    obtain ⟨d1, d2⟩ := cv h' α' β' γ' a' b' c' s'
    have := P.band_uniq (bd c1 c2) (e ▸ bd d1 d2)
    subst this
    exact (GG j).coh h h' α β γ α' β' γ' a b c s a' b' c' s' e
  · rintro x y z ⟨j, h⟩
    rw [kv h, kv (Cas.TB_rot h), kv (Cas.TB_rot (Cas.TB_rot h))]; exact (GG j).ed h
  · rintro x y z ⟨j, h⟩
    obtain ⟨a, b, c⟩ := tb h
    have q0 := ZL_of (φ := φ) (S := S) j (i := 0) (by omega); have q1 := ZL_of (φ := φ) (S := S) j (i := 2*Nk M j+10) (by omega)
    rw [sL_first P L] at q0; rw [sL_last P L] at q1
    refine ⟨a, ?_, ?_⟩
    · have := H.mono_b (Nat.zero_le (of0 M j + 0)) q0.1; rw [q0.2.1] at this; exact this.trans b
    · have := H.mono_b (i := of0 M j + (2*Nk M j+10)) (j := nZ M - 1) (by have := q1.1; omega) (by have := q1.1; omega); rw [q1.2.1] at this; exact c.trans this
  · rintro p p0 x y z ⟨j, h⟩ α β γ a b c s rfl
    obtain ⟨c1, c2⟩ := cv h α β γ a b c s
    obtain ⟨i, hi, i1, i2⟩ := dIVT (f := fun i => ((sL M φ k S j).U i).b) (y := (α • x + β • y + γ • z) 1) (2*Nk M j+10) (by omega) (by rw [sL_first P L]; exact c1) (by rw [sL_last P L]; exact c2)
    have q := ZL_of (φ := φ) (S := S) j (i := i) (by omega); have q' := ZL_of (φ := φ) (S := S) j (i := i+1) (by omega)
    refine ⟨of0 M j + i, q'.1, ?_, by rw [q.2.1]; exact i1, by rw [add_assoc (of0 M j) i 1, q'.2.1]; exact i2⟩
    rcases Nat.eq_zero_or_pos i with z | z
    · right; rw [add_assoc, q'.2.2]; exact benr _ (by omega) (by omega)
    · left; rw [q.2.2]; exact benr _ z hi
end
end Crumple
