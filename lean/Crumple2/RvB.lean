import Crumple2.RvL
import Crumple2.StripC
/-! # Edges at the left ends; the whole strip -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc Vt
/-- edges starting at the left are the edges of the rungs -/
def LE (l : ℝ) (E : E2 → E2 → Prop) (n : ℕ) (L : RL) : Prop := ∀ x y, E x y → x 0 ≤ l/8 →
  ∃ i < n, L.r i ∧ x = ph l (L.U i) ∧ y = ph l (pp (L.U i) (L.w i) (L.D i) 0 (L.N i))
namespace RL
def rv (n : ℕ) (L : RL) : RL := ⟨fun i => ng (L.U (n-1-i)), fun i => ng (L.D (n-1-i)), fun i => nn2 (L.N (n-i)), fun i => L.w (n-1-i), fun i => L.g (n-2-i), fun i => L.m (n-2-i),
  fun i => L.r (n-1-i), fun i => L.qb (n-1-i), fun i => L.qa (n-1-i)⟩
def rt (b s ψ y v z : ℝ) (L : RL) : RL := ⟨fun i => tr y v z (ro b s ψ (L.U i)), fun i => ro b s ψ (L.D i), fun i => ro b s ψ (L.N i), L.w, L.g, L.m, L.r, L.qa, L.qb⟩
end RL
namespace RV
variable {b l : ℝ} {Rg Rg' : E2 → Prop} {K K' : E2 → E3} {E E' : E2 → E2 → Prop} {n n' : ℕ} {L L₁ L₂ : RL}
theorem trunc (H : RV b l Rg K E n L) (h : n' ≤ n) : RV b l Rg K E n' L :=
  ⟨fun i q => H.kw i (by omega), fun i q => H.ka i (by omega), fun i p q => H.kb i p (by omega), fun i q => H.e i (by omega)⟩
theorem mono (H : RV b l Rg K E n L) (hR : ∀ x, Rg x → Rg' x) (hE : ∀ x y, E x y → E' x y) : RV b l Rg' K E' n L :=
  ⟨fun i q r => (H.kw i q r).imp_left (hR _), fun i q r s h g => (H.ka i q r s h g).imp_left (hR _), fun i p q r s h g => (H.kb i p q r s h g).imp_left (hR _), fun i q r => hE _ _ (H.e i q r)⟩
theorem rv (H : RV b l Rg K E n L) : RV b l (fun x => Rg (r2 x)) (fun x => r3 (K (r2 x))) (fun x y => E (r2 x) (r2 y)) n (L.rv n) := by
  have key : ∀ U s D h N, Rg (ph l (pp U s D (-h) N)) ∧ K (ph l (pp U s D (-h) N)) = sp b l (pp U s D (-h) N) →
      Rg (r2 (ph l (pp (ng U) s (ng D) h (nn2 N)))) ∧ r3 (K (r2 (ph l (pp (ng U) s (ng D) h (nn2 N))))) = sp b l (pp (ng U) s (ng D) h (nn2 N)) := fun U s D h N g => by
    rw [pp_ng, ph_ng, r2_r2, sp_ng]; exact ⟨g.1, by rw [g.2]⟩
  refine ⟨fun i q r => key _ _ _ _ _ ?_, fun i q r s h g => key _ _ _ _ _ ?_, fun i p q r s h g => key _ _ _ _ _ ?_, fun i q r => ?_⟩
  · rw [neg_zero, pp_0 _ _ _ _ (L.N (n-1-i))]; exact H.kw _ (by omega) r
  · rw [show n-(i+1) = n-1-i by omega]; exact H.kb _ (by omega) (by omega) r _ _ g
  · rw [neg_neg, show n-i = n-1-i+1 by omega]; exact H.ka _ (by omega) r _ _ g
  · show E (r2 (ph l (ng _))) (r2 (ph l (pp (ng _) _ (ng _) 0 (nn2 _))))
    rw [pp_ng, ph_ng, ph_ng, r2_r2, r2_r2, neg_zero, pp_0 _ _ _ _ (L.N (n-1-i))]; exact H.e _ (by omega) r
theorem rt (H : RV b l Rg K E n L) (b0 : b ≠ 0) {s ψ y v z : ℝ} (hR : ∀ x, Rg x → Rg' (x + pt 0 y)) (hK : ∀ x, Rg x → K' (x + pt 0 y) = !₂[0, y+b^2*v, b*z] + rS s ψ (K x))
    (hE : ∀ p q, E p q → E' (p + pt 0 y) (q + pt 0 y)) : RV b l Rg' K' E' n (L.rt b s ψ y v z) := by
  have key : ∀ U t D h N, Rg (ph l (pp U t D h N)) ∧ K (ph l (pp U t D h N)) = sp b l (pp U t D h N) →
      Rg' (ph l (pp (tr y v z (ro b s ψ U)) t (ro b s ψ D) h (ro b s ψ N))) ∧ K' (ph l (pp (tr y v z (ro b s ψ U)) t (ro b s ψ D) h (ro b s ψ N))) = sp b l (pp (tr y v z (ro b s ψ U)) t (ro b s ψ D) h (ro b s ψ N)) := fun U t D h N g => by
    rw [pp_ro, ph_ro, sp_ro b0]; exact ⟨hR _ g.1, by rw [hK _ g.1, g.2]⟩
  refine ⟨fun i q r => key _ _ _ _ _ (H.kw i q r), fun i q r s h g => key _ _ _ _ _ (H.ka i q r s h g), fun i p q r s h g => key _ _ _ _ _ (H.kb i p q r s h g), fun i q r => ?_⟩
  show E' (ph l (tr y v z (ro b s ψ _))) (ph l (pp (tr y v z (ro b s ψ _)) _ (ro b s ψ _) 0 (ro b s ψ _)))
  rw [pp_ro, ph_ro, ph_ro]; exact hE _ _ (H.e i q r)
theorem gl {n₁ n₂ : ℕ} (H₁ : RV b l Rg K E n₁ L₁) (H₂ : RV b l Rg K E n₂ L₂) (h₁ : 2 ≤ n₁) (h₂ : 2 ≤ n₂) (eU : L₁.U (n₁-1) = L₂.U 0) (eD : L₁.D (n₁-1) = L₂.D 0)
    (eN' : L₁.N n₁ = L₂.N 1) (er : L₁.r (n₁-1) = L₂.r 0) : RV b l Rg K E (n₁+n₂-1) (RL.gl n₁ L₁ L₂) := by
  refine ⟨fun i q r => ?_, fun i q r s h g => ?_, fun i p q r s h g => ?_, fun i q r => ?_⟩
  · simp only [RL.gl] at *
    by_cases h : i < n₁
    · simp only [if_pos h, if_pos h.le] at *; exact H₁.kw i h r
    · simp only [if_neg h] at *; rw [pp_0 _ _ _ _ (L₂.N (i+1-n₁))]; exact H₂.kw _ (by omega) r
  · simp only [RL.gl] at *
    by_cases h : i+1 < n₁
    · simp only [if_pos h, if_pos h.le, if_pos (show i < n₁ by omega)] at *; exact H₁.ka i h r _ _ g
    · rcases Nat.lt_or_ge i n₁ with h' | h'
      · obtain rfl : i = n₁-1 := by omega
        rw [if_neg h, show n₁-1+1-n₁ = 0 by omega] at g; rw [if_pos h', er] at r
        rw [if_pos h', if_pos h', if_pos (by omega), show n₁-1+1 = n₁ by omega, eU, eD, eN']
        exact H₂.ka 0 (by omega) r _ _ g
      · simp only [if_neg h, if_neg (show ¬ i < n₁ by omega), if_neg (show ¬ i+1 ≤ n₁ by omega)] at *
        rw [show i+1+1-n₁ = i+1-n₁+1 by omega]; exact H₂.ka _ (by omega) r _ _ g
  · simp only [RL.gl] at *
    by_cases h : i < n₁
    · simp only [if_pos h, if_pos h.le] at *; exact H₁.kb i p h r _ _ g
    · simp only [if_neg h] at *
      have : (if i ≤ n₁ then L₁.N i else L₂.N (i+1-n₁)) = L₂.N (i+1-n₁) := by
        split_ifs with h'
        · obtain rfl : i = n₁ := by omega
          rw [eN']; congr 1; omega
        · rfl
      rw [this]; exact H₂.kb _ (by omega) (by omega) r _ _ g
  · simp only [RL.gl] at *
    by_cases h : i < n₁
    · simp only [if_pos h, if_pos h.le] at *; exact H₁.e i h r
    · simp only [if_neg h] at *; rw [pp_0 _ _ _ _ (L₂.N (i+1-n₁))]; exact H₂.e _ (by omega) r
theorem jn {n₁ n₂ : ℕ} {g m : ℝ} (H₁ : RV b l Rg K E n₁ L₁) (H₂ : RV b l Rg K E n₂ L₂) (r1 : ¬ L₁.r (n₁-1)) (r2 : ¬ L₂.r 0) : RV b l Rg K E (n₁+n₂) (RL.jn n₁ g m L₁ L₂) := by
  refine ⟨fun i q r => ?_, fun i q r s h g => ?_, fun i p q r s h g => ?_, fun i q r => ?_⟩
  · simp only [RL.jn] at *
    by_cases h : i < n₁
    · simp only [if_pos h, if_pos h.le] at *; exact H₁.kw i h r
    · simp only [if_neg h] at *; rw [pp_0 _ _ _ _ (L₂.N (i-n₁))]; exact H₂.kw _ (by omega) r
  · simp only [RL.jn] at *
    by_cases h : i < n₁
    · simp only [if_pos h, if_pos (show i+1 ≤ n₁ by omega)] at *
      refine H₁.ka i ?_ r _ _ g
      by_contra k; obtain rfl : i = n₁-1 := by omega
      exact r1 r
    · simp only [if_neg h, if_neg (show ¬ i+1 ≤ n₁ by omega)] at *
      rw [show i+1-n₁ = i-n₁+1 by omega]; exact H₂.ka _ (by omega) r _ _ g
  · simp only [RL.jn] at *
    by_cases h : i < n₁
    · simp only [if_pos h, if_pos h.le] at *; exact H₁.kb i p h r _ _ g
    · simp only [if_neg h] at *
      have : i ≠ n₁ := by rintro rfl; rw [Nat.sub_self] at r; exact r2 r
      rw [if_neg (by omega)]; exact H₂.kb _ (by omega) (by omega) r _ _ g
  · simp only [RL.jn] at *
    by_cases h : i < n₁
    · simp only [if_pos h, if_pos h.le] at *; exact H₁.e i h r
    · simp only [if_neg h] at *; rw [pp_0 _ _ _ _ (L₂.N (i-n₁))]; exact H₂.e _ (by omega) r
end RV
namespace LE
variable {l : ℝ} {E E₁ E₂ : E2 → E2 → Prop} {n : ℕ} {L L₁ L₂ : RL}
theorem jn {n₁ n₂ : ℕ} {g m : ℝ} (H₁ : LE l E₁ n₁ L₁) (H₂ : LE l E₂ n₂ L₂) : LE l (fun x y => E₁ x y ∨ E₂ x y) (n₁+n₂) (RL.jn n₁ g m L₁ L₂) := by
  rintro x y (h | h) hx
  · obtain ⟨i, hi, r, e1, e2⟩ := H₁ x y h hx
    refine ⟨i, by omega, ?_⟩; simp only [RL.jn, if_pos hi, if_pos hi.le]; exact ⟨r, e1, e2⟩
  · obtain ⟨i, hi, r, e1, e2⟩ := H₂ x y h hx
    refine ⟨n₁+i, by omega, ?_⟩; simp only [RL.jn, if_neg (show ¬ n₁+i < n₁ by omega), Nat.add_sub_cancel_left]
    exact ⟨r, e1, e2.trans (congrArg (ph l) (pp_0 _ _ _ _ _))⟩
theorem rt (H : LE l E n L) (b s ψ y v z : ℝ) : LE l (fun p q => E (p - pt 0 y) (q - pt 0 y)) n (L.rt b s ψ y v z) := by
  intro p q h hx
  obtain ⟨i, hi, r, e1, e2⟩ := H _ _ h (by simpa [pt] using hx)
  refine ⟨i, hi, r, ?_, ?_⟩
  · show _ = ph l (tr _ _ _ (ro _ _ _ _)); rw [ph_ro, ← e1]; abel
  · show _ = ph l (pp (tr _ _ _ (ro _ _ _ _)) _ (ro _ _ _ _) 0 (ro _ _ _ _)); rw [pp_ro, ph_ro]; exact (sub_add_cancel _ _).symm.trans (congrArg (· + pt 0 y) e2)
end LE
namespace Casc
variable {c b l : ℝ} {S : Cas b (b^2/l^2)}
lemma xx (D : BD c b l S) : ∀ j, 1/8 < S.xC (j+1) ∧ 1/8 < S.xB (j+1) ∧ 1/8 < S.xB' (j+1) ∧ 1/8 < S.xP (j+1) ∧ 1/8 < S.xA (j+1) ∧ 1/8 < S.xA' (j+1) := by
  have h : ∀ j, 1/8 ≤ S.xA' j → 1/8 < S.xC (j+1) ∧ 1/8 < S.xB (j+1) ∧ 1/8 < S.xB' (j+1) ∧ 1/8 < S.xP (j+1) ∧ 1/8 < S.xA (j+1) ∧ 1/8 < S.xA' (j+1) := fun j h => by
    have a := S.o6 j; have a1 := S.o1 j; have a2 := S.o2 j; have a3 := S.o3 j; have a4 := S.o4 j; have a5 := S.o5 j
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  intro j
  induction j with
  | zero => exact h 0 D.x0.ge
  | succ j ih => exact h _ ih.2.2.2.2.2.le
lemma eV_right (D : BD c b l S) {u v : Vt} (h : eV u v) : 1/8 < (S.V v).a := by
  have X := xx D
  cases u <;> cases v <;> simp only [eV] at h
  case P.P j j' => subst h; rw [S.aP]; exact (X j).2.2.2.1
  case P.C j j' => obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
                   rw [S.aC]; exact (X n).1
  case P'.C => subst h; rw [S.aC]; exact (X 0).1
  case C.C => subst h; rw [S.aC]; exact (X _).1
  case C.A j j' i => obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
                     rw [S.aA]; exact (X n).2.2.2.2.1
  case C.A' j j' i => obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
                      rw [S.aA']; exact (X n).2.2.2.2.2
  case C'.A j' i => obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
                    rw [S.aA]; exact (X n).2.2.2.2.1
  case A''.A j' i => obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
                     rw [S.aA]; exact (X n).2.2.2.2.1
  case A'.A j i j' i' => obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
                         rw [S.aA]; exact (X n).2.2.2.2.1
  case A.B j i j' i' => obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
                        rw [S.aB]; exact (X n).2.1
  case A.B' j i j' i' => obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
                         rw [S.aB']; exact (X n).2.2.1
  case A'.B' j i j' i' => obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
                          rw [S.aB']; exact (X n).2.2.1
  case B.B' j i j' i' => obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
                         rw [S.aB']; exact (X n).2.2.1
  case A'.B j i j' i' => obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
                         rw [S.aB]; exact (X n).2.1
  case B'.B j i j' i' => obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
                         rw [S.aB]; exact (X n).2.1
lemma eV_left (D : BD c b l S) {u v : Vt} (h : eV u v) (ha : (S.V u).a ≤ 1/8) : ∃ i, i ≠ 0 ∧ u = Lf i ∧ v = Rt i := by
  have X := xx D
  cases u <;> cases v <;> simp only [eV] at h
  case P.P j j' => subst h; rcases j with _ | j
                   · exact ⟨1, by omega, rfl, rfl⟩
                   · rw [S.aP] at ha; linarith [(X j).2.2.2.1]
  case P.C j j' => obtain ⟨n, rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
                   rw [S.aP] at ha; linarith [(X n).2.2.2.1]
  case P'.C => subst h; exact ⟨2, by omega, rfl, rfl⟩
  case C.C j j' => subst h; rcases j with _ | j
                   · exact ⟨3, by omega, rfl, rfl⟩
                   · rw [S.aC] at ha; linarith [(X j).1]
  case C.A j j' i => obtain ⟨n, rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
                     rw [S.aC] at ha; linarith [(X n).1]
  case C.A' j j' i => obtain ⟨n, rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
                      rw [S.aC] at ha; linarith [(X n).1]
  case C'.A j' i => obtain ⟨rfl, rfl⟩ := h; exact ⟨4, by omega, rfl, rfl⟩
  case A''.A j' i => obtain ⟨rfl, rfl⟩ := h; exact ⟨5, by omega, rfl, rfl⟩
  case A'.A j i j' i' => obtain ⟨n, rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
                         rw [S.aA'] at ha; linarith [(X n).2.2.2.2.2]
  case A.B j i j' i' => obtain ⟨n, rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
                        rw [S.aA] at ha; linarith [(X n).2.2.2.2.1]
  case A.B' j i j' i' => obtain ⟨n, rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
                         rw [S.aA] at ha; linarith [(X n).2.2.2.2.1]
  case A'.B' j i j' i' => obtain ⟨n, rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
                          rw [S.aA'] at ha; linarith [(X n).2.2.2.2.2]
  case B.B' j i j' i' => obtain ⟨n, rfl⟩ : ∃ n, j = n+1 := ⟨j-1, by omega⟩
                         rw [S.aB] at ha; linarith [(X n).2.1]
  case A'.B j i j' i' =>
    obtain ⟨rfl, rfl⟩ := h
    rcases j with _ | j
    · exact ⟨2*i+6, by omega, by simp [Lf], rfl⟩
    · rw [S.aA'] at ha; linarith [(X j).2.2.2.2.2]
  case B'.B j i j' i' =>
    obtain ⟨rfl, rfl, k⟩ := h
    obtain ⟨i, rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
    rcases j with _ | j
    · refine ⟨2*i+1+6, by omega, ?_, rfl⟩
      simp [Lf, Nat.add_mod]; omega
    · rw [S.aB'] at ha; linarith [(X j).2.2.1]
lemma EL_left (D : BD c b l S) (L : LowS b l S) {M : ℕ} {x y : E2} (h : S.EL M x y) (hx : x 0 ≤ l/8) :
    ∃ i < 2*M+5, i ≠ 0 ∧ x = ph l (S.V (Lf i)) ∧ y = ph l (S.V (Rt i)) := by
  obtain ⟨u, v, e, ⟨h1, -⟩, rfl, rfl⟩ := h
  have l0 : 0 < l := by linarith [D.l1]
  have ha : (S.V u).a ≤ 1/8 := by
    change l * (S.V u).a ≤ l/8 at hx; by_contra k; push Not at k; nlinarith
  rcases e with e | e
  · obtain ⟨i, i0, rfl, rfl⟩ := eV_left D e ha
    refine ⟨i, ?_, i0, rfl, rfl⟩
    rcases Nat.lt_or_ge i 6 with h | h
    · by_contra k
      obtain rfl : M = 0 := by omega
      · have := abs_le.1 (L.near_lt (i := i) (by omega))
        interval_cases i <;> simp only [Ul] at this <;> push_cast at h1 <;> linarith [this.1]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [L.gU] at h1; change (j:ℝ)+1 ≤ _ at h1
      have : (j:ℝ)+2 ≤ 2*M := by linarith
      have : j+2 ≤ 2*M := by exact_mod_cast this
      omega
  · exact absurd ha (not_le.2 (eV_right D e))
/-- the upper left ends -/
lemma EB_left (D : BD c b l S) (L : LowS b l S) {M : ℕ} : LE l (S.EB M) (2*M+11) (benL S M) := by
  have hW : ∀ i N, pp (S.V (Lf i)) ((S.V (Rt i)).a - (S.V (Lf i)).a) (cD (S.V (Lf i)) (S.V (Rt i))) 0 N = S.V (Rt i) := fun i N => pp_W (L.q4 i).p.ne' N
  -- a rung of the lower half
  have low : ∀ i < 2*M+5, i ≠ 0 → ∃ k < 2*M+11, (benL S M).r k ∧ ph l (S.V (Lf i)) = ph l ((benL S M).U k) ∧
      ph l (S.V (Rt i)) = ph l (pp ((benL S M).U k) ((benL S M).w k) ((benL S M).D k) 0 ((benL S M).N k)) := fun i hi i0 => by
    refine ⟨i, by omega, ?_, ?_, ?_⟩ <;> simp only [benL, RL.gl, if_pos hi]
    · exact i0
    · rfl
    · exact congrArg _ (hW i _).symm
  rintro x y (h | h) hx
  · obtain ⟨i, hi, i0, rfl, rfl⟩ := EL_left D L h hx
    exact low i hi i0
  · obtain ⟨i, hi, i0, e1, e2⟩ := EL_left D L h (by exact hx)
    have e1 := congrArg (rflP M) e1; have e2 := congrArg (rflP M) e2
    rw [rflP_rflP] at e1 e2
    rcases Nat.lt_or_ge i 6 with h6 | h6
    · refine ⟨2*M+10-i, by omega, ?_⟩
      have g : ¬ (2*M+10-i < 2*M+5) := by omega
      have g' : 7-1-(2*M+10-i+1-(2*M+5)) = i := by omega
      simp only [benL, RL.gl, if_neg g, upL, g']
      refine ⟨i0, ?_, ?_⟩
      · rw [e1, ph_ro, ph_ng, r2_rfl]; rfl
      · rw [e2, pp_0 _ _ _ _ (ro b (-1) (2*M*b) (Crumple.nn2 (pl 0 1))), pp_ro, pp_ng, neg_zero, ph_ro, ph_ng, r2_rfl]
        exact congrArg (fun z => rflP M (ph l z)) (hW i _).symm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h6
      obtain ⟨x', -, hx'⟩ := L.gW
      have r : ∀ (r a : ℝ), rflP M (ph l (gr b r a ((j:ℝ)+1))) = ph l (gr b r a (((2*M-2-j:ℕ):ℝ)+1)) := fun r a => by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast
        unfold rflP ph gr; ext i; fin_cases i <;> simp [pt]; ring
      obtain ⟨k, k1, k2, k3, k4⟩ := low (2*M-2-j+6) (by omega) (by omega)
      refine ⟨k, k1, k2, ?_, ?_⟩
      · rw [← k3, e1, L.gU, L.gU]; exact r _ _
      · rw [← k4, e2]
        show rflP M (ph l (S.V (B 1 (j+1)))) = ph l (S.V (B 1 (2*M-2-j+1)))
        rw [hx', hx']; have := r (ρr b) x'; push_cast at this ⊢; exact this
theorem ben_rv (D : BD c b l S) (L : LowS b l S) {M : ℕ} (hM : 2 ≤ M) : RV b l (Rg l M) (S.KB M) (S.EB M) (2*M+11) (benL S M) := by
  have b0 := L.b0.ne'
  have H := low_rv D L hM
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
  have U : RV b l (Rg l M) (S.KB M) (S.EB M) 7 (upL S M) := by
    refine ((H.trunc (n' := 7) (by omega)).rv).rt b0 (s := -1) (ψ := 2*M*b) (y := 2*M) (v := (sin (2*M*b)/b - 2*M)/b^2) (z := (1-cos (2*M*b))/b^2) ?_ ?_ ?_
    · rintro x ⟨h1, h2, h3⟩
      have h1 : l/8 ≤ x 0 := h1
      have h2 : -2 ≤ -(x 1) := h2
      have h3 : -(x 1) ≤ 2*M+2 := h3
      refine ⟨by simpa [pt] using h1, ?_, ?_⟩ <;> simp [pt] <;> linarith
    · rintro x ⟨h1, -, -⟩
      have := Cas.KB_sym D (M := M) (by omega) (z := r2 x) h1
      rw [← r2_rfl, r2_r2, rflS_rS b0] at this; exact this
    · intro p q h
      have := Cas.EB_sym.2 h
      rwa [← r2_rfl, ← r2_rfl, r2_r2, r2_r2] at this
  obtain ⟨j, rfl⟩ : ∃ j, M = j+2 := ⟨M-2, by omega⟩
  have e : 2*(j+2)+5-1 = (2*j+2)+6 := by omega
  have e' : 2*(j+2)+5 = (2*j+2)+6+1 := by omega
  have N0 : ∀ i, (lowL S).N (i+1) = cN (S.V (Lf i)) (S.V (Lf (i+1))) := fun _ => rfl
  refine RV.gl H U (by omega) (by omega) ?_ ?_ ?_ ?_
  · rw [e]; show S.V (Lf (2*j+2+6)) = tr _ _ _ (ro _ _ _ (ng (S.V (Lf 6))))
    rw [L.U6, L.gU, ro_gr b0]; congr 1; push_cast; ring
  · rw [e]; show cD (S.V (Lf (2*j+2+6))) (S.V (Rt (2*j+2+6))) = ro _ _ _ (ng (cD (S.V (Lf (0+6))) (S.V (Rt (0+6)))))
    rw [L.gD, L.gD, ro_e]
  · rw [e', N0, L.gNN]
    show _ = ro _ _ _ (Crumple.nn2 (cN (S.V (Lf 5)) (S.V (Lf 6))))
    rw [L.N6 D.l1, ro_gN b0]; congr 1; push_cast; ring
  · rw [e]; show ((2*j+2+6 ≠ 0) = (6 ≠ 0)); simp
end Casc
section strip
variable {c : ℝ} {M : ℕ} {φ l : ℝ} {S : Cas (φ/(8*M)) ((φ/(8*M))^2/l^2)}
/-- the edges of the strip -/
def EZ (M : ℕ) (φ l : ℝ) (S : Cas (φ/(8*M)) ((φ/(8*M))^2/l^2)) (x y : E2) : Prop := ∃ k, S.EB (Nk M k) (x - pt 0 (Yk M φ k)) (y - pt 0 (Yk M φ k))
variable (P : SP c M φ l S) (L : LowS (φ/(8*M)) l S)
include P L
/-- near bend `k` the map of the strip is the moved bend -/
lemma KZ_loc (k : Fin 3) {x : E2} (h : Rg l (Nk M k) x) : KZ M φ l S (x + pt 0 (Yk M φ k)) =
    !₂[0, Yk M φ k+(φ/(8*M))^2*((Prof.gx M φ (Yk M φ k) - Yk M φ k)/(φ/(8*M))^2), φ/(8*M)*(Prof.gz M φ (Yk M φ k)/(φ/(8*M)))] + rS (bsg (sk k)) (pk φ k) (S.KB (Nk M k) x) := by
  have b0 := P.bd.b0
  have m0 : (M:ℝ) ≠ 0 := by have := P.M0; positivity
  have f0 := P.φ0.ne'
  rw [P.KS_band (k := k) (by show (x 1 + Yk M φ k) ∈ Icc _ _; constructor <;> linarith [h.2.1, h.2.2]), SB_act]
  have e : pt ((x + pt 0 (Yk M φ k)) 0) ((x + pt 0 (Yk M φ k)) 1 - Yk M φ k) = x := by ext i; fin_cases i <;> simp [pt]
  rw [e, Gs_apply]; congr 1
  ext i; fin_cases i
  · simp
  · simp; field_simp; ring
  · simp; field_simp
theorem sL_rv (k : Fin 3) : RV (φ/(8*M)) l (fun _ => True) (KZ M φ l S) (EZ M φ l S) (2*Nk M k+11) (sL M φ l S k) := by
  have hN : 2 ≤ Nk M k := by have := P.M23; fin_cases k <;> simp [Nk] <;> omega
  exact (ben_rv P.bd L hN).rt P.bd.b0.ne' (fun _ _ => trivial) (fun x hx => KZ_loc P L k hx) (fun p q h => ⟨k, by simpa using h⟩)
theorem ZL_rv : RV (φ/(8*M)) l (fun _ => True) (KZ M φ l S) (EZ M φ l S) (nZ M) (ZL M φ l S) := by
  have r0 := fun k => (sL_D0 L k).2.2
  have r1 := fun k => (sL_DE L k rfl).2.2
  refine RV.jn (sL_rv P L 0) (RV.jn (sL_rv P L 1) (sL_rv P L 2) (r1 1) (r0 2)) (r1 0) ?_
  exact fun h => r0 1 ((jn0 (by omega)).2.2.2.1 h)
theorem ZL_le : LE l (EZ M φ l S) (nZ M) (ZL M φ l S) := by
  have h := fun k => (EB_left P.bd L (M := Nk M k)).rt (φ/(8*M)) (bsg (sk k)) (pk φ k) (Yk M φ k) ((Prof.gx M φ (Yk M φ k) - Yk M φ k)/(φ/(8*M))^2) (Prof.gz M φ (Yk M φ k)/(φ/(8*M)))
  have := (h 0).jn (g := gp M φ 0 1) (m := 2*d0 S) ((h 1).jn (g := gp M φ 1 2) (m := 2*d0 S) (h 2))
  rintro x y ⟨k, hk⟩ hx
  refine this x y ?_ hx
  fin_cases k
  exacts [.inl hk, .inr (.inl hk), .inr (.inr hk)]
end strip
end Crumple
