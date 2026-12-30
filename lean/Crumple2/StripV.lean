import Crumple2.RvB
import Crumple2.BlT
/-! # The vertices of a strip off its left end -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc Vt
namespace Casc
variable {c b l : ℝ} {S : Cas b (b^2/l^2)}
lemma rk7 (D : BD c b l S) {u v : Vt} (h : EdV u v) (ha : 1/8 < (S.V u).a) : 7 ≤ rk u := by
  by_contra k
  have x0 := D.x0
  have key : (S.V u).a ≤ 1/8 := by
    rw [← x0]
    cases u with
    | E j => rcases h with h | h <;> cases v <;> simp [eV] at h
    | F j => rcases h with h | h <;> cases v <;> simp [eV] at h
    | P j => simp only [rk] at k; obtain rfl : j = 0 := by omega
             rw [S.aP]; exact S.wP 0
    | C j => simp only [rk] at k; obtain rfl : j = 0 := by omega
             rw [S.aC]; exact S.wC 0
    | A j i => simp only [rk] at k; obtain rfl : j = 0 := by omega
               rcases h with h | h <;> cases v <;> simp only [eV] at h <;> omega
    | A' j i => simp only [rk] at k; obtain rfl : j = 0 := by omega
                exact S.wA' i
    | B j i => simp only [rk] at k; obtain rfl : j = 0 := by omega
               rcases h with h | h <;> cases v <;> simp only [eV] at h <;> omega
    | B' j i => simp only [rk] at k; obtain rfl : j = 0 := by omega
                exact S.wB' i
    | P' => exact S.wP'
    | C' => exact S.wc2 0
    | A'' => exact S.wa2 0
  linarith
/-- the inner vertices of a bend, with their names -/
theorem EB_vd (D : BD c b l S) {M : ℕ} (hM : 2 ≤ M) {x y : E2} (h : S.EB M x y) (hx : l/8 < x 0) : ∃ w v, EdV w v ∧ 7 ≤ rk w ∧ (S.V w).b ≤ M ∧ (x = ph l (S.V w) ∨ x = rflP M (ph l (S.V w))) ∧
    Nonempty (Vd c (S.KB M) (S.TB M) (S.EB M) x (2^(rw' w))⁻¹ (b/2^(rw' w)) ((5/3)^(rw' w)*l)) := by
  have l0 : 0 < l := by linarith [D.l1]
  obtain ⟨w, v, e, hb, hh⟩ := Cas.EB_cases D hM h
  have ha : x 0 = l * (S.V w).a := by rcases hh with rfl | rfl <;> rfl
  have a1 : 1/8 < (S.V w).a := by rw [ha] at hx; by_contra k; push Not at k; nlinarith
  have r := rk7 D e a1
  refine ⟨w, v, e, r, hb, hh, ?_⟩
  rcases hh with rfl | rfl
  · exact Cas.bend_vd D hM e r hb
  · exact Cas.bend_vd' D hM e r hb
lemma RD_tri {B b l : ℝ} {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {n : ℕ} {L : RL} (H : L.ok B b l K T n) {i : ℕ} (hi : i+1 < n) (r : L.r i) :
    ∃ z, T (ph l (L.U i)) (ph l (pp (L.U i) (L.w i) (L.D i) 0 (L.N i))) z := by
  rcases q : L.qa i with _ | ⟨s, h⟩
  · exact ⟨_, H.ta0 i hi r q⟩
  · exact ⟨_, (H.ta1 i hi r s h q).2.1⟩
theorem EB_tri (D : BD c b l S) (L : LowS b l S) {M : ℕ} (hM : 2 ≤ M) {x y : E2} (h : S.EB M x y) : ∃ z, S.TB M x y z := by
  rcases le_or_gt (x 0) (l/8) with k | k
  · obtain ⟨i, hi, r, rfl, rfl⟩ := EB_left D L x y h k
    have : i ≠ 2*M+10 := by rintro rfl; exact (benE S M L).2.2.2 r
    exact RD_tri (ben_ok D L hM) (by omega) r
  · obtain ⟨_, _, _, _, _, _, ⟨X⟩⟩ := EB_vd D hM h k
    obtain ⟨i, -, rfl⟩ := X.e2 y h
    exact ⟨_, X.X.tri i⟩
end Casc
section strip
variable {c : ℝ} {M : ℕ} {φ l : ℝ} {S : Cas (φ/(8*M)) ((φ/(8*M))^2/l^2)}
variable (P : SP c M φ l S) (L : LowS (φ/(8*M)) l S)
include P
lemma hN2 (k : Fin 3) : 2 ≤ Nk M k := by have := P.M23; fin_cases k <;> simp [Nk] <;> omega
include L
theorem EZ_tri {x y : E2} (h : EZ M φ l S x y) : ∃ z, TS M φ l S x y z := by
  obtain ⟨k, h⟩ := h
  obtain ⟨z, t⟩ := EB_tri P.bd L (hN2 P k) h
  exact ⟨z + pt 0 (Yk M φ k), k, by simpa using t⟩
omit P L in
lemma EZ_symm {x y : E2} (h : EZ M φ l S x y) : EZ M φ l S y x := by
  obtain ⟨k, h⟩ := h
  refine ⟨k, ?_⟩
  rcases h with ⟨u, v, e, hh, h1, h2⟩ | ⟨u, v, e, hh, h1, h2⟩
  · exact .inl ⟨v, u, e.symm, hh.symm, h2, h1⟩
  · exact .inr ⟨v, u, e.symm, hh.symm, h2, h1⟩
omit L in
lemma band_uniq {k k' : Fin 3} {y : ℝ} (h : -2 ≤ y - Yk M φ k ∧ y - Yk M φ k ≤ 2*Nk M k+2) (h' : -2 ≤ y - Yk M φ k' ∧ y - Yk M φ k' ≤ 2*Nk M k'+2) : k = k' := by
  have m := P.M0; have d := P.d6
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'
  fin_cases k <;> fin_cases k' <;> simp [Nk, Yk, Prof.WW] at h1 h2 h3 h4 ⊢ <;> linarith
omit L in
lemma TB_band {k : Fin 3} {x y z : E2} (h : S.TB (Nk M k) (x - pt 0 (Yk M φ k)) y z) : -2 ≤ x 1 - Yk M φ k ∧ x 1 - Yk M φ k ≤ 2*Nk M k+2 := by
  have := (TB_b P.bd (hN2 P k) h).2
  simpa [pt] using this
/-- a vertex of a bend in the strip -/
theorem EZ_vdA {k : Fin 3} {x y : E2} (h : S.EB (Nk M k) (x - pt 0 (Yk M φ k)) (y - pt 0 (Yk M φ k))) {t' θ' l' : ℝ}
    (X : Vd c (S.KB (Nk M k)) (S.TB (Nk M k)) (S.EB (Nk M k)) (x - pt 0 (Yk M φ k)) t' θ' l') :
    ∃ V : Vd c (KZ M φ l S) (TS M φ l S) (EZ M φ l S) x t' θ' l', V.X.A = (SB M φ k).trs X.X.A := by
  have N := hN2 P k
  have zi : ∀ z, (SB M φ k).zinv z = z + pt 0 (Yk M φ k) := fun z => by
    show pt 0 _ + (1:ℝ) • z = _; rw [one_smul, add_comm]
  have ac : ∀ z, Casc.Rg l (Nk M k) z → KZ M φ l S ((SB M φ k).zinv z) = (SB M φ k).b + (SB M φ k).t • (SB M φ k).G (S.KB (Nk M k) z) := fun z hz => by
    rw [zi, P.KS_band (k := k) (by show (z 1 + Yk M φ k) ∈ Icc _ _; constructor <;> linarith [hz.2.1, hz.2.2]), SB_act]
    have e : pt ((z + pt 0 (Yk M φ k)) 0) ((z + pt 0 (Yk M φ k)) 1 - Yk M φ k) = z := by ext i; fin_cases i <;> simp [pt]
    rw [e]; show _ = _ + (1:ℝ) • _; rw [one_smul]; rfl
  obtain ⟨i0, -, -⟩ := X.e2 _ h
  have band := TB_band P (X.X.tri i0)
  have key := X.trA (K' := KZ M φ l S) (T' := TS M φ l S) (Ed' := EZ M φ l S) (SB M φ k) (fun _ => rfl) (ac _ (TB_b P.bd N (X.X.tri i0)))
    (fun i => ac _ (TB_b P.bd N (Cas.TB_rot (X.X.tri i)))) (fun i => ⟨k, by simp only [zi, add_sub_cancel_right]; exact X.X.tri i⟩) (fun z => ?_)
  · rw [zi, show (SB M φ k).t = 1 from rfl, one_mul, sub_add_cancel] at key; exact key
  · rw [zi, sub_add_cancel]
    constructor
    · rintro ⟨k', h'⟩
      obtain ⟨z', t⟩ := EB_tri P.bd L (hN2 P k') h'
      obtain rfl := band_uniq P band (TB_band P t)
      exact ⟨_, h', by rw [zi, sub_add_cancel]⟩
    · rintro ⟨y', h', rfl⟩; exact ⟨k, by rw [zi, add_sub_cancel_right]; exact h'⟩
/-- the vertices of a strip off its left end -/
theorem EZ_vd {x y : E2} (h : EZ M φ l S x y) (hx : l/8 < x 0) : ∃ k w v, EdV w v ∧ 7 ≤ Casc.rk w ∧ (S.V w).b ≤ Nk M k ∧
    (x = ph l (S.V w) + pt 0 (Yk M φ k) ∨ x = rflP (Nk M k) (ph l (S.V w)) + pt 0 (Yk M φ k)) ∧
    Nonempty (Vd c (KZ M φ l S) (TS M φ l S) (EZ M φ l S) x (2^(rw' w))⁻¹ (φ/(8*M)/2^(rw' w)) ((5/3)^(rw' w)*l)) := by
  obtain ⟨k, h⟩ := h
  have N := hN2 P k
  obtain ⟨w, v, e, r, hb, hh, ⟨X⟩⟩ := EB_vd P.bd N h (by simpa [pt] using hx)
  refine ⟨k, w, v, e, r, hb, ?_, ?_⟩
  · rcases hh with hh | hh
    · exact .inl (by rw [← hh]; abel)
    · exact .inr (by rw [← hh]; abel)
  obtain ⟨V, -⟩ := EZ_vdA P L h X; exact ⟨V⟩
end strip
end Crumple
