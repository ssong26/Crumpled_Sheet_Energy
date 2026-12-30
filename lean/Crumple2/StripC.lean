import Crumple2.StripB
/-! # The rungs of a strip: joining the bends -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc Vt Prof RL
section
variable {c : ℝ} {M : ℕ} {φ l : ℝ} {S : Cas (φ/(8*M)) ((φ/(8*M))^2/l^2)}
variable (P : SP c M φ l S) (L : LowS (φ/(8*M)) l S)
include P L
lemma sL_first (k : Fin 3) : (sL M φ l S k).U 0 = pf M φ (φ/(8*M)) (Yk M φ k - 2) := by
  have hN : (0:ℝ) ≤ Nk M k := Nat.cast_nonneg _
  obtain ⟨e1, e2⟩ := pieceB (σ := sk k) P.bd.b0 hN (by linarith) (by linarith) (fun y hy => P.psi_k k hy) (y := Yk M φ k - 2) ⟨by linarith, by linarith⟩
  have b0 := P.bd.b0.ne'
  show tr _ _ _ (ro _ _ _ ((benL S (Nk M k)).U 0)) = _
  rw [(ben0 S _ L).1]
  have a : cvB (Nk M k) (φ/(8*M)) (Yk M φ k - 2 - Yk M φ k) = (-2, 0) := by
    rw [show Yk M φ k - 2 - Yk M φ k = -2 by ring]; unfold cvB arc; rw [if_pos (by linarith), if_pos (by norm_num)]
  rw [a] at e1 e2; simp only at e1 e2
  unfold pf; rw [e1, e2]
  generalize φ/(8*M) = b at b0 ⊢
  unfold tr ro; ext <;> simp only
  · ring
  · field_simp; ring
  · field_simp; ring
lemma sL_last (k : Fin 3) : (sL M φ l S k).U (2*Nk M k+10) = pf M φ (φ/(8*M)) (Yk M φ k + 2*Nk M k + 2) := by
  have hN : (0:ℝ) ≤ Nk M k := Nat.cast_nonneg _
  obtain ⟨e1, e2⟩ := pieceB (σ := sk k) P.bd.b0 hN (by linarith) (by linarith) (fun y hy => P.psi_k k hy) (y := Yk M φ k + 2*Nk M k + 2) ⟨by linarith, by linarith⟩
  have b0 := P.bd.b0.ne'
  show tr _ _ _ (ro _ _ _ ((benL S (Nk M k)).U _)) = _
  rw [(benE S _ L).1]
  have a : cvB (Nk M k) (φ/(8*M)) (Yk M φ k + 2*Nk M k + 2 - Yk M φ k) = (sin (2*(Nk M k)*(φ/(8*M)))/(φ/(8*M)) + 2 * cos (2*(Nk M k)*(φ/(8*M))), (1 - cos (2*(Nk M k)*(φ/(8*M))))/(φ/(8*M)) + 2 * sin (2*(Nk M k)*(φ/(8*M)))) := by
    unfold cvB; rw [if_neg (by linarith)]; ring_nf
  rw [a] at e1 e2; simp only at e1 e2
  unfold pf; rw [e1, e2]
  generalize φ/(8*M) = b at b0 ⊢
  generalize 2*(Nk M k)*b = ψ
  unfold tr ro ng; ext <;> simp only
  · ring
  · field_simp; ring
  · field_simp; ring
omit P in
lemma d0_bd : 0 ≤ d0 S ∧ d0 S ≤ 5 := by
  have h : |d0 S - 64/15| ≤ 1/1000 := (L.D 0 (by omega)).2.1
  have := abs_le.1 h
  constructor <;> linarith [this.1, this.2]
/-- size of the gap between two bends -/
def gp (M : ℕ) (φ : ℝ) (k k' : Fin 3) : ℝ := Yk M φ k' - 2 - (Yk M φ k + 2*Nk M k + 2)
omit P in
lemma sL_D0 (k) : (sL M φ l S k).D 0 = eN (d0 S) (gN (φ/(8*M)) (pk φ k)) ∧ (sL M φ l S k).N 0 = gN (φ/(8*M)) (pk φ k) ∧ ¬ (sL M φ l S k).r 0 := by
  obtain ⟨-, h1, h2, h3⟩ := ben0 S (Nk M k) L
  have h := ro_gN' L.b0.ne' (sk k) (pk φ k) 0
  rw [mul_zero, add_zero] at h
  refine ⟨?_, ?_, h3⟩
  · show ro _ _ _ ((benL S (Nk M k)).D 0) = _; rw [h1, ro_eN, h]
  · show ro _ _ _ ((benL S (Nk M k)).N 0) = _; rw [h2, h]
omit P in
lemma sL_DE (k) {ψ : ℝ} (hψ : pk φ k + bsg (sk k) * (2*Nk M k*(φ/(8*M))) = ψ) : (sL M φ l S k).D (2*Nk M k+10) = eN (-d0 S) (gN (φ/(8*M)) ψ) ∧ (sL M φ l S k).N (2*Nk M k+11) = gN (φ/(8*M)) ψ ∧ ¬ (sL M φ l S k).r (2*Nk M k+10) := by
  obtain ⟨-, h1, h2, h3⟩ := benE S (Nk M k) L
  have h := ro_gN' L.b0.ne' (sk k) (pk φ k) (2*Nk M k*(φ/(8*M)))
  rw [hψ] at h
  refine ⟨?_, ?_, h3⟩
  · show ro _ _ _ ((benL S (Nk M k)).D _) = _; rw [h1, ro_eN, h]
  · show ro _ _ _ ((benL S (Nk M k)).N _) = _; rw [h2, h]
lemma sp_pf (y : ℝ) : sp (φ/(8*M)) l (pf M φ (φ/(8*M)) y) = PF M φ (pt (l/8) y) := by
  have b0 := P.bd.b0.ne'
  generalize φ/(8*M) = b at b0 ⊢
  unfold sp pf PF; ext i; fin_cases i <;> simp [pt] <;> field_simp
  ring
omit P L in
lemma ph_pf (b y : ℝ) : ph l (pf M φ b y) = pt (l/8) y := by unfold ph pf; ext i; fin_cases i <;> simp [pt]; ring
/-- the gap is a flat plate also near the bends -/
lemma gap_K {y₁ y₂ α : ℝ} (h : y₁ ≤ y₂) (hα : ∀ x ∈ Icc y₁ y₂, Prof.psi M φ x = α) (h1 : KZ M φ l S (pt (l/8) y₁) = PF M φ (pt (l/8) y₁)) (h2 : KZ M φ l S (pt (l/8) y₂) = PF M φ (pt (l/8) y₂))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : KZ M φ l S (pt (l/8) (y₁ + t*(y₂-y₁))) = PF M φ (pt (l/8) (y₁ + t*(y₂-y₁))) := by
  obtain ⟨t0, t1⟩ := ht
  have d : ∀ a b : ℝ, a ≤ b → ‖pt (l/8) b - pt (l/8) a‖ = b - a := fun a b k => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp only [pt]; simp [Real.sqrt_sq (sub_nonneg.2 k)]
  have y3 : y₁ + t*(y₂-y₁) ∈ Icc y₁ y₂ := ⟨by nlinarith, by nlinarith⟩
  have G := fun y (hy : y ∈ Icc y₁ y₂) => eq_of_deriv (a := y₁) (b := y₂) (fun x _ => gx_deriv (M := M) (φ := φ) x) (g := fun y => y * cos α)
      (fun x hx => by rw [hα x hx]; simpa using (hasDerivAt_id x).mul_const (cos α)) (y := y) hy
  have G' := fun y (hy : y ∈ Icc y₁ y₂) => eq_of_deriv (a := y₁) (b := y₂) (fun x _ => gz_deriv (M := M) (φ := φ) x) (g := fun y => y * sin α)
      (fun x hx => by rw [hα x hx]; simpa using (hasDerivAt_id x).mul_const (sin α)) (y := y) hy
  have E : PF M φ (pt (l/8) y₂) - PF M φ (pt (l/8) y₁) = (y₂-y₁) • !₂[0, cos α, sin α] := by
    have a := G y₂ ⟨h, le_rfl⟩; have a' := G' y₂ ⟨h, le_rfl⟩
    unfold PF; ext i; fin_cases i <;> simp [pt] <;> linarith
  have E3' : PF M φ (pt (l/8) (y₁ + t*(y₂-y₁))) = (1-t) • PF M φ (pt (l/8) y₁) + t • PF M φ (pt (l/8) y₂) := by
    have a := G y₂ ⟨h, le_rfl⟩; have a' := G' y₂ ⟨h, le_rfl⟩; have c := G _ y3; have c' := G' _ y3
    unfold PF; ext i; fin_cases i <;> simp [pt]
    · ring
    · linear_combination c - t * a
    · linear_combination c' - t * a'
  rw [E3', ← h1, ← h2]
  have n1 : ‖!₂[0, cos α, sin α]‖ = (1:ℝ) := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp
  have l8 : l/8 ≤ (pt (l/8) y₁) 0 := le_rfl
  refine Cas.rigid (x := pt (l/8) y₁) (y := pt (l/8) y₂) (z := pt (l/8) (y₁ + t*(y₂-y₁))) (D := y₂-y₁) (P.KS_lip le_rfl le_rfl) (P.KS_lip le_rfl le_rfl) t0 (by linarith) (by ring) ?_ ?_ ?_
  · rw [d _ _ y3.1]; ring
  · rw [d _ _ y3.2]; ring
  · rw [h1, h2, E, norm_smul, n1, Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_one]
/-- two lists joined over the plate between two bends -/
lemma jn_gap {B : ℝ} {T : E2 → E2 → E2 → Prop} {n₁ n₂ : ℕ} {L₁ L₂ : RL} (H₁ : L₁.ok B (φ/(8*M)) l (KZ M φ l S) T n₁) (H₂ : L₂.ok B (φ/(8*M)) l (KZ M φ l S) T n₂) (h₁ : 2 ≤ n₁) (h₂ : 2 ≤ n₂)
    {y₁ y₂ ψ : ℝ} (hψ : ∀ x ∈ Icc y₁ y₂, Prof.psi M φ x = ψ) (gg : 1 ≤ y₂-y₁) (gB : y₂-y₁ ≤ B) (B10 : 10 ≤ B)
    (u1 : L₁.U (n₁-1) = pf M φ (φ/(8*M)) y₁) (d1 : L₁.D (n₁-1) = eN (-d0 S) (gN (φ/(8*M)) ψ)) (e1 : L₁.N n₁ = gN (φ/(8*M)) ψ) (r1 : ¬ L₁.r (n₁-1))
    (u2 : L₂.U 0 = pf M φ (φ/(8*M)) y₂) (d2 : L₂.D 0 = eN (d0 S) (gN (φ/(8*M)) ψ)) (e2 : L₂.N 0 = gN (φ/(8*M)) ψ) (r2 : ¬ L₂.r 0) :
    (jn n₁ (y₂-y₁) (2*d0 S) L₁ L₂).ok B (φ/(8*M)) l (KZ M φ l S) T (n₁+n₂) := by
  obtain ⟨d00, d5⟩ := d0_bd L
  have b0 := P.bd.b0.ne'
  have st : ∀ t ∈ Icc (0:ℝ) 1, pp (L₁.U (n₁-1)) 0 (L₁.D (n₁-1)) (t * (y₂-y₁)) (L₂.N 0) = pf M φ (φ/(8*M)) (y₁ + t*(y₂-y₁)) := fun t ht => by
    rw [u1, e2, pf_step (y := y₁) (y' := y₁ + t*(y₂-y₁)) (α := ψ) b0 (by nlinarith [ht.1]) (fun x hx => hψ x ⟨hx.1, hx.2.trans (by nlinarith [ht.2])⟩) (L₁.D (n₁-1)), add_sub_cancel_left]
  have k1 := H₁.kU (n₁-1) (by omega)
  have k2 := H₂.kU 0 (by omega)
  rw [u1, ph_pf, sp_pf P L] at k1
  rw [u2, ph_pf, sp_pf P L] at k2
  refine jn_ok H₁ H₂ h₁ h₂ (e1.trans e2.symm) r1 r2 gB (by rw [abs_le]; constructor <;> linarith) (fun t ht => ?_) ?_ ?_ (fun t ht => ?_)
  · have : 1/2 ≤ y₂-y₁ + t*(2*d0 S) := by nlinarith [ht.1, ht.2]
    nlinarith
  · have := st 1 ⟨zero_le_one, le_rfl⟩
    rw [one_mul] at this; rw [this, u2]; congr 1; ring
  · rw [d1, d2, e2]; unfold eN cb pl; ext <;> simp only <;> ring
  · rw [st t ht, ph_pf, sp_pf P L]; exact gap_K P L (by linarith) hψ k1 k2 ht
/-- all rungs of the strip -/
def ZL (M : ℕ) (φ l : ℝ) (S : Cas (φ/(8*M)) ((φ/(8*M))^2/l^2)) : RL :=
  jn (2*Nk M 0+11) (gp M φ 0 1) (2*d0 S) (sL M φ l S 0) (jn (2*Nk M 1+11) (gp M φ 1 2) (2*d0 S) (sL M φ l S 1) (sL M φ l S 2))
def nZ (M : ℕ) : ℕ := (2*Nk M 0+11) + ((2*Nk M 1+11) + (2*Nk M 2+11))
omit P L in
lemma jn0 {n : ℕ} {g m : ℝ} {L₁ L₂ : RL} (h : 0 < n) : (jn n g m L₁ L₂).U 0 = L₁.U 0 ∧ (jn n g m L₁ L₂).D 0 = L₁.D 0 ∧ (jn n g m L₁ L₂).N 0 = L₁.N 0 ∧ ((jn n g m L₁ L₂).r 0 ↔ L₁.r 0) := by
  unfold jn; simp only; rw [if_pos h, if_pos h, if_pos h.le, if_pos h]; exact ⟨rfl, rfl, rfl, Iff.rfl⟩
theorem ZL_ok : (ZL M φ l S).ok (Bs M) (φ/(8*M)) l (KZ M φ l S) (TS M φ l S) (nZ M) := by
  have m := P.M0; have dU := dd_ub P; have d6 := P.d6
  have M0 : (0:ℝ) < M := by linarith
  have H := fun k => sL_ok P L k
  have bb : φ = 8*M*(φ/(8*M)) := by field_simp
  have Q1 : 28*(M:ℝ) ≤ Bs M ∧ 10 ≤ Bs M := by
    have h1 : 2400*(M:ℝ) ≤ Qs M := by unfold Qs; nlinarith [mul_pos M0 M0, mul_pos (mul_pos M0 M0) M0]
    have h2 : 0 ≤ Bu (6*M) := by have := Bl_50 (6*M); unfold Bu Bq; positivity
    have h3 : 0 ≤ Bu (6*M)*(1+3*Qs M+Qs M^2) := by have : 0 ≤ Qs M := by linarith
                                                   positivity
    unfold Bs; constructor <;> linarith
  have n0 : ((Nk M 0 : ℕ):ℝ) = M := by simp [Nk]
  have n1 : ((Nk M 1 : ℕ):ℝ) = 6*M := by simp [Nk]
  have y0 : Yk M φ 0 = -(8*M+dd M φ) := by simp [Yk, WW]
  have y1 : Yk M φ 1 = -(6*M) := by simp [Yk]
  have y2 : Yk M φ 2 = 6*M+dd M φ := by simp [Yk]
  have p0 : pk φ 0 = φ/2 := by simp [pk]
  have p1 : pk φ 1 = 3*φ/4 := by simp [pk]
  have p2 : pk φ 2 = -(3*φ/4) := by simp [pk]
  have q0 : pk φ 0 + bsg (sk 0) * (2*Nk M 0*(φ/(8*M))) = pk φ 1 := by rw [n0, p0, p1]; simp [bsg, sk]; field_simp; ring
  have q1 : pk φ 1 + bsg (sk 1) * (2*Nk M 1*(φ/(8*M))) = pk φ 2 := by rw [n1, p1, p2]; simp [bsg, sk]; field_simp; ring
  obtain ⟨a1, a2, a3⟩ := sL_D0 L 1
  obtain ⟨b1, b2, b3⟩ := sL_D0 L 2
  obtain ⟨c1, c2, c3⟩ := sL_DE L 0 q0
  obtain ⟨e1, e2, e3⟩ := sL_DE L 1 q1
  have J2 := jn_gap P L (H 1) (H 2) (by omega) (by omega) (y₁ := Yk M φ 1 + 2*Nk M 1 + 2) (y₂ := Yk M φ 2 - 2) (ψ := pk φ 2) (fun x hx => by
      rw [y1, y2, n1] at hx
      rw [psi_b M0 (by linarith [hx.1]) (by linarith [hx.2]), min_eq_left (by linarith [hx.1]), max_eq_right (by linarith), p2]; field_simp; ring)
    (by rw [y1, y2, n1]; linarith) (by rw [y1, y2, n1]; linarith) Q1.2 (sL_last P L 1) e1 e2 e3 (sL_first P L 2) b1 b2 b3
  obtain ⟨j1, j2, j3, j4⟩ := jn0 (n := 2*Nk M 1+11) (g := gp M φ 1 2) (m := 2*d0 S) (L₁ := sL M φ l S 1) (L₂ := sL M φ l S 2) (by omega)
  exact jn_gap P L (H 0) J2 (by omega) (by omega) (y₁ := Yk M φ 0 + 2*Nk M 0 + 2) (y₂ := Yk M φ 1 - 2) (ψ := pk φ 1) (fun x hx => by
      rw [y0, y1, n0] at hx
      rw [psi_b M0 (by linarith [hx.1]) (by linarith [hx.2]), min_eq_right (by linarith [hx.2]), max_eq_left (by linarith [hx.2]), p1]; ring)
    (by rw [y0, y1, n0]; linarith) (by rw [y0, y1, n0]; linarith) Q1.2 (sL_last P L 0) c1 c2 c3 (j1.trans (sL_first P L 1)) (j2.trans a1) (j3.trans a2) (fun h => a3 (j4.1 h))
/-- first and last rung -/
lemma ZL_ends : (ZL M φ l S).U 0 = pf M φ (φ/(8*M)) (-WW M φ - 2) ∧ (ZL M φ l S).D 0 = eN (d0 S) (gN (φ/(8*M)) (φ/2)) ∧ (ZL M φ l S).N 0 = gN (φ/(8*M)) (φ/2) ∧ ¬ (ZL M φ l S).r 0 ∧
    (ZL M φ l S).U (nZ M - 1) = pf M φ (φ/(8*M)) (WW M φ + 2) ∧ (ZL M φ l S).D (nZ M - 1) = eN (-d0 S) (gN (φ/(8*M)) (-(φ/2))) ∧ (ZL M φ l S).N (nZ M) = gN (φ/(8*M)) (-(φ/2)) ∧ ¬ (ZL M φ l S).r (nZ M - 1) := by
  have M0 : (0:ℝ) < M := by linarith [P.M0]
  obtain ⟨j1, j2, j3, j4⟩ := jn0 (n := 2*Nk M 0+11) (g := gp M φ 0 1) (m := 2*d0 S) (L₁ := sL M φ l S 0) (L₂ := jn (2*Nk M 1+11) (gp M φ 1 2) (2*d0 S) (sL M φ l S 1) (sL M φ l S 2)) (by omega)
  obtain ⟨a1, a2, a3⟩ := sL_D0 L 0
  have q2 : pk φ 2 + bsg (sk 2) * (2*Nk M 2*(φ/(8*M))) = -(φ/2) := by simp [bsg, sk, pk, Nk]; field_simp; ring
  obtain ⟨c1, c2, c3⟩ := sL_DE L 2 q2
  have e : nZ M - 1 - (2*Nk M 0+11) - (2*Nk M 1+11) = 2*Nk M 2+10 := by unfold nZ; omega
  have e' : nZ M - (2*Nk M 0+11) - (2*Nk M 1+11) = 2*Nk M 2+11 := by unfold nZ; omega
  have p : pk φ 0 = φ/2 := by simp [pk]
  rw [p] at a1 a2
  have L2 := sL_last P L 2
  have w : Yk M φ 2 + 2*Nk M 2 + 2 = WW M φ + 2 := by simp [Yk, Nk, WW]; ring
  have w' : Yk M φ 0 = - WW M φ := by simp [Yk]
  rw [w] at L2
  refine ⟨j1.trans ((sL_first P L 0).trans (by rw [w'])), j2.trans a1, j3.trans a2, fun h => a3 (j4.1 h), ?_, ?_, ?_, ?_⟩
  · unfold ZL jn; simp only; rw [if_neg (by unfold nZ; omega), if_neg (by unfold nZ; omega), e]; exact L2
  · unfold ZL jn; simp only; rw [if_neg (by unfold nZ; omega), if_neg (by unfold nZ; omega), e]; exact c1
  · unfold ZL jn; simp only; rw [if_neg (by unfold nZ; omega), if_neg (by unfold nZ; omega), e']; exact c2
  · unfold ZL jn; simp only; rw [if_neg (by unfold nZ; omega), if_neg (by unfold nZ; omega), e]; exact c3
end
end Crumple
