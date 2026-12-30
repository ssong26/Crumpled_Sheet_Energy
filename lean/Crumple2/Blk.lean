import Crumple2.Fun
/-! # Strips and flat rays as blocks of rungs -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc Prof RL

/-- `n` rungs between two plates -/
structure Blk (B b k φ : ℝ) (K : E2 → E3) (T : E2 → E2 → E2 → Prop) (n : ℕ) (R : RL) : Prop where
  ok : R.ok B b k K T n
  n1 : 1 ≤ n
  b0 : 0 < b
  b1 : b ≤ 1
  k1 : 1 ≤ k
  N0 : R.N 0 = gN b (φ/2)
  Nn : R.N n = gN b (-(φ/2))
  r0 : ¬ R.r 0
  rn : ¬ R.r (n-1)
  D0 : ∃ d, R.D 0 = eN d (R.N 0)
  Dn : ∃ d, R.D (n-1) = eN d (R.N n)
  U0 : ∃ h, R.U 0 = cb (1/8) (pl 1 0) h (R.N 0)
  Un : ∃ h, R.U (n-1) = cb (1/8) (pl 1 0) h (R.N n)
  lip : ∀ x y : E2, k/8 ≤ x 0 → k/8 ≤ y 0 → ‖K x - K y‖ ≤ ‖x - y‖
  p0 : ∀ t ≥ (0:ℝ), K (ph k (R.U 0) + pt t 0) = Pl (φ/2) (ph k (R.U 0) + pt t 0)
  pn : ∀ t ≥ (0:ℝ), K (ph k (R.U (n-1)) + pt t 0) = Pl (-(φ/2)) (ph k (R.U (n-1)) + pt t 0)

lemma sp_pl {b : ℝ} (b0 : b ≠ 0) (k ψ s h : ℝ) : Casc.sp b k (cb s (pl 1 0) h (gN b ψ)) = Pl ψ (ph k (cb s (pl 1 0) h (gN b ψ))) := by
  unfold Casc.sp Pl ph pt cb pl gN; ext i; fin_cases i <;> simp <;> field_simp
  ring
/-- the block of a flat ray -/
def RF : RL := ⟨fun _ => pl (1/8) 0, fun _ => pl 1 0, fun _ => pl 0 1, fun _ => 1, fun _ => 1, fun _ => 0, fun _ => False, fun _ => none, fun _ => none⟩
lemma Lb_pl {B x y : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) (hB : 0 ≤ B) : Lb B 1 1 0 (pl x y) := by
  unfold Lb Ob pl; simp only [pow_one, pow_zero, mul_one, abs_zero]; exact ⟨hx, hy, hB, hB, hB⟩
theorem blk_flat {B b k : ℝ} (B2 : 2 ≤ B) (b0 : 0 < b) (b1 : b ≤ 1) (k1 : 1 ≤ k) : Blk B b k 0 (Pl 0) (fun _ _ _ => False) 1 RF := by
  have b1' : Lb B 1 1 0 (pl 1 0) := Lb_pl (by simp; linarith) (by simp; linarith) (by linarith)
  have b2' : Lb B 1 1 0 (pl 0 1) := Lb_pl (by simp; linarith) (by simp; linarith) (by linarith)
  have b3' : Lb B 1 1 0 (pl (1/8) 0) := Lb_pl (by rw [abs_of_pos (by norm_num)]; linarith) (by simp; linarith) (by linarith)
  have b4 : gN b 0 = pl 0 1 := gN0 b
  exact
  { ok :=
    { B2 := B2
      Ua := fun _ _ => rfl
      UB := fun _ _ => b3'
      Da := fun _ _ => rfl
      DB := fun _ _ => b1'
      Na := fun _ _ => rfl
      Nb := fun _ _ => rfl
      NB := fun _ _ => b2'
      qD := fun _ _ => by simp [RF, bf, pl]
      qN := fun _ _ => by simp [RF, bf, pl]
      DN := fun _ _ => by simp [RF, bf, pl]
      DN' := fun _ _ => by simp [RF, bf, pl]
      f1 := fun _ _ h => h.elim
      f0 := fun _ _ _ => rfl
      f2 := fun _ _ => by simp [RF, et, pl]
      w0 := fun _ _ => by simp [RF]; linarith
      wB := fun _ _ => by simp [RF]; linarith
      gB := fun i h => by omega
      mB := fun i h => by omega
      win := fun i h => by omega
      nU := fun i h => by omega
      nD := fun i h => by omega
      kU := fun _ _ => by
        have := sp_pl b0.ne' k 0 (1/8) 0
        rw [b4, show cb (1/8) (pl 1 0) 0 (pl 0 1) = pl (1/8) 0 by unfold cb pl; norm_num] at this; exact this.symm
      kS := fun i h => by omega
      ta0 := fun i h => by omega
      ta1 := fun i h => by omega
      tb0 := fun i h => by omega
      tb1 := fun i h => by omega }
    n1 := le_rfl
    b0 := b0
    b1 := b1
    k1 := k1
    N0 := by rw [zero_div, b4]; rfl
    Nn := by rw [zero_div, neg_zero, b4]; rfl
    r0 := id
    rn := id
    D0 := ⟨0, by show pl 1 0 = eN 0 (pl 0 1); unfold eN cb pl; norm_num⟩
    Dn := ⟨0, by show pl 1 0 = eN 0 (pl 0 1); unfold eN cb pl; norm_num⟩
    U0 := ⟨0, by show pl (1/8) 0 = cb (1/8) (pl 1 0) 0 (pl 0 1); unfold cb pl; norm_num⟩
    Un := ⟨0, by show pl (1/8) 0 = cb (1/8) (pl 1 0) 0 (pl 0 1); unfold cb pl; norm_num⟩
    lip := fun x y _ _ => by
      refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]; simp [Pl]
    p0 := fun _ _ => by rw [zero_div]
    pn := fun _ _ => by rw [zero_div, neg_zero] }

lemma Pl_add (ψ : ℝ) (x y : E2) (t : ℝ) : Pl ψ (x + t • (y - x)) = (1-t) • Pl ψ x + t • Pl ψ y := by unfold Pl; ext i; fin_cases i <;> simp <;> ring
lemma Pl_sub (ψ : ℝ) (x y : E2) : ‖Pl ψ x - Pl ψ y‖ = ‖x - y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]; simp [Pl]
  linear_combination (x 1 - y 1)^2 * (sin_sq_add_cos_sq ψ)
/-- a 1-Lipschitz map that is a plate at two points is a plate between them -/
lemma rig_line {K : E2 → E3} {D : Set E2} (hK : ∀ x ∈ D, ∀ y ∈ D, ‖K x - K y‖ ≤ ‖x - y‖) {ψ : ℝ} {x y : E2} {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hx : x ∈ D) (hy : y ∈ D)
    (hz : x + t • (y - x) ∈ D) (h1 : K x = Pl ψ x) (h2 : K y = Pl ψ y) : K (x + t • (y - x)) = Pl ψ (x + t • (y - x)) := by
  rw [Pl_add, ← h1, ← h2]
  refine Cas.rigid (x := x) (y := y) (z := x + t • (y - x)) (D := ‖y - x‖) (hK _ hz _ hx) (hK _ hy _ hz) t0 (by linarith) (by ring) ?_ ?_ ?_
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg t0]
  · rw [show y - (x + t • (y - x)) = (1-t) • (y - x) by module, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  · rw [h1, h2, Pl_sub]
lemma PF_far {M φ : ℝ} (hM : 0 < M) (h0 : 0 < φ) (h1 : φ < π) (x : E2) : (WW M φ ≤ x 1 → PF M φ x = Pl (-(φ/2)) x) ∧ (x 1 ≤ -WW M φ → PF M φ x = Pl (φ/2) x) := by
  constructor <;> intro h
  · unfold PF Pl; rw [gx_far hM h0 h1 h, gz_far hM h0 h1 h, cos_neg, sin_neg]
  · unfold PF Pl
    have a := gx_far hM h0 h1 (y := -x 1) (by linarith); have b := gz_far hM h0 h1 (y := -x 1) (by linarith)
    rw [gx_odd hM.le] at a; rw [gz_even hM.le] at b
    rw [show gx M φ (x 1) = cos (φ/2) * x 1 by linarith, b]; ring_nf
section
variable {c : ℝ} {M : ℕ} {φ k : ℝ} {S : Cas (φ/(8*M)) ((φ/(8*M))^2/k^2)} (P : SP c M φ k S) (L : LowS (φ/(8*M)) k S)
include P L
theorem blk_strip : Blk (Bs M) (φ/(8*M)) k φ (KZ M φ k S) (TS M φ k S) (nZ M) (ZL M φ k S) := by
  have H := ZL_ok P L
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := ZL_ends P L
  have m := P.M0
  have M0 : (0:ℝ) < M := by linarith
  have k0 := P.l0
  have b0 := P.bd.b0
  have B0 : 0 < Bs M := by linarith [H.B2]
  have n4 : 4 ≤ nZ M := by unfold nZ; omega
  have w : ∀ y ψ, Prof.gx M φ y = cos ψ * y → Prof.gz M φ y = sin ψ * y → pf M φ (φ/(8*M)) y = cb (1/8) (pl 1 0) y (gN (φ/(8*M)) ψ) := fun y ψ h1 h2 => by
    unfold pf cb pl gN; rw [h1, h2]; ext <;> simp only <;> field_simp <;> ring
  have u0 : (ZL M φ k S).U 0 = cb (1/8) (pl 1 0) (-WW M φ - 2) ((ZL M φ k S).N 0) := by
    rw [e1, e3]
    have a := gx_far M0 P.φ0 P.φ1 (y := WW M φ + 2) (by linarith); have b := gz_far M0 P.φ0 P.φ1 (y := WW M φ + 2) (by linarith)
    refine w _ _ ?_ ?_
    · rw [show -WW M φ - 2 = -(WW M φ + 2) by ring, gx_odd M0.le, a]; ring
    · rw [show -WW M φ - 2 = -(WW M φ + 2) by ring, gz_even M0.le, b]; ring
  have un : (ZL M φ k S).U (nZ M - 1) = cb (1/8) (pl 1 0) (WW M φ + 2) ((ZL M φ k S).N (nZ M)) := by
    rw [e5, e7]
    have a := gx_far M0 P.φ0 P.φ1 (y := WW M φ + 2) (by linarith); have b := gz_far M0 P.φ0 P.φ1 (y := WW M φ + 2) (by linarith)
    exact w _ _ (by rw [cos_neg]; exact a) (by rw [sin_neg]; exact b)
  have gpos : ∀ i, i+1 < nZ M → 0 < (ZL M φ k S).g i := fun i hi => by
    have h := H.win i hi 0 ⟨by norm_num, le_rfl⟩; rw [zero_mul, add_zero] at h; by_contra q; push Not at q; nlinarith
  have hK : ∀ x ∈ {x : E2 | k/8 ≤ x 0}, ∀ y ∈ {x : E2 | k/8 ≤ x 0}, ‖KZ M φ k S x - KZ M φ k S y‖ ≤ ‖x - y‖ := fun x hx y hy => P.KS_lip hx hy
  have dU := dd_ub P; have d6 := P.d6
  have ext : ∀ x : E2, k/8 ≤ x 0 → WW M φ + 3 ≤ |x 1| → KZ M φ k S x = PF M φ x := fun x h0 h1 => by
    refine P.KS_gap h0 fun j => ?_
    rcases le_abs'.1 h1 with h | h
    · left; have h' : x 1 ≤ -(8*M + dd M φ) - 3 := by unfold WW at h; linarith
      fin_cases j <;> simp [Yk, WW] <;> linarith
    · right; have h' : 8*M + dd M φ + 3 ≤ x 1 := by unfold WW at h; linarith
      fin_cases j <;> simp [Yk, Nk, WW] <;> linarith
  exact
  { ok := H
    n1 := by omega
    b0 := b0
    b1 := by linarith [L.b1]
    k1 := P.bd.l1
    N0 := e3
    Nn := e7
    r0 := e4
    rn := e8
    D0 := ⟨_, by rw [e2, e3]⟩
    Dn := ⟨_, by rw [e6, e7]⟩
    U0 := ⟨_, u0⟩
    Un := ⟨_, un⟩
    lip := fun x y hx hy => P.KS_lip hx hy
    p0 := fun t ht => by
      have g0 := gpos 0 (by omega)
      set g := (ZL M φ k S).g 0 with hg
      have k1 := H.kU 1 (by omega)
      have f : (ZL M φ k S).U 1 = cb (1/8) (pl 1 0) (-WW M φ - 2 + g) (gN (φ/(8*M)) (φ/2)) := by
        rw [H.nU 0 (by omega), H.f0 0 (by omega) e4, u0, e3, ← hg]; unfold pp cb; ext <;> simp only <;> ring
      rw [f, sp_pl b0.ne'] at k1
      set x : E2 := ph k (cb (1/8) (pl 1 0) (-WW M φ - 2 + g) (gN (φ/(8*M)) (φ/2))) with hx
      have x0 : x 0 = k/8 := by simp [hx, ph, pt, cb, pl, gN]; ring
      have x1 : x 1 = -WW M φ - 2 + g := by simp [hx, ph, pt, cb, pl, gN]
      set y : E2 := pt (k/8 + t*(g+1)/g) (-WW M φ - 3) with hy
      have t1 : 0 ≤ t*(g+1)/g := by positivity
      have z : ph k ((ZL M φ k S).U 0) + pt t 0 = x + (g/(g+1)) • (y - x) := by
        rw [u0, e3]; ext i; fin_cases i
        · simp [x0, hy, ph, pt, cb, pl, gN]; field_simp
        · simp [x1, hy, ph, pt, cb, pl, gN]; field_simp; ring
      have W0 : 0 ≤ WW M φ := by unfold WW; linarith
      rw [z]
      refine rig_line hK (by positivity) (by rw [div_le_one (by linarith)]; linarith) (show k/8 ≤ x 0 from x0.ge) (show k/8 ≤ y 0 by simp [hy, pt]; exact t1) ?_ k1 ?_
      · rw [← z, u0, e3]; show k/8 ≤ _; simp [ph, pt, cb, pl, gN]; linarith
      · rw [ext y (by simp [hy, pt]; exact t1) (by rw [show y 1 = -(WW M φ + 3) by simp [hy, pt]; ring, abs_neg, abs_of_nonneg (by linarith)])]
        exact (PF_far M0 P.φ0 P.φ1 y).2 (by simp [hy, pt])
    pn := fun t ht => by
      have g0 := gpos (nZ M - 2) (by omega)
      have i1 : nZ M - 2 + 1 = nZ M - 1 := by omega
      have i2 : nZ M - 1 + 1 = nZ M := by omega
      set g := (ZL M φ k S).g (nZ M - 2) with hg
      have k1 := H.kU (nZ M - 2) (by omega)
      have f : (ZL M φ k S).U (nZ M - 2) = cb (1/8) (pl 1 0) (WW M φ + 2 - g) (gN (φ/(8*M)) (-(φ/2))) := by
        have a := H.nU (nZ M - 2) (by omega); have a' := H.f0 (nZ M - 1) (by omega) e8
        rw [i2, e7] at a'
        rw [i1, un, ← a', e7, ← hg] at a
        unfold pp at a; unfold cb at a ⊢; rw [L5.ext_iff] at a ⊢; simp only at a ⊢
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> [linarith [a.1]; linarith [a.2.1]; linarith [a.2.2.1]; linarith [a.2.2.2.1]; linarith [a.2.2.2.2]]
      rw [f, sp_pl b0.ne'] at k1
      set x : E2 := ph k (cb (1/8) (pl 1 0) (WW M φ + 2 - g) (gN (φ/(8*M)) (-(φ/2)))) with hx
      have x0 : x 0 = k/8 := by simp [hx, ph, pt, cb, pl, gN]; ring
      have x1 : x 1 = WW M φ + 2 - g := by simp [hx, ph, pt, cb, pl, gN]
      set y : E2 := pt (k/8 + t*(g+1)/g) (WW M φ + 3) with hy
      have t1 : 0 ≤ t*(g+1)/g := by positivity
      have z : ph k ((ZL M φ k S).U (nZ M - 1)) + pt t 0 = x + (g/(g+1)) • (y - x) := by
        rw [un, e7]; ext i; fin_cases i
        · simp [x0, hy, ph, pt, cb, pl, gN]; field_simp
        · simp [x1, hy, ph, pt, cb, pl, gN]; field_simp; ring
      have W0 : 0 ≤ WW M φ := by unfold WW; linarith
      rw [z]
      refine rig_line hK (by positivity) (by rw [div_le_one (by linarith)]; linarith) (show k/8 ≤ x 0 from x0.ge) (show k/8 ≤ y 0 by simp [hy, pt]; exact t1) ?_ k1 ?_
      · rw [← z, un, e7]; show k/8 ≤ _; simp [ph, pt, cb, pl, gN]; linarith
      · rw [ext y (by simp [hy, pt]; exact t1) (by rw [show y 1 = WW M φ + 3 by simp [hy, pt], abs_of_nonneg (by linarith)])]
        exact (PF_far M0 P.φ0 P.φ1 y).1 (by simp [hy, pt]) }
end
end Crumple
