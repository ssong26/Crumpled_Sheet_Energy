import Crumple2.Fac
/-! # The ladder of a system -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

lemma ps {B x : ℝ} {n : ℕ} (B0 : 0 < B) (h : 1 ≤ B^n*x) : 0 < x := by have := pow_pos B0 n; by_contra c; push Not at c; nlinarith
/-- the constants of the stars at the edge points -/
def G1 (B : ℝ) : ℝ := B^128
def Lg (B lam : ℝ) : ℝ := lam/B^16
lemma G1p {B : ℝ} (B0 : 0 < B) : 0 < G1 B := by unfold G1; positivity
lemma G1e (B : ℝ) : (B^16)^8 = G1 B := by unfold G1; rw [← pow_mul]
lemma Lgp {B lam : ℝ} (B0 : 0 < B) (h : 0 < lam) : 0 < Lg B lam := by unfold Lg; positivity
/-- the size of `lam` -/
structure Big (B lam : ℝ) : Prop where
  h : B^8000 ≤ lam
lemma Big.b1 {B lam : ℝ} (h : Big B lam) (B2 : 2 ≤ B) : 200*B*G1 B^15 ≤ Lg B lam := by
  unfold G1 Lg
  have B0 : 0 < B := by linarith
  have h8 : 200 ≤ B^8 := by
    have := pow_le_pow_left₀ (by norm_num) B2 8
    linarith
  rw [le_div_iff₀ (by positivity)]
  have e : B^8*B*(B^128)^15*B^16 = B^1945 := by rw [← pow_mul, ← pow_succ, ← pow_add, ← pow_add]
  calc _ ≤ B^8*B*(B^128)^15*B^16 := by gcongr
    _ = B^1945 := e
    _ ≤ B^8000 := pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ _ := h.h
attribute [irreducible] G1 Lg
namespace Sys
variable {S : Star} {Y : Sys S} (θ l : ℝ)
/-- the crease is folded -/
def rr (j : Y.J) : Prop := (Y.R j.1).r j.2
/-- rung `j` with its neighbours `jp` above and `jm` below, in coordinates of `j` -/
structure At (B lam : ℝ) (j jp jm : Y.J) (s1 h1 s2 h2 s3 h3 s4 h4 : ℝ) : Prop where
  up : Nbh (B^16) lam (μ j) (ν j) (U j) (D j) (N j) (oo θ l j) s1 h1 s2 h2
  ab : 0 < s1*(D j).b + h1
  uH : LI j (pp (U j) s1 (D j) h1 (N j)) (xH jp) (yH jp)
  uG : LI j (pp (U j) s2 (D j) h2 (N j)) (xG θ l jp) (yG θ l jp)
  bs3 : |s3| ≤ B^16
  lh3 : 1 ≤ B^16*h3
  uh3 : h3 ≤ B^16*lam
  be : 0 < h3 - s3*(D j).b
  dn : Nbl (B^16) lam (μ j) (ν j) (U j) (D j) (N' j) (oo θ l j) s4 h4
  dH : LI j (pp (U j) s3 (D j) (-h3) (N' j)) (xH jm) (yH jm)
  dG : LI j (pp (U j) s4 (D j) (-h4) (N' j)) (xG θ l jm) (yG θ l jm)
  gr : GR (rr j) (G1 B) (Lg B lam) (μ j) (ν j) (D j) (N j) (N' j) (g θ l j) (oo θ l j) (-tq θ l j) (s1 - tq θ l j) h1 (s2 - tq θ l j) h2 (s4 - tq θ l j) h4
/-- outer direction of a rung -/
def hh (j : Y.J) : E2 := (Y.A j.1).g.symm (pt 1 0)
namespace Ok
variable {θ l} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} (H : Y.Ok M c₀ c B lam θ l hS)
include H
theorem at_ex (hL : Big B lam) (j : Y.J) : ∃ s1 h1 s2 h2 s3 h3 s4 h4, At θ l B lam j (H.su j) (H.su.symm j) s1 h1 s2 h2 s3 h3 s4 h4 := by
  have hl := hL.h
  have h32 : B^32 ≤ lam := (H.pB (by norm_num)).trans hL.h
  obtain ⟨s1, h1, s2, h2, a1, a2, a3, a4⟩ := H.up_ex h32 j
  obtain ⟨s3, h3, s4, h4, b1, b2, b3, b4⟩ := H.dn_ex h32 (H.su.symm j)
  rw [Equiv.apply_symm_apply] at b1 b2 b3 b4
  refine ⟨s1, h1, s2, h2, s3, h3, s4, h4, a1, a2, a3, a4, b1.1, b1.2.1, b1.2.2.1, b1.2.2.2, b2, b3, b4, ?_⟩
  have b16 : B ≤ B^16 := H.lB (by norm_num)
  have R := (H.blk j.1).ok
  have hi := j.2.isLt
  have B1 := H.B1; have B0 := H.B0
  have w : ∀ x : ℝ, lam ≤ B*|x| → lam ≤ B^16*|x| := fun x h => h.trans (by gcongr)
  have hl' : 10^5*(B^16)^3 ≤ lam := by
    have := pow_le_pow_left₀ (by norm_num) H.B2 17
    calc 10^5*(B^16)^3 ≤ B^17*(B^16)^3 := by gcongr; linarith
      _ = B^65 := by ring
      _ ≤ B^8000 := H.pB (by norm_num)
      _ ≤ _ := hl
  have he : (B^16)^500 ≤ lam := by
    have : (B^16)^500 = B^8000 := by rw [← pow_mul]
    rw [this]; exact hl
  have := gr_of (r := rr j) ((H.ap j.1).mono (H.pB (by norm_num : 5 ≤ 16))) he hl' (R.Ua _ hi) ((R.UB _ hi).up' b16) (R.Da _ hi) ((R.DB _ hi).up' b16)
    (R.Na _ (by omega)) (R.Nb _ (by omega)) ((R.NB _ (by omega)).up' b16) (R.Na _ hi.le) (R.Nb _ hi.le) ((R.NB _ hi.le).up' b16)
    (R.qD _ hi) (R.qN _ (by omega)) (R.qN _ hi.le) (R.DN' _ hi) (R.DN _ hi) (w _ (H.nd1 j.1 _ (by omega))) (w _ (H.nd1 j.1 _ hi.le)) (w _ (H.nd2 j.1 _ (by omega))) (w _ (H.nd2 j.1 _ hi.le))
    (fun h => R.f0 _ hi h) (fun h => by
      have h1 := R.f1 _ hi h
      have p : 0 < et (Y.b j.1^2) (Y.b j.1^2/Y.k j.1^2) ((Y.R j.1).N (j.2+1)) ((Y.R j.1).N j.2) := ps B0 (n := 1) (by rwa [pow_one])
      exact h1.trans (by gcongr)) (R.f2 _ hi) a1 b2
  rw [G1e] at this
  have e9 : lam/B^16 = Lg B lam := by unfold Lg; rfl
  rw [e9] at this
  exact this
lemma tb (hL : Big B lam) (j : Y.J) : -1/25 ≤ tq θ l j ∧ tq θ l j ≤ -1/100 := H.tt_bd (H.hl3 ((H.pB (by norm_num)).trans hL.h)) j.1 j.2.isLt
lemma Ub (j : Y.J) : |(U j).b| ≤ B := by have := (H.UB j.1 j.2.isLt).2.1; simp only [Ob, pow_one, pow_zero, mul_one] at this; exact this
lemma Db (j : Y.J) : |(D j).b| ≤ B := by have := (H.DB j.1 j.2.isLt).2.1; simp only [Ob, pow_one, pow_zero, mul_one] at this; exact this
lemma cQ (j : Y.J) : 0 < (Y.A j.1).t^2 * Y.k j.1 := by have := (Y.A j.1).t0; have := H.k0 j.1; positivity
omit H in
lemma pp_G (j : Y.J) : g θ l j = pp (U j) (tq θ l j) (D j) 0 (N j) := by
  show cb 1 (U j) (tq θ l j) (D j) = _; unfold cb pp; ext <;> simp
omit H in
lemma pp_H (j : Y.J) (N : L5) : U j = pp (U j) 0 (D j) 0 N := by unfold pp; ext <;> simp
/-- area formula in coordinates of a rung, upper facet -/
lemma cr_up (j : Y.J) (s1 h1 s2 h2 s3 h3 : ℝ) : cr (Y.xx j.1 (pp (U j) s1 (D j) h1 (N j))) (Y.xx j.1 (pp (U j) s2 (D j) h2 (N j))) (Y.xx j.1 (pp (U j) s3 (D j) h3 (N j))) =
    (Y.A j.1).t^2*Y.k j.1*((s2-s1)*(h3-h1) - (h2-h1)*(s3-s1)) := by
  have R := (H.blk j.1).ok
  exact cr_pp (H.fr j.1).or _ (R.Da _ j.2.isLt) (R.Na _ (by omega)) (R.Nb _ (by omega)) _ _ _ _ _ _
lemma cr_dn (j : Y.J) (s1 h1 s2 h2 s3 h3 : ℝ) : cr (Y.xx j.1 (pp (U j) s1 (D j) h1 (N' j))) (Y.xx j.1 (pp (U j) s2 (D j) h2 (N' j))) (Y.xx j.1 (pp (U j) s3 (D j) h3 (N' j))) =
    (Y.A j.1).t^2*Y.k j.1*((s2-s1)*(h3-h1) - (h2-h1)*(s3-s1)) := by
  have R := (H.blk j.1).ok
  exact cr_pp (H.fr j.1).or _ (R.Da _ j.2.isLt) (R.Na _ j.2.isLt.le) (R.Nb _ j.2.isLt.le) _ _ _ _ _ _
lemma x0_pp (j : Y.J) : (0:E2) = Y.xx j.1 (pp (U j) (-1/8) (D j) (-(U j).b + (D j).b/8) (N j)) := by
  have R := (H.blk j.1).ok
  have a1 : (U j).a = 1/8 := R.Ua _ j.2.isLt
  have a2 : (D j).a = 1 := R.Da _ j.2.isLt
  have a3 : (N j).a = 0 := R.Na _ (by omega)
  have a4 : (N j).b = 1 := R.Nb _ (by omega)
  have : ph (Y.k j.1) (pp (U j) (-1/8) (D j) (-(U j).b + (D j).b/8) (N j)) = 0 := by
    unfold ph pp; ext i; fin_cases i
    · simp [pt, a1, a2, a3, a4]; right; norm_num
    · simp [pt, a1, a2, a3, a4]; ring
  unfold xx Sim.zinv; rw [this, (H.fr j.1).a]; simp
lemma hh_pp (j : Y.J) (r : ℝ) {N : L5} (Na : N.a = 0) (Nb : N.b = 1) : xH j + r • hh j = Y.xx j.1 (pp (U j) (r/((Y.A j.1).t*Y.k j.1)) (D j) (-(r/((Y.A j.1).t*Y.k j.1)*(D j).b)) N) := by
  have t0 := (Y.A j.1).t0.ne'; have k0 := (H.k0 j.1).ne'
  have a2 : (D j).a = 1 := (H.blk j.1).ok.Da _ j.2.isLt
  unfold xH xx Sim.zinv hh; rw [add_assoc, ← map_smul, ← map_add]; congr 2
  ext i; fin_cases i
  · simp [ph, pp, pt, Na, a2]; field_simp
  · simp [ph, pp, pt, Nb]
/-- the angle between the rungs of neighbouring blocks -/
lemma hh_det (v : S.V) : 0 < det2 ((Y.A v).g.symm (pt 1 0)) ((Y.A (S.nx v)).g.symm (pt 1 0)) := by
  obtain ⟨p, p1, p2, e⟩ := (H.fr v).dir
  obtain ⟨p', p1', p2', e'⟩ := (H.fr (S.nx v)).dir
  have pos : ∀ {x : ℝ}, l ≤ B*x → 0 < x := fun h => by have := H.B0; have := H.rs.l0; by_contra c; push Not at c; nlinarith
  have P0 : 0 < p*p' := mul_pos (pos p1) (pos p1')
  have q : ∀ {A : Sim} {q : E2} {r : ℝ}, A.g q = pt r 0 → q = r • A.g.symm (pt 1 0) := fun {A q r} h => by
    rw [← map_smul]; apply A.g.injective; rw [A.g.apply_symm_apply, h]; ext i; fin_cases i <;> simp [pt]
  have d := (H.dd1 v).1
  have d0 := pos d
  rw [q e, q e'] at d0
  have : det2 (p • (Y.A v).g.symm (pt 1 0)) (p' • (Y.A (S.nx v)).g.symm (pt 1 0)) = p*p'*det2 ((Y.A v).g.symm (pt 1 0)) ((Y.A (S.nx v)).g.symm (pt 1 0)) := by simp [det2]; ring
  rw [this] at d0
  exact pos_of_mul_pos_right d0 P0.le
lemma suj (j : Y.J) (h : j.2.1+1 < Y.n j.1) : H.su j = ⟨j.1, ⟨j.2.1+1, h⟩⟩ := suP_in j.2.isLt h
lemma suj' (j : Y.J) (h : ¬ j.2.1+1 < Y.n j.1) : H.su j = ⟨S.nx j.1, ⟨0, (H.blk _).n1⟩⟩ := suP_bd j.2.isLt h
theorem lad (hL : Big B lam) : Lad H.su (xG θ l) xH hh := by
  have B0 := H.B0; have B1 := H.B1; have lam0 := H.lam0
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · obtain ⟨s1, h1, s2, h2, s3, h3, s4, h4, P⟩ := H.at_ex hL j
    obtain ⟨t1, t2⟩ := H.tb hL j
    rw [P.uG.1, H.x0_pp j, xG, pp_G]
    change 0 < cr (Y.xx _ _) (Y.xx _ _) (Y.xx _ _)
    rw [H.cr_up]
    refine mul_pos (H.cQ j) ?_
    have e := P.gr.E2.2
    have h20 := ps B0 P.up.lh2
    have U1 := H.Ub j
    have D1 := H.Db j
    have k : |(-(U j).b + (D j).b/8) * (s2 - tq θ l j)| ≤ h2/100 := by
      have a : |-(U j).b + (D j).b/8| ≤ 2*B := by rw [abs_le] at *; constructor <;> linarith [U1.1, U1.2, D1.1, D1.2]
      have L0 : 0 < Lg B lam := Lgp B0 lam0
      refine le_of_mul_le_mul_right ?_ L0
      rw [abs_mul, mul_assoc]
      have big := hL.b1 H.B2
      calc _ ≤ 2*B*(G1 B^15*h2) := by gcongr
        _ = 200*B*G1 B^15*(h2/100) := by ring
        _ ≤ Lg B lam*(h2/100) := by gcongr
        _ = _ := by ring
    have k' := abs_le.1 k
    nlinarith [k'.1, k'.2]
  · obtain ⟨s1, h1, s2, h2, s3, h3, s4, h4, P⟩ := H.at_ex hL j
    obtain ⟨t1, t2⟩ := H.tb hL j
    have eU : xH j = Y.xx j.1 (pp (U j) 0 (D j) 0 (N j)) := by rw [← pp_H]; rfl
    rw [P.uH.1, xG, pp_G, eU]
    change 0 < cr (Y.xx _ _) (Y.xx _ _) (Y.xx _ _)
    rw [H.cr_up]
    refine mul_pos (H.cQ j) ?_
    have h10 := ps B0 P.up.lh1
    nlinarith
  · obtain ⟨s1, h1, s2, h2, s3, h3, s4, h4, P⟩ := H.at_ex hL j
    rw [P.uH.1, P.uG.1, xG, pp_G]
    change 0 < cr (Y.xx _ _) (Y.xx _ _) (Y.xx _ _)
    rw [H.cr_up]
    refine mul_pos (H.cQ j) ?_
    have A0 := P.gr.ar1
    have A1 := ps (G1p B0) A0
    linarith
  · obtain ⟨s1, h1, s2, h2, s3, h3, s4, h4, P⟩ := H.at_ex hL j
    have R := (H.blk j.1).ok
    have eU : xH j = Y.xx j.1 (pp (U j) 0 (D j) 0 (N j)) := by rw [← pp_H]; rfl
    have e := H.hh_pp j 1 (N := N j) (R.Na _ (by omega)) (R.Nb _ (by omega))
    rw [one_smul] at e
    rw [e, P.uH.1, eU]
    change 0 < cr (Y.xx _ _) (Y.xx _ _) (Y.xx _ _)
    rw [H.cr_up]
    refine mul_pos (H.cQ j) ?_
    have := P.ab
    have t0 := (Y.A j.1).t0; have k0 := H.k0 j.1
    have s0 : 0 < 1/((Y.A j.1).t*Y.k j.1) := by positivity
    have := mul_pos s0 this
    linarith
  · obtain ⟨s1, h1, s2, h2, s3, h3, s4, h4, P⟩ := H.at_ex hL (H.su j)
    rw [Equiv.symm_apply_apply] at P
    generalize H.su j = j' at P
    have R := (H.blk j'.1).ok
    have eU : xH j' = Y.xx j'.1 (pp (U j') 0 (D j') 0 (N' j')) := by rw [← pp_H]; rfl
    have e := H.hh_pp j' 1 (N := N' j') (R.Na _ j'.2.isLt.le) (R.Nb _ j'.2.isLt.le)
    rw [one_smul] at e
    rw [e, P.dH.1, eU]
    change 0 < cr (Y.xx _ _) (Y.xx _ _) (Y.xx _ _)
    rw [H.cr_dn]
    refine mul_pos (H.cQ j') ?_
    have := P.be
    have t0 := (Y.A j'.1).t0; have k0 := H.k0 j'.1
    have s0 : 0 < 1/((Y.A j'.1).t*Y.k j'.1) := by positivity
    have := mul_pos s0 this
    linarith
  · by_cases h : j.2.1+1 < Y.n j.1
    · rw [H.suj j h]; show 0 ≤ det2 (hh j) (hh j); rw [det2_self]
    · rw [H.suj' j h]; exact (H.hh_det j.1).le
end Ok
end Sys
end Crumple
