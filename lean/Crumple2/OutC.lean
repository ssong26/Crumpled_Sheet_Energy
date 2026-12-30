import Crumple2.OutB
/-! # Far away the surface is the cone with bends -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI}
/-- size of the region where the surface is changed -/
def Ro (B lam c : ℝ) : ℝ := B^2*(3*B*lam + 2*B^4*c⁻¹^3 + 2*B)
section
variable (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (Q : Glu H K A F) (c0 : 0 < c)
include H
lemma yF {v : S.V} (r : S.real v) (x : E2) : (hS.val.F v).s x = (Y.A v).t*((Y.A v).z x) 0 ∧ (hS.val.F v).y x = (Y.A v).t*((Y.A v).z x) 1 := by
  obtain ⟨-, g, -⟩ := (H.real v r).1
  have t0 := (Y.A v).t0
  have e : ∀ i, (Y.A v).t*((Y.A v).z x) i = ((Y.A v).g x) i := fun i => by
    unfold Sim.z; rw [(H.fr v).a, sub_zero]; simp; field_simp
  rw [e, e, g, gf_apply]
  constructor
  · show ⟪x - 0, _⟫_ℝ = _; rw [sub_zero]; rfl
  · show ⟪x - 0, _⟫_ℝ = _; rw [sub_zero]; rfl
lemma hwF {v : S.V} (r : S.real v) : (hS.val.F v).hw M (1 * S.κ v) = (Y.A v).t * Prof.WW M (Y.φ v) := by
  unfold Fold.hw; rw [one_mul, H.t, (H.real v r).1.1]
lemma BEF {v : S.V} (r : S.real v) (x : E2) : (hS.val.F v).BE M (1 * S.κ v) x = PFa Y M v x := by
  obtain ⟨e, -, g⟩ := (H.real v r).1
  obtain ⟨a, b⟩ := yF H r x
  have t0 := (Y.A v).t0
  unfold Fold.BE
  rw [one_mul, ← H.t, if_neg t0.ne', a, b, ← e, mul_div_cancel_left₀ _ t0.ne']
  show (0:E3) + _ = (Y.A v).b + (Y.A v).t • (Y.A v).G (PF M (Y.φ v) ((Y.A v).z x))
  rw [(H.fr v).b, zero_add, zero_add, g]
  simp only [PF, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  module
include hL Q c0
omit Q c0 hL in
lemma WB {u : S.V} (r : S.real u) : 0 < Prof.WW M (Y.φ u) ∧ Prof.WW M (Y.φ u) + 2 ≤ B := by
  obtain ⟨n2, -, w⟩ := H.str r
  obtain ⟨S0, s⟩ := H.rs' r
  have := (H.UB u (i := Y.n u - 1) (by omega)).2.1; simp only [Ob, pow_one, pow_zero, mul_one] at this
  refine ⟨?_, by rw [← w]; exact (le_abs_self _).trans this⟩
  have M0 : (0:ℝ) < M := by linarith [s.P.M0]
  have := Prof.dd_ge M0.le s.P.φ0 s.P.φ1; unfold Prof.WW
  have : (0:ℝ) ≤ 4*M/15 := by positivity
  linarith
omit hL in
lemma stripK {x : E2} (hx : x ∉ box l (Ro B lam c)) {v : S.V} (r : S.real v) (h1 : |((Y.A v).z x) 1| ≤ Prof.WW M (Y.φ v) + 2) (h0 : Y.k v/8 ≤ ((Y.A v).z x) 0) :
    Y.k v*(69/32) ≤ ((Y.A v).z x) 0 ∧ K x = PFa Y M v x := by
  have B0 := H.B0; have lam0 := H.lam0; have l0 := H.rs.l0
  have ic : 0 < c⁻¹ := by positivity
  have sz : Rb B lam ≤ Ro B lam c := by unfold Rb Ro; gcongr; linarith [show 0 ≤ 2*B^4*c⁻¹^3 by positivity]
  have k0 := H.k0 v
  have far : Y.k v*(69/32) ≤ ((Y.A v).z x) 0 := by
    by_contra q; push Not at q
    have := strip_b H r le_rfl (x := x) (by linarith) q.le h1
    rw [add_zero] at this; exact hx (box_mono l0.le sz this)
  obtain ⟨n2, u0, u1⟩ := H.str r
  obtain ⟨j, e, hj, m⟩ := H.mem3 n2 h0 (by rw [u0]; linarith [(abs_le.1 h1).1]) (by rw [u1]; linarith [(abs_le.1 h1).2])
  refine ⟨far, ?_⟩
  subst e
  obtain ⟨S0, s⟩ := H.rs' r
  rw [Q.k3 j x m]; unfold Bm; rw [if_pos hj, s.hK]
  show _ + _ • _ = _ + _ • _; rw [s.P.KS_far far]
/-- the formula away from the core -/
lemma farK {x : E2} (hx : x ∉ box l (Ro B lam c)) :
    (∃ v, S.real v ∧ Y.k v*(69/32) ≤ ((Y.A v).z x) 0 ∧ |((Y.A v).z x) 1| ≤ Prof.WW M (Y.φ v) + 2 ∧ K x = PFa Y M v x) ∨
    (K x = hS.val.cone x ∧ ∀ v, S.real v → |((Y.A v).z x) 1| < Prof.WW M (Y.φ v) + 2 → ((Y.A v).z x) 0 < Y.k v/8) := by
  have B0 := H.B0; have lam0 := H.lam0; have l0 := H.rs.l0
  have ic : 0 < c⁻¹ := by positivity
  have sz : Rb B lam ≤ Ro B lam c := by unfold Rb Ro; gcongr; linarith [show 0 ≤ 2*B^4*c⁻¹^3 by positivity]
  by_cases k : ∃ v, S.real v ∧ |((Y.A v).z x) 1| ≤ Prof.WW M (Y.φ v) + 2 ∧ Y.k v/8 ≤ ((Y.A v).z x) 0
  · obtain ⟨v, r, h1, h0⟩ := k
    obtain ⟨a, b⟩ := stripK H Q c0 hx r h1 h0
    exact .inl ⟨v, r, a, h1, b⟩
  · push Not at k
    right
    refine ⟨?_, fun v r h => k v r h.le⟩
    obtain ⟨⟨j, i⟩, hi⟩ := (H.ltile hL).cov x
    by_cases i3 : i = 3
    swap
    · exact absurd (box_mono l0.le sz (inner_b H hL i3 hi)) hx
    subst i3
    by_cases hj : j.2.1+1 < Y.n j.1
    · -- in a strip
      exfalso
      have r : S.real j.1 := by by_contra c; have := (H.flat j.1 c).2.1; omega
      obtain ⟨n2, u0, u1⟩ := H.str r
      have t0 := (Y.A j.1).t0
      have q0 : 0 ≤ cr (xH j) (xH j + hh j) x := hi 0
      have q1 : 0 ≤ cr (xH (H.su j)) (xH j) x := hi 1
      have q2 : 0 ≤ cr (xH (H.su j) + hh (H.su j)) (xH (H.su j)) x := hi 2
      obtain ⟨g, g0, hg⟩ := c3p H hj
      rw [ed0 H] at q0; rw [hg] at q1; rw [ed2 H] at q2
      have e := H.suj j hj
      have q0 := nonneg_of_mul_nonneg_right q0 t0
      have q1 := nonneg_of_mul_nonneg_right q1 g0
      have q2 := nonneg_of_mul_nonneg_right q2 (Y.A _).t0
      have ej : (H.su j).1 = j.1 := by rw [e]
      rw [ej, show U (H.su j) = (Y.R j.1).U (j.2.1+1) by rw [e]; rfl] at q2
      have R := (H.blk j.1).ok
      have m0 := R.mono_b (i := 0) (j := j.2.1) (Nat.zero_le _) j.2.isLt
      have m1 := R.mono_b (i := j.2.1+1) (j := Y.n j.1 - 1) (by omega) (by omega)
      have : ((Y.R j.1).U j.2.1).b = (U j).b := rfl
      have := k j.1 r (abs_le.2 ⟨by linarith, by linarith⟩)
      linarith
    · have q0 : 0 ≤ cr (xH j) (xH j + hh j) x := hi 0
      have q2 : 0 ≤ cr (xH (H.su j) + hh (H.su j)) (xH (H.su j)) x := hi 2
      rw [ed0 H] at q0; rw [ed2 H] at q2
      have q0 := nonneg_of_mul_nonneg_right q0 (Y.A _).t0
      have q2 := nonneg_of_mul_nonneg_right q2 (Y.A _).t0
      have e := H.suj' j hj
      have U0 : ∀ v, ((Y.R v).U 0).b ≤ 0 ∧ 0 ≤ ((Y.R v).U (Y.n v - 1)).b := fun v => by
        by_cases r : S.real v
        · obtain ⟨n2, u0, u1⟩ := H.str r
          have := (WB H r).1
          rw [u0, u1]; constructor <;> linarith
        · obtain ⟨-, n1, -, -, R⟩ := H.flat v r
          rw [n1, R]; simp [RF, pl]
      have ej : (H.su j).1 = S.nx j.1 := by rw [e]
      rw [ej, show U (H.su j) = (Y.R (S.nx j.1)).U 0 by rw [e]; rfl] at q2
      rw [show U j = (Y.R j.1).U (Y.n j.1 - 1) from congrArg (Y.R j.1).U (by have := j.2.isLt; omega)] at q0
      obtain ⟨p, p0, -, -, hp⟩ := frQ H j.1
      obtain ⟨p', p0', -, -, hp'⟩ := frQ H (S.nx j.1)
      have t0 := (Y.A j.1).t0; have t0' := (Y.A (S.nx j.1)).t0
      have a1 := (U0 j.1).2; have a2 := (U0 (S.nx j.1)).1
      rw [gapK H Q hj hi, secQ H c0 j.1 ?_ ?_]
      · rw [← (hp x).2]; have : 0 ≤ ((Y.A j.1).z x) 1 := by linarith
        positivity
      · have sw : ∀ p q : E2, det2 p q = - det2 q p := fun p q => by simp [det2]; ring
        rw [sw, ← (hp' x).2]
        have : 0 ≤ -((Y.A (S.nx j.1)).z x) 1 := by linarith
        have : 0 ≤ p'*((Y.A (S.nx j.1)).t*-((Y.A (S.nx j.1)).z x) 1) := by positivity
        linarith
omit Q
lemma one' {v u u' : S.V} {x : E2} (hx : x ∈ S.Sec l v) {α β : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (e : x = α • ph l (S.P u) + β • ph l (S.P (S.nx u))) (hu : (u' = u ∧ 0 < α) ∨ (u' = S.nx u ∧ 0 < β)) : u' = v ∨ u' = S.nx v := by
  classical
  obtain ⟨α', a', β', b', e'⟩ := hx
  have k := DFunLike.congr_fun (hS.val.one u v α a β b α' a' β' b' (e.symm.trans e')) u'
  simp only [Finsupp.add_apply, Finsupp.single_apply] at k
  by_contra q; push Not at q
  rw [if_neg q.1, if_neg q.2] at k
  rcases hu with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [if_pos rfl] at k; split_ifs at k <;> linarith
  · rw [if_pos rfl] at k; split_ifs at k <;> linarith
include Q
theorem out (hlc : 4*B^2 < c^3*lam) {r : ℝ} (hr : Ro B lam c ≤ r) : hS.val.Out M 1 r K := by
  intro v x hv hx'
  have B0 := H.B0; have lam0 := H.lam0; have l0 := H.rs.l0
  have hx : x ∉ box l (Ro B lam c) := fun h => hx' (box_mono l0.le hr h)
  have ic : 0 < c⁻¹ := by positivity
  -- a real side of the sector
  have side : ∀ u q, S.real u → ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → x = α • ph l (S.P u) + β • ph l (S.P q) → c*l ≤ |det2 (ph l (S.P u)) (ph l (S.P q))| → |(hS.val.F u).y x| ≤ (hS.val.F u).hw M (1 * S.κ u) → K x = (hS.val.F u).BE M (1 * S.κ u) x := fun u q r α β a b e hdt hy => by
    have t0 := (Y.A u).t0
    obtain ⟨W0, W1⟩ := WB H r
    rw [(yF H r x).2, hwF H r, abs_mul, abs_of_pos t0] at hy
    have hy := le_of_mul_le_mul_left hy t0
    have low := z0low H c0 r (ipb (hS := hS) c0 u q) hdt a b e (by linarith)
    rw [BEF H r]
    have k0 := H.k0 u
    have far : Y.k u*(69/32) ≤ ((Y.A u).z x) 0 := by
      by_contra q; push Not at q
      exact hx (strip_b H r (by positivity) low q.le (by linarith))
    exact (stripK H Q c0 hx r (by linarith) (by linarith)).2
  refine ⟨fun r hy => ?_, fun r hy => ?_, fun h1 h2 => ?_⟩
  · obtain ⟨α, a, β, b, e⟩ := hv
    exact side v _ r α β a b e ((arb (hS := hS) v).trans (le_abs_self _)) hy
  · obtain ⟨α, a, β, b, e⟩ := hv
    refine side (S.nx v) v r β α b a (by rw [e, add_comm]) ?_ hy
    have : det2 (ph l (S.P (S.nx v))) (ph l (S.P v)) = - det2 (ph l (S.P v)) (ph l (S.P (S.nx v))) := by simp [det2]; ring
    rw [this, abs_neg]; exact (arb (hS := hS) v).trans (le_abs_self _)
  · rcases farK H hL Q c0 hx with ⟨u, r, f, z1, e'⟩ | ⟨e, -⟩
    swap
    · rw [e, hS.val.cone_eq hv]
    obtain ⟨W0, W1⟩ := WB H r
    have k0 := H.k0 u; have t0 := (Y.A u).t0
    obtain ⟨d1, d2⟩ := sec_far H c0 hlc r (x := x) (by linarith) (z1.trans W1)
    obtain ⟨S0, s⟩ := H.rs' r
    have M0 : (0:ℝ) < M := by linarith [s.P.M0]
    obtain ⟨p, p0, -, -, hp⟩ := frQ H u
    have h1' := (hp x).2; rw [real_Q hS c0 r] at h1'
    have sw : ∀ p q : E2, det2 p q = - det2 q p := fun p q => by simp [det2]; ring
    have bad : u = v ∨ u = S.nx v → Prof.WW M (Y.φ u) < |((Y.A u).z x) 1| := fun h => by
      have : (hS.val.F u).hw M (1 * S.κ u) < |(hS.val.F u).y x| := by
        rcases h with rfl | rfl
        · exact h1 r
        · exact h2 r
      rw [(yF H r x).2, hwF H r, abs_mul, abs_of_pos t0] at this
      exact lt_of_mul_lt_mul_left this t0.le
    rw [e', ← hS.val.cone_eq hv]
    rcases le_total 0 (((Y.A u).z x) 1) with s0 | s0
    · have sec : x ∈ S.Sec l u := (sec_iff hS.val u x).2 ⟨by rw [← h1']; positivity, d1.le⟩
      have w := bad (by
        obtain ⟨α, a, β, b, e⟩ := sec
        refine one' H hL c0 hv a b e (.inl ⟨rfl, ?_⟩)
        have := (det2_lin (ph l (S.P u)) (ph l (S.P (S.nx u))) α β).2; rw [← e] at this
        have ar := det_pos hS.val u
        rw [this] at d1; exact pos_of_mul_pos_left d1 ar.le)
      rw [abs_of_nonneg s0] at w
      rw [act0 H u _ x ((PF_far M0 s.P.φ0 s.P.φ1 _).1 w.le), hS.val.cone_eq sec]
      exact ((H.fr u).lp x).symm
    · have sec : x ∈ S.Sec l (S.pv u) := (sec_iff hS.val _ x).2 ⟨d2.le, by
        rw [nx_pv, sw, ← h1']
        have : 0 ≤ -((Y.A u).z x) 1 := by linarith
        have : 0 ≤ p*((Y.A u).t*-((Y.A u).z x) 1) := by positivity
        linarith⟩
      have w := bad (by
        obtain ⟨α, a, β, b, e⟩ := sec
        refine one' H hL c0 hv a b e (.inr ⟨(nx_pv u).symm, ?_⟩)
        have := (det2_lin (ph l (S.P (S.pv u))) (ph l (S.P (S.nx (S.pv u)))) α β).1; rw [← e] at this
        have ar := det_pos hS.val (S.pv u)
        rw [this] at d2; exact pos_of_mul_pos_left d2 ar.le)
      rw [abs_of_nonpos s0] at w
      rw [act0 H u _ x ((PF_far M0 s.P.φ0 s.P.φ1 _).2 (by linarith)), hS.val.cone_eq sec]
      exact ((H.fr u).lm x).symm
end
end Sys
end Crumple
