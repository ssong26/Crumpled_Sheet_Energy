import Crumple2.RuF
/-! # The surface near rungs without fold: the outer rays -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
lemma PF_st {M φ ψ : ℝ} {z z' : E2} (h : z 1 ≤ z' 1) (hψ : ∀ x ∈ Icc (z 1) (z' 1), Prof.psi M φ x = ψ) : PF M φ z' = PF M φ z + RJ ψ (z' - z) := by
  have e1 := Prof.eq_of_deriv (a := z 1) (b := z' 1) (fun x _ => Prof.gx_deriv (M := M) (φ := φ) x) (g := fun y => y * cos ψ)
      (fun x hx => by rw [hψ x hx]; simpa using (hasDerivAt_id x).mul_const (cos ψ)) (y := z' 1) ⟨h, le_rfl⟩
  have e2 := Prof.eq_of_deriv (a := z 1) (b := z' 1) (fun x _ => Prof.gz_deriv (M := M) (φ := φ) x) (g := fun y => y * sin ψ)
      (fun x hx => by rw [hψ x hx]; simpa using (hasDerivAt_id x).mul_const (sin ψ)) (y := z' 1) ⟨h, le_rfl⟩
  rw [RJ_apply]; unfold PF; ext i; fin_cases i <;> simp
  · linarith
  · linarith
lemma PF_st' {M φ ψ : ℝ} {z z' : E2} {a b : ℝ} (hz : z 1 ∈ Icc a b) (hz' : z' 1 ∈ Icc a b) (hψ : ∀ x ∈ Icc a b, Prof.psi M φ x = ψ) : PF M φ z' = PF M φ z + RJ ψ (z' - z) := by
  rcases le_total (z 1) (z' 1) with h | h
  · exact PF_st h fun x hx => hψ x ⟨hz.1.trans hx.1, hx.2.trans hz'.2⟩
  · have := PF_st (M := M) (φ := φ) (ψ := ψ) h fun x hx => hψ x ⟨hz'.1.trans hx.1, hx.2.trans hz.2⟩
    rw [this, add_assoc, ← map_add]; simp
lemma RJ_Pl (ψ : ℝ) (x : E2) : RJ ψ x = Pl ψ x := RJ_apply ψ x
namespace Lad
variable {κ : Type*} {nx : Equiv.Perm κ} {G H h : κ → E2} (L : Lad nx G H h)
include L
lemma ry (k : κ) {r : ℝ} (r0 : 0 ≤ r) : H k + r • h k ∈ cell (ed nx G H h (k,3)) ∧ H (nx k) + r • h (nx k) ∈ cell (ed nx G H h (k,3)) := by
  have g4 := L.g4 k; have g5 := L.g5 k; have g6 := L.g6 k
  constructor <;> intro m <;> fin_cases m
  · show 0 ≤ cr (H k) (H k + h k) _; refine le_of_eq ?_; simp [cr, det2]; ring
  · show 0 ≤ cr (H (nx k)) (H k) _
    have : cr (H (nx k)) (H k) (H k + r • h k) = r * cr (H k) (H k + h k) (H (nx k)) := by simp [cr, det2]; ring
    rw [this]; positivity
  · show 0 ≤ cr (H (nx k) + h (nx k)) (H (nx k)) _
    have : cr (H (nx k) + h (nx k)) (H (nx k)) (H k + r • h k) = cr (H (nx k) + h (nx k)) (H (nx k)) (H k) + r * det2 (h k) (h (nx k)) := by simp [cr, det2]; ring
    rw [this]; positivity
  · show 0 ≤ cr (H k) (H k + h k) _
    have : cr (H k) (H k + h k) (H (nx k) + r • h (nx k)) = cr (H k) (H k + h k) (H (nx k)) + r * det2 (h k) (h (nx k)) := by simp [cr, det2]; ring
    rw [this]; positivity
  · show 0 ≤ cr (H (nx k)) (H k) _
    have : cr (H (nx k)) (H k) (H (nx k) + r • h (nx k)) = r * cr (H (nx k) + h (nx k)) (H (nx k)) (H k) := by simp [cr, det2]; ring
    rw [this]; positivity
  · show 0 ≤ cr (H (nx k) + h (nx k)) (H (nx k)) _; refine le_of_eq ?_; simp [cr, det2]; ring
end Lad
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
section
variable (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (Q : Glu H K A F)
include H
/-- the data of the strip over a real ray -/
structure Rs (Y : Sys S) (M : ℕ) (c₀ : ℝ) (v : S.V) (S0 : Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)) : Prop where
  hb : Y.b v = Y.φ v/(8*M)
  P : SP c₀ M (Y.φ v) (Y.k v) S0
  L : LowS (Y.φ v/(8*M)) (Y.k v) S0
  hK : Y.K v = KZ M (Y.φ v) (Y.k v) S0
  hR : Y.R v = ZL M (Y.φ v) (Y.k v) S0
  n : Y.n v = nZ M
lemma Ok.rs' {v : S.V} (r : S.real v) : ∃ S0, Rs Y M c₀ v S0 := by
  obtain ⟨-, hb, n, S0, P, L, a, b, R⟩ := H.real v r; exact ⟨S0, hb, P, L, a, R, n⟩
include hL Q
lemma Ok.KH (j : Y.J) : K (xH j) = yH j ∧ F j (xH j) = yH j ∧ F j (xH (H.su j)) = yH (H.su j) := by
  obtain ⟨-, a, b, -⟩ := Q.F0 j
  exact ⟨(Q.k1 j _ ((H.lad hL).lcell1 j 1).2.1).trans a, a, b⟩
/-- the last rung of a block -/
lemma Ok.gapF {j : Y.J} (h : ¬ j.2.1+1 < Y.n j.1) : Fl F j = (hS.val.L j.1).toContinuousLinearMap := by
  have R := H.blk j.1
  obtain ⟨d, hD⟩ := R.Dn
  have e : j.2.1 = Y.n j.1 - 1 := by have := j.2.isLt; omega
  have e' : j.2.1 + 1 = Y.n j.1 := by have := j.2.isLt; omega
  rw [← e] at hD; rw [R.Nn] at hD
  have hN : N j = gN (Y.b j.1) (-(Y.φ j.1/2)) := by show (Y.R j.1).N (j.2.1+1) = _; rw [e']; exact R.Nn
  rw [H.Fang hL Q j hD hN]
  ext1 x; exact (congrArg (Y.A j.1).G (RJ_Pl _ _)).trans ((H.fr j.1).lp x).symm
/-- the first rung of a block -/
lemma Ok.fstF {j : Y.J} (h : j.2.1 = 0) : Fl F j = (hS.val.L (S.nx.symm j.1)).toContinuousLinearMap := by
  have R := H.blk j.1
  obtain ⟨d, hD⟩ := R.D0
  have r0 : ¬ rr j := by have := R.r0; rwa [← h] at this
  have hN : N j = gN (Y.b j.1) (Y.φ j.1/2) := by
    have := R.ok.f0 _ j.2.isLt r0
    show (Y.R j.1).N (j.2.1+1) = _; rw [this, h]; exact R.N0
  rw [R.N0] at hD
  have hD' : ∀ i, i = 0 → (Y.R j.1).D i = eN d (gN (Y.b j.1) (Y.φ j.1/2)) := by rintro _ rfl; exact hD
  rw [H.Fang hL Q j (hD' _ h) hN]
  ext1 x; exact (congrArg (Y.A j.1).G (RJ_Pl _ _)).trans ((H.fr j.1).lm x).symm
/-- the straight profile near an unfolded rung of a strip -/
lemma Ok.PFF {j : Y.J} (rj : S.real j.1) {S0} (s : Rs Y M c₀ j.1 S0) {ψ : ℝ} (f : Flt M (Y.φ j.1) (Y.k j.1) S0 j.2.1 ψ) :
    Fl F j = (Y.A j.1).cj (RJ ψ) ∧ ∀ x, |((Y.A j.1).z x) 1 - (U j).b| ≤ 1 → (Y.A j.1).act (PF M (Y.φ j.1)) x = F j x := by
  obtain ⟨d, hD⟩ := f.D
  have eF : Fl F j = (Y.A j.1).cj (RJ ψ) := H.Fang hL Q j (d := d) (by show (Y.R j.1).D _ = _; rw [s.hR, s.hb]; exact hD) (by show (Y.R j.1).N _ = _; rw [s.hR, s.hb]; exact f.N)
  refine ⟨eF, fun x hx => ?_⟩
  have k0 := H.k0 j.1; have t0 := (Y.A j.1).t0
  have hU : U j = (ZL M (Y.φ j.1) (Y.k j.1) S0).U j.2.1 := by show (Y.R j.1).U _ = _; rw [s.hR]
  have zH : (Y.A j.1).z (xH j) = pt (Y.k j.1/8) (U j).b := by
    rw [show (Y.A j.1).z (xH j) = ph (Y.k j.1) (U j) from (Y.A j.1).z_zinv _, hU, f.U, ph_pf]; rfl
  have aH : (Y.A j.1).act (PF M (Y.φ j.1)) (xH j) = yH j := by
    show _ + (Y.A j.1).t • (Y.A j.1).G (PF M (Y.φ j.1) ((Y.A j.1).z (xH j))) = (Y.A j.1).t • (Y.A j.1).G (Casc.sp _ _ (U j))
    rw [(H.fr j.1).b, zero_add, zH, hU, s.hb]; congr 2
    rw [f.U]; exact (sp_pf s.P s.L _).symm
  have st := PF_st' (M := M) (φ := Y.φ j.1) (z := (Y.A j.1).z (xH j)) (z' := (Y.A j.1).z x) (a := (U j).b - 1) (b := (U j).b + 1) (by rw [zH]; simp [pt]) (by constructor <;> linarith [abs_le.1 hx]) (by rw [hU]; exact f.p)
  have key : (Y.A j.1).act (PF M (Y.φ j.1)) x = (Y.A j.1).act (PF M (Y.φ j.1)) (xH j) + (Y.A j.1).G (RJ ψ ((Y.A j.1).g (x - xH j))) := by
    show _ + (Y.A j.1).t • (Y.A j.1).G (PF M (Y.φ j.1) ((Y.A j.1).z x)) = _ + (Y.A j.1).t • (Y.A j.1).G (PF M (Y.φ j.1) ((Y.A j.1).z (xH j))) + _
    rw [st, map_add, smul_add, add_assoc]; congr 2
    rw [← map_smul, ← map_smul]; congr 2
    have := Sim.g_diff (𝒮 := Y.A j.1) x ((Y.A j.1).z (xH j)); rw [Sim.zinv_z] at this; exact this.symm
  rw [key, aH, ← (H.KH hL Q j).2.1]
  have : F j x = F j (xH j) + Fl F j (x - xH j) := by
    show (F j).b + (F j).L x = (F j).b + (F j).L (xH j) + (F j).L (x - xH j); rw [map_sub]; abel
  rw [this, eF]; rfl
/-- on the outer ray of an unfolded rung the surface is flat for some length -/
lemma Ok.ray {j : Y.J} (r : ¬ rr j) : ∃ ρ : ℝ, 0 < ρ ∧ K (xH j + ρ • hh j) = F j (xH j + ρ • hh j) := by
  have L := H.lad hL
  have t0 := (Y.A j.1).t0
  have lin : ∀ (Lv : E2 →ₗᵢ[ℝ] E3), Fl F j = Lv.toContinuousLinearMap → K (xH j) = Lv (xH j) → K (xH j + (1:ℝ) • hh j) = Lv (xH j + (1:ℝ) • hh j) → ∃ ρ : ℝ, 0 < ρ ∧ K (xH j + ρ • hh j) = F j (xH j + ρ • hh j) := fun Lv e a b => by
    refine ⟨1, one_pos, ?_⟩
    have : F j (xH j + (1:ℝ) • hh j) = F j (xH j) + Fl F j ((1:ℝ) • hh j) := by
      show (F j).b + (F j).L _ = (F j).b + (F j).L (xH j) + (F j).L _; rw [map_add, add_assoc]
    refine Eq.trans ?_ this.symm
    rw [e, (H.KH hL Q j).2.1, ← (H.KH hL Q j).1, a, b, map_add]; rfl
  by_cases h1 : j.2.1 + 1 < Y.n j.1
  swap
  · have e : ∀ ρ : ℝ, 0 ≤ ρ → K (xH j + ρ • hh j) = hS.val.L j.1 (xH j + ρ • hh j) := fun ρ h => by
      rw [Q.k3 j _ (L.ry j h).1]; unfold Bm; rw [if_neg h1]
    have e0 := e 0 le_rfl; rw [zero_smul, add_zero] at e0
    exact lin _ (H.gapF hL Q h1) e0 (e 1 zero_le_one)
  by_cases h0 : j.2.1 = 0
  · have e : ∀ ρ : ℝ, 0 ≤ ρ → K (xH j + ρ • hh j) = hS.val.L (S.nx.symm j.1) (xH j + ρ • hh j) := fun ρ h => by
      have m := (L.ry (H.su.symm j) h).2
      rw [Equiv.apply_symm_apply] at m
      rw [Q.k3 _ _ m]
      have := H.ray_B' (H.su.symm j) h
      rw [Equiv.apply_symm_apply] at this
      rw [this]; exact H.ray_dn j h0 h
    have e0 := e 0 le_rfl; rw [zero_smul, add_zero] at e0
    exact lin _ (H.fstF hL Q h0) e0 (e 1 zero_le_one)
  have rj : S.real j.1 := by
    by_contra c; have := (H.flat j.1 c).2.1; omega
  obtain ⟨S0, s⟩ := H.rs' rj
  have hr : ¬ (ZL M (Y.φ j.1) (Y.k j.1) S0).r j.2.1 := by rw [← s.hR]; exact r
  obtain ⟨ψ, f⟩ := flt s.P s.L (by rw [← s.n]; exact j.2.isLt) hr
  obtain ⟨-, pf⟩ := H.PFF hL Q rj s f
  obtain ⟨n2, u0, u1⟩ := H.str rj
  have hU : U j = (ZL M (Y.φ j.1) (Y.k j.1) S0).U j.2.1 := by show (Y.R j.1).U _ = _; rw [s.hR]
  have w0 := f.w0.resolve_left h0
  have w1 := f.w1.resolve_left (by rw [← s.n]; omega)
  rw [← hU] at w0 w1
  have kp := H.kp j.1
  -- a far point beside the bend
  have far : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (∀ x : E2, x 1 = (U j).b + σ → x ∈ Gp M (Y.φ j.1)) → K ((Y.A j.1).zinv (pt (Y.k j.1/8+1) ((U j).b + σ))) = F j ((Y.A j.1).zinv (pt (Y.k j.1/8+1) ((U j).b + σ))) := fun σ hσ hg => by
    set p := (Y.A j.1).zinv (pt (Y.k j.1/8+1) ((U j).b + σ)) with hp
    have zp : (Y.A j.1).z p = pt (Y.k j.1/8+1) ((U j).b + σ) := (Y.A j.1).z_zinv _
    have z0 : ((Y.A j.1).z p) 0 = Y.k j.1/8+1 := by rw [zp]; rfl
    have z1 : ((Y.A j.1).z p) 1 = (U j).b + σ := by rw [zp]; rfl
    have hσ' : |σ| ≤ 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    obtain ⟨σ1, σ2⟩ := abs_le.1 hσ'
    obtain ⟨j', e1, h', m⟩ := H.mem3 n2 (p := p) (by rw [z0]; linarith) (by rw [u0, z1]; linarith) (by rw [u1, z1]; linarith)
    rw [Q.k3 j' p m, ← pf p (by rw [z1, add_sub_cancel_left]; exact hσ')]
    unfold Bm; rw [if_pos h', e1, s.hK]
    show _ + _ • _ = _ + _ • _; rw [s.P.KS_gap (by rw [z0]; linarith) (hg _ z1)]
  -- the segment to the neighbour
  have cross : ∀ σ β : ℝ, (σ = 1 ∨ σ = -1) → 0 < β → ∀ q, K q = F j q → (Y.A j.1).z q = pt (Y.k j.1/8) ((U j).b - σ*β) → K ((Y.A j.1).zinv (pt (Y.k j.1/8+1) ((U j).b + σ))) = F j ((Y.A j.1).zinv (pt (Y.k j.1/8+1) ((U j).b + σ))) →
      ∃ ρ : ℝ, 0 < ρ ∧ K (xH j + ρ • hh j) = F j (xH j + ρ • hh j) := fun σ β hσ β0 q hq zq hp => by
    have := rig_F Q.lip (F j) hq hp (t := β/(β+1)) (by positivity) (by rw [div_le_one (by positivity)]; linarith)
    have e : q + (β/(β+1)) • ((Y.A j.1).zinv (pt (Y.k j.1/8+1) ((U j).b + σ)) - q) = xH j + ((Y.A j.1).t*(β/(β+1))) • hh j := by
      rw [H.ray_z, mul_div_cancel_left₀ _ t0.ne']
      have a : ∀ x y : E2, ∀ t : ℝ, (Y.A j.1).zinv x + t • ((Y.A j.1).zinv y - (Y.A j.1).zinv x) = (Y.A j.1).zinv (x + t • (y - x)) := fun x y t => by
        have := lin1 (Y.A j.1) x 0 (y-x) t 1; simpa using this
      rw [← (Y.A j.1).zinv_z q, a, zq]; congr 1
      have ua : (U j).a = 1/8 := (H.blk j.1).ok.Ua _ j.2.isLt
      ext i; fin_cases i <;> simp [pt, ph, ua] <;> field_simp <;> ring
    rw [e] at this
    exact ⟨(Y.A j.1).t*(β/(β+1)), by positivity, this⟩
  have R := (H.blk j.1).ok
  have gp : ∀ i, i+1 < Y.n j.1 → ((Y.R j.1).U i).b < ((Y.R j.1).U (i+1)).b := fun i hi => by
    have w := R.win _ hi 0 ⟨by norm_num, le_rfl⟩
    rw [zero_mul, add_zero] at w
    have g0 : 0 < (Y.R j.1).g i := ps H.B0 (n := 1) (by rwa [pow_one])
    rw [R.nU _ hi]; show _ < _ + (0 * _ + _ * _); rw [R.Nb _ (by omega)]; linarith
  have zU : ∀ i (hi : i < Y.n j.1), (Y.A j.1).z (xH ⟨j.1, ⟨i, hi⟩⟩) = pt (Y.k j.1/8) ((Y.R j.1).U i).b := fun i hi => by
    rw [show (Y.A j.1).z (xH ⟨j.1, ⟨i, hi⟩⟩) = ph (Y.k j.1) ((Y.R j.1).U i) from (Y.A j.1).z_zinv _]
    unfold ph; rw [R.Ua _ hi]; ext m; fin_cases m <;> simp [pt]; ring
  rcases f.g with ⟨-, g⟩ | ⟨-, g⟩
  · rw [← hU] at g
    have g1 := gp _ h1
    refine cross (-1) (((Y.R j.1).U (j.2.1+1)).b - (U j).b) (.inr rfl) (sub_pos.2 g1) (xH (H.su j)) ((H.KH hL Q _).1.trans (H.KH hL Q j).2.2.symm) ?_ (far (-1) (.inr rfl) (by intro x hx; exact g x (by linarith)))
    rw [H.suj j h1, zU]; congr 1; ring
  · rw [← hU] at g
    have i1 : j.2.1 - 1 + 1 = j.2.1 := by omega
    have hi : j.2.1 - 1 < Y.n j.1 := by have := j.2.isLt; omega
    have g1 := gp (j.2.1-1) (by rw [i1]; exact j.2.isLt)
    rw [i1] at g1
    have es : H.su.symm j = ⟨j.1, ⟨j.2.1-1, hi⟩⟩ := by
      rw [Equiv.symm_apply_eq, H.suj _ (by show j.2.1 - 1 + 1 < Y.n j.1; rw [i1]; exact j.2.isLt)]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext i1.symm))
    refine cross 1 ((U j).b - ((Y.R j.1).U (j.2.1-1)).b) (.inl rfl) (sub_pos.2 g1) (xH (H.su.symm j)) ?_ ?_ (far 1 (.inl rfl) g)
    · rw [(H.KH hL Q _).1, ← (H.KH hL Q (H.su.symm j)).2.1]; exact H.FF hL Q r _
    · rw [es, zU]; congr 1; ring
end
end Sys
end Crumple
