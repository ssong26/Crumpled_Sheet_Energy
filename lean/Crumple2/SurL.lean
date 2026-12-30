import Crumple2.SurR
/-! # Vertices that are only one straight fold -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
namespace Casc
lemma EdV.row {u v : Vt} (h : EdV u v) (hu : rk u ≤ 6) : rw' v ≤ 1 := by
  rcases u with j | j | _ | _ | _ | j | j | ⟨j, i⟩ | ⟨j, i⟩ | ⟨j, i⟩ | ⟨j, i⟩ <;> rcases v with j' | j' | _ | _ | _ | j' | j' | ⟨j', i'⟩ | ⟨j', i'⟩ | ⟨j', i'⟩ | ⟨j', i'⟩ <;>
    simp only [EdV, eV, rk, rw', or_false, false_or] at h hu ⊢ <;> omega
lemma rk_rw {u : Vt} (h : 7 ≤ rk u) : rw' u = (rk u - 1)/6 := by
  rcases u with j | j | _ | _ | _ | j | j | ⟨j, i⟩ | ⟨j, i⟩ | ⟨j, i⟩ | ⟨j, i⟩ <;> simp only [rk, rw'] at h ⊢ <;> omega
end Casc
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
namespace Su
variable {H : Y.Ok M c₀ c B lam θ l hS} {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} (U : Su H K A F E S0) {cc : ℝ}
include U
/-- a point of an edge of a strip, not at the hole, is not a corner of the hole -/
lemma nob {x : E2} {v : S.V} (e : ∃ y, E v ((Y.A v).z x) ((Y.A v).z y)) (hx : Y.k v/8 < ((Y.A v).z x) 0) :
    (∀ j : Y.J, x ≠ xG θ l j) ∧ (∀ j : Y.J, x ≠ xH j) := by
  obtain ⟨y, e⟩ := e
  obtain ⟨j, rfl, hj, hc'⟩ := U.h.o.cell H e
  refine ⟨fun j' q => ?_, fun j' q => ?_⟩
  · subst q; have := H.jG U.hL j' hc'; simp at this
  · subst q; have := (H.only3 U.hL hj hc' hx (H.sH U.hL j').1).1; simp at this
lemma nG {x : E2} {t θ' l' : ℝ} {D : E2 →L[ℝ] E3} (k : Ki H E S0 D x t θ' l') {j : Y.J} (h : x = xG θ l j) : t = 1 := by
  cases k
  case O => rfl
  case G j' => rfl
  case H j' _ _ => exact absurd h.symm (H.GnH U.hL _ _)
  case B v r k w rv e hx n d => exact absurd h ((U.nob e hx).1 j)
/-- the end of the crease of a rung -/
lemma nW {j : Y.J} (r : rr j) : E j.1 ((Y.A j.1).z (xW j)) ((Y.A j.1).z (xH j)) := by
  have := U.h.o.sym (U.h.o.w j.2 r)
  have e1 : (Y.A j.1).z (xW j) = ph (Y.k j.1) (pp (Sys.U j) ((Y.R j.1).w j.2) (Sys.D j) 0 (N' j)) := (Y.A j.1).z_zinv _
  have e2 : (Y.A j.1).z (xH j) = ph (Y.k j.1) (Sys.U j) := (Y.A j.1).z_zinv _
  rw [e1, e2]; exact this
lemma nW0 {j : Y.J} (r : rr j) : Y.k j.1/8 < ((Y.A j.1).z (xW j)) 0 := by
  have k1 := H.kp j.1
  rw [show (Y.A j.1).z (xW j) = ph (Y.k j.1) (pp (Sys.U j) ((Y.R j.1).w j.2) (Sys.D j) 0 (N' j)) from (Y.A j.1).z_zinv _]
  show _ < Y.k j.1 * (_ + (_ * _ + 0 * _))
  rw [show (Sys.U j).a = 1/8 from (H.blk j.1).ok.Ua _ j.2.isLt, show (Sys.D j).a = 1 from (H.blk j.1).ok.Da _ j.2.isLt]
  have w0 := (H.blk j.1).ok.w0 _ j.2.isLt
  have B0 := H.B0
  have : 0 < (Y.R j.1).w j.2 := by by_contra q; push Not at q; nlinarith
  nlinarith
lemma tW {j : Y.J} (rj : rr j) {x : E2} (hx : x = xW j) {t θ' l' : ℝ} {D : E2 →L[ℝ] E3} (k : Ki H E S0 D x t θ' l') : (Y.A j.1).t/2 ≤ t := by
  have t1 := (H.fr j.1).t1
  have eW := U.nW rj; have zW := U.nW0 rj
  rw [← hx] at eW zW
  cases k
  case O => linarith [(Y.A j.1).t0]
  case G j' => linarith [(Y.A j.1).t0]
  case H j' _ _ => exact absurd rfl ((U.nob ⟨_, eW⟩ zW).2 j')
  case B v r k w rv e hx' n d =>
    obtain rfl : v = j.1 := by
      obtain ⟨y, e⟩ := e
      obtain ⟨j1, e1, hj, hc'⟩ := U.h.o.cell H e
      obtain ⟨j2, e2, hj2, hc2⟩ := U.h.o.cell H eW
      subst e1
      rw [← e2]; exact ((H.only3 U.hL hj hc' hx' hc2).2 hj2).symm
    have s := U.s _ rv
    have D := s.P.bd
    have k0 : 0 < Y.k j.1 := by linarith [H.kp j.1]
    rw [s.hE] at eW
    obtain ⟨m, h⟩ := eW
    have key : ∃ u v, EdV u v ∧ ((Y.A j.1).z x) 0 = Y.k j.1 * ((S0 j.1).V u).a ∧ ((Y.A j.1).z (xH j)) 0 = Y.k j.1 * ((S0 j.1).V v).a := by
      rcases h with ⟨u, v, e, -, a, b⟩ | ⟨u, v, e, -, a, b⟩ <;>
      · have a0 := congrArg (fun z : E2 => z 0) a; have b0 := congrArg (fun z : E2 => z 0) b
        refine ⟨u, v, e, ?_, ?_⟩
        · simpa [pt, rflP, ph] using a0
        · simpa [pt, rflP, ph] using b0
    obtain ⟨u, v, e1, au, av⟩ := key
    have av' : ((S0 j.1).V v).a = 1/8 := by
      rw [H.zH j] at av; exact mul_left_cancel₀ k0.ne' (by linarith)
    have aw : ((Y.A j.1).z x) 0 = Y.k j.1 * ((S0 j.1).V w).a := by
      rcases n.z with h | h <;> rw [h] <;> simp [rflP, pt, ph]
    have auw : ((S0 j.1).V u).a = ((S0 j.1).V w).a := mul_left_cancel₀ k0.ne' (au.symm.trans aw)
    have au8 : 1/8 < ((S0 j.1).V u).a := by rw [au] at hx'; by_contra q; push Not at q; nlinarith
    have ru := rk7 D e1 au8
    obtain ⟨w', ew⟩ := n.e
    have rw7 := n.rk
    have hv0 : (S0 j.1).V0 := D.h0
    have x0 := D.x0
    have rv6 : Casc.rk v ≤ 6 := by
      by_contra q; push Not at q
      have := Cas.xk_eq hv0 (Or.symm e1 : EdV v u)
      rw [av', max_eq_right (by omega), ← x0] at this
      have h6 := Cas.xk_mono (S := S0 j.1) (le_refl 6) q
      have : (S0 j.1).xk 6 = (S0 j.1).xA' 0 := rfl
      linarith
    have ruw : Casc.rk u = Casc.rk w := by
      have a := Cas.xk_eq hv0 e1; have b := Cas.xk_eq hv0 ew
      rw [max_eq_right (by omega)] at a b
      rcases lt_trichotomy (Casc.rk u) (Casc.rk w) with q | q | q
      · have := Cas.xk_mono (S := S0 j.1) (by omega) q; linarith
      · exact q
      · have := Cas.xk_mono (S := S0 j.1) (by omega) q; linarith
    have : r ≤ 1 := by
      rw [← n.r, rk_rw rw7, ← ruw, ← rk_rw ru]; exact EdV.row (Or.symm e1 : EdV v u) rv6
    have t0 := (Y.A j.1).t0
    interval_cases r <;> norm_num <;> linarith
theorem r_kind (h0 : 0 < cc) (h1 : cc ≤ cU c₀ B lam) (h2 : Cg B c₀ ≤ cc⁻¹) (w : (U.N h0 h1 h2).W) :
    ((U.N h0 h1 h2).T w).Cls cc ((U.N h0 h1 h2).θ' w) ((U.N h0 h1 h2).l' w) ∨ (((U.N h0 h1 h2).cb w).val.Line ∧ ∀ v, ((U.N h0 h1 h2).T w).real v → ((U.N h0 h1 h2).A w).t ≤ ((U.N h0 h1 h2).A ((U.N h0 h1 h2).nb w v)).t) := by
  rcases (U.D h0 h1 w).V.kind with k | ⟨k, ln⟩
  · exact .inl k
  refine .inr ⟨k, fun v rv => ?_⟩
  have key : ∀ w' : Nd (ES H E), ES H E (Subtype.val (p := fun x => ∃ y, ES H E x y) w) w' → (U.D h0 h1 w).t ≤ (U.D h0 h1 w').t := fun w' e => by
    have kx := (U.D h0 h1 w).ki; have ky := (U.D h0 h1 w').ki
    revert kx ky e ln
    generalize (U.D h0 h1 w).t = t, (U.D h0 h1 w).θ' = θ', (U.D h0 h1 w).l' = l', (U.D h0 h1 w).V.X.A.D = DD, (U.D h0 h1 w').t = t2, (U.D h0 h1 w').θ' = θ2, (U.D h0 h1 w').l' = l2, (U.D h0 h1 w').V.X.A.D = D2
    obtain ⟨x, hx⟩ := w; obtain ⟨y, hy⟩ := w'
    intro ln e kx ky
    change Ki H E S0 D2 y t2 θ2 l2 at ky
    change Ki H E S0 DD x t θ' l' at kx
    change ES H E x y at e; change Lnn (Y := Y) θ l x at ln
    cases kx
    case O =>
      exfalso; rcases ln with ⟨j, e, -⟩ | ⟨j, e, r⟩
      · exact H.Gn0 U.hL j e.symm
      · have := H.zH j; rw [← e] at this
        have z0 : (Y.A j.1).z 0 = 0 := by unfold Sim.z; rw [(H.fr j.1).a]; simp
        rw [z0] at this; have := H.kp j.1; simp at *; linarith
    case G j =>
      have nr : ¬ rr j := by
        rcases ln with ⟨j', e, r⟩ | ⟨j', e, r⟩
        · obtain rfl := H.injG U.hL e; exact r
        · exact absurd e (H.GnH U.hL _ _)
      have : t2 = 1 := by
        rcases e with ⟨j', ⟨-, rfl⟩ | ⟨rfl, -⟩⟩ | ⟨j', r, ⟨e, -⟩ | ⟨-, e⟩⟩ | ⟨j', r, ⟨e, -⟩ | ⟨-, e⟩⟩ | ⟨v, e⟩
        · exact U.nG ky rfl
        · exact U.nG ky rfl
        · exact absurd e (H.Gn0 U.hL j)
        · obtain rfl := H.injG U.hL e; exact absurd r nr
        · obtain rfl := H.injG U.hL e; exact absurd r nr
        · exact absurd e (H.GnH U.hL _ _)
        · exfalso
          obtain ⟨j', -, -, c⟩ := U.h.o.cell H e
          have := H.jG U.hL j c; simp at this
      rw [this]
    case H j r ed =>
      rcases ed _ e with h | h
      · exact U.tW r h ky
      · rw [U.nG ky h]; linarith [(H.fr j.1).t1, (Y.A j.1).t0]
    case B v r k w rv e' hx n d =>
      exfalso; obtain ⟨a, b⟩ := U.nob e' hx
      rcases ln with ⟨j, e, -⟩ | ⟨j, e, -⟩
      · exact a j e
      · exact b j e
  refine (N_t U h0 h1 h2 w).le.trans (le_trans (key ((U.N h0 h1 h2).nb w v) ?_) (N_t U h0 h1 h2 ((U.N h0 h1 h2).nb w v)).ge)
  have := (U.D h0 h1 w).V.e1 v rv
  rw [show ((U.N h0 h1 h2).nb w v : Nd (ES H E)) = nbE (fun w => (U.D h0 h1 w).V) (fun _ _ e => ES_sym U.h.o e) w v from rfl]
  exact (nbE_eq (fun w => (U.D h0 h1 w).V) (fun _ _ e => ES_sym U.h.o e) w v rv).symm ▸ this
end Su
end Sys
end Crumple
