import Crumple2.EdO
/-! # The vertices of the bends in the whole surface -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {H : Y.Ok M c₀ c B lam θ l hS} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
lemma zH (j : Y.J) : (Y.A j.1).z (xH j) = ph (Y.k j.1) (U j) := Sim.z_zinv _ _
lemma Ok.zH0 (H : Y.Ok M c₀ c B lam θ l hS) (j : Y.J) : ((Y.A j.1).z (xH j)) 0 = Y.k j.1/8 := by
  rw [zH]; show Y.k j.1 * (U j).a = _
  rw [show (U j).a = 1/8 from (H.blk j.1).ok.Ua _ j.2.isLt]; ring
lemma Ok.zH1 (H : Y.Ok M c₀ c B lam θ l hS) (j : Y.J) (h : j.2.1+1 < Y.n j.1) : ((Y.A j.1).z (xH (H.su j))) 0 = Y.k j.1/8 := by
  have := H.zH0 (H.su j); rwa [show (H.su j).1 = j.1 by rw [H.suj j h]] at this
/-- cells through an inner point of an outer cell -/
theorem Ok.out3 (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) {j : Y.J} (h : j.2.1+1 < Y.n j.1) {x : E2} (hx : Y.k j.1/8 < ((Y.A j.1).z x) 0) (hc : x ∈ CE H (j,3)) {i : Y.J × Fin 4} (hi : x ∈ CE H i) :
    i.2 = 3 ∧ (i.1.2.1+1 < Y.n i.1.1 → i.1.1 = j.1) := by
  by_cases e : i = (j,3)
  · subst e; exact ⟨rfl, fun _ => rfl⟩
  rcases (H.lad hL).meet (H.ltile hL) e hc hi with ⟨a, -⟩ | ⟨-, m, rfl, hm⟩
  · rcases a with a | a
    · rw [a, H.zH0] at hx; exact absurd hx (lt_irrefl _)
    · rw [a, H.zH1 j h] at hx; exact absurd hx (lt_irrefl _)
  · fin_cases m
    · refine ⟨rfl, fun (q : (H.su.symm j).2.1+1 < Y.n (H.su.symm j).1) => ?_⟩
      have := H.suj _ q; rw [Equiv.apply_symm_apply] at this
      exact (congrArg Sigma.fst this).symm
    · exact absurd ((H.cell3 h).1.1 hm) hx.ne'
    · refine ⟨rfl, fun _ => ?_⟩
      show (H.su j).1 = j.1; rw [H.suj j h]
/-- a vertex of a strip in the whole surface -/
theorem Ok.vdBA (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (Q : Glu H K A F) (h : EF Y M c₀ E) {v : S.V} {x y : E2} (e : E v ((Y.A v).z x) ((Y.A v).z y)) (hx : Y.k v/8 < ((Y.A v).z x) 0)
    {t' θ' l' : ℝ} (X : Vd c₀ (Y.K v) (Y.T v) (E v) ((Y.A v).z x) t' θ' l') : ∃ V : Vd c₀ K (ST H) (ES H E) x ((Y.A v).t * t') θ' l', V.X.A = (Y.A v).trs X.X.A := by
  have tri : ∀ i, Y.T v ((Y.A v).z ((Y.A v).zinv ((Y.A v).z x))) ((Y.A v).z ((Y.A v).zinv (X.X.q i))) ((Y.A v).z ((Y.A v).zinv (X.X.q (X.X.S.nx i)))) := fun i => by
    simp only [Sim.z_zinv]; exact X.X.tri i
  have ac : ∀ i, K ((Y.A v).zinv ((Y.A v).z x)) = (Y.A v).b + (Y.A v).t • (Y.A v).G (Y.K v ((Y.A v).z x)) ∧ K ((Y.A v).zinv (X.X.q i)) = (Y.A v).b + (Y.A v).t • (Y.A v).G (Y.K v (X.X.q i)) := fun i => by
    have a := H.K_b Q (tri i) (Rp.v1 _ _ _); have b := H.K_b Q (tri i) (Rp.v1 _ _ _).rot.rot
    unfold Sim.act at a b; rw [Sim.z_zinv] at a b; exact ⟨a, b⟩
  obtain ⟨i0, -, -⟩ := X.e2 _ e
  obtain ⟨j, rfl, hj, hc⟩ := h.o.cell H e
  have key := X.trA (K' := K) (T' := ST H) (Ed' := ES H E) (Y.A j.1) (H.fr j.1).or (ac i0).1 (fun i => (ac i).2) (fun i => .inr ⟨j.1, tri i⟩) (fun z => ?_)
  · rw [Sim.zinv_z] at key; exact key
  · rw [Sim.zinv_z]
    constructor
    · have O := fun i => H.out3 hL hj hx hc (i := i)
      have nG : ∀ j', x ≠ xG θ l j' := fun j' q => by have := (O (j',1) (q ▸ H.sG hL j' 1)).1; simp at this
      have nH : ∀ j', x ≠ xH j' := fun j' q => by have := (O (j',1) (q ▸ (H.sH hL j').1)).1; simp at this
      have n0 : x ≠ 0 := fun q => by have := (O (j,0) (q ▸ ((H.lad hL).lcell1 j 0).1)).1; simp at this
      rintro (⟨j', ⟨q, -⟩ | ⟨-, q⟩⟩ | ⟨j', -, ⟨q, -⟩ | ⟨-, q⟩⟩ | ⟨j', -, ⟨q, -⟩ | ⟨-, q⟩⟩ | ⟨v', q⟩)
      · exact (nG _ q).elim
      · exact (nG _ q).elim
      · exact (n0 q).elim
      · exact (nG _ q).elim
      · exact (nG _ q).elim
      · exact (nH _ q).elim
      · obtain ⟨j', rfl, hj', hc'⟩ := h.o.cell H q
        have := (O _ hc').2 hj'; simp only at this; rw [this] at q
        exact ⟨_, q, (Sim.zinv_z _ _).symm⟩
    · rintro ⟨y', q, rfl⟩; exact .inr (.inr (.inr ⟨_, by rwa [Sim.z_zinv]⟩))
/-- the vertices of the bends -/
theorem Ok.vdB (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (Q : Glu H K A F) (h : EF Y M c₀ E) {v : S.V} {x y : E2} (e : E v ((Y.A v).z x) ((Y.A v).z y)) (hx : Y.k v/8 < ((Y.A v).z x) 0) :
    ∃ r : ℕ, ∃ S0 : Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2), SP c₀ M (Y.φ v) (Y.k v) S0 ∧ LowS (Y.φ v/(8*M)) (Y.k v) S0 ∧ ∃ k w w', EdV w w' ∧ 7 ≤ Casc.rk w ∧ rw' w = r ∧ (S0.V w).b ≤ Nk M k ∧
      ((Y.A v).z x = ph (Y.k v) (S0.V w) + pt 0 (Yk M (Y.φ v) k) ∨ (Y.A v).z x = rflP (Nk M k) (ph (Y.k v) (S0.V w)) + pt 0 (Yk M (Y.φ v) k)) ∧
      Nonempty (Vd c₀ K (ST H) (ES H E) x ((Y.A v).t * (2^r)⁻¹) (Y.b v/2^r) ((5/3)^r*Y.k v)) := by
  obtain ⟨hb, S0, P, L, hK, hT, hE⟩ := h.s v (h.re _ _ _ e)
  have e' := e; rw [hE] at e'
  obtain ⟨k, w, w', e1, e2, e3, e4, ⟨X⟩⟩ := EZ_vd P L e' hx
  refine ⟨rw' w, S0, P, L, k, w, w', e1, e2, rfl, e3, e4, ?_⟩
  rw [← hK, ← hT, ← hE, ← hb] at X
  obtain ⟨V, -⟩ := H.vdBA hL Q h e hx X; exact ⟨V⟩
end Sys
end Crumple
