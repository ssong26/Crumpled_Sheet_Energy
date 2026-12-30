import Crumple2.FrA
import Crumple2.BdV
/-! # Frames of the bend vertices in a strip and in the surface -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc Vt
lemma SB_D (M : ℕ) (φ : ℝ) (k : Fin 3) (y : ℝ) : (SB M φ k).cj (RJ y) = RJ (pk φ k + bsg (sk k) * y) := by
  ext1 x; rw [Sim.cj_apply, RJ_apply, RJ_apply]
  show Gs (sk k) (pk φ k) (!₂[x 0, cos y * x 1, sin y * x 1] : E3) = _
  rw [Gs_apply]
  rcases bsg_or (sk k) with q | q <;> rw [q] <;> ext i <;> fin_cases i <;> simp [cos_add, sin_add] <;> ring
section strip
variable {c : ℝ} {M : ℕ} {φ l : ℝ} {S : Cas (φ/(8*M)) ((φ/(8*M))^2/l^2)}
variable (P : SP c M φ l S) (L : LowS (φ/(8*M)) l S)
include P L
/-- the vertices of a strip off its left end, with frames -/
theorem EZ_vf (hc : 0 < c) {x y : E2} (h : EZ M φ l S x y) (hx : l/8 < x 0) : ∃ k w v, EdV w v ∧ 7 ≤ Casc.rk w ∧ (S.V w).b ≤ Nk M k ∧
    (x = ph l (S.V w) + pt 0 (Yk M φ k) ∨ x = rflP (Nk M k) (ph l (S.V w)) + pt 0 (Yk M φ k)) ∧
    Vf c (KZ M φ l S) (TS M φ l S) (EZ M φ l S) x (2^(rw' w))⁻¹ (φ/(8*M)/2^(rw' w)) ((5/3)^(rw' w)*l) (RJ (Prof.psi M φ (x 1))) (Cf c * (φ/(8*M)/2^(rw' w))) := by
  obtain ⟨k, h⟩ := h
  have N := hN2 P k
  obtain ⟨w, v, e, r, hb, hh, -⟩ := EB_vd P.bd N h (by simpa [pt] using hx)
  refine ⟨k, w, v, e, r, hb, ?_, ?_⟩
  · rcases hh with hh | hh
    · exact .inl (by rw [← hh]; abel)
    · exact .inr (by rw [← hh]; abel)
  obtain ⟨a1, a2⟩ := EB_vf P.bd hc N e r hb
  have a : Vf c (S.KB (Nk M k)) (S.TB (Nk M k)) (S.EB (Nk M k)) (x - pt 0 (Yk M φ k)) (2^(rw' w))⁻¹ (φ/(8*M)/2^(rw' w)) ((5/3)^(rw' w)*l) (RJ (φ/(8*M) * cl (Nk M k) ((x - pt 0 (Yk M φ k)) 1))) (Cf c * (φ/(8*M)/2^(rw' w))) := by
    rcases hh with hh | hh <;> rw [hh] <;> assumption
  obtain ⟨X, hX⟩ := a
  obtain ⟨z, t⟩ := EB_tri P.bd L N h
  have band := TB_band P t
  have := Vf.tr (SB M φ k) hX (by obtain ⟨V, h⟩ := EZ_vdA P L h X; exact ⟨V, by rw [h, Sim.trs_D]⟩)
  rw [SB_D] at this
  rw [P.psi_k k (y := x 1) ⟨by linarith [band.1], by linarith [band.2]⟩]
  have e1 : (x - pt 0 (Yk M φ k)) 1 = x 1 - Yk M φ k := by simp [pt]
  rw [e1] at this; exact this
end strip
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {H : Y.Ok M c₀ c B lam θ l hS} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
/-- tangent map of the cylinder at `v` -/
def Gam (Y : Sys S) (M : ℕ) (v : S.V) (y : ℝ) : E2 →L[ℝ] E3 := (Y.A v).cj (RJ (Prof.psi M (Y.φ v) y))
/-- the data of the bend at `v` -/
structure Sv (Y : Sys S) (M : ℕ) (c₀ : ℝ) (E : S.V → E2 → E2 → Prop) (v : S.V) (S0 : Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)) : Prop where
  hb : Y.b v = Y.φ v/(8*M)
  P : SP c₀ M (Y.φ v) (Y.k v) S0
  L : LowS (Y.φ v/(8*M)) (Y.k v) S0
  hK : Y.K v = KZ M (Y.φ v) (Y.k v) S0
  hT : Y.T v = TS M (Y.φ v) (Y.k v) S0
  hE : E v = EZ M (Y.φ v) (Y.k v) S0
lemma EF.ex (h : EF Y M c₀ E) (v : S.V) (r : S.real v) : ∃ S0, Sv Y M c₀ E v S0 := by
  obtain ⟨hb, S0, P, L, a, b, c⟩ := h.s v r; exact ⟨S0, hb, P, L, a, b, c⟩
/-- a point is the named vertex `w` of the bend `k` -/
structure Nam {v : S.V} (S0 : Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)) (z : E2) (r : ℕ) (k : Fin 3) (w : Vt) : Prop where
  e : ∃ w', EdV w w'
  rk : 7 ≤ Casc.rk w
  r : rw' w = r
  b : (S0.V w).b ≤ Nk M k
  z : z = ph (Y.k v) (S0.V w) + pt 0 (Yk M (Y.φ v) k) ∨ z = rflP (Nk M k) (ph (Y.k v) (S0.V w)) + pt 0 (Yk M (Y.φ v) k)
/-- the vertices of the bends, with frames -/
theorem Ok.vfB (H : Y.Ok M c₀ c B lam θ l hS) (hc : 0 < c₀) (hL : Big B lam) (Q : Glu H K A F) (h : EF Y M c₀ E) {v : S.V} {S0 : Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} (s : Sv Y M c₀ E v S0)
    {x y : E2} (e : E v ((Y.A v).z x) ((Y.A v).z y)) (hx : Y.k v/8 < ((Y.A v).z x) 0) :
    ∃ r k w, Nam S0 ((Y.A v).z x) r k w ∧
      Vf c₀ K (ST H) (ES H E) x ((Y.A v).t * (2^r)⁻¹) (Y.b v/2^r) ((5/3)^r*Y.k v) (Gam Y M v (((Y.A v).z x) 1)) (Cf c₀ * (Y.b v/2^r)) := by
  obtain ⟨hb, P, L, hK, hT, hE⟩ := s
  have e' := e; rw [hE] at e'
  obtain ⟨k, w, w', e1, e2, e3, e4, X⟩ := EZ_vf P L hc e' hx
  refine ⟨rw' w, k, w, ⟨⟨w', e1⟩, e2, rfl, e3, e4⟩, ?_⟩
  rw [← hK, ← hT, ← hE, ← hb] at X
  obtain ⟨X, hX⟩ := X
  exact Vf.tr (Y.A v) hX (by obtain ⟨V, h⟩ := H.vdBA hL Q h e hx X; exact ⟨V, by rw [h, Sim.trs_D]⟩)
end Sys
end Crumple
