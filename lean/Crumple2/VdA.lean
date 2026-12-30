import Crumple2.VdT_P1
import Crumple2.VdT_Ps
import Crumple2.VdT_C1
import Crumple2.VdT_Cs
import Crumple2.VdT_A10
import Crumple2.VdT_As0
import Crumple2.VdT_A1o
import Crumple2.VdT_A1e
import Crumple2.VdT_Aso
import Crumple2.VdT_Ase
import Crumple2.VdT_Ap0
import Crumple2.VdT_Aps
import Crumple2.VdT_B11
import Crumple2.VdT_B1o
import Crumple2.VdT_B1e
import Crumple2.VdT_Bso
import Crumple2.VdT_Bse
import Crumple2.VdT_Bp
/-! # All vertices of the rows `≥ 1` of the cascade belong to one class -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple.Casc
open Vt
lemma cast_vd {c : ℝ} {K T Ed w t θ l t' θ' l'} (h : Nonempty (Vd c K T Ed w t θ l)) (a : t = t') (b : θ = θ') (d : l = l') : Nonempty (Vd c K T Ed w t' θ' l') := by
  subst a b d; exact h
theorem all_vd {b l : ℝ} {S : Cas b (b^2/l^2)} {s : ℕ → V4} {c : ℝ} (R : Rowed S s) (X : Ex S) (hb : 0 < b) (hl : 1 ≤ l) (h0 : S.V0) (hc : 0 < c)
    (H : ∀ J, AllOK c (zz b (b^2/l^2) s J)) (w v : Vt) (h : EdV w v) (hr : 7 ≤ rk w) :
    S.Vq c (rw' w) w := by
  have par : ∀ i : ℕ, (∃ k, i = 2*k+1) ∨ (∃ k, i = 2*k+2) ∨ i = 0 := fun i => by
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rcases k with _ | k
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl ⟨k, by ring⟩)
    · exact Or.inl ⟨k, rfl⟩
  rcases w with j | j | _ | _ | _ | j | j | ⟨j, i⟩ | ⟨j, i⟩ | ⟨j, i⟩ | ⟨j, i⟩
  · exact absurd hr (by simp [rk])
  · exact absurd hr (by simp [rk])
  · exact absurd hr (by simp [rk])
  · exact absurd hr (by simp [rk])
  · exact absurd hr (by simp [rk])
  · rcases j with _ | _ | j
    · exact absurd hr (by simp [rk])
    · exact v_P1 R X hb hl h0 hc 0 0 (H _)
    · exact v_Ps R X hb hl h0 hc j 0 (H _)
  · rcases j with _ | _ | j
    · exact absurd hr (by simp [rk])
    · exact v_C1 R X hb hl h0 hc 0 0 (H _)
    · exact v_Cs R X hb hl h0 hc j 0 (H _)
  · rcases j with _ | _ | j
    · exact absurd hr (by simp [rk])
    · rcases par i with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
      · exact v_A1o R X hb hl h0 hc 0 k (H _)
      · exact v_A1e R X hb hl h0 hc 0 k (H _)
      · exact v_A10 R X hb hl h0 hc 0 0 (H _)
    · rcases par i with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
      · exact v_Aso R X hb hl h0 hc j k (H _)
      · exact v_Ase R X hb hl h0 hc j k (H _)
      · exact v_As0 R X hb hl h0 hc j 0 (H _)
  · rcases j with _ | j
    · exact absurd hr (by simp [rk])
    · rcases i with _ | k
      · exact v_Ap0 R X hb hl h0 hc j 0 (H _)
      · exact v_Aps R X hb hl h0 hc j k (H _)
  · have i0 : i ≠ 0 := by
      rintro rfl
      rcases v with j' | j' | _ | _ | _ | j' | j' | ⟨j', i'⟩ | ⟨j', i'⟩ | ⟨j', i'⟩ | ⟨j', i'⟩ <;> simp [EdV, eV] at h <;> omega
    rcases j with _ | _ | j
    · exact absurd hr (by simp [rk])
    · rcases par i with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
      · rcases k with _ | k
        · exact v_B11 R X hb hl h0 hc 0 0 (H _)
        · exact v_B1o R X hb hl h0 hc 0 k (H _)
      · exact v_B1e R X hb hl h0 hc 0 k (H _)
      · exact absurd rfl i0
    · rcases par i with ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
      · exact v_Bso R X hb hl h0 hc j k (H _)
      · exact v_Bse R X hb hl h0 hc j k (H _)
      · exact absurd rfl i0
  · have i0 : i ≠ 0 := by
      rintro rfl
      rcases v with j' | j' | _ | _ | _ | j' | j' | ⟨j', i'⟩ | ⟨j', i'⟩ | ⟨j', i'⟩ | ⟨j', i'⟩ <;> simp [EdV, eV] at h <;> omega
    rcases j with _ | j
    · exact absurd hr (by simp [rk])
    · rcases i with _ | k
      · exact absurd rfl i0
      · exact v_Bp R X hb hl h0 hc j k (H _)

/-- **The cascade.** One class for all vertices, for all small fold angles and all lengths. -/
theorem casc_vertices : ∃ c > 0, c ≤ 1 ∧ ∃ β > 0, ∀ b l : ℝ, 0 < b → b ≤ β → 1 ≤ l →
    ∃ (s : ℕ → V4) (S₀ : Cas0 b (b^2/l^2)) (D : LD S₀), S₀.V = VV b (b^2/l^2) s ∧ Rowed D.cas s ∧ D.cas.V0 ∧ D.cas.xA' 0 = 1/8 ∧
      ∀ w v, EdV w v → 7 ≤ rk w →
        Nonempty (Vd c D.cas.KK D.cas.TT D.cas.Ed (ph l (D.cas.V w)) (2^(rw' w))⁻¹ (b/2^(rw' w)) ((5/3)^(rw' w)*l)) := by
  obtain ⟨c, c0, c1, h⟩ := allOK
  obtain ⟨β, β0, H⟩ := casc_rowed h
  refine ⟨c, c0, c1, β, β0, fun b l b0 b1 hl => ?_⟩
  obtain ⟨s, S₀, D, h1, R, V, x, k⟩ := H b l b0 b1 hl
  exact ⟨s, S₀, D, h1, R, V, x, fun w v e r => all_vd R (ex_cas D) b0 hl V c0 k w v e r |>.vd⟩
end Crumple.Casc
#print axioms Crumple.Casc.casc_vertices
