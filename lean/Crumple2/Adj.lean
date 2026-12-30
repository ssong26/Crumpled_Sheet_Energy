import Crumple2.GRg
/-! # The change between the frames of neighbouring rays -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

lemma det_rot (x y : E2) : det2 x y = ⟪rot x, y⟫_ℝ := by rw [inner2]; simp [det2, rot, pt]; ring
lemma Sim.Or.det {A : Sim} (h : A.Or) (x y : E2) : det2 (A.g x) (A.g y) = det2 x y := by
  rw [det_rot, ← h, LinearIsometryEquiv.inner_map_map, det_rot]
/-- a point given in the frame `A'` seen in the frame `A` -/
lemma turn {A A' : Sim} (h : A.Or) (h' : A'.Or) {q q' : E2} {p p' : ℝ} (e : A.g q = pt p 0) (e' : A'.g q' = pt p' 0) (z : E2) :
    p*p'*(A.g (A'.g.symm z)) 1 = z 0 * det2 q q' + z 1 * ⟪q, q'⟫_ℝ ∧ p*p'*(A.g (A'.g.symm z)) 0 = z 0 * ⟪q, q'⟫_ℝ - z 1 * det2 q q' := by
  have k : p' • A'.g.symm z = z 0 • q' + z 1 • rot q' := by
    apply A'.g.injective
    rw [map_smul, A'.g.apply_symm_apply, map_add, map_smul, map_smul, h', e']
    ext i; fin_cases i <;> simp [rot, pt] <;> ring
  constructor
  · calc _ = p' * det2 (pt p 0) (A.g (A'.g.symm z)) := by simp [det2, pt]; ring
      _ = det2 q (p' • A'.g.symm z) := by rw [← e, h.det]; simp [det2]; ring
      _ = _ := by rw [k, inner2]; simp [det2, rot, pt]; ring
  · calc _ = p' * ⟪pt p 0, A.g (A'.g.symm z)⟫_ℝ := by rw [inner2]; simp [pt]; ring
      _ = ⟪q, p' • A'.g.symm z⟫_ℝ := by rw [← e, LinearIsometryEquiv.inner_map_map, real_inner_smul_right]
      _ = _ := by rw [k, inner2, inner2]; simp [det2, rot, pt]; ring
/-- the numbers -/
lemma adj_num {B lam l p p' dd ip ρ k k' z0 z1 : ℝ} (B2 : 2 ≤ B) (hl : 80*B^5 ≤ lam) (l1 : 1 ≤ l) (hp : l ≤ B*p) (hp' : l ≤ B*p') (hpB : p ≤ B*l) (hpB' : p' ≤ B*l)
    (d0 : l ≤ B*dd) (d1 : dd ≤ 2*B^2*l) (hi : |ip| ≤ p*p') (r0 : 1 ≤ B*ρ) (r1 : ρ ≤ B) (hk : lam*l ≤ B*k) (hk' : lam*l ≤ B*k') (hkB' : k' ≤ B*(lam*l))
    (hz : k'/20 ≤ z0) (hz' : z0 ≤ k'/8) (hz1 : |z1| ≤ 2*B) :
    (lam ≤ 40*B^5*(ρ*((z0*dd+z1*ip)/(p*p'))) ∧ ρ*((z0*dd+z1*ip)/(p*p')) ≤ B^6*lam) ∧ |ρ*((z0*ip-z1*dd)/(p*p'))/k| ≤ B^5 := by
  have B0 : 0 < B := by linarith
  have B1 : 1 ≤ B := by linarith
  have l0 : 0 < l := by linarith
  have pos : ∀ {x y : ℝ}, 0 < x → x ≤ B*y → 0 < y := fun h1 h2 => by by_contra c; push Not at c; nlinarith
  have p0 := pos l0 hp; have p0' := pos l0 hp'
  have dd0 := pos l0 d0; have ρ0 := pos one_pos r0
  have lam0 : 0 < lam := lt_of_lt_of_le (by positivity) hl
  have k0 := pos (by positivity) hk; have k0' := pos (by positivity) hk'
  have z00 : 0 < z0 := by linarith
  have P0 : 0 < p*p' := by positivity
  have T : |z1*ip/(p*p')| ≤ 2*B := by
    rw [abs_div, abs_mul, abs_of_pos P0, div_le_iff₀ P0]; gcongr
  have pp1 : p*p' ≤ B^2*l^2 := by calc _ ≤ (B*l)*(B*l) := by gcongr
                                   _ = _ := by ring
  have pp2 : l^2 ≤ B^2*(p*p') := by calc l^2 = l*l := by ring
                                      _ ≤ (B*p)*(B*p') := by gcongr
                                      _ = _ := by ring
  have S1 : lam ≤ 20*B^4*(z0*dd/(p*p')) := by
    rw [mul_div_assoc', le_div_iff₀ P0]
    calc lam*(p*p') ≤ lam*(B^2*l^2) := by gcongr
      _ = B^2*(lam*l)*l := by ring
      _ ≤ B^2*(B*(20*z0))*(B*dd) := mul_le_mul (mul_le_mul_of_nonneg_left (hk'.trans (mul_le_mul_of_nonneg_left (by linarith) B0.le)) (by positivity)) d0 l0.le (by positivity)
      _ = _ := by ring
  have S2 : z0*dd/(p*p') ≤ B^5*lam/4 := by
    rw [div_le_iff₀ P0]
    calc z0*dd ≤ (B*(lam*l)/8)*(2*B^2*l) := by gcongr; linarith
      _ = B^3*lam/4*l^2 := by ring
      _ ≤ B^3*lam/4*(B^2*(p*p')) := by gcongr
      _ = _ := by ring
  have T' := abs_le.1 T
  have e : (z0*dd+z1*ip)/(p*p') = z0*dd/(p*p') + z1*ip/(p*p') := by ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [e]
    have h1 : lam ≤ 40*B^4*(z0*dd/(p*p') + z1*ip/(p*p')) := by
      have : B^4*(-(2*B)) ≤ B^4*(z1*ip/(p*p')) := by gcongr; exact T'.1
      nlinarith
    have h0 : 0 < z0*dd/(p*p') + z1*ip/(p*p') := by by_contra c; push Not at c; nlinarith [mul_nonneg (pow_pos B0 4).le (neg_nonneg.2 c)]
    calc lam ≤ 40*B^4*(z0*dd/(p*p') + z1*ip/(p*p'))*1 := by linarith
      _ ≤ 40*B^4*(z0*dd/(p*p') + z1*ip/(p*p'))*(B*ρ) := by gcongr
      _ = _ := by ring
  · rw [e]
    have : z0*dd/(p*p') + z1*ip/(p*p') ≤ B^5*lam := by
      have : 2*B ≤ lam/4 := by
        have : B ≤ B^5 := by simpa using pow_le_pow_right₀ B1 (show 1 ≤ 5 by norm_num)
        linarith
      have : lam ≤ B^5*lam := le_mul_of_one_le_left lam0.le (one_le_pow₀ B1)
      linarith [T'.2]
    calc _ ≤ B*(B^5*lam) := by
          refine (mul_le_mul_of_nonneg_left this ρ0.le).trans (mul_le_mul_of_nonneg_right r1 (by positivity))
      _ = _ := by ring
  · have kk : k' ≤ B^2*k := by calc _ ≤ B*(lam*l) := hkB'
                                 _ ≤ B*(B*k) := by gcongr
                                 _ = _ := by ring
    have u : |(z0*ip-z1*dd)/(p*p')| ≤ B^2*k/8 + 4*B^5 := by
      rw [abs_div, abs_of_pos P0, div_le_iff₀ P0]
      have a1 : |z0*ip| ≤ (B^2*k/8)*(p*p') := by rw [abs_mul, abs_of_pos z00]; gcongr; linarith
      have a2 : |z1*dd| ≤ 4*B^5*(p*p') := by
        rw [abs_mul, abs_of_pos dd0]
        calc _ ≤ (2*B)*(2*B^2*l) := by gcongr
          _ = 4*B^3*(l*1) := by ring
          _ ≤ 4*B^3*(l*l) := by gcongr
          _ = 4*B^3*l^2 := by ring
          _ ≤ 4*B^3*(B^2*(p*p')) := by gcongr
          _ = _ := by ring
      exact (abs_sub _ _).trans (by linarith)
    have hk4 : 4*B^4 ≤ k/8 := by
      have : B*(32*B^4) ≤ B*k := by
        calc _ = 32*B^5 := by ring
          _ ≤ lam := by linarith [pow_pos B0 5]
          _ ≤ lam*l := le_mul_of_one_le_right lam0.le l1
          _ ≤ _ := hk
      linarith [le_of_mul_le_mul_left this B0]
    rw [abs_div, abs_mul, abs_of_pos k0, abs_of_pos ρ0, div_le_iff₀ k0]
    calc _ ≤ B*(B^2*k/8 + 4*B^5) := by gcongr
      _ = B^3*k/8 + B^2*(4*B^4) := by ring
      _ ≤ B^3*k/8 + B^2*(k/8) := by gcongr
      _ ≤ B^5*k/8 + B^5*(k/8) := by gcongr <;> first | exact B1 | norm_num
      _ ≤ _ := by have : 0 < B^5*k := by positivity
                  linarith
end Crumple
