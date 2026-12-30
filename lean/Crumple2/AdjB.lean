import Crumple2.Adj
/-! # The common plate of two neighbouring rays, seen in both frames -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

lemma ph_det (l : ℝ) (P Q : L5) : det2 (ph l P) (ph l Q) = l * d2 P Q := by simp [det2, ph, pt, d2]; ring
namespace Sys.Ok
variable {S : Star} {Y : Sys S} {M : ℕ} {c₀ c B lam θ l : ℝ} {hS : S.Cls c θ l} (H : Y.Ok M c₀ c B lam θ l hS)
include H
lemma B0 : 0 < B := by linarith [H.B2]
lemma B1 : 1 ≤ B := by linarith [H.B2]
lemma lam0 : 0 < lam := H.B0.trans_le H.ll
lemma k0 (v : S.V) : 0 < Y.k v := by linarith [(H.blk v).k1]
lemma dd1 (v : S.V) : l ≤ B*det2 (ph l (Qs' S c v)) (ph l (Qs' S c (S.nx v))) ∧ det2 (ph l (Qs' S c v)) (ph l (Qs' S c (S.nx v))) ≤ 2*B^2*l := by
  have l0 := H.rs.l0; have B0 := H.B0
  rw [ph_det]
  have a := H.rs.ar v
  obtain ⟨a1, a2, -⟩ := H.rs.bd v; obtain ⟨b1, b2, -⟩ := H.rs.bd (S.nx v)
  constructor
  · calc l = l*1 := (mul_one _).symm
      _ ≤ l*(B*_) := mul_le_mul_of_nonneg_left a l0.le
      _ = _ := by ring
  · have m : ∀ x y : ℝ, |x| ≤ B → |y| ≤ B → |x*y| ≤ B^2 := fun x y hx hy => by rw [abs_mul, sq]; gcongr
    have m1 := abs_le.1 (m _ _ a1 b2); have m2 := abs_le.1 (m _ _ a2 b1)
    calc l*d2 _ _ ≤ l*(2*B^2) := mul_le_mul_of_nonneg_left (by unfold d2; linarith [m1.2, m2.1]) l0.le
      _ = _ := by ring
lemma rat (v v' : S.V) : 1 ≤ B*((Y.A v').t/(Y.A v).t) ∧ (Y.A v').t/(Y.A v).t ≤ B := by
  have a := (H.fr v).t0; have b := (H.fr v').t0; have a1 := (H.fr v).t1; have b1 := (H.fr v').t1
  have a0 := (Y.A v).t0; have b0 := (Y.A v').t0
  constructor
  · rw [mul_div_assoc', le_div_iff₀ a0]; linarith
  · rw [div_le_iff₀ a0]; linarith
lemma zz (v v' : S.V) (z : E2) : (Y.A v).z ((Y.A v').zinv z) = ((Y.A v').t/(Y.A v).t) • (Y.A v).g ((Y.A v').g.symm z) := by
  unfold Sim.z Sim.zinv; rw [(H.fr v).a, (H.fr v').a, sub_zero, zero_add, map_smul, map_smul, smul_smul]; congr 1; ring
/-- a point of the ray `nx v` in the frame of `v` -/
lemma adj_up (hl : 80*B^5 ≤ lam) (v : S.V) {z : E2} (z0 : Y.k (S.nx v)/20 ≤ z 0) (z0' : z 0 ≤ Y.k (S.nx v)/8) (z1 : |z 1| ≤ 2*B) :
    (lam ≤ 40*B^5*((Y.A v).z ((Y.A (S.nx v)).zinv z)) 1 ∧ ((Y.A v).z ((Y.A (S.nx v)).zinv z)) 1 ≤ B^6*lam) ∧ |((Y.A v).z ((Y.A (S.nx v)).zinv z)) 0/Y.k v| ≤ B^5 := by
  obtain ⟨p, p1, p2, e⟩ := (H.fr v).dir
  obtain ⟨p', p1', p2', e'⟩ := (H.fr (S.nx v)).dir
  have pos : ∀ {x : ℝ}, l ≤ B*x → 0 < x := fun h => by have := H.B0; have := H.rs.l0; by_contra c; push Not at c; nlinarith
  have P0 : 0 < p*p' := mul_pos (pos p1) (pos p1')
  obtain ⟨t1, t2⟩ := turn (H.fr v).or (H.fr (S.nx v)).or e e' z
  have hi : |⟪ph l (Qs' S c v), ph l (Qs' S c (S.nx v))⟫_ℝ| ≤ p*p' := by
    have n : ∀ {A : Sim} {q : E2} {r : ℝ}, 0 < r → A.g q = pt r 0 → ‖q‖ = r := fun {A q r} r0 h => by
      rw [← A.g.norm_map, h, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [pt]; exact Real.sqrt_sq r0.le
    have := abs_real_inner_le_norm (ph l (Qs' S c v)) (ph l (Qs' S c (S.nx v)))
    rwa [n (pos p1) e, n (pos p1') e'] at this
  have h := adj_num H.B2 hl H.rs.l1 p1 p1' p2 p2' (H.dd1 v).1 (H.dd1 v).2 hi (H.rat v (S.nx v)).1 (H.rat v (S.nx v)).2 (H.kl1 v) (H.kl1 _) (H.kl2 _) z0 z0' z1
  rw [H.zz]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rwa [show ((Y.A v).g ((Y.A (S.nx v)).g.symm z)) 1 = (z 0 * det2 (ph l (Qs' S c v)) (ph l (Qs' S c (S.nx v))) + z 1 * ⟪ph l (Qs' S c v), ph l (Qs' S c (S.nx v))⟫_ℝ)/(p*p') by rw [eq_div_iff P0.ne']; linear_combination t1,
    show ((Y.A v).g ((Y.A (S.nx v)).g.symm z)) 0 = (z 0 * ⟪ph l (Qs' S c v), ph l (Qs' S c (S.nx v))⟫_ℝ - z 1 * det2 (ph l (Qs' S c v)) (ph l (Qs' S c (S.nx v))))/(p*p') by rw [eq_div_iff P0.ne']; linear_combination t2]
/-- a point of the ray `v` in the frame of `nx v` -/
lemma adj_dn (hl : 80*B^5 ≤ lam) (v : S.V) {z : E2} (z0 : Y.k v/20 ≤ z 0) (z0' : z 0 ≤ Y.k v/8) (z1 : |z 1| ≤ 2*B) :
    (lam ≤ 40*B^5*-((Y.A (S.nx v)).z ((Y.A v).zinv z)) 1 ∧ -((Y.A (S.nx v)).z ((Y.A v).zinv z)) 1 ≤ B^6*lam) ∧ |((Y.A (S.nx v)).z ((Y.A v).zinv z)) 0/Y.k (S.nx v)| ≤ B^5 := by
  obtain ⟨p, p1, p2, e⟩ := (H.fr v).dir
  obtain ⟨p', p1', p2', e'⟩ := (H.fr (S.nx v)).dir
  have pos : ∀ {x : ℝ}, l ≤ B*x → 0 < x := fun h => by have := H.B0; have := H.rs.l0; by_contra c; push Not at c; nlinarith
  have P0 : 0 < p'*p := mul_pos (pos p1') (pos p1)
  obtain ⟨t1, t2⟩ := turn (H.fr (S.nx v)).or (H.fr v).or e' e z
  have hi : |⟪ph l (Qs' S c (S.nx v)), ph l (Qs' S c v)⟫_ℝ| ≤ p'*p := by
    have n : ∀ {A : Sim} {q : E2} {r : ℝ}, 0 < r → A.g q = pt r 0 → ‖q‖ = r := fun {A q r} r0 h => by
      rw [← A.g.norm_map, h, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [pt]; exact Real.sqrt_sq r0.le
    have := abs_real_inner_le_norm (ph l (Qs' S c (S.nx v))) (ph l (Qs' S c v))
    rwa [n (pos p1) e, n (pos p1') e'] at this
  have h := adj_num (z1 := -z 1) H.B2 hl H.rs.l1 p1' p1 p2' p2 (H.dd1 v).1 (H.dd1 v).2 hi (H.rat (S.nx v) v).1 (H.rat (S.nx v) v).2 (H.kl1 (S.nx v)) (H.kl1 v) (H.kl2 v) z0 z0' (by rwa [abs_neg])
  have sw : det2 (ph l (Qs' S c (S.nx v))) (ph l (Qs' S c v)) = - det2 (ph l (Qs' S c v)) (ph l (Qs' S c (S.nx v))) := by simp [det2]; ring
  rw [sw] at t1 t2
  rw [H.zz]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [← mul_neg]
  rwa [show -((Y.A (S.nx v)).g ((Y.A v).g.symm z)) 1 = (z 0 * det2 (ph l (Qs' S c v)) (ph l (Qs' S c (S.nx v))) + -z 1 * ⟪ph l (Qs' S c (S.nx v)), ph l (Qs' S c v)⟫_ℝ)/(p'*p) by rw [eq_div_iff P0.ne']; linear_combination -t1,
    show ((Y.A (S.nx v)).g ((Y.A v).g.symm z)) 0 = (z 0 * ⟪ph l (Qs' S c (S.nx v)), ph l (Qs' S c v)⟫_ℝ - -z 1 * det2 (ph l (Qs' S c v)) (ph l (Qs' S c (S.nx v))))/(p'*p) by rw [eq_div_iff P0.ne']; linear_combination t2]
end Sys.Ok
end Crumple
