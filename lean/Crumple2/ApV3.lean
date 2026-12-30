import Crumple2.ApV2
/-! # The apex vertex: bounds of the lifted edge points -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc
section
variable {B lam θ l b k φ : ℝ} {Lm Lp : E2 →ₗᵢ[ℝ] E3} {Q Q' C g : L5} {A : Sim} 
set_option maxHeartbeats 2000000 in
/-- the decomposition of an edge point over the two rays of a facet -/
lemma crd (F : Frm B θ l Lm Lp (ph l Q) (sp θ l C) A φ) (H : ∀ p, l ≤ B*p → p ≤ B*l → CrB B lam θ l b k A.t p) (ga0 : 2/25 ≤ g.a) (ga1 : g.a ≤ 1) (gB : Lb (2*B) 1 1 0 g)
    (hQ : |Q.a| ≤ B ∧ |Q.b| ≤ B ∧ |Q.X| ≤ B ∧ |Q.Y| ≤ B ∧ |Q.Z| ≤ B) (hQ' : |Q'.a| ≤ B ∧ |Q'.b| ≤ B ∧ |Q'.X| ≤ B ∧ |Q'.Y| ≤ B ∧ |Q'.Z| ≤ B) (Qa : 1 ≤ B*|Q.a|)
    (LQ : Lp (ph l Q) = sp θ l Q) (LQ' : Lp (ph l Q') = sp θ l Q') {α β : ℝ} (hα : |α| ≤ 2*B^4) (hβ : |β| ≤ 2*B^2) (hn : rot (‖ph l Q‖⁻¹ • ph l Q) = α • ph l Q + β • ph l Q')
    (Cb : |C.X| ≤ B ∧ |C.Y| ≤ B ∧ |C.Z| ≤ B) (Ca : C.a = 0) (Cb0 : C.b = 0) :
    ∃ A1 A2 r0 r1 r2 : ℝ, |A1| ≤ B^2*lam + 4*B^5 ∧ |A2| ≤ 4*B^3 ∧ |r0| ≤ 23*B^7 ∧ |r1| ≤ 23*B^7 ∧ |r2| ≤ 23*B^7 ∧
      cO θ l (A.zinv (ph k g)) (A.t • A.G (sp b k g) - lam • sp θ l C) = ⟨A1*Q.a + A2*Q'.a, A1*Q.b + A2*Q'.b, A1*Q.X + A2*Q'.X - lam*C.X + r0, A1*Q.Y+A2*Q'.Y - lam*C.Y + r1, A1*Q.Z+A2*Q'.Z - lam*C.Z + r2⟩ ∧
      1 ≤ |A1*Q.a + A2*Q'.a| := by
  obtain ⟨p, p1, p2, hp⟩ := F.dir
  have N := H p p1 p2
  have B0 := N.B0; have l0 := N.l0; have p0 := N.p0; have k0 := N.k0; have t0 := N.tp; have θ0 := N.θ0; have B1 := N.B1; have B2 := N.B2; have b0 := N.b0
  obtain ⟨-, g1, g2, g3, g4⟩ := gB
  simp only [Ob, pow_one, pow_zero, mul_one] at g1 g2 g3 g4
  have np : ‖ph l Q‖ = p := by
    rw [← A.g.norm_map, hp, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [pt, abs_of_pos p0, sqrt_sq p0.le]
  rw [np] at hn
  set A1 := A.t*(k*g.a)*p⁻¹ + A.t*g.b*α
  set A2 := A.t*g.b*β
  have ex : A.zinv (ph k g) = (A.t*(k*g.a)) • (p⁻¹ • ph l Q) + (A.t*g.b) • rot (p⁻¹ • ph l Q) := by
    apply A.g.injective
    unfold Sim.zinv; rw [F.a, zero_add, LinearIsometryEquiv.apply_symm_apply, map_add, map_smul, map_smul, map_smul, F.or, map_smul, hp]
    ext i; fin_cases i <;> simp [ph, pt, rot] <;> field_simp
  have ex' : A.zinv (ph k g) = A1 • ph l Q + A2 • ph l Q' := by rw [ex, hn]; module
  have hA1 : |A1| ≤ _ := N.A1b (α := α) (abs_le.2 ⟨by linarith, ga1⟩) g1 hα
  have hA2 : |A2| ≤ _ := N.A2b g1 hβ
  set u : E3 := sp b k g - Pl (-(φ/2)) (ph k g) with hu
  have L1 : Lp (A.zinv (ph k g)) = A.t • A.G (Pl (-(φ/2)) (ph k g)) := by
    rw [F.lp, ← map_smul]; congr 1
    unfold Sim.zinv; rw [F.a, zero_add, LinearIsometryEquiv.apply_symm_apply]
    ext i; fin_cases i <;> simp [Pl] <;> ring
  have ey : A.t • A.G (sp b k g) = A1 • sp θ l Q + A2 • sp θ l Q' + A.t • A.G u := by
    rw [hu, map_sub, smul_sub, ← L1, ex', map_add, map_smul, map_smul, LQ, LQ']; abel
  obtain ⟨cs, sn⟩ := cs_bd θ0 N.θ1 B1 F.φ0 F.φB
  have bb : b^2 ≤ B^2*θ^2 := by rw [← mul_pow]; exact pow_le_pow_left₀ b0.le N.bB 2
  have u0 : |u 0| ≤ (2*B^3)*(θ^2/l) := by
    have : u 0 = b^2/k*g.X := by simp [hu, sp, Pl, ph, pt]; try ring
    rw [this, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ B^2*θ^2/l*(2*B) := by gcongr; exact N.kl
      _ = _ := by ring
  have u1 : |u 1| ≤ (4*B^3)*θ^2 := by
    have : u 1 = g.b*(1 - cos (-(φ/2))) + b^2*g.Y := by simp [hu, sp, Pl, ph, pt]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg b)]
    calc _ ≤ 2*B*(B^2*θ^2) + B^2*θ^2*(2*B) := by gcongr
      _ = _ := by ring
  have u2 : |u 2| ≤ (4*B^2)*θ := by
    have : u 2 = b*g.Z - g.b*sin (-(φ/2)) := by simp [hu, sp, Pl, ph, pt]; ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos b0]
    calc _ ≤ B*θ*(2*B) + 2*B*(B*θ) := by gcongr; exact N.bB
      _ = _ := by ring
  obtain ⟨v0, v1, v2⟩ := frm_col F θ0 N.θ1 N.l1 ⟨hQ.2.1, hQ.2.2.2⟩ LQ u0 u1 u2
  have tb : ∀ {x R R' M : ℝ}, 0 < M → |x| ≤ R*M → R ≤ R' → |A.t*x/M| ≤ R' := fun {x R R' M} M0 h h' => by
    rw [abs_div, abs_of_pos M0, div_le_iff₀ M0, abs_mul, abs_of_pos t0]
    calc _ ≤ 1*(R*M) := by gcongr; exact N.t1
      _ ≤ _ := by rw [one_mul]; gcongr
  have p3 : ∀ {n}, n ≤ 7 → B^n ≤ B^7 := fun h => pow_le_pow_right₀ B1 h
  have l00 := l0.ne'; have θ00 := θ0.ne'
  refine ⟨A1, A2, A.t*(A.G u) 0/(θ^2/l), A.t*(A.G u) 1/θ^2, A.t*(A.G u) 2/θ, hA1, hA2, tb (by positivity) v0 ?_, tb (by positivity) v1 ?_, tb θ0 v2 ?_, ?_, ?_⟩
  · have := p3 (n := 3) (by norm_num); have := p3 (n := 5) (by norm_num)
    have : B^5*4 ≤ B^7 := by nlinarith [pow_pos B0 5, mul_le_mul B2 B2 (by norm_num) B0.le]
    have : B^3*4 ≤ B^5 := by nlinarith [pow_pos B0 3, mul_le_mul B2 B2 (by norm_num) B0.le]
    nlinarith
  · have := p3 (n := 3) (by norm_num); have := p3 (n := 4) (by norm_num)
    nlinarith
  · have := p3 (n := 3) (by norm_num); have := p3 (n := 2) (by norm_num)
    nlinarith
  · rw [ey, ex']
    unfold cO; ext <;> simp [sp, ph, pt, Ca, Cb0] <;> field_simp <;> ring
  · have e0 : (A.zinv (ph k g)) 0 = l*(A1*Q.a + A2*Q'.a) := by rw [ex']; simp [ph, pt]; ring
    have e1 : (A.zinv (ph k g)) 0 = A.t*(k*g.a)*(p⁻¹*(l*Q.a)) - A.t*g.b*(p⁻¹*Q.b) := by rw [ex]; simp [ph, pt, rot]; ring
    have := N.a0b ga0 g1 Qa hQ.2.1
    rw [← e1, e0, abs_mul, abs_of_pos l0] at this
    exact le_of_mul_le_mul_left (by linarith) l0
end
end Crumple
