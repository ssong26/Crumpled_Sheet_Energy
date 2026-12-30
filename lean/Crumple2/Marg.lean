import Crumple2.Tri
/-! # The classes of stars in terms of polynomial inequalities for the lifted points -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
namespace Star
variable {S : Star} {θ l c : ℝ}

/-- area of consecutive rays -/
def aa (S : Star) (v : S.V) : ℝ := (S.P v).a * (S.P (S.nx v)).b - (S.P v).b * (S.P (S.nx v)).a
/-- the form on the two neighbours of a ray; negative at a fold, zero at a flat ray -/
def nn (S : Star) (θ l : ℝ) (v : S.V) : ℝ := Casc.NN (θ^2) (θ^2/l^2) (S.P (S.pv v)) (S.P (S.nx v))

lemma ph_inner (l : ℝ) (P Q : Casc.L5) : ⟪ph l P, ph l Q⟫_ℝ = l^2 * (P.a * Q.a) + P.b * Q.b := by rw [inner2]; simp [ph, pt]; ring

/-- key identity: `nn` and the angle -/
lemma nn_cos (h : S.Val θ l) (v : S.V) :
    -θ^2 * nn S θ l v * ((S.P v).a^2 + (S.P v).b^2/l^2) = 2 * (aa S (S.pv v) * aa S v) * (1 - cos (h.F v).φ) := by
  have l0 := h.l0.ne'
  set F := h.F v
  set p1 := ph l (S.P (S.pv v)) with hp1
  set p2 := ph l (S.P (S.nx v)) with hp2
  set p := ph l (S.P v) with hp
  have p0 : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 (h.p0 v)
  have hr : ‖p‖^2 = l^2 * (S.P v).a^2 + (S.P v).b^2 := by
    rw [← real_inner_self_eq_norm_sq, hp, ph_inner]; ring
  have y1 : F.y p1 = -(‖p‖⁻¹ * (l * aa S (S.pv v))) := by
    show (h.F v).y p1 = _
    rw [F_y, det_ph]; unfold aa; rw [nx_pv]; ring
  have y2 : F.y p2 = ‖p‖⁻¹ * (l * aa S v) := by
    show (h.F v).y p2 = _
    rw [F_y, det_ph]; rfl
  have d1 : p1 = F.s p1 • F.e + F.y p1 • F.n := by have := F.decomp p1; rwa [show F.x0 = 0 from rfl, sub_zero] at this
  have d2 : p2 = F.s p2 • F.e + F.y p2 • F.n := by have := F.decomp p2; rwa [show F.x0 = 0 from rfl, sub_zero] at this
  have u1 : Casc.sp θ l (S.P (S.pv v)) = F.s p1 • F.Lm F.e + F.y p1 • F.Lm F.n := by
    rw [← h.L1 (S.pv v)]; show F.Lm p1 = _
    conv_lhs => rw [d1]
    rw [map_add, map_smul, map_smul]
  have u2 : Casc.sp θ l (S.P (S.nx v)) = F.s p2 • F.Lp F.e + F.y p2 • F.Lp F.n := by
    rw [← h.L2 v]; show F.Lp p2 = _
    conv_lhs => rw [d2]
    rw [map_add, map_smul, map_smul]
  have ee : ⟪F.Lm F.e, F.Lp F.e⟫_ℝ = 1 := by rw [F.hL, real_inner_self_eq_norm_sq, F.Lm.norm_map, F.he]; norm_num
  have en : ⟪F.Lm F.e, F.Lp F.n⟫_ℝ = 0 := by rw [← F.hL, F.Lp.inner_map_map, F.en]
  have ne : ⟪F.Lm F.n, F.Lp F.e⟫_ℝ = 0 := by rw [F.hL, F.Lm.inner_map_map, real_inner_comm, F.en]
  have nn' : ⟪F.Lm F.n, F.Lp F.n⟫_ℝ = cos F.φ := by rw [F.cosφ, real_inner_comm]
  have i1 : ⟪Casc.sp θ l (S.P (S.pv v)), Casc.sp θ l (S.P (S.nx v))⟫_ℝ = F.s p1 * F.s p2 + F.y p1 * F.y p2 * cos F.φ := by
    rw [u1, u2]; simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ee, en, ne, nn']; ring
  have i2 : ⟪p1, p2⟫_ℝ = F.s p1 * F.s p2 + F.y p1 * F.y p2 := by
    have e1 : ⟪F.e, F.e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, F.he]; norm_num
    have e2 : ⟪F.n, F.n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, F.hn]; norm_num
    have e3 : ⟪F.n, F.e⟫_ℝ = 0 := by rw [real_inner_comm, F.en]
    conv_lhs => rw [d1, d2]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, e1, e2, e3, F.en]; ring
  -- the meaning of the form
  have k := Casc.NN_meaning θ l 1 l0 (S.P (S.pv v)) (S.P (S.nx v))
  have k1 := Casc.NN_meaning θ l 1 l0 (S.P (S.pv v)) (Casc.pl 0 0)
  have k2 := Casc.NN_meaning θ l 1 l0 (S.P (S.nx v)) (Casc.pl 0 0)
  rw [show θ^2 * (1/l)^2 = θ^2/l^2 by field_simp] at k k1 k2
  rw [h.n0] at k1 k2
  have j1 : ⟪Casc.sp θ l (S.P (S.pv v)), Casc.sp θ l (S.P (S.nx v))⟫_ℝ = 
      (l * (S.P (S.pv v)).a + θ^2/l * (S.P (S.pv v)).X) * (l * (S.P (S.nx v)).a + θ^2/l * (S.P (S.nx v)).X)
      + ((S.P (S.pv v)).b + θ^2 * (S.P (S.pv v)).Y) * ((S.P (S.nx v)).b + θ^2 * (S.P (S.nx v)).Y) + θ * (S.P (S.pv v)).Z * (θ * (S.P (S.nx v)).Z) := by
    simp [Casc.sp, PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [j1] at i1
  rw [ph_inner] at i2
  have k' : -θ^2 * nn S θ l v = 2 * (F.y p1 * F.y p2) * (cos F.φ - 1) := by
    have a : nn S θ l v = Casc.NN (θ^2) (θ^2/l^2) (S.P (S.pv v)) (S.P (S.nx v)) := rfl
    rw [a]
    simp only [Casc.pl] at k1 k2
    have : (l * (S.P (S.pv v)).a + θ^2/l * (S.P (S.pv v)).X) * (l * (S.P (S.nx v)).a + θ^2/l * (S.P (S.nx v)).X)
      + ((S.P (S.pv v)).b + θ^2 * (S.P (S.pv v)).Y) * ((S.P (S.nx v)).b + θ^2 * (S.P (S.nx v)).Y) + θ * (S.P (S.pv v)).Z * (θ * (S.P (S.nx v)).Z)
      - (l^2 * ((S.P (S.pv v)).a * (S.P (S.nx v)).a) + (S.P (S.pv v)).b * (S.P (S.nx v)).b) = F.y p1 * F.y p2 * (cos F.φ - 1) := by
      rw [i1, i2]; ring
    linear_combination 2 * this + k - k1 - k2
  rw [k', y1, y2]
  have q : (S.P v).a^2 + (S.P v).b^2/l^2 = ‖p‖^2 / l^2 := by rw [hr]; field_simp
  rw [q]; field_simp; ring

/-- polynomial inequalities -/
structure Mg (S : Star) (c θ l : ℝ) : Prop where
  θ1 : θ ≤ 1
  l1 : 1 ≤ l
  card : (Fintype.card S.V : ℝ) ≤ c⁻¹
  bd : ∀ v, |(S.P v).a| ≤ c⁻¹ ∧ |(S.P v).b| ≤ c⁻¹ ∧ |(S.P v).X| ≤ c⁻¹ ∧ |(S.P v).Y| ≤ c⁻¹ ∧ |(S.P v).Z| ≤ c⁻¹
  κ0 : ∀ v, c ≤ S.κ v ∧ S.κ v ≤ 1
  ar : ∀ v, c ≤ aa S v
  a0 : ∀ v, S.real v → c ≤ |(S.P v).a|
  lo : ∀ v, S.real v → c ≤ - nn S θ l v
  hi : ∀ v, S.real v → c ≤ 4 * (aa S (S.pv v) * aa S v) + θ^2 * ((S.P v).a^2 + (S.P v).b^2/l^2) * nn S θ l v
  flat : ∀ v, ¬ S.real v → nn S θ l v = 0

theorem Mg.cb (H : S.Mg c θ l) (h : S.Val θ l) (hc : 0 < c) (c1 : c ≤ 1) : S.CB (c^4/2) θ l := by
  have c4 : c^4/2 ≤ c := by nlinarith [pow_pos hc 2, pow_pos hc 3, pow_le_one₀ hc.le c1 (n := 3)]
  have ci : c⁻¹ ≤ (c^4/2)⁻¹ := inv_anti₀ (by positivity) c4
  have t0 := h.θ0
  have ic : 0 < c⁻¹ := by positivity
  have aub : ∀ v, aa S v ≤ 2 * (c⁻¹ * c⁻¹) := fun v => by
    obtain ⟨a1, a2, -⟩ := H.bd v; obtain ⟨b1, b2, -⟩ := H.bd (S.nx v)
    have m1 := mul_le_mul a1 b2 (abs_nonneg _) ic.le
    have m2 := mul_le_mul a2 b1 (abs_nonneg _) ic.le
    rw [← abs_mul] at m1 m2
    unfold aa; linarith [(abs_le.1 m1).2, (abs_le.1 m2).1]
  have a0' : ∀ v, 0 < aa S v := fun v => hc.trans_le (H.ar v)
  have prod : ∀ v, aa S (S.pv v) * aa S v ≤ 4 * (c⁻¹ * c⁻¹ * (c⁻¹ * c⁻¹)) := fun v => by
    have := mul_le_mul (aub (S.pv v)) (aub v) (a0' v).le (by positivity)
    linarith
  refine ⟨h, H.θ1, H.l1, H.card.trans ci, fun v => ?_, fun v => ⟨c4.trans (H.κ0 v).1, (H.κ0 v).2⟩, fun v => c4.trans (H.ar v),
    fun v hv => c4.trans (H.a0 v hv), fun v hv => ⟨?_, ?_⟩, fun v hv => ?_⟩
  · obtain ⟨a, b, d, e, f⟩ := H.bd v
    exact ⟨a.trans ci, b.trans ci, d.trans ci, e.trans ci, f.trans ci⟩
  · -- lower bound of the angle
    have k := nn_cos h v
    have p := prod v
    have pp := mul_pos (a0' (S.pv v)) (a0' v)
    have a := H.a0 v hv
    have a2 : c^2 ≤ (S.P v).a^2 + (S.P v).b^2/l^2 := by
      have : c^2 ≤ (S.P v).a^2 := by rw [← sq_abs (S.P v).a]; exact pow_le_pow_left₀ hc.le a 2
      have := div_nonneg (sq_nonneg (S.P v).b) (sq_nonneg l); linarith
    set φ := (h.F v).φ
    have f0 : 0 ≤ φ := arccos_nonneg _
    have co := one_sub_sq_div_two_le_cos (x := φ)
    have lb : θ^2 * (c * c^2) ≤ -θ^2 * nn S θ l v * ((S.P v).a^2 + (S.P v).b^2/l^2) := by
      have := mul_le_mul (H.lo v hv) a2 (by positivity) (by linarith [H.lo v hv])
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg θ)]
    rw [k] at lb
    have c0 : 0 ≤ 1 - cos φ := by linarith [cos_le_one φ]
    have ub : 2 * (aa S (S.pv v) * aa S v) * (1 - cos φ) ≤ 2 * (4 * (c⁻¹ * c⁻¹ * (c⁻¹ * c⁻¹))) * (φ^2/2) := by gcongr; linarith
    have f : θ^2 * (c * c^2) * c^4 ≤ 4 * φ^2 := by
      have := mul_le_mul_of_nonneg_right (lb.trans ub) (by positivity : 0 ≤ c^4)
      have e : 2 * (4 * (c⁻¹ * c⁻¹ * (c⁻¹ * c⁻¹))) * (φ^2/2) * c^4 = 4 * φ^2 := by field_simp
      rwa [e] at this
    refine (sq_le_sq₀ (by positivity) f0).1 ?_
    have : c^8 ≤ c * c^2 * c^4 := by
      have := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ c^7); nlinarith
    have := mul_le_mul_of_nonneg_left this (sq_nonneg θ)
    nlinarith
  · have k := nn_cos h v
    have p := prod v
    have pp := mul_pos (a0' (S.pv v)) (a0' v)
    set φ := (h.F v).φ
    have f1 : 0 ≤ π - φ := sub_nonneg.2 (arccos_le_pi _)
    have co := one_sub_sq_div_two_le_cos (x := π - φ)
    rw [cos_pi_sub] at co
    have hh := H.hi v hv
    have e : c ≤ 2 * (aa S (S.pv v) * aa S v) * (1 + cos φ) := by linarith
    have c0 : 0 ≤ 1 + cos φ := by linarith [neg_one_le_cos φ]
    have ub : 2 * (aa S (S.pv v) * aa S v) * (1 + cos φ) ≤ 2 * (4 * (c⁻¹ * c⁻¹ * (c⁻¹ * c⁻¹))) * ((π - φ)^2/2) := by gcongr; linarith
    have f : c * c^4 ≤ 4 * (π - φ)^2 := by
      have := mul_le_mul_of_nonneg_right (e.trans ub) (by positivity : 0 ≤ c^4)
      have e : 2 * (4 * (c⁻¹ * c⁻¹ * (c⁻¹ * c⁻¹))) * ((π - φ)^2/2) * c^4 = 4 * (π - φ)^2 := by field_simp
      rwa [e] at this
    have : c^4/2 ≤ π - φ := by
      refine (sq_le_sq₀ (by positivity) f1).1 ?_
      have : c^8 ≤ c * c^4 := by
        have := mul_le_mul_of_nonneg_left (pow_le_one₀ hc.le c1 (n := 3)) (by positivity : 0 ≤ c^5); nlinarith
      nlinarith
    linarith
  · have k := nn_cos h v
    rw [H.flat v hv, mul_zero, zero_mul] at k
    have pp := mul_pos (a0' (S.pv v)) (a0' v)
    have c1 : cos (h.F v).φ = 1 := by
      have := (mul_eq_zero.1 k.symm).resolve_left (by positivity); linarith
    have n1 : ‖(h.F v).Lp (h.F v).n‖ = 1 := by rw [(h.F v).Lp.norm_map, (h.F v).hn]
    have n2 : ‖(h.F v).Lm (h.F v).n‖ = 1 := by rw [(h.F v).Lm.norm_map, (h.F v).hn]
    have e : (h.F v).Lp (h.F v).n = (h.F v).Lm (h.F v).n := by
      rw [(h.F v).cosφ] at c1; exact (inner_eq_one_iff_of_norm_eq_one n1 n2).1 c1
    refine LinearIsometry.ext fun x => ?_
    show (h.F v).Lp x = (h.F v).Lm x
    have d := (h.F v).decomp x
    rw [show (h.F v).x0 = 0 from rfl, sub_zero] at d
    rw [d, map_add, map_add, map_smul, map_smul, map_smul, map_smul, e, (h.F v).hL]

theorem Mg.cls (H : S.Mg c θ l) (h : S.Val θ l) (hc : 0 < c) (c1 : c ≤ 1) (ex : ∃ v, S.real v)
    (hem : ∃ C : Casc.L5, C.a = 0 ∧ C.b = 0 ∧ |C.X| ≤ c⁻¹ ∧ |C.Y| ≤ c⁻¹ ∧ |C.Z| ≤ c⁻¹ ∧
      ∀ v, c ≤ (S.P v).a * C.X + (S.P v).b * C.Y + (S.P v).Z * C.Z + θ^2 * ((S.P v).Y * C.Y) + θ^2/l^2 * ((S.P v).X * C.X)) :
    S.Cls (c^4/2) θ l := by
  have c4 : c^4/2 ≤ c := by nlinarith [pow_pos hc 2, pow_pos hc 3, pow_le_one₀ hc.le c1 (n := 3)]
  have ci : c⁻¹ ≤ (c^4/2)⁻¹ := inv_anti₀ (by positivity) c4
  obtain ⟨C, a, b, x, y, z, p⟩ := hem
  exact ⟨H.cb h hc c1, ex, C, a, b, x.trans ci, y.trans ci, z.trans ci, fun v => c4.trans (p v)⟩
end Star
end Crumple
