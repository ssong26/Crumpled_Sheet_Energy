import Crumple2.En2
/-! # Stars: lifted data of an origami vertex, the maps they define, and the statement of the iteration -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple

/-- determinant -/
def det2 (p q : E2) : ℝ := p 0 * q 1 - p 1 * q 0
lemma det_decomp {p q : E2} (h : det2 p q ≠ 0) (x : E2) : x = (det2 x q / det2 p q) • p + (det2 p x / det2 p q) • q := by
  have e : ∀ a b c d : ℝ, a / det2 p q * c + b / det2 p q * d = (a * c + b * d) / det2 p q := fun a b c d => by ring
  ext i; fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, e]
    rw [eq_div_iff h]; unfold det2; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, e]
    rw [eq_div_iff h]; unfold det2; ring

/-- the linear map with prescribed values at two vectors -/
def lin2 (p q : E2) (u w : E3) : E2 →ₗ[ℝ] E3 where
  toFun x := (det2 x q / det2 p q) • u + (det2 p x / det2 p q) • w
  map_add' x y := by
    have a : det2 (x + y) q = det2 x q + det2 y q := by simp [det2]; ring
    have b : det2 p (x + y) = det2 p x + det2 p y := by simp [det2]; ring
    rw [a, b, add_div, add_div]; module
  map_smul' c x := by
    have a : det2 (c • x) q = c * det2 x q := by simp [det2]; ring
    have b : det2 p (c • x) = c * det2 p x := by simp [det2]; ring
    rw [a, b, RingHom.id_apply, mul_div_assoc, mul_div_assoc]; module
lemma lin2_left {p q : E2} (h : det2 p q ≠ 0) (u w : E3) : lin2 p q u w p = u := by
  have : det2 p p = 0 := by unfold det2; ring
  show (det2 p q / det2 p q) • u + (det2 p p / det2 p q) • w = u
  rw [div_self h, this]; simp
lemma lin2_right {p q : E2} (h : det2 p q ≠ 0) (u w : E3) : lin2 p q u w q = w := by
  have : det2 q q = 0 := by unfold det2; ring
  show (det2 q q / det2 p q) • u + (det2 p q / det2 p q) • w = w
  rw [div_self h, this]; simp

/-- two vectors with the same mutual distances in the plane and in space -/
structure Gram (p q : E2) (u w : E3) : Prop where
  ne : det2 p q ≠ 0
  l1 : ‖p‖ = ‖u‖
  l2 : ‖q‖ = ‖w‖
  l3 : ‖p - q‖ = ‖u - w‖
lemma Gram.inner {p q : E2} {u w : E3} (g : Gram p q u w) : ⟪p, q⟫_ℝ = ⟪u, w⟫_ℝ := by
  have a := norm_sub_sq_real p q
  have b := norm_sub_sq_real u w
  rw [g.l1, g.l2, g.l3] at a; linarith
def Gram.L {p q : E2} {u w : E3} (g : Gram p q u w) : E2 →ₗᵢ[ℝ] E3 where
  toLinearMap := lin2 p q u w
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have k : ∀ a b : ℝ, ‖a • u + b • w‖^2 = ‖a • p + b • q‖^2 := fun a b => by
      rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, g.l1, g.l2, g.inner]
    conv_rhs => rw [det_decomp g.ne x]
    exact k _ _
lemma Gram.Lp {p q : E2} {u w : E3} (g : Gram p q u w) : g.L p = u := lin2_left g.ne u w
lemma Gram.Lq {p q : E2} {u w : E3} (g : Gram p q u w) : g.L q = w := lin2_right g.ne u w
/-- two isometries equal at two independent vectors are equal -/
lemma iso_ext {p q : E2} (h : det2 p q ≠ 0) {L L' : E2 →ₗᵢ[ℝ] E3} (h1 : L p = L' p) (h2 : L q = L' q) : L = L' := by
  ext1 x; rw [det_decomp h x, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]

/-- the physical plane point of a lifted point -/
def ph (l : ℝ) (P : Casc.L5) : E2 := pt (l * P.a) P.b

/-- cyclic list of lifted rays -/
structure Star where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  nx : Equiv.Perm V
  P : V → Casc.L5
  κ : V → ℝ
  real : V → Prop
attribute [instance] Star.fin Star.dec

namespace Star
variable (S : Star) (θ l : ℝ)
def pv (v : S.V) : S.V := S.nx.symm v
/-- the consistency conditions -/
structure Val : Prop where
  θ0 : 0 < θ
  l0 : 0 < l
  n0 : ∀ v, Casc.NN (θ^2) (θ^2/l^2) (S.P v) (Casc.pl 0 0) = 0
  n1 : ∀ v, Casc.NN (θ^2) (θ^2/l^2) (S.P v) (S.P (S.nx v)) = 0
  ar : ∀ v, 0 < (S.P v).a * (S.P (S.nx v)).b - (S.P v).b * (S.P (S.nx v)).a
  /-- the sectors cover the plane -/
  one : ∀ v v' : S.V, ∀ α ≥ (0:ℝ), ∀ β ≥ (0:ℝ), ∀ α' ≥ (0:ℝ), ∀ β' ≥ (0:ℝ),
    α • ph l (S.P v) + β • ph l (S.P (S.nx v)) = α' • ph l (S.P v') + β' • ph l (S.P (S.nx v')) →
    Finsupp.single v α + Finsupp.single (S.nx v) β = Finsupp.single v' α' + Finsupp.single (S.nx v') β'
  cov : ∀ x : E2, ∃ v, ∃ α ≥ (0:ℝ), ∃ β ≥ (0:ℝ), x = α • ph l (S.P v) + β • ph l (S.P (S.nx v))
variable {S θ l}
lemma Val.gram (h : S.Val θ l) (v : S.V) : Gram (ph l (S.P v)) (ph l (S.P (S.nx v))) (Casc.sp θ l (S.P v)) (Casc.sp θ l (S.P (S.nx v))) := by
  have z : ph l (Casc.pl 0 0) = 0 := by ext i; fin_cases i <;> simp [ph, pt, Casc.pl]
  have z' : Casc.sp θ l (Casc.pl 0 0) = 0 := by ext i; fin_cases i <;> simp [Casc.sp, Casc.pl]
  have d : ∀ P Q : Casc.L5, Casc.NN (θ^2) (θ^2/l^2) P Q = 0 → ‖ph l P - ph l Q‖ = ‖Casc.sp θ l P - Casc.sp θ l Q‖ := fun P Q hh => by
    have := Casc.sp_dist h.l0.ne' P Q hh
    simpa [Dl_apply, ph, pt] using this
  refine ⟨?_, ?_, ?_, d _ _ (h.n1 v)⟩
  · have := h.ar v
    have e : det2 (ph l (S.P v)) (ph l (S.P (S.nx v))) = l * ((S.P v).a * (S.P (S.nx v)).b - (S.P v).b * (S.P (S.nx v)).a) := by
      simp [det2, ph, pt]; ring
    rw [e]; exact (mul_pos h.l0 this).ne'
  · have := d _ _ (h.n0 v); rwa [z, z', sub_zero, sub_zero] at this
  · have := d _ _ (h.n0 (S.nx v)); rwa [z, z', sub_zero, sub_zero] at this
/-- the isometry of the sector between `v` and `nx v` -/
def Val.L (h : S.Val θ l) (v : S.V) : E2 →ₗᵢ[ℝ] E3 := (h.gram v).L
lemma Val.L1 (h : S.Val θ l) (v : S.V) : h.L v (ph l (S.P v)) = Casc.sp θ l (S.P v) := (h.gram v).Lp
lemma Val.L2 (h : S.Val θ l) (v : S.V) : h.L v (ph l (S.P (S.nx v))) = Casc.sp θ l (S.P (S.nx v)) := (h.gram v).Lq
lemma Val.L3 (h : S.Val θ l) (v : S.V) : h.L (S.pv v) (ph l (S.P v)) = Casc.sp θ l (S.P v) := by
  have := h.L2 (S.pv v); unfold pv at *; rwa [Equiv.apply_symm_apply] at this
lemma Val.p0 (h : S.Val θ l) (v : S.V) : ph l (S.P v) ≠ 0 := by
  intro e; have := (h.gram v).ne; rw [e] at this; exact this (by simp [det2])
/-- the fold along the ray `v` -/
def Val.F (h : S.Val θ l) (v : S.V) : Fold where
  x0 := 0
  y0 := 0
  e := ‖ph l (S.P v)‖⁻¹ • ph l (S.P v)
  Lp := h.L v
  Lm := h.L (S.pv v)
  he := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h.p0 v))]
  hL := by rw [map_smul, map_smul, h.L1, h.L3]
/-- closed sector -/
def Sec (S : Star) (l : ℝ) (v : S.V) : Set E2 := {x | ∃ α ≥ (0:ℝ), ∃ β ≥ (0:ℝ), x = α • ph l (S.P v) + β • ph l (S.P (S.nx v))}
/-- anisotropic box -/
def _root_.Crumple.box (l r : ℝ) : Set E2 := {x | |x 0| ≤ l * r ∧ |x 1| ≤ r}

/-- `U` is the cone with bundles of width `ω κ` along the real rays, outside the box of size `r` -/
def Val.Out (h : S.Val θ l) (M ω r : ℝ) (U : E2 → E3) : Prop :=
  ∀ v, ∀ x ∈ S.Sec l v, x ∉ box l r →
    (S.real v → |(h.F v).y x| ≤ (h.F v).hw M (ω * S.κ v) → U x = (h.F v).BE M (ω * S.κ v) x) ∧
    (S.real (S.nx v) → |(h.F (S.nx v)).y x| ≤ (h.F (S.nx v)).hw M (ω * S.κ (S.nx v)) → U x = (h.F (S.nx v)).BE M (ω * S.κ (S.nx v)) x) ∧
    ((S.real v → (h.F v).hw M (ω * S.κ v) < |(h.F v).y x|) → (S.real (S.nx v) → (h.F (S.nx v)).hw M (ω * S.κ (S.nx v)) < |(h.F (S.nx v)).y x|) →
      U x = h.L v x)

/-- quantitative bounds -/
structure CB (S : Star) (c θ l : ℝ) : Prop where
  val : S.Val θ l
  θ1 : θ ≤ 1
  l1 : 1 ≤ l
  card : (Fintype.card S.V : ℝ) ≤ c⁻¹
  bd : ∀ v, |(S.P v).a| ≤ c⁻¹ ∧ |(S.P v).b| ≤ c⁻¹ ∧ |(S.P v).X| ≤ c⁻¹ ∧ |(S.P v).Y| ≤ c⁻¹ ∧ |(S.P v).Z| ≤ c⁻¹
  κ0 : ∀ v, c ≤ S.κ v ∧ S.κ v ≤ 1
  ar : ∀ v, c ≤ (S.P v).a * (S.P (S.nx v)).b - (S.P v).b * (S.P (S.nx v)).a
  a0 : ∀ v, S.real v → c ≤ |(S.P v).a|
  /-- real rays are folded, at least by `c θ`, and not folded back -/
  fold : ∀ v, S.real v → c * θ ≤ (val.F v).φ ∧ (val.F v).φ ≤ π - c
  flat : ∀ v, ¬ S.real v → val.L v = val.L (S.pv v)
/-- quantitative class: genuine folded vertices with bounds `c` -/
structure Cls (S : Star) (c θ l : ℝ) : Prop extends S.CB c θ l where
  ex : ∃ v, S.real v
  /-- all rays lie in an open half space -/
  hem : ∃ C : Casc.L5, C.a = 0 ∧ C.b = 0 ∧ |C.X| ≤ c⁻¹ ∧ |C.Y| ≤ c⁻¹ ∧ |C.Z| ≤ c⁻¹ ∧
    ∀ v, c ≤ (S.P v).a * C.X + (S.P v).b * C.Y + (S.P v).Z * C.Z + θ^2 * ((S.P v).Y * C.Y) + θ^2/l^2 * ((S.P v).X * C.X)

/-- the statement of the iteration: energy exponent `e` for all vertices, uniformly in each class -/
def _root_.Crumple.Good (M e : ℝ) : Prop :=
  ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ ∀ c > 0, ∃ C > 0, ∃ δ ≥ 0, (δ = 0 ∧ e ≤ 1 ∨ 0 < δ ∧ γ ≤ 2 - e) ∧ 4 * c⁻¹ * c⁻¹ * c⁻¹ * (36 * M * δ) ≤ 1/2 ∧
    ∀ (θ l : ℝ) (S : Star) (hS : S.Cls c θ l) (h : ℝ), 0 < h → h ≤ 1 → ∃ U : E2 → E3, WIso U ∧ hS.val.Out M (δ * h ^ γ) (1/2) U ∧
      (∀ᵐ x, ‖fderiv ℝ U x - Jm.toContinuousLinearMap‖ ≤ C * θ) ∧ Eo h U (box l 1) ≤ ENNReal.ofReal (C * θ^2 * l * h ^ e)
end Star
end Crumple
