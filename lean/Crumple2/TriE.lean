import Crumple2.Lim
/-! # Coherent triangles with points as names -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Crumple.Star

structure TgE (K : E2 → E3) (T : E2 → E2 → E2 → Prop) : Prop where
  aff : ∀ {x y z}, T x y z → ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
    K (α • x + β • y + γ • z) = α • K x + β • K y + γ • K z
  coh : ∀ {x y z x' y' z'}, T x y z → T x' y' z' → ∀ α β γ α' β' γ' : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
    0 ≤ α' → 0 ≤ β' → 0 ≤ γ' → α' + β' + γ' = 1 → α • x + β • y + γ • z = α' • x' + β' • y' + γ' • z' →
    bc3 x y z α β γ = bc3 x' y' z' α' β' γ'
  ed : ∀ {x y z}, T x y z → ‖K x - K y‖ = ‖x - y‖ ∧ ‖K y - K z‖ = ‖y - z‖ ∧ ‖K z - K x‖ = ‖z - x‖
def TgE.tg {K : E2 → E3} {T : E2 → E2 → E2 → Prop} (G : TgE K T) : Tg E2 := ⟨id, K, K, T, G.aff, G.coh⟩

/-- the form and the distances -/
lemma NN_dist {θ l : ℝ} (θ0 : 0 < θ) (l0 : 0 < l) (P Q : Casc.L5) :
    Casc.NN (θ^2) (θ^2/l^2) P Q = 0 ↔ ‖Casc.sp θ l P - Casc.sp θ l Q‖ = ‖ph l P - ph l Q‖ := by
  have k := Casc.NN_meaning θ l 1 l0.ne' P Q
  rw [show θ^2 * (1/l)^2 = θ^2/l^2 by field_simp] at k
  have e1 : ‖Casc.sp θ l P - Casc.sp θ l Q‖^2 = (l * P.a + θ^2/l * P.X - (l * Q.a + θ^2/l * Q.X))^2 +
      (P.b + θ^2 * P.Y - (Q.b + θ^2 * Q.Y))^2 + (θ * P.Z - θ * Q.Z)^2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Casc.sp, sq_abs]
  have e2 : ‖ph l P - ph l Q‖^2 = (l * P.a - l * Q.a)^2 + (P.b - Q.b)^2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [ph, pt, sq_abs]
  have e : ‖Casc.sp θ l P - Casc.sp θ l Q‖^2 - ‖ph l P - ph l Q‖^2 = θ^2 * Casc.NN (θ^2) (θ^2/l^2) P Q := by
    rw [e1, e2]; linear_combination k
  constructor
  · intro h; rw [h, mul_zero, sub_eq_zero] at e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e
  · intro h; rw [h, sub_self] at e
    exact (mul_eq_zero.1 e.symm).resolve_left (by positivity)
lemma Sim.zinv_dist (𝒮 : Sim) (x y : E2) : ‖𝒮.zinv x - 𝒮.zinv y‖ = 𝒮.t * ‖x - y‖ := by
  have := 𝒮.z_dist (𝒮.zinv x) (𝒮.zinv y)
  rw [𝒮.z_zinv, 𝒮.z_zinv] at this
  have t0 := 𝒮.t0; rw [this]; field_simp

/-- a vertex of the surface: chart and star -/
structure VxE (K : E2 → E3) (T : E2 → E2 → E2 → Prop) (w : E2) where
  A : Sim
  S : Star
  θ : ℝ
  l : ℝ
  θ0 : 0 < θ
  l0 : 0 < l
  ne : Nonempty S.V
  ar : ∀ v, 0 < (S.P v).a * (S.P (S.nx v)).b - (S.P v).b * (S.P (S.nx v)).a
  inj : ∀ u v, (S.P u).a = (S.P v).a → (S.P u).b = (S.P v).b → u = v
  aw : A.a = w
  bw : A.b = K w
  hq : ∀ v, K (A.zinv (ph l (S.P v))) = A.b + A.t • A.G (Casc.sp θ l (S.P v))
  tri : ∀ v, T w (A.zinv (ph l (S.P v))) (A.zinv (ph l (S.P (S.nx v))))
namespace VxE
variable {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {w : E2} (X : VxE K T w)
def q (v : X.S.V) : E2 := X.A.zinv (ph X.l (X.S.P v))
lemma sp0 (θ l : ℝ) : Casc.sp θ l (Casc.pl 0 0) = 0 := by ext i; fin_cases i <;> simp [Casc.sp, Casc.pl]
lemma ph0 (l : ℝ) : ph l (Casc.pl 0 0) = 0 := by ext i; fin_cases i <;> simp [ph, pt, Casc.pl]
lemma zinv0 : X.A.zinv 0 = w := by unfold Sim.zinv; rw [smul_zero, map_zero, add_zero, X.aw]
lemma NN_uv (u v : X.S.V) : Casc.NN (X.θ^2) (X.θ^2/X.l^2) (X.S.P u) (X.S.P v) = 0 ↔ ‖K (X.q u) - K (X.q v)‖ = ‖X.q u - X.q v‖ := by
  have t0 := X.A.t0
  rw [NN_dist X.θ0 X.l0]; unfold q
  rw [X.hq, X.hq, Sim.zinv_dist, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos t0]
  exact (mul_right_inj' t0.ne').symm
lemma NN_0 (v : X.S.V) : Casc.NN (X.θ^2) (X.θ^2/X.l^2) (X.S.P v) (Casc.pl 0 0) = 0 ↔ ‖K (X.q v) - K w‖ = ‖X.q v - w‖ := by
  have t0 := X.A.t0
  rw [NN_dist X.θ0 X.l0, sp0, ph0, sub_zero, sub_zero]; unfold q
  have e1 : ‖K (X.A.zinv (ph X.l (X.S.P v))) - K w‖ = X.A.t * ‖Casc.sp X.θ X.l (X.S.P v)‖ := by
    rw [X.hq, ← X.bw, add_sub_cancel_left, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos t0]
  have e2 : ‖X.A.zinv (ph X.l (X.S.P v)) - w‖ = X.A.t * ‖ph X.l (X.S.P v)‖ := by
    have := X.A.zinv_dist (ph X.l (X.S.P v)) 0
    rw [X.zinv0, sub_zero] at this; exact this
  rw [e1, e2]
  exact (mul_right_inj' t0.ne').symm
def vx (G : TgE K T) : Vx G.tg w where
  A := X.A
  S := X.S
  θ := X.θ
  l := X.l
  θ0 := X.θ0
  l0 := X.l0
  ne := X.ne
  n0 v := (X.NN_0 v).2 (by have := (G.ed (X.tri v)).1; rw [norm_sub_rev, norm_sub_rev (X.q v)]; exact this)
  n1 v := (X.NN_uv v _).2 (G.ed (X.tri v)).2.1
  ar := X.ar
  q := X.q
  inj := fun u v h => by
    have h1 : X.A.zinv (ph X.l (X.S.P u)) = X.A.zinv (ph X.l (X.S.P v)) := h
    have h2 := congrArg X.A.z h1
    rw [Sim.z_zinv, Sim.z_zinv] at h2
    have l0 := X.l0.ne'
    have a0 := congrArg (fun v : E2 => v 0) h2; have a1 := congrArg (fun v : E2 => v 1) h2
    simp [ph, pt, l0] at a0 a1
    exact X.inj u v a0 a1
  qn := fun v h => by
    have h1 : X.A.zinv (ph X.l (X.S.P v)) = X.A.zinv 0 := h.trans X.zinv0.symm
    have h2 := congrArg X.A.z h1
    rw [Sim.z_zinv, Sim.z_zinv] at h2
    have l0 := X.l0.ne'
    have a0 := congrArg (fun v : E2 => v 0) h2; have a1 := congrArg (fun v : E2 => v 1) h2
    simp [ph, pt, l0] at a0 a1
    have := X.ar v; rw [a0, a1] at this; simp at this
  pn := X.zinv0
  pq _ := rfl
  un := X.bw.symm
  uq := X.hq
  tri := X.tri
lemma val (G : TgE K T) : X.S.Val X.θ X.l := (X.vx G).val
/-- flat rays -/
lemma flat {v : X.S.V} (h : ‖K (X.q (X.S.pv v)) - K (X.q (X.S.nx v))‖ = ‖X.q (X.S.pv v) - X.q (X.S.nx v)‖) : nn X.S X.θ X.l v = 0 := (X.NN_uv _ _).2 h
end VxE

/-- transport by a similarity -/
lemma TgE.act {K : E2 → E3} {T : E2 → E2 → E2 → Prop} (G : TgE K T) (𝒮 : Sim) :
    TgE (𝒮.act K) (fun x y z => T (𝒮.z x) (𝒮.z y) (𝒮.z z)) := by
  have t0 := 𝒮.t0
  have zc : ∀ (α β γ : ℝ), α + β + γ = 1 → ∀ x y z : E2, 𝒮.z (α • x + β • y + γ • z) = α • 𝒮.z x + β • 𝒮.z y + γ • 𝒮.z z := fun α β γ s x y z => by
    obtain rfl : α = 1 - β - γ := by linarith
    unfold Sim.z; simp only [map_sub, map_add, map_smul]; module
  have zi : Function.Injective 𝒮.z := fun x y h => by rw [← 𝒮.zinv_z x, h, 𝒮.zinv_z]
  refine ⟨fun h α β γ a b c s => ?_, fun h h' α β γ α' β' γ' a b c s a' b' c' s' e => ?_, fun h => ?_⟩
  · unfold Sim.act; rw [zc _ _ _ s, G.aff h _ _ _ a b c s]
    obtain rfl : α = 1 - β - γ := by linarith
    simp only [map_add, map_smul]; module
  · have e' := congrArg 𝒮.z e
    rw [zc _ _ _ s, zc _ _ _ s'] at e'
    have k := G.coh h h' _ _ _ _ _ _ a b c s a' b' c' s' e'
    have k' := congrArg (Finsupp.mapDomain 𝒮.zinv) k
    unfold bc3 at k' ⊢
    simpa only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, 𝒮.zinv_z] using k'
  · have d : ∀ x y : E2, ‖K (𝒮.z x) - K (𝒮.z y)‖ = ‖𝒮.z x - 𝒮.z y‖ → ‖𝒮.act K x - 𝒮.act K y‖ = ‖x - y‖ := fun x y h => by
      unfold Sim.act
      rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul, LinearIsometryEquiv.norm_map, h, 𝒮.z_dist, Real.norm_eq_abs, abs_of_pos t0]
      field_simp
    obtain ⟨a, b, c⟩ := G.ed h
    exact ⟨d _ _ a, d _ _ b, d _ _ c⟩
end Crumple
