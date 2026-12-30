import Crumple2.Fan
/-! # Nets from a coherent family of triangles -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Crumple.Star

/-- the coordinates of a point as a function on the names -/
def bc3 {N : Type*} (x y z : N) (α β γ : ℝ) : N →₀ ℝ := Finsupp.single x α + Finsupp.single y β + Finsupp.single z γ
/-- An isometric surface `K` with a coherent family `T` of flat triangles with named vertices (positions `p` on paper, `u` in space). -/
structure Tg (N : Type*) where
  p : N → E2
  u : N → E3
  K : E2 → E3
  T : N → N → N → Prop
  aff : ∀ {x y z}, T x y z → ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
    K (α • p x + β • p y + γ • p z) = α • u x + β • u y + γ • u z
  coh : ∀ {x y z x' y' z'}, T x y z → T x' y' z' → ∀ α β γ α' β' γ' : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
    0 ≤ α' → 0 ≤ β' → 0 ≤ γ' → α' + β' + γ' = 1 → α • p x + β • p y + γ • p z = α' • p x' + β' • p y' + γ' • p z' →
    bc3 x y z α β γ = bc3 x' y' z' α' β' γ'

lemma Sim.zinv_comb (𝒮 : Sim) (α β : ℝ) (a b : E2) :
    𝒮.zinv (α • a + β • b) = (1 - α - β) • 𝒮.zinv 0 + α • 𝒮.zinv a + β • 𝒮.zinv b := by
  unfold Sim.zinv; simp only [smul_add, map_add, map_smul, smul_zero, map_zero]; module

/-- a vertex of the family, with chart and star -/
structure Vx {N : Type*} (G : Tg N) (n : N) where
  A : Sim
  S : Star
  θ : ℝ
  l : ℝ
  θ0 : 0 < θ
  l0 : 0 < l
  ne : Nonempty S.V
  n0 : ∀ v, Casc.NN (θ^2) (θ^2/l^2) (S.P v) (Casc.pl 0 0) = 0
  n1 : ∀ v, Casc.NN (θ^2) (θ^2/l^2) (S.P v) (S.P (S.nx v)) = 0
  ar : ∀ v, 0 < (S.P v).a * (S.P (S.nx v)).b - (S.P v).b * (S.P (S.nx v)).a
  q : S.V → N
  inj : Function.Injective q
  qn : ∀ v, q v ≠ n
  pn : A.zinv 0 = G.p n
  pq : ∀ v, A.zinv (ph l (S.P v)) = G.p (q v)
  un : G.u n = A.b
  uq : ∀ v, G.u (q v) = A.b + A.t • A.G (Casc.sp θ l (S.P v))
  tri : ∀ v, G.T n (q v) (q (S.nx v))
namespace Vx
variable {N : Type*} {G : Tg N} {n : N} (X : Vx G n)
lemma dp (v : X.S.V) : 0 < det2 (ph X.l (X.S.P v)) (ph X.l (X.S.P (X.S.nx v))) := by
  rw [Star.det_ph]; exact mul_pos X.l0 (X.ar v)
lemma pos (α β : ℝ) (v : X.S.V) : X.A.zinv (α • ph X.l (X.S.P v) + β • ph X.l (X.S.P (X.S.nx v))) =
    (1 - α - β) • G.p n + α • G.p (X.q v) + β • G.p (X.q (X.S.nx v)) := by
  rw [Sim.zinv_comb, X.pn, X.pq, X.pq]
lemma val : X.S.Val X.θ X.l where
  θ0 := X.θ0
  l0 := X.l0
  n0 := X.n0
  n1 := X.n1
  ar := X.ar
  one := by
    intro v v' α hα β hβ α' hα' β' hβ' e
    -- scale into the triangles
    set s := (1 + α + β + α' + β')⁻¹
    have q0 : 0 < 1 + α + β + α' + β' := by positivity
    have s0 : 0 < s := by positivity
    have es : s * (1 + α + β + α' + β') = 1 := inv_mul_cancel₀ q0.ne'
    have h1 := mul_nonneg s0.le hα; have h2 := mul_nonneg s0.le hβ; have h3 := mul_nonneg s0.le hα'; have h4 := mul_nonneg s0.le hβ'
    have e' : X.A.zinv ((s*α) • ph X.l (X.S.P v) + (s*β) • ph X.l (X.S.P (X.S.nx v))) =
        X.A.zinv ((s*α') • ph X.l (X.S.P v') + (s*β') • ph X.l (X.S.P (X.S.nx v'))) := by
      have := congrArg (fun y => s • y) e
      simp only [smul_add, smul_smul] at this; rw [this]
    rw [X.pos, X.pos] at e'
    have k := G.coh (X.tri v) (X.tri v') _ _ _ _ _ _ (by nlinarith) h1 h2 (by ring) (by nlinarith) h3 h4 (by ring) e'
    ext w
    have kw := DFunLike.congr_fun k (X.q w)
    have o : ∀ (a : X.S.V) (r : ℝ), (Finsupp.single (X.q a) r) (X.q w) = Finsupp.single a r w := fun a r => by
      classical
      rw [Finsupp.single_apply, Finsupp.single_apply]; simp only [X.inj.eq_iff]
    have z : ∀ r : ℝ, (Finsupp.single n r) (X.q w) = 0 := fun r => Finsupp.single_eq_of_ne (X.qn w)
    unfold bc3 at kw
    simp only [add_apply, o, z, zero_add] at kw ⊢
    have m : ∀ (a : X.S.V) (r : ℝ), Finsupp.single a (s * r) w = s * Finsupp.single a r w := fun a r => by
      classical
      rw [Finsupp.single_apply, Finsupp.single_apply]; split_ifs <;> simp
    rw [m, m, m, m, ← mul_add, ← mul_add] at kw
    exact mul_left_cancel₀ s0.ne' kw
  cov := fun x => by
    have := X.ne
    obtain ⟨v, a, b⟩ := cyc_cov X.S.nx (fun v => ph X.l (X.S.P v)) X.dp x
    exact ⟨v, _, div_nonneg b (X.dp v).le, _, div_nonneg a (X.dp v).le, det_decomp (X.dp v).ne' x⟩

/-- a point of the fan in coordinates -/
lemma rep {h : X.S.Val X.θ X.l} {x : E2} (hx : h.gau (X.A.z x) ≤ 1) : ∃ v, ∃ α ≥ (0:ℝ), ∃ β ≥ (0:ℝ), α + β ≤ 1 ∧ h.gau (X.A.z x) = α + β ∧
    X.A.z x = α • ph X.l (X.S.P v) + β • ph X.l (X.S.P (X.S.nx v)) ∧
    x = (1 - α - β) • G.p n + α • G.p (X.q v) + β • G.p (X.q (X.S.nx v)) := by
  obtain ⟨v, α, a, β, b, e⟩ := h.cov (X.A.z x)
  have g : h.gau (X.A.z x) = α + β := by
    rw [h.gau_eq (v := v) ⟨α, a, β, b, e⟩]; exact lg_of h e
  exact ⟨v, α, a, β, b, g ▸ hx, g, e, by rw [← X.pos, ← e, Sim.zinv_z]⟩
lemma cone {h : X.S.Val X.θ X.l} {x : E2} (hx : h.gau (X.A.z x) ≤ 1) : G.K x = X.A.act h.cone x := by
  obtain ⟨v, α, a, β, b, ab, -, e, e'⟩ := X.rep hx
  rw [e', G.aff (X.tri v) _ _ _ (by linarith) a b (by ring), ← e']
  unfold Sim.act
  rw [h.cone_eq (v := v) ⟨α, a, β, b, e⟩, e, map_add, map_smul, map_smul, h.L1, h.L2, X.un, X.uq, X.uq]
  simp only [map_add, map_smul]; module
end Vx

/-- the hat functions of the vertices are part of a partition of unity -/
theorem Tg.pou {N W : Type*} (G : Tg N) (nm : W → N) (inj : Function.Injective nm) (X : ∀ w, Vx G (nm w)) (h : ∀ w, (X w).S.Val (X w).θ (X w).l)
    (x : E2) (I : Finset W) : ∑ w ∈ I, max 0 (1 - (h w).gau ((X w).A.z x)) ≤ 1 := by
  classical
  by_cases c : ∃ w0, (h w0).gau ((X w0).A.z x) ≤ 1
  · obtain ⟨w0, c⟩ := c
    obtain ⟨v, α, a, β, b, ab, -, -, e⟩ := (X w0).rep c
    set f := bc3 (nm w0) ((X w0).q v) ((X w0).q ((X w0).S.nx v)) (1 - α - β) α β
    have f0 : ∀ n, 0 ≤ f n := fun n => by
      show 0 ≤ (Finsupp.single _ _ + Finsupp.single _ _ + Finsupp.single _ _ : N →₀ ℝ) n
      simp only [add_apply, Finsupp.single_apply]
      refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split_ifs <;> linarith
    have fs : ∀ J : Finset N, ∑ n ∈ J, f n ≤ 1 := fun J => by
      have : ∀ (y : N) (r : ℝ), 0 ≤ r → ∑ n ∈ J, (Finsupp.single y r : N →₀ ℝ) n ≤ r := fun y r hr => by
        simp only [Finsupp.single_apply, Finset.sum_ite_eq']; split_ifs <;> linarith
      show ∑ n ∈ J, (Finsupp.single _ _ + Finsupp.single _ _ + Finsupp.single _ _ : N →₀ ℝ) n ≤ 1
      simp only [add_apply, Finset.sum_add_distrib]
      have h1 := this (nm w0) (1 - α - β) (by linarith)
      have h2 := this ((X w0).q v) α a
      have h3 := this ((X w0).q ((X w0).S.nx v)) β b
      linarith
    have key : ∀ w, max 0 (1 - (h w).gau ((X w).A.z x)) ≤ f (nm w) := fun w => by
      refine max_le (f0 _) ?_
      by_cases c' : (h w).gau ((X w).A.z x) ≤ 1
      · obtain ⟨v', α', a', β', b', ab', g, -, e'⟩ := (X w).rep c'
        have k := G.coh ((X w0).tri v) ((X w).tri v') _ _ _ _ _ _ (by linarith) a b (by ring) (by linarith) a' b' (by ring) (e.symm.trans e')
        show _ ≤ bc3 _ _ _ _ _ _ (nm w)
        rw [k, g]; unfold bc3
        rw [add_apply, add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne ((X w).qn v').symm,
          Finsupp.single_eq_of_ne ((X w).qn _).symm]
        linarith
      · have := f0 (nm w); linarith [not_le.1 c']
    calc _ ≤ ∑ w ∈ I, f (nm w) := Finset.sum_le_sum fun w _ => key w
      _ = ∑ n ∈ I.image nm, f n := (Finset.sum_image fun _ _ _ _ h => inj h).symm
      _ ≤ 1 := fs _
  · push Not at c
    rw [Finset.sum_eq_zero fun w _ => max_eq_left (by linarith [c w])]; exact zero_le_one

/-- a net from a coherent family of triangles -/
def Tg.net {N : Type*} {W : Type} [cW : Countable W] (G : Tg N) (c θ : ℝ) (Λ : Set E2) (nm : W → N) (inj : Function.Injective nm) (X : ∀ w, Vx G (nm w))
    (cb : ∀ w, (X w).S.CB c (X w).θ (X w).l) (kind : ∀ w, (X w).S.Cls c (X w).θ (X w).l ∨ (cb w).val.Line) (or : ∀ w, (X w).A.Or)
    (nb : ∀ w, (X w).S.V → W) (bk : ∀ w v, (X (nb w v)).S.V) (nb_nm : ∀ w v, (X w).S.real v → nm (nb w v) = (X w).q v)
    (bk_real : ∀ w v, (X w).S.real v → (X (nb w v)).S.real (bk w v)) (bk_nm : ∀ w v, (X w).S.real v → (X (nb w v)).q (bk w v) = nm w)
    (ratio : ∀ w v, (X w).S.real v → (X w).A.t ≤ c⁻¹ * (X (nb w v)).A.t) : Net c θ G.K Λ where
  W := W
  A w := (X w).A
  T w := (X w).S
  θ' w := (X w).θ
  l' w := (X w).l
  cb := cb
  kind := kind
  or := or
  nb := nb
  bk := bk
  nb_pos w v hv := by rw [(X w).pq, (X (nb w v)).pn, nb_nm w v hv]
  bk_real := bk_real
  bk_pos w v hv := by rw [(X (nb w v)).pq, (X w).pn, bk_nm w v hv]
  ratio := ratio
  cone w _ hx := (X w).cone hx
  pou := G.pou nm inj X fun w => (cb w).val
end Crumple
