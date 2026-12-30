import Crumple2.Gauge
/-! # A surface with sharp folds and its vertices; replacement of all vertices at once -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple
open Crumple.Star

/-- An isometric surface `K` with sharp folds, together with charts at the vertices of its folds. `Λ` is the set where the vertices accumulate. -/
structure Net (c θ : ℝ) (K : E2 → E3) (Λ : Set E2) where
  W : Type
  [cW : Countable W]
  A : W → Sim
  T : W → Star
  θ' : W → ℝ
  l' : W → ℝ
  cb : ∀ w, (T w).CB c (θ' w) (l' w)
  kind : ∀ w, (T w).Cls c (θ' w) (l' w) ∨ (cb w).val.Line
  or : ∀ w, (A w).Or
  /-- the vertex at the other end of a fold -/
  nb : ∀ w, (T w).V → W
  bk : ∀ w v, (T (nb w v)).V
  nb_pos : ∀ w v, (T w).real v → (A w).zinv (ph (l' w) ((T w).P v)) = (A (nb w v)).zinv 0
  bk_real : ∀ w v, (T w).real v → (T (nb w v)).real (bk w v)
  bk_pos : ∀ w v, (T w).real v → (A (nb w v)).zinv (ph (l' (nb w v)) ((T (nb w v)).P (bk w v))) = (A w).zinv 0
  ratio : ∀ w v, (T w).real v → (A w).t ≤ c⁻¹ * (A (nb w v)).t
  /-- near a vertex the surface is the cone -/
  cone : ∀ w x, (cb w).val.gau ((A w).z x) ≤ 1 → K x = (A w).act (cb w).val.cone x
  /-- the hat functions are part of a partition of unity -/
  pou : ∀ x (I : Finset W), ∑ w ∈ I, max 0 (1 - (cb w).val.gau ((A w).z x)) ≤ 1
attribute [instance] Net.cW

namespace Net
variable {c θ : ℝ} {K : E2 → E3} {Λ : Set E2} (N : Net c θ K Λ)
/-- hat function -/
def b (w : N.W) (x : E2) : ℝ := 1 - (N.cb w).val.gau ((N.A w).z x)
lemma b_cont (hc : 0 < c) (w : N.W) : Continuous (N.b w) := continuous_const.sub (((N.cb w).gau_cont hc).comp (N.A w).z_cont)
lemma b_lip (hc : 0 < c) (w : N.W) (x y : E2) : |N.b w x - N.b w y| ≤ 4 * c⁻¹ * c⁻¹ * ((N.A w).t⁻¹ * ‖x - y‖) := by
  have := (N.cb w).gau_lip hc ((N.A w).z y) ((N.A w).z x)
  rw [Sim.z_dist, norm_sub_rev] at this
  unfold b; rwa [show ∀ a b : ℝ, 1 - a - (1 - b) = b - a by intros; ring]
lemma pou2 {w u : N.W} (h : w ≠ u) (x : E2) : max 0 (N.b w x) + max 0 (N.b u x) ≤ 1 := by
  classical
  have := N.pou x {w, u}
  rwa [Finset.sum_pair h] at this
lemma pou3 {w u u' : N.W} (h : w ≠ u) (h1 : w ≠ u') (h2 : u ≠ u') (x : E2) : max 0 (N.b w x) + (max 0 (N.b u x) + max 0 (N.b u' x)) ≤ 1 := by
  classical
  have := N.pou x {w, u, u'}
  rwa [Finset.sum_insert (by simp [h, h1]), Finset.sum_pair h2] at this

/-- the fold along an edge -/
def E (w : N.W) (v : (N.T w).V) : Fold := (N.A w).fold ((N.cb w).val.F v)
lemma E_x0 (w : N.W) (v : (N.T w).V) : (N.E w v).x0 = (N.A w).zinv 0 := rfl
lemma act_L (w : N.W) (L : E2 →ₗᵢ[ℝ] E3) (x : E2) : (N.A w).act L x = ((N.A w).b + (N.A w).t • (N.A w).G 0) +
    ((N.A w).G.toLinearIsometry.comp (L.comp (N.A w).g.toLinearIsometry)) (x - (N.A w).zinv 0) := by
  have t0 := (N.A w).t0.ne'
  have e := Sim.g_diff (𝒮 := N.A w) x 0
  rw [sub_zero] at e
  show _ = _ + (N.A w).G (L ((N.A w).g (x - (N.A w).zinv 0)))
  rw [e, map_smul, map_smul, map_zero, smul_zero, add_zero]; rfl

/-- `K` near the middle of a fold -/
lemma mid (w : N.W) {v : (N.T w).V} (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (hc : 0 < c) :
    ∀ᶠ x in 𝓝 ((N.A w).zinv (α • ph (N.l' w) ((N.T w).P v))), K x = (N.E w v).corner x := by
  have h := (N.cb w).val
  set p := ph (N.l' w) ((N.T w).P v)
  have hx : (N.A w).z ((N.A w).zinv (α • p)) = α • p := (N.A w).z_zinv _
  have x0 : α • p ≠ 0 := smul_ne_zero h0.ne' (h.p0 v)
  have mem : α • p ∈ (N.T w).Sec (N.l' w) v := ⟨α, h0.le, 0, le_rfl, by simp [p]⟩
  have ev : ∀ᶠ y in 𝓝 (α • p), ∀ u, y ∈ (N.T w).Sec (N.l' w) u → α • p ∈ (N.T w).Sec (N.l' w) u := by
    rw [Filter.eventually_all]; intro u
    by_cases c : α • p ∈ (N.T w).Sec (N.l' w) u
    · exact Eventually.of_forall fun _ _ => c
    · filter_upwards [(sec_closed h u).isOpen_compl.mem_nhds c] with y hy hy' using absurd hy' hy
  have ev2 : ∀ᶠ y in 𝓝 (α • p), h.gau y < 1 := ((N.cb w).gau_cont hc).continuousAt.eventually_lt continuousAt_const (by rw [h.gau_ray v h0.le]; exact h1)
  have zc : Tendsto (N.A w).z (𝓝 ((N.A w).zinv (α • p))) (𝓝 (α • p)) := by
    have := (N.A w).z_cont.tendsto ((N.A w).zinv (α • p)); rwa [hx] at this
  filter_upwards [zc.eventually ev, zc.eventually ev2] with x h1 h2
  have hz := h.sec_mem ((N.A w).z x)
  have near := h.near x0 mem (h1 _ hz)
  rw [N.cone w x h2.le]
  have ey : (N.E w v).y x = (N.A w).t * (h.F v).y ((N.A w).z x) := Sim.fold_y (N.or w) _ x
  have t0 := (N.A w).t0
  have cs : h.cone ((N.A w).z x) = (h.F v).corner ((N.A w).z x) := by
    have z0 : ∀ L : E2 →ₗᵢ[ℝ] E3, (0:E3) + L ((N.A w).z x - 0) = L ((N.A w).z x) := fun L => by rw [sub_zero, zero_add]
    rcases near with e | ⟨-, e⟩ | ⟨⟨β, -, e⟩, -⟩
    · rw [e] at hz; rw [h.cone_eq hz, Fold.corner_p (y_sec h hz)]; exact (z0 _).symm
    · rw [e] at hz; rw [h.cone_eq hz, Fold.corner_m (y_sec' h hz)]; exact (z0 _).symm
    · exfalso
      have a := congrArg (det2 p) e
      have a1 : det2 p (α • p) = 0 := by simp [det2]; ring
      have a2 : det2 p (β • ph (N.l' w) ((N.T w).P ((N.T w).nx v))) = β * det2 p (ph (N.l' w) ((N.T w).P ((N.T w).nx v))) := by simp [det2]; ring
      rw [a1, a2] at a
      have d := det_pos h v
      have b0 : β = 0 := (mul_eq_zero.1 a.symm).resolve_right d.ne'
      rw [b0, zero_smul] at e; exact x0 e
  have := Sim.fold_BE (N.or w) (h.F v) 0 0 x
  rw [mul_zero, Fold.BE_zero, Fold.BE_zero] at this
  show (N.A w).act h.cone x = ((N.A w).fold (h.F v)).corner x
  rw [this]; unfold Sim.act; rw [cs]

/-- the two ends of a fold see the same fold -/
lemma rev (hc : 0 < c) (w : N.W) {v : (N.T w).V} (hv : (N.T w).real v) : (N.E w v).Rev (N.E (N.nb w v) (N.bk w v)) := by
  set u := N.nb w v
  set v' := N.bk w v
  have h := (N.cb w).val
  have h' := (N.cb u).val
  set F := N.E w v
  set F' := N.E u v'
  set p := ph (N.l' w) ((N.T w).P v)
  have tw := (N.A w).t0; have tu := (N.A u).t0
  have p0 : 0 < ‖p‖ := norm_pos_iff.2 (h.p0 v)
  have p0' : 0 < ‖ph (N.l' u) ((N.T u).P v')‖ := norm_pos_iff.2 (h'.p0 v')
  -- the direction
  have dir : ∀ (w : N.W) (v : (N.T w).V) (α : ℝ), (N.A w).zinv (α • ph (N.l' w) ((N.T w).P v)) - (N.A w).zinv 0 =
      ((N.A w).t * α * ‖ph (N.l' w) ((N.T w).P v)‖) • (N.E w v).e := fun w v α => by
    have p0 : ‖ph (N.l' w) ((N.T w).P v)‖ ≠ 0 := norm_ne_zero_iff.2 ((N.cb w).val.p0 v)
    show (N.A w).a + (N.A w).g.symm ((N.A w).t • (α • ph (N.l' w) ((N.T w).P v))) - ((N.A w).a + (N.A w).g.symm ((N.A w).t • (0:E2))) =
      _ • (N.A w).g.symm (‖ph (N.l' w) ((N.T w).P v)‖⁻¹ • ph (N.l' w) ((N.T w).P v))
    rw [smul_zero, map_zero, add_zero, add_sub_cancel_left, map_smul, map_smul, map_smul, smul_smul, smul_smul]
    congr 1; field_simp
  have x01 : F'.x0 = (N.A w).zinv p := (N.nb_pos w v hv).symm
  have x02 : F.x0 = (N.A u).zinv (ph (N.l' u) ((N.T u).P v')) := (N.bk_pos w v hv).symm
  have d1 : F'.x0 - F.x0 = ((N.A w).t * 1 * ‖p‖) • F.e := by
    have := dir w v 1; rw [one_smul] at this; rw [x01]; exact this
  have d2 : F.x0 - F'.x0 = ((N.A u).t * 1 * ‖ph (N.l' u) ((N.T u).P v')‖) • F'.e := by
    have := dir u v' 1; rw [one_smul] at this; rw [x02]; exact this
  set r1 := (N.A w).t * 1 * ‖p‖ with hr1
  set r2 := (N.A u).t * 1 * ‖ph (N.l' u) ((N.T u).P v')‖
  have r10 : 0 < r1 := by positivity
  have r20 : 0 < r2 := by positivity
  have he1 := F.he; have he2 := F'.he
  have ed : r1 • F.e = - (r2 • F'.e) := by rw [← d1, ← d2]; abel
  have r12 : r1 = r2 := by
    have := congrArg norm ed
    rwa [norm_neg, norm_smul, norm_smul, he1, he2, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos r10, abs_of_pos r20] at this
  have hee : F'.e = - F.e := by
    rw [r12, ← smul_neg] at ed
    have := smul_right_injective E2 r20.ne' ed
    rw [this, neg_neg]
  have hn : F'.n = - F.n := by unfold Fold.n; rw [hee, rot_neg]
  -- a point in the middle, and the two corners there
  have m1 := N.mid w (v := v) (1/2) (by norm_num) (by norm_num) hc
  have m2 := N.mid u (v := v') (1/2) (by norm_num) (by norm_num) hc
  set xm := (N.A w).zinv ((1/2:ℝ) • p) with hxm
  have e1 : xm = F.x0 + (r1/2) • F.e := by
    have := dir w v (1/2)
    refine (sub_eq_iff_eq_add'.1 this).trans ?_
    show F.x0 + ((N.A w).t * (1/2) * ‖p‖) • F.e = _
    rw [show (N.A w).t * (1/2) * ‖p‖ = r1/2 by rw [hr1]; ring]
  have e2 : (N.A u).zinv ((1/2:ℝ) • ph (N.l' u) ((N.T u).P v')) = xm := by
    have := dir u v' (1/2)
    rw [sub_eq_iff_eq_add'.1 this, e1]
    have q : (N.A u).zinv 0 = F.x0 + r1 • F.e := by rw [← d1]; show F'.x0 = _; abel
    have q2 : (N.A u).t * (1/2) * ‖ph (N.l' u) ((N.T u).P v')‖ = r1/2 := by rw [r12]; ring
    rw [q, q2]; show _ + (r1/2) • F'.e = _; rw [hee]; module
  rw [e2] at m2
  have ff : ∀ᶠ x in 𝓝 xm, F.corner x = F'.corner x := by filter_upwards [m1, m2] with x a b; rw [← a, ← b]
  have fe : ∀ d : E2, ∃ ε > (0:ℝ), F.corner (xm + ε • d) = F'.corner (xm + ε • d) := fun d => by
    have cd : Tendsto (fun ε : ℝ => xm + ε • d) (𝓝[>] 0) (𝓝 xm) := by
      have : Continuous fun ε : ℝ => xm + ε • d := by fun_prop
      have := this.tendsto 0; rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h1, h2⟩ := ((cd.eventually ff).and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  have en := F.en
  have ee : ⟪F.e, F.e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he1, one_pow]
  have nn : ⟪F.n, F.n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, F.hn, one_pow]
  have hy : ∀ ε a : ℝ, F.y (xm + (a • F.e + ε • F.n)) = ε ∧ F'.y (xm + (a • F.e + ε • F.n)) = -ε := fun ε a => by
    constructor
    · unfold Fold.y; rw [e1, show F.x0 + (r1/2) • F.e + (a • F.e + ε • F.n) - F.x0 = (r1/2 + a) • F.e + ε • F.n by module, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, en, nn]; ring
    · unfold Fold.y
      have : F'.x0 = F.x0 + r1 • F.e := by rw [← d1]; abel
      rw [hn, e1, this, show F.x0 + (r1/2) • F.e + (a • F.e + ε • F.n) - (F.x0 + r1 • F.e) = (r1/2 + a - r1) • F.e + ε • F.n by module, inner_neg_right,
        inner_add_left, real_inner_smul_left, real_inner_smul_left, en, nn]; ring
  have base : F.corner xm = F'.corner xm := ff.self_of_nhds
  have y00 := hy 0 0
  simp only [zero_smul, add_zero, neg_zero] at y00
  have sub : ∀ (L : E2 →ₗᵢ[ℝ] E3) (a b : E2), L (a + b - F.x0) = L (a - F.x0) + L b := fun L a b => by rw [← map_add]; congr 1; abel
  have sub' : ∀ (L : E2 →ₗᵢ[ℝ] E3) (a b : E2), L (a + b - F'.x0) = L (a - F'.x0) + L b := fun L a b => by rw [← map_add]; congr 1; abel
  have onE : F.Lp F.e = F'.Lp F.e := by
    obtain ⟨ε, ε0, he⟩ := fe F.e
    have q := hy 0 ε
    simp only [zero_smul, add_zero, neg_zero] at q
    rw [Fold.corner_p q.1.ge, Fold.corner_p q.2.ge, sub, sub', ← add_assoc, ← add_assoc, ← Fold.corner_p y00.1.ge, ← Fold.corner_p y00.2.ge, base] at he
    have := add_left_cancel he
    rw [map_smul, map_smul] at this; exact smul_right_injective E3 ε0.ne' this
  have onP : F.Lp F.n = F'.Lm F.n := by
    obtain ⟨ε, ε0, he⟩ := fe F.n
    have q := hy ε 0
    simp only [zero_smul, zero_add] at q
    rw [Fold.corner_p (by rw [q.1]; exact ε0.le), Fold.corner_m (by rw [q.2]; linarith), sub, sub', ← add_assoc, ← add_assoc, ← Fold.corner_p y00.1.ge, ← Fold.corner_m y00.2.le, base] at he
    have := add_left_cancel he
    rw [map_smul, map_smul] at this; exact smul_right_injective E3 ε0.ne' this
  have onM : F.Lm F.n = F'.Lp F.n := by
    obtain ⟨ε, ε0, he⟩ := fe (-F.n)
    have q := hy (-ε) 0
    simp only [zero_smul, zero_add, neg_neg, neg_smul] at q
    rw [smul_neg, Fold.corner_m (by rw [q.1]; linarith), Fold.corner_p (by rw [q.2]; exact ε0.le), sub, sub', ← add_assoc, ← add_assoc, ← Fold.corner_m y00.1.le, ← Fold.corner_p y00.2.ge, base] at he
    have := add_left_cancel he
    rw [map_neg, map_neg, map_smul, map_smul, ← smul_neg, ← smul_neg] at this; exact neg_injective (smul_right_injective E3 ε0.ne' this)
  have onE' : F'.Lm F.e = F'.Lp F.e := by
    have := F'.hL; rw [hee, map_neg, map_neg] at this; exact (neg_injective this).symm
  have ext : ∀ L L' : E2 →ₗᵢ[ℝ] E3, L F.e = L' F.e → L F.n = L' F.n → L = L' := fun L L' a b => by
    ext1 x; rw [rot_decomp he1 x, map_add, map_add, map_smul, map_smul, map_smul, map_smul, a]; congr 2
  refine ⟨hee, ?_, ?_, ?_, ?_⟩
  · unfold Fold.y; rw [d1, real_inner_smul_left, en, mul_zero]
  · have c1 : (N.A w).z F'.x0 = p := by rw [x01, Sim.z_zinv]
    have g1 : h.gau p = 1 := by have := h.gau_ray v zero_le_one; rwa [one_smul] at this
    have k1 := N.cone w F'.x0 (by rw [c1]; exact g1.le)
    have k2 := N.cone u F'.x0 (by rw [show (N.A u).z F'.x0 = 0 from Sim.z_zinv _ _, h'.gau_zero]; exact zero_le_one)
    have k3 : (N.A u).act h'.cone F'.x0 = F'.y0 := by
      unfold Sim.act; rw [show (N.A u).z F'.x0 = 0 from Sim.z_zinv _ _]
      have : h'.cone 0 = 0 := by show h'.L _ 0 = 0; rw [map_zero]
      rw [this]; rfl
    rw [← k3, ← k2, k1]
    have cs : h.cone ((N.A w).z F'.x0) = (h.F v).corner ((N.A w).z F'.x0) := by
      have m : p ∈ (N.T w).Sec (N.l' w) v := ⟨1, zero_le_one, 0, le_rfl, by simp [p]⟩
      rw [c1, h.cone_eq m, Fold.corner_p (y_sec h m)]
      show _ = (0:E3) + h.L v (p - 0); rw [sub_zero, zero_add]
    have := Sim.fold_BE (N.or w) (h.F v) 0 0 F'.x0
    rw [mul_zero, Fold.BE_zero, Fold.BE_zero] at this
    show _ = ((N.A w).fold (h.F v)).corner F'.x0
    rw [this]; unfold Sim.act; rw [cs]
  · exact ext _ _ (by rw [← onE, F.hL]) onM.symm
  · exact ext _ _ (by rw [onE', ← onE]) onP.symm
end Net
end Crumple
