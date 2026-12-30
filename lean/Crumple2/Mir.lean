import Crumple2.Glue
import Crumple2.Vd
/-! # Mirror image of a star, and transport of vertices by similarities -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star

def rf2 : E2 ≃ₗᵢ[ℝ] E2 where
  toFun v := pt (v 0) (-v 1)
  invFun v := pt (v 0) (-v 1)
  map_add' v w := by ext i; fin_cases i <;> simp [pt]; ring
  map_smul' c v := by ext i; fin_cases i <;> simp [pt]
  left_inv v := by ext i; fin_cases i <;> simp [pt]
  right_inv v := by ext i; fin_cases i <;> simp [pt]
  norm_map' v := by rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, pt]
def rf3 : E3 ≃ₗᵢ[ℝ] E3 where
  toFun v := !₂[v 0, -v 1, v 2]
  invFun v := !₂[v 0, -v 1, v 2]
  map_add' v w := by ext i; fin_cases i <;> simp; ring
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
lemma rf2_0 (v : E2) : rf2 v 0 = v 0 := rfl
lemma rf2_1 (v : E2) : rf2 v 1 = - v 1 := rfl
lemma rf2_rf2 (v : E2) : rf2 (rf2 v) = v := rf2.left_inv v
lemma rf3_rf3 (v : E3) : rf3 (rf3 v) = v := rf3.left_inv v
lemma rf2_rot (v : E2) : rf2 (rot v) = - rot (rf2 v) := by ext i; fin_cases i <;> simp [rf2, rot, pt]
def mm (P : Casc.L5) : Casc.L5 := ⟨P.a, -P.b, P.X, -P.Y, P.Z⟩
lemma ph_mm (l : ℝ) (P : Casc.L5) : ph l (mm P) = rf2 (ph l P) := by ext i; fin_cases i <;> simp [ph, mm, rf2, pt]
lemma sp_mm (θ l : ℝ) (P : Casc.L5) : Casc.sp θ l (mm P) = rf3 (Casc.sp θ l P) := by ext i; fin_cases i <;> simp [Casc.sp, mm, rf3]; ring
lemma NN_mm (μ ν : ℝ) (P Q : Casc.L5) : Casc.NN μ ν (mm P) (mm Q) = Casc.NN μ ν P Q := by unfold Casc.NN mm; ring
lemma det_mm (P Q : Casc.L5) : (mm Q).a * (mm P).b - (mm Q).b * (mm P).a = P.a * Q.b - P.b * Q.a := by unfold mm; ring
lemma mm_0 : mm (Casc.pl 0 0) = Casc.pl 0 0 := by simp [mm, Casc.pl]

/-- mirror image -/
def Star.mir (S : Star) : Star where
  V := S.V
  nx := S.nx.symm
  P v := mm (S.P v)
  κ := S.κ
  real := S.real
namespace Star
variable {S : Star} {θ l c : ℝ}
lemma mir_pv (v : S.V) : S.mir.pv v = S.nx v := rfl
lemma mir_nx (v : S.V) : S.mir.nx v = S.pv v := rfl
lemma nx_pv' (v : S.V) : S.nx (S.pv v) = v := S.nx.apply_symm_apply v
lemma pv_nx' (v : S.V) : S.pv (S.nx v) = v := S.nx.symm_apply_apply v
lemma Val.mir (h : S.Val θ l) : S.mir.Val θ l where
  θ0 := h.θ0
  l0 := h.l0
  n0 v := by have := h.n0 v; rw [← NN_mm, mm_0] at this; exact this
  n1 := fun (v : S.V) => by
    have := h.n1 (S.pv v); rw [← NN_mm, nx_pv'] at this
    show Casc.NN _ _ (mm (S.P v)) (mm (S.P (S.pv v))) = 0
    rw [← this]; unfold Casc.NN; ring
  ar := fun (v : S.V) => by
    have := h.ar (S.pv v); rw [nx_pv'] at this
    show 0 < (mm (S.P v)).a * (mm (S.P (S.pv v))).b - (mm (S.P v)).b * (mm (S.P (S.pv v))).a
    rwa [det_mm]
  one := fun (v v' : S.V) α a β b α' a' β' b' e => by
    have e1 : β • ph l (S.P (S.pv v)) + α • ph l (S.P (S.nx (S.pv v))) = β' • ph l (S.P (S.pv v')) + α' • ph l (S.P (S.nx (S.pv v'))) := by
      have := congrArg rf2 e
      change rf2 (α • ph l (mm (S.P v)) + β • ph l (mm (S.P (S.pv v)))) = rf2 (α' • ph l (mm (S.P v')) + β' • ph l (mm (S.P (S.pv v')))) at this
      simp only [map_add, map_smul, ph_mm, rf2_rf2] at this
      rw [nx_pv', nx_pv', add_comm, this, add_comm]
    have k := h.one _ _ β b α a β' b' α' a' e1
    rw [nx_pv', nx_pv'] at k
    show Finsupp.single v α + Finsupp.single (S.pv v) β = Finsupp.single v' α' + Finsupp.single (S.pv v') β'
    rw [add_comm, k, add_comm]
  cov x := by
    obtain ⟨v, α, a, β, b, e⟩ := h.cov (rf2 x)
    refine ⟨S.nx v, β, b, α, a, ?_⟩
    have := congrArg rf2 e
    rw [rf2_rf2, map_add, map_smul, map_smul, ← ph_mm, ← ph_mm] at this
    show x = β • ph l (mm (S.P (S.nx v))) + α • ph l (mm (S.P (S.pv (S.nx v))))
    rw [pv_nx', this, add_comm]
lemma Val.mir_L (h : S.Val θ l) (v : S.V) (x : E2) : h.mir.L v x = rf3 (h.L (S.pv v) (rf2 x)) := by
  have e : h.mir.L v = rf3.toLinearIsometry.comp ((h.L (S.pv v)).comp rf2.toLinearIsometry) := by
    refine iso_ext (h.mir.gram v).ne ?_ ?_
    · refine (h.mir.L1 v).trans ?_; show Casc.sp θ l (mm (S.P v)) = rf3 (h.L (S.pv v) (rf2 (ph l (mm (S.P v)))))
      rw [ph_mm, rf2_rf2, h.L3, sp_mm]
    · refine (h.mir.L2 v).trans ?_; show Casc.sp θ l (mm (S.P (S.pv v))) = rf3 (h.L (S.pv v) (rf2 (ph l (mm (S.P (S.pv v))))))
      rw [ph_mm, rf2_rf2, h.L1, sp_mm]
  rw [e]; rfl
lemma Val.mir_e (h : S.Val θ l) (v : S.V) : (h.mir.F v).e = rf2 (h.F v).e := by
  show ‖ph l (mm (S.P v))‖⁻¹ • ph l (mm (S.P v)) = rf2 (‖ph l (S.P v)‖⁻¹ • ph l (S.P v))
  rw [ph_mm, rf2.norm_map, map_smul]
lemma Val.mir_n (h : S.Val θ l) (v : S.V) : (h.mir.F v).n = - rf2 (h.F v).n := by
  unfold Fold.n; rw [h.mir_e, rf2_rot, neg_neg]
lemma Val.mir_Lp (h : S.Val θ l) (v : S.V) (x : E2) : (h.mir.F v).Lp x = rf3 ((h.F v).Lm (rf2 x)) := h.mir_L v x
lemma Val.mir_Lm (h : S.Val θ l) (v : S.V) (x : E2) : (h.mir.F v).Lm x = rf3 ((h.F v).Lp (rf2 x)) := by
  show h.mir.L (S.nx v) x = rf3 (h.L v (rf2 x)); rw [h.mir_L, pv_nx']
lemma Val.mir_φ (h : S.Val θ l) (v : S.V) : (h.mir.F v).φ = (h.F v).φ := by
  unfold Fold.φ; rw [h.mir_n, h.mir_Lp, h.mir_Lm]
  simp only [map_neg, inner_neg_neg, rf3.inner_map_map, rf2_rf2]; rw [real_inner_comm]
lemma Val.mir_y (h : S.Val θ l) (v : S.V) (x : E2) : (h.mir.F v).y x = - (h.F v).y (rf2 x) := by
  unfold Fold.y; rw [h.mir_n]
  show ⟪x - 0, _⟫_ℝ = -⟪rf2 x - 0, _⟫_ℝ
  rw [sub_zero, sub_zero, inner_neg_right, ← rf2.inner_map_map, rf2_rf2]
lemma Val.mir_cone (h : S.Val θ l) (x : E2) : h.mir.cone x = rf3 (h.cone (rf2 x)) := by
  obtain ⟨v, α, a, β, b, e⟩ := h.cov (rf2 x)
  have m : x ∈ S.mir.Sec l (S.nx v) := ⟨β, b, α, a, by
    have := congrArg rf2 e
    rw [rf2_rf2, map_add, map_smul, map_smul, ← ph_mm, ← ph_mm] at this
    show x = β • ph l (mm (S.P (S.nx v))) + α • ph l (mm (S.P (S.pv (S.nx v))))
    rw [pv_nx', this, add_comm]⟩
  rw [h.mir.cone_eq m, h.mir_L, h.cone_eq (v := v) ⟨α, a, β, b, e⟩, pv_nx']
lemma Val.F_corner (h : S.Val θ l) (v : S.V) (x : E2) : (0 ≤ (h.F v).y x → (h.F v).corner x = (h.F v).Lp x) ∧ ((h.F v).y x ≤ 0 → (h.F v).corner x = (h.F v).Lm x) := by
  have e : (h.F v).corner x = if 0 ≤ (h.F v).y x then (h.F v).Lp x else (h.F v).Lm x := by
    unfold Fold.corner; show (0:E3) + _ = _
    rw [zero_add]; show (if _ then (h.F v).Lp (x - 0) else (h.F v).Lm (x - 0)) = _
    rw [sub_zero]
  refine ⟨fun k => by rw [e, ite_eq_left k], fun k => ?_⟩
  rcases k.eq_or_lt with k | k
  · rw [e, ite_eq_left k.ge]
    have d : x = (h.F v).s x • (h.F v).e := by
      have := (h.F v).decomp x; rwa [k, zero_smul, add_zero, show (h.F v).x0 = 0 from rfl, sub_zero] at this
    rw [d, map_smul, map_smul, (h.F v).hL]
  · rw [e, ite_eq_right (not_le.2 k)]
lemma CB.mir (H : S.CB c θ l) : S.mir.CB c θ l where
  val := H.val.mir
  θ1 := H.θ1
  l1 := H.l1
  card := H.card
  bd v := by obtain ⟨a, b, d, e, f⟩ := H.bd v; exact ⟨a, by show |-(S.P v).b| ≤ _; rwa [abs_neg], d, by show |-(S.P v).Y| ≤ _; rwa [abs_neg], f⟩
  κ0 := H.κ0
  ar := fun (v : S.V) => by
    have := H.ar (S.pv v); rw [nx_pv'] at this
    show c ≤ (mm (S.P v)).a * (mm (S.P (S.pv v))).b - (mm (S.P v)).b * (mm (S.P (S.pv v))).a
    rwa [det_mm]
  a0 := H.a0
  fold := fun (v : S.V) hv => by have := H.fold v hv; rw [← H.val.mir_φ] at this; exact this
  flat := fun (v : S.V) hv => by
    ext1 x
    show H.val.mir.L v x = H.val.mir.L (S.nx v) x
    rw [H.val.mir_L, H.val.mir_L, pv_nx', H.flat v hv]
lemma Cls.mir (H : S.Cls c θ l) : S.mir.Cls c θ l where
  toCB := H.toCB.mir
  ex := H.ex
  hem := by
    obtain ⟨C, a, b, d, e, f, k⟩ := H.hem
    refine ⟨mm C, a, by show -C.b = 0; rw [b, neg_zero], d, by show |-C.Y| ≤ _; rwa [abs_neg], f, fun v => ?_⟩
    have := k v
    show c ≤ (mm (S.P v)).a * (mm C).X + (mm (S.P v)).b * (mm C).Y + (mm (S.P v)).Z * (mm C).Z + θ^2 * ((mm (S.P v)).Y * (mm C).Y) + θ^2/l^2 * ((mm (S.P v)).X * (mm C).X)
    unfold mm; simp only [neg_mul_neg]; exact this
lemma Val.Line.mir {h : S.Val θ l} (H : h.Line) : h.mir.Line := by
  obtain ⟨v0, v1, r0, r1, o, k, R, co⟩ := H
  refine ⟨v0, v1, r0, r1, o, k, ⟨?_, ?_, ?_, ?_, ?_⟩, fun x => ?_⟩
  · rw [h.mir_e, h.mir_e, R.e, map_neg]
  · show ⟪(0:E2) - 0, _⟫_ℝ = 0; simp
  · rw [((h.mir.F_corner v0 _).1 (by show 0 ≤ ⟪(0:E2) - 0, _⟫_ℝ; simp))]
    show (0:E3) = (h.mir.F v0).Lp 0; rw [map_zero]
  · ext1 x; rw [h.mir_Lp, h.mir_Lm, R.Lm]
  · ext1 x; rw [h.mir_Lp, h.mir_Lm, R.Lp]
  · rw [h.mir_cone, co]
    rcases le_total 0 ((h.F v0).y (rf2 x)) with k | k
    · rw [(h.F_corner v0 _).1 k, (h.mir.F_corner v0 x).2 (by rw [h.mir_y]; linarith), h.mir_Lm]
    · rw [(h.F_corner v0 _).2 k, (h.mir.F_corner v0 x).1 (by rw [h.mir_y]; linarith), h.mir_Lp]
end Star

/-! ## transport -/
/-- similarity followed by a similarity: `A` seen through `𝒮` -/
def Sim.trs (𝒮 A : Sim) : Sim := ⟨𝒮.t * A.t, mul_pos 𝒮.t0 A.t0, 𝒮.g.trans A.g, 𝒮.zinv A.a, A.G.trans 𝒮.G, 𝒮.b + 𝒮.t • 𝒮.G A.b⟩
lemma Sim.trs_zinv (𝒮 A : Sim) (y : E2) : (𝒮.trs A).zinv y = 𝒮.zinv (A.zinv y) := by
  show 𝒮.zinv A.a + 𝒮.g.symm (A.g.symm ((𝒮.t * A.t) • y)) = 𝒮.a + 𝒮.g.symm (𝒮.t • (A.a + A.g.symm (A.t • y)))
  unfold Sim.zinv; simp only [smul_add, map_add, map_smul, smul_smul]; abel
lemma Sim.trs_act (𝒮 A : Sim) (y : E3) : (𝒮.trs A).b + (𝒮.trs A).t • (𝒮.trs A).G y = 𝒮.b + 𝒮.t • 𝒮.G (A.b + A.t • A.G y) := by
  show 𝒮.b + 𝒮.t • 𝒮.G A.b + (𝒮.t * A.t) • 𝒮.G (A.G y) = _
  simp only [map_add, map_smul, smul_add, smul_smul]; abel
/-- mirrored chart -/
def Sim.fl (A : Sim) : Sim := ⟨A.t, A.t0, A.g.trans rf2, A.a, rf3.trans A.G, A.b⟩
lemma Sim.fl_zinv (A : Sim) (y : E2) : A.fl.zinv (rf2 y) = A.zinv y := by
  show A.a + A.g.symm (rf2.symm (A.t • rf2 y)) = A.a + A.g.symm (A.t • y)
  rw [← map_smul, LinearIsometryEquiv.symm_apply_apply]
lemma Sim.fl_act (A : Sim) (y : E3) : A.fl.G (rf3 y) = A.G y := by show A.G (rf3 (rf3 y)) = _; rw [rf3_rf3]
/-- orientation reversing -/
def Sim.Ro (𝒮 : Sim) : Prop := ∀ v, 𝒮.g (rot v) = - rot (𝒮.g v)

namespace Casc
end Casc
variable {c : ℝ} {K K' : E2 → E3} {T T' : E2 → E2 → E2 → Prop} {Ed Ed' : E2 → E2 → Prop} {w : E2} {t θ l : ℝ}
/-- transport by an orientation preserving similarity -/
theorem Vd.trA (X : Vd c K T Ed w t θ l) (𝒮 : Sim) (o : 𝒮.Or)
    (kw : K' (𝒮.zinv w) = 𝒮.b + 𝒮.t • 𝒮.G (K w)) (kq : ∀ v, K' (𝒮.zinv (X.X.q v)) = 𝒮.b + 𝒮.t • 𝒮.G (K (X.X.q v)))
    (tr : ∀ v, T' (𝒮.zinv w) (𝒮.zinv (X.X.q v)) (𝒮.zinv (X.X.q (X.X.S.nx v))))
    (ed : ∀ x, Ed' (𝒮.zinv w) x ↔ ∃ y, Ed w y ∧ x = 𝒮.zinv y) : ∃ V : Vd c K' T' Ed' (𝒮.zinv w) (𝒮.t * t) θ l, V.X.A = 𝒮.trs X.X.A := by
  have hz : ∀ v, (𝒮.trs X.X.A).zinv (ph X.X.l (X.X.S.P v)) = 𝒮.zinv (X.X.q v) := fun v => 𝒮.trs_zinv _ _
  let Y : VxE K' T' (𝒮.zinv w) := {
    A := 𝒮.trs X.X.A
    S := X.X.S
    θ := X.X.θ
    l := X.X.l
    θ0 := X.X.θ0
    l0 := X.X.l0
    ne := X.X.ne
    ar := X.X.ar
    inj := X.X.inj
    aw := congrArg 𝒮.zinv X.X.aw
    bw := by rw [kw, ← X.X.bw]; rfl
    hq := fun v => by
      rw [hz, 𝒮.trs_act, ← X.X.hq v]; exact kq v
    tri := fun v => by rw [hz, hz]; exact tr v }
  refine ⟨{
           X := Y
           or := fun v => by
            show X.X.A.g (𝒮.g (rot v)) = rot (X.X.A.g (𝒮.g v)); rw [o v, X.or]
           ht := by show 𝒮.t * X.X.A.t = _; rw [X.ht]
           hθ := X.hθ
           hl := X.hl
           cb := X.cb
           kind := X.kind
           e1 := fun v hv => (ed _).2 ⟨_, X.e1 v hv, hz v⟩
           e2 := fun x hx => by
            obtain ⟨y, hy, rfl⟩ := (ed x).1 hx
            obtain ⟨v, hv, rfl⟩ := X.e2 y hy
            exact ⟨v, hv, hz v⟩ }, rfl⟩
theorem Vd.tr (X : Vd c K T Ed w t θ l) (𝒮 : Sim) (o : 𝒮.Or)
    (kw : K' (𝒮.zinv w) = 𝒮.b + 𝒮.t • 𝒮.G (K w)) (kq : ∀ v, K' (𝒮.zinv (X.X.q v)) = 𝒮.b + 𝒮.t • 𝒮.G (K (X.X.q v)))
    (tr : ∀ v, T' (𝒮.zinv w) (𝒮.zinv (X.X.q v)) (𝒮.zinv (X.X.q (X.X.S.nx v))))
    (ed : ∀ x, Ed' (𝒮.zinv w) x ↔ ∃ y, Ed w y ∧ x = 𝒮.zinv y) : Nonempty (Vd c K' T' Ed' (𝒮.zinv w) (𝒮.t * t) θ l) :=
  let ⟨V, _⟩ := X.trA 𝒮 o kw kq tr ed; ⟨V⟩
/-- transport by an orientation reversing similarity -/
theorem Vd.trmA (X : Vd c K T Ed w t θ l) (𝒮 : Sim) (o : 𝒮.Ro)
    (kw : K' (𝒮.zinv w) = 𝒮.b + 𝒮.t • 𝒮.G (K w)) (kq : ∀ v, K' (𝒮.zinv (X.X.q v)) = 𝒮.b + 𝒮.t • 𝒮.G (K (X.X.q v)))
    (tr : ∀ v, T' (𝒮.zinv w) (𝒮.zinv (X.X.q (X.X.S.nx v))) (𝒮.zinv (X.X.q v)))
    (ed : ∀ x, Ed' (𝒮.zinv w) x ↔ ∃ y, Ed w y ∧ x = 𝒮.zinv y) : ∃ V : Vd c K' T' Ed' (𝒮.zinv w) (𝒮.t * t) θ l, V.X.A = 𝒮.trs X.X.A.fl := by
  have hz : ∀ v, (𝒮.trs X.X.A.fl).zinv (ph X.X.l (X.X.S.mir.P v)) = 𝒮.zinv (X.X.q v) := fun v => by
    rw [𝒮.trs_zinv]; show 𝒮.zinv (X.X.A.fl.zinv (ph X.X.l (mm _))) = _
    rw [ph_mm, Sim.fl_zinv]; rfl
  let Y : VxE K' T' (𝒮.zinv w) := {
    A := 𝒮.trs X.X.A.fl
    S := X.X.S.mir
    θ := X.X.θ
    l := X.X.l
    θ0 := X.X.θ0
    l0 := X.X.l0
    ne := X.X.ne
    ar := X.cb.val.mir.ar
    inj := fun u v h1 h2 => X.X.inj u v h1 (neg_injective h2)
    aw := congrArg 𝒮.zinv X.X.aw
    bw := by rw [kw, ← X.X.bw]; rfl
    hq := fun v => by
      rw [hz, 𝒮.trs_act]
      show _ = 𝒮.b + 𝒮.t • 𝒮.G (X.X.A.b + X.X.A.t • X.X.A.fl.G (Casc.sp X.X.θ X.X.l (mm (X.X.S.P v))))
      rw [sp_mm, Sim.fl_act, ← X.X.hq v]; exact kq v
    tri := fun (v : X.X.S.V) => by
      refine Eq.mpr (congrArg₂ (T' _) (hz v) (hz _)) ?_; have := tr (X.X.S.pv v); rw [nx_pv'] at this; exact this }
  refine ⟨{
           X := Y
           or := fun v => by
            show rf2 (X.X.A.g (𝒮.g (rot v))) = rot (rf2 (X.X.A.g (𝒮.g v)))
            rw [o v, map_neg, X.or, map_neg, rf2_rot, neg_neg]
           ht := by show 𝒮.t * X.X.A.t = _; rw [X.ht]
           hθ := X.hθ
           hl := X.hl
           cb := X.cb.mir
           kind := X.kind.mir
           e1 := fun v hv => (ed _).2 ⟨_, X.e1 v hv, hz v⟩
           e2 := fun x hx => by
            obtain ⟨y, hy, rfl⟩ := (ed x).1 hx
            obtain ⟨v, hv, rfl⟩ := X.e2 y hy
            exact ⟨v, hv, hz v⟩ }, rfl⟩
theorem Vd.trm (X : Vd c K T Ed w t θ l) (𝒮 : Sim) (o : 𝒮.Ro)
    (kw : K' (𝒮.zinv w) = 𝒮.b + 𝒮.t • 𝒮.G (K w)) (kq : ∀ v, K' (𝒮.zinv (X.X.q v)) = 𝒮.b + 𝒮.t • 𝒮.G (K (X.X.q v)))
    (tr : ∀ v, T' (𝒮.zinv w) (𝒮.zinv (X.X.q (X.X.S.nx v))) (𝒮.zinv (X.X.q v)))
    (ed : ∀ x, Ed' (𝒮.zinv w) x ↔ ∃ y, Ed w y ∧ x = 𝒮.zinv y) : Nonempty (Vd c K' T' Ed' (𝒮.zinv w) (𝒮.t * t) θ l) :=
  let ⟨V, _⟩ := X.trmA 𝒮 o kw kq tr ed; ⟨V⟩
end Crumple
