import Crumple2.Meet
/-! # The bends in the outer cells -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

/-- coordinates `f` of the point `p` in a triangle -/
def Rp (x y z : E2) (f : E2 →₀ ℝ) (p : E2) : Prop := ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ p = α • x + β • y + γ • z ∧ f = bc3 x y z α β γ
/-- `f` lives on two names -/
def Sp (p q : E2) (f : E2 →₀ ℝ) : Prop := ∀ n, n ≠ p → n ≠ q → f n = 0
lemma Sp.sw {p q : E2} {f : E2 →₀ ℝ} (h : Sp p q f) : Sp q p f := fun n a b => h n b a
lemma Rp.bm {x y z p : E2} {f : E2 →₀ ℝ} (h : Rp x y z f p) : bm f = (p, 1) := by
  obtain ⟨α, β, γ, a, b, c, s, e, rfl⟩ := h; rw [bm_bc3, e, s]
lemma Rp.rot {x y z p : E2} {f : E2 →₀ ℝ} (h : Rp x y z f p) : Rp y z x f p := by
  obtain ⟨α, β, γ, a, b, c, s, e, rfl⟩ := h
  exact ⟨β, γ, α, b, c, a, by linarith, by rw [e]; abel, by unfold bc3; abel⟩
lemma Sp.eq {p q x : E2} {f g : E2 →₀ ℝ} (hf : Sp p q f) (hg : Sp p q g) (h : bm f = (x, 1)) (h' : bm g = (x, 1)) : f = g := bc3_two hf hg (h.trans h'.symm)
lemma Sp.single {p q : E2} {f : E2 →₀ ℝ} (hf : Sp p q f) (h : bm f = (p, 1)) : f = Finsupp.single p 1 := by
  refine hf.eq (x := p) (fun n a _ => Finsupp.single_eq_of_ne a) h ?_
  unfold Crumple.bm; simp [Finsupp.linearCombination_single]
lemma coh_of {x y z x' y' z' : E2} (h : ∀ p f g, Rp x y z f p → Rp x' y' z' g p → f = g) : Coh x y z x' y' z' :=
  fun α β γ α' β' γ' a b c s a' b' c' s' e => h _ _ _ ⟨α, β, γ, a, b, c, s, rfl, rfl⟩ ⟨α', β', γ', a', b', c', s', e, rfl⟩
/-- a point on an edge -/
lemma Rp.edge {x y z p : E2} {f : E2 →₀ ℝ} (h : Rp x y z f p) (d : 0 < cr x y z) (c : cr x y p = 0) : Sp x y f := by
  obtain ⟨α, β, γ, a, b, c0, s, rfl, rfl⟩ := h
  rw [cr_af x y α β γ s, cr_l, cr_r] at c
  have : γ = 0 := by
    have : γ * cr x y z = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right d.ne'
  intro n h1 h2
  exact bc3_zero (fun e => absurd e.symm h1) (fun e => absurd e.symm h2) (fun _ => this)

lemma pp0 (U D N : L5) (g : ℝ) : (pp U 0 D g N).a = U.a + g * N.a ∧ (pp U 0 D g N).b = U.b + g * N.b := by unfold pp; constructor <;> simp
lemma crz (A : Sim) (hA : A.Or) (a b p : E2) : cr (A.zinv a) (A.zinv b) p = A.t^2 * det2 (b - a) (A.z p - a) := by
  conv_lhs => rw [← A.zinv_z p]
  have s : ∀ x y, A.zinv x - A.zinv y = A.t • A.g.symm (x - y) := fun x y => by
    unfold Sim.zinv; rw [add_sub_add_left_eq_sub, ← map_sub, ← smul_sub, map_smul]
  have d : ∀ x y, det2 (A.g.symm x) (A.g.symm y) = det2 x y := fun x y => by rw [← hA.det, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  have m : ∀ x y : E2, det2 (A.t • x) (A.t • y) = A.t^2*det2 x y := fun x y => by simp [det2]; ring
  unfold cr; rw [s, s, m, d]
lemma zcomb (A : Sim) {α β γ : ℝ} (s : α + β + γ = 1) (x y z : E2) : A.z (α • x + β • y + γ • z) = α • A.z x + β • A.z y + γ • A.z z := by
  obtain rfl : α = 1 - β - γ := by linarith
  unfold Sim.z; simp only [map_sub, map_add, map_smul]; module
namespace Sys
variable {S : Star} {Y : Sys S}
/-- all blocks have their triangles -/
def Bs (Y : Sys S) : Prop := ∀ v, BT (Y.k v) (Y.K v) (Y.T v) (Y.n v) (Y.R v)
namespace Ok
variable {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} (H : Y.Ok M c₀ c B lam θ l hS)
include H
lemma bs : Y.Bs := fun v => by
  by_cases h : S.real v
  · obtain ⟨-, b, n, S0, P, L, K, T, R⟩ := H.real v h
    rw [K, T, R, n]; exact bt_strip P L
  · obtain ⟨-, n, K, T, R⟩ := H.flat v h
    rw [T]; exact bt_flat _ _ _ _
lemma cell3 {j : Y.J} (h : j.2.1+1 < Y.n j.1) {p : E2} : (cr (xH (H.su j)) (xH j) p = 0 ↔ ((Y.A j.1).z p) 0 = Y.k j.1/8) ∧
    (Y.k j.1/8 ≤ ((Y.A j.1).z p) 0 → (U j).b ≤ ((Y.A j.1).z p) 1 → ((Y.A j.1).z p) 1 ≤ (U (H.su j)).b → p ∈ cell (Lad.ed H.su (xG θ l) xH hh (j,3))) := by
  have R := (H.blk j.1).ok
  have e := H.suj j h
  have t0 := (Y.A j.1).t0
  have hor := (H.fr j.1).or
  have g0 : 0 < (Y.R j.1).g j.2 := by
    have w := R.win _ h 0 ⟨by norm_num, le_rfl⟩
    rw [zero_mul, add_zero] at w
    exact ps H.B0 (n := 1) (by rwa [pow_one])
  have a1 : (U j).a = 1/8 := R.Ua _ j.2.isLt
  have a3 : (N j).a = 0 := R.Na _ (by omega)
  have a4 : (N j).b = 1 := R.Nb _ (by omega)
  have nU : U (H.su j) = pp (U j) 0 (D j) ((Y.R j.1).g j.2) (N j) := by rw [e]; exact R.nU _ h
  have a2 : (U (H.su j)).a = 1/8 := by rw [nU, (pp0 _ _ _ _).1, a1, a3]; ring
  have b2 : (U (H.su j)).b = (U j).b + (Y.R j.1).g j.2 := by rw [nU, (pp0 _ _ _ _).2, a4]; ring
  have e1 : xH (H.su j) = (Y.A j.1).zinv (ph (Y.k j.1) (U (H.su j))) := by
    show Y.xx (H.su j).1 _ = _; rw [show (H.su j).1 = j.1 by rw [e]]; rfl
  have r1 : xH j + hh j = (Y.A j.1).zinv (ph (Y.k j.1) (U j) + pt (1/(Y.A j.1).t) 0) := by have := H.ray_z j 1; rwa [one_smul] at this
  have r2 : xH (H.su j) + hh (H.su j) = (Y.A j.1).zinv (ph (Y.k j.1) (U (H.su j)) + pt (1/(Y.A j.1).t) 0) := by
    have := H.ray_z (H.su j) 1; rw [one_smul] at this; rw [this, show (H.su j).1 = j.1 by rw [e]]
  have q : cr (xH (H.su j)) (xH j) p = (Y.A j.1).t^2 * ((Y.R j.1).g j.2 * (((Y.A j.1).z p) 0 - Y.k j.1/8)) := by
    rw [e1]; show cr _ ((Y.A j.1).zinv (ph (Y.k j.1) (U j))) p = _
    rw [crz _ hor]; congr 1; simp only [det2, ph, pt, a1, a2, b2, PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  constructor
  · rw [q]
    have : (Y.A j.1).t^2 ≠ 0 := by positivity
    constructor
    · intro h; have := (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left this)).resolve_left g0.ne'; linarith
    · intro h; rw [h]; ring
  · intro h0 h1 h2 m
    fin_cases m
    · show 0 ≤ cr (xH j) (xH j + hh j) p
      rw [r1]; show 0 ≤ cr ((Y.A j.1).zinv (ph (Y.k j.1) (U j))) _ p
      rw [crz _ hor]
      have : det2 (ph (Y.k j.1) (U j) + pt (1/(Y.A j.1).t) 0 - ph (Y.k j.1) (U j)) ((Y.A j.1).z p - ph (Y.k j.1) (U j)) = 1/(Y.A j.1).t * (((Y.A j.1).z p) 1 - (U j).b) := by
        simp [det2, ph, pt]
      rw [this]; have := sub_nonneg.2 h1; positivity
    · show 0 ≤ cr (xH (H.su j)) (xH j) p
      rw [q]; have := sub_nonneg.2 h0; positivity
    · show 0 ≤ cr (xH (H.su j) + hh (H.su j)) (xH (H.su j)) p
      rw [r2, e1, crz _ hor]
      have : det2 (ph (Y.k j.1) (U (H.su j)) - (ph (Y.k j.1) (U (H.su j)) + pt (1/(Y.A j.1).t) 0)) ((Y.A j.1).z p - (ph (Y.k j.1) (U (H.su j)) + pt (1/(Y.A j.1).t) 0)) =
          1/(Y.A j.1).t * ((U (H.su j)).b - ((Y.A j.1).z p) 1) := by
        simp [det2, ph, pt]; ring
      rw [this]; have := sub_nonneg.2 h2; positivity
/-- a triangle with the edge between two rungs -/
lemma edge_tri (j : Y.J) (h : j.2.1+1 < Y.n j.1) (hr : (Y.R j.1).r j.2 ∨ (Y.R j.1).r (j.2+1)) : ∃ w, Y.T j.1 (ph (Y.k j.1) (U j)) w (ph (Y.k j.1) (U (H.su j))) := by
  have R := (H.blk j.1).ok
  have rot := fun {x y z} => (H.bs j.1).rot (x := x) (y := y) (z := z)
  rw [H.suj j h]
  rcases hr with r | r
  · rcases q : (Y.R j.1).qa j.2 with _ | ⟨s, a⟩
    · exact ⟨_, R.ta0 _ h r q⟩
    · exact ⟨_, (R.ta1 _ h r s a q).2.2⟩
  · rcases q : (Y.R j.1).qb (j.2+1) with _ | ⟨s, a⟩
    · exact ⟨_, rot (R.tb0 _ h r q)⟩
    · exact ⟨_, rot (R.tb1 _ h r s a q).2.1⟩
/-- a point of a bend: its cell, and its coordinates on the edge of the hole -/
theorem bend_loc {v : S.V} {x y z p : E2} {f : E2 →₀ ℝ} (t : Y.T v ((Y.A v).z x) ((Y.A v).z y) ((Y.A v).z z)) (hp : Rp x y z f p) :
    ∃ j : Y.J, j.1 = v ∧ j.2.1+1 < Y.n j.1 ∧ p ∈ cell (Lad.ed H.su (xG θ l) xH hh (j,3)) ∧ (cr (xH (H.su j)) (xH j) p = 0 → Sp (xH j) (xH (H.su j)) f) := by
  have B := H.bs v
  obtain ⟨α, β, γ, a, b, c, s, rfl, rfl⟩ := hp
  obtain ⟨x0, x1, x2⟩ := B.lo t; obtain ⟨y0, y1, y2⟩ := B.lo (B.rot t); obtain ⟨z0, z1, z2⟩ := B.lo (B.rot (B.rot t))
  have e := zcomb (Y.A v) s x y z
  have e0 : ∀ i, ((Y.A v).z (α • x + β • y + γ • z)) i = α * ((Y.A v).z x) i + β * ((Y.A v).z y) i + γ * ((Y.A v).z z) i := fun i => by rw [e]; simp
  set p := α • x + β • y + γ • z with hp
  have p0 : Y.k v/8 ≤ ((Y.A v).z p) 0 := by rw [e0]; obtain rfl : α = 1 - β - γ := by linarith
                                            nlinarith
  have n1 := (H.blk v).n1
  by_cases c0 : ((Y.A v).z p) 0 = Y.k v/8
  · obtain ⟨i, hi, r, i1, i2⟩ := B.gap _ c0 t α β γ a b c s e
    set j : Y.J := ⟨v, ⟨i, by omega⟩⟩ with hj
    have hs := H.suj j hi
    have U2 : U (H.su j) = (Y.R v).U (i+1) := by rw [hs]; rfl
    refine ⟨j, rfl, hi, (H.cell3 (j := j) hi).2 p0 i1 (by rw [U2]; exact i2), fun _ => ?_⟩
    obtain ⟨w, hw⟩ := H.edge_tri j hi r
    have A1 : (Y.A v).z (xH j) = ph (Y.k v) (U j) := Sim.z_zinv _ _
    have A2 : (Y.A v).z (xH (H.su j)) = ph (Y.k v) (U (H.su j)) := by
      have : xH (H.su j) = (Y.A v).zinv (ph (Y.k v) (U (H.su j))) := by show Y.xx (H.su j).1 _ = _; rw [show (H.su j).1 = v by rw [hs]]; rfl
      rw [this, Sim.z_zinv]
    have G := B.G.act (Y.A v)
    have t' : Y.T v ((Y.A v).z (xH j)) ((Y.A v).z ((Y.A v).zinv w)) ((Y.A v).z (xH (H.su j))) := by rw [A1, A2, Sim.z_zinv]; exact hw
    -- the point on the edge
    have cc := (H.cell3 (j := j) hi (p := p)).1.2 c0
    have ne : xH (H.su j) ≠ xH j := fun q => by
      have q' := congrArg (fun x => ((Y.A v).z x) 1) q
      simp only [A1, A2, U2] at q'
      have w := (H.blk v).ok.win _ hi 0 ⟨by norm_num, le_rfl⟩
      rw [zero_mul, add_zero] at w
      have g0 := ps H.B0 (n := 1) (by rwa [pow_one])
      have nU := (H.blk v).ok.nU _ hi
      have a4 := (H.blk v).ok.Nb (i+1) (by omega)
      have : ((Y.R v).U (i+1)).b = ((Y.R v).U i).b + (Y.R v).g i := by rw [nU, (pp0 _ _ _ _).2, a4]; ring
      simp [ph, pt, U, hj] at q'; linarith
    obtain ⟨r', hr'⟩ := on_line ne cc
    have z1' : ((Y.A v).z p) 1 = (1-r') * (U (H.su j)).b + r' * (U j).b := by
      have : p = (1-r') • xH (H.su j) + r' • xH j + (0:ℝ) • (0:E2) := by rw [hr']; module
      rw [this, zcomb _ (by ring), A1, A2]; simp [ph, pt]
    have gg : (U j).b < (U (H.su j)).b := by
      have w := (H.blk v).ok.win _ hi 0 ⟨by norm_num, le_rfl⟩
      rw [zero_mul, add_zero] at w
      have g0 := ps H.B0 (n := 1) (by rwa [pow_one])
      have nU := (H.blk v).ok.nU _ hi
      have a4 := (H.blk v).ok.Nb (i+1) (by omega)
      have : ((Y.R v).U (i+1)).b = ((Y.R v).U i).b + (Y.R v).g i := by rw [nU, (pp0 _ _ _ _).2, a4]; ring
      rw [U2, this]; show ((Y.R v).U i).b < _; linarith
    have r0 : 0 ≤ r' := by
      have : ((Y.A v).z p) 1 ≤ (U (H.su j)).b := by rw [U2]; exact i2
      by_contra k; push Not at k; nlinarith
    have r1 : r' ≤ 1 := by
      have : (U j).b ≤ ((Y.A v).z p) 1 := i1
      by_contra k; push Not at k; nlinarith
    have k := G.coh t t' α β γ r' 0 (1-r') a b c s r0 le_rfl (by linarith) (by ring) (by rw [← hp, hr']; module)
    rw [k]
    intro n h1 h2
    exact bc3_zero (fun e => absurd e.symm h1) (fun _ => rfl) (fun e => absurd e.symm h2)
  · have n2 : 0 < Y.n v - 1 := by
      have := B.n2 t; omega
    obtain ⟨i, hi, i1, i2⟩ := dIVT (f := fun i => ((Y.R v).U i).b) (y := ((Y.A v).z p) 1) (Y.n v - 1) n2
      (by rw [e0]; obtain rfl : α = 1 - β - γ := by linarith
          nlinarith) (by rw [e0]; obtain rfl : α = 1 - β - γ := by linarith
                         nlinarith)
    have hi' : i+1 < Y.n v := by omega
    set j : Y.J := ⟨v, ⟨i, by omega⟩⟩ with hj
    have U2 : U (H.su j) = (Y.R v).U (i+1) := by rw [H.suj j hi']; rfl
    exact ⟨j, rfl, hi', (H.cell3 (j := j) hi').2 p0 i1 (by rw [U2]; exact i2), fun q => absurd ((H.cell3 (j := j) hi').1.1 q) c0⟩
end Ok
end Sys
end Crumple
