import Crumple2.RegR
/-! # Far away: the surface is the cone with its bends -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
lemma box_mono {l r r' : ℝ} (l0 : 0 ≤ l) (h : r ≤ r') : box l r ⊆ box l r' := fun x hx => ⟨hx.1.trans (mul_le_mul_of_nonneg_left h l0), hx.2.trans h⟩
lemma box_cvx {l r : ℝ} {x y z : E2} (hx : x ∈ box l r) (hy : y ∈ box l r) (hz : z ∈ box l r) {α β γ : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (c : 0 ≤ γ) (s : α + β + γ = 1) : α • x + β • y + γ • z ∈ box l r := by
  have k : ∀ {p q r t : ℝ}, |p| ≤ t → |q| ≤ t → |r| ≤ t → |α * p + β * q + γ * r| ≤ t := fun {p q r t} hp hq hr => by
    rw [abs_le] at *; exact cvx3 (a := -t) (b := t) ⟨hp.1, hp.2⟩ ⟨hq.1, hq.2⟩ ⟨hr.1, hr.2⟩ a b c s
  exact ⟨by simpa using k hx.1 hy.1 hz.1, by simpa using k hx.2 hy.2 hz.2⟩
lemma det2_g {A : Sim} (h : A.Or) (x y : E2) : det2 (A.g x) (A.g y) = det2 x y := by
  have e : ∀ a b : E2, det2 a b = ⟪b, rot a⟫_ℝ := fun a b => by rw [inner2]; simp [det2, rot, pt]; ring
  rw [e, e, ← h x, LinearIsometryEquiv.inner_map_map]
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
section
variable (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (Q : Glu H K A F)
include H
lemma inb (v : S.V) {x : E2} {p q : ℝ} (h0 : |((Y.A v).z x) 0| ≤ p * l) (h1 : |((Y.A v).z x) 1| ≤ q) : x ∈ box l (B^2*(p+q)) := by
  have B2 := H.B2; have B0 := H.B0; have l1 := H.rs.l1
  have l0 : 0 < l := by linarith
  have fr := H.fr v
  obtain ⟨p', p1, p2, hp⟩ := fr.dir
  have p0 : 0 < p' := by by_contra k; push Not at k; nlinarith
  have q0 : 0 ≤ q := (abs_nonneg _).trans h1
  have pp0 : 0 ≤ p := by by_contra k; push Not at k; have := (abs_nonneg _).trans h0; nlinarith
  set e := (Y.A v).g.symm (pt 1 0) with he
  have ne : ‖e‖ = 1 := by rw [he, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq]; simp [pt]
  have e0 : |e 0| ≤ 1 := by rw [← ne]; exact PiLp.norm_apply_le e 0
  have e1 : |e 1| * l ≤ B^2 := by
    have : ph l (Qs' S c v) = p' • e := by
      rw [he, ← map_smul, LinearIsometryEquiv.eq_symm_apply, hp]; ext i; fin_cases i <;> simp [pt]
    have := congrArg (fun x : E2 => x 1) this
    simp [ph, pt] at this
    have b := (H.rs.bd v).2.1
    rw [this, abs_mul, abs_of_pos p0] at b
    have := mul_le_mul_of_nonneg_right p1 (abs_nonneg (e 1))
    nlinarith
  have ro : (Y.A v).g.symm (pt 0 1) = rot e := by
    rw [LinearIsometryEquiv.symm_apply_eq, fr.or e, he, LinearIsometryEquiv.apply_symm_apply]; ext i; fin_cases i <;> simp [pt, rot]
  set a := ((Y.A v).z x) 0 with ha
  set b := ((Y.A v).z x) 1 with hb
  have ex : x = (Y.A v).t • (a • e + b • rot e) := by
    rw [← ro, he, ← map_smul, ← map_smul, ← map_add, ← map_smul]
    conv_lhs => rw [← (Y.A v).zinv_z x]
    unfold Sim.zinv; rw [fr.a, zero_add]; congr 2
    ext i; fin_cases i <;> simp [pt, ha, hb]
  have t0 := (Y.A v).t0; have t1 := fr.t1
  have sm : ∀ {u w : ℝ}, |u| ≤ w → |(Y.A v).t * u| ≤ w := fun {u w} h => by
    rw [abs_mul, abs_of_pos t0]; have := abs_nonneg u; nlinarith
  have x0 : x 0 = (Y.A v).t * (a * e 0 - b * e 1) := by rw [ex]; simp [rot, pt]; ring
  have x1 : x 1 = (Y.A v).t * (a * e 1 + b * e 0) := by rw [ex]; simp [rot, pt]; ring
  have B22 : 1 ≤ B^2 := by nlinarith
  have ae := abs_nonneg (e 1); have ae0 := abs_nonneg (e 0)
  constructor
  · rw [x0]; refine sm ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_mul]
    have i1 : |a| * |e 0| ≤ p * l := (mul_le_of_le_one_right (abs_nonneg _) e0).trans h0
    have i2 : |b| * |e 1| ≤ q * B^2 := mul_le_mul h1 (by nlinarith) ae q0
    have : p * l ≤ B^2 * (p*l) := le_mul_of_one_le_left (by positivity) B22
    have : q * B^2 ≤ l * (q * B^2) := le_mul_of_one_le_left (by positivity) l1
    nlinarith
  · rw [x1]; refine sm ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_mul]
    have i1 : |a| * |e 1| ≤ p * B^2 := by
      calc _ ≤ p * l * |e 1| := mul_le_mul_of_nonneg_right h0 ae
        _ = p * (|e 1| * l) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 pp0
    have i2 : |b| * |e 0| ≤ q := (mul_le_of_le_one_right (abs_nonneg _) e0).trans h1
    have : q ≤ B^2*q := le_mul_of_one_le_left q0 B22
    nlinarith
/-- size of the core -/
def Rb (B lam : ℝ) : ℝ := B^2*(3*B*lam + 2*B)
lemma klam (v : S.V) : Y.k v ≤ B*lam*l := by have := H.kl2 v; linarith
include hL in
lemma GHb (j : Y.J) : xG θ l j ∈ box l (Rb B lam) ∧ xH j ∈ box l (Rb B lam) ∧ (0:E2) ∈ box l (Rb B lam) := by
  have B2 := H.B2; have B0 := H.B0; have k0 := H.k0 j.1; have lam0 := H.lam0; have l1 := H.rs.l1
  have Ub := H.Ub j; have Db := H.Db j
  have kl := klam H j.1
  have a1 : (U j).a = 1/8 := (H.blk j.1).ok.Ua _ j.2.isLt
  have a2 : (D j).a = 1 := (H.blk j.1).ok.Da _ j.2.isLt
  obtain ⟨t1, t2⟩ := H.tb hL j
  have tt : |tq θ l j| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  refine ⟨inb H j.1 ?_ ?_, inb H j.1 ?_ ?_, ?_⟩
  · have : ((Y.A j.1).z (xG θ l j)) 0 = Y.k j.1*(1/8 + tq θ l j) := by
      show ((Y.A j.1).z ((Y.A j.1).zinv (ph (Y.k j.1) (cb 1 (U j) (tq θ l j) (D j))))) 0 = _
      rw [Sim.z_zinv]; simp [ph, pt, cb, a1, a2]
    rw [this, abs_mul, abs_of_pos k0]
    have : |1/8 + tq θ l j| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith
  · have : ((Y.A j.1).z (xG θ l j)) 1 = (U j).b + tq θ l j * (D j).b := by
      show ((Y.A j.1).z ((Y.A j.1).zinv (ph (Y.k j.1) (cb 1 (U j) (tq θ l j) (D j))))) 1 = _
      rw [Sim.z_zinv]; simp [ph, pt, cb]
    rw [this]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul]; have := mul_le_mul tt Db (abs_nonneg _) zero_le_one; linarith
  · rw [H.zH, abs_of_pos (by positivity)]; nlinarith
  · have : ((Y.A j.1).z (xH j)) 1 = (U j).b := by show ((Y.A j.1).z ((Y.A j.1).zinv (ph (Y.k j.1) (U j)))) 1 = _; rw [Sim.z_zinv]; rfl
    rw [this]; linarith
  · unfold Rb box; simp; constructor <;> positivity
include hL in
/-- inner cells -/
lemma inner_b {i : Y.J × Fin 4} (hi : i.2 ≠ 3) {x : E2} (hx : x ∈ CE H i) : x ∈ box l (Rb B lam) := by
  obtain ⟨j, i⟩ := i
  have L := H.lad hL
  obtain ⟨g, h, z⟩ := GHb H hL j; obtain ⟨g', h', -⟩ := GHb H hL (H.su j)
  fin_cases i
  · obtain ⟨α, β, γ, a, b, c, s, e⟩ := tri_rep (L.g1 j) (hx 1) (hx 2) (hx 0); rw [e]; exact box_cvx z g g' a b c s
  · obtain ⟨α, β, γ, a, b, c, s, e⟩ := tri_rep (L.g2 j) (hx 1) (hx 2) (hx 0); rw [e]; exact box_cvx g h h' a b c s
  · obtain ⟨α, β, γ, a, b, c, s, e⟩ := tri_rep (L.g3 j) (hx 1) (hx 2) (hx 0); rw [e]; exact box_cvx g h' g' a b c s
  · exact absurd rfl hi
/-- points of a strip near the hole -/
lemma strip_b {v : S.V} (rv : S.real v) {x : E2} {q : ℝ} (q0 : 0 ≤ q) (a : -(q*l) ≤ ((Y.A v).z x) 0) (b : ((Y.A v).z x) 0 ≤ Y.k v*(69/32)) (d : |((Y.A v).z x) 1| ≤ Prof.WW M (Y.φ v) + 2) : x ∈ box l (B^2*(3*B*lam + q + 2*B)) := by
  have B0 := H.B0; have lam0 := H.lam0; have l1 := H.rs.l1; have kl := klam H v; have k0 := H.k0 v
  have W : Prof.WW M (Y.φ v) + 2 ≤ B := by
    obtain ⟨n2, -, u⟩ := H.str rv
    have := (H.UB v (i := Y.n v - 1) (by omega)).2.1; simp only [Ob, pow_one, pow_zero, mul_one] at this
    rw [← u]; exact (le_abs_self _).trans this
  refine inb H v ?_ (d.trans (by linarith))
  rw [abs_le]
  have : 0 ≤ B*lam*l := by positivity
  have : 0 ≤ q*l := by positivity
  constructor <;> nlinarith
end
namespace Su
variable {H : Y.Ok M c₀ c B lam θ l hS} {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} (U : Su H K A F E S0) {cc : ℝ} (h0 : 0 < cc) (h1 : cc ≤ cU c₀ B lam) (h2 : Cg B c₀ ≤ cc⁻¹)
/-- hats vanish outside the core -/
theorem hat_b {x : E2} (hx : x ∉ box l (Rb B lam)) (w) : (U.N h0 h1 h2).b w x ≤ 0 := by
  by_contra k; push Not at k
  obtain ⟨a, b, f, t, r⟩ := U.sup h0 h1 h2 k
  rcases H.tri_c U.hL t r with ⟨j, i, -, m⟩ | ⟨v, t', -⟩
  · exact hx (inner_b H U.hL (Fin.castSucc_lt_last i).ne m)
  obtain ⟨j, e, hj, F'⟩ := H.loc_b t' r
  subst e
  have rv := rl H hj
  obtain ⟨n2, u0, u1⟩ := H.str rv
  have s := U.s _ rv
  have k0 := H.kp j.1
  have lo := fun {x y z} => (H.bs j.1).lo (x := x) (y := y) (z := z)
  have rot := fun {x y z} => (H.bs j.1).rot (x := x) (y := y) (z := z)
  have p1 := lo t'; have p2 := lo (rot t'); have p3 := lo (rot (rot t'))
  have t2 := t'; rw [s.hT] at t2
  have q1 := TS_u s.P U.hc t2; have q2 := TS_u s.P U.hc (TS_rot t2); have q3 := TS_u s.P U.hc (TS_rot (TS_rot t2))
  obtain ⟨α, β, γ, a, b, c, s, e, -⟩ := r
  have ez := fun i => congrArg (fun y : E2 => y i) ((congrArg (Y.A j.1).z e).trans (zcomb (Y.A j.1) s _ _ _))
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ez
  have c0 := cvx3 (a := Y.k j.1/8) (b := Y.k j.1*(69/32)) ⟨p1.1, q1⟩ ⟨p2.1, q2⟩ ⟨p3.1, q3⟩ a b c s
  have c1 := cvx3 (a := -Prof.WW M (Y.φ j.1) - 2) (b := Prof.WW M (Y.φ j.1) + 2) ⟨u0.symm.le.trans p1.2.1, p1.2.2.trans u1.le⟩ ⟨u0.symm.le.trans p2.2.1, p2.2.2.trans u1.le⟩ ⟨u0.symm.le.trans p3.2.1, p3.2.2.trans u1.le⟩ a b c s
  rw [← ez] at c0 c1
  have := strip_b H rv le_rfl (x := x) (by linarith [c0.1]) c0.2 (abs_le.2 ⟨by linarith [c1.1], c1.2⟩)
  rw [add_zero] at this; exact hx this
end Su
end Sys
end Crumple
