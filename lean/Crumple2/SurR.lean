import Crumple2.SurW
/-! # The net of the surface -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
namespace Su
variable {H : Y.Ok M c₀ c B lam θ l hS} {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} (U : Su H K A F E S0) {cc : ℝ}
/-- the data of the vertices -/
def D (U : Su H K A F E S0) (h0 : 0 < cc) (h1 : cc ≤ cU c₀ B lam) (w : Nd (ES H E)) : Dt H K E S0 cc (w : E2) :=
  ((H.dt U.hc U.hL U.Q U.h U.s w w.2).some.mono h0 h1).some
variable (h0 : 0 < cc) (h1 : cc ≤ cU c₀ B lam) (h2 : Cg B c₀ ≤ cc⁻¹)
lemma mid_ {x y z : E2} : Rp x y z (Finsupp.single x (1/2) + Finsupp.single y (1/2)) ((1/2:ℝ) • x + (1/2:ℝ) • y) :=
  ⟨1/2, 1/2, 0, by norm_num, by norm_num, le_rfl, by norm_num, by simp, by simp [bc3]⟩
include h2 in
lemma ra (x y : Nd (ES H E)) (e : ES H E x y) : (U.D h0 h1 x).t ≤ cc⁻¹ * (U.D h0 h1 y).t := by
  obtain ⟨v, -, hv⟩ := (U.D h0 h1 x).V.e2 _ e
  obtain ⟨u, -, hu⟩ := (U.D h0 h1 y).V.e2 _ (ES_sym U.h.o e)
  have t1 := (U.D h0 h1 x).V.X.tri v; have t2 := (U.D h0 h1 y).V.X.tri u
  change ST H _ ((U.D h0 h1 x).V.X.q v) _ at t1; change ST H _ ((U.D h0 h1 y).V.X.q u) _ at t2
  rw [hv] at t1; rw [hu] at t2
  have p0 : 0 < (U.D h0 h1 y).t := by rw [← (U.D h0 h1 y).V.ht]; exact (U.D h0 h1 y).V.X.A.t0
  obtain ⟨g1, g2⟩ := (U.D h0 h1 x).ki.bg
  have := Ok.grow0 H U.hc U.hL U.h U.s t1 mid_ t2 mid_ g1 g2 (U.D h0 h1 y).ki.bg.1 p0
  rw [show ((1/2:ℝ) • (x:E2) + (1/2:ℝ) • (y:E2)) - ((1/2:ℝ) • (y:E2) + (1/2:ℝ) • (x:E2)) = 0 by module, norm_zero, add_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_right h2 p0.le)
/-- the net -/
def N : Net cc θ K (Lam Y M) :=
  netE (θ := θ) (H.ST_tge U.hL U.Q) (Lam Y M) (fun w => (U.D h0 h1 w).V) (cd_countable (W := {x | ∃ y, ES H E x y}) H (U.D h0 h1)) (fun _ _ e => ES_sym U.h.o e) (U.ra h0 h1 h2)
lemma N_t (w : Nd (ES H E)) : ((U.N h0 h1 h2).A w).t = (U.D h0 h1 w).t := (U.D h0 h1 w).V.ht
lemma N_l (w : Nd (ES H E)) : (U.N h0 h1 h2).l' w = (U.D h0 h1 w).l' := (U.D h0 h1 w).V.hl
lemma N_θ (w : Nd (ES H E)) : (U.N h0 h1 h2).θ' w = (U.D h0 h1 w).θ' := (U.D h0 h1 w).V.hθ
include h2 in
lemma t0 (w : Nd (ES H E)) : 0 < (U.D h0 h1 w).t := by rw [← N_t U h0 h1 h2]; exact ((U.N h0 h1 h2).A w).t0
/-- support of a hat -/
lemma sup {w : Nd (ES H E)} {x : E2} (h : 0 < (U.N h0 h1 h2).b w x) : ∃ a b f, ST H w a b ∧ Rp (w:E2) a b f x :=
  (U.D h0 h1 w).V.X.sup (H.ST_tge U.hL U.Q) (U.D h0 h1 w).V.cb.val (by
    have : 0 < 1 - (U.D h0 h1 w).V.cb.val.gau ((U.D h0 h1 w).V.X.A.z x) := h
    linarith)
/-- hats are coordinates -/
lemma hat (w : Nd (ES H E)) {x y z p : E2} (tr : ST H x y z) {α β γ : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (c0 : 0 ≤ γ) (s : α + β + γ = 1) (e : p = α • x + β • y + γ • z) :
    max 0 ((U.N h0 h1 h2).b w p) = bc3 x y z α β γ w := (U.D h0 h1 w).V.X.hat (H.ST_tge U.hL U.Q) _ tr a b c0 s e
omit U in
lemma kiθ {x : E2} {t θ' l' : ℝ} {DD : E2 →L[ℝ] E3} (k : Ki H E S0 DD x t θ' l') : θ' ≤ 2*B^2 * θ * t := by
  have B2 := H.B2; have θ0 := hS.val.θ0
  have bb : ∀ v, Y.b v ≤ B*θ := H.bθ2
  have B1 : B ≤ B^2 := by nlinarith
  have B1' : B*θ ≤ B^2*θ := mul_le_mul_of_nonneg_right B1 θ0.le
  cases k
  case O => nlinarith
  case G j => have := bb j.1; nlinarith
  case H j _ _ => 
    have := bb j.1; have := (H.fr j.1).t0
    calc _ ≤ B*θ*1 := by linarith
      _ ≤ B*θ*(B*(Y.A j.1).t) := by gcongr
      _ = _ := by ring
  case B v r k w rv e hx n d =>
    have := bb v; have := (H.fr v).t0
    have q : 0 < ((2:ℝ)^r)⁻¹ := by positivity
    have : Y.b v ≤ 2*B^2*θ*(Y.A v).t := by
      calc _ ≤ B*θ*1 := by linarith
        _ ≤ B*θ*(B*(Y.A v).t) := by gcongr
        _ = B^2*θ*(Y.A v).t := by ring
        _ ≤ _ := by have : 0 < B^2*θ*(Y.A v).t := mul_pos (by positivity) (Y.A v).t0
                    linarith
    rw [div_eq_mul_inv]; calc _ ≤ 2*B^2*θ*(Y.A v).t*(2^r)⁻¹ := mul_le_mul_of_nonneg_right this q.le
      _ = _ := by ring
omit U in
lemma kitl {x : E2} {t θ' l' : ℝ} {DD : E2 →L[ℝ] E3} (k : Ki H E S0 DD x t θ' l') : t * l' ≤ l + B*(B*(lam*l)) := by
  have B0 := H.B0; have lam0 := H.lam0; have l0 := hS.val.l0
  have K0 : ∀ v, Y.k v ≤ B*(B*(lam*l)) := fun v => (H.kl2 v).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) H.B1) B0.le)
  have K1 : ∀ v, 0 < Y.k v := fun v => by linarith [H.kp v]
  have T0 := fun v => (Y.A v).t0; have T1 := fun v => (H.fr v).t1
  have P : 0 < B*(B*(lam*l)) := by positivity
  cases k
  case O => linarith
  case G j => linarith [K0 j.1]
  case H j _ _ => nlinarith [K0 j.1, K1 j.1, T0 j.1, T1 j.1]
  case B v r k w rv e hx n d =>
    have e : (Y.A v).t*(2^r)⁻¹*((5/3)^r*Y.k v) = (Y.A v).t * ((5/6)^r * Y.k v) := by
      rw [show (5/6:ℝ) = 2⁻¹*(5/3) by norm_num, mul_pow, inv_pow]; ring
    rw [e]
    have a : (5/6:ℝ)^r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have b : (0:ℝ) < (5/6)^r := by positivity
    have q : (5/6:ℝ)^r * Y.k v ≤ Y.k v := mul_le_of_le_one_left (K1 v).le a
    have q0 : 0 < (5/6:ℝ)^r * Y.k v := mul_pos b (K1 v)
    nlinarith [K0 v, T0 v, T1 v]
lemma r_t (w : (U.N h0 h1 h2).W) : ((U.N h0 h1 h2).A w).t ≤ 1 := (N_t U h0 h1 h2 w).le.trans (U.D h0 h1 w).ki.bg.2
lemma r_θ (h3 : 2*B^2 ≤ cc⁻¹) (w : (U.N h0 h1 h2).W) : (U.N h0 h1 h2).θ' w ≤ cc⁻¹ * θ * ((U.N h0 h1 h2).A w).t := by
  rw [N_t U h0 h1 h2 w, N_θ U h0 h1 h2 w]
  exact (kiθ (U.D h0 h1 w).ki).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hS.val.θ0.le) (t0 U h0 h1 h2 w).le)
lemma r_grow (w u : (U.N h0 h1 h2).W) (x y : E2) (hw : 0 < (U.N h0 h1 h2).b w x) (hu : 0 < (U.N h0 h1 h2).b u y) :
    ((U.N h0 h1 h2).A w).t ≤ cc⁻¹ * (((U.N h0 h1 h2).A u).t + ‖x - y‖) := by
  rw [N_t U h0 h1 h2 w, N_t U h0 h1 h2 u]
  obtain ⟨a, b, f, t, r⟩ := U.sup h0 h1 h2 hw; obtain ⟨a', b', f', t', r'⟩ := U.sup h0 h1 h2 hu
  have p0 := t0 U h0 h1 h2 u
  obtain ⟨g1, g2⟩ := (U.D h0 h1 w).ki.bg
  exact (Ok.grow0 H U.hc U.hL U.h U.s t r t' r' g1 g2 (U.D h0 h1 u).ki.bg.1 p0).trans (mul_le_mul_of_nonneg_right h2 (by positivity))
lemma tl_le (w : Nd (ES H E)) : (U.D h0 h1 w).t * (U.D h0 h1 w).l' ≤ l + B*(B*(lam*l)) := kitl (U.D h0 h1 w).ki
lemma r_acc (x : E2) (hx : x ∈ Lam Y M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y w, 0 < (U.N h0 h1 h2).b w y → ((U.N h0 h1 h2).A w).t * (U.N h0 h1 h2).l' w ≤ C * ‖x - y‖ := by
  have B0 := H.B0; have lam0 := H.lam0; have l0 := hS.val.l0
  refine ⟨(l + B*(B*(lam*l)))*B + 4, by positivity, fun y w hw => ?_⟩
  obtain ⟨a, b, f, t, r⟩ := U.sup h0 h1 h2 hw
  obtain ⟨v, rv, x0, x1⟩ := hx
  rw [N_t U h0 h1 h2 w, N_l U h0 h1 h2 w]
  have n0 := norm_nonneg (x-y)
  rcases U.acc_ rv x0 x1 t r (U.D h0 h1 w).ki with k | ⟨-, k⟩
  · refine (tl_le U h0 h1 w).trans ?_
    have P : 0 < l + B*(B*(lam*l)) := by positivity
    calc _ ≤ (l + B*(B*(lam*l)))*(B*‖x-y‖) := le_mul_of_one_le_right P.le k
      _ ≤ _ := by linarith
  · refine k.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) n0)
lemma r_acc1 (h3 : 2*B^2 ≤ cc⁻¹) (x : E2) (hx : x ∈ Lam Y M) (y : E2) (w) (hw : 0 < (U.N h0 h1 h2).b w y) : ((U.N h0 h1 h2).A w).t ≤ cc⁻¹ * ‖x - y‖ := by
  have B2 := H.B2
  obtain ⟨a, b, f, t, r⟩ := U.sup h0 h1 h2 hw
  obtain ⟨v, rv, x0, x1⟩ := hx
  have n0 := norm_nonneg (x-y)
  have q : ((U.N h0 h1 h2).A w).t ≤ 2*B^2 * ‖x-y‖ := by
    rcases U.acc_ rv x0 x1 t r (U.D h0 h1 w).ki with k | ⟨k, -⟩
    · refine (r_t U h0 h1 h2 w).trans (k.trans (mul_le_mul_of_nonneg_right (by nlinarith) n0))
    · rw [N_t U h0 h1 h2 w]; exact k.trans (mul_le_mul_of_nonneg_right (by nlinarith) n0)
  exact q.trans (mul_le_mul_of_nonneg_right h3 n0)
lemma r_fin (x : E2) (hx : x ∉ Lam Y M) : ∃ I : Finset (U.N h0 h1 h2).W, ∀ᶠ y in 𝓝 x, ∀ w, 0 < (U.N h0 h1 h2).b w y → w ∈ I := by
  obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 (Lam_closed (Y := Y) (M := M)).isOpen_compl x hx
  obtain ⟨τ, τ0, hτ⟩ := U.near_ (δ := δ/2) (by positivity)
  refine ⟨(cd_fin (W := {x | ∃ y, ES H E x y}) H (U.D h0 h1) τ0).toFinset, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x (show 0 < δ/2 by positivity)] with y hy w hw
  refine (Set.Finite.mem_toFinset _).2 ?_; show τ ≤ (U.D h0 h1 w).t
  by_contra k; push Not at k
  obtain ⟨a, b, f, t, r⟩ := U.sup h0 h1 h2 hw
  obtain ⟨q, q1, q2⟩ := hτ t r (U.D h0 h1 w).ki.bg.1 k
  refine hδ ?_ q1
  rw [Metric.mem_ball, dist_comm] at hy; rw [Metric.mem_ball, dist_comm]
  rw [← dist_eq_norm] at q2
  linarith [dist_triangle x y q]
lemma r_sum (h4 : Cs M c B lam ≤ cc⁻¹) {e : ℝ} (e2 : e ≤ 2) : ∑' w, ENNReal.ofReal (((U.N h0 h1 h2).A w).t ^ (4 - e) * (U.N h0 h1 h2).l' w) ≤ ENNReal.ofReal (cc⁻¹ * l) := by
  have := cd_sum (W := {x | ∃ y, ES H E x y}) H (U.D h0 h1) U.c0 e2
  refine le_trans (le_of_eq ?_) (this.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h4 hS.val.l0.le)))
  exact tsum_congr fun w => by rw [N_t U h0 h1 h2 w, N_l U h0 h1 h2 w]
end Su
end Sys
end Crumple
