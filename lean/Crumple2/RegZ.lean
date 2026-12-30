import Crumple2.OutC
import Crumple2.BendL
/-! # The surface of unit width of every star -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
/-- a flat cascade, used as a dummy value -/
def fl0 (P : L5) : L5 := pl P.a P.b
lemma NN0 (P Q : L5) : NN (0^2) 0 (fl0 P) (fl0 Q) = 0 := by unfold NN fl0 pl; ring
def flC {b ν : ℝ} (S : Cas b ν) : Cas 0 0 where
  V := fun v => fl0 (S.V v)
  xC := S.xC
  xP := S.xP
  xA := S.xA
  xA' := S.xA'
  xB := S.xB
  xB' := S.xB'
  xF := S.xF
  xF' := S.xF'
  wF := S.wF
  wE := S.wE
  o1 := S.o1
  o2 := S.o2
  o3 := S.o3
  o4 := S.o4
  o5 := S.o5
  o6 := S.o6
  wC := S.wC
  wP := S.wP
  wA := S.wA
  wP' := S.wP'
  wc2 := S.wc2
  wa2 := S.wa2
  aC := S.aC
  aP := S.aP
  aA := S.aA
  aA' := S.aA'
  aB := S.aB
  aB' := S.aB'
  wA' := S.wA'
  wB' := S.wB'
  bA := S.bA
  bA' := S.bA'
  bB := S.bB
  bB' := S.bB'
  hE := fun j => by show fl0 _ = _; rw [S.hE]; rfl
  hF := fun j => by show fl0 _ = _; rw [S.hF]; rfl
  hP := fun j => by obtain ⟨y, h, r⟩ := S.hP j; exact ⟨y, by show fl0 _ = _; rw [h]; rfl, r⟩
  tE := S.tE
  t1 := S.t1
  t2 := S.t2
  t2a := S.t2a
  t2b := S.t2b
  t3 := S.t3
  t3' := S.t3'
  t4 := S.t4
  t6 := S.t6
  t3a := S.t3a
  t6a := S.t6a
  t5 := S.t5
  CA := fun _ => NN0 _ _
  CA' := fun _ => NN0 _ _
  c2C := fun _ => NN0 _ _
  c2A := fun _ => NN0 _ _
  c2a2 := fun _ => NN0 _ _
  a2A := fun _ => NN0 _ _
  a2B := fun _ => NN0 _ _
  CC' := NN0 _ _
  A''A' := NN0 _ _
  CnA := fun _ => NN0 _ _
  CnC := fun _ => NN0 _ _
  PC := fun _ => NN0 _ _
  PnC := fun _ => NN0 _ _
  PP' := NN0 _ _
  P'C1 := NN0 _ _
  P'C0 := NN0 _ _
  AB0 := fun _ _ => NN0 _ _
  AB1 := fun _ _ => NN0 _ _
  AB'0 := fun _ _ => NN0 _ _
  AB'1 := fun _ _ => NN0 _ _
  A'B'0 := fun _ _ => NN0 _ _
  A'B'1 := fun _ _ => NN0 _ _
  BB' := fun _ _ => NN0 _ _
  AA' := fun _ _ => NN0 _ _
  A'B := fun _ _ => NN0 _ _
  B'B := fun _ _ => NN0 _ _
  A'A1 := fun _ _ => NN0 _ _
  A'A0 := fun _ _ => NN0 _ _
  B'A1 := fun _ _ => NN0 _ _
  B'A0 := fun _ _ => NN0 _ _
lemma sum_of {c θ : ℝ} {K : E2 → E3} {Λ : Set E2} {N : Net c θ K Λ} {e l ρ : ℝ} (h : ∑' w, ENNReal.ofReal ((N.A w).t ^ (4 - e) * N.l' w) ≤ ENNReal.ofReal (c⁻¹ * l)) (l0 : 0 ≤ l) (ic : 0 ≤ c⁻¹) :
    ∑' w, {w | ∃ x ∈ box l ρ, 1/4 ≤ N.b w x}.indicator (fun w => ENNReal.ofReal ((N.A w).t ^ (4 - e) * N.l' w)) w ≤ ENNReal.ofReal (c⁻¹ * l * (1 + ρ^2)) := by
  refine (ENNReal.tsum_le_tsum fun w => Set.indicator_le_self _ _ w).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  have : 0 ≤ c⁻¹ * l * ρ^2 := by positivity
  linarith
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
def cc1 (c₀ B lam : ℝ) : ℝ := min (cU c₀ B lam) (Cg B c₀)⁻¹
/-- one constant for the whole net -/
def cc2 (M : ℕ) (c₀ c B lam : ℝ) : ℝ := min (min 1 (cU c₀ B lam))
  (1 + Cg B c₀ + 8*B^2 + |Cs M c B lam| + |Su.CK c B (cc1 c₀ B lam) c₀| + |Su.CR c c₀ B (cc1 c₀ B lam)| * Cg B c₀)⁻¹
lemma Cg1 (B2 : 2 ≤ B) : 1 ≤ Cg B c₀ := by
  unfold Cg; have : (1:ℝ) ≤ 2^(N0 c₀ + 10) := one_le_pow₀ (by norm_num)
  nlinarith
lemma cc1_ok (B2 : 2 ≤ B) (l0 : 0 < lam) (hc : 0 < c₀) : 0 < cc1 c₀ B lam ∧ cc1 c₀ B lam ≤ cU c₀ B lam ∧ Cg B c₀ ≤ (cc1 c₀ B lam)⁻¹ := by
  have g := Cg1 (c₀ := c₀) B2
  have p : 0 < cc1 c₀ B lam := lt_min (cU_pos (by linarith) l0 hc) (by positivity)
  exact ⟨p, min_le_left _ _, (le_inv_comm₀ p (by linarith)).1 (min_le_right _ _)⟩
lemma cc2_ok (B2 : 2 ≤ B) (l0 : 0 < lam) (hc : 0 < c₀) : 0 < cc2 M c₀ c B lam ∧ cc2 M c₀ c B lam ≤ 1 ∧ cc2 M c₀ c B lam ≤ cU c₀ B lam ∧
    1 + Cg B c₀ + 8*B^2 + |Cs M c B lam| + |Su.CK c B (cc1 c₀ B lam) c₀| + |Su.CR c c₀ B (cc1 c₀ B lam)| * Cg B c₀ ≤ (cc2 M c₀ c B lam)⁻¹ := by
  have g := Cg1 (c₀ := c₀) B2
  have q : 0 < 1 + Cg B c₀ + 8*B^2 + |Cs M c B lam| + |Su.CK c B (cc1 c₀ B lam) c₀| + |Su.CR c c₀ B (cc1 c₀ B lam)| * Cg B c₀ := by positivity
  have p : 0 < cc2 M c₀ c B lam := lt_min (lt_min one_pos (cU_pos (by linarith) l0 hc)) (inv_pos.2 q)
  exact ⟨p, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (le_inv_comm₀ p q).1 (min_le_right _ _)⟩
namespace Su
variable {H : Y.Ok M c₀ c B lam θ l hS} {S0 : ∀ v, Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2)} (U : Su H K A F E S0)
/-- two nets of the same surface have comparable scales -/
lemma cmp2 {cc cc' : ℝ} (h0 : 0 < cc) (h1 : cc ≤ cU c₀ B lam) (h2 : Cg B c₀ ≤ cc⁻¹) (h0' : 0 < cc') (h1' : cc' ≤ cU c₀ B lam) (h2' : Cg B c₀ ≤ cc'⁻¹)
    (w : Nd (ES H E)) {x : E2} (h : 0 < (U.N h0 h1 h2).b w x) : 0 < (U.N h0' h1' h2').b w x ∧ ((U.N h0 h1 h2).A w).t ≤ Cg B c₀ * ((U.N h0' h1' h2').A w).t := by
  obtain ⟨a, b, f, t, r⟩ := U.sup h0 h1 h2 h
  constructor
  · obtain ⟨α, β, γ, i, j, k, s, e, -⟩ := r
    have e1 := U.hat h0 h1 h2 w t i j k s e
    have e2 := U.hat h0' h1' h2' w t i j k s e
    by_contra q; push Not at q
    rw [max_eq_left q, ← e1, max_eq_right h.le] at e2; linarith
  · rw [U.N_t h0 h1 h2 w, U.N_t h0' h1' h2' w]
    obtain ⟨g1, g2⟩ := (U.D h0 h1 w).ki.bg
    have := Ok.grow0 H U.hc U.hL U.h U.s t r t r g1 g2 (U.D h0' h1' w).ki.bg.1 (U.t0 h0' h1' h2' w)
    rwa [sub_self, norm_zero, add_zero] at this
theorem reg {e : ℝ} (e2 : e ≤ 2) (h0 : 0 < cc2 M c₀ c B lam) (h1 : cc2 M c₀ c B lam ≤ cU c₀ B lam) (h2 : Cg B c₀ ≤ (cc2 M c₀ c B lam)⁻¹) : (U.N h0 h1 h2).Reg e l := by
  have B2 := H.B2
  obtain ⟨a0, a1, a2⟩ := cc1_ok (c₀ := c₀) B2 H.lam0 U.hc
  obtain ⟨-, -, -, big⟩ := cc2_ok (M := M) (c := c) B2 H.lam0 U.hc
  have g := Cg1 (c₀ := c₀) B2
  have p1 := abs_nonneg (Cs M c B lam); have p2 := abs_nonneg (Su.CK c B (cc1 c₀ B lam) c₀)
  have p3 : 0 ≤ |Su.CR c c₀ B (cc1 c₀ B lam)| * Cg B c₀ := by positivity
  have p4 : 0 ≤ B^2 := by positivity
  have t0 := hS.val.θ0
  refine ⟨t0, fun w => (U.r_t h0 h1 h2 w).trans (by linarith), U.r_θ h0 h1 h2 (by linarith), U.r_kind h0 h1 h2, U.r_Kw a0 a1 a2, ?_, Lam_closed, Lam_null,
    U.r_fin h0 h1 h2, U.r_acc h0 h1 h2, U.r_acc1 h0 h1 h2 (by linarith), U.r_grow h0 h1 h2, ?_, U.r_smooth h0 h1 h2 (by linarith), fun ρ => sum_of (U.r_sum h0 h1 h2 (by linarith [le_abs_self (Cs M c B lam)]) e2) hS.val.l0.le (inv_pos.2 h0).le⟩
  · filter_upwards [U.r_Kg a0 a1 a2] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (Su.CK c B (cc1 c₀ B lam) c₀)]) t0.le)
  · obtain ⟨sz, s0, s1, s2⟩ := U.r_grad a0 a1 a2
    have g0 : 0 < Cg B c₀ := by linarith
    refine ⟨fun x => sz x / Cg B c₀, fun x => div_nonneg (s0 x) g0.le, fun x hx => ?_, ?_⟩
    · obtain ⟨w, w1, w2⟩ := s1 x ((div_pos_iff_of_pos_right g0).1 hx)
      obtain ⟨q1, q2⟩ := U.cmp2 a0 a1 a2 h0 h1 h2 w w1
      exact ⟨w, q1, (div_le_iff₀' g0).2 (w2.trans q2)⟩
    · filter_upwards [s2] with x hx
      filter_upwards [hx] with t ht
      refine ht.trans ?_
      have n0 := norm_nonneg (t - x)
      have k : ‖t-x‖ + sz x + sz t ≤ Cg B c₀ * (‖t-x‖ + sz x/Cg B c₀ + sz t/Cg B c₀) := by
        rw [mul_add, mul_add, mul_div_cancel₀ _ g0.ne', mul_div_cancel₀ _ g0.ne']; nlinarith
      have z : 0 ≤ ‖t-x‖ + sz x/Cg B c₀ + sz t/Cg B c₀ := by have := s0 x; have := s0 t; positivity
      calc _ ≤ |Su.CR c c₀ B (cc1 c₀ B lam)| * θ * (Cg B c₀ * (‖t-x‖ + sz x/Cg B c₀ + sz t/Cg B c₀)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) t0.le) k (by have := s0 x; have := s0 t; positivity) (by positivity)
        _ = (|Su.CR c c₀ B (cc1 c₀ B lam)| * Cg B c₀) * θ * (‖t-x‖ + sz x/Cg B c₀ + sz t/Cg B c₀) := by ring
        _ ≤ _ := by gcongr; linarith
end Su
end Sys
open Sys in
/-- the surface exists for one large bend parameter and all exponents -/
theorem surf_ex : ∃ M : ℕ, 23 ≤ M ∧ ∀ e ≤ (2:ℝ), Surf M e := by
  obtain ⟨c₀, hc, -, β, β0, hbd⟩ := bd_exists'
  obtain ⟨M, hM⟩ := exists_nat_ge (max 23 (π/(8*β)))
  have M1 : 23 ≤ M := by have := (le_max_left _ _).trans hM; exact_mod_cast this
  have M0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hβ : π/(8*M) ≤ β := by
    have := (le_max_right _ _).trans hM
    rw [div_le_iff₀ (by positivity)] at this ⊢; linarith
  refine ⟨M, M1, fun e e2 c c0 R0 => ?_⟩
  obtain ⟨B, hB⟩ := sys_ex M1 hβ hbd c0
  by_cases B2 : 2 ≤ B
  swap
  · refine ⟨R0, le_rfl, 1, one_pos, le_rfl, fun θ l S hS => ?_⟩
    obtain ⟨Y, H⟩ := hB B le_rfl θ l S hS
    exact absurd H.B2 B2
  have B0 : 0 < B := by linarith
  obtain ⟨lam, lB, big, hlc⟩ : ∃ lam, B ≤ lam ∧ Big B lam ∧ 4*B^2 < c^3*lam := by
    obtain ⟨N, hN, N0⟩ : ∃ N, B^8000 = N ∧ 0 ≤ N := ⟨_, rfl, pow_nonneg B0.le _⟩
    have q : 0 ≤ 5*B^2/c^3 := by positivity
    refine ⟨B + N + 5*B^2/c^3, by linarith, ⟨hN.le.trans (by linarith)⟩, ?_⟩
    have a : 5*B^2/c^3 ≤ B + N + 5*B^2/c^3 := by linarith
    rw [div_le_iff₀ (by positivity)] at a
    have b2 : 0 < B^2 := by positivity
    clear hN; nlinarith
  have l0 : 0 < lam := by linarith
  obtain ⟨a0, a3, a1, a2⟩ := cc2_ok (M := M) (c := c) B2 l0 hc
  have g : Cg B c₀ ≤ (cc2 M c₀ c B lam)⁻¹ := by
    have : 0 ≤ |Su.CR c c₀ B (cc1 c₀ B lam)| * Cg B c₀ := by have := Cg1 (c₀ := c₀) B2; positivity
    linarith [abs_nonneg (Cs M c B lam), abs_nonneg (Su.CK c B (cc1 c₀ B lam) c₀), sq_nonneg B]
  refine ⟨max R0 (2*(|Rb B lam| + |Ro B lam c|)), le_max_left _ _, _, a0, a3, fun θ l S hS => ?_⟩
  obtain ⟨Y, H⟩ := hB lam lB θ l S hS
  obtain ⟨K, A, F, Q⟩ := H.glu big
  obtain ⟨E, h⟩ := H.edges
  have s : ∀ v, ∃ S0 : Cas (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2), S.real v → Sv Y M c₀ E v S0 := fun v => by
    by_cases r : S.real v
    · obtain ⟨S0, q⟩ := h.ex v r; exact ⟨S0, fun _ => q⟩
    · have f := (H.flat v r).1
      obtain ⟨S1, -⟩ := hbd β 1 β0 le_rfl le_rfl
      have e : ∀ p q : ℝ, p = 0 → q = 0 → Nonempty (Cas p q) := fun p q hp hq => by subst hp hq; exact ⟨flC S1⟩
      obtain ⟨S0⟩ := e (Y.φ v/(8*M)) ((Y.φ v/(8*M))^2/Y.k v^2) (by rw [f, zero_div]) (by rw [f]; simp)
      exact ⟨S0, fun q => absurd q r⟩
  choose S0 s using s
  have U : Su H K A F E S0 := ⟨hc, c0, big, Q, h, s⟩
  have hR : |Rb B lam| + |Ro B lam c| ≤ max R0 (2*(|Rb B lam| + |Ro B lam c|))/2 := by linarith [le_max_right R0 (2*(|Rb B lam| + |Ro B lam c|))]
  have r1 := le_abs_self (Rb B lam); have r2 := le_abs_self (Ro B lam c); have r3 := abs_nonneg (Rb B lam); have r4 := abs_nonneg (Ro B lam c)
  exact ⟨K, _, U.N a0 a1 g, U.reg e2 a0 a1 g, out H big Q c0 hlc (by linarith), fun x hx w => U.hat_b a0 a1 g (fun q => hx (box_mono hS.val.l0.le (by linarith) q)) w⟩
end Crumple
