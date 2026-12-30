import Crumple2.Kas
/-! # Gluing: coherence by separating lines, surfaces from triangles, Lipschitz bound from a finite cover -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
open Crumple.Star

/-- barycentre and mass -/
def bm : (E2 →₀ ℝ) →ₗ[ℝ] E2 × ℝ := Finsupp.linearCombination ℝ fun n => (n, (1:ℝ))
lemma bm_bc3 (x y z : E2) (α β γ : ℝ) : bm (bc3 x y z α β γ) = (α • x + β • y + γ • z, α + β + γ) := by
  unfold bm bc3; simp [Finsupp.linearCombination_single, map_add]
lemma bc3_zero {x y z n : E2} {α β γ : ℝ} (h1 : x = n → α = 0) (h2 : y = n → β = 0) (h3 : z = n → γ = 0) : bc3 x y z α β γ n = 0 := by
  classical
  unfold bc3; rw [add_apply, add_apply, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with a b c c b c c <;> simp_all
lemma bc3_two {p q : E2} {f g : E2 →₀ ℝ} (hf : ∀ n, n ≠ p → n ≠ q → f n = 0) (hg : ∀ n, n ≠ p → n ≠ q → g n = 0) (h : bm f = bm g) : f = g := by
  classical
  have k : ∀ n, n ≠ p → n ≠ q → (f - g) n = 0 := fun n a b => by rw [sub_apply, hf n a b, hg n a b, sub_zero]
  have h' : bm (f - g) = 0 := by rw [map_sub, h, sub_self]
  rw [← sub_eq_zero]
  generalize f - g = d at k h'
  by_cases e : p = q
  · subst e
    have e1 : d = Finsupp.single p (d p) := by
      ext n; by_cases c : n = p
      · subst c; simp
      · rw [k n c c, Finsupp.single_eq_of_ne c]
    rw [e1] at h' ⊢
    unfold bm at h'; rw [Finsupp.linearCombination_single] at h'
    have := congrArg Prod.snd h'; simp at this; rw [this]; simp
  · have e1 : d = Finsupp.single p (d p) + Finsupp.single q (d q) := by
      ext n; rw [add_apply]
      by_cases c : n = p
      · subst c; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne e, add_zero]
      · by_cases c' : n = q
        · subst c'; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne c, zero_add]
        · rw [k n c c', Finsupp.single_eq_of_ne c, Finsupp.single_eq_of_ne c', add_zero]
    rw [e1] at h' ⊢
    unfold bm at h'; rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single] at h'
    have a := congrArg Prod.snd h'; have b := congrArg Prod.fst h'
    simp at a b
    have c : d q = - d p := by linarith
    rw [c, neg_smul, ← sub_eq_add_neg, ← smul_sub, smul_eq_zero] at b
    have : d p = 0 := b.resolve_right (sub_ne_zero.2 e)
    rw [c, this]; simp

/-- the set of vertices touching a line -/
def Tch (A : E2 → ℝ) (p q x : E2) : Prop := 0 ≤ A x ∧ (A x = 0 → x = p ∨ x = q)
/-- affine function -/
def AF (A : E2 → ℝ) : Prop := ∀ α β γ : ℝ, α + β + γ = 1 → ∀ x y z, A (α • x + β • y + γ • z) = α * A x + β * A y + γ * A z
lemma AF.neg {A : E2 → ℝ} (h : AF A) : AF (fun x => - A x) := fun α β γ s x y z => by simp only; rw [h α β γ s]; ring
/-- the standard affine functions -/
def cr (p q x : E2) : ℝ := det2 (q - p) (x - p)
lemma cr_af (p q : E2) : AF (cr p q) := fun α β γ s x y z => by
  obtain rfl : α = 1 - β - γ := by linarith
  simp [cr, det2]; ring
lemma cr_l (p q : E2) : cr p q p = 0 := by simp [cr, det2]
lemma cr_r (p q : E2) : cr p q q = 0 := by unfold cr det2; ring
lemma cr_cyc (p q r : E2) : cr p q r = cr q r p := by simp [cr, det2]; ring
lemma cr_sw (p q r : E2) : cr p q r = - cr q p r := by simp [cr, det2]; ring
lemma cd_af (i : Fin 2) (c : ℝ) : AF fun x => x i - c := fun α β γ s x y z => by
  obtain rfl : α = 1 - β - γ := by linarith
  simp; ring
/-- coherence of two triangles -/
def Coh (x y z x' y' z' : E2) : Prop := ∀ α β γ α' β' γ' : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
    0 ≤ α' → 0 ≤ β' → 0 ≤ γ' → α' + β' + γ' = 1 → α • x + β • y + γ • z = α' • x' + β' • y' + γ' • z' →
    bc3 x y z α β γ = bc3 x' y' z' α' β' γ'
lemma Coh.symm {x y z x' y' z' : E2} (h : Coh x y z x' y' z') : Coh x' y' z' x y z :=
  fun α β γ α' β' γ' a b c s a' b' c' s' e => (h _ _ _ _ _ _ a' b' c' s' a b c s e.symm).symm
/-- two triangles separated by a line -/
theorem sep {A : E2 → ℝ} (hA : AF A) (p q : E2) {x y z x' y' z' : E2} (h1 : Tch A p q x) (h2 : Tch A p q y) (h3 : Tch A p q z)
    (h1' : Tch (fun x => - A x) p q x') (h2' : Tch (fun x => - A x) p q y') (h3' : Tch (fun x => - A x) p q z') : Coh x y z x' y' z' := by
  intro α β γ α' β' γ' a b c s a' b' c' s' e
  have e1 := hA α β γ s x y z
  have e2 := hA α' β' γ' s' x' y' z'
  rw [e] at e1; rw [e1] at e2
  obtain ⟨g1, k1⟩ := h1; obtain ⟨g2, k2⟩ := h2; obtain ⟨g3, k3⟩ := h3
  obtain ⟨g1', k1'⟩ := h1'; obtain ⟨g2', k2'⟩ := h2'; obtain ⟨g3', k3'⟩ := h3'
  have m1 := mul_nonneg a g1; have m2 := mul_nonneg b g2; have m3 := mul_nonneg c g3
  have m1' := mul_nonneg a' g1'; have m2' := mul_nonneg b' g2'; have m3' := mul_nonneg c' g3'
  have z1 : α * A x = 0 := by linarith
  have z2 : β * A y = 0 := by linarith
  have z3 : γ * A z = 0 := by linarith
  have z1' : α' * -A x' = 0 := by linarith
  have z2' : β' * -A y' = 0 := by linarith
  have z3' : γ' * -A z' = 0 := by linarith
  have o : ∀ {B : E2 → ℝ} {w : E2} {r : ℝ}, r * B w = 0 → (B w = 0 → w = p ∨ w = q) → ∀ n, n ≠ p → n ≠ q → w = n → r = 0 := by
    rintro B w r h k n np nq rfl
    exact (mul_eq_zero.1 h).resolve_right fun h0 => (k h0).elim np nq
  refine bc3_two (p := p) (q := q) (fun n np nq => bc3_zero (o z1 k1 n np nq) (o z2 k2 n np nq) (o z3 k3 n np nq))
    (fun n np nq => bc3_zero (o (B := fun x => - A x) z1' k1' n np nq) (o (B := fun x => - A x) z2' k2' n np nq) (o (B := fun x => - A x) z3' k3' n np nq)) ?_
  rw [bm_bc3, bm_bc3, e, s, s']

/-- a triangle is coherent with itself -/
theorem coh_self {x y z : E2} (h : cr x y z ≠ 0) : Coh x y z x y z := by
  intro α β γ α' β' γ' a b c s a' b' c' s' e
  have k : ∀ p q, α * cr p q x + β * cr p q y + γ * cr p q z = α' * cr p q x + β' * cr p q y + γ' * cr p q z := fun p q => by
    rw [← cr_af p q α β γ s, ← cr_af p q α' β' γ' s', e]
  have k1 := k x y; have k2 := k y z
  rw [cr_l, cr_r] at k1 k2
  rw [← cr_cyc x y z] at k2
  have g1 : γ = γ' := mul_right_cancel₀ h (by linarith)
  have g2 : α = α' := mul_right_cancel₀ h (by linarith)
  have g3 : β = β' := by linarith
  rw [g1, g2, g3]

/-- a surface with given values at the vertices of a family of triangles -/
def Is3 (T : E2 → E2 → E2 → Prop) (x : E2) (r : E2 × E2 × E2 × ℝ × ℝ × ℝ) : Prop :=
  T r.1 r.2.1 r.2.2.1 ∧ 0 ≤ r.2.2.2.1 ∧ 0 ≤ r.2.2.2.2.1 ∧ 0 ≤ r.2.2.2.2.2 ∧ r.2.2.2.1 + r.2.2.2.2.1 + r.2.2.2.2.2 = 1 ∧
    x = r.2.2.2.1 • r.1 + r.2.2.2.2.1 • r.2.1 + r.2.2.2.2.2 • r.2.2.1
open Classical in
def mkK (T : E2 → E2 → E2 → Prop) (u K0 : E2 → E3) (x : E2) : E3 :=
  if h : ∃ r, Is3 T x r then h.choose.2.2.2.1 • u h.choose.1 + h.choose.2.2.2.2.1 • u h.choose.2.1 + h.choose.2.2.2.2.2 • u h.choose.2.2.1 else K0 x
lemma mkK_off {T : E2 → E2 → E2 → Prop} {u K0 : E2 → E3} {x : E2} (h : ¬ ∃ r, Is3 T x r) : mkK T u K0 x = K0 x := by
  unfold mkK; exact dite_eq_right h
lemma mkK_tri {T : E2 → E2 → E2 → Prop} (co : ∀ {x y z x' y' z'}, T x y z → T x' y' z' → Coh x y z x' y' z') {u K0 : E2 → E3} {x y z : E2} (t : T x y z)
    {α β γ : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (c : 0 ≤ γ) (s : α + β + γ = 1) : mkK T u K0 (α • x + β • y + γ • z) = α • u x + β • u y + γ • u z := by
  have h : ∃ r, Is3 T (α • x + β • y + γ • z) r := ⟨(x, y, z, α, β, γ), t, a, b, c, s, rfl⟩
  unfold mkK; rw [dite_eq_left h]
  obtain ⟨t', a', b', c', s', e⟩ := h.choose_spec
  have k := congrArg (Finsupp.linearCombination ℝ u) (co t t' _ _ _ _ _ _ a b c s a' b' c' s' e)
  unfold bc3 at k
  simpa [Finsupp.linearCombination_single, map_add] using k.symm
lemma mkK_v {T : E2 → E2 → E2 → Prop} (co : ∀ {x y z x' y' z'}, T x y z → T x' y' z' → Coh x y z x' y' z') {u K0 : E2 → E3} {x y z : E2} (t : T x y z) :
    mkK T u K0 x = u x ∧ mkK T u K0 y = u y ∧ mkK T u K0 z = u z := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using mkK_tri co (u := u) (K0 := K0) t zero_le_one le_rfl le_rfl (by norm_num)
  · simpa using mkK_tri co (u := u) (K0 := K0) t le_rfl zero_le_one le_rfl (by norm_num)
  · simpa using mkK_tri co (u := u) (K0 := K0) t le_rfl le_rfl zero_le_one (by norm_num)
theorem mkK_tge {T : E2 → E2 → E2 → Prop} (co : ∀ {x y z x' y' z'}, T x y z → T x' y' z' → Coh x y z x' y' z') {u K0 : E2 → E3}
    (ed : ∀ {x y z}, T x y z → ‖u x - u y‖ = ‖x - y‖ ∧ ‖u y - u z‖ = ‖y - z‖ ∧ ‖u z - u x‖ = ‖z - x‖) : TgE (mkK T u K0) T := by
  refine ⟨fun t α β γ a b c s => ?_, fun t t' => co t t', fun t => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := mkK_v co (u := u) (K0 := K0) t
    rw [mkK_tri co t a b c s, h1, h2, h3]
  · obtain ⟨h1, h2, h3⟩ := mkK_v co (u := u) (K0 := K0) t
    rw [h1, h2, h3]; exact ed t

/-- the surface is isometric on a triangle -/
lemma TgE.iso {K : E2 → E3} {T : E2 → E2 → E2 → Prop} (G : TgE K T) {x y z : E2} (t : T x y z) (nd : cr x y z ≠ 0) :
    ∃ L : E2 →ₗᵢ[ℝ] E3, ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 → K (α • x + β • y + γ • z) = K x + L (α • x + β • y + γ • z - x) := by
  obtain ⟨e1, e2, e3⟩ := G.ed t
  have g : Gram (y - x) (z - x) (K y - K x) (K z - K x) := ⟨nd, by rw [norm_sub_rev, ← e1, norm_sub_rev], e3.symm, by
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, e2]⟩
  refine ⟨g.L, fun α β γ a b c s => ?_⟩
  obtain rfl : α = 1 - β - γ := by linarith
  rw [G.aff t _ _ _ a b c s, show (1 - β - γ) • x + β • y + γ • z - x = β • (y - x) + γ • (z - x) by module, map_add, map_smul, map_smul, g.Lp, g.Lq]
  module

/-- Lipschitz bound from a finite closed cover -/
theorem lip_cover {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [Finite ι] {C : ι → Set E} (hc : ∀ i, IsClosed (C i))
    (cov : ∀ x, ∃ i, x ∈ C i) {K : E → F} (h : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ‖K x - K y‖ ≤ ‖x - y‖) (x y : E) : ‖K x - K y‖ ≤ ‖x - y‖ := by
  let γ : ℝ → E := fun t => x + t • (y - x)
  have γc : Continuous γ := by unfold γ; fun_prop
  have γd : ∀ s t, ‖γ s - γ t‖ = |s - t| * ‖x - y‖ := fun s t => by
    unfold γ; rw [show x + s • (y - x) - (x + t • (y - x)) = (s - t) • (y - x) by module, norm_smul, Real.norm_eq_abs, norm_sub_rev y x]
  have kc : Continuous K := by
    rw [continuous_iff_continuousAt]; intro z
    rw [Metric.continuousAt_iff]; intro ε ε0
    -- near `z` only the sets containing `z`
    have ev : ∀ᶠ w in 𝓝 z, ∀ i, w ∈ C i → z ∈ C i := by
      rw [Filter.eventually_all]; intro i
      by_cases c : z ∈ C i
      · exact Eventually.of_forall fun _ _ => c
      · filter_upwards [(hc i).isOpen_compl.mem_nhds c] with w hw hw' using absurd hw' hw
    obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
    refine ⟨min δ ε, lt_min δ0 ε0, fun {w} hw => ?_⟩
    obtain ⟨i, hi⟩ := cov w
    have := h i w hi z (hδ (hw.trans_le (min_le_left _ _)) i hi)
    rw [dist_eq_norm] at hw ⊢
    exact this.trans_lt (hw.trans_le (min_le_right _ _))
  let S : Set ℝ := {t | ‖K x - K (γ t)‖ ≤ t * ‖x - y‖}
  have Sc : IsClosed (S ∩ Icc 0 1) := (isClosed_le (by fun_prop) (by fun_prop)).inter isClosed_Icc
  have key : Icc (0:ℝ) 1 ⊆ S := by
    refine Sc.Icc_subset_of_forall_exists_gt ?_ ?_
    · show ‖K x - K (γ 0)‖ ≤ 0 * ‖x - y‖; simp [γ]
    · rintro t ⟨ht, t0, t1⟩ v hv
      have hv' : t < v := hv
      -- a set containing `γ t` and points to the right
      have : ∃ i, γ t ∈ C i ∧ ∃ᶠ s in 𝓝[>] t, γ s ∈ C i := by
        by_contra H; push Not at H
        have : ∀ᶠ s in 𝓝[>] t, ∀ i, γ s ∉ C i := by
          rw [Filter.eventually_all]; intro i
          by_cases c : γ t ∈ C i
          · have := H i c; exact Filter.not_frequently.1 (by simpa using this)
          · exact ((γc.continuousAt.eventually ((hc i).isOpen_compl.mem_nhds c)).filter_mono nhdsWithin_le_nhds)
        obtain ⟨s, hs⟩ := this.exists
        obtain ⟨i, hi⟩ := cov (γ s); exact hs i hi
      obtain ⟨i, hi, fr⟩ := this
      obtain ⟨s, hs, hs1⟩ := (fr.and_eventually (Ioc_mem_nhdsGT hv')).exists
      refine ⟨s, ?_, hs1⟩
      show ‖K x - K (γ s)‖ ≤ s * ‖x - y‖
      have a := h i _ hi _ hs
      rw [γd, abs_sub_comm, abs_of_pos (sub_pos.2 hs1.1)] at a
      have ht' : ‖K x - K (γ t)‖ ≤ t * ‖x - y‖ := ht
      have := norm_sub_le_norm_sub_add_norm_sub (K x) (K (γ t)) (K (γ s))
      linarith
  have := key (right_mem_Icc.2 zero_le_one)
  have e : γ 1 = y := by simp [γ]
  have t : ‖K x - K (γ 1)‖ ≤ 1 * ‖x - y‖ := this
  rwa [e, one_mul] at t
end Crumple
