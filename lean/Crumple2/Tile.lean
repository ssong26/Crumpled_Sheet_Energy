import Crumple2.Glue
/-! # Tilings of the plane from local data -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple

/-- closed cells which fit together near each point outside a countable set -/
structure Tile {ι : Type*} (D : ι → Set E2) (V : Set E2) : Prop where
  cl : ∀ i, IsClosed (D i)
  reg : ∀ i, D i ⊆ closure (interior (D i))
  lf : LocallyFinite D
  Vc : V.Countable
  loc : ∀ p ∉ V, ∃ J : ι → Finset ι, ∀ i, p ∈ D i → i ∈ J i ∧ (∀ j ∈ J i, p ∈ D j ∧ J j = J i) ∧ (⋃ j ∈ J i, D j) ∈ 𝓝 p ∧
    ∀ j ∈ J i, ∀ k ∈ J i, j ≠ k → Disjoint (interior (D j)) (interior (D k))
  one : ∃ x i, x ∈ interior (D i) ∧ ∀ j, x ∈ D j → j = i
namespace Tile
variable {ι : Type*} [Countable ι] {D : ι → Set E2} {V : Set E2} (h : Tile D V)
include h
/-- generic points -/
def _root_.Crumple.Gn (D : ι → Set E2) : Set E2 := ⋂ i, (frontier (D i))ᶜ
lemma gn : Dense (Gn D) := by
  refine dense_iInter_of_isOpen (fun i => isClosed_frontier.isOpen_compl) fun i => ?_
  rw [← interior_eq_empty_iff_dense_compl]; exact interior_frontier (h.cl i)
lemma gn_int {x : E2} (hx : x ∈ Gn D) {i : ι} (hi : x ∈ D i) : x ∈ interior (D i) := by
  by_contra c
  exact mem_iInter.1 hx i ((h.cl i).frontier_eq ▸ ⟨hi, c⟩)
/-- near a point there are only the cells through the point -/
lemma near (p : E2) : ∀ᶠ x in 𝓝 p, ∀ i, x ∈ D i → p ∈ D i := by
  have := h.lf.eventually_subset h.cl p
  filter_upwards [this] with x hx i hi using hx hi
lemma Vd : Dense Vᶜ := h.Vc.dense_compl ℝ
lemma uniq {p : E2} (hp : p ∉ V) : ∀ᶠ x in 𝓝 p, x ∈ Gn D → ∃! i, x ∈ D i := by
  let U : Set E2 := {p | ∀ᶠ x in 𝓝 p, x ∈ Gn D → ∃! i, x ∈ D i}
  have Uo : IsOpen U := isOpen_iff_eventually.2 fun p hp => eventually_eventually_nhds.2 hp
  have conn : IsPreconnected (Vᶜ) := (h.Vc.isPathConnected_compl_of_one_lt_rank (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)).isConnected.isPreconnected
  have key : ∀ q, q ∉ V → q ∈ closure U → q ∈ U := by
    intro q hq hc
    obtain ⟨J, hJ⟩ := h.loc q hq
    -- one group only
    have two : ∀ i k, q ∈ D i → q ∈ D k → J i = J k := by
      intro i k hi hk
      obtain ⟨-, a2, a3, -⟩ := hJ i hi
      obtain ⟨-, b2, b3, -⟩ := hJ k hk
      obtain ⟨u, hu, hU⟩ := mem_closure_iff_nhds.1 hc _ (interior_mem_nhds.2 (inter_mem a3 b3))
      obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := (h.gn.inter_open_nonempty _ (isOpen_interior.inter Uo) ⟨u, hu, hU⟩)
      obtain ⟨m, -, hm⟩ := (hx2 : ∀ᶠ x in 𝓝 x, x ∈ Gn D → ∃! i, x ∈ D i).self_of_nhds hx3
      obtain ⟨w1, w2⟩ := interior_subset hx1
      simp only [mem_iUnion] at w1 w2
      obtain ⟨j, j1, j2⟩ := w1; obtain ⟨j', j1', j2'⟩ := w2
      have := (hm j j2).trans (hm j' j2').symm; subst this
      exact (a2 j j1).2.symm.trans (b2 j j1').2
    have ex : ∃ i, q ∈ D i := by
      obtain ⟨u, hu, hU⟩ := mem_closure_iff_nhds.1 hc _ (interior_mem_nhds.2 (h.near q))
      obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := (h.gn.inter_open_nonempty _ (isOpen_interior.inter Uo) ⟨u, hu, hU⟩)
      obtain ⟨m, hm, -⟩ := (hx2 : ∀ᶠ x in 𝓝 x, x ∈ Gn D → ∃! i, x ∈ D i).self_of_nhds hx3
      have : ∀ i, x ∈ D i → q ∈ D i := interior_subset hx1
      exact ⟨m, this m hm⟩
    obtain ⟨i, hi⟩ := ex
    obtain ⟨-, a2, a3, a4⟩ := hJ i hi
    show ∀ᶠ x in 𝓝 q, x ∈ Gn D → ∃! i, x ∈ D i
    filter_upwards [a3, h.near q] with x w1 w2 w3
    simp only [mem_iUnion] at w1
    obtain ⟨j, j1, j2⟩ := w1
    refine ⟨j, j2, fun k hk => ?_⟩
    by_contra c
    have hk' : k ∈ J i := by rw [two i k hi (w2 k hk)]; exact (hJ k (w2 k hk)).1
    exact (disjoint_left.1 (a4 k hk' j j1 c)) (h.gn_int w3 hk) (h.gn_int w3 j2)
  obtain ⟨x0, i0, hi, hj⟩ := h.one
  have x0U : x0 ∈ U := by
    show ∀ᶠ x in 𝓝 x0, x ∈ Gn D → ∃! i, x ∈ D i
    filter_upwards [mem_interior_iff_mem_nhds.1 hi, h.near x0] with x w1 w2 _
    exact ⟨i0, w1, fun k hk => hj k (w2 k hk)⟩
  obtain ⟨y, y1, y2⟩ := h.Vd.inter_open_nonempty U Uo ⟨x0, x0U⟩
  exact conn.subset_of_closure_inter_subset Uo ⟨y, y2, y1⟩ (fun q ⟨a, b⟩ => key q b a) hp
/-- the cells cover the plane -/
theorem cov (x : E2) : ∃ i, x ∈ D i := by
  have c : IsClosed (⋃ i, D i) := h.lf.isClosed_iUnion h.cl
  have : (Vᶜ) ⊆ ⋃ i, D i := fun p hp => by
    by_contra k
    have := (c.isOpen_compl.mem_nhds k)
    obtain ⟨U, U1, U2, U3⟩ := mem_nhds_iff.1 (inter_mem this (h.uniq hp))
    obtain ⟨y, y1, y2⟩ := h.gn.inter_open_nonempty U U2 ⟨p, U3⟩
    obtain ⟨i, hi, -⟩ := (U1 y1).2 y2
    exact (U1 y1).1 (mem_iUnion.2 ⟨i, hi⟩)
  have := c.closure_subset_iff.2 this (h.Vd x)
  exact mem_iUnion.1 this
/-- the cells do not overlap -/
theorem disj {i j : ι} (hij : i ≠ j) : Disjoint (interior (D i)) (interior (D j)) := by
  rw [disjoint_iff_inter_eq_empty]; by_contra k
  have o : IsOpen (interior (D i) ∩ interior (D j)) := isOpen_interior.inter isOpen_interior
  obtain ⟨p, p1, p2⟩ := h.Vd.inter_open_nonempty _ o (nonempty_iff_ne_empty.2 k)
  obtain ⟨U, U1, U2, U3⟩ := mem_nhds_iff.1 (inter_mem (o.mem_nhds p1) (h.uniq p2))
  obtain ⟨y, y1, y2⟩ := h.gn.inter_open_nonempty U U2 ⟨p, U3⟩
  have e := (U1 y1).2 y2
  exact hij (e.unique (interior_subset (U1 y1).1.1) (interior_subset (U1 y1).1.2))
/-- a neighbourhood covered by some cells through a point: there are no others -/
theorem only {p : E2} {J : Finset ι} (hJ : (⋃ j ∈ J, D j) ∈ 𝓝 p) {k : ι} (hk : p ∈ D k) : k ∈ J := by
  by_contra c
  obtain ⟨y, y1, y2⟩ := mem_closure_iff_nhds.1 (h.reg k hk) _ (interior_mem_nhds.2 hJ)
  obtain ⟨z, ⟨z1, z2⟩, z3⟩ := h.gn.inter_open_nonempty _ (isOpen_interior.inter isOpen_interior) ⟨y, y1, y2⟩
  obtain ⟨j, j1, j2⟩ := mem_iUnion₂.1 (interior_subset z1)
  exact disjoint_left.1 (h.disj (i := j) (j := k) (fun e => c (e ▸ j1))) (h.gn_int z3 j2) z2
end Tile

lemma cr_dense {x v : E2} (h : v ≠ x) : Dense {y | cr x v y ≠ 0} := by
  intro y
  rw [Metric.mem_closure_iff]; intro ε ε0
  by_cases c : cr x v y = 0
  · set n : E2 := pt (-(v - x) 1) ((v - x) 0) with hn
    have d : 0 < (v - x) 0 ^2 + (v - x) 1 ^2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 h)
      have e : ‖v - x‖^2 = (v - x) 0 ^2 + (v - x) 1 ^2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      rw [← e]; positivity
    set t := ε / (2 * (1 + ‖n‖)) with ht
    have t0 : 0 < t := by positivity
    refine ⟨y + t • n, ?_, ?_⟩
    · have : cr x v (y + t • n) = cr x v y + t * ((v - x) 0 ^2 + (v - x) 1 ^2) := by simp [cr, det2, hn, pt]; ring
      show _ ≠ _; rw [this, c, zero_add]; positivity
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos t0, ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg n]
  · exact ⟨y, c, by simpa using ε0⟩
lemma seg_dense {V : Set E2} (hV : V.Countable) {x : E2} (hx : x ∉ V) : Dense {y | ∀ v ∈ V, cr x v y ≠ 0} := by
  have := dense_biInter_of_isOpen (S := V) (f := fun v => {y : E2 | cr x v y ≠ 0}) (fun v _ => by
    refine isOpen_ne_fun ?_ continuous_const; unfold cr det2; fun_prop) hV fun v hv => cr_dense fun e => hx (e ▸ hv)
  convert this using 1; ext y; simp
lemma seg_off {x y v : E2} (h : cr x v y ≠ 0) (t : ℝ) : x + t • (y - x) ≠ v := by
  rintro rfl; apply h; simp [cr, det2]; ring

/-- maps on the cells which agree near each point outside `V` give one map which does not stretch -/
theorem Tile.glue {ι : Type*} [Finite ι] {D : ι → Set E2} {V : Set E2} (h : Tile D V) {f : ι → E2 → E3}
    (hf : ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, ‖f i x - f i y‖ ≤ ‖x - y‖)
    (ag : ∀ p ∉ V, ∀ i, p ∈ D i → ∃ J : Finset ι, (⋃ j ∈ J, D j) ∈ 𝓝 p ∧ ∀ j ∈ J, f j p = f i p) :
    ∃ K : E2 → E3, (∀ i, ∀ x ∈ D i, K x = f i x) ∧ ∀ x y, ‖K x - K y‖ ≤ ‖x - y‖ := by
  classical
  choose c hc using h.cov
  let K : E2 → E3 := fun x => f (c x) x
  have k1 : ∀ p ∉ V, ∀ i, p ∈ D i → K p = f i p := fun p hp i hi => by
    obtain ⟨J, J1, J2⟩ := ag p hp i hi
    exact J2 _ (h.only J1 (hc p))
  -- along segments without points of `V`
  have k2 : ∀ x y, (∀ t ∈ Icc (0:ℝ) 1, x + t • (y - x) ∉ V) → ‖K x - K y‖ ≤ ‖x - y‖ := by
    intro x y hs
    rcases eq_or_ne x y with rfl | ne
    · simp
    have d0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 ne)
    let q : ℝ → ℝ := fun t => max 0 (min 1 t)
    have q01 : ∀ t, q t ∈ Icc (0:ℝ) 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have ql : ∀ s t, |q s - q t| ≤ |s - t| := fun s t => by
      have h1 := neg_abs_le (s - t); have h2 := le_abs_self (s - t); have h3 := abs_nonneg (s - t)
      generalize |s - t| = r at h1 h2 h3
      show |max 0 (min 1 s) - max 0 (min 1 t)| ≤ r
      rw [abs_le]
      constructor <;> rcases le_total 1 s with a | a <;> rcases le_total 1 t with b | b <;> simp only [min_eq_left, min_eq_right, a, b] <;>
        rcases le_total 0 s with a' | a' <;> rcases le_total 0 t with b' | b' <;> simp only [max_eq_left, max_eq_right, a', b', zero_le_one] <;> linarith
    let γ : ℝ → E2 := fun t => x + q t • (y - x)
    have γc : Continuous γ := by unfold γ q; fun_prop
    have γd : ∀ s t, ‖γ s - γ t‖ ≤ |s - t| * ‖x - y‖ := fun s t => by
      unfold γ; rw [show x + q s • (y - x) - (x + q t • (y - x)) = (q s - q t) • (y - x) by module, norm_smul, Real.norm_eq_abs, norm_sub_rev y x]
      exact mul_le_mul_of_nonneg_right (ql s t) d0.le
    have := lip_cover (E := ℝ) (F := E3) (C := fun i => γ ⁻¹' D i) (fun i => (h.cl i).preimage γc) (fun t => h.cov (γ t)) (K := fun t => ‖x - y‖⁻¹ • K (γ t))
      (fun i s hs' t ht' => by
        rw [← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ d0, k1 _ (hs _ (q01 s)) i hs', k1 _ (hs _ (q01 t)) i ht', mul_comm]
        exact (hf i _ hs' _ ht').trans (γd s t)) 0 1
    rw [← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ d0] at this
    have e0 : γ 0 = x := by simp [γ, q]
    have e1 : γ 1 = y := by simp [γ, q]
    rw [e0, e1] at this; simpa using this
  -- all formulas agree at all points
  have clo : ∀ i x, x ∈ D i → ∀ W : Set E2, Dense W → ∀ ε > 0, ∃ z ∈ D i, z ∈ W ∧ ‖x - z‖ < ε := fun i x hx W hW ε ε0 => by
    obtain ⟨y, y1, y2⟩ := mem_closure_iff_nhds.1 (h.reg i hx) _ (Metric.ball_mem_nhds x ε0)
    obtain ⟨z, ⟨z1, z2⟩, z3⟩ := hW.inter_open_nonempty _ (Metric.isOpen_ball.inter isOpen_interior) ⟨y, y1, y2⟩
    exact ⟨z, interior_subset z2, z3, by rw [← dist_eq_norm, dist_comm]; exact z1⟩
  have k3 : ∀ i x, x ∈ D i → K x = f i x := by
    intro i x hx
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε ε0 => ?_
    obtain ⟨z, z1, z2, z3⟩ := clo i x hx _ h.Vd (ε/4) (by positivity)
    have dd : Dense ({y | ∀ v ∈ V, cr z v y ≠ 0} ∩ Vᶜ) := by
      refine (seg_dense h.Vc z2).mono fun y hy => ⟨hy, fun hV => hy y hV (cr_r z y)⟩
    obtain ⟨w, w1, ⟨w2, w4⟩, w3⟩ := clo (c x) x (hc x) _ dd (ε/4) (by positivity)
    have a := k2 z w fun t _ ht => seg_off (w2 _ ht) t rfl
    rw [k1 z z2 i z1, k1 w w4 _ w1] at a
    have b := hf i x hx z z1
    have b' := hf (c x) x (hc x) w w1
    have e : ‖z - w‖ ≤ ‖x - z‖ + ‖x - w‖ := by rw [show z - w = (x - w) - (x - z) by abel]; exact (norm_sub_le _ _).trans (by linarith)
    have : f (c x) x - f i x = (f (c x) x - f (c x) w) - (f i z - f (c x) w) - (f i x - f i z) := by abel
    show ‖f (c x) x - f i x‖ ≤ _
    rw [this]
    have := norm_sub_le ((f (c x) x - f (c x) w) - (f i z - f (c x) w)) (f i x - f i z)
    have := norm_sub_le (f (c x) x - f (c x) w) (f i z - f (c x) w)
    linarith
  exact ⟨K, fun i x hx => k3 i x hx, lip_cover h.cl h.cov fun i x hx y hy => by rw [k3 i x hx, k3 i y hy]; exact hf i x hx y hy⟩
end Crumple
