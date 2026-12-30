import Crumple2.CascCx
/-! # The map of the cascade: isometric cells, 1-Lipschitz, limit cylinder -/
open Real Set Filter Topology
noncomputable section
namespace Crumple

section cover
variable {G E' F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F]

/-- relative version of `lip_of_cover` on a convex set, with the length measured after a linear map -/
theorem lipOn_of_cover {ι : Type*} {U : G → F} {S : Set G} (cS : Convex ℝ S) (D : G →L[ℝ] E') {T : ι → Set G}
    (hT : ∀ i, IsClosed (T i)) (hl : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, ‖U y - U x‖ ≤ ‖D (y - x)‖)
    (cov : ∀ x ∈ S, ∃ I : Finset ι, ∀ᶠ y in 𝓝[S] x, ∃ i ∈ I, y ∈ T i) :
    ∀ x ∈ S, ∀ y ∈ S, ‖U y - U x‖ ≤ ‖D (y - x)‖ := by
  have loc : ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, ‖U y - U x‖ ≤ ‖D (y - x)‖ := by
    intro x hx
    obtain ⟨I, hI⟩ := cov x hx
    have h2 : ∀ᶠ z in 𝓝[S] x, ∀ i ∈ I, z ∈ T i → x ∈ T i := by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      rw [Filter.eventually_all_finset]
      intro i _
      by_cases hi : x ∈ T i
      · exact Eventually.of_forall fun _ _ => hi
      · filter_upwards [(hT i).isOpen_compl.mem_nhds hi] with z hz hz' using absurd hz' hz
    filter_upwards [hI, h2] with y ⟨i, iI, hi⟩ k
    exact hl i x (k i iI hi) y hi
  have hc : ContinuousOn U S := by
    intro x hx
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun y => ‖D (y - x)‖) (𝓝[S] x) (𝓝 0) := by
      have : Continuous fun y => ‖D (y - x)‖ := by fun_prop
      have := (this.tendsto x).mono_left (nhdsWithin_le_nhds (s := S))
      simpa using this
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (loc x hx) h0
  intro x hx y hy
  have hp : Continuous fun t : ℝ => x + t • (y - x) := by fun_prop
  have hS : ∀ t ∈ Icc (0:ℝ) 1, x + t • (y - x) ∈ S := fun t ht => cS.add_smul_sub_mem hx hy ht
  have := curve_le (φ := fun t : ℝ => U (x + t • (y - x))) (L := ‖D (y - x)‖) (zero_le_one (α := ℝ))
    (hc.comp hp.continuousOn hS) (fun t ht => by
      have h3 := loc _ (hS t ⟨ht.1.le, ht.2.le⟩)
      have h4 : Tendsto (fun s : ℝ => x + s • (y - x)) (𝓝[>] t) (𝓝[S] (x + t • (y - x))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(hp.tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs using hS s ⟨ht.1.le.trans hs.1.le, hs.2.le⟩
      filter_upwards [h4.eventually h3, self_mem_nhdsWithin] with s hs hst
      rw [add_sub_add_left_eq_sub, ← sub_smul, map_smul, norm_smul, Real.norm_of_nonneg (sub_pos.2 hst).le, mul_comm] at hs
      exact hs)
  simpa using this
end cover

/-- `(x, y) ↦ (l x, y)` -/
def Dl (l : ℝ) : E2 →L[ℝ] E2 := LinearMap.toContinuousLinearMap
  { toFun := fun z => pt (l * z 0) (z 1)
    map_add' := fun x y => by ext i; fin_cases i <;> simp [pt, mul_add]
    map_smul' := fun c x => by ext i; fin_cases i <;> simp [pt, mul_left_comm] }
lemma Dl_apply (l : ℝ) (z : E2) : Dl l z = pt (l * z 0) (z 1) := rfl
lemma Dl_norm (l : ℝ) (z : E2) : ‖Dl l z‖ ^ 2 = l^2 * z 0 ^ 2 + z 1 ^ 2 := by
  rw [Dl_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [pt, mul_pow]

lemma Cx.isoD {W : Type*} {p : W → E2} {S : Set E2} (X : Cx p S) (D : E2 →L[ℝ] E2) {u : W → E3} {i : X.ι}
    (h : ∀ k l, ‖D (p (X.T i k)) - D (p (X.T i l))‖ = ‖u (X.T i k) - u (X.T i l)‖) {z w : E2}
    (hz : z ∈ X.K i) (hw : w ∈ X.K i) : ‖X.map u z - X.map u w‖ = ‖D (z - w)‖ := by
  have r : ∀ z ∈ X.K i, CellRel (fun k => D (p (X.T i k))) (fun k => u (X.T i k)) (D z) (X.map u z) := by
    intro z hz
    obtain ⟨c, c1, e1, e2⟩ := tb_rep (X.area i) z
    refine ⟨c, c1, ?_, ?_⟩
    · conv_lhs => rw [e1]
      rw [map_sum]; exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
    · unfold Cx.map; rw [X.β_eq hz, e2, map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Finsupp.linearCombination_single, one_smul]
  rw [map_sub]; exact CellRel.dist h (r z hz) (r w hw)

namespace Casc
/-- the point in space of a lifted point, `t = 1` -/
def sp (θ l : ℝ) (P : L5) : E3 := !₂[l * P.a + θ^2 / l * P.X, P.b + θ^2 * P.Y, θ * P.Z]

lemma sp_dist {θ l : ℝ} (hl : l ≠ 0) (P Q : L5) (h : NN (θ^2) (θ^2 / l^2) P Q = 0) :
    ‖Dl l (pt P.a P.b) - Dl l (pt Q.a Q.b)‖ = ‖sp θ l P - sp θ l Q‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have k := NN_meaning θ l 1 hl P Q
  rw [show θ^2 * (1/l)^2 = θ^2/l^2 by field_simp, h, mul_zero] at k
  rw [← map_sub, Dl_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [sp, pt, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simp
  linear_combination -k

namespace Cas
variable {b l : ℝ} (S : Cas b (b^2/l^2)) 

/-- the cascade as a map -/
def Φ (z : E2) : E3 := S.cx.map (fun v => sp b l (S.V v)) z

lemma Φ_iso (hl : l ≠ 0) (i : S.cx.ι) {z w : E2} (hz : z ∈ S.cx.K i) (hw : w ∈ S.cx.K i) :
    ‖S.Φ z - S.Φ w‖ = ‖Dl l (z - w)‖ := by
  refine S.cx.isoD (Dl l) (fun k m => ?_) hz hw
  have := S.cx_edges i k m
  generalize S.cx.T i k = v at this ⊢
  generalize S.cx.T i m = w at this ⊢
  exact sp_dist hl _ _ this

lemma cx_win (a : Ix) : ∃ I : Finset S.cx.ι, ∀ z ∈ (S.st a.1 a.2.1 a.2.2).col.region, ∃ i ∈ I, z ∈ S.cx.K i := by
  refine ⟨Finset.map (α := Fin (S.st a.1 a.2.1 a.2.2).L.length) (β := S.cx.ι) ⟨fun i => ⟨a, i⟩, fun i k h => by
    have := Sigma.mk.inj h; exact eq_of_heq this.2⟩ Finset.univ, fun z hz => ?_⟩
  have h := (S.st a.1 a.2.1 a.2.2).col.cx.cover
  rw [h] at hz
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  exact ⟨⟨a, i⟩, Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩, hi⟩

lemma cv {s t x y c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (hx : c ≤ x) (hy : c ≤ y) : c ≤ s * x + t * y := by
  have h1 := mul_le_mul_of_nonneg_left hx hs
  have h2 := mul_le_mul_of_nonneg_left hy ht
  have : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  linarith

lemma dom_convex : Convex ℝ S.dom := by
  intro x hx y hy s t hs ht hst
  obtain ⟨⟨x0, j, xj⟩, x1⟩ := hx
  obtain ⟨⟨y0, k, yk⟩, y1⟩ := hy
  have c : ∀ i, (s • x + t • y) i = s * x i + t * y i := fun i => by simp
  refine ⟨⟨?_, max j k, ?_⟩, ?_⟩
  · rw [c]; exact cv hs ht hst x0 y0
  · have h1 := xj.trans (S.xA'_mono (le_max_left j k))
    have h2 := yk.trans (S.xA'_mono (le_max_right j k))
    have := cv hs ht hst (neg_le_neg h1) (neg_le_neg h2)
    rw [c]; linarith
  · rw [c]; exact cv hs ht hst x1 y1

/-- locally finitely many windows -/
lemma dom_fin (z : E2) (hz : z ∈ S.dom) : ∃ I : Finset S.cx.ι, ∀ᶠ y in 𝓝[S.dom] z, ∃ i ∈ I, y ∈ S.cx.K i := by
  classical
  obtain ⟨⟨-, j, hj⟩, -⟩ := hz
  obtain ⟨n, hn⟩ := exists_nat_ge (z 1 + 1)
  choose J hJ using S.cx_win
  let I0 : Finset Ix := (Finset.range (j+1)).sigma fun a => (Finset.range (n * 2^(a+1) + 1)).sigma fun m => Finset.univ
  refine ⟨I0.biUnion J, ?_⟩
  have c0 : Continuous fun y : E2 => y 0 := by fun_prop
  have c1 : Continuous fun y : E2 => y 1 := by fun_prop
  have n0 := (c0.tendsto z).eventually (gt_mem_nhds (hj.trans_lt (S.xA'm j)))
  have n1 := (c1.tendsto z).eventually (gt_mem_nhds (show z 1 < n by linarith))
  filter_upwards [n0.filter_mono nhdsWithin_le_nhds, n1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h0 h1 hy
  rw [S.dom_eq] at hy
  obtain ⟨⟨a, m, k⟩, hy⟩ := mem_iUnion.1 hy
  obtain ⟨i, hi, hz⟩ := hJ ⟨a, m, k⟩ y hy
  refine ⟨i, Finset.mem_biUnion.2 ⟨⟨a, m, k⟩, ?_, hi⟩, hz⟩
  have e := (S.st_mem a m k k.2 y).1 hy
  have x := S.st_mono a m k.2
  refine Finset.mem_sigma.2 ⟨Finset.mem_range.2 ?_, Finset.mem_sigma.2 ⟨Finset.mem_range.2 ?_, Finset.mem_univ _⟩⟩
  · exact S.xA'_strict.lt_iff_lt.1 ((x.1.trans e.1).trans_lt h0)
  · rcases m with _ | m
    · exact Nat.succ_pos _
    · have h2 : (2*((m+1:ℕ):ℝ))/2^(a+1) < n := (e.2.2.1).trans_lt h1
      rw [div_lt_iff₀ (by positivity)] at h2
      have h3 : 2 * (m+1) < n * 2^(a+1) := by exact_mod_cast h2
      show m + 1 < n * 2^(a+1) + 1
      omega

/-- the cascade does not stretch -/
theorem Φ_lip (hl : l ≠ 0) : ∀ x ∈ S.dom, ∀ y ∈ S.dom, ‖S.Φ y - S.Φ x‖ ≤ ‖Dl l (y - x)‖ :=
  lipOn_of_cover S.dom_convex (Dl l) S.cx.closed (fun i x hx y hy => (S.Φ_iso hl i hy hx).le) S.dom_fin

/-- value on a crease of a window -/
lemma Φ_crease (a : Ix) {c : Vt × Vt} (hc : c ∈ (S.st a.1 a.2.1 a.2.2).a :: (S.st a.1 a.2.1 a.2.2).L) {z : E2}
    (hz : z ∈ (S.st a.1 a.2.1 a.2.2).col.region) (h : z 1 = eh S.p c (z 0)) :
    S.Φ z = (1 - es S.p c (z 0)) • sp b l (S.V c.1) + es S.p c (z 0) • sp b l (S.V c.2) := by
  have hr := hz
  have hcov := (S.st a.1 a.2.1 a.2.2).col.cx.cover
  rw [hcov] at hz
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  have hi' : z ∈ S.cx.K ⟨a, i⟩ := hi
  have e := (S.st a.1 a.2.1 a.2.2).on_crease (i := i) hi hc h
  have e' : S.cx.β z = erep c.1 c.2 (es S.p c (z 0)) := (S.cx.β_eq hi').trans e
  unfold Φ Cx.map; rw [e']; unfold erep
  rw [map_add, map_smul, map_smul, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]

/-- value at a vertex of a window -/
lemma Φ_vert (a : Ix) {v : Vt} (hv : ∃ c ∈ (S.st a.1 a.2.1 a.2.2).a :: (S.st a.1 a.2.1 a.2.2).L, c.1 = v ∨ c.2 = v)
    (hz : S.p v ∈ (S.st a.1 a.2.1 a.2.2).col.region) : S.Φ (S.p v) = sp b l (S.V v) := by
  obtain ⟨c, hc, h'⟩ := hv
  have r := (S.st a.1 a.2.1 a.2.2).rng _ hc
  have lt : S.p c.1 0 < S.p c.2 0 := r.1.trans_lt ((S.st a.1 a.2.1 a.2.2).lt.trans_le r.2.1)
  rcases h' with rfl | rfl
  · rw [S.Φ_crease a hc hz (Win.eh_left lt).1.symm]; simp [es]
  · have : es S.p c (S.p c.2 0) = 1 := div_self (sub_pos.2 lt).ne'
    rw [S.Φ_crease a hc hz (Win.eh_right lt).1.symm, this]; simp

lemma sp_pl (θ x y : ℝ) : sp θ l (pl x y) = !₂[l * x, y, 0] := by simp [sp, pl]

lemma Φ_F (j : ℕ) : S.Φ (pt (S.xA (j+1)) (-3)) = !₂[l * S.xA (j+1), -3, 0] := by
  have hF : ∀ j, S.p (Vt.F j) = pt (S.xF j) (-3) := fun j => by unfold p; rw [S.hF]; rfl
  have lt := S.xFm j
  have hz : pt (S.xA (j+1)) (-3) ∈ (S.st j 0 4).col.region := (S.st_mem j 0 4 (by decide) _).2
    ⟨(S.o4 _).le, le_rfl, le_rfl, by show (-3:ℝ) ≤ hi j 0; unfold hi; exact (by norm_num : (-3:ℝ) ≤ 0).trans (by positivity)⟩
  have he : ∀ x, eh S.p (Vt.F j, Vt.F (j+1)) x = -3 := fun x => Win.eh_const (by rw [hF]; rfl) (by rw [hF]; rfl) x
  rw [S.Φ_crease ⟨j, 0, 4, by decide⟩ (c := (Vt.F j, Vt.F (j+1))) List.mem_cons_self hz (he _).symm]
  simp only [S.hF, sp_pl, es, hF]
  have h0 : S.xF (j+1) - S.xF j ≠ 0 := (sub_pos.2 lt).ne'
  ext k; fin_cases k <;> simp [pt] <;> field_simp <;> ring

lemma Φ_A (j m : ℕ) : S.Φ (S.p (Vt.A (j+1) m)) = sp b l (S.V (Vt.A (j+1) m)) := by
  have h : S.p (Vt.A (j+1) m) = pt (S.xA (j+1)) ((2*m+1)/2^(j+1)) := by unfold p; rw [S.aA, S.bA]
  rcases m with _ | m
  · refine S.Φ_vert ⟨j, 0, 4, by decide⟩ ⟨(Vt.C (j+1), Vt.A (j+1) 0), ?_, Or.inr rfl⟩ ((S.st_mem j 0 4 (by decide) _).2 ?_)
    · show _ ∈ (S.w5 j).a :: (S.w5 j).L
      simp [w5]
    · rw [h]
      refine ⟨(S.o4 _).le, le_rfl, ?_, ?_⟩
      · show (-3:ℝ) ≤ (2*((0:ℕ):ℝ)+1)/2^(j+1); exact (by norm_num : (-3:ℝ) ≤ 0).trans (by positivity)
      · show (2*((0:ℕ):ℝ)+1)/2^(j+1) ≤ (2*((0+1:ℕ):ℝ))/2^(j+1); push_cast; gcongr; norm_num
  · refine S.Φ_vert ⟨j, m+1, 2, show 2 < 4 by decide⟩ ⟨(Vt.B' (j+1) (m+1), Vt.A (j+1) (m+1)), ?_, Or.inr rfl⟩ ((S.st_mem j (m+1) 2 (show 2 < 4 by decide) _).2 ?_)
    · show _ ∈ (S.s3 j (m+1)).a :: (S.s3 j (m+1)).L
      simp [s3]
    · rw [h]
      refine ⟨(S.xB'A _).le, le_rfl, ?_, ?_⟩
      · show (2*((m+1:ℕ):ℝ))/2^(j+1) ≤ (2*((m+1:ℕ):ℝ)+1)/2^(j+1); gcongr; linarith
      · show (2*((m+1:ℕ):ℝ)+1)/2^(j+1) ≤ (2*((m+1+1:ℕ):ℝ))/2^(j+1); push_cast; gcongr; linarith
end Cas
end Casc
end Crumple
#print axioms Crumple.Casc.Cas.Φ_A
