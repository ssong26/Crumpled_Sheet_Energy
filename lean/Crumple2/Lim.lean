import Crumple2.Marg
/-! # Stars close to a rational limit star are in one class -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple
namespace Star

/-- lifted point from coordinates -/
def l5 (x : Fin 5 → ℝ) : Casc.L5 := ⟨x 0, x 1, x 2, x 3, x 4⟩
def co (P : Casc.L5) : Fin 5 → ℝ := ![P.a, P.b, P.X, P.Y, P.Z]
lemma l5_co (P : Casc.L5) : l5 (co P) = P := by simp [l5, co]
/-- closeness of lifted points -/
def Near (δ : ℝ) (P Q : Casc.L5) : Prop := |P.a - Q.a| ≤ δ ∧ |P.b - Q.b| ≤ δ ∧ |P.X - Q.X| ≤ δ ∧ |P.Y - Q.Y| ≤ δ ∧ |P.Z - Q.Z| ≤ δ
lemma Near.mono {δ δ' : ℝ} {P Q : Casc.L5} (h : Near δ P Q) (d : δ ≤ δ') : Near δ' P Q :=
  ⟨h.1.trans d, h.2.1.trans d, h.2.2.1.trans d, h.2.2.2.1.trans d, h.2.2.2.2.trans d⟩

/-- the strict inequalities at the limit `θ = 0` -/
structure LimS (V : Type) [Fintype V] [DecidableEq V] (nx : Equiv.Perm V) (re : V → Prop) (P : V → Casc.L5) (X Y Z : ℝ) : Prop where
  ar : ∀ v, 0 < (P v).a * (P (nx v)).b - (P v).b * (P (nx v)).a
  a0 : ∀ v, re v → (P v).a ≠ 0
  lo : ∀ v, re v → Casc.NN 0 0 (P (nx.symm v)) (P (nx v)) < 0
  hem : ∀ v, 0 < (P v).a * X + (P v).b * Y + (P v).Z * Z


section
variable {V : Type} [Fintype V]
/-- the finite dimensional space of the data -/
abbrev EE (V : Type) : Type := (V → Fin 5 → ℝ) × (ℝ × ℝ)
lemma c1 (v : V) (i : Fin 5) : Continuous fun z : EE V => z.1 v i := by fun_prop
def fn (z : EE V) (u v : V) : ℝ := Casc.NN z.2.1 z.2.2 (l5 (z.1 u)) (l5 (z.1 v))
def fa (z : EE V) (u v : V) : ℝ := z.1 u 0 * z.1 v 1 - z.1 u 1 * z.1 v 0
lemma fn_cont (u v : V) : Continuous fun z : EE V => fn z u v := by
  unfold fn Casc.NN l5; simp only; fun_prop
lemma fa_cont (u v : V) : Continuous fun z : EE V => fa z u v := by unfold fa; fun_prop
def fh (z : EE V) (u v w : V) : ℝ := 4 * (fa z u v * fa z v w) - |z.2.1 * (z.1 v 0)^2 * fn z u w| - |z.2.1 * (z.1 v 1)^2 * fn z u w|
lemma fh_cont (u v w : V) : Continuous fun z : EE V => fh z u v w := by
  have a1 := fa_cont u v; have a2 := fa_cont v w; have a3 := fn_cont u w
  unfold fh; fun_prop
def fe (X Y Z : ℝ) (z : EE V) (v : V) : ℝ := z.1 v 0 * X + z.1 v 1 * Y + z.1 v 4 * Z + z.2.1 * (z.1 v 3 * Y) + z.2.2 * (z.1 v 2 * X)
lemma fe_cont (X Y Z : ℝ) (v : V) : Continuous fun z : EE V => fe X Y Z z v := by unfold fe; fun_prop

/-- all inequalities with the bound `m` -/
structure MM (nx : Equiv.Perm V) (re : V → Prop) (X Y Z : ℝ) (m : ℝ) (z : EE V) : Prop where
  h1 : ∀ v, m ≤ fa z v (nx v)
  h2 : ∀ v, re v → m ≤ |z.1 v 0|
  h3 : ∀ v, re v → m ≤ - fn z (nx.symm v) (nx v)
  h4 : ∀ v, m ≤ fh z (nx.symm v) v (nx v)
  h5 : ∀ v, m ≤ fe X Y Z z v
  h6 : ∀ v i, |z.1 v i| ≤ m⁻¹

lemma pick {f : EE V → ℝ} {z₀ : EE V} (hf : Continuous f) (h : 0 < f z₀) : ∀ᶠ m in 𝓝[>] (0:ℝ), ∀ᶠ z in 𝓝 z₀, m ≤ f z := by
  have : ∀ᶠ m in 𝓝[>] (0:ℝ), m < f z₀ := nhdsWithin_le_nhds (eventually_lt_nhds h)
  filter_upwards [this] with m hm
  filter_upwards [continuousAt_const.eventually_lt hf.continuousAt hm] with z hz using hz.le
lemma pick2 {f : EE V → ℝ} (z₀ : EE V) (hf : Continuous f) : ∀ᶠ m in 𝓝[>] (0:ℝ), ∀ᶠ z in 𝓝 z₀, |f z| ≤ m⁻¹ := by
  have : ∀ᶠ m in 𝓝[>] (0:ℝ), |f z₀| < m⁻¹ := tendsto_inv_nhdsGT_zero.eventually_gt_atTop _
  filter_upwards [this] with m hm
  filter_upwards [hf.abs.continuousAt.eventually_lt continuousAt_const hm] with z hz using hz.le

lemma MM_ev [DecidableEq V] {nx : Equiv.Perm V} {re : V → Prop} {P₀ : V → Casc.L5} {X Y Z : ℝ} (H : LimS V nx re P₀ X Y Z) :
    ∀ᶠ m in 𝓝[>] (0:ℝ), ∀ᶠ z in 𝓝 ((fun v => co (P₀ v), (0, 0)) : EE V), MM nx re X Y Z m z := by
  classical
  set z₀ : EE V := (fun v => co (P₀ v), (0, 0)) with hz₀
  have L5a : ∀ v, l5 (z₀.1 v) = P₀ v := fun v => l5_co _
  have a0 : ∀ u v, fa z₀ u v = (P₀ u).a * (P₀ v).b - (P₀ u).b * (P₀ v).a := fun u v => by simp [fa, hz₀, co]
  have e1 := Filter.eventually_all.2 fun v => pick (z₀ := z₀) (fa_cont v (nx v)) (by rw [a0]; exact H.ar v)
  have cond : ∀ (r : Prop) (f : EE V → ℝ), Continuous f → (r → 0 < f z₀) → ∀ᶠ m in 𝓝[>] (0:ℝ), ∀ᶠ z in 𝓝 z₀, r → m ≤ f z := fun r f hf h => by
    by_cases k : r
    · filter_upwards [pick hf (h k)] with m hm; filter_upwards [hm] with z hz _ using hz
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ q => absurd q k
  have e2 := Filter.eventually_all.2 fun v => cond (re v) (fun z => |z.1 v 0|) (c1 _ _).abs (fun r => by simpa [hz₀, co] using H.a0 v r)
  have e3 := Filter.eventually_all.2 fun v => cond (re v) (fun z => - fn z (nx.symm v) (nx v)) (fn_cont _ _).neg
    (fun r => by unfold fn; rw [L5a, L5a]; exact neg_pos.2 (H.lo v r))
  have e4 := Filter.eventually_all.2 fun v => pick (z₀ := z₀) (fh_cont (nx.symm v) v (nx v)) (by
      have h1 := H.ar v; have h2 := H.ar (nx.symm v)
      rw [Equiv.apply_symm_apply] at h2
      have := mul_pos h2 h1
      have z1 : z₀.2.1 = 0 := rfl
      unfold fh; rw [a0, a0, z1, zero_mul, zero_mul, zero_mul, zero_mul, abs_zero]; linarith)
  have e5 := Filter.eventually_all.2 fun v => pick (z₀ := z₀) (fe_cont X Y Z v) (by simpa [fe, hz₀, co] using H.hem v)
  have e6 := Filter.eventually_all.2 fun v => Filter.eventually_all.2 fun i : Fin 5 => pick2 z₀ (c1 v i)
  filter_upwards [e1, e2, e3, e4, e5, e6] with m f1 f2 f3 f4 f5 f6
  filter_upwards [Filter.eventually_all.2 f1, Filter.eventually_all.2 f2, Filter.eventually_all.2 f3, Filter.eventually_all.2 f4,
    Filter.eventually_all.2 f5, Filter.eventually_all.2 fun v => Filter.eventually_all.2 (f6 v)] with z h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩
end

theorem LimS.cls {V : Type} [Fintype V] [DecidableEq V] {nx : Equiv.Perm V} {re : V → Prop} {P₀ : V → Casc.L5} {X Y Z κ : ℝ}
    (H : LimS V nx re P₀ X Y Z) (hκ : 0 < κ) (κ1 : κ ≤ 1) (ex : ∃ v, re v) : ∃ c > 0, c ≤ 1 ∧ ∃ δ > 0, ∀ (P : V → Casc.L5) (θ l : ℝ),
      (∀ v, Near δ (P v) (P₀ v)) → 1 ≤ l → θ ≤ δ → Val ⟨V, nx, P, fun _ => κ, re⟩ θ l →
      (∀ v, ¬ re v → nn ⟨V, nx, P, fun _ => κ, re⟩ θ l v = 0) → Cls ⟨V, nx, P, fun _ => κ, re⟩ c θ l := by
  classical
  set z₀ : EE V := (fun v => co (P₀ v), (0, 0)) with hz₀
  have big : ∀ r : ℝ, ∀ᶠ m in 𝓝[>] (0:ℝ), r ≤ m⁻¹ := fun r => (tendsto_inv_nhdsGT_zero.eventually_ge_atTop r)
  have sm : ∀ r > (0:ℝ), ∀ᶠ m in 𝓝[>] (0:ℝ), m ≤ r := fun r hr => nhdsWithin_le_nhds (eventually_le_nhds hr)
  obtain ⟨m, all, g1, g2, g3, g4, g5, g6, m0⟩ := ((MM_ev H).and ((big (Fintype.card V)).and ((big |X|).and
    ((big |Y|).and ((big |Z|).and ((sm κ hκ).and ((sm 1 one_pos).and self_mem_nhdsWithin))))))).exists
  have m0 : 0 < m := m0
  obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.1 all
  refine ⟨m^4/2, by positivity, by nlinarith [pow_le_one₀ m0.le g6 (n := 4)], min (δ/2) 1, by positivity, fun P θ l hP hl hθ hv hfl => ?_⟩
  have t0 := hv.θ0
  have l0 : 0 < l := by linarith
  have θ1 : θ ≤ 1 := hθ.trans (min_le_right _ _)
  have m1 : θ^2 ≤ δ/2 := by have := hθ.trans (min_le_left _ _); nlinarith
  have n1 : θ^2/l^2 ≤ θ^2 := div_le_self (sq_nonneg _) (by nlinarith)
  have n0 : 0 ≤ θ^2/l^2 := by positivity
  have mem : dist ((fun v => co (P v), (θ^2, θ^2/l^2)) : EE V) z₀ < δ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_lt ?_ (max_lt ?_ ?_)
    · refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity : 0 ≤ δ/2)).2 fun v => (dist_pi_le_iff (by positivity)).2 fun i => ?_) (half_lt_self d0)
      have := (hP v).mono (min_le_left _ _)
      obtain ⟨a, b, c, d, e⟩ := this
      rw [Real.dist_eq]; fin_cases i <;> simpa [z₀, co]
    · rw [Real.dist_eq]; simp only [z₀, sub_zero]; rw [abs_of_nonneg (sq_nonneg _)]; linarith
    · rw [Real.dist_eq]; simp only [z₀, sub_zero]; rw [abs_of_nonneg n0]; linarith
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hδ mem
  have el : ∀ v, l5 (co (P v)) = P v := fun v => l5_co _
  unfold fh fn at h4; unfold fn at h3; simp only [el] at h3 h4
  refine Mg.cls (c := m) ⟨θ1, hl, g1, fun v => ⟨h6 v 0, h6 v 1, h6 v 2, h6 v 3, h6 v 4⟩, fun _ => ⟨g5, κ1⟩, h1, h2, h3, fun v _ => ?_, hfl⟩ hv m0 g6 ex
    ⟨⟨0, 0, X, Y, Z⟩, rfl, rfl, g2, g3, g4, fun v => h5 v⟩
  have k := h4 v
  have a1 := neg_abs_le (θ^2 * ((P v).a)^2 * Casc.NN (θ^2) (θ^2/l^2) (P (nx.symm v)) (P (nx v)))
  have a2 := neg_abs_le (θ^2 * ((P v).b)^2 * Casc.NN (θ^2) (θ^2/l^2) (P (nx.symm v)) (P (nx v)) / l^2)
  have a3 : |θ^2 * ((P v).b)^2 * Casc.NN (θ^2) (θ^2/l^2) (P (nx.symm v)) (P (nx v)) / l^2| ≤
      |θ^2 * ((P v).b)^2 * Casc.NN (θ^2) (θ^2/l^2) (P (nx.symm v)) (P (nx v))| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < l^2)]; exact div_le_self (abs_nonneg _) (by nlinarith)
  have ex : aa ⟨V, nx, P, fun _ => κ, re⟩ (pv ⟨V, nx, P, fun _ => κ, re⟩ v) =
      (P (nx.symm v)).a * (P v).b - (P (nx.symm v)).b * (P v).a := by
    unfold aa pv; simp only [Equiv.apply_symm_apply]
  rw [ex]
  show m ≤ 4 * (_ * ((P v).a * (P (nx v)).b - (P v).b * (P (nx v)).a)) + θ^2 * ((P v).a^2 + (P v).b^2/l^2) * Casc.NN (θ^2) (θ^2/l^2) (P (nx.symm v)) (P (nx v))
  have k' : m ≤ 4 * (((P (nx.symm v)).a * (P v).b - (P (nx.symm v)).b * (P v).a) * ((P v).a * (P (nx v)).b - (P v).b * (P (nx v)).a)) -
      |θ^2 * ((P v).a)^2 * Casc.NN (θ^2) (θ^2/l^2) (P (nx.symm v)) (P (nx v))| - |θ^2 * ((P v).b)^2 * Casc.NN (θ^2) (θ^2/l^2) (P (nx.symm v)) (P (nx v))| := k
  have : θ^2 * ((P v).a^2 + (P v).b^2/l^2) * Casc.NN (θ^2) (θ^2/l^2) (P (nx.symm v)) (P (nx v)) =
    θ^2 * ((P v).a)^2 * Casc.NN (θ^2) (θ^2/l^2) (P (nx.symm v)) (P (nx v)) + θ^2 * ((P v).b)^2 * Casc.NN (θ^2) (θ^2/l^2) (P (nx.symm v)) (P (nx v)) / l^2 := by ring
  rw [this]; linarith
end Star
end Crumple
