import Crumple.Width

/-! # Gluing finitely many smoothed creases

`System O G` : the map `O` is, on the open set `G`, locally a rigid flat piece away from finitely many
segments, and a sharp fold near each segment. `uh` is the smoothed map. -/

open Real Set Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace Crumple

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem sec_data : ∃ K : ℝ, 1 ≤ K ∧ ∀ θ : ℝ, ∃ β : (ℝ → ℝ) × (ℝ → ℝ), 0 ≤ θ → θ ≤ π/2 →
    Section K θ β.1 β.2 ∧ Section.Bds K θ β.1 β.2 := by
  obtain ⟨C, hC, h⟩ := exists_section
  set C' := max C 1
  have h1 : 1 ≤ C' := le_max_right _ _
  have hK : C' ≤ 8 * C'^2 := by nlinarith
  refine ⟨8*C'^2, by nlinarith, fun θ => ?_⟩
  by_cases hθ : 0 ≤ θ ∧ θ ≤ π/2
  · obtain ⟨β₁, β₂, s⟩ := h θ hθ.1 hθ.2
    have up : ∀ {K}, C ≤ K → Section K θ β₁ β₂ := fun {K} hk => by
      have a1 : C*θ ≤ K*θ := mul_le_mul_of_nonneg_right hk hθ.1
      have a2 : C*θ^2 ≤ K*θ^2 := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
      exact ⟨s.smooth₁, s.smooth₂, s.unit, s.right₁, s.right₂, s.left₁, s.left₂, s.bd₁,
        fun t ht => (s.bd₂ t ht).trans a1, fun t => (s.dd₁ t).trans a2, fun t => (s.dd₂ t).trans a1⟩
    refine ⟨(β₁, β₂), fun _ _ => ⟨up ((le_max_left _ _).trans hK), ?_⟩⟩
    exact (up (le_max_left C 1)).bds h1 hθ.1 (by linarith [pi_le_four])
  · exact ⟨(0, 0), fun a b => absurd ⟨a, b⟩ hθ⟩

/-- universal constant of the cross-sections -/
def KS : ℝ := sec_data.choose
lemma KS_one : 1 ≤ KS := sec_data.choose_spec.1
def bet (θ : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) := (sec_data.choose_spec.2 θ).choose
lemma bet_spec {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π/2) :
    Section KS θ (bet θ).1 (bet θ).2 ∧ Section.Bds KS θ (bet θ).1 (bet θ).2 :=
  (sec_data.choose_spec.2 θ).choose_spec h0 h1

/-- a crease: start point `p`, direction `d`, normal `e`, length `l`, half angle `θ`, and the image frame -/
structure Crease where
  p : E2
  d : E2
  e : E2
  l : ℝ
  P : E3
  D : E3
  N : E3
  B : E3
  θ : ℝ
  fr : Frame2 d e
  fr' : Frame3 D N B
  hl : 0 < l
  h0 : 0 ≤ θ
  h1 : θ ≤ π/2

namespace Crease
variable (c : Crease)
def X (x : E2) : ℝ := ⟪c.d, x - c.p⟫_ℝ
def Y (x : E2) : ℝ := ⟪c.e, x - c.p⟫_ℝ
def q : E2 := c.p + c.l • c.d
def mn (x : E2) : ℝ := min (c.X x) (c.l - c.X x)
/-- the sharp fold -/
def fold (x : E2) : E3 := c.P + c.X x • c.D + (c.Y x * cos c.θ) • c.N + (|c.Y x| * sin c.θ) • c.B
/-- open thin diamond over the crease -/
def dia (r : ℝ) : Set E2 := {x | |c.Y x| < r * c.mn x}
def eta (h : ℝ) : ℝ := (h / c.l) ^ (1/3:ℝ)
def wid (h : ℝ) (x : E2) : ℝ := wf (c.eta h) c.l (c.X x)
def smo (h : ℝ) : E2 → E3 :=
  lens (bet c.θ).1 (bet c.θ).2 (wf (c.eta h) c.l) (wf1 (c.eta h) c.l) c.p c.d c.e c.P c.D c.N c.B

lemma contX : Continuous c.X := by unfold X; fun_prop
lemma contY : Continuous c.Y := by unfold Y; fun_prop
lemma contmn : Continuous c.mn := c.contX.min (continuous_const.sub c.contX)
lemma dia_open (r : ℝ) : IsOpen (c.dia r) := isOpen_lt c.contY.abs (continuous_const.mul c.contmn)
lemma mn_pos {r : ℝ} (hr : 0 < r) {x : E2} (h : x ∈ c.dia r) : 0 < c.mn x := by
  have : 0 < r * c.mn x := (abs_nonneg _).trans_lt h
  exact (pos_iff_pos_of_mul_pos this).mp hr
lemma mem_Ioo {x : E2} (h : 0 < c.mn x) : c.X x ∈ Ioo 0 c.l :=
  ⟨(lt_min_iff.mp h).1, by linarith [(lt_min_iff.mp h).2]⟩
lemma decomp (x : E2) : x - c.p = c.X x • c.d + c.Y x • c.e := c.fr.span _
lemma nd : ‖c.d‖ = 1 := norm_one_of_inner c.fr.dd
lemma ne : ‖c.e‖ = 1 := norm_one_of_inner c.fr.ee
lemma dist_p (x : E2) : ‖x - c.p‖ ≤ |c.X x| + |c.Y x| := by
  rw [c.decomp x]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, c.nd, c.ne]; simp
lemma dist_q (x : E2) : ‖x - c.q‖ ≤ |c.l - c.X x| + |c.Y x| := by
  have : x - c.q = -((c.l - c.X x) • c.d) + c.Y x • c.e := by
    have := c.decomp x
    unfold q; rw [show x - (c.p + c.l • c.d) = (x - c.p) - c.l • c.d by abel, this]; module
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_smul, norm_smul, c.nd, c.ne]; simp

/-- a point with `|Y| ≤ (r/2) mn`, away from both ends, lies in the diamond -/
lemma mem_dia_of_le {r : ℝ} (hr : 0 < r) {x : E2} (hp : x ≠ c.p) (hq : x ≠ c.q)
    (h : |c.Y x| ≤ r/2 * c.mn x) : x ∈ c.dia r := by
  have m0 : 0 ≤ c.mn x := by
    by_contra hh; push Not at hh
    have := abs_nonneg (c.Y x); nlinarith
  rcases m0.eq_or_lt with hz | hz
  · exfalso
    have hY : |c.Y x| = 0 := le_antisymm (by rw [← hz] at h; simpa using h) (abs_nonneg _)
    unfold mn at hz
    rcases min_choice (c.X x) (c.l - c.X x) with hh | hh <;> rw [hh] at hz
    · refine hp (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))))
      simpa [← hz, hY] using c.dist_p x
    · refine hq (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))))
      simpa [← hz, hY] using c.dist_q x
  · show |c.Y x| < r * c.mn x
    nlinarith

lemma eta_pos {h : ℝ} (hh : 0 < h) : 0 < c.eta h := Real.rpow_pos_of_pos (div_pos hh c.hl) _
lemma eta_cube {h : ℝ} (hh : 0 < h) : c.eta h ^ 3 * c.l = h := by
  unfold eta
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hh c.hl).le]
  have := c.hl.ne'
  norm_num; field_simp

/-- outside the lens the smoothed crease is the sharp fold -/
lemma smo_eq_fold {h : ℝ} (hh : 0 < h) {x : E2} (hX : c.X x ∈ Ioo 0 c.l) (hY : c.wid h x ≤ |c.Y x|) :
    c.smo h x = c.fold x := by
  have hf : 0 < c.wid h x := wf_pos (c.eta_pos hh) c.hl hX
  have S := (bet_spec c.h0 c.h1).1
  have sc := sin_sq_add_cos_sq c.θ
  show lens _ _ _ _ _ _ _ _ _ _ _ x = _
  unfold lens fold
  change c.P + (c.X x + c.wid h x * _ * psi _ _ (c.Y x / c.wid h x)) • c.D
    + (c.wid h x * (bet c.θ).1 (c.Y x / c.wid h x)) • c.N + (c.wid h x * (bet c.θ).2 (c.Y x / c.wid h x)) • c.B = _
  rcases le_or_gt 0 (c.Y x) with h0 | h0
  · rw [abs_of_nonneg h0] at hY ⊢
    have hs : 1 ≤ c.Y x / c.wid h x := by rwa [one_le_div hf]
    have ps : psi (bet c.θ).1 (bet c.θ).2 (c.Y x / c.wid h x) = 0 := by
      unfold psi; rw [S.right₁ _ hs, S.right₂ _ hs]; linear_combination -(c.Y x / c.wid h x)^2/2 * sc
    rw [ps, S.right₁ _ hs, S.right₂ _ hs, mul_zero, add_zero,
      show c.wid h x * (c.Y x / c.wid h x * cos c.θ) = c.Y x * cos c.θ by field_simp,
      show c.wid h x * (c.Y x / c.wid h x * sin c.θ) = c.Y x * sin c.θ by field_simp]
  · rw [abs_of_neg h0] at hY ⊢
    have hs : c.Y x / c.wid h x ≤ -1 := by rw [div_le_iff₀ hf]; linarith
    have ps : psi (bet c.θ).1 (bet c.θ).2 (c.Y x / c.wid h x) = 0 := by
      unfold psi; rw [S.left₁ _ hs, S.left₂ _ hs]; linear_combination -(c.Y x / c.wid h x)^2/2 * sc
    rw [ps, S.left₁ _ hs, S.left₂ _ hs, mul_zero, add_zero,
      show c.wid h x * (c.Y x / c.wid h x * cos c.θ) = c.Y x * cos c.θ by field_simp,
      show c.wid h x * -(c.Y x / c.wid h x * sin c.θ) = -c.Y x * sin c.θ by field_simp]

lemma smooth_smo {h : ℝ} (hh : 0 < h) {x : E2} (hX : c.X x ∈ Ioo 0 c.l) :
    ContDiffAt ℝ (⊤:ℕ∞) (c.smo h) x := by
  have S := (bet_spec c.h0 c.h1).1
  have hf : 0 < c.wid h x := wf_pos (c.eta_pos hh) c.hl hX
  have cX : ContDiffAt ℝ (⊤:ℕ∞) (fun x => ⟪c.d, x - c.p⟫_ℝ) x := contDiffAt_const.inner ℝ (contDiffAt_id.sub contDiffAt_const)
  have cY : ContDiffAt ℝ (⊤:ℕ∞) (fun x => ⟪c.e, x - c.p⟫_ℝ) x := contDiffAt_const.inner ℝ (contDiffAt_id.sub contDiffAt_const)
  have cf : ContDiffAt ℝ (⊤:ℕ∞) (fun x => wf (c.eta h) c.l ⟪c.d, x - c.p⟫_ℝ) x :=
    ContDiffAt.comp (g := wf (c.eta h) c.l) x (smoothAt_wf c.hl hX) cX
  have cf1 : ContDiffAt ℝ (⊤:ℕ∞) (fun x => wf1 (c.eta h) c.l ⟪c.d, x - c.p⟫_ℝ) x :=
    ContDiffAt.comp (g := wf1 (c.eta h) c.l) x (smoothAt_wf1 c.hl hX) cX
  have cs := cY.div cf hf.ne'
  have cp : ContDiff ℝ (⊤:ℕ∞) (psi (bet c.θ).1 (bet c.θ).2) := by
    unfold psi
    exact (((contDiff_id.pow 2).sub (S.smooth₁.pow 2)).sub (S.smooth₂.pow 2)).div_const 2
  have c0 := ContDiffAt.comp (g := psi (bet c.θ).1 (bet c.θ).2) x cp.contDiffAt cs
  have c1 := ContDiffAt.comp (g := (bet c.θ).1) x S.smooth₁.contDiffAt cs
  have c2 := ContDiffAt.comp (g := (bet c.θ).2) x S.smooth₂.contDiffAt cs
  unfold smo lens
  exact (((contDiffAt_const.add ((cX.add ((cf.mul cf1).mul c0)).smul contDiffAt_const)).add
    ((cf.mul c1).smul contDiffAt_const)).add ((cf.mul c2).smul contDiffAt_const))
end Crease

/-- `O` is a finite origami on the open set `G` -/
structure System (O : E2 → E3) (G : Set E2) (ι : Type) [Fintype ι] where
  cr : ι → Crease
  r : ℝ
  r0 : 0 < r
  r1 : r ≤ 1
  fold : ∀ i, ∀ x ∈ (cr i).dia r, O x = (cr i).fold x
  disj : ∀ i j, i ≠ j → Disjoint ((cr i).dia r) ((cr j).dia r)
  flat : ∀ x ∈ G, (∀ i, x ∉ (cr i).dia r) → (∀ i, x ≠ (cr i).p ∧ x ≠ (cr i).q) →
    ∃ (A : E2 →ₗᵢ[ℝ] E3) (b : E3), ∀ᶠ y in 𝓝 x, O y = A y + b
  vert : ∀ i j, (cr j).p ∉ (cr i).dia r ∧ (cr j).q ∉ (cr i).dia r
  K : ℝ
  lip : ∀ i, ∀ x ∈ G, ‖O x - O (cr i).p‖ ≤ K * ‖x - (cr i).p‖ ∧ ‖O x - O (cr i).q‖ ≤ K * ‖x - (cr i).q‖

end Crumple
