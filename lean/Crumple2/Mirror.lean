import Crumple2.CascLim
/-! # Reflection: from the lower half of a bend to the whole symmetric bend -/
open Real Set Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace Crumple

/-- reflection of the paper in the line `y = M` -/
def rflP (M : ℝ) (z : E2) : E2 := pt (z 0) (2*M - z 1)
/-- reflection of space in the plane `{x : ⟪n, x⟫ = d}`, `‖n‖ = 1` -/
def rflS (n : E3) (d : ℝ) (x : E3) : E3 := x - (2 * (⟪n, x⟫_ℝ - d)) • n

lemma rflP_rflP (M : ℝ) (z : E2) : rflP M (rflP M z) = z := by
  ext i; fin_cases i <;> simp [rflP, pt]
lemma rflS_dist {n : E3} (hn : ‖n‖ = 1) (d : ℝ) (x y : E3) : ‖rflS n d x - rflS n d y‖ = ‖x - y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have e : rflS n d x - rflS n d y = (x - y) - (2 * ⟪n, x - y⟫_ℝ) • n := by
    unfold rflS; rw [inner_sub_right]; module
  rw [e, norm_sub_sq_real, norm_smul, hn, inner_smul_right, real_inner_comm, mul_one, Real.norm_eq_abs, sq_abs]; ring
lemma rflS_fix {n : E3} {d : ℝ} {x : E3} (h : ⟪n, x⟫_ℝ = d) : rflS n d x = x := by
  unfold rflS; rw [h, sub_self, mul_zero, zero_smul, sub_zero]

/-- extension by reflection -/
def mext (M : ℝ) (n : E3) (d : ℝ) (U : E2 → E3) (z : E2) : E3 := if z 1 ≤ M then U z else rflS n d (U (rflP M z))

theorem mext_lip {M : ℝ} {n : E3} {d a l : ℝ} (hn : ‖n‖ = 1) {U : E2 → E3} {c : ℝ} (hc : c ≤ M)
    (hU : ∀ x y : E2, a ≤ x 0 → c ≤ x 1 → x 1 ≤ M → a ≤ y 0 → c ≤ y 1 → y 1 ≤ M → ‖U y - U x‖ ≤ ‖Dl l (y - x)‖)
    (hp : ∀ x : E2, a ≤ x 0 → x 1 = M → ⟪n, U x⟫_ℝ = d) {x y : E2}
    (hx : a ≤ x 0) (hx1 : c ≤ x 1) (hx2 : x 1 ≤ 2*M - c) (hy : a ≤ y 0) (hy1 : c ≤ y 1) (hy2 : y 1 ≤ 2*M - c) :
    ‖mext M n d U y - mext M n d U x‖ ≤ ‖Dl l (y - x)‖ := by
  have r0 : ∀ z : E2, rflP M z 0 = z 0 := fun z => rfl
  have r1 : ∀ z : E2, rflP M z 1 = 2*M - z 1 := fun z => rfl
  have rD : ∀ z w : E2, ‖Dl l (rflP M z - rflP M w)‖ = ‖Dl l (z - w)‖ := fun z w => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [Dl_norm, Dl_norm]; simp only [PiLp.sub_apply, r0, r1]; ring
  have mix : ∀ x y : E2, a ≤ x 0 → c ≤ x 1 → x 1 ≤ M → a ≤ y 0 → M < y 1 → y 1 ≤ 2*M - c →
      ‖rflS n d (U (rflP M y)) - U x‖ ≤ ‖Dl l (y - x)‖ := by
    intro x y hx h1 h2 hy h3 h4
    let t := (M - x 1) / (y 1 - x 1)
    have p : 0 < y 1 - x 1 := by linarith
    have t0 : 0 ≤ t := div_nonneg (by linarith) p.le
    have t1 : t ≤ 1 := (div_le_one p).2 (by linarith)
    let w : E2 := x + t • (y - x)
    have w1 : w 1 = M := by show x 1 + t * (y 1 - x 1) = _; rw [div_mul_cancel₀ _ p.ne']; ring
    have w0 : a ≤ w 0 := by
      show _ ≤ x 0 + t * (y 0 - x 0)
      have := Casc.Cas.cv (sub_nonneg.2 t1) t0 (by ring) hx hy
      linarith
    have k1 := hU x w hx h1 h2 w0 (w1 ▸ hc) w1.le
    have k2 := hU w (rflP M y) w0 (w1 ▸ hc) w1.le hy (by rw [r1]; linarith) (by rw [r1]; linarith)
    have fw : rflP M w = w := by
      rw [← pt_eta w]; show pt (w 0) (2*M - w 1) = _; rw [w1]; congr 1; ring
    have k3 : ‖rflS n d (U (rflP M y)) - U w‖ ≤ ‖Dl l (y - w)‖ := by
      have : ‖rflS n d (U (rflP M y)) - U w‖ = ‖U (rflP M y) - U w‖ := by
        conv_lhs => rw [← rflS_fix (hp w w0 w1)]
        exact rflS_dist hn _ _ _
      rw [this, ← rD y w, fw]; exact k2
    have e1 : w - x = t • (y - x) := by simp [w]
    have e2 : y - w = (1 - t) • (y - x) := by simp only [w, sub_smul, one_smul]; abel
    rw [e1, map_smul, norm_smul, Real.norm_of_nonneg t0] at k1
    rw [e2, map_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t1)] at k3
    have := norm_add_le (rflS n d (U (rflP M y)) - U w) (U w - U x)
    rw [sub_add_sub_cancel] at this
    linarith
  unfold mext
  split_ifs with h h' h'
  · exact hU x y hx hx1 h' hy hy1 h
  · rw [norm_sub_rev, ← norm_neg (Dl l _), ← map_neg, neg_sub]
    exact mix y x hy hy1 h hx (not_le.1 h') hx2
  · exact mix x y hx hx1 h' hy (not_le.1 h) hy2
  · rw [rflS_dist hn, ← rD]
    exact hU _ _ hx (by rw [r1]; linarith) (by rw [r1]; linarith) hy (by rw [r1]; linarith) (by rw [r1]; linarith)

namespace Casc.Cas
variable {b l : ℝ} {s : ℕ → V4} (S : Cas b (b^2/l^2)) (hV : ∀ j i, S.V (Vt.A (j+1) i) = VV b (b^2/l^2) s (Vt.A (j+1) i))

/-- unit normal of the plane through the cylinder axis at angle `f`; the axis is `(·, 0, 1/b)` -/
def nrm (f : ℝ) : E3 := !₂[0, cos f, sin f]
lemma nrm_norm (f : ℝ) : ‖nrm f‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [nrm]
lemma nrm_inner (f : ℝ) (x : E3) : ⟪nrm f, x⟫_ℝ = cos f * x 1 + sin f * x 2 := by
  simp [nrm, PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma sp_ring (hb : b ≠ 0) (r f a y X : ℝ) : sp b l (ring b r f a y X) = !₂[l * a + b^2/l * X, r * sin f / b, (1 - r * cos f)/b] := by
  unfold sp ring; ext k; fin_cases k <;> simp <;> field_simp <;> ring

/-- images of the bulk vertices lie on the planes through the axis -/
lemma plane_vert (hb : b ≠ 0) (j i : ℕ) : 
    ⟪nrm (b * ((2*i+1)/2^j)), sp b l (VV b (b^2/l^2) s (Vt.A j i))⟫_ℝ = sin (b * ((2*i+1)/2^j)) / b ∧
    ⟪nrm (b * ((2*i+1)/2^j)), sp b l (VV b (b^2/l^2) s (Vt.A' j i))⟫_ℝ = sin (b * ((2*i+1)/2^j)) / b ∧
    ⟪nrm (b * ((2*i)/2^j)), sp b l (VV b (b^2/l^2) s (Vt.B j i))⟫_ℝ = sin (b * ((2*i)/2^j)) / b ∧
    ⟪nrm (b * ((2*i)/2^j)), sp b l (VV b (b^2/l^2) s (Vt.B' j i))⟫_ℝ = sin (b * ((2*i)/2^j)) / b := by
  have key : ∀ (f : ℝ) (Q : L5), onp b f Q → ⟪nrm f, sp b l Q⟫_ℝ = sin f / b := by
    intro f Q h
    rw [nrm_inner]; unfold onp at h; unfold sp
    show cos f * (Q.b + b^2 * Q.Y) + sin f * (b * Q.Z) = _
    rw [eq_div_iff hb]; linear_combination h
  have bj : b / 2^j ≠ 0 := by positivity
  have e1 : b * ((2*i+1)/2^j) = (2*i+1) * (b/2^j) := by ring
  have e2 : b * ((2*i)/2^j) = (2*i) * (b/2^j) := by ring
  rw [e1, e2]
  exact ⟨key _ _ (onp_it _ _ j _ (onp_ring bj _ _ _ _ _)), key _ _ (onp_it _ _ j _ (onp_ring bj _ _ _ _ _)),
    key _ _ (onp_it _ _ j _ (onp_ring bj _ _ _ _ _)), key _ _ (onp_it _ _ j _ (onp_ring bj _ _ _ _ _))⟩

/-- the bulk vertices lie on the planes through the axis -/
def Pla : Prop := ∀ j i : ℕ,
    ⟪nrm (b * ((2*i+1)/2^j)), sp b l (S.V (Vt.A' j i))⟫_ℝ = sin (b * ((2*i+1)/2^j)) / b ∧
    ⟪nrm (b * ((2*i)/2^(j+1))), sp b l (S.V (Vt.B (j+1) i))⟫_ℝ = sin (b * ((2*i)/2^(j+1))) / b ∧
    ⟪nrm (b * ((2*i)/2^j)), sp b l (S.V (Vt.B' j i))⟫_ℝ = sin (b * ((2*i)/2^j)) / b
variable (pl : S.Pla)

lemma sp_lp (θ l t : ℝ) (u w : L5) : sp θ l (lp t u w) = (1-t) • sp θ l u + t • sp θ l w := by
  unfold sp lp; ext k; fin_cases k <;> simp <;> ring

lemma _root_.Crumple.Casc.LD.pla {S : Cas0 b (b^2/l^2)} (h : S.V = VV b (b^2/l^2) s) (hb : b ≠ 0) (D : LD S) : D.cas.Pla := by
  have fin : ∀ (n : E3) (c t : ℝ) (u w : L5), ⟪n, sp b l u⟫_ℝ = c → ⟪n, sp b l w⟫_ℝ = c → ⟪n, sp b l (lp t u w)⟫_ℝ = c := by
    intro n c t u w h h'; rw [sp_lp, inner_add_right, inner_smul_right, inner_smul_right, h, h']; ring
  have P := plane_vert (l := l) (s := s) hb
  rw [← h] at P
  intro j i
  rcases j with _ | j
  · refine ⟨fin _ _ _ _ _ (P 0 i).2.1 ?_, (P 1 i).2.2.1, fin _ _ _ _ _ (P 0 i).2.2.2 ?_⟩
    · have := (P 1 (2*i+1)).2.2.1
      rwa [show (2*((2*i+1:ℕ):ℝ))/2^1 = (2*i+1)/2^0 by push_cast; ring] at this
    · have := (P 1 (2*i)).2.2.1
      rwa [show (2*((2*i:ℕ):ℝ))/2^1 = (2*i)/2^0 by push_cast; ring] at this
  · exact ⟨(P _ i).2.1, (P _ i).2.2.1, (P _ i).2.2.2⟩

include pl in
/-- the whole line at integer height is mapped into the symmetry plane -/
lemma line_plane (hb : 0 < b) {M : ℕ} (hM : 0 < M) {z : E2} (hz : z ∈ S.dom) (h1 : z 1 = M) :
    ⟪nrm (b * M), S.Φ z⟫_ℝ = sin (b * M) / b := by
  have hq : ∀ j m : ℕ, ((m:ℕ):ℝ)/2^j = M → ⟪nrm (b * M), sp b l (S.V (q j m))⟫_ℝ = sin (b * M) / b := by
    intro j m h
    have e := Nat.div_add_mod m 2
    unfold q; split_ifs with h0
    · have := (pl j (m/2)).2.2
      have k : (2*((m/2:ℕ):ℝ)) = m := by rw [h0] at e; exact_mod_cast e
      rwa [k, h] at this
    · have := (pl j (m/2)).1
      have k : (2*((m/2:ℕ):ℝ)+1) = m := by rw [show m % 2 = 1 by omega] at e; exact_mod_cast e
      rwa [k, h] at this
  rw [S.dom_eq] at hz
  obtain ⟨⟨j, m, i⟩, hz⟩ := mem_iUnion.1 hz
  have e := (S.st_mem j m i i.2 z).1 hz
  -- the strip above the line, in the same slab
  let m' := M * 2^j
  have p : 0 < m' := by positivity
  obtain ⟨n, hn⟩ : ∃ n, m' = n + 1 := ⟨m' - 1, by omega⟩
  have hh : ((n+1:ℕ):ℝ)/2^j = M := by rw [← hn]; simp [m']
  have hl : lo j (n+1) = M := by rw [← hh, lines]; rfl
  have mo := S.st_mono j m i.2
  obtain ⟨k, hk, hz'⟩ := S.st_cover j (n+1) (z := z) (mo.1.trans e.1) (e.2.1.trans mo.2) (by rw [hl, h1]) (by
    rw [h1, ← hl]; show (2*((n+1:ℕ):ℝ))/2^(j+1) ≤ (2*((n+1+1:ℕ):ℝ))/2^(j+1); gcongr; omega)
  have hc := S.Φ_crease ⟨j, n+1, k, hk⟩ List.mem_cons_self hz' (by
    refine Eq.trans ?_ (S.st_lo j (n+1) k hk (z 0)).symm; rw [hl, h1])
  have E1 : ∀ x : ℕ, 2 * (x:ℝ) / 2^(j+1) = x/2^j := fun x => (lines j x).symm
  have hB : ⟪nrm (b * M), sp b l (S.V (Vt.B (j+1) (n+1)))⟫_ℝ = sin (b * M) / b := by
    have := (pl j (n+1)).2.1; rwa [E1, hh] at this
  have hB' : ⟪nrm (b * M), sp b l (S.V (Vt.B' (j+1) (n+1)))⟫_ℝ = sin (b * M) / b := by
    have := (pl (j+1) (n+1)).2.2; rwa [E1, hh] at this
  have hB2 : ⟪nrm (b * M), sp b l (S.V (Vt.B (j+1+1) (2*(n+1))))⟫_ℝ = sin (b * M) / b := by
    have := (pl (j+1) (2*(n+1))).2.1
    have e2 : 2 * ((2*(n+1):ℕ):ℝ) / 2^(j+1+1) = M := by rw [← hh, pow_succ, pow_succ]; push_cast; field_simp
    rwa [e2] at this
  have fin : ∀ (c : Vt × Vt) (t : ℝ), ⟪nrm (b * M), sp b l (S.V c.1)⟫_ℝ = sin (b * M) / b → ⟪nrm (b * M), sp b l (S.V c.2)⟫_ℝ = sin (b * M) / b →
      ⟪nrm (b * M), (1 - t) • sp b l (S.V c.1) + t • sp b l (S.V c.2)⟫_ℝ = sin (b * M) / b := by
    intro c t h h'; rw [inner_add_right, inner_smul_right, inner_smul_right, h, h']; ring
  rw [hc]
  refine fin _ _ ?_ ?_
  all_goals
    have hk4 : k < 4 := hk
    interval_cases k
  exacts [hq j (n+1) hh, hB, hB', hB', hB, hB', hB2, hB2]

include hV pl in
/-- same for the cascade continued by the cylinder -/
lemma line_plane' (hb : 0 < b) {M : ℕ} (hM : 0 < M) {z : E2} (h0 : S.xA' 0 ≤ z 0) (h1 : z 1 = M) :
    ⟪nrm (b * M), S.Ψ z⟫_ℝ = sin (b * M) / b := by
  have pM : (0:ℝ) < M := by exact_mod_cast hM
  unfold Ψ; split_ifs with h
  · obtain ⟨j, hj⟩ := (((S.xA_lim hV).comp (tendsto_add_atTop_nat 1)).eventually (lt_mem_nhds h)).exists
    exact S.line_plane pl hb hM ⟨⟨h0, j+1, (hj.trans (S.o5 j)).le⟩, by rw [h1]; linarith⟩ h1
  · rw [nrm_inner]; unfold cyl arc; rw [h1, ite_eq_right (not_le.2 pM)]
    show cos (b*M) * (sin (b*M)/b) + sin (b*M) * ((1 - cos (b*M))/b) = _
    ring

/-- the complete symmetric bend: plate, cascade ending in an arc of total angle `2 M b`, plate -/
def bend (M : ℕ) : E2 → E3 := mext M (nrm (b * M)) (sin (b * M) / b) S.Ψ

include hV pl in
theorem bend_lip (hb : 0 < b) (hl : 0 < l) {M : ℕ} (hM : 0 < M) {x y : E2} (hx : S.xA' 0 ≤ x 0) (hx1 : -3 ≤ x 1) (hx2 : x 1 ≤ 2*M + 3)
    (hy : S.xA' 0 ≤ y 0) (hy1 : -3 ≤ y 1) (hy2 : y 1 ≤ 2*M + 3) : ‖S.bend M y - S.bend M x‖ ≤ ‖Dl l (y - x)‖ :=
  mext_lip (c := -3) (nrm_norm _) (by have : (0:ℝ) < M := by exact_mod_cast hM
                                      linarith)
    (fun x y a1 a2 _ b1 b2 _ => S.Ψ_lip hV hb hl a1 a2 b1 b2) (fun x a1 a2 => S.line_plane' hV pl hb hM a1 a2)
    hx hx1 (by linarith) hy hy1 (by linarith)
end Casc.Cas
end Crumple
#print axioms Crumple.Casc.Cas.bend_lip
#print axioms Crumple.mext_lip
#print axioms Crumple.Casc.Cas.plane_vert
