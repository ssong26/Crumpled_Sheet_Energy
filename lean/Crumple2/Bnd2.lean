import Crumple2.Bnd
import Crumple2.Mir
/-! # The symmetric bend as a coherent family of triangles, and its vertices -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple.Casc
open Vt

/-- all we need to know about a cascade -/
structure BD (c b l : ℝ) (S : Cas b (b^2/l^2)) : Prop where
  b0 : 0 < b
  l1 : 1 ≤ l
  h0 : S.V0
  ht : Ht S
  tw : ∀ (M : ℕ) u, bk M u → Tw M b l (S.V u) (S.V (mu M u))
  hV : ∃ s, ∀ j i, S.V (Vt.A (j+1) i) = VV b (b^2/l^2) s (Vt.A (j+1) i)
  pl : S.Pla
  x0 : S.xA' 0 = 1/8
  vq : ∀ w v, EdV w v → 7 ≤ rk w → S.Vq c (rw' w) w
lemma BD.vd {c b l : ℝ} {S : Cas b (b^2/l^2)} (D : BD c b l S) (w v : Vt) (e : EdV w v) (h : 7 ≤ rk w) :
    Nonempty (Vd c S.KK S.TT S.Ed (ph l (S.V w)) (2^(rw' w))⁻¹ (b/2^(rw' w)) ((5/3)^(rw' w)*l)) := (D.vq w v e h).vd

/-- reflection of space, linear part -/
def rln (n : E3) (hn : ‖n‖ = 1) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun x := x - (2 * ⟪n, x⟫_ℝ) • n
  invFun x := x - (2 * ⟪n, x⟫_ℝ) • n
  map_add' x y := by rw [inner_add_right]; module
  map_smul' c x := by rw [inner_smul_right, RingHom.id_apply]; module
  left_inv x := by
    have : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
    simp only [inner_sub_right, inner_smul_right, this]; module
  right_inv x := by
    have : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
    simp only [inner_sub_right, inner_smul_right, this]; module
  norm_map' x := by
    have := rflS_dist hn 0 x 0
    unfold rflS at this; simpa using this
/-- the symmetry of the bend -/
def SM (M b : ℝ) : Sim := ⟨1, one_pos, rf2, pt 0 (2*M), rln (Cas.nrm (b*M)) (Cas.nrm_norm _), (2 * (sin (b*M)/b)) • Cas.nrm (b*M)⟩
lemma SM_ro (M b : ℝ) : (SM M b).Ro := rf2_rot
lemma SM_zinv (M b : ℝ) (y : E2) : (SM M b).zinv y = rflP M y := by
  show pt 0 (2*M) + rf2 ((1:ℝ) • y) = _
  ext i; fin_cases i <;> simp [rf2, rflP, pt]; ring
lemma SM_act (M b : ℝ) (y : E3) : (SM M b).b + (SM M b).t • (SM M b).G y = rflS (Cas.nrm (b*M)) (sin (b*M)/b) y := by
  show (2 * (sin (b*M)/b)) • Cas.nrm (b*M) + (1:ℝ) • (y - (2 * ⟪Cas.nrm (b*M), y⟫_ℝ) • Cas.nrm (b*M)) = _
  unfold rflS; module
lemma rflS_rflS {n : E3} (hn : ‖n‖ = 1) (d : ℝ) (x : E3) : rflS n d (rflS n d x) = x := by
  have : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  unfold rflS; rw [inner_sub_right, inner_smul_right, this]; module

namespace Cas
variable {c b l : ℝ} {S : Cas b (b^2/l^2)}
/-- the lower triangles -/
def TL (S : Cas b (b^2/l^2)) (M : ℕ) (x y z : E2) : Prop := ∃ u v w, Tr u v w ∧ (S.ok u v ∧ S.ok v w ∧ S.ok w u) ∧
  ((S.V u).b ≤ 2*M-1 ∧ (S.V v).b ≤ 2*M-1 ∧ (S.V w).b ≤ 2*M-1) ∧ x = ph l (S.V u) ∧ y = ph l (S.V v) ∧ z = ph l (S.V w)
/-- all triangles of the bend -/
def TB (S : Cas b (b^2/l^2)) (M : ℕ) (x y z : E2) : Prop := S.TL M x y z ∨ S.TL M (rflP M z) (rflP M y) (rflP M x)
def KB (S : Cas b (b^2/l^2)) (M : ℕ) (z : E2) : E3 := S.bend M (pt (z 0 / l) (z 1))
def EL (S : Cas b (b^2/l^2)) (M : ℕ) (x y : E2) : Prop := ∃ u v, EdV u v ∧ ((S.V u).b ≤ 2*M-1 ∧ (S.V v).b ≤ 2*M-1) ∧ x = ph l (S.V u) ∧ y = ph l (S.V v)
def EB (S : Cas b (b^2/l^2)) (M : ℕ) (x y : E2) : Prop := S.EL M x y ∨ S.EL M (rflP M x) (rflP M y)

lemma dom_a (D : BD c b l S) {z : E2} (h : z ∈ S.dom) : S.xA' 0 ≤ z 0 ∧ z 0 < 69/32 := by
  obtain ⟨⟨h1, j, hj⟩, -⟩ := h
  obtain ⟨s, hV⟩ := D.hV
  exact ⟨h1, hj.trans_lt ((((((S.o6 j).trans (S.o1 j)).trans (S.o2 j)).trans (S.o3 j)).trans (S.o4 j)).trans (S.xA_lt hV j))⟩
lemma full_dom {u v w : Vt} (h : S.cx.Full u v w) {α β γ : ℝ} (a : 0 ≤ α) (b' : 0 ≤ β) (c' : 0 ≤ γ) (s : α + β + γ = 1) : α • S.p u + β • S.p v + γ • S.p w ∈ S.dom := by
  obtain ⟨i, hi⟩ := (h α β γ a b' c' s).1
  have := S.cx.cover; rw [this]; exact mem_iUnion.2 ⟨i, hi⟩
lemma ph_p (hl : l ≠ 0) {u v w : Vt} (α β γ : ℝ) : pt ((α • ph l (S.V u) + β • ph l (S.V v) + γ • ph l (S.V w)) 0 / l) ((α • ph l (S.V u) + β • ph l (S.V v) + γ • ph l (S.V w)) 1) =
    α • S.p u + β • S.p v + γ • S.p w := by
  ext i; fin_cases i
  · simp [ph, pt, p]; field_simp
  · simp [ph, pt, p]
lemma rflP_comb (M : ℝ) {α β γ : ℝ} (s : α + β + γ = 1) (x y z : E2) : rflP M (α • x + β • y + γ • z) = α • rflP M x + β • rflP M y + γ • rflP M z := by
  obtain rfl : α = 1 - β - γ := by linarith
  ext i; fin_cases i <;> simp [rflP, pt]; ring
lemma rflS_comb (n : E3) (d : ℝ) {α β γ : ℝ} (s : α + β + γ = 1) (x y z : E3) : rflS n d (α • x + β • y + γ • z) = α • rflS n d x + β • rflS n d y + γ • rflS n d z := by
  obtain rfl : α = 1 - β - γ := by linarith
  unfold rflS; simp only [inner_add_right, inner_smul_right]; module
/-- below the axis of symmetry the bend is the cascade -/
lemma KB_low {M : ℕ} {z : E2} (h : z 0 < l * (69/32)) (l0 : 0 < l) (h1 : z 1 ≤ M) : S.KB M z = S.KK z := by
  unfold KB bend mext
  rw [ite_eq_left (show (pt (z 0/l) (z 1)) 1 ≤ (M:ℝ) from h1)]; unfold Ψ
  rw [ite_eq_left (show (pt (z 0/l) (z 1)) 0 < 69/32 by show z 0 / l < _; rw [div_lt_iff₀ l0]; linarith)]; rfl
lemma KB_sym (D : BD c b l S) {M : ℕ} (hM : 0 < M) {z : E2} (h : l/8 ≤ z 0) : S.KB M (rflP M z) = rflS (nrm (b*M)) (sin (b*M)/b) (S.KB M z) := by
  have l0 : 0 < l := by linarith [D.l1]
  obtain ⟨s, hV⟩ := D.hV
  have n1 := nrm_norm (b*M)
  have e : pt ((rflP M z) 0 / l) ((rflP M z) 1) = rflP M (pt (z 0/l) (z 1)) := rfl
  unfold KB bend; rw [e]
  set w := pt (z 0/l) (z 1)
  have w0 : S.xA' 0 ≤ w 0 := by rw [D.x0]; show 1/8 ≤ z 0/l; rw [le_div_iff₀ l0]; linarith
  have r1 : (rflP M w) 1 = 2*M - w 1 := rfl
  rcases lt_trichotomy (w 1) M with k | k | k
  · unfold mext; rw [ite_eq_right (by rw [r1]; linarith), ite_eq_left k.le, rflP_rflP]
  · have e2 : rflP M w = w := by rw [← pt_eta w]; show pt (w 0) (2*M - w 1) = _; rw [k]; congr 1; ring
    rw [e2]; unfold mext; rw [ite_eq_left k.le]
    exact (rflS_fix (S.line_plane' hV D.pl D.b0 hM w0 k)).symm
  · unfold mext; rw [ite_eq_left (by rw [r1]; linarith), ite_eq_right (not_le.2 k), rflS_rflS n1]
lemma ph_tw {M : ℕ} {u : Vt} (h : Tw M b l (S.V u) (S.V (mu M u))) : ph l (S.V (mu M u)) = rflP M (ph l (S.V u)) := by
  unfold ph rflP; rw [h.1, h.2.1]; rfl
/-- values of the bend on a lower triangle -/
lemma KB_tri (D : BD c b l S) {M : ℕ} (hM : 2 ≤ M) {u v w : Vt} (f : Tr u v w) (hh : (S.V u).b ≤ 2*M-1 ∧ (S.V v).b ≤ 2*M-1 ∧ (S.V w).b ≤ 2*M-1)
    {α β γ : ℝ} (a : 0 ≤ α) (b' : 0 ≤ β) (c' : 0 ≤ γ) (s : α + β + γ = 1) :
    S.KB M (α • ph l (S.V u) + β • ph l (S.V v) + γ • ph l (S.V w)) = α • sp b l (S.V u) + β • sp b l (S.V v) + γ • sp b l (S.V w) := by
  have l0 : 0 < l := by linarith [D.l1]
  have M1 : (1:ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have F := f.full D.h0
  set z := α • ph l (S.V u) + β • ph l (S.V v) + γ • ph l (S.V w) with hz
  have dz := dom_a D (full_dom F a b' c' s)
  rw [← ph_p l0.ne' α β γ, ← hz, D.x0] at dz
  have dz0 : l/8 ≤ z 0 := by have := dz.1; change 1/8 ≤ z 0/l at this; rw [le_div_iff₀ l0] at this; linarith
  have dz1 : z 0 < l*(69/32) := by have := dz.2; change z 0/l < _ at this; rw [div_lt_iff₀ l0] at this; linarith
  have z1 : z 1 = α * (S.V u).b + β * (S.V v).b + γ * (S.V w).b := by simp [hz, ph, pt]
  rcases le_or_gt (z 1) M with k | k
  · rw [KB_low dz1 l0 k, KK_full l0.ne' F a b' c' s]
  · -- the triangle is above the axis
    have hi : (M:ℝ) ≤ (S.V u).b ∧ (M:ℝ) ≤ (S.V v).b ∧ (M:ℝ) ≤ (S.V w).b := by
      refine (noStr D.ht f (n := M) (by omega)).resolve_left fun ⟨h1, h2, h3⟩ => ?_
      have := mul_le_mul_of_nonneg_left h1 a; have := mul_le_mul_of_nonneg_left h2 b'; have := mul_le_mul_of_nonneg_left h3 c'
      have : z 1 ≤ (α + β + γ) * M := by rw [z1]; linarith
      rw [s, one_mul] at this; linarith
    obtain ⟨t, k1, k2, k3⟩ := tr_mu D.ht f hM ⟨M1.trans hi.1, M1.trans hi.2.1, M1.trans hi.2.2⟩ hh
    have t1 := D.tw M u k1; have t2 := D.tw M v k2; have t3 := D.tw M w k3
    have e : rflP M z = γ • ph l (S.V (mu M w)) + β • ph l (S.V (mu M v)) + α • ph l (S.V (mu M u)) := by
      rw [ph_tw t1, ph_tw t2, ph_tw t3, hz, rflP_comb M s]; abel
    have g := S.KB_sym D (M := M) (by omega) (z := rflP M z) dz0
    rw [rflP_rflP] at g
    rw [g, KB_low (z := rflP M z) dz1 l0 (by show 2*M - z 1 ≤ M; linarith), e, KK_full l0.ne' (t.full D.h0) c' b' a (by linarith), rflS_comb _ _ (by linarith),
      t1.2.2, t2.2.2, t3.2.2]
    simp only [rflS_rflS (nrm_norm (b*M))]; abel
lemma TL_TT {M : ℕ} {x y z : E2} (h : S.TL M x y z) : S.TT x y z := by
  obtain ⟨u, v, w, f, o, -, e⟩ := h; exact ⟨u, v, w, f, o, e⟩
lemma TL_v (D : BD c b l S) {M : ℕ} (hM : 2 ≤ M) {x y z : E2} (h : S.TL M x y z) : S.KB M x = S.KK x ∧ S.KB M y = S.KK y ∧ S.KB M z = S.KK z ∧
    l/8 ≤ x 0 ∧ l/8 ≤ y 0 ∧ l/8 ≤ z 0 := by
  have l0 : 0 < l := by linarith [D.l1]
  have key : ∀ {x y z : E2}, S.TL M x y z → S.KB M x = S.KK x ∧ l/8 ≤ x 0 := by
    rintro x y z ⟨u, v, w, f, o, hh, rfl, rfl, rfl⟩
    have F := f.full D.h0
    constructor
    · rw [KK_vert l0.ne' F]; have := KB_tri D hM f hh (α := 1) (β := 0) (γ := 0) zero_le_one le_rfl le_rfl (by norm_num); simpa using this
    · have := (dom_a D (full_dom F (α := 1) (β := 0) (γ := 0) zero_le_one le_rfl le_rfl (by norm_num))).1
      rw [D.x0] at this; simp [p, pt] at this; show l/8 ≤ l * (S.V u).a; nlinarith
  have r : ∀ {x y z : E2}, S.TL M x y z → S.TL M y z x := by
    rintro x y z ⟨u, v, w, f, ⟨o1, o2, o3⟩, ⟨h1, h2, h3⟩, rfl, rfl, rfl⟩; exact ⟨v, w, u, f.rot, ⟨o2, o3, o1⟩, ⟨h2, h3, h1⟩, rfl, rfl, rfl⟩
  exact ⟨(key h).1, (key (r h)).1, (key (r (r h))).1, (key h).2, (key (r h)).2, (key (r (r h))).2⟩
lemma TL_rot {M : ℕ} {x y z : E2} (h : S.TL M x y z) : S.TL M y z x := by
  obtain ⟨u, v, w, f, ⟨o1, o2, o3⟩, ⟨h1, h2, h3⟩, rfl, rfl, rfl⟩ := h; exact ⟨v, w, u, f.rot, ⟨o2, o3, o1⟩, ⟨h2, h3, h1⟩, rfl, rfl, rfl⟩
lemma TB_rot {M : ℕ} {x y z : E2} (h : S.TB M x y z) : S.TB M y z x := by
  rcases h with h | h
  · exact .inl (TL_rot h)
  · exact .inr (TL_rot (TL_rot h))
lemma TB_sym {M : ℕ} {x y z : E2} (h : S.TB M x y z) : S.TB M (rflP M z) (rflP M y) (rflP M x) := by
  rcases h with h | h
  · right; rwa [rflP_rflP, rflP_rflP, rflP_rflP]
  · exact .inl h
lemma bc3_rev {N : Type*} (x y z : N) (α β γ : ℝ) : bc3 z y x γ β α = bc3 x y z α β γ := by unfold bc3; abel
lemma coh_mir (M : ℝ) {x y z x' y' z' : E2} (h : Coh (rflP M z) (rflP M y) (rflP M x) (rflP M z') (rflP M y') (rflP M x')) : Coh x y z x' y' z' := by
  intro α β γ α' β' γ' a b c s a' b' c' s' e
  have e' := congrArg (rflP M) e
  rw [rflP_comb M s, rflP_comb M s'] at e'
  have k := h γ β α γ' β' α' c b a (by linarith) c' b' a' (by linarith) (by rw [← add_rotate, add_comm (α • _)] at *; convert e' using 1 <;> abel)
  have k' := congrArg (Finsupp.mapDomain (rflP M)) k
  rw [bc3_push, bc3_push] at k'; simp only [rflP_rflP] at k'
  rwa [bc3_rev x y z, bc3_rev x' y' z'] at k'
/-- all triangles of the bend are coherent -/
theorem TB_coh (D : BD c b l S) {M : ℕ} (hM : 2 ≤ M) {x y z x' y' z' : E2} (h : S.TB M x y z) (h' : S.TB M x' y' z') : Coh x y z x' y' z' := by
  have l0 : 0 < l := by linarith [D.l1]
  have M2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  have G := tge D.h0 D.b0 l0
  have A : ∀ {x y z x' y' z'}, S.TL M x y z → S.TL M x' y' z' → Coh x y z x' y' z' := fun h h' => G.coh (TL_TT h) (TL_TT h')
  have B : ∀ {x y z x' y' z'}, S.TL M x y z → S.TL M (rflP M z') (rflP M y') (rflP M x') → Coh x y z x' y' z' := by
    intro x y z x' y' z' h h'
    obtain ⟨u, v, w, f, o, hh, rfl, rfl, rfl⟩ := h
    obtain ⟨u', v', w', f', o', hh', e1, e2, e3⟩ := h'
    rcases noStr D.ht f (n := 1) le_rfl with k | k
    · rcases noStr D.ht f' (n := 1) le_rfl with k' | k'
      · -- far apart
        have g : ∀ {p : E2} {q : Vt}, rflP M p = ph l (S.V q) → (S.V q).b ≤ ((1:ℕ):ℝ) → 3 ≤ p 1 := fun {p q} e h => by
          have := congrArg (fun z : E2 => z 1) e; change 2*M - p 1 = (S.V q).b at this; push_cast at h; linarith
        have g1 := g e1 k'.1; have g2 := g e2 k'.2.1; have g3 := g e3 k'.2.2
        have q : ∀ q : Vt, (S.V q).b ≤ ((1:ℕ):ℝ) → ph l (S.V q) 1 - 2 < 0 := fun q h => by show (S.V q).b - 2 < 0; push_cast at h; linarith
        have t : ∀ {q : E2}, q 1 - 2 < 0 → Tch (fun x => -(x 1 - 2)) 0 0 q := fun h => ⟨by linarith, fun h' => by linarith⟩
        have t' : ∀ {q : E2}, 3 ≤ q 1 → Tch (fun x => (x 1 - 2)) 0 0 q := fun h => ⟨by linarith, fun h' => by linarith⟩
        exact (sep (cd_af 1 2) 0 0 (t' g3) (t' g2) (t' g1) (t (q _ k.1)) (t (q _ k.2.1)) (t (q _ k.2.2))).symm
      · -- the upper one is also a lower one
        obtain ⟨t, k1, k2, k3⟩ := tr_mu D.ht f' hM (by push_cast at k'; exact k') hh'
        have r : ∀ {p : E2} {q : Vt}, rflP M p = ph l (S.V q) → bk M q → p = ph l (S.V (mu M q)) := fun {p q} e h => by
          rw [ph_tw (D.tw M _ h), ← e, rflP_rflP]
        rw [r e1 k1, r e2 k2, r e3 k3]
        have F := (Cx.tg S.cx l0.ne' (fun v => sp b l (S.V v))).coh (f.full D.h0) (t.full D.h0)
        intro α β γ α' β' γ' a b c s a' b' c' s' e
        have := congrArg (Finsupp.mapDomain fun v => ph l (S.V v)) (F _ _ _ _ _ _ a b c s a' b' c' s' e)
        rwa [bc3_push, bc3_push] at this
    · -- the lower one is also an upper one
      obtain ⟨t, k1, k2, k3⟩ := tr_mu D.ht f hM (by push_cast at k; exact k) hh
      refine coh_mir M ?_
      rw [e1, e2, e3, ← ph_tw (D.tw M _ k1), ← ph_tw (D.tw M _ k2), ← ph_tw (D.tw M _ k3)]
      have F := (Cx.tg S.cx l0.ne' (fun v => sp b l (S.V v))).coh (t.full D.h0) (f'.full D.h0)
      intro α β γ α' β' γ' a b c s a' b' c' s' e
      have := congrArg (Finsupp.mapDomain fun v => ph l (S.V v)) (F _ _ _ _ _ _ a b c s a' b' c' s' e)
      rwa [bc3_push, bc3_push] at this
  rcases h with h | h <;> rcases h' with h' | h'
  · exact A h h'
  · exact B h h'
  · exact (B h' h).symm
  · exact coh_mir M (A h h')
theorem TB_tge (D : BD c b l S) {M : ℕ} (hM : 2 ≤ M) : TgE (S.KB M) (S.TB M) := by
  have l0 : 0 < l := by linarith [D.l1]
  have G := tge D.h0 D.b0 l0
  have n1 := nrm_norm (b*M)
  have af : ∀ {x y z}, S.TL M x y z → ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 → S.KB M (α • x + β • y + γ • z) = α • S.KB M x + β • S.KB M y + γ • S.KB M z := by
    intro x y z h α β γ a b' c' s
    obtain ⟨e1, e2, e3, -⟩ := TL_v D hM h
    obtain ⟨u, v, w, f, o, hh, rfl, rfl, rfl⟩ := h
    have F := f.full D.h0
    rw [KB_tri D hM f hh a b' c' s, e1, e2, e3, KK_vert l0.ne' F, KK_vert l0.ne' F.rot, KK_vert l0.ne' F.rot.rot]
  have ed : ∀ {x y z}, S.TL M x y z → ‖S.KB M x - S.KB M y‖ = ‖x - y‖ ∧ ‖S.KB M y - S.KB M z‖ = ‖y - z‖ ∧ ‖S.KB M z - S.KB M x‖ = ‖z - x‖ := by
    intro x y z h
    obtain ⟨e1, e2, e3, -⟩ := TL_v D hM h
    rw [e1, e2, e3]; exact G.ed (TL_TT h)
  have M0 : 0 < M := by omega
  have sy : ∀ {p : E2}, l/8 ≤ (rflP M p) 0 → S.KB M p = rflS (nrm (b*M)) (sin (b*M)/b) (S.KB M (rflP M p)) := fun {p} h => by
    have := S.KB_sym D M0 h; rwa [rflP_rflP] at this
  refine ⟨?_, fun h h' => TB_coh D hM h h', ?_⟩
  · rintro x y z (h | h) α β γ a b' c' s
    · exact af h α β γ a b' c' s
    · obtain ⟨-, -, -, g1, g2, g3⟩ := TL_v D hM h
      have e := rflP_comb M s x y z
      have g : l/8 ≤ (rflP M (α • x + β • y + γ • z)) 0 := by
        change l/8 ≤ x 0 at g3; change l/8 ≤ y 0 at g2; change l/8 ≤ z 0 at g1
        show l/8 ≤ α * x 0 + β * y 0 + γ * z 0
        have := mul_le_mul_of_nonneg_left g3 a; have := mul_le_mul_of_nonneg_left g2 b'; have := mul_le_mul_of_nonneg_left g1 c'
        have : (α + β + γ) * (l/8) ≤ α * x 0 + β * y 0 + γ * z 0 := by linarith
        rwa [s, one_mul] at this
      rw [sy g, sy g1, sy g2, sy g3, e, ← rflS_comb _ _ s]
      congr 1
      have := af h γ β α c' b' a (by linarith)
      rw [show α • rflP M x + β • rflP M y + γ • rflP M z = γ • rflP M z + β • rflP M y + α • rflP M x by abel, this]; abel
  · rintro x y z (h | h)
    · exact ed h
    · obtain ⟨-, -, -, g1, g2, g3⟩ := TL_v D hM h
      obtain ⟨d1, d2, d3⟩ := ed h
      have rd : ∀ p q : E2, ‖rflP M p - rflP M q‖ = ‖p - q‖ := fun p q => by
        rw [← SM_zinv M b, ← SM_zinv M b, Sim.zinv_dist]; exact one_mul _
      rw [rd] at d1 d2 d3
      rw [sy g1, sy g2, sy g3, rflS_dist n1, rflS_dist n1, rflS_dist n1]
      exact ⟨by rw [norm_sub_rev, d2, norm_sub_rev], by rw [norm_sub_rev, d1, norm_sub_rev], by rw [norm_sub_rev, d3, norm_sub_rev]⟩
end Cas
end Crumple.Casc
