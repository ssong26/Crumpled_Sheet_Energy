import Crumple2.Rel
import Crumple2.TrL
/-! # The cascade as a family of triangles with points as names, and charts at its vertices -/
open Real Set Filter Topology MeasureTheory
noncomputable section
namespace Crumple.Casc

/-- rotation about the first axis -/
def RX (φ : ℝ) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun v := !₂[v 0, cos φ * v 1 - sin φ * v 2, sin φ * v 1 + cos φ * v 2]
  invFun v := !₂[v 0, cos φ * v 1 + sin φ * v 2, -sin φ * v 1 + cos φ * v 2]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by
    have h := sin_sq_add_cos_sq φ
    ext i; fin_cases i <;> simp
    · linear_combination (v 1) * h
    · linear_combination (v 2) * h
  right_inv v := by
    have h := sin_sq_add_cos_sq φ
    ext i; fin_cases i <;> simp
    · linear_combination (v 1) * h
    · linear_combination (v 2) * h
  norm_map' v := by
    have h := sin_sq_add_cos_sq φ
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]; simp
    linear_combination (v 1 ^2 + v 2 ^2) * h
lemma RX_apply (φ : ℝ) (v : E3) : RX φ v = !₂[v 0, cos φ * v 1 - sin φ * v 2, sin φ * v 1 + cos φ * v 2] := rfl
lemma RX_sp {β : ℝ} (hβ : β ≠ 0) (φ lam : ℝ) (P Q : L5) :
    sp β lam (sb P Q) = RX φ (sp β lam (sb (rr β φ P) (rr β φ Q))) := by
  have h := sin_sq_add_cos_sq φ
  rw [RX_apply]; unfold sp sb rr
  ext i; fin_cases i <;> simp <;> field_simp
  · linear_combination -(β * (P.b - Q.b) + β^3 * (P.Y - Q.Y)) * h
  · linear_combination -(β^2 * (P.Z - Q.Z)) * h
lemma sp_it (θ l : ℝ) (hl : l ≠ 0) (J : ℕ) (P Q : L5) :
    sp θ l (up^[J] P) - sp θ l (up^[J] Q) = ((2:ℝ)^J)⁻¹ • sp (θ/2^J) ((5/3)^J*l) (sb P Q) := by
  have e1 : ((5/6:ℝ))^J = (2^J)⁻¹ * (5/3)^J := by rw [← inv_pow, ← mul_pow]; norm_num
  have e2 : ((3/40:ℝ))^J = (2^J)⁻¹ * ((2^J)⁻¹ * (2^J)⁻¹ * ((5/3)^J)⁻¹) := by
    rw [← inv_pow, ← inv_pow, ← mul_pow, ← mul_pow, ← mul_pow]; norm_num
  have e3 : ((1/8:ℝ))^J = (2^J)⁻¹ * ((2^J)⁻¹ * (2^J)⁻¹) := by rw [← inv_pow, ← mul_pow, ← mul_pow]; norm_num
  have e4 : ((1/4:ℝ))^J = (2^J)⁻¹ * (2^J)⁻¹ := by rw [← inv_pow, ← mul_pow]; norm_num
  have p : (0:ℝ) < (5/3)^J := by positivity
  unfold sp sb; ext i; fin_cases i
  · simp only [it_a', it_X, e1, e2]; simp; field_simp; ring
  · simp only [it_b, it_Y, e3]; simp; field_simp; ring
  · simp only [it_Z, e4]; simp; field_simp
lemma ph_it (l : ℝ) (J : ℕ) (P Q : L5) : ph l (up^[J] P) - ph l (up^[J] Q) = ((2:ℝ)^J)⁻¹ • ph ((5/3)^J*l) (sb P Q) := by
  have e1 : ((5/6:ℝ))^J = (2^J)⁻¹ * (5/3)^J := by rw [← inv_pow, ← mul_pow]; norm_num
  unfold ph pt sb; ext i; fin_cases i
  · simp only [it_a', e1]; simp; ring
  · simp only [it_b]; simp; ring
lemma ph_rr (β φ lam : ℝ) (P Q : L5) : ph lam (sb (rr β φ P) (rr β φ Q)) = ph lam (sb P Q) := by
  unfold ph pt sb rr; ext i; fin_cases i <;> simp

namespace Cas
variable {b l : ℝ} (S : Cas b (b^2/l^2))
/-- the surface as a function of the physical point -/
def KK (z : E2) : E3 := S.cx.map (fun v => sp b l (S.V v)) (pt (z 0 / l) (z 1))
def TT (x y z : E2) : Prop := ∃ u v w, Tr u v w ∧ (S.ok u v ∧ S.ok v w ∧ S.ok w u) ∧ x = ph l (S.V u) ∧ y = ph l (S.V v) ∧ z = ph l (S.V w)
variable {S}
lemma bc3_push {N N' : Type*} (f : N → N') (x y z : N) (α β γ : ℝ) : Finsupp.mapDomain f (bc3 x y z α β γ) = bc3 (f x) (f y) (f z) α β γ := by
  unfold bc3; simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
lemma KK_full (hl : l ≠ 0) {u v w : Vt} (h : S.cx.Full u v w) {α β γ : ℝ} (a : 0 ≤ α) (b' : 0 ≤ β) (c : 0 ≤ γ) (s : α + β + γ = 1) :
    S.KK (α • ph l (S.V u) + β • ph l (S.V v) + γ • ph l (S.V w)) = α • sp b l (S.V u) + β • sp b l (S.V v) + γ • sp b l (S.V w) :=
  (Cx.tg S.cx hl (fun v => sp b l (S.V v))).aff (x := u) (y := v) (z := w) h α β γ a b' c s
lemma KK_vert (hl : l ≠ 0) {u v w : Vt} (h : S.cx.Full u v w) : S.KK (ph l (S.V u)) = sp b l (S.V u) := by
  have := KK_full hl h (α := 1) (β := 0) (γ := 0) zero_le_one le_rfl le_rfl (by ring)
  simpa using this
lemma TT.rot {x y z : E2} (h : S.TT x y z) : S.TT y z x := by
  obtain ⟨u, v, w, f, ⟨a, b, c⟩, e1, e2, e3⟩ := h
  exact ⟨v, w, u, f.rot, ⟨b, c, a⟩, e2, e3, e1⟩
theorem tge (h0 : S.V0) (hb : 0 < b) (hl : 0 < l) : TgE S.KK S.TT := by
  have L := hl.ne'
  refine ⟨?_, ?_, ?_⟩
  · rintro x y z ⟨u, v, w, f, -, rfl, rfl, rfl⟩ α β γ a b c s
    replace f := f.full h0
    rw [KK_full L f a b c s, KK_vert L f, KK_vert L f.rot, KK_vert L f.rot.rot]
  · rintro x y z x' y' z' ⟨u, v, w, f, -, rfl, rfl, rfl⟩ ⟨u', v', w', f', -, rfl, rfl, rfl⟩ α β γ α' β' γ' a b' c s a' b'' c' s' e
    replace f := f.full h0; replace f' := f'.full h0
    have := (Cx.tg S.cx L (fun v => sp b l (S.V v))).coh f f' _ _ _ _ _ _ a b' c s a' b'' c' s' e
    have := congrArg (Finsupp.mapDomain fun v => ph l (S.V v)) this
    rwa [bc3_push, bc3_push] at this
  · rintro x y z ⟨u, v, w, f, ⟨o1, o2, o3⟩, rfl, rfl, rfl⟩
    replace f := f.full h0
    rw [KK_vert L f, KK_vert L f.rot, KK_vert L f.rot.rot]
    exact ⟨(NN_dist hb hl _ _).1 o1, (NN_dist hb hl _ _).1 o2, (NN_dist hb hl _ _).1 o3⟩

/-- chart at a vertex of row `J`; `R` are the row coordinates of the neighbours, `Q` the rays of the star -/
def mkV (h0 : S.V0) (hb : 0 < b) (hl : 0 < l) (J : ℕ) (φ : ℝ) (w : Vt) (Rw : L5) (hw : S.V w = up^[J] Rw) (𝒯 : Star) (ne : Nonempty 𝒯.V)
    (nb : 𝒯.V → Vt) (R : 𝒯.V → L5) (hR : ∀ i, S.V (nb i) = up^[J] (R i))
    (hQ : ∀ i, 𝒯.P i = sb (rr (b/2^J) φ (R i)) (rr (b/2^J) φ Rw))
    (tri : ∀ i, Tr w (nb i) (nb (𝒯.nx i)) ∧ (S.ok w (nb i) ∧ S.ok (nb i) (nb (𝒯.nx i)) ∧ S.ok (nb (𝒯.nx i)) w))
    (ar : ∀ v, 0 < (𝒯.P v).a * (𝒯.P (𝒯.nx v)).b - (𝒯.P v).b * (𝒯.P (𝒯.nx v)).a)
    (inj : ∀ u v, (𝒯.P u).a = (𝒯.P v).a → (𝒯.P u).b = (𝒯.P v).b → u = v) : VxE S.KK S.TT (ph l (S.V w)) :=
  have hz : ∀ i, Sim.zinv ⟨((2:ℝ)^J)⁻¹, by positivity, LinearIsometryEquiv.refl ℝ E2, ph l (S.V w), RX φ, sp b l (S.V w)⟩ (ph ((5/3)^J*l) (𝒯.P i)) = ph l (S.V (nb i)) := fun i => by
    show ph l (S.V w) + ((2:ℝ)^J)⁻¹ • ph ((5/3)^J*l) (𝒯.P i) = _
    rw [hQ, ph_rr, ← ph_it, hR, hw]; abel
  { A := ⟨((2:ℝ)^J)⁻¹, by positivity, LinearIsometryEquiv.refl ℝ E2, ph l (S.V w), RX φ, sp b l (S.V w)⟩
    S := 𝒯
    θ := b/2^J
    l := (5/3)^J*l
    θ0 := by positivity
    l0 := by positivity
    ne := ne
    ar := ar
    inj := inj
    aw := rfl
    bw := by obtain ⟨i⟩ := ne; exact (KK_vert hl.ne' ((tri i).1.full h0)).symm
    hq := fun i => by
      rw [hz, KK_vert hl.ne' ((tri i).1.full h0).rot]
      show _ = sp b l (S.V w) + ((2:ℝ)^J)⁻¹ • RX φ _
      rw [hQ, ← RX_sp (by positivity), ← sp_it _ _ hl.ne', hR, hw]; abel
    tri := fun i => by rw [hz, hz]; exact ⟨_, _, _, (tri i).1, (tri i).2, rfl, rfl, rfl⟩ }
end Cas
end Crumple.Casc
