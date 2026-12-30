import Crumple2.Mi1
/-! # The base fold: the periodic surface and its net -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple.Mi
open Crumple Crumple.Star Casc
/-- distance to the even integers -/
def tw (t : ℝ) : ℝ := 2 * |t/2 - round (t/2)|
def par (j : ℤ) : ℝ := if Even j then 0 else 1
def sg (j : ℤ) : ℝ := if Even j then 1 else -1
lemma sg_sq (j : ℤ) : sg j * sg j = 1 := by unfold sg; split_ifs <;> norm_num
lemma sg_abs (j : ℤ) : |sg j| = 1 := by unfold sg; split_ifs <;> norm_num
lemma tw_le (t : ℝ) (z : ℤ) : tw t ≤ |t - 2*z| := by
  have := round_le (t/2) z
  have e : |t - 2*z| = 2 * |t/2 - z| := by rw [← abs_two, ← abs_mul, abs_two]; congr 1; ring
  unfold tw; linarith
lemma tw_ex (t : ℝ) : ∃ z : ℤ, tw t = |t - 2*z| := ⟨round (t/2), by
  have e : |t - 2*(round (t/2) : ℝ)| = 2 * |t/2 - round (t/2)| := by rw [← abs_two, ← abs_mul, abs_two]; congr 1; ring
  rw [e]; rfl⟩
lemma tw_lip (s t : ℝ) : |tw s - tw t| ≤ |s - t| := by
  have k : ∀ s t, tw s - tw t ≤ |s - t| := fun s t => by
    obtain ⟨z, h⟩ := tw_ex t
    have := tw_le s z; have := abs_sub_le s t (2*z); linarith
  rw [abs_le]; have := k s t; have := k t s; rw [abs_sub_comm t s] at this; constructor <;> linarith
lemma tw_ev {t : ℝ} {z : ℤ} (h : |t - 2*z| ≤ 1) : tw t = |t - 2*z| := by
  refine le_antisymm (tw_le t z) ?_
  obtain ⟨n, e⟩ := tw_ex t
  rw [e]
  by_cases q : n = z
  · rw [q]
  · have : (1:ℝ) ≤ |(n:ℝ) - z| := by have := Int.one_le_abs (sub_ne_zero.2 q); exact_mod_cast this
    have a := abs_sub_le (2*(n:ℝ)) t (2*z)
    rw [abs_sub_comm _ t, ← mul_sub, abs_mul, abs_two] at a; linarith
lemma tw_near {t : ℝ} {j : ℤ} (h : |t - j| ≤ 1) : tw t = par j + sg j * |t - j| := by
  by_cases e : Even j
  · obtain ⟨z, rfl⟩ := e
    unfold par sg; rw [if_pos ⟨z, rfl⟩, if_pos ⟨z, rfl⟩]
    have q : (((z+z : ℤ)):ℝ) = 2*z := by push_cast; ring
    rw [q] at h ⊢; rw [tw_ev h]; ring
  · obtain ⟨z, rfl⟩ := Int.not_even_iff_odd.1 e
    unfold par sg; rw [if_neg e, if_neg e]
    have q : (((2*z+1 : ℤ)):ℝ) = 2*z+1 := by push_cast; ring
    rw [q] at h ⊢; rw [abs_le] at h
    rcases le_total t (2*z+1) with c | c
    · have a : |t - 2*z| = t - 2*z := abs_of_nonneg (by linarith)
      rw [tw_ev (z := z) (by rw [a]; linarith), a, abs_of_nonpos (by linarith)]; ring
    · have a : |t - 2*((z+1:ℤ):ℝ)| = 2*z+2 - t := by push_cast; rw [abs_of_nonpos (by linarith)]; ring
      rw [tw_ev (z := z+1) (by rw [a]; linarith), a, abs_of_nonneg (by linarith)]; ring
lemma tw_nn (t : ℝ) : 0 ≤ tw t ∧ tw t ≤ 1 := by
  refine ⟨by unfold tw; positivity, ?_⟩
  have := abs_sub_round (t/2); unfold tw; linarith
variable {η H : ℝ}
/-- skew abscissa -/
def Xs (η : ℝ) (y : E2) : ℝ := y 0 - η * tw (y 1)
def KM (η H : ℝ) (y : E2) : E3 := !₂[η * Xs η y + tw (y 1), η * y 1, H * tw (Xs η y)]
def KT (η H τ : ℝ) (x : E2) : E3 := τ • KM η H (τ⁻¹ • x)
def gg (j : ℤ) : E2 ≃ₗᵢ[ℝ] E2 := if Even j then LinearIsometryEquiv.refl ℝ E2 else LinearIsometryEquiv.neg ℝ
lemma gg_a (j : ℤ) (x : E2) : gg j x = sg j • x := by unfold gg sg; split_ifs <;> simp
def g1 (j : ℤ) : ℝ ≃ₗᵢ[ℝ] ℝ := if Even j then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ
lemma g1_a (j : ℤ) (x : ℝ) : g1 j x = sg j * x := by unfold g1 sg; split_ifs <;> simp
def GG (i j : ℤ) : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrRight 2 (![g1 j, g1 j, g1 i])
lemma GG_a (i j : ℤ) (x : E3) : GG i j x = !₂[sg j * x 0, sg j * x 1, sg i * x 2] := by
  ext k; fin_cases k <;> simp [GG, g1_a]
/-- the charts -/
def AM (η H τ : ℝ) (t0 : 0 < τ) (w : ℤ × ℤ) : Sim where
  t := τ
  t0 := t0
  g := gg w.2
  a := τ • pt (w.1 + η * par w.2) w.2
  G := GG w.1 w.2
  b := τ • !₂[η * w.1 + par w.2, η * w.2, H * par w.1]
variable {τ : ℝ} (t0 : 0 < τ)
lemma AM_z (w : ℤ × ℤ) (x : E2) : (AM η H τ t0 w).z x = pt (sg w.2 * ((τ⁻¹ • x) 0 - (w.1 + η * par w.2))) (sg w.2 * ((τ⁻¹ • x) 1 - w.2)) := by
  show τ⁻¹ • gg w.2 (x - τ • pt (w.1 + η * par w.2) w.2) = _
  rw [gg_a]; ext i; fin_cases i <;> simp [pt] <;> field_simp
/-- the gauge of a vertex -/
def ga (η : ℝ) (w : ℤ × ℤ) (y : E2) : ℝ := |y 1 - w.2| + |y 0 - (w.1 + η * par w.2) - sg w.2 * (η * |y 1 - w.2|)|
lemma AM_q (w : ℤ × ℤ) (x : E2) : |((AM η H τ t0 w).z x) 1| = |(τ⁻¹ • x) 1 - w.2| ∧ qm η ((AM η H τ t0 w).z x) = sg w.2 * ((τ⁻¹ • x) 0 - (w.1 + η * par w.2) - sg w.2 * (η * |(τ⁻¹ • x) 1 - w.2|)) := by
  have a : |((AM η H τ t0 w).z x) 1| = |(τ⁻¹ • x) 1 - w.2| := by rw [AM_z]; show |sg w.2 * _| = _; rw [abs_mul, sg_abs, one_mul]
  refine ⟨a, ?_⟩
  unfold qm; rw [a, AM_z]; show sg w.2 * _ - _ = _
  linear_combination (η * |(τ⁻¹ • x) 1 - w.2|) * sg_sq w.2
lemma ga_near {w : ℤ × ℤ} {y : E2} (h : |y 1 - w.2| ≤ 1) : ga η w y = |y 1 - w.2| + |Xs η y - w.1| := by
  unfold ga Xs; rw [tw_near h]; congr 2; ring
section
variable (h : (SM η H).Val 1 1)
lemma gau_ga (w : ℤ × ℤ) (x : E2) : h.gau ((AM η H τ t0 w).z x) = ga η w (τ⁻¹ • x) := by
  obtain ⟨a, b⟩ := AM_q (η := η) (H := H) t0 w x
  rw [(gauM h _).1, a, b, abs_mul, sg_abs, one_mul]; rfl
lemma coneM (w : ℤ × ℤ) (x : E2) (hx : h.gau ((AM η H τ t0 w).z x) ≤ 1) : KT η H τ x = (AM η H τ t0 w).act h.cone x := by
  rw [gau_ga] at hx
  obtain ⟨a, b⟩ := AM_q (η := η) (H := H) t0 w x
  have z1 : ((AM η H τ t0 w).z x) 1 = sg w.2 * ((τ⁻¹ • x) 1 - w.2) := by rw [AM_z]; rfl
  have h1 : |(τ⁻¹ • x) 1 - w.2| ≤ 1 := by unfold ga at hx; exact (le_add_of_nonneg_right (abs_nonneg _)).trans hx
  rw [ga_near h1] at hx
  have h2 : |Xs η (τ⁻¹ • x) - w.1| ≤ 1 := (le_add_of_nonneg_left (abs_nonneg _)).trans hx
  have t1 := tw_near h1; have t2 := tw_near h2
  have eX : (τ⁻¹ • x) 0 - (w.1 + η * par w.2) - sg w.2 * (η * |(τ⁻¹ • x) 1 - w.2|) = Xs η (τ⁻¹ • x) - w.1 := by
    conv_rhs => unfold Xs
    rw [t1]; ring
  rw [eX] at b
  show τ • KM η H (τ⁻¹ • x) = τ • _ + τ • GG w.1 w.2 (h.cone _)
  rw [(gauM h _).2, ← smul_add]; congr 1
  rw [GG_a]; unfold KM CM; rw [a, b, z1, t1, t2, abs_mul, sg_abs, one_mul]
  have s := sg_sq w.2
  generalize Xs η (τ⁻¹ • x) = X at *
  generalize (τ⁻¹ • x) 1 = Y at *
  ext i; fin_cases i <;> simp
  · linear_combination -(η*(X - w.1)) * s
  · linear_combination -(η*(Y - w.2)) * s
  · ring
end
lemma hat1 (y : ℝ) (I : Finset ℤ) : ∑ j ∈ I, max 0 (1 - |y - j|) ≤ 1 := by
  classical
  have nn : ∀ j : ℤ, 0 ≤ max 0 (1 - |y - j|) := fun j => le_max_left _ _
  have z : ∀ j : ℤ, j ∉ ({⌊y⌋, ⌊y⌋+1} : Finset ℤ) → max 0 (1 - |y - j|) = 0 := fun j hj => by
    refine max_eq_left ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have f1 := Int.floor_le y; have f2 := Int.lt_floor_add_one y
    rcases lt_or_gt_of_ne hj.1 with c | c
    · have : (j:ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast c
      have := le_abs_self (y - j); linarith
    · have : (⌊y⌋:ℝ) + 1 + 1 ≤ j := by have : ⌊y⌋ + 1 + 1 ≤ j := by omega
                                       exact_mod_cast this
      have := neg_abs_le (y - j); linarith
  calc _ ≤ ∑ j ∈ I ∪ {⌊y⌋, ⌊y⌋+1}, max 0 (1 - |y - j|) := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun j _ _ => nn j
    _ = ∑ j ∈ ({⌊y⌋, ⌊y⌋+1} : Finset ℤ), max 0 (1 - |y - j|) := (Finset.sum_subset Finset.subset_union_right fun j _ hj => z j hj).symm
    _ = 1 := by
      rw [Finset.sum_pair (by omega)]
      have f1 := Int.floor_le y; have f2 := Int.lt_floor_add_one y
      push_cast
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring
lemma pouM (y : E2) (I : Finset (ℤ × ℤ)) : ∑ w ∈ I, max 0 (1 - ga η w y) ≤ 1 := by
  classical
  have one : ∀ w ∈ I, max 0 (1 - ga η w y) ≤ max 0 (1 - |Xs η y - w.1|) * max 0 (1 - |y 1 - w.2|) := fun w _ => by
    have p1 : 0 ≤ max 0 (1 - |Xs η y - w.1|) := le_max_left _ _
    have p2 : 0 ≤ max 0 (1 - |y 1 - w.2|) := le_max_left _ _
    refine max_le (mul_nonneg p1 p2) ?_
    by_cases c : |y 1 - w.2| ≤ 1
    · rw [ga_near c]
      have q := abs_nonneg (y 1 - w.2); have q' := abs_nonneg (Xs η y - w.1)
      by_cases c' : |Xs η y - w.1| ≤ 1
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; nlinarith
      · have := mul_nonneg p1 p2; linarith [not_le.1 c']
    · have : 1 - ga η w y ≤ 0 := by unfold ga; linarith [not_le.1 c, abs_nonneg (y 0 - (w.1 + η * par w.2) - sg w.2 * (η * |y 1 - w.2|))]
      exact this.trans (mul_nonneg p1 p2)
  calc _ ≤ ∑ w ∈ I, max 0 (1 - |Xs η y - w.1|) * max 0 (1 - |y 1 - w.2|) := Finset.sum_le_sum one
    _ ≤ ∑ w ∈ I.image Prod.fst ×ˢ I.image Prod.snd, max 0 (1 - |Xs η y - w.1|) * max 0 (1 - |y 1 - w.2|) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hw, Finset.mem_image_of_mem _ hw⟩) fun w _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
    _ = (∑ i ∈ I.image Prod.fst, max 0 (1 - |Xs η y - i|)) * ∑ j ∈ I.image Prod.snd, max 0 (1 - |y 1 - j|) := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
    _ ≤ 1 * 1 := mul_le_mul (hat1 _ _) (hat1 _ _) (Finset.sum_nonneg fun _ _ => le_max_left _ _) zero_le_one
    _ = 1 := one_mul 1
/-- neighbours -/
def nbM (w : ℤ × ℤ) : Fin 4 → ℤ × ℤ :=
  if Even w.2 then ![(w.1+1,w.2), (w.1,w.2+1), (w.1-1,w.2), (w.1,w.2-1)] else ![(w.1-1,w.2), (w.1,w.2-1), (w.1+1,w.2), (w.1,w.2+1)]
def bkM : Fin 4 → Fin 4 := ![2, 1, 0, 3]
lemma par_s (j : ℤ) : par (j+1) = 1 - par j ∧ par (j-1) = 1 - par j := by
  unfold par; constructor <;> by_cases e : Even j <;> simp [e, Int.even_add_one, Int.even_sub_one]
lemma AM_zinv (w : ℤ × ℤ) (z : E2) : (AM η H τ t0 w).zinv z = τ • (pt (w.1 + η * par w.2) w.2 + sg w.2 • z) := by
  have e : (AM η H τ t0 w).z (τ • (pt (w.1 + η * par w.2) w.2 + sg w.2 • z)) = z := by
    rw [AM_z, smul_smul, inv_mul_cancel₀ t0.ne', one_smul]
    ext i; fin_cases i <;> simp [pt, ← mul_assoc, sg_sq]
  conv_lhs => rw [← e]
  exact (AM η H τ t0 w).zinv_z _
lemma nb_eq (w : ℤ × ℤ) (v : Fin 4) : pt ((nbM w v).1 + η * par (nbM w v).2) (nbM w v).2 = pt (w.1 + η * par w.2) w.2 + sg w.2 • e4 η v ∧
    pt (w.1 + η * par w.2) w.2 = pt ((nbM w v).1 + η * par (nbM w v).2) (nbM w v).2 + sg (nbM w v).2 • e4 η (bkM v) := by
  by_cases e : Even w.2
  · have e' : ¬ Odd w.2 := Int.not_odd_iff_even.2 e
    constructor <;> fin_cases v <;> ext i <;> fin_cases i <;> simp [nbM, e, e', sg, par, Int.even_add_one, Int.even_sub_one, e4, pt, bkM] <;> ring
  · have e' : Odd w.2 := Int.not_even_iff_odd.1 e
    constructor <;> fin_cases v <;> ext i <;> fin_cases i <;> simp [nbM, e, e', sg, par, Int.even_add_one, Int.even_sub_one, e4, pt, bkM] <;> ring
/-- the net of the pattern -/
def NM {c : ℝ} (hc : (SM η H).Cls c 1 1) (c1 : 1 ≤ c⁻¹) : Net c 1 (KT η H τ) ∅ where
  W := ℤ × ℤ
  A := AM η H τ t0
  T := fun _ => SM η H
  θ' := fun _ => 1
  l' := fun _ => 1
  cb := fun _ => hc.toCB
  kind := fun _ => .inl hc
  or := fun w x => by show gg w.2 (rot x) = rot (gg w.2 x); rw [gg_a, gg_a]; ext i; fin_cases i <;> simp [rot, pt]
  nb := fun w v => nbM w v
  bk := fun _ v => bkM v
  nb_pos := fun w v _ => by
    change Fin 4 at v; show (AM η H τ t0 w).zinv (ph 1 (PM η H v)) = (AM η H τ t0 (nbM w v)).zinv 0
    rw [ph4, AM_zinv, AM_zinv, smul_zero, add_zero, (nb_eq w v).1]
  bk_real := fun _ _ _ => trivial
  bk_pos := fun w v _ => by
    change Fin 4 at v; show (AM η H τ t0 (nbM w v)).zinv (ph 1 (PM η H (bkM v))) = (AM η H τ t0 w).zinv 0
    rw [ph4, AM_zinv, AM_zinv, smul_zero, add_zero, ← (nb_eq w v).2]
  ratio := fun w v _ => by show τ ≤ c⁻¹ * τ; nlinarith
  cone := fun w x hx => coneM t0 _ w x hx
  pou := fun x I => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_)) (pouM (η := η) (τ⁻¹ • x) I)
    rw [gau_ga]
end Crumple.Mi
