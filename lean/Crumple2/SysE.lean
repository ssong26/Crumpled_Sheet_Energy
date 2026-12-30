import Crumple2.Sys
/-! # Existence of the system of strips -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

lemma Blk.gh {B b k φ : ℝ} {K : E2 → E3} {T : E2 → E2 → E2 → Prop} {n : ℕ} {R : RL} (H : Blk B b k φ K T n R) (hk : 2*B ≤ k) {i : ℕ} (hi : i ≤ n) :
    1/2 ≤ (1+b^2*(R.N i).Y)^2 + (b*(R.N i).Z)^2 ∧ (1+b^2*(R.N i).Y)^2 + (b*(R.N i).Z)^2 ≤ 1 ∧ |b*(R.N i).Z| ≤ B*b := by
  have q := H.ok.qN i hi
  have a := H.ok.Na i hi; have b' := H.ok.Nb i hi
  obtain ⟨-, -, x, -, z⟩ := H.ok.NB i hi
  simp only [Ob, pow_one, pow_zero, mul_one] at x z
  have B0 : 0 < B := by linarith [H.ok.B2]
  have k0 : 0 < k := by linarith
  have b0 := H.b0
  have e : (1+b^2*(R.N i).Y)^2 + (b*(R.N i).Z)^2 = 1 - b^2*(b^2/k^2*(R.N i).X^2) := by
    unfold bf at q; rw [a, b'] at q; linear_combination b^2*q
  have u : b^2*(b^2/k^2*(R.N i).X^2) ≤ 1/4 := by
    have h1 : (R.N i).X^2 ≤ B^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) x 2
    have h2 : B^2/k^2 ≤ 1/4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h3 : b^2 ≤ 1 := pow_le_one₀ b0.le H.b1
    calc _ = b^2*(b^2*((R.N i).X^2/k^2)) := by ring
      _ ≤ 1*(1*(B^2/k^2)) := by gcongr
      _ ≤ _ := by linarith
  have u0 : 0 ≤ b^2*(b^2/k^2*(R.N i).X^2) := by positivity
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_mul, abs_of_pos b0, mul_comm]; gcongr
lemma k_bd {B w θ l lam κ c c1 c2 N k : ℝ} (B1 : 1 ≤ B) (w0 : 0 < w) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (l1 : 1 ≤ l) (lam0 : 0 < lam) (κ0 : 1 ≤ B*κ) (κ1 : κ ≤ 1)
    (h0 : θ^2 ≤ B*(l*c)) (h0' : l*c ≤ B*θ^2) (h1 : |c1| ≤ B*θ^2) (h2 : |c2| ≤ B*θ) (hN : N = c^2+c1^2+c2^2) (hw : θ^2 ≤ w*N) (hk : k = 5*lam*N/(κ*c)) :
    0 < c ∧ 0 < N ∧ lam*l ≤ w*B*k ∧ k ≤ 15*B^4*(lam*l) := by
  have B0 : 0 < B := by linarith
  have l0 : 0 < l := by linarith
  have κ0' : 0 < κ := by by_contra h; push Not at h; nlinarith
  have c0 : 0 < c := by by_contra h; push Not at h; nlinarith [mul_nonneg B0.le (mul_nonneg l0.le (neg_nonneg.2 h)), sq_pos_of_pos θ0]
  have N0 : 0 < N := by by_contra h; push Not at h; nlinarith [mul_nonneg w0.le (neg_nonneg.2 h), sq_pos_of_pos θ0]
  have t : θ^2 ≤ θ := by nlinarith
  have cc : c ≤ B*θ := by
    have : c ≤ l*c := le_mul_of_one_le_left c0.le l1
    have : B*θ^2 ≤ B*θ := by gcongr
    linarith
  have hN' : N ≤ 3*B^2*θ^2 := by
    have a1 : c^2 ≤ (B*θ)^2 := pow_le_pow_left₀ c0.le cc 2
    have a2 : c1^2 ≤ (B*θ)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans (by gcongr)) 2
    have a3 : c2^2 ≤ (B*θ)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [hN]; linarith [mul_pow B θ 2]
  refine ⟨c0, N0, ?_, ?_⟩
  · rw [hk, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc lam*l*(κ*c) = lam*κ*(l*c) := by ring
      _ ≤ lam*1*(B*(w*N)) := mul_le_mul (by gcongr) (h0'.trans (by gcongr)) (by positivity) (by positivity)
      _ ≤ w*B*(5*lam*N) := by nlinarith [mul_pos (mul_pos lam0 B0) (mul_pos w0 N0)]
  · rw [hk, div_le_iff₀ (by positivity)]
    calc 5*lam*N ≤ 5*lam*(3*B^2*(B*(l*c))) := by gcongr; exact hN'.trans (by gcongr)
      _ = 15*B^3*lam*(l*c)*1 := by ring
      _ ≤ 15*B^3*lam*(l*c)*(B*κ) := by gcongr
      _ = _ := by ring
lemma gen_fin {B : ℝ} (B1 : 1 ≤ B) (n : ℕ) : ∃ η > 0, η ≤ 1 ∧ ∀ (ι : Type) [Fintype ι] (p : ι → ℝ × ℝ × ℝ × ℝ), Fintype.card ι ≤ n → (∀ i, okf B (p i)) →
    ∃ x : ℝ × ℝ × ℝ, (|x.1| ≤ n ∧ |x.2.1| ≤ n ∧ |x.2.2| ≤ n) ∧ ∀ i, η ≤ |af (p i) x| := by
  obtain ⟨η, h0, h1, h⟩ := gen B1 n
  refine ⟨η, h0, h1, fun ι _ p hc hp => ?_⟩
  obtain ⟨x, hx, hx'⟩ := h ((Finset.univ : Finset ι).toList.map p) (by simpa using hc) (by simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; exact hp i)
  exact ⟨x, hx, fun i => hx' _ (List.mem_map_of_mem (by simp))⟩
lemma fold_flat (F : Fold) (h : F.Lp = F.Lm) : F.φ = 0 := by
  unfold Fold.φ; rw [h, real_inner_self_eq_norm_sq, LinearIsometry.norm_map, F.hn]; simp
/-- lower bounds of the functionals of the facet normals -/
lemma nd_of {B θ b κ lam δ η a : ℝ} (B1 : 1 ≤ B) (θ0 : 0 < θ) (b0 : 0 < b) (hb : b ≤ B*θ) (κ0 : 0 < κ) (κ1 : κ ≤ 1) (lam0 : 0 < lam) (δ0 : 0 < δ) (η0 : 0 < η) (ha : η ≤ |a|) :
    lam*(δ*η) ≤ B^2 * |lam/(κ*b^2)*(δ*θ^2*a)| ∧ lam*(δ*η) ≤ B^2 * |lam/(κ*b)*(δ*θ*a)| := by
  have B0 : 0 < B := by linarith
  constructor
  · rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < lam/(κ*b^2)), abs_of_pos (by positivity : 0 < δ*θ^2)]
    have : 1 ≤ (B*θ)^2/(κ*b^2) := by
      rw [one_le_div (by positivity)]
      calc κ*b^2 ≤ 1*(B*θ)^2 := by gcongr
        _ = _ := one_mul _
    calc _ = lam*(δ*η)*1 := (mul_one _).symm
      _ ≤ lam*(δ*|a|)*((B*θ)^2/(κ*b^2)) := by gcongr
      _ = _ := by field_simp
  · rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < lam/(κ*b)), abs_of_pos (by positivity : 0 < δ*θ)]
    have : 1 ≤ B*θ/(κ*b) := by
      rw [one_le_div (by positivity)]
      calc κ*b ≤ 1*(B*θ) := by gcongr
        _ = _ := one_mul _
    calc _ = lam*(δ*η)*1*1 := by ring
      _ ≤ lam*(δ*|a|)*(B*θ/(κ*b))*B := by gcongr
      _ = _ := by field_simp

/-- the constant of the frames -/
def B1' (A : ℝ) : ℝ := 4*(24*A^6)^2
/-- the first choice of the apex vector and the frames of the rays -/
structure Pre (S : Star) (A c θ l : ℝ) (hS : S.Cls c θ l) (C1 : L5) (Fr : S.V → Sim) (φ : S.V → ℝ) : Prop where
  H : RS A θ l S.nx S.real (Qs' S c) hS.val.L C1
  hZ : 1 ≤ 24*A^2*|C1.Z|
  pt : ∀ x y z : ℝ, |x| ≤ 1/(12*A^2) → |y| ≤ 1/(12*A^2) → |z| ≤ 1/(12*A^2) → RS A θ l S.nx S.real (Qs' S c) hS.val.L ⟨0, 0, C1.X+x, C1.Y+y, C1.Z+z⟩
  κA : ∀ v, 1 ≤ A * S.κ v
  Ac : 1/c ≤ A
  t : ∀ v, (Fr v).t = S.κ v
  real : ∀ v, S.real v → 0 < φ v ∧ φ v = (hS.val.F v).φ ∧ (Fr v).g = gf (hS.val.F v).e (hS.val.F v).he ∧
    ∀ x, (Fr v).G x = x 0 • (hS.val.F v).Lp (hS.val.F v).e + (x 1 • (hS.val.F v).m + x 2 • (hS.val.F v).k)
  flat : ∀ v, ¬ S.real v → φ v = 0
  fr : ∀ v, ∀ C, RS A θ l S.nx S.real (Qs' S c) hS.val.L C → Frm (B1' A) θ l (hS.val.L (S.nx.symm v)) (hS.val.L v) (ph l (Qs' S c v)) (Casc.sp θ l C) (Fr v) (φ v)
  cx : ∀ v, ∀ x y z d : ℝ, |x| ≤ d → |y| ≤ d → |z| ≤ d → 500*A^2*d ≤ 1 →
    |((Fr v).G.symm (Casc.sp θ l ⟨0, 0, C1.X+x, C1.Y+y, C1.Z+z⟩)) 0 - ((Fr v).G.symm (Casc.sp θ l C1)) 0| ≤ ((Fr v).G.symm (Casc.sp θ l C1)) 0/100
lemma gf_e (e : E2) (he : ‖e‖ = 1) : gf e he e = pt 1 0 := by
  rw [gf_apply, real_inner_self_eq_norm_sq, he, rot_inner]; norm_num
theorem pre_ex {c : ℝ} (c0 : 0 < c) : ∃ A > 0, ∀ (θ l : ℝ) (S : Star) (hS : S.Cls c θ l), ∃ C1 Fr φ, Pre S A c θ l hS C1 Fr φ := by
  set a0 := 1/c + 32/c^5 with ha0
  have a00 : 0 < a0 := by positivity
  have hAc : 1/c ≤ a0 := by have : 0 < 32/c^5 := by positivity
                            rw [ha0]; linarith
  have hAc' : 32/c^5 ≤ a0 := by have : 0 < 1/c := by positivity
                                rw [ha0]; linarith
  clear_value a0
  refine ⟨2*(2*a0), by positivity, fun θ l S hS => ?_⟩
  obtain ⟨C0, H0⟩ := ray_sys hS c0
  have H0' := H0.mono hAc'
  obtain ⟨C1, H1, hZ⟩ := H0'.vert H0'
  have H := H1.mono2
  have hZ' : 1 ≤ 24*(2*(2*a0))^2*|C1.Z| := hZ.trans (by gcongr; linarith)
  have hAc : 1/c ≤ 2*(2*a0) := by linarith
  have hpt : ∀ x : ℝ, |x| ≤ 1/(12*(2*(2*a0))^2) → |x| ≤ 1/(12*(2*a0)^2) := fun x hx => hx.trans (by gcongr; linarith)
  have hpt : ∀ x y z : ℝ, |x| ≤ 1/(12*(2*(2*a0))^2) → |y| ≤ 1/(12*(2*(2*a0))^2) → |z| ≤ 1/(12*(2*(2*a0))^2) → RS (2*(2*a0)) θ l S.nx S.real (Qs' S c) hS.val.L ⟨0, 0, C1.X+x, C1.Y+y, C1.Z+z⟩ :=
    fun x y z h1 h2 h3 => RS.pert H1 (hpt x h1) (hpt y h2) (hpt z h3)
  have A0 := H.A0
  clear H1 hZ H0' H0 
  generalize 2*(2*a0) = A at *
  have θ0 := H.θ0
  have hfold : ∀ v, S.real v → H.fold v = hS.val.F v := fun v r => by
    unfold RS.fold Val.F; congr 1; rw [real_Q hS c0 r]
  have hr : ∀ v, S.real v → 0 < (H.fold v).φ ∧ (H.fold v).φ ≤ π - 1/A := fun v r => by
    rw [hfold v r]; obtain ⟨f1, f2⟩ := hS.fold v r
    refine ⟨lt_of_lt_of_le (by positivity) f1, f2.trans ?_⟩
    have : 1/A ≤ c := by rw [div_le_iff₀ A0]; rw [div_le_iff₀ c0] at hAc; linarith
    linarith
  have κA : ∀ v, 1 ≤ A * S.κ v := fun v => by
    have h := (hS.κ0 v).1
    rw [div_le_iff₀ c0] at hAc
    exact hAc.trans (by gcongr)
  choose Fr F1 F2 F3 F4 using fun v => H.frame v (κA v) (hS.κ0 v).2 (hr v)
  refine ⟨C1, Fr, fun v => (H.fold v).φ, ⟨H, hZ', hpt, κA, hAc, F1, fun v r => ⟨(hr v r).1, by rw [hfold v r], ?_, ?_⟩, fun v r => fold_flat _ (H.flat v r), fun v C hC => F4 v C hC, fun v x y z d hx hy hz hd1 => ?_⟩⟩
  · rw [F2]; congr 1; rw [hfold v r]
  · have := F3 v ⟨(hr v r).1, (F4 v _ H).φπ⟩
    rwa [hfold v r] at this
  · refine H.pert_c hx hy hz hd1 v (F := Fr v) (κ := 1) fun C => ?_
    have e := (F4 v _ H).lp (H.fold v).e
    rw [F2, gf_e] at e
    have := (Fr v).G.inner_map_map (Pl (-((H.fold v).φ/2)) (Crumple.pt 1 0)) ((Fr v).G.symm C)
    rw [(Fr v).G.apply_symm_apply] at this
    rw [e, this, inner3]; simp [Pl, Crumple.pt]
end Crumple
