import Crumple2.Nbr
/-! # Neighbouring rungs of neighbouring blocks -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

/-- the coordinates `s`, `h` of a point on the plate, relative to a rung -/
def sP (k : ℝ) (z : E2) : ℝ := z 0/k - 1/8
def hP (k : ℝ) (U D : L5) (z : E2) : ℝ := z 1 - U.b - sP k z * D.b
lemma plP_pp {b k ψ : ℝ} (z : E2) {U D : L5} (hU : ∃ h, U = cb (1/8) (pl 1 0) h (gN b ψ)) (hD : ∃ d, D = eN d (gN b ψ)) :
    plP b k ψ z = pp U (sP k z) D (hP k U D z) (gN b ψ) := by
  obtain ⟨h, rfl⟩ := hU; obtain ⟨d, rfl⟩ := hD
  rw [plP_rung z (h := h) (d := d) rfl rfl]; unfold hP sP; congr 1
  unfold eN cb pl gN; simp
/-- a point of the crease on the plate -/
lemma cb_plP {b k ψ : ℝ} (k0 : k ≠ 0) (t : ℝ) {U D : L5} (hU : ∃ h, U = cb (1/8) (pl 1 0) h (gN b ψ)) (hD : ∃ d, D = eN d (gN b ψ)) :
    cb 1 U t D = plP b k ψ (ph k (cb 1 U t D)) := by
  obtain ⟨h, rfl⟩ := hU; obtain ⟨d, rfl⟩ := hD
  unfold plP eN cb pl gN ph pt; ext <;> simp <;> field_simp
lemma num_h {B lam w hU s d : ℝ} (B2 : 2 ≤ B) (hl : B^20 ≤ lam) (h1 : lam ≤ 40*B^5*w) (h2 : w ≤ B^6*lam) (hs : |s| ≤ B^5+1) (hd' : |d| ≤ B) (hU' : |hU| ≤ B) :
    1 ≤ w - hU - s*d ∧ w - hU - s*d ≤ B^16*lam ∧ 0 < w - hU := by
  have B0 : 0 < B := by linarith
  have B1 : 1 ≤ B := by linarith
  have p : ∀ {n m : ℕ}, n ≤ m → B^n ≤ B^m := fun h => pow_le_pow_right₀ B1 h
  have a : |s*d| ≤ 2*B^6 := by
    rw [abs_mul]
    calc _ ≤ (B^5+1)*B := by gcongr
      _ = B^6 + B := by ring
      _ ≤ B^6 + B^6 := by gcongr; simpa using p (show 1 ≤ 6 by norm_num)
      _ = _ := by ring
  have b : B ≤ B^6 := by simpa using p (show 1 ≤ 6 by norm_num)
  have a' := abs_le.1 a; have c := abs_le.1 hU'
  have w1 : 4*B^6 ≤ w := by
    have : 40*B^5*(4*B^6) ≤ 40*B^5*w := by
      calc _ = 160*B^11 := by ring
        _ ≤ 2^9*B^11 := by gcongr; norm_num
        _ ≤ B^9*B^11 := by gcongr
        _ = B^20 := by ring
        _ ≤ _ := hl.trans h1
    exact le_of_mul_le_mul_left this (by positivity)
  have b6 : 1 ≤ B^6 := one_le_pow₀ B1
  have lb : B^6 ≤ lam := (p (by norm_num)).trans hl
  have lam0 : 0 < lam := by linarith
  refine ⟨by linarith [a'.2, c.2], ?_, by linarith [c.2]⟩
  calc _ ≤ 4*B^6*lam := by nlinarith [a'.1, c.1]
    _ ≤ 2^2*B^6*lam := by gcongr; norm_num
    _ ≤ B^2*B^6*lam := by gcongr
    _ = B^8*lam := by ring
    _ ≤ _ := by gcongr <;> first | exact B1 | norm_num
namespace Sys.Ok
variable {S : Star} {Y : Sys S} {M : ℕ} {c₀ c B lam θ l : ℝ} {hS : S.Cls c θ l} (H : Y.Ok M c₀ c B lam θ l hS)
include H
lemma oC (v : S.V) : lam • Casc.sp θ l Y.C = (Y.A v).t • (Y.A v).G (Casc.sp (Y.b v) (Y.k v) (Y.o θ l v)) := by
  have t0 := (Y.A v).t0.ne'
  unfold Sys.o; rw [oL_sp t0 (H.blk v).b0.ne' (H.k0 v).ne', map_smul, smul_smul, (Y.A v).G.apply_symm_apply, H.lmE]; congr 1; field_simp
/-- the power of a point in two frames -/
lemma pow_eq {v v' : S.V} {P P' : L5} {x : E2} {y : E3} (h : Li (Y.A v) (Y.b v) (Y.k v) P x y) (h' : Li (Y.A v') (Y.b v') (Y.k v') P' x y) :
    (Y.A v).t^2*Y.b v^2 * NN (Y.b v^2) (Y.b v^2/Y.k v^2) P (Y.o θ l v) = (Y.A v').t^2*Y.b v'^2 * NN (Y.b v'^2) (Y.b v'^2/Y.k v'^2) P' (Y.o θ l v') := by
  rw [← h.q (H.k0 v).ne' rfl rfl (H.fr v).a (H.oC v), ← h'.q (H.k0 v').ne' rfl rfl (H.fr v').a (H.oC v')]
lemma pow0 {v v' : S.V} {P P' : L5} {x : E2} {y : E3} (h : Li (Y.A v) (Y.b v) (Y.k v) P x y) (h' : Li (Y.A v') (Y.b v') (Y.k v') P' x y)
    (z : NN (Y.b v'^2) (Y.b v'^2/Y.k v'^2) P' (Y.o θ l v') = 0) : NN (Y.b v^2) (Y.b v^2/Y.k v^2) P (Y.o θ l v) = 0 := by
  have e := H.pow_eq h h'
  rw [z, mul_zero] at e
  exact (mul_eq_zero.1 e).resolve_left (by have := (Y.A v).t0; have := (H.blk v).b0; positivity)
lemma pow1 {v v' : S.V} {P P' : L5} {x : E2} {y : E3} (h : Li (Y.A v) (Y.b v) (Y.k v) P x y) (h' : Li (Y.A v') (Y.b v') (Y.k v') P' x y)
    (z : lam^2 ≤ 27*B^5 * -NN (Y.b v'^2) (Y.b v'^2/Y.k v'^2) P' (Y.o θ l v')) : lam^2 ≤ B^16 * -NN (Y.b v^2) (Y.b v^2/Y.k v^2) P (Y.o θ l v) := by
  have e := H.pow_eq h h'
  have B0 := H.B0; have B1 := H.B1; have lam0 := H.lam0
  have t0 := (Y.A v).t0; have t0' := (Y.A v').t0; have b0 := (H.blk v).b0; have b0' := (H.blk v').b0
  have θ0 := H.rs.θ0
  set n := NN (Y.b v^2) (Y.b v^2/Y.k v^2) P (Y.o θ l v)
  set n' := NN (Y.b v'^2) (Y.b v'^2/Y.k v'^2) P' (Y.o θ l v')
  have p : 0 < -n' := by by_contra c; push Not at c; nlinarith [mul_nonneg (pow_pos B0 5).le (neg_nonneg.2 c), pow_pos lam0 2]
  have r : (Y.A v).t * Y.b v ≤ B^3*((Y.A v').t * Y.b v') := by
    have h1 : (Y.A v).t ≤ B*(Y.A v').t := (H.fr v).t1.trans (H.fr v').t0
    have h2 : Y.b v ≤ B*(B*Y.b v') := (H.bθ2 v).trans (by gcongr; exact H.bθ1 v')
    calc _ ≤ (B*(Y.A v').t)*(B*(B*Y.b v')) := by gcongr
      _ = _ := by ring
  have r2 : (Y.A v).t^2*Y.b v^2 ≤ B^6*((Y.A v').t^2*Y.b v'^2) := by
    calc _ = ((Y.A v).t * Y.b v)^2 := by ring
      _ ≤ (B^3*((Y.A v').t * Y.b v'))^2 := by gcongr
      _ = _ := by ring
  have q0 : 0 < (Y.A v).t^2*Y.b v^2 := by positivity
  have k : -n' ≤ B^6 * -n := by
    refine le_of_mul_le_mul_left (a := (Y.A v).t^2*Y.b v^2) ?_ q0
    calc _ ≤ B^6*((Y.A v').t^2*Y.b v'^2)*-n' := by gcongr
      _ = _ := by linear_combination B^6*e
  have pn : 0 < -n := by by_contra c; push Not at c; nlinarith [mul_nonneg (pow_pos B0 6).le (neg_nonneg.2 c)]
  calc lam^2 ≤ 27*B^5*-n' := z
    _ ≤ 2^5*B^5*(B^6*-n) := by gcongr; norm_num
    _ ≤ B^5*B^5*(B^6*-n) := by gcongr; exact H.B2
    _ = _ := by ring
/-- crease points of the first rung of a block lie on the lower plate, of the last rung on the upper plate -/
lemma Li0 (v : S.V) (t : ℝ) : Li (Y.A v) (Y.b v) (Y.k v) (cb 1 ((Y.R v).U 0) t ((Y.R v).D 0)) (Y.xx v (cb 1 ((Y.R v).U 0) t ((Y.R v).D 0))) (hS.val.L (S.nx.symm v) (Y.xx v (cb 1 ((Y.R v).U 0) t ((Y.R v).D 0)))) := by
  have R := H.blk v
  have h := Li_plate (H.k0 v).ne' R.b0.ne' (H.fr v).a (H.fr v).lm (Y.xx v (cb 1 ((Y.R v).U 0) t ((Y.R v).D 0)))
  unfold xx at h ⊢
  rw [Sim.z_zinv, ← cb_plP (H.k0 v).ne' t (R.N0 ▸ R.U0) (R.N0 ▸ R.D0)] at h
  exact h
lemma Lin (v : S.V) (t : ℝ) : Li (Y.A v) (Y.b v) (Y.k v) (cb 1 ((Y.R v).U (Y.n v-1)) t ((Y.R v).D (Y.n v-1))) (Y.xx v (cb 1 ((Y.R v).U (Y.n v-1)) t ((Y.R v).D (Y.n v-1)))) (hS.val.L v (Y.xx v (cb 1 ((Y.R v).U (Y.n v-1)) t ((Y.R v).D (Y.n v-1))))) := by
  have R := H.blk v
  have h := Li_plate (H.k0 v).ne' R.b0.ne' (H.fr v).a (H.fr v).lp (Y.xx v (cb 1 ((Y.R v).U (Y.n v-1)) t ((Y.R v).D (Y.n v-1))))
  unfold xx at h ⊢
  rw [Sim.z_zinv, ← cb_plP (H.k0 v).ne' t (R.Nn ▸ R.Un) (R.Nn ▸ R.Dn)] at h
  exact h
/-- a crease point near the edge of the hole -/
lemma cz (v : S.V) {i : ℕ} (hi : i < Y.n v) {t : ℝ} (t0 : -1/25 ≤ t) (t1 : t ≤ 0) :
    Y.k v/20 ≤ (ph (Y.k v) (cb 1 ((Y.R v).U i) t ((Y.R v).D i))) 0 ∧ (ph (Y.k v) (cb 1 ((Y.R v).U i) t ((Y.R v).D i))) 0 ≤ Y.k v/8 ∧ |(ph (Y.k v) (cb 1 ((Y.R v).U i) t ((Y.R v).D i))) 1| ≤ 2*B := by
  have R := (H.blk v).ok
  have k0 := H.k0 v
  have e0 : (ph (Y.k v) (cb 1 ((Y.R v).U i) t ((Y.R v).D i))) 0 = Y.k v*(1/8+t) := by simp [ph, pt, cb, R.Ua i hi, R.Da i hi]
  have e1 : (ph (Y.k v) (cb 1 ((Y.R v).U i) t ((Y.R v).D i))) 1 = ((Y.R v).U i).b + t*((Y.R v).D i).b := by simp [ph, pt, cb]
  have u := (H.UB v hi).2.1; have d := (H.DB v hi).2.1
  simp only [Ob, pow_one, pow_zero, mul_one] at u d
  rw [e0, e1]
  refine ⟨by nlinarith, by nlinarith, (abs_add_le _ _).trans ?_⟩
  rw [abs_mul]
  have : |t| * |((Y.R v).D i).b| ≤ 1*B := mul_le_mul (by rw [abs_le]; constructor <;> linarith) d (abs_nonneg _) zero_le_one
  linarith
lemma hl80 (hl : B^20 ≤ lam) : 80*B^5 ≤ lam := by
  have B0 := H.B0
  calc _ ≤ 2^7*B^5 := by gcongr; norm_num
    _ ≤ B^7*B^5 := by gcongr; exact H.B2
    _ = B^12 := by ring
    _ ≤ B^20 := H.pB (by norm_num)
    _ ≤ _ := hl
/-- the first rung of the next block above the last one -/
lemma bd_up (hl : B^20 ≤ lam) (v : S.V) {t : ℝ} (t0 : -1/25 ≤ t) (t1 : t ≤ 0) : ∃ s h, |s| ≤ B^16 ∧ 1 ≤ h ∧ h ≤ B^16*lam ∧ 0 < s*((Y.R v).D (Y.n v-1)).b + h ∧
    Li (Y.A v) (Y.b v) (Y.k v) (pp ((Y.R v).U (Y.n v-1)) s ((Y.R v).D (Y.n v-1)) h ((Y.R v).N (Y.n v)))
      (Y.xx (S.nx v) (cb 1 ((Y.R (S.nx v)).U 0) t ((Y.R (S.nx v)).D 0))) (hS.val.L v (Y.xx (S.nx v) (cb 1 ((Y.R (S.nx v)).U 0) t ((Y.R (S.nx v)).D 0)))) := by
  have R := H.blk v
  have n1 := R.n1
  obtain ⟨z0, z0', z1⟩ := H.cz (S.nx v) (i := 0) (H.blk (S.nx v)).n1 t0 t1
  have h := H.adj_up (H.hl80 hl) v z0 z0' z1
  set x := Y.xx (S.nx v) (cb 1 ((Y.R (S.nx v)).U 0) t ((Y.R (S.nx v)).D 0)) with hx
  have hx' : (Y.A (S.nx v)).zinv (ph (Y.k (S.nx v)) (cb 1 ((Y.R (S.nx v)).U 0) t ((Y.R (S.nx v)).D 0))) = x := rfl
  rw [hx'] at h
  have L := Li_plate (H.k0 v).ne' R.b0.ne' (H.fr v).a (H.fr v).lp x
  rw [plP_pp _ (R.Nn ▸ R.Un) (R.Nn ▸ R.Dn), ← R.Nn] at L
  have hs : |sP (Y.k v) ((Y.A v).z x)| ≤ B^5+1 := by unfold sP; exact (abs_sub _ _).trans (add_le_add h.2 (by rw [abs_of_pos (by norm_num)]; norm_num))
  have u := (H.UB v (i := Y.n v-1) (by omega)).2.1; have d := (H.DB v (i := Y.n v-1) (by omega)).2.1
  simp only [Ob, pow_one, pow_zero, mul_one] at u d
  obtain ⟨n1, n2, n3⟩ := num_h H.B2 hl h.1.1 h.1.2 hs d u
  refine ⟨_, _, hs.trans ?_, n1, n2, by linarith, L⟩
  have : (1:ℝ) ≤ B^5 := one_le_pow₀ H.B1
  calc B^5+1 ≤ 2*B^5 := by linarith
    _ ≤ B*B^5 := by gcongr; exact H.B2
    _ = B^6 := by ring
    _ ≤ _ := H.pB (by norm_num)
/-- the last rung of a block below the first one of the next block -/
lemma bd_dn (hl : B^20 ≤ lam) (v : S.V) {t : ℝ} (t0 : -1/25 ≤ t) (t1 : t ≤ 0) : ∃ s h, |s| ≤ B^16 ∧ 1 ≤ h ∧ h ≤ B^16*lam ∧ 0 < h - s*((Y.R (S.nx v)).D 0).b ∧
    Li (Y.A (S.nx v)) (Y.b (S.nx v)) (Y.k (S.nx v)) (pp ((Y.R (S.nx v)).U 0) s ((Y.R (S.nx v)).D 0) (-h) ((Y.R (S.nx v)).N 0))
      (Y.xx v (cb 1 ((Y.R v).U (Y.n v-1)) t ((Y.R v).D (Y.n v-1)))) (hS.val.L v (Y.xx v (cb 1 ((Y.R v).U (Y.n v-1)) t ((Y.R v).D (Y.n v-1))))) := by
  have R := H.blk (S.nx v)
  have n1 := R.n1
  obtain ⟨z0, z0', z1⟩ := H.cz v (i := Y.n v-1) (by have := (H.blk v).n1; omega) t0 t1
  have h := H.adj_dn (H.hl80 hl) v z0 z0' z1
  set x := Y.xx v (cb 1 ((Y.R v).U (Y.n v-1)) t ((Y.R v).D (Y.n v-1))) with hx
  have hx' : (Y.A v).zinv (ph (Y.k v) (cb 1 ((Y.R v).U (Y.n v-1)) t ((Y.R v).D (Y.n v-1)))) = x := rfl
  rw [hx'] at h
  have L := Li_plate (H.k0 (S.nx v)).ne' R.b0.ne' (H.fr (S.nx v)).a (H.fr (S.nx v)).lm x
  rw [plP_pp _ (R.N0 ▸ R.U0) (R.N0 ▸ R.D0), ← R.N0, Equiv.symm_apply_apply] at L
  have hs : |sP (Y.k (S.nx v)) ((Y.A (S.nx v)).z x)| ≤ B^5+1 := by unfold sP; exact (abs_sub _ _).trans (add_le_add h.2 (by rw [abs_of_pos (by norm_num)]; norm_num))
  have u := (H.UB (S.nx v) (i := 0) (by omega)).2.1; have d := (H.DB (S.nx v) (i := 0) (by omega)).2.1
  simp only [Ob, pow_one, pow_zero, mul_one] at u d
  obtain ⟨n1, n2, n3⟩ := num_h (hU := -((Y.R (S.nx v)).U 0).b) (d := -((Y.R (S.nx v)).D 0).b) H.B2 hl h.1.1 h.1.2 hs (by rwa [abs_neg]) (by rwa [abs_neg])
  refine ⟨_, _, hs.trans ?_, n1, n2, by linarith, ?_⟩
  · have : (1:ℝ) ≤ B^5 := one_le_pow₀ H.B1
    calc B^5+1 ≤ 2*B^5 := by linarith
      _ ≤ B*B^5 := by gcongr; exact H.B2
      _ = B^6 := by ring
      _ ≤ _ := H.pB (by norm_num)
  · convert L using 2; unfold hP; ring
end Sys.Ok
end Crumple
