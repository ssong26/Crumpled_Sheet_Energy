import Crumple2.HjA
import Crumple2.HjN
/-! # The vertices at the left ends of the folded creases of the bends -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple Crumple.Star Casc RL
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {H : Y.Ok M c₀ c B lam θ l hS} {K : E2 → E3} {A F : Y.J → AI} {E : S.V → E2 → E2 → Prop}
lemma Ok.pz1 (H : Y.Ok M c₀ c B lam θ l hS) {x : ℝ} (h : 1 ≤ B*x) (h' : x ≤ 2*B) : Pz (Bh B) x := by
  have B2 := H.B2; have B0 := H.B0
  have b1 := Bh_le H.B1 (k := 1) (by norm_num)
  have b3 := Bh_le H.B1 (k := 3) (by norm_num)
  have : 4*B ≤ B^3 := by nlinarith [mul_nonneg (mul_nonneg B0.le (sub_nonneg.2 B2)) (by linarith : 0 ≤ B+2)]
  rw [pow_one] at b1
  exact ⟨one_up B0 h b1, by linarith⟩
lemma Ok.pz2 (H : Y.Ok M c₀ c B lam θ l hS) {x : ℝ} (h : -1/25 ≤ x ∧ x ≤ -1/100) : Pz (Bh B) (-x) := by
  have B2 := H.B2
  have b7 := Bh_le H.B1 (k := 7) (by norm_num)
  have : (2:ℝ)^7 ≤ B^7 := pow_le_pow_left₀ (by norm_num) B2 7
  constructor <;> nlinarith [h.1, h.2]
lemma pp_up1 (U D N : L5) (g m t : ℝ) : cb 1 (pp U 0 D g N) t (cb 1 D m N) = pp U t D (g+t*m) N := by unfold cb pp; ext <;> simp only <;> ring
lemma pp_dn1 (U D N : L5) (g m t : ℝ) : cb 1 U t D = pp (pp U 0 D g N) t (cb 1 D m N) (-(g+t*m)) N := by unfold cb pp; ext <;> simp only <;> ring
lemma pp_dn0 (U D D' N : L5) (g : ℝ) : U = pp (pp U 0 D g N) 0 D' (-g) N := by unfold pp; ext <;> simp only <;> ring
set_option maxHeartbeats 1000000 in
theorem Ok.vdH (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (Q : Glu H K A F) (hE : EF Y M c₀ E) {j : Y.J} (r : rr j) :
    Nonempty (VdL True (cH B) K (ST H) (ES H E) (xH j) ((Y.A j.1).t/2) (Y.b j.1) (Y.k j.1)) ∧ ∀ x, ES H E (xH j) x → x = xW j ∨ x = xG θ l j := by
  obtain ⟨v, i, hi⟩ := j
  have R := (H.blk v).ok
  have RV := hE.rv v
  have r : (Y.R v).r i := r
  obtain ⟨p, rfl⟩ : ∃ p, i = p+1 := ⟨i-1, by
    have : i ≠ 0 := by rintro rfl; exact (H.blk v).r0 r
    omega⟩
  have h2 : p+1+1 < Y.n v := by
    by_contra k; have : p+1 = Y.n v - 1 := by omega
    rw [this] at r; exact (H.blk v).rn r
  let j : Y.J := ⟨v, ⟨p+1, hi⟩⟩
  let jm : Y.J := ⟨v, ⟨p, by omega⟩⟩
  let jp : Y.J := ⟨v, ⟨p+1+1, h2⟩⟩
  have sm : H.su jm = j := H.suj jm hi
  have sm' : H.su.symm j = jm := by rw [← sm, Equiv.symm_apply_apply]
  have spj : H.su j = jp := H.suj j h2
  have hl := H.hl3 ((H.pB (by norm_num) : B^32 ≤ B^8000).trans hL.h)
  have tb : ∀ i < Y.n v, -1/25 ≤ Y.tt θ l v i ∧ Y.tt θ l v i ≤ -1/100 := fun i hi => H.tt_bd hl v hi
  have B2 := H.B2; have B0 := H.B0
  have C8 : 8 ≤ Bh B := by
    have b3 := Bh_le H.B1 (k := 3) (by norm_num)
    have : (2:ℝ)^3 ≤ B^3 := pow_le_pow_left₀ (by norm_num) B2 3
    linarith
  -- numbers
  have g1 : ∀ i, i+1 < Y.n v → 1 ≤ B*(Y.R v).g i := fun i hi => by have := R.win i hi 0 ⟨by norm_num, le_rfl⟩; rwa [zero_mul, add_zero] at this
  have zw := H.pz1 (R.w0 (p+1) hi) (by linarith [R.wB (p+1) hi])
  have zg := H.pz1 (g1 (p+1) h2) (by linarith [R.gB (p+1) h2])
  have zg' := H.pz1 (g1 p hi) (by linarith [R.gB p hi])
  have zt := H.pz2 (tb (p+1) hi)
  have zt' := H.pz2 (tb p (by omega))
  have ze : Pz (Bh B) ((Y.R v).g p + Y.tt θ l v p * (Y.R v).m p) := by
    refine H.pz1 (R.win p hi _ ⟨(tb p (by omega)).1, by linarith [(tb p (by omega)).2]⟩) ?_
    have a := abs_le.1 (R.mB p hi); have b := tb p (by omega); have := R.gB p hi
    nlinarith [mul_nonneg (by linarith [b.2] : 0 ≤ -Y.tt θ l v p) (by linarith [a.1] : 0 ≤ (Y.R v).m p + B), mul_nonneg (by linarith [b.1] : 0 ≤ 1/25 + Y.tt θ l v p) B0.le]
  -- positions and values
  have KT : ∀ P a b, Y.T v (ph (Y.k v) P) a b → Y.K v (ph (Y.k v) P) = sp (Y.b v) (Y.k v) P → LI j P (Y.xx v P) (K (Y.xx v P)) := fun P a b t e => by
    refine ⟨rfl, ?_⟩
    have t' : Y.T v ((Y.A v).z (Y.xx v P)) ((Y.A v).z ((Y.A v).zinv a)) ((Y.A v).z ((Y.A v).zinv b)) := by unfold xx; simp only [Sim.z_zinv]; exact t
    rw [H.K_b Q t' (Rp.v1 _ _ _), H.act_xx v P e]; rfl
  have TT : ∀ P P', Y.T v (ph (Y.k v) (U j)) (ph (Y.k v) P) (ph (Y.k v) P') → TH H j (Y.xx v P) (Y.xx v P') := fun P P' t => by
    refine .inr ?_
    show Y.T v ((Y.A v).z (xH j)) ((Y.A v).z (Y.xx v P)) ((Y.A v).z (Y.xx v P'))
    rw [show (Y.A v).z (xH j) = _ from zH j]; unfold xx; simp only [Sim.z_zinv]; exact t
  have rot := fun {x y z} => (H.bs v).rot (x := x) (y := y) (z := z)
  have eHp : U jp = pp (U j) 0 (D j) ((Y.R v).g (p+1)) (N j) := R.nU (p+1) h2
  have eU : U j = pp (U jm) 0 (D jm) ((Y.R v).g p) (N' j) := R.nU p hi
  have eD : D j = cb 1 (D jm) ((Y.R v).m p) (N' j) := R.nD p hi
  have eHm : U jm = pp (U j) 0 (D j) (-(Y.R v).g p) (N' j) := by rw [eU]; exact pp_dn0 _ _ _ _ _
  have eG : g θ l j = pp (U j) (- -Y.tt θ l v (p+1)) (D j) 0 (N' j) := by
    rw [neg_neg]; show cb 1 (U j) (Y.tt θ l v (p+1)) (D j) = _; unfold cb pp; ext <;> simp only <;> ring
  have eGm : g θ l jm = pp (U j) (- -Y.tt θ l v p) (D j) (-((Y.R v).g p + Y.tt θ l v p * (Y.R v).m p)) (N' j) := by
    rw [neg_neg]; rw [eU, eD]; exact pp_dn1 _ _ _ _ _ _
  have lHp : LI j (pp (U j) 0 (D j) ((Y.R v).g (p+1)) (N j)) (xH jp) (K (xH jp)) := by rw [← eHp, Q.KH hL jp]; exact ⟨rfl, rfl⟩
  have lHm : LI j (pp (U j) 0 (D j) (-(Y.R v).g p) (N' j)) (xH jm) (K (xH jm)) := by rw [← eHm, Q.KH hL jm]; exact ⟨rfl, rfl⟩
  have lG : LI j (pp (U j) (- -Y.tt θ l v (p+1)) (D j) 0 (N' j)) (xG θ l j) (K (xG θ l j)) := by rw [← eG, Q.KG hL j]; exact ⟨rfl, rfl⟩
  have lGm : LI j (pp (U j) (- -Y.tt θ l v p) (D j) (-((Y.R v).g p + Y.tt θ l v p * (Y.R v).m p)) (N' j)) (xG θ l jm) (K (xG θ l jm)) := by rw [← eGm, Q.KG hL jm]; exact ⟨rfl, rfl⟩
  have T2 : TH H j (xH jp) (xG θ l j) := .inl ⟨(j,1), .inl rfl, .inr (.inl ⟨rfl, congrArg xH spj.symm, rfl⟩)⟩
  have T3 : TH H j (xG θ l j) (xG θ l jm) := .inl ⟨(jm,2), .inr (.inr (by rw [sm'])), .inr (.inl ⟨congrArg xH sm.symm, congrArg (xG θ l) sm.symm, rfl⟩)⟩
  have T4 : TH H j (xG θ l jm) (xH jm) := .inl ⟨(jm,1), .inr (.inl (by rw [sm'])), .inr (.inr ⟨congrArg xH sm.symm, rfl, rfl⟩)⟩
  have eW : xW j = Y.xx v (pp (U j) ((Y.R v).w (p+1)) (D j) 0 (N j)) := congrArg (Y.xx v) (pp_0 _ _ _ _ _)
  have kW := (RV.kw _ hi r).2
  have lW : LI j (pp (U j) ((Y.R v).w (p+1)) (D j) 0 (N j)) (xW j) (K (xW j)) := by
    have e0 : pp (U j) ((Y.R v).w (p+1)) (D j) 0 (N j) = pp (U j) ((Y.R v).w (p+1)) (D j) 0 (N' j) := pp_0 _ _ _ _ _
    rw [e0]
    obtain ⟨z, t⟩ := RD_tri R h2 r
    exact KT _ _ _ (rot t) kW
  have pW : ph (Y.k v) (pp (U j) ((Y.R v).w (p+1)) (D j) 0 (N' j)) = ph (Y.k v) (pp (U j) ((Y.R v).w (p+1)) (D j) 0 (N j)) := congrArg (ph (Y.k v)) (pp_0 _ _ _ _ _)
  -- the upper side
  rcases qa : (Y.R v).qa (p+1) with _ | ⟨s, h⟩ <;> rcases qb : (Y.R v).qb (p+1) with _ | ⟨s', h'⟩
  · have T1 : TH H j (xW j) (xH jp) := TT _ _ (R.ta0 _ h2 r qa)
    have T5 : TH H j (xH jm) (xW j) := TT _ _ (R.tb0 _ hi r qb)
    obtain ⟨hc, inj⟩ := hc00 C8 zw zg zt zt' ze zg'
    exact H.vdH' hL Q hE (j := j) r (p := ![xW j, xH jp, xG θ l j, xG θ l jm, xH jm]) ⟨hc, inj, fun i => by fin_cases i; exacts [lW, lHp, lG, lGm, lHm], fun i => by fin_cases i; exacts [T1, T2, T3, T4, T5], rfl, rfl⟩
  · have T1 : TH H j (xW j) (xH jp) := TT _ _ (R.ta0 _ h2 r qa)
    obtain ⟨⟨b1, b2, b3, b4⟩, t3, t4⟩ := R.tb1 _ hi r _ _ qb
    have zs' := H.pz1 b1 (by linarith); have zh' := H.pz1 b3 (by linarith)
    have T5 : TH H j (xH jm) (Y.xx v (pp (U j) s' (D j) (-h') (N' j))) := TT _ _ t3
    have T5' : TH H j (Y.xx v (pp (U j) s' (D j) (-h') (N' j))) (xW j) := TT _ _ t4
    have lB := KT _ _ _ (rot t4) (RV.kb _ (Nat.succ_pos p) hi r _ _ qb).2
    obtain ⟨hc, inj⟩ := hc01 C8 zw zg zt zt' ze zg' zs' zh'
    exact H.vdH' hL Q hE (j := j) r (p := ![xW j, xH jp, xG θ l j, xG θ l jm, xH jm, Y.xx v (pp (U j) s' (D j) (-h') (N' j))]) ⟨hc, inj, fun i => by fin_cases i; exacts [lW, lHp, lG, lGm, lHm, lB], fun i => by fin_cases i; exacts [T1, T2, T3, T4, T5, T5'], rfl, rfl⟩
  · obtain ⟨⟨a1, a2, a3, a4⟩, t1, t2⟩ := R.ta1 _ h2 r _ _ qa
    have zs := H.pz1 a1 (by linarith); have zh := H.pz1 a3 (by linarith)
    have T1 : TH H j (xW j) (Y.xx v (pp (U j) s (D j) h (N j))) := TT _ _ t1
    have T1' : TH H j (Y.xx v (pp (U j) s (D j) h (N j))) (xH jp) := TT _ _ t2
    have lA := KT _ _ _ (rot t1 |> rot) (RV.ka _ h2 r _ _ qa).2
    have T5 : TH H j (xH jm) (xW j) := TT _ _ (R.tb0 _ hi r qb)
    obtain ⟨hc, inj⟩ := hc10 C8 zw zg zt zt' ze zg' zs zh
    exact H.vdH' hL Q hE (j := j) r (p := ![xW j, Y.xx v (pp (U j) s (D j) h (N j)), xH jp, xG θ l j, xG θ l jm, xH jm]) ⟨hc, inj, fun i => by fin_cases i; exacts [lW, lA, lHp, lG, lGm, lHm], fun i => by fin_cases i; exacts [T1, T1', T2, T3, T4, T5], rfl, rfl⟩
  · obtain ⟨⟨a1, a2, a3, a4⟩, t1, t2⟩ := R.ta1 _ h2 r _ _ qa
    have zs := H.pz1 a1 (by linarith); have zh := H.pz1 a3 (by linarith)
    have T1 : TH H j (xW j) (Y.xx v (pp (U j) s (D j) h (N j))) := TT _ _ t1
    have T1' : TH H j (Y.xx v (pp (U j) s (D j) h (N j))) (xH jp) := TT _ _ t2
    have lA := KT _ _ _ (rot t1 |> rot) (RV.ka _ h2 r _ _ qa).2
    obtain ⟨⟨b1, b2, b3, b4⟩, t3, t4⟩ := R.tb1 _ hi r _ _ qb
    have zs' := H.pz1 b1 (by linarith); have zh' := H.pz1 b3 (by linarith)
    have T5 : TH H j (xH jm) (Y.xx v (pp (U j) s' (D j) (-h') (N' j))) := TT _ _ t3
    have T5' : TH H j (Y.xx v (pp (U j) s' (D j) (-h') (N' j))) (xW j) := TT _ _ t4
    have lB := KT _ _ _ (rot t4) (RV.kb _ (Nat.succ_pos p) hi r _ _ qb).2
    obtain ⟨hc, inj⟩ := hc11 C8 zw zg zt zt' ze zg' zs zh zs' zh'
    exact H.vdH' hL Q hE (j := j) r (p := ![xW j, Y.xx v (pp (U j) s (D j) h (N j)), xH jp, xG θ l j, xG θ l jm, xH jm, Y.xx v (pp (U j) s' (D j) (-h') (N' j))]) ⟨hc, inj, fun i => by fin_cases i; exacts [lW, lA, lHp, lG, lGm, lHm, lB], fun i => by fin_cases i; exacts [T1, T1', T2, T3, T4, T5, T5'], rfl, rfl⟩
end Sys
end Crumple
