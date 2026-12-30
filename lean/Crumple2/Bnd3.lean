import Crumple2.Bnd2
/-! # The vertices of the symmetric bend -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple.Casc
open Vt
namespace Cas
variable {c b l : ℝ} {S : Cas b (b^2/l^2)}

lemma ed_mu0 (H : Ht S) {u v : Vt} (h : eV u v) {M : ℕ} (hM : 2 ≤ M) (h1 : 2 ≤ (S.V u).b ∨ 2 ≤ (S.V v).b)
    (h2 : (S.V u).b ≤ 2*M-1 ∧ (S.V v).b ≤ 2*M-1) : bk M u ∧ bk M v ∧ EdV (mu M u) (mu M v) := by
  have pN : ∀ j, 2^(j+1)*M = 2*(2^j*M) := fun j => by rw [pow_succ]; ring
  have eM : (2*(M:ℝ)-1) = ((2*M-1 : ℕ):ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have qN : ∀ j, 2^j*(2*M-1) + 2^j = 2*(2^j*M) := fun j => by rw [← Nat.mul_succ, show (2*M-1).succ = 2*M by omega]; ring
  have p0 : ∀ j, 1 ≤ 2^j := fun j => Nat.one_le_two_pow
  have t2 : (2:ℝ) = ((2:ℕ):ℝ) := by norm_num
  rw [eM] at h2; rw [t2] at h1
  obtain ⟨g1, g2⟩ := h2
  have c1 : ∀ j, ¬ ((2:ℕ):ℝ) ≤ (S.V (C j)).b := fun j h => by have := (H.C j).2; push_cast at h; linarith
  have c2 : ¬ ((2:ℕ):ℝ) ≤ (S.V C').b := fun h => by have := H.C'.2; push_cast at h; linarith
  have c3 : ¬ ((2:ℕ):ℝ) ≤ (S.V P').b := fun h => by have := H.P'.2; push_cast at h; linarith
  have c4 : ¬ ((2:ℕ):ℝ) ≤ (S.V A'').b := fun h => by have := H.A''.2; push_cast at h; linarith
  have c5 : ∀ j, ¬ ((2:ℕ):ℝ) ≤ (S.V (P j)).b := fun j h => by have := (PE (S := S) j).1.2; push_cast at h; linarith
  have c6 : ∀ j, ¬ ((2:ℕ):ℝ) ≤ (S.V (A (j+1) 0)).b := fun j h => by rw [(hgt _ _).1, lhe] at h; have := p0 (j+1); omega
  have c7 : ∀ j, ¬ ((2:ℕ):ℝ) ≤ (S.V (A' j 0)).b := fun j h => by rw [(hgt _ _).2.1, lhe] at h; have := p0 j; omega
  cases u <;> cases v <;> simp only [eV] at h
  case P.P => exact absurd h1 (by simp only [c5, or_self, not_false_eq_true])
  case P.C => exact absurd h1 (by simp only [c5, c1, or_self, not_false_eq_true])
  case P'.C => exact absurd h1 (by simp only [c3, c1, or_self, not_false_eq_true])
  case C.C => exact absurd h1 (by simp only [c1, or_self, not_false_eq_true])
  case C.A j j' i => 
    obtain ⟨k0, rfl, k⟩ := h
    obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
    exact absurd h1 (by simp only [c1, c6, or_self, not_false_eq_true])
  case C.A' j j' i =>
    obtain ⟨k0, rfl, rfl⟩ := h
    exact absurd h1 (by simp only [c1, c7, or_self, not_false_eq_true])
  case C'.A j' i =>
    obtain ⟨rfl, rfl⟩ := h
    exact absurd h1 (by simp only [c2, c6 0, or_self, not_false_eq_true])
  case A''.A j' i =>
    obtain ⟨rfl, rfl⟩ := h
    exact absurd h1 (by simp only [c4, c6 0, or_self, not_false_eq_true])
  case A'.A j i j' i' =>
    obtain ⟨k0, ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
    · obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
      rw [(hgt _ _).2.1, hle] at g1; rw [(hgt _ _).1, hle] at g2
      rw [(hgt _ _).2.1, (hgt _ _).1, lhe] at h1
      have := qN (n+1); have := p0 (n+1)
      refine ⟨by simp only [bk]; omega, by simp only [bk]; omega, ?_⟩
      refine Or.inl ?_; simp only [mu, eV, true_and, and_true, true_or]; omega
    · exact absurd h1 (by simp only [c7, c6, or_self, not_false_eq_true])
  case A.B j i j' i' =>
    obtain ⟨k0, rfl, k1, k⟩ := h
    obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
    rw [(hgt _ _).1, hle] at g1; rw [(hgt _ _).2.2.1, hle] at g2
    have := qN (n+1); have := p0 (n+1)
    refine ⟨by simp only [bk]; omega, by simp only [bk]; omega, ?_⟩
    refine Or.inl ?_; simp only [mu, eV, true_and, and_true, true_or]; omega
  case A.B' j i j' i' =>
    obtain ⟨k0, rfl, k1, k⟩ := h
    obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
    rw [(hgt _ _).1, hle] at g1; rw [(hgt _ _).2.2.2, hle] at g2
    have := qN (n+1); have := p0 (n+1)
    refine ⟨by simp only [bk]; omega, by simp only [bk]; omega, ?_⟩
    refine Or.inl ?_; simp only [mu, eV, true_and, and_true, true_or]; omega
  case A'.B' j i j' i' =>
    obtain ⟨k0, rfl, k1, k⟩ := h
    obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
    rw [(hgt _ _).2.1, hle] at g1; rw [(hgt _ _).2.2.2, hle] at g2
    have := qN (n+1); have := p0 (n+1)
    refine ⟨by simp only [bk]; omega, by simp only [bk]; omega, ?_⟩
    refine Or.inl ?_; simp only [mu, eV, true_and, and_true, true_or]; omega
  case B.B' j i j' i' =>
    obtain ⟨k0, rfl, rfl, k⟩ := h
    obtain ⟨n, rfl⟩ : ∃ n, j' = n+1 := ⟨j'-1, by omega⟩
    rw [(hgt _ _).2.2.1, hle] at g1; rw [(hgt _ _).2.2.2, hle] at g2
    have := qN (n+1); have := p0 (n+1)
    refine ⟨by simp only [bk]; omega, by simp only [bk]; omega, ?_⟩
    refine Or.inl ?_; simp only [mu, eV, true_and, and_true, true_or]; omega
  case A'.B j i j' i' =>
    obtain ⟨rfl, rfl⟩ := h
    rw [(hgt _ _).2.1, hle] at g1; rw [(hgt _ _).2.2.1, hle] at g2
    have := qN (j+1); have := p0 (j+1); have := qN j; have := p0 j; have := pN j
    refine ⟨by simp only [bk]; omega, by simp only [bk]; omega, ?_⟩
    refine Or.inl ?_; simp only [mu, eV, true_and, and_true, true_or]; omega
  case B'.B j i j' i' =>
    obtain ⟨rfl, rfl, k⟩ := h
    rw [(hgt _ _).2.2.2, hle] at g1; rw [(hgt _ _).2.2.1, hle] at g2
    have := qN (j+1); have := p0 (j+1); have := qN j; have := p0 j; have := pN j
    refine ⟨by simp only [bk]; omega, by simp only [bk]; omega, ?_⟩
    refine Or.inl ?_; simp only [mu, eV, true_and, and_true, true_or]; omega
lemma ed_mu (H : Ht S) {u v : Vt} (h : EdV u v) {M : ℕ} (hM : 2 ≤ M) (h1 : 2 ≤ (S.V u).b)
    (h2 : (S.V u).b ≤ 2*M-1 ∧ (S.V v).b ≤ 2*M-1) : bk M u ∧ bk M v ∧ EdV (mu M u) (mu M v) := by
  rcases h with h | h
  · exact ed_mu0 H h hM (.inl h1) h2
  · obtain ⟨a, b, c⟩ := ed_mu0 H h hM (.inr h1) h2.symm; exact ⟨b, a, c.symm⟩

lemma EB_sym {M : ℕ} {x y : E2} : S.EB M (rflP M x) (rflP M y) ↔ S.EB M x y := by
  unfold EB; rw [rflP_rflP, rflP_rflP]; exact or_comm
def idS : Sim := ⟨1, one_pos, LinearIsometryEquiv.refl ℝ E2, 0, LinearIsometryEquiv.refl ℝ E3, 0⟩
lemma idS_z (y : E2) : idS.zinv y = y := by show (0:E2) + (1:ℝ) • y = y; simp
/-- the vertices of the lower half -/
theorem bend_vdA (D : BD c b l S) {M : ℕ} (hM : 2 ≤ M) {w : Vt} (hb : (S.V w).b ≤ M) {t' θ' l' : ℝ} (X : Vd c S.KK S.TT S.Ed (ph l (S.V w)) t' θ' l') :
    ∃ V : Vd c (S.KB M) (S.TB M) (S.EB M) (ph l (S.V w)) t' θ' l', V.X.A = idS.trs X.X.A := by
  have l0 : 0 < l := by linarith [D.l1]
  have M2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  -- the star lies in the lower triangles
  have tl : ∀ i, S.TL M (ph l (S.V w)) (X.X.q i) (X.X.q (X.X.S.nx i)) := fun i => by
    obtain ⟨u', v', w', f, o, e1, e2, e3⟩ := X.X.tri i
    refine ⟨u', v', w', f, o, ?_, e1, e2, e3⟩
    have hb' : (S.V u').b ≤ M := by have := congrArg (fun z : E2 => z 1) e1; change (S.V w).b = (S.V u').b at this; rwa [← this]
    have : (S.V u').b ≤ ((M+1:ℕ):ℝ) ∧ (S.V v').b ≤ ((M+1:ℕ):ℝ) ∧ (S.V w').b ≤ ((M+1:ℕ):ℝ) :=
      (noStr D.ht f (n := M+1) (by omega)).resolve_right fun ⟨k, _⟩ => by push_cast at k; linarith
    push_cast at this; exact ⟨by linarith [this.1], by linarith [this.2.1], by linarith [this.2.2]⟩
  have i0 := X.X.ne.some
  have key := X.trA (K' := S.KB M) (T' := S.TB M) (Ed' := S.EB M) idS (fun _ => rfl) (by
      rw [idS_z, (TL_v D hM (tl i0)).1]; show _ = (0:E3) + (1:ℝ) • (S.KK _); simp)
    (fun i => by rw [idS_z, (TL_v D hM (tl i)).2.1]; show _ = (0:E3) + (1:ℝ) • (S.KK _); simp)
    (fun i => by rw [idS_z, idS_z, idS_z]; exact .inl (tl i))
    (fun x => by
      rw [idS_z]
      have : (∃ y, S.Ed (ph l (S.V w)) y ∧ x = idS.zinv y) ↔ S.Ed (ph l (S.V w)) x := by
        simp only [idS_z]; exact ⟨fun ⟨y, h, e⟩ => e ▸ h, fun h => ⟨x, h, rfl⟩⟩
      rw [this]
      constructor
      · rintro (⟨u', v', e, hh, e1, e2⟩ | ⟨u', v', e, hh, e1, e2⟩)
        · exact ⟨u', v', e, e1, e2⟩
        · have hu : 2 ≤ (S.V u').b := by
            have := congrArg (fun z : E2 => z 1) e1; change 2*(M:ℝ) - (S.V w).b = (S.V u').b at this; linarith
          obtain ⟨k1, k2, k3⟩ := ed_mu D.ht e hM hu hh
          exact ⟨_, _, k3, by rw [ph_tw (D.tw M _ k1), ← e1, rflP_rflP], by rw [ph_tw (D.tw M _ k2), ← e2, rflP_rflP]⟩
      · intro hx
        obtain ⟨i, -, rfl⟩ := X.e2 x hx
        obtain ⟨u', v', e, e1, e2⟩ := hx
        refine .inl ⟨u', v', e, ?_, e1, e2⟩
        obtain ⟨u2, v2, w2, -, -, hh, k1, k2, -⟩ := tl i
        rw [e1] at k1; rw [e2] at k2
        have q1 := congrArg (fun z : E2 => z 1) k1; change (S.V u').b = (S.V u2).b at q1
        have q2 := congrArg (fun z : E2 => z 1) k2; change (S.V v').b = (S.V v2).b at q2
        rw [q1, q2]; exact ⟨hh.1, hh.2.1⟩)
  rw [idS_z, show idS.t = 1 from rfl, one_mul] at key
  exact key
theorem bend_vd (D : BD c b l S) {M : ℕ} (hM : 2 ≤ M) {w v : Vt} (h : EdV w v) (hr : 7 ≤ rk w) (hb : (S.V w).b ≤ M) :
    Nonempty (Vd c (S.KB M) (S.TB M) (S.EB M) (ph l (S.V w)) (2^(rw' w))⁻¹ (b/2^(rw' w)) ((5/3)^(rw' w)*l)) := by
  obtain ⟨X⟩ := D.vd w v h hr
  obtain ⟨V, -⟩ := bend_vdA D hM hb X; exact ⟨V⟩
/-- the vertices of the upper half -/
theorem bend_vdA' (D : BD c b l S) {M : ℕ} (hM : 2 ≤ M) {x : E2} {t' θ' l' : ℝ} (X : Vd c (S.KB M) (S.TB M) (S.EB M) x t' θ' l') :
    ∃ V : Vd c (S.KB M) (S.TB M) (S.EB M) (rflP M x) t' θ' l', V.X.A = (SM M b).trs X.X.A.fl := by
  have l0 : 0 < l := by linarith [D.l1]
  have M2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  have i0 := X.X.ne.some
  have lo : ∀ {x y z}, S.TB M x y z → l/8 ≤ x 0 ∧ l/8 ≤ y 0 := by
    rintro x y z (h | h)
    · obtain ⟨-, -, -, g1, g2, g3⟩ := TL_v D hM h; exact ⟨g1, g2⟩
    · obtain ⟨-, -, -, g1, g2, g3⟩ := TL_v D hM h; exact ⟨g3, g2⟩
  have key := X.trmA (K' := S.KB M) (T' := S.TB M) (Ed' := S.EB M) (SM M b) (SM_ro _ _) (by
      rw [SM_act, SM_zinv]; exact S.KB_sym D (by omega) (lo (X.X.tri i0)).1)
    (fun i => by rw [SM_act, SM_zinv]; exact S.KB_sym D (by omega) (lo (X.X.tri i)).2)
    (fun i => by rw [SM_zinv, SM_zinv, SM_zinv]; exact TB_rot (TB_rot (TB_sym (X.X.tri i))))
    (fun x => by
      rw [SM_zinv]
      constructor
      · intro hx; exact ⟨rflP M x, by rw [← EB_sym, rflP_rflP]; exact hx, by rw [SM_zinv, rflP_rflP]⟩
      · rintro ⟨y, hy, rfl⟩; rw [SM_zinv]; exact EB_sym.2 hy)
  rw [SM_zinv, show (SM M b).t = 1 from rfl, one_mul] at key
  exact key
theorem bend_vd' (D : BD c b l S) {M : ℕ} (hM : 2 ≤ M) {w v : Vt} (h : EdV w v) (hr : 7 ≤ rk w) (hb : (S.V w).b ≤ M) :
    Nonempty (Vd c (S.KB M) (S.TB M) (S.EB M) (rflP M (ph l (S.V w))) (2^(rw' w))⁻¹ (b/2^(rw' w)) ((5/3)^(rw' w)*l)) := by
  obtain ⟨X⟩ := bend_vd D hM h hr hb
  obtain ⟨V, -⟩ := bend_vdA' D hM X; exact ⟨V⟩
/-- every end of an edge is one of them -/
lemma EB_cases (D : BD c b l S) {M : ℕ} (hM : 2 ≤ M) {x y : E2} (h : S.EB M x y) : ∃ w v, EdV w v ∧ (S.V w).b ≤ M ∧ (x = ph l (S.V w) ∨ x = rflP M (ph l (S.V w))) := by
  have M2 : (2:ℝ) ≤ M := by exact_mod_cast hM
  have key : ∀ {x y}, S.EL M x y → ∃ w v, EdV w v ∧ (S.V w).b ≤ M ∧ (x = ph l (S.V w) ∨ x = rflP M (ph l (S.V w))) := by
    rintro x y ⟨u, v, e, hh, rfl, -⟩
    rcases le_or_gt (S.V u).b M with k | k
    · exact ⟨u, v, e, k, .inl rfl⟩
    · obtain ⟨k1, k2, k3⟩ := ed_mu D.ht e hM (by linarith) hh
      refine ⟨_, _, k3, by rw [(D.tw M _ k1).2.1]; linarith, .inr ?_⟩
      rw [ph_tw (D.tw M _ k1), rflP_rflP]
  rcases h with h | h
  · exact key h
  · obtain ⟨w, v, e, k, h | h⟩ := key h
    · exact ⟨w, v, e, k, .inr (by rw [← h, rflP_rflP])⟩
    · exact ⟨w, v, e, k, .inl (by have := congrArg (rflP M) h; rwa [rflP_rflP, rflP_rflP] at this)⟩
end Cas
end Crumple.Casc
