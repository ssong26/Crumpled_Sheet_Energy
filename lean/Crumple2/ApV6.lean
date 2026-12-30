import Crumple2.ApV5
/-! # The apex vertex -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL
namespace Sys
variable {S : Star} {Y : Sys S} {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l} {H : Y.Ok M c₀ c B lam θ l hS} {K : E2 → E3} {A F : Y.J → AI}
/-- the chart at the apex -/
def AO (Y : Sys S) (θ l lam : ℝ) : Sim := ⟨1, one_pos, LinearIsometryEquiv.refl ℝ E2, 0, LinearIsometryEquiv.refl ℝ E3, lam • sp θ l Y.C⟩
lemma AO_q (H : Y.Ok M c₀ c B lam θ l hS) (j : Y.J) : (AO Y θ l lam).zinv (ph l (PO θ l lam j)) = xG θ l j := by
  unfold PO; rw [ph_cO H.rs.l0.ne']; simp [Sim.zinv, AO]; rfl
lemma AO_y (H : Y.Ok M c₀ c B lam θ l hS) (j : Y.J) : (AO Y θ l lam).b + (AO Y θ l lam).t • (AO Y θ l lam).G (sp θ l (PO θ l lam j)) = yG θ l j := by
  unfold PO; rw [sp_cO H.rs.θ0.ne' H.rs.l0.ne']; simp [AO]
def VO (hL : Big B lam) (Q : Glu H K A F) : VxE K (ST H) 0 where
  A := AO Y θ l lam
  S := sO H
  θ := θ
  l := l
  θ0 := H.rs.θ0
  l0 := H.rs.l0
  ne := ⟨H.exr.choose⟩
  ar := fun v => lt_of_lt_of_le (by have := H.lam0; positivity) (H.PO_mg hL Q v).1
  inj := fun u v h1 h2 => by
    apply H.injG hL
    rw [← AO_q H u, ← AO_q H v]
    have e : ph l (PO θ l lam u) = ph l (PO θ l lam v) := by
      have h1' : (PO θ l lam u).a = (PO θ l lam v).a := h1
      have h2' : (PO θ l lam u).b = (PO θ l lam v).b := h2
      unfold ph; rw [h1', h2']
    rw [e]
  aw := rfl
  bw := (Q.K0 hL H.exr.choose).symm
  hq := fun j => (congrArg K (AO_q H j)).trans ((Q.KG hL j).trans (AO_y H j).symm)
  tri := fun j => by
    show ST H 0 ((AO Y θ l lam).zinv (ph l (PO θ l lam j))) ((AO Y θ l lam).zinv (ph l (PO θ l lam (H.su j))))
    rw [show (AO Y θ l lam).zinv (ph l (PO θ l lam j)) = xG θ l j from AO_q H j, show (AO Y θ l lam).zinv (ph l (PO θ l lam (H.su j))) = xG θ l (H.su j) from AO_q H _]
    exact .inl ⟨j, 0, .inl ⟨rfl, rfl, rfl⟩⟩
/-- cells through the apex -/
theorem Ok.j0 (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) {i : Y.J × Fin 4} (h : (0:E2) ∈ CE H i) : i.2 = 0 := by
  classical
  obtain ⟨K, A, F, Q⟩ := H.glu hL
  have L := H.lad hL
  let X := VO hL Q
  have q : ∀ j : Y.J, X.q j = xG θ l j := fun j => AO_q H j
  have nb := X.nb (X.val (H.ST_tge hL Q)) (CE H) (Finset.univ.image fun j : Y.J => (j, (0 : Fin 4))) (fun j : Y.J => (j, (0 : Fin 4))) (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ _)) (fun (j : Y.J) α β γ a b c s => by
      rw [q j, show X.q (X.S.nx j) = xG θ l (H.su j) from q (H.su j)]
      exact L.lcell j 0 a b c s)
  have := (H.ltile hL).only nb h
  simp only [Finset.mem_image] at this
  obtain ⟨j, -, rfl⟩ := this; rfl
lemma Ok.H0 (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (j : Y.J) : (0:E2) ≠ xH j := fun e => by
  have := H.j0 hL (i := (j,3)) (e ▸ (H.sH3 hL j).1); simp at this
/-- constant of the class of the apex -/
def cA (lam : ℝ) : ℝ := (lam^8)⁻¹^4/2
variable {E : S.V → E2 → E2 → Prop}
theorem Ok.vdO (H : Y.Ok M c₀ c B lam θ l hS) (hL : Big B lam) (Q : Glu H K A F) (h : EO Y E) :
    Nonempty (Vd (cA lam) K (ST H) (ES H E) 0 1 θ l) := by
  have R := H.rs
  have lam1 : 1 ≤ lam := H.B1.trans H.ll
  have lam0 : 0 < lam := by linarith
  let X := VO hL Q
  have q : ∀ j : Y.J, X.q j = xG θ l j := fun j => AO_q H j
  have v := X.val (H.ST_tge hL Q)
  have i8 : ((lam^8)⁻¹)⁻¹ = lam^8 := inv_inv _
  have c1 : (lam^8)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ lam1)
  have p28 : lam^2 ≤ lam^8 := pow_le_pow_right₀ lam1 (by norm_num)
  have G : (sO H).Mg (lam^8)⁻¹ θ l :=
    { θ1 := R.θ1
      l1 := R.l1
      card := by rw [i8]; exact (H.cardJ hL).trans p28
      bd := fun j => by
        rw [i8]; obtain ⟨⟨a, b, x, y, z⟩, -⟩ := H.PO_bd hL j
        exact ⟨a.trans p28, b.trans p28, x.trans p28, y.trans p28, z.trans p28⟩
      κ0 := fun _ => ⟨c1, le_rfl⟩
      ar := fun j => (H.PO_mg hL Q j).1
      a0 := fun j _ => c1.trans (H.PO_bd hL j).2
      lo := fun j r => ((H.PO_mg hL Q j).2.1 r).1
      hi := fun j r => ((H.PO_mg hL Q j).2.1 r).2
      flat := fun j r => (H.PO_mg hL Q j).2.2 r }
  have cls : (sO H).Cls (cA lam) θ l := by
    refine G.cls v (by positivity) c1 H.exr ⟨sc (-1) Y.C, by simp [sc, R.Ca], by simp [sc, R.Cb], ?_, ?_, ?_, fun j => c1.trans ((H.PO_hem hL j).trans (le_of_eq ?_))⟩
    all_goals try rw [i8]
    · obtain ⟨x, -, -⟩ := R.CB; simp only [sc, neg_mul, one_mul, abs_neg]; exact (x.trans H.ll).trans (le_self_pow₀ lam1 (by norm_num))
    · obtain ⟨-, x, -⟩ := R.CB; simp only [sc, neg_mul, one_mul, abs_neg]; exact (x.trans H.ll).trans (le_self_pow₀ lam1 (by norm_num))
    · obtain ⟨-, -, x⟩ := R.CB; simp only [sc, neg_mul, one_mul, abs_neg]; exact (x.trans H.ll).trans (le_self_pow₀ lam1 (by norm_num))
    · rw [show (sO H).P j = PO θ l lam j from rfl]; unfold bf; simp only [sc, R.Ca, R.Cb]; ring
  exact ⟨{
    X := X
    or := fun _ => rfl
    ht := rfl
    hθ := rfl
    hl := rfl
    cb := cls.toCB
    kind := cls
    e1 := fun j hj => by rw [q j]; exact .inr (.inl ⟨j, hj, .inl ⟨rfl, rfl⟩⟩)
    e2 := fun x hx => by
      have key : ∃ j : Y.J, rr j ∧ xG θ l j = x := by
        rcases hx with ⟨j', ⟨e, rfl⟩ | ⟨rfl, e⟩⟩ | ⟨j', r, ⟨e, rfl⟩ | ⟨rfl, e⟩⟩ | ⟨j', r, ⟨e, rfl⟩ | ⟨rfl, e⟩⟩ | ⟨v, e⟩
        · exact absurd e.symm (H.Gn0 hL _)
        · exact absurd e.symm (H.Gn0 hL _)
        · exact ⟨j', r, rfl⟩
        · exact absurd e.symm (H.Gn0 hL _)
        · exact absurd e.symm (H.Gn0 hL _)
        · exact absurd e (H.H0 hL _)
        · obtain ⟨j', -, -, hc⟩ := h.cell H e
          have := H.j0 hL hc; simp at this
      obtain ⟨j, h1, h2⟩ := key
      exact ⟨j, h1, (q j).trans h2⟩ }⟩
end Sys
end Crumple
