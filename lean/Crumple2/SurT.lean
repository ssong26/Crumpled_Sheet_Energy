import Crumple2.SurB
/-! # The coherent family of triangles of the glued surface -/
open Real Set Filter Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Crumple
open Crumple.Star Casc RL

def Rot3 (t : E2 × E2 × E2) (x y z : E2) : Prop := (x = t.1 ∧ y = t.2.1 ∧ z = t.2.2) ∨ (x = t.2.1 ∧ y = t.2.2 ∧ z = t.1) ∨ (x = t.2.2 ∧ y = t.1 ∧ z = t.2.1)
lemma Rot3.rot {t : E2 × E2 × E2} {x y z : E2} (h : Rot3 t x y z) : Rot3 t y z x := by
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  exacts [.inr (.inl ⟨b, c, a⟩), .inr (.inr ⟨b, c, a⟩), .inl ⟨b, c, a⟩]
lemma Rot3.rp {t : E2 × E2 × E2} {x y z p : E2} {f : E2 →₀ ℝ} (h : Rot3 t x y z) (hp : Rp x y z f p) : Rp t.1 t.2.1 t.2.2 f p := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  exacts [hp, hp.rot.rot, hp.rot]
lemma Rp.v1 (x y z : E2) : Rp x y z (Finsupp.single x 1) x := ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num, by simp, by simp [bc3]⟩
namespace Lad
variable {κ : Type*} {nx : Equiv.Perm κ} {G H h : κ → E2}
/-- vertices of the triangles of the ladder -/
def lv (nx : Equiv.Perm κ) (G H : κ → E2) (k : κ) : Fin 3 → E2 × E2 × E2 := ![(0, G k, G (nx k)), (G k, H k, H (nx k)), (G k, H (nx k), G (nx k))]
variable (L : Lad nx G H h)
/-- place of the coordinates `f` of a point `p` -/
structure Loc (nx : Equiv.Perm κ) (G H h : κ → E2) (f : E2 →₀ ℝ) (p : E2) (i : κ × Fin 4) : Prop where
  c : p ∈ cell (ed nx G H h i)
  s : ∀ m, (i.2 = 3 → m = 1) → cr (ed nx G H h i m).1 (ed nx G H h i m).2 p = 0 → Sp (ed nx G H h i m).1 (ed nx G H h i m).2 f
  b : bm f = (p, 1)
include L in
lemma lv_pos (k : κ) (i : Fin 3) : 0 < cr (lv nx G H k i).1 (lv nx G H k i).2.1 (lv nx G H k i).2.2 := by
  fin_cases i; exacts [L.g1 k, L.g2 k, L.g3 k]
include L in
lemma loc_l {k : κ} {i : Fin 3} {f : E2 →₀ ℝ} {p : E2} (hp : Rp (lv nx G H k i).1 (lv nx G H k i).2.1 (lv nx G H k i).2.2 f p) : Loc nx G H h f p (k, i.castSucc) := by
  have d := L.lv_pos k i
  have e : ed nx G H h (k, i.castSucc) = ![((lv nx G H k i).1, (lv nx G H k i).2.1), ((lv nx G H k i).2.1, (lv nx G H k i).2.2), ((lv nx G H k i).2.2, (lv nx G H k i).1)] := by
    fin_cases i <;> rfl
  generalize lv nx G H k i = t at hp d e
  obtain ⟨x, y, z⟩ := t
  simp only at hp d e
  have d' : 0 < cr y z x := by rwa [← cr_cyc]
  have d'' : 0 < cr z x y := by rwa [← cr_cyc, ← cr_cyc]
  refine ⟨?_, ?_, hp.bm⟩
  · rw [e]
    obtain ⟨α, β, γ, a, b, c, s, rfl, -⟩ := hp
    intro m; fin_cases m
    · show 0 ≤ cr x y _; rw [cr_af x y α β γ s, cr_l, cr_r]; have := mul_nonneg c d.le; linarith
    · show 0 ≤ cr y z _; rw [cr_af y z α β γ s, cr_l, cr_r]; have := mul_nonneg a d'.le; linarith
    · show 0 ≤ cr z x _; rw [cr_af z x α β γ s, cr_l, cr_r]; have := mul_nonneg b d''.le; linarith
  · rw [e]; intro m _ hm; fin_cases m
    exacts [hp.edge d hm, hp.rot.edge d' hm, hp.rot.rot.edge d'' hm]
lemma Loc.crn {f : E2 →₀ ℝ} {p : E2} {i : κ × Fin 4} (F : Loc nx G H h f p i) (hp : p ∈ crn nx G H i) : f = Finsupp.single p 1 := by
  have a : ∀ m, (i.2 = 3 → m = 1) → p = (ed nx G H h i m).1 → f = Finsupp.single p 1 := fun m hm e => by
    have := F.s m hm (by rw [e]; exact cr_l _ _); rw [← e] at this; exact this.single F.b
  have a' : ∀ m, (i.2 = 3 → m = 1) → p = (ed nx G H h i m).2 → f = Finsupp.single p 1 := fun m hm e => by
    have := F.s m hm (by rw [e]; exact cr_r _ _); rw [← e] at this; exact this.sw.single F.b
  obtain ⟨k, i⟩ := i
  fin_cases i <;> simp only [Lad.crn, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  · rcases hp with e | e | e
    exacts [a 0 (fun h => absurd h (by simp; try decide)) e, a 1 (fun h => absurd h (by simp; try decide)) e, a 2 (fun h => absurd h (by simp; try decide)) e]
  · rcases hp with e | e | e
    exacts [a 0 (fun h => absurd h (by simp; try decide)) e, a 1 (fun h => absurd h (by simp; try decide)) e, a 2 (fun h => absurd h (by simp; try decide)) e]
  · rcases hp with e | e | e
    exacts [a 0 (fun h => absurd h (by simp; try decide)) e, a 1 (fun h => absurd h (by simp; try decide)) e, a 2 (fun h => absurd h (by simp; try decide)) e]
  · rcases hp with e | e
    exacts [a' 1 (fun _ => rfl) e, a 1 (fun _ => rfl) e]
include L in
/-- coordinates agree on common points of different cells -/
theorem Loc.eq [Finite κ] (T : Tile (fun i => cell (ed nx G H h i)) (Vs G H)) {f g : E2 →₀ ℝ} {p : E2} {i i' : κ × Fin 4} (F : Loc nx G H h f p i) (F' : Loc nx G H h g p i') (ne : i' ≠ i)
    (ok : i.2 = 3 → i'.2 = 3 → i'.1 ≠ nx.symm i.1 ∧ i'.1 ≠ nx i.1) : f = g := by
  rcases L.meet T ne F.c F'.c with ⟨a, b⟩ | ⟨-, m, e, hm⟩
  · rw [F.crn a, F'.crn b]
  · have sw := L.pair.sw (i, m)
    change ed nx G H h (pr nx (i,m)).1 (pr nx (i,m)).2 = (ed nx G H h i m).swap at sw
    have q : (i.2 = 3 → m = 1) ∧ (i'.2 = 3 → (pr nx (i,m)).2 = 1) := by
      obtain ⟨k, i⟩ := i; obtain ⟨k', i'⟩ := i'
      fin_cases i <;> fin_cases m <;> simp only [pr] at e ⊢ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e <;> simp at ok ⊢
    rw [← e] at sw
    have h1 := F.s m q.1 hm
    have h2 := F'.s (pr nx (i,m)).2 q.2 (by rw [sw]; show cr (ed nx G H h i m).2 (ed nx G H h i m).1 p = 0; rw [cr_sw, hm, neg_zero])
    rw [sw] at h2
    exact h1.eq (Sp.sw h2) F.b F'.b
end Lad
namespace Sys
variable {S : Star} {Y : Sys S}
variable {θ l : ℝ} {M : ℕ} {c₀ c B lam : ℝ} {hS : S.Cls c θ l}
/-- all triangles -/
def ST (H : Y.Ok M c₀ c B lam θ l hS) (x y z : E2) : Prop :=
  (∃ (j : Y.J) (i : Fin 3), Rot3 (Lad.lv H.su (xG θ l) xH j i) x y z) ∨ ∃ v, Y.T v ((Y.A v).z x) ((Y.A v).z y) ((Y.A v).z z)
namespace Ok
variable (H : Y.Ok M c₀ c B lam θ l hS)
lemma ST_rot {x y z : E2} (h : ST H x y z) : ST H y z x := by
  rcases h with ⟨j, i, h⟩ | ⟨v, h⟩
  · exact .inl ⟨j, i, h.rot⟩
  · exact .inr ⟨v, (H.bs v).rot h⟩
lemma loc_b {v : S.V} {x y z p : E2} {f : E2 →₀ ℝ} (t : Y.T v ((Y.A v).z x) ((Y.A v).z y) ((Y.A v).z z)) (hp : Rp x y z f p) :
    ∃ j : Y.J, j.1 = v ∧ j.2.1+1 < Y.n j.1 ∧ Lad.Loc H.su (xG θ l) xH hh f p (j,3) := by
  obtain ⟨j, e, hj, hc, hs⟩ := H.bend_loc t hp
  exact ⟨j, e, hj, hc, fun m hm => by obtain rfl := hm rfl; exact fun h => (hs h).sw, hp.bm⟩
theorem ST_coh (hL : Big B lam) {x y z x' y' z' : E2} (h : ST H x y z) (h' : ST H x' y' z') : Coh x y z x' y' z' := by
  have L := H.lad hL; have T := H.ltile hL
  refine coh_of fun p f g hp hp' => ?_
  rcases h with ⟨j, i, h⟩ | ⟨v, h⟩ <;> rcases h' with ⟨j', i', h'⟩ | ⟨v', h'⟩
  · by_cases c : (j', i') = (j, i)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
      obtain ⟨α, β, γ, a, b, c, s, e, rfl⟩ := h.rp hp
      obtain ⟨α', β', γ', a', b', c', s', e', rfl⟩ := h'.rp hp'
      exact coh_self (L.lv_pos j' i').ne' _ _ _ _ _ _ a b c s a' b' c' s' (e.symm.trans e')
    · refine Lad.Loc.eq L T (L.loc_l (h.rp hp)) (L.loc_l (h'.rp hp')) (fun e => c ?_) fun q => ?_
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e; rw [e1, Fin.castSucc_injective _ e2]
      · exact absurd q (Fin.castSucc_lt_last i).ne
  · obtain ⟨j2, -, -, F⟩ := H.loc_b h' hp'
    exact Lad.Loc.eq L T (L.loc_l (h.rp hp)) F (fun e => (Fin.castSucc_lt_last i).ne (Prod.mk.inj e).2.symm) fun q => absurd q (Fin.castSucc_lt_last i).ne
  · obtain ⟨j2, -, -, F⟩ := H.loc_b h hp
    exact Lad.Loc.eq L T F (L.loc_l (h'.rp hp')) (fun e => (Fin.castSucc_lt_last i').ne (Prod.mk.inj e).2) fun _ q => absurd q (Fin.castSucc_lt_last i').ne
  · by_cases c : v' = v
    · subst c
      obtain ⟨α, β, γ, a, b, c, s, e, rfl⟩ := hp
      obtain ⟨α', β', γ', a', b', c', s', e', rfl⟩ := hp'
      exact ((H.bs v').G.act (Y.A v')).coh h h' _ _ _ _ _ _ a b c s a' b' c' s' (e.symm.trans e')
    · obtain ⟨j, rfl, hj, F⟩ := H.loc_b h hp
      obtain ⟨j', rfl, hj', F'⟩ := H.loc_b h' hp'
      refine Lad.Loc.eq L T F F' (fun e => c (by rw [(Prod.mk.inj e).1])) fun _ _ => ⟨fun e => c ?_, fun e => c ?_⟩
      · have e' : H.su j' = j := by rw [show j' = H.su.symm j from e, Equiv.apply_symm_apply]
        rw [← e', H.suj j' hj']
      · rw [show j' = H.su j from e, H.suj j hj]
/-- the values of the glued surface on a triangle of a bend -/
lemma K_b {K : E2 → E3} {A F : Y.J → AI} (Q : Glu H K A F) {v : S.V} {x y z p : E2} {f : E2 →₀ ℝ} (t : Y.T v ((Y.A v).z x) ((Y.A v).z y) ((Y.A v).z z)) (hp : Rp x y z f p) :
    K p = (Y.A v).act (Y.K v) p := by
  obtain ⟨j, rfl, hj, F⟩ := H.loc_b t hp
  rw [Q.k3 j p F.c]; unfold Bm; rw [if_pos hj]
lemma K_l {K : E2 → E3} {A F : Y.J → AI} (hL : Big B lam) (Q : Glu H K A F) (j : Y.J) (i : Fin 3) : ∃ E : AI, ∀ f p, Rp (Lad.lv H.su (xG θ l) xH j i).1 (Lad.lv H.su (xG θ l) xH j i).2.1 (Lad.lv H.su (xG θ l) xH j i).2.2 f p → K p = E p := by
  have L := H.lad hL
  fin_cases i
  exacts [⟨A j, fun f p hp => Q.k0 j p (L.loc_l (i := 0) hp).c⟩, ⟨F j, fun f p hp => Q.k1 j p (L.loc_l (i := 1) hp).c⟩, ⟨F j, fun f p hp => Q.k2 j p (L.loc_l (i := 2) hp).c⟩]
theorem ST_tge {K : E2 → E3} {A F : Y.J → AI} (hL : Big B lam) (Q : Glu H K A F) : TgE K (ST H) := by
  refine ⟨?_, fun h h' => H.ST_coh hL h h', ?_⟩
  · rintro x y z h α β γ a b c s
    have r : Rp x y z _ (α • x + β • y + γ • z) := ⟨α, β, γ, a, b, c, s, rfl, rfl⟩
    rcases h with ⟨j, i, h⟩ | ⟨v, h⟩
    · obtain ⟨E, hE⟩ := H.K_l hL Q j i
      rw [hE _ _ (h.rp r), hE _ _ (h.rp (Rp.v1 x y z)), hE _ _ (h.rp (Rp.v1 y z x).rot.rot), hE _ _ (h.rp (Rp.v1 z x y).rot), E.comb s]
    · rw [H.K_b Q h r, H.K_b Q h (Rp.v1 x y z), H.K_b Q h (Rp.v1 y z x).rot.rot, H.K_b Q h (Rp.v1 z x y).rot]
      exact ((H.bs v).G.act (Y.A v)).aff h α β γ a b c s
  · rintro x y z h
    rcases h with ⟨j, i, h⟩ | ⟨v, h⟩
    · obtain ⟨E, hE⟩ := H.K_l hL Q j i
      rw [hE _ _ (h.rp (Rp.v1 x y z)), hE _ _ (h.rp (Rp.v1 y z x).rot.rot), hE _ _ (h.rp (Rp.v1 z x y).rot)]
      exact ⟨E.dist _ _, E.dist _ _, E.dist _ _⟩
    · rw [H.K_b Q h (Rp.v1 x y z), H.K_b Q h (Rp.v1 y z x).rot.rot, H.K_b Q h (Rp.v1 z x y).rot]
      exact ((H.bs v).G.act (Y.A v)).ed h
end Ok
end Sys
end Crumple
