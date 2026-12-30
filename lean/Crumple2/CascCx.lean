import Crumple2.Slab2
/-! # The triangulated cascade -/
open Real Set Filter Topology
noncomputable section
namespace Crumple
namespace Win
variable {W : Type*} [DecidableEq W] {p : W → E2} {ok : W → W → Prop}

lemma Agr.of {Q Q' : Win p ok} {z : E2} (h : z ∈ Q.col.region → z ∈ Q'.col.region → Agr Q Q' z) : Agr Q Q' z := by
  intro i j hi hj
  have h1 : z ∈ Q.col.region := by have := Q.col.cx.cover; rw [this]; exact mem_iUnion.2 ⟨i, hi⟩
  have h2 : z ∈ Q'.col.region := by have := Q'.col.cx.cover; rw [this]; exact mem_iUnion.2 ⟨j, hj⟩
  exact h h1 h2 i j hi hj
/-- consecutive windows agree -/
lemma agr_seq (F : ℕ → Win p ok) (n : ℕ) (hx : ∀ i, i + 1 < n → (F i).x₁ = (F (i+1)).x₀)
    (hN : ∀ i, i + 1 < n → Next (F i) (fun _ : Unit => F (i+1))) {i k : ℕ} (hi : i < n) (hk : k < n) {z : E2}
    (h1 : z ∈ (F i).col.region) (h2 : z ∈ (F k).col.region) : Agr (F i) (F k) z := by
  have key : ∀ i k, i ≤ k → k < n → z ∈ (F i).col.region → z ∈ (F k).col.region → Agr (F i) (F k) z := by
    intro i k hik hk h1 h2
    rcases hik.eq_or_lt with rfl | hlt
    · exact Agr.refl _ _
    · rcases (show i + 1 ≤ k from hlt).eq_or_lt with rfl | h3
      · exact agr_next (hN i hk) (fun _ => hx i hk) (fun _ _ => Agr.refl _ _) ()
      · exfalso
        have m : ∀ l, i + 1 ≤ l → l < n → (F (i+1)).x₀ ≤ (F l).x₀ := by
          intro l hl
          induction l, hl using Nat.le_induction with
          | base => intro _; exact le_rfl
          | succ l hl ih => intro h; rw [← hx l h]; exact (ih (by omega)).trans (F l).lt.le
        obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
        have a1 := m l (by omega) (by omega)
        have a2 := (F l).lt
        have a3 := hx l hk
        have a4 := hx i (by omega)
        have b1 : z 0 ≤ (F i).x₁ := h1.2.1
        have b2 : (F (l+1)).x₀ ≤ z 0 := h2.1
        linarith
  rcases le_total i k with h | h
  · exact key i k h hk h1 h2
  · exact (key k i h hi h2 h1).symm

lemma eh_const {c : W × W} {y : ℝ} (h1 : p c.1 1 = y) (h2 : p c.2 1 = y) (x : ℝ) : eh p c x = y := by
  unfold eh; rw [h1, h2]; ring
end Win
namespace Casc
open Vt
namespace Cas
variable {b ν : ℝ} (S : Cas b ν)

lemma w1x₀ (j) : (S.w1 j).x₀ = S.xA' j := by cases j <;> rfl
lemma w1x₁ (j) : (S.w1 j).x₁ = S.xC (j+1) := by cases j <;> rfl
lemma w2x₀ (j) : (S.w2 j).x₀ = S.xC (j+1) := by cases j <;> rfl
lemma w2x₁ (j) : (S.w2 j).x₁ = S.xB (j+1) := by cases j <;> rfl
lemma w1a (j) : (S.w1 j).a = (F j, F (j+1)) := by cases j <;> rfl
lemma w2a (j) : (S.w2 j).a = (F j, F (j+1)) := by cases j <;> rfl
lemma w1t (j) : (S.w1 j).e (S.w1 j).L.length = (A' j 0, B (j+1) 1) := by cases j <;> rfl
lemma w2t (j) : (S.w2 j).e (S.w2 j).L.length = (A' j 0, B (j+1) 1) := by cases j <;> rfl

/-- number of windows of a strip, and the windows; strip `0` is the edge strip -/
def nw : ℕ → ℕ
  | 0 => 6
  | _+1 => 4
def st (j : ℕ) : ℕ → ℕ → Win S.p S.ok
  | 0, 0 => S.w1 j
  | 0, 1 => S.w2 j
  | 0, 2 => S.w3 j
  | 0, 3 => S.w4 j
  | 0, 4 => S.w5 j
  | 0, _ => S.w6 j
  | m+1, 0 => S.s1 j (m+1)
  | m+1, 1 => S.s2 j (m+1)
  | m+1, 2 => S.s3 j (m+1)
  | m+1, _ => S.s4 j (m+1)
def lo (j : ℕ) : ℕ → ℝ
  | 0 => -3
  | m+1 => (2*(m+1:ℕ))/2^(j+1)
def hi (j m : ℕ) : ℝ := (2*(m+1:ℕ))/2^(j+1)

lemma st_x (j m i : ℕ) (h : i + 1 < nw m) : (S.st j m i).x₁ = (S.st j m (i+1)).x₀ := by
  rcases m with _ | m
  · have : i < 5 := Nat.lt_of_succ_lt_succ h
    interval_cases i
    · exact (S.w1x₁ j).trans (S.w2x₀ j).symm
    · exact (S.w2x₁ j)
    all_goals rfl
  · have : i < 3 := Nat.lt_of_succ_lt_succ h
    interval_cases i <;> rfl
lemma st_N (j m i : ℕ) (h : i + 1 < nw m) : Win.Next (S.st j m i) (fun _ : Unit => S.st j m (i+1)) := by
  rcases m with _ | m
  · have : i < 5 := Nat.lt_of_succ_lt_succ h
    interval_cases i
    exacts [S.n1 j, S.n2 j, S.n3 j, S.n4 j, S.n5 j]
  · have : i < 3 := Nat.lt_of_succ_lt_succ h
    interval_cases i
    exacts [S.m1 j _, S.m2 j _, S.m3 j _]
lemma st_ne (j m i : ℕ) : (S.st j m i).L ≠ [] := (S.st j m i).ne
def last (m : ℕ) : ℕ := nw m - 1
lemma nw_pos (m : ℕ) : 0 < nw m := by cases m <;> simp [nw]
lemma st_first (j m : ℕ) : (S.st j m 0).x₀ = S.xA' j := by rcases m with _ | m; exacts [S.w1x₀ j, rfl]
lemma st_last (j m : ℕ) : (S.st j m (nw m - 1)).x₁ = S.xA' (j+1) := by rcases m with _ | m <;> rfl

lemma lines (j k : ℕ) : (k:ℝ)/2^j = (2*(k:ℕ))/2^(j+1) := by rw [pow_succ]; field_simp

/-- the lowest and the highest line -/
lemma st_lo (j m i : ℕ) (hi : i < nw m) (x : ℝ) : eh S.p (S.st j m i).a x = lo j m := by
  rcases m with _ | m
  · have hE : ∀ k, S.p (F k) 1 = -3 := fun k => by rw [p1, S.hF]; rfl
    have : i < 6 := hi
    interval_cases i
    · show eh S.p (S.w1 j).a x = _; rw [w1a]; exact Win.eh_const (hE _) (hE _) x
    · show eh S.p (S.w2 j).a x = _; rw [w2a]; exact Win.eh_const (hE _) (hE _) x
    all_goals exact Win.eh_const (hE _) (hE _) x
  · have : i < 4 := hi
    interval_cases i
    · exact Win.eh_const (by show (S.V (q j (m+1))).b = _; rw [S.bq, lines]; rfl) (S.bB _ _) x
    · exact Win.eh_const (S.bB _ _) (S.bB' _ _) x
    all_goals exact Win.eh_const (S.bB' _ _) (by show (S.V (B (j+1+1) (2*(m+1)))).b = _; rw [S.bB, lo, pow_succ _ (j+1)]; push_cast; field_simp) x
lemma st_hi (j m i : ℕ) (h : i < nw m) (x : ℝ) : eh S.p ((S.st j m i).e (S.st j m i).L.length) x = hi j m := by
  rcases m with _ | m
  · have h2 : ∀ x, eh S.p (A' j 0, B (j+1) 1) x = hi j 0 := Win.eh_const (by
      show (S.V (A' j 0)).b = _; rw [S.bA', hi, pow_succ]; push_cast; field_simp; ring) (S.bB _ _)
    have h3 : ∀ x, eh S.p (B' (j+1) 1, B (j+1+1) 2) x = hi j 0 := Win.eh_const (S.bB' _ _) (by
      show (S.V (B (j+1+1) 2)).b = _; rw [S.bB, hi, pow_succ _ (j+1)]; push_cast; field_simp)
    have : i < 6 := h
    interval_cases i
    · show eh S.p ((S.w1 j).e (S.w1 j).L.length) x = _; rw [w1t]; exact h2 x
    · show eh S.p ((S.w2 j).e (S.w2 j).L.length) x = _; rw [w2t]; exact h2 x
    · exact Win.eh_const (S.bB _ _) (S.bB' _ _) x
    all_goals exact h3 x
  · have : i < 4 := h
    interval_cases i
    · exact Win.eh_const (by show (S.V (q j (m+1+1))).b = _; rw [S.bq, lines]; rfl) (S.bB _ _) x
    · exact Win.eh_const (S.bB _ _) (S.bB' _ _) x
    all_goals exact Win.eh_const (S.bB' _ _) (by show (S.V (B (j+1+1) (2*(m+1)+2))).b = _; rw [S.bB, hi, pow_succ _ (j+1)]; push_cast; field_simp) x

lemma st_mem (j m i : ℕ) (h : i < nw m) (z : E2) : z ∈ (S.st j m i).col.region ↔
    (S.st j m i).x₀ ≤ z 0 ∧ z 0 ≤ (S.st j m i).x₁ ∧ lo j m ≤ z 1 ∧ z 1 ≤ hi j m := by
  have h1 := S.st_lo j m i h (z 0)
  have h2 := S.st_hi j m i h (z 0)
  show (_ ≤ z 0 ∧ z 0 ≤ _ ∧ eh S.p (S.st j m i).a (z 0) ≤ z 1 ∧ z 1 ≤ eh S.p ((S.st j m i).e (S.st j m i).L.length) (z 0)) ↔ _
  rw [h1, h2]

lemma st_mono (j m : ℕ) {i : ℕ} (h : i < nw m) : S.xA' j ≤ (S.st j m i).x₀ ∧ (S.st j m i).x₁ ≤ S.xA' (j+1) := by
  constructor
  · induction i with
    | zero => rw [st_first]
    | succ i ih => rw [← S.st_x j m i h]; exact (ih (by omega)).trans (S.st j m i).lt.le
  · rw [← S.st_last j m]
    have : ∀ k, i ≤ k → k < nw m → (S.st j m i).x₁ ≤ (S.st j m k).x₁ := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ k hk ih => intro h'; refine (ih (by omega)).trans ?_; rw [S.st_x j m k h']; exact (S.st j m (k+1)).lt.le
    exact this _ (by omega) (by have := nw_pos m; omega)

/-- every point of the slab and of the strip is in a window -/
lemma st_cover (j m : ℕ) {z : E2} (h0 : S.xA' j ≤ z 0) (h1 : z 0 ≤ S.xA' (j+1)) (h2 : lo j m ≤ z 1) (h3 : z 1 ≤ hi j m) :
    ∃ i < nw m, z ∈ (S.st j m i).col.region := by
  have : ∀ n, n < nw m → z 0 ≤ (S.st j m n).x₁ → ∃ i < nw m, z ∈ (S.st j m i).col.region := by
    intro n
    induction n with
    | zero => intro h hz; exact ⟨0, h, (S.st_mem j m 0 h z).2 ⟨by rw [st_first]; exact h0, hz, h2, h3⟩⟩
    | succ n ih =>
      intro h hz
      rcases le_total (z 0) (S.st j m n).x₁ with h' | h'
      · exact ih (by omega) h'
      · exact ⟨n+1, h, (S.st_mem j m _ h z).2 ⟨by rw [← S.st_x j m n h]; exact h', hz, h2, h3⟩⟩
  exact this (nw m - 1) (by have := nw_pos m; omega) (by rw [st_last]; exact h1)

lemma agr_strip (j m : ℕ) {i k : ℕ} (hi : i < nw m) (hk : k < nw m) {z : E2} (h1 : z ∈ (S.st j m i).col.region)
    (h2 : z ∈ (S.st j m k).col.region) : Win.Agr (S.st j m i) (S.st j m k) z :=
  Win.agr_seq (S.st j m) (nw m) (S.st_x j m) (S.st_N j m) hi hk h1 h2

/-- vertical neighbours -/
lemma agr_vert (j m : ℕ) {i : ℕ} (h : i < nw m) {z : E2} (h1 : z ∈ (S.st j m i).col.region) (hz : z 1 = hi j m) :
    ∃ k < nw (m+1), z ∈ (S.st j (m+1) k).col.region ∧ Win.Agr (S.st j m i) (S.st j (m+1) k) z := by
  have h1' := (S.st_mem j m i h z).1 h1
  have hh : lo j (m+1) = hi j m := rfl
  have hl : hi j m ≤ hi j (m+1) := by unfold hi; gcongr; omega
  have key : ∀ k, k < nw (m+1) → (S.st j (m+1) k).x₀ ≤ (S.st j m i).x₀ → (S.st j m i).x₁ ≤ (S.st j (m+1) k).x₁ →
      (S.st j (m+1) k).a = (S.st j m i).e (S.st j m i).L.length → 
      ∃ k < nw (m+1), z ∈ (S.st j (m+1) k).col.region ∧ Win.Agr (S.st j m i) (S.st j (m+1) k) z := by
    intro k hk a1 a2 a3
    refine ⟨k, hk, (S.st_mem _ _ _ hk z).2 ⟨a1.trans h1'.1, h1'.2.1.trans a2, by rw [hh, hz], by rw [hz]; exact hl⟩, ?_⟩
    refine Win.Agr.crease (c := (S.st j (m+1) k).a) ?_ List.mem_cons_self ?_
    · rw [a3]; exact Win.e_mem _ _
    · rw [S.st_lo _ _ _ hk, hh, hz]
  have o1 := S.o1 j; have o2 := S.o2 j; have o3 := S.o3 j; have o4 := S.o4 j; have o6 := S.o6 j
  rcases m with _ | m
  · have : i < 6 := h
    interval_cases i
    · exact key 0 (by decide) (S.w1x₀ j).ge ((S.w1x₁ j).trans_le o1.le) (S.w1t j).symm
    · exact key 0 (by decide) (o6.le.trans_eq (S.w2x₀ j).symm) (S.w2x₁ j).le (S.w2t j).symm
    · exact key 1 (by decide) le_rfl le_rfl rfl
    · exact key 2 (by decide) le_rfl o4.le rfl
    · exact key 2 (by decide) o3.le le_rfl rfl
    · exact key 3 (by decide) le_rfl le_rfl rfl
  · have : i < 4 := h
    interval_cases i
    · exact key 0 (show 0 < 4 by decide) le_rfl le_rfl rfl
    · exact key 1 (show 1 < 4 by decide) le_rfl le_rfl rfl
    · exact key 2 (show 2 < 4 by decide) le_rfl le_rfl rfl
    · exact key 3 (show 3 < 4 by decide) le_rfl le_rfl rfl

lemma lo_hi (j : ℕ) {m m' : ℕ} (h : m < m') : hi j m ≤ lo j m' := by
  obtain ⟨n, rfl⟩ : ∃ n, m' = n + 1 := ⟨m' - 1, by omega⟩
  show (2*((m+1:ℕ):ℝ))/2^(j+1) ≤ (2*((n+1:ℕ):ℝ))/2^(j+1); gcongr; omega
lemma lo_hi' (j : ℕ) {m m' : ℕ} (h : m + 1 < m') : hi j m < lo j m' := by
  obtain ⟨n, rfl⟩ : ∃ n, m' = n + 1 := ⟨m' - 1, by omega⟩
  show (2*((m+1:ℕ):ℝ))/2^(j+1) < (2*((n+1:ℕ):ℝ))/2^(j+1); gcongr

/-- all windows of one slab agree -/
lemma agr_slab (j : ℕ) {m m' i k : ℕ} (h : i < nw m) (hk : k < nw m') {z : E2} (h1 : z ∈ (S.st j m i).col.region)
    (h2 : z ∈ (S.st j m' k).col.region) : Win.Agr (S.st j m i) (S.st j m' k) z := by
  have key : ∀ {m m' i k : ℕ}, m ≤ m' → i < nw m → k < nw m' → z ∈ (S.st j m i).col.region → z ∈ (S.st j m' k).col.region →
      Win.Agr (S.st j m i) (S.st j m' k) z := by
    intro m m' i k hm h hk h1 h2
    have e1 := (S.st_mem j m i h z).1 h1
    have e2 := (S.st_mem j m' k hk z).1 h2
    rcases hm.eq_or_lt with rfl | hlt
    · exact S.agr_strip j m h hk h1 h2
    · rcases (show m + 1 ≤ m' from hlt).eq_or_lt with rfl | h3
      · obtain ⟨l, hl, hz, ha⟩ := S.agr_vert j m h h1 (le_antisymm e1.2.2.2 e2.2.2.1)
        exact ha.trans (S.agr_strip j (m+1) hl hk hz h2) hz
      · exact absurd (e2.2.2.1.trans e1.2.2.2) (not_le.2 (lo_hi' j h3))
  rcases le_total m m' with hm | hm
  · exact key hm h hk h1 h2
  · exact (key hm hk h h2 h1).symm

/-- windows of neighbouring slabs agree -/
lemma agr_next_slab (j : ℕ) {m m' i k : ℕ} (h : i < nw m) (hk : k < nw m') {z : E2} (h1 : z ∈ (S.st j m i).col.region)
    (h2 : z ∈ (S.st (j+1) m' k).col.region) : Win.Agr (S.st j m i) (S.st (j+1) m' k) z := by
  have e1 := (S.st_mem j m i h z).1 h1
  have e2 := (S.st_mem (j+1) m' k hk z).1 h2
  have zx : z 0 = S.xA' (j+1) := le_antisymm (e1.2.1.trans (S.st_mono j m h).2) ((S.st_mono (j+1) m' hk).1.trans e2.1)
  have np := nw_pos m
  have hl : nw m - 1 < nw m := by omega
  have zl : z ∈ (S.st j m (nw m - 1)).col.region := by
    refine (S.st_mem _ _ _ hl z).2 ⟨?_, ?_, e1.2.2.1, e1.2.2.2⟩
    · rw [zx, ← S.st_last j m]; exact (S.st j m _).lt.le
    · rw [zx, S.st_last j m]
  refine (S.agr_strip j m h hl h1 zl).trans ?_ zl
  -- the first windows of the two strips to the right
  have R : ∀ n, lo (j+1) n ≤ z 1 → z 1 ≤ hi (j+1) n → z ∈ (S.st (j+1) n 0).col.region := fun n a1 a2 =>
    (S.st_mem _ _ _ (nw_pos n) z).2 ⟨by rw [st_first, zx], by rw [zx, ← S.st_first (j+1) n]; exact (S.st (j+1) n 0).lt.le, a1, a2⟩
  have F : ∀ n n', Win.Agr (S.st (j+1) n 0) (S.st (j+1) n' 0) z := fun n n' =>
    Win.Agr.of fun a1 a2 => S.agr_slab (j+1) (nw_pos _) (nw_pos _) a1 a2
  have G : ∀ n, (∀ n' : Bool, Win.Agr (S.st j m (nw m - 1)) (S.st (j+1) (cond n' (n+1) n) 0) z) → lo (j+1) n ≤ z 1 → z 1 ≤ hi (j+1) (n+1) →
      Win.Agr (S.st j m (nw m - 1)) (S.st (j+1) m' k) z := by
    intro n hn a1 a2
    rcases le_total (z 1) (hi (j+1) n) with h' | h'
    · exact (hn false).trans (S.agr_slab (j+1) (nw_pos _) hk (R n a1 h') h2) (R n a1 h')
    · exact (hn true).trans (S.agr_slab (j+1) (nw_pos _) hk (R (n+1) h' a2) h2) (R (n+1) h' a2)
  rcases m with _ | m
  · have h3 : hi (j+1) 1 = hi j 0 := by unfold hi; rw [pow_succ _ (j+1)]; push_cast; field_simp
    refine G 0 (fun n' => ?_) e1.2.2.1 (by rw [h3]; exact e1.2.2.2)
    have := Win.agr_next (S.n6 j) (by rintro (_ | _); exacts [(S.w1x₀ (j+1)).symm, rfl]) (z := z)
      (by rintro (_ | _) (_ | _); exacts [F 0 0, F 0 1, F 1 0, F 1 1]) n'
    rcases n' with _ | _ <;> exact this
  · have h3 : hi (j+1) (2*(m+1)+1) = hi j (m+1) := by unfold hi; rw [pow_succ _ (j+1)]; push_cast; field_simp; ring
    have h4 : lo (j+1) (2*(m+1)) = lo j (m+1) := by
      show ((2:ℝ)*((2*m+1+1:ℕ):ℝ))/2^(j+1+1) = (2*((m+1:ℕ):ℝ))/2^(j+1); rw [pow_succ _ (j+1)]; push_cast; field_simp; ring
    refine G (2*(m+1)) (fun n' => ?_) (by rw [h4]; exact e1.2.2.1) (by rw [h3]; exact e1.2.2.2)
    have := Win.agr_next (S.m4 j (m+1)) (by rintro (_ | _) <;> rfl) (z := z)
      (by rintro (_ | _) (_ | _); exacts [F (2*(m+1)) (2*(m+1)), F (2*(m+1)) (2*(m+1)+1), F (2*(m+1)+1) (2*(m+1)), F (2*(m+1)+1) (2*(m+1)+1)]) n'
    rcases n' with _ | _ <;> exact this

lemma xA'_mono : Monotone S.xA' := monotone_nat_of_le_succ fun j => (S.xA'm j).le
lemma xA'_strict : StrictMono S.xA' := strictMono_nat_of_lt_succ S.xA'm

/-- index of all windows: slab, strip, window -/
abbrev Ix : Type := Σ _ : ℕ, Σ m : ℕ, Fin (nw m)

/-- the part of the plane covered by the rows: to the right of the first `A'`, to the left of the limit, above the line `-3` -/
def dom : Set E2 := {z | (S.xA' 0 ≤ z 0 ∧ ∃ j, z 0 ≤ S.xA' j) ∧ -3 ≤ z 1}

lemma dom_eq : S.dom = ⋃ a : Ix, (S.st a.1 a.2.1 a.2.2).col.region := by
  ext z
  constructor
  · rintro ⟨⟨h0, j, hj⟩, h1⟩
    have : ∃ j, S.xA' j ≤ z 0 ∧ z 0 ≤ S.xA' (j+1) := by
      induction j with
      | zero => exact ⟨0, h0, hj.trans (S.xA'm 0).le⟩
      | succ j ih =>
        rcases le_total (z 0) (S.xA' j) with h | h
        · exact ih h
        · exact ⟨j, h, hj⟩
    obtain ⟨j, a, b⟩ := this
    have : ∃ m, lo j m ≤ z 1 ∧ z 1 ≤ hi j m := by
      rcases le_total (z 1) (hi j 0) with h | h
      · exact ⟨0, h1, h⟩
      · obtain ⟨n, hn⟩ := exists_nat_ge (z 1 * 2^(j+1) / 2)
        have hn' : z 1 ≤ hi j n := by
          unfold hi; rw [le_div_iff₀ (by positivity)]; push_cast; linarith
        clear hn
        induction n with
        | zero => exact ⟨0, h1, hn'⟩
        | succ n ih =>
          rcases le_total (z 1) (hi j n) with h' | h'
          · exact ih h'
          · exact ⟨n+1, h', hn'⟩
    obtain ⟨m, c, d⟩ := this
    obtain ⟨i, hi, hz⟩ := S.st_cover j m a b c d
    exact mem_iUnion.2 ⟨⟨j, m, i, hi⟩, hz⟩
  · intro h
    obtain ⟨⟨j, m, i, hi⟩, hz⟩ := mem_iUnion.1 h
    have e := (S.st_mem j m i hi z).1 hz
    have x := S.st_mono j m hi
    refine ⟨⟨(S.xA'_mono (Nat.zero_le j)).trans (x.1.trans e.1), j+1, e.2.1.trans x.2⟩, le_trans ?_ e.2.2.1⟩
    rcases m with _ | m
    · exact le_rfl
    · unfold lo; exact (by norm_num : (-3:ℝ) ≤ 0).trans (by positivity)

lemma agr_all (a c : Ix) (z : E2) (h1 : z ∈ (S.st a.1 a.2.1 a.2.2).col.region) (h2 : z ∈ (S.st c.1 c.2.1 c.2.2).col.region) :
    Win.Agr (S.st a.1 a.2.1 a.2.2) (S.st c.1 c.2.1 c.2.2) z := by
  have key : ∀ (a c : Ix), a.1 ≤ c.1 → z ∈ (S.st a.1 a.2.1 a.2.2).col.region → z ∈ (S.st c.1 c.2.1 c.2.2).col.region →
      Win.Agr (S.st a.1 a.2.1 a.2.2) (S.st c.1 c.2.1 c.2.2) z := by
    rintro ⟨j, m, i, hi⟩ ⟨j', m', k, hk⟩ hj h1 h2
    simp only at hj h1 h2 ⊢
    rcases hj.eq_or_lt with rfl | hlt
    · exact S.agr_slab j hi hk h1 h2
    · rcases (show j + 1 ≤ j' from hlt).eq_or_lt with rfl | h3
      · exact S.agr_next_slab j hi hk h1 h2
      · have e1 := (S.st_mem j m i hi z).1 h1
        have e2 := (S.st_mem j' m' k hk z).1 h2
        exact absurd ((S.st_mono j' m' hk).1.trans (e2.1.trans (e1.2.1.trans (S.st_mono j m hi).2))) (not_le.2 (S.xA'_strict h3))
  rcases le_total a.1 c.1 with h | h
  · exact key a c h h1 h2
  · exact (key c a h h2 h1).symm

lemma Kreg (Q : Win S.p S.ok) (i : Fin Q.L.length) {z : E2} (hz : z ∈ Q.col.cx.K i) : z ∈ Q.col.region := by
  have := Q.col.cx.cover; rw [this]; exact mem_iUnion.2 ⟨i, hz⟩

/-- the triangulated cascade -/
def cx : Cx S.p S.dom :=
  let X := Cx.iUnion (p := S.p) (fun a : Ix => (S.st a.1 a.2.1 a.2.2).col.cx)
    (fun a c _ i k z h1 h2 => S.agr_all a c z (S.Kreg _ i h1) (S.Kreg _ k h2) i k h1 h2)
  { ι := X.ι, T := X.T, K := X.K, closed := X.closed, convex := X.convex, area := X.area, nonneg := X.nonneg
    cover := S.dom_eq.trans X.cover, agree := X.agree }

/-- all edges of all triangles are isometric -/
lemma cx_edges (i : S.cx.ι) (k l : Fin 3) : S.ok (S.cx.T i k) (S.cx.T i l) :=
  (S.st i.1.1 i.1.2.1 i.1.2.2).edges S.ok_symm S.ok_refl i.2 k l
end Cas
end Casc
end Crumple
#print axioms Crumple.Casc.Cas.cx_edges
