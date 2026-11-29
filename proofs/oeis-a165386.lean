import OMAStatements.S_oeis_a165386

namespace OMA.S_oeis_a165386_Proof

open OMA.S_oeis_a165386 PowerSeries Finset

-- Part 1: Grid adjacency and frontier state compression

private def colAdj (a b : Fin 3) : Bool :=
  (a == b) || (a == 1 && b == 0) || (a == 2 && b == 1)

private lemma adj_symm {n : ℕ} {u v : Fin 3 × Fin n} (h : Adj u v) : Adj v u := by
  unfold Adj at h ⊢
  have h1 : ((v.1 : ℤ) - u.1).natAbs = ((u.1 : ℤ) - v.1).natAbs := by
    rw [← Int.natAbs_neg]; congr 1; ring
  have h2 : (((v.1 : ℤ) + v.2) - ((u.1 : ℤ) + u.2)).natAbs =
      (((u.1 : ℤ) + u.2) - ((v.1 : ℤ) + v.2)).natAbs := by
    rw [← Int.natAbs_neg]; congr 1; ring
  rw [h1, h2]; exact h

private lemma adj_iff {n : ℕ} (r1 r2 : Fin 3) (k1 k2 : Fin n) :
    Adj (r1, k1) (r2, k2) ↔
      (k2.val = k1.val + 1 ∧ colAdj r1 r2 = true) ∨
      (k1.val = k2.val + 1 ∧ colAdj r2 r1 = true) := by
  unfold Adj
  fin_cases r1 <;> fin_cases r2 <;> simp [colAdj] <;> omega

private def SameComp {m : ℕ} (f : Fin 3 × Fin m → Fin 4) (u v : Fin 3 × Fin m) : Prop :=
  f u = f v ∧ Relation.ReflTransGen (fun x y => Adj x y ∧ f x = f u ∧ f y = f u) u v

private lemma sameComp_refl {m : ℕ} (f : Fin 3 × Fin m → Fin 4) (u : Fin 3 × Fin m) :
    SameComp f u u :=
  ⟨rfl, Relation.ReflTransGen.refl⟩

private lemma sameComp_symm {m : ℕ} {f : Fin 3 × Fin m → Fin 4} {u v : Fin 3 × Fin m}
    (h : SameComp f u v) : SameComp f v u := by
  refine ⟨h.1.symm, ?_⟩
  have h1 : Relation.ReflTransGen (fun x y => Adj x y ∧ f x = f v ∧ f y = f v) u v := by
    simpa [h.1] using h.2
  suffices hrev : ∀ w,
      Relation.ReflTransGen (fun x y => Adj x y ∧ f x = f v ∧ f y = f v) u w →
      Relation.ReflTransGen (fun x y => Adj x y ∧ f x = f v ∧ f y = f v) w u from hrev v h1
  intro w hw
  induction hw with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨adj_symm hstep.1, hstep.2.2, hstep.2.1⟩ ih

private lemma sameComp_trans {m : ℕ} {f : Fin 3 × Fin m → Fin 4} {u v w : Fin 3 × Fin m}
    (h1 : SameComp f u v) (h2 : SameComp f v w) : SameComp f u w := by
  refine ⟨h1.1.trans h2.1, Relation.ReflTransGen.trans h1.2 ?_⟩
  simpa [h1.1] using h2.2

private def PrefixOK {m : ℕ} (hm : 1 ≤ m) (f : Fin 3 × Fin m → Fin 4) : Prop :=
  f (0, ⟨0, hm⟩) = 0 ∧
  f (2, ⟨0, hm⟩) = 2 ∧
  (∀ c : Fin 4, (∃ r : Fin 3, f (r, ⟨m - 1, by omega⟩) = c) →
    ∀ u, f u = c → ∃ r : Fin 3, SameComp f u (r, ⟨m - 1, by omega⟩)) ∧
  (∀ c : Fin 4, (∀ r : Fin 3, f (r, ⟨m - 1, by omega⟩) ≠ c) →
    (∃ u, f u = c) → c ≠ 1 ∧ c ≠ 3 ∧ ClassConnected f c)

private structure RawState where
  c0 : Fin 4
  c1 : Fin 4
  c2 : Fin 4
  p01 : Bool
  p02 : Bool
  p12 : Bool
  dead0 : Bool
  dead1 : Bool
  dead2 : Bool
  dead3 : Bool
  deriving DecidableEq, BEq

private def RawState.col (s : RawState) : Fin 3 → Fin 4
  | ⟨0, _⟩ => s.c0
  | ⟨1, _⟩ => s.c1
  | ⟨2, _⟩ => s.c2

private def RawState.dead (s : RawState) : Fin 4 → Bool
  | ⟨0, _⟩ => s.dead0
  | ⟨1, _⟩ => s.dead1
  | ⟨2, _⟩ => s.dead2
  | ⟨3, _⟩ => s.dead3

private def RawState.pair (s : RawState) (a b : Fin 3) : Bool :=
  match a.val, b.val with
  | 0, 0 => true
  | 1, 1 => true
  | 2, 2 => true
  | 0, 1 => s.p01
  | 1, 0 => s.p01
  | 0, 2 => s.p02
  | 2, 0 => s.p02
  | 1, 2 => s.p12
  | 2, 1 => s.p12
  | _, _ => false

private def isAccept (s : RawState) : Bool :=
  (s.c0 == 1) && (s.c2 == 3) &&
  (!(s.c0 == s.c1) || s.p01) &&
  (!(s.c0 == s.c2) || s.p02) &&
  (!(s.c1 == s.c2) || s.p12)

private noncomputable def stateOf {m : ℕ} (hm : 1 ≤ m) (f : Fin 3 × Fin m → Fin 4) : RawState := by
  classical
  let last : Fin m := ⟨m - 1, by omega⟩
  exact
    { c0 := f (0, last),
       c1 := f (1, last),
       c2 := f (2, last),
       p01 := decide (SameComp f (0, last) (1, last)),
       p02 := decide (SameComp f (0, last) (2, last)),
       p12 := decide (SameComp f (1, last) (2, last)),
       dead0 := decide ((∃ u, f u = 0) ∧ ∀ r : Fin 3, f (r, last) ≠ 0),
       dead1 := decide ((∃ u, f u = 1) ∧ ∀ r : Fin 3, f (r, last) ≠ 1),
       dead2 := decide ((∃ u, f u = 2) ∧ ∀ r : Fin 3, f (r, last) ≠ 2),
       dead3 := decide ((∃ u, f u = 3) ∧ ∀ r : Fin 3, f (r, last) ≠ 3) }

private lemma stateOf_col {m : ℕ} (hm : 1 ≤ m) (f : Fin 3 × Fin m → Fin 4) (r : Fin 3) :
    (stateOf hm f).col r = f (r, ⟨m - 1, by omega⟩) := by
  fin_cases r <;> rfl

private lemma stateOf_pair_iff {m : ℕ} (hm : 1 ≤ m) (f : Fin 3 × Fin m → Fin 4) (a b : Fin 3) :
    (stateOf hm f).pair a b = true ↔ SameComp f (a, ⟨m - 1, by omega⟩) (b, ⟨m - 1, by omega⟩) := by
  fin_cases a <;> fin_cases b
  · simp [RawState.pair, sameComp_refl]
  · simp [RawState.pair, stateOf]
  · simp [RawState.pair, stateOf]
  · simp [RawState.pair, stateOf]; exact ⟨sameComp_symm, sameComp_symm⟩
  · simp [RawState.pair, sameComp_refl]
  · simp [RawState.pair, stateOf]
  · simp [RawState.pair, stateOf]; exact ⟨sameComp_symm, sameComp_symm⟩
  · simp [RawState.pair, stateOf]; exact ⟨sameComp_symm, sameComp_symm⟩
  · simp [RawState.pair, sameComp_refl]

private lemma stateOf_dead_iff {m : ℕ} (hm : 1 ≤ m) (f : Fin 3 × Fin m → Fin 4) (c : Fin 4) :
    (stateOf hm f).dead c = true ↔
      (∃ u, f u = c) ∧ ∀ r : Fin 3, f (r, ⟨m - 1, by omega⟩) ≠ c := by
  fin_cases c <;> simp [RawState.dead, stateOf]

private def edge6 (s : RawState) (d0 d1 d2 : Fin 4) (u v : Fin 6) : Bool :=
  let dcol : Fin 3 → Fin 4 := fun r => match r.val with | 0 => d0 | 1 => d1 | _ => d2
  if hu : u.val < 3 then
    if hv : v.val < 3 then
      s.pair ⟨u.val, hu⟩ ⟨v.val, hv⟩
    else
      let i : Fin 3 := ⟨u.val, hu⟩
      let j : Fin 3 := ⟨v.val - 3, by omega⟩
      (s.col i == dcol j) && colAdj i j
  else
    if hv : v.val < 3 then
      let i : Fin 3 := ⟨v.val, hv⟩
      let j : Fin 3 := ⟨u.val - 3, by omega⟩
      (s.col i == dcol j) && colAdj i j
    else
      u == v

private structure Bool6 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool

private def Bool6.get (v : Bool6) (i : Fin 6) : Bool :=
  match i.val with
  | 0 => v.b0 | 1 => v.b1 | 2 => v.b2 | 3 => v.b3 | 4 => v.b4 | _ => v.b5

private def stepVec8 (p01 p02 p12 e03 e13 e14 e24 e25 : Bool) (v : Bool6) : Bool6 :=
  ⟨v.b0 || (v.b1 && p01) || (v.b2 && p02) || (v.b3 && e03),
   v.b1 || (v.b0 && p01) || (v.b2 && p12) || (v.b3 && e13) || (v.b4 && e14),
   v.b2 || (v.b0 && p02) || (v.b1 && p12) || (v.b4 && e24) || (v.b5 && e25),
   v.b3 || (v.b0 && e03) || (v.b1 && e13),
   v.b4 || (v.b1 && e14) || (v.b2 && e24),
   v.b5 || (v.b2 && e25)⟩

private def reachVec8 (p01 p02 p12 e03 e13 e14 e24 e25 : Bool) (u : Fin 6) : ℕ → Bool6
  | 0 => ⟨u == 0, u == 1, u == 2, u == 3, u == 4, u == 5⟩
  | k + 1 => stepVec8 p01 p02 p12 e03 e13 e14 e24 e25 (reachVec8 p01 p02 p12 e03 e13 e14 e24 e25 u k)

private def reachStep (E : Fin 6 → Fin 6 → Bool) (M : Fin 6 → Fin 6 → Bool) (u v : Fin 6) : Bool :=
  M u v ||
  (M u 0 && E 0 v) || (M u 1 && E 1 v) || (M u 2 && E 2 v) ||
  (M u 3 && E 3 v) || (M u 4 && E 4 v) || (M u 5 && E 5 v)

private def reachN (E : Fin 6 → Fin 6 → Bool) : ℕ → Fin 6 → Fin 6 → Bool
  | 0, u, v => u == v
  | k + 1, u, v => reachStep E (reachN E k) u v

private def reach6 (s : RawState) (d0 d1 d2 : Fin 4) (u v : Fin 6) : Bool :=
  (reachVec8 s.p01 s.p02 s.p12 (s.c0 == d0) (s.c1 == d0) (s.c1 == d1) (s.c2 == d1) (s.c2 == d2) u 5).get v

private lemma reachVec8_eq_reachN (s : RawState) (d0 d1 d2 : Fin 4) (u : Fin 6) (k : ℕ) (v : Fin 6) :
    (reachVec8 s.p01 s.p02 s.p12 (s.c0 == d0) (s.c1 == d0) (s.c1 == d1) (s.c2 == d1) (s.c2 == d2) u k).get v =
      reachN (edge6 s d0 d1 d2) k u v := by
  induction k generalizing v with
  | zero =>
    fin_cases v <;> rfl
  | succ k ih =>
    have hstep : ∀ (w : Bool6) (j : Fin 6),
        (stepVec8 s.p01 s.p02 s.p12 (s.c0 == d0) (s.c1 == d0) (s.c1 == d1) (s.c2 == d1) (s.c2 == d2) w).get j =
        (w.get j || (w.get 0 && edge6 s d0 d1 d2 0 j) || (w.get 1 && edge6 s d0 d1 d2 1 j) ||
         (w.get 2 && edge6 s d0 d1 d2 2 j) || (w.get 3 && edge6 s d0 d1 d2 3 j) ||
         (w.get 4 && edge6 s d0 d1 d2 4 j) || (w.get 5 && edge6 s d0 d1 d2 5 j)) := by
      intro w j
      fin_cases j <;>
        simp [stepVec8, Bool6.get, edge6, RawState.pair, RawState.col, colAdj] <;>
        cases w.b0 <;> cases w.b1 <;> cases w.b2 <;> cases w.b3 <;> cases w.b4 <;> cases w.b5 <;>
        simp
    rw [reachVec8, hstep, reachN, reachStep]
    simp only [ih]

private lemma reachStep_iff (E M : Fin 6 → Fin 6 → Bool) (u v : Fin 6) :
    reachStep E M u v = true ↔ M u v = true ∨ ∃ w : Fin 6, M u w = true ∧ E w v = true := by
  unfold reachStep
  constructor
  · intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (((((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨0, h1, h2⟩
    · exact Or.inr ⟨1, h1, h2⟩
    · exact Or.inr ⟨2, h1, h2⟩
    · exact Or.inr ⟨3, h1, h2⟩
    · exact Or.inr ⟨4, h1, h2⟩
    · exact Or.inr ⟨5, h1, h2⟩
  · rintro (h | ⟨w, hw1, hw2⟩)
    · simp [h]
    · fin_cases w <;> simp_all

private lemma reachN_sound (E : Fin 6 → Fin 6 → Bool) (k : ℕ) (u v : Fin 6)
    (h : reachN E k u v = true) : Relation.ReflTransGen (fun x y => E x y = true) u v := by
  induction k generalizing v with
  | zero =>
    simp only [reachN, beq_iff_eq] at h; subst h; exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [reachN, reachStep_iff] at h
    rcases h with h | ⟨w, hw1, hw2⟩
    · exact ih v h
    · exact Relation.ReflTransGen.tail (ih w hw1) hw2

private lemma reachN_mono (E : Fin 6 → Fin 6 → Bool) {k1 k2 : ℕ} (hk : k1 ≤ k2) (u v : Fin 6)
    (h : reachN E k1 u v = true) : reachN E k2 u v = true := by
  induction hk with
  | refl => exact h
  | step _ ih => rw [reachN, reachStep_iff]; exact Or.inl ih

private lemma reach6_iff (s : RawState) (d0 d1 d2 : Fin 4) (u v : Fin 6) :
    reach6 s d0 d1 d2 u v = true ↔
      Relation.ReflTransGen (fun x y => edge6 s d0 d1 d2 x y = true) u v := by
  rw [reach6, reachVec8_eq_reachN]
  set E := edge6 s d0 d1 d2
  constructor
  · exact reachN_sound E 5 u v
  · intro hrtg
    -- Every RTG path yields a list walk; take a shortest walk (length <= 5 by pigeonhole on Fin 6)
    have hex : ∃ (k : ℕ) (p : Fin (k + 1) → Fin 6),
        p 0 = u ∧ p ⟨k, by omega⟩ = v ∧
        ∀ i : Fin k, E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) = true := by
      induction hrtg with
      | refl =>
        exact ⟨0, fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩
      | @tail b c _ hbc ih =>
        rcases ih with ⟨k, p, hp0, hpk, hstep⟩
        refine ⟨k + 1, fun i => if hi : i.val ≤ k then p ⟨i.val, by omega⟩ else c, ?_, ?_, ?_⟩
        · simp [hp0]
        · simp
        · intro i
          by_cases hi : i.val < k
          · have h1 : i.val ≤ k := by omega
            have h2 : i.val + 1 ≤ k := by omega
            simp only [h1, h2, ↓reduceDIte]
            exact hstep ⟨i.val, hi⟩
          · have hik : i.val = k := by omega
            have h1 : i.val ≤ k := by omega
            have h2 : ¬ (i.val + 1 ≤ k) := by omega
            simp only [h1, h2, ↓reduceDIte]
            have hp_eq : p ⟨i.val, by omega⟩ = b := by
              have : (⟨i.val, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext hik
              rw [this, hpk]
            rw [hp_eq]
            exact hbc
    -- By strong induction on walk length k, we get reachN E 5 u v = true
    suffices hwalk : ∀ k : ℕ, ∀ (p : Fin (k + 1) → Fin 6),
        p 0 = u → p ⟨k, by omega⟩ = v →
        (∀ i : Fin k, E (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) = true) →
        reachN E 5 u v = true by
      rcases hex with ⟨k, p, hp0, hpk, hstep⟩
      exact hwalk k p hp0 hpk hstep
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p hp0 hpk hstep
      by_cases hk5 : k ≤ 5
      · suffices hle : ∀ m : ℕ, (hm : m ≤ k) → reachN E m u (p ⟨m, by omega⟩) = true by
          have := hle k le_rfl
          rw [hpk] at this
          exact reachN_mono E hk5 u v this
        intro m hm
        induction m with
        | zero => simp [reachN, hp0]
        | succ m ihm =>
          rw [reachN, reachStep_iff]
          exact Or.inr ⟨p ⟨m, by omega⟩, ihm (by omega), hstep ⟨m, by omega⟩⟩
      · have hcard : Fintype.card (Fin 6) < Fintype.card (Fin (k + 1)) := by simp; omega
        obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt p hcard
        have hlt_or : a.val < b.val ∨ b.val < a.val := by
          have : a.val ≠ b.val := fun h => hne (Fin.ext h)
          omega
        suffices hshort : ∀ (a b : Fin (k + 1)), a.val < b.val → p a = p b → reachN E 5 u v = true by
          rcases hlt_or with h | h
          · exact hshort a b h hab
          · exact hshort b a h hab.symm
        intro a b hlt hab'
        let d := b.val - a.val
        let k' := k - d
        have hk'lt : k' < k := by omega
        let q : Fin (k' + 1) → Fin 6 := fun i =>
          if hi : i.val ≤ a.val then p ⟨i.val, by omega⟩ else p ⟨i.val + d, by omega⟩
        apply ih k' hk'lt q
        · simp [q, hp0]
        · by_cases ha : k' ≤ a.val
          · have hbk : b.val = k := by omega
            have hka : k' = a.val := by omega
            simp only [q, ha, ↓reduceDIte]
            have h1 : (⟨k', by omega⟩ : Fin (k + 1)) = a := Fin.ext hka
            have h2 : (⟨k, by omega⟩ : Fin (k + 1)) = b := Fin.ext hbk.symm
            rw [h1, hab', ← h2, hpk]
          · simp only [q, ha, ↓reduceDIte]
            have : (⟨k' + d, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this, hpk]
        · intro i
          by_cases hi1 : i.val + 1 ≤ a.val
          · have hi0 : i.val ≤ a.val := by omega
            simp only [q, hi0, hi1, ↓reduceDIte]
            exact hstep ⟨i.val, by omega⟩
          · by_cases hi0 : i.val ≤ a.val
            · have hia : i.val = a.val := by omega
              simp only [q, hi0, hi1, ↓reduceDIte]
              have h1 : (⟨i.val, by omega⟩ : Fin (k + 1)) = a := Fin.ext hia
              have h2 : (⟨i.val + 1 + d, by omega⟩ : Fin (k + 1)) = ⟨b.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h1, hab', h2]
              exact hstep ⟨b.val, by omega⟩
            · simp only [q, hi0, hi1, ↓reduceDIte]
              have h1 : (⟨i.val + 1 + d, by omega⟩ : Fin (k + 1)) = ⟨(i.val + d) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h1]
              exact hstep ⟨i.val + d, by omega⟩

private def okStr8 (s : RawState) (d0 d1 d2 : Fin 4) (ri : Bool6) (ci : Fin 4) : Bool :=
  if ri.b3 || ri.b4 || ri.b5 then true
  else
    (ci != 1) && (ci != 3) &&
    (!(s.c0 == ci) || ri.b0) &&
    (!(s.c1 == ci) || ri.b1) &&
    (!(s.c2 == ci) || ri.b2) &&
    (d0 != ci) && (d1 != ci) && (d2 != ci)

private def okStep (s : RawState) (d0 d1 d2 : Fin 4) : Bool :=
  let e03 := s.c0 == d0
  let e13 := s.c1 == d0
  let e14 := s.c1 == d1
  let e24 := s.c2 == d1
  let e25 := s.c2 == d2
  let r0 := reachVec8 s.p01 s.p02 s.p12 e03 e13 e14 e24 e25 0 5
  let r1 := reachVec8 s.p01 s.p02 s.p12 e03 e13 e14 e24 e25 1 5
  let r2 := reachVec8 s.p01 s.p02 s.p12 e03 e13 e14 e24 e25 2 5
  okStr8 s d0 d1 d2 r0 s.c0 && okStr8 s d0 d1 d2 r1 s.c1 && okStr8 s d0 d1 d2 r2 s.c2

private def step (s : RawState) (d0 d1 d2 : Fin 4) : Option RawState :=
  if s.dead d0 || s.dead d1 || s.dead d2 then none
  else if okStep s d0 d1 d2 then
    let e03 := s.c0 == d0
    let e13 := s.c1 == d0
    let e14 := s.c1 == d1
    let e24 := s.c2 == d1
    let e25 := s.c2 == d2
    let r3 := reachVec8 s.p01 s.p02 s.p12 e03 e13 e14 e24 e25 3 5
    let r4 := reachVec8 s.p01 s.p02 s.p12 e03 e13 e14 e24 e25 4 5
    let newDead (c : Fin 4) : Bool :=
      (s.dead c || (s.c0 == c) || (s.c1 == c) || (s.c2 == c)) &&
      !((d0 == c) || (d1 == c) || (d2 == c))
    some
      { c0 := d0,
         c1 := d1,
         c2 := d2,
         p01 := r3.b4,
         p02 := r3.b5,
         p12 := r4.b5,
         dead0 := newDead 0,
         dead1 := newDead 1,
         dead2 := newDead 2,
         dead3 := newDead 3 }
  else none

private def extend {m : ℕ} (f : Fin 3 × Fin m → Fin 4) (d0 d1 d2 : Fin 4) :
    Fin 3 × Fin (m + 1) → Fin 4 :=
  fun u =>
    if h : u.2.val < m then f (u.1, ⟨u.2.val, h⟩)
    else match u.1.val with | 0 => d0 | 1 => d1 | _ => d2

private def restrict {m : ℕ} (f' : Fin 3 × Fin (m + 1) → Fin 4) : Fin 3 × Fin m → Fin 4 :=
  fun u => f' (u.1, ⟨u.2.val, by omega⟩)

private lemma extend_restrict {m : ℕ} (f' : Fin 3 × Fin (m + 1) → Fin 4) :
    extend (restrict f') (f' (0, ⟨m, by omega⟩)) (f' (1, ⟨m, by omega⟩)) (f' (2, ⟨m, by omega⟩)) = f' := by
  funext ⟨r, k⟩
  by_cases hk : k.val < m
  · simp [extend, restrict, hk]
  · have hkm : k = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hkm]
    fin_cases r <;> simp [extend]

private lemma restrict_extend {m : ℕ} (f : Fin 3 × Fin m → Fin 4) (d0 d1 d2 : Fin 4) :
    restrict (extend f d0 d1 d2) = f := by
  funext ⟨r, k⟩
  simp [restrict, extend, k.isLt]

private def bdry (m : ℕ) (hm : 1 ≤ m) (u : Fin 6) : Fin 3 × Fin (m + 1) :=
  if hu : u.val < 3 then (⟨u.val, hu⟩, ⟨m - 1, by omega⟩)
  else (⟨u.val - 3, by omega⟩, ⟨m, by omega⟩)

private lemma sameComp_lift {m : ℕ} (f : Fin 3 × Fin m → Fin 4) (d0 d1 d2 : Fin 4)
    {u v : Fin 3 × Fin m} (h : SameComp f u v) :
    SameComp (extend f d0 d1 d2) (u.1, ⟨u.2.val, by omega⟩) (v.1, ⟨v.2.val, by omega⟩) := by
  refine ⟨by simp [extend, u.2.isLt, v.2.isLt, h.1], ?_⟩
  have h0 : extend f d0 d1 d2 (u.1, ⟨u.2.val, by omega⟩) = f u := by simp [extend, u.2.isLt]
  rw [h0]
  have hp := h.2
  clear h
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
    refine Relation.ReflTransGen.tail ih ⟨?_, ?_, ?_⟩
    · exact hstep.1
    · simp [extend, b.2.isLt, hstep.2.1]
    · simp [extend, c.2.isLt, hstep.2.2]

private lemma edge6_implies_sameComp {m : ℕ} (hm : 1 ≤ m) (f : Fin 3 × Fin m → Fin 4)
    (d0 d1 d2 : Fin 4) {u v : Fin 6}
    (he : edge6 (stateOf hm f) d0 d1 d2 u v = true) :
    SameComp (extend f d0 d1 d2) (bdry m hm u) (bdry m hm v) := by
  unfold edge6 at he
  split_ifs at he with hu hv hv
  · rw [stateOf_pair_iff] at he
    have hl := sameComp_lift f d0 d1 d2 he
    simpa [bdry, hu, hv] using hl
  · simp only [Bool.and_eq_true, beq_iff_eq] at he
    have hcol : f (⟨u.val, hu⟩, ⟨m - 1, by omega⟩) =
        extend f d0 d1 d2 (⟨v.val - 3, by omega⟩, ⟨m, by omega⟩) := by
      rw [← stateOf_col hm f ⟨u.val, hu⟩, he.1]
      have hv3 : v.val - 3 < 3 := by omega
      have : ∀ j : Fin 3, (match j.val with | 0 => d0 | 1 => d1 | _ => d2) =
          extend f d0 d1 d2 (j, ⟨m, by omega⟩) := by
        intro j; fin_cases j <;> simp [extend]
      exact this ⟨v.val - 3, hv3⟩
    have hadj : Adj (bdry m hm u) (bdry m hm v) := by
      simp only [bdry, hu, hv, ↓reduceDIte]
      rw [adj_iff]
      left
      exact ⟨by dsimp; omega, he.2⟩
    have hfeq : extend f d0 d1 d2 (bdry m hm u) = extend f d0 d1 d2 (bdry m hm v) := by
      simp only [bdry, hu, hv, ↓reduceDIte]
      have hlt : m - 1 < m := by omega
      simp only [extend, hlt, ↓reduceDIte]
      exact hcol
    exact ⟨hfeq, Relation.ReflTransGen.single ⟨hadj, rfl, hfeq.symm⟩⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at he
    have hcol : f (⟨v.val, hv⟩, ⟨m - 1, by omega⟩) =
        extend f d0 d1 d2 (⟨u.val - 3, by omega⟩, ⟨m, by omega⟩) := by
      rw [← stateOf_col hm f ⟨v.val, hv⟩, he.1]
      have hu3 : u.val - 3 < 3 := by omega
      have : ∀ j : Fin 3, (match j.val with | 0 => d0 | 1 => d1 | _ => d2) =
          extend f d0 d1 d2 (j, ⟨m, by omega⟩) := by
        intro j; fin_cases j <;> simp [extend]
      exact this ⟨u.val - 3, hu3⟩
    have hadj : Adj (bdry m hm u) (bdry m hm v) := by
      simp only [bdry, hu, hv, ↓reduceDIte]
      rw [adj_iff]
      right
      exact ⟨by dsimp; omega, he.2⟩
    have hfeq : extend f d0 d1 d2 (bdry m hm u) = extend f d0 d1 d2 (bdry m hm v) := by
      simp only [bdry, hu, hv, ↓reduceDIte]
      have hlt : m - 1 < m := by omega
      simp only [extend, hlt, ↓reduceDIte]
      exact hcol.symm
    exact ⟨hfeq, Relation.ReflTransGen.single ⟨hadj, rfl, hfeq.symm⟩⟩
  · simp only [beq_iff_eq] at he
    subst he
    exact sameComp_refl _ _

private lemma sameComp_extend_iff {m : ℕ} (hm : 1 ≤ m) (f : Fin 3 × Fin m → Fin 4)
    (d0 d1 d2 : Fin 4) (u v : Fin 6) :
    SameComp (extend f d0 d1 d2) (bdry m hm u) (bdry m hm v) ↔
      reach6 (stateOf hm f) d0 d1 d2 u v = true := by
  rw [reach6_iff]
  set f' := extend f d0 d1 d2
  set E := edge6 (stateOf hm f) d0 d1 d2
  constructor
  · intro ⟨hfeq, hpath⟩
    -- Induction on hpath tracking both boundary reachability and prefix reachability
    have hinv : ∀ y : Fin 3 × Fin (m + 1),
        Relation.ReflTransGen (fun x z => Adj x z ∧ f' x = f' (bdry m hm u) ∧ f' z = f' (bdry m hm u))
          (bdry m hm u) y →
        (∀ hy : y.2.val = m,
          Relation.ReflTransGen (fun a b => E a b = true) u ⟨y.1.val + 3, by omega⟩) ∧
        (∀ hy : y.2.val < m,
          ∃ i : Fin 3,
            Relation.ReflTransGen (fun a b => E a b = true) u ⟨i.val, by omega⟩ ∧
            SameComp f (i, ⟨m - 1, by omega⟩) (y.1, ⟨y.2.val, hy⟩)) := by
      intro y hp
      induction hp with
      | refl =>
        constructor
        · intro hy
          have hu3 : ¬ u.val < 3 := by
            intro hlt; simp [bdry, hlt] at hy; omega
          have heq : (⟨(bdry m hm u).1.val + 3, by omega⟩ : Fin 6) = u := by
            apply Fin.ext; simp [bdry, hu3]; omega
          rw [heq]
        · intro hy
          have hu3 : u.val < 3 := by
            by_contra hlt; simp [bdry, hlt] at hy
          refine ⟨⟨u.val, hu3⟩, ?_, ?_⟩
          · have : (⟨u.val, by omega⟩ : Fin 6) = u := Fin.ext rfl
            rw [this]
          · have heq : ((bdry m hm u).1, (⟨(bdry m hm u).2.val, hy⟩ : Fin m)) =
                (⟨u.val, hu3⟩, ⟨m - 1, by omega⟩) := by
              ext <;> simp [bdry, hu3]
            rw [heq]; exact sameComp_refl f _
      | @tail y z _ hstep ih =>
        obtain ⟨hadj, hfy, hfz⟩ := hstep
        have hadj' := (adj_iff y.1 z.1 y.2 z.2).mp hadj
        constructor
        · intro hzm
          have hy_last : y.2.val = m - 1 ∧ colAdj y.1 z.1 = true := by
            rcases hadj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨by omega, h2⟩
            · omega
          have hy_lt : y.2.val < m := by omega
          obtain ⟨i, hi_rtg, hi_sc⟩ := ih.2 hy_lt
          have hi_y : SameComp f (i, ⟨m - 1, by omega⟩) (y.1, ⟨m - 1, by omega⟩) := by
            have : (⟨y.2.val, hy_lt⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hy_last.1
            simpa [this] using hi_sc
          have he1 : E ⟨i.val, by omega⟩ ⟨y.1.val, by omega⟩ = true := by
            have h1 : (⟨i.val, by omega⟩ : Fin 6).val < 3 := i.isLt
            have h2 : (⟨y.1.val, by omega⟩ : Fin 6).val < 3 := y.1.isLt
            simp only [E, edge6, h1, h2, ↓reduceDIte]
            exact (stateOf_pair_iff hm f i y.1).mpr hi_y
          have he2 : E ⟨y.1.val, by omega⟩ ⟨z.1.val + 3, by omega⟩ = true := by
            have h1 : (⟨y.1.val, by omega⟩ : Fin 6).val < 3 := y.1.isLt
            have h2 : ¬ (⟨z.1.val + 3, by omega⟩ : Fin 6).val < 3 := by dsimp; omega
            simp only [E, edge6, h1, h2, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq]
            refine ⟨?_, ?_⟩
            · rw [stateOf_col hm f y.1]
              have hyl : (y.1, (⟨m - 1, by omega⟩ : Fin (m + 1))) = y := by
                ext; rfl; exact hy_last.1.symm
              have hzm' : z = (z.1, ⟨m, by omega⟩) := by ext; rfl; exact hzm
              have hfy' : f (y.1, ⟨m - 1, by omega⟩) = f' y := by
                have h1 : f' (y.1, ⟨m - 1, by omega⟩) = f (y.1, ⟨m - 1, by omega⟩) := by
                  simp [f', extend, show m - 1 < m by omega]
                rw [← h1, hyl]
              have hfz' : (match (⟨z.1.val + 3 - 3, by omega⟩ : Fin 3).val with | 0 => d0 | 1 => d1 | _ => d2) = f' z := by
                have h1 : ∀ zr : Fin 3, f' (zr, ⟨m, by omega⟩) = (match (⟨zr.val + 3 - 3, by omega⟩ : Fin 3).val with | 0 => d0 | 1 => d1 | _ => d2) := by
                  intro zr; fin_cases zr <;> simp [f', extend]
                rw [← h1 z.1, ← hzm']
              rw [hfy', hfz', hfy, hfz]
            · have : (⟨z.1.val + 3 - 3, by omega⟩ : Fin 3) = z.1 := Fin.ext (by dsimp; omega)
              simpa [this] using hy_last.2
          exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail hi_rtg he1) he2
        · intro hz_lt
          by_cases hy_lt : y.2.val < m
          · obtain ⟨i, hi_rtg, hi_sc⟩ := ih.2 hy_lt
            refine ⟨i, hi_rtg, sameComp_trans hi_sc ?_⟩
            have hadj_f : Adj (y.1, ⟨y.2.val, hy_lt⟩) (z.1, ⟨z.2.val, hz_lt⟩) := hadj
            have hfeq_f : f (y.1, ⟨y.2.val, hy_lt⟩) = f (z.1, ⟨z.2.val, hz_lt⟩) := by
              have h1 : f (y.1, ⟨y.2.val, hy_lt⟩) = f' y := by simp [f', extend, hy_lt]
              have h2 : f (z.1, ⟨z.2.val, hz_lt⟩) = f' z := by simp [f', extend, hz_lt]
              rw [h1, h2, hfy, hfz]
            exact ⟨hfeq_f, Relation.ReflTransGen.single ⟨hadj_f, rfl, hfeq_f.symm⟩⟩
          · have hym : y.2.val = m := by omega
            have hz_last : z.2.val = m - 1 ∧ colAdj z.1 y.1 = true := by
              rcases hadj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · omega
              · exact ⟨by omega, h2⟩
            have hy_rtg := ih.1 hym
            have he : E ⟨y.1.val + 3, by omega⟩ ⟨z.1.val, by omega⟩ = true := by
              have h1 : ¬ (⟨y.1.val + 3, by omega⟩ : Fin 6).val < 3 := by dsimp; omega
              have h2 : (⟨z.1.val, by omega⟩ : Fin 6).val < 3 := z.1.isLt
              simp only [E, edge6, h1, h2, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq]
              refine ⟨?_, ?_⟩
              · rw [stateOf_col hm f z.1]
                have hzl : (z.1, (⟨m - 1, by omega⟩ : Fin (m + 1))) = z := by
                  ext; rfl; exact hz_last.1.symm
                have hym' : y = (y.1, ⟨m, by omega⟩) := by ext; rfl; exact hym
                have hfz' : f (z.1, ⟨m - 1, by omega⟩) = f' z := by
                  have h1 : f' (z.1, ⟨m - 1, by omega⟩) = f (z.1, ⟨m - 1, by omega⟩) := by
                    simp [f', extend, show m - 1 < m by omega]
                  rw [← h1, hzl]
                have hfy' : (match (⟨y.1.val + 3 - 3, by omega⟩ : Fin 3).val with | 0 => d0 | 1 => d1 | _ => d2) = f' y := by
                  have h1 : ∀ yr : Fin 3, f' (yr, ⟨m, by omega⟩) = (match (⟨yr.val + 3 - 3, by omega⟩ : Fin 3).val with | 0 => d0 | 1 => d1 | _ => d2) := by
                    intro yr; fin_cases yr <;> simp [f', extend]
                  rw [← h1 y.1, ← hym']
                rw [hfz', hfy', hfy, hfz]
              · have : (⟨y.1.val + 3 - 3, by omega⟩ : Fin 3) = y.1 := Fin.ext (by dsimp; omega)
                simpa [this] using hz_last.2
            refine ⟨z.1, Relation.ReflTransGen.tail hy_rtg he, ?_⟩
            have : (⟨z.2.val, hz_lt⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hz_last.1
            rw [this]; exact sameComp_refl f _
    have hres := hinv (bdry m hm v) hpath
    by_cases hv : v.val < 3
    · have hlt : (bdry m hm v).2.val < m := by simp [bdry, hv]; omega
      obtain ⟨i, hi_rtg, hi_sc⟩ := hres.2 hlt
      have hi_v : SameComp f (i, ⟨m - 1, by omega⟩) (⟨v.val, hv⟩, ⟨m - 1, by omega⟩) := by
        have heq : ((bdry m hm v).1, (⟨(bdry m hm v).2.val, hlt⟩ : Fin m)) =
            (⟨v.val, hv⟩, ⟨m - 1, by omega⟩) := by ext <;> simp [bdry, hv]
        simpa [heq] using hi_sc
      have he : E ⟨i.val, by omega⟩ v = true := by
        have h1 : (⟨i.val, by omega⟩ : Fin 6).val < 3 := i.isLt
        simp only [E, edge6, h1, hv, ↓reduceDIte]
        exact (stateOf_pair_iff hm f i ⟨v.val, hv⟩).mpr hi_v
      exact Relation.ReflTransGen.tail hi_rtg he
    · have hm_eq : (bdry m hm v).2.val = m := by simp [bdry, hv]
      have h1 := hres.1 hm_eq
      have hv_eq : (⟨(bdry m hm v).1.val + 3, by omega⟩ : Fin 6) = v := by
        apply Fin.ext; simp [bdry, hv]; omega
      simpa [hv_eq] using h1
  · intro hrtg
    induction hrtg with
    | refl => exact sameComp_refl _ _
    | @tail b c _ hbc ih => exact sameComp_trans ih (edge6_implies_sameComp hm f d0 d1 d2 hbc)

private lemma path_first_hit_col_m {m : ℕ} (hm : 1 ≤ m) (f : Fin 3 × Fin m → Fin 4)
    (d0 d1 d2 : Fin 4) {u v : Fin 3 × Fin (m + 1)}
    (hu : u.2.val < m) (hv : v.2.val = m)
    (h : SameComp (extend f d0 d1 d2) u v) :
    ∃ r : Fin 3,
      SameComp f (u.1, ⟨u.2.val, hu⟩) (r, ⟨m - 1, by omega⟩) ∧
      SameComp (extend f d0 d1 d2) (r, ⟨m - 1, by omega⟩) v := by
  set f' := extend f d0 d1 d2
  -- Induction on the path from u to v
  have hmain : ∀ w : Fin 3 × Fin (m + 1),
      Relation.ReflTransGen (fun x y => Adj x y ∧ f' x = f' u ∧ f' y = f' u) u w →
      (w.2.val = m → ∃ r : Fin 3,
        SameComp f (u.1, ⟨u.2.val, hu⟩) (r, ⟨m - 1, by omega⟩) ∧
        SameComp f' (r, ⟨m - 1, by omega⟩) w) ∧
      (w.2.val < m →
        (∃ r : Fin 3,
          SameComp f (u.1, ⟨u.2.val, hu⟩) (r, ⟨m - 1, by omega⟩) ∧
          SameComp f' (r, ⟨m - 1, by omega⟩) w) ∨
        ∃ hw : w.2.val < m, SameComp f (u.1, ⟨u.2.val, hu⟩) (w.1, ⟨w.2.val, hw⟩)) := by
    intro w hp
    induction hp with
    | refl =>
      refine ⟨fun h => by omega, fun h => Or.inr ⟨h, sameComp_refl f _⟩⟩
    | @tail y z _ hstep ih =>
      obtain ⟨hadj, hfy, hfz⟩ := hstep
      have hadj' := (adj_iff y.1 z.1 y.2 z.2).mp hadj
      have hsc_yz : SameComp f' y z :=
        ⟨by rw [hfy, hfz], Relation.ReflTransGen.single ⟨hadj, rfl, by rw [hfy, hfz]⟩⟩
      constructor
      · intro hzm
        have hy_last : y.2.val = m - 1 := by
          rcases hadj' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        have hylt : y.2.val < m := by omega
        rcases ih.2 hylt with ⟨r, hr1, hr2⟩ | ⟨_, hsc_uy⟩
        · exact ⟨r, hr1, sameComp_trans hr2 hsc_yz⟩
        · refine ⟨y.1, ?_, ?_⟩
          · have : (⟨y.2.val, hylt⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hy_last
            simpa [this] using hsc_uy
          · have : (y.1, (⟨m - 1, by omega⟩ : Fin (m + 1))) = y := by ext; rfl; exact hy_last.symm
            rw [this]; exact hsc_yz
      · intro hzlt
        by_cases hylt : y.2.val < m
        · rcases ih.2 hylt with ⟨r, hr1, hr2⟩ | ⟨_, hsc_uy⟩
          · exact Or.inl ⟨r, hr1, sameComp_trans hr2 hsc_yz⟩
          · right
            refine ⟨hzlt, sameComp_trans hsc_uy ?_⟩
            have hfeq : f (y.1, ⟨y.2.val, hylt⟩) = f (z.1, ⟨z.2.val, hzlt⟩) := by
              have h1 : f (y.1, ⟨y.2.val, hylt⟩) = f' y := by simp [f', extend, hylt]
              have h2 : f (z.1, ⟨z.2.val, hzlt⟩) = f' z := by simp [f', extend, hzlt]
              rw [h1, h2, hfy, hfz]
            exact ⟨hfeq, Relation.ReflTransGen.single ⟨hadj, rfl, hfeq.symm⟩⟩
        · have hym : y.2.val = m := by omega
          obtain ⟨r, hr1, hr2⟩ := ih.1 hym
          exact Or.inl ⟨r, hr1, sameComp_trans hr2 hsc_yz⟩
  exact (hmain v h.2).1 hv

private lemma sameComp_in_prefix_of_absent {m : ℕ} (f : Fin 3 × Fin m → Fin 4) (d0 d1 d2 : Fin 4)
    {c : Fin 4} (habs : d0 ≠ c ∧ d1 ≠ c ∧ d2 ≠ c)
    {u v : Fin 3 × Fin m} (hfu : f u = c)
    (h : SameComp (extend f d0 d1 d2) (u.1, ⟨u.2.val, by omega⟩) (v.1, ⟨v.2.val, by omega⟩)) :
    SameComp f u v := by
  set f' := extend f d0 d1 d2
  have hcol : f' (u.1, ⟨u.2.val, by omega⟩) = c := by simp [f', extend, u.2.isLt, hfu]
  have hno_m : ∀ w : Fin 3 × Fin (m + 1), f' w = c → w.2.val < m := by
    rintro ⟨wr, wk⟩ hfw
    by_contra hge
    have hwm : wk = ⟨m, by omega⟩ := Fin.ext (by dsimp at hge ⊢; omega)
    rw [hwm] at hfw
    fin_cases wr <;> simp [f', extend] at hfw
    · exact habs.1 hfw
    · exact habs.2.1 hfw
    · exact habs.2.2 hfw
  have hpath : ∀ w : Fin 3 × Fin (m + 1),
      Relation.ReflTransGen (fun x y => Adj x y ∧ f' x = c ∧ f' y = c) (u.1, ⟨u.2.val, by omega⟩) w →
      ∀ hw : w.2.val < m, SameComp f u (w.1, ⟨w.2.val, hw⟩) := by
    intro w hp
    induction hp with
    | refl => intro _; exact sameComp_refl f u
    | @tail y z _ hstep ih =>
      intro hzlt
      have hylt : y.2.val < m := hno_m y hstep.2.1
      have hy_sc := ih hylt
      have hfeq : f (y.1, ⟨y.2.val, hylt⟩) = f (z.1, ⟨z.2.val, hzlt⟩) := by
        have h1 : f (y.1, ⟨y.2.val, hylt⟩) = f' y := by simp [f', extend, hylt]
        have h2 : f (z.1, ⟨z.2.val, hzlt⟩) = f' z := by simp [f', extend, hzlt]
        rw [h1, h2, hstep.2.1, hstep.2.2]
      exact sameComp_trans hy_sc ⟨hfeq, Relation.ReflTransGen.single ⟨hstep.1, rfl, hfeq.symm⟩⟩
  have hp' : Relation.ReflTransGen (fun x y => Adj x y ∧ f' x = c ∧ f' y = c)
      (u.1, ⟨u.2.val, by omega⟩) (v.1, ⟨v.2.val, by omega⟩) := by
    simpa [hcol] using h.2
  exact hpath (v.1, ⟨v.2.val, by omega⟩) hp' v.2.isLt

private lemma extend_col_m {m : ℕ} (f : Fin 3 × Fin m → Fin 4) (d0 d1 d2 : Fin 4) (r : Fin 3) :
    extend f d0 d1 d2 (r, ⟨m, by omega⟩) = match r.val with | 0 => d0 | 1 => d1 | _ => d2 := by
  fin_cases r <;> simp [extend]

private lemma prefixOK_extend_iff {m : ℕ} (hm : 1 ≤ m) (f : Fin 3 × Fin m → Fin 4)
    (d0 d1 d2 : Fin 4) :
    PrefixOK (by omega : 1 ≤ m + 1) (extend f d0 d1 d2) ↔
      PrefixOK hm f ∧ (step (stateOf hm f) d0 d1 d2).isSome := by
  set f' := extend f d0 d1 d2
  set s := stateOf hm f
  set R := reach6 s d0 d1 d2
  have hcol_m : ∀ r : Fin 3, f' (r, ⟨m, by omega⟩) = match r.val with | 0 => d0 | 1 => d1 | _ => d2 :=
    extend_col_m f d0 d1 d2
  have hmem_m : ∀ c : Fin 4, (∃ r : Fin 3, f' (r, ⟨m, by omega⟩) = c) ↔ (d0 = c ∨ d1 = c ∨ d2 = c) := by
    intro c
    constructor
    · rintro ⟨r, hr⟩; rw [hcol_m] at hr; fin_cases r <;> simp_all
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [hcol_m]⟩
      · exact ⟨1, by simp [hcol_m]⟩
      · exact ⟨2, by simp [hcol_m]⟩
  have hstep_isSome : (step s d0 d1 d2).isSome ↔
      (s.dead d0 = false ∧ s.dead d1 = false ∧ s.dead d2 = false) ∧
      (∀ i : Fin 3, (∀ j : Fin 3, R ⟨i.val, by omega⟩ ⟨j.val + 3, by omega⟩ = false) →
        s.col i ≠ 1 ∧ s.col i ≠ 3 ∧
        (∀ i2 : Fin 3, s.col i2 = s.col i → R ⟨i.val, by omega⟩ ⟨i2.val, by omega⟩ = true) ∧
        d0 ≠ s.col i ∧ d1 ≠ s.col i ∧ d2 ≠ s.col i) := by
    unfold step
    have hcond_str : ∀ (i : Fin 3),
        (if R ⟨i.val, by omega⟩ 3 || R ⟨i.val, by omega⟩ 4 || R ⟨i.val, by omega⟩ 5 then true
         else
           (s.col i != 1) && (s.col i != 3) &&
           (!(s.c0 == s.col i) || R ⟨i.val, by omega⟩ 0) &&
           (!(s.c1 == s.col i) || R ⟨i.val, by omega⟩ 1) &&
           (!(s.c2 == s.col i) || R ⟨i.val, by omega⟩ 2) &&
           (d0 != s.col i) && (d1 != s.col i) && (d2 != s.col i)) = true ↔
        ((∀ j : Fin 3, R ⟨i.val, by omega⟩ ⟨j.val + 3, by omega⟩ = false) →
          s.col i ≠ 1 ∧ s.col i ≠ 3 ∧
          (∀ i2 : Fin 3, s.col i2 = s.col i → R ⟨i.val, by omega⟩ ⟨i2.val, by omega⟩ = true) ∧
          d0 ≠ s.col i ∧ d1 ≠ s.col i ∧ d2 ≠ s.col i) := by
      intro i
      by_cases hreach : (R ⟨i.val, by omega⟩ 3 || R ⟨i.val, by omega⟩ 4 || R ⟨i.val, by omega⟩ 5) = true
      · simp only [hreach, ↓reduceIte, true_iff]
        intro hall
        simp only [Bool.or_eq_true] at hreach
        rcases hreach with (h | h) | h
        · exact absurd (hall 0) (by simp [h])
        · exact absurd (hall 1) (by simp [h])
        · exact absurd (hall 2) (by simp [h])
      · have hrf : R ⟨i.val, by omega⟩ 3 = false ∧ R ⟨i.val, by omega⟩ 4 = false ∧ R ⟨i.val, by omega⟩ 5 = false := by
          cases h3 : R ⟨i.val, by omega⟩ 3 <;> cases h4 : R ⟨i.val, by omega⟩ 4 <;> cases h5 : R ⟨i.val, by omega⟩ 5 <;>
            simp [h3, h4, h5] at hreach ⊢
        have hall : ∀ j : Fin 3, R ⟨i.val, by omega⟩ ⟨j.val + 3, by omega⟩ = false := by
          intro j; fin_cases j <;> simp [hrf]
        simp only [hrf.1, hrf.2.1, hrf.2.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', beq_eq_false_iff_ne,
          hall, implies_true, true_implies]
        constructor
        · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h3⟩, hc0⟩, hc1⟩, hc2⟩, hd0⟩, hd1⟩, hd2⟩
          refine ⟨h1, h3, fun i2 hi2 => ?_, hd0, hd1, hd2⟩
          fin_cases i2
          · exact hc0.resolve_left (by simp [RawState.col] at hi2; exact not_not.mpr hi2)
          · exact hc1.resolve_left (by simp [RawState.col] at hi2; exact not_not.mpr hi2)
          · exact hc2.resolve_left (by simp [RawState.col] at hi2; exact not_not.mpr hi2)
        · rintro ⟨h1, h3, hi2, hd0, hd1, hd2⟩
          refine ⟨⟨⟨⟨⟨⟨⟨h1, h3⟩, ?_⟩, ?_⟩, ?_⟩, hd0⟩, hd1⟩, hd2⟩
          · by_cases h : s.c0 = s.col i
            · exact Or.inr (hi2 0 h)
            · exact Or.inl h
          · by_cases h : s.c1 = s.col i
            · exact Or.inr (hi2 1 h)
            · exact Or.inl h
          · by_cases h : s.c2 = s.col i
            · exact Or.inr (hi2 2 h)
            · exact Or.inl h
    by_cases hdead : (s.dead d0 || s.dead d1 || s.dead d2) = true
    · simp only [hdead, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      intro h1
      exact absurd hdead (by simp [h1.1, h1.2.1, h1.2.2])
    · have hdf : s.dead d0 = false ∧ s.dead d1 = false ∧ s.dead d2 = false := by
        cases h0 : s.dead d0 <;> cases h1 : s.dead d1 <;> cases h2 : s.dead d2 <;>
          simp [h0, h1, h2] at hdead ⊢
      rw [if_neg hdead]
      simp only [hdf, and_self, true_and]
      by_cases hok : okStep s d0 d1 d2 = true
      · rw [if_pos hok]
        simp only [Option.isSome_some, true_iff]
        unfold okStep at hok
        simp only [Bool.and_eq_true] at hok
        intro i
        fin_cases i
        · exact (hcond_str 0).mp hok.1.1
        · exact (hcond_str 1).mp hok.1.2
        · exact (hcond_str 2).mp hok.2
      · rw [if_neg hok]
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hall
        apply hok
        unfold okStep
        simp only [Bool.and_eq_true]
        exact ⟨⟨(hcond_str 0).mpr (hall 0), (hcond_str 1).mpr (hall 1)⟩, (hcond_str 2).mpr (hall 2)⟩
  rw [hstep_isSome]
  have hm0 : 0 < m := by omega
  constructor
  · rintro ⟨hc0, hc2, hpres', habs'⟩
    simp only [Nat.add_sub_cancel] at hpres' habs'
    have hc0_f : f (0, ⟨0, hm⟩) = 0 := by simpa [f', extend, hm0] using hc0
    have hc2_f : f (2, ⟨0, hm⟩) = 2 := by simpa [f', extend, hm0] using hc2
    have hpf : PrefixOK hm f := by
      refine ⟨hc0_f, hc2_f, ?_, ?_⟩
      · intro c ⟨r0, hr0⟩ u hfu
        by_cases hcm : ∃ r : Fin 3, f' (r, ⟨m, by omega⟩) = c
        · obtain ⟨r', hr'⟩ := hpres' c hcm (u.1, ⟨u.2.val, by omega⟩) (by simp [f', extend, u.2.isLt, hfu])
          obtain ⟨r, hr_sc, _⟩ := path_first_hit_col_m hm f d0 d1 d2 u.2.isLt rfl hr'
          exact ⟨r, hr_sc⟩
        · have habs_c : ∀ r : Fin 3, f' (r, ⟨m, by omega⟩) ≠ c := fun r hr => hcm ⟨r, hr⟩
          have habs_d' : d0 ≠ c ∧ d1 ≠ c ∧ d2 ≠ c :=
            ⟨fun h => hcm ((hmem_m c).mpr (Or.inl h)),
             fun h => hcm ((hmem_m c).mpr (Or.inr (Or.inl h))),
             fun h => hcm ((hmem_m c).mpr (Or.inr (Or.inr h)))⟩
          obtain ⟨_, _, hcc⟩ := habs' c habs_c ⟨(u.1, ⟨u.2.val, by omega⟩), by simp [f', extend, u.2.isLt, hfu]⟩
          have hsc' : SameComp f' (u.1, ⟨u.2.val, by omega⟩) (r0, ⟨m - 1, by omega⟩) :=
            ⟨by simp [f', extend, u.2.isLt, show m - 1 < m by omega, hfu, hr0],
             by
               have h1 := hcc (u.1, ⟨u.2.val, by omega⟩) (r0, ⟨m - 1, by omega⟩)
                 (by simp [f', extend, u.2.isLt, hfu])
                 (by simp [f', extend, show m - 1 < m by omega, hr0])
               simpa [f', extend, u.2.isLt, hfu] using h1⟩
          exact ⟨r0, sameComp_in_prefix_of_absent f d0 d1 d2 habs_d' hfu hsc'⟩
      · intro c habs_prev ⟨u, hfu⟩
        by_cases hcm : ∃ r : Fin 3, f' (r, ⟨m, by omega⟩) = c
        · exfalso
          obtain ⟨r', hr'⟩ := hpres' c hcm (u.1, ⟨u.2.val, by omega⟩) (by simp [f', extend, u.2.isLt, hfu])
          obtain ⟨r, hr_sc, _⟩ := path_first_hit_col_m hm f d0 d1 d2 u.2.isLt rfl hr'
          exact habs_prev r (hr_sc.1.symm.trans hfu)
        · have habs_c : ∀ r : Fin 3, f' (r, ⟨m, by omega⟩) ≠ c := fun r hr => hcm ⟨r, hr⟩
          have habs_d' : d0 ≠ c ∧ d1 ≠ c ∧ d2 ≠ c :=
            ⟨fun h => hcm ((hmem_m c).mpr (Or.inl h)),
             fun h => hcm ((hmem_m c).mpr (Or.inr (Or.inl h))),
             fun h => hcm ((hmem_m c).mpr (Or.inr (Or.inr h)))⟩
          obtain ⟨hc1, hc3, hcc⟩ := habs' c habs_c ⟨(u.1, ⟨u.2.val, by omega⟩), by simp [f', extend, u.2.isLt, hfu]⟩
          refine ⟨hc1, hc3, fun a b ha hb => ?_⟩
          have hsc' : SameComp f' (a.1, ⟨a.2.val, by omega⟩) (b.1, ⟨b.2.val, by omega⟩) :=
            ⟨by simp [f', extend, a.2.isLt, b.2.isLt, ha, hb],
             by
               have h1 := hcc (a.1, ⟨a.2.val, by omega⟩) (b.1, ⟨b.2.val, by omega⟩)
                 (by simp [f', extend, a.2.isLt, ha]) (by simp [f', extend, b.2.isLt, hb])
               simpa [f', extend, a.2.isLt, ha] using h1⟩
          have hsc := sameComp_in_prefix_of_absent f d0 d1 d2 habs_d' ha hsc'
          simpa [ha] using hsc.2
    refine ⟨hpf, ?_, ?_⟩
    · have hdead_false : ∀ c, (d0 = c ∨ d1 = c ∨ d2 = c) → s.dead c = false := by
        intro c hc
        cases hd : s.dead c
        · rfl
        · exfalso
          rw [stateOf_dead_iff] at hd
          obtain ⟨⟨u, hfu⟩, hno⟩ := hd
          obtain ⟨r', hr'⟩ := hpres' c ((hmem_m c).mpr hc) (u.1, ⟨u.2.val, by omega⟩)
            (by simp [f', extend, u.2.isLt, hfu])
          obtain ⟨r, hr_sc, _⟩ := path_first_hit_col_m hm f d0 d1 d2 u.2.isLt rfl hr'
          exact hno r (hr_sc.1.symm.trans hfu)
      exact ⟨hdead_false d0 (Or.inl rfl), hdead_false d1 (Or.inr (Or.inl rfl)),
        hdead_false d2 (Or.inr (Or.inr rfl))⟩
    · intro i hstr
      set ci := s.col i
      have hfi : f' (bdry m hm ⟨i.val, by omega⟩) = ci := by
        simp only [bdry, i.isLt, ↓reduceDIte, f', extend, show m - 1 < m by omega, ci]
        exact (stateOf_col hm f i).symm
      have hno_reach : ∀ j : Fin 3, ¬ SameComp f' (bdry m hm ⟨i.val, by omega⟩) (j, ⟨m, by omega⟩) := by
        intro j hsc
        have hbj : bdry m hm ⟨j.val + 3, by omega⟩ = (j, ⟨m, by omega⟩) := by
          ext <;> simp [bdry, show ¬ (j.val + 3 < 3) by omega]
        rw [← hbj] at hsc
        have hR : R ⟨i.val, by omega⟩ ⟨j.val + 3, by omega⟩ = true :=
          (sameComp_extend_iff hm f d0 d1 d2 ⟨i.val, by omega⟩ ⟨j.val + 3, by omega⟩).mp hsc
        have hf := hstr j
        rw [hR] at hf; exact Bool.false_ne_true hf.symm
      have hnot_m : ∀ r : Fin 3, f' (r, ⟨m, by omega⟩) ≠ ci := by
        intro r hr
        obtain ⟨j, hj⟩ := hpres' ci ⟨r, hr⟩ (bdry m hm ⟨i.val, by omega⟩) hfi
        exact hno_reach j hj
      obtain ⟨h1, h3, hcc⟩ := habs' ci hnot_m ⟨bdry m hm ⟨i.val, by omega⟩, hfi⟩
      refine ⟨h1, h3, fun i2 hi2 => ?_, ?_, ?_, ?_⟩
      · have hfi2 : f' (bdry m hm ⟨i2.val, by omega⟩) = ci := by
          simp only [bdry, i2.isLt, ↓reduceDIte, f', extend, show m - 1 < m by omega, ← hi2]
          exact (stateOf_col hm f i2).symm
        have hsc : SameComp f' (bdry m hm ⟨i.val, by omega⟩) (bdry m hm ⟨i2.val, by omega⟩) :=
          ⟨by rw [hfi, hfi2], by simpa [hfi] using hcc _ _ hfi hfi2⟩
        exact (sameComp_extend_iff hm f d0 d1 d2 ⟨i.val, by omega⟩ ⟨i2.val, by omega⟩).mp hsc
      · exact fun h => hnot_m 0 (by simp [hcol_m, h])
      · exact fun h => hnot_m 1 (by simp [hcol_m, h])
      · exact fun h => hnot_m 2 (by simp [hcol_m, h])
  · rintro ⟨⟨hc0_f, hc2_f, hpres_f, habs_f⟩, ⟨hd0, hd1, hd2⟩, hstr_ok⟩
    refine ⟨by simpa [f', extend, hm0] using hc0_f, by simpa [f', extend, hm0] using hc2_f, ?_, ?_⟩
    · intro c ⟨r0, hr0⟩ u hfu
      by_cases hum : u.2.val = m
      · have hu_eq : u = (u.1, ⟨m, by omega⟩) := by ext; rfl; exact hum
        exact ⟨u.1, by rw [hu_eq]; exact sameComp_refl f' _⟩
      · have hult : u.2.val < m := by omega
        have hfu_f : f (u.1, ⟨u.2.val, hult⟩) = c := by simpa [f', extend, hult] using hfu
        have hcm : d0 = c ∨ d1 = c ∨ d2 = c := (hmem_m c).mp ⟨r0, hr0⟩
        have hnot_dead : s.dead c = false := by
          rcases hcm with rfl | rfl | rfl <;> assumption
        have hex_prev : ∃ i : Fin 3, f (i, ⟨m - 1, by omega⟩) = c := by
          by_contra hno
          push_neg at hno
          have hdt : s.dead c = true := (stateOf_dead_iff hm f c).mpr ⟨⟨(u.1, ⟨u.2.val, hult⟩), hfu_f⟩, hno⟩
          rw [hdt] at hnot_dead; exact Bool.false_ne_true hnot_dead.symm
        obtain ⟨i, hi_sc⟩ := hpres_f c hex_prev (u.1, ⟨u.2.val, hult⟩) hfu_f
        have hfi : s.col i = c := by rw [stateOf_col]; exact hi_sc.1.symm.trans hfu_f
        have hreach : ∃ j : Fin 3, R ⟨i.val, by omega⟩ ⟨j.val + 3, by omega⟩ = true := by
          by_contra hno
          push_neg at hno
          have hall : ∀ j : Fin 3, R ⟨i.val, by omega⟩ ⟨j.val + 3, by omega⟩ = false :=
            fun j => Bool.eq_false_iff.mpr (hno j)
          obtain ⟨_, _, _, hnd0, hnd1, hnd2⟩ := hstr_ok i hall
          rw [hfi] at hnd0 hnd1 hnd2
          rcases hcm with h | h | h
          · exact hnd0 h
          · exact hnd1 h
          · exact hnd2 h
        obtain ⟨j, hjR⟩ := hreach
        have hsc1 : SameComp f' u (bdry m hm ⟨i.val, by omega⟩) := by
          have hl := sameComp_lift f d0 d1 d2 hi_sc
          have hu_eq : (u.1, (⟨u.2.val, by omega⟩ : Fin (m + 1))) = u := by ext <;> rfl
          have hb_eq : (i, (⟨m - 1, by omega⟩ : Fin (m + 1))) = bdry m hm ⟨i.val, by omega⟩ := by
            ext <;> simp [bdry, i.isLt]
          rwa [hu_eq, hb_eq] at hl
        have hsc2 : SameComp f' (bdry m hm ⟨i.val, by omega⟩) (j, ⟨m, by omega⟩) := by
          have hbj : bdry m hm ⟨j.val + 3, by omega⟩ = (j, ⟨m, by omega⟩) := by
            ext <;> simp [bdry, show ¬ (j.val + 3 < 3) by omega]
          rw [← hbj]
          exact (sameComp_extend_iff hm f d0 d1 d2 ⟨i.val, by omega⟩ ⟨j.val + 3, by omega⟩).mpr hjR
        exact ⟨j, sameComp_trans hsc1 hsc2⟩
    · intro c habs_c ⟨u0, hfu0⟩
      have hu0_lt : u0.2.val < m := by
        by_contra hge
        have : u0 = (u0.1, ⟨m, by omega⟩) := by ext; rfl; dsimp; omega
        rw [this] at hfu0
        exact habs_c u0.1 hfu0
      have hfu0_f : f (u0.1, ⟨u0.2.val, hu0_lt⟩) = c := by simpa [f', extend, hu0_lt] using hfu0
      by_cases hex_prev : ∃ i : Fin 3, f (i, ⟨m - 1, by omega⟩) = c
      · obtain ⟨i0, hi0⟩ := hex_prev
        have hsi0 : s.col i0 = c := by rw [stateOf_col]; exact hi0
        have hall_str : ∀ j : Fin 3, R ⟨i0.val, by omega⟩ ⟨j.val + 3, by omega⟩ = false := by
          intro j
          cases hR : R ⟨i0.val, by omega⟩ ⟨j.val + 3, by omega⟩
          · rfl
          · exfalso
            have hsc := (sameComp_extend_iff hm f d0 d1 d2 ⟨i0.val, by omega⟩ ⟨j.val + 3, by omega⟩).mpr hR
            have hbi : f' (bdry m hm ⟨i0.val, by omega⟩) = c := by
              simp [bdry, i0.isLt, f', extend, show m - 1 < m by omega, hi0]
            have hbj : bdry m hm ⟨j.val + 3, by omega⟩ = (j, ⟨m, by omega⟩) := by
              ext <;> simp [bdry, show ¬ (j.val + 3 < 3) by omega]
            rw [hbj] at hsc
            exact habs_c j (hsc.1.symm.trans hbi)
        obtain ⟨h1, h3, hconn_i0, _, _, _⟩ := hstr_ok i0 hall_str
        rw [hsi0] at h1 h3 hconn_i0
        refine ⟨h1, h3, fun a b ha hb => ?_⟩
        have halt : a.2.val < m := by
          by_contra hge; have : a = (a.1, ⟨m, by omega⟩) := by ext; rfl; dsimp; omega
          rw [this] at ha; exact habs_c a.1 ha
        have hblt : b.2.val < m := by
          by_contra hge; have : b = (b.1, ⟨m, by omega⟩) := by ext; rfl; dsimp; omega
          rw [this] at hb; exact habs_c b.1 hb
        obtain ⟨ia, hia⟩ := hpres_f c ⟨i0, hi0⟩ (a.1, ⟨a.2.val, halt⟩) (by simpa [f', extend, halt] using ha)
        obtain ⟨ib, hib⟩ := hpres_f c ⟨i0, hi0⟩ (b.1, ⟨b.2.val, hblt⟩) (by simpa [f', extend, hblt] using hb)
        have hia_col : s.col ia = c := by rw [stateOf_col]; exact hia.1.symm.trans (by simpa [f', extend, halt] using ha)
        have hib_col : s.col ib = c := by rw [stateOf_col]; exact hib.1.symm.trans (by simpa [f', extend, hblt] using hb)
        have hsc_a : SameComp f' a (bdry m hm ⟨ia.val, by omega⟩) := by
          have hl := sameComp_lift f d0 d1 d2 hia
          have ha_eq : (a.1, (⟨a.2.val, by omega⟩ : Fin (m + 1))) = a := by ext <;> rfl
          have hb_eq : (ia, (⟨m - 1, by omega⟩ : Fin (m + 1))) = bdry m hm ⟨ia.val, by omega⟩ := by
            ext <;> simp [bdry, ia.isLt]
          rwa [ha_eq, hb_eq] at hl
        have hsc_b : SameComp f' b (bdry m hm ⟨ib.val, by omega⟩) := by
          have hl := sameComp_lift f d0 d1 d2 hib
          have hb_eq0 : (b.1, (⟨b.2.val, by omega⟩ : Fin (m + 1))) = b := by ext <;> rfl
          have hb_eq : (ib, (⟨m - 1, by omega⟩ : Fin (m + 1))) = bdry m hm ⟨ib.val, by omega⟩ := by
            ext <;> simp [bdry, ib.isLt]
          rwa [hb_eq0, hb_eq] at hl
        have hsc_i0a := (sameComp_extend_iff hm f d0 d1 d2 ⟨i0.val, by omega⟩ ⟨ia.val, by omega⟩).mpr (hconn_i0 ia hia_col)
        have hsc_i0b := (sameComp_extend_iff hm f d0 d1 d2 ⟨i0.val, by omega⟩ ⟨ib.val, by omega⟩).mpr (hconn_i0 ib hib_col)
        have htot := sameComp_trans (sameComp_trans hsc_a (sameComp_symm hsc_i0a)) (sameComp_trans hsc_i0b (sameComp_symm hsc_b))
        simpa [ha] using htot.2
      · push_neg at hex_prev
        obtain ⟨h1, h3, hcc⟩ := habs_f c hex_prev ⟨(u0.1, ⟨u0.2.val, hu0_lt⟩), hfu0_f⟩
        refine ⟨h1, h3, fun a b ha hb => ?_⟩
        have halt : a.2.val < m := by
          by_contra hge; have : a = (a.1, ⟨m, by omega⟩) := by ext; rfl; dsimp; omega
          rw [this] at ha; exact habs_c a.1 ha
        have hblt : b.2.val < m := by
          by_contra hge; have : b = (b.1, ⟨m, by omega⟩) := by ext; rfl; dsimp; omega
          rw [this] at hb; exact habs_c b.1 hb
        have hfa : f (a.1, ⟨a.2.val, halt⟩) = c := by simpa [f', extend, halt] using ha
        have hfb : f (b.1, ⟨b.2.val, hblt⟩) = c := by simpa [f', extend, hblt] using hb
        have hsc : SameComp f (a.1, ⟨a.2.val, halt⟩) (b.1, ⟨b.2.val, hblt⟩) :=
          ⟨by rw [hfa, hfb], by simpa [hfa] using hcc _ _ hfa hfb⟩
        have hl := sameComp_lift f d0 d1 d2 hsc
        have ha_eq : (a.1, (⟨a.2.val, by omega⟩ : Fin (m + 1))) = a := by ext <;> rfl
        have hb_eq : (b.1, (⟨b.2.val, by omega⟩ : Fin (m + 1))) = b := by ext <;> rfl
        rw [ha_eq, hb_eq] at hl
        simpa [f', ha] using hl.2

private lemma step_stateOf_extend {m : ℕ} (hm : 1 ≤ m) (f : Fin 3 × Fin m → Fin 4)
    (d0 d1 d2 : Fin 4) (hsome : (step (stateOf hm f) d0 d1 d2).isSome) :
    step (stateOf hm f) d0 d1 d2 = some (stateOf (by omega : 1 ≤ m + 1) (extend f d0 d1 d2)) := by
  set s := stateOf hm f
  set f' := extend f d0 d1 d2
  unfold step at hsome ⊢
  by_cases hdead : (s.dead d0 || s.dead d1 || s.dead d2) = true
  · rw [if_pos hdead] at hsome; simp at hsome
  · rw [if_neg hdead] at hsome ⊢
    by_cases hok : okStep s d0 d1 d2 = true
    · rw [if_pos hok] at hsome ⊢
      congr 1
      have hp01 : reach6 s d0 d1 d2 3 4 = (stateOf (by omega : 1 ≤ m + 1) f').p01 := by
        apply Bool.eq_iff_iff.mpr
        rw [← sameComp_extend_iff hm f d0 d1 d2 3 4]
        have h3 : bdry m hm 3 = (0, ⟨m, by omega⟩) := by ext <;> simp [bdry]
        have h4 : bdry m hm 4 = (1, ⟨m, by omega⟩) := by ext <;> simp [bdry]
        rw [h3, h4]
        simpa [RawState.pair] using (stateOf_pair_iff (by omega : 1 ≤ m + 1) f' 0 1).symm
      have hp02 : reach6 s d0 d1 d2 3 5 = (stateOf (by omega : 1 ≤ m + 1) f').p02 := by
        apply Bool.eq_iff_iff.mpr
        rw [← sameComp_extend_iff hm f d0 d1 d2 3 5]
        have h3 : bdry m hm 3 = (0, ⟨m, by omega⟩) := by ext <;> simp [bdry]
        have h5 : bdry m hm 5 = (2, ⟨m, by omega⟩) := by ext <;> simp [bdry]
        rw [h3, h5]
        simpa [RawState.pair] using (stateOf_pair_iff (by omega : 1 ≤ m + 1) f' 0 2).symm
      have hp12 : reach6 s d0 d1 d2 4 5 = (stateOf (by omega : 1 ≤ m + 1) f').p12 := by
        apply Bool.eq_iff_iff.mpr
        rw [← sameComp_extend_iff hm f d0 d1 d2 4 5]
        have h4 : bdry m hm 4 = (1, ⟨m, by omega⟩) := by ext <;> simp [bdry]
        have h5 : bdry m hm 5 = (2, ⟨m, by omega⟩) := by ext <;> simp [bdry]
        rw [h4, h5]
        simpa [RawState.pair] using (stateOf_pair_iff (by omega : 1 ≤ m + 1) f' 1 2).symm
      have hdead_eq : ∀ c : Fin 4,
          ((s.dead c || (s.c0 == c) || (s.c1 == c) || (s.c2 == c)) &&
            !((d0 == c) || (d1 == c) || (d2 == c))) =
          (stateOf (by omega : 1 ≤ m + 1) f').dead c := by
        intro c
        apply Bool.eq_iff_iff.mpr
        rw [stateOf_dead_iff]
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
          beq_iff_eq, beq_eq_false_iff_ne]
        have hno_m : (d0 ≠ c ∧ d1 ≠ c ∧ d2 ≠ c) ↔ ∀ r : Fin 3, f' (r, ⟨m, by omega⟩) ≠ c := by
          constructor
          · intro ⟨h0, h1, h2⟩ r; fin_cases r <;> simpa [f', extend]
          · intro hall
            exact ⟨by simpa [f', extend] using hall 0,
                   by simpa [f', extend] using hall 1,
                   by simpa [f', extend] using hall 2⟩
        constructor
        · rintro ⟨((hd | hc0) | hc1) | hc2, ⟨hnd0, hnd1⟩, hnd2⟩
          · have hall := hno_m.mp ⟨hnd0, hnd1, hnd2⟩
            rw [stateOf_dead_iff] at hd
            obtain ⟨⟨u, hfu⟩, _⟩ := hd
            exact ⟨⟨(u.1, ⟨u.2.val, by omega⟩), by simp [f', extend, u.2.isLt, hfu]⟩, hall⟩
          · exact ⟨⟨(0, ⟨m - 1, by omega⟩), by simp [f', extend, show m - 1 < m by omega, ← stateOf_col hm f 0]; exact hc0⟩,
              hno_m.mp ⟨hnd0, hnd1, hnd2⟩⟩
          · exact ⟨⟨(1, ⟨m - 1, by omega⟩), by simp [f', extend, show m - 1 < m by omega, ← stateOf_col hm f 1]; exact hc1⟩,
              hno_m.mp ⟨hnd0, hnd1, hnd2⟩⟩
          · exact ⟨⟨(2, ⟨m - 1, by omega⟩), by simp [f', extend, show m - 1 < m by omega, ← stateOf_col hm f 2]; exact hc2⟩,
              hno_m.mp ⟨hnd0, hnd1, hnd2⟩⟩
        · rintro ⟨⟨u, hfu⟩, hall⟩
          have ⟨hnd0, hnd1, hnd2⟩ := hno_m.mpr hall
          refine ⟨?_, ⟨hnd0, hnd1⟩, hnd2⟩
          have hult : u.2.val < m := by
            by_contra hge; have : u = (u.1, ⟨m, by omega⟩) := by ext; rfl; dsimp; omega
            rw [this] at hfu; exact hall u.1 hfu
          have hfu_f : f (u.1, ⟨u.2.val, hult⟩) = c := by simpa [f', extend, hult] using hfu
          by_cases h0 : s.c0 = c
          · exact Or.inl (Or.inl (Or.inr h0))
          · by_cases h1 : s.c1 = c
            · exact Or.inl (Or.inr h1)
            · by_cases h2 : s.c2 = c
              · exact Or.inr h2
              · left; left; left
                rw [stateOf_dead_iff]
                refine ⟨⟨(u.1, ⟨u.2.val, hult⟩), hfu_f⟩, fun r => ?_⟩
                fin_cases r
                · exact h0
                · exact h1
                · exact h2
      have hc0' : d0 = (stateOf (by omega : 1 ≤ m + 1) f').c0 := by simp [stateOf, f', extend]
      have hc1' : d1 = (stateOf (by omega : 1 ≤ m + 1) f').c1 := by simp [stateOf, f', extend]
      have hc2' : d2 = (stateOf (by omega : 1 ≤ m + 1) f').c2 := by simp [stateOf, f', extend]
      have hd0' := hdead_eq 0; have hd1' := hdead_eq 1
      have hd2' := hdead_eq 2; have hd3' := hdead_eq 3
      cases hst : stateOf (by omega : 1 ≤ m + 1) f' with
      | mk a0 a1 a2 q01 q02 q12 e0 e1 e2 e3 =>
        simp only [hst, RawState.dead] at hc0' hc1' hc2' hp01 hp02 hp12 hd0' hd1' hd2' hd3'
        dsimp only
        congr 1
        rw [RawState.mk.injEq]
        exact ⟨hc0', hc1', hc2', hp01, hp02, hp12, hd0', hd1', hd2', hd3'⟩
    · rw [if_neg hok] at hsome; simp at hsome

private lemma isCounted_iff_prefixOK {n : ℕ} (hn : 2 ≤ n) (f : Fin 3 × Fin n → Fin 4) :
    IsCounted f ↔ PrefixOK (by omega : 1 ≤ n) f ∧ isAccept (stateOf (by omega : 1 ≤ n) f) = true := by
  have hm : 1 ≤ n := by omega
  set s := stateOf hm f
  have hacc : isAccept s = true ↔
      f (0, ⟨n - 1, by omega⟩) = 1 ∧ f (2, ⟨n - 1, by omega⟩) = 3 ∧
      ∀ r1 r2 : Fin 3, f (r1, ⟨n - 1, by omega⟩) = f (r2, ⟨n - 1, by omega⟩) →
        SameComp f (r1, ⟨n - 1, by omega⟩) (r2, ⟨n - 1, by omega⟩) := by
    unfold isAccept
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
    have h01 : s.p01 = true ↔ SameComp f (0, ⟨n - 1, by omega⟩) (1, ⟨n - 1, by omega⟩) :=
      stateOf_pair_iff hm f 0 1
    have h02 : s.p02 = true ↔ SameComp f (0, ⟨n - 1, by omega⟩) (2, ⟨n - 1, by omega⟩) :=
      stateOf_pair_iff hm f 0 2
    have h12 : s.p12 = true ↔ SameComp f (1, ⟨n - 1, by omega⟩) (2, ⟨n - 1, by omega⟩) :=
      stateOf_pair_iff hm f 1 2
    have hc0 : s.c0 = f (0, ⟨n - 1, by omega⟩) := stateOf_col hm f 0
    have hc1 : s.c1 = f (1, ⟨n - 1, by omega⟩) := stateOf_col hm f 1
    have hc2 : s.c2 = f (2, ⟨n - 1, by omega⟩) := stateOf_col hm f 2
    rw [hc0, hc1, hc2, h01, h02, h12]
    constructor
    · rintro ⟨⟨⟨⟨h1, h3⟩, hp01⟩, hp02⟩, hp12⟩
      refine ⟨h1, h3, fun r1 r2 hfeq => ?_⟩
      fin_cases r1 <;> fin_cases r2
      · exact sameComp_refl f _
      · exact hp01.resolve_left (not_not.mpr hfeq)
      · exact hp02.resolve_left (not_not.mpr hfeq)
      · exact sameComp_symm (hp01.resolve_left (not_not.mpr hfeq.symm))
      · exact sameComp_refl f _
      · exact hp12.resolve_left (not_not.mpr hfeq)
      · exact sameComp_symm (hp02.resolve_left (not_not.mpr hfeq.symm))
      · exact sameComp_symm (hp12.resolve_left (not_not.mpr hfeq.symm))
      · exact sameComp_refl f _
    · rintro ⟨h1, h3, hall⟩
      refine ⟨⟨⟨⟨h1, h3⟩, ?_⟩, ?_⟩, ?_⟩
      · by_cases h : f (0, ⟨n - 1, by omega⟩) = f (1, ⟨n - 1, by omega⟩)
        · exact Or.inr (hall 0 1 h)
        · exact Or.inl h
      · by_cases h : f (0, ⟨n - 1, by omega⟩) = f (2, ⟨n - 1, by omega⟩)
        · exact Or.inr (hall 0 2 h)
        · exact Or.inl h
      · by_cases h : f (1, ⟨n - 1, by omega⟩) = f (2, ⟨n - 1, by omega⟩)
        · exact Or.inr (hall 1 2 h)
        · exact Or.inl h
  rw [hacc]
  constructor
  · rintro ⟨hcc, hcorn⟩
    have hc00 : f (0, ⟨0, hm⟩) = 0 := (hcorn (0, ⟨0, hm⟩)).1 rfl rfl
    have hc20 : f (2, ⟨0, hm⟩) = 2 := (hcorn (2, ⟨0, hm⟩)).2.2.1 rfl rfl
    have hc0n : f (0, ⟨n - 1, by omega⟩) = 1 := (hcorn (0, ⟨n - 1, by omega⟩)).2.1 rfl rfl
    have hc2n : f (2, ⟨n - 1, by omega⟩) = 3 := (hcorn (2, ⟨n - 1, by omega⟩)).2.2.2 rfl rfl
    refine ⟨⟨hc00, hc20, ?_, ?_⟩, hc0n, hc2n, ?_⟩
    · intro c ⟨r, hr⟩ u hfu
      exact ⟨r, ⟨by rw [hfu, hr], by simpa [hfu] using hcc c u (r, ⟨n - 1, by omega⟩) hfu hr⟩⟩
    · intro c habs _
      refine ⟨fun h => habs 0 (by rw [hc0n, h]), fun h => habs 2 (by rw [hc2n, h]), hcc c⟩
    · intro r1 r2 hfeq
      exact ⟨hfeq, hcc (f (r1, ⟨n - 1, by omega⟩)) _ _ rfl hfeq.symm⟩
  · rintro ⟨⟨hc00, hc20, hpres, habs⟩, hc0n, hc2n, hpair⟩
    refine ⟨fun c u v hfu hfv => ?_, fun u => ?_⟩
    · by_cases hex : ∃ r : Fin 3, f (r, ⟨n - 1, by omega⟩) = c
      · obtain ⟨r1, hr1⟩ := hpres c hex u hfu
        obtain ⟨r2, hr2⟩ := hpres c hex v hfv
        have hr12 := hpair r1 r2 (hr1.1.symm.trans (hfu.trans (hfv.symm.trans hr2.1)))
        have htot := sameComp_trans (sameComp_trans hr1 hr12) (sameComp_symm hr2)
        simpa [hfu] using htot.2
      · push_neg at hex
        exact (habs c hex ⟨u, hfu⟩).2.2 u v hfu hfv
    · refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
      · have : u = (0, ⟨0, hm⟩) := by ext; exact congrArg Fin.val h1; exact h2
        rw [this]; exact hc00
      · have : u = (0, ⟨n - 1, by omega⟩) := by ext; exact congrArg Fin.val h1; exact h2
        rw [this]; exact hc0n
      · have : u = (2, ⟨0, hm⟩) := by ext; exact congrArg Fin.val h1; exact h2
        rw [this]; exact hc20
      · have : u = (2, ⟨n - 1, by omega⟩) := by ext; exact congrArg Fin.val h1; exact h2
        rw [this]; exact hc2n

-- Part 2: Explicit 92-state automaton and polynomial certificate

private def stateOfIdx (i : Fin 92) : RawState :=
  match i.val with
  | 0 => ⟨0, 0, 2, false, false, false, false, false, false, false⟩
  | 1 => ⟨0, 1, 2, false, false, false, false, false, false, false⟩
  | 2 => ⟨0, 2, 2, false, false, false, false, false, false, false⟩
  | 3 => ⟨0, 3, 2, false, false, false, false, false, false, false⟩
  | 4 => ⟨0, 0, 0, true, false, false, false, false, true, false⟩
  | 5 => ⟨0, 0, 1, true, false, false, false, false, true, false⟩
  | 6 => ⟨0, 0, 2, true, false, false, false, false, false, false⟩
  | 7 => ⟨0, 0, 3, true, false, false, false, false, true, false⟩
  | 8 => ⟨0, 1, 0, false, false, false, false, false, true, false⟩
  | 9 => ⟨0, 1, 1, false, false, false, false, false, true, false⟩
  | 10 => ⟨0, 1, 3, false, false, false, false, false, true, false⟩
  | 11 => ⟨0, 2, 0, false, false, false, false, false, false, false⟩
  | 12 => ⟨0, 2, 1, false, false, false, false, false, false, false⟩
  | 13 => ⟨0, 2, 2, false, false, true, false, false, false, false⟩
  | 14 => ⟨0, 2, 3, false, false, false, false, false, false, false⟩
  | 15 => ⟨0, 3, 0, false, false, false, false, false, true, false⟩
  | 16 => ⟨0, 3, 1, false, false, false, false, false, true, false⟩
  | 17 => ⟨0, 3, 3, false, false, false, false, false, true, false⟩
  | 18 => ⟨1, 1, 1, true, false, false, true, false, true, false⟩
  | 19 => ⟨1, 1, 2, true, false, false, true, false, false, false⟩
  | 20 => ⟨1, 1, 3, true, false, false, true, false, true, false⟩
  | 21 => ⟨1, 2, 1, false, false, false, true, false, false, false⟩
  | 22 => ⟨1, 2, 2, false, false, true, true, false, false, false⟩
  | 23 => ⟨1, 2, 3, false, false, false, true, false, false, false⟩
  | 24 => ⟨1, 3, 1, false, false, false, true, false, true, false⟩
  | 25 => ⟨1, 3, 2, false, false, false, true, false, false, false⟩
  | 26 => ⟨1, 3, 3, false, false, false, true, false, true, false⟩
  | 27 => ⟨2, 1, 2, false, false, false, true, false, false, false⟩
  | 28 => ⟨3, 1, 1, false, false, false, true, false, true, false⟩
  | 29 => ⟨3, 1, 2, false, false, false, true, false, false, false⟩
  | 30 => ⟨3, 1, 3, false, false, false, true, false, true, false⟩
  | 31 => ⟨2, 2, 1, true, false, false, true, false, false, false⟩
  | 32 => ⟨2, 2, 2, true, true, true, true, false, false, false⟩
  | 33 => ⟨2, 2, 3, true, false, false, true, false, false, false⟩
  | 34 => ⟨2, 3, 2, false, false, false, true, false, false, false⟩
  | 35 => ⟨3, 2, 1, false, false, false, true, false, false, false⟩
  | 36 => ⟨3, 2, 2, false, false, true, true, false, false, false⟩
  | 37 => ⟨3, 2, 3, false, false, false, true, false, false, false⟩
  | 38 => ⟨3, 3, 1, true, false, false, true, false, true, false⟩
  | 39 => ⟨3, 3, 2, true, false, false, true, false, false, false⟩
  | 40 => ⟨3, 3, 3, true, false, false, true, false, true, false⟩
  | 41 => ⟨0, 0, 0, true, true, true, false, false, true, false⟩
  | 42 => ⟨1, 0, 0, false, false, true, false, false, true, false⟩
  | 43 => ⟨1, 0, 1, false, false, false, false, false, true, false⟩
  | 44 => ⟨1, 0, 3, false, false, false, false, false, true, false⟩
  | 45 => ⟨3, 0, 0, false, false, true, false, false, true, false⟩
  | 46 => ⟨3, 0, 1, false, false, false, false, false, true, false⟩
  | 47 => ⟨3, 0, 3, false, false, false, false, false, true, false⟩
  | 48 => ⟨0, 1, 1, false, false, true, false, false, true, false⟩
  | 49 => ⟨1, 1, 1, false, false, true, true, false, true, false⟩
  | 50 => ⟨1, 1, 3, false, false, false, true, false, true, false⟩
  | 51 => ⟨3, 1, 1, false, false, true, true, false, true, false⟩
  | 52 => ⟨3, 3, 1, false, false, false, true, false, true, false⟩
  | 53 => ⟨1, 0, 0, false, false, false, false, false, true, false⟩
  | 54 => ⟨1, 0, 2, false, false, false, false, false, false, false⟩
  | 55 => ⟨1, 1, 1, false, false, false, true, false, true, false⟩
  | 56 => ⟨1, 1, 2, false, false, false, true, false, false, false⟩
  | 57 => ⟨2, 0, 2, false, false, false, false, false, false, false⟩
  | 58 => ⟨2, 2, 1, false, false, false, true, false, false, false⟩
  | 59 => ⟨2, 2, 2, false, false, true, true, false, false, false⟩
  | 60 => ⟨2, 2, 3, false, false, false, true, false, false, false⟩
  | 61 => ⟨3, 0, 0, false, false, false, false, false, true, false⟩
  | 62 => ⟨3, 0, 2, false, false, false, false, false, false, false⟩
  | 63 => ⟨3, 3, 2, false, false, false, true, false, false, false⟩
  | 64 => ⟨3, 3, 3, false, false, false, true, false, true, false⟩
  | 65 => ⟨0, 3, 3, false, false, true, false, false, true, false⟩
  | 66 => ⟨1, 3, 3, false, false, true, true, false, true, false⟩
  | 67 => ⟨3, 3, 3, false, false, true, true, false, true, false⟩
  | 68 => ⟨1, 1, 1, true, true, true, true, false, true, false⟩
  | 69 => ⟨0, 0, 0, false, false, true, false, false, true, false⟩
  | 70 => ⟨0, 0, 1, false, false, false, false, false, true, false⟩
  | 71 => ⟨0, 0, 3, false, false, false, false, false, true, false⟩
  | 72 => ⟨2, 1, 1, false, false, true, true, false, false, false⟩
  | 73 => ⟨2, 1, 3, false, false, false, true, false, false, false⟩
  | 74 => ⟨2, 3, 1, false, false, false, true, false, false, false⟩
  | 75 => ⟨0, 0, 0, false, false, false, false, false, true, false⟩
  | 76 => ⟨2, 1, 1, false, false, false, true, false, false, false⟩
  | 77 => ⟨2, 1, 2, false, true, false, true, false, false, false⟩
  | 78 => ⟨2, 3, 2, false, true, false, true, false, false, false⟩
  | 79 => ⟨2, 3, 3, false, false, false, true, false, false, false⟩
  | 80 => ⟨2, 3, 3, false, false, true, true, false, false, false⟩
  | 81 => ⟨3, 3, 3, true, true, true, true, false, true, false⟩
  | 82 => ⟨0, 1, 0, false, true, false, false, false, true, false⟩
  | 83 => ⟨0, 3, 0, false, true, false, false, false, true, false⟩
  | 84 => ⟨1, 1, 0, false, false, false, false, false, true, false⟩
  | 85 => ⟨1, 3, 0, false, false, false, false, false, true, false⟩
  | 86 => ⟨3, 1, 0, false, false, false, false, false, true, false⟩
  | 87 => ⟨3, 3, 0, false, false, false, false, false, true, false⟩
  | 88 => ⟨1, 3, 1, false, true, false, true, false, true, false⟩
  | 89 => ⟨3, 1, 3, false, true, false, true, false, true, false⟩
  | 90 => ⟨1, 1, 0, true, false, false, false, false, true, false⟩
  | 91 => ⟨3, 3, 0, true, false, false, false, false, true, false⟩
  | _ => ⟨0, 0, 2, false, false, false, false, false, false, false⟩

private def findState (s : RawState) : Option (Fin 92) :=
  match s.c0.val, s.c1.val, s.c2.val with
  | 0, 0, 0 => if s == ⟨0, 0, 0, true, false, false, false, false, true, false⟩ then some ⟨4, by decide⟩ else if s == ⟨0, 0, 0, true, true, true, false, false, true, false⟩ then some ⟨41, by decide⟩ else if s == ⟨0, 0, 0, false, false, true, false, false, true, false⟩ then some ⟨69, by decide⟩ else if s == ⟨0, 0, 0, false, false, false, false, false, true, false⟩ then some ⟨75, by decide⟩ else none
  | 0, 0, 1 => if s == ⟨0, 0, 1, true, false, false, false, false, true, false⟩ then some ⟨5, by decide⟩ else if s == ⟨0, 0, 1, false, false, false, false, false, true, false⟩ then some ⟨70, by decide⟩ else none
  | 0, 0, 2 => if s == ⟨0, 0, 2, false, false, false, false, false, false, false⟩ then some ⟨0, by decide⟩ else if s == ⟨0, 0, 2, true, false, false, false, false, false, false⟩ then some ⟨6, by decide⟩ else none
  | 0, 0, 3 => if s == ⟨0, 0, 3, true, false, false, false, false, true, false⟩ then some ⟨7, by decide⟩ else if s == ⟨0, 0, 3, false, false, false, false, false, true, false⟩ then some ⟨71, by decide⟩ else none
  | 0, 1, 0 => if s == ⟨0, 1, 0, false, false, false, false, false, true, false⟩ then some ⟨8, by decide⟩ else if s == ⟨0, 1, 0, false, true, false, false, false, true, false⟩ then some ⟨82, by decide⟩ else none
  | 0, 1, 1 => if s == ⟨0, 1, 1, false, false, false, false, false, true, false⟩ then some ⟨9, by decide⟩ else if s == ⟨0, 1, 1, false, false, true, false, false, true, false⟩ then some ⟨48, by decide⟩ else none
  | 0, 1, 2 => if s == ⟨0, 1, 2, false, false, false, false, false, false, false⟩ then some ⟨1, by decide⟩ else none
  | 0, 1, 3 => if s == ⟨0, 1, 3, false, false, false, false, false, true, false⟩ then some ⟨10, by decide⟩ else none
  | 0, 2, 0 => if s == ⟨0, 2, 0, false, false, false, false, false, false, false⟩ then some ⟨11, by decide⟩ else none
  | 0, 2, 1 => if s == ⟨0, 2, 1, false, false, false, false, false, false, false⟩ then some ⟨12, by decide⟩ else none
  | 0, 2, 2 => if s == ⟨0, 2, 2, false, false, false, false, false, false, false⟩ then some ⟨2, by decide⟩ else if s == ⟨0, 2, 2, false, false, true, false, false, false, false⟩ then some ⟨13, by decide⟩ else none
  | 0, 2, 3 => if s == ⟨0, 2, 3, false, false, false, false, false, false, false⟩ then some ⟨14, by decide⟩ else none
  | 0, 3, 0 => if s == ⟨0, 3, 0, false, false, false, false, false, true, false⟩ then some ⟨15, by decide⟩ else if s == ⟨0, 3, 0, false, true, false, false, false, true, false⟩ then some ⟨83, by decide⟩ else none
  | 0, 3, 1 => if s == ⟨0, 3, 1, false, false, false, false, false, true, false⟩ then some ⟨16, by decide⟩ else none
  | 0, 3, 2 => if s == ⟨0, 3, 2, false, false, false, false, false, false, false⟩ then some ⟨3, by decide⟩ else none
  | 0, 3, 3 => if s == ⟨0, 3, 3, false, false, false, false, false, true, false⟩ then some ⟨17, by decide⟩ else if s == ⟨0, 3, 3, false, false, true, false, false, true, false⟩ then some ⟨65, by decide⟩ else none
  | 1, 0, 0 => if s == ⟨1, 0, 0, false, false, true, false, false, true, false⟩ then some ⟨42, by decide⟩ else if s == ⟨1, 0, 0, false, false, false, false, false, true, false⟩ then some ⟨53, by decide⟩ else none
  | 1, 0, 1 => if s == ⟨1, 0, 1, false, false, false, false, false, true, false⟩ then some ⟨43, by decide⟩ else none
  | 1, 0, 2 => if s == ⟨1, 0, 2, false, false, false, false, false, false, false⟩ then some ⟨54, by decide⟩ else none
  | 1, 0, 3 => if s == ⟨1, 0, 3, false, false, false, false, false, true, false⟩ then some ⟨44, by decide⟩ else none
  | 1, 1, 0 => if s == ⟨1, 1, 0, false, false, false, false, false, true, false⟩ then some ⟨84, by decide⟩ else if s == ⟨1, 1, 0, true, false, false, false, false, true, false⟩ then some ⟨90, by decide⟩ else none
  | 1, 1, 1 => if s == ⟨1, 1, 1, true, false, false, true, false, true, false⟩ then some ⟨18, by decide⟩ else if s == ⟨1, 1, 1, false, false, true, true, false, true, false⟩ then some ⟨49, by decide⟩ else if s == ⟨1, 1, 1, false, false, false, true, false, true, false⟩ then some ⟨55, by decide⟩ else if s == ⟨1, 1, 1, true, true, true, true, false, true, false⟩ then some ⟨68, by decide⟩ else none
  | 1, 1, 2 => if s == ⟨1, 1, 2, true, false, false, true, false, false, false⟩ then some ⟨19, by decide⟩ else if s == ⟨1, 1, 2, false, false, false, true, false, false, false⟩ then some ⟨56, by decide⟩ else none
  | 1, 1, 3 => if s == ⟨1, 1, 3, true, false, false, true, false, true, false⟩ then some ⟨20, by decide⟩ else if s == ⟨1, 1, 3, false, false, false, true, false, true, false⟩ then some ⟨50, by decide⟩ else none
  | 1, 2, 1 => if s == ⟨1, 2, 1, false, false, false, true, false, false, false⟩ then some ⟨21, by decide⟩ else none
  | 1, 2, 2 => if s == ⟨1, 2, 2, false, false, true, true, false, false, false⟩ then some ⟨22, by decide⟩ else none
  | 1, 2, 3 => if s == ⟨1, 2, 3, false, false, false, true, false, false, false⟩ then some ⟨23, by decide⟩ else none
  | 1, 3, 0 => if s == ⟨1, 3, 0, false, false, false, false, false, true, false⟩ then some ⟨85, by decide⟩ else none
  | 1, 3, 1 => if s == ⟨1, 3, 1, false, false, false, true, false, true, false⟩ then some ⟨24, by decide⟩ else if s == ⟨1, 3, 1, false, true, false, true, false, true, false⟩ then some ⟨88, by decide⟩ else none
  | 1, 3, 2 => if s == ⟨1, 3, 2, false, false, false, true, false, false, false⟩ then some ⟨25, by decide⟩ else none
  | 1, 3, 3 => if s == ⟨1, 3, 3, false, false, false, true, false, true, false⟩ then some ⟨26, by decide⟩ else if s == ⟨1, 3, 3, false, false, true, true, false, true, false⟩ then some ⟨66, by decide⟩ else none
  | 2, 0, 2 => if s == ⟨2, 0, 2, false, false, false, false, false, false, false⟩ then some ⟨57, by decide⟩ else none
  | 2, 1, 1 => if s == ⟨2, 1, 1, false, false, true, true, false, false, false⟩ then some ⟨72, by decide⟩ else if s == ⟨2, 1, 1, false, false, false, true, false, false, false⟩ then some ⟨76, by decide⟩ else none
  | 2, 1, 2 => if s == ⟨2, 1, 2, false, false, false, true, false, false, false⟩ then some ⟨27, by decide⟩ else if s == ⟨2, 1, 2, false, true, false, true, false, false, false⟩ then some ⟨77, by decide⟩ else none
  | 2, 1, 3 => if s == ⟨2, 1, 3, false, false, false, true, false, false, false⟩ then some ⟨73, by decide⟩ else none
  | 2, 2, 1 => if s == ⟨2, 2, 1, true, false, false, true, false, false, false⟩ then some ⟨31, by decide⟩ else if s == ⟨2, 2, 1, false, false, false, true, false, false, false⟩ then some ⟨58, by decide⟩ else none
  | 2, 2, 2 => if s == ⟨2, 2, 2, true, true, true, true, false, false, false⟩ then some ⟨32, by decide⟩ else if s == ⟨2, 2, 2, false, false, true, true, false, false, false⟩ then some ⟨59, by decide⟩ else none
  | 2, 2, 3 => if s == ⟨2, 2, 3, true, false, false, true, false, false, false⟩ then some ⟨33, by decide⟩ else if s == ⟨2, 2, 3, false, false, false, true, false, false, false⟩ then some ⟨60, by decide⟩ else none
  | 2, 3, 1 => if s == ⟨2, 3, 1, false, false, false, true, false, false, false⟩ then some ⟨74, by decide⟩ else none
  | 2, 3, 2 => if s == ⟨2, 3, 2, false, false, false, true, false, false, false⟩ then some ⟨34, by decide⟩ else if s == ⟨2, 3, 2, false, true, false, true, false, false, false⟩ then some ⟨78, by decide⟩ else none
  | 2, 3, 3 => if s == ⟨2, 3, 3, false, false, false, true, false, false, false⟩ then some ⟨79, by decide⟩ else if s == ⟨2, 3, 3, false, false, true, true, false, false, false⟩ then some ⟨80, by decide⟩ else none
  | 3, 0, 0 => if s == ⟨3, 0, 0, false, false, true, false, false, true, false⟩ then some ⟨45, by decide⟩ else if s == ⟨3, 0, 0, false, false, false, false, false, true, false⟩ then some ⟨61, by decide⟩ else none
  | 3, 0, 1 => if s == ⟨3, 0, 1, false, false, false, false, false, true, false⟩ then some ⟨46, by decide⟩ else none
  | 3, 0, 2 => if s == ⟨3, 0, 2, false, false, false, false, false, false, false⟩ then some ⟨62, by decide⟩ else none
  | 3, 0, 3 => if s == ⟨3, 0, 3, false, false, false, false, false, true, false⟩ then some ⟨47, by decide⟩ else none
  | 3, 1, 0 => if s == ⟨3, 1, 0, false, false, false, false, false, true, false⟩ then some ⟨86, by decide⟩ else none
  | 3, 1, 1 => if s == ⟨3, 1, 1, false, false, false, true, false, true, false⟩ then some ⟨28, by decide⟩ else if s == ⟨3, 1, 1, false, false, true, true, false, true, false⟩ then some ⟨51, by decide⟩ else none
  | 3, 1, 2 => if s == ⟨3, 1, 2, false, false, false, true, false, false, false⟩ then some ⟨29, by decide⟩ else none
  | 3, 1, 3 => if s == ⟨3, 1, 3, false, false, false, true, false, true, false⟩ then some ⟨30, by decide⟩ else if s == ⟨3, 1, 3, false, true, false, true, false, true, false⟩ then some ⟨89, by decide⟩ else none
  | 3, 2, 1 => if s == ⟨3, 2, 1, false, false, false, true, false, false, false⟩ then some ⟨35, by decide⟩ else none
  | 3, 2, 2 => if s == ⟨3, 2, 2, false, false, true, true, false, false, false⟩ then some ⟨36, by decide⟩ else none
  | 3, 2, 3 => if s == ⟨3, 2, 3, false, false, false, true, false, false, false⟩ then some ⟨37, by decide⟩ else none
  | 3, 3, 0 => if s == ⟨3, 3, 0, false, false, false, false, false, true, false⟩ then some ⟨87, by decide⟩ else if s == ⟨3, 3, 0, true, false, false, false, false, true, false⟩ then some ⟨91, by decide⟩ else none
  | 3, 3, 1 => if s == ⟨3, 3, 1, true, false, false, true, false, true, false⟩ then some ⟨38, by decide⟩ else if s == ⟨3, 3, 1, false, false, false, true, false, true, false⟩ then some ⟨52, by decide⟩ else none
  | 3, 3, 2 => if s == ⟨3, 3, 2, true, false, false, true, false, false, false⟩ then some ⟨39, by decide⟩ else if s == ⟨3, 3, 2, false, false, false, true, false, false, false⟩ then some ⟨63, by decide⟩ else none
  | 3, 3, 3 => if s == ⟨3, 3, 3, true, false, false, true, false, true, false⟩ then some ⟨40, by decide⟩ else if s == ⟨3, 3, 3, false, false, false, true, false, true, false⟩ then some ⟨64, by decide⟩ else if s == ⟨3, 3, 3, false, false, true, true, false, true, false⟩ then some ⟨67, by decide⟩ else if s == ⟨3, 3, 3, true, true, true, true, false, true, false⟩ then some ⟨81, by decide⟩ else none
  | _, _, _ => none

private def preds (j : Fin 92) : List (Fin 92) :=
  match j.val with
  | 0 => [⟨13, by decide⟩]
  | 1 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩, ⟨13, by decide⟩]
  | 2 => []
  | 3 => [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨13, by decide⟩]
  | 4 => [⟨0, by decide⟩, ⟨6, by decide⟩]
  | 5 => [⟨0, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨41, by decide⟩, ⟨69, by decide⟩, ⟨70, by decide⟩, ⟨75, by decide⟩]
  | 6 => [⟨0, by decide⟩, ⟨6, by decide⟩]
  | 7 => [⟨0, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨41, by decide⟩, ⟨69, by decide⟩, ⟨71, by decide⟩, ⟨75, by decide⟩]
  | 8 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨48, by decide⟩, ⟨70, by decide⟩, ⟨75, by decide⟩, ⟨90, by decide⟩]
  | 9 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩, ⟨13, by decide⟩, ⟨41, by decide⟩, ⟨69, by decide⟩, ⟨82, by decide⟩]
  | 10 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨41, by decide⟩, ⟨48, by decide⟩, ⟨65, by decide⟩, ⟨69, by decide⟩, ⟨70, by decide⟩, ⟨71, by decide⟩, ⟨82, by decide⟩]
  | 11 => [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩]
  | 12 => [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩]
  | 13 => [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨13, by decide⟩]
  | 14 => [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩]
  | 15 => [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨65, by decide⟩, ⟨71, by decide⟩, ⟨75, by decide⟩, ⟨91, by decide⟩]
  | 16 => [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨41, by decide⟩, ⟨48, by decide⟩, ⟨65, by decide⟩, ⟨69, by decide⟩, ⟨70, by decide⟩, ⟨71, by decide⟩, ⟨83, by decide⟩]
  | 17 => [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨13, by decide⟩, ⟨41, by decide⟩, ⟨69, by decide⟩, ⟨83, by decide⟩]
  | 18 => [⟨1, by decide⟩, ⟨19, by decide⟩, ⟨56, by decide⟩, ⟨77, by decide⟩, ⟨82, by decide⟩, ⟨84, by decide⟩, ⟨90, by decide⟩]
  | 19 => [⟨1, by decide⟩, ⟨19, by decide⟩, ⟨56, by decide⟩, ⟨77, by decide⟩]
  | 20 => [⟨1, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩, ⟨48, by decide⟩, ⟨49, by decide⟩, ⟨50, by decide⟩, ⟨55, by decide⟩, ⟨56, by decide⟩, ⟨68, by decide⟩, ⟨72, by decide⟩, ⟨73, by decide⟩, ⟨76, by decide⟩, ⟨77, by decide⟩, ⟨82, by decide⟩, ⟨84, by decide⟩, ⟨89, by decide⟩, ⟨90, by decide⟩]
  | 21 => [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩, ⟨54, by decide⟩, ⟨56, by decide⟩, ⟨77, by decide⟩]
  | 22 => [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨22, by decide⟩, ⟨32, by decide⟩, ⟨54, by decide⟩, ⟨56, by decide⟩, ⟨77, by decide⟩]
  | 23 => [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨19, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩, ⟨54, by decide⟩, ⟨56, by decide⟩, ⟨77, by decide⟩]
  | 24 => [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩, ⟨24, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩, ⟨38, by decide⟩, ⟨39, by decide⟩, ⟨40, by decide⟩, ⟨41, by decide⟩, ⟨42, by decide⟩, ⟨43, by decide⟩, ⟨44, by decide⟩, ⟨50, by decide⟩, ⟨54, by decide⟩, ⟨55, by decide⟩, ⟨56, by decide⟩, ⟨65, by decide⟩, ⟨66, by decide⟩, ⟨73, by decide⟩, ⟨74, by decide⟩, ⟨76, by decide⟩, ⟨77, by decide⟩, ⟨78, by decide⟩, ⟨79, by decide⟩, ⟨80, by decide⟩, ⟨81, by decide⟩, ⟨82, by decide⟩, ⟨83, by decide⟩, ⟨84, by decide⟩, ⟨85, by decide⟩, ⟨89, by decide⟩, ⟨90, by decide⟩, ⟨91, by decide⟩]
  | 25 => [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨22, by decide⟩, ⟨25, by decide⟩, ⟨32, by decide⟩, ⟨39, by decide⟩, ⟨54, by decide⟩, ⟨56, by decide⟩, ⟨77, by decide⟩, ⟨78, by decide⟩]
  | 26 => [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨22, by decide⟩, ⟨25, by decide⟩, ⟨32, by decide⟩, ⟨39, by decide⟩, ⟨41, by decide⟩, ⟨42, by decide⟩, ⟨48, by decide⟩, ⟨49, by decide⟩, ⟨54, by decide⟩, ⟨56, by decide⟩, ⟨68, by decide⟩, ⟨72, by decide⟩, ⟨77, by decide⟩, ⟨78, by decide⟩, ⟨82, by decide⟩, ⟨83, by decide⟩, ⟨84, by decide⟩, ⟨85, by decide⟩, ⟨88, by decide⟩, ⟨90, by decide⟩, ⟨91, by decide⟩]
  | 27 => [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩, ⟨12, by decide⟩, ⟨19, by decide⟩, ⟨27, by decide⟩, ⟨31, by decide⟩, ⟨57, by decide⟩, ⟨58, by decide⟩, ⟨72, by decide⟩, ⟨76, by decide⟩]
  | 28 => [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨29, by decide⟩, ⟨32, by decide⟩, ⟨36, by decide⟩, ⟨39, by decide⟩, ⟨41, by decide⟩, ⟨45, by decide⟩, ⟨62, by decide⟩, ⟨63, by decide⟩, ⟨65, by decide⟩, ⟨67, by decide⟩, ⟨77, by decide⟩, ⟨78, by decide⟩, ⟨80, by decide⟩, ⟨81, by decide⟩, ⟨82, by decide⟩, ⟨83, by decide⟩, ⟨86, by decide⟩, ⟨87, by decide⟩, ⟨89, by decide⟩, ⟨90, by decide⟩, ⟨91, by decide⟩]
  | 29 => [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨29, by decide⟩, ⟨32, by decide⟩, ⟨36, by decide⟩, ⟨39, by decide⟩, ⟨62, by decide⟩, ⟨63, by decide⟩, ⟨77, by decide⟩, ⟨78, by decide⟩]
  | 30 => [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩, ⟨28, by decide⟩, ⟨29, by decide⟩, ⟨30, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩, ⟨35, by decide⟩, ⟨36, by decide⟩, ⟨37, by decide⟩, ⟨38, by decide⟩, ⟨39, by decide⟩, ⟨40, by decide⟩, ⟨41, by decide⟩, ⟨45, by decide⟩, ⟨46, by decide⟩, ⟨47, by decide⟩, ⟨48, by decide⟩, ⟨51, by decide⟩, ⟨52, by decide⟩, ⟨62, by decide⟩, ⟨63, by decide⟩, ⟨64, by decide⟩, ⟨68, by decide⟩, ⟨72, by decide⟩, ⟨73, by decide⟩, ⟨74, by decide⟩, ⟨76, by decide⟩, ⟨77, by decide⟩, ⟨78, by decide⟩, ⟨79, by decide⟩, ⟨82, by decide⟩, ⟨83, by decide⟩, ⟨86, by decide⟩, ⟨87, by decide⟩, ⟨88, by decide⟩, ⟨90, by decide⟩, ⟨91, by decide⟩]
  | 31 => [⟨2, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩, ⟨58, by decide⟩, ⟨59, by decide⟩]
  | 32 => [⟨2, by decide⟩, ⟨13, by decide⟩, ⟨32, by decide⟩, ⟨59, by decide⟩]
  | 33 => [⟨2, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩, ⟨59, by decide⟩, ⟨60, by decide⟩]
  | 34 => [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨14, by decide⟩, ⟨33, by decide⟩, ⟨34, by decide⟩, ⟨39, by decide⟩, ⟨57, by decide⟩, ⟨60, by decide⟩, ⟨79, by decide⟩, ⟨80, by decide⟩]
  | 35 => [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩, ⟨35, by decide⟩, ⟨36, by decide⟩, ⟨39, by decide⟩, ⟨62, by decide⟩, ⟨63, by decide⟩, ⟨78, by decide⟩]
  | 36 => [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨13, by decide⟩, ⟨32, by decide⟩, ⟨36, by decide⟩, ⟨39, by decide⟩, ⟨62, by decide⟩, ⟨63, by decide⟩, ⟨78, by decide⟩]
  | 37 => [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩, ⟨36, by decide⟩, ⟨37, by decide⟩, ⟨39, by decide⟩, ⟨62, by decide⟩, ⟨63, by decide⟩, ⟨78, by decide⟩]
  | 38 => [⟨3, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨38, by decide⟩, ⟨39, by decide⟩, ⟨40, by decide⟩, ⟨52, by decide⟩, ⟨63, by decide⟩, ⟨64, by decide⟩, ⟨65, by decide⟩, ⟨67, by decide⟩, ⟨74, by decide⟩, ⟨78, by decide⟩, ⟨79, by decide⟩, ⟨80, by decide⟩, ⟨81, by decide⟩, ⟨83, by decide⟩, ⟨87, by decide⟩, ⟨88, by decide⟩, ⟨91, by decide⟩]
  | 39 => [⟨3, by decide⟩, ⟨39, by decide⟩, ⟨63, by decide⟩, ⟨78, by decide⟩]
  | 40 => [⟨3, by decide⟩, ⟨39, by decide⟩, ⟨63, by decide⟩, ⟨78, by decide⟩, ⟨83, by decide⟩, ⟨87, by decide⟩, ⟨91, by decide⟩]
  | 41 => [⟨4, by decide⟩, ⟨41, by decide⟩, ⟨69, by decide⟩, ⟨75, by decide⟩]
  | 42 => [⟨4, by decide⟩, ⟨41, by decide⟩, ⟨42, by decide⟩, ⟨53, by decide⟩, ⟨82, by decide⟩, ⟨84, by decide⟩, ⟨90, by decide⟩]
  | 43 => [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨41, by decide⟩, ⟨42, by decide⟩, ⟨43, by decide⟩, ⟨53, by decide⟩, ⟨54, by decide⟩, ⟨82, by decide⟩, ⟨84, by decide⟩, ⟨90, by decide⟩]
  | 44 => [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨41, by decide⟩, ⟨42, by decide⟩, ⟨44, by decide⟩, ⟨53, by decide⟩, ⟨54, by decide⟩, ⟨82, by decide⟩, ⟨84, by decide⟩, ⟨90, by decide⟩]
  | 45 => [⟨4, by decide⟩, ⟨41, by decide⟩, ⟨45, by decide⟩, ⟨61, by decide⟩, ⟨83, by decide⟩, ⟨87, by decide⟩, ⟨91, by decide⟩]
  | 46 => [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨41, by decide⟩, ⟨45, by decide⟩, ⟨46, by decide⟩, ⟨61, by decide⟩, ⟨62, by decide⟩, ⟨83, by decide⟩, ⟨87, by decide⟩, ⟨91, by decide⟩]
  | 47 => [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨41, by decide⟩, ⟨45, by decide⟩, ⟨47, by decide⟩, ⟨61, by decide⟩, ⟨62, by decide⟩, ⟨83, by decide⟩, ⟨87, by decide⟩, ⟨91, by decide⟩]
  | 48 => [⟨5, by decide⟩, ⟨9, by decide⟩, ⟨12, by decide⟩, ⟨48, by decide⟩, ⟨70, by decide⟩]
  | 49 => [⟨5, by decide⟩, ⟨12, by decide⟩, ⟨21, by decide⟩, ⟨31, by decide⟩, ⟨43, by decide⟩]
  | 50 => [⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩, ⟨41, by decide⟩, ⟨42, by decide⟩, ⟨43, by decide⟩, ⟨44, by decide⟩, ⟨54, by decide⟩, ⟨65, by decide⟩, ⟨66, by decide⟩, ⟨80, by decide⟩, ⟨81, by decide⟩]
  | 51 => [⟨5, by decide⟩, ⟨9, by decide⟩, ⟨12, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨28, by decide⟩, ⟨31, by decide⟩, ⟨35, by decide⟩, ⟨38, by decide⟩, ⟨46, by decide⟩, ⟨48, by decide⟩, ⟨51, by decide⟩, ⟨52, by decide⟩, ⟨68, by decide⟩, ⟨72, by decide⟩, ⟨74, by decide⟩, ⟨76, by decide⟩, ⟨88, by decide⟩]
  | 52 => [⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩, ⟨35, by decide⟩, ⟨36, by decide⟩, ⟨37, by decide⟩, ⟨41, by decide⟩, ⟨45, by decide⟩, ⟨46, by decide⟩, ⟨47, by decide⟩, ⟨48, by decide⟩, ⟨51, by decide⟩, ⟨62, by decide⟩, ⟨68, by decide⟩, ⟨72, by decide⟩]
  | 53 => [⟨6, by decide⟩, ⟨54, by decide⟩]
  | 54 => [⟨6, by decide⟩, ⟨54, by decide⟩]
  | 55 => [⟨6, by decide⟩, ⟨13, by decide⟩, ⟨22, by decide⟩, ⟨32, by decide⟩, ⟨41, by decide⟩, ⟨42, by decide⟩, ⟨54, by decide⟩]
  | 56 => [⟨6, by decide⟩, ⟨13, by decide⟩, ⟨22, by decide⟩, ⟨32, by decide⟩, ⟨54, by decide⟩]
  | 57 => [⟨6, by decide⟩, ⟨57, by decide⟩]
  | 58 => [⟨6, by decide⟩, ⟨57, by decide⟩, ⟨72, by decide⟩]
  | 59 => [⟨6, by decide⟩, ⟨57, by decide⟩]
  | 60 => [⟨6, by decide⟩, ⟨57, by decide⟩, ⟨80, by decide⟩]
  | 61 => [⟨6, by decide⟩, ⟨62, by decide⟩]
  | 62 => [⟨6, by decide⟩, ⟨62, by decide⟩]
  | 63 => [⟨6, by decide⟩, ⟨13, by decide⟩, ⟨32, by decide⟩, ⟨36, by decide⟩, ⟨62, by decide⟩]
  | 64 => [⟨6, by decide⟩, ⟨13, by decide⟩, ⟨32, by decide⟩, ⟨36, by decide⟩, ⟨41, by decide⟩, ⟨45, by decide⟩, ⟨62, by decide⟩]
  | 65 => [⟨7, by decide⟩, ⟨14, by decide⟩, ⟨17, by decide⟩, ⟨65, by decide⟩, ⟨71, by decide⟩]
  | 66 => [⟨7, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩, ⟨17, by decide⟩, ⟨20, by decide⟩, ⟨23, by decide⟩, ⟨26, by decide⟩, ⟨33, by decide⟩, ⟨40, by decide⟩, ⟨44, by decide⟩, ⟨50, by decide⟩, ⟨65, by decide⟩, ⟨66, by decide⟩, ⟨73, by decide⟩, ⟨79, by decide⟩, ⟨80, by decide⟩, ⟨81, by decide⟩, ⟨89, by decide⟩]
  | 67 => [⟨7, by decide⟩, ⟨14, by decide⟩, ⟨33, by decide⟩, ⟨37, by decide⟩, ⟨47, by decide⟩]
  | 68 => [⟨9, by decide⟩, ⟨18, by decide⟩, ⟨48, by decide⟩, ⟨49, by decide⟩, ⟨55, by decide⟩, ⟨68, by decide⟩, ⟨72, by decide⟩, ⟨76, by decide⟩]
  | 69 => [⟨11, by decide⟩]
  | 70 => [⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨48, by decide⟩]
  | 71 => [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨65, by decide⟩]
  | 72 => [⟨12, by decide⟩, ⟨31, by decide⟩, ⟨58, by decide⟩, ⟨72, by decide⟩, ⟨76, by decide⟩]
  | 73 => [⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩, ⟨58, by decide⟩, ⟨59, by decide⟩, ⟨60, by decide⟩, ⟨72, by decide⟩, ⟨73, by decide⟩, ⟨76, by decide⟩, ⟨77, by decide⟩, ⟨80, by decide⟩]
  | 74 => [⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩, ⟨58, by decide⟩, ⟨59, by decide⟩, ⟨60, by decide⟩, ⟨72, by decide⟩, ⟨74, by decide⟩, ⟨78, by decide⟩, ⟨79, by decide⟩, ⟨80, by decide⟩]
  | 75 => [⟨13, by decide⟩]
  | 76 => [⟨13, by decide⟩, ⟨32, by decide⟩, ⟨59, by decide⟩, ⟨77, by decide⟩]
  | 77 => [⟨13, by decide⟩, ⟨32, by decide⟩, ⟨59, by decide⟩, ⟨77, by decide⟩]
  | 78 => [⟨13, by decide⟩, ⟨32, by decide⟩, ⟨59, by decide⟩, ⟨78, by decide⟩]
  | 79 => [⟨13, by decide⟩, ⟨32, by decide⟩, ⟨59, by decide⟩, ⟨78, by decide⟩]
  | 80 => [⟨14, by decide⟩, ⟨33, by decide⟩, ⟨60, by decide⟩, ⟨79, by decide⟩, ⟨80, by decide⟩]
  | 81 => [⟨17, by decide⟩, ⟨40, by decide⟩, ⟨64, by decide⟩, ⟨65, by decide⟩, ⟨67, by decide⟩, ⟨79, by decide⟩, ⟨80, by decide⟩, ⟨81, by decide⟩]
  | 82 => [⟨41, by decide⟩, ⟨69, by decide⟩, ⟨82, by decide⟩]
  | 83 => [⟨41, by decide⟩, ⟨69, by decide⟩, ⟨83, by decide⟩]
  | 84 => [⟨41, by decide⟩, ⟨42, by decide⟩]
  | 85 => [⟨41, by decide⟩, ⟨42, by decide⟩, ⟨82, by decide⟩, ⟨83, by decide⟩, ⟨84, by decide⟩, ⟨85, by decide⟩, ⟨90, by decide⟩, ⟨91, by decide⟩]
  | 86 => [⟨41, by decide⟩, ⟨45, by decide⟩, ⟨82, by decide⟩, ⟨83, by decide⟩, ⟨86, by decide⟩, ⟨87, by decide⟩, ⟨90, by decide⟩, ⟨91, by decide⟩]
  | 87 => [⟨41, by decide⟩, ⟨45, by decide⟩]
  | 88 => [⟨48, by decide⟩, ⟨49, by decide⟩, ⟨68, by decide⟩, ⟨72, by decide⟩, ⟨88, by decide⟩]
  | 89 => [⟨65, by decide⟩, ⟨67, by decide⟩, ⟨80, by decide⟩, ⟨81, by decide⟩, ⟨89, by decide⟩]
  | 90 => [⟨82, by decide⟩, ⟨84, by decide⟩, ⟨90, by decide⟩]
  | 91 => [⟨83, by decide⟩, ⟨87, by decide⟩, ⟨91, by decide⟩]
  | _ => []

private def accList : List (Fin 92) :=
  [⟨20, by decide⟩, ⟨23, by decide⟩, ⟨44, by decide⟩, ⟨66, by decide⟩]

private def D2coeff (k : ℕ) : ℤ :=
  match k with
  | 0 => 1 | 1 => -13 | 2 => 75 | 3 => -253 | 4 => 553 | 5 => -819
  | 6 => 833 | 7 => -575 | 8 => 258 | 9 => -68 | 10 => 8 | _ => 0

private def Ptbl (j : Fin 92) (k : Fin 16) : ℤ :=
  if j.val < 46 then
    if j.val < 23 then
      if j.val < 11 then
        if j.val < 5 then
          if j.val < 2 then
            if j.val < 1 then
              match k.val with | 1 => 1 | 2 => -13 | 3 => 77 | 4 => -276 | 5 => 670 | 6 => -1166 | 7 => 1498 | 8 => -1436 | 9 => 1021 | 10 => -525 | 11 => 185 | 12 => -40 | 13 => 4 | _ => 0
            else
              match k.val with | 1 => 1 | 2 => -11 | 3 => 54 | 4 => -157 | 5 => 302 | 6 => -405 | 7 => 386 | 8 => -259 | 9 => 117 | 10 => -32 | 11 => 4 | _ => 0
          else
            if j.val < 3 then
              match k.val with | 1 => 1 | 2 => -13 | 3 => 75 | 4 => -253 | 5 => 553 | 6 => -819 | 7 => 833 | 8 => -575 | 9 => 258 | 10 => -68 | 11 => 8 | _ => 0
            else
              if j.val < 4 then
                match k.val with | 1 => 1 | 2 => -11 | 3 => 54 | 4 => -157 | 5 => 302 | 6 => -405 | 7 => 386 | 8 => -259 | 9 => 117 | 10 => -32 | 11 => 4 | _ => 0
              else
                match k.val with | 2 => 1 | 3 => -12 | 4 => 65 | 5 => -211 | 6 => 459 | 7 => -707 | 8 => 791 | 9 => -645 | 10 => 376 | 11 => -149 | 12 => 36 | 13 => -4 | _ => 0
        else
          if j.val < 8 then
            if j.val < 6 then
              match k.val with | 2 => 1 | 3 => -10 | 4 => 54 | 5 => -203 | 6 => 540 | 7 => -991 | 8 => 1228 | 9 => -1002 | 10 => 517 | 11 => -161 | 12 => 34 | 13 => -9 | 14 => 2 | _ => 0
            else
              if j.val < 7 then
                match k.val with | 2 => 1 | 3 => -12 | 4 => 65 | 5 => -211 | 6 => 459 | 7 => -707 | 8 => 791 | 9 => -645 | 10 => 376 | 11 => -149 | 12 => 36 | 13 => -4 | _ => 0
              else
                match k.val with | 2 => 1 | 3 => -10 | 4 => 54 | 5 => -203 | 6 => 540 | 7 => -991 | 8 => 1228 | 9 => -1002 | 10 => 517 | 11 => -161 | 12 => 34 | 13 => -9 | 14 => 2 | _ => 0
          else
            if j.val < 9 then
              match k.val with | 2 => 2 | 3 => -11 | 4 => 13 | 5 => 48 | 6 => -192 | 7 => 289 | 8 => -196 | 9 => 11 | 10 => 68 | 11 => -42 | 12 => 15 | 13 => -7 | 14 => 2 | _ => 0
            else
              if j.val < 10 then
                match k.val with | 2 => 2 | 3 => -21 | 4 => 99 | 5 => -276 | 6 => 499 | 7 => -597 | 8 => 457 | 9 => -198 | 10 => 27 | 11 => 12 | 12 => -4 | _ => 0
              else
                match k.val with | 2 => 2 | 3 => -11 | 4 => 27 | 5 => -52 | 6 => 95 | 7 => -125 | 8 => 93 | 9 => -30 | 10 => -1 | 11 => 2 | _ => 0
      else
        if j.val < 17 then
          if j.val < 14 then
            if j.val < 12 then
              match k.val with | 2 => 2 | 3 => -21 | 4 => 96 | 5 => -251 | 6 => 414 | 7 => -447 | 8 => 316 | 9 => -141 | 10 => 36 | 11 => -4 | _ => 0
            else
              if j.val < 13 then
                match k.val with | 2 => 2 | 3 => -21 | 4 => 96 | 5 => -251 | 6 => 414 | 7 => -447 | 8 => 316 | 9 => -141 | 10 => 36 | 11 => -4 | _ => 0
              else
                match k.val with | 2 => 2 | 3 => -23 | 4 => 117 | 5 => -347 | 6 => 665 | 7 => -861 | 8 => 763 | 9 => -457 | 10 => 177 | 11 => -40 | 12 => 4 | _ => 0
          else
            if j.val < 15 then
              match k.val with | 2 => 2 | 3 => -21 | 4 => 96 | 5 => -251 | 6 => 414 | 7 => -447 | 8 => 316 | 9 => -141 | 10 => 36 | 11 => -4 | _ => 0
            else
              if j.val < 16 then
                match k.val with | 2 => 2 | 3 => -11 | 4 => 13 | 5 => 48 | 6 => -192 | 7 => 289 | 8 => -196 | 9 => 11 | 10 => 68 | 11 => -42 | 12 => 15 | 13 => -7 | 14 => 2 | _ => 0
              else
                match k.val with | 2 => 2 | 3 => -11 | 4 => 27 | 5 => -52 | 6 => 95 | 7 => -125 | 8 => 93 | 9 => -30 | 10 => -1 | 11 => 2 | _ => 0
        else
          if j.val < 20 then
            if j.val < 18 then
              match k.val with | 2 => 2 | 3 => -21 | 4 => 99 | 5 => -276 | 6 => 499 | 7 => -597 | 8 => 457 | 9 => -198 | 10 => 27 | 11 => 12 | 12 => -4 | _ => 0
            else
              if j.val < 19 then
                match k.val with | 2 => 1 | 3 => -10 | 4 => 53 | 5 => -189 | 6 => 473 | 7 => -841 | 8 => 1073 | 9 => -983 | 10 => 634 | 11 => -273 | 12 => 70 | 13 => -8 | _ => 0
              else
                match k.val with | 2 => 1 | 3 => -10 | 4 => 53 | 5 => -194 | 6 => 509 | 7 => -947 | 8 => 1237 | 9 => -1125 | 10 => 704 | 11 => -299 | 12 => 86 | 13 => -17 | 14 => 2 | _ => 0
          else
            if j.val < 21 then
              match k.val with | 2 => 1 | 3 => -4 | 4 => 60 | 5 => -328 | 6 => 906 | 7 => -1561 | 8 => 1878 | 9 => -1672 | 10 => 1103 | 11 => -507 | 12 => 144 | 13 => -20 | _ => 0
            else
              if j.val < 22 then
                match k.val with | 2 => 2 | 3 => -12 | 4 => 27 | 5 => -27 | 6 => 10 | 7 => 7 | 8 => -52 | 9 => 150 | 10 => -216 | 11 => 165 | 12 => -61 | 13 => 5 | 14 => 2 | _ => 0
              else
                match k.val with | 2 => 2 | 3 => -17 | 4 => 67 | 5 => -166 | 6 => 288 | 7 => -355 | 8 => 294 | 9 => -138 | 10 => 10 | 11 => 26 | 12 => -13 | 13 => 2 | _ => 0
    else
      if j.val < 34 then
        if j.val < 28 then
          if j.val < 25 then
            if j.val < 24 then
              match k.val with | 2 => 2 | 3 => -12 | 4 => 27 | 5 => -27 | 6 => 10 | 7 => 7 | 8 => -52 | 9 => 150 | 10 => -216 | 11 => 165 | 12 => -61 | 13 => 5 | 14 => 2 | _ => 0
            else
              match k.val with | 2 => 2 | 3 => 16 | 4 => -80 | 5 => 276 | 6 => -758 | 7 => 1419 | 8 => -1760 | 9 => 1526 | 10 => -964 | 11 => 443 | 12 => -132 | 13 => 20 | _ => 0
          else
            if j.val < 26 then
              match k.val with | 2 => 2 | 3 => -12 | 4 => 27 | 5 => -19 | 6 => -56 | 7 => 235 | 8 => -478 | 9 => 610 | 10 => -496 | 11 => 251 | 12 => -77 | 13 => 15 | 14 => -2 | _ => 0
            else
              if j.val < 27 then
                match k.val with | 2 => 2 | 3 => -12 | 4 => 46 | 5 => -122 | 6 => 160 | 7 => 9 | 8 => -350 | 9 => 562 | 10 => -476 | 11 => 239 | 12 => -66 | 13 => 8 | _ => 0
              else
                match k.val with | 2 => 2 | 3 => -17 | 4 => 70 | 5 => -179 | 6 => 281 | 7 => -204 | 8 => -117 | 9 => 428 | 10 => -445 | 11 => 245 | 12 => -77 | 13 => 15 | 14 => -2 | _ => 0
        else
          if j.val < 31 then
            if j.val < 29 then
              match k.val with | 2 => 2 | 3 => -12 | 4 => 46 | 5 => -122 | 6 => 160 | 7 => 9 | 8 => -350 | 9 => 562 | 10 => -476 | 11 => 239 | 12 => -66 | 13 => 8 | _ => 0
            else
              if j.val < 30 then
                match k.val with | 2 => 2 | 3 => -12 | 4 => 27 | 5 => -19 | 6 => -56 | 7 => 235 | 8 => -478 | 9 => 610 | 10 => -496 | 11 => 251 | 12 => -77 | 13 => 15 | 14 => -2 | _ => 0
              else
                match k.val with | 2 => 2 | 3 => 16 | 4 => -80 | 5 => 276 | 6 => -758 | 7 => 1419 | 8 => -1760 | 9 => 1526 | 10 => -964 | 11 => 443 | 12 => -132 | 13 => 20 | _ => 0
          else
            if j.val < 32 then
              match k.val with | 2 => 1 | 3 => -7 | 4 => 16 | 6 => -62 | 7 => 94 | 8 => 24 | 9 => -235 | 10 => 319 | 11 => -209 | 12 => 64 | 13 => -3 | 14 => -2 | _ => 0
            else
              if j.val < 33 then
                match k.val with | 2 => 1 | 3 => -10 | 4 => 43 | 5 => -104 | 6 => 156 | 7 => -155 | 8 => 119 | 9 => -98 | 10 => 89 | 11 => -61 | 12 => 24 | 13 => -4 | _ => 0
              else
                match k.val with | 2 => 1 | 3 => -7 | 4 => 16 | 6 => -62 | 7 => 94 | 8 => 24 | 9 => -235 | 10 => 319 | 11 => -209 | 12 => 64 | 13 => -3 | 14 => -2 | _ => 0
      else
        if j.val < 40 then
          if j.val < 37 then
            if j.val < 35 then
              match k.val with | 2 => 2 | 3 => -17 | 4 => 70 | 5 => -179 | 6 => 281 | 7 => -204 | 8 => -117 | 9 => 428 | 10 => -445 | 11 => 245 | 12 => -77 | 13 => 15 | 14 => -2 | _ => 0
            else
              if j.val < 36 then
                match k.val with | 2 => 2 | 3 => -12 | 4 => 27 | 5 => -27 | 6 => 10 | 7 => 7 | 8 => -52 | 9 => 150 | 10 => -216 | 11 => 165 | 12 => -61 | 13 => 5 | 14 => 2 | _ => 0
              else
                match k.val with | 2 => 2 | 3 => -17 | 4 => 67 | 5 => -166 | 6 => 288 | 7 => -355 | 8 => 294 | 9 => -138 | 10 => 10 | 11 => 26 | 12 => -13 | 13 => 2 | _ => 0
          else
            if j.val < 38 then
              match k.val with | 2 => 2 | 3 => -12 | 4 => 27 | 5 => -27 | 6 => 10 | 7 => 7 | 8 => -52 | 9 => 150 | 10 => -216 | 11 => 165 | 12 => -61 | 13 => 5 | 14 => 2 | _ => 0
            else
              if j.val < 39 then
                match k.val with | 2 => 1 | 3 => -4 | 4 => 60 | 5 => -328 | 6 => 906 | 7 => -1561 | 8 => 1878 | 9 => -1672 | 10 => 1103 | 11 => -507 | 12 => 144 | 13 => -20 | _ => 0
              else
                match k.val with | 2 => 1 | 3 => -10 | 4 => 53 | 5 => -194 | 6 => 509 | 7 => -947 | 8 => 1237 | 9 => -1125 | 10 => 704 | 11 => -299 | 12 => 86 | 13 => -17 | 14 => 2 | _ => 0
        else
          if j.val < 43 then
            if j.val < 41 then
              match k.val with | 2 => 1 | 3 => -10 | 4 => 53 | 5 => -189 | 6 => 473 | 7 => -841 | 8 => 1073 | 9 => -983 | 10 => 634 | 11 => -273 | 12 => 70 | 13 => -8 | _ => 0
            else
              if j.val < 42 then
                match k.val with | 3 => 1 | 4 => -7 | 5 => 14 | 6 => 16 | 7 => -123 | 8 => 249 | 9 => -268 | 10 => 166 | 11 => -56 | 12 => 8 | _ => 0
              else
                match k.val with | 3 => 1 | 4 => -9 | 5 => 43 | 6 => -136 | 7 => 288 | 8 => -404 | 9 => 373 | 10 => -224 | 11 => 85 | 12 => -19 | 13 => 2 | _ => 0
          else
            if j.val < 44 then
              match k.val with | 3 => 3 | 4 => -27 | 5 => 124 | 6 => -372 | 7 => 758 | 8 => -1042 | 9 => 945 | 10 => -540 | 11 => 179 | 12 => -33 | 13 => 7 | 14 => -2 | _ => 0
            else
              if j.val < 45 then
                match k.val with | 3 => 3 | 4 => -27 | 5 => 124 | 6 => -372 | 7 => 758 | 8 => -1042 | 9 => 945 | 10 => -540 | 11 => 179 | 12 => -33 | 13 => 7 | 14 => -2 | _ => 0
              else
                match k.val with | 3 => 1 | 4 => -9 | 5 => 43 | 6 => -136 | 7 => 288 | 8 => -404 | 9 => 373 | 10 => -224 | 11 => 85 | 12 => -19 | 13 => 2 | _ => 0
  else
    if j.val < 69 then
      if j.val < 57 then
        if j.val < 51 then
          if j.val < 48 then
            if j.val < 47 then
              match k.val with | 3 => 3 | 4 => -27 | 5 => 124 | 6 => -372 | 7 => 758 | 8 => -1042 | 9 => 945 | 10 => -540 | 11 => 179 | 12 => -33 | 13 => 7 | 14 => -2 | _ => 0
            else
              match k.val with | 3 => 3 | 4 => -27 | 5 => 124 | 6 => -372 | 7 => 758 | 8 => -1042 | 9 => 945 | 10 => -540 | 11 => 179 | 12 => -33 | 13 => 7 | 14 => -2 | _ => 0
          else
            if j.val < 49 then
              match k.val with | 3 => 5 | 4 => -41 | 5 => 148 | 6 => -314 | 7 => 438 | 8 => -418 | 9 => 266 | 10 => -98 | 11 => 9 | 12 => 7 | 13 => -2 | _ => 0
            else
              if j.val < 50 then
                match k.val with | 3 => 6 | 4 => -47 | 5 => 166 | 6 => -357 | 7 => 530 | 8 => -579 | 9 => 474 | 10 => -283 | 11 => 116 | 12 => -30 | 13 => 4 | _ => 0
              else
                match k.val with | 3 => 18 | 4 => -128 | 5 => 480 | 6 => -1150 | 7 => 1883 | 8 => -2206 | 9 => 1904 | 10 => -1204 | 11 => 531 | 12 => -148 | 13 => 20 | _ => 0
        else
          if j.val < 54 then
            if j.val < 52 then
              match k.val with | 3 => 14 | 4 => -50 | 5 => 129 | 6 => -348 | 7 => 696 | 8 => -890 | 9 => 735 | 10 => -398 | 11 => 138 | 12 => -30 | 13 => 4 | _ => 0
            else
              if j.val < 53 then
                match k.val with | 3 => 18 | 4 => -128 | 5 => 480 | 6 => -1150 | 7 => 1883 | 8 => -2206 | 9 => 1904 | 10 => -1204 | 11 => 531 | 12 => -148 | 13 => 20 | _ => 0
              else
                match k.val with | 3 => 1 | 4 => -11 | 5 => 54 | 6 => -157 | 7 => 302 | 8 => -405 | 9 => 386 | 10 => -259 | 11 => 117 | 12 => -32 | 13 => 4 | _ => 0
          else
            if j.val < 55 then
              match k.val with | 3 => 1 | 4 => -11 | 5 => 54 | 6 => -157 | 7 => 302 | 8 => -405 | 9 => 386 | 10 => -259 | 11 => 117 | 12 => -32 | 13 => 4 | _ => 0
            else
              if j.val < 56 then
                match k.val with | 3 => 6 | 4 => -59 | 5 => 265 | 6 => -717 | 7 => 1291 | 8 => -1611 | 9 => 1407 | 10 => -847 | 11 => 335 | 12 => -78 | 13 => 8 | _ => 0
              else
                match k.val with | 3 => 6 | 4 => -61 | 5 => 281 | 6 => -774 | 7 => 1411 | 8 => -1776 | 9 => 1562 | 10 => -952 | 11 => 393 | 12 => -107 | 13 => 19 | 14 => -2 | _ => 0
      else
        if j.val < 63 then
          if j.val < 60 then
            if j.val < 58 then
              match k.val with | 3 => 1 | 4 => -11 | 5 => 54 | 6 => -157 | 7 => 302 | 8 => -405 | 9 => 386 | 10 => -259 | 11 => 117 | 12 => -32 | 13 => 4 | _ => 0
            else
              if j.val < 59 then
                match k.val with | 3 => 1 | 4 => -8 | 5 => 33 | 6 => -103 | 7 => 258 | 8 => -477 | 9 => 606 | 10 => -503 | 11 => 253 | 12 => -63 | 13 => 1 | 14 => 2 | _ => 0
              else
                match k.val with | 3 => 1 | 4 => -11 | 5 => 54 | 6 => -157 | 7 => 302 | 8 => -405 | 9 => 386 | 10 => -259 | 11 => 117 | 12 => -32 | 13 => 4 | _ => 0
          else
            if j.val < 61 then
              match k.val with | 3 => 1 | 4 => -8 | 5 => 33 | 6 => -103 | 7 => 258 | 8 => -477 | 9 => 606 | 10 => -503 | 11 => 253 | 12 => -63 | 13 => 1 | 14 => 2 | _ => 0
            else
              if j.val < 62 then
                match k.val with | 3 => 1 | 4 => -11 | 5 => 54 | 6 => -157 | 7 => 302 | 8 => -405 | 9 => 386 | 10 => -259 | 11 => 117 | 12 => -32 | 13 => 4 | _ => 0
              else
                match k.val with | 3 => 1 | 4 => -11 | 5 => 54 | 6 => -157 | 7 => 302 | 8 => -405 | 9 => 386 | 10 => -259 | 11 => 117 | 12 => -32 | 13 => 4 | _ => 0
        else
          if j.val < 66 then
            if j.val < 64 then
              match k.val with | 3 => 6 | 4 => -61 | 5 => 281 | 6 => -774 | 7 => 1411 | 8 => -1776 | 9 => 1562 | 10 => -952 | 11 => 393 | 12 => -107 | 13 => 19 | 14 => -2 | _ => 0
            else
              if j.val < 65 then
                match k.val with | 3 => 6 | 4 => -59 | 5 => 265 | 6 => -717 | 7 => 1291 | 8 => -1611 | 9 => 1407 | 10 => -847 | 11 => 335 | 12 => -78 | 13 => 8 | _ => 0
              else
                match k.val with | 3 => 5 | 4 => -41 | 5 => 148 | 6 => -314 | 7 => 438 | 8 => -418 | 9 => 266 | 10 => -98 | 11 => 9 | 12 => 7 | 13 => -2 | _ => 0
          else
            if j.val < 67 then
              match k.val with | 3 => 14 | 4 => -50 | 5 => 129 | 6 => -348 | 7 => 696 | 8 => -890 | 9 => 735 | 10 => -398 | 11 => 138 | 12 => -30 | 13 => 4 | _ => 0
            else
              if j.val < 68 then
                match k.val with | 3 => 6 | 4 => -47 | 5 => 166 | 6 => -357 | 7 => 530 | 8 => -579 | 9 => 474 | 10 => -283 | 11 => 116 | 12 => -30 | 13 => 4 | _ => 0
              else
                match k.val with | 3 => 3 | 4 => -5 | 5 => -50 | 6 => 238 | 7 => -499 | 8 => 637 | 9 => -548 | 10 => 324 | 11 => -126 | 12 => 30 | 13 => -4 | _ => 0
    else
      if j.val < 80 then
        if j.val < 74 then
          if j.val < 71 then
            if j.val < 70 then
              match k.val with | 3 => 2 | 4 => -21 | 5 => 96 | 6 => -251 | 7 => 414 | 8 => -447 | 9 => 316 | 10 => -141 | 11 => 36 | 12 => -4 | _ => 0
            else
              match k.val with | 3 => 6 | 4 => -60 | 5 => 268 | 6 => -701 | 7 => 1179 | 8 => -1317 | 9 => 977 | 10 => -473 | 11 => 151 | 12 => -39 | 13 => 11 | 14 => -2 | _ => 0
          else
            if j.val < 72 then
              match k.val with | 3 => 6 | 4 => -60 | 5 => 268 | 6 => -701 | 7 => 1179 | 8 => -1317 | 9 => 977 | 10 => -473 | 11 => 151 | 12 => -39 | 13 => 11 | 14 => -2 | _ => 0
            else
              if j.val < 73 then
                match k.val with | 3 => 3 | 4 => -21 | 5 => 54 | 6 => -44 | 7 => -72 | 8 => 220 | 9 => -244 | 10 => 136 | 11 => -31 | 12 => -3 | 13 => 2 | _ => 0
              else
                match k.val with | 3 => 9 | 4 => -65 | 5 => 192 | 6 => -293 | 7 => 227 | 8 => -47 | 9 => -58 | 10 => 45 | 11 => -10 | _ => 0
        else
          if j.val < 77 then
            if j.val < 75 then
              match k.val with | 3 => 9 | 4 => -65 | 5 => 192 | 6 => -293 | 7 => 227 | 8 => -47 | 9 => -58 | 10 => 45 | 11 => -10 | _ => 0
            else
              if j.val < 76 then
                match k.val with | 3 => 2 | 4 => -23 | 5 => 117 | 6 => -347 | 7 => 665 | 8 => -861 | 9 => 763 | 10 => -457 | 11 => 177 | 12 => -40 | 13 => 4 | _ => 0
              else
                match k.val with | 3 => 3 | 4 => -29 | 5 => 120 | 6 => -277 | 7 => 387 | 8 => -327 | 9 => 150 | 10 => -19 | 11 => -12 | 12 => 4 | _ => 0
          else
            if j.val < 78 then
              match k.val with | 3 => 3 | 4 => -29 | 5 => 120 | 6 => -277 | 7 => 387 | 8 => -327 | 9 => 150 | 10 => -19 | 11 => -12 | 12 => 4 | _ => 0
            else
              if j.val < 79 then
                match k.val with | 3 => 3 | 4 => -29 | 5 => 120 | 6 => -277 | 7 => 387 | 8 => -327 | 9 => 150 | 10 => -19 | 11 => -12 | 12 => 4 | _ => 0
              else
                match k.val with | 3 => 3 | 4 => -29 | 5 => 120 | 6 => -277 | 7 => 387 | 8 => -327 | 9 => 150 | 10 => -19 | 11 => -12 | 12 => 4 | _ => 0
      else
        if j.val < 86 then
          if j.val < 83 then
            if j.val < 81 then
              match k.val with | 3 => 3 | 4 => -21 | 5 => 54 | 6 => -44 | 7 => -72 | 8 => 220 | 9 => -244 | 10 => 136 | 11 => -31 | 12 => -3 | 13 => 2 | _ => 0
            else
              if j.val < 82 then
                match k.val with | 3 => 3 | 4 => -5 | 5 => -50 | 6 => 238 | 7 => -499 | 8 => 637 | 9 => -548 | 10 => 324 | 11 => -126 | 12 => 30 | 13 => -4 | _ => 0
              else
                match k.val with | 4 => 3 | 5 => -25 | 6 => 85 | 7 => -150 | 8 => 141 | 9 => -57 | 10 => -9 | 11 => 16 | 12 => -4 | _ => 0
          else
            if j.val < 84 then
              match k.val with | 4 => 3 | 5 => -25 | 6 => 85 | 7 => -150 | 8 => 141 | 9 => -57 | 10 => -9 | 11 => 16 | 12 => -4 | _ => 0
            else
              if j.val < 85 then
                match k.val with | 4 => 2 | 5 => -16 | 6 => 57 | 7 => -120 | 8 => 165 | 9 => -155 | 10 => 105 | 11 => -58 | 12 => 29 | 13 => -11 | 14 => 2 | _ => 0
              else
                match k.val with | 4 => 2 | 5 => -6 | 6 => -5 | 7 => 30 | 8 => -13 | 9 => -49 | 10 => 71 | 11 => -40 | 12 => 15 | 13 => -7 | 14 => 2 | _ => 0
        else
          if j.val < 89 then
            if j.val < 87 then
              match k.val with | 4 => 2 | 5 => -6 | 6 => -5 | 7 => 30 | 8 => -13 | 9 => -49 | 10 => 71 | 11 => -40 | 12 => 15 | 13 => -7 | 14 => 2 | _ => 0
            else
              if j.val < 88 then
                match k.val with | 4 => 2 | 5 => -16 | 6 => 57 | 7 => -120 | 8 => 165 | 9 => -155 | 10 => 105 | 11 => -58 | 12 => 29 | 13 => -11 | 14 => 2 | _ => 0
              else
                match k.val with | 4 => 17 | 5 => -97 | 6 => 221 | 7 => -256 | 8 => 141 | 9 => 1 | 10 => -51 | 11 => 28 | 12 => -4 | _ => 0
          else
            if j.val < 90 then
              match k.val with | 4 => 17 | 5 => -97 | 6 => 221 | 7 => -256 | 8 => 141 | 9 => 1 | 10 => -51 | 11 => 28 | 12 => -4 | _ => 0
            else
              if j.val < 91 then
                match k.val with | 5 => 5 | 6 => -36 | 7 => 106 | 8 => -164 | 9 => 142 | 10 => -70 | 11 => 26 | 12 => -16 | 13 => 9 | 14 => -2 | _ => 0
              else
                match k.val with | 5 => 5 | 6 => -36 | 7 => 106 | 8 => -164 | 9 => 142 | 10 => -70 | 11 => 26 | 12 => -16 | 13 => 9 | 14 => -2 | _ => 0

private def rhs1mX (k : ℕ) : ℤ :=
  match k with
  | 2 => 3 | 3 => 1 | 4 => 10 | 5 => -102 | 6 => 196 | 7 => -100
  | 8 => -106 | 9 => 158 | 10 => -51 | 11 => -25 | 12 => 20 | 13 => -4 | _ => 0

private def forallLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && forallLt n p

private lemma forallLt_iff (n : ℕ) (p : ℕ → Bool) :
    forallLt n p = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [forallLt]
  | succ n ih =>
    simp only [forallLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hn, hlt⟩ k hk
      by_cases heq : k = n
      · subst heq; exact hn
      · exact hlt k (by omega)
    · intro h
      exact ⟨h n (by omega), fun k hk => h k (by omega)⟩

private lemma findState_stateOfIdx : ∀ i : Fin 92, findState (stateOfIdx i) = some i := by
  have h : forallLt 92 (fun i =>
      if hi : i < 92 then findState (stateOfIdx ⟨i, hi⟩) == some ⟨i, hi⟩ else true) = true := by
    decide
  intro i
  have := (forallLt_iff 92 _).mp h i.val i.isLt
  simpa [i.isLt] using this

private lemma stateOfIdx_inj : Function.Injective stateOfIdx := by
  intro i j hij
  have h1 := findState_stateOfIdx i
  have h2 := findState_stateOfIdx j
  rw [hij] at h1
  rw [h1] at h2
  exact Option.some.inj h2

private def forallRange (lo : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | len + 1, p => p (lo + len) && forallRange lo len p

private lemma forallRange_iff (lo len : ℕ) (p : ℕ → Bool) :
    forallRange lo len p = true ↔ ∀ k, lo ≤ k → k < lo + len → p k = true := by
  induction len with
  | zero =>
    simp only [forallRange, true_iff]; intro k h1 h2; omega
  | succ len ih =>
    simp only [forallRange, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hlast, hrest⟩ k h1 h2
      by_cases heq : k = lo + len
      · subst heq; exact hlast
      · exact hrest k h1 (by omega)
    · intro h
      exact ⟨h (lo + len) (by omega) (by omega), fun k h1 h2 => h k h1 (by omega)⟩

private def stepClosedCheck (i : ℕ) : Bool :=
  if hi : i < 92 then
    forallLt 4 (fun d0 => if h0 : d0 < 4 then
    forallLt 4 (fun d1 => if h1 : d1 < 4 then
    forallLt 4 (fun d2 => if h2 : d2 < 4 then
      match step (stateOfIdx ⟨i, hi⟩) ⟨d0, h0⟩ ⟨d1, h1⟩ ⟨d2, h2⟩ with
      | none => true
      | some s' =>
        match findState s' with
        | none => false
        | some j => decide (stateOfIdx j = s') && (preds j).contains ⟨i, hi⟩
    else true) else true) else true)
  else true

private lemma step_closed_0 : forallRange 0 23 stepClosedCheck = true := by decide
private lemma step_closed_1 : forallRange 23 23 stepClosedCheck = true := by decide
private lemma step_closed_2 : forallRange 46 23 stepClosedCheck = true := by decide
private lemma step_closed_3 : forallRange 69 23 stepClosedCheck = true := by decide

private lemma step_closed (i : Fin 92) (d0 d1 d2 : Fin 4) {s' : RawState}
    (hs : step (stateOfIdx i) d0 d1 d2 = some s') :
    ∃ j : Fin 92, stateOfIdx j = s' ∧ i ∈ preds j := by
  have hcheck : stepClosedCheck i.val = true := by
    by_cases h1 : i.val < 23
    · exact (forallRange_iff 0 23 _).mp step_closed_0 i.val (by omega) h1
    · by_cases h2 : i.val < 46
      · exact (forallRange_iff 23 23 _).mp step_closed_1 i.val (by omega) h2
      · by_cases h3 : i.val < 69
        · exact (forallRange_iff 46 23 _).mp step_closed_2 i.val (by omega) h3
        · exact (forallRange_iff 69 23 _).mp step_closed_3 i.val (by omega) i.isLt
  simp only [stepClosedCheck, i.isLt, ↓reduceDIte] at hcheck
  have h2 := (forallLt_iff 4 _).mp hcheck d0.val d0.isLt
  simp only [d0.isLt, ↓reduceDIte] at h2
  have h3 := (forallLt_iff 4 _).mp h2 d1.val d1.isLt
  simp only [d1.isLt, ↓reduceDIte] at h3
  have h4 := (forallLt_iff 4 _).mp h3 d2.val d2.isLt
  simp only [d2.isLt, ↓reduceDIte, hs] at h4
  cases hf : findState s' with
  | none => simp [hf] at h4
  | some j =>
    simp only [hf, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h4
    exact ⟨j, h4.1, h4.2⟩

private def predsSoundCheck (j : ℕ) : Bool :=
  if hj : j < 92 then
    let sj := stateOfIdx ⟨j, hj⟩
    (preds ⟨j, hj⟩).all (fun i => decide (step (stateOfIdx i) sj.c0 sj.c1 sj.c2 = some sj))
  else true

private lemma preds_sound_0 : forallRange 0 23 predsSoundCheck = true := by decide
private lemma preds_sound_1 : forallRange 23 23 predsSoundCheck = true := by decide
private lemma preds_sound_2 : forallRange 46 23 predsSoundCheck = true := by decide
private lemma preds_sound_3 : forallRange 69 23 predsSoundCheck = true := by decide

private lemma preds_sound (j : Fin 92) (i : Fin 92) (hi : i ∈ preds j) :
    step (stateOfIdx i) (stateOfIdx j).c0 (stateOfIdx j).c1 (stateOfIdx j).c2 = some (stateOfIdx j) := by
  have hcheck : predsSoundCheck j.val = true := by
    by_cases h1 : j.val < 23
    · exact (forallRange_iff 0 23 _).mp preds_sound_0 j.val (by omega) h1
    · by_cases h2 : j.val < 46
      · exact (forallRange_iff 23 23 _).mp preds_sound_1 j.val (by omega) h2
      · by_cases h3 : j.val < 69
        · exact (forallRange_iff 46 23 _).mp preds_sound_2 j.val (by omega) h3
        · exact (forallRange_iff 69 23 _).mp preds_sound_3 j.val (by omega) j.isLt
  simp only [predsSoundCheck, j.isLt, ↓reduceDIte, List.all_eq_true, decide_eq_true_eq] at hcheck
  exact hcheck i hi

private lemma preds_nodup : ∀ j : Fin 92, (preds j).Nodup := by
  have h : forallLt 92 (fun j => if hj : j < 92 then decide (preds ⟨j, hj⟩).Nodup else true) = true := by
    decide
  intro j
  have := (forallLt_iff 92 _).mp h j.val j.isLt
  simpa [j.isLt] using this

private lemma acc_iff (i : Fin 92) : isAccept (stateOfIdx i) = true ↔ i ∈ accList := by
  have h : forallLt 92 (fun i =>
      if hi : i < 92 then isAccept (stateOfIdx ⟨i, hi⟩) == accList.contains ⟨i, hi⟩ else true) = true := by
    decide
  have := (forallLt_iff 92 _).mp h i.val i.isLt
  simp only [i.isLt, ↓reduceDIte, beq_iff_eq, Fin.eta] at this
  rw [this, List.contains_eq_mem]
  simp only [decide_eq_true_eq]

private lemma step_cols (s : RawState) (d0 d1 d2 : Fin 4) {s' : RawState}
    (h : step s d0 d1 d2 = some s') : s'.c0 = d0 ∧ s'.c1 = d1 ∧ s'.c2 = d2 := by
  unfold step at h
  by_cases h1 : (s.dead d0 || s.dead d1 || s.dead d2) = true
  · rw [if_pos h1] at h; simp at h
  · rw [if_neg h1] at h
    by_cases h2 : okStep s d0 d1 d2 = true
    · rw [if_pos h2] at h
      have heq := Option.some.inj h
      subst heq
      exact ⟨rfl, rfl, rfl⟩
    · rw [if_neg h2] at h; simp at h

-- Part 3: Counting prefixes via the 92-state DP

private def cnt : ℕ → Fin 92 → ℕ
  | 0, _ => 0
  | 1, j => if j.val < 4 then 1 else 0
  | n + 2, j => ((preds j).map (fun i => cnt (n + 1) i)).sum

private lemma stateOf_c0 {m : ℕ} (hm : 1 ≤ m) (f : Fin 3 × Fin m → Fin 4) :
    (stateOf hm f).c0 = f (0, ⟨m - 1, by omega⟩) := rfl

private lemma stateOf_c1 {m : ℕ} (hm : 1 ≤ m) (f : Fin 3 × Fin m → Fin 4) :
    (stateOf hm f).c1 = f (1, ⟨m - 1, by omega⟩) := rfl

private lemma stateOf_c2 {m : ℕ} (hm : 1 ≤ m) (f : Fin 3 × Fin m → Fin 4) :
    (stateOf hm f).c2 = f (2, ⟨m - 1, by omega⟩) := rfl

private lemma sum_subtype_list_nodup (L : List (Fin 92)) (hL : L.Nodup) (g : Fin 92 → ℕ) :
    (∑ x : { x : Fin 92 // x ∈ L }, g x.val) = (L.map g).sum := by
  classical
  have h1 : (∑ x : { x : Fin 92 // x ∈ L }, g x.val) = ∑ x ∈ L.toFinset, g x := by
    rw [← Finset.sum_coe_sort L.toFinset g]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun x => (List.mem_toFinset).symm) _ _ (fun _ => rfl)
  rw [h1, List.sum_toFinset _ hL]

open Classical in
private noncomputable def dpCount (m : ℕ) (hm : 1 ≤ m) (s : RawState) : ℕ :=
  Fintype.card { f : Fin 3 × Fin m → Fin 4 // PrefixOK hm f ∧ stateOf hm f = s }

open Classical in
private lemma dpCount_eq_zero_of_not_reach :
    ∀ (m : ℕ) (hm : 1 ≤ m) (s : RawState),
      (∀ i : Fin 92, stateOfIdx i ≠ s) → dpCount m hm s = 0 := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro hm s hnot
      unfold dpCount
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨f, hfok, hst⟩ => ?_⟩
      let c1 := f (1, ⟨0, by omega⟩)
      have hfs : stateOf hm f = stateOfIdx ⟨c1.val, by omega⟩ := by
        have hc0 : f (0, ⟨0, hm⟩) = 0 := hfok.1
        have hc2 : f (2, ⟨0, hm⟩) = 2 := hfok.2.1
        have hno_edge : ∀ u v : Fin 3 × Fin 1, ¬ Adj u v := by
          intro u v hadj
          have := (adj_iff u.1 v.1 u.2 v.2).mp hadj
          have hu : u.2.val = 0 := by omega
          have hv : v.2.val = 0 := by omega
          omega
        have hsc_eq : ∀ a b : Fin 3, SameComp f (a, ⟨0, hm⟩) (b, ⟨0, hm⟩) → a = b := by
          intro a b ⟨_, hp⟩
          cases hp with
          | refl => rfl
          | tail _ hs => exact absurd hs.1 (hno_edge _ _)
        have hp01 : (stateOf hm f).p01 = false := by
          by_contra h
          have h1 : (stateOf hm f).p01 = true := by cases h' : (stateOf hm f).p01 <;> simp_all
          have := hsc_eq 0 1 ((stateOf_pair_iff hm f 0 1).mp (by simpa [RawState.pair] using h1))
          exact absurd this (by decide)
        have hp02 : (stateOf hm f).p02 = false := by
          by_contra h
          have h1 : (stateOf hm f).p02 = true := by cases h' : (stateOf hm f).p02 <;> simp_all
          have := hsc_eq 0 2 ((stateOf_pair_iff hm f 0 2).mp (by simpa [RawState.pair] using h1))
          exact absurd this (by decide)
        have hp12 : (stateOf hm f).p12 = false := by
          by_contra h
          have h1 : (stateOf hm f).p12 = true := by cases h' : (stateOf hm f).p12 <;> simp_all
          have := hsc_eq 1 2 ((stateOf_pair_iff hm f 1 2).mp (by simpa [RawState.pair] using h1))
          exact absurd this (by decide)
        have hd_false : ∀ c : Fin 4, (stateOf hm f).dead c = false := by
          intro c
          cases hd : (stateOf hm f).dead c
          · rfl
          · exfalso
            rw [stateOf_dead_iff] at hd
            obtain ⟨⟨⟨r, k⟩, hrk⟩, hno⟩ := hd
            have hk : k = ⟨0, hm⟩ := Fin.ext (by dsimp; omega)
            rw [hk] at hrk
            exact hno r hrk
        have hst_eq : stateOf hm f = ⟨0, c1, 2, false, false, false, false, false, false, false⟩ := by
          have hd0 := hd_false 0; have hd1 := hd_false 1
          have hd2 := hd_false 2; have hd3 := hd_false 3
          have h0 : (stateOf hm f).c0 = 0 := by rw [stateOf_c0]; exact hc0
          have h1 : (stateOf hm f).c1 = c1 := by rw [stateOf_c1]
          have h2 : (stateOf hm f).c2 = 2 := by rw [stateOf_c2]; exact hc2
          cases hst' : stateOf hm f with
          | mk a0 a1 a2 q01 q02 q12 e0 e1 e2 e3 =>
            simp only [hst', RawState.dead] at h0 h1 h2 hp01 hp02 hp12 hd0 hd1 hd2 hd3
            simp [h0, h1, h2, hp01, hp02, hp12, hd0, hd1, hd2, hd3]
        have hfin_init : ∀ x : Fin 4,
            (⟨0, x, 2, false, false, false, false, false, false, false⟩ : RawState) =
            stateOfIdx ⟨x.val, by omega⟩ := by
          intro x; fin_cases x <;> rfl
        rw [hst_eq]
        exact hfin_init c1
      exact hnot ⟨c1.val, by omega⟩ (hfs.symm.trans hst)
    | succ m =>
      intro hm s hnot
      unfold dpCount
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨f', hf'ok, hst'⟩ => ?_⟩
      let f := restrict f'
      let d0 := f' (0, ⟨m + 1, by omega⟩)
      let d1 := f' (1, ⟨m + 1, by omega⟩)
      let d2 := f' (2, ⟨m + 1, by omega⟩)
      have hext : extend f d0 d1 d2 = f' := extend_restrict f'
      rw [← hext] at hf'ok hst'
      have ⟨hfok, hsome⟩ := (prefixOK_extend_iff (by omega : 1 ≤ m + 1) f d0 d1 d2).mp hf'ok
      have hstep := step_stateOf_extend (by omega : 1 ≤ m + 1) f d0 d1 d2 hsome
      rw [hst'] at hstep
      have hreach_prev : ∃ i : Fin 92, stateOfIdx i = stateOf (by omega : 1 ≤ m + 1) f := by
        by_contra hno
        push_neg at hno
        have hz := ih (by omega : 1 ≤ m + 1) (stateOf (by omega : 1 ≤ m + 1) f) hno
        unfold dpCount at hz
        have hpos : 0 < Fintype.card { g : Fin 3 × Fin (m + 1) → Fin 4 //
            PrefixOK (by omega : 1 ≤ m + 1) g ∧ stateOf (by omega : 1 ≤ m + 1) g = stateOf (by omega : 1 ≤ m + 1) f } :=
          Fintype.card_pos_iff.mpr ⟨⟨f, hfok, rfl⟩⟩
        omega
      obtain ⟨i, hi⟩ := hreach_prev
      rw [← hi] at hstep
      obtain ⟨j, hj, _⟩ := step_closed i d0 d1 d2 hstep
      exact hnot j hj

open Classical in
private lemma dpCount_eq_cnt :
    ∀ (m : ℕ) (hm : 1 ≤ m) (j : Fin 92), dpCount m hm (stateOfIdx j) = cnt m j := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro hm j
      by_cases hj4 : j.val < 4
      · simp only [cnt, hj4, ↓reduceIte]
        unfold dpCount
        let f0 : Fin 3 × Fin 1 → Fin 4 := fun u =>
          match u.1.val with | 0 => 0 | 1 => ⟨j.val, hj4⟩ | _ => 2
        have hf0_ok : PrefixOK hm f0 := by
          refine ⟨rfl, rfl, ?_, ?_⟩
          · intro c ⟨r, hr⟩ ⟨r', k'⟩ hfu
            have hk' : k' = ⟨0, hm⟩ := Fin.ext (by dsimp; omega)
            subst hk'
            exact ⟨r', sameComp_refl f0 _⟩
          · intro c habs ⟨⟨r, k⟩, hfu⟩
            have hk : k = ⟨0, hm⟩ := Fin.ext (by dsimp; omega)
            subst hk
            exact absurd hfu (habs r)
        have hf0_st : stateOf hm f0 = stateOfIdx j := by
          have hno_edge : ∀ u v : Fin 3 × Fin 1, ¬ Adj u v := by
            intro u v hadj
            have := (adj_iff u.1 v.1 u.2 v.2).mp hadj
            have hu : u.2.val = 0 := by omega
            have hv : v.2.val = 0 := by omega
            omega
          have hsc_eq : ∀ a b : Fin 3, SameComp f0 (a, ⟨0, hm⟩) (b, ⟨0, hm⟩) → a = b := by
            intro a b ⟨_, hp⟩
            cases hp with
            | refl => rfl
            | tail _ hs => exact absurd hs.1 (hno_edge _ _)
          have hp01 : (stateOf hm f0).p01 = false := by
            by_contra h
            have h1 : (stateOf hm f0).p01 = true := by cases h' : (stateOf hm f0).p01 <;> simp_all
            exact absurd (hsc_eq 0 1 ((stateOf_pair_iff hm f0 0 1).mp (by simpa [RawState.pair] using h1))) (by decide)
          have hp02 : (stateOf hm f0).p02 = false := by
            by_contra h
            have h1 : (stateOf hm f0).p02 = true := by cases h' : (stateOf hm f0).p02 <;> simp_all
            exact absurd (hsc_eq 0 2 ((stateOf_pair_iff hm f0 0 2).mp (by simpa [RawState.pair] using h1))) (by decide)
          have hp12 : (stateOf hm f0).p12 = false := by
            by_contra h
            have h1 : (stateOf hm f0).p12 = true := by cases h' : (stateOf hm f0).p12 <;> simp_all
            exact absurd (hsc_eq 1 2 ((stateOf_pair_iff hm f0 1 2).mp (by simpa [RawState.pair] using h1))) (by decide)
          have hd_false : ∀ c : Fin 4, (stateOf hm f0).dead c = false := by
            intro c
            cases hd : (stateOf hm f0).dead c
            · rfl
            · exfalso
              rw [stateOf_dead_iff] at hd
              obtain ⟨⟨⟨r, k⟩, hrk⟩, hno⟩ := hd
              have hk : k = ⟨0, hm⟩ := Fin.ext (by dsimp; omega)
              rw [hk] at hrk
              exact hno r hrk
          have hst_eq : stateOf hm f0 = ⟨0, ⟨j.val, hj4⟩, 2, false, false, false, false, false, false, false⟩ := by
            have hd0 := hd_false 0; have hd1 := hd_false 1
            have hd2 := hd_false 2; have hd3 := hd_false 3
            have h0 : (stateOf hm f0).c0 = 0 := by rw [stateOf_c0]; rfl
            have h1 : (stateOf hm f0).c1 = ⟨j.val, hj4⟩ := by rw [stateOf_c1]; rfl
            have h2 : (stateOf hm f0).c2 = 2 := by rw [stateOf_c2]; rfl
            cases hst' : stateOf hm f0 with
            | mk a0 a1 a2 q01 q02 q12 e0 e1 e2 e3 =>
              simp only [hst', RawState.dead] at h0 h1 h2 hp01 hp02 hp12 hd0 hd1 hd2 hd3
              simp [h0, h1, h2, hp01, hp02, hp12, hd0, hd1, hd2, hd3]
          rw [hst_eq]
          rcases j with ⟨jv, hjv⟩
          have : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 := by dsimp at hj4; omega
          rcases this with rfl | rfl | rfl | rfl <;> rfl
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨f0, hf0_ok, hf0_st⟩, fun ⟨f, hfok, hst⟩ => ?_⟩
        apply Subtype.ext
        funext ⟨r, k⟩
        have hk : k = ⟨0, hm⟩ := Fin.ext (by dsimp; omega)
        subst hk
        have hcol := congrArg (fun st => st.col r) (hst.trans hf0_st.symm)
        simpa [stateOf_col] using hcol
      · simp only [cnt, hj4, ↓reduceIte]
        unfold dpCount
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨f, hfok, hst⟩ => ?_⟩
        let c1 := f (1, ⟨0, hm⟩)
        have hfs : stateOf hm f = stateOfIdx ⟨c1.val, by omega⟩ := by
          have hc0 : f (0, ⟨0, hm⟩) = 0 := hfok.1
          have hc2 : f (2, ⟨0, hm⟩) = 2 := hfok.2.1
          have hno_edge : ∀ u v : Fin 3 × Fin 1, ¬ Adj u v := by
            intro u v hadj
            have := (adj_iff u.1 v.1 u.2 v.2).mp hadj
            have hu : u.2.val = 0 := by omega
            have hv : v.2.val = 0 := by omega
            omega
          have hsc_eq : ∀ a b : Fin 3, SameComp f (a, ⟨0, hm⟩) (b, ⟨0, hm⟩) → a = b := by
            intro a b ⟨_, hp⟩
            cases hp with
            | refl => rfl
            | tail _ hs => exact absurd hs.1 (hno_edge _ _)
          have hp01 : (stateOf hm f).p01 = false := by
            by_contra h
            have h1 : (stateOf hm f).p01 = true := by cases h' : (stateOf hm f).p01 <;> simp_all
            exact absurd (hsc_eq 0 1 ((stateOf_pair_iff hm f 0 1).mp (by simpa [RawState.pair] using h1))) (by decide)
          have hp02 : (stateOf hm f).p02 = false := by
            by_contra h
            have h1 : (stateOf hm f).p02 = true := by cases h' : (stateOf hm f).p02 <;> simp_all
            exact absurd (hsc_eq 0 2 ((stateOf_pair_iff hm f 0 2).mp (by simpa [RawState.pair] using h1))) (by decide)
          have hp12 : (stateOf hm f).p12 = false := by
            by_contra h
            have h1 : (stateOf hm f).p12 = true := by cases h' : (stateOf hm f).p12 <;> simp_all
            exact absurd (hsc_eq 1 2 ((stateOf_pair_iff hm f 1 2).mp (by simpa [RawState.pair] using h1))) (by decide)
          have hd_false : ∀ c : Fin 4, (stateOf hm f).dead c = false := by
            intro c
            cases hd : (stateOf hm f).dead c
            · rfl
            · exfalso
              rw [stateOf_dead_iff] at hd
              obtain ⟨⟨⟨r, k⟩, hrk⟩, hno⟩ := hd
              have hk : k = ⟨0, hm⟩ := Fin.ext (by dsimp; omega)
              rw [hk] at hrk
              exact hno r hrk
          have hst_eq : stateOf hm f = ⟨0, c1, 2, false, false, false, false, false, false, false⟩ := by
            have hd0 := hd_false 0; have hd1 := hd_false 1
            have hd2 := hd_false 2; have hd3 := hd_false 3
            have h0 : (stateOf hm f).c0 = 0 := by rw [stateOf_c0]; exact hc0
            have h1 : (stateOf hm f).c1 = c1 := by rw [stateOf_c1]
            have h2 : (stateOf hm f).c2 = 2 := by rw [stateOf_c2]; exact hc2
            cases hst' : stateOf hm f with
            | mk a0 a1 a2 q01 q02 q12 e0 e1 e2 e3 =>
              simp only [hst', RawState.dead] at h0 h1 h2 hp01 hp02 hp12 hd0 hd1 hd2 hd3
              simp [h0, h1, h2, hp01, hp02, hp12, hd0, hd1, hd2, hd3]
          have hfin_init : ∀ x : Fin 4,
              (⟨0, x, 2, false, false, false, false, false, false, false⟩ : RawState) =
              stateOfIdx ⟨x.val, by omega⟩ := by
            intro x; fin_cases x <;> rfl
          rw [hst_eq]
          exact hfin_init c1
        have heq := stateOfIdx_inj (hfs.symm.trans hst)
        have : j.val = c1.val := (congrArg Fin.val heq).symm
        omega
    | succ m =>
      intro hm j
      have hm1 : 1 ≤ m + 1 := by omega
      let sj := stateOfIdx j
      let S := { f' : Fin 3 × Fin (m + 2) → Fin 4 // PrefixOK hm f' ∧ stateOf hm f' = sj }
      let T := Σ (i : { x : Fin 92 // x ∈ preds j }),
          { f : Fin 3 × Fin (m + 1) → Fin 4 // PrefixOK hm1 f ∧ stateOf hm1 f = stateOfIdx i.val }
      have hreach_fn : ∀ f : Fin 3 × Fin (m + 1) → Fin 4, PrefixOK hm1 f →
          ∃ i : Fin 92, stateOfIdx i = stateOf hm1 f := by
        intro f hfok
        by_contra hno; push_neg at hno
        have hz := dpCount_eq_zero_of_not_reach (m + 1) hm1 (stateOf hm1 f) hno
        unfold dpCount at hz
        have hpos : 0 < Fintype.card { g : Fin 3 × Fin (m + 1) → Fin 4 //
            PrefixOK hm1 g ∧ stateOf hm1 g = stateOf hm1 f } :=
          Fintype.card_pos_iff.mpr ⟨⟨f, hfok, rfl⟩⟩
        omega
      let toT : S → T := fun ⟨f', hf'ok, hst'⟩ =>
        let f := restrict f'
        let d0 := f' (0, ⟨m + 1, by omega⟩)
        let d1 := f' (1, ⟨m + 1, by omega⟩)
        let d2 := f' (2, ⟨m + 1, by omega⟩)
        have hext : extend f d0 d1 d2 = f' := extend_restrict f'
        have hfok_and : PrefixOK hm1 f ∧ (step (stateOf hm1 f) d0 d1 d2).isSome :=
          (prefixOK_extend_iff hm1 f d0 d1 d2).mp (by rwa [hext])
        have hstep : step (stateOf hm1 f) d0 d1 d2 = some sj := by
          have h1 := step_stateOf_extend hm1 f d0 d1 d2 hfok_and.2
          rwa [hext, hst'] at h1
        let hex_i := hreach_fn f hfok_and.1
        let i := Classical.choose hex_i
        have hi_eq : stateOfIdx i = stateOf hm1 f := Classical.choose_spec hex_i
        have hi_mem : i ∈ preds j := by
          rw [← hi_eq] at hstep
          obtain ⟨j', hj', hmem⟩ := step_closed i d0 d1 d2 hstep
          have : j' = j := stateOfIdx_inj hj'
          subst this; exact hmem
        ⟨⟨i, hi_mem⟩, ⟨f, hfok_and.1, hi_eq.symm⟩⟩
      let fromT : T → S := fun ⟨⟨i, hi_mem⟩, ⟨f, hfok, hst⟩⟩ =>
        let f' := extend f sj.c0 sj.c1 sj.c2
        have hstep : step (stateOf hm1 f) sj.c0 sj.c1 sj.c2 = some sj := by
          rw [hst]; exact preds_sound j i hi_mem
        have hsome : (step (stateOf hm1 f) sj.c0 sj.c1 sj.c2).isSome := by
          rw [hstep]; rfl
        have hf'ok : PrefixOK hm f' :=
          (prefixOK_extend_iff hm1 f sj.c0 sj.c1 sj.c2).mpr ⟨hfok, hsome⟩
        have hf'st : stateOf hm f' = sj := by
          have h1 := step_stateOf_extend hm1 f sj.c0 sj.c1 sj.c2 hsome
          rw [hstep] at h1
          exact (Option.some.inj h1).symm
        ⟨f', hf'ok, hf'st⟩
      have hT_ext : ∀ {p q : T}, p.1.1 = q.1.1 → p.2.1 = q.2.1 → p = q := by
        rintro ⟨⟨a, ha⟩, ⟨x, hx⟩⟩ ⟨⟨b, hb⟩, ⟨y, hy⟩⟩ rfl rfl; rfl
      have hequiv : S ≃ T :=
        { toFun := toT,
           invFun := fromT,
           left_inv := fun ⟨f', hf'ok, hst'⟩ => by
            apply Subtype.ext
            dsimp only [toT, fromT]
            have hidx : (⟨m + 1 + 1 - 1, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
              Fin.ext rfl
            have hc0 : sj.c0 = f' (0, ⟨m + 1, by omega⟩) := by rw [← hst', stateOf_c0, hidx]
            have hc1 : sj.c1 = f' (1, ⟨m + 1, by omega⟩) := by rw [← hst', stateOf_c1, hidx]
            have hc2 : sj.c2 = f' (2, ⟨m + 1, by omega⟩) := by rw [← hst', stateOf_c2, hidx]
            rw [hc0, hc1, hc2]
            exact extend_restrict f',
           right_inv := fun ⟨⟨i, hi_mem⟩, ⟨f, hfok, hst⟩⟩ => by
            have hres : restrict (extend f sj.c0 sj.c1 sj.c2) = f := restrict_extend f sj.c0 sj.c1 sj.c2
            apply hT_ext
            · dsimp only [toT, fromT]
              apply stateOfIdx_inj
              rw [Classical.choose_spec (hreach_fn _ (by rw [hres]; exact hfok)), hres, hst]
            · exact hres }
      have hcard : dpCount (m + 2) hm sj = Fintype.card T := by
        unfold dpCount
        exact Fintype.card_congr hequiv
      rw [hcard, Fintype.card_sigma]
      have h1 : ∀ i : { x : Fin 92 // x ∈ preds j },
          Fintype.card { f : Fin 3 × Fin (m + 1) → Fin 4 // PrefixOK hm1 f ∧ stateOf hm1 f = stateOfIdx i.val } =
          cnt (m + 1) i.val := fun i => ih hm1 i.val
      simp_rw [h1]
      rw [sum_subtype_list_nodup (preds j) (preds_nodup j) (fun i => cnt (m + 1) i)]
      rfl

open Classical in
private lemma a_eq_sum_acc (n : ℕ) (hn : 2 ≤ n) :
    a n = (accList.map (fun j => cnt n j)).sum := by
  have hm : 1 ≤ n := by omega
  let S := { f : Fin 3 × Fin n → Fin 4 // IsCounted f }
  let T := Σ (j : { x : Fin 92 // x ∈ accList }),
      { f : Fin 3 × Fin n → Fin 4 // PrefixOK hm f ∧ stateOf hm f = stateOfIdx j.val }
  have hreach_fn : ∀ f : Fin 3 × Fin n → Fin 4, PrefixOK hm f →
      ∃ j : Fin 92, stateOfIdx j = stateOf hm f := by
    intro f hfok
    by_contra hno; push_neg at hno
    have hz := dpCount_eq_zero_of_not_reach n hm (stateOf hm f) hno
    unfold dpCount at hz
    have hpos : 0 < Fintype.card { g : Fin 3 × Fin n → Fin 4 //
        PrefixOK hm g ∧ stateOf hm g = stateOf hm f } :=
      Fintype.card_pos_iff.mpr ⟨⟨f, hfok, rfl⟩⟩
    omega
  let toT : S → T := fun ⟨f, hf⟩ =>
    have hpair := (isCounted_iff_prefixOK hn f).mp hf
    let hex := hreach_fn f hpair.1
    let j := Classical.choose hex
    have hj : stateOfIdx j = stateOf hm f := Classical.choose_spec hex
    have hj_acc : j ∈ accList := (acc_iff j).mp (by rw [hj]; exact hpair.2)
    ⟨⟨j, hj_acc⟩, ⟨f, hpair.1, hj.symm⟩⟩
  let fromT : T → S := fun ⟨⟨j, hj_acc⟩, ⟨f, hfok, hst⟩⟩ =>
    ⟨f, (isCounted_iff_prefixOK hn f).mpr ⟨hfok, by rw [hst]; exact (acc_iff j).mpr hj_acc⟩⟩
  have hT_ext : ∀ {p q : T}, p.1.1 = q.1.1 → p.2.1 = q.2.1 → p = q := by
    rintro ⟨⟨a, ha⟩, ⟨x, hx⟩⟩ ⟨⟨b, hb⟩, ⟨y, hy⟩⟩ rfl rfl; rfl
  have hequiv : S ≃ T :=
    { toFun := toT,
       invFun := fromT,
       left_inv := fun ⟨f, hf⟩ => rfl,
       right_inv := fun ⟨⟨j, hj_acc⟩, ⟨f, hfok, hst⟩⟩ => by
        apply hT_ext
        · dsimp only [toT, fromT]
          apply stateOfIdx_inj
          rw [Classical.choose_spec (hreach_fn f hfok), hst]
        · rfl }
  have hcard : a n = Fintype.card T := by
    unfold a
    exact Fintype.card_congr hequiv
  rw [hcard, Fintype.card_sigma]
  have h1 : ∀ j : { x : Fin 92 // x ∈ accList },
      Fintype.card { f : Fin 3 × Fin n → Fin 4 // PrefixOK hm f ∧ stateOf hm f = stateOfIdx j.val } =
      cnt n j.val := fun j => dpCount_eq_cnt n hm j.val
  simp_rw [h1]
  have hnodup : accList.Nodup := by decide
  rw [sum_subtype_list_nodup accList hnodup (fun j => cnt n j)]

-- Part 4: Power series identity, recurrence, and Barker closed form

private noncomputable def Fser (j : Fin 92) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (cnt n j : ℚ))

private noncomputable def Pser (j : Fin 92) : PowerSeries ℚ :=
  PowerSeries.mk (fun k => if hk : k < 16 then (Ptbl j ⟨k, hk⟩ : ℚ) else 0)

private noncomputable def D1ser : PowerSeries ℚ :=
  (1 - X) ^ 6 * (1 - 2 * X) ^ 3

private noncomputable def D2ser : PowerSeries ℚ :=
  D1ser * (1 - X)

private lemma coeff_zero_X_mul (f : PowerSeries ℚ) : PowerSeries.coeff 0 (X * f) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]

private lemma coeff_C_mul_X_pow (c : ℚ) (n k : ℕ) :
    PowerSeries.coeff k (PowerSeries.C c * X ^ n) = if k = n then c else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

private lemma coeff_D2ser (k : ℕ) : PowerSeries.coeff k D2ser = (D2coeff k : ℚ) := by
  have hexp : D2ser =
      PowerSeries.C 1 * X ^ 0 - PowerSeries.C 13 * X ^ 1 + PowerSeries.C 75 * X ^ 2 -
      PowerSeries.C 253 * X ^ 3 + PowerSeries.C 553 * X ^ 4 - PowerSeries.C 819 * X ^ 5 +
      PowerSeries.C 833 * X ^ 6 - PowerSeries.C 575 * X ^ 7 + PowerSeries.C 258 * X ^ 8 -
      PowerSeries.C 68 * X ^ 9 + PowerSeries.C 8 * X ^ 10 := by
    unfold D2ser D1ser
    simp only [map_one, map_ofNat, pow_zero, pow_one]
    ring
  rw [hexp]
  simp only [map_add, map_sub, coeff_C_mul_X_pow]
  match k with
  | 0 => norm_num [D2coeff]
  | 1 => norm_num [D2coeff]
  | 2 => norm_num [D2coeff]
  | 3 => norm_num [D2coeff]
  | 4 => norm_num [D2coeff]
  | 5 => norm_num [D2coeff]
  | 6 => norm_num [D2coeff]
  | 7 => norm_num [D2coeff]
  | 8 => norm_num [D2coeff]
  | 9 => norm_num [D2coeff]
  | 10 => norm_num [D2coeff]
  | n + 11 =>
    have h0 : n + 11 ≠ 0 := by omega
    have h1 : n + 11 ≠ 1 := by omega
    have h2 : n + 11 ≠ 2 := by omega
    have h3 : n + 11 ≠ 3 := by omega
    have h4 : n + 11 ≠ 4 := by omega
    have h5 : n + 11 ≠ 5 := by omega
    have h6 : n + 11 ≠ 6 := by omega
    have h7 : n + 11 ≠ 7 := by omega
    have h8 : n + 11 ≠ 8 := by omega
    have h9 : n + 11 ≠ 9 := by omega
    have h10 : n + 11 ≠ 10 := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, D2coeff]

private def ptblRecCheck (j : ℕ) : Bool :=
  if hj : j < 92 then
    (Ptbl ⟨j, hj⟩ ⟨0, by decide⟩ == 0) &&
    (Ptbl ⟨j, hj⟩ ⟨15, by decide⟩ == 0) &&
    forallLt 15 (fun k =>
      if hk : k < 15 then
        Ptbl ⟨j, hj⟩ ⟨k + 1, by omega⟩ ==
          (if j < 4 then D2coeff k else 0) +
          ((preds ⟨j, hj⟩).map (fun i => Ptbl i ⟨k, by omega⟩)).sum
      else true)
  else true

private lemma Ptbl_rec_0 : forallRange 0 23 ptblRecCheck = true := by decide
private lemma Ptbl_rec_1 : forallRange 23 23 ptblRecCheck = true := by decide
private lemma Ptbl_rec_2 : forallRange 46 23 ptblRecCheck = true := by decide
private lemma Ptbl_rec_3 : forallRange 69 23 ptblRecCheck = true := by decide

private lemma Ptbl_rec_all (j : Fin 92) : ptblRecCheck j.val = true := by
  by_cases h1 : j.val < 23
  · exact (forallRange_iff 0 23 _).mp Ptbl_rec_0 j.val (by omega) h1
  · by_cases h2 : j.val < 46
    · exact (forallRange_iff 23 23 _).mp Ptbl_rec_1 j.val (by omega) h2
    · by_cases h3 : j.val < 69
      · exact (forallRange_iff 46 23 _).mp Ptbl_rec_2 j.val (by omega) h3
      · exact (forallRange_iff 69 23 _).mp Ptbl_rec_3 j.val (by omega) j.isLt

private lemma Ptbl_zero (j : Fin 92) : Ptbl j ⟨0, by decide⟩ = 0 := by
  have h := Ptbl_rec_all j
  simp only [ptblRecCheck, j.isLt, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

private lemma Ptbl_fifteen (j : Fin 92) : Ptbl j ⟨15, by decide⟩ = 0 := by
  have h := Ptbl_rec_all j
  simp only [ptblRecCheck, j.isLt, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

private lemma Ptbl_succ (j : Fin 92) (k : ℕ) (hk : k < 15) :
    Ptbl j ⟨k + 1, by omega⟩ =
      (if j.val < 4 then D2coeff k else 0) +
      ((preds j).map (fun i => Ptbl i ⟨k, by omega⟩)).sum := by
  have h := Ptbl_rec_all j
  simp only [ptblRecCheck, j.isLt, ↓reduceDIte, Bool.and_eq_true] at h
  have h2 := (forallLt_iff 15 _).mp h.2 k hk
  simp only [hk, ↓reduceDIte, beq_iff_eq] at h2
  exact h2

private lemma coeff_list_sum_ps (L : List (Fin 92)) (f : Fin 92 → PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (L.map f).sum = (L.map (fun i => PowerSeries.coeff n (f i))).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [ih]

private lemma Fser_rec (j : Fin 92) :
    Fser j = (if j.val < 4 then X else 0) + X * ((preds j).map Fser).sum := by
  ext n
  cases n with
  | zero =>
    simp only [Fser, PowerSeries.coeff_mk, cnt, map_add, coeff_zero_X_mul, add_zero]
    split_ifs <;> simp
  | succ n =>
    cases n with
    | zero =>
      simp only [Fser, PowerSeries.coeff_mk, cnt, map_add, PowerSeries.coeff_succ_X_mul,
        coeff_list_sum_ps]
      have h0 : ((preds j).map (fun _ => (0 : ℚ))).sum = 0 := by
        apply List.sum_eq_zero; intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
      rw [show ((preds j).map (fun i => ((0 : ℕ) : ℚ))).sum = 0 by simpa using h0, add_zero]
      split_ifs <;> simp
    | succ n =>
      simp only [Fser, PowerSeries.coeff_mk, cnt, map_add, PowerSeries.coeff_succ_X_mul,
        coeff_list_sum_ps]
      have hx : PowerSeries.coeff (n + 2) (if j.val < 4 then (X : PowerSeries ℚ) else 0) = 0 := by
        split_ifs <;> simp [PowerSeries.coeff_X]
      rw [hx, zero_add]
      have hcast : (((preds j).map (fun i => cnt (n + 1) i)).sum : ℚ) =
          ((preds j).map (fun i => (cnt (n + 1) i : ℚ))).sum := by
        induction preds j with
        | nil => simp
        | cons a as ih => simp [ih]
      exact hcast

private lemma Pser_rec (j : Fin 92) :
    Pser j = (if j.val < 4 then X * D2ser else 0) + X * ((preds j).map Pser).sum := by
  ext n
  cases n with
  | zero =>
    simp only [Pser, PowerSeries.coeff_mk, show (0 : ℕ) < 16 by omega, ↓reduceDIte, Ptbl_zero,
      Int.cast_zero, map_add, coeff_zero_X_mul, add_zero]
    split_ifs <;> simp
  | succ n =>
    simp only [Pser, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_succ_X_mul, coeff_list_sum_ps]
    by_cases hn : n < 15
    · have hn1 : n + 1 < 16 := by omega
      have hn0 : n < 16 := by omega
      simp only [hn1, ↓reduceDIte]
      have hrec := Ptbl_succ j n hn
      rw [hrec]
      push_cast
      have hterm1 : PowerSeries.coeff (n + 1) (if j.val < 4 then X * D2ser else 0) =
          if j.val < 4 then (D2coeff n : ℚ) else 0 := by
        split_ifs <;> simp [PowerSeries.coeff_succ_X_mul, coeff_D2ser]
      rw [hterm1]
      congr 1
      have hcongr : ((preds j).map (fun i => if hk : n < 16 then (Ptbl i ⟨n, hk⟩ : ℚ) else 0)) =
          (preds j).map (fun i => (Ptbl i ⟨n, hn0⟩ : ℚ)) :=
        List.map_congr_left fun i _ => by simp [hn0]
      rw [hcongr, List.map_map]
      rfl
    · have hn1 : ¬ (n + 1 < 16) := by omega
      simp only [hn1, ↓reduceDIte]
      have hterm1 : PowerSeries.coeff (n + 1) (if j.val < 4 then X * D2ser else 0) = 0 := by
        split_ifs
        · rw [PowerSeries.coeff_succ_X_mul, coeff_D2ser]
          have : D2coeff n = 0 := by
            match n with
            | m + 15 => rfl
          simp [this]
        · simp
      rw [hterm1, zero_add]
      symm
      apply List.sum_eq_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      by_cases hn15 : n = 15
      · subst hn15
        simp only [show (15 : ℕ) < 16 by omega, ↓reduceDIte]
        exact_mod_cast Ptbl_fifteen i
      · have : ¬ (n < 16) := by omega
        simp [this]

private lemma Fser_mul_D2ser (j : Fin 92) : Fser j * D2ser = Pser j := by
  let G : Fin 92 → PowerSeries ℚ := fun i => Fser i * D2ser - Pser i
  have hG_rec : ∀ i : Fin 92, G i = X * ((preds i).map G).sum := by
    intro i
    dsimp only [G]
    rw [Fser_rec i, Pser_rec i, add_mul, mul_assoc]
    have hsum_mul : ∀ L : List (Fin 92),
        (L.map Fser).sum * D2ser - (L.map Pser).sum = (L.map (fun k => Fser k * D2ser - Pser k)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a as ih => simp [add_mul, ← ih]; ring
    have h1 : (if i.val < 4 then (X : PowerSeries ℚ) else 0) * D2ser =
        if i.val < 4 then X * D2ser else 0 := by
      split_ifs <;> simp
    rw [h1]
    have h2 : (if i.val < 4 then X * D2ser else 0) + X * (((preds i).map Fser).sum * D2ser) -
        ((if i.val < 4 then X * D2ser else 0) + X * ((preds i).map Pser).sum) =
        X * (((preds i).map Fser).sum * D2ser - ((preds i).map Pser).sum) := by ring
    rw [h2, hsum_mul]
  have hG_zero : ∀ n : ℕ, ∀ i : Fin 92, PowerSeries.coeff n (G i) = 0 := by
    intro n
    induction n with
    | zero =>
      intro i; rw [hG_rec i, coeff_zero_X_mul]
    | succ n ih =>
      intro i
      rw [hG_rec i, PowerSeries.coeff_succ_X_mul, coeff_list_sum_ps]
      apply List.sum_eq_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
      exact ih k
  exact sub_eq_zero.mp (PowerSeries.ext fun n => hG_zero n j)

private lemma acc_sum_Ptbl_aux :
    forallLt 16 (fun k =>
      if hk : k < 16 then
        (accList.map (fun j => Ptbl j ⟨k, hk⟩)).sum == rhs1mX k
      else true) = true := by
  decide

private lemma acc_sum_Pser :
    (accList.map Pser).sum =
      X ^ 2 * (3 + 4 * X + 14 * X ^ 2 - 88 * X ^ 3 + 108 * X ^ 4 + 8 * X ^ 5 - 98 * X ^ 6 +
        60 * X ^ 7 + 9 * X ^ 8 - 16 * X ^ 9 + 4 * X ^ 10) * (1 - X) := by
  have hexp :
      X ^ 2 * (3 + 4 * X + 14 * X ^ 2 - 88 * X ^ 3 + 108 * X ^ 4 + 8 * X ^ 5 - 98 * X ^ 6 +
        60 * X ^ 7 + 9 * X ^ 8 - 16 * X ^ 9 + 4 * X ^ 10) * (1 - X : PowerSeries ℚ) =
      PowerSeries.C 3 * X ^ 2 + PowerSeries.C 1 * X ^ 3 + PowerSeries.C 10 * X ^ 4 -
      PowerSeries.C 102 * X ^ 5 + PowerSeries.C 196 * X ^ 6 - PowerSeries.C 100 * X ^ 7 -
      PowerSeries.C 106 * X ^ 8 + PowerSeries.C 158 * X ^ 9 - PowerSeries.C 51 * X ^ 10 -
      PowerSeries.C 25 * X ^ 11 + PowerSeries.C 20 * X ^ 12 - PowerSeries.C 4 * X ^ 13 := by
    simp only [map_one, map_ofNat]
    ring
  rw [hexp]
  ext k
  rw [coeff_list_sum_ps]
  by_cases hk : k < 16
  · have hcheck := (forallLt_iff 16 _).mp acc_sum_Ptbl_aux k hk
    simp only [hk, ↓reduceDIte, beq_iff_eq] at hcheck
    have hlhs : (accList.map (fun j => PowerSeries.coeff k (Pser j))).sum = (rhs1mX k : ℚ) := by
      simp only [Pser, PowerSeries.coeff_mk, hk, ↓reduceDIte]
      rw [← hcheck]
      simp [accList]
    rw [hlhs]
    simp only [map_add, map_sub, coeff_C_mul_X_pow]
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [rhs1mX]
  · have hlhs : (accList.map (fun j => PowerSeries.coeff k (Pser j))).sum = 0 := by
      simp [accList, Pser, hk]
    rw [hlhs]
    simp only [map_add, map_sub, coeff_C_mul_X_pow]
    have h2 : k ≠ 2 := by omega
    have h3 : k ≠ 3 := by omega
    have h4 : k ≠ 4 := by omega
    have h5 : k ≠ 5 := by omega
    have h6 : k ≠ 6 := by omega
    have h7 : k ≠ 7 := by omega
    have h8 : k ≠ 8 := by omega
    have h9 : k ≠ 9 := by omega
    have h10 : k ≠ 10 := by omega
    have h11 : k ≠ 11 := by omega
    have h12 : k ≠ 12 := by omega
    have h13 : k ≠ 13 := by omega
    simp [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private lemma Aser_eq_acc_sum :
    PowerSeries.mk (fun n => if n < 2 then (0 : ℚ) else (a n : ℚ)) = (accList.map Fser).sum := by
  ext n
  rw [PowerSeries.coeff_mk, coeff_list_sum_ps]
  by_cases hn : n < 2
  · simp only [hn, ↓reduceIte]
    have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with rfl | rfl <;> simp [accList, Fser, cnt]
  · simp only [hn, ↓reduceIte]
    rw [a_eq_sum_acc n (by omega)]
    simp [accList, Fser]

private lemma gf_main :
    PowerSeries.mk (fun n => if n < 2 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) ^ 6 * (1 - 2 * X) ^ 3) =
      X ^ 2 * (3 + 4 * X + 14 * X ^ 2 - 88 * X ^ 3 + 108 * X ^ 4 + 8 * X ^ 5 - 98 * X ^ 6 +
        60 * X ^ 7 + 9 * X ^ 8 - 16 * X ^ 9 + 4 * X ^ 10) := by
  have hmul :
      PowerSeries.mk (fun n => if n < 2 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) ^ 6 * (1 - 2 * X) ^ 3) * (1 - X) =
      X ^ 2 * (3 + 4 * X + 14 * X ^ 2 - 88 * X ^ 3 + 108 * X ^ 4 + 8 * X ^ 5 - 98 * X ^ 6 +
        60 * X ^ 7 + 9 * X ^ 8 - 16 * X ^ 9 + 4 * X ^ 10) * (1 - X) := by
    rw [Aser_eq_acc_sum, mul_assoc]
    change (accList.map Fser).sum * D2ser = _
    have hsum : (accList.map Fser).sum * D2ser = (accList.map Pser).sum := by
      simp only [accList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        add_mul, Fser_mul_D2ser]
    rw [hsum, acc_sum_Pser]
  have hne : (1 - X : PowerSeries ℚ) ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.coeff 0) h
    simp at this
  exact mul_right_cancel₀ hne hmul

private lemma rec_main :
    ∀ n : ℕ, 13 ≤ n →
      (a n : ℤ) = 12 * a (n - 1) - 63 * a (n - 2) + 190 * a (n - 3) - 363 * a (n - 4) +
        456 * a (n - 5) - 377 * a (n - 6) + 198 * a (n - 7) - 60 * a (n - 8) + 8 * a (n - 9) := by
  intro n hn
  set A := PowerSeries.mk (fun k => if k < 2 then (0 : ℚ) else (a k : ℚ))
  have h1 : A * (1 - 12 * X + 63 * X ^ 2 - 190 * X ^ 3 + 363 * X ^ 4 - 456 * X ^ 5 +
      377 * X ^ 6 - 198 * X ^ 7 + 60 * X ^ 8 - 8 * X ^ 9) =
      PowerSeries.C 3 * X ^ 2 + PowerSeries.C 4 * X ^ 3 + PowerSeries.C 14 * X ^ 4 -
      PowerSeries.C 88 * X ^ 5 + PowerSeries.C 108 * X ^ 6 + PowerSeries.C 8 * X ^ 7 -
      PowerSeries.C 98 * X ^ 8 + PowerSeries.C 60 * X ^ 9 + PowerSeries.C 9 * X ^ 10 -
      PowerSeries.C 16 * X ^ 11 + PowerSeries.C 4 * X ^ 12 := by
    have h := gf_main
    have hD : ((1 - X) ^ 6 * (1 - 2 * X) ^ 3 : PowerSeries ℚ) =
        1 - 12 * X + 63 * X ^ 2 - 190 * X ^ 3 + 363 * X ^ 4 - 456 * X ^ 5 +
        377 * X ^ 6 - 198 * X ^ 7 + 60 * X ^ 8 - 8 * X ^ 9 := by ring
    have hR : X ^ 2 * (3 + 4 * X + 14 * X ^ 2 - 88 * X ^ 3 + 108 * X ^ 4 + 8 * X ^ 5 - 98 * X ^ 6 +
        60 * X ^ 7 + 9 * X ^ 8 - 16 * X ^ 9 + 4 * X ^ 10 : PowerSeries ℚ) =
        PowerSeries.C 3 * X ^ 2 + PowerSeries.C 4 * X ^ 3 + PowerSeries.C 14 * X ^ 4 -
        PowerSeries.C 88 * X ^ 5 + PowerSeries.C 108 * X ^ 6 + PowerSeries.C 8 * X ^ 7 -
        PowerSeries.C 98 * X ^ 8 + PowerSeries.C 60 * X ^ 9 + PowerSeries.C 9 * X ^ 10 -
        PowerSeries.C 16 * X ^ 11 + PowerSeries.C 4 * X ^ 12 := by
      simp only [map_ofNat]; ring
    rw [← hD, ← hR]; exact h
  have hcoeff_n := congrArg (PowerSeries.coeff n) h1
  have hrhs : PowerSeries.coeff n
      (PowerSeries.C 3 * X ^ 2 + PowerSeries.C 4 * X ^ 3 + PowerSeries.C 14 * X ^ 4 -
        PowerSeries.C 88 * X ^ 5 + PowerSeries.C 108 * X ^ 6 + PowerSeries.C 8 * X ^ 7 -
        PowerSeries.C 98 * X ^ 8 + PowerSeries.C 60 * X ^ 9 + PowerSeries.C 9 * X ^ 10 -
        PowerSeries.C 16 * X ^ 11 + PowerSeries.C 4 * X ^ 12 : PowerSeries ℚ) = 0 := by
    simp only [map_add, map_sub, coeff_C_mul_X_pow,
      show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega,
      show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega,
      show n ≠ 10 by omega, show n ≠ 11 by omega, show n ≠ 12 by omega, ↓reduceIte]
    norm_num
  have hshift : ∀ (c : ℚ) (k : ℕ), k ≤ 9 →
      PowerSeries.coeff n (PowerSeries.C c * (X ^ k * A)) = c * (a (n - k) : ℚ) := by
    intro c k hk
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    have hle : k ≤ n := by omega
    simp only [hle, ↓reduceIte, A, PowerSeries.coeff_mk, show ¬ (n - k < 2) by omega]
  have hlhs : PowerSeries.coeff n
      (A * (1 - 12 * X + 63 * X ^ 2 - 190 * X ^ 3 + 363 * X ^ 4 - 456 * X ^ 5 +
        377 * X ^ 6 - 198 * X ^ 7 + 60 * X ^ 8 - 8 * X ^ 9)) =
      (a n : ℚ) - 12 * a (n - 1) + 63 * a (n - 2) - 190 * a (n - 3) + 363 * a (n - 4) -
      456 * a (n - 5) + 377 * a (n - 6) - 198 * a (n - 7) + 60 * a (n - 8) - 8 * a (n - 9) := by
    have hexp :
        A * (1 - 12 * X + 63 * X ^ 2 - 190 * X ^ 3 + 363 * X ^ 4 - 456 * X ^ 5 +
          377 * X ^ 6 - 198 * X ^ 7 + 60 * X ^ 8 - 8 * X ^ 9) =
        PowerSeries.C 1 * (X ^ 0 * A) - PowerSeries.C 12 * (X ^ 1 * A) +
        PowerSeries.C 63 * (X ^ 2 * A) - PowerSeries.C 190 * (X ^ 3 * A) +
        PowerSeries.C 363 * (X ^ 4 * A) - PowerSeries.C 456 * (X ^ 5 * A) +
        PowerSeries.C 377 * (X ^ 6 * A) - PowerSeries.C 198 * (X ^ 7 * A) +
        PowerSeries.C 60 * (X ^ 8 * A) - PowerSeries.C 8 * (X ^ 9 * A) := by
      simp only [map_one, map_ofNat, pow_zero, pow_one]; ring
    rw [hexp]
    simp only [map_add, map_sub,
      hshift 1 0 (by omega), hshift 12 1 (by omega), hshift 63 2 (by omega),
      hshift 190 3 (by omega), hshift 363 4 (by omega), hshift 456 5 (by omega),
      hshift 377 6 (by omega), hshift 198 7 (by omega), hshift 60 8 (by omega),
      hshift 8 9 (by omega), Nat.sub_zero, one_mul]
  rw [hlhs, hrhs] at hcoeff_n
  have hq : ((a n : ℤ) : ℚ) =
      ((12 * a (n - 1) - 63 * a (n - 2) + 190 * a (n - 3) - 363 * a (n - 4) +
        456 * a (n - 5) - 377 * a (n - 6) + 198 * a (n - 7) - 60 * a (n - 8) + 8 * a (n - 9) : ℤ) : ℚ) := by
    push_cast; linarith
  exact Int.cast_injective hq

private def barker (n : ℕ) : ℚ :=
  (-314880 + 315315 * (2 : ℚ) ^ n - (139264 + 79785 * (2 : ℚ) ^ n) * (n : ℚ) +
    5 * (-5248 + 1323 * (2 : ℚ) ^ n) * (n : ℚ) ^ 2 - 3280 * (n : ℚ) ^ 3 -
    160 * (n : ℚ) ^ 4 - 16 * (n : ℚ) ^ 5) / 240

private lemma barker_rec (n : ℕ) (hn : 13 ≤ n) :
    barker n = 12 * barker (n - 1) - 63 * barker (n - 2) + 190 * barker (n - 3) -
      363 * barker (n - 4) + 456 * barker (n - 5) - 377 * barker (n - 6) +
      198 * barker (n - 7) - 60 * barker (n - 8) + 8 * barker (n - 9) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  have h1 : m + 9 - 1 = m + 8 := by omega
  have h2 : m + 9 - 2 = m + 7 := by omega
  have h3 : m + 9 - 3 = m + 6 := by omega
  have h4 : m + 9 - 4 = m + 5 := by omega
  have h5 : m + 9 - 5 = m + 4 := by omega
  have h6 : m + 9 - 6 = m + 3 := by omega
  have h7 : m + 9 - 7 = m + 2 := by omega
  have h8 : m + 9 - 8 = m + 1 := by omega
  have h9 : m + 9 - 9 = m := by omega
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  unfold barker
  push_cast
  ring

private lemma cnt_acc_init :
    (accList.map (fun j => cnt 4 j)).sum = 305 ∧
    (accList.map (fun j => cnt 5 j)).sum = 1622 ∧
    (accList.map (fun j => cnt 6 j)).sum = 6868 ∧
    (accList.map (fun j => cnt 7 j)).sum = 25036 ∧
    (accList.map (fun j => cnt 8 j)).sum = 82224 ∧
    (accList.map (fun j => cnt 9 j)).sum = 250208 ∧
    (accList.map (fun j => cnt 10 j)).sum = 718536 ∧
    (accList.map (fun j => cnt 11 j)).sum = 1972132 ∧
    (accList.map (fun j => cnt 12 j)).sum = 5220384 := by
  decide

private lemma closed_main :
    ∀ n : ℕ, 3 < n → (a n : ℚ) = barker n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h13 : 13 ≤ n
    · have hrec_z := rec_main n h13
      have hrec_q : (a n : ℚ) =
          12 * (a (n - 1) : ℚ) - 63 * (a (n - 2) : ℚ) + 190 * (a (n - 3) : ℚ) -
          363 * (a (n - 4) : ℚ) + 456 * (a (n - 5) : ℚ) - 377 * (a (n - 6) : ℚ) +
          198 * (a (n - 7) : ℚ) - 60 * (a (n - 8) : ℚ) + 8 * (a (n - 9) : ℚ) := by
        exact_mod_cast hrec_z
      rw [hrec_q, barker_rec n h13,
        ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega),
        ih (n - 3) (by omega) (by omega), ih (n - 4) (by omega) (by omega),
        ih (n - 5) (by omega) (by omega), ih (n - 6) (by omega) (by omega),
        ih (n - 7) (by omega) (by omega), ih (n - 8) (by omega) (by omega),
        ih (n - 9) (by omega) (by omega)]
    · have hcases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
      obtain ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := cnt_acc_init
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [a_eq_sum_acc 4 (by omega), h4]; norm_num [barker]
      · rw [a_eq_sum_acc 5 (by omega), h5]; norm_num [barker]
      · rw [a_eq_sum_acc 6 (by omega), h6]; norm_num [barker]
      · rw [a_eq_sum_acc 7 (by omega), h7]; norm_num [barker]
      · rw [a_eq_sum_acc 8 (by omega), h8]; norm_num [barker]
      · rw [a_eq_sum_acc 9 (by omega), h9]; norm_num [barker]
      · rw [a_eq_sum_acc 10 (by omega), h10]; norm_num [barker]
      · rw [a_eq_sum_acc 11 (by omega), h11]; norm_num [barker]
      · rw [a_eq_sum_acc 12 (by omega), h12]; norm_num [barker]

end OMA.S_oeis_a165386_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a165386.main :=
  ⟨OMA.S_oeis_a165386_Proof.rec_main,
   OMA.S_oeis_a165386_Proof.gf_main,
   OMA.S_oeis_a165386_Proof.closed_main⟩
