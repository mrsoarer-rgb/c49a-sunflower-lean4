/-
  PalomarSolution.lean
  Standalone zero-Mathlib Lean 4.35.0 proof of the 7 target declarations in
  PalomarChallenge.lean for the Erdos-Szemeredi 3-sunflower-free capacity
  lower bound (C_49a > 1.570659483828804).

  All 7 target theorems compile with zero external imports, zero sorry, zero
  native_decide, and standard axioms only. Passing from the recurrence's
  asymptotic growth to the exact real radical limit C_49a >= (26537 + sqrt(589290928))^(1/24)
  is an informal deduction outside this zero-Mathlib development.
-/
module

@[expose] public section

namespace C49aSunflowerCapacity

/-- Three subsets `A, B, C` of `Fin n` have no coordinate of weight 2,
    equivalently `A ∩ B = A ∩ C = B ∩ C`. -/
def HasNoWeightTwo {n : Nat} (A B C : Fin n → Bool) : Prop :=
  ∀ i : Fin n,
    ((A i && B i) = (A i && C i)) ∧ ((A i && B i) = (B i && C i))

/-- A 3-sunflower consists of three pairwise distinct subsets whose
    pairwise intersections all agree. -/
def IsThreeSunflower {n : Nat} (A B C : Fin n → Bool) : Prop :=
  A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ HasNoWeightTwo A B C

/-- A family of subsets of `Fin n` is 3-sunflower-free if it is duplicate-free
    and contains no 3-sunflower. -/
def ThreeSunflowerFree (n : Nat) (F : List (Fin n → Bool)) : Prop :=
  F.Nodup ∧ ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ¬ IsThreeSunflower A B C

/-- A family is Sperner (an antichain) if no member is a proper subset of another. -/
def IsSperner {n : Nat} (F : List (Fin n → Bool)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (∀ i : Fin n, A i = true → B i = true) → A = B

/-- A family is strongly 3-sunflower-free if it is duplicate-free and no three
    members (not all equal) satisfy `HasNoWeightTwo`. Equivalently, it is
    3-sunflower-free and Sperner. -/
def StronglyThreeSunflowerFree (n : Nat) (F : List (Fin n → Bool)) : Prop :=
  F.Nodup ∧ ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, HasNoWeightTwo A B C → A = B ∧ B = C

/-- Number of sets in `F` whose distinguished chain ports `(0, 1)` equal `(p0, p1)`. -/
def portCount {m : Nat} (F : List (Fin (m + 2) → Bool)) (p0 p1 : Bool) : Nat :=
  (F.filter (fun S =>
    (S ⟨0, Nat.zero_lt_succ (m + 1)⟩ == p0) &&
    (S ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ == p1))).length

/-- Zero-pad a subset of `Fin m` to a subset of `Fin n` by setting coordinates `≥ m`
    to `false`. -/
def padSet {m n : Nat} (S : Fin m → Bool) : Fin n → Bool :=
  fun i => if h : i.val < m then S ⟨i.val, h⟩ else false

/-- Glue two sets `a` on `Fin (m + 2)` and `b` on `Fin (n + 2)` by dropping the
    internal ports `a 1` and `b 0`, keeping outer ports `(a 0, b 1)` at indices `(0, 1)`,
    and placing the interior coordinates of `a` and `b` disjointly at indices `2 .. m + n + 1`. -/
def glueSet {m n : Nat} (a : Fin (m + 2) → Bool) (b : Fin (n + 2) → Bool) :
    Fin (m + n + 2) → Bool :=
  fun i =>
    if _h0 : i.val = 0 then a ⟨0, Nat.zero_lt_succ (m + 1)⟩
    else if _h1 : i.val = 1 then b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩
    else if hm : i.val < m + 2 then a ⟨i.val, hm⟩
    else b ⟨i.val - m,
      Nat.sub_lt_left_of_lt_add
        (Nat.le_trans (Nat.le_add_right m 2) (Nat.le_of_not_lt hm))
        (Nat.lt_of_lt_of_eq i.isLt (Nat.add_assoc m n 2))⟩

/-- Opposite-port glued family formed from all pairs `(a, b) ∈ A × B` whose
    internal ports `a 1` and `b 0` are opposite (`a 1 ≠ b 0`). -/
def glueList {m n : Nat}
    (A : List (Fin (m + 2) → Bool)) (B : List (Fin (n + 2) → Bool)) :
    List (Fin (m + n + 2) → Bool) :=
  A.flatMap (fun a =>
    (B.filter (fun b => a ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ != b ⟨0, Nat.zero_lt_succ (n + 1)⟩)).map
      (fun b => glueSet a b))

/-- Exact right-port totals `(x_k, y_k)` after chaining `k` copies of a 26-point
    block with port counts `(N_00, N_01, N_10, N_11) = (16036, 26537, 26537, 36748)`.
    Here `T = [[26537, 16036], [36748, 26537]]` and `(x_k, y_k)^T = T^k (1, 1)^T`. -/
def chainPortPair : Nat → Nat × Nat
  | 0 => (1, 1)
  | k + 1 =>
    let p := chainPortPair k
    (26537 * p.1 + 16036 * p.2, 36748 * p.1 + 26537 * p.2)

/-- Total cardinality of the `k`-block opposite-port chain on `24 * k + 2` points. -/
def chainSize (k : Nat) : Nat :=
  (chainPortPair k).1 + (chainPortPair k).2

-- ============================================================================
-- SECTION 1: EQUIVALENCE, ZERO-PADDING, AND GENERAL OPPOSITE-PORT GLUING
-- ============================================================================

private theorem hasNoWeightTwo_refl_subset {n : Nat} {A C : Fin n → Bool}
    (hsub : ∀ i : Fin n, A i = true → C i = true) : HasNoWeightTwo A A C := by
  intro i
  cases hAi : A i
  · simp
  · have hCi := hsub i hAi
    simp [hCi]

private theorem subset_of_hasNoWeightTwo_left {n : Nat} {A C : Fin n → Bool}
    (h : HasNoWeightTwo A A C) : ∀ i : Fin n, A i = true → C i = true := by
  intro i hAi
  have hi := (h i).1
  rw [hAi] at hi
  simpa using hi.symm

private theorem hasNoWeightTwo_comm12 {n : Nat} {A B C : Fin n → Bool}
    (h : HasNoWeightTwo A B C) : HasNoWeightTwo B A C := by
  intro i
  have ⟨h1, h2⟩ := h i
  rw [Bool.and_comm (B i) (A i)]
  exact ⟨h2, h1⟩

private theorem hasNoWeightTwo_comm23 {n : Nat} {A B C : Fin n → Bool}
    (h : HasNoWeightTwo A B C) : HasNoWeightTwo A C B := by
  intro i
  have ⟨h1, h2⟩ := h i
  rw [Bool.and_comm (C i) (B i)]
  exact ⟨h1.symm, h1.symm.trans h2⟩

theorem strongly_three_sunflower_free_iff (n : Nat) (F : List (Fin n → Bool)) :
    StronglyThreeSunflowerFree n F ↔ ThreeSunflowerFree n F ∧ IsSperner F := by
  constructor
  · intro ⟨hnd, hstr⟩
    refine ⟨⟨hnd, ?_⟩, ?_⟩
    · intro A hA B hB C hC ⟨hAB, _, _, hnw⟩
      exact hAB (hstr A hA B hB C hC hnw).1
    · intro A hA B hB hsub
      exact (hstr A hA A hA B hB (hasNoWeightTwo_refl_subset hsub)).2
  · intro ⟨⟨hnd, h3sf⟩, hsp⟩
    refine ⟨hnd, ?_⟩
    intro A hA B hB C hC hnw
    by_cases hAB : A = B
    · subst hAB
      have hAC : A = C := hsp A hA C hC (subset_of_hasNoWeightTwo_left hnw)
      exact ⟨rfl, hAC⟩
    · by_cases hAC : A = C
      · subst hAC
        have hAB' : A = B := hsp A hA B hB (subset_of_hasNoWeightTwo_left (hasNoWeightTwo_comm23 hnw))
        exact absurd hAB' hAB
      · by_cases hBC : B = C
        · subst hBC
          have hBA : B = A := hsp B hB A hA (subset_of_hasNoWeightTwo_left (hasNoWeightTwo_comm23 (hasNoWeightTwo_comm12 hnw)))
          exact absurd hBA.symm hAB
        · exact False.elim (h3sf A hA B hB C hC ⟨hAB, hAC, hBC, hnw⟩)

-- General List helpers (zero Mathlib)

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {xs : List α}
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) (hnd : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h) hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    have hab : a = b := hinj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hfb.symm
    exact hnd.1 (hab ▸ hb)

private theorem nodup_filter_of_nodup {α : Type} (p : α → Bool) {xs : List α}
    (hnd : xs.Nodup) : (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      exact hnd.1 (List.mem_filter.mp hmem).1

private theorem nodup_append_of_disjoint {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ a ∈ xs, a ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hy
  | cons a tl ih =>
    rw [List.nodup_cons] at hx
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hx.2 (fun z hz => hdisj z (List.mem_cons_of_mem a hz))⟩
    rw [List.mem_append]
    intro h
    cases h with
    | inl h1 => exact hx.1 h1
    | inr h2 => exact hdisj a (List.mem_cons_self ..) h2

private theorem nodup_flatMap_of_disjoint {α β : Type} {xs : List α} {f : α → List β}
    (hnd : xs.Nodup)
    (heach : ∀ a ∈ xs, (f a).Nodup)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ y ∈ f a, y ∉ f b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    apply nodup_append_of_disjoint
    · exact heach a (List.mem_cons_self ..)
    · exact ih hnd.2
        (fun z hz => heach z (List.mem_cons_of_mem a hz))
        (fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)
    · intro y hy hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨b, hb, hyb⟩
      have hab : a ≠ b := fun h => hnd.1 (h ▸ hb)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hab y hy hyb

private theorem filter_flatMap_eq {α β : Type} (p : β → Bool) (xs : List α) (f : α → List β) :
    (xs.flatMap f).filter p = xs.flatMap (fun a => (f a).filter p) := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp [List.flatMap_cons, List.filter_append, ih]

private theorem length_flatMap_sum {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map (fun a => (f a).length)).sum := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp [List.flatMap_cons, List.length_append, ih]

private theorem sum_map_const {α : Type} (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem length_filter_split {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons]
    cases p a <;> simp <;> omega

private theorem filter_and_eq {α : Type} (p q : α → Bool) (xs : List α) :
    (xs.filter (fun x => p x && q x)).length +
    (xs.filter (fun x => p x && !(q x))).length = (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons]
    cases p a <;> cases q a <;> simp <;> omega

private theorem length_eq_sum_ports {m : Nat} (F : List (Fin (m + 2) → Bool)) :
    F.length = portCount F false false + portCount F false true +
               portCount F true false + portCount F true true := by
  let p0 : (Fin (m + 2) → Bool) → Bool := fun S => S ⟨0, Nat.zero_lt_succ (m + 1)⟩
  let p1 : (Fin (m + 2) → Bool) → Bool := fun S => S ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩
  have h0 := length_filter_split p0 F
  have h1 := filter_and_eq p0 p1 F
  have h2 := filter_and_eq (fun S => !(p0 S)) p1 F
  have eqTT : portCount F true true = (F.filter (fun S => p0 S && p1 S)).length := by
    unfold portCount; apply congrArg List.length; apply List.filter_congr; intro S _
    simp only [p0, p1]; cases S ⟨0, Nat.zero_lt_succ (m + 1)⟩ <;> cases S ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ <;> rfl
  have eqTF : portCount F true false = (F.filter (fun S => p0 S && !(p1 S))).length := by
    unfold portCount; apply congrArg List.length; apply List.filter_congr; intro S _
    simp only [p0, p1]; cases S ⟨0, Nat.zero_lt_succ (m + 1)⟩ <;> cases S ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ <;> rfl
  have eqFT : portCount F false true = (F.filter (fun S => !(p0 S) && p1 S)).length := by
    unfold portCount; apply congrArg List.length; apply List.filter_congr; intro S _
    simp only [p0, p1]; cases S ⟨0, Nat.zero_lt_succ (m + 1)⟩ <;> cases S ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ <;> rfl
  have eqFF : portCount F false false = (F.filter (fun S => !(p0 S) && !(p1 S))).length := by
    unfold portCount; apply congrArg List.length; apply List.filter_congr; intro S _
    simp only [p0, p1]; cases S ⟨0, Nat.zero_lt_succ (m + 1)⟩ <;> cases S ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ <;> rfl
  omega

-- Zero-padding

theorem zero_pad_preserves_strongly_three_sunflower_free (m n : Nat) (hmn : m ≤ n)
    (F : List (Fin m → Bool)) (hF : StronglyThreeSunflowerFree m F) :
    StronglyThreeSunflowerFree n (F.map (padSet (n := n))) ∧
    (F.map (padSet (n := n))).length = F.length := by
  refine ⟨⟨?_, ?_⟩, List.length_map ..⟩
  · apply nodup_map_of_inj _ hF.1
    intro A _ B _ heq
    funext i
    have h1 := congrFun heq ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩
    simp only [padSet, i.isLt, dite_true] at h1
    exact h1
  · intro X hX Y hY Z hZ hnw
    rw [List.mem_map] at hX hY hZ
    rcases hX with ⟨A, hA, rfl⟩
    rcases hY with ⟨B, hB, rfl⟩
    rcases hZ with ⟨C, hC, rfl⟩
    have hnw' : HasNoWeightTwo A B C := by
      intro i
      have hi := hnw ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩
      simp only [padSet, i.isLt, dite_true] at hi
      exact hi
    have ⟨hAB, hBC⟩ := hF.2 A hA B hB C hC hnw'
    subst hAB; subst hBC
    exact ⟨rfl, rfl⟩

-- Opposite-port gluing

private theorem glueSet_p0 {m n : Nat} (a : Fin (m + 2) → Bool) (b : Fin (n + 2) → Bool) :
    glueSet a b ⟨0, Nat.zero_lt_succ (m + n + 1)⟩ = a ⟨0, Nat.zero_lt_succ (m + 1)⟩ := by
  simp [glueSet]

private theorem glueSet_p1 {m n : Nat} (a : Fin (m + 2) → Bool) (b : Fin (n + 2) → Bool) :
    glueSet a b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (m + n))⟩ =
      b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ := by
  simp [glueSet]

private theorem bool_eq_not_of_ne {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all

private theorem glueSet_inj {m n : Nat}
    {A : List (Fin (m + 2) → Bool)} (hA : StronglyThreeSunflowerFree (m + 2) A)
    {a1 a2 : Fin (m + 2) → Bool} (ha1 : a1 ∈ A) (ha2 : a2 ∈ A)
    {b1 b2 : Fin (n + 2) → Bool}
    (hopp1 : a1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ ≠ b1 ⟨0, Nat.zero_lt_succ (n + 1)⟩)
    (hopp2 : a2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ ≠ b2 ⟨0, Nat.zero_lt_succ (n + 1)⟩)
    (heq : glueSet a1 b1 = glueSet a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have hspA : IsSperner A := ((strongly_three_sunflower_free_iff (m + 2) A).mp hA).2
  have ha_rest : ∀ i : Fin (m + 2), i.val ≠ 1 → a1 i = a2 i := by
    intro i hi1
    by_cases hi0 : i.val = 0
    · have hi' : i = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := Fin.ext hi0
      rw [hi']
      have h0 := congrFun heq ⟨0, Nat.zero_lt_succ (m + n + 1)⟩
      simpa [glueSet] using h0
    · have hj : i.val < m + n + 2 := by omega
      have h := congrFun heq ⟨i.val, hj⟩
      simp only [glueSet, hi0, hi1, i.isLt, dite_false, dite_true] at h
      exact h
  have ha12 : a1 = a2 := by
    cases h1 : a1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ <;>
    cases h2 : a2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩
    · funext i; by_cases hi : i.val = 1
      · have hi' : i = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ := Fin.ext hi
        rw [hi', h1, h2]
      · exact ha_rest i hi
    · apply hspA a1 ha1 a2 ha2
      intro i hi
      by_cases hi1 : i.val = 1
      · have hi' : i = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ := Fin.ext hi1
        rw [hi', h1] at hi; exact absurd hi Bool.false_ne_true
      · rw [← ha_rest i hi1]; exact hi
    · symm; apply hspA a2 ha2 a1 ha1
      intro i hi
      by_cases hi1 : i.val = 1
      · have hi' : i = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ := Fin.ext hi1
        rw [hi', h2] at hi; exact absurd hi Bool.false_ne_true
      · rw [ha_rest i hi1]; exact hi
    · funext i; by_cases hi : i.val = 1
      · have hi' : i = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ := Fin.ext hi
        rw [hi', h1, h2]
      · exact ha_rest i hi
  have hb0 : b1 ⟨0, Nat.zero_lt_succ (n + 1)⟩ = b2 ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
    rw [bool_eq_not_of_ne hopp1, bool_eq_not_of_ne hopp2, ha12]
  have hb12 : b1 = b2 := by
    funext j
    by_cases hj0 : j.val = 0
    · have hj' : j = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := Fin.ext hj0
      rw [hj']; exact hb0
    · by_cases hj1 : j.val = 1
      · have hj' : j = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ := Fin.ext hj1
        rw [hj']
        have h := congrFun heq ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (m + n))⟩
        simpa [glueSet] using h
      · have hlt : j.val + m < m + n + 2 := by omega
        have h0' : j.val + m ≠ 0 := by omega
        have h1' : j.val + m ≠ 1 := by omega
        have hm' : ¬ (j.val + m < m + 2) := by omega
        have h := congrFun heq ⟨j.val + m, hlt⟩
        simp only [glueSet, h0', h1', hm', dite_false] at h
        have hsub : (⟨j.val + m - m, by omega⟩ : Fin (n + 2)) = j := Fin.ext (Nat.add_sub_cancel j.val m)
        rw [hsub] at h
        exact h
  exact ⟨ha12, hb12⟩

private theorem port_dichotomy (x1 x2 x3 : Bool) :
    (((x1 && x2) = (x1 && x3) ∧ (x1 && x2) = (x2 && x3)) ∧
     ((!x1 && !x2) = (!x1 && !x3) ∧ (!x1 && !x2) = (!x2 && !x3))) ∨
    (((x1 && x2) = (x1 && x3) ∧ (x1 && x2) = (x2 && x3)) ∧ (x1 ≠ x2 ∨ x2 ≠ x3)) ∨
    (((!x1 && !x2) = (!x1 && !x3) ∧ (!x1 && !x2) = (!x2 && !x3)) ∧ ((!x1) ≠ (!x2) ∨ (!x2) ≠ (!x3))) := by
  cases x1 <;> cases x2 <;> cases x3 <;> decide

private theorem glueSet_hasNoWeightTwo {m n : Nat}
    {A : List (Fin (m + 2) → Bool)} (hA : StronglyThreeSunflowerFree (m + 2) A)
    {B : List (Fin (n + 2) → Bool)} (hB : StronglyThreeSunflowerFree (n + 2) B)
    {a1 a2 a3 : Fin (m + 2) → Bool} (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (ha3 : a3 ∈ A)
    {b1 b2 b3 : Fin (n + 2) → Bool} (hb1 : b1 ∈ B) (hb2 : b2 ∈ B) (hb3 : b3 ∈ B)
    (ho1 : a1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ ≠ b1 ⟨0, Nat.zero_lt_succ (n + 1)⟩)
    (ho2 : a2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ ≠ b2 ⟨0, Nat.zero_lt_succ (n + 1)⟩)
    (ho3 : a3 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ ≠ b3 ⟨0, Nat.zero_lt_succ (n + 1)⟩)
    (hnw : HasNoWeightTwo (glueSet a1 b1) (glueSet a2 b2) (glueSet a3 b3)) :
    glueSet a1 b1 = glueSet a2 b2 ∧ glueSet a2 b2 = glueSet a3 b3 := by
  have ha_rest : ∀ i : Fin (m + 2), i.val ≠ 1 →
      ((a1 i && a2 i) = (a1 i && a3 i)) ∧ ((a1 i && a2 i) = (a2 i && a3 i)) := by
    intro i hi1
    by_cases hi0 : i.val = 0
    · have hi' : i = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := Fin.ext hi0
      rw [hi']
      have h := hnw ⟨0, Nat.zero_lt_succ (m + n + 1)⟩
      simpa [glueSet] using h
    · have h := hnw ⟨i.val, by omega⟩
      simp only [glueSet, hi0, hi1, i.isLt, dite_false, dite_true] at h
      exact h
  have hb_rest : ∀ j : Fin (n + 2), j.val ≠ 0 →
      ((b1 j && b2 j) = (b1 j && b3 j)) ∧ ((b1 j && b2 j) = (b2 j && b3 j)) := by
    intro j hj0
    by_cases hj1 : j.val = 1
    · have hj' : j = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ := Fin.ext hj1
      rw [hj']
      have h := hnw ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (m + n))⟩
      simpa [glueSet] using h
    · have h := hnw ⟨j.val + m, by omega⟩
      have h0' : j.val + m ≠ 0 := by omega
      have h1' : j.val + m ≠ 1 := by omega
      have hm' : ¬ (j.val + m < m + 2) := by omega
      simp only [glueSet, h0', h1', hm', dite_false] at h
      have hsub : (⟨j.val + m - m, by omega⟩ : Fin (n + 2)) = j := Fin.ext (Nat.add_sub_cancel j.val m)
      rw [hsub] at h
      exact h
  let p1A : Fin (m + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩
  let p0B : Fin (n + 2) := ⟨0, Nat.zero_lt_succ (n + 1)⟩
  have hb1eq : b1 p0B = !(a1 p1A) := bool_eq_not_of_ne ho1
  have hb2eq : b2 p0B = !(a2 p1A) := bool_eq_not_of_ne ho2
  have hb3eq : b3 p0B = !(a3 p1A) := bool_eq_not_of_ne ho3
  have mkA :
      ((a1 p1A && a2 p1A) = (a1 p1A && a3 p1A) ∧ (a1 p1A && a2 p1A) = (a2 p1A && a3 p1A)) →
      a1 = a2 ∧ a2 = a3 := by
    intro h1
    apply hA.2 a1 ha1 a2 ha2 a3 ha3
    intro i
    by_cases hi : i.val = 1
    · have hi' : i = p1A := Fin.ext hi
      rw [hi']; exact h1
    · exact ha_rest i hi
  have mkB :
      ((!(a1 p1A) && !(a2 p1A)) = (!(a1 p1A) && !(a3 p1A)) ∧
       (!(a1 p1A) && !(a2 p1A)) = (!(a2 p1A) && !(a3 p1A))) →
      b1 = b2 ∧ b2 = b3 := by
    intro h0
    apply hB.2 b1 hb1 b2 hb2 b3 hb3
    intro j
    by_cases hj : j.val = 0
    · have hj' : j = p0B := Fin.ext hj
      rw [hj', hb1eq, hb2eq, hb3eq]; exact h0
    · exact hb_rest j hj
  rcases port_dichotomy (a1 p1A) (a2 p1A) (a3 p1A) with ⟨hCA, hCB⟩ | ⟨hCA, hneA⟩ | ⟨hCB, hneB⟩
  · have ⟨e1, e2⟩ := mkA hCA
    have ⟨f1, f2⟩ := mkB hCB
    subst e1; subst e2; subst f1; subst f2
    exact ⟨rfl, rfl⟩
  · have ⟨e1, e2⟩ := mkA hCA
    rcases hneA with hne | hne
    · exact absurd (congrFun e1 p1A) hne
    · exact absurd (congrFun e2 p1A) hne
  · have ⟨f1, f2⟩ := mkB hCB
    rcases hneB with hne | hne
    · have h := congrFun f1 p0B
      rw [hb1eq, hb2eq] at h
      exact absurd h hne
    · have h := congrFun f2 p0B
      rw [hb2eq, hb3eq] at h
      exact absurd h hne

private theorem portCount_glueList {m n : Nat}
    (A : List (Fin (m + 2) → Bool)) (B : List (Fin (n + 2) → Bool)) (p0 p1 : Bool) :
    portCount (glueList A B) p0 p1 =
      portCount A p0 false * portCount B true p1 +
      portCount A p0 true * portCount B false p1 := by
  let pred : (Fin (m + n + 2) → Bool) → Bool := fun S =>
    (S ⟨0, Nat.zero_lt_succ (m + n + 1)⟩ == p0) &&
    (S ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (m + n))⟩ == p1)
  have hflt : portCount (glueList A B) p0 p1 = ((glueList A B).filter pred).length := rfl
  rw [hflt, glueList, filter_flatMap_eq, length_flatMap_sum]
  have hstep : ∀ xs : List (Fin (m + 2) → Bool),
      (xs.map (fun a =>
        (((B.filter (fun b => a ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ != b ⟨0, Nat.zero_lt_succ (n + 1)⟩)).map
          (fun b => glueSet a b)).filter pred).length)).sum =
      portCount xs p0 false * portCount B true p1 +
      portCount xs p0 true * portCount B false p1 := by
    intro xs
    induction xs with
    | nil => simp [portCount]
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hterm :
          (((B.filter (fun b => a ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ != b ⟨0, Nat.zero_lt_succ (n + 1)⟩)).map
            (fun b => glueSet a b)).filter pred).length =
          if a ⟨0, Nat.zero_lt_succ (m + 1)⟩ == p0 then
            if a ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ == false then
              portCount B true p1
            else portCount B false p1
          else 0 := by
        rw [List.filter_map, List.length_map, List.filter_filter]
        have hpred : ∀ b, (pred ∘ glueSet a) b =
            ((a ⟨0, Nat.zero_lt_succ (m + 1)⟩ == p0) &&
             (b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ == p1)) := by
          intro b
          change ((glueSet a b ⟨0, Nat.zero_lt_succ (m + n + 1)⟩ == p0) &&
                  (glueSet a b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (m + n))⟩ == p1)) = _
          rw [glueSet_p0, glueSet_p1]
        cases ha0 : a ⟨0, Nat.zero_lt_succ (m + 1)⟩ == p0 <;>
        cases ha1 : a ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have he : B.filter (fun b => (pred ∘ glueSet a) b && (false != b ⟨0, Nat.zero_lt_succ (n + 1)⟩)) = [] := by
            rw [List.filter_eq_nil_iff]; intro b _; rw [hpred b, ha0]; simp
          rw [he]; rfl
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have he : B.filter (fun b => (pred ∘ glueSet a) b && (true != b ⟨0, Nat.zero_lt_succ (n + 1)⟩)) = [] := by
            rw [List.filter_eq_nil_iff]; intro b _; rw [hpred b, ha0]; simp
          rw [he]; rfl
        · simp only [↓reduceIte, beq_self_eq_true]
          unfold portCount; apply congrArg List.length; apply List.filter_congr
          intro b _; rw [hpred b, ha0]
          cases b ⟨0, Nat.zero_lt_succ (n + 1)⟩ <;> cases (b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ == p1) <;> rfl
        · simp only [↓reduceIte]
          unfold portCount; apply congrArg List.length; apply List.filter_congr
          intro b _; rw [hpred b, ha0]
          cases b ⟨0, Nat.zero_lt_succ (n + 1)⟩ <;> cases (b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ == p1) <;> rfl
      rw [hterm]
      unfold portCount
      simp only [List.filter_cons]
      cases ha0 : (a ⟨0, Nat.zero_lt_succ (m + 1)⟩ == p0) <;>
      cases ha1 : a ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ <;>
      simp [Nat.succ_mul] <;> omega
  exact hstep A

theorem opposite_port_gluing_theorem (m n : Nat)
    (A : List (Fin (m + 2) → Bool)) (B : List (Fin (n + 2) → Bool))
    (hA : StronglyThreeSunflowerFree (m + 2) A)
    (hB : StronglyThreeSunflowerFree (n + 2) B) :
    StronglyThreeSunflowerFree (m + n + 2) (glueList A B) ∧
    portCount (glueList A B) false false =
      portCount A false false * portCount B true false +
      portCount A false true * portCount B false false ∧
    portCount (glueList A B) false true =
      portCount A false false * portCount B true true +
      portCount A false true * portCount B false true ∧
    portCount (glueList A B) true false =
      portCount A true false * portCount B true false +
      portCount A true true * portCount B false false ∧
    portCount (glueList A B) true true =
      portCount A true false * portCount B true true +
      portCount A true true * portCount B false true ∧
    (glueList A B).length =
      portCount (glueList A B) false false + portCount (glueList A B) false true +
      portCount (glueList A B) true false + portCount (glueList A B) true true := by
  refine ⟨⟨?_, ?_⟩,
    portCount_glueList A B false false,
    portCount_glueList A B false true,
    portCount_glueList A B true false,
    portCount_glueList A B true true,
    length_eq_sum_ports (glueList A B)⟩
  · apply nodup_flatMap_of_disjoint hA.1
    · intro a ha
      apply nodup_map_of_inj _ (nodup_filter_of_nodup _ hB.1)
      intro b1 hb1 b2 hb2 heq
      rw [List.mem_filter] at hb1 hb2
      have ho1 : a ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ ≠ b1 ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
        simpa using hb1.2
      have ho2 : a ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ ≠ b2 ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
        simpa using hb2.2
      exact (glueSet_inj hA ha ha ho1 ho2 heq).2
    · intro a1 ha1 a2 ha2 hne y hy1 hy2
      rw [List.mem_map] at hy1 hy2
      rcases hy1 with ⟨b1, hb1, rfl⟩
      rcases hy2 with ⟨b2, hb2, heq⟩
      rw [List.mem_filter] at hb1 hb2
      have ho1 : a1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ ≠ b1 ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
        simpa using hb1.2
      have ho2 : a2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ ≠ b2 ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
        simpa using hb2.2
      exact hne (glueSet_inj hA ha1 ha2 ho1 ho2 heq.symm).1
  · intro x1 hx1 x2 hx2 x3 hx3 hnw
    rw [glueList, List.mem_flatMap] at hx1 hx2 hx3
    rcases hx1 with ⟨a1, ha1, h1⟩
    rcases hx2 with ⟨a2, ha2, h2⟩
    rcases hx3 with ⟨a3, ha3, h3⟩
    rw [List.mem_map] at h1 h2 h3
    rcases h1 with ⟨b1, hb1, rfl⟩
    rcases h2 with ⟨b2, hb2, rfl⟩
    rcases h3 with ⟨b3, hb3, rfl⟩
    rw [List.mem_filter] at hb1 hb2 hb3
    have ho1 : a1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ ≠ b1 ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
      simpa using hb1.2
    have ho2 : a2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ ≠ b2 ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
      simpa using hb2.2
    have ho3 : a3 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ ≠ b3 ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
      simpa using hb3.2
    exact glueSet_hasNoWeightTwo hA hB ha1 ha2 ha3 hb1.1 hb2.1 hb3.1 ho1 ho2 ho3 hnw

-- ============================================================================
-- SECTION 2: BITMASK INFRASTRUCTURE & S_5 / A_5 PERMUTATION SYMMETRY
-- ============================================================================

private def noW2Mask (a b c : Nat) : Bool :=
  (c &&& (a ||| b)) == (a &&& b)

private theorem noW2Mask_symm12 {a b c : Nat} (h : noW2Mask a b c = true) :
    noW2Mask b a c = true := by
  unfold noW2Mask at *
  rw [beq_iff_eq] at *
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun n => n.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_or] at hi ⊢
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hc : c.testBit i <;> simp_all

private theorem noW2Mask_symm23 {a b c : Nat} (h : noW2Mask a b c = true) :
    noW2Mask a c b = true := by
  unfold noW2Mask at *
  rw [beq_iff_eq] at *
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun n => n.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_or] at hi ⊢
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hc : c.testBit i <;> simp_all

private theorem noW2Mask_of_testBits {k a b c : Nat}
    (ha : a < 2 ^ k) (hb : b < 2 ^ k) (hc : c < 2 ^ k)
    (h : ∀ i < k,
      ((a.testBit i && b.testBit i) = (a.testBit i && c.testBit i)) ∧
      ((a.testBit i && b.testBit i) = (b.testBit i && c.testBit i))) :
    noW2Mask a b c = true := by
  unfold noW2Mask
  rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  by_cases hi : i < k
  · have ⟨h1, h2⟩ := h i hi
    cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> cases hc' : c.testBit i <;> simp_all
  · have hge : k ≤ i := Nat.le_of_not_lt hi
    have ha0 : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge))
    have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hge))
    have hc0 : c.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) hge))
    simp [ha0, hb0, hc0]

private theorem testBits_of_noW2Mask {a b c : Nat} (h : noW2Mask a b c = true) (i : Nat) :
    ((a.testBit i && b.testBit i) = (a.testBit i && c.testBit i)) ∧
    ((a.testBit i && b.testBit i) = (b.testBit i && c.testBit i)) := by
  unfold noW2Mask at h
  rw [beq_iff_eq] at h
  have hi := congrArg (fun n => n.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_or] at hi
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hc : c.testBit i <;> simp_all

private theorem eq_of_testBits {k a b : Nat}
    (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : ∀ i < k, a.testBit i = b.testBit i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact h i hi
  · have hge : k ≤ i := Nat.le_of_not_lt hi
    have ha0 : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge))
    have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hge))
    rw [ha0, hb0]

private def packBits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * packBits (fun i => f (i + 1)) k + if f 0 then 1 else 0

private theorem packBits_lt (f : Nat → Bool) : ∀ k : Nat, packBits f k < 2 ^ k
  | 0 => by simp [packBits]
  | k + 1 => by
    simp only [packBits, Nat.pow_succ]
    have ih := packBits_lt (fun i => f (i + 1)) k
    cases f 0 <;> simp <;> omega

private theorem packBits_testBit : ∀ (k : Nat) (f : Nat → Bool) (j : Nat),
    (packBits f k).testBit j = if j < k then f j else false
  | 0, _, j => by simp [packBits]
  | k + 1, f, 0 => by
    simp only [packBits, Nat.zero_lt_succ, ↓reduceIte, Nat.testBit_zero]
    cases f 0 <;> simp <;> omega
  | k + 1, f, j + 1 => by
    simp only [packBits, Nat.testBit_succ]
    have hdiv : (2 * packBits (fun i => f (i + 1)) k + if f 0 then 1 else 0) / 2 =
                packBits (fun i => f (i + 1)) k := by
      cases f 0 <;> simp <;> omega
    rw [hdiv, packBits_testBit k (fun i => f (i + 1)) j]
    by_cases hjk : j < k
    · have hjk' : j + 1 < k + 1 := Nat.succ_lt_succ hjk
      simp [hjk, hjk']
    · have hjk' : ¬ (j + 1 < k + 1) := fun h => hjk (Nat.lt_of_succ_lt_succ h)
      simp [hjk, hjk']

private def pack10 (f : Nat → Bool) : Nat :=
  2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * 0 +
    if f 9 then 1 else 0) +
    if f 8 then 1 else 0) +
    if f 7 then 1 else 0) +
    if f 6 then 1 else 0) +
    if f 5 then 1 else 0) +
    if f 4 then 1 else 0) +
    if f 3 then 1 else 0) +
    if f 2 then 1 else 0) +
    if f 1 then 1 else 0) +
    if f 0 then 1 else 0

private theorem pack10_eq_packBits (f : Nat → Bool) : pack10 f = packBits f 10 := rfl

private def actPerm10 (finv : Nat → Nat) (m : Nat) : Nat :=
  pack10 (fun j => m.testBit (finv j))

private theorem actPerm10_eq_packBits (finv : Nat → Nat) (m : Nat) :
    actPerm10 finv m = packBits (fun j => m.testBit (finv j)) 10 :=
  pack10_eq_packBits _

private theorem actPerm10_lt (finv : Nat → Nat) (m : Nat) : actPerm10 finv m < 1024 := by
  rw [actPerm10_eq_packBits]; exact packBits_lt _ 10

private theorem actPerm10_zero (finv : Nat → Nat) : actPerm10 finv 0 = 0 := by
  apply eq_of_testBits (k := 10) (actPerm10_lt finv 0) (by decide)
  intro i hi
  rw [actPerm10_eq_packBits]
  simp [packBits_testBit, hi]

private theorem actPerm10_inj (f finv : Nat → Nat)
    (hfR : ∀ i < 10, f i < 10)
    (hInv : ∀ i < 10, finv (f i) = i)
    {a b : Nat} (ha : a < 1024) (hb : b < 1024)
    (heq : actPerm10 finv a = actPerm10 finv b) : a = b := by
  apply eq_of_testBits (k := 10) ha hb
  intro i hi
  have hfi := congrArg (fun n => n.testBit (f i)) heq
  rw [actPerm10_eq_packBits, actPerm10_eq_packBits] at hfi
  simp only [packBits_testBit, hfR i hi, ↓reduceIte, hInv i hi] at hfi
  exact hfi

private theorem actPerm10_noW2Mask (finv : Nat → Nat)
    {a b c : Nat} (h : noW2Mask a b c = true) :
    noW2Mask (actPerm10 finv a) (actPerm10 finv b) (actPerm10 finv c) = true := by
  apply noW2Mask_of_testBits (k := 10) (actPerm10_lt finv a) (actPerm10_lt finv b) (actPerm10_lt finv c)
  intro j hj
  rw [actPerm10_eq_packBits, actPerm10_eq_packBits, actPerm10_eq_packBits]
  simp only [packBits_testBit, hj, ↓reduceIte]
  exact testBits_of_noW2Mask h (finv j)

-- Explicit core families (6-bit masks) and pendant families (10-bit masks)

private def fC5 : List Nat := [31, 47, 55, 59, 61, 62]
private def fT1 : List Nat := [7, 14, 19, 25, 28, 37, 41, 42, 50, 52]
private def fT2 : List Nat := [11, 13, 21, 22, 26, 35, 38, 44, 49, 56]
private def fCZ : List Nat := [0]

private def fH0  : List Nat := [63, 111, 116, 142, 187, 189, 215, 221, 231, 243, 250, 291, 318, 335, 343, 350, 365, 377, 378, 407, 411, 429, 437, 438, 459, 473, 476, 486, 490, 492, 497, 543, 567, 605, 606, 619, 622, 627, 633, 657, 679, 683, 694, 700, 715, 717, 726, 730, 741, 748, 760, 783, 795, 814, 821, 825, 828, 840, 851, 853, 869, 870, 882, 903, 909, 922, 924, 937, 938, 946, 963, 966, 980, 993, 1008]
private def fH1  : List Nat := [127, 223, 233, 254, 285, 375, 379, 431, 443, 446, 463, 466, 487, 501, 508, 570, 583, 637, 671, 687, 701, 731, 750, 755, 757, 758, 815, 823, 859, 862, 875, 877, 886, 892, 919, 926, 932, 947, 953, 973, 974, 981, 985, 995, 1002, 1016]
private def fQ46 : List Nat := [91, 239, 253, 254, 319, 375, 381, 415, 431, 440, 453, 478, 491, 499, 502, 557, 631, 638, 671, 699, 702, 719, 727, 738, 757, 761, 790, 827, 847, 861, 871, 875, 890, 892, 925, 935, 942, 947, 949, 974, 979, 985, 986, 1001, 1004, 1012]
private def fP20 : List Nat := [183, 366, 479, 507, 509, 639, 732, 751, 763, 831, 863, 881, 907, 957, 958, 983, 999, 1005, 1014, 1018]
private def fZ0  : List Nat := [0]
private def fS1  : List Nat := [1]

private def h0Reps  : List Nat := [63, 116, 250]
private def h1Reps  : List Nat := [127, 233, 254]
private def p20Reps : List Nat := [183, 479]

private def g1Fwd : Nat → Nat
  | 0 => 9 | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 3 | 5 => 7 | 6 => 2 | 7 => 8 | 8 => 4 | 9 => 6
  | i => i
private def g1Inv : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 6 | 3 => 4 | 4 => 8 | 5 => 3 | 6 => 9 | 7 => 5 | 8 => 7 | 9 => 0
  | i => i
private def g2Fwd : Nat → Nat
  | 0 => 4 | 1 => 5 | 2 => 1 | 3 => 8 | 4 => 7 | 5 => 2 | 6 => 3 | 7 => 0 | 8 => 6 | 9 => 9
  | i => i
private def g2Inv : Nat → Nat
  | 0 => 7 | 1 => 2 | 2 => 5 | 3 => 6 | 4 => 0 | 5 => 1 | 6 => 8 | 7 => 4 | 8 => 3 | 9 => 9
  | i => i
private def tauFwd : Nat → Nat
  | 0 => 0 | 1 => 5 | 2 => 2 | 3 => 6 | 4 => 7 | 5 => 1 | 6 => 3 | 7 => 4 | 8 => 8 | 9 => 9
  | i => i
private def tauInv : Nat → Nat
  | 0 => 0 | 1 => 5 | 2 => 2 | 3 => 6 | 4 => 7 | 5 => 1 | 6 => 3 | 7 => 4 | 8 => 8 | 9 => 9
  | i => i

private inductive A5Gen where | g1 | g1i | g2 | g2i
deriving DecidableEq

private def actG1  (m : Nat) : Nat := actPerm10 g1Inv m
private def actG1i (m : Nat) : Nat := actPerm10 g1Fwd m
private def actG2  (m : Nat) : Nat := actPerm10 g2Inv m
private def actG2i (m : Nat) : Nat := actPerm10 g2Fwd m
private def actTau (m : Nat) : Nat := actPerm10 tauInv m

private def applyWord : List A5Gen → Nat → Nat
  | [], m => m
  | .g1  :: ws, m => applyWord ws (actG1 m)
  | .g1i :: ws, m => applyWord ws (actG1i m)
  | .g2  :: ws, m => applyWord ws (actG2 m)
  | .g2i :: ws, m => applyWord ws (actG2i m)

private theorem lt10_cases {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) :
    ∀ i < 10, P i := by
  intro i hi
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
  | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | 9 => exact h9
  | _ + 10 => omega

private theorem g1_bij :
    (∀ i < 10, g1Fwd i < 10) ∧ (∀ i < 10, g1Inv (g1Fwd i) = i) ∧
    (∀ i < 10, g1Inv i < 10) ∧ (∀ i < 10, g1Fwd (g1Inv i) = i) :=
  ⟨lt10_cases (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide),
   lt10_cases (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide),
   lt10_cases (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide),
   lt10_cases (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private theorem g2_bij :
    (∀ i < 10, g2Fwd i < 10) ∧ (∀ i < 10, g2Inv (g2Fwd i) = i) ∧
    (∀ i < 10, g2Inv i < 10) ∧ (∀ i < 10, g2Fwd (g2Inv i) = i) :=
  ⟨lt10_cases (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide),
   lt10_cases (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide),
   lt10_cases (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide),
   lt10_cases (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private theorem tau_bij : (∀ i < 10, tauFwd i < 10) ∧ (∀ i < 10, tauInv (tauFwd i) = i) :=
  ⟨lt10_cases (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide),
   lt10_cases (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)⟩

-- Basic structural bounds & invariance checked by Lean's kernel

private theorem core_lt64 :
    fC5.all (· < 64) = true ∧ fT1.all (· < 64) = true ∧
    fT2.all (· < 64) = true ∧ fCZ.all (· < 64) = true := by
  decide

private theorem pend_lt1024 :
    fH0.all (· < 1024) = true ∧ fH1.all (· < 1024) = true ∧
    fQ46.all (· < 1024) = true ∧ fP20.all (· < 1024) = true ∧
    fZ0.all (· < 1024) = true ∧ fS1.all (· < 1024) = true := by
  decide

private theorem mem_lt64 {xs : List Nat} (h : xs.all (· < 64) = true) {x : Nat} (hx : x ∈ xs) :
    x < 64 := by
  have := (List.all_eq_true.mp h) x hx
  simpa using this

private theorem mem_lt1024 {xs : List Nat} (h : xs.all (· < 1024) = true) {x : Nat} (hx : x ∈ xs) :
    x < 1024 := by
  have := (List.all_eq_true.mp h) x hx
  simpa using this

private theorem h0_lt1024 {x : Nat} (hx : x ∈ fH0) : x < 1024 := mem_lt1024 pend_lt1024.1 hx
private theorem h1_lt1024 {x : Nat} (hx : x ∈ fH1) : x < 1024 := mem_lt1024 pend_lt1024.2.1 hx
private theorem q46_lt1024 {x : Nat} (hx : x ∈ fQ46) : x < 1024 := mem_lt1024 pend_lt1024.2.2.1 hx
private theorem p20_lt1024 {x : Nat} (hx : x ∈ fP20) : x < 1024 := mem_lt1024 pend_lt1024.2.2.2.1 hx

private theorem g1_preserves :
    fH0.all (fun m => fH0.contains (actG1 m)) = true ∧
    fH1.all (fun m => fH1.contains (actG1 m)) = true ∧
    fQ46.all (fun m => fQ46.contains (actG1 m)) = true ∧
    fP20.all (fun m => fP20.contains (actG1 m)) = true := by
  decide

private theorem g2_preserves :
    fH0.all (fun m => fH0.contains (actG2 m)) = true ∧
    fH1.all (fun m => fH1.contains (actG2 m)) = true ∧
    fQ46.all (fun m => fQ46.contains (actG2 m)) = true ∧
    fP20.all (fun m => fP20.contains (actG2 m)) = true := by
  decide

private theorem g1i_preserves :
    fH0.all (fun m => fH0.contains (actG1i m)) = true ∧
    fH1.all (fun m => fH1.contains (actG1i m)) = true ∧
    fQ46.all (fun m => fQ46.contains (actG1i m)) = true ∧
    fP20.all (fun m => fP20.contains (actG1i m)) = true := by
  decide

private theorem g2i_preserves :
    fH0.all (fun m => fH0.contains (actG2i m)) = true ∧
    fH1.all (fun m => fH1.contains (actG2i m)) = true ∧
    fQ46.all (fun m => fQ46.contains (actG2i m)) = true ∧
    fP20.all (fun m => fP20.contains (actG2i m)) = true := by
  decide

private theorem tau_maps :
    fH0.all (fun m => fH0.contains (actTau m)) = true ∧
    fP20.all (fun m => fP20.contains (actTau m)) = true ∧
    fQ46.all (fun m => fH1.contains (actTau m)) = true ∧
    fH1.all (fun m => fQ46.contains (actTau m)) = true ∧
    actTau 1 = 1 := by
  decide

private theorem mem_of_all_contains {xs ys : List Nat} {f : Nat → Nat}
    (h : xs.all (fun m => ys.contains (f m)) = true) {x : Nat} (hx : x ∈ xs) : f x ∈ ys :=
  List.contains_iff_mem.mp ((List.all_eq_true.mp h) x hx)

private theorem actG1_H0 {x : Nat} (hx : x ∈ fH0) : actG1 x ∈ fH0 := mem_of_all_contains g1_preserves.1 hx
private theorem actG1_H1 {x : Nat} (hx : x ∈ fH1) : actG1 x ∈ fH1 := mem_of_all_contains g1_preserves.2.1 hx
private theorem actG1_Q46 {x : Nat} (hx : x ∈ fQ46) : actG1 x ∈ fQ46 := mem_of_all_contains g1_preserves.2.2.1 hx
private theorem actG1_P20 {x : Nat} (hx : x ∈ fP20) : actG1 x ∈ fP20 := mem_of_all_contains g1_preserves.2.2.2 hx

private theorem actG2_H0 {x : Nat} (hx : x ∈ fH0) : actG2 x ∈ fH0 := mem_of_all_contains g2_preserves.1 hx
private theorem actG2_H1 {x : Nat} (hx : x ∈ fH1) : actG2 x ∈ fH1 := mem_of_all_contains g2_preserves.2.1 hx
private theorem actG2_Q46 {x : Nat} (hx : x ∈ fQ46) : actG2 x ∈ fQ46 := mem_of_all_contains g2_preserves.2.2.1 hx
private theorem actG2_P20 {x : Nat} (hx : x ∈ fP20) : actG2 x ∈ fP20 := mem_of_all_contains g2_preserves.2.2.2 hx

private theorem actG1i_H0 {x : Nat} (hx : x ∈ fH0) : actG1i x ∈ fH0 := mem_of_all_contains g1i_preserves.1 hx
private theorem actG1i_H1 {x : Nat} (hx : x ∈ fH1) : actG1i x ∈ fH1 := mem_of_all_contains g1i_preserves.2.1 hx
private theorem actG1i_Q46 {x : Nat} (hx : x ∈ fQ46) : actG1i x ∈ fQ46 := mem_of_all_contains g1i_preserves.2.2.1 hx
private theorem actG1i_P20 {x : Nat} (hx : x ∈ fP20) : actG1i x ∈ fP20 := mem_of_all_contains g1i_preserves.2.2.2 hx

private theorem actG2i_H0 {x : Nat} (hx : x ∈ fH0) : actG2i x ∈ fH0 := mem_of_all_contains g2i_preserves.1 hx
private theorem actG2i_H1 {x : Nat} (hx : x ∈ fH1) : actG2i x ∈ fH1 := mem_of_all_contains g2i_preserves.2.1 hx
private theorem actG2i_Q46 {x : Nat} (hx : x ∈ fQ46) : actG2i x ∈ fQ46 := mem_of_all_contains g2i_preserves.2.2.1 hx
private theorem actG2i_P20 {x : Nat} (hx : x ∈ fP20) : actG2i x ∈ fP20 := mem_of_all_contains g2i_preserves.2.2.2 hx

private theorem actTau_H0 {x : Nat} (hx : x ∈ fH0) : actTau x ∈ fH0 := mem_of_all_contains tau_maps.1 hx
private theorem actTau_P20 {x : Nat} (hx : x ∈ fP20) : actTau x ∈ fP20 := mem_of_all_contains tau_maps.2.1 hx
private theorem actTau_Q46_to_H1 {x : Nat} (hx : x ∈ fQ46) : actTau x ∈ fH1 := mem_of_all_contains tau_maps.2.2.1 hx
private theorem actTau_one : actTau 1 = 1 := tau_maps.2.2.2.2

private theorem applyWord_H0 : ∀ w x, x ∈ fH0 → applyWord w x ∈ fH0
  | [], _, hx => hx
  | .g1  :: ws, x, hx => applyWord_H0 ws (actG1 x) (actG1_H0 hx)
  | .g1i :: ws, x, hx => applyWord_H0 ws (actG1i x) (actG1i_H0 hx)
  | .g2  :: ws, x, hx => applyWord_H0 ws (actG2 x) (actG2_H0 hx)
  | .g2i :: ws, x, hx => applyWord_H0 ws (actG2i x) (actG2i_H0 hx)

private theorem applyWord_H1 : ∀ w x, x ∈ fH1 → applyWord w x ∈ fH1
  | [], _, hx => hx
  | .g1  :: ws, x, hx => applyWord_H1 ws (actG1 x) (actG1_H1 hx)
  | .g1i :: ws, x, hx => applyWord_H1 ws (actG1i x) (actG1i_H1 hx)
  | .g2  :: ws, x, hx => applyWord_H1 ws (actG2 x) (actG2_H1 hx)
  | .g2i :: ws, x, hx => applyWord_H1 ws (actG2i x) (actG2i_H1 hx)

private theorem applyWord_Q46 : ∀ w x, x ∈ fQ46 → applyWord w x ∈ fQ46
  | [], _, hx => hx
  | .g1  :: ws, x, hx => applyWord_Q46 ws (actG1 x) (actG1_Q46 hx)
  | .g1i :: ws, x, hx => applyWord_Q46 ws (actG1i x) (actG1i_Q46 hx)
  | .g2  :: ws, x, hx => applyWord_Q46 ws (actG2 x) (actG2_Q46 hx)
  | .g2i :: ws, x, hx => applyWord_Q46 ws (actG2i x) (actG2i_Q46 hx)

private theorem applyWord_P20 : ∀ w x, x ∈ fP20 → applyWord w x ∈ fP20
  | [], _, hx => hx
  | .g1  :: ws, x, hx => applyWord_P20 ws (actG1 x) (actG1_P20 hx)
  | .g1i :: ws, x, hx => applyWord_P20 ws (actG1i x) (actG1i_P20 hx)
  | .g2  :: ws, x, hx => applyWord_P20 ws (actG2 x) (actG2_P20 hx)
  | .g2i :: ws, x, hx => applyWord_P20 ws (actG2i x) (actG2i_P20 hx)

private theorem applyWord_zero : ∀ w, applyWord w 0 = 0
  | [] => rfl
  | .g1  :: ws => by simp only [applyWord, actG1, actPerm10_zero]; exact applyWord_zero ws
  | .g1i :: ws => by simp only [applyWord, actG1i, actPerm10_zero]; exact applyWord_zero ws
  | .g2  :: ws => by simp only [applyWord, actG2, actPerm10_zero]; exact applyWord_zero ws
  | .g2i :: ws => by simp only [applyWord, actG2i, actPerm10_zero]; exact applyWord_zero ws

private theorem applyWord_noW2 : ∀ w {a b c : Nat}, noW2Mask a b c = true →
    noW2Mask (applyWord w a) (applyWord w b) (applyWord w c) = true
  | [], _, _, _, h => h
  | .g1  :: ws, _, _, _, h => applyWord_noW2 ws (actPerm10_noW2Mask g1Inv h)
  | .g1i :: ws, _, _, _, h => applyWord_noW2 ws (actPerm10_noW2Mask g1Fwd h)
  | .g2  :: ws, _, _, _, h => applyWord_noW2 ws (actPerm10_noW2Mask g2Inv h)
  | .g2i :: ws, _, _, _, h => applyWord_noW2 ws (actPerm10_noW2Mask g2Fwd h)

private theorem applyWord_inj : ∀ w {a b : Nat}, a < 1024 → b < 1024 →
    applyWord w a = applyWord w b → a = b
  | [], _, _, _, _, h => h
  | .g1 :: ws, a, b, ha, hb, h =>
    actPerm10_inj g1Fwd g1Inv g1_bij.1 g1_bij.2.1 ha hb
      (applyWord_inj ws (actPerm10_lt g1Inv a) (actPerm10_lt g1Inv b) h)
  | .g1i :: ws, a, b, ha, hb, h =>
    actPerm10_inj g1Inv g1Fwd g1_bij.2.2.1 g1_bij.2.2.2 ha hb
      (applyWord_inj ws (actPerm10_lt g1Fwd a) (actPerm10_lt g1Fwd b) h)
  | .g2 :: ws, a, b, ha, hb, h =>
    actPerm10_inj g2Fwd g2Inv g2_bij.1 g2_bij.2.1 ha hb
      (applyWord_inj ws (actPerm10_lt g2Inv a) (actPerm10_lt g2Inv b) h)
  | .g2i :: ws, a, b, ha, hb, h =>
    actPerm10_inj g2Inv g2Fwd g2_bij.2.2.1 g2_bij.2.2.2 ha hb
      (applyWord_inj ws (actPerm10_lt g2Fwd a) (actPerm10_lt g2Fwd b) h)

-- Explicit A_5 orbit-representative word tables (split cleanly so recursion stays shallow)

private def h0WordTable1 : List (Nat × List A5Gen) := [
  (63, []),
  (111, [.g1, .g2i, .g1i, .g2, .g1]),
  (116, []),
  (142, [.g1i]),
  (187, [.g2, .g1i, .g2i, .g1]),
  (189, [.g1i, .g2, .g1, .g2i]),
  (215, [.g1i, .g2, .g1, .g2]),
  (221, [.g2, .g1i, .g2i]),
  (231, [.g2]),
  (243, [.g1i, .g2i, .g1, .g2]),
  (250, []),
  (291, [.g2]),
  (318, [.g1, .g2, .g1i, .g2i, .g1]),
  (335, [.g1i, .g2, .g1i]),
  (343, [.g2]),
  (350, [.g1]),
  (365, [.g2, .g1]),
  (377, [.g1, .g1, .g2i, .g1]),
  (378, [.g2, .g1, .g2i]),
  (407, [.g2, .g1i, .g2i, .g1, .g2]),
  (411, [.g1i, .g2i]),
  (429, [.g1i]),
  (437, [.g1i, .g2i, .g1]),
  (438, [.g2i]),
  (459, [.g1, .g2i, .g1i])
]
private def h0WordTable2 : List (Nat × List A5Gen) := [
  (473, [.g1, .g1]),
  (476, [.g2, .g1, .g2i, .g1i]),
  (486, [.g1, .g2, .g1i, .g2i, .g1, .g2]),
  (490, [.g2i, .g1]),
  (492, [.g1, .g2i]),
  (497, [.g2i, .g1i, .g2i]),
  (543, [.g1i, .g2]),
  (567, [.g1, .g2i, .g1, .g1]),
  (605, [.g1, .g1, .g2]),
  (606, [.g2i, .g1, .g2, .g1i]),
  (619, [.g2, .g1]),
  (622, [.g1, .g2]),
  (627, [.g2i, .g1i, .g2]),
  (633, [.g2, .g1, .g2, .g1, .g2i]),
  (657, [.g1, .g1]),
  (679, [.g2i, .g1i, .g2, .g1]),
  (683, [.g1i]),
  (694, [.g1i, .g2, .g1]),
  (700, [.g1, .g2i, .g1]),
  (715, [.g2i, .g1, .g1]),
  (717, [.g1, .g2, .g1, .g2]),
  (726, [.g2, .g1i]),
  (730, [.g1, .g2, .g1]),
  (741, [.g1, .g1, .g2]),
  (748, [.g2, .g1, .g2i, .g1i, .g2])
]
private def h0WordTable3 : List (Nat × List A5Gen) := [
  (760, [.g1, .g1, .g2i]),
  (783, [.g1, .g2i, .g1i, .g2]),
  (795, [.g2i, .g1, .g2, .g1, .g2]),
  (814, [.g2i, .g1, .g2]),
  (821, [.g2i, .g1i]),
  (825, [.g1i, .g1i, .g2i]),
  (828, [.g1]),
  (840, [.g1]),
  (851, [.g1i, .g1i, .g2]),
  (853, [.g2, .g1, .g2, .g1]),
  (869, [.g1, .g2, .g1i]),
  (870, [.g2, .g1, .g2]),
  (882, [.g1, .g2, .g1i, .g2i]),
  (903, [.g1i, .g2]),
  (909, [.g2, .g1i, .g1i, .g2]),
  (922, [.g2, .g1i, .g1i]),
  (924, [.g1, .g2, .g1, .g2i]),
  (937, [.g2i, .g1, .g2, .g1]),
  (938, [.g1, .g2i, .g1i, .g2i]),
  (946, [.g1i, .g1i]),
  (963, [.g1, .g2, .g1, .g2, .g1]),
  (966, [.g1, .g2]),
  (980, [.g1, .g1]),
  (993, [.g1i, .g1i]),
  (1008, [.g1, .g2, .g1, .g2i, .g1i])
]
private def h1WordTable1 : List (Nat × List A5Gen) := [
  (127, []),
  (223, [.g2, .g1i, .g2i]),
  (233, []),
  (254, []),
  (285, [.g2i]),
  (375, [.g2]),
  (379, [.g2, .g1, .g2i]),
  (431, [.g1i]),
  (443, [.g1i, .g2i]),
  (446, [.g2i]),
  (463, [.g1, .g2i, .g1i]),
  (466, [.g2]),
  (487, [.g2]),
  (501, [.g1i, .g2i, .g1]),
  (508, [.g1, .g2i]),
  (570, [.g1]),
  (583, [.g2, .g1]),
  (637, [.g1, .g1, .g2]),
  (671, [.g1i, .g2]),
  (687, [.g1i]),
  (701, [.g1, .g2i, .g1]),
  (731, [.g1, .g2, .g1]),
  (750, [.g1, .g2])
]
private def h1WordTable2 : List (Nat × List A5Gen) := [
  (755, [.g2i, .g1i, .g2]),
  (757, [.g1, .g1, .g2]),
  (758, [.g2, .g1i]),
  (815, [.g2i, .g1, .g2]),
  (823, [.g2i, .g1i]),
  (859, [.g1i, .g1i, .g2]),
  (862, [.g1]),
  (875, [.g2, .g1]),
  (877, [.g2, .g1]),
  (886, [.g2, .g1, .g2]),
  (892, [.g1]),
  (919, [.g1i, .g2]),
  (926, [.g2, .g1i, .g1i]),
  (932, [.g1i]),
  (947, [.g1i, .g1i]),
  (953, [.g1i, .g1i, .g2i]),
  (973, [.g1, .g2, .g1, .g2]),
  (974, [.g1, .g2]),
  (981, [.g1, .g1]),
  (985, [.g1, .g1]),
  (995, [.g1i, .g1i]),
  (1002, [.g2i, .g1]),
  (1016, [.g1, .g1, .g2i])
]
private def p20WordTable : List (Nat × List A5Gen) := [
  (183, []),
  (366, [.g1]),
  (479, []),
  (507, [.g2i]),
  (509, [.g2]),
  (639, [.g1, .g2, .g1i]),
  (732, [.g1, .g1]),
  (751, [.g2, .g1i]),
  (763, [.g1i, .g1i]),
  (831, [.g1i]),
  (863, [.g2, .g1, .g2]),
  (881, [.g1i, .g1i]),
  (907, [.g1i]),
  (957, [.g1i, .g2i]),
  (958, [.g1, .g2i]),
  (983, [.g2, .g1i, .g1i]),
  (999, [.g1i, .g2, .g1i]),
  (1005, [.g1, .g1]),
  (1014, [.g1]),
  (1018, [.g1, .g2])
]

private theorem h0WT_fst :
    (h0WordTable1 ++ h0WordTable2 ++ h0WordTable3).map Prod.fst = fH0 := by decide
private theorem h0WT1_ok : h0WordTable1.all (fun p => h0Reps.contains (applyWord p.2 p.1)) = true := by decide
private theorem h0WT2_ok : h0WordTable2.all (fun p => h0Reps.contains (applyWord p.2 p.1)) = true := by decide
private theorem h0WT3_ok : h0WordTable3.all (fun p => h0Reps.contains (applyWord p.2 p.1)) = true := by decide

private theorem h1WT_fst :
    (h1WordTable1 ++ h1WordTable2).map Prod.fst = fH1 := by decide
private theorem h1WT1_ok : h1WordTable1.all (fun p => h1Reps.contains (applyWord p.2 p.1)) = true := by decide
private theorem h1WT2_ok : h1WordTable2.all (fun p => h1Reps.contains (applyWord p.2 p.1)) = true := by decide

private theorem p20WT_fst : p20WordTable.map Prod.fst = fP20 := by decide
private theorem p20WT_ok : p20WordTable.all (fun p => p20Reps.contains (applyWord p.2 p.1)) = true := by decide

private theorem exists_word_of_table {tbl : List (Nat × List A5Gen)} {fam reps : List Nat}
    (heq : tbl.map Prod.fst = fam)
    (hall : tbl.all (fun p => reps.contains (applyWord p.2 p.1)) = true)
    {x : Nat} (hx : x ∈ fam) : ∃ w : List A5Gen, applyWord w x ∈ reps := by
  rw [← heq, List.mem_map] at hx
  rcases hx with ⟨⟨y, w⟩, hp, rfl⟩
  exact ⟨w, List.contains_iff_mem.mp ((List.all_eq_true.mp hall) (y, w) hp)⟩

private theorem h0_to_rep {x : Nat} (hx : x ∈ fH0) : ∃ w, applyWord w x ∈ h0Reps := by
  have hall : (h0WordTable1 ++ h0WordTable2 ++ h0WordTable3).all (fun p => h0Reps.contains (applyWord p.2 p.1)) = true := by
    rw [List.all_append, List.all_append, h0WT1_ok, h0WT2_ok, h0WT3_ok]; rfl
  exact exists_word_of_table h0WT_fst hall hx

private theorem h1_to_rep {x : Nat} (hx : x ∈ fH1) : ∃ w, applyWord w x ∈ h1Reps := by
  have hall : (h1WordTable1 ++ h1WordTable2).all (fun p => h1Reps.contains (applyWord p.2 p.1)) = true := by
    rw [List.all_append, h1WT1_ok, h1WT2_ok]; rfl
  exact exists_word_of_table h1WT_fst hall hx

private theorem p20_to_rep {x : Nat} (hx : x ∈ fP20) : ∃ w, applyWord w x ∈ p20Reps :=
  exists_word_of_table p20WT_fst p20WT_ok hx

-- ============================================================================
-- SECTION 3: KERNEL-CERTIFIED CORE & PENDANT 3-SUNFLOWER COMPATIBILITY LEMMAS
-- ============================================================================

private def loopCAllEq (a b ab u : Nat) : List Nat → Bool
  | [] => true
  | c :: cs => (if (c &&& u) == ab then (a == b && b == c) else true) && loopCAllEq a b ab u cs

private def loopBAllEq (a : Nat) : List Nat → Bool
  | [] => true
  | b :: bs => loopCAllEq a b (a &&& b) (a ||| b) (b :: bs) && loopBAllEq a bs

private def checkAllEqSym (reps fam : List Nat) : Bool :=
  reps.all (fun a => loopBAllEq a fam)

private def loopCNone (ab u : Nat) : List Nat → Bool
  | [] => true
  | c :: cs => ((c &&& u) != ab) && loopCNone ab u cs

private def loopBNone (a : Nat) : List Nat → Bool
  | [] => true
  | b :: bs => loopCNone (a &&& b) (a ||| b) (b :: bs) && loopBNone a bs

private def checkNoneSym (reps fam : List Nat) : Bool :=
  reps.all (fun a => loopBNone a fam)

private def checkNone3 (F1 F2 F3 : List Nat) : Bool :=
  F1.all (fun a => F2.all (fun b =>
    let ab := a &&& b
    let u := a ||| b
    F3.all (fun c => (c &&& u) != ab)))

private def checkAllEq3 (F : List Nat) : Bool :=
  F.all (fun a => F.all (fun b =>
    let ab := a &&& b
    let u := a ||| b
    F.all (fun c => if (c &&& u) == ab then (a == b && b == c) else true)))

-- Bridge lemmas from boolean checkers to Prop

private theorem checkAllEq3_sound {F : List Nat} (h : checkAllEq3 F = true)
    {a b c : Nat} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hnw : noW2Mask a b c = true) :
    a = b ∧ b = c := by
  unfold checkAllEq3 at h
  have h1 := (List.all_eq_true.mp h) a ha
  have h2 := (List.all_eq_true.mp h1) b hb
  have h3 := (List.all_eq_true.mp h2) c hc
  unfold noW2Mask at hnw
  rw [hnw] at h3
  simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h3
  exact h3

private theorem checkNone3_sound {F1 F2 F3 : List Nat} (h : checkNone3 F1 F2 F3 = true)
    {a b c : Nat} (ha : a ∈ F1) (hb : b ∈ F2) (hc : c ∈ F3) (hnw : noW2Mask a b c = true) :
    False := by
  unfold checkNone3 at h
  have h1 := (List.all_eq_true.mp h) a ha
  have h2 := (List.all_eq_true.mp h1) b hb
  have h3 := (List.all_eq_true.mp h2) c hc
  unfold noW2Mask at hnw
  simp [bne, hnw] at h3

private theorem loopCAllEq_sound {a b : Nat} {xs : List Nat}
    (h : loopCAllEq a b (a &&& b) (a ||| b) xs = true)
    {c : Nat} (hc : c ∈ xs) (hnw : noW2Mask a b c = true) : a = b ∧ b = c := by
  induction xs with
  | nil => cases hc
  | cons y ys ih =>
    simp only [loopCAllEq, Bool.and_eq_true] at h
    cases hc with
    | head =>
      have h1 := h.1
      unfold noW2Mask at hnw
      rw [hnw] at h1
      simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h1
      exact h1
    | tail _ hmem => exact ih h.2 hmem

private theorem loopBAllEq_sound {a : Nat} {xs : List Nat}
    (h : loopBAllEq a xs = true)
    {x y : Nat} (hx : x ∈ xs) (hy : y ∈ xs) (hxy : noW2Mask a x y = true) :
    a = x ∧ x = y := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    simp only [loopBAllEq, Bool.and_eq_true] at h
    cases hx with
    | head => exact loopCAllEq_sound h.1 hy hxy
    | tail _ hxz =>
      cases hy with
      | head =>
        have ⟨h1, h2⟩ := loopCAllEq_sound h.1 (List.mem_cons_of_mem _ hxz) (noW2Mask_symm23 hxy)
        exact ⟨h1.trans h2, h2.symm⟩
      | tail _ hyz => exact ih h.2 hxz hyz

private theorem checkAllEqSym_sound {reps fam : List Nat} (h : checkAllEqSym reps fam = true)
    {a b c : Nat} (ha : a ∈ reps) (hb : b ∈ fam) (hc : c ∈ fam) (hnw : noW2Mask a b c = true) :
    a = b ∧ b = c :=
  loopBAllEq_sound ((List.all_eq_true.mp h) a ha) hb hc hnw

private theorem loopCNone_sound {a b : Nat} {xs : List Nat}
    (h : loopCNone (a &&& b) (a ||| b) xs = true)
    {c : Nat} (hc : c ∈ xs) (hnw : noW2Mask a b c = true) : False := by
  induction xs with
  | nil => cases hc
  | cons y ys ih =>
    simp only [loopCNone, Bool.and_eq_true] at h
    cases hc with
    | head =>
      have h1 := h.1
      unfold noW2Mask at hnw
      simp [bne, hnw] at h1
    | tail _ hmem => exact ih h.2 hmem

private theorem loopBNone_sound {a : Nat} {xs : List Nat}
    (h : loopBNone a xs = true)
    {x y : Nat} (hx : x ∈ xs) (hy : y ∈ xs) (hxy : noW2Mask a x y = true) : False := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    simp only [loopBNone, Bool.and_eq_true] at h
    cases hx with
    | head => exact loopCNone_sound h.1 hy hxy
    | tail _ hxz =>
      cases hy with
      | head => exact loopCNone_sound h.1 (List.mem_cons_of_mem _ hxz) (noW2Mask_symm23 hxy)
      | tail _ hyz => exact ih h.2 hxz hyz

private theorem checkNoneSym_sound {reps fam : List Nat} (h : checkNoneSym reps fam = true)
    {a b c : Nat} (ha : a ∈ reps) (hb : b ∈ fam) (hc : c ∈ fam) (hnw : noW2Mask a b c = true) :
    False :=
  loopBNone_sound ((List.all_eq_true.mp h) a ha) hb hc hnw

-- Core 6-bit lemmas (all tiny, instant decide!)

private theorem core_allEq_checks :
    checkAllEq3 fC5 = true ∧ checkAllEq3 fT1 = true ∧
    checkAllEq3 fT2 = true ∧ checkAllEq3 fCZ = true := by
  decide

private theorem core_none_checks :
    checkNone3 fC5 fC5 fCZ = true ∧ checkNone3 fC5 fC5 fT1 = true ∧
    checkNone3 fC5 fC5 fT2 = true ∧ checkNone3 fC5 fCZ fT1 = true ∧
    checkNone3 fC5 fCZ fT2 = true ∧ checkNone3 fC5 fT1 fT2 = true ∧
    checkNone3 fCZ fT1 fT1 = true ∧ checkNone3 fCZ fT2 fT2 = true := by
  decide

-- Pendant 10-bit checks (reduced via A_5 orbit reps & S_5 involution tau!)

private theorem pend_h0_h0_h0_check : checkAllEqSym h0Reps fH0 = true := by decide
private theorem pend_h1_h1_h1_check : checkAllEqSym h1Reps fH1 = true := by decide
private theorem pend_h0_h1_h1_check : checkNoneSym h0Reps fH1 = true := by decide
private theorem pend_p20_p20_p20_check : checkAllEqSym p20Reps fP20 = true := by decide
private theorem pend_p20_p20_h0_check : checkNone3 p20Reps fP20 fH0 = true := by decide
private theorem pend_p20_p20_h1_check : checkNone3 p20Reps fP20 fH1 = true := by decide
private theorem pend_p20_h1_q46_check : checkNone3 p20Reps fH1 fQ46 = true := by decide

private theorem pend_z0_checks :
    checkNone3 h0Reps fH0 fZ0 = true ∧
    checkNone3 h0Reps fH1 fZ0 = true ∧
    checkNone3 h1Reps fH1 fZ0 = true ∧
    checkNone3 p20Reps fH1 fZ0 = true ∧
    checkNone3 p20Reps fP20 fZ0 = true := by
  decide

private theorem pend_s1_checks :
    checkNone3 fH0 fH1 fS1 = true ∧
    checkNone3 fH0 fP20 fS1 = true ∧
    checkNone3 fH1 fH1 fS1 = true ∧
    checkNone3 fH1 fP20 fS1 = true ∧
    checkNone3 fH1 fQ46 fS1 = true ∧
    checkNone3 fP20 fP20 fS1 = true := by
  decide

-- Lift the A_5-reduced and tau-transported pendant checks to ALL elements

private theorem pend_H0_H0_H0 {a b c : Nat} (ha : a ∈ fH0) (hb : b ∈ fH0) (hc : c ∈ fH0)
    (h : noW2Mask a b c = true) : a = b ∧ b = c := by
  rcases h0_to_rep ha with ⟨w, hw⟩
  have ⟨e1, e2⟩ := checkAllEqSym_sound pend_h0_h0_h0_check hw (applyWord_H0 w b hb) (applyWord_H0 w c hc) (applyWord_noW2 w h)
  exact ⟨applyWord_inj w (h0_lt1024 ha) (h0_lt1024 hb) e1,
         applyWord_inj w (h0_lt1024 hb) (h0_lt1024 hc) e2⟩

private theorem pend_H1_H1_H1 {a b c : Nat} (ha : a ∈ fH1) (hb : b ∈ fH1) (hc : c ∈ fH1)
    (h : noW2Mask a b c = true) : a = b ∧ b = c := by
  rcases h1_to_rep ha with ⟨w, hw⟩
  have ⟨e1, e2⟩ := checkAllEqSym_sound pend_h1_h1_h1_check hw (applyWord_H1 w b hb) (applyWord_H1 w c hc) (applyWord_noW2 w h)
  exact ⟨applyWord_inj w (h1_lt1024 ha) (h1_lt1024 hb) e1,
         applyWord_inj w (h1_lt1024 hb) (h1_lt1024 hc) e2⟩

private theorem pend_Q46_Q46_Q46 {a b c : Nat} (ha : a ∈ fQ46) (hb : b ∈ fQ46) (hc : c ∈ fQ46)
    (h : noW2Mask a b c = true) : a = b ∧ b = c := by
  have ⟨e1, e2⟩ := pend_H1_H1_H1 (actTau_Q46_to_H1 ha) (actTau_Q46_to_H1 hb) (actTau_Q46_to_H1 hc) (actPerm10_noW2Mask tauInv h)
  exact ⟨actPerm10_inj tauFwd tauInv tau_bij.1 tau_bij.2 (q46_lt1024 ha) (q46_lt1024 hb) e1,
         actPerm10_inj tauFwd tauInv tau_bij.1 tau_bij.2 (q46_lt1024 hb) (q46_lt1024 hc) e2⟩

private theorem pend_P20_P20_P20 {a b c : Nat} (ha : a ∈ fP20) (hb : b ∈ fP20) (hc : c ∈ fP20)
    (h : noW2Mask a b c = true) : a = b ∧ b = c := by
  rcases p20_to_rep ha with ⟨w, hw⟩
  have ⟨e1, e2⟩ := checkAllEqSym_sound pend_p20_p20_p20_check hw (applyWord_P20 w b hb) (applyWord_P20 w c hc) (applyWord_noW2 w h)
  exact ⟨applyWord_inj w (p20_lt1024 ha) (p20_lt1024 hb) e1,
         applyWord_inj w (p20_lt1024 hb) (p20_lt1024 hc) e2⟩

private theorem pend_H0_H1_H1 {a b c : Nat} (ha : a ∈ fH0) (hb : b ∈ fH1) (hc : c ∈ fH1)
    (h : noW2Mask a b c = true) : False := by
  rcases h0_to_rep ha with ⟨w, hw⟩
  exact checkNoneSym_sound pend_h0_h1_h1_check hw (applyWord_H1 w b hb) (applyWord_H1 w c hc) (applyWord_noW2 w h)

private theorem pend_H0_Q46_Q46 {a b c : Nat} (ha : a ∈ fH0) (hb : b ∈ fQ46) (hc : c ∈ fQ46)
    (h : noW2Mask a b c = true) : False :=
  pend_H0_H1_H1 (actTau_H0 ha) (actTau_Q46_to_H1 hb) (actTau_Q46_to_H1 hc) (actPerm10_noW2Mask tauInv h)

private theorem pend_P20_P20_H0 {a b c : Nat} (ha : a ∈ fP20) (hb : b ∈ fP20) (hc : c ∈ fH0)
    (h : noW2Mask a b c = true) : False := by
  rcases p20_to_rep ha with ⟨w, hw⟩
  exact checkNone3_sound pend_p20_p20_h0_check hw (applyWord_P20 w b hb) (applyWord_H0 w c hc) (applyWord_noW2 w h)

private theorem pend_P20_P20_H1 {a b c : Nat} (ha : a ∈ fP20) (hb : b ∈ fP20) (hc : c ∈ fH1)
    (h : noW2Mask a b c = true) : False := by
  rcases p20_to_rep ha with ⟨w, hw⟩
  exact checkNone3_sound pend_p20_p20_h1_check hw (applyWord_P20 w b hb) (applyWord_H1 w c hc) (applyWord_noW2 w h)

private theorem pend_P20_P20_Q46 {a b c : Nat} (ha : a ∈ fP20) (hb : b ∈ fP20) (hc : c ∈ fQ46)
    (h : noW2Mask a b c = true) : False :=
  pend_P20_P20_H1 (actTau_P20 ha) (actTau_P20 hb) (actTau_Q46_to_H1 hc) (actPerm10_noW2Mask tauInv h)

private theorem pend_P20_H1_Q46 {a b c : Nat} (ha : a ∈ fP20) (hb : b ∈ fH1) (hc : c ∈ fQ46)
    (h : noW2Mask a b c = true) : False := by
  rcases p20_to_rep ha with ⟨w, hw⟩
  exact checkNone3_sound pend_p20_h1_q46_check hw (applyWord_H1 w b hb) (applyWord_Q46 w c hc) (applyWord_noW2 w h)

private theorem pend_H0_H0_Z0 {a b c : Nat} (ha : a ∈ fH0) (hb : b ∈ fH0) (hc : c ∈ fZ0)
    (h : noW2Mask a b c = true) : False := by
  have hc0 : c = 0 := by simpa [fZ0] using hc
  subst hc0
  rcases h0_to_rep ha with ⟨w, hw⟩
  have hz : applyWord w 0 ∈ fZ0 := by rw [applyWord_zero]; simp [fZ0]
  exact checkNone3_sound pend_z0_checks.1 hw (applyWord_H0 w b hb) hz (applyWord_noW2 w h)

private theorem pend_H0_H1_Z0 {a b c : Nat} (ha : a ∈ fH0) (hb : b ∈ fH1) (hc : c ∈ fZ0)
    (h : noW2Mask a b c = true) : False := by
  have hc0 : c = 0 := by simpa [fZ0] using hc
  subst hc0
  rcases h0_to_rep ha with ⟨w, hw⟩
  have hz : applyWord w 0 ∈ fZ0 := by rw [applyWord_zero]; simp [fZ0]
  exact checkNone3_sound pend_z0_checks.2.1 hw (applyWord_H1 w b hb) hz (applyWord_noW2 w h)

private theorem pend_H0_Q46_Z0 {a b c : Nat} (ha : a ∈ fH0) (hb : b ∈ fQ46) (hc : c ∈ fZ0)
    (h : noW2Mask a b c = true) : False := by
  have hc0 : c = 0 := by simpa [fZ0] using hc
  subst hc0
  have hz : actTau 0 ∈ fZ0 := by rw [actTau, actPerm10_zero]; simp [fZ0]
  exact pend_H0_H1_Z0 (actTau_H0 ha) (actTau_Q46_to_H1 hb) hz (actPerm10_noW2Mask tauInv h)

private theorem pend_H1_H1_Z0 {a b c : Nat} (ha : a ∈ fH1) (hb : b ∈ fH1) (hc : c ∈ fZ0)
    (h : noW2Mask a b c = true) : False := by
  have hc0 : c = 0 := by simpa [fZ0] using hc
  subst hc0
  rcases h1_to_rep ha with ⟨w, hw⟩
  have hz : applyWord w 0 ∈ fZ0 := by rw [applyWord_zero]; simp [fZ0]
  exact checkNone3_sound pend_z0_checks.2.2.1 hw (applyWord_H1 w b hb) hz (applyWord_noW2 w h)

private theorem pend_Q46_Q46_Z0 {a b c : Nat} (ha : a ∈ fQ46) (hb : b ∈ fQ46) (hc : c ∈ fZ0)
    (h : noW2Mask a b c = true) : False := by
  have hc0 : c = 0 := by simpa [fZ0] using hc
  subst hc0
  have hz : actTau 0 ∈ fZ0 := by rw [actTau, actPerm10_zero]; simp [fZ0]
  exact pend_H1_H1_Z0 (actTau_Q46_to_H1 ha) (actTau_Q46_to_H1 hb) hz (actPerm10_noW2Mask tauInv h)

private theorem pend_P20_H1_Z0 {a b c : Nat} (ha : a ∈ fP20) (hb : b ∈ fH1) (hc : c ∈ fZ0)
    (h : noW2Mask a b c = true) : False := by
  have hc0 : c = 0 := by simpa [fZ0] using hc
  subst hc0
  rcases p20_to_rep ha with ⟨w, hw⟩
  have hz : applyWord w 0 ∈ fZ0 := by rw [applyWord_zero]; simp [fZ0]
  exact checkNone3_sound pend_z0_checks.2.2.2.1 hw (applyWord_H1 w b hb) hz (applyWord_noW2 w h)

private theorem pend_P20_P20_Z0 {a b c : Nat} (ha : a ∈ fP20) (hb : b ∈ fP20) (hc : c ∈ fZ0)
    (h : noW2Mask a b c = true) : False := by
  have hc0 : c = 0 := by simpa [fZ0] using hc
  subst hc0
  rcases p20_to_rep ha with ⟨w, hw⟩
  have hz : applyWord w 0 ∈ fZ0 := by rw [applyWord_zero]; simp [fZ0]
  exact checkNone3_sound pend_z0_checks.2.2.2.2 hw (applyWord_P20 w b hb) hz (applyWord_noW2 w h)

private theorem pend_H0_H1_S1 {a b c : Nat} (ha : a ∈ fH0) (hb : b ∈ fH1) (hc : c ∈ fS1)
    (h : noW2Mask a b c = true) : False :=
  checkNone3_sound pend_s1_checks.1 ha hb hc h

private theorem pend_H0_P20_S1 {a b c : Nat} (ha : a ∈ fH0) (hb : b ∈ fP20) (hc : c ∈ fS1)
    (h : noW2Mask a b c = true) : False :=
  checkNone3_sound pend_s1_checks.2.1 ha hb hc h

private theorem pend_H1_H1_S1 {a b c : Nat} (ha : a ∈ fH1) (hb : b ∈ fH1) (hc : c ∈ fS1)
    (h : noW2Mask a b c = true) : False :=
  checkNone3_sound pend_s1_checks.2.2.1 ha hb hc h

private theorem pend_H1_P20_S1 {a b c : Nat} (ha : a ∈ fH1) (hb : b ∈ fP20) (hc : c ∈ fS1)
    (h : noW2Mask a b c = true) : False :=
  checkNone3_sound pend_s1_checks.2.2.2.1 ha hb hc h

private theorem pend_H1_Q46_S1 {a b c : Nat} (ha : a ∈ fH1) (hb : b ∈ fQ46) (hc : c ∈ fS1)
    (h : noW2Mask a b c = true) : False :=
  checkNone3_sound pend_s1_checks.2.2.2.2.1 ha hb hc h

private theorem pend_P20_P20_S1 {a b c : Nat} (ha : a ∈ fP20) (hb : b ∈ fP20) (hc : c ∈ fS1)
    (h : noW2Mask a b c = true) : False :=
  checkNone3_sound pend_s1_checks.2.2.2.2.2 ha hb hc h

private theorem pend_P20_Q46_S1 {a b c : Nat} (ha : a ∈ fP20) (hb : b ∈ fQ46) (hc : c ∈ fS1)
    (h : noW2Mask a b c = true) : False := by
  have hc1 : c = 1 := by simpa [fS1] using hc
  subst hc1
  have hs : actTau 1 ∈ fS1 := by rw [actTau_one]; simp [fS1]
  exact pend_H1_P20_S1 (actTau_Q46_to_H1 hb) (actTau_P20 ha) hs (noW2Mask_symm12 (actPerm10_noW2Mask tauInv h))

private theorem pend_S1_S1_Z0 {a b c : Nat} (ha : a ∈ fS1) (hb : b ∈ fS1) (hc : c ∈ fZ0)
    (h : noW2Mask a b c = true) : False := by
  have ha1 : a = 1 := by simpa [fS1] using ha
  have hb1 : b = 1 := by simpa [fS1] using hb
  have hc0 : c = 0 := by simpa [fZ0] using hc
  subst ha1; subst hb1; subst hc0
  simp [noW2Mask] at h

-- ============================================================================
-- SECTION 4: 10-BOX DISPATCH & CONSTRUCTION OF B_26* (105,858 SETS)
-- ============================================================================

private inductive CoreKind where | cC5 | cT1 | cT2 | cCZ
deriving DecidableEq

private inductive PendKind where | pH0 | pH1 | pQ46 | pP20 | pZ0 | pS1
deriving DecidableEq

private inductive BoxId where | b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7 | b8 | b9
deriving DecidableEq

private def allBoxes : List BoxId :=
  [.b0, .b1, .b2, .b3, .b4, .b5, .b6, .b7, .b8, .b9]

private def coreFam : CoreKind → List Nat
  | .cC5 => fC5 | .cT1 => fT1 | .cT2 => fT2 | .cCZ => fCZ

private def pendFam : PendKind → List Nat
  | .pH0 => fH0 | .pH1 => fH1 | .pQ46 => fQ46 | .pP20 => fP20 | .pZ0 => fZ0 | .pS1 => fS1

private def boxCore : BoxId → CoreKind
  | .b0 => .cC5 | .b1 => .cT1 | .b2 => .cT2 | .b3 => .cCZ
  | .b4 => .cC5 | .b5 => .cT1 | .b6 => .cCZ
  | .b7 => .cC5 | .b8 => .cT2 | .b9 => .cCZ

private def boxLeft : BoxId → PendKind
  | .b0 => .pH0 | .b1 => .pH1 | .b2 => .pH0 | .b3 => .pH1
  | .b4 => .pQ46 | .b5 => .pP20 | .b6 => .pP20
  | .b7 => .pZ0 | .b8 => .pZ0 | .b9 => .pS1

private def boxRight : BoxId → PendKind
  | .b0 => .pH0 | .b1 => .pH0 | .b2 => .pH1 | .b3 => .pH1
  | .b4 => .pZ0 | .b5 => .pZ0 | .b6 => .pS1
  | .b7 => .pQ46 | .b8 => .pP20 | .b9 => .pP20

-- Order-independent core/pendant kill predicates

private def coreOrdKilled (k1 k2 k3 : CoreKind) : Bool :=
  match k1, k2, k3 with
  | .cC5, .cC5, .cCZ => true
  | .cC5, .cC5, .cT1 => true
  | .cC5, .cC5, .cT2 => true
  | .cC5, .cCZ, .cT1 => true
  | .cC5, .cCZ, .cT2 => true
  | .cC5, .cT1, .cT2 => true
  | .cCZ, .cT1, .cT1 => true
  | .cCZ, .cT2, .cT2 => true
  | _, _, _ => false

private def coreKilled (k1 k2 k3 : CoreKind) : Bool :=
  coreOrdKilled k1 k2 k3 || coreOrdKilled k1 k3 k2 ||
  coreOrdKilled k2 k1 k3 || coreOrdKilled k2 k3 k1 ||
  coreOrdKilled k3 k1 k2 || coreOrdKilled k3 k2 k1

private def pendOrdKilled (k1 k2 k3 : PendKind) : Bool :=
  match k1, k2, k3 with
  | .pH0, .pH1, .pH1 => true
  | .pH0, .pQ46, .pQ46 => true
  | .pP20, .pP20, .pH0 => true
  | .pP20, .pP20, .pH1 => true
  | .pP20, .pP20, .pQ46 => true
  | .pP20, .pH1, .pQ46 => true
  | .pH0, .pH0, .pZ0 => true
  | .pH0, .pH1, .pZ0 => true
  | .pH0, .pQ46, .pZ0 => true
  | .pH1, .pH1, .pZ0 => true
  | .pQ46, .pQ46, .pZ0 => true
  | .pP20, .pH1, .pZ0 => true
  | .pP20, .pP20, .pZ0 => true
  | .pH0, .pH1, .pS1 => true
  | .pH0, .pP20, .pS1 => true
  | .pH1, .pH1, .pS1 => true
  | .pH1, .pP20, .pS1 => true
  | .pH1, .pQ46, .pS1 => true
  | .pP20, .pP20, .pS1 => true
  | .pP20, .pQ46, .pS1 => true
  | .pS1, .pS1, .pZ0 => true
  | _, _, _ => false

private def pendKilled (k1 k2 k3 : PendKind) : Bool :=
  pendOrdKilled k1 k2 k3 || pendOrdKilled k1 k3 k2 ||
  pendOrdKilled k2 k1 k3 || pendOrdKilled k2 k3 k1 ||
  pendOrdKilled k3 k1 k2 || pendOrdKilled k3 k2 k1

private theorem coreOrdKilled_sound {k1 k2 k3 : CoreKind} (hk : coreOrdKilled k1 k2 k3 = true)
    {a b c : Nat} (ha : a ∈ coreFam k1) (hb : b ∈ coreFam k2) (hc : c ∈ coreFam k3)
    (h : noW2Mask a b c = true) : False := by
  cases k1 <;> cases k2 <;> cases k3 <;> simp only [coreOrdKilled, Bool.false_eq_true] at hk
  · exact checkNone3_sound core_none_checks.2.1 ha hb hc h
  · exact checkNone3_sound core_none_checks.2.2.1 ha hb hc h
  · exact checkNone3_sound core_none_checks.1 ha hb hc h
  · exact checkNone3_sound core_none_checks.2.2.2.2.2.1 ha hb hc h
  · exact checkNone3_sound core_none_checks.2.2.2.1 ha hb hc h
  · exact checkNone3_sound core_none_checks.2.2.2.2.1 ha hb hc h
  · exact checkNone3_sound core_none_checks.2.2.2.2.2.2.1 ha hb hc h
  · exact checkNone3_sound core_none_checks.2.2.2.2.2.2.2 ha hb hc h

private theorem coreKilled_sound {k1 k2 k3 : CoreKind} (hk : coreKilled k1 k2 k3 = true)
    {a b c : Nat} (ha : a ∈ coreFam k1) (hb : b ∈ coreFam k2) (hc : c ∈ coreFam k3)
    (h : noW2Mask a b c = true) : False := by
  unfold coreKilled at hk
  simp only [Bool.or_eq_true] at hk
  rcases hk with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · exact coreOrdKilled_sound h1 ha hb hc h
  · exact coreOrdKilled_sound h2 ha hc hb (noW2Mask_symm23 h)
  · exact coreOrdKilled_sound h3 hb ha hc (noW2Mask_symm12 h)
  · exact coreOrdKilled_sound h4 hb hc ha (noW2Mask_symm23 (noW2Mask_symm12 h))
  · exact coreOrdKilled_sound h5 hc ha hb (noW2Mask_symm12 (noW2Mask_symm23 h))
  · exact coreOrdKilled_sound h6 hc hb ha (noW2Mask_symm12 (noW2Mask_symm23 (noW2Mask_symm12 h)))

private theorem pendOrdKilled_sound {k1 k2 k3 : PendKind} (hk : pendOrdKilled k1 k2 k3 = true)
    {a b c : Nat} (ha : a ∈ pendFam k1) (hb : b ∈ pendFam k2) (hc : c ∈ pendFam k3)
    (h : noW2Mask a b c = true) : False := by
  cases k1 <;> cases k2 <;> cases k3 <;> simp only [pendOrdKilled, Bool.false_eq_true] at hk
  · exact pend_H0_H0_Z0 ha hb hc h
  · exact pend_H0_H1_H1 ha hb hc h
  · exact pend_H0_H1_Z0 ha hb hc h
  · exact pend_H0_H1_S1 ha hb hc h
  · exact pend_H0_Q46_Q46 ha hb hc h
  · exact pend_H0_Q46_Z0 ha hb hc h
  · exact pend_H0_P20_S1 ha hb hc h
  · exact pend_H1_H1_Z0 ha hb hc h
  · exact pend_H1_H1_S1 ha hb hc h
  · exact pend_H1_Q46_S1 ha hb hc h
  · exact pend_H1_P20_S1 ha hb hc h
  · exact pend_Q46_Q46_Z0 ha hb hc h
  · exact pend_P20_H1_Q46 ha hb hc h
  · exact pend_P20_H1_Z0 ha hb hc h
  · exact pend_P20_Q46_S1 ha hb hc h
  · exact pend_P20_P20_H0 ha hb hc h
  · exact pend_P20_P20_H1 ha hb hc h
  · exact pend_P20_P20_Q46 ha hb hc h
  · exact pend_P20_P20_Z0 ha hb hc h
  · exact pend_P20_P20_S1 ha hb hc h
  · exact pend_S1_S1_Z0 ha hb hc h

private theorem pendKilled_sound {k1 k2 k3 : PendKind} (hk : pendKilled k1 k2 k3 = true)
    {a b c : Nat} (ha : a ∈ pendFam k1) (hb : b ∈ pendFam k2) (hc : c ∈ pendFam k3)
    (h : noW2Mask a b c = true) : False := by
  unfold pendKilled at hk
  simp only [Bool.or_eq_true] at hk
  rcases hk with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · exact pendOrdKilled_sound h1 ha hb hc h
  · exact pendOrdKilled_sound h2 ha hc hb (noW2Mask_symm23 h)
  · exact pendOrdKilled_sound h3 hb ha hc (noW2Mask_symm12 h)
  · exact pendOrdKilled_sound h4 hb hc ha (noW2Mask_symm23 (noW2Mask_symm12 h))
  · exact pendOrdKilled_sound h5 hc ha hb (noW2Mask_symm12 (noW2Mask_symm23 h))
  · exact pendOrdKilled_sound h6 hc hb ha (noW2Mask_symm12 (noW2Mask_symm23 (noW2Mask_symm12 h)))

private theorem core_diag_allEq (k : CoreKind) {a b c : Nat}
    (ha : a ∈ coreFam k) (hb : b ∈ coreFam k) (hc : c ∈ coreFam k)
    (h : noW2Mask a b c = true) : a = b ∧ b = c := by
  cases k
  · exact checkAllEq3_sound core_allEq_checks.1 ha hb hc h
  · exact checkAllEq3_sound core_allEq_checks.2.1 ha hb hc h
  · exact checkAllEq3_sound core_allEq_checks.2.2.1 ha hb hc h
  · exact checkAllEq3_sound core_allEq_checks.2.2.2 ha hb hc h

private theorem pend_diag_allEq (k : PendKind) {a b c : Nat}
    (ha : a ∈ pendFam k) (hb : b ∈ pendFam k) (hc : c ∈ pendFam k)
    (h : noW2Mask a b c = true) : a = b ∧ b = c := by
  cases k
  · exact pend_H0_H0_H0 ha hb hc h
  · exact pend_H1_H1_H1 ha hb hc h
  · exact pend_Q46_Q46_Q46 ha hb hc h
  · exact pend_P20_P20_P20 ha hb hc h
  · have ha0 : a = 0 := by simpa [pendFam, fZ0] using ha
    have hb0 : b = 0 := by simpa [pendFam, fZ0] using hb
    have hc0 : c = 0 := by simpa [pendFam, fZ0] using hc
    omega
  · have ha1 : a = 1 := by simpa [pendFam, fS1] using ha
    have hb1 : b = 1 := by simpa [pendFam, fS1] using hb
    have hc1 : c = 1 := by simpa [pendFam, fS1] using hc
    omega

-- Exhaustive 10 x 10 x 10 = 1000 box-triple certificate (0.01s kernel decide!)
private theorem all_1000_box_triples_covered :
    allBoxes.all (fun i =>
      allBoxes.all (fun j =>
        allBoxes.all (fun k =>
          coreKilled (boxCore i) (boxCore j) (boxCore k) ||
          pendKilled (boxLeft i) (boxLeft j) (boxLeft k) ||
          pendKilled (boxRight i) (boxRight j) (boxRight k) ||
          (i == j && j == k)))) = true := by
  decide

-- Decode triple (c, l, r) to Fin 26 -> Bool

private def decode26 (c l r : Nat) : Fin 26 → Bool := fun i =>
  if i.val < 6 then c.testBit i.val
  else if i.val < 16 then l.testBit (i.val - 6)
  else r.testBit (i.val - 16)

private theorem decode26_inj {c1 l1 r1 c2 l2 r2 : Nat}
    (hc1 : c1 < 64) (hl1 : l1 < 1024) (hr1 : r1 < 1024)
    (hc2 : c2 < 64) (hl2 : l2 < 1024) (hr2 : r2 < 1024)
    (h : decode26 c1 l1 r1 = decode26 c2 l2 r2) : c1 = c2 ∧ l1 = l2 ∧ r1 = r2 := by
  refine ⟨eq_of_testBits (k := 6) hc1 hc2 ?_,
          eq_of_testBits (k := 10) hl1 hl2 ?_,
          eq_of_testBits (k := 10) hr1 hr2 ?_⟩
  · intro i hi
    have h1 := congrFun h ⟨i, by omega⟩
    simpa [decode26, hi] using h1
  · intro i hi
    have h1 := congrFun h ⟨i + 6, by omega⟩
    have hn6 : ¬ (i + 6 < 6) := by omega
    have h16 : i + 6 < 16 := by omega
    simp only [decode26, hn6, h16, ↓reduceIte] at h1
    simpa using h1
  · intro i hi
    have h1 := congrFun h ⟨i + 16, by omega⟩
    have hn6 : ¬ (i + 16 < 6) := by omega
    have hn16 : ¬ (i + 16 < 16) := by omega
    simp only [decode26, hn6, hn16, ↓reduceIte] at h1
    simpa using h1

private theorem decode26_noW2 {c1 l1 r1 c2 l2 r2 c3 l3 r3 : Nat}
    (hc1 : c1 < 64) (hl1 : l1 < 1024) (hr1 : r1 < 1024)
    (hc2 : c2 < 64) (hl2 : l2 < 1024) (hr2 : r2 < 1024)
    (hc3 : c3 < 64) (hl3 : l3 < 1024) (hr3 : r3 < 1024)
    (hnw : HasNoWeightTwo (decode26 c1 l1 r1) (decode26 c2 l2 r2) (decode26 c3 l3 r3)) :
    noW2Mask c1 c2 c3 = true ∧ noW2Mask l1 l2 l3 = true ∧ noW2Mask r1 r2 r3 = true := by
  refine ⟨noW2Mask_of_testBits (k := 6) hc1 hc2 hc3 ?_,
          noW2Mask_of_testBits (k := 10) hl1 hl2 hl3 ?_,
          noW2Mask_of_testBits (k := 10) hr1 hr2 hr3 ?_⟩
  · intro i hi
    have h1 := hnw ⟨i, by omega⟩
    simpa [decode26, hi] using h1
  · intro i hi
    have h1 := hnw ⟨i + 6, by omega⟩
    have hn6 : ¬ (i + 6 < 6) := by omega
    have h16 : i + 6 < 16 := by omega
    simp only [decode26, hn6, h16, ↓reduceIte] at h1
    simpa using h1
  · intro i hi
    have h1 := hnw ⟨i + 16, by omega⟩
    have hn6 : ¬ (i + 16 < 6) := by omega
    have hn16 : ¬ (i + 16 < 16) := by omega
    simp only [decode26, hn6, hn16, ↓reduceIte] at h1
    simpa using h1

-- Construct the 10-box family B_26* explicitly as a flatMap

private def boxList (b : BoxId) : List (Fin 26 → Bool) :=
  (coreFam (boxCore b)).flatMap (fun c =>
    (pendFam (boxLeft b)).flatMap (fun l =>
      (pendFam (boxRight b)).map (fun r => decode26 c l r)))

private def B26 : List (Fin 26 → Bool) :=
  allBoxes.flatMap boxList

private theorem mem_boxList_iff {b : BoxId} {S : Fin 26 → Bool} :
    S ∈ boxList b ↔
      ∃ c l r, c ∈ coreFam (boxCore b) ∧ l ∈ pendFam (boxLeft b) ∧ r ∈ pendFam (boxRight b) ∧
        S = decode26 c l r := by
  unfold boxList
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c, hc, l, hl, r, hr, rfl⟩
    exact ⟨c, l, r, hc, hl, hr, rfl⟩
  · rintro ⟨c, l, r, hc, hl, hr, rfl⟩
    exact ⟨c, hc, l, hl, r, hr, rfl⟩

private theorem coreFam_lt64 (k : CoreKind) {c : Nat} (hc : c ∈ coreFam k) : c < 64 := by
  cases k
  · exact mem_lt64 core_lt64.1 hc
  · exact mem_lt64 core_lt64.2.1 hc
  · exact mem_lt64 core_lt64.2.2.1 hc
  · exact mem_lt64 core_lt64.2.2.2 hc

private theorem pendFam_lt1024 (k : PendKind) {p : Nat} (hp : p ∈ pendFam k) : p < 1024 := by
  cases k
  · exact mem_lt1024 pend_lt1024.1 hp
  · exact mem_lt1024 pend_lt1024.2.1 hp
  · exact mem_lt1024 pend_lt1024.2.2.1 hp
  · exact mem_lt1024 pend_lt1024.2.2.2.1 hp
  · exact mem_lt1024 pend_lt1024.2.2.2.2.1 hp
  · exact mem_lt1024 pend_lt1024.2.2.2.2.2 hp

-- Nodup & pairwise disjointness of all 10 boxes

private def listNodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodupB xs

private theorem nodup_of_listNodupB : ∀ {xs : List Nat}, listNodupB xs = true → xs.Nodup
  | [], _ => by simp
  | x :: xs, h => by
    simp only [listNodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨?_, nodup_of_listNodupB h.2⟩
    intro hmem
    have hcon : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [hcon] at h
    exact Bool.false_ne_true h.1.symm

private theorem all_fams_nodup :
    listNodupB fC5 = true ∧ listNodupB fT1 = true ∧ listNodupB fT2 = true ∧ listNodupB fCZ = true ∧
    listNodupB fH0 = true ∧ listNodupB fH1 = true ∧ listNodupB fQ46 = true ∧ listNodupB fP20 = true ∧
    listNodupB fZ0 = true ∧ listNodupB fS1 = true := by
  decide

private theorem coreFam_nodup (k : CoreKind) : (coreFam k).Nodup := by
  cases k
  · exact nodup_of_listNodupB all_fams_nodup.1
  · exact nodup_of_listNodupB all_fams_nodup.2.1
  · exact nodup_of_listNodupB all_fams_nodup.2.2.1
  · exact nodup_of_listNodupB all_fams_nodup.2.2.2.1

private theorem pendFam_nodup (k : PendKind) : (pendFam k).Nodup := by
  cases k
  · exact nodup_of_listNodupB all_fams_nodup.2.2.2.2.1
  · exact nodup_of_listNodupB all_fams_nodup.2.2.2.2.2.1
  · exact nodup_of_listNodupB all_fams_nodup.2.2.2.2.2.2.1
  · exact nodup_of_listNodupB all_fams_nodup.2.2.2.2.2.2.2.1
  · exact nodup_of_listNodupB all_fams_nodup.2.2.2.2.2.2.2.2.1
  · exact nodup_of_listNodupB all_fams_nodup.2.2.2.2.2.2.2.2.2

private def disjointB (xs ys : List Nat) : Bool :=
  xs.all (fun x => !(ys.contains x))

private theorem disjoint_of_disjointB {xs ys : List Nat} (h : disjointB xs ys = true)
    {x : Nat} (hx : x ∈ xs) (hy : x ∈ ys) : False := by
  have h1 := (List.all_eq_true.mp h) x hx
  have h2 : ys.contains x = true := List.contains_iff_mem.mpr hy
  rw [h2] at h1
  exact Bool.false_ne_true h1

private theorem boxes_pairwise_disjoint_check :
    allBoxes.all (fun i =>
      allBoxes.all (fun j =>
        (i == j) ||
        disjointB (coreFam (boxCore i)) (coreFam (boxCore j)) ||
        disjointB (pendFam (boxLeft i)) (pendFam (boxLeft j)) ||
        disjointB (pendFam (boxRight i)) (pendFam (boxRight j)))) = true := by
  decide

private theorem boxList_nodup (b : BoxId) : (boxList b).Nodup := by
  unfold boxList
  apply nodup_flatMap_of_disjoint (coreFam_nodup (boxCore b))
  · intro c hc
    apply nodup_flatMap_of_disjoint (pendFam_nodup (boxLeft b))
    · intro l hl
      apply nodup_map_of_inj _ (pendFam_nodup (boxRight b))
      intro r1 hr1 r2 hr2 heq
      exact (decode26_inj (coreFam_lt64 _ hc) (pendFam_lt1024 _ hl) (pendFam_lt1024 _ hr1)
                          (coreFam_lt64 _ hc) (pendFam_lt1024 _ hl) (pendFam_lt1024 _ hr2) heq).2.2
    · intro l1 hl1 l2 hl2 hne y hy1 hy2
      rw [List.mem_map] at hy1 hy2
      rcases hy1 with ⟨r1, hr1, rfl⟩
      rcases hy2 with ⟨r2, hr2, heq⟩
      exact hne (decode26_inj (coreFam_lt64 _ hc) (pendFam_lt1024 _ hl1) (pendFam_lt1024 _ hr1)
                              (coreFam_lt64 _ hc) (pendFam_lt1024 _ hl2) (pendFam_lt1024 _ hr2) heq.symm).2.1
  · intro c1 hc1 c2 hc2 hne y hy1 hy2
    rw [List.mem_flatMap] at hy1 hy2
    rcases hy1 with ⟨l1, hl1, h1⟩
    rcases hy2 with ⟨l2, hl2, h2⟩
    rw [List.mem_map] at h1 h2
    rcases h1 with ⟨r1, hr1, rfl⟩
    rcases h2 with ⟨r2, hr2, heq⟩
    exact hne (decode26_inj (coreFam_lt64 _ hc1) (pendFam_lt1024 _ hl1) (pendFam_lt1024 _ hr1)
                            (coreFam_lt64 _ hc2) (pendFam_lt1024 _ hl2) (pendFam_lt1024 _ hr2) heq.symm).1

private theorem B26_nodup : B26.Nodup := by
  unfold B26
  have hall_nd : allBoxes.Nodup := by decide
  apply nodup_flatMap_of_disjoint hall_nd (fun b _ => boxList_nodup b)
  intro i hi j hj hne y hy1 hy2
  rw [mem_boxList_iff] at hy1 hy2
  rcases hy1 with ⟨c1, l1, r1, hc1, hl1, hr1, rfl⟩
  rcases hy2 with ⟨c2, l2, r2, hc2, hl2, hr2, heq⟩
  have ⟨ec, el, er⟩ := decode26_inj
    (coreFam_lt64 _ hc1) (pendFam_lt1024 _ hl1) (pendFam_lt1024 _ hr1)
    (coreFam_lt64 _ hc2) (pendFam_lt1024 _ hl2) (pendFam_lt1024 _ hr2) heq
  subst ec; subst el; subst er
  have hd := (List.all_eq_true.mp ((List.all_eq_true.mp boxes_pairwise_disjoint_check) i hi)) j hj
  simp only [Bool.or_eq_true, beq_iff_eq] at hd
  rcases hd with (((hEq | hC) | hL) | hR)
  · exact hne hEq
  · exact disjoint_of_disjointB hC hc1 hc2
  · exact disjoint_of_disjointB hL hl1 hl2
  · exact disjoint_of_disjointB hR hr1 hr2

private theorem B26_strongly_3sf : StronglyThreeSunflowerFree 26 B26 := by
  refine ⟨B26_nodup, ?_⟩
  intro S1 hS1 S2 hS2 S3 hS3 hnw
  unfold B26 at hS1 hS2 hS3
  rw [List.mem_flatMap] at hS1 hS2 hS3
  rcases hS1 with ⟨i, hi, h1⟩
  rcases hS2 with ⟨j, hj, h2⟩
  rcases hS3 with ⟨k, hk, h3⟩
  rw [mem_boxList_iff] at h1 h2 h3
  rcases h1 with ⟨c1, l1, r1, hc1, hl1, hr1, rfl⟩
  rcases h2 with ⟨c2, l2, r2, hc2, hl2, hr2, rfl⟩
  rcases h3 with ⟨c3, l3, r3, hc3, hl3, hr3, rfl⟩
  have ⟨hnwC, hnwL, hnwR⟩ := decode26_noW2
    (coreFam_lt64 _ hc1) (pendFam_lt1024 _ hl1) (pendFam_lt1024 _ hr1)
    (coreFam_lt64 _ hc2) (pendFam_lt1024 _ hl2) (pendFam_lt1024 _ hr2)
    (coreFam_lt64 _ hc3) (pendFam_lt1024 _ hl3) (pendFam_lt1024 _ hr3) hnw
  have hcov :=
    (List.all_eq_true.mp
      ((List.all_eq_true.mp
        ((List.all_eq_true.mp all_1000_box_triples_covered) i hi)) j hj)) k hk
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcov
  rcases hcov with (((hCK | hLK) | hRK) | ⟨hij, hjk⟩)
  · exact False.elim (coreKilled_sound hCK hc1 hc2 hc3 hnwC)
  · exact False.elim (pendKilled_sound hLK hl1 hl2 hl3 hnwL)
  · exact False.elim (pendKilled_sound hRK hr1 hr2 hr3 hnwR)
  · subst hij; subst hjk
    have ⟨ec1, ec2⟩ := core_diag_allEq (boxCore i) hc1 hc2 hc3 hnwC
    have ⟨el1, el2⟩ := pend_diag_allEq (boxLeft i) hl1 hl2 hl3 hnwL
    have ⟨er1, er2⟩ := pend_diag_allEq (boxRight i) hr1 hr2 hr3 hnwR
    subst ec1; subst ec2; subst el1; subst el2; subst er1; subst er2
    exact ⟨rfl, rfl⟩

-- Exact algebraic port counts and cardinality of B_26* (NO expansion of 105,858 elements!)

private def corePortCount (cs : List Nat) (p0 p1 : Bool) : Nat :=
  (cs.filter (fun c => (c.testBit 0 == p0) && (c.testBit 1 == p1))).length

private theorem portCount_boxList (b : BoxId) (p0 p1 : Bool) :
    portCount (boxList b) p0 p1 =
      corePortCount (coreFam (boxCore b)) p0 p1 *
      (pendFam (boxLeft b)).length * (pendFam (boxRight b)).length := by
  let pred : (Fin 26 → Bool) → Bool := fun S =>
    (S ⟨0, Nat.zero_lt_succ 25⟩ == p0) && (S ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 24)⟩ == p1)
  have hflt : portCount (boxList b) p0 p1 = ((boxList b).filter pred).length := rfl
  rw [hflt, boxList, filter_flatMap_eq, length_flatMap_sum]
  have hinner : ∀ c : Nat,
      (((pendFam (boxLeft b)).flatMap (fun l =>
        (pendFam (boxRight b)).map (fun r => decode26 c l r))).filter pred).length =
      if (c.testBit 0 == p0) && (c.testBit 1 == p1) then
        (pendFam (boxLeft b)).length * (pendFam (boxRight b)).length
      else 0 := by
    intro c
    rw [filter_flatMap_eq, length_flatMap_sum]
    have hconst : ∀ l : Nat,
        (((pendFam (boxRight b)).map (fun r => decode26 c l r)).filter pred).length =
        if (c.testBit 0 == p0) && (c.testBit 1 == p1) then (pendFam (boxRight b)).length else 0 := by
      intro l
      rw [List.filter_map, List.length_map]
      have hpred : ∀ r, (pred ∘ fun r => decode26 c l r) r = ((c.testBit 0 == p0) && (c.testBit 1 == p1)) := by
        intro r; simp [pred, decode26]
      cases hc : (c.testBit 0 == p0) && (c.testBit 1 == p1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have he : (pendFam (boxRight b)).filter (pred ∘ fun r => decode26 c l r) = [] := by
          rw [List.filter_eq_nil_iff]; intro r _; rw [hpred r, hc]; exact Bool.false_ne_true
        rw [he]; rfl
      · simp only [↓reduceIte]
        have he : (pendFam (boxRight b)).filter (pred ∘ fun r => decode26 c l r) = pendFam (boxRight b) := by
          rw [List.filter_eq_self]; intro r _; rw [hpred r, hc]
        rw [he]
    have hmap :
        ((pendFam (boxLeft b)).map (fun l =>
          (((pendFam (boxRight b)).map (fun r => decode26 c l r)).filter pred).length)) =
        (pendFam (boxLeft b)).map (fun _ =>
          if (c.testBit 0 == p0) && (c.testBit 1 == p1) then (pendFam (boxRight b)).length else 0) := by
      apply List.map_congr_left
      intro l _
      exact hconst l
    rw [hmap, sum_map_const]
    cases (c.testBit 0 == p0) && (c.testBit 1 == p1) <;> simp
  have hsum : ∀ cs : List Nat,
      (cs.map (fun c =>
        (((pendFam (boxLeft b)).flatMap (fun l =>
          (pendFam (boxRight b)).map (fun r => decode26 c l r))).filter pred).length)).sum =
      corePortCount cs p0 p1 * ((pendFam (boxLeft b)).length * (pendFam (boxRight b)).length) := by
    intro cs
    induction cs with
    | nil => simp [corePortCount]
    | cons c tl ih =>
      simp only [List.map_cons, List.sum_cons, ih, hinner c]
      unfold corePortCount
      simp only [List.filter_cons]
      cases (c.testBit 0 == p0) && (c.testBit 1 == p1) <;> simp [Nat.succ_mul] <;> omega
  rw [hsum, Nat.mul_assoc]

private theorem portCount_B26 (p0 p1 : Bool) :
    portCount B26 p0 p1 =
      (allBoxes.map (fun b =>
        corePortCount (coreFam (boxCore b)) p0 p1 *
        (pendFam (boxLeft b)).length * (pendFam (boxRight b)).length)).sum := by
  let pred : (Fin 26 → Bool) → Bool := fun S =>
    (S ⟨0, Nat.zero_lt_succ 25⟩ == p0) && (S ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 24)⟩ == p1)
  have hflt : portCount B26 p0 p1 = (B26.filter pred).length := rfl
  rw [hflt, B26, filter_flatMap_eq, length_flatMap_sum]
  congr 1
  apply List.map_congr_left
  intro b _
  exact portCount_boxList b p0 p1

private theorem B26_port_numbers :
    (allBoxes.map (fun b => corePortCount (coreFam (boxCore b)) false false * (pendFam (boxLeft b)).length * (pendFam (boxRight b)).length)).sum = 16036 ∧
    (allBoxes.map (fun b => corePortCount (coreFam (boxCore b)) false true  * (pendFam (boxLeft b)).length * (pendFam (boxRight b)).length)).sum = 26537 ∧
    (allBoxes.map (fun b => corePortCount (coreFam (boxCore b)) true  false * (pendFam (boxLeft b)).length * (pendFam (boxRight b)).length)).sum = 26537 ∧
    (allBoxes.map (fun b => corePortCount (coreFam (boxCore b)) true  true  * (pendFam (boxLeft b)).length * (pendFam (boxRight b)).length)).sum = 36748 := by
  decide

theorem block_26_construction :
    ∃ F : List (Fin 26 → Bool),
      StronglyThreeSunflowerFree 26 F ∧
      F.length = 105858 ∧
      portCount F false false = 16036 ∧
      portCount F false true = 26537 ∧
      portCount F true false = 26537 ∧
      portCount F true true = 36748 := by
  have ⟨p00, p01, p10, p11⟩ := B26_port_numbers
  have h00 : portCount B26 false false = 16036 := by rw [portCount_B26]; exact p00
  have h01 : portCount B26 false true  = 26537 := by rw [portCount_B26]; exact p01
  have h10 : portCount B26 true  false = 26537 := by rw [portCount_B26]; exact p10
  have h11 : portCount B26 true  true  = 36748 := by rw [portCount_B26]; exact p11
  have hlen : B26.length = 105858 := by
    rw [length_eq_sum_ports B26, h00, h01, h10, h11]
  exact ⟨B26, B26_strongly_3sf, hlen, h00, h01, h10, h11⟩

-- ============================================================================
-- SECTION 5: INDUCTIVE CHAIN FAMILY & PERRON CAPACITY LOWER BOUND FOR ALL n >= N0
-- ============================================================================

private theorem chainPortPair_succ (k : Nat) :
    chainPortPair (k + 1) =
      (26537 * (chainPortPair k).1 + 16036 * (chainPortPair k).2,
       36748 * (chainPortPair k).1 + 26537 * (chainPortPair k).2) := rfl

private theorem chain_family_strong (k : Nat) (hk : 1 ≤ k) :
    ∃ F : List (Fin (24 * k + 2) → Bool),
      StronglyThreeSunflowerFree (24 * k + 2) F ∧
      portCount F false false + portCount F true false = (chainPortPair k).1 ∧
      portCount F false true + portCount F true true = (chainPortPair k).2 ∧
      F.length = chainSize k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rcases block_26_construction with ⟨F, hF, hlen, h00, h01, h10, h11⟩
      refine ⟨F, hF, ?_, ?_, ?_⟩
      · simp [chainPortPair, h00, h10]
      · simp [chainPortPair, h01, h11]
      · simp [chainSize, chainPortPair, hlen]
    | succ m' =>
      rcases ih (Nat.succ_le_succ (Nat.zero_le m')) with ⟨A, hA, hx, hy, _⟩
      rcases block_26_construction with ⟨B, hB, _, b00, b01, b10, b11⟩
      have ⟨hC, c00, c01, c10, c11, clen⟩ := opposite_port_gluing_theorem (24 * (m' + 1)) 24 A B hA hB
      let C := glueList A B
      have hx' : portCount C false false + portCount C true false = (chainPortPair (m' + 2)).1 := by
        rw [c00, c10, b00, b10, chainPortPair_succ (m' + 1)]
        have hstep :
            (portCount A false false * 26537 + portCount A false true * 16036) +
            (portCount A true false * 26537 + portCount A true true * 16036) =
            26537 * (portCount A false false + portCount A true false) +
            16036 * (portCount A false true + portCount A true true) := by omega
        rw [hstep, hx, hy]
      have hy' : portCount C false true + portCount C true true = (chainPortPair (m' + 2)).2 := by
        rw [c01, c11, b01, b11, chainPortPair_succ (m' + 1)]
        have hstep :
            (portCount A false false * 36748 + portCount A false true * 26537) +
            (portCount A true false * 36748 + portCount A true true * 26537) =
            36748 * (portCount A false false + portCount A true false) +
            26537 * (portCount A false true + portCount A true true) := by omega
        rw [hstep, hx, hy]
      have hlen' : C.length = chainSize (m' + 2) := by
        unfold chainSize
        rw [← hx', ← hy']
        change (glueList A B).length = _
        rw [clen]
        change _ = (portCount (glueList A B) false false + portCount (glueList A B) true false) +
                   (portCount (glueList A B) false true + portCount (glueList A B) true true)
        omega
      exact ⟨C, hC, hx', hy', hlen'⟩

theorem chain_family_exact_cardinality (k : Nat) (hk : 1 ≤ k) :
    ∃ F : List (Fin (24 * k + 2) → Bool),
      StronglyThreeSunflowerFree (24 * k + 2) F ∧ F.length = chainSize k := by
  rcases chain_family_strong k hk with ⟨F, hF, _, _, hlen⟩
  exact ⟨F, hF, hlen⟩

-- Exact integer Perron sub-eigenvector + Bernoulli asymptotic capacity lower bound

private def qEig : Nat := 100000000000
private def sEig : Nat := 2427531519877754
private def pEig : Nat := 26537 * qEig + sEig
private def u0Eig : Nat := 16036 * qEig
private def u1Eig : Nat := sEig

private theorem eig_step_bounds :
    pEig * u0Eig ≤ qEig * (26537 * u0Eig + 16036 * u1Eig) ∧
    pEig * u1Eig ≤ qEig * (36748 * u0Eig + 26537 * u1Eig) ∧
    63285 * u0Eig ≤ 42573 * u1Eig := by
  decide

private theorem chainPortPair_perron_lb : ∀ m : Nat,
    63285 * u0Eig * pEig ^ m ≤ u1Eig * qEig ^ m * (chainPortPair (m + 1)).1 ∧
    63285 * u1Eig * pEig ^ m ≤ u1Eig * qEig ^ m * (chainPortPair (m + 1)).2
  | 0 => by
    simp only [Nat.pow_zero, Nat.mul_one, chainPortPair]
    exact ⟨eig_step_bounds.2.2, Nat.le_refl _⟩
  | m + 1 => by
    have ⟨ih1, ih2⟩ := chainPortPair_perron_lb m
    have ⟨he1, he2, _⟩ := eig_step_bounds
    rw [chainPortPair_succ (m + 1)]
    simp only [Nat.pow_succ]
    constructor
    · have hA : 26537 * (63285 * u0Eig * pEig ^ m) ≤ 26537 * (u1Eig * qEig ^ m * (chainPortPair (m + 1)).1) :=
        Nat.mul_le_mul_left 26537 ih1
      have hB : 16036 * (63285 * u1Eig * pEig ^ m) ≤ 16036 * (u1Eig * qEig ^ m * (chainPortPair (m + 1)).2) :=
        Nat.mul_le_mul_left 16036 ih2
      have hmul := Nat.mul_le_mul_left qEig (Nat.add_le_add hA hB)
      have hl : 63285 * u0Eig * (pEig ^ m * pEig) = 63285 * pEig ^ m * (pEig * u0Eig) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hmid : 63285 * pEig ^ m * (pEig * u0Eig) ≤ 63285 * pEig ^ m * (qEig * (26537 * u0Eig + 16036 * u1Eig)) :=
        Nat.mul_le_mul_left _ he1
      have hmideq : 63285 * pEig ^ m * (qEig * (26537 * u0Eig + 16036 * u1Eig)) =
                    qEig * (26537 * (63285 * u0Eig * pEig ^ m) + 16036 * (63285 * u1Eig * pEig ^ m)) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have t1 : 63285 * pEig ^ m * (qEig * (26537 * u0Eig)) =
                  qEig * (26537 * (63285 * u0Eig * pEig ^ m)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have t2 : 63285 * pEig ^ m * (qEig * (16036 * u1Eig)) =
                  qEig * (16036 * (63285 * u1Eig * pEig ^ m)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [t1, t2]
      have hr : qEig * (26537 * (u1Eig * qEig ^ m * (chainPortPair (m + 1)).1) +
                        16036 * (u1Eig * qEig ^ m * (chainPortPair (m + 1)).2)) =
                u1Eig * (qEig ^ m * qEig) *
                  (26537 * (chainPortPair (m + 1)).1 + 16036 * (chainPortPair (m + 1)).2) := by
        rw [Nat.mul_add, Nat.mul_add]
        have t1 : qEig * (26537 * (u1Eig * qEig ^ m * (chainPortPair (m + 1)).1)) =
                  u1Eig * (qEig ^ m * qEig) * (26537 * (chainPortPair (m + 1)).1) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have t2 : qEig * (16036 * (u1Eig * qEig ^ m * (chainPortPair (m + 1)).2)) =
                  u1Eig * (qEig ^ m * qEig) * (16036 * (chainPortPair (m + 1)).2) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [t1, t2]
      rw [hl]; exact Nat.le_trans hmid (by rw [hmideq]; exact Nat.le_trans hmul (by rw [hr]; exact Nat.le_refl _))
    · have hA : 36748 * (63285 * u0Eig * pEig ^ m) ≤ 36748 * (u1Eig * qEig ^ m * (chainPortPair (m + 1)).1) :=
        Nat.mul_le_mul_left 36748 ih1
      have hB : 26537 * (63285 * u1Eig * pEig ^ m) ≤ 26537 * (u1Eig * qEig ^ m * (chainPortPair (m + 1)).2) :=
        Nat.mul_le_mul_left 26537 ih2
      have hmul := Nat.mul_le_mul_left qEig (Nat.add_le_add hA hB)
      have hl : 63285 * u1Eig * (pEig ^ m * pEig) = 63285 * pEig ^ m * (pEig * u1Eig) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hmid : 63285 * pEig ^ m * (pEig * u1Eig) ≤ 63285 * pEig ^ m * (qEig * (36748 * u0Eig + 26537 * u1Eig)) :=
        Nat.mul_le_mul_left _ he2
      have hmideq : 63285 * pEig ^ m * (qEig * (36748 * u0Eig + 26537 * u1Eig)) =
                    qEig * (36748 * (63285 * u0Eig * pEig ^ m) + 26537 * (63285 * u1Eig * pEig ^ m)) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have t1 : 63285 * pEig ^ m * (qEig * (36748 * u0Eig)) =
                  qEig * (36748 * (63285 * u0Eig * pEig ^ m)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have t2 : 63285 * pEig ^ m * (qEig * (26537 * u1Eig)) =
                  qEig * (26537 * (63285 * u1Eig * pEig ^ m)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [t1, t2]
      have hr : qEig * (36748 * (u1Eig * qEig ^ m * (chainPortPair (m + 1)).1) +
                        26537 * (u1Eig * qEig ^ m * (chainPortPair (m + 1)).2)) =
                u1Eig * (qEig ^ m * qEig) *
                  (36748 * (chainPortPair (m + 1)).1 + 26537 * (chainPortPair (m + 1)).2) := by
        rw [Nat.mul_add, Nat.mul_add]
        have t1 : qEig * (36748 * (u1Eig * qEig ^ m * (chainPortPair (m + 1)).1)) =
                  u1Eig * (qEig ^ m * qEig) * (36748 * (chainPortPair (m + 1)).1) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have t2 : qEig * (26537 * (u1Eig * qEig ^ m * (chainPortPair (m + 1)).2)) =
                  u1Eig * (qEig ^ m * qEig) * (26537 * (chainPortPair (m + 1)).2) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [t1, t2]
      rw [hl]; exact Nat.le_trans hmid (by rw [hmideq]; exact Nat.le_trans hmul (by rw [hr]; exact Nat.le_refl _))

private theorem chainSize_perron_lb (m : Nat) :
    63285 * (u0Eig + u1Eig) * pEig ^ m ≤ u1Eig * qEig ^ m * chainSize (m + 1) := by
  have ⟨h1, h2⟩ := chainPortPair_perron_lb m
  have hsum := Nat.add_le_add h1 h2
  unfold chainSize
  have hl : 63285 * (u0Eig + u1Eig) * pEig ^ m = 63285 * u0Eig * pEig ^ m + 63285 * u1Eig * pEig ^ m := by
    rw [Nat.mul_add, Nat.add_mul]
  have hr : u1Eig * qEig ^ m * ((chainPortPair (m + 1)).1 + (chainPortPair (m + 1)).2) =
            u1Eig * qEig ^ m * (chainPortPair (m + 1)).1 + u1Eig * qEig ^ m * (chainPortPair (m + 1)).2 := by
    rw [Nat.mul_add]
  rw [hl, hr]
  exact hsum

private theorem nat_bernoulli (B d : Nat) : ∀ m : Nat,
    (B + m * d) * B ^ m ≤ (B + d) ^ m * B
  | 0 => by simp
  | m + 1 => by
    have ih := nat_bernoulli B d m
    have hpow : B ^ m ≤ (B + d) ^ m := Nat.pow_le_pow_left (Nat.le_add_right B d) m
    have hstep1 : (B + m * d) * B ^ (m + 1) ≤ (B + d) ^ m * B * B := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right B ih
    have hstep2 : d * B ^ (m + 1) ≤ (B + d) ^ m * B * d := by
      rw [Nat.pow_succ]
      have h1 : B ^ m * B ≤ (B + d) ^ m * B := Nat.mul_le_mul_right B hpow
      have h2 := Nat.mul_le_mul_left d h1
      rw [Nat.mul_comm d ((B + d) ^ m * B)] at h2
      exact h2
    have hadd := Nat.add_le_add hstep1 hstep2
    have hl : (B + (m + 1) * d) * B ^ (m + 1) = (B + m * d) * B ^ (m + 1) + d * B ^ (m + 1) := by
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_mul]
    have hr : (B + d) ^ (m + 1) * B = (B + d) ^ m * B * B + (B + d) ^ m * B * d := by
      rw [Nat.pow_succ, Nat.mul_add, Nat.add_mul]
      have t2 : (B + d) ^ m * d * B = (B + d) ^ m * B * d := by
        rw [Nat.mul_assoc, Nat.mul_comm d B, ← Nat.mul_assoc]
      rw [t2]
    rw [hl, hr]
    exact hadd

private def pRate : Nat := 1570659483828804
private def qRate : Nat := 1000000000000000
private def aGrow : Nat := pEig * qRate ^ 24
private def bGrow : Nat := pRate ^ 24 * qEig
private def mCut  : Nat := 10000000000000000000

private theorem growth_and_cutoff_checks :
    bGrow < aGrow ∧
    u1Eig * pRate ^ 49 * bGrow < 63285 * (u0Eig + u1Eig) * qRate ^ 49 * (bGrow + mCut * (aGrow - bGrow)) := by
  decide

private theorem rate_pow_le_of_le (a b : Nat) (hab : a ≤ b) :
    pRate ^ a * qRate ^ b ≤ pRate ^ b * qRate ^ a := by
  have hqr : qRate ≤ pRate := by decide
  have hdiff : b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
  rw [hdiff, Nat.pow_add, Nat.pow_add]
  have hpow : qRate ^ (b - a) ≤ pRate ^ (b - a) := Nat.pow_le_pow_left hqr (b - a)
  have h1 := Nat.mul_le_mul_left (pRate ^ a * qRate ^ a) hpow
  have hl : pRate ^ a * (qRate ^ a * qRate ^ (b - a)) = pRate ^ a * qRate ^ a * qRate ^ (b - a) := by
    rw [Nat.mul_assoc]
  have hr : pRate ^ a * pRate ^ (b - a) * qRate ^ a = pRate ^ a * qRate ^ a * pRate ^ (b - a) := by
    rw [Nat.mul_assoc, Nat.mul_comm (pRate ^ (b - a)) (qRate ^ a), ← Nat.mul_assoc]
  rw [hl, hr]
  exact h1

theorem erdos_szemeredi_3sunflower_free_capacity_lower_bound :
    ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
      ∃ F : List (Fin n → Bool),
        ThreeSunflowerFree n F ∧
        IsSperner F ∧
        (1570659483828804 : Nat) ^ n < F.length * (1000000000000000 : Nat) ^ n := by
  refine ⟨24 * (mCut + 1) + 2, ?_⟩
  intro n hn
  let k := (n - 2) / 24
  have hk_ge : mCut + 1 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hle_n : 24 * k + 2 ≤ n := by omega
  have hn_le : n ≤ 24 * k + 25 := by omega
  rcases chain_family_exact_cardinality k hk1 with ⟨F0, hF0, hlen0⟩
  have ⟨hF, hlenF⟩ := zero_pad_preserves_strongly_three_sunflower_free (24 * k + 2) n hle_n F0 hF0
  let F := F0.map (padSet (n := n))
  have ⟨h3sf, hsp⟩ := (strongly_three_sunflower_free_iff n F).mp hF
  refine ⟨F, h3sf, hsp, ?_⟩
  rw [hlenF, hlen0]
  let m := k - 1
  have hm_ge : mCut ≤ m := by omega
  have hk_eq : k = m + 1 := by omega
  have hn_le_m : n ≤ 24 * m + 49 := by omega
  have hrate := rate_pow_le_of_le n (24 * m + 49) hn_le_m
  have hperron := chainSize_perron_lb m
  have ⟨hlt, hcut⟩ := growth_and_cutoff_checks
  have ha_eq : bGrow + (aGrow - bGrow) = aGrow := Nat.add_sub_of_le (Nat.le_of_lt hlt)
  have hbern := nat_bernoulli bGrow (aGrow - bGrow) m
  rw [ha_eq] at hbern
  have hcut_m : bGrow + mCut * (aGrow - bGrow) ≤ bGrow + m * (aGrow - bGrow) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hm_ge) bGrow
  have hcut' : u1Eig * pRate ^ 49 * bGrow < 63285 * (u0Eig + u1Eig) * qRate ^ 49 * (bGrow + m * (aGrow - bGrow)) :=
    Nat.lt_of_lt_of_le hcut (Nat.mul_le_mul_left _ hcut_m)
  have hb_pos : 0 < bGrow := by decide
  have hbm_pos : 0 < bGrow ^ m := Nat.pow_pos hb_pos
  have h1 : u1Eig * pRate ^ 49 * bGrow * bGrow ^ m <
            63285 * (u0Eig + u1Eig) * qRate ^ 49 * (bGrow + m * (aGrow - bGrow)) * bGrow ^ m :=
    Nat.mul_lt_mul_of_pos_right hcut' hbm_pos
  have h2 : 63285 * (u0Eig + u1Eig) * qRate ^ 49 * (bGrow + m * (aGrow - bGrow)) * bGrow ^ m ≤
            63285 * (u0Eig + u1Eig) * qRate ^ 49 * (aGrow ^ m * bGrow) := by
    rw [Nat.mul_assoc (63285 * (u0Eig + u1Eig) * qRate ^ 49)]
    exact Nat.mul_le_mul_left _ hbern
  have h3 := Nat.lt_of_lt_of_le h1 h2
  have h3' : u1Eig * pRate ^ 49 * bGrow ^ m < 63285 * (u0Eig + u1Eig) * qRate ^ 49 * aGrow ^ m := by
    have hL : u1Eig * pRate ^ 49 * bGrow * bGrow ^ m = (u1Eig * pRate ^ 49 * bGrow ^ m) * bGrow := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    have hR : 63285 * (u0Eig + u1Eig) * qRate ^ 49 * (aGrow ^ m * bGrow) =
              (63285 * (u0Eig + u1Eig) * qRate ^ 49 * aGrow ^ m) * bGrow := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hL, hR] at h3
    exact Nat.lt_of_mul_lt_mul_right h3
  have ha_pow : aGrow ^ m = pEig ^ m * qRate ^ (24 * m) := by
    unfold aGrow; rw [Nat.mul_pow, ← Nat.pow_mul]
  have hb_pow : bGrow ^ m = pRate ^ (24 * m) * qEig ^ m := by
    unfold bGrow; rw [Nat.mul_pow, ← Nat.pow_mul]
  rw [ha_pow, hb_pow] at h3'
  have h4 : 63285 * (u0Eig + u1Eig) * qRate ^ 49 * (pEig ^ m * qRate ^ (24 * m)) ≤
            u1Eig * qEig ^ m * chainSize (m + 1) * (qRate ^ 49 * qRate ^ (24 * m)) := by
    have hmul := Nat.mul_le_mul_right (qRate ^ 49 * qRate ^ (24 * m)) hperron
    have hle : 63285 * (u0Eig + u1Eig) * qRate ^ 49 * (pEig ^ m * qRate ^ (24 * m)) =
               63285 * (u0Eig + u1Eig) * pEig ^ m * (qRate ^ 49 * qRate ^ (24 * m)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hle]; exact hmul
  have h5 := Nat.lt_of_lt_of_le h3' h4
  have h6 : pRate ^ (24 * m + 49) < chainSize (m + 1) * qRate ^ (24 * m + 49) := by
    have hL : u1Eig * pRate ^ 49 * (pRate ^ (24 * m) * qEig ^ m) =
              pRate ^ (24 * m + 49) * (u1Eig * qEig ^ m) := by
      rw [Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hR : u1Eig * qEig ^ m * chainSize (m + 1) * (qRate ^ 49 * qRate ^ (24 * m)) =
              (chainSize (m + 1) * qRate ^ (24 * m + 49)) * (u1Eig * qEig ^ m) := by
      rw [Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hL, hR] at h5
    exact Nat.lt_of_mul_lt_mul_right h5
  have hqn_pos : 0 < qRate ^ n := Nat.pow_pos (by decide)
  have h7 := Nat.mul_lt_mul_of_pos_right h6 hqn_pos
  have h8 := Nat.lt_of_le_of_lt hrate h7
  have h8' : pRate ^ n * qRate ^ (24 * m + 49) < (chainSize (m + 1) * qRate ^ n) * qRate ^ (24 * m + 49) := by
    have hR : chainSize (m + 1) * qRate ^ (24 * m + 49) * qRate ^ n =
              (chainSize (m + 1) * qRate ^ n) * qRate ^ (24 * m + 49) := by
      simp only [Nat.mul_assoc, Nat.mul_comm]
    rw [← hR]; exact h8
  have hfinal := Nat.lt_of_mul_lt_mul_right h8'
  rw [hk_eq]
  exact hfinal

theorem perron_root_exact_bracket_and_dominance :
    let q : Nat := 1000000000000000
    let pLo : Nat := 1570659483828804
    let pHi : Nat := 1570659483828805
    let gHi : Nat := 1570593862443118
    26537 * q ^ 24 < pLo ^ 24 ∧
    (pLo ^ 24 - 26537 * q ^ 24) ^ 2 < 589290928 * q ^ 48 ∧
    26537 * q ^ 24 < pHi ^ 24 ∧
    589290928 * q ^ 48 < (pHi ^ 24 - 26537 * q ^ 24) ^ 2 ∧
    26499 * q ^ 24 < gHi ^ 24 ∧
    588663556 * q ^ 48 < (gHi ^ 24 - 26499 * q ^ 24) ^ 2 ∧
    gHi + 65621385000 < pLo := by
  decide

end C49aSunflowerCapacity
