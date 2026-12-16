/-
  PalomarChallenge.lean
  Standalone zero-Mathlib Lean 4.35.0 formal challenge for the Erdos-Szemeredi
  3-sunflower-free capacity lower bound (C_49a > 1.570659483828804).

  Every mathematical concept used in the compared declarations (3-sunflower,
  Sperner antichain, strongly 3-sunflower-free family, zero-padding,
  opposite-port gluing, chain cardinalities, and cleared-integer radical
  brackets) is defined from first principles on Fin n -> Bool with zero imports.

  Note on scope: the compared Lean declarations prove exact chain cardinalities
  on 24 * k + 2 points, an eventual family-size bound at base
  1570659483828804 / 10^15, and an exact integer bracket for
  (26537 + sqrt(589290928))^(1/24). Passing from the recurrence's asymptotic
  growth to the exact real radical capacity bound C_49a >= (26537 + sqrt(589290928))^(1/24)
  is an informal deduction outside this zero-Mathlib development.

  Companion Zenodo archive: https://doi.org/10.5281/zenodo.25244557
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

/-- Strong 3-sunflower-freeness is equivalent to being both 3-sunflower-free
    and Sperner. -/
theorem strongly_three_sunflower_free_iff (n : Nat) (F : List (Fin n → Bool)) :
    StronglyThreeSunflowerFree n F ↔ ThreeSunflowerFree n F ∧ IsSperner F := by
  sorry

/-- Opposite-port gluing (adapting Lemma 4.4 of Deuber, Erdős, Gunderson,
    Kostochka, and Meyer, 1997): the explicitly glued family `glueList A B`
    preserves strong 3-sunflower-freeness and multiplies the 2x2 port transfer matrices. -/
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
  sorry

/-- Zero-padding a strongly 3-sunflower-free family to a larger ground set
    preserves strong 3-sunflower-freeness and exact cardinality. -/
theorem zero_pad_preserves_strongly_three_sunflower_free (m n : Nat) (hmn : m ≤ n)
    (F : List (Fin m → Bool)) (hF : StronglyThreeSunflowerFree m F) :
    StronglyThreeSunflowerFree n (F.map (padSet (n := n))) ∧
    (F.map (padSet (n := n))).length = F.length := by
  sorry

/-- Existence of a 105,858-set strongly 3-sunflower-free family on `Fin 26`
    with exact port counts `(16036, 26537, 26537, 36748)`. -/
theorem block_26_construction :
    ∃ F : List (Fin 26 → Bool),
      StronglyThreeSunflowerFree 26 F ∧
      F.length = 105858 ∧
      portCount F false false = 16036 ∧
      portCount F false true = 26537 ∧
      portCount F true false = 26537 ∧
      portCount F true true = 36748 := by
  sorry

/-- For every `k ≥ 1`, opposite-port chaining yields a strongly 3-sunflower-free
    family on `24 * k + 2` points of exact cardinality `chainSize k`. -/
theorem chain_family_exact_cardinality (k : Nat) (hk : 1 ≤ k) :
    ∃ F : List (Fin (24 * k + 2) → Bool),
      StronglyThreeSunflowerFree (24 * k + 2) F ∧ F.length = chainSize k := by
  sorry

/-- Eventual family-size lower bound at base `1570659483828804 / 10^15`:
    for all sufficiently large `n`, there exists a 3-sunflower-free Sperner
    family `F` on `Fin n` with `1570659483828804^n < |F| * 1000000000000000^n`. -/
theorem erdos_szemeredi_3sunflower_free_capacity_lower_bound :
    ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
      ∃ F : List (Fin n → Bool),
        ThreeSunflowerFree n F ∧
        IsSperner F ∧
        (1570659483828804 : Nat) ^ n < F.length * (1000000000000000 : Nat) ^ n := by
  sorry

/-- Exact cleared-integer 15-decimal bracket for the radical
    `(26537 + sqrt(589290928))^(1/24)` and strict improvement (`> 6.5621385e-5`)
    over the comparison value `(26499 + sqrt(588663556))^(1/24)` (`< 1.570593862443118`)
    from Gupta's 26-point construction (14 Dec 2026). -/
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
  sorry

end C49aSunflowerCapacity
