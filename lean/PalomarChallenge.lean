/-
  PalomarChallenge.lean
  Standalone zero-Mathlib Lean 4.35.0 formal challenge specifying the end-to-end
  Erdos-Szemeredi 3-sunflower-free capacity lower bound (C_49a):

      C_49a  >=  (26537 + sqrt(589290928))^(1/24)  >  1.570659483828804.

  Every mathematical concept (3-sunflower, Sperner antichain, strongly
  3-sunflower-free family, opposite-port gluing, and asymptotic capacity lower
  bound on Fin n -> Bool) is defined from first principles with zero imports.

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

/-- Exact right-port totals `(x_k, y_k)` after chaining `k` copies of the 26-point
    block `B_26*` with port counts `(N_00, N_01, N_10, N_11) = (16036, 26537, 26537, 36748)`.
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

/-- Opposite-port gluing (Deuber-Erdos-Gunderson-Kostochka-Meyer Lemma 4.4):
    gluing two strongly 3-sunflower-free families at opposite ports preserves
    strong 3-sunflower-freeness and multiplies their port transfer matrices. -/
theorem opposite_port_gluing_theorem (m n : Nat)
    (A : List (Fin (m + 2) → Bool)) (B : List (Fin (n + 2) → Bool))
    (hA : StronglyThreeSunflowerFree (m + 2) A)
    (hB : StronglyThreeSunflowerFree (n + 2) B) :
    ∃ C : List (Fin (m + n + 2) → Bool),
      StronglyThreeSunflowerFree (m + n + 2) C ∧
      portCount C false false =
        portCount A false false * portCount B true false +
        portCount A false true * portCount B false false ∧
      portCount C false true =
        portCount A false false * portCount B true true +
        portCount A false true * portCount B false true ∧
      portCount C true false =
        portCount A true false * portCount B true false +
        portCount A true true * portCount B false false ∧
      portCount C true true =
        portCount A true false * portCount B true true +
        portCount A true true * portCount B false true ∧
      C.length =
        portCount C false false + portCount C false true +
        portCount C true false + portCount C true true := by
  sorry

/-- Zero-padding a strongly 3-sunflower-free family to a larger ground set
    preserves strong 3-sunflower-freeness and exact cardinality. -/
theorem zero_pad_preserves_strongly_three_sunflower_free (m n : Nat) (hmn : m ≤ n)
    (F : List (Fin m → Bool)) (hF : StronglyThreeSunflowerFree m F) :
    ∃ G : List (Fin n → Bool),
      StronglyThreeSunflowerFree n G ∧ G.length = F.length := by
  sorry

/-- Explicit 26-point world-record block B_26* (105,858 sets) obtained by the
    S_5 / A_5 parity-conjugation augmentation of the 104,866-set scaffold. -/
theorem block_26_world_record :
    ∃ F : List (Fin 26 → Bool),
      StronglyThreeSunflowerFree 26 F ∧
      F.length = 105858 ∧
      portCount F false false = 16036 ∧
      portCount F false true = 26537 ∧
      portCount F true false = 26537 ∧
      portCount F true true = 36748 := by
  sorry

/-- For every k >= 1, opposite-port chaining yields a strongly 3-sunflower-free
    family on 24 * k + 2 points of exact cardinality `chainSize k`. -/
theorem chain_family_exact_cardinality (k : Nat) (hk : 1 ≤ k) :
    ∃ F : List (Fin (24 * k + 2) → Bool),
      StronglyThreeSunflowerFree (24 * k + 2) F ∧ F.length = chainSize k := by
  sorry

/-- Main end-to-end world-record theorem for the Erdos-Szemeredi
    3-sunflower-free capacity: for all sufficiently large n, there exists a
    3-sunflower-free Sperner family F on Fin n with |F| > (1.570659483828804)^n. -/
theorem erdos_szemeredi_3sunflower_free_capacity_lower_bound :
    ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
      ∃ F : List (Fin n → Bool),
        ThreeSunflowerFree n F ∧
        IsSperner F ∧
        (1570659483828804 : Nat) ^ n < F.length * (1000000000000000 : Nat) ^ n := by
  sorry

/-- Exact cleared-integer 15-decimal radical bracket for the Perron capacity
    (26537 + sqrt(589290928))^(1/24) and strict dominance over the prior
    26-point record (26499 + sqrt(588663556))^(1/24) (< 1.570593862443118). -/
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
