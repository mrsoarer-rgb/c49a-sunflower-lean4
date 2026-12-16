# Erdos-Szemeredi 3-Sunflower-Free Capacity Lower Bound (`C_49a > 1.570659483828804`) — Lean 4.35.0 Formalization

Standalone, zero-Mathlib Lean `v4.35.0` formalization of a lower bound on the Erdos-Szemeredi 3-sunflower-free capacity `C_49a`, built from an original `105,858`-set 26-point strongly 3-sunflower-free Sperner block and opposite-port chaining.

`PalomarChallenge.lean` defines 3-sunflowers, Sperner families, strong 3-sunflower-freeness, zero-padding (`padSet`), opposite-port gluing (`glueSet`, `glueList`), and chain cardinalities directly on `Fin n -> Bool`, and `PalomarSolution.lean` proves all 7 compared declarations, including:

```lean
theorem erdos_szemeredi_3sunflower_free_capacity_lower_bound :
    ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
      ∃ F : List (Fin n → Bool),
        ThreeSunflowerFree n F ∧
        IsSperner F ∧
        (1570659483828804 : Nat) ^ n < F.length * (1000000000000000 : Nat) ^ n
```

- **Author:** Reid Ryo Kawane (ORCID: [0009-0001-5616-7112](https://orcid.org/0009-0001-5616-7112))
- **Companion Zenodo Preprint & Verification Archive:** [doi:10.5281/zenodo.25244557](https://doi.org/10.5281/zenodo.25244557)
- **License:** Apache-2.0

## Scope & Comparison Context

- **Formalized in Lean:** Exact chain cardinalities `chainSize k` on `24 * k + 2` points for all `k >= 1`, the eventual family-size bound `1570659483828804^n < F.length * 1000000000000000^n` for all sufficiently large `n`, and an exact cleared-integer 15-decimal bracket for the radical `(26537 + sqrt(589290928))^(1/24)` together with a strict improvement (`> 6.5621385e-5`) over `(26499 + sqrt(588663556))^(1/24)`.
- **Informal deduction:** Because this zero-Mathlib development does not define real numbers or limits, passing from the recurrence's asymptotic growth to the exact radical capacity lower bound `C_49a = lim_{n -> ∞} f(n)^(1/n) >= (26537 + sqrt(589290928))^(1/24)` is an informal deduction.
- **Comparison value & dated standing (16 Dec 2026):** The comparison value `(26499 + sqrt(588663556))^(1/24)` (`< 1.570593862443118`) comes from Manan Gupta's `105,730`-set 26-point construction (`14 Dec 2026`, port counts `(16046, 26499, 26499, 36686)`). As of `16 Dec 2026`, stronger lower bounds on `C_49a` are listed on [`teorth/optimizationproblems` (`constants/49a.md`)](https://github.com/teorth/optimizationproblems/blob/main/constants/49a.md), including `> 1.57073277` (Uyar, `15 Dec 2026`), `> 1.57162506806634606505` (Kirschenman, `15 Dec 2026`), and `> 1.571634061627` (Du, `Dec 2026`).

## Compared Declarations (7 Targets, Zero Mathlib, Zero `sorry`, Zero `native_decide`)

1. `C49aSunflowerCapacity.strongly_three_sunflower_free_iff` — Exact equivalence between `StronglyThreeSunflowerFree n F` and `ThreeSunflowerFree n F ∧ IsSperner F`.
2. `C49aSunflowerCapacity.opposite_port_gluing_theorem` — Adaptation of Lemma 4.4 of Deuber, Erdős, Gunderson, Kostochka, and Meyer (*J. Combin. Theory Ser. A* **79** (1997), 118–132, `doi:10.1006/jcta.1997.2778`): proves that the explicitly defined glued family `glueList A B` preserves `StronglyThreeSunflowerFree` and multiplies the 2x2 port transfer matrices.
3. `C49aSunflowerCapacity.zero_pad_preserves_strongly_three_sunflower_free` — Proves that zero-padding (`F.map padSet`) preserves `StronglyThreeSunflowerFree` and exact cardinality.
4. `C49aSunflowerCapacity.block_26_construction` — Existence of the original `105,858`-set strongly 3-sunflower-free family on `Fin 26` with exact port counts `(16036, 26537, 26537, 36748)` from the companion preprint.
5. `C49aSunflowerCapacity.chain_family_exact_cardinality` — For every `k >= 1`, existence of a strongly 3-sunflower-free family on `24 * k + 2` points of exact cardinality `chainSize k = (1, 1) T^k (1, 1)^T`.
6. `C49aSunflowerCapacity.erdos_szemeredi_3sunflower_free_capacity_lower_bound` — Eventual family-size bound: for all sufficiently large `n`, there exists a 3-sunflower-free Sperner family `F` on `Fin n` with `1570659483828804^n < F.length * 1000000000000000^n`.
7. `C49aSunflowerCapacity.perron_root_exact_bracket_and_dominance` — Exact cleared-integer 15-decimal bracket for `(26537 + sqrt(589290928))^(1/24)` and strict improvement (`> 6.5621385e-5`) over Gupta's comparison value `(26499 + sqrt(588663556))^(1/24)`.

## Local Verification

```bash
cd lean
lake build PalomarChallenge PalomarSolution
lake comparator --config=comparator.json --paranoid
```
