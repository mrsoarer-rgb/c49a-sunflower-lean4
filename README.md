# Erdos-Szemeredi 3-Sunflower-Free Capacity (`C_49a > 1.570659483828804`) — Complete End-to-End Lean 4.35.0 Formalization

Complete, self-contained, zero-Mathlib Lean `v4.35.0` formalization of the Erdos-Szemeredi 3-sunflower-free capacity lower bound:

$$C_{49a} \;=\; \lim_{n \to \infty} f(n)^{1/n} \;\ge\; \bigl(26537 + \sqrt{589290928}\bigr)^{1/24} \;>\; 1.570659483828804.$$

There is **no unformalized gap and no external computational oracle**: `PalomarChallenge.lean` defines 3-sunflowers, Sperner families, strong 3-sunflower-freeness, and opposite-port counts directly on `Fin n -> Bool`, and `PalomarSolution.lean` proves all 7 target theorems end-to-end, culminating in:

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

## Formalized Target Theorems (7 End-to-End Targets, Zero Mathlib, Zero `sorry`, Zero `native_decide`)

1. `C49aSunflowerCapacity.strongly_three_sunflower_free_iff` — Exact equivalence between `StronglyThreeSunflowerFree n F` and `ThreeSunflowerFree n F ∧ IsSperner F`.
2. `C49aSunflowerCapacity.opposite_port_gluing_theorem` — General opposite-port gluing lemma (`[DEGKM1997]` Lemma 4.4) with exact 2x2 port transfer-matrix multiplication.
3. `C49aSunflowerCapacity.zero_pad_preserves_strongly_three_sunflower_free` — Monotonicity of ground-set dimension via zero-padding.
4. `C49aSunflowerCapacity.block_26_world_record` — Constructive proof of the explicit `105,858`-set strongly 3-sunflower-free Sperner block `B_26*` on `Fin 26` with exact port counts `(16036, 26537, 26537, 36748)` via `S_5 / A_5` parity conjugation and 10-box Cartesian-product decomposition.
5. `C49aSunflowerCapacity.chain_family_exact_cardinality` — For every `k >= 1`, constructive existence of a strongly 3-sunflower-free Sperner family on `24 * k + 2` points of exact cardinality `(1, 1) T^k (1, 1)^T`.
6. `C49aSunflowerCapacity.erdos_szemeredi_3sunflower_free_capacity_lower_bound` — End-to-end asymptotic capacity bound: for all sufficiently large `n`, there exists a 3-sunflower-free Sperner family on `Fin n` with `|F| > (1.570659483828804)^n`.
7. `C49aSunflowerCapacity.perron_root_exact_bracket_and_dominance` — Exact cleared-integer 15-decimal radical bracket for `(26537 + sqrt(589290928))^(1/24)` and strict dominance (`> +6.5621385e-5`) over the prior 26-point record `(26499 + sqrt(588663556))^(1/24)`.

## Local Verification

```bash
cd lean
lake build PalomarChallenge PalomarSolution
lake comparator --config=comparator.json --paranoid
```
