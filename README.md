> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# Exact Induced Saturation Number of the Poset Vhat (Lean 4)

Standalone, zero-import, zero-Mathlib Lean 4.37.1 formalization proving the exact induced saturation number

`sat*(n, Vhat) = n + 2` for all `n >= 2`,

where `Vhat` is the 4-element poset consisting of a `V` (`a < b`, `a < c`, `b || c`) together with an isolated element `d` incomparable to `{a, b, c}`.

This resolves the headline conjecture of Ivan and Jaffe (October 5, 2026, `arXiv:2610.06527v1`, *"The Bounded-Linear Dichotomy Holds for all 4 Point Posets"*), which established `n / 2 + 2 <= sat*(n, Vhat) <= n + 2` and conjectured equality `sat*(n, Vhat) = n + 2`, achieving an exact `2.0x` improvement on the lower bound.

As a direct corollary of the same unified rooted-tree counting theorem (`tree_exact_count` with `OutSlots = []`), the file also formalizes `sat*(n, V) >= n + 1` for all `n >= 1` (matching Ferrara et al. 2017, `arXiv:1701.03010`).

## Main Theorems (`VHatExact.lean`)

| Theorem | Statement | Axioms |
| :--- | :--- | :--- |
| `VHatExact.isVHat_gives_embedding` | `isVHat a b c d` gives an injective order-embedding of `Vhat` | none (`0` axioms) |
| `VHatExact.upperFam_sat` | For `n >= 2`, `{empty, [n]} union {[n] \ {i} : i in [n]}` is `Vhat`-saturated of size `n + 2` | `[propext, Classical.choice, Quot.sound]` |
| `VHatExact.sat_V_ge_n_add_1` | For `n >= 1` and `V`-saturated `F`, `n + 1 <= F.length` | `[propext, Classical.choice, Quot.sound]` |
| `VHatExact.sat_VHat_ge_n_add_2` | For `n >= 2` and `Vhat`-saturated `F`, `n + 2 <= F.length` | `[propext, Classical.choice, Quot.sound]` |
| `VHatExact.sat_VHat_exact` | For `n >= 2`, `exists F, VHatSat F /\ F.length = n + 2` and `forall F, VHatSat F -> n + 2 <= F.length` | `[propext, Classical.choice, Quot.sound]` |

## Proof Outline

1. **Definitions and Upper Bound (Sections 0 to 2):** Represents subsets of `Fin n` as `SetN n := Fin n -> Bool` with finite decidable equality and cardinality `sCard`. Proves `isVHat_gives_embedding` and constructs the `Vhat`-saturated family `upperFam n` of exact size `n + 2` for all `n >= 2`.
2. **Unified Rooted-Tree Exact Count (Sections 3 to 4):** For any rooted tree `T subseteq P(root) \ {empty}` with covering-gap witnesses and external witness slots `OutSlots` (each absorbing at most one single-deletion witness per minimal element of `T`), `tree_exact_count` proves `sCard root + 1 <= T.length + OutSlots.length`. Gap witnesses are refined to minimal elements `M_r` when `|C_s \ C_{s+1}| >= 2`, and otherwise set to `C_s`. If some minimal-element witness of the bottom minimal set `M` hits a refined witness `M_r`, choosing such an `r*` with `|M_{r*}| >= |M|` minimizing the gap level `s*` ensures `C_{s*}` is an unused element of `T` and every single-deletion witness of `U* = M_{r*}` on `U* \ {r*}` avoids `C_{s*}`.
3. **V-Saturation Lower Bound (Section 5):** Applies `tree_exact_count` with `OutSlots = []` (plus the maximal-chain case when `empty in F`) to prove `sat_V_ge_n_add_1`.
4. **Width-2 Dilworth and A3-Free Case (Section 6):** Proves that every `A_3`-free family has no odd closed walk in its incomparability graph (`no_oddClosedWalk_of_a3Free`) and therefore partitions into two chains (`two_chains_of_a3Free`). Derives `a3Free_vhatSat_ge_n_add_2` for `n >= 3`.
5. **Structural Lemmas and Strengthened Count 1 (Section 7):** Formalizes the minimal-element witness lemma (`lemma_minimal_ge2`), maximal-antichain upper-set minimizer (`lemma_antichain`, `upper_a3Free`), unique-parent lemma (`lemma_size3`), rooted-tree property (`lemma_forest_tree`, `lemma_forest_upper_a3Free`), covering-gap witness lemma (`lemma_count2`), and strengthened `lemma_count1_strong`: in Case 3, `R` cannot lie in `C_Y`, so `R in T_a` for some `a in A \ {Abar}`, placing `P_i = S in T_a \ {a}` disjoint from `{Y} union (A \ {Abar})` and giving `|F \ ({empty} union T_Abar)| >= (n - |Abar|) + (1 + |A'|)`.
6. **Inseparable Cases and Separable Induction (Section 8):** Combines `tree_exact_count` and `lemma_count1_strong` in `inseparable_cfg_ge_n_add_2` (covering both `|S| = 2` and `|S| = 1` with `N != [n]`), reduces `|S| = 1` with `N = [n]` to `sat_V_ge_n_add_1`, proves base cases `n = 1` (`>= 2`) and `n = 2` (`>= 4`), and closes all `n >= 2` by strong induction along any separator `S` (using `sat*(1, Vhat) >= 2` and `sat*(m, Vhat) >= m + 2` for `m >= 2`).

## Prior Art

- Ferrara, Kay, Kramer, Martin, Reiniger, Smith, and Sullivan (2017), *"The saturation number of induced subposets of the Boolean lattice"*, `arXiv:1701.03010` (`sat*(n, V) = n + 1`).
- Freschi, Piga, Sharifzadeh, and Treglown (2022/2023), *"The induced saturation problem for posets"*, `arXiv:2207.03974` (`2 * sqrt(n)` lower bound).
- Ivan and Jaffe (2026), *"The Bounded-Linear Dichotomy Holds for all 4 Point Posets"*, `arXiv:2610.06527v1` (`n / 2 + 2 <= sat*(n, Vhat) <= n + 2`, conjecturing `sat*(n, Vhat) = n + 2`).

## Verification

Tested with Lean `4.37.1` (zero imports, zero Mathlib, zero Std, zero `sorry`, zero `native_decide`, zero `set_option`):

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false VHatExact.lean
```

Expected result: exit code `0`, `0` errors, `0` warnings, and `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]` (`isVHat_gives_embedding` uses `0` axioms).

Integrity checksums are recorded in `SHA256SUMS.txt`:

```sh
shasum -a 256 -c SHA256SUMS.txt
```

## Author and License

Author: Jarett Dunn (@staccoverflow)
License: MIT (see `LICENSE`).
