# Artin–Schreier Non-Covering in Families and the Model Theory of the Perfect Hull of `𝔽_p((t))`

**Author:** Mariana Vicaría  
**Toolchain:** Lean `v4.36.0` / Mathlib4 `v4.36.0` (`autoImplicit = false`, `relaxedAutoImplicit = false`)

Self-contained Lean 4 formalization of the model-completeness and decidability of the perfect hull of `𝔽_p((t))`, its completion `F̂_0`, the relative algebraic closure `K_alg`, the quotient ring `R_1 = 𝒪_{F_0}/(t)`, and (via Kartas's tilting reduction) `ℚ_p(p^{1/p^∞})` and `ℚ_p(ζ_{p^∞})`.

## Build & Verify

```bash
lake exe cache get
lake build
```

Verify kernel axiom usage on all 8 flagship theorems:

```bash
lake env lean --stdin <<'EOF'
import MVLean
open MVLean.Research.PerfectHullMonograph
#print axioms theorem_1_1_main
#print axioms corollary_1_2_decidable_F0_t
#print axioms corollary_1_2_decidable_F0_val
#print axioms corollary_1_2_decidable_F0_hat
#print axioms corollary_1_2_decidable_Kalg
#print axioms corollary_1_2_decidable_R1
#print axioms corollary_1_2_decidable_Qp_perfectoid
#print axioms corollary_1_2_decidable_Qp_cyclotomic
EOF
```

All 8 theorems depend strictly on `[propext, Classical.choice, Quot.sound]`, with **0 `sorry`**, **0 `admit`**, **0 custom global `axiom`**, **0 `native_decide`**, and **0 `unsafe`** across all 38 `.lean` files.

## Flagship Theorems (`MVLean/Research/PerfectHullMonograph.lean`)

- **`theorem_1_1_main`**: The explicit `ℒ_{1v}`-theory `T_mc` is recursively enumerable, model-complete, complete, decidable, admits the elementary chain `K_alg ⪯ F_0 ⪯ F̂_0`, and axiomatizes `Th_{ℒ_{1v}}(F_0, t) = Th_{ℒ_{1v}}(F̂_0, t) = Th_{ℒ_{1v}}(K_alg, t)`.
- **`corollary_1_2_decidable_F0_t`**, **`corollary_1_2_decidable_F0_val`**, **`corollary_1_2_decidable_F0_hat`**, **`corollary_1_2_decidable_Kalg`**, **`corollary_1_2_decidable_R1`**: Decidability of the equal-characteristic-`p` theories (requiring zero mixed-characteristic Kartas hypothesis).
- **`corollary_1_2_decidable_Qp_perfectoid`**: Decidability of `Th_{ℒ_val^pure}(ℚ_p(p^{1/p^∞}))` (adds only `KartasSyntacticTransferHypothesis p`).
- **`corollary_1_2_decidable_Qp_cyclotomic`**: Decidability of `Th_{ℒ_val^pure}(ℚ_p(ζ_{p^∞}))` (adds only `KartasCyclotomicTransferHypothesis p`).

## Repository Structure (38 Lean Files)

- `MVLean.lean` — Root target importing `MVLean.Research.PerfectHullMonograph`.
- `MVLean/Research/PerfectHullMonograph.lean` — Top-level entry point and flagship theorems.
- `MVLean/Research/PerfectHullMonograph/Section{2..8}_*.lean` & `V7Compaction.lean` — Main monograph formalization (Sections 2–8 and unified weighted-chart / cocycle-lock / Cramer / Krasner simplifications).
- `MVLean/Research/PerfectHullMonograph/ExternalLiterature.lean` & `ExternalLit/*.lean` — Unconditional formalizations of Robinson (1956) `ACVF_{p,p}` completeness, Tate (1968) `(R6)` + Schmid–Witt, Deligne/Sharif–Woodcock/Adamczewski–Bell effective char-`p` diagonals, Berkovich Type-II valuations, Serre Cartier + Mayer–Vietoris cohomology & base change, Gödel (1929) completeness, concrete `K_alg ⊆ F_0 ⊆ F̂_0` & `R_1`, and Fontaine–Wintenberger tilting for both `ℚ_p(p^{1/p^∞})` and `ℚ_p(ζ_{p^∞})`.
- `MVLean/Algebra/`, `MVLean/ModelTheory/`, `MVLean/Research/{LaurentDecidability,MixedCharEI}/` — Exact supporting helper closure (13 files).

## Explicit Typed Hypotheses (Zero Global Axioms)

Every external theorem listed above is proved unconditionally inside `ExternalLit/`. The flagship theorems take as explicit typed parameters only:
- `FineModuliStackHypothesis p` (`g ≥ 1` rigidified Deligne–Mumford moduli stack of stable curves),
- the scheme-theoretic syntax/atlas realization bridges (`G4Syntax`/`G4Semantics`/`EffectiveAtlasSearch`/`G4AnalyticRealization`/`G4DenseTransfer`, `EtaleGaloisTwistInput`, `CurveFibrationAtlasInput`), and
- for Corollary 1.2(3) only, `KartasSyntacticTransferHypothesis p` (Kummer case) or `KartasCyclotomicTransferHypothesis p` (cyclotomic case).
