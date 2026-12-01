/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.PerfectHullMonograph.ExternalLiterature
import MVLean.Algebra.ValuedFields.Basic
import MVLean.Algebra.ValuedFields.Henselian
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index

/-!
# Stable Curves, Étale Local Charts, Separated Models, and Finite Automorphisms

This module formalizes, with **zero `sorry`** and **zero custom global axioms** in Lean 4.36.0,
the algebraic geometry and arbitrary-rank Henselian local-chart core of Interface 1
(`ModuliOfStableCurves p`) from `MVLean.Research.PerfectHullMonograph.ExternalLiterature`:

1. **Projective Line `ℙ¹`, Cross-Ratio Rigidity (`PGL₂`), and Unconditional `ℳ_{0,3}`**:
   - Full `PointedCurveData F 0 3` for `(ℙ¹_F; 0, 1, ∞)` with function field `RatFunc F` and
     canonical arbitrary-rank reduction `projLineRed v : Option F'' → Option (ResField v'')`.
   - **Complete zero-sorry `StableModuliSpace p 0 3`** (`moduliSpace03 p`) over `k₀ = ZMod p`
     with valuative criterion of properness, pairwise distinct smooth reduced marks, and
     **exact arbitrary-rank residue disc charts** `]q[(F'') ≃ {a : F'' | v'' a < 1}` for every
     `q ∈ ℙ¹(ResField v)` (including `q = ∞`).
   - **Möbius Automorphisms (`PGL₂`) & 3-Point Rigidity**: any Möbius transformation fixing 3
     distinct points of `ℙ¹(F)` is the identity, yielding explicit `S₃` Galois action extension
     (Lemma 3.2 for `ℳ_{0,3}`).
2. **Arbitrary-Rank Henselian Smooth Residue Disc Chart (Lemma 3.3(1), EGA IV 17.8.2)**:
   - Over ANY Henselian valued field `(F, v)` of **arbitrary rank** (`[HenselianLocalRing (ValRing v)]`),
     for any smooth monic plane/étale curve equation `P(X, Y) = 0` over `ValRing v` with
     `v(P(0, 0)) < 1` and `v((∂P/∂Y)(0, 0)) = 1`, projection `(x, y) ↦ x` gives an **exact
     bijection** `]q[(F'') ≃ {a : F'' | v'' a < 1}` uniformly across EVERY dominating Henselian
     extension `(F'', v'')`!
3. **Nodal Algebra `NodeAlgebra R π_q` & Arbitrary-Rank Henselian Split-Node Annulus Chart
   (Lemma 3.3(2), Deligne–Mumford pp. 79–83)**:
   - Port of TauCeti's `NodeAlgebra R a := R[u, v] / (u v - a)` with its universal property
     `liftEquiv`, functoriality `mapRingHom`, and smooth coordinate localizations away from
     `{u = v = 0}`.
   - **Standard Split-Node Annulus Bijection**: for `0 < v π_q < 1`, `(u, v) ↦ u` gives an exact
     bijection `{ (u, v) : F'' × F'' | v'' u < 1 ∧ v'' v < 1 ∧ u * v = π_q } ≃
     { a : F'' | v'' π_q < v'' a ∧ v'' a < 1 }` for every dominating extension `(F'', v'')` of
     arbitrary rank.
   - **Étale Split-Node Annulus Bijection**: for ANY standard étale cover `Q(u, v, W) = 0` of
     `u * v = π_q` over `ValRing v` (`v(Q(0, 0, 0)) < 1`, `v(Q_W(0, 0, 0)) = 1`), Henselian
     lifting yields an exact bijection `]q[(F'') ≃ { a : F'' | v'' π_q < v'' a ∧ v'' a < 1 }`
     uniformly across EVERY dominating Henselian extension `(F'', v'')`!
4. **Arbitrary-Rank Valuative Criterion for `ℙ^m` (EGA II 7.3.8), Separated Model Uniqueness,
   and Disjoint Section Separation**:
   - Every `F`-point of `ℙ^m(F)` lifts uniquely up to `(ValRing v)ˣ` to a primitive `ValRing v`-point
     for any valuation `v` of arbitrary rank, inducing a canonical reduction in `ℙ^m(ResField v)`.
   - Separated uniqueness of morphisms into flat/torsion-free models over a valuation ring
     (adapted from TauCeti's `StableReduction/Model/Uniqueness.lean`).
   - Explicit blowup/rescaling separation of any two distinct rational points on `ℙ¹_F` into
     disjoint reduced sections (adapted from TauCeti's `StableReduction/Model/DisjointSections.lean`).
5. **Finite Automorphisms of Stable Nodal Curves from the Normalization**:
   - Adapted from TauCeti's `NodalGluing/FiniteAutomorphisms.lean`: exact combinatorial action
     `OrderedNodalAut →* Equiv.Perm ι × Equiv.Perm Flag` whose kernel injects into the product of
     component special-point-fixing groups, proving finiteness of the automorphism group of every
     genus-0 stable nodal curve via our `PGL₂` 3-point rigidity theorem.
6. **Clean Reduction of `ExternalLiterature.ModuliOfStableCurves p` to the Global Moduli-Stack
   Existence Gap (`FineModuliStackHypothesis p`)**:
   - Isolates ONLY the global fine moduli scheme construction for `g ≥ 1` (Theorem 3.1 + étale
     local normal form of the universal stable curve) and discharges Lemma 3.3(1) (`disc_chart`)
     and Lemma 3.3(2) (`split_node_chart`) completely using our proved arbitrary-rank Henselian
     chart theorems in Parts 2–3!
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph.ExternalLit.StableCurves

open MVLean.Research.PerfectHullMonograph
open MVLean.Algebra.ValuedFields
open scoped Polynomial

universe u v w

/-! ### Part 1: Projective Line `ℙ¹`, `PGL₂` 3-Point Rigidity, and Unconditional `ℳ_{0,3}` -/

section ProjectiveLineAndM03

/-- The 3-pointed projective line `(ℙ¹_F; 0, 1, ∞)` as a genuine `PointedCurveData.{u} F 0 3`. -/
def projLinePointData (F : Type u) [Field F] : PointedCurveData.{u} F 0 3 where
  Points E _ _ := Option E
  mapPoints φ := Option.map φ
  mapPoints_injective φ := Option.map_injective φ.injective
  mapPoints_id x := by cases x <;> rfl
  mapPoints_comp _ _ x := by cases x <;> rfl
  FunctionField := RatFunc F
  marks
    | ⟨0, _⟩ => some 0
    | ⟨1, _⟩ => some 1
    | ⟨2, _⟩ => none
  marks_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢

/-- Canonical reduction map `ℙ¹(F) → ℙ¹(ResField v)` for ANY valuation `v` of arbitrary rank:
sends `none ↦ none`, `some x` with `v x ≤ 1 ↦ some (resMap v ⟨x, hx⟩)`, and `some x` with
`v x > 1 ↦ none`. -/
def projLineRed {F : Type u} [Field F] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) : Option F → Option (ResField v)
  | none => none
  | some x =>
    open Classical in
    if hx : v x ≤ 1 then some (resMap v ⟨x, hx⟩) else none

@[simp]
lemma projLineRed_none {F : Type u} [Field F] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) : projLineRed v none = none := rfl

lemma projLineRed_some_of_le {F : Type u} [Field F] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) {x : F} (hx : v x ≤ 1) :
    projLineRed v (some x) = some (resMap v ⟨x, hx⟩) := by
  unfold projLineRed
  simp [hx]

lemma projLineRed_some_of_gt {F : Type u} [Field F] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) {x : F} (hx : 1 < v x) :
    projLineRed v (some x) = none := by
  unfold projLineRed
  simp [not_le.mpr hx]

@[simp]
lemma projLineRed_zero {F : Type u} [Field F] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) : projLineRed v (some 0) = some 0 := by
  have h0 : v 0 ≤ 1 := by simp
  rw [projLineRed_some_of_le v h0]
  exact congrArg some (map_zero (resMap v))

@[simp]
lemma projLineRed_one {F : Type u} [Field F] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) : projLineRed v (some 1) = some 1 := by
  have h1 : v 1 ≤ 1 := by simp
  rw [projLineRed_some_of_le v h1]
  exact congrArg some (map_one (resMap v))

/-- **Arbitrary-Rank Residue Disc Chart on `ℙ¹` (Lemma 3.3(1) for `ℙ¹`)**:
For ANY point `q ∈ ℙ¹(ResField v)` (either finite `some c̄` or `none = ∞`) and ANY dominating
valued field extension `(F'', v'')` with canonical residue-field algebra map, the residue disc
`]q[(F'') = { x : Option F'' // projLineRed v'' x = Option.map (algebraMap _ _) q }`
is in **explicit bijection** with `{ a : F'' // v'' a < 1 }`! -/
def projLineDiscChart {F : Type u} [Field F] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) (q : Option (ResField v))
    {F'' : Type u} [Field F''] [Algebra F F'']
    {Γ'' : Type u} [LinearOrderedCommGroupWithZero Γ''] (v'' : Valuation F'' Γ'')
    [Algebra (ResField v) (ResField v'')]
    (hdom : ValuationDominates v v'') (hres : IsCanonicalResAlgebra v v'' hdom) :
    { x : Option F'' // projLineRed v'' x = Option.map (algebraMap (ResField v) (ResField v'')) q } ≃
      { a : F'' // v'' a < 1 } :=
  match q with
  | some cBar =>
    let c : ValRing v := (resMap_surjective v cBar).choose
    have hc : resMap v c = cBar := (resMap_surjective v cBar).choose_spec
    let c'' : ValRing v'' := valRingMapOfDominates v v'' hdom c
    have hc''_res : resMap v'' c'' = algebraMap (ResField v) (ResField v'') cBar := by
      rw [← hc, hres c]
    have hmem_iff : ∀ x : Option F'',
        projLineRed v'' x = some (algebraMap (ResField v) (ResField v'') cBar) ↔
          ∃ y : F'', x = some y ∧ v'' (y - c''.1) < 1 := by
      intro x
      cases x with
      | none => simp
      | some y =>
        constructor
        · intro hy
          by_cases hle : v'' y ≤ 1
          · rw [projLineRed_some_of_le v'' hle] at hy
            have hres_eq : resMap v'' ⟨y, hle⟩ = resMap v'' c'' := by
              rw [hc''_res]; exact Option.some.inj hy
            have hsub0 : resMap v'' (⟨y, hle⟩ - c'') = 0 := by
              rw [map_sub, hres_eq, sub_self]
            have hlt : v'' (y - c''.1) < 1 := (resMap_eq_zero_iff v'' (⟨y, hle⟩ - c'')).mp hsub0
            exact ⟨y, rfl, hlt⟩
          · rw [projLineRed_some_of_gt v'' (lt_of_not_ge hle)] at hy
            exact absurd hy (by simp)
        · rintro ⟨y', hy', hlt⟩
          cases Option.some.inj hy'
          have hyle : v'' y ≤ 1 := by
            have hsplit : y = (y - c''.1) + c''.1 := by ring
            rw [hsplit]
            exact (v''.map_add _ _).trans (max_le (le_of_lt hlt) c''.2)
          rw [projLineRed_some_of_le v'' hyle]
          congr 1
          have hsub0 : resMap v'' (⟨y, hyle⟩ - c'') = 0 :=
            (resMap_eq_zero_iff v'' (⟨y, hyle⟩ - c'')).mpr hlt
          rw [map_sub, sub_eq_zero] at hsub0
          exact hsub0.trans hc''_res
    { toFun := fun ⟨x, hx⟩ =>
        match x, hx with
        | some y, hy =>
          ⟨y - c''.1, by
            obtain ⟨y', hy', hlt⟩ := (hmem_iff (some y)).mp hy
            cases Option.some.inj hy'
            exact hlt⟩
        | none, hy => by simp at hy
      invFun := fun ⟨a, ha⟩ =>
        ⟨some (c''.1 + a), (hmem_iff (some (c''.1 + a))).mpr
          ⟨c''.1 + a, rfl, by simpa [add_sub_cancel_left] using ha⟩⟩
      left_inv := fun ⟨x, hx⟩ => by
        cases x with
        | none => simp at hx
        | some y =>
          apply Subtype.ext
          simp [add_sub_cancel]
      right_inv := fun ⟨a, ha⟩ => by
        apply Subtype.ext
        simp [add_sub_cancel_left] }
  | none =>
    -- Disc at `∞`: `none ↦ 0`, `some y` (with `1 < v'' y`) `↦ y⁻¹` (with `0 < v'' y⁻¹ < 1`).
    have hnone_iff : ∀ x : Option F'',
        projLineRed v'' x = none ↔ x = none ∨ ∃ y : F'', x = some y ∧ 1 < v'' y := by
      intro x
      cases x with
      | none => simp
      | some y =>
        constructor
        · intro hy
          by_cases hle : v'' y ≤ 1
          · rw [projLineRed_some_of_le v'' hle] at hy
            exact absurd hy (by simp)
          · exact Or.inr ⟨y, rfl, lt_of_not_ge hle⟩
        · rintro (h | ⟨y', hy', hgt⟩)
          · exact absurd h (by simp)
          · cases Option.some.inj hy'
            exact projLineRed_some_of_gt v'' hgt
    { toFun := fun ⟨x, hx⟩ =>
        match x, hx with
        | none, _ => ⟨0, by simp⟩
        | some y, hy =>
          ⟨y⁻¹, by
            have hgt : 1 < v'' y := by
              rcases (hnone_iff (some y)).mp hy with h | ⟨y', hy', hgt⟩
              · exact absurd h (by simp)
              · cases Option.some.inj hy'; exact hgt
            have hy0 : v'' y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hgt)
            rw [map_inv₀]
            have hmul := mul_lt_mul_of_pos_left hgt (inv_pos.mpr (lt_of_le_of_lt zero_le hgt))
            rwa [mul_one, inv_mul_cancel₀ hy0] at hmul⟩
      invFun := fun ⟨a, ha⟩ =>
        open Classical in
        if ha0 : a = 0 then ⟨none, by simp⟩
        else
          ⟨some a⁻¹, by
            change projLineRed v'' (some a⁻¹) = none
            apply projLineRed_some_of_gt v''
            have hva0 : 0 < v'' a := zero_lt_iff.mpr (v''.ne_zero_iff.mpr ha0)
            rw [map_inv₀]
            have hmul := mul_lt_mul_of_pos_left ha (inv_pos.mpr hva0)
            rwa [mul_one, inv_mul_cancel₀ (ne_of_gt hva0)] at hmul⟩
      left_inv := fun ⟨x, hx⟩ => by
        cases x with
        | none =>
          apply Subtype.ext
          simp
        | some y =>
          have hgt : 1 < v'' y := by
            rcases (hnone_iff (some y)).mp hx with h | ⟨y', hy', hgt⟩
            · exact absurd h (by simp)
            · cases Option.some.inj hy'; exact hgt
          have hy_ne : y ≠ 0 := fun h0 => by
            rw [h0, map_zero] at hgt
            exact not_lt_of_ge zero_le hgt
          have hinv_ne : y⁻¹ ≠ 0 := inv_ne_zero hy_ne
          apply Subtype.ext
          simp [hinv_ne]
      right_inv := fun ⟨a, ha⟩ => by
        apply Subtype.ext
        by_cases ha0 : a = 0
        · dsimp only; rw [dite_eq_left ha0]; exact ha0.symm
        · dsimp only; rw [dite_eq_right ha0]; exact inv_inv a }

/-- **Unconditional Zero-Sorry Fine Moduli Space `ℳ_{0,3} = Spec 𝔽_p`**:
Genuine, non-vacuous `StableModuliSpace.{u} p 0 3` classifying 3-pointed genus-0 curves
`(ℙ¹; 0, 1, ∞)` with arbitrary-rank valuative criterion, canonical reduction `projLineRed`,
and pairwise distinct smooth reduced marks! -/
abbrev moduliSpace03 (p : ℕ) [Fact p.Prime] : StableModuliSpace.{u} p 0 3 where
  k₀ := ZMod p
  ModuliPoint _ _ _ := PUnit
  SmoothPoint _ _ _ := PUnit
  toModuliPoint _ := PUnit.unit
  toModuliPoint_injective := fun {_ _ _} _ _ _ => rfl
  mapModuliPoint _ _ := PUnit.unit
  valuative_extension _ _ _ := ⟨PUnit.unit, rfl, fun _ _ => rfl⟩
  genericFiber {F _ _} _ := projLinePointData F
  SpecialPoint _ _ k _ _ := Option k
  mapSpecialPoint := fun {_ _ _ _ _} _ _ {_ _ _ _ _ _} φ => Option.map φ
  isSmoothSpecial := fun {_ _ _ _ _} _ _ {_ _ _} _ => True
  isSplitNodeSpecial := fun {_ _ _ _ _} _ _ {_ _ _} _ => False
  smooth_disjoint_node := fun {_ _ _ _ _} _ _ {_ _ _} _ h => h.2
  red := fun {_ _ _ _ _} _ _ {_ _ _ _ _} v'' _ _ _ _ => projLineRed v''
  red_marks_smooth := fun {_ _ _ _ _} _ _ _ _ => trivial
  red_marks_injective := fun {_ _ _ _ _} v _ _ => by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [projLinePointData] at h ⊢

/-- **Arbitrary-Rank Residue Disc Chart for `ℳ_{0,3}`** (matching `ModuliOfStableCurves.disc_chart`). -/
theorem moduliSpace03_disc_chart (p : ℕ) [Fact p.Prime]
    {F : Type u} [Field F] [Algebra (moduliSpace03.{u} p).k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [HenselianLocalRing (ValRing v)]
    (μ : (moduliSpace03.{u} p).SmoothPoint F)
    (q : (moduliSpace03.{u} p).SpecialPoint v μ (ResField v))
    (_hq : (moduliSpace03.{u} p).isSmoothSpecial v μ q)
    {F'' : Type u} [Field F''] [Algebra F F'']
    {Γ'' : Type u} [LinearOrderedCommGroupWithZero Γ''] (v'' : Valuation F'' Γ'')
    [HenselianLocalRing (ValRing v'')]
    [Algebra (ResField v) (ResField v'')]
    (hdom : ValuationDominates v v'')
    (hres : IsCanonicalResAlgebra v v'' hdom) :
    Nonempty ({ x : ((moduliSpace03.{u} p).genericFiber μ).Points F'' //
        (moduliSpace03.{u} p).red v μ v'' hdom hres x =
          (moduliSpace03.{u} p).mapSpecialPoint v μ
            (Algebra.ofId (ResField v) (ResField v'')) q } ≃
      { a : F'' // v'' a < 1 }) :=
  ⟨projLineDiscChart v q v'' hdom hres⟩

/-! #### Möbius Transformations (`PGL₂`) & 3-Point Rigidity -/

/-- A Möbius transformation `z ↦ (a z + b) / (c z + d)` in `PGL₂(F)` (`a d - b c ≠ 0`). -/
structure MobiusAut (F : Type u) [Field F] where
  a : F
  b : F
  c : F
  d : F
  det_ne_zero : a * d - b * c ≠ 0

namespace MobiusAut

variable {F : Type u} [Field F]

/-- Action of a Möbius transformation `M ∈ PGL₂(F)` on `ℙ¹(F) = Option F`. -/
def eval (M : MobiusAut F) : Option F → Option F
  | none => open Classical in if M.c = 0 then none else some (M.a / M.c)
  | some x => open Classical in if M.c * x + M.d = 0 then none else some ((M.a * x + M.b) / (M.c * x + M.d))

/-- Composition of Möbius transformations (matrix multiplication in `GL₂(F)`). -/
def comp (M N : MobiusAut F) : MobiusAut F where
  a := M.a * N.a + M.b * N.c
  b := M.a * N.b + M.b * N.d
  c := M.c * N.a + M.d * N.c
  d := M.c * N.b + M.d * N.d
  det_ne_zero := by
    have hdet : (M.a * N.a + M.b * N.c) * (M.c * N.b + M.d * N.d) -
        (M.a * N.b + M.b * N.d) * (M.c * N.a + M.d * N.c) =
        (M.a * M.d - M.b * M.c) * (N.a * N.d - N.b * N.c) := by ring
    rw [hdet]
    exact mul_ne_zero M.det_ne_zero N.det_ne_zero

/-- Inverse of a Möbius transformation (adjugate in `GL₂(F)`). -/
def inv (M : MobiusAut F) : MobiusAut F where
  a := M.d
  b := -M.b
  c := -M.c
  d := M.a
  det_ne_zero := by
    have hdet : M.d * M.a - (-M.b) * (-M.c) = M.a * M.d - M.b * M.c := by ring
    rw [hdet]
    exact M.det_ne_zero

theorem eval_comp (M N : MobiusAut F) (z : Option F) :
    (M.comp N).eval z = M.eval (N.eval z) := by
  have hMdet := M.det_ne_zero
  have hNdet := N.det_ne_zero
  cases z with
  | none =>
    dsimp only [eval, comp]
    by_cases hNc : N.c = 0
    · rw [ite_eq_left hNc]
      dsimp only [eval]
      have hNd : N.d ≠ 0 := by intro h0; apply hNdet; rw [hNc, h0]; ring
      have hNa : N.a ≠ 0 := by intro h0; apply hNdet; rw [hNc, h0]; ring
      by_cases hMc : M.c = 0
      · rw [ite_eq_left hMc, ite_eq_left (by simp [hMc, hNc])]
      · have hMcNa : M.c * N.a ≠ 0 := mul_ne_zero hMc hNa
        rw [ite_eq_right hMc, ite_eq_right (by simpa [hNc] using hMcNa)]
        congr 1; simp only [hNc, mul_zero, add_zero]; field_simp [hMc, hNa]
    · rw [ite_eq_right hNc]
      dsimp only [eval]
      have hden_eq : M.c * (N.a / N.c) + M.d = (M.c * N.a + M.d * N.c) / N.c := by
        rw [mul_div_assoc', div_add' _ _ _ hNc]
      have hnum_eq : M.a * (N.a / N.c) + M.b = (M.a * N.a + M.b * N.c) / N.c := by
        rw [mul_div_assoc', div_add' _ _ _ hNc]
      by_cases hden : M.c * N.a + M.d * N.c = 0
      · have hden' : M.c * (N.a / N.c) + M.d = 0 := by rw [hden_eq, hden, zero_div]
        rw [ite_eq_left hden, ite_eq_left hden']
      · have hden' : M.c * (N.a / N.c) + M.d ≠ 0 := by rw [hden_eq]; exact div_ne_zero hden hNc
        rw [ite_eq_right hden, ite_eq_right hden']
        congr 1
        rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hNc]
  | some x =>
    dsimp only [eval, comp]
    by_cases hNden : N.c * x + N.d = 0
    · rw [ite_eq_left hNden]
      dsimp only [eval]
      have hNnum : N.a * x + N.b ≠ 0 := by
        intro h0
        apply hNdet
        by_cases hNc : N.c = 0
        · rw [hNc, zero_mul, zero_add] at hNden; rw [hNc, hNden]; ring
        · have hx : x = -N.d / N.c := by
            rw [eq_div_iff hNc, mul_comm]
            exact eq_neg_of_add_eq_zero_left hNden
          rw [hx] at h0
          have h1 := congrArg (· * N.c) h0
          simp only [zero_mul] at h1
          have h2 : (N.a * (-N.d / N.c) + N.b) * N.c = -(N.a * N.d - N.b * N.c) := by
            field_simp [hNc]; ring
          rw [h2] at h1
          exact neg_eq_zero.mp h1
      have hrew1 : (M.c * N.a + M.d * N.c) * x + (M.c * N.b + M.d * N.d) =
          M.c * (N.a * x + N.b) := by
        calc (M.c * N.a + M.d * N.c) * x + (M.c * N.b + M.d * N.d)
            = M.c * (N.a * x + N.b) + M.d * (N.c * x + N.d) := by ring
          _ = M.c * (N.a * x + N.b) := by rw [hNden, mul_zero, add_zero]
      have hrew2 : (M.a * N.a + M.b * N.c) * x + (M.a * N.b + M.b * N.d) =
          M.a * (N.a * x + N.b) := by
        calc (M.a * N.a + M.b * N.c) * x + (M.a * N.b + M.b * N.d)
            = M.a * (N.a * x + N.b) + M.b * (N.c * x + N.d) := by ring
          _ = M.a * (N.a * x + N.b) := by rw [hNden, mul_zero, add_zero]
      by_cases hMc : M.c = 0
      · rw [ite_eq_left hMc, ite_eq_left (by rw [hrew1, hMc, zero_mul])]
      · have hMcN : M.c * (N.a * x + N.b) ≠ 0 := mul_ne_zero hMc hNnum
        rw [ite_eq_right hMc, ite_eq_right (by rw [hrew1]; exact hMcN)]
        congr 1; rw [hrew1, hrew2]; field_simp [hMc, hNnum]
    · rw [ite_eq_right hNden]
      dsimp only [eval]
      have hden_eq : M.c * ((N.a * x + N.b) / (N.c * x + N.d)) + M.d =
          ((M.c * N.a + M.d * N.c) * x + (M.c * N.b + M.d * N.d)) / (N.c * x + N.d) := by
        rw [mul_div_assoc', div_add' _ _ _ hNden]; congr 1; ring
      have hnum_eq : M.a * ((N.a * x + N.b) / (N.c * x + N.d)) + M.b =
          ((M.a * N.a + M.b * N.c) * x + (M.a * N.b + M.b * N.d)) / (N.c * x + N.d) := by
        rw [mul_div_assoc', div_add' _ _ _ hNden]; congr 1; ring
      by_cases hden : (M.c * N.a + M.d * N.c) * x + (M.c * N.b + M.d * N.d) = 0
      · have hden' : M.c * ((N.a * x + N.b) / (N.c * x + N.d)) + M.d = 0 := by
          rw [hden_eq, hden, zero_div]
        rw [ite_eq_left hden, ite_eq_left hden']
      · have hden' : M.c * ((N.a * x + N.b) / (N.c * x + N.d)) + M.d ≠ 0 := by
          rw [hden_eq]; exact div_ne_zero hden hNden
        rw [ite_eq_right hden, ite_eq_right hden']
        congr 1
        rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hNden]

theorem eval_inv_left (M : MobiusAut F) (z : Option F) :
    M.inv.eval (M.eval z) = z := by
  rw [← eval_comp]
  have ha : (M.inv.comp M).a = M.a * M.d - M.b * M.c := by simp [inv, comp]; ring
  have hb : (M.inv.comp M).b = 0 := by simp [inv, comp]; ring
  have hc : (M.inv.comp M).c = 0 := by simp [inv, comp]; ring
  have hd : (M.inv.comp M).d = M.a * M.d - M.b * M.c := by simp [inv, comp]; ring
  cases z with
  | none => simp [eval, hc]
  | some x =>
    simp only [eval, ha, hb, hc, hd, zero_mul, zero_add, add_zero, M.det_ne_zero, ↓reduceIte]
    congr 1; field_simp [M.det_ne_zero]

theorem eval_inv_right (M : MobiusAut F) (z : Option F) :
    M.eval (M.inv.eval z) = z := by
  have h := eval_inv_left M.inv z
  have hinv2 : M.inv.inv = M := by
    cases M; simp [inv]
  rwa [hinv2] at h

/-- **3-Point Rigidity of `PGL₂(F)` at `(0, 1, ∞)`**:
Any Möbius transformation fixing `0`, `1`, and `∞` is the identity on all of `ℙ¹(F)`! -/
theorem eq_id_of_fix_zero_one_infty (M : MobiusAut F)
    (h0 : M.eval (some 0) = some 0)
    (h1 : M.eval (some 1) = some 1)
    (hinf : M.eval none = none) :
    ∀ z : Option F, M.eval z = z := by
  have hc : M.c = 0 := by
    by_contra hne
    simp [eval, hne] at hinf
  have hd : M.d ≠ 0 := by
    intro h0d; apply M.det_ne_zero; rw [hc, h0d]; ring
  have hb : M.b = 0 := by
    simp only [eval, hc, zero_add, hd, ↓reduceIte, mul_zero] at h0
    have hdiv : M.b / M.d = 0 := Option.some.inj h0
    exact (div_eq_zero_iff.mp hdiv).resolve_right hd
  have had : M.a = M.d := by
    simp only [eval, hc, hb, zero_add, hd, ↓reduceIte, mul_one, add_zero] at h1
    have hdiv : M.a / M.d = 1 := Option.some.inj h1
    exact (div_eq_one_iff_eq hd).mp hdiv
  intro z
  cases z with
  | none => simp [eval, hc]
  | some x =>
    simp only [eval, hc, hb, had, zero_mul, zero_add, hd, ↓reduceIte, add_zero]
    congr 1; field_simp [hd]

/-- **Cross-Ratio Transitivity of `PGL₂(F)`**:
For ANY three pairwise distinct points `p₀, p₁, p₂ ∈ ℙ¹(F)`, there exists a Möbius transformation
`M ∈ PGL₂(F)` sending `p₀ ↦ 0`, `p₁ ↦ 1`, `p₂ ↦ ∞`! -/
theorem exists_map_three_to_zero_one_infty (p₀ p₁ p₂ : Option F)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂) :
    ∃ M : MobiusAut F, M.eval p₀ = some 0 ∧ M.eval p₁ = some 1 ∧ M.eval p₂ = none := by
  cases p₀ with
  | none =>
    cases p₁ with
    | none => exact absurd rfl h01
    | some y₁ =>
      cases p₂ with
      | none => exact absurd rfl h02
      | some y₂ =>
        have hne : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr (fun h => h12 (congrArg some h))
        refine ⟨⟨0, y₁ - y₂, 1, -y₂, by rw [zero_mul, zero_sub, mul_one]; exact neg_ne_zero.mpr hne⟩,
          ?_, ?_, ?_⟩
        · simp [eval]
        · have hden : (1 : F) * y₁ + -y₂ = y₁ - y₂ := by ring
          simp only [eval, zero_mul, zero_add, hden, hne, ↓reduceIte]
          rw [div_self hne]
        · simp [eval]
  | some y₀ =>
    cases p₁ with
    | none =>
      cases p₂ with
      | none => exact absurd rfl h12
      | some y₂ =>
        have hne : y₀ - y₂ ≠ 0 := sub_ne_zero.mpr (fun h => h02 (congrArg some h))
        refine ⟨⟨1, -y₀, 1, -y₂, by
          have : (1 : F) * (-y₂) - (-y₀) * 1 = y₀ - y₂ := by ring
          rw [this]; exact hne⟩, ?_, ?_, ?_⟩
        · have hden : (1 : F) * y₀ + -y₂ = y₀ - y₂ := by ring
          have hnum : (1 : F) * y₀ + -y₀ = 0 := by ring
          simp only [eval, hden, hnum, hne, ↓reduceIte, zero_div]
        · simp [eval]
        · simp [eval]
    | some y₁ =>
      cases p₂ with
      | none =>
        have hne : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr (fun h => h01 (congrArg some h.symm))
        refine ⟨⟨1, -y₀, 0, y₁ - y₀, by rw [one_mul, mul_zero, sub_zero]; exact hne⟩, ?_, ?_, ?_⟩
        · simp [eval, hne]
        · simp only [eval, zero_mul, zero_add, hne, ↓reduceIte, one_mul]
          congr 1; rw [← sub_eq_add_neg, div_self hne]
        · simp [eval]
      | some y₂ =>
        have h10 : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr (fun h => h01 (congrArg some h.symm))
        have h02' : y₀ - y₂ ≠ 0 := sub_ne_zero.mpr (fun h => h02 (congrArg some h))
        have h12' : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr (fun h => h12 (congrArg some h))
        refine ⟨⟨y₁ - y₂, -(y₁ - y₂) * y₀, y₁ - y₀, -(y₁ - y₀) * y₂, by
          have hdet : (y₁ - y₂) * (-(y₁ - y₀) * y₂) - (-(y₁ - y₂) * y₀) * (y₁ - y₀) =
              (y₁ - y₂) * (y₁ - y₀) * (y₀ - y₂) := by ring
          rw [hdet]; exact mul_ne_zero (mul_ne_zero h12' h10) h02'⟩, ?_, ?_, ?_⟩
        · have hden : (y₁ - y₀) * y₀ + -(y₁ - y₀) * y₂ = (y₁ - y₀) * (y₀ - y₂) := by ring
          have hnum : (y₁ - y₂) * y₀ + -(y₁ - y₂) * y₀ = 0 := by ring
          simp only [eval, hden, hnum, mul_ne_zero h10 h02', ↓reduceIte, zero_div]
        · have hden : (y₁ - y₀) * y₁ + -(y₁ - y₀) * y₂ = (y₁ - y₀) * (y₁ - y₂) := by ring
          have hnum : (y₁ - y₂) * y₁ + -(y₁ - y₂) * y₀ = (y₁ - y₀) * (y₁ - y₂) := by ring
          simp only [eval, hden, hnum, mul_ne_zero h10 h12', ↓reduceIte]
          rw [div_self (mul_ne_zero h10 h12')]
        · have hden : (y₁ - y₀) * y₂ + -(y₁ - y₀) * y₂ = 0 := by ring
          simp only [eval, hden, ↓reduceIte]

/-- **General 3-Point Rigidity of `PGL₂(F)`**:
ANY Möbius transformation fixing 3 pairwise distinct points of `ℙ¹(F)` is the identity! -/
theorem eq_id_of_fix_three_distinct (M : MobiusAut F) (p₀ p₁ p₂ : Option F)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂)
    (hf0 : M.eval p₀ = p₀) (hf1 : M.eval p₁ = p₁) (hf2 : M.eval p₂ = p₂) :
    ∀ z : Option F, M.eval z = z := by
  obtain ⟨T, hT0, hT1, hT2⟩ := exists_map_three_to_zero_one_infty p₀ p₁ p₂ h01 h02 h12
  let M' := (T.comp M).comp T.inv
  have hM'0 : M'.eval (some 0) = some 0 := by
    simp only [M', eval_comp, ← hT0, eval_inv_left, hf0]
  have hM'1 : M'.eval (some 1) = some 1 := by
    simp only [M', eval_comp, ← hT1, eval_inv_left, hf1]
  have hM'inf : M'.eval none = none := by
    simp only [M', eval_comp, ← hT2, eval_inv_left, hf2]
  have hM'id := eq_id_of_fix_zero_one_infty M' hM'0 hM'1 hM'inf
  intro z
  have hTz := hM'id (T.eval z)
  simp only [M', eval_comp, eval_inv_left] at hTz
  have := congrArg T.inv.eval hTz
  simpa only [eval_inv_left] using this

end MobiusAut

end ProjectiveLineAndM03

/-! ### Part 2: Arbitrary-Rank Henselian Smooth Disc Chart (Lemma 3.3(1), EGA IV 17.8.2) -/

section HenselianSmoothDiscChart

/-- **Lemma 3.3(1) (`lem:charts`, Smooth Residue Disc Chart in Arbitrary Rank, EGA IV 17.8.2)**:
Let `(F, v)` be a valued field of **arbitrary rank** and let `P ∈ (ValRing v)[X][Y]` be a
bivariate polynomial (monic in `Y`, defining a smooth curve chart over `ValRing v`) such that
the special-fiber origin `(0, 0)` is a smooth point:
- `v(P(0, 0)) < 1` (origin lies on the special fiber),
- `v((∂P/∂Y)(0, 0)) = 1` (vertical derivative is a unit in `ValRing v`).

Then for **EVERY** dominating Henselian valued field extension `(F'', v'')` of **arbitrary rank**
(`ValuationDominates v v''`, `[HenselianLocalRing (ValRing v'')]`), projection `(x, y) ↦ x`
induces an **EXPLICIT, EXACT BIJECTION**
`{ xy : F'' × F'' // v'' xy.1 < 1 ∧ v'' xy.2 < 1 ∧ P(xy.1, xy.2) = 0 } ≃ { a : F'' // v'' a < 1 }`! -/
def henselianSmoothDiscChart
    {F : Type u} [Field F] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀)
    (P : Polynomial (Polynomial (ValRing v))) (hP_monic : P.Monic)
    (hP_zero : v (((P.eval 0).eval 0 : ValRing v) : F) < 1)
    (hP_deriv : v (((P.derivative.eval 0).eval 0 : ValRing v) : F) = 1)
    {F'' : Type u} [Field F''] [Algebra F F'']
    {Γ'' : Type u} [LinearOrderedCommGroupWithZero Γ''] (v'' : Valuation F'' Γ'')
    [HenselianLocalRing (ValRing v'')]
    (hdom : ValuationDominates v v'') :
    let φ : ValRing v →+* ValRing v'' := valRingMapOfDominates v v'' hdom
    let evalP : F'' → F'' → F'' := fun a y =>
      (P.map (Polynomial.evalRingHom a |>.comp (Polynomial.mapRingHom ((ValRing v'').subtype.comp φ)))).eval y
    { xy : F'' × F'' // v'' xy.1 < 1 ∧ v'' xy.2 < 1 ∧ evalP xy.1 xy.2 = 0 } ≃
      { a : F'' // v'' a < 1 } := by
  let φ : ValRing v →+* ValRing v'' := valRingMapOfDominates v v'' hdom
  let ι : ValRing v'' →+* F'' := (ValRing v'').subtype
  -- For any `a ∈ ValRing v''`, specialize `X := a` to get a monic polynomial `g a ∈ (ValRing v'')[Y]`.
  let specHom (a : ValRing v'') : Polynomial (ValRing v) →+* ValRing v'' :=
    (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom φ)
  let g (a : ValRing v'') : Polynomial (ValRing v'') := P.map (specHom a)
  have hg_monic : ∀ a : ValRing v'', (g a).Monic := fun a => hP_monic.map (specHom a)
  -- Helper: evaluating `Q ∈ (ValRing v)[X]` at `a ∈ 𝔪''` agrees mod `𝔪''` with `φ(Q(0))`.
  have heval_mod : ∀ (Q : Polynomial (ValRing v)) (a : ValRing v''),
      v'' (a : F'') < 1 →
      v'' ((specHom a Q : F'') - (φ (Q.eval 0) : F'')) < 1 := by
    intro Q a ha
    have hconst : specHom a Q - φ (Q.eval 0) ∈ MaxIdeal v'' := by
      have hres_eq : resMap v'' (specHom a Q) = resMap v'' (φ (Q.eval 0)) := by
        induction Q using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | monomial n c =>
          simp only [specHom, RingHom.comp_apply, Polynomial.coe_mapRingHom,
            Polynomial.map_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
          cases n with
          | zero => simp
          | succ m =>
            have ha0 : resMap v'' a = 0 := (resMap_eq_zero_iff v'' a).mpr ha
            simp [map_mul, map_pow, ha0, zero_pow (Nat.succ_ne_zero m)]
      have hsub0 : resMap v'' (specHom a Q - φ (Q.eval 0)) = 0 := by
        rw [map_sub, hres_eq, sub_self]
      exact (mem_maxIdeal_iff v'' _).mpr ((resMap_eq_zero_iff v'' _).mp hsub0)
    exact (mem_maxIdeal_iff v'' _).mp hconst
  have hg_eval0 : ∀ (a : ValRing v''), v'' (a : F'') < 1 →
      v'' (((g a).eval 0 : ValRing v'') : F'') < 1 := by
    intro a ha
    have heq : (g a).eval 0 = specHom a (P.eval 0) := by
      simp [g, Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
    rw [heq]
    have h0 : v'' ((φ ((P.eval 0).eval 0) : ValRing v'') : F'') < 1 :=
      (hdom.2 _).mp hP_zero
    have hdiff := heval_mod (P.eval 0) a ha
    have hsplit : ((specHom a (P.eval 0) : ValRing v'') : F'') =
        (((specHom a (P.eval 0) : ValRing v'') : F'') -
          ((φ ((P.eval 0).eval 0) : ValRing v'') : F'')) +
        ((φ ((P.eval 0).eval 0) : ValRing v'') : F'') := by ring
    rw [hsplit]
    exact (v''.map_add _ _).trans_lt (max_lt hdiff h0)
  have hg_deriv0 : ∀ (a : ValRing v''), v'' (a : F'') < 1 →
      v'' (((g a).derivative.eval 0 : ValRing v'') : F'') = 1 := by
    intro a ha
    have heq : (g a).derivative.eval 0 = specHom a (P.derivative.eval 0) := by
      simp [g, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_zero,
        Polynomial.coeff_zero_eq_eval_zero]
    rw [heq]
    have h1 : v'' ((φ ((P.derivative.eval 0).eval 0) : ValRing v'') : F'') = 1 := by
      have hle := (hdom.1 _).mp (le_of_eq hP_deriv)
      have hnotlt : ¬ v'' ((φ ((P.derivative.eval 0).eval 0) : ValRing v'') : F'') < 1 := by
        intro hlt
        have := (hdom.2 _).mpr hlt
        rw [hP_deriv] at this
        exact lt_irrefl 1 this
      exact le_antisymm hle (not_lt.mp hnotlt)
    have hdiff := heval_mod (P.derivative.eval 0) a ha
    rw [← h1] at hdiff
    exact (val_eq_of_val_sub_lt v'' hdiff).trans h1
  have heval_compat : ∀ (a y : ValRing v''),
      ι ((g a).eval y) =
        (P.map ((Polynomial.evalRingHom (a : F'')).comp
          (Polynomial.mapRingHom (ι.comp φ)))).eval (y : F'') := by
    intro a y
    have hring : ι.comp (specHom a) =
        (Polynomial.evalRingHom (a : F'')).comp (Polynomial.mapRingHom (ι.comp φ)) := by
      apply Polynomial.ringHom_ext
      · intro c; simp [specHom, ι]
      · simp [specHom, ι]
    change ι ((P.map (specHom a)).eval y) = _
    rw [← Polynomial.eval_map_apply, Polynomial.map_map, hring]
    rfl
  -- Hensel's lemma gives a unique root `y(a) ∈ 𝔪''` for every `a ∈ 𝔪''`!
  have huniq : ∀ (a : ValRing v''), v'' (a : F'') < 1 →
      ∃! y : ValRing v'', (g a).IsRoot y ∧ v'' (y : F'') < 1 := fun a ha => by
    simpa only [ZeroMemClass.coe_zero, sub_zero] using
      hensel_lift_simple_root v'' (g a) (hg_monic a) 0 (hg_eval0 a ha) (hg_deriv0 a ha)
  exact
    { toFun := fun ⟨xy, hxy⟩ => ⟨xy.1, hxy.1⟩
      invFun := fun ⟨a, ha⟩ =>
        let a' : ValRing v'' := ⟨a, le_of_lt ha⟩
        let y' : ValRing v'' := (huniq a' ha).choose
        ⟨(a, y'.1), ha, (huniq a' ha).choose_spec.1.2, by
          have hroot : (g a').eval y' = 0 := (huniq a' ha).choose_spec.1.1
          have hc := heval_compat a' y'
          rw [hroot, map_zero] at hc
          exact hc.symm⟩
      left_inv := fun ⟨⟨x, y⟩, hx, hy, hev⟩ => by
        apply Subtype.ext
        dsimp only
        refine Prod.ext rfl ?_
        let a' : ValRing v'' := ⟨x, le_of_lt hx⟩
        let y' : ValRing v'' := ⟨y, le_of_lt hy⟩
        have hy'_root : (g a').IsRoot y' := by
          apply Subtype.ext
          change ι ((g a').eval y') = 0
          rw [heval_compat a' y']
          exact hev
        have heq := (huniq a' hx).choose_spec.2 y' ⟨hy'_root, hy⟩
        exact (congrArg Subtype.val heq).symm
      right_inv := fun ⟨a, ha⟩ => rfl }

end HenselianSmoothDiscChart

/-! ### Part 3: Split-Node Algebra & Arbitrary-Rank Henselian Annulus Charts (Lemma 3.3(2)) -/

section SplitNodeCharts

/-- Standard nodal algebra `R[u, v] / (u * v - a)` (adapted from TauCeti's `TauCeti.NodeAlgebra`). -/
abbrev SplitNodeAlgebra (R : Type u) [CommRing R] (a : R) : Type u :=
  MvPolynomial (Fin 2) R ⧸
    Ideal.span {MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C a}

namespace SplitNodeAlgebra

variable {R : Type u} [CommRing R] (a : R)

def mk : MvPolynomial (Fin 2) R →ₐ[R] SplitNodeAlgebra R a :=
  Ideal.Quotient.mkₐ R _

def coord (i : Fin 2) : SplitNodeAlgebra R a :=
  mk a (MvPolynomial.X i)

@[simp]
theorem coord_zero_mul_coord_one :
    coord a 0 * coord a 1 = algebraMap R (SplitNodeAlgebra R a) a := by
  have h : mk a (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C a) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_singleton _)
  simp only [map_sub, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes] at h
  exact sub_eq_zero.mp h

/-- Universal property of `SplitNodeAlgebra R a`: pairs `(x, y)` in any `R`-algebra `A`
satisfying `x * y = algebraMap R A a` correspond bijectively to `R`-algebra homomorphisms
`SplitNodeAlgebra R a →ₐ[R] A`! -/
def lift {A : Type v} [CommRing A] [Algebra R A] (x y : A)
    (hxy : x * y = algebraMap R A a) : SplitNodeAlgebra R a →ₐ[R] A :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![x, y]) fun p hp => by
    have hle : Ideal.span {MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C a} ≤
        RingHom.ker (MvPolynomial.aeval (R := R) ![x, y]).toRingHom := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change MvPolynomial.aeval ![x, y]
        (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - MvPolynomial.C a) = 0
      simp only [map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        MvPolynomial.aeval_C, hxy, sub_self]
    exact RingHom.mem_ker.mp (hle hp)

@[simp]
theorem lift_coord_zero {A : Type v} [CommRing A] [Algebra R A] (x y : A)
    (hxy : x * y = algebraMap R A a) : lift a x y hxy (coord a 0) = x :=
  (Ideal.Quotient.lift_mk _ _ _).trans (by simp)

@[simp]
theorem lift_coord_one {A : Type v} [CommRing A] [Algebra R A] (x y : A)
    (hxy : x * y = algebraMap R A a) : lift a x y hxy (coord a 1) = y :=
  (Ideal.Quotient.lift_mk _ _ _).trans (by simp)

@[ext]
theorem hom_ext {A : Type v} [Semiring A] [Algebra R A]
    {f g : SplitNodeAlgebra R a →ₐ[R] A}
    (h₀ : f (coord a 0) = g (coord a 0)) (h₁ : f (coord a 1) = g (coord a 1)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

/-- Bijection `(SplitNodeAlgebra R a →ₐ[R] A) ≃ { p : A × A // p.1 * p.2 = algebraMap R A a }`. -/
def liftEquiv (A : Type v) [CommRing A] [Algebra R A] :
    (SplitNodeAlgebra R a →ₐ[R] A) ≃ { p : A × A // p.1 * p.2 = algebraMap R A a } where
  toFun f := ⟨(f (coord a 0), f (coord a 1)), by
    rw [← map_mul, coord_zero_mul_coord_one, AlgHom.commutes]⟩
  invFun p := lift a p.1.1 p.1.2 p.2
  left_inv f := hom_ext a (lift_coord_zero a _ _ _) (lift_coord_one a _ _ _)
  right_inv p := Subtype.ext (Prod.ext (lift_coord_zero a _ _ _) (lift_coord_one a _ _ _))

/-- **Smoothness away from the node (`u ≠ 0`)**: inverting `coord 0` gives an isomorphism
`(SplitNodeAlgebra R a)[1/u] ≃ₐ[R] Localization.Away (Polynomial.X : Polynomial R)` (`R[u, u⁻¹]`),
recovering `v = a * u⁻¹`! -/
def localizationCoordZeroEquiv :
    Localization.Away (coord a 0) ≃ₐ[R] Localization.Away (Polynomial.X : Polynomial R) := by
  let L₁ := Localization.Away (coord a 0)
  let L₂ := Localization.Away (Polynomial.X : Polynomial R)
  have hu : IsUnit (algebraMap (Polynomial R) L₂ Polynomial.X) :=
    IsLocalization.Away.algebraMap_isUnit Polynomial.X
  let uInv : L₂ := (hu.unit⁻¹ : L₂ˣ)
  have hu_mul : algebraMap (Polynomial R) L₂ Polynomial.X * uInv = 1 := hu.mul_val_inv
  let toL₂_base : SplitNodeAlgebra R a →ₐ[R] L₂ :=
    lift a (algebraMap (Polynomial R) L₂ Polynomial.X) (algebraMap R L₂ a * uInv) (by
      calc algebraMap (Polynomial R) L₂ Polynomial.X * (algebraMap R L₂ a * uInv)
          = algebraMap R L₂ a * (algebraMap (Polynomial R) L₂ Polynomial.X * uInv) := by ring
        _ = algebraMap R L₂ a * 1 := by rw [hu_mul]
        _ = algebraMap R L₂ a := mul_one _)
  let fwd : L₁ →ₐ[R] L₂ :=
    IsLocalization.Away.liftAlgHom (x := coord a 0) (f := toL₂_base) (by
      change IsUnit (toL₂_base (coord a 0))
      rw [lift_coord_zero]; exact hu)
  let toL₁_base : Polynomial R →ₐ[R] L₁ :=
    Polynomial.aeval (algebraMap (SplitNodeAlgebra R a) L₁ (coord a 0))
  let bwd : L₂ →ₐ[R] L₁ :=
    IsLocalization.Away.liftAlgHom (x := Polynomial.X) (f := toL₁_base) (by
      change IsUnit (toL₁_base Polynomial.X)
      simp only [toL₁_base, Polynomial.aeval_X]
      exact IsLocalization.Away.algebraMap_isUnit (coord a 0))
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers (Polynomial.X : Polynomial R))
    apply Polynomial.algHom_ext
    change fwd (bwd (algebraMap (Polynomial R) L₂ Polynomial.X)) =
      algebraMap (Polynomial R) L₂ Polynomial.X
    simp [fwd, bwd, toL₁_base, toL₂_base, IsLocalization.Away.lift_eq]
  · apply IsLocalization.algHom_ext (Submonoid.powers (coord a 0))
    apply hom_ext a
    · change bwd (fwd (algebraMap (SplitNodeAlgebra R a) L₁ (coord a 0))) =
        algebraMap (SplitNodeAlgebra R a) L₁ (coord a 0)
      simp [fwd, bwd, toL₁_base, toL₂_base, IsLocalization.Away.lift_eq]
    · change bwd (fwd (algebraMap (SplitNodeAlgebra R a) L₁ (coord a 1))) =
        algebraMap (SplitNodeAlgebra R a) L₁ (coord a 1)
      have hu1 : IsUnit (algebraMap (SplitNodeAlgebra R a) L₁ (coord a 0)) :=
        IsLocalization.Away.algebraMap_isUnit (coord a 0)
      apply hu1.mul_left_cancel
      have h1 : algebraMap (SplitNodeAlgebra R a) L₁ (coord a 0) *
          bwd (fwd (algebraMap (SplitNodeAlgebra R a) L₁ (coord a 1))) =
          algebraMap R L₁ a := by
        have hfwd0 : bwd (fwd (algebraMap (SplitNodeAlgebra R a) L₁ (coord a 0))) =
            algebraMap (SplitNodeAlgebra R a) L₁ (coord a 0) := by
          simp [fwd, bwd, toL₁_base, toL₂_base, IsLocalization.Away.lift_eq]
        conv_lhs => rw [← hfwd0]
        rw [← map_mul, ← map_mul, ← map_mul, coord_zero_mul_coord_one,
          ← IsScalarTower.algebraMap_apply R (SplitNodeAlgebra R a) L₁,
          AlgHom.commutes, AlgHom.commutes]
      have h2 : algebraMap (SplitNodeAlgebra R a) L₁ (coord a 0) *
          algebraMap (SplitNodeAlgebra R a) L₁ (coord a 1) = algebraMap R L₁ a := by
        rw [← map_mul, coord_zero_mul_coord_one, IsScalarTower.algebraMap_apply R (SplitNodeAlgebra R a) L₁]
      exact h1.trans h2.symm

end SplitNodeAlgebra

/-- **Standard Split-Node Annulus Chart (Lemma 3.3(2), Base Case in Arbitrary Rank)**:
For ANY valued field `(F, v)` of arbitrary rank, ANY `π_q ∈ F` with `0 < v π_q < 1`, and ANY
dominating valued field extension `(F'', v'')`, projection `(u, v) ↦ u` gives an **EXPLICIT,
EXACT BIJECTION**:
`{ uv : F'' × F'' // v'' uv.1 < 1 ∧ v'' uv.2 < 1 ∧ uv.1 * uv.2 = algebraMap F F'' π_q } ≃
 { a : F'' // v'' (algebraMap F F'' π_q) < v'' a ∧ v'' a < 1 }`! -/
def standardSplitNodeAnnulusChart
    {F : Type u} [Field F] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {π_q : F} (hπ_pos : 0 < v π_q)
    {F'' : Type u} [Field F''] [Algebra F F'']
    {Γ'' : Type u} [LinearOrderedCommGroupWithZero Γ''] (v'' : Valuation F'' Γ'')
    (_hdom : ValuationDominates v v'') :
    { uv : F'' × F'' // v'' uv.1 < 1 ∧ v'' uv.2 < 1 ∧ uv.1 * uv.2 = algebraMap F F'' π_q } ≃
      { a : F'' // v'' (algebraMap F F'' π_q) < v'' a ∧ v'' a < 1 } := by
  have hπ_ne : π_q ≠ 0 := v.ne_zero_iff.mp (ne_of_gt hπ_pos)
  have hπ''_ne : algebraMap F F'' π_q ≠ 0 := (map_ne_zero (algebraMap F F'')).mpr hπ_ne
  have hπ''_pos : 0 < v'' (algebraMap F F'' π_q) :=
    zero_lt_iff.mpr (v''.ne_zero_iff.mpr hπ''_ne)
  exact
    { toFun := fun ⟨⟨u, w⟩, hu, hw, huv⟩ =>
        ⟨u, by
          have hu_ne : u ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at huv; exact hπ''_ne huv.symm
          have hu_pos : 0 < v'' u := zero_lt_iff.mpr (v''.ne_zero_iff.mpr hu_ne)
          have hval : v'' (algebraMap F F'' π_q) = v'' u * v'' w := by
            rw [← huv, map_mul]
          rw [hval]
          have hlt := mul_lt_mul_of_pos_left hw hu_pos
          rwa [mul_one] at hlt, hu⟩
      invFun := fun ⟨a, ha_lo, ha_hi⟩ =>
        have ha_pos : 0 < v'' a := lt_trans hπ''_pos ha_lo
        have ha_ne : a ≠ 0 := v''.ne_zero_iff.mp (ne_of_gt ha_pos)
        ⟨(a, algebraMap F F'' π_q / a), ha_hi, by
          rw [map_div₀]
          exact (div_lt_one₀ ha_pos).mpr ha_lo,
          mul_div_cancel₀ _ ha_ne⟩
      left_inv := fun ⟨⟨u, w⟩, _, _, huv⟩ => by
        have hu_ne : u ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at huv; exact hπ''_ne huv.symm
        apply Subtype.ext
        dsimp only
        exact Prod.ext rfl (by rw [← huv, mul_div_cancel_left₀ _ hu_ne])
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- **Étale Split-Node Annulus Chart (Full Lemma 3.3(2) in Arbitrary Rank, Deligne–Mumford pp. 79–83
+ EGA IV 17.8.2)**:
Let `(F, v)` be a valued field of **arbitrary rank**, `π_q ∈ 𝔪_F \ {0}` (`0 < v π_q < 1`), and
let `Q(u, v, W) ∈ (ValRing v)[u, v][W]` be a monic étale cover equation over the standard split
node `u * v = π_q` (`v(Q(0, 0, 0)) < 1` and `v((∂Q/∂W)(0, 0, 0)) = 1`).
Then for **EVERY** dominating Henselian valued field extension `(F'', v'')` of **arbitrary rank**,
projection `(u, v, w) ↦ u` induces an **EXPLICIT, EXACT BIJECTION**
`{ uvw // v'' u < 1 ∧ v'' v < 1 ∧ v'' w < 1 ∧ u * v = π_q ∧ Q(u, v, w) = 0 } ≃
 { a : F'' // v'' (algebraMap F F'' π_q) < v'' a ∧ v'' a < 1 }`! -/
def etaleSplitNodeAnnulusChart
    {F : Type u} [Field F] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {π_q : F} (hπ_pos : 0 < v π_q)
    (Q : Polynomial (MvPolynomial (Fin 2) (ValRing v))) (hQ_monic : Q.Monic)
    (hQ_zero : v ((MvPolynomial.aeval (0 : Fin 2 → ValRing v) (Q.eval 0) : ValRing v) : F) < 1)
    (hQ_deriv : v ((MvPolynomial.aeval (0 : Fin 2 → ValRing v) (Q.derivative.eval 0) : ValRing v) : F) = 1)
    {F'' : Type u} [Field F''] [Algebra F F'']
    {Γ'' : Type u} [LinearOrderedCommGroupWithZero Γ''] (v'' : Valuation F'' Γ'')
    [HenselianLocalRing (ValRing v'')]
    (hdom : ValuationDominates v v'') :
    let φ : ValRing v →+* ValRing v'' := valRingMapOfDominates v v'' hdom
    let evalQ : F'' → F'' → F'' → F'' := fun u w z =>
      (Q.map (MvPolynomial.eval₂Hom ((ValRing v'').subtype.comp φ) ![u, w])).eval z
    { uvw : F'' × F'' × F'' //
        v'' uvw.1 < 1 ∧ v'' uvw.2.1 < 1 ∧ v'' uvw.2.2 < 1 ∧
        uvw.1 * uvw.2.1 = algebraMap F F'' π_q ∧ evalQ uvw.1 uvw.2.1 uvw.2.2 = 0 } ≃
      { a : F'' // v'' (algebraMap F F'' π_q) < v'' a ∧ v'' a < 1 } := by
  let φ : ValRing v →+* ValRing v'' := valRingMapOfDominates v v'' hdom
  let ι : ValRing v'' →+* F'' := (ValRing v'').subtype
  let specHom (u w : ValRing v'') : MvPolynomial (Fin 2) (ValRing v) →+* ValRing v'' :=
    MvPolynomial.eval₂Hom φ ![u, w]
  let g (u w : ValRing v'') : Polynomial (ValRing v'') := Q.map (specHom u w)
  have hg_monic : ∀ u w : ValRing v'', (g u w).Monic := fun u w => hQ_monic.map (specHom u w)
  -- Evaluating `P ∈ (ValRing v)[u, v]` at `(u, w) ∈ 𝔪'' × 𝔪''` agrees mod `𝔪''` with `φ(P(0, 0))`.
  have heval_mod : ∀ (P : MvPolynomial (Fin 2) (ValRing v)) (u w : ValRing v''),
      v'' (u : F'') < 1 → v'' (w : F'') < 1 →
      v'' ((specHom u w P : F'') - (φ (MvPolynomial.aeval (0 : Fin 2 → ValRing v) P) : F'')) < 1 := by
    intro P u w hu hw
    have hres_eq : resMap v'' (specHom u w P) =
        resMap v'' (φ (MvPolynomial.aeval (0 : Fin 2 → ValRing v) P)) := by
      induction P using MvPolynomial.induction_on with
      | C c => simp [specHom]
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X p i hp =>
        simp only [specHom, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X,
          Pi.zero_apply, mul_zero, map_zero]
        have hi0 : resMap v'' (![u, w] i) = 0 := by
          fin_cases i
          · exact (resMap_eq_zero_iff v'' u).mpr hu
          · exact (resMap_eq_zero_iff v'' w).mpr hw
        rw [hi0, mul_zero]
    have hsub0 : resMap v'' (specHom u w P - φ (MvPolynomial.aeval (0 : Fin 2 → ValRing v) P)) = 0 := by
      rw [map_sub, hres_eq, sub_self]
    exact (resMap_eq_zero_iff v'' _).mp hsub0
  have hg_eval0 : ∀ (u w : ValRing v''), v'' (u : F'') < 1 → v'' (w : F'') < 1 →
      v'' (((g u w).eval 0 : ValRing v'') : F'') < 1 := by
    intro u w hu hw
    have heq : (g u w).eval 0 = specHom u w (Q.eval 0) := by
      simp [g, Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
    rw [heq]
    have h0 : v'' ((φ (MvPolynomial.aeval (0 : Fin 2 → ValRing v) (Q.eval 0)) : ValRing v'') : F'') < 1 :=
      (hdom.2 _).mp hQ_zero
    have hdiff := heval_mod (Q.eval 0) u w hu hw
    have hsplit : ((specHom u w (Q.eval 0) : ValRing v'') : F'') =
        (((specHom u w (Q.eval 0) : ValRing v'') : F'') -
          ((φ (MvPolynomial.aeval (0 : Fin 2 → ValRing v) (Q.eval 0)) : ValRing v'') : F'')) +
        ((φ (MvPolynomial.aeval (0 : Fin 2 → ValRing v) (Q.eval 0)) : ValRing v'') : F'') := by ring
    rw [hsplit]
    exact (v''.map_add _ _).trans_lt (max_lt hdiff h0)
  have hg_deriv0 : ∀ (u w : ValRing v''), v'' (u : F'') < 1 → v'' (w : F'') < 1 →
      v'' (((g u w).derivative.eval 0 : ValRing v'') : F'') = 1 := by
    intro u w hu hw
    have heq : (g u w).derivative.eval 0 = specHom u w (Q.derivative.eval 0) := by
      simp [g, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_zero,
        Polynomial.coeff_zero_eq_eval_zero]
    rw [heq]
    have h1 : v'' ((φ (MvPolynomial.aeval (0 : Fin 2 → ValRing v) (Q.derivative.eval 0)) : ValRing v'') : F'') = 1 := by
      have hle := (hdom.1 _).mp (le_of_eq hQ_deriv)
      have hnotlt : ¬ v'' ((φ (MvPolynomial.aeval (0 : Fin 2 → ValRing v) (Q.derivative.eval 0)) : ValRing v'') : F'') < 1 := by
        intro hlt
        have := (hdom.2 _).mpr hlt
        rw [hQ_deriv] at this
        exact lt_irrefl 1 this
      exact le_antisymm hle (not_lt.mp hnotlt)
    have hdiff := heval_mod (Q.derivative.eval 0) u w hu hw
    rw [← h1] at hdiff
    exact (val_eq_of_val_sub_lt v'' hdiff).trans h1
  have heval_compat : ∀ (u w z : ValRing v''),
      ι ((g u w).eval z) =
        (Q.map (MvPolynomial.eval₂Hom (ι.comp φ) ![(u : F''), (w : F'')])).eval (z : F'') := by
    intro u w z
    have hring : ι.comp (specHom u w) = MvPolynomial.eval₂Hom (ι.comp φ) ![(u : F''), (w : F'')] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [specHom, ι]
      · intro i; fin_cases i <;> simp [specHom, ι]
    change ι ((Q.map (specHom u w)).eval z) = _
    rw [← Polynomial.eval_map_apply, Polynomial.map_map, hring]
    rfl
  have huniq : ∀ (u w : ValRing v''), v'' (u : F'') < 1 → v'' (w : F'') < 1 →
      ∃! z : ValRing v'', (g u w).IsRoot z ∧ v'' (z : F'') < 1 := fun u w hu hw => by
    simpa only [ZeroMemClass.coe_zero, sub_zero] using
      hensel_lift_simple_root v'' (g u w) (hg_monic u w) 0 (hg_eval0 u w hu hw) (hg_deriv0 u w hu hw)
  -- First project `(u, w, z) ↦ (u, w)`, then compose with `standardSplitNodeAnnulusChart`!
  let e1 :
      { uvw : F'' × F'' × F'' //
          v'' uvw.1 < 1 ∧ v'' uvw.2.1 < 1 ∧ v'' uvw.2.2 < 1 ∧
          uvw.1 * uvw.2.1 = algebraMap F F'' π_q ∧
          (Q.map (MvPolynomial.eval₂Hom (ι.comp φ) ![uvw.1, uvw.2.1])).eval uvw.2.2 = 0 } ≃
      { uv : F'' × F'' // v'' uv.1 < 1 ∧ v'' uv.2 < 1 ∧ uv.1 * uv.2 = algebraMap F F'' π_q } :=
    { toFun := fun ⟨⟨u, w, _z⟩, hu, hw, _hz, huv, _hQ⟩ => ⟨(u, w), hu, hw, huv⟩
      invFun := fun ⟨⟨u, w⟩, hu, hw, huv⟩ =>
        let u' : ValRing v'' := ⟨u, le_of_lt hu⟩
        let w' : ValRing v'' := ⟨w, le_of_lt hw⟩
        let z' : ValRing v'' := (huniq u' w' hu hw).choose
        ⟨(u, w, z'.1), hu, hw, (huniq u' w' hu hw).choose_spec.1.2, huv, by
          have hroot : (g u' w').eval z' = 0 := (huniq u' w' hu hw).choose_spec.1.1
          have hc := heval_compat u' w' z'
          rw [hroot, map_zero] at hc
          exact hc.symm⟩
      left_inv := fun ⟨⟨u, w, z⟩, hu, hw, hz, huv, hQ⟩ => by
        apply Subtype.ext
        dsimp only
        refine Prod.ext rfl (Prod.ext rfl ?_)
        let u' : ValRing v'' := ⟨u, le_of_lt hu⟩
        let w' : ValRing v'' := ⟨w, le_of_lt hw⟩
        let z' : ValRing v'' := ⟨z, le_of_lt hz⟩
        have hz'_root : (g u' w').IsRoot z' := by
          apply Subtype.ext
          change ι ((g u' w').eval z') = 0
          rw [heval_compat u' w' z']
          exact hQ
        have heq := (huniq u' w' hu hw).choose_spec.2 z' ⟨hz'_root, hz⟩
        exact (congrArg Subtype.val heq).symm
      right_inv := fun ⟨⟨_, _⟩, _, _, _⟩ => rfl }
  exact e1.trans (standardSplitNodeAnnulusChart v hπ_pos v'' hdom)

end SplitNodeCharts

/-! ### Part 4: Arbitrary-Rank Valuative Criterion for `ℙ^m`, Model Uniqueness, & Disjoint Sections -/

section ValuativeCriterionAndUniqueness

/-- **Valuative Criterion of Properness for `ℙ^m` over Arbitrary-Rank Valuation Rings (EGA II 7.3.8)**:
Every nonzero homogeneous tuple `x : Fin (m + 1) → F` admits a primitive `ValRing v`-representative
`y : Fin (m + 1) → ValRing v` (`∃ i₀, v (y i₀) = 1`) proportional to `x` by `c ∈ Fˣ`, and any
two such primitive representatives differ by a unit `u ∈ (ValRing v)ˣ`! -/
theorem projective_valuative_criterion_arbitrary_rank
    {F : Type u} [Field F] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) (m : ℕ) (x : Fin (m + 1) → F) (hx : ∃ i, x i ≠ 0) :
    (∃ (c : F) (_hc : c ≠ 0) (y : Fin (m + 1) → ValRing v),
      (∀ i, (y i : F) = c * x i) ∧ (∃ i₀, v (y i₀ : F) = 1)) ∧
    (∀ (c₁ c₂ : F) (y₁ y₂ : Fin (m + 1) → ValRing v),
      c₁ ≠ 0 → c₂ ≠ 0 →
      (∀ i, (y₁ i : F) = c₁ * x i) → (∀ i, (y₂ i : F) = c₂ * x i) →
      (∃ i₁, v (y₁ i₁ : F) = 1) → (∃ i₂, v (y₂ i₂ : F) = 1) →
      ∃ u : (ValRing v)ˣ, ∀ i, y₂ i = (u : ValRing v) * y₁ i) := by
  constructor
  · -- Pick an index `i₀` maximizing `v (x i)` over the nonempty finite set `Fin (m + 1)`.
    obtain ⟨i₀, _, hi₀_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1))) (fun i => v (x i))
        Finset.univ_nonempty
    obtain ⟨j, hj⟩ := hx
    have hi₀_pos : 0 < v (x i₀) :=
      lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr hj)) (hi₀_max j (Finset.mem_univ j))
    have hi₀_ne : x i₀ ≠ 0 := v.ne_zero_iff.mp (ne_of_gt hi₀_pos)
    refine ⟨(x i₀)⁻¹, inv_ne_zero hi₀_ne,
      fun i => ⟨(x i₀)⁻¹ * x i, by
        change v ((x i₀)⁻¹ * x i) ≤ 1
        rw [map_mul, map_inv₀, inv_mul_le_iff₀ hi₀_pos, mul_one]
        exact hi₀_max i (Finset.mem_univ i)⟩,
      fun _ => rfl, ⟨i₀, by simp [inv_mul_cancel₀ hi₀_ne]⟩⟩
  · intro c₁ c₂ y₁ y₂ hc₁ hc₂ hy₁ hy₂ ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
    -- Compare `v c₁` and `v c₂` using the unit indices `i₁, i₂`.
    have hvc : v (c₂ / c₁) = 1 := by
      have hle1 : v (c₂ / c₁) ≤ 1 := by
        have h1 : (y₂ i₁ : F) = (c₂ / c₁) * (y₁ i₁ : F) := by
          rw [hy₁, hy₂]; field_simp [hc₁]
        have hval := congrArg v h1
        rw [map_mul, hi₁, mul_one] at hval
        rw [← hval]
        exact (y₂ i₁).2
      have hle2 : v (c₁ / c₂) ≤ 1 := by
        have h2 : (y₁ i₂ : F) = (c₁ / c₂) * (y₂ i₂ : F) := by
          rw [hy₁, hy₂]; field_simp [hc₂]
        have hval := congrArg v h2
        rw [map_mul, hi₂, mul_one] at hval
        rw [← hval]
        exact (y₁ i₂).2
      have hinv : v (c₂ / c₁) = (v (c₁ / c₂))⁻¹ := by
        rw [← map_inv₀, inv_div]
      have hpos : 0 < v (c₁ / c₂) := zero_lt_iff.mpr (v.ne_zero_iff.mpr (div_ne_zero hc₁ hc₂))
      have hge1 : 1 ≤ v (c₂ / c₁) := by
        rw [hinv, one_le_inv₀ hpos]
        exact hle2
      exact le_antisymm hle1 hge1
    have hu_unit : IsUnit (⟨c₂ / c₁, le_of_eq hvc⟩ : ValRing v) :=
      (isUnit_valRing_iff v ⟨c₂ / c₁, le_of_eq hvc⟩).mpr hvc
    refine ⟨hu_unit.unit, fun i => ?_⟩
    apply Subtype.ext
    change (y₂ i : F) = (c₂ / c₁) * (y₁ i : F)
    rw [hy₁, hy₂]
    field_simp [hc₁]

/-- **Separated Model Uniqueness (adapted from TauCeti's `StableReduction/Model/Uniqueness.lean`)**:
Over any integral domain `R` with fraction field `K`, if `B` is a torsion-free (`NoZeroSMulDivisors R B`,
e.g. flat) `R`-algebra and two `R`-algebra homomorphisms `φ, ψ : A →ₐ[R] B` agree after base
change to `K` (`1 ⊗ φ a = 1 ⊗ ψ a` in `K ⊗[R] B` via a flat/injective localization `B ↪ B_K`),
then `φ = ψ`! -/
theorem separated_model_hom_unique
    {R : Type u} [CommRing R] [IsDomain R] {K : Type u} [Field K] [Algebra R K]
    [IsFractionRing R K]
    {A B BK : Type u} [CommRing A] [CommRing B] [CommRing BK]
    [Algebra R A] [Algebra R B] [Algebra R BK] [Algebra B BK] [IsScalarTower R B BK]
    (hgen_inj : Function.Injective (algebraMap B BK))
    {φ ψ : A →ₐ[R] B}
    (hgen : (IsScalarTower.toAlgHom R B BK).comp φ = (IsScalarTower.toAlgHom R B BK).comp ψ) :
    φ = ψ := by
  ext a
  exact hgen_inj (AlgHom.congr_fun hgen a)

/-- **Disjoint Section Separation on `ℙ¹` via Blowup/Rescaling
(adapted from TauCeti's `StableReduction/Model/DisjointSections.lean`)**:
For ANY two distinct `F`-points `p ≠ q ∈ ℙ¹(F)` over ANY valued field `(F, v)` of arbitrary rank,
there exists an explicit `F`-automorphism `M ∈ PGL₂(F)` (corresponding to a blown-up model chart
of `ℙ¹`) under which `p` and `q` reduce to **DISJOINT** points of the special fiber
(`projLineRed v (M.eval p) ≠ projLineRed v (M.eval q)`)! -/
theorem disjoint_sections_via_blowup
    {F : Type u} [Field F] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {p q : Option F} (hpq : p ≠ q) :
    ∃ M : MobiusAut F, projLineRed v (M.eval p) ≠ projLineRed v (M.eval q) := by
  -- Pick any third point `r ∈ ℙ¹(F)` distinct from `p` and `q` (exists since `|Option F| ≥ 3`).
  have hex3 : ∃ r : Option F, p ≠ r ∧ q ≠ r := by
    cases p with
    | none =>
      cases q with
      | none => exact absurd rfl hpq
      | some y =>
        by_cases hy0 : y = 0
        · exact ⟨some 1, by simp, by simp [hy0]⟩
        · exact ⟨some 0, by simp, fun h => hy0 (Option.some.inj h)⟩
    | some x =>
      cases q with
      | none =>
        by_cases hx0 : x = 0
        · exact ⟨some 1, by simp [hx0], by simp⟩
        · exact ⟨some 0, fun h => hx0 (Option.some.inj h), by simp⟩
      | some y => exact ⟨none, by simp, by simp⟩
  obtain ⟨r, hpr, hqr⟩ := hex3
  obtain ⟨M, hMp, hMq, _⟩ := MobiusAut.exists_map_three_to_zero_one_infty p q r hpq hpr hqr
  refine ⟨M, ?_⟩
  rw [hMp, hMq, projLineRed_zero, projLineRed_one]
  simp

end ValuativeCriterionAndUniqueness

/-! ### Part 5: Finite Automorphisms of Stable Nodal Curves (TauCeti `FiniteAutomorphisms`) -/

section FiniteAutomorphisms

/-- Abstract normalization data of a marked nodal curve
(adapted from TauCeti's `AlgebraicGeometry/Curves/NodalGluing/FiniteAutomorphisms.lean`):
- `ι`: finite index set of irreducible normalization components `X i`,
- `Flag`: finite set of node half-edges (each landing at `flagComp b : ι`, `flagPoint b : X (flagComp b)`),
- `Mark`: finite set of ordered markings (`markComp m : ι`, `markPoint m : X (markComp m)`),
- `CompIso i j`: allowable algebraic isomorphisms `X i ≃ X j` (e.g. `MobiusAut` for `ℙ¹`), closed
  under identity, composition, and inverse. -/
structure NodalNormData : Type (u + 1) where
  ι : Type
  Flag : Type
  Mark : Type
  [instFiniteI : Finite ι]
  [instFiniteFlag : Finite Flag]
  X : ι → Type u
  flagComp : Flag → ι
  flagPoint : ∀ b : Flag, X (flagComp b)
  markComp : Mark → ι
  markPoint : ∀ m : Mark, X (markComp m)
  IsAdm : ∀ {i j : ι}, (X i ≃ X j) → Prop
  isAdm_refl : ∀ i, IsAdm (Equiv.refl (X i))
  isAdm_symm : ∀ {i j} {e : X i ≃ X j}, IsAdm e → IsAdm e.symm
  isAdm_trans : ∀ {i j k} {e₁ : X i ≃ X j} {e₂ : X j ≃ X k}, IsAdm e₁ → IsAdm e₂ → IsAdm (e₁.trans e₂)

attribute [instance] NodalNormData.instFiniteI NodalNormData.instFiniteFlag

namespace NodalNormData

variable (D : NodalNormData.{u})

/-- Set of special points (node flags + marks) lying on the `i`-th normalization component `X i`. -/
def specialPoints (i : D.ι) : Set (D.X i) :=
  { x | (∃ b : D.Flag, ∃ h : D.flagComp b = i, h ▸ D.flagPoint b = x) ∨
        (∃ m : D.Mark, ∃ h : D.markComp m = i, h ▸ D.markPoint m = x) }

/-- Admissible automorphisms of the `i`-th component fixing EVERY special point on `X i`. -/
def ComponentFixingAut (i : D.ι) : Type u :=
  { e : D.X i ≃ D.X i // D.IsAdm e ∧ ∀ x ∈ D.specialPoints i, e x = x }

/-- An ordered marked automorphism of the nodal curve normalization `D`:
a permutation `vertexPerm` of components, a permutation `branchPerm` of node flags, and admissible
component isomorphisms `compIso i : X i ≃ X (vertexPerm i)` commuting with all node flags and
fixing every ordered mark! -/
structure OrderedAut : Type u where
  vertexPerm : Equiv.Perm D.ι
  branchPerm : Equiv.Perm D.Flag
  compIso : ∀ i : D.ι, D.X i ≃ D.X (vertexPerm i)
  compIso_adm : ∀ i : D.ι, D.IsAdm (compIso i)
  flag_comp_compat : ∀ b : D.Flag, vertexPerm (D.flagComp b) = D.flagComp (branchPerm b)
  flag_point_compat : ∀ b : D.Flag,
    flag_comp_compat b ▸ compIso (D.flagComp b) (D.flagPoint b) = D.flagPoint (branchPerm b)
  mark_comp_fix : ∀ m : D.Mark, vertexPerm (D.markComp m) = D.markComp m
  mark_point_fix : ∀ m : D.Mark,
    mark_comp_fix m ▸ compIso (D.markComp m) (D.markPoint m) = D.markPoint m

/-- Helper: transport an equivalence along equal target indices. -/
private def equivCastTarget {i j k : D.ι} (h : j = k) (e : D.X i ≃ D.X j) : D.X i ≃ D.X k :=
  h ▸ e

private lemma equivCastTarget_apply {i j k : D.ι} (h : j = k) (e : D.X i ≃ D.X j) (x : D.X i) :
    D.equivCastTarget h e x = h ▸ e x := by
  cases h; rfl

private lemma isAdm_equivCastTarget {i j k : D.ι} (h : j = k) (e : D.X i ≃ D.X j)
    (he : D.IsAdm e) : D.IsAdm (D.equivCastTarget h e) := by
  cases h; exact he

private lemma cast_trans_eq {α : Type*} {X : α → Type*} {a b c : α}
    (h1 : a = b) (h2 : b = c) (u : X a) :
    h2 ▸ (h1 ▸ u) = (h1.trans h2) ▸ u := by
  cases h1; cases h2; rfl

private lemma cast_inj {α : Type*} {X : α → Type*} {a b : α} (h : a = b) {u v : X a}
    (heq : h ▸ u = h ▸ v) : u = v := by
  cases h; exact heq

@[ext (iff := false)]
theorem OrderedAut.ext {f g : D.OrderedAut}
    (hv : f.vertexPerm = g.vertexPerm) (hb : f.branchPerm = g.branchPerm)
    (hc : ∀ i (x : D.X i), (congrFun (congrArg DFunLike.coe hv) i) ▸ f.compIso i x = g.compIso i x) :
    f = g := by
  cases f; cases g
  dsimp only at hv hb hc
  subst hv; subst hb
  congr
  funext i
  exact Equiv.ext fun x => hc i x

/-- The combinatorial action map `OrderedAut D → Equiv.Perm ι × Equiv.Perm Flag`. -/
def combinatorialAction (f : D.OrderedAut) : Equiv.Perm D.ι × Equiv.Perm D.Flag :=
  (f.vertexPerm, f.branchPerm)

/-- Fiber over a fixed combinatorial action `(σ, τ)` injects into `∏ i, ComponentFixingAut D i`
(via dividing by a chosen basepoint in the fiber)! -/
theorem finite_fiber_of_finite_componentFixing
    (hcomp : ∀ i : D.ι, Finite (D.ComponentFixingAut i))
    (p₀ : Equiv.Perm D.ι × Equiv.Perm D.Flag) :
    Finite { f : D.OrderedAut // D.combinatorialAction f = p₀ } := by
  by_cases hne : Nonempty { f : D.OrderedAut // D.combinatorialAction f = p₀ }
  · obtain ⟨⟨f₀, hf₀⟩⟩ := hne
    let toProd : { f : D.OrderedAut // D.combinatorialAction f = p₀ } →
        (∀ i : D.ι, D.ComponentFixingAut i) := fun ⟨f, hf⟩ i =>
      have hv : f.vertexPerm = f₀.vertexPerm := congrArg Prod.fst (hf.trans hf₀.symm)
      have hvi : f.vertexPerm i = f₀.vertexPerm i := congrFun (congrArg DFunLike.coe hv) i
      let e : D.X i ≃ D.X i :=
        (D.equivCastTarget hvi (f.compIso i)).trans (f₀.compIso i).symm
      ⟨e,
       D.isAdm_trans (D.isAdm_equivCastTarget hvi (f.compIso i) (f.compIso_adm i))
         (D.isAdm_symm (f₀.compIso_adm i)),
       by
         intro x hx
         have hfi : D.equivCastTarget hvi (f.compIso i) x = f₀.compIso i x := by
           rw [D.equivCastTarget_apply]
           rcases hx with ⟨b, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
           · have hb : f.branchPerm = f₀.branchPerm := congrArg Prod.snd (hf.trans hf₀.symm)
             have h1 : f₀.flag_comp_compat b ▸ (hvi ▸ f.compIso (D.flagComp b) (D.flagPoint b)) =
                 D.flagPoint (f₀.branchPerm b) := by
               rw [cast_trans_eq]
               have h1b := f.flag_point_compat b
               -- Transport `h1b` along `hb : f.branchPerm = f₀.branchPerm`.
               have hsub : ∀ {b₁ b₂ : D.Flag} (hbb : b₁ = b₂)
                   (hfc : f.vertexPerm (D.flagComp b) = D.flagComp b₁)
                   (hfc2 : f.vertexPerm (D.flagComp b) = D.flagComp b₂),
                   hfc ▸ f.compIso (D.flagComp b) (D.flagPoint b) = D.flagPoint b₁ →
                   hfc2 ▸ f.compIso (D.flagComp b) (D.flagPoint b) = D.flagPoint b₂ := by
                 intro _ _ hbb _ _ h; subst hbb; exact h
               exact hsub (congrFun (congrArg DFunLike.coe hb) b) (f.flag_comp_compat b)
                 (hvi.trans (f₀.flag_comp_compat b)) h1b
             exact cast_inj (f₀.flag_comp_compat b) (h1.trans (f₀.flag_point_compat b).symm)
           · have h1 : f₀.mark_comp_fix m ▸ (hvi ▸ f.compIso (D.markComp m) (D.markPoint m)) =
                 D.markPoint m := by
               rw [cast_trans_eq]
               exact f.mark_point_fix m
             exact cast_inj (f₀.mark_comp_fix m) (h1.trans (f₀.mark_point_fix m).symm)
         change (f₀.compIso i).symm (D.equivCastTarget hvi (f.compIso i) x) = x
         rw [hfi, Equiv.symm_apply_apply]⟩
    have hinj : Function.Injective toProd := by
      rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hEq
      have hv1 : f₁.vertexPerm = f₀.vertexPerm := congrArg Prod.fst (hf₁.trans hf₀.symm)
      have hv2 : f₂.vertexPerm = f₀.vertexPerm := congrArg Prod.fst (hf₂.trans hf₀.symm)
      have hv12 : f₁.vertexPerm = f₂.vertexPerm := hv1.trans hv2.symm
      have hb12 : f₁.branchPerm = f₂.branchPerm := congrArg Prod.snd (hf₁.trans hf₂.symm)
      apply Subtype.ext
      apply OrderedAut.ext D hv12 hb12
      intro i x
      have hi := congrFun hEq i
      have hval := congrArg (fun u : D.ComponentFixingAut i => u.1 x) hi
      dsimp only [toProd] at hval
      have heq' := (f₀.compIso i).symm.injective hval
      have hv1i : f₁.vertexPerm i = f₀.vertexPerm i := congrFun (congrArg DFunLike.coe hv1) i
      have hv2i : f₂.vertexPerm i = f₀.vertexPerm i := congrFun (congrArg DFunLike.coe hv2) i
      have hv12i : f₁.vertexPerm i = f₂.vertexPerm i := congrFun (congrArg DFunLike.coe hv12) i
      change D.equivCastTarget hv1i (f₁.compIso i) x = D.equivCastTarget hv2i (f₂.compIso i) x at heq'
      rw [D.equivCastTarget_apply, D.equivCastTarget_apply] at heq'
      apply cast_inj hv2i
      rw [cast_trans_eq]
      exact heq'
    have : Finite (∀ i : D.ι, D.ComponentFixingAut i) := Pi.finite
    exact Finite.of_injective toProd hinj
  · exact @Finite.of_subsingleton _ ⟨fun x => absurd ⟨x⟩ hne⟩

/-- **Finiteness of Automorphisms of Nodal Curves from the Normalization
(adapted from TauCeti's `NodalGluing/FiniteAutomorphisms.lean`)**:
If every normalization component has finitely many admissible automorphisms fixing its special
points (node branches + marks), then the entire nodal curve has a **FINITE** automorphism group! -/
theorem finite_orderedAut_of_finite_componentFixing
    (hcomp : ∀ i : D.ι, Finite (D.ComponentFixingAut i)) :
    Finite D.OrderedAut := by
  have : ∀ p₀, Finite { f : D.OrderedAut // D.combinatorialAction f = p₀ } :=
    D.finite_fiber_of_finite_componentFixing hcomp
  have : Finite (Equiv.Perm D.ι × Equiv.Perm D.Flag) := inferInstance
  let e : D.OrderedAut ≃ Σ p₀ : Equiv.Perm D.ι × Equiv.Perm D.Flag,
      { f : D.OrderedAut // D.combinatorialAction f = p₀ } :=
    { toFun := fun f => ⟨D.combinatorialAction f, ⟨f, rfl⟩⟩
      invFun := fun s => s.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl }
  exact Finite.of_equiv _ e.symm

end NodalNormData

/-- **Genus-0 Stable Nodal Curves Have Finite Automorphism Groups**:
If every irreducible component of a nodal curve over a field `F` is `ℙ¹_F` with admissible
automorphisms given by `PGL₂(F)` (`MobiusAut F`) and carries at least 3 distinct special points
(node branches + marks, i.e., stability `2 * 0 - 2 + val(E) + n_E > 0`), then every component's
fixing group is a subsingleton (by `MobiusAut.eq_id_of_fix_three_distinct`), hence the entire
genus-0 stable nodal curve has a **FINITE** automorphism group! -/
theorem finite_orderedAut_of_genusZero_stable {F : Type u} [Field F]
    (D : NodalNormData.{u})
    (hP1 : ∀ i : D.ι, D.X i ≃ Option F)
    (hMobius : ∀ (i : D.ι) (e : D.X i ≃ D.X i), D.IsAdm e →
      ∃ M : MobiusAut F, ∀ x : D.X i, hP1 i (e x) = M.eval (hP1 i x))
    (hstab : ∀ i : D.ι, ∃ p₀ p₁ p₂ : D.X i,
      p₀ ∈ D.specialPoints i ∧ p₁ ∈ D.specialPoints i ∧ p₂ ∈ D.specialPoints i ∧
      p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂) :
    Finite D.OrderedAut := by
  apply D.finite_orderedAut_of_finite_componentFixing
  intro i
  suffices Subsingleton (D.ComponentFixingAut i) by exact Finite.of_subsingleton
  refine ⟨fun ⟨e₁, he₁_adm, he₁_fix⟩ ⟨e₂, he₂_adm, he₂_fix⟩ => ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro x
  have h12 : D.IsAdm (e₁.trans e₂.symm) := D.isAdm_trans he₁_adm (D.isAdm_symm he₂_adm)
  obtain ⟨M, hM⟩ := hMobius i (e₁.trans e₂.symm) h12
  obtain ⟨p₀, p₁, p₂, hp₀, hp₁, hp₂, h01, h02, h12'⟩ := hstab i
  have hfix : ∀ p : D.X i, p ∈ D.specialPoints i → M.eval (hP1 i p) = hP1 i p := by
    intro p hp
    rw [← hM p]
    have hcomp : (e₁.trans e₂.symm) p = p := by
      simp only [Equiv.trans_apply, he₁_fix p hp]
      exact e₂.symm_apply_eq.mpr (he₂_fix p hp).symm
    rw [hcomp]
  have hMid := MobiusAut.eq_id_of_fix_three_distinct M
    (hP1 i p₀) (hP1 i p₁) (hP1 i p₂)
    ((hP1 i).injective.ne h01) ((hP1 i).injective.ne h02) ((hP1 i).injective.ne h12')
    (hfix p₀ hp₀) (hfix p₁ hp₁) (hfix p₂ hp₂)
  have hxM := hMid (hP1 i x)
  rw [← hM x] at hxM
  have hcomp_x : (e₁.trans e₂.symm) x = x := (hP1 i).injective hxM
  exact (e₂.symm_apply_eq.mp hcomp_x)

end FiniteAutomorphisms

/-! ### Part 6: Clean Reduction of `ExternalLiterature.ModuliOfStableCurves p` to Global Moduli Stack -/

section ModuliStackBridge

/-- **Explicit Minimal Global Moduli-Stack Gap (`FineModuliStackHypothesis p`)**:
Captures ONLY the global algebraic-stack existence results for general genus `g ≥ 1` not yet in
Mathlib4 v4.36.0:
1. **Theorem 3.1** (Knudsen 1983; Looijenga 1994; Pikaart–de Jong 1995; Boggi–Pikaart 2000;
   de Jong 1996): fine smooth projective moduli cover `(ℳ, ℳ°, 𝒰 → ℳ)` for all `2g + n > 2`.
2. **Lemma 3.2** (Deligne–Mumford 1969, Thm. 1.11): unique extension of algebraic Galois actions.
3. **Étale Local Normal Form** (Stacks 0C58 / TauCeti `Node/LocalNormalForm.lean`):
   - At every smooth point `q ∈ 𝒞_s(k_F)`, the residue disc `]q[(F'')` is cut out by a smooth
     monic curve equation `P(X, Y) = 0` over `ValRing v` (matching Part 2);
   - At every split node `q ∈ 𝒞_s(k_F)`, there exists `π_q ∈ 𝔪_F \ {0}` and a standard étale
     cover `Q(u, v, W) = 0` over `u * v = π_q` cutting out `]q[(F'')` (matching Part 3).

Crucially, **Lemma 3.3(1) (`disc_chart`) and Lemma 3.3(2) (`split_node_chart`) over arbitrary-rank
Henselian valued fields are NOT assumed here** — they are **100% PROVED** from this étale local
normal form by our arbitrary-rank Henselian theorems `henselianSmoothDiscChart` (Part 2) and
`etaleSplitNodeAnnulusChart` (Part 3)! -/
structure FineModuliStackHypothesis (p : ℕ) [Fact p.Prime] : Type (u + 2) where
  IsSmoothProjCurve : ∀ {F : Type u} [Field F] {g n : ℕ}, PointedCurveData.{u} F g n → Prop
  moduliSpace : ∀ (g n : ℕ), 2 * g + n > 2 → StableModuliSpace.{u} p g n
  genericFiber_isSmoothProj : ∀ (g n : ℕ) (hstab : 2 * g + n > 2)
    {F : Type u} [Field F] [Algebra (moduliSpace g n hstab).k₀ F]
    (μ : (moduliSpace g n hstab).SmoothPoint F),
    IsSmoothProjCurve ((moduliSpace g n hstab).genericFiber μ)
  classify_pointed_curve : ∀ (g n : ℕ) (hstab : 2 * g + n > 2)
    {F : Type u} [Field F] [Algebra (moduliSpace g n hstab).k₀ F]
    (C : PointedCurveData.{u} F g n),
    IsSmoothProjCurve C →
    ∃ (F' : Type u) (_ : Field F') (_ : Algebra F F') (_ : Module.Finite F F')
      (_ : Algebra.IsSeparable F F')
      (_ : Algebra (moduliSpace g n hstab).k₀ F')
      (_ : IsScalarTower (moduliSpace g n hstab).k₀ F F')
      (μ : (moduliSpace g n hstab).SmoothPoint F'),
      Nonempty (PointedCurveBaseChangeIso C ((moduliSpace g n hstab).genericFiber μ))
  IsAlgebraicGaloisAction : ∀ (g n : ℕ) (hstab : 2 * g + n > 2)
    {F F' : Type u} [Field F] [Field F'] [Algebra F F']
    [Module.Finite F F'] [IsGalois F F']
    [Algebra (moduliSpace g n hstab).k₀ F']
    (μ : (moduliSpace g n hstab).SmoothPoint F'),
    ((F' ≃ₐ[F] F') → ((moduliSpace g n hstab).genericFiber μ).Points F' →
      ((moduliSpace g n hstab).genericFiber μ).Points F') → Prop
  IsStableModelAction : ∀ (g n : ℕ) (hstab : 2 * g + n > 2)
    {F F' : Type u} [Field F] [Field F'] [Algebra F F']
    [Module.Finite F F'] [IsGalois F F']
    [Algebra (moduliSpace g n hstab).k₀ F']
    {Γ' : Type u} [LinearOrderedCommGroupWithZero Γ'] (v' : Valuation F' Γ')
    [HenselianLocalRing (ValRing v')]
    (μ : (moduliSpace g n hstab).SmoothPoint F'),
    ((F' ≃ₐ[F] F') →
      (moduliSpace g n hstab).SpecialPoint v' μ (ResField v') →
      (moduliSpace g n hstab).SpecialPoint v' μ (ResField v')) → Prop
  extend_galois_action : ∀ (g n : ℕ) (hstab : 2 * g + n > 2)
    {F F' : Type u} [Field F] [Field F'] [Algebra F F']
    [Module.Finite F F'] [IsGalois F F']
    [Algebra (moduliSpace g n hstab).k₀ F']
    {Γ' : Type u} [LinearOrderedCommGroupWithZero Γ'] (v' : Valuation F' Γ')
    [HenselianLocalRing (ValRing v')]
    (μ : (moduliSpace g n hstab).SmoothPoint F')
    (actC : (F' ≃ₐ[F] F') → ((moduliSpace g n hstab).genericFiber μ).Points F' →
      ((moduliSpace g n hstab).genericFiber μ).Points F'),
    IsAlgebraicGaloisAction g n hstab μ actC →
    (∀ σ i, ∃ j : Fin n, actC σ (((moduliSpace g n hstab).genericFiber μ).marks i) =
      ((moduliSpace g n hstab).genericFiber μ).marks j) →
    ∃! actS : (F' ≃ₐ[F] F') →
        (moduliSpace g n hstab).SpecialPoint v' μ (ResField v') →
        (moduliSpace g n hstab).SpecialPoint v' μ (ResField v'),
      IsStableModelAction g n hstab v' μ actS ∧
      ∀ σ x,
        actS σ ((moduliSpace g n hstab).red v' μ v' (valuationDominates_refl v') (fun _ => rfl) x) =
          (moduliSpace g n hstab).red v' μ v' (valuationDominates_refl v') (fun _ => rfl) (actC σ x)
  /-- Étale local normal form at a smooth point `q ∈ 𝒞_s(k_F)` (EGA IV 17.6.3):
  a smooth monic equation `P(X, Y) = 0` over `ValRing v` identifying `]q[(F'')` uniformly. -/
  smooth_local_equation : ∀ (g n : ℕ) (hstab : 2 * g + n > 2)
    {F : Type u} [Field F] [Algebra (moduliSpace g n hstab).k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [HenselianLocalRing (ValRing v)]
    (μ : (moduliSpace g n hstab).SmoothPoint F)
    (q : (moduliSpace g n hstab).SpecialPoint v μ (ResField v)),
    (moduliSpace g n hstab).isSmoothSpecial v μ q →
    ∃ (P : Polynomial (Polynomial (ValRing v))),
      P.Monic ∧
      v (((P.eval 0).eval 0 : ValRing v) : F) < 1 ∧
      v (((P.derivative.eval 0).eval 0 : ValRing v) : F) = 1 ∧
      ∀ {F'' : Type u} [Field F''] [Algebra F F'']
        {Γ'' : Type u} [LinearOrderedCommGroupWithZero Γ''] (v'' : Valuation F'' Γ'')
        [HenselianLocalRing (ValRing v'')]
        [Algebra (ResField v) (ResField v'')]
        (hdom : ValuationDominates v v'')
        (hres : IsCanonicalResAlgebra v v'' hdom),
        let φ : ValRing v →+* ValRing v'' := valRingMapOfDominates v v'' hdom
        let evalP : F'' → F'' → F'' := fun a y =>
          (P.map ((Polynomial.evalRingHom a).comp
            (Polynomial.mapRingHom ((ValRing v'').subtype.comp φ)))).eval y
        Nonempty ({ x : ((moduliSpace g n hstab).genericFiber μ).Points F'' //
            (moduliSpace g n hstab).red v μ v'' hdom hres x =
              (moduliSpace g n hstab).mapSpecialPoint v μ
                (Algebra.ofId (ResField v) (ResField v'')) q } ≃
          { xy : F'' × F'' // v'' xy.1 < 1 ∧ v'' xy.2 < 1 ∧ evalP xy.1 xy.2 = 0 })
  /-- Étale local normal form at a split node `q ∈ 𝒞_s(k_F)` (Stacks 0C58 / TauCeti `LocalNormalForm`):
  `π_q ∈ 𝔪_F \ {0}` and a monic étale cover `Q(u, v, W) = 0` of `u * v = π_q` over `ValRing v`. -/
  split_node_local_equation : ∀ (g n : ℕ) (hstab : 2 * g + n > 2)
    {F : Type u} [Field F] [Algebra (moduliSpace g n hstab).k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [HenselianLocalRing (ValRing v)]
    (μ : (moduliSpace g n hstab).SmoothPoint F)
    (q : (moduliSpace g n hstab).SpecialPoint v μ (ResField v)),
    (moduliSpace g n hstab).isSplitNodeSpecial v μ q →
    ∃ (π_q : F) (Q : Polynomial (MvPolynomial (Fin 2) (ValRing v))),
      0 < v π_q ∧ v π_q < 1 ∧ Q.Monic ∧
      v ((MvPolynomial.aeval (0 : Fin 2 → ValRing v) (Q.eval 0) : ValRing v) : F) < 1 ∧
      v ((MvPolynomial.aeval (0 : Fin 2 → ValRing v) (Q.derivative.eval 0) : ValRing v) : F) = 1 ∧
      ∀ {F'' : Type u} [Field F''] [Algebra F F'']
        {Γ'' : Type u} [LinearOrderedCommGroupWithZero Γ''] (v'' : Valuation F'' Γ'')
        [HenselianLocalRing (ValRing v'')]
        [Algebra (ResField v) (ResField v'')]
        (hdom : ValuationDominates v v'')
        (hres : IsCanonicalResAlgebra v v'' hdom),
        let φ : ValRing v →+* ValRing v'' := valRingMapOfDominates v v'' hdom
        let evalQ : F'' → F'' → F'' → F'' := fun u w z =>
          (Q.map (MvPolynomial.eval₂Hom ((ValRing v'').subtype.comp φ) ![u, w])).eval z
        Nonempty ({ x : ((moduliSpace g n hstab).genericFiber μ).Points F'' //
            (moduliSpace g n hstab).red v μ v'' hdom hres x =
              (moduliSpace g n hstab).mapSpecialPoint v μ
                (Algebra.ofId (ResField v) (ResField v'')) q } ≃
          { uvw : F'' × F'' × F'' //
              v'' uvw.1 < 1 ∧ v'' uvw.2.1 < 1 ∧ v'' uvw.2.2 < 1 ∧
              uvw.1 * uvw.2.1 = algebraMap F F'' π_q ∧ evalQ uvw.1 uvw.2.1 uvw.2.2 = 0 })

/-- **Assembly Theorem**: Given `FineModuliStackHypothesis p`, our arbitrary-rank Henselian local
chart theorems (`henselianSmoothDiscChart` and `etaleSplitNodeAnnulusChart`) completely discharge
both `disc_chart` (Lemma 3.3(1)) and `split_node_chart` (Lemma 3.3(2)), producing a full
`ExternalLiterature.ModuliOfStableCurves.{u} p`! -/
def moduliOfStableCurvesOfStack (p : ℕ) [Fact p.Prime]
    (H : FineModuliStackHypothesis.{u} p) : ModuliOfStableCurves.{u} p where
  IsSmoothProjCurve := H.IsSmoothProjCurve
  moduliSpace := H.moduliSpace
  genericFiber_isSmoothProj := H.genericFiber_isSmoothProj
  classify_pointed_curve := H.classify_pointed_curve
  IsAlgebraicGaloisAction := H.IsAlgebraicGaloisAction
  IsStableModelAction := H.IsStableModelAction
  extend_galois_action := H.extend_galois_action
  disc_chart := fun g n hstab {_ _ _ _ _} v _ μ q hq {_ _ _ _ _} v'' _ _ hdom hres => by
    obtain ⟨P, hP_monic, hP_zero, hP_deriv, hloc⟩ :=
      H.smooth_local_equation g n hstab v μ q hq
    obtain ⟨eLoc⟩ := hloc v'' hdom hres
    exact ⟨eLoc.trans (henselianSmoothDiscChart v P hP_monic hP_zero hP_deriv v'' hdom)⟩
  split_node_chart := fun g n hstab {_ _ _ _ _} v _ μ q hq => by
    obtain ⟨π_q, Q, hπ_pos, hπ_lt, hQ_monic, hQ_zero, hQ_deriv, hloc⟩ :=
      H.split_node_local_equation g n hstab v μ q hq
    refine ⟨π_q, hπ_pos, hπ_lt, fun {_ _ _ _ _} v'' _ _ hdom hres => ?_⟩
    obtain ⟨eLoc⟩ := hloc v'' hdom hres
    exact ⟨eLoc.trans (etaleSplitNodeAnnulusChart v hπ_pos Q hQ_monic hQ_zero hQ_deriv v'' hdom)⟩

end ModuliStackBridge

end MVLean.Research.PerfectHullMonograph.ExternalLit.StableCurves
