/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Algebra.ValuedFields.Basic
import MVLean.Algebra.ValuedFields.Henselian
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Valuation.RankOne
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Computability.RE
import Mathlib.Computability.Reduce
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# External Published Literature Interfaces for the Perfect Hull Monograph

This module isolates, cleanly and explicitly as typed Lean 4 `structure` interfaces, the **only**
published external theorems used in *"Artin–Schreier non-covering in families and the model theory
of the perfect hull of `𝔽_p((t))`"* (`paper.tex`, v5) that are not yet available in Mathlib4
v4.36.0.

By packaging these published external theorems as typed structures rather than global `axiom`
declarations, every theorem in `MVLean.Research.PerfectHullMonograph` remains 100% axiom-clean
(`#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`), and each sub-structure
can be independently proved and instantiated (e.g. under `ExternalLit/`).

## Encapsulated External Literature (Matching `paper.tex` v5 1-to-1)

1. **`ModuliOfStableCurves`**:
   - **Theorem 3.1 (`thm:moduli`)**: Smooth projective fine moduli scheme `ℳ` over a finite field
     `k₀` of char `p` with dense smooth locus `ℳ°` and universal stable `n`-pointed genus-`g`
     curve `𝒰 → ℳ` (Knudsen 1983; Looijenga 1994; Pikaart–de Jong 1995; Boggi–Pikaart 2000;
     de Jong 1996).
   - **Lemma 3.2 (`lem:Galoisfamily`)**: Unique extension of pointed stable curve isomorphisms and
     compatible finite group actions over normal bases (Deligne–Mumford 1969, Thm. 1.11 + ZMT).
   - **Lemma 3.3 (`lem:charts`)**: Valuative criterion of properness for arbitrary valuation rings
     (EGA II 7.3.8) and uniform local disc / split-node charts (EGA IV 17.8.2; Deligne–Mumford
     pp. 79–83) over any Henselian valued field of arbitrary rank.
2. **`AlgebraicDiagonals`**:
   - Algebraicity and effective defining polynomials of partial diagonals of multivariate algebraic
     power series in characteristic `p` (Deligne 1984; Sharif–Woodcock 1988; Adamczewski–Bell
     2013), together with étale-regular realizations of scaled Laurent-coefficient powers
     `Ã_{k,n} = a_n(τ^{m₀} b_k)^{p^E}` on affine étale refinements `𝒱'_r → 𝒱` covering a connected
     boundary divisor `Δ_𝒱 = V(τ)` (EGA IV 17.6.3, 18.5.11; v5 **Proposition 3.4** (`m₀ = 0`) and
     **Remark 3.5** (`m₀ = 1`, canonical dualizing-sheaf basis `b_k = ω_k / dx`, with `E ≥ 1` when
     `p = 2`)).
3. **`BerkovichTypeII`**:
   - Type-II points of Berkovich analytifications of smooth projective curves over complete rank-1
     valued fields (Berkovich 1990; Baker–Payne–Rabinoff 2013 §5): type-II valuation `v_η`,
     residue curve function field `k(C_η)`, closed-point vanishing order at tangent directions
     `ζ_D`, open residue disc coordinate `Z` with Gauss norm `v_D = v_η`, and annulus circle Gauss
     valuations `v_{η_γ}` at rational radii `γ ∈ (0, v(π_q)) ∩ ℚ Γ_L` with `C_{η_γ} ≅ ℙ¹`.
4. **`ACVFCompleteness`**:
   - Completeness of the first-order theory `ACVF_{p,p}` of algebraically closed nontrivially
     valued fields of characteristic `p` (Robinson 1956), together with existence of a complete
     rank-1 model (`ℂ_p^♭`).
5. **`NodalCurveRiemannRoch`**:
   - Serre's Cartier operator `𝒞 : Ω_{K(C)} → Ω_{K(C)}` on smooth projective curves in char `p`
     (Serre 1958) and cohomology/base change for nodal curves (EGA III 7.7.5 + Serre duality)
     yielding the free dualizing-sheaf basis of **Remark 3.5** and the adapted integral section
     existence of **Lemma 4.14 (`lem:xexists`)**.
6. **`TateResidueTrace`**:
   - Tate's trace formula for residues (Tate 1968, (R6)) and Schmid–Witt orthogonality for
     logarithmic differentials on equal-characteristic-`p` local fields (Serre *Local Fields*
     Ch. XIV §5), used in **Lemma 5.3 (`lem:infinite`)**.
7. **`KartasTiltingReduction`**:
   - Effective computability reduction from the first-order valued-field theory of
     `ℚ_p(p^{1/p^∞})` to the theory of `(𝔽_p((t))^{1/p^∞}, t)` (Kartas *ANT* 2024, Cor. A;
     Jahnke–Kartas *JAMS* 2025), used in **Corollary 1.2(3)**.
8. **`ExternalLiterature`**: Top-level bundle combining all seven interfaces.

## Valuation Sign Convention
Mathlib's `Valuation K Γ₀` is **multiplicative** (`v 0 = 0`, `v 1 = 1`, `ValRing v = {x | v x ≤ 1}`,
`MaxIdeal v = {x | v x < 1}`). Under the additive convention of `paper.tex` (`val_add x = -log(v x)`
for rank-1 valuations `v : Valuation K ℝ≥0`), `0 < val_add(a) < val_add(π_q)` corresponds
precisely to `v π_q < v a ∧ v a < 1`, and `min_n (val_add(a_n) + n * γ)` corresponds to
`sup_n (v(a_n) * exp(-n * γ))`.
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph

open MVLean.Algebra.ValuedFields
open scoped NNReal

universe u v w

/-! ### Part 0: First-Order Valued Field Languages (`ℒ_val^pure`, `ℒ_val`, `ℒ_1v`) & Helpers -/

section FirstOrderLanguages

/-- Function symbols of the pure 1-sorted valued field language `ℒ_val^pure`: `{0, 1, +, -, *}`. -/
inductive ValPureFunc : ℕ → Type
  | zero : ValPureFunc 0
  | one : ValPureFunc 0
  | neg : ValPureFunc 1
  | add : ValPureFunc 2
  | mul : ValPureFunc 2
  deriving DecidableEq

/-- Relation symbols of `ℒ_val^pure`: the unary predicate `𝒪` for the valuation ring. -/
inductive ValPureRel : ℕ → Type
  | isValRing : ValPureRel 1
  deriving DecidableEq

/-- The pure 1-sorted first-order language `ℒ_val^pure` of valued fields (without distinguished
uniformizer `t`), used for `ACVF_{p,p}`, Proposition 3.9, and `ℚ_p(p^{1/p^∞})`. -/
def LvalPure : FirstOrder.Language.{0, 0} where
  Functions := ValPureFunc
  Relations := ValPureRel

/-- Canonical `LvalPure`-structure on a field `K` equipped with a valuation subring `𝒪`. -/
@[instance_reducible]
def lvalPureStructureOfSubring {K : Type u} [Field K] (𝒪 : ValuationSubring K) :
    LvalPure.Structure K where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .neg, x => -(x 0)
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  RelMap
    | .isValRing, x => x 0 ∈ 𝒪

/-- Canonical `LvalPure`-structure on a valued field `(K, v)` via `ValRing v`. -/
@[instance_reducible]
def lvalPureStructure {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) : LvalPure.Structure K :=
  lvalPureStructureOfSubring (ValRing v)

/-- Any field homomorphism `f : F →+* E` preserving and reflecting valuation subrings induces a
genuine `FirstOrder.Language.Embedding` in `LvalPure`. -/
def lvalPureEmbedding {F : Type u} [Field F] {E : Type v} [Field E]
    (𝒪F : ValuationSubring F) (𝒪E : ValuationSubring E)
    (f : F →+* E) (hf : ∀ x : F, x ∈ 𝒪F ↔ f x ∈ 𝒪E) :
    @FirstOrder.Language.Embedding LvalPure F E
      (lvalPureStructureOfSubring 𝒪F) (lvalPureStructureOfSubring 𝒪E) :=
  letI := lvalPureStructureOfSubring 𝒪F
  letI := lvalPureStructureOfSubring 𝒪E
  { toFun := f
    inj' := f.injective
    map_fun' := by
      intro n fn x
      cases fn with
      | zero => exact f.map_zero
      | one => exact f.map_one
      | neg => exact f.map_neg (x 0)
      | add => exact f.map_add (x 0) (x 1)
      | mul => exact f.map_mul (x 0) (x 1)
    map_rel' := by
      intro n r x
      cases r with
      | isValRing => exact (hf (x 0)).symm }

/-- Function symbols of `ℒ_val`: ring operations `{0, 1, +, -, *}` plus constant `t`. -/
inductive ValFunc : ℕ → Type
  | zero : ValFunc 0
  | one : ValFunc 0
  | tConst : ValFunc 0
  | neg : ValFunc 1
  | add : ValFunc 2
  | mul : ValFunc 2
  deriving DecidableEq

/-- The 1-sorted first-order language `ℒ_val` of valued fields with constant `t` and valuation
ring predicate `𝒪` (`paper.tex` §1.2). -/
def Lval : FirstOrder.Language.{0, 0} where
  Functions := ValFunc
  Relations := ValPureRel

/-- Canonical `Lval`-structure on a field `K` with valuation subring `𝒪` and parameter `t₀ : K`. -/
@[instance_reducible]
def lvalStructureOfSubring {K : Type u} [Field K] (𝒪 : ValuationSubring K) (t₀ : K) :
    Lval.Structure K where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .tConst, _ => t₀
    | .neg, x => -(x 0)
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  RelMap
    | .isValRing, x => x 0 ∈ 𝒪

/-- Relation symbols of `ℒ_1v`: valuation ring `𝒪` plus 1-variable polynomial solvability
predicates `Sol_d` of arity `d + 1` for every `d ≥ 1` (`paper.tex` §1.2). -/
inductive L1vRel : ℕ → Type
  | isValRing : L1vRel 1
  | sol (d : ℕ) (hd : 1 ≤ d) : L1vRel (d + 1)
  deriving DecidableEq

/-- The expanded 1-sorted language `ℒ_1v = ℒ_val ∪ {Sol_d : d ≥ 1}` in which `T_mc` is
model-complete (`paper.tex` §1.2). -/
def L1v : FirstOrder.Language.{0, 0} where
  Functions := ValFunc
  Relations := L1vRel

/-- Canonical `L1v`-structure on a field `K` with valuation subring `𝒪` and constant `t₀ : K`,
interpreting `Sol_d(a₀, ..., a_d)` as `∃ y, ∑ i : Fin (d + 1), a_i * y^i = 0`. -/
@[instance_reducible]
def l1vStructureOfSubring {K : Type u} [Field K] (𝒪 : ValuationSubring K) (t₀ : K) :
    L1v.Structure K where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .tConst, _ => t₀
    | .neg, x => -(x 0)
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  RelMap
    | .isValRing, x => x 0 ∈ 𝒪
    | .sol d _, a => ∃ y : K, ∑ i : Fin (d + 1), a i * y ^ i.val = 0

/-- A valuation `v` on a field `K` is nontrivial iff its valuation subring `ValRing v` is proper
(`ValRing v ≠ ⊤`). -/
theorem valRing_ne_top_of_isNontrivial {K : Type u} [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) [hv : v.IsNontrivial] :
    ValRing v ≠ ⊤ := by
  intro htop
  obtain ⟨x, hx0, hx1⟩ := hv.exists_val_nontrivial
  rcases lt_or_gt_of_ne hx1 with hlt | hgt
  · have hinv_mem : x⁻¹ ∈ ValRing v := by rw [htop]; trivial
    have hinv_le : v x⁻¹ ≤ 1 := hinv_mem
    rw [map_inv₀] at hinv_le
    have hpos : 0 < v x := zero_lt_iff.mpr hx0
    have h1 : 1 ≤ v x := by
      have := mul_le_mul_of_nonneg_left hinv_le (le_of_lt hpos)
      rwa [mul_inv_cancel₀ hx0, mul_one] at this
    exact not_lt_of_ge h1 hlt
  · have hx_mem : x ∈ ValRing v := by rw [htop]; trivial
    exact not_le_of_gt hgt hx_mem

/-- Canonical local ring homomorphism `ValRing vF →+* ValRing vE` induced by an algebra map
along which `vE` extends `vF`. -/
def valRingMapOfExtends {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
    {Γ₀ : Type w} [LinearOrderedCommGroupWithZero Γ₀]
    (vF : Valuation F Γ₀) (vE : Valuation E Γ₀)
    (hext : ∀ a : F, vE (algebraMap F E a) = vF a) :
    ValRing vF →+* ValRing vE where
  toFun a := ⟨algebraMap F E a.1, by
    change vE (algebraMap F E a.1) ≤ 1
    rw [hext]; exact a.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.1 b.1)

theorem isLocalHom_valRingMapOfExtends {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
    {Γ₀ : Type w} [LinearOrderedCommGroupWithZero Γ₀]
    (vF : Valuation F Γ₀) (vE : Valuation E Γ₀)
    (hext : ∀ a : F, vE (algebraMap F E a) = vF a) :
    IsLocalHom (valRingMapOfExtends vF vE hext) where
  map_nonunit a ha := by
    rw [isUnit_valRing_iff] at ha ⊢
    change vE (algebraMap F E a.1) = 1 at ha
    rwa [hext] at ha

/-- Canonical residue-field homomorphism `ResField vF →+* ResField vE` induced by an extending
valuation `vE` on `E / F`. -/
def resFieldMapOfExtends {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
    {Γ₀ : Type w} [LinearOrderedCommGroupWithZero Γ₀]
    (vF : Valuation F Γ₀) (vE : Valuation E Γ₀)
    (hext : ∀ a : F, vE (algebraMap F E a) = vF a) :
    ResField vF →+* ResField vE :=
  letI : IsLocalHom (valRingMapOfExtends vF vE hext) :=
    isLocalHom_valRingMapOfExtends vF vE hext
  IsLocalRing.ResidueField.map (valRingMapOfExtends vF vE hext)

/-- Canonical `Algebra (ResField vF) (ResField vE)` induced by an extending valuation `vE`. -/
@[instance_reducible]
def resFieldAlgebraOfExtends {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
    {Γ₀ : Type w} [LinearOrderedCommGroupWithZero Γ₀]
    (vF : Valuation F Γ₀) (vE : Valuation E Γ₀)
    (hext : ∀ a : F, vE (algebraMap F E a) = vF a) :
    Algebra (ResField vF) (ResField vE) :=
  (resFieldMapOfExtends vF vE hext).toAlgebra

/-- A model of `ACVF_{p,p}`: an algebraically closed nontrivially valued field of equicharacteristic
`p` (arbitrary valuation rank). -/
structure ACVFModel (p : ℕ) [Fact p.Prime] : Type (u + 1) where
  Carrier : Type u
  [instField : Field Carrier]
  [instCharP : CharP Carrier p]
  [instAlgClosed : IsAlgClosed Carrier]
  valRing : ValuationSubring Carrier
  nontrivial_valRing : valRing ≠ ⊤

attribute [instance] ACVFModel.instField ACVFModel.instCharP ACVFModel.instAlgClosed

/-- Every `ACVFModel p` carries its canonical `LvalPure`-structure. -/
@[instance_reducible]
def ACVFModel.toLvalPureStructure {p : ℕ} [Fact p.Prime] (M : ACVFModel.{u} p) :
    LvalPure.Structure M.Carrier :=
  lvalPureStructureOfSubring M.valRing

/-- Cauchy completeness of a rank-1 valued field `(K, v : Valuation K ℝ≥0)`. -/
def IsCauchyCompleteRankOne {K : Type u} [Field K] (v : Valuation K ℝ≥0) : Prop :=
  ∀ a : ℕ → K,
    (∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → v (a m - a n) < ε) →
    ∃ x : K, ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → v (a n - x) < ε

/-- A complete rank-1 algebraically closed nontrivially valued field of characteristic `p`
(e.g. `ℂ_p^♭ = \widehat{\overline{𝔽_p((t))}}`). -/
structure CompleteRankOneACVF (p : ℕ) [Fact p.Prime] : Type (u + 1) where
  Carrier : Type u
  [instField : Field Carrier]
  [instCharP : CharP Carrier p]
  [instAlgClosed : IsAlgClosed Carrier]
  val : Valuation Carrier ℝ≥0
  [instNontrivial : val.IsNontrivial]
  complete : IsCauchyCompleteRankOne val

attribute [instance] CompleteRankOneACVF.instField CompleteRankOneACVF.instCharP
  CompleteRankOneACVF.instAlgClosed CompleteRankOneACVF.instNontrivial

/-- Forgetful conversion from a complete rank-1 model of `ACVF_{p,p}` to an `ACVFModel`. -/
def CompleteRankOneACVF.toACVFModel {p : ℕ} [Fact p.Prime] (M : CompleteRankOneACVF.{u} p) :
    ACVFModel.{u} p where
  Carrier := M.Carrier
  valRing := ValRing M.val
  nontrivial_valRing := valRing_ne_top_of_isNontrivial M.val

/-- An affine algebraic chart `𝒱 ⊆ 𝔸^m_{k₁}` defined by finitely many polynomial equations over a
base ring `k₁`. Regular functions on `𝒱` are represented by `MvPolynomial (Fin m) k₁`, and
`R`-points are tuples `P : Fin m → R` annihilating the defining equations. -/
structure AffineChart (k₁ : Type*) [CommRing k₁] where
  ambientDim : ℕ
  eqs : Finset (MvPolynomial (Fin ambientDim) k₁)

/-- `R`-valued points of an `AffineChart k₁` for any `k₁`-algebra `R`. -/
def AffineChart.Point {k₁ : Type*} [CommRing k₁] (V : AffineChart k₁)
    (R : Type u) [CommRing R] [Algebra k₁ R] : Type u :=
  { P : Fin V.ambientDim → R // ∀ f ∈ V.eqs, MvPolynomial.aeval P f = 0 }

/-- Map an `R`-point of an affine chart along a `k₁`-algebra homomorphism `R →ₐ[k₁] S`. -/
def AffineChart.mapPoint {k₁ : Type*} [CommRing k₁] (V : AffineChart k₁)
    {R : Type u} [CommRing R] [Algebra k₁ R]
    {S : Type v} [CommRing S] [Algebra k₁ S]
    (φ : R →ₐ[k₁] S) (P : V.Point R) : V.Point S :=
  ⟨fun i => φ (P.1 i), fun f hf => by
    have h := AlgHom.congr_fun (MvPolynomial.comp_aeval (f := P.1) φ) f
    simp only [AlgHom.comp_apply] at h
    rw [← h, P.2 f hf, map_zero]⟩

/-- Evaluation of a regular function `g ∈ k₁[x₁, ..., x_m]` at an `R`-point of `V`. -/
def AffineChart.evalReg {k₁ : Type*} [CommRing k₁] {V : AffineChart k₁}
    {R : Type u} [CommRing R] [Algebra k₁ R]
    (g : MvPolynomial (Fin V.ambientDim) k₁) (P : V.Point R) : R :=
  MvPolynomial.aeval P.1 g

theorem AffineChart.evalReg_mapPoint {k₁ : Type*} [CommRing k₁] {V : AffineChart k₁}
    {R : Type u} [CommRing R] [Algebra k₁ R]
    {S : Type v} [CommRing S] [Algebra k₁ S]
    (φ : R →ₐ[k₁] S) (g : MvPolynomial (Fin V.ambientDim) k₁) (P : V.Point R) :
    V.evalReg g (V.mapPoint φ P) = φ (V.evalReg g P) := by
  unfold AffineChart.evalReg AffineChart.mapPoint
  have h := AlgHom.congr_fun (MvPolynomial.comp_aeval (f := P.1) φ) g
  simpa only [AlgHom.comp_apply, Function.comp_def] using h.symm

/-- Algorithmic decidability of a first-order theory `T` relative to a Gödel encoding
`enc : L.Sentence ↪ ℕ`, defined via Mathlib's genuine `ComputablePred` (non-vacuous: excludes
classical `DecidablePred`). -/
def IsDecidableTheory {L : FirstOrder.Language.{0, 0}} (enc : L.Sentence ↪ ℕ) (T : L.Theory) :
    Prop :=
  ComputablePred (fun n : ℕ => ∃ φ : L.Sentence, enc φ = n ∧ φ ∈ T)

/-- Recursive enumerability of a first-order theory `T` relative to `enc : L.Sentence ↪ ℕ`,
defined via Mathlib's genuine `REPred`. -/
def IsRETheory {L : FirstOrder.Language.{0, 0}} (enc : L.Sentence ↪ ℕ) (T : L.Theory) :
    Prop :=
  REPred (fun n : ℕ => ∃ φ : L.Sentence, enc φ = n ∧ φ ∈ T)

/-- Additive real valuation associated to a multiplicative rank-1 valuation
`v : Valuation L ℝ≥0`: sends `0 ↦ ⊤` and `x ≠ 0 ↦ -Real.log (v x)`. -/
def addValReal {L : Type u} [Field L] (v : Valuation L ℝ≥0) (x : L) : WithTop ℝ :=
  open Classical in
  if x = 0 then ⊤ else ((-Real.log ((v x : ℝ)) : ℝ) : WithTop ℝ)

theorem addValReal_zero {L : Type u} [Field L] (v : Valuation L ℝ≥0) :
    addValReal v 0 = ⊤ := by
  unfold addValReal
  simp

theorem addValReal_ne_zero {L : Type u} [Field L] (v : Valuation L ℝ≥0) {x : L} (hx : x ≠ 0) :
    addValReal v x = ((-Real.log ((v x : ℝ)) : ℝ) : WithTop ℝ) := by
  unfold addValReal
  simp [hx]

/-- The additive value group `Γ_L ⊆ ℝ` of a rank-1 valuation `v : Valuation L ℝ≥0`. -/
def addValGroup {L : Type u} [Field L] (v : Valuation L ℝ≥0) : Set ℝ :=
  { r : ℝ | ∃ x : L, x ≠ 0 ∧ r = -Real.log (v x : ℝ) }

/-- The divisible hull `ℚ · Γ_L ⊆ ℝ` of the additive value group of a rank-1 valuation `v`. -/
def addValDivHull {L : Type u} [Field L] (v : Valuation L ℝ≥0) : Set ℝ :=
  { r : ℝ | ∃ (q : ℚ) (γ : ℝ), γ ∈ addValGroup v ∧ r = (q : ℝ) * γ }

/-- Dominance of a valuation ring `𝒪''` of `F''` over a valuation ring `𝒪` of `F` along an
algebra map `F → F''`: `x ∈ 𝒪 ↔ algebraMap F F'' x ∈ 𝒪''` and maximal ideal pulls back to
maximal ideal. -/
def ValuationDominates {F : Type u} [Field F] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {F'' : Type u} [Field F''] [Algebra F F'']
    {Γ'' : Type u} [LinearOrderedCommGroupWithZero Γ''] (v'' : Valuation F'' Γ'') : Prop :=
  (∀ x : F, v x ≤ 1 ↔ v'' (algebraMap F F'' x) ≤ 1) ∧
  (∀ x : F, v x < 1 ↔ v'' (algebraMap F F'' x) < 1)

/-- Reflexivity of `ValuationDominates`. -/
theorem valuationDominates_refl {F : Type u} [Field F] {Γ₀ : Type u}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) :
    ValuationDominates v v :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- Canonical local ring homomorphism `ValRing v →+* ValRing v''` induced by
`ValuationDominates v v''`. -/
def valRingMapOfDominates {F : Type u} [Field F] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {F'' : Type u} [Field F''] [Algebra F F'']
    {Γ'' : Type u} [LinearOrderedCommGroupWithZero Γ''] (v'' : Valuation F'' Γ'')
    (hdom : ValuationDominates v v'') :
    ValRing v →+* ValRing v'' where
  toFun a := ⟨algebraMap F F'' a.1, (hdom.1 a.1).mp a.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.1 b.1)

theorem isLocalHom_valRingMapOfDominates {F : Type u} [Field F] {Γ₀ : Type u}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    {F'' : Type u} [Field F''] [Algebra F F'']
    {Γ'' : Type u} [LinearOrderedCommGroupWithZero Γ''] (v'' : Valuation F'' Γ'')
    (hdom : ValuationDominates v v'') :
    IsLocalHom (valRingMapOfDominates v v'' hdom) where
  map_nonunit a ha := by
    rw [isUnit_valRing_iff] at ha ⊢
    change v'' (algebraMap F F'' a.1) = 1 at ha
    have hle : v a.1 ≤ 1 := a.2
    have hnotlt : ¬ v a.1 < 1 := by
      intro hlt
      have hlt'' := (hdom.2 a.1).mp hlt
      rw [ha] at hlt''
      exact lt_irrefl 1 hlt''
    exact le_antisymm hle (not_lt.mp hnotlt)

/-- Compatibility predicate pinning an `Algebra (ResField v) (ResField v'')` instance to the
canonical residue map induced by `ValuationDominates v v''` (satisfied definitionally by
`Algebra.id (ResField v)` when `F'' = F, v'' = v`, and by `IsLocalRing.ResidueField.map` in
general). -/
def IsCanonicalResAlgebra {F : Type u} [Field F] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {F'' : Type u} [Field F''] [Algebra F F'']
    {Γ'' : Type u} [LinearOrderedCommGroupWithZero Γ''] (v'' : Valuation F'' Γ'')
    [Algebra (ResField v) (ResField v'')] (hdom : ValuationDominates v v'') : Prop :=
  ∀ a : ValRing v,
    algebraMap (ResField v) (ResField v'') (resMap v a) =
      resMap v'' (valRingMapOfDominates v v'' hdom a)

/-- Degree of an element `h` of a field extension `K_C / L`: `0` if `h` is algebraic over `L`,
and `Module.finrank (IntermediateField.adjoin L {h}) K_C` if `h` is transcendental over `L`. -/
def funcDeg (L : Type u) [Field L] {K_C : Type u} [Field K_C] [Algebra L K_C] (h : K_C) : ℕ :=
  open Classical in
  if IsAlgebraic L h then 0 else Module.finrank (IntermediateField.adjoin L ({h} : Set K_C)) K_C

end FirstOrderLanguages

/-! ### Interface 1: Moduli of Stable Curves (`paper.tex` Thm 3.1, Lem 3.2, Lem 3.3) -/

section ModuliInterface

/-- Algebraic data of an `n`-pointed smooth projective geometrically connected curve `C/F` of
genus `g`: functorial rational points, function field `F(C)`, and `n` distinct `F`-marks. -/
structure PointedCurveData (F : Type u) [Field F] (g n : ℕ) : Type (u + 1) where
  Points : ∀ (E : Type u) [Field E] [Algebra F E], Type u
  mapPoints : ∀ {E₁ E₂ : Type u} [Field E₁] [Field E₂] [Algebra F E₁] [Algebra F E₂],
    (E₁ →ₐ[F] E₂) → Points E₁ → Points E₂
  mapPoints_injective : ∀ {E₁ E₂ : Type u} [Field E₁] [Field E₂] [Algebra F E₁] [Algebra F E₂]
    (φ : E₁ →ₐ[F] E₂), Function.Injective (mapPoints φ)
  mapPoints_id : ∀ {E : Type u} [Field E] [Algebra F E] (x : Points E),
    mapPoints (AlgHom.id F E) x = x
  mapPoints_comp : ∀ {E₁ E₂ E₃ : Type u} [Field E₁] [Field E₂] [Field E₃]
    [Algebra F E₁] [Algebra F E₂] [Algebra F E₃]
    (φ : E₁ →ₐ[F] E₂) (ψ : E₂ →ₐ[F] E₃) (x : Points E₁),
    mapPoints (ψ.comp φ) x = mapPoints ψ (mapPoints φ x)
  FunctionField : Type u
  [instFieldFF : Field FunctionField]
  [instAlgFF : Algebra F FunctionField]
  marks : Fin n → Points F
  marks_injective : Function.Injective marks

attribute [instance] PointedCurveData.instFieldFF PointedCurveData.instAlgFF

/-- An isomorphism over an extension `F' / F` between the base change of `C₁/F` to `F'` and a
pointed curve `C₂/F'`, identifying `E`-points compatibly for every extension `E/F'` and
identifying marked sections. -/
structure PointedCurveBaseChangeIso {F F' : Type u} [Field F] [Field F'] [Algebra F F'] {g n : ℕ}
    (C₁ : PointedCurveData.{u} F g n) (C₂ : PointedCurveData.{u} F' g n) : Type (u + 1) where
  pointEquiv : ∀ (E : Type u) [Field E] [Algebra F E] [Algebra F' E] [IsScalarTower F F' E],
    C₁.Points E ≃ C₂.Points E
  funcEmbed : C₁.FunctionField →+* C₂.FunctionField
  funcEmbed_algebraMap : ∀ a : F,
    funcEmbed (algebraMap F C₁.FunctionField a) =
      algebraMap F' C₂.FunctionField (algebraMap F F' a)
  map_marks : ∀ i : Fin n,
    pointEquiv F' (C₁.mapPoints (Algebra.ofId F F') (C₁.marks i)) = C₂.marks i

/-- Data of a fine smooth projective moduli scheme `ℳ` over a finite field `k₀` of char `p`
with dense smooth locus `ℳ° ⊆ ℳ` and universal stable `n`-pointed genus-`g` curve `𝒰 → ℳ`
(`paper.tex` Theorem 3.1, §3.2). -/
structure StableModuliSpace (p : ℕ) [Fact p.Prime] (g n : ℕ) : Type (u + 1) where
  k₀ : Type
  [instFieldK0 : Field k₀]
  [instFintypeK0 : Fintype k₀]
  [instCharPK0 : CharP k₀ p]
  /-- `R`-points `ℳ(R)` of the compactified moduli scheme. -/
  ModuliPoint : ∀ (R : Type u) [CommRing R] [Algebra k₀ R], Type u
  /-- `F`-points `ℳ°(F)` of the smooth locus. -/
  SmoothPoint : ∀ (F : Type u) [Field F] [Algebra k₀ F], Type u
  /-- Open immersion `ℳ°(F) ↪ ℳ(F)`. -/
  toModuliPoint : ∀ {F : Type u} [Field F] [Algebra k₀ F], SmoothPoint F → ModuliPoint F
  toModuliPoint_injective : ∀ {F : Type u} [Field F] [Algebra k₀ F],
    Function.Injective (toModuliPoint (F := F))
  /-- Functoriality of `ℳ(-)` under `k₀`-algebra homomorphisms. -/
  mapModuliPoint : ∀ {R S : Type u} [CommRing R] [CommRing S] [Algebra k₀ R] [Algebra k₀ S],
    (R →ₐ[k₀] S) → ModuliPoint R → ModuliPoint S
  /-- **Valuative criterion of properness (EGA II 7.3.8)** for arbitrary-rank valuation rings:
  every `μ ∈ ℳ°(F)` extends uniquely to `μ̃ ∈ ℳ(𝒪)`. -/
  valuative_extension : ∀ {F : Type u} [Field F] [Algebra k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (h₀ : ∀ c : k₀, algebraMap k₀ F c ∈ ValRing v) (μ : SmoothPoint F),
    letI : Algebra k₀ (ValRing v) :=
      (RingHom.codRestrict (algebraMap k₀ F) (ValRing v).toSubring h₀).toAlgebra
    ∃! μ_tilde : ModuliPoint (ValRing v),
      mapModuliPoint
        { toRingHom := (ValRing v).subtype
          commutes' := fun _ => rfl }
        μ_tilde = toModuliPoint μ
  /-- Smooth generic fibre `C = μ^* 𝒰` over `F` for `μ ∈ ℳ°(F)`. -/
  genericFiber : ∀ {F : Type u} [Field F] [Algebra k₀ F],
    SmoothPoint F → PointedCurveData.{u} F g n
  /-- Closed points `𝒞_s(k)` of the special fibre of the stable model `𝒞 = μ̃^* 𝒰`. -/
  SpecialPoint : ∀ {F : Type u} [Field F] [Algebra k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀),
    SmoothPoint F → ∀ (k : Type u) [Field k] [Algebra (ResField v) k], Type u
  /-- Functorial base change of special-fibre points along residue-field extensions `k₁ → k₂`. -/
  mapSpecialPoint : ∀ {F : Type u} [Field F] [Algebra k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (μ : SmoothPoint F)
    {k₁ k₂ : Type u} [Field k₁] [Field k₂] [Algebra (ResField v) k₁] [Algebra (ResField v) k₂],
    (k₁ →ₐ[ResField v] k₂) → SpecialPoint v μ k₁ → SpecialPoint v μ k₂
  isSmoothSpecial : ∀ {F : Type u} [Field F] [Algebra k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (μ : SmoothPoint F) {k : Type u} [Field k] [Algebra (ResField v) k],
    SpecialPoint v μ k → Prop
  isSplitNodeSpecial : ∀ {F : Type u} [Field F] [Algebra k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (μ : SmoothPoint F) {k : Type u} [Field k] [Algebra (ResField v) k],
    SpecialPoint v μ k → Prop
  smooth_disjoint_node : ∀ {F : Type u} [Field F] [Algebra k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (μ : SmoothPoint F) {k : Type u} [Field k] [Algebra (ResField v) k]
    (q : SpecialPoint v μ k),
    ¬ (isSmoothSpecial v μ q ∧ isSplitNodeSpecial v μ q)
  /-- Reduction map `red : C(F'') → 𝒞_s(k_{F''})` for Henselian extensions `(F'', v'')`
  dominating `(F, v)` with canonical residue-field algebra map. -/
  red : ∀ {F : Type u} [Field F] [Algebra k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (μ : SmoothPoint F)
    {F'' : Type u} [Field F''] [Algebra F F'']
    {Γ'' : Type u} [LinearOrderedCommGroupWithZero Γ''] (v'' : Valuation F'' Γ'')
    [HenselianLocalRing (ValRing v'')]
    [Algebra (ResField v) (ResField v'')]
    (hdom : ValuationDominates v v''),
    IsCanonicalResAlgebra v v'' hdom →
    (genericFiber μ).Points F'' → SpecialPoint v μ (ResField v'')
  /-- Marked sections reduce to pairwise distinct smooth points of `𝒞_s`. -/
  red_marks_smooth : ∀ {F : Type u} [Field F] [Algebra k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [HenselianLocalRing (ValRing v)] (μ : SmoothPoint F) (i : Fin n),
    isSmoothSpecial v μ
      (red v μ v (valuationDominates_refl v) (fun _ => rfl) ((genericFiber μ).marks i))
  red_marks_injective : ∀ {F : Type u} [Field F] [Algebra k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [HenselianLocalRing (ValRing v)] (μ : SmoothPoint F),
    Function.Injective (fun i : Fin n =>
      red v μ v (valuationDominates_refl v) (fun _ => rfl) ((genericFiber μ).marks i))

attribute [instance] StableModuliSpace.instFieldK0 StableModuliSpace.instFintypeK0
  StableModuliSpace.instCharPK0

/-- **External Literature Interface 1: Moduli of Stable Curves (`paper.tex` Thm 3.1, Lem 3.2,
Lem 3.3).**
Encapsulates:
* **Theorem 3.1** (Knudsen 1983; Looijenga 1994; Pikaart–de Jong 1995; Boggi–Pikaart 2000;
  de Jong 1996): existence of the smooth projective fine moduli cover `ℳ` over a finite field
  `k₀` of char `p` classifying smooth projective geometrically connected `n`-pointed genus-`g`
  curves after finite separable base change.
* **Lemma 3.2** (Deligne–Mumford 1969, Thm. 1.11 + ZMT): unique extension of compatible finite
  Galois actions preserving marked points to the special fibre of the stable model.
* **Lemma 3.3** (EGA II 7.3.8, IV 17.8.2; Deligne–Mumford pp. 79–83): uniform residue-disc charts
  `]q[(F'') ≃ 𝔪_{F''}` and split-node annulus charts `]q[(F'') ≃ {v(π_q) < v(a) < 1}` over any
  Henselian valued field of arbitrary rank. -/
structure ModuliOfStableCurves (p : ℕ) [Fact p.Prime] : Type (u + 2) where
  /-- The class of genuine smooth projective geometrically connected `n`-pointed genus-`g` curves
  over `F` (restricts Theorem 3.1 to actual algebraic curves). -/
  IsSmoothProjCurve : ∀ {F : Type u} [Field F] {g n : ℕ}, PointedCurveData.{u} F g n → Prop
  /-- Fine moduli space `(k₀, ℳ, ℳ°, 𝒰 → ℳ)` for every stable pair `2g - 2 + n > 0`. -/
  moduliSpace : ∀ (g n : ℕ), 2 * g + n > 2 → StableModuliSpace.{u} p g n
  /-- Every generic fibre `μ^* 𝒰` (`μ ∈ ℳ°(F)`) is a smooth projective geometrically connected
  `n`-pointed genus-`g` curve. -/
  genericFiber_isSmoothProj : ∀ (g n : ℕ) (hstab : 2 * g + n > 2)
    {F : Type u} [Field F] [Algebra (moduliSpace g n hstab).k₀ F]
    (μ : (moduliSpace g n hstab).SmoothPoint F),
    IsSmoothProjCurve ((moduliSpace g n hstab).genericFiber μ)
  /-- **Theorem 3.1 (`thm:moduli`)**: Every smooth projective geometrically connected `n`-pointed
  curve `C/F` of genus `g` (`2g - 2 + n > 0`) over `F ⊇ k₀` becomes isomorphic to `μ^* 𝒰` for
  some `μ ∈ ℳ°(F')` after a finite separable field extension `F'/F`. -/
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
  /-- Predicate selecting genuine algebraic semilinear `G`-actions on the smooth generic fibre
  `C_{F'} = μ^* 𝒰` (restricting Lemma 3.2 to algebraic curve automorphisms, not arbitrary
  set-theoretic maps on `F'`-points). -/
  IsAlgebraicGaloisAction : ∀ (g n : ℕ) (hstab : 2 * g + n > 2)
    {F F' : Type u} [Field F] [Field F'] [Algebra F F']
    [Module.Finite F F'] [IsGalois F F']
    [Algebra (moduliSpace g n hstab).k₀ F']
    (μ : (moduliSpace g n hstab).SmoothPoint F'),
    ((F' ≃ₐ[F] F') → ((moduliSpace g n hstab).genericFiber μ).Points F' →
      ((moduliSpace g n hstab).genericFiber μ).Points F') → Prop
  /-- Predicate selecting genuine algebraic semilinear `G`-actions on the special fibre `𝒞_s`
  induced by automorphisms of the stable model `𝒞 = μ̃^* 𝒰` over `𝒪_{F'}` (ensuring uniqueness
  via Deligne–Mumford Thm. 1.11 even over DVRs where a split node has empty `]q[(F')`). -/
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
  /-- **Lemma 3.2 (`lem:Galoisfamily`, Deligne–Mumford Thm. 1.11)**: A finite Galois group
  `G = Gal(F'/F)` acting algebraically on `C_{F'} = μ^* 𝒰` and preserving the set of marked
  points extends uniquely as a stable-model action over `𝒪_{F'}` (acting on `𝒞_s(k_{F'})`
  compatibly with `red`). -/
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
  /-- **Lemma 3.3(1) (`lem:charts`, residue disc chart)**: For any smooth point `q ∈ 𝒞_s(k_F)`
  over a Henselian valued field `(F, v)` of arbitrary rank, the local parameter `Z` induces a
  bijection `]q[(F'') ≃ {a : F'' | v'' a < 1}` (`𝔪_{F''}`) uniformly for all dominating Henselian
  extensions `(F'', v'')` with canonical residue-field algebra. -/
  disc_chart : ∀ (g n : ℕ) (hstab : 2 * g + n > 2)
    {F : Type u} [Field F] [Algebra (moduliSpace g n hstab).k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [HenselianLocalRing (ValRing v)]
    (μ : (moduliSpace g n hstab).SmoothPoint F)
    (q : (moduliSpace g n hstab).SpecialPoint v μ (ResField v)),
    (moduliSpace g n hstab).isSmoothSpecial v μ q →
    ∀ {F'' : Type u} [Field F''] [Algebra F F'']
      {Γ'' : Type u} [LinearOrderedCommGroupWithZero Γ''] (v'' : Valuation F'' Γ'')
      [HenselianLocalRing (ValRing v'')]
      [Algebra (ResField v) (ResField v'')]
      (hdom : ValuationDominates v v'')
      (hres : IsCanonicalResAlgebra v v'' hdom),
      Nonempty ({ x : ((moduliSpace g n hstab).genericFiber μ).Points F'' //
          (moduliSpace g n hstab).red v μ v'' hdom hres x =
            (moduliSpace g n hstab).mapSpecialPoint v μ
              (Algebra.ofId (ResField v) (ResField v'')) q } ≃
        { a : F'' // v'' a < 1 })
  /-- **Lemma 3.3(2) (`lem:charts`, split node chart)**: For any split node `q ∈ 𝒞_s(k_F)` over
  a Henselian valued field `(F, v)` of arbitrary rank, there exists `π_q ∈ 𝔪_F \ {0}`
  (multiplicatively `0 < v π_q ∧ v π_q < 1`) such that the node coordinate `X₁` induces a
  bijection `]q[(F'') ≃ {a : F'' | v''(π_q) < v''(a) ∧ v''(a) < 1}` (additively
  `0 < v_add(a) < v_add(π_q)`) for every dominating Henselian extension `(F'', v'')` with
  canonical residue-field algebra. -/
  split_node_chart : ∀ (g n : ℕ) (hstab : 2 * g + n > 2)
    {F : Type u} [Field F] [Algebra (moduliSpace g n hstab).k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [HenselianLocalRing (ValRing v)]
    (μ : (moduliSpace g n hstab).SmoothPoint F)
    (q : (moduliSpace g n hstab).SpecialPoint v μ (ResField v)),
    (moduliSpace g n hstab).isSplitNodeSpecial v μ q →
    ∃ π_q : F, 0 < v π_q ∧ v π_q < 1 ∧
      ∀ {F'' : Type u} [Field F''] [Algebra F F'']
        {Γ'' : Type u} [LinearOrderedCommGroupWithZero Γ''] (v'' : Valuation F'' Γ'')
        [HenselianLocalRing (ValRing v'')]
        [Algebra (ResField v) (ResField v'')]
        (hdom : ValuationDominates v v'')
        (hres : IsCanonicalResAlgebra v v'' hdom),
        Nonempty ({ x : ((moduliSpace g n hstab).genericFiber μ).Points F'' //
            (moduliSpace g n hstab).red v μ v'' hdom hres x =
              (moduliSpace g n hstab).mapSpecialPoint v μ
                (Algebra.ofId (ResField v) (ResField v'')) q } ≃
          { a : F'' // v'' (algebraMap F F'' π_q) < v'' a ∧ v'' a < 1 })

end ModuliInterface

/-! ### Interface 2: Algebraic Diagonals & Refined Node Charts (`paper.tex` Prop 3.4, Rem 3.5) -/

section AlgebraicDiagonalsInterface

/-- The diagonal `Δ(H) = ∑_{n ≥ 0} c_{n,n} T^n ∈ K[[T]]` of a bivariate formal power series
`H ∈ K[[X, Y]]` (`MvPowerSeries (Fin 2) K`). -/
def mvPowerSeriesDiag {K : Type u} [CommSemiring K] (H : MvPowerSeries (Fin 2) K) :
    PowerSeries K :=
  PowerSeries.mk fun n =>
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n + Finsupp.single (1 : Fin 2) n) H

/-- Algebraicity of a bivariate power series `H ∈ K[[X, Y]]` over `K[X, Y]`. -/
def IsAlgebraicMvPowerSeries {K : Type u} [CommRing K] (H : MvPowerSeries (Fin 2) K) : Prop :=
  ∃ P : Polynomial (MvPolynomial (Fin 2) K), P ≠ 0 ∧
    Polynomial.aeval H (P.map (MvPolynomial.coeToMvPowerSeries.ringHom (R := K) (σ := Fin 2))) = 0

/-- Algebraicity of a univariate power series `f ∈ K[[T]]` over `K[T]`. -/
def IsAlgebraicPowerSeries {K : Type u} [CommRing K] (f : PowerSeries K) : Prop :=
  ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧
    Polynomial.aeval f (Q.map (Polynomial.coeToPowerSeries.ringHom (R := K))) = 0

/-- A refined family of affine étale charts `𝒱'_r → 𝒱` covering a connected boundary divisor
`Δ_𝒱 = V(τ)` on which every scaled Laurent-coefficient `p^E`-th power
`Ã_{k,n} = a_n(τ^{m₀} b_k)^{p^E}` (`|n| ≤ N`) is a regular function in `𝒪(𝒱'_r)`
(`paper.tex` v5 **Proposition 3.4** (`m₀ = 0`) and **Remark 3.5** (`m₀ = 1`, with `E ≥ 1` when
`p = 2`)). -/
structure RefinedNodeChartFamily (p : ℕ) [Fact p.Prime] {k₁ : Type} [Field k₁] [Fintype k₁]
    [CharP k₁ p] (baseChart : AffineChart k₁) (tau : MvPolynomial (Fin baseChart.ambientDim) k₁)
    (numFuncs windowBound scaleExp : ℕ) where
  /-- Frobenius power `p^E` making `Ã_{k,n} = a_n(τ^{m₀} b_k)^{p^E}` separable & regular
  (with `E ≥ 1` when `p = 2` and `m₀ = 1`). -/
  frobExp : ℕ
  frobExp_char2 : p = 2 → scaleExp = 1 → 1 ≤ frobExp
  /-- Finite index set for the affine étale refinements `𝒱'_r → 𝒱` covering `Δ_𝒱`. -/
  Idx : Type
  [instFintypeIdx : Fintype Idx]
  refinedChart : Idx → AffineChart k₁
  /-- Chart morphism `𝒱'_r → 𝒱` given by regular coordinates. -/
  projCoord : ∀ r : Idx, Fin baseChart.ambientDim → MvPolynomial (Fin (refinedChart r).ambientDim) k₁
  /-- Pullback of `τ` to `𝒱'_r`. -/
  tauRefined : ∀ r : Idx, MvPolynomial (Fin (refinedChart r).ambientDim) k₁
  /-- Regular polynomial functions `Ã_{k,n} ∈ 𝒪(𝒱'_r)` realizing `a_n(τ^{m₀} b_k)^{p^E}`. -/
  A_tilde : ∀ (r : Idx) (_k : Fin numFuncs) (n : ℤ), n.natAbs ≤ windowBound →
    MvPolynomial (Fin (refinedChart r).ambientDim) k₁

attribute [instance] RefinedNodeChartFamily.instFintypeIdx

/-- Henselian evaluation & rank-1 convergence properties of a `RefinedNodeChartFamily`
(matching Proposition 3.4(1)-(2) and Remark 3.5 of `paper.tex` v5). Parameterized cleanly by
arbitrary-rank `ValuationSubring L` (so it applies uniformly to every valuation `v : Valuation L Γ₀`
regardless of the universe of `Γ₀`, including `ℝ≥0 : Type 0`). -/
structure RefinedNodeChartSpec {p : ℕ} [Fact p.Prime] {k₁ : Type} [Field k₁] [Fintype k₁]
    [CharP k₁ p] {V : AffineChart k₁} {τ : MvPolynomial (Fin V.ambientDim) k₁}
    {R N m₀ : ℕ} (fam : RefinedNodeChartFamily p V τ R N m₀) : Type (u + 1) where
  /-- **Prop 3.4(1) & Rem 3.5 (Henselian étale lifting, EGA IV 18.5.11)**:
  For every perfect Henselian valued field `(L, 𝒪)` of characteristic `p` over `k₁` and every
  `P₀ ∈ 𝒱(𝒪)` with `τ(P₀) ∈ 𝔪 \ {0}`, there exists a refined chart `r` and a unique lift
  `P ∈ 𝒱'_r(𝒪)` over `P₀` with `τ'(P) ∈ 𝔪 \ {0}`. -/
  hensel_lift : ∀ {L : Type u} [Field L] [CharP L p] [PerfectField L] [Algebra k₁ L]
    (𝒪 : ValuationSubring L) [HenselianLocalRing 𝒪]
    (h₀ : ∀ c : k₁, algebraMap k₁ L c ∈ 𝒪)
    (P₀ : letI : Algebra k₁ 𝒪 :=
        (RingHom.codRestrict (algebraMap k₁ L) 𝒪.toSubring h₀).toAlgebra
      V.Point 𝒪),
    letI : Algebra k₁ 𝒪 :=
      (RingHom.codRestrict (algebraMap k₁ L) 𝒪.toSubring h₀).toAlgebra
    ((V.evalReg τ P₀ : 𝒪) : L) ≠ 0 →
    (V.evalReg τ P₀ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪 →
    ∃ r : fam.Idx, ∃! P : (fam.refinedChart r).Point 𝒪,
      (∀ i, (fam.refinedChart r).evalReg (fam.projCoord r i) P = P₀.1 i) ∧
      (((fam.refinedChart r).evalReg (fam.tauRefined r) P : 𝒪) : L) ≠ 0 ∧
      ((fam.refinedChart r).evalReg (fam.tauRefined r) P : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪
  /-- Laurent coefficient value `a_n(h_k)(P) ∈ L` at any point `P ∈ 𝒱'_r(𝒪)` over any perfect
  Henselian valued field `(L, 𝒪)` of arbitrary rank. -/
  coeffVal : ∀ {L : Type u} [Field L] [CharP L p] [PerfectField L] [Algebra k₁ L]
    (𝒪 : ValuationSubring L) [HenselianLocalRing 𝒪]
    (h₀ : ∀ c : k₁, algebraMap k₁ L c ∈ 𝒪)
    (r : fam.Idx)
    (_P : letI : Algebra k₁ 𝒪 :=
        (RingHom.codRestrict (algebraMap k₁ L) 𝒪.toSubring h₀).toAlgebra
      (fam.refinedChart r).Point 𝒪),
    Fin R → ℤ → L
  /-- Exact algebraic defining identity `(τ(P)^{m₀} · a_n(h_k)(P))^{p^E} = Ã_{k,n}(P)`
  (equivalently `a_n(h_k)(P)^{p^E} = Ã_{k,n}(P) / τ(P)^{m₀ p^E}`) for `|n| ≤ N`. -/
  coeffVal_pow_eq : ∀ {L : Type u} [Field L] [CharP L p] [PerfectField L] [Algebra k₁ L]
    (𝒪 : ValuationSubring L) [HenselianLocalRing 𝒪]
    (h₀ : ∀ c : k₁, algebraMap k₁ L c ∈ 𝒪)
    (r : fam.Idx)
    (P : letI : Algebra k₁ 𝒪 :=
        (RingHom.codRestrict (algebraMap k₁ L) 𝒪.toSubring h₀).toAlgebra
      (fam.refinedChart r).Point 𝒪)
    (k : Fin R) (n : ℤ) (hn : n.natAbs ≤ N),
    letI : Algebra k₁ 𝒪 :=
      (RingHom.codRestrict (algebraMap k₁ L) 𝒪.toSubring h₀).toAlgebra
    (((fam.refinedChart r).evalReg (fam.tauRefined r) P : 𝒪) : L) ≠ 0 →
    ((fam.refinedChart r).evalReg (fam.tauRefined r) P : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪 →
    ((((fam.refinedChart r).evalReg (fam.tauRefined r) P : 𝒪) : L) ^ m₀ *
      coeffVal 𝒪 h₀ r P k n) ^ (p ^ fam.frobExp) =
      (((fam.refinedChart r).evalReg (fam.A_tilde r k n hn) P : 𝒪) : L)
  /-- **Prop 3.4(2) & Rem 3.5 (Rank-1 convergence)**: Over any complete perfect rank-1 valued
  field `(L, v)`, the Laurent series `∑_{n ∈ ℤ} a_n(h_k)(P) X₁^n` converges on the open annulus
  `(0, val_add(τ(P)))` (when `m₀ = 0`) or half-annulus `(0, val_add(τ(P)) / 2)` (when `m₀ = 1`). -/
  rankOne_converges : ∀ {L : Type u} [Field L] [CharP L p] [PerfectField L] [Algebra k₁ L]
    (v : Valuation L ℝ≥0) [HenselianLocalRing (ValRing v)]
    (_hcomp : IsCauchyCompleteRankOne v)
    (h₀ : ∀ c : k₁, algebraMap k₁ L c ∈ ValRing v)
    (r : fam.Idx)
    (P : letI : Algebra k₁ (ValRing v) :=
        (RingHom.codRestrict (algebraMap k₁ L) (ValRing v).toSubring h₀).toAlgebra
      (fam.refinedChart r).Point (ValRing v))
    (k : Fin R),
    letI : Algebra k₁ (ValRing v) :=
      (RingHom.codRestrict (algebraMap k₁ L) (ValRing v).toSubring h₀).toAlgebra
    let τP : L := ((fam.refinedChart r).evalReg (fam.tauRefined r) P : ValRing v)
    0 < v τP → v τP < 1 →
    ∀ γ : ℝ, 0 < γ →
      γ < (if m₀ = 0 then -Real.log (v τP : ℝ) else (-Real.log (v τP : ℝ)) / 2) →
      ∀ B : ℝ,
        { n : ℤ |
          let a := coeffVal (ValRing v) h₀ r P k n
          a ≠ 0 ∧ -Real.log (v a : ℝ) + (n : ℝ) * γ ≤ B }.Finite

/-- **External Literature Interface 2: Algebraic Diagonals in Characteristic `p` (`paper.tex`
Prop 3.4 & Rem 3.5).**
Encapsulates:
* **Deligne (1984) / Sharif–Woodcock (1988)**: Diagonals of multivariate algebraic power series
  over any field of characteristic `p` are algebraic.
* **Adamczewski–Bell (2013)**: Effective degree bound and computability of annihilating
  polynomials for diagonals in characteristic `p` (used in Proposition 6.2).
* **EGA IV 17.6.3 & 18.5.11 + v5 Proposition 3.4 & Remark 3.5**: Existence of affine étale
  refinements `𝒱'_r → 𝒱` covering a connected node divisor `Δ_𝒱 = V(τ)` on which scaled
  Laurent-coefficient powers `Ã_{k,n} = a_n(τ^{m₀} b_k)^{p^E}` (`m₀ = 0` or `m₀ = 1`) are regular
  functions with unique Henselian lifting in arbitrary rank. -/
structure AlgebraicDiagonals (p : ℕ) [Fact p.Prime] : Type (u + 2) where
  /-- **Deligne (1984) / Sharif–Woodcock (1988)**: The diagonal of any algebraic bivariate power
  series over a field `K` of characteristic `p` is algebraic over `K[T]`. -/
  diag_isAlgebraic : ∀ {K : Type u} [Field K] [CharP K p] (H : MvPowerSeries (Fin 2) K),
    IsAlgebraicMvPowerSeries H → IsAlgebraicPowerSeries (mvPowerSeriesDiag H)
  /-- **Adamczewski–Bell (2013)**: Effective degree bound for the annihilating polynomial of
  `diag(H)` as a computable function of the degree and total-degree height of the annihilating
  polynomial `P` of `H`. -/
  diag_effective_degree_bound : ℕ → ℕ → ℕ
  diag_effective_degree_bound_computable : Computable₂ diag_effective_degree_bound
  diag_annihilator_degree_le : ∀ {K : Type u} [Field K] [CharP K p]
    (H : MvPowerSeries (Fin 2) K) (P : Polynomial (MvPolynomial (Fin 2) K)) (_hP : P ≠ 0),
    Polynomial.aeval H (P.map (MvPolynomial.coeToMvPowerSeries.ringHom (R := K) (σ := Fin 2))) = 0 →
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧
      Q.natDegree ≤ diag_effective_degree_bound P.natDegree
        (P.support.sup fun d => (P.coeff d).totalDegree) ∧
      Polynomial.aeval (mvPowerSeriesDiag H)
        (Q.map (Polynomial.coeToPowerSeries.ringHom (R := K))) = 0
  /-- **Proposition 3.4 & Remark 3.5**: Realization of Laurent coefficients on a connected node
  chart `(𝒱, τ)` (for `R` functions, window `N`, and uniform pole-clearing exponent `m₀ ∈ {0, 1}`)
  as `p^E`-th roots of regular functions `Ã_{k,n} ∈ 𝒪(𝒱'_r)` on finitely many étale refinements
  covering `Δ_𝒱`. -/
  refine_node_chart : ∀ {k₁ : Type} [Field k₁] [Fintype k₁] [CharP k₁ p]
    (V : AffineChart k₁) (τ : MvPolynomial (Fin V.ambientDim) k₁)
    (R N m₀ : ℕ), m₀ ≤ 1 →
    ∃ fam : RefinedNodeChartFamily p V τ R N m₀,
      Nonempty (RefinedNodeChartSpec.{u} fam)

end AlgebraicDiagonalsInterface

/-! ### Interface 3: Berkovich Type-II Points & BPR §5 (`paper.tex` §3.4, Lem 3.7) -/

section BerkovichInterface

/-- Data of an open residue disc `D` at a type-II point `η` on a smooth projective curve `C/L`
over a complete rank-1 valued field `(L, v)` (`paper.tex` §3.4, BPR 2013 §5), packaged for a
nonzero function `h ∈ L(C)ˣ` regular on `D` with pole degree `≤ N`. -/
structure BerkovichDiscData {L : Type u} [Field L] (v : Valuation L ℝ≥0) (N : ℕ) : Type (u + 1) where
  /-- Finite extension `(L', v')` of `(L, v)` realizing the value `v_η(h) ∈ Γ_{L'}` (always
  exists because `v_η(K_Cˣ) ⊆ ℚ Γ_L`). -/
  L' : Type u
  [instFieldL' : Field L']
  [instAlgLL' : Algebra L L']
  v' : Valuation L' ℝ≥0
  v'_extends : ∀ a : L, v' (algebraMap L L' a) = v a
  /-- Curve function field `K_C' = L'(C)` over `L'`. -/
  FuncField : Type u
  [instFieldFF : Field FuncField]
  [instAlgFF : Algebra L' FuncField]
  /-- Type-II valuation `v_η` on `L'(C)` extending `v'`. -/
  v_eta : Valuation FuncField ℝ≥0
  v_eta_extends : ∀ a : L', v_eta (algebraMap L' FuncField a) = v' a
  /-- Constant field `k_η` of the residue curve `C_η`, containing `ResField v'` and relatively
  algebraically closed in `k(C_η) = ResField v_eta`. -/
  resConstField :
    letI := resFieldAlgebraOfExtends v' v_eta v_eta_extends
    IntermediateField (ResField v') (ResField v_eta)
  resConstField_relAlgClosed :
    letI := resFieldAlgebraOfExtends v' v_eta v_eta_extends
    ∀ x : ResField v_eta, IsAlgebraic (resConstField : Type u) x → x ∈ resConstField
  /-- Discrete vanishing order `ord_{ζ_D} : k(C_η) → ℤ ∪ {∞}` at the closed point `ζ_D ∈ C_η`
  corresponding to the tangent direction of the open disc `D`. -/
  ordAtDisc : ResField v_eta → WithTop ℤ
  ordAtDisc_zero : ordAtDisc 0 = ⊤
  ordAtDisc_const : ∀ x : ResField v_eta, x ∈ resConstField → x ≠ 0 → ordAtDisc x = 0
  /-- On the smooth projective residue curve `C_η`, the vanishing order at a single point `ζ_D`
  of any nonconstant rational function `f` is bounded above by its degree `[k(C_η) : k_η(f)]`. -/
  ordAtDisc_le_deg : ∀ x : ResField v_eta, x ≠ 0 →
    letI := resFieldAlgebraOfExtends v' v_eta v_eta_extends
    ¬ IsAlgebraic (resConstField : Type u) x →
    ordAtDisc x ≤ ((Module.finrank
      (IntermediateField.adjoin (resConstField : Type u) ({x} : Set (ResField v_eta)))
      (ResField v_eta) : ℕ) : WithTop ℤ)
  /-- The rational function `h ∈ L'(C)ˣ`, regular on `D`, with `deg(h) ≤ N`. -/
  h : FuncField
  h_ne_zero : h ≠ 0
  finite_over_h : ¬ IsAlgebraic L' h →
    Module.Finite (IntermediateField.adjoin L' ({h} : Set FuncField)) FuncField
  deg_h_le : funcDeg L' h ≤ N
  /-- Taylor coefficients `c_n = [Z^n] h ∈ L` of `h` on `D`. -/
  taylorCoeff : ℕ → L
  /-- Gauss valuation identity `v_D(h) = sup_n v(c_n) = v_η(h)` (BPR 2013 §5). -/
  bddAbove_coeffs : BddAbove (Set.range (fun n : ℕ => v (taylorCoeff n)))
  v_eta_eq_iSup : v_eta h = ⨆ n : ℕ, v (taylorCoeff n)
  /-- Element `γ₀ ∈ L'ˣ` normalizing `h` (`v' γ₀ = v_η h`). -/
  normalizer : L'
  normalizer_val : v' normalizer = v_eta h
  /-- Reduction of `h / γ₀` at `ζ_D` has Taylor series `∑ res(c_n / γ₀) Z̄^n`: if the first
  `N + 1` normalized Taylor coefficients lie in `𝔪_{L'}`, then `ord_{ζ_D}(h̃) ≥ N + 1`. -/
  ordAtDisc_ge_of_taylor_lt :
    (∀ n : ℕ, n ≤ N → v (taylorCoeff n) < v_eta h) →
    ((N + 1 : ℕ) : WithTop ℤ) ≤
      ordAtDisc (resMap v_eta
        ⟨h / algebraMap L' FuncField normalizer, by
          change v_eta (h / algebraMap L' FuncField normalizer) ≤ 1
          have hpos : v_eta h ≠ 0 := v_eta.ne_zero_iff.mpr h_ne_zero
          rw [map_div₀, v_eta_extends, normalizer_val, div_self hpos]⟩)

attribute [instance] BerkovichDiscData.instFieldL' BerkovichDiscData.instAlgLL'
  BerkovichDiscData.instFieldFF BerkovichDiscData.instAlgFF

/-- Data of the circle type-II point `η_γ` at a rational radius `γ ∈ (0, v(π_q)) ∩ ℚ Γ_L` in an
annulus (`paper.tex` §3.4 & proof of Lemma 3.7(2), BPR 2013 §5). -/
structure BerkovichCircleData {L : Type u} [Field L] (v : Valuation L ℝ≥0)
    (a : ℤ → L) (N : ℕ) (γ : ℝ) : Type (u + 1) where
  /-- Finite extension `(L', v')` realizing `b ∈ L'ˣ` with `-log(v' b) = γ` and a normalizer `c`. -/
  L' : Type u
  [instFieldL' : Field L']
  [instAlgLL' : Algebra L L']
  v' : Valuation L' ℝ≥0
  v'_extends : ∀ x : L, v' (algebraMap L L' x) = v x
  /-- Element `b ∈ L'ˣ` of additive valuation `γ`, i.e., `v' b = exp(-γ)`. -/
  radiusElem : L'
  radiusElem_ne_zero : radiusElem ≠ 0
  radiusElem_val : (v' radiusElem : ℝ) = Real.exp (-γ)
  /-- Curve function field `L'(C)` and circle type-II valuation `v_{η_γ}`. -/
  FuncField : Type u
  [instFieldFF : Field FuncField]
  [instAlgFF : Algebra L' FuncField]
  v_gamma : Valuation FuncField ℝ≥0
  v_gamma_extends : ∀ x : L', v_gamma (algebraMap L' FuncField x) = v' x
  /-- Residue curve `C_{η_γ} ≅ ℙ¹_{k'}`: `ResField v_{η_γ} ≃ₐ[k'] RatFunc k'`. -/
  resIsoRatFunc :
    letI := resFieldAlgebraOfExtends v' v_gamma v_gamma_extends
    ResField v_gamma ≃ₐ[ResField v'] RatFunc (ResField v')
  /-- The rational function `h ∈ L'(C)ˣ` of degree `≤ N`. -/
  h : FuncField
  h_ne_zero : h ≠ 0
  finite_over_h : ¬ IsAlgebraic L' h →
    Module.Finite (IntermediateField.adjoin L' ({h} : Set FuncField)) FuncField
  deg_h_le : funcDeg L' h ≤ N
  /-- Multiplicative Gauss valuation on the circle `v_{η_γ}(h) = sup_{n ∈ ℤ} v'(a_n b^n)`. -/
  v_gamma_ge_term : ∀ n : ℤ, v' (algebraMap L L' (a n) * radiusElem ^ n) ≤ v_gamma h
  /-- Normalizer `c ∈ L'ˣ` with `v' c = v_{η_γ}(h)`. -/
  normalizer : L'
  normalizer_val : v' normalizer = v_gamma h
  /-- Finite set `I` of minimizing indices attaining the Gauss valuation on the circle `η_γ`. -/
  minIndices : Finset ℤ
  mem_minIndices : ∀ n : ℤ,
    n ∈ minIndices ↔ a n ≠ 0 ∧ v' (algebraMap L L' (a n) * radiusElem ^ n) = v_gamma h
  /-- Reduction of `h / c` at `η_γ` is the Laurent polynomial `∑_{n ∈ I} res(a_n b^n / c) T^n`
  in `RatFunc (ResField v')` (`paper.tex` line 368). -/
  red_eq_laurentPoly :
    resIsoRatFunc
      (resMap v_gamma
        ⟨h / algebraMap L' FuncField normalizer, by
          change v_gamma (h / algebraMap L' FuncField normalizer) ≤ 1
          have hpos : v_gamma h ≠ 0 := v_gamma.ne_zero_iff.mpr h_ne_zero
          rw [map_div₀, v_gamma_extends, normalizer_val, div_self hpos]⟩) =
    ∑ n ∈ minIndices,
      RatFunc.C (resMap v'
        ⟨algebraMap L L' (a n) * radiusElem ^ n / normalizer, by
          change v' (algebraMap L L' (a n) * radiusElem ^ n / normalizer) ≤ 1
          have hle := v_gamma_ge_term n
          have hpos : 0 < v' normalizer := by
            rw [normalizer_val]
            exact zero_lt_iff.mpr (v_gamma.ne_zero_iff.mpr h_ne_zero)
          rw [map_div₀, div_le_one₀ hpos, normalizer_val]
          exact hle⟩) * (RatFunc.X : RatFunc (ResField v')) ^ n

attribute [instance] BerkovichCircleData.instFieldL' BerkovichCircleData.instAlgLL'
  BerkovichCircleData.instFieldFF BerkovichCircleData.instAlgFF

/-- Data of a function `h ≠ 0` (pole degree `≤ N`) regular on an open annulus
`0 < val_add(X₁) < λ = val_add(π_q)` over a complete rank-1 valued field `(L, v)`
(`paper.tex` Lemma 3.7(2)). -/
structure BerkovichAnnulusData {L : Type u} [Field L] (v : Valuation L ℝ≥0) (N : ℕ) :
    Type (u + 1) where
  /-- Node thickness parameter `π_q ∈ 𝔪_L \ {0}` (so `λ = -log(v π_q) > 0`). -/
  pi_q : L
  pi_q_val_pos : 0 < v pi_q
  pi_q_val_lt_one : v pi_q < 1
  /-- Laurent expansion coefficients `a : ℤ → L` of `h = ∑_{n ∈ ℤ} a_n X₁^n` on the annulus. -/
  laurentCoeff : ℤ → L
  /-- `h ≠ 0` ensures at least one nonzero Laurent coefficient. -/
  exists_coeff_ne_zero : ∃ n : ℤ, laurentCoeff n ≠ 0
  /-- Convergence of the Laurent series at every real radius `γ ∈ (0, -log(v π_q))`: only
  finitely many nonzero terms have weight `val_add(a_n) + n * γ ≤ B`. -/
  converges : ∀ γ : ℝ, 0 < γ → γ < -Real.log (v pi_q : ℝ) → ∀ B : ℝ,
    { n : ℤ | laurentCoeff n ≠ 0 ∧ -Real.log (v (laurentCoeff n) : ℝ) + (n : ℝ) * γ ≤ B }.Finite
  /-- At every rational radius `γ ∈ (0, -log(v π_q)) ∩ ℚ Γ_L`, the circle type-II point `η_γ`
  realizes `h` with `C_{η_γ} ≅ ℙ¹` and Laurent polynomial reduction. -/
  circlePoint : ∀ γ : ℝ, 0 < γ → γ < -Real.log (v pi_q : ℝ) → γ ∈ addValDivHull v →
    BerkovichCircleData.{u} v laurentCoeff N γ

/-- **External Literature Interface 3: Berkovich Type-II Points & BPR §5 (`paper.tex` §3.4).**
Encapsulates Berkovich (1990) and Baker–Payne–Rabinoff (2013) §5:
* Type-II valuations `v_η` on smooth projective curves over complete rank-1 valued fields
  (`v_η` extends `v`, value group in `ℚ Γ_L`, residue field `k(C_η)`).
* Tangent directions & open residue discs `D` with disc Gauss norm `v_D = v_η` and Taylor
  reduction at `ζ_D ∈ C_η`.
* Circle type-II points `η_γ` at rational radii `γ ∈ (0, v(π_q)) ∩ ℚ Γ_L` in an annulus, with
  `C_{η_γ} ≅ ℙ¹` and Laurent polynomial reduction. -/
structure BerkovichTypeII (p : ℕ) [Fact p.Prime] : Type (u + 2) where
  /-- Associated type-II disc data for any smooth residue disc `D` avoiding poles of a nonzero
  function `h` of pole degree `≤ N` over a complete rank-1 char-`p` valued field. -/
  disc_data_of_regular : ∀ {L : Type u} [Field L] [CharP L p] (v : Valuation L ℝ≥0)
    [v.IsNontrivial], IsCauchyCompleteRankOne v → ∀ (N : ℕ),
    Nonempty (BerkovichDiscData.{u} v N)
  /-- Associated annulus data for any split-node annulus `0 < val_add(X₁) < val_add(π_q)`
  avoiding poles of a nonzero function `h` of pole degree `≤ N` over a complete rank-1 char-`p`
  valued field. -/
  annulus_data_of_regular : ∀ {L : Type u} [Field L] [CharP L p] (v : Valuation L ℝ≥0)
    [v.IsNontrivial], IsCauchyCompleteRankOne v → ∀ (N : ℕ),
    Nonempty (BerkovichAnnulusData.{u} v N)

end BerkovichInterface

/-! ### Interface 4: Robinson Completeness of `ACVF_{p,p}` (`paper.tex` Prop 3.9) -/

section ACVFInterface

/-- **External Literature Interface 4: Completeness of `ACVF_{p,p}` (Robinson 1956).**
Encapsulates Robinson's theorem (`paper.tex` line 387) that the first-order theory `ACVF_{p,p}`
of algebraically closed nontrivially valued fields of characteristic `p` is complete in
`LvalPure`, together with existence of a complete rank-1 model (`ℂ_p^♭`). -/
structure ACVFCompleteness (p : ℕ) [Fact p.Prime] : Prop where
  /-- Existence of a complete rank-1 algebraically closed nontrivially valued field of char `p`
  (e.g. `ℂ_p^♭ = \widehat{\overline{𝔽_p((t))}}`). -/
  exists_completeRankOne : Nonempty (CompleteRankOneACVF.{u} p)
  /-- **Robinson (1956)**: Any two models `M₁, M₂` of `ACVF_{p,p}` (of arbitrary valuation ranks)
  satisfy the exact same first-order `LvalPure`-sentences. -/
  elementarilyEquivalent : ∀ (M₁ M₂ : ACVFModel.{u} p) (φ : LvalPure.Sentence),
    (letI := M₁.toLvalPureStructure; M₁.Carrier ⊨ φ) ↔
    (letI := M₂.toLvalPureStructure; M₂.Carrier ⊨ φ)

end ACVFInterface

/-! ### Interface 5: Cartier Operator & Nodal-Curve Riemann–Roch (`paper.tex` Rem 3.5, §4.2, Lem 4.14) -/

section NodalCurveRiemannRochInterface

/-- Data of Serre's Cartier operator `𝒞 : Ω_{K(C)} → Ω_{K(C)}` on a smooth projective curve
over a perfect field `K` of characteristic `p` (`paper.tex` §4.2, Serre 1958). -/
structure CartierCurveData (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p]
    [PerfectField K] (FuncField : Type u) [Field FuncField] [Algebra K FuncField] :
    Type (u + 1) where
  /-- Space of meromorphic 1-forms `Ω_{K(C)}`. -/
  Omega : Type u
  [instAddCommGroupOmega : AddCommGroup Omega]
  [instModuleKOmega : Module K Omega]
  [instModuleOmega : Module FuncField Omega]
  [instTowerKOmega : IsScalarTower K FuncField Omega]
  /-- Exterior derivative `d : K(C) → Ω_{K(C)}` (a `K`-linear derivation). -/
  deriv : FuncField →ₗ[K] Omega
  deriv_mul : ∀ a b : FuncField, deriv (a * b) = a • deriv b + b • deriv a
  /-- Closed points of `C` over `K̄`, with discrete valuations `ord_P` on functions and 1-forms. -/
  ClosedPoint : Type u
  ordFun : ClosedPoint → FuncField → WithTop ℤ
  ordOmega : ClosedPoint → Omega → WithTop ℤ
  ordOmega_smul : ∀ P (a : FuncField) (ω : Omega),
    ordOmega P (a • ω) = ordFun P a + ordOmega P ω
  /-- **Serre's Cartier operator** `𝒞 : Ω →+ Ω` (`paper.tex` §4.2). -/
  cartier : Omega →+ Omega
  cartier_smul_pow : ∀ (a : FuncField) (ω : Omega),
    cartier (a ^ p • ω) = a • cartier ω
  cartier_deriv : ∀ a : FuncField, cartier (deriv a) = 0
  cartier_pow_pred_deriv : ∀ a : FuncField, cartier (a ^ (p - 1) • deriv a) = deriv a
  /-- Local pole-order estimate (`paper.tex` line 437):
  `ord_P(ω) ≥ p * m → ord_P(𝒞(ω)) ≥ m` for every `m : ℤ` and closed point `P`. -/
  ordOmega_cartier_ge : ∀ (P : ClosedPoint) (ω : Omega) (m : ℤ),
    (((p : ℤ) * m : ℤ) : WithTop ℤ) ≤ ordOmega P ω →
    (m : WithTop ℤ) ≤ ordOmega P (cartier ω)

attribute [instance] CartierCurveData.instAddCommGroupOmega CartierCurveData.instModuleKOmega
  CartierCurveData.instModuleOmega CartierCurveData.instTowerKOmega

/-- Data of the canonical dualizing-sheaf basis `(ω₁, ..., ω_R)` of `π_* ω_{𝒰_𝒱/𝒱}(D₀ + 2 D_x)`
on a nodal curve family over a chart `𝒱` (`paper.tex` v5 **Remark 3.5**, via Serre duality and
cohomology and base change EGA III 7.7.5). -/
structure DualizingBasisData (p : ℕ) [Fact p.Prime] {k₁ : Type} [Field k₁] [Fintype k₁]
    [CharP k₁ p] (V : AffineChart k₁) (τ : MvPolynomial (Fin V.ambientDim) k₁) where
  /-- Constant rank `R = dim L(H)` of the locally free sheaf `π_* ω_{𝒰_𝒱/𝒱}(D₀ + 2 D_x)`. -/
  rank : ℕ
  /-- Uniform pole-clearing exponent `m₀ = 1`: `τ b_k = X₁ Y² f_k / u_x` is regular at the
  blown-up node `q_L` independently of all other base parameters. -/
  uniformPoleExponent : ℕ
  uniformPoleExponent_eq_one : uniformPoleExponent = 1
  /-- Base-change compatibility: on every smooth fibre over `P ∈ 𝒱(F)` (`τ(P) ≠ 0`),
  `b_k(P) = ω_k(P) / dx(P)` spans a `rank`-dimensional `F`-vector space `L(H)`. -/
  basis_dim_on_smooth_fiber : ∀ {F : Type u} [Field F] [Algebra k₁ F] (P : V.Point F),
    V.evalReg τ P ≠ 0 →
    ∃ (LH : Type u) (_ : AddCommGroup LH) (_ : Module F LH)
      (b : Fin rank → LH), LinearIndependent F b ∧ Submodule.span F (Set.range b) = ⊤

/-- Data of an integral adapted section `x ∈ H⁰(𝒞, 𝒪(D_x))` produced by Lemma 4.14 (`lem:xexists`)
using normalization-sequence `H¹`-vanishing and Noetherian cohomology and base change
(EGA III 7.7.5). -/
structure AdaptedSectionData {F : Type u} [Field F] {Γ₀ : Type u}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (FuncField : Type u) [Field FuncField]
    [Algebra F FuncField] where
  /-- Degree bound `deg D_x ≤ B(g, n)` depending only on `(g, n)`. -/
  degDx : ℕ
  /-- The integral rational function `x ∈ L(D_x)` on the curve. -/
  x : FuncField
  /-- Valuation-theoretic slope control on the special fibre: at a smooth point `q` the
  reduction has a simple zero (`slope₁ ≠ 0`); at a split node `q` the reductions along the
  two branches have prescribed nonzero linear slopes `(ᾱ₁, β̄₁) ∈ kˣ × kˣ`. -/
  slope₁ : ResField v
  slope₂ : ResField v
  slope₁_ne_zero : slope₁ ≠ 0

/-- **External Literature Interface 5: Cartier Operator & Nodal-Curve Riemann–Roch (`paper.tex`
Rem 3.5, §4.2, Lem 4.14).**
Encapsulates:
* **Serre (1958)**: Existence and local formula for the Cartier operator `𝒞 : Ω → Ω` on any
  smooth projective curve over a perfect field of characteristic `p`.
* **Serre duality on Gorenstein nodal curves + Cohomology and base change (EGA III 7.7.5)**:
  - **Remark 3.5**: Free `𝒪(𝒱)`-basis `(ω_k)` of `π_* ω_{𝒰_𝒱/𝒱}(D₀ + 2 D_x)` commuting with
    arbitrary base change, giving `b_k = ω_k / dx` with `τ b_k` regular at `q_L` (`m₀ = 1`).
  - **Lemma 4.14 (`lem:xexists`)**: Existence of integral adapted sections `x ∈ H⁰(𝒞, 𝒪(D_x))`
    with simple zero at smooth points (and vanishing at marks `s_i`) and arbitrary prescribed
    nonzero branch slopes `(ᾱ₁, β̄₁) ∈ kˣ × kˣ` at split nodes, lifted over arbitrary-rank
    valuation rings `𝒪_L` via Noetherian approximation. -/
structure NodalCurveRiemannRoch (p : ℕ) [Fact p.Prime] : Type (u + 2) where
  /-- **Serre (1958)**: Cartier operator on the function field of a smooth projective curve
  over a perfect field `K` of characteristic `p` (with a separating transcendence basis `x`). -/
  cartier_of_curve : ∀ {K : Type u} [Field K] [CharP K p] [PerfectField K]
    (g n : ℕ) (C : PointedCurveData.{u} K g n),
    (∃ x : C.FunctionField, Transcendental K x ∧
      Module.Finite (IntermediateField.adjoin K ({x} : Set C.FunctionField)) C.FunctionField ∧
      Algebra.IsSeparable (IntermediateField.adjoin K ({x} : Set C.FunctionField)) C.FunctionField) →
    Nonempty (CartierCurveData.{u} p K C.FunctionField)
  /-- **Remark 3.5 (Serre duality + EGA III 7.7.5)**: Free dualizing-sheaf basis of
  `π_* ω_{𝒰_𝒱/𝒱}(D₀ + 2 D_x)` over an affine nodal chart `(𝒱, τ)`, with uniform pole-clearing
  exponent `m₀ = 1` at the blown-up node `q_L`. -/
  dualizing_free_basis : ∀ {k₁ : Type} [Field k₁] [Fintype k₁] [CharP k₁ p]
    (V : AffineChart k₁) (τ : MvPolynomial (Fin V.ambientDim) k₁) (_d₀ degDx : ℕ),
    0 < degDx →
    Nonempty (DualizingBasisData.{u} p V τ)
  /-- Explicit degree bound `B(g, n)` for `D_x = ∑_E (2 g_E + 2 val(E) + 2) P̃_E` in
  Lemma 4.14 (`lem:xexists`). -/
  adapted_deg_bound : ℕ → ℕ → ℕ
  /-- **Lemma 4.14(1) (`lem:xexists`, smooth point)**: Over a stable model `𝒞` pulled back from
  `ℳ` along `μ̃ ∈ ℳ(𝒪_F)`, for any smooth `k_F`-point `q` on a component `E` (avoiding `P_E`),
  there exists an integral section `x ∈ H⁰(𝒞, 𝒪(D_x))` of degree `≤ B(g, n)` with a simple zero
  at `q`. -/
  exists_adapted_smooth : ∀ (M : ModuliOfStableCurves.{u} p)
    (g n : ℕ) (hstab : 2 * g + n > 2)
    {F : Type u} [Field F] [Algebra (M.moduliSpace g n hstab).k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [HenselianLocalRing (ValRing v)]
    (μ : (M.moduliSpace g n hstab).SmoothPoint F)
    (q : (M.moduliSpace g n hstab).SpecialPoint v μ (ResField v)),
    (M.moduliSpace g n hstab).isSmoothSpecial v μ q →
    ∃ sec : AdaptedSectionData v ((M.moduliSpace g n hstab).genericFiber μ).FunctionField,
      sec.degDx ≤ adapted_deg_bound g n
  /-- **Lemma 4.14(2) (`lem:xexists`, split node with prescribed slopes)**: For any split node
  `q` of `𝒞_s` and ANY prescribed nonzero slopes `(ᾱ₁, β̄₁) ∈ k_Fˣ × k_Fˣ`, there exists an
  integral section `x ∈ H⁰(𝒞, 𝒪(D_x))` of degree `≤ B(g, n)` vanishing at `q` whose reductions
  along the two branches have linear coefficients `ᾱ₁` and `β̄₁`. -/
  exists_adapted_split_node : ∀ (M : ModuliOfStableCurves.{u} p)
    (g n : ℕ) (hstab : 2 * g + n > 2)
    {F : Type u} [Field F] [Algebra (M.moduliSpace g n hstab).k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [HenselianLocalRing (ValRing v)]
    (μ : (M.moduliSpace g n hstab).SmoothPoint F)
    (q : (M.moduliSpace g n hstab).SpecialPoint v μ (ResField v)),
    (M.moduliSpace g n hstab).isSplitNodeSpecial v μ q →
    ∀ (α₁ β₁ : ResField v), α₁ ≠ 0 → β₁ ≠ 0 →
    ∃ sec : AdaptedSectionData v ((M.moduliSpace g n hstab).genericFiber μ).FunctionField,
      sec.degDx ≤ adapted_deg_bound g n ∧ sec.slope₁ = α₁ ∧ sec.slope₂ = β₁

end NodalCurveRiemannRochInterface

/-! ### Interface 6: Tate Residue-Trace Formula (`paper.tex` Lem 5.3) -/

section TateResidueInterface

/-- Residue-trace package on a finite separable extension of equal-characteristic-`p` local fields
`L₀ / K₀` (where `K₀ = 𝔽_p((t₀))` and `L₀ = 𝔽_q((s))`), encoding Tate (1968) (R6) and
Schmid–Witt vanishing (Serre *Local Fields* Ch. XIV §5) as used in **Lemma 5.3 (`lem:infinite`)**. -/
structure LocalFieldResidueData (p : ℕ) [Fact p.Prime]
    (K₀ : Type u) [Field K₀] [CharP K₀ p]
    (L₀ : Type u) [Field L₀] [CharP L₀ p] [Algebra K₀ L₀]
    [Module.Finite K₀ L₀] [Algebra.IsSeparable K₀ L₀]
    (kL : Type u) [Field kL] [Fintype kL] [CharP kL p] [Algebra (ZMod p) kL]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (vK : Valuation K₀ Γ₀) (vL : Valuation L₀ Γ₀)
    (t₀ : K₀) : Type u where
  /-- Residue map `Res_{t₀} : K₀ →+ 𝔽_p` (`coeff_{-1}` of a Laurent series in `t₀`). -/
  resBase : K₀ →+ ZMod p
  /-- Integrality vanishing: `v_{t₀}(x) ≥ 0` (multiplicatively `vK x ≤ 1`) implies `Res_{t₀}(x) = 0`. -/
  resBase_eq_zero_of_val_le_one : ∀ x : K₀, vK x ≤ 1 → resBase x = 0
  /-- Normalization: `Res_{t₀}(c · t₀⁻¹) = c` for `c ∈ 𝔽_p`. -/
  resBase_inv_uniformizer : ∀ c : ZMod p,
    resBase (ZMod.castHom (dvd_refl p) K₀ c * t₀⁻¹) = c
  /-- Residue map `g ↦ Res_s(g · dt₀) : L₀ →+ 𝔽_q` on the extension local field `L₀`. -/
  resExt : L₀ →+ kL
  /-- **Tate's trace formula for residues (Tate 1968, (R6))**:
  `Tr_{𝔽_q/𝔽_p}(Res_s(g · dt₀)) = Res_{t₀}(Tr_{L₀/K₀}(g) · dt₀)` for every `g ∈ L₀`. -/
  tate_trace_formula : ∀ g : L₀,
    Algebra.trace (ZMod p) kL (resExt g) = resBase (Algebra.trace K₀ L₀ g)
  /-- **Schmid–Witt / Cartier orthogonality (Serre *Local Fields* Ch. XIV §5)**:
  For every `a ∈ 𝒪_{L₀}` (`vL a ≤ 1`) and `r ≥ 1` with `p ∤ r`, letting
  `h = 1 + a^p · t₀^r ∈ 𝒪_{L₀}ˣ` and `g_h = r · a^p · t₀^{r-1} / h` (so `dh/h = g_h · dt₀`),
  the pairing `Tr_{𝔽_q/𝔽_p}(Res_s(℘(z) · dh/h))` vanishes for every `z ∈ L₀`. -/
  schmid_witt_vanishing : ∀ (a : L₀) (r : ℕ),
    vL a ≤ 1 → 1 ≤ r → ¬ (p ∣ r) →
    ∀ z : L₀,
      Algebra.trace (ZMod p) kL
        (resExt ((z ^ p - z) *
          ((r : L₀) * a ^ p * (algebraMap K₀ L₀ t₀) ^ (r - 1) *
            (1 + a ^ p * (algebraMap K₀ L₀ t₀) ^ r)⁻¹))) = 0

/-- **External Literature Interface 6: Tate Residue-Trace Formula (Tate 1968, (R6)).**
Provides `LocalFieldResidueData` for every finite separable extension `L₀ / K₀` of
equal-characteristic-`p` local fields (`K₀ = 𝔽_p((t₀))`, `L₀ = 𝔽_q((s))`) with uniformizer `t₀`
(`0 < vK t₀ < 1`), directly powering the lower-triangular pairing matrix `A_{ij}` of
**Lemma 5.3 (`lem:infinite`)**. -/
structure TateResidueTrace (p : ℕ) [Fact p.Prime] : Type (u + 1) where
  /-- Existence of Tate's residue-trace pairing for any finite separable extension `L₀ / K₀`
  of equal-characteristic-`p` Henselian discretely valued fields with uniformizer `t₀` and
  finite residue field `kL`. -/
  residueData : ∀ (K₀ : Type u) [Field K₀] [CharP K₀ p]
    (L₀ : Type u) [Field L₀] [CharP L₀ p] [Algebra K₀ L₀]
    [Module.Finite K₀ L₀] [Algebra.IsSeparable K₀ L₀]
    (kL : Type u) [Field kL] [Fintype kL] [CharP kL p] [Algebra (ZMod p) kL]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (vK : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing vK)]
    (vL : Valuation L₀ Γ₀)
    (t₀ : K₀),
    0 < vK t₀ → vK t₀ < 1 →
    (∀ x : K₀, x ≠ 0 → ∃ n : ℤ, vK x = vK (t₀ ^ n)) →
    (∀ x : K₀, vL (algebraMap K₀ L₀ x) = vK x) →
    Nonempty (ResField vK ≃+* ZMod p) →
    Nonempty (ResField vL ≃+* kL) →
    LocalFieldResidueData.{u} p K₀ L₀ kL vK vL t₀

end TateResidueInterface

/-! ### Interface 7: Kartas Tilting Reduction (`paper.tex` Cor 1.2(3)) -/

section KartasTiltingInterface

/-- **External Literature Interface 7: Kartas Tilting Reduction (Kartas *ANT* 2024 Cor. A;
Jahnke–Kartas *JAMS* 2025).**
Encapsulates the tilting decidability transfer from the equal-characteristic-`p` perfect hull
`(F₀, t) = (𝔽_p((t))^{1/p^∞}, t)` to the mixed-characteristic perfectoid-completion field
`ℚ_p(p^{1/p^∞})`, using Mathlib's genuine `ComputablePred` (`IsDecidableTheory`). -/
structure KartasTiltingReduction (p : ℕ) [Fact p.Prime] : Type (u + 1) where
  /-- The mixed-characteristic field `ℚ_p(p^{1/p^∞})`. -/
  QpPerf : Type u
  [instFieldQp : Field QpPerf]
  [instCharZeroQp : CharZero QpPerf]
  /-- Its `p`-adic valuation (rank 1, value group `ℤ[1/p]`, residue field `𝔽_p`). -/
  valQp : Valuation QpPerf ℝ≥0
  valQp_p_pos : 0 < valQp (p : QpPerf)
  valQp_p_lt_one : valQp (p : QpPerf) < 1
  resField_Qp : Nonempty (ResField valQp ≃+* ZMod p)
  /-- The equal-characteristic-`p` perfect hull `F₀ = 𝔽_p((t))^{1/p^∞}` with uniformizer `t₀`. -/
  F₀ : Type u
  [instFieldF0 : Field F₀]
  [instCharPF0 : CharP F₀ p]
  [instPerfectF0 : PerfectField F₀]
  valF₀ : Valuation F₀ ℝ≥0
  [instHenselianF0 : HenselianLocalRing (ValRing valF₀)]
  t₀ : F₀
  valF₀_t_pos : 0 < valF₀ t₀
  valF₀_t_lt_one : valF₀ t₀ < 1
  resField_F0 : Nonempty (ResField valF₀ ≃+* ZMod p)
  /-- Fixed Gödel encodings for `Lval.Sentence` and `LvalPure.Sentence`. -/
  encLval : Lval.Sentence ↪ ℕ
  encLvalPure : LvalPure.Sentence ↪ ℕ
  /-- **Kartas (*ANT* 2024, Cor. A) / Jahnke–Kartas (*JAMS* 2025)**: Decidability of
  `Th_{ℒ_val}(𝔽_p((t))^{1/p^∞}, t)` implies decidability of `Th_{ℒ_val^pure}(ℚ_p(p^{1/p^∞}))`. -/
  decidable_QpPerf_of_decidable_F0 :
    IsDecidableTheory encLval
      (letI := lvalStructureOfSubring (ValRing valF₀) t₀; Lval.completeTheory F₀) →
    IsDecidableTheory encLvalPure
      (letI := lvalPureStructure valQp; LvalPure.completeTheory QpPerf)

attribute [instance] KartasTiltingReduction.instFieldQp KartasTiltingReduction.instCharZeroQp
  KartasTiltingReduction.instFieldF0 KartasTiltingReduction.instCharPF0
  KartasTiltingReduction.instPerfectF0 KartasTiltingReduction.instHenselianF0

end KartasTiltingInterface

/-! ### Top-Level Bundle: `ExternalLiterature` -/

/-- Complete bundle of all seven published external-literature interfaces used across the
Perfect Hull Monograph (`paper.tex` v5, Sections 1–8). Passing `ext : ExternalLiterature p` as an
explicit hypothesis keeps every proved theorem 100% free of custom global `axiom`s. -/
structure ExternalLiterature (p : ℕ) [Fact p.Prime] : Type (u + 2) where
  /-- Moduli of stable pointed curves, Deligne–Mumford Thm 1.11, and local charts (Thm 3.1,
  Lem 3.2, Lem 3.3). -/
  moduli : ModuliOfStableCurves.{u} p
  /-- Deligne / Sharif–Woodcock / Adamczewski–Bell algebraic diagonals and étale-regular
  realizations on refined charts (Prop 3.4, Rem 3.5). -/
  diagonals : AlgebraicDiagonals.{u} p
  /-- Berkovich / BPR §5 type-II valuations, open residue discs, and annulus circles (§3.4,
  Lem 3.7). -/
  berkovich : BerkovichTypeII.{u} p
  /-- Robinson (1956) completeness of `ACVF_{p,p}` (Prop 3.9). -/
  acvf : ACVFCompleteness.{u} p
  /-- Serre (1958) Cartier operator and EGA III 7.7.5 cohomology/base change (Rem 3.5, §4.2,
  Lem 4.14). -/
  riemannRoch : NodalCurveRiemannRoch.{u} p
  /-- Tate (1968) (R6) residue-trace formula and Schmid–Witt orthogonality (Lem 5.3). -/
  tateResidue : TateResidueTrace.{u} p
  /-- Kartas (*ANT* 2024 Cor. A) / Jahnke–Kartas (*JAMS* 2025) tilting decidability reduction
  (Cor 1.2(3)). -/
  kartasTilting : KartasTiltingReduction.{u} p

end MVLean.Research.PerfectHullMonograph
