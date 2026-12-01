/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.PerfectHullMonograph.ExternalLiterature
import MVLean.Research.LaurentDecidability.PerfectoidCoarsening
import MVLean.Algebra.ValuedFields.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.PowerBasis
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.Field.ULift
import Mathlib.ModelTheory.Encoding
import Mathlib.Computability.Reduce

/-!
# Fontaine Tilting, Perfectoid Coarsening, and Kartas Tilting Reduction

This module formalizes, with **zero `sorry`** and **zero custom global axioms** in Lean 4.36.0,
the perfectoid tilting, valuation coarsening, and mixed/equal-characteristic constructions
underlying Interface 7 (`KartasTiltingReduction.{u} p`, Kartas *ANT* 2024 Cor. A / Jahnke–Kartas
*JAMS* 2025) from `MVLean.Research.PerfectHullMonograph.ExternalLiterature`:

1. **Fontaine's Perfect Tilt Functor `PerfLimit p A` & Jahnke–Kartas Coarsening Bridge**:
   - `PerfLimit p A := { f : ℕ → A // ∀ n, f (n + 1) ^ p = f n }` for any char-`p` commutative
     ring `A`, equipped with full `CommRing`, `CharP _ p`, explicit bijective Frobenius
     (`perfLimit_frobenius_bijective`), and functorial equivalence `perfLimitEquivOfRingEquiv`.
   - Direct bridge to `MVLean.Research.LaurentDecidability.PerfectoidCoarsening`: convex-subgroup
     coarsening preserves Henselianity in both mixed and equal characteristic
     (`perfectoid_coarsen_henselian`), together with Jahnke–Kartas *JAMS* 2025 Lemmas 4.1.1–4.1.2
     (`jahnke_kartas_small_different`, `jahnke_kartas_coarse_unramified_step`).
2. **Genuine Mixed-Characteristic Perfectoid Field `ℚ_p(p^{1/p^∞})`**:
   - Constructs the Eisenstein tower `K_n = ℚ_[p](p^{1/p^n}) ⊆ AlgebraicClosure ℚ_[p]`
     (`irreducible_X_pow_sub_p` via `Polynomial.irreducible_of_eisenstein_criterion` + Gauss's lemma),
     its exact rank-1 `ℝ≥0`-valuation `valKn` (multiplicativity proved unconditionally via unique
     dominant weight), and its directed union `QpPerfRaw p = ⨆ n, K_n` (and `ULift` `QpPerf.{u} p`)
     with `valQp p = p⁻¹ ∈ (0, 1)` and explicit residue isomorphism `ResField valQp ≃+* ZMod p`.
3. **Genuine Equal-Characteristic Perfect Hull `F₀ = 𝔽_p((t))^{1/p^∞}`**:
   - Constructs `F0PerfRaw p = ⋃_m 𝔽_p((t^{1/p^m})) ⊆ HahnSeries ℚ (ZMod p)` (and `ULift`
     `F0Perf.{u} p`) with `CharP _ p`, `PerfectField`, exact `ℝ≥0`-valuation `valF0 t₀ = p⁻¹`,
     explicit residue isomorphism `ResField valF0 ≃+* ZMod p`, and **unconditional**
     `HenselianLocalRing (ValRing valF0)` via `X`-adic completeness of `PowerSeries (ZMod p)`.
4. **Fontaine's Fundamental Perfectoid Tilt Isomorphism (`𝒪_{ℚ_p(p^{1/p^∞})}/(p) ≃+* 𝒪_{F₀}/(t₀)`)**:
   - Unconditionally constructs `fontaine_tilt_mod_p_equiv :
     (ValRing (valQpRaw p) ⧸ Ideal.span {pR}) ≃+* (ValRing (valF0Raw p) ⧸ Ideal.span {t0R})`
     and lifts it via `PerfLimit` to `fontaine_tilt_perfLimit_equiv`, together with the injective
     embedding `valRing_F0_to_perfLimit : ValRing (valF0Raw p) →+* PerfLimit p (𝒪_{F₀} / t₀)`.
5. **Computable Gödel Encodings `encLval`, `encLvalPure` & Computable Decidability Transfer**:
   - Explicit injections `encLval : Lval.Sentence ↪ ℕ` and `encLvalPure : LvalPure.Sentence ↪ ℕ`
     built from `FirstOrder.Language.BoundedFormula.encoding` and `Encodable`.
   - Unconditional `decidable_of_computable_code_reduction` via `ComputablePred`.
6. **Discharge of `ExternalLiterature.KartasTiltingReduction.{u} p`**:
   - Isolates ONLY Kartas's mixed-characteristic syntactic transfer theorem
     (`KartasSyntacticTransferHypothesis p`) on top of Parts 1–5 and discharges
     `kartasTiltingReduction : KartasSyntacticTransferHypothesis p → KartasTiltingReduction.{u} p`.
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph.ExternalLit.PerfectoidTilting

open MVLean.Research.PerfectHullMonograph
open MVLean.Research.LaurentDecidability.PerfectoidCoarsening
open MVLean.Algebra.ValuedFields
open Polynomial FirstOrder FirstOrder.Language
open scoped NNReal LaurentSeries

universe u v

/-! ### Part 1: Fontaine's Perfect Tilt Functor `PerfLimit p A` & Coarsening Bridge -/

section FontainePerfLimit

/-- **Fontaine's inverse-limit perfection `A^♭ = lim_{x ↦ x^p} A`** for any commutative ring `A`
of characteristic `p` (e.g., `A = 𝒪_K / (p)` or `A = 𝒪_{K^♭} / (t)`). In characteristic `p`,
Frobenius is a ring homomorphism, so componentwise `+` and `*` make `PerfLimit p A` a **perfect**
commutative ring of characteristic `p`. -/
structure PerfLimit (p : ℕ) (A : Type u) [CommRing A] : Type u where
  seq : ℕ → A
  compat : ∀ n : ℕ, (seq (n + 1)) ^ p = seq n

namespace PerfLimit

variable {p : ℕ} {A : Type u} [CommRing A]

@[ext]
theorem ext {x y : PerfLimit p A} (h : ∀ n, x.seq n = y.seq n) : x = y := by
  cases x; cases y; congr; exact funext h

section Operations

variable [hp : Fact p.Prime] [CharP A p]

instance : Zero (PerfLimit p A) where
  zero := ⟨fun _ => 0, fun _ => zero_pow hp.out.ne_zero⟩

instance : One (PerfLimit p A) where
  one := ⟨fun _ => 1, fun _ => one_pow p⟩

instance : Add (PerfLimit p A) where
  add x y := ⟨fun n => x.seq n + y.seq n, fun n => by
    rw [add_pow_char, x.compat n, y.compat n]⟩

instance : Mul (PerfLimit p A) where
  mul x y := ⟨fun n => x.seq n * y.seq n, fun n => by
    rw [mul_pow, x.compat n, y.compat n]⟩

instance : Neg (PerfLimit p A) where
  neg x := ⟨fun n => -(x.seq n), fun n => by
    have h1 : (-x.seq (n + 1) + x.seq (n + 1)) ^ p = 0 := by
      rw [neg_add_cancel, zero_pow hp.out.ne_zero]
    rw [add_pow_char, x.compat n] at h1
    exact eq_neg_of_add_eq_zero_left h1⟩

instance : Sub (PerfLimit p A) where
  sub x y := ⟨fun n => x.seq n - y.seq n, fun n => by
    rw [sub_pow_char, x.compat n, y.compat n]⟩

instance : CommRing (PerfLimit p A) where
  add_assoc a b c := by ext n; exact add_assoc _ _ _
  zero_add a := by ext n; exact zero_add _
  add_zero a := by ext n; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm a b := by ext n; exact add_comm _ _
  neg_add_cancel a := by ext n; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext n; exact sub_eq_add_neg _ _
  mul_assoc a b c := by ext n; exact mul_assoc _ _ _
  one_mul a := by ext n; exact one_mul _
  mul_one a := by ext n; exact mul_one _
  left_distrib a b c := by ext n; exact left_distrib _ _ _
  right_distrib a b c := by ext n; exact right_distrib _ _ _
  zero_mul a := by ext n; exact zero_mul _
  mul_zero a := by ext n; exact mul_zero _
  mul_comm a b := by ext n; exact mul_comm _ _

omit [CharP A p] in
lemma seq_zero (n : ℕ) : (0 : PerfLimit p A).seq n = 0 := rfl
omit hp [CharP A p] in
lemma seq_one (n : ℕ) : (1 : PerfLimit p A).seq n = 1 := rfl
lemma seq_add (x y : PerfLimit p A) (n : ℕ) : (x + y).seq n = x.seq n + y.seq n := rfl
omit hp [CharP A p] in
lemma seq_mul (x y : PerfLimit p A) (n : ℕ) : (x * y).seq n = x.seq n * y.seq n := rfl
lemma seq_pow (x : PerfLimit p A) (k n : ℕ) : (x ^ k).seq n = (x.seq n) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, seq_one]
  | succ k ih => rw [pow_succ, pow_succ, seq_mul, ih]

lemma seq_natCast (m n : ℕ) : ((m : PerfLimit p A)).seq n = (m : A) := by
  induction m with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, seq_zero]
  | succ m ih => rw [Nat.cast_succ, Nat.cast_succ, seq_add, ih, seq_one]

instance : CharP (PerfLimit p A) p where
  cast_eq_zero_iff m := by
    constructor
    · intro h
      have h0 := congrArg (fun z : PerfLimit p A => z.seq 0) h
      rw [seq_natCast, seq_zero] at h0
      exact (CharP.cast_eq_zero_iff A p m).mp h0
    · intro hdvd
      ext n
      rw [seq_natCast, seq_zero]
      exact (CharP.cast_eq_zero_iff A p m).mpr hdvd

/-- Canonical projection `x ↦ x.seq n` as a ring homomorphism `PerfLimit p A →+* A`. -/
def proj (n : ℕ) : PerfLimit p A →+* A where
  toFun x := x.seq n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Explicit inverse-Frobenius shift `shift(x)_n = x_{n+1}` on `PerfLimit p A`. -/
def invFrobShift : PerfLimit p A →+* PerfLimit p A where
  toFun x := ⟨fun n => x.seq (n + 1), fun n => x.compat (n + 1)⟩
  map_one' := by ext n; rfl
  map_mul' _ _ := by ext n; rfl
  map_zero' := by ext n; rfl
  map_add' _ _ := by ext n; rfl

/-- **Fontaine's tilt `PerfLimit p A` is a PERFECT characteristic-`p` ring:**
Frobenius `x ↦ x ^ p` is bijective with explicit two-sided inverse `invFrobShift`. -/
theorem frobenius_bijective : Function.Bijective (fun x : PerfLimit p A => x ^ p) := by
  refine ⟨fun x y hxy => ?_, fun x => ⟨invFrobShift x, ?_⟩⟩
  · ext n
    have h := congrArg (fun z : PerfLimit p A => z.seq (n + 1)) hxy
    rw [seq_pow, seq_pow, x.compat n, y.compat n] at h
    exact h
  · ext n
    rw [seq_pow]
    exact x.compat n

/-- Functoriality of `PerfLimit p`: any ring hom `φ : A →+* B` induces `PerfLimit p A →+* PerfLimit p B`. -/
def map {B : Type v} [CommRing B] [CharP B p] (φ : A →+* B) :
    PerfLimit p A →+* PerfLimit p B where
  toFun x := ⟨fun n => φ (x.seq n), fun n => by rw [← map_pow, x.compat n]⟩
  map_one' := by ext n; exact map_one φ
  map_mul' _ _ := by ext n; exact map_mul φ _ _
  map_zero' := by ext n; exact map_zero φ
  map_add' _ _ := by ext n; exact map_add φ _ _

/-- Any ring isomorphism `A ≃+* B` between char-`p` rings lifts canonically to an isomorphism of
their perfect Fontaine limits `PerfLimit p A ≃+* PerfLimit p B`. -/
def equivOfRingEquiv {B : Type v} [CommRing B] [CharP B p] (e : A ≃+* B) :
    PerfLimit p A ≃+* PerfLimit p B where
  toFun := map e.toRingHom
  invFun := map e.symm.toRingHom
  left_inv x := by ext n; exact e.symm_apply_apply (x.seq n)
  right_inv y := by ext n; exact e.apply_symm_apply (y.seq n)
  map_mul' _ _ := map_mul (map e.toRingHom) _ _
  map_add' _ _ := map_add (map e.toRingHom) _ _

end Operations

end PerfLimit

/-- **Jahnke–Kartas Coarsening Henselianity Bridge (`PerfectoidCoarsening`):**
For ANY Henselian valued field `(K, v)` (mixed or equal characteristic, arbitrary rank) and any
element `π ∈ K` with `0 < v π < 1`, coarsening `v` by the principal convex subgroup generated by
`v π` preserves Henselianity (`HenselianLocalRing`) whenever its `≤ 1` values are attained by `v`. -/
theorem perfectoid_coarsen_henselian {K : Type u} [Field K]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) [HenselianLocalRing (ValRing v)]
    (π : K) (hπ_pos : 0 < v π) (hπ_lt : v π < 1)
    (hAtt : ∀ d ∈ principalMulConvex (Units.mk0 (v π) hπ_pos.ne'), d ≤ 1 → ∃ t : K, v t = (d : Γ₀)) :
    let γ : ValGroup Γ₀ := Units.mk0 (v π) hπ_pos.ne'
    let hγ : γ ≤ 1 := hπ_lt.le
    HenselianLocalRing
      (ValRing (coarsenValuation (principalMulConvex γ) v (principalMulConvex_convex γ hγ))) :=
  henselianLocalRing_coarsenValuation (principalMulConvex (Units.mk0 (v π) hπ_pos.ne')) v
    (principalMulConvex_convex _ hπ_lt.le) hAtt

end FontainePerfLimit

/-! ### Part 2: Genuine Mixed-Characteristic Perfectoid Field `ℚ_p(p^{1/p^∞})` -/

section MixedCharQpPerf

variable (p : ℕ) [hp : Fact p.Prime]

/-- Compatible tower of `p`-power roots of `p` in `AlgebraicClosure ℚ_[p]`:
`padicRoot p 0 = p`, `(padicRoot p (n + 1)) ^ p = padicRoot p n`. -/
def padicRoot : ℕ → AlgebraicClosure ℚ_[p]
  | 0 => algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (p : ℚ_[p])
  | n + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (padicRoot n) hp.out.pos)

theorem padicRoot_zero :
    padicRoot p 0 = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (p : ℚ_[p]) := by
  simp [padicRoot]

theorem padicRoot_succ_pow (n : ℕ) :
    (padicRoot p (n + 1)) ^ p = padicRoot p n :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (padicRoot p n) hp.out.pos)

theorem padicRoot_pow_prime_pow (n : ℕ) :
    (padicRoot p n) ^ (p ^ n) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (p : ℚ_[p]) := by
  induction n with
  | zero => simp [padicRoot_zero]
  | succ n ih =>
    rw [pow_succ', pow_mul, padicRoot_succ_pow, ih]

theorem padicRoot_ne_zero (n : ℕ) : padicRoot p n ≠ 0 := by
  intro h0
  have h := padicRoot_pow_prime_pow p n
  rw [h0, zero_pow (pow_ne_zero n hp.out.ne_zero)] at h
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  exact hp_ne ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective (by simpa using h.symm))

/-- The `n`-th finite Eisenstein layer `K_n = ℚ_p(p^{1/p^n}) ⊆ AlgebraicClosure ℚ_[p]`. -/
def QpLayer (n : ℕ) : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) :=
  IntermediateField.adjoin ℚ_[p] {padicRoot p n}

theorem QpLayer_mono {m n : ℕ} (h : m ≤ n) : QpLayer p m ≤ QpLayer p n := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine le_trans ih ?_
    rw [QpLayer, IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    rw [← padicRoot_succ_pow p k]
    exact pow_mem (IntermediateField.subset_adjoin ℚ_[p] {padicRoot p (k + 1)} (Set.mem_singleton _)) p

/-- The polynomial `X^(p^n) - p ∈ ℤ_[p][X]` is Eisenstein at `(p)`, hence irreducible over `ℚ_[p]`. -/
theorem irreducible_X_pow_sub_p (n : ℕ) :
    Irreducible (X ^ (p ^ n) - C (p : ℚ_[p]) : (ℚ_[p])[X]) := by
  have hd_pos : 0 < p ^ n := pow_pos hp.out.pos n
  let fZ : (ℤ_[p])[X] := X ^ (p ^ n) - C (p : ℤ_[p])
  have hfZ_monic : fZ.Monic :=
    (monic_X_pow (p ^ n)).sub_of_left (by
      rw [degree_X_pow]
      exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hd_pos))
  have hfZ_deg : fZ.degree = (p ^ n : WithBot ℕ) := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt]
    · exact degree_X_pow (p ^ n)
    · rw [degree_X_pow]
      exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hd_pos)
  let P : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p])}
  have hP_max : P = IsLocalRing.maximalIdeal ℤ_[p] := (PadicInt.maximalIdeal_eq_span_p).symm
  have hP_prime : P.IsPrime := hP_max ▸ Ideal.IsMaximal.isPrime (IsLocalRing.maximalIdeal.isMaximal ℤ_[p])
  have hlead_not : fZ.leadingCoeff ∉ P := by
    rw [hfZ_monic.leadingCoeff, hP_max, IsLocalRing.mem_maximalIdeal]
    exact fun h => h isUnit_one
  have hcoeff_mem : ∀ k : ℕ, (k : WithBot ℕ) < fZ.degree → fZ.coeff k ∈ P := by
    intro k hk
    rw [hfZ_deg] at hk
    have hk_lt : k < p ^ n := WithBot.coe_lt_coe.mp hk
    simp only [fZ, coeff_sub, coeff_X_pow, hk_lt.ne, ↓reduceIte, zero_sub, coeff_C]
    split_ifs
    · exact Submodule.neg_mem P (Ideal.subset_span (Set.mem_singleton _))
    · simp
  have h0_not_sq : fZ.coeff 0 ∉ P ^ 2 := by
    have hcoeff0 : fZ.coeff 0 = -(p : ℤ_[p]) := by
      simp [fZ, hd_pos.ne'.symm]
    rw [hcoeff0, Ideal.neg_mem_iff, pow_two, Ideal.span_singleton_mul_span_singleton,
      Ideal.mem_span_singleton]
    rintro ⟨u, hu⟩
    have hnorm := congrArg (fun z : ℤ_[p] => ‖z‖) hu
    rw [PadicInt.norm_p, norm_mul, norm_mul, PadicInt.norm_p] at hnorm
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
    have h1 : (p : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := by
      calc (p : ℝ)⁻¹ = (p : ℝ)⁻¹ * (p : ℝ)⁻¹ * ‖u‖ := hnorm
        _ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one u) (by positivity)
        _ = (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := mul_one _
    have h2 : (1 : ℝ) ≤ (p : ℝ)⁻¹ := by
      have := mul_le_mul_of_nonneg_left h1 hp_pos.le
      rwa [mul_inv_cancel₀ hp_pos.ne', ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul] at this
    have h3 : (p : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h2 hp_pos.le
      rwa [mul_one, mul_inv_cancel₀ hp_pos.ne'] at this
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
    linarith
  have hirrZ : Irreducible fZ :=
    Polynomial.irreducible_of_eisenstein_criterion hP_prime hlead_not hcoeff_mem
      (by rw [hfZ_deg]; exact_mod_cast hd_pos) h0_not_sq hfZ_monic.isPrimitive
  have hmap : fZ.map (algebraMap ℤ_[p] ℚ_[p]) = X ^ (p ^ n) - C (p : ℚ_[p]) := by
    simp [fZ]
  rw [← hmap]
  exact (hfZ_monic.irreducible_iff_irreducible_map_fraction_map).mp hirrZ

theorem minpoly_padicRoot (n : ℕ) :
    minpoly ℚ_[p] (padicRoot p n) = X ^ (p ^ n) - C (p : ℚ_[p]) := by
  have hd_pos : 0 < p ^ n := pow_pos hp.out.pos n
  have hmonic : (X ^ (p ^ n) - C (p : ℚ_[p]) : (ℚ_[p])[X]).Monic :=
    (monic_X_pow (p ^ n)).sub_of_left (by
      rw [degree_X_pow]
      exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hd_pos))
  refine (minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_p p n) ?_ hmonic).symm
  simp [padicRoot_pow_prime_pow]

/-- The `ℚ_[p]`-power basis `1, π_n, …, π_n^{p^n - 1}` of `QpLayer p n`. -/
def QpLayerPowerBasis (n : ℕ) : PowerBasis ℚ_[p] (QpLayer p n) :=
  IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (padicRoot p n))

theorem QpLayerPowerBasis_dim (n : ℕ) : (QpLayerPowerBasis p n).dim = p ^ n := by
  change (minpoly ℚ_[p] (padicRoot p n)).natDegree = p ^ n
  rw [minpoly_padicRoot p n, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow (p ^ n)
  · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    exact pow_pos hp.out.pos n

/-- Coordinate `i < p^n` of `x ∈ QpLayer p n` in the power basis `1, π_n, …, π_n^{p^n - 1}`. -/
def QpLayerCoord (n : ℕ) (x : QpLayer p n) (i : Fin (p ^ n)) : ℚ_[p] :=
  (QpLayerPowerBasis p n).basis.repr x (i.cast (QpLayerPowerBasis_dim p n).symm)

theorem QpLayer_eq_sum_coords (n : ℕ) (x : QpLayer p n) :
    (x : AlgebraicClosure ℚ_[p]) =
      ∑ i : Fin (p ^ n), algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpLayerCoord p n x i) *
        (padicRoot p n) ^ i.val := by
  have hsum := ((QpLayerPowerBasis p n).basis.sum_repr x).symm
  have hcoe := congrArg (QpLayer p n).val hsum
  rw [map_sum] at hcoe
  change (QpLayer p n).val x = _
  rw [hcoe]
  refine Finset.sum_equiv (Fin.castOrderIso (QpLayerPowerBasis_dim p n)).toEquiv
    (fun _ => by simp) (fun i _ => ?_)
  rw [PowerBasis.coe_basis, Algebra.smul_def, map_mul, map_pow]
  rfl

theorem QpLayerCoord_unique (n : ℕ) (x : QpLayer p n) (c : Fin (p ^ n) → ℚ_[p])
    (h : (x : AlgebraicClosure ℚ_[p]) =
      ∑ i : Fin (p ^ n), algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (c i) *
        (padicRoot p n) ^ i.val) :
    ∀ i : Fin (p ^ n), QpLayerCoord p n x i = c i := by
  let e := Fin.castOrderIso (QpLayerPowerBasis_dim p n)
  let c' : Fin (QpLayerPowerBasis p n).dim → ℚ_[p] := fun j => c (e j)
  have hx_eq : x = ∑ j : Fin (QpLayerPowerBasis p n).dim,
      c' j • (QpLayerPowerBasis p n).basis j := by
    apply Subtype.ext
    change (x : AlgebraicClosure ℚ_[p]) = (QpLayer p n).val _
    rw [h, map_sum]
    symm
    refine Finset.sum_equiv e.toEquiv (fun _ => by simp) (fun j _ => ?_)
    rw [PowerBasis.coe_basis, Algebra.smul_def, map_mul, map_pow]
    rfl
  intro i
  let f : QpLayer p n →ₗ[ℚ_[p] ] ℚ_[p] :=
    (Finsupp.lapply (i.cast (QpLayerPowerBasis_dim p n).symm)).comp
      (QpLayerPowerBasis p n).basis.repr.toLinearMap
  have hj := congrArg f hx_eq
  rw [map_sum] at hj
  simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_smul,
    Finsupp.lapply_apply, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hj
  simpa [QpLayerCoord, c', e] using hj

/-- Exact `ℝ≥0` weight of a single basis term `c * π_n^i` in `K_n = ℚ_p(p^{1/p^n})`:
`‖c‖₊ * p^(-i / p^n)`. -/
def padicTermWeight (n : ℕ) (c : ℚ_[p]) (i : ℕ) : ℝ≥0 :=
  ‖c‖₊ * (p : ℝ≥0) ^ (-(i : ℝ) / (p ^ n : ℝ))

theorem padicTermWeight_zero (n i : ℕ) : padicTermWeight p n 0 i = 0 := by
  simp [padicTermWeight]

theorem padicTermWeight_pos_iff (n i : ℕ) (c : ℚ_[p]) :
    0 < padicTermWeight p n c i ↔ c ≠ 0 := by
  unfold padicTermWeight
  have hp_pos : (0 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.pos
  have hrpow_pos : (0 : ℝ≥0) < (p : ℝ≥0) ^ (-(i : ℝ) / (p ^ n : ℝ)) := NNReal.rpow_pos hp_pos
  constructor
  · intro h h0; subst h0; simp at h
  · intro hc
    exact mul_pos (nnNorm_pos.mpr hc) hrpow_pos

/-- Exact formula `padicTermWeight p n c i = p^(-(c.valuation + i / p^n))` for `c ≠ 0`. -/
theorem padicTermWeight_eq_rpow (n i : ℕ) {c : ℚ_[p]} (hc : c ≠ 0) :
    padicTermWeight p n c i =
      (p : ℝ≥0) ^ (-((c.valuation : ℝ) + (i : ℝ) / (p ^ n : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  apply NNReal.coe_injective
  simp only [padicTermWeight, NNReal.coe_mul, coe_nnNorm, NNReal.coe_rpow, NNReal.coe_natCast,
    Padic.norm_eq_zpow_neg_valuation hc]
  rw [← Real.rpow_intCast, ← Real.rpow_add hp_pos]
  congr 1
  push_cast
  ring

/-- **Strict weight separation on `0 ≤ i < p^n`:** Two nonzero terms `c_i π_n^i` and `c_j π_n^j`
with `i, j < p^n` have EQUAL weight ONLY IF `i = j` (and `c_i.valuation = c_j.valuation`)! -/
theorem padicTermWeight_eq_imp_index_eq (n : ℕ) {i j : ℕ} (hi : i < p ^ n) (hj : j < p ^ n)
    {c d : ℚ_[p]} (hc : c ≠ 0) (hd : d ≠ 0)
    (heq : padicTermWeight p n c i = padicTermWeight p n d j) :
    i = j := by
  rw [padicTermWeight_eq_rpow p n i hc, padicTermWeight_eq_rpow p n j hd] at heq
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hreal : (p : ℝ) ^ (-((c.valuation : ℝ) + (i : ℝ) / (p ^ n : ℝ))) =
      (p : ℝ) ^ (-((d.valuation : ℝ) + (j : ℝ) / (p ^ n : ℝ))) := by
    have := congrArg NNReal.toReal heq
    simpa [NNReal.coe_rpow] using this
  have hexp := (Real.strictMono_rpow_of_base_gt_one hp1).injective hreal
  have hpn_pos : (0 : ℝ) < (p ^ n : ℝ) := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
    positivity
  have hmul : ((c.valuation : ℝ) * (p ^ n : ℝ) + (i : ℝ)) =
      ((d.valuation : ℝ) * (p ^ n : ℝ) + (j : ℝ)) := by
    have h1 : (c.valuation : ℝ) + (i : ℝ) / (p ^ n : ℝ) =
        (d.valuation : ℝ) + (j : ℝ) / (p ^ n : ℝ) := by linarith
    have h2 := congrArg (fun t : ℝ => t * (p ^ n : ℝ)) h1
    field_simp [hpn_pos.ne'] at h2
    linarith
  have hint : c.valuation * (p ^ n : ℤ) + (i : ℤ) = d.valuation * (p ^ n : ℤ) + (j : ℤ) := by
    exact_mod_cast hmul
  have hmod := congrArg (fun z : ℤ => z % (p ^ n : ℤ)) hint
  rw [Int.mul_add_emod_self_right, Int.mul_add_emod_self_right,
    Int.emod_eq_of_lt (Int.natCast_nonneg i) (by exact_mod_cast hi),
    Int.emod_eq_of_lt (Int.natCast_nonneg j) (by exact_mod_cast hj)] at hmod
  exact_mod_cast hmod

/-- The exact rank-1 valuation `valKn p n : QpLayer p n → ℝ≥0`:
`valKn p n (∑ c_i π_n^i) = sup_{i < p^n} ‖c_i‖₊ * p^(-i / p^n)`. -/
def valKnFun (n : ℕ) (x : QpLayer p n) : ℝ≥0 :=
  Finset.univ.sup (fun i : Fin (p ^ n) => padicTermWeight p n (QpLayerCoord p n x i) i.val)

theorem valKnFun_zero (n : ℕ) : valKnFun p n 0 = 0 := by
  unfold valKnFun
  refine le_antisymm (Finset.sup_le fun i _ => ?_) zero_le
  have h0 : QpLayerCoord p n 0 i = 0 := QpLayerCoord_unique p n 0 (fun _ => 0) (by simp) i
  rw [h0, padicTermWeight_zero]

theorem valKnFun_algebraMap (n : ℕ) (c : ℚ_[p]) :
    valKnFun p n (algebraMap ℚ_[p] (QpLayer p n) c) = ‖c‖₊ := by
  have hd_pos : 0 < p ^ n := pow_pos hp.out.pos n
  let i0 : Fin (p ^ n) := ⟨0, hd_pos⟩
  have hcoords : ∀ i : Fin (p ^ n),
      QpLayerCoord p n (algebraMap ℚ_[p] (QpLayer p n) c) i = if i = i0 then c else 0 :=
    QpLayerCoord_unique p n _ (fun i => if i = i0 then c else 0) (by
      rw [Finset.sum_eq_single i0]
      · simp [i0]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ i0) h)
  unfold valKnFun
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    rw [hcoords i]
    split_ifs with hi
    · subst hi; simp [padicTermWeight, i0]
    · simp [padicTermWeight_zero]
  · have hle := Finset.le_sup (f := fun i : Fin (p ^ n) =>
        padicTermWeight p n (QpLayerCoord p n (algebraMap ℚ_[p] (QpLayer p n) c) i) i.val)
      (Finset.mem_univ i0)
    rw [hcoords i0] at hle
    simpa [padicTermWeight, i0] using hle

theorem valKnFun_add_le (n : ℕ) (x y : QpLayer p n) :
    valKnFun p n (x + y) ≤ max (valKnFun p n x) (valKnFun p n y) := by
  unfold valKnFun
  refine Finset.sup_le fun i _ => ?_
  have hcoord : QpLayerCoord p n (x + y) i = QpLayerCoord p n x i + QpLayerCoord p n y i := by
    simp only [QpLayerCoord, map_add, Finsupp.add_apply]
  rw [hcoord, padicTermWeight]
  have htri : ‖QpLayerCoord p n x i + QpLayerCoord p n y i‖₊ ≤
      max ‖QpLayerCoord p n x i‖₊ ‖QpLayerCoord p n y i‖₊ := by
    exact_mod_cast Padic.nonarchimedean (QpLayerCoord p n x i) (QpLayerCoord p n y i)
  rcases max_cases ‖QpLayerCoord p n x i‖₊ ‖QpLayerCoord p n y i‖₊ with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax] at htri
    exact le_trans (mul_le_mul' htri le_rfl)
      (le_max_of_le_left (Finset.le_sup (f := fun j : Fin (p ^ n) =>
        padicTermWeight p n (QpLayerCoord p n x j) j.val) (Finset.mem_univ i)))
  · rw [hmax] at htri
    exact le_trans (mul_le_mul' htri le_rfl)
      (le_max_of_le_right (Finset.le_sup (f := fun j : Fin (p ^ n) =>
        padicTermWeight p n (QpLayerCoord p n y j) j.val) (Finset.mem_univ i)))

private lemma padic_sum_nnNorm_le {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) (B : ℝ≥0)
    (hf : ∀ a ∈ s, ‖f a‖₊ ≤ B) : ‖∑ a ∈ s, f a‖₊ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    have htri : ‖f a + ∑ b ∈ s, f b‖₊ ≤ max ‖f a‖₊ ‖∑ b ∈ s, f b‖₊ := by
      exact_mod_cast Padic.nonarchimedean (f a) (∑ b ∈ s, f b)
    exact le_trans htri (max_le (hf a (Finset.mem_insert_self ..))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))))

private lemma padic_sum_nnNorm_lt {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) {B : ℝ≥0}
    (hB : 0 < B) (hf : ∀ a ∈ s, ‖f a‖₊ < B) : ‖∑ a ∈ s, f a‖₊ < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    have htri : ‖f a + ∑ b ∈ s, f b‖₊ ≤ max ‖f a‖₊ ‖∑ b ∈ s, f b‖₊ := by
      exact_mod_cast Padic.nonarchimedean (f a) (∑ b ∈ s, f b)
    exact lt_of_le_of_lt htri (max_lt (hf a (Finset.mem_insert_self ..))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))))

/-- **Unconditional multiplicativity `valKnFun p n (x * y) = valKnFun p n x * valKnFun p n y`:**
Every nonzero `x, y ∈ K_n` have unique dominant basis indices `i₀, j₀ < p^n` (by
`padicTermWeight_eq_imp_index_eq`), so the product coefficient at `(i₀ + j₀) mod p^n` strictly
dominates all other terms! -/
theorem valKnFun_mul (n : ℕ) (x y : QpLayer p n) :
    valKnFun p n (x * y) = valKnFun p n x * valKnFun p n y := by
  by_cases hx : x = 0
  · subst hx; simp [valKnFun_zero]
  by_cases hy : y = 0
  · subst hy; simp [valKnFun_zero]
  have hd_pos : 0 < p ^ n := pow_pos hp.out.pos n
  have hne : (Finset.univ : Finset (Fin (p ^ n))).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  let wx : Fin (p ^ n) → ℝ≥0 := fun i => padicTermWeight p n (QpLayerCoord p n x i) i.val
  let wy : Fin (p ^ n) → ℝ≥0 := fun j => padicTermWeight p n (QpLayerCoord p n y j) j.val
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ wx hne
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ wy hne
  have hvx_eq : valKnFun p n x = wx i₀ :=
    le_antisymm (Finset.sup_le fun i _ => hi₀_max i (Finset.mem_univ i))
      (Finset.le_sup (f := wx) (Finset.mem_univ i₀))
  have hvy_eq : valKnFun p n y = wy j₀ :=
    le_antisymm (Finset.sup_le fun j _ => hj₀_max j (Finset.mem_univ j))
      (Finset.le_sup (f := wy) (Finset.mem_univ j₀))
  have hcx_ne : QpLayerCoord p n x i₀ ≠ 0 := by
    intro h0
    apply hx; apply Subtype.ext; rw [QpLayer_eq_sum_coords p n x]
    apply Finset.sum_eq_zero; intro i _
    have hle := hi₀_max i (Finset.mem_univ i)
    have h0' : wx i₀ = 0 := by simp [wx, h0, padicTermWeight_zero]
    rw [h0'] at hle
    have hci0 : QpLayerCoord p n x i = 0 := by
      by_contra hci
      exact not_lt_of_ge hle ((padicTermWeight_pos_iff p n i.val _).mpr hci)
    simp [hci0]
  have hcy_ne : QpLayerCoord p n y j₀ ≠ 0 := by
    intro h0
    apply hy; apply Subtype.ext; rw [QpLayer_eq_sum_coords p n y]
    apply Finset.sum_eq_zero; intro j _
    have hle := hj₀_max j (Finset.mem_univ j)
    have h0' : wy j₀ = 0 := by simp [wy, h0, padicTermWeight_zero]
    rw [h0'] at hle
    have hcj0 : QpLayerCoord p n y j = 0 := by
      by_contra hcj
      exact not_lt_of_ge hle ((padicTermWeight_pos_iff p n j.val _).mpr hcj)
    simp [hcj0]
  have hwx_pos : 0 < wx i₀ := (padicTermWeight_pos_iff p n i₀.val _).mpr hcx_ne
  have hwy_pos : 0 < wy j₀ := (padicTermWeight_pos_iff p n j₀.val _).mpr hcy_ne
  have hi₀_strict : ∀ i : Fin (p ^ n), i ≠ i₀ → wx i < wx i₀ := by
    intro i hne_i
    refine lt_of_le_of_ne (hi₀_max i (Finset.mem_univ i)) ?_
    intro heq
    by_cases hci : QpLayerCoord p n x i = 0
    · have h0' : wx i = 0 := by simp [wx, hci, padicTermWeight_zero]
      rw [h0'] at heq; exact hwx_pos.ne heq
    · exact hne_i (Fin.ext (padicTermWeight_eq_imp_index_eq p n i.isLt i₀.isLt hci hcx_ne heq))
  have hj₀_strict : ∀ j : Fin (p ^ n), j ≠ j₀ → wy j < wy j₀ := by
    intro j hne_j
    refine lt_of_le_of_ne (hj₀_max j (Finset.mem_univ j)) ?_
    intro heq
    by_cases hcj : QpLayerCoord p n y j = 0
    · have h0' : wy j = 0 := by simp [wy, hcj, padicTermWeight_zero]
      rw [h0'] at heq; exact hwy_pos.ne heq
    · exact hne_j (Fin.ext (padicTermWeight_eq_imp_index_eq p n j.isLt j₀.isLt hcj hcy_ne heq))
  let prodCoeff : Fin (p ^ n) → ℚ_[p] := fun k =>
    ∑ i : Fin (p ^ n), ∑ j : Fin (p ^ n),
      if i.val + j.val = k.val then QpLayerCoord p n x i * QpLayerCoord p n y j
      else if i.val + j.val = k.val + p ^ n then
        QpLayerCoord p n x i * QpLayerCoord p n y j * (p : ℚ_[p])
      else 0
  have hxy_coords : ∀ k : Fin (p ^ n), QpLayerCoord p n (x * y) k = prodCoeff k := by
    apply QpLayerCoord_unique p n (x * y) prodCoeff
    rw [IntermediateField.coe_mul, QpLayer_eq_sum_coords p n x, QpLayer_eq_sum_coords p n y,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    symm
    simp only [prodCoeff, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    by_cases hlt : i.val + j.val < p ^ n
    · let k₀ : Fin (p ^ n) := ⟨i.val + j.val, hlt⟩
      rw [Finset.sum_eq_single k₀]
      · simp only [k₀, ↓reduceIte, map_mul]
        rw [pow_add]; ring
      · intro k _ hkne
        have h1 : i.val + j.val ≠ k.val := fun h => hkne (Fin.ext h.symm)
        have h2 : i.val + j.val ≠ k.val + p ^ n := by omega
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    · let k₀ : Fin (p ^ n) := ⟨i.val + j.val - p ^ n, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · have h1 : i.val + j.val ≠ k₀.val := by simp [k₀]; omega
        have h2 : i.val + j.val = k₀.val + p ^ n := by simp [k₀]; omega
        simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte, map_mul]
        have hpow : (padicRoot p n) ^ i.val * (padicRoot p n) ^ j.val =
            algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (p : ℚ_[p]) * (padicRoot p n) ^ k₀.val := by
          rw [← pow_add, h2, pow_add, padicRoot_pow_prime_pow p n]; ring
        calc (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpLayerCoord p n x i) *
              algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpLayerCoord p n y j) *
              algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (p : ℚ_[p])) * (padicRoot p n) ^ k₀.val
            = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpLayerCoord p n x i) *
              algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpLayerCoord p n y j) *
              (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (p : ℚ_[p]) * (padicRoot p n) ^ k₀.val) := by ring
          _ = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpLayerCoord p n x i) *
              algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpLayerCoord p n y j) *
              ((padicRoot p n) ^ i.val * (padicRoot p n) ^ j.val) := by rw [← hpow]
          _ = _ := by ring
      · intro k _ hkne
        have h1 : i.val + j.val ≠ k.val := by omega
        have h2 : i.val + j.val ≠ k.val + p ^ n := fun h => hkne (Fin.ext (by simp [k₀]; omega))
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ k₀) h
  have hp_pos_nn : (0 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.pos
  have hp_pos_R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hnorm_p_nn : ‖(p : ℚ_[p])‖₊ = (p : ℝ≥0)⁻¹ := by
    apply NNReal.coe_injective
    simp [coe_nnNorm, Padic.norm_p]
  have hterm_weight : ∀ (k i j : Fin (p ^ n)),
      padicTermWeight p n
        (if i.val + j.val = k.val then QpLayerCoord p n x i * QpLayerCoord p n y j
         else if i.val + j.val = k.val + p ^ n then
           QpLayerCoord p n x i * QpLayerCoord p n y j * (p : ℚ_[p])
         else 0) k.val =
      if i.val + j.val = k.val ∨ i.val + j.val = k.val + p ^ n then wx i * wy j else 0 := by
    intro k i j
    have hrpow_mul : ∀ (a b : ℝ), (p : ℝ≥0) ^ a * (p : ℝ≥0) ^ b = (p : ℝ≥0) ^ (a + b) :=
      fun a b => (NNReal.rpow_add hp_pos_nn.ne' a b).symm
    by_cases h1 : i.val + j.val = k.val
    · simp only [h1, true_or, ↓reduceIte, padicTermWeight, wx, wy, nnNorm_mul]
      calc ‖QpLayerCoord p n x i‖₊ * ‖QpLayerCoord p n y j‖₊ *
            (p : ℝ≥0) ^ (-(k.val : ℝ) / (p ^ n : ℝ))
          = ‖QpLayerCoord p n x i‖₊ * ‖QpLayerCoord p n y j‖₊ *
            ((p : ℝ≥0) ^ (-(i.val : ℝ) / (p ^ n : ℝ)) * (p : ℝ≥0) ^ (-(j.val : ℝ) / (p ^ n : ℝ))) := by
              rw [hrpow_mul]; congr 2
              have h1R : (i.val : ℝ) + (j.val : ℝ) = (k.val : ℝ) := by exact_mod_cast h1
              rw [← h1R]; ring
        _ = _ := by ring
    · by_cases h2 : i.val + j.val = k.val + p ^ n
      · simp only [h1, ↓reduceIte]
        simp only [h2, or_true, ↓reduceIte, padicTermWeight, wx, wy, nnNorm_mul, hnorm_p_nn]
        have hinv : (p : ℝ≥0)⁻¹ = (p : ℝ≥0) ^ (-1 : ℝ) := by rw [NNReal.rpow_neg_one]
        rw [hinv]
        calc ‖QpLayerCoord p n x i‖₊ * ‖QpLayerCoord p n y j‖₊ * (p : ℝ≥0) ^ (-1 : ℝ) *
              (p : ℝ≥0) ^ (-(k.val : ℝ) / (p ^ n : ℝ))
            = ‖QpLayerCoord p n x i‖₊ * ‖QpLayerCoord p n y j‖₊ *
              ((p : ℝ≥0) ^ (-(i.val : ℝ) / (p ^ n : ℝ)) * (p : ℝ≥0) ^ (-(j.val : ℝ) / (p ^ n : ℝ))) := by
                rw [mul_assoc, hrpow_mul, hrpow_mul]; congr 2
                have h2R : (i.val : ℝ) + (j.val : ℝ) = (k.val : ℝ) + (p ^ n : ℝ) := by exact_mod_cast h2
                have hpn0 : (p ^ n : ℝ) ≠ 0 := (pow_pos hp_pos_R n).ne'
                field_simp [hpn0]
                linarith
          _ = _ := by ring
      · simp only [h1, h2, or_self, ↓reduceIte, padicTermWeight_zero]
  rw [hvx_eq, hvy_eq]
  apply le_antisymm
  · unfold valKnFun
    refine Finset.sup_le fun k _ => ?_
    rw [hxy_coords k]
    have hfactor_pos : (0 : ℝ≥0) < (p : ℝ≥0) ^ (-(k.val : ℝ) / (p ^ n : ℝ)) :=
      NNReal.rpow_pos hp_pos_nn
    let B : ℝ≥0 := wx i₀ * wy j₀ / (p : ℝ≥0) ^ (-(k.val : ℝ) / (p ^ n : ℝ))
    have hbound : ‖prodCoeff k‖₊ ≤ B := by
      refine padic_sum_nnNorm_le p Finset.univ _ B fun i _ => ?_
      refine padic_sum_nnNorm_le p Finset.univ _ B fun j _ => ?_
      rw [le_div_iff₀ hfactor_pos]
      change padicTermWeight p n _ k.val ≤ wx i₀ * wy j₀
      rw [hterm_weight k i j]
      split_ifs
      · exact mul_le_mul' (hi₀_max i (Finset.mem_univ i)) (hj₀_max j (Finset.mem_univ j))
      · exact zero_le
    exact (le_div_iff₀ hfactor_pos).mp hbound
  · let k₀ : Fin (p ^ n) := ⟨(i₀.val + j₀.val) % p ^ n, Nat.mod_lt _ hd_pos⟩
    have hk₀_or : i₀.val + j₀.val = k₀.val ∨ i₀.val + j₀.val = k₀.val + p ^ n := by
      by_cases hlt : i₀.val + j₀.val < p ^ n
      · left; simp [k₀, Nat.mod_eq_of_lt hlt]
      · right
        have hmod : (i₀.val + j₀.val) % p ^ n = i₀.val + j₀.val - p ^ n := by
          calc (i₀.val + j₀.val) % p ^ n
              = ((i₀.val + j₀.val - p ^ n) + p ^ n) % p ^ n := by congr 1; omega
            _ = i₀.val + j₀.val - p ^ n := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp [k₀, hmod]; omega
    let term : Fin (p ^ n) × Fin (p ^ n) → ℚ_[p] := fun ij =>
      if ij.1.val + ij.2.val = k₀.val then QpLayerCoord p n x ij.1 * QpLayerCoord p n y ij.2
      else if ij.1.val + ij.2.val = k₀.val + p ^ n then
        QpLayerCoord p n x ij.1 * QpLayerCoord p n y ij.2 * (p : ℚ_[p])
      else 0
    have hsum_eq : prodCoeff k₀ =
        term (i₀, j₀) + ∑ ij ∈ Finset.univ.erase (i₀, j₀), term ij := by
      have h1 : prodCoeff k₀ = ∑ ij : Fin (p ^ n) × Fin (p ^ n), term ij := by
        simp [prodCoeff, term, Fintype.sum_prod_type]
      rw [h1, Finset.add_sum_erase _ _ (Finset.mem_univ (i₀, j₀))]
    have hfactor_pos : (0 : ℝ≥0) < (p : ℝ≥0) ^ (-(k₀.val : ℝ) / (p ^ n : ℝ)) :=
      NNReal.rpow_pos hp_pos_nn
    have hdom_wt : padicTermWeight p n (term (i₀, j₀)) k₀.val = wx i₀ * wy j₀ := by
      rw [hterm_weight k₀ i₀ j₀]
      simp [hk₀_or]
    have hdom_norm : ‖term (i₀, j₀)‖₊ = wx i₀ * wy j₀ / (p : ℝ≥0) ^ (-(k₀.val : ℝ) / (p ^ n : ℝ)) := by
      rw [eq_div_iff hfactor_pos.ne']
      exact hdom_wt
    have hdom_pos : 0 < ‖term (i₀, j₀)‖₊ := by
      rw [hdom_norm]
      exact div_pos (mul_pos hwx_pos hwy_pos) hfactor_pos
    have hrest_lt : ‖∑ ij ∈ Finset.univ.erase (i₀, j₀), term ij‖₊ < ‖term (i₀, j₀)‖₊ := by
      refine padic_sum_nnNorm_lt p _ _ hdom_pos fun ij hij => ?_
      have hne_ij : ij ≠ (i₀, j₀) := (Finset.mem_erase.mp hij).1
      rw [hdom_norm, lt_div_iff₀ hfactor_pos]
      change padicTermWeight p n _ k₀.val < wx i₀ * wy j₀
      rw [hterm_weight k₀ ij.1 ij.2]
      split_ifs
      · by_cases hi : ij.1 = i₀
        · have hj : ij.2 ≠ j₀ := fun h => hne_ij (Prod.ext hi h)
          rw [hi]
          exact mul_lt_mul_of_pos_left (hj₀_strict ij.2 hj) hwx_pos
        · exact lt_of_le_of_lt
            (mul_le_mul' le_rfl (hj₀_max ij.2 (Finset.mem_univ _)))
            (mul_lt_mul_of_pos_right (hi₀_strict ij.1 hi) hwy_pos)
      · exact mul_pos hwx_pos hwy_pos
    have hprod_norm : ‖prodCoeff k₀‖₊ = ‖term (i₀, j₀)‖₊ := by
      rw [hsum_eq]
      apply NNReal.coe_injective
      simp only [coe_nnNorm]
      have hne_r : ‖term (i₀, j₀)‖ ≠ ‖∑ ij ∈ Finset.univ.erase (i₀, j₀), term ij‖ := by
        rw [← coe_nnNorm, ← coe_nnNorm]
        exact_mod_cast hrest_lt.ne'
      have hle_r : ‖∑ ij ∈ Finset.univ.erase (i₀, j₀), term ij‖ ≤ ‖term (i₀, j₀)‖ := by
        rw [← coe_nnNorm, ← coe_nnNorm]
        exact_mod_cast hrest_lt.le
      rw [Padic.add_eq_max_of_ne hne_r, max_eq_left hle_r]
    have hle_sup := Finset.le_sup (f := fun k : Fin (p ^ n) =>
        padicTermWeight p n (QpLayerCoord p n (x * y) k) k.val) (Finset.mem_univ k₀)
    rw [hxy_coords k₀, padicTermWeight, hprod_norm, hdom_norm, div_mul_cancel₀ _ hfactor_pos.ne'] at hle_sup
    exact hle_sup

/-- Tower compatibility: `valKnFun p (n + 1)` restricts to `valKnFun p n` along `QpLayer p n ≤ QpLayer p (n + 1)`. -/
theorem valKnFun_mono_step (n : ℕ) (x : QpLayer p n) :
    valKnFun p (n + 1) ⟨x.1, QpLayer_mono p (Nat.le_succ n) x.2⟩ = valKnFun p n x := by
  let x' : QpLayer p (n + 1) := ⟨x.1, QpLayer_mono p (Nat.le_succ n) x.2⟩
  let c' : Fin (p ^ (n + 1)) → ℚ_[p] := fun j =>
    if h : p ∣ j.val then
      QpLayerCoord p n x ⟨j.val / p, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (pow_succ' p n))⟩
    else 0
  have hcoords : ∀ j : Fin (p ^ (n + 1)), QpLayerCoord p (n + 1) x' j = c' j := by
    apply QpLayerCoord_unique p (n + 1) x' c'
    change (x : AlgebraicClosure ℚ_[p]) = _
    rw [QpLayer_eq_sum_coords p n x]
    symm
    let emb : Fin (p ^ n) → Fin (p ^ (n + 1)) := fun i =>
      ⟨p * i.val, by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left i.isLt hp.out.pos⟩
    have hsum_zero : ∀ j : Fin (p ^ (n + 1)), ¬ (p ∣ j.val) →
        algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (c' j) * (padicRoot p (n + 1)) ^ j.val = 0 := by
      intro j hj; simp [c', hj]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun i₁ _ i₂ _ h => Fin.ext (mul_left_cancel₀ hp.out.ne_zero (congrArg Fin.val h)))]
      apply Finset.sum_congr rfl
      intro i _
      have hdvd : p ∣ (emb i).val := ⟨i.val, rfl⟩
      have hdiv : (emb i).val / p = i.val := Nat.mul_div_cancel_left i.val hp.out.pos
      simp only [c', hdvd, ↓reduceDIte]
      have hfin : (⟨(emb i).val / p,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (emb i).isLt (pow_succ' p n))⟩ : Fin (p ^ n)) = i :=
        Fin.ext hdiv
      rw [hfin]
      change algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpLayerCoord p n x i) *
          (padicRoot p (n + 1)) ^ (p * i.val) = _
      rw [pow_mul, padicRoot_succ_pow]
    · intro j _ hj_not
      apply hsum_zero j
      rintro ⟨q, hq⟩
      apply hj_not
      have hq_lt : q < p ^ n := by
        have hj := j.isLt
        rw [hq, pow_succ'] at hj
        exact lt_of_mul_lt_mul_left hj (Nat.zero_le p)
      exact Finset.mem_image.mpr ⟨⟨q, hq_lt⟩, Finset.mem_univ _, Fin.ext hq.symm⟩
  unfold valKnFun
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    rw [hcoords j]
    simp only [c']
    split_ifs with hdvd
    · let i : Fin (p ^ n) :=
        ⟨j.val / p, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (pow_succ' p n))⟩
      have hwt : padicTermWeight p (n + 1) (QpLayerCoord p n x i) j.val =
          padicTermWeight p n (QpLayerCoord p n x i) i.val := by
        unfold padicTermWeight
        congr 2
        have hj_eq : (j.val : ℝ) = (p : ℝ) * (i.val : ℝ) := by
          have : p * i.val = j.val := Nat.mul_div_cancel' hdvd
          exact_mod_cast this.symm
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
        rw [hj_eq, pow_succ']
        field_simp [hp0]
      rw [hwt]
      exact Finset.le_sup (f := fun k : Fin (p ^ n) =>
        padicTermWeight p n (QpLayerCoord p n x k) k.val) (Finset.mem_univ i)
    · simp [padicTermWeight_zero]
  · refine Finset.sup_le fun i _ => ?_
    let j : Fin (p ^ (n + 1)) :=
      ⟨p * i.val, by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left i.isLt hp.out.pos⟩
    have hdvd : p ∣ j.val := ⟨i.val, rfl⟩
    have hdiv : j.val / p = i.val := Nat.mul_div_cancel_left i.val hp.out.pos
    have hcj : QpLayerCoord p (n + 1) x' j = QpLayerCoord p n x i := by
      rw [hcoords j]
      simp only [c', hdvd, ↓reduceDIte]
      congr 1; exact Fin.ext hdiv
    have hwt : padicTermWeight p n (QpLayerCoord p n x i) i.val =
        padicTermWeight p (n + 1) (QpLayerCoord p (n + 1) x' j) j.val := by
      rw [hcj]
      unfold padicTermWeight
      congr 2
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      change -(i.val : ℝ) / (p ^ n : ℝ) = -((p * i.val : ℕ) : ℝ) / (p ^ (n + 1) : ℝ)
      rw [pow_succ']
      push_cast
      field_simp [hp0]
    rw [hwt]
    exact Finset.le_sup (f := fun k : Fin (p ^ (n + 1)) =>
      padicTermWeight p (n + 1) (QpLayerCoord p (n + 1) x' k) k.val) (Finset.mem_univ j)

theorem valKnFun_mono {m n : ℕ} (h : m ≤ n) (x : QpLayer p m) :
    valKnFun p n ⟨x.1, QpLayer_mono p h x.2⟩ = valKnFun p m x := by
  induction h with
  | refl => rfl
  | @step k hmk ih =>
    exact (valKnFun_mono_step p k ⟨x.1, QpLayer_mono p hmk x.2⟩).trans ih

/-- **The genuine mixed-characteristic perfectoid field `ℚ_p(p^{1/p^∞})` (at universe `0`):**
the directed union `⋃ n, ℚ_p(p^{1/p^n})` inside `AlgebraicClosure ℚ_[p]`. -/
def QpPerfSubfield : Subfield (AlgebraicClosure ℚ_[p]) where
  carrier := { z | ∃ n : ℕ, z ∈ QpLayer p n }
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, mul_mem (QpLayer_mono p (le_max_left m n) hm)
      (QpLayer_mono p (le_max_right m n) hn)⟩
  one_mem' := ⟨0, one_mem _⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, add_mem (QpLayer_mono p (le_max_left m n) hm)
      (QpLayer_mono p (le_max_right m n) hn)⟩
  zero_mem' := ⟨0, zero_mem _⟩
  neg_mem' := by rintro a ⟨m, hm⟩; exact ⟨m, neg_mem hm⟩
  inv_mem' := by rintro a ⟨m, hm⟩; exact ⟨m, inv_mem hm⟩

abbrev QpPerfRaw := (QpPerfSubfield p : Type)

theorem mem_QpPerfSubfield_iff (x : AlgebraicClosure ℚ_[p]) :
    x ∈ QpPerfSubfield p ↔ ∃ n : ℕ, x ∈ QpLayer p n :=
  Iff.rfl

theorem QpPerfSubfield_eq_iSup : QpPerfSubfield p = ⨆ n : ℕ, (QpLayer p n).toSubfield := by
  apply le_antisymm
  · rintro z ⟨n, hz⟩
    exact le_iSup (fun m => (QpLayer p m).toSubfield) n hz
  · exact iSup_le fun n z hz => ⟨n, hz⟩

/-- Canonical field embedding `ℚ_[p] →+* QpPerfRaw p`. -/
def qpToQpPerfRaw : ℚ_[p] →+* QpPerfRaw p where
  toFun c := ⟨algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) c,
    (mem_QpPerfSubfield_iff p _).mpr ⟨0, algebraMap_mem (QpLayer p 0) c⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

attribute [irreducible] QpPerfSubfield

/-- The exact rank-1 `p`-adic valuation `valQpRaw p : Valuation (QpPerfRaw p) ℝ≥0`, glued
unconditionally from the Eisenstein layers `valKnFun p n`. -/
def valQpRawFun (x : QpPerfRaw p) : ℝ≥0 :=
  let n := Classical.choose ((mem_QpPerfSubfield_iff p x.1).mp x.2)
  valKnFun p n ⟨x.1, Classical.choose_spec ((mem_QpPerfSubfield_iff p x.1).mp x.2)⟩

theorem valQpRawFun_eq_valKnFun (x : QpPerfRaw p) (n : ℕ) (hx : x.1 ∈ QpLayer p n) :
    valQpRawFun p x = valKnFun p n ⟨x.1, hx⟩ := by
  unfold valQpRawFun
  let m := Classical.choose ((mem_QpPerfSubfield_iff p x.1).mp x.2)
  have hm : x.1 ∈ QpLayer p m := Classical.choose_spec ((mem_QpPerfSubfield_iff p x.1).mp x.2)
  let N := max m n
  have h1 := valKnFun_mono p (le_max_left m n) ⟨x.1, hm⟩
  have h2 := valKnFun_mono p (le_max_right m n) ⟨x.1, hx⟩
  exact h1.symm.trans h2

def valQpRaw : Valuation (QpPerfRaw p) ℝ≥0 where
  toFun := valQpRawFun p
  map_zero' := by
    rw [valQpRawFun_eq_valKnFun p 0 0 (zero_mem _)]
    exact valKnFun_zero p 0
  map_one' := by
    rw [valQpRawFun_eq_valKnFun p 1 0 (one_mem _)]
    change valKnFun p 0 1 = 1
    simpa using valKnFun_algebraMap p 0 1
  map_mul' x y := by
    obtain ⟨m, hm⟩ := (mem_QpPerfSubfield_iff p x.1).mp x.2
    obtain ⟨n, hn⟩ := (mem_QpPerfSubfield_iff p y.1).mp y.2
    let N := max m n
    have hxN : x.1 ∈ QpLayer p N := QpLayer_mono p (le_max_left m n) hm
    have hyN : y.1 ∈ QpLayer p N := QpLayer_mono p (le_max_right m n) hn
    rw [valQpRawFun_eq_valKnFun p (x * y) N (mul_mem hxN hyN),
      valQpRawFun_eq_valKnFun p x N hxN, valQpRawFun_eq_valKnFun p y N hyN]
    exact valKnFun_mul p N ⟨x.1, hxN⟩ ⟨y.1, hyN⟩
  map_add_le_max' x y := by
    obtain ⟨m, hm⟩ := (mem_QpPerfSubfield_iff p x.1).mp x.2
    obtain ⟨n, hn⟩ := (mem_QpPerfSubfield_iff p y.1).mp y.2
    let N := max m n
    have hxN : x.1 ∈ QpLayer p N := QpLayer_mono p (le_max_left m n) hm
    have hyN : y.1 ∈ QpLayer p N := QpLayer_mono p (le_max_right m n) hn
    rw [valQpRawFun_eq_valKnFun p (x + y) N (add_mem hxN hyN),
      valQpRawFun_eq_valKnFun p x N hxN, valQpRawFun_eq_valKnFun p y N hyN]
    exact valKnFun_add_le p N ⟨x.1, hxN⟩ ⟨y.1, hyN⟩

theorem valQpRaw_eq_valKnFun (x : QpPerfRaw p) (n : ℕ) (hx : x.1 ∈ QpLayer p n) :
    valQpRaw p x = valKnFun p n ⟨x.1, hx⟩ :=
  valQpRawFun_eq_valKnFun p x n hx

attribute [irreducible] valQpRaw

theorem valQpRaw_p : valQpRaw p (p : QpPerfRaw p) = (p : ℝ≥0)⁻¹ := by
  have hp_mem : ((p : QpPerfRaw p) : AlgebraicClosure ℚ_[p]) =
      algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (p : ℚ_[p]) := by simp
  have hmem0 : ((p : QpPerfRaw p) : AlgebraicClosure ℚ_[p]) ∈ QpLayer p 0 := by
    rw [hp_mem]; exact algebraMap_mem (QpLayer p 0) (p : ℚ_[p])
  rw [valQpRaw_eq_valKnFun p (p : QpPerfRaw p) 0 hmem0]
  have heq : (⟨((p : QpPerfRaw p) : AlgebraicClosure ℚ_[p]), hmem0⟩ : QpLayer p 0) =
      algebraMap ℚ_[p] (QpLayer p 0) (p : ℚ_[p]) := Subtype.ext hp_mem
  rw [heq, valKnFun_algebraMap]
  apply NNReal.coe_injective
  simp [coe_nnNorm, Padic.norm_p]

theorem valQpRaw_p_pos : 0 < valQpRaw p (p : QpPerfRaw p) := by
  rw [valQpRaw_p]
  exact inv_pos.mpr (by exact_mod_cast hp.out.pos)

theorem valQpRaw_p_lt_one : valQpRaw p (p : QpPerfRaw p) < 1 := by
  rw [valQpRaw_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

/-- Every integral element `x ∈ ValRing (valQpRaw p)` lying in `QpLayer p n` has ALL coordinates
`QpLayerCoord p n x i` in `ℤ_[p]` (i.e. `‖c_i‖ ≤ 1`), AND every `i ≥ 1` term has valuation `< 1`! -/
theorem QpLayerCoord_norm_le_one_of_val_le_one (n : ℕ) (x : QpLayer p n)
    (hx : valKnFun p n x ≤ 1) (i : Fin (p ^ n)) :
    ‖QpLayerCoord p n x i‖ ≤ 1 := by
  by_cases hc : QpLayerCoord p n x i = 0
  · rw [hc, norm_zero]; exact zero_le_one
  have hwt : padicTermWeight p n (QpLayerCoord p n x i) i.val ≤ 1 :=
    le_trans (Finset.le_sup (f := fun j : Fin (p ^ n) =>
      padicTermWeight p n (QpLayerCoord p n x j) j.val) (Finset.mem_univ i)) hx
  rw [padicTermWeight_eq_rpow p n i.val hc] at hwt
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hreal : (p : ℝ) ^ (-((QpLayerCoord p n x i).valuation : ℝ) - (i.val : ℝ) / (p ^ n : ℝ)) ≤
      (p : ℝ) ^ (0 : ℝ) := by
    have h1 := NNReal.coe_le_coe.mpr hwt
    have heq : -(((QpLayerCoord p n x i).valuation : ℝ) + (i.val : ℝ) / (p ^ n : ℝ)) =
        -((QpLayerCoord p n x i).valuation : ℝ) - (i.val : ℝ) / (p ^ n : ℝ) := by ring
    simpa [NNReal.coe_rpow, heq] using h1
  have hexp : -((QpLayerCoord p n x i).valuation : ℝ) - (i.val : ℝ) / (p ^ n : ℝ) ≤ 0 :=
    (Real.strictMono_rpow_of_base_gt_one hp1).le_iff_le.mp hreal
  have hpn_pos : (0 : ℝ) < (p ^ n : ℝ) := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
    positivity
  have hi_lt1 : (i.val : ℝ) / (p ^ n : ℝ) < 1 :=
    (div_lt_one hpn_pos).mpr (by exact_mod_cast i.isLt)
  have hval_ge0 : (0 : ℤ) ≤ (QpLayerCoord p n x i).valuation := by
    have : (-1 : ℝ) < ((QpLayerCoord p n x i).valuation : ℝ) := by linarith
    have hint : (-1 : ℤ) < (QpLayerCoord p n x i).valuation := by exact_mod_cast this
    omega
  rw [Padic.norm_eq_zpow_neg_valuation hc]
  have hpow_le : (p : ℝ) ^ (-(QpLayerCoord p n x i).valuation) ≤ (p : ℝ) ^ (0 : ℤ) :=
    zpow_le_zpow_right₀ hp1.le (by omega)
  simpa using hpow_le

/-- Every integral element `x ∈ ValRing (valQpRaw p)` in `QpLayer p n` has `valKnFun p n x ≤ p⁻¹`
iff EVERY coordinate `QpLayerCoord p n x i` has `‖c_i‖ ≤ p⁻¹` (i.e. lies in `(p) ⊆ ℤ_[p]`). -/
theorem QpLayerCoord_norm_le_inv_p_iff (n : ℕ) (x : QpLayer p n) :
    valKnFun p n x ≤ (p : ℝ≥0)⁻¹ ↔ ∀ i : Fin (p ^ n), ‖QpLayerCoord p n x i‖ ≤ (p : ℝ)⁻¹ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  constructor
  · intro hx i
    by_cases hc : QpLayerCoord p n x i = 0
    · rw [hc, norm_zero]; positivity
    have hwt : padicTermWeight p n (QpLayerCoord p n x i) i.val ≤ (p : ℝ≥0)⁻¹ :=
      le_trans (Finset.le_sup (f := fun j : Fin (p ^ n) =>
        padicTermWeight p n (QpLayerCoord p n x j) j.val) (Finset.mem_univ i)) hx
    rw [padicTermWeight_eq_rpow p n i.val hc] at hwt
    have hreal : (p : ℝ) ^ (-((QpLayerCoord p n x i).valuation : ℝ) - (i.val : ℝ) / (p ^ n : ℝ)) ≤
        (p : ℝ) ^ (-1 : ℝ) := by
      have h1 := NNReal.coe_le_coe.mpr hwt
      have heq : -(((QpLayerCoord p n x i).valuation : ℝ) + (i.val : ℝ) / (p ^ n : ℝ)) =
          -((QpLayerCoord p n x i).valuation : ℝ) - (i.val : ℝ) / (p ^ n : ℝ) := by ring
      simpa [NNReal.coe_rpow, Real.rpow_neg_one, heq] using h1
    have hexp : -((QpLayerCoord p n x i).valuation : ℝ) - (i.val : ℝ) / (p ^ n : ℝ) ≤ -1 :=
      (Real.strictMono_rpow_of_base_gt_one hp1).le_iff_le.mp hreal
    have hi_lt1 : (i.val : ℝ) / (p ^ n : ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr (by exact_mod_cast i.isLt)
    have hval_ge1 : (1 : ℤ) ≤ (QpLayerCoord p n x i).valuation := by
      have : (0 : ℝ) < ((QpLayerCoord p n x i).valuation : ℝ) := by linarith
      have hint : (0 : ℤ) < (QpLayerCoord p n x i).valuation := by exact_mod_cast this
      omega
    rw [Padic.norm_eq_zpow_neg_valuation hc]
    have hpow_le : (p : ℝ) ^ (-(QpLayerCoord p n x i).valuation) ≤ (p : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ hp1.le (by omega)
    simpa using hpow_le
  · intro hall
    unfold valKnFun
    refine Finset.sup_le fun i _ => ?_
    unfold padicTermWeight
    have hi_le1 : (p : ℝ≥0) ^ (-(i.val : ℝ) / (p ^ n : ℝ)) ≤ 1 := by
      have := NNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_lt.le : (1 : ℝ≥0) ≤ p)
        (show -(i.val : ℝ) / (p ^ n : ℝ) ≤ 0 by
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity))
      simpa using this
    have hci : ‖QpLayerCoord p n x i‖₊ ≤ (p : ℝ≥0)⁻¹ := by
      exact_mod_cast hall i
    exact le_trans (mul_le_mul' hci hi_le1) (by simp)

/-- **Explicit residue-field isomorphism `ResField (valQpRaw p) ≃+* ZMod p`:**
For every `x ∈ ValRing (valQpRaw p)` in `QpLayer p n`, `x` is congruent modulo `𝔪` to its `i = 0`
coordinate `c_0 ∈ ℤ_[p]`, so `x ↦ PadicInt.toZMod c_0` descends to `ResField (valQpRaw p) ≃+* ZMod p`. -/
theorem resField_valQpRaw_equiv : Nonempty (ResField (valQpRaw p) ≃+* ZMod p) := by
  -- Every `x ∈ ValRing (valQpRaw p)` differs from some `c ∈ ℤ_[p]` by an element of `MaxIdeal`.
  have hlift : ∀ x : ValRing (valQpRaw p), ∃ c : ℤ_[p],
      valQpRaw p ((x : QpPerfRaw p) - qpToQpPerfRaw p (c : ℚ_[p])) < 1 := by
    intro x
    obtain ⟨n, hn⟩ := (mem_QpPerfSubfield_iff p x.1.1).mp x.1.2
    let xn : QpLayer p n := ⟨x.1.1, hn⟩
    have hxn_le : valKnFun p n xn ≤ 1 := by
      have hx_le : valQpRaw p x.1 ≤ 1 := x.2
      rwa [valQpRaw_eq_valKnFun p x.1 n hn] at hx_le
    let i0 : Fin (p ^ n) := ⟨0, pow_pos hp.out.pos n⟩
    let c0 : ℚ_[p] := QpLayerCoord p n xn i0
    have hc0_le : ‖c0‖ ≤ 1 := QpLayerCoord_norm_le_one_of_val_le_one p n xn hxn_le i0
    let cZ : ℤ_[p] := ⟨c0, hc0_le⟩
    refine ⟨cZ, ?_⟩
    let y : QpLayer p n := xn - algebraMap ℚ_[p] (QpLayer p n) c0
    have hy_mem : ((x : QpPerfRaw p) - qpToQpPerfRaw p (cZ : ℚ_[p])).1 ∈ QpLayer p n :=
      sub_mem hn (algebraMap_mem (QpLayer p n) c0)
    rw [valQpRaw_eq_valKnFun p _ n hy_mem]
    have hy_eq : (⟨((x : QpPerfRaw p) - qpToQpPerfRaw p (cZ : ℚ_[p])).1, hy_mem⟩ :
        QpLayer p n) = y := Subtype.ext rfl
    rw [hy_eq]
    -- Show `valKnFun p n y < 1`: coordinate `0` of `y` is `0`, and for `i ≥ 1` weight is `≤ p^(-i/p^n) < 1`!
    unfold valKnFun
    rw [Finset.sup_lt_iff (by positivity : (0 : ℝ≥0) < 1)]
    intro i _
    have hc_alg : QpLayerCoord p n (algebraMap ℚ_[p] (QpLayer p n) c0) i = if i = i0 then c0 else 0 :=
      QpLayerCoord_unique p n _ (fun j => if j = i0 then c0 else 0) (by
        rw [Finset.sum_eq_single i0]
        · simp [i0]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ i0) h) i
    have hcy : QpLayerCoord p n y i = QpLayerCoord p n xn i - (if i = i0 then c0 else 0) := by
      simp only [y, QpLayerCoord, map_sub, Finsupp.sub_apply]
      rw [← hc_alg]; rfl
    rw [hcy]
    by_cases hi : i = i0
    · subst hi; simp [c0, padicTermWeight_zero]
    · simp only [hi, ↓reduceIte, sub_zero]
      have hci_le : ‖QpLayerCoord p n xn i‖₊ ≤ 1 := by
        exact_mod_cast QpLayerCoord_norm_le_one_of_val_le_one p n xn hxn_le i
      have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))
      have hpn_pos : (0 : ℝ) < (p ^ n : ℝ) := by
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
        positivity
      have hrpow_lt : (p : ℝ≥0) ^ (-(i.val : ℝ) / (p ^ n : ℝ)) < 1 := by
        have hlt := NNReal.rpow_lt_rpow_of_exponent_lt
          (by exact_mod_cast hp.out.one_lt : (1 : ℝ≥0) < p)
          (show -(i.val : ℝ) / (p ^ n : ℝ) < 0 by
            exact div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hi_pos)) hpn_pos)
        simpa using hlt
      unfold padicTermWeight
      exact lt_of_le_of_lt (mul_le_mul' hci_le le_rfl) (by simpa using hrpow_lt)
  -- The canonical ring map `ℤ_[p] → ValRing (valQpRaw p) → ResField (valQpRaw p)` is surjective
  -- with kernel `MaxIdeal ℤ_[p] = ker PadicInt.toZMod`, inducing `ZMod p ≃+* ResField (valQpRaw p)`!
  let ιZ : ℤ_[p] →+* ValRing (valQpRaw p) :=
    { toFun := fun c => ⟨qpToQpPerfRaw p (c : ℚ_[p]), by
        have hmem0 : (qpToQpPerfRaw p (c : ℚ_[p])).1 ∈ QpLayer p 0 :=
          algebraMap_mem (QpLayer p 0) (c : ℚ_[p])
        change valQpRaw p _ ≤ 1
        rw [valQpRaw_eq_valKnFun p _ 0 hmem0]
        have heq : (⟨(qpToQpPerfRaw p (c : ℚ_[p])).1, hmem0⟩ : QpLayer p 0) =
            algebraMap ℚ_[p] (QpLayer p 0) (c : ℚ_[p]) := Subtype.ext rfl
        rw [heq, valKnFun_algebraMap]
        exact_mod_cast PadicInt.norm_le_one c⟩
      map_one' := Subtype.ext (map_one (qpToQpPerfRaw p))
      map_mul' := fun _ _ => Subtype.ext (by simp [map_mul])
      map_zero' := Subtype.ext (map_zero (qpToQpPerfRaw p))
      map_add' := fun _ _ => Subtype.ext (by simp [map_add]) }
  let φ : ℤ_[p] →+* ResField (valQpRaw p) := (resMap (valQpRaw p)).comp ιZ
  have hφ_surj : Function.Surjective φ := by
    intro r
    obtain ⟨x, rfl⟩ := resMap_surjective (valQpRaw p) r
    obtain ⟨c, hc⟩ := hlift x
    refine ⟨c, ?_⟩
    symm
    rw [← sub_eq_zero]
    change resMap (valQpRaw p) x - resMap (valQpRaw p) (ιZ c) = 0
    rw [← map_sub, resMap_eq_zero_iff]
    exact hc
  have hφ_ker : RingHom.ker φ = RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    ext c
    simp only [RingHom.mem_ker, φ, RingHom.comp_apply, resMap_eq_zero_iff,
      Ideal.mem_span_singleton]
    have hval_c : valQpRaw p (ιZ c : QpPerfRaw p) = ‖(c : ℚ_[p])‖₊ := by
      have hmem0 : (qpToQpPerfRaw p (c : ℚ_[p])).1 ∈ QpLayer p 0 :=
        algebraMap_mem (QpLayer p 0) (c : ℚ_[p])
      change valQpRaw p (qpToQpPerfRaw p (c : ℚ_[p])) = _
      rw [valQpRaw_eq_valKnFun p (qpToQpPerfRaw p (c : ℚ_[p])) 0 hmem0]
      have heq : (⟨(qpToQpPerfRaw p (c : ℚ_[p])).1, hmem0⟩ : QpLayer p 0) =
          algebraMap ℚ_[p] (QpLayer p 0) (c : ℚ_[p]) := Subtype.ext rfl
      rw [heq, valKnFun_algebraMap]
    rw [hval_c]
    constructor
    · intro hlt
      have hlt' : ‖c‖ < 1 := by exact_mod_cast hlt
      have hmem_max : c ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        rw [IsLocalRing.mem_maximalIdeal]
        intro hu
        have h1 : ‖c‖ = 1 := PadicInt.isUnit_iff.mp hu
        linarith
      rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem_max
    · rintro ⟨d, rfl⟩
      have hnorm : ‖((p : ℤ_[p]) * d : ℚ_[p])‖ = (p : ℝ)⁻¹ * ‖d‖ := by
        simp [norm_mul, Padic.norm_p]
      have hlt : ‖((p : ℤ_[p]) * d : ℚ_[p])‖ < 1 := by
        rw [hnorm]
        calc (p : ℝ)⁻¹ * ‖d‖ ≤ (p : ℝ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one d) (by positivity)
          _ = (p : ℝ)⁻¹ := mul_one _
          _ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
      exact_mod_cast hlt
  have htoZMod_surj : Function.Surjective (PadicInt.toZMod (p := p)) := by
    intro a
    refine ⟨(a.val : ℤ_[p]), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  let e1 : (ℤ_[p] ⧸ RingHom.ker φ) ≃+* ResField (valQpRaw p) :=
    RingHom.quotientKerEquivOfSurjective hφ_surj
  let e2 : (ℤ_[p] ⧸ RingHom.ker (PadicInt.toZMod (p := p))) ≃+* ZMod p :=
    RingHom.quotientKerEquivOfSurjective htoZMod_surj
  exact ⟨e1.symm.trans ((Ideal.quotEquivOfEq hφ_ker).trans e2)⟩

end MixedCharQpPerf

/-! ## Part 3: Genuine Equal-Characteristic Perfect Hull `F₀ = 𝔽_p((t))^{1/p^∞}` & `ULift` Wrappers -/

section EqualCharF0Perf

variable (p : ℕ) [hp : Fact p.Prime]

/-- Scaling homomorphism `n ↦ n / p^m : ℤ →+ ℚ` used to embed `𝔽_p((t))` as `𝔽_p((t^{1/p^m}))`
inside `HahnSeries ℚ (ZMod p)`. -/
def scaleZToQ (m : ℕ) : ℤ →+ ℚ where
  toFun n := (n : ℚ) / (p ^ m : ℚ)
  map_zero' := by simp
  map_add' a b := by push_cast; ring

theorem scaleZToQ_injective (m : ℕ) : Function.Injective (scaleZToQ p m) := by
  intro a b h
  simp only [scaleZToQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  have hpm : (p ^ m : ℚ) ≠ 0 := by
    have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
    positivity
  have hab : (a : ℚ) = (b : ℚ) := (div_left_inj₀ hpm).mp h
  exact_mod_cast hab

theorem scaleZToQ_le_iff (m : ℕ) (a b : ℤ) : scaleZToQ p m a ≤ scaleZToQ p m b ↔ a ≤ b := by
  simp only [scaleZToQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hpm : (0 : ℚ) < (p ^ m : ℚ) := by
    have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
    positivity
  rw [div_le_div_iff_of_pos_right hpm]
  exact_mod_cast Iff.rfl

/-- Strict order-embedding `ℤ ↪o ℚ` sending `n ↦ n / p^m`. -/
def scaleZToQEmb (m : ℕ) : ℤ ↪o ℚ where
  toFun := scaleZToQ p m
  inj' := scaleZToQ_injective p m
  map_rel_iff' := scaleZToQ_le_iff p m _ _

/-- Ring embedding `𝔽_p((t)) ↪ HahnSeries ℚ (ZMod p)` sending `t ↦ t^{1/p^m}`. -/
def embKm (m : ℕ) : LaurentSeries (ZMod p) →+* HahnSeries ℚ (ZMod p) :=
  HahnSeries.embDomainRingHom (scaleZToQ p m) (scaleZToQ_injective p m) (scaleZToQ_le_iff p m)

theorem embKm_apply (m : ℕ) (x : LaurentSeries (ZMod p)) :
    embKm p m x = HahnSeries.embDomain (scaleZToQEmb p m) x := rfl

theorem embKm_injective (m : ℕ) : Function.Injective (embKm p m) :=
  HahnSeries.embDomain_injective

/-- Scaling homomorphism `n ↦ (p^k : ℤ) * n : ℤ →+ ℤ`. -/
def mulPowZ (k : ℕ) : ℤ →+ ℤ where
  toFun n := (p ^ k : ℤ) * n
  map_zero' := by simp
  map_add' a b := mul_add _ a b

theorem mulPowZ_injective (k : ℕ) : Function.Injective (mulPowZ p k) := by
  intro a b h
  simp only [mulPowZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  have hpk : (p ^ k : ℤ) ≠ 0 := by
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    positivity
  exact mul_left_cancel₀ hpk h

theorem mulPowZ_le_iff (k : ℕ) (a b : ℤ) : mulPowZ p k a ≤ mulPowZ p k b ↔ a ≤ b := by
  simp only [mulPowZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hpk : (0 : ℤ) < (p ^ k : ℤ) := by
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    positivity
  exact mul_le_mul_iff_right₀ hpk

/-- Strict order-embedding `ℤ ↪o ℤ` sending `n ↦ p^k * n`. -/
def mulPowZEmb (k : ℕ) : ℤ ↪o ℤ where
  toFun := mulPowZ p k
  inj' := mulPowZ_injective p k
  map_rel_iff' := mulPowZ_le_iff p k _ _

/-- Ring endomorphism of `𝔽_p((t))` sending `t ↦ t^{p^k}`. -/
def frobShiftZ (k : ℕ) : LaurentSeries (ZMod p) →+* LaurentSeries (ZMod p) :=
  HahnSeries.embDomainRingHom (mulPowZ p k) (mulPowZ_injective p k) (mulPowZ_le_iff p k)

/-- Tower compatibility: `embKm p (m + k) (frobShiftZ p k x) = embKm p m x`. -/
theorem embKm_frobShiftZ (m k : ℕ) (x : LaurentSeries (ZMod p)) :
    embKm p (m + k) (frobShiftZ p k x) = embKm p m x := by
  ext q
  simp only [embKm_apply, frobShiftZ, HahnSeries.embDomainRingHom_apply]
  by_cases hq : ∃ n : ℤ, scaleZToQ p m n = q
  · obtain ⟨n, rfl⟩ := hq
    have h1 : scaleZToQ p (m + k) (mulPowZ p k n) = scaleZToQ p m n := by
      simp only [scaleZToQ, mulPowZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      push_cast
      rw [pow_add]
      field_simp [hp0]
    have h1' : scaleZToQEmb p (m + k) (mulPowZEmb p k n) = scaleZToQEmb p m n := h1
    change (HahnSeries.embDomain (scaleZToQEmb p (m + k))
      (HahnSeries.embDomain (mulPowZEmb p k) x)).coeff (scaleZToQEmb p m n) =
      (HahnSeries.embDomain (scaleZToQEmb p m) x).coeff (scaleZToQEmb p m n)
    rw [HahnSeries.embDomain_coeff, ← h1', HahnSeries.embDomain_coeff, HahnSeries.embDomain_coeff]
  · have hnot_m : q ∉ Set.range (scaleZToQEmb p m) := by
      rintro ⟨n, rfl⟩; exact hq ⟨n, rfl⟩
    rw [HahnSeries.embDomain_of_notMem_range hnot_m]
    by_cases hq2 : q ∈ Set.range (scaleZToQEmb p (m + k))
    · obtain ⟨j, rfl⟩ := hq2
      change (HahnSeries.embDomain (scaleZToQEmb p (m + k))
        (HahnSeries.embDomain (mulPowZEmb p k) x)).coeff (scaleZToQEmb p (m + k) j) = 0
      rw [HahnSeries.embDomain_coeff]
      apply HahnSeries.embDomain_of_notMem_range
      rintro ⟨n, hn⟩
      apply hq
      refine ⟨n, ?_⟩
      change scaleZToQ p m n = scaleZToQ p (m + k) j
      rw [← hn]
      simp only [scaleZToQ, mulPowZEmb, mulPowZ, RelEmbedding.coe_mk, Function.Embedding.coeFn_mk,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      push_cast
      rw [pow_add]
      field_simp [hp0]
    · exact HahnSeries.embDomain_of_notMem_range hq2

/-- Range monotonicity of the tower `𝔽_p((t^{1/p^m}))`. -/
theorem range_embKm_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    Set.range (embKm p m₁) ⊆ Set.range (embKm p m₂) := by
  rintro y ⟨x, rfl⟩
  refine ⟨frobShiftZ p (m₂ - m₁) x, ?_⟩
  have hstep := embKm_frobShiftZ p m₁ (m₂ - m₁) x
  rwa [Nat.add_sub_of_le h] at hstep

/-- Fermat's little theorem in `ZMod p` proved directly via `add_pow_char`. -/
theorem zmod_pow_prime (a : ZMod p) : a ^ p = a := by
  have hnat : ∀ n : ℕ, ((n : ZMod p)) ^ p = (n : ZMod p) := by
    intro n
    induction n with
    | zero => simp [hp.out.ne_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_pow_char, ih, one_pow]
  rw [← ZMod.natCast_zmod_val a]
  exact hnat a.val

/-- Frobenius identity on `PowerSeries (ZMod p)`: raising a formal power series to the `p`-th power
scales exponents by `p` (since `c^p = c` in `ZMod p`). -/
theorem powerSeries_pow_prime_coeff (f : PowerSeries (ZMod p)) (k : ℕ) :
    PowerSeries.coeff k (f ^ p) =
      if p ∣ k then PowerSeries.coeff (k / p) f else 0 := by
  have hcharPS : CharP (PowerSeries (ZMod p)) p := by
    refine ⟨fun n => ?_⟩
    rw [← CharP.cast_eq_zero_iff (ZMod p) p n]
    constructor
    · intro h
      have hc := congrArg PowerSeries.constantCoeff h
      simpa using hc
    · intro h
      have hcast : (n : PowerSeries (ZMod p)) = PowerSeries.C (n : ZMod p) := by rw [map_natCast]
      rw [hcast, h, map_zero]
  let g : PowerSeries (ZMod p) := (PowerSeries.trunc (k + 1) f : PowerSeries (ZMod p))
  have hdvd : PowerSeries.X ^ (k + 1) ∣ f - g := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub]
    change PowerSeries.coeff j f - PowerSeries.coeff j ((PowerSeries.trunc (k + 1) f : Polynomial (ZMod p)) : PowerSeries (ZMod p)) = 0
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [hj]
  obtain ⟨q, hq⟩ := hdvd
  have hf_eq : f = g + PowerSeries.X ^ (k + 1) * q := by rw [← hq]; ring
  have hfp : f ^ p = g ^ p + PowerSeries.X ^ ((k + 1) * p) * q ^ p := by
    rw [hf_eq, add_pow_char, mul_pow, ← pow_mul]
  have htail : PowerSeries.coeff k (PowerSeries.X ^ ((k + 1) * p) * q ^ p) = 0 := by
    have hd : PowerSeries.X ^ ((k + 1) * p) ∣ PowerSeries.X ^ ((k + 1) * p) * q ^ p := dvd_mul_right _ _
    have hk_lt : k < (k + 1) * p := by
      have hp1 : 1 ≤ p := hp.out.one_le
      nlinarith
    exact (PowerSeries.X_pow_dvd_iff.mp hd) k hk_lt
  rw [hfp, map_add, htail, add_zero]
  -- Compute `coeff k (g ^ p)` using finite polynomial expansion of `g = trunc (k + 1) f`.
  have hg_sum : g = ∑ i ∈ Finset.range (k + 1),
      PowerSeries.C (PowerSeries.coeff i f) * PowerSeries.X ^ i := by
    apply PowerSeries.ext
    intro j
    rw [map_sum]
    change PowerSeries.coeff j ((PowerSeries.trunc (k + 1) f : Polynomial (ZMod p)) : PowerSeries (ZMod p)) = _
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    have hterm : ∀ i : ℕ, PowerSeries.coeff j (PowerSeries.C (PowerSeries.coeff i f) * PowerSeries.X ^ i) =
        if j = i then PowerSeries.coeff i f else 0 := by
      intro i
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs <;> simp
    simp_rw [hterm]
    by_cases hj : j < k + 1
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [Ne.symm hbj]
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    · simp only [hj, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      have hne : j ≠ i := by
        have := Finset.mem_range.mp hi
        omega
      simp [hne]
  have hpow_sum : ∀ s : Finset ℕ, ∀ u : ℕ → PowerSeries (ZMod p),
      (∑ i ∈ s, u i) ^ p = ∑ i ∈ s, (u i) ^ p := by
    intro s u
    classical
    induction s using Finset.induction_on with
    | empty => simp [hp.out.ne_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
  rw [hg_sum, hpow_sum, map_sum]
  have hterm_p : ∀ i : ℕ,
      PowerSeries.coeff k ((PowerSeries.C (PowerSeries.coeff i f) * PowerSeries.X ^ i) ^ p) =
        if k = i * p then PowerSeries.coeff i f else 0 := by
    intro i
    rw [mul_pow, ← map_pow, zmod_pow_prime p, ← pow_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hterm_p]
  by_cases hpk : p ∣ k
  · simp only [hpk, ↓reduceIte]
    have hdiv_lt : k / p < k + 1 := Nat.lt_succ_of_le (Nat.div_le_self k p)
    rw [Finset.sum_eq_single (k / p)]
    · exact ite_eq_left_iff.mpr fun hne => absurd (Nat.div_mul_cancel hpk).symm hne
    · intro b _ hne
      have : k ≠ b * p := by
        intro heq
        apply hne
        rw [heq, Nat.mul_div_cancel b hp.out.pos]
      simp [this]
    · intro h; exact absurd (Finset.mem_range.mpr hdiv_lt) h
  · simp only [hpk, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro i _
    have hne : k ≠ i * p := by
      intro heq
      exact hpk ⟨i, by rw [heq, mul_comm]⟩
    simp [hne]

/-- Frobenius identity on `LaurentSeries (ZMod p)`: `x ^ p = frobShiftZ p 1 x`. -/
theorem laurent_pow_prime_eq_frobShiftZ (x : LaurentSeries (ZMod p)) :
    x ^ p = frobShiftZ p 1 x := by
  by_cases hx : x = 0
  · subst hx; simp [hp.out.ne_zero]
  -- Shift `x` by `-x.order` so it lies in `PowerSeries (ZMod p)`.
  let n : ℤ := x.order
  let y : LaurentSeries (ZMod p) := HahnSeries.single (-n) 1 * x
  have hy_neg : ∀ i : ℤ, i < 0 → y.coeff i = 0 := by
    intro i hi
    have hord_s : (HahnSeries.single (-n) (1 : ZMod p)).order = -n :=
      HahnSeries.order_single one_ne_zero
    have hy_ord : y.order = 0 := by
      have hs0 : HahnSeries.single (-n) (1 : ZMod p) ≠ 0 := by
        simp [HahnSeries.single_eq_zero_iff]
      rw [HahnSeries.order_mul hs0 hx, hord_s, neg_add_cancel]
    exact HahnSeries.coeff_eq_zero_of_lt_order (hy_ord ▸ hi)
  let f : PowerSeries (ZMod p) := PowerSeries.mk (fun k : ℕ => y.coeff (k : ℤ))
  have hy_eq : y = HahnSeries.ofPowerSeries ℤ (ZMod p) f := by
    ext i
    rw [PowerSeries.coeff_coe]
    split_ifs with hi
    · exact hy_neg i hi
    · rw [PowerSeries.coeff_mk]
      have hcast : (i.natAbs : ℤ) = i := Int.natAbs_of_nonneg (not_lt.mp hi)
      rw [hcast]
  have hx_eq : x = HahnSeries.single n 1 * HahnSeries.ofPowerSeries ℤ (ZMod p) f := by
    rw [← hy_eq, ← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    have h1 : HahnSeries.single (0 : ℤ) (1 : ZMod p) = 1 := rfl
    rw [h1, one_mul]
  have hfp_eq : (HahnSeries.ofPowerSeries ℤ (ZMod p) f) ^ p =
      frobShiftZ p 1 (HahnSeries.ofPowerSeries ℤ (ZMod p) f) := by
    rw [← map_pow]
    ext i
    rw [PowerSeries.coeff_coe]
    simp only [frobShiftZ, HahnSeries.embDomainRingHom_apply]
    by_cases hi_neg : i < 0
    · simp only [hi_neg, ↓reduceIte]
      by_cases hi_mem : i ∈ Set.range (mulPowZEmb p 1)
      · obtain ⟨j, rfl⟩ := hi_mem
        change 0 = (HahnSeries.embDomain (mulPowZEmb p 1) _).coeff (mulPowZEmb p 1 j)
        rw [HahnSeries.embDomain_coeff, PowerSeries.coeff_coe]
        have hj_neg : j < 0 := by
          have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
          have : (p : ℤ) * j < 0 := by simpa [mulPowZEmb, mulPowZ] using hi_neg
          nlinarith
        simp [hj_neg]
      · exact (HahnSeries.embDomain_of_notMem_range hi_mem).symm
    · simp only [hi_neg, ↓reduceIte]
      have hi_nn : 0 ≤ i := not_lt.mp hi_neg
      rw [powerSeries_pow_prime_coeff p f i.natAbs]
      by_cases hdvd : p ∣ i.natAbs
      · simp only [hdvd, ↓reduceIte]
        let j : ℤ := (i.natAbs / p : ℕ)
        have hij : mulPowZEmb p 1 j = i := by
          simp only [mulPowZEmb, mulPowZ, RelEmbedding.coe_mk, Function.Embedding.coeFn_mk,
            AddMonoidHom.coe_mk, ZeroHom.coe_mk, pow_one, j]
          have hmul : p * (i.natAbs / p) = i.natAbs := Nat.mul_div_cancel' hdvd
          have hmulZ : (p : ℤ) * ((i.natAbs / p : ℕ) : ℤ) = (i.natAbs : ℤ) := by exact_mod_cast hmul
          rw [hmulZ, Int.natAbs_of_nonneg hi_nn]
        rw [← hij]
        change (PowerSeries.coeff ((mulPowZEmb p 1 j).natAbs / p)) f =
          (HahnSeries.embDomain (mulPowZEmb p 1) ((HahnSeries.ofPowerSeries ℤ (ZMod p)) f)).coeff
            (mulPowZEmb p 1 j)
        rw [HahnSeries.embDomain_coeff, PowerSeries.coeff_coe]
        have hj_nn : ¬ j < 0 := not_lt.mpr (Int.natCast_nonneg _)
        simp only [hj_nn, ↓reduceIte, j, Int.natAbs_natCast]
        have hnat_eq : (mulPowZEmb p 1 (i.natAbs / p : ℕ)).natAbs / p = i.natAbs / p := by
          rw [hij]
        rw [hnat_eq]
      · simp only [hdvd, ↓reduceIte]
        have hnot : i ∉ Set.range (mulPowZEmb p 1) := by
          rintro ⟨j, rfl⟩
          apply hdvd
          have hj_nn : 0 ≤ j := by
            have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
            have : 0 ≤ (p : ℤ) * j := by simpa [mulPowZEmb, mulPowZ] using hi_nn
            nlinarith
          refine ⟨j.natAbs, ?_⟩
          have h1 : ((mulPowZEmb p 1 j) : ℤ) = (p : ℤ) * (j.natAbs : ℤ) := by
            simp only [mulPowZEmb, mulPowZ, RelEmbedding.coe_mk, Function.Embedding.coeFn_mk,
              AddMonoidHom.coe_mk, ZeroHom.coe_mk, pow_one]
            rw [Int.natAbs_of_nonneg hj_nn]
          have h2 : ((p * j.natAbs : ℕ) : ℤ) = (mulPowZEmb p 1 j).natAbs := by
            rw [Int.natAbs_of_nonneg hi_nn, h1]; push_cast; rfl
          exact_mod_cast h2.symm
        exact (HahnSeries.embDomain_of_notMem_range hnot).symm
  rw [hx_eq, mul_pow, map_mul, hfp_eq]
  congr 1
  rw [HahnSeries.single_pow, one_pow]
  simp only [frobShiftZ, HahnSeries.embDomainRingHom_apply, HahnSeries.embDomain_single]
  congr 1
  simp [mulPowZ]

/-- Exact `p`-th power tower law in `HahnSeries ℚ (ZMod p)`:
`(embKm p (m + 1) x) ^ p = embKm p m x`. -/
theorem embKm_succ_pow_prime (m : ℕ) (x : LaurentSeries (ZMod p)) :
    (embKm p (m + 1) x) ^ p = embKm p m x := by
  rw [← map_pow, laurent_pow_prime_eq_frobShiftZ, embKm_frobShiftZ]

/-- The genuine perfect hull subfield `F₀ = 𝔽_p((t))^{1/p^∞} = ⋃_m 𝔽_p((t^{1/p^m}))` inside
`HahnSeries ℚ (ZMod p)`. -/
def F0PerfSubfield : Subfield (HahnSeries ℚ (ZMod p)) where
  carrier := {y | ∃ m : ℕ, y ∈ Set.range (embKm p m)}
  zero_mem' := ⟨0, 0, map_zero _⟩
  one_mem' := ⟨0, 1, map_one _⟩
  add_mem' := by
    rintro a b ⟨m₁, ha⟩ ⟨m₂, hb⟩
    let m := max m₁ m₂
    obtain ⟨x, rfl⟩ := range_embKm_mono p (le_max_left m₁ m₂) ha
    obtain ⟨y, rfl⟩ := range_embKm_mono p (le_max_right m₁ m₂) hb
    exact ⟨m, x + y, map_add _ x y⟩
  neg_mem' := by
    rintro a ⟨m, x, rfl⟩
    exact ⟨m, -x, map_neg _ x⟩
  mul_mem' := by
    rintro a b ⟨m₁, ha⟩ ⟨m₂, hb⟩
    let m := max m₁ m₂
    obtain ⟨x, rfl⟩ := range_embKm_mono p (le_max_left m₁ m₂) ha
    obtain ⟨y, rfl⟩ := range_embKm_mono p (le_max_right m₁ m₂) hb
    exact ⟨m, x * y, map_mul _ x y⟩
  inv_mem' := by
    rintro a ⟨m, x, rfl⟩
    exact ⟨m, x⁻¹, map_inv₀ _ x⟩

/-- Raw (universe-0) equal-characteristic perfect hull `F₀ = 𝔽_p((t))^{1/p^∞}`. -/
abbrev F0PerfRaw := (F0PerfSubfield p : Type)

instance : CharP (F0PerfRaw p) p := by
  have hnat : ∀ n : ℕ, ((n : HahnSeries ℚ (ZMod p))).coeff 0 = (n : ZMod p) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => simp [Nat.cast_succ, ih]
  refine ⟨fun n => ?_⟩
  constructor
  · intro h
    have h0 : ((n : HahnSeries ℚ (ZMod p))) = 0 := congrArg Subtype.val h
    have hc : ((n : HahnSeries ℚ (ZMod p))).coeff 0 = 0 := by rw [h0]; rfl
    rw [hnat n] at hc
    exact (CharP.cast_eq_zero_iff (ZMod p) p n).mp hc
  · intro h
    apply Subtype.ext
    change (n : HahnSeries ℚ (ZMod p)) = 0
    have hz : (n : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p n).mpr h
    have hcast : (n : HahnSeries ℚ (ZMod p)) = HahnSeries.C (n : ZMod p) := by
      rw [map_natCast]
    rw [hcast, hz, map_zero]

/-- `F₀ = 𝔽_p((t))^{1/p^∞}` is unconditionally a `PerfectField`. -/
instance : PerfectField (F0PerfRaw p) := by
  have : ExpChar (F0PerfRaw p) p := ExpChar.prime hp.out
  have : PerfectRing (F0PerfRaw p) p := PerfectRing.ofSurjective (F0PerfRaw p) p (by
    intro y
    obtain ⟨m, x, hx⟩ := y.2
    refine ⟨⟨embKm p (m + 1) x, m + 1, x, rfl⟩, ?_⟩
    apply Subtype.ext
    change (embKm p (m + 1) x) ^ p = y.1
    rw [embKm_succ_pow_prime, hx])
  exact PerfectRing.toPerfectField (F0PerfRaw p) p

/-- The distinguished uniformizer `t₀ ∈ F₀ = 𝔽_p((t))^{1/p^∞}` (`t^1`). -/
def t0Raw : F0PerfRaw p :=
  ⟨HahnSeries.single (1 : ℚ) (1 : ZMod p), 0, HahnSeries.single (1 : ℤ) (1 : ZMod p), by
    simp [embKm_apply, HahnSeries.embDomain_single, scaleZToQEmb, scaleZToQ]⟩

/-- The compatible `p^n`-th root `t₀^{1/p^n} ∈ F₀`. -/
def t0Root (n : ℕ) : F0PerfRaw p :=
  ⟨HahnSeries.single ((1 : ℚ) / (p ^ n : ℚ)) (1 : ZMod p), n,
    HahnSeries.single (1 : ℤ) (1 : ZMod p), by
    simp [embKm_apply, HahnSeries.embDomain_single, scaleZToQEmb, scaleZToQ]⟩

theorem t0Root_zero : t0Root p 0 = t0Raw p := by
  apply Subtype.ext
  simp [t0Root, t0Raw]

theorem t0Root_succ_pow (n : ℕ) : (t0Root p (n + 1)) ^ p = t0Root p n := by
  apply Subtype.ext
  change (HahnSeries.single ((1 : ℚ) / (p ^ (n + 1) : ℚ)) (1 : ZMod p)) ^ p =
    HahnSeries.single ((1 : ℚ) / (p ^ n : ℚ)) (1 : ZMod p)
  rw [HahnSeries.single_pow, one_pow]
  congr 1
  simp only [nsmul_eq_mul]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [pow_succ']
  field_simp [hp0]

theorem t0Root_pow_prime_pow (n : ℕ) : (t0Root p n) ^ (p ^ n) = t0Raw p := by
  induction n with
  | zero => simp [t0Root_zero]
  | succ n ih =>
    rw [pow_succ', pow_mul, t0Root_succ_pow, ih]

/-- Underlying `ℝ≥0`-valued function for `valF0Raw`. -/
def valF0RawFun (x : F0PerfRaw p) : ℝ≥0 :=
  open scoped Classical in
  if x.1 = 0 then 0 else (p : ℝ≥0) ^ (-(x.1.order : ℝ))

theorem valF0RawFun_zero : valF0RawFun p 0 = 0 := by
  classical
  simp [valF0RawFun]

theorem valF0RawFun_of_ne_zero {x : F0PerfRaw p} (hx : x.1 ≠ 0) :
    valF0RawFun p x = (p : ℝ≥0) ^ (-(x.1.order : ℝ)) := by
  classical
  simp [valF0RawFun, hx]

/-- Rank-1 `ℝ≥0`-valuation on `F₀ = 𝔽_p((t))^{1/p^∞}`: `v(x) = p^{-ord(x)}` (with `v(0) = 0`),
normalized so `v(t₀) = p⁻¹`. -/
def valF0Raw : Valuation (F0PerfRaw p) ℝ≥0 where
  toFun := valF0RawFun p
  map_zero' := valF0RawFun_zero p
  map_one' := by
    have h1 : (1 : F0PerfRaw p).1 ≠ 0 := one_ne_zero
    have hord : (1 : HahnSeries ℚ (ZMod p)).order = 0 := by
      have : (1 : HahnSeries ℚ (ZMod p)) = HahnSeries.single (0 : ℚ) (1 : ZMod p) := rfl
      rw [this, HahnSeries.order_single one_ne_zero]
    rw [valF0RawFun_of_ne_zero p h1]
    change (p : ℝ≥0) ^ (-(((1 : HahnSeries ℚ (ZMod p)).order : ℚ) : ℝ)) = 1
    simp [hord]
  map_mul' x y := by
    by_cases hx : x.1 = 0
    · have hxy : x * y = 0 := Subtype.ext (by change x.1 * y.1 = 0; rw [hx, zero_mul])
      have hx0 : x = 0 := Subtype.ext hx
      rw [hxy, hx0, valF0RawFun_zero, zero_mul]
    · by_cases hy : y.1 = 0
      · have hxy : x * y = 0 := Subtype.ext (by change x.1 * y.1 = 0; rw [hy, mul_zero])
        have hy0 : y = 0 := Subtype.ext hy
        rw [hxy, hy0, valF0RawFun_zero, mul_zero]
      · have hxy : (x * y).1 ≠ 0 := mul_ne_zero hx hy
        rw [valF0RawFun_of_ne_zero p hx, valF0RawFun_of_ne_zero p hy, valF0RawFun_of_ne_zero p hxy]
        have hp_pos : (0 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.pos
        rw [← NNReal.rpow_add hp_pos.ne']
        congr 1
        have hord : (x.1 * y.1).order = x.1.order + y.1.order := HahnSeries.order_mul hx hy
        change -(((x.1 * y.1).order : ℚ) : ℝ) = _
        rw [hord]; push_cast; ring
  map_add_le_max' x y := by
    by_cases hxy : (x + y).1 = 0
    · have h0 : x + y = 0 := Subtype.ext hxy
      rw [h0, valF0RawFun_zero]
      exact zero_le
    · by_cases hx : x.1 = 0
      · have hx0 : x = 0 := Subtype.ext hx
        rw [hx0, zero_add, valF0RawFun_zero]
        exact le_max_right _ _
      · by_cases hy : y.1 = 0
        · have hy0 : y = 0 := Subtype.ext hy
          rw [hy0, add_zero, valF0RawFun_zero]
          exact le_max_left _ _
        · rw [valF0RawFun_of_ne_zero p hx, valF0RawFun_of_ne_zero p hy, valF0RawFun_of_ne_zero p hxy]
          have hord : min x.1.order y.1.order ≤ (x.1 + y.1).order :=
            HahnSeries.min_order_le_order_add hxy
          have hp1 : (1 : ℝ≥0) ≤ (p : ℝ≥0) := by exact_mod_cast hp.out.one_le
          rcases le_total x.1.order y.1.order with hle | hle
          · rw [min_eq_left hle] at hord
            refine le_trans ?_ (le_max_left _ _)
            exact NNReal.rpow_le_rpow_of_exponent_le hp1 (by
              change -(((x.1 + y.1).order : ℚ) : ℝ) ≤ -((x.1.order : ℚ) : ℝ)
              have : (x.1.order : ℝ) ≤ ((x.1 + y.1).order : ℝ) := by exact_mod_cast hord
              linarith)
          · rw [min_eq_right hle] at hord
            refine le_trans ?_ (le_max_right _ _)
            exact NNReal.rpow_le_rpow_of_exponent_le hp1 (by
              change -(((x.1 + y.1).order : ℚ) : ℝ) ≤ -((y.1.order : ℚ) : ℝ)
              have : (y.1.order : ℝ) ≤ ((x.1 + y.1).order : ℝ) := by exact_mod_cast hord
              linarith)

theorem valF0Raw_t0 : valF0Raw p (t0Raw p) = (p : ℝ≥0)⁻¹ := by
  have hne : (t0Raw p).1 ≠ 0 := by
    simp [t0Raw, HahnSeries.single_eq_zero_iff]
  have hord : (t0Raw p).1.order = 1 := HahnSeries.order_single one_ne_zero
  change valF0RawFun p (t0Raw p) = (p : ℝ≥0)⁻¹
  rw [valF0RawFun_of_ne_zero p hne, hord, Rat.cast_one, NNReal.rpow_neg_one]

theorem valF0Raw_t0_pos : 0 < valF0Raw p (t0Raw p) := by
  rw [valF0Raw_t0]
  have hp_pos : (0 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.pos
  positivity

theorem valF0Raw_t0_lt_one : valF0Raw p (t0Raw p) < 1 := by
  rw [valF0Raw_t0]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

theorem valF0Raw_le_one_iff (x : F0PerfRaw p) :
    valF0Raw p x ≤ 1 ↔ x.1 = 0 ∨ (0 : ℚ) ≤ x.1.order := by
  by_cases hx : x.1 = 0
  · have hx0 : x = 0 := Subtype.ext hx
    simp [hx0]
  · change valF0RawFun p x ≤ 1 ↔ _
    rw [valF0RawFun_of_ne_zero p hx]
    simp only [hx, false_or]
    have hp1 : (1 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.one_lt
    constructor
    · intro hle
      by_contra hlt
      push Not at hlt
      have hpos : (0 : ℝ) < -(x.1.order : ℝ) := by
        have : (x.1.order : ℝ) < 0 := by exact_mod_cast hlt
        linarith
      have hgt : (1 : ℝ≥0) < (p : ℝ≥0) ^ (-(x.1.order : ℝ)) := by
        simpa using NNReal.rpow_lt_rpow_of_exponent_lt hp1 hpos
      exact not_lt_of_ge hle hgt
    · intro hnn
      have hle0 : -(x.1.order : ℝ) ≤ 0 := by
        have : (0 : ℝ) ≤ (x.1.order : ℝ) := by exact_mod_cast hnn
        linarith
      simpa using NNReal.rpow_le_rpow_of_exponent_le hp1.le hle0

theorem valF0Raw_lt_one_iff (x : F0PerfRaw p) :
    valF0Raw p x < 1 ↔ x.1 = 0 ∨ (0 : ℚ) < x.1.order := by
  by_cases hx : x.1 = 0
  · have hx0 : x = 0 := Subtype.ext hx
    simp [hx0]
  · change valF0RawFun p x < 1 ↔ _
    rw [valF0RawFun_of_ne_zero p hx]
    simp only [hx, false_or]
    have hp1 : (1 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.one_lt
    constructor
    · intro hlt
      by_contra hle
      push Not at hle
      have hnn : (0 : ℝ) ≤ -(x.1.order : ℝ) := by
        have : (x.1.order : ℝ) ≤ 0 := by exact_mod_cast hle
        linarith
      have hge : (1 : ℝ≥0) ≤ (p : ℝ≥0) ^ (-(x.1.order : ℝ)) := by
        simpa using NNReal.rpow_le_rpow_of_exponent_le hp1.le hnn
      exact not_lt_of_ge hge hlt
    · intro hpos
      have hneg : -(x.1.order : ℝ) < 0 := by
        have : (0 : ℝ) < (x.1.order : ℝ) := by exact_mod_cast hpos
        linarith
      simpa using NNReal.rpow_lt_rpow_of_exponent_lt hp1 hneg

/-- Ring embedding `PowerSeries (ZMod p) →+* ValRing (valF0Raw p)` at layer `m`,
sending `X ↦ t₀^{1/p^m}`. -/
def embPowerSeriesToValRing (m : ℕ) : PowerSeries (ZMod p) →+* ValRing (valF0Raw p) where
  toFun f :=
    ⟨⟨embKm p m (HahnSeries.ofPowerSeries ℤ (ZMod p) f), m,
        HahnSeries.ofPowerSeries ℤ (ZMod p) f, rfl⟩, by
      change valF0Raw p _ ≤ 1
      rw [valF0Raw_le_one_iff]
      by_cases hf : embKm p m (HahnSeries.ofPowerSeries ℤ (ZMod p) f) = 0
      · left; exact hf
      · right
        by_contra hneg
        push Not at hneg
        have hnz : (embKm p m (HahnSeries.ofPowerSeries ℤ (ZMod p) f)).coeff
            (embKm p m (HahnSeries.ofPowerSeries ℤ (ZMod p) f)).order ≠ 0 := by
          rw [← HahnSeries.leadingCoeff_eq]
          exact HahnSeries.leadingCoeff_ne_zero.mpr hf
        apply hnz
        by_cases hmem : (embKm p m (HahnSeries.ofPowerSeries ℤ (ZMod p) f)).order ∈
            Set.range (scaleZToQEmb p m)
        · obtain ⟨j, hj⟩ := hmem
          rw [← hj, embKm_apply, HahnSeries.embDomain_coeff, PowerSeries.coeff_coe]
          have hj_neg : j < 0 := by
            have hpm : (0 : ℚ) < (p ^ m : ℚ) := by
              have : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
              positivity
            rw [← hj] at hneg
            have hq : (j : ℚ) / (p ^ m : ℚ) < 0 := hneg
            have hjQ : (j : ℚ) < 0 := by rwa [div_lt_iff₀ hpm, zero_mul] at hq
            exact_mod_cast hjQ
          simp [hj_neg]
        · exact HahnSeries.embDomain_of_notMem_range hmem⟩
  map_one' := Subtype.ext (Subtype.ext (by simp))
  map_mul' f g := Subtype.ext (Subtype.ext (by simp [map_mul]))
  map_zero' := Subtype.ext (Subtype.ext (by simp))
  map_add' f g := Subtype.ext (Subtype.ext (by simp [map_add]))

theorem embPowerSeriesToValRing_injective (m : ℕ) :
    Function.Injective (embPowerSeriesToValRing p m) := by
  intro f g h
  have h1 : embKm p m (HahnSeries.ofPowerSeries ℤ (ZMod p) f) =
      embKm p m (HahnSeries.ofPowerSeries ℤ (ZMod p) g) :=
    congrArg (fun z => z.1.1) h
  exact HahnSeries.ofPowerSeries_injective (embKm_injective p m h1)

theorem embPowerSeriesToValRing_coeff_zero (m : ℕ) (f : PowerSeries (ZMod p)) :
    (embPowerSeriesToValRing p m f).1.1.coeff 0 = PowerSeries.constantCoeff f := by
  have h0 : scaleZToQEmb p m 0 = 0 := by simp [scaleZToQEmb, scaleZToQ]
  change (HahnSeries.embDomain (scaleZToQEmb p m) (HahnSeries.ofPowerSeries ℤ (ZMod p) f)).coeff 0 = _
  rw [← h0, HahnSeries.embDomain_coeff, PowerSeries.coeff_coe]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

theorem embPowerSeriesToValRing_mem_maximalIdeal_iff (m : ℕ) (f : PowerSeries (ZMod p)) :
    embPowerSeriesToValRing p m f ∈ IsLocalRing.maximalIdeal (ValRing (valF0Raw p)) ↔
      f ∈ Ideal.span ({PowerSeries.X} : Set (PowerSeries (ZMod p))) := by
  have hmem_max : embPowerSeriesToValRing p m f ∈ IsLocalRing.maximalIdeal (ValRing (valF0Raw p)) ↔
      valF0Raw p (embPowerSeriesToValRing p m f).1 < 1 := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_valRing_iff]
    exact ⟨fun hne => lt_of_le_of_ne (embPowerSeriesToValRing p m f).2 hne, fun hlt => hlt.ne⟩
  rw [hmem_max, valF0Raw_lt_one_iff, Ideal.mem_span_singleton]
  have hX_dvd : PowerSeries.X ∣ f ↔ PowerSeries.constantCoeff f = 0 := by
    have h := PowerSeries.X_pow_dvd_iff (n := 1) (φ := f)
    rw [pow_one] at h
    rw [h]
    constructor
    · intro h1; simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h1 0 Nat.zero_lt_one
    · intro h0 j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
  rw [hX_dvd]
  constructor
  · rintro (hz | hpos)
    · rw [← embPowerSeriesToValRing_coeff_zero p m f, hz]; rfl
    · rw [← embPowerSeriesToValRing_coeff_zero p m f]
      exact HahnSeries.coeff_eq_zero_of_lt_order hpos
  · intro hc0
    by_cases hf : (embPowerSeriesToValRing p m f).1.1 = 0
    · left; exact hf
    · right
      have hge0 : (0 : ℚ) ≤ (embPowerSeriesToValRing p m f).1.1.order :=
        ((valF0Raw_le_one_iff p _).mp (embPowerSeriesToValRing p m f).2).resolve_left hf
      refine lt_of_le_of_ne hge0 ?_
      intro h0
      have hnz : (embPowerSeriesToValRing p m f).1.1.coeff
          (embPowerSeriesToValRing p m f).1.1.order ≠ 0 := by
        rw [← HahnSeries.leadingCoeff_eq]
        exact HahnSeries.leadingCoeff_ne_zero.mpr hf
      rw [← h0, embPowerSeriesToValRing_coeff_zero] at hnz
      exact hnz hc0

/-- Every element of `ValRing (valF0Raw p)` lies in the image of `embPowerSeriesToValRing p m`
for some `m : ℕ`. -/
theorem exists_embPowerSeriesToValRing (x : ValRing (valF0Raw p)) :
    ∃ m : ℕ, ∃ f : PowerSeries (ZMod p), embPowerSeriesToValRing p m f = x := by
  obtain ⟨m, y, hy⟩ := x.1.2
  have hy_neg : ∀ i : ℤ, i < 0 → y.coeff i = 0 := by
    intro i hi
    have hle : valF0Raw p x.1 ≤ 1 := x.2
    rcases (valF0Raw_le_one_iff p x.1).mp hle with hx0 | hord0
    · have hy0 : y = 0 := embKm_injective p m (by rw [hy, hx0, map_zero])
      rw [hy0]; rfl
    · have hlt : scaleZToQEmb p m i < x.1.1.order := by
        have hneg : scaleZToQEmb p m i < 0 := by
          simp only [scaleZToQEmb, scaleZToQ, RelEmbedding.coe_mk, Function.Embedding.coeFn_mk,
            AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          have hpm : (0 : ℚ) < (p ^ m : ℚ) := by
            have : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
            positivity
          exact div_neg_of_neg_of_pos (by exact_mod_cast hi) hpm
        exact lt_of_lt_of_le hneg hord0
      have hc0 := HahnSeries.coeff_eq_zero_of_lt_order hlt
      rw [← hy, embKm_apply, HahnSeries.embDomain_coeff] at hc0
      exact hc0
  let f : PowerSeries (ZMod p) := PowerSeries.mk (fun k : ℕ => y.coeff (k : ℤ))
  refine ⟨m, f, Subtype.ext (Subtype.ext ?_)⟩
  change embKm p m (HahnSeries.ofPowerSeries ℤ (ZMod p) f) = x.1.1
  rw [← hy]
  congr 1
  ext i
  rw [PowerSeries.coeff_coe]
  split_ifs with hi
  · exact (hy_neg i hi).symm
  · rw [PowerSeries.coeff_mk]
    have hcast : (i.natAbs : ℤ) = i := Int.natAbs_of_nonneg (not_lt.mp hi)
    rw [hcast]

/-- Tower monotonicity for `embPowerSeriesToValRing`: if `m₁ ≤ m₂`, then
`Set.range (embPowerSeriesToValRing p m₁) ⊆ Set.range (embPowerSeriesToValRing p m₂)`. -/
theorem range_embPowerSeriesToValRing_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    Set.range (embPowerSeriesToValRing p m₁) ⊆ Set.range (embPowerSeriesToValRing p m₂) := by
  rintro x ⟨f, rfl⟩
  let g_laur : LaurentSeries (ZMod p) := frobShiftZ p (m₂ - m₁) (HahnSeries.ofPowerSeries ℤ (ZMod p) f)
  have hg_neg : ∀ i : ℤ, i < 0 → g_laur.coeff i = 0 := by
    intro i hi
    simp only [g_laur, frobShiftZ, HahnSeries.embDomainRingHom_apply]
    by_cases hmem : i ∈ Set.range (mulPowZEmb p (m₂ - m₁))
    · obtain ⟨j, rfl⟩ := hmem
      change (HahnSeries.embDomain (mulPowZEmb p (m₂ - m₁)) _).coeff (mulPowZEmb p (m₂ - m₁) j) = 0
      rw [HahnSeries.embDomain_coeff, PowerSeries.coeff_coe]
      have hj_neg : j < 0 := by
        have hpk : (0 : ℤ) < (p ^ (m₂ - m₁) : ℤ) := by
          have : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
          positivity
        have : (p ^ (m₂ - m₁) : ℤ) * j < 0 := by simpa [mulPowZEmb, mulPowZ] using hi
        nlinarith
      simp [hj_neg]
    · exact HahnSeries.embDomain_of_notMem_range hmem
  let g : PowerSeries (ZMod p) := PowerSeries.mk (fun k : ℕ => g_laur.coeff (k : ℤ))
  refine ⟨g, Subtype.ext (Subtype.ext ?_)⟩
  change embKm p m₂ (HahnSeries.ofPowerSeries ℤ (ZMod p) g) =
    embKm p m₁ (HahnSeries.ofPowerSeries ℤ (ZMod p) f)
  have hg_eq : HahnSeries.ofPowerSeries ℤ (ZMod p) g = g_laur := by
    ext i
    rw [PowerSeries.coeff_coe]
    split_ifs with hi
    · exact (hg_neg i hi).symm
    · rw [PowerSeries.coeff_mk]
      have hcast : (i.natAbs : ℤ) = i := Int.natAbs_of_nonneg (not_lt.mp hi)
      rw [hcast]
  rw [hg_eq]
  have heq : m₁ + (m₂ - m₁) = m₂ := Nat.add_sub_of_le h
  rw [← heq]
  exact embKm_frobShiftZ p m₁ (m₂ - m₁) (HahnSeries.ofPowerSeries ℤ (ZMod p) f)

/-- Every finite family of elements in `ValRing (valF0Raw p)` lies in a single layer
`Set.range (embPowerSeriesToValRing p m)`. -/
theorem exists_common_layer_valRingF0 {ι : Type*} (s : Finset ι) (u : ι → ValRing (valF0Raw p)) :
    ∃ m : ℕ, ∀ i ∈ s, u i ∈ Set.range (embPowerSeriesToValRing p m) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    obtain ⟨m₁, hm₁⟩ := ih
    obtain ⟨m₂, f, hf⟩ := exists_embPowerSeriesToValRing p (u a)
    refine ⟨max m₁ m₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact range_embPowerSeriesToValRing_mono p (le_max_right m₁ m₂) ⟨f, hf⟩
    · exact range_embPowerSeriesToValRing_mono p (le_max_left m₁ m₂) (hm₁ i his)

/-- Unconditional `X`-adic completeness of `PowerSeries k` for any field `k`. -/
theorem powerSeries_isAdicComplete (k : Type*) [Field k] :
    IsAdicComplete (Ideal.span ({PowerSeries.X} : Set (PowerSeries k))) (PowerSeries k) := by
  let I : Ideal (PowerSeries k) := Ideal.span ({PowerSeries.X} : Set (PowerSeries k))
  have hmem_pow : ∀ (n : ℕ) (φ : PowerSeries k),
      φ ∈ I ^ n • (⊤ : Submodule (PowerSeries k) (PowerSeries k)) ↔
        ∀ j < n, PowerSeries.coeff j φ = 0 := by
    intro n φ
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      PowerSeries.X_pow_dvd_iff]
  have : IsHausdorff I (PowerSeries k) := IsHausdorff.mk fun φ hφ => by
    apply PowerSeries.ext
    intro j
    have h := SModEq.sub_mem.mp (hφ (j + 1))
    rw [sub_zero, hmem_pow] at h
    exact h j (Nat.lt_succ_self j)
  have : IsPrecomplete I (PowerSeries k) := IsPrecomplete.mk fun f hf => by
    let L : PowerSeries k := PowerSeries.mk (fun j => PowerSeries.coeff j (f (j + 1)))
    refine ⟨L, fun n => SModEq.sub_mem.mpr ((hmem_pow n (f n - L)).mpr fun j hj => ?_)⟩
    rw [map_sub, PowerSeries.coeff_mk]
    have hstep := SModEq.sub_mem.mp (hf (show j + 1 ≤ n by omega))
    rw [hmem_pow] at hstep
    have h0 := hstep j (Nat.lt_succ_self j)
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, sub_self]
  exact IsAdicComplete.mk

/-- **Unconditional Henselianity of `ValRing (valF0Raw p)`** via `X`-adic completeness of
`PowerSeries (ZMod p)` and the directed union `ValRing (valF0Raw p) = ⋃_m 𝔽_p⟦t^{1/p^m}⟧`. -/
instance henselian_valF0Raw : HenselianLocalRing (ValRing (valF0Raw p)) := by
  let I : Ideal (PowerSeries (ZMod p)) := Ideal.span ({PowerSeries.X} : Set (PowerSeries (ZMod p)))
  have : IsAdicComplete I (PowerSeries (ZMod p)) := powerSeries_isAdicComplete (ZMod p)
  have : HenselianRing (PowerSeries (ZMod p)) I := IsAdicComplete.henselianRing _ I
  refine HenselianLocalRing.mk fun P hP_monic a₀ ha₀_eval ha₀_deriv => ?_
  -- Collect `a₀` and all coefficients of `P` into a single layer `m`.
  let ι := Option (Fin (P.natDegree + 1))
  let u : ι → ValRing (valF0Raw p) := fun o =>
    match o with
    | none => a₀
    | some i => P.coeff i.val
  obtain ⟨m, hm⟩ := exists_common_layer_valRingF0 p Finset.univ u
  have hb₀_ex : ∃ b₀ : PowerSeries (ZMod p), embPowerSeriesToValRing p m b₀ = a₀ :=
    hm none (Finset.mem_univ none)
  obtain ⟨b₀, hb₀⟩ := hb₀_ex
  have hcoeff_ex : ∀ i : Fin (P.natDegree + 1),
      ∃ c : PowerSeries (ZMod p), embPowerSeriesToValRing p m c = P.coeff i.val :=
    fun i => hm (some i) (Finset.mem_univ (some i))
  choose c hc using hcoeff_ex
  let P₀ : Polynomial (PowerSeries (ZMod p)) :=
    ∑ i : Fin (P.natDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i.val
  have hP₀_map : P₀.map (embPowerSeriesToValRing p m) = P := by
    rw [Polynomial.map_sum]
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hc i]
  have hP₀_monic : P₀.Monic := by
    have hdeg_le : P₀.natDegree ≤ P.natDegree := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (c i) i.val) (Nat.lt_succ_iff.mp i.isLt)
    have hdeg_ge : P.natDegree ≤ P₀.natDegree := by
      rw [← hP₀_map]
      exact Polynomial.natDegree_map_le
    have hdeg : P₀.natDegree = P.natDegree := le_antisymm hdeg_le hdeg_ge
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply embPowerSeriesToValRing_injective p m
    rw [map_one]
    have hlc : (P₀.map (embPowerSeriesToValRing p m)).coeff P.natDegree = P.leadingCoeff := by
      rw [hP₀_map]; rfl
    rw [Polynomial.coeff_map] at hlc
    rw [hlc, hP_monic.leadingCoeff]
  have hb₀_eval : Polynomial.eval b₀ P₀ ∈ I := by
    rw [← embPowerSeriesToValRing_mem_maximalIdeal_iff p m]
    have hev : embPowerSeriesToValRing p m (Polynomial.eval b₀ P₀) = Polynomial.eval a₀ P := by
      rw [← hP₀_map, ← hb₀, Polynomial.eval_map_apply]
    rwa [hev]
  have hb₀_deriv_unit : IsUnit (Polynomial.eval b₀ (Polynomial.derivative P₀)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro h0
    have hmemI : Polynomial.eval b₀ (Polynomial.derivative P₀) ∈ I := by
      rw [Ideal.mem_span_singleton]
      have h := PowerSeries.X_pow_dvd_iff (n := 1) (φ := Polynomial.eval b₀ (Polynomial.derivative P₀))
      rw [pow_one] at h
      exact h.mpr fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0
        simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
    have hmemMax : embPowerSeriesToValRing p m (Polynomial.eval b₀ (Polynomial.derivative P₀)) ∈
        IsLocalRing.maximalIdeal (ValRing (valF0Raw p)) :=
      (embPowerSeriesToValRing_mem_maximalIdeal_iff p m _).mpr hmemI
    have hdev : embPowerSeriesToValRing p m (Polynomial.eval b₀ (Polynomial.derivative P₀)) =
        Polynomial.eval a₀ (Polynomial.derivative P) := by
      rw [← hP₀_map, ← hb₀, Polynomial.derivative_map, Polynomial.eval_map_apply]
    rw [hdev, IsLocalRing.mem_maximalIdeal] at hmemMax
    exact hmemMax ha₀_deriv
  obtain ⟨b, hb_root, hb_sub⟩ := HenselianRing.is_henselian P₀ hP₀_monic b₀ hb₀_eval
    (hb₀_deriv_unit.map (Ideal.Quotient.mk I))
  refine ⟨embPowerSeriesToValRing p m b, ?_, ?_⟩
  · rw [Polynomial.IsRoot, ← hP₀_map, Polynomial.eval_map_apply, hb_root, map_zero]
  · rw [← hb₀, ← map_sub]
    exact (embPowerSeriesToValRing_mem_maximalIdeal_iff p m (b - b₀)).mpr hb_sub

/-- Explicit residue-field isomorphism `ResField (valF0Raw p) ≃+* ZMod p` via the constant
coefficient homomorphism `x ↦ x.1.coeff 0`. -/
theorem resField_valF0Raw_equiv : Nonempty (ResField (valF0Raw p) ≃+* ZMod p) := by
  let φ : ValRing (valF0Raw p) →+* ZMod p :=
    { toFun := fun x => x.1.1.coeff 0
      map_one' := by
        have h1 : (1 : HahnSeries ℚ (ZMod p)) = HahnSeries.single (0 : ℚ) (1 : ZMod p) := rfl
        change (1 : HahnSeries ℚ (ZMod p)).coeff 0 = 1
        rw [h1, HahnSeries.coeff_single]; simp
      map_zero' := rfl
      map_add' := fun x y => rfl
      map_mul' := fun x y => by
        obtain ⟨m, hm⟩ := exists_common_layer_valRingF0 p ({0, 1} : Finset (Fin 2))
          (fun i => if i = 0 then x else y)
        obtain ⟨f, hf⟩ := hm 0 (by simp)
        obtain ⟨g, hg⟩ := hm 1 (by simp)
        simp only [↓reduceIte] at hf
        simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hg
        rw [← hf, ← hg, ← map_mul, embPowerSeriesToValRing_coeff_zero,
          embPowerSeriesToValRing_coeff_zero, embPowerSeriesToValRing_coeff_zero, map_mul] }
  have hφ_surj : Function.Surjective φ := by
    intro a
    refine ⟨embPowerSeriesToValRing p 0 (PowerSeries.C a), ?_⟩
    change (embPowerSeriesToValRing p 0 (PowerSeries.C a)).1.1.coeff 0 = a
    rw [embPowerSeriesToValRing_coeff_zero, PowerSeries.constantCoeff_C]
  have hφ_ker : RingHom.ker φ = IsLocalRing.maximalIdeal (ValRing (valF0Raw p)) := by
    ext x
    obtain ⟨m, f, rfl⟩ := exists_embPowerSeriesToValRing p x
    rw [RingHom.mem_ker, embPowerSeriesToValRing_mem_maximalIdeal_iff, Ideal.mem_span_singleton]
    change (embPowerSeriesToValRing p m f).1.1.coeff 0 = 0 ↔ PowerSeries.X ∣ f
    rw [embPowerSeriesToValRing_coeff_zero]
    have h := PowerSeries.X_pow_dvd_iff (n := 1) (φ := f)
    rw [pow_one] at h
    rw [h]
    constructor
    · intro h0 j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
    · intro h1
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h1 0 Nat.zero_lt_one
  let e1 : (ValRing (valF0Raw p) ⧸ RingHom.ker φ) ≃+* ZMod p :=
    RingHom.quotientKerEquivOfSurjective hφ_surj
  exact ⟨(Ideal.quotEquivOfEq hφ_ker.symm).trans e1⟩

end EqualCharF0Perf

/-! ### Part 3b: Universe-Polymorphic `ULift.{u}` Wrappers (`QpPerf.{u} p` and `F0Perf.{u} p`) -/

section ULiftWrappers

variable {K : Type} [Field K]

/-- Transfer a `Valuation K ℝ≥0` along `ULift.{u} K`. -/
def valULift (v : Valuation K ℝ≥0) : Valuation (ULift.{u} K) ℝ≥0 where
  toFun x := v x.down
  map_zero' := v.map_zero
  map_one' := v.map_one
  map_mul' x y := v.map_mul x.down y.down
  map_add_le_max' x y := v.map_add_le_max' x.down y.down

/-- Canonical ring equivalence `ValRing (valULift.{u} v) ≃+* ValRing v`. -/
def valRingULiftEquiv (v : Valuation K ℝ≥0) : ValRing (valULift.{u} v) ≃+* ValRing v where
  toFun x := ⟨x.1.down, x.2⟩
  invFun x := ⟨ULift.up x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Transfer `HenselianLocalRing` along any ring isomorphism `e : R ≃+* S`. -/
theorem henselianLocalRing_of_ringEquiv {R : Type*} {S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing S] [HenselianLocalRing R] (e : R ≃+* S) :
    HenselianLocalRing S := by
  refine HenselianLocalRing.mk fun P hP_monic a₀ ha₀_eval ha₀_deriv => ?_
  let P₀ : Polynomial R := P.map e.symm.toRingHom
  let b₀ : R := e.symm a₀
  have hP₀_monic : P₀.Monic := hP_monic.map e.symm.toRingHom
  have hmem_iff : ∀ r : R, r ∈ IsLocalRing.maximalIdeal R ↔ e r ∈ IsLocalRing.maximalIdeal S := by
    intro r
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal]
    constructor <;> intro h hu <;> apply h
    · simpa using hu.map e.symm.toRingHom
    · exact hu.map e.toRingHom
  have hb₀_eval : Polynomial.eval b₀ P₀ ∈ IsLocalRing.maximalIdeal R := by
    rw [hmem_iff]
    have h1 : Polynomial.eval b₀ P₀ = e.symm (Polynomial.eval a₀ P) :=
      Polynomial.eval_map_apply e.symm.toRingHom a₀
    rw [h1, RingEquiv.apply_symm_apply]
    exact ha₀_eval
  have hb₀_deriv : IsUnit (Polynomial.eval b₀ (Polynomial.derivative P₀)) := by
    have hdev : Polynomial.eval b₀ (Polynomial.derivative P₀) =
        e.symm (Polynomial.eval a₀ (Polynomial.derivative P)) := by
      simp only [P₀, b₀]
      rw [Polynomial.derivative_map]
      exact Polynomial.eval_map_apply e.symm.toRingHom a₀
    rw [hdev]
    exact ha₀_deriv.map e.symm.toRingHom
  obtain ⟨b, hb_root, hb_sub⟩ := HenselianLocalRing.is_henselian P₀ hP₀_monic b₀ hb₀_eval hb₀_deriv
  refine ⟨e b, ?_, ?_⟩
  · rw [Polynomial.IsRoot]
    apply e.symm.injective
    rw [map_zero]
    have h1 : Polynomial.eval (e.symm (e b)) P₀ = e.symm (Polynomial.eval (e b) P) :=
      Polynomial.eval_map_apply e.symm.toRingHom (e b)
    rw [RingEquiv.symm_apply_apply] at h1
    rw [← h1]
    exact hb_root
  · have hsub : e b - a₀ = e (b - b₀) := by simp [b₀, map_sub]
    rw [hsub]
    exact (hmem_iff (b - b₀)).mp hb_sub

/-- Transfer residue-field isomorphism along `valULift.{u} v`. -/
theorem resField_valULift_equiv (v : Valuation K ℝ≥0) :
    Nonempty (ResField (valULift.{u} v) ≃+* ResField v) := by
  let e : ValRing (valULift.{u} v) ≃+* ValRing v := valRingULiftEquiv.{u} v
  let φ : ValRing (valULift.{u} v) →+* ResField v :=
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ValRing v))).comp e.toRingHom
  have hφ_surj : Function.Surjective φ :=
    (Ideal.Quotient.mk_surjective).comp e.surjective
  have hφ_ker : RingHom.ker φ = IsLocalRing.maximalIdeal (ValRing (valULift.{u} v)) := by
    ext x
    rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal]
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ValRing v)) (e x) = 0 ↔ ¬ IsUnit x
    rw [Ideal.Quotient.eq_zero_iff_mem, IsLocalRing.mem_maximalIdeal]
    constructor <;> intro h hu <;> apply h
    · exact hu.map e.toRingHom
    · simpa using hu.map e.symm.toRingHom
  let e1 : (ValRing (valULift.{u} v) ⧸ RingHom.ker φ) ≃+* ResField v :=
    RingHom.quotientKerEquivOfSurjective hφ_surj
  exact ⟨(Ideal.quotEquivOfEq hφ_ker.symm).trans e1⟩

/-- Universe-polymorphic `ℚ_p(p^{1/p^∞})` (`Type u`). -/
abbrev QpPerf (p : ℕ) [Fact p.Prime] : Type u := ULift.{u} (QpPerfRaw p)

instance instCharZeroQpPerf (p : ℕ) [Fact p.Prime] : CharZero (QpPerf.{u} p) :=
  ⟨fun _ _ h => Nat.cast_injective (congrArg ULift.down h)⟩

/-- `p`-adic valuation on `QpPerf.{u} p`. -/
def valQp (p : ℕ) [Fact p.Prime] : Valuation (QpPerf.{u} p) ℝ≥0 :=
  valULift.{u} (valQpRaw p)

theorem valQp_p_pos (p : ℕ) [Fact p.Prime] : 0 < valQp.{u} p (p : QpPerf.{u} p) :=
  valQpRaw_p_pos p

theorem valQp_p_lt_one (p : ℕ) [Fact p.Prime] : valQp.{u} p (p : QpPerf.{u} p) < 1 :=
  valQpRaw_p_lt_one p

theorem resField_QpPerf_equiv (p : ℕ) [Fact p.Prime] :
    Nonempty (ResField (valQp.{u} p) ≃+* ZMod p) := by
  obtain ⟨e1⟩ := resField_valULift_equiv.{u} (valQpRaw p)
  obtain ⟨e2⟩ := resField_valQpRaw_equiv p
  exact ⟨e1.trans e2⟩

/-- Universe-polymorphic `F₀ = 𝔽_p((t))^{1/p^∞}` (`Type u`). -/
abbrev F0Perf (p : ℕ) [Fact p.Prime] : Type u := ULift.{u} (F0PerfRaw p)

instance instCharPF0Perf (p : ℕ) [Fact p.Prime] : CharP (F0Perf.{u} p) p := by
  refine ⟨fun n => ?_⟩
  rw [← CharP.cast_eq_zero_iff (F0PerfRaw p) p n]
  exact ⟨fun h => congrArg ULift.down h, fun h => ULift.ext h⟩

instance instPerfectFieldF0Perf (p : ℕ) [hp : Fact p.Prime] : PerfectField (F0Perf.{u} p) := by
  have : ExpChar (F0Perf.{u} p) p := ExpChar.prime hp.out
  have : PerfectRing (F0Perf.{u} p) p := PerfectRing.ofSurjective (F0Perf.{u} p) p (by
    intro y
    obtain ⟨m, z, hz⟩ := y.down.2
    refine ⟨ULift.up ⟨embKm p (m + 1) z, m + 1, z, rfl⟩, ULift.ext (Subtype.ext ?_)⟩
    change (embKm p (m + 1) z) ^ p = y.down.1
    rw [embKm_succ_pow_prime, hz])
  exact PerfectRing.toPerfectField (F0Perf.{u} p) p

/-- Rank-1 valuation on `F0Perf.{u} p`. -/
def valF0 (p : ℕ) [Fact p.Prime] : Valuation (F0Perf.{u} p) ℝ≥0 :=
  valULift.{u} (valF0Raw p)

/-- Distinguished uniformizer `t₀ ∈ F0Perf.{u} p`. -/
def t0Perf (p : ℕ) [Fact p.Prime] : F0Perf.{u} p :=
  ULift.up (t0Raw p)

theorem valF0_t0_pos (p : ℕ) [Fact p.Prime] : 0 < valF0.{u} p (t0Perf.{u} p) :=
  valF0Raw_t0_pos p

theorem valF0_t0_lt_one (p : ℕ) [Fact p.Prime] : valF0.{u} p (t0Perf.{u} p) < 1 :=
  valF0Raw_t0_lt_one p

instance instHenselianF0Perf (p : ℕ) [Fact p.Prime] :
    HenselianLocalRing (ValRing (valF0.{u} p)) :=
  henselianLocalRing_of_ringEquiv (valRingULiftEquiv.{u} (valF0Raw p)).symm

theorem resField_F0Perf_equiv (p : ℕ) [Fact p.Prime] :
    Nonempty (ResField (valF0.{u} p) ≃+* ZMod p) := by
  obtain ⟨e1⟩ := resField_valULift_equiv.{u} (valF0Raw p)
  obtain ⟨e2⟩ := resField_valF0Raw_equiv p
  exact ⟨e1.trans e2⟩

end ULiftWrappers

/-! ## Part 4: Fontaine's Fundamental Perfectoid Tilt Isomorphism
`𝒪_{ℚ_p(p^{1/p^∞})} / (p) ≃+* 𝒪_{F₀} / (t₀)` and `PerfLimit` Embedding -/

section FontaineTiltIsomorphism

variable (p : ℕ) [hp : Fact p.Prime]

/-- The uniformizer `p` viewed in `ValRing (valQpRaw p)`. -/
def pValRing : ValRing (valQpRaw p) :=
  ⟨(p : QpPerfRaw p), (valQpRaw_p_lt_one p).le⟩

/-- The uniformizer `t₀` viewed in `ValRing (valF0Raw p)`. -/
def t0ValRing : ValRing (valF0Raw p) :=
  ⟨t0Raw p, (valF0Raw_t0_lt_one p).le⟩

/-- The compatible `p^n`-th root `t₀^{1/p^n}` viewed in `ValRing (valF0Raw p)`. -/
def t0RootValRing (n : ℕ) : ValRing (valF0Raw p) :=
  ⟨t0Root p n, by
    change valF0Raw p (t0Root p n) ≤ 1
    rw [valF0Raw_le_one_iff]
    right
    have hord : (t0Root p n).1.order = (1 : ℚ) / (p ^ n : ℚ) :=
      HahnSeries.order_single one_ne_zero
    rw [hord]
    have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
    positivity⟩

theorem t0RootValRing_zero : t0RootValRing p 0 = t0ValRing p :=
  Subtype.ext (t0Root_zero p)

theorem t0RootValRing_succ_pow (n : ℕ) : (t0RootValRing p (n + 1)) ^ p = t0RootValRing p n :=
  Subtype.ext (t0Root_succ_pow p n)

theorem t0RootValRing_pow_prime_pow (n : ℕ) : (t0RootValRing p n) ^ (p ^ n) = t0ValRing p :=
  Subtype.ext (t0Root_pow_prime_pow p n)

theorem embPowerSeriesToValRing_X (n : ℕ) :
    embPowerSeriesToValRing p n PowerSeries.X = t0RootValRing p n := by
  apply Subtype.ext; apply Subtype.ext
  change embKm p n (HahnSeries.ofPowerSeries ℤ (ZMod p) PowerSeries.X) =
    HahnSeries.single ((1 : ℚ) / (p ^ n : ℚ)) (1 : ZMod p)
  rw [HahnSeries.ofPowerSeries_X, embKm_apply, HahnSeries.embDomain_single]
  simp [scaleZToQEmb, scaleZToQ]

/-- Canonical scalar embedding `ZMod p →+* ValRing (valF0Raw p)`. -/
def zmodToValRingF0 : ZMod p →+* ValRing (valF0Raw p) :=
  (embPowerSeriesToValRing p 0).comp PowerSeries.C

theorem embPowerSeriesToValRing_C (n : ℕ) (a : ZMod p) :
    embPowerSeriesToValRing p n (PowerSeries.C a) = zmodToValRingF0 p a := by
  apply Subtype.ext; apply Subtype.ext
  change embKm p n (HahnSeries.ofPowerSeries ℤ (ZMod p) (PowerSeries.C a)) =
    embKm p 0 (HahnSeries.ofPowerSeries ℤ (ZMod p) (PowerSeries.C a))
  have hC : HahnSeries.ofPowerSeries ℤ (ZMod p) (PowerSeries.C a) = HahnSeries.single (0 : ℤ) a := by
    ext i
    rw [PowerSeries.coeff_coe, HahnSeries.coeff_single]
    by_cases hi : i = 0
    · subst hi; simp
    · by_cases hneg : i < 0
      · simp [hi, hneg]
      · simp only [hi, hneg, ↓reduceIte]
        have hna : i.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hi
        simp [PowerSeries.coeff_C, hna]
  rw [hC, embKm_apply, embKm_apply, HahnSeries.embDomain_single, HahnSeries.embDomain_single]
  simp [scaleZToQEmb, scaleZToQ]

/-- The mixed-characteristic quotient ring `𝒪_{ℚ_p(p^{1/p^∞})} / (p)`. -/
abbrev QpModP := ValRing (valQpRaw p) ⧸ Ideal.span ({pValRing p} : Set (ValRing (valQpRaw p)))

/-- The equal-characteristic quotient ring `𝒪_{F₀} / (t₀)`. -/
abbrev F0ModT0 := ValRing (valF0Raw p) ⧸ Ideal.span ({t0ValRing p} : Set (ValRing (valF0Raw p)))

instance instCharPQpModP : CharP (QpModP p) p := by
  refine ⟨fun n => ?_⟩
  change Ideal.Quotient.mk (Ideal.span ({pValRing p} : Set (ValRing (valQpRaw p))))
      (n : ValRing (valQpRaw p)) = 0 ↔ p ∣ n
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hval_n : valQpRaw p (n : QpPerfRaw p) = ‖(n : ℚ_[p])‖₊ := by
    have hmem0 : ((n : QpPerfRaw p)).1 ∈ QpLayer p 0 := by
      have : ((n : QpPerfRaw p)).1 = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (n : ℚ_[p]) := by
        simp
      rw [this]; exact algebraMap_mem _ _
    rw [valQpRaw_eq_valKnFun p (n : QpPerfRaw p) 0 hmem0]
    have heq : (⟨((n : QpPerfRaw p)).1, hmem0⟩ : QpLayer p 0) =
        algebraMap ℚ_[p] (QpLayer p 0) (n : ℚ_[p]) := Subtype.ext (by simp)
    rw [heq, valKnFun_algebraMap]
  constructor
  · rintro ⟨y, hy⟩
    have hv : valQpRaw p (n : QpPerfRaw p) ≤ (p : ℝ≥0)⁻¹ := by
      have h1 : valQpRaw p (n : QpPerfRaw p) = valQpRaw p ((p : QpPerfRaw p) * y.1) :=
        congrArg (fun z : ValRing (valQpRaw p) => valQpRaw p z.1) hy
      rw [h1, map_mul, valQpRaw_p]
      calc (p : ℝ≥0)⁻¹ * valQpRaw p y.1 ≤ (p : ℝ≥0)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left y.2 zero_le
        _ = (p : ℝ≥0)⁻¹ := mul_one _
    rw [hval_n] at hv
    have hlt : ‖(n : ℤ_[p])‖ < 1 := by
      have h1 : ‖(n : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by exact_mod_cast hv
      exact lt_of_le_of_lt h1 (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
    have hmem : (n : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have h1 : ‖(n : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp hu
      linarith
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast] at hmem
    exact (ZMod.natCast_eq_zero_iff n p).mp hmem
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ValRing (valQpRaw p)), ?_⟩
    apply Subtype.ext
    change ((p * k : ℕ) : QpPerfRaw p) = (p : QpPerfRaw p) * (k : QpPerfRaw p)
    push_cast; rfl

instance instCharPF0ModT0 : CharP (F0ModT0 p) p := by
  refine ⟨fun n => ?_⟩
  change Ideal.Quotient.mk (Ideal.span ({t0ValRing p} : Set (ValRing (valF0Raw p))))
      (n : ValRing (valF0Raw p)) = 0 ↔ p ∣ n
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy⟩
    have hv : valF0Raw p (n : F0PerfRaw p) ≤ (p : ℝ≥0)⁻¹ := by
      have h1 : valF0Raw p (n : F0PerfRaw p) = valF0Raw p (t0Raw p * y.1) :=
        congrArg (fun z : ValRing (valF0Raw p) => valF0Raw p z.1) hy
      rw [h1, map_mul, valF0Raw_t0]
      calc (p : ℝ≥0)⁻¹ * valF0Raw p y.1 ≤ (p : ℝ≥0)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left y.2 zero_le
        _ = (p : ℝ≥0)⁻¹ := mul_one _
    have h0 : (n : F0PerfRaw p) = 0 := by
      by_contra hne
      have h1 : valF0Raw p (n : F0PerfRaw p) = 1 := by
        have hnz : ((n : F0PerfRaw p)).1 ≠ 0 := fun h => hne (Subtype.ext h)
        have hcast : ((n : F0PerfRaw p)).1 = HahnSeries.single (0 : ℚ) (n : ZMod p) := by
          have : ((n : F0PerfRaw p)).1 = HahnSeries.C (n : ZMod p) := by
            change (n : HahnSeries ℚ (ZMod p)) = _
            rw [map_natCast]
          exact this
        have hnz_z : (n : ZMod p) ≠ 0 := by
          intro hz; apply hnz; rw [hcast, hz, map_zero]
        have hord : ((n : F0PerfRaw p)).1.order = 0 := by
          rw [hcast, HahnSeries.order_single hnz_z]
        change valF0RawFun p (n : F0PerfRaw p) = 1
        rw [valF0RawFun_of_ne_zero p hnz, hord]
        simp
      rw [h1] at hv
      exact not_lt_of_ge hv (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
    exact (CharP.cast_eq_zero_iff (F0PerfRaw p) p n).mp h0
  · intro hdvd
    refine ⟨0, ?_⟩
    rw [mul_zero]
    apply Subtype.ext
    exact (CharP.cast_eq_zero_iff (F0PerfRaw p) p n).mpr hdvd

/-- Quotient map `𝒪_{F₀} →+* 𝒪_{F₀} / (t₀)`. -/
def mkF0ModT0 : ValRing (valF0Raw p) →+* F0ModT0 p :=
  Ideal.Quotient.mk (Ideal.span ({t0ValRing p} : Set (ValRing (valF0Raw p))))

/-- Scalar map `ZMod p →+* 𝒪_{F₀} / (t₀)`. -/
def zmodToF0ModT0 : ZMod p →+* F0ModT0 p :=
  (mkF0ModT0 p).comp (zmodToValRingF0 p)

theorem mkF0ModT0_t0Root_pow_eq_zero {n k : ℕ} (hk : p ^ n ≤ k) :
    (mkF0ModT0 p (t0RootValRing p n)) ^ k = 0 := by
  have hsplit : k = p ^ n + (k - p ^ n) := (Nat.add_sub_of_le hk).symm
  rw [hsplit, pow_add, ← map_pow, t0RootValRing_pow_prime_pow]
  have hz : mkF0ModT0 p (t0ValRing p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [hz, zero_mul]

/-- `QpLayerCoord` of a sum in `QpLayer p n`. -/
theorem QpLayerCoord_add (n : ℕ) (x y : QpLayer p n) (i : Fin (p ^ n)) :
    QpLayerCoord p n (x + y) i = QpLayerCoord p n x i + QpLayerCoord p n y i := by
  simp [QpLayerCoord, map_add]

/-- `QpLayerCoord` of `0` in `QpLayer p n`. -/
theorem QpLayerCoord_zero (n : ℕ) (i : Fin (p ^ n)) :
    QpLayerCoord p n 0 i = 0 := by
  simp [QpLayerCoord]

/-- `QpLayerCoord` of a product in `QpLayer p n`, isolating the carry terms multiplied by `p`. -/
theorem QpLayerCoord_mul (n : ℕ) (x y : QpLayer p n) (k : Fin (p ^ n)) :
    QpLayerCoord p n (x * y) k =
      ∑ i : Fin (p ^ n), ∑ j : Fin (p ^ n),
        if i.val + j.val = k.val then QpLayerCoord p n x i * QpLayerCoord p n y j
        else if i.val + j.val = k.val + p ^ n then
          QpLayerCoord p n x i * QpLayerCoord p n y j * (p : ℚ_[p])
        else 0 := by
  refine QpLayerCoord_unique p n (x * y)
    (fun k => ∑ i : Fin (p ^ n), ∑ j : Fin (p ^ n),
      if i.val + j.val = k.val then QpLayerCoord p n x i * QpLayerCoord p n y j
      else if i.val + j.val = k.val + p ^ n then
        QpLayerCoord p n x i * QpLayerCoord p n y j * (p : ℚ_[p])
      else 0) ?_ k
  change ((x : AlgebraicClosure ℚ_[p]) * (y : AlgebraicClosure ℚ_[p])) = _
  rw [QpLayer_eq_sum_coords p n x, QpLayer_eq_sum_coords p n y]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  symm
  simp_rw [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i.val + j.val < p ^ n
  · let k₀ : Fin (p ^ n) := ⟨i.val + j.val, hlt⟩
    rw [Finset.sum_eq_single k₀]
    · simp only [k₀, ↓reduceIte, map_mul]
      rw [pow_add]; ring
    · intro r _ hrne
      have h1 : i.val + j.val ≠ r.val := fun h => hrne (Fin.ext h.symm)
      have h2 : i.val + j.val ≠ r.val + p ^ n := by omega
      simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · let k₀ : Fin (p ^ n) := ⟨i.val + j.val - p ^ n, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · have h1 : i.val + j.val ≠ k₀.val := by simp [k₀]; omega
      have h2 : i.val + j.val = k₀.val + p ^ n := by simp [k₀]; omega
      simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte, map_mul]
      have hpow : (padicRoot p n) ^ i.val * (padicRoot p n) ^ j.val =
          algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (p : ℚ_[p]) * (padicRoot p n) ^ k₀.val := by
        rw [← pow_add, h2, pow_add, padicRoot_pow_prime_pow p n]; ring
      calc (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpLayerCoord p n x i) *
            algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpLayerCoord p n y j) *
            algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (p : ℚ_[p])) * (padicRoot p n) ^ k₀.val
          = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpLayerCoord p n x i) *
            algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpLayerCoord p n y j) *
            (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (p : ℚ_[p]) * (padicRoot p n) ^ k₀.val) := by ring
        _ = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpLayerCoord p n x i) *
            algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpLayerCoord p n y j) *
            ((padicRoot p n) ^ i.val * (padicRoot p n) ^ j.val) := by rw [← hpow]
        _ = _ := by ring
    · intro r _ hrne
      have h1 : i.val + j.val ≠ r.val := by omega
      have h2 : i.val + j.val ≠ r.val + p ^ n := fun h => hrne (Fin.ext (by simp [k₀]; omega))
      simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ k₀) h

/-- `QpLayerCoord` compatibility from layer `n` to `n + 1`. -/
theorem QpLayerCoord_step (n : ℕ) (x : QpLayer p n) (j : Fin (p ^ (n + 1))) :
    QpLayerCoord p (n + 1) ⟨x.1, QpLayer_mono p (Nat.le_succ n) x.2⟩ j =
      if p ∣ j.val then
        QpLayerCoord p n x ⟨j.val / p, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (pow_succ' p n))⟩
      else 0 := by
  let x' : QpLayer p (n + 1) := ⟨x.1, QpLayer_mono p (Nat.le_succ n) x.2⟩
  let c' : Fin (p ^ (n + 1)) → ℚ_[p] := fun j =>
    if p ∣ j.val then
      QpLayerCoord p n x ⟨j.val / p, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (pow_succ' p n))⟩
    else 0
  refine QpLayerCoord_unique p (n + 1) x' c' ?_ j
  change (x : AlgebraicClosure ℚ_[p]) = _
  rw [QpLayer_eq_sum_coords p n x]
  symm
  let emb : Fin (p ^ n) → Fin (p ^ (n + 1)) := fun i =>
    ⟨p * i.val, by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left i.isLt hp.out.pos⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image (fun i₁ _ i₂ _ h => Fin.ext (mul_left_cancel₀ hp.out.ne_zero (congrArg Fin.val h)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdvd : p ∣ (emb i).val := ⟨i.val, rfl⟩
    have hdiv : (emb i).val / p = i.val := Nat.mul_div_cancel_left i.val hp.out.pos
    simp only [c', hdvd, ↓reduceIte]
    have hfin : (⟨(emb i).val / p,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (emb i).isLt (pow_succ' p n))⟩ : Fin (p ^ n)) = i :=
      Fin.ext hdiv
    rw [hfin]
    change algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpLayerCoord p n x i) *
        (padicRoot p (n + 1)) ^ (p * i.val) = _
    rw [pow_mul, padicRoot_succ_pow]
  · intro r _ hr_not
    have hndvd : ¬ p ∣ r.val := by
      rintro ⟨q, hq⟩
      apply hr_not
      have hq_lt : q < p ^ n := by
        have hr := r.isLt
        rw [hq, pow_succ'] at hr
        exact lt_of_mul_lt_mul_left hr (Nat.zero_le p)
      exact Finset.mem_image.mpr ⟨⟨q, hq_lt⟩, Finset.mem_univ _, Fin.ext hq.symm⟩
    simp [c', hndvd]

/-- `ℤ_[p]`-coordinate of an integral element `x ∈ ValRing (valQpRaw p)` lying in layer `n`. -/
def QpValRingCoordZ (n : ℕ) (x : ValRing (valQpRaw p)) (hn : x.1.1 ∈ QpLayer p n)
    (i : Fin (p ^ n)) : ℤ_[p] :=
  ⟨QpLayerCoord p n ⟨x.1.1, hn⟩ i,
    QpLayerCoord_norm_le_one_of_val_le_one p n ⟨x.1.1, hn⟩ (by
      have hle : valQpRaw p x.1 ≤ 1 := x.2
      rwa [valQpRaw_eq_valKnFun p x.1 n hn] at hle) i⟩

/-- Layer-`n` Fontaine tilting map `𝒪_{ℚ_p(p^{1/p^∞})} ∩ K_n → 𝒪_{F₀} / (t₀)` sending
`∑ c_i π_n^i ↦ ∑ (c_i mod p) * (t₀^{1/p^n} mod t₀)^i`. -/
def tiltLayerFun (n : ℕ) (x : ValRing (valQpRaw p)) (hn : x.1.1 ∈ QpLayer p n) : F0ModT0 p :=
  ∑ i : Fin (p ^ n),
    zmodToF0ModT0 p (PadicInt.toZMod (QpValRingCoordZ p n x hn i)) *
      (mkF0ModT0 p (t0RootValRing p n)) ^ i.val

theorem tiltLayerFun_succ (n : ℕ) (x : ValRing (valQpRaw p)) (hn : x.1.1 ∈ QpLayer p n) :
    tiltLayerFun p (n + 1) x (QpLayer_mono p (Nat.le_succ n) hn) = tiltLayerFun p n x hn := by
  unfold tiltLayerFun
  let emb : Fin (p ^ n) → Fin (p ^ (n + 1)) := fun i =>
    ⟨p * i.val, by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left i.isLt hp.out.pos⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image (fun i₁ _ i₂ _ h => Fin.ext (mul_left_cancel₀ hp.out.ne_zero (congrArg Fin.val h)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdvd : p ∣ (emb i).val := ⟨i.val, rfl⟩
    have hdiv : (emb i).val / p = i.val := Nat.mul_div_cancel_left i.val hp.out.pos
    have hfin : (⟨(emb i).val / p,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (emb i).isLt (pow_succ' p n))⟩ : Fin (p ^ n)) = i :=
      Fin.ext hdiv
    have hcoordZ : QpValRingCoordZ p (n + 1) x (QpLayer_mono p (Nat.le_succ n) hn) (emb i) =
        QpValRingCoordZ p n x hn i := by
      apply Subtype.ext
      change QpLayerCoord p (n + 1) ⟨x.1.1, QpLayer_mono p (Nat.le_succ n) hn⟩ (emb i) =
        QpLayerCoord p n ⟨x.1.1, hn⟩ i
      rw [QpLayerCoord_step p n ⟨x.1.1, hn⟩ (emb i)]
      simp only [hdvd, ↓reduceIte, hfin]
    rw [hcoordZ]
    congr 1
    change (mkF0ModT0 p (t0RootValRing p (n + 1))) ^ (p * i.val) = _
    rw [pow_mul, ← map_pow, t0RootValRing_succ_pow]
  · intro j _ hj_not
    have hndvd : ¬ p ∣ j.val := by
      rintro ⟨q, hq⟩
      apply hj_not
      have hq_lt : q < p ^ n := by
        have hj := j.isLt
        rw [hq, pow_succ'] at hj
        exact lt_of_mul_lt_mul_left hj (Nat.zero_le p)
      exact Finset.mem_image.mpr ⟨⟨q, hq_lt⟩, Finset.mem_univ _, Fin.ext hq.symm⟩
    have hcoord0 : QpValRingCoordZ p (n + 1) x (QpLayer_mono p (Nat.le_succ n) hn) j = 0 := by
      apply Subtype.ext
      change QpLayerCoord p (n + 1) ⟨x.1.1, QpLayer_mono p (Nat.le_succ n) hn⟩ j = 0
      rw [QpLayerCoord_step p n ⟨x.1.1, hn⟩ j]
      simp [hndvd]
    rw [hcoord0, map_zero, map_zero, zero_mul]

theorem tiltLayerFun_mono {m n : ℕ} (h : m ≤ n) (x : ValRing (valQpRaw p))
    (hm : x.1.1 ∈ QpLayer p m) :
    tiltLayerFun p n x (QpLayer_mono p h hm) = tiltLayerFun p m x hm := by
  induction h with
  | refl => rfl
  | step hle ih => exact (tiltLayerFun_succ p _ x (QpLayer_mono p hle hm)).trans ih

theorem tiltLayerFun_eq {m n : ℕ} (x : ValRing (valQpRaw p))
    (hm : x.1.1 ∈ QpLayer p m) (hn : x.1.1 ∈ QpLayer p n) :
    tiltLayerFun p m x hm = tiltLayerFun p n x hn := by
  have h1 := tiltLayerFun_mono p (le_max_left m n) x hm
  have h2 := tiltLayerFun_mono p (le_max_right m n) x hn
  exact h1.symm.trans h2

/-- Layer-independent underlying function of the Fontaine tilt homomorphism
`𝒪_{ℚ_p(p^{1/p^∞})} → 𝒪_{F₀} / (t₀)`. -/
def tiltQuotHomFun (x : ValRing (valQpRaw p)) : F0ModT0 p :=
  let h := (mem_QpPerfSubfield_iff p x.1.1).mp x.1.2
  tiltLayerFun p (Classical.choose h) x (Classical.choose_spec h)

theorem tiltQuotHomFun_eq_tiltLayerFun (x : ValRing (valQpRaw p)) (n : ℕ)
    (hn : x.1.1 ∈ QpLayer p n) :
    tiltQuotHomFun p x = tiltLayerFun p n x hn :=
  tiltLayerFun_eq p x _ hn

theorem tiltQuotHomFun_zero : tiltQuotHomFun p 0 = 0 := by
  have h0 : ((0 : ValRing (valQpRaw p)).1.1) ∈ QpLayer p 0 := zero_mem _
  rw [tiltQuotHomFun_eq_tiltLayerFun p 0 0 h0]
  unfold tiltLayerFun
  apply Finset.sum_eq_zero
  intro i _
  have hc : QpValRingCoordZ p 0 0 h0 i = 0 := Subtype.ext (QpLayerCoord_zero p 0 i)
  rw [hc, map_zero, map_zero, zero_mul]

theorem tiltQuotHomFun_one : tiltQuotHomFun p 1 = 1 := by
  let oneV : ValRing (valQpRaw p) := 1
  have h1 : oneV.1.1 ∈ QpLayer p 0 := one_mem _
  change tiltQuotHomFun p oneV = 1
  rw [tiltQuotHomFun_eq_tiltLayerFun p oneV 0 h1]
  unfold tiltLayerFun
  let i0 : Fin (p ^ 0) := ⟨0, by simp⟩
  have hcard : (Finset.univ : Finset (Fin (p ^ 0))) = {i0} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by
      have hj := j.isLt
      simp only [pow_zero] at hj
      change j.val = 0
      omega)
  rw [hcard, Finset.sum_singleton]
  have hc : QpValRingCoordZ p 0 oneV h1 i0 = 1 := by
    apply Subtype.ext
    change QpLayerCoord p 0 1 i0 = 1
    exact QpLayerCoord_unique p 0 1 (fun _ => 1) (by
      rw [hcard, Finset.sum_singleton]
      simp [i0]) i0
  rw [hc]
  simp [i0]

theorem tiltQuotHomFun_add (x y : ValRing (valQpRaw p)) :
    tiltQuotHomFun p (x + y) = tiltQuotHomFun p x + tiltQuotHomFun p y := by
  obtain ⟨m₁, hm₁⟩ := (mem_QpPerfSubfield_iff p x.1.1).mp x.1.2
  obtain ⟨m₂, hm₂⟩ := (mem_QpPerfSubfield_iff p y.1.1).mp y.1.2
  let n := max m₁ m₂
  have hnx : x.1.1 ∈ QpLayer p n := QpLayer_mono p (le_max_left m₁ m₂) hm₁
  have hny : y.1.1 ∈ QpLayer p n := QpLayer_mono p (le_max_right m₁ m₂) hm₂
  have hnxy : (x + y).1.1 ∈ QpLayer p n := add_mem hnx hny
  rw [tiltQuotHomFun_eq_tiltLayerFun p x n hnx,
      tiltQuotHomFun_eq_tiltLayerFun p y n hny,
      tiltQuotHomFun_eq_tiltLayerFun p (x + y) n hnxy]
  unfold tiltLayerFun
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : QpValRingCoordZ p n (x + y) hnxy i =
      QpValRingCoordZ p n x hnx i + QpValRingCoordZ p n y hny i := by
    apply Subtype.ext
    exact QpLayerCoord_add p n ⟨x.1.1, hnx⟩ ⟨y.1.1, hny⟩ i
  rw [hc, map_add, map_add, add_mul]

theorem tiltQuotHomFun_mul (x y : ValRing (valQpRaw p)) :
    tiltQuotHomFun p (x * y) = tiltQuotHomFun p x * tiltQuotHomFun p y := by
  obtain ⟨m₁, hm₁⟩ := (mem_QpPerfSubfield_iff p x.1.1).mp x.1.2
  obtain ⟨m₂, hm₂⟩ := (mem_QpPerfSubfield_iff p y.1.1).mp y.1.2
  let n := max m₁ m₂
  have hnx : x.1.1 ∈ QpLayer p n := QpLayer_mono p (le_max_left m₁ m₂) hm₁
  have hny : y.1.1 ∈ QpLayer p n := QpLayer_mono p (le_max_right m₁ m₂) hm₂
  have hnxy : (x * y).1.1 ∈ QpLayer p n := mul_mem hnx hny
  rw [tiltQuotHomFun_eq_tiltLayerFun p x n hnx,
      tiltQuotHomFun_eq_tiltLayerFun p y n hny,
      tiltQuotHomFun_eq_tiltLayerFun p (x * y) n hnxy]
  unfold tiltLayerFun
  let c : Fin (p ^ n) → ℤ_[p] := QpValRingCoordZ p n x hnx
  let d : Fin (p ^ n) → ℤ_[p] := QpValRingCoordZ p n y hny
  let τ : F0ModT0 p := mkF0ModT0 p (t0RootValRing p n)
  have hp_toZMod : PadicInt.toZMod (p : ℤ_[p]) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  have hcoord_prod : ∀ k : Fin (p ^ n),
      QpValRingCoordZ p n (x * y) hnxy k =
        ∑ i : Fin (p ^ n), ∑ j : Fin (p ^ n),
          if i.val + j.val = k.val then c i * d j
          else if i.val + j.val = k.val + p ^ n then c i * d j * (p : ℤ_[p])
          else 0 := by
    intro k
    apply Subtype.ext
    let coeZ : ℤ_[p] →+* ℚ_[p] := algebraMap ℤ_[p] ℚ_[p]
    change QpLayerCoord p n (⟨x.1.1, hnx⟩ * ⟨y.1.1, hny⟩) k = coeZ _
    rw [QpLayerCoord_mul p n ⟨x.1.1, hnx⟩ ⟨y.1.1, hny⟩ k, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : i.val + j.val = k.val
    · simp only [h1, ↓reduceIte, map_mul]; rfl
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.val + j.val = k.val + p ^ n
      · simp only [h2, ↓reduceIte, map_mul, map_natCast]; rfl
      · simp only [h2, ↓reduceIte, map_zero]
  have htoZMod_prod : ∀ k : Fin (p ^ n),
      PadicInt.toZMod (QpValRingCoordZ p n (x * y) hnxy k) =
        ∑ i : Fin (p ^ n), ∑ j : Fin (p ^ n),
          if i.val + j.val = k.val then PadicInt.toZMod (c i) * PadicInt.toZMod (d j) else 0 := by
    intro k
    rw [hcoord_prod k, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : i.val + j.val = k.val
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.val + j.val = k.val + p ^ n
      · simp [h2, hp_toZMod]
      · simp [h2]
  change ∑ k : Fin (p ^ n), zmodToF0ModT0 p (PadicInt.toZMod (QpValRingCoordZ p n (x * y) hnxy k)) * τ ^ k.val =
    (∑ i : Fin (p ^ n), zmodToF0ModT0 p (PadicInt.toZMod (c i)) * τ ^ i.val) *
    (∑ j : Fin (p ^ n), zmodToF0ModT0 p (PadicInt.toZMod (d j)) * τ ^ j.val)
  have hrhs_expand :
      (∑ i : Fin (p ^ n), zmodToF0ModT0 p (PadicInt.toZMod (c i)) * τ ^ i.val) *
      (∑ j : Fin (p ^ n), zmodToF0ModT0 p (PadicInt.toZMod (d j)) * τ ^ j.val) =
      ∑ i : Fin (p ^ n), ∑ j : Fin (p ^ n),
        (zmodToF0ModT0 p (PadicInt.toZMod (c i)) * τ ^ i.val) *
        (zmodToF0ModT0 p (PadicInt.toZMod (d j)) * τ ^ j.val) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [hrhs_expand]
  simp_rw [htoZMod_prod, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i.val + j.val < p ^ n
  · let k₀ : Fin (p ^ n) := ⟨i.val + j.val, hlt⟩
    rw [Finset.sum_eq_single k₀]
    · simp only [k₀, ↓reduceIte, map_mul, pow_add]; ring
    · intro k _ hkne
      have hne : i.val + j.val ≠ k.val := fun h => hkne (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · have hge : p ^ n ≤ i.val + j.val := not_lt.mp hlt
    have htau0 : τ ^ (i.val + j.val) = 0 := mkF0ModT0_t0Root_pow_eq_zero p hge
    have hrhs0 : (zmodToF0ModT0 p (PadicInt.toZMod (c i)) * τ ^ i.val) *
        (zmodToF0ModT0 p (PadicInt.toZMod (d j)) * τ ^ j.val) = 0 := by
      calc (zmodToF0ModT0 p (PadicInt.toZMod (c i)) * τ ^ i.val) *
            (zmodToF0ModT0 p (PadicInt.toZMod (d j)) * τ ^ j.val)
          = zmodToF0ModT0 p (PadicInt.toZMod (c i)) * zmodToF0ModT0 p (PadicInt.toZMod (d j)) *
            τ ^ (i.val + j.val) := by rw [pow_add]; ring
        _ = 0 := by rw [htau0, mul_zero]
    rw [hrhs0]
    apply Finset.sum_eq_zero
    intro k _
    have hne : i.val + j.val ≠ k.val := by omega
    simp [hne]

/-- **Fontaine's Tilting Ring Homomorphism `𝒪_{ℚ_p(p^{1/p^∞})} →+* 𝒪_{F₀} / (t₀)`.** -/
def tiltQuotHom : ValRing (valQpRaw p) →+* F0ModT0 p where
  toFun := tiltQuotHomFun p
  map_zero' := tiltQuotHomFun_zero p
  map_one' := tiltQuotHomFun_one p
  map_add' := tiltQuotHomFun_add p
  map_mul' := tiltQuotHomFun_mul p

/-- Exact kernel characterization: `RingHom.ker (tiltQuotHom p) = Ideal.span {pValRing p}`. -/
theorem ker_tiltQuotHom :
    RingHom.ker (tiltQuotHom p) = Ideal.span ({pValRing p} : Set (ValRing (valQpRaw p))) := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  obtain ⟨n, hn⟩ := (mem_QpPerfSubfield_iff p x.1.1).mp x.1.2
  have hval_le_iff : pValRing p ∣ x ↔ valQpRaw p x.1 ≤ (p : ℝ≥0)⁻¹ := by
    constructor
    · rintro ⟨y, rfl⟩
      change valQpRaw p ((p : QpPerfRaw p) * y.1) ≤ (p : ℝ≥0)⁻¹
      rw [map_mul, valQpRaw_p]
      calc (p : ℝ≥0)⁻¹ * valQpRaw p y.1 ≤ (p : ℝ≥0)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left y.2 zero_le
        _ = (p : ℝ≥0)⁻¹ := mul_one _
    · intro hle
      have hp0 : (p : QpPerfRaw p) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      let y0 : QpPerfRaw p := (p : QpPerfRaw p)⁻¹ * x.1
      have hy0_le : valQpRaw p y0 ≤ 1 := by
        simp only [y0, map_mul, map_inv₀, valQpRaw_p, inv_inv]
        have hp_pos : (0 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.pos
        have := mul_le_mul_of_nonneg_left hle (le_of_lt hp_pos)
        rwa [mul_inv_cancel₀ hp_pos.ne'] at this
      refine ⟨⟨y0, hy0_le⟩, Subtype.ext ?_⟩
      change x.1 = (p : QpPerfRaw p) * ((p : QpPerfRaw p)⁻¹ * x.1)
      rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
  rw [hval_le_iff]
  have hval_eq : valQpRaw p x.1 = valKnFun p n ⟨x.1.1, hn⟩ :=
    valQpRaw_eq_valKnFun p x.1 n hn
  rw [hval_eq, QpLayerCoord_norm_le_inv_p_iff p n ⟨x.1.1, hn⟩]
  have hnorm_iff_toZMod : ∀ c : ℤ_[p], ‖(c : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ↔ PadicInt.toZMod c = 0 := by
    intro c
    constructor
    · intro hle
      have hlt : ‖c‖ < 1 := lt_of_le_of_lt hle (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
      have hmem : c ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        have h1 : ‖c‖ = 1 := PadicInt.isUnit_iff.mp hu
        linarith
      rw [← PadicInt.ker_toZMod] at hmem
      exact hmem
    · intro h0
      have hmem : c ∈ Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p]) := by
        rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
        exact h0
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hmem
      simp only [PadicInt.coe_mul, PadicInt.coe_natCast, norm_mul, Padic.norm_p]
      calc (p : ℝ)⁻¹ * ‖(d : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one d) (by positivity)
        _ = (p : ℝ)⁻¹ := mul_one _
  have hcoord_iff : (∀ i : Fin (p ^ n), ‖QpLayerCoord p n ⟨x.1.1, hn⟩ i‖ ≤ (p : ℝ)⁻¹) ↔
      ∀ i : Fin (p ^ n), PadicInt.toZMod (QpValRingCoordZ p n x hn i) = 0 := by
    refine forall_congr' fun i => hnorm_iff_toZMod (QpValRingCoordZ p n x hn i)
  rw [hcoord_iff]
  change tiltQuotHomFun p x = 0 ↔ _
  rw [tiltQuotHomFun_eq_tiltLayerFun p x n hn]
  unfold tiltLayerFun
  constructor
  · intro hsum0 i
    let S : ValRing (valF0Raw p) :=
      ∑ j : Fin (p ^ n),
        zmodToValRingF0 p (PadicInt.toZMod (QpValRingCoordZ p n x hn j)) *
          (t0RootValRing p n) ^ j.val
    have hmkS : mkF0ModT0 p S = 0 := by
      simp only [S, map_sum, map_mul, map_pow]
      exact hsum0
    have hmemS : S ∈ Ideal.span ({t0ValRing p} : Set (ValRing (valF0Raw p))) :=
      Ideal.Quotient.eq_zero_iff_mem.mp hmkS
    obtain ⟨W, hW⟩ := Ideal.mem_span_singleton.mp hmemS
    have hvalS : valF0Raw p S.1 ≤ (p : ℝ≥0)⁻¹ := by
      rw [hW]
      change valF0Raw p ((t0Raw p) * W.1) ≤ (p : ℝ≥0)⁻¹
      rw [map_mul, valF0Raw_t0]
      calc (p : ℝ≥0)⁻¹ * valF0Raw p W.1 ≤ (p : ℝ≥0)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left W.2 zero_le
        _ = (p : ℝ≥0)⁻¹ := mul_one _
    -- Every coefficient of `S` at `q < 1` must be `0`.
    have hcoeff_lt_one : ∀ q : ℚ, q < 1 → S.1.1.coeff q = 0 := by
      intro q hq
      by_cases hS0 : S.1.1 = 0
      · rw [hS0]; rfl
      · have hord_ge : (1 : ℚ) ≤ S.1.1.order := by
          change valF0RawFun p S.1 ≤ (p : ℝ≥0)⁻¹ at hvalS
          rw [valF0RawFun_of_ne_zero p hS0, ← NNReal.rpow_neg_one] at hvalS
          have hp1 : (1 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.one_lt
          by_contra hlt
          push Not at hlt
          have hexp : (-1 : ℝ) < -(S.1.1.order : ℝ) := by
            have : (S.1.1.order : ℝ) < 1 := by exact_mod_cast hlt
            linarith
          have hgt := NNReal.rpow_lt_rpow_of_exponent_lt hp1 hexp
          exact not_lt_of_ge hvalS hgt
        exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hq hord_ge)
    -- Compute `S.1.1.coeff ((i.val : ℚ) / (p ^ n : ℚ))` explicitly.
    have hqi_lt : (i.val : ℚ) / (p ^ n : ℚ) < 1 := by
      have hpn_pos : (0 : ℚ) < (p ^ n : ℚ) := by
        have : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
        positivity
      rw [div_lt_one hpn_pos]
      exact_mod_cast i.isLt
    have hterm_single : ∀ j : Fin (p ^ n),
        (zmodToValRingF0 p (PadicInt.toZMod (QpValRingCoordZ p n x hn j)) *
          (t0RootValRing p n) ^ j.val).1.1 =
        HahnSeries.single ((j.val : ℚ) / (p ^ n : ℚ))
          (PadicInt.toZMod (QpValRingCoordZ p n x hn j)) := by
      intro j
      have hz_single : (zmodToValRingF0 p (PadicInt.toZMod (QpValRingCoordZ p n x hn j))).1.1 =
          HahnSeries.single (0 : ℚ) (PadicInt.toZMod (QpValRingCoordZ p n x hn j)) := by
        have hC : HahnSeries.ofPowerSeries ℤ (ZMod p)
            (PowerSeries.C (PadicInt.toZMod (QpValRingCoordZ p n x hn j))) =
            HahnSeries.single (0 : ℤ) (PadicInt.toZMod (QpValRingCoordZ p n x hn j)) := by
          ext r
          rw [PowerSeries.coeff_coe, HahnSeries.coeff_single]
          by_cases hr : r = 0
          · subst hr; simp
          · by_cases hneg : r < 0
            · simp [hr, hneg]
            · simp only [hr, hneg, ↓reduceIte]
              have hna : r.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr
              simp [PowerSeries.coeff_C, hna]
        change embKm p 0 (HahnSeries.ofPowerSeries ℤ (ZMod p) (PowerSeries.C _)) = _
        rw [hC, embKm_apply, HahnSeries.embDomain_single]
        simp [scaleZToQEmb, scaleZToQ]
      have ht_single : ((t0RootValRing p n) ^ j.val).1.1 =
          HahnSeries.single ((j.val : ℚ) / (p ^ n : ℚ)) (1 : ZMod p) := by
        change (HahnSeries.single ((1 : ℚ) / (p ^ n : ℚ)) (1 : ZMod p)) ^ j.val = _
        rw [HahnSeries.single_pow, one_pow]
        congr 1
        simp only [nsmul_eq_mul, mul_one_div]
      change (zmodToValRingF0 p _).1.1 * ((t0RootValRing p n) ^ j.val).1.1 = _
      rw [hz_single, ht_single, HahnSeries.single_mul_single, zero_add, mul_one]
    have hS_val : S.1.1 = ∑ j : Fin (p ^ n),
        HahnSeries.single ((j.val : ℚ) / (p ^ n : ℚ))
          (PadicInt.toZMod (QpValRingCoordZ p n x hn j)) := by
      have h1 : S.1.1 = ∑ j : Fin (p ^ n),
          (zmodToValRingF0 p (PadicInt.toZMod (QpValRingCoordZ p n x hn j)) *
            (t0RootValRing p n) ^ j.val).1.1 := by
        let φ : ValRing (valF0Raw p) →+ HahnSeries ℚ (ZMod p) :=
          { toFun := fun z => z.1.1
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        exact map_sum φ _ _
      rw [h1]
      exact Finset.sum_congr rfl fun j _ => hterm_single j
    have h0 := hcoeff_lt_one ((i.val : ℚ) / (p ^ n : ℚ)) hqi_lt
    rw [hS_val, HahnSeries.coeff_sum] at h0
    rw [Finset.sum_eq_single i] at h0
    · simpa [HahnSeries.coeff_single] using h0
    · intro j _ hji
      rw [HahnSeries.coeff_single]
      have hne : (i.val : ℚ) / (p ^ n : ℚ) ≠ (j.val : ℚ) / (p ^ n : ℚ) := by
        intro heq
        apply hji
        have hpn0 : (p ^ n : ℚ) ≠ 0 := by
          have : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
          positivity
        have hnat : (i.val : ℚ) = (j.val : ℚ) := (div_left_inj₀ hpn0).mp heq
        exact Fin.ext (by exact_mod_cast hnat.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro hall
    apply Finset.sum_eq_zero
    intro i _
    rw [hall i, map_zero, zero_mul]

/-- Surjectivity of Fontaine's tilting homomorphism `𝒪_{ℚ_p(p^{1/p^∞})} →+* 𝒪_{F₀} / (t₀)`. -/
theorem surjective_tiltQuotHom : Function.Surjective (tiltQuotHom p) := by
  intro q
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨n, f, rfl⟩ := exists_embPowerSeriesToValRing p y
  -- Truncate `f` modulo `X ^ (p ^ n)`.
  let g : PowerSeries (ZMod p) := (PowerSeries.trunc (p ^ n) f : PowerSeries (ZMod p))
  have hdvd : PowerSeries.X ^ (p ^ n) ∣ f - g := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub]
    change PowerSeries.coeff j f -
      PowerSeries.coeff j ((PowerSeries.trunc (p ^ n) f : Polynomial (ZMod p)) : PowerSeries (ZMod p)) = 0
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [hj]
  obtain ⟨r, hr⟩ := hdvd
  have hf_eq : f = g + PowerSeries.X ^ (p ^ n) * r := by rw [← hr, add_sub_cancel]
  have hg_sum : g = ∑ i : Fin (p ^ n),
      PowerSeries.C (PowerSeries.coeff i.val f) * PowerSeries.X ^ i.val := by
    apply PowerSeries.ext
    intro j
    rw [map_sum]
    change PowerSeries.coeff j ((PowerSeries.trunc (p ^ n) f : Polynomial (ZMod p)) : PowerSeries (ZMod p)) = _
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    have hterm : ∀ i : Fin (p ^ n),
        PowerSeries.coeff j (PowerSeries.C (PowerSeries.coeff i.val f) * PowerSeries.X ^ i.val) =
          if j = i.val then PowerSeries.coeff i.val f else 0 := by
      intro i
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs <;> simp
    simp_rw [hterm]
    by_cases hj : j < p ^ n
    · simp only [hj, ↓reduceIte]
      let i₀ : Fin (p ^ n) := ⟨j, hj⟩
      rw [Finset.sum_eq_single i₀]
      · simp [i₀]
      · intro b _ hbi
        have hne : j ≠ b.val := fun h => hbi (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · simp only [hj, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hne : j ≠ i.val := by omega
      simp [hne]
  -- Lift each coefficient `a_i = coeff i f ∈ ZMod p` to `(a_i.val : ℤ_[p])`.
  let cZ : Fin (p ^ n) → ℤ_[p] := fun i => ((PowerSeries.coeff i.val f).val : ℤ_[p])
  let xn : QpLayer p n :=
    ∑ i : Fin (p ^ n), (cZ i : ℚ_[p]) • ((QpLayerPowerBasis p n).gen ^ i.val)
  have hxn_coords : ∀ i : Fin (p ^ n), QpLayerCoord p n xn i = (cZ i : ℚ_[p]) := by
    apply QpLayerCoord_unique p n xn (fun i => (cZ i : ℚ_[p]))
    change (QpLayer p n).val xn = _
    simp only [xn, map_sum, Algebra.smul_def, map_mul, map_pow]
    rfl
  have hxn_val : valKnFun p n xn ≤ 1 := by
    unfold valKnFun
    refine Finset.sup_le fun i _ => ?_
    rw [hxn_coords i]
    unfold padicTermWeight
    have hc_le : ‖(cZ i : ℚ_[p])‖₊ ≤ 1 := by exact_mod_cast PadicInt.norm_le_one (cZ i)
    have hpow_le : (p : ℝ≥0) ^ (-(i.val : ℝ) / (p ^ n : ℝ)) ≤ 1 := by
      have hp1 : (1 : ℝ≥0) ≤ (p : ℝ≥0) := by exact_mod_cast hp.out.one_le
      have hpn_pos : (0 : ℝ) < (p ^ n : ℝ) := by
        have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
        positivity
      have hle0 : -(i.val : ℝ) / (p ^ n : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hpn_pos.le
      simpa using NNReal.rpow_le_rpow_of_exponent_le hp1 hle0
    calc ‖(cZ i : ℚ_[p])‖₊ * (p : ℝ≥0) ^ (-(i.val : ℝ) / (p ^ n : ℝ))
        ≤ 1 * 1 := mul_le_mul' hc_le hpow_le
      _ = 1 := mul_one 1
  let xRaw : QpPerfRaw p := ⟨xn.1, (mem_QpPerfSubfield_iff p xn.1).mpr ⟨n, xn.2⟩⟩
  let x : ValRing (valQpRaw p) := ⟨xRaw, by
    change valQpRaw p xRaw ≤ 1
    rw [valQpRaw_eq_valKnFun p xRaw n xn.2]
    exact hxn_val⟩
  refine ⟨x, ?_⟩
  change tiltQuotHomFun p x = mkF0ModT0 p (embPowerSeriesToValRing p n f)
  rw [tiltQuotHomFun_eq_tiltLayerFun p x n xn.2]
  unfold tiltLayerFun
  rw [hf_eq, map_add, map_add, map_mul, map_mul, map_pow, map_pow,
    embPowerSeriesToValRing_X, mkF0ModT0_t0Root_pow_eq_zero p le_rfl, zero_mul, add_zero,
    hg_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, embPowerSeriesToValRing_C, embPowerSeriesToValRing_X]
  congr 1
  have hcz : QpValRingCoordZ p n x xn.2 i = cZ i := Subtype.ext (hxn_coords i)
  rw [hcz]
  change zmodToF0ModT0 p (PadicInt.toZMod (((PowerSeries.coeff i.val f).val : ℤ_[p]))) =
    zmodToF0ModT0 p (PowerSeries.coeff i.val f)
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- **Fontaine's Fundamental Perfectoid Tilt Isomorphism (mod `p` / `t₀`)**:
`𝒪_{ℚ_p(p^{1/p^∞})} / (p) ≃+* 𝒪_{𝔽_p((t))^{1/p^∞}} / (t₀)`. -/
def fontaine_tilt_mod_p_equiv : QpModP p ≃+* F0ModT0 p :=
  let e1 : QpModP p ≃+* (ValRing (valQpRaw p) ⧸ RingHom.ker (tiltQuotHom p)) :=
    Ideal.quotEquivOfEq (ker_tiltQuotHom p).symm
  let e2 : (ValRing (valQpRaw p) ⧸ RingHom.ker (tiltQuotHom p)) ≃+* F0ModT0 p :=
    RingHom.quotientKerEquivOfSurjective (surjective_tiltQuotHom p)
  e1.trans e2

/-- **Fontaine's Perfectoid Tilt Inverse-Limit Isomorphism**:
`varprojlim_{x ↦ x^p} (𝒪_{ℚ_p(p^{1/p^∞})} / (p)) ≃+* varprojlim_{x ↦ x^p} (𝒪_{F₀} / (t₀))`. -/
def fontaine_tilt_perfLimit_equiv :
    PerfLimit p (QpModP p) ≃+* PerfLimit p (F0ModT0 p) :=
  PerfLimit.equivOfRingEquiv (fontaine_tilt_mod_p_equiv p)

/-- Existence of `p`-th roots inside `ValRing (valF0Raw p)`. -/
theorem exists_pthRoot_valRingF0 (y : ValRing (valF0Raw p)) :
    ∃ z : ValRing (valF0Raw p), z ^ p = y := by
  obtain ⟨m, f, rfl⟩ := exists_embPowerSeriesToValRing p y
  refine ⟨embPowerSeriesToValRing p (m + 1) f, Subtype.ext (Subtype.ext ?_)⟩
  change (embKm p (m + 1) (HahnSeries.ofPowerSeries ℤ (ZMod p) f)) ^ p =
    embKm p m (HahnSeries.ofPowerSeries ℤ (ZMod p) f)
  exact embKm_succ_pow_prime p m _

/-- Canonical `p`-th root ring endomorphism `y ↦ y^{1/p}` on `ValRing (valF0Raw p)`. -/
def invFrobValRingF0 : ValRing (valF0Raw p) →+* ValRing (valF0Raw p) := by
  have : CharP (ValRing (valF0Raw p)) p := by
    refine ⟨fun n => ?_⟩
    rw [← CharP.cast_eq_zero_iff (F0PerfRaw p) p n]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hpow_inj : ∀ z₁ z₂ : ValRing (valF0Raw p), z₁ ^ p = z₂ ^ p → z₁ = z₂ := by
    intro z₁ z₂ h
    have hsub : (z₁ - z₂) ^ p = 0 := by
      rw [sub_pow_char, h, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  let g : ValRing (valF0Raw p) → ValRing (valF0Raw p) :=
    fun y => Classical.choose (exists_pthRoot_valRingF0 p y)
  have hg : ∀ y, (g y) ^ p = y := fun y => Classical.choose_spec (exists_pthRoot_valRingF0 p y)
  exact
    { toFun := g
      map_one' := hpow_inj _ _ (by rw [hg, one_pow])
      map_mul' := fun a b => hpow_inj _ _ (by rw [mul_pow, hg, hg, hg])
      map_zero' := hpow_inj _ _ (by rw [hg, zero_pow hp.out.ne_zero])
      map_add' := fun a b => hpow_inj _ _ (by rw [add_pow_char, hg, hg, hg]) }

theorem invFrobValRingF0_pow (y : ValRing (valF0Raw p)) :
    (invFrobValRingF0 p y) ^ p = y :=
  Classical.choose_spec (exists_pthRoot_valRingF0 p y)

/-- Iterated `p^n`-th root ring endomorphism `y ↦ y^{1/p^n}` on `ValRing (valF0Raw p)`. -/
def invFrobValRingF0Iter : ℕ → (ValRing (valF0Raw p) →+* ValRing (valF0Raw p))
  | 0 => RingHom.id _
  | n + 1 => (invFrobValRingF0 p).comp (invFrobValRingF0Iter n)

theorem invFrobValRingF0Iter_succ_pow (n : ℕ) (y : ValRing (valF0Raw p)) :
    (invFrobValRingF0Iter p (n + 1) y) ^ p = invFrobValRingF0Iter p n y :=
  invFrobValRingF0_pow p (invFrobValRingF0Iter p n y)

theorem invFrobValRingF0Iter_pow_prime_pow (n : ℕ) (y : ValRing (valF0Raw p)) :
    (invFrobValRingF0Iter p n y) ^ (p ^ n) = y := by
  induction n with
  | zero => simp [invFrobValRingF0Iter]
  | succ n ih =>
    rw [pow_succ', pow_mul, invFrobValRingF0Iter_succ_pow, ih]

/-- Canonical ring homomorphism `ValRing (valF0Raw p) →+* PerfLimit p (𝒪_{F₀} / (t₀))`
sending `y ↦ (n ↦ y^{1/p^n} mod t₀)`. -/
def valRing_F0_to_perfLimit :
    ValRing (valF0Raw p) →+* PerfLimit p (F0ModT0 p) where
  toFun y :=
    ⟨fun n => mkF0ModT0 p (invFrobValRingF0Iter p n y), fun n => by
      rw [← map_pow, invFrobValRingF0Iter_succ_pow]⟩
  map_one' := PerfLimit.ext fun n => by
    change mkF0ModT0 p (invFrobValRingF0Iter p n 1) = 1
    simp
  map_mul' a b := PerfLimit.ext fun n => by
    change mkF0ModT0 p (invFrobValRingF0Iter p n (a * b)) =
      mkF0ModT0 p (invFrobValRingF0Iter p n a) * mkF0ModT0 p (invFrobValRingF0Iter p n b)
    simp [map_mul]
  map_zero' := PerfLimit.ext fun n => by
    change mkF0ModT0 p (invFrobValRingF0Iter p n 0) = 0
    simp
  map_add' a b := PerfLimit.ext fun n => by
    change mkF0ModT0 p (invFrobValRingF0Iter p n (a + b)) =
      mkF0ModT0 p (invFrobValRingF0Iter p n a) + mkF0ModT0 p (invFrobValRingF0Iter p n b)
    simp [map_add]

/-- **Injectivity of `𝒪_{F₀} ↪ varprojlim_{x ↦ x^p} (𝒪_{F₀} / (t₀))`**, showing `𝒪_{F₀}` embeds
faithfully into Fontaine's tilt of `ℚ_p(p^{1/p^∞})`. -/
theorem valRing_F0_to_perfLimit_injective :
    Function.Injective (valRing_F0_to_perfLimit p) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  by_contra hy0
  have hy1 : y.1.1 ≠ 0 := fun h => hy0 (Subtype.ext (Subtype.ext h))
  have hall_le : ∀ n : ℕ, valF0Raw p y.1 ≤ ((p : ℝ≥0)⁻¹) ^ (p ^ n) := by
    intro n
    have h0 : mkF0ModT0 p (invFrobValRingF0Iter p n y) = 0 :=
      congrArg (fun z : PerfLimit p (F0ModT0 p) => z.seq n) hy
    have hmem : invFrobValRingF0Iter p n y ∈
        Ideal.span ({t0ValRing p} : Set (ValRing (valF0Raw p))) :=
      Ideal.Quotient.eq_zero_iff_mem.mp h0
    obtain ⟨W, hW⟩ := Ideal.mem_span_singleton.mp hmem
    have hval_n : valF0Raw p (invFrobValRingF0Iter p n y).1 ≤ (p : ℝ≥0)⁻¹ := by
      rw [hW]
      change valF0Raw p ((t0Raw p) * W.1) ≤ (p : ℝ≥0)⁻¹
      rw [map_mul, valF0Raw_t0]
      calc (p : ℝ≥0)⁻¹ * valF0Raw p W.1 ≤ (p : ℝ≥0)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left W.2 zero_le
        _ = (p : ℝ≥0)⁻¹ := mul_one _
    have hpow := pow_le_pow_left' hval_n (p ^ n)
    have heq : (valF0Raw p (invFrobValRingF0Iter p n y).1) ^ (p ^ n) = valF0Raw p y.1 := by
      rw [← map_pow]
      have hsub : ((invFrobValRingF0Iter p n y).1) ^ (p ^ n) = y.1 :=
        congrArg Subtype.val (invFrobValRingF0Iter_pow_prime_pow p n y)
      rw [hsub]
    rwa [heq] at hpow
  obtain ⟨N, hN⟩ := exists_nat_gt (y.1.1.order : ℝ)
  have hleN := hall_le N
  change valF0RawFun p y.1 ≤ ((p : ℝ≥0)⁻¹) ^ (p ^ N) at hleN
  rw [valF0RawFun_of_ne_zero p hy1] at hleN
  have hpow_rpow : ((p : ℝ≥0)⁻¹) ^ (p ^ N) = (p : ℝ≥0) ^ (-(p ^ N : ℝ)) := by
    rw [← NNReal.rpow_neg_one, ← NNReal.rpow_natCast, ← NNReal.rpow_mul]
    simp
  rw [hpow_rpow] at hleN
  have hp1 : (1 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.one_lt
  have hN_lt_pow : N < p ^ N := Nat.lt_pow_self hp.out.one_lt
  have hexp_lt : -(p ^ N : ℝ) < -(y.1.1.order : ℝ) := by
    have h1 : (N : ℝ) < (p ^ N : ℝ) := by exact_mod_cast hN_lt_pow
    linarith
  have hgt := NNReal.rpow_lt_rpow_of_exponent_lt hp1 hexp_lt
  exact not_lt_of_ge hleN hgt

end FontaineTiltIsomorphism

/-! ## Part 5: Explicit Computable Gödel Encodings (`encLval`, `encLvalPure`) & Computable Transfer -/

section GodelEncodingsAndTransfer

/-- Cantor-pairing list encoding `List ℕ → ℕ`. -/
def encodeNatList : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.pair a (encodeNatList l) + 1

theorem encodeNatList_injective : Function.Injective encodeNatList := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons a l => simp [encodeNatList] at h
  | cons a₁ l₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp [encodeNatList] at h
    | cons a₂ l₂ =>
      simp only [encodeNatList, Nat.add_right_cancel_iff] at h
      have hunp := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp
      have ha : a₁ = a₂ := congrArg Prod.fst hunp
      have hl : l₁ = l₂ := ih (congrArg Prod.snd hunp)
      rw [ha, hl]

/-- Explicit injective code for function symbols of `LvalPure`. -/
def encodeValPureFunc : ((n : ℕ) × ValPureFunc n) ↪ ℕ where
  toFun
    | ⟨_, .zero⟩ => 0
    | ⟨_, .one⟩ => 1
    | ⟨_, .neg⟩ => 2
    | ⟨_, .add⟩ => 3
    | ⟨_, .mul⟩ => 4
  inj' := by
    rintro ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ h
    cases f₁ <;> cases f₂ <;> simp at h ⊢

/-- Explicit injective code for function symbols of `Lval`. -/
def encodeValFunc : ((n : ℕ) × ValFunc n) ↪ ℕ where
  toFun
    | ⟨_, .zero⟩ => 0
    | ⟨_, .one⟩ => 1
    | ⟨_, .tConst⟩ => 2
    | ⟨_, .neg⟩ => 3
    | ⟨_, .add⟩ => 4
    | ⟨_, .mul⟩ => 5
  inj' := by
    rintro ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ h
    cases f₁ <;> cases f₂ <;> simp at h ⊢

/-- Explicit injective code for relation symbols of `LvalPure` and `Lval`. -/
def encodeValPureRel : ((n : ℕ) × ValPureRel n) ↪ ℕ where
  toFun
    | ⟨_, .isValRing⟩ => 0
  inj' := by
    rintro ⟨n₁, r₁⟩ ⟨n₂, r₂⟩ _
    cases r₁; cases r₂; rfl

/-- Explicit Cantor-pairing encoding of closed/bounded terms `L.Term (Empty ⊕ Fin n)`. -/
def encodeTerm {L : FirstOrder.Language.{0, 0}}
    (eF : ((n : ℕ) × L.Functions n) ↪ ℕ) {n : ℕ} :
    L.Term (Empty ⊕ Fin n) → ℕ
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => Nat.pair 0 i.val
  | .func f ts =>
      Nat.pair 1 (Nat.pair (eF ⟨_, f⟩) (encodeNatList (List.ofFn fun i => encodeTerm eF (ts i))))

theorem encodeTerm_injective {L : FirstOrder.Language.{0, 0}}
    (eF : ((n : ℕ) × L.Functions n) ↪ ℕ) {n : ℕ} :
    Function.Injective (encodeTerm eF (n := n)) := by
  intro t₁
  induction t₁ with
  | var v₁ =>
    rcases v₁ with e | i₁
    · exact Empty.elim e
    · intro t₂ h
      cases t₂ with
      | var v₂ =>
        rcases v₂ with e | i₂
        · exact Empty.elim e
        · simp only [encodeTerm] at h
          have hunp := congrArg Nat.unpair h
          rw [Nat.unpair_pair, Nat.unpair_pair] at hunp
          exact congrArg (fun k => FirstOrder.Language.Term.var (Sum.inr k))
            (Fin.ext (congrArg Prod.snd hunp))
      | func f₂ ts₂ =>
        simp only [encodeTerm] at h
        have hunp := congrArg Nat.unpair h
        rw [Nat.unpair_pair, Nat.unpair_pair] at hunp
        have h01 : (0 : ℕ) = 1 := congrArg Prod.fst hunp
        exact absurd h01 (by decide)
  | func f₁ ts₁ ih =>
    intro t₂ h
    cases t₂ with
    | var v₂ =>
      rcases v₂ with e | i₂
      · exact Empty.elim e
      · simp only [encodeTerm] at h
        have hunp := congrArg Nat.unpair h
        rw [Nat.unpair_pair, Nat.unpair_pair] at hunp
        have h10 : (1 : ℕ) = 0 := congrArg Prod.fst hunp
        exact absurd h10 (by decide)
    | func f₂ ts₂ =>
      simp only [encodeTerm] at h
      have hunp1 := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp1
      have hpair := congrArg Prod.snd hunp1
      have hunp2 := congrArg Nat.unpair hpair
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp2
      have hf_eq : (⟨_, f₁⟩ : (k : ℕ) × L.Functions k) = ⟨_, f₂⟩ :=
        eF.injective (congrArg Prod.fst hunp2)
      cases hf_eq
      have hlist := encodeNatList_injective (congrArg Prod.snd hunp2)
      have hfun : (fun i => encodeTerm eF (ts₁ i)) = (fun i => encodeTerm eF (ts₂ i)) :=
        List.ofFn_injective hlist
      have hts : ts₁ = ts₂ := _root_.funext fun i => ih i (congrFun hfun i)
      rw [hts]

/-- Explicit Cantor-pairing encoding of bounded formulas `L.BoundedFormula Empty n`. -/
def encodeBF {L : FirstOrder.Language.{0, 0}}
    (eF : ((n : ℕ) × L.Functions n) ↪ ℕ)
    (eR : ((n : ℕ) × L.Relations n) ↪ ℕ) :
    {n : ℕ} → L.BoundedFormula Empty n → ℕ
  | _, .falsum => 0
  | _, .equal t₁ t₂ => Nat.pair 1 (Nat.pair (encodeTerm eF t₁) (encodeTerm eF t₂)) + 1
  | _, .rel R ts =>
      Nat.pair 2 (Nat.pair (eR ⟨_, R⟩) (encodeNatList (List.ofFn fun i => encodeTerm eF (ts i)))) + 1
  | _, .imp φ ψ => Nat.pair 3 (Nat.pair (encodeBF eF eR φ) (encodeBF eF eR ψ)) + 1
  | _, .all φ => Nat.pair 4 (encodeBF eF eR φ) + 1

theorem encodeBF_injective {L : FirstOrder.Language.{0, 0}}
    (eF : ((n : ℕ) × L.Functions n) ↪ ℕ)
    (eR : ((n : ℕ) × L.Relations n) ↪ ℕ) {n : ℕ} :
    Function.Injective (encodeBF eF eR (n := n)) := by
  intro φ₁
  induction φ₁ with
  | falsum =>
    intro φ₂ h
    cases φ₂ <;> simp [encodeBF] at h ⊢
  | equal t₁ s₁ =>
    intro φ₂ h
    cases φ₂ with
    | equal t₂ s₂ =>
      simp only [encodeBF, Nat.add_right_cancel_iff] at h
      have hunp1 := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp1
      have hunp2 := congrArg Nat.unpair (congrArg Prod.snd hunp1)
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp2
      rw [encodeTerm_injective eF (congrArg Prod.fst hunp2),
          encodeTerm_injective eF (congrArg Prod.snd hunp2)]
    | falsum => simp [encodeBF] at h
    | rel _ _ =>
      simp only [encodeBF, Nat.add_right_cancel_iff] at h
      have hunp := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp
      simp at hunp
    | imp _ _ =>
      simp only [encodeBF, Nat.add_right_cancel_iff] at h
      have hunp := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp
      simp at hunp
    | all _ =>
      simp only [encodeBF, Nat.add_right_cancel_iff] at h
      have hunp := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp
      simp at hunp
  | rel R₁ ts₁ =>
    intro φ₂ h
    cases φ₂ with
    | rel R₂ ts₂ =>
      simp only [encodeBF, Nat.add_right_cancel_iff] at h
      have hunp1 := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp1
      have hunp2 := congrArg Nat.unpair (congrArg Prod.snd hunp1)
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp2
      have hR_eq : (⟨_, R₁⟩ : (k : ℕ) × L.Relations k) = ⟨_, R₂⟩ :=
        eR.injective (congrArg Prod.fst hunp2)
      cases hR_eq
      have hlist := encodeNatList_injective (congrArg Prod.snd hunp2)
      have hfun : (fun i => encodeTerm eF (ts₁ i)) = (fun i => encodeTerm eF (ts₂ i)) :=
        List.ofFn_injective hlist
      have hts : ts₁ = ts₂ := _root_.funext fun i => encodeTerm_injective eF (congrFun hfun i)
      rw [hts]
    | falsum => simp [encodeBF] at h
    | equal _ _ =>
      simp only [encodeBF, Nat.add_right_cancel_iff] at h
      have hunp := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp
      simp at hunp
    | imp _ _ =>
      simp only [encodeBF, Nat.add_right_cancel_iff] at h
      have hunp := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp
      simp at hunp
    | all _ =>
      simp only [encodeBF, Nat.add_right_cancel_iff] at h
      have hunp := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp
      simp at hunp
  | imp φ₁ ψ₁ ih₁ ih₂ =>
    intro φ₂ h
    cases φ₂ with
    | imp φ₂' ψ₂' =>
      simp only [encodeBF, Nat.add_right_cancel_iff] at h
      have hunp1 := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp1
      have hunp2 := congrArg Nat.unpair (congrArg Prod.snd hunp1)
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp2
      rw [ih₁ (congrArg Prod.fst hunp2), ih₂ (congrArg Prod.snd hunp2)]
    | falsum => simp [encodeBF] at h
    | equal _ _ =>
      simp only [encodeBF, Nat.add_right_cancel_iff] at h
      have hunp := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp
      simp at hunp
    | rel _ _ =>
      simp only [encodeBF, Nat.add_right_cancel_iff] at h
      have hunp := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp
      simp at hunp
    | all _ =>
      simp only [encodeBF, Nat.add_right_cancel_iff] at h
      have hunp := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp
      simp at hunp
  | all φ₁ ih =>
    intro φ₂ h
    cases φ₂ with
    | all φ₂' =>
      simp only [encodeBF, Nat.add_right_cancel_iff] at h
      have hunp := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp
      rw [ih (congrArg Prod.snd hunp)]
    | falsum => simp [encodeBF] at h
    | equal _ _ =>
      simp only [encodeBF, Nat.add_right_cancel_iff] at h
      have hunp := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp
      simp at hunp
    | rel _ _ =>
      simp only [encodeBF, Nat.add_right_cancel_iff] at h
      have hunp := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp
      simp at hunp
    | imp _ _ =>
      simp only [encodeBF, Nat.add_right_cancel_iff] at h
      have hunp := congrArg Nat.unpair h
      rw [Nat.unpair_pair, Nat.unpair_pair] at hunp
      simp at hunp

/-- Explicit computable Gödel encoding `Lval.Sentence ↪ ℕ`. -/
def encLval : Lval.Sentence ↪ ℕ where
  toFun := encodeBF (L := Lval) encodeValFunc encodeValPureRel
  inj' := encodeBF_injective (L := Lval) encodeValFunc encodeValPureRel

/-- Explicit computable Gödel encoding `LvalPure.Sentence ↪ ℕ`. -/
def encLvalPure : LvalPure.Sentence ↪ ℕ where
  toFun := encodeBF (L := LvalPure) encodeValPureFunc encodeValPureRel
  inj' := encodeBF_injective (L := LvalPure) encodeValPureFunc encodeValPureRel

/-- **Unconditional computable many-one decidability transfer** via Mathlib's `ComputablePred`:
any computable code translation `f : ℕ → ℕ` reducing `T₁` to `T₂` transfers `IsDecidableTheory`. -/
theorem decidable_of_computable_code_reduction
    {L₁ L₂ : FirstOrder.Language.{0, 0}}
    (enc₁ : L₁.Sentence ↪ ℕ) (enc₂ : L₂.Sentence ↪ ℕ)
    (T₁ : L₁.Theory) (T₂ : L₂.Theory)
    (f : ℕ → ℕ) (hf : Computable f)
    (hred : ∀ n : ℕ,
      (∃ φ : L₁.Sentence, enc₁ φ = n ∧ φ ∈ T₁) ↔
      (∃ ψ : L₂.Sentence, enc₂ ψ = f n ∧ ψ ∈ T₂))
    (hdec₂ : IsDecidableTheory enc₂ T₂) :
    IsDecidableTheory enc₁ T₁ := by
  rw [IsDecidableTheory, ComputablePred.computable_iff] at hdec₂ ⊢
  obtain ⟨g, hg, hgeq⟩ := hdec₂
  refine ⟨fun n => g (f n), hg.comp hf, ?_⟩
  funext n
  have h1 : (∃ ψ : L₂.Sentence, enc₂ ψ = f n ∧ ψ ∈ T₂) ↔ g (f n) = true :=
    eq_iff_iff.mp (congrFun hgeq (f n))
  exact propext ((hred n).trans h1)

end GodelEncodingsAndTransfer

/-! ## Part 6: Universe-Lift Theory Invariance & Discharge of `ExternalLiterature.KartasTiltingReduction` -/

section KartasTiltingDischarge

/-- Canonical `LvalPure`-isomorphism `QpPerf.{u} p ≃[LvalPure] QpPerfRaw p`. -/
def uliftLvalPureEquiv (p : ℕ) [Fact p.Prime] :
    @FirstOrder.Language.Equiv LvalPure (QpPerf.{u} p) (QpPerfRaw p)
      (lvalPureStructure (valQp.{u} p)) (lvalPureStructure (valQpRaw p)) :=
  letI := lvalPureStructure (valQp.{u} p)
  letI := lvalPureStructure (valQpRaw p)
  { toEquiv := Equiv.ulift
    map_fun' := by
      intro n fn x
      cases fn <;> rfl
    map_rel' := by
      intro n r x
      cases r; rfl }

/-- Complete `LvalPure`-theory invariance of `QpPerf.{u} p` across universes. -/
theorem completeTheory_QpPerf_eq_raw (p : ℕ) [Fact p.Prime] :
    (letI := lvalPureStructure (valQp.{u} p); LvalPure.completeTheory (QpPerf.{u} p)) =
    (letI := lvalPureStructure (valQpRaw p); LvalPure.completeTheory (QpPerfRaw p)) := by
  let _ := lvalPureStructure (valQp.{u} p)
  let _ := lvalPureStructure (valQpRaw p)
  ext φ
  exact FirstOrder.Language.StrongHomClass.realize_sentence (uliftLvalPureEquiv.{u} p) φ

/-- Canonical `Lval`-isomorphism `(F0Perf.{u} p, t₀) ≃[Lval] (F0PerfRaw p, t₀)`. -/
def uliftLvalEquiv (p : ℕ) [Fact p.Prime] :
    @FirstOrder.Language.Equiv Lval (F0Perf.{u} p) (F0PerfRaw p)
      (lvalStructureOfSubring (ValRing (valF0.{u} p)) (t0Perf.{u} p))
      (lvalStructureOfSubring (ValRing (valF0Raw p)) (t0Raw p)) :=
  letI := lvalStructureOfSubring (ValRing (valF0.{u} p)) (t0Perf.{u} p)
  letI := lvalStructureOfSubring (ValRing (valF0Raw p)) (t0Raw p)
  { toEquiv := Equiv.ulift
    map_fun' := by
      intro n fn x
      cases fn <;> rfl
    map_rel' := by
      intro n r x
      cases r; rfl }

/-- Complete `Lval`-theory invariance of `(F0Perf.{u} p, t₀)` across universes. -/
theorem completeTheory_F0Perf_eq_raw (p : ℕ) [Fact p.Prime] :
    (letI := lvalStructureOfSubring (ValRing (valF0.{u} p)) (t0Perf.{u} p);
      Lval.completeTheory (F0Perf.{u} p)) =
    (letI := lvalStructureOfSubring (ValRing (valF0Raw p)) (t0Raw p);
      Lval.completeTheory (F0PerfRaw p)) := by
  let _ := lvalStructureOfSubring (ValRing (valF0.{u} p)) (t0Perf.{u} p)
  let _ := lvalStructureOfSubring (ValRing (valF0Raw p)) (t0Raw p)
  ext φ
  exact FirstOrder.Language.StrongHomClass.realize_sentence (uliftLvalEquiv.{u} p) φ

/-- **Isolated Published External Theorem (Kartas *ANT* 2024 Cor. A; Jahnke–Kartas *JAMS* 2025
Thm. 6.2.3):** Mixed-to-equal-characteristic effective syntactic tilting reduction from
`Th_{ℒ_val^pure}(ℚ_p(p^{1/p^∞}))` to `Th_{ℒ_val}(𝔽_p((t))^{1/p^∞}, t)` relative to the explicit
computable Gödel encodings `encLvalPure` and `encLval`.

All underlying algebraic, perfectoid, valuative, Henselian, coarsening, tilting-ring-isomorphism,
Gödel-encoding, and computability-transfer infrastructure is proved unconditionally in Parts 1–5
above (`PerfLimit`, `perfectoid_coarsen_henselian`, `QpPerf`, `F0Perf`, `henselian_valF0Raw`,
`fontaine_tilt_mod_p_equiv`, `fontaine_tilt_perfLimit_equiv`, `valRing_F0_to_perfLimit_injective`,
`encLval`, `encLvalPure`, `decidable_of_computable_code_reduction`). -/
structure KartasSyntacticTransferHypothesis (p : ℕ) [Fact p.Prime] : Prop where
  exists_computable_reduction :
    ∃ f : ℕ → ℕ, Computable f ∧
      ∀ n : ℕ,
        (∃ φ : LvalPure.Sentence, encLvalPure φ = n ∧
          φ ∈ (letI := lvalPureStructure (valQpRaw p); LvalPure.completeTheory (QpPerfRaw p))) ↔
        (∃ ψ : Lval.Sentence, encLval ψ = f n ∧
          ψ ∈ (letI := lvalStructureOfSubring (ValRing (valF0Raw p)) (t0Raw p);
            Lval.completeTheory (F0PerfRaw p)))

/-- **Discharge of External Literature Interface 7 (`ExternalLiterature.KartasTiltingReduction.{u} p`):**
Constructs a full universe-polymorphic `KartasTiltingReduction.{u} p` from genuine
`ℚ_p(p^{1/p^∞})`, genuine `𝔽_p((t))^{1/p^∞}` (unconditionally `PerfectField`,
`HenselianLocalRing`, `ResField ≃+* ZMod p`), explicit computable Gödel encodings
`encLval` / `encLvalPure`, and `KartasSyntacticTransferHypothesis p`. -/
def kartasTiltingReduction (p : ℕ) [Fact p.Prime]
    (hK : KartasSyntacticTransferHypothesis p) :
    KartasTiltingReduction.{u} p where
  QpPerf := QpPerf.{u} p
  valQp := valQp.{u} p
  valQp_p_pos := valQp_p_pos.{u} p
  valQp_p_lt_one := valQp_p_lt_one.{u} p
  resField_Qp := resField_QpPerf_equiv.{u} p
  F₀ := F0Perf.{u} p
  valF₀ := valF0.{u} p
  t₀ := t0Perf.{u} p
  valF₀_t_pos := valF0_t0_pos.{u} p
  valF₀_t_lt_one := valF0_t0_lt_one.{u} p
  resField_F0 := resField_F0Perf_equiv.{u} p
  encLval := encLval
  encLvalPure := encLvalPure
  decidable_QpPerf_of_decidable_F0 := fun hdec => by
    rw [completeTheory_QpPerf_eq_raw.{u} p]
    rw [completeTheory_F0Perf_eq_raw.{u} p] at hdec
    obtain ⟨f, hf, hred⟩ := hK.exists_computable_reduction
    exact decidable_of_computable_code_reduction encLvalPure encLval _ _ f hf hred hdec

end KartasTiltingDischarge

end MVLean.Research.PerfectHullMonograph.ExternalLit.PerfectoidTilting
