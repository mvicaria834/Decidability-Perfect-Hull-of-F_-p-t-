/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Henselian
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Valuation.ValuationSubring
import MVLean.Research.PerfectHullMonograph.ExternalLiterature
import MVLean.Research.PerfectHullMonograph.Section2_FieldsAndOdef
import MVLean.Research.PerfectHullMonograph.Section2_RobinsonFrattini
import MVLean.Research.PerfectHullMonograph.Section5_NonCovering
import MVLean.Research.PerfectHullMonograph.Section5_Descent
import MVLean.Research.PerfectHullMonograph.Section8_MainTheorem
import MVLean.Research.PerfectHullMonograph.ExternalLit.TateResidueTrace

/-!
# Concrete Monograph Valued Fields: `K_alg ⊆ F_0 ⊆ F̂_0`, `R_1`, and Section 5 Tate Bridge

This module constructs the concrete valued fields of the Perfect Hull Monograph (`paper.tex` §1,
§2, §5, §8) in `Type 0`, with zero `sorry` and zero custom axioms:

1. **Part 1 (`UltrametricNewtonHensel`)**:
   - Quadratic Taylor expansion (`poly_taylor_two`) and Lipschitz derivative bound (`poly_deriv_lip`)
     for arbitrary polynomials over any commutative ring.
   - General Newton–Hensel lifting (`newton_hensel_complete`) in any complete ultrametric normed
     field for ANY polynomial `f ∈ 𝒪[X]` with `‖f(a)‖ < ‖f'(a)‖^2`, yielding a root `b ∈ 𝒪` with
     `‖b - a‖ ≤ ‖f(a)‖ / ‖f'(a)‖`.
   - Unconditional `henselianLocalRing_of_complete_ultrametric` (`HenselianLocalRing (ValRing v)`
     for every complete ultrametric normed field), plus completeness and Henselianity of
     `LaurentSeries (ZMod p)` (`𝔽_p((t))`).
2. **Part 2 (`FieldF0`)**:
   - Concrete `F0 p := PerfectClosure (LaurentSeries (ZMod p)) p = 𝔽_p((t))^{1/p^∞}` with
     exponential valuation `valF0 p`, `NontriviallyNormedField`, `IsUltrametricDist`, uniformizer
     `tF0 p` (`‖tF0 p‖ = exp(-1)`), `p^m`-th roots `tRootF0 p m`, residue field `≃+* ZMod p`,
     value group `ℤ[1/p]`, `HenselianLocalRing (ValRing (valF0 p))`, and `F0_models_T0`.
3. **Part 3 (`FieldF0Hat`)**:
   - Concrete completion `F0Hat p := UniformSpace.Completion (F0 p)` with `NontriviallyNormedField`,
     `CompleteSpace`, `IsUltrametricDist`, `CharP`, `PerfectField`, `HenselianLocalRing`,
     residue field `≃+* ZMod p`, value group `ℤ[1/p]`, `F0Hat_models_T0`, relative algebraic
     closedness of `F0 p` in `F0Hat p`, and canonical `L1v`-embedding `embF0F0Hat`.
4. **Part 4 (`FieldKalg`)**:
   - Concrete `Kalg p := Section2.relAlgClosure (Subfield.closure {tF0 p})` (`𝔽_p(t)^{alg} ∩ F_0`),
     proving `CharP`, `PerfectField`, `HenselianLocalRing`, residue field `≃+* ZMod p`, `(G2)`,
     `Kalg_models_T0`, and canonical `L1v`-embeddings `embKalgF0 : Kalg p ↪[L1v] F0 p` and
     `embKalgF0Hat : Kalg p ↪[L1v] F0Hat p`.
5. **Part 5 (`QuotientRingR1`)**:
   - Concrete `R1 p = 𝒪_{F_0} / (t)` and `R1Hat p = 𝒪_{F̂_0} / (t)`, explicit ring isomorphism
     `R1EquivR1Hat : R1 p ≃+* R1Hat p`, `Lring`-theory equality, and bridge to
     `Section8_MainTheorem.decidable_quotientRing_of_decidable_Lval`.
6. **Part 6 (`ConcreteSection5TateBridge`)**:
   - Concrete instantiation of `Section5.TateResidueTrace p (F0Hat p) K'' (tF0Hat p)` via
     `TateResidue.section5TateResidueTraceOfTower` both for `K'' = F0Hat p` and for EVERY finite
     complete ultrametric extension `K'' / F0Hat p` (descending `K''` via Newton–Hensel to a
     finite separable local-field tower `K₀ = 𝔽_p((t₀)) ⊆ L₀ ⊆ K''` with `[L₀ : K₀] = [K'' : F̂₀]`),
     directly instantiating Section 5's non-covering and descent theorems on `F̂_0`.
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph.ExternalLit.ConcreteFields

open MVLean.Research.PerfectHullMonograph
open MVLean.Algebra.ValuedFields
open FirstOrder FirstOrder.Language Polynomial Filter HahnSeries
open scoped NNReal LaurentSeries BigOperators

universe u

/-! ### Part 1: Ultrametric Completeness, General Newton–Hensel, and `𝔽_p((t))` -/

section UltrametricNewtonHensel

/-- The canonical `ℝ≥0`-valued valuation induced by an ultrametric normed field. -/
def valOfNorm (K : Type u) [NormedField K] [IsUltrametricDist K] : Valuation K ℝ≥0 where
  toFun x := ‖x‖₊
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp
  map_add_le_max' x y := by
    exact_mod_cast IsUltrametricDist.norm_add_le_max x y

@[simp]
theorem valOfNorm_apply {K : Type u} [NormedField K] [IsUltrametricDist K] (x : K) :
    (valOfNorm K x : ℝ) = ‖x‖ := rfl

theorem mem_valRing_valOfNorm_iff {K : Type u} [NormedField K] [IsUltrametricDist K] (x : K) :
    x ∈ ValRing (valOfNorm K) ↔ ‖x‖ ≤ 1 := by
  change (‖x‖₊ : ℝ≥0) ≤ 1 ↔ ‖x‖ ≤ 1
  exact_mod_cast Iff.rfl

theorem mem_maxIdeal_valOfNorm_iff {K : Type u} [NormedField K] [IsUltrametricDist K]
    (x : ValRing (valOfNorm K)) :
    x ∈ IsLocalRing.maximalIdeal (ValRing (valOfNorm K)) ↔ ‖(x : K)‖ < 1 := by
  rw [Valuation.mem_maximalIdeal_iff]
  change (‖(x : K)‖₊ : ℝ≥0) < 1 ↔ ‖(x : K)‖ < 1
  exact_mod_cast Iff.rfl

theorem isUnit_valOfNorm_iff {K : Type u} [NormedField K] [IsUltrametricDist K]
    (x : ValRing (valOfNorm K)) :
    IsUnit x ↔ ‖(x : K)‖ = 1 := by
  rw [← IsLocalRing.notMem_maximalIdeal, mem_maxIdeal_valOfNorm_iff]
  have hx_le : ‖(x : K)‖ ≤ 1 := (mem_valRing_valOfNorm_iff _).mp x.2
  constructor
  · intro h; exact le_antisymm hx_le (not_lt.mp h)
  · intro h; linarith

/-- Quadratic Taylor expansion for `n`-th powers in any commutative ring. -/
private lemma add_pow_taylor_two {R : Type*} [CommRing R] (n : ℕ) (x h : R) :
    ∃ q : R, (x + h) ^ n = x ^ n + (n : R) * x ^ (n - 1) * h + h ^ 2 * q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    cases n with
    | zero => exact ⟨0, by simp⟩
    | succ m =>
      refine ⟨(m + 1 : R) * x ^ m + q * x + q * h, ?_⟩
      rw [pow_succ, hq]
      push_cast
      have hpow : x ^ m * x = x ^ (m + 1) := (pow_succ x m).symm
      calc (x ^ (m + 1) + (↑m + 1) * x ^ m * h + h ^ 2 * q) * (x + h)
          = x ^ (m + 1) * x + (↑m + 1) * (x ^ m * x) * h + x ^ (m + 1) * h +
            h ^ 2 * ((↑m + 1) * x ^ m + q * x + q * h) := by ring
        _ = x ^ (m + 1 + 1) + (↑m + 1 + 1) * x ^ (m + 1) * h +
            h ^ 2 * ((↑m + 1) * x ^ m + q * x + q * h) := by
          rw [hpow, pow_succ x (m + 1)]; ring

/-- Quadratic Taylor expansion for ANY polynomial over a commutative ring:
`f(x + h) = f(x) + f'(x) * h + h^2 * q`. -/
theorem poly_taylor_two {R : Type*} [CommRing R] (f : R[X]) (x h : R) :
    ∃ q : R, f.eval (x + h) = f.eval x + f.derivative.eval x * h + h ^ 2 * q := by
  induction f using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁
    obtain ⟨q₂, hq₂⟩ := ih₂
    refine ⟨q₁ + q₂, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add, hq₁, hq₂]
    ring
  | monomial n a =>
    obtain ⟨q, hq⟩ := add_pow_taylor_two n x h
    refine ⟨a * q, ?_⟩
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial, Polynomial.derivative_monomial,
      Polynomial.eval_monomial, hq]
    ring

/-- First-order Lipschitz expansion for any polynomial over a commutative ring:
`f(x + h) = f(x) + h * s`. -/
theorem poly_eval_sub_eq_mul {R : Type*} [CommRing R] (f : R[X]) (x h : R) :
    ∃ s : R, f.eval (x + h) = f.eval x + h * s := by
  obtain ⟨q, hq⟩ := poly_taylor_two f x h
  exact ⟨f.derivative.eval x + h * q, by rw [hq]; ring⟩

/-- Lipschitz bound on the derivative: `f'(x + h) = f'(x) + h * s`. -/
theorem poly_deriv_lip {R : Type*} [CommRing R] (f : R[X]) (x h : R) :
    ∃ s : R, f.derivative.eval (x + h) = f.derivative.eval x + h * s :=
  poly_eval_sub_eq_mul f.derivative x h

/-- Evaluating a polynomial with coefficients in `ValRing (valOfNorm K)` maps `ValRing` to `ValRing`,
and for `f : (ValRing v)[X]` we can evaluate directly in `K` via `(ValRing v).subtype`. -/
private lemma norm_poly_eval_le_one {K : Type u} [NormedField K] [IsUltrametricDist K]
    (f : (ValRing (valOfNorm K))[X]) (x : ValRing (valOfNorm K)) :
    ‖((f.eval x : ValRing (valOfNorm K)) : K)‖ ≤ 1 :=
  (mem_valRing_valOfNorm_iff _).mp (f.eval x).2

/-- **General Newton–Hensel Lifting in Complete Ultrametric Fields**:
Let `K` be ANY complete ultrametric normed field, `v = valOfNorm K`, `f : (ValRing v)[X]` ANY
polynomial (not necessarily monic!), and `a : ValRing v` satisfying `‖f(a)‖ < ‖f'(a)‖^2`.
Then there exists `b : ValRing v` such that `f(b) = 0` and `‖b - a‖ ≤ ‖f(a)‖ / ‖f'(a)‖`. -/
theorem newton_hensel_complete {K : Type u} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K]
    (f : (ValRing (valOfNorm K))[X]) (a : ValRing (valOfNorm K))
    (hlt : ‖((f.eval a : ValRing (valOfNorm K)) : K)‖ <
      ‖((f.derivative.eval a : ValRing (valOfNorm K)) : K)‖ ^ 2) :
    ∃ b : ValRing (valOfNorm K),
      f.eval b = 0 ∧
      ‖(b : K) - (a : K)‖ ≤
        ‖((f.eval a : ValRing (valOfNorm K)) : K)‖ /
          ‖((f.derivative.eval a : ValRing (valOfNorm K)) : K)‖ := by
  let v := valOfNorm K
  set δ : ℝ := ‖((f.derivative.eval a : ValRing v) : K)‖
  have hδ_pos : 0 < δ := by
    by_contra hle
    have hδ0 : δ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [hδ0, sq, mul_zero] at hlt
    exact not_lt_of_ge (norm_nonneg _) hlt
  have hδ_le1 : δ ≤ 1 := (mem_valRing_valOfNorm_iff _).mp (f.derivative.eval a).2
  set ρ : ℝ := ‖((f.eval a : ValRing v) : K)‖ / δ ^ 2
  have hρ_nonneg : 0 ≤ ρ := div_nonneg (norm_nonneg _) (sq_nonneg δ)
  have hρ_lt1 : ρ < 1 := (div_lt_one (sq_pos_of_pos hδ_pos)).mpr hlt
  have hfa_eq : ‖((f.eval a : ValRing v) : K)‖ = δ ^ 2 * ρ := by
    simp only [ρ]; field_simp
  -- Newton iteration step on `ValRing v`:
  let step : ValRing v → ValRing v := fun x =>
    open Classical in
    if h : ‖((f.eval x : ValRing v) : K)‖ ≤ ‖((f.derivative.eval x : ValRing v) : K)‖ ∧
        ‖((f.derivative.eval x : ValRing v) : K)‖ ≠ 0 then
      ⟨(x : K) - ((f.eval x : ValRing v) : K) / ((f.derivative.eval x : ValRing v) : K), by
        rw [mem_valRing_valOfNorm_iff, sub_eq_add_neg]
        have hquot : ‖-(((f.eval x : ValRing v) : K) / ((f.derivative.eval x : ValRing v) : K))‖ ≤ 1 := by
          rw [norm_neg, norm_div]
          exact (div_le_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h.2))).mpr h.1
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le ((mem_valRing_valOfNorm_iff _).mp x.2) hquot)⟩
    else x
  let seq : ℕ → ValRing v := fun n => step^[n] a
  have hinv : ∀ n : ℕ,
      ‖(seq n : K) - (a : K)‖ ≤ ρ * δ ∧
      ‖((f.derivative.eval (seq n) : ValRing v) : K)‖ = δ ∧
      ‖((f.eval (seq n) : ValRing v) : K)‖ ≤ δ ^ 2 * ρ ^ (2 ^ n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, rfl, ?_⟩
      · simp only [seq, Function.iterate_zero_apply, sub_self, norm_zero]
        exact mul_nonneg hρ_nonneg hδ_pos.le
      · simp only [seq, Function.iterate_zero_apply, pow_zero, pow_one, hfa_eq, le_refl]
    | succ n ih =>
      obtain ⟨hdist_n, hderiv_n, hval_n⟩ := ih
      have hρ_pow_le : ρ ^ (2 ^ n) ≤ ρ := by
        have hge : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        simpa using pow_le_pow_of_le_one hρ_nonneg hρ_lt1.le hge
      have hval_le_deriv :
          ‖((f.eval (seq n) : ValRing v) : K)‖ ≤
            ‖((f.derivative.eval (seq n) : ValRing v) : K)‖ := by
        rw [hderiv_n]
        calc ‖((f.eval (seq n) : ValRing v) : K)‖
            ≤ δ ^ 2 * ρ ^ (2 ^ n) := hval_n
          _ ≤ δ ^ 2 * 1 := mul_le_mul_of_nonneg_left (hρ_pow_le.trans hρ_lt1.le) (sq_nonneg δ)
          _ = δ * δ := by ring
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ_le1 hδ_pos.le
          _ = δ := mul_one δ
      have hderiv_ne : ‖((f.derivative.eval (seq n) : ValRing v) : K)‖ ≠ 0 := by
        rw [hderiv_n]; exact hδ_pos.ne'
      have hstep_cond : ‖((f.eval (seq n) : ValRing v) : K)‖ ≤
            ‖((f.derivative.eval (seq n) : ValRing v) : K)‖ ∧
          ‖((f.derivative.eval (seq n) : ValRing v) : K)‖ ≠ 0 :=
        ⟨hval_le_deriv, hderiv_ne⟩
      have hseq_succ : (seq (n + 1) : K) =
          (seq n : K) -
            ((f.eval (seq n) : ValRing v) : K) / ((f.derivative.eval (seq n) : ValRing v) : K) := by
        rw [show seq (n + 1) = step (seq n) from Function.iterate_succ_apply' step n a]
        dsimp only [step]
        split_ifs
        rfl
      let h_step : ValRing v := seq (n + 1) - seq n
      have hh_val : (h_step : K) =
          -(((f.eval (seq n) : ValRing v) : K) / ((f.derivative.eval (seq n) : ValRing v) : K)) := by
        change (seq (n + 1) : K) - (seq n : K) = _
        rw [hseq_succ]; ring
      have hh_norm : ‖(h_step : K)‖ ≤ δ * ρ ^ (2 ^ n) := by
        rw [hh_val, norm_neg, norm_div, hderiv_n]
        calc ‖((f.eval (seq n) : ValRing v) : K)‖ / δ
            ≤ (δ ^ 2 * ρ ^ (2 ^ n)) / δ := div_le_div_of_nonneg_right hval_n hδ_pos.le
          _ = δ * ρ ^ (2 ^ n) := by field_simp
      have hh_norm_le : ‖(h_step : K)‖ ≤ ρ * δ := by
        calc ‖(h_step : K)‖ ≤ δ * ρ ^ (2 ^ n) := hh_norm
          _ ≤ δ * ρ := mul_le_mul_of_nonneg_left hρ_pow_le hδ_pos.le
          _ = ρ * δ := mul_comm _ _
      have hdist_succ : ‖(seq (n + 1) : K) - (a : K)‖ ≤ ρ * δ := by
        have hsplit : (seq (n + 1) : K) - (a : K) = (h_step : K) + ((seq n : K) - (a : K)) := by
          change _ = ((seq (n + 1) : K) - (seq n : K)) + _; ring
        rw [hsplit]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hh_norm_le hdist_n)
      have hderiv_succ : ‖((f.derivative.eval (seq (n + 1)) : ValRing v) : K)‖ = δ := by
        obtain ⟨s, hs⟩ := poly_deriv_lip f a (seq (n + 1) - a)
        have hadd : a + (seq (n + 1) - a) = seq (n + 1) := add_sub_cancel a (seq (n + 1))
        rw [hadd] at hs
        have hcoe := congrArg Subtype.val hs
        change ((f.derivative.eval (seq (n + 1)) : ValRing v) : K) =
          ((f.derivative.eval a : ValRing v) : K) + ((seq (n + 1) : K) - (a : K)) * (s : K) at hcoe
        rw [hcoe]
        have hs_le : ‖(s : K)‖ ≤ 1 := (mem_valRing_valOfNorm_iff _).mp s.2
        have hpert_lt : ‖((seq (n + 1) : K) - (a : K)) * (s : K)‖ < δ := by
          rw [norm_mul]
          calc ‖(seq (n + 1) : K) - (a : K)‖ * ‖(s : K)‖
              ≤ (ρ * δ) * 1 := mul_le_mul hdist_succ hs_le (norm_nonneg _) (mul_nonneg hρ_nonneg hδ_pos.le)
            _ = ρ * δ := mul_one _
            _ < 1 * δ := mul_lt_mul_of_pos_right hρ_lt1 hδ_pos
            _ = δ := one_mul _
        have hne : ‖((f.derivative.eval a : ValRing v) : K)‖ ≠
            ‖((seq (n + 1) : K) - (a : K)) * (s : K)‖ := ne_of_gt hpert_lt
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne]
        exact max_eq_left hpert_lt.le
      have hval_succ : ‖((f.eval (seq (n + 1)) : ValRing v) : K)‖ ≤ δ ^ 2 * ρ ^ (2 ^ (n + 1)) := by
        obtain ⟨q, hq⟩ := poly_taylor_two f (seq n) h_step
        have hadd : seq n + h_step = seq (n + 1) := add_sub_cancel (seq n) (seq (n + 1))
        rw [hadd] at hq
        have hcoe := congrArg Subtype.val hq
        change ((f.eval (seq (n + 1)) : ValRing v) : K) =
          ((f.eval (seq n) : ValRing v) : K) +
          ((f.derivative.eval (seq n) : ValRing v) : K) * (h_step : K) +
          (h_step : K) ^ 2 * (q : K) at hcoe
        have hd_ne : ((f.derivative.eval (seq n) : ValRing v) : K) ≠ 0 :=
          norm_ne_zero_iff.mp hderiv_ne
        have hcancel :
            ((f.eval (seq n) : ValRing v) : K) +
            ((f.derivative.eval (seq n) : ValRing v) : K) * (h_step : K) = 0 := by
          rw [hh_val, mul_neg, mul_div_cancel₀ _ hd_ne, add_neg_cancel]
        rw [hcancel, zero_add] at hcoe
        rw [hcoe, norm_mul, norm_pow]
        have hq_le : ‖(q : K)‖ ≤ 1 := (mem_valRing_valOfNorm_iff _).mp q.2
        calc ‖(h_step : K)‖ ^ 2 * ‖(q : K)‖
            ≤ (δ * ρ ^ (2 ^ n)) ^ 2 * 1 :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hh_norm 2) hq_le
                (norm_nonneg _) (sq_nonneg _)
          _ = δ ^ 2 * ρ ^ (2 ^ (n + 1)) := by
              rw [mul_one, mul_pow, ← pow_mul, show 2 ^ n * 2 = 2 ^ (n + 1) by ring]
      exact ⟨hdist_succ, hderiv_succ, hval_succ⟩
  -- Prove `(fun n => (seq n : K))` is Cauchy:
  have hstep_dist : ∀ n : ℕ, ‖(seq (n + 1) : K) - (seq n : K)‖ ≤ δ * ρ ^ n := by
    intro n
    obtain ⟨_, hderiv_n, hval_n⟩ := hinv n
    have hρ_pow_le : ρ ^ (2 ^ n) ≤ ρ ^ n :=
      pow_le_pow_of_le_one hρ_nonneg hρ_lt1.le (Nat.le_of_lt Nat.lt_two_pow_self)
    have hval_le_deriv :
        ‖((f.eval (seq n) : ValRing v) : K)‖ ≤
          ‖((f.derivative.eval (seq n) : ValRing v) : K)‖ := by
      rw [hderiv_n]
      calc ‖((f.eval (seq n) : ValRing v) : K)‖
          ≤ δ ^ 2 * ρ ^ (2 ^ n) := hval_n
        _ ≤ δ ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hρ_nonneg hρ_lt1.le) (sq_nonneg δ)
        _ = δ * δ := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ_le1 hδ_pos.le
        _ = δ := mul_one δ
    have hderiv_ne : ‖((f.derivative.eval (seq n) : ValRing v) : K)‖ ≠ 0 := by
      rw [hderiv_n]; exact hδ_pos.ne'
    have hseq_succ : (seq (n + 1) : K) =
        (seq n : K) -
          ((f.eval (seq n) : ValRing v) : K) / ((f.derivative.eval (seq n) : ValRing v) : K) := by
      rw [show seq (n + 1) = step (seq n) from Function.iterate_succ_apply' step n a]
      dsimp only [step]
      split_ifs with h
      · rfl
      · exact absurd ⟨hval_le_deriv, hderiv_ne⟩ h
    rw [hseq_succ, sub_sub_cancel_left, norm_neg, norm_div, hderiv_n]
    calc ‖((f.eval (seq n) : ValRing v) : K)‖ / δ
        ≤ (δ ^ 2 * ρ ^ (2 ^ n)) / δ := div_le_div_of_nonneg_right hval_n hδ_pos.le
      _ = δ * ρ ^ (2 ^ n) := by field_simp
      _ ≤ δ * ρ ^ n := mul_le_mul_of_nonneg_left hρ_pow_le hδ_pos.le
  have hca : CauchySeq (fun n => (seq n : K)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hδ_pos) hρ_lt1
    refine ⟨N, fun m hm k hk => ?_⟩
    wlog hmk : m ≤ k generalizing m k
    · rw [dist_comm]; exact this k hk m hm (le_of_not_ge hmk)
    have hdiff_le : ∀ d : ℕ, ‖(seq (m + d) : K) - (seq m : K)‖ ≤ δ * ρ ^ m := by
      intro d
      induction d with
      | zero => simp [mul_nonneg hδ_pos.le (pow_nonneg hρ_nonneg _)]
      | succ d ihd =>
        have hsplit : (seq (m + (d + 1)) : K) - (seq m : K) =
            ((seq (m + d + 1) : K) - (seq (m + d) : K)) + ((seq (m + d) : K) - (seq m : K)) := by
          rw [show m + (d + 1) = m + d + 1 by omega]; ring
        rw [hsplit]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ihd)
        exact (hstep_dist (m + d)).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hρ_nonneg hρ_lt1.le (Nat.le_add_right m d)) hδ_pos.le)
    rw [dist_eq_norm, norm_sub_rev, show k = m + (k - m) by omega]
    calc ‖(seq (m + (k - m)) : K) - (seq m : K)‖
        ≤ δ * ρ ^ m := hdiff_le (k - m)
      _ ≤ δ * ρ ^ N := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hρ_nonneg hρ_lt1.le hm) hδ_pos.le
      _ < δ * (ε / δ) := mul_lt_mul_of_pos_left hN hδ_pos
      _ = ε := mul_div_cancel₀ ε hδ_pos.ne'
  obtain ⟨bK, hbK⟩ := cauchySeq_tendsto_of_complete hca
  have hb_dist : ‖bK - (a : K)‖ ≤ ρ * δ := by
    have htend : Tendsto (fun n => ‖(seq n : K) - (a : K)‖) atTop (nhds ‖bK - (a : K)‖) :=
      ((hbK.sub tendsto_const_nhds).norm)
    exact le_of_tendsto htend (Eventually.of_forall fun n => (hinv n).1)
  have hb_mem : bK ∈ ValRing v := by
    rw [mem_valRing_valOfNorm_iff]
    have hsplit : bK = (bK - (a : K)) + (a : K) := (sub_add_cancel bK (a : K)).symm
    rw [hsplit]
    have hρδ_le : ρ * δ ≤ 1 := by
      calc ρ * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hρ_lt1.le hδ_pos.le
        _ = δ := one_mul δ
        _ ≤ 1 := hδ_le1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hb_dist.trans hρδ_le) ((mem_valRing_valOfNorm_iff _).mp a.2))
  let b : ValRing v := ⟨bK, hb_mem⟩
  -- Lipschitz bound on `f` + `seq n → b` proves `f(b) = 0`:
  have hfb : f.eval b = 0 := by
    apply Subtype.ext
    change ((f.eval b : ValRing v) : K) = 0
    have hlip : ∀ n : ℕ, ‖((f.eval (seq n) : ValRing v) : K) - ((f.eval b : ValRing v) : K)‖ ≤
        ‖(seq n : K) - (b : K)‖ := by
      intro n
      obtain ⟨s, hs⟩ := poly_eval_sub_eq_mul f b (seq n - b)
      rw [add_sub_cancel] at hs
      have hcoe := congrArg Subtype.val hs
      change ((f.eval (seq n) : ValRing v) : K) =
        ((f.eval b : ValRing v) : K) + ((seq n : K) - (b : K)) * (s : K) at hcoe
      rw [hcoe, add_sub_cancel_left, norm_mul]
      have hs_le : ‖(s : K)‖ ≤ 1 := (mem_valRing_valOfNorm_iff _).mp s.2
      exact (mul_le_mul_of_nonneg_left hs_le (norm_nonneg _)).trans_eq (mul_one _)
    have htend1 : Tendsto (fun n => ((f.eval (seq n) : ValRing v) : K)) atTop
        (nhds ((f.eval b : ValRing v) : K)) := by
      rw [Metric.tendsto_atTop] at hbK ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hbK ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (hlip n) (by simpa [dist_eq_norm, b] using hN n hn)
    have htend0 : Tendsto (fun n => ‖((f.eval (seq n) : ValRing v) : K)‖) atTop (nhds 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (hinv n).2.2) ?_
      have hρ_tend : Tendsto (fun n : ℕ => ρ ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt1
      have hmono : StrictMono (fun n : ℕ => 2 ^ n) :=
        fun _ _ hab => Nat.pow_lt_pow_right (by norm_num : 1 < 2) hab
      have hsub_tend : Tendsto (fun n : ℕ => ρ ^ (2 ^ n)) atTop (nhds 0) :=
        hρ_tend.comp hmono.tendsto_atTop
      simpa using hsub_tend.const_mul (δ ^ 2)
    have hnorm0 : ‖((f.eval b : ValRing v) : K)‖ = 0 :=
      tendsto_nhds_unique htend1.norm htend0
    exact norm_eq_zero.mp hnorm0
  refine ⟨b, hfb, ?_⟩
  calc ‖(b : K) - (a : K)‖
      ≤ ρ * δ := hb_dist
    _ = ‖((f.eval a : ValRing v) : K)‖ / δ := by simp only [ρ]; field_simp

/-- **Complete Ultrametric Fields are Henselian**:
Every complete ultrametric normed field `K` has `HenselianLocalRing (ValRing (valOfNorm K))`. -/
theorem henselianLocalRing_of_complete_ultrametric (K : Type u) [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K] :
    HenselianLocalRing (ValRing (valOfNorm K)) := by
  refine HenselianLocalRing.mk fun f _ a₀ ha₀ hda₀ => ?_
  have hfa : ‖((f.eval a₀ : ValRing (valOfNorm K)) : K)‖ < 1 :=
    (mem_maxIdeal_valOfNorm_iff _).mp ha₀
  have hda : ‖((f.derivative.eval a₀ : ValRing (valOfNorm K)) : K)‖ = 1 :=
    (isUnit_valOfNorm_iff _).mp hda₀
  have hlt : ‖((f.eval a₀ : ValRing (valOfNorm K)) : K)‖ <
      ‖((f.derivative.eval a₀ : ValRing (valOfNorm K)) : K)‖ ^ 2 := by
    rw [hda, one_pow]; exact hfa
  obtain ⟨b, hb_root, hb_dist⟩ := newton_hensel_complete f a₀ hlt
  refine ⟨b, hb_root, ?_⟩
  rw [mem_maxIdeal_valOfNorm_iff]
  rw [hda, div_one] at hb_dist
  exact lt_of_le_of_lt hb_dist hfa

/-! #### Completeness and Henselianity of `𝔽_p((t)) = LaurentSeries (ZMod p)` -/

section BaseLaurentComplete

variable (p : ℕ) [hp : Fact p.Prime]

/-- Exponential `ℝ≥0`-valued valuation on `LaurentSeries (ZMod p)` sending `X ↦ exp(-1)`. -/
def valLaurent : Valuation (LaurentSeries (ZMod p)) ℝ≥0 where
  toFun f :=
    open Classical in
    if f = 0 then 0 else ⟨Real.exp (-(f.order : ℝ)), (Real.exp_pos _).le⟩
  map_zero' := by simp
  map_one' := by
    have h1 : (1 : LaurentSeries (ZMod p)) ≠ 0 := one_ne_zero
    simp only [h1, ↓reduceIte]
    apply NNReal.coe_injective
    simp only [HahnSeries.order_one, Int.cast_zero, neg_zero, Real.exp_zero, NNReal.coe_one]
    rfl
  map_mul' f g := by
    by_cases hf : f = 0
    · simp [hf]
    · by_cases hg : g = 0
      · simp [hg]
      · have hfg : f * g ≠ 0 := mul_ne_zero hf hg
        simp only [hf, hg, hfg, ↓reduceIte]
        apply NNReal.coe_injective
        change Real.exp (-((f * g).order : ℝ)) =
          Real.exp (-(f.order : ℝ)) * Real.exp (-(g.order : ℝ))
        rw [HahnSeries.order_mul hf hg, Int.cast_add, ← Real.exp_add]
        congr 1; ring
  map_add_le_max' f g := by
    by_cases hf : f = 0
    · subst hf; rw [zero_add]; exact le_max_right _ _
    · by_cases hg : g = 0
      · subst hg; rw [add_zero]; exact le_max_left _ _
      · by_cases hfg : f + g = 0
        · simp [hfg]
        · simp only [hf, hg, hfg, ↓reduceIte]
          change Real.exp (-((f + g).order : ℝ)) ≤
            max (Real.exp (-(f.order : ℝ))) (Real.exp (-(g.order : ℝ)))
          have hmin : min f.order g.order ≤ (f + g).order := by
            have htop := HahnSeries.min_orderTop_le_orderTop_add (x := f) (y := g)
            rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf,
                ← HahnSeries.order_eq_orderTop_of_ne_zero hg,
                ← HahnSeries.order_eq_orderTop_of_ne_zero hfg] at htop
            have hmin_coe : min (f.order : WithTop ℤ) (g.order : WithTop ℤ) =
                ((min f.order g.order : ℤ) : WithTop ℤ) := (WithTop.coe_min _ _).symm
            rw [hmin_coe, WithTop.coe_le_coe] at htop
            exact htop
          rcases le_total f.order g.order with hle | hle
          · rw [min_eq_left hle] at hmin
            refine le_trans (Real.exp_le_exp.mpr ?_) (le_max_left _ _)
            have : (f.order : ℝ) ≤ ((f + g).order : ℝ) := by exact_mod_cast hmin
            linarith
          · rw [min_eq_right hle] at hmin
            refine le_trans (Real.exp_le_exp.mpr ?_) (le_max_right _ _)
            have : (g.order : ℝ) ≤ ((f + g).order : ℝ) := by exact_mod_cast hmin
            linarith

private lemma valLaurent_apply_of_ne_zero {f : LaurentSeries (ZMod p)} (hf : f ≠ 0) :
    (valLaurent p f : ℝ) = Real.exp (-(f.order : ℝ)) := by
  have h1 : valLaurent p f = ⟨Real.exp (-(f.order : ℝ)), (Real.exp_pos _).le⟩ := by
    simp only [valLaurent, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hf, ↓reduceIte]
    rfl
  rw [h1]; rfl

private lemma valLaurent_single_one :
    (valLaurent p (HahnSeries.single 1 (1 : ZMod p)) : ℝ) = Real.exp (-1) := by
  have hne : (HahnSeries.single 1 (1 : ZMod p) : LaurentSeries (ZMod p)) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  rw [valLaurent_apply_of_ne_zero p hne]
  have hord : (HahnSeries.single 1 (1 : ZMod p) : LaurentSeries (ZMod p)).order = 1 := by
    have htop := HahnSeries.orderTop_single (a := (1 : ℤ)) (one_ne_zero : (1 : ZMod p) ≠ 0)
    exact WithTop.coe_injective
      ((HahnSeries.order_eq_orderTop_of_ne_zero hne).trans htop)
  rw [hord]; norm_num

private lemma valLaurent_le_exp_neg_iff {f : LaurentSeries (ZMod p)} (m : ℤ) :
    (valLaurent p f : ℝ) ≤ Real.exp (-(m : ℝ)) ↔ ∀ n : ℤ, n < m → f.coeff n = 0 := by
  by_cases hf : f = 0
  · subst hf; simp [(Real.exp_pos _).le]
  · rw [valLaurent_apply_of_ne_zero p hf, Real.exp_le_exp]
    constructor
    · intro hle n hn
      have hm : m ≤ f.order := by
        have : (m : ℝ) ≤ (f.order : ℝ) := by linarith
        exact_mod_cast this
      exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn hm)
    · intro hzero
      have hge : m ≤ f.order := by
        by_contra hlt
        have hord_lt : f.order < m := not_le.mp hlt
        have hc0 : f.coeff f.order = 0 := hzero f.order hord_lt
        rw [← HahnSeries.leadingCoeff_eq] at hc0
        exact HahnSeries.leadingCoeff_ne_zero.mpr hf hc0
      have : (m : ℝ) ≤ (f.order : ℝ) := by exact_mod_cast hge
      linarith

/-- Private wrapper around `LaurentSeries (ZMod p)` carrying the exponential `NormedField` structure
without conflicting with Mathlib's `WithZero (Multiplicative ℤ)` valuation on `LaurentSeries`. -/
private structure ExpLaurent (p : ℕ) [Fact p.Prime] where
  val : LaurentSeries (ZMod p)

private def expLaurentEquiv : ExpLaurent p ≃ LaurentSeries (ZMod p) where
  toFun := ExpLaurent.val
  invFun := ExpLaurent.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFieldExpLaurent : Field (ExpLaurent p) :=
  (expLaurentEquiv p).field

private def expLaurentRingEquiv : ExpLaurent p ≃+* LaurentSeries (ZMod p) :=
  (expLaurentEquiv p).ringEquiv

private def valExpLaurent : Valuation (ExpLaurent p) ℝ≥0 :=
  (valLaurent p).comap (expLaurentRingEquiv p).toRingHom

private instance instValuedExpLaurent : Valued (ExpLaurent p) ℝ≥0 :=
  Valued.mk' (valExpLaurent p)

private instance instRankOneExpLaurent :
    Valuation.RankOne (Valued.v : Valuation (ExpLaurent p) ℝ≥0) where
  hom' := MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    refine ⟨⟨HahnSeries.single 1 1⟩, ?_, ?_⟩
    · change valLaurent p (HahnSeries.single 1 1) ≠ 0
      intro h0
      have hR := congrArg NNReal.toReal h0
      rw [valLaurent_single_one] at hR
      exact (Real.exp_pos _).ne' hR
    · change valLaurent p (HahnSeries.single 1 1) ≠ 1
      intro h1
      have hR := congrArg NNReal.toReal h1
      rw [valLaurent_single_one, NNReal.coe_one, Real.exp_eq_one_iff] at hR
      norm_num at hR

private instance instNormedFieldExpLaurent : NontriviallyNormedField (ExpLaurent p) :=
  Valued.toNontriviallyNormedField (ExpLaurent p) ℝ≥0

private instance instUltraExpLaurent : IsUltrametricDist (ExpLaurent p) :=
  ⟨fun x y z => by
    refine (Valuation.norm_add_le (Valued.v : Valuation (ExpLaurent p) ℝ≥0) (x - y) (y - z)).trans_eq' ?_
    simp only [sub_add_sub_cancel]; rfl⟩

private lemma norm_expLaurent_eq (x : ExpLaurent p) :
    ‖x‖ = (valLaurent p x.val : ℝ) := by
  rw [Valued.toNormedField.norm_def]
  exact congrArg NNReal.toReal
    (MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀ (f := (valExpLaurent p).toMonoidWithZeroHom) x)

/-- `ExpLaurent p` (i.e. `𝔽_p((t))` with the exponential `t`-adic norm) is complete. -/
private instance instCompleteSpaceExpLaurent : CompleteSpace (ExpLaurent p) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  rw [Metric.cauchySeq_iff] at hu
  -- Every coefficient `(u k).val.coeff n` is eventually constant:
  have hstab : ∀ n : ℤ, ∃ N : ℕ, ∀ k ≥ N, (u k).val.coeff n = (u N).val.coeff n := by
    intro n
    obtain ⟨N, hN⟩ := hu (Real.exp (-((n + 1 : ℤ) : ℝ))) (Real.exp_pos _)
    refine ⟨N, fun k hk => ?_⟩
    have hlt : ‖u k - u N‖ < Real.exp (-((n + 1 : ℤ) : ℝ)) := by
      simpa [dist_eq_norm] using hN k hk N le_rfl
    have hle : (valLaurent p ((u k).val - (u N).val) : ℝ) ≤ Real.exp (-((n + 1 : ℤ) : ℝ)) := by
      rw [norm_expLaurent_eq] at hlt; exact hlt.le
    have h0 := (valLaurent_le_exp_neg_iff p (n + 1)).mp hle n (by omega)
    rw [HahnSeries.coeff_sub] at h0
    exact sub_eq_zero.mp h0
  choose N_of hN_of using hstab
  -- Uniform lower bound on the support of the limit coefficients:
  obtain ⟨N₀, hN₀⟩ := hu (Real.exp (-(0 : ℝ))) (Real.exp_pos _)
  let M₀ : ℤ := min (u N₀).val.order 0
  have hsupp_ge : ∀ n : ℤ, n < M₀ → (u (N_of n)).val.coeff n = 0 := by
    intro n hn
    set k := max (N_of n) N₀
    rw [← hN_of n k (le_max_left _ _)]
    have hlt : ‖u k - u N₀‖ < Real.exp (-(0 : ℝ)) := by
      simpa [dist_eq_norm] using hN₀ k (le_max_right _ _) N₀ le_rfl
    rw [norm_expLaurent_eq] at hlt
    have hdiff0 : ((u k).val - (u N₀).val).coeff n = 0 :=
      (valLaurent_le_exp_neg_iff p 0).mp hlt.le n (lt_of_lt_of_le hn (min_le_right _ _))
    have hN₀0 : (u N₀).val.coeff n = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn (min_le_left _ _))
    rw [HahnSeries.coeff_sub, hN₀0, sub_zero] at hdiff0
    exact hdiff0
  have hIci_isPWO : (Set.Ici M₀).IsPWO := by
    have hwf : (Set.univ : Set ℕ).IsWF := by
      change WellFounded fun x y : (Set.univ : Set ℕ) => (x : ℕ) < (y : ℕ)
      exact InvImage.wf Subtype.val wellFounded_lt
    have himg : Set.Ici M₀ = (fun n : ℕ => M₀ + (n : ℤ)) '' Set.univ := by
      ext z; simp only [Set.mem_Ici, Set.mem_image, Set.mem_univ, true_and]
      exact ⟨fun hz => ⟨(z - M₀).toNat, by omega⟩, fun ⟨n, hn⟩ => by omega⟩
    rw [himg]
    exact hwf.isPWO.image_of_monotone (fun _ _ h => by omega)
  let limL : LaurentSeries (ZMod p) :=
    { coeff := fun n => (u (N_of n)).val.coeff n
      isPWO_support' := hIci_isPWO.mono fun n hn => by
        by_contra hlt
        rw [Set.mem_Ici] at hlt
        exact hn (hsupp_ge n (not_le.mp hlt)) }
  refine ⟨⟨limL⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m_nat, hm_nat⟩ := exists_nat_gt (-Real.log ε)
  set m : ℤ := (m_nat : ℤ) + 1
  have hexp_lt : Real.exp (-(m : ℝ)) < ε := by
    rw [← Real.exp_log hε, Real.exp_lt_exp]
    have : (m : ℝ) = (m_nat : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  obtain ⟨K₁, hK₁⟩ := hu (Real.exp (-(m : ℝ))) (Real.exp_pos _)
  refine ⟨K₁, fun k hk => ?_⟩
  rw [dist_eq_norm, norm_expLaurent_eq]
  have hle_m : (valLaurent p ((u k).val - limL) : ℝ) ≤ Real.exp (-(m : ℝ)) := by
    rw [valLaurent_le_exp_neg_iff]
    intro n hn
    rw [HahnSeries.coeff_sub]
    change (u k).val.coeff n - (u (N_of n)).val.coeff n = 0
    set r := max (N_of n) K₁
    rw [← hN_of n r (le_max_left _ _)]
    have hlt_kr : ‖u k - u r‖ < Real.exp (-(m : ℝ)) := by
      simpa [dist_eq_norm] using hK₁ k hk r (le_max_right _ _)
    rw [norm_expLaurent_eq] at hlt_kr
    exact (valLaurent_le_exp_neg_iff p m).mp hlt_kr.le n hn
  exact lt_of_le_of_lt hle_m hexp_lt

/-- `ValRing (valLaurent p)` is a Henselian local ring! -/
theorem henselian_valLaurent : HenselianLocalRing (ValRing (valLaurent p)) := by
  have hH : HenselianLocalRing (ValRing (valOfNorm (ExpLaurent p))) :=
    henselianLocalRing_of_complete_ultrametric (ExpLaurent p)
  have hval_eq : ∀ x : ExpLaurent p, valOfNorm (ExpLaurent p) x = valLaurent p x.val := fun x => by
    apply NNReal.coe_injective
    exact norm_expLaurent_eq p x
  let eVal : ValRing (valOfNorm (ExpLaurent p)) ≃+* ValRing (valLaurent p) :=
    { toFun := fun x => ⟨x.1.val, by
        change valLaurent p x.1.val ≤ 1
        rw [← hval_eq x.1]; exact x.2⟩
      invFun := fun y => ⟨⟨y.1⟩, by
        change valOfNorm (ExpLaurent p) ⟨y.1⟩ ≤ 1
        rw [hval_eq ⟨y.1⟩]; exact y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  refine HenselianLocalRing.mk fun f hf a₀ ha₀ hda₀ => ?_
  let f' : (ValRing (valOfNorm (ExpLaurent p)))[X] := f.map eVal.symm.toRingHom
  have hf'_monic : f'.Monic := hf.map _
  let a₀' := eVal.symm a₀
  have ha₀' : f'.eval a₀' ∈ IsLocalRing.maximalIdeal (ValRing (valOfNorm (ExpLaurent p))) := by
    have hmap_eval : f'.eval a₀' = eVal.symm (f.eval a₀) :=
      Polynomial.eval_map_apply eVal.symm.toRingHom a₀
    rw [hmap_eval, Valuation.mem_maximalIdeal_iff]
    rw [Valuation.mem_maximalIdeal_iff] at ha₀
    change valOfNorm (ExpLaurent p) ⟨(f.eval a₀).1⟩ < 1
    rw [hval_eq]; exact ha₀
  have hda₀' : IsUnit (f'.derivative.eval a₀') := by
    have hmap_deriv : f'.derivative.eval a₀' = eVal.symm (f.derivative.eval a₀) := by
      rw [show f'.derivative = f.derivative.map eVal.symm.toRingHom from
        Polynomial.derivative_map f eVal.symm.toRingHom]
      exact Polynomial.eval_map_apply eVal.symm.toRingHom a₀
    rw [hmap_deriv]
    exact hda₀.map eVal.symm.toRingHom
  obtain ⟨b', hb'_root, hb'_sub⟩ := hH.is_henselian f' hf'_monic a₀' ha₀' hda₀'
  refine ⟨eVal b', ?_, ?_⟩
  · have h1 := congrArg eVal hb'_root
    rw [map_zero] at h1
    have h2 : eVal (f'.eval b') = f.eval (eVal b') := by
      have hcomp := Polynomial.eval_map_apply eVal.toRingHom b' (p := f')
      rw [Polynomial.map_map] at hcomp
      have hid : eVal.toRingHom.comp eVal.symm.toRingHom = RingHom.id _ := by
        apply RingHom.ext; intro x; exact eVal.apply_symm_apply x
      rw [hid, Polynomial.map_id] at hcomp
      exact hcomp.symm
    exact h2.symm.trans h1
  · rw [Valuation.mem_maximalIdeal_iff] at hb'_sub ⊢
    have hsub_val : ((eVal b' - a₀ : ValRing (valLaurent p)) : LaurentSeries (ZMod p)) =
        ((b' - a₀' : ValRing (valOfNorm (ExpLaurent p))) : ExpLaurent p).val := rfl
    rw [hsub_val, ← hval_eq]
    exact hb'_sub

end BaseLaurentComplete

end UltrametricNewtonHensel

/-! ### Part 2: Concrete Field `F_0 = 𝔽_p((t))^{1/p^∞}` -/

section FieldF0

/-- Base Laurent series field `𝔽_p((t))`. -/
abbrev BaseLaurent (p : ℕ) [Fact p.Prime] : Type := LaurentSeries (ZMod p)

instance instCharPBaseLaurent (p : ℕ) [Fact p.Prime] : CharP (BaseLaurent p) p :=
  (RingHom.charP_iff_charP (HahnSeries.C (R := ZMod p) (Γ := ℤ)) p).mp inferInstance

/-- **Concrete `F_0 = 𝔽_p((t))^{1/p^∞}`** (`Type 0`): the perfect closure of `LaurentSeries (ZMod p)`. -/
abbrev F0 (p : ℕ) [Fact p.Prime] : Type := PerfectClosure (BaseLaurent p) p

/-- The canonical uniformizer `t ∈ F_0`. -/
def tF0 (p : ℕ) [Fact p.Prime] : F0 p :=
  PerfectClosure.of (BaseLaurent p) p (HahnSeries.single 1 1)

/-- The canonical `p^m`-th root `t^{1/p^m} ∈ F_0` of `t`. -/
def tRootF0 (p : ℕ) [Fact p.Prime] (m : ℕ) : F0 p :=
  PerfectClosure.mk (BaseLaurent p) p (m, HahnSeries.single 1 1)

theorem tRootF0_pow (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (tRootF0 p m) ^ (p ^ m) = tF0 p := by
  have h1 : (frobenius (F0 p) p)^[m] (tRootF0 p m) = tF0 p := by
    simp [tRootF0, tF0]
  have hiter : ∀ (k : ℕ) (x : F0 p), (frobenius (F0 p) p)^[k] x = x ^ (p ^ k) := fun k x => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, frobenius_def, ← pow_mul, pow_succ]
  rw [← hiter m (tRootF0 p m), h1]

/-- Helper: `x ^ p` in `BaseLaurent p` scales order by `p`. -/
private lemma baseLaurent_order_pow_p (p : ℕ) [hp : Fact p.Prime]
    {x : BaseLaurent p} (hx : x ≠ 0) :
    (x ^ p).order = (p : ℤ) * x.order := by
  have hnat : ∀ n : ℕ, (x ^ n).order = (n : ℤ) * x.order := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, HahnSeries.order_mul (pow_ne_zero n hx) hx, ih]
      push_cast; ring
  exact hnat p

/-- Helper: iterated Frobenius `(frobenius)^[k] x = x ^ (p^k)` on any char-`p` ring. -/
private lemma iterate_frobenius_eq_pow {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (k : ℕ) (x : R) :
    (frobenius R p)^[k] x = x ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, frobenius_def, ← pow_mul, pow_succ]

/-- Canonical ring embedding `𝔽_p((t)) →+* F_0` sending `X ↦ t^{1/p^m}` (`x ↦ mk (m, x)`). -/
def embLaurentF0 (p : ℕ) [Fact p.Prime] (m : ℕ) : BaseLaurent p →+* F0 p where
  toFun x := PerfectClosure.mk (BaseLaurent p) p (m, x)
  map_one' := by
    have h1 := PerfectClosure.one_def (BaseLaurent p) p
    rw [h1, PerfectClosure.eq_iff]
    simp
  map_mul' x y := by
    rw [PerfectClosure.mk_mul_mk]
    dsimp only
    rw [PerfectClosure.eq_iff]
    dsimp only
    simp only [iterate_frobenius_eq_pow, mul_pow, ← pow_mul]
    congr 1 <;> ring_nf
  map_zero' := PerfectClosure.mk_zero_right (BaseLaurent p) p m
  map_add' x y := by
    rw [PerfectClosure.mk_add_mk]
    dsimp only
    rw [PerfectClosure.eq_iff]
    dsimp only
    simp only [iterate_frobenius_eq_pow]
    have hpow : (x ^ p ^ m + y ^ p ^ m) ^ p ^ m = (x + y) ^ (p ^ (m + m)) := by
      have : ExpChar (BaseLaurent p) p := .prime Fact.out
      rw [add_pow_expChar_pow, ← pow_mul, ← pow_mul, ← pow_add, add_pow_expChar_pow]
    exact hpow.symm

@[simp]
theorem embLaurentF0_apply (p : ℕ) [Fact p.Prime] (m : ℕ) (x : BaseLaurent p) :
    embLaurentF0 p m x = PerfectClosure.mk (BaseLaurent p) p (m, x) := rfl

theorem embLaurentF0_single_one (p : ℕ) [Fact p.Prime] (m : ℕ) :
    embLaurentF0 p m (HahnSeries.single 1 1) = tRootF0 p m := rfl

theorem embLaurentF0_pow (p : ℕ) [Fact p.Prime] (m : ℕ) (x : BaseLaurent p) :
    (embLaurentF0 p m x) ^ (p ^ m) = PerfectClosure.of (BaseLaurent p) p x := by
  rw [embLaurentF0_apply, ← iterate_frobenius_eq_pow p m]
  exact PerfectClosure.iterate_frobenius_mk (BaseLaurent p) p m x

theorem embLaurentF0_step (p : ℕ) [Fact p.Prime] (m : ℕ) (x : BaseLaurent p) :
    embLaurentF0 p m x = embLaurentF0 p (m + 1) (x ^ p) := by
  simp only [embLaurentF0_apply, PerfectClosure.eq_iff, iterate_frobenius_eq_pow]
  rw [← pow_mul, pow_succ']

theorem embLaurentF0_le (p : ℕ) [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n) (x : BaseLaurent p) :
    embLaurentF0 p m x = embLaurentF0 p n (x ^ (p ^ (n - m))) := by
  simp only [embLaurentF0_apply, PerfectClosure.eq_iff, iterate_frobenius_eq_pow]
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hmn]

/-- The `m`-th subfield `𝔽_p((t^{1/p^m})) ⊆ F_0`. -/
def subLaurentF0 (p : ℕ) [Fact p.Prime] (m : ℕ) : Subfield (F0 p) :=
  (embLaurentF0 p m).fieldRange

/-- The canonical exponential `ℝ≥0`-valuation `valF0 p` on `F_0 = 𝔽_p((t))^{1/p^∞}`,
characterized by `valF0 p (mk (m, x)) = exp(-x.order / p^m)` for `x ≠ 0`. -/
def valF0 (p : ℕ) [hp : Fact p.Prime] : Valuation (F0 p) ℝ≥0 := by
  let f : ℕ × BaseLaurent p → ℝ≥0 := fun mx =>
    open Classical in
    if mx.2 = 0 then 0 else ⟨Real.exp (-(mx.2.order : ℝ) / (p : ℝ) ^ mx.1), (Real.exp_pos _).le⟩
  have hf_sound : ∀ x y : ℕ × BaseLaurent p, PerfectClosure.R (BaseLaurent p) p x y → f x = f y := by
    rintro _ _ ⟨m, a⟩
    dsimp only [f]
    by_cases ha : a = 0
    · subst ha
      have h0 : frobenius (BaseLaurent p) p 0 = 0 := map_zero _
      simp [h0]
    · have hfa : frobenius (BaseLaurent p) p a ≠ 0 := by
        rw [frobenius_def]; exact pow_ne_zero p ha
      simp only [ha, hfa, ↓reduceIte]
      apply NNReal.coe_injective
      change Real.exp (-(a.order : ℝ) / (p : ℝ) ^ m) =
        Real.exp (-((frobenius (BaseLaurent p) p a).order : ℝ) / (p : ℝ) ^ (m + 1))
      rw [frobenius_def, baseLaurent_order_pow_p p ha]
      congr 1
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      push_cast
      rw [pow_succ]
      field_simp
  let toFun : F0 p → ℝ≥0 := fun z => PerfectClosure.liftOn z f hf_sound
  have htoFun_mk : ∀ (m : ℕ) (a : BaseLaurent p),
      toFun (PerfectClosure.mk (BaseLaurent p) p (m, a)) = f (m, a) := fun m a =>
    PerfectClosure.liftOn_mk f hf_sound (m, a)
  exact
    { toFun := toFun
      map_zero' := by
        rw [PerfectClosure.zero_def, htoFun_mk]
        simp [f]
      map_one' := by
        rw [PerfectClosure.one_def, htoFun_mk]
        have h1 : (1 : BaseLaurent p) ≠ 0 := one_ne_zero
        simp only [f, h1, ↓reduceIte]
        apply NNReal.coe_injective
        simp only [HahnSeries.order_one, Int.cast_zero, neg_zero, zero_div, Real.exp_zero,
          NNReal.coe_one]
        rfl
      map_mul' := fun x y => by
        refine PerfectClosure.induction_on x fun ⟨m, a⟩ =>
          PerfectClosure.induction_on y fun ⟨n, b⟩ => ?_
        set N := max m n
        have hx : PerfectClosure.mk (BaseLaurent p) p (m, a) =
            embLaurentF0 p N (a ^ (p ^ (N - m))) := embLaurentF0_le p (le_max_left m n) a
        have hy : PerfectClosure.mk (BaseLaurent p) p (n, b) =
            embLaurentF0 p N (b ^ (p ^ (N - n))) := embLaurentF0_le p (le_max_right m n) b
        rw [hx, hy, ← map_mul, embLaurentF0_apply, embLaurentF0_apply, embLaurentF0_apply,
          htoFun_mk, htoFun_mk, htoFun_mk]
        set a' := a ^ (p ^ (N - m))
        set b' := b ^ (p ^ (N - n))
        by_cases ha' : a' = 0
        · simp [f, ha']
        · by_cases hb' : b' = 0
          · simp [f, hb']
          · have hab' : a' * b' ≠ 0 := mul_ne_zero ha' hb'
            simp only [f, ha', hb', hab', ↓reduceIte]
            apply NNReal.coe_injective
            change Real.exp (-((a' * b').order : ℝ) / (p : ℝ) ^ N) =
              Real.exp (-(a'.order : ℝ) / (p : ℝ) ^ N) *
              Real.exp (-(b'.order : ℝ) / (p : ℝ) ^ N)
            rw [HahnSeries.order_mul ha' hb', Int.cast_add, ← Real.exp_add]
            congr 1; ring
      map_add_le_max' := fun x y => by
        refine PerfectClosure.induction_on x fun ⟨m, a⟩ =>
          PerfectClosure.induction_on y fun ⟨n, b⟩ => ?_
        set N := max m n
        have hx : PerfectClosure.mk (BaseLaurent p) p (m, a) =
            embLaurentF0 p N (a ^ (p ^ (N - m))) := embLaurentF0_le p (le_max_left m n) a
        have hy : PerfectClosure.mk (BaseLaurent p) p (n, b) =
            embLaurentF0 p N (b ^ (p ^ (N - n))) := embLaurentF0_le p (le_max_right m n) b
        rw [hx, hy, ← map_add, embLaurentF0_apply, embLaurentF0_apply, embLaurentF0_apply,
          htoFun_mk, htoFun_mk, htoFun_mk]
        set a' := a ^ (p ^ (N - m))
        set b' := b ^ (p ^ (N - n))
        by_cases ha' : a' = 0
        · simp [f, ha']
        · by_cases hb' : b' = 0
          · simp [f, hb']
          · by_cases hab' : a' + b' = 0
            · simp [f, hab']
            · simp only [f, ha', hb', hab', ↓reduceIte]
              change Real.exp (-((a' + b').order : ℝ) / (p : ℝ) ^ N) ≤
                max (Real.exp (-(a'.order : ℝ) / (p : ℝ) ^ N))
                    (Real.exp (-(b'.order : ℝ) / (p : ℝ) ^ N))
              have hpN : (0 : ℝ) < (p : ℝ) ^ N :=
                pow_pos (by exact_mod_cast hp.out.pos) N
              have hmin : min a'.order b'.order ≤ (a' + b').order := by
                have htop := HahnSeries.min_orderTop_le_orderTop_add (x := a') (y := b')
                rw [← HahnSeries.order_eq_orderTop_of_ne_zero ha',
                    ← HahnSeries.order_eq_orderTop_of_ne_zero hb',
                    ← HahnSeries.order_eq_orderTop_of_ne_zero hab',
                    ← WithTop.coe_min, WithTop.coe_le_coe] at htop
                exact htop
              rcases le_total a'.order b'.order with hle | hle
              · rw [min_eq_left hle] at hmin
                refine le_trans (Real.exp_le_exp.mpr ?_) (le_max_left _ _)
                have hR : (a'.order : ℝ) ≤ ((a' + b').order : ℝ) := by exact_mod_cast hmin
                exact div_le_div_of_nonneg_right (by linarith) hpN.le
              · rw [min_eq_right hle] at hmin
                refine le_trans (Real.exp_le_exp.mpr ?_) (le_max_right _ _)
                have hR : (b'.order : ℝ) ≤ ((a' + b').order : ℝ) := by exact_mod_cast hmin
                exact div_le_div_of_nonneg_right (by linarith) hpN.le }

theorem valF0_embLaurentF0_of_ne_zero (p : ℕ) [Fact p.Prime] (m : ℕ)
    {a : BaseLaurent p} (ha : a ≠ 0) :
    (valF0 p (embLaurentF0 p m a) : ℝ) = Real.exp (-(a.order : ℝ) / (p : ℝ) ^ m) := by
  change ((PerfectClosure.liftOn (PerfectClosure.mk (BaseLaurent p) p (m, a)) _ _ : ℝ≥0) : ℝ) = _
  rw [PerfectClosure.liftOn_mk]
  simp only [ha, ↓reduceIte]
  rfl

theorem valF0_tRootF0 (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (valF0 p (tRootF0 p m) : ℝ) = Real.exp (-(1 : ℝ) / (p : ℝ) ^ m) := by
  have hne : (HahnSeries.single 1 (1 : ZMod p) : BaseLaurent p) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  rw [← embLaurentF0_single_one, valF0_embLaurentF0_of_ne_zero p m hne]
  have hord : (HahnSeries.single 1 (1 : ZMod p) : BaseLaurent p).order = 1 := by
    have htop := HahnSeries.orderTop_single (a := (1 : ℤ)) (one_ne_zero : (1 : ZMod p) ≠ 0)
    exact WithTop.coe_injective
      ((HahnSeries.order_eq_orderTop_of_ne_zero hne).trans htop)
  rw [hord]; norm_num

theorem valF0_tF0 (p : ℕ) [Fact p.Prime] :
    (valF0 p (tF0 p) : ℝ) = Real.exp (-1) := by
  have h := valF0_tRootF0 p 0
  have ht0 : tRootF0 p 0 = tF0 p := by simpa using tRootF0_pow p 0
  rw [ht0] at h
  simpa using h

theorem valF0_embLaurentF0_le_one_iff (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (a : BaseLaurent p) :
    valF0 p (embLaurentF0 p m a) ≤ 1 ↔ valLaurent p a ≤ 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · change (valF0 p (embLaurentF0 p m a) : ℝ) ≤ 1 ↔ (valLaurent p a : ℝ) ≤ 1
    rw [valF0_embLaurentF0_of_ne_zero p m ha, valLaurent_apply_of_ne_zero p ha,
      Real.exp_le_one_iff, Real.exp_le_one_iff]
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast hp.out.pos) m
    rw [div_nonpos_iff]
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · linarith
      · exact h1
    · intro h1; exact Or.inr ⟨h1, hp_pos.le⟩

theorem valF0_embLaurentF0_lt_one_iff (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (a : BaseLaurent p) :
    valF0 p (embLaurentF0 p m a) < 1 ↔ valLaurent p a < 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · change (valF0 p (embLaurentF0 p m a) : ℝ) < 1 ↔ (valLaurent p a : ℝ) < 1
    rw [valF0_embLaurentF0_of_ne_zero p m ha, valLaurent_apply_of_ne_zero p ha,
      Real.exp_lt_one_iff, Real.exp_lt_one_iff]
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast hp.out.pos) m
    exact div_neg_iff.trans ⟨fun h => h.elim (fun ⟨_, h2⟩ => absurd h2 (not_lt.mpr hp_pos.le)) And.left,
      fun h => Or.inr ⟨h, hp_pos⟩⟩

instance instValuedF0 (p : ℕ) [Fact p.Prime] : Valued (F0 p) ℝ≥0 :=
  Valued.mk' (valF0 p)

instance instRankOneF0 (p : ℕ) [Fact p.Prime] :
    Valuation.RankOne (Valued.v : Valuation (F0 p) ℝ≥0) where
  hom' := MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    refine ⟨tF0 p, ?_, ?_⟩
    · change valF0 p (tF0 p) ≠ 0
      intro h0
      have hR := congrArg NNReal.toReal h0
      rw [valF0_tF0] at hR
      exact (Real.exp_pos _).ne' hR
    · change valF0 p (tF0 p) ≠ 1
      intro h1
      have hR := congrArg NNReal.toReal h1
      rw [valF0_tF0, NNReal.coe_one, Real.exp_eq_one_iff] at hR
      norm_num at hR

instance instNontriviallyNormedFieldF0 (p : ℕ) [Fact p.Prime] :
    NontriviallyNormedField (F0 p) :=
  Valued.toNontriviallyNormedField (F0 p) ℝ≥0

instance instUltraF0 (p : ℕ) [Fact p.Prime] : IsUltrametricDist (F0 p) :=
  ⟨fun x y z => by
    refine (Valuation.norm_add_le (Valued.v : Valuation (F0 p) ℝ≥0) (x - y) (y - z)).trans_eq' ?_
    simp only [sub_add_sub_cancel]; rfl⟩

@[simp]
theorem norm_F0_eq_val (p : ℕ) [Fact p.Prime] (x : F0 p) :
    ‖x‖ = (valF0 p x : ℝ) := by
  rw [Valued.toNormedField.norm_def]
  exact congrArg NNReal.toReal
    (MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀ (f := (valF0 p).toMonoidWithZeroHom) x)

theorem valOfNorm_F0_eq (p : ℕ) [Fact p.Prime] :
    valOfNorm (F0 p) = valF0 p := by
  ext x; exact norm_F0_eq_val p x

theorem norm_tF0 (p : ℕ) [Fact p.Prime] : ‖tF0 p‖ = Real.exp (-1) :=
  (norm_F0_eq_val p _).trans (valF0_tF0 p)

theorem norm_tRootF0 (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ‖tRootF0 p m‖ = Real.exp (-(1 : ℝ) / (p : ℝ) ^ m) :=
  (norm_F0_eq_val p _).trans (valF0_tRootF0 p m)

theorem tF0_ne_zero (p : ℕ) [Fact p.Prime] : tF0 p ≠ 0 := by
  intro h0
  have := congrArg (fun z : F0 p => ‖z‖) h0
  rw [norm_tF0, norm_zero] at this
  exact (Real.exp_pos _).ne' this

theorem tF0_mem_valRing (p : ℕ) [Fact p.Prime] : tF0 p ∈ ValRing (valF0 p) := by
  change (valF0 p (tF0 p) : ℝ) ≤ 1
  rw [valF0_tF0, Real.exp_le_one_iff]; norm_num

theorem valF0_tF0_lt_one (p : ℕ) [Fact p.Prime] : valF0 p (tF0 p) < 1 := by
  change (valF0 p (tF0 p) : ℝ) < 1
  rw [valF0_tF0, Real.exp_lt_one_iff]; norm_num

/-- Every element of `F_0` has norm `0` or `exp(-d / p^m)` for `d : ℤ, m : ℕ` (`Γ_{F_0} = ℤ[1/p]`). -/
theorem valF0_eq_exp_dyadic (p : ℕ) [Fact p.Prime] {x : F0 p} (hx : x ≠ 0) :
    ∃ (d : ℤ) (m : ℕ), ‖x‖ = Real.exp (-(d : ℝ) / (p : ℝ) ^ m) := by
  refine PerfectClosure.induction_on x (fun ⟨m, a⟩ hne => ?_) hx
  have ha : a ≠ 0 := fun h0 => hne (by rw [h0]; exact PerfectClosure.mk_zero_right _ _ m)
  refine ⟨a.order, m, ?_⟩
  rw [norm_F0_eq_val]
  exact valF0_embLaurentF0_of_ne_zero p m ha

/-- The residue field of `F_0` is canonically isomorphic to `ZMod p`. -/
def resField_F0_equiv (p : ℕ) [Fact p.Prime] : ResField (valF0 p) ≃+* ZMod p := by
  haveI : CharP (ResField (valF0 p)) p := charP_resField (p := p) (valF0 p)
  let φ : ZMod p →+* ResField (valF0 p) := ZMod.castHom (dvd_refl p) (ResField (valF0 p))
  have hsurj : Function.Surjective φ := by
    intro r
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨⟨m, a⟩, hx⟩ := PerfectClosure.mk_surjective (BaseLaurent p) p x.1
    have hx_le : valF0 p (embLaurentF0 p m a) ≤ 1 := by
      rw [embLaurentF0_apply, hx]; exact x.2
    have ha_le : valLaurent p a ≤ 1 := (valF0_embLaurentF0_le_one_iff p m a).mp hx_le
    let c : ZMod p := a.coeff 0
    refine ⟨c, ?_⟩
    have hcast_elem : ZMod.castHom (dvd_refl p) (F0 p) c = embLaurentF0 p m (HahnSeries.single 0 c) := by
      have hhom : ZMod.castHom (dvd_refl p) (F0 p) =
          (embLaurentF0 p m).comp (HahnSeries.C (R := ZMod p) (Γ := ℤ)) := Subsingleton.elim _ _
      exact RingHom.congr_fun hhom c
    have hc_mem : (ZMod.castHom (dvd_refl p) (F0 p) c) ∈ ValRing (valF0 p) := by
      rw [hcast_elem]
      change valF0 p (embLaurentF0 p m (HahnSeries.single 0 c)) ≤ 1
      rw [valF0_embLaurentF0_le_one_iff]
      change (valLaurent p (HahnSeries.single 0 c) : ℝ) ≤ 1
      rw [show (1 : ℝ) = Real.exp (-(0 : ℤ)) by simp, valLaurent_le_exp_neg_iff]
      intro n hn; exact HahnSeries.coeff_single_of_ne (ne_of_lt hn)
    have hφ_eq : φ c = resMap (valF0 p) ⟨ZMod.castHom (dvd_refl p) (F0 p) c, hc_mem⟩ := by
      have _ : CharP (ValRing (valF0 p)) p := charP_valRing (p := p) (valF0 p)
      let ψ : ZMod p →+* ValRing (valF0 p) := ZMod.castHom (dvd_refl p) (ValRing (valF0 p))
      have h1 : φ = (resMap (valF0 p)).comp ψ := Subsingleton.elim _ _
      have h2 : ZMod.castHom (dvd_refl p) (F0 p) = (ValRing (valF0 p)).subtype.comp ψ :=
        Subsingleton.elim _ _
      rw [RingHom.congr_fun h1 c, RingHom.comp_apply]
      exact congrArg (resMap (valF0 p)) (Subtype.ext (RingHom.congr_fun h2 c).symm)
    rw [hφ_eq]
    change resMap (valF0 p) _ = resMap (valF0 p) x
    rw [← sub_eq_zero, ← map_sub, resMap_eq_zero_iff]
    have hdiff_eq : ((⟨ZMod.castHom (dvd_refl p) (F0 p) c, hc_mem⟩ - x : ValRing (valF0 p)) : F0 p) =
        embLaurentF0 p m (HahnSeries.single 0 c - a) := by
      change ZMod.castHom (dvd_refl p) (F0 p) c - x.1 = _
      rw [hcast_elem, ← hx, ← embLaurentF0_apply, map_sub]
    rw [hdiff_eq, valF0_embLaurentF0_lt_one_iff]
    have hle1 : (valLaurent p (HahnSeries.single 0 c - a) : ℝ) ≤ Real.exp (-(1 : ℤ)) := by
      rw [valLaurent_le_exp_neg_iff]
      intro n hn
      rw [HahnSeries.coeff_sub]
      by_cases hn0 : n = 0
      · subst hn0; simp [c]
      · have hn_neg : n < 0 := by omega
        have ha0 : a.coeff n = 0 :=
          (valLaurent_le_exp_neg_iff p 0).mp (by simpa using ha_le) n hn_neg
        rw [HahnSeries.coeff_single_of_ne hn0, ha0, sub_self]
    change (valLaurent p (HahnSeries.single 0 c - a) : ℝ) < 1
    exact lt_of_le_of_lt hle1 (by rw [Real.exp_lt_one_iff]; norm_num)
  exact (RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩).symm

theorem resField_F0_pow_p (p : ℕ) [Fact p.Prime] (r : ResField (valF0 p)) : r ^ p = r := by
  let e := resField_F0_equiv p
  apply e.injective
  rw [map_pow, ZMod.pow_card]

/-- **`F_0` is Henselian**: proved via descent to `ValRing (valLaurent p)`! -/
instance henselian_F0 (p : ℕ) [hp : Fact p.Prime] :
    HenselianLocalRing (ValRing (valF0 p)) := by
  classical
  have hHL : HenselianLocalRing (ValRing (valLaurent p)) := henselian_valLaurent p
  refine HenselianLocalRing.mk fun f hf a₀ ha₀ hda₀ => ?_
  -- Every coefficient of `f` and `a₀` lies in `embLaurentF0 p m` for a single `m : ℕ`!
  have hex_m : ∀ z : F0 p, ∃ m : ℕ, ∃ a : BaseLaurent p, z = embLaurentF0 p m a := fun z => by
    obtain ⟨⟨m, a⟩, hma⟩ := PerfectClosure.mk_surjective (BaseLaurent p) p z
    exact ⟨m, a, hma.symm⟩
  let S : Finset (F0 p) := insert a₀.1 ((Finset.range (f.natDegree + 1)).image fun i => (f.coeff i).1)
  choose m_of a_of hma_of using hex_m
  let M : ℕ := S.sup m_of
  let ι : ValRing (valLaurent p) →+* ValRing (valF0 p) :=
    { toFun := fun x => ⟨embLaurentF0 p M x.1,
        (valF0_embLaurentF0_le_one_iff p M x.1).mpr x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  have hι_inj : Function.Injective ι := fun x y hxy =>
    Subtype.ext ((embLaurentF0 p M).injective (congrArg Subtype.val hxy))
  have hmem_range : ∀ z : ValRing (valF0 p), z.1 ∈ S → ∃ y : ValRing (valLaurent p), ι y = z := by
    intro z hz
    have hle : m_of z.1 ≤ M := Finset.le_sup hz
    let a' : BaseLaurent p := (a_of z.1) ^ (p ^ (M - m_of z.1))
    have hz_eq : z.1 = embLaurentF0 p M a' := by
      rw [hma_of z.1]; exact embLaurentF0_le p hle (a_of z.1)
    have ha'_mem : a' ∈ ValRing (valLaurent p) :=
      (valF0_embLaurentF0_le_one_iff p M a').mp (hz_eq ▸ z.2)
    exact ⟨⟨a', ha'_mem⟩, Subtype.ext hz_eq.symm⟩
  obtain ⟨b₀, hb₀⟩ := hmem_range a₀ (Finset.mem_insert_self _ _)
  have hcoeff_pull : ∀ i : ℕ, ∃ c : ValRing (valLaurent p), ι c = f.coeff i := fun i => by
    by_cases hi : i < f.natDegree + 1
    · exact hmem_range (f.coeff i)
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
    · have h0 : f.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      exact ⟨0, by rw [map_zero, h0]⟩
  choose c_pull hc_pull using hcoeff_pull
  let g : (ValRing (valLaurent p))[X] :=
    ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.monomial i (c_pull i)
  have hg_map : g.map ι = f := by
    have hg_coeff : ∀ i : ℕ, g.coeff i =
        ∑ j ∈ Finset.range (f.natDegree + 1), (Polynomial.monomial j (c_pull j)).coeff i := fun i => by
      change (Polynomial.lcoeff (ValRing (valLaurent p)) i) g = _
      rw [map_sum]; rfl
    ext i
    rw [Polynomial.coeff_map, hg_coeff i]
    by_cases hi : i < f.natDegree + 1
    · rw [Finset.sum_eq_single i]
      · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same, hc_pull i]
      · intro j _ hji; rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hji.symm]
      · intro hni; exact (hni (Finset.mem_range.mpr hi)).elim
    · have h0 : ∀ j ∈ Finset.range (f.natDegree + 1),
          (Polynomial.monomial j (c_pull j)).coeff i = 0 := fun j hj => by
        rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by have := Finset.mem_range.mp hj; omega)]
      rw [Finset.sum_eq_zero h0, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hg_monic : g.Monic := by
    have hdeg : g.natDegree = f.natDegree := by
      rw [← hg_map, Polynomial.natDegree_map_eq_of_injective hι_inj]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply hι_inj
    rw [map_one, ← Polynomial.coeff_map, hg_map]
    exact hf.leadingCoeff
  have hb₀_max : g.eval b₀ ∈ IsLocalRing.maximalIdeal (ValRing (valLaurent p)) := by
    rw [Valuation.mem_maximalIdeal_iff, ← valF0_embLaurentF0_lt_one_iff p M]
    have hev : (ι (g.eval b₀) : F0 p) = ((f.eval a₀ : ValRing (valF0 p)) : F0 p) := by
      apply congrArg Subtype.val
      rw [← hb₀, ← hg_map, Polynomial.eval_map_apply]
    change valF0 p (ι (g.eval b₀) : F0 p) < 1
    rw [hev]
    exact (Valuation.mem_maximalIdeal_iff _ _).mp ha₀
  have hdb₀_unit : IsUnit (g.derivative.eval b₀) := by
    rw [← IsLocalRing.notMem_maximalIdeal, Valuation.mem_maximalIdeal_iff,
      ← valF0_embLaurentF0_lt_one_iff p M]
    have hdev : (ι (g.derivative.eval b₀) : F0 p) = ((f.derivative.eval a₀ : ValRing (valF0 p)) : F0 p) := by
      apply congrArg Subtype.val
      rw [← hb₀, ← hg_map, Polynomial.derivative_map, Polynomial.eval_map_apply]
    change ¬ valF0 p (ι (g.derivative.eval b₀) : F0 p) < 1
    rw [hdev, ← Valuation.mem_maximalIdeal_iff, IsLocalRing.notMem_maximalIdeal]
    exact hda₀
  obtain ⟨b, hb_root, hb_sub⟩ := hHL.is_henselian g hg_monic b₀ hb₀_max hdb₀_unit
  refine ⟨ι b, ?_, ?_⟩
  · rw [Polynomial.IsRoot.def, ← hg_map, Polynomial.eval_map_apply, hb_root, map_zero]
  · rw [← hb₀, ← map_sub, Valuation.mem_maximalIdeal_iff]
    change valF0 p (embLaurentF0 p M (b - b₀).1) < 1
    rw [valF0_embLaurentF0_lt_one_iff]
    exact (Valuation.mem_maximalIdeal_iff _ _).mp hb_sub

/-- `(G2)` coset axiom for `F_0`: for every prime `ℓ ≠ p` and `x ≠ 0`, `v(x / (t^i * y^ℓ)) = 1`. -/
theorem F0_G2_coset (p : ℕ) [hp : Fact p.Prime] :
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
      ∀ x : F0 p, x ≠ 0 → ∃ i < ℓ, ∃ y : F0 p, y ≠ 0 ∧ valF0 p (x / (tF0 p ^ i * y ^ ℓ)) = 1 := by
  intro ℓ hℓp hℓne x hx
  obtain ⟨d, m, hxm⟩ := valF0_eq_exp_dyadic p hx
  have hcop : Nat.Coprime (p ^ m) ℓ :=
    ((hp.out.coprime_iff_not_dvd.mpr fun hdvd =>
      hℓne ((Nat.prime_dvd_prime_iff_eq hp.out hℓp).mp hdvd).symm).pow_left m)
  have hcopZ : IsCoprime ((p ^ m : ℕ) : ℤ) (ℓ : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcop
  obtain ⟨u, v, huv⟩ := hcopZ
  let iZ : ℤ := (d * u) % (ℓ : ℤ)
  have hℓpos : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast hℓp.pos
  have hiZ_nonneg : 0 ≤ iZ := Int.emod_nonneg _ hℓpos.ne'
  have hiZ_lt : iZ < (ℓ : ℤ) := Int.emod_lt_of_pos _ hℓpos
  let i : ℕ := iZ.toNat
  have hi_lt : i < ℓ := by omega
  have hi_cast : (i : ℤ) = iZ := Int.toNat_of_nonneg hiZ_nonneg
  have hdvd : (ℓ : ℤ) ∣ d - (i : ℤ) * ((p ^ m : ℕ) : ℤ) := by
    have hdiv_eq : (ℓ : ℤ) * (d * u / (ℓ : ℤ)) + iZ = d * u := Int.mul_ediv_add_emod (d * u) (ℓ : ℤ)
    refine ⟨d * v + (d * u / (ℓ : ℤ)) * ((p ^ m : ℕ) : ℤ), ?_⟩
    rw [hi_cast]
    have hsub_eq : d * u - iZ = (ℓ : ℤ) * (d * u / (ℓ : ℤ)) := by linarith
    calc d - iZ * ((p ^ m : ℕ) : ℤ)
        = d * 1 - iZ * ((p ^ m : ℕ) : ℤ) := by ring
      _ = d * (u * ((p ^ m : ℕ) : ℤ) + v * (ℓ : ℤ)) - iZ * ((p ^ m : ℕ) : ℤ) := by rw [huv]
      _ = d * v * (ℓ : ℤ) + (d * u - iZ) * ((p ^ m : ℕ) : ℤ) := by ring
      _ = d * v * (ℓ : ℤ) + ((ℓ : ℤ) * (d * u / (ℓ : ℤ))) * ((p ^ m : ℕ) : ℤ) := by rw [hsub_eq]
      _ = (ℓ : ℤ) * (d * v + (d * u / (ℓ : ℤ)) * ((p ^ m : ℕ) : ℤ)) := by ring
  obtain ⟨q, hq⟩ := hdvd
  let y : F0 p := (tRootF0 p m) ^ q
  have htRoot_ne : tRootF0 p m ≠ 0 := by
    intro h0
    have := congrArg (fun z : F0 p => ‖z‖) h0
    rw [norm_tRootF0, norm_zero] at this
    exact (Real.exp_pos _).ne' this
  have hy_ne : y ≠ 0 := zpow_ne_zero q htRoot_ne
  refine ⟨i, hi_lt, y, hy_ne, ?_⟩
  apply NNReal.coe_injective
  rw [NNReal.coe_one, ← norm_F0_eq_val]
  have hy_norm : ‖y‖ = Real.exp (-(q : ℝ) / (p : ℝ) ^ m) := by
    change ‖(tRootF0 p m) ^ q‖ = _
    rw [norm_zpow, norm_tRootF0]
    cases q with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    | negSucc n =>
      rw [zpow_negSucc, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; push_cast; ring
  have hden_norm : ‖tF0 p ^ i * y ^ ℓ‖ = Real.exp (-(d : ℝ) / (p : ℝ) ^ m) := by
    rw [norm_mul, norm_pow, norm_pow, norm_tF0, hy_norm, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add]
    congr 1
    have hqR : (d : ℝ) - (i : ℝ) * (p : ℝ) ^ m = (ℓ : ℝ) * (q : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) hq
      push_cast at this
      exact this
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast hp.out.pos) m
    field_simp
    linarith
  rw [norm_div, hxm, hden_norm, div_self (Real.exp_pos _).ne']

/-- `(G2)` non-power axiom for `F_0`: for every prime `ℓ ≠ p` and `y ≠ 0`, `v(t / y^ℓ) ≠ 1`. -/
theorem F0_G2_nonpow (p : ℕ) [hp : Fact p.Prime] :
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
      ∀ y : F0 p, y ≠ 0 → valF0 p (tF0 p / y ^ ℓ) ≠ 1 := by
  intro ℓ hℓp hℓne y hy h1
  obtain ⟨q, m, hym⟩ := valF0_eq_exp_dyadic p hy
  have hR : ‖tF0 p / y ^ ℓ‖ = 1 := by
    rw [norm_F0_eq_val, h1, NNReal.coe_one]
  rw [norm_div, norm_pow, norm_tF0, hym, ← Real.exp_nat_mul] at hR
  have heq : Real.exp (-1) = Real.exp ((ℓ : ℝ) * (-(q : ℝ) / (p : ℝ) ^ m)) :=
    (div_eq_one_iff_eq (Real.exp_pos _).ne').mp hR
  have hexp := Real.exp_injective heq
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast hp.out.pos) m
  have hmulR : ((p ^ m : ℕ) : ℝ) = ((ℓ : ℤ) * q : ℝ) := by
    have : -1 * (p : ℝ) ^ m = (ℓ : ℝ) * -(q : ℝ) := by
      have := congrArg (· * (p : ℝ) ^ m) hexp
      field_simp at this
      linarith
    push_cast; linarith
  have hmulZ : ((p ^ m : ℕ) : ℤ) = (ℓ : ℤ) * q := by exact_mod_cast hmulR
  have hdvdZ : (ℓ : ℤ) ∣ ((p ^ m : ℕ) : ℤ) := ⟨q, hmulZ⟩
  have hdvd : ℓ ∣ p ^ m := Int.ofNat_dvd.mp hdvdZ
  have hℓ_dvd_p : ℓ ∣ p := hℓp.dvd_of_dvd_pow hdvd
  exact hℓne ((Nat.prime_dvd_prime_iff_eq hℓp hp.out).mp hℓ_dvd_p)

/-- Additive value-group characterization of `F_0`:
`{-log ‖x‖ | x ∈ F_0ˣ} = ℤ[1/p] ⊆ ℝ`. -/
theorem F0_addVal_range_eq_dyadic (p : ℕ) [hp : Fact p.Prime] :
    Set.range (fun x : (F0 p)ˣ => -Real.log ‖(x : F0 p)‖) =
      { r : ℝ | ∃ (d : ℤ) (m : ℕ), r = (d : ℝ) / (p : ℝ) ^ m } := by
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨d, m, hdm⟩ := valF0_eq_exp_dyadic p x.ne_zero
    refine ⟨d, m, ?_⟩
    dsimp only
    rw [hdm, Real.log_exp]; ring
  · rintro ⟨d, m, rfl⟩
    have htRoot_ne : tRootF0 p m ≠ 0 := by
      intro h0
      have := congrArg (fun z : F0 p => ‖z‖) h0
      rw [norm_tRootF0, norm_zero] at this
      exact (Real.exp_pos _).ne' this
    refine ⟨Units.mk0 ((tRootF0 p m) ^ d) (zpow_ne_zero d htRoot_ne), ?_⟩
    change -Real.log ‖(tRootF0 p m) ^ d‖ = _
    rw [norm_zpow, norm_tRootF0]
    cases d with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, ← Real.exp_nat_mul, Real.log_exp]
      push_cast; ring
    | negSucc n =>
      rw [zpow_negSucc, ← Real.exp_nat_mul, ← Real.exp_neg, Real.log_exp]
      push_cast; ring

/-- **`(F_0, t) ⊨ theoryT0 p`**: the concrete perfect hull `𝔽_p((t))^{1/p^∞}` models `T₀`! -/
theorem F0_models_T0 (p : ℕ) [Fact p.Prime] :
    @Theory.Model L1v (F0 p) (l1vStructure (valF0 p) (tF0 p)) (theoryT0 p) :=
  lang1vStructure_models_T0 (valF0 p) (resField_F0_pow_p p) (tF0 p)
    (tF0_ne_zero p) (valF0_tF0_lt_one p) (F0_G2_coset p) (F0_G2_nonpow p)

end FieldF0

/-! ### Part 3: Concrete Completed Field `F̂_0 = \widehat{F_0}` -/

section FieldF0Hat

/-- **Concrete `F̂_0 = \widehat{𝔽_p((t))^{1/p^∞}}`** (`Type 0`): the completion of `F0 p`
(defined as a semireducible `def` rather than an `abbrev` so `UniformSpace.Completion`'s own
`NormedRing`/`MetricSpace` instances never collide with `Valued.toNontriviallyNormedField`). -/
def F0Hat (p : ℕ) [Fact p.Prime] : Type := UniformSpace.Completion (F0 p)

instance instFieldF0Hat (p : ℕ) [Fact p.Prime] : Field (F0Hat p) :=
  inferInstanceAs (Field (UniformSpace.Completion (F0 p)))

instance instValuedF0Hat (p : ℕ) [Fact p.Prime] : Valued (F0Hat p) ℝ≥0 :=
  Valued.valuedCompletion

/-- The canonical exponential `ℝ≥0`-valuation on `F̂_0`. -/
abbrev valF0Hat (p : ℕ) [Fact p.Prime] : Valuation (F0Hat p) ℝ≥0 :=
  (Valued.v : Valuation (F0Hat p) ℝ≥0)

/-- The canonical isometric field embedding `F_0 →+* F̂_0`. -/
def coeF0ToF0Hat (p : ℕ) [Fact p.Prime] : F0 p →+* F0Hat p :=
  UniformSpace.Completion.coeRingHom

/-- The canonical uniformizer `t ∈ F̂_0`. -/
def tF0Hat (p : ℕ) [Fact p.Prime] : F0Hat p :=
  coeF0ToF0Hat p (tF0 p)

theorem valF0Hat_coe (p : ℕ) [Fact p.Prime] (x : F0 p) :
    valF0Hat p (coeF0ToF0Hat p x) = valF0 p x :=
  Valued.extensionValuation_apply_coe x

instance instRankOneF0Hat (p : ℕ) [Fact p.Prime] :
    Valuation.RankOne (Valued.v : Valuation (F0Hat p) ℝ≥0) where
  hom' := MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    refine ⟨tF0Hat p, ?_, ?_⟩
    · change valF0Hat p (coeF0ToF0Hat p (tF0 p)) ≠ 0
      rw [valF0Hat_coe]
      intro h0
      have hR := congrArg NNReal.toReal h0
      rw [valF0_tF0] at hR
      exact (Real.exp_pos _).ne' hR
    · change valF0Hat p (coeF0ToF0Hat p (tF0 p)) ≠ 1
      rw [valF0Hat_coe]
      intro h1
      have hR := congrArg NNReal.toReal h1
      rw [valF0_tF0, NNReal.coe_one, Real.exp_eq_one_iff] at hR
      norm_num at hR

instance instNontriviallyNormedFieldF0Hat (p : ℕ) [Fact p.Prime] :
    NontriviallyNormedField (F0Hat p) :=
  Valued.toNontriviallyNormedField (F0Hat p) ℝ≥0

instance instCompleteSpaceF0Hat (p : ℕ) [Fact p.Prime] : CompleteSpace (F0Hat p) :=
  UniformSpace.Completion.completeSpace (F0 p)

instance instUltraF0Hat (p : ℕ) [Fact p.Prime] : IsUltrametricDist (F0Hat p) :=
  ⟨fun x y z => by
    refine (Valuation.norm_add_le (Valued.v : Valuation (F0Hat p) ℝ≥0) (x - y) (y - z)).trans_eq' ?_
    simp only [sub_add_sub_cancel]; rfl⟩

instance instCharPF0Hat (p : ℕ) [Fact p.Prime] : CharP (F0Hat p) p :=
  (RingHom.charP_iff_charP (coeF0ToF0Hat p) p).mp inferInstance

@[simp]
theorem norm_F0Hat_eq_val (p : ℕ) [Fact p.Prime] (x : F0Hat p) :
    ‖x‖ = (valF0Hat p x : ℝ) := by
  rw [Valued.toNormedField.norm_def]
  exact congrArg NNReal.toReal
    (MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀ (f := (valF0Hat p).toMonoidWithZeroHom) x)

theorem valOfNorm_F0Hat_eq (p : ℕ) [Fact p.Prime] :
    valOfNorm (F0Hat p) = valF0Hat p := by
  ext x; exact norm_F0Hat_eq_val p x

@[simp]
theorem norm_coeF0ToF0Hat (p : ℕ) [Fact p.Prime] (x : F0 p) :
    ‖coeF0ToF0Hat p x‖ = ‖x‖ := by
  rw [norm_F0Hat_eq_val, valF0Hat_coe, norm_F0_eq_val]

theorem norm_tF0Hat (p : ℕ) [Fact p.Prime] : ‖tF0Hat p‖ = Real.exp (-1) := by
  rw [tF0Hat, norm_coeF0ToF0Hat, norm_tF0]

theorem tF0Hat_ne_zero (p : ℕ) [Fact p.Prime] : tF0Hat p ≠ 0 := by
  intro h0
  have := congrArg (fun z : F0Hat p => ‖z‖) h0
  rw [norm_tF0Hat, norm_zero] at this
  exact (Real.exp_pos _).ne' this

theorem tF0Hat_mem_valRing (p : ℕ) [Fact p.Prime] : tF0Hat p ∈ ValRing (valF0Hat p) := by
  change (valF0Hat p (tF0Hat p) : ℝ) ≤ 1
  rw [← norm_F0Hat_eq_val, norm_tF0Hat, Real.exp_le_one_iff]; norm_num

theorem valF0Hat_tF0Hat_lt_one (p : ℕ) [Fact p.Prime] : valF0Hat p (tF0Hat p) < 1 := by
  change (valF0Hat p (tF0Hat p) : ℝ) < 1
  rw [← norm_F0Hat_eq_val, norm_tF0Hat, Real.exp_lt_one_iff]; norm_num

theorem denseRange_coeF0ToF0Hat (p : ℕ) [Fact p.Prime] :
    DenseRange (coeF0ToF0Hat p) :=
  UniformSpace.Completion.denseRange_coe

/-- **`F̂_0` is perfect**: the completion of a perfect normed field of characteristic `p` is perfect. -/
instance instPerfectFieldF0Hat (p : ℕ) [hp : Fact p.Prime] : PerfectField (F0Hat p) := by
  have _ : ExpChar (F0Hat p) p := .prime hp.out
  have _ : ExpChar (F0 p) p := .prime hp.out
  have hsurj : Function.Surjective (frobenius (F0Hat p) p) := by
    intro x
    have hseq : ∀ n : ℕ, ∃ a : F0 p, ‖coeF0ToF0Hat p a - x‖ < (1 / 2 : ℝ) ^ n := fun n => by
      obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp (denseRange_coeF0ToF0Hat p) x
        ((1 / 2 : ℝ) ^ n) (by positivity)
      exact ⟨a, by rwa [dist_eq_norm, norm_sub_rev] at ha⟩
    choose a ha using hseq
    have hroot : ∀ n : ℕ, ∃ b : F0 p, b ^ p = a n := fun n =>
      surjective_frobenius (F0 p) p (a n)
    choose b hb using hroot
    have hca : CauchySeq (fun n => coeF0ToF0Hat p (b n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε ^ p / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have hsub_pow : (coeF0ToF0Hat p (b m) - coeF0ToF0Hat p (b n)) ^ p =
          coeF0ToF0Hat p (a m) - coeF0ToF0Hat p (a n) := by
        rw [sub_pow_char, ← map_pow, ← map_pow, hb m, hb n]
      have hnorm_pow : ‖coeF0ToF0Hat p (b m) - coeF0ToF0Hat p (b n)‖ ^ p =
          ‖coeF0ToF0Hat p (a m) - coeF0ToF0Hat p (a n)‖ := by
        rw [← norm_pow, hsub_pow]
      have hpow_le : ∀ k : ℕ, N ≤ k → (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N := fun k hk =>
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      have htri : ‖coeF0ToF0Hat p (a m) - coeF0ToF0Hat p (a n)‖ < ε ^ p := by
        calc ‖coeF0ToF0Hat p (a m) - coeF0ToF0Hat p (a n)‖
            = ‖(coeF0ToF0Hat p (a m) - x) - (coeF0ToF0Hat p (a n) - x)‖ := by ring_nf
          _ ≤ ‖coeF0ToF0Hat p (a m) - x‖ + ‖coeF0ToF0Hat p (a n) - x‖ := norm_sub_le _ _
          _ < (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ n := add_lt_add (ha m) (ha n)
          _ ≤ (1 / 2 : ℝ) ^ N + (1 / 2 : ℝ) ^ N := add_le_add (hpow_le m hm) (hpow_le n hn)
          _ < ε ^ p / 2 + ε ^ p / 2 := add_lt_add hN hN
          _ = ε ^ p := by ring
      rw [← hnorm_pow] at htri
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ hε.le hge p
      linarith
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hca
    refine ⟨y, ?_⟩
    change y ^ p = x
    have hy_pow : Tendsto (fun n => (coeF0ToF0Hat p (b n)) ^ p) atTop (nhds (y ^ p)) :=
      (continuous_pow p).continuousAt.tendsto.comp hy
    have ha_tendsto : Tendsto (fun n => coeF0ToF0Hat p (a n)) atTop (nhds x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      exact lt_of_lt_of_le (ha n) (le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) hN.le)
    have heq_fn : (fun n => (coeF0ToF0Hat p (b n)) ^ p) = (fun n => coeF0ToF0Hat p (a n)) := by
      ext n; rw [← map_pow, hb n]
    rw [heq_fn] at hy_pow
    exact tendsto_nhds_unique hy_pow ha_tendsto
  have _ : PerfectRing (F0Hat p) p := PerfectRing.ofSurjective (F0Hat p) p hsurj
  exact PerfectRing.toPerfectField (F0Hat p) p

/-- **`F̂_0` is Henselian**: immediate from `henselianLocalRing_of_complete_ultrametric`! -/
instance henselian_F0Hat (p : ℕ) [Fact p.Prime] :
    HenselianLocalRing (ValRing (valF0Hat p)) := by
  rw [← valOfNorm_F0Hat_eq p]
  exact henselianLocalRing_of_complete_ultrametric (F0Hat p)

/-- Every nonzero element `z ∈ F̂_0` agrees in norm with an approximating element `x ∈ F_0`. -/
theorem exists_F0_norm_eq_of_ne_zero (p : ℕ) [Fact p.Prime] {z : F0Hat p} (hz : z ≠ 0) :
    ∃ x : F0 p, x ≠ 0 ∧ ‖z - coeF0ToF0Hat p x‖ < ‖z‖ ∧ ‖z‖ = ‖x‖ := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp (denseRange_coeF0ToF0Hat p) z ‖z‖ hz_pos
  rw [dist_eq_norm] at hx
  have hnorm_eq : ‖coeF0ToF0Hat p x‖ = ‖z‖ := by
    have hsplit : coeF0ToF0Hat p x = z + -(z - coeF0ToF0Hat p x) := by ring
    rw [hsplit]
    have hlt : ‖-(z - coeF0ToF0Hat p x)‖ < ‖z‖ := by rwa [norm_neg]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt)]
    exact max_eq_left hlt.le
  rw [norm_coeF0ToF0Hat] at hnorm_eq
  have hx_ne : x ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm_eq; exact hz_pos.ne' hnorm_eq.symm
  exact ⟨x, hx_ne, hx, hnorm_eq.symm⟩

theorem valF0Hat_eq_exp_dyadic (p : ℕ) [Fact p.Prime] {z : F0Hat p} (hz : z ≠ 0) :
    ∃ (d : ℤ) (m : ℕ), ‖z‖ = Real.exp (-(d : ℝ) / (p : ℝ) ^ m) := by
  obtain ⟨x, hx, _, hnorm⟩ := exists_F0_norm_eq_of_ne_zero p hz
  rw [hnorm]
  exact valF0_eq_exp_dyadic p hx

/-- The residue field of `F̂_0` is canonically isomorphic to `ZMod p`. -/
def resField_F0Hat_equiv (p : ℕ) [Fact p.Prime] : ResField (valF0Hat p) ≃+* ZMod p := by
  haveI : CharP (ResField (valF0Hat p)) p := charP_resField (p := p) (valF0Hat p)
  let φ : ZMod p →+* ResField (valF0Hat p) := ZMod.castHom (dvd_refl p) (ResField (valF0Hat p))
  have hsurj : Function.Surjective φ := by
    intro r
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp (denseRange_coeF0ToF0Hat p) z.1 1 zero_lt_one
    rw [dist_eq_norm] at hx
    have hx_mem : x ∈ ValRing (valF0 p) := by
      change (valF0 p x : ℝ) ≤ 1
      rw [← norm_F0_eq_val, ← norm_coeF0ToF0Hat]
      have hsplit : coeF0ToF0Hat p x = z.1 + -(z.1 - coeF0ToF0Hat p x) := by ring
      rw [hsplit]
      have hz_le : ‖z.1‖ ≤ 1 := by rw [norm_F0Hat_eq_val]; exact z.2
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz_le (by rw [norm_neg]; exact hx.le))
    let c : ZMod p := (resField_F0_equiv p) (resMap (valF0 p) ⟨x, hx_mem⟩)
    refine ⟨c, ?_⟩
    -- Lift `coeF0ToF0Hat p` to `ValRing (valF0 p) →+* ValRing (valF0Hat p)`:
    let coeR : ValRing (valF0 p) →+* ValRing (valF0Hat p) :=
      { toFun := fun y => ⟨coeF0ToF0Hat p y.1, by
          change valF0Hat p (coeF0ToF0Hat p y.1) ≤ 1; rw [valF0Hat_coe]; exact y.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
    have _ : CharP (ValRing (valF0 p)) p := charP_valRing (p := p) (valF0 p)
    let ψ : ZMod p →+* ValRing (valF0 p) := ZMod.castHom (dvd_refl p) (ValRing (valF0 p))
    have hψ_res : resMap (valF0 p) (ψ c) = resMap (valF0 p) ⟨x, hx_mem⟩ := by
      apply (resField_F0_equiv p).injective
      have hhom : (resField_F0_equiv p).toRingHom.comp ((resMap (valF0 p)).comp ψ) =
          RingHom.id (ZMod p) := Subsingleton.elim _ _
      exact RingHom.congr_fun hhom c
    have hφ_eq : φ c = resMap (valF0Hat p) (coeR (ψ c)) := by
      have hhom : φ = ((resMap (valF0Hat p)).comp coeR).comp ψ := Subsingleton.elim _ _
      exact RingHom.congr_fun hhom c
    rw [hφ_eq]
    change resMap (valF0Hat p) (coeR (ψ c)) = resMap (valF0Hat p) z
    rw [← sub_eq_zero, ← map_sub, resMap_eq_zero_iff]
    have hdiff_lt1 : valF0 p ((ψ c : F0 p) - x) < 1 := by
      have hsub0 : resMap (valF0 p) (ψ c - ⟨x, hx_mem⟩) = 0 := by
        rw [map_sub, hψ_res, sub_self]
      exact (resMap_eq_zero_iff (valF0 p) _).mp hsub0
    change (valF0Hat p (coeF0ToF0Hat p (ψ c : F0 p) - z.1) : ℝ) < 1
    rw [← norm_F0Hat_eq_val]
    have hsplit : coeF0ToF0Hat p (ψ c : F0 p) - z.1 =
        coeF0ToF0Hat p ((ψ c : F0 p) - x) + -(z.1 - coeF0ToF0Hat p x) := by
      rw [map_sub]; ring
    rw [hsplit]
    have h1 : ‖coeF0ToF0Hat p ((ψ c : F0 p) - x)‖ < 1 := by
      rw [norm_coeF0ToF0Hat, norm_F0_eq_val]; exact hdiff_lt1
    have h2 : ‖-(z.1 - coeF0ToF0Hat p x)‖ < 1 := by rwa [norm_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)
  exact (RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩).symm

theorem resField_F0Hat_pow_p (p : ℕ) [Fact p.Prime] (r : ResField (valF0Hat p)) : r ^ p = r := by
  let e := resField_F0Hat_equiv p
  apply e.injective
  rw [map_pow, ZMod.pow_card]

theorem F0Hat_G2_coset (p : ℕ) [Fact p.Prime] :
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
      ∀ z : F0Hat p, z ≠ 0 →
        ∃ i < ℓ, ∃ y : F0Hat p, y ≠ 0 ∧ valF0Hat p (z / (tF0Hat p ^ i * y ^ ℓ)) = 1 := by
  intro ℓ hℓp hℓne z hz
  obtain ⟨x, hx, _, hnorm⟩ := exists_F0_norm_eq_of_ne_zero p hz
  obtain ⟨i, hi, y₀, hy₀, hval1⟩ := F0_G2_coset p ℓ hℓp hℓne x hx
  refine ⟨i, hi, coeF0ToF0Hat p y₀, (_root_.map_ne_zero _).mpr hy₀, ?_⟩
  apply NNReal.coe_injective
  rw [NNReal.coe_one, ← norm_F0Hat_eq_val, norm_div, norm_mul, norm_pow, norm_pow,
    tF0Hat, norm_coeF0ToF0Hat, norm_coeF0ToF0Hat, hnorm]
  have h1 : ‖x / (tF0 p ^ i * y₀ ^ ℓ)‖ = 1 := by
    rw [norm_F0_eq_val, hval1, NNReal.coe_one]
  simpa [norm_div, norm_mul, norm_pow] using h1

theorem F0Hat_G2_nonpow (p : ℕ) [Fact p.Prime] :
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
      ∀ y : F0Hat p, y ≠ 0 → valF0Hat p (tF0Hat p / y ^ ℓ) ≠ 1 := by
  intro ℓ hℓp hℓne y hy h1
  obtain ⟨x, hx, _, hnorm⟩ := exists_F0_norm_eq_of_ne_zero p hy
  apply F0_G2_nonpow p ℓ hℓp hℓne x hx
  apply NNReal.coe_injective
  rw [NNReal.coe_one, ← norm_F0_eq_val, norm_div, norm_pow, ← hnorm, ← norm_coeF0ToF0Hat p (tF0 p)]
  have h1R : ‖tF0Hat p / y ^ ℓ‖ = 1 := by rw [norm_F0Hat_eq_val, h1, NNReal.coe_one]
  simpa [tF0Hat, norm_div, norm_pow] using h1R

/-- **`(F̂_0, t) ⊨ theoryT0 p`**: the completed perfect hull `\widehat{𝔽_p((t))^{1/p^∞}}` models `T₀`! -/
theorem F0Hat_models_T0 (p : ℕ) [Fact p.Prime] :
    @Theory.Model L1v (F0Hat p) (l1vStructure (valF0Hat p) (tF0Hat p)) (theoryT0 p) :=
  lang1vStructure_models_T0 (valF0Hat p) (resField_F0Hat_pow_p p) (tF0Hat p)
    (tF0Hat_ne_zero p) (valF0Hat_tF0Hat_lt_one p) (F0Hat_G2_coset p) (F0Hat_G2_nonpow p)

/-- **Newton–Hensel Lifting inside `F_0`**:
Every polynomial `Q ∈ 𝒪_{F_0}[X]` and `a ∈ 𝒪_{F_0}` satisfying `‖Q(a)‖ < ‖Q'(a)‖^2` has a root
`b ∈ 𝒪_{F_0}` with `‖b - a‖ ≤ ‖Q(a)‖ / ‖Q'(a)‖` (via descent to complete `ExpLaurent p`). -/
theorem newton_hensel_F0 (p : ℕ) [hp : Fact p.Prime]
    (Q : (ValRing (valF0 p))[X]) (a : ValRing (valF0 p))
    (hlt : ‖((Q.eval a : ValRing (valF0 p)) : F0 p)‖ <
      ‖((Q.derivative.eval a : ValRing (valF0 p)) : F0 p)‖ ^ 2) :
    ∃ b : ValRing (valF0 p),
      Q.eval b = 0 ∧
      ‖(b : F0 p) - (a : F0 p)‖ ≤
        ‖((Q.eval a : ValRing (valF0 p)) : F0 p)‖ /
          ‖((Q.derivative.eval a : ValRing (valF0 p)) : F0 p)‖ := by
  classical
  have hex_m : ∀ z : F0 p, ∃ m : ℕ, ∃ c : BaseLaurent p, z = embLaurentF0 p m c := fun z => by
    obtain ⟨⟨m, c⟩, hmc⟩ := PerfectClosure.mk_surjective (BaseLaurent p) p z
    exact ⟨m, c, hmc.symm⟩
  choose m_of c_of hmc_of using hex_m
  let S : Finset (F0 p) := insert a.1 ((Finset.range (Q.natDegree + 1)).image fun i => (Q.coeff i).1)
  let M : ℕ := S.sup m_of
  have hval_exp_eq : ∀ x : ExpLaurent p, valOfNorm (ExpLaurent p) x = valLaurent p x.val := fun x =>
    NNReal.coe_injective (norm_expLaurent_eq p x)
  have hnorm_pow_M : ∀ x : ExpLaurent p, ‖embLaurentF0 p M x.val‖ ^ (p ^ M) = ‖x‖ := fun x => by
    rw [norm_F0_eq_val, norm_expLaurent_eq]
    by_cases hx : x.val = 0
    · rw [hx, map_zero, map_zero, map_zero, NNReal.coe_zero,
        zero_pow (pow_ne_zero M hp.out.ne_zero)]
    · rw [valF0_embLaurentF0_of_ne_zero p M hx, valLaurent_apply_of_ne_zero p hx,
        ← Real.exp_nat_mul, Nat.cast_pow]
      congr 1
      have hpM : (p : ℝ) ^ M ≠ 0 := pow_ne_zero M (by exact_mod_cast hp.out.ne_zero)
      field_simp
  let ι : ValRing (valOfNorm (ExpLaurent p)) →+* ValRing (valF0 p) :=
    { toFun := fun x => ⟨embLaurentF0 p M x.1.val, by
        change valF0 p (embLaurentF0 p M x.1.val) ≤ 1
        rw [valF0_embLaurentF0_le_one_iff, ← hval_exp_eq x.1]
        exact x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  have hmem_range : ∀ z : ValRing (valF0 p), z.1 ∈ S →
      ∃ y : ValRing (valOfNorm (ExpLaurent p)), ι y = z := by
    intro z hz
    have hle : m_of z.1 ≤ M := Finset.le_sup hz
    let c' : BaseLaurent p := (c_of z.1) ^ (p ^ (M - m_of z.1))
    have hz_eq : z.1 = embLaurentF0 p M c' := by
      rw [hmc_of z.1]; exact embLaurentF0_le p hle (c_of z.1)
    have hc'_mem : (⟨c'⟩ : ExpLaurent p) ∈ ValRing (valOfNorm (ExpLaurent p)) := by
      change valOfNorm (ExpLaurent p) ⟨c'⟩ ≤ 1
      rw [hval_exp_eq, ← valF0_embLaurentF0_le_one_iff p M]
      exact hz_eq ▸ z.2
    exact ⟨⟨⟨c'⟩, hc'_mem⟩, Subtype.ext hz_eq.symm⟩
  obtain ⟨aL, haL⟩ := hmem_range a (Finset.mem_insert_self _ _)
  have hcoeff_pull : ∀ i : ℕ, ∃ c : ValRing (valOfNorm (ExpLaurent p)), ι c = Q.coeff i := fun i => by
    by_cases hi : i < Q.natDegree + 1
    · exact hmem_range (Q.coeff i)
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
    · have h0 : Q.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      exact ⟨0, by rw [map_zero, h0]⟩
  choose cL hcL using hcoeff_pull
  let QL : (ValRing (valOfNorm (ExpLaurent p)))[X] :=
    ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial i (cL i)
  have hQL_map : QL.map ι = Q := by
    have hQL_coeff : ∀ i : ℕ, QL.coeff i =
        ∑ j ∈ Finset.range (Q.natDegree + 1), (Polynomial.monomial j (cL j)).coeff i := fun i => by
      change (Polynomial.lcoeff _ i) QL = _; rw [map_sum]; rfl
    ext i
    rw [Polynomial.coeff_map, hQL_coeff i]
    by_cases hi : i < Q.natDegree + 1
    · rw [Finset.sum_eq_single i]
      · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same, hcL i]
      · intro j _ hji; rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hji.symm]
      · intro hni; exact (hni (Finset.mem_range.mpr hi)).elim
    · have h0 : ∀ j ∈ Finset.range (Q.natDegree + 1),
          (Polynomial.monomial j (cL j)).coeff i = 0 := fun j hj => by
        rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by have := Finset.mem_range.mp hj; omega)]
      rw [Finset.sum_eq_zero h0, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hev_a : ι (QL.eval aL) = Q.eval a := by
    rw [← haL, ← hQL_map, Polynomial.eval_map_apply]
  have hdev_a : ι (QL.derivative.eval aL) = Q.derivative.eval a := by
    rw [← haL, ← hQL_map, Polynomial.derivative_map, Polynomial.eval_map_apply]
  have hltL : ‖((QL.eval aL : ValRing (valOfNorm (ExpLaurent p))) : ExpLaurent p)‖ <
      ‖((QL.derivative.eval aL : ValRing (valOfNorm (ExpLaurent p))) : ExpLaurent p)‖ ^ 2 := by
    rw [← hnorm_pow_M, ← hnorm_pow_M, ← pow_mul, mul_comm (p ^ M) 2, pow_mul]
    have h1 : embLaurentF0 p M ((QL.eval aL : ValRing (valOfNorm (ExpLaurent p))) : ExpLaurent p).val =
        ((Q.eval a : ValRing (valF0 p)) : F0 p) := congrArg Subtype.val hev_a
    have h2 : embLaurentF0 p M ((QL.derivative.eval aL : ValRing (valOfNorm (ExpLaurent p))) : ExpLaurent p).val =
        ((Q.derivative.eval a : ValRing (valF0 p)) : F0 p) := congrArg Subtype.val hdev_a
    rw [h1, h2]
    exact pow_lt_pow_left₀ hlt (norm_nonneg _) (pow_ne_zero M hp.out.ne_zero)
  obtain ⟨bL, hbL_root, hbL_dist⟩ := newton_hensel_complete QL aL hltL
  refine ⟨ι bL, ?_, ?_⟩
  · rw [← hQL_map, Polynomial.eval_map_apply, hbL_root, map_zero]
  · have hpow_le : ‖((ι bL : ValRing (valF0 p)) : F0 p) - (a : F0 p)‖ ^ (p ^ M) ≤
        (‖((Q.eval a : ValRing (valF0 p)) : F0 p)‖ /
          ‖((Q.derivative.eval a : ValRing (valF0 p)) : F0 p)‖) ^ (p ^ M) := by
      have hsub_eq : ((ι bL : ValRing (valF0 p)) : F0 p) - (a : F0 p) =
          embLaurentF0 p M ((bL : ExpLaurent p) - (aL : ExpLaurent p)).val := by
        rw [← haL]; change embLaurentF0 p M _ - embLaurentF0 p M _ = _; rw [← map_sub]; rfl
      rw [hsub_eq, hnorm_pow_M, div_pow]
      have h1 : embLaurentF0 p M ((QL.eval aL : ValRing (valOfNorm (ExpLaurent p))) : ExpLaurent p).val =
          ((Q.eval a : ValRing (valF0 p)) : F0 p) := congrArg Subtype.val hev_a
      have h2 : embLaurentF0 p M ((QL.derivative.eval aL : ValRing (valOfNorm (ExpLaurent p))) : ExpLaurent p).val =
          ((Q.derivative.eval a : ValRing (valF0 p)) : F0 p) := congrArg Subtype.val hdev_a
      rw [← h1, ← h2, hnorm_pow_M, hnorm_pow_M]
      exact hbL_dist
    exact le_of_pow_le_pow_left₀ (pow_ne_zero M hp.out.ne_zero)
      (div_nonneg (norm_nonneg _) (norm_nonneg _)) hpow_le

/-- Standalone helper: for any ring hom `f : K →+* L`, monic `P₀ : K[X]` of degree `d`, and
scalar `c : K`, the scaled polynomial `Q(Y) = Y^d + ∑_{i < d} f(c^{d-i} P₀.coeff i) Y^i`
satisfies `Q(f(c) z) = f(c)^d (P₀.map f)(z)` and `Q'(f(c) z) = f(c)^{d-1} (P₀.map f)'(z)`. -/
private lemma scaled_monic_eval_and_deriv {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (P₀ : K[X]) (hP₀ : P₀.Monic) (c : K) :
    let d := P₀.natDegree
    let Q : L[X] := Polynomial.X ^ d + ∑ i : Fin d,
      Polynomial.C (f (c ^ (d - i.1) * P₀.coeff i.1)) * Polynomial.X ^ i.1
    (∀ z : L, Q.eval (f c * z) = f c ^ d * (P₀.map f).eval z) ∧
    (∀ z : L, Q.derivative.eval (f c * z) = f c ^ (d - 1) * (P₀.map f).derivative.eval z) := by
  intro d Q
  have heval_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → L[X]) (a : L),
      (∑ i ∈ s, g i).eval a = ∑ i ∈ s, (g i).eval a :=
    fun s g a => map_sum (Polynomial.evalRingHom a) g s
  have hP_sum : P₀.map f = Polynomial.X ^ d + ∑ i ∈ Finset.range d,
      Polynomial.C (f (P₀.coeff i)) * Polynomial.X ^ i := by
    by_cases h10 : (1 : L) = 0
    · have _ : Subsingleton L := subsingleton_of_zero_eq_one h10.symm
      exact Subsingleton.elim _ _
    · rw [Polynomial.as_sum_range_C_mul_X_pow (P₀.map f)]
      have hdeg : (P₀.map f).natDegree = d :=
        le_antisymm Polynomial.natDegree_map_le
          (Polynomial.le_natDegree_of_ne_zero (by
            rw [Polynomial.coeff_map, show P₀.coeff d = 1 from hP₀.leadingCoeff, map_one]; exact h10))
      rw [hdeg, Finset.sum_range_succ, Polynomial.coeff_map,
        show P₀.coeff d = 1 from hP₀.leadingCoeff, map_one, map_one, one_mul, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_map]
  constructor
  · intro z
    dsimp only [Q]
    rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, heval_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hP_sum, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, heval_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [mul_add, mul_pow, Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      f (c ^ (d - i) * P₀.coeff i) * (f c * z) ^ i) d]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := le_of_lt (Finset.mem_range.mp hi)
    rw [map_mul, map_pow, mul_pow]
    calc f c ^ (d - i) * f (P₀.coeff i) * (f c ^ i * z ^ i)
        = (f c ^ (d - i) * f c ^ i) * (f (P₀.coeff i) * z ^ i) := by ring
      _ = f c ^ d * (f (P₀.coeff i) * z ^ i) := by rw [← pow_add, Nat.sub_add_cancel hid]
  · intro z
    have hQder : Q.derivative = Polynomial.C (d : L) * Polynomial.X ^ (d - 1) +
        ∑ i : Fin d, Polynomial.C (f (c ^ (d - i.1) * P₀.coeff i.1)) *
          (Polynomial.C (i.1 : L) * Polynomial.X ^ (i.1 - 1)) := by
      dsimp only [Q]
      rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    have hPder : (P₀.map f).derivative = Polynomial.C (d : L) * Polynomial.X ^ (d - 1) +
        ∑ i ∈ Finset.range d, Polynomial.C (f (P₀.coeff i)) *
          (Polynomial.C (i : L) * Polynomial.X ^ (i - 1)) := by
      rw [hP_sum, Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    rw [hQder, hPder]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, heval_sum, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, heval_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · rw [mul_pow]; ring
    · rw [Fin.sum_univ_eq_sum_range (fun i =>
        f (c ^ (d - i) * P₀.coeff i) * ((i : L) * (f c * z) ^ (i - 1))) d]
      refine Finset.sum_congr rfl fun i hi => ?_
      cases i with
      | zero => simp
      | succ k =>
        have hk : k + 1 ≤ d := le_of_lt (Finset.mem_range.mp hi)
        rw [Nat.add_sub_cancel, map_mul, map_pow, mul_pow]
        have hexp : d - (k + 1) + k = d - 1 := by omega
        calc f c ^ (d - (k + 1)) * f (P₀.coeff (k + 1)) * ((↑(k + 1) : L) * (f c ^ k * z ^ k))
            = (f c ^ (d - (k + 1)) * f c ^ k) * (f (P₀.coeff (k + 1)) * ((↑(k + 1) : L) * z ^ k)) := by ring
          _ = f c ^ (d - 1) * (f (P₀.coeff (k + 1)) * ((↑(k + 1) : L) * z ^ k)) := by
              rw [← pow_add, hexp]

/-- **`F_0` is relatively algebraically closed in `F̂_0`** (`(C1)`):
every element of `F̂_0` algebraic over `F_0` already lies in `F_0`! -/
theorem F0_isRelAlgClosed_in_F0Hat (p : ℕ) [hp : Fact p.Prime] :
    IsRelAlgClosed (coeF0ToF0Hat p).fieldRange := by
  intro α hα
  let K₁ := (coeF0ToF0Hat p).fieldRange
  let eK₁ : F0 p ≃+* K₁ := RingEquiv.ofBijective (coeF0ToF0Hat p).rangeRestrictField
    ⟨fun x y h => (coeF0ToF0Hat p).injective (congrArg Subtype.val h),
      fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have heK₁_val : ∀ x : F0 p, ((eK₁ x : K₁) : F0Hat p) = coeF0ToF0Hat p x := fun _ => rfl
  -- `K₁ ≃+* F_0` is a perfect field, so `minpoly K₁ α` is separable!
  have _ : PerfectField K₁ := by
    have _ : CharP K₁ p := (RingHom.charP_iff_charP eK₁.toRingHom p).mp inferInstance
    have _ : ExpChar K₁ p := .prime hp.out
    have hsurj : Function.Surjective (frobenius K₁ p) := fun y => by
      obtain ⟨x, hx⟩ := surjective_frobenius (F0 p) p (eK₁.symm y)
      refine ⟨eK₁ x, ?_⟩
      change (eK₁ x) ^ p = y
      rw [← map_pow]
      have hx' : x ^ p = eK₁.symm y := hx
      rw [hx', eK₁.apply_symm_apply]
    have _ : PerfectRing K₁ p := PerfectRing.ofSurjective K₁ p hsurj
    exact PerfectRing.toPerfectField K₁ p
  have hα_int : IsIntegral K₁ α := isAlgebraic_iff_isIntegral.mp hα
  let P : K₁[X] := minpoly K₁ α
  have hP_monic : P.Monic := minpoly.monic hα_int
  have hP_irr : Irreducible P := minpoly.irreducible hα_int
  have hP_sep : P.Separable := PerfectField.separable_of_irreducible hP_irr
  have hP_root : (P.map K₁.subtype).eval α = 0 := by
    have := minpoly.aeval K₁ α
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at this
  have hP'_ne : (P.map K₁.subtype).derivative.eval α ≠ 0 := by
    intro h0
    obtain ⟨u, v, huv⟩ := hP_sep
    have hev := congrArg (fun q : K₁[X] => (q.map K₁.subtype).eval α) huv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one, ← Polynomial.derivative_map, hP_root, h0,
      mul_zero, add_zero] at hev
    exact zero_ne_one hev
  -- Pull `P` back to `P₀ : (F0 p)[X]` along `eK₁`:
  let P₀ : (F0 p)[X] := P.map eK₁.symm.toRingHom
  have hP₀_map : P₀.map (coeF0ToF0Hat p) = P.map K₁.subtype := by
    rw [Polynomial.map_map]
    congr 1
    apply RingHom.ext; intro x
    change coeF0ToF0Hat p (eK₁.symm x) = x.1
    rw [← heK₁_val, eK₁.apply_symm_apply]
  have hP₀_monic : P₀.Monic := hP_monic.map _
  set d : ℕ := P₀.natDegree
  have hd_pos : 0 < d := by
    have hdeg_eq : d = P.natDegree := Polynomial.natDegree_map_eq_of_injective eK₁.symm.injective P
    rw [hdeg_eq]; exact minpoly.natDegree_pos hα_int
  -- Choose `N : ℕ` so `c := (tF0 p) ^ N` makes `β := coe c * α` and all scaled coefficients of `P₀` have norm `≤ 1`!
  let M_norm : ℝ := max (max ‖α‖ 1) ((Finset.range (d + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos d)⟩
    fun i => ‖P₀.coeff i‖)
  have hM_ge1 : 1 ≤ M_norm := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM_pos : 0 < M_norm := lt_of_lt_of_le zero_lt_one hM_ge1
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log M_norm)
  let c : F0 p := (tF0 p) ^ N
  have hc_ne : c ≠ 0 := pow_ne_zero N (tF0_ne_zero p)
  have hc_norm : ‖c‖ = Real.exp (-(N : ℝ)) := by
    change ‖(tF0 p) ^ N‖ = _
    rw [norm_pow, norm_tF0, ← Real.exp_nat_mul]; congr 1; ring
  have hc_le1 : ‖c‖ ≤ 1 := by
    rw [hc_norm, Real.exp_le_one_iff]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hc_M_le1 : ‖c‖ * M_norm ≤ 1 := by
    rw [hc_norm, ← Real.exp_log hM_pos, ← Real.exp_add, Real.exp_le_one_iff]; linarith
  have hβ_le1 : ‖coeF0ToF0Hat p c * α‖ ≤ 1 := by
    rw [norm_mul, norm_coeF0ToF0Hat]
    have hα_le : ‖α‖ ≤ M_norm := le_trans (le_max_left _ _) (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left hα_le (norm_nonneg _)).trans hc_M_le1
  have hcoeff_le1 : ∀ i : ℕ, i < d → ‖c ^ (d - i) * P₀.coeff i‖ ≤ 1 := fun i hi => by
    rw [norm_mul, norm_pow]
    have hdi : 1 ≤ d - i := by omega
    have hcp : ‖c‖ ^ (d - i) ≤ ‖c‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg _) hc_le1 hdi
    have hpi : ‖P₀.coeff i‖ ≤ M_norm :=
      le_trans (Finset.le_sup' (f := fun j => ‖P₀.coeff j‖)
        (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
    exact (mul_le_mul hcp hpi (norm_nonneg _) (norm_nonneg _)).trans hc_M_le1
  -- Build scaled monic polynomial `Q_fin : (ValRing (valF0 p))[X]` with `Q_fin(c * α) = c^d * P₀(α) = 0`:
  let Q_fin : (ValRing (valF0 p))[X] :=
    Polynomial.X ^ d + ∑ i : Fin d,
      Polynomial.C (⟨c ^ (d - i.1) * P₀.coeff i.1, by
        change (valF0 p _ : ℝ) ≤ 1; rw [← norm_F0_eq_val]; exact hcoeff_le1 i.1 i.2⟩ : ValRing (valF0 p)) *
      Polynomial.X ^ i.1
  let coeR : ValRing (valF0 p) →+* ValRing (valF0Hat p) :=
    { toFun := fun x => ⟨coeF0ToF0Hat p x.1, by
        change valF0Hat p (coeF0ToF0Hat p x.1) ≤ 1; rw [valF0Hat_coe]; exact x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  let QHat : (ValRing (valF0Hat p))[X] := Q_fin.map coeR
  -- Relate `QHat.map subtype` to `P₀.map coeF0ToF0Hat` via `scaled_monic_eval_and_deriv`:
  have hQHat_map : QHat.map (ValRing (valF0Hat p)).subtype =
      Polynomial.X ^ d + ∑ i : Fin d,
        Polynomial.C (coeF0ToF0Hat p (c ^ (d - i.1) * P₀.coeff i.1)) * Polynomial.X ^ i.1 := by
    simp only [QHat, Q_fin, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
    rfl
  have hscaled := scaled_monic_eval_and_deriv (coeF0ToF0Hat p) P₀ hP₀_monic c
  have hQHat_eval : ∀ z : F0Hat p,
      (QHat.map (ValRing (valF0Hat p)).subtype).eval (coeF0ToF0Hat p c * z) =
        (coeF0ToF0Hat p c) ^ d * (P₀.map (coeF0ToF0Hat p)).eval z := fun z => by
    rw [hQHat_map]; exact hscaled.1 z
  have hQHat_deriv : ∀ z : F0Hat p,
      (QHat.derivative.map (ValRing (valF0Hat p)).subtype).eval (coeF0ToF0Hat p c * z) =
        (coeF0ToF0Hat p c) ^ (d - 1) * (P₀.map (coeF0ToF0Hat p)).derivative.eval z := fun z => by
    rw [← Polynomial.derivative_map, hQHat_map]; exact hscaled.2 z
  let βR : ValRing (valF0Hat p) := ⟨coeF0ToF0Hat p c * α, by
    change (valF0Hat p _ : ℝ) ≤ 1; rw [← norm_F0Hat_eq_val]; exact hβ_le1⟩
  have hQβ : QHat.eval βR = 0 := by
    apply Subtype.ext
    change (ValRing (valF0Hat p)).subtype (QHat.eval βR) = 0
    rw [← Polynomial.eval_map_apply (ValRing (valF0Hat p)).subtype βR]
    change (QHat.map (ValRing (valF0Hat p)).subtype).eval (coeF0ToF0Hat p c * α) = 0
    rw [hQHat_eval α, hP₀_map, hP_root, mul_zero]
  have hQ'β_ne : ((QHat.derivative.eval βR : ValRing (valF0Hat p)) : F0Hat p) ≠ 0 := by
    change (ValRing (valF0Hat p)).subtype (QHat.derivative.eval βR) ≠ 0
    rw [← Polynomial.eval_map_apply (ValRing (valF0Hat p)).subtype βR]
    change (QHat.derivative.map (ValRing (valF0Hat p)).subtype).eval (coeF0ToF0Hat p c * α) ≠ 0
    rw [hQHat_deriv α, hP₀_map]
    exact mul_ne_zero (pow_ne_zero _ ((_root_.map_ne_zero _).mpr hc_ne)) hP'_ne
  set δ : ℝ := ‖((QHat.derivative.eval βR : ValRing (valF0Hat p)) : F0Hat p)‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr hQ'β_ne
  have hδ_le1 : δ ≤ 1 := by
    change ‖((QHat.derivative.eval βR : ValRing (valF0Hat p)) : F0Hat p)‖ ≤ 1
    rw [norm_F0Hat_eq_val]; exact (QHat.derivative.eval βR).2
  -- Approximate `βR` by `a : F0 p` within `δ ^ 2`:
  obtain ⟨a₀, ha₀_dist⟩ := Metric.denseRange_iff.mp (denseRange_coeF0ToF0Hat p) βR.1 (δ ^ 2)
    (sq_pos_of_pos hδ_pos)
  rw [dist_eq_norm] at ha₀_dist
  have hδ2_le_δ : δ ^ 2 ≤ δ := by nlinarith
  have hδ2_le1 : δ ^ 2 ≤ 1 := hδ2_le_δ.trans hδ_le1
  have ha₀_mem : a₀ ∈ ValRing (valF0 p) := by
    change (valF0 p a₀ : ℝ) ≤ 1
    rw [← norm_F0_eq_val, ← norm_coeF0ToF0Hat]
    have hsplit : coeF0ToF0Hat p a₀ = βR.1 + -(βR.1 - coeF0ToF0Hat p a₀) := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hβ_le1 (by rw [norm_neg]; exact ha₀_dist.le.trans hδ2_le1))
  let aR : ValRing (valF0 p) := ⟨a₀, ha₀_mem⟩
  have hQa_lt : ‖((Q_fin.eval aR : ValRing (valF0 p)) : F0 p)‖ < δ ^ 2 := by
    rw [← norm_coeF0ToF0Hat]
    have hcoe_ev : coeF0ToF0Hat p ((Q_fin.eval aR : ValRing (valF0 p)) : F0 p) =
        ((QHat.eval (coeR aR) : ValRing (valF0Hat p)) : F0Hat p) := by
      change ((coeR (Q_fin.eval aR) : ValRing (valF0Hat p)) : F0Hat p) = _
      exact congrArg Subtype.val (Polynomial.eval_map_apply coeR aR).symm
    rw [hcoe_ev]
    obtain ⟨q, hq⟩ := poly_taylor_two QHat βR (coeR aR - βR)
    rw [add_sub_cancel, hQβ, zero_add] at hq
    have hcoe := congrArg Subtype.val hq
    change ((QHat.eval (coeR aR) : ValRing (valF0Hat p)) : F0Hat p) =
      ((QHat.derivative.eval βR : ValRing (valF0Hat p)) : F0Hat p) * (coeF0ToF0Hat p a₀ - βR.1) +
      (coeF0ToF0Hat p a₀ - βR.1) ^ 2 * (q : F0Hat p) at hcoe
    rw [hcoe]
    have hdist' : ‖coeF0ToF0Hat p a₀ - βR.1‖ < δ ^ 2 := by rwa [norm_sub_rev]
    have h1 : ‖((QHat.derivative.eval βR : ValRing (valF0Hat p)) : F0Hat p) *
        (coeF0ToF0Hat p a₀ - βR.1)‖ < δ ^ 2 := by
      rw [norm_mul]
      calc δ * ‖coeF0ToF0Hat p a₀ - βR.1‖
          ≤ 1 * ‖coeF0ToF0Hat p a₀ - βR.1‖ := mul_le_mul_of_nonneg_right hδ_le1 (norm_nonneg _)
        _ = ‖coeF0ToF0Hat p a₀ - βR.1‖ := one_mul _
        _ < δ ^ 2 := hdist'
    have h2 : ‖(coeF0ToF0Hat p a₀ - βR.1) ^ 2 * (q : F0Hat p)‖ < δ ^ 2 := by
      rw [norm_mul, norm_pow]
      have hq_le : ‖(q : F0Hat p)‖ ≤ 1 := by rw [norm_F0Hat_eq_val]; exact q.2
      have hsq_lt : ‖coeF0ToF0Hat p a₀ - βR.1‖ ^ 2 < δ ^ 2 := by
        calc ‖coeF0ToF0Hat p a₀ - βR.1‖ ^ 2
            ≤ ‖coeF0ToF0Hat p a₀ - βR.1‖ * 1 := by
              rw [sq]; exact mul_le_mul_of_nonneg_left (hdist'.le.trans hδ2_le1) (norm_nonneg _)
          _ = ‖coeF0ToF0Hat p a₀ - βR.1‖ := mul_one _
          _ < δ ^ 2 := hdist'
      calc ‖coeF0ToF0Hat p a₀ - βR.1‖ ^ 2 * ‖(q : F0Hat p)‖
          ≤ ‖coeF0ToF0Hat p a₀ - βR.1‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hq_le (sq_nonneg _)
        _ = ‖coeF0ToF0Hat p a₀ - βR.1‖ ^ 2 := mul_one _
        _ < δ ^ 2 := hsq_lt
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)
  have hQ'a_eq : ‖((Q_fin.derivative.eval aR : ValRing (valF0 p)) : F0 p)‖ = δ := by
    rw [← norm_coeF0ToF0Hat]
    have hcoe_dev : coeF0ToF0Hat p ((Q_fin.derivative.eval aR : ValRing (valF0 p)) : F0 p) =
        ((QHat.derivative.eval (coeR aR) : ValRing (valF0Hat p)) : F0Hat p) := by
      change ((coeR (Q_fin.derivative.eval aR) : ValRing (valF0Hat p)) : F0Hat p) = _
      rw [show QHat.derivative = Q_fin.derivative.map coeR from Polynomial.derivative_map Q_fin coeR]
      exact congrArg Subtype.val (Polynomial.eval_map_apply coeR aR).symm
    rw [hcoe_dev]
    obtain ⟨s, hs⟩ := poly_deriv_lip QHat βR (coeR aR - βR)
    rw [add_sub_cancel] at hs
    have hcoe := congrArg Subtype.val hs
    change ((QHat.derivative.eval (coeR aR) : ValRing (valF0Hat p)) : F0Hat p) =
      ((QHat.derivative.eval βR : ValRing (valF0Hat p)) : F0Hat p) +
      (coeF0ToF0Hat p a₀ - βR.1) * (s : F0Hat p) at hcoe
    rw [hcoe]
    have hpert : ‖(coeF0ToF0Hat p a₀ - βR.1) * (s : F0Hat p)‖ < δ := by
      rw [norm_mul]
      have hs_le : ‖(s : F0Hat p)‖ ≤ 1 := by rw [norm_F0Hat_eq_val]; exact s.2
      have hdist' : ‖coeF0ToF0Hat p a₀ - βR.1‖ < δ := lt_of_lt_of_le (by rwa [norm_sub_rev]) hδ2_le_δ
      calc ‖coeF0ToF0Hat p a₀ - βR.1‖ * ‖(s : F0Hat p)‖
          ≤ ‖coeF0ToF0Hat p a₀ - βR.1‖ * 1 := mul_le_mul_of_nonneg_left hs_le (norm_nonneg _)
        _ = ‖coeF0ToF0Hat p a₀ - βR.1‖ := mul_one _
        _ < δ := hdist'
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hpert)]
    exact max_eq_left hpert.le
  -- Apply `newton_hensel_F0` to get `bR : ValRing (valF0 p)` with `Q_fin(bR) = 0` and `‖bR - aR‖ < δ`!
  obtain ⟨bR, hbR_root, hbR_dist⟩ := newton_hensel_F0 p Q_fin aR (by rw [hQ'a_eq]; exact hQa_lt)
  have hb_close_a : ‖coeF0ToF0Hat p bR.1 - coeF0ToF0Hat p a₀‖ < δ := by
    rw [← map_sub, norm_coeF0ToF0Hat]
    calc ‖(bR : F0 p) - (aR : F0 p)‖
        ≤ ‖((Q_fin.eval aR : ValRing (valF0 p)) : F0 p)‖ /
            ‖((Q_fin.derivative.eval aR : ValRing (valF0 p)) : F0 p)‖ := hbR_dist
      _ < δ ^ 2 / δ := by rw [hQ'a_eq]; exact div_lt_div_of_pos_right hQa_lt hδ_pos
      _ = δ := by field_simp
  have hb_close_β : ‖coeF0ToF0Hat p bR.1 - βR.1‖ < δ := by
    have hsplit : coeF0ToF0Hat p bR.1 - βR.1 =
        (coeF0ToF0Hat p bR.1 - coeF0ToF0Hat p a₀) + (coeF0ToF0Hat p a₀ - βR.1) := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt hb_close_a (lt_of_lt_of_le (by rwa [norm_sub_rev]) hδ2_le_δ))
  -- Uniqueness of root in ball of radius `δ`: `coeR bR = βR`!
  have hb_eq_β : coeF0ToF0Hat p bR.1 = βR.1 := by
    have hQb : QHat.eval (coeR bR) = 0 := by
      rw [Polynomial.eval_map_apply, hbR_root, map_zero]
    obtain ⟨q, hq⟩ := poly_taylor_two QHat βR (coeR bR - βR)
    rw [add_sub_cancel, hQb, hQβ, zero_add] at hq
    have hcoe := congrArg Subtype.val hq
    change (0 : F0Hat p) =
      ((QHat.derivative.eval βR : ValRing (valF0Hat p)) : F0Hat p) * (coeF0ToF0Hat p bR.1 - βR.1) +
      (coeF0ToF0Hat p bR.1 - βR.1) ^ 2 * (q : F0Hat p) at hcoe
    have hfact : (coeF0ToF0Hat p bR.1 - βR.1) *
        (((QHat.derivative.eval βR : ValRing (valF0Hat p)) : F0Hat p) +
          (coeF0ToF0Hat p bR.1 - βR.1) * (q : F0Hat p)) = 0 := by
      calc _ = ((QHat.derivative.eval βR : ValRing (valF0Hat p)) : F0Hat p) *
                (coeF0ToF0Hat p bR.1 - βR.1) +
              (coeF0ToF0Hat p bR.1 - βR.1) ^ 2 * (q : F0Hat p) := by ring
        _ = 0 := hcoe.symm
    have hsecond_ne : ((QHat.derivative.eval βR : ValRing (valF0Hat p)) : F0Hat p) +
        (coeF0ToF0Hat p bR.1 - βR.1) * (q : F0Hat p) ≠ 0 := by
      have hpert : ‖(coeF0ToF0Hat p bR.1 - βR.1) * (q : F0Hat p)‖ < δ := by
        rw [norm_mul]
        have hq_le : ‖(q : F0Hat p)‖ ≤ 1 := by rw [norm_F0Hat_eq_val]; exact q.2
        exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hq_le (norm_nonneg _)).trans_eq (mul_one _))
          hb_close_β
      intro h0
      have hnorm0 := congrArg (fun z : F0Hat p => ‖z‖) h0
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hpert),
        max_eq_left hpert.le, norm_zero] at hnorm0
      exact hδ_pos.ne' hnorm0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hsecond_ne)
  -- Therefore `α = coe (bR / c) ∈ K₁`!
  refine ⟨bR.1 / c, ?_⟩
  rw [map_div₀, hb_eq_β]
  change coeF0ToF0Hat p c * α / coeF0ToF0Hat p c = α
  exact mul_div_cancel_left₀ α ((_root_.map_ne_zero _).mpr hc_ne)

/-- Canonical `L1v`-embedding `F_0 ↪[L1v] F̂_0` whose underlying map is `coeF0ToF0Hat p`! -/
def embF0F0Hat (p : ℕ) [Fact p.Prime] :
    let _ := l1vStructure (valF0 p) (tF0 p)
    let _ := l1vStructure (valF0Hat p) (tF0Hat p)
    F0 p ↪[L1v] F0Hat p :=
  let _ := l1vStructure (valF0 p) (tF0 p)
  let _ := l1vStructure (valF0Hat p) (tF0Hat p)
  have _ : CompatibleL1v (F0 p) := compatibleL1v_ofSubring (ValRing (valF0 p)) (tF0 p)
  have _ : CompatibleL1v (F0Hat p) := compatibleL1v_ofSubring (ValRing (valF0Hat p)) (tF0Hat p)
  have _ : F0 p ⊨ theoryT0 p := F0_models_T0 p
  have _ : F0Hat p ⊨ theoryT0 p := F0Hat_models_T0 p
  ((lvalEmb_lifts_to_l1v_iff_relAlgClosed (p := p) (coeF0ToF0Hat p) rfl (fun x => by
    change coeF0ToF0Hat p x ∈ ValRing (valF0Hat p) ↔ x ∈ ValRing (valF0 p)
    change valF0Hat p (coeF0ToF0Hat p x) ≤ 1 ↔ valF0 p x ≤ 1
    rw [valF0Hat_coe])).mpr (F0_isRelAlgClosed_in_F0Hat p)).choose

theorem embF0F0Hat_apply (p : ℕ) [Fact p.Prime] (x : F0 p) :
    let _ := l1vStructure (valF0 p) (tF0 p)
    let _ := l1vStructure (valF0Hat p) (tF0Hat p)
    embF0F0Hat p x = coeF0ToF0Hat p x := by
  let _ := l1vStructure (valF0 p) (tF0 p)
  let _ := l1vStructure (valF0Hat p) (tF0Hat p)
  have _ : CompatibleL1v (F0 p) := compatibleL1v_ofSubring (ValRing (valF0 p)) (tF0 p)
  have _ : CompatibleL1v (F0Hat p) := compatibleL1v_ofSubring (ValRing (valF0Hat p)) (tF0Hat p)
  have _ : F0 p ⊨ theoryT0 p := F0_models_T0 p
  have _ : F0Hat p ⊨ theoryT0 p := F0Hat_models_T0 p
  exact congrFun
    ((lvalEmb_lifts_to_l1v_iff_relAlgClosed (p := p) (coeF0ToF0Hat p) rfl (fun x => by
      change coeF0ToF0Hat p x ∈ ValRing (valF0Hat p) ↔ x ∈ ValRing (valF0 p)
      change valF0Hat p (coeF0ToF0Hat p x) ≤ 1 ↔ valF0 p x ≤ 1
      rw [valF0Hat_coe])).mpr (F0_isRelAlgClosed_in_F0Hat p)).choose_spec x

end FieldF0Hat

/-! ### Part 4: Concrete Field `K_alg = 𝔽_p(t)^{alg} ∩ F_0` -/

section FieldKalg

/-- The subfield `𝔽_p(t)^{alg} ∩ F_0` inside `F_0`. -/
def KalgSubfield (p : ℕ) [Fact p.Prime] : Subfield (F0 p) :=
  relAlgClosure (Subfield.closure ({tF0 p} : Set (F0 p)))

/-- **Concrete `K_alg = 𝔽_p(t)^{alg} ∩ F_0`** (`Type 0`). -/
abbrev Kalg (p : ℕ) [Fact p.Prime] : Type := KalgSubfield p

/-- The restricted valuation on `K_alg`. -/
def valKalg (p : ℕ) [Fact p.Prime] : Valuation (Kalg p) ℝ≥0 :=
  restrictVal (valF0 p) (KalgSubfield p)

/-- The canonical uniformizer `t ∈ K_alg`. -/
def tKalg (p : ℕ) [Fact p.Prime] : Kalg p :=
  ⟨tF0 p, le_relAlgClosure _ (Subfield.subset_closure rfl)⟩

/-- Every `p^m`-th root `t^{1/p^m}` of `t` lies in `K_alg`! -/
theorem tRootF0_mem_Kalg (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    tRootF0 p m ∈ KalgSubfield p := by
  let F := Subfield.closure ({tF0 p} : Set (F0 p))
  have ht_mem : tF0 p ∈ F := Subfield.subset_closure rfl
  let P : F[X] := Polynomial.X ^ (p ^ m) - Polynomial.C ⟨tF0 p, ht_mem⟩
  refine ⟨P, ?_, ?_⟩
  · intro h0
    have hcoeff := congrArg (fun q : F[X] => q.coeff (p ^ m)) h0
    have hpm_pos : 0 < p ^ m := pow_pos hp.out.pos m
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      ↓reduceIte, ite_eq_right_iff.mpr (fun h => (hpm_pos.ne' h).elim), sub_zero,
      Polynomial.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  · simp only [P, Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_C]
    change (tRootF0 p m) ^ (p ^ m) - tF0 p = 0
    rw [tRootF0_pow, sub_self]

/-- The canonical `p^m`-th root `t^{1/p^m}` in `K_alg`. -/
def tRootKalg (p : ℕ) [Fact p.Prime] (m : ℕ) : Kalg p :=
  ⟨tRootF0 p m, tRootF0_mem_Kalg p m⟩

instance instCharPKalg (p : ℕ) [Fact p.Prime] : CharP (Kalg p) p :=
  charP_subfield (p := p) (KalgSubfield p)

instance instPerfectFieldKalg (p : ℕ) [Fact p.Prime] : PerfectField (Kalg p) :=
  relAlgClosure_isPerfect (Subfield.closure ({tF0 p} : Set (F0 p)))

instance henselian_Kalg (p : ℕ) [Fact p.Prime] :
    HenselianLocalRing (ValRing (valKalg p)) :=
  relAlgClosure_isHenselian (valF0 p) (Subfield.closure ({tF0 p} : Set (F0 p)))

theorem resField_Kalg_pow_p (p : ℕ) [Fact p.Prime] (r : ResField (valKalg p)) : r ^ p = r :=
  relAlgClosure_resField_eq_Fp (p := p) (valF0 p) (resField_F0_pow_p p) _ r

/-- The residue field of `K_alg` is canonically isomorphic to `ZMod p`. -/
def resField_Kalg_equiv (p : ℕ) [Fact p.Prime] : ResField (valKalg p) ≃+* ZMod p := by
  classical
  haveI : CharP (ResField (valKalg p)) p := charP_resField (p := p) (valKalg p)
  let φ : ZMod p →+* ResField (valKalg p) := ZMod.castHom (dvd_refl p) (ResField (valKalg p))
  -- Since `r^p = r` for all `r : ResField (valKalg p)`, every element is a root of `X^p - X`,
  -- whose `p` distinct roots are precisely the image of `ZMod p`!
  have hsurj : Function.Surjective φ := by
    let P : (ResField (valKalg p))[X] := Polynomial.X ^ p - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q : (ResField (valKalg p))[X] => q.coeff p) h0
      have h1p : (1 : ℕ) ≠ p := (Fact.out : p.Prime).ne_one.symm
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        ↓reduceIte, h1p, sub_zero, Polynomial.coeff_zero] at h1
      exact one_ne_zero h1
    have hdeg : P.natDegree ≤ p :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (Polynomial.natDegree_X_pow_le p)
          ((Polynomial.natDegree_X_le (R := ResField (valKalg p))).trans
            (Fact.out : p.Prime).one_lt.le))
    let imgs : Finset (ResField (valKalg p)) := Finset.univ.image φ
    have hcard_imgs : imgs.card = p := by
      rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ, ZMod.card]
    have himgs_sub : imgs.val ⊆ P.roots := by
      intro r hr
      rw [Finset.mem_val, Finset.mem_image] at hr
      obtain ⟨c, _, rfl⟩ := hr
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, resField_Kalg_pow_p p (φ c)]
    intro r
    by_contra hnot
    have hr_not_in : r ∉ imgs := by
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨c, _, hc⟩ := hmem
      exact hnot ⟨c, hc⟩
    have hr_root : r ∈ P.roots := by
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, resField_Kalg_pow_p p r]
    let big : Finset (ResField (valKalg p)) := insert r imgs
    have hbig_card : big.card = p + 1 := by
      rw [Finset.card_insert_of_notMem hr_not_in, hcard_imgs]
    have hbig_le : big.card ≤ P.roots.card := by
      have hsub : big.val ≤ P.roots := by
        rw [Multiset.le_iff_subset big.nodup]
        intro x hx
        rw [Finset.mem_val, Finset.mem_insert] at hx
        rcases hx with rfl | hmem
        · exact hr_root
        · exact himgs_sub hmem
      exact Multiset.card_le_card hsub
    have hroots_le : P.roots.card ≤ p := (Polynomial.card_roots' P).trans hdeg
    omega
  exact (RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩).symm

theorem tKalg_ne_zero (p : ℕ) [Fact p.Prime] : tKalg p ≠ 0 :=
  fun h => tF0_ne_zero p (congrArg Subtype.val h)

theorem tKalg_mem_valRing (p : ℕ) [Fact p.Prime] : tKalg p ∈ ValRing (valKalg p) :=
  tF0_mem_valRing p

theorem valKalg_tKalg_lt_one (p : ℕ) [Fact p.Prime] : valKalg p (tKalg p) < 1 :=
  valF0_tF0_lt_one p

theorem Kalg_G2_coset (p : ℕ) [hp : Fact p.Prime] :
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
      ∀ x : Kalg p, x ≠ 0 →
        ∃ i < ℓ, ∃ y : Kalg p, y ≠ 0 ∧ valKalg p (x / (tKalg p ^ i * y ^ ℓ)) = 1 := by
  intro ℓ hℓp hℓne x hx
  have hx0 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨d, m, hxm⟩ := valF0_eq_exp_dyadic p hx0
  have hcop : Nat.Coprime (p ^ m) ℓ :=
    ((hp.out.coprime_iff_not_dvd.mpr fun hdvd =>
      hℓne ((Nat.prime_dvd_prime_iff_eq hp.out hℓp).mp hdvd).symm).pow_left m)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  let iZ : ℤ := (d * u) % (ℓ : ℤ)
  have hℓpos : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast hℓp.pos
  have hiZ_nonneg : 0 ≤ iZ := Int.emod_nonneg _ hℓpos.ne'
  have hiZ_lt : iZ < (ℓ : ℤ) := Int.emod_lt_of_pos _ hℓpos
  let i : ℕ := iZ.toNat
  have hi_lt : i < ℓ := by omega
  have hi_cast : (i : ℤ) = iZ := Int.toNat_of_nonneg hiZ_nonneg
  have hdvd : (ℓ : ℤ) ∣ d - (i : ℤ) * ((p ^ m : ℕ) : ℤ) := by
    have hdiv_eq : (ℓ : ℤ) * (d * u / (ℓ : ℤ)) + iZ = d * u := Int.mul_ediv_add_emod (d * u) (ℓ : ℤ)
    refine ⟨d * v + (d * u / (ℓ : ℤ)) * ((p ^ m : ℕ) : ℤ), ?_⟩
    rw [hi_cast]
    have hsub_eq : d * u - iZ = (ℓ : ℤ) * (d * u / (ℓ : ℤ)) := by linarith
    calc d - iZ * ((p ^ m : ℕ) : ℤ)
        = d * 1 - iZ * ((p ^ m : ℕ) : ℤ) := by ring
      _ = d * (u * ((p ^ m : ℕ) : ℤ) + v * (ℓ : ℤ)) - iZ * ((p ^ m : ℕ) : ℤ) := by rw [huv]
      _ = d * v * (ℓ : ℤ) + (d * u - iZ) * ((p ^ m : ℕ) : ℤ) := by ring
      _ = d * v * (ℓ : ℤ) + ((ℓ : ℤ) * (d * u / (ℓ : ℤ))) * ((p ^ m : ℕ) : ℤ) := by rw [hsub_eq]
      _ = (ℓ : ℤ) * (d * v + (d * u / (ℓ : ℤ)) * ((p ^ m : ℕ) : ℤ)) := by ring
  obtain ⟨q, hq⟩ := hdvd
  let y : Kalg p := (tRootKalg p m) ^ q
  have htRoot_ne : tRootKalg p m ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : Kalg p => ‖z.1‖) h0
    change ‖tRootF0 p m‖ = ‖(0 : F0 p)‖ at h1
    rw [norm_tRootF0, norm_zero] at h1
    exact (Real.exp_pos _).ne' h1
  have hy_ne : y ≠ 0 := zpow_ne_zero q htRoot_ne
  refine ⟨i, hi_lt, y, hy_ne, ?_⟩
  apply NNReal.coe_injective
  change (valF0 p (x.1 / (tF0 p ^ i * y.1 ^ ℓ)) : ℝ) = 1
  rw [← norm_F0_eq_val]
  have hy_norm : ‖y.1‖ = Real.exp (-(q : ℝ) / (p : ℝ) ^ m) := by
    change ‖(tRootF0 p m) ^ q‖ = _
    rw [norm_zpow, norm_tRootF0]
    cases q with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    | negSucc n =>
      rw [zpow_negSucc, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; push_cast; ring
  have hden_norm : ‖tF0 p ^ i * y.1 ^ ℓ‖ = Real.exp (-(d : ℝ) / (p : ℝ) ^ m) := by
    rw [norm_mul, norm_pow, norm_pow, norm_tF0, hy_norm, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add]
    congr 1
    have hqR : (d : ℝ) - (i : ℝ) * (p : ℝ) ^ m = (ℓ : ℝ) * (q : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) hq
      push_cast at this
      exact this
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast hp.out.pos) m
    field_simp
    linarith
  rw [norm_div, hxm, hden_norm, div_self (Real.exp_pos _).ne']

theorem Kalg_G2_nonpow (p : ℕ) [Fact p.Prime] :
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
      ∀ y : Kalg p, y ≠ 0 → valKalg p (tKalg p / y ^ ℓ) ≠ 1 := by
  intro ℓ hℓp hℓne y hy
  exact F0_G2_nonpow p ℓ hℓp hℓne y.1 (fun h => hy (Subtype.ext h))

/-- **`(K_alg, t) ⊨ theoryT0 p`**: the concrete relative algebraic closure `𝔽_p(t)^{alg} ∩ F_0`
models `T₀`! -/
theorem Kalg_models_T0 (p : ℕ) [Fact p.Prime] :
    @Theory.Model L1v (Kalg p) (l1vStructure (valKalg p) (tKalg p)) (theoryT0 p) :=
  lang1vStructure_models_T0 (valKalg p) (resField_Kalg_pow_p p) (tKalg p)
    (tKalg_ne_zero p) (valKalg_tKalg_lt_one p) (Kalg_G2_coset p) (Kalg_G2_nonpow p)

/-- Canonical `L1v`-embedding `K_alg ↪[L1v] F_0` whose underlying map is `Subtype.val`! -/
def embKalgF0 (p : ℕ) [Fact p.Prime] :
    let _ := l1vStructure (valKalg p) (tKalg p)
    let _ := l1vStructure (valF0 p) (tF0 p)
    Kalg p ↪[L1v] F0 p :=
  let _ := l1vStructure (valKalg p) (tKalg p)
  let _ := l1vStructure (valF0 p) (tF0 p)
  have _ : CompatibleL1v (Kalg p) := compatibleL1v_ofSubring (ValRing (valKalg p)) (tKalg p)
  have _ : CompatibleL1v (F0 p) := compatibleL1v_ofSubring (ValRing (valF0 p)) (tF0 p)
  have _ : Kalg p ⊨ theoryT0 p := Kalg_models_T0 p
  have _ : F0 p ⊨ theoryT0 p := F0_models_T0 p
  ((lvalEmb_lifts_to_l1v_iff_relAlgClosed (p := p) (KalgSubfield p).subtype rfl (fun _ => Iff.rfl)).mpr
    (by
      have hr : (KalgSubfield p).subtype.fieldRange = KalgSubfield p := by
        ext x; simp
      rw [hr]
      exact relAlgClosure_isRelAlgClosed _)).choose

theorem embKalgF0_apply (p : ℕ) [Fact p.Prime] (x : Kalg p) :
    let _ := l1vStructure (valKalg p) (tKalg p)
    let _ := l1vStructure (valF0 p) (tF0 p)
    embKalgF0 p x = x.1 := by
  let _ := l1vStructure (valKalg p) (tKalg p)
  let _ := l1vStructure (valF0 p) (tF0 p)
  have _ : CompatibleL1v (Kalg p) := compatibleL1v_ofSubring (ValRing (valKalg p)) (tKalg p)
  have _ : CompatibleL1v (F0 p) := compatibleL1v_ofSubring (ValRing (valF0 p)) (tF0 p)
  have _ : Kalg p ⊨ theoryT0 p := Kalg_models_T0 p
  have _ : F0 p ⊨ theoryT0 p := F0_models_T0 p
  exact congrFun
    ((lvalEmb_lifts_to_l1v_iff_relAlgClosed (p := p) (KalgSubfield p).subtype rfl (fun _ => Iff.rfl)).mpr
      (by
        have hr : (KalgSubfield p).subtype.fieldRange = KalgSubfield p := by
          ext x; simp
        rw [hr]
        exact relAlgClosure_isRelAlgClosed _)).choose_spec x

/-- Canonical `L1v`-embedding `K_alg ↪[L1v] F̂_0`. -/
def embKalgF0Hat (p : ℕ) [Fact p.Prime] :
    let _ := l1vStructure (valKalg p) (tKalg p)
    let _ := l1vStructure (valF0Hat p) (tF0Hat p)
    Kalg p ↪[L1v] F0Hat p :=
  let _ := l1vStructure (valKalg p) (tKalg p)
  let _ := l1vStructure (valF0 p) (tF0 p)
  let _ := l1vStructure (valF0Hat p) (tF0Hat p)
  (embF0F0Hat p).comp (embKalgF0 p)

end FieldKalg

/-! ### Part 5: Concrete Quotient Ring `R_1 = 𝒪_{F_0} / (t) ≃+* 𝒪_{F̂_0} / (t)` -/

section QuotientRingR1

/-- **Concrete `R_1 = 𝒪_{F_0} / (t)`** (`Type 0`), matching `Section8_MainTheorem.decidable_R1_from_components`. -/
abbrev R1 (p : ℕ) [Fact p.Prime] : Type :=
  ValRing (valF0 p) ⧸ Ideal.span ({⟨tF0 p, tF0_mem_valRing p⟩} : Set (ValRing (valF0 p)))

/-- **Concrete `R̂_1 = 𝒪_{F̂_0} / (t)`** (`Type 0`). -/
abbrev R1Hat (p : ℕ) [Fact p.Prime] : Type :=
  ValRing (valF0Hat p) ⧸ Ideal.span ({⟨tF0Hat p, tF0Hat_mem_valRing p⟩} : Set (ValRing (valF0Hat p)))

/-- Canonical ring isomorphism **`𝒪_{F_0} / (t) ≃+* 𝒪_{F̂_0} / (t)`**! -/
def R1EquivR1Hat (p : ℕ) [Fact p.Prime] : R1 p ≃+* R1Hat p := by
  let I₀ : Ideal (ValRing (valF0 p)) := Ideal.span ({⟨tF0 p, tF0_mem_valRing p⟩} : Set _)
  let I₁ : Ideal (ValRing (valF0Hat p)) := Ideal.span ({⟨tF0Hat p, tF0Hat_mem_valRing p⟩} : Set _)
  let coeR : ValRing (valF0 p) →+* ValRing (valF0Hat p) :=
    { toFun := fun x => ⟨coeF0ToF0Hat p x.1, by
        change valF0Hat p (coeF0ToF0Hat p x.1) ≤ 1; rw [valF0Hat_coe]; exact x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  let fwd : R1 p →+* R1Hat p :=
    Ideal.Quotient.lift I₀ ((Ideal.Quotient.mk I₁).comp coeR) (fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨q, hq⟩ := hx
      change Ideal.Quotient.mk I₁ (coeR x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨coeR q, ?_⟩
      have h1 := congrArg coeR hq
      simpa [map_mul, coeR, tF0Hat] using h1)
  have hinj : Function.Injective fwd := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    change Ideal.Quotient.mk I₁ (coeR x) = 0 at hr
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hr
    obtain ⟨q, hq⟩ := hr
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hx_le : ‖x.1‖ ≤ ‖tF0 p‖ := by
      rw [← norm_coeF0ToF0Hat, ← norm_coeF0ToF0Hat]
      have hval := congrArg Subtype.val hq
      change coeF0ToF0Hat p x.1 = tF0Hat p * q.1 at hval
      rw [hval, norm_mul]
      have hq_le : ‖q.1‖ ≤ 1 := by rw [norm_F0Hat_eq_val]; exact q.2
      exact (mul_le_mul_of_nonneg_left hq_le (norm_nonneg _)).trans_eq (mul_one _)
    have hdiv_mem : x.1 / tF0 p ∈ ValRing (valF0 p) := by
      change (valF0 p (x.1 / tF0 p) : ℝ) ≤ 1
      rw [← norm_F0_eq_val, norm_div]
      exact (div_le_one (norm_pos_iff.mpr (tF0_ne_zero p))).mpr hx_le
    refine ⟨⟨x.1 / tF0 p, hdiv_mem⟩, Subtype.ext ?_⟩
    change x.1 = tF0 p * (x.1 / tF0 p)
    exact (mul_div_cancel₀ x.1 (tF0_ne_zero p)).symm
  have hsurj : Function.Surjective fwd := by
    intro r
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp (denseRange_coeF0ToF0Hat p) z.1
      (Real.exp (-1)) (Real.exp_pos _)
    rw [dist_eq_norm] at hx
    have hx_mem : x ∈ ValRing (valF0 p) := by
      change (valF0 p x : ℝ) ≤ 1
      rw [← norm_F0_eq_val, ← norm_coeF0ToF0Hat]
      have hsplit : coeF0ToF0Hat p x = z.1 + -(z.1 - coeF0ToF0Hat p x) := by ring
      rw [hsplit]
      have hz_le : ‖z.1‖ ≤ 1 := by rw [norm_F0Hat_eq_val]; exact z.2
      have hexp_le1 : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le hz_le (by rw [norm_neg]; exact hx.le.trans hexp_le1))
    refine ⟨Ideal.Quotient.mk I₀ ⟨x, hx_mem⟩, ?_⟩
    change Ideal.Quotient.mk I₁ (coeR ⟨x, hx_mem⟩) = Ideal.Quotient.mk I₁ z
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hq_mem : (coeF0ToF0Hat p x - z.1) / tF0Hat p ∈ ValRing (valF0Hat p) := by
      change (valF0Hat p _ : ℝ) ≤ 1
      rw [← norm_F0Hat_eq_val, norm_div, norm_tF0Hat, norm_sub_rev]
      exact (div_le_one (Real.exp_pos _)).mpr hx.le
    refine ⟨⟨(coeF0ToF0Hat p x - z.1) / tF0Hat p, hq_mem⟩, Subtype.ext ?_⟩
    change coeF0ToF0Hat p x - z.1 = tF0Hat p * ((coeF0ToF0Hat p x - z.1) / tF0Hat p)
    exact (mul_div_cancel₀ _ (tF0Hat_ne_zero p)).symm
  exact RingEquiv.ofBijective fwd ⟨hinj, hsurj⟩

/-- `R_1` and `𝒪_{F̂_0} / (t)` have identical first-order ring theories (`Lring`). -/
theorem completeTheory_R1_eq_R1Hat (p : ℕ) [Fact p.Prime] :
    let _ := lringStructure (R1 p)
    let _ := lringStructure (R1Hat p)
    Lring.completeTheory (R1 p) = Lring.completeTheory (R1Hat p) := by
  let _ := lringStructure (R1 p)
  let _ := lringStructure (R1Hat p)
  let e : R1 p ≃+* R1Hat p := R1EquivR1Hat p
  let eL : R1 p ≃[Lring] R1Hat p :=
    { toEquiv := e.toEquiv
      map_fun' := fun {n} f x => by
        cases f with
        | zero => exact map_zero e
        | one => exact map_one e
        | neg => exact map_neg e (x 0)
        | add => exact map_add e (x 0) (x 1)
        | mul => exact map_mul e (x 0) (x 1)
      map_rel' := fun {n} r => nomatch r }
  exact eL.toElementaryEmbedding.elementarilyEquivalent

/-- Direct bridge to `Section8_MainTheorem.decidable_quotientRing_of_decidable_Lval` for `R_1`. -/
theorem decidable_R1_of_decidable_F0 (p : ℕ) [Fact p.Prime]
    (hDec : let _ := lvalStructureOfSubring (ValRing (valF0 p)) (tF0 p)
            IsDecidableTheory canonEncLval (Lval.completeTheory (F0 p))) :
    let _ := lringStructure (R1 p)
    IsDecidableTheory canonEncLring (Lring.completeTheory (R1 p)) :=
  decidable_quotientRing_of_decidable_Lval (ValRing (valF0 p)) (tF0 p)
    (tF0_mem_valRing p) hDec

/-- Direct bridge to `Section8_MainTheorem.decidable_quotientRing_of_decidable_Lval` for `𝒪_{F̂_0} / (t)`. -/
theorem decidable_R1Hat_of_decidable_F0Hat (p : ℕ) [Fact p.Prime]
    (hDec : let _ := lvalStructureOfSubring (ValRing (valF0Hat p)) (tF0Hat p)
            IsDecidableTheory canonEncLval (Lval.completeTheory (F0Hat p))) :
    let _ := lringStructure (R1Hat p)
    IsDecidableTheory canonEncLring (Lring.completeTheory (R1Hat p)) :=
  decidable_quotientRing_of_decidable_Lval (ValRing (valF0Hat p)) (tF0Hat p)
    (tF0Hat_mem_valRing p) hDec

end QuotientRingR1

/-! ### Part 6: Concrete Section 5 Tate Residue-Trace Bridge on `F̂_0` and All Finite Extensions -/

section ConcreteSection5TateBridge

/-! #### 6A. Subfield Ultrametric Norm, Artin–Schreier Newton–Hensel, & Residue Finiteness -/

/-- Induced `NormedField` structure on any subfield `S ≤ K` of a normed field, sharing the
canonical subtype `MetricSpace` / `UniformSpace` (zero uniform-space diamond with `IsClosed.completeSpace_coe`). -/
@[instance_reducible]
private def subfieldNormedField {K : Type*} [NormedField K] (S : Subfield K) : NormedField S :=
  { (inferInstance : Field S), (inferInstance : MetricSpace S) with
    norm := fun x => ‖x.1‖
    dist_eq := fun x y => by
      change dist x.1 y.1 = ‖(-x.1) + y.1‖
      rw [dist_eq_norm, norm_sub_rev, sub_eq_add_neg, add_comm]
    norm_mul := fun x y => norm_mul x.1 y.1 }

private theorem subfieldIsUltrametricDist {K : Type*} [NormedField K] [IsUltrametricDist K]
    (S : Subfield K) :
    let _ := subfieldNormedField S
    IsUltrametricDist S :=
  { dist_triangle_max := fun x y z => IsUltrametricDist.dist_triangle_max x.1 y.1 z.1 }

/-- In any complete ultrametric normed field `L` of characteristic `p`, every `δ : L` with `‖δ‖ < 1`
lies in `℘(L)` (immediate from `newton_hensel_complete` applied to `X^p - X - δ` at `a = 0`). -/
private lemma exists_wp_eq_of_norm_lt_one_complete {p : ℕ} [hp : Fact p.Prime]
    {L : Type*} [NormedField L] [CharP L p] [CompleteSpace L] [IsUltrametricDist L]
    {δ : L} (hδ : ‖δ‖ < 1) :
    ∃ u : L, Section5.wp p u = δ := by
  let R := ValRing (valOfNorm L)
  have hδ_mem : δ ∈ R := by
    change (valOfNorm L δ : ℝ) ≤ 1
    change ‖δ‖ ≤ 1
    exact hδ.le
  let δR : R := ⟨δ, hδ_mem⟩
  let f : R[X] := Polynomial.X ^ p - Polynomial.X - Polynomial.C δR
  have hfev : f.eval 0 = -δR := by
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      zero_pow hp.out.ne_zero, sub_self, zero_sub]
  have hf'ev : f.derivative.eval 0 = -1 := by
    have hpR : (p : R) = 0 := by
      apply Subtype.ext
      change ((p : R) : L) = 0
      simp
    have hder : f.derivative = -1 := by
      simp only [f, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
        Polynomial.derivative_C, hpR, map_zero, zero_mul, zero_sub, sub_zero]
    rw [hder, Polynomial.eval_neg, Polynomial.eval_one]
  have hlt : ‖((f.eval 0 : R) : L)‖ < ‖((f.derivative.eval 0 : R) : L)‖ ^ 2 := by
    rw [hfev, hf'ev]
    change ‖-δ‖ < ‖-(1 : L)‖ ^ 2
    rw [norm_neg, norm_neg, norm_one, one_pow]
    exact hδ
  obtain ⟨b, hb_root, _⟩ := newton_hensel_complete f 0 hlt
  refine ⟨b.1, ?_⟩
  have hval := congrArg Subtype.val hb_root
  simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hval
  change b.1 ^ p - b.1 - δ = 0 at hval
  exact sub_eq_zero.mp hval

/-- General `L₀ ∩ ℘(K'') = ℘(L₀)` criterion for any closed subfield `L₀` of a complete ultrametric
field `K''` of characteristic `p` whose `p^k`-th roots are dense in `K''`. -/
private lemma wp_inter_of_closed_approx {p : ℕ} [hp : Fact p.Prime]
    {K'' : Type*} [NormedField K''] [CharP K'' p] [CompleteSpace K''] [IsUltrametricDist K'']
    (L₀ : Subfield K'') (hClosed : IsClosed (L₀ : Set K''))
    (happrox : ∀ (z : K'') {ε : ℝ}, 0 < ε →
      ∃ (z_fin : K'') (k : ℕ), z_fin ^ (p ^ k) ∈ L₀ ∧ ‖z - z_fin‖ < ε) :
    ∀ x : L₀, Section5.InWP p x.1 → ∃ z : L₀, Section5.wp p z.1 = x.1 := by
  let _ : NormedField L₀ := subfieldNormedField L₀
  have _ : IsUltrametricDist L₀ := subfieldIsUltrametricDist L₀
  have _ : CompleteSpace L₀ := hClosed.completeSpace_coe
  have _ : CharP L₀ p := charP_subfield (p := p) L₀
  have _ : ExpChar K'' p := .prime hp.out
  intro x ⟨z, hz⟩
  obtain ⟨z_fin, k, hz_fin_mem, hdist⟩ := happrox z zero_lt_one
  let y : L₀ := ⟨z_fin ^ (p ^ k), hz_fin_mem⟩
  let δ : L₀ := x ^ (p ^ k) - (y ^ p - y)
  have hδ_eq : (δ : K'') = (Section5.wp p (z - z_fin)) ^ (p ^ k) := by
    change x.1 ^ (p ^ k) - ((z_fin ^ (p ^ k)) ^ p - z_fin ^ (p ^ k)) = _
    rw [← hz, Section5.wp_sub, sub_pow_expChar_pow,
      ← Section5.wp_pow_char_pow (p := p) z_fin k]
    rfl
  have hδ_lt1 : ‖δ‖ < 1 := by
    change ‖(δ : K'')‖ < 1
    rw [hδ_eq, norm_pow]
    have hw_lt1 : ‖Section5.wp p (z - z_fin)‖ < 1 := by
      change ‖(z - z_fin) ^ p - (z - z_fin)‖ < 1
      have hp_lt1 : ‖(z - z_fin) ^ p‖ < 1 := by
        rw [norm_pow]
        calc ‖z - z_fin‖ ^ p ≤ ‖z - z_fin‖ ^ 1 :=
              pow_le_pow_of_le_one (norm_nonneg _) hdist.le hp.out.one_lt.le
          _ = ‖z - z_fin‖ := pow_one _
          _ < 1 := hdist
      exact (Section5.norm_sub_le_max_ultra _ _).trans_lt (max_lt hp_lt1 hdist)
    calc ‖Section5.wp p (z - z_fin)‖ ^ (p ^ k)
        ≤ ‖Section5.wp p (z - z_fin)‖ ^ 1 :=
          pow_le_pow_of_le_one (norm_nonneg _) hw_lt1.le (Nat.one_le_pow k p hp.out.pos)
      _ = ‖Section5.wp p (z - z_fin)‖ := pow_one _
      _ < 1 := hw_lt1
  obtain ⟨u, hu⟩ := exists_wp_eq_of_norm_lt_one_complete (p := p) hδ_lt1
  let s : L₀ := ∑ j ∈ Finset.range k, x ^ (p ^ j)
  have hs_wp : Section5.wp p s = x ^ (p ^ k) - x := by
    have htele : ∀ n : ℕ, Section5.wp p (∑ j ∈ Finset.range n, x ^ (p ^ j)) = x ^ (p ^ n) - x := by
      intro n
      induction n with
      | zero => simp [Section5.wp_zero]
      | succ n ih =>
        rw [Finset.sum_range_succ, Section5.wp_add, ih]
        have hstep : Section5.wp p (x ^ (p ^ n)) = x ^ (p ^ (n + 1)) - x ^ (p ^ n) := by
          simp only [Section5.wp, ← pow_mul, pow_succ]
        rw [hstep]; ring
    exact htele k
  refine ⟨y + u - s, ?_⟩
  have hwp_L0 : Section5.wp p (y + u - s) = x := by
    rw [Section5.wp_sub, Section5.wp_add, hu, hs_wp]
    dsimp only [δ, Section5.wp]
    ring
  exact congrArg Subtype.val hwp_L0

/-- Residue-field finiteness for any finite extension `L₀ / K₀` of valued fields where `ResField vK ≃+* ZMod p`:
any `d + 1` elements of `ResField vL` are `ResField vK`-linearly dependent (where `d = finrank K₀ L₀`),
so `ResField vL` is a finite-dimensional vector space over `ZMod p`, hence `Finite`. -/
private lemma finite_resField_of_finite_ext {p : ℕ} [Fact p.Prime]
    {K₀ L₀ : Type} [Field K₀] [Field L₀] [Algebra K₀ L₀] [Module.Finite K₀ L₀]
    (vK : Valuation K₀ ℝ≥0) (vL : Valuation L₀ ℝ≥0)
    (hcompat : ∀ x : K₀, vL (algebraMap K₀ L₀ x) = vK x)
    (hkK : Nonempty (ResField vK ≃+* ZMod p)) :
    Finite (ResField vL) := by
  classical
  obtain ⟨eK⟩ := hkK
  have _ : Finite (ResField vK) := Finite.of_equiv (ZMod p) eK.symm.toEquiv
  let fR : ValRing vK →+* ValRing vL :=
    { toFun := fun x => ⟨algebraMap K₀ L₀ x.1, by
        change vL (algebraMap K₀ L₀ x.1) ≤ 1; rw [hcompat]; exact x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  have _ : IsLocalHom fR := ⟨fun a ha => by
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp ha
    have hv1 : vL (algebraMap K₀ L₀ a.1) = 1 := by
      have hmul : algebraMap K₀ L₀ a.1 * u.1 = 1 := congrArg Subtype.val hu
      have h1 : vL (algebraMap K₀ L₀ a.1) * vL u.1 = 1 := by
        rw [← map_mul, hmul, map_one]
      have ha_le : vL (algebraMap K₀ L₀ a.1) ≤ 1 := by rw [hcompat]; exact a.2
      have hu_le : vL u.1 ≤ 1 := u.2
      apply le_antisymm ha_le
      by_contra hlt
      push Not at hlt
      have hprod_lt : vL (algebraMap K₀ L₀ a.1) * vL u.1 < 1 := by
        calc vL (algebraMap K₀ L₀ a.1) * vL u.1 ≤ vL (algebraMap K₀ L₀ a.1) * 1 :=
              mul_le_mul_of_nonneg_left hu_le bot_le
          _ = vL (algebraMap K₀ L₀ a.1) := mul_one _
          _ < 1 := hlt
      rw [h1] at hprod_lt; exact lt_irrefl 1 hprod_lt
    have hvK1 : vK a.1 = 1 := by rwa [← hcompat]
    have ha_ne : a.1 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hvK1; exact zero_ne_one hvK1
    refine isUnit_iff_exists_inv.mpr ⟨⟨a.1⁻¹, ?_⟩, Subtype.ext (mul_inv_cancel₀ ha_ne)⟩
    change vK a.1⁻¹ ≤ 1
    rw [map_inv₀, hvK1, inv_one]⟩
  let φ : ResField vK →+* ResField vL := IsLocalRing.ResidueField.map fR
  let _ : Algebra (ResField vK) (ResField vL) := φ.toAlgebra
  let d : ℕ := Module.finrank K₀ L₀
  -- Any `d + 1` elements of `ResField vL` are `(ResField vK)`-linearly dependent!
  have hnot_li : ∀ r : Fin (d + 1) → ResField vL, ¬ LinearIndependent (ResField vK) r := by
    intro r hli
    have hlift : ∀ i : Fin (d + 1), ∃ y : ValRing vL, resMap vL y = r i := fun i =>
      Ideal.Quotient.mk_surjective (r i)
    choose y hy using hlift
    have hdep : ¬ LinearIndependent K₀ (fun i : Fin (d + 1) => (y i : L₀)) := by
      intro hliK
      have hcard := hliK.fintype_card_le_finrank
      rw [Fintype.card_fin] at hcard
      omega
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨c, hc_sum, j_ne, hcj_ne⟩ := hdep
    -- Choose `i₀` maximizing `vK (c i)`:
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1)))
      (fun i => vK (c i)) Finset.univ_nonempty
    have hci₀_ne : c i₀ ≠ 0 := by
      intro h0
      have hle := hi₀_max j_ne (Finset.mem_univ j_ne)
      rw [h0, map_zero] at hle
      have hvj_pos : 0 < vK (c j_ne) := zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr hcj_ne)
      exact not_lt_of_ge hle hvj_pos
    let a : Fin (d + 1) → ValRing vK := fun i =>
      ⟨c i / c i₀, by
        change vK (c i / c i₀) ≤ 1
        rw [map_div₀]
        have hpos : 0 < vK (c i₀) := zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr hci₀_ne)
        exact (div_le_one₀ hpos).mpr (hi₀_max i (Finset.mem_univ i))⟩
    have ha_i₀ : a i₀ = 1 := Subtype.ext (div_self hci₀_ne)
    have hsum_R : ∑ i : Fin (d + 1), fR (a i) * y i = 0 := by
      apply Subtype.ext
      change (ValRing vL).subtype (∑ i : Fin (d + 1), fR (a i) * y i) = 0
      rw [map_sum (ValRing vL).subtype]
      change ∑ i : Fin (d + 1), algebraMap K₀ L₀ (c i / c i₀) * (y i : L₀) = 0
      have hdiv : ∑ i : Fin (d + 1), algebraMap K₀ L₀ (c i / c i₀) * (y i : L₀) =
          algebraMap K₀ L₀ (c i₀)⁻¹ * ∑ i : Fin (d + 1), c i • (y i : L₀) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [div_eq_mul_inv, map_mul, Algebra.smul_def]; ring
      rw [hdiv, hc_sum, mul_zero]
    have hsum_res : ∑ i : Fin (d + 1), (resMap vK (a i)) • r i = 0 := by
      have hmap := congrArg (resMap vL) hsum_R
      rw [map_sum, map_zero] at hmap
      rw [← hmap]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Algebra.smul_def, hy i]
      congr 1
    rw [Fintype.linearIndependent_iff] at hli
    have hzero := hli (fun i => resMap vK (a i)) hsum_res i₀
    rw [ha_i₀, map_one] at hzero
    exact one_ne_zero hzero
  -- Let `B` be a `(ResField vK)`-basis of `ResField vL`; its index set must be finite!
  let B := Module.Basis.ofVectorSpace (ResField vK) (ResField vL)
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex (ResField vK) (ResField vL)) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let emb : ℕ ↪ Module.Basis.ofVectorSpaceIndex (ResField vK) (ResField vL) :=
      Infinite.natEmbedding _
    let embFin : Fin (d + 1) ↪ Module.Basis.ofVectorSpaceIndex (ResField vK) (ResField vL) :=
      ⟨fun i => emb i.1, fun i j h => Fin.ext (emb.injective h)⟩
    exact hnot_li (B ∘ embFin) (B.linearIndependent.comp embFin embFin.injective)
  have _ := hfin_idx
  exact Finite.of_equiv
    (Module.Basis.ofVectorSpaceIndex (ResField vK) (ResField vL) → ResField vK)
    B.equivFun.symm.toEquiv

/-! #### 6B. Local-Field Subfields `subLaurentF0Hat p m = 𝔽_p((t^{1/p^m})) ⊆ F̂_0` -/

/-- Canonical ring embedding `𝔽_p((t)) →+* F̂_0` sending `X ↦ t^{1/p^m}`. -/
def embLaurentF0Hat (p : ℕ) [Fact p.Prime] (m : ℕ) : BaseLaurent p →+* F0Hat p :=
  (coeF0ToF0Hat p).comp (embLaurentF0 p m)

/-- The `m`-th local-field subfield `𝔽_p((t^{1/p^m})) ⊆ F̂_0`. -/
def subLaurentF0Hat (p : ℕ) [Fact p.Prime] (m : ℕ) : Subfield (F0Hat p) :=
  (embLaurentF0Hat p m).fieldRange

/-- The canonical uniformizer `t^{1/p^m}` inside `subLaurentF0Hat p m`. -/
def tRootF0Hat (p : ℕ) [Fact p.Prime] (m : ℕ) : subLaurentF0Hat p m :=
  ⟨coeF0ToF0Hat p (tRootF0 p m), ⟨HahnSeries.single 1 1, rfl⟩⟩

theorem tRootF0Hat_pow (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ((tRootF0Hat p m : subLaurentF0Hat p m) : F0Hat p) ^ (p ^ m) = tF0Hat p := by
  change (coeF0ToF0Hat p (tRootF0 p m)) ^ (p ^ m) = coeF0ToF0Hat p (tF0 p)
  rw [← map_pow, tRootF0_pow]

theorem norm_embLaurentF0Hat_of_ne_zero (p : ℕ) [Fact p.Prime] (m : ℕ)
    {a : BaseLaurent p} (ha : a ≠ 0) :
    ‖embLaurentF0Hat p m a‖ = Real.exp (-(a.order : ℝ) / (p : ℝ) ^ m) := by
  change ‖coeF0ToF0Hat p (embLaurentF0 p m a)‖ = _
  rw [norm_coeF0ToF0Hat, norm_F0_eq_val, valF0_embLaurentF0_of_ne_zero p m ha]

theorem norm_embLaurentF0Hat_pow (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (a : BaseLaurent p) :
    ‖embLaurentF0Hat p m a‖ ^ (p ^ m) = ‖(⟨a⟩ : ExpLaurent p)‖ := by
  rw [norm_expLaurent_eq]
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero, norm_zero, NNReal.coe_zero,
      zero_pow (pow_ne_zero m hp.out.ne_zero)]
  · rw [norm_embLaurentF0Hat_of_ne_zero p m ha, valLaurent_apply_of_ne_zero p ha,
      ← Real.exp_nat_mul, Nat.cast_pow]
    congr 1
    have hpm : (p : ℝ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast hp.out.ne_zero)
    field_simp

theorem subLaurentF0Hat_val_discrete (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∀ y : subLaurentF0Hat p m, y.1 ≠ 0 → ∃ d : ℤ, ‖y.1‖ = Real.exp (-(d : ℝ) / (p : ℝ) ^ m) := by
  intro y hy
  obtain ⟨a, ha⟩ := y.2
  have ha_ne : a ≠ 0 := fun h0 => hy (by rw [← ha, h0, map_zero])
  refine ⟨a.order, ?_⟩
  rw [← ha]
  exact norm_embLaurentF0Hat_of_ne_zero p m ha_ne

theorem embLaurentF0Hat_le (p : ℕ) [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n) (a : BaseLaurent p) :
    embLaurentF0Hat p m a = embLaurentF0Hat p n (a ^ (p ^ (n - m))) := by
  change coeF0ToF0Hat p (embLaurentF0 p m a) = coeF0ToF0Hat p (embLaurentF0 p n (a ^ (p ^ (n - m))))
  rw [embLaurentF0_le p hmn]

theorem subLaurentF0Hat_mono (p : ℕ) [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n) :
    subLaurentF0Hat p m ≤ subLaurentF0Hat p n := by
  rintro _ ⟨a, rfl⟩
  exact ⟨a ^ (p ^ (n - m)), (embLaurentF0Hat_le p hmn a).symm⟩

/-- `subLaurentF0Hat p m` is a CLOSED subfield of complete `F̂_0` (homeomorphic to complete `ExpLaurent p`). -/
theorem isClosed_subLaurentF0Hat (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    IsClosed (subLaurentF0Hat p m : Set (F0Hat p)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu htend
  have hex : ∀ n : ℕ, ∃ a : BaseLaurent p, embLaurentF0Hat p m a = u n := fun n => hu n
  choose a ha using hex
  have hca_u : CauchySeq u := htend.cauchySeq
  have hca_a : CauchySeq (fun n => (⟨a n⟩ : ExpLaurent p)) := by
    rw [Metric.cauchySeq_iff] at hca_u ⊢
    intro ε hε
    have hε' : 0 < ε ^ ((1 : ℝ) / (p : ℝ) ^ m) := Real.rpow_pos_of_pos hε _
    obtain ⟨N, hN⟩ := hca_u (ε ^ ((1 : ℝ) / (p : ℝ) ^ m)) hε'
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    have hdiff : ‖(⟨a i⟩ : ExpLaurent p) - ⟨a j⟩‖ = ‖u i - u j‖ ^ (p ^ m) := by
      change ‖(⟨a i - a j⟩ : ExpLaurent p)‖ = _
      rw [← norm_embLaurentF0Hat_pow p m (a i - a j), map_sub, ha i, ha j]
    rw [hdiff]
    have hdist_ij : ‖u i - u j‖ < ε ^ ((1 : ℝ) / (p : ℝ) ^ m) := by
      simpa [dist_eq_norm] using hN i hi j hj
    have hpm_pos : 0 < p ^ m := pow_pos hp.out.pos m
    have hpow_lt : ‖u i - u j‖ ^ (p ^ m) < (ε ^ ((1 : ℝ) / (p : ℝ) ^ m)) ^ (p ^ m) :=
      pow_lt_pow_left₀ hdist_ij (norm_nonneg _) hpm_pos.ne'
    have hrhs : (ε ^ ((1 : ℝ) / (p : ℝ) ^ m)) ^ (p ^ m) = ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, Nat.cast_pow]
      have hpm_ne : (p : ℝ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast hp.out.ne_zero)
      rw [one_div_mul_cancel hpm_ne, Real.rpow_one]
    rwa [hrhs] at hpow_lt
  obtain ⟨a_lim, ha_lim⟩ := cauchySeq_tendsto_of_complete hca_a
  have hu_lim : Tendsto u atTop (nhds (embLaurentF0Hat p m a_lim.val)) := by
    rw [Metric.tendsto_atTop] at ha_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := ha_lim (ε ^ (p ^ m)) (pow_pos hε _)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← ha n, ← map_sub]
    have hpow_eq : ‖embLaurentF0Hat p m (a n - a_lim.val)‖ ^ (p ^ m) =
        dist (⟨a n⟩ : ExpLaurent p) a_lim := by
      rw [norm_embLaurentF0Hat_pow p m, dist_eq_norm]; rfl
    have hlt : ‖embLaurentF0Hat p m (a n - a_lim.val)‖ ^ (p ^ m) < ε ^ (p ^ m) := by
      rw [hpow_eq]; exact hN n hn
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (pow_le_pow_left₀ hε.le hge (p ^ m)) hlt
  have hzeq : z = embLaurentF0Hat p m a_lim.val := tendsto_nhds_unique htend hu_lim
  exact ⟨a_lim.val, hzeq.symm⟩

@[instance_reducible]
private def subLaurentF0Hat_nontriviallyNormedField (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    NontriviallyNormedField (subLaurentF0Hat p m) :=
  { subfieldNormedField (subLaurentF0Hat p m) with
    non_trivial := ⟨(tRootF0Hat p m)⁻¹, by
      change 1 < ‖((tRootF0Hat p m : subLaurentF0Hat p m) : F0Hat p)⁻¹‖
      have hnorm : ‖((tRootF0Hat p m : subLaurentF0Hat p m) : F0Hat p)‖ =
          Real.exp (-(1 : ℝ) / (p : ℝ) ^ m) := by
        have h1 : ((tRootF0Hat p m : subLaurentF0Hat p m) : F0Hat p) =
            embLaurentF0Hat p m (HahnSeries.single 1 1) := rfl
        rw [h1, norm_embLaurentF0Hat_of_ne_zero p m (HahnSeries.single_ne_zero one_ne_zero)]
        have hord : (HahnSeries.single 1 (1 : ZMod p) : BaseLaurent p).order = 1 := by
          have htop := HahnSeries.orderTop_single (a := (1 : ℤ)) (one_ne_zero : (1 : ZMod p) ≠ 0)
          exact WithTop.coe_injective
            ((HahnSeries.order_eq_orderTop_of_ne_zero (HahnSeries.single_ne_zero one_ne_zero)).trans htop)
        rw [hord]; norm_num
      rw [norm_inv, hnorm, ← Real.exp_neg, Real.one_lt_exp_iff]
      have hpos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast hp.out.pos) m
      rw [neg_div, neg_neg]
      exact div_pos zero_lt_one hpos⟩ }

/-- `subLaurentF0Hat p m` has Henselian discrete valuation ring and residue field `≃+* ZMod p`. -/
private lemma subLaurentF0Hat_vK_henselian_and_resField (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    let K₀ := subLaurentF0Hat p m
    let vK : Valuation K₀ ℝ≥0 :=
      { toFun := fun y => ‖y.1‖₊
        map_zero' := by simp
        map_one' := by simp
        map_mul' := fun x y => by simp
        map_add_le_max' := fun x y => by
          exact_mod_cast IsUltrametricDist.norm_add_le_max x.1 y.1 }
    HenselianLocalRing (ValRing vK) ∧ Nonempty (ResField vK ≃+* ZMod p) := by
  let K₀ := subLaurentF0Hat p m
  let _ : NormedField K₀ := subfieldNormedField K₀
  have _ : IsUltrametricDist K₀ := subfieldIsUltrametricDist K₀
  have _ : CompleteSpace K₀ := (isClosed_subLaurentF0Hat p m).completeSpace_coe
  let vK : Valuation K₀ ℝ≥0 :=
    { toFun := fun y => ‖y.1‖₊
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun x y => by simp
      map_add_le_max' := fun x y => by
        exact_mod_cast IsUltrametricDist.norm_add_le_max x.1 y.1 }
  have hvK_eq : vK = valOfNorm K₀ := by
    ext y; rfl
  refine ⟨?_, ?_⟩
  · show HenselianLocalRing (ValRing vK)
    rw [hvK_eq]
    exact henselianLocalRing_of_complete_ultrametric K₀
  · show Nonempty (ResField vK ≃+* ZMod p)
    have _ : CharP (ResField vK) p := by
      have _ : CharP K₀ p := charP_subfield (p := p) K₀
      exact charP_resField (p := p) vK
    let φ : ZMod p →+* ResField vK := ZMod.castHom (dvd_refl p) (ResField vK)
    have hsurj : Function.Surjective φ := by
      intro r
      obtain ⟨yR, rfl⟩ := Ideal.Quotient.mk_surjective r
      obtain ⟨a, ha⟩ := yR.1.2
      have ha_le1 : (valLaurent p a : ℝ) ≤ 1 := by
        have h1 : ‖yR.1.1‖ ≤ 1 := yR.2
        rw [← ha] at h1
        have hpow : ‖embLaurentF0Hat p m a‖ ^ (p ^ m) ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) h1
        rw [norm_embLaurentF0Hat_pow, norm_expLaurent_eq] at hpow
        exact hpow
      have ha_nn : ∀ n : ℤ, n < 0 → a.coeff n = 0 := by
        have hle0 : (valLaurent p a : ℝ) ≤ Real.exp (-(0 : ℤ)) := by simpa using ha_le1
        exact (valLaurent_le_exp_neg_iff p 0).mp hle0
      let c : ZMod p := a.coeff 0
      refine ⟨c, ?_⟩
      have _ : CharP (ValRing vK) p := by
        have _ : CharP K₀ p := charP_subfield (p := p) K₀
        exact charP_valRing (p := p) vK
      let ψ : ZMod p →+* ValRing vK := ZMod.castHom (dvd_refl p) (ValRing vK)
      have hφ_eq : φ c = resMap vK (ψ c) := by
        have hhom : φ = (resMap vK).comp ψ := Subsingleton.elim _ _
        exact RingHom.congr_fun hhom c
      rw [hφ_eq]
      change resMap vK (ψ c) = resMap vK yR
      rw [← sub_eq_zero, ← RingHom.map_sub (resMap vK), resMap_eq_zero_iff]
      -- Show `((ψ c : K₀) : F0Hat p) = embLaurentF0Hat p m (single 0 c)`:
      have hψ_val : ((ψ c : K₀) : F0Hat p) = embLaurentF0Hat p m (HahnSeries.single 0 c) := by
        let single0 : ZMod p →+* BaseLaurent p := ZMod.castHom (dvd_refl p) (BaseLaurent p)
        have hsingle0_eq : single0 c = HahnSeries.single 0 c := by
          have hhom : single0 = HahnSeries.C := Subsingleton.elim _ _
          exact RingHom.congr_fun hhom c
        have hhom2 : (K₀.subtype.comp (ValRing vK).subtype).comp ψ =
            (embLaurentF0Hat p m).comp single0 := Subsingleton.elim _ _
        rw [← hsingle0_eq]
        exact RingHom.congr_fun hhom2 c
      change (vK ((ψ c : K₀) - yR.1) : ℝ) < 1
      change ‖((ψ c : K₀) : F0Hat p) - yR.1.1‖ < 1
      rw [hψ_val, ← ha, ← map_sub]
      by_cases hdiff : HahnSeries.single 0 c - a = 0
      · rw [hdiff, map_zero, norm_zero]; exact zero_lt_one
      · have hord_ge1 : (1 : ℤ) ≤ (HahnSeries.single 0 c - a).order := by
          have hlt1 : ∀ n : ℤ, n < 1 → (HahnSeries.single 0 c - a).coeff n = 0 := by
            intro n hn
            rw [HahnSeries.coeff_sub]
            by_cases hn0 : n = 0
            · subst hn0; simp [c]
            · have hn_neg : n < 0 := by omega
              rw [HahnSeries.coeff_single_of_ne hn0, ha_nn n hn_neg, sub_zero]
          have hle1 := (valLaurent_le_exp_neg_iff p 1).mpr hlt1
          rw [valLaurent_apply_of_ne_zero p hdiff, Real.exp_le_exp] at hle1
          push_cast at hle1
          have : (1 : ℝ) ≤ ((HahnSeries.single 0 c - a).order : ℝ) := by linarith
          exact_mod_cast this
        rw [norm_embLaurentF0Hat_of_ne_zero p m hdiff, Real.exp_lt_one_iff]
        have hpos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast hp.out.pos) m
        have hord_pos : (0 : ℝ) < ((HahnSeries.single 0 c - a).order : ℝ) := by
          have : (1 : ℝ) ≤ ((HahnSeries.single 0 c - a).order : ℝ) := by exact_mod_cast hord_ge1
          linarith
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hord_pos) hpos
    exact ⟨(RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩).symm⟩

/-! #### 6C. Concrete `Section5.TateResidueTrace` on `F̂_0` (`K'' = F̂_0`) -/

/-- **Concrete `Section5.TateResidueTrace p (F0Hat p) (F0Hat p) (tF0Hat p)`** (base case `K'' = F̂_0`),
constructed 100% unconditionally from `TateResidue.section5TateResidueTraceOfTower`! -/
def F0Hat_tateResidueTrace_self (p : ℕ) [Fact p.Prime] :
    Section5.TateResidueTrace p (F0Hat p) (F0Hat p) (tF0Hat p) := by
  let K₀ := subLaurentF0Hat p 0
  have happrox : ∀ (z : F0Hat p) {ε : ℝ}, 0 < ε →
      ∃ (z_fin : F0Hat p) (k : ℕ), z_fin ^ (p ^ k) ∈ K₀ ∧ ‖z - z_fin‖ < ε := by
    intro z ε hε
    obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp (denseRange_coeF0ToF0Hat p) z ε hε
    rw [dist_eq_norm] at hx
    obtain ⟨⟨k, a⟩, hka⟩ := PerfectClosure.mk_surjective (BaseLaurent p) p x
    refine ⟨coeF0ToF0Hat p x, k, ?_, hx⟩
    refine ⟨a, ?_⟩
    change coeF0ToF0Hat p (embLaurentF0 p 0 a) = (coeF0ToF0Hat p x) ^ (p ^ k)
    rw [← map_pow, ← hka]
    have hpow : (embLaurentF0 p k a) ^ (p ^ k) = embLaurentF0 p 0 a := by
      rw [embLaurentF0_pow]; rfl
    exact congrArg (coeF0ToF0Hat p) hpow.symm
  have hwp : ∀ x : K₀, Section5.InWP p x.1 → ∃ z : K₀, Section5.wp p z.1 = x.1 :=
    wp_inter_of_closed_approx K₀ (isClosed_subLaurentF0Hat p 0) happrox
  have hlocal := subLaurentF0Hat_vK_henselian_and_resField p 0
  exact TateResidue.section5TateResidueTraceOfTower (p := p) (K := F0Hat p) (K'' := F0Hat p)
    (t := tF0Hat p)
    (norm_tF0Hat p)
    (fun _ => rfl)
    (fun z => by rw [Algebra.trace_self]; exact le_rfl)
    0 K₀ K₀ (tRootF0Hat p 0)
    (tRootF0Hat_pow p 0)
    (fun x => x.2)
    (fun x => by rw [Algebra.trace_self]; exact x.2)
    (subLaurentF0Hat_val_discrete p 0)
    happrox
    hwp
    (hAlgKL := Algebra.id K₀)
    (ZMod p)
    hlocal.1
    hlocal.2
    hlocal.2
    (fun _ => rfl)
    (fun x => by simp [Algebra.trace_self])

/-! #### 6D. Concrete `Section5.TateResidueTrace` for EVERY Finite Extension `K'' / F̂_0` -/

/-- **Newton–Hensel Local-Field Descent Lemma for Finite Extensions of `F̂_0`**:
Every finite complete ultrametric extension `K'' / F̂_0` admits a primitive generator `β ∈ 𝒪_{K''}`
and a monic polynomial `P₀ ∈ K₀[X]` over `K₀ = 𝔽_p((t^{1/p^{m₀}})) ⊆ F̂_0` of degree
`d = [K'' : F̂_0]` such that `P₀(β) = 0`, `P₀'(β) ≠ 0`, and `K'' = F̂_0(β)`! -/
private lemma exists_local_generator_for_finiteExt (p : ℕ) [hp : Fact p.Prime]
    (K'' : Type) [NormedField K''] [CharP K'' p] [Algebra (F0Hat p) K'']
    [FiniteDimensional (F0Hat p) K''] [CompleteSpace K''] [IsUltrametricDist K'']
    (isom_algebraMap : ∀ x : F0Hat p, ‖algebraMap (F0Hat p) K'' x‖ = ‖x‖) :
    ∃ (m₀ : ℕ) (P₀ : (subLaurentF0Hat p m₀)[X]) (β : K''),
      P₀.Monic ∧
      P₀.natDegree = Module.finrank (F0Hat p) K'' ∧
      ‖β‖ ≤ 1 ∧
      (P₀.map ((algebraMap (F0Hat p) K'').comp (subLaurentF0Hat p m₀).subtype)).eval β = 0 ∧
      (P₀.map ((algebraMap (F0Hat p) K'').comp (subLaurentF0Hat p m₀).subtype)).derivative.eval β ≠ 0 ∧
      IntermediateField.adjoin (F0Hat p) ({β} : Set K'') = ⊤ := by
  classical
  have _ : Algebra.IsAlgebraic (F0Hat p) K'' := Algebra.IsAlgebraic.of_finite (F0Hat p) K''
  have _ : Algebra.IsSeparable (F0Hat p) K'' := inferInstance
  -- Step 1: Primitive element `α₀` for `K'' / F̂_0`.
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element (F0Hat p) K''
  have hα₀_int : IsIntegral (F0Hat p) α₀ := Algebra.IsIntegral.isIntegral α₀
  let P_orig : (F0Hat p)[X] := minpoly (F0Hat p) α₀
  have hPorig_monic : P_orig.Monic := minpoly.monic hα₀_int
  have hPorig_irr : Irreducible P_orig := minpoly.irreducible hα₀_int
  have hPorig_sep : P_orig.Separable := PerfectField.separable_of_irreducible hPorig_irr
  set d : ℕ := P_orig.natDegree
  have hd_eq : d = Module.finrank (F0Hat p) K'' := by
    have h1 := IntermediateField.adjoin.finrank hα₀_int
    rw [hα₀, IntermediateField.finrank_top'] at h1
    exact h1.symm
  have hd_pos : 0 < d := minpoly.natDegree_pos hα₀_int
  have hPorig_root : (P_orig.map (algebraMap (F0Hat p) K'')).eval α₀ = 0 := by
    have := minpoly.aeval (F0Hat p) α₀
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at this
  have hPorig'_ne : (P_orig.map (algebraMap (F0Hat p) K'')).derivative.eval α₀ ≠ 0 := by
    intro h0
    obtain ⟨u, v, huv⟩ := hPorig_sep
    have hev := congrArg (fun q : (F0Hat p)[X] => (q.map (algebraMap (F0Hat p) K'')).eval α₀) huv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one, ← Polynomial.derivative_map, hPorig_root, h0,
      mul_zero, add_zero] at hev
    exact zero_ne_one hev
  -- Step 2: Scale `α₀` by `c = (tF0Hat p)^N` so `α = c * α₀` has `‖α‖ ≤ 1` and `P` has integral coefficients.
  let M_norm : ℝ := max (max ‖α₀‖ 1)
    ((Finset.range (d + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos d)⟩ fun i => ‖P_orig.coeff i‖)
  have hM_ge1 : 1 ≤ M_norm := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM_pos : 0 < M_norm := lt_of_lt_of_le zero_lt_one hM_ge1
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log M_norm)
  let c : F0Hat p := (tF0Hat p) ^ N
  have hc_ne : c ≠ 0 := pow_ne_zero N (tF0Hat_ne_zero p)
  have hc_norm : ‖c‖ = Real.exp (-(N : ℝ)) := by
    change ‖(tF0Hat p) ^ N‖ = _
    rw [norm_pow, norm_tF0Hat, ← Real.exp_nat_mul]; congr 1; ring
  have hc_le1 : ‖c‖ ≤ 1 := by
    rw [hc_norm, Real.exp_le_one_iff]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hc_M_le1 : ‖c‖ * M_norm ≤ 1 := by
    rw [hc_norm, ← Real.exp_log hM_pos, ← Real.exp_add, Real.exp_le_one_iff]; linarith
  let α : K'' := algebraMap (F0Hat p) K'' c * α₀
  have hα_le1 : ‖α‖ ≤ 1 := by
    change ‖algebraMap (F0Hat p) K'' c * α₀‖ ≤ 1
    rw [norm_mul, isom_algebraMap]
    have hle : ‖α₀‖ ≤ M_norm := le_trans (le_max_left _ _) (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans hc_M_le1
  have hα_prim : IntermediateField.adjoin (F0Hat p) ({α} : Set K'') = ⊤ := by
    rw [eq_top_iff, ← hα₀, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    have hα₀_eq : α₀ = algebraMap (F0Hat p) K'' c⁻¹ * α := by
      dsimp only [α]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
    rw [hα₀_eq]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton α))
  have hcoeff_le1 : ∀ i : ℕ, i < d → ‖c ^ (d - i) * P_orig.coeff i‖ ≤ 1 := fun i hi => by
    rw [norm_mul, norm_pow]
    have hdi : 1 ≤ d - i := by omega
    have hcp : ‖c‖ ^ (d - i) ≤ ‖c‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg _) hc_le1 hdi
    have hpi : ‖P_orig.coeff i‖ ≤ M_norm :=
      le_trans (Finset.le_sup' (f := fun j => ‖P_orig.coeff j‖)
        (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
    exact (mul_le_mul hcp hpi (norm_nonneg _) (norm_nonneg _)).trans hc_M_le1
  let P_coeff : Fin d → F0Hat p := fun i => c ^ (d - i.1) * P_orig.coeff i.1
  let P : (F0Hat p)[X] := Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (P_coeff i) * Polynomial.X ^ i.1
  have heval_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → K''[X]) (z : K''),
      (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z :=
    fun s f z => map_sum (Polynomial.evalRingHom z) f s
  have hP_map : P.map (algebraMap (F0Hat p) K'') =
      Polynomial.X ^ d + ∑ i : Fin d,
        Polynomial.C (algebraMap (F0Hat p) K'' (c ^ (d - i.1) * P_orig.coeff i.1)) * Polynomial.X ^ i.1 := by
    simp only [P, P_coeff, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
  have hscaled := scaled_monic_eval_and_deriv (algebraMap (F0Hat p) K'') P_orig hPorig_monic c
  have hP_eval : ∀ z : K'',
      (P.map (algebraMap (F0Hat p) K'')).eval (algebraMap (F0Hat p) K'' c * z) =
        (algebraMap (F0Hat p) K'' c) ^ d * (P_orig.map (algebraMap (F0Hat p) K'')).eval z := fun z => by
    rw [hP_map]; exact hscaled.1 z
  have hP_deriv : ∀ z : K'',
      (P.map (algebraMap (F0Hat p) K'')).derivative.eval (algebraMap (F0Hat p) K'' c * z) =
        (algebraMap (F0Hat p) K'' c) ^ (d - 1) *
          (P_orig.map (algebraMap (F0Hat p) K'')).derivative.eval z := fun z => by
    rw [hP_map]; exact hscaled.2 z
  have hP_root : (P.map (algebraMap (F0Hat p) K'')).eval α = 0 := by
    dsimp only [α]; rw [hP_eval α₀, hPorig_root, mul_zero]
  have hP'_ne : (P.map (algebraMap (F0Hat p) K'')).derivative.eval α ≠ 0 := by
    dsimp only [α]; rw [hP_deriv α₀]
    exact mul_ne_zero (pow_ne_zero _ ((_root_.map_ne_zero _).mpr hc_ne)) hPorig'_ne
  -- Integral version `PR : (ValRing (valOfNorm K''))[X]` of `P`:
  let RK := ValRing (valOfNorm K'')
  let PR : RK[X] := Polynomial.X ^ d + ∑ i : Fin d,
    Polynomial.C (⟨algebraMap (F0Hat p) K'' (P_coeff i), by
      change (valOfNorm K'' _ : ℝ) ≤ 1
      change ‖algebraMap (F0Hat p) K'' (P_coeff i)‖ ≤ 1
      rw [isom_algebraMap]; exact hcoeff_le1 i.1 i.2⟩ : RK) * Polynomial.X ^ i.1
  have hPR_map : PR.map RK.subtype = P.map (algebraMap (F0Hat p) K'') := by
    simp only [PR, P, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C]
    rfl
  let αR : RK := ⟨α, by change ‖α‖ ≤ 1; exact hα_le1⟩
  have hPR_eval : ((PR.eval αR : RK) : K'') = 0 := by
    change RK.subtype (PR.eval αR) = 0
    rw [← Polynomial.eval_map_apply RK.subtype αR, hPR_map]; exact hP_root
  have hPR_deriv_eq : ((PR.derivative.eval αR : RK) : K'') =
      (P.map (algebraMap (F0Hat p) K'')).derivative.eval α := by
    change RK.subtype (PR.derivative.eval αR) = _
    rw [← Polynomial.eval_map_apply RK.subtype αR, ← Polynomial.derivative_map, hPR_map]; rfl
  set δ : ℝ := ‖(P.map (algebraMap (F0Hat p) K'')).derivative.eval α‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr hP'_ne
  have hδ_le1 : δ ≤ 1 := by
    change ‖(P.map (algebraMap (F0Hat p) K'')).derivative.eval α‖ ≤ 1
    rw [← hPR_deriv_eq]
    exact (PR.derivative.eval αR).2
  have hδ2_le_δ : δ ^ 2 ≤ δ := by nlinarith
  have hδ2_le1 : δ ^ 2 ≤ 1 := hδ2_le_δ.trans hδ_le1
  -- Step 3: Approximate each `P_coeff i` in dense `F_0` within `δ^2`, and pick a common `m₀`!
  have happrox_coeff : ∀ i : Fin d, ∃ a : F0 p, ‖P_coeff i - coeF0ToF0Hat p a‖ < δ ^ 2 := fun i => by
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp (denseRange_coeF0ToF0Hat p) (P_coeff i) (δ ^ 2)
      (sq_pos_of_pos hδ_pos)
    exact ⟨a, by rwa [dist_eq_norm] at ha⟩
  choose a_F0 ha_F0 using happrox_coeff
  have hex_mf : ∀ i : Fin d, ∃ m : ℕ, ∃ f : BaseLaurent p, a_F0 i = embLaurentF0 p m f := fun i => by
    obtain ⟨⟨m, f⟩, hmf⟩ := PerfectClosure.mk_surjective (BaseLaurent p) p (a_F0 i)
    exact ⟨m, f, hmf.symm⟩
  choose m_i f_i hmf_i using hex_mf
  let m₀ : ℕ := (Finset.univ : Finset (Fin d)).sup m_i
  let K₀ := subLaurentF0Hat p m₀
  have ha_mem_K₀ : ∀ i : Fin d, coeF0ToF0Hat p (a_F0 i) ∈ K₀ := fun i => by
    have hle : m_i i ≤ m₀ := Finset.le_sup (Finset.mem_univ i)
    refine ⟨(f_i i) ^ (p ^ (m₀ - m_i i)), ?_⟩
    rw [← embLaurentF0Hat_le p hle]
    change coeF0ToF0Hat p (embLaurentF0 p (m_i i) (f_i i)) = coeF0ToF0Hat p (a_F0 i)
    rw [hmf_i i]
  have ha_le1 : ∀ i : Fin d, ‖coeF0ToF0Hat p (a_F0 i)‖ ≤ 1 := fun i => by
    have hsplit : coeF0ToF0Hat p (a_F0 i) = P_coeff i + -(P_coeff i - coeF0ToF0Hat p (a_F0 i)) := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hcoeff_le1 i.1 i.2) (by rw [norm_neg]; exact (ha_F0 i).le.trans hδ2_le1))
  let P₀ : K₀[X] := Polynomial.X ^ d + ∑ i : Fin d,
    Polynomial.C (⟨coeF0ToF0Hat p (a_F0 i), ha_mem_K₀ i⟩ : K₀) * Polynomial.X ^ i.1
  let ιK₀ : K₀ →+* K'' := (algebraMap (F0Hat p) K'').comp K₀.subtype
  -- Monicity & degree of `P₀`:
  have hsum_deg_lt : (∑ i : Fin d, Polynomial.C (⟨coeF0ToF0Hat p (a_F0 i), ha_mem_K₀ i⟩ : K₀) *
      Polynomial.X ^ i.1).degree < (Polynomial.X ^ d : K₀[X]).degree := by
    rw [Polynomial.degree_X_pow]
    have hfin : ∀ s : Finset (Fin d),
        (∑ i ∈ s, Polynomial.C (⟨coeF0ToF0Hat p (a_F0 i), ha_mem_K₀ i⟩ : K₀) *
          Polynomial.X ^ i.1).degree < (d : WithBot ℕ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ih)
        calc (Polynomial.C (⟨coeF0ToF0Hat p (a_F0 a), ha_mem_K₀ a⟩ : K₀) * Polynomial.X ^ a.1).degree
            ≤ (Polynomial.C (⟨coeF0ToF0Hat p (a_F0 a), ha_mem_K₀ a⟩ : K₀)).degree +
                (Polynomial.X ^ a.1 : K₀[X]).degree := Polynomial.degree_mul_le _ _
          _ ≤ (0 : WithBot ℕ) + (a.1 : WithBot ℕ) :=
                add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
          _ = (a.1 : WithBot ℕ) := zero_add _
          _ < (d : WithBot ℕ) := WithBot.coe_lt_coe.mpr a.2
    exact hfin Finset.univ
  have hP₀_monic : P₀.Monic := (Polynomial.monic_X_pow d).add_of_left hsum_deg_lt
  have hP₀_deg : P₀.natDegree = d := by
    have hdeg_eq : P₀.degree = (Polynomial.X ^ d : K₀[X]).degree :=
      Polynomial.degree_add_eq_left_of_degree_lt hsum_deg_lt
    rw [Polynomial.degree_X_pow] at hdeg_eq
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq
  -- Integral version `P₀R : RK[X]` of `P₀`:
  let P₀R : RK[X] := Polynomial.X ^ d + ∑ i : Fin d,
    Polynomial.C (⟨algebraMap (F0Hat p) K'' (coeF0ToF0Hat p (a_F0 i)), by
      change ‖algebraMap (F0Hat p) K'' (coeF0ToF0Hat p (a_F0 i))‖ ≤ 1
      rw [isom_algebraMap]; exact ha_le1 i⟩ : RK) * Polynomial.X ^ i.1
  have hP₀R_map : P₀R.map RK.subtype = P₀.map ιK₀ := by
    simp only [P₀R, P₀, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C]
    rfl
  -- Approximation bounds between `P` and `P₀` for ANY `z : K''` with `‖z‖ ≤ 1`:
  have hdiff_eval : ∀ z : K'', ‖z‖ ≤ 1 →
      ‖(P₀.map ιK₀).eval z - (P.map (algebraMap (F0Hat p) K'')).eval z‖ < δ ^ 2 := by
    intro z hz
    have h1 : (P₀.map ιK₀).eval z - (P.map (algebraMap (F0Hat p) K'')).eval z =
        ∑ i : Fin d, algebraMap (F0Hat p) K'' (coeF0ToF0Hat p (a_F0 i) - P_coeff i) * z ^ i.1 := by
      simp only [P₀, P, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, heval_sum, Polynomial.eval_mul, Polynomial.eval_C,
        add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change algebraMap (F0Hat p) K'' (coeF0ToF0Hat p (a_F0 i)) * z ^ i.1 -
        algebraMap (F0Hat p) K'' (P_coeff i) * z ^ i.1 = _
      rw [map_sub]; ring
    rw [h1]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (sq_nonneg δ) (s := Finset.univ)
      (f := fun i : Fin d => algebraMap (F0Hat p) K'' (coeF0ToF0Hat p (a_F0 i) - P_coeff i) * z ^ i.1)
      ?_).lt_of_ne ?_
    · intro i _
      rw [norm_mul, isom_algebraMap, norm_sub_rev, norm_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (norm_nonneg _)).trans
        (by rw [mul_one]; exact (ha_F0 i).le)
    · -- Actually use strict ultrametric bound on finite sum:
      intro heq
      -- Wait: prove strict `<` directly by induction on `Finset`:
      have hstrict : ∀ s : Finset (Fin d),
          ‖∑ i ∈ s, algebraMap (F0Hat p) K'' (coeF0ToF0Hat p (a_F0 i) - P_coeff i) * z ^ i.1‖ < δ ^ 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using sq_pos_of_pos hδ_pos
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have hterm : ‖algebraMap (F0Hat p) K'' (coeF0ToF0Hat p (a_F0 a) - P_coeff a) * z ^ a.1‖ < δ ^ 2 := by
            rw [norm_mul, isom_algebraMap, norm_sub_rev, norm_pow]
            exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (norm_nonneg _)).trans_lt
              (by rw [mul_one]; exact ha_F0 a)
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hterm ih)
      exact (hstrict Finset.univ).ne heq
  have hdiff_deriv : ∀ z : K'', ‖z‖ ≤ 1 →
      ‖(P₀.map ιK₀).derivative.eval z - (P.map (algebraMap (F0Hat p) K'')).derivative.eval z‖ < δ ^ 2 := by
    intro z hz
    have h1 : (P₀.map ιK₀).derivative.eval z - (P.map (algebraMap (F0Hat p) K'')).derivative.eval z =
        ∑ i : Fin d, algebraMap (F0Hat p) K'' (coeF0ToF0Hat p (a_F0 i) - P_coeff i) *
          ((i.1 : K'') * z ^ (i.1 - 1)) := by
      have hm1 : (P₀.map ιK₀).derivative = Polynomial.C (d : K'') * Polynomial.X ^ (d - 1) +
          ∑ i : Fin d, Polynomial.C (algebraMap (F0Hat p) K'' (coeF0ToF0Hat p (a_F0 i))) *
            (Polynomial.C (i.1 : K'') * Polynomial.X ^ (i.1 - 1)) := by
        have h0 : P₀.map ιK₀ = Polynomial.X ^ d + ∑ i : Fin d,
            Polynomial.C (algebraMap (F0Hat p) K'' (coeF0ToF0Hat p (a_F0 i))) * Polynomial.X ^ i.1 := by
          simp only [P₀, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
            Polynomial.map_mul, Polynomial.map_C]; rfl
        rw [h0, Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
      have hm2 : (P.map (algebraMap (F0Hat p) K'')).derivative =
          Polynomial.C (d : K'') * Polynomial.X ^ (d - 1) +
          ∑ i : Fin d, Polynomial.C (algebraMap (F0Hat p) K'' (P_coeff i)) *
            (Polynomial.C (i.1 : K'') * Polynomial.X ^ (i.1 - 1)) := by
        have h0 : P.map (algebraMap (F0Hat p) K'') = Polynomial.X ^ d + ∑ i : Fin d,
            Polynomial.C (algebraMap (F0Hat p) K'' (P_coeff i)) * Polynomial.X ^ i.1 := by
          simp only [P, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
            Polynomial.map_mul, Polynomial.map_C]
        rw [h0, Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
      rw [hm1, hm2]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, heval_sum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [map_sub]; ring
    rw [h1]
    have hstrict : ∀ s : Finset (Fin d),
        ‖∑ i ∈ s, algebraMap (F0Hat p) K'' (coeF0ToF0Hat p (a_F0 i) - P_coeff i) *
          ((i.1 : K'') * z ^ (i.1 - 1))‖ < δ ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using sq_pos_of_pos hδ_pos
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hterm : ‖algebraMap (F0Hat p) K'' (coeF0ToF0Hat p (a_F0 a) - P_coeff a) *
            ((a.1 : K'') * z ^ (a.1 - 1))‖ < δ ^ 2 := by
          rw [norm_mul, norm_mul, isom_algebraMap, norm_sub_rev, norm_pow]
          have hnat : ‖(a.1 : K'')‖ ≤ 1 := Section5.norm_natCast_le_one a.1
          have hprod : ‖(a.1 : K'')‖ * ‖z‖ ^ (a.1 - 1) ≤ 1 :=
            (mul_le_mul hnat (pow_le_one₀ (norm_nonneg z) hz) (pow_nonneg (norm_nonneg z) _) zero_le_one).trans_eq
              (mul_one _)
          exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_lt (by rw [mul_one]; exact ha_F0 a)
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hterm ih)
    exact hstrict Finset.univ
  -- Step 4: Apply `newton_hensel_complete` to `P₀R` at `αR` in complete `K''` to get root `β` of `P₀`!
  have hP₀α_lt : ‖((P₀R.eval αR : RK) : K'')‖ < δ ^ 2 := by
    change ‖RK.subtype (P₀R.eval αR)‖ < δ ^ 2
    rw [← Polynomial.eval_map_apply RK.subtype αR, hP₀R_map]
    have h1 := hdiff_eval α hα_le1
    rwa [hP_root, sub_zero] at h1
  have hP₀'α_eq : ‖((P₀R.derivative.eval αR : RK) : K'')‖ = δ := by
    change ‖RK.subtype (P₀R.derivative.eval αR)‖ = δ
    rw [← Polynomial.eval_map_apply RK.subtype αR, ← Polynomial.derivative_map, hP₀R_map]
    change ‖(P₀.map ιK₀).derivative.eval α‖ = δ
    have hsplit : (P₀.map ιK₀).derivative.eval α =
        (P.map (algebraMap (F0Hat p) K'')).derivative.eval α +
        ((P₀.map ιK₀).derivative.eval α - (P.map (algebraMap (F0Hat p) K'')).derivative.eval α) := by ring
    rw [hsplit]
    have hpert : ‖(P₀.map ιK₀).derivative.eval α -
        (P.map (algebraMap (F0Hat p) K'')).derivative.eval α‖ < δ :=
      lt_of_lt_of_le (hdiff_deriv α hα_le1) hδ2_le_δ
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hpert)]
    exact max_eq_left hpert.le
  obtain ⟨βR, hβR_root, hβR_dist⟩ :=
    newton_hensel_complete P₀R αR (by rw [hP₀'α_eq]; exact hP₀α_lt)
  let β : K'' := βR.1
  have hβ_le1 : ‖β‖ ≤ 1 := βR.2
  have hβ_dist : ‖β - α‖ < δ := by
    calc ‖β - α‖ ≤ ‖((P₀R.eval αR : RK) : K'')‖ / ‖((P₀R.derivative.eval αR : RK) : K'')‖ := hβR_dist
      _ < δ ^ 2 / δ := by rw [hP₀'α_eq]; exact div_lt_div_of_pos_right hP₀α_lt hδ_pos
      _ = δ := by field_simp
  have hP₀β_zero : (P₀.map ιK₀).eval β = 0 := by
    have h := congrArg RK.subtype hβR_root
    rw [← Polynomial.eval_map_apply RK.subtype βR, hP₀R_map, map_zero] at h
    exact h
  have hPR_deriv_β : ((PR.derivative.eval βR : RK) : K'') =
      (P.map (algebraMap (F0Hat p) K'')).derivative.eval β := by
    change RK.subtype (PR.derivative.eval βR) = _
    rw [← Polynomial.eval_map_apply RK.subtype βR, ← Polynomial.derivative_map, hPR_map]; rfl
  have hP'β_norm : ‖(P.map (algebraMap (F0Hat p) K'')).derivative.eval β‖ = δ := by
    obtain ⟨s, hs⟩ := poly_deriv_lip PR αR (βR - αR)
    rw [add_sub_cancel] at hs
    have hcoe : ((PR.derivative.eval βR : RK) : K'') =
        ((PR.derivative.eval αR : RK) : K'') + (β - α) * (s : K'') := by
      have h1 := congrArg Subtype.val hs
      simpa [β, αR] using h1
    rw [hPR_deriv_β, hPR_deriv_eq] at hcoe
    rw [hcoe]
    have hpert : ‖(β - α) * (s : K'')‖ < δ := by
      rw [norm_mul]
      have hs_le : ‖(s : K'')‖ ≤ 1 := s.2
      exact (mul_le_mul_of_nonneg_left hs_le (norm_nonneg _)).trans_lt (by rw [mul_one]; exact hβ_dist)
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hpert)]
    exact max_eq_left hpert.le
  have hP₀'β_ne : (P₀.map ιK₀).derivative.eval β ≠ 0 := by
    have hnorm : ‖(P₀.map ιK₀).derivative.eval β‖ = δ := by
      have hsplit : (P₀.map ιK₀).derivative.eval β =
          (P.map (algebraMap (F0Hat p) K'')).derivative.eval β +
          ((P₀.map ιK₀).derivative.eval β - (P.map (algebraMap (F0Hat p) K'')).derivative.eval β) := by ring
      rw [hsplit]
      have hpert : ‖(P₀.map ιK₀).derivative.eval β -
          (P.map (algebraMap (F0Hat p) K'')).derivative.eval β‖ < δ :=
        lt_of_lt_of_le (hdiff_deriv β hβ_le1) hδ2_le_δ
      have hlt' : ‖(P₀.map ιK₀).derivative.eval β -
          (P.map (algebraMap (F0Hat p) K'')).derivative.eval β‖ <
          ‖(P.map (algebraMap (F0Hat p) K'')).derivative.eval β‖ := by rwa [hP'β_norm]
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt'), max_eq_left hlt'.le,
        hP'β_norm]
    intro h0; rw [h0, norm_zero] at hnorm; exact hδ_pos.ne' hnorm.symm
  -- Step 5: Show `E := F̂_0(β) = ⊤` by applying `newton_hensel_complete` to `P` in complete `E` at `β`!
  let E : IntermediateField (F0Hat p) K'' := IntermediateField.adjoin (F0Hat p) ({β} : Set K'')
  have hE_closed : IsClosed (E : Set K'') := by
    let _ : NormedSpace (F0Hat p) K'' :=
      { norm_smul_le := fun a z => by rw [Algebra.smul_def, norm_mul, isom_algebraMap] }
    exact Submodule.isClosed_of_finiteDimensional E.toSubmodule
  let _ : NormedField E.toSubfield := subfieldNormedField E.toSubfield
  have _ : IsUltrametricDist E.toSubfield := subfieldIsUltrametricDist E.toSubfield
  have _ : CompleteSpace E.toSubfield := hE_closed.completeSpace_coe
  let RE := ValRing (valOfNorm E.toSubfield)
  let PE : RE[X] := Polynomial.X ^ d + ∑ i : Fin d,
    Polynomial.C (⟨⟨algebraMap (F0Hat p) K'' (P_coeff i), IntermediateField.algebraMap_mem E _⟩, by
      change (valOfNorm E.toSubfield _ : ℝ) ≤ 1
      change ‖algebraMap (F0Hat p) K'' (P_coeff i)‖ ≤ 1
      rw [isom_algebraMap]; exact hcoeff_le1 i.1 i.2⟩ : RE) * Polynomial.X ^ i.1
  let βE : RE := ⟨⟨β, IntermediateField.subset_adjoin (F0Hat p) {β} (Set.mem_singleton β)⟩, by
    change (valOfNorm E.toSubfield _ : ℝ) ≤ 1; exact hβ_le1⟩
  let inclER : RE →+* RK :=
    { toFun := fun x => ⟨x.1.1, by change (valOfNorm K'' x.1.1 : ℝ) ≤ 1; exact x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hPE_incl : PE.map inclER = PR := by
    simp only [PE, PR, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C]
    rfl
  have hPE_β_lt : ‖((PE.eval βE : RE) : E.toSubfield)‖ <
      ‖((PE.derivative.eval βE : RE) : E.toSubfield)‖ ^ 2 := by
    have hev : (((PE.eval βE : RE) : E.toSubfield) : K'') =
        (P.map (algebraMap (F0Hat p) K'')).eval β := by
      have h1 := congrArg RK.subtype (Polynomial.eval_map_apply inclER βE (p := PE))
      rw [hPE_incl, ← Polynomial.eval_map_apply RK.subtype (inclER βE), hPR_map] at h1
      exact h1.symm
    have hdev : (((PE.derivative.eval βE : RE) : E.toSubfield) : K'') =
        (P.map (algebraMap (F0Hat p) K'')).derivative.eval β := by
      have h1 := congrArg RK.subtype (Polynomial.eval_map_apply inclER βE (p := PE.derivative))
      rw [← Polynomial.derivative_map, hPE_incl, ← Polynomial.eval_map_apply RK.subtype (inclER βE),
        ← Polynomial.derivative_map, hPR_map] at h1
      exact h1.symm
    change ‖(((PE.eval βE : RE) : E.toSubfield) : K'')‖ <
      ‖(((PE.derivative.eval βE : RE) : E.toSubfield) : K'')‖ ^ 2
    rw [hev, hdev, hP'β_norm]
    have hdiff := hdiff_eval β hβ_le1
    rw [hP₀β_zero, zero_sub, norm_neg] at hdiff
    exact hdiff
  obtain ⟨α'E, hα'E_root, hα'E_dist⟩ := newton_hensel_complete PE βE hPE_β_lt
  let α'R : RK := inclER α'E
  have hP_α'_zero : PR.eval α'R = 0 := by
    dsimp only [α'R]; rw [← hPE_incl, Polynomial.eval_map_apply, hα'E_root, map_zero]
  have hα'_close_β : ‖α'R.1 - β‖ < δ := by
    have hev : (((PE.eval βE : RE) : E.toSubfield) : K'') =
        (P.map (algebraMap (F0Hat p) K'')).eval β := by
      have h1 := congrArg RK.subtype (Polynomial.eval_map_apply inclER βE (p := PE))
      rw [hPE_incl, ← Polynomial.eval_map_apply RK.subtype (inclER βE), hPR_map] at h1
      exact h1.symm
    have hdev : (((PE.derivative.eval βE : RE) : E.toSubfield) : K'') =
        (P.map (algebraMap (F0Hat p) K'')).derivative.eval β := by
      have h1 := congrArg RK.subtype (Polynomial.eval_map_apply inclER βE (p := PE.derivative))
      rw [← Polynomial.derivative_map, hPE_incl, ← Polynomial.eval_map_apply RK.subtype (inclER βE),
        ← Polynomial.derivative_map, hPR_map] at h1
      exact h1.symm
    have h1 : ‖α'R.1 - β‖ ≤ ‖(P.map (algebraMap (F0Hat p) K'')).eval β‖ / δ := by
      change ‖((α'E : E.toSubfield) : K'') - ((βE : E.toSubfield) : K'')‖ ≤ _
      have := hα'E_dist
      change ‖((α'E : E.toSubfield) : K'') - ((βE : E.toSubfield) : K'')‖ ≤
        ‖(((PE.eval βE : RE) : E.toSubfield) : K'')‖ /
        ‖(((PE.derivative.eval βE : RE) : E.toSubfield) : K'')‖ at this
      rwa [hev, hdev, hP'β_norm] at this
    have hnum_lt : ‖(P.map (algebraMap (F0Hat p) K'')).eval β‖ < δ ^ 2 := by
      have hdiff := hdiff_eval β hβ_le1
      rwa [hP₀β_zero, zero_sub, norm_neg] at hdiff
    calc ‖α'R.1 - β‖ ≤ ‖(P.map (algebraMap (F0Hat p) K'')).eval β‖ / δ := h1
      _ < δ ^ 2 / δ := div_lt_div_of_pos_right hnum_lt hδ_pos
      _ = δ := by field_simp
  have hα'_close_α : ‖α'R.1 - α‖ < δ := by
    have hsplit : α'R.1 - α = (α'R.1 - β) + (β - α) := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hα'_close_β hβ_dist)
  -- Uniqueness of root of `PR` in ball of radius `δ` around `α`: `α'R.1 = α`!
  have hα'_eq_α : α'R.1 = α := by
    obtain ⟨q, hq⟩ := poly_taylor_two PR αR (α'R - αR)
    rw [add_sub_cancel, hP_α'_zero] at hq
    have hcoe := congrArg RK.subtype hq
    rw [map_zero, map_add, map_add, map_mul, map_mul, map_pow] at hcoe
    change (0 : K'') = ((PR.eval αR : RK) : K'') +
      ((PR.derivative.eval αR : RK) : K'') * (α'R.1 - α) + (α'R.1 - α) ^ 2 * (q : K'') at hcoe
    rw [hPR_eval, zero_add, hPR_deriv_eq] at hcoe
    have hfact : (α'R.1 - α) *
        ((P.map (algebraMap (F0Hat p) K'')).derivative.eval α + (α'R.1 - α) * (q : K'')) = 0 := by
      calc _ = (P.map (algebraMap (F0Hat p) K'')).derivative.eval α * (α'R.1 - α) +
                (α'R.1 - α) ^ 2 * (q : K'') := by ring
        _ = 0 := hcoe.symm
    have hsec_ne : (P.map (algebraMap (F0Hat p) K'')).derivative.eval α + (α'R.1 - α) * (q : K'') ≠ 0 := by
      have hpert : ‖(α'R.1 - α) * (q : K'')‖ < δ := by
        rw [norm_mul]
        have hq_le : ‖(q : K'')‖ ≤ 1 := q.2
        exact (mul_le_mul_of_nonneg_left hq_le (norm_nonneg _)).trans_lt (by rw [mul_one]; exact hα'_close_α)
      intro h0
      have hnorm0 := congrArg (fun z : K'' => ‖z‖) h0
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hpert),
        max_eq_left hpert.le, norm_zero] at hnorm0
      exact hδ_pos.ne' hnorm0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hsec_ne)
  have hE_top : E = ⊤ := by
    rw [eq_top_iff, ← hα_prim, IntermediateField.adjoin_le_iff]
    rintro x (rfl : x = α)
    rw [← hα'_eq_α]
    exact α'E.1.2
  exact ⟨m₀, P₀, β, hP₀_monic, hP₀_deg.trans hd_eq, hβ_le1, hP₀β_zero, hP₀'β_ne, hE_top⟩

/-- Standalone helper: if `bL : Basis (Fin d) K₀ L₀` and `bK : Basis (Fin d) K K''` share the
same underlying elements along `ιK : K₀ →+* K` and `ιL : L₀ →+* K''`, then
`Algebra.trace K K'' (ιL x) = ιK (Algebra.trace K₀ L₀ x)`. -/
private lemma trace_eq_of_common_basis {K₀ K L₀ K'' : Type*}
    [Field K₀] [Field K] [Field L₀] [Field K'']
    [Algebra K₀ L₀] [Algebra K K'']
    (ιK : K₀ →+* K) (ιL : L₀ →+* K'')
    (hcomm : ∀ c : K₀, ιL (algebraMap K₀ L₀ c) = algebraMap K K'' (ιK c))
    {d : ℕ} (bL : Module.Basis (Fin d) K₀ L₀) (bK : Module.Basis (Fin d) K K'')
    (hb : ∀ i : Fin d, ιL (bL i) = bK i) (x : L₀) :
    Algebra.trace K K'' (ιL x) = ιK (Algebra.trace K₀ L₀ x) := by
  rw [Algebra.trace_eq_matrix_trace bK, Algebra.trace_eq_matrix_trace bL,
    Matrix.trace, Matrix.trace, map_sum ιK]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, Algebra.leftMulMatrix_apply,
    Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change bK.repr (ιL x * bK j) j = ιK (bL.repr (x * bL j) j)
  have hexpL : x * bL j = ∑ i : Fin d, (bL.repr (x * bL j) i) • bL i := (bL.sum_repr _).symm
  have hexpK : ιL x * bK j = ∑ i : Fin d, ιK (bL.repr (x * bL j) i) • bK i := by
    have h1 := congrArg ιL hexpL
    rw [map_mul, map_sum, hb j] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcomm, hb i]
  have hrepr := congrArg (fun v : K'' => bK.equivFun v j) hexpK
  rw [map_sum, Finset.sum_apply] at hrepr
  simp only [map_smul, Pi.smul_apply, Module.Basis.equivFun_apply, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
  simpa only [Module.Basis.equivFun_apply] using hrepr

/-- Standalone helper: any subfield `L₀ ≤ K''` spanned over `K₀ = subLaurentF0Hat p m₀` by a
finite family `v : Fin d → K''` is closed in `K''`. -/
private lemma isClosed_of_finite_span_subLaurent (p : ℕ) [Fact p.Prime] (m₀ : ℕ)
    (K'' : Type) [NormedField K''] [Algebra (F0Hat p) K'']
    (isom_algebraMap : ∀ x : F0Hat p, ‖algebraMap (F0Hat p) K'' x‖ = ‖x‖)
    (L₀ : Subfield K'')
    (hK₀_le : ∀ a : subLaurentF0Hat p m₀, algebraMap (F0Hat p) K'' a.1 ∈ L₀)
    {d : ℕ} (v : Fin d → K'') (hv_mem : ∀ i : Fin d, v i ∈ L₀)
    (hspan : ∀ z ∈ L₀, ∃ c : Fin d → subLaurentF0Hat p m₀,
      z = ∑ i : Fin d, algebraMap (F0Hat p) K'' (c i).1 * v i) :
    IsClosed (L₀ : Set K'') := by
  let K₀ := subLaurentF0Hat p m₀
  let _ : NontriviallyNormedField K₀ := subLaurentF0Hat_nontriviallyNormedField p m₀
  have _ : CompleteSpace K₀ := (isClosed_subLaurentF0Hat p m₀).completeSpace_coe
  have hsmul : ∀ (a : K₀) (z : K''), a • z = algebraMap (F0Hat p) K'' a.1 * z :=
    fun a z => Algebra.smul_def a.1 z
  let _ : NormedSpace K₀ K'' :=
    { norm_smul_le := fun a z => by rw [hsmul, norm_mul, isom_algebraMap]; rfl }
  let M : Submodule K₀ K'' := Submodule.span K₀ (Set.range v)
  have hM_eq : (M : Set K'') = (L₀ : Set K'') := by
    ext z
    simp only [M, SetLike.mem_coe]
    constructor
    · intro hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨i, rfl⟩; exact hv_mem i
      · exact L₀.zero_mem
      · intro x y _ _ hx hy; exact L₀.add_mem hx hy
      · intro a x _ hx
        rw [hsmul]
        exact L₀.mul_mem (hK₀_le a) hx
    · intro hz
      obtain ⟨c, hc⟩ := hspan z hz
      rw [hc]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [← hsmul]
      exact Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
  rw [← hM_eq]
  have _ : FiniteDimensional K₀ M :=
    FiniteDimensional.span_of_finite K₀ (Set.finite_range v)
  exact Submodule.isClosed_of_finiteDimensional M

/-- Standalone helper: density of `p^k`-th roots of `L₀` in `K''` given a power basis `β^i` (`‖β‖ ≤ 1`). -/
private lemma approx_L₀_root_of_power_basis (p : ℕ) [hp : Fact p.Prime] (m₀ : ℕ)
    (K'' : Type) [NormedField K''] [CharP K'' p] [Algebra (F0Hat p) K''] [IsUltrametricDist K'']
    (isom_algebraMap : ∀ x : F0Hat p, ‖algebraMap (F0Hat p) K'' x‖ = ‖x‖)
    (L₀ : Subfield K'')
    (hK₀_le : ∀ a : subLaurentF0Hat p m₀, algebraMap (F0Hat p) K'' a.1 ∈ L₀)
    {d : ℕ} (β : K'') (hβ_le1 : ‖β‖ ≤ 1) (hβ_mem : β ∈ L₀)
    (bK : Module.Basis (Fin d) (F0Hat p) K'') (hbK_val : ∀ i : Fin d, bK i = β ^ i.1) :
    ∀ (z : K'') {ε : ℝ}, 0 < ε →
      ∃ (z_fin : K'') (k : ℕ), z_fin ^ (p ^ k) ∈ L₀ ∧ ‖z - z_fin‖ < ε := by
  intro z ε hε
  let c : Fin d → F0Hat p := fun i => bK.repr z i
  have hz_eq : z = ∑ i : Fin d, algebraMap (F0Hat p) K'' (c i) * β ^ i.1 := by
    conv_lhs => rw [← bK.sum_repr z]
    refine Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, hbK_val i]
  have happrox_c : ∀ i : Fin d, ∃ a : F0 p, ‖c i - coeF0ToF0Hat p a‖ < ε := fun i => by
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp (denseRange_coeF0ToF0Hat p) (c i) ε hε
    exact ⟨a, by rwa [dist_eq_norm] at ha⟩
  choose a_c ha_c using happrox_c
  have hex_mk : ∀ i : Fin d, ∃ k : ℕ, ∃ f : BaseLaurent p, a_c i = embLaurentF0 p k f := fun i => by
    obtain ⟨⟨k, f⟩, hkf⟩ := PerfectClosure.mk_surjective (BaseLaurent p) p (a_c i)
    exact ⟨k, f, hkf.symm⟩
  choose k_i f_i hkf_i using hex_mk
  let k : ℕ := (Finset.univ : Finset (Fin d)).sup k_i
  let z_fin : K'' := ∑ i : Fin d, algebraMap (F0Hat p) K'' (coeF0ToF0Hat p (a_c i)) * β ^ i.1
  refine ⟨z_fin, k, ?_, ?_⟩
  · have hpow_sum : z_fin ^ (p ^ k) =
        ∑ i : Fin d, algebraMap (F0Hat p) K'' ((coeF0ToF0Hat p (a_c i)) ^ (p ^ k)) *
          (β ^ i.1) ^ (p ^ k) := by
      have _ : ExpChar K'' p := .prime hp.out
      have hfin_pow : ∀ (s : Finset (Fin d)) (g : Fin d → K''),
          (∑ i ∈ s, g i) ^ (p ^ k) = ∑ i ∈ s, (g i) ^ (p ^ k) := fun s g => by
        induction s using Finset.induction_on with
        | empty => simp [zero_pow (pow_ne_zero k hp.out.ne_zero)]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, add_pow_expChar_pow, ih, Finset.sum_insert ha]
      dsimp only [z_fin]
      rw [hfin_pow]
      refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, map_pow]
    rw [hpow_sum]
    refine L₀.sum_mem fun i _ => L₀.mul_mem ?_ (L₀.pow_mem (L₀.pow_mem hβ_mem i.1) (p ^ k))
    apply hK₀_le ⟨(coeF0ToF0Hat p (a_c i)) ^ (p ^ k), ?_⟩
    apply subLaurentF0Hat_mono p (Nat.zero_le m₀)
    have hle : k_i i ≤ k := Finset.le_sup (Finset.mem_univ i)
    refine ⟨(f_i i) ^ (p ^ (k - k_i i)), ?_⟩
    change coeF0ToF0Hat p (embLaurentF0 p 0 ((f_i i) ^ (p ^ (k - k_i i)))) =
      (coeF0ToF0Hat p (a_c i)) ^ (p ^ k)
    rw [← map_pow, hkf_i i]
    congr 1
    have hsplit_k : p ^ k = p ^ (k_i i) * p ^ (k - k_i i) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hsplit_k, pow_mul, embLaurentF0_pow, show PerfectClosure.of (BaseLaurent p) p (f_i i) =
      embLaurentF0 p 0 (f_i i) from rfl, ← map_pow]
  · have hsub : z - z_fin =
        ∑ i : Fin d, algebraMap (F0Hat p) K'' (c i - coeF0ToF0Hat p (a_c i)) * β ^ i.1 := by
      rw [hz_eq]; dsimp only [z_fin]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [map_sub, sub_mul]
    rw [hsub]
    have hstrict : ∀ s : Finset (Fin d),
        ‖∑ i ∈ s, algebraMap (F0Hat p) K'' (c i - coeF0ToF0Hat p (a_c i)) * β ^ i.1‖ < ε := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hε
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hterm : ‖algebraMap (F0Hat p) K'' (c a - coeF0ToF0Hat p (a_c a)) * β ^ a.1‖ < ε := by
          rw [norm_mul, isom_algebraMap, norm_pow]
          exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg β) hβ_le1) (norm_nonneg _)).trans_lt
            (by rw [mul_one]; exact ha_c a)
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hterm ih)
    exact hstrict Finset.univ

/-- Standalone helper: for a monic polynomial `P₀ ∈ K₀[X]` with `P₀(β) = 0`, `P₀'(β) ≠ 0`, and
`P₀.natDegree = (minpoly F β).natDegree`, we have `minpoly K₀ β = P₀` and `IsSeparable K₀ β`. -/
private lemma minpoly_eq_and_isSeparable_of_monic {K₀ F K'' : Type*}
    [Field K₀] [Field F] [Field K''] [Algebra K₀ K''] [Algebra F K'']
    (ιKF : K₀ →+* F)
    (hcompat : ∀ c : K₀, algebraMap F K'' (ιKF c) = algebraMap K₀ K'' c)
    (P₀ : K₀[X]) (β : K'')
    (hP₀_monic : P₀.Monic)
    (hP₀β : Polynomial.aeval β P₀ = 0)
    (hP₀'β : (P₀.map (algebraMap K₀ K'')).derivative.eval β ≠ 0)
    (hdeg : P₀.natDegree = (minpoly F β).natDegree) :
    IsIntegral K₀ β ∧ minpoly K₀ β = P₀ ∧ IsSeparable K₀ β := by
  classical
  have hβ_int : IsIntegral K₀ β := ⟨P₀, hP₀_monic, hP₀β⟩
  have hdvd : minpoly K₀ β ∣ P₀ := minpoly.dvd K₀ β hP₀β
  have hmin_deg : (minpoly K₀ β).natDegree = P₀.natDegree := by
    apply le_antisymm (Polynomial.natDegree_le_of_dvd hdvd hP₀_monic.ne_zero)
    have hroot : Polynomial.aeval β ((minpoly K₀ β).map ιKF) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hhom : (algebraMap F K'').comp ιKF = algebraMap K₀ K'' := RingHom.ext hcompat
      rw [hhom]
      exact minpoly.aeval K₀ β
    have hdvdF : minpoly F β ∣ (minpoly K₀ β).map ιKF := minpoly.dvd F β hroot
    have hne : (minpoly K₀ β).map ιKF ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hβ_int)
    rw [hdeg, ← Polynomial.natDegree_map_eq_of_injective ιKF.injective (minpoly K₀ β)]
    exact Polynomial.natDegree_le_of_dvd hdvdF hne
  have hmin_eq : minpoly K₀ β = P₀ := by
    obtain ⟨q, hq⟩ := hdvd
    have hq_monic : q.Monic := by
      have h1 : (minpoly K₀ β).Monic := minpoly.monic hβ_int
      have h2 := congrArg Polynomial.leadingCoeff hq
      rw [Polynomial.leadingCoeff_mul, hP₀_monic.leadingCoeff, h1.leadingCoeff, one_mul] at h2
      exact h2.symm
    have hq_deg : q.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul (minpoly.ne_zero hβ_int) hq_monic.ne_zero, hmin_deg] at h1
      omega
    rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg, mul_one]
  have hsep : IsSeparable K₀ β := by
    change (minpoly K₀ β).Separable
    rw [hmin_eq]
    have hP₀_irr : Irreducible P₀ := by rw [← hmin_eq]; exact minpoly.irreducible hβ_int
    have hP₀'_ne : P₀.derivative ≠ 0 := by
      intro h0; apply hP₀'β
      rw [Polynomial.derivative_map, h0, Polynomial.map_zero, Polynomial.eval_zero]
    let g : K₀[X] := EuclideanDomain.gcd P₀ P₀.derivative
    have hg_dvd1 : g ∣ P₀ := EuclideanDomain.gcd_dvd_left P₀ P₀.derivative
    have hg_dvd2 : g ∣ P₀.derivative := EuclideanDomain.gcd_dvd_right P₀ P₀.derivative
    have hg_unit : IsUnit g := by
      obtain ⟨q, hq⟩ := hg_dvd1
      rcases hP₀_irr.isUnit_or_isUnit hq with hu | hqu
      · exact hu
      · exfalso
        obtain ⟨u, rfl⟩ := hqu
        have hP₀_dvd_g : P₀ ∣ g := ⟨(u⁻¹ : K₀[X]ˣ), by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
        have hle := Polynomial.natDegree_le_of_dvd (dvd_trans hP₀_dvd_g hg_dvd2) hP₀'_ne
        have hP₀_deg_ne : P₀.natDegree ≠ 0 := by
          rw [← hmin_eq]; exact (minpoly.natDegree_pos hβ_int).ne'
        have hlt := Polynomial.natDegree_derivative_lt (p := P₀) hP₀_deg_ne
        omega
    obtain ⟨u, hu⟩ := hg_unit
    have hbez := EuclideanDomain.gcd_eq_gcd_ab P₀ P₀.derivative
    refine ⟨EuclideanDomain.gcdA P₀ P₀.derivative * (u⁻¹ : K₀[X]ˣ),
      EuclideanDomain.gcdB P₀ P₀.derivative * (u⁻¹ : K₀[X]ˣ), ?_⟩
    calc EuclideanDomain.gcdA P₀ P₀.derivative * (u⁻¹ : K₀[X]ˣ) * P₀ +
          EuclideanDomain.gcdB P₀ P₀.derivative * (u⁻¹ : K₀[X]ˣ) * P₀.derivative
        = (P₀ * EuclideanDomain.gcdA P₀ P₀.derivative +
            P₀.derivative * EuclideanDomain.gcdB P₀ P₀.derivative) * (u⁻¹ : K₀[X]ˣ) := by ring
      _ = g * (u⁻¹ : K₀[X]ˣ) := by rw [← hbez]
      _ = (u : K₀[X]) * (u⁻¹ : K₀[X]ˣ) := by rw [hu]
      _ = 1 := Units.mul_inv u
  exact ⟨hβ_int, hmin_eq, hsep⟩

/-- Helper assembling `Section5.TateResidueTrace p (F0Hat p) K'' (tF0Hat p)` from an explicit
local-field generator `(m₀, P₀, β)` (keeping `m₀, P₀, β` as free parameters avoids unfolding
`Classical.choose` during `isDefEq`). -/
private def tateResidueTrace_of_local_generator (p : ℕ) [hp : Fact p.Prime]
    (K'' : Type) [NormedField K''] [CharP K'' p] [Algebra (F0Hat p) K'']
    [FiniteDimensional (F0Hat p) K''] [CompleteSpace K''] [IsUltrametricDist K'']
    (isom_algebraMap : ∀ x : F0Hat p, ‖algebraMap (F0Hat p) K'' x‖ = ‖x‖)
    (norm_trace_le : ∀ z : K'', ‖Algebra.trace (F0Hat p) K'' z‖ ≤ ‖z‖)
    (m₀ : ℕ) (P₀ : (subLaurentF0Hat p m₀)[X]) (β : K'')
    (hP₀_monic : P₀.Monic)
    (hP₀_deg : P₀.natDegree = Module.finrank (F0Hat p) K'')
    (hβ_le1 : ‖β‖ ≤ 1)
    (hP₀β_zero : (P₀.map ((algebraMap (F0Hat p) K'').comp (subLaurentF0Hat p m₀).subtype)).eval β = 0)
    (hP₀'β_ne :
      (P₀.map ((algebraMap (F0Hat p) K'').comp (subLaurentF0Hat p m₀).subtype)).derivative.eval β ≠ 0)
    (hE_top : IntermediateField.adjoin (F0Hat p) ({β} : Set K'') = ⊤) :
    Section5.TateResidueTrace p (F0Hat p) K'' (tF0Hat p) := by
  classical
  let K₀ := subLaurentF0Hat p m₀
  let ιK₀ : K₀ →+* K'' := (algebraMap (F0Hat p) K'').comp K₀.subtype
  letI : Algebra K₀ K'' :=
    { algebraMap := ιK₀
      commutes' := fun _ _ => mul_comm _ _
      smul_def' := fun a z => Algebra.smul_def a.1 z }
  have hsmul_K₀ : ∀ (a : K₀) (z : K''), a • z = algebraMap (F0Hat p) K'' a.1 * z :=
    fun a z => Algebra.smul_def a.1 z
  let L₀_int : IntermediateField K₀ K'' := IntermediateField.adjoin K₀ ({β} : Set K'')
  let L₀ : Subfield K'' := L₀_int.toSubfield
  have hmap_K₀_le_L₀ : ∀ x : K₀, algebraMap (F0Hat p) K'' x.1 ∈ L₀ := fun x =>
    IntermediateField.algebraMap_mem L₀_int x
  have hAlg_compat : ∀ x : K₀, (algebraMap K₀ L₀_int x : K'') = algebraMap (F0Hat p) K'' x.1 := fun _ => rfl
  -- Integrality, minimal polynomial, and separability of `β` over `K₀`:
  set d : ℕ := Module.finrank (F0Hat p) K''
  have hP₀_aeval_K₀ : Polynomial.aeval β P₀ = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hP₀β_zero
  have hβ_int_F0Hat : IsIntegral (F0Hat p) β := Algebra.IsIntegral.isIntegral β
  have hminF0Hat_deg : (minpoly (F0Hat p) β).natDegree = d := by
    have h1 := IntermediateField.adjoin.finrank hβ_int_F0Hat
    rw [hE_top, IntermediateField.finrank_top'] at h1
    exact h1.symm
  have hmin_data := minpoly_eq_and_isSeparable_of_monic K₀.subtype (fun _ => rfl) P₀ β
    hP₀_monic hP₀_aeval_K₀ hP₀'β_ne (hP₀_deg.trans hminF0Hat_deg.symm)
  have hβ_int_K₀ : IsIntegral K₀ β := hmin_data.1
  have hminK₀_deg : (minpoly K₀ β).natDegree = d := by rw [hmin_data.2.1, hP₀_deg]
  haveI : Algebra.IsSeparable K₀ L₀_int :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K₀ K'').mpr hmin_data.2.2
  -- Power bases `bL : Basis (Fin d) K₀ L₀_int` and `bK : Basis (Fin d) (F0Hat p) K''` with `bL i = bK i = β ^ i`!
  let pbL_int : PowerBasis K₀ L₀_int := IntermediateField.adjoin.powerBasis hβ_int_K₀
  have hdimL : pbL_int.dim = d := by
    rw [IntermediateField.adjoin.powerBasis_dim, hminK₀_deg]
  let bL : Module.Basis (Fin d) K₀ L₀_int :=
    pbL_int.basis.reindex (finCongr hdimL)
  have hbL_val : ∀ i : Fin d, (bL i : K'') = β ^ i.1 := fun i => by
    dsimp only [bL]
    rw [Module.Basis.reindex_apply, pbL_int.basis_eq_pow]
    change ((pbL_int.gen : L₀_int) : K'') ^ ((finCongr hdimL).symm i : ℕ) = β ^ i.1
    simp [pbL_int, IntermediateField.adjoin.powerBasis_gen]
  haveI : Module.Finite K₀ L₀_int := Module.Finite.of_basis bL
  let E : IntermediateField (F0Hat p) K'' := IntermediateField.adjoin (F0Hat p) ({β} : Set K'')
  let pbE : PowerBasis (F0Hat p) E := IntermediateField.adjoin.powerBasis hβ_int_F0Hat
  have hdimE : pbE.dim = d := by
    rw [IntermediateField.adjoin.powerBasis_dim, hminF0Hat_deg]
  let eE : E ≃ₐ[F0Hat p] K'' := (IntermediateField.equivOfEq hE_top).trans IntermediateField.topEquiv
  let bK : Module.Basis (Fin d) (F0Hat p) K'' :=
    (pbE.basis.map eE.toLinearEquiv).reindex (finCongr hdimE)
  have hbK_val : ∀ i : Fin d, bK i = β ^ i.1 := fun i => by
    dsimp only [bK]
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    change ((pbE.basis ((finCongr hdimE).symm i) : E) : K'') = β ^ i.1
    rw [pbE.basis_eq_pow]
    change ((pbE.gen : E) : K'') ^ ((finCongr hdimE).symm i : ℕ) = β ^ i.1
    simp [pbE, IntermediateField.adjoin.powerBasis_gen]
  -- Trace compatibility, density of `p^k`-th roots, and closedness of `L₀`:
  have htrace_eq : ∀ x : L₀_int, Algebra.trace (F0Hat p) K'' x.1 = (Algebra.trace K₀ L₀_int x : F0Hat p) :=
    fun x => trace_eq_of_common_basis K₀.subtype L₀_int.val.toRingHom
      (fun _ => rfl) bL bK (fun i => (hbL_val i).trans (hbK_val i).symm) x
  have htrace_mem_K₀ : ∀ x : L₀, Algebra.trace (F0Hat p) K'' x.1 ∈ K₀ := fun x => by
    rw [htrace_eq x]; exact (Algebra.trace K₀ L₀_int x).2
  have happrox : ∀ (z : K'') {ε : ℝ}, 0 < ε →
      ∃ (z_fin : K'') (k : ℕ), z_fin ^ (p ^ k) ∈ L₀ ∧ ‖z - z_fin‖ < ε :=
    approx_L₀_root_of_power_basis p m₀ K'' isom_algebraMap L₀ hmap_K₀_le_L₀ β hβ_le1
      (IntermediateField.subset_adjoin K₀ {β} (Set.mem_singleton β)) bK hbK_val
  -- Closedness of `L₀` in complete `K''` (finite-dimensional over complete `NontriviallyNormedField K₀`):
  have hL₀_closed : IsClosed (L₀ : Set K'') :=
    isClosed_of_finite_span_subLaurent p m₀ K'' isom_algebraMap L₀ hmap_K₀_le_L₀
      (fun i => (bL i : K'')) (fun i => (bL i).2) (fun z hz => by
        let zL : L₀_int := ⟨z, hz⟩
        refine ⟨fun i => bL.repr zL i, ?_⟩
        have h1 := congrArg L₀_int.val (bL.sum_repr zL).symm
        rw [map_sum] at h1
        change z = ∑ i : Fin d, L₀_int.val (bL.repr zL i • bL i) at h1
        rw [h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hsmul_K₀]; rfl)
  have hwp : ∀ x : L₀, Section5.InWP p x.1 → ∃ z : L₀, Section5.wp p z.1 = x.1 :=
    wp_inter_of_closed_approx L₀ hL₀_closed happrox
  -- Local-field data on `K₀` and finiteness of `ResField vL`:
  have hlocal := subLaurentF0Hat_vK_henselian_and_resField p m₀
  let vK : Valuation K₀ ℝ≥0 :=
    { toFun := fun y => ‖y.1‖₊
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun x y => by simp
      map_add_le_max' := fun x y => by
        exact_mod_cast IsUltrametricDist.norm_add_le_max x.1 y.1 }
  let vL : Valuation L₀ ℝ≥0 :=
    { toFun := fun y => ‖y.1‖₊
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun x y => by simp
      map_add_le_max' := fun x y => by
        exact_mod_cast IsUltrametricDist.norm_add_le_max x.1 y.1 }
  have hv_compat : ∀ x : K₀, vL (algebraMap K₀ L₀_int x) = vK x := fun x => by
    apply NNReal.coe_injective
    change ‖algebraMap (F0Hat p) K'' x.1‖ = ‖x.1‖
    exact isom_algebraMap x.1
  haveI : Finite (ResField vL) := finite_resField_of_finite_ext (L₀ := L₀_int) vK vL hv_compat hlocal.2
  letI : Fintype (ResField vL) := Fintype.ofFinite (ResField vL)
  haveI : CharP L₀ p := charP_subfield (p := p) L₀
  haveI : CharP (ResField vL) p := charP_resField (p := p) vL
  letI : Algebra (ZMod p) (ResField vL) := ZMod.algebra (ResField vL) p
  exact TateResidue.section5TateResidueTraceOfTower (p := p) (K := F0Hat p) (K'' := K'')
    (t := tF0Hat p)
    (norm_tF0Hat p)
    isom_algebraMap
    norm_trace_le
    m₀ K₀ L₀ (tRootF0Hat p m₀)
    (tRootF0Hat_pow p m₀)
    hmap_K₀_le_L₀
    htrace_mem_K₀
    (subLaurentF0Hat_val_discrete p m₀)
    happrox
    hwp
    (hAlgKL := L₀_int.algebra')
    (ResField vL)
    hlocal.1
    hlocal.2
    ⟨RingEquiv.refl _⟩
    hAlg_compat
    htrace_eq

/-- **Concrete `Section5.TateResidueTrace p (F0Hat p) K'' (tF0Hat p)` for EVERY finite complete
ultrametric extension `K'' / F̂_0`**!
Constructed 100% unconditionally by descending a primitive generator to a local-field tower
`K₀ = 𝔽_p((t^{1/p^{m₀}})) ⊆ L₀ = K₀(β) ⊆ K''` via Newton–Hensel (`exists_local_generator_for_finiteExt`)
and invoking `TateResidue.section5TateResidueTraceOfTower`! -/
def F0Hat_tateResidueTrace_finiteExt (p : ℕ) [hp : Fact p.Prime]
    (K'' : Type) [NormedField K''] [CharP K'' p] [Algebra (F0Hat p) K'']
    [FiniteDimensional (F0Hat p) K''] [CompleteSpace K''] [IsUltrametricDist K'']
    (isom_algebraMap : ∀ x : F0Hat p, ‖algebraMap (F0Hat p) K'' x‖ = ‖x‖)
    (norm_trace_le : ∀ z : K'', ‖Algebra.trace (F0Hat p) K'' z‖ ≤ ‖z‖) :
    Section5.TateResidueTrace p (F0Hat p) K'' (tF0Hat p) :=
  let hgen := exists_local_generator_for_finiteExt p K'' isom_algebraMap
  let s := hgen.choose_spec.choose_spec.choose_spec
  tateResidueTrace_of_local_generator p K'' isom_algebraMap norm_trace_le
    hgen.choose hgen.choose_spec.choose hgen.choose_spec.choose_spec.choose
    s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2

/-! #### 6E. Concrete Instantiations of Section 5 Theorems on `F̂_0` -/

/-- **Concrete Theorem 5.4 (`thm:noncover`) over `F̂_0` and ANY finite complete ultrametric extension `K'' / F̂_0`**:
zero abstract `TateResidueTrace` assumption needed! -/
theorem F0Hat_noncover (p : ℕ) [Fact p.Prime]
    (K'' : Type) [NormedField K''] [CharP K'' p] [Algebra (F0Hat p) K'']
    [FiniteDimensional (F0Hat p) K''] [CompleteSpace K''] [IsUltrametricDist K'']
    [Algebra (ZMod p) K'']
    (isom_algebraMap : ∀ x : F0Hat p, ‖algebraMap (F0Hat p) K'' x‖ = ‖x‖)
    (norm_trace_le : ∀ z : K'', ‖Algebra.trace (F0Hat p) K'' z‖ ≤ ‖z‖)
    {r : ℝ} {N : ℕ} (f : Fin N → Section5.OpenDiscAnalytic K'' r)
    (hcover : ∀ x : F0Hat p, ‖x‖ < Real.exp (-r) →
      ∃ j : Fin N, Section5.InWP p ((f j).eval (algebraMap (F0Hat p) K'' x))) :
    ∃ j : Fin N, Section5.SplitsAnalytically p (f j) :=
  Section5.thm_noncover (p := p)
    (F0Hat_tateResidueTrace_finiteExt p K'' isom_algebraMap norm_trace_le) f hcover

/-- **Concrete Theorem 5.4 (`thm:noncover`) directly over `F̂_0` (`K'' = F̂_0`)**:
zero external hypotheses whatsoever! -/
theorem F0Hat_noncover_self (p : ℕ) [Fact p.Prime]
    {r : ℝ} {N : ℕ} (f : Fin N → Section5.OpenDiscAnalytic (F0Hat p) r)
    (hcover : ∀ x : F0Hat p, ‖x‖ < Real.exp (-r) →
      ∃ j : Fin N, Section5.InWP p ((f j).eval x)) :
    ∃ j : Fin N, Section5.SplitsAnalytically p (f j) := by
  let _ : Algebra (ZMod p) (F0Hat p) := ZMod.algebra (F0Hat p) p
  exact Section5.thm_noncover (p := p) (F0Hat_tateResidueTrace_self p) f hcover

end ConcreteSection5TateBridge

end MVLean.Research.PerfectHullMonograph.ExternalLit.ConcreteFields
