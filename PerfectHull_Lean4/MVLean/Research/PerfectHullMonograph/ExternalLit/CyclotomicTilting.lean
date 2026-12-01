/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.PerfectHullMonograph.ExternalLit.PerfectoidTilting
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Cyclotomic Perfectoid Field `ℚ_p(ζ_{p^∞})`, Fontaine–Wintenberger Tilting, and Kartas Transfer

This module formalizes, with **zero `sorry`** and **zero custom global axioms** in Lean 4.36.0,
the mixed-characteristic cyclotomic perfectoid field `ℚ_p(ζ_{p^∞})` and its Fontaine–Wintenberger
tilting correspondence to `F₀ = 𝔽_p((t))^{1/p^∞}` (Kartas *ANT* 2024, Cor. A(a); v7 Corollary 1.2(3)):

1. **Cyclotomic Eisenstein Irreducibility over `ℚ_[p]`**:
   - Proves `cycEisensteinPolyZ p n := (Polynomial.cyclotomic (p ^ (n + 1)) ℤ_[p]).comp (X + 1)`
     is Eisenstein at `(p)` over `ℤ_[p]` for EVERY prime `p ≥ 2` (including `p = 2`) and every `n : ℕ`,
     via the identity `Φ_{p^{n+1}}(X + 1) * X^{p^n} = X^{p^{n+1}}` in `(ZMod p)[X]`.
   - Deduced via Eisenstein's criterion and Gauss's lemma:
     `irreducible_cycEisensteinPolyQ` and `irreducible_cyclotomic_prime_pow_padic`.
2. **Genuine Cyclotomic Tower `ℚ_p(ζ_{p^∞}) = ⋃_{n ≥ 1} ℚ_p(ζ_{p^n}) ⊆ AlgebraicClosure ℚ_[p]`**:
   - Constructs a compatible system `cycZeta p n` (`ζ_{p^{n+1}}`, with `ζ_{p^{n+2}}^p = ζ_{p^{n+1}}`)
     and uniformizers `cycPi p n = cycZeta p n - 1` (`π_{n+1} = ζ_{p^{n+1}} - 1`).
   - Constructs the exact rank-1 `ℝ≥0`-valuation `valQpCycRaw p : Valuation (QpCycRaw p) ℝ≥0`
     (multiplicativity proved unconditionally from the Eisenstein reduction of `π^m`, tower
     compatibility via strict ultrametric domination on `(1 + π_{n+2})^p - 1 = π_{n+1}`),
     verifying `valQpCycRaw p (p : QpCycRaw p) = p⁻¹`,
     `valQpCycRaw p (cycPiRaw p n) = p ^ (-1 / (p ^ n * (p - 1)))`, and
     `resField_valQpCycRaw_equiv : Nonempty (ResField (valQpCycRaw p) ≃+* ZMod p)`.
3. **Unconditional Henselianity & Universe-Polymorphic `ULift` Wrappers**:
   - Proves `IsAdicComplete (Ideal.span {π_n}) (ValRing (valCycKn p n))` for every layer `n`
     via coordinatewise `CompleteSpace ℤ_[p]`, deducing `HenselianLocalRing (ValRing (valCycKn p n))`
     via `IsAdicComplete.henselianRing`, and gluing across the directed union to obtain
     **unconditional** `henselian_valQpCycRaw : HenselianLocalRing (ValRing (valQpCycRaw p))`
     and `instHenselianQpCyc : HenselianLocalRing (ValRing (valQpCyc.{u} p))`.
4. **Unconditional Fontaine–Wintenberger Tilting Isomorphism**:
   - Constructs `fontaine_cyc_mod_pi1_equiv : QpCycModPi1 p ≃+* F0ModT0 p`
     (`𝒪_{ℚ_p(ζ_{p^∞})} / (ζ_p - 1) ≃+* 𝒪_{F₀} / (t₀)`) for EVERY prime `p ≥ 2`.
   - Proves the `PerfLimit` reduction isomorphism `perfLimit_mod_p_equiv_mod_pi1 :
     PerfLimit p (QpCycModP p) ≃+* PerfLimit p (QpCycModPi1 p)` (using `(ζ_p - 1)^p ∈ (p)`),
     yielding the full inverse-limit Fontaine–Wintenberger tilting isomorphism
     `fontaine_cyc_perfLimit_mod_p_equiv : PerfLimit p (QpCycModP p) ≃+* PerfLimit p (F0ModT0 p)`
     and direct comparison `fontaine_cyc_perfLimit_equiv_kummer :
     PerfLimit p (QpCycModP p) ≃+* PerfLimit p (QpModP p)`.
5. **Kartas Cyclotomic Transfer (`Kartas *ANT* 2024, Cor. A(a)`)**:
   - Isolates `KartasCyclotomicTransferHypothesis p` and proves
     `decidable_QpCyc_of_decidable_F0` (universe-polymorphic in `u`) relative to
     `ExternalLit.PerfectoidTilting.encLval` and `ExternalLit.PerfectoidTilting.encLvalPure`.
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph.ExternalLit.CyclotomicTilting

open MVLean.Research.PerfectHullMonograph
open MVLean.Research.PerfectHullMonograph.ExternalLit.PerfectoidTilting
open MVLean.Algebra.ValuedFields
open Polynomial FirstOrder FirstOrder.Language
open scoped NNReal

universe u v

/-! ## Part 1: Cyclotomic Eisenstein Irreducibility over `ℤ_[p]` and `ℚ_[p]` -/

section CyclotomicEisenstein

variable (p : ℕ) [hp : Fact p.Prime]

/-- Degree `[ℚ_p(ζ_{p^{n+1}}) : ℚ_p] = φ(p^{n+1}) = p^n * (p - 1)`. -/
def cycDeg (n : ℕ) : ℕ := p ^ n * (p - 1)

theorem cycDeg_pos (n : ℕ) : 0 < cycDeg p n := by
  unfold cycDeg
  have h1 : 0 < p ^ n := pow_pos hp.out.pos n
  have h2 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  exact Nat.mul_pos h1 h2

omit hp in
theorem cycDeg_succ (n : ℕ) : cycDeg p (n + 1) = p * cycDeg p n := by
  unfold cycDeg
  rw [pow_succ']
  ring

theorem pow_le_cycDeg (n : ℕ) : p ^ n ≤ cycDeg p n := by
  unfold cycDeg
  have h1 : 1 ≤ p - 1 := Nat.le_sub_one_of_lt hp.out.one_lt
  calc p ^ n = p ^ n * 1 := (mul_one _).symm
    _ ≤ p ^ n * (p - 1) := Nat.mul_le_mul_left _ h1

/-- Shifted cyclotomic polynomial `Φ_{p^{n+1}}(X + 1) ∈ ℤ_[p][X]`. -/
def cycEisensteinPolyZ (n : ℕ) : Polynomial ℤ_[p] :=
  (Polynomial.cyclotomic (p ^ (n + 1)) ℤ_[p]).comp (Polynomial.X + Polynomial.C 1)

/-- Shifted cyclotomic polynomial `Φ_{p^{n+1}}(X + 1) ∈ ℚ_[p][X]`. -/
def cycEisensteinPolyQ (n : ℕ) : Polynomial ℚ_[p] :=
  (Polynomial.cyclotomic (p ^ (n + 1)) ℚ_[p]).comp (Polynomial.X + Polynomial.C 1)

theorem cycEisensteinPolyZ_map_Q (n : ℕ) :
    (cycEisensteinPolyZ p n).map (algebraMap ℤ_[p] ℚ_[p]) = cycEisensteinPolyQ p n := by
  unfold cycEisensteinPolyZ cycEisensteinPolyQ
  rw [Polynomial.map_comp, Polynomial.map_cyclotomic]
  simp [Polynomial.map_add, Polynomial.map_X]

theorem cycEisensteinPolyZ_monic (n : ℕ) : (cycEisensteinPolyZ p n).Monic := by
  unfold cycEisensteinPolyZ
  refine (Polynomial.cyclotomic.monic (p ^ (n + 1)) ℤ_[p]).comp
    (Polynomial.monic_X_add_C 1) ?_
  rw [Polynomial.natDegree_X_add_C]
  exact one_ne_zero

theorem cycEisensteinPolyQ_monic (n : ℕ) : (cycEisensteinPolyQ p n).Monic := by
  rw [← cycEisensteinPolyZ_map_Q]
  exact (cycEisensteinPolyZ_monic p n).map _

theorem cycEisensteinPolyZ_natDegree (n : ℕ) :
    (cycEisensteinPolyZ p n).natDegree = cycDeg p n := by
  unfold cycEisensteinPolyZ cycDeg
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_cyclotomic, Polynomial.natDegree_X_add_C,
    mul_one, Nat.totient_prime_pow hp.out (Nat.succ_pos n)]
  simp

theorem cycEisensteinPolyQ_natDegree (n : ℕ) :
    (cycEisensteinPolyQ p n).natDegree = cycDeg p n := by
  rw [← cycEisensteinPolyZ_map_Q, (cycEisensteinPolyZ_monic p n).natDegree_map]
  exact cycEisensteinPolyZ_natDegree p n

theorem cycEisensteinPolyZ_coeff_zero (n : ℕ) :
    (cycEisensteinPolyZ p n).coeff 0 = (p : ℤ_[p]) := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  unfold cycEisensteinPolyZ
  rw [Polynomial.eval_comp]
  simp [Polynomial.eval_one_cyclotomic_prime_pow]

/-- Reduction mod `p`: `Φ_{p^{n+1}}(X + 1) ≡ X^{p^n (p - 1)} (mod p)` in `(ZMod p)[X]`. -/
theorem cycEisensteinPolyZ_map_toZMod (n : ℕ) :
    (cycEisensteinPolyZ p n).map (PadicInt.toZMod (p := p)) =
      (Polynomial.X : Polynomial (ZMod p)) ^ (cycDeg p n) := by
  have : CharP (Polynomial (ZMod p)) p := by
    refine ⟨fun k => ?_⟩
    rw [← CharP.cast_eq_zero_iff (ZMod p) p k]
    constructor
    · intro h
      have hc := congrArg (fun f : Polynomial (ZMod p) => f.coeff 0) h
      simpa using hc
    · intro h
      have : (k : Polynomial (ZMod p)) = Polynomial.C (k : ZMod p) := by rw [map_natCast]
      rw [this, h, map_zero]
  have hadd_pow : ∀ m : ℕ,
      ((Polynomial.X + Polynomial.C 1 : Polynomial (ZMod p))) ^ (p ^ m) =
        Polynomial.X ^ (p ^ m) + 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, one_pow]
  have hmul_id : Polynomial.cyclotomic (p ^ (n + 1)) (ZMod p) *
      (Polynomial.X ^ (p ^ n) - 1) = Polynomial.X ^ (p ^ (n + 1)) - 1 :=
    Polynomial.cyclotomic_prime_pow_mul_X_pow_sub_one (ZMod p) p n
  have hcomp_id := congrArg (fun q : Polynomial (ZMod p) =>
      q.comp (Polynomial.X + Polynomial.C 1)) hmul_id
  simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.one_comp] at hcomp_id
  rw [hadd_pow n, hadd_pow (n + 1)] at hcomp_id
  simp only [add_sub_cancel_right] at hcomp_id
  have hlhs : (cycEisensteinPolyZ p n).map (PadicInt.toZMod (p := p)) =
      (Polynomial.cyclotomic (p ^ (n + 1)) (ZMod p)).comp (Polynomial.X + Polynomial.C 1) := by
    unfold cycEisensteinPolyZ
    rw [Polynomial.map_comp, Polynomial.map_cyclotomic]
    simp [Polynomial.map_add, Polynomial.map_X]
  rw [← hlhs] at hcomp_id
  have hexp : p ^ (n + 1) = cycDeg p n + p ^ n := by
    unfold cycDeg
    have hp1 : 1 ≤ p := hp.out.one_le
    rw [pow_succ]
    zify [hp1]
    ring
  rw [hexp, pow_add] at hcomp_id
  have hX_ne : (Polynomial.X : Polynomial (ZMod p)) ^ (p ^ n) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  exact mul_right_cancel₀ hX_ne hcomp_id

theorem cycEisensteinPolyZ_coeff_mem_span_p (n k : ℕ) (hk : k < cycDeg p n) :
    (cycEisensteinPolyZ p n).coeff k ∈ Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p]) := by
  rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  have hcoeff := congrArg (fun q : Polynomial (ZMod p) => q.coeff k)
    (cycEisensteinPolyZ_map_toZMod p n)
  rw [Polynomial.coeff_map, Polynomial.coeff_X_pow] at hcoeff
  simpa [hk.ne] using hcoeff

/-- **Eisenstein irreducibility of `Φ_{p^{n+1}}(X + 1)` over `ℤ_[p]`.** -/
theorem irreducible_cycEisensteinPolyZ (n : ℕ) : Irreducible (cycEisensteinPolyZ p n) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  let P : Ideal ℤ_[p] := Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p])
  have hP_max : P = IsLocalRing.maximalIdeal ℤ_[p] := (PadicInt.maximalIdeal_eq_span_p).symm
  have hP_prime : P.IsPrime := hP_max ▸ (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).isPrime
  have hlead_not : (cycEisensteinPolyZ p n).leadingCoeff ∉ P := by
    rw [(cycEisensteinPolyZ_monic p n).leadingCoeff, hP_max, IsLocalRing.mem_maximalIdeal]
    exact fun h => h isUnit_one
  have hdeg : (cycEisensteinPolyZ p n).degree = (cycDeg p n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (cycEisensteinPolyZ_monic p n).ne_zero,
      cycEisensteinPolyZ_natDegree]
  have hcoeff_mem : ∀ k : ℕ, (k : WithBot ℕ) < (cycEisensteinPolyZ p n).degree →
      (cycEisensteinPolyZ p n).coeff k ∈ P := by
    intro k hk
    rw [hdeg] at hk
    exact cycEisensteinPolyZ_coeff_mem_span_p p n k (WithBot.coe_lt_coe.mp hk)
  have h0_not_sq : (cycEisensteinPolyZ p n).coeff 0 ∉ P ^ 2 := by
    rw [cycEisensteinPolyZ_coeff_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨u, hu⟩
    have h1 : ‖(p : ℤ_[p])‖ = ‖(p : ℤ_[p]) ^ 2 * u‖ := congrArg norm hu
    rw [norm_mul, norm_pow, PadicInt.norm_p] at h1
    have hle : (p : ℝ)⁻¹ ≤ ((p : ℝ)⁻¹) ^ 2 := by
      calc (p : ℝ)⁻¹ = ((p : ℝ)⁻¹) ^ 2 * ‖u‖ := h1
        _ ≤ ((p : ℝ)⁻¹) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one u) (by positivity)
        _ = ((p : ℝ)⁻¹) ^ 2 := mul_one _
    have hlt : ((p : ℝ)⁻¹) ^ 2 < (p : ℝ)⁻¹ := by
      rw [sq]
      exact mul_lt_of_lt_one_right (inv_pos.mpr hp_pos) (inv_lt_one_of_one_lt₀ hp_gt1)
    exact not_lt_of_ge hle hlt
  exact Polynomial.irreducible_of_eisenstein_criterion hP_prime hlead_not hcoeff_mem
    (by rw [hdeg]; exact_mod_cast cycDeg_pos p n) h0_not_sq
    (cycEisensteinPolyZ_monic p n).isPrimitive

/-- **Eisenstein + Gauss irreducibility of `Φ_{p^{n+1}}(X + 1)` over `ℚ_[p]`.** -/
theorem irreducible_cycEisensteinPolyQ (n : ℕ) : Irreducible (cycEisensteinPolyQ p n) := by
  rw [← cycEisensteinPolyZ_map_Q]
  exact ((cycEisensteinPolyZ_monic p n).irreducible_iff_irreducible_map_fraction_map).mp
    (irreducible_cycEisensteinPolyZ p n)

/-- **Irreducibility of the `p^{n+1}`-th cyclotomic polynomial `Φ_{p^{n+1}}(X)` over `ℚ_[p]`**
for every prime `p ≥ 2` and every `n : ℕ`. -/
theorem irreducible_cyclotomic_prime_pow_padic (n : ℕ) :
    Irreducible (Polynomial.cyclotomic (p ^ (n + 1)) ℚ_[p]) := by
  let e : Polynomial ℚ_[p] ≃+* Polynomial ℚ_[p] :=
    { toFun := fun f => f.comp (Polynomial.X + Polynomial.C 1)
      invFun := fun f => f.comp (Polynomial.X - Polynomial.C 1)
      left_inv := fun f => by
        dsimp only
        rw [Polynomial.comp_assoc]
        simp [Polynomial.add_comp]
      right_inv := fun f => by
        dsimp only
        rw [Polynomial.comp_assoc]
        simp [Polynomial.sub_comp]
      map_mul' := fun _ _ => Polynomial.mul_comp _ _ _
      map_add' := fun _ _ => Polynomial.add_comp }
  have hirr : Irreducible (e (Polynomial.cyclotomic (p ^ (n + 1)) ℚ_[p])) :=
    irreducible_cycEisensteinPolyQ p n
  have hsym : Irreducible (e.symm (e (Polynomial.cyclotomic (p ^ (n + 1)) ℚ_[p]))) :=
    hirr.map e.symm.toMulEquiv
  simpa using hsym

end CyclotomicEisenstein

/-! ## Part 2: Genuine Cyclotomic Tower `ℚ_p(ζ_{p^∞})`, Exact Valuation & Residue Field -/

section MixedCharQpCyc

variable (p : ℕ) [hp : Fact p.Prime]

theorem cyclotomic_prime_degree_ne_zero :
    (Polynomial.cyclotomic p (AlgebraicClosure ℚ_[p])).degree ≠ 0 := by
  rw [Polynomial.degree_eq_natDegree (Polynomial.cyclotomic.monic p _).ne_zero,
    Polynomial.natDegree_cyclotomic, Nat.totient_prime hp.out]
  have h1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  exact_mod_cast h1.ne'

/-- Compatible sequence of primitive `p^{n+1}`-th roots of unity `ζ_{p^{n+1}} ∈ AlgebraicClosure ℚ_[p]`
satisfying `Φ_p(ζ_p) = 0` and `ζ_{p^{n+2}}^p = ζ_{p^{n+1}}`. -/
def cycZeta : ℕ → AlgebraicClosure ℚ_[p]
  | 0 =>
      Classical.choose (IsAlgClosed.exists_root (Polynomial.cyclotomic p (AlgebraicClosure ℚ_[p]))
        (cyclotomic_prime_degree_ne_zero p))
  | n + 1 =>
      Classical.choose (IsAlgClosed.exists_pow_nat_eq (cycZeta n) hp.out.pos)

theorem cycZeta_zero_isRoot :
    Polynomial.IsRoot (Polynomial.cyclotomic p (AlgebraicClosure ℚ_[p])) (cycZeta p 0) :=
  Classical.choose_spec (IsAlgClosed.exists_root (Polynomial.cyclotomic p (AlgebraicClosure ℚ_[p]))
    (cyclotomic_prime_degree_ne_zero p))

theorem cycZeta_succ_pow (n : ℕ) : (cycZeta p (n + 1)) ^ p = cycZeta p n :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (cycZeta p n) hp.out.pos)

theorem cycZeta_isRoot_cyclotomic (n : ℕ) :
    Polynomial.IsRoot (Polynomial.cyclotomic (p ^ (n + 1)) (AlgebraicClosure ℚ_[p])) (cycZeta p n) := by
  induction n with
  | zero => simpa using cycZeta_zero_isRoot p
  | succ n ih =>
    rw [Polynomial.IsRoot, Polynomial.cyclotomic_prime_pow_eq_geom_sum hp.out] at ih ⊢
    rw [← Polynomial.coe_evalRingHom, map_sum] at ih ⊢
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X] at ih ⊢
    have hpow : (cycZeta p (n + 1)) ^ (p ^ (n + 1)) = (cycZeta p n) ^ (p ^ n) := by
      rw [pow_succ', pow_mul, cycZeta_succ_pow]
    simpa [hpow] using ih

/-- Uniformizer `π_{n+1} = ζ_{p^{n+1}} - 1 ∈ AlgebraicClosure ℚ_[p]`. -/
def cycPi (n : ℕ) : AlgebraicClosure ℚ_[p] := cycZeta p n - 1

theorem cycPi_add_one (n : ℕ) : cycPi p n + 1 = cycZeta p n := sub_add_cancel _ _

theorem cycPi_eq_add_pow_sub_one (n : ℕ) :
    cycPi p n = (cycPi p (n + 1) + 1) ^ p - 1 := by
  rw [cycPi_add_one, cycZeta_succ_pow]; rfl

theorem cycPi_isRoot_eisenstein (n : ℕ) :
    Polynomial.aeval (cycPi p n) (cycEisensteinPolyQ p n) = 0 := by
  unfold cycEisensteinPolyQ
  rw [Polynomial.aeval_comp]
  simp only [map_add, Polynomial.aeval_X, map_one, cycPi_add_one]
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
  exact cycZeta_isRoot_cyclotomic p n

theorem minpoly_cycPi (n : ℕ) :
    minpoly ℚ_[p] (cycPi p n) = cycEisensteinPolyQ p n := by
  symm
  exact minpoly.eq_of_irreducible_of_monic (irreducible_cycEisensteinPolyQ p n)
    (cycPi_isRoot_eisenstein p n) (cycEisensteinPolyQ_monic p n)

/-- The `n`-th cyclotomic layer `K_{n+1} = ℚ_p(ζ_{p^{n+1}}) = ℚ_p(π_{n+1}) ⊆ AlgebraicClosure ℚ_[p]`. -/
def QpCycLayer (n : ℕ) : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) :=
  IntermediateField.adjoin ℚ_[p] {cycPi p n}

theorem cycPi_mem_QpCycLayer (n : ℕ) : cycPi p n ∈ QpCycLayer p n :=
  IntermediateField.mem_adjoin_simple_self ℚ_[p] (cycPi p n)

theorem cycZeta_mem_QpCycLayer (n : ℕ) : cycZeta p n ∈ QpCycLayer p n := by
  rw [← cycPi_add_one]
  exact add_mem (cycPi_mem_QpCycLayer p n) (one_mem _)

theorem QpCycLayer_mono_step (n : ℕ) : QpCycLayer p n ≤ QpCycLayer p (n + 1) := by
  unfold QpCycLayer
  rw [IntermediateField.adjoin_le_iff]
  rintro x rfl
  rw [cycPi_eq_add_pow_sub_one p n]
  exact sub_mem (pow_mem (add_mem (cycPi_mem_QpCycLayer p (n + 1)) (one_mem _)) p) (one_mem _)

theorem QpCycLayer_mono {m n : ℕ} (h : m ≤ n) : QpCycLayer p m ≤ QpCycLayer p n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (QpCycLayer_mono_step p _)

theorem cycPi_isIntegral (n : ℕ) : IsIntegral ℚ_[p] (cycPi p n) :=
  ⟨cycEisensteinPolyQ p n, cycEisensteinPolyQ_monic p n, cycPi_isRoot_eisenstein p n⟩

/-- Explicit `ℚ_[p]`-power basis `1, π_{n+1}, ..., π_{n+1}^{d_n - 1}` of `QpCycLayer p n`. -/
def QpCycLayerPowerBasis (n : ℕ) : PowerBasis ℚ_[p] (QpCycLayer p n) :=
  IntermediateField.adjoin.powerBasis (cycPi_isIntegral p n)

theorem QpCycLayerPowerBasis_dim (n : ℕ) :
    (QpCycLayerPowerBasis p n).dim = cycDeg p n := by
  change (IntermediateField.adjoin.powerBasis (cycPi_isIntegral p n)).dim = cycDeg p n
  rw [IntermediateField.adjoin.powerBasis_dim, minpoly_cycPi, cycEisensteinPolyQ_natDegree]

/-- Coordinate `c_i ∈ ℚ_[p]` of `x ∈ QpCycLayer p n` in the power basis `1, π_{n+1}, ..., π_{n+1}^{d_n - 1}`. -/
def QpCycLayerCoord (n : ℕ) (x : QpCycLayer p n) (i : Fin (cycDeg p n)) : ℚ_[p] :=
  (QpCycLayerPowerBasis p n).basis.repr x (i.cast (QpCycLayerPowerBasis_dim p n).symm)

theorem QpCycLayer_eq_sum_coords (n : ℕ) (x : QpCycLayer p n) :
    (x : AlgebraicClosure ℚ_[p]) =
      ∑ i : Fin (cycDeg p n),
        algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpCycLayerCoord p n x i) *
          (cycPi p n) ^ i.val := by
  have hsum := ((QpCycLayerPowerBasis p n).basis.sum_repr x).symm
  have hcoe := congrArg (QpCycLayer p n).val hsum
  rw [map_sum] at hcoe
  change (QpCycLayer p n).val x = _
  rw [hcoe]
  refine Finset.sum_equiv (Fin.castOrderIso (QpCycLayerPowerBasis_dim p n)).toEquiv
    (fun _ => by simp) (fun i _ => ?_)
  rw [PowerBasis.coe_basis, Algebra.smul_def, map_mul, map_pow]
  rfl

theorem QpCycLayerCoord_unique (n : ℕ) (x : QpCycLayer p n) (c : Fin (cycDeg p n) → ℚ_[p])
    (h : (x : AlgebraicClosure ℚ_[p]) =
      ∑ i : Fin (cycDeg p n), algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (c i) *
        (cycPi p n) ^ i.val) :
    ∀ i : Fin (cycDeg p n), QpCycLayerCoord p n x i = c i := by
  let e := Fin.castOrderIso (QpCycLayerPowerBasis_dim p n)
  let c' : Fin (QpCycLayerPowerBasis p n).dim → ℚ_[p] := fun j => c (e j)
  have hx_eq : x = ∑ j : Fin (QpCycLayerPowerBasis p n).dim,
      c' j • (QpCycLayerPowerBasis p n).basis j := by
    apply Subtype.ext
    change (x : AlgebraicClosure ℚ_[p]) = (QpCycLayer p n).val _
    rw [h, map_sum]
    symm
    refine Finset.sum_equiv e.toEquiv (fun _ => by simp) (fun j _ => ?_)
    rw [PowerBasis.coe_basis, Algebra.smul_def, map_mul, map_pow]
    rfl
  intro i
  let f : QpCycLayer p n →ₗ[ℚ_[p] ] ℚ_[p] :=
    (Finsupp.lapply (i.cast (QpCycLayerPowerBasis_dim p n).symm)).comp
      (QpCycLayerPowerBasis p n).basis.repr.toLinearMap
  have hj := congrArg f hx_eq
  rw [map_sum] at hj
  simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_smul,
    Finsupp.lapply_apply, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hj
  simpa [QpCycLayerCoord, c', e] using hj

/-- Exact `ℝ≥0`-weight of a basis term `c * π_{n+1}^i` in `K_{n+1}`:
`‖c‖₊ * p^(-i / d_n)`. -/
def cycTermWeight (n : ℕ) (c : ℚ_[p]) (i : ℕ) : ℝ≥0 :=
  ‖c‖₊ * (p : ℝ≥0) ^ (-(i : ℝ) / (cycDeg p n : ℝ))

theorem cycTermWeight_zero (n i : ℕ) : cycTermWeight p n 0 i = 0 := by
  simp [cycTermWeight]

theorem cycTermWeight_pos {n i : ℕ} {c : ℚ_[p]} (hc : c ≠ 0) :
    0 < cycTermWeight p n c i := by
  unfold cycTermWeight
  have h1 : (0 : ℝ≥0) < ‖c‖₊ := nnNorm_pos.mpr hc
  have h2 : (0 : ℝ≥0) < (p : ℝ≥0) ^ (-(i : ℝ) / (cycDeg p n : ℝ)) :=
    NNReal.rpow_pos (by exact_mod_cast hp.out.pos)
  exact mul_pos h1 h2

/-- Distinct basis indices `i, j < cycDeg p n` with nonzero `p`-adic coefficients have strictly
distinct weights (because `-(c.valuation) - i / d_n` has distinct fractional parts mod `1`). -/
theorem cycTermWeight_eq_imp_index_eq (n : ℕ) {c₁ c₂ : ℚ_[p]} (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0)
    {i j : Fin (cycDeg p n)}
    (heq : cycTermWeight p n c₁ i.val = cycTermWeight p n c₂ j.val) : i = j := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hd_pos : (0 : ℝ) < (cycDeg p n : ℝ) := by exact_mod_cast cycDeg_pos p n
  have hR : (p : ℝ) ^ (-(c₁.valuation : ℝ) - (i.val : ℝ) / (cycDeg p n : ℝ)) =
      (p : ℝ) ^ (-(c₂.valuation : ℝ) - (j.val : ℝ) / (cycDeg p n : ℝ)) := by
    have hcoe := congrArg ((↑) : ℝ≥0 → ℝ) heq
    simp only [cycTermWeight, NNReal.coe_mul, coe_nnNorm, NNReal.coe_rpow,
      NNReal.coe_natCast] at hcoe
    rw [Padic.norm_eq_zpow_neg_valuation h₁, Padic.norm_eq_zpow_neg_valuation h₂] at hcoe
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add hp_pos,
      ← Real.rpow_add hp_pos] at hcoe
    simpa [sub_eq_add_neg, neg_div] using hcoe
  have hexp : -(c₁.valuation : ℝ) - (i.val : ℝ) / (cycDeg p n : ℝ) =
      -(c₂.valuation : ℝ) - (j.val : ℝ) / (cycDeg p n : ℝ) :=
    (Real.rpow_right_inj hp_pos hp_gt1.ne').mp hR
  have hmul : (i.val : ℝ) - (j.val : ℝ) =
      ((c₂.valuation - c₁.valuation : ℤ) : ℝ) * (cycDeg p n : ℝ) := by
    push_cast
    have hd0 : (cycDeg p n : ℝ) ≠ 0 := hd_pos.ne'
    have h1 : ((i.val : ℝ) - (j.val : ℝ)) / (cycDeg p n : ℝ) =
        (c₂.valuation : ℝ) - (c₁.valuation : ℝ) := by
      have : (i.val : ℝ) / (cycDeg p n : ℝ) - (j.val : ℝ) / (cycDeg p n : ℝ) =
          (c₂.valuation : ℝ) - (c₁.valuation : ℝ) := by linarith
      rwa [sub_div]
    exact (div_eq_iff hd0).mp h1
  have hmulZ : (i.val : ℤ) - (j.val : ℤ) = (c₂.valuation - c₁.valuation) * (cycDeg p n : ℤ) := by
    exact_mod_cast hmul
  have hlt_i : (i.val : ℤ) < (cycDeg p n : ℤ) := by exact_mod_cast i.isLt
  have hlt_j : (j.val : ℤ) < (cycDeg p n : ℤ) := by exact_mod_cast j.isLt
  have hzero : c₂.valuation - c₁.valuation = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : (c₂.valuation - c₁.valuation) * (cycDeg p n : ℤ) ≤ -(cycDeg p n : ℤ) := by nlinarith
      linarith
    · have : (cycDeg p n : ℤ) ≤ (c₂.valuation - c₁.valuation) * (cycDeg p n : ℤ) := by nlinarith
      linarith
  rw [hzero, zero_mul] at hmulZ
  exact Fin.ext (by omega)

/-- Exact rank-1 `ℝ≥0`-valuation function on `QpCycLayer p n`. -/
def valCycKnFun (n : ℕ) (x : QpCycLayer p n) : ℝ≥0 :=
  Finset.univ.sup fun i : Fin (cycDeg p n) => cycTermWeight p n (QpCycLayerCoord p n x i) i.val

theorem valCycKnFun_zero (n : ℕ) : valCycKnFun p n 0 = 0 := by
  unfold valCycKnFun
  apply le_antisymm _ zero_le
  refine Finset.sup_le fun i _ => ?_
  have hc : QpCycLayerCoord p n 0 i = 0 := by simp [QpCycLayerCoord]
  rw [hc, cycTermWeight_zero]

theorem valCycKnFun_algebraMap (n : ℕ) (c : ℚ_[p]) :
    valCycKnFun p n (algebraMap ℚ_[p] (QpCycLayer p n) c) = ‖c‖₊ := by
  let i0 : Fin (cycDeg p n) := ⟨0, cycDeg_pos p n⟩
  have hcoords : ∀ i : Fin (cycDeg p n),
      QpCycLayerCoord p n (algebraMap ℚ_[p] (QpCycLayer p n) c) i = if i = i0 then c else 0 :=
    QpCycLayerCoord_unique p n _ (fun i => if i = i0 then c else 0) (by
      rw [Finset.sum_eq_single i0]
      · simp [i0]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ i0) h)
  unfold valCycKnFun
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    rw [hcoords i]
    split_ifs with h
    · subst h; simp [cycTermWeight, i0]
    · simp [cycTermWeight_zero]
  · have hle := Finset.le_sup (f := fun i : Fin (cycDeg p n) =>
      cycTermWeight p n (QpCycLayerCoord p n (algebraMap ℚ_[p] (QpCycLayer p n) c) i) i.val)
      (Finset.mem_univ i0)
    rw [hcoords i0] at hle
    simpa [cycTermWeight, i0] using hle

theorem valCycKnFun_add_le (n : ℕ) (x y : QpCycLayer p n) :
    valCycKnFun p n (x + y) ≤ max (valCycKnFun p n x) (valCycKnFun p n y) := by
  unfold valCycKnFun
  refine Finset.sup_le fun i _ => ?_
  have hcoord : QpCycLayerCoord p n (x + y) i =
      QpCycLayerCoord p n x i + QpCycLayerCoord p n y i := by
    simp [QpCycLayerCoord, map_add]
  rw [hcoord]
  have htri : ‖QpCycLayerCoord p n x i + QpCycLayerCoord p n y i‖₊ ≤
      max ‖QpCycLayerCoord p n x i‖₊ ‖QpCycLayerCoord p n y i‖₊ := by
    exact_mod_cast Padic.nonarchimedean (QpCycLayerCoord p n x i) (QpCycLayerCoord p n y i)
  unfold cycTermWeight
  rcases le_total ‖QpCycLayerCoord p n x i‖₊ ‖QpCycLayerCoord p n y i‖₊ with hle | hle
  · rw [max_eq_right hle] at htri
    refine le_trans (mul_le_mul' htri le_rfl) (le_trans ?_ (le_max_right _ _))
    exact Finset.le_sup (f := fun j : Fin (cycDeg p n) =>
      cycTermWeight p n (QpCycLayerCoord p n y j) j.val) (Finset.mem_univ i)
  · rw [max_eq_left hle] at htri
    refine le_trans (mul_le_mul' htri le_rfl) (le_trans ?_ (le_max_left _ _))
    exact Finset.le_sup (f := fun j : Fin (cycDeg p n) =>
      cycTermWeight p n (QpCycLayerCoord p n x j) j.val) (Finset.mem_univ i)

private lemma cyc_padic_sum_nnNorm_le {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) (B : ℝ≥0)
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

private lemma cyc_padic_sum_nnNorm_lt {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) {B : ℝ≥0}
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

/-- Eisenstein relation expressing `π_{n+1}^{d_n}` in the power basis of `QpCycLayer p n`. -/
theorem cycPi_pow_deg_eq (n : ℕ) :
    (cycPi p n) ^ (cycDeg p n) =
      ∑ r : Fin (cycDeg p n),
        algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])
          (-((cycEisensteinPolyZ p n).coeff r.val) : ℚ_[p]) * (cycPi p n) ^ r.val := by
  have hroot := cycPi_isRoot_eisenstein p n
  rw [Polynomial.aeval_eq_sum_range, cycEisensteinPolyQ_natDegree, Finset.sum_range_succ] at hroot
  have hlead : (cycEisensteinPolyQ p n).coeff (cycDeg p n) = 1 := by
    have hm := cycEisensteinPolyQ_monic p n
    rw [Polynomial.Monic, Polynomial.leadingCoeff, cycEisensteinPolyQ_natDegree] at hm
    exact hm
  rw [hlead, Algebra.smul_def, map_one, one_mul] at hroot
  have hneg := eq_neg_of_add_eq_zero_right hroot
  rw [hneg, ← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcoeff : (cycEisensteinPolyQ p n).coeff r.val =
      (((cycEisensteinPolyZ p n).coeff r.val : ℤ_[p]) : ℚ_[p]) := by
    rw [← cycEisensteinPolyZ_map_Q, Polynomial.coeff_map]; rfl
  rw [Algebra.smul_def, hcoeff, ← neg_mul, ← map_neg]

/-- **Eisenstein power reduction:** For every `m < 2 * d_n`, writing `π_{n+1}^m = ∑_{k < d_n} q_{m,k} π_{n+1}^k`
in `K_{n+1}`:
1. every term satisfies `cycTermWeight p n q_{m,k} k ≤ p^(-m / d_n)`,
2. at the unique index `k₀ = m % d_n`, `cycTermWeight p n q_{m,k₀} k₀ = p^(-m / d_n)`. -/
theorem cycPi_pow_weight_spec (n : ℕ) (m : ℕ) (hm : m < 2 * cycDeg p n) :
    let π : QpCycLayer p n := ⟨cycPi p n, cycPi_mem_QpCycLayer p n⟩
    let d := cycDeg p n
    let w : ℝ≥0 := (p : ℝ≥0) ^ (-(m : ℝ) / (d : ℝ))
    (∀ k : Fin d, cycTermWeight p n (QpCycLayerCoord p n (π ^ m) k) k.val ≤ w) ∧
    (cycTermWeight p n (QpCycLayerCoord p n (π ^ m) ⟨m % d, Nat.mod_lt m (cycDeg_pos p n)⟩)
      (m % d) = w) := by
  intro π d w
  have hd_pos : 0 < d := cycDeg_pos p n
  have hd_pos_R : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hp_pos_nn : (0 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.pos
  have hp_gt1_nn : (1 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.one_lt
  have hrpow_mul : ∀ (a b : ℝ), (p : ℝ≥0) ^ a * (p : ℝ≥0) ^ b = (p : ℝ≥0) ^ (a + b) :=
    fun a b => (NNReal.rpow_add hp_pos_nn.ne' a b).symm
  let eZ : Fin d → ℤ_[p] := fun r => -((cycEisensteinPolyZ p n).coeff r.val)
  have hpi_d_eq : (π ^ d : QpCycLayer p n).1 =
      ∑ r : Fin d, algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (eZ r : ℚ_[p]) * (cycPi p n) ^ r.val := by
    have h1 : (π ^ d : QpCycLayer p n).1 = (cycPi p n) ^ d := by
      change (QpCycLayer p n).val (π ^ d) = _; rw [map_pow]; rfl
    rw [h1]
    exact cycPi_pow_deg_eq p n
  have hpi_d_coords : ∀ r : Fin d, QpCycLayerCoord p n (π ^ d) r = (eZ r : ℚ_[p]) :=
    QpCycLayerCoord_unique p n (π ^ d) (fun r => (eZ r : ℚ_[p])) hpi_d_eq
  have heZ_norm_le : ∀ r : Fin d, ‖(eZ r : ℚ_[p])‖₊ ≤ (p : ℝ≥0)⁻¹ := by
    intro r
    have hmem := cycEisensteinPolyZ_coeff_mem_span_p p n r.val r.isLt
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
    have hnorm : ‖(eZ r : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
      simp only [eZ, PadicInt.coe_neg, norm_neg, hu, PadicInt.coe_mul, PadicInt.coe_natCast,
        norm_mul, Padic.norm_p]
      calc (p : ℝ)⁻¹ * ‖(u : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one u) (by positivity)
        _ = (p : ℝ)⁻¹ := mul_one _
    exact_mod_cast hnorm
  have heZ_zero : eZ ⟨0, hd_pos⟩ = -(p : ℤ_[p]) := by
    simp [eZ, cycEisensteinPolyZ_coeff_zero]
  -- Stronger inductive invariant for all `m < 2 * d`:
  -- when `m < d`: exact basis vector;
  -- when `d ≤ m < 2 * d`: `k₀ = m - d`, `‖c_{k₀} + p‖₊ < p⁻¹`, and for `k ≠ k₀`, `wt(c_k, k) < p^(-m/d)`.
  by_cases hlt : m < d
  · have hcoords : ∀ k : Fin d, QpCycLayerCoord p n (π ^ m) k =
        if k.val = m then 1 else 0 :=
      QpCycLayerCoord_unique p n (π ^ m) (fun k => if k.val = m then 1 else 0) (by
        let k₀ : Fin d := ⟨m, hlt⟩
        rw [Finset.sum_eq_single k₀]
        · simp [k₀]; change (QpCycLayer p n).val (π ^ m) = _; rw [map_pow]; rfl
        · intro k _ hkne
          have : k.val ≠ m := fun h => hkne (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ k₀) h)
    constructor
    · intro k
      rw [hcoords k]
      split_ifs with hk
      · subst hk; simp [cycTermWeight, w, d]
      · simp [cycTermWeight_zero]
    · have hmod : m % d = m := Nat.mod_eq_of_lt hlt
      simp only [hcoords, hmod, ↓reduceIte, cycTermWeight, nnNorm_one, one_mul, w, d]
  · -- Case `d ≤ m < 2 * d`: write `m = d + s` with `s < d`, induct on `s`.
    have hinv : ∀ (s : ℕ) (hs : s < d),
        let ws : ℝ≥0 := (p : ℝ≥0) ^ (-((d + s : ℕ) : ℝ) / (d : ℝ))
        (∀ k : Fin d, k.val ≠ s →
          cycTermWeight p n (QpCycLayerCoord p n (π ^ (d + s)) k) k.val < ws) ∧
        (‖QpCycLayerCoord p n (π ^ (d + s)) ⟨s, hs⟩ + (p : ℚ_[p])‖₊ < (p : ℝ≥0)⁻¹) := by
      intro s
      induction s with
      | zero =>
        intro hs0 ws
        have hws_eq : ws = (p : ℝ≥0)⁻¹ := by
          simp only [ws, Nat.add_zero]
          have hd0 : (d : ℝ) ≠ 0 := hd_pos_R.ne'
          rw [neg_div, div_self hd0, NNReal.rpow_neg_one]
        rw [hws_eq]
        constructor
        · intro k hk0
          simp only [Nat.add_zero]
          rw [hpi_d_coords k]
          unfold cycTermWeight
          have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
          have hpow_lt : (p : ℝ≥0) ^ (-(k.val : ℝ) / (d : ℝ)) < 1 := by
            have hneg : -(k.val : ℝ) / (d : ℝ) < 0 :=
              div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hk_pos)) hd_pos_R
            simpa using NNReal.rpow_lt_rpow_of_exponent_lt hp_gt1_nn hneg
          calc ‖(eZ k : ℚ_[p])‖₊ * (p : ℝ≥0) ^ (-(k.val : ℝ) / (d : ℝ))
              ≤ (p : ℝ≥0)⁻¹ * (p : ℝ≥0) ^ (-(k.val : ℝ) / (d : ℝ)) :=
                mul_le_mul' (heZ_norm_le k) le_rfl
            _ < (p : ℝ≥0)⁻¹ * 1 := mul_lt_mul_of_pos_left hpow_lt (inv_pos.mpr hp_pos_nn)
            _ = (p : ℝ≥0)⁻¹ := mul_one _
        · simp only [Nat.add_zero]
          rw [hpi_d_coords ⟨0, hs0⟩, heZ_zero]
          simp only [PadicInt.coe_neg, PadicInt.coe_natCast, neg_add_cancel, nnNorm_zero]
          exact inv_pos.mpr hp_pos_nn
      | succ s ih =>
        intro hs1
        have hs0 : s < d := Nat.lt_of_succ_lt hs1
        obtain ⟨ih_lt, ih_main⟩ := ih hs0
        intro ws1
        let c : Fin d → ℚ_[p] := QpCycLayerCoord p n (π ^ (d + s))
        -- Multiply `π^(d + s) = ∑ c_j π^j` by `π` and reduce `π^d` using `hpi_d_eq`.
        let cNext : Fin d → ℚ_[p] := fun k =>
          (if hk0 : k.val = 0 then 0 else c ⟨k.val - 1, by omega⟩) +
          c ⟨d - 1, by omega⟩ * (eZ k : ℚ_[p])
        have hcNext_eq : ∀ k : Fin d, QpCycLayerCoord p n (π ^ (d + (s + 1))) k = cNext k := by
          refine QpCycLayerCoord_unique p n (π ^ (d + (s + 1))) cNext ?_
          have hpow_step : ((π ^ (d + (s + 1)) : QpCycLayer p n) : AlgebraicClosure ℚ_[p]) =
              ((π ^ (d + s) : QpCycLayer p n) : AlgebraicClosure ℚ_[p]) * (cycPi p n) := by
            rw [← Nat.add_assoc, pow_succ]; rfl
          rw [hpow_step, QpCycLayer_eq_sum_coords p n (π ^ (d + s)), Finset.sum_mul]
          let last : Fin d := ⟨d - 1, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
          have hlast_term :
              algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (c last) * (cycPi p n) ^ last.val * cycPi p n =
              ∑ k : Fin d, algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (c last * (eZ k : ℚ_[p])) *
                (cycPi p n) ^ k.val := by
            have hpow_d : (cycPi p n) ^ last.val * cycPi p n = (cycPi p n) ^ d := by
              rw [← pow_succ]; congr 1; simp [last]; omega
            have hpi_d_val : (cycPi p n) ^ d =
                ∑ k : Fin d, algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (eZ k : ℚ_[p]) *
                  (cycPi p n) ^ k.val := by
              have : (π ^ d : QpCycLayer p n).1 = (cycPi p n) ^ d := by
                change (QpCycLayer p n).val (π ^ d) = _; rw [map_pow]; rfl
              rw [← this]; exact hpi_d_eq
            rw [mul_assoc, hpow_d, hpi_d_val, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_mul]; ring
          have hrest_term :
              ∑ j ∈ Finset.univ.erase last,
                algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (c j) * (cycPi p n) ^ j.val * cycPi p n =
              ∑ k : Fin d, algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])
                (if hk0 : k.val = 0 then 0 else c ⟨k.val - 1, by omega⟩) * (cycPi p n) ^ k.val := by
            symm
            let zeroFin : Fin d := ⟨0, hd_pos⟩
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroFin)]
            have hz0 : algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])
                (if hk0 : zeroFin.val = 0 then 0 else c ⟨zeroFin.val - 1, by omega⟩) *
                (cycPi p n) ^ zeroFin.val = 0 := by simp [zeroFin]
            rw [hz0, zero_add]
            refine Finset.sum_bij (fun k hk => (⟨k.val - 1, by omega⟩ : Fin d)) ?_ ?_ ?_ ?_
            · intro k hk
              have hk0 : k ≠ zeroFin := (Finset.mem_erase.mp hk).1
              have hval0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
              intro hEq
              have hv := congrArg Fin.val hEq
              have hk_lt := k.isLt
              simp [last] at hv; omega
            · intro k₁ hk₁ k₂ hk₂ hEq
              have h1 : k₁.val ≠ 0 := fun h => (Finset.mem_erase.mp hk₁).1 (Fin.ext h)
              have h2 : k₂.val ≠ 0 := fun h => (Finset.mem_erase.mp hk₂).1 (Fin.ext h)
              have hv := congrArg Fin.val hEq
              dsimp at hv
              exact Fin.ext (by omega)
            · intro j hj
              have hne : j ≠ last := (Finset.mem_erase.mp hj).1
              have hj_lt : j.val + 1 < d := by
                have hlt := j.isLt
                have hval : j.val ≠ d - 1 := fun h => hne (Fin.ext h)
                omega
              refine ⟨⟨j.val + 1, hj_lt⟩, Finset.mem_erase.mpr ⟨fun h => by
                have := congrArg Fin.val h; simp [zeroFin] at this, Finset.mem_univ _⟩,
                Fin.ext (by simp)⟩
            · intro k hk
              have h1 : k.val ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
              simp only [h1, ↓reduceDIte]
              rw [mul_assoc, ← pow_succ]
              congr 2; omega
          rw [hlast_term, hrest_term, add_comm, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [cNext, last, map_add, add_mul]
        -- Note `last = d - 1 ≠ s` since `s + 1 < d`!
        have hlast_ne_s : (⟨d - 1, by omega⟩ : Fin d).val ≠ s := by dsimp; omega
        have hlast_lt : cycTermWeight p n (c ⟨d - 1, by omega⟩) (d - 1) <
            (p : ℝ≥0) ^ (-((d + s : ℕ) : ℝ) / (d : ℝ)) :=
          ih_lt ⟨d - 1, by omega⟩ hlast_ne_s
        have hstep_factor : (p : ℝ≥0) ^ (-((d + (s + 1) : ℕ) : ℝ) / (d : ℝ)) =
            (p : ℝ≥0) ^ (-((d + s : ℕ) : ℝ) / (d : ℝ)) * (p : ℝ≥0) ^ (-(1 : ℝ) / (d : ℝ)) := by
          rw [hrpow_mul]; congr 1
          push_cast; ring
        have htail_lt : ∀ k : Fin d,
            cycTermWeight p n (c ⟨d - 1, by omega⟩ * (eZ k : ℚ_[p])) k.val < ws1 := by
          intro k
          unfold cycTermWeight
          rw [nnNorm_mul]
          have heZ_k := heZ_norm_le k
          have hk_pow_le : (p : ℝ≥0) ^ (-(k.val : ℝ) / (d : ℝ)) ≤ 1 := by
            have hle0 : -(k.val : ℝ) / (d : ℝ) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hd_pos_R.le
            simpa using NNReal.rpow_le_rpow_of_exponent_le hp_gt1_nn.le hle0
          have hpow_rel : (p : ℝ≥0)⁻¹ =
              (p : ℝ≥0) ^ (-((d - 1 : ℕ) : ℝ) / (d : ℝ)) * (p : ℝ≥0) ^ (-(1 : ℝ) / (d : ℝ)) := by
            rw [hrpow_mul, ← NNReal.rpow_neg_one]
            congr 1
            have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
              rw [Nat.cast_sub hd_pos]; simp
            rw [h1]
            have hd0 : (d : ℝ) ≠ 0 := hd_pos_R.ne'
            field_simp [hd0]; ring
          calc ‖c ⟨d - 1, by omega⟩‖₊ * ‖(eZ k : ℚ_[p])‖₊ * (p : ℝ≥0) ^ (-(k.val : ℝ) / (d : ℝ))
              ≤ ‖c ⟨d - 1, by omega⟩‖₊ * (p : ℝ≥0)⁻¹ * 1 :=
                mul_le_mul' (mul_le_mul' le_rfl heZ_k) hk_pow_le
            _ = cycTermWeight p n (c ⟨d - 1, by omega⟩) (d - 1) *
                (p : ℝ≥0) ^ (-(1 : ℝ) / (d : ℝ)) := by
                rw [mul_one, hpow_rel]; unfold cycTermWeight; ring
            _ < (p : ℝ≥0) ^ (-((d + s : ℕ) : ℝ) / (d : ℝ)) * (p : ℝ≥0) ^ (-(1 : ℝ) / (d : ℝ)) :=
                mul_lt_mul_of_pos_right hlast_lt (NNReal.rpow_pos hp_pos_nn)
            _ = ws1 := hstep_factor.symm
        constructor
        · intro k hkne
          rw [hcNext_eq k]
          unfold cNext cycTermWeight
          have htri : ‖(if hk0 : k.val = 0 then 0 else c ⟨k.val - 1, by omega⟩) +
              c ⟨d - 1, by omega⟩ * (eZ k : ℚ_[p])‖₊ ≤
              max ‖if hk0 : k.val = 0 then 0 else c ⟨k.val - 1, by omega⟩‖₊
                ‖c ⟨d - 1, by omega⟩ * (eZ k : ℚ_[p])‖₊ := by
            exact_mod_cast Padic.nonarchimedean _ _
          have h1 : cycTermWeight p n (if hk0 : k.val = 0 then 0 else c ⟨k.val - 1, by omega⟩) k.val < ws1 := by
            by_cases hk0 : k.val = 0
            · simp only [hk0, ↓reduceDIte, cycTermWeight_zero]
              exact NNReal.rpow_pos hp_pos_nn
            · simp only [hk0, ↓reduceDIte]
              have hprev_ne : (⟨k.val - 1, by omega⟩ : Fin d).val ≠ s := by dsimp; omega
              have hprev_lt := ih_lt ⟨k.val - 1, by omega⟩ hprev_ne
              have hpow_shift : (p : ℝ≥0) ^ (-(k.val : ℝ) / (d : ℝ)) =
                  (p : ℝ≥0) ^ (-((k.val - 1 : ℕ) : ℝ) / (d : ℝ)) * (p : ℝ≥0) ^ (-(1 : ℝ) / (d : ℝ)) := by
                rw [hrpow_mul]; congr 1
                have hcast : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
                  rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0)]; simp
                rw [hcast]; ring
              unfold cycTermWeight
              rw [hpow_shift, ← mul_assoc, show ws1 = _ from hstep_factor]
              exact mul_lt_mul_of_pos_right hprev_lt (NNReal.rpow_pos hp_pos_nn)
          have h2 := htail_lt k
          rcases le_total ‖if hk0 : k.val = 0 then 0 else c ⟨k.val - 1, by omega⟩‖₊
              ‖c ⟨d - 1, by omega⟩ * (eZ k : ℚ_[p])‖₊ with hle | hle
          · rw [max_eq_right hle] at htri
            exact lt_of_le_of_lt (mul_le_mul' htri le_rfl) h2
          · rw [max_eq_left hle] at htri
            exact lt_of_le_of_lt (mul_le_mul' htri le_rfl) h1
        · rw [hcNext_eq ⟨s + 1, hs1⟩]
          have hne0 : (⟨s + 1, hs1⟩ : Fin d).val ≠ 0 := Nat.succ_ne_zero s
          simp only [cNext, hne0, ↓reduceDIte, Nat.add_sub_cancel]
          have htail_norm : ‖c ⟨d - 1, by omega⟩ * (eZ ⟨s + 1, hs1⟩ : ℚ_[p])‖₊ < (p : ℝ≥0)⁻¹ := by
            have hlt_w := htail_lt ⟨s + 1, hs1⟩
            unfold cycTermWeight at hlt_w
            have hws_eq : ws1 = (p : ℝ≥0)⁻¹ * (p : ℝ≥0) ^ (-((s + 1 : ℕ) : ℝ) / (d : ℝ)) := by
              simp only [ws1]
              rw [← NNReal.rpow_neg_one, hrpow_mul]; congr 1
              have hd0 : (d : ℝ) ≠ 0 := hd_pos_R.ne'
              push_cast; field_simp [hd0]; ring
            rw [hws_eq] at hlt_w
            exact lt_of_mul_lt_mul_right hlt_w zero_le
          have hrearr : c ⟨s, hs0⟩ + c ⟨d - 1, by omega⟩ * (eZ ⟨s + 1, hs1⟩ : ℚ_[p]) + (p : ℚ_[p]) =
              (c ⟨s, hs0⟩ + (p : ℚ_[p])) + c ⟨d - 1, by omega⟩ * (eZ ⟨s + 1, hs1⟩ : ℚ_[p]) := by ring
          rw [hrearr]
          have htri : ‖(c ⟨s, hs0⟩ + (p : ℚ_[p])) +
              c ⟨d - 1, by omega⟩ * (eZ ⟨s + 1, hs1⟩ : ℚ_[p])‖₊ ≤
              max ‖c ⟨s, hs0⟩ + (p : ℚ_[p])‖₊
                ‖c ⟨d - 1, by omega⟩ * (eZ ⟨s + 1, hs1⟩ : ℚ_[p])‖₊ := by
            exact_mod_cast Padic.nonarchimedean _ _
          exact lt_of_le_of_lt htri (max_lt ih_main htail_norm)
    let s : ℕ := m - d
    have hs_lt : s < d := by omega
    have hm_eq : m = d + s := by omega
    obtain ⟨hothers, hmain⟩ := hinv s hs_lt
    have hmod : m % d = s := by
      calc m % d = (s + d) % d := by congr 1; omega
        _ = s := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
    have hmain_norm : ‖QpCycLayerCoord p n (π ^ m) ⟨s, hs_lt⟩‖₊ = (p : ℝ≥0)⁻¹ := by
      rw [hm_eq]
      have hdecomp : QpCycLayerCoord p n (π ^ (d + s)) ⟨s, hs_lt⟩ =
          -(p : ℚ_[p]) + (QpCycLayerCoord p n (π ^ (d + s)) ⟨s, hs_lt⟩ + (p : ℚ_[p])) := by ring
      rw [hdecomp]
      apply NNReal.coe_injective
      simp only [coe_nnNorm]
      have hlt_r : ‖QpCycLayerCoord p n (π ^ (d + s)) ⟨s, hs_lt⟩ + (p : ℚ_[p])‖ <
          ‖-(p : ℚ_[p])‖ := by
        rw [norm_neg, Padic.norm_p, ← coe_nnNorm]
        exact_mod_cast hmain
      rw [Padic.add_eq_max_of_ne hlt_r.ne', max_eq_left hlt_r.le, norm_neg, Padic.norm_p]
      simp
    have hmain_wt : cycTermWeight p n (QpCycLayerCoord p n (π ^ m) ⟨s, hs_lt⟩) s = w := by
      unfold cycTermWeight
      change ‖QpCycLayerCoord p n (π ^ m) ⟨s, hs_lt⟩‖₊ * (p : ℝ≥0) ^ (-(s : ℝ) / (d : ℝ)) = w
      rw [hmain_norm, ← NNReal.rpow_neg_one, hrpow_mul]
      simp only [w]
      congr 1
      have hd0 : (d : ℝ) ≠ 0 := hd_pos_R.ne'
      have hmR : (m : ℝ) = (d : ℝ) + (s : ℝ) := by exact_mod_cast hm_eq
      rw [hmR]; field_simp [hd0]; ring
    constructor
    · intro k
      by_cases hks : k.val = s
      · have hkf : k = ⟨s, hs_lt⟩ := Fin.ext hks
        rw [hkf]; exact hmain_wt.le
      · rw [hm_eq]
        simpa [w, ← hm_eq] using (hothers k hks).le
    · have hfin : (⟨m % d, Nat.mod_lt m hd_pos⟩ : Fin d) = ⟨s, hs_lt⟩ := Fin.ext hmod
      rw [hfin, hmod]
      exact hmain_wt

/-- **Unconditional multiplicativity of `valCycKnFun p n`** on `K_{n+1} = ℚ_p(ζ_{p^{n+1}})`. -/
theorem valCycKnFun_mul (n : ℕ) (x y : QpCycLayer p n) :
    valCycKnFun p n (x * y) = valCycKnFun p n x * valCycKnFun p n y := by
  by_cases hx : x = 0
  · subst hx; simp [valCycKnFun_zero]
  by_cases hy : y = 0
  · subst hy; simp [valCycKnFun_zero]
  let d := cycDeg p n
  have hd_pos : 0 < d := cycDeg_pos p n
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  let wx : Fin d → ℝ≥0 := fun i => cycTermWeight p n (QpCycLayerCoord p n x i) i.val
  let wy : Fin d → ℝ≥0 := fun j => cycTermWeight p n (QpCycLayerCoord p n y j) j.val
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ wx hne
  obtain ⟨j₀, -, hj₀_max⟩ := Finset.exists_max_image Finset.univ wy hne
  have hvx_eq : valCycKnFun p n x = wx i₀ :=
    le_antisymm (Finset.sup_le fun i _ => hi₀_max i (Finset.mem_univ i))
      (Finset.le_sup (f := wx) (Finset.mem_univ i₀))
  have hvy_eq : valCycKnFun p n y = wy j₀ :=
    le_antisymm (Finset.sup_le fun j _ => hj₀_max j (Finset.mem_univ j))
      (Finset.le_sup (f := wy) (Finset.mem_univ j₀))
  have hcx_ne : QpCycLayerCoord p n x i₀ ≠ 0 := by
    intro h0
    have hall : ∀ i : Fin d, QpCycLayerCoord p n x i = 0 := by
      intro i
      have hle : wx i ≤ 0 := by simpa [wx, h0, cycTermWeight_zero] using hi₀_max i (Finset.mem_univ i)
      by_contra hci
      exact not_lt_of_ge hle (cycTermWeight_pos p hci)
    apply hx; apply Subtype.ext
    rw [QpCycLayer_eq_sum_coords p n x]
    exact Finset.sum_eq_zero fun i _ => by simp [hall i]
  have hcy_ne : QpCycLayerCoord p n y j₀ ≠ 0 := by
    intro h0
    have hall : ∀ j : Fin d, QpCycLayerCoord p n y j = 0 := by
      intro j
      have hle : wy j ≤ 0 := by simpa [wy, h0, cycTermWeight_zero] using hj₀_max j (Finset.mem_univ j)
      by_contra hcj
      exact not_lt_of_ge hle (cycTermWeight_pos p hcj)
    apply hy; apply Subtype.ext
    rw [QpCycLayer_eq_sum_coords p n y]
    exact Finset.sum_eq_zero fun j _ => by simp [hall j]
  have hwx_pos : 0 < wx i₀ := cycTermWeight_pos p hcx_ne
  have hwy_pos : 0 < wy j₀ := cycTermWeight_pos p hcy_ne
  have hi₀_strict : ∀ i : Fin d, i ≠ i₀ → wx i < wx i₀ := by
    intro i hne_i
    refine lt_of_le_of_ne (hi₀_max i (Finset.mem_univ i)) fun heq => ?_
    by_cases hci : QpCycLayerCoord p n x i = 0
    · simp only [wx, hci, cycTermWeight_zero] at heq; exact hwx_pos.ne heq
    · exact hne_i (cycTermWeight_eq_imp_index_eq p n hci hcx_ne heq)
  have hj₀_strict : ∀ j : Fin d, j ≠ j₀ → wy j < wy j₀ := by
    intro j hne_j
    refine lt_of_le_of_ne (hj₀_max j (Finset.mem_univ j)) fun heq => ?_
    by_cases hcj : QpCycLayerCoord p n y j = 0
    · simp only [wy, hcj, cycTermWeight_zero] at heq; exact hwy_pos.ne heq
    · exact hne_j (cycTermWeight_eq_imp_index_eq p n hcj hcy_ne heq)
  let π : QpCycLayer p n := ⟨cycPi p n, cycPi_mem_QpCycLayer p n⟩
  let q : Fin d → Fin d → Fin d → ℚ_[p] :=
    fun i j k => QpCycLayerCoord p n (π ^ (i.val + j.val)) k
  let prodCoeff : Fin d → ℚ_[p] := fun k =>
    ∑ i : Fin d, ∑ j : Fin d, QpCycLayerCoord p n x i * QpCycLayerCoord p n y j * q i j k
  have hxy_coords : ∀ k : Fin d, QpCycLayerCoord p n (x * y) k = prodCoeff k := by
    apply QpCycLayerCoord_unique p n (x * y) prodCoeff
    change (x : AlgebraicClosure ℚ_[p]) * (y : AlgebraicClosure ℚ_[p]) = _
    rw [QpCycLayer_eq_sum_coords p n x, QpCycLayer_eq_sum_coords p n y, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    symm
    simp_rw [prodCoeff, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hq_sum : (cycPi p n) ^ (i.val + j.val) =
        ∑ k : Fin d, algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (q i j k) * (cycPi p n) ^ k.val := by
      have h1 : (π ^ (i.val + j.val) : QpCycLayer p n).1 = (cycPi p n) ^ (i.val + j.val) := by
        change (QpCycLayer p n).val (π ^ (i.val + j.val)) = _; rw [map_pow]; rfl
      rw [← h1]
      exact QpCycLayer_eq_sum_coords p n (π ^ (i.val + j.val))
    calc ∑ k : Fin d,
          algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])
            (QpCycLayerCoord p n x i * QpCycLayerCoord p n y j * q i j k) * (cycPi p n) ^ k.val
        = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpCycLayerCoord p n x i) *
          algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpCycLayerCoord p n y j) *
          ∑ k : Fin d, algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (q i j k) * (cycPi p n) ^ k.val := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [map_mul]; ring
      _ = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpCycLayerCoord p n x i) *
          algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (QpCycLayerCoord p n y j) *
          (cycPi p n) ^ (i.val + j.val) := by rw [← hq_sum]
      _ = _ := by rw [pow_add]; ring
  have hp_pos_nn : (0 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.pos
  have hrpow_mul : ∀ (a b : ℝ), (p : ℝ≥0) ^ a * (p : ℝ≥0) ^ b = (p : ℝ≥0) ^ (a + b) :=
    fun a b => (NNReal.rpow_add hp_pos_nn.ne' a b).symm
  have hterm_le : ∀ (i j k : Fin d),
      cycTermWeight p n (QpCycLayerCoord p n x i * QpCycLayerCoord p n y j * q i j k) k.val ≤
        wx i * wy j := by
    intro i j k
    have hq_le := (cycPi_pow_weight_spec p n (i.val + j.val) (by omega)).1 k
    unfold cycTermWeight at hq_le ⊢
    rw [nnNorm_mul, nnNorm_mul]
    calc ‖QpCycLayerCoord p n x i‖₊ * ‖QpCycLayerCoord p n y j‖₊ * ‖q i j k‖₊ *
          (p : ℝ≥0) ^ (-(k.val : ℝ) / (d : ℝ))
        = ‖QpCycLayerCoord p n x i‖₊ * ‖QpCycLayerCoord p n y j‖₊ *
          (‖q i j k‖₊ * (p : ℝ≥0) ^ (-(k.val : ℝ) / (d : ℝ))) := by ring
      _ ≤ ‖QpCycLayerCoord p n x i‖₊ * ‖QpCycLayerCoord p n y j‖₊ *
          (p : ℝ≥0) ^ (-((i.val + j.val : ℕ) : ℝ) / (d : ℝ)) :=
            mul_le_mul' le_rfl hq_le
      _ = wx i * wy j := by
          simp only [wx, wy, cycTermWeight]
          have hpow : (p : ℝ≥0) ^ (-((i.val + j.val : ℕ) : ℝ) / (d : ℝ)) =
              (p : ℝ≥0) ^ (-(i.val : ℝ) / (d : ℝ)) * (p : ℝ≥0) ^ (-(j.val : ℝ) / (d : ℝ)) := by
            rw [hrpow_mul]; congr 1; push_cast; ring
          rw [hpow]; ring
  rw [hvx_eq, hvy_eq]
  apply le_antisymm
  · unfold valCycKnFun
    refine Finset.sup_le fun k _ => ?_
    rw [hxy_coords k]
    have hfactor_pos : (0 : ℝ≥0) < (p : ℝ≥0) ^ (-(k.val : ℝ) / (d : ℝ)) :=
      NNReal.rpow_pos hp_pos_nn
    let B : ℝ≥0 := wx i₀ * wy j₀ / (p : ℝ≥0) ^ (-(k.val : ℝ) / (d : ℝ))
    have hbound : ‖prodCoeff k‖₊ ≤ B := by
      refine cyc_padic_sum_nnNorm_le p Finset.univ _ B fun i _ => ?_
      refine cyc_padic_sum_nnNorm_le p Finset.univ _ B fun j _ => ?_
      rw [le_div_iff₀ hfactor_pos]
      exact le_trans (hterm_le i j k)
        (mul_le_mul' (hi₀_max i (Finset.mem_univ i)) (hj₀_max j (Finset.mem_univ j)))
    exact (le_div_iff₀ hfactor_pos).mp hbound
  · let k₀ : Fin d := ⟨(i₀.val + j₀.val) % d, Nat.mod_lt _ hd_pos⟩
    let term : Fin d × Fin d → ℚ_[p] := fun ij =>
      QpCycLayerCoord p n x ij.1 * QpCycLayerCoord p n y ij.2 * q ij.1 ij.2 k₀
    have hsum_eq : prodCoeff k₀ =
        term (i₀, j₀) + ∑ ij ∈ Finset.univ.erase (i₀, j₀), term ij := by
      have h1 : prodCoeff k₀ = ∑ ij : Fin d × Fin d, term ij := by
        simp [prodCoeff, term, Fintype.sum_prod_type]
      rw [h1, Finset.add_sum_erase _ _ (Finset.mem_univ (i₀, j₀))]
    have hfactor_pos : (0 : ℝ≥0) < (p : ℝ≥0) ^ (-(k₀.val : ℝ) / (d : ℝ)) :=
      NNReal.rpow_pos hp_pos_nn
    have hdom_wt : cycTermWeight p n (term (i₀, j₀)) k₀.val = wx i₀ * wy j₀ := by
      have hq_eq := (cycPi_pow_weight_spec p n (i₀.val + j₀.val) (by omega)).2
      unfold cycTermWeight at hq_eq ⊢
      simp only [term, nnNorm_mul]
      calc ‖QpCycLayerCoord p n x i₀‖₊ * ‖QpCycLayerCoord p n y j₀‖₊ * ‖q i₀ j₀ k₀‖₊ *
            (p : ℝ≥0) ^ (-(k₀.val : ℝ) / (d : ℝ))
          = ‖QpCycLayerCoord p n x i₀‖₊ * ‖QpCycLayerCoord p n y j₀‖₊ *
            (‖q i₀ j₀ k₀‖₊ * (p : ℝ≥0) ^ (-(k₀.val : ℝ) / (d : ℝ))) := by ring
        _ = ‖QpCycLayerCoord p n x i₀‖₊ * ‖QpCycLayerCoord p n y j₀‖₊ *
            (p : ℝ≥0) ^ (-((i₀.val + j₀.val : ℕ) : ℝ) / (d : ℝ)) := by rw [hq_eq]
        _ = wx i₀ * wy j₀ := by
            simp only [wx, wy, cycTermWeight]
            have hpow : (p : ℝ≥0) ^ (-((i₀.val + j₀.val : ℕ) : ℝ) / (d : ℝ)) =
                (p : ℝ≥0) ^ (-(i₀.val : ℝ) / (d : ℝ)) * (p : ℝ≥0) ^ (-(j₀.val : ℝ) / (d : ℝ)) := by
              rw [hrpow_mul]; congr 1; push_cast; ring
            rw [hpow]; ring
    have hdom_norm : ‖term (i₀, j₀)‖₊ = wx i₀ * wy j₀ / (p : ℝ≥0) ^ (-(k₀.val : ℝ) / (d : ℝ)) := by
      rw [eq_div_iff hfactor_pos.ne']
      exact hdom_wt
    have hdom_pos : 0 < ‖term (i₀, j₀)‖₊ := by
      rw [hdom_norm]
      exact div_pos (mul_pos hwx_pos hwy_pos) hfactor_pos
    have hrest_lt : ‖∑ ij ∈ Finset.univ.erase (i₀, j₀), term ij‖₊ < ‖term (i₀, j₀)‖₊ := by
      refine cyc_padic_sum_nnNorm_lt p _ _ hdom_pos fun ij hij => ?_
      have hne_ij : ij ≠ (i₀, j₀) := (Finset.mem_erase.mp hij).1
      rw [hdom_norm, lt_div_iff₀ hfactor_pos]
      refine lt_of_le_of_lt (hterm_le ij.1 ij.2 k₀) ?_
      by_cases hi : ij.1 = i₀
      · have hj : ij.2 ≠ j₀ := fun h => hne_ij (Prod.ext hi h)
        rw [hi]
        exact mul_lt_mul_of_pos_left (hj₀_strict ij.2 hj) hwx_pos
      · exact lt_of_le_of_lt
          (mul_le_mul' le_rfl (hj₀_max ij.2 (Finset.mem_univ _)))
          (mul_lt_mul_of_pos_right (hi₀_strict ij.1 hi) hwy_pos)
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
    have hle_sup := Finset.le_sup (f := fun k : Fin d =>
        cycTermWeight p n (QpCycLayerCoord p n (x * y) k) k.val) (Finset.mem_univ k₀)
    rw [hxy_coords k₀, cycTermWeight, hprod_norm, hdom_norm, div_mul_cancel₀ _ hfactor_pos.ne'] at hle_sup
    exact hle_sup

/-- Layer-`n` valuation `valCycKn p n : Valuation (QpCycLayer p n) ℝ≥0`. -/
def valCycKn (n : ℕ) : Valuation (QpCycLayer p n) ℝ≥0 where
  toFun := valCycKnFun p n
  map_zero' := valCycKnFun_zero p n
  map_one' := by simpa using valCycKnFun_algebraMap p n 1
  map_mul' := valCycKnFun_mul p n
  map_add_le_max' := valCycKnFun_add_le p n

/-- Exact valuation of the uniformizer `π_{n+1} = ζ_{p^{n+1}} - 1` at layer `n`:
`v(π_{n+1}) = p ^ (-1 / (p ^ n * (p - 1)))`. -/
theorem valCycKn_cycPi (n : ℕ) :
    valCycKn p n ⟨cycPi p n, cycPi_mem_QpCycLayer p n⟩ =
      (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p n : ℝ)) := by
  have hspec := (cycPi_pow_weight_spec p n 1 (by
    have := cycDeg_pos p n; omega))
  let π : QpCycLayer p n := ⟨cycPi p n, cycPi_mem_QpCycLayer p n⟩
  have h1 : π ^ 1 = π := pow_one π
  change valCycKnFun p n π = _
  rw [← h1]
  apply le_antisymm
  · unfold valCycKnFun
    refine Finset.sup_le fun k _ => ?_
    simpa using hspec.1 k
  · have hle := Finset.le_sup (f := fun k : Fin (cycDeg p n) =>
      cycTermWeight p n (QpCycLayerCoord p n (π ^ 1) k) k.val)
      (Finset.mem_univ ⟨1 % cycDeg p n, Nat.mod_lt 1 (cycDeg_pos p n)⟩)
    rw [hspec.2] at hle
    simpa [valCycKnFun, h1] using hle

/-- Strict ultrametric sum principle for any valuation: if a finite sum has a unique strictly
dominant term, the valuation of the sum equals the valuation of that term. -/
theorem valuation_sum_eq_of_strict_max {K : Type*} [Field K]
    (v : Valuation K ℝ≥0) {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → K)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hstrict : ∀ i ∈ s, i ≠ i₀ → v (t i) < v (t i₀)) :
    v (∑ i ∈ s, t i) = v (t i₀) := by
  rw [← Finset.add_sum_erase s t hi₀]
  by_cases hempty : (s.erase i₀) = ∅
  · simp [hempty]
  · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hpos : 0 < v (t i₀) :=
      lt_of_le_of_lt zero_le (hstrict j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    have hsum_lt : ∀ r : Finset ι, (∀ i ∈ r, v (t i) < v (t i₀)) → v (∑ i ∈ r, t i) < v (t i₀) := by
      intro r hr
      induction r using Finset.induction_on with
      | empty => simpa using hpos
      | @insert a r ha ih =>
        rw [Finset.sum_insert ha]
        exact lt_of_le_of_lt (v.map_add_le_max' _ _)
          (max_lt (hr a (Finset.mem_insert_self a r))
            (ih fun b hb => hr b (Finset.mem_insert_of_mem hb)))
    have hrest_lt : v (∑ i ∈ s.erase i₀, t i) < v (t i₀) :=
      hsum_lt (s.erase i₀) fun i hi =>
        hstrict i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
    exact v.map_add_eq_of_lt_left hrest_lt

/-- **Tower compatibility:** `valCycKn p (n + 1)` restricts to `valCycKn p n` along
`QpCycLayer p n ≤ QpCycLayer p (n + 1)`. -/
theorem valCycKn_mono_step (n : ℕ) (x : QpCycLayer p n) :
    valCycKn p (n + 1) ⟨x.1, QpCycLayer_mono_step p n x.2⟩ = valCycKn p n x := by
  let x' : QpCycLayer p (n + 1) := ⟨x.1, QpCycLayer_mono_step p n x.2⟩
  let πn : QpCycLayer p (n + 1) := ⟨cycPi p n, QpCycLayer_mono_step p n (cycPi_mem_QpCycLayer p n)⟩
  let π1 : QpCycLayer p (n + 1) := ⟨cycPi p (n + 1), cycPi_mem_QpCycLayer p (n + 1)⟩
  have hp_pos_nn : (0 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.pos
  have hp_gt1_nn : (1 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.one_lt
  have hdn_pos : (0 : ℝ) < (cycDeg p n : ℝ) := by exact_mod_cast cycDeg_pos p n
  have hdn1_pos : (0 : ℝ) < (cycDeg p (n + 1) : ℝ) := by exact_mod_cast cycDeg_pos p (n + 1)
  have hv_pi1 : valCycKn p (n + 1) π1 = (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p (n + 1) : ℝ)) :=
    valCycKn_cycPi p (n + 1)
  -- Compute `valCycKn p (n + 1) πn = p^(-1 / cycDeg p n)` via `πn = (π1 + 1)^p - 1 = ∑_{r=1}^p C(p,r) π1^r`.
  have hv_pin : valCycKn p (n + 1) πn = (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p n : ℝ)) := by
    have hbin : πn = ∑ r ∈ Finset.Icc 1 p,
        algebraMap ℚ_[p] (QpCycLayer p (n + 1)) (Nat.choose p r : ℚ_[p]) * π1 ^ r := by
      apply Subtype.ext
      change cycPi p n = _
      rw [cycPi_eq_add_pow_sub_one p n, add_pow]
      have h0 : Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp)]
      simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [add_sub_cancel_left]
      change _ = (QpCycLayer p (n + 1)).val
        (∑ r ∈ Finset.Icc 1 p,
          algebraMap ℚ_[p] (QpCycLayer p (n + 1)) (Nat.choose p r : ℚ_[p]) * π1 ^ r)
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, map_pow]
      change (cycPi p (n + 1)) ^ r * (Nat.choose p r : AlgebraicClosure ℚ_[p]) =
        algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (Nat.choose p r : ℚ_[p]) * (cycPi p (n + 1)) ^ r
      rw [map_natCast, mul_comm]
    rw [hbin]
    have hdom_val : valCycKn p (n + 1)
        (algebraMap ℚ_[p] (QpCycLayer p (n + 1)) (Nat.choose p p : ℚ_[p]) * π1 ^ p) =
        (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p n : ℝ)) := by
      rw [Nat.choose_self, Nat.cast_one, map_one, one_mul, map_pow, hv_pi1,
        ← NNReal.rpow_natCast, ← NNReal.rpow_mul]
      congr 1
      have hsucc : (cycDeg p (n + 1) : ℝ) = (p : ℝ) * (cycDeg p n : ℝ) := by
        exact_mod_cast cycDeg_succ p n
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      rw [hsucc]; field_simp [hp0]
    rw [← hdom_val]
    refine valuation_sum_eq_of_strict_max (valCycKn p (n + 1)) (Finset.Icc 1 p)
      (fun r => algebraMap ℚ_[p] (QpCycLayer p (n + 1)) (Nat.choose p r : ℚ_[p]) * π1 ^ r)
      (Finset.mem_Icc.mpr ⟨hp.out.one_le, le_rfl⟩) ?_
    intro r hr hrne
    rw [hdom_val, map_mul, map_pow, hv_pi1]
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr_lt : r < p := lt_of_le_of_ne (Finset.mem_Icc.mp hr).2 hrne
    have hdvd : p ∣ Nat.choose p r := hp.out.dvd_choose_self (by omega) hr_lt
    obtain ⟨m, hm⟩ := hdvd
    have hnorm_choose : valCycKn p (n + 1)
        (algebraMap ℚ_[p] (QpCycLayer p (n + 1)) (Nat.choose p r : ℚ_[p])) ≤ (p : ℝ≥0)⁻¹ := by
      change valCycKnFun p (n + 1) (algebraMap ℚ_[p] (QpCycLayer p (n + 1)) (Nat.choose p r : ℚ_[p])) ≤ _
      rw [valCycKnFun_algebraMap, hm, Nat.cast_mul, nnNorm_mul]
      have hnorm_p : ‖(p : ℚ_[p])‖₊ = (p : ℝ≥0)⁻¹ := by
        apply NNReal.coe_injective; simp [coe_nnNorm, Padic.norm_p]
      have hnorm_m : ‖(m : ℚ_[p])‖₊ ≤ 1 := by
        exact_mod_cast PadicInt.norm_le_one (m : ℤ_[p])
      rw [hnorm_p]
      calc (p : ℝ≥0)⁻¹ * ‖(m : ℚ_[p])‖₊ ≤ (p : ℝ≥0)⁻¹ * 1 := mul_le_mul' le_rfl hnorm_m
        _ = (p : ℝ≥0)⁻¹ := mul_one _
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul]
    have hprod_le : valCycKn p (n + 1)
        (algebraMap ℚ_[p] (QpCycLayer p (n + 1)) (Nat.choose p r : ℚ_[p])) *
        (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p (n + 1) : ℝ) * (r : ℝ)) ≤
        (p : ℝ≥0) ^ (-1 + -(1 : ℝ) / (cycDeg p (n + 1) : ℝ) * (r : ℝ)) := by
      rw [NNReal.rpow_add hp_pos_nn.ne', NNReal.rpow_neg_one]
      exact mul_le_mul' hnorm_choose le_rfl
    refine lt_of_le_of_lt hprod_le (NNReal.rpow_lt_rpow_of_exponent_lt hp_gt1_nn ?_)
    have h1_le_dn : (1 : ℝ) ≤ (cycDeg p n : ℝ) := by exact_mod_cast cycDeg_pos p n
    have hinv_le : (1 : ℝ) / (cycDeg p n : ℝ) ≤ 1 := (div_le_one hdn_pos).mpr h1_le_dn
    have hinv_neg : (-1 : ℝ) ≤ -(1 : ℝ) / (cycDeg p n : ℝ) := by rw [neg_div]; linarith
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hterm_neg : -(1 : ℝ) / (cycDeg p (n + 1) : ℝ) * (r : ℝ) < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) hdn1_pos) hr_pos
    linarith
  -- Now evaluate `valCycKn p (n + 1) x'` using the unique dominant term of `x = ∑ c_i πn^i`!
  change valCycKn p (n + 1) x' = valCycKn p n x
  by_cases hx : x = 0
  · have hx' : x' = 0 := Subtype.ext (by change x.1 = 0; rw [hx]; rfl)
    rw [hx, hx', map_zero, map_zero]
  let d := cycDeg p n
  have hd_pos : 0 < d := cycDeg_pos p n
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  let wx : Fin d → ℝ≥0 := fun i => cycTermWeight p n (QpCycLayerCoord p n x i) i.val
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ wx hne
  have hvx_eq : valCycKn p n x = wx i₀ :=
    le_antisymm (Finset.sup_le fun i _ => hi₀_max i (Finset.mem_univ i))
      (Finset.le_sup (f := wx) (Finset.mem_univ i₀))
  have hcx_ne : QpCycLayerCoord p n x i₀ ≠ 0 := by
    intro h0
    have hall : ∀ i : Fin d, QpCycLayerCoord p n x i = 0 := by
      intro i
      have hle : wx i ≤ 0 := by simpa [wx, h0, cycTermWeight_zero] using hi₀_max i (Finset.mem_univ i)
      by_contra hci
      exact not_lt_of_ge hle (cycTermWeight_pos p hci)
    apply hx; apply Subtype.ext
    rw [QpCycLayer_eq_sum_coords p n x]
    exact Finset.sum_eq_zero fun i _ => by simp [hall i]
  have hwx_pos : 0 < wx i₀ := cycTermWeight_pos p hcx_ne
  have hi₀_strict : ∀ i : Fin d, i ≠ i₀ → wx i < wx i₀ := by
    intro i hne_i
    refine lt_of_le_of_ne (hi₀_max i (Finset.mem_univ i)) fun heq => ?_
    by_cases hci : QpCycLayerCoord p n x i = 0
    · simp only [wx, hci, cycTermWeight_zero] at heq; exact hwx_pos.ne heq
    · exact hne_i (cycTermWeight_eq_imp_index_eq p n hci hcx_ne heq)
  have hx'_sum : x' = ∑ i : Fin d,
      algebraMap ℚ_[p] (QpCycLayer p (n + 1)) (QpCycLayerCoord p n x i) * πn ^ i.val := by
    apply Subtype.ext
    change x.1 = (QpCycLayer p (n + 1)).val _
    rw [QpCycLayer_eq_sum_coords p n x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]; rfl
  have hterm_val : ∀ i : Fin d,
      valCycKn p (n + 1)
        (algebraMap ℚ_[p] (QpCycLayer p (n + 1)) (QpCycLayerCoord p n x i) * πn ^ i.val) = wx i := by
    intro i
    rw [map_mul, map_pow, hv_pin]
    have hc : valCycKn p (n + 1)
        (algebraMap ℚ_[p] (QpCycLayer p (n + 1)) (QpCycLayerCoord p n x i)) =
        ‖QpCycLayerCoord p n x i‖₊ := valCycKnFun_algebraMap p (n + 1) _
    rw [hc, ← NNReal.rpow_natCast, ← NNReal.rpow_mul]
    unfold wx cycTermWeight
    congr 2; ring
  rw [hvx_eq, hx'_sum, ← hterm_val i₀]
  refine valuation_sum_eq_of_strict_max (valCycKn p (n + 1)) Finset.univ
    (fun i => algebraMap ℚ_[p] (QpCycLayer p (n + 1)) (QpCycLayerCoord p n x i) * πn ^ i.val)
    (Finset.mem_univ i₀) ?_
  intro i _ hne_i
  rw [hterm_val i, hterm_val i₀]
  exact hi₀_strict i hne_i

theorem valCycKn_mono {m n : ℕ} (h : m ≤ n) (x : QpCycLayer p m) :
    valCycKn p n ⟨x.1, QpCycLayer_mono p h x.2⟩ = valCycKn p m x := by
  induction h with
  | refl => rfl
  | @step k hmk ih =>
    exact (valCycKn_mono_step p k ⟨x.1, QpCycLayer_mono p hmk x.2⟩).trans ih

/-- **The genuine mixed-characteristic cyclotomic perfectoid field `ℚ_p(ζ_{p^∞})` (at universe `0`):**
the directed union `⋃_{n ≥ 1} ℚ_p(ζ_{p^n})` inside `AlgebraicClosure ℚ_[p]`, packaged as a plain
`Subfield` (avoiding `IntermediateField` typeclass diamonds). -/
def QpCycSubfield : Subfield (AlgebraicClosure ℚ_[p]) where
  carrier := { z | ∃ n : ℕ, z ∈ QpCycLayer p n }
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, mul_mem (QpCycLayer_mono p (le_max_left m n) hm)
      (QpCycLayer_mono p (le_max_right m n) hn)⟩
  one_mem' := ⟨0, one_mem _⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, add_mem (QpCycLayer_mono p (le_max_left m n) hm)
      (QpCycLayer_mono p (le_max_right m n) hn)⟩
  zero_mem' := ⟨0, zero_mem _⟩
  neg_mem' := by rintro a ⟨m, hm⟩; exact ⟨m, neg_mem hm⟩
  inv_mem' := by rintro a ⟨m, hm⟩; exact ⟨m, inv_mem hm⟩

/-- Raw (universe-0) cyclotomic field `ℚ_p(ζ_{p^∞})`. -/
abbrev QpCycRaw := (QpCycSubfield p : Type)

theorem mem_QpCycSubfield_iff (x : AlgebraicClosure ℚ_[p]) :
    x ∈ QpCycSubfield p ↔ ∃ n : ℕ, x ∈ QpCycLayer p n :=
  Iff.rfl

theorem QpCycSubfield_eq_iSup : QpCycSubfield p = ⨆ n : ℕ, (QpCycLayer p n).toSubfield := by
  apply le_antisymm
  · rintro z ⟨n, hz⟩
    exact le_iSup (fun m => (QpCycLayer p m).toSubfield) n hz
  · exact iSup_le fun n z hz => ⟨n, hz⟩

/-- Canonical field embedding `ℚ_[p] →+* QpCycRaw p`. -/
def qpToQpCycRaw : ℚ_[p] →+* QpCycRaw p where
  toFun c := ⟨algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) c,
    (mem_QpCycSubfield_iff p _).mpr ⟨0, algebraMap_mem (QpCycLayer p 0) c⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

/-- Primitive `p^{n+1}`-th root of unity `ζ_{p^{n+1}}` viewed inside `QpCycRaw p`. -/
def cycZetaRaw (n : ℕ) : QpCycRaw p :=
  ⟨cycZeta p n, (mem_QpCycSubfield_iff p _).mpr ⟨n, cycZeta_mem_QpCycLayer p n⟩⟩

/-- Uniformizer `π_{n+1} = ζ_{p^{n+1}} - 1` viewed inside `QpCycRaw p`. -/
def cycPiRaw (n : ℕ) : QpCycRaw p :=
  ⟨cycPi p n, (mem_QpCycSubfield_iff p _).mpr ⟨n, cycPi_mem_QpCycLayer p n⟩⟩

theorem cycZetaRaw_succ_pow (n : ℕ) : (cycZetaRaw p (n + 1)) ^ p = cycZetaRaw p n :=
  Subtype.ext (cycZeta_succ_pow p n)

theorem cycPiRaw_eq_sub_one (n : ℕ) : cycPiRaw p n = cycZetaRaw p n - 1 := rfl

attribute [irreducible] QpCycSubfield

/-- Underlying function of the glued rank-1 valuation `valQpCycRaw p`. -/
def valQpCycRawFun (x : QpCycRaw p) : ℝ≥0 :=
  let n := Classical.choose ((mem_QpCycSubfield_iff p x.1).mp x.2)
  valCycKn p n ⟨x.1, Classical.choose_spec ((mem_QpCycSubfield_iff p x.1).mp x.2)⟩

theorem valQpCycRawFun_eq_valCycKn (x : QpCycRaw p) (n : ℕ) (hx : x.1 ∈ QpCycLayer p n) :
    valQpCycRawFun p x = valCycKn p n ⟨x.1, hx⟩ := by
  unfold valQpCycRawFun
  let m := Classical.choose ((mem_QpCycSubfield_iff p x.1).mp x.2)
  have hm : x.1 ∈ QpCycLayer p m := Classical.choose_spec ((mem_QpCycSubfield_iff p x.1).mp x.2)
  have h1 := valCycKn_mono p (le_max_left m n) ⟨x.1, hm⟩
  have h2 := valCycKn_mono p (le_max_right m n) ⟨x.1, hx⟩
  exact h1.symm.trans h2

/-- **Exact rank-1 `p`-adic valuation `valQpCycRaw p : Valuation (QpCycRaw p) ℝ≥0`** on `ℚ_p(ζ_{p^∞})`. -/
def valQpCycRaw : Valuation (QpCycRaw p) ℝ≥0 where
  toFun := valQpCycRawFun p
  map_zero' := by
    rw [valQpCycRawFun_eq_valCycKn p 0 0 (zero_mem _)]
    exact valCycKnFun_zero p 0
  map_one' := by
    rw [valQpCycRawFun_eq_valCycKn p 1 0 (one_mem _)]
    change valCycKnFun p 0 1 = 1
    simpa using valCycKnFun_algebraMap p 0 1
  map_mul' x y := by
    obtain ⟨m, hm⟩ := (mem_QpCycSubfield_iff p x.1).mp x.2
    obtain ⟨n, hn⟩ := (mem_QpCycSubfield_iff p y.1).mp y.2
    let N := max m n
    have hxN : x.1 ∈ QpCycLayer p N := QpCycLayer_mono p (le_max_left m n) hm
    have hyN : y.1 ∈ QpCycLayer p N := QpCycLayer_mono p (le_max_right m n) hn
    rw [valQpCycRawFun_eq_valCycKn p (x * y) N (mul_mem hxN hyN),
      valQpCycRawFun_eq_valCycKn p x N hxN, valQpCycRawFun_eq_valCycKn p y N hyN]
    exact valCycKnFun_mul p N ⟨x.1, hxN⟩ ⟨y.1, hyN⟩
  map_add_le_max' x y := by
    obtain ⟨m, hm⟩ := (mem_QpCycSubfield_iff p x.1).mp x.2
    obtain ⟨n, hn⟩ := (mem_QpCycSubfield_iff p y.1).mp y.2
    let N := max m n
    have hxN : x.1 ∈ QpCycLayer p N := QpCycLayer_mono p (le_max_left m n) hm
    have hyN : y.1 ∈ QpCycLayer p N := QpCycLayer_mono p (le_max_right m n) hn
    rw [valQpCycRawFun_eq_valCycKn p (x + y) N (add_mem hxN hyN),
      valQpCycRawFun_eq_valCycKn p x N hxN, valQpCycRawFun_eq_valCycKn p y N hyN]
    exact valCycKnFun_add_le p N ⟨x.1, hxN⟩ ⟨y.1, hyN⟩

theorem valQpCycRaw_eq_valCycKn (x : QpCycRaw p) (n : ℕ) (hx : x.1 ∈ QpCycLayer p n) :
    valQpCycRaw p x = valCycKn p n ⟨x.1, hx⟩ :=
  valQpCycRawFun_eq_valCycKn p x n hx

attribute [irreducible] valQpCycRaw

theorem valQpCycRaw_qpToQpCycRaw (c : ℚ_[p]) :
    valQpCycRaw p (qpToQpCycRaw p c) = ‖c‖₊ := by
  have hmem0 : (qpToQpCycRaw p c).1 ∈ QpCycLayer p 0 := algebraMap_mem (QpCycLayer p 0) c
  rw [valQpCycRaw_eq_valCycKn p _ 0 hmem0]
  have heq : (⟨(qpToQpCycRaw p c).1, hmem0⟩ : QpCycLayer p 0) =
      algebraMap ℚ_[p] (QpCycLayer p 0) c := Subtype.ext rfl
  rw [heq]
  exact valCycKnFun_algebraMap p 0 c

theorem valQpCycRaw_p : valQpCycRaw p (p : QpCycRaw p) = (p : ℝ≥0)⁻¹ := by
  have hEq : (p : QpCycRaw p) = qpToQpCycRaw p (p : ℚ_[p]) := by simp [qpToQpCycRaw]
  rw [hEq, valQpCycRaw_qpToQpCycRaw]
  apply NNReal.coe_injective
  simp [coe_nnNorm, Padic.norm_p]

theorem valQpCycRaw_p_pos : 0 < valQpCycRaw p (p : QpCycRaw p) := by
  rw [valQpCycRaw_p]
  exact inv_pos.mpr (by exact_mod_cast hp.out.pos)

theorem valQpCycRaw_p_lt_one : valQpCycRaw p (p : QpCycRaw p) < 1 := by
  rw [valQpCycRaw_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

/-- **Exact valuation of `ζ_{p^{n+1}} - 1` inside `ℚ_p(ζ_{p^∞})`:**
`valQpCycRaw p (ζ_{p^{n+1}} - 1) = p ^ (-1 / (p ^ n * (p - 1)))`. -/
theorem valQpCycRaw_cycPi (n : ℕ) :
    valQpCycRaw p (cycPiRaw p n) = (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p n : ℝ)) := by
  rw [valQpCycRaw_eq_valCycKn p (cycPiRaw p n) n (cycPi_mem_QpCycLayer p n)]
  exact valCycKn_cycPi p n

theorem valQpCycRaw_cycPi_pos (n : ℕ) : 0 < valQpCycRaw p (cycPiRaw p n) := by
  rw [valQpCycRaw_cycPi]
  exact NNReal.rpow_pos (by exact_mod_cast hp.out.pos)

theorem valQpCycRaw_cycPi_lt_one (n : ℕ) : valQpCycRaw p (cycPiRaw p n) < 1 := by
  rw [valQpCycRaw_cycPi]
  have hp1 : (1 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.one_lt
  have hd_pos : (0 : ℝ) < (cycDeg p n : ℝ) := by exact_mod_cast cycDeg_pos p n
  simpa using NNReal.rpow_lt_rpow_of_exponent_lt hp1
    (div_neg_of_neg_of_pos (by norm_num) hd_pos)

/-- Every integral element `x ∈ ValRing (valCycKn p n)` has ALL coordinates in `ℤ_[p]`. -/
theorem QpCycLayerCoord_norm_le_one_of_val_le_one (n : ℕ) (x : QpCycLayer p n)
    (hx : valCycKn p n x ≤ 1) (i : Fin (cycDeg p n)) :
    ‖QpCycLayerCoord p n x i‖ ≤ 1 := by
  by_cases hci : QpCycLayerCoord p n x i = 0
  · simp [hci]
  have hle : cycTermWeight p n (QpCycLayerCoord p n x i) i.val ≤ 1 :=
    le_trans (Finset.le_sup (f := fun j : Fin (cycDeg p n) =>
      cycTermWeight p n (QpCycLayerCoord p n x j) j.val) (Finset.mem_univ i)) hx
  have hle_R : (‖QpCycLayerCoord p n x i‖ : ℝ) *
      (p : ℝ) ^ (-(i.val : ℝ) / (cycDeg p n : ℝ)) ≤ 1 := by
    simpa [cycTermWeight, coe_nnNorm] using (NNReal.coe_le_coe.mpr hle)
  rw [Padic.norm_eq_zpow_neg_valuation hci] at hle_R ⊢
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  rw [← Real.rpow_intCast, ← Real.rpow_add hp_pos] at hle_R
  push_cast at hle_R
  have hexp_le : -((QpCycLayerCoord p n x i).valuation : ℝ) +
      -(i.val : ℝ) / (cycDeg p n : ℝ) ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have : (1 : ℝ) < (p : ℝ) ^ (-((QpCycLayerCoord p n x i).valuation : ℝ) +
        -(i.val : ℝ) / (cycDeg p n : ℝ)) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hp_gt1 hgt
    linarith
  have hd_pos : (0 : ℝ) < (cycDeg p n : ℝ) := by exact_mod_cast cycDeg_pos p n
  have hfrac_lt : (i.val : ℝ) / (cycDeg p n : ℝ) < 1 :=
    (div_lt_one hd_pos).mpr (by exact_mod_cast i.isLt)
  rw [neg_div] at hexp_le
  have hval_gt : (-1 : ℝ) < ((QpCycLayerCoord p n x i).valuation : ℝ) := by linarith
  have hval_geZ : (0 : ℤ) ≤ (QpCycLayerCoord p n x i).valuation := by
    have : (-1 : ℤ) < (QpCycLayerCoord p n x i).valuation := by exact_mod_cast hval_gt
    omega
  rw [← Real.rpow_intCast]
  have hneg : (-(QpCycLayerCoord p n x i).valuation : ℝ) ≤ 0 := by
    have : (0 : ℝ) ≤ ((QpCycLayerCoord p n x i).valuation : ℝ) := by exact_mod_cast hval_geZ
    linarith
  simpa using Real.rpow_le_rpow_of_exponent_le hp_gt1.le hneg

/-- Explicit residue-field isomorphism `ResField (valQpCycRaw p) ≃+* ZMod p`. -/
theorem resField_valQpCycRaw_equiv : Nonempty (ResField (valQpCycRaw p) ≃+* ZMod p) := by
  have hlift : ∀ x : ValRing (valQpCycRaw p), ∃ c : ℤ_[p],
      valQpCycRaw p ((x : QpCycRaw p) - qpToQpCycRaw p (c : ℚ_[p])) < 1 := by
    intro x
    obtain ⟨n, hn⟩ := (mem_QpCycSubfield_iff p x.1.1).mp x.1.2
    let xn : QpCycLayer p n := ⟨x.1.1, hn⟩
    have hxn_le : valCycKn p n xn ≤ 1 := by
      have hx_le : valQpCycRaw p x.1 ≤ 1 := x.2
      rwa [valQpCycRaw_eq_valCycKn p x.1 n hn] at hx_le
    let i0 : Fin (cycDeg p n) := ⟨0, cycDeg_pos p n⟩
    let c0 : ℚ_[p] := QpCycLayerCoord p n xn i0
    have hc0_le : ‖c0‖ ≤ 1 := QpCycLayerCoord_norm_le_one_of_val_le_one p n xn hxn_le i0
    let cZ : ℤ_[p] := ⟨c0, hc0_le⟩
    refine ⟨cZ, ?_⟩
    let y : QpCycLayer p n := xn - algebraMap ℚ_[p] (QpCycLayer p n) c0
    have hy_mem : ((x : QpCycRaw p) - qpToQpCycRaw p (cZ : ℚ_[p])).1 ∈ QpCycLayer p n :=
      sub_mem hn (algebraMap_mem (QpCycLayer p n) c0)
    rw [valQpCycRaw_eq_valCycKn p _ n hy_mem]
    have hy_eq : (⟨((x : QpCycRaw p) - qpToQpCycRaw p (cZ : ℚ_[p])).1, hy_mem⟩ :
        QpCycLayer p n) = y := Subtype.ext rfl
    rw [hy_eq]
    change valCycKnFun p n y < 1
    unfold valCycKnFun
    rw [Finset.sup_lt_iff (by positivity : (0 : ℝ≥0) < 1)]
    intro i _
    have hc_alg : QpCycLayerCoord p n (algebraMap ℚ_[p] (QpCycLayer p n) c0) i =
        if i = i0 then c0 else 0 :=
      QpCycLayerCoord_unique p n _ (fun j => if j = i0 then c0 else 0) (by
        rw [Finset.sum_eq_single i0]
        · simp [i0]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ i0) h) i
    have hcy : QpCycLayerCoord p n y i = QpCycLayerCoord p n xn i - (if i = i0 then c0 else 0) := by
      simp only [y, QpCycLayerCoord, map_sub, Finsupp.sub_apply]
      rw [← hc_alg]; rfl
    rw [hcy]
    by_cases hi : i = i0
    · subst hi; simp [c0, cycTermWeight_zero]
    · simp only [hi, ↓reduceIte, sub_zero]
      have hci_le : ‖QpCycLayerCoord p n xn i‖₊ ≤ 1 := by
        exact_mod_cast QpCycLayerCoord_norm_le_one_of_val_le_one p n xn hxn_le i
      have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))
      have hd_pos : (0 : ℝ) < (cycDeg p n : ℝ) := by exact_mod_cast cycDeg_pos p n
      have hrpow_lt : (p : ℝ≥0) ^ (-(i.val : ℝ) / (cycDeg p n : ℝ)) < 1 := by
        have hlt := NNReal.rpow_lt_rpow_of_exponent_lt
          (by exact_mod_cast hp.out.one_lt : (1 : ℝ≥0) < p)
          (div_neg_of_neg_of_pos (neg_neg_of_pos (show (0 : ℝ) < (i.val : ℝ) by exact_mod_cast hi_pos)) hd_pos)
        simpa using hlt
      unfold cycTermWeight
      exact lt_of_le_of_lt (mul_le_mul' hci_le le_rfl) (by simpa using hrpow_lt)
  let ιZ : ℤ_[p] →+* ValRing (valQpCycRaw p) :=
    { toFun := fun c => ⟨qpToQpCycRaw p (c : ℚ_[p]), by
        change valQpCycRaw p (qpToQpCycRaw p (c : ℚ_[p])) ≤ 1
        rw [valQpCycRaw_qpToQpCycRaw]
        exact_mod_cast PadicInt.norm_le_one c⟩
      map_one' := Subtype.ext (map_one (qpToQpCycRaw p))
      map_mul' := fun _ _ => Subtype.ext (by simp [map_mul])
      map_zero' := Subtype.ext (map_zero (qpToQpCycRaw p))
      map_add' := fun _ _ => Subtype.ext (by simp [map_add]) }
  let φ : ℤ_[p] →+* ResField (valQpCycRaw p) := (resMap (valQpCycRaw p)).comp ιZ
  have hφ_surj : Function.Surjective φ := by
    intro r
    obtain ⟨x, rfl⟩ := resMap_surjective (valQpCycRaw p) r
    obtain ⟨c, hc⟩ := hlift x
    refine ⟨c, ?_⟩
    symm
    rw [← sub_eq_zero]
    change resMap (valQpCycRaw p) x - resMap (valQpCycRaw p) (ιZ c) = 0
    rw [← map_sub, resMap_eq_zero_iff]
    exact hc
  have hφ_ker : RingHom.ker φ = RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    ext c
    simp only [RingHom.mem_ker, φ, RingHom.comp_apply, resMap_eq_zero_iff,
      Ideal.mem_span_singleton]
    change valQpCycRaw p (qpToQpCycRaw p (c : ℚ_[p])) < 1 ↔ _
    rw [valQpCycRaw_qpToQpCycRaw]
    constructor
    · intro hlt
      have hlt' : ‖c‖ < 1 := by exact_mod_cast hlt
      have hmem_max : c ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        have h1 : ‖c‖ = 1 := PadicInt.isUnit_iff.mp hu
        linarith
      rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem_max
    · rintro ⟨d, rfl⟩
      have hnorm : ‖((p : ℤ_[p]) * d : ℚ_[p])‖ < 1 := by
        simp only [PadicInt.coe_natCast, norm_mul, Padic.norm_p]
        calc (p : ℝ)⁻¹ * ‖(d : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one d) (by positivity)
          _ = (p : ℝ)⁻¹ := mul_one _
          _ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
      exact_mod_cast hnorm
  have htoZMod_surj : Function.Surjective (PadicInt.toZMod (p := p)) := by
    intro a
    refine ⟨(a.val : ℤ_[p]), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  let e1 : (ℤ_[p] ⧸ RingHom.ker φ) ≃+* ResField (valQpCycRaw p) :=
    RingHom.quotientKerEquivOfSurjective hφ_surj
  let e2 : (ℤ_[p] ⧸ RingHom.ker (PadicInt.toZMod (p := p))) ≃+* ZMod p :=
    RingHom.quotientKerEquivOfSurjective htoZMod_surj
  exact ⟨e1.symm.trans ((Ideal.quotEquivOfEq hφ_ker).trans e2)⟩

end MixedCharQpCyc

/-! ## Part 3: Unconditional Henselianity of `ValRing (valQpCycRaw p)` & `ULift` Wrappers -/

section CyclotomicHenselian

variable (p : ℕ) [hp : Fact p.Prime]

/-- The layer-`n` valuation ring `𝒪_{ℚ_p(ζ_{p^{n+1}})}`, packaged directly as a subring of
`ValRing (valQpCycRaw p)` so typeclass search stays completely free of `IntermediateField` diamonds. -/
def CycLayerRing (n : ℕ) : Subring (ValRing (valQpCycRaw p)) where
  carrier := { x | x.1.1 ∈ QpCycLayer p n }
  mul_mem' ha hb := mul_mem (s := QpCycLayer p n) ha hb
  one_mem' := one_mem (QpCycLayer p n)
  add_mem' ha hb := add_mem (s := QpCycLayer p n) ha hb
  zero_mem' := zero_mem (QpCycLayer p n)
  neg_mem' ha := neg_mem (s := QpCycLayer p n) ha

/-- Uniformizer `π_{n+1} = ζ_{p^{n+1}} - 1` viewed inside `CycLayerRing p n`. -/
def cycPiLayerRing (n : ℕ) : CycLayerRing p n :=
  ⟨⟨cycPiRaw p n, (valQpCycRaw_cycPi_lt_one p n).le⟩, cycPi_mem_QpCycLayer p n⟩

theorem cycLayerRing_mono {m n : ℕ} (h : m ≤ n) : CycLayerRing p m ≤ CycLayerRing p n :=
  fun _ hx => QpCycLayer_mono p h hx

/-- Every element of `ValRing (valQpCycRaw p)` belongs to `CycLayerRing p n` for some `n`. -/
theorem exists_mem_cycLayerRing (x : ValRing (valQpCycRaw p)) :
    ∃ n : ℕ, x ∈ CycLayerRing p n :=
  (mem_QpCycSubfield_iff p x.1.1).mp x.1.2

/-- Every finite family in `ValRing (valQpCycRaw p)` lies in a single `CycLayerRing p n`. -/
theorem exists_common_cycLayerRing {ι : Type*} (s : Finset ι) (u : ι → ValRing (valQpCycRaw p)) :
    ∃ n : ℕ, ∀ i ∈ s, u i ∈ CycLayerRing p n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    obtain ⟨m₁, hm₁⟩ := ih
    obtain ⟨m₂, hm₂⟩ := exists_mem_cycLayerRing p (u a)
    refine ⟨max m₁ m₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact cycLayerRing_mono p (le_max_right m₁ m₂) hm₂
    · exact cycLayerRing_mono p (le_max_left m₁ m₂) (hm₁ i his)

/-- Divisibility characterization in `CycLayerRing p n`:
`π_{n+1}^k ∣ x` iff `valQpCycRaw p x ≤ p ^ (-k / d_n)`. -/
theorem cycPiLayerRing_pow_dvd_iff (n k : ℕ) (x : CycLayerRing p n) :
    (cycPiLayerRing p n) ^ k ∣ x ↔
      valQpCycRaw p x.1.1 ≤ (p : ℝ≥0) ^ (-(k : ℝ) / (cycDeg p n : ℝ)) := by
  have hpi_val : valQpCycRaw p ((cycPiLayerRing p n : CycLayerRing p n).1.1) =
      (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p n : ℝ)) := valQpCycRaw_cycPi p n
  have hpow_val : valQpCycRaw p (((cycPiLayerRing p n) ^ k : CycLayerRing p n).1.1) =
      (p : ℝ≥0) ^ (-(k : ℝ) / (cycDeg p n : ℝ)) := by
    have h1 : (((cycPiLayerRing p n) ^ k : CycLayerRing p n).1.1) = (cycPiRaw p n) ^ k := rfl
    rw [h1, map_pow, valQpCycRaw_cycPi, ← NNReal.rpow_natCast, ← NNReal.rpow_mul]
    congr 1; ring
  constructor
  · rintro ⟨y, hy⟩
    have hv := congrArg (fun z : CycLayerRing p n => valQpCycRaw p z.1.1) hy
    change valQpCycRaw p x.1.1 =
      valQpCycRaw p ((((cycPiLayerRing p n) ^ k : CycLayerRing p n).1.1) * y.1.1) at hv
    rw [hv, map_mul, hpow_val]
    calc (p : ℝ≥0) ^ (-(k : ℝ) / (cycDeg p n : ℝ)) * valQpCycRaw p y.1.1
        ≤ (p : ℝ≥0) ^ (-(k : ℝ) / (cycDeg p n : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left y.1.2 zero_le
      _ = (p : ℝ≥0) ^ (-(k : ℝ) / (cycDeg p n : ℝ)) := mul_one _
  · intro hle
    have hpow_pos : (0 : ℝ≥0) < (p : ℝ≥0) ^ (-(k : ℝ) / (cycDeg p n : ℝ)) :=
      NNReal.rpow_pos (by exact_mod_cast hp.out.pos)
    have hpi_ne : (cycPiRaw p n) ^ k ≠ 0 := by
      intro h0
      have hv0 : valQpCycRaw p ((cycPiRaw p n) ^ k) = 0 := by rw [h0, map_zero]
      have hv_eq : valQpCycRaw p ((cycPiRaw p n) ^ k) = (p : ℝ≥0) ^ (-(k : ℝ) / (cycDeg p n : ℝ)) := hpow_val
      rw [hv_eq] at hv0
      exact hpow_pos.ne' hv0
    let yRaw : QpCycRaw p := ((cycPiRaw p n) ^ k)⁻¹ * x.1.1
    have hy_val : valQpCycRaw p yRaw ≤ 1 := by
      simp only [yRaw, map_mul, map_inv₀]
      have hv_eq : valQpCycRaw p ((cycPiRaw p n) ^ k) = (p : ℝ≥0) ^ (-(k : ℝ) / (cycDeg p n : ℝ)) := hpow_val
      rw [hv_eq]
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpow_pos.le)
      rwa [inv_mul_cancel₀ hpow_pos.ne'] at hmul
    have hy_mem : yRaw.1 ∈ QpCycLayer p n :=
      mul_mem (inv_mem (pow_mem (cycPi_mem_QpCycLayer p n) k)) x.2
    refine ⟨⟨⟨yRaw, hy_val⟩, hy_mem⟩, Subtype.ext (Subtype.ext ?_)⟩
    change x.1.1 = (cycPiRaw p n) ^ k * (((cycPiRaw p n) ^ k)⁻¹ * x.1.1)
    rw [← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul]

/-- Membership in the `π_{n+1}`-ideal characterizes strict valuation `< 1` in `CycLayerRing p n`. -/
theorem cycLayerRing_mem_span_pi_iff (n : ℕ) (x : CycLayerRing p n) :
    x ∈ Ideal.span ({cycPiLayerRing p n} : Set (CycLayerRing p n)) ↔
      x.1 ∈ IsLocalRing.maximalIdeal (ValRing (valQpCycRaw p)) := by
  rw [Ideal.mem_span_singleton, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_valRing_iff]
  have h1 : cycPiLayerRing p n ∣ x ↔ valQpCycRaw p x.1.1 ≤ (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p n : ℝ)) := by
    simpa [pow_one] using cycPiLayerRing_pow_dvd_iff p n 1 x
  rw [h1]
  have hlt1 : (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p n : ℝ)) < 1 := by
    rw [← valQpCycRaw_cycPi]; exact valQpCycRaw_cycPi_lt_one p n
  constructor
  · intro hle heq
    rw [heq] at hle
    exact not_lt_of_ge hle hlt1
  · intro hne
    have hlt : valQpCycRaw p x.1.1 < 1 := lt_of_le_of_ne x.1.2 hne
    let xn : QpCycLayer p n := ⟨x.1.1.1, x.2⟩
    rw [valQpCycRaw_eq_valCycKn p x.1.1 n x.2] at hlt ⊢
    change valCycKnFun p n xn ≤ _
    unfold valCycKnFun
    refine Finset.sup_le fun i _ => ?_
    have hci_le : ‖QpCycLayerCoord p n xn i‖ ≤ 1 :=
      QpCycLayerCoord_norm_le_one_of_val_le_one p n xn hlt.le i
    by_cases hi0 : i.val = 0
    · have hci_lt : ‖QpCycLayerCoord p n xn i‖₊ < 1 := by
        have hsup := Finset.le_sup (f := fun j : Fin (cycDeg p n) =>
          cycTermWeight p n (QpCycLayerCoord p n xn j) j.val) (Finset.mem_univ i)
        have hlt_w : cycTermWeight p n (QpCycLayerCoord p n xn i) i.val < 1 := lt_of_le_of_lt hsup hlt
        simpa [cycTermWeight, hi0] using hlt_w
      have hci_le_inv : ‖QpCycLayerCoord p n xn i‖₊ ≤ (p : ℝ≥0)⁻¹ := by
        let cZ : ℤ_[p] := ⟨QpCycLayerCoord p n xn i, hci_le⟩
        have hcZ_mem : cZ ∈ Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p]) := by
          rw [← PadicInt.maximalIdeal_eq_span_p, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          have h1u : ‖cZ‖ = 1 := PadicInt.isUnit_iff.mp hu
          have hlt_r : ‖cZ‖ < 1 := by exact_mod_cast hci_lt
          linarith
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hcZ_mem
        have hnorm : ‖(cZ : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
          rw [hu]; simp only [PadicInt.coe_mul, PadicInt.coe_natCast, norm_mul, Padic.norm_p]
          calc (p : ℝ)⁻¹ * ‖(u : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left (PadicInt.norm_le_one u) (by positivity)
            _ = (p : ℝ)⁻¹ := mul_one _
        exact_mod_cast hnorm
      simp only [cycTermWeight, hi0, Nat.cast_zero, neg_zero, zero_div, NNReal.rpow_zero, mul_one]
      have hinv_le : (p : ℝ≥0)⁻¹ ≤ (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p n : ℝ)) := by
        rw [← NNReal.rpow_neg_one]
        have hp1 : (1 : ℝ≥0) ≤ (p : ℝ≥0) := by exact_mod_cast hp.out.one_le
        refine NNReal.rpow_le_rpow_of_exponent_le hp1 ?_
        have hd_pos : (0 : ℝ) < (cycDeg p n : ℝ) := by exact_mod_cast cycDeg_pos p n
        have h1_le : (1 : ℝ) ≤ (cycDeg p n : ℝ) := by exact_mod_cast cycDeg_pos p n
        have hdiv : (1 : ℝ) / (cycDeg p n : ℝ) ≤ 1 := (div_le_one hd_pos).mpr h1_le
        rw [neg_div]; linarith
      exact le_trans hci_le_inv hinv_le
    · unfold cycTermWeight
      have hci_nn : ‖QpCycLayerCoord p n xn i‖₊ ≤ 1 := by exact_mod_cast hci_le
      have hi1 : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi0
      have hd_pos : (0 : ℝ) < (cycDeg p n : ℝ) := by exact_mod_cast cycDeg_pos p n
      have hp1 : (1 : ℝ≥0) ≤ (p : ℝ≥0) := by exact_mod_cast hp.out.one_le
      have hpow_le : (p : ℝ≥0) ^ (-(i.val : ℝ) / (cycDeg p n : ℝ)) ≤
          (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p n : ℝ)) :=
        NNReal.rpow_le_rpow_of_exponent_le hp1 (div_le_div_of_nonneg_right (by linarith) hd_pos.le)
      calc ‖QpCycLayerCoord p n xn i‖₊ * (p : ℝ≥0) ^ (-(i.val : ℝ) / (cycDeg p n : ℝ))
          ≤ 1 * (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p n : ℝ)) := mul_le_mul' hci_nn hpow_le
        _ = (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p n : ℝ)) := one_mul _

/-- **Unconditional `π_{n+1}`-adic completeness of `CycLayerRing p n`** via coordinatewise
`CompleteSpace ℤ_[p]`. -/
theorem cycLayerRing_isAdicComplete (n : ℕ) :
    IsAdicComplete (Ideal.span ({cycPiLayerRing p n} : Set (CycLayerRing p n))) (CycLayerRing p n) := by
  let I : Ideal (CycLayerRing p n) := Ideal.span ({cycPiLayerRing p n} : Set (CycLayerRing p n))
  have hmem_pow : ∀ (k : ℕ) (x : CycLayerRing p n),
      x ∈ I ^ k • (⊤ : Submodule (CycLayerRing p n) (CycLayerRing p n)) ↔
        valQpCycRaw p x.1.1 ≤ (p : ℝ≥0) ^ (-(k : ℝ) / (cycDeg p n : ℝ)) := by
    intro k x
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact cycPiLayerRing_pow_dvd_iff p n k x
  have hp_pos_R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp_gt1_R : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp_pos_nn : (0 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.pos
  have hp_gt1_nn : (1 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.one_lt
  have hd_pos_R : (0 : ℝ) < (cycDeg p n : ℝ) := by exact_mod_cast cycDeg_pos p n
  -- Archimedean bound: for any `δ > 0`, there exists `N` with `p ^ (-N / d_n) < δ`.
  have hexists_pow_lt : ∀ δ : ℝ, 0 < δ →
      ∃ N : ℕ, (p : ℝ) ^ (-(N : ℝ) / (cycDeg p n : ℝ)) < δ := by
    intro δ hδ
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1_R
    obtain ⟨N, hN⟩ := exists_nat_gt (-(Real.log δ) * (cycDeg p n : ℝ) / Real.log (p : ℝ))
    refine ⟨N, ?_⟩
    rw [Real.rpow_def_of_pos hp_pos_R]
    have hexp : Real.log (p : ℝ) * (-(N : ℝ) / (cycDeg p n : ℝ)) < Real.log δ := by
      have h1 : -(Real.log δ) * (cycDeg p n : ℝ) < (N : ℝ) * Real.log (p : ℝ) :=
        (div_lt_iff₀ hlog_pos).mp hN
      have h2 : -(N : ℝ) * Real.log (p : ℝ) < Real.log δ * (cycDeg p n : ℝ) := by linarith
      have h3 : -(N : ℝ) * Real.log (p : ℝ) / (cycDeg p n : ℝ) < Real.log δ :=
        (div_lt_iff₀ hd_pos_R).mpr h2
      have h4 : Real.log (p : ℝ) * (-(N : ℝ) / (cycDeg p n : ℝ)) =
          -(N : ℝ) * Real.log (p : ℝ) / (cycDeg p n : ℝ) := by ring
      rwa [h4]
    calc Real.exp (Real.log (p : ℝ) * (-(N : ℝ) / (cycDeg p n : ℝ)))
        < Real.exp (Real.log δ) := Real.exp_lt_exp.mpr hexp
      _ = δ := Real.exp_log hδ
  have : IsHausdorff I (CycLayerRing p n) := IsHausdorff.mk fun x hx => by
    apply Subtype.ext; apply Subtype.ext
    by_contra hx0
    have hv_pos : 0 < valQpCycRaw p x.1.1 :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff (valQpCycRaw p)).mpr hx0)
    obtain ⟨N, hN⟩ := hexists_pow_lt (valQpCycRaw p x.1.1 : ℝ) (by exact_mod_cast hv_pos)
    have hle := (hmem_pow N x).mp (by simpa using SModEq.sub_mem.mp (hx N))
    have hle_R : (valQpCycRaw p x.1.1 : ℝ) ≤ (p : ℝ) ^ (-(N : ℝ) / (cycDeg p n : ℝ)) := by
      exact_mod_cast hle
    linarith
  have : IsPrecomplete I (CycLayerRing p n) := IsPrecomplete.mk fun f hf => by
    let d := cycDeg p n
    -- Extract coordinate sequences `a i : ℕ → ℤ_[p]` for each `i : Fin d`.
    let a : Fin d → ℕ → ℤ_[p] := fun i m =>
      ⟨QpCycLayerCoord p n ⟨(f m).1.1.1, (f m).2⟩ i,
        QpCycLayerCoord_norm_le_one_of_val_le_one p n ⟨(f m).1.1.1, (f m).2⟩ (by
          have hle : valQpCycRaw p (f m).1.1 ≤ 1 := (f m).1.2
          rwa [valQpCycRaw_eq_valCycKn p (f m).1.1 n (f m).2] at hle) i⟩
    have ha_cauchy : ∀ i : Fin d, CauchySeq (a i) := by
      intro i
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hfactor_pos : (0 : ℝ) < (p : ℝ) ^ (-(i.val : ℝ) / (d : ℝ)) :=
        Real.rpow_pos_of_pos hp_pos_R _
      obtain ⟨N, hN⟩ := hexists_pow_lt (ε * (p : ℝ) ^ (-(i.val : ℝ) / (d : ℝ)))
        (mul_pos hε hfactor_pos)
      refine ⟨N, fun m₁ hm₁ m₂ hm₂ => ?_⟩
      have hdist_le : ∀ m₁' m₂' : ℕ, N ≤ m₁' → m₁' ≤ m₂' → dist (a i m₁') (a i m₂') < ε := by
        intro m₁' m₂' hNm hle12
        have hsub_val : valQpCycRaw p (f m₁' - f m₂').1.1 ≤
            (p : ℝ≥0) ^ (-(m₁' : ℝ) / (d : ℝ)) :=
          (hmem_pow m₁' (f m₁' - f m₂')).mp (SModEq.sub_mem.mp (hf hle12))
        rw [valQpCycRaw_eq_valCycKn p _ n (f m₁' - f m₂').2] at hsub_val
        have hcoord_sub : QpCycLayerCoord p n ⟨(f m₁' - f m₂').1.1.1, (f m₁' - f m₂').2⟩ i =
            ((a i m₁' - a i m₂' : ℤ_[p]) : ℚ_[p]) := by
          have hsub_layer : (⟨(f m₁' - f m₂').1.1.1, (f m₁' - f m₂').2⟩ : QpCycLayer p n) =
              ⟨(f m₁').1.1.1, (f m₁').2⟩ - ⟨(f m₂').1.1.1, (f m₂').2⟩ := Subtype.ext rfl
          rw [hsub_layer, PadicInt.coe_sub]
          simp [QpCycLayerCoord, a, map_sub]
        have hwt_le : cycTermWeight p n ((a i m₁' - a i m₂' : ℤ_[p]) : ℚ_[p]) i.val ≤
            (p : ℝ≥0) ^ (-(m₁' : ℝ) / (d : ℝ)) := by
          rw [← hcoord_sub]
          exact le_trans (Finset.le_sup (f := fun j : Fin d =>
            cycTermWeight p n (QpCycLayerCoord p n ⟨(f m₁' - f m₂').1.1.1, (f m₁' - f m₂').2⟩ j) j.val)
            (Finset.mem_univ i)) hsub_val
        have hwt_R : ‖a i m₁' - a i m₂'‖ * (p : ℝ) ^ (-(i.val : ℝ) / (d : ℝ)) ≤
            (p : ℝ) ^ (-(m₁' : ℝ) / (d : ℝ)) := by
          have h1 := NNReal.coe_le_coe.mpr hwt_le
          dsimp only [cycTermWeight] at h1
          rw [NNReal.coe_mul, coe_nnNorm, NNReal.coe_rpow, NNReal.coe_rpow, NNReal.coe_natCast] at h1
          exact h1
        have hm_pow_le : (p : ℝ) ^ (-(m₁' : ℝ) / (d : ℝ)) ≤ (p : ℝ) ^ (-(N : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hp_gt1_R.le
            (div_le_div_of_nonneg_right (by exact_mod_cast neg_le_neg (Nat.cast_le.mpr hNm)) hd_pos_R.le)
        have hstrict : ‖a i m₁' - a i m₂'‖ * (p : ℝ) ^ (-(i.val : ℝ) / (d : ℝ)) <
            ε * (p : ℝ) ^ (-(i.val : ℝ) / (d : ℝ)) :=
          lt_of_le_of_lt (le_trans hwt_R hm_pow_le) hN
        rw [dist_eq_norm]
        exact lt_of_mul_lt_mul_right hstrict hfactor_pos.le
      rcases le_total m₁ m₂ with h12 | h21
      · exact hdist_le m₁ m₂ hm₁ h12
      · rw [dist_comm]; exact hdist_le m₂ m₁ hm₂ h21
    have hlim_ex : ∀ i : Fin d, ∃ c : ℤ_[p], Filter.Tendsto (a i) Filter.atTop (nhds c) :=
      fun i => cauchySeq_tendsto_of_complete (ha_cauchy i)
    choose cStar hcStar using hlim_ex
    let L_layer : QpCycLayer p n :=
      ∑ i : Fin d, (cStar i : ℚ_[p]) • ((QpCycLayerPowerBasis p n).gen ^ i.val)
    have hL_coords : ∀ i : Fin d, QpCycLayerCoord p n L_layer i = (cStar i : ℚ_[p]) := by
      apply QpCycLayerCoord_unique p n L_layer (fun i => (cStar i : ℚ_[p]))
      change (QpCycLayer p n).val L_layer = _
      simp only [L_layer, map_sum, Algebra.smul_def, map_mul, map_pow]
      rfl
    have hL_val : valCycKn p n L_layer ≤ 1 := by
      change valCycKnFun p n L_layer ≤ 1
      unfold valCycKnFun
      refine Finset.sup_le fun i _ => ?_
      rw [hL_coords i]
      unfold cycTermWeight
      have hc_le : ‖(cStar i : ℚ_[p])‖₊ ≤ 1 := by exact_mod_cast PadicInt.norm_le_one (cStar i)
      have hpow_le : (p : ℝ≥0) ^ (-(i.val : ℝ) / (d : ℝ)) ≤ 1 := by
        have hle0 : -(i.val : ℝ) / (d : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hd_pos_R.le
        simpa using NNReal.rpow_le_rpow_of_exponent_le hp_gt1_nn.le hle0
      calc ‖(cStar i : ℚ_[p])‖₊ * (p : ℝ≥0) ^ (-(i.val : ℝ) / (d : ℝ))
          ≤ 1 * 1 := mul_le_mul' hc_le hpow_le
        _ = 1 := mul_one 1
    let LRaw : QpCycRaw p := ⟨L_layer.1, (mem_QpCycSubfield_iff p L_layer.1).mpr ⟨n, L_layer.2⟩⟩
    let L : CycLayerRing p n := ⟨⟨LRaw, by
      change valQpCycRaw p LRaw ≤ 1
      rw [valQpCycRaw_eq_valCycKn p LRaw n L_layer.2]
      exact hL_val⟩, L_layer.2⟩
    refine ⟨L, fun k => SModEq.sub_mem.mpr ((hmem_pow k (f k - L)).mpr ?_)⟩
    let ε : ℝ := (p : ℝ) ^ (-(k : ℝ) / (d : ℝ))
    have hε : 0 < ε := Real.rpow_pos_of_pos hp_pos_R _
    have hN_i : ∀ i : Fin d, ∃ N : ℕ, ∀ m ≥ N, dist (a i m) (cStar i) < ε :=
      fun i => (Metric.tendsto_atTop.mp (hcStar i)) ε hε
    choose Ni hNi using hN_i
    let M : ℕ := max k (Finset.univ.sup Ni)
    have hkM : k ≤ M := le_max_left _ _
    have hfkM : valQpCycRaw p (f k - f M).1.1 ≤ (p : ℝ≥0) ^ (-(k : ℝ) / (d : ℝ)) :=
      (hmem_pow k (f k - f M)).mp (SModEq.sub_mem.mp (hf hkM))
    have hfML : valQpCycRaw p (f M - L).1.1 ≤ (p : ℝ≥0) ^ (-(k : ℝ) / (d : ℝ)) := by
      rw [valQpCycRaw_eq_valCycKn p _ n (f M - L).2]
      change valCycKnFun p n _ ≤ _
      unfold valCycKnFun
      refine Finset.sup_le fun i _ => ?_
      have hcoord_eq : QpCycLayerCoord p n ⟨(f M - L).1.1.1, (f M - L).2⟩ i =
          ((a i M - cStar i : ℤ_[p]) : ℚ_[p]) := by
        have hsub_layer : (⟨(f M - L).1.1.1, (f M - L).2⟩ : QpCycLayer p n) =
            ⟨(f M).1.1.1, (f M).2⟩ - L_layer := Subtype.ext rfl
        rw [hsub_layer]
        simp only [QpCycLayerCoord, map_sub, Finsupp.sub_apply]
        change QpCycLayerCoord p n ⟨(f M).1.1.1, (f M).2⟩ i - QpCycLayerCoord p n L_layer i = _
        rw [hL_coords i]; rfl
      rw [hcoord_eq]
      unfold cycTermWeight
      have hNi_le : Ni i ≤ M :=
        le_trans (Finset.le_sup (f := Ni) (Finset.mem_univ i)) (le_max_right k _)
      have hdist_lt : ‖a i M - cStar i‖ < ε := by
        simpa [dist_eq_norm] using hNi i M hNi_le
      have hnn_le : ‖((a i M - cStar i : ℤ_[p]) : ℚ_[p])‖₊ ≤ (p : ℝ≥0) ^ (-(k : ℝ) / (d : ℝ)) := by
        have : ‖((a i M - cStar i : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℝ) / (d : ℝ)) := hdist_lt.le
        exact_mod_cast this
      have hpow_le : (p : ℝ≥0) ^ (-(i.val : ℝ) / (d : ℝ)) ≤ 1 := by
        have hle0 : -(i.val : ℝ) / (d : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hd_pos_R.le
        simpa using NNReal.rpow_le_rpow_of_exponent_le hp_gt1_nn.le hle0
      calc ‖((a i M - cStar i : ℤ_[p]) : ℚ_[p])‖₊ * (p : ℝ≥0) ^ (-(i.val : ℝ) / (d : ℝ))
          ≤ (p : ℝ≥0) ^ (-(k : ℝ) / (d : ℝ)) * 1 := mul_le_mul' hnn_le hpow_le
        _ = (p : ℝ≥0) ^ (-(k : ℝ) / (d : ℝ)) := mul_one _
    have hsplit : (f k - L).1.1 = (f k - f M).1.1 + (f M - L).1.1 := by
      change (f k).1.1 - L.1.1 = ((f k).1.1 - (f M).1.1) + ((f M).1.1 - L.1.1)
      ring
    rw [hsplit]
    exact le_trans ((valQpCycRaw p).map_add_le_max' _ _) (max_le hfkM hfML)
  exact IsAdicComplete.mk

/-- **Unconditional Henselianity of `ValRing (valQpCycRaw p)`** via `π_{n+1}`-adic completeness
of every finite cyclotomic layer `𝒪_{ℚ_p(ζ_{p^{n+1}})}` and directed union. -/
instance henselian_valQpCycRaw : HenselianLocalRing (ValRing (valQpCycRaw p)) := by
  refine HenselianLocalRing.mk fun P hP_monic a₀ ha₀_eval ha₀_deriv => ?_
  let ι := Option (Fin (P.natDegree + 1))
  let u : ι → ValRing (valQpCycRaw p) := fun o =>
    match o with
    | none => a₀
    | some i => P.coeff i.val
  obtain ⟨n, hn⟩ := exists_common_cycLayerRing p Finset.univ u
  let I : Ideal (CycLayerRing p n) := Ideal.span ({cycPiLayerRing p n} : Set (CycLayerRing p n))
  have : IsAdicComplete I (CycLayerRing p n) := cycLayerRing_isAdicComplete p n
  have : HenselianRing (CycLayerRing p n) I := IsAdicComplete.henselianRing _ I
  let incl : CycLayerRing p n →+* ValRing (valQpCycRaw p) := (CycLayerRing p n).subtype
  have hincl_inj : Function.Injective incl := Subtype.val_injective
  let b₀ : CycLayerRing p n := ⟨a₀, hn none (Finset.mem_univ none)⟩
  let c : Fin (P.natDegree + 1) → CycLayerRing p n :=
    fun i => ⟨P.coeff i.val, hn (some i) (Finset.mem_univ (some i))⟩
  let P₀ : Polynomial (CycLayerRing p n) :=
    ∑ i : Fin (P.natDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i.val
  have hP₀_map : P₀.map incl = P := by
    rw [Polynomial.map_sum]
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, incl, c]
  have hP₀_monic : P₀.Monic := by
    have hdeg_le : P₀.natDegree ≤ P.natDegree := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (c i) i.val) (Nat.lt_succ_iff.mp i.isLt)
    have hdeg_ge : P.natDegree ≤ P₀.natDegree := by
      rw [← hP₀_map]
      exact Polynomial.natDegree_map_le
    have hdeg : P₀.natDegree = P.natDegree := le_antisymm hdeg_le hdeg_ge
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply hincl_inj
    rw [map_one]
    have hlc : (P₀.map incl).coeff P.natDegree = P.leadingCoeff := by rw [hP₀_map]; rfl
    rw [Polynomial.coeff_map] at hlc
    rw [hlc, hP_monic.leadingCoeff]
  have hb₀_eval : Polynomial.eval b₀ P₀ ∈ I := by
    rw [cycLayerRing_mem_span_pi_iff]
    have hev : incl (Polynomial.eval b₀ P₀) = Polynomial.eval a₀ P := by
      have h1 : Polynomial.eval (incl b₀) (P₀.map incl) = incl (Polynomial.eval b₀ P₀) :=
        Polynomial.eval_map_apply incl b₀
      rw [hP₀_map] at h1
      exact h1.symm
    change incl (Polynomial.eval b₀ P₀) ∈ IsLocalRing.maximalIdeal (ValRing (valQpCycRaw p))
    rw [hev]
    exact ha₀_eval
  have hb₀_deriv_unit : IsUnit (Polynomial.eval b₀ (Polynomial.derivative P₀)) := by
    let d₀ : CycLayerRing p n := Polynomial.eval b₀ (Polynomial.derivative P₀)
    have hd₀_eq : incl d₀ = Polynomial.eval a₀ (Polynomial.derivative P) := by
      have h1 : Polynomial.eval (incl b₀) ((Polynomial.derivative P₀).map incl) =
          incl (Polynomial.eval b₀ (Polynomial.derivative P₀)) :=
        Polynomial.eval_map_apply incl b₀
      rw [← Polynomial.derivative_map, hP₀_map] at h1
      exact h1.symm
    have hd₀_val : valQpCycRaw p d₀.1.1 = 1 := by
      refine (isUnit_valRing_iff (valQpCycRaw p) d₀.1).mp ?_
      change IsUnit (incl d₀)
      rw [hd₀_eq]
      exact ha₀_deriv
    have hd₀_ne : d₀.1.1 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hd₀_val; exact zero_ne_one hd₀_val
    let dInv : CycLayerRing p n :=
      ⟨⟨d₀.1.1⁻¹, by change valQpCycRaw p d₀.1.1⁻¹ ≤ 1; rw [map_inv₀, hd₀_val, inv_one]⟩,
        inv_mem (s := QpCycLayer p n) d₀.2⟩
    refine isUnit_iff_exists_inv.mpr ⟨dInv, Subtype.ext (Subtype.ext ?_)⟩
    exact mul_inv_cancel₀ hd₀_ne
  obtain ⟨b, hb_root, hb_sub⟩ := HenselianRing.is_henselian P₀ hP₀_monic b₀ hb₀_eval
    (hb₀_deriv_unit.map (Ideal.Quotient.mk I))
  refine ⟨incl b, ?_, ?_⟩
  · rw [Polynomial.IsRoot, ← hP₀_map, Polynomial.eval_map_apply, hb_root, map_zero]
  · exact (cycLayerRing_mem_span_pi_iff p n (b - b₀)).mp hb_sub

end CyclotomicHenselian

/-! ### Part 3b: Universe-Polymorphic `ULift.{u}` Wrappers (`QpCyc.{u} p`) -/

section QpCycULiftWrappers

/-- Universe-polymorphic cyclotomic perfectoid field `ℚ_p(ζ_{p^∞})` (`Type u`). -/
abbrev QpCyc (p : ℕ) [Fact p.Prime] : Type u := ULift.{u} (QpCycRaw p)

instance instCharZeroQpCyc (p : ℕ) [Fact p.Prime] : CharZero (QpCyc.{u} p) :=
  ⟨fun _ _ h => Nat.cast_injective (congrArg ULift.down h)⟩

/-- Exact rank-1 `p`-adic valuation on `QpCyc.{u} p`. -/
def valQpCyc (p : ℕ) [Fact p.Prime] : Valuation (QpCyc.{u} p) ℝ≥0 :=
  valULift.{u} (valQpCycRaw p)

/-- Primitive `p^{n+1}`-th root of unity `ζ_{p^{n+1}} ∈ QpCyc.{u} p`. -/
def cycZetaPerf (p : ℕ) [Fact p.Prime] (n : ℕ) : QpCyc.{u} p :=
  ULift.up (cycZetaRaw p n)

/-- Uniformizer `π_{n+1} = ζ_{p^{n+1}} - 1 ∈ QpCyc.{u} p`. -/
def cycPiPerf (p : ℕ) [Fact p.Prime] (n : ℕ) : QpCyc.{u} p :=
  ULift.up (cycPiRaw p n)

theorem valQpCyc_p (p : ℕ) [Fact p.Prime] :
    valQpCyc.{u} p (p : QpCyc.{u} p) = (p : ℝ≥0)⁻¹ :=
  valQpCycRaw_p p

theorem valQpCyc_p_pos (p : ℕ) [Fact p.Prime] :
    0 < valQpCyc.{u} p (p : QpCyc.{u} p) :=
  valQpCycRaw_p_pos p

theorem valQpCyc_p_lt_one (p : ℕ) [Fact p.Prime] :
    valQpCyc.{u} p (p : QpCyc.{u} p) < 1 :=
  valQpCycRaw_p_lt_one p

theorem valQpCyc_cycPi (p : ℕ) [Fact p.Prime] (n : ℕ) :
    valQpCyc.{u} p (cycPiPerf.{u} p n) = (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p n : ℝ)) :=
  valQpCycRaw_cycPi p n

/-- **Unconditional Henselianity of `ValRing (valQpCyc.{u} p)`** in every universe `u`. -/
instance instHenselianQpCyc (p : ℕ) [Fact p.Prime] :
    HenselianLocalRing (ValRing (valQpCyc.{u} p)) :=
  henselianLocalRing_of_ringEquiv (valRingULiftEquiv.{u} (valQpCycRaw p)).symm

/-- Explicit residue-field isomorphism `ResField (valQpCyc.{u} p) ≃+* ZMod p`. -/
theorem resField_QpCyc_equiv (p : ℕ) [Fact p.Prime] :
    Nonempty (ResField (valQpCyc.{u} p) ≃+* ZMod p) := by
  obtain ⟨e1⟩ := resField_valULift_equiv.{u} (valQpCycRaw p)
  obtain ⟨e2⟩ := resField_valQpCycRaw_equiv p
  exact ⟨e1.trans e2⟩

end QpCycULiftWrappers

/-! ## Part 4: Unconditional Fontaine–Wintenberger Tilting Isomorphism for `ℚ_p(ζ_{p^∞})` -/

section FontaineWintenbergerTilt

variable (p : ℕ) [hp : Fact p.Prime]

/-- The uniformizer `π₁ = ζ_p - 1` viewed inside `ValRing (valQpCycRaw p)`. -/
def pi1ValRing : ValRing (valQpCycRaw p) :=
  ⟨cycPiRaw p 0, (valQpCycRaw_cycPi_lt_one p 0).le⟩

/-- The element `p` viewed inside `ValRing (valQpCycRaw p)`. -/
def pCycValRing : ValRing (valQpCycRaw p) :=
  ⟨(p : QpCycRaw p), (valQpCycRaw_p_lt_one p).le⟩

/-- The cyclotomic quotient ring `𝒪_{ℚ_p(ζ_{p^∞})} / (ζ_p - 1)`. -/
abbrev QpCycModPi1 :=
  ValRing (valQpCycRaw p) ⧸ Ideal.span ({pi1ValRing p} : Set (ValRing (valQpCycRaw p)))

/-- The cyclotomic quotient ring `𝒪_{ℚ_p(ζ_{p^∞})} / (p)`. -/
abbrev QpCycModP :=
  ValRing (valQpCycRaw p) ⧸ Ideal.span ({pCycValRing p} : Set (ValRing (valQpCycRaw p)))

/-- Canonical quotient map `𝒪_{ℚ_p(ζ_{p^∞})} →+* 𝒪_{ℚ_p(ζ_{p^∞})} / (ζ_p - 1)`. -/
def mkQpCycModPi1 : ValRing (valQpCycRaw p) →+* QpCycModPi1 p :=
  Ideal.Quotient.mk (Ideal.span ({pi1ValRing p} : Set (ValRing (valQpCycRaw p))))

/-- Canonical quotient map `𝒪_{ℚ_p(ζ_{p^∞})} →+* 𝒪_{ℚ_p(ζ_{p^∞})} / (p)`. -/
def mkQpCycModP : ValRing (valQpCycRaw p) →+* QpCycModP p :=
  Ideal.Quotient.mk (Ideal.span ({pCycValRing p} : Set (ValRing (valQpCycRaw p))))

omit hp in
theorem cycDeg_zero : cycDeg p 0 = p - 1 := by
  simp [cycDeg]

theorem val_pi1ValRing :
    valQpCycRaw p (pi1ValRing p).1 = (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ)) :=
  valQpCycRaw_cycPi p 0

theorem pow_div_cycDeg_eq (n : ℕ) :
    -((p ^ n : ℕ) : ℝ) / (cycDeg p n : ℝ) = -(1 : ℝ) / (cycDeg p 0 : ℝ) := by
  unfold cycDeg
  have hpn0 : (p : ℝ) ^ n ≠ 0 := by exact_mod_cast pow_ne_zero n hp.out.ne_zero
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hp.out.one_lt
  push_cast
  field_simp [hpn0, hp1_pos.ne']

/-- For every prime `p ≥ 2`, `p⁻¹ ≤ p ^ (-1 / (p - 1)) = v(ζ_p - 1)`. -/
theorem inv_p_le_val_pi1 :
    (p : ℝ≥0)⁻¹ ≤ (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ)) := by
  rw [← NNReal.rpow_neg_one]
  have hp1 : (1 : ℝ≥0) ≤ (p : ℝ≥0) := by exact_mod_cast hp.out.one_le
  refine NNReal.rpow_le_rpow_of_exponent_le hp1 ?_
  have hd_pos : (0 : ℝ) < (cycDeg p 0 : ℝ) := by exact_mod_cast cycDeg_pos p 0
  have h1_le : (1 : ℝ) ≤ (cycDeg p 0 : ℝ) := by exact_mod_cast cycDeg_pos p 0
  have hdiv : (1 : ℝ) / (cycDeg p 0 : ℝ) ≤ 1 := (div_le_one hd_pos).mpr h1_le
  rw [neg_div]
  linarith

/-- For every prime `p ≥ 2`, `v((ζ_p - 1)^p) = p ^ (-p / (p - 1)) ≤ p⁻¹ = v(p)`. -/
theorem val_pi1_pow_p_le_inv_p :
    valQpCycRaw p ((pi1ValRing p) ^ p).1 ≤ (p : ℝ≥0)⁻¹ := by
  have hpow : valQpCycRaw p ((pi1ValRing p) ^ p).1 =
      (p : ℝ≥0) ^ (-(p : ℝ) / (cycDeg p 0 : ℝ)) := by
    change valQpCycRaw p ((cycPiRaw p 0) ^ p) = _
    rw [map_pow, valQpCycRaw_cycPi, ← NNReal.rpow_natCast, ← NNReal.rpow_mul]
    congr 1; ring
  rw [hpow, ← NNReal.rpow_neg_one]
  have hp1 : (1 : ℝ≥0) ≤ (p : ℝ≥0) := by exact_mod_cast hp.out.one_le
  refine NNReal.rpow_le_rpow_of_exponent_le hp1 ?_
  have hd_pos : (0 : ℝ) < (cycDeg p 0 : ℝ) := by exact_mod_cast cycDeg_pos p 0
  have hd_le_p : (cycDeg p 0 : ℝ) ≤ (p : ℝ) := by
    rw [cycDeg_zero]
    exact_mod_cast Nat.sub_le p 1
  have h1_le : (1 : ℝ) ≤ (p : ℝ) / (cycDeg p 0 : ℝ) := (one_le_div hd_pos).mpr hd_le_p
  rw [neg_div]
  linarith

/-- Exact divisibility criterion by `π₁ = ζ_p - 1` in `ValRing (valQpCycRaw p)`. -/
theorem pi1ValRing_dvd_iff (x : ValRing (valQpCycRaw p)) :
    pi1ValRing p ∣ x ↔ valQpCycRaw p x.1 ≤ (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ)) := by
  constructor
  · rintro ⟨y, rfl⟩
    change valQpCycRaw p ((cycPiRaw p 0) * y.1) ≤ _
    rw [map_mul, valQpCycRaw_cycPi]
    calc (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ)) * valQpCycRaw p y.1
        ≤ (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left y.2 zero_le
      _ = (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ)) := mul_one _
  · intro hle
    have hpi_pos : (0 : ℝ≥0) < (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ)) :=
      NNReal.rpow_pos (by exact_mod_cast hp.out.pos)
    have hpi_ne : cycPiRaw p 0 ≠ 0 := by
      intro h0
      have hv0 : valQpCycRaw p (cycPiRaw p 0) = 0 := by rw [h0, map_zero]
      rw [valQpCycRaw_cycPi] at hv0
      exact hpi_pos.ne' hv0
    let y0 : QpCycRaw p := (cycPiRaw p 0)⁻¹ * x.1
    have hy0_le : valQpCycRaw p y0 ≤ 1 := by
      simp only [y0, map_mul, map_inv₀, valQpCycRaw_cycPi]
      have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpi_pos.le)
      rwa [inv_mul_cancel₀ hpi_pos.ne'] at hmul
    refine ⟨⟨y0, hy0_le⟩, Subtype.ext ?_⟩
    change x.1 = cycPiRaw p 0 * ((cycPiRaw p 0)⁻¹ * x.1)
    rw [← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul]

/-- Exact divisibility criterion by `p` in `ValRing (valQpCycRaw p)`. -/
theorem pCycValRing_dvd_iff (x : ValRing (valQpCycRaw p)) :
    pCycValRing p ∣ x ↔ valQpCycRaw p x.1 ≤ (p : ℝ≥0)⁻¹ := by
  constructor
  · rintro ⟨y, rfl⟩
    change valQpCycRaw p ((p : QpCycRaw p) * y.1) ≤ (p : ℝ≥0)⁻¹
    rw [map_mul, valQpCycRaw_p]
    calc (p : ℝ≥0)⁻¹ * valQpCycRaw p y.1 ≤ (p : ℝ≥0)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left y.2 zero_le
      _ = (p : ℝ≥0)⁻¹ := mul_one _
  · intro hle
    have hp0 : (p : QpCycRaw p) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    let y0 : QpCycRaw p := (p : QpCycRaw p)⁻¹ * x.1
    have hy0_le : valQpCycRaw p y0 ≤ 1 := by
      simp only [y0, map_mul, map_inv₀, valQpCycRaw_p, inv_inv]
      have hp_pos : (0 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.pos
      have hmul := mul_le_mul_of_nonneg_left hle hp_pos.le
      rwa [mul_inv_cancel₀ hp_pos.ne'] at hmul
    refine ⟨⟨y0, hy0_le⟩, Subtype.ext ?_⟩
    change x.1 = (p : QpCycRaw p) * ((p : QpCycRaw p)⁻¹ * x.1)
    rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]

/-- `p ∈ (ζ_p - 1)` in `ValRing (valQpCycRaw p)` for every prime `p ≥ 2`. -/
theorem pCycValRing_mem_span_pi1 :
    pCycValRing p ∈ Ideal.span ({pi1ValRing p} : Set (ValRing (valQpCycRaw p))) := by
  rw [Ideal.mem_span_singleton, pi1ValRing_dvd_iff]
  change valQpCycRaw p (p : QpCycRaw p) ≤ _
  rw [valQpCycRaw_p]
  exact inv_p_le_val_pi1 p

/-- `(ζ_p - 1)^p ∈ (p)` in `ValRing (valQpCycRaw p)` for every prime `p ≥ 2`. -/
theorem pi1ValRing_pow_p_mem_span_p :
    (pi1ValRing p) ^ p ∈ Ideal.span ({pCycValRing p} : Set (ValRing (valQpCycRaw p))) := by
  rw [Ideal.mem_span_singleton, pCycValRing_dvd_iff]
  exact val_pi1_pow_p_le_inv_p p

theorem valQpCycRaw_natCast (m : ℕ) : valQpCycRaw p (m : QpCycRaw p) = ‖(m : ℚ_[p])‖₊ := by
  have hEq : (m : QpCycRaw p) = qpToQpCycRaw p (m : ℚ_[p]) := by simp [qpToQpCycRaw]
  rw [hEq, valQpCycRaw_qpToQpCycRaw]

instance instCharPQpCycModPi1 : CharP (QpCycModPi1 p) p := by
  refine ⟨fun m => ?_⟩
  change mkQpCycModPi1 p (m : ValRing (valQpCycRaw p)) = 0 ↔ p ∣ m
  rw [mkQpCycModPi1, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pi1ValRing_dvd_iff]
  constructor
  · intro hv
    have hlt : valQpCycRaw p (m : QpCycRaw p) < 1 :=
      lt_of_le_of_lt hv (by rw [← valQpCycRaw_cycPi]; exact valQpCycRaw_cycPi_lt_one p 0)
    rw [valQpCycRaw_natCast] at hlt
    have hlt_Z : ‖(m : ℤ_[p])‖ < 1 := by exact_mod_cast hlt
    have hmem : (m : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have h1 : ‖(m : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp hu
      linarith
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast] at hmem
    exact (ZMod.natCast_eq_zero_iff m p).mp hmem
  · rintro ⟨k, rfl⟩
    change valQpCycRaw p ((p * k : ℕ) : QpCycRaw p) ≤ _
    rw [Nat.cast_mul, map_mul, valQpCycRaw_p]
    have hk_le : valQpCycRaw p (k : QpCycRaw p) ≤ 1 := by
      rw [valQpCycRaw_natCast]
      exact_mod_cast PadicInt.norm_le_one (k : ℤ_[p])
    calc (p : ℝ≥0)⁻¹ * valQpCycRaw p (k : QpCycRaw p)
        ≤ (p : ℝ≥0)⁻¹ * 1 := mul_le_mul_of_nonneg_left hk_le zero_le
      _ = (p : ℝ≥0)⁻¹ := mul_one _
      _ ≤ (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ)) := inv_p_le_val_pi1 p

instance instCharPQpCycModP : CharP (QpCycModP p) p := by
  refine ⟨fun m => ?_⟩
  change mkQpCycModP p (m : ValRing (valQpCycRaw p)) = 0 ↔ p ∣ m
  rw [mkQpCycModP, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pCycValRing_dvd_iff]
  constructor
  · intro hv
    have hlt : valQpCycRaw p (m : QpCycRaw p) < 1 :=
      lt_of_le_of_lt hv (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
    rw [valQpCycRaw_natCast] at hlt
    have hlt_Z : ‖(m : ℤ_[p])‖ < 1 := by exact_mod_cast hlt
    have hmem : (m : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have h1 : ‖(m : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp hu
      linarith
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast] at hmem
    exact (ZMod.natCast_eq_zero_iff m p).mp hmem
  · rintro ⟨k, rfl⟩
    change valQpCycRaw p ((p * k : ℕ) : QpCycRaw p) ≤ (p : ℝ≥0)⁻¹
    rw [Nat.cast_mul, map_mul, valQpCycRaw_p]
    have hk_le : valQpCycRaw p (k : QpCycRaw p) ≤ 1 := by
      rw [valQpCycRaw_natCast]
      exact_mod_cast PadicInt.norm_le_one (k : ℤ_[p])
    calc (p : ℝ≥0)⁻¹ * valQpCycRaw p (k : QpCycRaw p)
        ≤ (p : ℝ≥0)⁻¹ * 1 := mul_le_mul_of_nonneg_left hk_le zero_le
      _ = (p : ℝ≥0)⁻¹ := mul_one _

/-- `ℤ_[p]`-coordinate of an integral element `x ∈ ValRing (valQpCycRaw p)` lying in layer `n`. -/
def QpCycValRingCoordZ (n : ℕ) (x : ValRing (valQpCycRaw p)) (hn : x.1.1 ∈ QpCycLayer p n)
    (i : Fin (cycDeg p n)) : ℤ_[p] :=
  ⟨QpCycLayerCoord p n ⟨x.1.1, hn⟩ i,
    QpCycLayerCoord_norm_le_one_of_val_le_one p n ⟨x.1.1, hn⟩ (by
      have hle : valQpCycRaw p x.1 ≤ 1 := x.2
      rwa [valQpCycRaw_eq_valCycKn p x.1 n hn] at hle) i⟩

/-- Exact coordinate criterion for `valQpCycRaw p x ≤ v(ζ_p - 1)` at layer `n`:
all coordinates `i < p^n` reduce to `0` modulo `p` in `ZMod p`. -/
theorem cycLayer_val_le_pi1_iff (n : ℕ) (x : ValRing (valQpCycRaw p))
    (hn : x.1.1 ∈ QpCycLayer p n) :
    valQpCycRaw p x.1 ≤ (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ)) ↔
      ∀ i : Fin (p ^ n),
        PadicInt.toZMod
          (QpCycValRingCoordZ p n x hn ⟨i.val, lt_of_lt_of_le i.isLt (pow_le_cycDeg p n)⟩) = 0 := by
  have hp_gt1_nn : (1 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast hp.out.one_lt
  have hdn_pos : (0 : ℝ) < (cycDeg p n : ℝ) := by exact_mod_cast cycDeg_pos p n
  have hpow_eq : (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ)) =
      (p : ℝ≥0) ^ (-((p ^ n : ℕ) : ℝ) / (cycDeg p n : ℝ)) := by
    rw [pow_div_cycDeg_eq p n]
  have hnorm_iff_toZMod : ∀ c : ℤ_[p], ‖(c : ℚ_[p])‖₊ ≤ (p : ℝ≥0)⁻¹ ↔ PadicInt.toZMod c = 0 := by
    intro c
    constructor
    · intro hle
      have hlt : ‖c‖ < 1 := by
        have h1 : ‖(c : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by exact_mod_cast hle
        exact lt_of_le_of_lt h1 (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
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
      have h1 : ‖((p : ℤ_[p]) * d : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
        simp only [PadicInt.coe_natCast, norm_mul, Padic.norm_p]
        calc (p : ℝ)⁻¹ * ‖(d : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one d) (by positivity)
          _ = (p : ℝ)⁻¹ := mul_one _
      exact_mod_cast h1
  rw [valQpCycRaw_eq_valCycKn p x.1 n hn]
  change valCycKnFun p n ⟨x.1.1, hn⟩ ≤ _ ↔ _
  constructor
  · intro hle i
    let i' : Fin (cycDeg p n) := ⟨i.val, lt_of_lt_of_le i.isLt (pow_le_cycDeg p n)⟩
    have hsup : cycTermWeight p n (QpCycLayerCoord p n ⟨x.1.1, hn⟩ i') i'.val ≤
        (p : ℝ≥0) ^ (-((p ^ n : ℕ) : ℝ) / (cycDeg p n : ℝ)) :=
      le_trans (Finset.le_sup (f := fun j : Fin (cycDeg p n) =>
        cycTermWeight p n (QpCycLayerCoord p n ⟨x.1.1, hn⟩ j) j.val) (Finset.mem_univ i'))
        (hpow_eq ▸ hle)
    have hpow_lt : (p : ℝ≥0) ^ (-((p ^ n : ℕ) : ℝ) / (cycDeg p n : ℝ)) <
        (p : ℝ≥0) ^ (-(i.val : ℝ) / (cycDeg p n : ℝ)) := by
      refine NNReal.rpow_lt_rpow_of_exponent_lt hp_gt1_nn ?_
      have hi_lt : (i.val : ℝ) < ((p ^ n : ℕ) : ℝ) := by exact_mod_cast i.isLt
      exact div_lt_div_of_pos_right (by linarith) hdn_pos
    have hlt_w : ‖(QpCycValRingCoordZ p n x hn i' : ℚ_[p])‖₊ *
        (p : ℝ≥0) ^ (-(i.val : ℝ) / (cycDeg p n : ℝ)) <
        1 * (p : ℝ≥0) ^ (-(i.val : ℝ) / (cycDeg p n : ℝ)) := by
      rw [one_mul]
      exact lt_of_le_of_lt hsup hpow_lt
    have hfactor_pos : (0 : ℝ≥0) < (p : ℝ≥0) ^ (-(i.val : ℝ) / (cycDeg p n : ℝ)) :=
      NNReal.rpow_pos (by exact_mod_cast hp.out.pos)
    have hlt_nn : ‖(QpCycValRingCoordZ p n x hn i' : ℚ_[p])‖₊ < 1 :=
      lt_of_mul_lt_mul_right hlt_w zero_le
    have hlt_Z : ‖QpCycValRingCoordZ p n x hn i'‖ < 1 := by exact_mod_cast hlt_nn
    have hmem : QpCycValRingCoordZ p n x hn i' ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have h1 : ‖QpCycValRingCoordZ p n x hn i'‖ = 1 := PadicInt.isUnit_iff.mp hu
      linarith
    rw [← PadicInt.ker_toZMod] at hmem
    exact hmem
  · intro hall
    unfold valCycKnFun
    refine Finset.sup_le fun j _ => ?_
    unfold cycTermWeight
    by_cases hj : j.val < p ^ n
    · have h0 := hall ⟨j.val, hj⟩
      have hj_eq : (⟨j.val, lt_of_lt_of_le hj (pow_le_cycDeg p n)⟩ : Fin (cycDeg p n)) = j :=
        Fin.ext rfl
      rw [hj_eq] at h0
      have hnorm : ‖QpCycLayerCoord p n ⟨x.1.1, hn⟩ j‖₊ ≤ (p : ℝ≥0)⁻¹ :=
        (hnorm_iff_toZMod (QpCycValRingCoordZ p n x hn j)).mpr h0
      have hpow_le : (p : ℝ≥0) ^ (-(j.val : ℝ) / (cycDeg p n : ℝ)) ≤ 1 := by
        have hle0 : -(j.val : ℝ) / (cycDeg p n : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hdn_pos.le
        simpa using NNReal.rpow_le_rpow_of_exponent_le hp_gt1_nn.le hle0
      calc ‖QpCycLayerCoord p n ⟨x.1.1, hn⟩ j‖₊ * (p : ℝ≥0) ^ (-(j.val : ℝ) / (cycDeg p n : ℝ))
          ≤ (p : ℝ≥0)⁻¹ * 1 := mul_le_mul' hnorm hpow_le
        _ = (p : ℝ≥0)⁻¹ := mul_one _
        _ ≤ (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ)) := inv_p_le_val_pi1 p
    · have hge : p ^ n ≤ j.val := not_lt.mp hj
      have hnorm : ‖QpCycLayerCoord p n ⟨x.1.1, hn⟩ j‖₊ ≤ 1 := by
        exact_mod_cast PadicInt.norm_le_one (QpCycValRingCoordZ p n x hn j)
      have hpow_le : (p : ℝ≥0) ^ (-(j.val : ℝ) / (cycDeg p n : ℝ)) ≤
          (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ)) := by
        rw [hpow_eq]
        refine NNReal.rpow_le_rpow_of_exponent_le hp_gt1_nn.le ?_
        have hj_ge : ((p ^ n : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hge
        exact div_le_div_of_nonneg_right (by linarith) hdn_pos.le
      calc ‖QpCycLayerCoord p n ⟨x.1.1, hn⟩ j‖₊ * (p : ℝ≥0) ^ (-(j.val : ℝ) / (cycDeg p n : ℝ))
          ≤ 1 * (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ)) := mul_le_mul' hnorm hpow_le
        _ = (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ)) := one_mul _

/-- Linear independence of `(t₀^{1/p^n} mod t₀)^i` (`i < p^n`) over `ZMod p` inside `F0ModT0 p`. -/
theorem f0ModT0_sum_eq_zero_iff (n : ℕ) (a : Fin (p ^ n) → ZMod p) :
    (∑ i : Fin (p ^ n), zmodToF0ModT0 p (a i) * (mkF0ModT0 p (t0RootValRing p n)) ^ i.val) = 0 ↔
      ∀ i : Fin (p ^ n), a i = 0 := by
  constructor
  · intro hsum0 i
    let S : ValRing (valF0Raw p) :=
      ∑ j : Fin (p ^ n), zmodToValRingF0 p (a j) * (t0RootValRing p n) ^ j.val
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
    have hqi_lt : (i.val : ℚ) / (p ^ n : ℚ) < 1 := by
      have hpn_pos : (0 : ℚ) < (p ^ n : ℚ) := by
        have : (0 : ℚ) < p := by exact_mod_cast hp.out.pos
        positivity
      rw [div_lt_one hpn_pos]
      exact_mod_cast i.isLt
    have hterm_single : ∀ j : Fin (p ^ n),
        (zmodToValRingF0 p (a j) * (t0RootValRing p n) ^ j.val).1.1 =
        HahnSeries.single ((j.val : ℚ) / (p ^ n : ℚ)) (a j) := by
      intro j
      have hz_single : (zmodToValRingF0 p (a j)).1.1 = HahnSeries.single (0 : ℚ) (a j) := by
        have hC : HahnSeries.ofPowerSeries ℤ (ZMod p) (PowerSeries.C (a j)) =
            HahnSeries.single (0 : ℤ) (a j) := by
          ext r
          rw [PowerSeries.coeff_coe, HahnSeries.coeff_single]
          by_cases hr : r = 0
          · subst hr; simp
          · by_cases hneg : r < 0
            · simp [hr, hneg]
            · simp only [hr, hneg, ↓reduceIte]
              have hna : r.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr
              simp [PowerSeries.coeff_C, hna]
        change embKm p 0 (HahnSeries.ofPowerSeries ℤ (ZMod p) (PowerSeries.C (a j))) = _
        rw [hC, embKm_apply, HahnSeries.embDomain_single]
        simp [scaleZToQEmb, scaleZToQ]
      have ht_single : ((t0RootValRing p n) ^ j.val).1.1 =
          HahnSeries.single ((j.val : ℚ) / (p ^ n : ℚ)) (1 : ZMod p) := by
        change (HahnSeries.single ((1 : ℚ) / (p ^ n : ℚ)) (1 : ZMod p)) ^ j.val = _
        rw [HahnSeries.single_pow, one_pow]
        congr 1
        simp only [nsmul_eq_mul, mul_one_div]
      change (zmodToValRingF0 p (a j)).1.1 * ((t0RootValRing p n) ^ j.val).1.1 = _
      rw [hz_single, ht_single, HahnSeries.single_mul_single, zero_add, mul_one]
    have hS_val : S.1.1 = ∑ j : Fin (p ^ n), HahnSeries.single ((j.val : ℚ) / (p ^ n : ℚ)) (a j) := by
      have h1 : S.1.1 = ∑ j : Fin (p ^ n),
          (zmodToValRingF0 p (a j) * (t0RootValRing p n) ^ j.val).1.1 := by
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

/-- Layer-`n` Fontaine–Wintenberger tilting map `CycLayerRing p n → F0ModT0 p`, sending
`∑_{i < d_n} c_i π_{n+1}^i ↦ ∑_{i < p^n} (c_i mod p) * (t₀^{1/p^n} mod t₀)^i`. -/
def cycTiltLayerFun (n : ℕ) (x : ValRing (valQpCycRaw p)) (hn : x.1.1 ∈ QpCycLayer p n) :
    F0ModT0 p :=
  ∑ i : Fin (p ^ n),
    zmodToF0ModT0 p
      (PadicInt.toZMod (QpCycValRingCoordZ p n x hn
        ⟨i.val, lt_of_lt_of_le i.isLt (pow_le_cycDeg p n)⟩)) *
      (mkF0ModT0 p (t0RootValRing p n)) ^ i.val

theorem cycTiltLayerFun_eq_zero_iff (n : ℕ) (x : ValRing (valQpCycRaw p))
    (hn : x.1.1 ∈ QpCycLayer p n) :
    cycTiltLayerFun p n x hn = 0 ↔
      valQpCycRaw p x.1 ≤ (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ)) := by
  rw [cycLayer_val_le_pi1_iff p n x hn]
  exact f0ModT0_sum_eq_zero_iff p n fun i =>
    PadicInt.toZMod (QpCycValRingCoordZ p n x hn ⟨i.val, lt_of_lt_of_le i.isLt (pow_le_cycDeg p n)⟩)

theorem cycTiltLayerFun_zero (n : ℕ) :
    cycTiltLayerFun p n 0 (zero_mem _) = 0 := by
  rw [cycTiltLayerFun_eq_zero_iff]
  change valQpCycRaw p 0 ≤ _
  rw [map_zero]
  exact zero_le

theorem cycTiltLayerFun_add (n : ℕ) (x y : ValRing (valQpCycRaw p))
    (hx : x.1.1 ∈ QpCycLayer p n) (hy : y.1.1 ∈ QpCycLayer p n) :
    cycTiltLayerFun p n (x + y) (add_mem hx hy) =
      cycTiltLayerFun p n x hx + cycTiltLayerFun p n y hy := by
  unfold cycTiltLayerFun
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let i' : Fin (cycDeg p n) := ⟨i.val, lt_of_lt_of_le i.isLt (pow_le_cycDeg p n)⟩
  have hc : QpCycValRingCoordZ p n (x + y) (add_mem hx hy) i' =
      QpCycValRingCoordZ p n x hx i' + QpCycValRingCoordZ p n y hy i' := by
    apply Subtype.ext
    rw [PadicInt.coe_add]
    have hadd : (⟨(x + y).1.1, add_mem hx hy⟩ : QpCycLayer p n) = ⟨x.1.1, hx⟩ + ⟨y.1.1, hy⟩ :=
      Subtype.ext rfl
    change QpCycLayerCoord p n ⟨(x + y).1.1, add_mem hx hy⟩ i' =
      QpCycLayerCoord p n ⟨x.1.1, hx⟩ i' + QpCycLayerCoord p n ⟨y.1.1, hy⟩ i'
    calc QpCycLayerCoord p n ⟨(x + y).1.1, add_mem hx hy⟩ i'
        = QpCycLayerCoord p n (⟨x.1.1, hx⟩ + ⟨y.1.1, hy⟩) i' :=
          congrArg (fun z => QpCycLayerCoord p n z i') hadd
      _ = QpCycLayerCoord p n ⟨x.1.1, hx⟩ i' + QpCycLayerCoord p n ⟨y.1.1, hy⟩ i' := by
          unfold QpCycLayerCoord; rw [map_add, Finsupp.add_apply]
  rw [hc, map_add, map_add, add_mul]

theorem cycTiltLayerFun_sub (n : ℕ) (x y : ValRing (valQpCycRaw p))
    (hx : x.1.1 ∈ QpCycLayer p n) (hy : y.1.1 ∈ QpCycLayer p n) :
    cycTiltLayerFun p n (x - y) (sub_mem hx hy) =
      cycTiltLayerFun p n x hx - cycTiltLayerFun p n y hy := by
  unfold cycTiltLayerFun
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let i' : Fin (cycDeg p n) := ⟨i.val, lt_of_lt_of_le i.isLt (pow_le_cycDeg p n)⟩
  have hc : QpCycValRingCoordZ p n (x - y) (sub_mem hx hy) i' =
      QpCycValRingCoordZ p n x hx i' - QpCycValRingCoordZ p n y hy i' := by
    apply Subtype.ext
    rw [PadicInt.coe_sub]
    have hsub : (⟨(x - y).1.1, sub_mem hx hy⟩ : QpCycLayer p n) = ⟨x.1.1, hx⟩ - ⟨y.1.1, hy⟩ :=
      Subtype.ext rfl
    change QpCycLayerCoord p n ⟨(x - y).1.1, sub_mem hx hy⟩ i' = _
    rw [hsub]
    simp [QpCycLayerCoord, QpCycValRingCoordZ, map_sub]
  rw [hc, map_sub, map_sub, sub_mul]

theorem cycTiltLayerFun_eq_of_sub_val_le (n : ℕ) (x y : ValRing (valQpCycRaw p))
    (hx : x.1.1 ∈ QpCycLayer p n) (hy : y.1.1 ∈ QpCycLayer p n)
    (hle : valQpCycRaw p (x - y).1 ≤ (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ))) :
    cycTiltLayerFun p n x hx = cycTiltLayerFun p n y hy := by
  apply sub_eq_zero.mp
  rw [← cycTiltLayerFun_sub p n x y hx hy]
  exact (cycTiltLayerFun_eq_zero_iff p n (x - y) (sub_mem hx hy)).mpr hle

/-- Canonical ring embedding `ℤ_[p] →+* CycLayerRing p n`. -/
def padicIntToCycLayerRing (n : ℕ) : ℤ_[p] →+* CycLayerRing p n where
  toFun c :=
    ⟨⟨qpToQpCycRaw p (c : ℚ_[p]), by
        change valQpCycRaw p (qpToQpCycRaw p (c : ℚ_[p])) ≤ 1
        rw [valQpCycRaw_qpToQpCycRaw]
        exact_mod_cast PadicInt.norm_le_one c⟩,
      algebraMap_mem (QpCycLayer p n) (c : ℚ_[p])⟩
  map_one' := Subtype.ext (Subtype.ext (Subtype.ext (by simp [qpToQpCycRaw])))
  map_mul' a b := Subtype.ext (Subtype.ext (Subtype.ext (by simp [qpToQpCycRaw])))
  map_zero' := Subtype.ext (Subtype.ext (Subtype.ext (by simp [qpToQpCycRaw])))
  map_add' a b := Subtype.ext (Subtype.ext (Subtype.ext (by simp [qpToQpCycRaw])))

/-- Value of `cycTiltLayerFun` on a polynomial sum `∑_{i < p^n} c_i π_{n+1}^i` with `c_i ∈ ℤ_[p]`. -/
theorem cycTiltLayerFun_polySum (n : ℕ) (c : Fin (p ^ n) → ℤ_[p]) :
    let S : CycLayerRing p n :=
      ∑ i : Fin (p ^ n), padicIntToCycLayerRing p n (c i) * (cycPiLayerRing p n) ^ i.val
    cycTiltLayerFun p n S.1 S.2 =
      ∑ i : Fin (p ^ n), zmodToF0ModT0 p (PadicInt.toZMod (c i)) *
        (mkF0ModT0 p (t0RootValRing p n)) ^ i.val := by
  intro S
  let cExt : Fin (cycDeg p n) → ℚ_[p] := fun j =>
    if hj : j.val < p ^ n then (c ⟨j.val, hj⟩ : ℚ_[p]) else 0
  have hS_coords : ∀ j : Fin (cycDeg p n), QpCycLayerCoord p n ⟨S.1.1.1, S.2⟩ j = cExt j := by
    refine QpCycLayerCoord_unique p n ⟨S.1.1.1, S.2⟩ cExt ?_
    change S.1.1.1 = _
    have hS_val : S.1.1.1 =
        ∑ i : Fin (p ^ n), algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (c i : ℚ_[p]) *
          (cycPi p n) ^ i.val := by
      let φ : CycLayerRing p n →+* AlgebraicClosure ℚ_[p] :=
        ((QpCycSubfield p).subtype.comp (ValRing (valQpCycRaw p)).subtype).comp
          (CycLayerRing p n).subtype
      change φ S = _
      simp only [S, map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun i _ => rfl
    rw [hS_val]
    symm
    let emb : Fin (p ^ n) → Fin (cycDeg p n) := fun i =>
      ⟨i.val, lt_of_lt_of_le i.isLt (pow_le_cycDeg p n)⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (g := emb) (fun i₁ _ i₂ _ h =>
        Fin.ext (show i₁.val = i₂.val from congrArg (Fin.val : Fin (cycDeg p n) → ℕ) h))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [cExt, emb, i.isLt]
    · intro j _ hj_not
      have hnot : ¬ j.val < p ^ n := by
        intro hlt
        apply hj_not
        exact Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [cExt, hnot]
  unfold cycTiltLayerFun
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcZ : QpCycValRingCoordZ p n S.1 S.2 ⟨i.val, lt_of_lt_of_le i.isLt (pow_le_cycDeg p n)⟩ = c i := by
    apply Subtype.ext
    change QpCycLayerCoord p n ⟨S.1.1.1, S.2⟩ ⟨i.val, lt_of_lt_of_le i.isLt (pow_le_cycDeg p n)⟩ = _
    rw [hS_coords]
    simp [cExt, i.isLt]
  rw [hcZ]

theorem cycTiltLayerFun_padicInt (n : ℕ) (c : ℤ_[p]) :
    cycTiltLayerFun p n (padicIntToCycLayerRing p n c).1 (padicIntToCycLayerRing p n c).2 =
      zmodToF0ModT0 p (PadicInt.toZMod c) := by
  let i0 : Fin (p ^ n) := ⟨0, pow_pos hp.out.pos n⟩
  let f : Fin (p ^ n) → ℤ_[p] := fun i => if i = i0 then c else 0
  have hS : (∑ i : Fin (p ^ n), padicIntToCycLayerRing p n (f i) * (cycPiLayerRing p n) ^ i.val) =
      padicIntToCycLayerRing p n c := by
    rw [Finset.sum_eq_single i0]
    · simp [f, i0]
    · intro j _ hj; simp [f, hj]
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hpoly := cycTiltLayerFun_polySum p n f
  dsimp only at hpoly
  have heq : cycTiltLayerFun p n (padicIntToCycLayerRing p n c).1
      (padicIntToCycLayerRing p n c).2 =
      ∑ i : Fin (p ^ n), zmodToF0ModT0 p (PadicInt.toZMod (f i)) *
        (mkF0ModT0 p (t0RootValRing p n)) ^ i.val := by
    have h1 : (∑ i : Fin (p ^ n), padicIntToCycLayerRing p n (f i) *
        (cycPiLayerRing p n) ^ i.val).1 = (padicIntToCycLayerRing p n c).1 :=
      congrArg Subtype.val hS
    simpa [hS] using hpoly
  rw [heq, Finset.sum_eq_single i0]
  · simp [f, i0]
  · intro j _ hj; simp [f, hj]
  · intro h; exact absurd (Finset.mem_univ i0) h

theorem cycTiltLayerFun_one (n : ℕ) :
    cycTiltLayerFun p n 1 (one_mem _) = 1 := by
  have h := cycTiltLayerFun_padicInt p n 1
  have h1 : (padicIntToCycLayerRing p n 1) = 1 := map_one _
  simpa [h1] using h

theorem cycTiltLayerFun_cycPi (n : ℕ) :
    cycTiltLayerFun p n (cycPiLayerRing p n).1 (cycPiLayerRing p n).2 =
      mkF0ModT0 p (t0RootValRing p n) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hL : cycTiltLayerFun p 0 (cycPiLayerRing p 0).1 (cycPiLayerRing p 0).2 = 0 :=
      (cycTiltLayerFun_eq_zero_iff p 0 (cycPiLayerRing p 0).1 (cycPiLayerRing p 0).2).mpr (by
        change valQpCycRaw p (cycPiRaw p 0) ≤ _
        rw [valQpCycRaw_cycPi])
    have hR : mkF0ModT0 p (t0RootValRing p 0) = 0 := by
      have := mkF0ModT0_t0Root_pow_eq_zero p (n := 0) (k := 1) (by simp)
      simpa using this
    rw [hL, hR]
  · have h1lt : 1 < p ^ n := by
      have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      calc 1 < p := hp.out.one_lt
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos hpos
    let i1 : Fin (p ^ n) := ⟨1, h1lt⟩
    let f : Fin (p ^ n) → ℤ_[p] := fun i => if i = i1 then 1 else 0
    have hS : (∑ i : Fin (p ^ n), padicIntToCycLayerRing p n (f i) * (cycPiLayerRing p n) ^ i.val) =
        cycPiLayerRing p n := by
      rw [Finset.sum_eq_single i1]
      · simp [f, i1]
      · intro j _ hj; simp [f, hj]
      · intro h; exact absurd (Finset.mem_univ i1) h
    have hpoly := cycTiltLayerFun_polySum p n f
    dsimp only at hpoly
    have heq : cycTiltLayerFun p n (cycPiLayerRing p n).1 (cycPiLayerRing p n).2 =
        ∑ i : Fin (p ^ n), zmodToF0ModT0 p (PadicInt.toZMod (f i)) *
          (mkF0ModT0 p (t0RootValRing p n)) ^ i.val := by
      simpa [hS] using hpoly
    rw [heq, Finset.sum_eq_single i1]
    · simp [f, i1]
    · intro j _ hj; simp [f, hj]
    · intro h; exact absurd (Finset.mem_univ i1) h

/-- Ultrametric finite-sum bound for any `Valuation K ℝ≥0`. -/
private theorem val_finset_sum_le {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    {ι : Type*} (s : Finset ι) (f : ι → K) (M : ℝ≥0) (hM : ∀ i ∈ s, v (f i) ≤ M) :
    v (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (v.map_add_le_max' _ _)
      (max_le (hM a (Finset.mem_insert_self a s))
        (ih fun b hb => hM b (Finset.mem_insert_of_mem hb)))

/-- Multiplicativity of `cycTiltLayerFun` at fixed layer `n` — proved without expanding `π_{n+1}^m`
by truncating at degree `< p^n` modulo valuation `≤ v(ζ_p - 1)`. -/
theorem cycTiltLayerFun_mul (n : ℕ) (x y : ValRing (valQpCycRaw p))
    (hx : x.1.1 ∈ QpCycLayer p n) (hy : y.1.1 ∈ QpCycLayer p n) :
    cycTiltLayerFun p n (x * y) (mul_mem hx hy) =
      cycTiltLayerFun p n x hx * cycTiltLayerFun p n y hy := by
  let c : Fin (p ^ n) → ℤ_[p] := fun i =>
    QpCycValRingCoordZ p n x hx ⟨i.val, lt_of_lt_of_le i.isLt (pow_le_cycDeg p n)⟩
  let d : Fin (p ^ n) → ℤ_[p] := fun j =>
    QpCycValRingCoordZ p n y hy ⟨j.val, lt_of_lt_of_le j.isLt (pow_le_cycDeg p n)⟩
  let xLo : CycLayerRing p n :=
    ∑ i : Fin (p ^ n), padicIntToCycLayerRing p n (c i) * (cycPiLayerRing p n) ^ i.val
  let yLo : CycLayerRing p n :=
    ∑ j : Fin (p ^ n), padicIntToCycLayerRing p n (d j) * (cycPiLayerRing p n) ^ j.val
  let e : Fin (p ^ n) → ℤ_[p] := fun k =>
    ∑ i : Fin (p ^ n), ∑ j : Fin (p ^ n), if i.val + j.val = k.val then c i * d j else 0
  let S : CycLayerRing p n :=
    ∑ k : Fin (p ^ n), padicIntToCycLayerRing p n (e k) * (cycPiLayerRing p n) ^ k.val
  let M : ℝ≥0 := (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ))
  have hx_sub : valQpCycRaw p (x - xLo.1).1 ≤ M := by
    rw [← cycTiltLayerFun_eq_zero_iff p n (x - xLo.1) (sub_mem hx xLo.2),
      cycTiltLayerFun_sub p n x xLo.1 hx xLo.2, cycTiltLayerFun_polySum p n c]
    exact sub_self _
  have hy_sub : valQpCycRaw p (y - yLo.1).1 ≤ M := by
    rw [← cycTiltLayerFun_eq_zero_iff p n (y - yLo.1) (sub_mem hy yLo.2),
      cycTiltLayerFun_sub p n y yLo.1 hy yLo.2, cycTiltLayerFun_polySum p n d]
    exact sub_self _
  have hxy_lo : valQpCycRaw p (x * y - xLo.1 * yLo.1).1 ≤ M := by
    have hsplit : (x * y - xLo.1 * yLo.1).1 =
        (x - xLo.1).1 * y.1 + xLo.1.1 * (y - yLo.1).1 := by
      change x.1 * y.1 - xLo.1.1 * yLo.1.1 = (x.1 - xLo.1.1) * y.1 + xLo.1.1 * (y.1 - yLo.1.1)
      ring
    rw [hsplit]
    refine le_trans ((valQpCycRaw p).map_add_le_max' _ _) (max_le ?_ ?_)
    · change valQpCycRaw p ((x - xLo.1).1 * y.1) ≤ M
      rw [map_mul]
      calc valQpCycRaw p (x - xLo.1).1 * valQpCycRaw p y.1 ≤ M * 1 := mul_le_mul' hx_sub y.2
        _ = M := mul_one M
    · change valQpCycRaw p (xLo.1.1 * (y - yLo.1).1) ≤ M
      rw [map_mul]
      calc valQpCycRaw p xLo.1.1 * valQpCycRaw p (y - yLo.1).1 ≤ 1 * M := mul_le_mul' xLo.1.2 hy_sub
        _ = M := one_mul M
  -- Every cross-term `(c i * d j) * π_{n+1}^{i+j}` with `i + j ≥ p^n` has valuation `≤ M`.
  have hlo_S : valQpCycRaw p (xLo.1 * yLo.1 - S.1).1 ≤ M := by
    have hdiff : xLo * yLo - S =
        ∑ i : Fin (p ^ n), ∑ j : Fin (p ^ n),
          if p ^ n ≤ i.val + j.val then
            padicIntToCycLayerRing p n (c i * d j) * (cycPiLayerRing p n) ^ (i.val + j.val)
          else 0 := by
      have hprod : xLo * yLo =
          ∑ i : Fin (p ^ n), ∑ j : Fin (p ^ n),
            padicIntToCycLayerRing p n (c i * d j) * (cycPiLayerRing p n) ^ (i.val + j.val) := by
        dsimp only [xLo, yLo]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, pow_add]; ring
      have hS_eq : S =
          ∑ i : Fin (p ^ n), ∑ j : Fin (p ^ n),
            if i.val + j.val < p ^ n then
              padicIntToCycLayerRing p n (c i * d j) * (cycPiLayerRing p n) ^ (i.val + j.val)
            else 0 := by
        dsimp only [S, e]
        simp_rw [map_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hlt : i.val + j.val < p ^ n
        · simp only [hlt, ↓reduceIte]
          let k₀ : Fin (p ^ n) := ⟨i.val + j.val, hlt⟩
          rw [Finset.sum_eq_single k₀]
          · simp [k₀]
          · intro k _ hkne
            have hne : i.val + j.val ≠ k.val := fun h => hkne (Fin.ext h.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ k₀) h
        · simp only [hlt, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro k _
          have hne : i.val + j.val ≠ k.val := by omega
          simp [hne]
      rw [hprod, hS_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : i.val + j.val < p ^ n
      · have hnot : ¬ p ^ n ≤ i.val + j.val := not_le.mpr hlt
        simp [hlt, hnot]
      · have hge : p ^ n ≤ i.val + j.val := not_lt.mp hlt
        simp [hlt, hge]
    let embQ : CycLayerRing p n →+* QpCycRaw p :=
      (ValRing (valQpCycRaw p)).subtype.comp (CycLayerRing p n).subtype
    have hval_diff : (xLo.1 * yLo.1 - S.1).1 = embQ (xLo * yLo - S) := rfl
    rw [hval_diff, hdiff, map_sum]
    refine val_finset_sum_le (valQpCycRaw p) Finset.univ _ M fun i _ => ?_
    rw [map_sum]
    refine val_finset_sum_le (valQpCycRaw p) Finset.univ _ M fun j _ => ?_
    by_cases hge : p ^ n ≤ i.val + j.val
    · simp only [hge, ↓reduceIte]
      rw [map_mul embQ, map_pow embQ, map_mul (valQpCycRaw p), map_pow (valQpCycRaw p)]
      have hc_le : valQpCycRaw p (embQ (padicIntToCycLayerRing p n (c i * d j))) ≤ 1 :=
        (padicIntToCycLayerRing p n (c i * d j)).1.2
      have hpi_val : valQpCycRaw p (embQ (cycPiLayerRing p n)) ^ (i.val + j.val) ≤ M := by
        change (valQpCycRaw p (cycPiRaw p n)) ^ (i.val + j.val) ≤ M
        rw [valQpCycRaw_cycPi, ← NNReal.rpow_natCast, ← NNReal.rpow_mul]
        have hpow_eq : M = (p : ℝ≥0) ^ (-((p ^ n : ℕ) : ℝ) / (cycDeg p n : ℝ)) := by
          dsimp only [M]; rw [pow_div_cycDeg_eq p n]
        rw [hpow_eq]
        have hp1 : (1 : ℝ≥0) ≤ (p : ℝ≥0) := by exact_mod_cast hp.out.one_le
        refine NNReal.rpow_le_rpow_of_exponent_le hp1 ?_
        have hdn_pos : (0 : ℝ) < (cycDeg p n : ℝ) := by exact_mod_cast cycDeg_pos p n
        have hge_R : ((p ^ n : ℕ) : ℝ) ≤ ((i.val + j.val : ℕ) : ℝ) := by exact_mod_cast hge
        have hl : -(1 : ℝ) / (cycDeg p n : ℝ) * ((i.val + j.val : ℕ) : ℝ) =
            -(((i.val + j.val : ℕ) : ℝ)) / (cycDeg p n : ℝ) := by ring
        rw [hl]
        exact div_le_div_of_nonneg_right (by linarith) hdn_pos.le
      calc valQpCycRaw p (embQ (padicIntToCycLayerRing p n (c i * d j))) *
            valQpCycRaw p (embQ (cycPiLayerRing p n)) ^ (i.val + j.val)
          ≤ 1 * M := mul_le_mul' hc_le hpi_val
        _ = M := one_mul M
    · simp [hge]
  have hxy_S : valQpCycRaw p (x * y - S.1).1 ≤ M := by
    have hsplit : (x * y - S.1).1 = (x * y - xLo.1 * yLo.1).1 + (xLo.1 * yLo.1 - S.1).1 := by
      change x.1 * y.1 - S.1.1 = (x.1 * y.1 - xLo.1.1 * yLo.1.1) + (xLo.1.1 * yLo.1.1 - S.1.1)
      ring
    rw [hsplit]
    exact le_trans ((valQpCycRaw p).map_add_le_max' _ _) (max_le hxy_lo hlo_S)
  rw [cycTiltLayerFun_eq_of_sub_val_le p n (x * y) S.1 (mul_mem hx hy) S.2 hxy_S]
  rw [cycTiltLayerFun_polySum p n e]
  unfold cycTiltLayerFun
  let τ : F0ModT0 p := mkF0ModT0 p (t0RootValRing p n)
  change ∑ k : Fin (p ^ n), zmodToF0ModT0 p (PadicInt.toZMod (e k)) * τ ^ k.val =
    (∑ i : Fin (p ^ n), zmodToF0ModT0 p (PadicInt.toZMod (c i)) * τ ^ i.val) *
    (∑ j : Fin (p ^ n), zmodToF0ModT0 p (PadicInt.toZMod (d j)) * τ ^ j.val)
  have hrhs_expand :
      (∑ i : Fin (p ^ n), zmodToF0ModT0 p (PadicInt.toZMod (c i)) * τ ^ i.val) *
      (∑ j : Fin (p ^ n), zmodToF0ModT0 p (PadicInt.toZMod (d j)) * τ ^ j.val) =
      ∑ i : Fin (p ^ n), ∑ j : Fin (p ^ n),
        (zmodToF0ModT0 p (PadicInt.toZMod (c i)) * τ ^ i.val) *
        (zmodToF0ModT0 p (PadicInt.toZMod (d j)) * τ ^ j.val) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [hrhs_expand]
  have he_map : ∀ k : Fin (p ^ n),
      zmodToF0ModT0 p (PadicInt.toZMod (e k)) =
        ∑ i : Fin (p ^ n), ∑ j : Fin (p ^ n),
          if i.val + j.val = k.val then
            zmodToF0ModT0 p (PadicInt.toZMod (c i)) * zmodToF0ModT0 p (PadicInt.toZMod (d j))
          else 0 := by
    intro k
    dsimp only [e]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp_rw [he_map, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i.val + j.val < p ^ n
  · let k₀ : Fin (p ^ n) := ⟨i.val + j.val, hlt⟩
    rw [Finset.sum_eq_single k₀]
    · simp only [k₀, ↓reduceIte, pow_add]; ring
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

/-- Layer-`n` Fontaine–Wintenberger tilting ring homomorphism `CycLayerRing p n →+* F0ModT0 p`. -/
def cycTiltLayerHom (n : ℕ) : CycLayerRing p n →+* F0ModT0 p where
  toFun x := cycTiltLayerFun p n x.1 x.2
  map_zero' := cycTiltLayerFun_zero p n
  map_one' := cycTiltLayerFun_one p n
  map_add' x y := cycTiltLayerFun_add p n x.1 y.1 x.2 y.2
  map_mul' x y := cycTiltLayerFun_mul p n x.1 y.1 x.2 y.2

/-- **Tower compatibility `cycTiltLayerFun p (n + 1) = cycTiltLayerFun p n`**:
proved directly from `π_{n+1} - π_{n+2}^p ∈ (p) ⊆ (ζ_p - 1)` and `cycTiltLayerHom p (n + 1)`
being a ring homomorphism! -/
theorem cycTiltLayerFun_succ (n : ℕ) (x : ValRing (valQpCycRaw p))
    (hn : x.1.1 ∈ QpCycLayer p n) :
    cycTiltLayerFun p (n + 1) x (QpCycLayer_mono p (Nat.le_succ n) hn) =
      cycTiltLayerFun p n x hn := by
  let M : ℝ≥0 := (p : ℝ≥0) ^ (-(1 : ℝ) / (cycDeg p 0 : ℝ))
  let incl : CycLayerRing p n →+* CycLayerRing p (n + 1) :=
    Subring.inclusion (cycLayerRing_mono p (Nat.le_succ n))
  -- Step 1: `val (π_{n+1} - π_{n+2}^p) ≤ p⁻¹ ≤ v(ζ_p - 1)`.
  have hpi_diff : valQpCycRaw p
      ((incl (cycPiLayerRing p n)).1 - ((cycPiLayerRing p (n + 1)) ^ p).1).1 ≤ M := by
    have hbin : ((incl (cycPiLayerRing p n)).1 - ((cycPiLayerRing p (n + 1)) ^ p).1).1 =
        ∑ r ∈ Finset.Icc 1 (p - 1),
          (Nat.choose p r : QpCycRaw p) * (cycPiRaw p (n + 1)) ^ r := by
      apply Subtype.ext
      change cycPi p n - (cycPi p (n + 1)) ^ p = _
      rw [cycPi_eq_add_pow_sub_one p n, add_pow]
      have hrange : Finset.range (p + 1) =
          insert 0 (insert p (Finset.Icc 1 (p - 1))) := by
        ext r
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        have hp2 : 2 ≤ p := hp.out.two_le
        omega
      rw [hrange, Finset.sum_insert (by simp; exact hp.out.ne_zero.symm),
        Finset.sum_insert (by
          simp only [Finset.mem_Icc]
          have hp2 : 2 ≤ p := hp.out.two_le
          omega)]
      simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
        mul_one, Nat.sub_self]
      have hrhs : (∑ r ∈ Finset.Icc 1 (p - 1),
          (Nat.choose p r : QpCycRaw p) * (cycPiRaw p (n + 1)) ^ r).1 =
          ∑ r ∈ Finset.Icc 1 (p - 1),
            (cycPi p (n + 1)) ^ r * (Nat.choose p r : AlgebraicClosure ℚ_[p]) := by
        change (QpCycSubfield p).subtype (∑ r ∈ Finset.Icc 1 (p - 1),
          (Nat.choose p r : QpCycRaw p) * (cycPiRaw p (n + 1)) ^ r) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_mul, map_pow, map_natCast, mul_comm]; rfl
      rw [hrhs]
      ring
    rw [hbin]
    refine val_finset_sum_le (valQpCycRaw p) (Finset.Icc 1 (p - 1)) _ M fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr_lt : r < p := by
      have h2 := (Finset.mem_Icc.mp hr).2
      have hp1 : 1 ≤ p := hp.out.one_le
      omega
    obtain ⟨m, hm⟩ := hp.out.dvd_choose_self (by omega) hr_lt
    rw [map_mul, map_pow]
    have hch_le : valQpCycRaw p (Nat.choose p r : QpCycRaw p) ≤ (p : ℝ≥0)⁻¹ := by
      rw [hm, Nat.cast_mul, map_mul, valQpCycRaw_p]
      have hm_le : valQpCycRaw p (m : QpCycRaw p) ≤ 1 := by
        rw [valQpCycRaw_natCast]
        exact_mod_cast PadicInt.norm_le_one (m : ℤ_[p])
      calc (p : ℝ≥0)⁻¹ * valQpCycRaw p (m : QpCycRaw p) ≤ (p : ℝ≥0)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hm_le zero_le
        _ = (p : ℝ≥0)⁻¹ := mul_one _
    have hpi_le : (valQpCycRaw p (cycPiRaw p (n + 1))) ^ r ≤ 1 :=
      pow_le_one₀ zero_le (valQpCycRaw_cycPi_lt_one p (n + 1)).le
    calc valQpCycRaw p (Nat.choose p r : QpCycRaw p) *
          (valQpCycRaw p (cycPiRaw p (n + 1))) ^ r
        ≤ (p : ℝ≥0)⁻¹ * 1 := mul_le_mul' hch_le hpi_le
      _ = (p : ℝ≥0)⁻¹ := mul_one _
      _ ≤ M := inv_p_le_val_pi1 p
  have hpi_img : cycTiltLayerHom p (n + 1) (incl (cycPiLayerRing p n)) =
      mkF0ModT0 p (t0RootValRing p n) := by
    have heq : cycTiltLayerHom p (n + 1) (incl (cycPiLayerRing p n)) =
        cycTiltLayerHom p (n + 1) ((cycPiLayerRing p (n + 1)) ^ p) :=
      cycTiltLayerFun_eq_of_sub_val_le p (n + 1) _ _ _ _ hpi_diff
    rw [heq, map_pow]
    change (cycTiltLayerFun p (n + 1) (cycPiLayerRing p (n + 1)).1
      (cycPiLayerRing p (n + 1)).2) ^ p = _
    rw [cycTiltLayerFun_cycPi p (n + 1), ← map_pow, t0RootValRing_succ_pow]
  -- Step 2: Truncate `x` at degree `< p^n` and evaluate `cycTiltLayerHom p (n + 1)`.
  let c : Fin (p ^ n) → ℤ_[p] := fun i =>
    QpCycValRingCoordZ p n x hn ⟨i.val, lt_of_lt_of_le i.isLt (pow_le_cycDeg p n)⟩
  let xLo : CycLayerRing p n :=
    ∑ i : Fin (p ^ n), padicIntToCycLayerRing p n (c i) * (cycPiLayerRing p n) ^ i.val
  have hx_sub : valQpCycRaw p (x - xLo.1).1 ≤ M := by
    rw [← cycTiltLayerFun_eq_zero_iff p n (x - xLo.1) (sub_mem hn xLo.2),
      cycTiltLayerFun_sub p n x xLo.1 hn xLo.2, cycTiltLayerFun_polySum p n c]
    exact sub_self _
  have hx_eq : cycTiltLayerFun p (n + 1) x (QpCycLayer_mono p (Nat.le_succ n) hn) =
      cycTiltLayerHom p (n + 1) (incl xLo) :=
    cycTiltLayerFun_eq_of_sub_val_le p (n + 1) x (incl xLo).1 _ _ hx_sub
  rw [hx_eq]
  have hpadic : ∀ c₀ : ℤ_[p],
      incl (padicIntToCycLayerRing p n c₀) = padicIntToCycLayerRing p (n + 1) c₀ :=
    fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl))
  dsimp only [xLo]
  rw [map_sum, map_sum]
  unfold cycTiltLayerFun
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, hpadic, hpi_img]
  change cycTiltLayerFun p (n + 1) (padicIntToCycLayerRing p (n + 1) (c i)).1
      (padicIntToCycLayerRing p (n + 1) (c i)).2 * _ = _
  rw [cycTiltLayerFun_padicInt p (n + 1) (c i)]

theorem cycTiltLayerFun_mono {m n : ℕ} (h : m ≤ n) (x : ValRing (valQpCycRaw p))
    (hm : x.1.1 ∈ QpCycLayer p m) :
    cycTiltLayerFun p n x (QpCycLayer_mono p h hm) = cycTiltLayerFun p m x hm := by
  induction h with
  | refl => rfl
  | step hle ih => exact (cycTiltLayerFun_succ p _ x (QpCycLayer_mono p hle hm)).trans ih

theorem cycTiltLayerFun_eq {m n : ℕ} (x : ValRing (valQpCycRaw p))
    (hm : x.1.1 ∈ QpCycLayer p m) (hn : x.1.1 ∈ QpCycLayer p n) :
    cycTiltLayerFun p m x hm = cycTiltLayerFun p n x hn := by
  have h1 := cycTiltLayerFun_mono p (le_max_left m n) x hm
  have h2 := cycTiltLayerFun_mono p (le_max_right m n) x hn
  exact h1.symm.trans h2

/-- Layer-independent underlying function of the cyclotomic Fontaine–Wintenberger tilting map
`𝒪_{ℚ_p(ζ_{p^∞})} → 𝒪_{F₀} / (t₀)`. -/
def cycTiltQuotHomFun (x : ValRing (valQpCycRaw p)) : F0ModT0 p :=
  let h := (mem_QpCycSubfield_iff p x.1.1).mp x.1.2
  cycTiltLayerFun p (Classical.choose h) x (Classical.choose_spec h)

theorem cycTiltQuotHomFun_eq_layer (x : ValRing (valQpCycRaw p)) (n : ℕ)
    (hn : x.1.1 ∈ QpCycLayer p n) :
    cycTiltQuotHomFun p x = cycTiltLayerFun p n x hn :=
  cycTiltLayerFun_eq p x _ hn

/-- **Cyclotomic Fontaine–Wintenberger Tilting Ring Homomorphism
`𝒪_{ℚ_p(ζ_{p^∞})} →+* 𝒪_{F₀} / (t₀)`.** -/
def cycTiltQuotHom : ValRing (valQpCycRaw p) →+* F0ModT0 p where
  toFun := cycTiltQuotHomFun p
  map_zero' := by
    rw [cycTiltQuotHomFun_eq_layer p 0 0 (zero_mem _)]
    exact cycTiltLayerFun_zero p 0
  map_one' := by
    rw [cycTiltQuotHomFun_eq_layer p 1 0 (one_mem _)]
    exact cycTiltLayerFun_one p 0
  map_add' x y := by
    obtain ⟨m₁, hm₁⟩ := (mem_QpCycSubfield_iff p x.1.1).mp x.1.2
    obtain ⟨m₂, hm₂⟩ := (mem_QpCycSubfield_iff p y.1.1).mp y.1.2
    let n := max m₁ m₂
    have hnx : x.1.1 ∈ QpCycLayer p n := QpCycLayer_mono p (le_max_left m₁ m₂) hm₁
    have hny : y.1.1 ∈ QpCycLayer p n := QpCycLayer_mono p (le_max_right m₁ m₂) hm₂
    rw [cycTiltQuotHomFun_eq_layer p x n hnx, cycTiltQuotHomFun_eq_layer p y n hny,
      cycTiltQuotHomFun_eq_layer p (x + y) n (add_mem hnx hny)]
    exact cycTiltLayerFun_add p n x y hnx hny
  map_mul' x y := by
    obtain ⟨m₁, hm₁⟩ := (mem_QpCycSubfield_iff p x.1.1).mp x.1.2
    obtain ⟨m₂, hm₂⟩ := (mem_QpCycSubfield_iff p y.1.1).mp y.1.2
    let n := max m₁ m₂
    have hnx : x.1.1 ∈ QpCycLayer p n := QpCycLayer_mono p (le_max_left m₁ m₂) hm₁
    have hny : y.1.1 ∈ QpCycLayer p n := QpCycLayer_mono p (le_max_right m₁ m₂) hm₂
    rw [cycTiltQuotHomFun_eq_layer p x n hnx, cycTiltQuotHomFun_eq_layer p y n hny,
      cycTiltQuotHomFun_eq_layer p (x * y) n (mul_mem hnx hny)]
    exact cycTiltLayerFun_mul p n x y hnx hny

/-- Exact kernel: `RingHom.ker (cycTiltQuotHom p) = Ideal.span {pi1ValRing p}`. -/
theorem ker_cycTiltQuotHom :
    RingHom.ker (cycTiltQuotHom p) =
      Ideal.span ({pi1ValRing p} : Set (ValRing (valQpCycRaw p))) := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, pi1ValRing_dvd_iff]
  obtain ⟨n, hn⟩ := (mem_QpCycSubfield_iff p x.1.1).mp x.1.2
  change cycTiltQuotHomFun p x = 0 ↔ _
  rw [cycTiltQuotHomFun_eq_layer p x n hn]
  exact cycTiltLayerFun_eq_zero_iff p n x hn

/-- Surjectivity of `cycTiltQuotHom : 𝒪_{ℚ_p(ζ_{p^∞})} →+* 𝒪_{F₀} / (t₀)`. -/
theorem surjective_cycTiltQuotHom : Function.Surjective (cycTiltQuotHom p) := by
  intro q
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨n, f, rfl⟩ := exists_embPowerSeriesToValRing p y
  let g : PowerSeries (ZMod p) := (PowerSeries.trunc (p ^ n) f : PowerSeries (ZMod p))
  have hdvd : PowerSeries.X ^ (p ^ n) ∣ f - g := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub]
    change PowerSeries.coeff j f -
      PowerSeries.coeff j ((PowerSeries.trunc (p ^ n) f : Polynomial (ZMod p)) :
        PowerSeries (ZMod p)) = 0
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [hj]
  obtain ⟨r, hr⟩ := hdvd
  have hf_eq : f = g + PowerSeries.X ^ (p ^ n) * r := by rw [← hr, add_sub_cancel]
  have hg_sum : g = ∑ i : Fin (p ^ n),
      PowerSeries.C (PowerSeries.coeff i.val f) * PowerSeries.X ^ i.val := by
    apply PowerSeries.ext
    intro j
    rw [map_sum]
    change PowerSeries.coeff j ((PowerSeries.trunc (p ^ n) f : Polynomial (ZMod p)) :
      PowerSeries (ZMod p)) = _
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
  let cZ : Fin (p ^ n) → ℤ_[p] := fun i => ((PowerSeries.coeff i.val f).val : ℤ_[p])
  let S : CycLayerRing p n :=
    ∑ i : Fin (p ^ n), padicIntToCycLayerRing p n (cZ i) * (cycPiLayerRing p n) ^ i.val
  refine ⟨S.1, ?_⟩
  change cycTiltQuotHomFun p S.1 = mkF0ModT0 p (embPowerSeriesToValRing p n f)
  rw [cycTiltQuotHomFun_eq_layer p S.1 n S.2, cycTiltLayerFun_polySum p n cZ]
  rw [hf_eq, map_add, map_add, map_mul, map_mul, map_pow, map_pow,
    embPowerSeriesToValRing_X, mkF0ModT0_t0Root_pow_eq_zero p le_rfl, zero_mul, add_zero,
    hg_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, embPowerSeriesToValRing_C, embPowerSeriesToValRing_X]
  congr 1
  change zmodToF0ModT0 p (PadicInt.toZMod (((PowerSeries.coeff i.val f).val : ℤ_[p]))) =
    zmodToF0ModT0 p (PowerSeries.coeff i.val f)
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- **Fontaine–Wintenberger Mod-`(ζ_p - 1)` Isomorphism (for EVERY prime `p ≥ 2`):**
`𝒪_{ℚ_p(ζ_{p^∞})} / (ζ_p - 1) ≃+* 𝒪_{𝔽_p((t))^{1/p^∞}} / (t₀)`. -/
def fontaine_cyc_mod_pi1_equiv : QpCycModPi1 p ≃+* F0ModT0 p :=
  let e1 : QpCycModPi1 p ≃+* (ValRing (valQpCycRaw p) ⧸ RingHom.ker (cycTiltQuotHom p)) :=
    Ideal.quotEquivOfEq (ker_cycTiltQuotHom p).symm
  let e2 : (ValRing (valQpCycRaw p) ⧸ RingHom.ker (cycTiltQuotHom p)) ≃+* F0ModT0 p :=
    RingHom.quotientKerEquivOfSurjective (surjective_cycTiltQuotHom p)
  e1.trans e2

/-- **Fontaine–Wintenberger Inverse-Limit Isomorphism (mod `ζ_p - 1`):**
`varprojlim_{x ↦ x^p} (𝒪_{ℚ_p(ζ_{p^∞})} / (ζ_p - 1)) ≃+* varprojlim_{x ↦ x^p} (𝒪_{F₀} / (t₀))`. -/
def fontaine_cyc_perfLimit_pi1_equiv :
    PerfLimit p (QpCycModPi1 p) ≃+* PerfLimit p (F0ModT0 p) :=
  PerfLimit.equivOfRingEquiv (fontaine_cyc_mod_pi1_equiv p)

/-- Canonical reduction homomorphism `𝒪_{ℚ_p(ζ_{p^∞})} / (p) →+* 𝒪_{ℚ_p(ζ_{p^∞})} / (ζ_p - 1)`. -/
def cycModPToModPi1 : QpCycModP p →+* QpCycModPi1 p :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_iff_mem _ |>.mpr (pCycValRing_mem_span_pi1 p))

/-- **Scholze's Frobenius-Lifting Congruence:**
If `a ≡ b (mod ζ_p - 1)` in `𝒪_{ℚ_p(ζ_{p^∞})}`, then `a^p ≡ b^p (mod p)` (valid for ALL `p ≥ 2`). -/
theorem pow_p_sub_mem_span_p_of_sub_mem_span_pi1 {a b : ValRing (valQpCycRaw p)}
    (hab : a - b ∈ Ideal.span ({pi1ValRing p} : Set (ValRing (valQpCycRaw p)))) :
    a ^ p - b ^ p ∈ Ideal.span ({pCycValRing p} : Set (ValRing (valQpCycRaw p))) := by
  let J : Ideal (ValRing (valQpCycRaw p)) :=
    Ideal.span ({pCycValRing p} : Set (ValRing (valQpCycRaw p)))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hab
  have ha_eq : a = b + pi1ValRing p * r := by
    rw [← hr]; ring
  have hsub_eq : a ^ p - b ^ p =
      ∑ k ∈ Finset.range p, b ^ k * (pi1ValRing p * r) ^ (p - k) * (Nat.choose p k : _) := by
    rw [ha_eq, add_pow, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
  rw [hsub_eq]
  refine Ideal.sum_mem J fun k hk => ?_
  have hk_lt : k < p := Finset.mem_range.mp hk
  by_cases hk0 : k = 0
  · subst hk0
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      mul_pow]
    exact Ideal.mul_mem_right (r ^ p) J (pi1ValRing_pow_p_mem_span_p p)
  · obtain ⟨m, hm⟩ := hp.out.dvd_choose_self hk0 hk_lt
    have hch_mem : (Nat.choose p k : ValRing (valQpCycRaw p)) ∈ J := by
      have hcast : (Nat.choose p k : ValRing (valQpCycRaw p)) =
          pCycValRing p * (m : ValRing (valQpCycRaw p)) := by
        apply Subtype.ext
        change (Nat.choose p k : QpCycRaw p) = (p : QpCycRaw p) * (m : QpCycRaw p)
        rw [hm, Nat.cast_mul]
      rw [hcast]
      exact Ideal.mul_mem_right _ J (Ideal.subset_span rfl)
    exact Ideal.mul_mem_left J _ hch_mem

/-- **Unconditional Mod-`(p)` ↔ Mod-`(ζ_p - 1)` Perfect-Limit Isomorphism**
(Scholze *Perfectoid Spaces* Lem. 3.4(iii)):
`varprojlim_{x ↦ x^p} (𝒪_{ℚ_p(ζ_{p^∞})} / (p)) ≃+* varprojlim_{x ↦ x^p} (𝒪_{ℚ_p(ζ_{p^∞})} / (ζ_p - 1))`. -/
def perfLimit_mod_p_equiv_mod_pi1 :
    PerfLimit p (QpCycModP p) ≃+* PerfLimit p (QpCycModPi1 p) := by
  let Φ : PerfLimit p (QpCycModP p) →+* PerfLimit p (QpCycModPi1 p) :=
    PerfLimit.map (cycModPToModPi1 p)
  have hfactor : ∀ a : ValRing (valQpCycRaw p),
      cycModPToModPi1 p (mkQpCycModP p a) = mkQpCycModPi1 p a := fun _ => rfl
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · -- Injective
      intro x y hxy
      ext n
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.seq (n + 1))
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.seq (n + 1))
      have hseq1 : cycModPToModPi1 p (x.seq (n + 1)) = cycModPToModPi1 p (y.seq (n + 1)) :=
        congrArg (fun z : PerfLimit p (QpCycModPi1 p) => z.seq (n + 1)) hxy
      rw [← ha, ← hb] at hseq1
      have hpi1 : mkQpCycModPi1 p (a - b) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact hseq1
      have hab : a - b ∈ Ideal.span ({pi1ValRing p} : Set (ValRing (valQpCycRaw p))) :=
        Ideal.Quotient.eq_zero_iff_mem.mp hpi1
      have hpow_p : a ^ p - b ^ p ∈ Ideal.span ({pCycValRing p} : Set (ValRing (valQpCycRaw p))) :=
        pow_p_sub_mem_span_p_of_sub_mem_span_pi1 p hab
      have hmkP : mkQpCycModP p (a ^ p) = mkQpCycModP p (b ^ p) :=
        sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hpow_p)
      rw [← x.compat n, ← y.compat n, ← ha, ← hb]
      change (mkQpCycModP p a) ^ p = (mkQpCycModP p b) ^ p
      rw [← map_pow, ← map_pow]
      exact hmkP
    · -- Surjective
      intro y
      let lift : ℕ → ValRing (valQpCycRaw p) :=
        fun n => Classical.choose (Ideal.Quotient.mk_surjective (y.seq n))
      have hlift : ∀ n : ℕ, mkQpCycModPi1 p (lift n) = y.seq n :=
        fun n => Classical.choose_spec (Ideal.Quotient.mk_surjective (y.seq n))
      let x : PerfLimit p (QpCycModP p) :=
        { seq := fun n => mkQpCycModP p ((lift (n + 1)) ^ p)
          compat := fun n => by
            rw [← map_pow]
            apply sub_eq_zero.mp
            rw [← map_sub]
            refine Ideal.Quotient.eq_zero_iff_mem.mpr
              (pow_p_sub_mem_span_p_of_sub_mem_span_pi1 p ?_)
            refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
            change mkQpCycModPi1 p ((lift (n + 2)) ^ p - lift (n + 1)) = 0
            rw [map_sub, map_pow, hlift (n + 2), hlift (n + 1), y.compat (n + 1), sub_self] }
      refine ⟨x, ?_⟩
      ext n
      change cycModPToModPi1 p (mkQpCycModP p ((lift (n + 1)) ^ p)) = y.seq n
      rw [hfactor, map_pow, hlift (n + 1), y.compat n]
  exact RingEquiv.ofBijective Φ hΦ_bij

/-- **Full Fontaine–Wintenberger Perfectoid Tilt Isomorphism for `ℚ_p(ζ_{p^∞})` (mod `p`):**
`varprojlim_{x ↦ x^p} (𝒪_{ℚ_p(ζ_{p^∞})} / (p)) ≃+* varprojlim_{x ↦ x^p} (𝒪_{𝔽_p((t))^{1/p^∞}} / (t₀))`. -/
def fontaine_cyc_perfLimit_mod_p_equiv :
    PerfLimit p (QpCycModP p) ≃+* PerfLimit p (F0ModT0 p) :=
  (perfLimit_mod_p_equiv_mod_pi1 p).trans (fontaine_cyc_perfLimit_pi1_equiv p)

/-- **Direct Tilting Isomorphism Between Cyclotomic & Kummer Perfectoid Fields:**
`varprojlim_{x ↦ x^p} (𝒪_{ℚ_p(ζ_{p^∞})} / (p)) ≃+* varprojlim_{x ↦ x^p} (𝒪_{ℚ_p(p^{1/p^∞})} / (p))`. -/
def fontaine_cyc_perfLimit_equiv_kummer :
    PerfLimit p (QpCycModP p) ≃+* PerfLimit p (QpModP p) :=
  (fontaine_cyc_perfLimit_mod_p_equiv p).trans (fontaine_tilt_perfLimit_equiv p).symm

end FontaineWintenbergerTilt

/-! ## Part 5: Universe-Lift Theory Invariance & Kartas Cyclotomic Transfer (`Kartas *ANT* 2024 Cor. A(a)`) -/

section KartasCyclotomicTransfer

/-- Canonical `LvalPure`-isomorphism `QpCyc.{u} p ≃[LvalPure] QpCycRaw p`. -/
def uliftQpCycLvalPureEquiv (p : ℕ) [Fact p.Prime] :
    @FirstOrder.Language.Equiv LvalPure (QpCyc.{u} p) (QpCycRaw p)
      (lvalPureStructure (valQpCyc.{u} p)) (lvalPureStructure (valQpCycRaw p)) :=
  letI := lvalPureStructure (valQpCyc.{u} p)
  letI := lvalPureStructure (valQpCycRaw p)
  { toEquiv := Equiv.ulift
    map_fun' := by
      intro n fn x
      cases fn <;> rfl
    map_rel' := by
      intro n r x
      cases r; rfl }

/-- Complete `LvalPure`-theory invariance of `QpCyc.{u} p` across universes. -/
theorem completeTheory_QpCyc_eq_raw (p : ℕ) [Fact p.Prime] :
    (letI := lvalPureStructure (valQpCyc.{u} p); LvalPure.completeTheory (QpCyc.{u} p)) =
    (letI := lvalPureStructure (valQpCycRaw p); LvalPure.completeTheory (QpCycRaw p)) := by
  let _ := lvalPureStructure (valQpCyc.{u} p)
  let _ := lvalPureStructure (valQpCycRaw p)
  ext φ
  exact FirstOrder.Language.StrongHomClass.realize_sentence (uliftQpCycLvalPureEquiv.{u} p) φ

/-- **Isolated Published External Theorem (Kartas *ANT* 2024 Cor. A(a); Jahnke–Kartas *JAMS* 2025
Thm. 6.2.3):** Mixed-to-equal-characteristic effective syntactic tilting reduction from
`Th_{ℒ_val^pure}(ℚ_p(ζ_{p^∞}))` to `Th_{ℒ_val}(𝔽_p((t))^{1/p^∞}, t)` relative to the explicit
computable Gödel encodings `PerfectoidTilting.encLvalPure` and `PerfectoidTilting.encLval`.

All underlying algebraic, cyclotomic-Eisenstein, valuative, Henselian, residue-field,
Fontaine–Wintenberger tilting-ring-isomorphism (`fontaine_cyc_mod_pi1_equiv`,
`perfLimit_mod_p_equiv_mod_pi1`, `fontaine_cyc_perfLimit_mod_p_equiv`,
`fontaine_cyc_perfLimit_equiv_kummer`), Gödel-encoding, and computability-transfer infrastructure
is proved **100% unconditionally** in Parts 1–4 above and in `ExternalLit.PerfectoidTilting`. -/
structure KartasCyclotomicTransferHypothesis (p : ℕ) [Fact p.Prime] : Prop where
  exists_computable_reduction :
    ∃ f : ℕ → ℕ, Computable f ∧
      ∀ n : ℕ,
        (∃ φ : LvalPure.Sentence, encLvalPure φ = n ∧
          φ ∈ (letI := lvalPureStructure (valQpCycRaw p); LvalPure.completeTheory (QpCycRaw p))) ↔
        (∃ ψ : Lval.Sentence, encLval ψ = f n ∧
          ψ ∈ (letI := lvalStructureOfSubring (ValRing (valF0Raw p)) (t0Raw p);
            Lval.completeTheory (F0PerfRaw p)))

/-- **Decidability Transfer for `ℚ_p(ζ_{p^∞})` (Universe-Polymorphic):**
Transfers decidability of `Th_{ℒ_val}(F0Perf.{u} p, t₀)` (relative to `encLval`) to decidability
of `Th_{ℒ_val^pure}(QpCyc.{u} p)` (relative to `encLvalPure`) via `KartasCyclotomicTransferHypothesis p`. -/
theorem decidable_QpCyc_of_decidable_F0 (p : ℕ) [Fact p.Prime]
    (hK : KartasCyclotomicTransferHypothesis p)
    (hdec : IsDecidableTheory encLval
      (letI := lvalStructureOfSubring (ValRing (valF0.{u} p)) (t0Perf.{u} p)
       Lval.completeTheory (F0Perf.{u} p))) :
    IsDecidableTheory encLvalPure
      (letI := lvalPureStructure (valQpCyc.{u} p)
       LvalPure.completeTheory (QpCyc.{u} p)) := by
  rw [completeTheory_QpCyc_eq_raw.{u} p]
  rw [completeTheory_F0Perf_eq_raw.{u} p] at hdec
  obtain ⟨f, hf, hred⟩ := hK.exists_computable_reduction
  exact decidable_of_computable_code_reduction encLvalPure encLval _ _ f hf hred hdec

/-- **Discharge of `ExternalLiterature.KartasTiltingReduction.{u} p` for `ℚ_p(ζ_{p^∞})`:**
Shows that the genuine cyclotomic perfectoid field `QpCyc.{u} p` satisfies the exact same
`KartasTiltingReduction.{u} p` interface as the Kummer perfectoid field `QpPerf.{u} p`. -/
def kartasCyclotomicTiltingReduction (p : ℕ) [Fact p.Prime]
    (hK : KartasCyclotomicTransferHypothesis p) :
    KartasTiltingReduction.{u} p where
  QpPerf := QpCyc.{u} p
  valQp := valQpCyc.{u} p
  valQp_p_pos := valQpCyc_p_pos.{u} p
  valQp_p_lt_one := valQpCyc_p_lt_one.{u} p
  resField_Qp := resField_QpCyc_equiv.{u} p
  F₀ := F0Perf.{u} p
  valF₀ := valF0.{u} p
  t₀ := t0Perf.{u} p
  valF₀_t_pos := valF0_t0_pos.{u} p
  valF₀_t_lt_one := valF0_t0_lt_one.{u} p
  resField_F0 := resField_F0Perf_equiv.{u} p
  encLval := encLval
  encLvalPure := encLvalPure
  decidable_QpPerf_of_decidable_F0 := decidable_QpCyc_of_decidable_F0.{u} p hK

end KartasCyclotomicTransfer

end MVLean.Research.PerfectHullMonograph.ExternalLit.CyclotomicTilting