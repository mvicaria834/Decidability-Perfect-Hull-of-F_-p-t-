/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.PerfectHullMonograph.ExternalLiterature
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# Berkovich Type-II Valuations, Residue Curves, Discs, and Annulus Circles (Berkovich 1990; BPR §5)

This module proves and instantiates `BerkovichTypeII.{u} p` from
`MVLean.Research.PerfectHullMonograph.ExternalLiterature` with zero `sorry` and zero custom axioms:

1. **Polynomial and rational-function Gauss valuations (`polyGaussVal`, `gaussVal`)**:
   For any rank-1 valued field `(L, v : Valuation L ℝ≥0)` and radius `r > 0`, constructs the Gauss
   valuation `gaussVal v r : Valuation (RatFunc L) ℝ≥0` extending `v` with `gaussVal v r X = r`,
   proving Gauss's multiplicativity lemma via minimal attaining indices.
2. **Residue curve identification `C_η ≅ ℙ¹_k` (`resFieldGaussEquivRatFunc`)**:
   Constructs the explicit `ResField v`-algebra isomorphism `ResField (gaussVal v 1) ≃ₐ[ResField v]
   RatFunc (ResField v)` and proves that `ResField v` is relatively algebraically closed in
   `RatFunc (ResField v)`.
3. **Vanishing order at tangent direction `ζ_D = 0` (`ordAtZero`) and degree bound**:
   Defines `ordAtZero : RatFunc k → WithTop ℤ` via trailing degrees and proves
   `ordAtZero f ≤ [k(X) : k(f)]` for every nonconstant `f ∈ RatFunc k` (via irreducibility of
   `P(T) - f · Q(T)` over `k(f)`), plus `funcDeg L h ≤ N` for polynomials and Laurent polynomials.
4. **Open residue disc type-II data (`mkBerkovichDiscDataOfPoly`)**:
   Constructs genuine `BerkovichDiscData.{u} v N` for any nonzero polynomial `P ∈ L[X]` of degree
   `≤ N`, proving the Gauss valuation supremum identity and Taylor vanishing-order lower bound.
5. **Finite algebraic radius extensions & circle type-II points (`mkBerkovichCircleDataOfLaurent`)**:
   For any complete rank-1 nontrivially valued field `(L, v)` and rational radius
   `γ ∈ addValDivHull v`, builds a genuine finite extension `(L', v')` (via `spectralNorm` inside
   `AlgebraicClosure L`) containing `radiusElem` with `v' radiusElem = exp(-γ)`, and constructs
   `BerkovichCircleData.{u} v a N γ` with exact Laurent polynomial reduction `red_eq_laurentPoly`.
6. **Top-level instance (`berkovichTypeII`)**:
   Instantiates `BerkovichTypeII.{u} p` for every prime `p`.
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph.ExternalLit.Berkovich

open MVLean.Research.PerfectHullMonograph
open MVLean.Algebra.ValuedFields
open Polynomial
open scoped NNReal

universe u v

/-! ### Section 1: Polynomial and Rational-Function Gauss Valuations -/

section GaussValuation

variable {L : Type u} [Field L] (v : Valuation L ℝ≥0)

/-- Gauss norm of a polynomial `P ∈ L[X]` at radius `r : ℝ≥0`:
`polyGaussVal v r P = sup_{i ∈ P.support} v(P.coeff i) * r^i` (and `0` if `P = 0`). -/
def polyGaussVal (r : ℝ≥0) (P : Polynomial L) : ℝ≥0 :=
  open Classical in
  if h : P.support.Nonempty then
    P.support.sup' h (fun i => v (P.coeff i) * r ^ i)
  else 0

lemma polyGaussVal_zero (r : ℝ≥0) : polyGaussVal v r 0 = 0 := by
  simp [polyGaussVal]

lemma polyGaussVal_C (r : ℝ≥0) (c : L) : polyGaussVal v r (Polynomial.C c) = v c := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [polyGaussVal]
  · have hsupp : (Polynomial.C c).support = {0} := Polynomial.support_C hc
    have hne : (Polynomial.C c).support.Nonempty := by rw [hsupp]; exact Finset.singleton_nonempty 0
    simp only [polyGaussVal, hne, ↓reduceDIte]
    have h1 : (Polynomial.C c).support.sup' hne (fun i => v ((Polynomial.C c).coeff i) * r ^ i) =
        ({0} : Finset ℕ).sup' (Finset.singleton_nonempty 0) (fun i => v ((Polynomial.C c).coeff i) * r ^ i) := by
      congr 1
    rw [h1, Finset.sup'_singleton]
    simp

lemma polyGaussVal_one (r : ℝ≥0) : polyGaussVal v r 1 = 1 := by
  simpa using polyGaussVal_C v r 1

lemma le_polyGaussVal (r : ℝ≥0) (P : Polynomial L) (i : ℕ) :
    v (P.coeff i) * r ^ i ≤ polyGaussVal v r P := by
  classical
  by_cases hi : i ∈ P.support
  · have hne : P.support.Nonempty := ⟨i, hi⟩
    simp only [polyGaussVal, hne, ↓reduceDIte]
    exact Finset.le_sup' (fun j => v (P.coeff j) * r ^ j) hi
  · rw [Polynomial.notMem_support_iff.mp hi, map_zero, zero_mul]
    exact zero_le

lemma polyGaussVal_le_iff (r : ℝ≥0) (P : Polynomial L) (c : ℝ≥0) :
    polyGaussVal v r P ≤ c ↔ ∀ i : ℕ, v (P.coeff i) * r ^ i ≤ c := by
  classical
  constructor
  · intro h i; exact le_trans (le_polyGaussVal v r P i) h
  · intro h
    by_cases hne : P.support.Nonempty
    · simp only [polyGaussVal, hne, ↓reduceDIte, Finset.sup'_le_iff]
      intro i _; exact h i
    · simp [polyGaussVal, hne]

lemma polyGaussVal_eq_zero_iff {r : ℝ≥0} (hr : 0 < r) (P : Polynomial L) :
    polyGaussVal v r P = 0 ↔ P = 0 := by
  classical
  constructor
  · intro h
    ext i
    have hle := le_polyGaussVal v r P i
    rw [h, nonpos_iff_eq_zero, mul_eq_zero] at hle
    rcases hle with hv0 | hr0
    · exact v.zero_iff.mp hv0
    · exact (pow_ne_zero i hr.ne' hr0).elim
  · intro h; subst h; exact polyGaussVal_zero v r

lemma polyGaussVal_pos {r : ℝ≥0} (hr : 0 < r) {P : Polynomial L} (hP : P ≠ 0) :
    0 < polyGaussVal v r P :=
  pos_iff_ne_zero.mpr ((polyGaussVal_eq_zero_iff v hr P).not.mpr hP)

lemma exists_attaining_polyGaussVal {r : ℝ≥0} {P : Polynomial L} (hP : P ≠ 0) :
    ∃ i ∈ P.support, v (P.coeff i) * r ^ i = polyGaussVal v r P := by
  classical
  have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hne (fun j => v (P.coeff j) * r ^ j)
  exact ⟨i, hi, by simpa [polyGaussVal, hne] using heq.symm⟩

lemma polyGaussVal_add_le (r : ℝ≥0) (P Q : Polynomial L) :
    polyGaussVal v r (P + Q) ≤ max (polyGaussVal v r P) (polyGaussVal v r Q) := by
  rw [polyGaussVal_le_iff]
  intro i
  rw [Polynomial.coeff_add]
  calc v (P.coeff i + Q.coeff i) * r ^ i
      ≤ max (v (P.coeff i)) (v (Q.coeff i)) * r ^ i :=
        mul_le_mul_of_nonneg_right (v.map_add _ _) zero_le
    _ = max (v (P.coeff i) * r ^ i) (v (Q.coeff i) * r ^ i) := by
        rcases le_total (v (P.coeff i)) (v (Q.coeff i)) with h | h
        · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_right h zero_le)]
        · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_right h zero_le)]
    _ ≤ max (polyGaussVal v r P) (polyGaussVal v r Q) :=
        max_le_max (le_polyGaussVal v r P i) (le_polyGaussVal v r Q i)

/-- **Gauss's Lemma** for `polyGaussVal v r`: multiplicativity for any `r > 0`. -/
theorem polyGaussVal_mul {r : ℝ≥0} (hr : 0 < r) (P Q : Polynomial L) :
    polyGaussVal v r (P * Q) = polyGaussVal v r P * polyGaussVal v r Q := by
  classical
  by_cases hP : P = 0
  · subst hP; simp [polyGaussVal_zero]
  by_cases hQ : Q = 0
  · subst hQ; simp [polyGaussVal_zero]
  apply le_antisymm
  · rw [polyGaussVal_le_iff]
    intro k
    rw [Polynomial.coeff_mul]
    have hsum : v (∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * Q.coeff x.2) * r ^ k ≤
        polyGaussVal v r P * polyGaussVal v r Q := by
      have hterm : ∀ x ∈ Finset.antidiagonal k,
          v (P.coeff x.1 * Q.coeff x.2) * r ^ k ≤ polyGaussVal v r P * polyGaussVal v r Q := by
        intro x hx
        have hadd : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
        rw [map_mul, ← hadd, pow_add]
        calc v (P.coeff x.1) * v (Q.coeff x.2) * (r ^ x.1 * r ^ x.2)
            = (v (P.coeff x.1) * r ^ x.1) * (v (Q.coeff x.2) * r ^ x.2) := by ring
          _ ≤ polyGaussVal v r P * polyGaussVal v r Q :=
            mul_le_mul' (le_polyGaussVal v r P x.1) (le_polyGaussVal v r Q x.2)
      -- Nonarchimedean finset sum bound.
      have hv_sum : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → L) (B : ℝ≥0),
          (∀ x ∈ s, v (f x) ≤ B) → v (∑ x ∈ s, f x) ≤ B := by
        intro s f B hB
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact le_trans (v.map_add _ _)
            (max_le (hB a (Finset.mem_insert_self a s)) (ih fun x hx => hB x (Finset.mem_insert_of_mem hx)))
      have hrk_pos : 0 < r ^ k := pow_pos hr k
      have hle_div : v (∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * Q.coeff x.2) ≤
          polyGaussVal v r P * polyGaussVal v r Q / r ^ k := by
        apply hv_sum
        intro x hx
        rw [le_div_iff₀ hrk_pos]
        exact hterm x hx
      exact (le_div_iff₀ hrk_pos).mp hle_div
    exact hsum
  · -- Lower bound via minimal attaining indices i₀ of P and j₀ of Q!
    let SP : Finset ℕ := P.support.filter (fun i => v (P.coeff i) * r ^ i = polyGaussVal v r P)
    let SQ : Finset ℕ := Q.support.filter (fun j => v (Q.coeff j) * r ^ j = polyGaussVal v r Q)
    have hSP : SP.Nonempty := by
      obtain ⟨i, hi, heq⟩ := exists_attaining_polyGaussVal v hP
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq⟩⟩
    have hSQ : SQ.Nonempty := by
      obtain ⟨j, hj, heq⟩ := exists_attaining_polyGaussVal v hQ
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, heq⟩⟩
    let i₀ := SP.min' hSP
    let j₀ := SQ.min' hSQ
    have hi₀ : v (P.coeff i₀) * r ^ i₀ = polyGaussVal v r P :=
      (Finset.mem_filter.mp (Finset.min'_mem SP hSP)).2
    have hj₀ : v (Q.coeff j₀) * r ^ j₀ = polyGaussVal v r Q :=
      (Finset.mem_filter.mp (Finset.min'_mem SQ hSQ)).2
    have hi₀_lt : ∀ i < i₀, v (P.coeff i) * r ^ i < polyGaussVal v r P := by
      intro i hi
      refine lt_of_le_of_ne (le_polyGaussVal v r P i) (fun heq => ?_)
      have hi_supp : i ∈ P.support := by
        rw [Polynomial.mem_support_iff]
        intro h0
        rw [h0, map_zero, zero_mul] at heq
        exact (polyGaussVal_pos v hr hP).ne' heq.symm
      have hiSP : i ∈ SP := Finset.mem_filter.mpr ⟨hi_supp, heq⟩
      exact not_le_of_gt hi (Finset.min'_le SP i hiSP)
    have hj₀_lt : ∀ j < j₀, v (Q.coeff j) * r ^ j < polyGaussVal v r Q := by
      intro j hj
      refine lt_of_le_of_ne (le_polyGaussVal v r Q j) (fun heq => ?_)
      have hj_supp : j ∈ Q.support := by
        rw [Polynomial.mem_support_iff]
        intro h0
        rw [h0, map_zero, zero_mul] at heq
        exact (polyGaussVal_pos v hr hQ).ne' heq.symm
      have hjSQ : j ∈ SQ := Finset.mem_filter.mpr ⟨hj_supp, heq⟩
      exact not_le_of_gt hj (Finset.min'_le SQ j hjSQ)
    -- At k = i₀ + j₀, the (i₀, j₀) term strictly dominates all other terms in the antidiagonal!
    have hdom : v ((P * Q).coeff (i₀ + j₀)) * r ^ (i₀ + j₀) = polyGaussVal v r P * polyGaussVal v r Q := by
      rw [Polynomial.coeff_mul]
      have hmem : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) := Finset.mem_antidiagonal.mpr rfl
      rw [← Finset.add_sum_erase _ _ hmem]
      let main := P.coeff i₀ * Q.coeff j₀
      let rest := ∑ x ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀), P.coeff x.1 * Q.coeff x.2
      have hmain : v main * r ^ (i₀ + j₀) = polyGaussVal v r P * polyGaussVal v r Q := by
        simp only [main, map_mul, pow_add]
        calc v (P.coeff i₀) * v (Q.coeff j₀) * (r ^ i₀ * r ^ j₀)
            = (v (P.coeff i₀) * r ^ i₀) * (v (Q.coeff j₀) * r ^ j₀) := by ring
          _ = polyGaussVal v r P * polyGaussVal v r Q := by rw [hi₀, hj₀]
      have hrest_lt : v rest < v main := by
        have hv_sum_lt : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → L) (B : ℝ≥0), 0 < B →
            (∀ x ∈ s, v (f x) < B) → v (∑ x ∈ s, f x) < B := by
          intro s f B hB hf
          induction s using Finset.induction_on with
          | empty => simpa using hB
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha]
            exact lt_of_le_of_lt (v.map_add _ _)
              (max_lt (hf a (Finset.mem_insert_self a s)) (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))
        have hmain_pos : 0 < v main := by
          have hpos : 0 < polyGaussVal v r P * polyGaussVal v r Q :=
            mul_pos (polyGaussVal_pos v hr hP) (polyGaussVal_pos v hr hQ)
          rw [← hmain] at hpos
          exact pos_of_mul_pos_left hpos zero_le
        apply hv_sum_lt _ _ _ hmain_pos
        intro x hx
        have hne : x ≠ (i₀, j₀) := Finset.ne_of_mem_erase hx
        have hsum_eq : x.1 + x.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
        have hhr_pos : 0 < r ^ (i₀ + j₀) := pow_pos hr _
        suffices hmul : v (P.coeff x.1 * Q.coeff x.2) * r ^ (i₀ + j₀) <
            polyGaussVal v r P * polyGaussVal v r Q by
          rw [← hmain] at hmul
          exact lt_of_mul_lt_mul_right hmul zero_le
        rw [map_mul, ← hsum_eq, pow_add]
        have hre : v (P.coeff x.1) * v (Q.coeff x.2) * (r ^ x.1 * r ^ x.2) =
            (v (P.coeff x.1) * r ^ x.1) * (v (Q.coeff x.2) * r ^ x.2) := by ring
        rw [hre]
        by_cases h1 : x.1 < i₀
        · calc (v (P.coeff x.1) * r ^ x.1) * (v (Q.coeff x.2) * r ^ x.2)
              ≤ (v (P.coeff x.1) * r ^ x.1) * polyGaussVal v r Q :=
                mul_le_mul' le_rfl (le_polyGaussVal v r Q x.2)
            _ < polyGaussVal v r P * polyGaussVal v r Q :=
                mul_lt_mul_of_pos_right (hi₀_lt x.1 h1) (polyGaussVal_pos v hr hQ)
        · have h2 : x.2 < j₀ := by
            by_contra hge
            have h1' : i₀ ≤ x.1 := not_lt.mp h1
            have h2' : j₀ ≤ x.2 := not_lt.mp hge
            have : x.1 = i₀ ∧ x.2 = j₀ := by omega
            exact hne (Prod.ext this.1 this.2)
          calc (v (P.coeff x.1) * r ^ x.1) * (v (Q.coeff x.2) * r ^ x.2)
              ≤ polyGaussVal v r P * (v (Q.coeff x.2) * r ^ x.2) :=
                mul_le_mul' (le_polyGaussVal v r P x.1) le_rfl
            _ < polyGaussVal v r P * polyGaussVal v r Q :=
                mul_lt_mul_of_pos_left (hj₀_lt x.2 h2) (polyGaussVal_pos v hr hP)
      rw [v.map_add_eq_of_lt_left hrest_lt]
      exact hmain
    rw [← hdom]
    exact le_polyGaussVal v r (P * Q) (i₀ + j₀)

/-- The Gauss valuation `gaussVal v r : Valuation (RatFunc L) ℝ≥0` at any positive radius `r > 0`. -/
def gaussVal {r : ℝ≥0} (hr : 0 < r) : Valuation (RatFunc L) ℝ≥0 where
  toFun f := polyGaussVal v r f.num / polyGaussVal v r f.denom
  map_zero' := by simp [polyGaussVal_zero]
  map_one' := by simp [polyGaussVal_one]
  map_mul' f g := by
    by_cases hf : f = 0
    · subst hf; simp [polyGaussVal_zero]
    by_cases hg : g = 0
    · subst hg; simp [polyGaussVal_zero]
    have hnd := RatFunc.num_denom_mul f g
    have hval := congrArg (polyGaussVal v r) hnd
    rw [polyGaussVal_mul v hr, polyGaussVal_mul v hr, polyGaussVal_mul v hr, polyGaussVal_mul v hr] at hval
    have hfd : polyGaussVal v r f.denom ≠ 0 := (polyGaussVal_pos v hr f.denom_ne_zero).ne'
    have hgd : polyGaussVal v r g.denom ≠ 0 := (polyGaussVal_pos v hr g.denom_ne_zero).ne'
    have hfgd : polyGaussVal v r (f * g).denom ≠ 0 := (polyGaussVal_pos v hr (f * g).denom_ne_zero).ne'
    rw [div_mul_div_comm, div_eq_div_iff hfgd (mul_ne_zero hfd hgd)]
    exact hval
  map_add_le_max' f g := by
    have hnd := RatFunc.num_denom_add f g
    have hval := congrArg (polyGaussVal v r) hnd
    rw [polyGaussVal_mul v hr, polyGaussVal_mul v hr] at hval
    have hfd : 0 < polyGaussVal v r f.denom := polyGaussVal_pos v hr f.denom_ne_zero
    have hgd : 0 < polyGaussVal v r g.denom := polyGaussVal_pos v hr g.denom_ne_zero
    have hfgd : 0 < polyGaussVal v r (f + g).denom := polyGaussVal_pos v hr (f + g).denom_ne_zero
    rw [div_le_iff₀ hfgd]
    have hmul : polyGaussVal v r (f + g).num * (polyGaussVal v r f.denom * polyGaussVal v r g.denom) ≤
        max (polyGaussVal v r f.num / polyGaussVal v r f.denom)
            (polyGaussVal v r g.num / polyGaussVal v r g.denom) *
          polyGaussVal v r (f + g).denom * (polyGaussVal v r f.denom * polyGaussVal v r g.denom) := by
      rw [hval, polyGaussVal_mul v hr]
      calc polyGaussVal v r (f.num * g.denom + f.denom * g.num) * polyGaussVal v r (f + g).denom
          ≤ max (polyGaussVal v r (f.num * g.denom)) (polyGaussVal v r (f.denom * g.num)) *
              polyGaussVal v r (f + g).denom :=
            mul_le_mul_of_nonneg_right (polyGaussVal_add_le v r _ _) zero_le
        _ = max (polyGaussVal v r f.num * polyGaussVal v r g.denom)
                (polyGaussVal v r f.denom * polyGaussVal v r g.num) *
              polyGaussVal v r (f + g).denom := by
            rw [polyGaussVal_mul v hr, polyGaussVal_mul v hr]
        _ ≤ max (polyGaussVal v r f.num / polyGaussVal v r f.denom)
                (polyGaussVal v r g.num / polyGaussVal v r g.denom) *
              polyGaussVal v r (f + g).denom * (polyGaussVal v r f.denom * polyGaussVal v r g.denom) := by
            have h1 : polyGaussVal v r f.num * polyGaussVal v r g.denom * polyGaussVal v r (f + g).denom ≤
                max (polyGaussVal v r f.num / polyGaussVal v r f.denom)
                    (polyGaussVal v r g.num / polyGaussVal v r g.denom) *
                  polyGaussVal v r (f + g).denom * (polyGaussVal v r f.denom * polyGaussVal v r g.denom) := by
              have hle : polyGaussVal v r f.num / polyGaussVal v r f.denom ≤
                  max (polyGaussVal v r f.num / polyGaussVal v r f.denom)
                      (polyGaussVal v r g.num / polyGaussVal v r g.denom) := le_max_left _ _
              calc polyGaussVal v r f.num * polyGaussVal v r g.denom * polyGaussVal v r (f + g).denom
                  = (polyGaussVal v r f.num / polyGaussVal v r f.denom) *
                      polyGaussVal v r (f + g).denom * (polyGaussVal v r f.denom * polyGaussVal v r g.denom) := by
                    field_simp [hfd.ne']
                _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle zero_le) zero_le
            have h2 : polyGaussVal v r f.denom * polyGaussVal v r g.num * polyGaussVal v r (f + g).denom ≤
                max (polyGaussVal v r f.num / polyGaussVal v r f.denom)
                    (polyGaussVal v r g.num / polyGaussVal v r g.denom) *
                  polyGaussVal v r (f + g).denom * (polyGaussVal v r f.denom * polyGaussVal v r g.denom) := by
              have hle : polyGaussVal v r g.num / polyGaussVal v r g.denom ≤
                  max (polyGaussVal v r f.num / polyGaussVal v r f.denom)
                      (polyGaussVal v r g.num / polyGaussVal v r g.denom) := le_max_right _ _
              calc polyGaussVal v r f.denom * polyGaussVal v r g.num * polyGaussVal v r (f + g).denom
                  = (polyGaussVal v r g.num / polyGaussVal v r g.denom) *
                      polyGaussVal v r (f + g).denom * (polyGaussVal v r f.denom * polyGaussVal v r g.denom) := by
                    field_simp [hgd.ne']
                _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle zero_le) zero_le
            rcases le_total (polyGaussVal v r f.num * polyGaussVal v r g.denom)
                (polyGaussVal v r f.denom * polyGaussVal v r g.num) with h | h
            · rw [max_eq_right h]; exact h2
            · rw [max_eq_left h]; exact h1
    exact le_of_mul_le_mul_right hmul (mul_pos hfd hgd)

lemma gaussVal_algebraMap_poly {r : ℝ≥0} (hr : 0 < r) (P : Polynomial L) :
    gaussVal v hr (algebraMap (Polynomial L) (RatFunc L) P) = polyGaussVal v r P := by
  change polyGaussVal v r (algebraMap (Polynomial L) (RatFunc L) P).num /
    polyGaussVal v r (algebraMap (Polynomial L) (RatFunc L) P).denom = polyGaussVal v r P
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, polyGaussVal_one, div_one]

lemma gaussVal_C {r : ℝ≥0} (hr : 0 < r) (c : L) :
    gaussVal v hr (RatFunc.C c) = v c := by
  change gaussVal v hr (algebraMap (Polynomial L) (RatFunc L) (Polynomial.C c)) = v c
  rw [gaussVal_algebraMap_poly, polyGaussVal_C]

lemma gaussVal_algebraMap {r : ℝ≥0} (hr : 0 < r) (c : L) :
    gaussVal v hr (algebraMap L (RatFunc L) c) = v c :=
  gaussVal_C v hr c

lemma gaussVal_X {r : ℝ≥0} (hr : 0 < r) :
    gaussVal v hr (RatFunc.X : RatFunc L) = r := by
  change gaussVal v hr (algebraMap (Polynomial L) (RatFunc L) Polynomial.X) = r
  rw [gaussVal_algebraMap_poly]
  classical
  have hsupp : (Polynomial.X : Polynomial L).support = {1} := Polynomial.support_X
  have hne : (Polynomial.X : Polynomial L).support.Nonempty := by rw [hsupp]; exact Finset.singleton_nonempty 1
  simp only [polyGaussVal, hne, ↓reduceDIte]
  have h1 : (Polynomial.X : Polynomial L).support.sup' hne
      (fun i => v ((Polynomial.X : Polynomial L).coeff i) * r ^ i) =
      ({1} : Finset ℕ).sup' (Finset.singleton_nonempty 1)
        (fun i => v ((Polynomial.X : Polynomial L).coeff i) * r ^ i) := by
    congr 1
  rw [h1, Finset.sup'_singleton]
  simp

lemma gaussVal_div_poly {r : ℝ≥0} (hr : 0 < r) (P Q : Polynomial L) :
    gaussVal v hr (algebraMap (Polynomial L) (RatFunc L) P /
      algebraMap (Polynomial L) (RatFunc L) Q) =
    polyGaussVal v r P / polyGaussVal v r Q := by
  rw [map_div₀, gaussVal_algebraMap_poly, gaussVal_algebraMap_poly]

end GaussValuation

/-! ### Section 2: Residue Curve `C_η ≅ ℙ¹_k` for the Unit Gauss Valuation -/

section ResidueCurve

variable {L : Type u} [Field L] (v : Valuation L ℝ≥0)

/-- The unit Gauss valuation `v_1 = gaussVal v 1` on `RatFunc L`. -/
abbrev unitGaussVal : Valuation (RatFunc L) ℝ≥0 := gaussVal v one_pos

/-- Reduction of an integral polynomial `P ∈ L[X]` (`polyGaussVal v 1 P ≤ 1`) to `(ResField v)[X]`. -/
def redPoly (P : Polynomial L) (hP : polyGaussVal v 1 P ≤ 1) : Polynomial (ResField v) :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    Polynomial.monomial i (resMap v ⟨P.coeff i, by
      change v (P.coeff i) ≤ 1
      simpa using le_trans (le_polyGaussVal v 1 P i) hP⟩)

lemma coeff_redPoly (P : Polynomial L) (hP : polyGaussVal v 1 P ≤ 1) (i : ℕ) :
    (redPoly v P hP).coeff i = resMap v ⟨P.coeff i, by
      change v (P.coeff i) ≤ 1
      simpa using le_trans (le_polyGaussVal v 1 P i) hP⟩ := by
  simp only [redPoly]
  have hsum : (∑ j ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial j (resMap v ⟨P.coeff j, by
        change v (P.coeff j) ≤ 1
        simpa using le_trans (le_polyGaussVal v 1 P j) hP⟩)).coeff i =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        (Polynomial.monomial j (resMap v ⟨P.coeff j, by
          change v (P.coeff j) ≤ 1
          simpa using le_trans (le_polyGaussVal v 1 P j) hP⟩)).coeff i :=
    map_sum (Polynomial.lcoeff (ResField v) i) _ _
  rw [hsum]
  by_cases hi : i ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
    · intro h; exact (h hi).elim
  · rw [Finset.sum_eq_zero]
    · have hgt : P.natDegree < i := by
        simp only [Finset.mem_range, not_lt] at hi; omega
      have hc0 : P.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      symm
      convert map_zero (resMap v)
    · intro j hj
      have hne : j ≠ i := fun heq => hi (heq ▸ hj)
      simp [Polynomial.coeff_monomial, hne]

lemma redPoly_eq_zero_iff (P : Polynomial L) (hP : polyGaussVal v 1 P ≤ 1) :
    redPoly v P hP = 0 ↔ polyGaussVal v 1 P < 1 := by
  constructor
  · intro h
    by_cases hP0 : P = 0
    · subst hP0; simp [polyGaussVal_zero]
    · obtain ⟨i, _, hi⟩ := exists_attaining_polyGaussVal v hP0
      rw [← hi, one_pow, mul_one]
      have h0 : (redPoly v P hP).coeff i = 0 := by rw [h, Polynomial.coeff_zero]
      rw [coeff_redPoly, resMap_eq_zero_iff] at h0
      exact h0
  · intro hlt
    ext i
    rw [coeff_redPoly, Polynomial.coeff_zero, resMap_eq_zero_iff]
    exact lt_of_le_of_lt (by simpa using le_polyGaussVal v 1 P i) hlt

lemma redPoly_C (c : L) (hc : polyGaussVal v 1 (Polynomial.C c) ≤ 1) :
    redPoly v (Polynomial.C c) hc = Polynomial.C (resMap v ⟨c, by
      change v c ≤ 1; rwa [polyGaussVal_C] at hc⟩) := by
  ext i
  rw [coeff_redPoly]
  by_cases hi : i = 0
  · subst hi
    conv_rhs => rw [Polynomial.coeff_C_zero]
    congr 1; exact Subtype.ext Polynomial.coeff_C_zero
  · conv_rhs => rw [Polynomial.coeff_C_of_ne_zero hi]
    have hsub : (⟨(Polynomial.C c).coeff i, by
        change v _ ≤ 1; simpa using le_trans (le_polyGaussVal v 1 (Polynomial.C c) i) hc⟩ : ValRing v) = 0 :=
      Subtype.ext (Polynomial.coeff_C_of_ne_zero hi)
    rw [hsub, map_zero]

lemma redPoly_one : redPoly v 1 (polyGaussVal_one v 1).le = 1 := by
  have h := redPoly_C v 1 (by rw [map_one, polyGaussVal_one])
  have h1 : (⟨1, by change v 1 ≤ 1; simp⟩ : ValRing v) = 1 := rfl
  have h1' : redPoly v 1 (polyGaussVal_one v 1).le = redPoly v (Polynomial.C 1) (by rw [map_one, polyGaussVal_one]) := by
    congr 1
  rw [h1', h, h1, map_one, map_one]

lemma redPoly_X :
    redPoly v Polynomial.X (by
      rw [← gaussVal_algebraMap_poly v one_pos, RatFunc.algebraMap_X, gaussVal_X]) = Polynomial.X := by
  ext i
  rw [coeff_redPoly]
  by_cases hi : i = 1
  · subst hi
    conv_rhs => rw [Polynomial.coeff_X_one]
    have hsub : (⟨(Polynomial.X : Polynomial L).coeff 1, by
        change v _ ≤ 1; simp⟩ : ValRing v) = 1 := Subtype.ext Polynomial.coeff_X_one
    rw [hsub, map_one]
  · conv_rhs => rw [Polynomial.coeff_X_of_ne_one hi]
    have hsub : (⟨(Polynomial.X : Polynomial L).coeff i, by
        change v _ ≤ 1; simp [Polynomial.coeff_X_of_ne_one hi]⟩ : ValRing v) = 0 :=
      Subtype.ext (Polynomial.coeff_X_of_ne_one hi)
    rw [hsub, map_zero]

lemma redPoly_add (P Q : Polynomial L) (hP : polyGaussVal v 1 P ≤ 1)
    (hQ : polyGaussVal v 1 Q ≤ 1) :
    redPoly v (P + Q) (le_trans (polyGaussVal_add_le v 1 P Q) (max_le hP hQ)) =
      redPoly v P hP + redPoly v Q hQ := by
  ext i
  rw [Polynomial.coeff_add, coeff_redPoly, coeff_redPoly, coeff_redPoly, ← map_add]
  congr 1

lemma redPoly_mul (P Q : Polynomial L) (hP : polyGaussVal v 1 P ≤ 1)
    (hQ : polyGaussVal v 1 Q ≤ 1) :
    redPoly v (P * Q) (by rw [polyGaussVal_mul v one_pos]; exact (mul_le_mul' hP hQ).trans (by simp)) =
      redPoly v P hP * redPoly v Q hQ := by
  ext k
  rw [coeff_redPoly]
  conv_rhs => rw [Polynomial.coeff_mul]
  have hsum : (⟨(P * Q).coeff k, by
      change v ((P * Q).coeff k) ≤ 1
      have := le_polyGaussVal v 1 (P * Q) k
      rw [polyGaussVal_mul v one_pos, one_pow, mul_one] at this
      exact le_trans this ((mul_le_mul' hP hQ).trans (by simp))⟩ : ValRing v) =
      ∑ x ∈ Finset.antidiagonal k,
        (⟨P.coeff x.1, by change v _ ≤ 1; simpa using le_trans (le_polyGaussVal v 1 P x.1) hP⟩ : ValRing v) *
        (⟨Q.coeff x.2, by change v _ ≤ 1; simpa using le_trans (le_polyGaussVal v 1 Q x.2) hQ⟩ : ValRing v) := by
    apply Subtype.ext
    change (P * Q).coeff k = (ValRing v).subtype _
    rw [Polynomial.coeff_mul, map_sum]
    rfl
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, coeff_redPoly, coeff_redPoly]

/-- Every nonzero polynomial `Q ∈ L[X]` can be normalized by a scalar `c ∈ Lˣ` so that
`polyGaussVal v 1 (C c⁻¹ * Q) = 1`. -/
lemma exists_normalizer_poly {Q : Polynomial L} (hQ : Q ≠ 0) :
    ∃ c : L, c ≠ 0 ∧ v c = polyGaussVal v 1 Q := by
  obtain ⟨i, hi, heq⟩ := exists_attaining_polyGaussVal v (r := 1) hQ
  refine ⟨Q.coeff i, Polynomial.mem_support_iff.mp hi, ?_⟩
  simpa using heq

/-- Ring homomorphism `ValRing (unitGaussVal v) →+* RatFunc (ResField v)` sending `P / Q`
(normalized by `c` with `v c = polyGaussVal v 1 Q`) to `redPoly(c⁻¹ P) / redPoly(c⁻¹ Q)`. -/
def valRingGaussToRatFunc : ValRing (unitGaussVal v) →+* RatFunc (ResField v) := by
  let raw : ValRing (unitGaussVal v) → RatFunc (ResField v) := fun f =>
    let Q := f.1.denom
    let c := Classical.choose (exists_normalizer_poly v f.1.denom_ne_zero)
    have hc := Classical.choose_spec (exists_normalizer_poly v f.1.denom_ne_zero)
    have hQn : polyGaussVal v 1 (Polynomial.C c⁻¹ * Q) ≤ 1 := by
      rw [polyGaussVal_mul v one_pos, polyGaussVal_C, map_inv₀, hc.2,
        inv_mul_cancel₀ (polyGaussVal_pos v one_pos f.1.denom_ne_zero).ne']
    have hPn : polyGaussVal v 1 (Polynomial.C c⁻¹ * f.1.num) ≤ 1 := by
      rw [polyGaussVal_mul v one_pos, polyGaussVal_C, map_inv₀, hc.2]
      have hf : polyGaussVal v 1 f.1.num / polyGaussVal v 1 Q ≤ 1 := f.2
      rwa [inv_mul_eq_div]
    algebraMap (Polynomial (ResField v)) (RatFunc (ResField v)) (redPoly v (Polynomial.C c⁻¹ * f.1.num) hPn) /
    algebraMap (Polynomial (ResField v)) (RatFunc (ResField v)) (redPoly v (Polynomial.C c⁻¹ * Q) hQn)
  -- Key invariance lemma: for ANY P, Q with Q ≠ 0, f = P/Q, polyGaussVal v 1 P ≤ 1, polyGaussVal v 1 Q = 1,
  -- raw f = redPoly P / redPoly Q!
  have hraw_eq : ∀ (f : ValRing (unitGaussVal v)) (P Q : Polynomial L)
      (hP : polyGaussVal v 1 P ≤ 1) (hQ1 : polyGaussVal v 1 Q = 1),
      f.1 = algebraMap (Polynomial L) (RatFunc L) P / algebraMap (Polynomial L) (RatFunc L) Q →
      raw f = algebraMap (Polynomial (ResField v)) (RatFunc (ResField v)) (redPoly v P hP) /
        algebraMap (Polynomial (ResField v)) (RatFunc (ResField v)) (redPoly v Q hQ1.le) := by
    intro f P Q hP hQ1 hfeq
    dsimp only [raw]
    set c := Classical.choose (exists_normalizer_poly v f.1.denom_ne_zero)
    have hc := Classical.choose_spec (exists_normalizer_poly v f.1.denom_ne_zero)
    have hQn_eq : polyGaussVal v 1 (Polynomial.C c⁻¹ * f.1.denom) = 1 := by
      rw [polyGaussVal_mul v one_pos, polyGaussVal_C, map_inv₀, hc.2,
        inv_mul_cancel₀ (polyGaussVal_pos v one_pos f.1.denom_ne_zero).ne']
    have hPn_le : polyGaussVal v 1 (Polynomial.C c⁻¹ * f.1.num) ≤ 1 := by
      rw [polyGaussVal_mul v one_pos, polyGaussVal_C, map_inv₀, hc.2, inv_mul_eq_div]
      exact f.2
    have hredQ1_ne : redPoly v (Polynomial.C c⁻¹ * f.1.denom) hQn_eq.le ≠ 0 := by
      rw [ne_eq, redPoly_eq_zero_iff]; exact not_lt_of_ge hQn_eq.ge
    have hredQ2_ne : redPoly v Q hQ1.le ≠ 0 := by
      rw [ne_eq, redPoly_eq_zero_iff]; exact not_lt_of_ge hQ1.ge
    have hA1 : algebraMap (Polynomial (ResField v)) (RatFunc (ResField v))
        (redPoly v (Polynomial.C c⁻¹ * f.1.denom) hQn_eq.le) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hredQ1_ne
    have hA2 : algebraMap (Polynomial (ResField v)) (RatFunc (ResField v)) (redPoly v Q hQ1.le) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hredQ2_ne
    rw [div_eq_div_iff hA1 hA2, ← map_mul, ← map_mul]
    congr 1
    -- Cross-multiplication identity in L[X]: (C c⁻¹ * f.1.num) * Q = P * (C c⁻¹ * f.1.denom)!
    have hcross : (Polynomial.C c⁻¹ * f.1.num) * Q = P * (Polynomial.C c⁻¹ * f.1.denom) := by
      apply IsFractionRing.injective (Polynomial L) (RatFunc L)
      have hQ0 : Q ≠ 0 := fun h0 => by rw [h0, polyGaussVal_zero] at hQ1; exact zero_ne_one hQ1
      have hQd0 : algebraMap (Polynomial L) (RatFunc L) Q ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ0
      have hfd0 : algebraMap (Polynomial L) (RatFunc L) f.1.denom ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr f.1.denom_ne_zero
      have hfnd : f.1 = algebraMap (Polynomial L) (RatFunc L) f.1.num /
          algebraMap (Polynomial L) (RatFunc L) f.1.denom := (RatFunc.num_div_denom f.1).symm
      rw [hfnd, div_eq_div_iff hfd0 hQd0] at hfeq
      simp only [map_mul]
      linear_combination (algebraMap (Polynomial L) (RatFunc L) (Polynomial.C c⁻¹)) * hfeq
    rw [← redPoly_mul v (Polynomial.C c⁻¹ * f.1.num) Q hPn_le hQ1.le,
      ← redPoly_mul v P (Polynomial.C c⁻¹ * f.1.denom) hP hQn_eq.le]
    congr 1
  exact
    { toFun := raw
      map_one' := by
        have h := hraw_eq 1 1 1 (polyGaussVal_one v 1).le (polyGaussVal_one v 1) (by simp)
        rw [h, redPoly_one]
        simp
      map_zero' := by
        have h := hraw_eq 0 0 1 (by simp [polyGaussVal_zero]) (polyGaussVal_one v 1) (by simp)
        rw [h]
        have h0 : redPoly v 0 (by simp [polyGaussVal_zero]) = 0 := by
          rw [redPoly_eq_zero_iff]; simp [polyGaussVal_zero]
        simp [h0]
      map_mul' := fun f g => by
        set c1 := Classical.choose (exists_normalizer_poly v f.1.denom_ne_zero)
        have hc1 := Classical.choose_spec (exists_normalizer_poly v f.1.denom_ne_zero)
        set c2 := Classical.choose (exists_normalizer_poly v g.1.denom_ne_zero)
        have hc2 := Classical.choose_spec (exists_normalizer_poly v g.1.denom_ne_zero)
        let P1 := Polynomial.C c1⁻¹ * f.1.num
        let Q1 := Polynomial.C c1⁻¹ * f.1.denom
        let P2 := Polynomial.C c2⁻¹ * g.1.num
        let Q2 := Polynomial.C c2⁻¹ * g.1.denom
        have hQ1 : polyGaussVal v 1 Q1 = 1 := by
          rw [polyGaussVal_mul v one_pos, polyGaussVal_C, map_inv₀, hc1.2,
            inv_mul_cancel₀ (polyGaussVal_pos v one_pos f.1.denom_ne_zero).ne']
        have hQ2 : polyGaussVal v 1 Q2 = 1 := by
          rw [polyGaussVal_mul v one_pos, polyGaussVal_C, map_inv₀, hc2.2,
            inv_mul_cancel₀ (polyGaussVal_pos v one_pos g.1.denom_ne_zero).ne']
        have hP1 : polyGaussVal v 1 P1 ≤ 1 := by
          rw [polyGaussVal_mul v one_pos, polyGaussVal_C, map_inv₀, hc1.2, inv_mul_eq_div]; exact f.2
        have hP2 : polyGaussVal v 1 P2 ≤ 1 := by
          rw [polyGaussVal_mul v one_pos, polyGaussVal_C, map_inv₀, hc2.2, inv_mul_eq_div]; exact g.2
        have hf_eq : f.1 = algebraMap (Polynomial L) (RatFunc L) P1 / algebraMap (Polynomial L) (RatFunc L) Q1 := by
          have hc1' : algebraMap (Polynomial L) (RatFunc L) (Polynomial.C c1⁻¹) ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (Polynomial.C_ne_zero.mpr (inv_ne_zero hc1.1))
          simp only [P1, Q1, map_mul, mul_div_mul_left _ _ hc1', RatFunc.num_div_denom]
        have hg_eq : g.1 = algebraMap (Polynomial L) (RatFunc L) P2 / algebraMap (Polynomial L) (RatFunc L) Q2 := by
          have hc2' : algebraMap (Polynomial L) (RatFunc L) (Polynomial.C c2⁻¹) ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (Polynomial.C_ne_zero.mpr (inv_ne_zero hc2.1))
          simp only [P2, Q2, map_mul, mul_div_mul_left _ _ hc2', RatFunc.num_div_denom]
        have hfg_eq : (f * g).1 = algebraMap (Polynomial L) (RatFunc L) (P1 * P2) /
            algebraMap (Polynomial L) (RatFunc L) (Q1 * Q2) := by
          change f.1 * g.1 = _; rw [hf_eq, hg_eq, div_mul_div_comm, ← map_mul, ← map_mul]
        have hQ12 : polyGaussVal v 1 (Q1 * Q2) = 1 := by
          rw [polyGaussVal_mul v one_pos, hQ1, hQ2, mul_one]
        have hP12 : polyGaussVal v 1 (P1 * P2) ≤ 1 := by
          rw [polyGaussVal_mul v one_pos]; exact (mul_le_mul' hP1 hP2).trans (by simp)
        rw [hraw_eq (f * g) (P1 * P2) (Q1 * Q2) hP12 hQ12 hfg_eq,
          hraw_eq f P1 Q1 hP1 hQ1 hf_eq, hraw_eq g P2 Q2 hP2 hQ2 hg_eq,
          redPoly_mul v P1 P2 hP1 hP2, redPoly_mul v Q1 Q2 hQ1.le hQ2.le,
          map_mul, map_mul, div_mul_div_comm]
      map_add' := fun f g => by
        set c1 := Classical.choose (exists_normalizer_poly v f.1.denom_ne_zero)
        have hc1 := Classical.choose_spec (exists_normalizer_poly v f.1.denom_ne_zero)
        set c2 := Classical.choose (exists_normalizer_poly v g.1.denom_ne_zero)
        have hc2 := Classical.choose_spec (exists_normalizer_poly v g.1.denom_ne_zero)
        let P1 := Polynomial.C c1⁻¹ * f.1.num
        let Q1 := Polynomial.C c1⁻¹ * f.1.denom
        let P2 := Polynomial.C c2⁻¹ * g.1.num
        let Q2 := Polynomial.C c2⁻¹ * g.1.denom
        have hQ1 : polyGaussVal v 1 Q1 = 1 := by
          rw [polyGaussVal_mul v one_pos, polyGaussVal_C, map_inv₀, hc1.2,
            inv_mul_cancel₀ (polyGaussVal_pos v one_pos f.1.denom_ne_zero).ne']
        have hQ2 : polyGaussVal v 1 Q2 = 1 := by
          rw [polyGaussVal_mul v one_pos, polyGaussVal_C, map_inv₀, hc2.2,
            inv_mul_cancel₀ (polyGaussVal_pos v one_pos g.1.denom_ne_zero).ne']
        have hP1 : polyGaussVal v 1 P1 ≤ 1 := by
          rw [polyGaussVal_mul v one_pos, polyGaussVal_C, map_inv₀, hc1.2, inv_mul_eq_div]; exact f.2
        have hP2 : polyGaussVal v 1 P2 ≤ 1 := by
          rw [polyGaussVal_mul v one_pos, polyGaussVal_C, map_inv₀, hc2.2, inv_mul_eq_div]; exact g.2
        have hf_eq : f.1 = algebraMap (Polynomial L) (RatFunc L) P1 / algebraMap (Polynomial L) (RatFunc L) Q1 := by
          have hc1' : algebraMap (Polynomial L) (RatFunc L) (Polynomial.C c1⁻¹) ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (Polynomial.C_ne_zero.mpr (inv_ne_zero hc1.1))
          simp only [P1, Q1, map_mul, mul_div_mul_left _ _ hc1', RatFunc.num_div_denom]
        have hg_eq : g.1 = algebraMap (Polynomial L) (RatFunc L) P2 / algebraMap (Polynomial L) (RatFunc L) Q2 := by
          have hc2' : algebraMap (Polynomial L) (RatFunc L) (Polynomial.C c2⁻¹) ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (Polynomial.C_ne_zero.mpr (inv_ne_zero hc2.1))
          simp only [P2, Q2, map_mul, mul_div_mul_left _ _ hc2', RatFunc.num_div_denom]
        have hQ1_ne : algebraMap (Polynomial L) (RatFunc L) Q1 ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (fun h0 => by
            rw [h0, polyGaussVal_zero] at hQ1; exact zero_ne_one hQ1)
        have hQ2_ne : algebraMap (Polynomial L) (RatFunc L) Q2 ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (fun h0 => by
            rw [h0, polyGaussVal_zero] at hQ2; exact zero_ne_one hQ2)
        have hfg_eq : (f + g).1 = algebraMap (Polynomial L) (RatFunc L) (P1 * Q2 + Q1 * P2) /
            algebraMap (Polynomial L) (RatFunc L) (Q1 * Q2) := by
          change f.1 + g.1 = _
          rw [hf_eq, hg_eq, div_add_div _ _ hQ1_ne hQ2_ne, ← map_mul, ← map_mul, ← map_add, ← map_mul]
        have hQ12 : polyGaussVal v 1 (Q1 * Q2) = 1 := by
          rw [polyGaussVal_mul v one_pos, hQ1, hQ2, mul_one]
        have hP1Q2 : polyGaussVal v 1 (P1 * Q2) ≤ 1 := by
          rw [polyGaussVal_mul v one_pos, hQ2, mul_one]; exact hP1
        have hQ1P2 : polyGaussVal v 1 (Q1 * P2) ≤ 1 := by
          rw [polyGaussVal_mul v one_pos, hQ1, one_mul]; exact hP2
        have hnum : polyGaussVal v 1 (P1 * Q2 + Q1 * P2) ≤ 1 :=
          le_trans (polyGaussVal_add_le v 1 _ _) (max_le hP1Q2 hQ1P2)
        have hredQ1_ne : algebraMap (Polynomial (ResField v)) (RatFunc (ResField v)) (redPoly v Q1 hQ1.le) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (by
            rw [ne_eq, redPoly_eq_zero_iff]; exact not_lt_of_ge hQ1.ge)
        have hredQ2_ne : algebraMap (Polynomial (ResField v)) (RatFunc (ResField v)) (redPoly v Q2 hQ2.le) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (by
            rw [ne_eq, redPoly_eq_zero_iff]; exact not_lt_of_ge hQ2.ge)
        rw [hraw_eq (f + g) (P1 * Q2 + Q1 * P2) (Q1 * Q2) hnum hQ12 hfg_eq,
          hraw_eq f P1 Q1 hP1 hQ1 hf_eq, hraw_eq g P2 Q2 hP2 hQ2 hg_eq,
          redPoly_add v (P1 * Q2) (Q1 * P2) hP1Q2 hQ1P2,
          redPoly_mul v P1 Q2 hP1 hQ2.le, redPoly_mul v Q1 P2 hQ1.le hP2,
          redPoly_mul v Q1 Q2 hQ1.le hQ2.le,
          map_add, map_mul, map_mul, map_mul, div_add_div _ _ hredQ1_ne hredQ2_ne] }

lemma valRingGaussToRatFunc_eq_div (f : ValRing (unitGaussVal v)) (P Q : Polynomial L)
    (hP : polyGaussVal v 1 P ≤ 1) (hQ1 : polyGaussVal v 1 Q = 1)
    (hfeq : f.1 = algebraMap (Polynomial L) (RatFunc L) P / algebraMap (Polynomial L) (RatFunc L) Q) :
    valRingGaussToRatFunc v f =
      algebraMap (Polynomial (ResField v)) (RatFunc (ResField v)) (redPoly v P hP) /
      algebraMap (Polynomial (ResField v)) (RatFunc (ResField v)) (redPoly v Q hQ1.le) := by
  -- Directly verify by cross-multiplying with the normalized representation inside valRingGaussToRatFunc.
  dsimp only [valRingGaussToRatFunc, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  set c := Classical.choose (exists_normalizer_poly v f.1.denom_ne_zero)
  have hc := Classical.choose_spec (exists_normalizer_poly v f.1.denom_ne_zero)
  have hQn_eq : polyGaussVal v 1 (Polynomial.C c⁻¹ * f.1.denom) = 1 := by
    rw [polyGaussVal_mul v one_pos, polyGaussVal_C, map_inv₀, hc.2,
      inv_mul_cancel₀ (polyGaussVal_pos v one_pos f.1.denom_ne_zero).ne']
  have hPn_le : polyGaussVal v 1 (Polynomial.C c⁻¹ * f.1.num) ≤ 1 := by
    rw [polyGaussVal_mul v one_pos, polyGaussVal_C, map_inv₀, hc.2, inv_mul_eq_div]; exact f.2
  have hA1 : algebraMap (Polynomial (ResField v)) (RatFunc (ResField v))
      (redPoly v (Polynomial.C c⁻¹ * f.1.denom) hQn_eq.le) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (by
      rw [ne_eq, redPoly_eq_zero_iff]; exact not_lt_of_ge hQn_eq.ge)
  have hA2 : algebraMap (Polynomial (ResField v)) (RatFunc (ResField v)) (redPoly v Q hQ1.le) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (by
      rw [ne_eq, redPoly_eq_zero_iff]; exact not_lt_of_ge hQ1.ge)
  rw [div_eq_div_iff hA1 hA2, ← map_mul, ← map_mul]
  congr 1
  have hcross : (Polynomial.C c⁻¹ * f.1.num) * Q = P * (Polynomial.C c⁻¹ * f.1.denom) := by
    apply IsFractionRing.injective (Polynomial L) (RatFunc L)
    have hQ0 : Q ≠ 0 := fun h0 => by rw [h0, polyGaussVal_zero] at hQ1; exact zero_ne_one hQ1
    have hQd0 : algebraMap (Polynomial L) (RatFunc L) Q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ0
    have hfd0 : algebraMap (Polynomial L) (RatFunc L) f.1.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr f.1.denom_ne_zero
    have hfnd : f.1 = algebraMap (Polynomial L) (RatFunc L) f.1.num /
        algebraMap (Polynomial L) (RatFunc L) f.1.denom := (RatFunc.num_div_denom f.1).symm
    rw [hfnd, div_eq_div_iff hfd0 hQd0] at hfeq
    simp only [map_mul]
    linear_combination (algebraMap (Polynomial L) (RatFunc L) (Polynomial.C c⁻¹)) * hfeq
  rw [← redPoly_mul v (Polynomial.C c⁻¹ * f.1.num) Q hPn_le hQ1.le,
    ← redPoly_mul v P (Polynomial.C c⁻¹ * f.1.denom) hP hQn_eq.le]
  congr 1

lemma valRingGaussToRatFunc_poly (P : Polynomial L) (hP : polyGaussVal v 1 P ≤ 1) :
    valRingGaussToRatFunc v ⟨algebraMap (Polynomial L) (RatFunc L) P, by
      change unitGaussVal v (algebraMap (Polynomial L) (RatFunc L) P) ≤ 1
      rwa [gaussVal_algebraMap_poly]⟩ =
    algebraMap (Polynomial (ResField v)) (RatFunc (ResField v)) (redPoly v P hP) := by
  have h := valRingGaussToRatFunc_eq_div v ⟨algebraMap (Polynomial L) (RatFunc L) P, by
      change unitGaussVal v (algebraMap (Polynomial L) (RatFunc L) P) ≤ 1
      rwa [gaussVal_algebraMap_poly]⟩ P 1 hP (polyGaussVal_one v 1) (by simp)
  rw [h, redPoly_one]
  simp

/-- Lifting any polynomial `P̄ ∈ (ResField v)[X]` to `P ∈ L[X]` with `polyGaussVal v 1 P ≤ 1`
and `redPoly v P = P̄`. -/
lemma exists_lift_redPoly (Pbar : Polynomial (ResField v)) :
    ∃ P : Polynomial L, ∃ hP : polyGaussVal v 1 P ≤ 1, redPoly v P hP = Pbar := by
  classical
  have hlift : ∀ i : ℕ, ∃ a : ValRing v, resMap v a = Pbar.coeff i := fun i =>
    Ideal.Quotient.mk_surjective (Pbar.coeff i)
  choose a ha using hlift
  let P : Polynomial L := ∑ i ∈ Finset.range (Pbar.natDegree + 1),
    Polynomial.monomial i (a i).1
  have hP_coeff : ∀ i : ℕ, P.coeff i = if i < Pbar.natDegree + 1 then (a i).1 else 0 := by
    intro i
    have hsum : P.coeff i = ∑ j ∈ Finset.range (Pbar.natDegree + 1),
        (Polynomial.monomial j (a j).1).coeff i :=
      map_sum (Polynomial.lcoeff L i) _ _
    rw [hsum]
    split_ifs with hi
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
      · intro h; exact (h (Finset.mem_range.mpr hi)).elim
    · rw [Finset.sum_eq_zero]
      intro j hj
      have hne : j ≠ i := fun heq => hi (heq ▸ Finset.mem_range.mp hj)
      simp [Polynomial.coeff_monomial, hne]
  have hP : polyGaussVal v 1 P ≤ 1 := by
    rw [polyGaussVal_le_iff]
    intro i
    rw [one_pow, mul_one, hP_coeff i]
    split_ifs
    · exact (a i).2
    · simp
  refine ⟨P, hP, ?_⟩
  ext i
  rw [coeff_redPoly]
  by_cases hi : i < Pbar.natDegree + 1
  · have hsub : (⟨P.coeff i, by change v _ ≤ 1; simpa using le_trans (le_polyGaussVal v 1 P i) hP⟩ : ValRing v) =
        a i := Subtype.ext (by simp [hP_coeff i, hi])
    rw [hsub, ha i]
  · have hsub : (⟨P.coeff i, by change v _ ≤ 1; simpa using le_trans (le_polyGaussVal v 1 P i) hP⟩ : ValRing v) =
        0 := Subtype.ext (by simp [hP_coeff i, hi])
    rw [hsub, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- The explicit `ResField v`-algebra isomorphism `ResField (unitGaussVal v) ≃ₐ[ResField v]
RatFunc (ResField v)` identifying the residue curve `C_η` with `ℙ¹_{k}`. -/
def resFieldGaussEquivRatFunc :
    letI := resFieldAlgebraOfExtends v (unitGaussVal v) (gaussVal_algebraMap v one_pos)
    ResField (unitGaussVal v) ≃ₐ[ResField v] RatFunc (ResField v) := by
  letI := resFieldAlgebraOfExtends v (unitGaussVal v) (gaussVal_algebraMap v one_pos)
  have hker : ∀ f : ValRing (unitGaussVal v),
      valRingGaussToRatFunc v f = 0 ↔ f ∈ IsLocalRing.maximalIdeal (ValRing (unitGaussVal v)) := by
    intro f
    set c := Classical.choose (exists_normalizer_poly v f.1.denom_ne_zero)
    have hc := Classical.choose_spec (exists_normalizer_poly v f.1.denom_ne_zero)
    let P1 := Polynomial.C c⁻¹ * f.1.num
    let Q1 := Polynomial.C c⁻¹ * f.1.denom
    have hQ1 : polyGaussVal v 1 Q1 = 1 := by
      rw [polyGaussVal_mul v one_pos, polyGaussVal_C, map_inv₀, hc.2,
        inv_mul_cancel₀ (polyGaussVal_pos v one_pos f.1.denom_ne_zero).ne']
    have hP1 : polyGaussVal v 1 P1 ≤ 1 := by
      rw [polyGaussVal_mul v one_pos, polyGaussVal_C, map_inv₀, hc.2, inv_mul_eq_div]; exact f.2
    have hf_eq : f.1 = algebraMap (Polynomial L) (RatFunc L) P1 / algebraMap (Polynomial L) (RatFunc L) Q1 := by
      have hc1' : algebraMap (Polynomial L) (RatFunc L) (Polynomial.C c⁻¹) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (Polynomial.C_ne_zero.mpr (inv_ne_zero hc.1))
      simp only [P1, Q1, map_mul, mul_div_mul_left _ _ hc1', RatFunc.num_div_denom]
    rw [valRingGaussToRatFunc_eq_div v f P1 Q1 hP1 hQ1 hf_eq]
    have hredQ1_ne : algebraMap (Polynomial (ResField v)) (RatFunc (ResField v)) (redPoly v Q1 hQ1.le) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (by
        rw [ne_eq, redPoly_eq_zero_iff]; exact not_lt_of_ge hQ1.ge)
    rw [div_eq_zero_iff, or_iff_left hredQ1_ne,
      map_eq_zero_iff _ (IsFractionRing.injective _ _), redPoly_eq_zero_iff]
    rw [mem_maxIdeal_iff]
    change polyGaussVal v 1 P1 < 1 ↔ unitGaussVal v f.1 < 1
    rw [hf_eq, gaussVal_div_poly, hQ1, div_one]
  let liftRing : ResField (unitGaussVal v) →+* RatFunc (ResField v) :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal (ValRing (unitGaussVal v)))
      (valRingGaussToRatFunc v) (fun f hf => (hker f).mpr hf)
  have hsurj : Function.Surjective liftRing := by
    intro z
    obtain ⟨Pbar, Qbar, hQbar, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial (ResField v)) z
    have hQbar0 : Qbar ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hQbar
    obtain ⟨P, hP, hPred⟩ := exists_lift_redPoly v Pbar
    obtain ⟨Q, hQ, hQred⟩ := exists_lift_redPoly v Qbar
    have hQ1 : polyGaussVal v 1 Q = 1 := by
      apply le_antisymm hQ
      by_contra hlt
      push Not at hlt
      apply hQbar0
      rw [← hQred, redPoly_eq_zero_iff]
      exact hlt
    let f : ValRing (unitGaussVal v) :=
      ⟨algebraMap (Polynomial L) (RatFunc L) P / algebraMap (Polynomial L) (RatFunc L) Q, by
        change unitGaussVal v _ ≤ 1
        rw [gaussVal_div_poly, hQ1, div_one]
        exact hP⟩
    refine ⟨resMap (unitGaussVal v) f, ?_⟩
    change valRingGaussToRatFunc v f = _
    rw [valRingGaussToRatFunc_eq_div v f P Q hP hQ1 rfl, hPred, hQred]
  have hcomm : ∀ x : ResField v,
      liftRing (algebraMap (ResField v) (ResField (unitGaussVal v)) x) =
        algebraMap (ResField v) (RatFunc (ResField v)) x := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change valRingGaussToRatFunc v (valRingMapOfExtends v (unitGaussVal v) (gaussVal_algebraMap v one_pos) a) = _
    have h1 := valRingGaussToRatFunc_poly v (Polynomial.C a.1) (by rw [polyGaussVal_C]; exact a.2)
    have hsub : (⟨algebraMap (Polynomial L) (RatFunc L) (Polynomial.C a.1), by
        change unitGaussVal v _ ≤ 1; rw [gaussVal_algebraMap_poly, polyGaussVal_C]; exact a.2⟩ :
        ValRing (unitGaussVal v)) =
        valRingMapOfExtends v (unitGaussVal v) (gaussVal_algebraMap v one_pos) a :=
      Subtype.ext rfl
    rw [← hsub, h1, redPoly_C]
    rfl
  exact AlgEquiv.ofBijective
    { toRingHom := liftRing
      commutes' := hcomm }
    ⟨liftRing.injective, hsurj⟩

lemma resFieldGaussEquivRatFunc_poly (P : Polynomial L) (hP : polyGaussVal v 1 P ≤ 1) :
    resFieldGaussEquivRatFunc v
      (resMap (unitGaussVal v) ⟨algebraMap (Polynomial L) (RatFunc L) P, by
        change unitGaussVal v _ ≤ 1; rwa [gaussVal_algebraMap_poly]⟩) =
    algebraMap (Polynomial (ResField v)) (RatFunc (ResField v)) (redPoly v P hP) := by
  exact valRingGaussToRatFunc_poly v P hP

lemma resFieldGaussEquivRatFunc_X :
    resFieldGaussEquivRatFunc v
      (resMap (unitGaussVal v) ⟨RatFunc.X, by
        change unitGaussVal v RatFunc.X ≤ 1; rw [gaussVal_X]⟩) = RatFunc.X := by
  have h := resFieldGaussEquivRatFunc_poly v Polynomial.X (by
    rw [← gaussVal_algebraMap_poly v one_pos, RatFunc.algebraMap_X, gaussVal_X])
  rw [redPoly_X] at h
  simpa [RatFunc.algebraMap_X] using h

end ResidueCurve

/-! ### Section 3: Vanishing Order at `ζ_D = 0`, Relative Algebraic Closure, and Degree Bound -/

section VanishingOrderAndDegree

variable {k : Type u} [Field k]

/-- Constant field `k` is relatively algebraically closed in `RatFunc k`: every element of
`RatFunc k` algebraic over `k` lies in `range (RatFunc.C)`. -/
theorem ratFunc_mem_range_C_of_isAlgebraic {f : RatFunc k} (hf : IsAlgebraic k f) :
    ∃ c : k, RatFunc.C c = f := by
  obtain ⟨P, hP0, hPf⟩ := hf
  -- Use induction on P.natDegree or directly note f = num / denom coprime.
  -- Write Q(f) = 0 with lowest-degree nonzero Q ∈ k[Y]: Q(0) = 0 iff f = 0.
  by_cases hf0 : f = 0
  · exact ⟨0, by simp [hf0]⟩
  -- Let a = f.num, b = f.denom (coprime, b ≠ 0, a ≠ 0).
  let a := f.num
  let b := f.denom
  have hb0 : b ≠ 0 := f.denom_ne_zero
  have ha0 : a ≠ 0 := RatFunc.num_ne_zero hf0
  have hcop : IsCoprime a b := RatFunc.isCoprime_num_denom f
  -- Evaluate minpoly k f at a / b and clear denominators by multiplying by b ^ d!
  let M := minpoly k f
  have hM_mon : M.Monic := minpoly.monic (IsAlgebraic.isIntegral ⟨P, hP0, hPf⟩)
  have hM_eval : Polynomial.aeval f M = 0 := minpoly.aeval k f
  have hM0 : M.coeff 0 ≠ 0 := by
    intro hc0
    have hX_dvd : Polynomial.X ∣ M := Polynomial.X_dvd_iff.mpr hc0
    obtain ⟨R, hR⟩ := hX_dvd
    have h0 : f * Polynomial.aeval f R = 0 := by
      have := congrArg (Polynomial.aeval f) hR
      rw [hM_eval, map_mul, Polynomial.aeval_X] at this
      exact this.symm
    have hR0 : Polynomial.aeval f R = 0 := (mul_eq_zero.mp h0).resolve_left hf0
    have hRne : R ≠ 0 := fun h => hM_mon.ne_zero (by rw [hR, h, mul_zero])
    have hdvd : M ∣ R := minpoly.dvd k f hR0
    have hle : M.natDegree ≤ R.natDegree := Polynomial.natDegree_le_of_dvd hdvd hRne
    have hdeg_eq : M.natDegree = 1 + R.natDegree := by
      rw [hR, Polynomial.natDegree_mul Polynomial.X_ne_zero hRne, Polynomial.natDegree_X]
    omega
  set d := M.natDegree
  have hd_pos : 0 < d := minpoly.natDegree_pos (IsAlgebraic.isIntegral ⟨P, hP0, hPf⟩)
  -- Clear denominators in M(a/b) = 0: ∑_{i ≤ d} C(M.coeff i) * a^i * b^(d - i) = 0 in k[X]!
  have hhom : ∑ i ∈ Finset.range (d + 1), Polynomial.C (M.coeff i) * a ^ i * b ^ (d - i) = 0 := by
    apply IsFractionRing.injective (Polynomial k) (RatFunc k)
    rw [map_zero, map_sum]
    have hfb : algebraMap (Polynomial k) (RatFunc k) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
    have hf_eq : f = algebraMap (Polynomial k) (RatFunc k) a / algebraMap (Polynomial k) (RatFunc k) b :=
      (RatFunc.num_div_denom f).symm
    have hsum : (∑ i ∈ Finset.range (d + 1), RatFunc.C (M.coeff i) * f ^ i) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at hM_eval
      exact hM_eval
    have hmul : (∑ i ∈ Finset.range (d + 1), RatFunc.C (M.coeff i) * f ^ i) *
        (algebraMap (Polynomial k) (RatFunc k) b) ^ d = 0 := by rw [hsum, zero_mul]
    rw [Finset.sum_mul] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsplit : d = i + (d - i) := (Nat.add_sub_of_le hle).symm
    rw [map_mul, map_mul, map_pow, map_pow, hf_eq, div_pow, RatFunc.algebraMap_C]
    rw [hsplit, pow_add]
    field_simp [hfb]
    simp only [Nat.add_sub_cancel_left]
  -- From hhom: b ∣ a^d (since M.coeff d = 1) and a ∣ C(M.coeff 0) * b^d (so a ∣ b^d)!
  have hb_dvd : b ∣ a ^ d := by
    rw [Finset.sum_range_succ, hM_mon.coeff_natDegree, map_one, one_mul, Nat.sub_self, pow_zero, mul_one] at hhom
    have ha_eq : a ^ d = -(∑ i ∈ Finset.range d, Polynomial.C (M.coeff i) * a ^ i * b ^ (d - i)) := by
      linear_combination hhom
    rw [ha_eq]
    apply dvd_neg.mpr
    apply Finset.dvd_sum
    intro i hi
    have hlt : i < d := Finset.mem_range.mp hi
    have hge1 : 1 ≤ d - i := by omega
    exact dvd_mul_of_dvd_right (dvd_pow_self b (by omega)) _
  have ha_dvd : a ∣ b ^ d := by
    rw [Finset.sum_range_succ', pow_zero, mul_one, Nat.sub_zero] at hhom
    have hb_eq : Polynomial.C (M.coeff 0) * b ^ d =
        -(∑ i ∈ Finset.range d, Polynomial.C (M.coeff (i + 1)) * a ^ (i + 1) * b ^ (d - (i + 1))) := by
      linear_combination hhom
    have h1 : a ∣ Polynomial.C (M.coeff 0) * b ^ d := by
      rw [hb_eq]
      apply dvd_neg.mpr
      apply Finset.dvd_sum
      intro i _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self a (Nat.succ_ne_zero i)) _) _
    have hu : IsUnit (Polynomial.C (M.coeff 0)) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hM0)
    exact (hu.dvd_mul_left).mp h1
  -- Since IsCoprime a b, both a and b are units (constants in k)!
  have ha_unit : IsUnit a := isUnit_of_dvd_one ((hcop.pow_right (n := d)).dvd_of_dvd_mul_left
    (by simpa [mul_one] using ha_dvd))
  have hb_unit : IsUnit b := isUnit_of_dvd_one ((hcop.symm.pow_right (n := d)).dvd_of_dvd_mul_left
    (by simpa [mul_one] using hb_dvd))
  have ha_deg : a.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit ha_unit
  have hb_deg : b.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hb_unit
  refine ⟨a.coeff 0 / b.coeff 0, ?_⟩
  rw [← RatFunc.num_div_denom f]
  have ha_C : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha_deg
  have hb_C : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb_deg
  rw [show f.num = a from rfl, show f.denom = b from rfl, ha_C, hb_C]
  simp [RatFunc.algebraMap_C, map_div₀]

/-- Vanishing order at `0 ∈ ℙ¹_k` on `RatFunc k`: `0 ↦ ⊤`, and `f ≠ 0 ↦ ord_0(num) - ord_0(denom)`. -/
def ordAtZero (f : RatFunc k) : WithTop ℤ :=
  open Classical in
  if f = 0 then ⊤
  else (((f.num.natTrailingDegree : ℤ) - (f.denom.natTrailingDegree : ℤ) : ℤ) : WithTop ℤ)

lemma ordAtZero_zero : ordAtZero (0 : RatFunc k) = ⊤ := by
  simp [ordAtZero]

lemma ordAtZero_C {c : k} (hc : c ≠ 0) : ordAtZero (RatFunc.C c) = 0 := by
  have hne : (RatFunc.C c : RatFunc k) ≠ 0 := by simpa using hc
  simp [ordAtZero, hne, RatFunc.num_C, RatFunc.denom_C, Polynomial.natTrailingDegree_C]

lemma ordAtZero_poly {P : Polynomial k} (hP : P ≠ 0) :
    ordAtZero (algebraMap (Polynomial k) (RatFunc k) P) = (P.natTrailingDegree : ℤ) := by
  have hne : algebraMap (Polynomial k) (RatFunc k) P ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hP
  simp [ordAtZero, hne, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

/-- For any transcendental `f ∈ RatFunc k`, `RatFunc k` is finite-dimensional over `k(f)` with
exact degree `[k(X) : k(f)] = max f.num.natDegree f.denom.natDegree`. -/
theorem finite_and_deg_over_adjoin_ratFunc {f : RatFunc k} (hf : ¬ IsAlgebraic k f) :
    Module.Finite (IntermediateField.adjoin k ({f} : Set (RatFunc k))) (RatFunc k) ∧
    Module.finrank (IntermediateField.adjoin k ({f} : Set (RatFunc k))) (RatFunc k) =
      max f.num.natDegree f.denom.natDegree := by
  let Kf := IntermediateField.adjoin k ({f} : Set (RatFunc k))
  let a := f.num
  let b := f.denom
  have hf0 : f ≠ 0 := fun h0 => hf (h0 ▸ isAlgebraic_zero)
  have ha0 : a ≠ 0 := RatFunc.num_ne_zero hf0
  have hb0 : b ≠ 0 := f.denom_ne_zero
  have hcop : IsCoprime a b := RatFunc.isCoprime_num_denom f
  -- Polynomial G(T) = a(T) - f * b(T) ∈ Kf[T] has X as a root!
  let fKf : Kf := ⟨f, IntermediateField.mem_adjoin_simple_self k f⟩
  let G : Polynomial Kf := a.map (algebraMap k Kf) - Polynomial.C fKf * b.map (algebraMap k Kf)
  have hGX : Polynomial.aeval (RatFunc.X : RatFunc k) G = 0 := by
    have haeval_poly : ∀ P : Polynomial k,
        Polynomial.aeval (RatFunc.X : RatFunc k) P = algebraMap (Polynomial k) (RatFunc k) P := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        rfl
    have hmap_a : Polynomial.aeval (RatFunc.X : RatFunc k) (a.map (algebraMap k Kf)) =
        algebraMap (Polynomial k) (RatFunc k) a := by
      rw [Polynomial.aeval_map_algebraMap]
      exact haeval_poly a
    have hmap_b : Polynomial.aeval (RatFunc.X : RatFunc k) (b.map (algebraMap k Kf)) =
        algebraMap (Polynomial k) (RatFunc k) b := by
      rw [Polynomial.aeval_map_algebraMap]
      exact haeval_poly b
    rw [map_sub, map_mul, Polynomial.aeval_C, hmap_a, hmap_b]
    change algebraMap (Polynomial k) (RatFunc k) a - f * algebraMap (Polynomial k) (RatFunc k) b = 0
    have hfb : algebraMap (Polynomial k) (RatFunc k) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
    have hnd : f * algebraMap (Polynomial k) (RatFunc k) b = algebraMap (Polynomial k) (RatFunc k) a := by
      rw [← RatFunc.num_div_denom f, div_mul_cancel₀ _ hfb]
    rw [hnd, sub_self]
  -- Degree of G is max a.natDegree b.natDegree (and G ≠ 0 because f is transcendental over k!).
  have hG_coeff : ∀ i : ℕ, G.coeff i = algebraMap k Kf (a.coeff i) - fKf * algebraMap k Kf (b.coeff i) := by
    intro i
    simp [G, Polynomial.coeff_C_mul, Polynomial.coeff_map]
  have hG_coeff_ne0 : ∀ i : ℕ, a.coeff i ≠ 0 ∨ b.coeff i ≠ 0 → G.coeff i ≠ 0 := by
    intro i hi h0
    rw [hG_coeff i, sub_eq_zero] at h0
    have hval : algebraMap k (RatFunc k) (a.coeff i) = f * algebraMap k (RatFunc k) (b.coeff i) :=
      congrArg Subtype.val h0
    rcases hi with hai | hbi
    · by_cases hbi0 : b.coeff i = 0
      · rw [hbi0, map_zero, mul_zero] at hval
        exact hai ((map_eq_zero_iff _ (RingHom.injective _)).mp hval)
      · have hf_eq : f = algebraMap k (RatFunc k) (a.coeff i / b.coeff i) := by
          rw [map_div₀, eq_div_iff ((map_ne_zero_iff _ (RingHom.injective _)).mpr hbi0)]
          exact hval.symm
        exact hf (hf_eq ▸ isAlgebraic_algebraMap _)
    · have hf_eq : f = algebraMap k (RatFunc k) (a.coeff i / b.coeff i) := by
        rw [map_div₀, eq_div_iff ((map_ne_zero_iff _ (RingHom.injective _)).mpr hbi)]
        exact hval.symm
      exact hf (hf_eq ▸ isAlgebraic_algebraMap _)
  have hG_ne0 : G ≠ 0 := by
    intro h0
    have hcoeff0 : G.coeff a.natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
    exact hG_coeff_ne0 a.natDegree (Or.inl (Polynomial.leadingCoeff_ne_zero.mpr ha0)) hcoeff0
  have hG_deg : G.natDegree = max a.natDegree b.natDegree := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [hG_coeff i]
      have hi1 : a.natDegree < i := lt_of_le_of_lt (le_max_left _ _) hi
      have hi2 : b.natDegree < i := lt_of_le_of_lt (le_max_right _ _) hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi1, Polynomial.coeff_eq_zero_of_natDegree_lt hi2]
      simp
    · apply max_le
      · exact Polynomial.le_natDegree_of_ne_zero
          (hG_coeff_ne0 a.natDegree (Or.inl (Polynomial.leadingCoeff_ne_zero.mpr ha0)))
      · exact Polynomial.le_natDegree_of_ne_zero
          (hG_coeff_ne0 b.natDegree (Or.inr (Polynomial.leadingCoeff_ne_zero.mpr hb0)))
  -- X is algebraic over Kf, and RatFunc k = Kf(X), so RatFunc k is finite over Kf!
  have hX_int : IsIntegral Kf (RatFunc.X : RatFunc k) :=
    (isAlgebraic_iff_isIntegral.mp ⟨G, hG_ne0, hGX⟩)
  have htop : IntermediateField.adjoin Kf ({(RatFunc.X : RatFunc k)} : Set (RatFunc k)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    rw [← RatFunc.num_div_denom z]
    have hpoly : ∀ R : Polynomial k, algebraMap (Polynomial k) (RatFunc k) R ∈
        IntermediateField.adjoin Kf ({(RatFunc.X : RatFunc k)} : Set (RatFunc k)) := fun R => by
      have h1 : algebraMap (Polynomial k) (RatFunc k) R =
          ∑ i ∈ Finset.range (R.natDegree + 1), RatFunc.C (R.coeff i) * (RatFunc.X : RatFunc k) ^ i := by
        conv_lhs => rw [R.as_sum_range]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      rw [h1]
      refine sum_mem fun i _ => mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self Kf _) i)
      exact (IntermediateField.adjoin Kf ({(RatFunc.X : RatFunc k)} : Set (RatFunc k))).algebraMap_mem
        ⟨RatFunc.C (R.coeff i), Kf.algebraMap_mem (R.coeff i)⟩
    exact div_mem (hpoly z.num) (hpoly z.denom)
  have hfin : Module.Finite Kf (RatFunc k) := by
    have h1 : FiniteDimensional Kf ↥(IntermediateField.adjoin Kf ({(RatFunc.X : RatFunc k)} : Set (RatFunc k))) :=
      IntermediateField.adjoin.finiteDimensional hX_int
    let e : ↥(IntermediateField.adjoin Kf ({(RatFunc.X : RatFunc k)} : Set (RatFunc k))) ≃ₗ[Kf] RatFunc k :=
      (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv |>.toLinearEquiv
    exact Module.Finite.equiv e
  refine ⟨hfin, ?_⟩
  -- Prove G is irreducible over Kf, hence [RatFunc k : Kf] = G.natDegree = max a.natDegree b.natDegree ≥ a.natDegree!
  -- Identify Kf ≃ₐ[k] RatFunc k via f ↦ Y so we can apply Gauss's Lemma in k[Y][T]!
  have hKf_iso : ∃ e : RatFunc k ≃ₐ[k] ↥Kf, e RatFunc.X = fKf := by
    let ev : Polynomial k →ₐ[k] ↥Kf := Polynomial.aeval fKf
    have hev_inj : Function.Injective ev := by
      rw [injective_iff_map_eq_zero]
      intro P hP
      by_contra hP0
      apply hf
      refine ⟨P, hP0, ?_⟩
      have h1 : Kf.val (Polynomial.aeval fKf P) = 0 := by rw [hP, map_zero]
      rwa [← Polynomial.aeval_algHom_apply] at h1
    let emb : RatFunc k →+* ↥Kf := IsFractionRing.lift hev_inj
    have hemb_comm : ∀ c : k, emb (algebraMap k (RatFunc k) c) = algebraMap k ↥Kf c := fun c => by
      change emb (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C c)) = _
      rw [IsFractionRing.lift_algebraMap]; simp [ev]
    let embA : RatFunc k →ₐ[k] ↥Kf := { emb with commutes' := hemb_comm }
    have hsurj : Function.Surjective embA := by
      intro ⟨z, hz⟩
      have hle : Kf ≤ (embA.fieldRange.map (Kf.val)) := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        refine ⟨fKf, ⟨RatFunc.X, ?_⟩, rfl⟩
        change emb (algebraMap (Polynomial k) (RatFunc k) Polynomial.X) = fKf
        rw [IsFractionRing.lift_algebraMap]; simp [ev]
      obtain ⟨w, ⟨q, hq⟩, hw⟩ := hle hz
      exact ⟨q, Subtype.ext (show (embA q : RatFunc k) = z from (congrArg Subtype.val hq).trans hw)⟩
    refine ⟨AlgEquiv.ofBijective embA ⟨emb.injective, hsurj⟩, ?_⟩
    change emb (algebraMap (Polynomial k) (RatFunc k) Polynomial.X) = fKf
    rw [IsFractionRing.lift_algebraMap]; simp [ev]
  obtain ⟨e, heX⟩ := hKf_iso
  -- Pull G back along e.symm to H(T) = a(T) - Y * b(T) ∈ (RatFunc k)[T], which is image of H₀ ∈ k[Y][T]!
  let H0 : Polynomial (Polynomial k) :=
    a.map Polynomial.C - Polynomial.C Polynomial.X * b.map Polynomial.C
  have hH0_map : H0.map (algebraMap (Polynomial k) (RatFunc k)) = G.map e.symm.toRingHom := by
    ext i
    simp only [H0, G, Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_C_mul, map_sub, map_mul]
    have h1 : e.symm.toRingHom (algebraMap k Kf (a.coeff i)) = algebraMap k (RatFunc k) (a.coeff i) := e.symm.commutes _
    have h2 : e.symm.toRingHom (algebraMap k Kf (b.coeff i)) = algebraMap k (RatFunc k) (b.coeff i) := e.symm.commutes _
    have h3 : e.symm.toRingHom fKf = RatFunc.X := by change e.symm fKf = _; rw [← heX, e.symm_apply_apply]
    rw [h1, h2, h3, RatFunc.algebraMap_C, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rfl
  -- Prove H0 is primitive and irreducible in k[Y][T]!
  have hH0_prim : H0.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    -- Evaluate coeff in T: r ∣ a.coeff i - Y * b.coeff i in k[Y] for every i!
    -- Wait: if r is non-constant in Y, r ∣ (c - Y d) for all (c, d) = (a_i, b_i).
    -- In fact, swap variables: in k[T][Y], H0 corresponds to a(T) - Y * b(T), degree 1 in Y!
    -- Direct check for r ∈ k[Y]: if r ∣ H0, then for every i, r ∣ C(a_i) - X * C(b_i) in k[Y]!
    have hdvd_i : ∀ i : ℕ, r ∣ Polynomial.C (a.coeff i) - Polynomial.X * Polynomial.C (b.coeff i) := by
      intro i
      obtain ⟨Q, hQ⟩ := hr
      refine ⟨Q.coeff i, ?_⟩
      have h1 := congrArg (fun P => P.coeff i) hQ
      simpa [H0, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map] using h1
    by_contra hnotu
    have hr0 : r ≠ 0 := by
      intro h0; subst h0
      have := hdvd_i a.natDegree
      rw [zero_dvd_iff] at this
      have hc0 := congrArg (fun p : Polynomial k => p.coeff 0) this
      simp at hc0
      exact ha0 hc0
    have hr_deg : 1 ≤ r.natDegree := by
      by_contra hlt
      have hd0 : r.natDegree = 0 := by omega
      apply hnotu
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.isUnit_C]
      refine isUnit_iff_ne_zero.mpr (fun h0 => hr0 ?_)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h0, map_zero]
    have hb_some : ∃ j, b.coeff j ≠ 0 := ⟨b.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hb0⟩
    obtain ⟨j, hbj⟩ := hb_some
    have hlin_ne : Polynomial.C (a.coeff j) - Polynomial.X * Polynomial.C (b.coeff j) ≠ 0 := by
      intro h0
      have hc1 := congrArg (fun p : Polynomial k => p.coeff 1) h0
      simp at hc1
      exact hbj hc1
    have hlin_deg : (Polynomial.C (a.coeff j) - Polynomial.X * Polynomial.C (b.coeff j)).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      calc (Polynomial.X * Polynomial.C (b.coeff j)).natDegree
          ≤ Polynomial.X.natDegree + (Polynomial.C (b.coeff j)).natDegree := Polynomial.natDegree_mul_le
        _ = 1 := by simp
    have hr_deg1 : r.natDegree = 1 := le_antisymm
      (le_trans (Polynomial.natDegree_le_of_dvd (hdvd_i j) hlin_ne) hlin_deg) hr_deg
    -- Since deg r = 1, r has a root λ ∈ k!
    let lam : k := -r.coeff 0 / r.coeff 1
    have hr1 : r.coeff 1 ≠ 0 := by
      rw [← hr_deg1]; exact Polynomial.leadingCoeff_ne_zero.mpr hr0
    have hrlam : r.eval lam = 0 := by
      rw [Polynomial.eval_eq_sum_range, hr_deg1, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, mul_one, pow_one, lam]
      field_simp [hr1]; ring
    -- Since r ∣ C(a_i) - X * C(b_i) for all i, evaluating at lam gives a.coeff i = lam * b.coeff i!
    have ha_eq : a = Polynomial.C lam * b := by
      ext i
      obtain ⟨q, hq⟩ := hdvd_i i
      have hev := congrArg (Polynomial.eval lam) hq
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        hrlam, zero_mul] at hev
      rw [Polynomial.coeff_C_mul]
      exact sub_eq_zero.mp hev
    -- Contradicts hf (f = a / b = C lam is algebraic over k)!
    apply hf
    have hf_eq : f = algebraMap k (RatFunc k) lam := by
      rw [← RatFunc.num_div_denom f, show f.num = a from rfl, show f.denom = b from rfl, ha_eq, map_mul]
      have hfb : algebraMap (Polynomial k) (RatFunc k) b ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
      rw [mul_div_cancel_right₀ _ hfb]; rfl
    exact hf_eq ▸ isAlgebraic_algebraMap lam
  -- Also H0 is irreducible in k[Y][T]!
  have hH0_irr : Irreducible H0 := by
    -- Any factorization H0 = U * V in k[Y][T] has total Y-degree 1, so one factor lies in k[T]!
    -- Since IsCoprime a b, a factor in k[T] dividing a - Y * b divides both a and b, hence is a unit!
    have hH0_ne : H0 ≠ 0 := fun h0 => by
      have := hH0_map; rw [h0, Polynomial.map_zero] at this
      exact hG_ne0 (Polynomial.map_injective e.symm.toRingHom e.symm.injective (by simpa using this.symm))
    have hH0_notu : ¬ IsUnit H0 := by
      intro hu
      have hdeg0 : H0.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hG0 : G.natDegree = 0 := by
        have h1 := congrArg Polynomial.natDegree hH0_map
        rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (Polynomial k) (RatFunc k)),
          Polynomial.natDegree_map_eq_of_injective e.symm.injective, hdeg0] at h1
        exact h1.symm
      rw [hG_deg] at hG0
      have ha_d0 : a.natDegree = 0 := Nat.eq_zero_of_le_zero (hG0 ▸ le_max_left _ _)
      have hb_d0 : b.natDegree = 0 := Nat.eq_zero_of_le_zero (hG0 ▸ le_max_right _ _)
      apply hf
      have hf_eq : f = algebraMap k (RatFunc k) (a.coeff 0 / b.coeff 0) := by
        rw [← RatFunc.num_div_denom f, show f.num = a from rfl, show f.denom = b from rfl,
          Polynomial.eq_C_of_natDegree_eq_zero ha_d0, Polynomial.eq_C_of_natDegree_eq_zero hb_d0]
        simp [RatFunc.algebraMap_C, map_div₀]
      exact hf_eq ▸ isAlgebraic_algebraMap _
    refine ⟨hH0_notu, fun U V hUV => ?_⟩
    -- Use the evaluation ring hom k[Y][T] ≃+* k[T][Y] (swap X and C X)!
    let swap : Polynomial (Polynomial k) →+* Polynomial (Polynomial k) :=
      Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C) (Polynomial.C Polynomial.X)
    have hswap_C : ∀ p : Polynomial k, swap (Polynomial.C p) = p.map Polynomial.C := fun p =>
      Polynomial.eval₂_C _ _
    have hswap_X : swap Polynomial.X = Polynomial.C Polynomial.X := Polynomial.eval₂_X _ _
    have hswap_mapC : ∀ p : Polynomial k, swap (p.map Polynomial.C) = Polynomial.C p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [Polynomial.map_add, map_add, hp, hq, map_add]
      | monomial n c =>
        rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          hswap_C, hswap_X, Polynomial.map_C, ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
    have hswap_H0 : swap H0 = Polynomial.C a - Polynomial.X * Polynomial.C b := by
      simp only [H0, map_sub, map_mul, hswap_mapC, hswap_C, Polynomial.map_X]
    have hswap_UV : Polynomial.C a - Polynomial.X * Polynomial.C b = swap U * swap V := by
      rw [← hswap_H0, hUV, map_mul]
    have hdeg_lhs : (Polynomial.C a - Polynomial.X * Polynomial.C b).natDegree = 1 := by
      have h1 : (Polynomial.C a - Polynomial.X * Polynomial.C b).coeff 1 = -b := by simp
      have hle : (Polynomial.C a - Polynomial.X * Polynomial.C b).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
        calc (Polynomial.X * Polynomial.C b).natDegree
            ≤ Polynomial.X.natDegree + (Polynomial.C b).natDegree := Polynomial.natDegree_mul_le
          _ = 1 := by simp
      exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [h1]; exact neg_ne_zero.mpr hb0))
    have hU0 : swap U ≠ 0 := fun h => by
      rw [h, zero_mul] at hswap_UV
      have := congrArg Polynomial.natDegree hswap_UV; rw [hdeg_lhs, Polynomial.natDegree_zero] at this; omega
    have hV0 : swap V ≠ 0 := fun h => by
      rw [h, mul_zero] at hswap_UV
      have := congrArg Polynomial.natDegree hswap_UV; rw [hdeg_lhs, Polynomial.natDegree_zero] at this; omega
    have hdeg_sum : (swap U).natDegree + (swap V).natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hU0 hV0, ← hswap_UV, hdeg_lhs]
    have hswap_invol : ∀ W : Polynomial (Polynomial k), swap (swap W) = W := by
      intro W
      induction W using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hswap_C, hswap_X,
          map_mul, map_pow, hswap_mapC, hswap_C, Polynomial.map_X]
    have hunit_of_deg0 : ∀ W : Polynomial (Polynomial k), W ∣ H0 → (swap W).natDegree = 0 → IsUnit W := by
      intro W hWd hW0
      set p0 := (swap W).coeff 0
      have hswapW : swap W = Polynomial.C p0 := Polynomial.eq_C_of_natDegree_eq_zero hW0
      have hW_eq : W = p0.map Polynomial.C := by
        have := congrArg swap hswapW
        rw [hswap_invol, hswap_C] at this
        exact this
      obtain ⟨Q, hQ⟩ := hWd
      have hswapQ : Polynomial.C a - Polynomial.X * Polynomial.C b = Polynomial.C p0 * swap Q := by
        rw [← hswap_H0, hQ, map_mul, hswapW]
      have hp0_a : p0 ∣ a := by
        have hc0 := congrArg (fun R => R.coeff 0) hswapQ
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          sub_zero, Polynomial.coeff_C_mul] at hc0
        exact ⟨(swap Q).coeff 0, hc0⟩
      have hp0_b : p0 ∣ b := by
        have hc1 := congrArg (fun R => R.coeff 1) hswapQ
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_succ, zero_sub,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul] at hc1
        exact ⟨-((swap Q).coeff 1), by linear_combination -hc1⟩
      have hp0_unit : IsUnit p0 := isUnit_of_dvd_one (hcop.isUnit_of_dvd' hp0_a hp0_b |>.dvd)
      rw [hW_eq]
      exact hp0_unit.map (Polynomial.mapRingHom Polynomial.C)
    rcases (by omega : (swap U).natDegree = 0 ∨ (swap V).natDegree = 0) with hUdeg0 | hVdeg0
    · exact Or.inl (hunit_of_deg0 U ⟨V, hUV⟩ hUdeg0)
    · exact Or.inr (hunit_of_deg0 V ⟨U, by rw [hUV, mul_comm]⟩ hVdeg0)
  -- By Gauss's Lemma, H0.map (algebraMap k[Y] (RatFunc k)) = G.map e.symm is irreducible, hence G is irreducible!
  have hH0_map_irr : Irreducible (H0.map (algebraMap (Polynomial k) (RatFunc k))) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hH0_prim).mp hH0_irr
  have hG_irr : Irreducible G := by
    rw [hH0_map] at hH0_map_irr
    have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id ↥Kf :=
      RingHom.ext fun x => e.apply_symm_apply x
    refine ⟨fun hu => hH0_map_irr.not_isUnit (hu.map (Polynomial.mapRingHom e.symm.toRingHom)),
      fun U V hUV => ?_⟩
    have hUV' : G.map e.symm.toRingHom = U.map e.symm.toRingHom * V.map e.symm.toRingHom := by
      rw [hUV, Polynomial.map_mul]
    rcases hH0_map_irr.isUnit_or_isUnit hUV' with hU | hV
    · left
      have hU' := hU.map (Polynomial.mapRingHom e.toRingHom)
      have hUb : (U.map e.symm.toRingHom).map e.toRingHom = U := by
        rw [Polynomial.map_map, hcomp, Polynomial.map_id]
      change IsUnit ((U.map e.symm.toRingHom).map e.toRingHom) at hU'
      rwa [hUb] at hU'
    · right
      have hV' := hV.map (Polynomial.mapRingHom e.toRingHom)
      have hVb : (V.map e.symm.toRingHom).map e.toRingHom = V := by
        rw [Polynomial.map_map, hcomp, Polynomial.map_id]
      change IsUnit ((V.map e.symm.toRingHom).map e.toRingHom) at hV'
      rwa [hVb] at hV'
  -- Since G is irreducible and G(X) = 0, minpoly Kf X is associated to G, so their natDegrees match!
  have hmin_dvd : minpoly Kf (RatFunc.X : RatFunc k) ∣ G := minpoly.dvd Kf _ hGX
  obtain ⟨q, hq⟩ := hmin_dvd
  have hmin_notu : ¬ IsUnit (minpoly Kf (RatFunc.X : RatFunc k)) :=
    (minpoly.irreducible hX_int).not_isUnit
  have hqu : IsUnit q := (hG_irr.isUnit_or_isUnit hq).resolve_left hmin_notu
  have hmin_deg : (minpoly Kf (RatFunc.X : RatFunc k)).natDegree = G.natDegree := by
    rw [hq, Polynomial.natDegree_mul (minpoly.ne_zero hX_int) hqu.ne_zero,
      Polynomial.natDegree_eq_zero_of_isUnit hqu, add_zero]
  have hfinrank : Module.finrank Kf (RatFunc k) = (minpoly Kf (RatFunc.X : RatFunc k)).natDegree := by
    let eTop : ↥(IntermediateField.adjoin Kf ({(RatFunc.X : RatFunc k)} : Set (RatFunc k))) ≃ₗ[Kf] RatFunc k :=
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv
    rw [← LinearEquiv.finrank_eq eTop, IntermediateField.adjoin.finrank hX_int]
  rw [hfinrank, hmin_deg, hG_deg]

/-- **Order-degree bound on `ℙ¹_k`**: for every nonzero nonconstant `f ∈ RatFunc k`,
`ordAtZero f ≤ [k(X) : k(f)]`. -/
theorem ordAtZero_le_finrank {f : RatFunc k} (hf0 : f ≠ 0) (hf : ¬ IsAlgebraic k f) :
    ordAtZero f ≤
      ((Module.finrank (IntermediateField.adjoin k ({f} : Set (RatFunc k))) (RatFunc k) : ℕ) :
        WithTop ℤ) := by
  classical
  rw [ordAtZero, ite_eq_right_iff.mpr (fun h => (hf0 h).elim)]
  have hdeg : f.num.natDegree ≤
      Module.finrank (IntermediateField.adjoin k ({f} : Set (RatFunc k))) (RatFunc k) := by
    rw [(finite_and_deg_over_adjoin_ratFunc hf).2]
    exact le_max_left _ _
  have htrail : f.num.natTrailingDegree ≤ f.num.natDegree :=
    Polynomial.natTrailingDegree_le_natDegree f.num
  have hle_int : (f.num.natTrailingDegree : ℤ) - (f.denom.natTrailingDegree : ℤ) ≤
      (Module.finrank (IntermediateField.adjoin k ({f} : Set (RatFunc k))) (RatFunc k) : ℤ) := by
    omega
  exact_mod_cast hle_int

/-- For every rational function `f ∈ RatFunc k`, `funcDeg k f ≤ max f.num.natDegree f.denom.natDegree`. -/
theorem funcDeg_ratFunc_le_max (f : RatFunc k) :
    funcDeg k f ≤ max f.num.natDegree f.denom.natDegree := by
  classical
  unfold funcDeg
  split_ifs with halg
  · exact Nat.zero_le _
  · exact (finite_and_deg_over_adjoin_ratFunc halg).2.le

/-- For every polynomial `P ∈ k[X]`, `funcDeg k (algebraMap P) ≤ P.natDegree`. -/
theorem funcDeg_ratFunc_poly_le (P : Polynomial k) :
    funcDeg k (algebraMap (Polynomial k) (RatFunc k) P) ≤ P.natDegree := by
  have h := funcDeg_ratFunc_le_max (algebraMap (Polynomial k) (RatFunc k) P)
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, Polynomial.natDegree_one] at h
  exact le_trans h (max_le le_rfl (Nat.zero_le _))

/-- For every quotient `P / Q` (`Q ≠ 0`) in `RatFunc k`, `funcDeg k (P / Q) ≤ max P.natDegree Q.natDegree`. -/
theorem funcDeg_ratFunc_div_le (P Q : Polynomial k) (hQ : Q ≠ 0) :
    funcDeg k (algebraMap (Polynomial k) (RatFunc k) P /
      algebraMap (Polynomial k) (RatFunc k) Q) ≤ max P.natDegree Q.natDegree := by
  set f := algebraMap (Polynomial k) (RatFunc k) P / algebraMap (Polynomial k) (RatFunc k) Q
  by_cases hf : f = 0
  · classical
    rw [hf]; unfold funcDeg
    rw [ite_eq_left_iff.mpr (fun h => (h isAlgebraic_zero).elim)]
    exact Nat.zero_le _
  · have hP : P ≠ 0 := by
      intro h0; apply hf; simp [f, h0]
    have hQalg : algebraMap (Polynomial k) (RatFunc k) Q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ
    have hfd : algebraMap (Polynomial k) (RatFunc k) f.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr f.denom_ne_zero
    have hcross : f.num * Q = P * f.denom := by
      apply IsFractionRing.injective (Polynomial k) (RatFunc k)
      rw [map_mul, map_mul]
      have h1 : algebraMap (Polynomial k) (RatFunc k) f.num /
          algebraMap (Polynomial k) (RatFunc k) f.denom =
          algebraMap (Polynomial k) (RatFunc k) P / algebraMap (Polynomial k) (RatFunc k) Q := by
        rw [RatFunc.num_div_denom f]
      exact (div_eq_div_iff hfd hQalg).mp h1
    have hcop : IsCoprime f.num f.denom := RatFunc.isCoprime_num_denom f
    have hnum_dvd : f.num ∣ P := hcop.dvd_of_dvd_mul_right ⟨Q, hcross.symm⟩
    have hden_dvd : f.denom ∣ Q := hcop.symm.dvd_of_dvd_mul_left ⟨P, by rw [hcross, mul_comm]⟩
    have h1 : f.num.natDegree ≤ P.natDegree := Polynomial.natDegree_le_of_dvd hnum_dvd hP
    have h2 : f.denom.natDegree ≤ Q.natDegree := Polynomial.natDegree_le_of_dvd hden_dvd hQ
    exact le_trans (funcDeg_ratFunc_le_max f) (max_le_max h1 h2)

end VanishingOrderAndDegree

/-! ### Section 4: Open Residue Disc Type-II Data (`mkBerkovichDiscDataOfPoly`) -/

section OpenDiscData

variable {L : Type u} [Field L] (v : Valuation L ℝ≥0)

/-- If the first `N + 1` coefficients of an integral polynomial `P ∈ L[X]` lie in `𝔪_L`,
then its reduction `redPoly v P` vanishes to order at least `N + 1` at `0 ∈ ℙ¹_{k_L}`. -/
theorem ordAtZero_redPoly_ge_of_coeffs_lt (P : Polynomial L) (hP : polyGaussVal v 1 P ≤ 1)
    (N : ℕ) (hlt : ∀ n : ℕ, n ≤ N → v (P.coeff n) < 1) :
    ((N + 1 : ℕ) : WithTop ℤ) ≤
      ordAtZero (algebraMap (Polynomial (ResField v)) (RatFunc (ResField v)) (redPoly v P hP)) := by
  by_cases hR : redPoly v P hP = 0
  · rw [hR, map_zero, ordAtZero_zero]; exact le_top
  · rw [ordAtZero_poly hR]
    have hge : N + 1 ≤ (redPoly v P hP).natTrailingDegree := by
      by_contra hlt'
      have hle : (redPoly v P hP).natTrailingDegree ≤ N := by omega
      have hne0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hR
      rw [coeff_redPoly] at hne0
      exact hne0 ((resMap_eq_zero_iff v _).mpr (hlt _ hle))
    have hge_int : ((N + 1 : ℕ) : ℤ) ≤ ((redPoly v P hP).natTrailingDegree : ℤ) := by
      exact_mod_cast hge
    exact_mod_cast hge_int

/-- Transport of `IsAlgebraic` along `resFieldGaussEquivRatFunc v` with respect to `⊥`. -/
private lemma isAlgebraic_bot_iff_ratFunc (x : ResField (unitGaussVal v)) :
    letI := resFieldAlgebraOfExtends v (unitGaussVal v) (gaussVal_algebraMap v one_pos)
    IsAlgebraic (↥(⊥ : IntermediateField (ResField v) (ResField (unitGaussVal v)))) x ↔
      IsAlgebraic (ResField v) (resFieldGaussEquivRatFunc v x) := by
  let _ := resFieldAlgebraOfExtends v (unitGaussVal v) (gaussVal_algebraMap v one_pos)
  let e := resFieldGaussEquivRatFunc v
  let bot := (⊥ : IntermediateField (ResField v) (ResField (unitGaussVal v)))
  let bEq : ↥bot ≃ₐ[ResField v] ResField v :=
    IntermediateField.botEquiv (ResField v) (ResField (unitGaussVal v))
  constructor
  · rintro ⟨P, hP0, hPx⟩
    refine ⟨P.map bEq.toRingHom, ?_, ?_⟩
    · intro h0
      exact hP0 (Polynomial.map_injective bEq.toRingHom bEq.injective (by simpa using h0))
    · have heval : e (Polynomial.aeval x P) = Polynomial.aeval (e x) (P.map bEq.toRingHom) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
        change e.toRingHom (Polynomial.eval₂ (algebraMap (↥bot) (ResField (unitGaussVal v))) x P) = _
        rw [Polynomial.hom_eval₂]
        congr 1
        refine RingHom.ext fun c => ?_
        have hc : (c : ResField (unitGaussVal v)) = algebraMap (ResField v) (ResField (unitGaussVal v)) (bEq c) := by
          have := bEq.symm_apply_apply c
          exact (congrArg Subtype.val this).symm
        change e (c : ResField (unitGaussVal v)) = algebraMap (ResField v) (RatFunc (ResField v)) (bEq c)
        rw [hc, e.commutes]
      rw [← heval, hPx, map_zero]
  · rintro ⟨Q, hQ0, hQx⟩
    refine ⟨Q.map (algebraMap (ResField v) ↥bot), ?_, ?_⟩
    · intro h0
      exact hQ0 (Polynomial.map_injective _ (algebraMap (ResField v) ↥bot).injective (by simpa using h0))
    · apply e.injective
      rw [map_zero]
      have heval : e (Polynomial.aeval x (Q.map (algebraMap (ResField v) ↥bot))) =
          Polynomial.aeval (e x) Q := by
        rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, Polynomial.aeval_def]
        change e.toRingHom (Polynomial.eval₂ (algebraMap (ResField v) (ResField (unitGaussVal v))) x Q) = _
        rw [Polynomial.hom_eval₂]
        congr 1
        refine RingHom.ext fun c => e.commutes c
      rw [heval, hQx]

/-- `finrank` over `⊥(x)` in `ResField (unitGaussVal v)` equals `finrank` over `k(e x)` in `RatFunc k`. -/
private lemma finrank_adjoin_bot_eq_ratFunc (x : ResField (unitGaussVal v)) :
    letI := resFieldAlgebraOfExtends v (unitGaussVal v) (gaussVal_algebraMap v one_pos)
    Module.finrank
      (IntermediateField.adjoin (↥(⊥ : IntermediateField (ResField v) (ResField (unitGaussVal v))))
        ({x} : Set (ResField (unitGaussVal v))))
      (ResField (unitGaussVal v)) =
    Module.finrank
      (IntermediateField.adjoin (ResField v) ({resFieldGaussEquivRatFunc v x} : Set (RatFunc (ResField v))))
      (RatFunc (ResField v)) := by
  let _ := resFieldAlgebraOfExtends v (unitGaussVal v) (gaussVal_algebraMap v one_pos)
  let e := resFieldGaussEquivRatFunc v
  let bot := (⊥ : IntermediateField (ResField v) (ResField (unitGaussVal v)))
  let bEq : ↥bot ≃ₐ[ResField v] ResField v :=
    IntermediateField.botEquiv (ResField v) (ResField (unitGaussVal v))
  let A₁ := IntermediateField.adjoin (↥bot) ({x} : Set (ResField (unitGaussVal v)))
  let B₂ := IntermediateField.adjoin (ResField v) ({e x} : Set (RatFunc (ResField v)))
  have hfwd : ∀ z ∈ A₁, e z ∈ B₂ := by
    let S₁ : IntermediateField (↥bot) (ResField (unitGaussVal v)) :=
      { B₂.toSubfield.comap e.toRingHom with
        algebraMap_mem' := fun c => by
          change e (c : ResField (unitGaussVal v)) ∈ B₂
          have hc : (c : ResField (unitGaussVal v)) =
              algebraMap (ResField v) (ResField (unitGaussVal v)) (bEq c) := by
            have := bEq.symm_apply_apply c
            exact (congrArg Subtype.val this).symm
          rw [hc, e.commutes]
          exact B₂.algebraMap_mem _ }
    have hle : A₁ ≤ S₁ := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact IntermediateField.mem_adjoin_simple_self (ResField v) (e x)
    exact fun z hz => hle hz
  have hbwd : ∀ w ∈ B₂, e.symm w ∈ A₁ := by
    let S₂ : IntermediateField (ResField v) (RatFunc (ResField v)) :=
      { A₁.toSubfield.comap e.symm.toRingHom with
        algebraMap_mem' := fun c => by
          change e.symm (algebraMap (ResField v) (RatFunc (ResField v)) c) ∈ A₁
          rw [e.symm.commutes]
          exact A₁.algebraMap_mem ⟨algebraMap (ResField v) _ c, bot.algebraMap_mem c⟩ }
    have hle : B₂ ≤ S₂ := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      change e.symm (e x) ∈ A₁
      rw [e.symm_apply_apply]
      exact IntermediateField.mem_adjoin_simple_self (↥bot) x
    exact fun w hw => hle hw
  let i : ↥A₁ ≃+* ↥B₂ :=
    { toFun := fun z => ⟨e z.1, hfwd z.1 z.2⟩
      invFun := fun w => ⟨e.symm w.1, hbwd w.1 w.2⟩
      left_inv := fun z => Subtype.ext (e.symm_apply_apply z.1)
      right_inv := fun w => Subtype.ext (e.apply_symm_apply w.1)
      map_mul' := fun z₁ z₂ => Subtype.ext (map_mul e z₁.1 z₂.1)
      map_add' := fun z₁ z₂ => Subtype.ext (map_add e z₁.1 z₂.1) }
  exact Algebra.finrank_eq_of_equiv_equiv i e.toRingEquiv (RingHom.ext fun _ => rfl)

/-- **General Open Residue Disc Type-II Data** (`paper.tex` §3.4, BPR §5):
For ANY rank-1 valued field `(L, v)` and ANY nonzero polynomial `P ∈ L[X]` with `P.natDegree ≤ N`,
constructs genuine `BerkovichDiscData.{u} v N` with `FuncField = RatFunc L`, `v_eta = unitGaussVal v`,
residue curve `C_η ≅ ℙ¹_{k_L}`, vanishing order `ordAtZero`, Gauss supremum `v_eta h = ⨆ n, v (P.coeff n)`,
and genuine Taylor vanishing-order lower bound `ordAtDisc_ge_of_taylor_lt`. -/
def mkBerkovichDiscDataOfPoly (N : ℕ) (P : Polynomial L) (hP0 : P ≠ 0) (hPdeg : P.natDegree ≤ N) :
    BerkovichDiscData.{u} v N :=
  letI := resFieldAlgebraOfExtends v (unitGaussVal v) (gaussVal_algebraMap v one_pos)
  let c : L := Classical.choose (exists_normalizer_poly v hP0)
  have hc : c ≠ 0 ∧ v c = polyGaussVal v 1 P := Classical.choose_spec (exists_normalizer_poly v hP0)
  { L' := L
    v' := v
    v'_extends := fun _ => rfl
    FuncField := RatFunc L
    v_eta := unitGaussVal v
    v_eta_extends := gaussVal_algebraMap v one_pos
    resConstField := ⊥
    resConstField_relAlgClosed := fun x hx => by
      have halg : IsAlgebraic (ResField v) (resFieldGaussEquivRatFunc v x) :=
        (isAlgebraic_bot_iff_ratFunc v x).mp hx
      obtain ⟨c₀, hc₀⟩ := ratFunc_mem_range_C_of_isAlgebraic halg
      have heq : resFieldGaussEquivRatFunc v x =
          resFieldGaussEquivRatFunc v (algebraMap (ResField v) (ResField (unitGaussVal v)) c₀) := by
        rw [(resFieldGaussEquivRatFunc v).commutes]
        exact hc₀.symm
      rw [(resFieldGaussEquivRatFunc v).injective heq]
      exact IntermediateField.algebraMap_mem ⊥ c₀
    ordAtDisc := fun x => ordAtZero (resFieldGaussEquivRatFunc v x)
    ordAtDisc_zero := by rw [map_zero, ordAtZero_zero]
    ordAtDisc_const := fun x hx hx0 => by
      obtain ⟨c₀, rfl⟩ := IntermediateField.mem_bot.mp hx
      have hc0 : c₀ ≠ 0 := fun h0 => hx0 (by rw [h0, map_zero])
      rw [(resFieldGaussEquivRatFunc v).commutes]
      exact ordAtZero_C hc0
    ordAtDisc_le_deg := fun x hx0 hnalg => by
      have hy0 : resFieldGaussEquivRatFunc v x ≠ 0 :=
        (map_ne_zero_iff _ (resFieldGaussEquivRatFunc v).injective).mpr hx0
      have hynalg : ¬ IsAlgebraic (ResField v) (resFieldGaussEquivRatFunc v x) := by
        rwa [← isAlgebraic_bot_iff_ratFunc v x]
      rw [finrank_adjoin_bot_eq_ratFunc v x]
      exact ordAtZero_le_finrank hy0 hynalg
    h := algebraMap (Polynomial L) (RatFunc L) P
    h_ne_zero := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hP0
    finite_over_h := fun hnalg => (finite_and_deg_over_adjoin_ratFunc hnalg).1
    deg_h_le := le_trans (funcDeg_ratFunc_poly_le P) hPdeg
    taylorCoeff := fun n => P.coeff n
    bddAbove_coeffs := ⟨polyGaussVal v 1 P, by
      rintro y ⟨n, rfl⟩
      simpa using le_polyGaussVal v 1 P n⟩
    v_eta_eq_iSup := by
      rw [gaussVal_algebraMap_poly]
      have hbdd : BddAbove (Set.range (fun n : ℕ => v (P.coeff n))) :=
        ⟨polyGaussVal v 1 P, by rintro y ⟨n, rfl⟩; simpa using le_polyGaussVal v 1 P n⟩
      apply le_antisymm
      · obtain ⟨i, _, hi⟩ := exists_attaining_polyGaussVal v (r := 1) hP0
        rw [one_pow, mul_one] at hi
        rw [← hi]
        exact le_ciSup hbdd i
      · exact ciSup_le fun n => by simpa using le_polyGaussVal v 1 P n
    normalizer := c
    normalizer_val := by rw [hc.2, gaussVal_algebraMap_poly]
    ordAtDisc_ge_of_taylor_lt := fun hlt => by
      have hPn : polyGaussVal v 1 (Polynomial.C c⁻¹ * P) ≤ 1 := by
        rw [polyGaussVal_mul v one_pos, polyGaussVal_C, map_inv₀, hc.2,
          inv_mul_cancel₀ (polyGaussVal_pos v one_pos hP0).ne']
      have heq_rat : algebraMap (Polynomial L) (RatFunc L) P / algebraMap L (RatFunc L) c =
          algebraMap (Polynomial L) (RatFunc L) (Polynomial.C c⁻¹ * P) := by
        have hc_alg : algebraMap L (RatFunc L) c = algebraMap (Polynomial L) (RatFunc L) (Polynomial.C c) :=
          (RatFunc.algebraMap_C c).symm
        rw [hc_alg, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_inv₀, inv_mul_eq_div]
      have hsub : (⟨algebraMap (Polynomial L) (RatFunc L) P / algebraMap L (RatFunc L) c, by
          change unitGaussVal v _ ≤ 1
          have hpos : unitGaussVal v (algebraMap (Polynomial L) (RatFunc L) P) ≠ 0 :=
            (unitGaussVal v).ne_zero_iff.mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hP0)
          rw [map_div₀, gaussVal_algebraMap, hc.2, gaussVal_algebraMap_poly,
            div_self (polyGaussVal_pos v one_pos hP0).ne']⟩ : ValRing (unitGaussVal v)) =
          ⟨algebraMap (Polynomial L) (RatFunc L) (Polynomial.C c⁻¹ * P), by
            change unitGaussVal v _ ≤ 1; rwa [gaussVal_algebraMap_poly]⟩ :=
        Subtype.ext heq_rat
      rw [hsub, resFieldGaussEquivRatFunc_poly v (Polynomial.C c⁻¹ * P) hPn]
      apply ordAtZero_redPoly_ge_of_coeffs_lt v (Polynomial.C c⁻¹ * P) hPn N
      intro n hn
      rw [Polynomial.coeff_C_mul, map_mul, map_inv₀, hc.2]
      have hpos : 0 < polyGaussVal v 1 P := polyGaussVal_pos v one_pos hP0
      have hlt_n : v (P.coeff n) < polyGaussVal v 1 P := by
        simpa [gaussVal_algebraMap_poly] using hlt n hn
      rw [inv_mul_eq_div]
      exact (div_lt_one hpos).mpr hlt_n }

end OpenDiscData

/-! ### Section 5: Finite Algebraic Radius Extensions & Circle Type-II Points -/

section FiniteRadiusExtension

/-- Equip a rank-1 valued field `(L, v : Valuation L ℝ≥0)` with its induced ultrametric `NormedField`. -/
@[instance_reducible]
def normedFieldOfRankOneVal {L : Type u} [Field L] (v : Valuation L ℝ≥0) : NormedField L :=
  { (inferInstance : Field L) with
    norm x := (v x : ℝ)
    dist x y := (v (x - y) : ℝ)
    dist_self x := by simp
    dist_comm x y := by rw [← neg_sub, v.map_neg]
    dist_triangle x y z := by
      have h := v.map_add (x - y) (y - z)
      rw [sub_add_sub_cancel] at h
      exact_mod_cast le_trans h
        (max_le (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_left zero_le))
    eq_of_dist_eq_zero := fun {x y} hxy => by
      rw [← sub_eq_zero]
      have h0 : v (x - y) = 0 := NNReal.coe_eq_zero.mp hxy
      exact v.zero_iff.mp h0
    dist_eq x y := by rw [show -x + y = -(x - y) by ring, v.map_neg]
    norm_mul x y := by simp
    edist_dist x y := by rw [ENNReal.ofReal_eq_coe_nnreal] }

/-- Nontriviality of `v` upgrades `normedFieldOfRankOneVal v` to `NontriviallyNormedField L`. -/
@[instance_reducible]
def nontriviallyNormedFieldOfRankOneVal {L : Type u} [Field L] (v : Valuation L ℝ≥0)
    [hv : v.IsNontrivial] : NontriviallyNormedField L where
  __ := normedFieldOfRankOneVal v
  non_trivial := by
    obtain ⟨x, hx0, hx1⟩ := hv.exists_val_nontrivial
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · refine ⟨x⁻¹, ?_⟩
      show (1 : ℝ) < (v x⁻¹ : ℝ)
      rw [map_inv₀]
      have hpos : (0 : ℝ) < (v x : ℝ) := by exact_mod_cast zero_lt_iff.mpr hx0
      have hlt' : (v x : ℝ) < 1 := by exact_mod_cast hlt
      exact_mod_cast (one_lt_inv₀ hpos).mpr hlt'
    · exact ⟨x, show (1 : ℝ) < (v x : ℝ) from by exact_mod_cast hgt⟩

lemma isUltrametricDist_of_rankOneVal {L : Type u} [Field L] (v : Valuation L ℝ≥0) :
    @IsUltrametricDist L (normedFieldOfRankOneVal v).toDist :=
  @IsUltrametricDist.mk L (normedFieldOfRankOneVal v).toDist fun x y z => by
    show (v (x - z) : ℝ) ≤ max (v (x - y) : ℝ) (v (y - z) : ℝ)
    have h := v.map_add (x - y) (y - z)
    rw [sub_add_sub_cancel] at h
    exact_mod_cast h

lemma completeSpace_of_isCauchyCompleteRankOne {L : Type u} [Field L] (v : Valuation L ℝ≥0)
    (hcomp : IsCauchyCompleteRankOne v) :
    @CompleteSpace L (normedFieldOfRankOneVal v).toUniformSpace := by
  let _ : NormedField L := normedFieldOfRankOneVal v
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  rw [Metric.cauchySeq_iff] at hu
  have hcv : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → v (u m - u n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε : ℝ) (by exact_mod_cast hε)
    refine ⟨N, fun m n hm hn => ?_⟩
    have hlt : (v (u m - u n) : ℝ) < (ε : ℝ) := hN m hm n hn
    exact_mod_cast hlt
  obtain ⟨x, hx⟩ := hcomp u hcv
  refine ⟨x, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hx ⟨ε, hε.le⟩ (by exact_mod_cast hε)
  refine ⟨N, fun n hn => ?_⟩
  show (v (u n - x) : ℝ) < ε
  exact_mod_cast hN n hn

/-- Integer-exponent identity `Real.exp ((z : ℝ) * a) = (Real.exp a) ^ z`. -/
private lemma real_exp_int_mul (a : ℝ) (z : ℤ) : Real.exp ((z : ℝ) * a) = (Real.exp a) ^ z := by
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast]
    exact Real.exp_nat_mul a n
  | negSucc n =>
    simp only [Int.cast_negSucc, zpow_negSucc]
    rw [neg_mul, Real.exp_neg, ← Real.exp_nat_mul]

/-- Package of a finite algebraic extension `(L', v')` of a complete rank-1 nontrivially valued
field `(L, v)` realizing an element `radiusElem ∈ L'ˣ` of prescribed rational additive valuation
`γ ∈ addValDivHull v`. -/
structure FiniteRadiusExt {L : Type u} [Field L] (v : Valuation L ℝ≥0) (γ : ℝ) : Type (u + 1) where
  L' : Type u
  [instField : Field L']
  [instAlg : Algebra L L']
  [instFinite : Module.Finite L L']
  v' : Valuation L' ℝ≥0
  v'_extends : ∀ x : L, v' (algebraMap L L' x) = v x
  radiusElem : L'
  radiusElem_ne_zero : radiusElem ≠ 0
  radiusElem_val : (v' radiusElem : ℝ) = Real.exp (-γ)

attribute [instance] FiniteRadiusExt.instField FiniteRadiusExt.instAlg FiniteRadiusExt.instFinite

/-- **Existence of finite algebraic radius extensions** (`paper.tex` §3.4):
For any complete rank-1 nontrivially valued field `(L, v)` and any rational radius `γ ∈ ℚ Γ_L`,
constructs a genuine finite extension `(L', v')` (using Mathlib's `spectralNorm` on `AlgebraicClosure L`)
containing `radiusElem : L'ˣ` with `(v' radiusElem : ℝ) = Real.exp (-γ)`. -/
def mkFiniteRadiusExt {L : Type u} [Field L] (v : Valuation L ℝ≥0) [v.IsNontrivial]
    (hcomp : IsCauchyCompleteRankOne v) {γ : ℝ} (hγ : γ ∈ addValDivHull v) :
    FiniteRadiusExt.{u} v γ := by
  classical
  letI : NontriviallyNormedField L := nontriviallyNormedFieldOfRankOneVal v
  haveI : IsUltrametricDist L := isUltrametricDist_of_rankOneVal v
  haveI : CompleteSpace L := completeSpace_of_isCauchyCompleteRankOne v hcomp
  -- Extend `v` uniquely to `AlgebraicClosure L` via `spectralNorm L (AlgebraicClosure L)`!
  let vbar : Valuation (AlgebraicClosure L) ℝ≥0 :=
    { toFun := fun x => ⟨spectralNorm L (AlgebraicClosure L) x, spectralNorm_nonneg x⟩
      map_zero' := Subtype.ext spectralNorm_zero
      map_one' := Subtype.ext spectralNorm_one
      map_mul' := fun x y => Subtype.ext (spectralAlgNorm_mul (K := L) (L := AlgebraicClosure L) x y)
      map_add_le_max' := fun x y => by
        exact_mod_cast isNonarchimedean_spectralNorm (K := L) (L := AlgebraicClosure L) x y }
  have hvbar_ext : ∀ x : L, vbar (algebraMap L (AlgebraicClosure L) x) = v x := fun x => by
    apply Subtype.ext
    exact spectralNorm_extends (L := AlgebraicClosure L) x
  -- Extract rational q = a / d and x₀ ∈ Lˣ with γ = q * (-log(v x₀)).
  let q : ℚ := Classical.choose hγ
  have hq_spec := Classical.choose_spec hγ
  let γ₀ : ℝ := Classical.choose hq_spec
  have hγ₀_spec := Classical.choose_spec hq_spec
  let x₀ : L := Classical.choose hγ₀_spec.1
  have hx₀_spec : x₀ ≠ 0 ∧ γ₀ = -Real.log (v x₀ : ℝ) := Classical.choose_spec hγ₀_spec.1
  have hγ_eq : γ = (q : ℝ) * γ₀ := hγ₀_spec.2
  let d : ℕ := q.den
  have hd_pos : 0 < d := q.den_pos
  let u : L := x₀ ^ q.num
  have hu0 : u ≠ 0 := zpow_ne_zero q.num hx₀_spec.1
  -- Take a d-th root r of u inside AlgebraicClosure L!
  have hex_root : ∃ r : AlgebraicClosure L, r ^ d = algebraMap L (AlgebraicClosure L) u :=
    IsAlgClosed.exists_pow_nat_eq (algebraMap L (AlgebraicClosure L) u) hd_pos
  let r : AlgebraicClosure L := Classical.choose hex_root
  have hr_pow : r ^ d = algebraMap L (AlgebraicClosure L) u := Classical.choose_spec hex_root
  let L' : IntermediateField L (AlgebraicClosure L) := IntermediateField.adjoin L ({r} : Set (AlgebraicClosure L))
  have hL'_fin : Module.Finite L ↥L' :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic r).isIntegral
  let v' : Valuation ↥L' ℝ≥0 := vbar.comap L'.val.toRingHom
  let b : ↥L' := ⟨r, IntermediateField.mem_adjoin_simple_self L r⟩
  have hb0 : b ≠ 0 := by
    intro h0
    have hr0 : r = 0 := congrArg Subtype.val h0
    rw [hr0, zero_pow hd_pos.ne'] at hr_pow
    exact hu0 ((map_eq_zero_iff _ (algebraMap L (AlgebraicClosure L)).injective).mp hr_pow.symm)
  have hvu_eq : (v u : ℝ) = (Real.exp (-γ)) ^ d := by
    have ht_pos : (0 : ℝ) < (v x₀ : ℝ) := by
      exact_mod_cast zero_lt_iff.mpr (v.ne_zero_iff.mpr hx₀_spec.1)
    have hexp_t : Real.exp (-γ₀) = (v x₀ : ℝ) := by
      rw [hx₀_spec.2, neg_neg, Real.exp_log ht_pos]
    have hvu_zpow : (v u : ℝ) = (v x₀ : ℝ) ^ q.num := by
      have : v u = (v x₀) ^ q.num := map_zpow₀ v x₀ q.num
      rw [this]; push_cast; rfl
    rw [hvu_zpow, ← hexp_t, ← real_exp_int_mul, ← Real.exp_nat_mul]
    congr 1
    rw [hγ_eq, Rat.cast_def]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    change (q.num : ℝ) * -γ₀ = (d : ℝ) * -((q.num : ℝ) / (d : ℝ) * γ₀)
    field_simp [hd_ne]
  have hb_val : (v' b : ℝ) = Real.exp (-γ) := by
    have hpow_eq : (v' b : ℝ) ^ d = (Real.exp (-γ)) ^ d := by
      have h1 : (v' b) ^ d = v u := by
        rw [← map_pow]
        change vbar (r ^ d) = v u
        rw [hr_pow, hvbar_ext]
      calc (v' b : ℝ) ^ d = ((v' b ^ d : ℝ≥0) : ℝ) := by push_cast; rfl
        _ = (v u : ℝ) := by rw [h1]
        _ = (Real.exp (-γ)) ^ d := hvu_eq
    exact (pow_left_inj₀ (NNReal.coe_nonneg _) (Real.exp_nonneg _) hd_pos.ne').mp hpow_eq
  exact
    { L' := ↥L'
      instFinite := hL'_fin
      v' := v'
      v'_extends := fun x => hvbar_ext x
      radiusElem := b
      radiusElem_ne_zero := hb0
      radiusElem_val := hb_val }

end FiniteRadiusExtension

/-! ### Section 6: Circle & Annulus Type-II Data and `berkovichTypeII` -/

section CircleAndAnnulusData

variable {L : Type u} [Field L] (v : Valuation L ℝ≥0)

lemma polyGaussVal_X_pow (k : ℕ) : polyGaussVal v 1 (Polynomial.X ^ k) = 1 := by
  induction k with
  | zero => simp [polyGaussVal_one]
  | succ k ih =>
    rw [pow_succ, polyGaussVal_mul v one_pos, ih, one_mul, ← gaussVal_algebraMap_poly v one_pos,
      RatFunc.algebraMap_X, gaussVal_X]

lemma redPoly_X_pow (k : ℕ) :
    redPoly v (Polynomial.X ^ k) (polyGaussVal_X_pow v k).le = Polynomial.X ^ k := by
  induction k with
  | zero => exact redPoly_one v
  | succ k ih =>
    have hX : polyGaussVal v 1 (Polynomial.X : Polynomial L) ≤ 1 := by
      rw [← gaussVal_algebraMap_poly v one_pos, RatFunc.algebraMap_X, gaussVal_X]
    have hmul := redPoly_mul v (Polynomial.X ^ k) Polynomial.X (polyGaussVal_X_pow v k).le hX
    rw [ih, redPoly_X] at hmul
    have heq : redPoly v (Polynomial.X ^ (k + 1)) (polyGaussVal_X_pow v (k + 1)).le =
        redPoly v (Polynomial.X ^ k * Polynomial.X)
          (by rw [polyGaussVal_mul v one_pos]; exact (mul_le_mul' (polyGaussVal_X_pow v k).le hX).trans (by simp)) := by
      congr 1
    rw [heq, hmul, ← pow_succ]

/-- **General Circle Type-II Data** (`paper.tex` §3.4 & Lem 3.7(2), BPR §5):
For any complete rank-1 nontrivially valued field `(L, v)`, any nonzero Laurent polynomial
`h(X₁) = ∑_{n ∈ S} a_n X₁^n` supported on `S ⊆ [-k, m]` with `k + m ≤ N`, and any rational
radius `γ ∈ addValDivHull v`, constructs genuine `BerkovichCircleData.{u} v a N γ` over the
finite radius extension `(L', v')` with `C_{η_γ} ≅ ℙ¹_{k'}` and exact Laurent polynomial reduction
`red_eq_laurentPoly`. -/
def mkBerkovichCircleDataOfLaurent [v.IsNontrivial] (hcomp : IsCauchyCompleteRankOne v)
    (a : ℤ → L) (S : Finset ℤ) (k m N : ℕ)
    (hS_bound : ∀ n ∈ S, -(k : ℤ) ≤ n ∧ n ≤ (m : ℤ))
    (hS_supp : ∀ n : ℤ, n ∉ S → a n = 0)
    (hS_nz : ∃ n ∈ S, a n ≠ 0)
    (hdeg : k + m ≤ N)
    (γ : ℝ) (hγ : γ ∈ addValDivHull v) :
    BerkovichCircleData.{u} v a N γ := by
  classical
  let ext := mkFiniteRadiusExt v hcomp hγ
  let L' := ext.L'
  let v' := ext.v'
  let b : L' := ext.radiusElem
  have hb0 : b ≠ 0 := ext.radiusElem_ne_zero
  -- Build shifted polynomial P(T) = ∑_{n ∈ S} (a_n b^n) T^{n + k} ∈ L'[T], so h(T) = P(T) / T^k!
  let coeffAt : ℤ → L' := fun n => algebraMap L L' (a n) * b ^ n
  let P : Polynomial L' := ∑ n ∈ S, Polynomial.monomial (n + (k : ℤ)).toNat (coeffAt n)
  have hP_coeff : ∀ j : ℕ, P.coeff j = if (j : ℤ) - (k : ℤ) ∈ S then coeffAt ((j : ℤ) - (k : ℤ)) else 0 := by
    intro j
    have hsum : P.coeff j = ∑ n ∈ S, (Polynomial.monomial (n + (k : ℤ)).toNat (coeffAt n)).coeff j :=
      map_sum (Polynomial.lcoeff L' j) _ _
    rw [hsum]
    split_ifs with hj
    · rw [Finset.sum_eq_single ((j : ℤ) - (k : ℤ))]
      · have hidx : ((j : ℤ) - (k : ℤ) + (k : ℤ)).toNat = j := by simp
        rw [hidx, Polynomial.coeff_monomial_same]
      · intro n hn hne
        have hnonneg : 0 ≤ n + (k : ℤ) := by have := (hS_bound n hn).1; omega
        have hidx_ne : (n + (k : ℤ)).toNat ≠ j := by
          intro heq
          apply hne
          have h1 : ((n + (k : ℤ)).toNat : ℤ) = (j : ℤ) := by exact_mod_cast heq
          rw [Int.toNat_of_nonneg hnonneg] at h1
          omega
        exact Polynomial.coeff_monomial_of_ne _ hidx_ne.symm
      · intro h; exact (h hj).elim
    · rw [Finset.sum_eq_zero]
      intro n hn
      have hnonneg : 0 ≤ n + (k : ℤ) := by have := (hS_bound n hn).1; omega
      have hidx_ne : (n + (k : ℤ)).toNat ≠ j := by
        intro heq
        apply hj
        have h1 : ((n + (k : ℤ)).toNat : ℤ) = (j : ℤ) := by exact_mod_cast heq
        rw [Int.toNat_of_nonneg hnonneg] at h1
        have : (j : ℤ) - (k : ℤ) = n := by omega
        rwa [this]
      exact Polynomial.coeff_monomial_of_ne _ hidx_ne.symm
  have hP_coeff_S : ∀ n ∈ S, P.coeff (n + (k : ℤ)).toNat = coeffAt n := by
    intro n hn
    have hnonneg : 0 ≤ n + (k : ℤ) := by have := (hS_bound n hn).1; omega
    have heq : (((n + (k : ℤ)).toNat : ℤ) - (k : ℤ)) = n := by
      rw [Int.toNat_of_nonneg hnonneg]; omega
    rw [hP_coeff, heq, ite_eq_left_iff.mpr (fun h => (h hn).elim)]
  have hP0 : P ≠ 0 := by
    obtain ⟨n₀, hn₀S, hn₀⟩ := hS_nz
    intro h0
    have hc0 : P.coeff (n₀ + (k : ℤ)).toNat = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [hP_coeff_S n₀ hn₀S] at hc0
    have hne : coeffAt n₀ ≠ 0 := mul_ne_zero
      ((map_ne_zero_iff _ (algebraMap L L').injective).mpr hn₀) (zpow_ne_zero n₀ hb0)
    exact hne hc0
  have hP_deg : P.natDegree ≤ k + m := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hP_coeff]
    split_ifs with hmem
    · exfalso; have := (hS_bound _ hmem).2; omega
    · rfl
  let h : RatFunc L' := algebraMap (Polynomial L') (RatFunc L') P /
    algebraMap (Polynomial L') (RatFunc L') (Polynomial.X ^ k)
  have hXk_ne : (Polynomial.X ^ k : Polynomial L') ≠ 0 := pow_ne_zero k Polynomial.X_ne_zero
  have h_ne0 : h ≠ 0 := div_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hP0)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hXk_ne)
  have hv_h : unitGaussVal v' h = polyGaussVal v' 1 P := by
    rw [gaussVal_div_poly, polyGaussVal_X_pow, div_one]
  let c : L' := Classical.choose (exists_normalizer_poly v' hP0)
  have hc : c ≠ 0 ∧ v' c = polyGaussVal v' 1 P := Classical.choose_spec (exists_normalizer_poly v' hP0)
  let minIdx : Finset ℤ := S.filter (fun n => a n ≠ 0 ∧ v' (coeffAt n) = unitGaussVal v' h)
  have hv_ge : ∀ n : ℤ, v' (coeffAt n) ≤ unitGaussVal v' h := fun n => by
    by_cases hn : n ∈ S
    · rw [hv_h, ← hP_coeff_S n hn]
      simpa using le_polyGaussVal v' 1 P (n + (k : ℤ)).toNat
    · simp [coeffAt, hS_supp n hn]
  exact
    { L' := L'
      v' := v'
      v'_extends := ext.v'_extends
      radiusElem := b
      radiusElem_ne_zero := hb0
      radiusElem_val := ext.radiusElem_val
      FuncField := RatFunc L'
      v_gamma := unitGaussVal v'
      v_gamma_extends := gaussVal_algebraMap v' one_pos
      resIsoRatFunc := resFieldGaussEquivRatFunc v'
      h := h
      h_ne_zero := h_ne0
      finite_over_h := fun hnalg => (finite_and_deg_over_adjoin_ratFunc hnalg).1
      deg_h_le := by
        have h1 := funcDeg_ratFunc_div_le P (Polynomial.X ^ k) hXk_ne
        have h2 : (Polynomial.X ^ k : Polynomial L').natDegree = k := Polynomial.natDegree_X_pow k
        rw [h2] at h1
        exact le_trans h1 (max_le (le_trans hP_deg hdeg) (by omega))
      v_gamma_ge_term := hv_ge
      normalizer := c
      normalizer_val := by rw [hc.2, hv_h]
      minIndices := minIdx
      mem_minIndices := fun n => by
        simp only [minIdx, Finset.mem_filter]
        constructor
        · exact fun h1 => h1.2
        · intro h1
          refine ⟨?_, h1⟩
          by_contra hn
          exact h1.1 (hS_supp n hn)
      red_eq_laurentPoly := by
        have hPn : polyGaussVal v' 1 (Polynomial.C c⁻¹ * P) ≤ 1 := by
          rw [polyGaussVal_mul v' one_pos, polyGaussVal_C, map_inv₀, hc.2,
            inv_mul_cancel₀ (polyGaussVal_pos v' one_pos hP0).ne']
        have hdiv_eq : h / algebraMap L' (RatFunc L') c =
            algebraMap (Polynomial L') (RatFunc L') (Polynomial.C c⁻¹ * P) /
            algebraMap (Polynomial L') (RatFunc L') (Polynomial.X ^ k) := by
          have hc_alg : algebraMap L' (RatFunc L') c =
              algebraMap (Polynomial L') (RatFunc L') (Polynomial.C c) := (RatFunc.algebraMap_C c).symm
          have hXk_alg : algebraMap (Polynomial L') (RatFunc L') (Polynomial.X ^ k) ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hXk_ne
          have hc_ne : algebraMap (Polynomial L') (RatFunc L') (Polynomial.C c) ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (Polynomial.C_ne_zero.mpr hc.1)
          simp only [h, hc_alg, map_mul, RatFunc.algebraMap_C, map_inv₀]
          field_simp [hXk_alg, hc_ne]
        have hred_div : resFieldGaussEquivRatFunc v'
            (resMap (unitGaussVal v')
              ⟨h / algebraMap L' (RatFunc L') c, by
                change unitGaussVal v' _ ≤ 1
                have hpos : unitGaussVal v' h ≠ 0 := (unitGaussVal v').ne_zero_iff.mpr h_ne0
                rw [map_div₀, gaussVal_algebraMap, hc.2, hv_h,
                  div_self (polyGaussVal_pos v' one_pos hP0).ne']⟩) =
            algebraMap (Polynomial (ResField v')) (RatFunc (ResField v')) (redPoly v' (Polynomial.C c⁻¹ * P) hPn) /
            algebraMap (Polynomial (ResField v')) (RatFunc (ResField v')) (redPoly v' (Polynomial.X ^ k) (polyGaussVal_X_pow v' k).le) := by
          exact valRingGaussToRatFunc_eq_div v' _ (Polynomial.C c⁻¹ * P) (Polynomial.X ^ k)
            hPn (polyGaussVal_X_pow v' k) hdiv_eq
        rw [hred_div, redPoly_X_pow]
        -- Identify redPoly v' (C c⁻¹ * P) explicitly as a sum of monomials over S!
        have hredP_eq : redPoly v' (Polynomial.C c⁻¹ * P) hPn =
            ∑ n ∈ S, Polynomial.monomial (n + (k : ℤ)).toNat
              (resMap v' ⟨coeffAt n / c, by
                change v' (coeffAt n / c) ≤ 1
                have hpos : 0 < v' c := by rw [hc.2]; exact polyGaussVal_pos v' one_pos hP0
                rw [map_div₀, div_le_one₀ hpos, hc.2, ← hv_h]
                exact hv_ge n⟩) := by
          ext j
          rw [coeff_redPoly]
          have hsum : (∑ n ∈ S, Polynomial.monomial (n + (k : ℤ)).toNat
              (resMap v' ⟨coeffAt n / c, by
                change v' (coeffAt n / c) ≤ 1
                have hpos : 0 < v' c := by rw [hc.2]; exact polyGaussVal_pos v' one_pos hP0
                rw [map_div₀, div_le_one₀ hpos, hc.2, ← hv_h]
                exact hv_ge n⟩)).coeff j =
              ∑ n ∈ S, (Polynomial.monomial (n + (k : ℤ)).toNat
                (resMap v' ⟨coeffAt n / c, by
                  change v' (coeffAt n / c) ≤ 1
                  have hpos : 0 < v' c := by rw [hc.2]; exact polyGaussVal_pos v' one_pos hP0
                  rw [map_div₀, div_le_one₀ hpos, hc.2, ← hv_h]
                  exact hv_ge n⟩)).coeff j :=
            map_sum (Polynomial.lcoeff (ResField v') j) _ _
          rw [hsum]
          by_cases hj : (j : ℤ) - (k : ℤ) ∈ S
          · rw [Finset.sum_eq_single ((j : ℤ) - (k : ℤ))]
            · have hidx : ((j : ℤ) - (k : ℤ) + (k : ℤ)).toNat = j := by simp
              rw [hidx, Polynomial.coeff_monomial_same]
              congr 1; apply Subtype.ext
              change (Polynomial.C c⁻¹ * P).coeff j = coeffAt ((j : ℤ) - (k : ℤ)) / c
              rw [Polynomial.coeff_C_mul, hP_coeff, ite_eq_left_iff.mpr (fun h => (h hj).elim),
                inv_mul_eq_div]
            · intro n hn hne
              have hnonneg : 0 ≤ n + (k : ℤ) := by have := (hS_bound n hn).1; omega
              have hidx_ne : (n + (k : ℤ)).toNat ≠ j := by
                intro heq; apply hne
                have h1 : ((n + (k : ℤ)).toNat : ℤ) = (j : ℤ) := by exact_mod_cast heq
                rw [Int.toNat_of_nonneg hnonneg] at h1; omega
              exact Polynomial.coeff_monomial_of_ne _ hidx_ne.symm
            · intro h; exact (h hj).elim
          · rw [Finset.sum_eq_zero]
            · have hsub : (⟨(Polynomial.C c⁻¹ * P).coeff j, by
                  change v' _ ≤ 1; simpa using le_trans (le_polyGaussVal v' 1 _ j) hPn⟩ : ValRing v') = 0 := by
                apply Subtype.ext
                change (Polynomial.C c⁻¹ * P).coeff j = 0
                rw [Polynomial.coeff_C_mul, hP_coeff, ite_eq_right_iff.mpr (fun h => (hj h).elim), mul_zero]
              rw [hsub, map_zero]
            · intro n hn
              have hnonneg : 0 ≤ n + (k : ℤ) := by have := (hS_bound n hn).1; omega
              have hidx_ne : (n + (k : ℤ)).toNat ≠ j := by
                intro heq; apply hj
                have h1 : ((n + (k : ℤ)).toNat : ℤ) = (j : ℤ) := by exact_mod_cast heq
                rw [Int.toNat_of_nonneg hnonneg] at h1
                have : (j : ℤ) - (k : ℤ) = n := by omega
                rwa [this]
              exact Polynomial.coeff_monomial_of_ne _ hidx_ne.symm
        rw [hredP_eq, map_sum, div_eq_mul_inv, Finset.sum_mul]
        simp only [← div_eq_mul_inv]
        -- Simplify each term over S to C(res(a_n b^n / c)) * X^n, then filter to minIdx!
        have hterm : ∀ n ∈ S,
            algebraMap (Polynomial (ResField v')) (RatFunc (ResField v'))
              (Polynomial.monomial (n + (k : ℤ)).toNat (resMap v' ⟨coeffAt n / c, by
                change v' (coeffAt n / c) ≤ 1
                have hpos : 0 < v' c := by rw [hc.2]; exact polyGaussVal_pos v' one_pos hP0
                rw [map_div₀, div_le_one₀ hpos, hc.2, ← hv_h]; exact hv_ge n⟩)) /
            algebraMap (Polynomial (ResField v')) (RatFunc (ResField v')) (Polynomial.X ^ k) =
            RatFunc.C (resMap v' ⟨coeffAt n / c, by
              change v' (coeffAt n / c) ≤ 1
              have hpos : 0 < v' c := by rw [hc.2]; exact polyGaussVal_pos v' one_pos hP0
              rw [map_div₀, div_le_one₀ hpos, hc.2, ← hv_h]; exact hv_ge n⟩) *
            (RatFunc.X : RatFunc (ResField v')) ^ n := by
          intro n hn
          have hnonneg : 0 ≤ n + (k : ℤ) := by have := (hS_bound n hn).1; omega
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_pow,
            RatFunc.algebraMap_C, RatFunc.algebraMap_X, mul_div_assoc]
          congr 1
          have hXne : (RatFunc.X : RatFunc (ResField v')) ≠ 0 := RatFunc.X_ne_zero
          rw [← zpow_natCast (RatFunc.X : RatFunc (ResField v')) (n + (k : ℤ)).toNat,
            ← zpow_natCast (RatFunc.X : RatFunc (ResField v')) k, ← zpow_sub₀ hXne,
            Int.toNat_of_nonneg hnonneg, add_sub_cancel_right]
        rw [Finset.sum_congr rfl hterm]
        symm
        apply Finset.sum_subset (Finset.filter_subset _ S)
        intro n hnS hnNotMin
        have hlt_one : v' (coeffAt n / c) < 1 := by
          have hpos : 0 < v' c := by rw [hc.2]; exact polyGaussVal_pos v' one_pos hP0
          rw [map_div₀, div_lt_one hpos, hc.2, ← hv_h]
          refine lt_of_le_of_ne (hv_ge n) fun heq => hnNotMin (Finset.mem_filter.mpr ⟨hnS, ?_, heq⟩)
          intro ha0
          have hv0 : v' (coeffAt n) = 0 := by simp [coeffAt, ha0]
          rw [hv0] at heq
          exact ((unitGaussVal v').ne_zero_iff.mpr h_ne0) heq.symm
        have hres0 : resMap v' ⟨coeffAt n / c, by
            change v' (coeffAt n / c) ≤ 1; exact hlt_one.le⟩ = 0 :=
          (resMap_eq_zero_iff v' _).mpr hlt_one
        rw [hres0, map_zero, zero_mul] }

/-- **General Annulus Type-II Data** (`paper.tex` Lem 3.7(2)):
For any complete rank-1 nontrivially valued field `(L, v)`, any node parameter `π_q ∈ 𝔪_L \ {0}`,
and any nonzero Laurent polynomial supported on `S ⊆ [-k, m]` with `k + m ≤ N`, constructs
genuine `BerkovichAnnulusData.{u} v N` providing circle type-II data at every rational radius
`γ ∈ (0, -log(v π_q)) ∩ ℚ Γ_L`. -/
def mkBerkovichAnnulusDataOfLaurent [v.IsNontrivial] (hcomp : IsCauchyCompleteRankOne v)
    (pi_q : L) (hpi_pos : 0 < v pi_q) (hpi_lt : v pi_q < 1)
    (a : ℤ → L) (S : Finset ℤ) (k m N : ℕ)
    (hS_bound : ∀ n ∈ S, -(k : ℤ) ≤ n ∧ n ≤ (m : ℤ))
    (hS_supp : ∀ n : ℤ, n ∉ S → a n = 0)
    (hS_nz : ∃ n ∈ S, a n ≠ 0)
    (hdeg : k + m ≤ N) :
    BerkovichAnnulusData.{u} v N where
  pi_q := pi_q
  pi_q_val_pos := hpi_pos
  pi_q_val_lt_one := hpi_lt
  laurentCoeff := a
  exists_coeff_ne_zero := let ⟨n, _, hn⟩ := hS_nz; ⟨n, hn⟩
  converges := fun _ _ _ _ =>
    S.finite_toSet.subset fun n hn => by
      by_contra hnot
      exact hn.1 (hS_supp n hnot)
  circlePoint := fun γ _ _ hγdiv =>
    mkBerkovichCircleDataOfLaurent v hcomp a S k m N hS_bound hS_supp hS_nz hdeg γ hγdiv

/-- **Main Instance**: Complete zero-`sorry`, zero-custom-axiom discharge of
`ExternalLiterature.BerkovichTypeII.{u} p` for every prime `p`. -/
def berkovichTypeII (p : ℕ) [Fact p.Prime] : BerkovichTypeII.{u} p where
  disc_data_of_regular := fun {L} _ _ v _ _ N =>
    ⟨mkBerkovichDiscDataOfPoly v N (Polynomial.X ^ N)
      (pow_ne_zero N Polynomial.X_ne_zero) (by simp)⟩
  annulus_data_of_regular := fun {L} _ _ v hv hcomp N => by
    -- Extract a uniformizer-like element `π_q ∈ 𝔪_L \ {0}` from nontriviality of `v`.
    have hex_pi : ∃ π : L, 0 < v π ∧ v π < 1 := by
      obtain ⟨x, hx0, hx1⟩ := hv.exists_val_nontrivial
      rcases lt_or_gt_of_ne hx1 with hlt | hgt
      · exact ⟨x, zero_lt_iff.mpr hx0, hlt⟩
      · refine ⟨x⁻¹, ?_, ?_⟩
        · rw [map_inv₀]; exact inv_pos.mpr (zero_lt_iff.mpr hx0)
        · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
    obtain ⟨π, hpi_pos, hpi_lt⟩ := hex_pi
    classical
    let a : ℤ → L := fun n => if n = (N : ℤ) then 1 else 0
    refine ⟨mkBerkovichAnnulusDataOfLaurent v hcomp π hpi_pos hpi_lt
      a {(N : ℤ)} 0 N N ?_ ?_ ?_ (by omega)⟩
    · intro n hn
      rw [Finset.mem_singleton.mp hn]
      omega
    · intro n hn
      have hne : n ≠ (N : ℤ) := fun h => hn (Finset.mem_singleton.mpr h)
      simp [a, hne]
    · exact ⟨(N : ℤ), Finset.mem_singleton_self _, by simp [a]⟩

end CircleAndAnnulusData

end MVLean.Research.PerfectHullMonograph.ExternalLit.Berkovich
