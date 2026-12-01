/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.PerfectHullMonograph.ExternalLit.AlgebraicDiagonals
import MVLean.Research.PerfectHullMonograph.ExternalLit.FrattiniFibrationBridge
import MVLean.Research.PerfectHullMonograph.Section2_FieldsAndOdef
import MVLean.Research.PerfectHullMonograph.Section3_LocalAlgebra
import MVLean.Research.PerfectHullMonograph.Section4_CartierCore
import MVLean.Research.PerfectHullMonograph.Section4_Certificates
import MVLean.Research.PerfectHullMonograph.Section6_TheoryTmc
import MVLean.Research.PerfectHullMonograph.Section7_ModelCompleteness
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Localization.FractionRing

/-!
# v7 Compaction: Six Unified Simplifications for the Perfect Hull Monograph

This module formalizes all six mathematical simplifications introduced in v7 of
*"Artin–Schreier non-covering in families and the model theory of the perfect hull of `𝔽_p((t))`"*
with **zero `sorry`**, **zero `admit`**, and **zero custom axioms** (strictly within
`{propext, Classical.choice, Quot.sound}`):

1. **Gem 1 — Unified Weighted Node Model `X₁^a Y = τ` (`a ≥ 1`, in particular `a ∈ {1, 2}`)**
   (unifying v5 Proposition 3.4 and Remark 3.5 directly over the smooth/normal base `A`,
   completely eliminating `A'' = A[ϖ]/(ϖ² - τ)`, `ϖ`, and the odd-`p` vs `p = 2` split):
   - Concrete quotient ring `WeightedNodeQuot A τ a := A[X₁, Y] / (X₁^a Y - τ)` with faithful
     embedding into `LaurentPolynomial (FractionRing A)` proving `IsDomain`, `wnX1_nonzerodivisor`,
     and injectivity of the base-change map `blowupHom : (X₁, X₂) ↦ (X₁, X₁ W)` from `a = 1` to
     `a = 2`.
   - Logarithmic derivation `logDeriv = X₁ ∂_{X₁} - 2 W ∂_W` annihilating `X₁² W - τ` in EVERY
     characteristic `p ≥ 2`, proving `logDeriv x = X₁ * u_x` with `u_x(0, 0) = α₁` universally
     and uniform `m₀ = 1` pole clearing `b̃_k = X₁ W f_k / u_x`.
   - Exact uniqueness of the canonical expansion
     `∑_{n ≥ 0} α_n X₁^n + ∑_{m ≥ 1} ∑_{r < a} β_{m, r} X₁^r Y^m` modulo `(X₁^a Y - τ)` via
     `τ`-adic separatedness (`weightedNode_expansion_unique`), plus explicit existence over
     `K[[π]]`.
   - Exact char-`p` algebraicity of every expansion coefficient `α_n` and `β_{m, r}` via
     `G_n(x, y) = y^n H(x, y^a)`, `G'_{m, r}(x, y) = x^{a(m+1) - r} H(x, y^a)`,
     `ExternalLit.AlgebraicDiagonals.diag_isAlgebraic_of_charP`, and elementary exponent-slice
     descent (`isAlgebraicPowerSeries_of_substPow`) — uniform for ALL `p ≥ 2` and ALL `a ≥ 1`.
   - Rank-1 convergence on `{0 < v(X₁) < v(τ) / a}` (`weightedNode_laurent_rankOne_converges`
     and `weightedNode_laurent_div_tau_converges`).

2. **Gem 2 — Direct Krasner + Pure-Inseparability Proof of `L₀ ∩ ℘(K'') = ℘(L₀)`**
   (compacting §5.1 without Hahn series or `Ψ_n`):
   - `perfHullSubfield`, `henselian_perfHullSubfield`, `wp_pow_char_pow_eq`,
     `mem_wp_localField_of_mem_wp_completion` (direct 4-line proof from
     `Section6.krasner_mem_of_dense_henselian` + `y^{p^e} = y + ∑_{i < e} a^{p^i}`), and
     `perfHull_dense_of_finite_basis`.

3. **Gem 3 — Unified Abstract Cocycle Lock (`uniform_as_cocycle_lock`)**
   (unifying §7.3–§7.4 Disc, Pole, and Circle locks into one 5-line lemma):
   - `uniform_as_cocycle_lock_exists`, `uniform_as_cocycle_lock_excludes`, and 1-line
     corollaries `disc_cocycle_lock_of_uniform`, `pole_cocycle_lock_of_uniform`,
     `circle_cocycle_lock_of_uniform`, and `circle_cocycle_lock_frobPow_of_uniform`.

4. **Gem 4 — Direct Cramer Disc Projection Isometry (No Gaussian Elimination)**
   (reordering `lem:cramer` before `thm:cert` in §4.3):
   - `cramer_disc_proj_isometry_direct`, `cramer_disc_proj_exists_maximizer_direct`, and
     `cramer_disc_proj_reproduces_direct`, derived directly from
     `Section3_LocalAlgebra.lemma_3_7_window_disc` and
     `Section4.cramer_unweighted_isometry`.

5. **Gem 5 — Annular Certificate (`cor_4_12_annular_certificate`)**
   (promoting the annular certificate from `thm:truth` (§6) into v7 `cor:circle`(2) (§4)):
   - `cor_4_12_annular_certificate_caseI`, `cor_4_12_annular_certificate_caseII`, and bundled
     `cor_4_12_annular_certificate`.

6. **Gem 6 — Unified Valuation & Galois Theorem for Perfect Henselian `E ⊆ F`**
   (strengthening `prop:C1` for arbitrary finite `k_F`, turning `lem:baseA`(1)–(4) into a 2-line
   corollary):
   - `perfectHenselian_relAlgClosed_val_galois`, `prop_2_5_C1_of_unified`, and
     `lemma_7_1_baseA_of_unified`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace MVLean.Research.PerfectHullMonograph.V7Compaction

open MVLean.Research.PerfectHullMonograph
open MVLean.Algebra.ValuedFields
open scoped NNReal BigOperators

universe u v w

/-! ## Gem 1: Unified Weighted Node Model `X₁^a Y = τ` (`a ≥ 1`, `a ∈ {1, 2}`) -/

section Gem1WeightedNode

/-! ### Part 1.0: Elementary Power-Series & Laurent-Polynomial Helpers -/

private lemma mvPowerSeries_X_pow_eq_monomial {σ R : Type*} [CommSemiring R] (s : σ) (n : ℕ) :
    (MvPowerSeries.X s : MvPowerSeries σ R) ^ n = MvPowerSeries.monomial (Finsupp.single s n) 1 := by
  induction n with
  | zero =>
    rw [pow_zero, Finsupp.single_zero, MvPowerSeries.monomial_zero_eq_C, map_one]
  | succ n ih =>
    rw [pow_succ, ih, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one,
      ← Finsupp.single_add]

private lemma mvPowerSeries_coeff_X_mul {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (s : σ) (F : MvPowerSeries σ R) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.X s * F) =
      if e s = 0 then 0 else MvPowerSeries.coeff (e - Finsupp.single s 1) F := by
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, one_mul]
  have hle : Finsupp.single s 1 ≤ e ↔ e s ≠ 0 := by
    constructor
    · intro h h0
      have h1 : 1 ≤ e s := by simpa using h s
      omega
    · intro hne k
      by_cases hk : k = s
      · subst hk; simp; omega
      · rw [Finsupp.single_eq_of_ne hk]
        exact Nat.zero_le _
  by_cases h0 : e s = 0
  · have hnot : ¬ (Finsupp.single s 1 ≤ e) := fun h => (hle.mp h) h0
    simp only [h0, hnot, ↓reduceIte]
  · simp only [h0, hle.mpr h0, ↓reduceIte]

private lemma poly_finset_sum_coeff {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private lemma laurent_C_mul_T_coeff {R : Type*} [Semiring R] (c : R) (m n : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T m).coeff n = if m = n then c else 0 := by
  change (AddMonoidAlgebra.single (0 : ℤ) c * AddMonoidAlgebra.single m (1 : R)).coeff n = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]

/-! ### Part 1A: Concrete Quotient Ring `WeightedNodeQuot A τ a`, Domain Structure, & Blowup Map -/

/-- The principal ideal `(X₀^a · X₁ - τ)` in `A[X₀, X₁]`. -/
def weightedNodeIdeal (A : Type u) [CommRing A] (τ : A) (a : ℕ) :
    Ideal (MvPolynomial (Fin 2) A) :=
  Ideal.span { (MvPolynomial.X (0 : Fin 2)) ^ a * MvPolynomial.X 1 - MvPolynomial.C τ }

/-- The unified weighted node coordinate ring `A[X₁, Y] / (X₁^a Y - τ)` (`a = 1` for the split
node `X₁ X₂ = τ`; `a = 2` for the half-annulus blowup chart `X₁² W = τ` directly over `A`). -/
abbrev WeightedNodeQuot (A : Type u) [CommRing A] (τ : A) (a : ℕ) : Type u :=
  MvPolynomial (Fin 2) A ⧸ weightedNodeIdeal A τ a

/-- The coordinate `X₁` in `WeightedNodeQuot A τ a`. -/
def wnX1 {A : Type u} [CommRing A] {τ : A} {a : ℕ} : WeightedNodeQuot A τ a :=
  Ideal.Quotient.mk (weightedNodeIdeal A τ a) (MvPolynomial.X 0)

/-- The coordinate `Y` (`X₂` when `a = 1`, `W` when `a = 2`) in `WeightedNodeQuot A τ a`. -/
def wnY {A : Type u} [CommRing A] {τ : A} {a : ℕ} : WeightedNodeQuot A τ a :=
  Ideal.Quotient.mk (weightedNodeIdeal A τ a) (MvPolynomial.X 1)

/-- The defining relation `X₁^a * Y = τ` in `WeightedNodeQuot A τ a`. -/
theorem wnX1_pow_mul_wnY (A : Type u) [CommRing A] (τ : A) (a : ℕ) :
    (wnX1 : WeightedNodeQuot A τ a) ^ a * wnY = algebraMap A (WeightedNodeQuot A τ a) τ := by
  have hmem : (MvPolynomial.X (0 : Fin 2)) ^ a * MvPolynomial.X 1 - MvPolynomial.C τ ∈
      weightedNodeIdeal A τ a := Ideal.subset_span rfl
  have hzero : Ideal.Quotient.mk (weightedNodeIdeal A τ a)
      ((MvPolynomial.X (0 : Fin 2)) ^ a * MvPolynomial.X 1 - MvPolynomial.C τ) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  rw [map_sub, map_mul, map_pow] at hzero
  exact sub_eq_zero.mp hzero

/-- Reduction of any polynomial `P ∈ A[X₀, X₁]` modulo `X₀^a X₁ - τ` to a canonical form where
every monomial `X₀^i X₁^j` in the support satisfies `j = 0 ∨ i < a`. -/
private lemma exists_weighted_normal_form {A : Type u} [CommRing A] (τ : A) {a : ℕ} (_ha : 1 ≤ a)
    (P : MvPolynomial (Fin 2) A) :
    ∃ Q : MvPolynomial (Fin 2) A,
      (Ideal.Quotient.mk (weightedNodeIdeal A τ a) P =
        Ideal.Quotient.mk (weightedNodeIdeal A τ a) Q) ∧
      (∀ e ∈ Q.support, e 1 = 0 ∨ e 0 < a) := by
  classical
  have hmono : ∀ (j i : ℕ) (c : A),
      ∃ Q : MvPolynomial (Fin 2) A,
        Ideal.Quotient.mk (weightedNodeIdeal A τ a)
            (MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 j) c) =
          Ideal.Quotient.mk (weightedNodeIdeal A τ a) Q ∧
        (∀ e ∈ Q.support, e 1 = 0 ∨ e 0 < a) := by
    intro j
    induction j with
    | zero =>
      intro i c
      refine ⟨MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 0) c, rfl, ?_⟩
      intro e he
      have heq := MvPolynomial.support_monomial_subset he
      rw [Finset.mem_singleton] at heq
      left
      simp [heq]
    | succ j ih =>
      intro i c
      by_cases hlt : i < a
      · refine ⟨MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 (j + 1)) c, rfl, ?_⟩
        intro e he
        have heq := MvPolynomial.support_monomial_subset he
        rw [Finset.mem_singleton] at heq
        right
        simp [heq, hlt]
      · have hge : a ≤ i := not_lt.mp hlt
        obtain ⟨Q, hQ_mk, hQ_supp⟩ := ih (i - a) (c * τ)
        refine ⟨Q, ?_, hQ_supp⟩
        rw [← hQ_mk]
        have hrel : Ideal.Quotient.mk (weightedNodeIdeal A τ a)
            ((MvPolynomial.X (0 : Fin 2)) ^ a * MvPolynomial.X 1) =
            Ideal.Quotient.mk (weightedNodeIdeal A τ a) (MvPolynomial.C τ) := by
          rw [map_mul, map_pow]
          exact wnX1_pow_mul_wnY A τ a
        have hsplit : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (j + 1)) c =
            MvPolynomial.monomial (Finsupp.single 0 (i - a) + Finsupp.single 1 j) c *
              ((MvPolynomial.X (0 : Fin 2)) ^ a * MvPolynomial.X 1) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
          exact congrArg (fun d => MvPolynomial.monomial d c) (by
            apply Finsupp.ext; intro k
            fin_cases k
            · simp; omega
            · simp)
        have hsplit2 : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (i - a) + Finsupp.single 1 j) (c * τ) =
            MvPolynomial.monomial (Finsupp.single 0 (i - a) + Finsupp.single 1 j) c *
              MvPolynomial.C τ := by
          rw [MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, add_zero]
        rw [hsplit, map_mul, hrel, ← map_mul, ← hsplit2]
  have hP : P = ∑ e ∈ P.support, MvPolynomial.monomial e (P.coeff e) := P.as_sum
  have hsum_all : ∀ s : Finset (Fin 2 →₀ ℕ),
      ∃ Q : MvPolynomial (Fin 2) A,
        Ideal.Quotient.mk (weightedNodeIdeal A τ a) (∑ e ∈ s, MvPolynomial.monomial e (P.coeff e)) =
          Ideal.Quotient.mk (weightedNodeIdeal A τ a) Q ∧
        (∀ e ∈ Q.support, e 1 = 0 ∨ e 0 < a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert e s hes ih =>
      obtain ⟨Q₁, hQ₁_mk, hQ₁_supp⟩ := hmono (e 1) (e 0) (P.coeff e)
      obtain ⟨Q₂, hQ₂_mk, hQ₂_supp⟩ := ih
      have he_eq : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1) = e :=
        (ExternalLit.AlgebraicDiagonals.fin2_finsupp_eq e).symm
      rw [he_eq] at hQ₁_mk
      refine ⟨Q₁ + Q₂, ?_, ?_⟩
      · rw [Finset.sum_insert hes, map_add, hQ₁_mk, hQ₂_mk, map_add]
      · intro e' he'
        rcases Finset.mem_union.mp (MvPolynomial.support_add he') with h1 | h2
        · exact hQ₁_supp e' h1
        · exact hQ₂_supp e' h2
  obtain ⟨Q, hQ_mk, hQ_supp⟩ := hsum_all P.support
  exact ⟨Q, by rw [hP, hQ_mk], hQ_supp⟩

/-- Explicit ring homomorphism `A[X₀, X₁] →+* (Frac A)[T, T⁻¹]` sending `X₀ ↦ T`, `X₁ ↦ τ · T^(-a)`. -/
def mvPolyToLaurent (A : Type u) [CommRing A] [IsDomain A] (τ : A) (a : ℕ) :
    MvPolynomial (Fin 2) A →+* LaurentPolynomial (FractionRing A) :=
  MvPolynomial.eval₂Hom
    (LaurentPolynomial.C.comp (algebraMap A (FractionRing A)))
    ![LaurentPolynomial.T 1,
      LaurentPolynomial.C (algebraMap A (FractionRing A) τ) * LaurentPolynomial.T (-(a : ℤ))]

lemma mvPolyToLaurent_kills_ideal (A : Type u) [CommRing A] [IsDomain A] (τ : A) (a : ℕ) :
    weightedNodeIdeal A τ a ≤ RingHom.ker (mvPolyToLaurent A τ a) := by
  rw [weightedNodeIdeal, Ideal.span_le]
  rintro _ rfl
  change mvPolyToLaurent A τ a
    ((MvPolynomial.X (0 : Fin 2)) ^ a * MvPolynomial.X 1 - MvPolynomial.C τ) = 0
  simp only [mvPolyToLaurent, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C, Matrix.cons_val_zero, Matrix.cons_val_one,
    RingHom.comp_apply, LaurentPolynomial.T_pow, mul_one]
  rw [← mul_assoc, mul_comm (LaurentPolynomial.T (a : ℤ)), mul_assoc, ← LaurentPolynomial.T_add,
    add_neg_cancel, LaurentPolynomial.T_zero, mul_one, sub_self]

/-- Canonical ring homomorphism `WeightedNodeQuot A τ a →+* LaurentPolynomial (FractionRing A)`. -/
def weightedNodeToLaurent (A : Type u) [CommRing A] [IsDomain A] (τ : A) (a : ℕ) :
    WeightedNodeQuot A τ a →+* LaurentPolynomial (FractionRing A) :=
  Ideal.Quotient.lift (weightedNodeIdeal A τ a) (mvPolyToLaurent A τ a)
    (fun _ h => mvPolyToLaurent_kills_ideal A τ a h)

/-- **Faithfulness Theorem (Gem 1)**: For any integral domain `A`, `τ ≠ 0`, and `a ≥ 1`,
`weightedNodeToLaurent : WeightedNodeQuot A τ a →+* LaurentPolynomial (FractionRing A)` is
**injective**! -/
theorem weightedNodeToLaurent_injective {A : Type u} [CommRing A] [IsDomain A]
    {τ : A} (hτ : τ ≠ 0) {a : ℕ} (ha : 1 ≤ a) :
    Function.Injective (weightedNodeToLaurent A τ a) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨Q, hQ_mk, hQ_supp⟩ := exists_weighted_normal_form τ ha P
  rw [hQ_mk] at hq ⊢
  suffices hQ0 : Q = 0 by rw [hQ0, map_zero]
  let ldeg : (Fin 2 →₀ ℕ) → ℤ := fun e => (e 0 : ℤ) - (a : ℤ) * (e 1 : ℤ)
  have hldeg_inj : ∀ e₁ ∈ Q.support, ∀ e₂ ∈ Q.support, ldeg e₁ = ldeg e₂ → e₁ = e₂ := by
    intro e₁ h1 e₂ h2 heq
    by_cases he1z : e₁ 1 = 0 <;> by_cases he2z : e₂ 1 = 0
    · ext k; fin_cases k
      · simp only [ldeg, he1z, he2z, Nat.cast_zero, mul_zero, sub_zero] at heq
        exact Int.ofNat.inj heq
      · simp [he1z, he2z]
    · exfalso
      have h2lt : e₂ 0 < a := (hQ_supp e₂ h2).resolve_left he2z
      have he2_pos : 1 ≤ e₂ 1 := Nat.pos_of_ne_zero he2z
      simp only [ldeg, he1z, Nat.cast_zero, mul_zero, sub_zero] at heq
      have h1' : (e₂ 0 : ℤ) < (a : ℤ) := Int.ofNat_lt.mpr h2lt
      have h2' : (a : ℤ) ≤ (a : ℤ) * (e₂ 1 : ℤ) := by
        have : (1 : ℤ) ≤ (e₂ 1 : ℤ) := Int.ofNat_le.mpr he2_pos
        nlinarith
      linarith [Nat.cast_nonneg (α := ℤ) (e₁ 0)]
    · exfalso
      have h1lt : e₁ 0 < a := (hQ_supp e₁ h1).resolve_left he1z
      have he1_pos : 1 ≤ e₁ 1 := Nat.pos_of_ne_zero he1z
      simp only [ldeg, he2z, Nat.cast_zero, mul_zero, sub_zero] at heq
      have h1' : (e₁ 0 : ℤ) < (a : ℤ) := Int.ofNat_lt.mpr h1lt
      have h2' : (a : ℤ) ≤ (a : ℤ) * (e₁ 1 : ℤ) := by
        have : (1 : ℤ) ≤ (e₁ 1 : ℤ) := Int.ofNat_le.mpr he1_pos
        nlinarith
      linarith [Nat.cast_nonneg (α := ℤ) (e₂ 0)]
    · have h1lt : e₁ 0 < a := (hQ_supp e₁ h1).resolve_left he1z
      have h2lt : e₂ 0 < a := (hQ_supp e₂ h2).resolve_left he2z
      simp only [ldeg] at heq
      have h10 : e₁ 0 = e₂ 0 ∧ e₁ 1 = e₂ 1 := by
        have hdiff : (e₁ 0 : ℤ) - (e₂ 0 : ℤ) = (a : ℤ) * ((e₁ 1 : ℤ) - (e₂ 1 : ℤ)) := by linarith
        have habs : |(e₁ 0 : ℤ) - (e₂ 0 : ℤ)| < (a : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        have ha_abs : |(a : ℤ)| = (a : ℤ) := abs_of_pos (by omega)
        have hmul_lt : (a : ℤ) * |(e₁ 1 : ℤ) - (e₂ 1 : ℤ)| < (a : ℤ) := by
          rw [← ha_abs, ← abs_mul, ← hdiff]
          rw [ha_abs]
          exact habs
        have hzero : |(e₁ 1 : ℤ) - (e₂ 1 : ℤ)| = 0 := by
          have hnonneg := abs_nonneg ((e₁ 1 : ℤ) - (e₂ 1 : ℤ))
          nlinarith
        have he12 : e₁ 1 = e₂ 1 := by
          have := abs_eq_zero.mp hzero
          omega
        have he0 : e₁ 0 = e₂ 0 := by
          have : (e₁ 0 : ℤ) = (e₂ 0 : ℤ) := by rw [he12] at hdiff; linarith
          exact_mod_cast this
        exact ⟨he0, he12⟩
      ext k; fin_cases k <;> simp [h10]
  have hQ_eval : mvPolyToLaurent A τ a Q = 0 := hq
  have hmono_eval : ∀ e : Fin 2 →₀ ℕ,
      mvPolyToLaurent A τ a (MvPolynomial.monomial e (Q.coeff e)) =
        LaurentPolynomial.C (algebraMap A (FractionRing A) (Q.coeff e * τ ^ (e 1))) *
          LaurentPolynomial.T (ldeg e) := by
    intro e
    have heq := (ExternalLit.AlgebraicDiagonals.fin2_finsupp_eq e)
    have hmul : MvPolynomial.monomial e (Q.coeff e) =
        MvPolynomial.C (Q.coeff e) * (MvPolynomial.X 0) ^ (e 0) * (MvPolynomial.X 1) ^ (e 1) := by
      rw [MvPolynomial.C_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, zero_add, mul_one,
        mul_one, ← heq]
    rw [hmul]
    simp only [mvPolyToLaurent, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply, mul_pow,
      LaurentPolynomial.T_pow, mul_one, ldeg]
    have hCpow : (LaurentPolynomial.C (algebraMap A (FractionRing A) τ)) ^ (e 1) =
        LaurentPolynomial.C (algebraMap A (FractionRing A) (τ ^ (e 1))) := by
      rw [map_pow, map_pow]
    rw [hCpow]
    have hT : (LaurentPolynomial.T (e 0 : ℤ) : LaurentPolynomial (FractionRing A)) *
        LaurentPolynomial.T ((e 1 : ℤ) * -(a : ℤ)) =
        LaurentPolynomial.T ((e 0 : ℤ) - (a : ℤ) * (e 1 : ℤ)) := by
      rw [← LaurentPolynomial.T_add]
      congr 1; ring
    calc LaurentPolynomial.C (algebraMap A (FractionRing A) (Q.coeff e)) *
          LaurentPolynomial.T (e 0 : ℤ) *
          (LaurentPolynomial.C (algebraMap A (FractionRing A) (τ ^ (e 1))) *
            LaurentPolynomial.T ((e 1 : ℤ) * -(a : ℤ)))
        = (LaurentPolynomial.C (algebraMap A (FractionRing A) (Q.coeff e)) *
            LaurentPolynomial.C (algebraMap A (FractionRing A) (τ ^ (e 1)))) *
          (LaurentPolynomial.T (e 0 : ℤ) * LaurentPolynomial.T ((e 1 : ℤ) * -(a : ℤ))) := by ring
      _ = LaurentPolynomial.C (algebraMap A (FractionRing A) (Q.coeff e)) *
          LaurentPolynomial.C (algebraMap A (FractionRing A) (τ ^ (e 1))) *
          LaurentPolynomial.T ((e 0 : ℤ) - (a : ℤ) * (e 1 : ℤ)) := by rw [hT]
  apply MvPolynomial.ext
  intro e
  rw [AddMonoidAlgebra.coeff_zero]
  change Q.coeff e = 0
  by_contra hne
  have he_supp : e ∈ Q.support := MvPolynomial.mem_support_iff.mpr hne
  have hsum_eval : ∑ e' ∈ Q.support,
      LaurentPolynomial.C (algebraMap A (FractionRing A) (Q.coeff e' * τ ^ (e' 1))) *
        LaurentPolynomial.T (ldeg e') = 0 := by
    calc ∑ e' ∈ Q.support,
          LaurentPolynomial.C (algebraMap A (FractionRing A) (Q.coeff e' * τ ^ (e' 1))) *
            LaurentPolynomial.T (ldeg e')
        = ∑ e' ∈ Q.support, mvPolyToLaurent A τ a (MvPolynomial.monomial e' (Q.coeff e')) :=
            Finset.sum_congr rfl fun e' _ => (hmono_eval e').symm
      _ = mvPolyToLaurent A τ a (∑ e' ∈ Q.support, MvPolynomial.monomial e' (Q.coeff e')) :=
            (map_sum _ _ _).symm
      _ = mvPolyToLaurent A τ a Q := by rw [← Q.as_sum]
      _ = 0 := hQ_eval
  have h0 : (∑ e' ∈ Q.support,
      LaurentPolynomial.C (algebraMap A (FractionRing A) (Q.coeff e' * τ ^ (e' 1))) *
        LaurentPolynomial.T (ldeg e')).coeff (ldeg e) = 0 := by
    rw [hsum_eval, AddMonoidAlgebra.coeff_zero]; rfl
  have hcoeff_sum : ∀ (s : Finset (Fin 2 →₀ ℕ))
      (g : (Fin 2 →₀ ℕ) → LaurentPolynomial (FractionRing A)) (m : ℤ),
      (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
    intro s g m
    induction s using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.coeff_zero]
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  rw [hcoeff_sum] at h0
  simp_rw [laurent_C_mul_T_coeff] at h0
  have hsingle : (∑ e' ∈ Q.support,
      if ldeg e' = ldeg e then algebraMap A (FractionRing A) (Q.coeff e' * τ ^ (e' 1)) else 0) =
      algebraMap A (FractionRing A) (Q.coeff e * τ ^ (e 1)) := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' he' hne'
      rw [ite_eq_right_iff]
      intro heq
      exact absurd (hldeg_inj e' he' e he_supp heq) hne'
    · intro hnot; exact absurd he_supp hnot
  rw [hsingle] at h0
  have hprod0 : Q.coeff e * τ ^ (e 1) = 0 :=
    (IsFractionRing.injective A (FractionRing A)) (by rw [h0, map_zero])
  rcases mul_eq_zero.mp hprod0 with hce | hτ0
  · exact hne hce
  · exact pow_ne_zero (e 1) hτ hτ0

/-- **`WeightedNodeQuot A τ a` is an integral domain** whenever `A` is a domain, `τ ≠ 0`, `a ≥ 1`. -/
theorem weightedNodeQuot_isDomain {A : Type u} [CommRing A] [IsDomain A]
    {τ : A} (hτ : τ ≠ 0) {a : ℕ} (ha : 1 ≤ a) :
    IsDomain (WeightedNodeQuot A τ a) :=
  (weightedNodeToLaurent_injective hτ ha).isDomain (weightedNodeToLaurent A τ a)

/-- **`X₁` is a nonzerodivisor in `WeightedNodeQuot A τ a`** for any domain `A`, `τ ≠ 0`, `a ≥ 1`. -/
theorem wnX1_nonzerodivisor {A : Type u} [CommRing A] [IsDomain A]
    {τ : A} (hτ : τ ≠ 0) {a : ℕ} (ha : 1 ≤ a) (f : WeightedNodeQuot A τ a)
    (hf : (wnX1 : WeightedNodeQuot A τ a) * f = 0) : f = 0 := by
  have hX1_ne : (wnX1 : WeightedNodeQuot A τ a) ≠ 0 := by
    intro h0
    have hT : weightedNodeToLaurent A τ a wnX1 = 0 := by rw [h0, map_zero]
    have hT1 : weightedNodeToLaurent A τ a wnX1 = LaurentPolynomial.T 1 := by
      simp [weightedNodeToLaurent, wnX1, mvPolyToLaurent]
    rw [hT1] at hT
    have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial (FractionRing A)).coeff 1 = (0 : FractionRing A) := by
      rw [hT, AddMonoidAlgebra.coeff_zero]; rfl
    have h1' : (LaurentPolynomial.T 1 : LaurentPolynomial (FractionRing A)).coeff 1 = 1 := by
      rw [← one_mul (LaurentPolynomial.T 1), ← map_one LaurentPolynomial.C, laurent_C_mul_T_coeff]
      simp
    exact one_ne_zero (h1'.symm.trans h1)
  have _ : IsDomain (WeightedNodeQuot A τ a) := weightedNodeQuot_isDomain hτ ha
  exact (mul_eq_zero.mp hf).resolve_left hX1_ne

/-- **Base-Change Blowup Map `(X₁, X₂) ↦ (X₁, X₁ W)`** from `A[X₁, X₂]/(X₁ X₂ - τ)` (`a = 1`)
directly to `A[X₁, W]/(X₁² W - τ)` (`a = 2`) over `A` (eliminating `A''` and `ϖ` completely!). -/
def blowupHom (A : Type u) [CommRing A] (τ : A) :
    WeightedNodeQuot A τ 1 →ₐ[A] WeightedNodeQuot A τ 2 :=
  Ideal.Quotient.liftₐ (weightedNodeIdeal A τ 1)
    (MvPolynomial.aeval ![(wnX1 : WeightedNodeQuot A τ 2), wnX1 * wnY])
    (by
      intro f hf
      rw [weightedNodeIdeal, Ideal.mem_span_singleton] at hf
      rcases hf with ⟨g, rfl⟩
      simp only [map_mul, map_sub, pow_one, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hrel := wnX1_pow_mul_wnY A τ 2
      have h2 : (wnX1 : WeightedNodeQuot A τ 2) * (wnX1 * wnY) = wnX1 ^ 2 * wnY := by ring
      rw [h2, hrel, sub_self, zero_mul])

theorem blowupHom_wnX1 (A : Type u) [CommRing A] (τ : A) :
    blowupHom A τ wnX1 = (wnX1 : WeightedNodeQuot A τ 2) := by
  change MvPolynomial.aeval ![(wnX1 : WeightedNodeQuot A τ 2), wnX1 * wnY] (MvPolynomial.X 0) = _
  rw [MvPolynomial.aeval_X]; rfl

theorem blowupHom_wnY (A : Type u) [CommRing A] (τ : A) :
    blowupHom A τ wnY = (wnX1 : WeightedNodeQuot A τ 2) * wnY := by
  change MvPolynomial.aeval ![(wnX1 : WeightedNodeQuot A τ 2), wnX1 * wnY] (MvPolynomial.X 1) = _
  rw [MvPolynomial.aeval_X]; rfl

/-- The blowup map `(X₁, X₂) ↦ (X₁, X₁ W)` is **injective** over any domain `A` with `τ ≠ 0`. -/
theorem blowupHom_injective {A : Type u} [CommRing A] [IsDomain A] {τ : A} (hτ : τ ≠ 0) :
    Function.Injective (blowupHom A τ) := by
  have hcomm : (weightedNodeToLaurent A τ 2).comp (blowupHom A τ).toRingHom =
      weightedNodeToLaurent A τ 1 := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change weightedNodeToLaurent A τ 2 (blowupHom A τ (algebraMap A (WeightedNodeQuot A τ 1) c)) =
        weightedNodeToLaurent A τ 1 (Ideal.Quotient.mk _ (MvPolynomial.C c))
      rw [AlgHom.commutes]
      change weightedNodeToLaurent A τ 2 (Ideal.Quotient.mk _ (MvPolynomial.C c)) =
        weightedNodeToLaurent A τ 1 (Ideal.Quotient.mk _ (MvPolynomial.C c))
      simp [weightedNodeToLaurent, mvPolyToLaurent]
    · intro i
      fin_cases i
      · change weightedNodeToLaurent A τ 2 (blowupHom A τ wnX1) =
          weightedNodeToLaurent A τ 1 wnX1
        rw [blowupHom_wnX1]
        simp [weightedNodeToLaurent, wnX1, mvPolyToLaurent]
      · change weightedNodeToLaurent A τ 2 (blowupHom A τ wnY) =
          weightedNodeToLaurent A τ 1 wnY
        rw [blowupHom_wnY, map_mul]
        simp only [weightedNodeToLaurent, wnX1, wnY, Ideal.Quotient.lift_mk, mvPolyToLaurent,
          MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
          Nat.cast_ofNat, Nat.cast_one]
        rw [← mul_assoc, mul_comm (LaurentPolynomial.T 1), mul_assoc, ← LaurentPolynomial.T_add]
        norm_num
  intro x y hxy
  apply weightedNodeToLaurent_injective hτ (by decide : 1 ≤ 1)
  have hx := RingHom.congr_fun hcomm x
  have hy := RingHom.congr_fun hcomm y
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hx hy
  rw [← hx, ← hy, hxy]

/-! ### Part 1B: Logarithmic Derivation `δ(x) = X₁ u_x` & Uniform `m₀ = 1` Pole Clearing -/

/-- The logarithmic derivation `δ = X₁ ∂_{X₁} - 2 W ∂_W` on `A[[X₁, W]]`, defined coefficientwise
by `coeff (i, j) (logDeriv F) = (i - 2 j) · coeff (i, j) F`. Works identically in ALL
characteristics `p ≥ 2` (including `p = 2`, where `2 = 0` and `δ = X₁ ∂_{X₁}`). -/
def logDeriv (A : Type u) [CommRing A] : MvPowerSeries (Fin 2) A →ₗ[A] MvPowerSeries (Fin 2) A where
  toFun F := fun e => (((e 0 : ℤ) - 2 * (e 1 : ℤ)) : A) * MvPowerSeries.coeff e F
  map_add' F G := by
    apply MvPowerSeries.ext; intro e
    change (((e 0 : ℤ) - 2 * (e 1 : ℤ)) : A) * MvPowerSeries.coeff e (F + G) =
      (((e 0 : ℤ) - 2 * (e 1 : ℤ)) : A) * MvPowerSeries.coeff e F +
      (((e 0 : ℤ) - 2 * (e 1 : ℤ)) : A) * MvPowerSeries.coeff e G
    rw [map_add, mul_add]
  map_smul' c F := by
    apply MvPowerSeries.ext; intro e
    change (((e 0 : ℤ) - 2 * (e 1 : ℤ)) : A) * MvPowerSeries.coeff e (c • F) =
      c * ((((e 0 : ℤ) - 2 * (e 1 : ℤ)) : A) * MvPowerSeries.coeff e F)
    rw [map_smul, smul_eq_mul]
    ring

@[simp]
lemma coeff_logDeriv {A : Type u} [CommRing A] (F : MvPowerSeries (Fin 2) A) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (logDeriv A F) =
      (((e 0 : ℤ) - 2 * (e 1 : ℤ)) : A) * MvPowerSeries.coeff e F := rfl

/-- Leibniz rule for `logDeriv` on `A[[X₁, W]]` in ALL characteristics. -/
theorem logDeriv_mul {A : Type u} [CommRing A] (F G : MvPowerSeries (Fin 2) A) :
    logDeriv A (F * G) = F * logDeriv A G + logDeriv A F * G := by
  apply MvPowerSeries.ext; intro e
  simp only [coeff_logDeriv, map_add, MvPowerSeries.coeff_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun pq hpq => ?_
  have hsum : pq.1 + pq.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
  have h0 : (e 0 : ℤ) = (pq.1 0 : ℤ) + (pq.2 0 : ℤ) := by
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hsum; simp at this; omega
  have h1 : (e 1 : ℤ) = (pq.1 1 : ℤ) + (pq.2 1 : ℤ) := by
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hsum; simp at this; omega
  have hcast : (((e 0 : ℤ) - 2 * (e 1 : ℤ)) : A) =
      (((pq.2 0 : ℤ) - 2 * (pq.2 1 : ℤ)) : A) + (((pq.1 0 : ℤ) - 2 * (pq.1 1 : ℤ)) : A) := by
    rw [h0, h1]; push_cast; ring
  rw [hcast]
  ring

/-- `logDeriv` annihilates the blowup relation `X₁² W - τ` identically in ALL characteristics! -/
theorem logDeriv_annihilates_blowupRel (A : Type u) [CommRing A] (τ : A) :
    logDeriv A ((MvPowerSeries.X (0 : Fin 2)) ^ 2 * MvPowerSeries.X 1 - MvPowerSeries.C τ) = 0 := by
  apply MvPowerSeries.ext; intro e
  rw [map_zero, coeff_logDeriv, map_sub, MvPowerSeries.coeff_C,
    mvPowerSeries_X_pow_eq_monomial, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
    mul_one, MvPowerSeries.coeff_monomial]
  by_cases h1 : e = Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1
  · subst h1; simp
  · by_cases h2 : e = 0
    · subst h2; simp
    · simp [h1, h2]

/-- Pullback of a formal branch expansion `x = α₀ + ∑_{n≥1} (α_n X₁^n + β_n X₂^n)` along
`X₂ = X₁ W` into `A[[X₁, W]]`. -/
def blowupPullbackSeries {A : Type u} [CommRing A] (α β : ℕ → A) : MvPowerSeries (Fin 2) A :=
  fun e =>
    if e 1 = 0 then α (e 0)
    else if e 0 = e 1 then β (e 1)
    else 0

@[simp]
private lemma coeff_blowupPullbackSeries {A : Type u} [CommRing A] (α β : ℕ → A) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (blowupPullbackSeries α β) =
      if e 1 = 0 then α (e 0) else if e 0 = e 1 then β (e 1) else 0 := rfl

/-- **Uniform `m₀ = 1` Pole Clearing (Gem 1, Remark 3.5 in ALL characteristics `p ≥ 2`)**:
For `x = α₀ + ∑_{n≥1} (α_n X₁^n + β_n (X₁ W)^n)` pulled back along `X₂ = X₁ W`:
1. `logDeriv x = X₁ * u_x` with explicit `u_x ∈ A[[X₁, W]]`;
2. `u_x(0, 0) = α₁` in **every characteristic `p ≥ 2`** (no `p = 2` exception!);
3. Whenever `α₁` is a unit in `A`, `u_x` is a unit in `A[[X₁, W]]`, and for ANY regular
   `f_k ∈ A[[X₁, W]]`, the scaled function `b̃_k := X₁ W f_k u_x⁻¹ ∈ A[[X₁, W]]` is regular
   and satisfies `(X₁ u_x) * b̃_k = (X₁² W) * f_k` (uniform exponent `m₀ = 1`). -/
theorem blowup_pole_clearing_uniform {A : Type u} [CommRing A] (α β : ℕ → A)
    (hα₁ : IsUnit (α 1)) (f_k : MvPowerSeries (Fin 2) A) :
    ∃ (u_x b_tilde : MvPowerSeries (Fin 2) A),
      logDeriv A (blowupPullbackSeries α β) = MvPowerSeries.X (0 : Fin 2) * u_x ∧
      MvPowerSeries.constantCoeff u_x = α 1 ∧
      IsUnit u_x ∧
      (MvPowerSeries.X (0 : Fin 2) * u_x) * b_tilde =
        ((MvPowerSeries.X (0 : Fin 2)) ^ 2 * MvPowerSeries.X 1) * f_k := by
  let u_x : MvPowerSeries (Fin 2) A := fun e =>
    MvPowerSeries.coeff (e + Finsupp.single 0 1) (logDeriv A (blowupPullbackSeries α β))
  have hdiv : logDeriv A (blowupPullbackSeries α β) = MvPowerSeries.X (0 : Fin 2) * u_x := by
    apply MvPowerSeries.ext; intro e
    rw [mvPowerSeries_coeff_X_mul]
    split_ifs with h0
    · rw [coeff_logDeriv, coeff_blowupPullbackSeries]
      by_cases h1 : e 1 = 0
      · simp [h0, h1]
      · have hne : e 0 ≠ e 1 := by omega
        simp [h1, hne]
    · have hsub : (e - Finsupp.single (0 : Fin 2) 1) + Finsupp.single 0 1 = e := by
        apply Finsupp.ext; intro k; fin_cases k
        · simp; omega
        · simp
      change MvPowerSeries.coeff e (logDeriv A (blowupPullbackSeries α β)) =
        MvPowerSeries.coeff ((e - Finsupp.single 0 1) + Finsupp.single 0 1)
          (logDeriv A (blowupPullbackSeries α β))
      rw [hsub]
  have hconst : MvPowerSeries.constantCoeff u_x = α 1 := by
    have h0 : MvPowerSeries.constantCoeff u_x = MvPowerSeries.coeff 0 u_x := by
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
    rw [h0]
    change MvPowerSeries.coeff (0 + Finsupp.single (0 : Fin 2) 1)
      (logDeriv A (blowupPullbackSeries α β)) = α 1
    rw [zero_add, coeff_logDeriv, coeff_blowupPullbackSeries]
    simp
  have hu_unit : IsUnit u_x := MvPowerSeries.isUnit_iff_constantCoeff.mpr (hconst ▸ hα₁)
  rcases hu_unit with ⟨uUnit, huEq⟩
  let b_tilde : MvPowerSeries (Fin 2) A :=
    MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X 1 * f_k * (↑uUnit⁻¹ : MvPowerSeries (Fin 2) A)
  refine ⟨u_x, b_tilde, hdiv, hconst, ⟨uUnit, huEq⟩, ?_⟩
  dsimp only [b_tilde]
  rw [← huEq]
  have hcancel : (↑uUnit : MvPowerSeries (Fin 2) A) * (↑uUnit⁻¹ : MvPowerSeries (Fin 2) A) = 1 :=
    Units.mul_inv uUnit
  calc (MvPowerSeries.X (0 : Fin 2) * ↑uUnit) *
        (MvPowerSeries.X 0 * MvPowerSeries.X 1 * f_k * ↑uUnit⁻¹)
      = ((MvPowerSeries.X (0 : Fin 2)) ^ 2 * MvPowerSeries.X 1) * f_k * (↑uUnit * ↑uUnit⁻¹) := by ring
    _ = ((MvPowerSeries.X (0 : Fin 2)) ^ 2 * MvPowerSeries.X 1) * f_k := by rw [hcancel, mul_one]

/-! ### Part 1C: Exact Uniqueness (via `τ`-Adic Separatedness) of Weighted Expansions -/

/-- Canonical weighted expansion power series
`∑_{n ≥ 0} α_n X₁^n + ∑_{m ≥ 0} ∑_{r < a} β_{m, r} X₁^r Y^{m+1}` in `R[[X₁, Y]]`. -/
def weightedExpansionSeries {R : Type u} [CommRing R] {a : ℕ}
    (α : ℕ → R) (β : ℕ → Fin a → R) : MvPowerSeries (Fin 2) R :=
  fun e =>
    if e 1 = 0 then α (e 0)
    else if h : e 0 < a then β (e 1 - 1) ⟨e 0, h⟩
    else 0

@[simp]
private lemma coeff_weightedExpansionSeries {R : Type u} [CommRing R] {a : ℕ}
    (α : ℕ → R) (β : ℕ → Fin a → R) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (weightedExpansionSeries α β) =
      if e 1 = 0 then α (e 0)
      else if h : e 0 < a then β (e 1 - 1) ⟨e 0, h⟩
      else 0 := rfl

/-- **4-Line Exact Uniqueness of the Weighted Expansion (`paper.tex` v7 Prop 3.4)**:
Over ANY commutative ring `R` that is `τ`-adically separated (`∀ r, (∀ k, τ^k ∣ r) → r = 0`)
and any `a ≥ 1`, if a canonical expansion `F(α, β) ∈ R[[X₁, Y]]` lies in the ideal
`(X₁^a Y - τ) · R[[X₁, Y]]`, then `α = 0`, `β = 0`, and the quotient `Q = 0`! -/
theorem weightedNode_expansion_unique {R : Type u} [CommRing R] {τ : R}
    (hsep : ∀ r : R, (∀ k : ℕ, τ ^ k ∣ r) → r = 0) {a : ℕ}
    (α : ℕ → R) (β : ℕ → Fin a → R) (Q : MvPowerSeries (Fin 2) R)
    (hrel : weightedExpansionSeries α β =
      ((MvPowerSeries.X (0 : Fin 2)) ^ a * MvPowerSeries.X 1 - MvPowerSeries.C τ) * Q) :
    α = 0 ∧ β = 0 ∧ Q = 0 := by
  have hcoeff_prod : ∀ i j : ℕ,
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j)
        (((MvPowerSeries.X (0 : Fin 2)) ^ a * MvPowerSeries.X 1 - MvPowerSeries.C τ) * Q) =
      (if a ≤ i ∧ 1 ≤ j then
        MvPowerSeries.coeff (Finsupp.single 0 (i - a) + Finsupp.single 1 (j - 1)) Q
       else 0) -
      τ * MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) Q := by
    intro i j
    rw [sub_mul, map_sub, MvPowerSeries.coeff_C_mul]
    congr 1
    rw [mvPowerSeries_X_pow_eq_monomial, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
      mul_one, MvPowerSeries.coeff_monomial_mul]
    have hle_iff : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 1 ≤
        Finsupp.single 0 i + Finsupp.single 1 j ↔ a ≤ i ∧ 1 ≤ j := by
      constructor
      · intro h
        exact ⟨by simpa using h 0, by simpa using h 1⟩
      · rintro ⟨hi, hj⟩ k
        fin_cases k <;> simp [hi, hj]
    by_cases h2 : a ≤ i ∧ 1 ≤ j
    · simp only [hle_iff.mpr h2, h2, ↓reduceIte, one_mul]
      exact congrArg (fun d => MvPowerSeries.coeff d Q) (by
        apply Finsupp.ext; intro k; fin_cases k <;> simp)
    · have h1 : ¬ (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 1 ≤
          Finsupp.single 0 i + Finsupp.single 1 j) := fun h => h2 (hle_iff.mp h)
      simp only [h1, h2, ↓reduceIte]
  have hstep : ∀ i j : ℕ,
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j) Q =
        τ * MvPowerSeries.coeff (Finsupp.single 0 (i + a) + Finsupp.single 1 (j + 1)) Q := by
    intro i j
    have h0 := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (i + a) + Finsupp.single 1 (j + 1))) hrel
    rw [hcoeff_prod (i + a) (j + 1)] at h0
    have hlhs : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (i + a) + Finsupp.single 1 (j + 1))
        (weightedExpansionSeries α β) = 0 := by
      rw [coeff_weightedExpansionSeries]
      have hnot : ¬ (i + a < a) := by omega
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        zero_add, add_zero, Nat.succ_ne_zero, hnot, ↓reduceIte, ↓reduceDIte]
    have hcond : a ≤ i + a ∧ 1 ≤ j + 1 := ⟨Nat.le_add_left a i, Nat.succ_pos j⟩
    rw [hlhs, ite_eq_left hcond, Nat.add_sub_cancel, Nat.add_sub_cancel] at h0
    exact (sub_eq_zero.mp h0.symm)
  have hQ0 : Q = 0 := by
    apply MvPowerSeries.ext; intro e
    rw [map_zero, ExternalLit.AlgebraicDiagonals.fin2_finsupp_eq e]
    apply hsep
    intro k
    have hpow : ∀ k i j : ℕ,
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j) Q =
          τ ^ k * MvPowerSeries.coeff (Finsupp.single 0 (i + k * a) + Finsupp.single 1 (j + k)) Q := by
      intro k
      induction k with
      | zero => intro i j; simp
      | succ k ih =>
        intro i j
        rw [ih i j, hstep (i + k * a) (j + k), pow_succ, mul_assoc]
        congr 1
        exact congrArg (fun d => τ * MvPowerSeries.coeff d Q) (by
          apply Finsupp.ext; intro t; fin_cases t <;> simp <;> ring)
    exact ⟨_, hpow k (e 0) (e 1)⟩
  rw [hQ0, mul_zero] at hrel
  refine ⟨?_, ?_, hQ0⟩
  · ext n
    have := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 0)) hrel
    rw [map_zero, coeff_weightedExpansionSeries] at this
    simpa using this
  · ext m r
    have := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) r.val + Finsupp.single 1 (m + 1))) hrel
    rw [map_zero, coeff_weightedExpansionSeries] at this
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      zero_add, add_zero, Nat.succ_ne_zero, ↓reduceIte, r.isLt, ↓reduceDIte, Nat.add_sub_cancel] at this
    exact this

/-- Every `PowerSeries K` is `X`-adically separated (so `weightedNode_expansion_unique` applies
directly over `K[[π]]` with `τ = π` or any `τ = π^e · u`, `e ≥ 1`). -/
theorem powerSeries_X_pow_separated {K : Type u} [CommRing K] {e : ℕ} (he : 1 ≤ e)
    (u : PowerSeries K) :
    ∀ r : PowerSeries K, (∀ k : ℕ, (PowerSeries.X ^ e * u) ^ k ∣ r) → r = 0 := by
  intro r hr
  apply PowerSeries.ext; intro n
  rw [map_zero]
  obtain ⟨q, hq⟩ := hr (n + 1)
  rw [hq, mul_pow, ← pow_mul, mul_assoc, PowerSeries.coeff_X_pow_mul']
  have hlt : ¬ (e * (n + 1) ≤ n) := by nlinarith
  simp only [hlt, ↓reduceIte]

/-- Explicit existence of the canonical weighted expansion for ANY `G ∈ K[[X₁, Y]]` over
`R = K[[T]]` with `τ = T` (exhibiting `weightedAlphaSeries` and `weightedBetaSeries` directly
as the unique coefficients modulo `X₁^a Y - T`!). -/
def weightedAlphaSeries {K : Type u} [CommSemiring K] (H : MvPowerSeries (Fin 2) K)
    (a n : ℕ) : PowerSeries K :=
  PowerSeries.mk fun k =>
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (n + a * k) + Finsupp.single 1 k) H

/-- Canonical negative-branch coefficient series `β_{m, r}(T) = ∑_{k≥0} c_{r+ak, m+1+k} T^k`
(`m ≥ 0`, `r < a`) for `X₁^r Y^{m+1}` modulo `X₁^a Y - T`. -/
def weightedBetaSeries {K : Type u} [CommSemiring K] (H : MvPowerSeries (Fin 2) K)
    {a : ℕ} (m : ℕ) (r : Fin a) : PowerSeries K :=
  PowerSeries.mk fun k =>
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (r.val + a * k) + Finsupp.single 1 (m + 1 + k)) H

/-- Exact congruence `H(X₁, Y) ≡ F(α(T), β(T)) (mod X₁^a Y - T)` in `(K[[T]])[[X₁, Y]]`! -/
theorem weightedNode_expansion_exists_over_powerSeries {K : Type u} [CommRing K]
    (H : MvPowerSeries (Fin 2) K) {a : ℕ} :
    let H_T : MvPowerSeries (Fin 2) (PowerSeries K) :=
      fun e => PowerSeries.C (MvPowerSeries.coeff e H)
    ∃ Q : MvPowerSeries (Fin 2) (PowerSeries K),
      H_T - weightedExpansionSeries (a := a) (weightedAlphaSeries H a) (weightedBetaSeries (a := a) H) =
        ((MvPowerSeries.X (0 : Fin 2)) ^ a * MvPowerSeries.X 1 - MvPowerSeries.C PowerSeries.X) * Q := by
  intro H_T
  let Q : MvPowerSeries (Fin 2) (PowerSeries K) := fun e =>
    PowerSeries.mk fun k =>
      MvPowerSeries.coeff
        (Finsupp.single (0 : Fin 2) (e 0 + a * (k + 1)) + Finsupp.single 1 (e 1 + k + 1)) H
  refine ⟨Q, ?_⟩
  apply MvPowerSeries.ext; intro e
  rw [map_sub, sub_mul, map_sub, MvPowerSeries.coeff_C_mul]
  have heq := ExternalLit.AlgebraicDiagonals.fin2_finsupp_eq e
  have hXQ : MvPowerSeries.coeff e
      (((MvPowerSeries.X (0 : Fin 2)) ^ a * MvPowerSeries.X 1) * Q) =
      if a ≤ e 0 ∧ 1 ≤ e 1 then
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (e 0 - a) + Finsupp.single 1 (e 1 - 1)) Q
      else 0 := by
    rw [mvPowerSeries_X_pow_eq_monomial, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
      mul_one, MvPowerSeries.coeff_monomial_mul]
    have hle_iff : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 1 ≤ e ↔ a ≤ e 0 ∧ 1 ≤ e 1 := by
      constructor
      · intro h; exact ⟨by simpa using h 0, by simpa using h 1⟩
      · rintro ⟨h0, h1⟩ k; fin_cases k <;> simp [h0, h1]
    by_cases h2 : a ≤ e 0 ∧ 1 ≤ e 1
    · simp only [hle_iff.mpr h2, h2, ↓reduceIte, one_mul]
      exact congrArg (fun d => MvPowerSeries.coeff d Q) (by
        apply Finsupp.ext; intro k; fin_cases k <;> simp)
    · have h1 : ¬ (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 1 ≤ e) :=
        fun h => h2 (hle_iff.mp h)
      simp only [h1, h2, ↓reduceIte]
  rw [hXQ, coeff_weightedExpansionSeries]
  apply PowerSeries.ext; intro k
  have hXmul : PowerSeries.coeff k (PowerSeries.X * MvPowerSeries.coeff e Q) =
      if k = 0 then 0 else PowerSeries.coeff (k - 1) (MvPowerSeries.coeff e Q) := by
    rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul']
    cases k <;> simp
  rw [map_sub, map_sub, hXmul]
  change PowerSeries.coeff k (PowerSeries.C (MvPowerSeries.coeff e H)) -
      PowerSeries.coeff k (if e 1 = 0 then weightedAlphaSeries H a (e 0)
        else if h : e 0 < a then weightedBetaSeries (a := a) H (e 1 - 1) ⟨e 0, h⟩ else 0) =
    PowerSeries.coeff k
      (if a ≤ e 0 ∧ 1 ≤ e 1 then
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (e 0 - a) + Finsupp.single 1 (e 1 - 1)) Q
       else 0) -
    (if k = 0 then 0 else PowerSeries.coeff (k - 1) (MvPowerSeries.coeff e Q))
  have hQ_coeff : ∀ (d : Fin 2 →₀ ℕ) (n : ℕ),
      PowerSeries.coeff n (MvPowerSeries.coeff d Q) =
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (d 0 + a * (n + 1)) + Finsupp.single 1 (d 1 + n + 1)) H := by
    intro d n
    change PowerSeries.coeff n (PowerSeries.mk fun k =>
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (d 0 + a * (k + 1)) + Finsupp.single 1 (d 1 + k + 1)) H) = _
    exact PowerSeries.coeff_mk n _
  rw [PowerSeries.coeff_C]
  by_cases he1 : e 1 = 0
  · have hnot : ¬ (a ≤ e 0 ∧ 1 ≤ e 1) := by omega
    rw [ite_eq_right hnot, map_zero (PowerSeries.coeff k), ite_eq_left he1]
    simp only [weightedAlphaSeries, PowerSeries.coeff_mk]
    cases k with
    | zero =>
      simp only [↓reduceIte, mul_zero, add_zero, sub_zero]
      rw [← he1, ← heq]
      ring
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, Nat.add_sub_cancel, hQ_coeff]
      rw [he1, zero_add]
  · by_cases he0 : e 0 < a
    · have hnot : ¬ (a ≤ e 0 ∧ 1 ≤ e 1) := by omega
      rw [ite_eq_right hnot, map_zero (PowerSeries.coeff k), ite_eq_right he1, dite_eq_left he0]
      simp only [weightedBetaSeries, PowerSeries.coeff_mk]
      have he1_sub : e 1 - 1 + 1 = e 1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero he1)
      cases k with
      | zero =>
        simp only [↓reduceIte, mul_zero, add_zero, sub_zero, he1_sub]
        rw [← heq]
        ring
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, Nat.add_sub_cancel, he1_sub, hQ_coeff]
        rw [add_assoc]
    · have hboth : a ≤ e 0 ∧ 1 ≤ e 1 := ⟨not_lt.mp he0, Nat.pos_of_ne_zero he1⟩
      rw [ite_eq_left hboth, ite_eq_right he1, dite_eq_right he0,
        map_zero (PowerSeries.coeff k), sub_zero]
      have hQ1 : PowerSeries.coeff k
          (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (e 0 - a) + Finsupp.single 1 (e 1 - 1)) Q) =
          MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (e 0 + a * k) + Finsupp.single 1 (e 1 + k)) H := by
        rw [hQ_coeff]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_add, add_zero]
        have ha_mul : a * (k + 1) = a * k + a := by ring
        exact congrArg (fun d => MvPowerSeries.coeff d H) (by
          apply Finsupp.ext; intro t
          fin_cases t
          · simp; omega
          · simp; omega)
      rw [hQ1]
      cases k with
      | zero =>
        simp only [↓reduceIte, mul_zero, add_zero, sub_zero]
        rw [← heq]
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hQ_coeff]
        rw [add_assoc, sub_self]

/-! ### Part 1D: Uniform Char-`p` Algebraicity via `G(x, y) = H(x, y^a)` + `diag_isAlgebraic_of_charP` -/

/-- Univariate power substitution `f(T) ↦ f(Z^a)` on `PowerSeries K` (`a ≥ 1`). -/
def substPow {K : Type u} [CommSemiring K] (a : ℕ) (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun m => if a ∣ m then PowerSeries.coeff (m / a) f else 0

lemma coeff_substPow {K : Type u} [CommSemiring K] (a : ℕ) (f : PowerSeries K) (m : ℕ) :
    PowerSeries.coeff m (substPow a f) = if a ∣ m then PowerSeries.coeff (m / a) f else 0 := by
  simp [substPow]

/-- `substPow a` is a ring homomorphism `K[[T]] →+* K[[Z]]` for any `a ≥ 1`. -/
def substPowHom (K : Type u) [CommSemiring K] {a : ℕ} (ha : 1 ≤ a) :
    PowerSeries K →+* PowerSeries K where
  toFun := substPow a
  map_one' := by
    apply PowerSeries.ext; intro m
    rw [coeff_substPow, PowerSeries.coeff_one, PowerSeries.coeff_one]
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      by_cases hd : a ∣ m
      · have hdiv : m / a ≠ 0 := by
          rcases hd with ⟨k, rfl⟩
          rw [Nat.mul_div_cancel_left k (by omega)]
          intro hk; exact hm (by simp [hk])
        simp [hd, hdiv]
      · simp [hd]
  map_mul' f g := by
    classical
    apply PowerSeries.ext; intro m
    rw [coeff_substPow, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    by_cases hd : a ∣ m
    · simp only [hd, ↓reduceIte]
      rcases hd with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left k (by omega)]
      let S := (Finset.HasAntidiagonal.antidiagonal (a * k)).filter (fun q => a ∣ q.1 ∧ a ∣ q.2)
      have hfilt : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (a * k),
          PowerSeries.coeff q.1 (substPow a f) * PowerSeries.coeff q.2 (substPow a g) =
          ∑ q ∈ S, PowerSeries.coeff q.1 (substPow a f) * PowerSeries.coeff q.2 (substPow a g) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
        simp only [S, Finset.mem_filter, hq, true_and, not_and_or] at hnot
        rcases hnot with h1 | h2
        · simp [coeff_substPow, h1]
        · simp [coeff_substPow, h2]
      rw [hfilt]
      refine Finset.sum_nbij'
        (fun p : ℕ × ℕ => (a * p.1, a * p.2))
        (fun q : ℕ × ℕ => (q.1 / a, q.2 / a))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
        exact ⟨by rw [← mul_add, hp], dvd_mul_right a p.1, dvd_mul_right a p.2⟩
      · intro q hq
        simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
        rcases hq.2.1 with ⟨u, hu⟩; rcases hq.2.2 with ⟨v, hv⟩
        rw [hu, hv, Nat.mul_div_cancel_left u (by omega), Nat.mul_div_cancel_left v (by omega)]
        have : a * (u + v) = a * k := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      · intro p _
        ext
        · exact Nat.mul_div_cancel_left p.1 (by omega : 0 < a)
        · exact Nat.mul_div_cancel_left p.2 (by omega : 0 < a)
      · intro q hq
        simp only [S, Finset.mem_filter] at hq
        ext <;> simp [Nat.mul_div_cancel' hq.2.1, Nat.mul_div_cancel' hq.2.2]
      · intro p _
        simp only [coeff_substPow, dvd_mul_right, ↓reduceIte,
          Nat.mul_div_cancel_left p.1 (by omega : 0 < a),
          Nat.mul_div_cancel_left p.2 (by omega : 0 < a)]
    · simp only [hd, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun q hq => ?_
      have hsum : q.1 + q.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      rw [coeff_substPow, coeff_substPow]
      by_cases h1 : a ∣ q.1
      · have h2 : ¬ (a ∣ q.2) := fun h2 => hd (hsum ▸ dvd_add h1 h2)
        simp [h2]
      · simp [h1]
  map_zero' := by apply PowerSeries.ext; intro m; simp [coeff_substPow]
  map_add' f g := by apply PowerSeries.ext; intro m; simp only [coeff_substPow, map_add]; split_ifs <;> simp

/-- Residue-class slice `B_{r}(T) = ∑_k A_{a k + r} T^k` of a polynomial `A ∈ K[Z]`. -/
def polyModSlice {K : Type u} [CommSemiring K] (a r : ℕ) (A : Polynomial K) : Polynomial K :=
  ∑ k ∈ Finset.range (A.natDegree + 1), Polynomial.monomial k (A.coeff (a * k + r))

lemma coeff_polyModSlice {K : Type u} [CommSemiring K] {a : ℕ} (ha : 1 ≤ a) (r : ℕ)
    (A : Polynomial K) (k : ℕ) :
    (polyModSlice a r A).coeff k = A.coeff (a * k + r) := by
  classical
  simp only [polyModSlice, poly_finset_sum_coeff, Polynomial.coeff_monomial]
  by_cases hk : k < A.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [Finset.sum_eq_zero]
    · symm
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have : A.natDegree < k := by omega
      nlinarith
    · intro j hj
      have hjlt := Finset.mem_range.mp hj
      simp [show j ≠ k by omega]

/-- Every polynomial `A ∈ K[Z]` decomposes cleanly into `∑_{r < a} Z^r · B_r(Z^a)` in `K[[Z]]`. -/
lemma poly_eq_sum_modSlices {K : Type u} [CommSemiring K] {a : ℕ} (ha : 1 ≤ a) (A : Polynomial K) :
    (A : PowerSeries K) =
      ∑ r : Fin a, PowerSeries.X ^ r.val * substPowHom K ha (polyModSlice a r.val A : PowerSeries K) := by
  apply PowerSeries.ext; intro m
  rw [Polynomial.coeff_coe, map_sum]
  have hterm : ∀ r : Fin a,
      PowerSeries.coeff m (PowerSeries.X ^ r.val * substPowHom K ha (polyModSlice a r.val A : PowerSeries K)) =
        if m % a = r.val then A.coeff m else 0 := by
    intro r
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hle hmod
    · change PowerSeries.coeff (m - r.val) (substPow a (polyModSlice a r.val A : PowerSeries K)) = A.coeff m
      rw [coeff_substPow]
      have hdvd : a ∣ (m - r.val) := by
        have hdiv := Nat.div_add_mod m a
        refine ⟨m / a, ?_⟩
        omega
      simp only [hdvd, ↓reduceIte, Polynomial.coeff_coe, coeff_polyModSlice ha]
      have heq : a * ((m - r.val) / a) + r.val = m := by
        rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hle]
      rw [heq]
    · change PowerSeries.coeff (m - r.val) (substPow a (polyModSlice a r.val A : PowerSeries K)) = 0
      have hnot : ¬ (a ∣ (m - r.val)) := by
        intro hdvd
        rcases hdvd with ⟨k, hk⟩
        have hm : m = a * k + r.val := by omega
        have : m % a = r.val := by
          rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        exact hmod this
      rw [coeff_substPow]; simp only [hnot, ↓reduceIte]
    · exfalso
      have hdiv := Nat.div_add_mod m a
      have : r.val ≤ m := by omega
      exact hle this
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_eq_single ⟨m % a, Nat.mod_lt m (by omega)⟩]
  · simp
  · intro r _ hne
    rw [ite_eq_right_iff]
    intro heq
    exact absurd (Fin.ext heq.symm) hne
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- **Elementary Exponent-Slice Descent (Gem 1)**: If `f(Z^a)` is algebraic over `K[Z]` (`a ≥ 1`),
then `f(T)` is algebraic over `K[T]` (preserving degree, over ANY commutative ring `K`!). -/
theorem isAlgebraicPowerSeries_of_substPow {K : Type u} [CommRing K] {a : ℕ} (ha : 1 ≤ a)
    {f : PowerSeries K} (hf : IsAlgebraicPowerSeries (substPowHom K ha f)) :
    IsAlgebraicPowerSeries f := by
  classical
  rcases hf with ⟨Q, hQ_ne, hQ_eval⟩
  have hex_i : ∃ i : ℕ, Q.coeff i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hQ_ne (AddMonoidAlgebra.ext (Finsupp.ext fun i => by simpa using hall i))
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hex_m : ∃ m : ℕ, (Q.coeff i₀).coeff m ≠ 0 := by
    by_contra hall; push Not at hall
    exact hi₀ (AddMonoidAlgebra.ext (Finsupp.ext fun m => by simpa using hall m))
  obtain ⟨m₀, hm₀⟩ := hex_m
  let r₀ : Fin a := ⟨m₀ % a, Nat.mod_lt m₀ (by omega)⟩
  let Qslice : Fin a → Polynomial (Polynomial K) := fun r =>
    ∑ i ∈ Q.support, Polynomial.monomial i (polyModSlice a r.val (Q.coeff i))
  have hQslice_coeff : ∀ (r : Fin a) (i : ℕ),
      (Qslice r).coeff i = polyModSlice a r.val (Q.coeff i) := by
    intro r i
    simp only [Qslice, poly_finset_sum_coeff, Polynomial.coeff_monomial]
    by_cases hi : i ∈ Q.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [hne]
      · intro hnot; exact absurd hi hnot
    · rw [Finset.sum_eq_zero]
      · have hq0 : Q.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
        rw [hq0]; ext k; rw [coeff_polyModSlice ha]; simp
      · intro j hj; simp [show j ≠ i from fun h => hi (h ▸ hj)]
  have hQr₀_ne : Qslice r₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun P : Polynomial (Polynomial K) => (P.coeff i₀).coeff (m₀ / a)) h0
    rw [hQslice_coeff, coeff_polyModSlice ha, Polynomial.coeff_zero, Polynomial.coeff_zero] at h1
    have hdiv : a * (m₀ / a) + r₀.val = m₀ := Nat.div_add_mod m₀ a
    rw [hdiv] at h1
    exact hm₀ h1
  let S : Fin a → PowerSeries K := fun r =>
    Polynomial.aeval f ((Qslice r).map (Polynomial.coeToPowerSeries.ringHom (R := K)))
  have hsum_zero : ∑ r : Fin a, PowerSeries.X ^ r.val * substPowHom K ha (S r) = 0 := by
    have hS_eq : ∀ r : Fin a,
        substPowHom K ha (S r) =
          ∑ i ∈ Q.support,
            substPowHom K ha (polyModSlice a r.val (Q.coeff i) : PowerSeries K) *
              (substPowHom K ha f) ^ i := by
      intro r
      have haeval : S r = ∑ i ∈ Q.support, (polyModSlice a r.val (Q.coeff i) : PowerSeries K) * f ^ i := by
        dsimp only [S]
        rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_eq_sum]
        have hsupp : ((Qslice r).map (Polynomial.coeToPowerSeries.ringHom (R := K))).support ⊆ Q.support := by
          intro i hi
          rw [Polynomial.mem_support_iff, Polynomial.coeff_map, hQslice_coeff] at hi
          by_contra hnot
          have hq0 : Q.coeff i = 0 := Polynomial.notMem_support_iff.mp hnot
          apply hi
          have : polyModSlice a r.val (Q.coeff i) = 0 := by
            rw [hq0]; ext k; rw [coeff_polyModSlice ha]; simp
          rw [this, map_zero]
        rw [Polynomial.sum_def, Finset.sum_subset hsupp]
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp only [RingHom.id_apply, Polynomial.coeff_map, hQslice_coeff,
            Polynomial.coeToPowerSeries.ringHom_apply]
        · intro i _ hnot
          simp only [RingHom.id_apply, Polynomial.notMem_support_iff.mp hnot, zero_mul]
      rw [haeval, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]
    simp_rw [hS_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i ∈ Q.support,
        (∑ r : Fin a, PowerSeries.X ^ r.val *
          (substPowHom K ha (polyModSlice a r.val (Q.coeff i) : PowerSeries K) * (substPowHom K ha f) ^ i)) =
        (Q.coeff i : PowerSeries K) * (substPowHom K ha f) ^ i := by
      intro i _
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, ← poly_eq_sum_modSlices ha (Q.coeff i)]
    rw [Finset.sum_congr rfl hinner]
    rw [← hQ_eval, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    symm
    refine (Finset.sum_subset ?_ ?_).trans (Finset.sum_congr rfl fun i _ => by
      simp only [RingHom.id_apply, Polynomial.coeff_map, Polynomial.coeToPowerSeries.ringHom_apply])
    · intro i hi
      rw [Polynomial.mem_support_iff, Polynomial.coeff_map] at hi
      exact Polynomial.mem_support_iff.mpr fun h0 => hi (by rw [h0, map_zero])
    · intro i _ hnot
      simp only [RingHom.id_apply, Polynomial.notMem_support_iff.mp hnot, zero_mul]
  refine ⟨Qslice r₀, hQr₀_ne, ?_⟩
  change S r₀ = 0
  apply PowerSeries.ext; intro k
  rw [map_zero]
  have hcoeff := congrArg (PowerSeries.coeff (a * k + r₀.val)) hsum_zero
  rw [map_zero, map_sum] at hcoeff
  have hsingle : ∀ r : Fin a,
      PowerSeries.coeff (a * k + r₀.val) (PowerSeries.X ^ r.val * substPowHom K ha (S r)) =
        if r = r₀ then PowerSeries.coeff k (S r₀) else 0 := by
    intro r
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hr : r = r₀
    · subst hr
      have hle : r₀.val ≤ a * k + r₀.val := Nat.le_add_left _ _
      simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
      change PowerSeries.coeff (a * k) (substPow a (S r₀)) = _
      rw [coeff_substPow]
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left k (by omega : 0 < a)]
    · simp only [hr, ↓reduceIte]
      split_ifs with hle
      · change PowerSeries.coeff (a * k + r₀.val - r.val) (substPow a (S r)) = 0
        have hnot : ¬ (a ∣ (a * k + r₀.val - r.val)) := by
          intro hdvd
          rcases hdvd with ⟨q, hq⟩
          have h1 : a * k + r₀.val = a * q + r.val := by omega
          have hmod := congrArg (· % a) h1
          rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt r₀.isLt, Nat.mod_eq_of_lt r.isLt] at hmod
          exact hr (Fin.ext hmod.symm)
        rw [coeff_substPow]; simp only [hnot, ↓reduceIte]
      · rfl
  simp_rw [hsingle] at hcoeff
  simpa using hcoeff

/-- Bivariate substitution `H(x, y) ↦ H(x, y^a)` on `MvPowerSeries (Fin 2) K` (`a ≥ 1`). -/
def substYPow {K : Type u} [CommSemiring K] (a : ℕ) (H : MvPowerSeries (Fin 2) K) :
    MvPowerSeries (Fin 2) K :=
  fun e => if a ∣ e 1 then MvPowerSeries.coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1 / a)) H else 0

lemma coeff_substYPow {K : Type u} [CommSemiring K] (a : ℕ) (H : MvPowerSeries (Fin 2) K)
    (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (substYPow a H) =
      if a ∣ e 1 then MvPowerSeries.coeff (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1 / a)) H else 0 := rfl

/-- `substYPow a` is a ring homomorphism `K[[x, y]] →+* K[[x, y]]` (`a ≥ 1`). -/
def substYPowHom (K : Type u) [CommSemiring K] {a : ℕ} (ha : 1 ≤ a) :
    MvPowerSeries (Fin 2) K →+* MvPowerSeries (Fin 2) K where
  toFun := substYPow a
  map_one' := by
    apply MvPowerSeries.ext; intro e
    rw [coeff_substYPow, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    by_cases he : e = 0
    · subst he; simp
    · simp only [he, ↓reduceIte]
      by_cases hd : a ∣ e 1
      · have hne : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1 / a) ≠ 0 := by
          intro h0
          apply he; apply Finsupp.ext; intro k; fin_cases k
          · simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h0
          · have hdiv0 : e 1 / a = 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h0
            rcases hd with ⟨m, hm⟩
            rw [hm, Nat.mul_div_cancel_left m (by omega)] at hdiv0
            simp [hm, hdiv0]
        simp [hd, hne]
      · simp [hd]
  map_mul' F G := by
    classical
    apply MvPowerSeries.ext; intro e
    rw [coeff_substYPow, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    by_cases hd : a ∣ e 1
    · simp only [hd, ↓reduceIte]
      rcases hd with ⟨k, hk⟩
      have he1_div : e 1 / a = k := by rw [hk, Nat.mul_div_cancel_left k (by omega)]
      rw [he1_div]
      let e' : Fin 2 →₀ ℕ := Finsupp.single 0 (e 0) + Finsupp.single 1 k
      let S := (Finset.HasAntidiagonal.antidiagonal e).filter (fun pq => a ∣ pq.1 1 ∧ a ∣ pq.2 1)
      have hfilt : ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal e,
          MvPowerSeries.coeff pq.1 (substYPow a F) * MvPowerSeries.coeff pq.2 (substYPow a G) =
          ∑ pq ∈ S, MvPowerSeries.coeff pq.1 (substYPow a F) * MvPowerSeries.coeff pq.2 (substYPow a G) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun pq hpq hnot => ?_
        simp only [S, Finset.mem_filter, hpq, true_and, not_and_or] at hnot
        rcases hnot with h1 | h2
        · simp [coeff_substYPow, h1]
        · simp [coeff_substYPow, h2]
      rw [hfilt]
      let fwd : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
        fun pq => (Finsupp.single 0 (pq.1 0) + Finsupp.single 1 (a * pq.1 1),
                   Finsupp.single 0 (pq.2 0) + Finsupp.single 1 (a * pq.2 1))
      let bwd : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
        fun pq => (Finsupp.single 0 (pq.1 0) + Finsupp.single 1 (pq.1 1 / a),
                   Finsupp.single 0 (pq.2 0) + Finsupp.single 1 (pq.2 1 / a))
      refine Finset.sum_nbij' fwd bwd ?_ ?_ ?_ ?_ ?_
      · intro pq hpq
        simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hpq ⊢
        refine ⟨?_, by simp [fwd], by simp [fwd]⟩
        apply Finsupp.ext; intro i; fin_cases i
        · have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hpq; simp [fwd] at this ⊢; exact this
        · have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hpq; simp [fwd] at this ⊢; rw [hk, ← this]; ring
      · intro pq hpq
        simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hpq ⊢
        rcases hpq.2.1 with ⟨u, hu⟩; rcases hpq.2.2 with ⟨v, hv⟩
        apply Finsupp.ext; intro i; fin_cases i
        · have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hpq.1; simp [bwd] at this ⊢; exact this
        · have h1eq : pq.1 1 + pq.2 1 = e 1 := by
            simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) hpq.1
          change (bwd pq).1 1 + (bwd pq).2 1 = e' 1
          simp only [bwd, e', Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
          rw [hu, hv, Nat.mul_div_cancel_left u (by omega : 0 < a), Nat.mul_div_cancel_left v (by omega : 0 < a)]
          have hmul : a * (u + v) = a * k := by linarith
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) hmul
      · intro pq _
        apply Prod.ext
        · apply Finsupp.ext; intro i; fin_cases i
          · simp [fwd, bwd]
          · simp [fwd, bwd, Nat.mul_div_cancel_left (pq.1 1) (by omega : 0 < a)]
        · apply Finsupp.ext; intro i; fin_cases i
          · simp [fwd, bwd]
          · simp [fwd, bwd, Nat.mul_div_cancel_left (pq.2 1) (by omega : 0 < a)]
      · intro pq hpq
        simp only [S, Finset.mem_filter] at hpq
        apply Prod.ext <;> (apply Finsupp.ext; intro i; fin_cases i <;>
          simp [fwd, bwd, Nat.mul_div_cancel' hpq.2.1, Nat.mul_div_cancel' hpq.2.2])
      · intro pq _
        have h1 : Finsupp.single (0 : Fin 2) (pq.1 0) + Finsupp.single 1 (pq.1 1) = pq.1 :=
          (ExternalLit.AlgebraicDiagonals.fin2_finsupp_eq pq.1).symm
        have h2 : Finsupp.single (0 : Fin 2) (pq.2 0) + Finsupp.single 1 (pq.2 1) = pq.2 :=
          (ExternalLit.AlgebraicDiagonals.fin2_finsupp_eq pq.2).symm
        simp only [fwd, coeff_substYPow, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          zero_add, add_zero, dvd_mul_right, ↓reduceIte,
          Nat.mul_div_cancel_left (pq.1 1) (by omega : 0 < a),
          Nat.mul_div_cancel_left (pq.2 1) (by omega : 0 < a), h1, h2]
    · simp only [hd, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun pq hpq => ?_
      have hsum : pq.1 + pq.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
      have h1 : pq.1 1 + pq.2 1 = e 1 := by
        simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) hsum
      rw [coeff_substYPow, coeff_substYPow]
      by_cases h1d : a ∣ pq.1 1
      · have h2d : ¬ (a ∣ pq.2 1) := fun h2d => hd (h1 ▸ dvd_add h1d h2d)
        simp [h2d]
      · simp [h1d]
  map_zero' := by apply MvPowerSeries.ext; intro e; simp [coeff_substYPow]
  map_add' F G := by apply MvPowerSeries.ext; intro e; simp only [coeff_substYPow, map_add]; split_ifs <;> simp

lemma substYPowHom_injective {K : Type u} [CommSemiring K] {a : ℕ} (ha : 1 ≤ a) :
    Function.Injective (substYPowHom K ha) := by
  intro F G hFG
  apply MvPowerSeries.ext; intro e
  have := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (a * e 1))) hFG
  simp only [substYPowHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coeff_substYPow,
    Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    zero_add, add_zero, dvd_mul_right, ↓reduceIte,
    Nat.mul_div_cancel_left (e 1) (by omega : 0 < a)] at this
  rwa [← ExternalLit.AlgebraicDiagonals.fin2_finsupp_eq e] at this

/-- Polynomial substitution `(x, y) ↦ (x, y^a)` on `K[x, y]`. -/
def mvPolySubstYPow (K : Type u) [CommSemiring K] (a : ℕ) :
    MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, (MvPolynomial.X 1) ^ a]

lemma coeToMvPowerSeries_mvPolySubstYPow {K : Type u} [CommSemiring K] {a : ℕ} (ha : 1 ≤ a)
    (P : MvPolynomial (Fin 2) K) :
    (mvPolySubstYPow K a P : MvPowerSeries (Fin 2) K) =
      substYPowHom K ha (P : MvPowerSeries (Fin 2) K) := by
  have hcomp : (MvPolynomial.coeToMvPowerSeries.ringHom (R := K) (σ := Fin 2)).comp (mvPolySubstYPow K a) =
      (substYPowHom K ha).comp (MvPolynomial.coeToMvPowerSeries.ringHom (R := K) (σ := Fin 2)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      apply MvPowerSeries.ext; intro e
      simp only [RingHom.comp_apply, mvPolySubstYPow, MvPolynomial.eval₂Hom_C,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C,
        substYPowHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coeff_substYPow,
        MvPowerSeries.coeff_C]
      by_cases he : e = 0
      · subst he; simp
      · simp only [he, ↓reduceIte]
        by_cases hd : a ∣ e 1
        · have hne0 : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1 / a) ≠ 0 := by
            intro h0; apply he; apply Finsupp.ext; intro i; fin_cases i
            · simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h0
            · have hdiv0 : e 1 / a = 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h0
              rcases hd with ⟨m, hm⟩
              rw [hm, Nat.mul_div_cancel_left m (by omega)] at hdiv0
              simp [hm, hdiv0]
          simp [hd, hne0]
        · simp [hd]
    · intro i
      fin_cases i
      · apply MvPowerSeries.ext; intro e
        rw [RingHom.comp_apply, RingHom.comp_apply, mvPolySubstYPow, MvPolynomial.eval₂Hom_X',
          MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
        change MvPowerSeries.coeff e ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) :
            MvPowerSeries (Fin 2) K) =
          MvPowerSeries.coeff e (substYPow a ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) :
            MvPowerSeries (Fin 2) K))
        rw [MvPolynomial.coe_X, coeff_substYPow, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
        by_cases he : e = Finsupp.single 0 1
        · subst he; simp
        · simp only [he, ↓reduceIte]
          by_cases hd : a ∣ e 1
          · have hne : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1 / a) ≠
                Finsupp.single 0 1 := by
              intro h0; apply he; apply Finsupp.ext; intro k; fin_cases k
              · simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h0
              · have hdiv0 : e 1 / a = 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h0
                rcases hd with ⟨m, hm⟩
                rw [hm, Nat.mul_div_cancel_left m (by omega)] at hdiv0
                simp [hm, hdiv0]
            simp [hd, hne]
          · simp [hd]
      · apply MvPowerSeries.ext; intro e
        rw [RingHom.comp_apply, RingHom.comp_apply, mvPolySubstYPow, MvPolynomial.eval₂Hom_X',
          MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
        change MvPowerSeries.coeff e ((MvPolynomial.X (1 : Fin 2) ^ a : MvPolynomial (Fin 2) K) :
            MvPowerSeries (Fin 2) K) =
          MvPowerSeries.coeff e (substYPow a ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) :
            MvPowerSeries (Fin 2) K))
        have hcoe : ((MvPolynomial.X (1 : Fin 2) ^ a : MvPolynomial (Fin 2) K) :
            MvPowerSeries (Fin 2) K) = MvPowerSeries.X (1 : Fin 2) ^ a := by
          change MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.X (1 : Fin 2) ^ a) = _
          rw [map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
        rw [hcoe, MvPolynomial.coe_X, coeff_substYPow, mvPowerSeries_X_pow_eq_monomial,
          MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_X]
        by_cases he : e = Finsupp.single 1 a
        · subst he; simp [Nat.div_self (by omega : 0 < a)]
        · simp only [he, ↓reduceIte]
          by_cases hd : a ∣ e 1
          · have hne : Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1 / a) ≠
                Finsupp.single 1 1 := by
              intro h0; apply he; apply Finsupp.ext; intro k; fin_cases k
              · simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h0
              · have hdiv1 : e 1 / a = 1 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h0
                rcases hd with ⟨m, hm⟩
                rw [hm, Nat.mul_div_cancel_left m (by omega)] at hdiv1
                simp [hm, hdiv1]
            simp [hd, hne]
          · simp [hd]
  exact RingHom.congr_fun hcomp P

/-- Substituting `y ↦ y^a` (`a ≥ 1`) preserves bivariate power series algebraicity! -/
theorem isAlgebraicMvPowerSeries_substYPow {K : Type u} [CommRing K] {a : ℕ} (ha : 1 ≤ a)
    {H : MvPowerSeries (Fin 2) K} (hH : IsAlgebraicMvPowerSeries H) :
    IsAlgebraicMvPowerSeries (substYPowHom K ha H) := by
  rcases hH with ⟨P, hP_ne, hP_eval⟩
  refine ⟨P.map (mvPolySubstYPow K a), ?_, ?_⟩
  · intro h0
    apply hP_ne
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
    change P.coeff i = (0 : Polynomial (MvPolynomial (Fin 2) K)).coeff i
    rw [Polynomial.coeff_zero]
    have hi := congrArg (fun Q => Q.coeff i) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hi
    have hinj : Function.Injective (mvPolySubstYPow K a) := by
      intro f g hfg
      apply ExternalLit.AlgebraicDiagonals.coeToMvPowerSeries_injective
      apply substYPowHom_injective ha
      change substYPowHom K ha (f : MvPowerSeries (Fin 2) K) =
        substYPowHom K ha (g : MvPowerSeries (Fin 2) K)
      rw [← coeToMvPowerSeries_mvPolySubstYPow ha, ← coeToMvPowerSeries_mvPolySubstYPow ha, hfg]
    exact hinj (by rw [hi, map_zero])
  · rw [Polynomial.map_map, Polynomial.aeval_def, Algebra.algebraMap_self]
    have hcomp : (MvPolynomial.coeToMvPowerSeries.ringHom (R := K) (σ := Fin 2)).comp (mvPolySubstYPow K a) =
        (substYPowHom K ha).comp (MvPolynomial.coeToMvPowerSeries.ringHom (R := K) (σ := Fin 2)) :=
      RingHom.ext (coeToMvPowerSeries_mvPolySubstYPow ha)
    rw [hcomp, ← Polynomial.map_map, Polynomial.eval₂_map, RingHom.id_comp]
    have hhom := Polynomial.hom_eval₂
      (P.map (MvPolynomial.coeToMvPowerSeries.ringHom (R := K) (σ := Fin 2)))
      (RingHom.id (MvPowerSeries (Fin 2) K)) (substYPowHom K ha) H
    rw [RingHom.comp_id] at hhom
    rw [← hhom]
    have hev : Polynomial.eval₂ (RingHom.id (MvPowerSeries (Fin 2) K)) H
        (P.map (MvPolynomial.coeToMvPowerSeries.ringHom (R := K) (σ := Fin 2))) = 0 := by
      simpa only [Polynomial.aeval_def, Algebra.algebraMap_self] using hP_eval
    rw [hev, map_zero]

/-- Multiplying an algebraic bivariate power series by any nonzero polynomial `M ∈ K[x, y]`
preserves algebraicity over `K[x, y]`. -/
theorem isAlgebraicMvPowerSeries_mul_poly {K : Type u} [CommRing K]
    (M : MvPolynomial (Fin 2) K) {S : MvPowerSeries (Fin 2) K}
    (hS : IsAlgebraicMvPowerSeries S) :
    IsAlgebraicMvPowerSeries ((M : MvPowerSeries (Fin 2) K) * S) := by
  classical
  rcases hS with ⟨P, hP_ne, hP_eval⟩
  let d : ℕ := P.natDegree
  let P' : Polynomial (MvPolynomial (Fin 2) K) :=
    ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (P.coeff i * M ^ (d - i))
  have hP'_coeff : ∀ i : ℕ, P'.coeff i = if i ≤ d then P.coeff i * M ^ (d - i) else 0 := by
    intro i
    simp only [P', poly_finset_sum_coeff, Polynomial.coeff_monomial]
    by_cases hi : i ≤ d
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro j hj
      have hjlt := Finset.mem_range.mp hj
      simp [show j ≠ i by omega]
  refine ⟨P', ?_, ?_⟩
  · intro h0
    have hd := congrArg (fun Q => Q.coeff d) h0
    simp only [hP'_coeff d, le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_zero] at hd
    exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne hd
  · rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_eq_sum]
    have hsupp : (P'.map (MvPolynomial.coeToMvPowerSeries.ringHom (R := K) (σ := Fin 2))).support ⊆
        Finset.range (d + 1) := by
      intro i hi
      rw [Polynomial.mem_support_iff, Polynomial.coeff_map, hP'_coeff] at hi
      by_contra hnot
      have hgt : ¬ i ≤ d := by
        rw [Finset.mem_range] at hnot; omega
      simp only [hgt, ↓reduceIte, map_zero] at hi
      exact hi rfl
    rw [Polynomial.sum_def, Finset.sum_subset hsupp]
    · have hterm : ∀ i ∈ Finset.range (d + 1),
          RingHom.id _ ((P'.map (MvPolynomial.coeToMvPowerSeries.ringHom (R := K) (σ := Fin 2))).coeff i) *
            ((M : MvPowerSeries (Fin 2) K) * S) ^ i =
          (M : MvPowerSeries (Fin 2) K) ^ d *
            ((P.coeff i : MvPowerSeries (Fin 2) K) * S ^ i) := by
        intro i hi
        have hle : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [RingHom.id_apply, Polynomial.coeff_map, hP'_coeff, hle, ↓reduceIte,
          MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_mul, map_pow, mul_pow]
        have hpow : (M : MvPowerSeries (Fin 2) K) ^ (d - i) * (M : MvPowerSeries (Fin 2) K) ^ i =
            (M : MvPowerSeries (Fin 2) K) ^ d := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        calc (P.coeff i : MvPowerSeries (Fin 2) K) * (M : MvPowerSeries (Fin 2) K) ^ (d - i) *
              ((M : MvPowerSeries (Fin 2) K) ^ i * S ^ i)
            = ((M : MvPowerSeries (Fin 2) K) ^ (d - i) * (M : MvPowerSeries (Fin 2) K) ^ i) *
              ((P.coeff i : MvPowerSeries (Fin 2) K) * S ^ i) := by ring
          _ = (M : MvPowerSeries (Fin 2) K) ^ d *
              ((P.coeff i : MvPowerSeries (Fin 2) K) * S ^ i) := by rw [hpow]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have heval : ∑ i ∈ Finset.range (d + 1), (P.coeff i : MvPowerSeries (Fin 2) K) * S ^ i = 0 := by
        rw [← hP_eval, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
        symm
        refine (Finset.sum_subset ?_ ?_).trans (Finset.sum_congr rfl fun i _ => by
          simp only [RingHom.id_apply, Polynomial.coeff_map, MvPolynomial.coeToMvPowerSeries.ringHom_apply])
        · intro i hi
          rw [Polynomial.mem_support_iff, Polynomial.coeff_map] at hi
          have hmem : i ∈ P.support := Polynomial.mem_support_iff.mpr fun h0 => hi (by rw [h0, map_zero])
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hmem))
        · intro i _ hnot
          simp only [RingHom.id_apply, Polynomial.notMem_support_iff.mp hnot, zero_mul]
      rw [heval, mul_zero]
    · intro i _ hnot
      simp only [RingHom.id_apply, Polynomial.notMem_support_iff.mp hnot, zero_mul]

/-- Dividing by `X^s` preserves univariate power series algebraicity over any domain `K`. -/
theorem isAlgebraicPowerSeries_of_X_pow_mul {K : Type u} [CommRing K] [IsDomain K]
    (s : ℕ) {f : PowerSeries K} (hf : IsAlgebraicPowerSeries (PowerSeries.X ^ s * f)) :
    IsAlgebraicPowerSeries f := by
  classical
  rcases hf with ⟨Q, hQ_ne, hQ_eval⟩
  let Q' : Polynomial (Polynomial K) :=
    ∑ i ∈ Q.support, Polynomial.monomial i (Q.coeff i * Polynomial.X ^ (s * i))
  have hQ'_coeff : ∀ i : ℕ, Q'.coeff i = Q.coeff i * Polynomial.X ^ (s * i) := by
    intro i
    simp only [Q', poly_finset_sum_coeff, Polynomial.coeff_monomial]
    by_cases hi : i ∈ Q.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [hne]
      · intro hnot; exact absurd hi hnot
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hi, zero_mul]
      · intro j hj; simp [show j ≠ i from fun h => hi (h ▸ hj)]
  refine ⟨Q', ?_, ?_⟩
  · intro h0
    apply hQ_ne
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
    change Q.coeff i = (0 : Polynomial (Polynomial K)).coeff i
    have hi := congrArg (fun R => R.coeff i) h0
    rw [hQ'_coeff, Polynomial.coeff_zero] at hi
    rw [Polynomial.coeff_zero]
    exact (mul_eq_zero.mp hi).resolve_right (pow_ne_zero _ Polynomial.X_ne_zero)
  · rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    have hsupp : (Q'.map (Polynomial.coeToPowerSeries.ringHom (R := K))).support ⊆ Q.support := by
      intro i hi
      rw [Polynomial.mem_support_iff, Polynomial.coeff_map, hQ'_coeff] at hi
      exact Polynomial.mem_support_iff.mpr fun h0 => hi (by rw [h0, zero_mul, map_zero])
    rw [Finset.sum_subset hsupp]
    · have hterm : ∀ i ∈ Q.support,
          RingHom.id _ ((Q'.map (Polynomial.coeToPowerSeries.ringHom (R := K))).coeff i) * f ^ i =
          (Q.coeff i : PowerSeries K) * (PowerSeries.X ^ s * f) ^ i := by
        intro i _
        rw [RingHom.id_apply, Polynomial.coeff_map, hQ'_coeff]
        simp only [Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_pow, Polynomial.coe_X,
          mul_pow, pow_mul]
        ring
      rw [Finset.sum_congr rfl hterm, ← hQ_eval, Polynomial.aeval_def, Algebra.algebraMap_self,
        Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      symm
      refine (Finset.sum_subset ?_ ?_).trans (Finset.sum_congr rfl fun i _ => by
        simp only [RingHom.id_apply, Polynomial.coeff_map, Polynomial.coeToPowerSeries.ringHom_apply])
      · intro i hi
        rw [Polynomial.mem_support_iff, Polynomial.coeff_map] at hi
        exact Polynomial.mem_support_iff.mpr fun h0 => hi (by rw [h0, map_zero])
      · intro i _ hnot
        simp only [RingHom.id_apply, Polynomial.notMem_support_iff.mp hnot, zero_mul]
    · intro i _ hnot
      simp only [RingHom.id_apply, Polynomial.notMem_support_iff.mp hnot, zero_mul]

/-- Exact diagonal identity for the positive-branch coefficient series `α_n`:
`Diag(y^n · H(x, y^a))(Z) = Z^n · α_n(Z^a)`. -/
theorem diag_mul_substYPow_alpha {K : Type u} [CommSemiring K] {a : ℕ} (ha : 1 ≤ a)
    (H : MvPowerSeries (Fin 2) K) (n : ℕ) :
    mvPowerSeriesDiag (((MvPolynomial.X (1 : Fin 2) ^ n : MvPolynomial (Fin 2) K) :
        MvPowerSeries (Fin 2) K) * substYPowHom K ha H) =
      PowerSeries.X ^ n * substPowHom K ha (weightedAlphaSeries H a n) := by
  apply PowerSeries.ext; intro m
  rw [mvPowerSeriesDiag, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  have hcoe : ((MvPolynomial.X (1 : Fin 2) ^ n : MvPolynomial (Fin 2) K) : MvPowerSeries (Fin 2) K) =
      MvPowerSeries.monomial (Finsupp.single (1 : Fin 2) n) 1 := by
    change MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.X (1 : Fin 2) ^ n) = _
    rw [map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X,
      mvPowerSeries_X_pow_eq_monomial]
  rw [hcoe, MvPowerSeries.coeff_monomial_mul]
  have hle_iff : Finsupp.single (1 : Fin 2) n ≤ Finsupp.single 0 m + Finsupp.single 1 m ↔ n ≤ m := by
    constructor
    · intro h; simpa using h 1
    · intro h k; fin_cases k <;> simp [h]
  by_cases hnm : n ≤ m
  · simp only [hle_iff.mpr hnm, hnm, ↓reduceIte, one_mul]
    have hsub : (Finsupp.single (0 : Fin 2) m + Finsupp.single 1 m) - Finsupp.single 1 n =
        Finsupp.single 0 m + Finsupp.single 1 (m - n) := by
      apply Finsupp.ext; intro k; fin_cases k <;> simp
    rw [hsub]
    change MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 (m - n)) (substYPow a H) =
      PowerSeries.coeff (m - n) (substPow a (weightedAlphaSeries H a n))
    rw [coeff_substYPow, coeff_substPow]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      zero_add, add_zero, weightedAlphaSeries, PowerSeries.coeff_mk]
    split_ifs with hd
    · congr 1
      have hm : n + a * ((m - n) / a) = m := by rw [Nat.mul_div_cancel' hd, Nat.add_sub_of_le hnm]
      rw [hm]
    · rfl
  · have hnot : ¬ (Finsupp.single (1 : Fin 2) n ≤ Finsupp.single 0 m + Finsupp.single 1 m) :=
      fun h => hnm (hle_iff.mp h)
    simp only [hnot, hnm, ↓reduceIte]

/-- Exact diagonal identity for the negative-branch coefficient series `β_{m, r}` (`m ≥ 0, r < a`):
`Diag(x^{a(m+1) - r} · H(x, y^a))(Z) = Z^{a(m+1)} · β_{m, r}(Z^a)`. -/
theorem diag_mul_substYPow_beta {K : Type u} [CommSemiring K] {a : ℕ} (ha : 1 ≤ a)
    (H : MvPowerSeries (Fin 2) K) (m : ℕ) (r : Fin a) :
    mvPowerSeriesDiag (((MvPolynomial.X (0 : Fin 2) ^ (a * (m + 1) - r.val) :
        MvPolynomial (Fin 2) K) : MvPowerSeries (Fin 2) K) * substYPowHom K ha H) =
      PowerSeries.X ^ (a * (m + 1)) * substPowHom K ha (weightedBetaSeries H m r) := by
  apply PowerSeries.ext; intro ℓ
  rw [mvPowerSeriesDiag, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  have hcoe : ((MvPolynomial.X (0 : Fin 2) ^ (a * (m + 1) - r.val) : MvPolynomial (Fin 2) K) :
      MvPowerSeries (Fin 2) K) =
      MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) (a * (m + 1) - r.val)) 1 := by
    change MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.X (0 : Fin 2) ^ (a * (m + 1) - r.val)) = _
    rw [map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X,
      mvPowerSeries_X_pow_eq_monomial]
  rw [hcoe, MvPowerSeries.coeff_monomial_mul]
  have hle_iff : Finsupp.single (0 : Fin 2) (a * (m + 1) - r.val) ≤
      Finsupp.single 0 ℓ + Finsupp.single 1 ℓ ↔ a * (m + 1) - r.val ≤ ℓ := by
    constructor
    · intro h; simpa using h 0
    · intro h k; fin_cases k <;> simp [h]
  have hr_le : r.val < a * (m + 1) := by
    have := r.isLt
    nlinarith
  by_cases hbig : a * (m + 1) ≤ ℓ
  · have hle1 : a * (m + 1) - r.val ≤ ℓ := by omega
    simp only [hle_iff.mpr hle1, hbig, ↓reduceIte, one_mul]
    have hsub : (Finsupp.single (0 : Fin 2) ℓ + Finsupp.single 1 ℓ) -
        Finsupp.single 0 (a * (m + 1) - r.val) =
        Finsupp.single 0 (ℓ - (a * (m + 1) - r.val)) + Finsupp.single 1 ℓ := by
      apply Finsupp.ext; intro k; fin_cases k <;> simp
    rw [hsub]
    change MvPowerSeries.coeff (Finsupp.single 0 (ℓ - (a * (m + 1) - r.val)) + Finsupp.single 1 ℓ)
        (substYPow a H) =
      PowerSeries.coeff (ℓ - a * (m + 1)) (substPow a (weightedBetaSeries H m r))
    rw [coeff_substYPow, coeff_substPow]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      zero_add, add_zero, weightedBetaSeries, PowerSeries.coeff_mk]
    have hdvd_iff : a ∣ ℓ ↔ a ∣ (ℓ - a * (m + 1)) := by
      constructor
      · intro hd; exact Nat.dvd_sub hd (dvd_mul_right a (m + 1))
      · intro hd
        have : ℓ = (ℓ - a * (m + 1)) + a * (m + 1) := (Nat.sub_add_cancel hbig).symm
        rw [this]
        exact dvd_add hd (dvd_mul_right a (m + 1))
    by_cases hd1 : a ∣ ℓ
    · have hd2 : a ∣ (ℓ - a * (m + 1)) := hdvd_iff.mp hd1
      simp only [hd1, hd2, ↓reduceIte]
      congr 1
      rcases hd2 with ⟨k, hk⟩
      have hℓ : ℓ = a * (m + 1 + k) := by
        have : ℓ = (ℓ - a * (m + 1)) + a * (m + 1) := (Nat.sub_add_cancel hbig).symm
        rw [this, hk]; ring
      have hdiv1 : (ℓ - a * (m + 1)) / a = k := by rw [hk, Nat.mul_div_cancel_left k (by omega)]
      have hdiv2 : ℓ / a = m + 1 + k := by rw [hℓ, Nat.mul_div_cancel_left _ (by omega)]
      rw [hdiv1, hdiv2]
      have h0 : ℓ - (a * (m + 1) - r.val) = r.val + a * k := by
        have hℓ2 : ℓ = a * (m + 1) + a * k := by rw [hℓ]; ring
        omega
      rw [h0]
    · have hd2 : ¬ (a ∣ (ℓ - a * (m + 1))) := fun h => hd1 (hdvd_iff.mpr h)
      simp only [hd1, hd2, ↓reduceIte]
  · simp only [hbig, ↓reduceIte]
    split_ifs with h1
    · rw [one_mul]
      have hle1 := hle_iff.mp h1
      have hsub : (Finsupp.single (0 : Fin 2) ℓ + Finsupp.single 1 ℓ) -
          Finsupp.single 0 (a * (m + 1) - r.val) =
          Finsupp.single 0 (ℓ - (a * (m + 1) - r.val)) + Finsupp.single 1 ℓ := by
        apply Finsupp.ext; intro k; fin_cases k <;> simp
      rw [hsub]
      change MvPowerSeries.coeff (Finsupp.single 0 (ℓ - (a * (m + 1) - r.val)) + Finsupp.single 1 ℓ)
          (substYPow a H) = 0
      rw [coeff_substYPow]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
      have hnot : ¬ (a ∣ ℓ) := by
        intro hd
        rcases hd with ⟨k, hℓ⟩
        have hrlt := r.isLt
        have hk_lt : k < m + 1 := by
          by_contra hge
          have : m + 1 ≤ k := not_lt.mp hge
          exact hbig (hℓ ▸ Nat.mul_le_mul_left a this)
        have hmul_le : a * k ≤ a * m := Nat.mul_le_mul_left a (Nat.lt_succ_iff.mp hk_lt)
        have : a * (m + 1) = a * m + a := by ring
        omega
      simp only [hnot, ↓reduceIte]
    · rfl

/-- **Uniform Char-`p` Algebraicity of ALL Positive-Branch Coefficients `α_n` (Gem 1)**:
For ANY char-`p` field `K` (including `p = 2`!), ANY `a ≥ 1` (`a = 1` or `a = 2`), ANY algebraic
bivariate power series `H ∈ K[[X₁, Y]]`, and ANY `n : ℕ`, the canonical weighted expansion
coefficient series `weightedAlphaSeries H a n ∈ K[[T]]` is **algebraic over `K[T]`**!
Uses ONLY `G_n(x, y) = y^n H(x, y^a)` + `ExternalLit.AlgebraicDiagonals.diag_isAlgebraic_of_charP`
+ `isAlgebraicPowerSeries_of_substPow` — **NO `A''`, NO `ϖ`, NO `p = 2` split!** -/
theorem weightedAlphaSeries_isAlgebraic {p : ℕ} [Fact p.Prime]
    {K : Type u} [Field K] [CharP K p] {a : ℕ} (ha : 1 ≤ a)
    {H : MvPowerSeries (Fin 2) K} (hH : IsAlgebraicMvPowerSeries H) (n : ℕ) :
    IsAlgebraicPowerSeries (weightedAlphaSeries H a n) := by
  have h1 : IsAlgebraicMvPowerSeries (substYPowHom K ha H) :=
    isAlgebraicMvPowerSeries_substYPow ha hH
  have h2 : IsAlgebraicMvPowerSeries
      (((MvPolynomial.X (1 : Fin 2) ^ n : MvPolynomial (Fin 2) K) : MvPowerSeries (Fin 2) K) *
        substYPowHom K ha H) :=
    isAlgebraicMvPowerSeries_mul_poly _ h1
  have h3 : IsAlgebraicPowerSeries
      (mvPowerSeriesDiag (((MvPolynomial.X (1 : Fin 2) ^ n : MvPolynomial (Fin 2) K) :
        MvPowerSeries (Fin 2) K) * substYPowHom K ha H)) :=
    ExternalLit.AlgebraicDiagonals.diag_isAlgebraic_of_charP (p := p) _ h2
  rw [diag_mul_substYPow_alpha ha H n] at h3
  exact isAlgebraicPowerSeries_of_substPow ha (isAlgebraicPowerSeries_of_X_pow_mul n h3)

/-- **Uniform Char-`p` Algebraicity of ALL Negative-Branch Coefficients `β_{m, r}` (Gem 1)**:
For ANY char-`p` field `K` (including `p = 2`!), ANY `a ≥ 1`, ANY algebraic `H ∈ K[[X₁, Y]]`,
ANY `m : ℕ`, and ANY `r : Fin a`, the canonical negative-branch coefficient series
`weightedBetaSeries H m r ∈ K[[T]]` is **algebraic over `K[T]`**! -/
theorem weightedBetaSeries_isAlgebraic {p : ℕ} [Fact p.Prime]
    {K : Type u} [Field K] [CharP K p] {a : ℕ} (ha : 1 ≤ a)
    {H : MvPowerSeries (Fin 2) K} (hH : IsAlgebraicMvPowerSeries H) (m : ℕ) (r : Fin a) :
    IsAlgebraicPowerSeries (weightedBetaSeries H m r) := by
  have h1 : IsAlgebraicMvPowerSeries (substYPowHom K ha H) :=
    isAlgebraicMvPowerSeries_substYPow ha hH
  have h2 : IsAlgebraicMvPowerSeries
      (((MvPolynomial.X (0 : Fin 2) ^ (a * (m + 1) - r.val) : MvPolynomial (Fin 2) K) :
        MvPowerSeries (Fin 2) K) * substYPowHom K ha H) :=
    isAlgebraicMvPowerSeries_mul_poly _ h1
  have h3 : IsAlgebraicPowerSeries
      (mvPowerSeriesDiag (((MvPolynomial.X (0 : Fin 2) ^ (a * (m + 1) - r.val) :
        MvPolynomial (Fin 2) K) : MvPowerSeries (Fin 2) K) * substYPowHom K ha H)) :=
    ExternalLit.AlgebraicDiagonals.diag_isAlgebraic_of_charP (p := p) _ h2
  rw [diag_mul_substYPow_beta ha H m r] at h3
  exact isAlgebraicPowerSeries_of_substPow ha
    (isAlgebraicPowerSeries_of_X_pow_mul (a * (m + 1)) h3)

/-! ### Part 1E: Rank-1 Convergence on `{0 < v(X₁) < v(τ) / a}` -/

/-- Laurent coefficient sequence extracted from a weighted expansion `(α_n, β_{m, r})` on
`X₁^a Y = τ` by substituting `Y = τ / X₁^a`:
- for `n ≥ 0`: `a_n = α_n`,
- for `n < 0`: write `-n = a * (m + 1) - r` (`m = (-n - 1) / a`, `r = a - 1 - ((-n - 1) % a) < a`),
  so `X₁^r Y^{m+1} = τ^{m+1} X₁^n` and `a_n = β_{m, r} * τ^{m+1}`. -/
def weightedExpansionLaurent {L : Type u} [CommRing L] {a : ℕ} (ha : 1 ≤ a) (τ : L)
    (α : ℕ → L) (β : ℕ → Fin a → L) (n : ℤ) : L :=
  if 0 ≤ n then α n.toNat
  else
    let k : ℕ := (-n).toNat - 1
    let m : ℕ := k / a
    let r : Fin a := ⟨a - 1 - k % a, by have := Nat.mod_lt k (by omega : 0 < a); omega⟩
    β m r * τ ^ (m + 1)

/-- **Rank-1 Annular Convergence on `{0 < v(X₁) < v(τ) / a}` (Gem 1, arbitrary `a ≥ 1`)**:
Whenever the weighted expansion coefficients `(α_n, β_{m, r})` are uniformly bounded
(`v(α_n) ≤ 1`, `v(β_{m, r}) ≤ 1`, or more generally `-log(v) ≥ C`), the Laurent series
`weightedExpansionLaurent ha τ α β` converges on `{0 < v(X₁) < v(τ) / a}`: for EVERY
`γ ∈ (0, (-log(v τ)) / a)` and EVERY `B : ℝ`,
`{ n : ℤ | a_n ≠ 0 ∧ -log(v(a_n)) + n * γ ≤ B }.Finite`! -/
theorem weightedNode_laurent_rankOne_converges {L : Type u} [Field L]
    (v : Valuation L ℝ≥0) {τ : L} (hτ_pos : 0 < v τ) (hτ_lt : v τ < 1)
    {a : ℕ} (ha : 1 ≤ a) (C : ℝ) (α : ℕ → L) (β : ℕ → Fin a → L)
    (hα_bdd : ∀ n : ℕ, α n ≠ 0 → C ≤ -Real.log (v (α n) : ℝ))
    (hβ_bdd : ∀ (m : ℕ) (r : Fin a), β m r ≠ 0 → C ≤ -Real.log (v (β m r) : ℝ))
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < (-Real.log (v τ : ℝ)) / (a : ℝ)) (B : ℝ) :
    { n : ℤ | weightedExpansionLaurent ha τ α β n ≠ 0 ∧
      -Real.log (v (weightedExpansionLaurent ha τ α β n) : ℝ) + (n : ℝ) * γ ≤ B }.Finite := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLτ_pos : 0 < -Real.log (v τ : ℝ) :=
    neg_pos.mpr (Real.log_neg (NNReal.coe_pos.mpr hτ_pos) (NNReal.coe_lt_one.mpr hτ_lt))
  set R_ann : ℝ := (-Real.log (v τ : ℝ)) / (a : ℝ)
  have hdiff_pos : 0 < R_ann - γ := sub_pos.mpr hγ_lt
  let M₁ : ℕ := Nat.ceil ((B - C) / γ) + 1
  let M₂ : ℕ := Nat.ceil ((B - C) / (R_ann - γ)) + 1
  refine (Set.finite_Icc (-(M₂ : ℤ)) (M₁ : ℤ)).subset fun n ⟨han, hle⟩ => ?_
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hn_neg : n < 0 := by omega
    have hnot_nonneg : ¬ (0 ≤ n) := not_le.mpr hn_neg
    dsimp only [weightedExpansionLaurent] at han hle
    simp only [hnot_nonneg, ↓reduceIte] at han hle
    set k : ℕ := (-n).toNat - 1
    set m : ℕ := k / a
    set r : Fin a := ⟨a - 1 - k % a, by have := Nat.mod_lt k (by omega : 0 < a); omega⟩
    have hβ_ne : β m r ≠ 0 := left_ne_zero_of_mul han
    have hτ_ne : τ ≠ 0 := fun h0 => by rw [h0, map_zero] at hτ_pos; exact lt_irrefl 0 hτ_pos
    have hvβ_pos : (0 : ℝ) < (v (β m r) : ℝ) :=
      NNReal.coe_pos.mpr (zero_lt_iff.mpr ((v.ne_zero_iff).mpr hβ_ne))
    have hvτ_pos : (0 : ℝ) < (v τ : ℝ) := NNReal.coe_pos.mpr hτ_pos
    have hlog_mul : -Real.log (v (β m r * τ ^ (m + 1)) : ℝ) =
        -Real.log (v (β m r) : ℝ) + ((m + 1 : ℕ) : ℝ) * (-Real.log (v τ : ℝ)) := by
      rw [map_mul, map_pow, NNReal.coe_mul, NNReal.coe_pow,
        Real.log_mul hvβ_pos.ne' (pow_ne_zero _ hvτ_pos.ne'), Real.log_pow]
      ring
    -- Show `(-n : ℝ) ≤ (m + 1) * a`, hence `((-n : ℝ) / a) ≤ m + 1`!
    have hk_eq : (-n).toNat = k + 1 := by
      have : 1 ≤ (-n).toNat := by omega
      omega
    have hm_bound_nat : (-n).toNat ≤ (m + 1) * a := by
      have hdiv := Nat.div_add_mod k a
      have hmod := Nat.mod_lt k (by omega : 0 < a)
      dsimp only [m]
      nlinarith
    have hm_bound : ((-n : ℤ) : ℝ) / (a : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ ha_pos]
      have hcast : ((-n : ℤ) : ℝ) = ((-n).toNat : ℝ) := by
        have hpos : 0 ≤ -n := by omega
        exact_mod_cast (Int.toNat_of_nonneg hpos).symm
      rw [hcast]
      exact_mod_cast hm_bound_nat
    have htail : C + ((-n : ℤ) : ℝ) * R_ann ≤ -Real.log (v (β m r * τ ^ (m + 1)) : ℝ) := by
      rw [hlog_mul]
      have h1 := hβ_bdd m r hβ_ne
      have h2 : ((-n : ℤ) : ℝ) * R_ann ≤ ((m + 1 : ℕ) : ℝ) * (-Real.log (v τ : ℝ)) := by
        dsimp only [R_ann]
        have heq : ((-n : ℤ) : ℝ) * (-Real.log (v τ : ℝ) / (a : ℝ)) =
            ((-n : ℤ) : ℝ) / (a : ℝ) * (-Real.log (v τ : ℝ)) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hm_bound hLτ_pos.le
      linarith
    have hbound : ((-n : ℤ) : ℝ) * (R_ann - γ) ≤ B - C := by
      push_cast at htail ⊢
      linarith
    have hdiv : ((-n : ℤ) : ℝ) ≤ (B - C) / (R_ann - γ) :=
      (le_div_iff₀ hdiff_pos).mpr hbound
    have hceil : (B - C) / (R_ann - γ) < (M₂ : ℝ) := by
      have h1 : (B - C) / (R_ann - γ) ≤ (Nat.ceil ((B - C) / (R_ann - γ)) : ℝ) := Nat.le_ceil _
      have h2 : (M₂ : ℝ) = (Nat.ceil ((B - C) / (R_ann - γ)) : ℝ) + 1 := by
        dsimp only [M₂]; push_cast; rfl
      linarith
    have hn_gt : (M₂ : ℝ) < ((-n : ℤ) : ℝ) := by
      have : (M₂ : ℤ) < -n := by omega
      exact_mod_cast this
    linarith
  · by_contra hgt
    push Not at hgt
    have hn_nonneg : 0 ≤ n := by omega
    dsimp only [weightedExpansionLaurent] at han hle
    simp only [hn_nonneg, ↓reduceIte] at han hle
    have htail := hα_bdd n.toNat han
    have hbound : (n : ℝ) * γ ≤ B - C := by linarith
    have hdiv : (n : ℝ) ≤ (B - C) / γ := (le_div_iff₀ hγ_pos).mpr hbound
    have hceil : (B - C) / γ < (M₁ : ℝ) := by
      have h1 : (B - C) / γ ≤ (Nat.ceil ((B - C) / γ) : ℝ) := Nat.le_ceil _
      have h2 : (M₁ : ℝ) = (Nat.ceil ((B - C) / γ) : ℝ) + 1 := by
        dsimp only [M₁]; push_cast; rfl
      linarith
    have hn_gt : (M₁ : ℝ) < (n : ℝ) := by exact_mod_cast hgt
    linarith

/-- Dividing a convergent weighted Laurent expansion by `τ ≠ 0` (`b_k = τ⁻¹ b̃_k`, `a = 2`,
`m₀ = 1`) preserves convergence on the entire half-annulus `{0 < v(X₁) < v(τ) / 2}`! -/
theorem weightedNode_laurent_div_tau_converges {L : Type u} [Field L]
    (v : Valuation L ℝ≥0) {τ : L} (hτ_pos : 0 < v τ) (hτ_lt : v τ < 1)
    {a : ℕ} (ha : 1 ≤ a) (C : ℝ) (α : ℕ → L) (β : ℕ → Fin a → L)
    (hα_bdd : ∀ n : ℕ, α n ≠ 0 → C ≤ -Real.log (v (α n) : ℝ))
    (hβ_bdd : ∀ (m : ℕ) (r : Fin a), β m r ≠ 0 → C ≤ -Real.log (v (β m r) : ℝ))
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < (-Real.log (v τ : ℝ)) / (a : ℝ)) (B : ℝ) :
    { n : ℤ | τ⁻¹ * weightedExpansionLaurent ha τ α β n ≠ 0 ∧
      -Real.log (v (τ⁻¹ * weightedExpansionLaurent ha τ α β n) : ℝ) + (n : ℝ) * γ ≤ B }.Finite := by
  have hτ_ne : τ ≠ 0 := fun h0 => by rw [h0, map_zero] at hτ_pos; exact lt_irrefl 0 hτ_pos
  have hvτ_pos : (0 : ℝ) < (v τ : ℝ) := NNReal.coe_pos.mpr hτ_pos
  refine (weightedNode_laurent_rankOne_converges v hτ_pos hτ_lt ha C α β hα_bdd hβ_bdd
    hγ_pos hγ_lt (B + (-Real.log (v τ : ℝ)))).subset fun n ⟨hne, hle⟩ => ?_
  have han : weightedExpansionLaurent ha τ α β n ≠ 0 := right_ne_zero_of_mul hne
  refine ⟨han, ?_⟩
  have hvan_pos : (0 : ℝ) < (v (weightedExpansionLaurent ha τ α β n) : ℝ) :=
    NNReal.coe_pos.mpr (zero_lt_iff.mpr ((v.ne_zero_iff).mpr han))
  rw [map_mul, map_inv₀, NNReal.coe_mul, NNReal.coe_inv,
    Real.log_mul (inv_ne_zero hvτ_pos.ne') hvan_pos.ne', Real.log_inv] at hle
  linarith

end Gem1WeightedNode

/-! ## Gem 2: Direct Krasner + Pure-Inseparability Proof of `L₀ ∩ ℘(K'') = ℘(L₀)` -/

section Gem2DirectKrasner

/-- The perfect hull `L₀^{1/p^∞} = {x ∈ K'' | ∃ e, x^(p^e) ∈ L₀}` as a subfield of a char-`p`
field `K''`. -/
def perfHullSubfield (p : ℕ) [Fact p.Prime] {K'' : Type u} [Field K''] [CharP K'' p]
    (L₀ : Subfield K'') : Subfield K'' where
  carrier := { x : K'' | ∃ e : ℕ, x ^ (p ^ e) ∈ L₀ }
  mul_mem' := by
    rintro x y ⟨e₁, hx⟩ ⟨e₂, hy⟩
    refine ⟨max e₁ e₂, ?_⟩
    rw [mul_pow]
    have hpow : ∀ (z : K'') (e k : ℕ), z ^ (p ^ e) ∈ L₀ → e ≤ k → z ^ (p ^ k) ∈ L₀ := by
      intro z e k hz hle
      have h1 : p ^ k = p ^ e * p ^ (k - e) := by rw [← pow_add, Nat.add_sub_of_le hle]
      rw [h1, pow_mul]
      exact L₀.pow_mem hz _
    exact L₀.mul_mem (hpow x e₁ _ hx (le_max_left _ _)) (hpow y e₂ _ hy (le_max_right _ _))
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨e₁, hx⟩ ⟨e₂, hy⟩
    refine ⟨max e₁ e₂, ?_⟩
    have hpow : ∀ (z : K'') (e k : ℕ), z ^ (p ^ e) ∈ L₀ → e ≤ k → z ^ (p ^ k) ∈ L₀ := by
      intro z e k hz hle
      have h1 : p ^ k = p ^ e * p ^ (k - e) := by rw [← pow_add, Nat.add_sub_of_le hle]
      rw [h1, pow_mul]
      exact L₀.pow_mem hz _
    rw [add_pow_char_pow]
    exact L₀.add_mem (hpow x e₁ _ hx (le_max_left _ _)) (hpow y e₂ _ hy (le_max_right _ _))
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨e, hx⟩
    refine ⟨e, ?_⟩
    have hneg : (-x) ^ (p ^ e) = -(x ^ (p ^ e)) := by
      have := sub_pow_char_pow (0 : K'') x (p := p) e
      simpa [zero_pow (pow_ne_zero e (Fact.out : p.Prime).ne_zero)] using this
    rw [hneg]
    exact L₀.neg_mem hx
  inv_mem' := by
    rintro x ⟨e, hx⟩
    exact ⟨e, by rw [inv_pow]; exact L₀.inv_mem hx⟩

lemma le_perfHullSubfield (p : ℕ) [Fact p.Prime] {K'' : Type u} [Field K''] [CharP K'' p]
    (L₀ : Subfield K'') : L₀ ≤ perfHullSubfield p L₀ :=
  fun x hx => ⟨0, by simpa using hx⟩

/-- Frobenius power identity for Artin–Schreier roots: if `y^p - y = a` in char `p`, then
`y^(p^e) = y + ∑_{i < e} a^(p^i)` for every `e : ℕ`. -/
theorem wp_pow_char_pow_eq {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    {y a : R} (hy : wp p y = a) (e : ℕ) :
    y ^ (p ^ e) = y + ∑ i ∈ Finset.range e, a ^ (p ^ i) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul, ih, add_pow_char]
    have hsum_pow : (∑ i ∈ Finset.range e, a ^ (p ^ i)) ^ p =
        ∑ i ∈ Finset.range e, a ^ (p ^ (i + 1)) := by
      have hlin : ∀ (s : Finset ℕ) (f : ℕ → R), (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
        | insert x s hx ihs => rw [Finset.sum_insert hx, add_pow_char, ihs, Finset.sum_insert hx]
      rw [hlin]
      refine Finset.sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_succ]
    rw [hsum_pow]
    have hyp : y ^ p = y + a := by
      have h1 : y ^ p - y = a := hy
      linear_combination h1
    rw [hyp, Finset.sum_range_succ', pow_zero, pow_one]
    ring

/-- **Henselianity of the perfect hull `L₀^{1/p^∞}` (arbitrary valuation rank `Γ₀`)**:
If `L₀ ≤ K''` is a Henselian subfield of a perfect char-`p` valued field `(K'', v)`, then its
perfect hull `L₀^{1/p^∞}` inside `K''` is also Henselian! -/
theorem henselian_perfHullSubfield {p : ℕ} [Fact p.Prime]
    {K'' : Type u} [Field K''] [CharP K'' p] [PerfectField K'']
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K'' Γ₀) (L₀ : Subfield K'')
    [HenselianLocalRing (ValRing (restrictVal v L₀))] :
    HenselianLocalRing (ValRing (restrictVal v (perfHullSubfield p L₀))) where
  is_henselian f hf a₀ hfa₀ hderiv := by
    classical
    have _ : ExpChar K'' p := .prime (Fact.out : p.Prime)
    let Lp := perfHullSubfield p L₀
    let ι₀ : ValRing (restrictVal v L₀) →+* K'' := L₀.subtype.comp (ValRing (restrictVal v L₀)).subtype
    let ιp : ValRing (restrictVal v Lp) →+* K'' := Lp.subtype.comp (ValRing (restrictVal v Lp)).subtype
    let e_a₀ : ℕ := Classical.choose a₀.1.2
    have ha₀_e : ((a₀ : Lp) : K'') ^ (p ^ e_a₀) ∈ L₀ := Classical.choose_spec a₀.1.2
    let e_f : ℕ → ℕ := fun n => Classical.choose (f.coeff n).1.2
    have hf_e : ∀ n : ℕ, (((f.coeff n : ValRing (restrictVal v Lp)) : Lp) : K'') ^ (p ^ e_f n) ∈ L₀ :=
      fun n => Classical.choose_spec (f.coeff n).1.2
    let E : ℕ := max e_a₀ (f.support.sup e_f)
    have hpow_mono : ∀ (z : K'') (e : ℕ), z ^ (p ^ e) ∈ L₀ → e ≤ E → z ^ (p ^ E) ∈ L₀ := by
      intro z e hz hle
      have h1 : p ^ E = p ^ e * p ^ (E - e) := by rw [← pow_add, Nat.add_sub_of_le hle]
      rw [h1, pow_mul]
      exact L₀.pow_mem hz _
    have hval_pow_le : ∀ x : ValRing (restrictVal v Lp),
        v (((x : Lp) : K'') ^ (p ^ E)) ≤ 1 := by
      intro x
      rw [map_pow]
      exact pow_le_one' x.2 _
    let liftCoeff : ∀ n : ℕ, ValRing (restrictVal v L₀) := fun n =>
      if hn : n ∈ f.support then
        ⟨⟨(((f.coeff n : ValRing (restrictVal v Lp)) : Lp) : K'') ^ (p ^ E),
          hpow_mono _ (e_f n) (hf_e n) (le_trans (Finset.le_sup hn) (le_max_right _ _))⟩,
         hval_pow_le (f.coeff n)⟩
      else 0
    let fE : Polynomial (ValRing (restrictVal v L₀)) :=
      ∑ n ∈ f.support, Polynomial.monomial n (liftCoeff n)
    have hfE_coeff : ∀ n : ℕ,
        (((fE.coeff n : ValRing (restrictVal v L₀)) : L₀) : K'') =
          (((f.coeff n : ValRing (restrictVal v Lp)) : Lp) : K'') ^ (p ^ E) := by
      intro n
      have hcoeff : fE.coeff n = if n ∈ f.support then liftCoeff n else 0 := by
        simp only [fE, poly_finset_sum_coeff, Polynomial.coeff_monomial]
        by_cases hn : n ∈ f.support
        · simp only [hn, ↓reduceIte]
          rw [Finset.sum_eq_single n]
          · simp
          · intro j _ hne; simp [hne]
          · intro hnot; exact absurd hn hnot
        · simp only [hn, ↓reduceIte]
          rw [Finset.sum_eq_zero]
          intro j hj; simp [show j ≠ n from fun h => hn (h ▸ hj)]
      rw [hcoeff]
      by_cases hn : n ∈ f.support
      · simp only [hn, ↓reduceIte, liftCoeff, ↓reduceDIte]
      · simp only [hn, ↓reduceIte]
        have h0 : f.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
        rw [h0]; change (0 : K'') = (0 : K'') ^ (p ^ E)
        rw [zero_pow (pow_ne_zero E (Fact.out : p.Prime).ne_zero)]
    have hfE_monic : fE.Monic := by
      have hdeg : fE.natDegree = f.natDegree := by
        apply le_antisymm
        · refine Polynomial.natDegree_sum_le_of_forall_le f.support _ fun n hn => ?_
          exact (Polynomial.natDegree_monomial_le _).trans (Polynomial.le_natDegree_of_mem_supp n hn)
        · apply Polynomial.le_natDegree_of_ne_zero
          intro h0
          have h1 := hfE_coeff f.natDegree
          rw [h0] at h1
          have hlead : (((f.coeff f.natDegree : ValRing (restrictVal v Lp)) : Lp) : K'') = 1 := by
            have := hf.leadingCoeff
            change f.coeff f.natDegree = 1 at this
            rw [this]; rfl
          rw [hlead, one_pow] at h1
          exact zero_ne_one h1
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
      apply Subtype.ext; apply Subtype.ext
      rw [hfE_coeff]
      have hlead : f.coeff f.natDegree = 1 := hf.leadingCoeff
      rw [hlead]; change (1 : K'') ^ (p ^ E) = 1; exact one_pow _
    let a₀E : ValRing (restrictVal v L₀) :=
      ⟨⟨((a₀ : Lp) : K'') ^ (p ^ E), hpow_mono _ e_a₀ ha₀_e (le_max_left _ _)⟩, hval_pow_le a₀⟩
    have hnat_pow : ∀ m : ℕ, ((m : K'') ^ (p ^ E)) = (m : K'') := by
      intro m
      induction m with
      | zero => simp [zero_pow (pow_ne_zero E (Fact.out : p.Prime).ne_zero)]
      | succ m ihm => rw [Nat.cast_succ, add_pow_char_pow, ihm, one_pow]
    have hsum_char_pow : ∀ (s : Finset ℕ) (g : ℕ → K''),
        (∑ n ∈ s, g n) ^ (p ^ E) = ∑ n ∈ s, (g n) ^ (p ^ E) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [zero_pow (pow_ne_zero E (Fact.out : p.Prime).ne_zero)]
      | insert x s hx ihs => rw [Finset.sum_insert hx, add_pow_char_pow, ihs, Finset.sum_insert hx]
    have heval_fE : ∀ (x : ValRing (restrictVal v Lp)) (xE : ValRing (restrictVal v L₀)),
        ((xE : L₀) : K'') = ((x : Lp) : K'') ^ (p ^ E) →
        (((fE.eval xE : ValRing (restrictVal v L₀)) : L₀) : K'') =
          (((f.eval x : ValRing (restrictVal v Lp)) : Lp) : K'') ^ (p ^ E) := by
      intro x xE hxE
      have h1 : (((fE.eval xE : ValRing (restrictVal v L₀)) : L₀) : K'') =
          ∑ n ∈ Finset.range (fE.natDegree + 1),
            (((fE.coeff n : ValRing (restrictVal v L₀)) : L₀) : K'') * ((xE : L₀) : K'') ^ n := by
        change ι₀ (fE.eval xE) = _
        rw [Polynomial.eval_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun n _ => by rw [map_mul, map_pow]; rfl
      have h2 : (((f.eval x : ValRing (restrictVal v Lp)) : Lp) : K'') =
          ∑ n ∈ Finset.range (f.natDegree + 1),
            (((f.coeff n : ValRing (restrictVal v Lp)) : Lp) : K'') * ((x : Lp) : K'') ^ n := by
        change ιp (f.eval x) = _
        rw [Polynomial.eval_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun n _ => by rw [map_mul, map_pow]; rfl
      have hdeg_eq : fE.natDegree = f.natDegree := by
        apply le_antisymm
        · refine Polynomial.natDegree_sum_le_of_forall_le f.support _ fun n hn => ?_
          exact (Polynomial.natDegree_monomial_le _).trans (Polynomial.le_natDegree_of_mem_supp n hn)
        · apply Polynomial.le_natDegree_of_ne_zero
          intro h0
          have h := hfE_coeff f.natDegree
          rw [h0] at h
          have hlead : f.coeff f.natDegree = 1 := hf.leadingCoeff
          rw [hlead] at h
          change (0 : K'') = (1 : K'') ^ (p ^ E) at h
          rw [one_pow] at h
          exact zero_ne_one h
      rw [h1, h2, hdeg_eq, hsum_char_pow]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hfE_coeff, hxE, mul_pow, ← pow_mul, ← pow_mul, mul_comm n (p ^ E)]
    have hderiv_fE : (((fE.derivative.eval a₀E : ValRing (restrictVal v L₀)) : L₀) : K'') =
        (((f.derivative.eval a₀ : ValRing (restrictVal v Lp)) : Lp) : K'') ^ (p ^ E) := by
      have h1 : (((fE.derivative.eval a₀E : ValRing (restrictVal v L₀)) : L₀) : K'') =
          ∑ n ∈ Finset.range (fE.natDegree + 1),
            ((n + 1 : ℕ) : K'') * (((fE.coeff (n + 1) : ValRing (restrictVal v L₀)) : L₀) : K'') *
              ((a₀E : L₀) : K'') ^ n := by
        change ι₀ (fE.derivative.eval a₀E) = _
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((Polynomial.natDegree_derivative_le fE).trans (Nat.sub_le _ _))),
          map_sum]
        refine Finset.sum_congr rfl fun n _ => by
          rw [Polynomial.coeff_derivative, map_mul ι₀, map_mul ι₀, map_pow ι₀,
            map_add ι₀, map_natCast ι₀, map_one ι₀, Nat.cast_add, Nat.cast_one]
          change (((fE.coeff (n + 1) : ValRing (restrictVal v L₀)) : L₀) : K'') * ((n : K'') + 1) *
              ((a₀E : L₀) : K'') ^ n =
            ((n : K'') + 1) * (((fE.coeff (n + 1) : ValRing (restrictVal v L₀)) : L₀) : K'') *
              ((a₀E : L₀) : K'') ^ n
          ring
      have h2 : (((f.derivative.eval a₀ : ValRing (restrictVal v Lp)) : Lp) : K'') =
          ∑ n ∈ Finset.range (f.natDegree + 1),
            ((n + 1 : ℕ) : K'') * (((f.coeff (n + 1) : ValRing (restrictVal v Lp)) : Lp) : K'') *
              ((a₀ : Lp) : K'') ^ n := by
        change ιp (f.derivative.eval a₀) = _
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((Polynomial.natDegree_derivative_le f).trans (Nat.sub_le _ _))),
          map_sum]
        refine Finset.sum_congr rfl fun n _ => by
          rw [Polynomial.coeff_derivative, map_mul ιp, map_mul ιp, map_pow ιp,
            map_add ιp, map_natCast ιp, map_one ιp, Nat.cast_add, Nat.cast_one]
          change (((f.coeff (n + 1) : ValRing (restrictVal v Lp)) : Lp) : K'') * ((n : K'') + 1) *
              ((a₀ : Lp) : K'') ^ n =
            ((n : K'') + 1) * (((f.coeff (n + 1) : ValRing (restrictVal v Lp)) : Lp) : K'') *
              ((a₀ : Lp) : K'') ^ n
          ring
      have hdeg_eq : fE.natDegree = f.natDegree := by
        apply le_antisymm
        · refine Polynomial.natDegree_sum_le_of_forall_le f.support _ fun n hn => ?_
          exact (Polynomial.natDegree_monomial_le _).trans (Polynomial.le_natDegree_of_mem_supp n hn)
        · apply Polynomial.le_natDegree_of_ne_zero
          intro h0
          have h := hfE_coeff f.natDegree
          rw [h0] at h
          have hlead : f.coeff f.natDegree = 1 := hf.leadingCoeff
          rw [hlead] at h
          change (0 : K'') = (1 : K'') ^ (p ^ E) at h
          rw [one_pow] at h
          exact zero_ne_one h
      rw [h1, h2, hdeg_eq, hsum_char_pow]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hfE_coeff, mul_pow, mul_pow, hnat_pow]
      change ((n + 1 : ℕ) : K'') * (((f.coeff (n + 1) : ValRing (restrictVal v Lp)) : Lp) : K'') ^ (p ^ E) *
          (((a₀ : Lp) : K'') ^ (p ^ E)) ^ n = _
      rw [← pow_mul, ← pow_mul, mul_comm n (p ^ E)]
    -- Apply Hensel lifting in `L₀`!
    have hfE_lt : restrictVal v L₀ ((fE.eval a₀E : ValRing (restrictVal v L₀)) : L₀) < 1 := by
      change v (((fE.eval a₀E : ValRing (restrictVal v L₀)) : L₀) : K'') < 1
      rw [heval_fE a₀ a₀E rfl, map_pow]
      have h1 : v (((f.eval a₀ : ValRing (restrictVal v Lp)) : Lp) : K'') < 1 :=
        (mem_maxIdeal_iff (restrictVal v Lp) _).mp hfa₀
      exact pow_lt_one₀ zero_le h1 (pow_ne_zero E (Fact.out : p.Prime).ne_zero)
    have hfE_deriv : restrictVal v L₀ ((fE.derivative.eval a₀E : ValRing (restrictVal v L₀)) : L₀) = 1 := by
      change v (((fE.derivative.eval a₀E : ValRing (restrictVal v L₀)) : L₀) : K'') = 1
      rw [hderiv_fE, map_pow]
      have h1 : v (((f.derivative.eval a₀ : ValRing (restrictVal v Lp)) : Lp) : K'') = 1 :=
        (isUnit_valRing_iff (restrictVal v Lp) _).mp hderiv
      rw [h1, one_pow]
    obtain ⟨r, ⟨hr_root, hr_lt⟩, _⟩ :=
      hensel_lift_simple_root (restrictVal v L₀) fE hfE_monic a₀E hfE_lt hfE_deriv
    -- Take the unique `p^E`-th root `a ∈ K''` of `r` (since `K''` is perfect)!
    have hfrob_surj : ∀ k : ℕ, Function.Surjective (fun x : K'' => x ^ (p ^ k)) := by
      intro k
      induction k with
      | zero => intro y; exact ⟨y, by simp⟩
      | succ k ih =>
        intro y
        obtain ⟨z, hz⟩ := surjective_frobenius K'' p y
        obtain ⟨x, hx⟩ := ih z
        refine ⟨x, ?_⟩
        dsimp only at hx ⊢
        rw [pow_succ, pow_mul, hx]; exact hz
    obtain ⟨a_val, ha_pow⟩ := hfrob_surj E ((r : L₀) : K'')
    dsimp only at ha_pow
    have ha_mem : a_val ∈ Lp := ⟨E, ha_pow ▸ r.1.2⟩
    have ha_le1 : v a_val ≤ 1 := by
      by_contra hgt
      have h1 : 1 < v a_val := not_le.mp hgt
      have hpow_gt : 1 < v (a_val ^ (p ^ E)) := by
        rw [map_pow]
        exact one_lt_pow₀ h1 (pow_ne_zero E (Fact.out : p.Prime).ne_zero)
      rw [ha_pow] at hpow_gt
      exact not_lt_of_ge r.2 hpow_gt
    let a : ValRing (restrictVal v Lp) := ⟨⟨a_val, ha_mem⟩, ha_le1⟩
    refine ⟨a, ?_, ?_⟩
    · apply Subtype.ext; apply Subtype.ext
      have h0 : (((f.eval a : ValRing (restrictVal v Lp)) : Lp) : K'') ^ (p ^ E) = 0 := by
        rw [← heval_fE a r ha_pow.symm, hr_root]; rfl
      exact eq_zero_of_pow_eq_zero h0
    · rw [mem_maxIdeal_iff]
      change v (a_val - ((a₀ : Lp) : K'')) < 1
      by_contra hge
      have h1 : 1 ≤ v (a_val - ((a₀ : Lp) : K'')) := not_lt.mp hge
      have hpow_ge : 1 ≤ v ((a_val - ((a₀ : Lp) : K'')) ^ (p ^ E)) := by
        rw [map_pow]; exact one_le_pow₀ h1
      rw [sub_pow_char_pow, ha_pow] at hpow_ge
      exact not_lt_of_ge hpow_ge hr_lt

/-- **Gem 2 (`mem_wp_localField_of_mem_wp_completion`, v7 §5.1 — NO Hahn series, NO `Ψ_n`!)**:
Let `(K'', v)` be a perfect char-`p` valued field, and let `L₀ ≤ K''` be a Henselian subfield
whose perfect hull `L₀^{1/p^∞}` is dense in `(K'', v)` (e.g. `K'' = \widehat{L₀^{1/p^∞}}`).
Then **`L₀ ∩ ℘(K'') = ℘(L₀)`** — in fact, for ANY `a ∈ L₀` and ANY `y ∈ K''` with
`y^p - y = a`, **`y` already lies in `L₀`**!

4-line proof:
1. `L₀^{1/p^∞}` is Henselian (`henselian_perfHullSubfield`) and dense in `(K'', v)`;
2. `X^p - X - a` is separable, so Krasner's lemma `(H2)` (`Section6.krasner_mem_of_dense_henselian`)
   places `y ∈ L₀^{1/p^∞}`, i.e. `y^{p^e} ∈ L₀` for some `e`;
3. `y^{p^e} = y + ∑_{i < e} a^{p^i}` (`wp_pow_char_pow_eq`), hence `y = y^{p^e} - ∑_{i < e} a^{p^i} ∈ L₀`! -/
theorem mem_wp_localField_of_mem_wp_completion {p : ℕ} [Fact p.Prime]
    {K'' : Type u} [Field K''] [CharP K'' p] [PerfectField K'']
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K'' Γ₀) (L₀ : Subfield K'')
    [HenselianLocalRing (ValRing (restrictVal v L₀))]
    (hdense : ∀ (x : K'') (γ : Γ₀), 0 < γ → ∃ b ∈ perfHullSubfield p L₀, v (x - b) < γ)
    {a : L₀} {y : K''} (hy : wp p y = (a : K'')) :
    y ∈ L₀ := by
  let Lp := perfHullSubfield p L₀
  have _ : CharP Lp p := charP_subfield (p := p) Lp
  have _ : HenselianLocalRing (ValRing (restrictVal v Lp)) := henselian_perfHullSubfield v L₀
  -- Step 1: `y` is a root of the separable polynomial `X^p - X - a ∈ Lp[X]`.
  let aLp : Lp := ⟨(a : K''), le_perfHullSubfield p L₀ a.2⟩
  let P : Polynomial Lp := Polynomial.X ^ p - Polynomial.X - Polynomial.C aLp
  have hP_sep : P.Separable := Section6.artinSchreier_separable aLp
  have hP_root : Polynomial.aeval y P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_sub,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    change y ^ p - y - (a : K'') = 0
    rw [show y ^ p - y = (a : K'') from hy, sub_self]
  have hy_sep : IsSeparable Lp y :=
    Polynomial.Separable.of_dvd hP_sep (minpoly.dvd Lp y hP_root)
  -- Step 2: Krasner's Lemma `(H2)` gives `y ∈ L₀^{1/p^∞}`, i.e. `y^(p^e) ∈ L₀`.
  obtain ⟨e, he⟩ := Section6.krasner_mem_of_dense_henselian v Lp hdense hy_sep
  -- Step 3: `y = y^(p^e) - ∑_{i < e} a^(p^i) ∈ L₀`!
  have hy_eq : y = y ^ (p ^ e) - ∑ i ∈ Finset.range e, (a : K'') ^ (p ^ i) :=
    eq_sub_of_add_eq (wp_pow_char_pow_eq hy e).symm
  rw [hy_eq]
  refine L₀.sub_mem he ?_
  exact sum_mem fun i _ => L₀.pow_mem a.2 _

/-- Immediate equality-of-images form of Gem 2: `a ∈ L₀` satisfies `a ∈ ℘(K'') ↔ a ∈ ℘(L₀)`. -/
theorem mem_wp_completion_iff_mem_wp_localField {p : ℕ} [Fact p.Prime]
    {K'' : Type u} [Field K''] [CharP K'' p] [PerfectField K'']
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K'' Γ₀) (L₀ : Subfield K'')
    [HenselianLocalRing (ValRing (restrictVal v L₀))]
    (hdense : ∀ (x : K'') (γ : Γ₀), 0 < γ → ∃ b ∈ perfHullSubfield p L₀, v (x - b) < γ)
    (a : L₀) :
    InWP p (a : K'') ↔ InWP p a := by
  constructor
  · rintro ⟨y, hy⟩
    have hyL : y ∈ L₀ := mem_wp_localField_of_mem_wp_completion v L₀ hdense hy
    exact ⟨⟨y, hyL⟩, Subtype.ext hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨(y : K''), by rw [← hy]; exact (wp_map L₀.subtype y).symm⟩

/-- **Density of `L₀^{1/p^∞}` in a finite extension `K'' = L₀ · K` (Gem 2)**:
If `K₀ ≤ L₀ ≤ K''`, `K ≤ K''`, `K₀^{1/p^∞}` is dense in `K`, and a finite family
`b : Fin n → L₀` spans `K''` over `K`, then `L₀^{1/p^∞}` is dense in `(K'', v)`! -/
theorem perfHull_dense_of_finite_basis {p : ℕ} [Fact p.Prime]
    {K'' : Type u} [Field K''] [CharP K'' p]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K'' Γ₀) (K₀ K L₀ : Subfield K'')
    (hK₀L₀ : K₀ ≤ L₀)
    (hK₀_dense : ∀ (x : K) (γ : Γ₀), 0 < γ → ∃ c ∈ perfHullSubfield p K₀, v ((x : K'') - c) < γ)
    {n : ℕ} (b : Fin n → L₀)
    (hspan : ∀ z : K'', ∃ coeffs : Fin n → K, z = ∑ i : Fin n, (coeffs i : K'') * (b i : K'')) :
    ∀ (z : K'') (γ : Γ₀), 0 < γ → ∃ w ∈ perfHullSubfield p L₀, v (z - w) < γ := by
  intro z γ hγ
  obtain ⟨coeffs, rfl⟩ := hspan z
  have hterm : ∀ i : Fin n, ∃ c : K'', c ∈ perfHullSubfield p K₀ ∧
      v (((coeffs i : K'') - c) * (b i : K'')) < γ := by
    intro i
    by_cases hbi : (b i : K'') = 0
    · exact ⟨0, (perfHullSubfield p K₀).zero_mem, by simpa [hbi] using hγ⟩
    · have hvbi_pos : 0 < v (b i : K'') := zero_lt_iff.mpr ((v.ne_zero_iff).mpr hbi)
      have hγ' : 0 < γ / v (b i : K'') := by
        rw [div_eq_mul_inv]
        exact mul_pos hγ (inv_pos.mpr hvbi_pos)
      obtain ⟨c, hc, hlt⟩ := hK₀_dense (coeffs i) (γ / v (b i : K'')) hγ'
      refine ⟨c, hc, ?_⟩
      rw [map_mul]
      calc v ((coeffs i : K'') - c) * v (b i : K'')
          < (γ / v (b i : K'')) * v (b i : K'') := mul_lt_mul_of_pos_right hlt hvbi_pos
        _ = γ := div_mul_cancel₀ γ hvbi_pos.ne'
  choose c hc hclt using hterm
  let w : K'' := ∑ i : Fin n, c i * (b i : K'')
  have hw_mem : w ∈ perfHullSubfield p L₀ := by
    refine sum_mem fun i _ => (perfHullSubfield p L₀).mul_mem ?_ (le_perfHullSubfield p L₀ (b i).2)
    obtain ⟨e, he⟩ := hc i
    exact ⟨e, hK₀L₀ he⟩
  refine ⟨w, hw_mem, ?_⟩
  have hsub : (∑ i : Fin n, (coeffs i : K'') * (b i : K'')) - w =
      ∑ i : Fin n, ((coeffs i : K'') - c i) * (b i : K'') := by
    dsimp only [w]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsub]
  -- Ultrametric finite sum bound: `v (∑_{i ∈ s} f i) < γ` when every `v (f i) < γ` and `0 < γ`.
  have hsum_lt : ∀ (s : Finset (Fin n)) (f : Fin n → K''),
      (∀ i ∈ s, v (f i) < γ) → v (∑ i ∈ s, f i) < γ := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hγ
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact lt_of_le_of_lt (v.map_add _ _)
        (max_lt (hf a (Finset.mem_insert_self a s))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  exact hsum_lt Finset.univ _ fun i _ => hclt i

end Gem2DirectKrasner

/-! ## Gem 3: Unified Abstract Cocycle Lock (`uniform_as_cocycle_lock`) & 1-Line Corollaries -/

section Gem3UnifiedCocycleLock

/-- **Gem 3 — Unified Abstract Cocycle Lock (Existence Direction, v7 §7.3)**:
If `g_w = ℘(h_w + y₀) + r_w` with `r_w ∈ 𝔪`, `g_w` fixed by `Gal(F'' / E_base)`,
`(σ h_w - h_w) ≡ c_σ (mod 𝔪)` for all `σ ∈ Gal(F'' / E_base)`, and `g_w ∉ ℘(E_base)`, then
there exist `σ ∈ Gal(F'' / E_base)` and `χ ∈ 𝔽_p^×` satisfying the uniform lock inequality
`v''(σ y₀ - y₀ + c_σ - χ) < 1`. -/
theorem uniform_as_cocycle_lock_exists {p : ℕ} [Fact p.Prime]
    {E_base F'' : Type*} [Field E_base] [Field F''] [CharP F'' p]
    [Algebra E_base F''] [FiniteDimensional E_base F''] [IsGalois E_base F'']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v_base : Valuation E_base Γ₀) [HenselianLocalRing (ValRing v_base)]
    (v'' : Valuation F'' Γ₀) [HenselianLocalRing (ValRing v'')]
    (hext : ∀ x : E_base, v'' (algebraMap E_base F'' x) = v_base x)
    (c : (F'' ≃ₐ[E_base] F'') → F'')
    {g_w h_w y₀ r_w : F''}
    (hdecomp : g_w = Section4.wp p (h_w + y₀) + r_w)
    (hr_lt : v'' r_w < 1)
    (hfix : ∀ σ : F'' ≃ₐ[E_base] F'', σ g_w = g_w)
    (hc_approx : ∀ σ : F'' ≃ₐ[E_base] F'', v'' ((σ h_w - h_w) - c σ) < 1)
    (hnonsplit : ∀ η : E_base, Section4.wp p (algebraMap E_base F'' η) ≠ g_w) :
    ∃ (σ : F'' ≃ₐ[E_base] F'') (χ : F''),
      χ ^ p = χ ∧ χ ≠ 0 ∧ v'' (σ y₀ - y₀ + c σ - χ) < 1 := by
  have hdecomp' : g_w = Section4.wp p y₀ + Section4.wp p h_w + r_w := by
    rw [hdecomp, Section4.wp_add]; ring
  exact Section7.lemma_7_4_cocycle_lock_exists (p := p) v_base v'' hext c hdecomp' rfl hr_lt
    hfix hc_approx hnonsplit

/-- **Gem 3 — Unified Abstract Cocycle Lock (Uniform Exclusion on ANY Set `S`, v7 §7.3)**:
If a SINGLE base lock condition `v''(σ y₀ - y₀ + c_σ - χ) < 1` holds for some
`σ ∈ Gal(F'' / E_base)` (preserving `v''`) and `χ ∈ 𝔽_p^×`, then for EVERY point `w ∈ S` where
`g(w) = ℘(h(w) + y₀) + r(w)` with `r(w) ∈ 𝔪`, `σ(g(w)) = g(w)`, and
`(σ(h(w)) - h(w)) ≡ c_σ (mod 𝔪)`, we have **`g(w) ∉ ℘(E_base)`**! -/
theorem uniform_as_cocycle_lock_excludes {p : ℕ} [Fact p.Prime]
    {E_base F'' Pt : Type*} [Field E_base] [Field F''] [CharP F'' p] [Algebra E_base F'']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v'' : Valuation F'' Γ₀) [HenselianLocalRing (ValRing v'')]
    (σ : F'' ≃ₐ[E_base] F'') (hσ_val : ∀ x : F'', v'' (σ x) = v'' x)
    {y₀ c_σ χ : F''} (hχ_fp : χ ^ p = χ) (hχ_ne : χ ≠ 0)
    (hlock : v'' (σ y₀ - y₀ + c_σ - χ) < 1)
    (S : Set Pt) (g h r : Pt → F'')
    (hdecomp : ∀ w ∈ S, g w = Section4.wp p (h w + y₀) + r w)
    (hr_lt : ∀ w ∈ S, v'' (r w) < 1)
    (hfix : ∀ w ∈ S, σ (g w) = g w)
    (hc_approx : ∀ w ∈ S, v'' ((σ (h w) - h w) - c_σ) < 1) :
    ∀ w ∈ S, ∀ η : E_base, Section4.wp p (algebraMap E_base F'' η) ≠ g w := by
  intro w hw
  have hdecomp' : g w = Section4.wp p y₀ + Section4.wp p (h w) + r w := by
    rw [hdecomp w hw, Section4.wp_add]; ring
  exact Section7.lemma_7_4_cocycle_lock_excludes (p := p) v'' σ hσ_val hdecomp' rfl
    (hr_lt w hw) (hfix w hw) (hc_approx w hw) hχ_fp hχ_ne hlock

/-- **1-Line Corollary 3a (Disc Lock, `c_σ = (σ h°)(w₀)`)** (`paper.tex` v7 Prop 7.5):
Instantiating `uniform_as_cocycle_lock_excludes` with `c_σ = σ_h_w0` excludes `℘(E_base)` on
the entire residue disc `D`. -/
theorem disc_cocycle_lock_of_uniform {p : ℕ} [Fact p.Prime]
    {E_base F'' Pt : Type*} [Field E_base] [Field F''] [CharP F'' p] [Algebra E_base F'']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v'' : Valuation F'' Γ₀) [HenselianLocalRing (ValRing v'')]
    (σ : F'' ≃ₐ[E_base] F'') (hσ_val : ∀ x : F'', v'' (σ x) = v'' x)
    {y₀ σ_h_w0 χ : F''} (hχ_fp : χ ^ p = χ) (hχ_ne : χ ≠ 0)
    (hlock : v'' (σ y₀ - y₀ + σ_h_w0 - χ) < 1)
    (D : Set Pt) (g hCirc r : Pt → F'')
    (hdecomp : ∀ w ∈ D, g w = Section4.wp p (hCirc w + y₀) + r w)
    (hr_lt : ∀ w ∈ D, v'' (r w) < 1)
    (hfix : ∀ w ∈ D, σ (g w) = g w)
    (hdisc : ∀ w ∈ D, v'' ((σ (hCirc w) - hCirc w) - σ_h_w0) < 1) :
    ∀ w ∈ D, ∀ η : E_base, Section4.wp p (algebraMap E_base F'' η) ≠ g w :=
  uniform_as_cocycle_lock_excludes v'' σ hσ_val hχ_fp hχ_ne hlock D g hCirc r
    hdecomp hr_lt hfix hdisc

/-- **1-Line Corollary 3b (Pole Lock, `c_σ = 0`)** (`paper.tex` v7 Prop 7.6):
Instantiating `uniform_as_cocycle_lock_excludes` with `c_σ = 0` and descended polar peel
`σ(P(w)) = P(w)` excludes `℘(E_base)` on the entire pole neighbourhood `U`. -/
theorem pole_cocycle_lock_of_uniform {p : ℕ} [Fact p.Prime]
    {E_base F'' Pt : Type*} [Field E_base] [Field F''] [CharP F'' p] [Algebra E_base F'']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v'' : Valuation F'' Γ₀) [HenselianLocalRing (ValRing v'')]
    (σ : F'' ≃ₐ[E_base] F'') (hσ_val : ∀ x : F'', v'' (σ x) = v'' x)
    {y₀ χ : F''} (hχ_fp : χ ^ p = χ) (hχ_ne : χ ≠ 0)
    (hlock : v'' (σ y₀ - y₀ - χ) < 1)
    (U : Set Pt) (g P r : Pt → F'')
    (hdecomp : ∀ w ∈ U, g w = Section4.wp p (P w + y₀) + r w)
    (hr_lt : ∀ w ∈ U, v'' (r w) < 1)
    (hfix_g : ∀ w ∈ U, σ (g w) = g w)
    (hfix_P : ∀ w ∈ U, σ (P w) = P w) :
    ∀ w ∈ U, ∀ η : E_base, Section4.wp p (algebraMap E_base F'' η) ≠ g w :=
  uniform_as_cocycle_lock_excludes v'' σ hσ_val hχ_fp hχ_ne (c_σ := 0) (by simpa using hlock)
    U g P r hdecomp hr_lt hfix_g (fun w hw => by simp [hfix_P w hw])

/-- **1-Line Corollary 3c (Circle / Annulus Lock, `c_σ = a₀(σ h°)` with Frobenius `p^E`-power)**
(`paper.tex` v7 Prop 7.7(iii), uniform `E ≥ 0` for all `p ≥ 2`!):
Instantiating `uniform_as_cocycle_lock_excludes` with `c_σ = a₀_σh` and
`Section7.annulus_lock_frobPow_iff` excludes `℘(E_base)` on the entire circle/annulus `A`. -/
theorem circle_cocycle_lock_frobPow_of_uniform {p : ℕ} [Fact p.Prime] (E : ℕ)
    {E_base F'' Pt : Type*} [Field E_base] [Field F''] [CharP F'' p] [Algebra E_base F'']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v'' : Valuation F'' Γ₀) [HenselianLocalRing (ValRing v'')]
    (σ : F'' ≃ₐ[E_base] F'') (hσ_val : ∀ x : F'', v'' (σ x) = v'' x)
    {y₀ a₀_σh χ : F''} (hχ_fp : χ ^ p = χ) (hχ_ne : χ ≠ 0)
    (hlockE : v'' (σ (y₀ ^ p ^ E) - y₀ ^ p ^ E + a₀_σh ^ p ^ E - χ) < 1)
    (A : Set Pt) (g hCirc r : Pt → F'')
    (hdecomp : ∀ w ∈ A, g w = Section4.wp p (hCirc w + y₀) + r w)
    (hr_lt : ∀ w ∈ A, v'' (r w) < 1)
    (hfix : ∀ w ∈ A, σ (g w) = g w)
    (hcirc : ∀ w ∈ A, v'' ((σ (hCirc w) - hCirc w) - a₀_σh) < 1) :
    ∀ w ∈ A, ∀ η : E_base, Section4.wp p (algebraMap E_base F'' η) ≠ g w :=
  uniform_as_cocycle_lock_excludes v'' σ hσ_val hχ_fp hχ_ne
    ((Section7.annulus_lock_frobPow_iff (p := p) E v'' σ.toRingHom hχ_fp).mp hlockE)
    A g hCirc r hdecomp hr_lt hfix hcirc

end Gem3UnifiedCocycleLock

/-! ## Gem 4: Direct Cramer Disc Projection Isometry (No Gaussian Elimination) -/

section Gem4DirectCramerDisc

/-- **Gem 4 — Direct Cramer Disc Projection Isometry (v7 §4.3, NO Gaussian elimination!)**:
Let `V°` have `L`-basis `b : Fin R → V°` and Taylor coefficient forms `evalForm k : V° →ₗ[L] L`
(`k : Fin N` representing `[Z^{k+1}]` on functions vanishing at `w₀`), with Gauss norm `v_D : V° → ℝ≥0`
governed by `Section3_LocalAlgebra.lemma_3_7_window_disc` (`BerkovichDiscData` for every nonzero
`h ∈ V°` with `[Z^0] h = 0`). Let `e : Fin R → Fin N` maximize `v(det B_σ)` with `det B_e ≠ 0`.
Then for EVERY `z : Fin R → L`, the Cramer projection `P_Λ(z) = cramerProj b evalForm e z`
satisfies the **EXACT isometry**
`v_D (P_Λ z) = sup_{r : Fin R} v (z r)` (additively `v_D(P_Λ(z)) = min_{n ∈ Λ} v(z_n)`)
directly from `Section3_LocalAlgebra.lemma_3_7_window_disc` + `Section4.cramer_unweighted_isometry`! -/
theorem cramer_disc_proj_isometry_direct
    {L : Type u} [Field L] {V : Type w} [AddCommGroup V] [Module L V]
    {R N : ℕ} (v : Valuation L ℝ≥0) (v_D : V → ℝ≥0)
    (hvD_zero : v_D 0 = 0)
    (b : Module.Basis (Fin R) L V)
    (evalForm : Fin N → (V →ₗ[L] L))
    -- Window Lemma 3.7(1) witness on every nonzero `h ∈ V°` (with `[Z^0] h = 0`):
    (hDisc : ∀ h : V, h ≠ 0 →
      ∃ D : BerkovichDiscData.{u} v N,
        D.v_eta D.h = v_D h ∧
        D.taylorCoeff 0 = 0 ∧
        ∀ k : Fin N, D.taylorCoeff (k.val + 1) = evalForm k h)
    (e : Fin R → Fin N)
    (hdet : (Section4.evalSubMatrix b evalForm e).det ≠ 0)
    (hmax : ∀ σ : Fin R → Fin N, Function.Injective σ →
      v (Section4.evalSubMatrix b evalForm σ).det ≤ v (Section4.evalSubMatrix b evalForm e).det)
    (z : Fin R → L) :
    v_D (Section4.cramerProj b evalForm e z) =
      Section4.supZero (Finset.univ : Finset (Fin R)) (fun r => v (z r)) := by
  let h : V := Section4.cramerProj b evalForm e z
  have hwin : v_D h = Section4.supZero (Finset.univ : Finset (Fin N)) (fun k => v (evalForm k h)) := by
    by_cases hh0 : h = 0
    · rw [hh0, hvD_zero]
      symm
      exact le_antisymm
        (Section4.supZero_le fun k _ => by simp only [map_zero]; exact le_rfl)
        zero_le
    · obtain ⟨D, hDv, hD0, hDk⟩ := hDisc h hh0
      have h37 := (lemma_3_7_window_disc D).2
      rw [← hDv, h37]
      apply le_antisymm
      · refine Finset.sup_le fun n hn => ?_
        rcases n with _ | k
        · rw [hD0, map_zero]; exact zero_le
        · have hk : k < N := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hn)
          rw [hDk ⟨k, hk⟩]
          exact Section4.le_supZero (f := fun k : Fin N => v (evalForm k h)) (Finset.mem_univ (⟨k, hk⟩ : Fin N))
      · refine Section4.supZero_le fun k _ => ?_
        rw [← hDk k]
        exact Finset.le_sup (f := fun n => v (D.taylorCoeff n))
          (Finset.mem_range.mpr (Nat.succ_lt_succ k.isLt))
  rw [hwin, Section4.cramer_unweighted_isometry b evalForm v e hdet hmax h, Section4.supZero_image]
  congr 1; ext r
  rw [Section4.cramerProj_eval b evalForm e hdet z r]

/-- **Existence of a maximizing Cramer subset `e : Fin R → Fin N` directly from Window Lemma 3.7(1)**
(no Gaussian elimination needed!): Window Lemma 3.7(1) proves injectivity of `h ↦ ([Z^{k+1}] h)_{k < N}`,
whence `Section4.exists_cramer_maximizer_of_injective` immediately gives `e`! -/
theorem cramer_disc_proj_exists_maximizer_direct
    {L : Type u} [Field L] {V : Type w} [AddCommGroup V] [Module L V]
    {R N : ℕ} (v : Valuation L ℝ≥0) (v_D : V → ℝ≥0)
    (b : Module.Basis (Fin R) L V)
    (evalForm : Fin N → (V →ₗ[L] L))
    (hDisc : ∀ h : V, h ≠ 0 →
      ∃ D : BerkovichDiscData.{u} v N,
        D.v_eta D.h = v_D h ∧
        D.taylorCoeff 0 = 0 ∧
        ∀ k : Fin N, D.taylorCoeff (k.val + 1) = evalForm k h) :
    ∃ e : Fin R → Fin N, Function.Injective e ∧
      (Section4.evalSubMatrix b evalForm e).det ≠ 0 ∧
      ∀ σ : Fin R → Fin N,
        v (Section4.evalSubMatrix b evalForm σ).det ≤
          v (Section4.evalSubMatrix b evalForm e).det := by
  have hinj : Function.Injective (fun h : V => fun k : Fin N => evalForm k h) := by
    intro h₁ h₂ heq
    by_contra hne
    have hdiff : h₁ - h₂ ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨D, _, hD0, hDk⟩ := hDisc (h₁ - h₂) hdiff
    have h37 := (lemma_3_7_window_disc D).2
    have hall0 : ∀ n ∈ Finset.range (N + 1), v (D.taylorCoeff n) = 0 := by
      intro n hn
      rcases n with _ | k
      · rw [hD0, map_zero]
      · have hk : k < N := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hn)
        have heqk : evalForm ⟨k, hk⟩ h₁ = evalForm ⟨k, hk⟩ h₂ := congrFun heq ⟨k, hk⟩
        rw [hDk ⟨k, hk⟩, map_sub, heqk, sub_self, map_zero]
    have hsup0 : (Finset.range (N + 1)).sup (fun n => v (D.taylorCoeff n)) = 0 :=
      le_antisymm (Finset.sup_le fun n hn => (hall0 n hn).le) bot_le
    rw [hsup0] at h37
    exact D.h_ne_zero ((D.v_eta.zero_iff).mp h37)
  obtain ⟨e, he_inj, he_det, he_max⟩ :=
    Section4.exists_cramer_maximizer_of_injective b evalForm v (fun _ => 1) hinj
  exact ⟨e, he_inj, he_det, fun σ => by simpa using he_max σ⟩

/-- Direct reproduction identity `P_Λ(([Z^n] h)_{n ∈ Λ}) = h` for all `h ∈ V°`
(wrapper around `Section4.cramerProj_self`). -/
theorem cramer_disc_proj_reproduces_direct
    {L : Type u} [Field L] {V : Type w} [AddCommGroup V] [Module L V]
    {R N : ℕ} (b : Module.Basis (Fin R) L V)
    (evalForm : Fin N → (V →ₗ[L] L)) (e : Fin R → Fin N)
    (hdet : (Section4.evalSubMatrix b evalForm e).det ≠ 0) (h : V) :
    Section4.cramerProj b evalForm e (fun r => evalForm (e r) h) = h :=
  Section4.cramerProj_self b evalForm e hdet h

end Gem4DirectCramerDisc

/-! ## Gem 5: Annular Certificate (`cor_4_12_annular_certificate`, v7 `cor:circle`(2)) -/

section Gem5AnnularCertificate

/-- Reducible linear-functional view of the Laurent evaluation `a_V : V →ₗ[F] (ℤ → F)` indexed by
the annular window `AnnulusIdx N`. -/
abbrev annulusEvalForm {F : Type u} [Field F] {V : Type w} [AddCommGroup V] [Module F V]
    {N : ℕ} (a_V : V →ₗ[F] (ℤ → F)) : Section4.AnnulusIdx N → (V →ₗ[F] F) :=
  fun idx =>
    { toFun := fun x : V => a_V x idx.1
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }

/-- **Gem 5 — Corollary 4.12 Part (2), Case (I) (`paper.tex` v7 `cor:circle`(2)(I))**:
For an annular space `V° = {h ∈ L(H) : a₀(h) = 0}` with Laurent evaluation `a_V : V° →ₗ[F] (ℤ → F)`,
circle radius weight `ρ ∈ Γ₀ˣ`, and Cramer-maximizing subset `e : Fin R → AnnulusIdx N`:
if the windowed certificate remainder `a_g n := a_f n - wpCoeffInt p (a_V h°) n` satisfies
**Case `(I)`**: `1 < annulusNonconstWindowVal v (p * N) ρ a_g`, and the Window Lemma holds on `V°`
(`∀ h ∈ V°, ∀ n ≠ 0, v(a_V h n) * ρ^n ≤ sup_{0 < |m| ≤ N} v(a_V h m) * ρ^m`), then
**NO** `h ∈ V°` can satisfy `∀ n ≠ 0, v(a_f n - wpCoeffInt p (a_V h) n) * ρ^n ≤ 1`
(so `f` cannot split analytically on ANY residue class `D` of the circle `η_γ`!). -/
theorem cor_4_12_annular_certificate_caseI {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [CharP F p]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {V : Type w} [AddCommGroup V] [Module F V] {R N : ℕ}
    (b : Module.Basis (Fin R) F V) (v : Valuation F Γ₀) (ρ : Γ₀ˣ)
    (a_V : V →ₗ[F] (ℤ → F))
    (e : Fin R → Section4.AnnulusIdx N)
    (hdet : (Section4.evalSubMatrix b (annulusEvalForm a_V) e).det ≠ 0)
    (hmax : ∀ σ : Fin R → Section4.AnnulusIdx N, Function.Injective σ →
      v (Section4.evalSubMatrix b (annulusEvalForm a_V) σ).det * ∏ r : Fin R, ((ρ ^ (σ r).1 : Γ₀ˣ) : Γ₀) ≤
      v (Section4.evalSubMatrix b (annulusEvalForm a_V) e).det * ∏ r : Fin R, ((ρ ^ (e r).1 : Γ₀ˣ) : Γ₀))
    (hwin_V : ∀ (h : V) (n : ℤ), n ≠ 0 →
      (∀ idx : Section4.AnnulusIdx N, v (a_V h idx.1) * ((ρ ^ idx.1 : Γ₀ˣ) : Γ₀) ≤ 1) →
      v (a_V h n) * ((ρ ^ n : Γ₀ˣ) : Γ₀) ≤ 1)
    {a_f : ℤ → F}
    (hCaseI : 1 < Section4.annulusNonconstWindowVal v (p * N) ρ
      (fun n => a_f n - Section4.wpCoeffInt p
        (a_V (Section4.cramerProj b (annulusEvalForm a_V) e
          (fun r => Section4.formalASInt p a_f (e r).1))) n)) :
    ¬ ∃ h : V, ∀ n : ℤ, n ≠ 0 →
      v (a_f n - Section4.wpCoeffInt p (a_V h) n) * ((ρ ^ n : Γ₀ˣ) : Γ₀) ≤ 1 := by
  rintro ⟨h, hr⟩
  have hcert := Section4.annulus_certificate_from_approx (p := p) b v ρ a_V e hdet hmax hr
  have hall : ∀ n : ℤ, n ≠ 0 →
      v (a_V (h - Section4.cramerProj b (annulusEvalForm a_V) e
        (fun r => Section4.formalASInt p a_f (e r).1)) n) *
        ((ρ ^ n : Γ₀ˣ) : Γ₀) ≤ 1 :=
    fun n hn => hwin_V _ n hn hcert.2.1
  exact not_lt_of_ge (hcert.2.2 hall) hCaseI

/-- **Gem 5 — Corollary 4.12 Part (2), Case (II) (`paper.tex` v7 `cor:circle`(2)(II))**:
If `(L', v)` is Henselian of char `p`, `f(w) = ℘(h°(w)) + b₀ + r(w)` on a circle point `w` with
nonconstant remainder `v(r(w)) < 1` and constant term `b₀ ∉ ℘(L')`, then **`f(w) ∉ ℘(L')`**! -/
theorem cor_4_12_annular_certificate_caseII {p : ℕ} [Fact p.Prime]
    {L' : Type u} [Field L'] [CharP L' p]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation L' Γ₀) [HenselianLocalRing (ValRing v)]
    {f_w hCirc_w b₀ r_w : L'}
    (hdecomp : f_w = Section4.wp p hCirc_w + b₀ + r_w)
    (hr_lt : v r_w < 1)
    (hb₀ : ¬ InWP p b₀) :
    ¬ InWP p f_w := by
  rintro ⟨y, hy⟩
  obtain ⟨u, _, hu⟩ := as_mem_range_of_val_lt_one (p := p) v hr_lt
  apply hb₀
  refine ⟨y - hCirc_w - u, ?_⟩
  change Section4.wp p (y - hCirc_w - u) = b₀
  rw [Section4.wp_sub, Section4.wp_sub]
  have hy' : Section4.wp p y = f_w := hy
  have hu' : Section4.wp p u = r_w := hu
  rw [hy', hu', hdecomp]
  ring

/-- **Gem 5 — Bundled v7 Corollary 4.12(2) (`cor_4_12_annular_certificate`)**:
Packages both Case `(I)` (no analytic splitting on ANY residue class `D` of the circle `η_γ`)
and Case `(II)` (`f(w) ∉ ℘(L')` at every point `w` of the circle `η_γ`) in one clean theorem
matching v7 `paper.tex` `cor:circle`(2)! -/
theorem cor_4_12_annular_certificate {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [CharP F p]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    {V : Type w} [AddCommGroup V] [Module F V] {R N : ℕ}
    (b : Module.Basis (Fin R) F V) (v : Valuation F Γ₀) [HenselianLocalRing (ValRing v)]
    (ρ : Γ₀ˣ) (a_V : V →ₗ[F] (ℤ → F))
    (e : Fin R → Section4.AnnulusIdx N)
    (hdet : (Section4.evalSubMatrix b (annulusEvalForm a_V) e).det ≠ 0)
    (hmax : ∀ σ : Fin R → Section4.AnnulusIdx N, Function.Injective σ →
      v (Section4.evalSubMatrix b (annulusEvalForm a_V) σ).det * ∏ r : Fin R, ((ρ ^ (σ r).1 : Γ₀ˣ) : Γ₀) ≤
      v (Section4.evalSubMatrix b (annulusEvalForm a_V) e).det * ∏ r : Fin R, ((ρ ^ (e r).1 : Γ₀ˣ) : Γ₀))
    (hwin_V : ∀ (h : V) (n : ℤ), n ≠ 0 →
      (∀ idx : Section4.AnnulusIdx N, v (a_V h idx.1) * ((ρ ^ idx.1 : Γ₀ˣ) : Γ₀) ≤ 1) →
      v (a_V h n) * ((ρ ^ n : Γ₀ˣ) : Γ₀) ≤ 1)
    {a_f : ℤ → F} :
    let hCirc := Section4.cramerProj b (annulusEvalForm a_V) e
      (fun r => Section4.formalASInt p a_f (e r).1)
    let a_g := fun n => a_f n - Section4.wpCoeffInt p (a_V hCirc) n
    ((1 < Section4.annulusNonconstWindowVal v (p * N) ρ a_g →
      ¬ ∃ h : V, ∀ n : ℤ, n ≠ 0 →
        v (a_f n - Section4.wpCoeffInt p (a_V h) n) * ((ρ ^ n : Γ₀ˣ) : Γ₀) ≤ 1) ∧
     (∀ {f_w hCirc_w r_w : F},
        f_w = Section4.wp p hCirc_w + a_g 0 + r_w → v r_w < 1 → ¬ InWP p (a_g 0) →
        ¬ InWP p f_w)) :=
  ⟨fun hCaseI => cor_4_12_annular_certificate_caseI b v ρ a_V e hdet hmax hwin_V hCaseI,
   fun hdecomp hr_lt hb₀ => cor_4_12_annular_certificate_caseII v hdecomp hr_lt hb₀⟩

end Gem5AnnularCertificate

/-! ## Gem 6: Unified Valuation & Galois Theorem for Perfect Henselian `E ⊆ F` -/

section Gem6UnifiedC1AndBaseA

/-- **Root-of-unity residue lift for ANY finite residue field `k_F` (Gem 6)**:
Let `(F, vF)` be a char-`p` Henselian valued field with **finite residue field** `ResField vF`,
and let `E ≤ F` be relatively algebraically closed in `F`. Then every unit `u ∈ 𝒪_F^×` is
congruent modulo `𝔪_F` to a root of unity `u₀ ∈ E` (`u₀^(|k_F| - 1) = 1`), giving `k_F = k_E`!
(Strengthens v5 `Section7.resField_eq_of_relAlgClosed_finite` by working directly for ANY
finite residue field `ResField vF`, unifying `prop:C1` and `lem:baseA`(2)!) -/
theorem resField_unit_lift_of_finite_relAlgClosed {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [CharP F p]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (vF : Valuation F Γ₀) [HenselianLocalRing (ValRing vF)]
    [Finite (ResField vF)]
    (E : Subfield F) (hC1 : IsRelAlgClosed E)
    (u : ValRing vF) (hu : vF (u : F) = 1) :
    ∃ u₀ : E, vF (u₀ : F) = 1 ∧ vF ((u : F) - (u₀ : F)) < 1 := by
  let _ : Fintype (ResField vF) := Fintype.ofFinite (ResField vF)
  have _ : CharP (ResField vF) p := charP_resField (p := p) vF
  let q : ℕ := Fintype.card (ResField vF)
  let n : ℕ := q - 1
  obtain ⟨d, _, hq_eq⟩ := FiniteField.card (ResField vF) p
  have hp_dvd_q : p ∣ q := by
    rw [show q = Fintype.card (ResField vF) from rfl, hq_eq]
    exact dvd_pow_self p d.ne_zero
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hn_pos : 0 < n := by omega
  have hpdvd : ¬ (p ∣ n) := by
    intro hdiv
    have h1 : p ∣ (q - n) := Nat.dvd_sub hp_dvd_q hdiv
    have hqn : q - n = 1 := by omega
    rw [hqn] at h1
    exact (Fact.out : p.Prime).not_dvd_one h1
  have hres_ne : resMap vF u ≠ 0 := (resMap_ne_zero_iff vF u).mpr hu
  have hres_pow : (resMap vF u) ^ n = 1 := FiniteField.pow_card_sub_one_eq_one (resMap vF u) hres_ne
  have hsub_lt : vF ((u : F) ^ n - 1) < 1 := by
    have h0 : resMap vF (u ^ n - 1) = 0 := by
      rw [map_sub, map_pow, map_one, hres_pow, sub_self]
    exact (resMap_eq_zero_iff vF (u ^ n - 1)).mp h0
  obtain ⟨w, ⟨hw_lt, hw_pow⟩, _⟩ := exists_unique_root_principalUnit (p := p) vF hpdvd hsub_lt
  have hw_val : vF w = 1 := by
    have h := val_eq_of_val_sub_lt vF (x := w) (y := 1) (by simpa [map_one] using hw_lt)
    simpa [map_one] using h
  have hw_ne : w ≠ 0 := fun h0 => by rw [h0, map_zero] at hw_val; exact zero_ne_one hw_val
  let u₀_val : F := (u : F) / w
  have hu₀_pow : u₀_val ^ n = 1 := by
    rw [div_pow, hw_pow]
    have hun_ne : (u : F) ^ n ≠ 0 := by
      intro h0
      have hu0 : (u : F) = 0 := eq_zero_of_pow_eq_zero h0
      rw [hu0, map_zero] at hu
      exact zero_ne_one hu
    exact div_self hun_ne
  have hu₀_alg : IsAlgebraic E u₀_val := by
    refine ⟨Polynomial.X ^ n - 1, ?_, ?_⟩
    · have hlt : (1 : Polynomial E).degree < (Polynomial.X ^ n : Polynomial E).degree := by
        rw [Polynomial.degree_one, Polynomial.degree_X_pow]
        exact_mod_cast hn_pos
      exact ((Polynomial.monic_X_pow n).sub_of_left hlt).ne_zero
    · simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_one, hu₀_pow, sub_self]
  have hu₀_mem : u₀_val ∈ E := hC1 u₀_val hu₀_alg
  refine ⟨⟨u₀_val, hu₀_mem⟩, ?_, ?_⟩
  · change vF ((u : F) / w) = 1
    rw [map_div₀, hu, hw_val, div_one]
  · change vF ((u : F) - (u : F) / w) < 1
    have hrew : (u : F) - (u : F) / w = (u : F) * (w - 1) / w := by field_simp [hw_ne]
    rw [hrew, map_div₀, map_mul, hu, one_mul, hw_val, div_one]
    exact hw_lt

/-- Residue field bijection `ResField (restrictVal vF E) ≃+* ResField vF` for any relatively
algebraically closed subfield `E ≤ F` of a char-`p` Henselian field with finite residue field. -/
theorem resField_bijective_of_finite_relAlgClosed {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [CharP F p]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (vF : Valuation F Γ₀) [HenselianLocalRing (ValRing vF)]
    [Finite (ResField vF)]
    (E : Subfield F) (hC1 : IsRelAlgClosed E) :
    Function.Bijective (resFieldMapOfExtends (restrictVal vF E) vF (fun _ => rfl)) := by
  refine ⟨RingHom.injective _, fun r => ?_⟩
  obtain ⟨u, rfl⟩ := resMap_surjective vF r
  by_cases hu : vF (u : F) = 1
  · obtain ⟨u₀, hu₀_val, hu_sub⟩ :=
      resField_unit_lift_of_finite_relAlgClosed (p := p) vF E hC1 u hu
    let u₀R : ValRing (restrictVal vF E) := ⟨u₀, by change vF (u₀ : F) ≤ 1; exact hu₀_val.le⟩
    refine ⟨resMap (restrictVal vF E) u₀R, ?_⟩
    have hmap : resFieldMapOfExtends (restrictVal vF E) vF (fun _ => rfl)
        (resMap (restrictVal vF E) u₀R) = resMap vF ⟨(u₀ : F), hu₀_val.le⟩ := rfl
    rw [hmap]
    symm
    rw [← sub_eq_zero, ← map_sub]
    exact (resMap_eq_zero_iff vF _).mpr hu_sub
  · have hlt : vF (u : F) < 1 := lt_of_le_of_ne u.2 hu
    refine ⟨0, ?_⟩
    rw [map_zero, (resMap_eq_zero_iff vF u).mpr hlt]

/-- **Gem 6 — Unified Valuation & Galois Theorem (`perfectHenselian_relAlgClosed_val_galois`,
v7 strengthened `prop:C1`)**:
Let `E ≤ F` be a perfect relatively algebraically closed subfield of a char-`p` Henselian valued
field `(F, vF)` with **finite residue field** `ResField vF`. Then:
1. `(E, vF|_E)` is Henselian (`(H1)`);
2. `k_E →+* k_F` is bijective (`k_F = k_E`);
3. `Γ_F / Γ_E` is torsion-free (`∀ x ∈ F, n ≠ 0, a ∈ E, vF(x)^n = vF(a) → ∃ b ∈ E, vF(x) = vF(b)`);
4. For ANY ambient field `Ω` containing `F` as an `E`-intermediate field `L` and ANY finite Galois
   extension `M / E` inside `Ω` with `M ⊔ L = ⊤` and `M ⊓ L = ⊥` (linear disjointness from `F ∩ Ē = E`),
   `Gal(M L / L) ≃* Gal(M / E)` AND `(A' L) ∩ M = A'` for every intermediate field `A' ≤ M`! -/
theorem perfectHenselian_relAlgClosed_val_galois {p : ℕ} [Fact p.Prime]
    {F : Type u} [Field F] [CharP F p]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (vF : Valuation F Γ₀) [HenselianLocalRing (ValRing vF)]
    [Finite (ResField vF)]
    (E : Subfield F) [PerfectField E] (hC1 : IsRelAlgClosed E) :
    HenselianLocalRing (ValRing (restrictVal vF E)) ∧
    Function.Bijective (resFieldMapOfExtends (restrictVal vF E) vF (fun _ => rfl)) ∧
    (∀ {x : F} {n : ℕ}, n ≠ 0 → ∀ {a : E}, vF x ^ n = vF (a : F) → ∃ b : E, vF x = vF (b : F)) ∧
    (∀ {Ω : Type u} [Field Ω] [Algebra E Ω]
        (M L : IntermediateField E Ω) [IsGalois E M] [FiniteDimensional E M]
        [FiniteDimensional L Ω] [IsGalois L Ω],
        M ⊔ L = ⊤ → M ⊓ L = ⊥ →
        Nonempty ((Ω ≃ₐ[L] Ω) ≃* (M ≃ₐ[E] M)) ∧
        ∀ (A' : IntermediateField E M) (x : M),
          (x : Ω) ∈ A'.map (IsScalarTower.toAlgHom E M Ω) ⊔ L → x ∈ A') := by
  refine ⟨henselian_of_relAlgClosed vF E hC1,
    resField_bijective_of_finite_relAlgClosed (p := p) vF E hC1,
    fun {x n} hn {a} ha => valueGroup_torsionFree_of_resField_eq (p := p) vF E hC1
      (resField_unit_lift_of_finite_relAlgClosed (p := p) vF E hC1) hn ha,
    fun M L _ _ _ _ hsup hinf =>
      ⟨⟨galois_compositum_equiv M L hsup hinf⟩, compositum_inter_eq M L hsup hinf⟩⟩

/-- **1-Line Corollary 6a (`prop_2_5_C1_of_unified`)**:
Recovers v5 Proposition 2.5 (`(C1)`) for `K₁ ≤ K₂` with `k_{K₂} = 𝔽_p` immediately from
`perfectHenselian_relAlgClosed_val_galois` (since `∀ r, r^p = r` implies `Finite (ResField v₂)`). -/
theorem prop_2_5_C1_of_unified {p : ℕ} [Fact p.Prime]
    {K₂ : Type u} [Field K₂] [CharP K₂ p]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v₂ : Valuation K₂ Γ₀) [HenselianLocalRing (ValRing v₂)]
    (hFp : ∀ r : ResField v₂, r ^ p = r)
    (K₁ : Subfield K₂) [PerfectField K₁] (hC1 : IsRelAlgClosed K₁) :
    HenselianLocalRing (ValRing (restrictVal v₂ K₁)) ∧
    Function.Bijective (resFieldMapOfExtends (restrictVal v₂ K₁) v₂ (fun _ => rfl)) ∧
    (∀ {x : K₂} {n : ℕ}, n ≠ 0 → ∀ {a : K₁}, v₂ x ^ n = v₂ (a : K₂) → ∃ b : K₁, v₂ x = v₂ (b : K₂)) := by
  have _ : Finite (ResField v₂) := Section7.finite_of_forall_pow_eq_self (p := p) hFp
  have h := perfectHenselian_relAlgClosed_val_galois (p := p) v₂ K₁ hC1
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **2-Line Corollary 6b (`lemma_7_1_baseA_of_unified`)**:
Recovers ALL FOUR parts of Lemma 7.1 (`lem:baseA`(1)–(4)) for any finite extension `A' / A`
with `E = A' K₂` finite over `K₂` (`k_{K₂} = 𝔽_p`), directly from
`perfectHenselian_relAlgClosed_val_galois`! -/
theorem lemma_7_1_baseA_of_unified {p : ℕ} [Fact p.Prime]
    {K₂ E : Type u} [Field K₂] [Field E] [CharP E p] [Algebra K₂ E] [Module.Finite K₂ E]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (v₂ : Valuation K₂ Γ₀) (vE : Valuation E Γ₀) [HenselianLocalRing (ValRing vE)]
    (hext : ∀ x : K₂, vE (algebraMap K₂ E x) = v₂ x)
    (hFp : ∀ r : ResField v₂, r ^ p = r)
    (A : Subfield E) [PerfectField A]
    (M L : IntermediateField A E) [IsGalois A M] [FiniteDimensional A M]
    [FiniteDimensional L E] [IsGalois L E]
    (hsup : M ⊔ L = ⊤) (hinf : M ⊓ L = ⊥)
    (hC1_M : IsRelAlgClosed M.toSubfield) :
    -- (1) `A' L ∩ M = A'` for every `A' ≤ M`,
    (∀ (A' : IntermediateField A M) (x : M),
      (x : E) ∈ A'.map (IsScalarTower.toAlgHom A M E) ⊔ L → x ∈ A') ∧
    -- (2) `k_M ≃+* k_E` (`k_{A'K_2} = k_{A'}`),
    Function.Bijective (resFieldMapOfExtends (restrictVal vE M.toSubfield) vE (fun _ => rfl)) ∧
    -- (3) `Γ_E / Γ_M` torsion-free,
    (∀ {x : E} {n : ℕ}, n ≠ 0 → ∀ {a : M.toSubfield},
      vE x ^ n = vE (a : E) → ∃ b : M.toSubfield, vE x = vE (b : E)) ∧
    -- (4) `Gal(E / L) ≃* Gal(M / A)`.
    Nonempty ((E ≃ₐ[L] E) ≃* (M ≃ₐ[A] M)) := by
  have _ : Finite (ResField vE) := Section7.finite_resField_of_finite_ext (p := p) v₂ vE hext hFp
  have _ : CharP A p := charP_subfield (p := p) A
  have _ : CharP M p := charP_subfield (p := p) M.toSubfield
  have hPerfM : PerfectField M :=
    ExternalLit.FrattiniFibration.perfectField_of_finiteDimensional (p := p) A M
  have _ : PerfectField M.toSubfield := hPerfM
  have hU := perfectHenselian_relAlgClosed_val_galois (p := p) vE M.toSubfield hC1_M
  exact ⟨compositum_inter_eq M L hsup hinf, hU.2.1, hU.2.2.1,
    ⟨galois_compositum_equiv M L hsup hinf⟩⟩

end Gem6UnifiedC1AndBaseA

end MVLean.Research.PerfectHullMonograph.V7Compaction
