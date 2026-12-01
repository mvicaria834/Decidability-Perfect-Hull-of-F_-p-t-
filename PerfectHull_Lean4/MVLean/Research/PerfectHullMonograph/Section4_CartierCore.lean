/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Algebra.ValuedFields.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finsupp.Basic

/-!
# Section 4: Artin–Schreier Calculus, Cartier Invariance, Locking, and Cramer Projection

This module formalizes the 100% unconditional algebraic and valuation-theoretic core of Section 4
of *"Artin–Schreier non-covering in families and the model theory of the perfect hull of
`𝔽_p((t))`"* directly in Lean 4.36.0 + Mathlib4 with **zero `sorry`** and **zero custom axioms**.

## Main Results
* **Lemma 4.1 (`lem:formal`)** — Formal two-sided Artin–Schreier uniqueness over any char-`p` ring:
  - `formal_as_unique_nat`, `formal_as_diff_nat`, `formal_as_exact_nat` (`ℕ`-indexed series)
  - `formal_as_unique_int`, `formal_as_diff_int`, `formal_as_exact_int` (`ℤ`-indexed series)
* **Lemma 4.2 (`lem:Pi`)** — Abstract Cartier operator structure `CartierData` on `K(C)`:
  - `CartierData.cartier_decomp`: `h = ∑ i < p, (P i h)^p * x^i`
  - `CartierData.P_add`, `CartierData.P_smul_pow`, `CartierData.P0_pow`,
    `CartierData.Pi_pow_eq_zero`, and scaling invariance `CartierData.P0_scale_invariance`
* **Lemma 4.3 (`lem:recursion`)** — Exact Cartier–Artin–Schreier recursion:
  - `cartierIterU_succ`: `u_{n+1} = P_0(u_n)`
  - `cartierIterU_eq_iterate`: `u_n = P_0^[n + 1] f`
  - `cartierIterF_eq_sub_wp`: `f_n = f - ℘(U_n)` with `U_n = ∑_{k < n} u_k`
* **Lemma 4.4 (`lem:P0inv`, Crown Jewel)** — Invariance of `L(H)` under `P_0`:
  - `int_cartier_bound_iff`, `int_cartier_local_term`, `int_cartier_pole_ineq`
  - `CurveDivisorData.cartierDivisor_ge_D0`, `CurveDivisorData.cartierDivisor_nonneg`
  - `CurveDivisorData.P0_mapsTo_riemannRoch_H`: `P_0(L(H)) ⊆ L(H)` for `H = D_0 + div(dx) + 2 D_x`
  - `CurveDivisorData.mem_riemannRoch_H_iff_omega` and `deg_cartierDivisor`
  - `CurveDivisorData.cartierIterU_mem_H`, `CurveDivisorData.cartierCumU_mem_H`,
    `CurveDivisorData.cartierIterF_mem_pH`
* **Lemma 4.5 (`lem:nocancel`)** — No-cancellation / Cartier orthogonality:
  - `val_cartier_sum_eq_sup`: `v_η(∑ g_i^p x^i) = sup_i v_η(g_i)^p` for separating reduction `ξ`
  - `diff_cartier_sum_eq_zero_iff`: differential characterization of locked reductions (Def 4.6)
* **Lemma 4.7 (`lem:dichotomy`)** — Absorbing states and geometric contraction:
  - `cartierIterF_le_one_of_le_one`, `cartierIterF_locked_of_locked`, `cartierIterF_dichotomy`,
    `cartierIterF_contraction_iterate` (arbitrary rank)
  - `dichotomy_real`, `contraction_real_iterate`: exact real `M_{n+1} ≤ M_n / p` and `M_n ≤ M_0 / p^n`
* **Lemma 4.8 (`lem:locknosplit`)** — Locked functions split on no pole-free residue disc:
  - `locked_pow_coeff_growth`, `exists_not_dvd_of_deriv_ne_zero`
  - `locknosplit_of_attained_gauss_norm` (arbitrary rank), `locknosplit_of_bounded_rankOne`,
    `locknosplit_of_analytic_openDisc` (full open-disc analyticity in rank 1)
* **Lemma 4.11 (`lem:cramer`)** — Weighted Cramer-minor projection isometry over any valued field:
  - `cramer_eval_identity`, `cramer_weighted_isometry`, `cramer_varpi_weighted_isometry`,
    `cramer_unweighted_isometry`, `exists_cramer_maximizer_of_injective`,
    `cramerProj`, `cramerProj_eval`, `cramerProj_self`, `cramerProj_isometry`
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph.Section4

open MVLean.Algebra.ValuedFields

universe u v w

/-! ### Prelude: Artin–Schreier Operator and General Valuation Utilities -/

/-- The Artin–Schreier operator `℘(y) = y^p - y`. -/
def wp (p : ℕ) {R : Type*} [CommRing R] (y : R) : R :=
  y ^ p - y

section PreludeCharP

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]

omit [CharP R p] in
@[simp]
theorem wp_zero : wp p (0 : R) = 0 := by
  simp [wp, zero_pow hp.out.ne_zero]

theorem wp_add (x y : R) : wp p (x + y) = wp p x + wp p y := by
  simp only [wp, add_pow_char]
  ring

theorem wp_sub (x y : R) : wp p (x - y) = wp p x - wp p y := by
  simp only [wp, sub_pow_char]
  ring

theorem neg_pow_char (x : R) : (-x) ^ p = -(x ^ p) := by
  have h := sub_pow_char (0 : R) x (p := p)
  simpa [zero_pow hp.out.ne_zero] using h

theorem sum_pow_char {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.out.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

theorem natCast_pow_char (n : ℕ) : (n : R) ^ p = (n : R) := by
  induction n with
  | zero => simp [zero_pow hp.out.ne_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_pow_char, one_pow, ih]

end PreludeCharP

section PreludeValuation

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

lemma val_sum_le_of_forall (v : Valuation K Γ₀) {ι : Type*} (s : Finset ι) (f : ι → K)
    {B : Γ₀} (hB : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Valuation.map_zero]
    exact zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · exact hB a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hB i (Finset.mem_insert_of_mem hi)

lemma val_sum_lt_of_forall (v : Valuation K Γ₀) {ι : Type*} (s : Finset ι) (f : ι → K)
    {B : Γ₀} (hB0 : 0 < B) (hB : ∀ i ∈ s, v (f i) < B) :
    v (∑ i ∈ s, f i) < B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Valuation.map_zero]
    exact hB0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
    · exact hB a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hB i (Finset.mem_insert_of_mem hi)

lemma pow_lt_pow_of_lt_g0 {a b : Γ₀} (hab : a < b) : ∀ {k : ℕ}, k ≠ 0 → a ^ k < b ^ k := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  clear hk
  have hb0 : 0 < b := lt_of_le_of_lt zero_le hab
  induction m with
  | zero => simpa using hab
  | succ m ih =>
    by_cases ha0 : a = 0
    · subst ha0
      rw [zero_pow (Nat.succ_ne_zero _)]
      exact pow_pos hb0 _
    · have ha_pos : 0 < a := lt_of_le_of_ne zero_le (Ne.symm ha0)
      rw [show (m + 1).succ = (m + 1) + 1 from rfl, pow_succ a (m + 1), pow_succ b (m + 1)]
      have h1 : a ^ (m + 1) * a < b ^ (m + 1) * a := mul_lt_mul_of_pos_right ih ha_pos
      have h2 : b ^ (m + 1) * a < b ^ (m + 1) * b :=
        mul_lt_mul_of_pos_left hab (pow_pos hb0 _)
      exact h1.trans h2

lemma le_of_pow_le_pow_g0 {a b : Γ₀} {k : ℕ} (hk : k ≠ 0) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge h (pow_lt_pow_of_lt_g0 hlt hk)

lemma lt_of_pow_lt_pow_g0 {a b : Γ₀} {k : ℕ} (h : a ^ k < b ^ k) : a < b := by
  by_contra hle
  push Not at hle
  exact not_lt_of_ge (pow_le_pow_left' hle k) h

lemma pow_le_one_iff_le_one_g0 {a : Γ₀} {k : ℕ} (hk : k ≠ 0) : a ^ k ≤ 1 ↔ a ≤ 1 :=
  ⟨fun h => le_of_pow_le_pow_g0 hk (by simpa using h), fun h => pow_le_one' h k⟩

lemma one_lt_pow_of_one_lt_g0 {a : Γ₀} (ha : 1 < a) {k : ℕ} (hk : k ≠ 0) : 1 < a ^ k := by
  simpa using pow_lt_pow_of_lt_g0 ha hk

lemma pow_lt_pow_right_of_one_lt_g0 {a : Γ₀} (ha : 1 < a) {m n : ℕ} (hmn : m < n) :
    a ^ m < a ^ n := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  rw [show m + d + 1 = m + (d + 1) by omega, pow_add]
  have h1 : 1 < a ^ (d + 1) := one_lt_pow_of_one_lt_g0 ha (Nat.succ_ne_zero d)
  simpa using mul_lt_mul_of_pos_left h1 (pow_pos ha0 m)

lemma val_intUnits_eq_one (v : Valuation K Γ₀) (s : ℤˣ) : v ((s : ℤ) : K) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · simp

/-- Supremum of `f` over a finset in `Γ₀`, defaulting to `0` on the empty finset. -/
def supZero {ι : Type*} (s : Finset ι) (f : ι → Γ₀) : Γ₀ :=
  s.fold max 0 f

lemma le_supZero {ι : Type*} {s : Finset ι} {f : ι → Γ₀} {i : ι} (hi : i ∈ s) :
    f i ≤ supZero s f := by
  classical
  induction s using Finset.induction_on with
  | empty => cases hi
  | insert a s ha ih =>
    simp only [supZero, Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact le_max_left _ _
    · exact (ih his).trans (le_max_right _ _)

lemma supZero_le {ι : Type*} {s : Finset ι} {f : ι → Γ₀} {B : Γ₀}
    (hB : ∀ i ∈ s, f i ≤ B) : supZero s f ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [supZero, Finset.fold_empty]
    exact zero_le
  | insert a s ha ih =>
    simp only [supZero, Finset.fold_insert ha]
    refine max_le (hB a (Finset.mem_insert_self a s)) ?_
    exact ih fun i hi => hB i (Finset.mem_insert_of_mem hi)

lemma supZero_mono {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) (f : ι → Γ₀) :
    supZero s f ≤ supZero t f :=
  supZero_le fun _ hi => le_supZero (hst hi)

lemma supZero_eq_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → Γ₀) :
    supZero s f = s.sup' hs f := by
  refine le_antisymm ?_ ?_
  · exact supZero_le fun i hi => Finset.le_sup' f hi
  · exact Finset.sup'_le hs f fun i hi => le_supZero hi

lemma mul_supZero {ι : Type*} (s : Finset ι) (c : Γ₀) (f : ι → Γ₀) :
    c * supZero s f = supZero s (fun i => c * f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supZero]
  | insert a s ha ih =>
    simp only [supZero, Finset.fold_insert ha] at ih ⊢
    rcases le_total (f a) (s.fold max 0 f) with h | h
    · have h' : c * f a ≤ s.fold max 0 (fun i => c * f i) := by
        rw [← ih]
        exact mul_le_mul' le_rfl h
      rw [max_eq_right h, ih, max_eq_right h']
    · have h' : s.fold max 0 (fun i => c * f i) ≤ c * f a := by
        rw [← ih]
        exact mul_le_mul' le_rfl h
      rw [max_eq_left h, max_eq_left h']

lemma supZero_image {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (e : ι → κ) (f : κ → Γ₀) :
    supZero (s.image e) f = supZero s (fun i => f (e i)) := by
  refine le_antisymm ?_ ?_
  · refine supZero_le (f := f) fun k hk => ?_
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    exact le_supZero (f := fun i => f (e i)) hi
  · exact supZero_le (f := fun i => f (e i)) fun i hi =>
      le_supZero (f := f) (Finset.mem_image_of_mem e hi)

end PreludeValuation

/-! ## Section 4.1: Lemma 4.1 (`lem:formal`) — Formal Two-Sided Artin–Schreier Uniqueness -/

section Lemma41FormalUniqueness

variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R] [CharP R p]

/-- Coefficient of `Z^n` in `y^p = ∑ y_k^p Z^{pk}` for an `ℕ`-indexed formal series `y`. -/
def frobCoeffNat (p : ℕ) {R : Type*} [CommRing R] (y : ℕ → R) (n : ℕ) : R :=
  if p ∣ n then (y (n / p)) ^ p else 0

/-- Coefficient of `Z^n` in `y^p - y` for an `ℕ`-indexed formal series `y`. -/
def wpCoeffNat (p : ℕ) {R : Type*} [CommRing R] (y : ℕ → R) (n : ℕ) : R :=
  frobCoeffNat p y n - y n

/-- Explicit bottom-up formula `Y_n(f) = - ∑_{s=0}^{v_p(n)} a_{n/p^s}^{p^s}` for `n : ℕ`. -/
def formalASNat (p : ℕ) {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) : R :=
  - ∑ s ∈ Finset.range (n.factorization p + 1), (a (n / p ^ s)) ^ (p ^ s)

private lemma nat_factorization_div_prime {n : ℕ} (hn : n ≠ 0) (hdvd : p ∣ n) :
    (n / p).factorization p + 1 = n.factorization p := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hm0 : n / p ≠ 0 := by
    intro h0
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
    rw [h0, mul_zero] at hmul
    exact hn hmul.symm
  have hmul : n = p * (n / p) := (Nat.mul_div_cancel' hdvd).symm
  conv_rhs => rw [hmul]
  rw [Nat.factorization_mul hp0 hm0, Finsupp.add_apply, hp.out.factorization_self]
  omega

/-- **Lemma 4.1 (`lem:formal`, `ℕ`-indexed):**
Over any characteristic-`p` ring `R`, if `(y^p - y)_n = a_n - r_n` for all `n ≥ 1`, then
`y_n = - ∑_{s=0}^{v_p(n)} (a_{n/p^s} - r_{n/p^s})^{p^s}` for every `n ≠ 0`. -/
theorem formal_as_unique_nat {y a r : ℕ → R}
    (heq : ∀ n : ℕ, n ≠ 0 → wpCoeffNat p y n = a n - r n) :
    ∀ n : ℕ, n ≠ 0 →
      y n = - ∑ s ∈ Finset.range (n.factorization p + 1),
        (a (n / p ^ s) - r (n / p ^ s)) ^ (p ^ s) := by
  have hmain : ∀ k n : ℕ, n ≠ 0 → n.factorization p = k →
      y n = - ∑ s ∈ Finset.range (k + 1), (a (n / p ^ s) - r (n / p ^ s)) ^ (p ^ s) := by
    intro k
    induction k with
    | zero =>
      intro n hn hk
      have hndvd : ¬ p ∣ n := by
        intro hdvd
        have hpos : 0 < n.factorization p := by
          have := nat_factorization_div_prime (p := p) hn hdvd
          omega
        omega
      have h0 := heq n hn
      simp only [wpCoeffNat, frobCoeffNat, hndvd, ↓reduceIte, zero_sub] at h0
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, Nat.div_one, pow_one]
      have hy : y n = -(a n - r n) := by
        have := congrArg Neg.neg h0
        simpa using this
      exact hy
    | succ k ih =>
      intro n hn hk
      have hdvd : p ∣ n := by
        have hord := Nat.ordProj_dvd n p
        rw [hk] at hord
        exact (dvd_pow_self p (Nat.succ_ne_zero k)).trans hord
      have hm0 : n / p ≠ 0 := by
        intro h0
        have hmul := Nat.mul_div_cancel' hdvd
        rw [h0, mul_zero] at hmul
        exact hn hmul.symm
      have hmk : (n / p).factorization p = k := by
        have := nat_factorization_div_prime (p := p) hn hdvd
        omega
      have h0 := heq n hn
      simp only [wpCoeffNat, frobCoeffNat, hdvd, ↓reduceIte] at h0
      have hyn : y n = (y (n / p)) ^ p - (a n - r n) := by
        calc y n = (y (n / p)) ^ p - ((y (n / p)) ^ p - y n) := by ring
          _ = (y (n / p)) ^ p - (a n - r n) := by rw [h0]
      rw [hyn, ih (n / p) hm0 hmk, neg_pow_char, sum_pow_char]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one, pow_one]
      have hsum :
          ∑ s ∈ Finset.range (k + 1),
              ((a (n / p / p ^ s) - r (n / p / p ^ s)) ^ p ^ s) ^ p =
            ∑ s ∈ Finset.range (k + 1),
              (a (n / p ^ (s + 1)) - r (n / p ^ (s + 1))) ^ p ^ (s + 1) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← pow_mul, ← pow_succ, Nat.div_div_eq_div_mul, ← pow_succ']
      rw [hsum]
      ring
  intro n hn
  exact hmain (n.factorization p) n hn rfl

/-- **Lemma 4.1 (`lem:formal`, error identity, `ℕ`-indexed):**
`y_n - Y_n(f) = ∑_{s=0}^{v_p(n)} r_{n/p^s}^{p^s}` for every `n ≠ 0`. -/
theorem formal_as_diff_nat {y a r : ℕ → R}
    (heq : ∀ n : ℕ, n ≠ 0 → wpCoeffNat p y n = a n - r n) :
    ∀ n : ℕ, n ≠ 0 →
      y n - formalASNat p a n =
        ∑ s ∈ Finset.range (n.factorization p + 1), (r (n / p ^ s)) ^ (p ^ s) := by
  intro n hn
  rw [formal_as_unique_nat heq n hn, formalASNat]
  have hsub :
      ∑ s ∈ Finset.range (n.factorization p + 1), (a (n / p ^ s) - r (n / p ^ s)) ^ (p ^ s) =
        ∑ s ∈ Finset.range (n.factorization p + 1), (a (n / p ^ s)) ^ (p ^ s) -
          ∑ s ∈ Finset.range (n.factorization p + 1), (r (n / p ^ s)) ^ (p ^ s) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact sub_pow_char_pow (a (n / p ^ s)) (r (n / p ^ s)) s
  rw [hsub]
  ring

/-- **Lemma 4.1 (exact solution, `ℕ`-indexed):**
If `y^p - y = f` coefficientwise on `n ≥ 1`, then `y_n = Y_n(f)` for all `n ≠ 0`. -/
theorem formal_as_exact_nat {y a : ℕ → R}
    (heq : ∀ n : ℕ, n ≠ 0 → wpCoeffNat p y n = a n) :
    ∀ n : ℕ, n ≠ 0 → y n = formalASNat p a n := by
  intro n hn
  have h := formal_as_diff_nat (y := y) (a := a) (r := fun _ => (0 : R))
    (fun m hm => by rw [sub_zero]; exact heq m hm) n hn
  have h0 : ∑ s ∈ Finset.range (n.factorization p + 1), (0 : R) ^ (p ^ s) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    exact zero_pow (pow_ne_zero s hp.out.ne_zero)
  rw [h0] at h
  exact sub_eq_zero.mp h

omit hp [CharP R p] in
/-- For a prime-to-`p` index `n`, `wpCoeffNat p y n = a n` immediately gives `y n = -a n`. -/
theorem formal_as_not_dvd_nat {y a : ℕ → R} {n : ℕ}
    (heq : wpCoeffNat p y n = a n) (hndvd : ¬ p ∣ n) : y n = -a n := by
  simp only [wpCoeffNat, frobCoeffNat, hndvd, ↓reduceIte, zero_sub] at heq
  have := congrArg Neg.neg heq
  simpa using this

/-- Coefficient of `Z^n` in `y^p = ∑ y_k^p Z^{pk}` for a two-sided `ℤ`-indexed formal series `y`. -/
def frobCoeffInt (p : ℕ) {R : Type*} [CommRing R] (y : ℤ → R) (n : ℤ) : R :=
  if (p : ℤ) ∣ n then (y (n / (p : ℤ))) ^ p else 0

/-- Coefficient of `Z^n` in `y^p - y` for a two-sided `ℤ`-indexed formal series `y`. -/
def wpCoeffInt (p : ℕ) {R : Type*} [CommRing R] (y : ℤ → R) (n : ℤ) : R :=
  frobCoeffInt p y n - y n

/-- The `p`-adic valuation `v_p(n)` of a nonzero integer `n : ℤ`. -/
def vpInt (p : ℕ) (n : ℤ) : ℕ :=
  n.natAbs.factorization p

/-- Explicit bottom-up formula `Y_n(f) = - ∑_{s=0}^{v_p(n)} a_{n/p^s}^{p^s}` for `n : ℤ`. -/
def formalASInt (p : ℕ) {R : Type*} [CommRing R] (a : ℤ → R) (n : ℤ) : R :=
  - ∑ s ∈ Finset.range (vpInt p n + 1), (a (n / (p : ℤ) ^ s)) ^ (p ^ s)

omit hp in
private lemma int_dvd_iff_natAbs_dvd {n : ℤ} : (p : ℤ) ∣ n ↔ p ∣ n.natAbs :=
  Int.natCast_dvd

private lemma int_vp_div_prime {n : ℤ} (hn : n ≠ 0) (hdvd : (p : ℤ) ∣ n) :
    vpInt p (n / (p : ℤ)) + 1 = vpInt p n := by
  have hdvd_nat : p ∣ n.natAbs := int_dvd_iff_natAbs_dvd.mp hdvd
  have hn_nat : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hmul : (n / (p : ℤ)) * (p : ℤ) = n := Int.ediv_mul_cancel hdvd
  have habs : (n / (p : ℤ)).natAbs * p = n.natAbs := by
    have := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul] using this
  have hdiv_abs : (n / (p : ℤ)).natAbs = n.natAbs / p := by
    calc (n / (p : ℤ)).natAbs = ((n / (p : ℤ)).natAbs * p) / p :=
          (Nat.mul_div_cancel _ hp.out.pos).symm
      _ = n.natAbs / p := by rw [habs]
  simp only [vpInt, hdiv_abs]
  exact nat_factorization_div_prime (p := p) hn_nat hdvd_nat

private lemma int_ediv_div_pow_eq {n : ℤ} {s : ℕ} (hs : s + 1 ≤ vpInt p n) :
    (n / (p : ℤ)) / (p : ℤ) ^ s = n / (p : ℤ) ^ (s + 1) := by
  have hdvd_nat : p ^ (s + 1) ∣ n.natAbs :=
    (Nat.pow_dvd_pow p hs).trans (Nat.ordProj_dvd n.natAbs p)
  have hdvd_int : (p : ℤ) ^ (s + 1) ∣ n := by
    rw [← Nat.cast_pow]
    exact Int.natCast_dvd.mpr hdvd_nat
  obtain ⟨q, hq⟩ := hdvd_int
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hps_ne : (p : ℤ) ^ s ≠ 0 := pow_ne_zero s hp_ne
  have hps1_ne : (p : ℤ) ^ (s + 1) ≠ 0 := pow_ne_zero (s + 1) hp_ne
  have hq' : n = (p : ℤ) * ((p : ℤ) ^ s * q) := by
    rw [hq, pow_succ', mul_assoc]
  have h1 : n / (p : ℤ) = (p : ℤ) ^ s * q := by
    rw [hq', Int.mul_ediv_cancel_left _ hp_ne]
  have h2 : n / (p : ℤ) ^ (s + 1) = q := by
    rw [hq, Int.mul_ediv_cancel_left _ hps1_ne]
  rw [h1, h2, Int.mul_ediv_cancel_left _ hps_ne]

/-- **Lemma 4.1 (`lem:formal`, two-sided `ℤ`-indexed):**
Over any characteristic-`p` ring `R`, if `(y^p - y)_n = a_n - r_n` for all `n ∈ ℤ \ {0}`, then
`y_n = - ∑_{s=0}^{v_p(n)} (a_{n/p^s} - r_{n/p^s})^{p^s}` for every `n ≠ 0`. -/
theorem formal_as_unique_int {y a r : ℤ → R}
    (heq : ∀ n : ℤ, n ≠ 0 → wpCoeffInt p y n = a n - r n) :
    ∀ n : ℤ, n ≠ 0 →
      y n = - ∑ s ∈ Finset.range (vpInt p n + 1),
        (a (n / (p : ℤ) ^ s) - r (n / (p : ℤ) ^ s)) ^ (p ^ s) := by
  have hmain : ∀ k : ℕ, ∀ n : ℤ, n ≠ 0 → vpInt p n = k →
      y n = - ∑ s ∈ Finset.range (k + 1),
        (a (n / (p : ℤ) ^ s) - r (n / (p : ℤ) ^ s)) ^ (p ^ s) := by
    intro k
    induction k with
    | zero =>
      intro n hn hk
      have hndvd : ¬ (p : ℤ) ∣ n := by
        intro hdvd
        have := int_vp_div_prime (p := p) hn hdvd
        omega
      have h0 := heq n hn
      simp only [wpCoeffInt, frobCoeffInt, hndvd, ↓reduceIte, zero_sub] at h0
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, Int.ediv_one, pow_one]
      have hy : y n = -(a n - r n) := by
        have := congrArg Neg.neg h0
        simpa using this
      exact hy
    | succ k ih =>
      intro n hn hk
      have hdvd_nat : p ∣ n.natAbs := by
        have hord := Nat.ordProj_dvd n.natAbs p
        rw [show n.natAbs.factorization p = k + 1 from hk] at hord
        exact (dvd_pow_self p (Nat.succ_ne_zero k)).trans hord
      have hdvd : (p : ℤ) ∣ n := int_dvd_iff_natAbs_dvd.mpr hdvd_nat
      have hm0 : n / (p : ℤ) ≠ 0 := by
        intro h0
        have hmul := Int.ediv_mul_cancel hdvd
        rw [h0, zero_mul] at hmul
        exact hn hmul.symm
      have hmk : vpInt p (n / (p : ℤ)) = k := by
        have := int_vp_div_prime (p := p) hn hdvd
        omega
      have h0 := heq n hn
      simp only [wpCoeffInt, frobCoeffInt, hdvd, ↓reduceIte] at h0
      have hyn : y n = (y (n / (p : ℤ))) ^ p - (a n - r n) := by
        calc y n = (y (n / (p : ℤ))) ^ p - ((y (n / (p : ℤ))) ^ p - y n) := by ring
          _ = (y (n / (p : ℤ))) ^ p - (a n - r n) := by rw [h0]
      rw [hyn, ih (n / (p : ℤ)) hm0 hmk, neg_pow_char, sum_pow_char]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [pow_zero, Int.ediv_one, pow_one]
      have hsum :
          ∑ s ∈ Finset.range (k + 1),
              ((a ((n / (p : ℤ)) / (p : ℤ) ^ s) - r ((n / (p : ℤ)) / (p : ℤ) ^ s)) ^ p ^ s) ^ p =
            ∑ s ∈ Finset.range (k + 1),
              (a (n / (p : ℤ) ^ (s + 1)) - r (n / (p : ℤ) ^ (s + 1))) ^ p ^ (s + 1) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs' : s + 1 ≤ vpInt p n := by
          have := Finset.mem_range.mp hs
          omega
        rw [← pow_mul, ← pow_succ, int_ediv_div_pow_eq (p := p) hs']
      rw [hsum]
      ring
  intro n hn
  exact hmain (vpInt p n) n hn rfl

/-- **Lemma 4.1 (`lem:formal`, two-sided error identity):**
`y_n - Y_n(f) = ∑_{s=0}^{v_p(n)} r_{n/p^s}^{p^s}` for every `n ∈ ℤ \ {0}`. -/
theorem formal_as_diff_int {y a r : ℤ → R}
    (heq : ∀ n : ℤ, n ≠ 0 → wpCoeffInt p y n = a n - r n) :
    ∀ n : ℤ, n ≠ 0 →
      y n - formalASInt p a n =
        ∑ s ∈ Finset.range (vpInt p n + 1), (r (n / (p : ℤ) ^ s)) ^ (p ^ s) := by
  intro n hn
  rw [formal_as_unique_int heq n hn, formalASInt]
  have hsub :
      ∑ s ∈ Finset.range (vpInt p n + 1),
          (a (n / (p : ℤ) ^ s) - r (n / (p : ℤ) ^ s)) ^ (p ^ s) =
        ∑ s ∈ Finset.range (vpInt p n + 1), (a (n / (p : ℤ) ^ s)) ^ (p ^ s) -
          ∑ s ∈ Finset.range (vpInt p n + 1), (r (n / (p : ℤ) ^ s)) ^ (p ^ s) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact sub_pow_char_pow (a (n / (p : ℤ) ^ s)) (r (n / (p : ℤ) ^ s)) s
  rw [hsub]
  ring

/-- **Lemma 4.1 (two-sided exact uniqueness):**
If `y^p - y = f` coefficientwise on `ℤ \ {0}`, then `y_n = Y_n(f)` for every `n ≠ 0`. -/
theorem formal_as_exact_int {y a : ℤ → R}
    (heq : ∀ n : ℤ, n ≠ 0 → wpCoeffInt p y n = a n) :
    ∀ n : ℤ, n ≠ 0 → y n = formalASInt p a n := by
  intro n hn
  have h := formal_as_diff_int (y := y) (a := a) (r := fun _ => (0 : R))
    (fun m hm => by rw [sub_zero]; exact heq m hm) n hn
  have h0 : ∑ s ∈ Finset.range (vpInt p n + 1), (0 : R) ^ (p ^ s) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    exact zero_pow (pow_ne_zero s hp.out.ne_zero)
  rw [h0] at h
  exact sub_eq_zero.mp h

end Lemma41FormalUniqueness

/-! ## Section 4.2: Lemma 4.2 (`lem:Pi`) — Abstract Cartier Operator Structure -/

/-- Abstract Cartier operator structure on a characteristic-`p` curve function field `F = K(C)`
with differential module `Ω = Ω^1_{K(C)/K}`, Cartier operator `C : Ω →+ Ω`, and a separating
element `x ∈ F` (so `dx` is an `F`-basis of `Ω` and `1, x, …, x^{p-1}` spans `F` over `F^p`). -/
structure CartierData (p : ℕ) [Fact p.Prime] (F : Type u) [Field F] [CharP F p] where
  Ω : Type u
  [instAddCommGroup : AddCommGroup Ω]
  [instModule : Module F Ω]
  d : F →+ Ω
  d_mul : ∀ a b : F, d (a * b) = a • d b + b • d a
  C : Ω →+ Ω
  C_smul_pow : ∀ (a : F) (ω : Ω), C (a ^ p • ω) = a • C ω
  C_d : ∀ a : F, C (d a) = 0
  C_pow_pred_d : ∀ a : F, C (a ^ (p - 1) • d a) = d a
  x : F
  dx_basis : ∀ ω : Ω, ∃! h : F, h • d x = ω
  pBasis_span : ∀ h : F, ∃ g : Fin p → F, h = ∑ i : Fin p, (g i) ^ p * x ^ (i : ℕ)

attribute [instance] CartierData.instAddCommGroup CartierData.instModule

namespace CartierData

variable {p : ℕ} [hp : Fact p.Prime] {F : Type u} [Field F] [CharP F p]
variable (D : CartierData p F)

/-- Division by `dx`: the unique `h ∈ F` such that `h • dx = ω`. -/
def divDx (ω : D.Ω) : F :=
  (D.dx_basis ω).choose

theorem divDx_spec (ω : D.Ω) : D.divDx ω • D.d D.x = ω :=
  (D.dx_basis ω).choose_spec.1

theorem divDx_unique {ω : D.Ω} {h : F} (hh : h • D.d D.x = ω) : D.divDx ω = h :=
  ((D.dx_basis ω).choose_spec.2 h hh).symm

@[simp]
theorem divDx_smul_dx (h : F) : D.divDx (h • D.d D.x) = h :=
  D.divDx_unique rfl

@[simp]
theorem divDx_zero : D.divDx 0 = 0 := by
  refine D.divDx_unique ?_
  simp

theorem divDx_add (ω₁ ω₂ : D.Ω) : D.divDx (ω₁ + ω₂) = D.divDx ω₁ + D.divDx ω₂ := by
  refine D.divDx_unique ?_
  rw [add_smul, D.divDx_spec, D.divDx_spec]

theorem divDx_smul (a : F) (ω : D.Ω) : D.divDx (a • ω) = a * D.divDx ω := by
  refine D.divDx_unique ?_
  rw [mul_smul, D.divDx_spec]

theorem divDx_eq_zero_iff (ω : D.Ω) : D.divDx ω = 0 ↔ ω = 0 := by
  constructor
  · intro h0
    rw [← D.divDx_spec ω, h0, zero_smul]
  · intro h0
    rw [h0, D.divDx_zero]

theorem d_one : D.d 1 = 0 := by
  have h := D.d_mul 1 1
  simp only [mul_one, one_smul] at h
  have h2 : D.d 1 + D.d 1 = D.d 1 + 0 := by
    rw [add_zero]
    exact h.symm
  exact add_left_cancel h2

theorem d_pow_succ (a : F) (k : ℕ) :
    D.d (a ^ (k + 1)) = ((k + 1 : ℕ) : F) • (a ^ k • D.d a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, D.d_mul, ih, smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1
    push_cast
    ring

theorem d_pow_char (a : F) : D.d (a ^ p) = 0 := by
  have h1 := D.d_pow_succ a (p - 1)
  rw [Nat.sub_add_cancel hp.out.pos, CharP.cast_eq_zero F p, zero_smul] at h1
  exact h1

theorem d_mul_pow_char (a b : F) : D.d (a ^ p * b) = a ^ p • D.d b := by
  rw [D.d_mul, D.d_pow_char, smul_zero, add_zero]

theorem C_x_pow_dx_of_not_dvd {m : ℕ} (hm : ¬ p ∣ m + 1) :
    D.C (D.x ^ m • D.d D.x) = 0 := by
  have hc_ne : ((m + 1 : ℕ) : F) ≠ 0 := by
    intro h0
    exact hm ((CharP.cast_eq_zero_iff F p (m + 1)).mp h0)
  have hc_pow : (((m + 1 : ℕ) : F)⁻¹) ^ p = ((m + 1 : ℕ) : F)⁻¹ := by
    rw [inv_pow, natCast_pow_char]
  have hrew : D.x ^ m • D.d D.x = (((m + 1 : ℕ) : F)⁻¹) ^ p • D.d (D.x ^ (m + 1)) := by
    rw [hc_pow, D.d_pow_succ, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  rw [hrew, D.C_smul_pow, D.C_d, smul_zero]

theorem C_x_pow_dx_of_dvd {m : ℕ} (hm : p ∣ m + 1) :
    D.C (D.x ^ m • D.d D.x) = D.x ^ ((m + 1) / p - 1) • D.d D.x := by
  have hpos : 0 < (m + 1) / p := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hm) hp.out.pos
  set r : ℕ := (m + 1) / p - 1
  have hr : r + 1 = (m + 1) / p := Nat.sub_add_cancel hpos
  have hm_eq : m = p * r + (p - 1) := by
    have hmul : p * (r + 1) = m + 1 := by
      rw [hr]
      exact Nat.mul_div_cancel' hm
    have hdist : p * r + p = m + 1 := by linarith
    have hp1 : 1 ≤ p := hp.out.pos
    omega
  have hrew : D.x ^ m • D.d D.x = (D.x ^ r) ^ p • (D.x ^ (p - 1) • D.d D.x) := by
    rw [hm_eq, pow_add, ← pow_mul, mul_comm r p, mul_smul]
  rw [hrew, D.C_smul_pow, D.C_pow_pred_d]

/-- The `i`-th Cartier coordinate operator `P_i(h) = C(h x^{p - 1 - i} dx) / dx`. -/
def P (i : Fin p) (h : F) : F :=
  D.divDx (D.C ((h * D.x ^ (p - 1 - (i : ℕ))) • D.d D.x))

/-- The leading Cartier operator `P_0(h) = C(h x^{p - 1} dx) / dx`. -/
def P0 (h : F) : F :=
  D.P ⟨0, hp.out.pos⟩ h

theorem P_add (i : Fin p) (h₁ h₂ : F) : D.P i (h₁ + h₂) = D.P i h₁ + D.P i h₂ := by
  simp only [P, add_mul, add_smul, map_add, D.divDx_add]

theorem P_zero (i : Fin p) : D.P i 0 = 0 := by
  simp only [P, zero_mul, zero_smul, map_zero, D.divDx_zero]

theorem P_neg (i : Fin p) (h : F) : D.P i (-h) = -D.P i h := by
  have h1 := D.P_add i h (-h)
  rw [add_neg_cancel, D.P_zero] at h1
  exact eq_neg_of_add_eq_zero_right h1.symm

theorem P_sub (i : Fin p) (h₁ h₂ : F) : D.P i (h₁ - h₂) = D.P i h₁ - D.P i h₂ := by
  rw [sub_eq_add_neg, D.P_add, D.P_neg, ← sub_eq_add_neg]

theorem P_smul_pow (i : Fin p) (a h : F) : D.P i (a ^ p * h) = a * D.P i h := by
  simp only [P, mul_assoc, mul_smul, D.C_smul_pow, D.divDx_smul]

theorem P_sum_pow_mul (g : Fin p → F) (i : Fin p) :
    D.P i (∑ j : Fin p, (g j) ^ p * D.x ^ (j : ℕ)) = g i := by
  unfold P
  have hexpand :
      ((∑ j : Fin p, (g j) ^ p * D.x ^ (j : ℕ)) * D.x ^ (p - 1 - (i : ℕ))) • D.d D.x =
        ∑ j : Fin p, (g j) ^ p • (D.x ^ ((j : ℕ) + (p - 1 - (i : ℕ))) • D.d D.x) := by
    rw [Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, mul_smul]
  rw [hexpand, map_sum]
  have hCsum :
      ∑ j : Fin p, D.C ((g j) ^ p • (D.x ^ ((j : ℕ) + (p - 1 - (i : ℕ))) • D.d D.x)) =
        g i • D.d D.x := by
    rw [Finset.sum_eq_single i]
    · rw [D.C_smul_pow]
      have hm : (i : ℕ) + (p - 1 - (i : ℕ)) = p - 1 := by omega
      rw [hm, D.C_pow_pred_d]
    · intro j _ hji
      rw [D.C_smul_pow]
      have hndvd : ¬ p ∣ ((j : ℕ) + (p - 1 - (i : ℕ)) + 1) := by
        intro hdvd
        obtain ⟨q, hq⟩ := hdvd
        have hlt_i : (i : ℕ) < p := i.isLt
        have hlt_j : (j : ℕ) < p := j.isLt
        have hsum_eq : (j : ℕ) + (p - 1 - (i : ℕ)) + 1 = (j : ℕ) + p - (i : ℕ) := by omega
        rw [hsum_eq] at hq
        have hne_ij : (j : ℕ) ≠ (i : ℕ) := fun h => hji (Fin.ext h)
        rcases lt_or_gt_of_ne hne_ij with hlt | hgt
        · have hpos : 0 < (j : ℕ) + p - (i : ℕ) := by omega
          have hltp : (j : ℕ) + p - (i : ℕ) < p := by omega
          rcases q with _ | q
          · omega
          · nlinarith
        · have hgtp : p < (j : ℕ) + p - (i : ℕ) := by omega
          have hlt2p : (j : ℕ) + p - (i : ℕ) < 2 * p := by omega
          rcases q with _ | _ | q
          · omega
          · omega
          · nlinarith
      rw [D.C_x_pow_dx_of_not_dvd hndvd, smul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hCsum, D.divDx_smul_dx]

/-- **Lemma 4.2 (`lem:Pi`, decomposition):**
Every `h ∈ K(C)` admits the canonical Cartier expansion `h = ∑_{i=0}^{p-1} P_i(h)^p x^i`. -/
theorem cartier_decomp (h : F) :
    h = ∑ i : Fin p, (D.P i h) ^ p * D.x ^ (i : ℕ) := by
  obtain ⟨g, hg⟩ := D.pBasis_span h
  have hP : ∀ i : Fin p, D.P i h = g i := fun i => by
    rw [hg, D.P_sum_pow_mul]
  simpa only [hP] using hg

/-- Uniqueness of Cartier `p`-basis coordinates (`1, x, …, x^{p-1}` are linearly independent over
`K(C)^p`). -/
theorem pBasis_unique {g₁ g₂ : Fin p → F}
    (heq : ∑ i : Fin p, (g₁ i) ^ p * D.x ^ (i : ℕ) =
      ∑ i : Fin p, (g₂ i) ^ p * D.x ^ (i : ℕ)) : g₁ = g₂ := by
  funext i
  have h1 := D.P_sum_pow_mul g₁ i
  have h2 := D.P_sum_pow_mul g₂ i
  rw [heq] at h1
  exact h1.symm.trans h2

/-- **Lemma 4.2 (`lem:Pi`, additivity of `P_0`):** -/
theorem P0_add (h₁ h₂ : F) : D.P0 (h₁ + h₂) = D.P0 h₁ + D.P0 h₂ :=
  D.P_add ⟨0, hp.out.pos⟩ h₁ h₂

theorem P0_zero : D.P0 0 = 0 :=
  D.P_zero ⟨0, hp.out.pos⟩

theorem P0_sub (h₁ h₂ : F) : D.P0 (h₁ - h₂) = D.P0 h₁ - D.P0 h₂ :=
  D.P_sub ⟨0, hp.out.pos⟩ h₁ h₂

/-- **Lemma 4.2 (`lem:Pi`, `p`-semilinearity of `P_0`):** `P_0(a^p h) = a P_0(h)`. -/
theorem P0_smul_pow (a h : F) : D.P0 (a ^ p * h) = a * D.P0 h :=
  D.P_smul_pow ⟨0, hp.out.pos⟩ a h

/-- **Lemma 4.2 (`lem:Pi`, `P_0` on `p`-th powers):** `P_0(a^p) = a`. -/
theorem P0_pow (a : F) : D.P0 (a ^ p) = a := by
  let z0 : Fin p := ⟨0, hp.out.pos⟩
  let g : Fin p → F := fun i => if i = z0 then a else 0
  have hsum : ∑ i : Fin p, (g i) ^ p * D.x ^ (i : ℕ) = a ^ p := by
    rw [Finset.sum_eq_single z0]
    · simp [g, z0]
    · intro j _ hj
      simp [g, hj, zero_pow hp.out.ne_zero]
    · intro h
      exact absurd (Finset.mem_univ z0) h
  have h := D.P_sum_pow_mul g z0
  rw [hsum] at h
  simpa [P0, g, z0] using h

/-- **Lemma 4.2 (`lem:Pi`, higher `P_i` vanish on `p`-th powers):** `P_i(a^p) = 0` for `i ≥ 1`. -/
theorem Pi_pow_eq_zero {i : Fin p} (hi : 0 < (i : ℕ)) (a : F) : D.P i (a ^ p) = 0 := by
  let z0 : Fin p := ⟨0, hp.out.pos⟩
  let g : Fin p → F := fun j => if j = z0 then a else 0
  have hsum : ∑ j : Fin p, (g j) ^ p * D.x ^ (j : ℕ) = a ^ p := by
    rw [Finset.sum_eq_single z0]
    · simp [g, z0]
    · intro j _ hj
      simp [g, hj, zero_pow hp.out.ne_zero]
    · intro h
      exact absurd (Finset.mem_univ z0) h
  have h := D.P_sum_pow_mul g i
  rw [hsum] at h
  have hi_ne : i ≠ z0 := fun heq => Nat.ne_of_gt hi (congrArg Fin.val heq)
  simpa [g, hi_ne] using h

/-- **Scaling invariance of `P_0` (Section 4.3, p. 441):**
Replacing `x` by `x' = c^p * x` leaves `P_0` identically unchanged:
`C(h (x')^{p-1} d(x')) = P_0(h) • d(x')`. -/
theorem P0_scale_invariance (c : F) (h : F) :
    D.C ((h * (c ^ p * D.x) ^ (p - 1)) • D.d (c ^ p * D.x)) =
      D.P0 h • D.d (c ^ p * D.x) := by
  rw [D.d_mul_pow_char]
  have hpow : (c ^ p * D.x) ^ (p - 1) * c ^ p = (c ^ p) ^ p * D.x ^ (p - 1) := by
    rw [mul_pow]
    have h1 : (c ^ p) ^ (p - 1) * c ^ p = (c ^ p) ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
    calc (c ^ p) ^ (p - 1) * D.x ^ (p - 1) * c ^ p
        = ((c ^ p) ^ (p - 1) * c ^ p) * D.x ^ (p - 1) := by ring
      _ = (c ^ p) ^ p * D.x ^ (p - 1) := by rw [h1]
  have hrew : (h * (c ^ p * D.x) ^ (p - 1)) • (c ^ p • D.d D.x) =
      (c ^ p) ^ p • ((h * D.x ^ (p - 1)) • D.d D.x) := by
    rw [smul_smul, smul_smul]
    congr 1
    calc h * (c ^ p * D.x) ^ (p - 1) * c ^ p
        = h * ((c ^ p * D.x) ^ (p - 1) * c ^ p) := by ring
      _ = h * ((c ^ p) ^ p * D.x ^ (p - 1)) := by rw [hpow]
      _ = (c ^ p) ^ p * (h * D.x ^ (p - 1)) := by ring
  rw [hrew, D.C_smul_pow]
  have hspec : D.C ((h * D.x ^ (p - 1)) • D.d D.x) = D.P0 h • D.d D.x := by
    have := (D.divDx_spec (D.C ((h * D.x ^ (p - 1)) • D.d D.x))).symm
    simpa [P0, P] using this
  rw [hspec, smul_smul, smul_smul, mul_comm]

end CartierData

/-! ## Section 4.2 (cont.): Lemma 4.3 (`lem:recursion`) — Exact Cartier Recursion -/

section Lemma43Recursion

variable {p : ℕ} [hp : Fact p.Prime] {F : Type u} [Field F] [CharP F p]
variable (D : CartierData p F)

/-- Iterative Cartier–Artin–Schreier reduction sequence:
`f_0 = f`, `f_{n+1} = f_n - ℘(P_0(f_n))`. -/
def cartierIterF (f : F) : ℕ → F
  | 0 => f
  | n + 1 => cartierIterF f n - wp p (D.P0 (cartierIterF f n))

/-- The `n`-th Cartier peel `u_n = P_0(f_n)`. -/
def cartierIterU (f : F) (n : ℕ) : F :=
  D.P0 (cartierIterF D f n)

/-- Cumulative peel `U_n = ∑_{k < n} u_k`. -/
def cartierCumU (f : F) (n : ℕ) : F :=
  ∑ k ∈ Finset.range n, cartierIterU D f k

@[simp]
theorem cartierIterF_zero (f : F) : cartierIterF D f 0 = f := rfl

theorem cartierIterF_succ (f : F) (n : ℕ) :
    cartierIterF D f (n + 1) = cartierIterF D f n - wp p (cartierIterU D f n) := rfl

@[simp]
theorem cartierCumU_zero (f : F) : cartierCumU D f 0 = 0 := by
  simp [cartierCumU]

theorem cartierCumU_succ (f : F) (n : ℕ) :
    cartierCumU D f (n + 1) = cartierCumU D f n + cartierIterU D f n := by
  simp [cartierCumU, Finset.sum_range_succ]

/-- **Lemma 4.3 (`lem:recursion`, step identity):** `u_{n+1} = P_0(u_n)`. -/
theorem cartierIterU_succ (f : F) (n : ℕ) :
    cartierIterU D f (n + 1) = D.P0 (cartierIterU D f n) := by
  unfold cartierIterU
  rw [cartierIterF_succ, wp, D.P0_sub, D.P0_sub, D.P0_pow]
  change D.P0 (cartierIterF D f n) - (D.P0 (cartierIterF D f n) - D.P0 (D.P0 (cartierIterF D f n))) =
    D.P0 (D.P0 (cartierIterF D f n))
  ring

/-- **Lemma 4.3 (`lem:recursion`, closed form):** `u_n = P_0^{n+1}(f)`. -/
theorem cartierIterU_eq_iterate (f : F) (n : ℕ) :
    cartierIterU D f n = D.P0^[n + 1] f := by
  induction n with
  | zero => simp [cartierIterU]
  | succ n ih =>
    rw [cartierIterU_succ, ih, ← Function.iterate_succ_apply' D.P0 (n + 1) f]

/-- **Lemma 4.3 (`lem:recursion`, telescoping identity):**
`f_n = f - ℘(U_n)` with `U_n = ∑_{k < n} u_k`. -/
theorem cartierIterF_eq_sub_wp (f : F) (n : ℕ) :
    cartierIterF D f n = f - wp p (cartierCumU D f n) := by
  induction n with
  | zero => simp [wp_zero]
  | succ n ih =>
    rw [cartierIterF_succ, ih, cartierCumU_succ, wp_add]
    ring

end Lemma43Recursion

/-! ## Section 4.2 (cont.): Lemma 4.4 (`lem:P0inv`, Crown Jewel) — Invariance of `L(H)` -/

section Lemma44IntegerBounds

/-- Exact integer equivalence for the Cartier pole-order estimate:
`p * m ≥ n - (p - 1) ↔ m ≥ ⌊n / p⌋`. -/
theorem int_cartier_bound_iff {p : ℕ} (hp : 0 < p) (m n : ℤ) :
    n - ((p : ℤ) - 1) ≤ (p : ℤ) * m ↔ n / (p : ℤ) ≤ m := by
  have hpZ : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
  have hdiv := Int.mul_ediv_add_emod n (p : ℤ)
  have hmod_lo : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n hpZ.ne'
  have hmod_hi : n % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos n hpZ
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hle : m + 1 ≤ n / (p : ℤ) := hlt
    nlinarith
  · intro h
    nlinarith

/-- Local power-series justification of the Cartier estimate:
if `k ≥ n` and `p ∣ k + 1`, then `(k + 1) / p - 1 ≥ ⌊n / p⌋`. -/
theorem int_cartier_local_term {p : ℕ} (hp : 0 < p) {k n : ℤ}
    (hkn : n ≤ k) (hdvd : (p : ℤ) ∣ k + 1) :
    n / (p : ℤ) ≤ (k + 1) / (p : ℤ) - 1 := by
  have hmul : (p : ℤ) * ((k + 1) / (p : ℤ)) = k + 1 := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel hdvd
  refine (int_cartier_bound_iff hp ((k + 1) / (p : ℤ) - 1) n).mp ?_
  linarith

/-- Specialization of the floor bound to `-p * A`:
if `n ≥ -p * A`, then `⌊n / p⌋ ≥ -A`. -/
theorem int_cartier_neg_mul {p : ℕ} (hp : 0 < p) {n A : ℤ}
    (h : -(p : ℤ) * A ≤ n) : -A ≤ n / (p : ℤ) := by
  have hpZ : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp
  have hdiv : (-(p : ℤ) * A) / (p : ℤ) = -A := by
    rw [show -(p : ℤ) * A = (p : ℤ) * (-A) by ring]
    exact Int.mul_ediv_cancel_left (-A) hpZ.ne'
  calc -A = (-(p : ℤ) * A) / (p : ℤ) := hdiv.symm
    _ ≤ n / (p : ℤ) := Int.ediv_le_ediv hpZ h

/-- Core integer inequality in Lemma 4.4:
for `p ≥ 2` and `d_0, d_x ≥ 0`, `-d_0 - (p + 1) d_x ≥ -p (d_0 + 2 d_x)`. -/
theorem int_cartier_pole_ineq {p : ℕ} (hp : 2 ≤ p) {d₀ dₓ : ℤ}
    (hd₀ : 0 ≤ d₀) (hdₓ : 0 ≤ dₓ) :
    -(p : ℤ) * (d₀ + 2 * dₓ) ≤ -d₀ - ((p : ℤ) + 1) * dₓ := by
  have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  nlinarith

/-- Core effectiveness inequality in Lemma 4.4:
`d_0 + z + 2 d_x ≥ d_0` whenever `d_x ≥ 0`, `(d_x = 0 → z ≥ 0)`, and `(d_x ≥ 1 → z ≥ -d_x - 1)`. -/
theorem int_H_ge_D0 {d₀ dₓ z : ℤ} (hdₓ : 0 ≤ dₓ)
    (hz0 : dₓ = 0 → 0 ≤ z) (hz1 : 1 ≤ dₓ → -dₓ - 1 ≤ z) :
    d₀ ≤ d₀ + z + 2 * dₓ := by
  rcases eq_or_lt_of_le hdₓ with rfl | hpos
  · have := hz0 rfl
    linarith
  · have := hz1 hpos
    linarith

end Lemma44IntegerBounds

/-- A family of discrete valuations `ord_P : Fˣ → ℤ` at closed points `P` of a smooth curve `C`
carrying a Cartier operator structure `D`, with divisor `div(dx)` satisfying the standard
order bounds for `dx` and the Cartier pole-order estimate `ord_P(C(ω)) ≥ ⌊ord_P(ω)/p⌋`. -/
structure CurveDivisorData (p : ℕ) [Fact p.Prime] {F : Type u} [Field F] [CharP F p]
    (D : CartierData p F) where
  Point : Type v
  ord : Point → Fˣ → ℤ
  ord_one : ∀ P, ord P 1 = 0
  ord_mul : ∀ P (a b : Fˣ), ord P (a * b) = ord P a + ord P b
  ord_add_ge : ∀ P (a b : Fˣ) (hab : (a : F) + (b : F) ≠ 0),
    min (ord P a) (ord P b) ≤ ord P (Units.mk0 ((a : F) + (b : F)) hab)
  divDx : Point → ℤ
  /-- If `x` is regular at `P`, then `ord_P(dx) ≥ 0`. -/
  divDx_ge_zero_of_regular : ∀ P,
    (∀ hx : D.x ≠ 0, 0 ≤ ord P (Units.mk0 D.x hx)) → 0 ≤ divDx P
  /-- If `x` has a pole at `P`, then `ord_P(dx) ≥ ord_P(x) - 1`. -/
  divDx_ge_ord_sub_one : ∀ P (hx : D.x ≠ 0),
    ord P (Units.mk0 D.x hx) < 0 → ord P (Units.mk0 D.x hx) - 1 ≤ divDx P
  /-- Cartier pole-order estimate: `ord_P(C(a dx)) ≥ ⌊ord_P(a dx)/p⌋`. -/
  cartier_ord_ge : ∀ P (a : Fˣ) (hb : D.divDx (D.C ((a : F) • D.d D.x)) ≠ 0),
    (ord P a + divDx P) / (p : ℤ) ≤
      ord P (Units.mk0 (D.divDx (D.C ((a : F) • D.d D.x))) hb) + divDx P

namespace CurveDivisorData

variable {p : ℕ} [hp : Fact p.Prime] {F : Type u} [Field F] [CharP F p]
variable {D : CartierData p F} (C : CurveDivisorData p D)

theorem ord_pow (P : C.Point) (a : Fˣ) (k : ℕ) :
    C.ord P (a ^ k) = (k : ℤ) * C.ord P a := by
  induction k with
  | zero => simp [C.ord_one]
  | succ k ih =>
    rw [pow_succ, C.ord_mul, ih]
    push_cast
    ring

theorem ord_neg_one (P : C.Point) : C.ord P (-1 : Fˣ) = 0 := by
  have h := C.ord_pow P (-1 : Fˣ) 2
  have h1 : (-1 : Fˣ) ^ 2 = 1 := by ext; simp
  rw [h1, C.ord_one] at h
  norm_num at h
  omega

theorem ord_neg (P : C.Point) (a : Fˣ) : C.ord P (-a) = C.ord P a := by
  have h : (-a : Fˣ) = (-1 : Fˣ) * a := by ext; simp
  rw [h, C.ord_mul, C.ord_neg_one, zero_add]

/-- Equivalent form of the Cartier pole-order estimate:
`p * ord_P(C(a dx)) ≥ ord_P(a dx) - (p - 1)`. -/
theorem cartier_ord_mul_ge (P : C.Point) (a : Fˣ)
    (hb : D.divDx (D.C ((a : F) • D.d D.x)) ≠ 0) :
    (C.ord P a + C.divDx P) - ((p : ℤ) - 1) ≤
      (p : ℤ) * (C.ord P (Units.mk0 (D.divDx (D.C ((a : F) • D.d D.x))) hb) + C.divDx P) :=
  (int_cartier_bound_iff hp.out.pos _ _).mpr (C.cartier_ord_ge P a hb)

/-- The Riemann–Roch space `L(E) = {h ∈ F : ∀ P, h ≠ 0 → ord_P(h) ≥ -E(P)}`. -/
def riemannRoch (E : C.Point → ℤ) : Set F :=
  {h : F | ∀ (hh : h ≠ 0) (P : C.Point), -E P ≤ C.ord P (Units.mk0 h hh)}

/-- The differential space `H^0(C, Ω^1_C(E)) = {ω ∈ Ω : ∀ P, ω ≠ 0 → ord_P(ω) ≥ -E(P)}`. -/
def omegaSpace (E : C.Point → ℤ) : Set D.Ω :=
  {ω : D.Ω | ∀ (h : F) (hh : h ≠ 0), h • D.d D.x = ω →
    ∀ P : C.Point, -E P ≤ C.ord P (Units.mk0 h hh) + C.divDx P}

/-- The canonical Cartier-invariant divisor `H = D_0 + div(dx) + 2 D_x`. -/
def cartierDivisor (D₀ Dₓ : C.Point → ℤ) : C.Point → ℤ :=
  fun P => D₀ P + C.divDx P + 2 * Dₓ P

theorem zero_mem_riemannRoch (E : C.Point → ℤ) : (0 : F) ∈ C.riemannRoch E :=
  fun h0 => absurd rfl h0

theorem neg_mem_riemannRoch {E : C.Point → ℤ} {h : F} (hh : h ∈ C.riemannRoch E) :
    -h ∈ C.riemannRoch E := by
  intro hneg P
  have hne : h ≠ 0 := neg_ne_zero.mp hneg
  have hu : Units.mk0 (-h) hneg = -(Units.mk0 h hne) := by ext; rfl
  rw [hu, C.ord_neg]
  exact hh hne P

theorem add_mem_riemannRoch {E : C.Point → ℤ} {h₁ h₂ : F}
    (h₁mem : h₁ ∈ C.riemannRoch E) (h₂mem : h₂ ∈ C.riemannRoch E) :
    h₁ + h₂ ∈ C.riemannRoch E := by
  intro hab P
  by_cases h1 : h₁ = 0
  · have h2 : h₂ ≠ 0 := by simpa [h1] using hab
    have hu : Units.mk0 (h₁ + h₂) hab = Units.mk0 h₂ h2 := by ext; simp [h1]
    rw [hu]
    exact h₂mem h2 P
  · by_cases h2 : h₂ = 0
    · have hu : Units.mk0 (h₁ + h₂) hab = Units.mk0 h₁ h1 := by ext; simp [h2]
      rw [hu]
      exact h₁mem h1 P
    · have hge := C.ord_add_ge P (Units.mk0 h₁ h1) (Units.mk0 h₂ h2) hab
      exact (le_min (h₁mem h1 P) (h₂mem h2 P)).trans hge

theorem sub_mem_riemannRoch {E : C.Point → ℤ} {h₁ h₂ : F}
    (h₁mem : h₁ ∈ C.riemannRoch E) (h₂mem : h₂ ∈ C.riemannRoch E) :
    h₁ - h₂ ∈ C.riemannRoch E := by
  rw [sub_eq_add_neg]
  exact C.add_mem_riemannRoch h₁mem (C.neg_mem_riemannRoch h₂mem)

theorem sum_mem_riemannRoch {E : C.Point → ℤ} {ι : Type*} (s : Finset ι) (g : ι → F)
    (hg : ∀ i ∈ s, g i ∈ C.riemannRoch E) :
    (∑ i ∈ s, g i) ∈ C.riemannRoch E := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact C.zero_mem_riemannRoch E
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact C.add_mem_riemannRoch (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem pow_mem_riemannRoch {E : C.Point → ℤ} {h : F} (hh : h ∈ C.riemannRoch E) (k : ℕ) :
    h ^ k ∈ C.riemannRoch (fun P => (k : ℤ) * E P) := by
  intro hk P
  by_cases h0 : h = 0
  · rcases k with _ | k
    · have hu : Units.mk0 (h ^ 0) hk = 1 := by ext; simp
      rw [hu, C.ord_one]
      simp
    · rw [h0, zero_pow (Nat.succ_ne_zero k)] at hk
      exact absurd rfl hk
  · have hu : Units.mk0 (h ^ k) hk = (Units.mk0 h h0) ^ k := by ext; simp
    rw [hu, C.ord_pow]
    have hE := hh h0 P
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
    nlinarith

theorem riemannRoch_mono {E₁ E₂ : C.Point → ℤ} (hE : ∀ P, E₁ P ≤ E₂ P) :
    C.riemannRoch E₁ ⊆ C.riemannRoch E₂ := by
  intro h hh hne P
  have h1 := hh hne P
  have h2 := hE P
  linarith

/-- **Lemma 4.4 (`lem:P0inv`, divisor dominance `D_0 ≤ H`):**
If `D_x ≥ 0` and `x ∈ L(D_x)`, then `D_0 ≤ H = D_0 + div(dx) + 2 D_x` pointwise. -/
theorem cartierDivisor_ge_D0 {D₀ Dₓ : C.Point → ℤ}
    (hDx_nonneg : ∀ P, 0 ≤ Dₓ P) (hx : D.x ∈ C.riemannRoch Dₓ) (P : C.Point) :
    D₀ P ≤ C.cartierDivisor D₀ Dₓ P := by
  unfold cartierDivisor
  refine int_H_ge_D0 (hDx_nonneg P) ?_ ?_
  · intro hdx0
    refine C.divDx_ge_zero_of_regular P fun hx0 => ?_
    have := hx hx0 P
    linarith
  · intro hdx1
    by_cases hreg : ∀ hx0 : D.x ≠ 0, 0 ≤ C.ord P (Units.mk0 D.x hx0)
    · have hz := C.divDx_ge_zero_of_regular P hreg
      linarith
    · push Not at hreg
      obtain ⟨hx0, hlt⟩ := hreg
      have hz := C.divDx_ge_ord_sub_one P hx0 hlt
      have hord := hx hx0 P
      linarith

/-- **Lemma 4.4 (`lem:P0inv`, effectiveness `H ≥ 0`):** -/
theorem cartierDivisor_nonneg {D₀ Dₓ : C.Point → ℤ}
    (hD0_nonneg : ∀ P, 0 ≤ D₀ P) (hDx_nonneg : ∀ P, 0 ≤ Dₓ P)
    (hx : D.x ∈ C.riemannRoch Dₓ) (P : C.Point) :
    0 ≤ C.cartierDivisor D₀ Dₓ P :=
  (hD0_nonneg P).trans (C.cartierDivisor_ge_D0 hDx_nonneg hx P)

/-- `L(D_0) ⊆ L(H)`. -/
theorem riemannRoch_D0_subset_H {D₀ Dₓ : C.Point → ℤ}
    (hDx_nonneg : ∀ P, 0 ≤ Dₓ P) (hx : D.x ∈ C.riemannRoch Dₓ) :
    C.riemannRoch D₀ ⊆ C.riemannRoch (C.cartierDivisor D₀ Dₓ) :=
  C.riemannRoch_mono (C.cartierDivisor_ge_D0 hDx_nonneg hx)

/-- **Lemma 4.4 (`lem:P0inv`, THE CROWN JEWEL — Cartier invariance `P_0(L(H)) ⊆ L(H)`):**
For `D_0, D_x ≥ 0` with `x ∈ L(D_x)` and `H = D_0 + div(dx) + 2 D_x`, the leading Cartier
operator `P_0` maps `L(H)` into itself. -/
theorem P0_mapsTo_riemannRoch_H {D₀ Dₓ : C.Point → ℤ}
    (hD0_nonneg : ∀ P, 0 ≤ D₀ P) (hDx_nonneg : ∀ P, 0 ≤ Dₓ P)
    (hx : D.x ∈ C.riemannRoch Dₓ) :
    ∀ h ∈ C.riemannRoch (C.cartierDivisor D₀ Dₓ),
      D.P0 h ∈ C.riemannRoch (C.cartierDivisor D₀ Dₓ) := by
  intro h hh hP0 P
  have ha_ne : h * D.x ^ (p - 1) ≠ 0 := by
    intro h0
    have hP0_zero : D.P0 h = 0 := by
      simp [CartierData.P0, CartierData.P, h0]
    exact hP0 hP0_zero
  have hh_ne : h ≠ 0 := left_ne_zero_of_mul ha_ne
  have hx_ne : D.x ≠ 0 := by
    intro hx0
    have hpow0 : D.x ^ (p - 1) = 0 := by
      rw [hx0]
      exact zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt)
    rw [hpow0, mul_zero] at ha_ne
    exact ha_ne rfl
  let u_a : Fˣ := Units.mk0 (h * D.x ^ (p - 1)) ha_ne
  let u_h : Fˣ := Units.mk0 h hh_ne
  let u_x : Fˣ := Units.mk0 D.x hx_ne
  have hua_eq : u_a = u_h * u_x ^ (p - 1) := by
    ext
    simp [u_a, u_h, u_x]
  have hord_h : -(D₀ P + C.divDx P + 2 * Dₓ P) ≤ C.ord P u_h := hh hh_ne P
  have hord_x : -Dₓ P ≤ C.ord P u_x := hx hx_ne P
  have hord_a : C.ord P u_a = C.ord P u_h + ((p - 1 : ℕ) : ℤ) * C.ord P u_x := by
    rw [hua_eq, C.ord_mul, C.ord_pow]
  have hp1_cast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    have hp1 : 1 ≤ p := hp.out.pos
    omega
  have hord_omega :
      -D₀ P - ((p : ℤ) + 1) * Dₓ P ≤ C.ord P u_a + C.divDx P := by
    rw [hord_a, hp1_cast]
    have hp1_nonneg : (0 : ℤ) ≤ (p : ℤ) - 1 := by
      have hp1 : 1 ≤ p := hp.out.pos
      omega
    nlinarith
  have hpole :
      -(p : ℤ) * (D₀ P + 2 * Dₓ P) ≤ C.ord P u_a + C.divDx P :=
    (int_cartier_pole_ineq hp.out.two_le (hD0_nonneg P) (hDx_nonneg P)).trans hord_omega
  have hP0_eq : D.divDx (D.C ((u_a : F) • D.d D.x)) = D.P0 h := by
    simp [CartierData.P0, CartierData.P, u_a]
  have hb_ne : D.divDx (D.C ((u_a : F) • D.d D.x)) ≠ 0 := by
    rwa [hP0_eq]
  have hcart := C.cartier_ord_ge P u_a hb_ne
  have hfloor : -(D₀ P + 2 * Dₓ P) ≤ (C.ord P u_a + C.divDx P) / (p : ℤ) :=
    int_cartier_neg_mul hp.out.pos hpole
  have hres := hfloor.trans hcart
  have hu_eq : Units.mk0 (D.divDx (D.C ((u_a : F) • D.d D.x))) hb_ne = Units.mk0 (D.P0 h) hP0 := by
    ext
    exact hP0_eq
  rw [hu_eq] at hres
  unfold cartierDivisor
  linarith

/-- **Lemma 4.4 (`lem:P0inv`, differential identification):**
`L(H) = {h : h dx ∈ H^0(C, Ω^1_C(D_0 + 2 D_x))}`. -/
theorem mem_riemannRoch_H_iff_omega (D₀ Dₓ : C.Point → ℤ) (h : F) :
    h ∈ C.riemannRoch (C.cartierDivisor D₀ Dₓ) ↔
      h • D.d D.x ∈ C.omegaSpace (fun P => D₀ P + 2 * Dₓ P) := by
  constructor
  · intro hh h' hh' heq P
    have hheq : h' = h := by
      have h1 := congrArg D.divDx heq
      simpa using h1
    subst hheq
    have := hh hh' P
    unfold cartierDivisor at this
    linarith
  · intro hω hh P
    have := hω h hh rfl P
    unfold cartierDivisor
    linarith

/-- **Lemma 4.4 (`lem:P0inv`, degree formula):**
For finitely supported divisors `D_0, D_x, K_x : Point →₀ ℤ` with `deg(K_x) = 2 g - 2`,
`deg(D_0 + K_x + 2 D_x) = deg(D_0) + 2 g - 2 + 2 deg(D_x)`. -/
theorem deg_cartierDivisor {g : ℤ} (D₀ Dₓ Kₓ : C.Point →₀ ℤ)
    (hKx : Kₓ.sum (fun _ n => n) = 2 * g - 2) :
    (D₀ + Kₓ + (2 : ℤ) • Dₓ).sum (fun _ n => n) =
      D₀.sum (fun _ n => n) + (2 * g - 2) + 2 * Dₓ.sum (fun _ n => n) := by
  have h1 : (D₀ + Kₓ + (2 : ℤ) • Dₓ).sum (fun _ n => n) =
      (D₀ + Kₓ).sum (fun _ n => n) + ((2 : ℤ) • Dₓ).sum (fun _ n => n) :=
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have h2 : (D₀ + Kₓ).sum (fun _ n => n) =
      D₀.sum (fun _ n => n) + Kₓ.sum (fun _ n => n) :=
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have h3 : ((2 : ℤ) • Dₓ).sum (fun _ n => n) = 2 * Dₓ.sum (fun _ n => n) := by
    rw [two_smul ℤ Dₓ, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    ring
  rw [h1, h2, h3, hKx]

/-- **Corollary of Lemmas 4.3 & 4.4:**
If `f ∈ L(D_0)` (with `D_0, D_x ≥ 0` and `x ∈ L(D_x)`), then every Cartier iterate
`u_n = P_0^{n+1}(f)` lies in `L(H)`. -/
theorem cartierIterU_mem_H {D₀ Dₓ : C.Point → ℤ}
    (hD0_nonneg : ∀ P, 0 ≤ D₀ P) (hDx_nonneg : ∀ P, 0 ≤ Dₓ P)
    (hx : D.x ∈ C.riemannRoch Dₓ) {f : F} (hf : f ∈ C.riemannRoch D₀) (n : ℕ) :
    cartierIterU D f n ∈ C.riemannRoch (C.cartierDivisor D₀ Dₓ) := by
  induction n with
  | zero =>
    have hfH : f ∈ C.riemannRoch (C.cartierDivisor D₀ Dₓ) :=
      C.riemannRoch_D0_subset_H hDx_nonneg hx hf
    exact C.P0_mapsTo_riemannRoch_H hD0_nonneg hDx_nonneg hx f hfH
  | succ n ih =>
    rw [cartierIterU_succ]
    exact C.P0_mapsTo_riemannRoch_H hD0_nonneg hDx_nonneg hx _ ih

/-- **Corollary of Lemmas 4.3 & 4.4:**
Every cumulative peel `U_n = ∑_{k < n} u_k` lies in the fixed space `L(H)`. -/
theorem cartierCumU_mem_H {D₀ Dₓ : C.Point → ℤ}
    (hD0_nonneg : ∀ P, 0 ≤ D₀ P) (hDx_nonneg : ∀ P, 0 ≤ Dₓ P)
    (hx : D.x ∈ C.riemannRoch Dₓ) {f : F} (hf : f ∈ C.riemannRoch D₀) (n : ℕ) :
    cartierCumU D f n ∈ C.riemannRoch (C.cartierDivisor D₀ Dₓ) :=
  C.sum_mem_riemannRoch _ _ fun k _ => C.cartierIterU_mem_H hD0_nonneg hDx_nonneg hx hf k

/-- **Corollary of Lemmas 4.3 & 4.4:**
Every reduced function `f_n = f - ℘(U_n)` lies in `L(p H)`. -/
theorem cartierIterF_mem_pH {D₀ Dₓ : C.Point → ℤ}
    (hD0_nonneg : ∀ P, 0 ≤ D₀ P) (hDx_nonneg : ∀ P, 0 ≤ Dₓ P)
    (hx : D.x ∈ C.riemannRoch Dₓ) {f : F} (hf : f ∈ C.riemannRoch D₀) (n : ℕ) :
    cartierIterF D f n ∈ C.riemannRoch (fun P => (p : ℤ) * C.cartierDivisor D₀ Dₓ P) := by
  have hH_le_pH : ∀ P, C.cartierDivisor D₀ Dₓ P ≤ (p : ℤ) * C.cartierDivisor D₀ Dₓ P := by
    intro P
    have hH0 := C.cartierDivisor_nonneg hD0_nonneg hDx_nonneg hx P
    have hp1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.out.pos
    nlinarith
  have hf_pH : f ∈ C.riemannRoch (fun P => (p : ℤ) * C.cartierDivisor D₀ Dₓ P) :=
    C.riemannRoch_mono hH_le_pH (C.riemannRoch_D0_subset_H hDx_nonneg hx hf)
  have hU_H := C.cartierCumU_mem_H hD0_nonneg hDx_nonneg hx hf n
  have hU_pH : cartierCumU D f n ∈ C.riemannRoch (fun P => (p : ℤ) * C.cartierDivisor D₀ Dₓ P) :=
    C.riemannRoch_mono hH_le_pH hU_H
  have hUp_pH : (cartierCumU D f n) ^ p ∈
      C.riemannRoch (fun P => (p : ℤ) * C.cartierDivisor D₀ Dₓ P) :=
    C.pow_mem_riemannRoch hU_H p
  rw [cartierIterF_eq_sub_wp, wp]
  exact C.sub_mem_riemannRoch hf_pH (C.sub_mem_riemannRoch hUp_pH hU_pH)

end CurveDivisorData

/-! ## Section 4.3: Lemma 4.5 (`lem:nocancel`) — No-Cancellation / Orthogonality -/

section Lemma45NoCancel

variable {p : ℕ} [hp : Fact p.Prime] {F : Type u} [Field F] [CharP F p]
variable {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

/-- The residue `ξ = res(x)` of an integral element `x` (`v x ≤ 1`) is `p`-independent in `ResField v`,
i.e. `1, ξ, …, ξ^{p-1}` are linearly independent over `(ResField v)^p` (equivalently, `ξ` is
separating in `k(C_η)`). -/
def pLinearIndepRes (v : Valuation F Γ₀) (p : ℕ) {x : F} (hx : v x ≤ 1) : Prop :=
  ∀ c : Fin p → ResField v,
    (∑ i : Fin p, (c i) ^ p * (resMap v ⟨x, hx⟩) ^ (i : ℕ)) = 0 → ∀ i : Fin p, c i = 0

omit [CharP F p] in
/-- **Lemma 4.5 (`lem:nocancel`, exact supremum):**
In multiplicative valuation convention (so additive `min_i p v_η(g_i)` corresponds to
multiplicative `sup_i v(g_i)^p`), if `v(x) ≤ 1` and `res(x)` is `p`-independent in the residue
field, then for all `g_0, …, g_{p-1} ∈ F`:
`v(∑_{i < p} g_i^p x^i) = sup_{i < p} v(g_i)^p`. -/
theorem val_cartier_sum_eq_sup (v : Valuation F Γ₀) {x : F} (hx : v x ≤ 1)
    (hsep : pLinearIndepRes v p hx) (g : Fin p → F) :
    v (∑ i : Fin p, (g i) ^ p * x ^ (i : ℕ)) =
      Finset.univ.sup' ⟨⟨0, hp.out.pos⟩, Finset.mem_univ _⟩ (fun i : Fin p => v (g i) ^ p) := by
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp.out.pos⟩, Finset.mem_univ _⟩
  obtain ⟨jmax, _, hjmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin p))
    (fun i : Fin p => v (g i) ^ p) hne
  have hsup_eq : Finset.univ.sup' hne (fun i : Fin p => v (g i) ^ p) = v (g jmax) ^ p :=
    le_antisymm (Finset.sup'_le hne _ fun i hi => hjmax i hi)
      (Finset.le_sup' (fun i : Fin p => v (g i) ^ p) (Finset.mem_univ jmax))
  rw [hsup_eq]
  have hle : v (∑ i : Fin p, (g i) ^ p * x ^ (i : ℕ)) ≤ v (g jmax) ^ p := by
    refine val_sum_le_of_forall v _ _ fun i _ => ?_
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    have hxi : v x ^ (i : ℕ) ≤ 1 := pow_le_one' hx (i : ℕ)
    calc v (g i) ^ p * v x ^ (i : ℕ)
        ≤ v (g i) ^ p * 1 := mul_le_mul' le_rfl hxi
      _ = v (g i) ^ p := mul_one _
      _ ≤ v (g jmax) ^ p := hjmax i (Finset.mem_univ i)
  refine le_antisymm hle ?_
  by_cases h0 : g jmax = 0
  · rw [h0, Valuation.map_zero, zero_pow hp.out.ne_zero]
    exact zero_le
  · have hc_val : v (g jmax) ≠ 0 := (Valuation.ne_zero_iff v).mpr h0
    have hrat_le : ∀ i : Fin p, v (g i / g jmax) ≤ 1 := by
      intro i
      refine (pow_le_one_iff_le_one_g0 hp.out.ne_zero).mp ?_
      have hgi : v (g i) ^ p ≤ v (g jmax) ^ p := hjmax i (Finset.mem_univ i)
      rw [Valuation.map_div, div_pow]
      exact (div_le_one₀ (lt_of_le_of_ne zero_le (Ne.symm (pow_ne_zero p hc_val)))).mpr hgi
    let q : Fin p → ValRing v := fun i => ⟨g i / g jmax, hrat_le i⟩
    let xv : ValRing v := ⟨x, hx⟩
    let s : ValRing v := ∑ i : Fin p, (q i) ^ p * xv ^ (i : ℕ)
    have hs_coe : (s : F) = (g jmax)⁻¹ ^ p * (∑ i : Fin p, (g i) ^ p * x ^ (i : ℕ)) := by
      rw [Finset.mul_sum]
      push_cast [s, q, xv]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_inv_mul, mul_pow, mul_assoc]
    have hres_s : resMap v s ≠ 0 := by
      intro hres0
      have hres_eq : resMap v s = ∑ i : Fin p, (resMap v (q i)) ^ p * (resMap v xv) ^ (i : ℕ) := by
        simp only [s, map_sum, map_mul, map_pow]
      rw [hres_eq] at hres0
      have hall := hsep (fun i => resMap v (q i)) hres0 jmax
      have hqjmax : q jmax = 1 := by
        ext
        simp [q, div_self h0]
      rw [hqjmax, map_one] at hall
      exact one_ne_zero hall
    have hvs : v (s : F) = 1 := (resMap_ne_zero_iff v s).mp hres_s
    rw [hs_coe, Valuation.map_mul, Valuation.map_pow, map_inv₀] at hvs
    have heq : v (∑ i : Fin p, (g i) ^ p * x ^ (i : ℕ)) = v (g jmax) ^ p := by
      have h1 := congrArg (fun t => v (g jmax) ^ p * t) hvs
      simp only [mul_one, ← mul_assoc] at h1
      rw [← mul_pow, mul_inv_cancel₀ hc_val, one_pow, one_mul] at h1
      exact h1
    exact heq.ge

omit [CharP F p] in
theorem val_cartier_term_le (v : Valuation F Γ₀) {x : F} (hx : v x ≤ 1)
    (hsep : pLinearIndepRes v p hx) (g : Fin p → F) (i : Fin p) :
    v (g i) ^ p ≤ v (∑ j : Fin p, (g j) ^ p * x ^ (j : ℕ)) := by
  rw [val_cartier_sum_eq_sup v hx hsep g]
  exact Finset.le_sup' (fun j : Fin p => v (g j) ^ p) (Finset.mem_univ i)

omit [CharP F p] in
theorem val_cartier_exists_attaining (v : Valuation F Γ₀) {x : F} (hx : v x ≤ 1)
    (hsep : pLinearIndepRes v p hx) (g : Fin p → F) :
    ∃ i : Fin p, v (g i) ^ p = v (∑ j : Fin p, (g j) ^ p * x ^ (j : ℕ)) := by
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp.out.pos⟩, Finset.mem_univ _⟩
  obtain ⟨jmax, _, hjmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin p))
    (fun i : Fin p => v (g i) ^ p) hne
  refine ⟨jmax, le_antisymm (val_cartier_term_le v hx hsep g jmax) ?_⟩
  rw [val_cartier_sum_eq_sup v hx hsep g]
  exact Finset.sup'_le hne _ fun i hi => hjmax i hi

theorem val_eq_sup_P (D : CartierData p F) (v : Valuation F Γ₀)
    (hx : v D.x ≤ 1) (hsep : pLinearIndepRes v p hx) (h : F) :
    v h = Finset.univ.sup' ⟨⟨0, hp.out.pos⟩, Finset.mem_univ _⟩ (fun i : Fin p => v (D.P i h) ^ p) := by
  conv_lhs => rw [D.cartier_decomp h]
  exact val_cartier_sum_eq_sup v hx hsep (fun i => D.P i h)

theorem val_P_pow_le (D : CartierData p F) (v : Valuation F Γ₀)
    (hx : v D.x ≤ 1) (hsep : pLinearIndepRes v p hx) (h : F) (i : Fin p) :
    v (D.P i h) ^ p ≤ v h := by
  rw [val_eq_sup_P D v hx hsep h]
  exact Finset.le_sup' (fun j : Fin p => v (D.P j h) ^ p) (Finset.mem_univ i)

theorem val_P_exists_eq (D : CartierData p F) (v : Valuation F Γ₀)
    (hx : v D.x ≤ 1) (hsep : pLinearIndepRes v p hx) (h : F) :
    ∃ i : Fin p, v (D.P i h) ^ p = v h := by
  obtain ⟨i, hi⟩ := val_cartier_exists_attaining v hx hsep (fun j => D.P j h)
  exact ⟨i, hi.trans (congrArg v (D.cartier_decomp h).symm)⟩

/-- **Definition 4.6 differential equivalence (`paper.tex` line 455):**
In any characteristic-`p` field `k` with derivation `d : k →+ Ω_k` and separating `ξ` (`d ξ ≠ 0`
and `1, ξ, …, ξ^{p-1}` linearly independent over `k^p`), the differential of `∑ g_i^p ξ^i` vanishes
if and only if `g_i = 0` for every `i ≥ 1`. -/
theorem diff_cartier_sum_eq_zero_iff {k : Type*} [Field k] [CharP k p]
    {Ω_k : Type*} [AddCommGroup Ω_k] [Module k Ω_k]
    (dk : k →+ Ω_k) (hdk_mul : ∀ a b : k, dk (a * b) = a • dk b + b • dk a)
    {ξ : k} (hdξ : dk ξ ≠ 0)
    (hξ_indep : ∀ c : Fin p → k, (∑ i : Fin p, (c i) ^ p * ξ ^ (i : ℕ)) = 0 → ∀ i, c i = 0)
    (g : Fin p → k) :
    dk (∑ i : Fin p, (g i) ^ p * ξ ^ (i : ℕ)) = 0 ↔ ∀ i : Fin p, 0 < (i : ℕ) → g i = 0 := by
  have hd_one : dk 1 = 0 := by
    have h := hdk_mul 1 1
    simp only [mul_one, one_smul] at h
    have h2 : dk 1 + dk 1 = dk 1 + 0 := by
      rw [add_zero]
      exact h.symm
    exact add_left_cancel h2
  have hd_pow_succ : ∀ (a : k) (m : ℕ), dk (a ^ (m + 1)) = ((m + 1 : ℕ) : k) • (a ^ m • dk a) := by
    intro a m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, hdk_mul, ih, smul_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      push_cast
      ring
  have hd_pow_p : ∀ a : k, dk (a ^ p) = 0 := by
    intro a
    have h1 := hd_pow_succ a (p - 1)
    rw [Nat.sub_add_cancel hp.out.pos, CharP.cast_eq_zero k p, zero_smul] at h1
    exact h1
  have hd_term : ∀ i : Fin p,
      dk ((g i) ^ p * ξ ^ (i : ℕ)) =
        (if 0 < (i : ℕ) then ((i : ℕ) : k) * (g i) ^ p * ξ ^ ((i : ℕ) - 1) else 0) • dk ξ := by
    intro i
    rw [hdk_mul, hd_pow_p, smul_zero, add_zero]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · simp [hi0, hd_one]
    · have h1 := hd_pow_succ ξ ((i : ℕ) - 1)
      rw [Nat.sub_add_cancel hipos] at h1
      rw [h1, smul_smul, smul_smul]
      simp only [hipos, ↓reduceIte]
      congr 1
      ring
  let c : Fin p → k := fun j =>
    if h : (j : ℕ) + 1 < p then (((j : ℕ) + 1 : ℕ) : k) * g ⟨(j : ℕ) + 1, h⟩ else 0
  -- Match the shifted derivative sum against `∑ j : Fin p, (c j)^p * ξ^j` via `Fin (p - 1)`.
  have hshift :
      ∑ i : Fin p, (if 0 < (i : ℕ) then ((i : ℕ) : k) * (g i) ^ p * ξ ^ ((i : ℕ) - 1) else 0) =
        ∑ j : Fin p, (c j) ^ p * ξ ^ (j : ℕ) := by
    let e : Fin ((p - 1) + 1) ≃ Fin p := finCongr (Nat.sub_add_cancel hp.out.pos)
    rw [← Equiv.sum_comp e, ← Equiv.sum_comp e]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : (if 0 < (e 0 : ℕ) then ((e 0 : ℕ) : k) * (g (e 0)) ^ p * ξ ^ ((e 0 : ℕ) - 1) else 0) = 0 := by
      simp [e]
    have hlast : (c (e (Fin.last (p - 1)))) ^ p * ξ ^ (e (Fin.last (p - 1)) : ℕ) = 0 := by
      have hge : ¬ ((e (Fin.last (p - 1)) : ℕ) + 1 < p) := by
        simp only [e, finCongr_apply, Fin.val_cast, Fin.val_last]
        have hp1 : 1 ≤ p := hp.out.pos
        omega
      simp [c, hge, zero_pow hp.out.ne_zero]
    rw [h0, zero_add, hlast, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsucc_pos : 0 < (e j.succ : ℕ) := by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_succ]
      exact Nat.succ_pos _
    have hcast_lt : (e j.castSucc : ℕ) + 1 < p := by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castSucc]
      have hj : (j : ℕ) < p - 1 := j.isLt
      omega
    have heq_fin : (⟨(e j.castSucc : ℕ) + 1, hcast_lt⟩ : Fin p) = e j.succ := by
      ext
      simp [e]
    have hval_succ : (e j.succ : ℕ) = (e j.castSucc : ℕ) + 1 := by
      simp [e]
    simp only [hsucc_pos, ↓reduceIte]
    rw [hval_succ, Nat.add_sub_cancel]
    simp only [c, hcast_lt, ↓reduceDIte, heq_fin]
    rw [mul_pow, natCast_pow_char]
  have hd_sum :
      dk (∑ i : Fin p, (g i) ^ p * ξ ^ (i : ℕ)) =
        (∑ j : Fin p, (c j) ^ p * ξ ^ (j : ℕ)) • dk ξ := by
    rw [map_sum]
    simp_rw [hd_term]
    rw [← Finset.sum_smul, hshift]
  rw [hd_sum, smul_eq_zero, or_iff_left hdξ]
  constructor
  · intro h0 i hi
    have hj_lt : (i : ℕ) - 1 < p := by omega
    have hcj := hξ_indep c h0 ⟨(i : ℕ) - 1, hj_lt⟩
    have hlt1 : (i : ℕ) - 1 + 1 < p := by
      rw [Nat.sub_add_cancel hi]
      exact i.isLt
    have hfin : (⟨(i : ℕ) - 1 + 1, hlt1⟩ : Fin p) = i :=
      Fin.ext (Nat.sub_add_cancel hi)
    simp only [c, hlt1, ↓reduceDIte, hfin] at hcj
    have hne_cast : (((i : ℕ) - 1 + 1 : ℕ) : k) ≠ 0 := by
      intro hzero
      have hdvd := (CharP.cast_eq_zero_iff k p ((i : ℕ) - 1 + 1)).mp hzero
      have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd
      omega
    exact (mul_eq_zero.mp hcj).resolve_left hne_cast
  · intro hg
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : (j : ℕ) + 1 < p
    · have hgj : g ⟨(j : ℕ) + 1, hj⟩ = 0 := hg ⟨(j : ℕ) + 1, hj⟩ (Nat.succ_pos _)
      simp [c, hj, hgj, zero_pow hp.out.ne_zero]
    · simp [c, hj, zero_pow hp.out.ne_zero]

end Lemma45NoCancel

/-! ## Section 4.3 (cont.): Lemma 4.7 (`lem:dichotomy`) & Lemma 4.8 (`lem:locknosplit`) -/

section Lemma47Dichotomy

variable {p : ℕ} [hp : Fact p.Prime] {F : Type u} [Field F] [CharP F p]
variable {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Definition 4.6 (`def:locked`):**
`f ∈ K(C)` is *locked at* `η` if `v_η(f) < 0` (multiplicatively `1 < v f`) and the maximum
in Lemma 4.5 for `f = ∑ P_i(f)^p x^i` is attained at some `i ≥ 1`. -/
def IsLocked (D : CartierData p F) (v : Valuation F Γ₀) (f : F) : Prop :=
  1 < v f ∧ ∃ i : Fin p, 0 < (i : ℕ) ∧ v (D.P i f) ^ p = v f

private lemma P_cartierIterF_succ (D : CartierData p F) (f : F) (n : ℕ) (i : Fin p) :
    D.P i (cartierIterF D f (n + 1)) =
      if (i : ℕ) = 0 then D.P i (cartierIterU D f n)
      else D.P i (cartierIterF D f n) + D.P i (cartierIterU D f n) := by
  rw [cartierIterF_succ, wp]
  have hrew : cartierIterF D f n - ((cartierIterU D f n) ^ p - cartierIterU D f n) =
      (cartierIterF D f n - (cartierIterU D f n) ^ p) + cartierIterU D f n := by ring
  rw [hrew, D.P_add, D.P_sub]
  by_cases hi0 : (i : ℕ) = 0
  · have hi_eq : i = ⟨0, hp.out.pos⟩ := Fin.ext hi0
    subst hi_eq
    have hP0 : D.P ⟨0, hp.out.pos⟩ (cartierIterF D f n) = cartierIterU D f n := rfl
    have hpow : D.P ⟨0, hp.out.pos⟩ ((cartierIterU D f n) ^ p) = cartierIterU D f n :=
      D.P0_pow _
    simp only [↓reduceIte, hP0, hpow, sub_self, zero_add]
  · have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
    simp only [hi0, ↓reduceIte, D.Pi_pow_eq_zero hipos, sub_zero]

/-- **Lemma 4.7(1) (`lem:dichotomy`, absorbing integral state):**
If `v_η(f_n) ≥ 0` (multiplicatively `v f_n ≤ 1`), then `v_η(f_{n+1}) ≥ 0` (`v f_{n+1} ≤ 1`). -/
theorem cartierIterF_le_one_of_le_one (D : CartierData p F) (v : Valuation F Γ₀)
    (hx : v D.x ≤ 1) (hsep : pLinearIndepRes v p hx) (f : F) (n : ℕ)
    (hle : v (cartierIterF D f n) ≤ 1) :
    v (cartierIterF D f (n + 1)) ≤ 1 := by
  have hu_pow : v (cartierIterU D f n) ^ p ≤ 1 :=
    (val_P_pow_le D v hx hsep (cartierIterF D f n) ⟨0, hp.out.pos⟩).trans hle
  have hu : v (cartierIterU D f n) ≤ 1 :=
    (pow_le_one_iff_le_one_g0 hp.out.ne_zero).mp hu_pow
  rw [cartierIterF_succ, wp]
  refine (v.map_sub _ _).trans (max_le hle ?_)
  refine (v.map_sub _ _).trans (max_le ?_ hu)
  rw [Valuation.map_pow]
  exact hu_pow

/-- **Lemma 4.7(2) (`lem:dichotomy`, absorbing locked state):**
If `f_n` is locked at `η`, then `f_{n+1}` is locked at `η` and `v_η(f_{n+1}) = v_η(f_n)`. -/
theorem cartierIterF_locked_of_locked (D : CartierData p F) (v : Valuation F Γ₀)
    (hx : v D.x ≤ 1) (hsep : pLinearIndepRes v p hx) (f : F) (n : ℕ)
    (hlock : IsLocked D v (cartierIterF D f n)) :
    IsLocked D v (cartierIterF D f (n + 1)) ∧
      v (cartierIterF D f (n + 1)) = v (cartierIterF D f n) := by
  rcases hlock with ⟨hgt1, i₀, hi₀_pos, hi₀_eq⟩
  have hu_pow : v (cartierIterU D f n) ^ p ≤ v (cartierIterF D f n) :=
    val_P_pow_le D v hx hsep (cartierIterF D f n) ⟨0, hp.out.pos⟩
  have hu_lt : v (cartierIterU D f n) < v (cartierIterF D f n) := by
    by_cases hu1 : v (cartierIterU D f n) ≤ 1
    · exact hu1.trans_lt hgt1
    · push Not at hu1
      have hlt : v (cartierIterU D f n) ^ 1 < v (cartierIterU D f n) ^ p :=
        pow_lt_pow_right_of_one_lt_g0 hu1 hp.out.one_lt
      simpa using hlt.trans_le hu_pow
  have hPu_lt : ∀ j : Fin p, v (D.P j (cartierIterU D f n)) ^ p < v (cartierIterF D f n) :=
    fun j => (val_P_pow_le D v hx hsep (cartierIterU D f n) j).trans_lt hu_lt
  have hP_le : ∀ j : Fin p, v (D.P j (cartierIterF D f (n + 1))) ^ p ≤ v (cartierIterF D f n) := by
    intro j
    rw [P_cartierIterF_succ]
    split_ifs with hj0
    · exact (hPu_lt j).le
    · have h1 := val_P_pow_le D v hx hsep (cartierIterF D f n) j
      have h2 := (hPu_lt j).le
      have hadd := v.map_add (D.P j (cartierIterF D f n)) (D.P j (cartierIterU D f n))
      calc v (D.P j (cartierIterF D f n) + D.P j (cartierIterU D f n)) ^ p
          ≤ (max (v (D.P j (cartierIterF D f n))) (v (D.P j (cartierIterU D f n)))) ^ p :=
            pow_le_pow_left' hadd p
        _ = max (v (D.P j (cartierIterF D f n)) ^ p) (v (D.P j (cartierIterU D f n)) ^ p) := by
            rcases le_total (v (D.P j (cartierIterF D f n)))
              (v (D.P j (cartierIterU D f n))) with h | h
            · rw [max_eq_right h, max_eq_right (pow_le_pow_left' h p)]
            · rw [max_eq_left h, max_eq_left (pow_le_pow_left' h p)]
        _ ≤ v (cartierIterF D f n) := max_le h1 h2
  have hi₀_next : v (D.P i₀ (cartierIterF D f (n + 1))) ^ p = v (cartierIterF D f n) := by
    have hi₀_ne : (i₀ : ℕ) ≠ 0 := Nat.ne_of_gt hi₀_pos
    simp only [P_cartierIterF_succ, hi₀_ne, ↓reduceIte]
    have hlt_pow : v (D.P i₀ (cartierIterU D f n)) ^ p < v (D.P i₀ (cartierIterF D f n)) ^ p := by
      rw [hi₀_eq]
      exact hPu_lt i₀
    have hlt_base : v (D.P i₀ (cartierIterU D f n)) < v (D.P i₀ (cartierIterF D f n)) :=
      lt_of_pow_lt_pow_g0 hlt_pow
    rw [v.map_add_of_distinct_val hlt_base.ne', max_eq_left hlt_base.le, hi₀_eq]
  have hv_eq : v (cartierIterF D f (n + 1)) = v (cartierIterF D f n) := by
    rw [val_eq_sup_P D v hx hsep]
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun j _ => hP_le j
    · rw [← hi₀_next]
      exact Finset.le_sup' (fun j : Fin p => v (D.P j (cartierIterF D f (n + 1))) ^ p)
        (Finset.mem_univ i₀)
  refine ⟨⟨hv_eq.symm ▸ hgt1, i₀, hi₀_pos, hi₀_next.trans hv_eq.symm⟩, hv_eq⟩

/-- **Lemma 4.7(3) (`lem:dichotomy`, arbitrary-rank multiplicative form):**
If `f_n` is not locked at `η`, then either `f_{n+1}` is locked at `η` or
`(max 1 (v f_{n+1}))^p ≤ max 1 (v f_n)` (additively, `M_{n+1} ≤ M_n / p`). -/
theorem cartierIterF_dichotomy (D : CartierData p F) (v : Valuation F Γ₀)
    (hx : v D.x ≤ 1) (hsep : pLinearIndepRes v p hx) (f : F) (n : ℕ)
    (hnlock : ¬ IsLocked D v (cartierIterF D f n)) :
    IsLocked D v (cartierIterF D f (n + 1)) ∨
      (max 1 (v (cartierIterF D f (n + 1)))) ^ p ≤ max 1 (v (cartierIterF D f n)) := by
  by_cases hle1 : v (cartierIterF D f n) ≤ 1
  · right
    have hnext := cartierIterF_le_one_of_le_one D v hx hsep f n hle1
    rw [max_eq_left hnext, max_eq_left hle1, one_pow]
  · push Not at hle1
    obtain ⟨j₀, hj₀⟩ := val_P_exists_eq D v hx hsep (cartierIterF D f n)
    have hj₀_zero : (j₀ : ℕ) = 0 := by
      by_contra hne
      exact hnlock ⟨hle1, j₀, Nat.pos_of_ne_zero hne, hj₀⟩
    have hj₀_eq : j₀ = ⟨0, hp.out.pos⟩ := Fin.ext hj₀_zero
    subst hj₀_eq
    have hu_pow_eq : v (cartierIterU D f n) ^ p = v (cartierIterF D f n) := hj₀
    have hu_gt1 : 1 < v (cartierIterU D f n) := by
      by_contra hu_le
      push Not at hu_le
      have h1 : v (cartierIterU D f n) ^ p ≤ 1 := pow_le_one' hu_le p
      rw [hu_pow_eq] at h1
      exact not_lt_of_ge h1 hle1
    let rem : F := cartierIterF D f n - (cartierIterU D f n) ^ p
    have hfnext_eq : cartierIterF D f (n + 1) = rem + cartierIterU D f n := by
      rw [cartierIterF_succ, wp]
      ring
    have hPrem : ∀ i : Fin p, D.P i rem = if (i : ℕ) = 0 then 0 else D.P i (cartierIterF D f n) := by
      intro i
      simp only [rem, D.P_sub]
      by_cases hi0 : (i : ℕ) = 0
      · have hi_eq : i = ⟨0, hp.out.pos⟩ := Fin.ext hi0
        subst hi_eq
        simp only [↓reduceIte]
        change D.P0 (cartierIterF D f n) - D.P0 ((D.P0 (cartierIterF D f n)) ^ p) = 0
        rw [D.P0_pow, sub_self]
      · simp only [hi0, ↓reduceIte, D.Pi_pow_eq_zero (Nat.pos_of_ne_zero hi0), sub_zero]
    by_cases hrem_gt : v (cartierIterU D f n) < v rem
    · left
      have hv_next : v (cartierIterF D f (n + 1)) = v rem := by
        rw [hfnext_eq, v.map_add_of_distinct_val hrem_gt.ne', max_eq_left hrem_gt.le]
      have hv_next_gt1 : 1 < v (cartierIterF D f (n + 1)) := by
        rw [hv_next]
        exact hu_gt1.trans hrem_gt
      obtain ⟨i₁, hi₁⟩ := val_P_exists_eq D v hx hsep rem
      have hi₁_pos : 0 < (i₁ : ℕ) := by
        by_contra h0
        have hi₁0 : (i₁ : ℕ) = 0 := by omega
        simp only [hPrem i₁, hi₁0, ↓reduceIte, Valuation.map_zero, zero_pow hp.out.ne_zero] at hi₁
        have hrem_pos : 0 < v rem := lt_trans zero_lt_one (hu_gt1.trans hrem_gt)
        exact hrem_pos.ne hi₁
      have hi₁_ne : (i₁ : ℕ) ≠ 0 := Nat.ne_of_gt hi₁_pos
      have hi₁_rem : v (D.P i₁ (cartierIterF D f n)) ^ p = v rem := by
        simpa only [hPrem i₁, hi₁_ne, ↓reduceIte] using hi₁
      have hPi₁_u_lt : v (D.P i₁ (cartierIterU D f n)) < v (D.P i₁ (cartierIterF D f n)) := by
        refine lt_of_pow_lt_pow_g0 (k := p) ?_
        calc v (D.P i₁ (cartierIterU D f n)) ^ p
            ≤ v (cartierIterU D f n) := val_P_pow_le D v hx hsep (cartierIterU D f n) i₁
          _ < v rem := hrem_gt
          _ = v (D.P i₁ (cartierIterF D f n)) ^ p := hi₁_rem.symm
      refine ⟨hv_next_gt1, i₁, hi₁_pos, ?_⟩
      simp only [P_cartierIterF_succ, hi₁_ne, ↓reduceIte]
      rw [v.map_add_of_distinct_val hPi₁_u_lt.ne', max_eq_left hPi₁_u_lt.le, hi₁_rem, hv_next]
    · right
      push Not at hrem_gt
      have hv_next_le : v (cartierIterF D f (n + 1)) ≤ v (cartierIterU D f n) := by
        rw [hfnext_eq]
        exact (v.map_add _ _).trans (max_le hrem_gt le_rfl)
      have hmax_le : max 1 (v (cartierIterF D f (n + 1))) ≤ v (cartierIterU D f n) :=
        max_le hu_gt1.le hv_next_le
      calc (max 1 (v (cartierIterF D f (n + 1)))) ^ p
          ≤ v (cartierIterU D f n) ^ p := pow_le_pow_left' hmax_le p
        _ = v (cartierIterF D f n) := hu_pow_eq
        _ = max 1 (v (cartierIterF D f n)) := (max_eq_right hle1.le).symm

/-- Iterated geometric contraction when no step `k ≤ n` is locked:
`(max 1 (v f_n))^(p^n) ≤ max 1 (v f_0)`. -/
theorem cartierIterF_contraction_iterate (D : CartierData p F) (v : Valuation F Γ₀)
    (hx : v D.x ≤ 1) (hsep : pLinearIndepRes v p hx) (f : F) (n : ℕ)
    (hnlock : ∀ k ≤ n, ¬ IsLocked D v (cartierIterF D f k)) :
    (max 1 (v (cartierIterF D f n))) ^ (p ^ n) ≤ max 1 (v f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := cartierIterF_dichotomy D v hx hsep f n (hnlock n (Nat.le_succ n))
    have hcontract : (max 1 (v (cartierIterF D f (n + 1)))) ^ p ≤ max 1 (v (cartierIterF D f n)) :=
      hstep.resolve_left (hnlock (n + 1) le_rfl)
    calc (max 1 (v (cartierIterF D f (n + 1)))) ^ (p ^ (n + 1))
        = ((max 1 (v (cartierIterF D f (n + 1)))) ^ p) ^ (p ^ n) := by
          rw [pow_succ', pow_mul]
      _ ≤ (max 1 (v (cartierIterF D f n))) ^ (p ^ n) := pow_le_pow_left' hcontract _
      _ ≤ max 1 (v f) := ih fun k hk => hnlock k (hk.trans (Nat.le_succ n))

/-! #### Rank-one real-valued additive specialization (`M_n = max(0, -v_η(f_n))`) -/

/-- For a rank-one multiplicative valuation `v : Valuation F (WithZero (Multiplicative ℝ))`,
`negAddVal v f = max(0, -v_η(f)) ∈ ℝ` is the nonnegative pole-order magnitude `M(f)`. -/
def negAddVal (v : Valuation F (WithZero (Multiplicative ℝ))) (f : F) : ℝ :=
  max 0 (if h : v f = 0 then 0 else Multiplicative.toAdd (WithZero.unzero h))

lemma negAddVal_nonneg (v : Valuation F (WithZero (Multiplicative ℝ))) (f : F) :
    0 ≤ negAddVal v f :=
  le_max_left _ _

lemma negAddVal_eq_zero_of_le_one (v : Valuation F (WithZero (Multiplicative ℝ))) {f : F}
    (hle : v f ≤ 1) : negAddVal v f = 0 := by
  unfold negAddVal
  by_cases h0 : v f = 0
  · simp [h0]
  · simp only [h0, ↓reduceDIte]
    have hcoe := WithZero.coe_unzero h0
    have hle' : Multiplicative.toAdd (WithZero.unzero h0) ≤ (0 : ℝ) := by
      have h1 : ((WithZero.unzero h0 : Multiplicative ℝ) : WithZero (Multiplicative ℝ)) ≤
          ((Multiplicative.ofAdd (0 : ℝ) : Multiplicative ℝ) : WithZero (Multiplicative ℝ)) := by
        simpa [hcoe] using hle
      exact WithZero.coe_le_coe.mp h1
    exact max_eq_left hle'

lemma max_one_val_eq_coe_negAddVal (v : Valuation F (WithZero (Multiplicative ℝ))) (f : F) :
    max 1 (v f) = ((Multiplicative.ofAdd (negAddVal v f) : Multiplicative ℝ) :
      WithZero (Multiplicative ℝ)) := by
  by_cases h0 : v f = 0
  · rw [h0, max_eq_left zero_le]
    simp [negAddVal, h0]
  · have hcoe := (WithZero.coe_unzero h0).symm
    set r : ℝ := Multiplicative.toAdd (WithZero.unzero h0)
    have hvf : v f = ((Multiplicative.ofAdd r : Multiplicative ℝ) : WithZero (Multiplicative ℝ)) :=
      hcoe
    have h1 : (1 : WithZero (Multiplicative ℝ)) =
        ((Multiplicative.ofAdd (0 : ℝ) : Multiplicative ℝ) : WithZero (Multiplicative ℝ)) := rfl
    have hM : negAddVal v f = max 0 r := by simp [negAddVal, h0, r]
    rw [hM, hvf, h1]
    rcases le_total (0 : ℝ) r with hr | hr
    · have hle : ((Multiplicative.ofAdd (0 : ℝ) : Multiplicative ℝ) :
          WithZero (Multiplicative ℝ)) ≤
          ((Multiplicative.ofAdd r : Multiplicative ℝ) : WithZero (Multiplicative ℝ)) :=
        WithZero.coe_le_coe.mpr hr
      rw [max_eq_right hle, max_eq_right hr]
    · have hle : ((Multiplicative.ofAdd r : Multiplicative ℝ) :
          WithZero (Multiplicative ℝ)) ≤
          ((Multiplicative.ofAdd (0 : ℝ) : Multiplicative ℝ) : WithZero (Multiplicative ℝ)) :=
        WithZero.coe_le_coe.mpr hr
      rw [max_eq_left hle, max_eq_left hr]

/-- **Lemma 4.7 (`lem:dichotomy`, exact real-valued statement):**
With `M_n = max(0, -v_η(f_n))`:
1. `v_η(f_n) ≥ 0 → v_η(f_{n+1}) ≥ 0` (and `M_{n+1} = 0`),
2. `f_n` locked `→ f_{n+1}` locked and `v_η(f_{n+1}) = v_η(f_n)` (`M_{n+1} = M_n`),
3. otherwise `f_{n+1}` is locked or `M_{n+1} ≤ M_n / p`. -/
theorem dichotomy_real (D : CartierData p F)
    (v : Valuation F (WithZero (Multiplicative ℝ)))
    (hx : v D.x ≤ 1) (hsep : pLinearIndepRes v p hx) (f : F) (n : ℕ) :
    (v (cartierIterF D f n) ≤ 1 →
        v (cartierIterF D f (n + 1)) ≤ 1 ∧ negAddVal v (cartierIterF D f (n + 1)) = 0) ∧
    (IsLocked D v (cartierIterF D f n) →
        IsLocked D v (cartierIterF D f (n + 1)) ∧
          v (cartierIterF D f (n + 1)) = v (cartierIterF D f n) ∧
          negAddVal v (cartierIterF D f (n + 1)) = negAddVal v (cartierIterF D f n)) ∧
    (¬ IsLocked D v (cartierIterF D f n) →
        IsLocked D v (cartierIterF D f (n + 1)) ∨
          negAddVal v (cartierIterF D f (n + 1)) ≤ negAddVal v (cartierIterF D f n) / (p : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    have h1 := cartierIterF_le_one_of_le_one D v hx hsep f n hle
    exact ⟨h1, negAddVal_eq_zero_of_le_one v h1⟩
  · intro hlock
    obtain ⟨hlock', hveq⟩ := cartierIterF_locked_of_locked D v hx hsep f n hlock
    refine ⟨hlock', hveq, ?_⟩
    have hM : ((Multiplicative.ofAdd (negAddVal v (cartierIterF D f (n + 1))) :
          Multiplicative ℝ) : WithZero (Multiplicative ℝ)) =
        ((Multiplicative.ofAdd (negAddVal v (cartierIterF D f n)) :
          Multiplicative ℝ) : WithZero (Multiplicative ℝ)) := by
      rw [← max_one_val_eq_coe_negAddVal, ← max_one_val_eq_coe_negAddVal, hveq]
    exact WithZero.coe_inj.mp hM
  · intro hnlock
    rcases cartierIterF_dichotomy D v hx hsep f n hnlock with hlock' | hpow
    · exact Or.inl hlock'
    · right
      rw [max_one_val_eq_coe_negAddVal, max_one_val_eq_coe_negAddVal] at hpow
      rw [← WithZero.coe_pow, WithZero.coe_le_coe, ← ofAdd_nsmul, Multiplicative.ofAdd_le,
        nsmul_eq_mul] at hpow
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
      exact (le_div_iff₀ hp_pos).mpr (by linarith)

/-- **Geometric contraction in `ℝ`:**
If no iterate `f_k` (`k ≤ n`) is locked at `η`, then `M_n ≤ M_0 / p^n`. -/
theorem contraction_real_iterate (D : CartierData p F)
    (v : Valuation F (WithZero (Multiplicative ℝ)))
    (hx : v D.x ≤ 1) (hsep : pLinearIndepRes v p hx) (f : F) (n : ℕ)
    (hnlock : ∀ k ≤ n, ¬ IsLocked D v (cartierIterF D f k)) :
    negAddVal v (cartierIterF D f n) ≤ negAddVal v f / (p : ℝ) ^ n := by
  have hpow := cartierIterF_contraction_iterate D v hx hsep f n hnlock
  rw [max_one_val_eq_coe_negAddVal, max_one_val_eq_coe_negAddVal] at hpow
  rw [← WithZero.coe_pow, WithZero.coe_le_coe, ← ofAdd_nsmul, Multiplicative.ofAdd_le,
    nsmul_eq_mul, Nat.cast_pow] at hpow
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp.out.pos) n
  exact (le_div_iff₀ hpn_pos).mpr (by linarith)

end Lemma47Dichotomy

section Lemma48LockNoSplit

variable {p : ℕ} [hp : Fact p.Prime] {L' : Type u} [Field L'] [CharP L' p]
variable {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

private lemma inv_mul_mem_valRing_of_le (v : Valuation L' Γ₀) {c x : L'} (hc : c ≠ 0)
    (h : v x ≤ v c) : c⁻¹ * x ∈ ValRing v := by
  change v (c⁻¹ * x) ≤ 1
  rw [Valuation.map_mul, map_inv₀]
  have hvc : 0 < v c := lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff v).mpr hc))
  exact (inv_mul_le_one₀ hvc).mpr h

omit hp in
/-- **Reduction derivative witness (Lemma 4.8):**
If a normalized Taylor series `∑ a_n Z^n` (`v(a_n) ≤ v(c)`) has nonzero formal derivative in
`ResField v[[Z]]`, then there exists `m_0 ≥ 1` with `p ∤ m_0` and `v(a_{m_0}) = v(c)`. -/
theorem exists_not_dvd_of_deriv_ne_zero (v : Valuation L' Γ₀) {a : ℕ → L'} {c : L'} (hc : c ≠ 0)
    (hbound : ∀ n : ℕ, v (a n) ≤ v c)
    (hderiv : ∃ n : ℕ,
      ((n + 1 : ℕ) : ResField v) *
        resMap v ⟨c⁻¹ * a (n + 1), inv_mul_mem_valRing_of_le v hc (hbound (n + 1))⟩ ≠ 0) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ¬ p ∣ m₀ ∧ v (a m₀) = v c := by
  obtain ⟨n, hn⟩ := hderiv
  refine ⟨n + 1, Nat.succ_pos n, ?_, ?_⟩
  · intro hdvd
    have hzero : ((n + 1 : ℕ) : ResField v) = 0 := by
      obtain ⟨q, hq⟩ := hdvd
      have hchar : (p : ResField v) = 0 := by
        have h1 : (resMap v) ((p : ℕ) : ValRing v) = (p : ResField v) := map_natCast (resMap v) p
        have h2 : ((p : ℕ) : ValRing v) = 0 := by
          ext
          simp
        rw [h2, map_zero] at h1
        exact h1.symm
      rw [hq, Nat.cast_mul, hchar, zero_mul]
    rw [hzero, zero_mul] at hn
    exact hn rfl
  · have hres_ne :
        resMap v ⟨c⁻¹ * a (n + 1), inv_mul_mem_valRing_of_le v hc (hbound (n + 1))⟩ ≠ 0 :=
      right_ne_zero_of_mul hn
    have hv1 : v (c⁻¹ * a (n + 1)) = 1 := (resMap_ne_zero_iff v _).mp hres_ne
    rw [Valuation.map_mul, map_inv₀] at hv1
    have hvc : v c ≠ 0 := (Valuation.ne_zero_iff v).mpr hc
    calc v (a (n + 1)) = v c * ((v c)⁻¹ * v (a (n + 1))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hvc, one_mul]
      _ = v c * 1 := by rw [hv1]
      _ = v c := mul_one _

omit [CharP L' p] in
/-- **Exponential coefficient blowup under formal `℘(y) = f` (core of Lemma 4.8):**
If `y^p - y = f` coefficientwise on `n ≥ 1`, `v(a_n) ≤ μ` with `1 < μ`, and some `m_0 ≥ 1`
with `p ∤ m_0` attains `v(a_{m_0}) = μ`, then `v(y_{p^k m_0}) = μ^{p^k}` for every `k : ℕ`. -/
theorem locked_pow_coeff_growth (v : Valuation L' Γ₀) {y a : ℕ → L'} {μ : Γ₀}
    (hμ : 1 < μ) (hbound : ∀ n : ℕ, v (a n) ≤ μ)
    {m₀ : ℕ} (hm₀_pos : 0 < m₀) (hndvd : ¬ p ∣ m₀) (hattain : v (a m₀) = μ)
    (hwp : ∀ n : ℕ, n ≠ 0 → wpCoeffNat p y n = a n) :
    ∀ k : ℕ, v (y (p ^ k * m₀)) = μ ^ (p ^ k) := by
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, pow_one]
    rw [formal_as_not_dvd_nat (hwp m₀ (Nat.ne_of_gt hm₀_pos)) hndvd, Valuation.map_neg, hattain]
  | succ k ih =>
    set n : ℕ := p ^ (k + 1) * m₀
    have hn_ne : n ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (Nat.ne_of_gt hm₀_pos)
    have hdvd : p ∣ n := by
      refine ⟨p ^ k * m₀, ?_⟩
      simp only [n, pow_succ', mul_assoc]
    have hdiv : n / p = p ^ k * m₀ := by
      have hrew : n = p * (p ^ k * m₀) := by simp only [n, pow_succ', mul_assoc]
      rw [hrew, Nat.mul_div_cancel_left _ hp.out.pos]
    have h0 := hwp n hn_ne
    simp only [wpCoeffNat, frobCoeffNat, hdvd, ↓reduceIte, hdiv] at h0
    have hyn : y n = (y (p ^ k * m₀)) ^ p - a n := by
      calc y n = (y (p ^ k * m₀)) ^ p - ((y (p ^ k * m₀)) ^ p - y n) := by ring
        _ = (y (p ^ k * m₀)) ^ p - a n := by rw [h0]
    have hpow_gt : 1 < p ^ (k + 1) := by
      calc 1 < p := hp.out.one_lt
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.out.pos (Nat.succ_pos k)
    have ha_lt : v (a n) < v ((y (p ^ k * m₀)) ^ p) := by
      rw [Valuation.map_pow, ih, ← pow_mul, ← pow_succ]
      exact (hbound n).trans_lt (by simpa using pow_lt_pow_right_of_one_lt_g0 hμ hpow_gt)
    have hne : v ((y (p ^ k * m₀)) ^ p) ≠ v (-a n) := by
      rw [Valuation.map_neg]
      exact ha_lt.ne'
    rw [hyn, sub_eq_add_neg, v.map_add_of_distinct_val hne,
      Valuation.map_neg, max_eq_left ha_lt.le, Valuation.map_pow, ih, ← pow_mul, ← pow_succ]

omit [CharP L' p] in
/-- **Lemma 4.8 (`lem:locknosplit`, arbitrary-rank Gauss-norm form):**
Matching the paper's proof directly: if `f = ∑ a_n Z^n` has `v_D(f) = μ > 1` attained at a
prime-to-`p` index `m_0`, then no formal solution `y` attaining a Gauss maximum satisfies
`wpCoeffNat p y n = a n` for all `n : ℕ`. -/
theorem locknosplit_of_attained_gauss_norm (v : Valuation L' Γ₀) {y a : ℕ → L'} {μ : Γ₀}
    (hμ : 1 < μ) (hbound : ∀ n : ℕ, v (a n) ≤ μ)
    {m₀ : ℕ} (hndvd : ¬ p ∣ m₀) (hattain : v (a m₀) = μ)
    (hwp : ∀ n : ℕ, wpCoeffNat p y n = a n)
    (hmax : ∃ n₀ : ℕ, ∀ n : ℕ, v (y n) ≤ v (y n₀)) : False := by
  obtain ⟨n₀, hn₀⟩ := hmax
  have hy_m0 : y m₀ = -a m₀ := formal_as_not_dvd_nat (hwp m₀) hndvd
  have hM_ge : μ ≤ v (y n₀) := by
    rw [← hattain, ← Valuation.map_neg, ← hy_m0]
    exact hn₀ m₀
  have hM_gt1 : 1 < v (y n₀) := hμ.trans_le hM_ge
  have hM_lt_pow : v (y n₀) < v (y n₀) ^ p := by
    simpa using pow_lt_pow_right_of_one_lt_g0 hM_gt1 hp.out.one_lt
  have hpn0 := hwp (p * n₀)
  have hdvd : p ∣ p * n₀ := dvd_mul_right p n₀
  have hdiv : (p * n₀) / p = n₀ := Nat.mul_div_cancel_left n₀ hp.out.pos
  simp only [wpCoeffNat, frobCoeffNat, hdvd, ↓reduceIte, hdiv] at hpn0
  have hpow_eq : (y n₀) ^ p = a (p * n₀) + y (p * n₀) := by
    calc (y n₀) ^ p = ((y n₀) ^ p - y (p * n₀)) + y (p * n₀) := by ring
      _ = a (p * n₀) + y (p * n₀) := by rw [hpn0]
  have hle : v ((y n₀) ^ p) ≤ v (y n₀) := by
    rw [hpow_eq]
    exact (v.map_add _ _).trans (max_le ((hbound (p * n₀)).trans hM_ge) (hn₀ (p * n₀)))
  rw [Valuation.map_pow] at hle
  exact not_lt_of_ge hle hM_lt_pow

omit [CharP L' p] in
/-- **Lemma 4.8 (`lem:locknosplit`, rank-one full open-disc analyticity):**
Over a rank-one valued field `(L', v)` (`v : Valuation L' (WithZero (Multiplicative ℝ))`),
if `f = ∑ a_n Z^n` has `v_D(f) = μ > 1` attained at a prime-to-`p` index `m_0 ≥ 1`, then there is
NO analytic function `y = ∑ y_n Z^n` on the open disc `D = {v(Z) < 1}` (convergent on every closed
subdisc `v(Z) ≤ r < 1`) satisfying `wpCoeffNat p y n = a n` for all `n ≥ 1`. -/
theorem locknosplit_of_analytic_openDisc
    (v : Valuation L' (WithZero (Multiplicative ℝ))) {y a : ℕ → L'}
    {μ : WithZero (Multiplicative ℝ)}
    (hμ : 1 < μ) (hbound : ∀ n : ℕ, v (a n) ≤ μ)
    {m₀ : ℕ} (hm₀_pos : 0 < m₀) (hndvd : ¬ p ∣ m₀) (hattain : v (a m₀) = μ)
    (hwp : ∀ n : ℕ, n ≠ 0 → wpCoeffNat p y n = a n)
    (hanalytic : ∀ r : WithZero (Multiplicative ℝ), r < 1 →
      ∃ B : WithZero (Multiplicative ℝ), ∀ n : ℕ, v (y n) * r ^ n ≤ B) : False := by
  have hμ_ne : μ ≠ 0 := (lt_trans zero_lt_one hμ).ne'
  set M : ℝ := Multiplicative.toAdd (WithZero.unzero hμ_ne)
  have hμ_coe : μ = ((Multiplicative.ofAdd M : Multiplicative ℝ) : WithZero (Multiplicative ℝ)) := by
    simp [M]
  have hM_pos : 0 < M := by
    have h1 : ((Multiplicative.ofAdd (0 : ℝ) : Multiplicative ℝ) : WithZero (Multiplicative ℝ)) <
        ((Multiplicative.ofAdd M : Multiplicative ℝ) : WithZero (Multiplicative ℝ)) := by
      simpa [← hμ_coe] using hμ
    exact WithZero.coe_lt_coe.mp h1
  have hm₀_real : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_pos
  set ε : ℝ := M / (2 * (m₀ : ℝ))
  have hε_pos : 0 < ε := div_pos hM_pos (by positivity)
  set r : WithZero (Multiplicative ℝ) :=
    ((Multiplicative.ofAdd (-ε) : Multiplicative ℝ) : WithZero (Multiplicative ℝ))
  have hr_lt1 : r < 1 := WithZero.coe_lt_coe.mpr (show -ε < 0 by linarith)
  obtain ⟨B, hB⟩ := hanalytic r hr_lt1
  have hgrowth := locked_pow_coeff_growth v hμ hbound hm₀_pos hndvd hattain hwp
  have hbound_real : ∀ k : ℕ,
      ((Multiplicative.ofAdd (((p : ℝ) ^ k) * (M / 2)) : Multiplicative ℝ) :
        WithZero (Multiplicative ℝ)) ≤ B := by
    intro k
    have hk := hB (p ^ k * m₀)
    rw [hgrowth k, hμ_coe] at hk
    have hlhs :
        (((Multiplicative.ofAdd M : Multiplicative ℝ) : WithZero (Multiplicative ℝ)) ^ (p ^ k)) *
          r ^ (p ^ k * m₀) =
        ((Multiplicative.ofAdd (((p : ℝ) ^ k) * (M / 2)) : Multiplicative ℝ) :
          WithZero (Multiplicative ℝ)) := by
      rw [← WithZero.coe_pow, ← WithZero.coe_pow, ← WithZero.coe_mul]
      congr 1
      simp only [← ofAdd_nsmul, ← ofAdd_add, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
      congr 1
      have hcancel : (m₀ : ℝ) * (-ε) = -(M / 2) := by
        simp only [ε]
        field_simp [hm₀_real.ne']
      calc (p : ℝ) ^ k * M + (p : ℝ) ^ k * (m₀ : ℝ) * -ε
          = (p : ℝ) ^ k * (M + (m₀ : ℝ) * (-ε)) := by ring
        _ = (p : ℝ) ^ k * (M + -(M / 2)) := by rw [hcancel]
        _ = (p : ℝ) ^ k * (M / 2) := by ring
    rwa [hlhs] at hk
  by_cases hB0 : B = 0
  · have h0 := hbound_real 0
    rw [hB0] at h0
    exact not_lt_of_ge h0 (WithZero.zero_lt_coe _)
  · set b : ℝ := Multiplicative.toAdd (WithZero.unzero hB0)
    have hB_coe : B = ((Multiplicative.ofAdd b : Multiplicative ℝ) : WithZero (Multiplicative ℝ)) := by
      simp [b]
    obtain ⟨k, hk⟩ := exists_nat_gt (b / (M / 2))
    have hnat_all : ∀ m : ℕ, m ≤ p ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hp2 : 2 ≤ p := hp.out.two_le
        have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
        calc m + 1 ≤ p ^ m + 1 := Nat.add_le_add_right ih 1
          _ ≤ p ^ m + p ^ m := Nat.add_le_add_left h1 _
          _ = 2 * p ^ m := by ring
          _ ≤ p * p ^ m := Nat.mul_le_mul_right _ hp2
          _ = p ^ (m + 1) := by rw [pow_succ']
    have hpk : (k : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast hnat_all k
    have hM2_pos : 0 < M / 2 := half_pos hM_pos
    have hgt : b < (p : ℝ) ^ k * (M / 2) := by
      have h1 : b < (k : ℝ) * (M / 2) := (div_lt_iff₀ hM2_pos).mp hk
      exact h1.trans_le (mul_le_mul_of_nonneg_right hpk hM2_pos.le)
    have hle := hbound_real k
    rw [hB_coe, WithZero.coe_le_coe] at hle
    exact not_lt_of_ge hle hgt

omit [CharP L' p] in
/-- **Lemma 4.8 (`lem:locknosplit`, rank-one bounded corollary):**
In particular, no bounded power series `y` satisfies `wpCoeffNat p y n = a n` for `n ≥ 1`. -/
theorem locknosplit_of_bounded_rankOne
    (v : Valuation L' (WithZero (Multiplicative ℝ))) {y a : ℕ → L'}
    {μ : WithZero (Multiplicative ℝ)}
    (hμ : 1 < μ) (hbound : ∀ n : ℕ, v (a n) ≤ μ)
    {m₀ : ℕ} (hm₀_pos : 0 < m₀) (hndvd : ¬ p ∣ m₀) (hattain : v (a m₀) = μ)
    (hwp : ∀ n : ℕ, n ≠ 0 → wpCoeffNat p y n = a n)
    (hbdd : ∃ B : WithZero (Multiplicative ℝ), ∀ n : ℕ, v (y n) ≤ B) : False := by
  obtain ⟨B, hB⟩ := hbdd
  refine locknosplit_of_analytic_openDisc v hμ hbound hm₀_pos hndvd hattain hwp ?_
  intro r hr
  refine ⟨B, fun n => ?_⟩
  have hrn : r ^ n ≤ 1 := pow_le_one' hr.le n
  calc v (y n) * r ^ n ≤ v (y n) * 1 := mul_le_mul' le_rfl hrn
    _ = v (y n) := mul_one _
    _ ≤ B := hB n

end Lemma48LockNoSplit

/-! ## Section 4.4: Lemma 4.11 (`lem:cramer`) — Weighted Cramer-Minor Projection Isometry -/

section Lemma411Cramer

variable {F : Type u} [Field F] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable {V : Type w} [AddCommGroup V] [Module F V]
variable {R : ℕ} {I : Type*}

/-- The evaluation matrix `B = (c_n(b_k))_{n ∈ I, k < R}`. -/
def evalMatrix (b : Module.Basis (Fin R) F V) (c : I → (V →ₗ[F] F)) : Matrix I (Fin R) F :=
  fun n k => c n (b k)

/-- The `R × R` submatrix `B_e = (c_{e(r)}(b_k))_{r, k < R}` indexed by `e : Fin R → I`. -/
def evalSubMatrix (b : Module.Basis (Fin R) F V) (c : I → (V →ₗ[F] F)) (e : Fin R → I) :
    Matrix (Fin R) (Fin R) F :=
  (evalMatrix b c).submatrix e id

/-- **Exact Cramer Expansion Identity (pure linear algebra over any field `F`):**
For any row selection `e : Fin R → I`, any `n : I`, and any `h : V`,
`det(B_e) * c_n(h) = ∑_{r < R} det(B_{update e r n}) * c_{e(r)}(h)`. -/
theorem cramer_eval_identity (b : Module.Basis (Fin R) F V) (c : I → (V →ₗ[F] F))
    (e : Fin R → I) (n : I) (h : V) :
    (evalSubMatrix b c e).det * c n h =
      ∑ r : Fin R, (evalSubMatrix b c (Function.update e r n)).det * c (e r) h := by
  let Be : Matrix (Fin R) (Fin R) F := evalSubMatrix b c e
  let M : Matrix (Fin R) (Fin R) F := Be.transpose
  let u : Fin R → F := fun k => evalMatrix b c n k
  have hmc : M.mulVec (M.cramer u) = M.det • u := Matrix.mulVec_cramer M u
  have hdetM : M.det = Be.det := Matrix.det_transpose Be
  have hrepr : ∀ m : I, c m h = ∑ k : Fin R, b.repr h k * evalMatrix b c m k := by
    intro m
    conv_lhs => rw [← b.sum_repr h]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  have hcramer_eq : ∀ r : Fin R,
      M.cramer u r = (evalSubMatrix b c (Function.update e r n)).det := by
    intro r
    rw [Matrix.cramer_apply, Matrix.updateCol_transpose, Matrix.det_transpose]
    congr 1
    ext i k
    by_cases hir : i = r
    · subst hir
      simp [Be, evalSubMatrix, u]
    · simp [Be, evalSubMatrix, Matrix.updateRow_ne hir, Function.update_of_ne hir]
  calc Be.det * c n h
      = Be.det * ∑ k : Fin R, b.repr h k * u k := by rw [hrepr n]
    _ = ∑ k : Fin R, b.repr h k * (M.det • u) k := by
          rw [Finset.mul_sum, hdetM]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
    _ = ∑ k : Fin R, b.repr h k * (M.mulVec (M.cramer u)) k := by rw [hmc]
    _ = ∑ k : Fin R, ∑ r : Fin R, b.repr h k * (Be r k * M.cramer u r) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.mulVec, dotProduct, M, Matrix.transpose_apply, Finset.mul_sum]
    _ = ∑ r : Fin R, ∑ k : Fin R, M.cramer u r * (b.repr h k * Be r k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
          ring
    _ = ∑ r : Fin R, (evalSubMatrix b c (Function.update e r n)).det * c (e r) h := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum, hcramer_eq r, hrepr (e r)]
          rfl

/-- Valuation of a minor is invariant under permuting the row tuple `e`. -/
theorem val_evalSubMatrix_det_comp_equiv (b : Module.Basis (Fin R) F V) (c : I → (V →ₗ[F] F))
    (v : Valuation F Γ₀) (e : Fin R → I) (σ : Equiv.Perm (Fin R)) :
    v (evalSubMatrix b c (e ∘ σ)).det = v (evalSubMatrix b c e).det := by
  have hsub : evalSubMatrix b c (e ∘ σ) = (evalSubMatrix b c e).submatrix σ id := rfl
  rw [hsub, Matrix.det_permute, Valuation.map_mul, val_intUnits_eq_one, one_mul]

/-- Non-injective row selections have zero determinant. -/
theorem evalSubMatrix_det_eq_zero_of_not_injective (b : Module.Basis (Fin R) F V)
    (c : I → (V →ₗ[F] F)) {e : Fin R → I} (hni : ¬ Function.Injective e) :
    (evalSubMatrix b c e).det = 0 := by
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨r₁, r₂, heq, hne⟩ := hni
  refine Matrix.det_zero_of_row_eq hne ?_
  ext k
  simp [evalSubMatrix, heq]

/-- **Lemma 4.11 (`lem:cramer`, general abstract weights `W : I → Γ₀ˣ`):**
If `e : Fin R → I` maximizes `v(det B_σ) * ∏ r, W(σ r)` among all injective `σ : Fin R → I`
(equivalently all `R`-element subsets `Λ ⊆ I`) and `det B_e ≠ 0`, then for every `h ∈ V`
and every `n ∈ I`,
`W(n) * v(c_n(h)) ≤ max_{r < R} (W(e r) * v(c_{e(r)}(h)))`,
so the weighted sup norm over all of `I` equals the weighted sup norm over `Λ = image e`. -/
theorem cramer_weighted_isometry [Fintype I] [DecidableEq I]
    (b : Module.Basis (Fin R) F V) (c : I → (V →ₗ[F] F))
    (v : Valuation F Γ₀) (W : I → Γ₀ˣ) (e : Fin R → I)
    (hdet : (evalSubMatrix b c e).det ≠ 0)
    (hmax : ∀ σ : Fin R → I, Function.Injective σ →
      v (evalSubMatrix b c σ).det * ∏ r : Fin R, (W (σ r) : Γ₀) ≤
        v (evalSubMatrix b c e).det * ∏ r : Fin R, (W (e r) : Γ₀))
    (h : V) :
    supZero (Finset.univ : Finset I) (fun n => (W n : Γ₀) * v (c n h)) =
      supZero (Finset.univ.image e) (fun m => (W m : Γ₀) * v (c m h)) := by
  have hmax_all : ∀ σ : Fin R → I,
      v (evalSubMatrix b c σ).det * ∏ r : Fin R, (W (σ r) : Γ₀) ≤
        v (evalSubMatrix b c e).det * ∏ r : Fin R, (W (e r) : Γ₀) := by
    intro σ
    by_cases hinj : Function.Injective σ
    · exact hmax σ hinj
    · rw [evalSubMatrix_det_eq_zero_of_not_injective b c hinj, Valuation.map_zero, zero_mul]
      exact zero_le
  have hratio : ∀ (n : I) (r : Fin R),
      v (evalSubMatrix b c (Function.update e r n)).det * (W n : Γ₀) ≤
        v (evalSubMatrix b c e).det * (W (e r) : Γ₀) := by
    intro n r
    have hprod_upd :
        ∏ j : Fin R, (W (Function.update e r n j) : Γ₀) =
          (W n : Γ₀) * ∏ j ∈ Finset.univ.erase r, (W (e j) : Γ₀) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => (W (Function.update e r n j) : Γ₀))
        (Finset.mem_univ r)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hprod_e :
        ∏ j : Fin R, (W (e j) : Γ₀) =
          (W (e r) : Γ₀) * ∏ j ∈ Finset.univ.erase r, (W (e j) : Γ₀) :=
      (Finset.mul_prod_erase Finset.univ (fun j => (W (e j) : Γ₀)) (Finset.mem_univ r)).symm
    have hstep := hmax_all (Function.update e r n)
    rw [hprod_upd, hprod_e, ← mul_assoc, ← mul_assoc] at hstep
    have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase r, (W (e j) : Γ₀) := by
      refine Finset.prod_pos fun j _ => ?_
      exact lt_of_le_of_ne zero_le (Ne.symm (W (e j)).ne_zero)
    exact le_of_mul_le_mul_right hstep hrest_pos
  have hdet_pos : 0 < v (evalSubMatrix b c e).det :=
    lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff v).mpr hdet))
  refine le_antisymm ?_ (supZero_mono (Finset.subset_univ _) _)
  refine supZero_le fun n _ => ?_
  rw [supZero_image]
  refine le_of_mul_le_mul_left ?_ hdet_pos
  have hcr := congrArg v (cramer_eval_identity b c e n h)
  rw [Valuation.map_mul] at hcr
  have hlhs :
      v (evalSubMatrix b c e).det * ((W n : Γ₀) * v (c n h)) =
        (W n : Γ₀) * v (∑ r : Fin R, (evalSubMatrix b c (Function.update e r n)).det * c (e r) h) := by
    rw [← hcr, mul_left_comm]
  rw [hlhs, mul_supZero]
  have hsum_le :
      v (∑ r : Fin R, (evalSubMatrix b c (Function.update e r n)).det * c (e r) h) ≤
        supZero Finset.univ (fun r : Fin R =>
          v (evalSubMatrix b c (Function.update e r n)).det * v (c (e r) h)) :=
    val_sum_le_of_forall v _ _ fun r _ => by
      rw [Valuation.map_mul]
      exact le_supZero
        (f := fun r : Fin R => v (evalSubMatrix b c (Function.update e r n)).det * v (c (e r) h))
        (Finset.mem_univ r)
  calc (W n : Γ₀) * v (∑ r : Fin R, (evalSubMatrix b c (Function.update e r n)).det * c (e r) h)
      ≤ (W n : Γ₀) * supZero Finset.univ (fun r : Fin R =>
          v (evalSubMatrix b c (Function.update e r n)).det * v (c (e r) h)) :=
        mul_le_mul' le_rfl hsum_le
    _ = supZero Finset.univ (fun r : Fin R =>
          (W n : Γ₀) * (v (evalSubMatrix b c (Function.update e r n)).det * v (c (e r) h))) :=
        mul_supZero _ _ _
    _ ≤ supZero Finset.univ (fun r : Fin R =>
          v (evalSubMatrix b c e).det * ((W (e r) : Γ₀) * v (c (e r) h))) := by
        refine supZero_le fun r _ => ?_
        have hterm :
            (W n : Γ₀) * (v (evalSubMatrix b c (Function.update e r n)).det * v (c (e r) h)) ≤
              v (evalSubMatrix b c e).det * ((W (e r) : Γ₀) * v (c (e r) h)) := by
          calc (W n : Γ₀) * (v (evalSubMatrix b c (Function.update e r n)).det * v (c (e r) h))
              = (v (evalSubMatrix b c (Function.update e r n)).det * (W n : Γ₀)) * v (c (e r) h) := by
                rw [← mul_assoc, mul_comm (W n : Γ₀)]
            _ ≤ (v (evalSubMatrix b c e).det * (W (e r) : Γ₀)) * v (c (e r) h) :=
                mul_le_mul' (hratio n r) le_rfl
            _ = v (evalSubMatrix b c e).det * ((W (e r) : Γ₀) * v (c (e r) h)) := by
                rw [mul_assoc]
        exact hterm.trans (le_supZero
          (f := fun r : Fin R => v (evalSubMatrix b c e).det * ((W (e r) : Γ₀) * v (c (e r) h)))
          (Finset.mem_univ r))

/-- **Lemma 4.11 (`lem:cramer`, `ϖ^{w_n}` weighted form from `paper.tex`):**
When `(c_n)` are weighted by `ϖ^{w_n}` (`ϖ ∈ Fˣ`, `w : I → ℤ`), minimizing additive
`v(det B_Λ) + ∑_{n ∈ Λ} w_n v(ϖ)` (maximizing multiplicative `v(det B_Λ) * v(ϖ)^{∑_{n ∈ Λ} w_n}`)
yields `sup_{n ∈ I} v(ϖ^{w_n} c_n(h)) = sup_{m ∈ Λ} v(ϖ^{w_m} c_m(h))` for all `h ∈ V`. -/
theorem cramer_varpi_weighted_isometry [Fintype I] [DecidableEq I]
    (b : Module.Basis (Fin R) F V) (c : I → (V →ₗ[F] F))
    (v : Valuation F Γ₀) (ϖ : Fˣ) (w : I → ℤ) (e : Fin R → I)
    (hdet : (evalSubMatrix b c e).det ≠ 0)
    (hmax : ∀ σ : Fin R → I, Function.Injective σ →
      v (evalSubMatrix b c σ).det * (Units.mk0 (v (ϖ : F)) ((Valuation.ne_zero_iff v).mpr ϖ.ne_zero) ^
          (∑ r : Fin R, w (σ r)) : Γ₀ˣ) ≤
        v (evalSubMatrix b c e).det * (Units.mk0 (v (ϖ : F)) ((Valuation.ne_zero_iff v).mpr ϖ.ne_zero) ^
          (∑ r : Fin R, w (e r)) : Γ₀ˣ))
    (h : V) :
    supZero (Finset.univ : Finset I) (fun n => v (((ϖ ^ w n : Fˣ) : F) * c n h)) =
      supZero (Finset.univ.image e) (fun m => v (((ϖ ^ w m : Fˣ) : F) * c m h)) := by
  let uϖ : Γ₀ˣ := Units.mk0 (v (ϖ : F)) ((Valuation.ne_zero_iff v).mpr ϖ.ne_zero)
  let W : I → Γ₀ˣ := fun n => uϖ ^ (w n)
  have hW_prod : ∀ σ : Fin R → I,
      (∏ r : Fin R, (W (σ r) : Γ₀)) = ((uϖ ^ (∑ r : Fin R, w (σ r)) : Γ₀ˣ) : Γ₀) := by
    intro σ
    change (∏ r : Fin R, Units.coeHom Γ₀ (W (σ r))) = Units.coeHom Γ₀ (uϖ ^ (∑ r : Fin R, w (σ r)))
    rw [← map_prod]
    congr 1
    have hzprod : ∀ s : Finset (Fin R), ∏ r ∈ s, uϖ ^ w (σ r) = uϖ ^ (∑ r ∈ s, w (σ r)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
    exact hzprod Finset.univ
  have hW_val : ∀ n : I, v (((ϖ ^ w n : Fˣ) : F) * c n h) = (W n : Γ₀) * v (c n h) := by
    intro n
    rw [Valuation.map_mul]
    congr 1
    let φ : Fˣ →* Γ₀ˣ :=
      { toFun := fun x => Units.mk0 (v (x : F)) ((Valuation.ne_zero_iff v).mpr x.ne_zero)
        map_one' := by ext; simp
        map_mul' := fun x y => by ext; simp }
    exact congrArg Units.val (map_zpow φ ϖ (w n))
  have hmaxW : ∀ σ : Fin R → I, Function.Injective σ →
      v (evalSubMatrix b c σ).det * ∏ r : Fin R, (W (σ r) : Γ₀) ≤
        v (evalSubMatrix b c e).det * ∏ r : Fin R, (W (e r) : Γ₀) := by
    intro σ hσ
    rw [hW_prod σ, hW_prod e]
    exact hmax σ hσ
  have hiso := cramer_weighted_isometry b c v W e hdet hmaxW h
  simpa only [hW_val] using hiso

/-- **Lemma 4.11 (`lem:cramer`, unweighted case):**
If `e : Fin R → I` maximizes `v(det B_σ)` over all injective `σ` with `det B_e ≠ 0`, then
`sup_{n ∈ I} v(c_n(h)) = sup_{m ∈ Λ} v(c_m(h))` for all `h ∈ V`. -/
theorem cramer_unweighted_isometry [Fintype I] [DecidableEq I]
    (b : Module.Basis (Fin R) F V) (c : I → (V →ₗ[F] F))
    (v : Valuation F Γ₀) (e : Fin R → I)
    (hdet : (evalSubMatrix b c e).det ≠ 0)
    (hmax : ∀ σ : Fin R → I, Function.Injective σ →
      v (evalSubMatrix b c σ).det ≤ v (evalSubMatrix b c e).det)
    (h : V) :
    supZero (Finset.univ : Finset I) (fun n => v (c n h)) =
      supZero (Finset.univ.image e) (fun m => v (c m h)) := by
  have hiso := cramer_weighted_isometry b c v (fun _ => 1) e hdet
    (fun σ hσ => by simpa using hmax σ hσ) h
  simpa using hiso

/-- **Rank-`R` existence of a weighted Cramer-minor maximizer:**
Whenever the evaluation map `h ↦ (c_n(h))_{n ∈ I}` is injective (equivalently `B` has rank `R`),
there exists an injective `e : Fin R → I` with `det B_e ≠ 0` maximizing the weighted minor norm
`v(det B_σ) * ∏ r, W(σ r)` over all `σ : Fin R → I`. -/
theorem exists_cramer_maximizer_of_injective [Fintype I] [DecidableEq I]
    (b : Module.Basis (Fin R) F V)
    (c : I → (V →ₗ[F] F)) (v : Valuation F Γ₀) (W : I → Γ₀ˣ)
    (hinj : Function.Injective (fun h : V => fun n : I => c n h)) :
    ∃ e : Fin R → I, Function.Injective e ∧ (evalSubMatrix b c e).det ≠ 0 ∧
      ∀ σ : Fin R → I,
        v (evalSubMatrix b c σ).det * ∏ r : Fin R, (W (σ r) : Γ₀) ≤
          v (evalSubMatrix b c e).det * ∏ r : Fin R, (W (e r) : Γ₀) := by
  have hspan : Submodule.span F (Set.range (evalMatrix b c)) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ :=
      Submodule.exists_le_ker_of_lt_top (Submodule.span F (Set.range (evalMatrix b c)))
        (lt_top_iff_ne_top.mpr hne)
    let x : Fin R → F := fun k => φ (Pi.single k 1)
    have hφ_apply : ∀ u : Fin R → F, φ u = ∑ k : Fin R, u k * x k := by
      intro u
      have hu : u = ∑ k : Fin R, u k • Pi.single k (1 : F) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
    let h : V := ∑ k : Fin R, x k • b k
    have hh_ne : h ≠ 0 := by
      intro h0
      apply hφ_ne
      apply LinearMap.ext
      intro u
      rw [LinearMap.zero_apply, hφ_apply]
      have hx0 : ∀ k : Fin R, x k = 0 := by
        intro k
        have := congrArg (fun z => b.repr z k) h0
        simp [h, map_sum, map_smul, Finsupp.single_apply] at this
        exact this
      simp [hx0]
    have hch : (fun n : I => c n h) = (fun n : I => c n 0) := by
      funext n
      rw [map_zero]
      have hmem : evalMatrix b c n ∈ Submodule.span F (Set.range (evalMatrix b c)) :=
        Submodule.subset_span ⟨n, rfl⟩
      have h0 : φ (evalMatrix b c n) = 0 := LinearMap.mem_ker.mp (hφ_ker hmem)
      rw [hφ_apply] at h0
      calc c n h = ∑ k : Fin R, x k * c n (b k) := by
            simp [h, map_sum, map_smul, smul_eq_mul]
        _ = ∑ k : Fin R, evalMatrix b c n k * x k := by
            refine Finset.sum_congr rfl fun k _ => by simp [evalMatrix, mul_comm]
        _ = 0 := h0
    exact hh_ne (hinj hch)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent F (Set.range (evalMatrix b c))
  rw [hspan] at hs_span
  have hs_range_span : ⊤ ≤ Submodule.span F (Set.range (Subtype.val : s → (Fin R → F))) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    exact hs_span.ge
  let basis_s : Module.Basis s F (Fin R → F) := Module.Basis.mk hs_li hs_range_span
  have : Finite s := ((Set.finite_range (evalMatrix b c)).subset hs_sub).to_subtype
  let _ : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = R := by
    have h1 := Module.finrank_eq_card_basis basis_s
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let eqv : Fin R ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let e₀ : Fin R → I := fun r => (hs_sub (eqv r).2).choose
  have he₀_spec : ∀ r : Fin R, evalMatrix b c (e₀ r) = (eqv r : Fin R → F) :=
    fun r => (hs_sub (eqv r).2).choose_spec
  have hdet₀ : (evalSubMatrix b c e₀).det ≠ 0 := by
    let Q : Matrix (Fin R) (Fin R) F := Matrix.of fun k j => basis_s.repr (Pi.single k 1) (eqv j)
    have hmul : Q * evalSubMatrix b c e₀ = 1 := by
      ext k l
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hrepr := congrFun (basis_s.sum_repr (Pi.single k (1 : F))) l
      rw [Finset.sum_apply] at hrepr
      have hrew :
          ∑ x : s, basis_s.repr (Pi.single k 1) x * (basis_s x) l =
            ∑ j : Fin R, Q k j * evalSubMatrix b c e₀ j l := by
        rw [← Equiv.sum_comp eqv]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Q, Matrix.of_apply, evalSubMatrix, Matrix.submatrix_apply, id, basis_s,
          Module.Basis.coe_mk, he₀_spec]
      rw [← hrew]
      simpa [Pi.single_apply, smul_eq_mul, eq_comm] using hrepr
    exact Matrix.det_ne_zero_of_left_inverse hmul
  have hne : (Finset.univ : Finset (Fin R → I)).Nonempty := ⟨e₀, Finset.mem_univ _⟩
  obtain ⟨e, _, he_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin R → I))
    (fun σ : Fin R → I => v (evalSubMatrix b c σ).det * ∏ r : Fin R, (W (σ r) : Γ₀)) hne
  have hpos₀ : 0 < v (evalSubMatrix b c e₀).det * ∏ r : Fin R, (W (e₀ r) : Γ₀) := by
    refine mul_pos ?_ ?_
    · exact lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff v).mpr hdet₀))
    · exact Finset.prod_pos fun r _ => lt_of_le_of_ne zero_le (Ne.symm (W (e₀ r)).ne_zero)
  have hpos_e : 0 < v (evalSubMatrix b c e).det * ∏ r : Fin R, (W (e r) : Γ₀) :=
    hpos₀.trans_le (he_max e₀ (Finset.mem_univ _))
  have hdet_e : (evalSubMatrix b c e).det ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, zero_mul] at hpos_e
    exact lt_irrefl 0 hpos_e
  have hinj_e : Function.Injective e := by
    by_contra hni
    exact hdet_e (evalSubMatrix_det_eq_zero_of_not_injective b c hni)
  exact ⟨e, hinj_e, hdet_e, fun σ => he_max σ (Finset.mem_univ _)⟩

/-- The Cramer interpolation / projection operator `P_Λ : (Fin R → F) →ₗ[F] V` associated to
a nonsingular row selection `e : Fin R → I` (`det B_e ≠ 0`), mapping `z` to the unique `h ∈ V`
with `c_{e(r)}(h) = z_r` for all `r : Fin R`. -/
def cramerProj (b : Module.Basis (Fin R) F V) (c : I → (V →ₗ[F] F))
    (e : Fin R → I) : (Fin R → F) →ₗ[F] V :=
  b.equivFun.symm.toLinearMap.comp (evalSubMatrix b c e)⁻¹.mulVecLin

theorem cramerProj_eval (b : Module.Basis (Fin R) F V) (c : I → (V →ₗ[F] F))
    (e : Fin R → I) (hdet : (evalSubMatrix b c e).det ≠ 0) (z : Fin R → F) (r : Fin R) :
    c (e r) (cramerProj b c e z) = z r := by
  have hinv : evalSubMatrix b c e * (evalSubMatrix b c e)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hvec : (evalSubMatrix b c e).mulVec ((evalSubMatrix b c e)⁻¹.mulVec z) = z := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hrepr : cramerProj b c e z = ∑ k : Fin R, ((evalSubMatrix b c e)⁻¹.mulVec z k) • b k := by
    simp [cramerProj, Module.Basis.equivFun_symm_apply]
  rw [hrepr, map_sum]
  have hsum :
      ∑ k : Fin R, c (e r) (((evalSubMatrix b c e)⁻¹.mulVec z k) • b k) =
        ((evalSubMatrix b c e).mulVec ((evalSubMatrix b c e)⁻¹.mulVec z)) r := by
    simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, evalSubMatrix,
      Matrix.submatrix_apply, evalMatrix, id]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hsum, hvec]

theorem cramerProj_unique (b : Module.Basis (Fin R) F V) (c : I → (V →ₗ[F] F))
    (e : Fin R → I) (hdet : (evalSubMatrix b c e).det ≠ 0) {h : V} {z : Fin R → F}
    (heval : ∀ r : Fin R, c (e r) h = z r) :
    h = cramerProj b c e z := by
  have hinv : (evalSubMatrix b c e)⁻¹ * evalSubMatrix b c e = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hmul : (evalSubMatrix b c e).mulVec (b.repr h) = z := by
    ext r
    rw [← heval r]
    conv_rhs => rw [← b.sum_repr h]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, evalSubMatrix,
      Matrix.submatrix_apply, evalMatrix, id]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hcoords : b.repr h = (evalSubMatrix b c e)⁻¹.mulVec z := by
    rw [← hmul, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  conv_lhs => rw [← b.sum_repr h]
  simp only [cramerProj, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Module.Basis.equivFun_symm_apply, Matrix.mulVecLin_apply, hcoords]

/-- `P_Λ` fixes every element of `V`: `P_Λ((c_{e(r)}(h))_r) = h`. -/
theorem cramerProj_self (b : Module.Basis (Fin R) F V) (c : I → (V →ₗ[F] F))
    (e : Fin R → I) (hdet : (evalSubMatrix b c e).det ≠ 0) (h : V) :
    cramerProj b c e (fun r => c (e r) h) = h :=
  (cramerProj_unique b c e hdet (fun _ => rfl)).symm

/-- **Weighted Cramer Projection Isometry (used directly in Theorem 4.10):**
For a weighted-minor maximizer `e : Fin R → I`, the projection `P_Λ = cramerProj b c e` is an
isometry from the restricted coordinates `(Fin R → F)` to all of `I`:
`sup_{n ∈ I} W(n) v(c_n(P_Λ z)) = sup_{r < R} W(e r) v(z_r)`. -/
theorem cramerProj_isometry [Fintype I] [DecidableEq I]
    (b : Module.Basis (Fin R) F V) (c : I → (V →ₗ[F] F))
    (v : Valuation F Γ₀) (W : I → Γ₀ˣ) (e : Fin R → I)
    (hdet : (evalSubMatrix b c e).det ≠ 0)
    (hmax : ∀ σ : Fin R → I, Function.Injective σ →
      v (evalSubMatrix b c σ).det * ∏ r : Fin R, (W (σ r) : Γ₀) ≤
        v (evalSubMatrix b c e).det * ∏ r : Fin R, (W (e r) : Γ₀))
    (z : Fin R → F) :
    supZero (Finset.univ : Finset I) (fun n => (W n : Γ₀) * v (c n (cramerProj b c e z))) =
      supZero (Finset.univ : Finset (Fin R)) (fun r => (W (e r) : Γ₀) * v (z r)) := by
  rw [cramer_weighted_isometry b c v W e hdet hmax (cramerProj b c e z), supZero_image]
  congr 1
  funext r
  rw [cramerProj_eval b c e hdet z r]

end Lemma411Cramer

end MVLean.Research.PerfectHullMonograph.Section4
