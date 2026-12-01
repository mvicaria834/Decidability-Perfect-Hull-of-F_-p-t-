/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.PerfectHullMonograph.ExternalLiterature
import MVLean.Research.PerfectHullMonograph.Section2_FieldsAndOdef
import MVLean.Research.PerfectHullMonograph.Section2_RobinsonFrattini
import MVLean.Research.PerfectHullMonograph.Section3_LocalAlgebra
import MVLean.Research.PerfectHullMonograph.Section4_CartierCore
import MVLean.Research.PerfectHullMonograph.Section4_Certificates
import MVLean.Research.PerfectHullMonograph.Section5_NonCovering
import MVLean.Research.PerfectHullMonograph.Section5_Descent
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 6: The Theory `T_mc`, Recursive Enumerability, Truth in Standard Models, and Prime Model

This module formalizes Section 6 (together with Lemma 2.1 constructing `K_alg ⊆ F_0 ⊆ F̂_0` and
Krasner's Lemma `(H2)`) of *"Artin–Schreier non-covering in families and the model theory of the
perfect hull of `𝔽_p((t))`"* (`paper.tex` v5, lines 115–130 and 716–799) in Lean 4.36.0 + Mathlib4
with **zero `sorry`** and **zero custom global `axiom`s**.

## Main Contents
1. **General Newton–Hensel Lifting & Krasner's Lemma `(H2)`** (arbitrary valuation rank, any char):
   - `hensel_lift_nonmonic_zero`: lifts a simple root at `0` for ANY (not necessarily monic)
     polynomial `g ∈ (ValRing v)[X]` via the reciprocal monic transformation.
   - `newton_hensel_lift`: unique Hensel root in `{v(a - a₀) < v(P'(a₀))}` whenever
     `v(P(a₀)) < v(P'(a₀))^2`.
   - `henselian_of_completeRankOne`: every Cauchy-complete rank-1 valued field is Henselian.
   - `krasner_mem_of_dense_henselian`: Krasner's lemma `(H2)` for any dense Henselian subfield.
2. **Concrete Standard Models Tower `K_0 ⊆ F_0 ⊆ F̂_0` & `K_alg` (Lemma 2.1 `lem:fields`)**:
   - Constructed concretely inside `HahnSeries ℚ (ZMod p)` using `Section5.IsPerfSeries`.
   - Complete unconditional proofs of perfection, Henselianity, residue field `𝔽_p`, value group
     `ℤ[1/p]`, `(G2)`, density, relative algebraic closure, and separability of algebraic elements
     in `𝔽_p((t))`.
3. **Definition 6.1 (`def:Tmc`)**, **Proposition 6.2 (`prop:re`)**, **Theorem 6.3 (`thm:truth`)**,
   and **Lemma 6.4 (`lem:prime`)**.
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph.Section6

open Polynomial MVLean.Algebra.ValuedFields MVLean.Research.PerfectHullMonograph
open scoped NNReal BigOperators RatFunc LaurentSeries

universe u v w

/-! ## Part 1: General Non-Monic Hensel Lifting, Newton–Hensel, and Krasner's Lemma `(H2)` -/

section NewtonHensel

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)

private lemma eval_finset_sum_eq {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (a : R) :
    (∑ i ∈ s, f i).eval a = ∑ i ∈ s, (f i).eval a :=
  map_sum (Polynomial.evalRingHom a) f s

private lemma eval₂_finset_sum_eq {R S : Type*} [Semiring R] [CommSemiring S] (φ : R →+* S)
    {ι : Type*} (s : Finset ι) (f : ι → R[X]) (a : S) :
    (∑ i ∈ s, f i).eval₂ φ a = ∑ i ∈ s, (f i).eval₂ φ a :=
  map_sum (Polynomial.eval₂RingHom φ a) f s

private lemma g0_div_lt_one {a b : Γ₀} (hb : 0 < b) (h : a < b) : a / b < 1 := by
  rw [div_eq_mul_inv]
  have h1 := mul_lt_mul_of_pos_right h (inv_pos.mpr hb)
  rwa [mul_inv_cancel₀ hb.ne'] at h1

/-- Ultrametric Lipschitz bound: for any polynomial `P ∈ (ValRing v)[X]` and `a, b ∈ ValRing v`,
`v(P(a) - P(b)) ≤ v(a - b)`. -/
theorem val_eval_sub_le_val_sub (P : Polynomial (ValRing v)) (a b : ValRing v) :
    v (((P.eval a : ValRing v) : K) - ((P.eval b : ValRing v) : K)) ≤
      v ((a : K) - (b : K)) := by
  have hfac : (a - b) ∣ (P.eval a - P.eval b) := sub_dvd_eval_sub a b P
  obtain ⟨q, hq⟩ := hfac
  have hval : ((P.eval a : ValRing v) : K) - ((P.eval b : ValRing v) : K) =
      ((a : K) - (b : K)) * (q : K) := by
    have := congrArg (fun z : ValRing v => (z : K)) hq
    simpa using this
  rw [hval, map_mul]
  calc v ((a : K) - (b : K)) * v (q : K)
      ≤ v ((a : K) - (b : K)) * 1 := mul_le_mul_of_nonneg_left q.2 zero_le
    _ = v ((a : K) - (b : K)) := mul_one _

/-- **Uniqueness of Newton–Hensel roots (requires NO Henselianity — only `ValRing v`):**
For any `P ∈ (ValRing v)[X]` and `a₀ ∈ ValRing v` with `P'(a₀) ≠ 0`, any two roots `a, b ∈ ValRing v`
of `P` satisfying `v(a - a₀) < v(P'(a₀))` and `v(b - a₀) < v(P'(a₀))` are equal. -/
theorem newton_hensel_unique (P : Polynomial (ValRing v)) (a₀ : ValRing v)
    (hderiv_ne : ((P.derivative.eval a₀ : ValRing v) : K) ≠ 0)
    {a b : ValRing v} (ha_root : P.IsRoot a) (hb_root : P.IsRoot b)
    (ha_lt : v ((a : K) - (a₀ : K)) < v ((P.derivative.eval a₀ : ValRing v) : K))
    (hb_lt : v ((b : K) - (a₀ : K)) < v ((P.derivative.eval a₀ : ValRing v) : K)) :
    a = b := by
  set d₀ : K := ((P.derivative.eval a₀ : ValRing v) : K)
  have hd_pos : 0 < v d₀ := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hderiv_ne)
  -- By Taylor expansion at `a`, `0 = P(b) - P(a) = (b - a) * (P'(a) + c * (b - a))`.
  obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add P a (b - a)
  have heval_b : P.eval (a + (b - a)) = 0 := by
    rw [add_sub_cancel]
    exact hb_root
  rw [ha_root, add_zero] at hc
  have hprod : (c * (b - a) + P.derivative.eval a) * (b - a) = 0 := by
    have h1 : c * (b - a) ^ 2 + P.derivative.eval a * (b - a) = 0 := hc.trans heval_b
    calc (c * (b - a) + P.derivative.eval a) * (b - a)
        = c * (b - a) ^ 2 + P.derivative.eval a * (b - a) := by ring
      _ = 0 := h1
  have hfac_ne : ((c * (b - a) + P.derivative.eval a : ValRing v) : K) ≠ 0 := by
    -- `v(P'(a) - P'(a₀)) ≤ v(a - a₀) < v(d₀)`, so `v(P'(a)) = v(d₀)`.
    have hd_a_sub : v (((P.derivative.eval a : ValRing v) : K) - d₀) < v d₀ :=
      (val_eval_sub_le_val_sub v P.derivative a a₀).trans_lt ha_lt
    have hd_a_eq : v ((P.derivative.eval a : ValRing v) : K) = v d₀ := by
      have hsplit : ((P.derivative.eval a : ValRing v) : K) =
          d₀ + (((P.derivative.eval a : ValRing v) : K) - d₀) := by ring
      rw [hsplit]
      exact Valuation.map_add_eq_of_lt_left v hd_a_sub
    -- `v(b - a) < v(d₀)` and `v(c) ≤ 1`, so `v(c * (b - a)) < v(d₀) = v(P'(a))`.
    have hba_lt : v ((b : K) - (a : K)) < v d₀ := by
      have hsp : (b : K) - (a : K) = ((b : K) - (a₀ : K)) + -((a : K) - (a₀ : K)) := by ring
      rw [hsp]
      exact (v.map_add _ _).trans_lt (max_lt hb_lt (by rw [v.map_neg]; exact ha_lt))
    have hcba_lt : v ((c : K) * ((b : K) - (a : K))) < v ((P.derivative.eval a : ValRing v) : K) := by
      rw [hd_a_eq, map_mul]
      calc v (c : K) * v ((b : K) - (a : K))
          ≤ 1 * v ((b : K) - (a : K)) := mul_le_mul_of_nonneg_right c.2 zero_le
        _ = v ((b : K) - (a : K)) := one_mul _
        _ < v d₀ := hba_lt
    have hv_sum : v (((c * (b - a) + P.derivative.eval a : ValRing v) : K)) =
        v ((P.derivative.eval a : ValRing v) : K) := by
      change v ((c : K) * ((b : K) - (a : K)) + ((P.derivative.eval a : ValRing v) : K)) = _
      exact Valuation.map_add_eq_of_lt_right v hcba_lt
    intro h0
    rw [h0, v.map_zero, hd_a_eq] at hv_sum
    exact ne_of_lt hd_pos hv_sum
  have hprodK : ((c * (b - a) + P.derivative.eval a : ValRing v) : K) * ((b : K) - (a : K)) = 0 := by
    have := congrArg (fun z : ValRing v => (z : K)) hprod
    simpa using this
  have hba0 : (b : K) - (a : K) = 0 := (mul_eq_zero.mp hprodK).resolve_left hfac_ne
  exact Subtype.ext (sub_eq_zero.mp hba0).symm

/-- **General Non-Monic Hensel Lifting at `0` (arbitrary valuation rank, any characteristic):**
For any (not necessarily monic) polynomial `g ∈ (ValRing v)[X]` with `v(g(0)) < 1` and
`v(g'(0)) = 1`, there exists a unique root `y ∈ ValRing v` of `g` with `v(y) < 1`.

*Proof:* Normalize so `g.coeff 1 = 1` and put `a = g.coeff 0 ∈ 𝔪`. If `a = 0`, `y = 0` works.
Otherwise, for `d = max g.natDegree 2`, the reciprocal polynomial
`H(W) = W^d + W^{d-1} + ∑_{k=2}^d (g.coeff k · a^{k-1}) W^{d-k} ∈ (ValRing v)[W]`
is **monic** and has simple residual root `W = -1` (since `H(-1) ≡ 0` and `H'(-1) ≡ (-1)^{d-1}`
in every characteristic). Lifting `W = -1` via `hensel_lift_simple_root` gives a unit `w` with
`y = a · w⁻¹ ∈ 𝔪` a root of `g`. -/
theorem hensel_lift_nonmonic_zero [HenselianLocalRing (ValRing v)]
    (g : Polynomial (ValRing v))
    (hg0 : v ((g.eval 0 : ValRing v) : K) < 1)
    (hg1 : v ((g.derivative.eval 0 : ValRing v) : K) = 1) :
    ∃! y : ValRing v, g.IsRoot y ∧ v (y : K) < 1 := by
  have huniq : ∀ y₁ y₂ : ValRing v,
      (g.IsRoot y₁ ∧ v (y₁ : K) < 1) → (g.IsRoot y₂ ∧ v (y₂ : K) < 1) → y₁ = y₂ := by
    intro y₁ y₂ h1 h2
    have hd_ne : ((g.derivative.eval 0 : ValRing v) : K) ≠ 0 := by
      intro h0; rw [h0, v.map_zero] at hg1; exact zero_ne_one hg1
    refine newton_hensel_unique v g 0 hd_ne h1.1 h2.1 ?_ ?_
    · simpa [hg1] using h1.2
    · simpa [hg1] using h2.2
  suffices hex : ∃ y : ValRing v, g.IsRoot y ∧ v (y : K) < 1 by
    obtain ⟨y, hy⟩ := hex
    exact ⟨y, hy, fun y' hy' => huniq y' y hy' hy⟩
  have hev0 : g.eval 0 = g.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero g).symm
  have hdev0 : g.derivative.eval 0 = g.coeff 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  have hu1 : IsUnit (g.coeff 1) := by
    rw [isUnit_valRing_iff, ← hdev0]
    exact hg1
  obtain ⟨u₁, hu₁_eq⟩ := hu1
  let g₁ : Polynomial (ValRing v) := Polynomial.C (u₁⁻¹ : (ValRing v)ˣ).1 * g
  have hg₁_c0 : g₁.coeff 0 = (u₁⁻¹ : (ValRing v)ˣ).1 * g.coeff 0 := by
    simp [g₁]
  have hg₁_c1 : g₁.coeff 1 = 1 := by
    simp [g₁, ← hu₁_eq]
  have hg₁_root_iff : ∀ y : ValRing v, g₁.IsRoot y ↔ g.IsRoot y := fun y => by
    simp only [Polynomial.IsRoot, g₁, Polynomial.eval_mul, Polynomial.eval_C]
    constructor
    · intro h
      have h1 := congrArg ((u₁ : ValRing v) * ·) h
      simp only [← mul_assoc, Units.mul_inv, one_mul, mul_zero] at h1
      exact h1
    · intro h; rw [h, mul_zero]
  set a : ValRing v := g₁.coeff 0
  have ha_lt : v (a : K) < 1 := by
    have hu1_inv_val : v (((u₁⁻¹ : (ValRing v)ˣ) : ValRing v) : K) = 1 :=
      (isUnit_valRing_iff v _).mp (u₁⁻¹).isUnit
    rw [hg₁_c0, Subring.coe_mul, map_mul, hu1_inv_val, one_mul, ← hev0]
    exact hg0
  by_cases ha0 : a = 0
  · refine ⟨0, ?_, by simp⟩
    rw [← hg₁_root_iff, Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero]
    exact ha0
  · set d : ℕ := max g₁.natDegree 2
    have hd2 : 2 ≤ d := le_max_right _ _
    have hdg : g₁.natDegree ≤ d := le_max_left _ _
    let tail : Polynomial (ValRing v) :=
      ∑ k ∈ Finset.Icc 2 d,
        Polynomial.C (g₁.coeff k * a ^ (k - 1)) * Polynomial.X ^ (d - k)
    let H : Polynomial (ValRing v) :=
      Polynomial.X ^ d + Polynomial.X ^ (d - 1) + tail
    -- Step 1: `H` is monic of degree `d`.
    have hH_monic : H.Monic := by
      have hdeg_prev : (Polynomial.X ^ (d - 1) + tail).degree < (Polynomial.X ^ d : Polynomial (ValRing v)).degree := by
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · rw [Polynomial.degree_X_pow]
          exact_mod_cast (show d - 1 < d by omega)
        · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
          rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
          intro k hk
          have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
          refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
          exact_mod_cast (show d - k < d by omega)
      have hEq : H = Polynomial.X ^ d + (Polynomial.X ^ (d - 1) + tail) := by
        simp only [H, add_assoc]
      rw [hEq]
      exact (Polynomial.monic_X_pow d).add_of_left hdeg_prev
    -- Helper: every term of `tail` at any `x ∈ ValRing v` has `v < 1`, and similarly for `tail.derivative`.
    have hpow_a_lt : ∀ k ∈ Finset.Icc 2 d, v ((a ^ (k - 1) : ValRing v) : K) < 1 := by
      intro k hk
      have hk1 : 1 ≤ k - 1 := by have := (Finset.mem_Icc.mp hk).1; omega
      have : ((a ^ (k - 1) : ValRing v) : K) = (a : K) ^ (k - 1) := by simp
      rw [this, map_pow]
      calc v (a : K) ^ (k - 1) ≤ v (a : K) ^ 1 := pow_le_pow_right_of_le_one' ha_lt.le hk1
        _ = v (a : K) := pow_one _
        _ < 1 := ha_lt
    -- Step 2: `v(H(-1)) < 1`.
    have hH_eval : v ((H.eval (-1) : ValRing v) : K) < 1 := by
      have hmain0 : ((-1 : ValRing v) ^ d + (-1 : ValRing v) ^ (d - 1)) = 0 := by
        have hd_eq : d = (d - 1) + 1 := by omega
        calc (-1 : ValRing v) ^ d + (-1 : ValRing v) ^ (d - 1)
            = (-1 : ValRing v) ^ ((d - 1) + 1) + (-1 : ValRing v) ^ (d - 1) := by rw [← hd_eq]
          _ = 0 := by rw [pow_succ]; ring
      have hHev : H.eval (-1) = tail.eval (-1) := by
        simp only [H, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, hmain0, zero_add]
      rw [hHev]
      have htail_ev : ((tail.eval (-1) : ValRing v) : K) =
          ∑ k ∈ Finset.Icc 2 d,
            ((g₁.coeff k : ValRing v) : K) * ((a ^ (k - 1) : ValRing v) : K) *
              ((-1 : K) ^ (d - k)) := by
        simp only [tail, eval_finset_sum_eq, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        push_cast
        rfl
      rw [htail_ev]
      refine Valuation.map_sum_lt v one_ne_zero fun k hk => ?_
      rw [map_mul, map_mul, map_pow, v.map_neg, map_one, one_pow, mul_one]
      calc v ((g₁.coeff k : ValRing v) : K) * v ((a ^ (k - 1) : ValRing v) : K)
          ≤ 1 * v ((a ^ (k - 1) : ValRing v) : K) :=
            mul_le_mul_of_nonneg_right (g₁.coeff k).2 zero_le
        _ = v ((a ^ (k - 1) : ValRing v) : K) := one_mul _
        _ < 1 := hpow_a_lt k hk
    -- Step 3: `v(H'(-1)) = 1`.
    have hH_deriv : v ((H.derivative.eval (-1) : ValRing v) : K) = 1 := by
      have hH_d : H.derivative =
          Polynomial.C (d : ValRing v) * Polynomial.X ^ (d - 1) +
          Polynomial.C ((d - 1 : ℕ) : ValRing v) * Polynomial.X ^ (d - 1 - 1) +
          tail.derivative := by
        simp only [H, Polynomial.derivative_add, Polynomial.derivative_X_pow]
      have hmain_d : (d : ValRing v) * (-1 : ValRing v) ^ (d - 1) +
          ((d - 1 : ℕ) : ValRing v) * (-1 : ValRing v) ^ (d - 1 - 1) =
          (-1 : ValRing v) ^ (d - 1) := by
        have hd_succ : d - 1 = (d - 2) + 1 := by omega
        have hd_cast : (d : ValRing v) = ((d - 1 : ℕ) : ValRing v) + 1 := by
          have : d = (d - 1) + 1 := by omega
          conv_lhs => rw [this]
          push_cast; rfl
        have hsub : d - 1 - 1 = d - 2 := by omega
        rw [hsub, hd_cast]
        calc (((d - 1 : ℕ) : ValRing v) + 1) * (-1 : ValRing v) ^ (d - 1) +
              ((d - 1 : ℕ) : ValRing v) * (-1 : ValRing v) ^ (d - 2)
            = (((d - 1 : ℕ) : ValRing v) + 1) * (-1 : ValRing v) ^ ((d - 2) + 1) +
              ((d - 1 : ℕ) : ValRing v) * (-1 : ValRing v) ^ (d - 2) := by rw [← hd_succ]
          _ = (-1 : ValRing v) ^ ((d - 2) + 1) := by rw [pow_succ]; ring
          _ = (-1 : ValRing v) ^ (d - 1) := by rw [← hd_succ]
      have htd_ev : v ((tail.derivative.eval (-1) : ValRing v) : K) < 1 := by
        have htd : tail.derivative =
            ∑ k ∈ Finset.Icc 2 d,
              Polynomial.C (g₁.coeff k * a ^ (k - 1)) *
                (Polynomial.C ((d - k : ℕ) : ValRing v) * Polynomial.X ^ (d - k - 1)) := by
          simp only [tail, map_sum, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
        rw [htd]
        have hcast : (((∑ k ∈ Finset.Icc 2 d,
            Polynomial.C (g₁.coeff k * a ^ (k - 1)) *
              (Polynomial.C ((d - k : ℕ) : ValRing v) * Polynomial.X ^ (d - k - 1))).eval (-1) :
            ValRing v) : K) =
            ∑ k ∈ Finset.Icc 2 d,
              (((g₁.coeff k : ValRing v) : K) * ((a ^ (k - 1) : ValRing v) : K)) *
                ((((d - k : ℕ) : ValRing v) : K) * ((-1 : K) ^ (d - k - 1))) := by
          simp only [eval_finset_sum_eq, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          push_cast
          rfl
        rw [hcast]
        refine Valuation.map_sum_lt v one_ne_zero fun k hk => ?_
        rw [map_mul, map_mul, map_mul, map_pow, v.map_neg, map_one, one_pow, mul_one]
        have h1 : v ((g₁.coeff k : ValRing v) : K) ≤ 1 := (g₁.coeff k).2
        have h2 : v (((d - k : ℕ) : ValRing v) : K) ≤ 1 := ((d - k : ℕ) : ValRing v).2
        calc v ((g₁.coeff k : ValRing v) : K) * v ((a ^ (k - 1) : ValRing v) : K) *
              v (((d - k : ℕ) : ValRing v) : K)
            ≤ 1 * v ((a ^ (k - 1) : ValRing v) : K) * 1 := by
              refine mul_le_mul' (mul_le_mul_of_nonneg_right h1 zero_le) h2
          _ = v ((a ^ (k - 1) : ValRing v) : K) := by rw [one_mul, mul_one]
          _ < 1 := hpow_a_lt k hk
      have hHdev : ((H.derivative.eval (-1) : ValRing v) : K) =
          (-1 : K) ^ (d - 1) + ((tail.derivative.eval (-1) : ValRing v) : K) := by
        rw [hH_d]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, hmain_d]
        push_cast
        rfl
      rw [hHdev]
      have hv_sign : v ((-1 : K) ^ (d - 1)) = 1 := by
        rw [map_pow, v.map_neg, map_one, one_pow]
      rw [Valuation.map_add_eq_of_lt_left v (by rw [hv_sign]; exact htd_ev), hv_sign]
    -- Step 4: Lift `W = -1` using `hensel_lift_simple_root` and invert to get `y = a * u⁻¹`.
    obtain ⟨w, ⟨hw_root, hw_lt⟩, _⟩ :=
      hensel_lift_simple_root v H hH_monic (-1) hH_eval hH_deriv
    have hw_val : v (w : K) = 1 := by
      have h1 : v ((-1 : K) + ((w : K) - (-1 : K))) = v (-1 : K) :=
        Valuation.map_add_eq_of_lt_left v (by simpa [v.map_neg] using hw_lt)
      simpa [v.map_neg] using h1
    obtain ⟨u, hu_eq⟩ := (isUnit_valRing_iff v w).mpr hw_val
    let y : ValRing v := a * (u⁻¹ : (ValRing v)ˣ).1
    have hy_lt : v (y : K) < 1 := by
      have hu_inv_val : v (((u⁻¹ : (ValRing v)ˣ) : ValRing v) : K) = 1 :=
        (isUnit_valRing_iff v _).mp (u⁻¹).isUnit
      change v ((a : K) * (((u⁻¹ : (ValRing v)ˣ) : ValRing v) : K)) < 1
      rw [map_mul, hu_inv_val, mul_one]
      exact ha_lt
    -- Verify the reciprocal identity `u^d * g₁(a * u⁻¹) = a * H(u) = 0`.
    have hrecip : (u : ValRing v) ^ d * g₁.eval y = a * H.eval w := by
      rw [← hu_eq]
      rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by omega)]
      have hsplit : Finset.range (d + 1) = {0, 1} ∪ Finset.Icc 2 d := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Icc]
        omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 d) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
        have := (Finset.mem_Icc.mp hk2).1
        omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      simp only [H, tail, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        eval_finset_sum_eq, Polynomial.eval_mul, Polynomial.eval_C,
        pow_zero, mul_one, pow_one, hg₁_c1, one_mul]
      rw [mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · have hyu : (u : ValRing v) ^ d * y = a * (u : ValRing v) ^ (d - 1) := by
          have hd_eq : d = (d - 1) + 1 := by omega
          calc (u : ValRing v) ^ d * (a * (u⁻¹ : (ValRing v)ˣ).1)
              = a * ((u : ValRing v) ^ ((d - 1) + 1) * (u⁻¹ : (ValRing v)ˣ).1) := by
                rw [← hd_eq]; ring
            _ = a * ((u : ValRing v) ^ (d - 1) * ((u : ValRing v) * (u⁻¹ : (ValRing v)ˣ).1)) := by
                rw [pow_succ, mul_assoc]
            _ = a * (u : ValRing v) ^ (d - 1) := by
                have hmul : (u : ValRing v) * (u⁻¹ : (ValRing v)ˣ).1 = 1 := Units.mul_inv u
                rw [hmul, mul_one]
        rw [mul_add, hyu]
        ring
      · apply Finset.sum_congr rfl
        intro k hk
        have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
        have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        have hpow_u : (u : ValRing v) ^ d * ((u⁻¹ : (ValRing v)ˣ).1) ^ k =
            (u : ValRing v) ^ (d - k) := by
          have hd_eq : d = (d - k) + k := by omega
          calc (u : ValRing v) ^ d * ((u⁻¹ : (ValRing v)ˣ).1) ^ k
              = (u : ValRing v) ^ (d - k) * ((u : ValRing v) ^ k * ((u⁻¹ : (ValRing v)ˣ).1) ^ k) := by
                conv_lhs => rw [hd_eq, pow_add, mul_assoc]
            _ = (u : ValRing v) ^ (d - k) * ((u : ValRing v) * (u⁻¹ : (ValRing v)ˣ).1) ^ k := by
                rw [mul_pow]
            _ = (u : ValRing v) ^ (d - k) := by
                have hmul : (u : ValRing v) * (u⁻¹ : (ValRing v)ˣ).1 = 1 := Units.mul_inv u
                rw [hmul, one_pow, mul_one]
        have hpow_a : a ^ k = a * a ^ (k - 1) := by
          have hk_eq : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk_eq, pow_succ]
          ring
        calc (u : ValRing v) ^ d * (g₁.coeff k * (a * (u⁻¹ : (ValRing v)ˣ).1) ^ k)
            = g₁.coeff k * a ^ k * ((u : ValRing v) ^ d * ((u⁻¹ : (ValRing v)ˣ).1) ^ k) := by
              rw [mul_pow]; ring
          _ = g₁.coeff k * (a * a ^ (k - 1)) * (u : ValRing v) ^ (d - k) := by
              rw [hpow_u, hpow_a]
          _ = a * (g₁.coeff k * a ^ (k - 1) * (u : ValRing v) ^ (d - k)) := by ring
    have hw_zero : H.eval w = 0 := hw_root
    rw [hw_zero, mul_zero] at hrecip
    have hud_ne : (u : ValRing v) ^ d ≠ 0 := (u.isUnit.pow d).ne_zero
    have hg₁_y : g₁.IsRoot y := (mul_eq_zero.mp hrecip).resolve_left hud_ne
    exact ⟨y, (hg₁_root_iff y).mp hg₁_y, hy_lt⟩

/-- **General Newton–Hensel Lifting with Uniqueness (arbitrary valuation rank, any char):**
For any `P ∈ (ValRing v)[X]` and `a₀ ∈ ValRing v` with `P'(a₀) ≠ 0` and
`v(P(a₀)) < v(P'(a₀))^2`, there exists a unique root `a ∈ ValRing v` of `P` with
`v(a - a₀) < v(P'(a₀))`. -/
theorem newton_hensel_lift [HenselianLocalRing (ValRing v)]
    (P : Polynomial (ValRing v)) (a₀ : ValRing v)
    (hderiv_ne : ((P.derivative.eval a₀ : ValRing v) : K) ≠ 0)
    (hnewton : v ((P.eval a₀ : ValRing v) : K) <
      v ((P.derivative.eval a₀ : ValRing v) : K) ^ 2) :
    ∃! a : ValRing v, P.IsRoot a ∧
      v ((a : K) - (a₀ : K)) < v ((P.derivative.eval a₀ : ValRing v) : K) := by
  set d₀ : ValRing v := P.derivative.eval a₀
  have hd_pos : 0 < v (d₀ : K) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hderiv_ne)
  let Q : Polynomial (ValRing v) := Polynomial.taylor a₀ P
  have hQ0 : Q.coeff 0 = P.eval a₀ := Polynomial.taylor_coeff_zero a₀ P
  have hQ1 : Q.coeff 1 = d₀ := Polynomial.taylor_coeff_one a₀ P
  have hc0_lt : v (((Q.coeff 0 : ValRing v) : K) / ((d₀ : K) ^ 2)) < 1 := by
    rw [hQ0, map_div₀, map_pow]
    exact g0_div_lt_one (pow_pos hd_pos 2) hnewton
  let c0 : ValRing v := ⟨((Q.coeff 0 : ValRing v) : K) / ((d₀ : K) ^ 2), hc0_lt.le⟩
  let g : Polynomial (ValRing v) :=
    Polynomial.C c0 + Polynomial.X +
      ∑ k ∈ Finset.Icc 2 Q.natDegree,
        Polynomial.C (Q.coeff k * d₀ ^ (k - 2)) * Polynomial.X ^ k
  have hg_eval0 : g.eval 0 = c0 := by
    simp only [g, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, add_zero,
      eval_finset_sum_eq, Polynomial.eval_mul, Polynomial.eval_pow]
    have hsum0 : ∑ k ∈ Finset.Icc 2 Q.natDegree,
        (Q.coeff k * d₀ ^ (k - 2)) * (0 : ValRing v) ^ k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [zero_pow hk0, mul_zero]
    rw [hsum0, add_zero]
  have hg_deriv0 : g.derivative.eval 0 = 1 := by
    have hd_g : g.derivative =
        1 + ∑ k ∈ Finset.Icc 2 Q.natDegree,
          Polynomial.C (Q.coeff k * d₀ ^ (k - 2)) *
            (Polynomial.C (k : ValRing v) * Polynomial.X ^ (k - 1)) := by
      simp only [g, Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_X,
        zero_add, map_sum, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    rw [hd_g]
    simp only [Polynomial.eval_add, Polynomial.eval_one, eval_finset_sum_eq,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hsum0 : ∑ k ∈ Finset.Icc 2 Q.natDegree,
        (Q.coeff k * d₀ ^ (k - 2)) * ((k : ValRing v) * (0 : ValRing v) ^ (k - 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk1 : k - 1 ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [zero_pow hk1, mul_zero, mul_zero]
    rw [hsum0, add_zero]
  have hg0 : v ((g.eval 0 : ValRing v) : K) < 1 := by rw [hg_eval0]; exact hc0_lt
  have hg1 : v ((g.derivative.eval 0 : ValRing v) : K) = 1 := by rw [hg_deriv0]; simp
  obtain ⟨y, ⟨hy_root, hy_lt⟩, _⟩ := hensel_lift_nonmonic_zero v g hg0 hg1
  let a : ValRing v := a₀ + d₀ * y
  have ha_sub_lt : v ((a : K) - (a₀ : K)) < v (d₀ : K) := by
    have hsub : (a : K) - (a₀ : K) = (d₀ : K) * (y : K) := by
      change ((a₀ : K) + (d₀ : K) * (y : K)) - (a₀ : K) = _
      ring
    rw [hsub, map_mul]
    calc v (d₀ : K) * v (y : K) < v (d₀ : K) * 1 := mul_lt_mul_of_pos_left hy_lt hd_pos
      _ = v (d₀ : K) := mul_one _
  have ha_root : P.IsRoot a := by
    rw [Polynomial.IsRoot]
    apply Subtype.ext
    change ((P.eval a : ValRing v) : K) = 0
    have hPQ : P.eval a = Q.eval (d₀ * y) := by
      change P.eval (a₀ + d₀ * y) = (Polynomial.taylor a₀ P).eval (d₀ * y)
      rw [Polynomial.taylor_eval, add_comm]
    rw [hPQ]
    -- Show `((Q.eval (d₀ * y) : ValRing v) : K) = ((g.eval y : ValRing v) : K) * (d₀ : K)^2 = 0`.
    have hscale : ((Q.eval (d₀ * y) : ValRing v) : K) =
        ((g.eval y : ValRing v) : K) * (d₀ : K) ^ 2 := by
      set D : ℕ := max Q.natDegree 1
      have hQD : Q.natDegree < D + 1 := by omega
      rw [Polynomial.eval_eq_sum_range' hQD]
      have hsplit : Finset.range (D + 1) = {0, 1} ∪ Finset.Icc 2 D := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Icc]
        omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 D) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
        have := (Finset.mem_Icc.mp hk2).1
        omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      simp only [pow_zero, mul_one, pow_one, hQ1]
      have hsum_eq : ∑ k ∈ Finset.Icc 2 D, Q.coeff k * (d₀ * y) ^ k =
          ∑ k ∈ Finset.Icc 2 Q.natDegree, Q.coeff k * (d₀ * y) ^ k := by
        by_cases hQ0' : Q.natDegree = 0
        · have hD1 : D = 1 := by simp [D, hQ0']
          simp [hD1, hQ0']
        · have hDQ : D = Q.natDegree := max_eq_left (Nat.one_le_iff_ne_zero.mpr hQ0')
          rw [hDQ]
      rw [hsum_eq]
      have hLHS : (((Q.coeff 0 + d₀ * (d₀ * y) +
          ∑ k ∈ Finset.Icc 2 Q.natDegree, Q.coeff k * (d₀ * y) ^ k : ValRing v) : K)) =
          ((Q.coeff 0 : ValRing v) : K) + (d₀ : K) * ((d₀ : K) * (y : K)) +
            ∑ k ∈ Finset.Icc 2 Q.natDegree,
              ((Q.coeff k : ValRing v) : K) * ((d₀ : K) * (y : K)) ^ k := by
        push_cast; rfl
      have hRHS : ((g.eval y : ValRing v) : K) * (d₀ : K) ^ 2 =
          (((Q.coeff 0 : ValRing v) : K) / (d₀ : K) ^ 2 + (y : K) +
            ∑ k ∈ Finset.Icc 2 Q.natDegree,
              (((Q.coeff k : ValRing v) : K) * (d₀ : K) ^ (k - 2)) * (y : K) ^ k) *
            (d₀ : K) ^ 2 := by
        simp only [g, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
          eval_finset_sum_eq, Polynomial.eval_mul, Polynomial.eval_pow]
        push_cast
        rfl
      rw [hLHS, hRHS, add_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hderiv_ne), Finset.sum_mul]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpow_d : (d₀ : K) ^ (k - 2) * (d₀ : K) ^ 2 = (d₀ : K) ^ k := by
          rw [← pow_add]
          congr 1; omega
        rw [mul_pow]
        calc ((Q.coeff k : ValRing v) : K) * ((d₀ : K) ^ k * (y : K) ^ k)
            = ((Q.coeff k : ValRing v) : K) * ((d₀ : K) ^ (k - 2) * (d₀ : K) ^ 2 * (y : K) ^ k) := by
              rw [hpow_d]
          _ = ((Q.coeff k : ValRing v) : K) * (d₀ : K) ^ (k - 2) * (y : K) ^ k * (d₀ : K) ^ 2 := by
              ring
    rw [hscale]
    have hy0 : ((g.eval y : ValRing v) : K) = 0 := congrArg Subtype.val hy_root
    rw [hy0, zero_mul]
  refine ⟨a, ⟨ha_root, ha_sub_lt⟩, fun b ⟨hb_root, hb_lt⟩ =>
    newton_hensel_unique v P a₀ hderiv_ne hb_root ha_root hb_lt ha_sub_lt⟩

/-- **Krasner's Lemma `(H2)` (arbitrary valuation rank, any characteristic):**
Let `F ≤ K` be a subfield of a valued field `(K, v)` such that `(F, v|_F)` is Henselian and `F` is
dense in `(K, v)` (every `x ∈ K` can be approximated arbitrarily closely in `v` by elements of `F`).
Then every `α ∈ K` that is **separable algebraic** over `F` already lies in `F`. -/
theorem krasner_mem_of_dense_henselian
    (F : Subfield K) [HenselianLocalRing (ValRing (restrictVal v F))]
    (hdense : ∀ (x : K) (γ : Γ₀), 0 < γ → ∃ a ∈ F, v (x - a) < γ)
    {α : K} (hsep : IsSeparable F α) :
    α ∈ F := by
  -- Reduce to `v α ≤ 1` (otherwise invert `α`).
  suffices hle1 : ∀ β : K, IsSeparable F β → v β ≤ 1 → β ∈ F by
    by_cases hα : v α ≤ 1
    · exact hle1 α hsep hα
    · have hα_ne : α ≠ 0 := by intro h0; rw [h0, v.map_zero] at hα; exact hα zero_le
      have hinv_le : v α⁻¹ ≤ 1 := by
        rw [map_inv₀]
        have hgt : 1 < v α := not_le.mp hα
        exact (inv_le_one₀ (zero_lt_one.trans hgt)).mpr hgt.le
      have hinv_sep : IsSeparable F α⁻¹ := by
        let E : IntermediateField F K := IntermediateField.adjoin F ({α} : Set K)
        have hsepE : Algebra.IsSeparable F E :=
          (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F K).mpr hsep
        have hmem : α⁻¹ ∈ E := E.inv_mem (IntermediateField.mem_adjoin_simple_self F α)
        have h1 : IsSeparable F (⟨α⁻¹, hmem⟩ : E) := Algebra.IsSeparable.isSeparable F (⟨α⁻¹, hmem⟩ : E)
        have hmp : minpoly F α⁻¹ = minpoly F (⟨α⁻¹, hmem⟩ : E) :=
          minpoly.algHom_eq E.val E.val.injective ⟨α⁻¹, hmem⟩
        show (minpoly F α⁻¹).Separable
        rw [hmp]
        exact h1
      have hinv_mem : α⁻¹ ∈ F := hle1 α⁻¹ hinv_sep hinv_le
      simpa using F.inv_mem hinv_mem
  intro β hβ_sep hβ_le
  -- Let `P = minpoly F β` and scale `P` by a nonzero `c ∈ F` so `c • P ∈ (ValRing (restrictVal v F))[X]`.
  let P : Polynomial F := minpoly F β
  have hP_sep : P.Separable := hβ_sep
  have hP_eval : P.eval₂ F.subtype β = 0 := by
    change P.eval₂ (algebraMap F K) β = 0
    have := minpoly.aeval F β
    simpa only [P, Polynomial.aeval_def] using this
  -- Since `P` is separable and `P(β) = 0`, `P'(β) ≠ 0`.
  have hP_deriv_ne : P.derivative.eval₂ F.subtype β ≠ 0 := by
    intro h0
    have hcop : IsCoprime P P.derivative := hP_sep
    obtain ⟨u, w, huw⟩ := hcop
    have huw_ev := congrArg (Polynomial.eval₂ F.subtype β) huw
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one,
      hP_eval, h0, mul_zero, add_zero] at huw_ev
    exact zero_ne_one huw_ev
  -- Pick `c ∈ F \ {0}` scaling all coefficients of `P` into `ValRing (restrictVal v F)`.
  have hex_scale : ∃ c : F, c ≠ 0 ∧ ∀ i : ℕ, v ((c * P.coeff i : F) : K) ≤ 1 := by
    let S : Finset ℕ := P.support
    by_cases hS : S.Nonempty
    · obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
        Finset.exists_max_image S (fun i => v ((P.coeff i : F) : K)) hS
      have hci₀_ne : P.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀_mem
      by_cases hle : v ((P.coeff i₀ : F) : K) ≤ 1
      · refine ⟨1, one_ne_zero, fun i => ?_⟩
        rw [one_mul]
        by_cases hi : i ∈ S
        · exact (hi₀_max i hi).trans hle
        · have h0 : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
          rw [h0]; simp
      · refine ⟨(P.coeff i₀)⁻¹, inv_ne_zero hci₀_ne, fun i => ?_⟩
        by_cases hi : i ∈ S
        · have hle' : v ((P.coeff i : F) : K) ≤ v ((P.coeff i₀ : F) : K) := hi₀_max i hi
          have hpos : 0 < v ((P.coeff i₀ : F) : K) :=
            zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (by simpa using hci₀_ne))
          change v (((P.coeff i₀ : F) : K)⁻¹ * ((P.coeff i : F) : K)) ≤ 1
          rw [map_mul, map_inv₀]
          calc (v ((P.coeff i₀ : F) : K))⁻¹ * v ((P.coeff i : F) : K)
              ≤ (v ((P.coeff i₀ : F) : K))⁻¹ * v ((P.coeff i₀ : F) : K) :=
                mul_le_mul_of_nonneg_left hle' zero_le
            _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
        · have h0 : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
          rw [h0, mul_zero]; simp
    · exact ⟨1, one_ne_zero, fun i => by
        have hi : i ∉ S := fun h => hS ⟨i, h⟩
        have h0 : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
        rw [h0, mul_zero]; simp⟩
  obtain ⟨c, hc_ne, hc_le⟩ := hex_scale
  -- Build `PF : Polynomial (ValRing (restrictVal v F))` representing `C c * P`.
  let PF : Polynomial (ValRing (restrictVal v F)) :=
    ∑ i ∈ Finset.range (P.natDegree + 1),
      Polynomial.C ⟨c * P.coeff i, hc_le i⟩ * Polynomial.X ^ i
  let ι : ValRing (restrictVal v F) →+* ValRing v :=
    { toFun := fun z => ⟨(z : F).1, z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let PK : Polynomial (ValRing v) := PF.map ι
  have hPF_eval : ∀ x : ValRing v,
      ((PK.eval x : ValRing v) : K) = (c : K) * P.eval₂ F.subtype (x : K) := by
    intro x
    simp only [PK, PF, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, eval_finset_sum_eq, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    change (c : K) * (P.coeff i : K) * (x : K) ^ i = (c : K) * ((P.coeff i : K) * (x : K) ^ i)
    ring
  have hPF_deriv : ∀ x : ValRing v,
      ((PK.derivative.eval x : ValRing v) : K) = (c : K) * P.derivative.eval₂ F.subtype (x : K) := by
    intro x
    have hP_sum : P = ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ i :=
      Polynomial.as_sum_range_C_mul_X_pow P
    have hd_PK : PK.derivative =
        ∑ i ∈ Finset.range (P.natDegree + 1),
          Polynomial.C (ι ⟨c * P.coeff i, hc_le i⟩) *
            (Polynomial.C (i : ValRing v) * Polynomial.X ^ (i - 1)) := by
      simp only [PK, PF, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, map_sum, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    have hd_P : P.derivative =
        ∑ i ∈ Finset.range (P.natDegree + 1),
          Polynomial.C (P.coeff i) * (Polynomial.C (i : F) * Polynomial.X ^ (i - 1)) := by
      conv_lhs => rw [hP_sum]
      simp only [map_sum, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    rw [hd_PK, hd_P]
    simp only [eval_finset_sum_eq, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, eval₂_finset_sum_eq, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X, Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    change (c : K) * (P.coeff i : K) * ((i : K) * (x : K) ^ (i - 1)) =
      (c : K) * ((P.coeff i : K) * ((i : K) * (x : K) ^ (i - 1)))
    ring
  let βV : ValRing v := ⟨β, hβ_le⟩
  have hβ_root : PK.IsRoot βV := by
    rw [Polynomial.IsRoot]
    apply Subtype.ext
    rw [hPF_eval βV, hP_eval, mul_zero]; rfl
  have hdβ_ne : ((PK.derivative.eval βV : ValRing v) : K) ≠ 0 := by
    rw [hPF_deriv βV]
    exact mul_ne_zero (by simpa using hc_ne) hP_deriv_ne
  set δ : Γ₀ := v ((PK.derivative.eval βV : ValRing v) : K)
  have hδ_pos : 0 < δ := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hdβ_ne)
  set γ : Γ₀ := min (δ ^ 2) (min δ 1)
  have hγ_pos : 0 < γ := lt_min (pow_pos hδ_pos 2) (lt_min hδ_pos zero_lt_one)
  obtain ⟨a, haF, ha_approx⟩ := hdense β γ hγ_pos
  have ha_lt_δ2 : v (β - a) < δ ^ 2 := ha_approx.trans_le (min_le_left _ _)
  have ha_lt_δ : v (β - a) < δ := ha_approx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ha_lt_1 : v (β - a) < 1 := ha_approx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have ha_le1 : v a ≤ 1 := by
    have hsp : a = β + -(β - a) := by ring
    rw [hsp]
    exact (v.map_add _ _).trans (max_le hβ_le (by rw [v.map_neg]; exact ha_lt_1.le))
  let aF : ValRing (restrictVal v F) := ⟨⟨a, haF⟩, ha_le1⟩
  have hι_eval : ∀ (Q : Polynomial (ValRing (restrictVal v F))),
      ((Q.eval aF : ValRing (restrictVal v F)) : F).1 = ((Q.map ι).eval (ι aF) : ValRing v).1 := by
    intro Q
    have h1 : (Q.map ι).eval (ι aF) = ι (Q.eval aF) := by
      rw [Polynomial.eval_map, ← Polynomial.eval₂_id, Polynomial.hom_eval₂]; rfl
    rw [h1]; rfl
  -- `v(PK'(ι aF)) = δ` and `v(PK(ι aF)) < δ^2`.
  have hsub_symm : v ((ι aF : K) - (βV : K)) = v (β - a) := by
    change v (a - β) = v (β - a)
    rw [← neg_sub β a, v.map_neg]
  have hd_aF_eq : v (((PF.derivative.eval aF : ValRing (restrictVal v F)) : F) : K) = δ := by
    rw [hι_eval PF.derivative, ← Polynomial.derivative_map]
    have hdiff : v (((PK.derivative.eval (ι aF) : ValRing v) : K) -
        ((PK.derivative.eval βV : ValRing v) : K)) < δ := by
      refine (val_eval_sub_le_val_sub v PK.derivative (ι aF) βV).trans_lt ?_
      rw [hsub_symm]; exact ha_lt_δ
    have hsp : ((PK.derivative.eval (ι aF) : ValRing v) : K) =
        ((PK.derivative.eval βV : ValRing v) : K) +
          (((PK.derivative.eval (ι aF) : ValRing v) : K) -
            ((PK.derivative.eval βV : ValRing v) : K)) := by ring
    rw [hsp]
    exact Valuation.map_add_eq_of_lt_left v hdiff
  have hev_aF_lt : v (((PF.eval aF : ValRing (restrictVal v F)) : F) : K) < δ ^ 2 := by
    rw [hι_eval PF]
    have h0 : ((PK.eval βV : ValRing v) : K) = 0 := congrArg Subtype.val hβ_root
    have hdiff : v (((PK.eval (ι aF) : ValRing v) : K) - ((PK.eval βV : ValRing v) : K)) < δ ^ 2 := by
      refine (val_eval_sub_le_val_sub v PK (ι aF) βV).trans_lt ?_
      rw [hsub_symm]; exact ha_lt_δ2
    rw [h0, sub_zero] at hdiff
    exact hdiff
  have hd_aF_ne : (((PF.derivative.eval aF : ValRing (restrictVal v F)) : F)) ≠ 0 := by
    intro h0
    have : v (((PF.derivative.eval aF : ValRing (restrictVal v F)) : F) : K) = 0 := by
      rw [h0]; simp
    rw [hd_aF_eq] at this
    exact ne_of_gt hδ_pos this
  -- Apply `newton_hensel_lift` over the Henselian subfield `F`.
  obtain ⟨rF, ⟨hrF_root, hrF_lt⟩, _⟩ :=
    newton_hensel_lift (restrictVal v F) PF aF hd_aF_ne (by
      change v (((PF.eval aF : ValRing (restrictVal v F)) : F) : K) <
        v (((PF.derivative.eval aF : ValRing (restrictVal v F)) : F) : K) ^ 2
      rw [hd_aF_eq]; exact hev_aF_lt)
  -- Both `ι rF` and `βV` are roots of `PK` within `< δ` of `ι aF`, so `ι rF = βV`!
  have hrK_root : PK.IsRoot (ι rF) := by
    rw [Polynomial.IsRoot]
    have h1 : PK.eval (ι rF) = ι (PF.eval rF) := by
      rw [Polynomial.eval_map, ← Polynomial.eval₂_id, Polynomial.hom_eval₂]; rfl
    rw [h1, hrF_root, map_zero]
  have hdK_eq : v ((PK.derivative.eval (ι aF) : ValRing v) : K) = δ := by
    have h1 : PK.derivative.eval (ι aF) = ι (PF.derivative.eval aF) := by
      rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.eval₂_id,
        Polynomial.hom_eval₂]; rfl
    rw [h1]
    exact hd_aF_eq
  have hdK_ne : ((PK.derivative.eval (ι aF) : ValRing v) : K) ≠ 0 := by
    intro h0; rw [h0, v.map_zero] at hdK_eq; exact ne_of_gt hδ_pos hdK_eq.symm
  have hrF_lt' : v (((ι rF : ValRing v) : K) - ((ι aF : ValRing v) : K)) <
      v ((PK.derivative.eval (ι aF) : ValRing v) : K) := by
    rw [hdK_eq]
    change v (((rF : F) : K) - a) < δ
    rw [← hd_aF_eq]
    exact hrF_lt
  have hβ_lt' : v ((βV : K) - ((ι aF : ValRing v) : K)) <
      v ((PK.derivative.eval (ι aF) : ValRing v) : K) := by
    rw [hdK_eq]
    exact ha_lt_δ
  have heq : ι rF = βV :=
    newton_hensel_unique v PK (ι aF) hdK_ne hrK_root hβ_root hrF_lt' hβ_lt'
  have hβ_eq : ((rF : F) : K) = β := congrArg Subtype.val heq
  rw [← hβ_eq]
  exact (rF : F).2

/-- **Completeness implies Henselianity (rank 1):**
Every Cauchy-complete rank-1 valued field `(K, v : Valuation K ℝ≥0)` is Henselian. -/
theorem henselian_of_completeRankOne {L : Type u} [Field L]
    (vL : Valuation L ℝ≥0) (hcomp : IsCauchyCompleteRankOne vL) :
    HenselianLocalRing (ValRing vL) where
  is_henselian f _hf a₀ hfa₀ hderiv := by
    have hev0 : vL ((f.eval a₀ : ValRing vL) : L) < 1 := (mem_maxIdeal_iff vL _).mp hfa₀
    have hder0 : vL ((f.derivative.eval a₀ : ValRing vL) : L) = 1 :=
      (isUnit_valRing_iff vL _).mp hderiv
    set r : ℝ≥0 := vL ((f.eval a₀ : ValRing vL) : L)
    -- Newton iteration `c_{n+1} = c_n - f(c_n) / f'(c_n)` in `L`.
    let step : L → L := fun x =>
      x - ((f.eval₂ (ValRing vL).subtype x) / (f.derivative.eval₂ (ValRing vL).subtype x))
    let c : ℕ → L := fun n => Nat.recOn n (a₀ : L) fun _ x => step x
    have hc_eval : ∀ (P : Polynomial (ValRing vL)) (x : ValRing vL),
        P.eval₂ (ValRing vL).subtype (x : L) = ((P.eval x : ValRing vL) : L) := by
      intro P x
      change P.eval₂ (ValRing vL).subtype ((ValRing vL).subtype x) = (ValRing vL).subtype (P.eval x)
      rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂]
      rfl
    -- Inductive invariant: `vL (c n) ≤ 1`, `vL (c n - a₀) < 1`, `vL (f'(c n)) = 1`, `vL (f(c n)) ≤ r^(2^n)`.
    have hinv : ∀ n : ℕ,
        vL (c n) ≤ 1 ∧ vL (c n - (a₀ : L)) < 1 ∧
        vL (f.derivative.eval₂ (ValRing vL).subtype (c n)) = 1 ∧
        vL (f.eval₂ (ValRing vL).subtype (c n)) ≤ r ^ (2 ^ n) := by
      intro n
      induction n with
      | zero =>
        refine ⟨a₀.2, by simp [c], ?_, ?_⟩
        · change vL (f.derivative.eval₂ (ValRing vL).subtype (a₀ : L)) = 1
          rw [hc_eval]; exact hder0
        · change vL (f.eval₂ (ValRing vL).subtype (a₀ : L)) ≤ r ^ (2 ^ 0)
          rw [pow_zero, pow_one, hc_eval]
      | succ n ih =>
        obtain ⟨hcn_le, hcn_sub, hcn_der, hcn_ev⟩ := ih
        set x : ValRing vL := ⟨c n, hcn_le⟩
        have hfx : f.eval₂ (ValRing vL).subtype (c n) = ((f.eval x : ValRing vL) : L) := hc_eval f x
        have hfdx : f.derivative.eval₂ (ValRing vL).subtype (c n) =
            ((f.derivative.eval x : ValRing vL) : L) := hc_eval f.derivative x
        have hfdx_ne : ((f.derivative.eval x : ValRing vL) : L) ≠ 0 := by
          intro h0; rw [hfdx, h0, vL.map_zero] at hcn_der; exact zero_ne_one hcn_der
        set δ : L := -(((f.eval x : ValRing vL) : L) / ((f.derivative.eval x : ValRing vL) : L))
        have hδ_val : vL δ = vL ((f.eval x : ValRing vL) : L) := by
          simp only [δ, vL.map_neg, map_div₀, ← hfdx, hcn_der, div_one]
        have hδ_le_r : vL δ ≤ r ^ (2 ^ n) := by rw [hδ_val, ← hfx]; exact hcn_ev
        have hr_pow_lt1 : r ^ (2 ^ n) < 1 :=
          pow_lt_one₀ zero_le hev0 (pow_ne_zero n (by decide))
        have hδ_lt1 : vL δ < 1 := hδ_le_r.trans_lt hr_pow_lt1
        have hc_succ : c (n + 1) = (x : L) + δ := by
          change c n - f.eval₂ (ValRing vL).subtype (c n) /
            f.derivative.eval₂ (ValRing vL).subtype (c n) = (x : L) + δ
          simp only [δ, hfx, hfdx, x]
          ring
        have hsucc_le : vL (c (n + 1)) ≤ 1 := by
          rw [hc_succ]
          exact (vL.map_add _ _).trans (max_le hcn_le hδ_lt1.le)
        have hsucc_sub : vL (c (n + 1) - (a₀ : L)) < 1 := by
          have hsp : c (n + 1) - (a₀ : L) = (c n - (a₀ : L)) + δ := by rw [hc_succ]; ring
          rw [hsp]
          exact (vL.map_add _ _).trans_lt (max_lt hcn_sub hδ_lt1)
        let x' : ValRing vL := ⟨c (n + 1), hsucc_le⟩
        have hsucc_der : vL (f.derivative.eval₂ (ValRing vL).subtype (c (n + 1))) = 1 := by
          rw [hc_eval f.derivative x']
          have hdiff : vL (((f.derivative.eval x' : ValRing vL) : L) -
              ((f.derivative.eval a₀ : ValRing vL) : L)) < 1 :=
            (val_eval_sub_le_val_sub vL f.derivative x' a₀).trans_lt hsucc_sub
          have hsp : ((f.derivative.eval x' : ValRing vL) : L) =
              ((f.derivative.eval a₀ : ValRing vL) : L) +
                (((f.derivative.eval x' : ValRing vL) : L) -
                  ((f.derivative.eval a₀ : ValRing vL) : L)) := by ring
          rw [hsp, Valuation.map_add_eq_of_lt_left vL (by rw [hder0]; exact hdiff), hder0]
        have hsucc_ev : vL (f.eval₂ (ValRing vL).subtype (c (n + 1))) ≤ r ^ (2 ^ (n + 1)) := by
          let δV : ValRing vL := ⟨δ, hδ_lt1.le⟩
          have hx'_eq : x' = x + δV := Subtype.ext hc_succ
          rw [hc_eval f x', hx'_eq]
          obtain ⟨q, hq⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add f x δV
          have hcancel : ((f.derivative.eval x : ValRing vL) : L) * (δV : L) +
              ((f.eval x : ValRing vL) : L) = 0 := by
            change ((f.derivative.eval x : ValRing vL) : L) *
              (-(((f.eval x : ValRing vL) : L) / ((f.derivative.eval x : ValRing vL) : L))) +
              ((f.eval x : ValRing vL) : L) = 0
            field_simp [hfdx_ne]
            ring
          have hev_eq : ((f.eval (x + δV) : ValRing vL) : L) = (q : L) * (δV : L) ^ 2 := by
            have hqK := congrArg (fun z : ValRing vL => (z : L)) hq
            change (q : L) * (δV : L) ^ 2 +
              ((f.derivative.eval x : ValRing vL) : L) * (δV : L) +
              ((f.eval x : ValRing vL) : L) = ((f.eval (x + δV) : ValRing vL) : L) at hqK
            rw [← hqK, add_assoc, hcancel, add_zero]
          rw [hev_eq, map_mul, map_pow]
          calc vL (q : L) * vL δ ^ 2
              ≤ 1 * (r ^ (2 ^ n)) ^ 2 :=
                mul_le_mul' q.2 (pow_le_pow_left' hδ_le_r 2)
            _ = r ^ (2 ^ (n + 1)) := by
                rw [one_mul, ← pow_mul, pow_succ]
        exact ⟨hsucc_le, hsucc_sub, hsucc_der, hsucc_ev⟩
    -- Show `c` is Cauchy in `(L, vL)`.
    have hstep_bound : ∀ n : ℕ, vL (c (n + 1) - c n) ≤ r ^ (2 ^ n) := by
      intro n
      obtain ⟨_, _, hder, hev⟩ := hinv n
      have hdiff : c (n + 1) - c n =
          -(f.eval₂ (ValRing vL).subtype (c n) / f.derivative.eval₂ (ValRing vL).subtype (c n)) := by
        change (c n - _) - c n = _; ring
      rw [hdiff, vL.map_neg, map_div₀, hder, div_one]
      exact hev
    have hdiff_bound : ∀ m n : ℕ, m ≤ n → vL (c n - c m) ≤ r ^ (2 ^ m) := by
      intro m n hmn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      clear hmn
      induction k with
      | zero => simp
      | succ k ih =>
        have hsp : c (m + (k + 1)) - c m = (c (m + k + 1) - c (m + k)) + (c (m + k) - c m) := by
          have : m + (k + 1) = m + k + 1 := by omega
          rw [this]; ring
        rw [hsp]
        refine (vL.map_add _ _).trans (max_le ?_ ih)
        refine (hstep_bound (m + k)).trans ?_
        exact pow_le_pow_right_of_le_one' hev0.le
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_right m k))
    have hcauchy : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → vL (c m - c n) < ε := by
      intro ε hε
      have h_tendsto : Filter.Tendsto (fun n : ℕ => (r : ℝ) ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg r) (by exact_mod_cast hev0)
      rw [Metric.tendsto_atTop] at h_tendsto
      obtain ⟨N, hN⟩ := h_tendsto (ε : ℝ) (by exact_mod_cast hε)
      refine ⟨N, fun m n hm hn => ?_⟩
      have hbound : ∀ k : ℕ, N ≤ k → r ^ (2 ^ k) < ε := by
        intro k hk
        have h2k : N ≤ 2 ^ k := hk.trans (Nat.lt_two_pow_self.le)
        have hlt := hN (2 ^ k) h2k
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (NNReal.coe_nonneg r) _)] at hlt
        exact_mod_cast hlt
      rcases le_total m n with hmn | hnm
      · rw [← neg_sub (c n) (c m), vL.map_neg]
        exact (hdiff_bound m n hmn).trans_lt (hbound m hm)
      · exact (hdiff_bound n m hnm).trans_lt (hbound n hn)
    obtain ⟨aL, haL⟩ := hcomp c hcauchy
    -- `aL ∈ ValRing vL`, `vL (aL - a₀) < 1`, and `f(aL) = 0`.
    have haL_sub : vL (aL - (a₀ : L)) < 1 := by
      obtain ⟨N, hN⟩ := haL 1 zero_lt_one
      have hsp : aL - (a₀ : L) = -(c N - aL) + (c N - (a₀ : L)) := by ring
      rw [hsp]
      exact (vL.map_add _ _).trans_lt (max_lt (by rw [vL.map_neg]; exact hN N le_rfl) (hinv N).2.1)
    have haL_le : vL aL ≤ 1 := by
      have hsp : aL = (a₀ : L) + (aL - (a₀ : L)) := by ring
      rw [hsp]
      exact (vL.map_add _ _).trans (max_le a₀.2 haL_sub.le)
    let aV : ValRing vL := ⟨aL, haL_le⟩
    have haV_root : f.IsRoot aV := by
      rw [Polynomial.IsRoot]
      apply Subtype.ext
      change ((f.eval aV : ValRing vL) : L) = 0
      by_contra hne
      set ε : ℝ≥0 := vL ((f.eval aV : ValRing vL) : L)
      have hε : 0 < ε := zero_lt_iff.mpr ((Valuation.ne_zero_iff vL).mpr hne)
      obtain ⟨N₁, hN₁⟩ := haL ε hε
      have h_tendsto : Filter.Tendsto (fun n : ℕ => (r : ℝ) ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg r) (by exact_mod_cast hev0)
      rw [Metric.tendsto_atTop] at h_tendsto
      obtain ⟨N₂, hN₂⟩ := h_tendsto (ε : ℝ) (by exact_mod_cast hε)
      set N := max N₁ N₂
      let cNV : ValRing vL := ⟨c N, (hinv N).1⟩
      have h1 : vL (((f.eval cNV : ValRing vL) : L) - ((f.eval aV : ValRing vL) : L)) < ε :=
        (val_eval_sub_le_val_sub vL f cNV aV).trans_lt (hN₁ N (le_max_left _ _))
      have h2 : vL ((f.eval cNV : ValRing vL) : L) < ε := by
        have hlt := hN₂ (2 ^ N) ((le_max_right N₁ N₂).trans Nat.lt_two_pow_self.le)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (NNReal.coe_nonneg r) _)] at hlt
        have hrlt : r ^ (2 ^ N) < ε := by exact_mod_cast hlt
        have hevN := (hinv N).2.2.2
        rw [hc_eval f cNV] at hevN
        exact hevN.trans_lt hrlt
      have hsp : ((f.eval aV : ValRing vL) : L) =
          ((f.eval cNV : ValRing vL) : L) -
            (((f.eval cNV : ValRing vL) : L) - ((f.eval aV : ValRing vL) : L)) := by ring
      have hlt_self : ε < ε := by
        change vL ((f.eval aV : ValRing vL) : L) < ε
        rw [hsp]
        exact (vL.map_sub _ _).trans_lt (max_lt h2 h1)
      exact lt_irrefl ε hlt_self
    exact ⟨aV, haV_root, (mem_maxIdeal_iff vL _).mpr haL_sub⟩

end NewtonHensel

/-! ## Part 2: Concrete Standard Models Tower `K_0 ⊆ F_0 ⊆ F̂_0` and `K_alg` (Lemma 2.1 `lem:fields`) -/

section StandardModels

variable (p : ℕ) [Fact p.Prime]

/-- Ambient Hahn series field `𝔽_p((t^ℚ)) = HahnSeries ℚ (ZMod p)`. -/
abbrev HahnQ (p : ℕ) := HahnSeries ℚ (ZMod p)

/-- Characteristic `p` on `HahnQ p` (from `Section5.hahnSeries_charP`). -/
instance instCharPHahnQ (p : ℕ) [Fact p.Prime] : CharP (HahnQ p) p :=
  Section5.hahnSeries_charP (p := p) (k := ZMod p)

/-- The canonical uniformizer `t = single 1 1` in `HahnQ p`. -/
def tHahn (p : ℕ) : HahnQ p :=
  HahnSeries.single (1 : ℚ) (1 : ZMod p)

/-- Rank-1 multiplicative valuation `v(x) = exp(-order(x))` on `HahnQ p`. -/
def hahnVal (p : ℕ) [Fact p.Prime] : Valuation (HahnQ p) ℝ≥0 := by
  classical
  refine
    { toFun := fun x => if x = 0 then 0 else Real.toNNReal (Real.exp (-(x.order : ℝ)))
      map_zero' := by simp
      map_one' := by
        have h1 : (1 : HahnQ p) ≠ 0 := one_ne_zero
        simp only [h1, ↓reduceIte, HahnSeries.order_one, Rat.cast_zero, neg_zero, Real.exp_zero]
        ext; simp
      map_mul' := fun x y => by
        by_cases hx : x = 0
        · simp [hx]
        · by_cases hy : y = 0
          · simp [hy]
          · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
            simp only [hx, hy, hxy, ↓reduceIte, HahnSeries.order_mul hx hy, Rat.cast_add, neg_add,
              Real.exp_add]
            ext
            simp only [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le,
              Real.coe_toNNReal _ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      map_add_le_max' := fun x y => by
        by_cases hxy : x + y = 0
        · simp [hxy]
        · by_cases hx : x = 0
          · simp [hx]
          · by_cases hy : y = 0
            · simp [hy]
            · simp only [hxy, hx, hy, ↓reduceIte]
              have hord : min x.order y.order ≤ (x + y).order := by
                have hne : (x + y).coeff (x + y).order ≠ 0 :=
                  HahnSeries.coeff_order_eq_zero.not.mpr hxy
                rw [HahnSeries.coeff_add] at hne
                by_cases hx0 : x.coeff (x + y).order = 0
                · rw [hx0, zero_add] at hne
                  exact (min_le_right _ _).trans (HahnSeries.order_le_of_coeff_ne_zero hne)
                · exact (min_le_left _ _).trans (HahnSeries.order_le_of_coeff_ne_zero hx0)
              rw [le_max_iff]
              rcases le_total x.order y.order with hle | hle
              · left
                rw [min_eq_left hle] at hord
                apply Real.toNNReal_le_toNNReal
                exact Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hord))
              · right
                rw [min_eq_right hle] at hord
                apply Real.toNNReal_le_toNNReal
                exact Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hord)) }

theorem hahnVal_apply_ne_zero {x : HahnQ p} (hx : x ≠ 0) :
    (hahnVal p x : ℝ) = Real.exp (-(x.order : ℝ)) := by
  have h1 : hahnVal p x = Real.toNNReal (Real.exp (-(x.order : ℝ))) := by
    classical
    change (if x = 0 then (0 : ℝ≥0) else Real.toNNReal (Real.exp (-(x.order : ℝ)))) = _
    exact ite_eq_right hx
  rw [h1]
  exact Real.coe_toNNReal _ (Real.exp_pos _).le

theorem hahnVal_single {q : ℚ} {c : ZMod p} (hc : c ≠ 0) :
    (hahnVal p (HahnSeries.single q c) : ℝ) = Real.exp (-(q : ℝ)) := by
  have hne : HahnSeries.single q c ≠ 0 := by
    intro h0
    have := congrArg (fun f : HahnQ p => f.coeff q) h0
    simp [hc] at this
  rw [hahnVal_apply_ne_zero p hne, HahnSeries.order_single hc]

theorem hahnVal_le_one_iff (x : HahnQ p) :
    hahnVal p x ≤ 1 ↔ x = 0 ∨ 0 ≤ x.order := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← NNReal.coe_le_coe, hahnVal_apply_ne_zero p hx, NNReal.coe_one, Real.exp_le_one_iff,
      neg_nonpos]
    exact_mod_cast Iff.rfl

theorem hahnVal_lt_one_iff (x : HahnQ p) :
    hahnVal p x < 1 ↔ x = 0 ∨ 0 < x.order := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← NNReal.coe_lt_coe, hahnVal_apply_ne_zero p hx, NNReal.coe_one, Real.exp_lt_one_iff,
      neg_lt_zero]
    exact_mod_cast Iff.rfl

theorem hahnVal_lt_exp_neg_iff (x : HahnQ p) (B : ℚ) :
    (hahnVal p x : ℝ) < Real.exp (-(B : ℝ)) ↔ x = 0 ∨ B < x.order := by
  by_cases hx : x = 0
  · simp [hx, Real.exp_pos]
  · simp only [hx, false_or, hahnVal_apply_ne_zero p hx, Real.exp_lt_exp, neg_lt_neg_iff]
    exact_mod_cast Iff.rfl

theorem hahnVal_tHahn_pos : 0 < hahnVal p (tHahn p) := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_zero, tHahn, hahnVal_single p one_ne_zero]
  exact Real.exp_pos _

theorem hahnVal_tHahn_lt_one : hahnVal p (tHahn p) < 1 := by
  rw [hahnVal_lt_one_iff]
  right
  rw [tHahn, HahnSeries.order_single (one_ne_zero : (1 : ZMod p) ≠ 0)]
  norm_num

/-- `IsZInvP p` is closed under addition and negation. -/
theorem isZInvP_add {q₁ q₂ : ℚ} (h₁ : Section5.IsZInvP p q₁) (h₂ : Section5.IsZInvP p q₂) :
    Section5.IsZInvP p (q₁ + q₂) := by
  obtain ⟨m₁, a₁, rfl⟩ := h₁
  obtain ⟨m₂, a₂, rfl⟩ := h₂
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨m₁ * (p : ℤ) ^ a₂ + m₂ * (p : ℤ) ^ a₁, a₁ + a₂, ?_⟩
  push_cast
  rw [pow_add]
  field_simp [hp]

omit [Fact p.Prime] in
theorem isZInvP_neg {q : ℚ} (h : Section5.IsZInvP p q) :
    Section5.IsZInvP p (-q) := by
  obtain ⟨m, a, rfl⟩ := h
  exact ⟨-m, a, by push_cast; ring⟩

theorem isPerfSeries_one : Section5.IsPerfSeries p (1 : HahnQ p) := by
  have h1 : (1 : HahnQ p) = HahnSeries.single (0 : ℚ) (1 : ZMod p) := rfl
  rw [h1]
  exact Section5.isPerfSeries_single (Section5.isZInvP_zero p) 1

theorem isPerfSeries_neg {x : HahnQ p} (hx : Section5.IsPerfSeries p x) :
    Section5.IsPerfSeries p (-x) := by
  refine ⟨fun q hq => hx.1 q (by simpa using hq), fun B => ?_⟩
  simpa using hx.2 B

theorem isPerfSeries_mul {x y : HahnQ p}
    (hx : Section5.IsPerfSeries p x) (hy : Section5.IsPerfSeries p y) :
    Section5.IsPerfSeries p (x * y) := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]; exact Section5.isPerfSeries_zero p
  · by_cases hy0 : y = 0
    · rw [hy0, mul_zero]; exact Section5.isPerfSeries_zero p
    · refine ⟨fun q hq => ?_, fun B => ?_⟩
      · obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := HahnSeries.support_mul_subset hq
        exact isZInvP_add p (hx.1 q₁ hq₁) (hy.1 q₂ hq₂)
      · have hfx := hx.2 (B - y.order)
        have hfy := hy.2 (B - x.order)
        have hprod : (({q₁ ∈ x.support | q₁ ≤ B - y.order} ×ˢ
            {q₂ ∈ y.support | q₂ ≤ B - x.order}).image (fun z : ℚ × ℚ => z.1 + z.2)).Finite :=
          (hfx.prod hfy).image _
        refine hprod.subset fun q ⟨hq_supp, hq_le⟩ => ?_
        obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := HahnSeries.support_mul_subset hq_supp
        have h1 : x.order ≤ q₁ := HahnSeries.order_le_of_coeff_ne_zero ((HahnSeries.mem_support x q₁).mp hq₁)
        have h2 : y.order ≤ q₂ := HahnSeries.order_le_of_coeff_ne_zero ((HahnSeries.mem_support y q₂).mp hq₂)
        exact ⟨(q₁, q₂), ⟨⟨hq₁, by linarith⟩, ⟨hq₂, by linarith⟩⟩, rfl⟩

theorem isPerfSeries_pow {x : HahnQ p} (hx : Section5.IsPerfSeries p x) :
    ∀ k : ℕ, Section5.IsPerfSeries p (x ^ k)
  | 0 => by rw [pow_zero]; exact isPerfSeries_one p
  | k + 1 => by rw [pow_succ]; exact isPerfSeries_mul p (isPerfSeries_pow hx k) hx

theorem isPerfSeries_inv {x : HahnQ p} (hx : Section5.IsPerfSeries p x) :
    Section5.IsPerfSeries p x⁻¹ := by
  by_cases hx0 : x = 0
  · rw [hx0, inv_zero]; exact Section5.isPerfSeries_zero p
  · rw [HahnSeries.inv_def]
    have hord_mem : x.order ∈ x.support :=
      (HahnSeries.mem_support x x.order).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hx0)
    have hlead : Section5.IsPerfSeries p (HahnSeries.single (-x.order) x.leadingCoeff⁻¹) :=
      Section5.isPerfSeries_single (isZInvP_neg p (hx.1 x.order hord_mem)) _
    set u : HahnQ p := 1 - HahnSeries.single (-x.order) x.leadingCoeff⁻¹ * x
    have hu_perf : Section5.IsPerfSeries p u := by
      have hsub : u = 1 + -(HahnSeries.single (-x.order) x.leadingCoeff⁻¹ * x) := sub_eq_add_neg _ _
      rw [hsub]
      exact Section5.isPerfSeries_add (isPerfSeries_one p)
        (isPerfSeries_neg p (isPerfSeries_mul p hlead hx))
    suffices hhsum : Section5.IsPerfSeries p (HahnSeries.SummableFamily.powers u).hsum from
      isPerfSeries_mul p hlead hhsum
    by_cases hu0 : u = 0
    · have h1 : (HahnSeries.SummableFamily.powers (0 : HahnQ p)).hsum = 1 := by
        ext q
        rw [HahnSeries.SummableFamily.coeff_hsum, finsum_eq_single _ 0]
        · simp [HahnSeries.SummableFamily.powers]
        · intro k hk
          simp [HahnSeries.SummableFamily.powers, zero_pow hk]
      rw [hu0, h1]
      exact isPerfSeries_one p
    · -- `u` has strictly positive order `δ = u.order > 0`.
      have hu_pos : 0 < u.order := by
        by_contra hle
        push Not at hle
        have hlc : x.leadingCoeff⁻¹ * x.leadingCoeff = 1 :=
          inv_mul_cancel₀ (HahnSeries.leadingCoeff_ne_zero.mpr hx0)
        set qu : ℚ := u.order
        have hu_ne : u.coeff qu ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hu0
        apply hu_ne
        have hu_coeff : u.coeff qu =
            (if qu = 0 then (1 : ZMod p) else 0) -
              x.leadingCoeff⁻¹ * x.coeff (qu + x.order) := by
          simp only [u, HahnSeries.coeff_sub, HahnSeries.coeff_one, HahnSeries.coeff_single_mul,
            sub_neg_eq_add]
          congr 1; split_ifs <;> rfl
        rw [hu_coeff]
        by_cases hq0 : qu = 0
        · rw [ite_eq_left hq0, hq0, zero_add, ← HahnSeries.leadingCoeff_eq, hlc, sub_self]
        · rw [ite_eq_right hq0, zero_sub, neg_eq_zero]
          have hlt : qu + x.order < x.order := by
            have : qu < 0 := lt_of_le_of_ne hle hq0
            linarith
          have hc0 : x.coeff (qu + x.order) = 0 :=
            HahnSeries.coeff_eq_zero_of_lt_order hlt
          rw [hc0, mul_zero]
      have hu_top : (0 : WithTop ℚ) < u.orderTop := by
        rw [HahnSeries.orderTop_of_ne_zero hu0, ← HahnSeries.order_of_ne hu0]
        exact WithTop.coe_lt_coe.mpr hu_pos
      have hpow_eq : ∀ k : ℕ, HahnSeries.SummableFamily.powers u k = u ^ k :=
        fun k => HahnSeries.SummableFamily.powers_of_orderTop_pos hu_top k
      refine ⟨fun q hq => ?_, fun B => ?_⟩
      · have hmem := HahnSeries.SummableFamily.support_hsum_subset hq
        rw [Set.mem_iUnion] at hmem
        obtain ⟨k, hk⟩ := hmem
        rw [hpow_eq k] at hk
        exact (isPerfSeries_pow p hu_perf k).1 q hk
      · -- Choose `K : ℕ` with `B < K * u.order`.
        obtain ⟨K, hK⟩ := exists_nat_gt (B / u.order)
        have hBK : B < (K : ℚ) * u.order := (div_lt_iff₀ hu_pos).mp hK
        have hfin : (⋃ k ∈ Finset.range K, {q ∈ (u ^ k).support | q ≤ B}).Finite :=
          (Finset.finite_toSet (Finset.range K)).biUnion fun k _ =>
            (isPerfSeries_pow p hu_perf k).2 B
        refine hfin.subset fun q ⟨hq_supp, hq_le⟩ => ?_
        have hmem := HahnSeries.SummableFamily.support_hsum_subset hq_supp
        rw [Set.mem_iUnion] at hmem
        obtain ⟨k, hk⟩ := hmem
        rw [hpow_eq k] at hk
        have hk_ord : (k : ℚ) * u.order ≤ q := by
          have hord_pow : ∀ j : ℕ, (u ^ j).order = (j : ℚ) * u.order := by
            intro j
            induction j with
            | zero => simp
            | succ j ih =>
              rw [pow_succ, HahnSeries.order_mul (pow_ne_zero j hu0) hu0, ih]
              push_cast; ring
          rw [← hord_pow k]
          exact HahnSeries.order_le_of_coeff_ne_zero ((HahnSeries.mem_support (u ^ k) q).mp hk)
        have hk_lt : k < K := by
          by_contra hge
          push Not at hge
          have h1 : (K : ℚ) * u.order ≤ (k : ℚ) * u.order :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hu_pos.le
          linarith
        exact Set.mem_biUnion (Finset.mem_range.mpr hk_lt) ⟨hk, hq_le⟩

/-- **The completed perfect hull `F̂_0 = \widehat{𝔽_p((t))^{1/p^∞}}`** as a concrete subfield of
`HahnSeries ℚ (ZMod p)`. -/
def FhatSubfield (p : ℕ) [Fact p.Prime] : Subfield (HahnQ p) where
  carrier := { x : HahnQ p | Section5.IsPerfSeries p x }
  zero_mem' := Section5.isPerfSeries_zero p
  one_mem' := isPerfSeries_one p
  add_mem' hx hy := Section5.isPerfSeries_add hx hy
  neg_mem' hx := isPerfSeries_neg p hx
  mul_mem' hx hy := isPerfSeries_mul p hx hy
  inv_mem' := fun {_} hx => isPerfSeries_inv p hx

/-- The concrete type `F̂_0 = FhatField p`. -/
abbrev FhatField (p : ℕ) [Fact p.Prime] := (FhatSubfield p : Type)

/-- Restricted rank-1 valuation on `F̂_0`. -/
abbrev valFhat (p : ℕ) [Fact p.Prime] : Valuation (FhatField p) ℝ≥0 :=
  restrictVal (hahnVal p) (FhatSubfield p)

/-- Uniformizer `t ∈ F̂_0`. -/
def tFhat (p : ℕ) [Fact p.Prime] : FhatField p :=
  ⟨tHahn p, Section5.isPerfSeries_single (Section5.isZInvP_intCast p 1) 1⟩

instance instCharPFhat (p : ℕ) [Fact p.Prime] : CharP (FhatField p) p :=
  charP_subfield (p := p) (FhatSubfield p)

/-- **`F̂_0` is perfect** (explicit `p`-th root `y.coeff q = x.coeff (p * q)`). -/
instance instPerfectFieldFhat (p : ℕ) [Fact p.Prime] : PerfectField (FhatField p) := by
  have : PerfectRing (FhatField p) p := PerfectRing.ofSurjective (FhatField p) p fun x => by
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
    have hfin : ∀ B : ℚ, {q : ℚ | x.1.coeff ((p : ℚ) * q) ≠ 0 ∧ q ≤ B}.Finite := by
      intro B
      have hf : {r ∈ x.1.support | r ≤ (p : ℚ) * B}.Finite := x.2.2 ((p : ℚ) * B)
      refine (hf.preimage (fun a _ b _ h => mul_left_cancel₀ hp_ne h)).subset ?_
      intro q ⟨hq_ne, hq_le⟩
      exact ⟨(HahnSeries.mem_support x.1 _).mpr hq_ne, mul_le_mul_of_nonneg_left hq_le hp_pos.le⟩
    let y : HahnQ p :=
      { coeff := fun q => x.1.coeff ((p : ℚ) * q)
        isPWO_support' := Section5.isPWO_of_finite_below fun B => hfin B }
    have hy_perf : Section5.IsPerfSeries p y := by
      refine ⟨fun q hq => ?_, fun B => hfin B⟩
      have hpq : (p : ℚ) * q ∈ x.1.support :=
        (HahnSeries.mem_support x.1 _).mpr ((HahnSeries.mem_support y q).mp hq)
      have hdiv := Section5.isZInvP_div_p (x.2.1 _ hpq)
      rwa [mul_div_cancel_left₀ q hp_ne] at hdiv
    refine ⟨⟨y, hy_perf⟩, Subtype.ext ?_⟩
    ext q
    change (y ^ p).coeff q = x.1.coeff q
    rw [Section5.hahn_coeff_pow_prime (p := p) y q]
    change (x.1.coeff ((p : ℚ) * (q / (p : ℚ)))) ^ p = x.1.coeff q
    rw [mul_div_cancel₀ q hp_ne, ZMod.pow_card]
  exact PerfectRing.toPerfectField (FhatField p) p

/-- **`F̂_0` is Cauchy-complete (rank 1)**. -/
theorem isCauchyCompleteRankOne_Fhat (p : ℕ) [Fact p.Prime] :
    IsCauchyCompleteRankOne (valFhat p) := by
  intro a ha
  -- For every rational bound `B`, `a n` stabilizes on all exponents `q ≤ B` for large `n`.
  have hstab : ∀ B : ℚ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      ∀ q : ℚ, q ≤ B → (a m).1.coeff q = (a n).1.coeff q := by
    intro B
    set ε : ℝ≥0 := Real.toNNReal (Real.exp (-(B : ℝ)))
    have hε : 0 < ε := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_zero, Real.coe_toNNReal _ (Real.exp_pos _).le]
      exact Real.exp_pos _
    obtain ⟨N, hN⟩ := ha ε hε
    refine ⟨N, fun m n hm hn q hq => ?_⟩
    have hlt : (hahnVal p ((a m).1 - (a n).1) : ℝ) < Real.exp (-(B : ℝ)) := by
      have h1 := hN m n hm hn
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (Real.exp_pos _).le] at h1
      exact h1
    rw [hahnVal_lt_exp_neg_iff] at hlt
    rcases hlt with h0 | hord
    · exact sub_eq_zero.mp (congrArg (fun f : HahnQ p => f.coeff q) h0)
    · have hc0 : ((a m).1 - (a n).1).coeff q = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (lt_of_le_of_lt hq hord)
      exact sub_eq_zero.mp (by simpa using hc0)
  choose N_of hN_of using hstab
  -- Pointwise limit coefficient `limCoeff q := (a (N_of q)).1.coeff q`.
  let limCoeff : ℚ → ZMod p := fun q => (a (N_of q)).1.coeff q
  have hlim_eq : ∀ (B : ℚ) (n : ℕ), N_of B ≤ n → ∀ q ≤ B, limCoeff q = (a n).1.coeff q := by
    intro B n hn q hq
    set M := max (N_of q) n
    have h1 : (a (N_of q)).1.coeff q = (a M).1.coeff q :=
      hN_of q (N_of q) M le_rfl (le_max_left _ _) q le_rfl
    have h2 : (a n).1.coeff q = (a M).1.coeff q :=
      hN_of B n M hn (hn.trans (le_max_right _ _)) q hq
    exact h1.trans h2.symm
  have hlim_fin : ∀ B : ℚ, {q : ℚ | limCoeff q ≠ 0 ∧ q ≤ B}.Finite := by
    intro B
    refine ((a (N_of B)).2.2 B).subset fun q ⟨hq_ne, hq_le⟩ => ?_
    rw [hlim_eq B (N_of B) le_rfl q hq_le] at hq_ne
    exact ⟨(HahnSeries.mem_support _ q).mpr hq_ne, hq_le⟩
  let x : HahnQ p :=
    { coeff := limCoeff
      isPWO_support' := Section5.isPWO_of_finite_below hlim_fin }
  have hx_perf : Section5.IsPerfSeries p x := by
    refine ⟨fun q hq => ?_, hlim_fin⟩
    have hne : (a (N_of q)).1.coeff q ≠ 0 := (HahnSeries.mem_support x q).mp hq
    exact (a (N_of q)).2.1 q ((HahnSeries.mem_support _ q).mpr hne)
  refine ⟨⟨x, hx_perf⟩, fun ε hε => ?_⟩
  -- Pick `B : ℚ` with `exp(-B) < ε`.
  obtain ⟨B_nat, hB⟩ := exists_nat_gt (-Real.log (ε : ℝ))
  let B : ℚ := (B_nat : ℚ)
  have hexp_lt : Real.exp (-(B : ℝ)) < (ε : ℝ) := by
    have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    rw [← Real.exp_log hεR, Real.exp_lt_exp]
    have hB' : -Real.log (ε : ℝ) < (B : ℝ) := by exact_mod_cast hB
    linarith
  refine ⟨N_of B, fun n hn => ?_⟩
  rw [← NNReal.coe_lt_coe]
  change (hahnVal p ((a n).1 - x) : ℝ) < (ε : ℝ)
  refine lt_trans ?_ hexp_lt
  rw [hahnVal_lt_exp_neg_iff]
  by_cases h0 : (a n).1 - x = 0
  · exact Or.inl h0
  · right
    by_contra hle
    push Not at hle
    have hne : ((a n).1 - x).coeff ((a n).1 - x).order ≠ 0 :=
      HahnSeries.coeff_order_eq_zero.not.mpr h0
    have heq := hlim_eq B n hn ((a n).1 - x).order hle
    apply hne
    change (a n).1.coeff _ - limCoeff _ = 0
    rw [heq, sub_self]

/-- **`F̂_0` is Henselian** (immediate from rank-1 Cauchy completeness). -/
instance instHenselianFhat (p : ℕ) [Fact p.Prime] :
    HenselianLocalRing (ValRing (valFhat p)) :=
  henselian_of_completeRankOne (valFhat p) (isCauchyCompleteRankOne_Fhat p)

/-- **`F̂_0` has residue field `𝔽_p`**. -/
theorem resField_Fp_Fhat (p : ℕ) [Fact p.Prime] :
    ∀ r : ResField (valFhat p), r ^ p = r := by
  intro r
  obtain ⟨x, rfl⟩ := resMap_surjective (valFhat p) r
  have hle : hahnVal p x.1.1 ≤ 1 := x.2
  rw [hahnVal_le_one_iff] at hle
  set c : ZMod p := x.1.1.coeff 0
  let cF : FhatField p := ZMod.castHom (dvd_refl p) (FhatField p) c
  have hcF_val : cF.1 = HahnSeries.C c := by
    have hnat : c = (c.val : ZMod p) := (ZMod.natCast_zmod_val c).symm
    have h1 : cF = (c.val : FhatField p) := by
      simp only [cF]
      conv_lhs => rw [hnat]
      rw [map_natCast]
    rw [h1]
    change ((c.val : FhatField p).1) = HahnSeries.C c
    have h2 : ((c.val : FhatField p).1) = (c.val : HahnQ p) := by
      change (FhatSubfield p).subtype (c.val : FhatField p) = _
      exact map_natCast _ c.val
    rw [h2]
    conv_rhs => rw [hnat]
    rw [map_natCast]
  have hsub_lt : valFhat p (x.1 - cF) < 1 := by
    change hahnVal p (x.1.1 - cF.1) < 1
    rw [hcF_val, hahnVal_lt_one_iff]
    by_cases h0 : x.1.1 - HahnSeries.C c = 0
    · exact Or.inl h0
    · right
      by_contra hle0
      push Not at hle0
      set q := (x.1.1 - HahnSeries.C c).order
      have hq_ne : (x.1.1 - HahnSeries.C c).coeff q ≠ 0 :=
        HahnSeries.coeff_order_eq_zero.not.mpr h0
      by_cases hq0 : q = 0
      · apply hq_ne
        simp [hq0, c]
      · have hq_neg : q < 0 := lt_of_le_of_ne hle0 hq0
        have hc0 : (HahnSeries.C c : HahnQ p).coeff q = 0 := by
          rw [HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_right hq0]
        have hx0 : x.1.1.coeff q = 0 := by
          rcases hle with hx0 | hord
          · simp [hx0]
          · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hq_neg hord)
        apply hq_ne
        rw [HahnSeries.coeff_sub, hx0, hc0, sub_self]
  have hres_eq : resMap (valFhat p) x = resMap (valFhat p) ⟨cF, by
      change hahnVal p cF.1 ≤ 1
      rw [hcF_val]
      by_cases hc : c = 0
      · simp [hc]
      · rw [hahnVal_le_one_iff]; right
        rw [HahnSeries.C_apply, HahnSeries.order_single hc]⟩ := by
    rw [← sub_eq_zero, ← map_sub, resMap_eq_zero_iff]
    exact hsub_lt
  rw [hres_eq, ← map_pow]
  congr 1
  apply Subtype.ext
  change cF ^ p = cF
  simp only [cF, ← map_pow, ZMod.pow_card]

/-- **`(G2)` holds in `F̂_0`** (and will pass automatically to `F_0` and `K_alg` because `t^{q}` for
every `q ∈ ℤ[1/p]` already lies in `K_alg`). -/
theorem g2_coset_ZInvP {F : Type u} [Field F] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) (t₀ : F) (ht₀ : t₀ ≠ 0)
    (hpow : ∀ (m : ℤ) (a : ℕ), ∃ s : F, s ≠ 0 ∧ v s ^ (p ^ a) = v t₀ ^ m)
    (hord : ∀ x : F, x ≠ 0 → ∃ (m : ℤ) (a : ℕ), v x ^ (p ^ a) = v t₀ ^ m)
    (ℓ : ℕ) (hℓp : ℓ.Prime) (hℓne : ℓ ≠ p)
    (x : F) (hx : x ≠ 0) :
    ∃ i < ℓ, ∃ y : F, y ≠ 0 ∧ v (x / (t₀ ^ i * y ^ ℓ)) = 1 := by
  obtain ⟨m, a, hma⟩ := hord x hx
  -- Since `gcd(p^a, ℓ) = 1`, `p^a` is invertible mod `ℓ`, so pick `i < ℓ` with `i * p^a ≡ m (mod ℓ)`.
  have hcop : Nat.Coprime (p ^ a) ℓ :=
    ((hℓp.coprime_iff_not_dvd.mpr fun hd => hℓne ((Nat.prime_dvd_prime_iff_eq hℓp Fact.out).mp hd)).symm).pow_left a
  let u : (ZMod ℓ)ˣ := ZMod.unitOfCoprime (p ^ a) hcop
  let i : ℕ := (((m : ZMod ℓ) * (u⁻¹ : (ZMod ℓ)ˣ).1) : ZMod ℓ).val
  have _ : NeZero ℓ := ⟨hℓp.ne_zero⟩
  have hi_lt : i < ℓ := ZMod.val_lt _
  have hcong : (i : ZMod ℓ) * (p : ZMod ℓ) ^ a = (m : ZMod ℓ) := by
    have h1 : (i : ZMod ℓ) = (m : ZMod ℓ) * (u⁻¹ : (ZMod ℓ)ˣ).1 := ZMod.natCast_zmod_val _
    have hu_coe : (u : ZMod ℓ) = (p : ZMod ℓ) ^ a := by
      simp [u, ZMod.coe_unitOfCoprime]
    rw [h1, ← hu_coe, mul_assoc]
    have hinv : ((u⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * (u : ZMod ℓ) = 1 := by
      exact_mod_cast Units.inv_mul u
    rw [hinv, mul_one]
  have hdvd : (ℓ : ℤ) ∣ m - (i : ℤ) * (p : ℤ) ^ a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hcong, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  obtain ⟨y, hy_ne, hy_val⟩ := hpow k a
  refine ⟨i, hi_lt, y, hy_ne, ?_⟩
  have hden_ne : t₀ ^ i * y ^ ℓ ≠ 0 := mul_ne_zero (pow_ne_zero i ht₀) (pow_ne_zero ℓ hy_ne)
  rw [map_div₀]
  have hpa_pos : 0 < p ^ a := pow_pos (Fact.out : p.Prime).pos a
  -- Compare `v x` and `v (t₀^i * y^ℓ)` by raising both to the `(p^a)`-th power.
  have heq_pow : v x ^ (p ^ a) = v (t₀ ^ i * y ^ ℓ) ^ (p ^ a) := by
    have hvt₀ : v t₀ ≠ 0 := (Valuation.ne_zero_iff v).mpr ht₀
    rw [hma, map_mul, map_pow, map_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm ℓ (p ^ a),
      pow_mul (v y) (p ^ a) ℓ, hy_val]
    have h1 : v t₀ ^ (i * p ^ a) = v t₀ ^ ((i : ℤ) * (p : ℤ) ^ a) := by
      rw [← zpow_natCast]; congr 1
    have h2 : (v t₀ ^ k) ^ ℓ = v t₀ ^ ((ℓ : ℤ) * k) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
    rw [h1, h2, ← zpow_add₀ hvt₀]
    congr 1
    linarith
  have heq : v x = v (t₀ ^ i * y ^ ℓ) := by
    rcases lt_trichotomy (v x) (v (t₀ ^ i * y ^ ℓ)) with hlt | heq | hgt
    · exact absurd heq_pow (ne_of_lt (pow_lt_pow_left₀ hlt zero_le hpa_pos.ne'))
    · exact heq
    · exact absurd heq_pow (ne_of_gt (pow_lt_pow_left₀ hgt zero_le hpa_pos.ne'))
  rw [heq, div_self ((Valuation.ne_zero_iff v).mpr hden_ne)]

theorem g2_nonpow_ZInvP {F : Type u} [Field F] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) (t₀ : F) (ht₀_pos : 0 < v t₀) (ht₀_lt : v t₀ < 1)
    (hord : ∀ x : F, x ≠ 0 → ∃ (m : ℤ) (a : ℕ), v x ^ (p ^ a) = v t₀ ^ m)
    (ℓ : ℕ) (hℓp : ℓ.Prime) (hℓne : ℓ ≠ p)
    (y : F) (hy : y ≠ 0) :
    v (t₀ / y ^ ℓ) ≠ 1 := by
  intro h1
  obtain ⟨m, a, hma⟩ := hord y hy
  have hy_val : v t₀ = v y ^ ℓ := by
    rw [map_div₀, map_pow] at h1
    have hne : v y ^ ℓ ≠ 0 := pow_ne_zero ℓ ((Valuation.ne_zero_iff v).mpr hy)
    exact (div_eq_one_iff_eq hne).mp h1
  have hpow_eq : v t₀ ^ ((p : ℤ) ^ a) = v t₀ ^ ((ℓ : ℤ) * m) := by
    calc v t₀ ^ ((p : ℤ) ^ a) = v t₀ ^ (p ^ a) := by rw [← zpow_natCast]; push_cast; rfl
      _ = (v y ^ ℓ) ^ (p ^ a) := by rw [hy_val]
      _ = (v y ^ (p ^ a)) ^ ℓ := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (v t₀ ^ m) ^ ℓ := by rw [hma]
      _ = v t₀ ^ ((ℓ : ℤ) * m) := by rw [← zpow_natCast, ← zpow_mul, mul_comm]
  -- Since `0 < v t₀ < 1`, `n ↦ v t₀ ^ n` is strictly antitone on `ℤ`, hence injective.
  have hanti : StrictAnti (fun n : ℤ => v t₀ ^ n) := by
    intro r s hrs
    have hdiff : 0 < s - r := sub_pos.mpr hrs
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hdiff.le
    have hk_pos : 0 < k := by omega
    have hpow_lt : v t₀ ^ (s - r) < 1 := by
      rw [hk, zpow_natCast]
      exact pow_lt_one₀ ht₀_pos.le ht₀_lt hk_pos.ne'
    have hmul := mul_lt_mul_of_pos_left hpow_lt (zpow_pos ht₀_pos r)
    rw [← zpow_add₀ ht₀_pos.ne', add_sub_cancel, mul_one] at hmul
    exact hmul
  have hexp_eq : (p : ℤ) ^ a = (ℓ : ℤ) * m := hanti.injective hpow_eq
  have hdvd : (ℓ : ℤ) ∣ (p : ℤ) ^ a := ⟨m, hexp_eq⟩
  have hdvd_nat : ℓ ∣ p ^ a := by exact_mod_cast hdvd
  exact hℓne ((Nat.prime_dvd_prime_iff_eq hℓp Fact.out).mp (hℓp.dvd_of_dvd_pow hdvd_nat))

/-- Embedding `K_m = 𝔽_p((t^{1/p^m})) ↪ HahnQ p` via `n ↦ n / p^m`. -/
def scaleZToQ (p m : ℕ) : ℤ →+ ℚ where
  toFun n := (n : ℚ) / (p : ℚ) ^ m
  map_zero' := by simp
  map_add' a b := by push_cast; rw [add_div]

theorem scaleZToQ_strictMono (p : ℕ) [Fact p.Prime] (m : ℕ) :
    StrictMono (scaleZToQ p m) := by
  intro a b hab
  have hp : (0 : ℚ) < (p : ℚ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  exact div_lt_div_of_pos_right (by exact_mod_cast hab) hp

/-- Ring homomorphism `embKm p m : 𝔽_p((t)) ↪+* HahnQ p` sending `t ↦ t^{1/p^m}`. -/
def embKm (p : ℕ) [Fact p.Prime] (m : ℕ) : LaurentSeries (ZMod p) →+* HahnQ p :=
  HahnSeries.embDomainRingHom (scaleZToQ p m) (scaleZToQ_strictMono p m).injective
    (fun _ _ => (scaleZToQ_strictMono p m).le_iff_le)

theorem embKm_coeff_scale (m : ℕ) (y : LaurentSeries (ZMod p)) (n : ℤ) :
    (embKm p m y).coeff ((n : ℚ) / (p : ℚ) ^ m) = y.coeff n := by
  let f : ℤ ↪o ℚ :=
    ⟨⟨scaleZToQ p m, (scaleZToQ_strictMono p m).injective⟩,
      fun {_ _} => (scaleZToQ_strictMono p m).le_iff_le⟩
  change (HahnSeries.embDomain f y).coeff (f n) = y.coeff n
  exact HahnSeries.embDomain_coeff

/-- **Frobenius layer shift**: `(embKm p (m + 1) y)^p = embKm p m y` for every `y ∈ 𝔽_p((t))`. -/
theorem embKm_pow_char (m : ℕ) (y : LaurentSeries (ZMod p)) :
    (embKm p (m + 1) y) ^ p = embKm p m y := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
  ext q
  rw [Section5.hahn_coeff_pow_prime (p := p), ZMod.pow_card]
  by_cases hex : ∃ n : ℤ, q = (n : ℚ) / (p : ℚ) ^ m
  · obtain ⟨n, rfl⟩ := hex
    have hdiv : ((n : ℚ) / (p : ℚ) ^ m) / (p : ℚ) = (n : ℚ) / (p : ℚ) ^ (m + 1) := by
      rw [div_div, pow_succ]
    rw [hdiv, embKm_coeff_scale, embKm_coeff_scale]
  · have h1 : (embKm p m y).coeff q = 0 := by
      change (HahnSeries.embDomain _ y).coeff q = 0
      apply HahnSeries.embDomain_of_notMem_range
      intro hmem
      obtain ⟨n, hn⟩ := hmem
      exact hex ⟨n, hn.symm⟩
    have h2 : (embKm p (m + 1) y).coeff (q / (p : ℚ)) = 0 := by
      change (HahnSeries.embDomain _ y).coeff (q / (p : ℚ)) = 0
      apply HahnSeries.embDomain_of_notMem_range
      intro hmem
      obtain ⟨n, hn⟩ := hmem
      apply hex
      refine ⟨n, ?_⟩
      have hq : q / (p : ℚ) = (n : ℚ) / (p : ℚ) ^ (m + 1) := hn.symm
      calc q = (q / (p : ℚ)) * (p : ℚ) := (div_mul_cancel₀ q hp_ne).symm
        _ = ((n : ℚ) / (p : ℚ) ^ (m + 1)) * (p : ℚ) := by rw [hq]
        _ = (n : ℚ) / (p : ℚ) ^ m := by rw [pow_succ]; field_simp [hp_ne]
    rw [h1, h2]

theorem embKm_pow_char_pow (m : ℕ) (y : LaurentSeries (ZMod p)) :
    (embKm p m y) ^ (p ^ m) = embKm p 0 y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_mul, embKm_pow_char, ih]

/-- Transition map `K_m ↪ K_{m'}` when `m ≤ m'`. -/
theorem embKm_lift {m m' : ℕ} (h : m ≤ m') (y : LaurentSeries (ZMod p)) :
    ∃ y' : LaurentSeries (ZMod p), embKm p m' y' = embKm p m y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨y ^ (p ^ k), ?_⟩
  rw [map_pow]
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, pow_succ', pow_mul, embKm_pow_char, ih]

/-- **The perfect hull `F_0 = 𝔽_p((t))^{1/p^∞} = ⋃_m 𝔽_p((t^{1/p^m}))`** as a concrete subfield of
`HahnQ p`. -/
def F0Subfield (p : ℕ) [Fact p.Prime] : Subfield (HahnQ p) where
  carrier := { x : HahnQ p | ∃ (m : ℕ) (y : LaurentSeries (ZMod p)), embKm p m y = x }
  zero_mem' := ⟨0, 0, map_zero _⟩
  one_mem' := ⟨0, 1, map_one _⟩
  add_mem' := by
    rintro x₁ x₂ ⟨m₁, y₁, rfl⟩ ⟨m₂, y₂, rfl⟩
    obtain ⟨z₁, hz₁⟩ := embKm_lift p (le_max_left m₁ m₂) y₁
    obtain ⟨z₂, hz₂⟩ := embKm_lift p (le_max_right m₁ m₂) y₂
    exact ⟨max m₁ m₂, z₁ + z₂, by rw [map_add, hz₁, hz₂]⟩
  neg_mem' := by
    rintro x ⟨m, y, rfl⟩
    exact ⟨m, -y, map_neg _ y⟩
  mul_mem' := by
    rintro x₁ x₂ ⟨m₁, y₁, rfl⟩ ⟨m₂, y₂, rfl⟩
    obtain ⟨z₁, hz₁⟩ := embKm_lift p (le_max_left m₁ m₂) y₁
    obtain ⟨z₂, hz₂⟩ := embKm_lift p (le_max_right m₁ m₂) y₂
    exact ⟨max m₁ m₂, z₁ * z₂, by rw [map_mul, hz₁, hz₂]⟩
  inv_mem' := by
    rintro x ⟨m, y, rfl⟩
    exact ⟨m, y⁻¹, map_inv₀ _ y⟩

/-- Inclusion `F_0 ≤ F̂_0` inside `HahnQ p`. -/
theorem F0Subfield_le_FhatSubfield (p : ℕ) [Fact p.Prime] :
    F0Subfield p ≤ FhatSubfield p := by
  rintro x ⟨m, y, rfl⟩
  have hp_pos : (0 : ℚ) < (p : ℚ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨fun q hq => ?_, fun B => ?_⟩
  · by_contra hnot
    have h0 : (embKm p m y).coeff q = 0 := by
      change (HahnSeries.embDomain _ y).coeff q = 0
      apply HahnSeries.embDomain_of_notMem_range
      intro ⟨n, hn⟩
      exact hnot ⟨n, m, hn.symm⟩
    exact (HahnSeries.mem_support _ q).mp hq h0
  · by_cases hy0 : y = 0
    · simp [hy0]
    · set low : ℤ := y.order
      set high : ℤ := ⌈B * (p : ℚ) ^ m⌉
      have hfin : ((Finset.Icc low high).image (fun n : ℤ => (n : ℚ) / (p : ℚ) ^ m) : Set ℚ).Finite :=
        Finset.finite_toSet _
      refine hfin.subset fun q ⟨hq_supp, hq_le⟩ => ?_
      have hne : (embKm p m y).coeff q ≠ 0 := (HahnSeries.mem_support _ q).mp hq_supp
      have hrange : q ∈ Set.range (scaleZToQ p m) := by
        by_contra hnr
        exact hne (HahnSeries.embDomain_of_notMem_range hnr)
      obtain ⟨n, rfl⟩ := hrange
      have hyn : y.coeff n ≠ 0 := by
        change (embKm p m y).coeff ((n : ℚ) / (p : ℚ) ^ m) ≠ 0 at hne
        rwa [embKm_coeff_scale] at hne
      have hn_lo : low ≤ n := HahnSeries.order_le_of_coeff_ne_zero hyn
      have hn_hi : n ≤ high := by
        have h1 : (n : ℚ) ≤ B * (p : ℚ) ^ m := (div_le_iff₀ hp_pos).mp hq_le
        exact (Int.cast_le (R := ℚ)).mp (h1.trans (Int.le_ceil _))
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn_lo, hn_hi⟩, rfl⟩)

/-- The concrete type `F_0 = F0Field p`. -/
abbrev F0Field (p : ℕ) [Fact p.Prime] := (F0Subfield p : Type)

/-- Restricted rank-1 valuation on `F_0`. -/
abbrev valF0 (p : ℕ) [Fact p.Prime] : Valuation (F0Field p) ℝ≥0 :=
  restrictVal (hahnVal p) (F0Subfield p)

/-- Uniformizer `t ∈ F_0`. -/
def tF0 (p : ℕ) [Fact p.Prime] : F0Field p :=
  ⟨tHahn p, ⟨0, HahnSeries.single 1 1, by
    ext q
    change (HahnSeries.embDomain _ (HahnSeries.single (1 : ℤ) (1 : ZMod p))).coeff q =
      (HahnSeries.single (1 : ℚ) (1 : ZMod p)).coeff q
    rw [HahnSeries.embDomain_single]
    simp [scaleZToQ]⟩⟩

instance instCharPF0 (p : ℕ) [Fact p.Prime] : CharP (F0Field p) p :=
  charP_subfield (p := p) (F0Subfield p)

/-- **`F_0` is perfect**. -/
instance instPerfectFieldF0 (p : ℕ) [Fact p.Prime] : PerfectField (F0Field p) := by
  have : PerfectRing (F0Field p) p := PerfectRing.ofSurjective (F0Field p) p fun x => by
    obtain ⟨m, y, hy⟩ := x.2
    refine ⟨⟨embKm p (m + 1) y, ⟨m + 1, y, rfl⟩⟩, Subtype.ext ?_⟩
    exact (embKm_pow_char p m y).trans hy
  exact PerfectRing.toPerfectField (F0Field p) p

/-- Rank-1 Cauchy completeness of `K_0 = 𝔽_p((t))` via `embKm p 0` (so every `K_m` is Henselian). -/
theorem isCauchyCompleteRankOne_laurentSeries (p : ℕ) [Fact p.Prime] :
    IsCauchyCompleteRankOne ((hahnVal p).comap (embKm p 0)) := by
  intro a ha
  -- Lift to `F̂_0`, take Cauchy limit `x`, and note all exponents of `a n` are integers, so `x ∈ K_0`.
  let aHat : ℕ → FhatField p := fun n =>
    ⟨embKm p 0 (a n), F0Subfield_le_FhatSubfield p ⟨0, a n, rfl⟩⟩
  have haHat : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      valFhat p (aHat m - aHat n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := ha ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have h1 := hN m n hm hn
    change hahnVal p (embKm p 0 (a m - a n)) < ε at h1
    rw [map_sub] at h1
    exact h1
  obtain ⟨xHat, hxHat⟩ := isCauchyCompleteRankOne_Fhat p aHat haHat
  have hx_int : ∀ q ∈ xHat.1.support, ∃ k : ℤ, q = (k : ℚ) := by
    intro q hq
    have hq_ne : xHat.1.coeff q ≠ 0 := (HahnSeries.mem_support _ q).mp hq
    set ε : ℝ≥0 := Real.toNNReal (Real.exp (-(q : ℝ)))
    have hε : 0 < ε := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_zero, Real.coe_toNNReal _ (Real.exp_pos _).le]
      exact Real.exp_pos _
    obtain ⟨N, hN⟩ := hxHat ε hε
    have hlt : (hahnVal p (embKm p 0 (a N) - xHat.1) : ℝ) < Real.exp (-(q : ℝ)) := by
      have h1 := hN N le_rfl
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (Real.exp_pos _).le] at h1
      exact h1
    rw [hahnVal_lt_exp_neg_iff] at hlt
    have hcoeff_eq : (embKm p 0 (a N)).coeff q = xHat.1.coeff q := by
      rcases hlt with h0 | hord
      · exact sub_eq_zero.mp (congrArg (fun f : HahnQ p => f.coeff q) h0)
      · exact sub_eq_zero.mp (by
          simpa using HahnSeries.coeff_eq_zero_of_lt_order hord)
    have hneN : (embKm p 0 (a N)).coeff q ≠ 0 := by rwa [hcoeff_eq]
    by_contra hnot
    apply hneN
    apply HahnSeries.embDomain_of_notMem_range
    intro ⟨k, hk⟩
    apply hnot
    refine ⟨k, ?_⟩
    simpa [scaleZToQ] using hk.symm
  -- Build `y : LaurentSeries (ZMod p)` with `y.coeff k = xHat.1.coeff k`.
  have hy_pwo : {k : ℤ | xHat.1.coeff (k : ℚ) ≠ 0}.IsPWO := by
    rw [Set.isPWO_iff_isWF]
    change WellFounded (fun a b : {k : ℤ | xHat.1.coeff (k : ℚ) ≠ 0} => a.1 < b.1)
    rw [WellFounded.wellFounded_iff_has_min]
    intro U hU
    obtain ⟨b, hb⟩ := hU
    have hfin : {q ∈ xHat.1.support | q ≤ (b.1 : ℚ)}.Finite := xHat.2.2 (b.1 : ℚ)
    have hUfin : (U ∩ {k : {k : ℤ | xHat.1.coeff (k : ℚ) ≠ 0} | k.1 ≤ b.1}).Finite := by
      refine (hfin.preimage (fun x _ y _ h => Subtype.ext (Int.cast_injective h))).subset ?_
      rintro k ⟨_, hle⟩
      exact ⟨(HahnSeries.mem_support _ (k.1 : ℚ)).mpr k.2, Int.cast_le.mpr hle⟩
    have hne : (U ∩ {k : {k : ℤ | xHat.1.coeff (k : ℚ) ≠ 0} | k.1 ≤ b.1}).Nonempty :=
      ⟨b, hb, show b.1 ≤ b.1 from le_rfl⟩
    let F := hUfin.toFinset
    have hFne : F.Nonempty := by obtain ⟨k, hk⟩ := hne; exact ⟨k, hUfin.mem_toFinset.mpr hk⟩
    let m := F.min' hFne
    have hm := hUfin.mem_toFinset.mp (Finset.min'_mem F hFne)
    refine ⟨m, hm.1, fun k hk hlt => ?_⟩
    exact not_lt_of_ge (Finset.min'_le F k (hUfin.mem_toFinset.mpr ⟨hk, hlt.le.trans hm.2⟩)) hlt
  let y : LaurentSeries (ZMod p) := { coeff := fun k => xHat.1.coeff (k : ℚ), isPWO_support' := hy_pwo }
  have hy_eq : embKm p 0 y = xHat.1 := by
    ext q
    by_cases hex : ∃ k : ℤ, q = (k : ℚ)
    · obtain ⟨k, rfl⟩ := hex
      have h1 := embKm_coeff_scale p 0 y k
      simpa using h1
    · have h0 : xHat.1.coeff q = 0 := by
        by_contra hne
        exact hex (hx_int q ((HahnSeries.mem_support _ q).mpr hne))
      have h1 : (embKm p 0 y).coeff q = 0 := by
        apply HahnSeries.embDomain_of_notMem_range
        intro ⟨k, hk⟩
        exact hex ⟨k, by simpa [scaleZToQ] using hk.symm⟩
      rw [h0, h1]
  refine ⟨y, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hxHat ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  change hahnVal p (embKm p 0 (a n - y)) < ε
  rw [map_sub, hy_eq]
  exact h1

/-- **`F_0` is Henselian** (every polynomial over `𝒪_{F_0}` lies in some `K_m ≅ 𝔽_p((t))`, which is
complete rank-1 hence Henselian). -/
instance instHenselianF0 (p : ℕ) [Fact p.Prime] :
    HenselianLocalRing (ValRing (valF0 p)) where
  is_henselian f hf a₀ hfa₀ hderiv := by
    -- Find a single layer `m` containing `a₀` and all coefficients of `f`.
    have hex_m : ∃ m : ℕ,
        (∃ y₀ : LaurentSeries (ZMod p), embKm p m y₀ = (a₀ : F0Field p).1) ∧
        (∀ i ∈ Finset.range (f.natDegree + 1),
          ∃ y : LaurentSeries (ZMod p), embKm p m y = (f.coeff i : F0Field p).1) := by
      have ha_mem := (a₀ : F0Field p).2
      obtain ⟨m₀, y₀, hy₀⟩ := ha_mem
      have hfin : ∀ S : Finset ℕ, ∃ m : ℕ, m₀ ≤ m ∧
          ∀ i ∈ S, ∃ y : LaurentSeries (ZMod p), embKm p m y = (f.coeff i : F0Field p).1 := by
        intro S
        induction S using Finset.induction with
        | empty => exact ⟨m₀, le_rfl, fun _ h => by simp at h⟩
        | @insert i S _ ih =>
          obtain ⟨m₁, hm₁, hS⟩ := ih
          obtain ⟨m₂, y₂, hy₂⟩ := (f.coeff i : F0Field p).2
          refine ⟨max m₁ m₂, hm₁.trans (le_max_left _ _), fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjS
          · obtain ⟨y', hy'⟩ := embKm_lift p (le_max_right m₁ m₂) y₂
            exact ⟨y', hy'.trans hy₂⟩
          · obtain ⟨yj, hyj⟩ := hS j hjS
            obtain ⟨y', hy'⟩ := embKm_lift p (le_max_left m₁ m₂) yj
            exact ⟨y', hy'.trans hyj⟩
      obtain ⟨m, hm₀, hS⟩ := hfin (Finset.range (f.natDegree + 1))
      obtain ⟨y₀', hy₀'⟩ := embKm_lift p hm₀ y₀
      exact ⟨m, ⟨y₀', hy₀'.trans hy₀⟩, hS⟩
    obtain ⟨m, ⟨y₀, hy₀⟩, hcoeffs⟩ := hex_m
    -- Pull `f` and `a₀` back to `LaurentSeries (ZMod p)` via `embKm p m`.
    -- Notice `(hahnVal p (embKm p m y))^(p^m) = hahnVal p (embKm p 0 y)`, so `ValRing` coincides!
    let vK0 : Valuation (LaurentSeries (ZMod p)) ℝ≥0 := (hahnVal p).comap (embKm p 0)
    have hval_km : ∀ y : LaurentSeries (ZMod p),
        (hahnVal p (embKm p m y)) ^ (p ^ m) = vK0 y := fun y => by
      rw [← map_pow, embKm_pow_char_pow]; rfl
    have hle1_iff : ∀ y : LaurentSeries (ZMod p), hahnVal p (embKm p m y) ≤ 1 ↔ vK0 y ≤ 1 := by
      intro y
      rw [← hval_km y]
      have hpm : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
      constructor
      · intro h; exact pow_le_one₀ zero_le h
      · intro h; by_contra hgt; push Not at hgt
        exact not_lt_of_ge h (one_lt_pow₀ hgt hpm)
    have hlt1_iff : ∀ y : LaurentSeries (ZMod p), hahnVal p (embKm p m y) < 1 ↔ vK0 y < 1 := by
      intro y
      rw [← hval_km y]
      have hpm : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
      constructor
      · intro h; exact pow_lt_one₀ zero_le h hpm
      · intro h; by_contra hge; push Not at hge
        exact not_le_of_gt h (one_le_pow₀ hge)
    have heq1_iff : ∀ y : LaurentSeries (ZMod p), hahnVal p (embKm p m y) = 1 ↔ vK0 y = 1 := by
      intro y
      rw [← hval_km y]
      have hpm : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
      constructor
      · intro h; rw [h, one_pow]
      · intro h
        rcases lt_trichotomy (hahnVal p (embKm p m y)) 1 with hlt | heq | hgt
        · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le hlt hpm))
        · exact heq
        · exact absurd h (ne_of_gt (one_lt_pow₀ hgt hpm))
    have : HenselianLocalRing (ValRing vK0) :=
      henselian_of_completeRankOne vK0 (isCauchyCompleteRankOne_laurentSeries p)
    -- Build the ring hom `ψ : ValRing vK0 →+* ValRing (valF0 p)`.
    let ψ : ValRing vK0 →+* ValRing (valF0 p) :=
      { toFun := fun z => ⟨⟨embKm p m z.1, ⟨m, z.1, rfl⟩⟩, (hle1_iff z.1).mpr z.2⟩
        map_one' := Subtype.ext (Subtype.ext (map_one _))
        map_mul' := fun a b => Subtype.ext (Subtype.ext (map_mul _ a.1 b.1))
        map_zero' := Subtype.ext (Subtype.ext (map_zero _))
        map_add' := fun a b => Subtype.ext (Subtype.ext (map_add _ a.1 b.1)) }
    have hψ_inj : Function.Injective ψ := fun a b hab => by
      have h1 : embKm p m a.1 = embKm p m b.1 :=
        congrArg (fun z : ValRing (valF0 p) => z.1.1) hab
      exact Subtype.ext ((embKm p m).injective h1)
    let y₀V : ValRing vK0 := ⟨y₀, (hle1_iff y₀).mp (by rw [hy₀]; exact a₀.2)⟩
    have hψy₀ : ψ y₀V = a₀ := Subtype.ext (Subtype.ext hy₀)
    -- Lift coefficients of `f` to `fK0 : Polynomial (ValRing vK0)` with `fK0.map ψ = f`.
    let coeffK0 : ℕ → ValRing vK0 := fun i =>
      if hi : i ∈ Finset.range (f.natDegree + 1) then
        ⟨Classical.choose (hcoeffs i hi),
          (hle1_iff _).mp (by rw [Classical.choose_spec (hcoeffs i hi)]; exact (f.coeff i).2)⟩
      else 0
    let fK0 : Polynomial (ValRing vK0) :=
      ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.C (coeffK0 i) * Polynomial.X ^ i
    have hfK0_map : fK0.map ψ = f := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
      change (fK0.map ψ).coeff i = f.coeff i
      rw [Polynomial.coeff_map]
      have hcoeff : fK0.coeff i =
          ∑ j ∈ Finset.range (f.natDegree + 1), if i = j then coeffK0 j else 0 := by
        change (Polynomial.lcoeff (ValRing vK0) i) fK0 = _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
      rw [hcoeff]
      by_cases hi : i ∈ Finset.range (f.natDegree + 1)
      · rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, coeffK0, hi]
          exact Subtype.ext (Subtype.ext (Classical.choose_spec (hcoeffs i hi)))
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd hi h
      · rw [Finset.sum_eq_zero (fun j hj => by
          have hij : i ≠ j := fun h => hi (h ▸ hj)
          simp [hij]), map_zero]
        have hgt : f.natDegree < i := by
          simp only [Finset.mem_range, not_lt] at hi; omega
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
    have hfK0_monic : fK0.Monic := by
      have hnd : fK0.natDegree = f.natDegree := by
        rw [← hfK0_map, Polynomial.natDegree_map_eq_of_injective hψ_inj]
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd]
      apply hψ_inj
      rw [map_one, ← Polynomial.coeff_map, hfK0_map]
      exact hf
    have hev_eq : ψ (fK0.eval y₀V) = f.eval a₀ := by
      rw [← hfK0_map, ← hψy₀, Polynomial.eval_map, ← Polynomial.eval₂_id, Polynomial.hom_eval₂]
      rfl
    have hder_eq : ψ (fK0.derivative.eval y₀V) = f.derivative.eval a₀ := by
      rw [← hfK0_map, ← hψy₀, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.eval₂_id,
        Polynomial.hom_eval₂]
      rfl
    have hK0_ev : fK0.eval y₀V ∈ MaxIdeal vK0 := by
      rw [mem_maxIdeal_iff, ← hlt1_iff]
      have h1 : valF0 p ((f.eval a₀ : ValRing (valF0 p)) : F0Field p) < 1 :=
        (mem_maxIdeal_iff (valF0 p) _).mp hfa₀
      rw [← hev_eq] at h1
      exact h1
    have hK0_der : IsUnit (fK0.derivative.eval y₀V) := by
      rw [isUnit_valRing_iff, ← heq1_iff]
      have h1 : valF0 p ((f.derivative.eval a₀ : ValRing (valF0 p)) : F0Field p) = 1 :=
        (isUnit_valRing_iff (valF0 p) _).mp hderiv
      rw [← hder_eq] at h1
      exact h1
    obtain ⟨r, hr_root, hr_sub⟩ := HenselianLocalRing.is_henselian fK0 hfK0_monic y₀V hK0_ev hK0_der
    refine ⟨ψ r, ?_, ?_⟩
    · rw [Polynomial.IsRoot, ← hfK0_map, Polynomial.eval_map]
      have h := Polynomial.hom_eval₂ fK0 (RingHom.id _) ψ r
      simp only [RingHom.comp_id, Polynomial.eval₂_id] at h
      rw [← h, hr_root, map_zero]
    · rw [mem_maxIdeal_iff, ← hψy₀, ← map_sub]
      change hahnVal p (embKm p m (r - y₀V).1) < 1
      rw [hlt1_iff]
      exact (mem_maxIdeal_iff vK0 _).mp hr_sub

/-- Canonical subfield inclusion `F_0 ↪+* F̂_0`. -/
def f0ToFhat (p : ℕ) [Fact p.Prime] : F0Field p →+* FhatField p :=
  Subfield.inclusion (F0Subfield_le_FhatSubfield p)

/-- `F_0` as a subfield of `F̂_0`. -/
def F0InFhat (p : ℕ) [Fact p.Prime] : Subfield (FhatField p) :=
  (f0ToFhat p).fieldRange

/-- The subfield `𝔽_p(t)` inside `F_0` (via `RatFunc (ZMod p) ↪ LaurentSeries (ZMod p) ↪ F_0`). -/
def ratFuncToF0 (p : ℕ) [Fact p.Prime] : RatFunc (ZMod p) →+* F0Field p where
  toFun x := ⟨embKm p 0 (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) x),
    ⟨0, algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) x, rfl⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

def ratFuncSubfield (p : ℕ) [Fact p.Prime] : Subfield (F0Field p) :=
  (ratFuncToF0 p).fieldRange

/-- **The prime-model field `K_alg = F_0 ∩ \overline{𝔽_p(t)}`** (Definition in `paper.tex` §1.2,
§2.1): the relative algebraic closure of `𝔽_p(t)` in `F_0`. -/
def KalgSubfield (p : ℕ) [Fact p.Prime] : Subfield (F0Field p) :=
  relAlgClosure (ratFuncSubfield p)

/-- The concrete type `K_alg = KalgField p`. -/
abbrev KalgField (p : ℕ) [Fact p.Prime] := (KalgSubfield p : Type)

/-- Restricted rank-1 valuation on `K_alg`. -/
abbrev valKalg (p : ℕ) [Fact p.Prime] : Valuation (KalgField p) ℝ≥0 :=
  restrictVal (valF0 p) (KalgSubfield p)

/-- Every `t^{m/p^a}` (`m : ℤ, a : ℕ`) lies in `K_alg`! -/
theorem single_zinvp_mem_F0 (m : ℤ) (a : ℕ) :
    HahnSeries.single ((m : ℚ) / (p : ℚ) ^ a) (1 : ZMod p) ∈ F0Subfield p := by
  refine ⟨a, HahnSeries.single m (1 : ZMod p), ?_⟩
  change HahnSeries.embDomain _ (HahnSeries.single m (1 : ZMod p)) = _
  rw [HahnSeries.embDomain_single]
  rfl

theorem tF0_mem_ratFuncSubfield : tF0 p ∈ ratFuncSubfield p := by
  refine ⟨RatFunc.X, Subtype.ext ?_⟩
  change embKm p 0 (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) RatFunc.X) = tHahn p
  have hX : algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) RatFunc.X =
      HahnSeries.single (1 : ℤ) (1 : ZMod p) := RatFunc.coe_X
  rw [hX]
  change HahnSeries.embDomain _ (HahnSeries.single (1 : ℤ) (1 : ZMod p)) = _
  rw [HahnSeries.embDomain_single]
  simp [tHahn, scaleZToQ]

theorem single_zinvp_mem_Kalg (m : ℤ) (a : ℕ) :
    (⟨HahnSeries.single ((m : ℚ) / (p : ℚ) ^ a) (1 : ZMod p), single_zinvp_mem_F0 p m a⟩ :
      F0Field p) ∈ KalgSubfield p := by
  -- Its `p^a`-th power is `tF0^m ∈ ratFuncSubfield p`, hence algebraic over `ratFuncSubfield p`!
  set s : F0Field p :=
    ⟨HahnSeries.single ((m : ℚ) / (p : ℚ) ^ a) (1 : ZMod p), single_zinvp_mem_F0 p m a⟩
  have hpow_single : ∀ (q : ℚ) (k : ℕ),
      (HahnSeries.single q (1 : ZMod p)) ^ k = HahnSeries.single ((k : ℚ) * q) (1 : ZMod p) := by
    intro q k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
      congr 1; push_cast; ring
  have hpow_eq : s ^ (p ^ a) = tF0 p ^ m := by
    apply Subtype.ext
    change (HahnSeries.single ((m : ℚ) / (p : ℚ) ^ a) (1 : ZMod p)) ^ (p ^ a) =
      (tHahn p) ^ m
    have h2 : (tHahn p) ^ m = HahnSeries.single (m : ℚ) (1 : ZMod p) := by
      cases m with
      | ofNat k =>
        simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast, tHahn, hpow_single, mul_one]
      | negSucc k =>
        simp only [zpow_negSucc, Int.cast_negSucc, tHahn, hpow_single, mul_one,
          HahnSeries.inv_single, inv_one]
    rw [hpow_single, h2]
    have hp_ne : (p : ℚ) ^ a ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hq_eq : ((p ^ a : ℕ) : ℚ) * ((m : ℚ) / (p : ℚ) ^ a) = (m : ℚ) := by
      push_cast; exact mul_div_cancel₀ (m : ℚ) hp_ne
    rw [hq_eq]
  have hmem_pow : s ^ (p ^ a) ∈ ratFuncSubfield p := by
    rw [hpow_eq]
    exact (ratFuncSubfield p).zpow_mem (tF0_mem_ratFuncSubfield p) m
  have halg : IsAlgebraic (ratFuncSubfield p) s := by
    refine ⟨Polynomial.X ^ (p ^ a) - Polynomial.C ⟨s ^ (p ^ a), hmem_pow⟩, ?_, ?_⟩
    · exact (Polynomial.monic_X_pow_sub_C _ (pow_ne_zero a (Fact.out : p.Prime).ne_zero)).ne_zero
    · rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      exact sub_self _
  exact halg

/-- Uniformizer `t ∈ K_alg`. -/
def tKalg (p : ℕ) [Fact p.Prime] : KalgField p :=
  ⟨tF0 p, le_relAlgClosure (ratFuncSubfield p) (tF0_mem_ratFuncSubfield p)⟩

instance instCharPKalg (p : ℕ) [Fact p.Prime] : CharP (KalgField p) p :=
  charP_subfield (p := p) (KalgSubfield p)

instance instPerfectFieldKalg (p : ℕ) [Fact p.Prime] : PerfectField (KalgField p) :=
  relAlgClosure_isPerfect (ratFuncSubfield p)

instance instHenselianKalg (p : ℕ) [Fact p.Prime] :
    HenselianLocalRing (ValRing (valKalg p)) :=
  relAlgClosure_isHenselian (valF0 p) (ratFuncSubfield p)

theorem Kalg_isRelAlgClosed_in_F0 (p : ℕ) [Fact p.Prime] :
    IsRelAlgClosed (KalgSubfield p) :=
  relAlgClosure_isRelAlgClosed (ratFuncSubfield p)

/-- Canonical inclusions `K_alg ↪+* F_0 ↪+* F̂_0`. -/
def kalgToF0 (p : ℕ) [Fact p.Prime] : KalgField p →+* F0Field p :=
  (KalgSubfield p).subtype

def kalgToFhat (p : ℕ) [Fact p.Prime] : KalgField p →+* FhatField p :=
  (f0ToFhat p).comp (kalgToF0 p)

/-- **`K_alg` is dense in `F̂_0`** (and hence `F_0` is dense in `F̂_0`, and `K_alg` is dense in `F_0`):
every truncation `∑_{q ≤ B} c_q t^q` of a series in `F̂_0` is a finite `𝔽_p`-linear combination of
elements `t^{m/p^a} ∈ K_alg`! -/
theorem Kalg_dense_in_Fhat (p : ℕ) [Fact p.Prime] :
    ∀ (x : FhatField p) (γ : ℝ≥0), 0 < γ →
      ∃ a : KalgField p, valFhat p (x - kalgToFhat p a) < γ := by
  intro x γ hγ
  obtain ⟨B_nat, hB⟩ := exists_nat_gt (-Real.log (γ : ℝ))
  let B : ℚ := (B_nat : ℚ)
  have hexp_lt : Real.exp (-(B : ℝ)) < (γ : ℝ) := by
    have hγR : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ
    rw [← Real.exp_log hγR, Real.exp_lt_exp]
    have hB' : -Real.log (γ : ℝ) < (B : ℝ) := by exact_mod_cast hB
    linarith
  let S : Finset ℚ := (x.2.2 B).toFinset
  -- Each `q ∈ S` has `IsZInvP p q`, so `single q (x.1.coeff q) ∈ kalgToFhat(K_alg)`.
  have hterm : ∀ q ∈ S, ∃ a : KalgField p,
      (kalgToFhat p a).1 = HahnSeries.single q (x.1.coeff q) := by
    intro q hq
    have hq_supp : q ∈ x.1.support := ((x.2.2 B).mem_toFinset.mp hq).1
    obtain ⟨m, a_exp, rfl⟩ := x.2.1 q hq_supp
    let s : KalgField p :=
      ⟨⟨HahnSeries.single ((m : ℚ) / (p : ℚ) ^ a_exp) (1 : ZMod p),
        single_zinvp_mem_F0 p m a_exp⟩, single_zinvp_mem_Kalg p m a_exp⟩
    set c : ZMod p := x.1.coeff ((m : ℚ) / (p : ℚ) ^ a_exp)
    let cK : KalgField p := ZMod.castHom (dvd_refl p) (KalgField p) c
    refine ⟨cK * s, ?_⟩
    have hcK_val : (kalgToFhat p cK).1 = HahnSeries.C c := by
      have hnat : c = (c.val : ZMod p) := (ZMod.natCast_zmod_val c).symm
      have h1 : cK = (c.val : KalgField p) := by
        simp only [cK]
        conv_lhs => rw [hnat]
        rw [map_natCast]
      rw [h1, map_natCast]
      change ((c.val : FhatField p).1) = HahnSeries.C c
      have h2 : ((c.val : FhatField p).1) = (c.val : HahnQ p) :=
        map_natCast (FhatSubfield p).subtype c.val
      rw [h2]
      conv_rhs => rw [hnat]
      rw [map_natCast]
    change (kalgToFhat p cK).1 * (kalgToFhat p s).1 = _
    rw [hcK_val]
    change HahnSeries.single (0 : ℚ) (x.1.coeff ((m : ℚ) / (p : ℚ) ^ a_exp)) *
      HahnSeries.single ((m : ℚ) / (p : ℚ) ^ a_exp) (1 : ZMod p) = _
    rw [HahnSeries.single_mul_single, zero_add, mul_one]
  choose termOf htermOf using hterm
  let approx : KalgField p := ∑ q ∈ S.attach, termOf q.1 q.2
  refine ⟨approx, ?_⟩
  rw [← NNReal.coe_lt_coe]
  change (hahnVal p (x.1 - (kalgToFhat p approx).1) : ℝ) < (γ : ℝ)
  refine lt_trans ?_ hexp_lt
  rw [hahnVal_lt_exp_neg_iff]
  by_cases h0 : x.1 - (kalgToFhat p approx).1 = 0
  · exact Or.inl h0
  · right
    by_contra hle
    push Not at hle
    set r := (x.1 - (kalgToFhat p approx).1).order
    have hr_ne : (x.1 - (kalgToFhat p approx).1).coeff r ≠ 0 :=
      HahnSeries.coeff_order_eq_zero.not.mpr h0
    have happrox_coeff : (kalgToFhat p approx).1.coeff r =
        if r ∈ S then x.1.coeff r else 0 := by
      have hsum : (kalgToFhat p approx).1 =
          ∑ q ∈ S.attach, HahnSeries.single q.1 (x.1.coeff q.1) := by
        change (FhatSubfield p).subtype (kalgToFhat p (∑ q ∈ S.attach, termOf q.1 q.2)) = _
        rw [map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro q _
        exact htermOf q.1 q.2
      rw [hsum, HahnSeries.coeff_sum]
      by_cases hrS : r ∈ S
      · simp only [hrS, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨r, hrS⟩]
        · simp
        · intro q _ hqr
          have hne : q.1 ≠ r := fun h => hqr (Subtype.ext h)
          simp only [HahnSeries.coeff_single, hne.symm, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_attach S ⟨r, hrS⟩) h
      · simp only [hrS, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro q _
        have hne : q.1 ≠ r := fun h => hrS (h ▸ q.2)
        simp only [HahnSeries.coeff_single, hne.symm, ↓reduceIte]
    apply hr_ne
    rw [HahnSeries.coeff_sub, happrox_coeff]
    by_cases hrS : r ∈ S
    · simp [hrS]
    · simp only [hrS, ↓reduceIte, sub_zero]
      by_contra hx_ne
      exact hrS ((x.2.2 B).mem_toFinset.mpr ⟨(HahnSeries.mem_support _ r).mpr hx_ne, hle⟩)

/-- **`F_0` is dense in `F̂_0`**. -/
theorem F0_dense_in_Fhat (p : ℕ) [Fact p.Prime] :
    ∀ (x : FhatField p) (γ : ℝ≥0), 0 < γ →
      ∃ a ∈ F0InFhat p, valFhat p (x - a) < γ := by
  intro x γ hγ
  obtain ⟨a, ha⟩ := Kalg_dense_in_Fhat p x γ hγ
  exact ⟨kalgToFhat p a, ⟨kalgToF0 p a, rfl⟩, ha⟩

/-- **`F_0` is relatively algebraically closed in `F̂_0`** (Lemma 2.1, via Krasner `(H2)` +
perfection!). -/
theorem F0_isRelAlgClosed_in_Fhat (p : ℕ) [Fact p.Prime] :
    IsRelAlgClosed (F0InFhat p) := by
  -- First transfer Henselianity and perfection along the ring equivalence `F0Field p ≃+* F0InFhat p`.
  let e : F0Field p ≃+* F0InFhat p := RingEquiv.ofBijective (f0ToFhat p).rangeRestrictField
    ⟨fun a b h => (f0ToFhat p).injective (congrArg Subtype.val h),
      fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have hval_e : ∀ x : F0Field p, restrictVal (valFhat p) (F0InFhat p) (e x) = valF0 p x := fun _ => rfl
  let eVR : ValRing (valF0 p) ≃+* ValRing (restrictVal (valFhat p) (F0InFhat p)) :=
    { toFun := fun z => ⟨e z.1, z.2⟩
      invFun := fun z => ⟨e.symm z.1, by
        have h1 := hval_e (e.symm z.1)
        rw [RingEquiv.apply_symm_apply] at h1
        change valF0 p (e.symm z.1) ≤ 1
        rw [← h1]; exact z.2⟩
      left_inv := fun z => Subtype.ext (e.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (e.apply_symm_apply z.1)
      map_mul' := fun a b => Subtype.ext (e.map_mul a.1 b.1)
      map_add' := fun a b => Subtype.ext (e.map_add a.1 b.1) }
  have : HenselianLocalRing (ValRing (restrictVal (valFhat p) (F0InFhat p))) := by
    refine { is_henselian := fun f hf a₀ hfa₀ hderiv => ?_ }
    have hev_map : ∀ (P : Polynomial (ValRing (restrictVal (valFhat p) (F0InFhat p))))
        (x : ValRing (restrictVal (valFhat p) (F0InFhat p))),
        (P.map eVR.symm.toRingHom).eval (eVR.symm x) = eVR.symm (P.eval x) := by
      intro P x
      rw [Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ P (RingHom.id _) eVR.symm.toRingHom x).symm
    have hfa₀' : (f.map eVR.symm.toRingHom).eval (eVR.symm a₀) ∈ MaxIdeal (valF0 p) := by
      rw [hev_map, mem_maxIdeal_iff]
      have h1 : restrictVal (valFhat p) (F0InFhat p) ((f.eval a₀ : ValRing (restrictVal (valFhat p) (F0InFhat p))) : F0InFhat p) < 1 :=
        (mem_maxIdeal_iff (restrictVal (valFhat p) (F0InFhat p)) _).mp hfa₀
      have h2 := hval_e (e.symm ((f.eval a₀ : ValRing (restrictVal (valFhat p) (F0InFhat p))) : F0InFhat p))
      rw [RingEquiv.apply_symm_apply] at h2
      change valF0 p (e.symm ((f.eval a₀ : ValRing (restrictVal (valFhat p) (F0InFhat p))) : F0InFhat p)) < 1
      rwa [← h2]
    have hderiv' : IsUnit ((f.map eVR.symm.toRingHom).derivative.eval (eVR.symm a₀)) := by
      rw [Polynomial.derivative_map, hev_map]
      exact hderiv.map eVR.symm.toRingHom
    obtain ⟨r, hr_root, hr_sub⟩ :=
      HenselianLocalRing.is_henselian (f.map eVR.symm.toRingHom) (hf.map _) (eVR.symm a₀) hfa₀' hderiv'
    refine ⟨eVR r, ?_, ?_⟩
    · rw [Polynomial.IsRoot]
      apply eVR.symm.injective
      rw [map_zero, ← hev_map f (eVR r), RingEquiv.symm_apply_apply]
      exact hr_root
    · rw [mem_maxIdeal_iff]
      have h1 : valF0 p ((r - eVR.symm a₀ : ValRing (valF0 p)) : F0Field p) < 1 :=
        (mem_maxIdeal_iff (valF0 p) _).mp hr_sub
      have h2 := hval_e ((r - eVR.symm a₀ : ValRing (valF0 p)) : F0Field p)
      rw [← h2] at h1
      simpa [eVR] using h1
  have _ : CharP (F0InFhat p) p := charP_subfield (p := p) (F0InFhat p)
  have _ : PerfectField (F0InFhat p) := PerfectField.of_ringEquiv e
  intro α hα
  -- Any algebraic element over a perfect field is ALREADY separable!
  have hsep : IsSeparable (F0InFhat p) α :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hα.isIntegral)
  exact krasner_mem_of_dense_henselian (valFhat p) (F0InFhat p) (F0_dense_in_Fhat p) hsep

/-- **`F_0` and `K_alg` have residue field `𝔽_p`**. -/
theorem resField_Fp_F0 (p : ℕ) [Fact p.Prime] :
    ∀ r : ResField (valF0 p), r ^ p = r := by
  intro r
  obtain ⟨x, rfl⟩ := resMap_surjective (valF0 p) r
  let ιVR : ValRing (valF0 p) →+* ValRing (valFhat p) :=
    { toFun := fun z => ⟨f0ToFhat p z.1, z.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1) }
  have : IsLocalHom ιVR := ⟨fun a ha => by
    rw [isUnit_valRing_iff] at ha ⊢; exact ha⟩
  let φ : ResField (valF0 p) →+* ResField (valFhat p) := IsLocalRing.ResidueField.map ιVR
  have h1 : φ (resMap (valF0 p) x) ^ p = φ (resMap (valF0 p) x) := resField_Fp_Fhat p _
  rw [← map_pow] at h1
  exact φ.injective h1

theorem resField_Fp_Kalg (p : ℕ) [Fact p.Prime] :
    ∀ r : ResField (valKalg p), r ^ p = r :=
  relAlgClosure_resField_eq_Fp (p := p) (valF0 p) (resField_Fp_F0 p) (ratFuncSubfield p)

/-- **`(G2)` holds in `F̂_0`, `F_0`, and `K_alg`**. -/
theorem valFhat_order_ZInvP (x : FhatField p) (hx : x ≠ 0) :
    ∃ (m : ℤ) (a : ℕ), valFhat p x ^ (p ^ a) = valFhat p (tFhat p) ^ m := by
  have hx1 : x.1 ≠ 0 := fun h0 => hx (Subtype.ext h0)
  have hord_mem : x.1.order ∈ x.1.support :=
    (HahnSeries.mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hx1)
  obtain ⟨m, a, hma⟩ := x.2.1 x.1.order hord_mem
  refine ⟨m, a, ?_⟩
  apply NNReal.coe_injective
  push_cast
  change (hahnVal p x.1 : ℝ) ^ (p ^ a) = (hahnVal p (tHahn p) : ℝ) ^ m
  rw [hahnVal_apply_ne_zero p hx1, tHahn, hahnVal_single p one_ne_zero]
  rw [← Real.exp_nat_mul, real_exp_zpow]
  congr 1
  have hp_ne : (p : ℝ) ^ a ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hmaR : (x.1.order : ℝ) = (m : ℝ) / (p : ℝ) ^ a := by exact_mod_cast hma
  rw [hmaR]
  push_cast
  field_simp [hp_ne]

theorem Fhat_G2 (ℓ : ℕ) (hℓp : ℓ.Prime) (hℓne : ℓ ≠ p) :
    (∀ x : FhatField p, x ≠ 0 →
      ∃ i < ℓ, ∃ y : FhatField p, y ≠ 0 ∧ valFhat p (x / (tFhat p ^ i * y ^ ℓ)) = 1) ∧
    (∀ y : FhatField p, y ≠ 0 → valFhat p (tFhat p / y ^ ℓ) ≠ 1) := by
  have ht_ne : tFhat p ≠ 0 := by
    intro h0
    have := congrArg (fun z : FhatField p => z.1.coeff 1) h0
    simp [tFhat, tHahn] at this
  have hpow : ∀ (m : ℤ) (a : ℕ),
      ∃ s : FhatField p, s ≠ 0 ∧ valFhat p s ^ (p ^ a) = valFhat p (tFhat p) ^ m := by
    intro m a
    let s : FhatField p :=
      ⟨HahnSeries.single ((m : ℚ) / (p : ℚ) ^ a) (1 : ZMod p),
        Section5.isPerfSeries_single ⟨m, a, rfl⟩ 1⟩
    have hs_ne : s ≠ 0 := by
      intro h0
      have := congrArg (fun z : FhatField p => z.1.coeff ((m : ℚ) / (p : ℚ) ^ a)) h0
      simp [s] at this
    refine ⟨s, hs_ne, ?_⟩
    apply NNReal.coe_injective
    push_cast
    change (hahnVal p s.1 : ℝ) ^ (p ^ a) = (hahnVal p (tHahn p) : ℝ) ^ m
    rw [show s.1 = HahnSeries.single ((m : ℚ) / (p : ℚ) ^ a) (1 : ZMod p) from rfl,
      hahnVal_single p one_ne_zero, tHahn, hahnVal_single p one_ne_zero,
      ← Real.exp_nat_mul, real_exp_zpow]
    congr 1
    have hp_ne : (p : ℝ) ^ a ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    push_cast
    field_simp [hp_ne]
  exact ⟨g2_coset_ZInvP p (valFhat p) (tFhat p) ht_ne hpow (valFhat_order_ZInvP p) ℓ hℓp hℓne,
    g2_nonpow_ZInvP p (valFhat p) (tFhat p) (hahnVal_tHahn_pos p) (hahnVal_tHahn_lt_one p)
      (valFhat_order_ZInvP p) ℓ hℓp hℓne⟩

theorem F0_G2 (ℓ : ℕ) (hℓp : ℓ.Prime) (hℓne : ℓ ≠ p) :
    (∀ x : F0Field p, x ≠ 0 →
      ∃ i < ℓ, ∃ y : F0Field p, y ≠ 0 ∧ valF0 p (x / (tF0 p ^ i * y ^ ℓ)) = 1) ∧
    (∀ y : F0Field p, y ≠ 0 → valF0 p (tF0 p / y ^ ℓ) ≠ 1) := by
  have ht_ne : tF0 p ≠ 0 := by
    intro h0
    have := congrArg (fun z : F0Field p => z.1.coeff 1) h0
    simp [tF0, tHahn] at this
  have hord : ∀ x : F0Field p, x ≠ 0 →
      ∃ (m : ℤ) (a : ℕ), valF0 p x ^ (p ^ a) = valF0 p (tF0 p) ^ m := fun x hx =>
    valFhat_order_ZInvP p (f0ToFhat p x) (by simpa using hx)
  have hpow : ∀ (m : ℤ) (a : ℕ),
      ∃ s : F0Field p, s ≠ 0 ∧ valF0 p s ^ (p ^ a) = valF0 p (tF0 p) ^ m := by
    intro m a
    let s : F0Field p :=
      ⟨HahnSeries.single ((m : ℚ) / (p : ℚ) ^ a) (1 : ZMod p), single_zinvp_mem_F0 p m a⟩
    have hs_ne : s ≠ 0 := by
      intro h0
      have := congrArg (fun z : F0Field p => z.1.coeff ((m : ℚ) / (p : ℚ) ^ a)) h0
      simp [s] at this
    refine ⟨s, hs_ne, ?_⟩
    apply NNReal.coe_injective
    push_cast
    change (hahnVal p s.1 : ℝ) ^ (p ^ a) = (hahnVal p (tHahn p) : ℝ) ^ m
    rw [show s.1 = HahnSeries.single ((m : ℚ) / (p : ℚ) ^ a) (1 : ZMod p) from rfl,
      hahnVal_single p one_ne_zero, tHahn, hahnVal_single p one_ne_zero,
      ← Real.exp_nat_mul, real_exp_zpow]
    congr 1
    have hp_ne : (p : ℝ) ^ a ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    push_cast
    field_simp [hp_ne]
  exact ⟨g2_coset_ZInvP p (valF0 p) (tF0 p) ht_ne hpow hord ℓ hℓp hℓne,
    g2_nonpow_ZInvP p (valF0 p) (tF0 p) (hahnVal_tHahn_pos p) (hahnVal_tHahn_lt_one p)
      hord ℓ hℓp hℓne⟩

theorem Kalg_G2 (ℓ : ℕ) (hℓp : ℓ.Prime) (hℓne : ℓ ≠ p) :
    (∀ x : KalgField p, x ≠ 0 →
      ∃ i < ℓ, ∃ y : KalgField p, y ≠ 0 ∧ valKalg p (x / (tKalg p ^ i * y ^ ℓ)) = 1) ∧
    (∀ y : KalgField p, y ≠ 0 → valKalg p (tKalg p / y ^ ℓ) ≠ 1) := by
  have ht_ne : tKalg p ≠ 0 := by
    intro h0
    have := congrArg (fun z : KalgField p => z.1.1.coeff 1) h0
    simp [tKalg, tF0, tHahn] at this
  have hord : ∀ x : KalgField p, x ≠ 0 →
      ∃ (m : ℤ) (a : ℕ), valKalg p x ^ (p ^ a) = valKalg p (tKalg p) ^ m := fun x hx =>
    valFhat_order_ZInvP p (kalgToFhat p x) (by simpa using hx)
  have hpow : ∀ (m : ℤ) (a : ℕ),
      ∃ s : KalgField p, s ≠ 0 ∧ valKalg p s ^ (p ^ a) = valKalg p (tKalg p) ^ m := by
    intro m a
    let s : KalgField p :=
      ⟨⟨HahnSeries.single ((m : ℚ) / (p : ℚ) ^ a) (1 : ZMod p), single_zinvp_mem_F0 p m a⟩,
        single_zinvp_mem_Kalg p m a⟩
    have hs_ne : s ≠ 0 := by
      intro h0
      have := congrArg (fun z : KalgField p => z.1.1.coeff ((m : ℚ) / (p : ℚ) ^ a)) h0
      simp [s] at this
    refine ⟨s, hs_ne, ?_⟩
    apply NNReal.coe_injective
    push_cast
    change (hahnVal p s.1.1 : ℝ) ^ (p ^ a) = (hahnVal p (tHahn p) : ℝ) ^ m
    rw [show s.1.1 = HahnSeries.single ((m : ℚ) / (p : ℚ) ^ a) (1 : ZMod p) from rfl,
      hahnVal_single p one_ne_zero, tHahn, hahnVal_single p one_ne_zero,
      ← Real.exp_nat_mul, real_exp_zpow]
    congr 1
    have hp_ne : (p : ℝ) ^ a ≠ 0 := pow_ne_zero a (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    push_cast
    field_simp [hp_ne]
  exact ⟨g2_coset_ZInvP p (valKalg p) (tKalg p) ht_ne hpow hord ℓ hℓp hℓne,
    g2_nonpow_ZInvP p (valKalg p) (tKalg p) (hahnVal_tHahn_pos p) (hahnVal_tHahn_lt_one p)
      hord ℓ hℓp hℓne⟩

/-! ### Part 2B: Separability of Algebraic Elements in `𝔽_p((t))` & Roots of Separable `Q ∈ 𝔽_p[t][X]` -/

/-- Coefficient formula for `p`-th powers in `LaurentSeries (ZMod p)`:
`(f ^ p).coeff n` vanishes unless `(p : ℤ) ∣ n`, in which case it equals `f.coeff (n / p)`. -/
theorem laurentSeries_coeff_pow_prime (f : LaurentSeries (ZMod p)) (n : ℤ) :
    (f ^ p).coeff n = if (p : ℤ) ∣ n then f.coeff (n / (p : ℤ)) else 0 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
  have h1 : (embKm p 0 (f ^ p)).coeff (n : ℚ) = (f ^ p).coeff n := by
    have := embKm_coeff_scale p 0 (f ^ p) n
    simpa using this
  rw [← h1, map_pow, Section5.hahn_coeff_pow_prime (p := p), ZMod.pow_card]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hdivZ : ((p : ℤ) * k) / (p : ℤ) = k :=
      Int.mul_ediv_cancel_left k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hdivQ : (((p : ℤ) * k : ℤ) : ℚ) / (p : ℚ) = (k : ℚ) := by
      push_cast; exact mul_div_cancel_left₀ (k : ℚ) hp_ne
    rw [hdivZ, hdivQ]
    simpa using embKm_coeff_scale p 0 f k
  · apply HahnSeries.embDomain_of_notMem_range
    intro ⟨k, hk⟩
    apply hdvd
    refine ⟨k, ?_⟩
    have hk' : (k : ℚ) = (n : ℚ) / (p : ℚ) := by simpa [scaleZToQ] using hk
    have hmul : (p : ℚ) * (k : ℚ) = (n : ℚ) := by
      rw [hk', mul_div_cancel₀ _ hp_ne]
    exact_mod_cast hmul.symm

/-- **Every root in `F̂_0` of a separable polynomial `Q ∈ 𝔽_p[t][X]` already lies in `K_0 = 𝔽_p((t))`
(and hence in `K_alg`)!** (Proves `(G3)` truth in `K_alg`, `F_0`, `F̂_0` completely unconditionally!) -/
theorem root_in_K0_of_separable_Fhat
    (Q : Polynomial (Polynomial (ZMod p)))
    (hQ_sep : (Q.map (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))).Separable)
    {α : FhatField p}
    (hα : (Q.map ((f0ToFhat p).comp ((ratFuncToF0 p).comp
      (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))))).eval α = 0) :
    ∃ β : LaurentSeries (ZMod p),
      embKm p 0 β = α.1 ∧
      (Q.map (algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)))).eval β = 0 := by
  classical
  -- Step 1: `α` is algebraic over `𝔽_p(t) ⊆ F_0`, hence `α ∈ F_0` by `F0_isRelAlgClosed_in_Fhat`!
  let Qrat : Polynomial (RatFunc (ZMod p)) :=
    Q.map (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))
  have hQrat_ne : Qrat ≠ 0 := hQ_sep.ne_zero
  let ιRatF0 : RatFunc (ZMod p) →+* F0InFhat p :=
    ((f0ToFhat p).comp (ratFuncToF0 p)).codRestrict (F0InFhat p).toSubring
      (fun x => ⟨ratFuncToF0 p x, rfl⟩)
  have halg_F0 : IsAlgebraic (F0InFhat p) α := by
    refine ⟨Qrat.map ιRatF0, Polynomial.map_ne_zero hQrat_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    change (Q.map _).eval α = 0 at hα
    rw [← hα, Polynomial.eval_map]
    simp only [Qrat, Polynomial.eval₂_map]
    rfl
  have hα_F0 : α ∈ F0InFhat p := F0_isRelAlgClosed_in_Fhat p α halg_F0
  obtain ⟨α₀, hα₀⟩ := hα_F0
  obtain ⟨m, y, hy⟩ := α₀.2
  -- Step 2: `α` is a root of the separable polynomial `Q` over `K_0` AND `α^{p^m} = ιK0Fhat y ∈ K_0`,
  -- so `gcd(Q, X^{p^m} - y)` has degree 1 over `K_0`, forcing `α ∈ K_0`!
  let ιK0Fhat : LaurentSeries (ZMod p) →+* FhatField p :=
    { toFun := fun z => ⟨embKm p 0 z, F0Subfield_le_FhatSubfield p ⟨0, z, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  have hcomp_eq : (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))).comp
      (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) =
      algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) :=
    RingHom.ext fun x =>
      (IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p))
        (LaurentSeries (ZMod p)) x).symm
  let QK0 : Polynomial (LaurentSeries (ZMod p)) :=
    Q.map (algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)))
  have hQK0_sep : QK0.Separable := by
    have hmap : QK0 = Qrat.map (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))) := by
      simp only [QK0, Qrat, Polynomial.map_map, hcomp_eq]
    rw [hmap]
    exact hQ_sep.map
  have hα_root_QK0 : QK0.eval₂ ιK0Fhat α = 0 := by
    rw [← hα, Polynomial.eval_map]
    simp only [QK0, Polynomial.eval₂_map]
    have hring : ιK0Fhat.comp (algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p))) =
        (f0ToFhat p).comp ((ratFuncToF0 p).comp
          (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))) := by
      rw [← hcomp_eq]
      rfl
    rw [hring]
  have hα_pow : α ^ (p ^ m) = ιK0Fhat y := by
    apply Subtype.ext
    have h1 : α.1 = embKm p m y := by
      have : α.1 = α₀.1 := congrArg (fun z : FhatField p => z.1) hα₀.symm
      rw [this, ← hy]
    change α.1 ^ (p ^ m) = embKm p 0 y
    rw [h1, embKm_pow_char_pow]
  let R : Polynomial (LaurentSeries (ZMod p)) := Polynomial.X ^ (p ^ m) - Polynomial.C y
  let G : Polynomial (LaurentSeries (ZMod p)) := EuclideanDomain.gcd QK0 R
  let GF : Polynomial (FhatField p) := G.map ιK0Fhat
  have hGF_dvd_QF : GF ∣ QK0.map ιK0Fhat :=
    Polynomial.map_dvd ιK0Fhat (EuclideanDomain.gcd_dvd_left QK0 R)
  have hGF_dvd_RF : GF ∣ R.map ιK0Fhat :=
    Polynomial.map_dvd ιK0Fhat (EuclideanDomain.gcd_dvd_right QK0 R)
  have hRF_eq : R.map ιK0Fhat = (Polynomial.X - Polynomial.C α) ^ (p ^ m) := by
    have hpow : ∀ k : ℕ, (Polynomial.X - Polynomial.C α) ^ (p ^ k) =
        Polynomial.X ^ (p ^ k) - Polynomial.C (α ^ (p ^ k)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_mul, ih, sub_pow_char, ← pow_mul, ← map_pow, ← pow_mul, ← pow_succ]
    rw [hpow m, hα_pow]
    simp [R]
  have hlin_dvd_QF : Polynomial.X - Polynomial.C α ∣ QK0.map ιK0Fhat :=
    Polynomial.dvd_iff_isRoot.mpr (by rw [Polynomial.IsRoot, Polynomial.eval_map]; exact hα_root_QK0)
  have hlin_dvd_RF : Polynomial.X - Polynomial.C α ∣ R.map ιK0Fhat := by
    rw [hRF_eq]; exact dvd_pow_self _ (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
  have hlin_dvd_GF : Polynomial.X - Polynomial.C α ∣ GF := by
    have hbez := congrArg (Polynomial.map ιK0Fhat) (EuclideanDomain.gcd_eq_gcd_ab QK0 R)
    simp only [Polynomial.map_add, Polynomial.map_mul] at hbez
    change GF = _ at hbez
    rw [hbez]
    exact dvd_add (dvd_mul_of_dvd_left hlin_dvd_QF _) (dvd_mul_of_dvd_left hlin_dvd_RF _)
  have hlin_prime : Prime (Polynomial.X - Polynomial.C α) := (Polynomial.irreducible_X_sub_C α).prime
  rw [hRF_eq] at hGF_dvd_RF
  obtain ⟨k, _, hassoc⟩ := (dvd_prime_pow hlin_prime (p ^ m)).mp hGF_dvd_RF
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, pow_zero] at hassoc
    have hGF_unit : IsUnit GF := by
      obtain ⟨u, hu⟩ := hassoc.symm
      rw [← hu, one_mul]
      exact u.isUnit
    exact hlin_prime.not_isUnit (isUnit_of_dvd_unit hlin_dvd_GF hGF_unit)
  have hk_le1 : k ≤ 1 := by
    by_contra hk2
    push Not at hk2
    have hsq : (Polynomial.X - Polynomial.C α) ^ 2 ∣ QK0.map ιK0Fhat :=
      ((pow_dvd_pow _ hk2).trans hassoc.symm.dvd).trans hGF_dvd_QF
    obtain ⟨q, hq⟩ := hsq
    have hder : (QK0.map ιK0Fhat).derivative.eval α = 0 := by
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      simp
    have hroot : (QK0.map ιK0Fhat).eval α = 0 := by rw [Polynomial.eval_map]; exact hα_root_QK0
    obtain ⟨u, w, huw⟩ := hQK0_sep.map (f := ιK0Fhat)
    have hev := congrArg (Polynomial.eval α) huw
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hroot, hder,
      mul_zero, add_zero] at hev
    exact zero_ne_one hev
  have hk1 : k = 1 := by omega
  rw [hk1, pow_one] at hassoc
  obtain ⟨u, hu⟩ := hassoc
  have hu' : GF = (Polynomial.X - Polynomial.C α) * (↑(u⁻¹) : Polynomial (FhatField p)) := by
    rw [← hu, mul_assoc, Units.mul_inv, mul_one]
  have hGF_deg : GF.natDegree = 1 := by
    rw [hu', Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) u⁻¹.ne_zero,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit u⁻¹.isUnit, add_zero]
  have hG_deg : G.natDegree = 1 := by
    rwa [Polynomial.natDegree_map_eq_of_injective ιK0Fhat.injective] at hGF_deg
  have hG_ne : G ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hG_deg; exact zero_ne_one hG_deg
  have hGc1_ne : G.coeff 1 ≠ 0 := by
    have := Polynomial.leadingCoeff_ne_zero.mpr hG_ne
    rwa [Polynomial.leadingCoeff, hG_deg] at this
  have hG_eq : G = Polynomial.C (G.coeff 1) * Polynomial.X + Polynomial.C (G.coeff 0) := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
    rcases i with _ | _ | i
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < i + 2)]
  have hG_root : G.eval₂ ιK0Fhat α = 0 := by
    rw [← Polynomial.eval_map]
    change GF.eval α = 0
    rw [hu']; simp
  rw [hG_eq, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at hG_root
  set β : LaurentSeries (ZMod p) := -(G.coeff 0) / G.coeff 1
  have hα_eq : ιK0Fhat β = α := by
    have h1 : ιK0Fhat (G.coeff 1) ≠ 0 := by simpa using hGc1_ne
    simp only [β, map_div₀, map_neg]
    field_simp [h1]
    linear_combination -hG_root
  refine ⟨β, congrArg Subtype.val hα_eq, ?_⟩
  apply ιK0Fhat.injective
  rw [map_zero]
  have h2 : QK0.eval₂ ιK0Fhat (ιK0Fhat β) = 0 := by rw [hα_eq]; exact hα_root_QK0
  have h3 : ιK0Fhat (QK0.eval β) = QK0.eval₂ ιK0Fhat (ιK0Fhat β) :=
    Polynomial.hom_eval₂ QK0 (RingHom.id _) ιK0Fhat β
  exact h3.trans h2

end StandardModels

/-! ## Part 3: First-Order `L1v` Formula Combinators & Definition 6.1 (`def:Tmc`) -/

section Definition61Tmc

open FirstOrder FirstOrder.Language
open scoped FirstOrder

/-! ### Part 3A: Valuation, Artin–Schreier, Finite-Extension & v5 Certificate `L1v` Combinators -/

section L1vCombinators

/-- Valuation inequality `v(a) ≤ v(b)` (multiplicative) as an explicit `L1v.BoundedFormula`:
`a = 0 ∨ (b ≠ 0 ∧ ∃ y, y ∈ 𝒪 ∧ a = b * y)`. -/
def valLeF {α : Type*} {n : ℕ} (a b : L1v.Term (α ⊕ Fin n)) : L1v.BoundedFormula α n :=
  (a =' zeroT) ⊔
    (∼(b =' zeroT) ⊓
      ∃' (valRingF (&(Fin.last n)) ⊓ (a.liftAt 1 n =' mulT (b.liftAt 1 n) (&(Fin.last n)))))

/-- Strict valuation inequality `v(a) < v(b)` (multiplicative; additive `v_add(a) > v_add(b)`):
`b ≠ 0 ∧ ∃ y, y ∈ 𝔪 ∧ a = b * y`. -/
def valLtF {α : Type*} {n : ℕ} (a b : L1v.Term (α ⊕ Fin n)) : L1v.BoundedFormula α n :=
  ∼(b =' zeroT) ⊓
    ∃' (maxIdealF (&(Fin.last n)) ⊓ (a.liftAt 1 n =' mulT (b.liftAt 1 n) (&(Fin.last n))))

/-- Valuation equality `v(a) = v(b)` as an explicit `L1v.BoundedFormula`. -/
def valEqF {α : Type*} {n : ℕ} (a b : L1v.Term (α ⊕ Fin n)) : L1v.BoundedFormula α n :=
  valLeF a b ⊓ valLeF b a

/-- Artin–Schreier term `℘(a) = a^p - a` in `L1v`. -/
def wpT (p : ℕ) {α : Type*} (a : L1v.Term α) : L1v.Term α :=
  subT (powT a p) a

/-- First-order `L1v`-formula expressing `a ∈ ℘(K)` (`∃ y, y^p - y = a`). -/
def inWPF (p : ℕ) {α : Type*} {n : ℕ} (a : L1v.Term (α ⊕ Fin n)) : L1v.BoundedFormula α n :=
  ∃' (wpT p (&(Fin.last n)) =' a.liftAt 1 n)

/-- First-order `L1v`-formula expressing `a ∉ ℘(K)`. -/
def notInWPF (p : ℕ) {α : Type*} {n : ℕ} (a : L1v.Term (α ⊕ Fin n)) : L1v.BoundedFormula α n :=
  ∼(inWPF p a)

/-- Finite disjunction over strictly ordered pairs `(i, j)` with `i < j : Fin k`. -/
def disjPairsF {L : FirstOrder.Language} {α : Type*} {n : ℕ} :
    ∀ {k : ℕ}, (Fin k → Fin k → L.BoundedFormula α n) → L.BoundedFormula α n
  | 0, _ => ⊥
  | k + 1, P =>
      disjPairsF (fun i j => P i.castSucc j.castSucc) ⊔
        disjF (fun i : Fin k => P i.castSucc (Fin.last k))

theorem realize_disjPairsF {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {α : Type*} {n k : ℕ} (P : Fin k → Fin k → L.BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) :
    (disjPairsF P).Realize v xs ↔ ∃ i j : Fin k, i < j ∧ (P i j).Realize v xs := by
  induction k with
  | zero =>
    simp only [disjPairsF, BoundedFormula.realize_bot, false_iff, not_exists]
    intro i; exact Fin.elim0 i
  | succ k ih =>
    simp only [disjPairsF, BoundedFormula.realize_sup, ih, realize_disjF]
    constructor
    · rintro (⟨i, j, hij, hP⟩ | ⟨i, hP⟩)
      · exact ⟨i.castSucc, j.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hij, hP⟩
      · exact ⟨i.castSucc, Fin.last k, Fin.castSucc_lt_last i, hP⟩
    · rintro ⟨i, j, hij, hP⟩
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
        · exact Or.inl ⟨i', j', Fin.castSucc_lt_castSucc_iff.mp hij, hP⟩
        · exact absurd hij (not_lt.mpr (Fin.le_last _))
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
        · exact Or.inr ⟨i', hP⟩
        · exact absurd hij (lt_irrefl _)

/-- Iterated existential quantifier `∃ y_0 ... y_{d-1}, φ` on `L.BoundedFormula α (n + d)`. -/
def exsF {L : FirstOrder.Language} {α : Type*} :
    ∀ {n : ℕ} (d : ℕ), L.BoundedFormula α (n + d) → L.BoundedFormula α n
  | _, 0, φ => φ
  | _, d + 1, φ => exsF d (∃' φ)

theorem realize_exsF {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {α : Type*} {n d : ℕ} (φ : L.BoundedFormula α (n + d)) (v : α → M) (xs : Fin n → M) :
    (exsF d φ).Realize v xs ↔ ∃ ys : Fin d → M, φ.Realize v (Fin.append xs ys) := by
  induction d with
  | zero =>
    simp only [exsF]
    have happ : ∀ ys : Fin 0 → M, Fin.append xs ys = xs := fun ys => by
      ext i
      exact Fin.append_left xs ys i
    exact ⟨fun h => ⟨Fin.elim0, by rwa [happ]⟩, fun ⟨ys, h⟩ => by rwa [happ] at h⟩
  | succ d ih =>
    simp only [exsF, ih (∃' φ), BoundedFormula.realize_ex]
    have hsnoc : ∀ (ys : Fin d → M) (y : M),
        Fin.snoc (Fin.append xs ys) y = Fin.append xs (Fin.snoc ys y) := by
      intro ys y
      ext ⟨idx, hidx⟩
      have hidx' : idx < n + (d + 1) := hidx
      by_cases h1 : idx < n
      · simp [Fin.append, Fin.addCases, Fin.snoc, h1, show idx < n + d by omega]
      · by_cases h2 : idx < n + d
        · have hsub : idx - n < d := by omega
          simp [Fin.append, Fin.addCases, Fin.snoc, h1, h2, hsub]
        · have heq : idx = n + d := by omega
          subst heq
          simp [Fin.append, Fin.addCases, Fin.snoc]
    constructor
    · rintro ⟨ys, y, h⟩
      refine ⟨Fin.snoc ys y, ?_⟩
      rwa [← hsnoc]
    · rintro ⟨ys, h⟩
      refine ⟨fun i => ys i.castSucc, ys (Fin.last d), ?_⟩
      rw [hsnoc]
      have heq : Fin.snoc (fun i : Fin d => ys i.castSucc) (ys (Fin.last d)) = ys :=
        Fin.snoc_init_self ys
      rwa [heq]

/-! #### Semantics of Valuation & Artin–Schreier Combinators in any Model of `T₀` -/

section RealizeCombinators

variable {p : ℕ} {K : Type u} [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
variable {α : Type*} (v_env : α → K)

theorem realize_isUnitF_iff_val_eq_one {n : ℕ} (a : L1v.Term (α ⊕ Fin n)) (xs : Fin n → K) :
    (isUnitF a).Realize v_env xs ↔ valOfModelT0 p K (a.realize (Sum.elim v_env xs)) = 1 := by
  rw [realize_isUnitF]
  simp only [relMap_valRing_iff_val_le_one (p := p)]
  set x : K := a.realize (Sum.elim v_env xs)
  constructor
  · rintro ⟨hx, y, hy, hxy⟩
    have hv1 : valOfModelT0 p K x * valOfModelT0 p K y = 1 := by
      rw [← map_mul, hxy, map_one]
    by_contra hne
    have hlt : valOfModelT0 p K x < 1 := lt_of_le_of_ne hx hne
    have hprod_lt : valOfModelT0 p K x * valOfModelT0 p K y < 1 :=
      (mul_le_mul_of_nonneg_left hy zero_le).trans_lt (by rwa [mul_one])
    exact hprod_lt.ne hv1
  · intro hv1
    have hx0 : x ≠ 0 := by intro h0; rw [h0, map_zero] at hv1; exact zero_ne_one hv1
    exact ⟨hv1.le, x⁻¹, by rw [map_inv₀, hv1, inv_one], mul_inv_cancel₀ hx0⟩

theorem realize_maxIdealF_iff_val_lt_one {n : ℕ} (a : L1v.Term (α ⊕ Fin n)) (xs : Fin n → K) :
    (maxIdealF a).Realize v_env xs ↔ valOfModelT0 p K (a.realize (Sum.elim v_env xs)) < 1 := by
  rw [maxIdealF, BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_valRingF,
    relMap_valRing_iff_val_le_one (p := p), realize_isUnitF_iff_val_eq_one (p := p)]
  exact ⟨fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne, fun hlt => ⟨hlt.le, hlt.ne⟩⟩

theorem realize_valLeF {n : ℕ} (a b : L1v.Term (α ⊕ Fin n)) (xs : Fin n → K) :
    (valLeF a b).Realize v_env xs ↔
      valOfModelT0 p K (a.realize (Sum.elim v_env xs)) ≤
        valOfModelT0 p K (b.realize (Sum.elim v_env xs)) := by
  simp only [valLeF, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    realize_valRingF, relMap_valRing_iff_val_le_one (p := p), realize_zeroT, realize_mulT,
    realize_term_liftAt_snoc, realize_bdVar, Fin.snoc_last]
  set av : K := a.realize (Sum.elim v_env xs)
  set bv : K := b.realize (Sum.elim v_env xs)
  set vK := valOfModelT0 p K
  constructor
  · rintro (ha0 | ⟨_, y, hy, heq⟩)
    · rw [ha0, map_zero]; exact zero_le
    · rw [heq, map_mul]
      calc vK bv * vK y ≤ vK bv * 1 := mul_le_mul_of_nonneg_left hy zero_le
        _ = vK bv := mul_one _
  · intro hle
    by_cases ha0 : av = 0
    · exact Or.inl ha0
    · have ha_pos : 0 < vK av := zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr ha0)
      have hb_pos : 0 < vK bv := ha_pos.trans_le hle
      have hb0 : bv ≠ 0 := by intro h0; rw [h0, map_zero] at hb_pos; exact lt_irrefl 0 hb_pos
      refine Or.inr ⟨hb0, av / bv, ?_, (mul_div_cancel₀ av hb0).symm⟩
      rw [map_div₀, div_eq_mul_inv]
      have hmul := mul_le_mul_of_nonneg_right hle (inv_pos.mpr hb_pos).le
      rwa [mul_inv_cancel₀ hb_pos.ne'] at hmul

theorem realize_valLtF {n : ℕ} (a b : L1v.Term (α ⊕ Fin n)) (xs : Fin n → K) :
    (valLtF a b).Realize v_env xs ↔
      valOfModelT0 p K (a.realize (Sum.elim v_env xs)) <
        valOfModelT0 p K (b.realize (Sum.elim v_env xs)) := by
  simp only [valLtF, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    realize_maxIdealF_iff_val_lt_one (p := p), realize_zeroT, realize_mulT,
    realize_term_liftAt_snoc, realize_bdVar, Fin.snoc_last]
  set av : K := a.realize (Sum.elim v_env xs)
  set bv : K := b.realize (Sum.elim v_env xs)
  set vK := valOfModelT0 p K
  constructor
  · rintro ⟨hb0, y, hy, heq⟩
    have hb_pos : 0 < vK bv := zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr hb0)
    rw [heq, map_mul]
    calc vK bv * vK y < vK bv * 1 := mul_lt_mul_of_pos_left hy hb_pos
      _ = vK bv := mul_one _
  · intro hlt
    have hb_pos : 0 < vK bv := lt_of_le_of_lt zero_le hlt
    have hb0 : bv ≠ 0 := by intro h0; rw [h0, map_zero] at hb_pos; exact lt_irrefl 0 hb_pos
    refine ⟨hb0, av / bv, ?_, (mul_div_cancel₀ av hb0).symm⟩
    rw [map_div₀]
    exact g0_div_lt_one hb_pos hlt

theorem realize_valEqF {n : ℕ} (a b : L1v.Term (α ⊕ Fin n)) (xs : Fin n → K) :
    (valEqF a b).Realize v_env xs ↔
      valOfModelT0 p K (a.realize (Sum.elim v_env xs)) =
        valOfModelT0 p K (b.realize (Sum.elim v_env xs)) := by
  simp only [valEqF, BoundedFormula.realize_inf, realize_valLeF (p := p)]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨h.le, h.ge⟩⟩

omit [K ⊨ theoryT0 p] in
theorem realize_wpT (a : L1v.Term α) :
    (wpT p a).realize v_env = Section4.wp p (a.realize v_env) := by
  simp [wpT, Section4.wp]

omit [K ⊨ theoryT0 p] in
theorem realize_inWPF {n : ℕ} (a : L1v.Term (α ⊕ Fin n)) (xs : Fin n → K) :
    (inWPF p a).Realize v_env xs ↔ InWP p (a.realize (Sum.elim v_env xs)) := by
  simp only [inWPF, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, realize_wpT,
    realize_term_liftAt_snoc, realize_bdVar, Fin.snoc_last, InWP]
  rfl

omit [K ⊨ theoryT0 p] in
theorem realize_notInWPF {n : ℕ} (a : L1v.Term (α ⊕ Fin n)) (xs : Fin n → K) :
    (notInWPF p a).Realize v_env xs ↔ ¬ InWP p (a.realize (Sum.elim v_env xs)) := by
  simp only [notInWPF, BoundedFormula.realize_not, realize_inWPF]

end RealizeCombinators

/-! #### Explicit Finite-Extension Arithmetic `K^d` in `L1v` (`paper.tex` lines 729 & 771) -/

section ExtInterpretation

/-- Coordinatewise addition of `d`-tuples representing elements of `K' ≅ K^d`. -/
def extAddT {α : Type*} {d : ℕ} (x y : Fin d → L1v.Term α) : Fin d → L1v.Term α :=
  fun i => addT (x i) (y i)

/-- Coordinatewise subtraction of `d`-tuples representing elements of `K' ≅ K^d`. -/
def extSubT {α : Type*} {d : ℕ} (x y : Fin d → L1v.Term α) : Fin d → L1v.Term α :=
  fun i => subT (x i) (y i)

/-- Scalar multiplication of a `d`-tuple by a `K`-term. -/
def extSmulT {α : Type*} {d : ℕ} (c : L1v.Term α) (x : Fin d → L1v.Term α) : Fin d → L1v.Term α :=
  fun i => mulT c (x i)

/-- Zero vector in `K^d`. -/
def extZeroT {α : Type*} {d : ℕ} : Fin d → L1v.Term α := fun _ => zeroT

/-- Unit element `1 = (1, 0, ..., 0)` in `K^d` (`d ≥ 1`). -/
def extOneT {α : Type*} {d : ℕ} : Fin d → L1v.Term α :=
  fun i => if i.val = 0 then oneT else zeroT

/-- Multiplication by the primitive generator `θ` modulo `θ^d + ∑_{i<d} minp_i θ^i = 0` in `K^d`. -/
def extMulGenT {α : Type*} : ∀ {d : ℕ}, (Fin d → L1v.Term α) → (Fin d → L1v.Term α) → Fin d → L1v.Term α
  | 0, _, _ => Fin.elim0
  | m + 1, minp, x => fun i =>
      let shifted : L1v.Term α :=
        if h : i.val = 0 then zeroT else x ⟨i.val - 1, by omega⟩
      subT shifted (mulT (minp i) (x (Fin.last m)))

/-- Iterated multiplication by `θ^j`. -/
def extMulGenPowT {α : Type*} {d : ℕ} (minp : Fin d → L1v.Term α) :
    ℕ → (Fin d → L1v.Term α) → Fin d → L1v.Term α
  | 0, x => x
  | j + 1, x => extMulGenT minp (extMulGenPowT minp j x)

/-- Full ring multiplication in `K[θ] / (θ^d + ∑_{i<d} minp_i θ^i)` as `L1v`-terms. -/
def extMulT {α : Type*} {d : ℕ} (minp x y : Fin d → L1v.Term α) : Fin d → L1v.Term α :=
  fun i => sumT fun j : Fin d => mulT (y j) (extMulGenPowT minp j.val x i)

/-- Exponentiation `x^k` in `K[θ] / (θ^d + ∑ minp_i θ^i)` as `L1v`-terms. -/
def extPowT {α : Type*} {d : ℕ} (minp x : Fin d → L1v.Term α) : ℕ → Fin d → L1v.Term α
  | 0 => extOneT
  | k + 1 => extMulT minp (extPowT minp x k) x

/-- Equality of two elements of `K' ≅ K^d` as a conjunction of `d` equalities. -/
def extEqF {α : Type*} {n d : ℕ} (x y : Fin d → L1v.Term (α ⊕ Fin n)) : L1v.BoundedFormula α n :=
  conjF fun i : Fin d => x i =' y i

/-- First-order `L1v`-formula expressing `a ∉ ℘(L')` for `L' = K[θ] / (θ^d + ∑ minp_i θ^i) ≅ K^d`. -/
def extNotInWPF (p : ℕ) {α : Type*} {n d : ℕ}
    (minp a : Fin d → L1v.Term (α ⊕ Fin n)) : L1v.BoundedFormula α n :=
  let liftVec (v : Fin d → L1v.Term (α ⊕ Fin n)) : Fin d → L1v.Term (α ⊕ Fin (n + d)) :=
    fun i => (v i).liftAt d n
  let yVec : Fin d → L1v.Term (α ⊕ Fin (n + d)) :=
    fun i => &(Fin.natAdd n i)
  ∼(exsF d (extEqF (extSubT (extPowT (liftVec minp) yVec p) yVec) (liftVec a)))

theorem realize_extMulGenT {K : Type u} [Field K] [L1v.Structure K] [CompatibleL1v K]
    {L' : Type v} [CommRing L'] [Algebra K L'] {α : Type*} (v_env : α → K)
    {d : ℕ} (hd : 1 ≤ d) (minp x : Fin d → L1v.Term α) (θ : L')
    (hθ : θ ^ d + ∑ i : Fin d, algebraMap K L' ((minp i).realize v_env) * θ ^ i.val = 0) :
    ∑ i : Fin d, algebraMap K L' ((extMulGenT minp x i).realize v_env) * θ ^ i.val =
      θ * ∑ i : Fin d, algebraMap K L' ((x i).realize v_env) * θ ^ i.val := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hθd : θ ^ (m + 1) = -(∑ i : Fin (m + 1), algebraMap K L' ((minp i).realize v_env) * θ ^ i.val) :=
    eq_neg_of_add_eq_zero_left hθ
  simp only [extMulGenT, realize_subT, realize_mulT, map_sub, map_mul, sub_mul,
    Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin (m + 1),
      algebraMap K L' ((if h : i.val = 0 then zeroT else x ⟨i.val - 1, by omega⟩).realize v_env) * θ ^ i.val =
      ∑ j : Fin m, algebraMap K L' ((x j.castSucc).realize v_env) * θ ^ (j.val + 1) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceDIte, realize_zeroT, map_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    rfl
  have h2 : ∑ i : Fin (m + 1),
      algebraMap K L' ((minp i).realize v_env) * algebraMap K L' ((x (Fin.last m)).realize v_env) * θ ^ i.val =
      -(algebraMap K L' ((x (Fin.last m)).realize v_env) * θ ^ (m + 1)) := by
    rw [hθd, mul_neg, neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1, h2, sub_neg_eq_add, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
  rw [Fin.val_last]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_castSucc, pow_succ]; ring
  · rw [pow_succ]; ring

theorem realize_extMulT {K : Type u} [Field K] [L1v.Structure K] [CompatibleL1v K]
    {L' : Type v} [CommRing L'] [Algebra K L'] {α : Type*} (v_env : α → K)
    {d : ℕ} (hd : 1 ≤ d) (minp x y : Fin d → L1v.Term α) (θ : L')
    (hθ : θ ^ d + ∑ i : Fin d, algebraMap K L' ((minp i).realize v_env) * θ ^ i.val = 0) :
    ∑ i : Fin d, algebraMap K L' ((extMulT minp x y i).realize v_env) * θ ^ i.val =
      (∑ i : Fin d, algebraMap K L' ((x i).realize v_env) * θ ^ i.val) *
        (∑ j : Fin d, algebraMap K L' ((y j).realize v_env) * θ ^ j.val) := by
  have hgenpow : ∀ k : ℕ,
      ∑ i : Fin d, algebraMap K L' ((extMulGenPowT minp k x i).realize v_env) * θ ^ i.val =
        θ ^ k * ∑ i : Fin d, algebraMap K L' ((x i).realize v_env) * θ ^ i.val := by
    intro k
    induction k with
    | zero => simp [extMulGenPowT]
    | succ k ih =>
      simp only [extMulGenPowT]
      rw [realize_extMulGenT v_env hd minp _ θ hθ, ih, pow_succ', mul_assoc]
  calc ∑ i : Fin d, algebraMap K L' ((extMulT minp x y i).realize v_env) * θ ^ i.val
      = ∑ i : Fin d, ∑ j : Fin d,
          algebraMap K L' ((y j).realize v_env) *
            algebraMap K L' ((extMulGenPowT minp j.val x i).realize v_env) * θ ^ i.val := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [extMulT, realize_sumT, realize_mulT, map_sum, map_mul, Finset.sum_mul]
    _ = ∑ j : Fin d, ∑ i : Fin d,
          algebraMap K L' ((y j).realize v_env) *
            algebraMap K L' ((extMulGenPowT minp j.val x i).realize v_env) * θ ^ i.val :=
        Finset.sum_comm
    _ = ∑ j : Fin d,
          (∑ i : Fin d, algebraMap K L' ((x i).realize v_env) * θ ^ i.val) *
            (algebraMap K L' ((y j).realize v_env) * θ ^ j.val) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        calc ∑ i : Fin d, algebraMap K L' ((y j).realize v_env) *
                algebraMap K L' ((extMulGenPowT minp j.val x i).realize v_env) * θ ^ i.val
            = algebraMap K L' ((y j).realize v_env) *
                ∑ i : Fin d, algebraMap K L' ((extMulGenPowT minp j.val x i).realize v_env) * θ ^ i.val := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
          _ = algebraMap K L' ((y j).realize v_env) *
                (θ ^ j.val * ∑ i : Fin d, algebraMap K L' ((x i).realize v_env) * θ ^ i.val) := by
              rw [hgenpow j.val]
          _ = (∑ i : Fin d, algebraMap K L' ((x i).realize v_env) * θ ^ i.val) *
                (algebraMap K L' ((y j).realize v_env) * θ ^ j.val) := by ring
    _ = (∑ i : Fin d, algebraMap K L' ((x i).realize v_env) * θ ^ i.val) *
          (∑ j : Fin d, algebraMap K L' ((y j).realize v_env) * θ ^ j.val) :=
        (Finset.mul_sum _ _ _).symm

theorem realize_extPowT {K : Type u} [Field K] [L1v.Structure K] [CompatibleL1v K]
    {L' : Type v} [CommRing L'] [Algebra K L'] {α : Type*} (v_env : α → K)
    {d : ℕ} (hd : 1 ≤ d) (minp x : Fin d → L1v.Term α) (θ : L')
    (hθ : θ ^ d + ∑ i : Fin d, algebraMap K L' ((minp i).realize v_env) * θ ^ i.val = 0) :
    ∀ k : ℕ,
      ∑ i : Fin d, algebraMap K L' ((extPowT minp x k i).realize v_env) * θ ^ i.val =
        (∑ i : Fin d, algebraMap K L' ((x i).realize v_env) * θ ^ i.val) ^ k
  | 0 => by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [pow_zero, Fin.sum_univ_succ]
    simp [extPowT, extOneT]
  | k + 1 => by
    simp only [extPowT]
    rw [realize_extMulT v_env hd minp _ x θ hθ, realize_extPowT v_env hd minp x θ hθ k, pow_succ]

end ExtInterpretation

/-! #### Explicit v5 `(G4)` First-Order Formula Building Blocks (`paper.tex` §6.2) -/

section V5G4Formulas

/-- Windowed disc valuation bound `v_D^{(N)}(g) ≤ 1` (`⋀_{k=0}^N g_k ∈ 𝒪`) for `N = p * deg H`
or `2 * p * deg H`. -/
def discWindowValLeOneF {α : Type*} {n : ℕ} (N : ℕ)
    (gCoeffs : Fin (N + 1) → L1v.Term (α ⊕ Fin n)) : L1v.BoundedFormula α n :=
  conjF fun k : Fin (N + 1) => valRingF (gCoeffs k)

/-- Negated disc certificate (`Ψ_disc` hypothesis):
`v_D^{(N)}(g) > 1 ∨ (v_D^{(N)}(g) ≤ 1 ∧ f(w₀) ∉ ℘(K))` (in multiplicative convention). -/
def discCertNegF (p : ℕ) {α : Type*} {n : ℕ} (N : ℕ)
    (gCoeffs : Fin (N + 1) → L1v.Term (α ⊕ Fin n))
    (fw0 : L1v.Term (α ⊕ Fin n)) : L1v.BoundedFormula α n :=
  ∼(discWindowValLeOneF N gCoeffs) ⊔ (discWindowValLeOneF N gCoeffs ⊓ notInWPF p fw0)

/-- **v5 Middle-circle adaptedness condition (`Ψ_circ`, `paper.tex` line 740)**:
Expresses `v(b)^2 = v(τ)` AND `v(α̃₁(P)[τ₀]^2 - β̃₁(P) · τ(P) / b^2) = 1` (division-free via
multiplying by `b^2`: `v(α̃₁ τ₀^2 b^2 - β̃₁ τ) = v(b^2)`). -/
def middleCircleCondF {α : Type*} {n : ℕ}
    (α1 β1 τ0 τ b : L1v.Term (α ⊕ Fin n)) : L1v.BoundedFormula α n :=
  valEqF (powT b 2) τ ⊓
    valEqF (subT (mulT (mulT α1 (powT τ0 2)) (powT b 2)) (mulT β1 τ)) (powT b 2)

/-- **v5 Frobenius `p^E`-power half-annulus coefficient relation (`Ψ_ann`, `paper.tex` line 741 & 771)**:
Expresses `τ(P)^{p^E} · a_n(b_k)(P)^{p^E} = Ã_{k,n}(P)` (`m₀ = 1`, canonical dualizing-sheaf basis
`b_k = ω_k / dx`, valid in all characteristics including `p = 2` without adjoining `√π_q`). -/
def frobCoeffRelF (p E : ℕ) {α : Type*} {n : ℕ}
    (τ a A_tilde : L1v.Term (α ⊕ Fin n)) : L1v.BoundedFormula α n :=
  mulT (powT τ (p ^ E)) (powT a (p ^ E)) =' A_tilde

/-- **v5 Pole-neighbourhood affine-proximity condition (`Ψ_pole`, `paper.tex` line 757)**:
Expresses `v(T₀(w)) < v(g₁) ∧ ⋀_{k=0}^M v(u_k(w)) < v(g₁)` (multiplicative; additive `> γ₁`). -/
def poleProxF {α : Type*} {n : ℕ} (M : ℕ)
    (T0 : L1v.Term (α ⊕ Fin n))
    (u : Fin (M + 1) → L1v.Term (α ⊕ Fin n))
    (g1 : L1v.Term (α ⊕ Fin n)) : L1v.BoundedFormula α n :=
  valLtF T0 g1 ⊓ conjF fun k : Fin (M + 1) => valLtF (u k) g1

section RealizeV5Formulas

variable {p : ℕ} {K : Type u} [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
variable {α : Type*} (v_env : α → K)

theorem realize_discWindowValLeOneF {n N : ℕ}
    (gCoeffs : Fin (N + 1) → L1v.Term (α ⊕ Fin n)) (xs : Fin n → K) :
    (discWindowValLeOneF N gCoeffs).Realize v_env xs ↔
      ∀ k : Fin (N + 1), valOfModelT0 p K ((gCoeffs k).realize (Sum.elim v_env xs)) ≤ 1 := by
  simp only [discWindowValLeOneF, realize_conjF, realize_valRingF,
    relMap_valRing_iff_val_le_one (p := p)]

theorem realize_middleCircleCondF {n : ℕ}
    (α1 β1 τ0 τ b : L1v.Term (α ⊕ Fin n)) (xs : Fin n → K)
    (hb : b.realize (Sum.elim v_env xs) ≠ 0) :
    (middleCircleCondF α1 β1 τ0 τ b).Realize v_env xs ↔
      valOfModelT0 p K (b.realize (Sum.elim v_env xs)) ^ 2 =
        valOfModelT0 p K (τ.realize (Sum.elim v_env xs)) ∧
      valOfModelT0 p K (α1.realize (Sum.elim v_env xs) * (τ0.realize (Sum.elim v_env xs)) ^ 2 -
        β1.realize (Sum.elim v_env xs) * (τ.realize (Sum.elim v_env xs) /
          (b.realize (Sum.elim v_env xs)) ^ 2)) = 1 := by
  simp only [middleCircleCondF, BoundedFormula.realize_inf, realize_valEqF (p := p),
    realize_powT, realize_subT, realize_mulT, map_pow]
  set bV := b.realize (Sum.elim v_env xs)
  set τV := τ.realize (Sum.elim v_env xs)
  set α1V := α1.realize (Sum.elim v_env xs)
  set β1V := β1.realize (Sum.elim v_env xs)
  set τ0V := τ0.realize (Sum.elim v_env xs)
  set vK := valOfModelT0 p K
  have hb2 : bV ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hvb2 : vK (bV ^ 2) ≠ 0 := (Valuation.ne_zero_iff vK).mpr hb2
  have hfac : α1V * τ0V ^ 2 * bV ^ 2 - β1V * τV = (α1V * τ0V ^ 2 - β1V * (τV / bV ^ 2)) * bV ^ 2 := by
    field_simp [hb2]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [hfac, map_mul, map_pow] at h2
    have hvb2' : vK bV ^ 2 ≠ 0 := by rwa [← map_pow]
    exact mul_right_cancel₀ hvb2' (by rwa [one_mul])
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [hfac, map_mul, h2, one_mul, map_pow]

omit [K ⊨ theoryT0 p] in
theorem realize_frobCoeffRelF {E n : ℕ}
    (τ a A_tilde : L1v.Term (α ⊕ Fin n)) (xs : Fin n → K) :
    (frobCoeffRelF p E τ a A_tilde).Realize v_env xs ↔
      (τ.realize (Sum.elim v_env xs)) ^ (p ^ E) * (a.realize (Sum.elim v_env xs)) ^ (p ^ E) =
        A_tilde.realize (Sum.elim v_env xs) := by
  simp only [frobCoeffRelF, BoundedFormula.realize_bdEqual, realize_mulT, realize_powT]

theorem realize_poleProxF {n M : ℕ}
    (T0 : L1v.Term (α ⊕ Fin n)) (u : Fin (M + 1) → L1v.Term (α ⊕ Fin n))
    (g1 : L1v.Term (α ⊕ Fin n)) (xs : Fin n → K) :
    (poleProxF M T0 u g1).Realize v_env xs ↔
      valOfModelT0 p K (T0.realize (Sum.elim v_env xs)) <
        valOfModelT0 p K (g1.realize (Sum.elim v_env xs)) ∧
      ∀ k : Fin (M + 1),
        valOfModelT0 p K ((u k).realize (Sum.elim v_env xs)) <
          valOfModelT0 p K (g1.realize (Sum.elim v_env xs)) := by
  simp only [poleProxF, BoundedFormula.realize_inf, realize_conjF, realize_valLtF (p := p)]

end RealizeV5Formulas

end V5G4Formulas

end L1vCombinators

/-! ### Part 3B: Axiom Group `(G3)` (`paper.tex` Definition 6.1 (G3)) -/

section AxiomGroupG3

/-- `L1v`-term representing a polynomial `f ∈ 𝔽_p[t]` evaluated at the distinguished constant `t`. -/
def polyFpT (p : ℕ) {α : Type*} (f : Polynomial (ZMod p)) : L1v.Term α :=
  sumT fun i : Fin (f.natDegree + 1) => mulT (natT (f.coeff i.val).val) (powT tT i.val)

/-- `L1v`-term representing a bivariate polynomial `Q ∈ 𝔽_p[t][X]` evaluated at `(t, y)`. -/
def bivarPolyFpT (p : ℕ) {α : Type*} (Q : Polynomial (Polynomial (ZMod p))) (y : L1v.Term α) :
    L1v.Term α :=
  sumT fun i : Fin (Q.natDegree + 1) => mulT (polyFpT p (Q.coeff i.val)) (powT y i.val)

/-- Ring homomorphism `𝔽_p[t] →+* K` sending `t ↦ tConstVal K` in any char-`p` `L1v`-field `K`. -/
def polyFpToModel (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p] [L1v.Structure K] :
    Polynomial (ZMod p) →+* K :=
  Polynomial.eval₂RingHom (ZMod.castHom (dvd_refl p) K) (tConstVal K)

theorem realize_polyFpT {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [CharP K p]
    [L1v.Structure K] [CompatibleL1v K] {α : Type*} (v_env : α → K) (f : Polynomial (ZMod p)) :
    (polyFpT p f).realize v_env = polyFpToModel p K f := by
  simp only [polyFpT, realize_sumT, realize_mulT, realize_natT, realize_powT, realize_tT,
    polyFpToModel, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((f.coeff i).val : K) * tConstVal K ^ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have h1 : (f.coeff i : ZMod p) = ((f.coeff i).val : ZMod p) := (ZMod.natCast_zmod_val _).symm
  conv_rhs => rw [h1, map_natCast]

theorem realize_bivarPolyFpT {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [CharP K p]
    [L1v.Structure K] [CompatibleL1v K] {α : Type*} (v_env : α → K)
    (Q : Polynomial (Polynomial (ZMod p))) (y : L1v.Term α) :
    (bivarPolyFpT p Q y).realize v_env =
      (Q.map (polyFpToModel p K)).eval (y.realize v_env) := by
  simp only [bivarPolyFpT, realize_sumT, realize_mulT, realize_polyFpT, realize_powT,
    Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact Fin.sum_univ_eq_sum_range
    (fun i => polyFpToModel p K (Q.coeff i) * y.realize v_env ^ i) (Q.natDegree + 1)

/-- The exact number `r_Q` of distinct roots of `Q ∈ 𝔽_p[t][X]` in `K_0 = 𝔽_p((t))`
(`paper.tex` Definition 6.1 (G3)). -/
def numRootsInLaurent (p : ℕ) [Fact p.Prime] (Q : Polynomial (Polynomial (ZMod p))) : ℕ :=
  open Classical in
  (Q.map (algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)))).roots.toFinset.card

/-- **Explicit `(G3)` sentence**: "`Q ∈ 𝔽_p[t][X]` has at most `r` distinct roots", written in `L1v` as
`∀ x_0 ... x_r, (⋀_{i=0}^r Q(t, x_i) = 0) → ⋁_{0 ≤ i < j ≤ r} x_i = x_j`. -/
def g3Sentence (p : ℕ) (Q : Polynomial (Polynomial (ZMod p))) (r : ℕ) : L1v.Sentence :=
  ((conjF fun i : Fin (r + 1) => bivarPolyFpT p Q (&i) =' zeroT) ⟹
    disjPairsF fun (i j : Fin (r + 1)) =>
      (&i : L1v.Term (Empty ⊕ Fin (r + 1))) =' &j).alls

/-- Exact realization of `g3Sentence p Q r` in any char-`p` compatible `L1v`-field `K`. -/
theorem realize_g3Sentence {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [CharP K p]
    [L1v.Structure K] [CompatibleL1v K] (Q : Polynomial (Polynomial (ZMod p))) (r : ℕ) :
    K ⊨ g3Sentence p Q r ↔
      ∀ f : Fin (r + 1) → K,
        (∀ i : Fin (r + 1), (Q.map (polyFpToModel p K)).eval (f i) = 0) →
        ∃ i j : Fin (r + 1), i < j ∧ f i = f j := by
  simp only [g3Sentence, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_imp, realize_conjF, realize_disjPairsF,
    BoundedFormula.realize_bdEqual, realize_bivarPolyFpT, realize_zeroT, realize_bdVar]

/-- When `Q` does not vanish identically over `K`, `K ⊨ g3Sentence p Q r` iff the number of distinct
roots of `Q` in `K` is `≤ r`. -/
theorem realize_g3Sentence_iff_card_le {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [CharP K p]
    [L1v.Structure K] [CompatibleL1v K] [DecidableEq K]
    (Q : Polynomial (Polynomial (ZMod p))) (r : ℕ)
    (hQne : Q.map (polyFpToModel p K) ≠ 0) :
    K ⊨ g3Sentence p Q r ↔ (Q.map (polyFpToModel p K)).roots.toFinset.card ≤ r := by
  rw [realize_g3Sentence]
  set QK := Q.map (polyFpToModel p K)
  set S : Finset K := QK.roots.toFinset
  have hmem : ∀ x : K, x ∈ S ↔ QK.eval x = 0 := fun x => by
    simp only [S, Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hcard : r + 1 ≤ S.card := hlt
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (r + 1)) (β := S) (by simpa using hcard)
    obtain ⟨i, j, hij, heq⟩ := h (fun k => (e k).1) (fun k => (hmem _).mp (e k).2)
    have hsub : e i = e j := Subtype.ext heq
    exact hij.ne (e.injective hsub)
  · intro hcard f hf
    let g : Fin (r + 1) → S := fun i => ⟨f i, (hmem _).mpr (hf i)⟩
    have hlt : Fintype.card S < Fintype.card (Fin (r + 1)) := by
      simp only [Fintype.card_coe, Fintype.card_fin]
      omega
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨i, j, hij, congrArg Subtype.val heq⟩
    · exact ⟨j, i, hji, (congrArg Subtype.val heq).symm⟩

/-- **Axiom Group `(G3)` (`paper.tex` Def 6.1)**: For every `Q ∈ 𝔽_p[t][X]` separable over `𝔽_p(t)`,
the sentence "`Q` has at most `r_Q` roots". -/
def theoryG3 (p : ℕ) [Fact p.Prime] : L1v.Theory :=
  { σ | ∃ Q : Polynomial (Polynomial (ZMod p)),
      (Q.map (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))).Separable ∧
      σ = g3Sentence p Q (numRootsInLaurent p Q) }

end AxiomGroupG3

/-! ### Part 3C: Moving-Chart Atlas, Configurations, Axiom Group `(G4)` & Theory `T_mc` -/

section AxiomGroupG4AndTmc

/-- Moduli & pole-order index `(g, n, d₀)` with `2g - 2 + n > 0` and `d₀ ≥ 1`
(`paper.tex` §6.1, line 719). -/
structure AtlasParam where
  g : ℕ
  n : ℕ
  d₀ : ℕ
  hstab : 2 * g + n > 2
  hd0 : 1 ≤ d₀
  deriving DecidableEq

/-- Moving smooth unmarked affine étale chart `(𝒱, 𝒲, D_x, x)` (`paper.tex` §6.1 (a)). -/
structure SmoothChartData (k₁ : Type) [CommRing k₁] where
  V : AffineChart k₁
  W : AffineChart k₁
  degDx : ℕ
  xReg : MvPolynomial (Fin W.ambientDim) k₁

/-- Moving marked-section affine étale chart `(𝒱, D_x, x)` (`paper.tex` §6.1 (b)). -/
structure MarkedChartData (k₁ : Type) [CommRing k₁] (n : ℕ) where
  markIdx : Fin n
  V : AffineChart k₁
  degDx : ℕ
  xReg : MvPolynomial (Fin V.ambientDim) k₁

/-- Moving refined nodal chart `(𝒱, 𝒲, X₁, X₂, τ, D_x, x^{(1)}, x^{(2)}, (ω_k), E, (Ã_{k,n}))`
(`paper.tex` §6.1 (c), v5 with canonical dualizing-sheaf basis `b_k = ω_k / dx^{(r)}`, uniform
denominator exponent `m₀ = 1`, window `N = 2 p deg H`, and regular scaled coefficient powers
`Ã_{k,n} = a_n(τ b_k)^{p^E} ∈ 𝒪(𝒱)`). -/
structure RefinedNodalChartData (p : ℕ) (k₁ : Type) [CommRing k₁] where
  V : AffineChart k₁
  W : AffineChart k₁
  tau : MvPolynomial (Fin V.ambientDim) k₁
  degDx : ℕ
  degH : ℕ
  dimH : ℕ
  branchSlopeAlpha1 : Fin 2 → MvPolynomial (Fin V.ambientDim) k₁
  branchSlopeBeta1 : Fin 2 → MvPolynomial (Fin V.ambientDim) k₁
  frobExpE : ℕ
  scaledCoeffs : Fin dimH → Fin (2 * (2 * p * degH) + 1) → MvPolynomial (Fin V.ambientDim) k₁

/-- Finite moving-chart atlas for `(g, n, d₀)` over a finite field `k₁` with `|k₁| ≥ 3` and
log-tricanonical embedding `ℙ^M` (`M = 5g - 6 + 3n`, `paper.tex` §6.1 & §6.2). -/
structure MovingChartAtlas (p : ℕ) (par : AtlasParam) where
  /-- Extension degree `[k₁ : 𝔽_p]` (represented via `k₁ = 𝔽_p[X]/(f_k1)` with `|k₁| = p^{extDeg} ≥ 3`). -/
  k1Deg : ℕ
  hk1_card : 3 ≤ p ^ k1Deg
  /-- Ambient projective dimension `M = 5g - 6 + 3n` for the `PGL_{M+1}` frame. -/
  embedDimM : ℕ
  hM_eq : embedDimM + 6 = 5 * par.g + 3 * par.n
  /-- Number of Zariski opens `{ℳ_α}` trivializing `π_*(ω(∑ s_i)^{⊗ 3})`. -/
  numOpenCover : ℕ
  /-- Finite lists of charts of types (a), (b), and refined (c). -/
  smoothCharts : List (SmoothChartData (ZMod p))
  markedCharts : List (MarkedChartData (ZMod p) par.n)
  nodalCharts : List (RefinedNodalChartData p (ZMod p))

/-- The four axiom sub-kinds of `(G4)` (`paper.tex` Def 6.1): residue disc, circle/middle-circle
disc, annular interval, and marked-point pole neighbourhood. -/
inductive G4AxiomKind : Type
  | disc
  | circ
  | ann
  | pole
  deriving DecidableEq

/-- Explicit degree/size bound tuple `c` indexing the `(G4)` scheme (`paper.tex` line 748). -/
structure ConfigBound where
  degK' : ℕ
  degL' : ℕ
  numFuncs : ℕ
  degCurve : ℕ
  degBadE : ℕ
  degLocalParam : ℕ
  deriving DecidableEq

/-- Full index of a `(G4)` axiom sentence: `(g, n, d₀)`, axiom kind, chart index, and bound `c`. -/
structure G4AxiomIndex where
  par : AtlasParam
  kind : G4AxiomKind
  chartIdx : ℕ
  bound : ConfigBound
  deriving DecidableEq

/-! #### Concrete Semantic Configuration Predicates for `(G4)` (`Ψ_disc`, `Ψ_circ`, `Ψ_ann`, `Ψ_pole`) -/

/-- Configuration data for `Ψ_disc` (smooth residue disc OR circle / middle-circle disc) over a
valued field `(K, vK)` (`paper.tex` Def 6.1 `Ψ_disc` & line 740). -/
structure DiscConfigData (p : ℕ) [Fact p.Prime]
    {K : Type u} [Field K] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (vK : Valuation K Γ₀) where
  K' : Type u
  [fieldK' : Field K']
  [charPK' : CharP K' p]
  [algKK' : Algebra K K']
  [finKK' : FiniteDimensional K K']
  [galKK' : IsGalois K K']
  L' : Type u
  [fieldL' : Field L']
  [charPL' : CharP L' p]
  [algK'L' : Algebra K' L']
  [finK'L' : FiniteDimensional K' L']
  ΓL : Type u
  [groupΓL : LinearOrderedCommGroupWithZero ΓL]
  vL : Valuation L' ΓL
  [henselianL' : HenselianLocalRing (ValRing vL)]
  /-- Extension compatibility: `ValRing vL` dominates `ValRing vK`. -/
  domKL : ∀ x : K, (vK x ≤ 1 ↔ vL (algebraMap K' L' (algebraMap K K' x)) ≤ 1) ∧
    (vK x < 1 ↔ vL (algebraMap K' L' (algebraMap K K' x)) < 1)
  /-- `K`-points of the curve `C(K)` and membership predicate `ι(w) ∈ D`. -/
  Pt : Type u
  inDisc : Pt → Prop
  /-- Bad-point divisor function `e : C(K) → K`. -/
  eVal : Pt → K
  /-- Number of functions `r`, window width `N = 2 p deg H`, and functions `f_j : Pt → L'`. -/
  r : ℕ
  windowN : ℕ
  fVal : Fin r → Pt → L'
  fCenter : Fin r → L'
  /-- Windowed disc valuation `v_D^{(N)}(g(f_j))` in multiplicative convention (`≤ 1` = additive `≥ 0`). -/
  windowValG : Fin r → ΓL
  /-- v5 middle-circle flag: if true, `b, τ, α̃₁, β̃₁, τ₀` satisfy the exact v5 condition
  `v(b)^2 = v(τ)` and `v(α̃₁ τ₀^2 - β̃₁ τ / b^2) = 1`. -/
  isMiddleCircle : Bool
  mcB : L'
  mcTau : L'
  mcAlpha1 : L'
  mcBeta1 : L'
  mcTau0 : L'
  mc_cond : isMiddleCircle = true →
    mcB ≠ 0 ∧ vL mcB ^ 2 = vL mcTau ∧
    vL (mcAlpha1 * mcTau0 ^ 2 - mcBeta1 * (mcTau / mcB ^ 2)) = 1
  /-- `Ψ_disc` hypothesis: for each `j`, either `v_D^{(N)}(g(f_j)) > 1` (additive `< 0`), or
  `v_D^{(N)}(g(f_j)) ≤ 1` (additive `≥ 0`) and `f_j(w₀) ∉ ℘(L')`. -/
  hyp : ∀ j : Fin r, 1 < windowValG j ∨ (windowValG j ≤ 1 ∧ ¬ InWP p (fCenter j))

attribute [instance] DiscConfigData.fieldK' DiscConfigData.charPK' DiscConfigData.algKK'
  DiscConfigData.finKK' DiscConfigData.galKK' DiscConfigData.fieldL' DiscConfigData.charPL'
  DiscConfigData.algK'L' DiscConfigData.finK'L' DiscConfigData.groupΓL DiscConfigData.henselianL'

/-- Conclusion of `Ψ_disc`: existence of `w ∈ C(K)` in `D` with `e(w) ≠ 0` and `∀ j, f_j(w) ∉ ℘(L')`. -/
def DiscConfigData.Conclusion {p : ℕ} [Fact p.Prime]
    {K : Type u} [Field K] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    {vK : Valuation K Γ₀} (cfg : DiscConfigData p vK) : Prop :=
  ∃ w : cfg.Pt, cfg.inDisc w ∧ cfg.eVal w ≠ 0 ∧ ∀ j : Fin cfg.r, ¬ InWP p (cfg.fVal j w)

/-- Configuration data for `Ψ_ann` (annular interval `(α, β)` with v5 canonical dualizing-sheaf
basis `m₀ = 1` and Frobenius `p^E`-power coefficients) over `(K, vK)` (`paper.tex` Def 6.1 `Ψ_ann`). -/
structure AnnulusConfigData (p : ℕ) [Fact p.Prime]
    {K : Type u} [Field K] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (vK : Valuation K Γ₀) where
  K' : Type u
  [fieldK' : Field K']
  [charPK' : CharP K' p]
  [algKK' : Algebra K K']
  [finKK' : FiniteDimensional K K']
  [galKK' : IsGalois K K']
  L' : Type u
  [fieldL' : Field L']
  [charPL' : CharP L' p]
  [algK'L' : Algebra K' L']
  [finK'L' : FiniteDimensional K' L']
  ΓL : Type u
  [groupΓL : LinearOrderedCommGroupWithZero ΓL]
  vL : Valuation L' ΓL
  [henselianL' : HenselianLocalRing (ValRing vL)]
  domKL : ∀ x : K, (vK x ≤ 1 ↔ vL (algebraMap K' L' (algebraMap K K' x)) ≤ 1) ∧
    (vK x < 1 ↔ vL (algebraMap K' L' (algebraMap K K' x)) < 1)
  /-- Multiplicative annulus bounds `0 < radLo < radHi < 1` (corresponding to additive `0 < α < β`). -/
  radLo : ΓLˣ
  radHi : ΓLˣ
  hrad_lt : (radLo : ΓL) < (radHi : ΓL)
  hrad_lt1 : (radHi : ΓL) < 1
  /-- Curve `K`-points, coordinate radius `v(X₁(ι(w)))` (or `v(T(w))`), and bad-point function `e`. -/
  Pt : Type u
  coordVal : Pt → ΓL
  eVal : Pt → K
  /-- Functions `f_j`, window `N = 2 p deg H`, Frobenius exponent `E`, and Laurent coefficients
  `b_n(f_j) = a_n(g(f_j))` (`|n| ≤ N`). -/
  r : ℕ
  windowN : ℕ
  frobExpE : ℕ
  fVal : Fin r → Pt → L'
  bCoeff : Fin r → ℤ → L'
  /-- `Ψ_ann` hypothesis (cases `(I)` and `(II)` in multiplicative convention: `v(b_n) * ρ^n > 1`
  corresponds to additive `v_add(b_n) + n γ < 0`, and `< 1` corresponds to `> 0`). -/
  hyp : ∀ j : Fin r,
    (∀ ρ : ΓLˣ, (radLo : ΓL) < (ρ : ΓL) → (ρ : ΓL) < (radHi : ΓL) →
      ∃ n : ℤ, 0 < n.natAbs ∧ n.natAbs ≤ windowN ∧
        1 < vL (bCoeff j n) * ((ρ ^ n : ΓLˣ) : ΓL)) ∨
    ((∀ ρ : ΓLˣ, (radLo : ΓL) < (ρ : ΓL) → (ρ : ΓL) < (radHi : ΓL) →
      ∀ n : ℤ, 0 < n.natAbs → n.natAbs ≤ windowN →
        vL (bCoeff j n) * ((ρ ^ n : ΓLˣ) : ΓL) < 1) ∧
      ¬ InWP p (bCoeff j 0))

attribute [instance] AnnulusConfigData.fieldK' AnnulusConfigData.charPK' AnnulusConfigData.algKK'
  AnnulusConfigData.finKK' AnnulusConfigData.galKK' AnnulusConfigData.fieldL'
  AnnulusConfigData.charPL' AnnulusConfigData.algK'L' AnnulusConfigData.finK'L'
  AnnulusConfigData.groupΓL AnnulusConfigData.henselianL'

/-- Conclusion of `Ψ_ann`: existence of `w ∈ C(K)` in the annulus with `e(w) ≠ 0` and
`∀ j, f_j(w) ∉ ℘(L')`. -/
def AnnulusConfigData.Conclusion {p : ℕ} [Fact p.Prime]
    {K : Type u} [Field K] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    {vK : Valuation K Γ₀} (cfg : AnnulusConfigData p vK) : Prop :=
  ∃ w : cfg.Pt, (cfg.radLo : cfg.ΓL) < cfg.coordVal w ∧ cfg.coordVal w < (cfg.radHi : cfg.ΓL) ∧
    cfg.eVal w ≠ 0 ∧ ∀ j : Fin cfg.r, ¬ InWP p (cfg.fVal j w)

/-- Configuration data for `Ψ_pole` (`paper.tex` Def 6.1 `Ψ_pole`, v5 with marked-set-preserving
Galois action and simultaneous affine-coordinate proximity `v(T₀(w)) < v(g₁) ∧ ⋀_k v(u_k(w)) < v(g₁)`). -/
structure PoleConfigData (p : ℕ) [Fact p.Prime]
    {K : Type u} [Field K] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (vK : Valuation K Γ₀) where
  L' : Type u
  [fieldL' : Field L']
  [charPL' : CharP L' p]
  [algKL' : Algebra K L']
  [finKL' : FiniteDimensional K L']
  ΓL : Type u
  [groupΓL : LinearOrderedCommGroupWithZero ΓL]
  vL : Valuation L' ΓL
  [henselianL' : HenselianLocalRing (ValRing vL)]
  domKL : ∀ x : K, (vK x ≤ 1 ↔ vL (algebraMap K L' x) ≤ 1) ∧
    (vK x < 1 ↔ vL (algebraMap K L' x) < 1)
  /-- Projective ambient dimension `M`, curve `K`-points, local parameter `T₀`, affine coordinates
  `u_0, ..., u_M` vanishing at `P_i`, bad-point function `e`, and proximity bound `g₁ ∈ Kˣ`. -/
  embedDimM : ℕ
  Pt : Type u
  T0Val : Pt → K
  uCoord : Pt → Fin (embedDimM + 1) → K
  eVal : Pt → K
  g1 : K
  hg1_ne : g1 ≠ 0
  /-- Number of functions `r`, polar-peel data `(c_j, T_polar_j)` with prime-to-`p` exponents. -/
  r : ℕ
  fVal : Fin r → Pt → L'
  constTerm : Fin r → L'
  polarPoly : Fin r → Polynomial L'
  polar_prime_to_p : ∀ (j : Fin r) (k : ℕ), (polarPoly j).coeff k ≠ 0 → 1 ≤ k ∧ ¬ (p ∣ k)
  /-- Hypothesis of Theorem 5.9 (`thm:pole`): for each `j`, either `polarPoly j ≠ 0` or
  `constTerm j ∉ ℘(L')`. -/
  hyp : ∀ j : Fin r, polarPoly j ≠ 0 ∨ ¬ InWP p (constTerm j)

attribute [instance] PoleConfigData.fieldL' PoleConfigData.charPL' PoleConfigData.algKL'
  PoleConfigData.finKL' PoleConfigData.groupΓL PoleConfigData.henselianL'

/-- Conclusion of `Ψ_pole`: existence of `w ∈ C(K)` satisfying `v(T₀(w)) < v(g₁)`,
`∀ k ≤ M, v(u_k(w)) < v(g₁)`, `e(w) ≠ 0`, and `∀ j, f_j(w) ∉ ℘(L')`. -/
def PoleConfigData.Conclusion {p : ℕ} [Fact p.Prime]
    {K : Type u} [Field K] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    {vK : Valuation K Γ₀} (cfg : PoleConfigData p vK) : Prop :=
  ∃ w : cfg.Pt,
    vK (cfg.T0Val w) < vK cfg.g1 ∧
    (∀ k : Fin (cfg.embedDimM + 1), vK (cfg.uCoord w k) < vK cfg.g1) ∧
    cfg.eVal w ≠ 0 ∧
    ∀ j : Fin cfg.r, ¬ InWP p (cfg.fVal j w)

/-- **Universe-free `(G4)` syntactic axiom assignment (`paper.tex` §6.1–6.2)**:
assigns to each `(g, n, d₀)` its fixed finite moving-chart atlas and to each `(G4)` index
`(g, n, d₀, kind, chartIdx, bound)` its explicit first-order `L1v.Sentence`. -/
structure G4Syntax (p : ℕ) [Fact p.Prime] : Type where
  atlas : (par : AtlasParam) → MovingChartAtlas p par
  sentence : G4AxiomIndex → L1v.Sentence

/-- **Axiom Group `(G4)` (`paper.tex` Definition 6.1 (G4))**: the set of all `(G4)` sentences
indexed over `(g, n, d₀)`, charts in the fixed finite atlas, and degree/size bounds `c`. -/
def theoryG4 (p : ℕ) [Fact p.Prime] (syn : G4Syntax p) : L1v.Theory :=
  Set.range syn.sentence

/-- **Definition 6.1 (`def:Tmc`)**: The first-order `ℒ_1v`-theory
`T_mc = T₀ ∪ (G3) ∪ (G4)`. -/
def theoryTmc (p : ℕ) [Fact p.Prime] (syn : G4Syntax p) : L1v.Theory :=
  theoryT0 p ∪ theoryG3 p ∪ theoryG4 p syn

/-- Universe-polymorphic semantic specification binding `K ⊨ syn.sentence idx` to the concrete
geometric configuration classes of index `idx` over any model `K ⊨ T₀`. -/
structure G4Semantics (p : ℕ) [Fact p.Prime] (syn : G4Syntax p) : Type (u + 2) where
  /-- Admissible disc configurations of index `idx` over any valued field `(K, vK)`. -/
  AdmissibleDisc : G4AxiomIndex → ∀ {K : Type u} [Field K]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (vK : Valuation K Γ₀),
    DiscConfigData p vK → Prop
  /-- Admissible annulus configurations of index `idx` over any valued field `(K, vK)`. -/
  AdmissibleAnnulus : G4AxiomIndex → ∀ {K : Type u} [Field K]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (vK : Valuation K Γ₀),
    AnnulusConfigData p vK → Prop
  /-- Admissible pole configurations of index `idx` over any valued field `(K, vK)`. -/
  AdmissiblePole : G4AxiomIndex → ∀ {K : Type u} [Field K]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (vK : Valuation K Γ₀),
    PoleConfigData p vK → Prop
  /-- Exact first-order realization of `Ψ_disc` and `Ψ_circ` sentences in any model `K ⊨ T₀`. -/
  realize_disc : ∀ (idx : G4AxiomIndex), (idx.kind = .disc ∨ idx.kind = .circ) →
    ∀ (K : Type u) [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p],
      (K ⊨ syn.sentence idx) ↔
        ∀ cfg : DiscConfigData p (valOfModelT0 p K),
          AdmissibleDisc idx (valOfModelT0 p K) cfg → cfg.Conclusion
  /-- Exact first-order realization of `Ψ_ann` sentences in any model `K ⊨ T₀`. -/
  realize_ann : ∀ (idx : G4AxiomIndex), idx.kind = .ann →
    ∀ (K : Type u) [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p],
      (K ⊨ syn.sentence idx) ↔
        ∀ cfg : AnnulusConfigData p (valOfModelT0 p K),
          AdmissibleAnnulus idx (valOfModelT0 p K) cfg → cfg.Conclusion
  /-- Exact first-order realization of `Ψ_pole` sentences in any model `K ⊨ T₀`. -/
  realize_pole : ∀ (idx : G4AxiomIndex), idx.kind = .pole →
    ∀ (K : Type u) [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p],
      (K ⊨ syn.sentence idx) ↔
        ∀ cfg : PoleConfigData p (valOfModelT0 p K),
          AdmissiblePole idx (valOfModelT0 p K) cfg → cfg.Conclusion

/-! #### Basic Inclusion & Model-Extraction Lemmas for `T_mc` -/

theorem theoryT0_subset_theoryTmc (p : ℕ) [Fact p.Prime] (syn : G4Syntax p) :
    theoryT0 p ⊆ theoryTmc p syn :=
  Set.subset_union_left.trans Set.subset_union_left

theorem theoryG3_subset_theoryTmc (p : ℕ) [Fact p.Prime] (syn : G4Syntax p) :
    theoryG3 p ⊆ theoryTmc p syn :=
  Set.subset_union_right.trans Set.subset_union_left

theorem theoryG4_subset_theoryTmc (p : ℕ) [Fact p.Prime] (syn : G4Syntax p) :
    theoryG4 p syn ⊆ theoryTmc p syn :=
  Set.subset_union_right

theorem model_T0_of_model_Tmc {p : ℕ} [Fact p.Prime] {syn : G4Syntax p}
    {K : Type u} [L1v.Structure K] [hK : K ⊨ theoryTmc p syn] :
    K ⊨ theoryT0 p :=
  Theory.Model.mono hK (theoryT0_subset_theoryTmc p syn)

theorem model_G3_of_model_Tmc {p : ℕ} [Fact p.Prime] {syn : G4Syntax p}
    {K : Type u} [L1v.Structure K] [hK : K ⊨ theoryTmc p syn] :
    K ⊨ theoryG3 p :=
  Theory.Model.mono hK (theoryG3_subset_theoryTmc p syn)

theorem model_G4_of_model_Tmc {p : ℕ} [Fact p.Prime] {syn : G4Syntax p}
    {K : Type u} [L1v.Structure K] [hK : K ⊨ theoryTmc p syn] :
    K ⊨ theoryG4 p syn :=
  Theory.Model.mono hK (theoryG4_subset_theoryTmc p syn)

theorem model_Tmc_of_parts {p : ℕ} [Fact p.Prime] {syn : G4Syntax p}
    {K : Type u} [L1v.Structure K]
    (hT0 : K ⊨ theoryT0 p) (hG3 : K ⊨ theoryG3 p) (hG4 : K ⊨ theoryG4 p syn) :
    K ⊨ theoryTmc p syn := by
  refine ⟨fun φ hφ => ?_⟩
  rcases hφ with (h0 | h3) | h4
  · exact hT0.realize_of_mem φ h0
  · exact hG3.realize_of_mem φ h3
  · exact hG4.realize_of_mem φ h4

end AxiomGroupG4AndTmc

end Definition61Tmc

/-! ## Part 4: Proposition 6.2 (`prop:re`) — Explicit Gödel Encoding & Genuine `IsRETheory` -/

section Proposition62RE

open FirstOrder FirstOrder.Language
open scoped FirstOrder

/-! ### Part 4A: Explicit Injective Gödel Encoding `encL1v : L1v.Sentence ↪ ℕ` -/

section GodelEncoding

/-- Explicit code for function-symbol application on `ValFunc l`. -/
def encValFunc : ∀ {l : ℕ}, ValFunc l → (Fin l → ℕ) → ℕ
  | _, .zero, _ => Nat.pair 1 0
  | _, .one, _ => Nat.pair 2 0
  | _, .tConst, _ => Nat.pair 3 0
  | _, .neg, a => Nat.pair 4 (a 0)
  | _, .add, a => Nat.pair 5 (Nat.pair (a 0) (a 1))
  | _, .mul, a => Nat.pair 6 (Nat.pair (a 0) (a 1))

private lemma encValFunc_ne_var {l : ℕ} (f : ValFunc l) (a : Fin l → ℕ) (k : ℕ) :
    encValFunc f a ≠ Nat.pair 0 k := by
  cases f <;> simp [encValFunc, Nat.pair_eq_pair]

/-- Explicit injective Gödel encoding of `L1v.Term (Empty ⊕ Fin n)` into `ℕ`. -/
def encL1vTerm {n : ℕ} : L1v.Term (Empty ⊕ Fin n) → ℕ
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => Nat.pair 0 i.val
  | .func f ts => encValFunc f (fun i => encL1vTerm (ts i))

theorem encL1vTerm_injective {n : ℕ} : Function.Injective (encL1vTerm (n := n)) := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | var x =>
    cases x with
    | inl e => exact Empty.elim e
    | inr i =>
      cases t₂ with
      | var y =>
        cases y with
        | inl e => exact Empty.elim e
        | inr j =>
          dsimp only [encL1vTerm] at h
          rw [Nat.pair_eq_pair] at h
          exact congrArg (fun k => Term.var (Sum.inr k)) (Fin.ext h.2)
      | func f₂ ts₂ =>
        exact absurd h.symm (encValFunc_ne_var f₂ _ _)
  | func f₁ ts₁ ih =>
    cases t₂ with
    | var y =>
      cases y with
      | inl e => exact Empty.elim e
      | inr j => exact absurd h (encValFunc_ne_var f₁ _ _)
    | func f₂ ts₂ =>
      dsimp only [encL1vTerm] at h
      have harg : ∀ {l₁ l₂ : ℕ} (f₁' : ValFunc l₁) (f₂' : ValFunc l₂)
          (a₁ : Fin l₁ → L1v.Term (Empty ⊕ Fin n)) (a₂ : Fin l₂ → L1v.Term (Empty ⊕ Fin n)),
          (∀ i : Fin l₁, ∀ s, encL1vTerm (a₁ i) = encL1vTerm s → a₁ i = s) →
          encValFunc f₁' (fun i => encL1vTerm (a₁ i)) = encValFunc f₂' (fun i => encL1vTerm (a₂ i)) →
          (Term.func (L := L1v) f₁' a₁ : L1v.Term (Empty ⊕ Fin n)) = Term.func f₂' a₂ := by
        intro l₁ l₂ f₁' f₂' a₁ a₂ hih heq
        cases f₁' <;> cases f₂' <;>
          simp only [encValFunc, Nat.pair_eq_pair] at heq
        · congr 1; funext i; exact Fin.elim0 i
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · congr 1; funext i; exact Fin.elim0 i
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · congr 1; funext i; exact Fin.elim0 i
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · congr 1; funext i; fin_cases i; exact hih 0 _ heq.2
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · congr 1; funext i; fin_cases i
          · exact hih 0 _ heq.2.1
          · exact hih 1 _ heq.2.2
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · exact absurd heq.1 (by decide)
        · congr 1; funext i; fin_cases i
          · exact hih 0 _ heq.2.1
          · exact hih 1 _ heq.2.2
      exact harg f₁ f₂ ts₁ ts₂ ih h

/-- `liftAt 1 n` on a term in `Empty ⊕ Fin n` preserves all variable indices `i < n`, hence
preserves `encL1vTerm` identically! -/
theorem encL1vTerm_liftAt_last {n : ℕ} (t : L1v.Term (Empty ⊕ Fin n)) :
    encL1vTerm (t.liftAt 1 n) = encL1vTerm t := by
  induction t with
  | var x =>
    cases x with
    | inl e => exact Empty.elim e
    | inr i =>
      dsimp only [Term.liftAt, Term.relabel, Sum.map_inr]
      rw [ite_eq_left i.isLt]
      rfl
  | func f ts ih =>
    dsimp only [Term.liftAt, Term.relabel, encL1vTerm]
    congr 1
    funext i
    exact ih i

/-- Explicit code for relation-symbol application on `L1vRel l`. -/
def encL1vRel : ∀ {l : ℕ}, L1vRel l → (Fin l → ℕ) → ℕ
  | _, .isValRing, a => Nat.pair 2 (a 0)
  | _, .sol d _, a => Nat.pair 3 (Nat.pair d (Encodable.encode (List.ofFn a)))

/-- Explicit injective Gödel encoding of `L1v.BoundedFormula Empty n` into `ℕ`. -/
def encL1vBForm : ∀ {n : ℕ}, L1v.BoundedFormula Empty n → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .equal t₁ t₂ => Nat.pair 1 (Nat.pair (encL1vTerm t₁) (encL1vTerm t₂))
  | _, .rel r ts => encL1vRel r (fun i => encL1vTerm (ts i))
  | _, .imp φ ψ => Nat.pair 4 (Nat.pair (encL1vBForm φ) (encL1vBForm ψ))
  | _, .all φ => Nat.pair 5 (encL1vBForm φ)

private lemma encL1vRel_ne_tag {l : ℕ} (r : L1vRel l) (a : Fin l → ℕ) (t k : ℕ)
    (ht2 : t ≠ 2) (ht3 : t ≠ 3) : encL1vRel r a ≠ Nat.pair t k := by
  cases r <;> simp [encL1vRel, Nat.pair_eq_pair, ht2.symm, ht3.symm]

theorem encL1vBForm_injective {n : ℕ} : Function.Injective (encL1vBForm (n := n)) := by
  intro φ₁ φ₂ h
  induction φ₁ with
  | falsum =>
    cases φ₂ with
    | falsum => rfl
    | equal _ _ => simp [encL1vBForm, Nat.pair_eq_pair] at h
    | rel r _ => exact absurd h.symm (encL1vRel_ne_tag r _ 0 0 (by decide) (by decide))
    | imp _ _ => simp [encL1vBForm, Nat.pair_eq_pair] at h
    | all _ => simp [encL1vBForm, Nat.pair_eq_pair] at h
  | equal t₁ t₂ =>
    cases φ₂ with
    | falsum => simp [encL1vBForm, Nat.pair_eq_pair] at h
    | equal s₁ s₂ =>
      simp only [encL1vBForm, Nat.pair_eq_pair] at h
      rw [encL1vTerm_injective h.2.1, encL1vTerm_injective h.2.2]
    | rel r _ => exact absurd h.symm (encL1vRel_ne_tag r _ 1 _ (by decide) (by decide))
    | imp _ _ => simp [encL1vBForm, Nat.pair_eq_pair] at h
    | all _ => simp [encL1vBForm, Nat.pair_eq_pair] at h
  | rel r₁ ts₁ =>
    cases φ₂ with
    | falsum => exact absurd h (encL1vRel_ne_tag r₁ _ 0 0 (by decide) (by decide))
    | equal _ _ => exact absurd h (encL1vRel_ne_tag r₁ _ 1 _ (by decide) (by decide))
    | rel r₂ ts₂ =>
      dsimp only [encL1vBForm] at h
      have hrel : ∀ {m l₁ l₂ : ℕ} (r₁' : L1vRel l₁) (r₂' : L1vRel l₂)
          (a₁ : Fin l₁ → L1v.Term (Empty ⊕ Fin m)) (a₂ : Fin l₂ → L1v.Term (Empty ⊕ Fin m)),
          encL1vRel r₁' (fun i => encL1vTerm (a₁ i)) = encL1vRel r₂' (fun i => encL1vTerm (a₂ i)) →
          (BoundedFormula.rel (L := L1v) r₁' a₁ : L1v.BoundedFormula Empty m) =
            BoundedFormula.rel r₂' a₂ := by
        intro m l₁ l₂ r₁' r₂' a₁ a₂ heq
        cases r₁' with
        | isValRing =>
          cases r₂' with
          | isValRing =>
            simp only [encL1vRel, Nat.pair_eq_pair] at heq
            congr 1; funext i; fin_cases i; exact encL1vTerm_injective heq.2
          | sol _ _ => simp [encL1vRel, Nat.pair_eq_pair] at heq
        | sol d₁ hd₁ =>
          cases r₂' with
          | isValRing => simp [encL1vRel, Nat.pair_eq_pair] at heq
          | sol d₂ hd₂ =>
            simp only [encL1vRel, Nat.pair_eq_pair] at heq
            rcases heq with ⟨_, hd_eq, hl_eq⟩
            subst hd_eq
            have hl : List.ofFn (fun i : Fin (d₁ + 1) => encL1vTerm (a₁ i)) =
                List.ofFn (fun i : Fin (d₁ + 1) => encL1vTerm (a₂ i)) :=
              Encodable.encode_injective hl_eq
            have hfn := List.ofFn_injective hl
            congr 1
            funext i
            exact encL1vTerm_injective (congrFun hfn i)
      exact hrel r₁ r₂ ts₁ ts₂ h
    | imp _ _ => exact absurd h (encL1vRel_ne_tag r₁ _ 4 _ (by decide) (by decide))
    | all _ => exact absurd h (encL1vRel_ne_tag r₁ _ 5 _ (by decide) (by decide))
  | imp φ₁ ψ₁ ih₁ ih₂ =>
    cases φ₂ with
    | falsum => simp [encL1vBForm, Nat.pair_eq_pair] at h
    | equal _ _ => simp [encL1vBForm, Nat.pair_eq_pair] at h
    | rel r _ => exact absurd h.symm (encL1vRel_ne_tag r _ 4 _ (by decide) (by decide))
    | imp φ₂ ψ₂ =>
      simp only [encL1vBForm, Nat.pair_eq_pair] at h
      rw [ih₁ h.2.1, ih₂ h.2.2]
    | all _ => simp [encL1vBForm, Nat.pair_eq_pair] at h
  | all φ₁ ih =>
    cases φ₂ with
    | falsum => simp [encL1vBForm, Nat.pair_eq_pair] at h
    | equal _ _ => simp [encL1vBForm, Nat.pair_eq_pair] at h
    | rel r _ => exact absurd h.symm (encL1vRel_ne_tag r _ 5 _ (by decide) (by decide))
    | imp _ _ => simp [encL1vBForm, Nat.pair_eq_pair] at h
    | all φ₂ =>
      simp only [encL1vBForm, Nat.pair_eq_pair] at h
      rw [ih h.2]

/-- **Canonical explicit Gödel encoding `encL1v : L1v.Sentence ↪ ℕ`** used in Proposition 6.2
and Section 8 (Corollary 1.2). -/
def encL1v : L1v.Sentence ↪ ℕ :=
  ⟨encL1vBForm (n := 0), encL1vBForm_injective (n := 0)⟩

end GodelEncoding

/-! ### Part 4B: General `REPred` & `IsRETheory` Closure Combinators -/

section RECombinators

/-- The range of any computable `f : ℕ → Option ℕ` is recursively enumerable (`REPred`). -/
theorem rePred_of_computable_opt_range (f : ℕ → Option ℕ) (hf : Computable f) :
    REPred (fun n : ℕ => ∃ k : ℕ, f k = some n) := by
  have hdec : Computable (fun p : ℕ × ℕ => decide (f p.2 = some p.1)) :=
    (Primrec.beq.to_comp.comp (hf.comp Computable.snd)
      (Primrec.option_some.to_comp.comp Computable.fst)).of_eq fun p => by
      cases h : f p.2 with
      | none => simp
      | some m => by_cases hm : m = p.1 <;> simp [hm]
  let q : ℕ → ℕ →. Bool := fun n k => Part.some (decide (f k = some n))
  have hrfind : Partrec (fun n : ℕ => Nat.rfind (q n)) :=
    Partrec.rfind hdec.partrec
  refine hrfind.dom_re.of_eq fun n => ?_
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨k, hk, _⟩
    exact ⟨k, of_decide_eq_true (Part.mem_some_iff.mp hk).symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Part.mem_some_iff.mpr (decide_eq_true hk).symm, fun _ => trivial⟩

/-- The range of any computable `f : ℕ → ℕ` is recursively enumerable (`REPred`). -/
theorem rePred_of_computable_range (f : ℕ → ℕ) (hf : Computable f) :
    REPred (fun n : ℕ => ∃ k : ℕ, f k = n) := by
  have hopt : Computable (fun k => some (f k)) := Primrec.option_some.to_comp.comp hf
  refine (rePred_of_computable_opt_range _ hopt).of_eq fun n => ?_
  simp

/-- Disjunction of two `REPred`s is `REPred` (via `Partrec.merge'`). -/
theorem rePred_or {p q : ℕ → Prop} (hp : REPred p) (hq : REPred q) :
    REPred (fun n : ℕ => p n ∨ q n) := by
  obtain ⟨k, hk, hspec⟩ := Partrec.merge' hp hq
  refine hk.dom_re.of_eq fun n => ?_
  rw [(hspec n).2]
  simp only [Part.dom_iff_mem, Part.mem_assert_iff, Part.mem_some_iff, exists_prop,
    exists_const, and_true]

/-- Union of two recursively enumerable theories is recursively enumerable. -/
theorem isRETheory_union {L : FirstOrder.Language.{0, 0}} (enc : L.Sentence ↪ ℕ)
    {T₁ T₂ : L.Theory} (h₁ : IsRETheory enc T₁) (h₂ : IsRETheory enc T₂) :
    IsRETheory enc (T₁ ∪ T₂) := by
  refine (rePred_or h₁ h₂).of_eq fun n => ?_
  constructor
  · rintro (⟨φ, rfl, h⟩ | ⟨φ, rfl, h⟩)
    · exact ⟨φ, rfl, Or.inl h⟩
    · exact ⟨φ, rfl, Or.inr h⟩
  · rintro ⟨φ, rfl, h | h⟩
    · exact Or.inl ⟨φ, rfl, h⟩
    · exact Or.inr ⟨φ, rfl, h⟩

/-- Every singleton theory is recursively enumerable. -/
theorem isRETheory_singleton {L : FirstOrder.Language.{0, 0}} (enc : L.Sentence ↪ ℕ)
    (φ : L.Sentence) : IsRETheory enc ({φ} : L.Theory) := by
  have hcomp : ComputablePred (fun n : ℕ => n = enc φ) :=
    (Primrec.eq.comp Primrec.id (Primrec.const (enc φ))).computablePred
  refine hcomp.to_re.of_eq fun n => ?_
  constructor
  · rintro rfl; exact ⟨φ, rfl, rfl⟩
  · rintro ⟨ψ, rfl, rfl⟩; rfl

/-- Every finite list of sentences forms a recursively enumerable theory. -/
theorem isRETheory_of_list {L : FirstOrder.Language.{0, 0}} (enc : L.Sentence ↪ ℕ) :
    ∀ S : List L.Sentence, IsRETheory enc { σ | σ ∈ S }
  | [] => by
    have hcomp : ComputablePred (fun _ : ℕ => False) :=
      ⟨inferInstance, (Computable.const false).of_eq fun _ => rfl⟩
    exact hcomp.to_re.of_eq fun n => by simp
  | φ :: S => by
    have h1 := isRETheory_union enc (isRETheory_singleton enc φ) (isRETheory_of_list enc S)
    exact h1.of_eq fun n => by
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons]

/-- Any theory enumerated by a computable sentence map over a `ComputablePred` subset of a
`Primcodable` index type `α` is recursively enumerable! -/
theorem isRETheory_of_computable_enum {L : FirstOrder.Language.{0, 0}} (enc : L.Sentence ↪ ℕ)
    {α : Type} [Primcodable α] (P : α → Prop) [DecidablePred P] (hP : ComputablePred P)
    (s : α → L.Sentence) (hs : Computable (fun a => enc (s a))) :
    IsRETheory enc { σ | ∃ a : α, P a ∧ σ = s a } := by
  let enum : ℕ → Option ℕ := fun k =>
    (Encodable.decode (α := α) k).bind fun a => if P a then some (enc (s a)) else none
  have henum : Computable enum := by
    refine Computable.option_bind Computable.decode ?_
    have hcond : Computable (fun p : ℕ × α => decide (P p.2)) :=
      hP.decide.comp Computable.snd
    refine (Computable.cond hcond (Primrec.option_some.to_comp.comp (hs.comp Computable.snd))
      (Computable.const none)).of_eq fun p => ?_
    by_cases hp : P p.2 <;> simp [hp]
  refine (rePred_of_computable_opt_range enum henum).of_eq fun n => ?_
  constructor
  · rintro ⟨k, hk⟩
    simp only [enum] at hk
    rcases hdec : Encodable.decode (α := α) k with _ | a
    · simp [hdec] at hk
    · rw [hdec] at hk
      simp only [Option.bind_some] at hk
      split_ifs at hk with hPa
      injection hk with heq
      exact ⟨s a, heq, a, hPa, rfl⟩
  · rintro ⟨_, rfl, a, hPa, rfl⟩
    refine ⟨Encodable.encode a, ?_⟩
    simp [enum, Encodable.encodek, hPa]

end RECombinators

/-! ### Part 4C: Unconditional Recursive Enumerability of `T₀` (`T0_isRE`) -/

section T0IsRE

/-- Mirror code constructors matching `encL1vTerm` & `encL1vBForm` by `rfl`. -/
private def cVar (i : ℕ) : ℕ := Nat.pair 0 i
private def cZero : ℕ := Nat.pair 1 0
private def cOne : ℕ := Nat.pair 2 0
private def cT : ℕ := Nat.pair 3 0
private def cNeg (a : ℕ) : ℕ := Nat.pair 4 a
private def cAdd (a b : ℕ) : ℕ := Nat.pair 5 (Nat.pair a b)
private def cMul (a b : ℕ) : ℕ := Nat.pair 6 (Nat.pair a b)
private def cSub (a b : ℕ) : ℕ := cAdd a (cNeg b)

private def cNat : ℕ → ℕ
  | 0 => cZero
  | n + 1 => cAdd (cNat n) cOne

private def cPow (a : ℕ) : ℕ → ℕ
  | 0 => cOne
  | n + 1 => cMul (cPow a n) a

private def cBot : ℕ := Nat.pair 0 0
private def cEq (a b : ℕ) : ℕ := Nat.pair 1 (Nat.pair a b)
private def cValRing (a : ℕ) : ℕ := Nat.pair 2 a
private def cSol (d : ℕ) (l : List ℕ) : ℕ := Nat.pair 3 (Nat.pair d (Encodable.encode l))
private def cImp (a b : ℕ) : ℕ := Nat.pair 4 (Nat.pair a b)
private def cAll (a : ℕ) : ℕ := Nat.pair 5 a
private def cNot (a : ℕ) : ℕ := cImp a cBot
private def cTop : ℕ := cNot cBot
private def cInf (a b : ℕ) : ℕ := cNot (cImp a (cNot b))
private def cSup (a b : ℕ) : ℕ := cImp (cNot a) b
private def cEx (a : ℕ) : ℕ := cNot (cAll (cNot a))
private def cIff (a b : ℕ) : ℕ := cInf (cImp a b) (cImp b a)
private def cAlls (k a : ℕ) : ℕ := cAll^[k] a

private def cIsUnit (n a : ℕ) : ℕ :=
  cInf (cValRing a) (cEx (cInf (cValRing (cVar n)) (cEq (cMul a (cVar n)) cOne)))

private def cMaxIdeal (n a : ℕ) : ℕ :=
  cInf (cValRing a) (cNot (cIsUnit n a))

private lemma primrec_cVar : Primrec cVar := Primrec₂.natPair.comp (Primrec.const 0) Primrec.id
private lemma primrec_cNeg : Primrec cNeg := Primrec₂.natPair.comp (Primrec.const 4) Primrec.id
private lemma primrec_cAdd : Primrec₂ cAdd :=
  Primrec₂.natPair.comp (Primrec.const 5) Primrec₂.natPair
private lemma primrec_cMul : Primrec₂ cMul :=
  Primrec₂.natPair.comp (Primrec.const 6) Primrec₂.natPair
private lemma primrec_cSub : Primrec₂ cSub := primrec_cAdd.comp Primrec.fst (primrec_cNeg.comp Primrec.snd)
private lemma primrec_cNat : Primrec cNat :=
  (Primrec.nat_rec₁ cZero ((primrec_cAdd.comp Primrec.snd (Primrec.const cOne)).to₂)).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (cAdd · cOne) ih
private lemma primrec_cPow : Primrec₂ cPow :=
  (Primrec.nat_rec (Primrec.const cOne)
    ((primrec_cMul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂)).of_eq fun a n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (cMul · a) ih
private lemma primrec_cEq : Primrec₂ cEq :=
  Primrec₂.natPair.comp (Primrec.const 1) Primrec₂.natPair
private lemma primrec_cValRing : Primrec cValRing :=
  Primrec₂.natPair.comp (Primrec.const 2) Primrec.id
private lemma primrec_cSol : Primrec₂ cSol :=
  Primrec₂.natPair.comp (Primrec.const 3)
    (Primrec₂.natPair.comp Primrec.fst (Primrec.encode.comp Primrec.snd))
private lemma primrec_cImp : Primrec₂ cImp :=
  Primrec₂.natPair.comp (Primrec.const 4) Primrec₂.natPair
private lemma primrec_cAll : Primrec cAll := Primrec₂.natPair.comp (Primrec.const 5) Primrec.id
private lemma primrec_cNot : Primrec cNot := primrec_cImp.comp Primrec.id (Primrec.const cBot)
private lemma primrec_cInf : Primrec₂ cInf :=
  primrec_cNot.comp (primrec_cImp.comp Primrec.fst (primrec_cNot.comp Primrec.snd))
private lemma primrec_cSup : Primrec₂ cSup :=
  primrec_cImp.comp (primrec_cNot.comp Primrec.fst) Primrec.snd
private lemma primrec_cEx : Primrec cEx :=
  primrec_cNot.comp (primrec_cAll.comp (primrec_cNot))
private lemma primrec_cIff : Primrec₂ cIff :=
  primrec_cInf.comp (primrec_cImp.comp Primrec.fst Primrec.snd)
    (primrec_cImp.comp Primrec.snd Primrec.fst)
private lemma primrec_cAlls : Primrec₂ cAlls :=
  Primrec.nat_iterate Primrec.fst Primrec.snd (primrec_cAll.comp Primrec.snd)
private lemma primrec_cIsUnit : Primrec₂ cIsUnit :=
  primrec_cInf.comp (primrec_cValRing.comp Primrec.snd)
    (primrec_cEx.comp (primrec_cInf.comp (primrec_cValRing.comp (primrec_cVar.comp Primrec.fst))
      (primrec_cEq.comp (primrec_cMul.comp Primrec.snd (primrec_cVar.comp Primrec.fst))
        (Primrec.const cOne))))
private lemma primrec_cMaxIdeal : Primrec₂ cMaxIdeal :=
  primrec_cInf.comp (primrec_cValRing.comp Primrec.snd) (primrec_cNot.comp primrec_cIsUnit)

-- Structural rewrite lemmas (preventing `rfl` from ever reducing nested `Nat.pair` numerals!)
private lemma enc_bdVar {n : ℕ} (i : Fin n) :
    encL1vTerm (&i : L1v.Term (Empty ⊕ Fin n)) = cVar i.val := rfl
private lemma enc_zeroT {n : ℕ} : encL1vTerm (zeroT : L1v.Term (Empty ⊕ Fin n)) = cZero := rfl
private lemma enc_oneT {n : ℕ} : encL1vTerm (oneT : L1v.Term (Empty ⊕ Fin n)) = cOne := rfl
private lemma enc_tT {n : ℕ} : encL1vTerm (tT : L1v.Term (Empty ⊕ Fin n)) = cT := rfl
private lemma enc_negT {n : ℕ} (a : L1v.Term (Empty ⊕ Fin n)) :
    encL1vTerm (negT a) = cNeg (encL1vTerm a) := rfl
private lemma enc_addT {n : ℕ} (a b : L1v.Term (Empty ⊕ Fin n)) :
    encL1vTerm (addT a b) = cAdd (encL1vTerm a) (encL1vTerm b) := rfl
private lemma enc_mulT {n : ℕ} (a b : L1v.Term (Empty ⊕ Fin n)) :
    encL1vTerm (mulT a b) = cMul (encL1vTerm a) (encL1vTerm b) := rfl
private lemma enc_subT {n : ℕ} (a b : L1v.Term (Empty ⊕ Fin n)) :
    encL1vTerm (subT a b) = cSub (encL1vTerm a) (encL1vTerm b) := rfl
private lemma enc_bot {n : ℕ} : encL1vBForm (⊥ : L1v.BoundedFormula Empty n) = cBot := rfl
private lemma enc_top {n : ℕ} : encL1vBForm (⊤ : L1v.BoundedFormula Empty n) = cTop := rfl
private lemma enc_eqF {n : ℕ} (a b : L1v.Term (Empty ⊕ Fin n)) :
    encL1vBForm (a =' b) = cEq (encL1vTerm a) (encL1vTerm b) := rfl
private lemma enc_valRingF {n : ℕ} (a : L1v.Term (Empty ⊕ Fin n)) :
    encL1vBForm (valRingF a) = cValRing (encL1vTerm a) := rfl
private lemma enc_solF {n d : ℕ} (hd : 1 ≤ d) (a : Fin (d + 1) → L1v.Term (Empty ⊕ Fin n)) :
    encL1vBForm (solF d hd a) = cSol d (List.ofFn fun i : Fin (d + 1) => encL1vTerm (a i)) := rfl
private lemma enc_impF {n : ℕ} (φ ψ : L1v.BoundedFormula Empty n) :
    encL1vBForm (φ ⟹ ψ) = cImp (encL1vBForm φ) (encL1vBForm ψ) := rfl
private lemma enc_allF {n : ℕ} (φ : L1v.BoundedFormula Empty (n + 1)) :
    encL1vBForm (∀' φ) = cAll (encL1vBForm φ) := rfl
private lemma enc_notF {n : ℕ} (φ : L1v.BoundedFormula Empty n) :
    encL1vBForm (∼φ) = cNot (encL1vBForm φ) := rfl
private lemma enc_infF {n : ℕ} (φ ψ : L1v.BoundedFormula Empty n) :
    encL1vBForm (φ ⊓ ψ) = cInf (encL1vBForm φ) (encL1vBForm ψ) := rfl
private lemma enc_supF {n : ℕ} (φ ψ : L1v.BoundedFormula Empty n) :
    encL1vBForm (φ ⊔ ψ) = cSup (encL1vBForm φ) (encL1vBForm ψ) := rfl
private lemma enc_exF {n : ℕ} (φ : L1v.BoundedFormula Empty (n + 1)) :
    encL1vBForm (∃' φ) = cEx (encL1vBForm φ) := rfl
private lemma enc_iffF {n : ℕ} (φ ψ : L1v.BoundedFormula Empty n) :
    encL1vBForm (φ ⇔ ψ) = cIff (encL1vBForm φ) (encL1vBForm ψ) := rfl

private lemma enc_natT {n : ℕ} (k : ℕ) :
    encL1vTerm (n := n) (natT k) = cNat k := by
  induction k with
  | zero => exact enc_zeroT
  | succ k ih => rw [natT, enc_addT, ih, enc_oneT]; rfl

private lemma enc_powT {n : ℕ} (t : L1v.Term (Empty ⊕ Fin n)) (k : ℕ) :
    encL1vTerm (powT t k) = cPow (encL1vTerm t) k := by
  induction k with
  | zero => exact enc_oneT
  | succ k ih => rw [powT, enc_mulT, ih]; rfl

private lemma enc_sumT {n k : ℕ} (f : Fin k → L1v.Term (Empty ⊕ Fin n)) :
    encL1vTerm (sumT f) = (List.ofFn (fun i : Fin k => encL1vTerm (f i))).foldl cAdd cZero := by
  induction k with
  | zero => exact enc_zeroT
  | succ k ih =>
    rw [sumT, enc_addT, ih, List.ofFn_succ', List.concat_eq_append, List.foldl_concat]
    rfl

private lemma enc_conjF {n k : ℕ} (f : Fin k → L1v.BoundedFormula Empty n) :
    encL1vBForm (conjF f) = (List.ofFn (fun i : Fin k => encL1vBForm (f i))).foldl cInf cTop := by
  induction k with
  | zero => exact enc_top
  | succ k ih =>
    rw [conjF, enc_infF, ih, List.ofFn_succ', List.concat_eq_append, List.foldl_concat]
    rfl

private lemma enc_disjF {n k : ℕ} (f : Fin k → L1v.BoundedFormula Empty n) :
    encL1vBForm (disjF f) = (List.ofFn (fun i : Fin k => encL1vBForm (f i))).foldl cSup cBot := by
  induction k with
  | zero => exact enc_bot
  | succ k ih =>
    rw [disjF, enc_supF, ih, List.ofFn_succ', List.concat_eq_append, List.foldl_concat]
    rfl

private lemma enc_alls {n : ℕ} (φ : L1v.BoundedFormula Empty n) :
    encL1v φ.alls = cAlls n (encL1vBForm φ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change encL1v (φ.all.alls) = cAll^[n + 1] (encL1vBForm φ)
    rw [ih φ.all, enc_allF, Function.iterate_succ_apply]
    rfl

private lemma enc_isUnitF {n : ℕ} (a : L1v.Term (Empty ⊕ Fin n)) :
    encL1vBForm (isUnitF a) = cIsUnit n (encL1vTerm a) := by
  rw [isUnitF, enc_infF, enc_valRingF, enc_exF, enc_infF, enc_valRingF, enc_eqF, enc_mulT,
    encL1vTerm_liftAt_last, enc_bdVar, Fin.val_last, enc_oneT]
  rfl

private lemma enc_maxIdealF {n : ℕ} (a : L1v.Term (Empty ⊕ Fin n)) :
    encL1vBForm (maxIdealF a) = cMaxIdeal n (encL1vTerm a) := by
  rw [maxIdealF, enc_infF, enc_valRingF, enc_notF, enc_isUnitF]
  rfl

private lemma list_ofFn_eq_map_range {α : Type*} (k : ℕ) (g : ℕ → α) :
    List.ofFn (fun i : Fin k => g i.val) = (List.range k).map g := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp

private lemma encL1v_eq (φ : L1v.Sentence) : encL1v φ = encL1vBForm φ := rfl

attribute [irreducible] cVar cZero cOne cT cNeg cAdd cMul cSub cNat cPow
  cBot cEq cValRing cSol cImp cAll cNot cTop cInf cSup cEx cIff cAlls cIsUnit cMaxIdeal

/-- `Nat.Prime` is a primitive recursive predicate (`2 ≤ n ∧ ∀ d < n, 2 ≤ d → n % d ≠ 0`). -/
theorem primrecPred_natPrime : PrimrecPred Nat.Prime := by
  have hrel : PrimrecRel (fun (d n : ℕ) => 2 ≤ d → n % d ≠ 0) :=
    PrimrecPred.or (PrimrecPred.not (Primrec.nat_le.comp (Primrec.const 2) Primrec.fst))
      (PrimrecPred.not (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)))
    |>.of_eq fun ⟨d, n⟩ => by simp [imp_iff_not_or]
  have hall : PrimrecPred (fun n : ℕ => ∀ d < n, 2 ≤ d → n % d ≠ 0) :=
    (hrel.forall_lt.comp Primrec.id Primrec.id).of_eq fun n => by rfl
  have hcomb : PrimrecPred (fun n : ℕ => 2 ≤ n ∧ ∀ d < n, 2 ≤ d → n % d ≠ 0) :=
    PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 2) Primrec.id) hall
  refine hcomb.of_eq fun n => ?_
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨h2, hall⟩
    refine ⟨h2, fun d hlt hd => ?_⟩
    by_cases hd2 : 2 ≤ d
    · exact absurd (Nat.mod_eq_zero_of_dvd hd) (hall d hlt hd2)
    · rcases hd with ⟨k, hk⟩
      have hd0 : d ≠ 0 := by intro h0; rw [h0, zero_mul] at hk; omega
      omega
  · rintro ⟨h2, hdiv⟩
    refine ⟨h2, fun d hlt hd2 hmod => ?_⟩
    have hd1 : d = 1 := hdiv d hlt (Nat.dvd_of_mod_eq_zero hmod)
    omega

/-- `encL1v ∘ henselSentence` is primitive recursive. -/
theorem primrec_enc_henselSentence : Primrec (fun n => encL1v (henselSentence n)) := by
  have hfoldAdd : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => cAdd p.1 p.2) :=
    (primrec_cAdd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hfoldInf : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => cInf p.1 p.2) :=
    (primrec_cInf.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hpoly : Primrec (fun n : ℕ =>
      cAdd (cPow (cVar n) n)
        (((List.range n).map fun i => cMul (cVar i) (cPow (cVar n) i)).foldl cAdd cZero)) := by
    refine primrec_cAdd.comp (primrec_cPow.comp primrec_cVar Primrec.id) ?_
    refine Primrec.list_foldl ?_ (Primrec.const cZero) hfoldAdd
    exact Primrec.list_map Primrec.list_range
      ((primrec_cMul.comp (primrec_cVar.comp Primrec.snd)
        (primrec_cPow.comp (primrec_cVar.comp Primrec.fst) Primrec.snd)).to₂)
  have hderiv : Primrec (fun n : ℕ =>
      cAdd (cMul (cNat n) (cPow (cVar n) (n - 1)))
        (((List.range n).map fun i => cMul (cMul (cNat i) (cVar i)) (cPow (cVar n) (i - 1))).foldl cAdd cZero)) := by
    refine primrec_cAdd.comp
      (primrec_cMul.comp primrec_cNat (primrec_cPow.comp primrec_cVar (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))) ?_
    refine Primrec.list_foldl ?_ (Primrec.const cZero) hfoldAdd
    exact Primrec.list_map Primrec.list_range
      ((primrec_cMul.comp (primrec_cMul.comp (primrec_cNat.comp Primrec.snd) (primrec_cVar.comp Primrec.snd))
        (primrec_cPow.comp (primrec_cVar.comp Primrec.fst) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))).to₂)
  have hpolyRoot : Primrec (fun n : ℕ =>
      cAdd (cPow (cVar (n + 1)) n)
        (((List.range n).map fun i => cMul (cVar i) (cPow (cVar (n + 1)) i)).foldl cAdd cZero)) := by
    refine primrec_cAdd.comp (primrec_cPow.comp (primrec_cVar.comp Primrec.succ) Primrec.id) ?_
    refine Primrec.list_foldl ?_ (Primrec.const cZero) hfoldAdd
    exact Primrec.list_map Primrec.list_range
      ((primrec_cMul.comp (primrec_cVar.comp Primrec.snd)
        (primrec_cPow.comp (primrec_cVar.comp (Primrec.succ.comp Primrec.fst)) Primrec.snd)).to₂)
  have hcoeffs : Primrec (fun n : ℕ =>
      ((List.range n).map fun i => cValRing (cVar i)).foldl cInf cTop) := by
    refine Primrec.list_foldl ?_ (Primrec.const cTop) hfoldInf
    exact Primrec.list_map Primrec.list_range ((primrec_cValRing.comp (primrec_cVar.comp Primrec.snd)).to₂)
  have hhyp : Primrec (fun n : ℕ =>
      cInf (cInf (cInf (((List.range n).map fun i => cValRing (cVar i)).foldl cInf cTop)
          (cValRing (cVar n)))
        (cMaxIdeal (n + 1) (cAdd (cPow (cVar n) n)
          (((List.range n).map fun i => cMul (cVar i) (cPow (cVar n) i)).foldl cAdd cZero))))
        (cIsUnit (n + 1) (cAdd (cMul (cNat n) (cPow (cVar n) (n - 1)))
          (((List.range n).map fun i => cMul (cMul (cNat i) (cVar i)) (cPow (cVar n) (i - 1))).foldl cAdd cZero)))) :=
    primrec_cInf.comp
      (primrec_cInf.comp (primrec_cInf.comp hcoeffs (primrec_cValRing.comp primrec_cVar))
        (primrec_cMaxIdeal.comp Primrec.succ hpoly))
      (primrec_cIsUnit.comp Primrec.succ hderiv)
  have hconcl : Primrec (fun n : ℕ =>
      cEx (cInf (cInf (cValRing (cVar (n + 1)))
          (cEq (cAdd (cPow (cVar (n + 1)) n)
            (((List.range n).map fun i => cMul (cVar i) (cPow (cVar (n + 1)) i)).foldl cAdd cZero)) cZero))
        (cMaxIdeal (n + 2) (cSub (cVar (n + 1)) (cVar n))))) :=
    primrec_cEx.comp
      (primrec_cInf.comp
        (primrec_cInf.comp (primrec_cValRing.comp (primrec_cVar.comp Primrec.succ))
          (primrec_cEq.comp hpolyRoot (Primrec.const cZero)))
        (primrec_cMaxIdeal.comp (Primrec.succ.comp Primrec.succ)
          (primrec_cSub.comp (primrec_cVar.comp Primrec.succ) primrec_cVar)))
  refine (primrec_cAlls.comp Primrec.succ (primrec_cImp.comp hhyp hconcl)).of_eq fun n => ?_
  unfold henselSentence
  rw [enc_alls, enc_impF, enc_infF, enc_infF, enc_infF, enc_conjF, enc_valRingF, enc_maxIdealF,
    enc_isUnitF, enc_exF, enc_infF, enc_infF, enc_valRingF, enc_eqF, enc_maxIdealF]
  simp only [monicPolyEvalT, monicDerivEvalT, enc_addT, enc_mulT, enc_subT, enc_powT, enc_sumT,
    enc_natT, enc_valRingF, enc_bdVar, enc_zeroT, Fin.val_castSucc, Fin.val_last]
  rw [list_ofFn_eq_map_range n (fun i => cValRing (cVar i)),
    list_ofFn_eq_map_range n (fun i => cMul (cVar i) (cPow (cVar n) i)),
    list_ofFn_eq_map_range n (fun i => cMul (cMul (cNat i) (cVar i)) (cPow (cVar n) (i - 1))),
    list_ofFn_eq_map_range n (fun i => cMul (cVar i) (cPow (cVar (n + 1)) i))]

/-- `encL1v (solDefSentence d _)` is primitive recursive in `d : ℕ`. -/
theorem primrec_enc_solDefSentence :
    Primrec (fun d : ℕ =>
      cAlls (d + 1) (cIff
        (cSol d ((List.range (d + 1)).map cVar))
        (cEx (cEq (((List.range (d + 1)).map fun i => cMul (cVar i) (cPow (cVar (d + 1)) i)).foldl cAdd cZero)
          cZero)))) := by
  have hsol : Primrec (fun d : ℕ => cSol d ((List.range (d + 1)).map cVar)) :=
    primrec_cSol.comp Primrec.id
      (Primrec.list_map (Primrec.list_range.comp Primrec.succ) ((primrec_cVar.comp Primrec.snd).to₂))
  have hsum : Primrec (fun d : ℕ =>
      ((List.range (d + 1)).map fun i => cMul (cVar i) (cPow (cVar (d + 1)) i)).foldl cAdd cZero) :=
    Primrec.list_foldl
      (Primrec.list_map (Primrec.list_range.comp Primrec.succ)
        ((primrec_cMul.comp (primrec_cVar.comp Primrec.snd)
          (primrec_cPow.comp (primrec_cVar.comp (Primrec.succ.comp Primrec.fst)) Primrec.snd)).to₂))
      (Primrec.const cZero)
      ((primrec_cAdd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)
  exact primrec_cAlls.comp Primrec.succ
    (primrec_cIff.comp hsol (primrec_cEx.comp (primrec_cEq.comp hsum (Primrec.const cZero))))

private lemma enc_solDefSentence (d : ℕ) (hd : 1 ≤ d) :
    encL1v (solDefSentence d hd) =
      cAlls (d + 1) (cIff
        (cSol d ((List.range (d + 1)).map cVar))
        (cEx (cEq (((List.range (d + 1)).map fun i => cMul (cVar i) (cPow (cVar (d + 1)) i)).foldl cAdd cZero)
          cZero))) := by
  unfold solDefSentence
  rw [enc_alls, enc_iffF, enc_solF, enc_exF, enc_eqF]
  simp only [polyEvalT, enc_sumT, enc_mulT, enc_powT, enc_bdVar, enc_zeroT,
    Fin.val_castSucc, Fin.val_last]
  rw [list_ofFn_eq_map_range (d + 1) cVar,
    list_ofFn_eq_map_range (d + 1) (fun i => cMul (cVar i) (cPow (cVar (d + 1)) i))]

private lemma enc_g2CosetSentence (ℓ : ℕ) :
    encL1v (g2CosetSentence ℓ) =
      cAlls 1 (cImp (cNot (cEq (cVar 0) cZero))
        (((List.range ℓ).map fun i =>
          cEx (cInf (cNot (cEq (cVar 1) cZero))
            (cEx (cInf (cIsUnit 3 (cVar 2))
              (cEq (cVar 0) (cMul (cMul (cPow cT i) (cPow (cVar 1) ℓ)) (cVar 2))))))).foldl cSup cBot)) := by
  unfold g2CosetSentence
  dsimp only
  rw [enc_alls, enc_impF, enc_notF, enc_eqF, enc_bdVar, enc_zeroT, enc_disjF]
  rw [← list_ofFn_eq_map_range ℓ (fun i =>
    cEx (cInf (cNot (cEq (cVar 1) cZero))
      (cEx (cInf (cIsUnit 3 (cVar 2))
        (cEq (cVar 0) (cMul (cMul (cPow cT i) (cPow (cVar 1) ℓ)) (cVar 2)))))))]
  refine congrArg (fun x => cAlls 1 (cImp (cNot (cEq (cVar 0) cZero)) (List.foldl cSup cBot x))) ?_
  refine congrArg List.ofFn ?_
  funext i
  rw [enc_exF, enc_infF, enc_notF, enc_eqF, enc_bdVar, enc_zeroT,
    enc_exF, enc_infF, enc_isUnitF, enc_bdVar, enc_eqF, enc_bdVar,
    enc_mulT, enc_mulT, enc_powT, enc_tT, enc_powT, enc_bdVar, enc_bdVar]
  rfl

private lemma enc_g2NonPowerSentence (ℓ : ℕ) :
    encL1v (g2NonPowerSentence ℓ) =
      cNot (cEx (cInf (cNot (cEq (cVar 0) cZero))
        (cEx (cInf (cIsUnit 2 (cVar 1))
          (cEq cT (cMul (cPow (cVar 0) ℓ) (cVar 1))))))) := by
  rw [encL1v_eq]
  unfold g2NonPowerSentence
  dsimp only
  rw [enc_notF, enc_exF, enc_infF, enc_notF, enc_eqF, enc_bdVar, enc_zeroT,
    enc_exF, enc_infF, enc_isUnitF, enc_bdVar, enc_eqF, enc_tT,
    enc_mulT, enc_powT, enc_bdVar, enc_bdVar]
  rfl

/-- `encL1v ∘ g2CosetSentence` and `encL1v ∘ g2NonPowerSentence` are primitive recursive. -/
theorem primrec_enc_g2CosetSentence : Primrec (fun ℓ => encL1v (g2CosetSentence ℓ)) := by
  have hc0 : Primrec (fun _ : ℕ × ℕ => cVar 0) := primrec_cVar.comp (Primrec.const 0)
  have hc1 : Primrec (fun _ : ℕ × ℕ => cVar 1) := primrec_cVar.comp (Primrec.const 1)
  have hc2 : Primrec (fun _ : ℕ × ℕ => cVar 2) := primrec_cVar.comp (Primrec.const 2)
  have hne1 : Primrec (fun _ : ℕ × ℕ => cNot (cEq (cVar 1) cZero)) :=
    primrec_cNot.comp (primrec_cEq.comp hc1 (Primrec.const cZero))
  have hu2 : Primrec (fun _ : ℕ × ℕ => cIsUnit 3 (cVar 2)) :=
    primrec_cIsUnit.comp (Primrec.const 3) hc2
  have hterm : Primrec₂ (fun ℓ i : ℕ =>
      cEx (cInf (cNot (cEq (cVar 1) cZero))
        (cEx (cInf (cIsUnit 3 (cVar 2))
          (cEq (cVar 0) (cMul (cMul (cPow cT i) (cPow (cVar 1) ℓ)) (cVar 2))))))) :=
    (primrec_cEx.comp (primrec_cInf.comp hne1
      (primrec_cEx.comp (primrec_cInf.comp hu2
        (primrec_cEq.comp hc0
          (primrec_cMul.comp
            (primrec_cMul.comp (primrec_cPow.comp (Primrec.const cT) Primrec.snd)
              (primrec_cPow.comp hc1 Primrec.fst))
            hc2)))))).to₂
  have hdisj : Primrec (fun ℓ : ℕ =>
      ((List.range ℓ).map fun i =>
        cEx (cInf (cNot (cEq (cVar 1) cZero))
          (cEx (cInf (cIsUnit 3 (cVar 2))
            (cEq (cVar 0) (cMul (cMul (cPow cT i) (cPow (cVar 1) ℓ)) (cVar 2))))))).foldl cSup cBot) :=
    Primrec.list_foldl (Primrec.list_map Primrec.list_range hterm) (Primrec.const cBot)
      ((primrec_cSup.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)
  have hne0 : Primrec (fun _ : ℕ => cNot (cEq (cVar 0) cZero)) :=
    primrec_cNot.comp (primrec_cEq.comp (primrec_cVar.comp (Primrec.const 0)) (Primrec.const cZero))
  exact (primrec_cAlls.comp (Primrec.const 1) (primrec_cImp.comp hne0 hdisj)).of_eq
    fun ℓ => (enc_g2CosetSentence ℓ).symm

theorem primrec_enc_g2NonPowerSentence : Primrec (fun ℓ => encL1v (g2NonPowerSentence ℓ)) := by
  have hc0 : Primrec (fun _ : ℕ => cVar 0) := primrec_cVar.comp (Primrec.const 0)
  have hc1 : Primrec (fun _ : ℕ => cVar 1) := primrec_cVar.comp (Primrec.const 1)
  have hne0 : Primrec (fun _ : ℕ => cNot (cEq (cVar 0) cZero)) :=
    primrec_cNot.comp (primrec_cEq.comp hc0 (Primrec.const cZero))
  have hu1 : Primrec (fun _ : ℕ => cIsUnit 2 (cVar 1)) :=
    primrec_cIsUnit.comp (Primrec.const 2) hc1
  have h : Primrec (fun ℓ : ℕ =>
      cNot (cEx (cInf (cNot (cEq (cVar 0) cZero))
        (cEx (cInf (cIsUnit 2 (cVar 1))
          (cEq cT (cMul (cPow (cVar 0) ℓ) (cVar 1)))))))) :=
    primrec_cNot.comp (primrec_cEx.comp (primrec_cInf.comp hne0
      (primrec_cEx.comp (primrec_cInf.comp hu1
        (primrec_cEq.comp (Primrec.const cT)
          (primrec_cMul.comp (primrec_cPow.comp hc0 Primrec.id) hc1))))))
  exact h.of_eq fun ℓ => (enc_g2NonPowerSentence ℓ).symm

/-- **Unconditional Recursive Enumerability of `T₀` (`paper.tex` Prop 6.2, first sentence)**:
`theoryT0 p` is genuinely `IsRETheory encL1v` for every `p : ℕ`. -/
theorem T0_isRE (p : ℕ) : IsRETheory encL1v (theoryT0 p) := by
  have hfield : IsRETheory encL1v (Set.range L1vFieldAxiom.toSentence) := by
    let L : List L1v.Sentence :=
      [L1vFieldAxiom.addAssoc.toSentence, L1vFieldAxiom.zeroAdd.toSentence,
       L1vFieldAxiom.negAddCancel.toSentence, L1vFieldAxiom.mulAssoc.toSentence,
       L1vFieldAxiom.mulComm.toSentence, L1vFieldAxiom.oneMul.toSentence,
       L1vFieldAxiom.existsInv.toSentence, L1vFieldAxiom.leftDistrib.toSentence,
       L1vFieldAxiom.existsPairNE.toSentence]
    refine (isRETheory_of_list encL1v L).of_eq fun n => ?_
    constructor
    · rintro ⟨φ, rfl, hmem⟩
      refine ⟨φ, rfl, ?_⟩
      simp only [L, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    · rintro ⟨_, rfl, ax, rfl⟩
      refine ⟨ax.toSentence, rfl, ?_⟩
      cases ax <;> simp [L]
  have hval : IsRETheory encL1v (Set.range L1vValRingAxiom.toSentence) := by
    let L : List L1v.Sentence :=
      [L1vValRingAxiom.zeroMem.toSentence, L1vValRingAxiom.oneMem.toSentence,
       L1vValRingAxiom.negMem.toSentence, L1vValRingAxiom.addMem.toSentence,
       L1vValRingAxiom.mulMem.toSentence, L1vValRingAxiom.total.toSentence]
    refine (isRETheory_of_list encL1v L).of_eq fun n => ?_
    constructor
    · rintro ⟨φ, rfl, hmem⟩
      refine ⟨φ, rfl, ?_⟩
      simp only [L, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    · rintro ⟨_, rfl, ax, rfl⟩
      refine ⟨ax.toSentence, rfl, ?_⟩
      cases ax <;> simp [L]
  have hfin4 : IsRETheory encL1v
      ({charPSentence p, perfectSentence p, resFieldFpSentence p, tUniformizerSentence} : L1v.Theory) := by
    let L : List L1v.Sentence :=
      [charPSentence p, perfectSentence p, resFieldFpSentence p, tUniformizerSentence]
    refine (isRETheory_of_list encL1v L).of_eq fun n => ?_
    simp [L]
  have hhensel : IsRETheory encL1v { σ | ∃ n : ℕ, 1 ≤ n ∧ σ = henselSentence n } :=
    isRETheory_of_computable_enum encL1v (fun n : ℕ => 1 ≤ n)
      (Primrec.nat_le.comp (Primrec.const 1) Primrec.id).computablePred
      henselSentence primrec_enc_henselSentence.to_comp
  have hsol : IsRETheory encL1v { σ | ∃ (d : ℕ) (hd : 1 ≤ d), σ = solDefSentence d hd } := by
    let enum : ℕ → Option ℕ := fun d =>
      if 1 ≤ d then some (cAlls (d + 1) (cIff
        (cSol d ((List.range (d + 1)).map cVar))
        (cEx (cEq (((List.range (d + 1)).map fun i => cMul (cVar i) (cPow (cVar (d + 1)) i)).foldl cAdd cZero)
          cZero)))) else none
    have henum : Computable enum :=
      (Primrec.ite (Primrec.nat_le.comp (Primrec.const 1) Primrec.id)
        (Primrec.option_some.comp primrec_enc_solDefSentence) (Primrec.const none)).to_comp
    refine (rePred_of_computable_opt_range enum henum).of_eq fun n => ?_
    constructor
    · rintro ⟨d, hd_eq⟩
      simp only [enum] at hd_eq
      split_ifs at hd_eq with hd1
      injection hd_eq with hcode
      refine ⟨solDefSentence d hd1, ?_, d, hd1, rfl⟩
      rw [enc_solDefSentence d hd1, hcode]
    · rintro ⟨_, rfl, d, hd1, rfl⟩
      refine ⟨d, ?_⟩
      simp only [enum, hd1, ↓reduceIte]
      rw [enc_solDefSentence d hd1]
  have hg2_pred : ComputablePred (fun ℓ : ℕ => ℓ.Prime ∧ ℓ ≠ p) :=
    (PrimrecPred.and primrecPred_natPrime
      (PrimrecPred.not (Primrec.eq.comp Primrec.id (Primrec.const p)))).computablePred
  have hg2_coset : IsRETheory encL1v
      { σ | ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ p ∧ σ = g2CosetSentence ℓ } := by
    refine (isRETheory_of_computable_enum encL1v (fun ℓ : ℕ => ℓ.Prime ∧ ℓ ≠ p) hg2_pred
      g2CosetSentence primrec_enc_g2CosetSentence.to_comp).of_eq fun n => ?_
    simp [and_assoc]
  have hg2_nonpow : IsRETheory encL1v
      { σ | ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ p ∧ σ = g2NonPowerSentence ℓ } := by
    refine (isRETheory_of_computable_enum encL1v (fun ℓ : ℕ => ℓ.Prime ∧ ℓ ≠ p) hg2_pred
      g2NonPowerSentence primrec_enc_g2NonPowerSentence.to_comp).of_eq fun n => ?_
    simp [and_assoc]
  have hg2 : IsRETheory encL1v
      { σ | ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ p ∧ (σ = g2CosetSentence ℓ ∨ σ = g2NonPowerSentence ℓ) } := by
    refine (isRETheory_union encL1v hg2_coset hg2_nonpow).of_eq fun n => ?_
    constructor
    · rintro ⟨φ, rfl, ⟨ℓ, hpℓ, hne, rfl⟩ | ⟨ℓ, hpℓ, hne, rfl⟩⟩
      · exact ⟨_, rfl, ℓ, hpℓ, hne, Or.inl rfl⟩
      · exact ⟨_, rfl, ℓ, hpℓ, hne, Or.inr rfl⟩
    · rintro ⟨φ, rfl, ℓ, hpℓ, hne, rfl | rfl⟩
      · exact ⟨_, rfl, Or.inl ⟨ℓ, hpℓ, hne, rfl⟩⟩
      · exact ⟨_, rfl, Or.inr ⟨ℓ, hpℓ, hne, rfl⟩⟩
  unfold theoryT0
  exact isRETheory_union encL1v
    (isRETheory_union encL1v
      (isRETheory_union encL1v
        (isRETheory_union encL1v
          (isRETheory_union encL1v hfield hval) hfin4) hhensel) hsol) hg2

end T0IsRE

/-! ### Part 4D: Unconditional Hensel-Newton Root Counting & Recursive Enumerability of `(G3)` -/

section G3IsRE

private lemma primrec_natMax : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  (Primrec.ite Primrec.nat_le Primrec.snd Primrec.fst).to₂.of_eq fun a b => by
    by_cases h : a ≤ b
    · simp [h]
    · simp [h, max_eq_left (Nat.le_of_not_le h)]

private lemma primrec_natPow : Primrec₂ (· ^ · : ℕ → ℕ → ℕ) :=
  (Primrec.nat_rec (Primrec.const 1)
    ((Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂)).of_eq fun a n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg (· * a) ih).trans (pow_succ a n).symm

private lemma mem_of_mem_dropWhile {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.dropWhile p) : x ∈ l := by
  rw [← List.takeWhile_append_dropWhile (p := p) (l := l)]
  exact List.mem_append_right _ hx

private lemma mem_takeWhile_imp {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.takeWhile_cons] at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hxt
      · assumption
      · exact ih hxt
    · simp at hx

private lemma list_sum_map_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Finset.sum_range_succ]

/-- Decode a coefficient list `l : List ℕ` into `Polynomial (ZMod p)` (`∑ l[i] * t^i`). -/
def decodePolyFp (p : ℕ) : List ℕ → Polynomial (ZMod p)
  | [] => 0
  | a :: r => Polynomial.C (a : ZMod p) + Polynomial.X * decodePolyFp p r

theorem coeff_decodePolyFp (p : ℕ) (l : List ℕ) (i : ℕ) :
    (decodePolyFp p l).coeff i = ((l.getD i 0 : ℕ) : ZMod p) := by
  induction l generalizing i with
  | nil => simp [decodePolyFp]
  | cons a r ih =>
    cases i with
    | zero => simp [decodePolyFp]
    | succ i => simp [decodePolyFp, ih]

/-- Decode a nested list `L : List (List ℕ)` into `Polynomial (Polynomial (ZMod p))`. -/
def decodeBivarFp (p : ℕ) : List (List ℕ) → Polynomial (Polynomial (ZMod p))
  | [] => 0
  | c :: r => Polynomial.C (decodePolyFp p c) + Polynomial.X * decodeBivarFp p r

theorem coeff_decodeBivarFp (p : ℕ) (L : List (List ℕ)) (i : ℕ) :
    (decodeBivarFp p L).coeff i = decodePolyFp p (L.getD i []) := by
  induction L generalizing i with
  | nil => simp [decodeBivarFp, decodePolyFp]
  | cons c r ih =>
    cases i with
    | zero => simp [decodeBivarFp]
    | succ i => simp [decodeBivarFp, ih]

/-- Canonical list encoding of `f ∈ 𝔽_p[t]` (`decodePolyFp p (encodePolyFp p f) = f`). -/
def encodePolyFp (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) : List ℕ :=
  if f = 0 then [] else List.ofFn fun i : Fin (f.natDegree + 1) => (f.coeff i.val).val

theorem decodePolyFp_encodePolyFp (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) :
    decodePolyFp p (encodePolyFp p f) = f := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  change (decodePolyFp p (encodePolyFp p f)).coeff i = f.coeff i
  rw [coeff_decodePolyFp]
  unfold encodePolyFp
  by_cases hf : f = 0
  · simp [hf]
  · simp only [hf, ↓reduceIte]
    by_cases hi : i < f.natDegree + 1
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
        Option.getD_some, ZMod.natCast_zmod_val]
    · have hlt : f.natDegree < i := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
        Option.getD_none, Nat.cast_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

/-- Canonical nested list encoding of `Q ∈ 𝔽_p[t][X]`. -/
def encodeBivarFp (p : ℕ) [Fact p.Prime] (Q : Polynomial (Polynomial (ZMod p))) : List (List ℕ) :=
  if Q = 0 then [] else List.ofFn fun i : Fin (Q.natDegree + 1) => encodePolyFp p (Q.coeff i.val)

theorem decodeBivarFp_encodeBivarFp (p : ℕ) [Fact p.Prime]
    (Q : Polynomial (Polynomial (ZMod p))) :
    decodeBivarFp p (encodeBivarFp p Q) = Q := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  change (decodeBivarFp p (encodeBivarFp p Q)).coeff i = Q.coeff i
  rw [coeff_decodeBivarFp]
  unfold encodeBivarFp
  by_cases hQ : Q = 0
  · simp [hQ, decodePolyFp]
  · simp only [hQ, ↓reduceIte]
    by_cases hi : i < Q.natDegree + 1
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
        Option.getD_some, decodePolyFp_encodePolyFp]
    · have hlt : Q.natDegree < i := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
        Option.getD_none, decodePolyFp, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

/-! #### Primitive-Recursive Polynomial Arithmetic on `List ℕ` and `List (List ℕ)` -/

def polyTrimL (p : ℕ) (a : List ℕ) : List ℕ :=
  ((a.map (· % p)).reverse.dropWhile (· == 0)).reverse

def bivarTrimL (p : ℕ) (A : List (List ℕ)) : List (List ℕ) :=
  ((A.map (polyTrimL p)).reverse.dropWhile (fun l => l.length == 0)).reverse

def polyAddL (p : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range (max a.length b.length)).map fun i => (a.getD i 0 + b.getD i 0) % p

def polyMulL (p : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range (a.length + b.length)).map fun i =>
    ((List.range (i + 1)).map fun j => a.getD j 0 * b.getD (i - j) 0).sum % p

def polyPowL (p : ℕ) (a : List ℕ) (n : ℕ) : List ℕ :=
  Nat.rec [1 % p] (fun _ acc => polyMulL p acc a) n

def polyEqL (p : ℕ) (a b : List ℕ) : Bool :=
  (List.range (max a.length b.length)).all fun i => a.getD i 0 % p == b.getD i 0 % p

def polyIsZeroL (p : ℕ) (a : List ℕ) : Bool :=
  a.all fun c => c % p == 0

def polyDivTPowL (p : ℕ) (k : ℕ) (a : List ℕ) : Bool :=
  (List.range k).all fun i => a.getD i 0 % p == 0

def polyOrdT (p : ℕ) (a : List ℕ) : ℕ :=
  (a.takeWhile fun c => c % p == 0).length

def bivarAddL (p : ℕ) (A B : List (List ℕ)) : List (List ℕ) :=
  (List.range (max A.length B.length)).map fun i => polyAddL p (A.getD i []) (B.getD i [])

def bivarMulL (p : ℕ) (A B : List (List ℕ)) : List (List ℕ) :=
  (List.range (A.length + B.length)).map fun i =>
    (List.range (i + 1)).foldl
      (fun acc j => polyAddL p acc (polyMulL p (A.getD j []) (B.getD (i - j) []))) []

def bivarDerivL (p : ℕ) (A : List (List ℕ)) : List (List ℕ) :=
  (List.range A.length).map fun i => (A.getD (i + 1) []).map fun c => ((i + 1) * c) % p

def bivarEqL (p : ℕ) (A B : List (List ℕ)) : Bool :=
  (List.range (max A.length B.length)).all fun i => polyEqL p (A.getD i []) (B.getD i [])

def bivarEvalAtPolyL (p : ℕ) (A : List (List ℕ)) (x : List ℕ) : List ℕ :=
  A.foldr (fun c acc => polyAddL p c (polyMulL p x acc)) []

def monicizeL (p : ℕ) (Q : List (List ℕ)) : List (List ℕ) :=
  let Q' := bivarTrimL p Q
  if Q'.length ≤ 1 then Q'
  else
    let d := Q'.length - 1
    let cd := Q'.getD d []
    ((List.range d).map fun i => polyMulL p (Q'.getD i []) (polyPowL p cd (d - 1 - i))) ++
      [ [1 % p] ]

def intToPolyL (p : ℕ) (len m : ℕ) : List ℕ :=
  (List.range len).map fun i => (m / p ^ i) % p

def countHenselRootsL (p : ℕ) (P : List (List ℕ)) (k : ℕ) : ℕ :=
  ((List.range (p ^ (k + 1))).filter fun m0 =>
    (List.range (p ^ k)).any fun mext =>
      let a1 := intToPolyL p (k + 1) m0 ++ intToPolyL p k mext
      polyDivTPowL p (2 * k + 1) (bivarEvalAtPolyL p P a1) &&
        !(polyDivTPowL p (k + 1) (bivarEvalAtPolyL p (bivarDerivL p P) a1))).length

/-! #### Primrec Proofs for List-Polynomial Arithmetic & `cG3` -/

private lemma primrec_polyTrimL (p : ℕ) : Primrec (polyTrimL p) :=
  Primrec.list_reverse.comp <|
    (Primrec.list_dropWhile (Primrec.beq.comp Primrec.id (Primrec.const 0))).comp <|
      Primrec.list_reverse.comp <|
        Primrec.list_map Primrec.id
          ((Primrec.nat_mod.comp Primrec.snd (Primrec.const p)).to₂)

private lemma primrec_bivarTrimL (p : ℕ) : Primrec (bivarTrimL p) :=
  Primrec.list_reverse.comp <|
    (Primrec.list_dropWhile (Primrec.beq.comp Primrec.list_length (Primrec.const 0))).comp <|
      Primrec.list_reverse.comp <|
        Primrec.list_map Primrec.id ((primrec_polyTrimL p).comp Primrec.snd).to₂

private lemma primrec_polyAddL (p : ℕ) : Primrec₂ (polyAddL p) :=
  (Primrec.list_map
    (Primrec.list_range.comp (primrec_natMax.comp
      (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
    ((Primrec.nat_mod.comp
      (Primrec.nat_add.comp
        ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
      (Primrec.const p)).to₂)).to₂

private lemma primrec_polyMulL (p : ℕ) : Primrec₂ (polyMulL p) := by
  have hinner : Primrec₂ (fun (ab : List ℕ × List ℕ) (i : ℕ) =>
      ((List.range (i + 1)).map fun j => ab.1.getD j 0 * ab.2.getD (i - j) 0).sum % p) :=
    (Primrec.nat_mod.comp
      (Primrec.list_sum
        (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
          ((Primrec.nat_mul.comp
            ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
            ((Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂)))
      (Primrec.const p)).to₂
  exact (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_add.comp
      (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
    hinner).to₂

private lemma primrec_polyPowL (p : ℕ) : Primrec₂ (polyPowL p) :=
  Primrec.nat_rec (Primrec.const [1 % p])
    ((primrec_polyMulL p).comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂

private lemma primrec_polyEqL (p : ℕ) : Primrec₂ (polyEqL p) :=
  (Primrec.list_all
    (Primrec.list_range.comp (primrec_natMax.comp
      (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
    ((Primrec.beq.comp
      (Primrec.nat_mod.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.const p))
      (Primrec.nat_mod.comp ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const p))).to₂)).to₂

private lemma primrec_polyIsZeroL (p : ℕ) : Primrec (polyIsZeroL p) :=
  Primrec.list_all Primrec.id
    ((Primrec.beq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const p))
      (Primrec.const 0)).to₂)

private lemma primrec_polyDivTPowL (p : ℕ) : Primrec₂ (polyDivTPowL p) :=
  (Primrec.list_all (Primrec.list_range.comp Primrec.fst)
    ((Primrec.beq.comp
      (Primrec.nat_mod.comp ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const p))
      (Primrec.const 0)).to₂)).to₂

private lemma primrec_polyOrdT (p : ℕ) : Primrec (polyOrdT p) :=
  Primrec.list_length.comp <|
    Primrec.list_takeWhile (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const p))
      (Primrec.const 0))

private lemma primrec_bivarAddL (p : ℕ) : Primrec₂ (bivarAddL p) :=
  (Primrec.list_map
    (Primrec.list_range.comp (primrec_natMax.comp
      (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
    (((primrec_polyAddL p).comp
      ((Primrec.list_getD []).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD []).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂)).to₂

private lemma primrec_bivarMulL (p : ℕ) : Primrec₂ (bivarMulL p) := by
  have hstep : Primrec₂ (fun (z : (List (List ℕ) × List (List ℕ)) × ℕ) (accj : List ℕ × ℕ) =>
      polyAddL p accj.1 (polyMulL p (z.1.1.getD accj.2 []) (z.1.2.getD (z.2 - accj.2) []))) :=
    ((primrec_polyAddL p).comp (Primrec.fst.comp Primrec.snd)
      ((primrec_polyMulL p).comp
        ((Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd))
        ((Primrec.list_getD []).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst)
            (Primrec.snd.comp Primrec.snd))))).to₂
  have hinner : Primrec₂ (fun (AB : List (List ℕ) × List (List ℕ)) (i : ℕ) =>
      (List.range (i + 1)).foldl
        (fun acc j => polyAddL p acc (polyMulL p (AB.1.getD j []) (AB.2.getD (i - j) []))) []) :=
    (Primrec.list_foldl (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
      (Primrec.const []) hstep).to₂
  exact (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_add.comp
      (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
    hinner).to₂

private lemma primrec_bivarDerivL (p : ℕ) : Primrec (bivarDerivL p) :=
  Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
    ((Primrec.list_map
      ((Primrec.list_getD []).comp Primrec.fst (Primrec.succ.comp Primrec.snd))
      ((Primrec.nat_mod.comp
        (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
        (Primrec.const p)).to₂)).to₂)

private lemma primrec_bivarEqL (p : ℕ) : Primrec₂ (bivarEqL p) :=
  (Primrec.list_all
    (Primrec.list_range.comp (primrec_natMax.comp
      (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
    (((primrec_polyEqL p).comp
      ((Primrec.list_getD []).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD []).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂)).to₂

private lemma primrec_bivarEvalAtPolyL (p : ℕ) : Primrec₂ (bivarEvalAtPolyL p) :=
  (Primrec.list_foldr Primrec.fst (Primrec.const [])
    (((primrec_polyAddL p).comp (Primrec.fst.comp Primrec.snd)
      ((primrec_polyMulL p).comp (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd))).to₂)).to₂

private lemma primrec_monicizeL (p : ℕ) : Primrec (monicizeL p) := by
  have hQ' : Primrec (bivarTrimL p) := primrec_bivarTrimL p
  have hd : Primrec (fun Q => (bivarTrimL p Q).length - 1) :=
    Primrec.nat_sub.comp (Primrec.list_length.comp hQ') (Primrec.const 1)
  have hcd : Primrec (fun Q => (bivarTrimL p Q).getD ((bivarTrimL p Q).length - 1) []) :=
    (Primrec.list_getD []).comp hQ' hd
  have hbody : Primrec (fun Q =>
      ((List.range ((bivarTrimL p Q).length - 1)).map fun i =>
        polyMulL p ((bivarTrimL p Q).getD i [])
          (polyPowL p ((bivarTrimL p Q).getD ((bivarTrimL p Q).length - 1) [])
            (((bivarTrimL p Q).length - 1) - 1 - i))) ++ [ [1 % p] ]) :=
    Primrec.list_append.comp
      (Primrec.list_map (Primrec.list_range.comp hd)
        (((primrec_polyMulL p).comp
          ((Primrec.list_getD []).comp (hQ'.comp Primrec.fst) Primrec.snd)
          ((primrec_polyPowL p).comp (hcd.comp Primrec.fst)
            (Primrec.nat_sub.comp
              (Primrec.nat_sub.comp (hd.comp Primrec.fst) (Primrec.const 1)) Primrec.snd))).to₂))
      (Primrec.const [ [1 % p] ])
  exact Primrec.ite (Primrec.nat_le.comp (Primrec.list_length.comp hQ') (Primrec.const 1)) hQ' hbody

private lemma primrec_intToPolyL (p : ℕ) : Primrec₂ (intToPolyL p) :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    ((Primrec.nat_mod.comp
      (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
        (primrec_natPow.comp (Primrec.const p) Primrec.snd))
      (Primrec.const p)).to₂)).to₂

private lemma primrec_countHenselRootsL (p : ℕ) : Primrec₂ (countHenselRootsL p) := by
  have ha1 : Primrec (fun x : ((List (List ℕ) × ℕ) × ℕ) × ℕ =>
      intToPolyL p (x.1.1.2 + 1) x.1.2 ++ intToPolyL p x.1.1.2 x.2) :=
    Primrec.list_append.comp
      ((primrec_intToPolyL p).comp
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst))
      ((primrec_intToPolyL p).comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  have hcond : Primrec₂ (fun (z : (List (List ℕ) × ℕ) × ℕ) (mext : ℕ) =>
      let a1 := intToPolyL p (z.1.2 + 1) z.2 ++ intToPolyL p z.1.2 mext
      polyDivTPowL p (2 * z.1.2 + 1) (bivarEvalAtPolyL p z.1.1 a1) &&
        !(polyDivTPowL p (z.1.2 + 1) (bivarEvalAtPolyL p (bivarDerivL p z.1.1) a1))) :=
    (Primrec.and.comp
      ((primrec_polyDivTPowL p).comp
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
        ((primrec_bivarEvalAtPolyL p).comp
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) ha1))
      (Primrec.not.comp
        ((primrec_polyDivTPowL p).comp
          (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          ((primrec_bivarEvalAtPolyL p).comp
            ((primrec_bivarDerivL p).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) ha1)))).to₂
  have hgood : Primrec₂ (fun (Pk : List (List ℕ) × ℕ) (m0 : ℕ) =>
      (List.range (p ^ Pk.2)).any fun mext =>
        let a1 := intToPolyL p (Pk.2 + 1) m0 ++ intToPolyL p Pk.2 mext
        polyDivTPowL p (2 * Pk.2 + 1) (bivarEvalAtPolyL p Pk.1 a1) &&
          !(polyDivTPowL p (Pk.2 + 1) (bivarEvalAtPolyL p (bivarDerivL p Pk.1) a1))) :=
    (Primrec.list_any
      (Primrec.list_range.comp (primrec_natPow.comp (Primrec.const p)
        (Primrec.snd.comp Primrec.fst))) hcond).to₂
  have hrel : PrimrecRel (fun (m0 : ℕ) (Pk : List (List ℕ) × ℕ) =>
      ((List.range (p ^ Pk.2)).any fun mext =>
        let a1 := intToPolyL p (Pk.2 + 1) m0 ++ intToPolyL p Pk.2 mext
        polyDivTPowL p (2 * Pk.2 + 1) (bivarEvalAtPolyL p Pk.1 a1) &&
          !(polyDivTPowL p (Pk.2 + 1) (bivarEvalAtPolyL p (bivarDerivL p Pk.1) a1))) = true) :=
    Primrec.eq.comp (hgood.comp Primrec.snd Primrec.fst) (Primrec.const true)
  exact (Primrec.list_length.comp
    (hrel.listFilter.comp
      (Primrec.list_range.comp (primrec_natPow.comp (Primrec.const p)
        (Primrec.succ.comp Primrec.snd))) Primrec.id)).to₂

/-- Primitive-recursive code constructors for `polyFpT`, `bivarPolyFpT`, `disjPairsF`, `g3Sentence`. -/
private def cPolyFp (p : ℕ) (a : List ℕ) : ℕ :=
  let l := polyTrimL p a
  let n := max 1 l.length
  ((List.range n).map fun i => cMul (cNat (l.getD i 0)) (cPow cT i)).foldl cAdd cZero

private def cBivarPolyFp (p : ℕ) (A : List (List ℕ)) (y : ℕ) : ℕ :=
  let L := bivarTrimL p A
  let n := max 1 L.length
  ((List.range n).map fun i => cMul (cPolyFp p (L.getD i [])) (cPow y i)).foldl cAdd cZero

private def cDisjPairs : ℕ → ℕ
  | 0 => cBot
  | k + 1 => cSup (cDisjPairs k) (((List.range k).map fun i => cEq (cVar i) (cVar k)).foldl cSup cBot)

private def cG3 (p : ℕ) (A : List (List ℕ)) (r : ℕ) : ℕ :=
  cAlls (r + 1) (cImp
    (((List.range (r + 1)).map fun i => cEq (cBivarPolyFp p A (cVar i)) cZero).foldl cInf cTop)
    (cDisjPairs (r + 1)))

private lemma primrec_cPolyFp (p : ℕ) : Primrec (cPolyFp p) := by
  have hl : Primrec (polyTrimL p) := primrec_polyTrimL p
  have hn : Primrec (fun a => max 1 (polyTrimL p a).length) :=
    primrec_natMax.comp (Primrec.const 1) (Primrec.list_length.comp hl)
  exact Primrec.list_foldl
    (Primrec.list_map (Primrec.list_range.comp hn)
      ((primrec_cMul.comp
        (primrec_cNat.comp ((Primrec.list_getD 0).comp (hl.comp Primrec.fst) Primrec.snd))
        (primrec_cPow.comp (Primrec.const cT) Primrec.snd)).to₂))
    (Primrec.const cZero)
    ((primrec_cAdd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)

private lemma primrec_cBivarPolyFp (p : ℕ) : Primrec₂ (cBivarPolyFp p) := by
  have hL : Primrec (fun Ay : List (List ℕ) × ℕ => bivarTrimL p Ay.1) :=
    (primrec_bivarTrimL p).comp Primrec.fst
  have hn : Primrec (fun Ay : List (List ℕ) × ℕ => max 1 (bivarTrimL p Ay.1).length) :=
    primrec_natMax.comp (Primrec.const 1) (Primrec.list_length.comp hL)
  exact (Primrec.list_foldl
    (Primrec.list_map (Primrec.list_range.comp hn)
      ((primrec_cMul.comp
        ((primrec_cPolyFp p).comp ((Primrec.list_getD []).comp (hL.comp Primrec.fst) Primrec.snd))
        (primrec_cPow.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂))
    (Primrec.const cZero)
    ((primrec_cAdd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)).to₂

private lemma primrec_cDisjPairs : Primrec cDisjPairs := by
  have hstep : Primrec₂ (fun k IH : ℕ =>
      cSup IH (((List.range k).map fun i => cEq (cVar i) (cVar k)).foldl cSup cBot)) :=
    (primrec_cSup.comp Primrec.snd
      (Primrec.list_foldl
        (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
          ((primrec_cEq.comp (primrec_cVar.comp Primrec.snd)
            (primrec_cVar.comp (Primrec.fst.comp Primrec.fst))).to₂))
        (Primrec.const cBot)
        ((primrec_cSup.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂))).to₂
  exact (Primrec.nat_rec₁ cBot hstep).of_eq fun k => by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun x => cSup x _) ih

private lemma primrec_cG3 (p : ℕ) : Primrec₂ (cG3 p) := by
  have hconj : Primrec₂ (fun (A : List (List ℕ)) (r : ℕ) =>
      ((List.range (r + 1)).map fun i => cEq (cBivarPolyFp p A (cVar i)) cZero).foldl cInf cTop) :=
    (Primrec.list_foldl
      (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
        ((primrec_cEq.comp
          ((primrec_cBivarPolyFp p).comp (Primrec.fst.comp Primrec.fst)
            (primrec_cVar.comp Primrec.snd))
          (Primrec.const cZero)).to₂))
      (Primrec.const cTop)
      ((primrec_cInf.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)).to₂
  exact (primrec_cAlls.comp (Primrec.succ.comp Primrec.snd)
    (primrec_cImp.comp hconj (primrec_cDisjPairs.comp (Primrec.succ.comp Primrec.snd)))).to₂

/-! #### Algebraic Soundness of List-Polynomial Arithmetic & `cG3` -/

private lemma decodePolyFp_trimL (p : ℕ) [Fact p.Prime] (a : List ℕ) :
    decodePolyFp p (polyTrimL p a) = decodePolyFp p a := by
  have hsplit := (List.takeWhile_append_dropWhile (p := (· == 0)) (l := (a.map (· % p)).reverse)).symm
  set pref := (a.map (· % p)).reverse.takeWhile (· == 0)
  set rest := (a.map (· % p)).reverse.dropWhile (· == 0)
  have hmap_eq : a.map (· % p) = rest.reverse ++ pref.reverse := by
    have := congrArg List.reverse hsplit
    simpa [List.reverse_append] using this
  have hpref_zero : ∀ x ∈ pref.reverse, x = 0 := by
    intro x hx
    rw [List.mem_reverse] at hx
    exact beq_iff_eq.mp (mem_takeWhile_imp (p := (· == 0)) hx)
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [coeff_decodePolyFp, coeff_decodePolyFp]
  have htrim : polyTrimL p a = rest.reverse := rfl
  rw [htrim]
  have hmod : ((a.getD i 0 : ℕ) : ZMod p) = (((a.map (· % p)).getD i 0 : ℕ) : ZMod p) := by
    by_cases hi : i < a.length
    · simp [List.getD_eq_getElem?_getD, hi, ZMod.natCast_mod]
    · simp [List.getD_eq_getElem?_getD, hi]
  rw [hmod, hmap_eq]
  by_cases hi : i < rest.reverse.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  · have h1 : rest.reverse.getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    rw [h1]
    by_cases hi2 : i < (rest.reverse ++ pref.reverse).length
    · have hidx : i - rest.reverse.length < pref.reverse.length := by
        simp only [List.length_append] at hi2; omega
      have hget : (rest.reverse ++ pref.reverse).getD i 0 = pref.reverse[i - rest.reverse.length]'hidx := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hi),
          List.getElem?_eq_getElem hidx, Option.getD_some]
      rw [hget, hpref_zero _ (List.getElem_mem _)]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi2)]

private lemma polyTrimL_getD_lt (p : ℕ) [Fact p.Prime] (a : List ℕ) (i : ℕ) :
    (polyTrimL p a).getD i 0 < p := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  by_cases hi : i < (polyTrimL p a).length
  · have hmem : (polyTrimL p a)[i] ∈ polyTrimL p a := List.getElem_mem hi
    have hmem2 : (polyTrimL p a)[i] ∈ a.map (· % p) := by
      unfold polyTrimL at hmem
      rw [List.mem_reverse] at hmem
      have := mem_of_mem_dropWhile hmem
      rwa [List.mem_reverse] at this
    rcases List.mem_map.mp hmem2 with ⟨c, _, hc⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, ← hc]
    exact Nat.mod_lt c hp_pos
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), hp_pos]

private lemma polyTrimL_last_ne_zero (p : ℕ) (a : List ℕ) (hne : polyTrimL p a ≠ []) :
    (polyTrimL p a).getD ((polyTrimL p a).length - 1) 0 ≠ 0 := by
  set rest := (a.map (· % p)).reverse.dropWhile (· == 0)
  have hrest_ne : rest ≠ [] := fun h => hne (by simp [polyTrimL, rest, h])
  cases hrest : rest with
  | nil => exact absurd hrest hrest_ne
  | cons x xs =>
    have hx_ne : x ≠ 0 := by
      have hhd := List.head_dropWhile_not (p := (· == 0)) (l := (a.map (· % p)).reverse) hrest_ne
      simp only [rest, hrest, List.head_cons, beq_eq_false_iff_ne] at hhd
      exact hhd
    have hget : (polyTrimL p a).getD ((polyTrimL p a).length - 1) 0 = x := by
      change (rest.reverse).getD (rest.reverse.length - 1) 0 = x
      rw [hrest]
      simp [List.getD_eq_getElem?_getD, List.reverse_cons]
    rwa [hget]

private lemma polyTrimL_eq_nil_iff (p : ℕ) [Fact p.Prime] (a : List ℕ) :
    polyTrimL p a = [] ↔ decodePolyFp p a = 0 := by
  rw [← decodePolyFp_trimL p a]
  constructor
  · intro h; rw [h]; rfl
  · intro h0
    by_contra hne
    have hlast := polyTrimL_last_ne_zero p a hne
    have hlt := polyTrimL_getD_lt p a ((polyTrimL p a).length - 1)
    have hcoeff : (decodePolyFp p (polyTrimL p a)).coeff ((polyTrimL p a).length - 1) = 0 := by
      rw [h0, Polynomial.coeff_zero]
    rw [coeff_decodePolyFp] at hcoeff
    have hval := congrArg ZMod.val hcoeff
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hval
    exact hlast hval

private lemma polyTrimL_length_eq (p : ℕ) [Fact p.Prime] (a : List ℕ) (hne : decodePolyFp p a ≠ 0) :
    (polyTrimL p a).length = (decodePolyFp p a).natDegree + 1 := by
  have ht_ne : polyTrimL p a ≠ [] := fun h => hne ((polyTrimL_eq_nil_iff p a).mp h)
  have hpos : 0 < (polyTrimL p a).length := List.length_pos_of_ne_nil ht_ne
  rw [← decodePolyFp_trimL p a]
  have hle : (decodePolyFp p (polyTrimL p a)).natDegree ≤ (polyTrimL p a).length - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [coeff_decodePolyFp]
    have hge : (polyTrimL p a).length ≤ i := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
  have hge : (polyTrimL p a).length - 1 ≤ (decodePolyFp p (polyTrimL p a)).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_decodePolyFp]
    intro h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (polyTrimL_getD_lt p a _), ZMod.val_zero] at hval
    exact polyTrimL_last_ne_zero p a ht_ne hval
  omega

private lemma decodeBivarFp_trimL (p : ℕ) [Fact p.Prime] (A : List (List ℕ)) :
    decodeBivarFp p (bivarTrimL p A) = decodeBivarFp p A := by
  have hsplit := (List.takeWhile_append_dropWhile (p := fun l : List ℕ => l.length == 0)
    (l := (A.map (polyTrimL p)).reverse)).symm
  set pref := (A.map (polyTrimL p)).reverse.takeWhile (fun l : List ℕ => l.length == 0)
  set rest := (A.map (polyTrimL p)).reverse.dropWhile (fun l : List ℕ => l.length == 0)
  have hmap_eq : A.map (polyTrimL p) = rest.reverse ++ pref.reverse := by
    have := congrArg List.reverse hsplit
    simpa [List.reverse_append] using this
  have hpref_nil : ∀ l ∈ pref.reverse, l = [] := by
    intro l hl
    rw [List.mem_reverse] at hl
    exact List.eq_nil_of_length_eq_zero (beq_iff_eq.mp (mem_takeWhile_imp (p := fun l : List ℕ => l.length == 0) hl))
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [coeff_decodeBivarFp, coeff_decodeBivarFp]
  have htrim : bivarTrimL p A = rest.reverse := rfl
  rw [htrim]
  have htr : decodePolyFp p (A.getD i []) = decodePolyFp p ((A.map (polyTrimL p)).getD i []) := by
    by_cases hi : i < A.length
    · simp [List.getD_eq_getElem?_getD, hi, decodePolyFp_trimL]
    · simp [List.getD_eq_getElem?_getD, hi]
  rw [htr, hmap_eq]
  by_cases hi : i < rest.reverse.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  · have h1 : rest.reverse.getD i [] = [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    rw [h1]
    by_cases hi2 : i < (rest.reverse ++ pref.reverse).length
    · have hidx : i - rest.reverse.length < pref.reverse.length := by
        simp only [List.length_append] at hi2; omega
      have hget : (rest.reverse ++ pref.reverse).getD i [] = pref.reverse[i - rest.reverse.length]'hidx := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hi),
          List.getElem?_eq_getElem hidx, Option.getD_some]
      rw [hget, hpref_nil _ (List.getElem_mem _)]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi2)]

private lemma bivarTrimL_eq_nil_iff (p : ℕ) [Fact p.Prime] (A : List (List ℕ)) :
    bivarTrimL p A = [] ↔ decodeBivarFp p A = 0 := by
  rw [← decodeBivarFp_trimL p A]
  constructor
  · intro h; rw [h]; rfl
  · intro h0
    by_contra hne
    set rest := (A.map (polyTrimL p)).reverse.dropWhile (fun l : List ℕ => l.length == 0)
    have hrest_ne : rest ≠ [] := fun h => hne (by simp [bivarTrimL, rest, h])
    cases hrest : rest with
    | nil => exact absurd hrest hrest_ne
    | cons x xs =>
      have hhd := List.head_dropWhile_not (p := fun l : List ℕ => l.length == 0)
        (l := (A.map (polyTrimL p)).reverse) hrest_ne
      simp only [rest, hrest, List.head_cons, beq_eq_false_iff_ne] at hhd
      have hx_ne : x ≠ [] := fun h => hhd (by simp [h])
      have hx_mem : x ∈ A.map (polyTrimL p) := by
        have : x ∈ rest := by rw [hrest]; simp
        have := mem_of_mem_dropWhile this
        rwa [List.mem_reverse] at this
      rcases List.mem_map.mp hx_mem with ⟨c, _, rfl⟩
      have hget : (bivarTrimL p A).getD ((bivarTrimL p A).length - 1) [] = polyTrimL p c := by
        change (rest.reverse).getD (rest.reverse.length - 1) [] = polyTrimL p c
        rw [hrest]; simp [List.getD_eq_getElem?_getD, List.reverse_cons]
      have hcoeff : (decodeBivarFp p (bivarTrimL p A)).coeff ((bivarTrimL p A).length - 1) = 0 := by
        rw [h0, Polynomial.coeff_zero]
      rw [coeff_decodeBivarFp, hget, decodePolyFp_trimL] at hcoeff
      exact hx_ne ((polyTrimL_eq_nil_iff p c).mpr hcoeff)

private lemma bivarTrimL_length_eq (p : ℕ) [Fact p.Prime] (A : List (List ℕ))
    (hne : decodeBivarFp p A ≠ 0) :
    (bivarTrimL p A).length = (decodeBivarFp p A).natDegree + 1 := by
  have ht_ne : bivarTrimL p A ≠ [] := fun h => hne ((bivarTrimL_eq_nil_iff p A).mp h)
  have hpos : 0 < (bivarTrimL p A).length := List.length_pos_of_ne_nil ht_ne
  rw [← decodeBivarFp_trimL p A]
  have hle : (decodeBivarFp p (bivarTrimL p A)).natDegree ≤ (bivarTrimL p A).length - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [coeff_decodeBivarFp]
    have hge : (bivarTrimL p A).length ≤ i := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, decodePolyFp]
  have hge : (bivarTrimL p A).length - 1 ≤ (decodeBivarFp p (bivarTrimL p A)).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_decodeBivarFp]
    set rest := (A.map (polyTrimL p)).reverse.dropWhile (fun l : List ℕ => l.length == 0)
    have hrest_ne : rest ≠ [] := fun h => ht_ne (by simp [bivarTrimL, rest, h])
    cases hrest : rest with
    | nil => exact absurd hrest hrest_ne
    | cons x xs =>
      have hhd := List.head_dropWhile_not (p := fun l : List ℕ => l.length == 0)
        (l := (A.map (polyTrimL p)).reverse) hrest_ne
      simp only [rest, hrest, List.head_cons, beq_eq_false_iff_ne] at hhd
      have hx_ne : x ≠ [] := fun h => hhd (by simp [h])
      have hx_mem : x ∈ A.map (polyTrimL p) := by
        have : x ∈ rest := by rw [hrest]; simp
        have := mem_of_mem_dropWhile this
        rwa [List.mem_reverse] at this
      rcases List.mem_map.mp hx_mem with ⟨c, _, rfl⟩
      have hget : (bivarTrimL p A).getD ((bivarTrimL p A).length - 1) [] = polyTrimL p c := by
        change (rest.reverse).getD (rest.reverse.length - 1) [] = polyTrimL p c
        rw [hrest]; simp [List.getD_eq_getElem?_getD, List.reverse_cons]
      rw [hget, decodePolyFp_trimL]
      exact fun h0 => hx_ne ((polyTrimL_eq_nil_iff p c).mpr h0)
  omega

private lemma cPolyFp_eq (p : ℕ) [Fact p.Prime] {n : ℕ} (a : List ℕ) :
    cPolyFp p a = encL1vTerm (n := n) (polyFpT p (decodePolyFp p a)) := by
  unfold cPolyFp polyFpT
  dsimp only
  rw [enc_sumT]
  have hlen : max 1 (polyTrimL p a).length = (decodePolyFp p a).natDegree + 1 := by
    by_cases h0 : decodePolyFp p a = 0
    · rw [(polyTrimL_eq_nil_iff p a).mpr h0, h0]; simp
    · rw [polyTrimL_length_eq p a h0]; omega
  rw [hlen, list_ofFn_eq_map_range _ (fun i => encL1vTerm (n := n)
    (mulT (natT ((decodePolyFp p a).coeff i).val) (powT tT i)))]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [enc_mulT, enc_natT, enc_powT, enc_tT, ← decodePolyFp_trimL p a, coeff_decodePolyFp,
    ZMod.val_natCast, Nat.mod_eq_of_lt (polyTrimL_getD_lt p a i)]

private lemma cBivarPolyFp_eq (p : ℕ) [Fact p.Prime] {n : ℕ} (A : List (List ℕ))
    (y : L1v.Term (Empty ⊕ Fin n)) :
    cBivarPolyFp p A (encL1vTerm y) = encL1vTerm (bivarPolyFpT p (decodeBivarFp p A) y) := by
  unfold cBivarPolyFp bivarPolyFpT
  dsimp only
  rw [enc_sumT]
  have hlen : max 1 (bivarTrimL p A).length = (decodeBivarFp p A).natDegree + 1 := by
    by_cases h0 : decodeBivarFp p A = 0
    · rw [(bivarTrimL_eq_nil_iff p A).mpr h0, h0]; simp
    · rw [bivarTrimL_length_eq p A h0]; omega
  rw [hlen, list_ofFn_eq_map_range _ (fun i => encL1vTerm
    (mulT (polyFpT p ((decodeBivarFp p A).coeff i)) (powT y i)))]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [enc_mulT, enc_powT, cPolyFp_eq p (n := n), ← decodeBivarFp_trimL p A, coeff_decodeBivarFp]

private lemma cDisjPairs_eq (k : ℕ) :
    ∀ {n : ℕ} (h : k ≤ n),
      cDisjPairs k = encL1vBForm (n := n) (disjPairsF fun (i j : Fin k) =>
        (&(Fin.castLE h i) : L1v.Term (Empty ⊕ Fin n)) =' &(Fin.castLE h j)) := by
  induction k with
  | zero => intro n _; exact enc_bot.symm
  | succ k ih =>
    intro n h
    change cSup (cDisjPairs k) (((List.range k).map fun i => cEq (cVar i) (cVar k)).foldl cSup cBot) = _
    rw [disjPairsF, enc_supF, enc_disjF]
    congr 1
    · exact ih (Nat.le_of_succ_le h)
    · rw [← list_ofFn_eq_map_range k (fun i => cEq (cVar i) (cVar k))]
      congr 2
      funext i
      simp only [enc_eqF, enc_bdVar, Fin.val_castLE, Fin.val_castSucc, Fin.val_last]

private lemma cG3_eq (p : ℕ) [Fact p.Prime] (A : List (List ℕ)) (r : ℕ) :
    cG3 p A r = encL1v (g3Sentence p (decodeBivarFp p A) r) := by
  unfold cG3 g3Sentence
  rw [enc_alls, enc_impF, enc_conjF]
  congr 2
  · rw [← list_ofFn_eq_map_range (r + 1) (fun i => cEq (cBivarPolyFp p A (cVar i)) cZero)]
    congr 2
    funext i
    simp only [enc_eqF, enc_zeroT, ← cBivarPolyFp_eq p A, enc_bdVar]
  · exact cDisjPairs_eq (r + 1) le_rfl

private lemma decodePolyFp_add (p : ℕ) [Fact p.Prime] (a b : List ℕ) :
    decodePolyFp p (polyAddL p a b) = decodePolyFp p a + decodePolyFp p b := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [Polynomial.coeff_add, coeff_decodePolyFp, coeff_decodePolyFp, coeff_decodePolyFp]
  unfold polyAddL
  by_cases hi : i < max a.length b.length
  · simp [List.getD_eq_getElem?_getD, hi, ZMod.natCast_mod]
  · have ha : a.length ≤ i := le_trans (le_max_left _ _) (Nat.le_of_not_lt hi)
    have hb : b.length ≤ i := le_trans (le_max_right _ _) (Nat.le_of_not_lt hi)
    simp [List.getD_eq_getElem?_getD, hi, List.getElem?_eq_none ha, List.getElem?_eq_none hb]

private lemma decodePolyFp_mul (p : ℕ) [Fact p.Prime] (a b : List ℕ) :
    decodePolyFp p (polyMulL p a b) = decodePolyFp p a * decodePolyFp p b := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => (decodePolyFp p a).coeff j * (decodePolyFp p b).coeff k),
    coeff_decodePolyFp]
  simp only [coeff_decodePolyFp]
  unfold polyMulL
  by_cases hi : i < a.length + b.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, ZMod.natCast_mod]
    rw [list_sum_map_range]
    push_cast
    rfl
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (show (List.range (a.length + b.length)).length ≤ i by simp; omega),
      Option.map_none, Option.getD_none, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hja : j < a.length
    · have hjb : b.length ≤ i - j := by omega
      simp [List.getElem?_eq_none hjb]
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt hja)]

private lemma decodePolyFp_pow (p : ℕ) [Fact p.Prime] (a : List ℕ) (n : ℕ) :
    decodePolyFp p (polyPowL p a n) = (decodePolyFp p a) ^ n := by
  induction n with
  | zero =>
    simp [polyPowL, decodePolyFp, ZMod.natCast_mod]
  | succ n ih =>
    change decodePolyFp p (polyMulL p (polyPowL p a n) a) = _
    rw [decodePolyFp_mul, ih, pow_succ]

private lemma polyEqL_iff (p : ℕ) [Fact p.Prime] (a b : List ℕ) :
    polyEqL p a b = true ↔ decodePolyFp p a = decodePolyFp p b := by
  unfold polyEqL
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
    rw [coeff_decodePolyFp, coeff_decodePolyFp]
    by_cases hi : i < max a.length b.length
    · rw [← ZMod.natCast_mod (a.getD i 0), ← ZMod.natCast_mod (b.getD i 0), h i hi]
    · have ha : a.length ≤ i := le_trans (le_max_left _ _) (Nat.le_of_not_lt hi)
      have hb : b.length ≤ i := le_trans (le_max_right _ _) (Nat.le_of_not_lt hi)
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none ha, List.getElem?_eq_none hb]
  · intro heq i _
    have hc := congrArg (fun f : Polynomial (ZMod p) => f.coeff i) heq
    rw [coeff_decodePolyFp, coeff_decodePolyFp] at hc
    have hv := congrArg ZMod.val hc
    simpa [ZMod.val_natCast] using hv

private lemma polyIsZeroL_iff (p : ℕ) [Fact p.Prime] (a : List ℕ) :
    polyIsZeroL p a = true ↔ decodePolyFp p a = 0 := by
  unfold polyIsZeroL
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
    change (decodePolyFp p a).coeff i = 0
    rw [coeff_decodePolyFp]
    by_cases hi : i < a.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        ← ZMod.natCast_mod, h _ (List.getElem_mem hi), Nat.cast_zero]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
  · intro h0 c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hcoeff : (decodePolyFp p a).coeff i = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [coeff_decodePolyFp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] at hcoeff
    have hv := congrArg ZMod.val hcoeff
    simpa [ZMod.val_natCast] using hv

private lemma polyDivTPowL_iff (p : ℕ) [Fact p.Prime] (k : ℕ) (a : List ℕ) :
    polyDivTPowL p k a = true ↔ ∀ i < k, (decodePolyFp p a).coeff i = 0 := by
  unfold polyDivTPowL
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq, coeff_decodePolyFp]
  constructor
  · intro h i hi
    rw [← ZMod.natCast_mod, h i hi, Nat.cast_zero]
  · intro h i hi
    have hv := congrArg ZMod.val (h i hi)
    simpa [ZMod.val_natCast] using hv

private lemma polyOrdT_spec (p : ℕ) [Fact p.Prime] (a : List ℕ) (hne : decodePolyFp p a ≠ 0) :
    (∀ i < polyOrdT p a, (decodePolyFp p a).coeff i = 0) ∧
    (decodePolyFp p a).coeff (polyOrdT p a) ≠ 0 := by
  set k := polyOrdT p a
  have hsplit := (List.takeWhile_append_dropWhile (p := fun c : ℕ => c % p == 0) (l := a)).symm
  set pref := a.takeWhile (fun c : ℕ => c % p == 0)
  set rest := a.dropWhile (fun c : ℕ => c % p == 0)
  have hrest_ne : rest ≠ [] := by
    intro h0
    apply hne
    rw [← polyIsZeroL_iff]
    unfold polyIsZeroL
    rw [List.all_eq_true]
    intro c hc
    have hc' : c ∈ pref := by rw [hsplit, h0, List.append_nil] at hc; exact hc
    exact mem_takeWhile_imp (p := fun c : ℕ => c % p == 0) hc'
  constructor
  · intro i hi
    rw [coeff_decodePolyFp, hsplit]
    have hi' : i < pref.length := hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi',
      List.getElem?_eq_getElem hi', Option.getD_some, ← ZMod.natCast_mod]
    have hmod : pref[i] % p = 0 :=
      beq_iff_eq.mp (mem_takeWhile_imp (p := fun c : ℕ => c % p == 0) (List.getElem_mem hi'))
    rw [hmod, Nat.cast_zero]
  · cases hrest : rest with
    | nil => exact absurd hrest hrest_ne
    | cons x xs =>
      have hhd := List.head_dropWhile_not (p := fun c : ℕ => c % p == 0) (l := a) hrest_ne
      simp only [rest, hrest, List.head_cons, beq_eq_false_iff_ne] at hhd
      rw [coeff_decodePolyFp, hsplit]
      have hget : (pref ++ rest).getD k 0 = x := by
        rw [show k = pref.length from rfl, hrest, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (le_refl pref.length)]
        simp
      rw [hget]
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_zero] at hv
      exact hhd hv

private lemma decodeBivarFp_add (p : ℕ) [Fact p.Prime] (A B : List (List ℕ)) :
    decodeBivarFp p (bivarAddL p A B) = decodeBivarFp p A + decodeBivarFp p B := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [Polynomial.coeff_add, coeff_decodeBivarFp, coeff_decodeBivarFp, coeff_decodeBivarFp]
  unfold bivarAddL
  by_cases hi : i < max A.length B.length
  · simp [List.getD_eq_getElem?_getD, hi, decodePolyFp_add]
  · have hA : A.length ≤ i := le_trans (le_max_left _ _) (Nat.le_of_not_lt hi)
    have hB : B.length ≤ i := le_trans (le_max_right _ _) (Nat.le_of_not_lt hi)
    simp [List.getD_eq_getElem?_getD, hi, List.getElem?_eq_none hA, List.getElem?_eq_none hB,
      decodePolyFp]

private lemma decodePolyFp_foldl_add (p : ℕ) [Fact p.Prime] {α : Type*} (f : α → List ℕ)
    (l : List α) (init : List ℕ) :
    decodePolyFp p (l.foldl (fun acc x => polyAddL p acc (f x)) init) =
      decodePolyFp p init + (l.map fun x => decodePolyFp p (f x)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, decodePolyFp_add, add_assoc]

private lemma decodeBivarFp_mul (p : ℕ) [Fact p.Prime] (A B : List (List ℕ)) :
    decodeBivarFp p (bivarMulL p A B) = decodeBivarFp p A * decodeBivarFp p B := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => (decodeBivarFp p A).coeff j * (decodeBivarFp p B).coeff k), coeff_decodeBivarFp]
  simp only [coeff_decodeBivarFp]
  unfold bivarMulL
  by_cases hi : i < A.length + B.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, decodePolyFp_foldl_add, decodePolyFp, zero_add]
    rw [list_sum_map_range]
    refine Finset.sum_congr rfl fun j _ => decodePolyFp_mul p _ _
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (show (List.range (A.length + B.length)).length ≤ i by simp; omega),
      Option.map_none, Option.getD_none, decodePolyFp]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjA : j < A.length
    · have hjB : B.length ≤ i - j := by omega
      simp [List.getElem?_eq_none hjB, decodePolyFp]
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt hjA), decodePolyFp]

private lemma decodeBivarFp_deriv (p : ℕ) [Fact p.Prime] (A : List (List ℕ)) :
    decodeBivarFp p (bivarDerivL p A) = (decodeBivarFp p A).derivative := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [Polynomial.coeff_derivative, coeff_decodeBivarFp, coeff_decodeBivarFp]
  unfold bivarDerivL
  by_cases hi : i < A.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
    rw [show ((i : Polynomial (ZMod p)) + 1) = Polynomial.C ((i + 1 : ℕ) : ZMod p) by simp,
      Polynomial.coeff_mul_C, coeff_decodePolyFp, coeff_decodePolyFp,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (A[i + 1]?.getD [])[j]? with
    | none => simp
    | some c => simp [ZMod.natCast_mod, mul_comm]
  · have hi1 : A.length ≤ i + 1 := by omega
    simp [List.getD_eq_getElem?_getD, hi, List.getElem?_eq_none hi1, decodePolyFp]

private lemma bivarEqL_iff (p : ℕ) [Fact p.Prime] (A B : List (List ℕ)) :
    bivarEqL p A B = true ↔ decodeBivarFp p A = decodeBivarFp p B := by
  unfold bivarEqL
  simp only [List.all_eq_true, List.mem_range, polyEqL_iff]
  constructor
  · intro h
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
    rw [coeff_decodeBivarFp, coeff_decodeBivarFp]
    by_cases hi : i < max A.length B.length
    · exact h i hi
    · have hA : A.length ≤ i := le_trans (le_max_left _ _) (Nat.le_of_not_lt hi)
      have hB : B.length ≤ i := le_trans (le_max_right _ _) (Nat.le_of_not_lt hi)
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hA, List.getElem?_eq_none hB]
  · intro heq i _
    have hc := congrArg (fun f : Polynomial (Polynomial (ZMod p)) => f.coeff i) heq
    rwa [coeff_decodeBivarFp, coeff_decodeBivarFp] at hc

private lemma decodePolyFp_bivarEvalAtPolyL (p : ℕ) [Fact p.Prime] (A : List (List ℕ))
    (x : List ℕ) :
    decodePolyFp p (bivarEvalAtPolyL p A x) = (decodeBivarFp p A).eval (decodePolyFp p x) := by
  induction A with
  | nil => simp [bivarEvalAtPolyL, decodeBivarFp, decodePolyFp]
  | cons c r ih =>
    simp only [bivarEvalAtPolyL, List.foldr_cons, decodeBivarFp, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, decodePolyFp_add,
      decodePolyFp_mul]
    exact congrArg (fun q => decodePolyFp p c + decodePolyFp p x * q) ih

/-! #### Monicization, Bézout Separability Criterion, and Exact Hensel Root Counting -/

private lemma monicizeL_spec (p : ℕ) [Fact p.Prime] (QL : List (List ℕ))
    (hdeg : 1 ≤ (decodeBivarFp p QL).natDegree) :
    let Q := decodeBivarFp p QL
    let P := decodeBivarFp p (monicizeL p QL)
    let d := Q.natDegree
    let cd := Q.leadingCoeff
    P.Monic ∧ P.natDegree = d ∧
    (∀ {K : Type} [CommRing K] (ι : Polynomial (ZMod p) →+* K) (x : K),
      (P.map ι).eval (ι cd * x) = (ι cd) ^ (d - 1) * (Q.map ι).eval x) := by
  set Q := decodeBivarFp p QL
  set Q' := bivarTrimL p QL
  have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hlen : Q'.length = Q.natDegree + 1 := bivarTrimL_length_eq p QL hQ_ne
  have hnotle : ¬ Q'.length ≤ 1 := by omega
  set d := Q.natDegree
  have hd_eq : Q'.length - 1 = d := by omega
  have hcd_eq : decodePolyFp p (Q'.getD d []) = Q.leadingCoeff := by
    rw [← coeff_decodeBivarFp, decodeBivarFp_trimL]
    rfl
  have hP_coeff : ∀ i : ℕ, (decodeBivarFp p (monicizeL p QL)).coeff i =
      if i < d then Q.coeff i * Q.leadingCoeff ^ (d - 1 - i)
      else if i = d then 1 else 0 := by
    intro i
    rw [coeff_decodeBivarFp]
    unfold monicizeL
    simp only [show bivarTrimL p QL = Q' from rfl, hnotle, ↓reduceIte, hd_eq]
    by_cases hi : i < d
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hi]),
        List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some,
        decodePolyFp_mul, decodePolyFp_pow, hcd_eq, ← coeff_decodeBivarFp, decodeBivarFp_trimL,
        ite_eq_left hi]
    · rw [ite_eq_right hi]
      by_cases hid : i = d
      · subst hid
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
          List.length_map, List.length_range, Nat.sub_self]
        simp [decodePolyFp, ZMod.natCast_mod]
      · have hgt : (d + 1) ≤ i := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
          Option.getD_none, decodePolyFp, ite_eq_right hid]
  have hP_eq : decodeBivarFp p (monicizeL p QL) =
      Polynomial.X ^ d + ∑ i ∈ Finset.range d,
        Polynomial.C (Q.coeff i * Q.leadingCoeff ^ (d - 1 - i)) * Polynomial.X ^ i := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
    rw [hP_coeff i, Polynomial.coeff_add, Polynomial.coeff_X_pow]
    have hsum : (∑ j ∈ Finset.range d,
        Polynomial.C (Q.coeff j * Q.leadingCoeff ^ (d - 1 - j)) * Polynomial.X ^ j).coeff i =
        if i < d then Q.coeff i * Q.leadingCoeff ^ (d - 1 - i) else 0 := by
      change (Polynomial.lcoeff _ i) _ = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      by_cases hi : i < d
      · rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_range.mpr hi) h
      · rw [ite_eq_right hi]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjlt : j < d := Finset.mem_range.mp hj
        exact ite_eq_right (by omega)
    rw [hsum]
    by_cases hi : i < d
    · simp [hi, show i ≠ d by omega]
    · simp [hi]
  have hP_monic : (decodeBivarFp p (monicizeL p QL)).Monic := by
    rw [hP_eq]
    refine (Polynomial.monic_X_pow d).add_of_left ?_
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast Finset.mem_range.mp hi
  have hP_deg : (decodeBivarFp p (monicizeL p QL)).natDegree = d := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hP_coeff d]; simp))
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [hP_coeff i, ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨hP_monic, hP_deg, fun ι x => ?_⟩
  rw [hP_eq, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
    eval₂_finset_sum_eq]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  simp only [map_mul, map_pow]
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, mul_add,
    Finset.mul_sum]
  have hlead : (ι Q.leadingCoeff * x) ^ d = ι Q.leadingCoeff ^ (d - 1) * (ι (Q.coeff d) * x ^ d) := by
    have hcoeff_d : Q.coeff d = Q.leadingCoeff := rfl
    rw [hcoeff_d, mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hdeg]
  rw [hlead, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hilt : i < d := Finset.mem_range.mp hi
  rw [mul_pow]
  have hexp : (d - 1 - i) + i = d - 1 := by omega
  calc ι (Q.coeff i) * ι Q.leadingCoeff ^ (d - 1 - i) * (ι Q.leadingCoeff ^ i * x ^ i)
      = ι (Q.coeff i) * (ι Q.leadingCoeff ^ (d - 1 - i) * ι Q.leadingCoeff ^ i) * x ^ i := by ring
    _ = ι (Q.coeff i) * ι Q.leadingCoeff ^ (d - 1) * x ^ i := by rw [← pow_add, hexp]
    _ = ι Q.leadingCoeff ^ (d - 1) * (ι (Q.coeff i) * x ^ i) := by ring

private lemma separable_ratFunc_iff_bezout (p : ℕ) [Fact p.Prime]
    (P : Polynomial (Polynomial (ZMod p))) :
    (P.map (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))).Separable ↔
      ∃ (u w : Polynomial (Polynomial (ZMod p))) (D : Polynomial (ZMod p)),
        D ≠ 0 ∧ u * P + w * P.derivative = Polynomial.C D := by
  let ι := algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
  constructor
  · intro hsep
    obtain ⟨u_r, w_r, huw⟩ := hsep
    let Du : Polynomial (ZMod p) := ∏ i ∈ u_r.support, (u_r.coeff i).denom
    let Dw : Polynomial (ZMod p) := ∏ i ∈ w_r.support, (w_r.coeff i).denom
    let D : Polynomial (ZMod p) := Du * Dw
    have hDu_ne : Du ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero _
    have hDw_ne : Dw ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero _
    have hD_ne : D ≠ 0 := mul_ne_zero hDu_ne hDw_ne
    have hlift_poly : ∀ (f : Polynomial (RatFunc (ZMod p))) (M : Polynomial (ZMod p)),
        (∀ i ∈ f.support, (f.coeff i).denom ∣ M) →
        ∃ g : Polynomial (Polynomial (ZMod p)), g.map ι = Polynomial.C (ι M) * f := by
      intro f M hM
      have hcoeff : ∀ i : ℕ, ∃ c : Polynomial (ZMod p), ι c = ι M * f.coeff i := by
        intro i
        by_cases hi : i ∈ f.support
        · obtain ⟨q, hq⟩ := hM i hi
          refine ⟨(f.coeff i).num * q, ?_⟩
          have hden_ne : ι (f.coeff i).denom ≠ 0 :=
            fun h0 => RatFunc.denom_ne_zero _ (hι_inj (by rwa [map_zero]))
          have hnd : f.coeff i = ι (f.coeff i).num / ι (f.coeff i).denom :=
            (RatFunc.num_div_denom (f.coeff i)).symm
          calc ι ((f.coeff i).num * q)
              = ι (f.coeff i).num * ι q := map_mul ι _ _
            _ = (ι (f.coeff i).denom * ι q) * (ι (f.coeff i).num / ι (f.coeff i).denom) := by
                field_simp [hden_ne]
            _ = ι M * f.coeff i := by rw [← map_mul, ← hq, ← hnd]
        · refine ⟨0, ?_⟩
          rw [Polynomial.notMem_support_iff.mp hi, mul_zero, map_zero]
      choose c hc using hcoeff
      let g : Polynomial (Polynomial (ZMod p)) :=
        ∑ i ∈ f.support, Polynomial.C (c i) * Polynomial.X ^ i
      refine ⟨g, ?_⟩
      refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      have hg_coeff : g.coeff i = if i ∈ f.support then c i else 0 := by
        change (Polynomial.lcoeff _ i) g = _
        rw [map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        by_cases hi : i ∈ f.support
        · rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact absurd hi h
        · rw [ite_eq_right hi]
          refine Finset.sum_eq_zero fun j hj => ite_eq_right fun (h : i = j) => hi (h ▸ hj)
      rw [hg_coeff]
      by_cases hi : i ∈ f.support
      · rw [ite_eq_left hi, hc i]
      · rw [ite_eq_right hi, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
    obtain ⟨u, hu⟩ := hlift_poly u_r D fun i hi =>
      dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hi) Dw
    obtain ⟨w, hw⟩ := hlift_poly w_r D fun i hi =>
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) Du
    refine ⟨u, w, D, hD_ne, ?_⟩
    apply Polynomial.map_injective ι hι_inj
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
      hu, hw, Polynomial.map_C]
    calc Polynomial.C (ι D) * u_r * P.map ι + Polynomial.C (ι D) * w_r * (P.map ι).derivative
        = Polynomial.C (ι D) * (u_r * P.map ι + w_r * (P.map ι).derivative) := by ring
      _ = Polynomial.C (ι D) * 1 := by rw [huw]
      _ = Polynomial.C (ι D) := mul_one _
  · rintro ⟨u, w, D, hD_ne, huw⟩
    have hιD_ne : ι D ≠ 0 := fun h0 => hD_ne (hι_inj (by rwa [map_zero]))
    refine ⟨Polynomial.C (ι D)⁻¹ * u.map ι, Polynomial.C (ι D)⁻¹ * w.map ι, ?_⟩
    have hmap := congrArg (Polynomial.map ι) huw
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hmap
    calc Polynomial.C (ι D)⁻¹ * u.map ι * P.map ι +
            Polynomial.C (ι D)⁻¹ * w.map ι * (P.map ι).derivative
        = Polynomial.C (ι D)⁻¹ * (u.map ι * P.map ι + w.map ι * (P.map ι).derivative) := by ring
      _ = Polynomial.C (ι D)⁻¹ * Polynomial.C (ι D) := by rw [Polynomial.derivative_map, hmap]
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hιD_ne, map_one]

private lemma monicize_separable_iff (p : ℕ) [Fact p.Prime] (QL : List (List ℕ))
    (hdeg : 1 ≤ (decodeBivarFp p QL).natDegree) :
    ((decodeBivarFp p QL).map (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))).Separable ↔
    ((decodeBivarFp p (monicizeL p QL)).map
      (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))).Separable := by
  let ι := algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
  set Q := decodeBivarFp p QL
  set P := decodeBivarFp p (monicizeL p QL)
  have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hcd_ne : ι Q.leadingCoeff ≠ 0 :=
    fun h0 => (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne) (hι_inj (by rwa [map_zero]))
  obtain ⟨_, _, heval⟩ := monicizeL_spec p QL hdeg
  -- Polynomial identity `(P.map ι).comp (C (ι cd) * X) = C (ι cd ^ (d - 1)) * Q.map ι`.
  have hcomp : (P.map ι).comp (Polynomial.C (ι Q.leadingCoeff) * Polynomial.X) =
      Polynomial.C (ι Q.leadingCoeff ^ (Q.natDegree - 1)) * Q.map ι := by
    let ψ := Polynomial.C.comp ι
    have h1 := heval ψ Polynomial.X
    have hL : ((P.map ι).comp (Polynomial.C (ι Q.leadingCoeff) * Polynomial.X)) =
        (P.map ψ).eval (ψ Q.leadingCoeff * Polynomial.X) := by
      rw [Polynomial.comp_eq_aeval, Polynomial.aeval_def, Polynomial.eval_map,
        Polynomial.eval₂_map]
      rfl
    have hR : Polynomial.C (ι Q.leadingCoeff ^ (Q.natDegree - 1)) * Q.map ι =
        ψ Q.leadingCoeff ^ (Q.natDegree - 1) * (Q.map ψ).eval Polynomial.X := by
      rw [Polynomial.eval_map]
      have hQX : Q.eval₂ ψ Polynomial.X = Q.map ι := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
        rw [Polynomial.eval₂_eq_sum_range, Polynomial.coeff_map]
        change (Polynomial.lcoeff _ i) _ = _
        rw [map_sum]
        simp only [Polynomial.lcoeff_apply, ψ, RingHom.comp_apply, Polynomial.coeff_C_mul_X_pow]
        by_cases hi : i < Q.natDegree + 1
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact absurd (Finset.mem_range.mpr hi) h
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
          refine Finset.sum_eq_zero fun j hj =>
            ite_eq_right (by have := Finset.mem_range.mp hj; omega)
      rw [hQX, show ψ Q.leadingCoeff ^ (Q.natDegree - 1) =
        Polynomial.C (ι Q.leadingCoeff ^ (Q.natDegree - 1)) by simp [ψ] ]
    rw [hL, hR]
    exact h1
  have hcomp_deriv : (P.map ι).derivative.comp (Polynomial.C (ι Q.leadingCoeff) * Polynomial.X) *
      Polynomial.C (ι Q.leadingCoeff) =
      Polynomial.C (ι Q.leadingCoeff ^ (Q.natDegree - 1)) * (Q.map ι).derivative := by
    have h := congrArg Polynomial.derivative hcomp
    rw [Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X, mul_one,
      Polynomial.derivative_C_mul] at h
    rw [mul_comm]
    exact h
  set c := ι Q.leadingCoeff
  have hc_pow_ne : c ^ (Q.natDegree - 1) ≠ 0 := pow_ne_zero _ hcd_ne
  constructor
  · rintro ⟨u, w, huw⟩
    -- Substitute `X ↦ C c⁻¹ * X` into `u * Q + w * Q' = 1`.
    let s : Polynomial (RatFunc (ZMod p)) := Polynomial.C c⁻¹ * Polynomial.X
    have hcomp_s : (Polynomial.C c * Polynomial.X).comp s = Polynomial.X := by
      simp [s, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
        ← Polynomial.C_mul, mul_inv_cancel₀ hcd_ne]
    have hQs : (Q.map ι).comp s = Polynomial.C (c ^ (Q.natDegree - 1))⁻¹ * P.map ι := by
      have h1 := congrArg (·.comp s) hcomp
      rw [Polynomial.comp_assoc, hcomp_s, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.C_comp] at h1
      calc (Q.map ι).comp s
          = Polynomial.C (c ^ (Q.natDegree - 1))⁻¹ *
              (Polynomial.C (c ^ (Q.natDegree - 1)) * (Q.map ι).comp s) := by
            rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc_pow_ne, map_one, one_mul]
        _ = Polynomial.C (c ^ (Q.natDegree - 1))⁻¹ * P.map ι := by rw [← h1]
    have hQ's : (Q.map ι).derivative.comp s =
        Polynomial.C (c ^ (Q.natDegree - 1))⁻¹ * Polynomial.C c * (P.map ι).derivative := by
      have h1 := congrArg (·.comp s) hcomp_deriv
      rw [Polynomial.mul_comp, Polynomial.comp_assoc, hcomp_s, Polynomial.comp_X,
        Polynomial.C_comp, Polynomial.mul_comp, Polynomial.C_comp] at h1
      calc (Q.map ι).derivative.comp s
          = Polynomial.C (c ^ (Q.natDegree - 1))⁻¹ *
              (Polynomial.C (c ^ (Q.natDegree - 1)) * (Q.map ι).derivative.comp s) := by
            rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc_pow_ne, map_one, one_mul]
        _ = Polynomial.C (c ^ (Q.natDegree - 1))⁻¹ * ((P.map ι).derivative * Polynomial.C c) := by
            rw [← h1]
        _ = Polynomial.C (c ^ (Q.natDegree - 1))⁻¹ * Polynomial.C c * (P.map ι).derivative := by ring
    refine ⟨u.comp s * Polynomial.C (c ^ (Q.natDegree - 1))⁻¹,
      w.comp s * Polynomial.C (c ^ (Q.natDegree - 1))⁻¹ * Polynomial.C c, ?_⟩
    have h1 := congrArg (·.comp s) huw
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.one_comp,
      hQs, hQ's] at h1
    linear_combination h1
  · rintro ⟨u, w, huw⟩
    let s : Polynomial (RatFunc (ZMod p)) := Polynomial.C c * Polynomial.X
    have h1 := congrArg (·.comp s) huw
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.one_comp, hcomp] at h1
    have hP's : (P.map ι).derivative.comp s =
        Polynomial.C c⁻¹ * Polynomial.C (c ^ (Q.natDegree - 1)) * (Q.map ι).derivative := by
      calc (P.map ι).derivative.comp s
          = Polynomial.C c⁻¹ * ((P.map ι).derivative.comp s * Polynomial.C c) := by
            rw [mul_comm _ (Polynomial.C c), ← mul_assoc, ← Polynomial.C_mul,
              inv_mul_cancel₀ hcd_ne, map_one, one_mul]
        _ = Polynomial.C c⁻¹ * (Polynomial.C (c ^ (Q.natDegree - 1)) * (Q.map ι).derivative) := by
            rw [hcomp_deriv]
        _ = Polynomial.C c⁻¹ * Polynomial.C (c ^ (Q.natDegree - 1)) * (Q.map ι).derivative := by ring
    rw [hP's] at h1
    refine ⟨u.comp s * Polynomial.C (c ^ (Q.natDegree - 1)),
      w.comp s * Polynomial.C c⁻¹ * Polynomial.C (c ^ (Q.natDegree - 1)), ?_⟩
    linear_combination h1

private lemma numRootsInLaurent_monicize (p : ℕ) [Fact p.Prime] (QL : List (List ℕ))
    (hdeg : 1 ≤ (decodeBivarFp p QL).natDegree) :
    numRootsInLaurent p (decodeBivarFp p QL) =
      numRootsInLaurent p (decodeBivarFp p (monicizeL p QL)) := by
  classical
  let ι := algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p))
  have hι_inj : Function.Injective ι := by
    have h1 : ι = (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))).comp
        (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) :=
      RingHom.ext fun x => (IsScalarTower.algebraMap_apply (Polynomial (ZMod p))
        (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) x)
    rw [h1]
    exact (RingHom.injective (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)))).comp
      (IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p)))
  set Q := decodeBivarFp p QL
  set P := decodeBivarFp p (monicizeL p QL)
  have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hcd_ne : ι Q.leadingCoeff ≠ 0 :=
    fun h0 => (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne) (hι_inj (by rwa [map_zero]))
  obtain ⟨hP_monic, _, heval⟩ := monicizeL_spec p QL hdeg
  have hQmap_ne : Q.map ι ≠ 0 := fun h0 => hQ_ne (Polynomial.map_injective ι hι_inj (by simpa using h0))
  have hPmap_ne : P.map ι ≠ 0 := (hP_monic.map ι).ne_zero
  unfold numRootsInLaurent
  refine Finset.card_bij (fun x _ => ι Q.leadingCoeff * x) ?_ ?_ ?_
  · intro x hx
    change x ∈ (Q.map ι).roots.toFinset at hx
    change ι Q.leadingCoeff * x ∈ (P.map ι).roots.toFinset
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hQmap_ne, Polynomial.mem_roots hPmap_ne,
      Polynomial.IsRoot] at hx ⊢
    rw [heval ι x, hx, mul_zero]
  · intro x₁ _ x₂ _ h
    exact mul_left_cancel₀ hcd_ne h
  · intro y hy
    change y ∈ (P.map ι).roots.toFinset at hy
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hPmap_ne, Polynomial.IsRoot] at hy
    refine ⟨(ι Q.leadingCoeff)⁻¹ * y, ?_, mul_inv_cancel_left₀ hcd_ne y⟩
    change (ι Q.leadingCoeff)⁻¹ * y ∈ (Q.map ι).roots.toFinset
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hQmap_ne, Polynomial.IsRoot]
    have h1 := heval ι ((ι Q.leadingCoeff)⁻¹ * y)
    rw [mul_inv_cancel_left₀ hcd_ne y, hy] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hcd_ne)

/-- Valuation of `f ∈ 𝔽_p[t]` inside `K_0 = 𝔽_p((t))` via `vK0 = (hahnVal p).comap (embKm p 0)`. -/
private lemma laurent_coeff_algebraMap_poly (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)) (n : ℤ) :
    (algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) f).coeff n =
      if 0 ≤ n then f.coeff n.toNat else 0 := by
  have h1 : algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) f =
      ((f : PowerSeries (ZMod p)) : LaurentSeries (ZMod p)) := rfl
  rw [h1]
  cases n with
  | ofNat k =>
    simp [PowerSeries.coeff_coe, Polynomial.coeff_coe]
  | negSucc k =>
    have hneg : ¬ (0 ≤ Int.negSucc k) := by omega
    rw [ite_eq_right hneg]
    change (HahnSeries.ofPowerSeries ℤ (ZMod p) (f : PowerSeries (ZMod p))).coeff (Int.negSucc k) = 0
    rw [HahnSeries.ofPowerSeries_apply]
    refine HahnSeries.embDomain_of_notMem_range ?_
    rintro ⟨m, hm⟩
    exact absurd hm (by simp)

private lemma val_laurent_le_exp_neg_iff (p : ℕ) [Fact p.Prime]
    (x : LaurentSeries (ZMod p)) (k : ℕ) :
    ((hahnVal p (embKm p 0 x) : ℝ) ≤ Real.exp (-(k : ℝ)) ∧
      hahnVal p (embKm p 0 x) ≤ 1) ↔
    ∀ n : ℤ, n < (k : ℤ) → x.coeff n = 0 := by
  constructor
  · rintro ⟨hle, hle1⟩ n hn
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hemb_ne : embKm p 0 x ≠ 0 := fun h0 => hx0 ((embKm p 0).injective (by simpa using h0))
      rw [hahnVal_apply_ne_zero p hemb_ne, Real.exp_le_exp, neg_le_neg_iff] at hle
      have hord_ge : (k : ℚ) ≤ (embKm p 0 x).order := by exact_mod_cast hle
      have hlt : (n : ℚ) < (embKm p 0 x).order := lt_of_lt_of_le (by exact_mod_cast hn) hord_ge
      have hc0 := HahnSeries.coeff_eq_zero_of_lt_order hlt
      have hsc := embKm_coeff_scale p 0 x n
      simp only [pow_zero, div_one] at hsc
      exact hsc.symm.trans hc0
  · intro hzero
    by_cases hx0 : x = 0
    · simp [hx0, (Real.exp_pos _).le]
    · have hemb_ne : embKm p 0 x ≠ 0 := fun h0 => hx0 ((embKm p 0).injective (by simpa using h0))
      have hord_ge : (k : ℚ) ≤ (embKm p 0 x).order := by
        by_contra hlt
        push Not at hlt
        have hmem := (HahnSeries.mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hemb_ne)
        have hord_c : (embKm p 0 x).coeff (embKm p 0 x).order ≠ 0 :=
          HahnSeries.coeff_order_eq_zero.not.mpr hemb_ne
        -- Since `embKm p 0 x` is supported on integers, its order is an integer `m < k`.
        have hin_range : (embKm p 0 x).order ∈ Set.range (scaleZToQ p 0) := by
          by_contra hnot
          exact hord_c (HahnSeries.embDomain_of_notMem_range hnot)
        obtain ⟨m, hm⟩ := hin_range
        have hm_eq : (m : ℚ) = (embKm p 0 x).order := by simpa [scaleZToQ] using hm
        have hm_lt : m < (k : ℤ) := by
          have : (m : ℚ) < (k : ℚ) := by rwa [hm_eq]
          exact_mod_cast this
        have hc := embKm_coeff_scale p 0 x m
        simp only [pow_zero, div_one, hm_eq] at hc
        rw [hzero m hm_lt] at hc
        exact hord_c hc
      refine ⟨?_, ?_⟩
      · rw [hahnVal_apply_ne_zero p hemb_ne, Real.exp_le_exp, neg_le_neg_iff]
        exact_mod_cast hord_ge
      · rw [hahnVal_le_one_iff]
        right
        exact le_trans (Nat.cast_nonneg k) hord_ge

/-- Base-`p` encoding & decoding of polynomials of degree `< len` over `ZMod p`. -/
private lemma intToPolyL_decode_bijection (p : ℕ) [Fact p.Prime] (len : ℕ) :
    (∀ m < p ^ len, ∀ i : ℕ,
      (decodePolyFp p (intToPolyL p len m)).coeff i =
        if i < len then (((m / p ^ i) % p : ℕ) : ZMod p) else 0) ∧
    (∀ f : Polynomial (ZMod p), (∀ i, len ≤ i → f.coeff i = 0) →
      ∃! m : ℕ, m < p ^ len ∧ decodePolyFp p (intToPolyL p len m) = f) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hcoeff : ∀ (m i : ℕ),
      (decodePolyFp p (intToPolyL p len m)).coeff i =
        if i < len then (((m / p ^ i) % p : ℕ) : ZMod p) else 0 := fun m i => by
    rw [coeff_decodePolyFp]
    unfold intToPolyL
    by_cases hi : i < len
    · simp [List.getD_eq_getElem?_getD, hi]
    · simp [List.getD_eq_getElem?_getD, hi]
  refine ⟨fun m _ i => hcoeff m i, fun f hf => ?_⟩
  let m0 : ℕ := ∑ i ∈ Finset.range len, (f.coeff i).val * p ^ i
  have hm0_lt : m0 < p ^ len := by
    have haux : ∀ (l : ℕ) (c : ℕ → ℕ), (∀ i < l, c i < p) →
        ∑ i ∈ Finset.range l, c i * p ^ i < p ^ l := by
      intro l c hc
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Finset.sum_range_succ, pow_succ']
        have h1 := ih (fun i hi => hc i (Nat.lt_succ_of_lt hi))
        have h2 : c l ≤ p - 1 := Nat.le_sub_one_of_lt (hc l (Nat.lt_succ_self l))
        calc (∑ i ∈ Finset.range l, c i * p ^ i) + c l * p ^ l
            < p ^ l + (p - 1) * p ^ l :=
              add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_right _ h2)
          _ = p * p ^ l := by
              have : 1 + (p - 1) = p := by omega
              calc p ^ l + (p - 1) * p ^ l = (1 + (p - 1)) * p ^ l := by ring
                _ = p * p ^ l := by rw [this]
    exact haux len (fun i => (f.coeff i).val) (fun i _ => ZMod.val_lt _)
  have hdigits : ∀ (l : ℕ) (c : ℕ → ℕ), (∀ i < l, c i < p) →
      ∀ j < l, ((∑ i ∈ Finset.range l, c i * p ^ i) / p ^ j) % p = c j := by
    intro l c hc
    induction l with
    | zero => intro j hj; omega
    | succ l ih =>
      intro j hj
      rw [Finset.sum_range_succ]
      by_cases hjl : j < l
      · have hdvd : p ^ (j + 1) ∣ p ^ l := Nat.pow_dvd_pow p (Nat.succ_le_of_lt hjl)
        have hdvd_j : p ^ j ∣ c l * p ^ l :=
          dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (Nat.le_of_lt hjl)) _
        rw [Nat.add_div_of_dvd_left hdvd_j]
        have hmod0 : (c l * p ^ l / p ^ j) % p = 0 := by
          obtain ⟨q, hq⟩ := hdvd
          have hmul : c l * p ^ l = p ^ j * (c l * (p * q)) := by
            rw [hq, pow_succ]; ring
          rw [hmul, Nat.mul_div_cancel_left _ (pow_pos hp_pos j)]
          have : p ∣ c l * (p * q) := ⟨c l * q, by ring⟩
          exact Nat.mod_eq_zero_of_dvd this
        rw [Nat.add_mod, hmod0, add_zero, Nat.mod_mod]
        exact ih (fun i hi => hc i (Nat.lt_succ_of_lt hi)) j hjl
      · have hjeq : j = l := by omega
        rw [hjeq]
        have hlt_l : ∑ i ∈ Finset.range l, c i * p ^ i < p ^ l := by
          have haux : ∀ (n : ℕ), (∀ i < n, c i < p) → ∑ i ∈ Finset.range n, c i * p ^ i < p ^ n := by
            intro n hn
            induction n with
            | zero => simp
            | succ n ih' =>
              rw [Finset.sum_range_succ, pow_succ']
              have h1 := ih' (fun i hi => hn i (Nat.lt_succ_of_lt hi))
              have h2 : c n ≤ p - 1 := Nat.le_sub_one_of_lt (hn n (Nat.lt_succ_self n))
              calc (∑ i ∈ Finset.range n, c i * p ^ i) + c n * p ^ n
                  < p ^ n + (p - 1) * p ^ n :=
                    add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_right _ h2)
                _ = p * p ^ n := by
                    have : 1 + (p - 1) = p := by omega
                    calc p ^ n + (p - 1) * p ^ n = (1 + (p - 1)) * p ^ n := by ring
                      _ = p * p ^ n := by rw [this]
          exact haux l (fun i hi => hc i (Nat.lt_succ_of_lt hi))
        rw [Nat.add_mul_div_right _ _ (pow_pos hp_pos l), Nat.div_eq_of_lt hlt_l, zero_add,
          Nat.mod_eq_of_lt (hc l (Nat.lt_succ_self l))]
  refine ⟨m0, ⟨hm0_lt, ?_⟩, fun m ⟨hm_lt, hm_eq⟩ => ?_⟩
  · refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
    change (decodePolyFp p (intToPolyL p len m0)).coeff i = f.coeff i
    rw [hcoeff m0 i]
    by_cases hi : i < len
    · rw [ite_eq_left hi, hdigits len (fun j => (f.coeff j).val) (fun j _ => ZMod.val_lt _) i hi,
        ZMod.natCast_zmod_val]
    · rw [ite_eq_right hi, hf i (Nat.le_of_not_lt hi)]
  · -- Uniqueness: `m` is uniquely determined by its base-`p` digits `< len`.
    have hreconst : ∀ (l m : ℕ), m < p ^ l →
        m = ∑ i ∈ Finset.range l, ((m / p ^ i) % p) * p ^ i := by
      intro l
      induction l with
      | zero => intro m hm; simp at hm; simp [hm]
      | succ l ih =>
        intro m hm
        rw [Finset.sum_range_succ']
        have hdiv_lt : m / p < p ^ l := by
          rw [pow_succ'] at hm
          exact Nat.div_lt_of_lt_mul hm
        have h1 := ih (m / p) hdiv_lt
        have h2 : ∑ k ∈ Finset.range l, ((m / p ^ (k + 1)) % p) * p ^ (k + 1) =
            p * ∑ k ∈ Finset.range l, (((m / p) / p ^ k) % p) * p ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_succ', Nat.div_div_eq_div_mul]
          ring
        rw [h2, ← h1, pow_zero, Nat.div_one, mul_one, Nat.div_add_mod]
    rw [hreconst len m hm_lt]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < len := Finset.mem_range.mp hi
    have hc := congrArg (fun g : Polynomial (ZMod p) => g.coeff i) hm_eq
    rw [hcoeff m i, ite_eq_left hilt] at hc
    have hv := congrArg ZMod.val hc
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)] at hv
    rw [hv]

/-- **Unconditional Exact Hensel-Newton Root Counting Theorem (`paper.tex` Prop 6.2, line 767)**:
Given `PL` encoding a monic `P ∈ 𝔽_p[t][X]` of degree `d ≥ 1` and a Bézout certificate
`u * P + w * P' = C D` with `D = decodePolyFp p DL ≠ 0` and `k = polyOrdT p DL`,
`countHenselRootsL p PL k` equals `numRootsInLaurent p P`! -/
theorem countHenselRootsL_eq_numRootsInLaurent (p : ℕ) [Fact p.Prime]
    (PL : List (List ℕ)) (u w : Polynomial (Polynomial (ZMod p))) (DL : List ℕ)
    (hP_monic : (decodeBivarFp p PL).Monic)
    (hD_ne : decodePolyFp p DL ≠ 0)
    (hbez : u * decodeBivarFp p PL + w * (decodeBivarFp p PL).derivative =
      Polynomial.C (decodePolyFp p DL)) :
    countHenselRootsL p PL (polyOrdT p DL) = numRootsInLaurent p (decodeBivarFp p PL) := by
  classical
  set P := decodeBivarFp p PL
  set D := decodePolyFp p DL
  set k := polyOrdT p DL
  let ι := algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p))
  let vK0 : Valuation (LaurentSeries (ZMod p)) ℝ≥0 := (hahnVal p).comap (embKm p 0)
  have hvK0_hens : HenselianLocalRing (ValRing vK0) :=
    henselian_of_completeRankOne vK0 (isCauchyCompleteRankOne_laurentSeries p)
  have hι_le1 : ∀ f : Polynomial (ZMod p), vK0 (ι f) ≤ 1 := fun f => by
    have h := (val_laurent_le_exp_neg_iff p (ι f) 0).mpr (fun n hn => by
      rw [laurent_coeff_algebraMap_poly, ite_eq_right (by omega)])
    exact h.2
  have hι_div_iff : ∀ (m : ℕ) (f : Polynomial (ZMod p)),
      (∀ i < m, f.coeff i = 0) ↔ (vK0 (ι f) : ℝ) ≤ Real.exp (-(m : ℝ)) := fun m f => by
    constructor
    · intro h
      have h1 := (val_laurent_le_exp_neg_iff p (ι f) m).mpr fun n hn => by
        rw [laurent_coeff_algebraMap_poly]
        split_ifs with hnn
        · exact h n.toNat (by omega)
        · rfl
      exact h1.1
    · intro hle i hi
      have h1 := (val_laurent_le_exp_neg_iff p (ι f) m).mp ⟨hle, hι_le1 f⟩ (i : ℤ) (by exact_mod_cast hi)
      simpa [ι, laurent_coeff_algebraMap_poly] using h1
  -- Exact valuation of `ι D`: `vK0 (ι D) = exp (-k)`.
  have hD_val : (vK0 (ι D) : ℝ) = Real.exp (-(k : ℝ)) := by
    obtain ⟨hD_lt, hD_k⟩ := polyOrdT_spec p DL hD_ne
    have hle : (vK0 (ι D) : ℝ) ≤ Real.exp (-(k : ℝ)) := (hι_div_iff k D).mp hD_lt
    have hge : Real.exp (-(k : ℝ)) ≤ (vK0 (ι D) : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hιD_ne : ι D ≠ 0 := by
        intro h0
        have := congrArg (fun x : LaurentSeries (ZMod p) => x.coeff (k : ℤ)) h0
        simp [ι] at this
        exact hD_k this
      have hemb_ne : embKm p 0 (ι D) ≠ 0 := fun h0 => hιD_ne ((embKm p 0).injective (by simpa using h0))
      have hv_eq : (vK0 (ι D) : ℝ) = Real.exp (-((embKm p 0 (ι D)).order : ℝ)) :=
        hahnVal_apply_ne_zero p hemb_ne
      rw [hv_eq, Real.exp_lt_exp, neg_lt_neg_iff] at hlt
      have hk_lt_ord : (k : ℚ) < (embKm p 0 (ι D)).order := by exact_mod_cast hlt
      have hc0 := HahnSeries.coeff_eq_zero_of_lt_order hk_lt_ord
      have hc1 := embKm_coeff_scale p 0 (ι D) (k : ℤ)
      simp only [pow_zero, div_one, Int.cast_natCast] at hc1
      rw [hc0, laurent_coeff_algebraMap_poly] at hc1
      simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at hc1
      exact hD_k hc1.symm
    exact le_antisymm hle hge
  -- Lift `P` into `(ValRing vK0)[X]`.
  let ιV : Polynomial (ZMod p) →+* ValRing vK0 :=
    { toFun := fun f => ⟨ι f, hι_le1 f⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let PV : Polynomial (ValRing vK0) := P.map ιV
  have hPV_eval : ∀ (x : ValRing vK0),
      ((PV.eval x : ValRing vK0) : LaurentSeries (ZMod p)) = (P.map ι).eval x.1 := fun x => by
    rw [Polynomial.eval_map, Polynomial.eval_map]
    exact Polynomial.hom_eval₂ P ιV (ValRing vK0).subtype x
  have hPV_deriv : ∀ (x : ValRing vK0),
      ((PV.derivative.eval x : ValRing vK0) : LaurentSeries (ZMod p)) =
        (P.derivative.map ι).eval x.1 := fun x => by
    rw [show PV.derivative = P.derivative.map ιV from Polynomial.derivative_map P ιV,
      Polynomial.eval_map, Polynomial.eval_map]
    exact Polynomial.hom_eval₂ P.derivative ιV (ValRing vK0).subtype x
  -- Every root of monic `P` in `LaurentSeries (ZMod p)` lies in `ValRing vK0`.
  have hroot_le1 : ∀ β : LaurentSeries (ZMod p), (P.map ι).eval β = 0 → vK0 β ≤ 1 := by
    intro β hβ
    by_contra hgt
    push Not at hgt
    have hPmap_mon : (P.map ι).Monic := hP_monic.map ι
    set d := (P.map ι).natDegree
    have hβ_pow : vK0 (β ^ d) = vK0 β ^ d := map_pow vK0 β d
    have hlt_sum : vK0 (∑ i ∈ Finset.range d, (P.map ι).coeff i * β ^ i) < vK0 β ^ d := by
      have hpos : 0 < vK0 β ^ d := pow_pos (lt_trans zero_lt_one hgt) d
      refine Valuation.map_sum_lt vK0 hpos.ne' fun i hi => ?_
      have hilt : i < d := Finset.mem_range.mp hi
      rw [Polynomial.coeff_map, map_mul, map_pow]
      calc vK0 (ι (P.coeff i)) * vK0 β ^ i
          ≤ 1 * vK0 β ^ i := mul_le_mul_of_nonneg_right (hι_le1 _) zero_le
        _ = vK0 β ^ i := one_mul _
        _ < vK0 β ^ d := pow_lt_pow_right₀ hgt hilt
    have hsplit : (P.map ι).eval β = β ^ d + ∑ i ∈ Finset.range d, (P.map ι).coeff i * β ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hPmap_mon.coeff_natDegree, one_mul,
        add_comm]
    rw [hsplit] at hβ
    have hlt' : vK0 (∑ i ∈ Finset.range d, (P.map ι).coeff i * β ^ i) < vK0 (β ^ d) := by
      rwa [hβ_pow]
    have hv_eq := Valuation.map_add_eq_of_lt_left vK0 hlt'
    rw [hβ, map_zero, hβ_pow] at hv_eq
    exact (pow_pos (lt_trans zero_lt_one hgt) d).ne hv_eq
  -- Every root `β` of `P` has `exp (-k) ≤ vK0 (P'(β))`.
  have hroot_deriv_ge : ∀ β : LaurentSeries (ZMod p), (P.map ι).eval β = 0 →
      Real.exp (-(k : ℝ)) ≤ (vK0 ((P.derivative.map ι).eval β) : ℝ) := by
    intro β hβ
    have hβ1 := hroot_le1 β hβ
    have hbez_ev := congrArg (fun F => (F.map ι).eval β) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, hβ, mul_zero, zero_add] at hbez_ev
    have hw_le1 : vK0 ((w.map ι).eval β) ≤ 1 := by
      set z : ValRing vK0 := (w.map ιV).eval ⟨β, hβ1⟩
      have hz : z.1 = (w.map ι).eval β := by
        dsimp only [z]
        rw [Polynomial.eval_map, Polynomial.eval_map]
        exact Polynomial.hom_eval₂ w ιV (ValRing vK0).subtype ⟨β, hβ1⟩
      rw [← hz]
      exact z.2
    rw [← hD_val, ← hbez_ev, map_mul]
    push_cast
    calc (vK0 ((w.map ι).eval β) : ℝ) * (vK0 ((P.derivative.map ι).eval β) : ℝ)
        ≤ 1 * (vK0 ((P.derivative.map ι).eval β) : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hw_le1) (NNReal.coe_nonneg _)
      _ = (vK0 ((P.derivative.map ι).eval β) : ℝ) := one_mul _
  -- Good predicate on `m0 < p^(k+1)`.
  let good0 : ℕ → Bool := fun m0 =>
    (List.range (p ^ k)).any fun mext =>
      let a1 := intToPolyL p (k + 1) m0 ++ intToPolyL p k mext
      polyDivTPowL p (2 * k + 1) (bivarEvalAtPolyL p PL a1) &&
        !(polyDivTPowL p (k + 1) (bivarEvalAtPolyL p (bivarDerivL p PL) a1))
  have hgood_card : countHenselRootsL p PL k =
      ((Finset.range (p ^ (k + 1))).filter (fun m0 => good0 m0 = true)).card := by
    unfold countHenselRootsL
    have hnd : (List.range (p ^ (k + 1))).Nodup := List.nodup_range
    have hfilt_nd : ((List.range (p ^ (k + 1))).filter good0).Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hfilt_nd]
    congr 1
    ext m
    simp [good0]
  rw [hgood_card]
  unfold numRootsInLaurent
  have hPmap_ne : P.map ι ≠ 0 := (hP_monic.map ι).ne_zero
  -- Truncation helper for `β ∈ ValRing vK0`.
  have htrunc_poly : ∀ (β : LaurentSeries (ZMod p)) (len : ℕ), vK0 β ≤ 1 →
      ∃ m < p ^ len,
        (∀ i < len, (decodePolyFp p (intToPolyL p len m)).coeff i = β.coeff (i : ℤ)) ∧
        (vK0 (β - ι (decodePolyFp p (intToPolyL p len m))) : ℝ) ≤ Real.exp (-(len : ℝ)) := by
    intro β len hβ1
    let f : Polynomial (ZMod p) := ∑ i ∈ Finset.range len, Polynomial.C (β.coeff (i : ℤ)) * Polynomial.X ^ i
    have hf_coeff : ∀ i : ℕ, f.coeff i = if i < len then β.coeff (i : ℤ) else 0 := fun i => by
      change (Polynomial.lcoeff _ i) f = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      by_cases hi : i < len
      · rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_range.mpr hi) h
      · rw [ite_eq_right hi]
        refine Finset.sum_eq_zero fun j hj => ite_eq_right (by have := Finset.mem_range.mp hj; omega)
    obtain ⟨m, ⟨hm_lt, hm_eq⟩, _⟩ := (intToPolyL_decode_bijection p len).2 f
      (fun i hi => by rw [hf_coeff i, ite_eq_right (by omega)])
    refine ⟨m, hm_lt, fun i hi => by rw [hm_eq, hf_coeff i, ite_eq_left hi], ?_⟩
    have hdiff_le : (vK0 (β - ι (decodePolyFp p (intToPolyL p len m))) : ℝ) ≤ Real.exp (-(len : ℝ)) ∧
        vK0 (β - ι (decodePolyFp p (intToPolyL p len m))) ≤ 1 := by
      change ((hahnVal p (embKm p 0 _) : ℝ) ≤ _ ∧ hahnVal p (embKm p 0 _) ≤ 1)
      rw [val_laurent_le_exp_neg_iff]
      intro n hn
      rw [HahnSeries.coeff_sub, hm_eq, laurent_coeff_algebraMap_poly]
      by_cases hnn : 0 ≤ n
      · rw [ite_eq_left hnn, hf_coeff n.toNat, ite_eq_left (by omega), Int.toNat_of_nonneg hnn,
          sub_self]
      · rw [ite_eq_right hnn, sub_zero]
        exact ((val_laurent_le_exp_neg_iff p β 0).mp ⟨by
          simp only [Nat.cast_zero, neg_zero, Real.exp_zero]; exact_mod_cast hβ1, hβ1⟩) n (by omega)
    exact hdiff_le.1
  -- Base-`p` helper lemmas (used for well-definedness & injectivity).
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hbase_lt : ∀ (l : ℕ) (c : ℕ → ℕ), (∀ j < l, c j < p) →
      ∑ j ∈ Finset.range l, c j * p ^ j < p ^ l := by
    intro l c hc
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, pow_succ']
      have h1 := ih (fun j hj => hc j (Nat.lt_succ_of_lt hj))
      have h2 : c l ≤ p - 1 := Nat.le_sub_one_of_lt (hc l (Nat.lt_succ_self l))
      calc (∑ j ∈ Finset.range l, c j * p ^ j) + c l * p ^ l
          < p ^ l + (p - 1) * p ^ l :=
            add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_right _ h2)
        _ = p * p ^ l := by
            have : 1 + (p - 1) = p := by omega
            calc p ^ l + (p - 1) * p ^ l = (1 + (p - 1)) * p ^ l := by ring
              _ = p * p ^ l := by rw [this]
  have hbase_digit : ∀ (l : ℕ) (c : ℕ → ℕ), (∀ j < l, c j < p) →
      ∀ i < l, ((∑ j ∈ Finset.range l, c j * p ^ j) / p ^ i) % p = c i := by
    intro l c hc
    induction l with
    | zero => intro i hi; omega
    | succ l ih =>
      intro i hi
      rw [Finset.sum_range_succ]
      by_cases hil : i < l
      · have hdvd : p ^ (i + 1) ∣ p ^ l := Nat.pow_dvd_pow p (Nat.succ_le_of_lt hil)
        have hdvd_i : p ^ i ∣ c l * p ^ l :=
          dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (Nat.le_of_lt hil)) _
        rw [Nat.add_div_of_dvd_left hdvd_i]
        have hmod0 : (c l * p ^ l / p ^ i) % p = 0 := by
          obtain ⟨q, hq⟩ := hdvd
          have hmul : c l * p ^ l = p ^ i * (c l * (p * q)) := by rw [hq, pow_succ]; ring
          rw [hmul, Nat.mul_div_cancel_left _ (pow_pos hp_pos i)]
          exact Nat.mod_eq_zero_of_dvd ⟨c l * q, by ring⟩
        rw [Nat.add_mod, hmod0, add_zero, Nat.mod_mod]
        exact ih (fun j hj => hc j (Nat.lt_succ_of_lt hj)) i hil
      · have hieq : i = l := by omega
        rw [hieq, Nat.add_mul_div_right _ _ (pow_pos hp_pos l),
          Nat.div_eq_of_lt (hbase_lt l c (fun j hj => hc j (Nat.lt_succ_of_lt hj))), zero_add,
          Nat.mod_eq_of_lt (hc l (Nat.lt_succ_self l))]
  -- Bijection `(P.map ι).roots.toFinset ↔ (range (p^(k+1))).filter good0`.
  symm
  refine Finset.card_bij
    (fun β _ => ∑ i ∈ Finset.range (k + 1), (β.coeff (i : ℤ)).val * p ^ i) ?_ ?_ ?_
  · -- Well-defined: every root `β` maps to `m0 < p^(k+1)` with `good0 m0 = true`.
    intro β hβ
    change β ∈ (P.map ι).roots.toFinset at hβ
    have hβ_root : (P.map ι).eval β = 0 := by
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hPmap_ne, Polynomial.IsRoot] at hβ
      exact hβ
    have hβ1 := hroot_le1 β hβ_root
    have hβ_der := hroot_deriv_ge β hβ_root
    obtain ⟨m0, hm0_lt, hm0_coeff, _⟩ := htrunc_poly β (k + 1) hβ1
    -- Show `m0` equals the explicit sum `∑ (β.coeff i).val * p ^ i`!
    have hm0_eq : ∑ i ∈ Finset.range (k + 1), (β.coeff (i : ℤ)).val * p ^ i = m0 := by
      let f0 : Polynomial (ZMod p) := decodePolyFp p (intToPolyL p (k + 1) m0)
      have hf0_zero : ∀ i, k + 1 ≤ i → f0.coeff i = 0 := fun i hi => by
        rw [(intToPolyL_decode_bijection p (k + 1)).1 m0 hm0_lt i, ite_eq_right (by omega)]
      have hsum_lt : ∑ i ∈ Finset.range (k + 1), (β.coeff (i : ℤ)).val * p ^ i < p ^ (k + 1) :=
        hbase_lt (k + 1) (fun i => (β.coeff (i : ℤ)).val) (fun i _ => ZMod.val_lt _)
      -- Both `m0` and `sum` decode to `f0`!
      have huniq := (intToPolyL_decode_bijection p (k + 1)).2 f0 hf0_zero
      have h1 : decodePolyFp p (intToPolyL p (k + 1)
          (∑ i ∈ Finset.range (k + 1), (β.coeff (i : ℤ)).val * p ^ i)) = f0 := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
        change (decodePolyFp p _).coeff i = f0.coeff i
        by_cases hi : i < k + 1
        · rw [hm0_coeff i hi, (intToPolyL_decode_bijection p (k + 1)).1 _ hsum_lt i, ite_eq_left hi,
            hbase_digit (k + 1) (fun j => (β.coeff (j : ℤ)).val) (fun j _ => ZMod.val_lt _) i hi,
            ZMod.natCast_zmod_val]
        · rw [(intToPolyL_decode_bijection p (k + 1)).1 _ hsum_lt i, ite_eq_right hi,
            hf0_zero i (Nat.le_of_not_lt hi)]
      exact (huniq.unique ⟨hsum_lt, h1⟩ ⟨hm0_lt, rfl⟩)
    rw [hm0_eq, Finset.mem_filter, Finset.mem_range]
    refine ⟨hm0_lt, ?_⟩
    -- Build `mext < p^k` from coefficients `k + 1, ..., 2k` of `β`!
    let fext : Polynomial (ZMod p) :=
      ∑ i ∈ Finset.range k, Polynomial.C (β.coeff ((k + 1 + i : ℕ) : ℤ)) * Polynomial.X ^ i
    obtain ⟨mext, ⟨hmext_lt, hmext_eq⟩, _⟩ := (intToPolyL_decode_bijection p k).2 fext (fun i hi => by
      change (Polynomial.lcoeff _ i) fext = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right (by have := Finset.mem_range.mp hr; omega))
    unfold good0
    rw [List.any_eq_true]
    refine ⟨mext, List.mem_range.mpr hmext_lt, ?_⟩
    set a1L := intToPolyL p (k + 1) m0 ++ intToPolyL p k mext
    set a1 := decodePolyFp p a1L
    -- Show `vK0 (β - ι a1) ≤ exp (-(2k + 1))`.
    have hdiff_2k1 : (vK0 (β - ι a1) : ℝ) ≤ Real.exp (-((2 * k + 1 : ℕ) : ℝ)) := by
      have h := (val_laurent_le_exp_neg_iff p (β - ι a1) (2 * k + 1)).mpr fun n hn => by
        rw [HahnSeries.coeff_sub, laurent_coeff_algebraMap_poly]
        by_cases hnn : 0 ≤ n
        · rw [ite_eq_left hnn]
          set j := n.toNat
          have hj_lt : j < 2 * k + 1 := by omega
          have hn_eq : n = (j : ℤ) := (Int.toNat_of_nonneg hnn).symm
          rw [hn_eq, show a1 = decodePolyFp p a1L from rfl, coeff_decodePolyFp]
          by_cases hj1 : j < k + 1
          · have hget : a1L.getD j 0 = (intToPolyL p (k + 1) m0).getD j 0 := by
              simp [a1L, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (show j < (intToPolyL p (k + 1) m0).length by simp [intToPolyL, hj1])]
            rw [hget, ← coeff_decodePolyFp, hm0_coeff j hj1, sub_self]
          · have hget : a1L.getD j 0 = (intToPolyL p k mext).getD (j - (k + 1)) 0 := by
              simp [a1L, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (show (intToPolyL p (k + 1) m0).length ≤ j by simp [intToPolyL]; omega),
                show (intToPolyL p (k + 1) m0).length = k + 1 by simp [intToPolyL] ]
            rw [hget, ← coeff_decodePolyFp, hmext_eq]
            have hfext_c : fext.coeff (j - (k + 1)) = β.coeff (j : ℤ) := by
              change (Polynomial.lcoeff _ (j - (k + 1))) fext = _
              rw [map_sum]
              simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
              rw [Finset.sum_eq_single (j - (k + 1))]
              · simp [show k + 1 + (j - (k + 1)) = j by omega]
              · intro r _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
            rw [hfext_c, sub_self]
        · rw [ite_eq_right hnn, sub_zero]
          exact ((val_laurent_le_exp_neg_iff p β 0).mp ⟨by
            simp only [Nat.cast_zero, neg_zero, Real.exp_zero]; exact_mod_cast hβ1, hβ1⟩) n (by omega)
      exact h.1
    -- Lipschitz gives `vK0 (P(a1)) ≤ exp (-(2k+1))` and `vK0 (P'(a1)) = vK0 (P'(β)) ≥ exp (-k)`.
    have hPa1 : (vK0 (ι (P.eval a1)) : ℝ) ≤ Real.exp (-((2 * k + 1 : ℕ) : ℝ)) := by
      have hev_eq : ι (P.eval a1) = (P.map ι).eval (ι a1) := by
        rw [Polynomial.eval_map]; exact Polynomial.hom_eval₂ P (RingHom.id _) ι a1
      rw [hev_eq, ← sub_zero ((P.map ι).eval (ι a1)), ← hβ_root,
        ← hPV_eval ⟨ι a1, hι_le1 a1⟩, ← hPV_eval ⟨β, hβ1⟩]
      exact (NNReal.coe_le_coe.mpr (val_eval_sub_le_val_sub vK0 PV ⟨ι a1, hι_le1 a1⟩ ⟨β, hβ1⟩)).trans
        (by rw [Valuation.map_sub_swap]; exact hdiff_2k1)
    have hP'a1_ge : Real.exp (-(k : ℝ)) ≤ (vK0 (ι (P.derivative.eval a1)) : ℝ) := by
      have hev_eq : ι (P.derivative.eval a1) = (P.derivative.map ι).eval (ι a1) := by
        rw [Polynomial.eval_map]; exact Polynomial.hom_eval₂ P.derivative (RingHom.id _) ι a1
      rw [hev_eq]
      have hdiff_der : (vK0 ((P.derivative.map ι).eval (ι a1) - (P.derivative.map ι).eval β) : ℝ) <
          (vK0 ((P.derivative.map ι).eval β) : ℝ) := by
        conv_lhs => rw [← hPV_deriv ⟨ι a1, hι_le1 a1⟩, ← hPV_deriv ⟨β, hβ1⟩]
        calc (vK0 (((PV.derivative.eval ⟨ι a1, hι_le1 a1⟩ : ValRing vK0) : LaurentSeries (ZMod p)) -
                ((PV.derivative.eval ⟨β, hβ1⟩ : ValRing vK0) : LaurentSeries (ZMod p))) : ℝ)
            ≤ (vK0 (ι a1 - β) : ℝ) :=
              NNReal.coe_le_coe.mpr (val_eval_sub_le_val_sub vK0 PV.derivative ⟨ι a1, hι_le1 a1⟩ ⟨β, hβ1⟩)
          _ ≤ Real.exp (-((2 * k + 1 : ℕ) : ℝ)) := by rw [Valuation.map_sub_swap]; exact hdiff_2k1
          _ < Real.exp (-(k : ℝ)) := Real.exp_lt_exp.mpr (by push_cast; linarith)
          _ ≤ (vK0 ((P.derivative.map ι).eval β) : ℝ) := hβ_der
      have hsp : (P.derivative.map ι).eval (ι a1) = (P.derivative.map ι).eval β +
          ((P.derivative.map ι).eval (ι a1) - (P.derivative.map ι).eval β) := by ring
      rw [hsp, Valuation.map_add_eq_of_lt_left vK0 (NNReal.coe_lt_coe.mp hdiff_der)]
      exact hβ_der
    rw [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ?_⟩
    · rw [polyDivTPowL_iff, decodePolyFp_bivarEvalAtPolyL]
      exact (hι_div_iff (2 * k + 1) (P.eval a1)).mpr hPa1
    · rw [Bool.eq_false_iff]
      intro hdiv
      rw [polyDivTPowL_iff, decodePolyFp_bivarEvalAtPolyL, decodeBivarFp_deriv] at hdiv
      have hle := (hι_div_iff (k + 1) (P.derivative.eval a1)).mp hdiv
      have hlt : Real.exp (-((k + 1 : ℕ) : ℝ)) < Real.exp (-(k : ℝ)) :=
        Real.exp_lt_exp.mpr (by push_cast; linarith)
      linarith
  · -- Injectivity: two roots with the same `m0` agree mod `t^{k+1}`, hence are equal by `newton_hensel_unique`!
    intro β₁ hβ₁ β₂ hβ₂ heq
    change β₁ ∈ (P.map ι).roots.toFinset at hβ₁
    change β₂ ∈ (P.map ι).roots.toFinset at hβ₂
    have hr₁ : (P.map ι).eval β₁ = 0 := by
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hPmap_ne, Polynomial.IsRoot] at hβ₁; exact hβ₁
    have hr₂ : (P.map ι).eval β₂ = 0 := by
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hPmap_ne, Polynomial.IsRoot] at hβ₂; exact hβ₂
    have h1 := hroot_le1 β₁ hr₁
    have h2 := hroot_le1 β₂ hr₂
    have hder₁ := hroot_deriv_ge β₁ hr₁
    have hcoeff_eq : ∀ i < k + 1, β₁.coeff (i : ℤ) = β₂.coeff (i : ℤ) := by
      intro i hi
      have hv1 := hbase_digit (k + 1) (fun j => (β₁.coeff (j : ℤ)).val) (fun j _ => ZMod.val_lt _) i hi
      have hv2 := hbase_digit (k + 1) (fun j => (β₂.coeff (j : ℤ)).val) (fun j _ => ZMod.val_lt _) i hi
      rw [heq] at hv1
      have hval : (β₁.coeff (i : ℤ)).val = (β₂.coeff (i : ℤ)).val := hv1.symm.trans hv2
      rw [← ZMod.natCast_zmod_val (β₁.coeff (i : ℤ)), ← ZMod.natCast_zmod_val (β₂.coeff (i : ℤ)), hval]
    have hdiff_le : (vK0 (β₂ - β₁) : ℝ) ≤ Real.exp (-((k + 1 : ℕ) : ℝ)) := by
      have h := (val_laurent_le_exp_neg_iff p (β₂ - β₁) (k + 1)).mpr fun n hn => by
        rw [HahnSeries.coeff_sub]
        by_cases hnn : 0 ≤ n
        · rw [← Int.toNat_of_nonneg hnn, hcoeff_eq n.toNat (by omega), sub_self]
        · have h01 := ((val_laurent_le_exp_neg_iff p β₁ 0).mp ⟨by
            simp only [Nat.cast_zero, neg_zero, Real.exp_zero]; exact_mod_cast h1, h1⟩) n (by omega)
          have h02 := ((val_laurent_le_exp_neg_iff p β₂ 0).mp ⟨by
            simp only [Nat.cast_zero, neg_zero, Real.exp_zero]; exact_mod_cast h2, h2⟩) n (by omega)
          rw [h01, h02, sub_self]
      exact h.1
    have hder_ne : ((PV.derivative.eval ⟨β₁, h1⟩ : ValRing vK0) : LaurentSeries (ZMod p)) ≠ 0 := by
      rw [hPV_deriv]
      intro h0
      rw [h0, map_zero, NNReal.coe_zero] at hder₁
      exact not_lt_of_ge hder₁ (Real.exp_pos _)
    have hlt1 : vK0 ((⟨β₁, h1⟩ : ValRing vK0).1 - (⟨β₁, h1⟩ : ValRing vK0).1) <
        vK0 ((PV.derivative.eval ⟨β₁, h1⟩ : ValRing vK0) : LaurentSeries (ZMod p)) := by
      rw [sub_self, map_zero]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff vK0).mpr hder_ne)
    have hlt2 : vK0 ((⟨β₂, h2⟩ : ValRing vK0).1 - (⟨β₁, h1⟩ : ValRing vK0).1) <
        vK0 ((PV.derivative.eval ⟨β₁, h1⟩ : ValRing vK0) : LaurentSeries (ZMod p)) := by
      rw [← NNReal.coe_lt_coe, hPV_deriv]
      calc (vK0 (β₂ - β₁) : ℝ) ≤ Real.exp (-((k + 1 : ℕ) : ℝ)) := hdiff_le
        _ < Real.exp (-(k : ℝ)) := Real.exp_lt_exp.mpr (by push_cast; linarith)
        _ ≤ (vK0 ((P.derivative.map ι).eval β₁) : ℝ) := hder₁
    have huniq := newton_hensel_unique vK0 PV ⟨β₁, h1⟩ hder_ne
      (Subtype.ext (by rw [hPV_eval]; exact hr₁))
      (Subtype.ext (by rw [hPV_eval]; exact hr₂)) hlt1 hlt2
    exact congrArg Subtype.val huniq
  · -- Surjectivity: every `m0` with `good0 m0 = true` lifts by `newton_hensel_lift` to a root `β`!
    intro m0 hm0
    simp only [Finset.mem_filter, Finset.mem_range, good0, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hm0
    obtain ⟨hm0_lt, mext, hmext_lt, hdiv_eval, hndiv_der⟩ := hm0
    set a1L := intToPolyL p (k + 1) m0 ++ intToPolyL p k mext
    set a1 := decodePolyFp p a1L
    rw [polyDivTPowL_iff, decodePolyFp_bivarEvalAtPolyL] at hdiv_eval
    rw [ne_eq, polyDivTPowL_iff, decodePolyFp_bivarEvalAtPolyL, decodeBivarFp_deriv] at hndiv_der
    have hPa1_le : (vK0 (ι (P.eval a1)) : ℝ) ≤ Real.exp (-((2 * k + 1 : ℕ) : ℝ)) :=
      (hι_div_iff (2 * k + 1) (P.eval a1)).mp hdiv_eval
    have hP'a1_ge : Real.exp (-(k : ℝ)) ≤ (vK0 (ι (P.derivative.eval a1)) : ℝ) := by
      by_contra hlt
      push Not at hlt
      apply hndiv_der
      refine (hι_div_iff (k + 1) (P.derivative.eval a1)).mpr ?_
      -- Since `vK0 (ι f)` is either `0` or `exp (-n)` for some integer `n`, `< exp (-k)` implies `≤ exp (-(k+1))`!
      by_cases hf0 : ι (P.derivative.eval a1) = 0
      · rw [hf0, map_zero, NNReal.coe_zero]; exact (Real.exp_pos _).le
      · have hemb_ne : embKm p 0 (ι (P.derivative.eval a1)) ≠ 0 :=
          fun h0 => hf0 ((embKm p 0).injective (by simpa using h0))
        have hv_eq : (vK0 (ι (P.derivative.eval a1)) : ℝ) =
            Real.exp (-((embKm p 0 (ι (P.derivative.eval a1))).order : ℝ)) :=
          hahnVal_apply_ne_zero p hemb_ne
        have hin : (embKm p 0 (ι (P.derivative.eval a1))).order ∈ Set.range (scaleZToQ p 0) := by
          by_contra hnot
          exact (HahnSeries.coeff_order_eq_zero.not.mpr hemb_ne) (HahnSeries.embDomain_of_notMem_range hnot)
        obtain ⟨n, hn⟩ := hin
        have hn_eq : (n : ℚ) = (embKm p 0 (ι (P.derivative.eval a1))).order := by simpa [scaleZToQ] using hn
        rw [hv_eq, ← hn_eq, Real.exp_lt_exp, neg_lt_neg_iff] at hlt
        have hn_gt : (k : ℤ) < n := by
          have : (k : ℚ) < (n : ℚ) := by exact_mod_cast hlt
          exact_mod_cast this
        rw [hv_eq, ← hn_eq, Real.exp_le_exp, neg_le_neg_iff]
        have : (k + 1 : ℤ) ≤ n := by omega
        exact_mod_cast this
    -- Apply `newton_hensel_lift` at `a1V = ⟨ι a1, hι_le1 a1⟩`!
    let a1V : ValRing vK0 := ⟨ι a1, hι_le1 a1⟩
    have hPa1_eq : ((PV.eval a1V : ValRing vK0) : LaurentSeries (ZMod p)) = ι (P.eval a1) := by
      rw [hPV_eval, Polynomial.eval_map]; exact (Polynomial.hom_eval₂ P (RingHom.id _) ι a1).symm
    have hP'a1_eq : ((PV.derivative.eval a1V : ValRing vK0) : LaurentSeries (ZMod p)) =
        ι (P.derivative.eval a1) := by
      rw [hPV_deriv, Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ P.derivative (RingHom.id _) ι a1).symm
    have hNH_cond : vK0 ((PV.eval a1V : ValRing vK0) : LaurentSeries (ZMod p)) <
        vK0 ((PV.derivative.eval a1V : ValRing vK0) : LaurentSeries (ZMod p)) ^ 2 := by
      rw [← NNReal.coe_lt_coe, hPa1_eq, hP'a1_eq, NNReal.coe_pow]
      calc (vK0 (ι (P.eval a1)) : ℝ)
          ≤ Real.exp (-((2 * k + 1 : ℕ) : ℝ)) := hPa1_le
        _ < Real.exp (-(k : ℝ)) ^ 2 := by
            rw [← Real.exp_nat_mul, Real.exp_lt_exp]; push_cast; linarith
        _ ≤ (vK0 (ι (P.derivative.eval a1)) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Real.exp_pos _).le hP'a1_ge 2
    have hP'a1_ne : ((PV.derivative.eval a1V : ValRing vK0) : LaurentSeries (ZMod p)) ≠ 0 := by
      rw [hP'a1_eq]
      intro h0
      rw [h0, map_zero, NNReal.coe_zero] at hP'a1_ge
      exact not_lt_of_ge hP'a1_ge (Real.exp_pos _)
    obtain ⟨βV, ⟨hβV_root, hβV_lt⟩, _⟩ := newton_hensel_lift vK0 PV a1V hP'a1_ne hNH_cond
    have hβ_root : (P.map ι).eval βV.1 = 0 := by
      rw [← hPV_eval βV, hβV_root]; rfl
    -- Show `vK0 (βV.1 - ι a1) ≤ exp (-(k + 1))` using Taylor expansion!
    have hdiff_k1 : (vK0 (βV.1 - ι a1) : ℝ) ≤ Real.exp (-((k + 1 : ℕ) : ℝ)) := by
      obtain ⟨q, hq⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add PV a1V (βV - a1V)
      have hev0 : PV.eval (a1V + (βV - a1V)) = 0 := by rw [add_sub_cancel]; exact hβV_root
      have hqK := congrArg (fun z : ValRing vK0 => (z : LaurentSeries (ZMod p))) (hq.trans hev0)
      have hfac : -(ι (P.eval a1)) = (βV.1 - ι a1) *
          (ι (P.derivative.eval a1) + (q : LaurentSeries (ZMod p)) * (βV.1 - ι a1)) := by
        change (q : LaurentSeries (ZMod p)) * (βV.1 - ι a1) ^ 2 +
          ((PV.derivative.eval a1V : ValRing vK0) : LaurentSeries (ZMod p)) * (βV.1 - ι a1) +
          ((PV.eval a1V : ValRing vK0) : LaurentSeries (ZMod p)) = 0 at hqK
        rw [hPa1_eq, hP'a1_eq] at hqK
        linear_combination -hqK
      have hq_lt : vK0 ((q : LaurentSeries (ZMod p)) * (βV.1 - ι a1)) <
          vK0 (ι (P.derivative.eval a1)) := by
        rw [map_mul, ← hP'a1_eq]
        calc vK0 q.1 * vK0 (βV.1 - ι a1)
            ≤ 1 * vK0 (βV.1 - ι a1) := mul_le_mul_of_nonneg_right q.2 zero_le
          _ = vK0 (βV.1 - ι a1) := one_mul _
          _ < vK0 ((PV.derivative.eval a1V : ValRing vK0) : LaurentSeries (ZMod p)) := hβV_lt
      have hprod_eq : vK0 (ι (P.eval a1)) =
          vK0 (βV.1 - ι a1) * vK0 (ι (P.derivative.eval a1)) := by
        rw [← Valuation.map_neg, hfac, map_mul, Valuation.map_add_eq_of_lt_left vK0 hq_lt]
      have hprod_R : (vK0 (ι (P.eval a1)) : ℝ) =
          (vK0 (βV.1 - ι a1) : ℝ) * (vK0 (ι (P.derivative.eval a1)) : ℝ) := by
        exact_mod_cast hprod_eq
      have hder_pos : 0 < (vK0 (ι (P.derivative.eval a1)) : ℝ) :=
        lt_of_lt_of_le (Real.exp_pos _) hP'a1_ge
      have hdiv : (vK0 (βV.1 - ι a1) : ℝ) =
          (vK0 (ι (P.eval a1)) : ℝ) / (vK0 (ι (P.derivative.eval a1)) : ℝ) :=
        eq_div_of_mul_eq hder_pos.ne' hprod_R.symm
      rw [hdiv]
      calc (vK0 (ι (P.eval a1)) : ℝ) / (vK0 (ι (P.derivative.eval a1)) : ℝ)
          ≤ Real.exp (-((2 * k + 1 : ℕ) : ℝ)) / Real.exp (-(k : ℝ)) :=
            div_le_div₀ (Real.exp_pos _).le hPa1_le (Real.exp_pos _) hP'a1_ge
        _ = Real.exp (-((k + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_sub]; congr 1; push_cast; ring
    refine ⟨βV.1, by
      change βV.1 ∈ (P.map ι).roots.toFinset
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hPmap_ne, Polynomial.IsRoot]
      exact hβ_root, ?_⟩
    -- Show `βV.1` has coefficients `0..k` matching `m0`!
    have hcoeff_match : ∀ i < k + 1, βV.1.coeff (i : ℤ) =
        (decodePolyFp p (intToPolyL p (k + 1) m0)).coeff i := by
      intro i hi
      have h0 := ((val_laurent_le_exp_neg_iff p (βV.1 - ι a1) (k + 1)).mp
        ⟨hdiff_k1, (vK0.map_sub _ _).trans (max_le βV.2 (hι_le1 a1))⟩) (i : ℤ) (by exact_mod_cast hi)
      rw [HahnSeries.coeff_sub, laurent_coeff_algebraMap_poly,
        ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast, sub_eq_zero] at h0
      rw [h0, show a1 = decodePolyFp p a1L from rfl, coeff_decodePolyFp, coeff_decodePolyFp]
      have hget : a1L.getD i 0 = (intToPolyL p (k + 1) m0).getD i 0 := by
        simp [a1L, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (show i < (intToPolyL p (k + 1) m0).length by simp [intToPolyL, hi])]
      rw [hget]
    have hreconst : ∀ (l m : ℕ), m < p ^ l →
        m = ∑ i ∈ Finset.range l, ((m / p ^ i) % p) * p ^ i := by
      intro l
      induction l with
      | zero => intro m hm; simp at hm; simp [hm]
      | succ l ih =>
        intro m hm
        rw [Finset.sum_range_succ']
        have hdiv_lt : m / p < p ^ l := by rw [pow_succ'] at hm; exact Nat.div_lt_of_lt_mul hm
        have h1 := ih (m / p) hdiv_lt
        have h2 : ∑ j ∈ Finset.range l, ((m / p ^ (j + 1)) % p) * p ^ (j + 1) =
            p * ∑ j ∈ Finset.range l, (((m / p) / p ^ j) % p) * p ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ', Nat.div_div_eq_div_mul]; ring
        rw [h2, ← h1, pow_zero, Nat.div_one, mul_one, Nat.div_add_mod]
    conv_rhs => rw [hreconst (k + 1) m0 hm0_lt]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < k + 1 := Finset.mem_range.mp hi
    rw [hcoeff_match i hilt, (intToPolyL_decode_bijection p (k + 1)).1 m0 hm0_lt i,
      ite_eq_left hilt, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (Fact.out : p.Prime).pos)]

/-- **Unconditional Recursive Enumerability of `(G3)` (`paper.tex` Prop 6.2, second sentence)**:
`theoryG3 p` is genuinely `IsRETheory encL1v`, proved unconditionally via Hensel-Newton root
counting mod `t^{2 ord_t(D) + 1}` and Bézout separability witnesses over `𝔽_p[t][X]`. -/
theorem G3_isRE (p : ℕ) [Fact p.Prime] : IsRETheory encL1v (theoryG3 p) := by
  let α := List (List ℕ) × List (List ℕ) × List (List ℕ) × List ℕ
  let step : α → Option ℕ := fun ⟨QL, uL, wL, DL⟩ =>
    let Q' := bivarTrimL p QL
    if Q'.length = 1 then some (cG3 p QL 0)
    else if 2 ≤ Q'.length ∧ polyIsZeroL p DL = false ∧
        bivarEqL p (bivarAddL p (bivarMulL p uL (monicizeL p QL))
          (bivarMulL p wL (bivarDerivL p (monicizeL p QL)))) [DL] = true then
      some (cG3 p QL (countHenselRootsL p (monicizeL p QL) (polyOrdT p DL)))
    else none
  have hstep_prim : Primrec step := by
    have hQL : Primrec (fun x : α => x.1) := Primrec.fst
    have huL : Primrec (fun x : α => x.2.1) := Primrec.fst.comp Primrec.snd
    have hwL : Primrec (fun x : α => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hDL : Primrec (fun x : α => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hQ'len : Primrec (fun x : α => (bivarTrimL p x.1).length) :=
      Primrec.list_length.comp ((primrec_bivarTrimL p).comp hQL)
    have hP : Primrec (fun x : α => monicizeL p x.1) := (primrec_monicizeL p).comp hQL
    have hbez : PrimrecPred (fun x : α =>
        2 ≤ (bivarTrimL p x.1).length ∧ polyIsZeroL p x.2.2.2 = false ∧
        bivarEqL p (bivarAddL p (bivarMulL p x.2.1 (monicizeL p x.1))
          (bivarMulL p x.2.2.1 (bivarDerivL p (monicizeL p x.1)))) [x.2.2.2] = true) :=
      PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 2) hQ'len)
        (PrimrecPred.and
          (Primrec.eq.comp ((primrec_polyIsZeroL p).comp hDL) (Primrec.const false))
          (Primrec.eq.comp
            ((primrec_bivarEqL p).comp
              ((primrec_bivarAddL p).comp
                ((primrec_bivarMulL p).comp huL hP)
                ((primrec_bivarMulL p).comp hwL ((primrec_bivarDerivL p).comp hP)))
              (Primrec.list_cons.comp hDL (Primrec.const [])))
            (Primrec.const true)))
    exact Primrec.ite (Primrec.eq.comp hQ'len (Primrec.const 1))
      (Primrec.option_some.comp ((primrec_cG3 p).comp hQL (Primrec.const 0)))
      (Primrec.ite hbez
        (Primrec.option_some.comp ((primrec_cG3 p).comp hQL
          ((primrec_countHenselRootsL p).comp hP ((primrec_polyOrdT p).comp hDL))))
        (Primrec.const none))
  let enum : ℕ → Option ℕ := fun k => (Encodable.decode (α := α) k).bind step
  have henum : Computable enum :=
    Computable.option_bind Computable.decode (hstep_prim.to_comp.comp Computable.snd)
  refine (rePred_of_computable_opt_range enum henum).of_eq fun n => ?_
  constructor
  · rintro ⟨k, hk⟩
    simp only [enum] at hk
    rcases hdec : Encodable.decode (α := α) k with _ | ⟨QL, uL, wL, DL⟩
    · rw [hdec] at hk; simp at hk
    · rw [hdec] at hk
      simp only [Option.bind_some, step] at hk
      set Q := decodeBivarFp p QL
      by_cases hlen1 : (bivarTrimL p QL).length = 1
      · simp only [hlen1, ↓reduceIte, Option.some.injEq] at hk
        have hQ_ne : Q ≠ 0 := by
          intro h0; rw [(bivarTrimL_eq_nil_iff p QL).mpr h0] at hlen1; simp at hlen1
        have hQ_deg0 : Q.natDegree = 0 := by
          have hlen_eq : (bivarTrimL p QL).length = Q.natDegree + 1 := bivarTrimL_length_eq p QL hQ_ne
          omega
        have hQ_eqC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg0
        have hc0_ne : Q.coeff 0 ≠ 0 := fun h0 => hQ_ne (by rw [hQ_eqC, h0, map_zero])
        have hQ_sep : (Q.map (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))).Separable := by
          rw [hQ_eqC, Polynomial.map_C, Polynomial.separable_C, isUnit_iff_ne_zero]
          exact fun h0 => hc0_ne (IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
            (h0.trans (map_zero _).symm))
        have hnum0 : numRootsInLaurent p Q = 0 := by
          unfold numRootsInLaurent
          rw [hQ_eqC, Polynomial.map_C]
          simp [Polynomial.roots_C]
        refine ⟨g3Sentence p Q (numRootsInLaurent p Q), ?_, Q, hQ_sep, rfl⟩
        rw [hnum0, ← cG3_eq p QL 0, hk]
      · simp only [hlen1, ↓reduceIte] at hk
        split_ifs at hk with hcond
        injection hk with hcode
        rcases hcond with ⟨hlen2, hD_nz, hbez_eq⟩
        have hQ_ne : Q ≠ 0 := by
          intro h0; rw [(bivarTrimL_eq_nil_iff p QL).mpr h0] at hlen2; simp at hlen2
        have hQ_deg : 1 ≤ Q.natDegree := by
          have hlen_eq : (bivarTrimL p QL).length = Q.natDegree + 1 := bivarTrimL_length_eq p QL hQ_ne
          omega
        have hD_ne : decodePolyFp p DL ≠ 0 := by
          intro h0; rw [(polyIsZeroL_iff p DL).mpr h0] at hD_nz; cases hD_nz
        rw [bivarEqL_iff, decodeBivarFp_add, decodeBivarFp_mul, decodeBivarFp_mul,
          decodeBivarFp_deriv] at hbez_eq
        have hbez_C : decodeBivarFp p uL * decodeBivarFp p (monicizeL p QL) +
            decodeBivarFp p wL * (decodeBivarFp p (monicizeL p QL)).derivative =
            Polynomial.C (decodePolyFp p DL) := by
          simpa [decodeBivarFp] using hbez_eq
        have hP_sep : ((decodeBivarFp p (monicizeL p QL)).map
            (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))).Separable :=
          (separable_ratFunc_iff_bezout p _).mpr ⟨decodeBivarFp p uL, decodeBivarFp p wL,
            decodePolyFp p DL, hD_ne, hbez_C⟩
        have hQ_sep : (Q.map (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))).Separable :=
          (monicize_separable_iff p QL hQ_deg).mpr hP_sep
        have hP_monic := (monicizeL_spec p QL hQ_deg).1
        have hcount : countHenselRootsL p (monicizeL p QL) (polyOrdT p DL) = numRootsInLaurent p Q := by
          rw [countHenselRootsL_eq_numRootsInLaurent p (monicizeL p QL)
            (decodeBivarFp p uL) (decodeBivarFp p wL) DL hP_monic hD_ne hbez_C,
            ← numRootsInLaurent_monicize p QL hQ_deg]
        refine ⟨g3Sentence p Q (numRootsInLaurent p Q), ?_, Q, hQ_sep, rfl⟩
        rw [← hcount, ← cG3_eq p QL _, hcode]
  · rintro ⟨_, rfl, Q, hQ_sep, rfl⟩
    let QL := encodeBivarFp p Q
    have hQL : decodeBivarFp p QL = Q := decodeBivarFp_encodeBivarFp p Q
    have hQ_ne : Q ≠ 0 := fun h0 => by
      rw [h0, Polynomial.map_zero] at hQ_sep
      exact Polynomial.not_separable_zero hQ_sep
    by_cases hdeg0 : Q.natDegree = 0
    · have hlen1 : (bivarTrimL p QL).length = 1 := by
        rw [bivarTrimL_length_eq p QL (by rwa [hQL]), hQL, hdeg0]
      have hnum0 : numRootsInLaurent p Q = 0 := by
        unfold numRootsInLaurent
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.map_C]
        simp [Polynomial.roots_C]
      refine ⟨Encodable.encode (α := α) (QL, [], [], []), ?_⟩
      simp only [enum, Encodable.encodek, Option.bind_some, step, hlen1, ↓reduceIte]
      rw [hnum0, cG3_eq p QL 0, hQL]
    · have hdeg1 : 1 ≤ Q.natDegree := Nat.pos_of_ne_zero hdeg0
      have hlen_eq : (bivarTrimL p QL).length = Q.natDegree + 1 := by
        rw [bivarTrimL_length_eq p QL (by rwa [hQL]), hQL]
      have hlen1 : (bivarTrimL p QL).length ≠ 1 := by omega
      have hlen2 : 2 ≤ (bivarTrimL p QL).length := by omega
      have hP_sep : ((decodeBivarFp p (monicizeL p QL)).map
          (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))).Separable :=
        (monicize_separable_iff p QL (by rwa [hQL])).mp (by rwa [hQL])
      obtain ⟨u, w, D, hD_ne, hbez⟩ := (separable_ratFunc_iff_bezout p _).mp hP_sep
      let uL := encodeBivarFp p u
      let wL := encodeBivarFp p w
      let DL := encodePolyFp p D
      have huL : decodeBivarFp p uL = u := decodeBivarFp_encodeBivarFp p u
      have hwL : decodeBivarFp p wL = w := decodeBivarFp_encodeBivarFp p w
      have hDL : decodePolyFp p DL = D := decodePolyFp_encodePolyFp p D
      have hcond1 : polyIsZeroL p DL = false := by
        rw [Bool.eq_false_iff]
        intro h0
        exact hD_ne (hDL ▸ (polyIsZeroL_iff p DL).mp h0)
      have hcond2 : bivarEqL p (bivarAddL p (bivarMulL p uL (monicizeL p QL))
          (bivarMulL p wL (bivarDerivL p (monicizeL p QL)))) [DL] = true := by
        rw [bivarEqL_iff, decodeBivarFp_add, decodeBivarFp_mul, decodeBivarFp_mul,
          decodeBivarFp_deriv, huL, hwL, show decodeBivarFp p [DL] = Polynomial.C D by
            simp [decodeBivarFp, hDL] ]
        exact hbez
      have hP_monic := (monicizeL_spec p QL (by rwa [hQL])).1
      have hD_ne' : decodePolyFp p DL ≠ 0 := by rw [hDL]; exact hD_ne
      have hbez' : u * decodeBivarFp p (monicizeL p QL) +
          w * (decodeBivarFp p (monicizeL p QL)).derivative = Polynomial.C (decodePolyFp p DL) := by
        rw [hDL]; exact hbez
      have hcount : countHenselRootsL p (monicizeL p QL) (polyOrdT p DL) = numRootsInLaurent p Q := by
        rw [countHenselRootsL_eq_numRootsInLaurent p (monicizeL p QL) u w DL hP_monic
          hD_ne' hbez', ← numRootsInLaurent_monicize p QL (by rwa [hQL]), hQL]
      refine ⟨Encodable.encode (α := α) (QL, uL, wL, DL), ?_⟩
      simp only [enum, Encodable.encodek, Option.bind_some, step, hlen1, ↓reduceIte,
        hlen2, hcond1, hcond2, and_self]
      rw [hcount, cG3_eq p QL _, hQL]

end G3IsRE

/-! ### Part 4E: `Primcodable` Atlas Indices, v5 `EffectiveAtlasSearch`, `G4_isRE`, & Prop 6.2 -/

section G4AndTmcIsRE

/-- `AtlasParam` is `Primcodable` as a primitive-recursive subtype of `ℕ × ℕ × ℕ`. -/
private def atlasParamPred (t : ℕ × ℕ × ℕ) : Prop :=
  2 * t.1 + t.2.1 > 2 ∧ 1 ≤ t.2.2

private instance : DecidablePred atlasParamPred := fun _ => inferInstanceAs (Decidable (_ ∧ _))

private lemma primrecPred_atlasParamPred : PrimrecPred atlasParamPred :=
  PrimrecPred.and
    (Primrec.nat_lt.comp (Primrec.const 2)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
        (Primrec.fst.comp Primrec.snd)))
    (Primrec.nat_le.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd))

private def atlasParamEquiv : AtlasParam ≃ Subtype atlasParamPred where
  toFun a := ⟨(a.g, a.n, a.d₀), ⟨a.hstab, a.hd0⟩⟩
  invFun s := ⟨s.1.1, s.1.2.1, s.1.2.2, s.2.1, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableAtlasParam : Primcodable AtlasParam :=
  let _ : Primcodable (Subtype atlasParamPred) := Primcodable.subtype primrecPred_atlasParamPred
  Primcodable.ofEquiv (Subtype atlasParamPred) atlasParamEquiv

private def g4AxiomKindEquiv : G4AxiomKind ≃ Fin 4 where
  toFun | .disc => 0 | .circ => 1 | .ann => 2 | .pole => 3
  invFun | ⟨0, _⟩ => .disc | ⟨1, _⟩ => .circ | ⟨2, _⟩ => .ann | ⟨3, _⟩ => .pole
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instPrimcodableG4AxiomKind : Primcodable G4AxiomKind :=
  Primcodable.ofEquiv (Fin 4) g4AxiomKindEquiv

private def configBoundEquiv : ConfigBound ≃ ℕ × ℕ × ℕ × ℕ × ℕ × ℕ where
  toFun c := (c.degK', c.degL', c.numFuncs, c.degCurve, c.degBadE, c.degLocalParam)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableConfigBound : Primcodable ConfigBound :=
  Primcodable.ofEquiv (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) configBoundEquiv

private def g4AxiomIndexEquiv :
    G4AxiomIndex ≃ AtlasParam × G4AxiomKind × ℕ × ConfigBound where
  toFun idx := (idx.par, idx.kind, idx.chartIdx, idx.bound)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableG4AxiomIndex : Primcodable G4AxiomIndex :=
  Primcodable.ofEquiv (AtlasParam × G4AxiomKind × ℕ × ConfigBound) g4AxiomIndexEquiv

/-- **Effective v5 Moving-Chart Atlas Search & Sentence Synthesis (`paper.tex` Prop 6.2,
lines 769–771)**:
Encapsulates the effective Gröbner-basis / Nullstellensatz / Adamczewski–Bell verification over
candidate polynomial presentations `code : ℕ` for `(g, n, d₀)` (`ℳ_α × PGL_{M+1} → ℋ_{g,n}`, moving
charts (a)–(c), canonical basis `(ω_k)` with `m₀ = 1`, separable annihilator `F_{k,n}` + truncation
mod `τ^{K₀}`), whose unbounded search `Nat.find` terminates and feeds into a computable sentence
builder outputting `encL1v (syn.sentence idx)`. -/
structure EffectiveAtlasSearch (p : ℕ) [Fact p.Prime] (syn : G4Syntax p) : Type where
  isValidPresentation : AtlasParam → ℕ → Prop
  [decValid : DecidableRel isValidPresentation]
  valid_computable : ComputablePred (fun x : AtlasParam × ℕ => isValidPresentation x.1 x.2)
  terminates : ∀ par : AtlasParam, ∃ code : ℕ, isValidPresentation par code
  buildCode : G4AxiomIndex → ℕ → ℕ
  buildCode_computable : Computable (fun x : G4AxiomIndex × ℕ => buildCode x.1 x.2)
  buildCode_spec : ∀ idx : G4AxiomIndex,
    buildCode idx (Nat.find (terminates idx.par)) = encL1v (syn.sentence idx)

/-- Recursive enumerability of `(G4)` from `EffectiveAtlasSearch` via Mathlib's `Computable.find`. -/
theorem G4_isRE (p : ℕ) [Fact p.Prime] (syn : G4Syntax p)
    (hSearch : EffectiveAtlasSearch p syn) :
    IsRETheory encL1v (theoryG4 p syn) := by
  let _ := hSearch.decValid
  have hfind : Computable (fun par : AtlasParam => Nat.find (hSearch.terminates par)) :=
    Computable.find hSearch.valid_computable hSearch.terminates
  have hpar : Computable (fun idx : G4AxiomIndex => idx.par) :=
    (Primrec.fst.comp (Primrec.of_equiv (e := g4AxiomIndexEquiv))).to_comp
  have hsent : Computable (fun idx : G4AxiomIndex => encL1v (syn.sentence idx)) :=
    (hSearch.buildCode_computable.comp
      (Computable.pair Computable.id (hfind.comp hpar))).of_eq fun idx =>
        hSearch.buildCode_spec idx
  have htrue : ComputablePred (fun _ : G4AxiomIndex => True) :=
    ⟨inferInstance, (Computable.const true).of_eq fun _ => rfl⟩
  refine (isRETheory_of_computable_enum encL1v (fun _ : G4AxiomIndex => True) htrue
    syn.sentence hsent).of_eq fun n => ?_
  simp [theoryG4, Set.mem_range]

/-- **Proposition 6.2 (`prop:re`, `paper.tex` lines 762–772)**:
`T_mc = T₀ ∪ (G3) ∪ (G4)` is a genuinely recursively enumerable set of `ℒ_1v`-sentences
(`IsRETheory encL1v (theoryTmc p syn)`):
- `T₀` is unconditionally r.e. (`T0_isRE`);
- `(G3)` is unconditionally r.e. via Hensel-Newton root counting mod `t^{2 ord_t(D) + 1}` (`G3_isRE`);
- `(G4)` is r.e. via unbounded effective atlas search `Computable.find` (`G4_isRE`). -/
theorem prop_6_2_Tmc_isRE (p : ℕ) [Fact p.Prime] (syn : G4Syntax p)
    (hSearch : EffectiveAtlasSearch p syn) :
    IsRETheory encL1v (theoryTmc p syn) :=
  isRETheory_union encL1v
    (isRETheory_union encL1v (T0_isRE p) (G3_isRE p))
    (G4_isRE p syn hSearch)

end G4AndTmcIsRE

end Proposition62RE

/-! ## Part 5: Theorem 6.3 (`thm:truth`) — Truth of `T_mc` in `F̂_0`, `F_0`, and `K_alg` -/

section Theorem63Truth

open FirstOrder FirstOrder.Language
open scoped FirstOrder

/-! ### Part 5A: Standard Models `T₀`, `(G3)`, and Canonical `L1v`-Embeddings `K_alg ↪ F_0 ↪ F̂_0` -/

section StandardModelsT0G3

theorem tFhat_ne_zero (p : ℕ) [Fact p.Prime] : tFhat p ≠ 0 := by
  intro h0
  have := congrArg (fun z : FhatField p => z.1.coeff 1) h0
  simp [tFhat, tHahn] at this

theorem tF0_ne_zero (p : ℕ) [Fact p.Prime] : tF0 p ≠ 0 := by
  intro h0
  have := congrArg (fun z : F0Field p => z.1.coeff 1) h0
  simp [tF0, tHahn] at this

theorem tKalg_ne_zero (p : ℕ) [Fact p.Prime] : tKalg p ≠ 0 := by
  intro h0
  have := congrArg (fun z : KalgField p => z.1.1.coeff 1) h0
  simp [tKalg, tF0, tHahn] at this

theorem valFhat_tFhat_lt_one (p : ℕ) [Fact p.Prime] : valFhat p (tFhat p) < 1 :=
  hahnVal_tHahn_lt_one p

theorem valF0_tF0_lt_one (p : ℕ) [Fact p.Prime] : valF0 p (tF0 p) < 1 :=
  hahnVal_tHahn_lt_one p

theorem valKalg_tKalg_lt_one (p : ℕ) [Fact p.Prime] : valKalg p (tKalg p) < 1 :=
  hahnVal_tHahn_lt_one p

theorem tFhat_mem_valRing (p : ℕ) [Fact p.Prime] : tFhat p ∈ ValRing (valFhat p) :=
  (valFhat_tFhat_lt_one p).le

theorem tF0_mem_valRing (p : ℕ) [Fact p.Prime] : tF0 p ∈ ValRing (valF0 p) :=
  (valF0_tF0_lt_one p).le

theorem tKalg_mem_valRing (p : ℕ) [Fact p.Prime] : tKalg p ∈ ValRing (valKalg p) :=
  (valKalg_tKalg_lt_one p).le

/-- **`F̂_0 ⊨ T₀`** (unconditional, `paper.tex` Theorem 6.3, line 781). -/
theorem Fhat_models_T0 (p : ℕ) [Fact p.Prime] :
    @Theory.Model L1v (FhatField p) (l1vStructure (valFhat p) (tFhat p)) (theoryT0 p) :=
  lang1vStructure_models_T0 (p := p) (valFhat p) (resField_Fp_Fhat p)
    (tFhat p) (tFhat_ne_zero p) (valFhat_tFhat_lt_one p)
    (fun ℓ hℓp hℓne => (Fhat_G2 p ℓ hℓp hℓne).1)
    (fun ℓ hℓp hℓne => (Fhat_G2 p ℓ hℓp hℓne).2)

/-- **`F_0 ⊨ T₀`** (unconditional, `paper.tex` Theorem 6.3, line 781). -/
theorem F0_models_T0 (p : ℕ) [Fact p.Prime] :
    @Theory.Model L1v (F0Field p) (l1vStructure (valF0 p) (tF0 p)) (theoryT0 p) :=
  lang1vStructure_models_T0 (p := p) (valF0 p) (resField_Fp_F0 p)
    (tF0 p) (tF0_ne_zero p) (valF0_tF0_lt_one p)
    (fun ℓ hℓp hℓne => (F0_G2 p ℓ hℓp hℓne).1)
    (fun ℓ hℓp hℓne => (F0_G2 p ℓ hℓp hℓne).2)

/-- **`K_alg ⊨ T₀`** (unconditional, `paper.tex` Theorem 6.3, line 781). -/
theorem Kalg_models_T0 (p : ℕ) [Fact p.Prime] :
    @Theory.Model L1v (KalgField p) (l1vStructure (valKalg p) (tKalg p)) (theoryT0 p) :=
  lang1vStructure_models_T0 (p := p) (valKalg p) (resField_Fp_Kalg p)
    (tKalg p) (tKalg_ne_zero p) (valKalg_tKalg_lt_one p)
    (fun ℓ hℓp hℓne => (Kalg_G2 p ℓ hℓp hℓne).1)
    (fun ℓ hℓp hℓne => (Kalg_G2 p ℓ hℓp hℓne).2)

/-- Identification of `polyFpToModel p (FhatField p)` with the canonical `𝔽_p[t] →+* F̂_0` map. -/
private lemma polyFpToModel_Fhat_eq (p : ℕ) [Fact p.Prime] :
    @polyFpToModel p _ (FhatField p) _ _ (l1vStructure (valFhat p) (tFhat p)) =
      (f0ToFhat p).comp ((ratFuncToF0 p).comp
        (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))) := by
  let _ : L1v.Structure (FhatField p) := l1vStructure (valFhat p) (tFhat p)
  have _ : CompatibleL1v (FhatField p) := compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)
  refine Polynomial.ringHom_ext' ?_ ?_
  · exact RingHom.ext fun a => by
      have h1 : ZMod.castHom (dvd_refl p) (FhatField p) a = (a.val : FhatField p) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val a]
        rw [map_natCast]
      have h2 : (f0ToFhat p) ((ratFuncToF0 p) (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))
          (Polynomial.C a))) = (a.val : FhatField p) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val a]
        simp only [map_natCast]
      simpa [polyFpToModel] using h1.trans h2.symm
  · change Polynomial.eval₂ (ZMod.castHom (dvd_refl p) (FhatField p)) (tFhat p) Polynomial.X =
      f0ToFhat p (ratFuncToF0 p (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X))
    rw [Polynomial.eval₂_X]
    apply Subtype.ext
    change tHahn p = embKm p 0 (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))
      (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X))
    have hX : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X = RatFunc.X :=
      RatFunc.algebraMap_X
    rw [hX, RatFunc.coe_X]
    change tHahn p = HahnSeries.embDomain _ (HahnSeries.single (1 : ℤ) (1 : ZMod p))
    rw [HahnSeries.embDomain_single]
    simp [tHahn, scaleZToQ]

/-- **`F̂_0 ⊨ (G3)`** (unconditional, `paper.tex` Theorem 6.3, line 781):
every root in `F̂_0` of a separable `Q ∈ 𝔽_p[t][X]` lies in `K_0 = 𝔽_p((t))` by
`root_in_K0_of_separable_Fhat`. -/
theorem Fhat_models_G3 (p : ℕ) [Fact p.Prime] :
    @Theory.Model L1v (FhatField p) (l1vStructure (valFhat p) (tFhat p)) (theoryG3 p) := by
  let _ : L1v.Structure (FhatField p) := l1vStructure (valFhat p) (tFhat p)
  have _ : CompatibleL1v (FhatField p) := compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)
  classical
  refine ⟨fun σ hσ => ?_⟩
  rcases hσ with ⟨Q, hQ_sep, rfl⟩
  rw [realize_g3Sentence]
  intro f hf
  -- Pull each `f i ∈ F̂_0` back to a root `g i ∈ K_0 = 𝔽_p((t))` via `root_in_K0_of_separable_Fhat`.
  have hpull : ∀ i : Fin (numRootsInLaurent p Q + 1),
      ∃ β : LaurentSeries (ZMod p),
        embKm p 0 β = (f i).1 ∧
        (Q.map (algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)))).eval β = 0 := fun i => by
    apply root_in_K0_of_separable_Fhat p Q hQ_sep
    rw [← polyFpToModel_Fhat_eq p]
    exact hf i
  choose g hg_emb hg_root using hpull
  have hQK0_ne : Q.map (algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p))) ≠ 0 := by
    have hcomp : algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) =
        (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))).comp
          (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) :=
      RingHom.ext fun x => IsScalarTower.algebraMap_apply (Polynomial (ZMod p))
        (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) x
    rw [hcomp, ← Polynomial.map_map]
    exact Polynomial.map_ne_zero hQ_sep.ne_zero
  let S : Finset (LaurentSeries (ZMod p)) :=
    (Q.map (algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)))).roots.toFinset
  let hfun : Fin (numRootsInLaurent p Q + 1) → S := fun i =>
    ⟨g i, by
      simp only [S, Multiset.mem_toFinset, Polynomial.mem_roots hQK0_ne, Polynomial.IsRoot]
      exact hg_root i⟩
  have hlt : Fintype.card S < Fintype.card (Fin (numRootsInLaurent p Q + 1)) := by
    simp only [Fintype.card_coe, Fintype.card_fin]
    change numRootsInLaurent p Q < numRootsInLaurent p Q + 1
    omega
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt hfun hlt
  have hfeq : f i = f j := by
    apply Subtype.ext
    have hgeq : g i = g j := congrArg Subtype.val heq
    rw [← hg_emb i, ← hg_emb j, hgeq]
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨i, j, hij, hfeq⟩
  · exact ⟨j, i, hji, hfeq.symm⟩

/-- Helper: universal `(G3)` descends along any `t`-preserving field embedding `F →+* E`. -/
private theorem models_G3_of_ringHom_t {p : ℕ} [Fact p.Prime]
    {F E : Type*} [Field F] [CharP F p] [L1v.Structure F] [CompatibleL1v F]
    [Field E] [CharP E p] [L1v.Structure E] [CompatibleL1v E]
    (ι : F →+* E) (hιt : ι (tConstVal F) = tConstVal E)
    (hE : E ⊨ theoryG3 p) : F ⊨ theoryG3 p := by
  refine ⟨fun σ hσ => ?_⟩
  rcases hσ with ⟨Q, hQ_sep, rfl⟩
  have hQ_E : E ⊨ g3Sentence p Q (numRootsInLaurent p Q) :=
    hE.realize_of_mem _ ⟨Q, hQ_sep, rfl⟩
  rw [realize_g3Sentence] at hQ_E ⊢
  intro f hf
  have hcomp : ι.comp (polyFpToModel p F) = polyFpToModel p E := by
    refine Polynomial.ringHom_ext' ?_ ?_
    · exact RingHom.ext fun a => by
        change ι (Polynomial.eval₂ (ZMod.castHom (dvd_refl p) F) (tConstVal F) (Polynomial.C a)) =
          Polynomial.eval₂ (ZMod.castHom (dvd_refl p) E) (tConstVal E) (Polynomial.C a)
        rw [Polynomial.eval₂_C, Polynomial.eval₂_C, ← ZMod.natCast_zmod_val a, map_natCast, map_natCast, map_natCast]
    · simp [polyFpToModel, hιt]
  obtain ⟨i, j, hij, heq⟩ := hQ_E (fun k => ι (f k)) fun k => by
    rw [← hcomp, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_hom, hf k, map_zero]
  exact ⟨i, j, hij, ι.injective heq⟩

/-- **`F_0 ⊨ (G3)`** (unconditional, `paper.tex` Theorem 6.3, line 781). -/
theorem F0_models_G3 (p : ℕ) [Fact p.Prime] :
    @Theory.Model L1v (F0Field p) (l1vStructure (valF0 p) (tF0 p)) (theoryG3 p) := by
  let _ : L1v.Structure (F0Field p) := l1vStructure (valF0 p) (tF0 p)
  have _ : CompatibleL1v (F0Field p) := compatibleL1v_ofSubring (ValRing (valF0 p)) (tF0 p)
  let _ : L1v.Structure (FhatField p) := l1vStructure (valFhat p) (tFhat p)
  have _ : CompatibleL1v (FhatField p) := compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)
  exact models_G3_of_ringHom_t (f0ToFhat p) rfl (Fhat_models_G3 p)

/-- **`K_alg ⊨ (G3)`** (unconditional, `paper.tex` Theorem 6.3, line 781). -/
theorem Kalg_models_G3 (p : ℕ) [Fact p.Prime] :
    @Theory.Model L1v (KalgField p) (l1vStructure (valKalg p) (tKalg p)) (theoryG3 p) := by
  let _ : L1v.Structure (KalgField p) := l1vStructure (valKalg p) (tKalg p)
  have _ : CompatibleL1v (KalgField p) := compatibleL1v_ofSubring (ValRing (valKalg p)) (tKalg p)
  let _ : L1v.Structure (F0Field p) := l1vStructure (valF0 p) (tF0 p)
  have _ : CompatibleL1v (F0Field p) := compatibleL1v_ofSubring (ValRing (valF0 p)) (tF0 p)
  exact models_G3_of_ringHom_t (kalgToF0 p) rfl (F0_models_G3 p)

/-- **`K_alg` is relatively algebraically closed in `F̂_0`** (transitivity of `(C1)` along
`K_alg ⊆ F_0 ⊆ F̂_0`). -/
theorem Kalg_isRelAlgClosed_in_Fhat (p : ℕ) [Fact p.Prime] :
    IsRelAlgClosed (kalgToFhat p).fieldRange := by
  intro α ⟨P, hP_ne, hP_root⟩
  have hle : (kalgToFhat p).fieldRange ≤ F0InFhat p := by
    rintro _ ⟨x, rfl⟩
    exact ⟨kalgToF0 p x, rfl⟩
  -- First, `α` is algebraic over `F_0 ⊆ F̂_0`, so `α ∈ F_0` by `F0_isRelAlgClosed_in_Fhat`.
  let ιKF : (kalgToFhat p).fieldRange →+* F0InFhat p :=
    Subfield.inclusion hle
  have halg_F0 : IsAlgebraic (F0InFhat p) α := by
    refine ⟨P.map ιKF, Polynomial.map_ne_zero hP_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hP_root
  obtain ⟨α₀, hα₀⟩ := F0_isRelAlgClosed_in_Fhat p α halg_F0
  -- Pull `P` back to `KalgSubfield p ≤ F0Field p` and apply `Kalg_isRelAlgClosed_in_F0`.
  let eF0 : F0Field p ≃+* F0InFhat p := RingEquiv.ofBijective (f0ToFhat p).rangeRestrictField
    ⟨fun a b h => (f0ToFhat p).injective (congrArg Subtype.val h),
     fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  let ιK : (kalgToFhat p).fieldRange →+* KalgSubfield p :=
    { toFun := fun z => ⟨eF0.symm (ιKF z), by
        rcases z.2 with ⟨x, hx⟩
        have heq : eF0.symm (ιKF z) = kalgToF0 p x := by
          apply eF0.injective
          rw [RingEquiv.apply_symm_apply]
          apply Subtype.ext
          exact hx.symm
        rw [heq]
        exact x.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hιK_inj : Function.Injective ιK := fun a b h => by
    apply Subtype.ext
    have h1 := congrArg (fun u : KalgSubfield p => (eF0 u.1).1) h
    have ha : (eF0 (ιK a).1).1 = a.1 := by
      change (eF0 (eF0.symm (ιKF a))).1 = a.1
      rw [RingEquiv.apply_symm_apply]; rfl
    have hb : (eF0 (ιK b).1).1 = b.1 := by
      change (eF0 (eF0.symm (ιKF b))).1 = b.1
      rw [RingEquiv.apply_symm_apply]; rfl
    rwa [ha, hb] at h1
  have halg_K : IsAlgebraic (KalgSubfield p) α₀ := by
    refine ⟨P.map ιK, Polynomial.map_ne_zero hP_ne, ?_⟩
    apply (f0ToFhat p).injective
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map,
      Polynomial.hom_eval₂ P ((algebraMap (KalgSubfield p) (F0Field p)).comp ιK) (f0ToFhat p) α₀]
    have hcomp : (f0ToFhat p).comp ((algebraMap (KalgSubfield p) (F0Field p)).comp ιK) =
        (kalgToFhat p).fieldRange.subtype := by
      refine RingHom.ext fun z => ?_
      change (eF0 (eF0.symm (ιKF z))).1 = z.1
      rw [RingEquiv.apply_symm_apply]; rfl
    rw [hcomp, hα₀]
    exact hP_root
  have hmem : α₀ ∈ KalgSubfield p := Kalg_isRelAlgClosed_in_F0 p α₀ halg_K
  exact ⟨⟨α₀, hmem⟩, hα₀⟩

/-- **Canonical `L1v`-embedding `K_alg ↪[L1v] F_0`** (unconditional, `paper.tex` Prop 2.5 + Thm 6.3). -/
def kalgEmbF0_L1v (p : ℕ) [Fact p.Prime] :
    let _ := l1vStructure (valKalg p) (tKalg p)
    let _ := l1vStructure (valF0 p) (tF0 p)
    KalgField p ↪[L1v] F0Field p := by
  let _ := l1vStructure (valKalg p) (tKalg p)
  let _ := l1vStructure (valF0 p) (tF0 p)
  have _ : CompatibleL1v (KalgField p) := compatibleL1v_ofSubring (ValRing (valKalg p)) (tKalg p)
  have _ : CompatibleL1v (F0Field p) := compatibleL1v_ofSubring (ValRing (valF0 p)) (tF0 p)
  have _ : KalgField p ⊨ theoryT0 p := Kalg_models_T0 p
  have _ : F0Field p ⊨ theoryT0 p := F0_models_T0 p
  have hrel : IsRelAlgClosed (kalgToF0 p).fieldRange := by
    have hEq : (kalgToF0 p).fieldRange = KalgSubfield p := by
      ext x; simp [kalgToF0]
    rw [hEq]
    exact Kalg_isRelAlgClosed_in_F0 p
  exact Classical.choose
    ((lvalEmb_lifts_to_l1v_iff_relAlgClosed (p := p) (kalgToF0 p) rfl (fun _ => Iff.rfl)).mpr hrel)

theorem kalgEmbF0_L1v_apply (p : ℕ) [Fact p.Prime] (x : KalgField p) :
    (kalgEmbF0_L1v p) x = kalgToF0 p x := by
  let _ := l1vStructure (valKalg p) (tKalg p)
  let _ := l1vStructure (valF0 p) (tF0 p)
  have _ : CompatibleL1v (KalgField p) := compatibleL1v_ofSubring (ValRing (valKalg p)) (tKalg p)
  have _ : CompatibleL1v (F0Field p) := compatibleL1v_ofSubring (ValRing (valF0 p)) (tF0 p)
  have _ : KalgField p ⊨ theoryT0 p := Kalg_models_T0 p
  have _ : F0Field p ⊨ theoryT0 p := F0_models_T0 p
  have hrel : IsRelAlgClosed (kalgToF0 p).fieldRange := by
    have hEq : (kalgToF0 p).fieldRange = KalgSubfield p := by
      ext x; simp [kalgToF0]
    rw [hEq]
    exact Kalg_isRelAlgClosed_in_F0 p
  exact congrFun (Classical.choose_spec
    ((lvalEmb_lifts_to_l1v_iff_relAlgClosed (p := p) (kalgToF0 p) rfl (fun _ => Iff.rfl)).mpr hrel)) x

/-- **Canonical `L1v`-embedding `F_0 ↪[L1v] F̂_0`** (unconditional, `paper.tex` Prop 2.5 + Thm 6.3). -/
def f0EmbFhat_L1v (p : ℕ) [Fact p.Prime] :
    let _ := l1vStructure (valF0 p) (tF0 p)
    let _ := l1vStructure (valFhat p) (tFhat p)
    F0Field p ↪[L1v] FhatField p := by
  let _ := l1vStructure (valF0 p) (tF0 p)
  let _ := l1vStructure (valFhat p) (tFhat p)
  have _ : CompatibleL1v (F0Field p) := compatibleL1v_ofSubring (ValRing (valF0 p)) (tF0 p)
  have _ : CompatibleL1v (FhatField p) := compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)
  have _ : F0Field p ⊨ theoryT0 p := F0_models_T0 p
  have _ : FhatField p ⊨ theoryT0 p := Fhat_models_T0 p
  have hrel : IsRelAlgClosed (f0ToFhat p).fieldRange := F0_isRelAlgClosed_in_Fhat p
  exact Classical.choose
    ((lvalEmb_lifts_to_l1v_iff_relAlgClosed (p := p) (f0ToFhat p) rfl (fun _ => Iff.rfl)).mpr hrel)

theorem f0EmbFhat_L1v_apply (p : ℕ) [Fact p.Prime] (x : F0Field p) :
    (f0EmbFhat_L1v p) x = f0ToFhat p x := by
  let _ := l1vStructure (valF0 p) (tF0 p)
  let _ := l1vStructure (valFhat p) (tFhat p)
  have _ : CompatibleL1v (F0Field p) := compatibleL1v_ofSubring (ValRing (valF0 p)) (tF0 p)
  have _ : CompatibleL1v (FhatField p) := compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)
  have _ : F0Field p ⊨ theoryT0 p := F0_models_T0 p
  have _ : FhatField p ⊨ theoryT0 p := Fhat_models_T0 p
  have hrel : IsRelAlgClosed (f0ToFhat p).fieldRange := F0_isRelAlgClosed_in_Fhat p
  exact congrFun (Classical.choose_spec
    ((lvalEmb_lifts_to_l1v_iff_relAlgClosed (p := p) (f0ToFhat p) rfl (fun _ => Iff.rfl)).mpr hrel)) x

/-- **Canonical `L1v`-embedding `K_alg ↪[L1v] F̂_0`** (composition of `kalgEmbF0_L1v` and `f0EmbFhat_L1v`). -/
def kalgEmbFhat_L1v (p : ℕ) [Fact p.Prime] :
    let _ := l1vStructure (valKalg p) (tKalg p)
    let _ := l1vStructure (valFhat p) (tFhat p)
    KalgField p ↪[L1v] FhatField p :=
  let _ := l1vStructure (valKalg p) (tKalg p)
  let _ := l1vStructure (valF0 p) (tF0 p)
  let _ := l1vStructure (valFhat p) (tFhat p)
  (f0EmbFhat_L1v p).comp (kalgEmbF0_L1v p)

theorem kalgEmbFhat_L1v_apply (p : ℕ) [Fact p.Prime] (x : KalgField p) :
    (kalgEmbFhat_L1v p) x = kalgToFhat p x := by
  change (f0EmbFhat_L1v p) ((kalgEmbF0_L1v p) x) = f0ToFhat p (kalgToF0 p x)
  rw [kalgEmbF0_L1v_apply, f0EmbFhat_L1v_apply]

end StandardModelsT0G3

/-! ### Part 5B: Unconditional Krasner & Openness Transfer Lemmas (`paper.tex` line 789) -/

section KrasnerOpennessTransfer

/-- **Separability of the Artin–Schreier polynomial `X^p - X - c`** over any char-`p` field:
its derivative is `-1 ≠ 0`. -/
theorem artinSchreier_separable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [CharP F p] (c : F) :
    (Polynomial.X ^ p - Polynomial.X - Polynomial.C c : Polynomial F).Separable := by
  have hder : (Polynomial.X ^ p - Polynomial.X - Polynomial.C c : Polynomial F).derivative = -1 := by
    simp [Polynomial.derivative_X_pow]
  refine ⟨0, -1, ?_⟩
  rw [hder]
  ring

/-- **Preservation of `c ∉ ℘(L')` under relatively algebraically closed extensions**
(`paper.tex` Theorem 6.3, line 789): if `L' ≤ L̂` is relatively algebraically closed, then
`c ∉ ℘(L') → (c : L̂) ∉ ℘(L̂)`. -/
theorem not_inWP_preserved_of_relAlgClosed {p : ℕ} [Fact p.Prime]
    {Lhat : Type*} [Field Lhat] [CharP Lhat p]
    (L' : Subfield Lhat) (hrel : IsRelAlgClosed L')
    {c : L'} (hc : ¬ InWP p c) :
    ¬ InWP p (c : Lhat) := by
  rintro ⟨y, hy⟩
  change y ^ p - y = (c : Lhat) at hy
  have hpoly : Polynomial.X ^ p - Polynomial.X - Polynomial.C c ≠ (0 : Polynomial L') := by
    have : CharP L' p := charP_subfield (p := p) L'
    exact (artinSchreier_separable c).ne_zero
  have hroot : (Polynomial.X ^ p - Polynomial.X - Polynomial.C c).eval₂ L'.subtype y = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    change y ^ p - y - (c : Lhat) = 0
    rw [hy, sub_self]
  have hy_mem : y ∈ L' := hrel y ⟨_, hpoly, hroot⟩
  apply hc
  refine ⟨⟨y, hy_mem⟩, Subtype.ext ?_⟩
  exact hy

/-- **Preservation of `c ∉ ℘(L')` under dense Henselian completions (Krasner's Lemma `(H2)`)**
(`paper.tex` Theorem 6.3, line 789): if `L' ≤ L̂` is dense and Henselian (rank-1 valuation `v`),
then `c ∉ ℘(L') → (c : L̂) ∉ ℘(L̂)`. -/
theorem not_inWP_preserved_of_dense_henselian {p : ℕ} [Fact p.Prime]
    {Lhat : Type*} [Field Lhat] [CharP Lhat p]
    (v : Valuation Lhat ℝ≥0)
    (L' : Subfield Lhat) [HenselianLocalRing (ValRing (restrictVal v L'))]
    (hdense : ∀ (x : Lhat) (γ : ℝ≥0), 0 < γ → ∃ a : L', v (x - (a : Lhat)) < γ)
    {c : L'} (hc : ¬ InWP p c) :
    ¬ InWP p (c : Lhat) := by
  have _ : CharP L' p := charP_subfield (p := p) L'
  rintro ⟨y, hy⟩
  change y ^ p - y = (c : Lhat) at hy
  let P : Polynomial L' := Polynomial.X ^ p - Polynomial.X - Polynomial.C c
  have hP_sep : P.Separable := artinSchreier_separable c
  have hP_root : Polynomial.aeval y P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_sub,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    change y ^ p - y - (c : Lhat) = 0
    rw [hy, sub_self]
  have hy_sep : IsSeparable L' y :=
    Polynomial.Separable.of_dvd hP_sep (minpoly.dvd L' y hP_root)
  have hy_mem : y ∈ L' := krasner_mem_of_dense_henselian v L'
    (fun x γ hγ => let ⟨a, ha⟩ := hdense x γ hγ; ⟨a.1, a.2, ha⟩) hy_sep
  apply hc
  refine ⟨⟨y, hy_mem⟩, Subtype.ext ?_⟩
  exact hy

/-- **Openness of `L \ ℘(L)` in any Henselian valued field of char `p`**
(`paper.tex` Theorem 6.3, line 789: since `℘(L) ⊇ 𝔪_L`):
if `c ∉ ℘(L)` and `v(c' - c) < 1`, then `c' ∉ ℘(L)`. -/
theorem not_inWP_open_of_henselian {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] [CharP L p]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation L Γ₀) [HenselianLocalRing (ValRing v)]
    {c c' : L} (hc : ¬ InWP p c) (hlt : v (c' - c) < 1) :
    ¬ InWP p c' := by
  rintro ⟨y', hy'⟩
  obtain ⟨u, _, hu⟩ := as_mem_range_of_val_lt_one (p := p) v hlt
  apply hc
  refine ⟨y' - u, ?_⟩
  change (y' - u) ^ p - (y' - u) = c
  rw [sub_pow_char]
  have hy1 : y' ^ p - y' = c' := hy'
  have hu1 : u ^ p - u = c' - c := hu
  linear_combination hy1 - hu1

end KrasnerOpennessTransfer

/-! ### Part 5C: Analytic Truth of `(G4)` in `F̂_0`, `F_0`, `K_alg` via `Section5.{thm_disc,thm_circle,thm_pole}` -/

section Theorem63G4AndMain

/-- Concrete Section-5 analytic realization of an admissible `DiscConfigData` over `F̂_0`,
connecting Section 4's bounded certificate (`cfg.hyp`) to `Section5.thm_disc` (`paper.tex` line 783). -/
structure DiscAnalyticModel (p : ℕ) [Fact p.Prime]
    (cfg : DiscConfigData p (@valOfModelT0 p (FhatField p) _ (l1vStructure (valFhat p) (tFhat p))
      (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p))) where
  K : Type
  [normedK : NormedField K]
  [charPK : CharP K p]
  [perfK : PerfectField K]
  [completeK : CompleteSpace K]
  [ultraK : IsUltrametricDist K]
  K' : Type
  [normedK' : NormedField K']
  [charPK' : CharP K' p]
  [algKK' : Algebra K K']
  [finKK' : FiniteDimensional K K']
  [galKK' : IsGalois K K']
  [completeK' : CompleteSpace K']
  [ultraK' : IsUltrametricDist K']
  L' : Type
  [normedL' : NormedField L']
  [charPL' : CharP L' p]
  [algKL' : Algebra K L']
  [algK'L' : Algebra K' L']
  [tower : IsScalarTower K K' L']
  [finKL' : FiniteDimensional K L']
  [completeL' : CompleteSpace L']
  [ultraL' : IsUltrametricDist L']
  [algZModL' : Algebra (ZMod p) L']
  hiso_KK' : ∀ x : K, ‖algebraMap K K' x‖ = ‖x‖
  hiso_K'L' : ∀ x : K', ‖algebraMap K' L' x‖ = ‖x‖
  hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖
  tK : K
  htK : ‖tK‖ = Real.exp (-1)
  TU : Section5.TameUniformizer p K K' tK
  T_tate : Section5.TateResidueTrace p K L' tK
  D : Section5.SemilinearOpenDisc K K'
  f : Fin cfg.r → Section5.OpenDiscAnalytic L' 0
  B : Finset K'
  /-- Non-splitting of every `f_j` on `D_{L'}` from `cfg.hyp` (Lemma 3.7 + Thm 4.10 / Cor 4.13 / Rem 4.15). -/
  nosplit : ∀ j : Fin cfg.r, ¬ Section5.SplitsAnalytically p (f j)
  /-- Point evaluation map from `K`-points of `D` to `cfg.Pt`, transferring `inDisc`, `eVal ≠ 0`, and `fVal`. -/
  toPt : K' → cfg.Pt
  toPt_inDisc : ∀ w : K', D.IsKPoint w → cfg.inDisc (toPt w)
  toPt_eVal_ne : ∀ w : K', D.IsKPoint w → w ∉ B → cfg.eVal (toPt w) ≠ 0
  toPt_notInWP : ∀ (w : K') (j : Fin cfg.r), D.IsKPoint w →
    ¬ Section5.InWP p ((f j).eval (algebraMap K' L' w)) → ¬ InWP p (cfg.fVal j (toPt w))

attribute [instance] DiscAnalyticModel.normedK DiscAnalyticModel.charPK DiscAnalyticModel.perfK
  DiscAnalyticModel.completeK DiscAnalyticModel.ultraK DiscAnalyticModel.normedK'
  DiscAnalyticModel.charPK' DiscAnalyticModel.algKK' DiscAnalyticModel.finKK'
  DiscAnalyticModel.galKK' DiscAnalyticModel.completeK' DiscAnalyticModel.ultraK'
  DiscAnalyticModel.normedL' DiscAnalyticModel.charPL' DiscAnalyticModel.algKL'
  DiscAnalyticModel.algK'L' DiscAnalyticModel.tower DiscAnalyticModel.finKL'
  DiscAnalyticModel.completeL' DiscAnalyticModel.ultraL' DiscAnalyticModel.algZModL'

/-- **Theorem 6.3 (`Ψ_disc` / `Ψ_circ` in `F̂_0`, directly invoking `Section5.thm_disc`)**. -/
theorem Fhat_disc_conclusion (p : ℕ) [Fact p.Prime]
    (cfg : DiscConfigData p (@valOfModelT0 p (FhatField p) _ (l1vStructure (valFhat p) (tFhat p))
      (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p)))
    (M : DiscAnalyticModel p cfg) :
    cfg.Conclusion := by
  obtain ⟨w, hw_pt, hw_notB, hw_wp⟩ :=
    Section5.thm_disc M.hiso_KK' M.hiso_K'L' M.hiso_G M.htK M.TU M.T_tate M.D M.f M.B M.nosplit
  exact ⟨M.toPt w, M.toPt_inDisc w hw_pt, M.toPt_eVal_ne w hw_pt hw_notB,
    fun j => M.toPt_notInWP w j hw_pt (hw_wp j)⟩

/-- Concrete Section-5 analytic realization of an admissible `AnnulusConfigData` over `F̂_0`,
combining `Section5.thm_circle` (picking a `G`-stable residue class `D` of a circle `η_γ`) with
`Section5.thm_disc` (via cases `(I)` and `(II)` of `paper.tex` line 785). -/
structure AnnulusAnalyticModel (p : ℕ) [Fact p.Prime]
    (cfg : AnnulusConfigData p (@valOfModelT0 p (FhatField p) _ (l1vStructure (valFhat p) (tFhat p))
      (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p))) where
  K : Type
  [normedK : NormedField K]
  [charPK : CharP K p]
  [perfK : PerfectField K]
  [completeK : CompleteSpace K]
  [ultraK : IsUltrametricDist K]
  K' : Type
  [normedK' : NormedField K']
  [charPK' : CharP K' p]
  [algKK' : Algebra K K']
  [finKK' : FiniteDimensional K K']
  [galKK' : IsGalois K K']
  [completeK' : CompleteSpace K']
  [ultraK' : IsUltrametricDist K']
  L' : Type
  [normedL' : NormedField L']
  [charPL' : CharP L' p]
  [algKL' : Algebra K L']
  [algK'L' : Algebra K' L']
  [tower : IsScalarTower K K' L']
  [finKL' : FiniteDimensional K L']
  [completeL' : CompleteSpace L']
  [ultraL' : IsUltrametricDist L']
  [algZModL' : Algebra (ZMod p) L']
  hiso_KK' : ∀ x : K, ‖algebraMap K K' x‖ = ‖x‖
  hiso_K'L' : ∀ x : K', ‖algebraMap K' L' x‖ = ‖x‖
  hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖
  tK : K
  htK : ‖tK‖ = Real.exp (-1)
  TU : Section5.TameUniformizer p K K' tK
  T_tate : Section5.TateResidueTrace p K L' tK
  lam : ℝ
  α : ℝ
  β : ℝ
  hα_pos : 0 < α
  hαβ : α < β
  hβ_lt : β < lam
  A : Section5.BranchPreservingAnnulus K K' lam
  /-- For any circle `(γ, b, τ, D)` with `α < γ < β` supplied by `Section5.thm_circle`, restriction
  of `f_1, ..., f_r` to `D` yields analytic functions with no analytic splitting (from `cfg.hyp`
  cases `(I)` and `(II)` via Lemmas 4.2, 4.3, 3.7(2), Cor 4.13) and `K`-points landing in `cfg.Pt`
  within the annulus `(radLo, radHi)`. -/
  onCircleDisc : ∀ (γ : ℝ) (b τ : K') (D : Section5.SemilinearOpenDisc K K'),
    α < γ → γ < β → b ≠ 0 → Section5.addVal b = γ → ‖τ‖ = 1 →
    ∃ (f : Fin cfg.r → Section5.OpenDiscAnalytic L' 0) (B : Finset K') (toPt : K' → cfg.Pt),
      (∀ j : Fin cfg.r, ¬ Section5.SplitsAnalytically p (f j)) ∧
      (∀ w : K', D.IsKPoint w →
        (cfg.radLo : cfg.ΓL) < cfg.coordVal (toPt w) ∧
        cfg.coordVal (toPt w) < (cfg.radHi : cfg.ΓL)) ∧
      (∀ w : K', D.IsKPoint w → w ∉ B → cfg.eVal (toPt w) ≠ 0) ∧
      (∀ (w : K') (j : Fin cfg.r), D.IsKPoint w →
        ¬ Section5.InWP p ((f j).eval (algebraMap K' L' w)) → ¬ InWP p (cfg.fVal j (toPt w)))

attribute [instance] AnnulusAnalyticModel.normedK AnnulusAnalyticModel.charPK
  AnnulusAnalyticModel.perfK AnnulusAnalyticModel.completeK AnnulusAnalyticModel.ultraK
  AnnulusAnalyticModel.normedK' AnnulusAnalyticModel.charPK' AnnulusAnalyticModel.algKK'
  AnnulusAnalyticModel.finKK' AnnulusAnalyticModel.galKK' AnnulusAnalyticModel.completeK'
  AnnulusAnalyticModel.ultraK' AnnulusAnalyticModel.normedL' AnnulusAnalyticModel.charPL'
  AnnulusAnalyticModel.algKL' AnnulusAnalyticModel.algK'L' AnnulusAnalyticModel.tower
  AnnulusAnalyticModel.finKL' AnnulusAnalyticModel.completeL' AnnulusAnalyticModel.ultraL'
  AnnulusAnalyticModel.algZModL'

/-- **Theorem 6.3 (`Ψ_ann` in `F̂_0`, directly invoking `Section5.thm_circle` then `Section5.thm_disc`)**. -/
theorem Fhat_annulus_conclusion (p : ℕ) [Fact p.Prime]
    (cfg : AnnulusConfigData p (@valOfModelT0 p (FhatField p) _ (l1vStructure (valFhat p) (tFhat p))
      (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p)))
    (M : AnnulusAnalyticModel p cfg) :
    cfg.Conclusion := by
  obtain ⟨γ, b, τ, D, hαγ, hγβ, hb0, hadd_b, hτ1, _, _⟩ :=
    Section5.thm_circle M.hiso_KK' M.hiso_G M.htK M.TU M.A M.hα_pos M.hαβ M.hβ_lt
  obtain ⟨f, B, toPt, hnosplit, hrad, heVal, hwp⟩ :=
    M.onCircleDisc γ b τ D hαγ hγβ hb0 hadd_b hτ1
  obtain ⟨w, hw_pt, hw_notB, hw_wp⟩ :=
    Section5.thm_disc M.hiso_KK' M.hiso_K'L' M.hiso_G M.htK M.TU M.T_tate D f B hnosplit
  exact ⟨toPt w, (hrad w hw_pt).1, (hrad w hw_pt).2, heVal w hw_pt hw_notB,
    fun j => hwp w j hw_pt (hw_wp j)⟩

/-- Concrete Section-5 analytic realization of an admissible `PoleConfigData` over `F̂_0`,
connecting directly to `Section5.thm_pole` (`paper.tex` line 787). -/
structure PoleAnalyticModel (p : ℕ) [Fact p.Prime]
    (cfg : PoleConfigData p (@valOfModelT0 p (FhatField p) _ (l1vStructure (valFhat p) (tFhat p))
      (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p))) where
  K : Type
  [normedK : NormedField K]
  [charPK : CharP K p]
  [perfK : PerfectField K]
  [completeK : CompleteSpace K]
  [ultraK : IsUltrametricDist K]
  L' : Type
  [normedL' : NormedField L']
  [charPL' : CharP L' p]
  [algKL' : Algebra K L']
  [finKL' : FiniteDimensional K L']
  [completeL' : CompleteSpace L']
  [ultraL' : IsUltrametricDist L']
  [algZModL' : Algebra (ZMod p) L']
  tK : K
  T_tate : Section5.TateResidueTrace p K L' tK
  ρ₀ : ℝ
  pt : {x : K // ‖x‖ < Real.exp (-ρ₀)} → cfg.Pt
  pt_inj : Function.Injective pt
  T_val : cfg.Pt → K
  hT_val : ∀ x : {x : K // ‖x‖ < Real.exp (-ρ₀)}, T_val (pt x) = x.1
  u_coord : Fin (cfg.embedDimM + 1) → cfg.Pt → K
  u_series : Fin (cfg.embedDimM + 1) → Section5.OpenDiscAnalytic K ρ₀
  hu_zero : ∀ k : Fin (cfg.embedDimM + 1), (u_series k).coeff 0 = 0
  hu_eq : ∀ (k : Fin (cfg.embedDimM + 1)) (x : {x : K // ‖x‖ < Real.exp (-ρ₀)}),
    u_coord k (pt x) = (u_series k).eval x.1
  f : Fin cfg.r → cfg.Pt → L'
  c : Fin cfg.r → L'
  T_polar : Fin cfg.r → Polynomial L'
  hT_zero : ∀ j : Fin cfg.r, (T_polar j).coeff 0 = 0
  hT_supp : ∀ j : Fin cfg.r, ∀ k ∈ (T_polar j).support, ¬ p ∣ k
  r_ser : Fin cfg.r → Section5.OpenDiscAnalytic L' ρ₀
  hr_zero : ∀ j : Fin cfg.r, (r_ser j).coeff 0 = 0
  hf_laurent : ∀ (j : Fin cfg.r) (x : {x : K // ‖x‖ < Real.exp (-ρ₀)}), x.1 ≠ 0 →
    Section5.InWP p (f j (pt x) - (c j + (T_polar j).eval (algebraMap K L' x.1)⁻¹ +
      (r_ser j).eval (algebraMap K L' x.1)))
  hnondeg : ∀ j : Fin cfg.r, T_polar j ≠ 0 ∨ ¬ Section5.InWP p (c j)
  γ₁ : ℝ
  B : Finset cfg.Pt
  hT_prox : ∀ w : cfg.Pt, T_val w ≠ 0 → γ₁ < Section5.addVal (T_val w) →
    (@valOfModelT0 p (FhatField p) _ (l1vStructure (valFhat p) (tFhat p))
      (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p)) (cfg.T0Val w) <
    (@valOfModelT0 p (FhatField p) _ (l1vStructure (valFhat p) (tFhat p))
      (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p)) cfg.g1
  hu_prox : ∀ (w : cfg.Pt) (k : Fin (cfg.embedDimM + 1)), ‖u_coord k w‖ < Real.exp (-γ₁) →
    (@valOfModelT0 p (FhatField p) _ (l1vStructure (valFhat p) (tFhat p))
      (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p)) (cfg.uCoord w k) <
    (@valOfModelT0 p (FhatField p) _ (l1vStructure (valFhat p) (tFhat p))
      (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p)) cfg.g1
  he_ne : ∀ w : cfg.Pt, w ∉ B → cfg.eVal w ≠ 0
  hwp : ∀ (w : cfg.Pt) (j : Fin cfg.r), ¬ Section5.InWP p (f j w) → ¬ InWP p (cfg.fVal j w)

attribute [instance] PoleAnalyticModel.normedK PoleAnalyticModel.charPK PoleAnalyticModel.perfK
  PoleAnalyticModel.completeK PoleAnalyticModel.ultraK PoleAnalyticModel.normedL'
  PoleAnalyticModel.charPL' PoleAnalyticModel.algKL' PoleAnalyticModel.finKL'
  PoleAnalyticModel.completeL' PoleAnalyticModel.ultraL' PoleAnalyticModel.algZModL'

/-- **Theorem 6.3 (`Ψ_pole` in `F̂_0`, directly invoking `Section5.thm_pole`)**. -/
theorem Fhat_pole_conclusion (p : ℕ) [Fact p.Prime]
    (cfg : PoleConfigData p (@valOfModelT0 p (FhatField p) _ (l1vStructure (valFhat p) (tFhat p))
      (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p)))
    (M : PoleAnalyticModel p cfg) :
    cfg.Conclusion := by
  obtain ⟨w, hw_notB, hw_Tne, hw_Tadd, hw_u, hw_wp⟩ :=
    Section5.thm_pole M.T_tate M.pt M.pt_inj M.T_val M.hT_val M.u_coord M.u_series
      M.hu_zero M.hu_eq M.f M.c M.T_polar M.hT_zero M.hT_supp M.r_ser M.hr_zero
      M.hf_laurent M.hnondeg M.γ₁ M.B
  exact ⟨w, M.hT_prox w hw_Tne hw_Tadd, fun k => M.hu_prox w k (hw_u k),
    M.he_ne w hw_notB, fun j => M.hwp w j (hw_wp j)⟩

/-- **Analytic Realization Bridge for `(G4)` over `F̂_0`** (`paper.tex` Theorem 6.3, lines 783–787):
assigns to every admissible `(G4)` configuration over `F̂_0` its Section-5 analytic realization
(`DiscAnalyticModel`, `AnnulusAnalyticModel`, or `PoleAnalyticModel`), from which `Section5.thm_disc`,
`Section5.thm_circle`, and `Section5.thm_pole` deduce `F̂_0 ⊨ (G4)`! -/
structure G4AnalyticRealization (p : ℕ) [Fact p.Prime] (syn : G4Syntax p)
    (sem : G4Semantics.{0} p syn) where
  realizeDisc : ∀ (idx : G4AxiomIndex), (idx.kind = .disc ∨ idx.kind = .circ) →
    ∀ cfg : DiscConfigData p (@valOfModelT0 p (FhatField p) _
      (l1vStructure (valFhat p) (tFhat p))
      (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p)),
      sem.AdmissibleDisc idx _ cfg → Nonempty (DiscAnalyticModel p cfg)
  realizeAnnulus : ∀ (idx : G4AxiomIndex), idx.kind = .ann →
    ∀ cfg : AnnulusConfigData p (@valOfModelT0 p (FhatField p) _
      (l1vStructure (valFhat p) (tFhat p))
      (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p)),
      sem.AdmissibleAnnulus idx _ cfg → Nonempty (AnnulusAnalyticModel p cfg)
  realizePole : ∀ (idx : G4AxiomIndex), idx.kind = .pole →
    ∀ cfg : PoleConfigData p (@valOfModelT0 p (FhatField p) _
      (l1vStructure (valFhat p) (tFhat p))
      (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p)),
      sem.AdmissiblePole idx _ cfg → Nonempty (PoleAnalyticModel p cfg)

/-- **`F̂_0 ⊨ (G4)`** (combining `G4Semantics` with `Section5.{thm_disc, thm_circle, thm_pole}`). -/
theorem Fhat_models_G4 (p : ℕ) [Fact p.Prime] (syn : G4Syntax p)
    (sem : G4Semantics.{0} p syn) (real : G4AnalyticRealization p syn sem) :
    @Theory.Model L1v (FhatField p) (l1vStructure (valFhat p) (tFhat p)) (theoryG4 p syn) := by
  let _ : L1v.Structure (FhatField p) := l1vStructure (valFhat p) (tFhat p)
  have _ : CompatibleL1v (FhatField p) := compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)
  have _ : FhatField p ⊨ theoryT0 p := Fhat_models_T0 p
  refine ⟨fun σ hσ => ?_⟩
  rcases hσ with ⟨idx, rfl⟩
  cases hkind : idx.kind with
  | disc =>
    rw [sem.realize_disc idx (Or.inl hkind) (FhatField p)]
    intro cfg hadm
    obtain ⟨M⟩ := real.realizeDisc idx (Or.inl hkind) cfg hadm
    exact Fhat_disc_conclusion p cfg M
  | circ =>
    rw [sem.realize_disc idx (Or.inr hkind) (FhatField p)]
    intro cfg hadm
    obtain ⟨M⟩ := real.realizeDisc idx (Or.inr hkind) cfg hadm
    exact Fhat_disc_conclusion p cfg M
  | ann =>
    rw [sem.realize_ann idx hkind (FhatField p)]
    intro cfg hadm
    obtain ⟨M⟩ := real.realizeAnnulus idx hkind cfg hadm
    exact Fhat_annulus_conclusion p cfg M
  | pole =>
    rw [sem.realize_pole idx hkind (FhatField p)]
    intro cfg hadm
    obtain ⟨M⟩ := real.realizePole idx hkind cfg hadm
    exact Fhat_pole_conclusion p cfg M

/-- **Theorem 6.3 (`thm:truth` for `F̂_0`)**: `(F̂_0, t) ⊨ T_mc`. -/
theorem thm_6_3_Fhat_models_Tmc (p : ℕ) [Fact p.Prime] (syn : G4Syntax p)
    (sem : G4Semantics.{0} p syn) (real : G4AnalyticRealization p syn sem) :
    @Theory.Model L1v (FhatField p) (l1vStructure (valFhat p) (tFhat p)) (theoryTmc p syn) :=
  let _ := l1vStructure (valFhat p) (tFhat p)
  model_Tmc_of_parts (Fhat_models_T0 p) (Fhat_models_G3 p) (Fhat_models_G4 p syn sem real)

/-- **Dense Henselian Subfield Transfer Data (`paper.tex` Theorem 6.3, line 789)** for
`F ∈ {F_0, K_alg}` inside `F̂_0`:
encapsulates base change of a `(G4)` configuration from `F` to `F̂_0` (preserving admissibility via
`IsRelAlgClosed` and `not_inWP_preserved_of_relAlgClosed`) together with smooth-point density of
`C(F)` in `C(F̂_0)` (implicit function theorem over dense Henselian `F`), using our unconditional
`not_inWP_open_of_henselian` to pull `f_j(w') ∉ ℘(L'F̂_0) ⊇ ℘(L')` back to `F`! -/
structure G4DenseTransfer (p : ℕ) [Fact p.Prime] (syn : G4Syntax p)
    (sem : G4Semantics.{0} p syn)
    (F : Type) [Field F] [L1v.Structure F] [CompatibleL1v F] [hT0 : F ⊨ theoryT0 p] where
  /-- Base change + smooth-point approximation for `Ψ_disc` / `Ψ_circ` from `F` to `F̂_0`. -/
  transferDisc : ∀ (idx : G4AxiomIndex), (idx.kind = .disc ∨ idx.kind = .circ) →
    ∀ cfgF : DiscConfigData p (valOfModelT0 p F),
      sem.AdmissibleDisc idx (valOfModelT0 p F) cfgF →
      ∃ cfgHat : DiscConfigData p (@valOfModelT0 p (FhatField p) _
        (l1vStructure (valFhat p) (tFhat p))
        (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p)),
        sem.AdmissibleDisc idx _ cfgHat ∧
        -- Smooth-point density of `C(F)` in `C(F̂_0)` near `w ∈ C(F̂_0)` + openness of `∉ ℘(L'F̂_0)`:
        (∀ w : cfgHat.Pt, cfgHat.inDisc w → cfgHat.eVal w ≠ 0 →
          (∀ j : Fin cfgHat.r, ¬ InWP p (cfgHat.fVal j w)) →
          ∃ (w' : cfgF.Pt) (ιL : cfgF.L' →+* cfgHat.L') (eIdx : Fin cfgF.r ≃ Fin cfgHat.r),
            cfgF.inDisc w' ∧ cfgF.eVal w' ≠ 0 ∧
            ∀ j : Fin cfgF.r, cfgHat.vL (ιL (cfgF.fVal j w') - cfgHat.fVal (eIdx j) w) < 1)
  /-- Base change + smooth-point approximation for `Ψ_ann` from `F` to `F̂_0`. -/
  transferAnnulus : ∀ (idx : G4AxiomIndex), idx.kind = .ann →
    ∀ cfgF : AnnulusConfigData p (valOfModelT0 p F),
      sem.AdmissibleAnnulus idx (valOfModelT0 p F) cfgF →
      ∃ cfgHat : AnnulusConfigData p (@valOfModelT0 p (FhatField p) _
        (l1vStructure (valFhat p) (tFhat p))
        (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p)),
        sem.AdmissibleAnnulus idx _ cfgHat ∧
        (∀ w : cfgHat.Pt, (cfgHat.radLo : cfgHat.ΓL) < cfgHat.coordVal w →
          cfgHat.coordVal w < (cfgHat.radHi : cfgHat.ΓL) → cfgHat.eVal w ≠ 0 →
          (∀ j : Fin cfgHat.r, ¬ InWP p (cfgHat.fVal j w)) →
          ∃ (w' : cfgF.Pt) (ιL : cfgF.L' →+* cfgHat.L') (eIdx : Fin cfgF.r ≃ Fin cfgHat.r),
            (cfgF.radLo : cfgF.ΓL) < cfgF.coordVal w' ∧
            cfgF.coordVal w' < (cfgF.radHi : cfgF.ΓL) ∧ cfgF.eVal w' ≠ 0 ∧
            ∀ j : Fin cfgF.r, cfgHat.vL (ιL (cfgF.fVal j w') - cfgHat.fVal (eIdx j) w) < 1)
  /-- Base change + smooth-point approximation for `Ψ_pole` from `F` to `F̂_0`. -/
  transferPole : ∀ (idx : G4AxiomIndex), idx.kind = .pole →
    ∀ cfgF : PoleConfigData p (valOfModelT0 p F),
      sem.AdmissiblePole idx (valOfModelT0 p F) cfgF →
      ∃ cfgHat : PoleConfigData p (@valOfModelT0 p (FhatField p) _
        (l1vStructure (valFhat p) (tFhat p))
        (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p)),
        sem.AdmissiblePole idx _ cfgHat ∧
        (∀ w : cfgHat.Pt,
          (@valOfModelT0 p (FhatField p) _ (l1vStructure (valFhat p) (tFhat p))
            (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p)) (cfgHat.T0Val w) <
            (@valOfModelT0 p (FhatField p) _ (l1vStructure (valFhat p) (tFhat p))
              (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p)) cfgHat.g1 →
          (∀ k : Fin (cfgHat.embedDimM + 1),
            (@valOfModelT0 p (FhatField p) _ (l1vStructure (valFhat p) (tFhat p))
              (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p)) (cfgHat.uCoord w k) <
            (@valOfModelT0 p (FhatField p) _ (l1vStructure (valFhat p) (tFhat p))
              (compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)) (Fhat_models_T0 p)) cfgHat.g1) →
          cfgHat.eVal w ≠ 0 →
          (∀ j : Fin cfgHat.r, ¬ InWP p (cfgHat.fVal j w)) →
          ∃ (w' : cfgF.Pt) (ιL : cfgF.L' →+* cfgHat.L') (eIdx : Fin cfgF.r ≃ Fin cfgHat.r),
            valOfModelT0 p F (cfgF.T0Val w') < valOfModelT0 p F cfgF.g1 ∧
            (∀ k : Fin (cfgF.embedDimM + 1),
              valOfModelT0 p F (cfgF.uCoord w' k) < valOfModelT0 p F cfgF.g1) ∧
            cfgF.eVal w' ≠ 0 ∧
            ∀ j : Fin cfgF.r, cfgHat.vL (ιL (cfgF.fVal j w') - cfgHat.fVal (eIdx j) w) < 1)

/-- Generic descent of `(G4)` from `F̂_0` to any dense Henselian subfield `F` with `G4DenseTransfer`,
explicitly applying our unconditional openness lemma `not_inWP_open_of_henselian` (`paper.tex` line 789)! -/
theorem models_G4_of_denseTransfer {p : ℕ} [Fact p.Prime] {syn : G4Syntax p}
    {sem : G4Semantics.{0} p syn}
    {F : Type} [Field F] [L1v.Structure F] [CompatibleL1v F] [F ⊨ theoryT0 p]
    (hFhat : @Theory.Model L1v (FhatField p) (l1vStructure (valFhat p) (tFhat p)) (theoryG4 p syn))
    (tr : G4DenseTransfer p syn sem F) :
    F ⊨ theoryG4 p syn := by
  let _ : L1v.Structure (FhatField p) := l1vStructure (valFhat p) (tFhat p)
  have _ : CompatibleL1v (FhatField p) := compatibleL1v_ofSubring (ValRing (valFhat p)) (tFhat p)
  have _ : FhatField p ⊨ theoryT0 p := Fhat_models_T0 p
  -- Helper: `¬ InWP p (ιL x) → ¬ InWP p x` (since `ιL (y^p - y) = (ιL y)^p - ιL y`).
  have hpull_wp : ∀ {A B : Type} [Field A] [Field B] (ι : A →+* B) (x : A),
      ¬ InWP p (ι x) → ¬ InWP p x := by
    intro A B _ _ ι x hnot ⟨y, hy⟩
    apply hnot
    refine ⟨ι y, ?_⟩
    change (ι y) ^ p - ι y = ι x
    rw [← map_pow, ← map_sub]
    exact congrArg ι hy
  refine ⟨fun σ hσ => ?_⟩
  rcases hσ with ⟨idx, rfl⟩
  have hHat_idx : FhatField p ⊨ syn.sentence idx := hFhat.realize_of_mem _ ⟨idx, rfl⟩
  cases hkind : idx.kind with
  | disc =>
    rw [sem.realize_disc idx (Or.inl hkind) F]
    rw [sem.realize_disc idx (Or.inl hkind) (FhatField p)] at hHat_idx
    intro cfgF hadmF
    obtain ⟨cfgHat, hadmHat, happrox⟩ := tr.transferDisc idx (Or.inl hkind) cfgF hadmF
    obtain ⟨w, hw_disc, hw_e, hw_wp⟩ := hHat_idx cfgHat hadmHat
    obtain ⟨w', ιL, eIdx, hw'_disc, hw'_e, hclose⟩ := happrox w hw_disc hw_e hw_wp
    refine ⟨w', hw'_disc, hw'_e, fun j => ?_⟩
    exact hpull_wp ιL (cfgF.fVal j w')
      (not_inWP_open_of_henselian cfgHat.vL (hw_wp (eIdx j)) (hclose j))
  | circ =>
    rw [sem.realize_disc idx (Or.inr hkind) F]
    rw [sem.realize_disc idx (Or.inr hkind) (FhatField p)] at hHat_idx
    intro cfgF hadmF
    obtain ⟨cfgHat, hadmHat, happrox⟩ := tr.transferDisc idx (Or.inr hkind) cfgF hadmF
    obtain ⟨w, hw_disc, hw_e, hw_wp⟩ := hHat_idx cfgHat hadmHat
    obtain ⟨w', ιL, eIdx, hw'_disc, hw'_e, hclose⟩ := happrox w hw_disc hw_e hw_wp
    refine ⟨w', hw'_disc, hw'_e, fun j => ?_⟩
    exact hpull_wp ιL (cfgF.fVal j w')
      (not_inWP_open_of_henselian cfgHat.vL (hw_wp (eIdx j)) (hclose j))
  | ann =>
    rw [sem.realize_ann idx hkind F]
    rw [sem.realize_ann idx hkind (FhatField p)] at hHat_idx
    intro cfgF hadmF
    obtain ⟨cfgHat, hadmHat, happrox⟩ := tr.transferAnnulus idx hkind cfgF hadmF
    obtain ⟨w, hw_lo, hw_hi, hw_e, hw_wp⟩ := hHat_idx cfgHat hadmHat
    obtain ⟨w', ιL, eIdx, hw'_lo, hw'_hi, hw'_e, hclose⟩ := happrox w hw_lo hw_hi hw_e hw_wp
    refine ⟨w', hw'_lo, hw'_hi, hw'_e, fun j => ?_⟩
    exact hpull_wp ιL (cfgF.fVal j w')
      (not_inWP_open_of_henselian cfgHat.vL (hw_wp (eIdx j)) (hclose j))
  | pole =>
    rw [sem.realize_pole idx hkind F]
    rw [sem.realize_pole idx hkind (FhatField p)] at hHat_idx
    intro cfgF hadmF
    obtain ⟨cfgHat, hadmHat, happrox⟩ := tr.transferPole idx hkind cfgF hadmF
    obtain ⟨w, hw_T, hw_u, hw_e, hw_wp⟩ := hHat_idx cfgHat hadmHat
    obtain ⟨w', ιL, eIdx, hw'_T, hw'_u, hw'_e, hclose⟩ := happrox w hw_T hw_u hw_e hw_wp
    refine ⟨w', hw'_T, hw'_u, hw'_e, fun j => ?_⟩
    exact hpull_wp ιL (cfgF.fVal j w')
      (not_inWP_open_of_henselian cfgHat.vL (hw_wp (eIdx j)) (hclose j))

/-- **Theorem 6.3 (`thm:truth` for `F_0`)**: `(F_0, t) ⊨ T_mc`. -/
theorem thm_6_3_F0_models_Tmc (p : ℕ) [Fact p.Prime] (syn : G4Syntax p)
    (sem : G4Semantics.{0} p syn) (real : G4AnalyticRealization p syn sem)
    (trF0 : @G4DenseTransfer p _ syn sem (F0Field p) _
      (l1vStructure (valF0 p) (tF0 p)) (compatibleL1v_ofSubring (ValRing (valF0 p)) (tF0 p))
      (F0_models_T0 p)) :
    @Theory.Model L1v (F0Field p) (l1vStructure (valF0 p) (tF0 p)) (theoryTmc p syn) := by
  let _ := l1vStructure (valF0 p) (tF0 p)
  have _ : CompatibleL1v (F0Field p) := compatibleL1v_ofSubring (ValRing (valF0 p)) (tF0 p)
  have _ : F0Field p ⊨ theoryT0 p := F0_models_T0 p
  exact model_Tmc_of_parts (F0_models_T0 p) (F0_models_G3 p)
    (models_G4_of_denseTransfer (Fhat_models_G4 p syn sem real) trF0)

/-- **Theorem 6.3 (`thm:truth` for `K_alg`)**: `(K_alg, t) ⊨ T_mc`. -/
theorem thm_6_3_Kalg_models_Tmc (p : ℕ) [Fact p.Prime] (syn : G4Syntax p)
    (sem : G4Semantics.{0} p syn) (real : G4AnalyticRealization p syn sem)
    (trKalg : @G4DenseTransfer p _ syn sem (KalgField p) _
      (l1vStructure (valKalg p) (tKalg p)) (compatibleL1v_ofSubring (ValRing (valKalg p)) (tKalg p))
      (Kalg_models_T0 p)) :
    @Theory.Model L1v (KalgField p) (l1vStructure (valKalg p) (tKalg p)) (theoryTmc p syn) := by
  let _ := l1vStructure (valKalg p) (tKalg p)
  have _ : CompatibleL1v (KalgField p) := compatibleL1v_ofSubring (ValRing (valKalg p)) (tKalg p)
  have _ : KalgField p ⊨ theoryT0 p := Kalg_models_T0 p
  exact model_Tmc_of_parts (Kalg_models_T0 p) (Kalg_models_G3 p)
    (models_G4_of_denseTransfer (Fhat_models_G4 p syn sem real) trKalg)

end Theorem63G4AndMain

end Theorem63Truth

/-! ## Part 6: Lemma 6.4 (`lem:prime`) — Unconditional Unique Prime-Model Embedding `K_alg ↪[L1v] K` -/

section Lemma64PrimeModel

open FirstOrder FirstOrder.Language
open scoped FirstOrder

/-! ### Part 6A: The Canonical `t`-adic Embedding `𝔽_p(t) ↪ K` for Any Model `K ⊨ T₀` -/

section RatFuncEmbedding

/-- In any `LinearOrderedCommGroupWithZero`, `x ^ n = 1` for `n > 0` implies `x = 1`. -/
private lemma eq_one_of_pow_eq_one_groupWithZero {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {x : Γ₀} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) :
    x = 1 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow_lt : ∀ k : ℕ, 1 ≤ k → x ^ k < 1 := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simpa using hlt
        | succ k =>
          rw [pow_succ]
          calc x ^ (k + 1) * x ≤ 1 * x := mul_le_mul_of_nonneg_right (ih (by omega)).le zero_le
            _ = x := one_mul x
            _ < 1 := hlt
    exact (hpow_lt n hn).ne hx
  · have hpow_gt : ∀ k : ℕ, 1 ≤ k → 1 < x ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simpa using hgt
        | succ k =>
          rw [pow_succ]
          have h1 : 1 < x ^ (k + 1) := ih (by omega)
          calc (1 : Γ₀) < x := hgt
            _ = 1 * x := (one_mul x).symm
            _ ≤ x ^ (k + 1) * x := mul_le_mul_of_nonneg_right h1.le zero_le
    exact (hpow_gt n hn).ne' hx

/-- Strictly decreasing powers `a ^ j < a ^ i` for `0 < a < 1` and `i < j` in any
`LinearOrderedCommGroupWithZero`. -/
private lemma pow_lt_pow_of_lt_one_groupWithZero {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {a : Γ₀} (ha_pos : 0 < a) (ha_lt : a < 1)
    {i j : ℕ} (hij : i < j) : a ^ j < a ^ i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  clear hij
  have h1 : a ^ (d + 1) < 1 := by
    induction d with
    | zero => simpa using ha_lt
    | succ d ih =>
      rw [pow_succ]
      calc a ^ (d + 1) * a ≤ 1 * a := mul_le_mul_of_nonneg_right ih.le zero_le
        _ = a := one_mul a
        _ < 1 := ha_lt
  have hpos : 0 < a ^ i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ]; exact mul_pos ih ha_pos
  have heq : a ^ (i + d + 1) = a ^ i * a ^ (d + 1) := by rw [add_assoc, pow_add]
  rw [heq]
  have hne : a ^ i ≠ 0 := hpos.ne'
  calc a ^ i * a ^ (d + 1) < a ^ i * 1 := by
        rcases lt_or_eq_of_le (mul_le_mul_of_nonneg_left h1.le zero_le : a ^ i * a ^ (d + 1) ≤ a ^ i * 1)
          with hlt | heq'
        · exact hlt
        · exfalso
          have hunit : IsUnit (a ^ i) := isUnit_iff_ne_zero.mpr hne
          exact h1.ne (hunit.mul_left_cancel heq')
    _ = a ^ i := mul_one _

/-- Universe-polymorphic power monotonicity at `1` in any `LinearOrderedCommGroupWithZero`. -/
private lemma pow_le_one_iff_le_one {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {a : Γ₀} {k : ℕ} (hk : 0 < k) : a ^ k ≤ 1 ↔ a ≤ 1 := by
  constructor
  · intro hle
    by_contra hgt
    push Not at hgt
    have h1 : ∀ m : ℕ, 1 ≤ m → 1 < a ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simpa using hgt
        | succ m =>
          rw [pow_succ]
          calc (1 : Γ₀) < a := hgt
            _ = 1 * a := (one_mul a).symm
            _ ≤ a ^ (m + 1) * a := mul_le_mul_of_nonneg_right (ih (by omega)).le zero_le
    exact not_lt_of_ge hle (h1 k hk)
  · intro hle
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      cases k with
      | zero => simpa using hle
      | succ k =>
        calc a ^ (k + 1) * a ≤ 1 * a := mul_le_mul_of_nonneg_right (ih (Nat.succ_pos k)) zero_le
          _ = a := one_mul a
          _ ≤ 1 := hle

/-- `eval₂` commutes with `Polynomial.expand R n`. -/
private lemma eval₂_expand_eq {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (n : ℕ) (P : Polynomial R) (y : S) :
    (Polynomial.expand R n P).eval₂ f y = P.eval₂ f (y ^ n) := by
  rw [Polynomial.expand_eq_comp_X_pow, Polynomial.eval₂_comp, Polynomial.eval₂_X_pow]

/-- Every nonzero element of the prime field `𝔽_p ⊆ K` has valuation `1` in any model `K ⊨ T₀`. -/
theorem val_zmodCast_eq_one_of_modelT0 {p : ℕ} [Fact p.Prime] {K : Type u}
    [Field K] [CharP K p] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    {a : ZMod p} (ha : a ≠ 0) :
    valOfModelT0 p K (ZMod.castHom (dvd_refl p) K a) = 1 := by
  have hpow : (ZMod.castHom (dvd_refl p) K a) ^ (p - 1) = 1 := by
    rw [← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one]
  have hvpow : (valOfModelT0 p K (ZMod.castHom (dvd_refl p) K a)) ^ (p - 1) = 1 := by
    rw [← map_pow, hpow, map_one]
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  exact eq_one_of_pow_eq_one_groupWithZero hpos hvpow

/-- **Exact `t`-adic valuation formula on `𝔽_p[t]` (`paper.tex` Lemma 6.4, sentence 1)**:
for every nonzero `f ∈ 𝔽_p[t]` and every model `K ⊨ T₀`,
`v_K(f(t)) = v_K(t)^{ord_t(f)}`. -/
theorem val_polyFpToModel_eq {p : ℕ} [Fact p.Prime] {K : Type u}
    [Field K] [CharP K p] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    {f : Polynomial (ZMod p)} (hf : f ≠ 0) :
    valOfModelT0 p K (polyFpToModel p K f) =
      valOfModelT0 p K (tConstVal K) ^ f.natTrailingDegree := by
  let vK := valOfModelT0 p K
  let tK := tConstVal K
  obtain ⟨htK_ne, htK_lt⟩ := t_mem_maxIdeal_of_modelT0 (p := p) (K := K)
  have htK_pos : 0 < vK tK := zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr htK_ne)
  set k := f.natTrailingDegree
  have hfk_ne : f.coeff k ≠ 0 := Polynomial.trailingCoeff_eq_zero.not.mpr hf
  have hk_le : k ≤ f.natDegree := Polynomial.le_natDegree_of_ne_zero hfk_ne
  have hterm_k : vK (ZMod.castHom (dvd_refl p) K (f.coeff k) * tK ^ k) = vK tK ^ k := by
    rw [map_mul, map_pow, val_zmodCast_eq_one_of_modelT0 hfk_ne, one_mul]
  have hpow_ne : vK tK ^ k ≠ 0 := by
    rw [← map_pow]; exact (Valuation.ne_zero_iff vK).mpr (pow_ne_zero k htK_ne)
  have heval : polyFpToModel p K f =
      ZMod.castHom (dvd_refl p) K (f.coeff k) * tK ^ k +
      ∑ i ∈ (Finset.range (f.natDegree + 1)).erase k,
        ZMod.castHom (dvd_refl p) K (f.coeff i) * tK ^ i := by
    change Polynomial.eval₂ (ZMod.castHom (dvd_refl p) K) tK f = _
    rw [Polynomial.eval₂_eq_sum_range,
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le))]
  have hsum_lt : vK (∑ i ∈ (Finset.range (f.natDegree + 1)).erase k,
      ZMod.castHom (dvd_refl p) K (f.coeff i) * tK ^ i) < vK tK ^ k := by
    refine Valuation.map_sum_lt vK hpow_ne fun i hi => ?_
    have hine : i ≠ k := (Finset.mem_erase.mp hi).1
    rcases lt_or_gt_of_ne hine with hilt | hklt
    · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hilt, map_zero, zero_mul, map_zero]
      exact zero_lt_iff.mpr hpow_ne
    · by_cases hci : f.coeff i = 0
      · rw [hci, map_zero, zero_mul, map_zero]; exact zero_lt_iff.mpr hpow_ne
      · rw [map_mul, map_pow, val_zmodCast_eq_one_of_modelT0 hci, one_mul]
        exact pow_lt_pow_of_lt_one_groupWithZero htK_pos htK_lt hklt
  rw [heval]
  have hlt' : vK (∑ i ∈ (Finset.range (f.natDegree + 1)).erase k,
      ZMod.castHom (dvd_refl p) K (f.coeff i) * tK ^ i) <
      vK (ZMod.castHom (dvd_refl p) K (f.coeff k) * tK ^ k) := by
    rwa [hterm_k]
  rw [Valuation.map_add_eq_of_lt_left vK hlt', hterm_k]

theorem val_polyFpToModel_le_one {p : ℕ} [Fact p.Prime] {K : Type u}
    [Field K] [CharP K p] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    (f : Polynomial (ZMod p)) :
    valOfModelT0 p K (polyFpToModel p K f) ≤ 1 := by
  by_cases hf : f = 0
  · rw [hf, map_zero]; exact zero_le
  · rw [val_polyFpToModel_eq hf]
    have htlt := (t_mem_maxIdeal_of_modelT0 (p := p) (K := K)).2
    clear hf
    induction f.natTrailingDegree with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right ih zero_le).trans (by rw [one_mul]; exact htlt.le)

theorem polyFpToModel_injective (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [CharP K p] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p] :
    Function.Injective (polyFpToModel p K) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  have hval := val_polyFpToModel_eq (p := p) (K := K) hne
  rw [hf, map_zero] at hval
  have htne := (t_mem_maxIdeal_of_modelT0 (p := p) (K := K)).1
  have hpow_ne : valOfModelT0 p K (tConstVal K) ^ f.natTrailingDegree ≠ 0 := by
    rw [← map_pow]
    exact (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ htne)
  exact hpow_ne hval.symm

/-- Canonical field embedding `𝔽_p(t) →+* K` for any model `K ⊨ T₀`, sending `t ↦ t_K`. -/
def ratFuncToModelT0 (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p] :
    RatFunc (ZMod p) →+* K :=
  let _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
  IsFractionRing.lift (polyFpToModel_injective p K)

theorem ratFuncToModelT0_algebraMap (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [CharP K p] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    (f : Polynomial (ZMod p)) :
    ratFuncToModelT0 p K (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) f) =
      polyFpToModel p K f := by
  exact IsFractionRing.lift_algebraMap (polyFpToModel_injective p K) f

/-- Exact `t`-adic valuation of `f ∈ 𝔽_p[t]` inside `K_0 = 𝔽_p((t))`. -/
private lemma valK0_algebraMap_poly_eq (p : ℕ) [Fact p.Prime]
    {f : Polynomial (ZMod p)} (hf : f ≠ 0) :
    ((hahnVal p (embKm p 0 (algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) f))) : ℝ) =
      Real.exp (-(f.natTrailingDegree : ℝ)) := by
  let ι := algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p))
  set k := f.natTrailingDegree
  have hfk_ne : f.coeff k ≠ 0 := Polynomial.trailingCoeff_eq_zero.not.mpr hf
  have hle : ((hahnVal p (embKm p 0 (ι f))) : ℝ) ≤ Real.exp (-(k : ℝ)) := by
    refine ((val_laurent_le_exp_neg_iff p (ι f) k).mpr fun n hn => ?_).1
    rw [laurent_coeff_algebraMap_poly]
    split_ifs with hnn
    · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    · rfl
  have hge : Real.exp (-(k : ℝ)) ≤ ((hahnVal p (embKm p 0 (ι f))) : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hιf_ne : ι f ≠ 0 := by
      intro h0
      have hc := congrArg (fun z : LaurentSeries (ZMod p) => z.coeff (k : ℤ)) h0
      simp only [ι, laurent_coeff_algebraMap_poly, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
        HahnSeries.coeff_zero] at hc
      exact hfk_ne hc
    have hemb_ne : embKm p 0 (ι f) ≠ 0 := fun h0 => hιf_ne ((embKm p 0).injective (by simpa using h0))
    rw [hahnVal_apply_ne_zero p hemb_ne, Real.exp_lt_exp, neg_lt_neg_iff] at hlt
    have hk_lt : (k : ℚ) < (embKm p 0 (ι f)).order := by exact_mod_cast hlt
    have hc0 := HahnSeries.coeff_eq_zero_of_lt_order hk_lt
    have hc1 := embKm_coeff_scale p 0 (ι f) (k : ℤ)
    simp only [pow_zero, div_one, Int.cast_natCast] at hc1
    rw [hc0, laurent_coeff_algebraMap_poly] at hc1
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at hc1
    exact hfk_ne hc1.symm
  exact le_antisymm hle hge

/-- For any `f ∈ 𝔽_p[t]` and `m : ℕ`, `vK0 (ι f) ≤ exp (-m) ↔ vK (polyFpToModel f) ≤ vK (tK) ^ m`. -/
private lemma valK0_poly_le_exp_iff_valK_le_pow {p : ℕ} [Fact p.Prime] {K : Type u}
    [Field K] [CharP K p] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    (f : Polynomial (ZMod p)) (m : ℕ) :
    ((hahnVal p (embKm p 0 (algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) f))) : ℝ) ≤
        Real.exp (-(m : ℝ)) ↔
      valOfModelT0 p K (polyFpToModel p K f) ≤ valOfModelT0 p K (tConstVal K) ^ m := by
  let vK := valOfModelT0 p K
  let tK := tConstVal K
  obtain ⟨htK_ne, htK_lt⟩ := t_mem_maxIdeal_of_modelT0 (p := p) (K := K)
  have htK_pos : 0 < vK tK := zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr htK_ne)
  by_cases hf : f = 0
  · simp [hf, (Real.exp_pos _).le]
  · rw [valK0_algebraMap_poly_eq p hf, val_polyFpToModel_eq hf, Real.exp_le_exp, neg_le_neg_iff]
    constructor
    · intro hm
      have hnat : m ≤ f.natTrailingDegree := by exact_mod_cast hm
      rcases eq_or_lt_of_le hnat with rfl | hlt
      · exact le_rfl
      · exact (pow_lt_pow_of_lt_one_groupWithZero htK_pos htK_lt hlt).le
    · intro hv
      by_contra hlt
      push Not at hlt
      have hnat : f.natTrailingDegree < m := by exact_mod_cast hlt
      exact not_lt_of_ge hv (pow_lt_pow_of_lt_one_groupWithZero htK_pos htK_lt hnat)

end RatFuncEmbedding

/-! ### Part 6B: Unique Henselian Embedding of `K_sep = 𝔽_p(t)^{sep} ∩ 𝔽_p((t))` into Any `K ⊨ T₀` -/

section HenselianSepLift

/-- The relative separable closure of `𝔽_p(t)` in `K_0 = 𝔽_p((t))` (the Henselization of `𝔽_p(t)`). -/
abbrev KsepSubfield (p : ℕ) [Fact p.Prime] :
    IntermediateField (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) :=
  separableClosure (RatFunc (ZMod p)) (LaurentSeries (ZMod p))

/-- Clear denominators of any polynomial `P ∈ 𝔽_p(t)[X]` to obtain `Q ∈ 𝔽_p[t][X]` and nonzero
`D ∈ 𝔽_p[t]` with `Q.map ι = C (ι D) * P`. -/
private lemma polyFp_clear_denom (p : ℕ) [Fact p.Prime] (P : Polynomial (RatFunc (ZMod p))) :
    ∃ (D : Polynomial (ZMod p)) (Q : Polynomial (Polynomial (ZMod p))),
      D ≠ 0 ∧
      Q.map (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) =
        Polynomial.C (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D) * P := by
  let ι := algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
  let D : Polynomial (ZMod p) := ∏ i ∈ P.support, (P.coeff i).denom
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero _
  have hcoeff : ∀ i : ℕ, ∃ c : Polynomial (ZMod p), ι c = ι D * P.coeff i := by
    intro i
    by_cases hi : i ∈ P.support
    · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j => (P.coeff j).denom) hi
      refine ⟨(P.coeff i).num * q, ?_⟩
      have hden_ne : ι (P.coeff i).denom ≠ 0 :=
        fun h0 => RatFunc.denom_ne_zero _ (hι_inj (h0.trans (map_zero _).symm))
      have hnd : P.coeff i = ι (P.coeff i).num / ι (P.coeff i).denom :=
        (RatFunc.num_div_denom (P.coeff i)).symm
      calc ι ((P.coeff i).num * q)
          = ι (P.coeff i).num * ι q := map_mul ι _ _
        _ = (ι (P.coeff i).denom * ι q) * (ι (P.coeff i).num / ι (P.coeff i).denom) := by
            field_simp [hden_ne]
        _ = ι D * P.coeff i := by rw [← map_mul, ← hq, ← hnd]
    · exact ⟨0, by rw [Polynomial.notMem_support_iff.mp hi, mul_zero, map_zero]⟩
  choose c hc using hcoeff
  let Q : Polynomial (Polynomial (ZMod p)) :=
    ∑ i ∈ P.support, Polynomial.C (c i) * Polynomial.X ^ i
  refine ⟨D, Q, hD_ne, ?_⟩
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  have hQc : Q.coeff i = if i ∈ P.support then c i else 0 := by
    change (Polynomial.lcoeff _ i) Q = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i ∈ P.support
    · rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd hi h
    · rw [ite_eq_right hi]
      refine Finset.sum_eq_zero fun j hj => ite_eq_right fun (h : i = j) => hi (h ▸ hj)
  rw [hQc]
  by_cases hi : i ∈ P.support
  · rw [ite_eq_left hi, hc i]
  · rw [ite_eq_right hi, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]

/-- Truncation of any `x ∈ 𝔽_p[[t]] ⊆ 𝔽_p((t))` to a polynomial `a ∈ 𝔽_p[t]` mod `t^m`. -/
private lemma laurent_trunc_poly (p : ℕ) [Fact p.Prime] (x : LaurentSeries (ZMod p))
    (hx1 : hahnVal p (embKm p 0 x) ≤ 1) (m : ℕ) :
    ∃ a : Polynomial (ZMod p),
      ((hahnVal p (embKm p 0 (x - algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) a))) : ℝ) ≤
        Real.exp (-(m : ℝ)) := by
  let a : Polynomial (ZMod p) :=
    ∑ i ∈ Finset.range m, Polynomial.C (x.coeff (i : ℤ)) * Polynomial.X ^ i
  have ha_coeff : ∀ i : ℕ, a.coeff i = if i < m then x.coeff (i : ℤ) else 0 := fun i => by
    change (Polynomial.lcoeff _ i) a = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i < m
    · rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_range.mpr hi) h
    · rw [ite_eq_right hi]
      refine Finset.sum_eq_zero fun j hj => ite_eq_right (by have := Finset.mem_range.mp hj; omega)
  refine ⟨a, ?_⟩
  refine ((val_laurent_le_exp_neg_iff p _ m).mpr fun n hn => ?_).1
  rw [HahnSeries.coeff_sub, laurent_coeff_algebraMap_poly]
  by_cases hnn : 0 ≤ n
  · rw [ite_eq_left hnn, ha_coeff n.toNat, ite_eq_left (by omega), Int.toNat_of_nonneg hnn, sub_self]
  · rw [ite_eq_right hnn, sub_zero]
    exact ((val_laurent_le_exp_neg_iff p x 0).mp ⟨by
      simp only [Nat.cast_zero, neg_zero, Real.exp_zero]; exact_mod_cast hx1, hx1⟩) n (by omega)

/-- **Simultaneous `t`-adic polynomial approximation predicate** (`IsSepLift`):
`y ∈ K` approximates `x ∈ 𝔽_p[[t]]` if for every precision `M : ℕ`, there exists `a ∈ 𝔽_p[t]`
matching `x` mod `t^M` in `𝔽_p((t))` AND matching `y` mod `t_K^M` in `K`. -/
private def IsSepLift (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    (x : LaurentSeries (ZMod p)) (y : K) : Prop :=
  have _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
  ∀ M : ℕ, ∃ a : Polynomial (ZMod p),
    ((hahnVal p (embKm p 0 (x - algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) a))) : ℝ) ≤
      Real.exp (-(M : ℝ)) ∧
    valOfModelT0 p K (y - polyFpToModel p K a) ≤ valOfModelT0 p K (tConstVal K) ^ M

/-- `IsSepLift` forces `y ∈ ValRing vK`. -/
private lemma isSepLift_val_le_one {p : ℕ} [Fact p.Prime] {K : Type u}
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    {x : LaurentSeries (ZMod p)} {y : K} (h : IsSepLift p K x y) :
    valOfModelT0 p K y ≤ 1 := by
  have _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
  obtain ⟨a, _, hy⟩ := h 0
  rw [pow_zero] at hy
  have hsp : y = (y - polyFpToModel p K a) + polyFpToModel p K a := by ring
  rw [hsp]
  exact ((valOfModelT0 p K).map_add _ _).trans (max_le hy (val_polyFpToModel_le_one a))

/-- Exact valuation preservation for nonzero `x ∈ 𝔽_p[[t]]`: if `IsSepLift p K x y` and
`vK0 x = exp (-n)`, then `vK y = vK tK ^ n` (so `y ≠ 0` and `vK y < 1 ↔ vK0 x < 1`). -/
private lemma isSepLift_val_eq_pow {p : ℕ} [Fact p.Prime] {K : Type u}
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    {x : LaurentSeries (ZMod p)} {y : K} (h : IsSepLift p K x y)
    {n : ℕ} (hx : ((hahnVal p (embKm p 0 x)) : ℝ) = Real.exp (-(n : ℝ))) :
    valOfModelT0 p K y = valOfModelT0 p K (tConstVal K) ^ n := by
  have _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
  let vK := valOfModelT0 p K
  let tK := tConstVal K
  let ιK0 := algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p))
  obtain ⟨htK_ne, htK_lt⟩ := t_mem_maxIdeal_of_modelT0 (p := p) (K := K)
  have htK_pos : 0 < vK tK := zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr htK_ne)
  obtain ⟨a, hxa, hya⟩ := h (n + 1)
  have hlt_exp : Real.exp (-((n + 1 : ℕ) : ℝ)) < Real.exp (-(n : ℝ)) :=
    Real.exp_lt_exp.mpr (by push_cast; linarith)
  have hιa_val : ((hahnVal p (embKm p 0 (ιK0 a))) : ℝ) = Real.exp (-(n : ℝ)) := by
    have hsp : embKm p 0 (ιK0 a) = embKm p 0 x + embKm p 0 (ιK0 a - x) := by
      rw [← map_add, add_sub_cancel]
    have hlt_v : hahnVal p (embKm p 0 (ιK0 a - x)) < hahnVal p (embKm p 0 x) := by
      rw [← NNReal.coe_lt_coe, hx, show embKm p 0 (ιK0 a - x) = -(embKm p 0 (x - ιK0 a)) by
        rw [← map_neg, neg_sub], Valuation.map_neg]
      exact lt_of_le_of_lt hxa hlt_exp
    rw [hsp, Valuation.map_add_eq_of_lt_left (hahnVal p) hlt_v, hx]
  have ha_ne : a ≠ 0 := by
    intro h0; rw [h0, map_zero, map_zero, map_zero, NNReal.coe_zero] at hιa_val
    exact (Real.exp_pos _).ne hιa_val
  have ha_ord : a.natTrailingDegree = n := by
    rw [valK0_algebraMap_poly_eq p ha_ne, Real.exp_eq_exp, neg_inj] at hιa_val
    exact_mod_cast hιa_val
  have hva : vK (polyFpToModel p K a) = vK tK ^ n := by
    rw [val_polyFpToModel_eq ha_ne, ha_ord]
  have hlt_K : vK (y - polyFpToModel p K a) < vK (polyFpToModel p K a) :=
    lt_of_le_of_lt hya (hva.symm ▸ pow_lt_pow_of_lt_one_groupWithZero htK_pos htK_lt (Nat.lt_succ_self n))
  have hspK : y = polyFpToModel p K a + (y - polyFpToModel p K a) := by ring
  rw [hspK, Valuation.map_add_eq_of_lt_left vK hlt_K, hva]

/-- Nonzero elements of `ValRing vK0 ⊆ 𝔽_p((t))` have integer order `n : ℕ`, so `vK0 z = exp (-n)`. -/
private lemma exists_nat_valK0_eq_exp_neg (p : ℕ) [Fact p.Prime]
    {z : LaurentSeries (ZMod p)} (hz0 : z ≠ 0) (hz1 : hahnVal p (embKm p 0 z) ≤ 1) :
    ∃ n : ℕ, ((hahnVal p (embKm p 0 z)) : ℝ) = Real.exp (-(n : ℝ)) := by
  have hemb_ne : embKm p 0 z ≠ 0 := fun h0 => hz0 ((embKm p 0).injective (by simpa using h0))
  have hin : (embKm p 0 z).order ∈ Set.range (scaleZToQ p 0) := by
    by_contra hnot
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hemb_ne) (HahnSeries.embDomain_of_notMem_range hnot)
  obtain ⟨m, hm⟩ := hin
  have hm_eq : (m : ℚ) = (embKm p 0 z).order := by simpa [scaleZToQ] using hm
  have hnn : 0 ≤ (embKm p 0 z).order := ((hahnVal_le_one_iff p _).mp hz1).resolve_left hemb_ne
  have hm_nn : 0 ≤ m := by exact_mod_cast (hm_eq.symm ▸ hnn)
  refine ⟨m.toNat, ?_⟩
  rw [hahnVal_apply_ne_zero p hemb_ne, ← hm_eq]
  congr 1
  have hm_cast : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hm_nn
  exact_mod_cast congrArg Neg.neg hm_cast.symm

/-- **Existence and uniqueness of the Hensel lift** for every separable `x ∈ 𝔽_p[[t]]` into any
model `K ⊨ T₀`: there is a unique `y ∈ K` annihilating `minpoly 𝔽_p(t) x` and satisfying
`IsSepLift p K x y`! -/
private theorem existsUnique_sepLift_le_one {p : ℕ} [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    {x : LaurentSeries (ZMod p)} (hx_sep : IsSeparable (RatFunc (ZMod p)) x)
    (hx1 : hahnVal p (embKm p 0 x) ≤ 1) :
    ∃! y : K,
      (minpoly (RatFunc (ZMod p)) x).eval₂ (ratFuncToModelT0 p K) y = 0 ∧
      IsSepLift p K x y := by
  have _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
  let vK := valOfModelT0 p K
  let tK := tConstVal K
  have _ : HenselianLocalRing (ValRing vK) := henselian_of_modelT0 (p := p) (K := K)
  obtain ⟨htK_ne, htK_lt⟩ := t_mem_maxIdeal_of_modelT0 (p := p) (K := K)
  have htK_pos : 0 < vK tK := zero_lt_iff.mpr ((Valuation.ne_zero_iff vK).mpr htK_ne)
  let ιK0 : Polynomial (ZMod p) →+* LaurentSeries (ZMod p) :=
    algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p))
  let vK0 : Valuation (LaurentSeries (ZMod p)) ℝ≥0 := (hahnVal p).comap (embKm p 0)
  have hιK0_le1 : ∀ f : Polynomial (ZMod p), vK0 (ιK0 f) ≤ 1 := fun f =>
    ((val_laurent_le_exp_neg_iff p (ιK0 f) 0).mpr fun n hn => by
      rw [laurent_coeff_algebraMap_poly, ite_eq_right (by omega)]).2
  -- Clear denominators of `P₀ = minpoly (RatFunc (ZMod p)) x` to `Q ∈ 𝔽_p[t][X]`.
  let P₀ := minpoly (RatFunc (ZMod p)) x
  obtain ⟨D, Q, hD_ne, hQ_map⟩ := polyFp_clear_denom p P₀
  -- Map `Q` into `(ValRing vK0)[X]` and `(ValRing vK)[X]`.
  let ιV0 : Polynomial (ZMod p) →+* ValRing vK0 :=
    { toFun := fun f => ⟨ιK0 f, hιK0_le1 f⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let ιVK : Polynomial (ZMod p) →+* ValRing vK :=
    { toFun := fun f => ⟨polyFpToModel p K f, val_polyFpToModel_le_one f⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let QV0 : Polynomial (ValRing vK0) := Q.map ιV0
  let QVK : Polynomial (ValRing vK) := Q.map ιVK
  have hQV0_eval : ∀ z : ValRing vK0,
      ((QV0.eval z : ValRing vK0) : LaurentSeries (ZMod p)) = (Q.map ιK0).eval z.1 :=
    fun z => by rw [Polynomial.eval_map, Polynomial.eval_map]; exact Polynomial.hom_eval₂ Q ιV0 (ValRing vK0).subtype z
  have hQV0_deriv : ∀ z : ValRing vK0,
      ((QV0.derivative.eval z : ValRing vK0) : LaurentSeries (ZMod p)) = (Q.derivative.map ιK0).eval z.1 := fun z => by
    rw [show QV0.derivative = Q.derivative.map ιV0 from Polynomial.derivative_map Q ιV0,
      Polynomial.eval_map, Polynomial.eval_map]
    exact Polynomial.hom_eval₂ Q.derivative ιV0 (ValRing vK0).subtype z
  have hQVK_eval : ∀ z : ValRing vK,
      ((QVK.eval z : ValRing vK) : K) = (Q.map (polyFpToModel p K)).eval z.1 :=
    fun z => by rw [Polynomial.eval_map, Polynomial.eval_map]; exact Polynomial.hom_eval₂ Q ιVK (ValRing vK).subtype z
  have hQVK_deriv : ∀ z : ValRing vK,
      ((QVK.derivative.eval z : ValRing vK) : K) = (Q.derivative.map (polyFpToModel p K)).eval z.1 := fun z => by
    rw [show QVK.derivative = Q.derivative.map ιVK from Polynomial.derivative_map Q ιVK,
      Polynomial.eval_map, Polynomial.eval_map]
    exact Polynomial.hom_eval₂ Q.derivative ιVK (ValRing vK).subtype z
  -- Relation between `Q.map (polyFpToModel p K)` and `P₀.eval₂ (ratFuncToModelT0 p K)`.
  have hQ_eval_K : ∀ z : K, (Q.map (polyFpToModel p K)).eval z =
      polyFpToModel p K D * P₀.eval₂ (ratFuncToModelT0 p K) z := by
    intro z
    have hcomp : polyFpToModel p K =
        (ratFuncToModelT0 p K).comp (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) :=
      RingHom.ext fun f => (ratFuncToModelT0_algebraMap p K f).symm
    rw [Polynomial.eval_map]
    conv_lhs => rw [hcomp, ← Polynomial.eval₂_map, hQ_map, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, ratFuncToModelT0_algebraMap]
  have hQ_eval_K0 : ∀ z : LaurentSeries (ZMod p), (Q.map ιK0).eval z =
      ιK0 D * P₀.eval₂ (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))) z := by
    intro z
    have hcomp : ιK0 = (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))).comp
        (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) :=
      RingHom.ext fun f => IsScalarTower.algebraMap_apply (Polynomial (ZMod p))
        (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) f
    rw [Polynomial.eval_map, hcomp, ← Polynomial.eval₂_map, hQ_map, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    rfl
  have hD_K_ne : polyFpToModel p K D ≠ 0 :=
    fun h0 => hD_ne (polyFpToModel_injective p K (h0.trans (map_zero _).symm))
  -- `Q(x) = 0` and `Q'(x) ≠ 0` in `K_0` with `vK0 (Q'(x)) = exp (-r)` for some `r : ℕ`.
  have hQx0 : (Q.map ιK0).eval x = 0 := by
    rw [hQ_eval_K0, show P₀.eval₂ (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))) x =
      Polynomial.aeval x P₀ from rfl, minpoly.aeval, mul_zero]
  have hQ'x_ne : (Q.derivative.map ιK0).eval x ≠ 0 := by
    have hcomp : ιK0 = (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))).comp
        (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) :=
      RingHom.ext fun f => IsScalarTower.algebraMap_apply (Polynomial (ZMod p))
        (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) f
    have hder : Q.derivative.map (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) =
        Polynomial.C (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D) * P₀.derivative := by
      rw [← Polynomial.derivative_map, hQ_map, Polynomial.derivative_C_mul]
    rw [Polynomial.eval_map, hcomp, ← Polynomial.eval₂_map, hder, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    have hιD_ne : algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))
        (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D) ≠ 0 := by
      intro h0
      have h1 : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D = 0 :=
        (RingHom.injective (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))))
          (h0.trans (map_zero (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)))).symm)
      exact hD_ne (IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
        (h1.trans (map_zero (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))).symm))
    refine mul_ne_zero hιD_ne ?_
    obtain ⟨u, w, huw⟩ := hx_sep
    intro h0
    have hev := congrArg (Polynomial.eval₂ (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))) x) huw
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_one,
      show P₀.eval₂ (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))) x = 0 from minpoly.aeval _ _,
      h0, mul_zero, mul_zero, add_zero] at hev
    exact zero_ne_one hev
  have hQ'x_le1 : hahnVal p (embKm p 0 ((Q.derivative.map ιK0).eval x)) ≤ 1 := by
    set z : ValRing vK0 := QV0.derivative.eval ⟨x, hx1⟩
    rw [← hQV0_deriv ⟨x, hx1⟩]
    exact z.2
  obtain ⟨r, hr_val⟩ := exists_nat_valK0_eq_exp_neg p hQ'x_ne hQ'x_le1
  -- For EVERY `m ≥ 2 * r + 1`, build a Hensel lift `y_m` of `a_m` with `vK (y_m - a_m_K) ≤ vK tK ^ (m - r)`.
  have hlift_at : ∀ m : ℕ, 2 * r + 1 ≤ m →
      ∃ (a : Polynomial (ZMod p)) (y : ValRing vK),
        ((hahnVal p (embKm p 0 (x - ιK0 a))) : ℝ) ≤ Real.exp (-(m : ℝ)) ∧
        QVK.IsRoot y ∧
        vK (y.1 - polyFpToModel p K a) < vK ((QVK.derivative.eval ⟨polyFpToModel p K a, val_polyFpToModel_le_one a⟩ : ValRing vK) : K) ∧
        vK ((QVK.derivative.eval ⟨polyFpToModel p K a, val_polyFpToModel_le_one a⟩ : ValRing vK) : K) = vK tK ^ r ∧
        vK (y.1 - polyFpToModel p K a) ≤ vK tK ^ (m - r) := by
    intro m hm
    obtain ⟨a, hxa⟩ := laurent_trunc_poly p x hx1 m
    let aV0 : ValRing vK0 := ⟨ιK0 a, hιK0_le1 a⟩
    let aVK : ValRing vK := ⟨polyFpToModel p K a, val_polyFpToModel_le_one a⟩
    -- Estimate `Q(a)` and `Q'(a)` in `K_0` via Lipschitz on `QV0`.
    have hQa_K0 : ((hahnVal p (embKm p 0 (ιK0 (Q.eval a)))) : ℝ) ≤ Real.exp (-(m : ℝ)) := by
      have hev : ιK0 (Q.eval a) = (Q.map ιK0).eval (ιK0 a) := by
        rw [Polynomial.eval_map]; exact Polynomial.hom_eval₂ Q (RingHom.id _) ιK0 a
      rw [hev, ← sub_zero ((Q.map ιK0).eval (ιK0 a)), ← hQx0, ← hQV0_eval aV0, ← hQV0_eval ⟨x, hx1⟩]
      exact (NNReal.coe_le_coe.mpr (val_eval_sub_le_val_sub vK0 QV0 aV0 ⟨x, hx1⟩)).trans
        (by change (vK0 (ιK0 a - x) : ℝ) ≤ _; rw [Valuation.map_sub_swap]; exact hxa)
    have hQ'a_K0 : ((hahnVal p (embKm p 0 (ιK0 (Q.derivative.eval a)))) : ℝ) = Real.exp (-(r : ℝ)) := by
      have hev : ιK0 (Q.derivative.eval a) = (Q.derivative.map ιK0).eval (ιK0 a) := by
        rw [Polynomial.eval_map]; exact Polynomial.hom_eval₂ Q.derivative (RingHom.id _) ιK0 a
      rw [hev]
      have hdiff : vK0 ((Q.derivative.map ιK0).eval (ιK0 a) - (Q.derivative.map ιK0).eval x) <
          vK0 ((Q.derivative.map ιK0).eval x) := by
        rw [← NNReal.coe_lt_coe]
        conv_lhs => rw [← hQV0_deriv aV0, ← hQV0_deriv ⟨x, hx1⟩]
        calc (vK0 (((QV0.derivative.eval aV0 : ValRing vK0) : LaurentSeries (ZMod p)) -
                ((QV0.derivative.eval ⟨x, hx1⟩ : ValRing vK0) : LaurentSeries (ZMod p))) : ℝ)
            ≤ (vK0 (ιK0 a - x) : ℝ) :=
              NNReal.coe_le_coe.mpr (val_eval_sub_le_val_sub vK0 QV0.derivative aV0 ⟨x, hx1⟩)
          _ ≤ Real.exp (-(m : ℝ)) := by rw [Valuation.map_sub_swap]; exact hxa
          _ < Real.exp (-(r : ℝ)) := Real.exp_lt_exp.mpr (by
              have hrm : (r : ℝ) < (m : ℝ) := by exact_mod_cast (show r < m by omega)
              linarith)
          _ = (vK0 ((Q.derivative.map ιK0).eval x) : ℝ) := hr_val.symm
      have hsp : (Q.derivative.map ιK0).eval (ιK0 a) = (Q.derivative.map ιK0).eval x +
          ((Q.derivative.map ιK0).eval (ιK0 a) - (Q.derivative.map ιK0).eval x) := by ring
      rw [hsp]
      change (vK0 _ : ℝ) = _
      rw [Valuation.map_add_eq_of_lt_left vK0 hdiff]
      exact hr_val
    have hQ'a_ne : Q.derivative.eval a ≠ 0 := by
      intro h0; rw [h0, map_zero, map_zero, map_zero, NNReal.coe_zero] at hQ'a_K0
      exact (Real.exp_pos _).ne hQ'a_K0
    have hQ'a_ord : (Q.derivative.eval a).natTrailingDegree = r := by
      rw [valK0_algebraMap_poly_eq p hQ'a_ne, Real.exp_eq_exp, neg_inj] at hQ'a_K0
      exact_mod_cast hQ'a_K0
    -- Transfer estimates to `K`!
    have hQa_eq : ((QVK.eval aVK : ValRing vK) : K) = polyFpToModel p K (Q.eval a) := by
      rw [hQVK_eval, Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ Q (RingHom.id _) (polyFpToModel p K) a).symm
    have hQ'a_eq : ((QVK.derivative.eval aVK : ValRing vK) : K) = polyFpToModel p K (Q.derivative.eval a) := by
      rw [hQVK_deriv, Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ Q.derivative (RingHom.id _) (polyFpToModel p K) a).symm
    have hQa_K : vK ((QVK.eval aVK : ValRing vK) : K) ≤ vK tK ^ m := by
      rw [hQa_eq]
      exact (valK0_poly_le_exp_iff_valK_le_pow (Q.eval a) m).mp hQa_K0
    have hQ'a_K : vK ((QVK.derivative.eval aVK : ValRing vK) : K) = vK tK ^ r := by
      rw [hQ'a_eq, val_polyFpToModel_eq hQ'a_ne, hQ'a_ord]
    have hQ'a_K_ne : ((QVK.derivative.eval aVK : ValRing vK) : K) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hQ'a_K
      have hpow_ne : vK tK ^ r ≠ 0 := by
        rw [← map_pow]; exact (Valuation.ne_zero_iff vK).mpr (pow_ne_zero r htK_ne)
      exact hpow_ne hQ'a_K.symm
    have hNH : vK ((QVK.eval aVK : ValRing vK) : K) <
        vK ((QVK.derivative.eval aVK : ValRing vK) : K) ^ 2 := by
      rw [hQ'a_K, ← pow_mul]
      exact lt_of_le_of_lt hQa_K
        (pow_lt_pow_of_lt_one_groupWithZero htK_pos htK_lt (by omega))
    obtain ⟨y, ⟨hy_root, hy_lt⟩, _⟩ := newton_hensel_lift vK QVK aVK hQ'a_K_ne hNH
    -- Taylor expansion sharpens `vK (y - a_K) ≤ vK tK ^ (m - r)`.
    have hsharp : vK (y.1 - polyFpToModel p K a) ≤ vK tK ^ (m - r) := by
      obtain ⟨q, hq⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add QVK aVK (y - aVK)
      have hev0 : QVK.eval (aVK + (y - aVK)) = 0 := by rw [add_sub_cancel]; exact hy_root
      have hqK := congrArg (fun z : ValRing vK => (z : K)) (hq.trans hev0)
      have hfac : -((QVK.eval aVK : ValRing vK) : K) = (y.1 - aVK.1) *
          (((QVK.derivative.eval aVK : ValRing vK) : K) + q.1 * (y.1 - aVK.1)) := by
        change q.1 * (y.1 - aVK.1) ^ 2 +
          ((QVK.derivative.eval aVK : ValRing vK) : K) * (y.1 - aVK.1) +
          ((QVK.eval aVK : ValRing vK) : K) = 0 at hqK
        linear_combination -hqK
      have hq_lt : vK (q.1 * (y.1 - aVK.1)) < vK ((QVK.derivative.eval aVK : ValRing vK) : K) := by
        rw [map_mul]
        calc vK q.1 * vK (y.1 - aVK.1)
            ≤ 1 * vK (y.1 - aVK.1) := mul_le_mul_of_nonneg_right q.2 zero_le
          _ = vK (y.1 - aVK.1) := one_mul _
          _ < vK ((QVK.derivative.eval aVK : ValRing vK) : K) := hy_lt
      have hprod : vK ((QVK.eval aVK : ValRing vK) : K) =
          vK (y.1 - aVK.1) * vK tK ^ r := by
        rw [← Valuation.map_neg, hfac, map_mul, Valuation.map_add_eq_of_lt_left vK hq_lt, hQ'a_K]
      have hle_mul : vK (y.1 - aVK.1) * vK tK ^ r ≤ vK tK ^ (m - r) * vK tK ^ r := by
        rw [← hprod, ← pow_add, Nat.sub_add_cancel (by omega)]
        exact hQa_K
      have hpow_ne : vK tK ^ r ≠ 0 := by
        rw [← map_pow]; exact (Valuation.ne_zero_iff vK).mpr (pow_ne_zero r htK_ne)
      by_contra hgt
      push Not at hgt
      have hstrict : vK tK ^ (m - r) * vK tK ^ r < vK (y.1 - aVK.1) * vK tK ^ r := by
        rcases lt_or_eq_of_le (mul_le_mul_of_nonneg_right hgt.le zero_le :
            vK tK ^ (m - r) * vK tK ^ r ≤ vK (y.1 - aVK.1) * vK tK ^ r) with hlt | heq
        · exact hlt
        · exfalso
          exact hgt.ne ((isUnit_iff_ne_zero.mpr hpow_ne).mul_right_cancel heq)
      exact not_lt_of_ge hle_mul hstrict
    exact ⟨a, y, hxa, hy_root, hy_lt, hQ'a_K, hsharp⟩
  -- Fix the base lift `(a₀, y₀)` at `m₀ := 2 * r + 1`.
  obtain ⟨a₀, y₀, hxa₀, hy₀_root, hy₀_lt, hQ'a₀_val, _⟩ := hlift_at (2 * r + 1) le_rfl
  let a₀VK : ValRing vK := ⟨polyFpToModel p K a₀, val_polyFpToModel_le_one a₀⟩
  have hQ'a₀_ne : ((QVK.derivative.eval a₀VK : ValRing vK) : K) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hQ'a₀_val
    have hpow_ne : vK tK ^ r ≠ 0 := by
      rw [← map_pow]; exact (Valuation.ne_zero_iff vK).mpr (pow_ne_zero r htK_ne)
    exact hpow_ne hQ'a₀_val.symm
  -- Any root `y ∈ ValRing vK` of `QVK` satisfying `IsSepLift p K x y` equals `y₀` by `newton_hensel_unique`!
  have hy_eq_y0 : ∀ y : K, P₀.eval₂ (ratFuncToModelT0 p K) y = 0 → IsSepLift p K x y → y = y₀.1 := by
    intro y hy_root hy_lift
    have hy1 : vK y ≤ 1 := isSepLift_val_le_one hy_lift
    let yV : ValRing vK := ⟨y, hy1⟩
    have hyV_root : QVK.IsRoot yV := by
      apply Subtype.ext
      rw [hQVK_eval, hQ_eval_K, hy_root, mul_zero]; rfl
    obtain ⟨b, hxb, hyb⟩ := hy_lift (2 * r + 1)
    have hdiff_ab_K0 : ((hahnVal p (embKm p 0 (ιK0 (b - a₀)))) : ℝ) ≤ Real.exp (-((2 * r + 1 : ℕ) : ℝ)) := by
      have hsp : embKm p 0 (ιK0 (b - a₀)) = embKm p 0 (x - ιK0 a₀) - embKm p 0 (x - ιK0 b) := by
        rw [← map_sub, map_sub]; congr 1; ring
      rw [hsp]
      exact (NNReal.coe_le_coe.mpr ((hahnVal p).map_sub _ _)).trans (max_le hxa₀ hxb)
    have hdiff_ab_K : vK (polyFpToModel p K b - polyFpToModel p K a₀) ≤ vK tK ^ (2 * r + 1) := by
      rw [← map_sub]
      exact (valK0_poly_le_exp_iff_valK_le_pow (b - a₀) (2 * r + 1)).mp hdiff_ab_K0
    have hy_close_a0 : vK (yV.1 - a₀VK.1) < vK ((QVK.derivative.eval a₀VK : ValRing vK) : K) := by
      have hsp : yV.1 - a₀VK.1 = (y - polyFpToModel p K b) + (polyFpToModel p K b - polyFpToModel p K a₀) := by ring
      rw [hsp, hQ'a₀_val]
      exact lt_of_le_of_lt ((vK.map_add _ _).trans (max_le hyb hdiff_ab_K))
        (pow_lt_pow_of_lt_one_groupWithZero htK_pos htK_lt (by omega))
    have huniq := newton_hensel_unique vK QVK a₀VK hQ'a₀_ne hyV_root hy₀_root hy_close_a0 hy₀_lt
    exact congrArg Subtype.val huniq
  -- Prove `y₀` itself satisfies both `P₀(y₀) = 0` and `IsSepLift p K x y₀`!
  refine ⟨y₀.1, ⟨?_, ?_⟩, fun y ⟨hy_root, hy_lift⟩ => hy_eq_y0 y hy_root hy_lift⟩
  · have hQ0 : (Q.map (polyFpToModel p K)).eval y₀.1 = 0 := by
      rw [← hQVK_eval y₀, hy₀_root]; rfl
    rw [hQ_eval_K] at hQ0
    exact (mul_eq_zero.mp hQ0).resolve_left hD_K_ne
  · intro M
    set m := max (2 * r + 1) (M + r)
    obtain ⟨a_m, y_m, hxa_m, hy_m_root, _, _, hy_m_sharp⟩ := hlift_at m (le_max_left _ _)
    -- Show `y_m = y₀` by `newton_hensel_unique` at `a₀VK`!
    have hm_ge : 2 * r + 1 ≤ m := le_max_left _ _
    have hm_geM : M + r ≤ m := le_max_right _ _
    have hdiff_K0 : ((hahnVal p (embKm p 0 (ιK0 (a_m - a₀)))) : ℝ) ≤ Real.exp (-((2 * r + 1 : ℕ) : ℝ)) := by
      have hsp : embKm p 0 (ιK0 (a_m - a₀)) = embKm p 0 (x - ιK0 a₀) - embKm p 0 (x - ιK0 a_m) := by
        rw [← map_sub, map_sub]; congr 1; ring
      rw [hsp]
      refine (NNReal.coe_le_coe.mpr ((hahnVal p).map_sub _ _)).trans (max_le hxa₀ ?_)
      exact hxa_m.trans (Real.exp_le_exp.mpr (by
        have hm2 : ((2 * r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        linarith))
    have hdiff_K : vK (polyFpToModel p K a_m - polyFpToModel p K a₀) ≤ vK tK ^ (2 * r + 1) := by
      rw [← map_sub]
      exact (valK0_poly_le_exp_iff_valK_le_pow (a_m - a₀) (2 * r + 1)).mp hdiff_K0
    have hym_close : vK (y_m.1 - a₀VK.1) < vK ((QVK.derivative.eval a₀VK : ValRing vK) : K) := by
      have hsp : y_m.1 - a₀VK.1 = (y_m.1 - polyFpToModel p K a_m) + (polyFpToModel p K a_m - polyFpToModel p K a₀) := by ring
      rw [hsp, hQ'a₀_val]
      refine lt_of_le_of_lt ((vK.map_add _ _).trans (max_le_max hy_m_sharp hdiff_K)) ?_
      exact max_lt
        (pow_lt_pow_of_lt_one_groupWithZero htK_pos htK_lt (by omega))
        (pow_lt_pow_of_lt_one_groupWithZero htK_pos htK_lt (by omega))
    have hym_eq : y_m = y₀ :=
      newton_hensel_unique vK QVK a₀VK hQ'a₀_ne hy_m_root hy₀_root hym_close hy₀_lt
    refine ⟨a_m, ?_, ?_⟩
    · exact hxa_m.trans (Real.exp_le_exp.mpr (by
        have hleM : M ≤ m := le_trans (Nat.le_add_right M r) hm_geM
        exact neg_le_neg (by exact_mod_cast hleM)))
    · rw [← hym_eq]
      have hle_mr : M ≤ m - r := by omega
      rcases eq_or_lt_of_le hle_mr with hEq | hLt
      · rwa [hEq]
      · exact hy_m_sharp.trans (pow_lt_pow_of_lt_one_groupWithZero htK_pos htK_lt hLt).le

/-- The canonical lift `sepLiftFun` on all of `KsepSubfield p` (using `x⁻¹` when `vK0 x > 1`). -/
private def sepLiftFun (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    (x : KsepSubfield p) : K :=
  if h : hahnVal p (embKm p 0 x.1) ≤ 1 then
    Classical.choose (existsUnique_sepLift_le_one K ((mem_separableClosure_iff).mp x.2) h)
  else
    (Classical.choose (existsUnique_sepLift_le_one K ((mem_separableClosure_iff).mp (x⁻¹).2) (by
      have hgt : 1 < hahnVal p (embKm p 0 x.1) := not_le.mp h
      change hahnVal p (embKm p 0 (x.1)⁻¹) ≤ 1
      rw [map_inv₀, map_inv₀]
      exact (inv_lt_one_of_one_lt₀ hgt).le)))⁻¹

private lemma sepLiftFun_spec_le_one {p : ℕ} [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    (x : KsepSubfield p) (hx1 : hahnVal p (embKm p 0 x.1) ≤ 1) :
    (minpoly (RatFunc (ZMod p)) x.1).eval₂ (ratFuncToModelT0 p K) (sepLiftFun p K x) = 0 ∧
    IsSepLift p K x.1 (sepLiftFun p K x) := by
  simp only [sepLiftFun, hx1, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_sepLift_le_one K ((mem_separableClosure_iff).mp x.2) hx1)).1

private lemma sepLiftFun_unique_le_one {p : ℕ} [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    (x : KsepSubfield p) (hx1 : hahnVal p (embKm p 0 x.1) ≤ 1) {y : K}
    (hroot : (minpoly (RatFunc (ZMod p)) x.1).eval₂ (ratFuncToModelT0 p K) y = 0)
    (hlift : IsSepLift p K x.1 y) :
    y = sepLiftFun p K x := by
  simp only [sepLiftFun, hx1, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_sepLift_le_one K ((mem_separableClosure_iff).mp x.2) hx1)).2
    y ⟨hroot, hlift⟩

/-- Propagation of `IsSepLift` through polynomial evaluation `D * z = G(θ)` along any
`𝔽_p(t)`-algebra hom `ψ : E →ₐ[𝔽_p(t)] K` sending `θ ↦ θ_K`. -/
private lemma isSepLift_of_poly_relation {p : ℕ} [Fact p.Prime] {K : Type u}
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    {θ : LaurentSeries (ZMod p)} {θK : K} (hθ1 : hahnVal p (embKm p 0 θ) ≤ 1)
    (hθ_lift : IsSepLift p K θ θK)
    {z : LaurentSeries (ZMod p)} (hz1 : hahnVal p (embKm p 0 z) ≤ 1)
    {zK : K} {D : Polynomial (ZMod p)} (hD_ne : D ≠ 0)
    {G : Polynomial (Polynomial (ZMod p))}
    (hrel_K0 : algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) D * z =
      (G.map (algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)))).eval θ)
    (hrel_K : have _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
      polyFpToModel p K D * zK = (G.map (polyFpToModel p K)).eval θK) :
    IsSepLift p K z zK := by
  have _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
  let vK := valOfModelT0 p K
  let tK := tConstVal K
  let ιK0 := algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p))
  let vK0 : Valuation (LaurentSeries (ZMod p)) ℝ≥0 := (hahnVal p).comap (embKm p 0)
  have hιK0_le1 : ∀ f : Polynomial (ZMod p), vK0 (ιK0 f) ≤ 1 := fun f =>
    ((val_laurent_le_exp_neg_iff p (ιK0 f) 0).mpr fun n hn => by
      rw [laurent_coeff_algebraMap_poly, ite_eq_right (by omega)]).2
  let ιV0 : Polynomial (ZMod p) →+* ValRing vK0 :=
    { toFun := fun f => ⟨ιK0 f, hιK0_le1 f⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let ιVK : Polynomial (ZMod p) →+* ValRing vK :=
    { toFun := fun f => ⟨polyFpToModel p K f, val_polyFpToModel_le_one f⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  have hθK1 : vK θK ≤ 1 := isSepLift_val_le_one hθ_lift
  set d := D.natTrailingDegree
  intro M
  obtain ⟨b, hzb⟩ := laurent_trunc_poly p z hz1 M
  obtain ⟨a, hθa0, hθaK⟩ := hθ_lift (M + d)
  -- Compare `G(a) - D * b` in `K_0` (precision `M + d`) and transfer to `K`!
  have hGa_K0 : ((hahnVal p (embKm p 0 (ιK0 (G.eval a) - ιK0 D * z))) : ℝ) ≤ Real.exp (-((M + d : ℕ) : ℝ)) := by
    have hev : ιK0 (G.eval a) = (G.map ιK0).eval (ιK0 a) := by
      rw [Polynomial.eval_map]; exact Polynomial.hom_eval₂ G (RingHom.id _) ιK0 a
    rw [hev, hrel_K0]
    have hlip := val_eval_sub_le_val_sub vK0 (G.map ιV0) ⟨ιK0 a, hιK0_le1 a⟩ ⟨θ, hθ1⟩
    have h1 : (((G.map ιV0).eval ⟨ιK0 a, hιK0_le1 a⟩ : ValRing vK0) : LaurentSeries (ZMod p)) =
        (G.map ιK0).eval (ιK0 a) := by
      rw [Polynomial.eval_map, Polynomial.eval_map]; exact Polynomial.hom_eval₂ G ιV0 (ValRing vK0).subtype _
    have h2 : (((G.map ιV0).eval ⟨θ, hθ1⟩ : ValRing vK0) : LaurentSeries (ZMod p)) =
        (G.map ιK0).eval θ := by
      rw [Polynomial.eval_map, Polynomial.eval_map]; exact Polynomial.hom_eval₂ G ιV0 (ValRing vK0).subtype _
    rw [← h1, ← h2]
    exact (NNReal.coe_le_coe.mpr hlip).trans
      (by change (vK0 (ιK0 a - θ) : ℝ) ≤ _; rw [Valuation.map_sub_swap]; exact hθa0)
  have hDb_K0 : ((hahnVal p (embKm p 0 (ιK0 D * z - ιK0 (D * b)))) : ℝ) ≤ Real.exp (-((M + d : ℕ) : ℝ)) := by
    rw [map_mul, ← mul_sub, map_mul, map_mul, NNReal.coe_mul, valK0_algebraMap_poly_eq p hD_ne]
    calc Real.exp (-(d : ℝ)) * ((hahnVal p (embKm p 0 (z - ιK0 b))) : ℝ)
        ≤ Real.exp (-(d : ℝ)) * Real.exp (-(M : ℝ)) :=
          mul_le_mul_of_nonneg_left hzb (Real.exp_pos _).le
      _ = Real.exp (-((M + d : ℕ) : ℝ)) := by rw [← Real.exp_add]; congr 1; push_cast; ring
  have hpoly_K0 : ((hahnVal p (embKm p 0 (ιK0 (G.eval a - D * b)))) : ℝ) ≤ Real.exp (-((M + d : ℕ) : ℝ)) := by
    have hsp : embKm p 0 (ιK0 (G.eval a - D * b)) =
        embKm p 0 (ιK0 (G.eval a) - ιK0 D * z) + embKm p 0 (ιK0 D * z - ιK0 (D * b)) := by
      rw [← map_add, map_sub]; congr 1; ring
    rw [hsp]
    exact (NNReal.coe_le_coe.mpr ((hahnVal p).map_add _ _)).trans (max_le hGa_K0 hDb_K0)
  have hpoly_K : vK (polyFpToModel p K (G.eval a) - polyFpToModel p K (D * b)) ≤ vK tK ^ (M + d) := by
    rw [← map_sub]
    exact (valK0_poly_le_exp_iff_valK_le_pow (G.eval a - D * b) (M + d)).mp hpoly_K0
  have hGa_K : vK (polyFpToModel p K D * zK - polyFpToModel p K (G.eval a)) ≤ vK tK ^ (M + d) := by
    have hev : polyFpToModel p K (G.eval a) = (G.map (polyFpToModel p K)).eval (polyFpToModel p K a) := by
      rw [Polynomial.eval_map]; exact Polynomial.hom_eval₂ G (RingHom.id _) (polyFpToModel p K) a
    rw [hev, hrel_K]
    have hlip := val_eval_sub_le_val_sub vK (G.map ιVK) ⟨θK, hθK1⟩ ⟨polyFpToModel p K a, val_polyFpToModel_le_one a⟩
    have h1 : (((G.map ιVK).eval ⟨θK, hθK1⟩ : ValRing vK) : K) = (G.map (polyFpToModel p K)).eval θK := by
      rw [Polynomial.eval_map, Polynomial.eval_map]; exact Polynomial.hom_eval₂ G ιVK (ValRing vK).subtype _
    have h2 : (((G.map ιVK).eval ⟨polyFpToModel p K a, val_polyFpToModel_le_one a⟩ : ValRing vK) : K) =
        (G.map (polyFpToModel p K)).eval (polyFpToModel p K a) := by
      rw [Polynomial.eval_map, Polynomial.eval_map]; exact Polynomial.hom_eval₂ G ιVK (ValRing vK).subtype _
    rw [← h1, ← h2]
    exact hlip.trans hθaK
  have hDz_sub : vK (polyFpToModel p K D * (zK - polyFpToModel p K b)) ≤ vK tK ^ (M + d) := by
    have hsp : polyFpToModel p K D * (zK - polyFpToModel p K b) =
        (polyFpToModel p K D * zK - polyFpToModel p K (G.eval a)) +
        (polyFpToModel p K (G.eval a) - polyFpToModel p K (D * b)) := by
      rw [map_mul]; ring
    rw [hsp]
    exact (vK.map_add _ _).trans (max_le hGa_K hpoly_K)
  refine ⟨b, hzb, ?_⟩
  rw [map_mul, val_polyFpToModel_eq hD_ne, pow_add] at hDz_sub
  obtain ⟨htK_ne, _⟩ := t_mem_maxIdeal_of_modelT0 (p := p) (K := K)
  have hpow_ne : vK tK ^ d ≠ 0 := by
    rw [← map_pow]; exact (Valuation.ne_zero_iff vK).mpr (pow_ne_zero d htK_ne)
  by_contra hgt
  push Not at hgt
  have hstrict : vK tK ^ d * vK tK ^ M < vK tK ^ d * vK (zK - polyFpToModel p K b) := by
    rcases lt_or_eq_of_le (mul_le_mul_of_nonneg_left hgt.le zero_le :
        vK tK ^ d * vK tK ^ M ≤ vK tK ^ d * vK (zK - polyFpToModel p K b)) with hlt | heq
    · exact hlt
    · exfalso; exact hgt.ne ((isUnit_iff_ne_zero.mpr hpow_ne).mul_left_cancel heq)
  rw [mul_comm (vK tK ^ d) (vK tK ^ M)] at hstrict
  exact not_lt_of_ge hDz_sub hstrict

/-- Local ring homomorphism on any finite separable subextension `E = 𝔽_p(t)(x, y) ≤ K_sep`
agreeing with `sepLiftFun p K`. Separated out as a theorem so `sepLiftHom` reduces in 1 step! -/
private theorem sepLiftFun_exists_local_hom (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    (x y : KsepSubfield p) :
    ∃ (E : IntermediateField (RatFunc (ZMod p)) (LaurentSeries (ZMod p)))
      (hE : E ≤ KsepSubfield p) (ψ : E →+* K),
      x.1 ∈ E ∧ y.1 ∈ E ∧
      ∀ z : E, ψ z = sepLiftFun p K ⟨z.1, hE z.2⟩ := by
  have _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
  let E : IntermediateField (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) :=
    IntermediateField.adjoin (RatFunc (ZMod p)) ({x.1, y.1} : Set (LaurentSeries (ZMod p)))
  let _ : Algebra (RatFunc (ZMod p)) E := Subalgebra.algebra E.toSubalgebra
  have hE_le : E ≤ KsepSubfield p := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    intro u hu
    rcases hu with rfl | rfl
    · exact x.2
    · exact y.2
  have hxE : x.1 ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hyE : y.1 ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hE_sep : Algebra.IsSeparable (RatFunc (ZMod p)) E := by
    refine ⟨fun z => ?_⟩
    have hz_sep : IsSeparable (RatFunc (ZMod p)) z.1 := (mem_separableClosure_iff).mp (hE_le z.2)
    have hmp : minpoly (RatFunc (ZMod p)) z = minpoly (RatFunc (ZMod p)) z.1 :=
      (minpoly.algHom_eq E.val E.val.injective z).symm
    rw [IsSeparable, hmp]
    exact hz_sep
  have hE_fin : FiniteDimensional (RatFunc (ZMod p)) E := by
    have hS_int : ∀ u ∈ ({x.1, y.1} : Set (LaurentSeries (ZMod p))),
        IsIntegral (RatFunc (ZMod p)) u := fun u hu => by
      rcases hu with rfl | rfl
      · exact ((mem_separableClosure_iff).mp x.2).isIntegral
      · exact ((mem_separableClosure_iff).mp y.2).isIntegral
    exact IntermediateField.finiteDimensional_adjoin hS_int
  obtain ⟨θ₀, hθ₀_top⟩ := Field.exists_primitive_element (RatFunc (ZMod p)) E
  -- Scale `θ₀` by `t^s` (`s : ℕ`) so `vK0 θ.1 ≤ 1` while still generating `E`!
  have hex_scale : ∃ s : ℕ, hahnVal p (embKm p 0 ((algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))
      (RatFunc.X ^ s)) * θ₀.1)) ≤ 1 := by
    by_cases hθ0 : θ₀.1 = 0
    · exact ⟨0, by simp [hθ0]⟩
    · have hemb_ne : embKm p 0 θ₀.1 ≠ 0 := fun h0 => hθ0 ((embKm p 0).injective (by simpa using h0))
      obtain ⟨s, hs⟩ := exists_nat_ge (-(embKm p 0 θ₀.1).order)
      refine ⟨s, ?_⟩
      rw [map_mul, map_mul, map_pow, RatFunc.coe_X, map_pow, map_pow]
      have hX_val : ((hahnVal p (embKm p 0 (HahnSeries.single (1 : ℤ) (1 : ZMod p)))) : ℝ) = Real.exp (-1) := by
        have h1 : embKm p 0 (HahnSeries.single (1 : ℤ) (1 : ZMod p)) = tHahn p := by
          change HahnSeries.embDomain _ (HahnSeries.single (1 : ℤ) (1 : ZMod p)) = tHahn p
          rw [HahnSeries.embDomain_single]; simp [tHahn, scaleZToQ]
        rw [h1, tHahn, hahnVal_single p one_ne_zero]
        norm_num
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_one,
        hX_val, hahnVal_apply_ne_zero p hemb_ne, ← Real.exp_nat_mul, ← Real.exp_add,
        Real.exp_le_one_iff]
      have hsR : -((embKm p 0 θ₀.1).order : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
  obtain ⟨s, hs_le1⟩ := hex_scale
  let θ : E := algebraMap (RatFunc (ZMod p)) E (RatFunc.X ^ s) * θ₀
  let Fθ : IntermediateField (RatFunc (ZMod p)) E :=
    IntermediateField.adjoin (RatFunc (ZMod p)) ({θ} : Set E)
  let _ : Algebra (RatFunc (ZMod p)) Fθ := Subalgebra.algebra Fθ.toSubalgebra
  let _ : Algebra (RatFunc (ZMod p)) (⊤ : IntermediateField (RatFunc (ZMod p)) E) :=
    Subalgebra.algebra (⊤ : IntermediateField (RatFunc (ZMod p)) E).toSubalgebra
  have hθ_top : Fθ = ⊤ := by
    rw [eq_top_iff, ← hθ₀_top, IntermediateField.adjoin_simple_le_iff]
    have hXs_ne : (RatFunc.X : RatFunc (ZMod p)) ^ s ≠ 0 := pow_ne_zero s RatFunc.X_ne_zero
    have hθ0_eq : θ₀ = algebraMap (RatFunc (ZMod p)) E ((RatFunc.X ^ s)⁻¹) * θ := by
      simp only [θ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hXs_ne, map_one, one_mul]
    rw [hθ0_eq]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self _ θ)
  have hθ1 : hahnVal p (embKm p 0 θ.1) ≤ 1 := hs_le1
  let θ_sep : KsepSubfield p := ⟨θ.1, hE_le θ.2⟩
  let θK : K := sepLiftFun p K θ_sep
  obtain ⟨hθK_root, hθK_lift⟩ := sepLiftFun_spec_le_one K θ_sep hθ1
  -- Construct `ψ : E →ₐ[RatFunc (ZMod p)] K` via `PowerBasis.lift`!
  let _ : Algebra (RatFunc (ZMod p)) K := (ratFuncToModelT0 p K).toAlgebra
  have hθ_int : IsIntegral (RatFunc (ZMod p)) θ := Algebra.IsSeparable.isIntegral (RatFunc (ZMod p)) θ
  let pb := IntermediateField.adjoin.powerBasis hθ_int
  let eTop : E ≃ₐ[RatFunc (ZMod p)] Fθ :=
    (IntermediateField.topEquiv.symm).trans (IntermediateField.equivOfEq hθ_top.symm)
  have hpb_minpoly : minpoly (RatFunc (ZMod p)) pb.gen = minpoly (RatFunc (ZMod p)) θ.1 := by
    rw [IntermediateField.adjoin.powerBasis_gen]
    have h1 := (minpoly.algHom_eq Fθ.val Fθ.val.injective
      (IntermediateField.AdjoinSimple.gen (RatFunc (ZMod p)) θ)).symm
    have h2 := (minpoly.algHom_eq E.val E.val.injective θ).symm
    exact h1.trans h2
  have hpb_root : Polynomial.aeval θK (minpoly (RatFunc (ZMod p)) pb.gen) = 0 := by
    rw [hpb_minpoly, Polynomial.aeval_def]
    exact hθK_root
  let ψAlg : E →ₐ[RatFunc (ZMod p)] K := (pb.lift θK hpb_root).comp eTop.toAlgHom
  have hψ_θ : ψAlg θ = θK := by
    have heTop_θ : eTop θ = pb.gen := by
      apply Subtype.ext
      rw [IntermediateField.adjoin.powerBasis_gen]
      rfl
    change pb.lift θK hpb_root (eTop θ) = θK
    rw [heTop_θ, PowerBasis.lift_gen]
  -- Show `ψAlg z = sepLiftFun p K ⟨z.1, hE_le z.2⟩` for ALL `z : E`!
  have hψ_le1 : ∀ z : E, hahnVal p (embKm p 0 z.1) ≤ 1 →
      ψAlg z = sepLiftFun p K ⟨z.1, hE_le z.2⟩ := by
    intro z hz1
    -- Express `z` as `g(θ)` via `pb.basis.sum_repr`.
    let g : Polynomial (RatFunc (ZMod p)) :=
      ∑ i : Fin pb.dim, Polynomial.C (pb.basis.repr (eTop z) i) * Polynomial.X ^ i.val
    have hg_eval_E : Polynomial.aeval θ g = z := by
      have h1 : Polynomial.aeval pb.gen g = eTop z := by
        simp only [g, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
        have hsum := pb.basis.sum_repr (eTop z)
        conv_rhs => rw [← hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, pb.basis_eq_pow]
      have h2 := congrArg Fθ.val h1
      rw [← Polynomial.aeval_algHom_apply] at h2
      have hgen : Fθ.val pb.gen = θ := by
        rw [IntermediateField.adjoin.powerBasis_gen]; rfl
      rw [hgen] at h2
      exact h2
    have hg_eval_K0 : g.eval₂ (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))) θ.1 = z.1 := by
      have h := congrArg E.val hg_eval_E
      rw [← Polynomial.aeval_algHom_apply] at h
      exact h
    have hg_eval_K : g.eval₂ (ratFuncToModelT0 p K) θK = ψAlg z := by
      have h := congrArg ψAlg hg_eval_E
      rw [← Polynomial.aeval_algHom_apply, hψ_θ] at h
      exact h
    obtain ⟨D, G, hD_ne, hG_map⟩ := polyFp_clear_denom p g
    have hrel_K0 : algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) D * z.1 =
        (G.map (algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)))).eval θ.1 := by
      have hcomp : algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) =
          (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))).comp
            (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) :=
        RingHom.ext fun f => IsScalarTower.algebraMap_apply (Polynomial (ZMod p))
          (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) f
      rw [Polynomial.eval_map]
      conv_rhs => rw [hcomp, ← Polynomial.eval₂_map, hG_map, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, hg_eval_K0]
      rw [IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (LaurentSeries (ZMod p))]
    have hrel_K : polyFpToModel p K D * ψAlg z = (G.map (polyFpToModel p K)).eval θK := by
      have hcomp : polyFpToModel p K =
          (ratFuncToModelT0 p K).comp (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) :=
        RingHom.ext fun f => (ratFuncToModelT0_algebraMap p K f).symm
      rw [Polynomial.eval_map]
      conv_rhs => rw [hcomp, ← Polynomial.eval₂_map, hG_map, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, ratFuncToModelT0_algebraMap, hg_eval_K]
    have hz_lift : IsSepLift p K z.1 (ψAlg z) :=
      isSepLift_of_poly_relation hθ1 hθK_lift hz1 hD_ne hrel_K0 hrel_K
    have hz_root : (minpoly (RatFunc (ZMod p)) z.1).eval₂ (ratFuncToModelT0 p K) (ψAlg z) = 0 := by
      have hmp : minpoly (RatFunc (ZMod p)) z = minpoly (RatFunc (ZMod p)) z.1 :=
        (minpoly.algHom_eq E.val E.val.injective z).symm
      have h1 := congrArg ψAlg (minpoly.aeval (RatFunc (ZMod p)) z)
      rw [← Polynomial.aeval_algHom_apply, map_zero, hmp] at h1
      exact h1
    exact sepLiftFun_unique_le_one K ⟨z.1, hE_le z.2⟩ hz1 hz_root hz_lift
  refine ⟨E, hE_le, ψAlg.toRingHom, hxE, hyE, fun z => ?_⟩
  by_cases hz1 : hahnVal p (embKm p 0 z.1) ≤ 1
  · exact hψ_le1 z hz1
  · have hzinv1 : hahnVal p (embKm p 0 (z⁻¹).1) ≤ 1 := by
      have hgt : 1 < hahnVal p (embKm p 0 z.1) := not_le.mp hz1
      change hahnVal p (embKm p 0 (z.1)⁻¹) ≤ 1
      rw [map_inv₀, map_inv₀]
      exact (inv_lt_one_of_one_lt₀ hgt).le
    have hinv := hψ_le1 z⁻¹ hzinv1
    have hsep_inv : sepLiftFun p K ⟨z.1, hE_le z.2⟩ =
        (sepLiftFun p K ⟨(z⁻¹).1, hE_le (z⁻¹).2⟩)⁻¹ := by
      simp only [sepLiftFun, hz1, ↓reduceDIte, hzinv1]
    rw [hsep_inv, ← hinv]
    change ψAlg z = (ψAlg z⁻¹)⁻¹
    rw [map_inv₀, inv_inv]

/-- **The unique Henselian valued-field embedding `K_sep →+* K`** (`paper.tex` Lemma 6.4, sentence 2):
for any model `K ⊨ T₀`, `sepLiftFun p K` is a ring homomorphism `KsepSubfield p →+* K` extending
`ratFuncToModelT0 p K` and preserving/reflecting the valuation ring `𝒪`. -/
def sepLiftHom (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p] :
    KsepSubfield p →+* K where
  toFun := sepLiftFun p K
  map_one' := by
    obtain ⟨E, hE, ψ, _, _, hψ⟩ := sepLiftFun_exists_local_hom p K 1 1
    have := (hψ 1).symm
    rwa [map_one] at this
  map_zero' := by
    obtain ⟨E, hE, ψ, _, _, hψ⟩ := sepLiftFun_exists_local_hom p K 0 0
    have := (hψ 0).symm
    rwa [map_zero] at this
  map_add' x y := by
    obtain ⟨E, hE, ψ, hx, hy, hψ⟩ := sepLiftFun_exists_local_hom p K x y
    have h1 : ψ ⟨x.1, hx⟩ = sepLiftFun p K x := hψ ⟨x.1, hx⟩
    have h2 : ψ ⟨y.1, hy⟩ = sepLiftFun p K y := hψ ⟨y.1, hy⟩
    have h3 : ψ ⟨x.1 + y.1, E.add_mem hx hy⟩ = sepLiftFun p K (x + y) := hψ ⟨x.1 + y.1, E.add_mem hx hy⟩
    have hadd : ψ ⟨x.1 + y.1, E.add_mem hx hy⟩ = ψ ⟨x.1, hx⟩ + ψ ⟨y.1, hy⟩ :=
      ψ.map_add ⟨x.1, hx⟩ ⟨y.1, hy⟩
    rw [← h3, hadd, h1, h2]
  map_mul' x y := by
    obtain ⟨E, hE, ψ, hx, hy, hψ⟩ := sepLiftFun_exists_local_hom p K x y
    have h1 : ψ ⟨x.1, hx⟩ = sepLiftFun p K x := hψ ⟨x.1, hx⟩
    have h2 : ψ ⟨y.1, hy⟩ = sepLiftFun p K y := hψ ⟨y.1, hy⟩
    have h3 : ψ ⟨x.1 * y.1, E.mul_mem hx hy⟩ = sepLiftFun p K (x * y) := hψ ⟨x.1 * y.1, E.mul_mem hx hy⟩
    have hmul : ψ ⟨x.1 * y.1, E.mul_mem hx hy⟩ = ψ ⟨x.1, hx⟩ * ψ ⟨y.1, hy⟩ :=
      ψ.map_mul ⟨x.1, hx⟩ ⟨y.1, hy⟩
    rw [← h3, hmul, h1, h2]

private lemma sepLiftHom_apply (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    (x : KsepSubfield p) : sepLiftHom p K x = sepLiftFun p K x := rfl

/-- `sepLiftHom` agrees with `ratFuncToModelT0` on `𝔽_p(t) ⊆ K_sep`. -/
theorem sepLiftHom_ratFunc (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    (x : RatFunc (ZMod p)) :
    sepLiftHom p K ⟨algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) x,
      IntermediateField.algebraMap_mem (KsepSubfield p) x⟩ = ratFuncToModelT0 p K x := by
  have _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
  have hpoly : ∀ f : Polynomial (ZMod p),
      sepLiftHom p K ⟨algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) f, by
        have h1 : algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) f =
            algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))
              (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) f) :=
          IsScalarTower.algebraMap_apply _ _ _ f
        rw [h1]; exact IntermediateField.algebraMap_mem (KsepSubfield p) _⟩ = polyFpToModel p K f := by
    intro f
    let fSep : KsepSubfield p := ⟨algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) f, by
      have h1 : algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) f =
          algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))
            (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) f) :=
        IsScalarTower.algebraMap_apply _ _ _ f
      rw [h1]; exact IntermediateField.algebraMap_mem (KsepSubfield p) _⟩
    have h1 : hahnVal p (embKm p 0 fSep.1) ≤ 1 :=
      ((val_laurent_le_exp_neg_iff p _ 0).mpr fun n hn => by
        rw [laurent_coeff_algebraMap_poly, ite_eq_right (by omega)]).2
    change sepLiftFun p K fSep = polyFpToModel p K f
    symm
    refine sepLiftFun_unique_le_one K fSep h1 ?_ ?_
    · have halg : fSep.1 =
          algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))
            (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) f) :=
        IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) f
      rw [halg, minpoly.eq_X_sub_C, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
        ratFuncToModelT0_algebraMap, sub_self]
    · intro M
      refine ⟨f, by simp [fSep, (Real.exp_pos _).le], by simp⟩
  have hnd := (RatFunc.num_div_denom x).symm
  let n : KsepSubfield p := ⟨algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) x.num, by
    have : algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) x.num =
        algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))
          (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) x.num) :=
      IsScalarTower.algebraMap_apply _ _ _ _
    rw [this]; exact IntermediateField.algebraMap_mem _ _⟩
  let d : KsepSubfield p := ⟨algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) x.denom, by
    have : algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) x.denom =
        algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))
          (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) x.denom) :=
      IsScalarTower.algebraMap_apply _ _ _ _
    rw [this]; exact IntermediateField.algebraMap_mem _ _⟩
  have hxeq : (⟨algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) x,
      IntermediateField.algebraMap_mem (KsepSubfield p) x⟩ : KsepSubfield p) = n / d := by
    apply Subtype.ext
    change algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) x =
      algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) x.num /
      algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) x.denom
    conv_lhs => rw [hnd, map_div₀]
    rw [IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (LaurentSeries (ZMod p)),
      IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (LaurentSeries (ZMod p))]
  rw [hxeq, map_div₀, hpoly x.num, hpoly x.denom]
  conv_rhs => rw [hnd, map_div₀, ratFuncToModelT0_algebraMap, ratFuncToModelT0_algebraMap]

/-- `sepLiftHom` preserves and reflects the valuation ring `𝒪`! -/
theorem sepLiftHom_val_le_one_iff (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    (x : KsepSubfield p) :
    valOfModelT0 p K (sepLiftHom p K x) ≤ 1 ↔ hahnVal p (embKm p 0 x.1) ≤ 1 := by
  have _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
  obtain ⟨htK_ne, htK_lt⟩ := t_mem_maxIdeal_of_modelT0 (p := p) (K := K)
  have htK_pos : 0 < valOfModelT0 p K (tConstVal K) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr htK_ne)
  by_cases hx1 : hahnVal p (embKm p 0 x.1) ≤ 1
  · exact iff_of_true (isSepLift_val_le_one (sepLiftFun_spec_le_one K x hx1).2) hx1
  · refine iff_of_false ?_ hx1
    have hgt : 1 < hahnVal p (embKm p 0 x.1) := not_le.mp hx1
    have hx_ne : x.1 ≠ 0 := by
      intro h0; rw [h0, map_zero, map_zero] at hgt; exact not_lt_of_ge zero_le_one hgt
    have hxinv_lt1 : hahnVal p (embKm p 0 (x⁻¹).1) < 1 := by
      change hahnVal p (embKm p 0 (x.1)⁻¹) < 1
      rw [map_inv₀, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hgt
    have hxinv_ne : (x⁻¹).1 ≠ 0 := inv_ne_zero hx_ne
    obtain ⟨n, hn⟩ := exists_nat_valK0_eq_exp_neg p hxinv_ne hxinv_lt1.le
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0, Nat.cast_zero, neg_zero, Real.exp_zero] at hn
      have h1 : hahnVal p (embKm p 0 (x⁻¹).1) = 1 := by exact_mod_cast hn
      exact hxinv_lt1.ne h1
    have hval_inv : valOfModelT0 p K (sepLiftHom p K x⁻¹) = valOfModelT0 p K (tConstVal K) ^ n :=
      isSepLift_val_eq_pow (sepLiftFun_spec_le_one K x⁻¹ hxinv_lt1.le).2 hn
    have hlt1 : valOfModelT0 p K (sepLiftHom p K x⁻¹) < 1 := by
      rw [hval_inv]
      simpa using pow_lt_pow_of_lt_one_groupWithZero htK_pos htK_lt hn_pos
    have hinv_ne : sepLiftHom p K x⁻¹ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hval_inv
      have hpow_ne : valOfModelT0 p K (tConstVal K) ^ n ≠ 0 := by
        rw [← map_pow]; exact (Valuation.ne_zero_iff _).mpr (pow_ne_zero n htK_ne)
      exact hpow_ne hval_inv.symm
    rw [map_inv₀] at hlt1 hinv_ne
    have hval_ne : valOfModelT0 p K (sepLiftHom p K x) ≠ 0 := by
      intro h0
      have : sepLiftHom p K x = 0 := (Valuation.zero_iff _).mp h0
      rw [this, inv_zero] at hinv_ne; exact hinv_ne rfl
    intro hle
    have h1 : 1 ≤ (valOfModelT0 p K (sepLiftHom p K x))⁻¹ := by
      rw [← mul_inv_cancel₀ hval_ne]
      exact (mul_le_mul_of_nonneg_right hle zero_le).trans (one_mul _).le
    rw [← map_inv₀] at h1
    exact not_lt_of_ge h1 hlt1

/-- **Uniqueness of `sepLiftHom`**: ANY `t`-preserving, `𝒪`-preserving/reflecting ring hom
`g : KsepSubfield p →+* K` equals `sepLiftHom p K`! -/
theorem sepLiftHom_unique {p : ℕ} [Fact p.Prime] {K : Type u}
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    (g : KsepSubfield p →+* K)
    (hgt : g ⟨algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) RatFunc.X,
      IntermediateField.algebraMap_mem _ _⟩ = tConstVal K)
    (hgO : ∀ x : KsepSubfield p, valOfModelT0 p K (g x) ≤ 1 ↔ hahnVal p (embKm p 0 x.1) ≤ 1) :
    g = sepLiftHom p K := by
  have _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
  let _ : Algebra (RatFunc (ZMod p)) (KsepSubfield p) := Subalgebra.algebra (KsepSubfield p).toSubalgebra
  let tK := tConstVal K
  let tSep : KsepSubfield p :=
    ⟨algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) RatFunc.X,
      IntermediateField.algebraMap_mem _ _⟩
  -- Step 1: `g` agrees with `ratFuncToModelT0` on `𝔽_p(t)`.
  have hg_poly : ∀ f : Polynomial (ZMod p),
      g ⟨algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) f, by
        have h1 : algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) f =
            algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))
              (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) f) :=
          IsScalarTower.algebraMap_apply _ _ _ f
        rw [h1]; exact IntermediateField.algebraMap_mem _ _⟩ = polyFpToModel p K f := by
    let ιPoly : Polynomial (ZMod p) →+* KsepSubfield p :=
      { toFun := fun f => ⟨algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) f, by
          have h1 : algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) f =
              algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))
                (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) f) :=
            IsScalarTower.algebraMap_apply _ _ _ f
          rw [h1]; exact IntermediateField.algebraMap_mem _ _⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ a b)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ a b) }
    have hcomp : g.comp ιPoly = polyFpToModel p K := by
      refine Polynomial.ringHom_ext' ?_ ?_
      · exact RingHom.ext fun a => by
          change g (ιPoly (Polynomial.C a)) =
            Polynomial.eval₂ (ZMod.castHom (dvd_refl p) K) (tConstVal K) (Polynomial.C a)
          rw [Polynomial.eval₂_C, ← ZMod.natCast_zmod_val a, map_natCast, map_natCast, map_natCast, map_natCast]
      · change g (ιPoly Polynomial.X) =
          Polynomial.eval₂ (ZMod.castHom (dvd_refl p) K) (tConstVal K) Polynomial.X
        rw [Polynomial.eval₂_X]
        have hX : ιPoly Polynomial.X = tSep := by
          apply Subtype.ext
          change algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) Polynomial.X =
            algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) RatFunc.X
          rw [IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (LaurentSeries (ZMod p)),
            RatFunc.algebraMap_X]
        rw [hX]
        exact hgt
    intro f
    exact RingHom.congr_fun hcomp f
  have hg_rat : ∀ r : RatFunc (ZMod p),
      g ⟨algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) r,
        IntermediateField.algebraMap_mem _ _⟩ = ratFuncToModelT0 p K r := by
    intro r
    have hnd := (RatFunc.num_div_denom r).symm
    let n : KsepSubfield p := ⟨algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) r.num, by
      rw [IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (LaurentSeries (ZMod p))]
      exact IntermediateField.algebraMap_mem _ _⟩
    let d : KsepSubfield p := ⟨algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) r.denom, by
      rw [IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (LaurentSeries (ZMod p))]
      exact IntermediateField.algebraMap_mem _ _⟩
    have hreq : (⟨algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) r,
        IntermediateField.algebraMap_mem _ _⟩ : KsepSubfield p) = n / d := by
      apply Subtype.ext
      change algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) r =
        algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) r.num /
        algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) r.denom
      conv_lhs => rw [hnd, map_div₀]
      rw [IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (LaurentSeries (ZMod p)),
        IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (LaurentSeries (ZMod p))]
    rw [hreq, map_div₀, hg_poly r.num, hg_poly r.denom]
    conv_rhs => rw [hnd, map_div₀, ratFuncToModelT0_algebraMap, ratFuncToModelT0_algebraMap]
  -- Step 2: Show `g x = sepLiftHom p K x` whenever `vK0 x ≤ 1`.
  have hg_le1 : ∀ x : KsepSubfield p, hahnVal p (embKm p 0 x.1) ≤ 1 → g x = sepLiftHom p K x := by
    intro x hx1
    rw [sepLiftHom_apply]
    refine sepLiftFun_unique_le_one K x hx1 ?_ ?_
    · -- `g x` is a root of `minpoly 𝔽_p(t) x.1`!
      have hmin0 : (minpoly (RatFunc (ZMod p)) x.1).eval₂
          (algebraMap (RatFunc (ZMod p)) (KsepSubfield p)) x = 0 := by
        apply Subtype.ext
        have h1 : (KsepSubfield p).val.toRingHom.comp (algebraMap (RatFunc (ZMod p)) (KsepSubfield p)) =
            algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) := RingHom.ext fun _ => rfl
        have h2 := Polynomial.hom_eval₂ (minpoly (RatFunc (ZMod p)) x.1)
          (algebraMap (RatFunc (ZMod p)) (KsepSubfield p)) (KsepSubfield p).val.toRingHom x
        change (KsepSubfield p).val.toRingHom _ = (KsepSubfield p).val.toRingHom 0
        rw [h2, h1, map_zero]
        exact minpoly.aeval (RatFunc (ZMod p)) x.1
      have h3 := congrArg g hmin0
      rw [map_zero, Polynomial.hom_eval₂] at h3
      have hcomp : g.comp (algebraMap (RatFunc (ZMod p)) (KsepSubfield p)) = ratFuncToModelT0 p K :=
        RingHom.ext hg_rat
      rwa [hcomp] at h3
    · -- `IsSepLift p K x.1 (g x)` via `hgO` on `(x - a) / t^M`!
      intro M
      obtain ⟨a, hxa⟩ := laurent_trunc_poly p x.1 hx1 M
      refine ⟨a, hxa, ?_⟩
      let aSep : KsepSubfield p := ⟨algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) a, by
        rw [IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (LaurentSeries (ZMod p))]
        exact IntermediateField.algebraMap_mem _ _⟩
      have hdiv_K0 : hahnVal p (embKm p 0 ((x - aSep) / tSep ^ M).1) ≤ 1 := by
        change hahnVal p (embKm p 0 ((x.1 - algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) a) /
          (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) RatFunc.X) ^ M)) ≤ 1
        rw [map_div₀, map_div₀, map_pow, map_pow, RatFunc.coe_X]
        have hX_val : ((hahnVal p (embKm p 0 (HahnSeries.single (1 : ℤ) (1 : ZMod p)))) : ℝ) = Real.exp (-1) := by
          have h1 : embKm p 0 (HahnSeries.single (1 : ℤ) (1 : ZMod p)) = tHahn p := by
            change HahnSeries.embDomain _ (HahnSeries.single (1 : ℤ) (1 : ZMod p)) = tHahn p
            rw [HahnSeries.embDomain_single]; simp [tHahn, scaleZToQ]
          rw [h1, tHahn, hahnVal_single p one_ne_zero]
          norm_num
        rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_one, hX_val,
          ← Real.exp_nat_mul, div_le_one (Real.exp_pos _)]
        simpa [mul_neg, mul_one] using hxa
      have hdiv_K : valOfModelT0 p K (g ((x - aSep) / tSep ^ M)) ≤ 1 := (hgO _).mpr hdiv_K0
      rw [map_div₀, map_sub, map_pow, hg_poly a, hgt, map_div₀, map_pow] at hdiv_K
      obtain ⟨htK_ne, _⟩ := t_mem_maxIdeal_of_modelT0 (p := p) (K := K)
      have hpow_ne : valOfModelT0 p K tK ^ M ≠ 0 := by
        rw [← map_pow]; exact (Valuation.ne_zero_iff _).mpr (pow_ne_zero M htK_ne)
      calc valOfModelT0 p K (g x - polyFpToModel p K a)
          = (valOfModelT0 p K (g x - polyFpToModel p K a) / valOfModelT0 p K tK ^ M) * valOfModelT0 p K tK ^ M :=
            (div_mul_cancel₀ _ hpow_ne).symm
        _ ≤ 1 * valOfModelT0 p K tK ^ M := mul_le_mul_of_nonneg_right hdiv_K zero_le
        _ = valOfModelT0 p K tK ^ M := one_mul _
  -- Step 3: Extend to all `x : KsepSubfield p` (using `x⁻¹` when `vK0 x > 1`).
  refine RingHom.ext fun x => ?_
  by_cases hx1 : hahnVal p (embKm p 0 x.1) ≤ 1
  · exact hg_le1 x hx1
  · have hxinv1 : hahnVal p (embKm p 0 (x⁻¹).1) ≤ 1 := by
      change hahnVal p (embKm p 0 (x.1)⁻¹) ≤ 1
      rw [map_inv₀, map_inv₀]
      exact (inv_lt_one_of_one_lt₀ (not_le.mp hx1)).le
    have hinv := hg_le1 x⁻¹ hxinv1
    rw [map_inv₀, map_inv₀] at hinv
    exact inv_injective hinv

end HenselianSepLift

/-! ### Part 6C: Unique Extension from `K_sep` to `K_alg` via `invFrobPow` -/

section KalgEmbedding

/-- Every element `x ∈ K_alg` has some `p^N`-th power lying in `K_sep ⊆ K_0 = 𝔽_p((t))`
(`K_alg` is the perfect hull of `K_sep`)! -/
theorem exists_pow_char_mem_Ksep (p : ℕ) [Fact p.Prime] (x : KalgField p) :
    ∃ (N : ℕ) (z : KsepSubfield p), x.1.1 ^ (p ^ N) = embKm p 0 z.1 := by
  obtain ⟨m, y, hy⟩ := x.1.2
  -- Show `y` is algebraic over `𝔽_p(t)` inside `𝔽_p((t))`!
  have hx_alg : IsAlgebraic (ratFuncSubfield p) x.1 := x.2
  obtain ⟨P, hP_ne, hP_root⟩ := hx_alg
  let eRat : RatFunc (ZMod p) ≃+* ratFuncSubfield p :=
    RingEquiv.ofBijective (ratFuncToF0 p).rangeRestrictField
      ⟨fun a b h => (ratFuncToF0 p).injective (congrArg Subtype.val h),
       fun ⟨_, r, hr⟩ => ⟨r, Subtype.ext hr⟩⟩
  let ιK0F0 : LaurentSeries (ZMod p) →+* F0Field p :=
    { toFun := fun w => ⟨embKm p 0 w, ⟨0, w, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  have hcomp_rat : ιK0F0.comp (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))) =
      ratFuncToF0 p := RingHom.ext fun _ => Subtype.ext rfl
  -- Raise `P` to `p^m`-th power of coefficients so `P^{(m)}(x^{p^m}) = (P(x))^{p^m} = 0`,
  -- giving an annihilator of `y` over `𝔽_p(t)`!
  let P_rat : Polynomial (RatFunc (ZMod p)) := P.map eRat.symm.toRingHom
  let frobRat : RatFunc (ZMod p) →+* RatFunc (ZMod p) := iterateFrobenius (RatFunc (ZMod p)) p m
  let Pm : Polynomial (RatFunc (ZMod p)) := P_rat.map frobRat
  have hPm_ne : Pm ≠ 0 := by
    have h1 : P_rat ≠ 0 := Polynomial.map_ne_zero hP_ne
    exact Polynomial.map_ne_zero h1
  have hy_root_Pm : Polynomial.aeval y Pm = 0 := by
    apply ιK0F0.injective
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
    have h1 : ιK0F0 y = x.1 ^ (p ^ m) := by
      apply Subtype.ext
      change embKm p 0 y = x.1.1 ^ (p ^ m)
      rw [← hy, embKm_pow_char_pow]
    rw [h1, hcomp_rat]
    have h2 : (ratFuncToF0 p).comp frobRat = (iterateFrobenius (F0Field p) p m).comp (ratFuncToF0 p) := by
      refine RingHom.ext fun r => ?_
      change ratFuncToF0 p (r ^ (p ^ m)) = (ratFuncToF0 p r) ^ (p ^ m)
      exact map_pow (ratFuncToF0 p) r (p ^ m)
    rw [Polynomial.eval₂_map, h2]
    change P_rat.eval₂ ((iterateFrobenius (F0Field p) p m).comp (ratFuncToF0 p))
      ((iterateFrobenius (F0Field p) p m) x.1) = 0
    rw [← Polynomial.hom_eval₂ P_rat (ratFuncToF0 p) (iterateFrobenius (F0Field p) p m) x.1]
    have hPx0 : P_rat.eval₂ (ratFuncToF0 p) x.1 = 0 := by
      rw [Polynomial.eval₂_map]
      have hcomp_e : (ratFuncToF0 p).comp eRat.symm.toRingHom = (ratFuncSubfield p).subtype := by
        refine RingHom.ext fun u => ?_
        have h := congrArg Subtype.val (eRat.apply_symm_apply u)
        exact h
      rw [hcomp_e]
      exact hP_root
    rw [hPx0, map_zero]
  have hy_int : IsIntegral (RatFunc (ZMod p)) y := IsAlgebraic.isIntegral ⟨Pm, hPm_ne, hy_root_Pm⟩
  have hmp_irred : Irreducible (minpoly (RatFunc (ZMod p)) y) := minpoly.irreducible hy_int
  obtain ⟨e, g, hg_sep, hg_exp⟩ :=
    Polynomial.exists_separable_of_irreducible p hmp_irred (Fact.out : p.Prime).ne_zero
  have hz_root : Polynomial.aeval (y ^ (p ^ e)) g = 0 := by
    have h0 := minpoly.aeval (RatFunc (ZMod p)) y
    rw [← hg_exp, Polynomial.aeval_def, eval₂_expand_eq] at h0
    exact h0
  have hz_sep : IsSeparable (RatFunc (ZMod p)) (y ^ (p ^ e)) :=
    Polynomial.Separable.of_dvd hg_sep (minpoly.dvd (RatFunc (ZMod p)) (y ^ (p ^ e)) hz_root)
  refine ⟨m + e, ⟨y ^ (p ^ e), (mem_separableClosure_iff).mpr hz_sep⟩, ?_⟩
  rw [pow_add, pow_mul, ← hy, embKm_pow_char_pow, map_pow]

/-- Canonical embedding `K_sep ↪ K_alg`. -/
def ksepToKalg (p : ℕ) [Fact p.Prime] : KsepSubfield p →+* KalgField p where
  toFun z := ⟨⟨embKm p 0 z.1, ⟨0, z.1, rfl⟩⟩, by
    have hz_int : IsIntegral (RatFunc (ZMod p)) z.1 := ((mem_separableClosure_iff).mp z.2).isIntegral
    let eRat : RatFunc (ZMod p) ≃+* ratFuncSubfield p :=
      RingEquiv.ofBijective (ratFuncToF0 p).rangeRestrictField
        ⟨fun a b h => (ratFuncToF0 p).injective (congrArg Subtype.val h),
         fun ⟨_, r, hr⟩ => ⟨r, Subtype.ext hr⟩⟩
    let P := (minpoly (RatFunc (ZMod p)) z.1).map eRat.toRingHom
    refine ⟨P, Polynomial.map_ne_zero (minpoly.ne_zero hz_int), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    let ιK0F0 : LaurentSeries (ZMod p) →+* F0Field p :=
      { toFun := fun w => ⟨embKm p 0 w, ⟨0, w, rfl⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ a b)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ a b) }
    have hcomp : (algebraMap (ratFuncSubfield p) (F0Field p)).comp eRat.toRingHom =
        ιK0F0.comp (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))) :=
      RingHom.ext fun _ => Subtype.ext rfl
    rw [hcomp]
    change (minpoly (RatFunc (ZMod p)) z.1).eval₂
      (ιK0F0.comp (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)))) (ιK0F0 z.1) = 0
    rw [← Polynomial.hom_eval₂ (minpoly (RatFunc (ZMod p)) z.1)
      (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))) ιK0F0 z.1,
      show (minpoly (RatFunc (ZMod p)) z.1).eval₂ (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))) z.1 =
        Polynomial.aeval z.1 (minpoly (RatFunc (ZMod p)) z.1) from rfl,
      minpoly.aeval, map_zero]⟩
  map_one' := Subtype.ext (Subtype.ext (map_one _))
  map_mul' a b := Subtype.ext (Subtype.ext (map_mul _ a.1 b.1))
  map_zero' := Subtype.ext (Subtype.ext (map_zero _))
  map_add' a b := Subtype.ext (Subtype.ext (map_add _ a.1 b.1))

/-- Iterated Frobenius power `x ^ (p ^ N)` is injective in any char-`p` domain. -/
private lemma pow_char_pow_injective {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R]
    [CharP R p] (N : ℕ) {a b : R} (h : a ^ (p ^ N) = b ^ (p ^ N)) : a = b := by
  have : ExpChar R p := .prime (Fact.out : p.Prime)
  induction N with
  | zero => simpa using h
  | succ N ih =>
    apply ih
    rw [pow_succ, pow_mul, pow_mul] at h
    exact frobenius_inj R p h

/-- Underlying function of `kalgToModelT0`: unique `p^N`-th root in perfect `K` of `sepLiftHom p K`. -/
private def kalgLiftVal (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    (x : KalgField p) : K :=
  let _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
  let _ : PerfectField K := perfectField_of_modelT0 p K
  let N := Classical.choose (exists_pow_char_mem_Ksep p x)
  let z := Classical.choose (Classical.choose_spec (exists_pow_char_mem_Ksep p x))
  invFrobPow p N (sepLiftHom p K z)

private lemma kalgLiftVal_pow (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    (x : KalgField p) (N : ℕ) (z : KsepSubfield p)
    (hxz : x.1.1 ^ (p ^ N) = embKm p 0 z.1) :
    kalgLiftVal p K x ^ (p ^ N) = sepLiftHom p K z := by
  have _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
  have _ : PerfectField K := perfectField_of_modelT0 p K
  set N₀ := Classical.choose (exists_pow_char_mem_Ksep p x)
  set z₀ := Classical.choose (Classical.choose_spec (exists_pow_char_mem_Ksep p x))
  have hxz₀ : x.1.1 ^ (p ^ N₀) = embKm p 0 z₀.1 :=
    Classical.choose_spec (Classical.choose_spec (exists_pow_char_mem_Ksep p x))
  have hlift0 : kalgLiftVal p K x ^ (p ^ N₀) = sepLiftHom p K z₀ := invFrobPow_pow p N₀ _
  apply pow_char_pow_injective (p := p) N₀
  rw [← pow_mul, mul_comm (p ^ N) (p ^ N₀), pow_mul, hlift0, ← map_pow, ← map_pow]
  congr 1
  apply Subtype.ext
  apply (embKm p 0).injective
  rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, map_pow, map_pow, ← hxz₀, ← hxz,
    ← pow_mul, ← pow_mul, mul_comm]

/-- **Unique canonical `Lval`-embedding `K_alg →+* K`** into any model `K ⊨ T₀`, obtained by
taking unique `p^N`-th roots in perfect `K` of `sepLiftHom p K`! -/
def kalgToModelT0 (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p] :
    KalgField p →+* K where
  toFun := kalgLiftVal p K
  map_one' := by
    have h := kalgLiftVal_pow p K 1 0 1 (by simp)
    simpa using h
  map_zero' := by
    have h := kalgLiftVal_pow p K 0 0 0 (by simp)
    simpa using h
  map_add' x y := by
    have _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
    obtain ⟨N₁, z₁, h₁⟩ := exists_pow_char_mem_Ksep p x
    obtain ⟨N₂, z₂, h₂⟩ := exists_pow_char_mem_Ksep p y
    let N := N₁ + N₂
    let w₁ : KsepSubfield p := z₁ ^ (p ^ N₂)
    let w₂ : KsepSubfield p := z₂ ^ (p ^ N₁)
    have hxy : (x + y).1.1 ^ (p ^ N) = embKm p 0 (w₁ + w₂).1 := by
      change (x.1.1 + y.1.1) ^ (p ^ N) = embKm p 0 (z₁.1 ^ (p ^ N₂) + z₂.1 ^ (p ^ N₁))
      have hadd_p : ∀ (a b : HahnQ p) (k : ℕ), (a + b) ^ (p ^ k) = a ^ (p ^ k) + b ^ (p ^ k) := by
        intro a b k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]
      rw [hadd_p, map_add, map_pow, map_pow, ← h₁, ← h₂, ← pow_mul, ← pow_mul, ← pow_add,
        ← pow_add, add_comm N₂ N₁]
    apply pow_char_pow_injective (p := p) N
    have hadd_K : ∀ (a b : K) (k : ℕ), (a + b) ^ (p ^ k) = a ^ (p ^ k) + b ^ (p ^ k) := by
      intro a b k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]
    rw [kalgLiftVal_pow p K (x + y) N (w₁ + w₂) hxy, map_add, hadd_K, map_pow, map_pow]
    have hxN : kalgLiftVal p K x ^ (p ^ N) = sepLiftHom p K z₁ ^ (p ^ N₂) := by
      rw [show N = N₁ + N₂ from rfl, pow_add, pow_mul, kalgLiftVal_pow p K x N₁ z₁ h₁]
    have hyN : kalgLiftVal p K y ^ (p ^ N) = sepLiftHom p K z₂ ^ (p ^ N₁) := by
      rw [show N = N₂ + N₁ from add_comm N₁ N₂, pow_add, pow_mul, kalgLiftVal_pow p K y N₂ z₂ h₂]
    rw [hxN, hyN]
  map_mul' x y := by
    have _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
    obtain ⟨N₁, z₁, h₁⟩ := exists_pow_char_mem_Ksep p x
    obtain ⟨N₂, z₂, h₂⟩ := exists_pow_char_mem_Ksep p y
    let N := N₁ + N₂
    let w₁ : KsepSubfield p := z₁ ^ (p ^ N₂)
    let w₂ : KsepSubfield p := z₂ ^ (p ^ N₁)
    have hxy : (x * y).1.1 ^ (p ^ N) = embKm p 0 (w₁ * w₂).1 := by
      change (x.1.1 * y.1.1) ^ (p ^ N) = embKm p 0 (z₁.1 ^ (p ^ N₂) * z₂.1 ^ (p ^ N₁))
      rw [mul_pow, map_mul, map_pow, map_pow, ← h₁, ← h₂, ← pow_mul, ← pow_mul, ← pow_add,
        ← pow_add, add_comm N₂ N₁]
    apply pow_char_pow_injective (p := p) N
    rw [kalgLiftVal_pow p K (x * y) N (w₁ * w₂) hxy, map_mul, mul_pow, map_pow, map_pow]
    have hxN : kalgLiftVal p K x ^ (p ^ N) = sepLiftHom p K z₁ ^ (p ^ N₂) := by
      rw [show N = N₁ + N₂ from rfl, pow_add, pow_mul, kalgLiftVal_pow p K x N₁ z₁ h₁]
    have hyN : kalgLiftVal p K y ^ (p ^ N) = sepLiftHom p K z₂ ^ (p ^ N₁) := by
      rw [show N = N₂ + N₁ from add_comm N₁ N₂, pow_add, pow_mul, kalgLiftVal_pow p K y N₂ z₂ h₂]
    rw [hxN, hyN]

theorem kalgToModelT0_comp_ksep (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    (z : KsepSubfield p) :
    kalgToModelT0 p K (ksepToKalg p z) = sepLiftHom p K z := by
  have h := kalgLiftVal_pow p K (ksepToKalg p z) 0 z (by simp [ksepToKalg])
  simpa [kalgToModelT0] using h

theorem kalgToModelT0_tKalg (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p] :
    kalgToModelT0 p K (tKalg p) = tConstVal K := by
  have _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
  let tSep : KsepSubfield p :=
    ⟨algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) RatFunc.X,
      IntermediateField.algebraMap_mem _ _⟩
  have ht_eq : tKalg p = ksepToKalg p tSep := by
    apply Subtype.ext; apply Subtype.ext
    change tHahn p = embKm p 0 (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) RatFunc.X)
    rw [RatFunc.coe_X]
    change tHahn p = HahnSeries.embDomain _ (HahnSeries.single (1 : ℤ) (1 : ZMod p))
    rw [HahnSeries.embDomain_single]
    simp [tHahn, scaleZToQ]
  rw [ht_eq, kalgToModelT0_comp_ksep, sepLiftHom_ratFunc]
  have hX : (RatFunc.X : RatFunc (ZMod p)) = algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X :=
    (RatFunc.algebraMap_X).symm
  rw [hX, ratFuncToModelT0_algebraMap]
  simp [polyFpToModel]

theorem kalgToModelT0_val_le_one_iff (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    (x : KalgField p) :
    valOfModelT0 p K (kalgToModelT0 p K x) ≤ 1 ↔ valKalg p x ≤ 1 := by
  have _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
  obtain ⟨N, z, hxz⟩ := exists_pow_char_mem_Ksep p x
  have hpos : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  rw [← pow_le_one_iff_le_one (a := valOfModelT0 p K (kalgToModelT0 p K x)) hpos,
    ← pow_le_one_iff_le_one (a := valKalg p x) hpos, ← map_pow, ← map_pow, ← map_pow]
  have hxN : x ^ (p ^ N) = ksepToKalg p z := Subtype.ext (Subtype.ext hxz)
  rw [hxN, kalgToModelT0_comp_ksep, sepLiftHom_val_le_one_iff]
  rfl

/-- **Lemma 6.4 (Part 1 — Unique `Lval`-embedding `K_alg →+* K`)**:
for EVERY model `K ⊨ T₀`, there exists a UNIQUE `t`-preserving, `𝒪`-preserving/reflecting field
homomorphism `K_alg →+* K` (`kalgToModelT0 p K`)! -/
theorem lem_6_4_existsUnique_lval_embedding (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p] :
    ∃! f : KalgField p →+* K,
      f (tKalg p) = tConstVal K ∧
      ∀ x : KalgField p,
        Structure.RelMap (L := L1v) valRingRel ![f x] ↔ valKalg p x ≤ 1 := by
  have _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
  refine ⟨kalgToModelT0 p K, ⟨kalgToModelT0_tKalg p K, fun x => by
    rw [relMap_valRing_iff_val_le_one (p := p), kalgToModelT0_val_le_one_iff]⟩, ?_⟩
  rintro g ⟨hgt, hgO⟩
  have hg_sep : g.comp (ksepToKalg p) = sepLiftHom p K := by
    refine sepLiftHom_unique (g.comp (ksepToKalg p)) ?_ ?_
    · change g (ksepToKalg p ⟨algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) RatFunc.X, _⟩) = tConstVal K
      have ht_eq : ksepToKalg p ⟨algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) RatFunc.X,
          IntermediateField.algebraMap_mem _ _⟩ = tKalg p := by
        apply Subtype.ext; apply Subtype.ext
        change embKm p 0 (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) RatFunc.X) = tHahn p
        rw [RatFunc.coe_X]
        change HahnSeries.embDomain _ (HahnSeries.single (1 : ℤ) (1 : ZMod p)) = tHahn p
        rw [HahnSeries.embDomain_single]; simp [tHahn, scaleZToQ]
      rw [ht_eq]
      exact hgt
    · intro z
      rw [← relMap_valRing_iff_val_le_one (p := p)]
      exact hgO (ksepToKalg p z)
  refine RingHom.ext fun x => ?_
  obtain ⟨N, z, hxz⟩ := exists_pow_char_mem_Ksep p x
  apply pow_char_pow_injective (p := p) N
  rw [← map_pow, ← map_pow]
  have hxN : x ^ (p ^ N) = ksepToKalg p z := Subtype.ext (Subtype.ext hxz)
  rw [hxN, kalgToModelT0_comp_ksep]
  exact RingHom.congr_fun hg_sep z

end KalgEmbedding

/-! ### Part 6D: Relative Algebraic Closure via `(G3)` & Unique `L1v`-Embedding `K_alg ↪[L1v] K` -/

section PrimeModelL1v

/-- **Lemma 6.4 (Part 2 — Relative algebraic closedness via `(G3)`, `paper.tex` line 797)**:
if `K ⊨ T₀ ∪ (G3)`, then the image of `kalgToModelT0 p K` is relatively algebraically closed in `K`! -/
theorem kalgToModelT0_relAlgClosed_of_G3 (p : ℕ) [Fact p.Prime] (K : Type u)
    [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p] [hG3 : K ⊨ theoryG3 p] :
    IsRelAlgClosed (kalgToModelT0 p K).fieldRange := by
  classical
  have _ : CharP K p := charP_of_modelT0 (p := p) (K := K)
  let _ : Algebra (RatFunc (ZMod p)) (KsepSubfield p) := Subalgebra.algebra (KsepSubfield p).toSubalgebra
  let f := kalgToModelT0 p K
  -- Step 1: Every `α ∈ K` algebraic over `f(K_alg)` is algebraic over `𝔽_p(t)` (since `K_alg` is algebraic over `𝔽_p(t)`).
  let _ : Algebra (RatFunc (ZMod p)) K := (ratFuncToModelT0 p K).toAlgebra
  have hrat_mem : ∀ r : RatFunc (ZMod p), ratFuncToModelT0 p K r ∈ f.fieldRange := fun r => by
    refine ⟨ksepToKalg p ⟨algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) r,
      IntermediateField.algebraMap_mem _ _⟩, ?_⟩
    exact (kalgToModelT0_comp_ksep p K _).trans (sepLiftHom_ratFunc p K r)
  have hf_alg_rat : ∀ x : KalgField p, IsAlgebraic (RatFunc (ZMod p)) (f x) := by
    intro x
    obtain ⟨N, z, hxz⟩ := exists_pow_char_mem_Ksep p x
    have hz_int : IsIntegral (RatFunc (ZMod p)) z.1 := ((mem_separableClosure_iff).mp z.2).isIntegral
    let P := minpoly (RatFunc (ZMod p)) z.1
    refine ⟨Polynomial.expand (RatFunc (ZMod p)) (p ^ N) P, ?_, ?_⟩
    · intro h0
      have hexp_ne : Polynomial.expand (RatFunc (ZMod p)) (p ^ N) P ≠ 0 := by
        rw [ne_eq, Polynomial.expand_eq_zero (pow_pos (Fact.out : p.Prime).pos N)]
        exact minpoly.ne_zero hz_int
      exact hexp_ne h0
    · rw [Polynomial.aeval_def, eval₂_expand_eq]
      have hxN : x ^ (p ^ N) = ksepToKalg p z := Subtype.ext (Subtype.ext hxz)
      rw [← map_pow, hxN, kalgToModelT0_comp_ksep]
      have hmin0 : P.eval₂ (algebraMap (RatFunc (ZMod p)) (KsepSubfield p)) z = 0 := by
        apply Subtype.ext
        have h1 : (KsepSubfield p).val.toRingHom.comp (algebraMap (RatFunc (ZMod p)) (KsepSubfield p)) =
            algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) := RingHom.ext fun _ => rfl
        have h2 := Polynomial.hom_eval₂ P (algebraMap (RatFunc (ZMod p)) (KsepSubfield p))
          (KsepSubfield p).val.toRingHom z
        change (KsepSubfield p).val.toRingHom _ = (KsepSubfield p).val.toRingHom 0
        rw [h2, h1, map_zero]
        exact minpoly.aeval (RatFunc (ZMod p)) z.1
      have h3 := congrArg (sepLiftHom p K) hmin0
      rw [map_zero, Polynomial.hom_eval₂] at h3
      have hcomp : (sepLiftHom p K).comp (algebraMap (RatFunc (ZMod p)) (KsepSubfield p)) =
          ratFuncToModelT0 p K := RingHom.ext (sepLiftHom_ratFunc p K)
      rwa [hcomp] at h3
  intro α hα
  -- `α` is integral over `f.fieldRange`, and `f.fieldRange` is integral over `RatFunc (ZMod p)`,
  -- hence `α` is integral over `RatFunc (ZMod p)`!
  have hα_int_rat : IsIntegral (RatFunc (ZMod p)) α := by
    let _ : Algebra (RatFunc (ZMod p)) f.fieldRange :=
      ((ratFuncToModelT0 p K).codRestrict f.fieldRange.toSubring hrat_mem).toAlgebra
    have _ : IsScalarTower (RatFunc (ZMod p)) f.fieldRange K :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have _ : Algebra.IsIntegral (RatFunc (ZMod p)) f.fieldRange := by
      refine ⟨fun u => ?_⟩
      obtain ⟨x, hx⟩ := u.2
      obtain ⟨P, hP_monic, hP_root⟩ := (hf_alg_rat x).isIntegral
      refine ⟨P, hP_monic, ?_⟩
      apply f.fieldRange.subtype.injective
      rw [map_zero, Polynomial.hom_eval₂]
      change P.eval₂ (algebraMap (RatFunc (ZMod p)) K) u.1 = 0
      rw [← hx]
      exact hP_root
    exact isIntegral_trans α hα.isIntegral
  -- Step 2: By `exists_separable_of_irreducible`, `α^{p^e}` is a root of a separable `g ∈ 𝔽_p(t)[X]`.
  obtain ⟨e, g, hg_sep, hg_exp⟩ :=
    Polynomial.exists_separable_of_irreducible p (minpoly.irreducible hα_int_rat)
      (Fact.out : p.Prime).ne_zero
  have hαe_root_g : g.eval₂ (ratFuncToModelT0 p K) (α ^ (p ^ e)) = 0 := by
    have h0 := minpoly.aeval (RatFunc (ZMod p)) α
    rw [← hg_exp, Polynomial.aeval_def, eval₂_expand_eq] at h0
    exact h0
  -- Clear denominators of `g` to `Q ∈ 𝔽_p[t][X]` with `Q` separable over `𝔽_p(t)`.
  obtain ⟨D, Q, hD_ne, hQ_map⟩ := polyFp_clear_denom p g
  have hQ_sep : (Q.map (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))).Separable := by
    rw [hQ_map]
    have hιD_ne : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D ≠ 0 :=
      fun h0 => hD_ne (IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
        (h0.trans (map_zero _).symm))
    obtain ⟨u, w, huw⟩ := hg_sep
    refine ⟨Polynomial.C (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D)⁻¹ * u,
      Polynomial.C (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D)⁻¹ * w, ?_⟩
    rw [Polynomial.derivative_C_mul]
    calc Polynomial.C (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D)⁻¹ * u *
            (Polynomial.C (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D) * g) +
          Polynomial.C (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D)⁻¹ * w *
            (Polynomial.C (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D) * g.derivative)
        = (Polynomial.C (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D)⁻¹ *
            Polynomial.C (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) D)) *
            (u * g + w * g.derivative) := by ring
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hιD_ne, map_one, one_mul, huw]
  have hQ_eval_K : (Q.map (polyFpToModel p K)).eval (α ^ (p ^ e)) = 0 := by
    have hcomp : polyFpToModel p K =
        (ratFuncToModelT0 p K).comp (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) :=
      RingHom.ext fun q => (ratFuncToModelT0_algebraMap p K q).symm
    rw [Polynomial.eval_map, hcomp, ← Polynomial.eval₂_map, hQ_map, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, hαe_root_g, mul_zero]
  -- Step 3: All `r_Q = numRootsInLaurent p Q` roots of `Q` in `𝔽_p((t))` lie in `K_sep ⊆ K_alg`,
  -- and map injectively via `f` to `r_Q` distinct roots of `Q` in `K`!
  let S0 : Finset (LaurentSeries (ZMod p)) :=
    (Q.map (algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)))).roots.toFinset
  have hQK0_ne : Q.map (algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p))) ≠ 0 := by
    have hcomp : algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) =
        (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))).comp
          (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) :=
      RingHom.ext fun q => IsScalarTower.algebraMap_apply (Polynomial (ZMod p))
        (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) q
    rw [hcomp, ← Polynomial.map_map]
    exact Polynomial.map_ne_zero hQ_sep.ne_zero
  have hS0_sep : ∀ β ∈ S0, β ∈ KsepSubfield p := by
    intro β hβ
    rw [mem_separableClosure_iff]
    simp only [S0, Multiset.mem_toFinset, Polynomial.mem_roots hQK0_ne, Polynomial.IsRoot] at hβ
    have hroot_rat : Polynomial.aeval β (Q.map (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))).comp
          (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) =
          algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) :=
        RingHom.ext fun q => (IsScalarTower.algebraMap_apply (Polynomial (ZMod p))
          (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) q).symm
      rw [hcomp, ← Polynomial.eval_map]
      exact hβ
    exact Polynomial.Separable.of_dvd hQ_sep (minpoly.dvd (RatFunc (ZMod p)) β hroot_rat)
  -- Image of `S0` in `K` via `f ∘ ksepToKalg` (= `sepLiftHom`):
  let embedS0 : LaurentSeries (ZMod p) → K := fun β =>
    if h : β ∈ KsepSubfield p then sepLiftHom p K ⟨β, h⟩ else 0
  have hembed_mem : ∀ β ∈ S0, embedS0 β ∈ f.fieldRange := by
    intro β hβ
    have hsep := hS0_sep β hβ
    simp only [embedS0, hsep, ↓reduceDIte]
    exact ⟨ksepToKalg p ⟨β, hsep⟩, kalgToModelT0_comp_ksep p K ⟨β, hsep⟩⟩
  have hembed_root : ∀ β ∈ S0, (Q.map (polyFpToModel p K)).eval (embedS0 β) = 0 := by
    intro β hβ
    have hsep := hS0_sep β hβ
    simp only [embedS0, hsep, ↓reduceDIte]
    simp only [S0, Multiset.mem_toFinset, Polynomial.mem_roots hQK0_ne, Polynomial.IsRoot] at hβ
    have hroot_sep : (Q.map (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)))).eval₂
        (algebraMap (RatFunc (ZMod p)) (KsepSubfield p)) ⟨β, hsep⟩ = 0 := by
      apply Subtype.ext
      have h1 := Polynomial.hom_eval₂ (Q.map (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))))
        (algebraMap (RatFunc (ZMod p)) (KsepSubfield p)) (KsepSubfield p).val.toRingHom ⟨β, hsep⟩
      change (KsepSubfield p).val.toRingHom _ = (KsepSubfield p).val.toRingHom 0
      rw [h1, map_zero, Polynomial.eval₂_map]
      have hcomp : ((KsepSubfield p).val.toRingHom.comp (algebraMap (RatFunc (ZMod p)) (KsepSubfield p))).comp
          (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) =
          algebraMap (Polynomial (ZMod p)) (LaurentSeries (ZMod p)) :=
        RingHom.ext fun q => (IsScalarTower.algebraMap_apply (Polynomial (ZMod p))
          (RatFunc (ZMod p)) (LaurentSeries (ZMod p)) q).symm
      rw [hcomp, ← Polynomial.eval_map]
      exact hβ
    have h3 := congrArg (sepLiftHom p K) hroot_sep
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map] at h3
    have hcomp : ((sepLiftHom p K).comp (algebraMap (RatFunc (ZMod p)) (KsepSubfield p))).comp
        (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) = polyFpToModel p K :=
      RingHom.ext fun q => by
        change sepLiftHom p K ⟨algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))
          (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) q),
          IntermediateField.algebraMap_mem (KsepSubfield p) _⟩ = polyFpToModel p K q
        rw [sepLiftHom_ratFunc, ratFuncToModelT0_algebraMap]
    rw [hcomp, ← Polynomial.eval_map] at h3
    exact h3
  have hembed_inj : Set.InjOn embedS0 S0 := by
    intro β₁ h₁ β₂ h₂ heq
    have hs₁ := hS0_sep β₁ h₁
    have hs₂ := hS0_sep β₂ h₂
    simp only [embedS0, hs₁, hs₂, ↓reduceDIte] at heq
    exact congrArg Subtype.val ((sepLiftHom p K).injective heq)
  -- Step 4: By `(G3)`, `Q` has at most `S0.card = numRootsInLaurent p Q` roots in `K`,
  -- so `α^{p^e}` MUST belong to `S0.image embedS0 ⊆ f.fieldRange`!
  have hQK_ne : Q.map (polyFpToModel p K) ≠ 0 := by
    have hcomp : polyFpToModel p K =
        (ratFuncToModelT0 p K).comp (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))) :=
      RingHom.ext fun q => (ratFuncToModelT0_algebraMap p K q).symm
    rw [hcomp, ← Polynomial.map_map]
    exact Polynomial.map_ne_zero hQ_sep.ne_zero
  have hG3_card : (Q.map (polyFpToModel p K)).roots.toFinset.card ≤ S0.card := by
    have hax : K ⊨ g3Sentence p Q (numRootsInLaurent p Q) :=
      hG3.realize_of_mem _ ⟨Q, hQ_sep, rfl⟩
    exact (realize_g3Sentence_iff_card_le Q (numRootsInLaurent p Q) hQK_ne).mp hax
  have himg_sub : S0.image embedS0 ⊆ (Q.map (polyFpToModel p K)).roots.toFinset := by
    intro y hy
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hy
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hQK_ne, Polynomial.IsRoot]
    exact hembed_root β hβ
  have himg_eq : S0.image embedS0 = (Q.map (polyFpToModel p K)).roots.toFinset :=
    Finset.eq_of_subset_of_card_le himg_sub (by rwa [Finset.card_image_of_injOn hembed_inj])
  have hαe_in_roots : α ^ (p ^ e) ∈ (Q.map (polyFpToModel p K)).roots.toFinset := by
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hQK_ne, Polynomial.IsRoot]
    exact hQ_eval_K
  rw [← himg_eq] at hαe_in_roots
  obtain ⟨β, hβ, hβ_eq⟩ := Finset.mem_image.mp hαe_in_roots
  obtain ⟨γ₀, hγ₀⟩ := hembed_mem β hβ
  -- Step 5: Since `K_alg` is perfect, extract `γ ∈ K_alg` with `γ^{p^e} = γ₀`, forcing `f γ = α`!
  let γ : KalgField p := invFrobPow p e γ₀
  have hγ_pow : γ ^ (p ^ e) = γ₀ := invFrobPow_pow p e γ₀
  refine ⟨γ, ?_⟩
  apply pow_char_pow_injective (p := p) e
  rw [← map_pow, hγ_pow, hγ₀, hβ_eq]

/-- **Lemma 6.4 (`lem:prime` — Unconditional Unique Prime-Model `L1v`-Embedding, Universe-Polymorphic)**:
for EVERY model `K : Type u` of `T_mc` (`[Field K] [L1v.Structure K] [CompatibleL1v K]`),
there exists a **UNIQUE** `L1v`-embedding `K_alg ↪[L1v] K`! -/
theorem lem_6_4_prime_model_l1v_embedding {p : ℕ} [Fact p.Prime] {syn : G4Syntax p}
    (K : Type u) [Field K] [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryTmc p syn] :
    let _ := l1vStructure (valKalg p) (tKalg p)
    ∃! _ : KalgField p ↪[L1v] K, True := by
  let _ := l1vStructure (valKalg p) (tKalg p)
  have _ : K ⊨ theoryT0 p := model_T0_of_model_Tmc (syn := syn)
  have _ : K ⊨ theoryG3 p := model_G3_of_model_Tmc (syn := syn)
  let f : KalgField p →+* K := kalgToModelT0 p K
  have hrel : IsRelAlgClosed f.fieldRange := kalgToModelT0_relAlgClosed_of_G3 p K
  have hft : f (tKalg p) = tConstVal K := kalgToModelT0_tKalg p K
  have hfO : ∀ x : KalgField p,
      Structure.RelMap (L := L1v) valRingRel ![f x] ↔ valKalg p x ≤ 1 := fun x => by
    rw [relMap_valRing_iff_val_le_one (p := p), kalgToModelT0_val_le_one_iff]
  -- Construct `emb : KalgField p ↪[L1v] K` directly across universes `Type 0 → Type u`!
  let eRange : KalgField p ≃+* f.fieldRange := RingEquiv.ofBijective f.rangeRestrictField
    ⟨fun a b h => f.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have hSol_iff : ∀ (d : ℕ) (hd : 1 ≤ d) (a : Fin (d + 1) → KalgField p),
      (∃ y : K, ∑ i : Fin (d + 1), f (a i) * y ^ i.val = 0) ↔
        ∃ y : KalgField p, ∑ i : Fin (d + 1), a i * y ^ i.val = 0 := by
    intro d hd a
    constructor
    · rintro ⟨α, hα⟩
      by_cases hall0 : ∀ i : Fin (d + 1), a i = 0
      · exact ⟨0, by simp [hall0]⟩
      · push Not at hall0
        let P : Polynomial f.fieldRange :=
          ∑ i : Fin (d + 1), Polynomial.C (eRange (a i)) * Polynomial.X ^ i.val
        have hP_ne : P ≠ 0 := by
          obtain ⟨i₀, hi₀⟩ := hall0
          intro hP0
          have hc := congrArg (fun q : Polynomial f.fieldRange => q.coeff i₀.val) hP0
          rw [← Polynomial.lcoeff_apply, map_sum] at hc
          simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
          rw [Finset.sum_eq_single i₀] at hc
          · simp only [↓reduceIte] at hc
            exact hi₀ (eRange.injective (by simpa using hc))
          · intro j _ hj; exact ite_eq_right (fun heq => hj (Fin.ext heq.symm))
          · intro h; exact absurd (Finset.mem_univ _) h
        have hP_root : P.eval₂ f.fieldRange.subtype α = 0 := by
          rw [← hα]
          change (Polynomial.eval₂RingHom f.fieldRange.subtype α) P = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change (Polynomial.C (eRange (a i)) * Polynomial.X ^ i.val).eval₂ f.fieldRange.subtype α = _
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
          rfl
        have hα_mem : α ∈ f.fieldRange := hrel α ⟨P, hP_ne, hP_root⟩
        obtain ⟨y, hy⟩ := hα_mem
        refine ⟨y, f.injective ?_⟩
        rw [map_zero, map_sum]
        rw [← hα]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow, hy]
    · rintro ⟨y, hy⟩
      refine ⟨f y, ?_⟩
      have h := congrArg f hy
      simpa [map_sum, map_mul, map_pow] using h
  let emb : KalgField p ↪[L1v] K :=
    { toFun := f
      inj' := f.injective
      map_fun' := fun {n} fn xs => by
        cases fn with
        | zero =>
          change f 0 = Structure.funMap (L := L1v) zeroFn _
          rw [map_zero, CompatibleL1v.funMap_zero]
        | one =>
          change f 1 = Structure.funMap (L := L1v) oneFn _
          rw [map_one, CompatibleL1v.funMap_one]
        | tConst =>
          change f (tKalg p) = Structure.funMap (L := L1v) tFn _
          rw [hft]
          exact congrArg (Structure.funMap (L := L1v) tFn) (Subsingleton.elim _ _)
        | neg =>
          change f (-(xs 0)) = Structure.funMap (L := L1v) negFn _
          rw [map_neg, CompatibleL1v.funMap_neg]; rfl
        | add =>
          change f (xs 0 + xs 1) = Structure.funMap (L := L1v) addFn _
          rw [map_add, CompatibleL1v.funMap_add]; rfl
        | mul =>
          change f (xs 0 * xs 1) = Structure.funMap (L := L1v) mulFn _
          rw [map_mul, CompatibleL1v.funMap_mul]; rfl
      map_rel' := fun {n} r xs => by
        cases r with
        | isValRing =>
          have hx : (f ∘ xs) = ![f (xs 0)] := by ext i; fin_cases i; rfl
          rw [hx]
          exact hfO (xs 0)
        | sol d hd =>
          have hax : K ⊨ solDefSentence d hd :=
            Theory.realize_sentence_of_mem (theoryT0 p) (by
              simp only [theoryT0, Set.mem_union, Set.mem_ofPred_eq]
              exact Or.inl (Or.inr ⟨d, hd, rfl⟩))
          simp only [solDefSentence, Sentence.Realize, BoundedFormula.realize_alls,
            BoundedFormula.realize_iff, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
            realize_solF, realize_polyEvalT, realize_zeroT, realize_bdVar] at hax
          have hK_sol : Structure.RelMap (L := L1v) (solRel d hd) (f ∘ xs) ↔
              ∃ y : K, ∑ i : Fin (d + 1), f (xs i) * y ^ i.val = 0 := by
            have h := hax (f ∘ xs)
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
            exact h
          rw [hK_sol, hSol_iff d hd xs]
          rfl }
  refine ⟨emb, trivial, fun emb' _ => ?_⟩
  -- Uniqueness: extract underlying `RingHom` of `emb'` and invoke `lem_6_4_existsUnique_lval_embedding`!
  let g : KalgField p →+* K :=
    { toFun := emb'
      map_zero' := by
        have h := emb'.map_fun zeroFn ![]
        change emb' 0 = Structure.funMap (L := L1v) zeroFn _ at h
        rw [CompatibleL1v.funMap_zero] at h
        exact h
      map_one' := by
        have h := emb'.map_fun oneFn ![]
        change emb' 1 = Structure.funMap (L := L1v) oneFn _ at h
        rw [CompatibleL1v.funMap_one] at h
        exact h
      map_add' := fun a b => by
        have h := emb'.map_fun addFn ![a, b]
        change emb' (a + b) = Structure.funMap (L := L1v) addFn (emb' ∘ ![a, b]) at h
        rw [CompatibleL1v.funMap_add] at h
        exact h
      map_mul' := fun a b => by
        have h := emb'.map_fun mulFn ![a, b]
        change emb' (a * b) = Structure.funMap (L := L1v) mulFn (emb' ∘ ![a, b]) at h
        rw [CompatibleL1v.funMap_mul] at h
        exact h }
  have hgt : g (tKalg p) = tConstVal K := by
    have h := emb'.map_fun tFn ![]
    change g (tKalg p) = Structure.funMap (L := L1v) tFn (emb' ∘ ![]) at h
    exact h.trans (congrArg (Structure.funMap (L := L1v) tFn) (Subsingleton.elim _ _))
  have hgO : ∀ x : KalgField p, Structure.RelMap (L := L1v) valRingRel ![g x] ↔ valKalg p x ≤ 1 := by
    intro x
    have h := emb'.map_rel valRingRel ![x]
    have hx : (emb' ∘ ![x]) = ![g x] := by ext i; fin_cases i; rfl
    rw [hx] at h
    exact h
  have huniq := (lem_6_4_existsUnique_lval_embedding p K).unique ⟨hgt, hgO⟩ ⟨hft, hfO⟩
  ext x
  exact RingHom.congr_fun huniq x

/-- **Lemma 6.4 (`lem:prime`, Bare `L1v.Structure` Version Matching `Section8_MainTheorem.MonographCoreResults.prime_Kalg`)**:
for ANY `M : Type u` with ONLY `[L1v.Structure M] [M ⊨ theoryTmc p syn]` (no `[Field M]` or
`[CompatibleL1v M]` assumptions needed!), there exists a unique `L1v`-embedding `K_alg ↪[L1v] M`! -/
theorem lem_6_4_prime_model_of_structure {p : ℕ} [Fact p.Prime] {syn : G4Syntax p}
    (M : Type u) [L1v.Structure M] [M ⊨ theoryTmc p syn] :
    let _ := l1vStructureOfSubring (ValRing (valKalg p)) (tKalg p)
    ∃! _ : KalgField p ↪[L1v] M, True := by
  have _ : M ⊨ theoryT0 p := model_T0_of_model_Tmc (syn := syn)
  let _ : Field M := fieldOfModelT0 p M
  have _ : CompatibleL1v M := compatibleL1v_fieldOfModelT0 p M
  exact lem_6_4_prime_model_l1v_embedding (p := p) (syn := syn) M

/-- Direct `Nonempty` corollary matching the exact signature of
`Section8_MainTheorem.MonographCoreResults.prime_Kalg`! -/
theorem lem_6_4_prime_Kalg {p : ℕ} [Fact p.Prime] (syn : G4Syntax p) :
    let _ := l1vStructureOfSubring (ValRing (valKalg p)) (tKalg p)
    ∀ (M : Type) [Nonempty M] [L1v.Structure M] [M ⊨ theoryTmc p syn],
      Nonempty (KalgField p ↪[L1v] M) := fun M _ _ _ =>
  let ⟨emb, _, _⟩ := lem_6_4_prime_model_of_structure (p := p) (syn := syn) M
  ⟨emb⟩

end PrimeModelL1v

end Lemma64PrimeModel

end MVLean.Research.PerfectHullMonograph.Section6

