/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Algebra.ValuedFields.Henselian
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum

/-!
# Higher-Level Leading-Term Structures $\mathrm{RV}_\gamma$, Newton–Hensel Lifting, and Mixed-Characteristic AKE Power Control

This file develops the higher-level valuation, residue-ring, and leading-term machinery required
for mixed-characteristic `(0, p)` Henselian valued fields (`[CharZero K]`, `[Fact p.Prime]`,
`[CharP (ResField v) p]`), where `0 < v (p : K) < 1` in MVLean's multiplicative valuation
convention.

## Main Sections & Results

1. **Mixed-Characteristic Valuation Basics:**
   - `val_prime_lt_one`, `val_prime_pos`, `val_natCast_eq_one_of_not_dvd`,
     `val_natCast_eq_pow_padicValNat`, and power monotonicity lemmas for `v ((p : K) ^ m)`.
2. **Higher-Level Ideals, Residue Rings, Principal Unit Neighborhoods & `RV_γ`:**
   - `openValIdeal v γ`, `ResRing v γ`, `isLocalRing_resRing`, `isUnit_resRingMk_iff`.
   - `higherPrincipalUnits v γ hγ`, `HigherRV v γ hγ`, `HigherRV0 v γ hγ`, `higherRVMk`,
     `higherRV0Map`, and `higherRV0Map_eq_iff`.
   - Functorial surjective transitions `higherRVTransition` with `id`, `comp`, and kernel
     characterization.
   - Fundamental short exact sequence
     `1 → (ResRing v γ)ˣ → HigherRV v γ hγ → ValGroup Γ₀ → 1` (`higherRV_short_exact`).
   - Level-`m` specialization: `powValUnit v p m`, `ResRingLevel v p m`, `RVLevel v p m`,
     `RV0Level v p m`, `rvLevelTransition`, and `(p : ResRingLevel v p m) ^ (m + 1) = 0`.
3. **Non-Monic Hensel Lifting & Full Newton–Hensel Theorem:**
   - `hensel_lift_simple_root_nonmonic` via the monic reciprocal polynomial trick
     `H(W) = (W + a₁) W^{d-1} + a₀ Q(W)` (working in every characteristic).
   - `newton_hensel_val_sub_eq`, `newton_hensel_lift`, and `newton_hensel_lift_with_val`.
4. **Mixed-Characteristic Sharp $n$-th Root Lifting, Torsion-Freeness & AKE Power-Quotient Isomorphism:**
   - `val_one_add_pow_coprime_sub_one` and `val_one_add_pow_prime_sub_one`.
   - `higherPrincipalUnits_p_torsionFree` (no Henselian hypothesis required; sharp even at `p = 2`).
   - `higherPrincipalUnits_coprime_unique_root`, `higherPrincipalUnits_prime_unique_root`, and
     `higherPrincipalUnits_prime_pow_unique_root`.
   - `sharpPowLevel p n` (`0` if `¬ p ∣ n`, `n.factorization p + 1` if `p ∣ n`),
     `exists_pow_eq_of_mem_sharpThreshold`, `sharpThreshold_le_powSubgroup`, and
     `vfModPowEquivRVLevelModPow : Kˣ ⧸ powSubgroup Kˣ n ≃* RVLevel v p m ⧸ powSubgroup (RVLevel v p m) n`
     for all `n ≥ 1` and `m ≥ sharpPowLevel p n` (including `m = 2 * n.factorization p`).
5. **Finitely Ramified Structure & Finite-Index Transfer:**
   - `IsFinitelyRamified v p`, `exists_uniformizer_val_of_isFinitelyRamified`.
   - `finite_resRingLevel_of_isFinitelyRamified_finite_resField`.
   - `finite_rvLevelModPow` and `finite_vfModPow_of_isFinitelyRamified_finite_resField`.
-/

namespace MVLean.Research.MixedCharEI.HigherRV

open MVLean.Algebra.ValuedFields
open Polynomial

universe u v

/-! ## Section 1: Mixed-Characteristic Valuation Basics -/

section MixedCharBasics

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)

/-- Every natural number lies in the valuation ring, hence has valuation `≤ 1`. -/
theorem val_natCast_le_one (n : ℕ) : v (n : K) ≤ 1 :=
  (n : ValRing v).2

/-- Finite sum ultrametric strict upper bound. -/
theorem val_finset_sum_lt {ι : Type*} (s : Finset ι) (f : ι → K) {c : Γ₀} (hc : 0 < c)
    (hf : ∀ i ∈ s, v (f i) < c) : v (∑ i ∈ s, f i) < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- In residual characteristic `p`, `v (p : K) < 1`. -/
theorem val_prime_lt_one (p : ℕ) [CharP (ResField v) p] :
    v (p : K) < 1 := by
  have hres : resMap v (p : ValRing v) = 0 := by
    rw [map_natCast]
    exact CharP.cast_eq_zero (ResField v) p
  simpa using (resMap_eq_zero_iff v (p : ValRing v)).mp hres

/-- In mixed characteristic `(0, p)` with `p` prime, `v (p : K) ≠ 0`. -/
theorem val_prime_ne_zero [CharZero K] (p : ℕ) [Fact p.Prime] :
    v (p : K) ≠ 0 := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact v.ne_zero_iff.mpr hp0

/-- In mixed characteristic `(0, p)` with `p` prime, `0 < v (p : K)`. -/
theorem val_prime_pos [CharZero K] (p : ℕ) [Fact p.Prime] :
    0 < v (p : K) :=
  zero_lt_iff.mpr (val_prime_ne_zero v p)

/-- In residual characteristic `p`, every natural number not divisible by `p` has valuation `1`. -/
theorem val_natCast_eq_one_of_not_dvd (p : ℕ) [CharP (ResField v) p]
    {n : ℕ} (hndvd : ¬ p ∣ n) :
    v (n : K) = 1 := by
  have hres : resMap v (n : ValRing v) ≠ 0 := by
    rw [map_natCast]
    intro h0
    exact hndvd ((CharP.cast_eq_zero_iff (ResField v) p n).mp h0)
  simpa using (resMap_ne_zero_iff v (n : ValRing v)).mp hres

/-- In residual characteristic `p` (with `p` prime), every nonzero natural number `n` satisfies
`v (n : K) = v (p : K) ^ (n.factorization p)`. -/
theorem val_natCast_eq_pow_padicValNat (p : ℕ) [Fact p.Prime] [CharP (ResField v) p]
    {n : ℕ} (hn : n ≠ 0) :
    v (n : K) = v (p : K) ^ (n.factorization p) := by
  have hp : p.Prime := Fact.out
  have hsplit : n = p ^ (n.factorization p) * (n / p ^ (n.factorization p)) :=
    (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hndvd : ¬ p ∣ n / p ^ (n.factorization p) := Nat.not_dvd_ordCompl hp hn
  conv_lhs => rw [hsplit]
  push_cast
  rw [v.map_mul, map_pow, val_natCast_eq_one_of_not_dvd v p hndvd, mul_one]

/-- `v ((p : K) ^ m) ≤ 1` for every `m : ℕ`. -/
theorem val_prime_pow_le_one (p : ℕ) [CharP (ResField v) p] (m : ℕ) :
    v ((p : K) ^ m) ≤ 1 := by
  rw [map_pow]
  exact pow_le_one' (val_prime_lt_one v p).le m

/-- `0 < v ((p : K) ^ m)` in mixed characteristic `(0, p)`. -/
theorem val_prime_pow_pos [CharZero K] (p : ℕ) [Fact p.Prime] (m : ℕ) :
    0 < v ((p : K) ^ m) := by
  rw [map_pow]
  exact pow_pos (val_prime_pos v p) m

/-- `v ((p : K) ^ m)` is antitone in `m`. -/
theorem val_prime_pow_antitone (p : ℕ) [CharP (ResField v) p] {m m' : ℕ} (h : m ≤ m') :
    v ((p : K) ^ m') ≤ v ((p : K) ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, v.map_mul]
  calc v ((p : K) ^ m) * v ((p : K) ^ k)
      ≤ v ((p : K) ^ m) * 1 := mul_le_mul_of_nonneg_left (val_prime_pow_le_one v p k) zero_le
    _ = v ((p : K) ^ m) := mul_one _

/-- `v ((p : K) ^ m)` is strictly antitone in `m` in mixed characteristic `(0, p)`. -/
theorem val_prime_pow_strictAnti [CharZero K] (p : ℕ) [Fact p.Prime] [CharP (ResField v) p]
    {m m' : ℕ} (h : m < m') :
    v ((p : K) ^ m') < v ((p : K) ^ m) := by
  have h1 : m + 1 ≤ m' := h
  calc v ((p : K) ^ m')
      ≤ v ((p : K) ^ (m + 1)) := val_prime_pow_antitone v p h1
    _ = v ((p : K) ^ m) * v (p : K) := by rw [pow_succ, v.map_mul]
    _ < v ((p : K) ^ m) * 1 :=
        mul_lt_mul_of_pos_left (val_prime_lt_one v p) (val_prime_pow_pos v p m)
    _ = v ((p : K) ^ m) := mul_one _

end MixedCharBasics

/-! ## Section 2: Higher-Level Ideals, Residue Rings, Principal Unit Neighborhoods & `RV_γ` -/

section HigherRVCore

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)

/-- Helper: every unit in `Γ₀` is strictly positive. -/
theorem valGroup_pos (γ : ValGroup Γ₀) : (0 : Γ₀) < (γ : Γ₀) :=
  zero_lt_iff.mpr γ.ne_zero

/-- The open valuative ideal `{ a : ValRing v | v (a : K) < γ }` associated to `γ : ValGroup Γ₀`. -/
def openValIdeal (γ : ValGroup Γ₀) : Ideal (ValRing v) where
  carrier := { a : ValRing v | v (a : K) < (γ : Γ₀) }
  zero_mem' := by
    change v (0 : K) < (γ : Γ₀)
    rw [v.map_zero]
    exact valGroup_pos γ
  add_mem' := fun {a b} ha hb => by
    change v ((a : K) + (b : K)) < (γ : Γ₀)
    exact (v.map_add _ _).trans_lt (max_lt ha hb)
  smul_mem' := fun c {a} ha => by
    change v ((c : K) * (a : K)) < (γ : Γ₀)
    rw [v.map_mul]
    calc v (c : K) * v (a : K)
        ≤ 1 * v (a : K) := mul_le_mul_of_nonneg_right c.2 zero_le
      _ = v (a : K) := one_mul _
      _ < (γ : Γ₀) := ha

@[simp]
theorem mem_openValIdeal_iff (γ : ValGroup Γ₀) (a : ValRing v) :
    a ∈ openValIdeal v γ ↔ v (a : K) < (γ : Γ₀) :=
  Iff.rfl

/-- At `γ = 1`, `openValIdeal v 1` equals the maximal ideal `MaxIdeal v`. -/
theorem openValIdeal_one : openValIdeal v 1 = MaxIdeal v := by
  ext a
  rw [mem_openValIdeal_iff, mem_maxIdeal_iff]
  rfl

/-- If `γ ≤ 1`, then `openValIdeal v γ ≤ MaxIdeal v`. -/
theorem openValIdeal_le_maxIdeal {γ : ValGroup Γ₀} (hγ : (γ : Γ₀) ≤ 1) :
    openValIdeal v γ ≤ MaxIdeal v := fun a ha =>
  (mem_maxIdeal_iff v a).mpr (lt_of_lt_of_le ha hγ)

/-- Monotonicity of `openValIdeal v γ` in `γ`. -/
theorem openValIdeal_mono {γ' γ : ValGroup Γ₀} (h : γ' ≤ γ) :
    openValIdeal v γ' ≤ openValIdeal v γ := fun _ ha =>
  lt_of_lt_of_le ha h

/-- The higher-level residue ring `ResRing v γ = 𝒪 / {a | v(a) < γ}`. -/
abbrev ResRing (γ : ValGroup Γ₀) := ValRing v ⧸ openValIdeal v γ

/-- The canonical projection `𝒪 →+* ResRing v γ`. -/
abbrev resRingMk (γ : ValGroup Γ₀) : ValRing v →+* ResRing v γ :=
  Ideal.Quotient.mk (openValIdeal v γ)

/-- For `γ ≤ 1`, `a ∈ 𝒪` becomes a unit in `ResRing v γ` iff `a` is already a unit in `𝒪`. -/
theorem isUnit_resRingMk_iff {γ : ValGroup Γ₀} (hγ : (γ : Γ₀) ≤ 1) (a : ValRing v) :
    IsUnit (resRingMk v γ a) ↔ IsUnit a := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (ResRing v γ)ˣ) : ResRing v γ)
    have hmul : resRingMk v γ (a * b) = 1 := by
      rw [map_mul, ← hu, hb, Units.mul_inv]
    have hsub : a * b - 1 ∈ openValIdeal v γ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hmul, sub_self]
    have hlt : v (((a : K) * (b : K)) - 1) < 1 :=
      lt_of_lt_of_le hsub hγ
    have hab1 : v ((a : K) * (b : K)) = 1 := by
      have h := val_eq_of_val_sub_lt v (x := (a : K) * (b : K)) (y := 1) (by simpa using hlt)
      simpa using h
    rw [isUnit_valRing_iff]
    refine le_antisymm a.2 ?_
    by_contra hlt_a
    push Not at hlt_a
    have hprod : v ((a : K) * (b : K)) < 1 := by
      rw [v.map_mul]
      calc v (a : K) * v (b : K)
          ≤ v (a : K) * 1 := mul_le_mul_of_nonneg_left b.2 zero_le
        _ = v (a : K) := mul_one _
        _ < 1 := hlt_a
    exact ne_of_lt hprod hab1
  · exact RingHom.isUnit_map (resRingMk v γ)

/-- For `γ ≤ 1`, `ResRing v γ` is a local ring. -/
theorem isLocalRing_resRing {γ : ValGroup Γ₀} (hγ : (γ : Γ₀) ≤ 1) :
    IsLocalRing (ResRing v γ) := by
  have hne_top : openValIdeal v γ ≠ ⊤ := by
    intro htop
    have h1 : (1 : ValRing v) ∈ openValIdeal v γ := htop.symm ▸ Submodule.mem_top
    have hlt : v (1 : K) < 1 := lt_of_lt_of_le h1 hγ
    rw [map_one] at hlt
    exact lt_irrefl 1 hlt
  have : Nontrivial (ResRing v γ) := Ideal.Quotient.nontrivial_iff.mpr hne_top
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun q => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with ha | h1a
  · exact Or.inl (RingHom.isUnit_map (resRingMk v γ) ha)
  · exact Or.inr (by simpa [map_sub, map_one] using RingHom.isUnit_map (resRingMk v γ) h1a)

/-- At `γ = 1`, `ResRing v 1 ≃+* ResField v`. -/
noncomputable def resRingOneEquivResField : ResRing v 1 ≃+* ResField v :=
  Ideal.quotEquivOfEq (openValIdeal_one v)

/-- The higher principal unit subgroup `U_γ = { x ∈ Kˣ | v (x - 1) < γ }` for `γ ≤ 1`. -/
def higherPrincipalUnits (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) : Subgroup Kˣ where
  carrier := { x : Kˣ | v ((x : K) - 1) < (γ : Γ₀) }
  one_mem' := by
    change v ((1 : K) - 1) < (γ : Γ₀)
    rw [sub_self, v.map_zero]
    exact valGroup_pos γ
  mul_mem' := fun {x y} hx hy => by
    change v ((x : K) * (y : K) - 1) < (γ : Γ₀)
    have hvx : v (x : K) = 1 := by
      have h1 : v ((x : K) - 1) < 1 := lt_of_lt_of_le hx hγ
      simpa using val_eq_of_val_sub_lt v (x := (x : K)) (y := 1) (by simpa using h1)
    have hsplit : (x : K) * (y : K) - 1 = (x : K) * ((y : K) - 1) + ((x : K) - 1) := by ring
    rw [hsplit]
    refine (v.map_add _ _).trans_lt (max_lt ?_ hx)
    rw [v.map_mul, hvx, one_mul]
    exact hy
  inv_mem' := fun {x} hx => by
    change v (((x⁻¹ : Kˣ) : K) - 1) < (γ : Γ₀)
    have hvx : v (x : K) = 1 := by
      have h1 : v ((x : K) - 1) < 1 := lt_of_lt_of_le hx hγ
      simpa using val_eq_of_val_sub_lt v (x := (x : K)) (y := 1) (by simpa using h1)
    have hsplit : ((x⁻¹ : Kˣ) : K) - 1 = -(((x⁻¹ : Kˣ) : K) * ((x : K) - 1)) := by
      have hx0 : (x : K) ≠ 0 := x.ne_zero
      simp only [Units.val_inv_eq_inv_val]
      field_simp [hx0]
      ring
    rw [hsplit, v.map_neg, v.map_mul, Units.val_inv_eq_inv_val, map_inv₀, hvx, inv_one, one_mul]
    exact hx

@[simp]
theorem mem_higherPrincipalUnits_iff (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) (x : Kˣ) :
    x ∈ higherPrincipalUnits v γ hγ ↔ v ((x : K) - 1) < (γ : Γ₀) :=
  Iff.rfl

theorem higherPrincipalUnits_normal (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) :
    (higherPrincipalUnits v γ hγ).Normal :=
  inferInstance

theorem higherPrincipalUnits_le_principalUnits (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) :
    higherPrincipalUnits v γ hγ ≤ principalUnits v := fun x hx =>
  (mem_principalUnits_iff v x).mpr (lt_of_lt_of_le hx hγ)

theorem higherPrincipalUnits_mono {γ' γ : ValGroup Γ₀} (hγ' : (γ' : Γ₀) ≤ 1) (hγ : (γ : Γ₀) ≤ 1)
    (hle : γ' ≤ γ) :
    higherPrincipalUnits v γ' hγ' ≤ higherPrincipalUnits v γ hγ := fun _ hx =>
  lt_of_lt_of_le hx hle

theorem higherPrincipalUnits_one_eq :
    higherPrincipalUnits v 1 le_rfl = principalUnits v := by
  ext x
  simp [mem_higherPrincipalUnits_iff, mem_principalUnits_iff]

set_option linter.dupNamespace false in
/-- The higher-level leading-term abelian group `RV_γ = Kˣ / U_γ`. -/
abbrev HigherRV (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) :=
  Kˣ ⧸ higherPrincipalUnits v γ hγ

/-- The higher-level leading-term monoid with zero `RV_{γ,0} = WithZero (RV_γ)`. -/
abbrev HigherRV0 (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) :=
  WithZero (HigherRV v γ hγ)

/-- The canonical projection `rv_γ : Kˣ →* HigherRV v γ hγ`. -/
def higherRVMk (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) : Kˣ →* HigherRV v γ hγ :=
  QuotientGroup.mk' (higherPrincipalUnits v γ hγ)

theorem higherRVMk_surjective (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) :
    Function.Surjective (higherRVMk v γ hγ) :=
  QuotientGroup.mk'_surjective (higherPrincipalUnits v γ hγ)

/-- Characterization of equality in `HigherRV v γ hγ`:
`rv_γ(x) = rv_γ(y) ↔ v (x - y) < γ * v y`. -/
theorem higherRVMk_eq_iff (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) (x y : Kˣ) :
    higherRVMk v γ hγ x = higherRVMk v γ hγ y ↔ v ((x : K) - (y : K)) < (γ : Γ₀) * v (y : K) := by
  change (QuotientGroup.mk x : HigherRV v γ hγ) = QuotientGroup.mk y ↔ _
  rw [QuotientGroup.eq, mem_higherPrincipalUnits_iff]
  have hy0 : (y : K) ≠ 0 := y.ne_zero
  have hvy : 0 < v (y : K) := zero_lt_iff.mpr (v.ne_zero_iff.mpr hy0)
  have hcalc : (((x * y⁻¹ : Kˣ) : K) - 1) = ((x : K) - (y : K)) / (y : K) := by
    push_cast
    field_simp [hy0]
  constructor
  · intro h
    have hinv : (x⁻¹ * y)⁻¹ ∈ higherPrincipalUnits v γ hγ :=
      (higherPrincipalUnits v γ hγ).inv_mem ((mem_higherPrincipalUnits_iff v γ hγ _).mpr h)
    have hxy : x * y⁻¹ ∈ higherPrincipalUnits v γ hγ := by
      simpa [mul_inv_rev, mul_comm] using hinv
    have hlt := (mem_higherPrincipalUnits_iff v γ hγ _).mp hxy
    rw [hcalc, map_div₀, div_lt_iff₀ hvy] at hlt
    exact hlt
  · intro hlt
    have hlt' : v (((x * y⁻¹ : Kˣ) : K) - 1) < (γ : Γ₀) := by
      rw [hcalc, map_div₀, div_lt_iff₀ hvy]
      exact hlt
    have hxy : x * y⁻¹ ∈ higherPrincipalUnits v γ hγ :=
      (mem_higherPrincipalUnits_iff v γ hγ _).mpr hlt'
    have hinv : (x * y⁻¹)⁻¹ ∈ higherPrincipalUnits v γ hγ :=
      (higherPrincipalUnits v γ hγ).inv_mem hxy
    have hyx : x⁻¹ * y ∈ higherPrincipalUnits v γ hγ := by
      simpa [mul_inv_rev, mul_comm] using hinv
    exact (mem_higherPrincipalUnits_iff v γ hγ _).mp hyx

theorem higherRVMk_eq_iff_lt_left (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) (x y : Kˣ) :
    higherRVMk v γ hγ x = higherRVMk v γ hγ y ↔ v ((x : K) - (y : K)) < (γ : Γ₀) * v (x : K) := by
  rw [eq_comm, higherRVMk_eq_iff, ← neg_sub, v.map_neg]

/-- The canonical projection `rv_{γ,0} : K →*₀ HigherRV0 v γ hγ`. -/
noncomputable def higherRV0Map (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) :
    K →*₀ HigherRV0 v γ hγ where
  toFun x := open Classical in if h : x = 0 then 0 else (higherRVMk v γ hγ (Units.mk0 x h) : HigherRV0 v γ hγ)
  map_zero' := by simp
  map_one' := by
    classical
    simp only [one_ne_zero, ↓reduceDIte]
    have h1 : Units.mk0 (1 : K) one_ne_zero = 1 := by ext; rfl
    rw [h1, map_one]
    rfl
  map_mul' x y := by
    classical
    by_cases hx : x = 0
    · simp only [hx, zero_mul, ↓reduceDIte]
      by_cases hy : y = 0 <;> simp [hy] <;> rfl
    · by_cases hy : y = 0
      · simp only [hx, hy, mul_zero, ↓reduceDIte]
        rfl
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [hx, hy, hxy, ↓reduceDIte]
        have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := by
          ext; rfl
        rw [hu, map_mul]
        rfl

theorem higherRV0Map_of_ne_zero (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) {x : K} (hx : x ≠ 0) :
    higherRV0Map v γ hγ x = (higherRVMk v γ hγ (Units.mk0 x hx) : HigherRV0 v γ hγ) := by
  classical
  simp [higherRV0Map, hx]

theorem higherRV0Map_eq_zero_iff (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) (x : K) :
    higherRV0Map v γ hγ x = 0 ↔ x = 0 := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  · simp [higherRV0Map_of_ne_zero v γ hγ hx, hx]

theorem higherRV0Map_surjective (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) :
    Function.Surjective (higherRV0Map v γ hγ) := by
  intro r
  cases r with
  | none => exact ⟨0, map_zero _⟩
  | some q =>
    obtain ⟨u, rfl⟩ := higherRVMk_surjective v γ hγ q
    refine ⟨(u : K), ?_⟩
    rw [higherRV0Map_of_ne_zero v γ hγ u.ne_zero]
    have hu : Units.mk0 (u : K) u.ne_zero = u := by ext; rfl
    rw [hu]
    rfl

/-- Exact kernel characterization of `higherRV0Map v γ hγ`:
`higherRV0Map v γ hγ x = higherRV0Map v γ hγ y ↔ (x = 0 ∧ y = 0) ∨ v (x - y) < γ * v x`. -/
theorem higherRV0Map_eq_iff (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) (x y : K) :
    higherRV0Map v γ hγ x = higherRV0Map v γ hγ y ↔
      (x = 0 ∧ y = 0) ∨ v (x - y) < (γ : Γ₀) * v x := by
  by_cases hx : x = 0
  · subst hx
    constructor
    · intro h
      rw [map_zero, eq_comm, higherRV0Map_eq_zero_iff] at h
      exact Or.inl ⟨rfl, h⟩
    · rintro (⟨_, rfl⟩ | hlt)
      · rfl
      · simp only [map_zero, mul_zero] at hlt
        exact absurd hlt (not_lt_of_ge zero_le)
  · by_cases hy : y = 0
    · subst hy
      constructor
      · intro h
        rw [map_zero, higherRV0Map_eq_zero_iff] at h
        exact absurd h hx
      · rintro (⟨h, _⟩ | hlt)
        · exact absurd h hx
        · rw [sub_zero] at hlt
          have hle : (γ : Γ₀) * v x ≤ v x := by
            calc (γ : Γ₀) * v x ≤ 1 * v x := mul_le_mul_of_nonneg_right hγ zero_le
              _ = v x := one_mul _
          exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)
    · rw [higherRV0Map_of_ne_zero v γ hγ hx, higherRV0Map_of_ne_zero v γ hγ hy]
      have hcoe : ((higherRVMk v γ hγ (Units.mk0 x hx) : HigherRV v γ hγ) : HigherRV0 v γ hγ) =
          ((higherRVMk v γ hγ (Units.mk0 y hy) : HigherRV v γ hγ) : HigherRV0 v γ hγ) ↔
          higherRVMk v γ hγ (Units.mk0 x hx) = higherRVMk v γ hγ (Units.mk0 y hy) :=
        WithZero.coe_inj
      rw [hcoe, higherRVMk_eq_iff_lt_left]
      simp [hx]

/-- Functorial transition homomorphism `HigherRV v γ' hγ' →* HigherRV v γ hγ` for `γ' ≤ γ`. -/
def higherRVTransition {γ' γ : ValGroup Γ₀} (hγ' : (γ' : Γ₀) ≤ 1) (hγ : (γ : Γ₀) ≤ 1)
    (hle : γ' ≤ γ) :
    HigherRV v γ' hγ' →* HigherRV v γ hγ :=
  QuotientGroup.lift (higherPrincipalUnits v γ' hγ') (higherRVMk v γ hγ) fun x hx =>
    (QuotientGroup.eq_one_iff x).mpr (higherPrincipalUnits_mono v hγ' hγ hle hx)

@[simp]
theorem higherRVTransition_mk {γ' γ : ValGroup Γ₀} (hγ' : (γ' : Γ₀) ≤ 1) (hγ : (γ : Γ₀) ≤ 1)
    (hle : γ' ≤ γ) (x : Kˣ) :
    higherRVTransition v hγ' hγ hle (higherRVMk v γ' hγ' x) = higherRVMk v γ hγ x :=
  rfl

theorem higherRVTransition_id (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) :
    higherRVTransition v hγ hγ le_rfl = MonoidHom.id (HigherRV v γ hγ) := by
  ext x
  rfl

theorem higherRVTransition_comp {γ'' γ' γ : ValGroup Γ₀}
    (hγ'' : (γ'' : Γ₀) ≤ 1) (hγ' : (γ' : Γ₀) ≤ 1) (hγ : (γ : Γ₀) ≤ 1)
    (h₁ : γ'' ≤ γ') (h₂ : γ' ≤ γ) :
    (higherRVTransition v hγ' hγ h₂).comp (higherRVTransition v hγ'' hγ' h₁) =
      higherRVTransition v hγ'' hγ (h₁.trans h₂) := by
  ext x
  rfl

theorem higherRVTransition_surjective {γ' γ : ValGroup Γ₀}
    (hγ' : (γ' : Γ₀) ≤ 1) (hγ : (γ : Γ₀) ≤ 1) (hle : γ' ≤ γ) :
    Function.Surjective (higherRVTransition v hγ' hγ hle) := by
  intro q
  obtain ⟨x, rfl⟩ := higherRVMk_surjective v γ hγ q
  exact ⟨higherRVMk v γ' hγ' x, rfl⟩

theorem mem_ker_higherRVTransition_iff {γ' γ : ValGroup Γ₀}
    (hγ' : (γ' : Γ₀) ≤ 1) (hγ : (γ : Γ₀) ≤ 1) (hle : γ' ≤ γ) (x : Kˣ) :
    higherRVMk v γ' hγ' x ∈ (higherRVTransition v hγ' hγ hle).ker ↔
      x ∈ higherPrincipalUnits v γ hγ := by
  rw [MonoidHom.mem_ker, higherRVTransition_mk]
  exact QuotientGroup.eq_one_iff x

theorem ker_higherRVTransition {γ' γ : ValGroup Γ₀}
    (hγ' : (γ' : Γ₀) ≤ 1) (hγ : (γ : Γ₀) ≤ 1) (hle : γ' ≤ γ) :
    (higherRVTransition v hγ' hγ hle).ker =
      (higherPrincipalUnits v γ hγ).map (higherRVMk v γ' hγ') := by
  ext q
  obtain ⟨x, rfl⟩ := higherRVMk_surjective v γ' hγ' q
  rw [mem_ker_higherRVTransition_iff]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have hrel : y⁻¹ * x ∈ higherPrincipalUnits v γ' hγ' := QuotientGroup.eq.mp hyx
    have hrel' : y⁻¹ * x ∈ higherPrincipalUnits v γ hγ :=
      higherPrincipalUnits_mono v hγ' hγ hle hrel
    have hx : x = y * (y⁻¹ * x) := by group
    rw [hx]
    exact (higherPrincipalUnits v γ hγ).mul_mem hy hrel'

section HigherRVShortExact

variable (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1)

/-- The valuation homomorphism `v_{rv,γ} : HigherRV v γ hγ →* ValGroup Γ₀`. -/
def valOfHigherRV : HigherRV v γ hγ →* ValGroup Γ₀ :=
  QuotientGroup.lift (higherPrincipalUnits v γ hγ) (valUnitsHom v) fun x hx => by
    ext
    exact val_eq_one_of_mem_principalUnits v (higherPrincipalUnits_le_principalUnits v γ hγ hx)

@[simp]
theorem valOfHigherRV_mk (x : Kˣ) :
    valOfHigherRV v γ hγ (higherRVMk v γ hγ x) = valUnitsHom v x :=
  rfl

@[simp]
theorem coe_valOfHigherRV_mk (x : Kˣ) :
    (valOfHigherRV v γ hγ (higherRVMk v γ hγ x) : Γ₀) = v (x : K) :=
  rfl

theorem valOfHigherRV_surjective_of_units (hv : ∀ δ : ValGroup Γ₀, ∃ x : K, v x = δ) :
    Function.Surjective (valOfHigherRV v γ hγ) := by
  intro δ
  obtain ⟨x, hx⟩ := hv δ
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, v.map_zero] at hx
    exact δ.ne_zero hx.symm
  refine ⟨higherRVMk v γ hγ (Units.mk0 x hx0), ?_⟩
  ext
  simpa using hx

theorem valOfHigherRV_surjective (hv : Function.Surjective v) :
    Function.Surjective (valOfHigherRV v γ hγ) :=
  valOfHigherRV_surjective_of_units v γ hγ fun δ => hv (δ : Γ₀)

/-- The unit projection `𝒪ˣ →* (ResRing v γ)ˣ` is surjective for `γ ≤ 1`. -/
theorem unitsMap_resRingMk_surjective (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) :
    Function.Surjective (Units.map (resRingMk v γ).toMonoidHom) := by
  intro c
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (c : ResRing v γ)
  have hua : IsUnit a := (isUnit_resRingMk_iff v hγ a).mp (ha.symm ▸ c.isUnit)
  refine ⟨hua.unit, ?_⟩
  apply Units.ext
  simpa [IsUnit.unit_spec] using ha

/-- Exact kernel of `𝒪ˣ →* (ResRing v γ)ˣ`. -/
theorem mem_ker_unitsMap_resRingMk_iff (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) (u : (ValRing v)ˣ) :
    u ∈ (Units.map (resRingMk v γ).toMonoidHom).ker ↔
      Units.map (ValRing v).subtype.toMonoidHom u ∈ higherPrincipalUnits v γ hγ := by
  rw [MonoidHom.mem_ker, Units.ext_iff]
  change resRingMk v γ (u : ValRing v) = 1 ↔ v (((u : ValRing v) : K) - 1) < (γ : Γ₀)
  rw [← sub_eq_zero, ← (resRingMk v γ).map_one, ← (resRingMk v γ).map_sub,
    Ideal.Quotient.eq_zero_iff_mem, mem_openValIdeal_iff]
  rfl

/-- Canonical embedding `(ResRing v γ)ˣ ↪ HigherRV v γ hγ`. -/
noncomputable def higherRVOfResRingUnits (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) :
    (ResRing v γ)ˣ →* HigherRV v γ hγ :=
  let πu : (ValRing v)ˣ →* (ResRing v γ)ˣ := Units.map (resRingMk v γ).toMonoidHom
  let ι₀ : (ValRing v)ˣ →* HigherRV v γ hγ :=
    (higherRVMk v γ hγ).comp (Units.map (ValRing v).subtype.toMonoidHom)
  let hlift : (ValRing v)ˣ ⧸ πu.ker →* HigherRV v γ hγ :=
    QuotientGroup.lift πu.ker ι₀ fun u hu => by
      change higherRVMk v γ hγ (Units.map (ValRing v).subtype.toMonoidHom u) = 1
      exact (QuotientGroup.eq_one_iff _).mpr ((mem_ker_unitsMap_resRingMk_iff v γ hγ u).mp hu)
  hlift.comp (QuotientGroup.quotientKerEquivOfSurjective πu
    (unitsMap_resRingMk_surjective v γ hγ)).symm.toMonoidHom

/-- Explicit formula for `higherRVOfResRingUnits` on the image of `u : (ValRing v)ˣ`. -/
theorem higherRVOfResRingUnits_map_mk (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) (u : (ValRing v)ˣ) :
    higherRVOfResRingUnits v γ hγ (Units.map (resRingMk v γ).toMonoidHom u) =
      higherRVMk v γ hγ (Units.map (ValRing v).subtype.toMonoidHom u) := by
  let πu : (ValRing v)ˣ →* (ResRing v γ)ˣ := Units.map (resRingMk v γ).toMonoidHom
  unfold higherRVOfResRingUnits
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
  have h1 : πu u = QuotientGroup.quotientKerEquivOfSurjective πu
      (unitsMap_resRingMk_surjective v γ hγ) (QuotientGroup.mk u) := rfl
  rw [show Units.map (resRingMk v γ).toMonoidHom u = πu u from rfl, h1, MulEquiv.symm_apply_apply]
  rfl

/-- Injectivity of `higherRVOfResRingUnits : (ResRing v γ)ˣ →* HigherRV v γ hγ`. -/
theorem higherRVOfResRingUnits_injective (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) :
    Function.Injective (higherRVOfResRingUnits v γ hγ) := by
  rw [injective_iff_map_eq_one]
  intro c hc
  obtain ⟨u, rfl⟩ := unitsMap_resRingMk_surjective v γ hγ c
  rw [higherRVOfResRingUnits_map_mk] at hc
  have hmem : Units.map (ValRing v).subtype.toMonoidHom u ∈ higherPrincipalUnits v γ hγ :=
    (QuotientGroup.eq_one_iff _).mp hc
  exact (mem_ker_unitsMap_resRingMk_iff v γ hγ u).mpr hmem

@[simp]
theorem valOfHigherRV_higherRVOfResRingUnits (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1)
    (c : (ResRing v γ)ˣ) :
    valOfHigherRV v γ hγ (higherRVOfResRingUnits v γ hγ c) = 1 := by
  obtain ⟨u, rfl⟩ := unitsMap_resRingMk_surjective v γ hγ c
  rw [higherRVOfResRingUnits_map_mk]
  ext
  change v ((u : ValRing v) : K) = 1
  exact (isUnit_valRing_iff v (u : ValRing v)).mp u.isUnit

theorem valOfHigherRV_comp_higherRVOfResRingUnits (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) :
    (valOfHigherRV v γ hγ).comp (higherRVOfResRingUnits v γ hγ) = 1 :=
  MonoidHom.ext fun c => valOfHigherRV_higherRVOfResRingUnits v γ hγ c

/-- Exactness at `HigherRV v γ hγ`: `range (higherRVOfResRingUnits) = ker (valOfHigherRV)`. -/
theorem range_higherRVOfResRingUnits_eq_ker_valOfHigherRV (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) :
    (higherRVOfResRingUnits v γ hγ).range = (valOfHigherRV v γ hγ).ker := by
  ext q
  simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨c, rfl⟩
    exact valOfHigherRV_higherRVOfResRingUnits v γ hγ c
  · intro hq
    obtain ⟨x, rfl⟩ := higherRVMk_surjective v γ hγ q
    have hvx : v (x : K) = 1 := by
      have h := congrArg (fun u : ValGroup Γ₀ => (u : Γ₀)) hq
      simpa using h
    have hxmem : x ∈ (ValRing v).unitGroup := (mem_unitGroup_iff v x).mpr hvx
    let u : (ValRing v)ˣ := (ValRing v).unitGroupMulEquiv ⟨x, hxmem⟩
    refine ⟨Units.map (resRingMk v γ).toMonoidHom u, ?_⟩
    rw [higherRVOfResRingUnits_map_mk]
    congr 1

/-- **Fundamental Short Exact Sequence of `HigherRV v γ hγ`:**
`1 → (ResRing v γ)ˣ → HigherRV v γ hγ → ValGroup Γ₀ → 1` (assuming `v` is surjective). -/
theorem higherRV_short_exact (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) (hv : Function.Surjective v) :
    Function.Injective (higherRVOfResRingUnits v γ hγ) ∧
      Function.Surjective (valOfHigherRV v γ hγ) ∧
      (higherRVOfResRingUnits v γ hγ).range = (valOfHigherRV v γ hγ).ker :=
  ⟨higherRVOfResRingUnits_injective v γ hγ,
   valOfHigherRV_surjective v γ hγ hv,
   range_higherRVOfResRingUnits_eq_ker_valOfHigherRV v γ hγ⟩

/-- At `γ = 1`, `HigherRV v 1 le_rfl` is canonically isomorphic to `RV v`. -/
def higherRVOneEquivRV : HigherRV v 1 le_rfl ≃* RV v :=
  QuotientGroup.quotientMulEquivOfEq (higherPrincipalUnits_one_eq v)

end HigherRVShortExact

end HigherRVCore

/-! ### Level-`m` Specialization for Mixed Characteristic `(0, p)` -/

section LevelSpecialization

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀) [CharZero K] (p : ℕ) [Fact p.Prime]

/-- The unit `v ((p : K) ^ m) : ValGroup Γ₀` in mixed characteristic `(0, p)`. -/
noncomputable def powValUnit (m : ℕ) : ValGroup Γ₀ :=
  Units.mk0 (v ((p : K) ^ m)) (ne_of_gt (val_prime_pow_pos v p m))

@[simp]
theorem coe_powValUnit (m : ℕ) : (powValUnit v p m : Γ₀) = v ((p : K) ^ m) :=
  rfl

@[simp]
theorem powValUnit_zero : powValUnit v p 0 = 1 := by
  ext
  simp

theorem powValUnit_one_coe : (powValUnit v p 1 : Γ₀) = v (p : K) := by
  simp

theorem powValUnit_add (m n : ℕ) :
    powValUnit v p (m + n) = powValUnit v p m * powValUnit v p n := by
  ext
  simp [pow_add, v.map_mul]

theorem powValUnit_pow (m k : ℕ) :
    (powValUnit v p m) ^ k = powValUnit v p (m * k) := by
  ext
  simp [pow_mul, map_pow]

/-- Exact equality `openValIdeal v (powValUnit v p m) = (p^m) * MaxIdeal v`. -/
theorem mem_openValIdeal_powValUnit_iff (m : ℕ) (a : ValRing v) :
    a ∈ openValIdeal v (powValUnit v p m) ↔
      ∃ b ∈ MaxIdeal v, a = (p : ValRing v) ^ m * b := by
  have hpm_pos : 0 < v ((p : K) ^ m) := val_prime_pow_pos v p m
  have hpm_ne : ((p : K) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  constructor
  · intro ha
    have hlt : v ((a : K) / (p : K) ^ m) < 1 := by
      rw [map_div₀, div_lt_one₀ hpm_pos]
      exact ha
    let b : ValRing v := ⟨(a : K) / (p : K) ^ m, hlt.le⟩
    refine ⟨b, (mem_maxIdeal_iff v b).mpr hlt, ?_⟩
    apply Subtype.ext
    change (a : K) = (p : K) ^ m * ((a : K) / (p : K) ^ m)
    rw [mul_div_cancel₀ _ hpm_ne]
  · rintro ⟨b, hb, rfl⟩
    rw [mem_openValIdeal_iff, coe_powValUnit]
    change v ((p : K) ^ m * (b : K)) < v ((p : K) ^ m)
    rw [v.map_mul]
    have hblt : v (b : K) < 1 := (mem_maxIdeal_iff v b).mp hb
    simpa [mul_one] using mul_lt_mul_of_pos_left hblt hpm_pos

/-- Ideal equality `openValIdeal v (powValUnit v p m) = Ideal.span {(p : ValRing v)^m} * MaxIdeal v`. -/
theorem openValIdeal_powValUnit (m : ℕ) :
    openValIdeal v (powValUnit v p m) = Ideal.span {(p : ValRing v) ^ m} * MaxIdeal v := by
  apply le_antisymm
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := (mem_openValIdeal_powValUnit_iff v p m a).mp ha
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hb
  · rw [Ideal.mul_le]
    intro r hr b hb
    rw [Ideal.mem_span_singleton] at hr
    rcases hr with ⟨c, rfl⟩
    rw [mem_openValIdeal_powValUnit_iff]
    refine ⟨c * b, (MaxIdeal v).mul_mem_left c hb, ?_⟩
    ring

variable [CharP (ResField v) p]

theorem powValUnit_le_one (m : ℕ) : (powValUnit v p m : Γ₀) ≤ 1 :=
  val_prime_pow_le_one v p m

theorem powValUnit_antitone {m m' : ℕ} (h : m ≤ m') :
    powValUnit v p m' ≤ powValUnit v p m :=
  val_prime_pow_antitone v p h

/-- Level-`m` residue ring `ResRingLevel v p m = 𝒪 / p^m 𝔪`. -/
abbrev ResRingLevel (m : ℕ) := ResRing v (powValUnit v p m)

instance instIsLocalRingResRingLevel (m : ℕ) : IsLocalRing (ResRingLevel v p m) :=
  isLocalRing_resRing v (powValUnit_le_one v p m)

/-- In `ResRingLevel v p m = 𝒪 / p^m 𝔪`, `p ^ (m + 1) = 0`. -/
theorem prime_pow_succ_eq_zero_resRingLevel (m : ℕ) :
    ((p : ResRingLevel v p m) ^ (m + 1)) = 0 := by
  have hcast : ((p : ResRingLevel v p m) ^ (m + 1)) =
      resRingMk v (powValUnit v p m) ((p : ValRing v) ^ (m + 1)) := by
    rw [map_pow, map_natCast]
  rw [hcast, Ideal.Quotient.eq_zero_iff_mem, mem_openValIdeal_iff, coe_powValUnit]
  change v ((p : K) ^ (m + 1)) < v ((p : K) ^ m)
  exact val_prime_pow_strictAnti v p (Nat.lt_succ_self m)

/-- Level-`m` principal unit neighborhood `U_{v(p)^m} = { x ∈ Kˣ | v (x - 1) < v (p^m) }`. -/
noncomputable abbrev higherPrincipalUnitsLevel (m : ℕ) : Subgroup Kˣ :=
  higherPrincipalUnits v (powValUnit v p m) (powValUnit_le_one v p m)

theorem higherPrincipalUnitsLevel_antitone {m m' : ℕ} (h : m ≤ m') :
    higherPrincipalUnitsLevel v p m' ≤ higherPrincipalUnitsLevel v p m :=
  higherPrincipalUnits_mono v (powValUnit_le_one v p m') (powValUnit_le_one v p m)
    (powValUnit_antitone v p h)

/-- Level-`m` leading-term group `RVLevel v p m = Kˣ / U_{v(p)^m}`. -/
abbrev RVLevel (m : ℕ) := HigherRV v (powValUnit v p m) (powValUnit_le_one v p m)

/-- Level-`m` leading-term monoid with zero `RV0Level v p m = WithZero (RVLevel v p m)`. -/
abbrev RV0Level (m : ℕ) := HigherRV0 v (powValUnit v p m) (powValUnit_le_one v p m)

/-- Canonical projection `Kˣ →* RVLevel v p m`. -/
noncomputable def rvLevelMk (m : ℕ) : Kˣ →* RVLevel v p m :=
  higherRVMk v (powValUnit v p m) (powValUnit_le_one v p m)

/-- Canonical projection `K →*₀ RV0Level v p m`. -/
noncomputable def rv0LevelMap (m : ℕ) : K →*₀ RV0Level v p m :=
  higherRV0Map v (powValUnit v p m) (powValUnit_le_one v p m)

/-- Surjective transition homomorphism `RVLevel v p m' →* RVLevel v p m` for `m ≤ m'`. -/
noncomputable def rvLevelTransition {m m' : ℕ} (hle : m ≤ m') :
    RVLevel v p m' →* RVLevel v p m :=
  higherRVTransition v (powValUnit_le_one v p m') (powValUnit_le_one v p m)
    (powValUnit_antitone v p hle)

theorem rvLevelTransition_surjective {m m' : ℕ} (hle : m ≤ m') :
    Function.Surjective (rvLevelTransition v p hle) :=
  higherRVTransition_surjective v _ _ (powValUnit_antitone v p hle)

theorem rvLevel_short_exact (m : ℕ) (hv : Function.Surjective v) :
    Function.Injective (higherRVOfResRingUnits v (powValUnit v p m) (powValUnit_le_one v p m)) ∧
      Function.Surjective (valOfHigherRV v (powValUnit v p m) (powValUnit_le_one v p m)) ∧
      (higherRVOfResRingUnits v (powValUnit v p m) (powValUnit_le_one v p m)).range =
        (valOfHigherRV v (powValUnit v p m) (powValUnit_le_one v p m)).ker :=
  higherRV_short_exact v (powValUnit v p m) (powValUnit_le_one v p m) hv

end LevelSpecialization

/-! ## Section 3: Non-Monic Hensel Lifting & Full Newton–Hensel Lifting Theorem -/

section NewtonHensel

/-- Helper: in any local ring, adding an element of the maximal ideal to a unit yields a unit. -/
private theorem isUnit_add_of_isUnit_of_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {u m : R} (hu : IsUnit u) (hm : m ∈ IsLocalRing.maximalIdeal R) : IsUnit (u + m) := by
  by_contra hnot
  have hum : u + m ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr hnot
  have hu_mem : u ∈ IsLocalRing.maximalIdeal R := by
    have hEq : u = (u + m) - m := by ring
    rw [hEq]
    exact (IsLocalRing.maximalIdeal R).sub_mem hum hm
  exact ((IsLocalRing.mem_maximalIdeal _).mp hu_mem) hu

/-- **Non-Monic Simple Root Lifting at `0`** over ANY `HenselianLocalRing R` via the monic
reciprocal polynomial `H(W) = (W + a₁) W^{d-1} + a₀ Q(W)`. Works in every characteristic! -/
private theorem hensel_lift_simple_root_nonmonic_zero {R : Type*} [CommRing R]
    [HenselianLocalRing R] (g : Polynomial R)
    (ha₀ : g.coeff 0 ∈ IsLocalRing.maximalIdeal R) (ha₁ : IsUnit (g.coeff 1)) :
    ∃ y : R, g.IsRoot y ∧ y ∈ IsLocalRing.maximalIdeal R := by
  set a₀ : R := g.coeff 0
  set a₁ : R := g.coeff 1
  set d : ℕ := g.natDegree
  have ha₁_ne : a₁ ≠ 0 := ha₁.ne_zero
  have hd_pos : 1 ≤ d := by
    by_contra hlt
    have hd0 : d = 0 := by omega
    have h0 : g.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact ha₁_ne h0
  -- Construct H(W) = (W + a₁) * W^(d - 1) + a₀ * Q(W)
  let Q : Polynomial R :=
    ∑ i ∈ Finset.Icc 2 d, C (g.coeff i * a₀ ^ (i - 2)) * X ^ (d - i)
  let P : Polynomial R := (X + C a₁) * X ^ (d - 1)
  let H : Polynomial R := P + C a₀ * Q
  have hP_monic : P.Monic := (Polynomial.monic_X_add_C a₁).mul (Polynomial.monic_X_pow (d - 1))
  have hP_natDeg : P.natDegree = d := by
    have h1 : P.natDegree = (X + C a₁).natDegree + (X ^ (d - 1) : Polynomial R).natDegree :=
      (Polynomial.monic_X_add_C a₁).natDegree_mul' (Polynomial.monic_X_pow (R := R) (d - 1)).ne_zero
    rw [Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_pow] at h1
    omega
  have hP_deg : P.degree = (d : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_natDeg]
  have hC_mul_le : ∀ (r : R) (q : Polynomial R), (C r * q).degree ≤ q.degree := fun r q => by
    by_cases hr : r = 0
    · simp [hr]
    · exact (Polynomial.degree_mul_le (C r) q).trans (by rw [Polynomial.degree_C hr, zero_add])
  have hQ_deg : (C a₀ * Q).degree < (d : WithBot ℕ) := by
    refine lt_of_le_of_lt (hC_mul_le a₀ Q) ?_
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    have hbot : (⊥ : WithBot ℕ) < (d : WithBot ℕ) := WithBot.bot_lt_coe d
    refine (Finset.sup_lt_iff hbot).mpr fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    refine lt_of_le_of_lt (hC_mul_le _ _) ?_
    rw [Polynomial.degree_X_pow]
    exact_mod_cast (show d - i < d by omega)
  have hH_monic : H.Monic := hP_monic.add_of_left (hP_deg ▸ hQ_deg)
  -- Evaluate H at -a₁
  have hH_eval : H.eval (-a₁) ∈ IsLocalRing.maximalIdeal R := by
    have hev : H.eval (-a₁) = a₀ * Q.eval (-a₁) := by
      simp [H, P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hev]
    exact (IsLocalRing.maximalIdeal R).mul_mem_right _ ha₀
  -- Evaluate H' at -a₁
  have hH_deriv : IsUnit (H.derivative.eval (-a₁)) := by
    have hd_eval : H.derivative.eval (-a₁) = (-a₁) ^ (d - 1) + a₀ * Q.derivative.eval (-a₁) := by
      have hderiv : H.derivative =
          1 * X ^ (d - 1) + (X + C a₁) * (X ^ (d - 1)).derivative + C a₀ * Q.derivative := by
        simp [H, P, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
          Polynomial.derivative_X]
      rw [hderiv]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hd_eval]
    exact isUnit_add_of_isUnit_of_mem_maximalIdeal (ha₁.neg.pow (d - 1))
      ((IsLocalRing.maximalIdeal R).mul_mem_right _ ha₀)
  -- Lift via Mathlib's monic Hensel lemma
  obtain ⟨w, hw_root, hw_sub⟩ := HenselianLocalRing.is_henselian H hH_monic (-a₁) hH_eval hH_deriv
  have hw_unit : IsUnit w := by
    have hsplit : w = (-a₁) + (w - (-a₁)) := by ring
    rw [hsplit]
    exact isUnit_add_of_isUnit_of_mem_maximalIdeal ha₁.neg hw_sub
  let u : Rˣ := hw_unit.unit
  have hu_val : (u : R) = w := hw_unit.unit_spec
  let uinv : R := ((u⁻¹ : Rˣ) : R)
  have hu_mul_inv : (u : R) * uinv = 1 := Units.mul_inv u
  have hinv_mul_u : uinv * (u : R) = 1 := Units.inv_mul u
  let y : R := a₀ * uinv
  refine ⟨y, ?_, (IsLocalRing.maximalIdeal R).mul_mem_right _ ha₀⟩
  -- Prove u^d * g.eval y = a₀ * H.eval w = 0, then cancel unit u^d
  have hrecip : (u : R) ^ d * g.eval y = a₀ * H.eval w := by
    rw [← hu_val]
    have hH_val : a₀ * H.eval (u : R) =
        a₀ * (u : R) ^ d + a₁ * a₀ * (u : R) ^ (d - 1) +
        ∑ i ∈ Finset.Icc 2 d, g.coeff i * a₀ ^ i * (u : R) ^ (d - i) := by
      have hP_eval : P.eval (u : R) = (u : R) ^ d + a₁ * (u : R) ^ (d - 1) := by
        have hpow : (u : R) * (u : R) ^ (d - 1) = (u : R) ^ d := by
          rw [← pow_succ', Nat.sub_add_cancel hd_pos]
        calc P.eval (u : R) = ((u : R) + a₁) * (u : R) ^ (d - 1) := by simp [P]
          _ = (u : R) * (u : R) ^ (d - 1) + a₁ * (u : R) ^ (d - 1) := add_mul _ _ _
          _ = (u : R) ^ d + a₁ * (u : R) ^ (d - 1) := by rw [hpow]
      have hQ_eval : Q.eval (u : R) =
          ∑ i ∈ Finset.Icc 2 d, g.coeff i * a₀ ^ (i - 2) * (u : R) ^ (d - i) := by
        change Polynomial.evalRingHom (u : R) Q = _
        rw [show Q = ∑ i ∈ Finset.Icc 2 d, C (g.coeff i * a₀ ^ (i - 2)) * X ^ (d - i) from rfl,
          map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [show H.eval (u : R) = P.eval (u : R) + a₀ * Q.eval (u : R) by simp [H]]
      rw [hP_eval, hQ_eval, mul_add, mul_add, ← mul_assoc a₀ a₀, Finset.mul_sum]
      have hsum : ∑ i ∈ Finset.Icc 2 d, a₀ * a₀ * (g.coeff i * a₀ ^ (i - 2) * (u : R) ^ (d - i)) =
          ∑ i ∈ Finset.Icc 2 d, g.coeff i * a₀ ^ i * (u : R) ^ (d - i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Icc] at hi
        have hpow : a₀ * a₀ * a₀ ^ (i - 2) = a₀ ^ i := by
          calc a₀ * a₀ * a₀ ^ (i - 2) = a₀ ^ 2 * a₀ ^ (i - 2) := by ring
            _ = a₀ ^ (2 + (i - 2)) := (pow_add a₀ 2 (i - 2)).symm
            _ = a₀ ^ i := by rw [Nat.add_sub_cancel' hi.1]
        calc a₀ * a₀ * (g.coeff i * a₀ ^ (i - 2) * (u : R) ^ (d - i))
            = g.coeff i * (a₀ * a₀ * a₀ ^ (i - 2)) * (u : R) ^ (d - i) := by ring
          _ = g.coeff i * a₀ ^ i * (u : R) ^ (d - i) := by rw [hpow]
      rw [hsum]
      ring
    rw [hH_val]
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range (d + 1),
        (u : R) ^ d * (g.coeff i * y ^ i) = g.coeff i * a₀ ^ i * (u : R) ^ (d - i) := by
      intro i hi
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hupow : (u : R) ^ d * uinv ^ i = (u : R) ^ (d - i) := by
        calc (u : R) ^ d * uinv ^ i
            = (u : R) ^ (d - i + i) * uinv ^ i := by rw [Nat.sub_add_cancel hid]
          _ = (u : R) ^ (d - i) * ((u : R) * uinv) ^ i := by rw [pow_add, mul_assoc, mul_pow]
          _ = (u : R) ^ (d - i) := by rw [hu_mul_inv, one_pow, mul_one]
      calc (u : R) ^ d * (g.coeff i * (a₀ * uinv) ^ i)
          = g.coeff i * a₀ ^ i * ((u : R) ^ d * uinv ^ i) := by rw [mul_pow]; ring
        _ = g.coeff i * a₀ ^ i * (u : R) ^ (d - i) := by rw [hupow]
    rw [Finset.sum_congr rfl hterm]
    -- Split range (d + 1) into 0, 1, and Icc 2 d
    have hrange : Finset.range (d + 1) = insert 0 (insert 1 (Finset.Icc 2 d)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange]
    have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 d) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h1_not : (1 : ℕ) ∉ Finset.Icc 2 d := by
      simp only [Finset.mem_Icc]
      omega
    rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not]
    simp only [Nat.sub_zero, pow_zero, mul_one, pow_one, a₀, a₁]
    ring
  have hzero : (u : R) ^ d * g.eval y = 0 := by
    rw [hrecip, hw_root.eq_zero, mul_zero]
  have hmul_inv : uinv ^ d * ((u : R) ^ d * g.eval y) = g.eval y := by
    rw [← mul_assoc, ← mul_pow, hinv_mul_u, one_pow, one_mul]
  change g.eval y = 0
  rw [← hmul_inv, hzero, mul_zero]

/-- **Non-Monic Hensel's Lemma (Simple Root Lifting with Uniqueness)** over any
`HenselianLocalRing R`: for ANY (not necessarily monic!) polynomial `g : Polynomial R` and
`a₀ : R` with `g.eval a₀ ∈ maximalIdeal R` and `IsUnit (g.derivative.eval a₀)`, there exists a
unique `a : R` with `g.IsRoot a` and `a - a₀ ∈ maximalIdeal R`. -/
theorem hensel_lift_simple_root_nonmonic {R : Type*} [CommRing R] [HenselianLocalRing R]
    (g : Polynomial R) (a₀ : R)
    (heval : g.eval a₀ ∈ IsLocalRing.maximalIdeal R)
    (hderiv : IsUnit (g.derivative.eval a₀)) :
    ∃! a : R, g.IsRoot a ∧ a - a₀ ∈ IsLocalRing.maximalIdeal R := by
  let h : Polynomial R := Polynomial.taylor a₀ g
  have h0 : h.coeff 0 ∈ IsLocalRing.maximalIdeal R := by
    rwa [Polynomial.taylor_coeff_zero]
  have h1 : IsUnit (h.coeff 1) := by
    rwa [Polynomial.taylor_coeff_one]
  obtain ⟨y, hy_root, hy_mem⟩ := hensel_lift_simple_root_nonmonic_zero h h0 h1
  let a : R := a₀ + y
  have ha_root : g.IsRoot a := by
    change g.eval (a₀ + y) = 0
    rw [add_comm, ← Polynomial.taylor_eval a₀ g y]
    exact hy_root
  have ha_sub : a - a₀ ∈ IsLocalRing.maximalIdeal R := by
    simpa [a] using hy_mem
  refine ⟨a, ⟨ha_root, ha_sub⟩, ?_⟩
  rintro b ⟨hb_root, hb_sub⟩
  have hab_mem : a - b ∈ IsLocalRing.maximalIdeal R := by
    have hEq : a - b = (a - a₀) - (b - a₀) := by ring
    rw [hEq]
    exact (IsLocalRing.maximalIdeal R).sub_mem ha_sub hb_sub
  have hab_not_unit : ¬ IsUnit (a - b) := (IsLocalRing.mem_maximalIdeal _).mp hab_mem
  have ha_deriv_unit : IsUnit (g.derivative.eval a) := by
    obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add g.derivative a₀ y
    have hdiff : g.derivative.eval a - g.derivative.eval a₀ ∈ IsLocalRing.maximalIdeal R := by
      have hEq : g.derivative.eval a - g.derivative.eval a₀ =
          (c * y + g.derivative.derivative.eval a₀) * y := by
        have h1 : g.derivative.eval (a₀ + y) =
            c * y ^ 2 + g.derivative.derivative.eval a₀ * y + g.derivative.eval a₀ := hc.symm
        change g.derivative.eval (a₀ + y) - g.derivative.eval a₀ = _
        rw [h1]
        ring
      rw [hEq]
      exact (IsLocalRing.maximalIdeal R).mul_mem_left _ hy_mem
    have hsplit : g.derivative.eval a = g.derivative.eval a₀ +
        (g.derivative.eval a - g.derivative.eval a₀) := by ring
    rw [hsplit]
    exact isUnit_add_of_isUnit_of_mem_maximalIdeal hderiv hdiff
  exact (IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub ha_root hb_root
    hab_not_unit ha_deriv_unit).symm

section ValRingNewtonHensel

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)

/-- Exact valuation formula for ANY root `a` of `f` satisfying `v (a - a₀) < v (f'(a₀))`:
`v (a - a₀) = v (f(a₀)) / v (f'(a₀))`. (Does not require Henselianness!) -/
theorem newton_hensel_val_sub_eq (f : Polynomial (ValRing v)) (a₀ a : ValRing v)
    (hderiv : f.derivative.eval a₀ ≠ 0)
    (ha_root : f.IsRoot a)
    (ha_lt : v ((a : K) - (a₀ : K)) < v ((f.derivative.eval a₀ : ValRing v) : K)) :
    v ((a : K) - (a₀ : K)) =
      v ((f.eval a₀ : ValRing v) : K) / v ((f.derivative.eval a₀ : ValRing v) : K) := by
  set c : ValRing v := f.derivative.eval a₀
  have hc0 : (c : K) ≠ 0 := by
    intro h0
    apply hderiv
    exact Subtype.ext h0
  have hvc_pos : 0 < v (c : K) := zero_lt_iff.mpr (v.ne_zero_iff.mpr hc0)
  obtain ⟨q, hq⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add f a₀ (a - a₀)
  have hzero : q * (a - a₀) ^ 2 + c * (a - a₀) + f.eval a₀ = 0 := by
    have h1 := hq
    rw [add_sub_cancel] at h1
    exact h1.trans ha_root
  have hneg : ((f.eval a₀ : ValRing v) : K) =
      -(((a : K) - (a₀ : K)) * ((c : K) + (q : K) * ((a : K) - (a₀ : K)))) := by
    have h0 := congrArg (fun z : ValRing v => (z : K)) hzero
    push_cast at h0
    linear_combination h0
  have hdom : v ((c : K) + (q : K) * ((a : K) - (a₀ : K))) = v (c : K) := by
    have hlt_q : v ((q : K) * ((a : K) - (a₀ : K))) < v (c : K) := by
      rw [v.map_mul]
      calc v (q : K) * v ((a : K) - (a₀ : K))
          ≤ 1 * v ((a : K) - (a₀ : K)) := mul_le_mul_of_nonneg_right q.2 zero_le
        _ = v ((a : K) - (a₀ : K)) := one_mul _
        _ < v (c : K) := ha_lt
    rw [add_comm, v.map_add_of_distinct_val hlt_q.ne, max_eq_right hlt_q.le]
  have hfeval : v ((f.eval a₀ : ValRing v) : K) = v ((a : K) - (a₀ : K)) * v (c : K) := by
    rw [hneg, v.map_neg, v.map_mul, hdom]
  rw [hfeval, mul_div_cancel_right₀ _ (ne_of_gt hvc_pos)]

/-- **Full Newton–Hensel Lifting Theorem (`newton_hensel_lift`):**
Derived directly from `[HenselianLocalRing (ValRing v)]`.
For any `f : Polynomial (ValRing v)` and `a₀ : ValRing v` with `f.derivative.eval a₀ ≠ 0` and
`v (f(a₀)) < v (f'(a₀)) ^ 2`, there exists a UNIQUE `a : ValRing v` with `f.IsRoot a` and
`v (a - a₀) < v (f'(a₀))`. -/
theorem newton_hensel_lift [HenselianLocalRing (ValRing v)]
    (f : Polynomial (ValRing v)) (a₀ : ValRing v)
    (hderiv : f.derivative.eval a₀ ≠ 0)
    (hlt : v ((f.eval a₀ : ValRing v) : K) < v ((f.derivative.eval a₀ : ValRing v) : K) ^ 2) :
    ∃! a : ValRing v, f.IsRoot a ∧
      v ((a : K) - (a₀ : K)) < v ((f.derivative.eval a₀ : ValRing v) : K) := by
  set c : ValRing v := f.derivative.eval a₀
  have hc0 : (c : K) ≠ 0 := fun h0 => hderiv (Subtype.ext h0)
  have hvc_pos : 0 < v (c : K) := zero_lt_iff.mpr (v.ne_zero_iff.mpr hc0)
  have hvc2_pos : 0 < v (c : K) ^ 2 := pow_pos hvc_pos 2
  have hb₀_lt : v (((f.eval a₀ : ValRing v) : K) / (c : K) ^ 2) < 1 := by
    rw [map_div₀, map_pow, div_lt_one₀ hvc2_pos]
    exact hlt
  let b₀ : ValRing v := ⟨((f.eval a₀ : ValRing v) : K) / (c : K) ^ 2, hb₀_lt.le⟩
  let T : Polynomial (ValRing v) := Polynomial.taylor a₀ f
  let g : Polynomial (ValRing v) :=
    C b₀ + X + ∑ k ∈ Finset.Icc 2 T.natDegree, C (T.coeff k * c ^ (k - 2)) * X ^ k
  -- Key identity: c^2 * g.eval y = f.eval (a₀ + c * y)
  have hg_eval_eq : ∀ y : ValRing v, c ^ 2 * g.eval y = f.eval (a₀ + c * y) := by
    intro y
    have hcb₀ : c ^ 2 * b₀ = f.eval a₀ := by
      apply Subtype.ext
      change (c : K) ^ 2 * (((f.eval a₀ : ValRing v) : K) / (c : K) ^ 2) =
        ((f.eval a₀ : ValRing v) : K)
      exact mul_div_cancel₀ _ (pow_ne_zero 2 hc0)
    have hT0 : T.coeff 0 = f.eval a₀ := Polynomial.taylor_coeff_zero (r := a₀) (f := f)
    have hT1 : T.coeff 1 = c := Polynomial.taylor_coeff_one (r := a₀) (f := f)
    rw [add_comm a₀ (c * y), ← Polynomial.taylor_eval a₀ f (c * y)]
    change c ^ 2 * g.eval y = T.eval (c * y)
    have hgeval : c ^ 2 * g.eval y =
        f.eval a₀ + c * (c * y) +
        ∑ k ∈ Finset.Icc 2 T.natDegree, T.coeff k * (c * y) ^ k := by
      have hsum_eval : (∑ k ∈ Finset.Icc 2 T.natDegree, C (T.coeff k * c ^ (k - 2)) * X ^ k).eval y =
          ∑ k ∈ Finset.Icc 2 T.natDegree, T.coeff k * c ^ (k - 2) * y ^ k := by
        change Polynomial.evalRingHom y _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => by simp
      have hg_y : g.eval y =
          b₀ + y + ∑ k ∈ Finset.Icc 2 T.natDegree, T.coeff k * c ^ (k - 2) * y ^ k := by
        simp only [g, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, hsum_eval]
      rw [hg_y, mul_add, mul_add, hcb₀, Finset.mul_sum]
      have hsum : ∑ k ∈ Finset.Icc 2 T.natDegree, c ^ 2 * (T.coeff k * c ^ (k - 2) * y ^ k) =
          ∑ k ∈ Finset.Icc 2 T.natDegree, T.coeff k * (c * y) ^ k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        have hcpow : c ^ 2 * c ^ (k - 2) = c ^ k := by
          rw [← pow_add, Nat.add_sub_cancel' hk.1]
        calc c ^ 2 * (T.coeff k * c ^ (k - 2) * y ^ k)
            = T.coeff k * (c ^ 2 * c ^ (k - 2)) * y ^ k := by ring
          _ = T.coeff k * c ^ k * y ^ k := by rw [hcpow]
          _ = T.coeff k * (c * y) ^ k := by rw [mul_pow]; ring
      rw [hsum]
      ring
    rw [hgeval]
    conv_rhs => rw [Polynomial.eval_eq_sum_range]
    rcases Nat.eq_zero_or_pos T.natDegree with hd0 | hdpos
    · have hT1_zero : c = 0 := by
        rw [← hT1]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      exact absurd hT1_zero hderiv
    · have hrange : Finset.range (T.natDegree + 1) =
          insert 0 (insert 1 (Finset.Icc 2 T.natDegree)) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hrange]
      have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 T.natDegree) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have h1_not : (1 : ℕ) ∉ Finset.Icc 2 T.natDegree := by
        simp only [Finset.mem_Icc]; omega
      rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, hT0, hT1]
      simp only [pow_zero, mul_one, pow_one]
      ring
  have hg_eval0 : g.eval 0 ∈ MaxIdeal v := by
    have h0 : g.eval 0 = b₀ := by
      have hsum_eval : (∑ k ∈ Finset.Icc 2 T.natDegree, C (T.coeff k * c ^ (k - 2)) * X ^ k).eval 0 =
          ∑ k ∈ Finset.Icc 2 T.natDegree, T.coeff k * c ^ (k - 2) * (0 : ValRing v) ^ k := by
        change Polynomial.evalRingHom 0 _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => by simp
      have hsum0 : ∑ k ∈ Finset.Icc 2 T.natDegree, T.coeff k * c ^ (k - 2) * (0 : ValRing v) ^ k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        rw [zero_pow (by omega), mul_zero]
      simp only [g, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, add_zero,
        hsum_eval, hsum0]
    rw [h0, mem_maxIdeal_iff]
    exact hb₀_lt
  have hg_deriv0 : IsUnit (g.derivative.eval 0) := by
    have hd0 : g.derivative.eval 0 = 1 := by
      have hder : g.derivative = 1 +
          ∑ k ∈ Finset.Icc 2 T.natDegree,
            C (T.coeff k * c ^ (k - 2)) * (C (k : ValRing v) * X ^ (k - 1)) := by
        simp only [g, Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_X,
          zero_add, map_sum, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
      rw [hder, Polynomial.eval_add, Polynomial.eval_one]
      have hsum_eval : (∑ k ∈ Finset.Icc 2 T.natDegree,
          C (T.coeff k * c ^ (k - 2)) * (C (k : ValRing v) * X ^ (k - 1))).eval 0 = 0 := by
        change Polynomial.evalRingHom 0 _ = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]
        rw [zero_pow (by omega), mul_zero, mul_zero]
      rw [hsum_eval, add_zero]
    rw [hd0]
    exact isUnit_one
  obtain ⟨y, ⟨hy_root, hy_sub⟩, hy_uniq⟩ :=
    hensel_lift_simple_root_nonmonic g 0 hg_eval0 hg_deriv0
  have hy_lt : v (y : K) < 1 := by
    have := (mem_maxIdeal_iff v (y - 0)).mp hy_sub
    simpa using this
  let a : ValRing v := a₀ + c * y
  have ha_root : f.IsRoot a := by
    change f.eval (a₀ + c * y) = 0
    rw [← hg_eval_eq y, hy_root.eq_zero, mul_zero]
  have ha_lt : v ((a : K) - (a₀ : K)) < v (c : K) := by
    have hdiff : (a : K) - (a₀ : K) = (c : K) * (y : K) := by
      change (a₀ : K) + (c : K) * (y : K) - (a₀ : K) = _
      ring
    rw [hdiff, v.map_mul]
    simpa [mul_one] using mul_lt_mul_of_pos_left hy_lt hvc_pos
  refine ⟨a, ⟨ha_root, ha_lt⟩, ?_⟩
  rintro b ⟨hb_root, hb_lt⟩
  have hz_lt : v (((b : K) - (a₀ : K)) / (c : K)) < 1 := by
    rw [map_div₀, div_lt_one₀ hvc_pos]
    exact hb_lt
  let z : ValRing v := ⟨((b : K) - (a₀ : K)) / (c : K), hz_lt.le⟩
  have hbz : a₀ + c * z = b := by
    apply Subtype.ext
    change (a₀ : K) + (c : K) * (((b : K) - (a₀ : K)) / (c : K)) = (b : K)
    rw [mul_div_cancel₀ _ hc0, add_sub_cancel]
  have hz_root : g.IsRoot z := by
    have h0 : c ^ 2 * g.eval z = 0 := by
      rw [hg_eval_eq z, hbz]
      exact hb_root
    have hK0 : (c : K) ^ 2 * ((g.eval z : ValRing v) : K) = 0 := by
      simpa using congrArg (fun w : ValRing v => (w : K)) h0
    apply Subtype.ext
    exact (mul_eq_zero.mp hK0).resolve_left (pow_ne_zero 2 hc0)
  have hz_sub : z - 0 ∈ MaxIdeal v := by
    rw [sub_zero, mem_maxIdeal_iff]
    exact hz_lt
  have hzy : z = y := hy_uniq z ⟨hz_root, hz_sub⟩
  rw [← hbz, hzy]

/-- Combined Newton–Hensel statement including the exact valuation of `a - a₀`. -/
theorem newton_hensel_lift_with_val [HenselianLocalRing (ValRing v)]
    (f : Polynomial (ValRing v)) (a₀ : ValRing v)
    (hderiv : f.derivative.eval a₀ ≠ 0)
    (hlt : v ((f.eval a₀ : ValRing v) : K) < v ((f.derivative.eval a₀ : ValRing v) : K) ^ 2) :
    ∃ a : ValRing v,
      f.IsRoot a ∧
      v ((a : K) - (a₀ : K)) < v ((f.derivative.eval a₀ : ValRing v) : K) ∧
      v ((a : K) - (a₀ : K)) =
        v ((f.eval a₀ : ValRing v) : K) / v ((f.derivative.eval a₀ : ValRing v) : K) ∧
      ∀ b : ValRing v, f.IsRoot b →
        v ((b : K) - (a₀ : K)) < v ((f.derivative.eval a₀ : ValRing v) : K) → b = a := by
  obtain ⟨a, ⟨ha_root, ha_lt⟩, ha_uniq⟩ := newton_hensel_lift v f a₀ hderiv hlt
  exact ⟨a, ha_root, ha_lt, newton_hensel_val_sub_eq v f a₀ a hderiv ha_root ha_lt,
    fun b hb1 hb2 => ha_uniq b ⟨hb1, hb2⟩⟩

end ValRingNewtonHensel

end NewtonHensel

/-! ## Section 4: Sharp $n$-th Root Lifting, Torsion-Freeness & AKE Power-Quotient Isomorphism -/

section SharpRootLifting

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀) [CharZero K] (p : ℕ) [Fact p.Prime] [CharP (ResField v) p]

omit [CharZero K] [Fact p.Prime] in
/-- Exact valuation of `(1 + t)^m - 1` when `¬ p ∣ m` and `v t < 1`. -/
theorem val_one_add_pow_coprime_sub_one {m : ℕ} (hndvd : ¬ p ∣ m) {t : K} (ht : v t < 1) :
    v ((1 + t) ^ m - 1) = v t := by
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    exact hndvd (hm0 ▸ dvd_zero p)
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have hvt_pos : 0 < v t := zero_lt_iff.mpr (v.ne_zero_iff.mpr ht0)
  have hexpand : (1 + t) ^ m - 1 =
      (m : K) * t + ∑ k ∈ Finset.Ico 2 (m + 1), t ^ k * (m.choose k : K) := by
    rw [add_comm (1 : K) t, add_pow]
    have hrange : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Ico 2 (m + 1))) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange]
    have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Ico 2 (m + 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have h1_not : (1 : ℕ) ∉ Finset.Ico 2 (m + 1) := by
      simp only [Finset.mem_Ico]; omega
    rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      pow_one, Nat.choose_one_right]
    ring
  rw [hexpand]
  have hmain : v ((m : K) * t) = v t := by
    rw [v.map_mul, val_natCast_eq_one_of_not_dvd v p hndvd, one_mul]
  have hrem_lt : v (∑ k ∈ Finset.Ico 2 (m + 1), t ^ k * (m.choose k : K)) < v ((m : K) * t) := by
    rw [hmain]
    refine val_finset_sum_lt v _ _ hvt_pos fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    rw [v.map_mul, map_pow]
    have hk_pow : v t ^ k ≤ v t ^ 2 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk.1
      rw [pow_add]
      calc v t ^ 2 * v t ^ j ≤ v t ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one' ht.le j) zero_le
        _ = v t ^ 2 := mul_one _
    calc v t ^ k * v (m.choose k : K)
        ≤ v t ^ k * 1 := mul_le_mul_of_nonneg_left (val_natCast_le_one v _) zero_le
      _ = v t ^ k := mul_one _
      _ ≤ v t ^ 2 := hk_pow
      _ = v t * v t := sq (v t)
      _ < v t * 1 := mul_lt_mul_of_pos_left ht hvt_pos
      _ = v t := mul_one _
  rw [v.map_add_of_distinct_val hrem_lt.ne', max_eq_left hrem_lt.le, hmain]

/-- **Sharp `p`-th Power Valuation Formula (including `p = 2`!):**
For every `t : K` with `v t < v (p : K)`, `v ((1 + t)^p - 1) = v (p : K) * v t`. -/
theorem val_one_add_pow_prime_sub_one {t : K} (ht : v t < v (p : K)) :
    v ((1 + t) ^ p - 1) = v (p : K) * v t := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have hvt_pos : 0 < v t := zero_lt_iff.mpr (v.ne_zero_iff.mpr ht0)
  have hvp_pos : 0 < v (p : K) := val_prime_pos v p
  have hvp_lt : v (p : K) < 1 := val_prime_lt_one v p
  have hvt_lt1 : v t < 1 := ht.trans hvp_lt
  have hexpand : (1 + t) ^ p - 1 =
      (p : K) * t + ∑ k ∈ Finset.Ico 2 (p + 1), t ^ k * (p.choose k : K) := by
    rw [add_comm (1 : K) t, add_pow]
    have hrange : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Ico 2 (p + 1))) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange]
    have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Ico 2 (p + 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have h1_not : (1 : ℕ) ∉ Finset.Ico 2 (p + 1) := by
      simp only [Finset.mem_Ico]; omega
    rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      pow_one, Nat.choose_one_right]
    ring
  rw [hexpand]
  have hmain : v ((p : K) * t) = v (p : K) * v t := v.map_mul _ _
  have hmain_pos : 0 < v (p : K) * v t := mul_pos hvp_pos hvt_pos
  have hrem_lt : v (∑ k ∈ Finset.Ico 2 (p + 1), t ^ k * (p.choose k : K)) < v ((p : K) * t) := by
    rw [hmain]
    refine val_finset_sum_lt v _ _ hmain_pos fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    rw [v.map_mul, map_pow]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk.2) with hkp | hk_eq
    · -- 2 ≤ k < p: p ∣ p.choose k, so v (p.choose k) ≤ v p, and v t ^ k ≤ v t ^ 2 < v t
      have hdvd : p ∣ p.choose k := hp.dvd_choose_self (by omega) hkp
      rcases hdvd with ⟨q, hq⟩
      have hvc : v (p.choose k : K) ≤ v (p : K) := by
        rw [hq]
        push_cast
        rw [v.map_mul]
        calc v (p : K) * v (q : K)
            ≤ v (p : K) * 1 := mul_le_mul_of_nonneg_left (val_natCast_le_one v q) zero_le
          _ = v (p : K) := mul_one _
      have htk_lt : v t ^ k < v t := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk.1
        rw [pow_add]
        calc v t ^ 2 * v t ^ j
            ≤ v t ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hvt_lt1.le j) zero_le
          _ = v t * v t := by rw [mul_one, sq]
          _ < v t * 1 := mul_lt_mul_of_pos_left hvt_lt1 hvt_pos
          _ = v t := mul_one _
      calc v t ^ k * v (p.choose k : K)
          ≤ v t ^ k * v (p : K) := mul_le_mul_of_nonneg_left hvc zero_le
        _ = v (p : K) * v t ^ k := mul_comm _ _
        _ < v (p : K) * v t := mul_lt_mul_of_pos_left htk_lt hvp_pos
    · -- k = p: v (p.choose p) = 1, and v t ^ p = v t ^ (p - 1) * v t ≤ v t * v t < v p * v t
      rw [hk_eq, Nat.choose_self, Nat.cast_one, map_one, mul_one]
      have hp1 : 1 ≤ p - 1 := by omega
      have htp : v t ^ p = v t ^ (p - 1) * v t := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have htp1 : v t ^ (p - 1) ≤ v t := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hp1
        rw [hj, pow_add, pow_one]
        calc v t * v t ^ j ≤ v t * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hvt_lt1.le j) zero_le
          _ = v t := mul_one _
      rw [htp]
      calc v t ^ (p - 1) * v t
          ≤ v t * v t := mul_le_mul_of_nonneg_right htp1 zero_le
        _ < v (p : K) * v t := mul_lt_mul_of_pos_right ht hvt_pos
  rw [v.map_add_of_distinct_val hrem_lt.ne', max_eq_left hrem_lt.le, hmain]

omit [CharZero K] [Fact p.Prime] in
/-- `principalUnits v = 1 + 𝔪` has no prime-to-`p` torsion (without Henselian!). -/
theorem principalUnits_coprime_torsionFree {m : ℕ} (hndvd : ¬ p ∣ m)
    {u : principalUnits v} (hu : u ^ m = 1) : u = 1 := by
  apply Subtype.ext
  apply Units.ext
  set t : K := ((u : Kˣ) : K) - 1
  have ht : v t < 1 := (mem_principalUnits_iff v (u : Kˣ)).mp u.2
  have h1t : 1 + t = ((u : Kˣ) : K) := by simp [t]
  have hpow : (1 + t) ^ m - 1 = 0 := by
    rw [h1t]
    have hval := congrArg (fun z : principalUnits v => ((z : Kˣ) : K)) hu
    simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, OneMemClass.coe_one, Units.val_one] at hval
    rw [hval, sub_self]
  have hvt0 : v t = 0 := by
    rw [← val_one_add_pow_coprime_sub_one v p hndvd ht, hpow, v.map_zero]
  have ht0 : t = 0 := v.zero_iff.mp hvt0
  exact sub_eq_zero.mp ht0

/-- **Complete Torsion-Freeness of `U_{v(p)} = higherPrincipalUnitsLevel v p 1`:**
For EVERY `n ≠ 0`, `U_{v(p)}` has NO `n`-torsion (even at `p = 2` and WITHOUT Henselian!). -/
theorem higherPrincipalUnits_p_torsionFree {n : ℕ} (hn : n ≠ 0)
    {u : higherPrincipalUnitsLevel v p 1} (hu : u ^ n = 1) : u = 1 := by
  have hp : p.Prime := Fact.out
  -- First prove p-torsion-freeness directly from val_one_add_pow_prime_sub_one
  have hp_tf : ∀ w : higherPrincipalUnitsLevel v p 1, w ^ p = 1 → w = 1 := by
    intro w hw
    apply Subtype.ext
    apply Units.ext
    set t : K := ((w : Kˣ) : K) - 1
    have ht : v t < v (p : K) := by
      have := (mem_higherPrincipalUnits_iff v (powValUnit v p 1) (powValUnit_le_one v p 1) (w : Kˣ)).mp w.2
      simpa using this
    have h1t : 1 + t = ((w : Kˣ) : K) := by simp [t]
    have hpow : (1 + t) ^ p - 1 = 0 := by
      rw [h1t]
      have hval := congrArg (fun z : higherPrincipalUnitsLevel v p 1 => ((z : Kˣ) : K)) hw
      simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, OneMemClass.coe_one, Units.val_one] at hval
      rw [hval, sub_self]
    have hprod0 : v (p : K) * v t = 0 := by
      rw [← val_one_add_pow_prime_sub_one v p ht, hpow, v.map_zero]
    have hvt0 : v t = 0 := (mul_eq_zero.mp hprod0).resolve_left (val_prime_ne_zero v p)
    exact sub_eq_zero.mp (v.zero_iff.mp hvt0)
  -- Next prove p^r-torsion-freeness by induction on r
  have hpr_tf : ∀ r : ℕ, ∀ w : higherPrincipalUnitsLevel v p 1, w ^ (p ^ r) = 1 → w = 1 := by
    intro r
    induction r with
    | zero => intro w hw; simpa using hw
    | succ r ih =>
      intro w hw
      have hwp : (w ^ p) ^ (p ^ r) = 1 := by
        rw [← pow_mul, ← pow_succ']
        exact hw
      exact hp_tf w (ih (w ^ p) hwp)
  -- Factor n = p^r * m with ¬ p ∣ m
  set r : ℕ := n.factorization p
  set m : ℕ := n / p ^ r
  have hsplit : p ^ r * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn
  have hwm : (u ^ (p ^ r)) ^ m = 1 := by
    rw [← pow_mul, hsplit]
    exact hu
  let w₁ : principalUnits v :=
    ⟨((u ^ (p ^ r) : higherPrincipalUnitsLevel v p 1) : Kˣ),
      higherPrincipalUnits_le_principalUnits v _ _ (u ^ (p ^ r)).2⟩
  have hw₁ : w₁ ^ m = 1 := by
    apply Subtype.ext
    simpa [w₁] using congrArg Subtype.val hwm
  have hw₁_eq : w₁ = 1 := principalUnits_coprime_torsionFree v p hndvd hw₁
  have hupr : u ^ (p ^ r) = 1 := by
    apply Subtype.ext
    exact congrArg (fun z : principalUnits v => (z : Kˣ)) hw₁_eq
  exact hpr_tf r u hupr

/-- Exact valuation of a `p`-th root inside `U_γ` for `γ ≤ v (p : K)`. -/
theorem val_sub_one_of_prime_root_mem {γ : ValGroup Γ₀} (hγp : (γ : Γ₀) ≤ v (p : K))
    {w u : Kˣ} (hw : v ((w : K) - 1) < (γ : Γ₀)) (hpow : w ^ p = u) :
    v ((w : K) - 1) = v ((u : K) - 1) / v (p : K) := by
  have hvp_pos : 0 < v (p : K) := val_prime_pos v p
  have hw_lt : v ((w : K) - 1) < v (p : K) := lt_of_lt_of_le hw hγp
  have h1t : (1 : K) + ((w : K) - 1) = (w : K) := by ring
  have hpowK : ((1 : K) + ((w : K) - 1)) ^ p - 1 = (u : K) - 1 := by
    rw [h1t]
    have h := congrArg (fun z : Kˣ => (z : K)) hpow
    simpa using congrArg (fun z : K => z - 1) h
  have hval := val_one_add_pow_prime_sub_one v p hw_lt
  rw [hpowK] at hval
  rw [hval, mul_comm (v (p : K)), mul_div_cancel_right₀ _ (ne_of_gt hvp_pos)]

/-- **Uniqueness of the $n$-th Root in `U_{v(p)}` (when `p ∣ n`) or `U_1` (when `¬ p ∣ n`):** -/
theorem unique_pow_eq_of_mem_sharpThreshold {n : ℕ} (hn : n ≠ 0)
    {u w₁ w₂ : Kˣ}
    (hw₁_pow : w₁ ^ n = u) (hw₂_pow : w₂ ^ n = u)
    (hw₁_mem : (p ∣ n → w₁ ∈ higherPrincipalUnitsLevel v p 1) ∧ (¬ p ∣ n → w₁ ∈ principalUnits v))
    (hw₂_mem : (p ∣ n → w₂ ∈ higherPrincipalUnitsLevel v p 1) ∧ (¬ p ∣ n → w₂ ∈ principalUnits v)) :
    w₁ = w₂ := by
  by_cases hdvd : p ∣ n
  · let d : higherPrincipalUnitsLevel v p 1 :=
      ⟨w₁ * w₂⁻¹, (higherPrincipalUnitsLevel v p 1).mul_mem (hw₁_mem.1 hdvd)
        ((higherPrincipalUnitsLevel v p 1).inv_mem (hw₂_mem.1 hdvd))⟩
    have hd : d ^ n = 1 := by
      apply Subtype.ext
      change (w₁ * w₂⁻¹) ^ n = 1
      rw [mul_pow, inv_pow, hw₁_pow, hw₂_pow, mul_inv_cancel]
    exact mul_inv_eq_one.mp (congrArg Subtype.val (higherPrincipalUnits_p_torsionFree v p hn hd))
  · let d : principalUnits v :=
      ⟨w₁ * w₂⁻¹, (principalUnits v).mul_mem (hw₁_mem.2 hdvd)
        ((principalUnits v).inv_mem (hw₂_mem.2 hdvd))⟩
    have hd : d ^ n = 1 := by
      apply Subtype.ext
      change (w₁ * w₂⁻¹) ^ n = 1
      rw [mul_pow, inv_pow, hw₁_pow, hw₂_pow, mul_inv_cancel]
    exact mul_inv_eq_one.mp (congrArg Subtype.val (principalUnits_coprime_torsionFree v p hdvd hd))

section HenselianRootLifting

variable [HenselianLocalRing (ValRing v)]

omit [Fact p.Prime] in
/-- **Prime-to-`p` Unique Divisibility of `U_γ`:**
For any `¬ p ∣ m` and any `γ ≤ 1`, every `u ∈ U_γ` has a unique `m`-th root `w ∈ U_γ`. -/
theorem higherPrincipalUnits_coprime_unique_root {m : ℕ} (hndvd : ¬ p ∣ m)
    (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1) (u : higherPrincipalUnits v γ hγ) :
    ∃! w : higherPrincipalUnits v γ hγ, w ^ m = u := by
  have hm0 : m ≠ 0 := fun h => hndvd (h ▸ dvd_zero p)
  have hu_val1 : v ((u : Kˣ) : K) = 1 :=
    val_eq_one_of_mem_principalUnits v (higherPrincipalUnits_le_principalUnits v γ hγ u.2)
  let u₀ : ValRing v := ⟨((u : Kˣ) : K), hu_val1.le⟩
  let f : Polynomial (ValRing v) := X ^ m - C u₀
  have hderiv_val : ((f.derivative.eval 1 : ValRing v) : K) = (m : K) := by
    have hd : f.derivative = C (m : ValRing v) * X ^ (m - 1) := by
      simp [f, Polynomial.derivative_X_pow]
    have h1 : f.derivative.eval 1 = (m : ValRing v) := by rw [hd]; simp
    rw [h1]; simp
  have hderiv_ne : f.derivative.eval 1 ≠ 0 := by
    intro h0
    have hK0 : (m : K) = 0 := by
      rw [← hderiv_val, h0]; rfl
    exact hm0 (Nat.cast_eq_zero.mp hK0)
  have hderiv_v : v ((f.derivative.eval 1 : ValRing v) : K) = 1 := by
    rw [hderiv_val]
    exact val_natCast_eq_one_of_not_dvd v p hndvd
  have heval_v : v ((f.eval 1 : ValRing v) : K) = v (((u : Kˣ) : K) - 1) := by
    have h1 : ((f.eval 1 : ValRing v) : K) = 1 - ((u : Kˣ) : K) := by
      have h2 : f.eval 1 = 1 - u₀ := by simp [f]
      rw [h2]; rfl
    rw [h1, ← neg_sub, v.map_neg]
  have hlt : v ((f.eval 1 : ValRing v) : K) < v ((f.derivative.eval 1 : ValRing v) : K) ^ 2 := by
    rw [heval_v, hderiv_v, one_pow]
    exact lt_of_lt_of_le ((mem_higherPrincipalUnits_iff v γ hγ (u : Kˣ)).mp u.2) hγ
  obtain ⟨a, ha_root, _, ha_val_eq, _⟩ := newton_hensel_lift_with_val v f 1 hderiv_ne hlt
  have ha_sub_lt : v ((a : K) - 1) < (γ : Γ₀) := by
    change v ((a : K) - ((1 : ValRing v) : K)) < (γ : Γ₀)
    rw [ha_val_eq, heval_v, hderiv_v, div_one]
    exact (mem_higherPrincipalUnits_iff v γ hγ (u : Kˣ)).mp u.2
  have ha_v1 : v (a : K) = 1 := by
    have h1 : v ((a : K) - 1) < 1 := lt_of_lt_of_le ha_sub_lt hγ
    simpa using val_eq_of_val_sub_lt v (x := (a : K)) (y := 1) (by simpa using h1)
  have ha_ne : (a : K) ≠ 0 := by
    intro h0; rw [h0, v.map_zero] at ha_v1; exact zero_ne_one ha_v1
  let wU : Kˣ := Units.mk0 (a : K) ha_ne
  have hw_mem : wU ∈ higherPrincipalUnits v γ hγ := by
    rw [mem_higherPrincipalUnits_iff]; exact ha_sub_lt
  let w : higherPrincipalUnits v γ hγ := ⟨wU, hw_mem⟩
  have hw_pow : w ^ m = u := by
    apply Subtype.ext
    apply Units.ext
    change (a : K) ^ m = ((u : Kˣ) : K)
    have hr : a ^ m = u₀ := sub_eq_zero.mp (by simpa [f, Polynomial.IsRoot] using ha_root)
    exact congrArg (fun z : ValRing v => (z : K)) hr
  refine ⟨w, hw_pow, fun w' hw' => ?_⟩
  have hdiff : (w' * w⁻¹) ^ m = 1 := by
    rw [mul_pow, inv_pow, hw', hw_pow, mul_inv_cancel]
  let d : principalUnits v :=
    ⟨((w' * w⁻¹ : higherPrincipalUnits v γ hγ) : Kˣ),
      higherPrincipalUnits_le_principalUnits v γ hγ (w' * w⁻¹).2⟩
  have hd : d ^ m = 1 := by
    apply Subtype.ext
    simpa [d] using congrArg Subtype.val hdiff
  have hd1 : d = 1 := principalUnits_coprime_torsionFree v p hndvd hd
  have hww' : w' * w⁻¹ = 1 := by
    apply Subtype.ext
    exact congrArg (fun z : principalUnits v => (z : Kˣ)) hd1
  exact mul_inv_eq_one.mp hww'

/-- **Sharp `p`-th Root Step:**
For any `γ ≤ v (p : K)` and any `u ∈ U_{γ * v(p)}`, there exists a UNIQUE `w ∈ U_γ` with
`w ^ p = u` (and it automatically satisfies `v (w - 1) = v (u - 1) / v (p : K)`). -/
theorem higherPrincipalUnits_prime_unique_root (γ : ValGroup Γ₀)
    (hγp : (γ : Γ₀) ≤ v (p : K))
    (u : higherPrincipalUnits v (γ * powValUnit v p 1)
      (by
        change (γ : Γ₀) * v ((p : K) ^ 1) ≤ 1
        rw [pow_one]
        exact mul_le_one' (hγp.trans (val_prime_lt_one v p).le) (val_prime_lt_one v p).le)) :
    ∃! w : higherPrincipalUnits v γ (hγp.trans (val_prime_lt_one v p).le),
      (w : Kˣ) ^ p = (u : Kˣ) := by
  have hp : p.Prime := Fact.out
  have hγ1 : (γ : Γ₀) ≤ 1 := hγp.trans (val_prime_lt_one v p).le
  have hvp_pos : 0 < v (p : K) := val_prime_pos v p
  have hγvp1 : ((γ * powValUnit v p 1 : ValGroup Γ₀) : Γ₀) ≤ 1 := by
    change (γ : Γ₀) * v ((p : K) ^ 1) ≤ 1
    rw [pow_one]
    exact mul_le_one' hγ1 (val_prime_lt_one v p).le
  have hu_val1 : v ((u : Kˣ) : K) = 1 :=
    val_eq_one_of_mem_principalUnits v (higherPrincipalUnits_le_principalUnits v _ hγvp1 u.2)
  let u₀ : ValRing v := ⟨((u : Kˣ) : K), hu_val1.le⟩
  let f : Polynomial (ValRing v) := X ^ p - C u₀
  have hderiv_val : ((f.derivative.eval 1 : ValRing v) : K) = (p : K) := by
    have hd : f.derivative = C (p : ValRing v) * X ^ (p - 1) := by
      simp [f, Polynomial.derivative_X_pow]
    have h1 : f.derivative.eval 1 = (p : ValRing v) := by rw [hd]; simp
    rw [h1]; simp
  have hderiv_ne : f.derivative.eval 1 ≠ 0 := by
    intro h0
    have hK0 : (p : K) = 0 := by rw [← hderiv_val, h0]; rfl
    exact hp.ne_zero (Nat.cast_eq_zero.mp hK0)
  have hderiv_v : v ((f.derivative.eval 1 : ValRing v) : K) = v (p : K) := by
    rw [hderiv_val]
  have heval_v : v ((f.eval 1 : ValRing v) : K) = v (((u : Kˣ) : K) - 1) := by
    have h1 : ((f.eval 1 : ValRing v) : K) = 1 - ((u : Kˣ) : K) := by
      have h2 : f.eval 1 = 1 - u₀ := by simp [f]
      rw [h2]; rfl
    rw [h1, ← neg_sub, v.map_neg]
  have hu_lt : v (((u : Kˣ) : K) - 1) < (γ : Γ₀) * v (p : K) := by
    have h := (mem_higherPrincipalUnits_iff v (γ * powValUnit v p 1) hγvp1 (u : Kˣ)).mp u.2
    simpa [pow_one] using h
  have hlt : v ((f.eval 1 : ValRing v) : K) < v ((f.derivative.eval 1 : ValRing v) : K) ^ 2 := by
    rw [heval_v, hderiv_v, sq]
    exact lt_of_lt_of_le hu_lt (mul_le_mul_of_nonneg_right hγp zero_le)
  obtain ⟨a, ha_root, _, ha_val_eq, _⟩ := newton_hensel_lift_with_val v f 1 hderiv_ne hlt
  have ha_sub_eq : v ((a : K) - 1) = v (((u : Kˣ) : K) - 1) / v (p : K) := by
    change v ((a : K) - ((1 : ValRing v) : K)) = _
    rw [ha_val_eq, heval_v, hderiv_v]
  have ha_sub_lt : v ((a : K) - 1) < (γ : Γ₀) := by
    rw [ha_sub_eq, div_lt_iff₀ hvp_pos]
    exact hu_lt
  have ha_v1 : v (a : K) = 1 := by
    have h1 : v ((a : K) - 1) < 1 := lt_of_lt_of_le ha_sub_lt hγ1
    simpa using val_eq_of_val_sub_lt v (x := (a : K)) (y := 1) (by simpa using h1)
  have ha_ne : (a : K) ≠ 0 := by
    intro h0; rw [h0, v.map_zero] at ha_v1; exact zero_ne_one ha_v1
  let wU : Kˣ := Units.mk0 (a : K) ha_ne
  have hw_mem : wU ∈ higherPrincipalUnits v γ hγ1 := by
    rw [mem_higherPrincipalUnits_iff]; exact ha_sub_lt
  let w : higherPrincipalUnits v γ hγ1 := ⟨wU, hw_mem⟩
  have hw_pow : (w : Kˣ) ^ p = (u : Kˣ) := by
    apply Units.ext
    change (a : K) ^ p = ((u : Kˣ) : K)
    have hr : a ^ p = u₀ := sub_eq_zero.mp (by simpa [f, Polynomial.IsRoot] using ha_root)
    exact congrArg (fun z : ValRing v => (z : K)) hr
  refine ⟨w, hw_pow, fun w' hw' => ?_⟩
  have hle_p : higherPrincipalUnits v γ hγ1 ≤ higherPrincipalUnitsLevel v p 1 :=
    higherPrincipalUnits_mono v hγ1 (powValUnit_le_one v p 1)
      (show (γ : Γ₀) ≤ (powValUnit v p 1 : Γ₀) by simpa [pow_one] using hγp)
  let d : higherPrincipalUnitsLevel v p 1 :=
    ⟨(w' : Kˣ) * (w : Kˣ)⁻¹, hle_p ((higherPrincipalUnits v γ hγ1).mul_mem w'.2
      ((higherPrincipalUnits v γ hγ1).inv_mem w.2))⟩
  have hd : d ^ p = 1 := by
    apply Subtype.ext
    change ((w' : Kˣ) * (w : Kˣ)⁻¹) ^ p = 1
    rw [mul_pow, inv_pow, hw', hw_pow, mul_inv_cancel]
  have hd1 : d = 1 := higherPrincipalUnits_p_torsionFree v p hp.ne_zero hd
  have hww' : (w' : Kˣ) * (w : Kˣ)⁻¹ = 1 := congrArg Subtype.val hd1
  exact Subtype.ext (mul_inv_eq_one.mp hww')

/-- **Inductive `p^r`-th Root Step:**
For every `r : ℕ`, every `γ ≤ v (p : K)`, and every `u ∈ U_{γ * v(p)^r}`, there exists a unique
`w ∈ U_γ` with `w ^ (p ^ r) = u`. -/
theorem higherPrincipalUnits_prime_pow_unique_root (r : ℕ) (γ : ValGroup Γ₀)
    (hγp : (γ : Γ₀) ≤ v (p : K))
    (u : higherPrincipalUnits v (γ * powValUnit v p r)
      (by
        change (γ : Γ₀) * v ((p : K) ^ r) ≤ 1
        exact mul_le_one' (hγp.trans (val_prime_lt_one v p).le) (val_prime_pow_le_one v p r))) :
    ∃! w : higherPrincipalUnits v γ (hγp.trans (val_prime_lt_one v p).le),
      (w : Kˣ) ^ (p ^ r) = (u : Kˣ) := by
  have hp : p.Prime := Fact.out
  have hγ1 : (γ : Γ₀) ≤ 1 := hγp.trans (val_prime_lt_one v p).le
  induction r with
  | zero =>
    have hmem : (u : Kˣ) ∈ higherPrincipalUnits v γ hγ1 := by
      rw [mem_higherPrincipalUnits_iff]
      have h := (mem_higherPrincipalUnits_iff v (γ * powValUnit v p 0) _ (u : Kˣ)).mp u.2
      simpa using h
    refine ⟨⟨(u : Kˣ), hmem⟩, by simp, fun w' hw' => ?_⟩
    exact Subtype.ext (by simpa using hw')
  | succ r ih =>
    have hγr_le_p : ((γ * powValUnit v p r : ValGroup Γ₀) : Γ₀) ≤ v (p : K) := by
      change (γ : Γ₀) * v ((p : K) ^ r) ≤ v (p : K)
      calc (γ : Γ₀) * v ((p : K) ^ r)
          ≤ (γ : Γ₀) * 1 := mul_le_mul_of_nonneg_left (val_prime_pow_le_one v p r) zero_le
        _ = (γ : Γ₀) := mul_one _
        _ ≤ v (p : K) := hγp
    have hstep_mem : (u : Kˣ) ∈ higherPrincipalUnits v
        ((γ * powValUnit v p r) * powValUnit v p 1)
        (by
          change ((γ * powValUnit v p r : ValGroup Γ₀) : Γ₀) * v ((p : K) ^ 1) ≤ 1
          rw [pow_one]
          exact mul_le_one' (hγr_le_p.trans (val_prime_lt_one v p).le) (val_prime_lt_one v p).le) := by
      rw [mem_higherPrincipalUnits_iff]
      have h := (mem_higherPrincipalUnits_iff v (γ * powValUnit v p (r + 1)) _ (u : Kˣ)).mp u.2
      simpa [powValUnit_add, mul_assoc] using h
    obtain ⟨u₁, hu₁_pow, _⟩ :=
      higherPrincipalUnits_prime_unique_root v p (γ * powValUnit v p r) hγr_le_p ⟨(u : Kˣ), hstep_mem⟩
    obtain ⟨w, hw_pow, _⟩ := ih u₁
    have hw_full : (w : Kˣ) ^ (p ^ (r + 1)) = (u : Kˣ) := by
      rw [pow_succ, pow_mul, hw_pow, hu₁_pow]
    refine ⟨w, hw_full, fun w' hw' => ?_⟩
    have hle_p : higherPrincipalUnits v γ hγ1 ≤ higherPrincipalUnitsLevel v p 1 :=
      higherPrincipalUnits_mono v hγ1 (powValUnit_le_one v p 1)
        (show (γ : Γ₀) ≤ (powValUnit v p 1 : Γ₀) by simpa [pow_one] using hγp)
    let d : higherPrincipalUnitsLevel v p 1 :=
      ⟨(w' : Kˣ) * (w : Kˣ)⁻¹, hle_p ((higherPrincipalUnits v γ hγ1).mul_mem w'.2
        ((higherPrincipalUnits v γ hγ1).inv_mem w.2))⟩
    have hd : d ^ (p ^ (r + 1)) = 1 := by
      apply Subtype.ext
      change ((w' : Kˣ) * (w : Kˣ)⁻¹) ^ (p ^ (r + 1)) = 1
      rw [mul_pow, inv_pow, hw', hw_full, mul_inv_cancel]
    have hd1 : d = 1 := higherPrincipalUnits_p_torsionFree v p (pow_ne_zero _ hp.ne_zero) hd
    exact Subtype.ext (mul_inv_eq_one.mp (congrArg Subtype.val hd1))

/-- **Sharp `n`-th Power Lifting Threshold `sharpPowLevel p n`:**
`0` if `¬ p ∣ n`, and `n.factorization p + 1` if `p ∣ n`.
Strictly sharper than `2 * n.factorization p` whenever `n.factorization p ≥ 2`, and exact in `ℚ_2`
for all powers `2^r`. -/
def sharpPowLevel (p n : ℕ) : ℕ :=
  if p ∣ n then n.factorization p + 1 else 0

theorem sharpPowLevel_le_two_mul_factorization {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    sharpPowLevel p n ≤ 2 * n.factorization p := by
  unfold sharpPowLevel
  split_ifs with hdvd
  · have hpos : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn).mp hdvd
    omega
  · omega

/-- **Sharp $n$-th Root Existence (with Uniqueness in `U_{v(p)}` / `U_1`):**
For every `n ≠ 0` and every `u ∈ U_{v(p)^{sharpPowLevel p n}}`, there exists `w ∈ Kˣ` with
`w ^ n = u` (and `w ∈ U_{v(p)}` uniquely when `p ∣ n`, or `w ∈ U_1` uniquely when `¬ p ∣ n`). -/
theorem exists_pow_eq_of_mem_sharpThreshold {n : ℕ} (hn : n ≠ 0)
    {u : Kˣ} (hu : u ∈ higherPrincipalUnitsLevel v p (sharpPowLevel p n)) :
    ∃ w : Kˣ, w ^ n = u ∧
      (p ∣ n → w ∈ higherPrincipalUnitsLevel v p 1) ∧
      (¬ p ∣ n → w ∈ principalUnits v) := by
  have hp : p.Prime := Fact.out
  by_cases hdvd : p ∣ n
  · set r : ℕ := n.factorization p
    set m : ℕ := n / p ^ r
    have hsplit : p ^ r * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn
    have hsharp : sharpPowLevel p n = r + 1 := by simp [sharpPowLevel, hdvd, r]
    have hu' : u ∈ higherPrincipalUnitsLevel v p (r + 1) := hsharp ▸ hu
    -- Step 1: extract m-th root u₁ ∈ U_{v(p)^{r+1}}
    obtain ⟨u₁, hu₁_pow, _⟩ :=
      higherPrincipalUnits_coprime_unique_root v p hndvd
        (powValUnit v p (r + 1)) (powValUnit_le_one v p (r + 1)) ⟨u, hu'⟩
    -- Step 2: extract p^r-th root w ∈ U_{v(p)}
    have hu₁_mem : (u₁ : Kˣ) ∈ higherPrincipalUnits v (powValUnit v p 1 * powValUnit v p r)
        (by
          change (powValUnit v p 1 : Γ₀) * v ((p : K) ^ r) ≤ 1
          exact mul_le_one' (powValUnit_le_one v p 1) (val_prime_pow_le_one v p r)) := by
      rw [mem_higherPrincipalUnits_iff]
      have h := (mem_higherPrincipalUnits_iff v (powValUnit v p (r + 1)) _ (u₁ : Kˣ)).mp u₁.2
      have hpow : (powValUnit v p (r + 1) : Γ₀) = (powValUnit v p 1 * powValUnit v p r : ValGroup Γ₀) := by
        simp [pow_succ', v.map_mul]
      exact hpow ▸ h
    obtain ⟨w, hw_pow, _⟩ :=
      higherPrincipalUnits_prime_pow_unique_root v p r (powValUnit v p 1)
        (by simp) ⟨(u₁ : Kˣ), hu₁_mem⟩
    refine ⟨(w : Kˣ), ?_, fun _ => w.2, fun h => (h hdvd).elim⟩
    rw [← hsplit, pow_mul, hw_pow]
    exact congrArg Subtype.val hu₁_pow
  · have hsharp : sharpPowLevel p n = 0 := by simp [sharpPowLevel, hdvd]
    have hu' : u ∈ higherPrincipalUnitsLevel v p 0 := hsharp ▸ hu
    obtain ⟨w, hw_pow, _⟩ :=
      higherPrincipalUnits_coprime_unique_root v p hdvd
        (powValUnit v p 0) (powValUnit_le_one v p 0) ⟨u, hu'⟩
    refine ⟨(w : Kˣ), congrArg Subtype.val hw_pow, fun h => (hdvd h).elim, fun _ => ?_⟩
    exact higherPrincipalUnits_le_principalUnits v _ _ w.2

/-- **Sharp Threshold Subgroup Containment:**
For every `n ≠ 0`, `U_{v(p)^{sharpPowLevel p n}} ≤ powSubgroup Kˣ n`. -/
theorem sharpThreshold_le_powSubgroup {n : ℕ} (hn : n ≠ 0) :
    higherPrincipalUnitsLevel v p (sharpPowLevel p n) ≤ powSubgroup Kˣ n := fun u hu => by
  obtain ⟨w, hw, _, _⟩ := exists_pow_eq_of_mem_sharpThreshold v p hn hu
  exact ⟨w, hw⟩

/-- **Corollary at level `2 * v_p(n)`:**
For every `n ≠ 0`, `U_{v(p)^{2 * n.factorization p}} ≤ powSubgroup Kˣ n`. -/
theorem two_mul_factorization_le_powSubgroup {n : ℕ} (hn : n ≠ 0) :
    higherPrincipalUnitsLevel v p (2 * n.factorization p) ≤ powSubgroup Kˣ n :=
  (higherPrincipalUnitsLevel_antitone v p
    (sharpPowLevel_le_two_mul_factorization (Fact.out : p.Prime) hn)).trans
    (sharpThreshold_le_powSubgroup v p hn)

/-- **Mixed-Characteristic AKE Power Criterion:**
For every `n ≠ 0` and every level `m ≥ sharpPowLevel p n`, `x ∈ Kˣ` is an `n`-th power iff its
image `rvLevelMk v p m x ∈ RVLevel v p m` is an `n`-th power. -/
theorem vf_isPow_iff_rvLevel_isPow {n m : ℕ} (hn : n ≠ 0) (hm : sharpPowLevel p n ≤ m) (x : Kˣ) :
    (∃ y : Kˣ, y ^ n = x) ↔ (∃ q : RVLevel v p m, q ^ n = rvLevelMk v p m x) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨rvLevelMk v p m y, (map_pow (rvLevelMk v p m) y n).symm⟩
  · rintro ⟨q, hq⟩
    obtain ⟨y, rfl⟩ := higherRVMk_surjective v (powValUnit v p m) (powValUnit_le_one v p m) q
    change (rvLevelMk v p m y) ^ n = rvLevelMk v p m x at hq
    have hmem : x * (y ^ n)⁻¹ ∈ higherPrincipalUnitsLevel v p m := by
      rw [← QuotientGroup.eq_one_iff]
      change rvLevelMk v p m (x * (y ^ n)⁻¹) = 1
      rw [map_mul, map_inv, map_pow, hq, mul_inv_cancel]
    have hpow : x * (y ^ n)⁻¹ ∈ powSubgroup Kˣ n :=
      sharpThreshold_le_powSubgroup v p hn (higherPrincipalUnitsLevel_antitone v p hm hmem)
    rcases hpow with ⟨w, hw⟩
    change w ^ n = x * (y ^ n)⁻¹ at hw
    refine ⟨y * w, ?_⟩
    rw [mul_pow, hw, mul_comm x, ← mul_assoc, mul_inv_cancel, one_mul]

/-- **Mixed-Characteristic AKE Power-Quotient Isomorphism (`vfModPowEquivRVLevelModPow`):**
For EVERY `n ≥ 1` and EVERY `m ≥ sharpPowLevel p n` (including `m = 2 * n.factorization p`),
`Kˣ / (Kˣ)^n ≃* RVLevel v p m / (RVLevel v p m)^n`. -/
noncomputable def vfModPowEquivRVLevelModPow {n m : ℕ} (hn : 1 ≤ n) (hm : sharpPowLevel p n ≤ m) :
    Kˣ ⧸ powSubgroup Kˣ n ≃* RVLevel v p m ⧸ powSubgroup (RVLevel v p m) n := by
  let f : Kˣ →* RVLevel v p m ⧸ powSubgroup (RVLevel v p m) n :=
    (QuotientGroup.mk' (powSubgroup (RVLevel v p m) n)).comp (rvLevelMk v p m)
  have hsurj : Function.Surjective f :=
    (QuotientGroup.mk'_surjective _).comp
      (higherRVMk_surjective v (powValUnit v p m) (powValUnit_le_one v p m))
  have hker : f.ker = powSubgroup Kˣ n := by
    ext x
    simp only [MonoidHom.mem_ker, f, MonoidHom.coe_comp, Function.comp_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_powSubgroup]
    exact (vf_isPow_iff_rvLevel_isPow v p (by omega) hm x).symm
  exact (QuotientGroup.quotientMulEquivOfEq hker).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)

/-- Corollary of `vfModPowEquivRVLevelModPow` at level `m = 2 * n.factorization p`. -/
noncomputable def vfModPowEquivRVLevelModPow_two_mul {n : ℕ} (hn : 1 ≤ n) :
    Kˣ ⧸ powSubgroup Kˣ n ≃*
      RVLevel v p (2 * n.factorization p) ⧸ powSubgroup (RVLevel v p (2 * n.factorization p)) n :=
  vfModPowEquivRVLevelModPow v p hn
    (sharpPowLevel_le_two_mul_factorization (Fact.out : p.Prime) (by omega))

end HenselianRootLifting

end SharpRootLifting

/-! ## Section 5: Finitely Ramified Structure & Finite-Index Transfer -/

section FinitelyRamified

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)

/-- **Finitely Ramified Mixed-Characteristic `(0, p)` Condition:**
The interval `[v (p : K), 1]` in the value group `Γ = ValGroup Γ₀` is finite. -/
def IsFinitelyRamified (p : ℕ) : Prop :=
  Set.Finite { γ : ValGroup Γ₀ | v (p : K) ≤ (γ : Γ₀) ∧ (γ : Γ₀) ≤ 1 }

section UniformizerAndResRingFiniteness

variable [CharZero K] (p : ℕ) [Fact p.Prime] [CharP (ResField v) p]

/-- **Uniformizer Value & Ramification Index under `IsFinitelyRamified v p`:**
There exists a unique maximal `γ₀ : ValGroup Γ₀` with `(γ₀ : Γ₀) < 1`, and a unique ramification
index `e ≥ 1` such that `(γ₀ : Γ₀) ^ e = v (p : K)`. -/
theorem exists_uniformizer_val_of_isFinitelyRamified (hfin : IsFinitelyRamified v p) :
    (∃! γ₀ : ValGroup Γ₀, (γ₀ : Γ₀) < 1 ∧ ∀ γ : ValGroup Γ₀, (γ : Γ₀) < 1 → γ ≤ γ₀) ∧
    ∀ γ₀ : ValGroup Γ₀, ((γ₀ : Γ₀) < 1 ∧ ∀ γ : ValGroup Γ₀, (γ : Γ₀) < 1 → γ ≤ γ₀) →
      ∃! e : ℕ, 1 ≤ e ∧ (γ₀ : Γ₀) ^ e = v (p : K) := by
  let S : Set (ValGroup Γ₀) := { γ : ValGroup Γ₀ | v (p : K) ≤ (γ : Γ₀) ∧ (γ : Γ₀) < 1 }
  have hS_sub : S ⊆ { γ : ValGroup Γ₀ | v (p : K) ≤ (γ : Γ₀) ∧ (γ : Γ₀) ≤ 1 } :=
    fun _ h => ⟨h.1, h.2.le⟩
  have hS_fin : S.Finite := hfin.subset hS_sub
  let Sfin : Finset (ValGroup Γ₀) := hS_fin.toFinset
  have hp1_mem : powValUnit v p 1 ∈ Sfin := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨by simp, by simpa using val_prime_lt_one v p⟩
  have hS_ne : Sfin.Nonempty := ⟨powValUnit v p 1, hp1_mem⟩
  let γ₀ : ValGroup Γ₀ := Sfin.max' hS_ne
  have hγ₀_mem : γ₀ ∈ S := (Set.Finite.mem_toFinset hS_fin).mp (Finset.max'_mem Sfin hS_ne)
  have hγ₀_max : ∀ γ : ValGroup Γ₀, (γ : Γ₀) < 1 → γ ≤ γ₀ := by
    intro γ hγ
    by_cases hle : v (p : K) ≤ (γ : Γ₀)
    · exact Finset.le_max' Sfin γ ((Set.Finite.mem_toFinset hS_fin).mpr ⟨hle, hγ⟩)
    · push Not at hle
      exact show (γ : Γ₀) ≤ (γ₀ : Γ₀) from le_trans hle.le hγ₀_mem.1
  constructor
  · refine ⟨γ₀, ⟨hγ₀_mem.2, hγ₀_max⟩, ?_⟩
    rintro γ₁ ⟨hγ₁_lt, hγ₁_max⟩
    exact le_antisymm (hγ₀_max γ₁ hγ₁_lt) (hγ₁_max γ₀ hγ₀_mem.2)
  · intro g₀ ⟨hg₀_lt, hg₀_max⟩
    -- Powers g₀ ^ k are strictly decreasing in k
    have hg₀_strictAnti : StrictAnti (fun k : ℕ => g₀ ^ k) := by
      refine strictAnti_nat_of_succ_lt fun k => ?_
      change ((g₀ ^ (k + 1) : ValGroup Γ₀) : Γ₀) < ((g₀ ^ k : ValGroup Γ₀) : Γ₀)
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, pow_succ]
      simpa [mul_one] using mul_lt_mul_of_pos_left hg₀_lt (pow_pos (valGroup_pos g₀) k)
    -- Some power g₀ ^ k drops to ≤ powValUnit v p 1
    have hex : ∃ k : ℕ, g₀ ^ k ≤ powValUnit v p 1 := by
      by_contra hno
      push Not at hno
      have himg : Set.range (fun k : ℕ => g₀ ^ k) ⊆
          { γ : ValGroup Γ₀ | v (p : K) ≤ (γ : Γ₀) ∧ (γ : Γ₀) ≤ 1 } := by
        rintro _ ⟨k, rfl⟩
        refine ⟨?_, ?_⟩
        · have hk : (powValUnit v p 1 : Γ₀) ≤ ((g₀ ^ k : ValGroup Γ₀) : Γ₀) := (hno k).le
          simpa [pow_one] using hk
        · change (g₀ : Γ₀) ^ k ≤ 1
          exact pow_le_one' hg₀_lt.le k
      have hinf : (Set.range (fun k : ℕ => g₀ ^ k)).Infinite :=
        Set.infinite_range_of_injective hg₀_strictAnti.injective
      exact hinf (hfin.subset himg)
    classical
    let e : ℕ := Nat.find hex
    have he_spec : g₀ ^ e ≤ powValUnit v p 1 := Nat.find_spec hex
    have he_pos : 1 ≤ e := by
      by_contra h0
      have he0 : e = 0 := by omega
      rw [he0, pow_zero] at he_spec
      have h1 : (1 : Γ₀) ≤ (powValUnit v p 1 : Γ₀) := he_spec
      rw [powValUnit_one_coe] at h1
      exact not_lt_of_ge h1 (val_prime_lt_one v p)
    have hprev : powValUnit v p 1 < g₀ ^ (e - 1) :=
      not_le.mp (Nat.find_min hex (by omega))
    have he_eq : g₀ ^ e = powValUnit v p 1 := by
      refine le_antisymm he_spec ?_
      by_contra hlt
      push Not at hlt
      let δ : ValGroup Γ₀ := powValUnit v p 1 * (g₀ ^ (e - 1))⁻¹
      have hδ_lt1 : (δ : Γ₀) < 1 := by
        have h : δ < 1 := by
          calc powValUnit v p 1 * (g₀ ^ (e - 1))⁻¹
              = (g₀ ^ (e - 1))⁻¹ * powValUnit v p 1 := mul_comm _ _
            _ < (g₀ ^ (e - 1))⁻¹ * g₀ ^ (e - 1) := mul_lt_mul_right hprev _
            _ = 1 := inv_mul_cancel _
        exact h
      have hg₀_lt_δ : g₀ < δ := by
        have h1 : g₀ * g₀ ^ (e - 1) < powValUnit v p 1 := by
          rwa [← pow_succ', Nat.sub_add_cancel he_pos]
        exact lt_mul_inv_iff_mul_lt.mpr h1
      exact not_le_of_gt hg₀_lt_δ (hg₀_max δ hδ_lt1)
    have he_coe : (g₀ : Γ₀) ^ e = v (p : K) := by
      have h := congrArg (fun u : ValGroup Γ₀ => (u : Γ₀)) he_eq
      simpa using h
    refine ⟨e, ⟨he_pos, he_coe⟩, ?_⟩
    rintro e' ⟨_, he'_coe⟩
    have he'_eq : g₀ ^ e' = g₀ ^ e := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, he'_coe, he_coe]
    exact hg₀_strictAnti.injective he'_eq

/-- **Finiteness of `ResRingLevel v p m` under Finite Ramification & Finite Residue Field:**
Under `IsFinitelyRamified v p`, surjective `v`, and `Finite (ResField v)`, the level-`m` residue
ring `ResRingLevel v p m = 𝒪 / p^m 𝔪` is `Finite` for every `m : ℕ`. -/
theorem finite_resRingLevel_of_isFinitelyRamified_finite_resField
    (hfin : IsFinitelyRamified v p)
    (hv : Function.Surjective v)
    [Finite (ResField v)] (m : ℕ) :
    Finite (ResRingLevel v p m) := by
  obtain ⟨⟨γ₀, ⟨hγ₀_lt, hγ₀_max⟩, _⟩, hex_e⟩ :=
    exists_uniformizer_val_of_isFinitelyRamified v p hfin
  obtain ⟨e, ⟨_, he_coe⟩, _⟩ := hex_e γ₀ ⟨hγ₀_lt, hγ₀_max⟩
  -- Induction on k: Finite (ResRing v (γ₀ ^ k))
  have hstep : ∀ k : ℕ, Finite (ResRing v (γ₀ ^ k)) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      exact Finite.of_equiv (ResField v) (resRingOneEquivResField v).toEquiv.symm
    | succ k ih =>
      -- Pick π ∈ K with v π = γ₀ ^ (k + 1)
      obtain ⟨π, hπ⟩ := hv ((γ₀ ^ (k + 1) : ValGroup Γ₀) : Γ₀)
      have hπ_le : v π ≤ 1 := by
        rw [hπ, Units.val_pow_eq_pow_val]
        exact pow_le_one' hγ₀_lt.le (k + 1)
      have hπ_pos : 0 < v π := by
        rw [hπ]
        exact valGroup_pos (γ₀ ^ (k + 1))
      have hπ_ne : π ≠ 0 := by
        intro h0; rw [h0, v.map_zero] at hπ_pos; exact lt_irrefl 0 hπ_pos
      let πO : ValRing v := ⟨π, hπ_le⟩
      -- Key maximality property: v x < γ₀ ^ k → v x ≤ γ₀ ^ (k + 1)
      have hlt_imp_le : ∀ x : K, v x < ((γ₀ ^ k : ValGroup Γ₀) : Γ₀) →
          v x ≤ ((γ₀ ^ (k + 1) : ValGroup Γ₀) : Γ₀) := by
        intro x hx
        rcases eq_or_ne x 0 with rfl | hx0
        · rw [v.map_zero]; exact zero_le
        · let δ : ValGroup Γ₀ := Units.mk0 (v x) (v.ne_zero_iff.mpr hx0)
          have hδ_lt : δ < γ₀ ^ k := hx
          have hquot_lt : ((δ * (γ₀ ^ k)⁻¹ : ValGroup Γ₀) : Γ₀) < 1 := by
            have h : δ * (γ₀ ^ k)⁻¹ < 1 := by
              calc δ * (γ₀ ^ k)⁻¹ = (γ₀ ^ k)⁻¹ * δ := mul_comm _ _
                _ < (γ₀ ^ k)⁻¹ * γ₀ ^ k := mul_lt_mul_right hδ_lt _
                _ = 1 := inv_mul_cancel _
            exact h
          have hle : δ * (γ₀ ^ k)⁻¹ ≤ γ₀ := hγ₀_max (δ * (γ₀ ^ k)⁻¹) hquot_lt
          have hle' : δ ≤ γ₀ ^ (k + 1) := by
            rw [pow_succ']
            exact mul_inv_le_iff_le_mul.mp hle
          exact hle'
      -- Explicit surjection (ResRing v (γ₀ ^ k)) × ResField v → ResRing v (γ₀ ^ (k + 1))
      let sK : ResRing v (γ₀ ^ k) → ValRing v :=
        Function.surjInv Ideal.Quotient.mk_surjective
      let sR : ResField v → ValRing v :=
        Function.surjInv (resMap_surjective v)
      let φ : ResRing v (γ₀ ^ k) × ResField v → ResRing v (γ₀ ^ (k + 1)) :=
        fun p => resRingMk v (γ₀ ^ (k + 1)) (sK p.1 + πO * sR p.2)
      have hsurj : Function.Surjective φ := by
        intro q
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        let q₀ : ResRing v (γ₀ ^ k) := resRingMk v (γ₀ ^ k) x
        let a₀ : ValRing v := sK q₀
        have ha₀ : resRingMk v (γ₀ ^ k) a₀ = q₀ :=
          Function.surjInv_eq Ideal.Quotient.mk_surjective q₀
        have hdiff_mem : x - a₀ ∈ openValIdeal v (γ₀ ^ k) := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ha₀, sub_self]
        have hdiff_le : v ((x : K) - (a₀ : K)) ≤ v π := by
          rw [hπ]
          exact hlt_imp_le ((x : K) - (a₀ : K)) hdiff_mem
        have hu_le : v (((x : K) - (a₀ : K)) / π) ≤ 1 := by
          rw [map_div₀, div_le_one₀ hπ_pos]
          exact hdiff_le
        let u : ValRing v := ⟨((x : K) - (a₀ : K)) / π, hu_le⟩
        let r : ResField v := resMap v u
        let b : ValRing v := sR r
        have hb : resMap v b = resMap v u :=
          Function.surjInv_eq (resMap_surjective v) r
        have hbu_lt : v ((b : K) - (u : K)) < 1 := by
          have h0 : resMap v (b - u) = 0 := by rw [(resMap v).map_sub, hb, sub_self]
          exact (resMap_eq_zero_iff v (b - u)).mp h0
        refine ⟨(q₀, r), ?_⟩
        change resRingMk v (γ₀ ^ (k + 1)) (a₀ + πO * b) = resRingMk v (γ₀ ^ (k + 1)) x
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, mem_openValIdeal_iff]
        have hEq : ((a₀ + πO * b - x : ValRing v) : K) = π * ((b : K) - (u : K)) := by
          change (a₀ : K) + π * (b : K) - (x : K) = π * ((b : K) - ((x : K) - (a₀ : K)) / π)
          field_simp [hπ_ne]
          ring
        rw [hEq, v.map_mul, ← hπ]
        simpa [mul_one] using mul_lt_mul_of_pos_left hbu_lt hπ_pos
      have := ih
      exact Finite.of_surjective φ hsurj
  -- Specialize to k = e * m, where γ₀ ^ (e * m) = powValUnit v p m
  have hpow_eq : γ₀ ^ (e * m) = powValUnit v p m := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, pow_mul, he_coe, coe_powValUnit, map_pow]
  rw [ResRingLevel, ← hpow_eq]
  exact hstep (e * m)

end UniformizerAndResRingFiniteness

section FiniteIndexTransfer

variable (γ : ValGroup Γ₀) (hγ : (γ : Γ₀) ≤ 1)

/-- Induced homomorphism `(ResRing v γ)ˣ / ((ResRing v γ)ˣ)^n →* HigherRV v γ hγ / (HigherRV v γ hγ)^n`. -/
noncomputable def resRingUnitsModPowToHigherRVModPow (n : ℕ) :
    (ResRing v γ)ˣ ⧸ powSubgroup (ResRing v γ)ˣ n →*
      HigherRV v γ hγ ⧸ powSubgroup (HigherRV v γ hγ) n :=
  QuotientGroup.map (powSubgroup (ResRing v γ)ˣ n) (powSubgroup (HigherRV v γ hγ) n)
    (higherRVOfResRingUnits v γ hγ)
    (by
      rintro _ ⟨u, rfl⟩
      exact ⟨higherRVOfResRingUnits v γ hγ u, (map_pow (higherRVOfResRingUnits v γ hγ) u n).symm⟩)

/-- Induced homomorphism `HigherRV v γ hγ / (HigherRV v γ hγ)^n →* ValGroup Γ₀ / (ValGroup Γ₀)^n`. -/
noncomputable def higherRVModPowToValModPow (n : ℕ) :
    HigherRV v γ hγ ⧸ powSubgroup (HigherRV v γ hγ) n →*
      ValGroup Γ₀ ⧸ powSubgroup (ValGroup Γ₀) n :=
  QuotientGroup.map (powSubgroup (HigherRV v γ hγ) n) (powSubgroup (ValGroup Γ₀) n)
    (valOfHigherRV v γ hγ)
    (by
      rintro _ ⟨r, rfl⟩
      exact ⟨valOfHigherRV v γ hγ r, (map_pow (valOfHigherRV v γ hγ) r n).symm⟩)

theorem higherRVModPowToValModPow_surjective (hv : Function.Surjective v) (n : ℕ) :
    Function.Surjective (higherRVModPowToValModPow v γ hγ n) := by
  intro q
  obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨r, hr⟩ := valOfHigherRV_surjective v γ hγ hv δ
  refine ⟨QuotientGroup.mk r, ?_⟩
  change (QuotientGroup.mk (valOfHigherRV v γ hγ r) :
    ValGroup Γ₀ ⧸ powSubgroup (ValGroup Γ₀) n) = QuotientGroup.mk δ
  rw [hr]

/-- Exactness of the `n`-th power sequence
`(ResRing v γ)ˣ / ((ResRing v γ)ˣ)^n → HigherRV v γ hγ / (HigherRV v γ hγ)^n → Γ / Γ^n → 1`. -/
theorem exact_resRingUnitsModPow_higherRVModPow_valModPow (hv : Function.Surjective v) (n : ℕ) :
    (higherRVModPowToValModPow v γ hγ n).ker =
      (resRingUnitsModPowToHigherRVModPow v γ hγ n).range := by
  have hshort := higherRV_short_exact v γ hγ hv
  ext q
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MonoidHom.mem_ker]
  constructor
  · intro hker
    have hmem : valOfHigherRV v γ hγ r ∈ powSubgroup (ValGroup Γ₀) n :=
      (QuotientGroup.eq_one_iff (valOfHigherRV v γ hγ r)).mp hker
    rcases hmem with ⟨δ, hδ⟩
    change δ ^ n = valOfHigherRV v γ hγ r at hδ
    obtain ⟨r₁, hr₁⟩ := hshort.2.1 δ
    have hval1 : valOfHigherRV v γ hγ (r * (r₁ ^ n)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_pow, hr₁, hδ, mul_inv_cancel]
    have hker1 : r * (r₁ ^ n)⁻¹ ∈ (valOfHigherRV v γ hγ).ker := hval1
    rw [← hshort.2.2] at hker1
    rcases hker1 with ⟨u, hu⟩
    refine ⟨QuotientGroup.mk u, ?_⟩
    change (QuotientGroup.mk (higherRVOfResRingUnits v γ hγ u) :
      HigherRV v γ hγ ⧸ powSubgroup (HigherRV v γ hγ) n) = QuotientGroup.mk r
    rw [QuotientGroup.eq, hu]
    have hEq : (r * (r₁ ^ n)⁻¹)⁻¹ * r = r₁ ^ n := by
      obtain ⟨a, rfl⟩ := higherRVMk_surjective v γ hγ r
      obtain ⟨b, rfl⟩ := higherRVMk_surjective v γ hγ r₁
      rw [← map_pow, ← map_inv, ← map_mul, ← map_inv, ← map_mul]
      congr 1
      group
    exact ⟨r₁, hEq.symm⟩
  · rintro ⟨u', hu'⟩
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective u'
    have hEq : (QuotientGroup.mk (higherRVOfResRingUnits v γ hγ u) :
        HigherRV v γ hγ ⧸ powSubgroup (HigherRV v γ hγ) n) = QuotientGroup.mk r := hu'
    rw [← hEq]
    change (QuotientGroup.mk (valOfHigherRV v γ hγ (higherRVOfResRingUnits v γ hγ u)) :
      ValGroup Γ₀ ⧸ powSubgroup (ValGroup Γ₀) n) = 1
    rw [valOfHigherRV_higherRVOfResRingUnits]
    rfl

/-- Finite-index transfer from `(ResRing v γ)ˣ / ((ResRing v γ)ˣ)^n` and `Γ / Γ^n` to
`HigherRV v γ hγ / (HigherRV v γ hγ)^n`. -/
theorem finite_higherRVModPow_of_finite_res_and_val (hv : Function.Surjective v) (n : ℕ)
    (hres : Finite ((ResRing v γ)ˣ ⧸ powSubgroup (ResRing v γ)ˣ n))
    (hval : Finite (ValGroup Γ₀ ⧸ powSubgroup (ValGroup Γ₀) n)) :
    Finite (HigherRV v γ hγ ⧸ powSubgroup (HigherRV v γ hγ) n) := by
  let f := resRingUnitsModPowToHigherRVModPow v γ hγ n
  let g := higherRVModPowToValModPow v γ hγ n
  choose s hs using higherRVModPowToValModPow_surjective v γ hγ hv n
  let φ : ((ResRing v γ)ˣ ⧸ powSubgroup (ResRing v γ)ˣ n) ×
      (ValGroup Γ₀ ⧸ powSubgroup (ValGroup Γ₀) n) →
      HigherRV v γ hγ ⧸ powSubgroup (HigherRV v γ hγ) n :=
    fun p => f p.1 * s p.2
  have hsurj : Function.Surjective φ := by
    intro r
    have hker : r * (s (g r))⁻¹ ∈ g.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs (g r), mul_inv_cancel]
    rw [exact_resRingUnitsModPow_higherRVModPow_valModPow v γ hγ hv n] at hker
    rcases hker with ⟨u, hu⟩
    refine ⟨(u, g r), ?_⟩
    change f u * s (g r) = r
    rw [hu, inv_mul_cancel_right]
  have := hres
  have := hval
  exact Finite.of_surjective φ hsurj

/-- **Finiteness of `RVLevel v p m / (RVLevel v p m)^n`:**
Under `IsFinitelyRamified v p`, surjective `v`, `Finite (ResField v)`, and
`Finite (ValGroup Γ₀ ⧸ powSubgroup (ValGroup Γ₀) n)`, `RVLevel v p m ⧸ powSubgroup _ n` is
`Finite` for every level `m` and every `n`. -/
theorem finite_rvLevelModPow [CharZero K] (p : ℕ) [Fact p.Prime] [CharP (ResField v) p]
    (hv : Function.Surjective v)
    (hfin : IsFinitelyRamified v p)
    [Finite (ResField v)]
    (m n : ℕ)
    (hval : Finite (ValGroup Γ₀ ⧸ powSubgroup (ValGroup Γ₀) n)) :
    Finite (RVLevel v p m ⧸ powSubgroup (RVLevel v p m) n) := by
  have : Finite (ResRingLevel v p m) :=
    finite_resRingLevel_of_isFinitelyRamified_finite_resField v p hfin hv m
  have : Finite (ResRingLevel v p m)ˣ :=
    Finite.of_injective (fun u : (ResRingLevel v p m)ˣ => (u : ResRingLevel v p m))
      Units.val_injective
  have hres : Finite ((ResRingLevel v p m)ˣ ⧸ powSubgroup (ResRingLevel v p m)ˣ n) :=
    Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
  exact finite_higherRVModPow_of_finite_res_and_val v
    (powValUnit v p m) (powValUnit_le_one v p m) hv n hres hval

/-- **Mixed-Characteristic Finite-Index Power-Quotient Theorem (`finite_vfModPow_of_isFinitelyRamified_finite_resField`):**
In a finitely ramified mixed-characteristic `(0, p)` Henselian valued field `(K, v)` with
surjective `v`, finite residue field `ResField v`, and finite value group power quotient
`Γ / Γ^n`, `Kˣ / (Kˣ)^n` is `Finite` for every `n ≥ 1`! -/
theorem finite_vfModPow_of_isFinitelyRamified_finite_resField
    [CharZero K] (p : ℕ) [Fact p.Prime] [CharP (ResField v) p]
    [HenselianLocalRing (ValRing v)]
    (hv : Function.Surjective v)
    (hfin : IsFinitelyRamified v p)
    [Finite (ResField v)]
    {n : ℕ} (hn : 1 ≤ n)
    (hval : Finite (ValGroup Γ₀ ⧸ powSubgroup (ValGroup Γ₀) n)) :
    Finite (Kˣ ⧸ powSubgroup Kˣ n) := by
  have : Finite (RVLevel v p (sharpPowLevel p n) ⧸
      powSubgroup (RVLevel v p (sharpPowLevel p n)) n) :=
    finite_rvLevelModPow v p hv hfin (sharpPowLevel p n) n hval
  exact Finite.of_equiv _ (vfModPowEquivRVLevelModPow v p hn le_rfl).symm.toEquiv

end FiniteIndexTransfer

end FinitelyRamified

end MVLean.Research.MixedCharEI.HigherRV
