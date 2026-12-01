/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Algebra.ValuedFields.RVSorts
import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Equicharacteristic-Zero Henselian Valued Fields

This file develops the algebraic core of equicharacteristic-zero Henselian valued fields
(`CharZero (ResField v)` and `HenselianLocalRing (ValRing v)`), providing the Hensel lifting,
unique divisibility of `1 + 𝔪`, Teichmüller lifting of roots of unity, and multiplicative
splitting / `n`-th power exactness theorems needed across P3 (`C((Γ))` EI), P4 (Residue field
domination), P5 (Equicharacteristic-zero Henselian EI), and P7 (Residual domination = orthogonality
to `Γ`).

## Main Results

* **Equicharacteristic Zero:**
  - `charZero_valRing_of_resField` and `charZero_of_resField`: `CharZero k → CharZero 𝒪` and
    `CharZero K`.
  - `val_natCast_eq_one` and `isUnit_natCast_valRing`: Every nonzero natural number is a unit in
    $\mathcal{O}$ (has valuation `1`).
* **Hensel Lifting of Simple Roots (Existence & Uniqueness):**
  - `hensel_lift_simple_root`: Unique lift in $\mathcal{O}$ of a simple approximate root of a monic
    polynomial over $\mathcal{O}$.
  - `hensel_lift_residue_root`: Unique lift in $\mathcal{O}$ of a simple root in $k$ of a monic
    polynomial over $\mathcal{O}$.
* **Unique Divisibility of $1 + \mathfrak{m}$:**
  - `exists_unique_pow_eq_of_mem_principalUnits`: In equicharacteristic zero, every element of
    $1 + \mathfrak{m}$ has a unique $n$-th root in $1 + \mathfrak{m}$ for every $n \ge 1$.
  - `principalUnits_divisible`, `principalUnits_torsionFree`, `principalUnitsPowEquiv`:
    $1 + \mathfrak{m}$ is uniquely divisible (a $\mathbb{Q}$-vector space).
* **Teichmüller Lifting & Multiplicative Splittings:**
  - `exists_unique_teichmuller_rootOfUnity` and `teichmuller_rootOfUnity_mul`: Every $n$-th root
    of unity in $k^\times$ lifts uniquely to an $n$-th root of unity in $\mathcal{O}^\times$,
    respecting multiplication.
  - `exists_pow_eq_of_rvMk_eq_pow` and `vf_isPow_iff_rv_isPow`: Henselian lifting of $n$-th roots
    from $\mathrm{RV}$ to $K^\times$, giving the Ax–Kochen–Ershov isomorphism
    `vfModPowEquivRVModPow : Kˣ ⧸ powSubgroup Kˣ n ≃* RV v ⧸ powSubgroup (RV v) n`.
  - `exists_retraction_principalUnits`, `exists_mulSection_rvMk`, `unitsEquivPrincipalUnitsProdRV`:
    By Baer's criterion on the divisible subgroup $1 + \mathfrak{m}$, the exact sequence
    $1 \to 1 + \mathfrak{m} \to K^\times \xrightarrow{\mathrm{rv}} \mathrm{RV} \to 1$ splits
    multiplicatively ($K^\times \simeq^* (1 + \mathfrak{m}) \times \mathrm{RV}$).
  - `exists_mulSection_resUnits`, `valRingUnitsEquivPrincipalUnitsProdResUnits`:
    Multiplicative splitting of $1 \to 1 + \mathfrak{m} \to \mathcal{O}^\times \to k^\times \to 1$
    ($\mathcal{O}^\times \simeq^* (1 + \mathfrak{m}) \times k^\times$).
-/

namespace MVLean.Algebra.ValuedFields

open Polynomial

universe u v

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)

section EquicharZero

/-- Equicharacteristic zero: if the residue field $k$ has characteristic zero, then so does the
valuation ring $\mathcal{O}$. -/
theorem charZero_valRing_of_resField [CharZero (ResField v)] : CharZero (ValRing v) where
  cast_injective m n h := by
    have h' : ((m : ResField v)) = (n : ResField v) := by
      have := congrArg (resMap v) h
      simpa using this
    exact Nat.cast_injective h'

/-- **Equicharacteristic Zero Theorem:** If the residue field $k$ has characteristic zero, then
the valued field $K$ has characteristic zero. -/
theorem charZero_of_resField [CharZero (ResField v)] : CharZero K := by
  have : CharZero (ValRing v) := charZero_valRing_of_resField v
  exact
    { cast_injective := fun m n h => by
        have h' : (m : ValRing v) = (n : ValRing v) := by
          apply Subtype.ext
          simpa using h
        exact Nat.cast_injective h' }

/-- In equicharacteristic zero, every nonzero natural number has valuation `1`. -/
theorem val_natCast_eq_one [CharZero (ResField v)] {n : ℕ} (hn : n ≠ 0) :
    v (n : K) = 1 := by
  have hres : resMap v (n : ValRing v) ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr hn
  simpa using (resMap_ne_zero_iff v (n : ValRing v)).mp hres

/-- In equicharacteristic zero, every nonzero natural number is a unit in the valuation ring
$\mathcal{O}$. -/
theorem isUnit_natCast_valRing [CharZero (ResField v)] {n : ℕ} (hn : n ≠ 0) :
    IsUnit (n : ValRing v) := by
  rw [isUnit_valRing_iff]
  simpa using val_natCast_eq_one v hn

end EquicharZero

section HenselLifting

variable [HenselianLocalRing (ValRing v)]

/-- **Hensel's Lemma (Simple Root Lifting with Uniqueness):**
For a monic polynomial $f \in \mathcal{O}[X]$ and $a_0 \in \mathcal{O}$ with $v(f(a_0)) < 1$
and $v(f'(a_0)) = 1$, there exists a unique $a \in \mathcal{O}$ with $f(a) = 0$ and
$v(a - a_0) < 1$. -/
theorem hensel_lift_simple_root (f : Polynomial (ValRing v)) (hf : f.Monic) (a₀ : ValRing v)
    (heval : v ((f.eval a₀ : ValRing v) : K) < 1)
    (hderiv : v ((f.derivative.eval a₀ : ValRing v) : K) = 1) :
    ∃! a : ValRing v, f.IsRoot a ∧ v ((a : K) - (a₀ : K)) < 1 := by
  have h1 : f.eval a₀ ∈ MaxIdeal v := (mem_maxIdeal_iff v _).mpr heval
  have h2 : IsUnit (f.derivative.eval a₀) := (isUnit_valRing_iff v _).mpr hderiv
  obtain ⟨a, ha_root, ha_sub⟩ := HenselianLocalRing.is_henselian f hf a₀ h1 h2
  have ha_lt : v ((a : K) - (a₀ : K)) < 1 := (mem_maxIdeal_iff v _).mp ha_sub
  refine ⟨a, ⟨ha_root, ha_lt⟩, ?_⟩
  rintro b ⟨hb_root, hb_lt⟩
  have hab_lt : v ((b : K) - (a : K)) < 1 := by
    have hsplit : (b : K) - (a : K) = ((b : K) - (a₀ : K)) + -((a : K) - (a₀ : K)) := by ring
    rw [hsplit]
    exact (v.map_add _ _).trans_lt (max_lt hb_lt (by rw [v.map_neg]; exact ha_lt))
  have hnotUnit : ¬ IsUnit (b - a) := by
    rw [isUnit_valRing_iff]
    exact ne_of_lt hab_lt
  have ha_deriv_unit : IsUnit (f.derivative.eval a) := by
    have hres_eq : resMap v a = resMap v a₀ := by
      rw [← sub_eq_zero, ← (resMap v).map_sub, resMap_eq_zero_iff]
      exact ha_lt
    have hres_d : resMap v (f.derivative.eval a) = resMap v (f.derivative.eval a₀) := by
      rw [← eval₂_at_apply, ← eval₂_at_apply, hres_eq]
    have hne : resMap v (f.derivative.eval a) ≠ 0 := by
      rw [hres_d, resMap_ne_zero_iff]
      exact hderiv
    exact (isUnit_valRing_iff v _).mpr ((resMap_ne_zero_iff v _).mp hne)
  exact (IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub ha_root hb_root
    (by
      intro hu
      have : IsUnit (b - a) := by simpa [neg_sub] using hu.neg
      exact hnotUnit this)
    ha_deriv_unit).symm

/-- **Hensel's Lemma over the Residue Field:**
Every simple root $c \in k$ of the reduction of a monic polynomial $f \in \mathcal{O}[X]$ lifts
uniquely to a root $a \in \mathcal{O}$ of $f$ with $\mathrm{res}(a) = c$. -/
theorem hensel_lift_residue_root (f : Polynomial (ValRing v)) (hf : f.Monic) (c : ResField v)
    (heval : f.eval₂ (resMap v) c = 0) (hderiv : f.derivative.eval₂ (resMap v) c ≠ 0) :
    ∃! a : ValRing v, f.IsRoot a ∧ resMap v a = c := by
  obtain ⟨a₀, rfl⟩ := resMap_surjective v c
  have he : v ((f.eval a₀ : ValRing v) : K) < 1 := by
    rw [← resMap_eq_zero_iff, ← eval₂_at_apply]
    exact heval
  have hd : v ((f.derivative.eval a₀ : ValRing v) : K) = 1 := by
    rw [← resMap_ne_zero_iff, ← eval₂_at_apply]
    exact hderiv
  obtain ⟨a, ⟨ha_root, ha_lt⟩, ha_uniq⟩ := hensel_lift_simple_root v f hf a₀ he hd
  have hres : resMap v a = resMap v a₀ := by
    rw [← sub_eq_zero, ← (resMap v).map_sub, resMap_eq_zero_iff]
    exact ha_lt
  refine ⟨a, ⟨ha_root, hres⟩, ?_⟩
  rintro b ⟨hb_root, hb_res⟩
  apply ha_uniq b
  refine ⟨hb_root, ?_⟩
  change v ((b - a₀ : ValRing v) : K) < 1
  rw [← resMap_eq_zero_iff, (resMap v).map_sub, hb_res, sub_self]

end HenselLifting

section DivisibilityOfPrincipalUnits

variable [CharZero (ResField v)] [HenselianLocalRing (ValRing v)]

/-- **Unique $n$-th Roots in $1 + \mathfrak{m}$ (Equicharacteristic-Zero Henselian):**
For every $n \neq 0$ and every $u \in 1 + \mathfrak{m}$, there exists a unique
$w \in 1 + \mathfrak{m}$ such that $w^n = u$. -/
theorem exists_unique_pow_eq_of_mem_principalUnits {n : ℕ} (hn : n ≠ 0)
    (u : principalUnits v) :
    ∃! w : principalUnits v, w ^ n = u := by
  have hu_le : v ((u : Kˣ) : K) ≤ 1 := (val_eq_one_of_mem_principalUnits v u.2).le
  let u₀ : ValRing v := ⟨((u : Kˣ) : K), hu_le⟩
  let f : Polynomial (ValRing v) := X ^ n - C u₀
  have hf_monic : f.Monic := monic_X_pow_sub_C u₀ hn
  have hf_eval : v ((f.eval 1 : ValRing v) : K) < 1 := by
    have hev : ((f.eval 1 : ValRing v) : K) = 1 - ((u : Kˣ) : K) := by
      have h1 : f.eval 1 = 1 - u₀ := by simp [f]
      rw [h1]
      rfl
    rw [hev, ← neg_sub, v.map_neg]
    exact (mem_principalUnits_iff v (u : Kˣ)).mp u.2
  have hf_deriv : v ((f.derivative.eval 1 : ValRing v) : K) = 1 := by
    have hd : f.derivative = C (n : ValRing v) * X ^ (n - 1) := by
      simp [f, derivative_X_pow]
    have hde : ((f.derivative.eval 1 : ValRing v) : K) = (n : K) := by
      have h1 : f.derivative.eval 1 = (n : ValRing v) := by
        rw [hd]
        simp
      rw [h1]
      simp
    rw [hde]
    exact val_natCast_eq_one v hn
  obtain ⟨a, ⟨ha_root, ha_lt⟩, ha_uniq⟩ := hensel_lift_simple_root v f hf_monic 1 hf_eval hf_deriv
  have ha_val : v (a : K) = 1 := by
    have h := val_eq_of_val_sub_lt v (x := (a : K)) (y := 1) (by simpa using ha_lt)
    simpa using h
  have ha_ne : (a : K) ≠ 0 := by
    intro h0; rw [h0, v.map_zero] at ha_val; exact zero_ne_one ha_val
  let wU : Kˣ := Units.mk0 (a : K) ha_ne
  have hw_mem : wU ∈ principalUnits v := by
    rw [mem_principalUnits_iff]
    exact ha_lt
  let w : principalUnits v := ⟨wU, hw_mem⟩
  have ha_pow : a ^ n = u₀ := by
    have hr : a ^ n - u₀ = 0 := by simpa [f, IsRoot] using ha_root
    exact sub_eq_zero.mp hr
  refine ⟨w, ?_, ?_⟩
  · apply Subtype.ext
    ext
    change (a : K) ^ n = ((u : Kˣ) : K)
    exact congrArg (fun z : ValRing v => (z : K)) ha_pow
  · rintro w' hw'
    have hw'_le : v ((w' : Kˣ) : K) ≤ 1 := (val_eq_one_of_mem_principalUnits v w'.2).le
    let b : ValRing v := ⟨((w' : Kˣ) : K), hw'_le⟩
    have hb_root : f.IsRoot b := by
      simp only [IsRoot, f, eval_sub, eval_pow, eval_X, eval_C]
      apply sub_eq_zero.mpr
      apply Subtype.ext
      change ((w' : Kˣ) : K) ^ n = ((u : Kˣ) : K)
      have hval := congrArg (fun z : principalUnits v => ((z : Kˣ) : K)) hw'
      simpa using hval
    have hb_lt : v ((b : K) - (1 : ValRing v)) < 1 :=
      (mem_principalUnits_iff v (w' : Kˣ)).mp w'.2
    have hba : b = a := ha_uniq b ⟨hb_root, hb_lt⟩
    apply Subtype.ext
    ext
    exact congrArg (fun z : ValRing v => (z : K)) hba

/-- $1 + \mathfrak{m}$ is divisible: every element has an $n$-th root for every $n \neq 0$. -/
theorem principalUnits_divisible {n : ℕ} (hn : n ≠ 0) (u : principalUnits v) :
    ∃ w : principalUnits v, w ^ n = u :=
  (exists_unique_pow_eq_of_mem_principalUnits v hn u).exists

/-- $1 + \mathfrak{m}$ is torsion-free in equicharacteristic zero. -/
theorem principalUnits_torsionFree {n : ℕ} (hn : n ≠ 0) {u : principalUnits v}
    (hu : u ^ n = 1) : u = 1 :=
  (exists_unique_pow_eq_of_mem_principalUnits v hn 1).unique hu (one_pow n)

/-- For every $n \neq 0$, the $n$-th power map on $1 + \mathfrak{m}$ is a group automorphism. -/
noncomputable def principalUnitsPowEquiv {n : ℕ} (hn : n ≠ 0) :
    principalUnits v ≃* principalUnits v :=
  MulEquiv.ofBijective
    ({ toFun := fun u => u ^ n
       map_one' := one_pow n
       map_mul' := fun a b => mul_pow a b n } : principalUnits v →* principalUnits v)
    ⟨fun a b hab => by
        change a ^ n = b ^ n at hab
        have h : (a * b⁻¹) ^ n = 1 := by
          rw [mul_pow, inv_pow, hab, mul_inv_cancel]
        exact mul_inv_eq_one.mp (principalUnits_torsionFree v hn h),
      fun u => principalUnits_divisible v hn u⟩

end DivisibilityOfPrincipalUnits

section TeichmullerAndRVExactness

variable [CharZero (ResField v)] [HenselianLocalRing (ValRing v)]

/-- **Teichmüller Lifting of Roots of Unity:**
In an equicharacteristic-zero Henselian valued field, every $n$-th root of unity $\zeta \in k^\times$
lifts uniquely to an $n$-th root of unity $z \in \mathcal{O}^\times$ with $\mathrm{res}(z) = \zeta$. -/
theorem exists_unique_teichmuller_rootOfUnity {n : ℕ} (hn : n ≠ 0) (ζ : ResField v)
    (hζ : ζ ^ n = 1) :
    ∃! z : ValRing v, z ^ n = 1 ∧ resMap v z = ζ := by
  let f : Polynomial (ValRing v) := X ^ n - 1
  have hf_monic : f.Monic := monic_X_pow_sub_C (1 : ValRing v) hn
  have hf_eval : f.eval₂ (resMap v) ζ = 0 := by
    simp [f, hζ]
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn] at hζ
    exact zero_ne_one hζ
  have hf_deriv : f.derivative.eval₂ (resMap v) ζ ≠ 0 := by
    have hd : f.derivative = C (n : ValRing v) * X ^ (n - 1) := by
      simp [f, derivative_X_pow]
    rw [hd]
    simp only [eval₂_mul, eval₂_pow, eval₂_X, map_natCast, eval₂_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) (pow_ne_zero _ hζ_ne)
  obtain ⟨z, ⟨hz_root, hz_res⟩, hz_uniq⟩ :=
    hensel_lift_residue_root v f hf_monic ζ hf_eval hf_deriv
  have hz_pow : z ^ n = 1 := sub_eq_zero.mp (by simpa [f, IsRoot] using hz_root)
  refine ⟨z, ⟨hz_pow, hz_res⟩, ?_⟩
  rintro w ⟨hw_pow, hw_res⟩
  apply hz_uniq w
  refine ⟨?_, hw_res⟩
  simp [f, IsRoot, hw_pow]

/-- Multiplicativity of Teichmüller lifts of roots of unity. -/
theorem teichmuller_rootOfUnity_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {z₁ z₂ : ValRing v} {ζ₁ ζ₂ : ResField v}
    (h1 : z₁ ^ m = 1 ∧ resMap v z₁ = ζ₁)
    (h2 : z₂ ^ n = 1 ∧ resMap v z₂ = ζ₂) :
    (z₁ * z₂) ^ (m * n) = 1 ∧ resMap v (z₁ * z₂) = ζ₁ * ζ₂ ∧
    ∀ w : ValRing v, w ^ (m * n) = 1 → resMap v w = ζ₁ * ζ₂ → w = z₁ * z₂ := by
  have hpow : (z₁ * z₂) ^ (m * n) = 1 := by
    rw [mul_pow, pow_mul, h1.1, one_pow, one_mul, mul_comm m n, pow_mul, h2.1, one_pow]
  have hres : resMap v (z₁ * z₂) = ζ₁ * ζ₂ := by
    rw [(resMap v).map_mul, h1.2, h2.2]
  have hζpow : (ζ₁ * ζ₂) ^ (m * n) = 1 := by
    rw [← hres, ← map_pow, hpow, map_one]
  refine ⟨hpow, hres, fun w hw_pow hw_res => ?_⟩
  exact (exists_unique_teichmuller_rootOfUnity v (Nat.mul_ne_zero hm hn) (ζ₁ * ζ₂) hζpow).unique
    ⟨hw_pow, hw_res⟩ ⟨hpow, hres⟩

/-- **Henselian Lifting of $n$-th Roots from $\mathrm{RV}$ to $K^\times$:**
If $\mathrm{rv}(x) = \mathrm{rv}(y)^n$ with $n \neq 0$, then there exists a unique $z \in K^\times$
such that $z^n = x$ and $\mathrm{rv}(z) = \mathrm{rv}(y)$. -/
theorem exists_unique_pow_eq_of_rvMk_eq_pow {n : ℕ} (hn : n ≠ 0) (x y : Kˣ)
    (h : rvMk v x = (rvMk v y) ^ n) :
    ∃! z : Kˣ, z ^ n = x ∧ rvMk v z = rvMk v y := by
  have hmem : x * (y ^ n)⁻¹ ∈ principalUnits v := by
    rw [← QuotientGroup.eq_one_iff]
    change rvMk v (x * (y ^ n)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, h, mul_inv_cancel]
  obtain ⟨w, hw_pow, hw_uniq⟩ :=
    exists_unique_pow_eq_of_mem_principalUnits v hn ⟨x * (y ^ n)⁻¹, hmem⟩
  refine ⟨y * (w : Kˣ), ?_, ?_⟩
  · constructor
    · rw [mul_pow]
      have hw' : ((w : Kˣ) ^ n) = x * (y ^ n)⁻¹ := congrArg Subtype.val hw_pow
      rw [hw', mul_comm x, ← mul_assoc, mul_inv_cancel, one_mul]
    · change (QuotientGroup.mk (y * (w : Kˣ)) : RV v) = QuotientGroup.mk y
      rw [QuotientGroup.eq]
      have hcalc : (y * (w : Kˣ))⁻¹ * y = (w : Kˣ)⁻¹ := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      rw [hcalc]
      exact (principalUnits v).inv_mem w.2
  · rintro z ⟨hz_pow, hz_rv⟩
    have hzy : z * y⁻¹ ∈ principalUnits v := by
      rw [← QuotientGroup.eq_one_iff]
      change rvMk v (z * y⁻¹) = 1
      rw [map_mul, map_inv, hz_rv, mul_inv_cancel]
    have hzy_pow : (⟨z * y⁻¹, hzy⟩ : principalUnits v) ^ n = ⟨x * (y ^ n)⁻¹, hmem⟩ := by
      apply Subtype.ext
      change (z * y⁻¹) ^ n = x * (y ^ n)⁻¹
      rw [mul_pow, inv_pow, hz_pow]
    have heq := hw_uniq ⟨z * y⁻¹, hzy⟩ hzy_pow
    have hval : z * y⁻¹ = (w : Kˣ) := congrArg Subtype.val heq
    calc z = (z * y⁻¹) * y := by simp [mul_assoc]
      _ = (w : Kˣ) * y := by rw [hval]
      _ = y * (w : Kˣ) := mul_comm _ _

/-- **Ax–Kochen–Ershov Power Criterion:**
In an equicharacteristic-zero Henselian valued field, $x \in K^\times$ is an $n$-th power iff
$\mathrm{rv}(x) \in \mathrm{RV}$ is an $n$-th power. -/
theorem vf_isPow_iff_rv_isPow {n : ℕ} (hn : n ≠ 0) (x : Kˣ) :
    (∃ y : Kˣ, y ^ n = x) ↔ (∃ q : RV v, q ^ n = rvMk v x) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨rvMk v y, (map_pow (rvMk v) y n).symm⟩
  · rintro ⟨q, hq⟩
    obtain ⟨y, rfl⟩ := rvMk_surjective v q
    obtain ⟨z, ⟨hz, _⟩, _⟩ := exists_unique_pow_eq_of_rvMk_eq_pow v hn x y hq.symm
    exact ⟨z, hz⟩

/-- The subgroup of $n$-th powers in a commutative group $G$. -/
def powSubgroup (G : Type*) [CommGroup G] (n : ℕ) : Subgroup G :=
  (powMonoidHom (α := G) n).range

instance powSubgroup_normal (G : Type*) [CommGroup G] (n : ℕ) :
    (powSubgroup G n).Normal :=
  ⟨fun _ h g => by rw [mul_comm, inv_mul_cancel_left]; exact h⟩

@[simp]
theorem mem_powSubgroup {G : Type*} [CommGroup G] {n : ℕ} {x : G} :
    x ∈ powSubgroup G n ↔ ∃ y : G, y ^ n = x := Iff.rfl

/-- **Henselian $n$-th Power Quotient Isomorphism:**
For every $n \neq 0$, $\mathrm{rv}$ induces a canonical group isomorphism
$K^\times / (K^\times)^n \simeq^* \mathrm{RV} / \mathrm{RV}^n$. -/
noncomputable def vfModPowEquivRVModPow {n : ℕ} (hn : n ≠ 0) :
    Kˣ ⧸ powSubgroup Kˣ n ≃* RV v ⧸ powSubgroup (RV v) n := by
  let f : Kˣ →* RV v ⧸ powSubgroup (RV v) n :=
    (QuotientGroup.mk' (powSubgroup (RV v) n)).comp (rvMk v)
  have hsurj : Function.Surjective f :=
    (QuotientGroup.mk'_surjective _).comp (rvMk_surjective v)
  have hker : f.ker = powSubgroup Kˣ n := by
    ext x
    simp only [MonoidHom.mem_ker, f, MonoidHom.coe_comp, Function.comp_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_powSubgroup]
    exact (vf_isPow_iff_rv_isPow v hn x).symm
  exact (QuotientGroup.quotientMulEquivOfEq hker).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective f hsurj)

end TeichmullerAndRVExactness

section MultiplicativeSplitting

variable [CharZero (ResField v)] [HenselianLocalRing (ValRing v)]

/-- The additive version of `principalUnits v` satisfies Baer's criterion over `ℤ`, because every
ideal of `ℤ` is principal and `principalUnits v` is divisible. -/
theorem baer_additive_principalUnits :
    Module.Baer ℤ (Additive (principalUnits v)) := by
  intro I g
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal I
  by_cases hd0 : d = 0
  · refine ⟨0, fun r hr => ?_⟩
    have hr0 : r = 0 := by
      rw [hd, hd0, Submodule.span_singleton_eq_bot.mpr rfl] at hr
      exact hr
    subst hr0
    change (0 : Additive (principalUnits v)) = g (0 : I)
    exact g.map_zero.symm
  · have hnat : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd0
    have hdmem : d ∈ I := by
      rw [hd]
      exact Ideal.subset_span (Set.mem_singleton d)
    obtain ⟨w, hw⟩ := principalUnits_divisible v hnat (Additive.toMul (g ⟨d, hdmem⟩))
    let q : Additive (principalUnits v) :=
      if 0 < d then Additive.ofMul w else -(Additive.ofMul w)
    have hdq : d • q = g ⟨d, hdmem⟩ := by
      have hw_add : d.natAbs • Additive.ofMul w = g ⟨d, hdmem⟩ := by
        change Additive.ofMul (w ^ d.natAbs) = g ⟨d, hdmem⟩
        rw [hw]
        rfl
      dsimp only [q]
      split_ifs with hpos
      · have hcast : ((d.natAbs : ℕ) : ℤ) = d := Int.natAbs_of_nonneg (le_of_lt hpos)
        conv_lhs => rw [← hcast]
        rw [natCast_zsmul]
        exact hw_add
      · have hneg : d < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd0
        have hcast : ((d.natAbs : ℕ) : ℤ) = -d := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
        have hdeq : d = -((d.natAbs : ℕ) : ℤ) := by omega
        conv_lhs => rw [hdeq]
        rw [neg_zsmul, zsmul_neg, neg_neg, natCast_zsmul]
        exact hw_add
    refine ⟨LinearMap.toSpanSingleton ℤ (Additive (principalUnits v)) q, fun r hr => ?_⟩
    have hr' := hr
    rw [hd, Ideal.mem_span_singleton] at hr'
    rcases hr' with ⟨c, rfl⟩
    change (d * c) • q = g ⟨d * c, hr⟩
    calc (d * c) • q = c • (d • q) := by rw [mul_comm, mul_zsmul]
      _ = c • g ⟨d, hdmem⟩ := by rw [hdq]
      _ = g (c • ⟨d, hdmem⟩) := (g.map_smul c _).symm
      _ = g ⟨d * c, hr⟩ := by congr 1; ext; simp [mul_comm]

/-- **Multiplicative Retraction Theorem:**
In an equicharacteristic-zero Henselian valued field, the inclusion
$1 + \mathfrak{m} \hookrightarrow K^\times$ admits a multiplicative retraction
$r : K^\times \to^* (1 + \mathfrak{m})$. -/
theorem exists_retraction_principalUnits :
    ∃ r : Kˣ →* principalUnits v, ∀ u : principalUnits v, r (u : Kˣ) = u := by
  let fAdd : Additive (principalUnits v) →+ Additive Kˣ :=
    MonoidHom.toAdditive (principalUnits v).subtype
  have hf_inj : Function.Injective fAdd := Subtype.val_injective
  obtain ⟨hAdd, hh⟩ :=
    (baer_additive_principalUnits v).extension_property_addMonoidHom fAdd hf_inj (AddMonoidHom.id _)
  refine ⟨AddMonoidHom.toMultiplicative hAdd, fun u => ?_⟩
  exact DFunLike.congr_fun hh (Additive.ofMul u)

/-- **Multiplicative Splitting of $1 \to 1 + \mathfrak{m} \to K^\times \to \mathrm{RV} \to 1$:**
There exists a multiplicative section $s : \mathrm{RV} \to^* K^\times$ with
$\mathrm{rv}(s(q)) = q$ for all $q \in \mathrm{RV}$. -/
theorem exists_mulSection_rvMk :
    ∃ s : RV v →* Kˣ, ∀ q : RV v, rvMk v (s q) = q := by
  obtain ⟨r, hr⟩ := exists_retraction_principalUnits v
  let φ : Kˣ →* Kˣ :=
    { toFun := fun x => x * ((r x : Kˣ)⁻¹)
      map_one' := by simp
      map_mul' := fun x y => by
        rw [map_mul, Subgroup.coe_mul, mul_inv_rev]
        ac_rfl }
  have hker : ∀ u ∈ principalUnits v, φ u = 1 := by
    intro u hu
    change u * ((r (⟨u, hu⟩ : principalUnits v) : Kˣ)⁻¹) = 1
    rw [hr ⟨u, hu⟩]
    exact mul_inv_cancel u
  let s : RV v →* Kˣ := QuotientGroup.lift (principalUnits v) φ hker
  refine ⟨s, fun q => ?_⟩
  obtain ⟨x, rfl⟩ := rvMk_surjective v q
  change (QuotientGroup.mk (x * ((r x : Kˣ)⁻¹)) : RV v) = QuotientGroup.mk x
  rw [QuotientGroup.eq]
  have hcalc : (x * ((r x : Kˣ)⁻¹))⁻¹ * x = (r x : Kˣ) := by
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  rw [hcalc]
  exact (r x).2

/-- **Direct Product Splitting $K^\times \simeq^* (1 + \mathfrak{m}) \times \mathrm{RV}$:**
Every equicharacteristic-zero Henselian valued field admits a multiplicative isomorphism
$K^\times \simeq^* (1 + \mathfrak{m}) \times \mathrm{RV}$. -/
theorem exists_unitsEquivPrincipalUnitsProdRV :
    Nonempty (Kˣ ≃* principalUnits v × RV v) := by
  obtain ⟨r, hr⟩ := exists_retraction_principalUnits v
  refine ⟨MulEquiv.ofBijective (r.prod (rvMk v)) ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    have hrv : rvMk v x = 1 := congrArg Prod.snd hx
    have hr1 : r x = 1 := congrArg Prod.fst hx
    have hxmem : x ∈ principalUnits v := (QuotientGroup.eq_one_iff x).mp hrv
    have hrx : r x = ⟨x, hxmem⟩ := hr ⟨x, hxmem⟩
    rw [hrx] at hr1
    exact congrArg Subtype.val hr1
  · rintro ⟨u, q⟩
    obtain ⟨x, rfl⟩ := rvMk_surjective v q
    let y : Kˣ := (u : Kˣ) * ((r x : Kˣ)⁻¹) * x
    refine ⟨y, Prod.ext ?_ ?_⟩
    · change r ((u : Kˣ) * ((r x : Kˣ)⁻¹) * x) = u
      rw [map_mul, map_mul, map_inv, hr u, hr (r x), mul_assoc, inv_mul_cancel, mul_one]
    · change (QuotientGroup.mk ((u : Kˣ) * ((r x : Kˣ)⁻¹) * x) : RV v) = QuotientGroup.mk x
      rw [QuotientGroup.eq]
      have hcalc : ((u : Kˣ) * ((r x : Kˣ)⁻¹) * x)⁻¹ * x = (r x : Kˣ) * (u : Kˣ)⁻¹ := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_comm (x⁻¹), mul_assoc, inv_mul_cancel, mul_one]
      rw [hcalc]
      exact (principalUnits v).mul_mem (r x).2 ((principalUnits v).inv_mem u.2)

/-- **Multiplicative Splitting of $1 \to 1 + \mathfrak{m} \to \mathcal{O}^\times \to k^\times \to 1$:**
There exists a multiplicative cross-section $\tau : k^\times \to^* \mathcal{O}^\times$ lifting the
residue map on units. -/
theorem exists_mulSection_resUnits :
    ∃ τ : (ResField v)ˣ →* (ValRing v)ˣ,
      ∀ c : (ResField v)ˣ, Units.map (resMap v).toMonoidHom (τ c) = c := by
  obtain ⟨s, hs⟩ := exists_mulSection_rvMk v
  -- Restrict `s ∘ ι : kˣ →* Kˣ` to `(ValRing v)ˣ` via `unitGroupMulEquiv`.
  have hmem : ∀ c : (ResField v)ˣ, s (rvOfResUnits v c) ∈ (ValRing v).unitGroup := by
    intro c
    rw [mem_unitGroup_iff]
    have hval := congrArg (fun γ : ValGroup Γ₀ => (γ : Γ₀)) (by
      calc valUnitsHom v (s (rvOfResUnits v c))
          = valOfRV v (rvMk v (s (rvOfResUnits v c))) := rfl
        _ = valOfRV v (rvOfResUnits v c) := by rw [hs]
        _ = 1 := valOfRV_rvOfResUnits v c)
    simpa using hval
  let sUnit : (ResField v)ˣ →* (ValRing v).unitGroup :=
    { toFun := fun c => ⟨s (rvOfResUnits v c), hmem c⟩
      map_one' := by ext; simp
      map_mul' := fun c₁ c₂ => by ext; simp }
  let τ : (ResField v)ˣ →* (ValRing v)ˣ :=
    (ValRing v).unitGroupMulEquiv.toMonoidHom.comp sUnit
  refine ⟨τ, fun c => ?_⟩
  apply rvOfResUnits_injective v
  rw [rvOfResUnits_map_res]
  change rvMk v (Units.map (ValRing v).subtype.toMonoidHom ((ValRing v).unitGroupMulEquiv (sUnit c))) =
    rvOfResUnits v c
  have hcoe : Units.map (ValRing v).subtype.toMonoidHom ((ValRing v).unitGroupMulEquiv (sUnit c)) =
      s (rvOfResUnits v c) := by
    ext
    rfl
  rw [hcoe, hs]

/-- **Direct Product Splitting $\mathcal{O}^\times \simeq^* (1 + \mathfrak{m}) \times k^\times$.** -/
theorem exists_valRingUnitsEquivPrincipalUnitsProdResUnits :
    Nonempty ((ValRing v)ˣ ≃* principalUnits v × (ResField v)ˣ) := by
  obtain ⟨r, hr⟩ := exists_retraction_principalUnits v
  let rO : (ValRing v)ˣ →* principalUnits v :=
    r.comp (Units.map (ValRing v).subtype.toMonoidHom)
  let resU : (ValRing v)ˣ →* (ResField v)ˣ :=
    Units.map (resMap v).toMonoidHom
  refine ⟨MulEquiv.ofBijective (rO.prod resU) ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_one]
    intro a ha
    have hres : resU a = 1 := congrArg Prod.snd ha
    have hr1 : rO a = 1 := congrArg Prod.fst ha
    have hpu : Units.map (ValRing v).subtype.toMonoidHom a ∈ principalUnits v := by
      rw [mem_principalUnits_iff]
      have h0 : resMap v ((a : ValRing v) - 1) = 0 := by
        rw [(resMap v).map_sub, (resMap v).map_one]
        have h1 : resMap v (a : ValRing v) = 1 := congrArg (fun c : (ResField v)ˣ => (c : ResField v)) hres
        rw [h1, sub_self]
      exact (resMap_eq_zero_iff v _).mp h0
    have hreq : rO a = ⟨Units.map (ValRing v).subtype.toMonoidHom a, hpu⟩ :=
      hr ⟨Units.map (ValRing v).subtype.toMonoidHom a, hpu⟩
    rw [hreq] at hr1
    have h1 : Units.map (ValRing v).subtype.toMonoidHom a = 1 := congrArg Subtype.val hr1
    ext
    exact congrArg (fun x : Kˣ => (x : K)) h1
  · rintro ⟨u, c⟩
    obtain ⟨τ, hτ⟩ := exists_mulSection_resUnits v
    let uO : (ValRing v)ˣ := (ValRing v).unitGroupMulEquiv ⟨(u : Kˣ), principalUnits_le_unitGroup v u.2⟩
    let b : (ValRing v)ˣ := τ c
    let rOb : (ValRing v)ˣ :=
      (ValRing v).unitGroupMulEquiv ⟨(rO b : Kˣ), principalUnits_le_unitGroup v (rO b).2⟩
    let a : (ValRing v)ˣ := uO * rOb⁻¹ * b
    have hrO_uO : rO uO = u := by
      change r (Units.map (ValRing v).subtype.toMonoidHom uO) = u
      have hcoe : Units.map (ValRing v).subtype.toMonoidHom uO = (u : Kˣ) := by ext; rfl
      rw [hcoe]
      exact hr u
    have hrO_rOb : rO rOb = rO b := by
      change r (Units.map (ValRing v).subtype.toMonoidHom rOb) = rO b
      have hcoe : Units.map (ValRing v).subtype.toMonoidHom rOb = (rO b : Kˣ) := by ext; rfl
      rw [hcoe]
      exact hr (rO b)
    have hres_pu : ∀ w : principalUnits v,
        resU ((ValRing v).unitGroupMulEquiv ⟨(w : Kˣ), principalUnits_le_unitGroup v w.2⟩) = 1 := by
      intro w
      have hw_le : ((w : Kˣ) : K) ∈ ValRing v :=
        (val_eq_one_of_mem_principalUnits v w.2).le
      let wO : ValRing v := ⟨((w : Kˣ) : K), hw_le⟩
      ext
      change resMap v wO = 1
      have h0 : resMap v (wO - 1) = 0 :=
        (resMap_eq_zero_iff v (wO - 1)).mpr ((mem_principalUnits_iff v (w : Kˣ)).mp w.2)
      rw [(resMap v).map_sub, (resMap v).map_one, sub_eq_zero] at h0
      exact h0
    refine ⟨a, Prod.ext ?_ ?_⟩
    · change rO (uO * rOb⁻¹ * b) = u
      rw [map_mul, map_mul, map_inv, hrO_uO, hrO_rOb, mul_assoc, inv_mul_cancel, mul_one]
    · change resU (uO * rOb⁻¹ * b) = c
      rw [map_mul, map_mul, map_inv, hres_pu u, hres_pu (rO b), inv_one, one_mul, one_mul]
      exact hτ c

end MultiplicativeSplitting

end MVLean.Algebra.ValuedFields
