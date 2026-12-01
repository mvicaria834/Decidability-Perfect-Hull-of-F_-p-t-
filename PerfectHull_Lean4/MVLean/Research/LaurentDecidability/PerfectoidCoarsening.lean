/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.MixedCharEI.HigherRV
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Field.Rat

/-!
# Jahnke–Kartas Perfectoid Coarsening, Small Differents, and the Imperfect Barrier

This module formalizes the unconditional algebraic and valuation-theoretic core of the
Jahnke–Kartas coarsening and tilting approach to $\mathrm{Th}(\mathbb{F}_p((t)))$ and its
perfect hull $P = \mathbb{F}_p((t))^{\mathrm{perf}}$ / completed perfection $L = \widehat{P}$
(building on Jahnke–Kartas, *Beyond the Fontaine–Wintenberger theorem*, *JAMS* 2025,
`arXiv:2304.05881`, and Kartas, *Decidability via the tilting correspondence*, *ANT* 2024,
`arXiv:2001.04424`).

## Main Sections & Unconditional Theorems

1. **General Multiplicatively Convex Subgroup Coarsening (`ConvexCoarsening`):**
   - `IsMulConvex Δ`, `principalMulConvex γ`, and `principalStrictMulConvex γ` (the strict
     convex subgroup $\Delta_\gamma^- = \{ x \mid \forall n, \gamma < x^n \land \gamma < x^{-n} \}$
     underlying Jahnke–Kartas Theorem 6.2.3).
   - `CoarseValGroup Δ`, `coarseValMap Δ`, and `coarsenValuation v Δ hΔ` for ANY valued field
     `(K, v)` and ANY multiplicatively convex subgroup `Δ ≤ ValGroup Γ₀`.
   - `coarsenValuation_eq_one_iff`, `coarsenValuation_eq_one_of_le_le`,
     `valRing_le_valRing_coarsenValuation`, `charP_resField_of_charP`,
     `frobenius_surjective_valRing`, `frobenius_surjective_resField`.
   - **`henselianLocalRing_coarsenValuation`:** General preservation of Henselianity under
     convex-subgroup coarsening in **every characteristic** (via rescaled Newton–Hensel from
     `HigherRV.newton_hensel_lift_with_val`).
   - `coarseValGroup_divisible_of_zGroup_step`: Divisibility of $\Gamma / \langle \gamma_0 \rangle$
     for any $\mathbb{Z}$-group (the value group of the standard coarsening of $N \succ \mathbb{F}_p((t))$).

2. **Jahnke–Kartas Small-Different Lemma & Coarsened Unramifiedness (`JahnkeKartasSmallDifferent`):**
   - `invFrob`, `invFrobPow`, and `polyFrobRoot` ($f^{(r)} = f.\mathrm{map}(\mathrm{Frob}^{-r})$).
   - **`aeval_polyFrobRoot_pow` & `aeval_derivative_polyFrobRoot_pow`:**
     $(f^{(r)}(w))^{p^r} = f(w^{p^r})$ and $((f^{(r)})'(w))^{p^r} = f'(w^{p^r})$.
   - **`val_deriv_polyFrobRoot`:** $v_E((f^{(r)})'(w))^{p^r} = v_E(f'(u))$ for $w^{p^r} = u$.
   - **`jahnke_kartas_small_different` (Lemma 4.1.1 of `arXiv:2304.05881`):**
     Over any perfect char-$p$ valued field $(K, v)$ with cofinal element $t$ ($0 < v(t) < 1$),
     for any monic integral polynomial $f \in \mathcal{O}_K[X]$ and integral separable root $u \in E$
     in a perfect valued extension $(E, v_E)$, there exist $r \in \mathbb{N}$, monic integral
     $g = f^{(r)}$ (preserving degree, irreducibility, and primitivity), and integral root
     $w \in E$ ($w^{p^r} = u$) with $v(t) \le v_E(g'(w)) \le 1$.
   - **`jahnke_kartas_coarse_unramified_step` (Lemma 4.1.2 of `arXiv:2304.05881`):**
     Under any convex-subgroup coarsening $w = v / \Delta$ with $v(t) \in \Delta$, the
     derivative $g'(w_0)$ becomes a $w$-unit ($w_E(g'(w_0)) = 1$), so the reduced polynomial
     $\bar{g}$ has $\overline{w_0}$ as a simple root in the residue field `ResField w_E`.

3. **Truncation-Ring Artin–Schreier Obstruction (`TruncationRingAS`):**
   - **`not_exists_as_root_truncation_ring`:** In the finitely-supported characteristic-$p$
     truncation ring $R_1 = k[t^{\mathbb{Q}_{\ge 0}}] / (t^{\ge 1})$ (and hence in
     $\mathcal{O}_L/t\mathcal{O}_L = \mathbb{F}_p[t^{1/p^\infty}]/(t)$), the equation
     $z^p - t^{1 - 1/p} z = 1$ has **no solution** (any solution forces nonzero coefficients at
     infinitely many exponents $\gamma_k = \frac{1}{p} - \frac{1}{p^{k+1}} < 1$). This separates
     $\mathcal{O}_L/t\mathcal{O}_L$ from the tame Hahn truncation $\mathcal{O}_{M_{\mathrm{Hahn}}}/t\mathcal{O}$
     by a single parameter-free $\exists\forall$ ring sentence $\Theta_{\mathrm{AS}}$.
   - **`truncation_exact_annihilator_iff`:** Exact divisibility-annihilator criterion
     ($x^a = 0 \land \mathrm{Ann}(x^{a-1}) = (x) \iff a \mid v(\pi)$) distinguishing
     $\mathcal{O}_L / t^a \mathcal{O}_L$ from $\mathcal{O}_L / t \mathcal{O}_L$ for $p \nmid a, a > 1$.

4. **Imperfect Contrast, Artin–Schreier Different Floors & Ferocity (`ImperfectContrast`):**
   - **`derivative_X_pow_sub_C_eq_zero`** and **`no_root_X_pow_sub_C_of_not_mem_frobenius`**:
     Purely inseparable polynomials $X^p - t$ over imperfect fields have identically zero derivative.
   - **`frobenius_range_empty_interior`:** Over any imperfect char-$p$ valued field with cofinal
     non-$p$-th-power $t$, the $\emptyset$-definable subfield $K^p$ has **empty valuation interior**
     (every $x \in K^p$ is a boundary point), directly witnessing the failure of t-minimality.
   - **`artin_schreier_no_root_of_not_pow_val`** and **`artin_schreier_root_val_pow`**:
     If $1 < v(a)$ and $v(a)$ is not a $p$-th power in $\Gamma_0$, then $X^p - X - a$ has no root
     in $K$, and any root $\alpha$ in an extension satisfies $v_E(\alpha)^p = v(a)$.
   - **`artin_schreier_reciprocal_deriv_val`:** Exact derivative valuation
     $v_E(h'(\alpha^{-1}))^p = v(a)^{-(2p - 2)}$ for the integral reciprocal polynomial
     $h(Y) = Y^p + a^{-1} Y^{p-1} - a^{-1}$ (giving $v_E(h'(\beta)) = 2 - 2/p$ at $a = t^{-1}$).
   - **`artin_schreier_different_floor`:** For any discrete Artin–Schreier extension
     $\alpha^p - \alpha = t^{-r}$ ($r \ge 1, p \nmid r$) with uniformizer $\pi_E$ ($v_E(\pi_E)^p = v(t)$)
     and Galois automorphism $\sigma(\alpha) = \alpha + 1$, every integral primitive generator
     $u \in \mathcal{O}_K[\pi_E]$ satisfies $v_E(f_u'(u))^p \le v(t)^{(p-1)(r+1)}$ (multiplicative;
     additively $\ge \frac{(p-1)(r+1)}{p} \to \infty$), proving the sharp failure of `Wild_1` on
     imperfect $\mathbb{F}_p((t))$.
   - **`artin_schreier_ferocious_reduction`:** Under the coarsening $w = v_N / \Delta$ with
     $w(t) = 1$ and $w(s) < 1$, the separable Artin–Schreier extension $\alpha^p - \alpha = (t s^p)^{-1}$
     gives a $w$-unit $z = s\alpha$ satisfying $(\mathrm{res}_w(z))^p = \mathrm{res}_w(t^{-1})$ —
     a purely inseparable residue extension (ferocity), proving $(N, w)$ is not tame even though
     it is defectless with divisible value group.
-/

namespace MVLean.Research.LaurentDecidability.PerfectoidCoarsening

open MVLean.Algebra.ValuedFields
open MVLean.Research.MixedCharEI
open Polynomial

universe u v

/-! ## Section 1: General Convex-Subgroup Valuation Coarsening & Henselian Preservation -/

section ConvexCoarsening

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

/-- Auxiliary strict monotonicity of positive powers in a `LinearOrderedCommGroupWithZero`:
if `n ≠ 0` and `a ^ n ≤ b ^ n`, then `a ≤ b`. -/
theorem le_of_pow_le_pow_left_val {a b : Γ₀} {n : ℕ} (hn : n ≠ 0) (h : a ^ n ≤ b ^ n) :
    a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hpow_lt : ∀ m : ℕ, 1 ≤ m → b ^ m < a ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · simpa using hlt
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        have hih := ih hk1
        have ha_pos : 0 < a := lt_of_le_of_lt zero_le hlt
        rw [pow_succ, pow_succ]
        calc b ^ k * b ≤ b ^ k * a := mul_le_mul_of_nonneg_left hlt.le zero_le
          _ < a ^ k * a := mul_lt_mul_of_pos_right hih ha_pos
  exact not_lt_of_ge h (hpow_lt n (Nat.one_le_iff_ne_zero.mpr hn))

/-- Auxiliary: if `n ≠ 0` and `a ^ n ≤ 1`, then `a ≤ 1`. -/
theorem le_one_of_pow_le_one_val {a : Γ₀} {n : ℕ} (hn : n ≠ 0) (h : a ^ n ≤ 1) : a ≤ 1 := by
  apply le_of_pow_le_pow_left_val hn
  simpa using h

/-- A subgroup `Δ` of `ValGroup Γ₀` is **multiplicatively convex** if `a ≤ b ≤ c` with `a, c ∈ Δ`
implies `b ∈ Δ`. -/
def IsMulConvex (Δ : Subgroup (ValGroup Γ₀)) : Prop :=
  ∀ ⦃a b c : ValGroup Γ₀⦄, a ∈ Δ → c ∈ Δ → a ≤ b → b ≤ c → b ∈ Δ

/-- The **principal multiplicatively convex subgroup** generated by `γ`:
`{ x : ValGroup Γ₀ | ∃ n : ℕ, γ ^ (n : ℤ) ≤ x ∧ x ≤ γ ^ (-(n : ℤ)) }`. -/
def principalMulConvex (γ : ValGroup Γ₀) : Subgroup (ValGroup Γ₀) where
  carrier := { x : ValGroup Γ₀ | ∃ n : ℕ, γ ^ (n : ℤ) ≤ x ∧ x ≤ γ ^ (-(n : ℤ)) }
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x y ⟨m, hm1, hm2⟩ ⟨n, hn1, hn2⟩
    refine ⟨m + n, ?_, ?_⟩
    · rw [Nat.cast_add, zpow_add]
      exact mul_le_mul' hm1 hn1
    · rw [Nat.cast_add, neg_add, zpow_add]
      exact mul_le_mul' hm2 hn2
  inv_mem' := by
    rintro x ⟨n, hn1, hn2⟩
    refine ⟨n, ?_, ?_⟩
    · have h := inv_le_inv' hn2
      simpa [zpow_neg] using h
    · have h := inv_le_inv' hn1
      simpa [zpow_neg] using h

theorem principalMulConvex_convex (γ : ValGroup Γ₀) (hγ : γ ≤ 1) :
    IsMulConvex (principalMulConvex γ) := by
  rintro a b c ⟨m, hm1, _⟩ ⟨n, _, hn2⟩ hab hbc
  refine ⟨max m n, ?_, ?_⟩
  · have hstep : γ ^ ((max m n : ℕ) : ℤ) ≤ γ ^ (m : ℤ) := by
      rw [zpow_natCast, zpow_natCast]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_left m n)
      rw [hk, pow_add]
      calc γ ^ m * γ ^ k ≤ γ ^ m * 1 := mul_le_mul_right (pow_le_one' hγ k) (γ ^ m)
        _ = γ ^ m := mul_one _
    exact hstep.trans (hm1.trans hab)
  · have hstep : γ ^ (-(n : ℤ)) ≤ γ ^ (-((max m n : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      apply inv_le_inv'
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_right m n)
      rw [hk, pow_add]
      calc γ ^ n * γ ^ k ≤ γ ^ n * 1 := mul_le_mul_right (pow_le_one' hγ k) (γ ^ n)
        _ = γ ^ n := mul_one _
    exact (hbc.trans hn2).trans hstep

theorem mem_principalMulConvex_self (γ : ValGroup Γ₀) (hγ : γ ≤ 1) :
    γ ∈ principalMulConvex γ := by
  refine ⟨1, ?_, ?_⟩
  · simp
  · have h1 : (1 : ValGroup Γ₀) ≤ γ⁻¹ := one_le_inv'.mpr hγ
    simpa using hγ.trans h1

/-- The **strict principal convex subgroup** below `γ < 1`:
`Δ_γ⁻ = { x : ValGroup Γ₀ | ∀ n : ℕ, γ < x ^ n ∧ γ < (x⁻¹) ^ n }`,
the largest convex subgroup not containing `γ` (the exact convex subgroup $\Delta_p^-$ of
Jahnke–Kartas Theorem 6.2.3). -/
def principalStrictMulConvex (γ : ValGroup Γ₀) (hγ : γ < 1) : Subgroup (ValGroup Γ₀) where
  carrier := { x : ValGroup Γ₀ | ∀ n : ℕ, γ < x ^ n ∧ γ < (x⁻¹) ^ n }
  one_mem' := fun n => by simpa using hγ
  mul_mem' := by
    intro x y hx hy n
    constructor
    · rcases le_total x y with hxy | hyx
      · have h2 : x ^ (2 * n) ≤ (x * y) ^ n := by
          rw [two_mul, pow_add, mul_pow]
          exact mul_le_mul_right (pow_le_pow_left' hxy n) (x ^ n)
        exact lt_of_lt_of_le (hx (2 * n)).1 h2
      · have h2 : y ^ (2 * n) ≤ (x * y) ^ n := by
          rw [two_mul, pow_add, mul_pow]
          exact mul_le_mul_left (pow_le_pow_left' hyx n) (y ^ n)
        exact lt_of_lt_of_le (hy (2 * n)).1 h2
    · rw [mul_inv_rev, mul_pow]
      rcases le_total x⁻¹ y⁻¹ with hxy | hyx
      · have h2 : (x⁻¹) ^ (2 * n) ≤ (y⁻¹) ^ n * (x⁻¹) ^ n := by
          rw [two_mul, pow_add]
          exact mul_le_mul_left (pow_le_pow_left' hxy n) ((x⁻¹) ^ n)
        exact lt_of_lt_of_le (hx (2 * n)).2 h2
      · have h2 : (y⁻¹) ^ (2 * n) ≤ (y⁻¹) ^ n * (x⁻¹) ^ n := by
          rw [two_mul, pow_add]
          exact mul_le_mul_right (pow_le_pow_left' hyx n) ((y⁻¹) ^ n)
        exact lt_of_lt_of_le (hy (2 * n)).2 h2
  inv_mem' := by
    intro x hx n
    simpa [inv_inv] using (hx n).symm

theorem principalStrictMulConvex_convex (γ : ValGroup Γ₀) (hγ : γ < 1) :
    IsMulConvex (principalStrictMulConvex γ hγ) := by
  intro a b c ha hc hab hbc n
  constructor
  · exact lt_of_lt_of_le (ha n).1 (pow_le_pow_left' hab n)
  · exact lt_of_lt_of_le (hc n).2 (pow_le_pow_left' (inv_le_inv' hbc) n)

theorem not_mem_principalStrictMulConvex_self (γ : ValGroup Γ₀) (hγ : γ < 1) :
    γ ∉ principalStrictMulConvex γ hγ := by
  intro h
  have h1 := (h 1).1
  simp only [pow_one] at h1
  exact lt_irrefl γ h1

/-! ### Quotient Value Group & Coarsened Valuation -/

variable (Δ : Subgroup (ValGroup Γ₀))

/-- The coarsened value group `ValGroup Γ₀ ⧸ Δ`. -/
abbrev CoarseValGroup (Δ : Subgroup (ValGroup Γ₀)) :=
  ValGroup Γ₀ ⧸ Δ

private def coarseQuotLE (a b : ValGroup Γ₀) : Prop :=
  ∃ d ∈ Δ, a ≤ b * d

private theorem coarseQuotLE_wd {a₁ a₂ b₁ b₂ : ValGroup Γ₀}
    (ha : a₁⁻¹ * a₂ ∈ Δ) (hb : b₁⁻¹ * b₂ ∈ Δ) :
    coarseQuotLE Δ a₁ b₁ ↔ coarseQuotLE Δ a₂ b₂ := by
  constructor
  · rintro ⟨d, hd, hle⟩
    refine ⟨(b₁⁻¹ * b₂)⁻¹ * d * (a₁⁻¹ * a₂), Δ.mul_mem (Δ.mul_mem (Δ.inv_mem hb) hd) ha, ?_⟩
    calc a₂ = a₁ * (a₁⁻¹ * a₂) := by group
      _ ≤ (b₁ * d) * (a₁⁻¹ * a₂) := mul_le_mul_left hle (a₁⁻¹ * a₂)
      _ = (b₂ * b₂⁻¹ * b₁) * d * (a₁⁻¹ * a₂) := by rw [mul_inv_cancel, one_mul]
      _ = b₂ * ((b₁⁻¹ * b₂)⁻¹ * d * (a₁⁻¹ * a₂)) := by
          rw [mul_inv_rev, inv_inv]; simp only [mul_assoc]
  · rintro ⟨d, hd, hle⟩
    refine ⟨(b₁⁻¹ * b₂) * d * (a₁⁻¹ * a₂)⁻¹, Δ.mul_mem (Δ.mul_mem hb hd) (Δ.inv_mem ha), ?_⟩
    calc a₁ = a₂ * (a₁⁻¹ * a₂)⁻¹ := by group
      _ ≤ (b₂ * d) * (a₁⁻¹ * a₂)⁻¹ := mul_le_mul_left hle (a₁⁻¹ * a₂)⁻¹
      _ = (b₁ * b₁⁻¹ * b₂) * d * (a₁⁻¹ * a₂)⁻¹ := by rw [mul_inv_cancel, one_mul]
      _ = b₁ * ((b₁⁻¹ * b₂) * d * (a₁⁻¹ * a₂)⁻¹) := by simp only [mul_assoc]

/-- Wrapper type carrying the canonical `LinearOrderedCommGroup` instance on `ValGroup Γ₀ ⧸ Δ`
for a convex subgroup `Δ`. -/
structure CoarseGroup (Δ : Subgroup (ValGroup Γ₀)) (hΔ : IsMulConvex Δ) where
  val : CoarseValGroup Δ

namespace CoarseGroup

variable {Δ : Subgroup (ValGroup Γ₀)} {hΔ : IsMulConvex Δ}

@[ext]
theorem ext {x y : CoarseGroup Δ hΔ} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : CommGroup (CoarseGroup Δ hΔ) where
  one := ⟨1⟩
  mul x y := ⟨x.val * y.val⟩
  inv x := ⟨x.val⁻¹⟩
  div x y := ⟨x.val / y.val⟩
  mul_assoc a b c := ext (mul_assoc a.val b.val c.val)
  one_mul a := ext (one_mul a.val)
  mul_one a := ext (mul_one a.val)
  inv_mul_cancel a := ext (inv_mul_cancel a.val)
  mul_comm a b := ext (mul_comm a.val b.val)
  div_eq_mul_inv a b := ext (div_eq_mul_inv a.val b.val)

private def coarseGroupLE (x y : CoarseGroup Δ hΔ) : Prop :=
  Quotient.liftOn₂ x.val y.val (coarseQuotLE Δ) fun _ _ _ _ ha hb =>
    propext (coarseQuotLE_wd Δ (QuotientGroup.leftRel_apply.mp ha)
      (QuotientGroup.leftRel_apply.mp hb))

noncomputable instance : LE (CoarseGroup Δ hΔ) where
  le := coarseGroupLE

/-- Canonical quotient homomorphism `ValGroup Γ₀ →* CoarseGroup Δ hΔ`. -/
def ofValGroup (Δ : Subgroup (ValGroup Γ₀)) (hΔ : IsMulConvex Δ) :
    ValGroup Γ₀ →* CoarseGroup Δ hΔ where
  toFun a := ⟨QuotientGroup.mk a⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ofValGroup_surjective (Δ : Subgroup (ValGroup Γ₀)) (hΔ : IsMulConvex Δ) :
    Function.Surjective (ofValGroup Δ hΔ) := by
  rintro ⟨q⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨a, rfl⟩

theorem ofValGroup_eq_one_iff (a : ValGroup Γ₀) :
    ofValGroup Δ hΔ a = 1 ↔ a ∈ Δ := by
  constructor
  · intro h
    have h' : (QuotientGroup.mk a : CoarseValGroup Δ) = 1 := congrArg CoarseGroup.val h
    exact (QuotientGroup.eq_one_iff a).mp h'
  · intro ha
    apply ext
    exact (QuotientGroup.eq_one_iff a).mpr ha

theorem ofValGroup_le_iff (a b : ValGroup Γ₀) :
    ofValGroup Δ hΔ a ≤ ofValGroup Δ hΔ b ↔ ∃ d ∈ Δ, a ≤ b * d :=
  Iff.rfl

theorem ofValGroup_mono {a b : ValGroup Γ₀} (h : a ≤ b) :
    ofValGroup Δ hΔ a ≤ ofValGroup Δ hΔ b :=
  ⟨1, Δ.one_mem, by simpa using h⟩

noncomputable instance : PartialOrder (CoarseGroup Δ hΔ) where
  le := (· ≤ ·)
  le_refl x := by
    obtain ⟨a, rfl⟩ := ofValGroup_surjective Δ hΔ x
    exact ofValGroup_mono le_rfl
  le_trans x y z h₁ h₂ := by
    obtain ⟨a, rfl⟩ := ofValGroup_surjective Δ hΔ x
    obtain ⟨b, rfl⟩ := ofValGroup_surjective Δ hΔ y
    obtain ⟨c, rfl⟩ := ofValGroup_surjective Δ hΔ z
    rcases (ofValGroup_le_iff a b).mp h₁ with ⟨d₁, hd₁, hab⟩
    rcases (ofValGroup_le_iff b c).mp h₂ with ⟨d₂, hd₂, hbc⟩
    refine (ofValGroup_le_iff a c).mpr ⟨d₂ * d₁, Δ.mul_mem hd₂ hd₁, ?_⟩
    calc a ≤ b * d₁ := hab
      _ ≤ (c * d₂) * d₁ := mul_le_mul_left hbc d₁
      _ = c * (d₂ * d₁) := mul_assoc c d₂ d₁
  le_antisymm x y h₁ h₂ := by
    obtain ⟨a, rfl⟩ := ofValGroup_surjective Δ hΔ x
    obtain ⟨b, rfl⟩ := ofValGroup_surjective Δ hΔ y
    rcases (ofValGroup_le_iff a b).mp h₁ with ⟨d₁, hd₁, hab⟩
    rcases (ofValGroup_le_iff b a).mp h₂ with ⟨d₂, hd₂, hba⟩
    apply ext
    change (QuotientGroup.mk a : CoarseValGroup Δ) = QuotientGroup.mk b
    rw [QuotientGroup.eq]
    have hlo : d₁⁻¹ ≤ a⁻¹ * b := by
      have h1 : a⁻¹ * a ≤ a⁻¹ * (b * d₁) := mul_le_mul_right hab a⁻¹
      rw [inv_mul_cancel, ← mul_assoc] at h1
      simpa [mul_assoc] using mul_le_mul_left h1 d₁⁻¹
    have hhi : a⁻¹ * b ≤ d₂ := by
      have h1 : a⁻¹ * b ≤ a⁻¹ * (a * d₂) := mul_le_mul_right hba a⁻¹
      simpa [mul_assoc] using h1
    exact hΔ (Δ.inv_mem hd₁) hd₂ hlo hhi

noncomputable instance : LinearOrder (CoarseGroup Δ hΔ) where
  le_total x y := by
    obtain ⟨a, rfl⟩ := ofValGroup_surjective Δ hΔ x
    obtain ⟨b, rfl⟩ := ofValGroup_surjective Δ hΔ y
    exact (le_total a b).imp ofValGroup_mono ofValGroup_mono
  toDecidableLE := Classical.decRel _

instance : IsOrderedMonoid (CoarseGroup Δ hΔ) where
  mul_le_mul_left x y h z := by
    obtain ⟨a, rfl⟩ := ofValGroup_surjective Δ hΔ x
    obtain ⟨b, rfl⟩ := ofValGroup_surjective Δ hΔ y
    obtain ⟨c, rfl⟩ := ofValGroup_surjective Δ hΔ z
    rcases (ofValGroup_le_iff a b).mp h with ⟨d, hd, hab⟩
    rw [← map_mul, ← map_mul, ofValGroup_le_iff]
    refine ⟨d, hd, ?_⟩
    calc a * c ≤ (b * d) * c := mul_le_mul_left hab c
      _ = (b * c) * d := by ac_rfl

end CoarseGroup

/-- Canonical monotone `MonoidWithZeroHom` `Γ₀ →*₀ WithZero (CoarseGroup Δ hΔ)`. -/
noncomputable def coarseValMap (hΔ : IsMulConvex Δ) :
    Γ₀ →*₀ WithZero (CoarseGroup Δ hΔ) where
  toFun γ := open Classical in
    if h : γ = 0 then 0
    else (CoarseGroup.ofValGroup Δ hΔ (Units.mk0 γ h) : WithZero (CoarseGroup Δ hΔ))
  map_zero' := by simp
  map_one' := by
    classical
    simp only [one_ne_zero, ↓reduceDIte]
    have h1 : Units.mk0 (1 : Γ₀) one_ne_zero = 1 := by ext; rfl
    rw [h1, map_one]
    rfl
  map_mul' x y := by
    classical
    by_cases hx : x = 0
    · subst hx; simp
    · by_cases hy : y = 0
      · subst hy; simp
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [hx, hy, hxy, ↓reduceDIte]
        have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := by ext; rfl
        rw [hu, map_mul]
        rfl

theorem coarseValMap_of_ne_zero (hΔ : IsMulConvex Δ) {γ : Γ₀} (hγ : γ ≠ 0) :
    coarseValMap Δ hΔ γ = (CoarseGroup.ofValGroup Δ hΔ (Units.mk0 γ hγ) : WithZero (CoarseGroup Δ hΔ)) := by
  classical
  simp [coarseValMap, hγ]

theorem coarseValMap_mono (hΔ : IsMulConvex Δ) : Monotone (coarseValMap Δ hΔ) := by
  intro x y hxy
  by_cases hx : x = 0
  · subst hx; rw [map_zero]; exact zero_le
  · have hy : y ≠ 0 := fun h0 => hx (le_zero_iff.mp (h0 ▸ hxy))
    rw [coarseValMap_of_ne_zero Δ hΔ hx, coarseValMap_of_ne_zero Δ hΔ hy]
    exact WithZero.coe_le_coe.mpr (CoarseGroup.ofValGroup_mono hxy)

theorem coarseValMap_eq_one_iff (hΔ : IsMulConvex Δ) (γ : Γ₀) :
    coarseValMap Δ hΔ γ = 1 ↔ ∃ (hγ : γ ≠ 0), Units.mk0 γ hγ ∈ Δ := by
  by_cases hγ : γ = 0
  · subst hγ
    simp
  · rw [coarseValMap_of_ne_zero Δ hΔ hγ]
    constructor
    · intro h
      have h1 : CoarseGroup.ofValGroup Δ hΔ (Units.mk0 γ hγ) = 1 := WithZero.coe_inj.mp h
      exact ⟨hγ, (CoarseGroup.ofValGroup_eq_one_iff (hΔ := hΔ) _).mp h1⟩
    · rintro ⟨_, hmem⟩
      have h1 : CoarseGroup.ofValGroup Δ hΔ (Units.mk0 γ hγ) = 1 :=
        (CoarseGroup.ofValGroup_eq_one_iff (hΔ := hΔ) _).mpr hmem
      rw [h1]; rfl

/-- **General Convex-Subgroup Coarsened Valuation:**
Given any valuation `v : Valuation K Γ₀` and any multiplicatively convex subgroup
`Δ ≤ ValGroup Γ₀`, `coarsenValuation v Δ hΔ` is the coarsened valuation with value group
`CoarseGroup Δ hΔ = Γ ⧸ Δ`. -/
noncomputable def coarsenValuation (v : Valuation K Γ₀) (hΔ : IsMulConvex Δ) :
    Valuation K (WithZero (CoarseGroup Δ hΔ)) where
  toFun x := coarseValMap Δ hΔ (v x)
  map_zero' := by rw [v.map_zero, map_zero]
  map_one' := by rw [v.map_one, map_one]
  map_mul' x y := by rw [v.map_mul, map_mul]
  map_add_le_max' x y := by
    refine (coarseValMap_mono Δ hΔ (v.map_add x y)).trans ?_
    rcases le_total (v x) (v y) with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_max_left _ _

@[simp]
theorem coarsenValuation_apply (v : Valuation K Γ₀) (hΔ : IsMulConvex Δ) (x : K) :
    coarsenValuation Δ v hΔ x = coarseValMap Δ hΔ (v x) :=
  rfl

theorem coarsenValuation_eq_one_iff (v : Valuation K Γ₀) (hΔ : IsMulConvex Δ) (x : K) :
    coarsenValuation Δ v hΔ x = 1 ↔ ∃ (hx : v x ≠ 0), Units.mk0 (v x) hx ∈ Δ :=
  coarseValMap_eq_one_iff Δ hΔ (v x)

/-- **Small-Different Coarsening Unit Criterion:**
If `γ ∈ Δ`, `γ ≤ 1`, and `γ ≤ v x ≤ 1`, then `x` is a **unit** for the coarsened valuation
`coarsenValuation Δ v hΔ`! -/
theorem coarsenValuation_eq_one_of_le_le (v : Valuation K Γ₀) (hΔ : IsMulConvex Δ)
    {γ : ValGroup Γ₀} (hγ_mem : γ ∈ Δ) {x : K} (hlo : (γ : Γ₀) ≤ v x) (hhi : v x ≤ 1) :
    coarsenValuation Δ v hΔ x = 1 := by
  have hx0 : v x ≠ 0 := by
    intro h0
    rw [h0] at hlo
    exact γ.ne_zero (le_zero_iff.mp hlo)
  rw [coarsenValuation_eq_one_iff]
  refine ⟨hx0, hΔ hγ_mem Δ.one_mem ?_ ?_⟩
  · exact hlo
  · exact hhi

/-- The fine valuation ring `ValRing v` is contained in the coarsened valuation ring
`ValRing (coarsenValuation Δ v hΔ)`. -/
theorem valRing_le_valRing_coarsenValuation (v : Valuation K Γ₀) (hΔ : IsMulConvex Δ) :
    ValRing v ≤ ValRing (coarsenValuation Δ v hΔ) := by
  intro x hx
  change coarseValMap Δ hΔ (v x) ≤ 1
  rw [← map_one (coarseValMap Δ hΔ)]
  exact coarseValMap_mono Δ hΔ hx

/-- If `w x < 1` and `w y = 1` for the coarsened valuation `w`, then strictly `v x < v y`. -/
theorem val_lt_of_coarsenValuation_lt_one_of_eq_one (v : Valuation K Γ₀) (hΔ : IsMulConvex Δ)
    {x y : K}
    (hx : coarsenValuation Δ v hΔ x < 1)
    (hy : coarsenValuation Δ v hΔ y = 1) :
    v x < v y := by
  by_contra hnot
  push Not at hnot
  have hle : coarsenValuation Δ v hΔ y ≤ coarsenValuation Δ v hΔ x :=
    coarseValMap_mono Δ hΔ hnot
  rw [hy] at hle
  exact not_lt_of_ge hle hx

/-- **Equicharacteristic-`p` Residue Characteristic Theorem:**
For prime `p`, if `[CharP K p]`, then for EVERY valuation `v` on `K`, every natural number
`n` not divisible by `p` has `v (n : K) = 1`. -/
theorem val_natCast_eq_one_of_charP (v : Valuation K Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    {n : ℕ} (hndvd : ¬ p ∣ n) :
    v (n : K) = 1 := by
  have hfn : (n : K) ^ p = (n : K) := by
    change frobenius K p (n : K) = (n : K)
    rw [map_natCast]
  have hn0 : (n : K) ≠ 0 := fun h0 => hndvd ((CharP.cast_eq_zero_iff K p n).mp h0)
  have hvn0 : v (n : K) ≠ 0 := v.ne_zero_iff.mpr hn0
  have hpow : v (n : K) ^ p = v (n : K) := by rw [← map_pow, hfn]
  have hmul : v (n : K) * v (n : K) ^ (p - 1) = v (n : K) * 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le, hpow, mul_one]
  have h1 : v (n : K) ^ (p - 1) = 1 := mul_left_cancel₀ hvn0 hmul
  have hp1_ne : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  refine le_antisymm (n : ValRing v).2 ?_
  apply le_of_pow_le_pow_left_val hp1_ne
  rw [one_pow, h1]

/-- **Equicharacteristic-`p` Residue Characteristic Theorem (`charP_resField`):**
If `K` has prime characteristic `p`, then `ResField v` has characteristic `p` for ANY valuation `v`. -/
theorem charP_resField (v : Valuation K Γ₀) (p : ℕ) [Fact p.Prime] [CharP K p] :
    CharP (ResField v) p := by
  refine ⟨fun n => ?_⟩
  constructor
  · intro h
    by_contra hndvd
    have hv1 : v (n : K) = 1 := val_natCast_eq_one_of_charP v p hndvd
    have hne : resMap v (n : ValRing v) ≠ 0 := (resMap_ne_zero_iff v _).mpr hv1
    rw [map_natCast] at hne
    exact hne h
  · intro hdvd
    have hK : (n : K) = 0 := (CharP.cast_eq_zero_iff K p n).mpr hdvd
    have hO : (n : ValRing v) = 0 := Subtype.ext (by simpa using hK)
    rw [← map_natCast (resMap v), hO, map_zero]

/-- **Perfection Preservation on Valuation Ring:**
If `K` is a perfect field of prime characteristic `p` (`Function.Surjective (frobenius K p)`),
then Frobenius is surjective on `ValRing v` for EVERY valuation `v` on `K`. -/
theorem frobenius_surjective_valRing (v : Valuation K Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (hperf : Function.Surjective (frobenius K p)) :
    ∀ a : ValRing v, ∃ b : ValRing v, b ^ p = a := by
  intro a
  obtain ⟨bK, hbK⟩ := hperf (a : K)
  have hbK_pow : bK ^ p = (a : K) := hbK
  have hvb_le : v bK ≤ 1 := by
    apply le_one_of_pow_le_one_val hp.out.ne_zero
    rw [← map_pow, hbK_pow]
    exact a.2
  refine ⟨⟨bK, hvb_le⟩, Subtype.ext ?_⟩
  simpa using hbK_pow

/-- **Perfection Preservation on Residue Field (including Coarsened Residue Fields!):**
If `K` is perfect of prime characteristic `p`, then `ResField v` is perfect (`∀ c, ∃ d, d ^ p = c`)
for EVERY valuation `v` on `K` (in particular for `coarsenValuation Δ v hΔ`!). -/
theorem frobenius_surjective_resField (v : Valuation K Γ₀) (p : ℕ) [Fact p.Prime] [CharP K p]
    (hperf : Function.Surjective (frobenius K p)) :
    ∀ c : ResField v, ∃ d : ResField v, d ^ p = c := by
  intro c
  obtain ⟨a, rfl⟩ := resMap_surjective v c
  obtain ⟨b, hb⟩ := frobenius_surjective_valRing v p hperf a
  exact ⟨resMap v b, by rw [← map_pow, hb]⟩

/-- **General Henselian Coarsening Theorem (`henselianLocalRing_coarsenValuation`):**
If `(K, v)` is Henselian and every `d ∈ Δ` with `d ≤ 1` is attained by `v` (in particular,
whenever `v` is surjective, or `Δ` is generated by values of elements of `K`), then the
coarsened valuation ring `ValRing (coarsenValuation Δ v hΔ)` is ALSO Henselian — in **EVERY**
characteristic! -/
theorem henselianLocalRing_coarsenValuation (v : Valuation K Γ₀) (hΔ : IsMulConvex Δ)
    [HenselianLocalRing (ValRing v)]
    (hΔ_att : ∀ d ∈ Δ, d ≤ 1 → ∃ t : K, v t = (d : Γ₀)) :
    HenselianLocalRing (ValRing (coarsenValuation Δ v hΔ)) := by
  classical
  let w := coarsenValuation Δ v hΔ
  -- Helper: every `x ∈ ValRing w` can be cleared into `ValRing v` by some `t ∈ K` with
  -- `v t ∈ Δ` and `v t ≤ 1`.
  have hclear_one : ∀ x : K, x ∈ ValRing w →
      ∃ t : K, v t ≤ 1 ∧ w t = 1 ∧ t * x ∈ ValRing v := by
    intro x hx
    by_cases hvx : v x ≤ 1
    · exact ⟨1, by simp, by simp, by simpa using hvx⟩
    · push Not at hvx
      have hx0 : x ≠ 0 := by
        intro h0; subst h0; rw [v.map_zero] at hvx; exact not_lt_of_ge zero_le hvx
      have hvx0 : v x ≠ 0 := v.ne_zero_iff.mpr hx0
      have hw : w x ≤ 1 := hx
      rw [coarsenValuation_apply, coarseValMap_of_ne_zero Δ hΔ hvx0] at hw
      have hq : CoarseGroup.ofValGroup Δ hΔ (Units.mk0 (v x) hvx0) ≤ 1 := WithZero.coe_le_coe.mp hw
      rcases (CoarseGroup.ofValGroup_le_iff (hΔ := hΔ) (Units.mk0 (v x) hvx0) 1).mp hq with
        ⟨d, hd, hle⟩
      rw [one_mul] at hle
      have hd_ge : 1 ≤ d := le_of_lt (lt_of_lt_of_le hvx hle)
      have hdinv_le : d⁻¹ ≤ 1 := inv_le_one'.mpr hd_ge
      obtain ⟨t, ht⟩ := hΔ_att d⁻¹ (Δ.inv_mem hd) hdinv_le
      refine ⟨t, ht ▸ hdinv_le, ?_, ?_⟩
      · rw [coarsenValuation_eq_one_iff]
        refine ⟨by rw [ht]; exact d⁻¹.ne_zero, ?_⟩
        have hu : Units.mk0 (v t) (by rw [ht]; exact d⁻¹.ne_zero) = d⁻¹ := by
          ext; exact ht
        rw [hu]
        exact Δ.inv_mem hd
      · rw [mem_valRing_iff, v.map_mul, ht]
        have hmul : d⁻¹ * Units.mk0 (v x) hvx0 ≤ 1 := by
          calc d⁻¹ * Units.mk0 (v x) hvx0 ≤ d⁻¹ * d := mul_le_mul_right hle d⁻¹
            _ = 1 := inv_mul_cancel d
        exact hmul
  refine HenselianLocalRing.mk fun f hf a₀ heval hderiv => ?_
  have hw_eval : w ((f.eval a₀ : ValRing w) : K) < 1 := (mem_maxIdeal_iff w _).mp heval
  have hw_deriv : w ((f.derivative.eval a₀ : ValRing w) : K) = 1 :=
    (isUnit_valRing_iff w _).mp hderiv
  let d : ℕ := f.natDegree
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hd0
    rw [hf1, Polynomial.eval_one] at hw_eval
    change w (1 : K) < 1 at hw_eval
    rw [w.map_one] at hw_eval
    exact lt_irrefl 1 hw_eval
  obtain ⟨t₀, ht₀_le, ht₀_w, ht₀_clear⟩ := hclear_one (a₀ : K) a₀.2
  choose tc htc using fun i : Fin d => hclear_one ((f.coeff i.1 : ValRing w) : K) (f.coeff i.1).2
  -- Multiply all clearing factors together to get a single `t` with `v t ≤ 1`, `w t = 1`!
  let t : K := t₀ * ∏ i : Fin d, tc i
  have ht_le : v t ≤ 1 := by
    rw [v.map_mul, map_prod]
    refine mul_le_one' ht₀_le ?_
    exact Finset.prod_le_one fun i _ => (htc i).1
  have hwt : w t = 1 := by
    rw [w.map_mul, map_prod, ht₀_w, one_mul]
    exact Finset.prod_eq_one fun i _ => (htc i).2.1
  have ht_ne : t ≠ 0 := by
    intro h0; rw [h0, w.map_zero] at hwt; exact zero_ne_one hwt
  have hb₀_mem : t * (a₀ : K) ∈ ValRing v := by
    have hsplit : t * (a₀ : K) = (∏ i : Fin d, tc i) * (t₀ * (a₀ : K)) := by
      dsimp only [t]; ring
    rw [hsplit, mem_valRing_iff, v.map_mul, map_prod]
    exact mul_le_one' (Finset.prod_le_one fun i _ => (htc i).1) ht₀_clear
  let b₀ : ValRing v := ⟨t * (a₀ : K), hb₀_mem⟩
  let fK : Polynomial K := f.map (ValRing w).subtype
  have hfK_coeff : ∀ i : ℕ, fK.coeff i = ((f.coeff i : ValRing w) : K) := fun i =>
    Polynomial.coeff_map (ValRing w).subtype i
  have hfK_deg : fK.natDegree = d :=
    Polynomial.natDegree_map_eq_of_injective Subtype.val_injective f
  have hcoeff_mem : ∀ i : ℕ, i ≤ d → fK.coeff i * t ^ (d - i) ∈ ValRing v := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [Nat.sub_self, pow_zero, mul_one, hfK_coeff, hf.coeff_natDegree]
      exact (ValRing v).one_mem
    · have hi_prod : t * fK.coeff i ∈ ValRing v := by
        let idx : Fin d := ⟨i, hlt⟩
        have hfac : t = (t₀ * ∏ j ∈ Finset.univ.erase idx, tc j) * tc idx := by
          dsimp only [t]
          rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ idx)]
        have hsplit : t * fK.coeff i =
            (t₀ * ∏ j ∈ Finset.univ.erase idx, tc j) * (tc idx * fK.coeff i) := by
          rw [hfac, mul_assoc]
        rw [hsplit, mem_valRing_iff, v.map_mul, v.map_mul, map_prod]
        refine mul_le_one'
          (mul_le_one' ht₀_le (Finset.prod_le_one fun j _ => (htc j).1)) ?_
        rw [hfK_coeff]
        exact (htc idx).2.2
      have hsplit : fK.coeff i * t ^ (d - i) = (t * fK.coeff i) * t ^ (d - i - 1) := by
        have hsub : d - i = (d - i - 1) + 1 := by omega
        conv_lhs => rw [hsub, pow_succ]
        ring
      rw [hsplit, mem_valRing_iff, v.map_mul, map_pow]
      exact mul_le_one' hi_prod (pow_le_one' ht_le _)
  let c : ℕ → ValRing v := fun i =>
    if hi : i ≤ d then ⟨fK.coeff i * t ^ (d - i), hcoeff_mem i hi⟩ else 0
  let g : Polynomial (ValRing v) := ∑ i ∈ Finset.range (d + 1), C (c i) * X ^ i
  let gK : Polynomial K := g.map (ValRing v).subtype
  have hgK_eq : gK = ∑ i ∈ Finset.range (d + 1), C (fK.coeff i * t ^ (d - i)) * X ^ i := by
    simp only [gK, g, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp [c, hile]
  have hfK_sum : fK = ∑ i ∈ Finset.range (d + 1), C (fK.coeff i) * X ^ i := by
    rw [← hfK_deg]
    exact fK.as_sum_range_C_mul_X_pow
  have hgK_eval : ∀ y : K, gK.eval y = t ^ d * fK.eval (y / t) := by
    intro y
    rw [hgK_eq, ← Polynomial.coe_evalRingHom, map_sum]
    conv_rhs => rw [hfK_sum, ← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, div_pow]
    have hpow : t ^ d = t ^ (d - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel hile]
    rw [hpow]
    field_simp [ht_ne]
  have hgK_deriv_eval : ∀ y : K, gK.derivative.eval y = t ^ (d - 1) * fK.derivative.eval (y / t) := by
    intro y
    have hgd : gK.derivative =
        ∑ i ∈ Finset.range (d + 1), C (fK.coeff i * t ^ (d - i)) * (C (i : K) * X ^ (i - 1)) := by
      rw [hgK_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.derivative_C_mul_X_pow, map_mul, C_eq_natCast]
      ring
    have hfd : fK.derivative =
        ∑ i ∈ Finset.range (d + 1), C (fK.coeff i) * (C (i : K) * X ^ (i - 1)) := by
      conv_lhs => rw [hfK_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.derivative_C_mul_X_pow, map_mul, C_eq_natCast]
      ring
    rw [hgd, hfd, ← Polynomial.coe_evalRingHom, map_sum, ← Polynomial.coe_evalRingHom, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases i with _ | j
    · simp
    · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Nat.add_sub_cancel, div_pow]
      have hpow : t ^ (d - 1) = t ^ (d - (j + 1)) * t ^ j := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      field_simp [ht_ne]
  have hgeval_coe : ∀ y : ValRing v, ((g.eval y : ValRing v) : K) = gK.eval (y : K) := fun y =>
    (Polynomial.eval_map_apply (ValRing v).subtype y).symm
  have hgderiv_coe : ∀ y : ValRing v,
      ((g.derivative.eval y : ValRing v) : K) = gK.derivative.eval (y : K) := fun y => by
    have hdmap : g.derivative.map (ValRing v).subtype = gK.derivative :=
      (Polynomial.derivative_map g (ValRing v).subtype).symm
    rw [← hdmap]
    exact (Polynomial.eval_map_apply (ValRing v).subtype y).symm
  have hfeval_coe : ∀ y : ValRing w, ((f.eval y : ValRing w) : K) = fK.eval (y : K) := fun y =>
    (Polynomial.eval_map_apply (ValRing w).subtype y).symm
  have hfderiv_coe : ∀ y : ValRing w,
      ((f.derivative.eval y : ValRing w) : K) = fK.derivative.eval (y : K) := fun y => by
    have hdmap : f.derivative.map (ValRing w).subtype = fK.derivative :=
      (Polynomial.derivative_map f (ValRing w).subtype).symm
    rw [← hdmap]
    exact (Polynomial.eval_map_apply (ValRing w).subtype y).symm
  have hb₀_div : (b₀ : K) / t = (a₀ : K) := by
    change (t * (a₀ : K)) / t = (a₀ : K)
    rw [mul_div_cancel_left₀ _ ht_ne]
  have hgeval_b₀ : ((g.eval b₀ : ValRing v) : K) = t ^ d * ((f.eval a₀ : ValRing w) : K) := by
    rw [hgeval_coe, hgK_eval, hb₀_div, hfeval_coe]
  have hgderiv_b₀ : ((g.derivative.eval b₀ : ValRing v) : K) =
      t ^ (d - 1) * ((f.derivative.eval a₀ : ValRing w) : K) := by
    rw [hgderiv_coe, hgK_deriv_eval, hb₀_div, hfderiv_coe]
  have hw_geval : w ((g.eval b₀ : ValRing v) : K) < 1 := by
    rw [hgeval_b₀, w.map_mul, map_pow, hwt, one_pow, one_mul]
    exact hw_eval
  have hw_gderiv : w ((g.derivative.eval b₀ : ValRing v) : K) = 1 := by
    rw [hgderiv_b₀, w.map_mul, map_pow, hwt, one_pow, one_mul]
    exact hw_deriv
  have hgderiv_ne : g.derivative.eval b₀ ≠ 0 := by
    intro h0
    have hK0 : ((g.derivative.eval b₀ : ValRing v) : K) = 0 := by rw [h0]; rfl
    rw [hK0, w.map_zero] at hw_gderiv
    exact zero_ne_one hw_gderiv
  have hw_gderiv_sq : w (((g.derivative.eval b₀ : ValRing v) : K) ^ 2) = 1 := by
    rw [map_pow, hw_gderiv, one_pow]
  have hlt_nh : v ((g.eval b₀ : ValRing v) : K) < v ((g.derivative.eval b₀ : ValRing v) : K) ^ 2 := by
    rw [← map_pow]
    exact val_lt_of_coarsenValuation_lt_one_of_eq_one Δ v hΔ hw_geval hw_gderiv_sq
  obtain ⟨b, hb_root, _, hb_val, _⟩ :=
    HigherRV.newton_hensel_lift_with_val v g b₀ hgderiv_ne hlt_nh
  let aK : K := (b : K) / t
  have haK_sub_lt : w (aK - (a₀ : K)) < 1 := by
    have hdiff : aK - (a₀ : K) = ((b : K) - (b₀ : K)) / t := by
      change (b : K) / t - (a₀ : K) = ((b : K) - t * (a₀ : K)) / t
      field_simp [ht_ne]
    rw [hdiff, map_div₀, hwt, div_one, coarsenValuation_apply, hb_val, map_div₀]
    change w ((g.eval b₀ : ValRing v) : K) / w ((g.derivative.eval b₀ : ValRing v) : K) < 1
    rw [hw_gderiv, div_one]
    exact hw_geval
  have haK_mem : aK ∈ ValRing w := by
    rw [mem_valRing_iff]
    have hsplit : aK = (aK - (a₀ : K)) + (a₀ : K) := (sub_add_cancel aK (a₀ : K)).symm
    rw [hsplit]
    exact (w.map_add _ _).trans (max_le haK_sub_lt.le a₀.2)
  let a : ValRing w := ⟨aK, haK_mem⟩
  refine ⟨a, ?_, (mem_maxIdeal_iff w (a - a₀)).mpr haK_sub_lt⟩
  change f.eval a = 0
  apply Subtype.ext
  rw [hfeval_coe]
  have hgb0 : gK.eval (b : K) = 0 := by
    rw [← hgeval_coe]
    have hr : g.eval b = 0 := hb_root
    rw [hr]; rfl
  rw [hgK_eval] at hgb0
  rcases mul_eq_zero.mp hgb0 with htd0 | hfa0
  · exact absurd htd0 (pow_ne_zero d ht_ne)
  · exact hfa0

/-- **Divisibility of the Coarsened Value Group of a $\mathbb{Z}$-Group:**
If `γ₀ ∈ Δ` and every element of `ValGroup Γ₀` differs from an `n`-th power by a power of `γ₀`
(the $\mathbb{Z}$-group congruence property, satisfied by $\Gamma_N \models \mathrm{Th}(\mathbb{Z})$
for every $N \succ \mathbb{F}_p((t))$), then `CoarseGroup Δ hΔ` is `n`-divisible! -/
theorem coarseGroup_divisible_of_zGroup_step (hΔ : IsMulConvex Δ)
    (γ₀ : ValGroup Γ₀) (hγ₀ : γ₀ ∈ Δ) (n : ℕ)
    (hz : ∀ x : ValGroup Γ₀, ∃ r : ℤ, ∃ y : ValGroup Γ₀, x = γ₀ ^ r * y ^ n) :
    ∀ q : CoarseGroup Δ hΔ, ∃ u : CoarseGroup Δ hΔ, u ^ n = q := by
  intro q
  obtain ⟨x, rfl⟩ := CoarseGroup.ofValGroup_surjective Δ hΔ q
  obtain ⟨r, y, rfl⟩ := hz x
  refine ⟨CoarseGroup.ofValGroup Δ hΔ y, ?_⟩
  rw [map_mul, map_zpow, (CoarseGroup.ofValGroup_eq_one_iff (hΔ := hΔ) γ₀).mpr hγ₀,
    one_zpow, one_mul, map_pow]

end ConvexCoarsening

/-! ## Section 2: Jahnke–Kartas Small-Different Lemma & Coarsened Unramifiedness -/

section JahnkeKartasSmallDifferent

variable {K : Type u} [Field K] {E : Type u} [Field E] [Algebra K E]
variable {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

/-- The Frobenius ring automorphism `K ≃+* K` of a perfect field `K` of prime characteristic `p`. -/
noncomputable def frobEquiv (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hperf : Function.Surjective (frobenius K p)) : K ≃+* K :=
  RingEquiv.ofBijective (frobenius K p) ⟨(frobenius K p).injective, hperf⟩

/-- The inverse Frobenius automorphism `x ↦ x^(1/p)` on a perfect field `K` of char `p`. -/
noncomputable def invFrob (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hperf : Function.Surjective (frobenius K p)) : K ≃+* K :=
  (frobEquiv K p hperf).symm

theorem invFrob_pow_prime (p : ℕ) [Fact p.Prime] [CharP K p]
    (hperf : Function.Surjective (frobenius K p)) (x : K) :
    (invFrob K p hperf x) ^ p = x := by
  change (frobEquiv K p hperf) ((frobEquiv K p hperf).symm x) = x
  exact (frobEquiv K p hperf).apply_symm_apply x

/-- Iterated inverse Frobenius automorphism `x ↦ x^(1/p^r)` as a ring automorphism `K ≃+* K`. -/
noncomputable def invFrobPow (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hperf : Function.Surjective (frobenius K p)) : ℕ → K ≃+* K
  | 0 => RingEquiv.refl K
  | r + 1 => (invFrobPow K p hperf r).trans (invFrob K p hperf)

theorem invFrobPow_pow (p : ℕ) [Fact p.Prime] [CharP K p]
    (hperf : Function.Surjective (frobenius K p)) :
    ∀ (r : ℕ) (x : K), (invFrobPow K p hperf r x) ^ (p ^ r) = x
  | 0, x => by simp [invFrobPow]
  | r + 1, x => by
    change (invFrob K p hperf (invFrobPow K p hperf r x)) ^ (p ^ (r + 1)) = x
    rw [pow_succ', pow_mul, invFrob_pow_prime p hperf, invFrobPow_pow p hperf r x]

/-- Iterated Frobenius power on a field `E` of characteristic `p`: `x ↦ x^(p^r)` is a ring hom. -/
def frobPowHom (E : Type u) [CommSemiring E] (p : ℕ) [Fact p.Prime] [CharP E p] :
    ℕ → E →+* E
  | 0 => RingHom.id E
  | r + 1 => (frobenius E p).comp (frobPowHom E p r)

theorem frobPowHom_apply {E : Type u} [CommSemiring E] (p : ℕ) [Fact p.Prime] [CharP E p] :
    ∀ (r : ℕ) (x : E), frobPowHom E p r x = x ^ (p ^ r)
  | 0, x => by simp [frobPowHom]
  | r + 1, x => by
    change (frobPowHom E p r x) ^ p = x ^ (p ^ (r + 1))
    rw [frobPowHom_apply p r x, ← pow_mul, ← pow_succ]

/-- Every element of a perfect field `E` of char `p` has a `p^r`-th root. -/
theorem exists_pow_prime_pow_eq (p : ℕ) [Fact p.Prime] [CharP E p]
    (hperfE : Function.Surjective (frobenius E p)) (r : ℕ) (u : E) :
    ∃ w : E, w ^ (p ^ r) = u :=
  ⟨invFrobPow E p hperfE r u, invFrobPow_pow p hperfE r u⟩

/-- The `r`-th Frobenius-root polynomial `f^{(r)} = f.map (invFrobPow r)` obtained by taking
`p^r`-th roots of all coefficients of `f ∈ K[X]`. -/
noncomputable def polyFrobRoot (p : ℕ) [Fact p.Prime] [CharP K p]
    (hperf : Function.Surjective (frobenius K p)) (r : ℕ) (f : Polynomial K) : Polynomial K :=
  f.map (invFrobPow K p hperf r).toRingHom

theorem polyFrobRoot_monic (p : ℕ) [Fact p.Prime] [CharP K p]
    (hperf : Function.Surjective (frobenius K p)) (r : ℕ) {f : Polynomial K} (hf : f.Monic) :
    (polyFrobRoot p hperf r f).Monic :=
  hf.map (invFrobPow K p hperf r).toRingHom

theorem polyFrobRoot_natDegree (p : ℕ) [Fact p.Prime] [CharP K p]
    (hperf : Function.Surjective (frobenius K p)) (r : ℕ) (f : Polynomial K) :
    (polyFrobRoot p hperf r f).natDegree = f.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (invFrobPow K p hperf r).injective f

theorem polyFrobRoot_irreducible (p : ℕ) [Fact p.Prime] [CharP K p]
    (hperf : Function.Surjective (frobenius K p)) (r : ℕ) {f : Polynomial K}
    (hf : Irreducible f) :
    Irreducible (polyFrobRoot p hperf r f) := by
  let e : K ≃+* K := invFrobPow K p hperf r
  have hback : ∀ g : Polynomial K, (g.map e.toRingHom).map e.symm.toRingHom = g := fun g => by
    rw [Polynomial.map_map]
    have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id K := by
      ext x; exact e.symm_apply_apply x
    rw [hcomp, Polynomial.map_id]
  have hfwd : ∀ g : Polynomial K, (g.map e.symm.toRingHom).map e.toRingHom = g := fun g => by
    rw [Polynomial.map_map]
    have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id K := by
      ext x; exact e.apply_symm_apply x
    rw [hcomp, Polynomial.map_id]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 : IsUnit ((f.map e.toRingHom).map e.symm.toRingHom) :=
      RingHom.isUnit_map (Polynomial.mapRingHom e.symm.toRingHom) hu
    rw [hback] at h1
    exact hf.not_isUnit h1
  · intro a b hab
    unfold polyFrobRoot at hab
    have hfac : f = a.map e.symm.toRingHom * b.map e.symm.toRingHom := by
      have h1 := congrArg (Polynomial.map e.symm.toRingHom) hab
      rw [hback f, Polynomial.map_mul] at h1
      exact h1
    rcases hf.isUnit_or_isUnit hfac with ha | hb
    · left
      have h1 : IsUnit ((a.map e.symm.toRingHom).map e.toRingHom) :=
        RingHom.isUnit_map (Polynomial.mapRingHom e.toRingHom) ha
      rwa [hfwd a] at h1
    · right
      have h1 : IsUnit ((b.map e.symm.toRingHom).map e.toRingHom) :=
        RingHom.isUnit_map (Polynomial.mapRingHom e.toRingHom) hb
      rwa [hfwd b] at h1

theorem polyFrobRoot_derivative (p : ℕ) [Fact p.Prime] [CharP K p]
    (hperf : Function.Surjective (frobenius K p)) (r : ℕ) (f : Polynomial K) :
    (polyFrobRoot p hperf r f).derivative = polyFrobRoot p hperf r f.derivative :=
  Polynomial.derivative_map f (invFrobPow K p hperf r).toRingHom

/-- **Frobenius-Root Evaluation Identity:**
For any `f ∈ K[X]` and `w ∈ E` in a char-`p` extension `E/K`,
`(f^{(r)}(w))^(p^r) = f(w^(p^r))`. -/
theorem aeval_polyFrobRoot_pow (p : ℕ) [Fact p.Prime] [CharP K p] [CharP E p]
    (hperf : Function.Surjective (frobenius K p)) (r : ℕ) (f : Polynomial K) (w : E) :
    (Polynomial.aeval w (polyFrobRoot p hperf r f)) ^ (p ^ r) =
      Polynomial.aeval (w ^ (p ^ r)) f := by
  rw [← frobPowHom_apply p r]
  unfold polyFrobRoot
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
  have hhom := Polynomial.hom_eval₂ f ((algebraMap K E).comp (invFrobPow K p hperf r).toRingHom)
    (frobPowHom E p r) w
  rw [hhom]
  congr 1
  · ext c
    simp only [RingHom.coe_comp, Function.comp_apply, frobPowHom_apply,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← map_pow (algebraMap K E), invFrobPow_pow]
  · exact frobPowHom_apply p r w

/-- **Jahnke–Kartas Derivative Contraction Identity (core of Lemma 4.1.1 of `arXiv:2304.05881`):**
For any `f ∈ K[X]` and `w ∈ E` with `w^(p^r) = u`,
`((f^{(r)})'(w))^(p^r) = f'(u)`! -/
theorem aeval_derivative_polyFrobRoot_pow (p : ℕ) [Fact p.Prime] [CharP K p] [CharP E p]
    (hperf : Function.Surjective (frobenius K p)) (r : ℕ) (f : Polynomial K) {u w : E}
    (hw : w ^ (p ^ r) = u) :
    (Polynomial.aeval w (polyFrobRoot p hperf r f).derivative) ^ (p ^ r) =
      Polynomial.aeval u f.derivative := by
  rw [polyFrobRoot_derivative, aeval_polyFrobRoot_pow, hw]

/-- Integrality of `polyFrobRoot`: if `f ∈ O_K[X]`, then `f^{(r)} ∈ O_K[X]`. -/
theorem polyFrobRoot_coeff_val_le_one (v : Valuation K Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (hperf : Function.Surjective (frobenius K p)) (r : ℕ) {f : Polynomial K}
    (hf_int : ∀ i : ℕ, v (f.coeff i) ≤ 1) :
    ∀ i : ℕ, v ((polyFrobRoot p hperf r f).coeff i) ≤ 1 := by
  intro i
  rw [polyFrobRoot, Polynomial.coeff_map]
  apply le_one_of_pow_le_one_val (pow_ne_zero r hp.out.ne_zero)
  rw [← map_pow]
  change v ((invFrobPow K p hperf r (f.coeff i)) ^ (p ^ r)) ≤ 1
  rw [invFrobPow_pow]
  exact hf_int i

/-- Valuation of an integral polynomial evaluated at an integral element is `≤ 1`. -/
theorem val_aeval_le_one (v : Valuation K Γ₀) (vE : Valuation E Γ₀)
    (hv_ext : ∀ x : K, vE (algebraMap K E x) = v x)
    {g : Polynomial K} (hg : ∀ i : ℕ, v (g.coeff i) ≤ 1) {w : E} (hw : vE w ≤ 1) :
    vE (Polynomial.aeval w g) ≤ 1 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  have hsum : ∀ (s : Finset ℕ) (F : ℕ → E), (∀ i ∈ s, vE (F i) ≤ 1) → vE (∑ i ∈ s, F i) ≤ 1 := by
    intro s F hF
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (vE.map_add _ _).trans
        (max_le (hF a (Finset.mem_insert_self a s)) (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)))
  refine hsum _ _ fun i _ => ?_
  rw [vE.map_mul, hv_ext, map_pow]
  exact mul_le_one' (hg i) (pow_le_one' hw i)

/-- Integral derivative valuation bound: `g ∈ O_K[X]` and `w ∈ O_E` imply `vE (g'(w)) ≤ 1`. -/
theorem val_deriv_aeval_le_one (v : Valuation K Γ₀) (vE : Valuation E Γ₀)
    (hv_ext : ∀ x : K, vE (algebraMap K E x) = v x)
    {g : Polynomial K} (hg : ∀ i : ℕ, v (g.coeff i) ≤ 1) {w : E} (hw : vE w ≤ 1) :
    vE (Polynomial.aeval w g.derivative) ≤ 1 := by
  refine val_aeval_le_one v vE hv_ext (fun i => ?_) hw
  rw [Polynomial.coeff_derivative, v.map_mul]
  exact mul_le_one' (hg (i + 1)) (by simpa using ((i + 1 : ℕ) : ValRing v).2)

/-- **Valuation Contraction Formula (`val_deriv_polyFrobRoot`):**
`vE ((f^{(r)})'(w)) ^ (p ^ r) = vE (f'(u))` whenever `w^(p^r) = u`. -/
theorem val_deriv_polyFrobRoot (vE : Valuation E Γ₀) (p : ℕ) [Fact p.Prime] [CharP K p] [CharP E p]
    (hperf : Function.Surjective (frobenius K p)) (r : ℕ) (f : Polynomial K) {u w : E}
    (hw : w ^ (p ^ r) = u) :
    vE (Polynomial.aeval w (polyFrobRoot p hperf r f).derivative) ^ (p ^ r) =
      vE (Polynomial.aeval u f.derivative) := by
  rw [← map_pow, aeval_derivative_polyFrobRoot_pow p hperf r f hw]

/-- Primitivity preservation under taking `p^r`-th roots: if `K[u] = E` and `w^(p^r) = u`, then
`K[w] = E`. -/
theorem adjoin_eq_top_of_pow_eq {u w : E} {m : ℕ} (hu : Algebra.adjoin K ({u} : Set E) = ⊤)
    (hw : w ^ m = u) :
    Algebra.adjoin K ({w} : Set E) = ⊤ := by
  rw [eq_top_iff, ← hu, Algebra.adjoin_le_iff]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  rw [← hw]
  exact pow_mem (Algebra.subset_adjoin (Set.mem_singleton w)) m

/-- **Jahnke–Kartas Small-Different Theorem (Lemma 4.1.1 of `arXiv:2304.05881`):**
Let `(K, v)` be a perfect valued field of characteristic `p` with a cofinal element `t ∈ K`
(`0 < v t < 1`, `∀ γ > 0, ∃ m, (v t)^m ≤ γ`), and let `(E, vE)` be a perfect valued extension
of `(K, v)`. For EVERY monic integral polynomial `f ∈ O_K[X]` and EVERY integral separable root
`u ∈ O_E` (`f(u) = 0`, `f'(u) ≠ 0`), there exist `r : ℕ`, a monic integral polynomial
`g = f^{(r)} ∈ O_K[X]` (preserving degree, irreducibility, and primitivity), and an integral root
`w ∈ O_E` with `w^(p^r) = u` and:
$$v(t) \le v_E(g'(w)) \le 1.$$ -/
theorem jahnke_kartas_small_different
    (v : Valuation K Γ₀) (vE : Valuation E Γ₀)
    (hv_ext : ∀ x : K, vE (algebraMap K E x) = v x)
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [CharP E p]
    (hperfK : Function.Surjective (frobenius K p))
    (hperfE : Function.Surjective (frobenius E p))
    (t : K) (ht_lt : v t < 1)
    (hcof : ∀ γ : Γ₀, 0 < γ → ∃ m : ℕ, (v t) ^ m ≤ γ)
    (f : Polynomial K) (hf_monic : f.Monic) (hf_int : ∀ i, v (f.coeff i) ≤ 1)
    (u : E) (hu_int : vE u ≤ 1) (hu_root : Polynomial.aeval u f = 0)
    (hu_sep : Polynomial.aeval u f.derivative ≠ 0) :
    ∃ (r : ℕ) (g : Polynomial K) (w : E),
      g = polyFrobRoot p hperfK r f ∧
      g.Monic ∧
      g.natDegree = f.natDegree ∧
      (∀ i, v (g.coeff i) ≤ 1) ∧
      (Irreducible f → Irreducible g) ∧
      w ^ (p ^ r) = u ∧
      vE w ≤ 1 ∧
      Polynomial.aeval w g = 0 ∧
      (Algebra.adjoin K ({u} : Set E) = ⊤ → Algebra.adjoin K ({w} : Set E) = ⊤) ∧
      v t ≤ vE (Polynomial.aeval w g.derivative) ∧
      vE (Polynomial.aeval w g.derivative) ≤ 1 := by
  have hderiv_pos : 0 < vE (Polynomial.aeval u f.derivative) :=
    zero_lt_iff.mpr (vE.ne_zero_iff.mpr hu_sep)
  obtain ⟨m, hm⟩ := hcof _ hderiv_pos
  obtain ⟨w, hw⟩ := exists_pow_prime_pow_eq p hperfE m u
  let g := polyFrobRoot p hperfK m f
  have hg_int : ∀ i, v (g.coeff i) ≤ 1 := polyFrobRoot_coeff_val_le_one v p hperfK m hf_int
  have hw_int : vE w ≤ 1 := by
    apply le_one_of_pow_le_one_val (pow_ne_zero m hp.out.ne_zero)
    rw [← map_pow, hw]
    exact hu_int
  have hw_root : Polynomial.aeval w g = 0 := by
    have hpow0 : (Polynomial.aeval w g) ^ (p ^ m) = 0 := by
      rw [aeval_polyFrobRoot_pow p hperfK m f w, hw, hu_root]
    exact eq_zero_of_pow_eq_zero hpow0
  have hpm_ge : m ≤ p ^ m := (Nat.lt_pow_self hp.out.one_lt).le
  have hvt_pow_le : (v t) ^ (p ^ m) ≤ (v t) ^ m := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hpm_ge
    rw [hk, pow_add]
    calc (v t) ^ m * (v t) ^ k ≤ (v t) ^ m * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one' ht_lt.le k) zero_le
      _ = (v t) ^ m := mul_one _
  have hderiv_lo : v t ≤ vE (Polynomial.aeval w g.derivative) := by
    apply le_of_pow_le_pow_left_val (pow_ne_zero m hp.out.ne_zero)
    rw [val_deriv_polyFrobRoot vE p hperfK m f hw]
    exact hvt_pow_le.trans hm
  have hderiv_hi : vE (Polynomial.aeval w g.derivative) ≤ 1 :=
    val_deriv_aeval_le_one v vE hv_ext hg_int hw_int
  exact ⟨m, g, w, rfl, polyFrobRoot_monic p hperfK m hf_monic,
    polyFrobRoot_natDegree p hperfK m f, hg_int,
    fun hirr => polyFrobRoot_irreducible p hperfK m hirr,
    hw, hw_int, hw_root, fun hprim => adjoin_eq_top_of_pow_eq hprim hw,
    hderiv_lo, hderiv_hi⟩

/-- Lift an integral polynomial `g : Polynomial K` (`∀ i, v (g.coeff i) ≤ 1`) to `Polynomial (ValRing v)`. -/
noncomputable def liftPolyToValRing (v : Valuation K Γ₀) (g : Polynomial K)
    (hg : ∀ i, v (g.coeff i) ≤ 1) : Polynomial (ValRing v) :=
  ∑ i ∈ Finset.range (g.natDegree + 1), C ⟨g.coeff i, hg i⟩ * X ^ i

theorem liftPolyToValRing_map (v : Valuation K Γ₀) (g : Polynomial K)
    (hg : ∀ i, v (g.coeff i) ≤ 1) :
    (liftPolyToValRing v g hg).map (ValRing v).subtype = g := by
  unfold liftPolyToValRing
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]
  exact g.as_sum_range_C_mul_X_pow.symm

/-- **Jahnke–Kartas Coarsened Simple-Root Reduction Theorem (Lemma 4.1.2 of `arXiv:2304.05881`):**
Under any convex-subgroup coarsening `w_K = coarsenValuation Δ v hΔ`, `w_E = coarsenValuation Δ vE hΔ`
with `v t ∈ Δ`, the small-different polynomial `g` and root `w_0` satisfy:
1. `g ∈ O_{w_K}[X]` and `w_0 ∈ O_{w_E}`,
2. **`w_E (g'(w_0)) = 1`** (the derivative is a coarsened unit!),
3. The reduced polynomial of `g` mod `MaxIdeal w_K` vanishes at `resMap w_E w_0` AND has
   **nonzero derivative** at `resMap w_E w_0` (a simple root in the coarsened residue field!). -/
theorem jahnke_kartas_coarse_unramified_step
    (v : Valuation K Γ₀) (vE : Valuation E Γ₀)
    (hv_ext : ∀ x : K, vE (algebraMap K E x) = v x)
    (Δ : Subgroup (ValGroup Γ₀)) (hΔ : IsMulConvex Δ)
    (t : K) (ht0 : v t ≠ 0) (htΔ : Units.mk0 (v t) ht0 ∈ Δ)
    (g : Polynomial K) (hg_int : ∀ i, v (g.coeff i) ≤ 1)
    (w₀ : E) (hw₀_int : vE w₀ ≤ 1) (hw₀_root : Polynomial.aeval w₀ g = 0)
    (hlo : v t ≤ vE (Polynomial.aeval w₀ g.derivative))
    (hhi : vE (Polynomial.aeval w₀ g.derivative) ≤ 1) :
    let wK := coarsenValuation Δ v hΔ
    let wE := coarsenValuation Δ vE hΔ
    (∀ i, wK (g.coeff i) ≤ 1) ∧
    wE w₀ ≤ 1 ∧
    wE (Polynomial.aeval w₀ g.derivative) = 1 ∧
    (∀ (hgW : ∀ i, wK (g.coeff i) ≤ 1) (hwW : wE w₀ ≤ 1),
      let φ : ValRing wK →+* ResField wE :=
        (resMap wE).comp
          { toFun := fun a => ⟨algebraMap K E (a : K), by
              change coarseValMap Δ hΔ (vE (algebraMap K E (a : K))) ≤ 1
              rw [hv_ext]; exact a.2⟩
            map_one' := by ext; simp
            map_mul' := fun _ _ => by ext; simp
            map_zero' := by ext; simp
            map_add' := fun _ _ => by ext; simp }
      (liftPolyToValRing wK g hgW).eval₂ φ (resMap wE ⟨w₀, hwW⟩) = 0 ∧
      (liftPolyToValRing wK g hgW).derivative.eval₂ φ (resMap wE ⟨w₀, hwW⟩) ≠ 0) := by
  intro wK wE
  have hgW : ∀ i, wK (g.coeff i) ≤ 1 := fun i => valRing_le_valRing_coarsenValuation Δ v hΔ (hg_int i)
  have hwW : wE w₀ ≤ 1 := valRing_le_valRing_coarsenValuation Δ vE hΔ hw₀_int
  have hderiv_unit : wE (Polynomial.aeval w₀ g.derivative) = 1 :=
    coarsenValuation_eq_one_of_le_le Δ vE hΔ htΔ hlo hhi
  refine ⟨hgW, hwW, hderiv_unit, fun hgW' hwW' => ?_⟩
  intro φ
  let ι : ValRing wK →+* ValRing wE :=
    { toFun := fun a => ⟨algebraMap K E (a : K), by
        change coarseValMap Δ hΔ (vE (algebraMap K E (a : K))) ≤ 1
        rw [hv_ext]; exact a.2⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp }
  have hφ_eq : φ = (resMap wE).comp ι := rfl
  let gW : Polynomial (ValRing wK) := liftPolyToValRing wK g hgW'
  have hgW_map : gW.map (ValRing wK).subtype = g := liftPolyToValRing_map wK g hgW'
  let w₀O : ValRing wE := ⟨w₀, hwW'⟩
  have hval_eval : ((gW.eval₂ ι w₀O : ValRing wE) : E) = Polynomial.aeval w₀ g := by
    have h1 := Polynomial.hom_eval₂ gW ι (ValRing wE).subtype w₀O
    have hcomp : (ValRing wE).subtype.comp ι = (algebraMap K E).comp (ValRing wK).subtype := by
      ext a; rfl
    change (ValRing wE).subtype (gW.eval₂ ι w₀O) = _
    rw [h1, hcomp, ← Polynomial.eval₂_map, hgW_map, Polynomial.aeval_def]
    rfl
  have hval_deriv : ((gW.derivative.eval₂ ι w₀O : ValRing wE) : E) =
      Polynomial.aeval w₀ g.derivative := by
    have h1 := Polynomial.hom_eval₂ gW.derivative ι (ValRing wE).subtype w₀O
    have hcomp : (ValRing wE).subtype.comp ι = (algebraMap K E).comp (ValRing wK).subtype := by
      ext a; rfl
    change (ValRing wE).subtype (gW.derivative.eval₂ ι w₀O) = _
    rw [h1, hcomp, ← Polynomial.eval₂_map, ← Polynomial.derivative_map, hgW_map, Polynomial.aeval_def]
    rfl
  constructor
  · rw [hφ_eq, ← Polynomial.hom_eval₂]
    have hzero : gW.eval₂ ι w₀O = 0 := Subtype.ext (by rw [hval_eval, hw₀_root]; rfl)
    rw [hzero, map_zero]
  · rw [hφ_eq, ← Polynomial.hom_eval₂, resMap_ne_zero_iff, hval_deriv]
    exact hderiv_unit

end JahnkeKartasSmallDifferent

/-! ## Section 3: Attack 1 Exact Obstruction in the Truncation Ring $R_1 = k[t^{1/p^\infty}]/(t)$ -/

section TruncationRingAS

variable {k : Type u} [Field k]

/-- Characteristic `p` lifts from `k` to `AddMonoidAlgebra k ℚ`. -/
private theorem charP_addMonoidAlgebra_rat (p : ℕ) [CharP k p] :
    CharP (AddMonoidAlgebra k ℚ) p := by
  refine ⟨fun n => ?_⟩
  rw [← CharP.cast_eq_zero_iff k p n]
  have hcast : ((n : AddMonoidAlgebra k ℚ)) = AddMonoidAlgebra.single (0 : ℚ) (n : k) := by
    let φ : k →+* AddMonoidAlgebra k ℚ := AddMonoidAlgebra.singleZeroRingHom
    rw [← map_natCast φ]
    rfl
  constructor
  · intro h
    rw [hcast] at h
    have h0 := congrArg (fun f : AddMonoidAlgebra k ℚ => f.coeff 0) h
    simpa using h0
  · intro h
    rw [hcast, h, AddMonoidAlgebra.single_zero]

/-- Coefficient of `(single a 1 * Z)` at `b` in `AddMonoidAlgebra k ℚ` equals `Z.coeff (b - a)`. -/
private theorem addMonoidAlgebra_single_one_mul_coeff (a b : ℚ) (Z : AddMonoidAlgebra k ℚ) :
    (AddMonoidAlgebra.single a (1 : k) * Z).coeff b = Z.coeff (b - a) := by
  rw [mul_comm, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg]

/-- Decomposition of any element of `AddMonoidAlgebra k ℚ` as a finite sum of `single r (Z.coeff r)`. -/
private theorem addMonoidAlgebra_eq_sum_single (Z : AddMonoidAlgebra k ℚ) :
    Z = ∑ r ∈ Z.coeff.support, AddMonoidAlgebra.single r (Z.coeff r) := by
  apply AddMonoidAlgebra.coeff_injective
  change Z.coeff = AddMonoidAlgebra.coeffAddEquiv (∑ r ∈ Z.coeff.support, AddMonoidAlgebra.single r (Z.coeff r))
  rw [map_sum]
  exact (Finsupp.sum_single Z.coeff).symm

/-- Coefficient of `Z ^ p` at `(p : ℚ) * q` in `AddMonoidAlgebra k ℚ` equals `(Z.coeff q) ^ p`
when `[CharP k p]` and `p` is prime! -/
private theorem addMonoidAlgebra_pow_prime_coeff (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (Z : AddMonoidAlgebra k ℚ) (q : ℚ) :
    (Z ^ p).coeff ((p : ℚ) * q) = (Z.coeff q) ^ p := by
  have : CharP (AddMonoidAlgebra k ℚ) p := charP_addMonoidAlgebra_rat p
  have hdecomp : Z = ∑ r ∈ Z.coeff.support, AddMonoidAlgebra.single r (Z.coeff r) :=
    addMonoidAlgebra_eq_sum_single Z
  have hpow : Z ^ p =
      ∑ r ∈ Z.coeff.support, AddMonoidAlgebra.single ((p : ℚ) * r) ((Z.coeff r) ^ p) := by
    have h1 : Z ^ p = frobenius (AddMonoidAlgebra k ℚ) p Z := rfl
    conv_lhs => rw [h1, hdecomp, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    change (AddMonoidAlgebra.single r (Z.coeff r)) ^ p = _
    rw [AddMonoidAlgebra.single_pow, nsmul_eq_mul]
  have hcoeff_sum : (Z ^ p).coeff ((p : ℚ) * q) =
      ∑ r ∈ Z.coeff.support, (AddMonoidAlgebra.single ((p : ℚ) * r) ((Z.coeff r) ^ p)).coeff ((p : ℚ) * q) := by
    have h1 : (Z ^ p).coeff =
        ∑ r ∈ Z.coeff.support, (AddMonoidAlgebra.single ((p : ℚ) * r) ((Z.coeff r) ^ p)).coeff := by
      change AddMonoidAlgebra.coeffAddEquiv (Z ^ p) = _
      rw [hpow, map_sum]
      rfl
    rw [h1]
    exact map_sum (Finsupp.applyAddHom ((p : ℚ) * q)) _ _
  rw [hcoeff_sum]
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  by_cases hq : q ∈ Z.coeff.support
  · rw [Finset.sum_eq_single q]
    · simp
    · intro r _ hrq
      have hne : (p : ℚ) * r ≠ (p : ℚ) * q := fun h => hrq (mul_left_cancel₀ hpq h)
      simp [hne]
    · intro hnot; exact absurd hq hnot
  · have hZq : Z.coeff q = 0 := Finsupp.notMem_support_iff.mp hq
    rw [hZq, zero_pow hp.out.ne_zero]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrq : r ≠ q := fun heq => hq (heq ▸ hr)
    have hne : (p : ℚ) * r ≠ (p : ℚ) * q := fun h => hrq (mul_left_cancel₀ hpq h)
    simp [hne]

/-- **Attack 1 Exact Truncation-Ring Obstruction (`not_exists_as_root_truncation_ring`):**
In the finitely-supported characteristic-$p$ truncation ring
$R_1(k, p) = k[t^{\mathbb{Q}_{\ge 0}}] / (t^{\ge 1})$ (and in particular in
$\mathcal{O}_L/t\mathcal{O}_L = \mathbb{F}_p[t^{1/p^\infty}]/(t)$), the Artin–Schreier
equation $Z^p - t^{1 - 1/p} Z \equiv 1 \pmod{t^{\ge 1}}$ has **NO** finitely-supported solution!

Every hypothetical solution is forced to have nonzero coefficient at every exponent
$\gamma_m = \frac{1}{p} - \frac{1}{p^{m+1}} \in [0, 1/p)$ ($m = 0, 1, 2, \dots$), contradicting
finiteness of `Z.coeff.support`. By contrast, in the tame Hahn truncation
$\mathcal{O}_{\mathbb{F}_p((t^{\mathbb{Z}[1/p]}))}/t\mathcal{O}$, the well-ordered series
$\sum_{m=0}^\infty t^{\gamma_m}$ solves the equation! -/
theorem not_exists_as_root_truncation_ring (p : ℕ) [hp : Fact p.Prime] [CharP k p] :
    ¬ ∃ Z : AddMonoidAlgebra k ℚ,
        (∀ q ∈ Z.coeff.support, 0 ≤ q) ∧
        (∀ q : ℚ, q < 1 →
          (Z ^ p - AddMonoidAlgebra.single (1 - (1 : ℚ) / p) (1 : k) * Z - 1).coeff q = 0) := by
  rintro ⟨Z, hZ_nonneg, hZ_eq⟩
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
  have hp_gt1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  let γ : ℕ → ℚ := fun m => (1 : ℚ) / p - (1 : ℚ) / (p : ℚ) ^ (m + 1)
  have hγ_strictMono : StrictMono γ := by
    intro a b hab
    dsimp only [γ]
    have hpow : (p : ℚ) ^ (a + 1) < (p : ℚ) ^ (b + 1) :=
      pow_lt_pow_right₀ hp_gt1 (by omega)
    have hinv : (1 : ℚ) / (p : ℚ) ^ (b + 1) < (1 : ℚ) / (p : ℚ) ^ (a + 1) :=
      one_div_lt_one_div_of_lt (pow_pos hp_pos (a + 1)) hpow
    linarith
  have hmem : ∀ m : ℕ, γ m ∈ Z.coeff.support := by
    intro m
    induction m with
    | zero =>
      have hγ0 : γ 0 = 0 := by simp [γ]
      rw [hγ0, Finsupp.mem_support_iff]
      have h0 := hZ_eq 0 (by norm_num)
      simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply] at h0
      have hpow0 : (Z ^ p).coeff 0 = (Z.coeff 0) ^ p := by
        simpa using addMonoidAlgebra_pow_prime_coeff p Z 0
      have hmul0 : (AddMonoidAlgebra.single (1 - (1 : ℚ) / p) (1 : k) * Z).coeff 0 = 0 := by
        rw [addMonoidAlgebra_single_one_mul_coeff]
        by_contra hnz
        have hmem0 : (0 : ℚ) - (1 - (1 : ℚ) / p) ∈ Z.coeff.support :=
          Finsupp.mem_support_iff.mpr hnz
        have hnn := hZ_nonneg _ hmem0
        have h1p : (1 : ℚ) / p < 1 := (div_lt_one hp_pos).mpr hp_gt1
        linarith
      have hone0 : (1 : AddMonoidAlgebra k ℚ).coeff 0 = 1 := by
        change (AddMonoidAlgebra.single (0 : ℚ) (1 : k)).coeff 0 = 1
        simp
      rw [hpow0, hmul0, hone0] at h0
      intro hZ0
      rw [hZ0, zero_pow hp.out.ne_zero] at h0
      simp at h0
    | succ m ih =>
      rw [Finsupp.mem_support_iff] at ih ⊢
      let e : ℚ := 1 - (1 : ℚ) / (p : ℚ) ^ (m + 1)
      have he_lt1 : e < 1 := by
        dsimp only [e]
        have hpos : (0 : ℚ) < (1 : ℚ) / (p : ℚ) ^ (m + 1) :=
          div_pos one_pos (pow_pos hp_pos (m + 1))
        linarith
      have he_pos : 0 < e := by
        dsimp only [e]
        have h1 : (1 : ℚ) < (p : ℚ) ^ (m + 1) := one_lt_pow₀ hp_gt1 (Nat.succ_ne_zero m)
        have hlt : (1 : ℚ) / (p : ℚ) ^ (m + 1) < 1 := (div_lt_one (pow_pos hp_pos (m + 1))).mpr h1
        linarith
      have he_eq_mul : e = (p : ℚ) * γ (m + 1) := by
        dsimp only [e, γ]
        have hpow_ne : (p : ℚ) ^ (m + 1) ≠ 0 := pow_ne_zero _ hp_ne
        rw [pow_succ' (p : ℚ) (m + 1)]
        field_simp [hp_ne, hpow_ne]
      have he_sub : e - (1 - (1 : ℚ) / p) = γ m := by
        dsimp only [e, γ]
        ring
      have he0 := hZ_eq e he_lt1
      simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply] at he0
      have hpow_e : (Z ^ p).coeff e = (Z.coeff (γ (m + 1))) ^ p := by
        rw [he_eq_mul]
        exact addMonoidAlgebra_pow_prime_coeff p Z (γ (m + 1))
      have hmul_e : (AddMonoidAlgebra.single (1 - (1 : ℚ) / p) (1 : k) * Z).coeff e = Z.coeff (γ m) := by
        rw [addMonoidAlgebra_single_one_mul_coeff, he_sub]
      have hone_e : (1 : AddMonoidAlgebra k ℚ).coeff e = 0 := by
        change (AddMonoidAlgebra.single (0 : ℚ) (1 : k)).coeff e = 0
        simp [he_pos.ne]
      rw [hpow_e, hmul_e, hone_e, sub_zero, sub_eq_zero] at he0
      intro hZ_succ
      rw [hZ_succ, zero_pow hp.out.ne_zero] at he0
      exact ih he0.symm
  -- `γ : ℕ → ℚ` injects `ℕ` into the finite set `Z.coeff.support`, contradiction!
  have hsub : Set.range γ ⊆ (Z.coeff.support : Set ℚ) := by
    rintro _ ⟨m, rfl⟩
    exact Finset.mem_coe.mpr (hmem m)
  exact (Set.infinite_range_of_injective hγ_strictMono.injective)
    (Z.coeff.support.finite_toSet.subset hsub)

/-- **Exact Truncation-Cutoff Annihilator Criterion (`truncation_exact_annihilator_iff`):**
In any valued ring truncation $\mathcal{O} / \pi \mathcal{O}$ (`0 < v π < 1`, additive cutoff
$\gamma_0 = v(\pi)$), for an element `x ∈ O` (`v x < 1`, `v π < v x`) and integer `a ≥ 2`:
`x ^ a ∈ (π)` and `(∀ y ∈ O, y * x^(a-1) ∈ (π) ↔ y ∈ (x))` holds **if and only if**
`v x ^ a = v π` (in additive terms, `a * v(x) = v(π)` — i.e., `a ∣ v(π)` in `Γ`!).
This gives the parameter-free ring sentence $\Phi_\ell$ separating
$\mathcal{O}_L / t^\ell \mathcal{O}_L$ from $\mathcal{O}_L / t \mathcal{O}_L$ for every prime
$\ell \neq p$. -/
theorem truncation_exact_annihilator_iff
    {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (hv : Function.Surjective v)
    {π x : K} (hπ0 : π ≠ 0) (hx_lt : v x < 1) (hx_gt : v π < v x)
    {a : ℕ} (ha : 2 ≤ a) :
    (v (x ^ a) ≤ v π ∧ ∀ y : K, v y ≤ 1 → (v (y * x ^ (a - 1)) ≤ v π ↔ v y ≤ v x)) ↔
      v x ^ a = v π := by
  have hπ_pos : 0 < v π := zero_lt_iff.mpr (v.ne_zero_iff.mpr hπ0)
  have hx_pos : 0 < v x := hπ_pos.trans hx_gt
  have hx_ne : v x ≠ 0 := hx_pos.ne'
  have hpow_split : v x ^ a = v x * v x ^ (a - 1) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
  constructor
  · rintro ⟨hxa, hann⟩
    rw [map_pow] at hxa
    refine le_antisymm hxa ?_
    -- Apply `hann` to an element `y` of valuation `v π / v x ^ (a - 1)`!
    let γ : Γ₀ := v π / v x ^ (a - 1)
    have hpow_pos : 0 < v x ^ (a - 1) := pow_pos hx_pos (a - 1)
    have hγ_le_x : γ ≤ v x := by
      have hγ_le_one : γ ≤ 1 := by
        dsimp only [γ]
        rw [div_le_one₀ hpow_pos]
        by_contra hlt
        push Not at hlt
        have h1 := (hann 1 (by simp)).mp (by simpa [map_pow] using hlt.le)
        rw [v.map_one] at h1
        exact not_lt_of_ge h1 hx_lt
      obtain ⟨y, hy⟩ := hv γ
      have hy_le : v y ≤ 1 := hy.symm ▸ hγ_le_one
      have hmul : v (y * x ^ (a - 1)) ≤ v π := by
        rw [v.map_mul, map_pow, hy]
        dsimp only [γ]
        rw [div_mul_cancel₀ _ hpow_pos.ne']
      have hy_le_x := (hann y hy_le).mp hmul
      rwa [hy] at hy_le_x
    have hmul : γ * v x ^ (a - 1) ≤ v x * v x ^ (a - 1) :=
      mul_le_mul_of_nonneg_right hγ_le_x zero_le
    dsimp only [γ] at hmul
    rw [div_mul_cancel₀ _ hpow_pos.ne', ← hpow_split] at hmul
    exact hmul
  · intro heq
    refine ⟨by rw [map_pow, heq], fun y _ => ?_⟩
    rw [v.map_mul, map_pow, ← heq, hpow_split]
    have hpow_pos : 0 < v x ^ (a - 1) := pow_pos hx_pos (a - 1)
    constructor
    · intro hle
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge hle (mul_lt_mul_of_pos_right hlt hpow_pos)
    · intro hle
      exact mul_le_mul_of_nonneg_right hle zero_le

end TruncationRingAS

/-! ## Section 4: Imperfect Contrast, Artin–Schreier Different Floors & Ferocity -/

section ImperfectContrast

variable {K : Type u} [Field K] {E : Type u} [Field E] [Algebra K E]
variable {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Purely Inseparable Zero-Derivative Theorem:**
In any commutative ring of characteristic `p`, the polynomial `X ^ p - C t` has identically zero
derivative. -/
theorem derivative_X_pow_sub_C_eq_zero {R : Type*} [CommRing R] (p : ℕ) [CharP R p] (t : R) :
    (X ^ p - C t : Polynomial R).derivative = 0 := by
  simp [Polynomial.derivative_X_pow, CharP.cast_eq_zero]

/-- If `t ∉ Set.range (frobenius K p)`, then `X ^ p - C t` has no root in `K`. -/
theorem no_root_X_pow_sub_C_of_not_mem_frobenius (p : ℕ) [Fact p.Prime] [CharP K p] {t : K}
    (ht : t ∉ Set.range (frobenius K p)) (x : K) :
    (X ^ p - C t).eval x ≠ 0 := by
  intro h
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at h
  exact ht ⟨x, h⟩

/-- **Imperfect Empty-Interior Obstruction to t-Minimality (`frobenius_range_empty_interior`):**
In ANY imperfect valued field `(K, v)` of prime characteristic `p` with a cofinal element
`t ∈ K \ K^p` (`0 < v t < 1`), EVERY open ball around ANY point `x ∈ K^p` contains a point
outside `K^p`! Hence the $\emptyset$-definable subfield `K^p` has empty valuation interior and
infinite boundary — directly explaining why Jahnke–Kartas coarsening cannot yield t-minimality
on imperfect $\mathbb{F}_p((t))$. -/
theorem frobenius_range_empty_interior (v : Valuation K Γ₀) (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (t : K) (ht_pos : 0 < v t) (ht_lt : v t < 1)
    (ht_imperf : t ∉ Set.range (frobenius K p))
    (hcof : ∀ γ : Γ₀, 0 < γ → ∃ m : ℕ, (v t) ^ m ≤ γ)
    (x : K) (hx : x ∈ Set.range (frobenius K p))
    (γ : Γ₀) (hγ : 0 < γ) :
    ∃ y ∈ OpenBall v x γ, y ∉ Set.range (frobenius K p) := by
  have ht_ne : t ≠ 0 := v.ne_zero_iff.mp ht_pos.ne'
  obtain ⟨m, hm⟩ := hcof γ hγ
  -- Choose `s = t ^ (p * m + 1) = (t^m)^p * t`: strictly smaller than `v t ^ m ≤ γ`, and `s ∉ K^p`!
  let s : K := t ^ (p * m + 1)
  have hvs_lt : v s < γ := by
    have hle : (v t) ^ (p * m + 1) < (v t) ^ m := by
      have hlt_exp : m < p * m + 1 := by
        have hp1 : 1 ≤ p := hp.out.one_le
        nlinarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt_exp)
      rw [hk, pow_add, pow_succ]
      have hpos : 0 < (v t) ^ m := pow_pos ht_pos m
      have hfac_lt : v t * (v t) ^ k < 1 := by
        calc v t * (v t) ^ k ≤ v t * 1 := mul_le_mul_of_nonneg_left (pow_le_one' ht_lt.le k) zero_le
          _ = v t := mul_one _
          _ < 1 := ht_lt
      calc (v t) ^ m * v t * (v t) ^ k = (v t) ^ m * (v t * (v t) ^ k) := mul_assoc _ _ _
        _ < (v t) ^ m * 1 := mul_lt_mul_of_pos_left hfac_lt hpos
        _ = (v t) ^ m := mul_one _
    rw [map_pow]
    exact lt_of_lt_of_le hle hm
  have hs_not_pow : s ∉ Set.range (frobenius K p) := by
    rintro ⟨z, hz⟩
    change z ^ p = t ^ (p * m + 1) at hz
    have htm_ne : t ^ m ≠ 0 := pow_ne_zero m ht_ne
    refine ht_imperf ⟨z / t ^ m, ?_⟩
    change (z / t ^ m) ^ p = t
    rw [div_pow, hz, ← pow_mul, mul_comm m p, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ ht_ne)]
  refine ⟨x + s, ?_, ?_⟩
  · rw [mem_openBall_iff, add_sub_cancel_left]
    exact hvs_lt
  · rintro ⟨w, hw⟩
    rcases hx with ⟨u, hu⟩
    change w ^ p = x + s at hw
    change u ^ p = x at hu
    refine hs_not_pow ⟨w - u, ?_⟩
    change (w - u) ^ p = s
    have hsub : (w - u) ^ p = w ^ p - u ^ p := by
      have h := (frobenius K p).map_sub w u
      exact h
    rw [hsub, hw, hu, add_sub_cancel_left]

/-- **Artin–Schreier Non-Solvability Criterion:**
Over ANY valued field `(K, v)` of prime characteristic `p`, if `1 < v a` (a pole) and `v a` is
NOT a `p`-th power in `Γ₀`, then `X ^ p - X - C a` has NO root in `K`. -/
theorem artin_schreier_no_root_of_not_pow_val (v : Valuation K Γ₀) (p : ℕ) [hp : Fact p.Prime]
    {a : K} (ha : 1 < v a) (hnpow : ∀ γ : Γ₀, γ ^ p ≠ v a) (y : K) :
    y ^ p - y ≠ a := by
  intro hy
  by_cases hvy : v y ≤ 1
  · have hle : v (y ^ p - y) ≤ 1 :=
      (v.map_sub _ _).trans (max_le (by rw [map_pow]; exact pow_le_one' hvy p) hvy)
    rw [hy] at hle
    exact not_lt_of_ge hle ha
  · push Not at hvy
    have hlt : v y < v (y ^ p) := by
      rw [map_pow]
      have h1 : (1 : Γ₀) < v y ^ (p - 1) := one_lt_pow₀ hvy (by have := hp.out.two_le; omega)
      have hpos : 0 < v y := lt_trans zero_lt_one hvy
      calc v y = v y * 1 := (mul_one _).symm
        _ < v y * v y ^ (p - 1) := mul_lt_mul_of_pos_left h1 hpos
        _ = v y ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
    have hval : v (y ^ p - y) = v (y ^ p) := by
      rw [sub_eq_add_neg, v.map_add_of_distinct_val (by rw [v.map_neg]; exact hlt.ne'),
        v.map_neg, max_eq_left hlt.le]
    rw [hy, map_pow] at hval
    exact hnpow (v y) hval.symm

/-- **Artin–Schreier Root Valuation Formula:**
In ANY valued extension `(E, vE)` of `(K, v)`, if `α ^ p - α = a` with `1 < v a`, then
`1 < vE α` and `vE α ^ p = v a`. -/
theorem artin_schreier_root_val_pow (v : Valuation K Γ₀) (vE : Valuation E Γ₀)
    (hv_ext : ∀ x : K, vE (algebraMap K E x) = v x)
    (p : ℕ) [hp : Fact p.Prime] {a : K} (ha : 1 < v a) {α : E}
    (hα : α ^ p - α = algebraMap K E a) :
    1 < vE α ∧ vE α ^ p = v a := by
  have haE : 1 < vE (algebraMap K E a) := by rwa [hv_ext]
  have hgt : 1 < vE α := by
    by_contra hle
    push Not at hle
    have hsub : vE (α ^ p - α) ≤ 1 :=
      (vE.map_sub _ _).trans (max_le (by rw [map_pow]; exact pow_le_one' hle p) hle)
    rw [hα] at hsub
    exact not_lt_of_ge hsub haE
  have hlt : vE α < vE (α ^ p) := by
    rw [map_pow]
    have h1 : (1 : Γ₀) < vE α ^ (p - 1) := one_lt_pow₀ hgt (by have := hp.out.two_le; omega)
    have hpos : 0 < vE α := lt_trans zero_lt_one hgt
    calc vE α = vE α * 1 := (mul_one _).symm
      _ < vE α * vE α ^ (p - 1) := mul_lt_mul_of_pos_left h1 hpos
      _ = vE α ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
  have hval : vE (α ^ p - α) = vE (α ^ p) := by
    rw [sub_eq_add_neg, vE.map_add_of_distinct_val (by rw [vE.map_neg]; exact hlt.ne'),
      vE.map_neg, max_eq_left hlt.le]
  rw [hα, hv_ext, map_pow] at hval
  exact ⟨hgt, hval.symm⟩

/-- **Exact Reciprocal Artin–Schreier Polynomial & Derivative Valuation:**
For `α ^ p - α = a` (`1 < v a`), the reciprocal `β = α⁻¹ ∈ O_E` is a root of the monic
integral polynomial `h(Y) = Y^p + a⁻¹ Y^(p-1) - a⁻¹ ∈ O_K[Y]`, and its derivative satisfies
$$v_E(h'(\beta))^p = (v(a)^{-1})^{2p - 2}$$
(matching additive valuation $(2 - 2/p) \cdot (-v(a))$ in `laurent_series_almost_descent.md`!). -/
theorem artin_schreier_reciprocal_deriv_val
    (v : Valuation K Γ₀) (vE : Valuation E Γ₀)
    (hv_ext : ∀ x : K, vE (algebraMap K E x) = v x)
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [CharP E p]
    {a : K} (ha : 1 < v a) {α : E}
    (hα : α ^ p - α = algebraMap K E a) :
    let h : Polynomial K := X ^ p + C a⁻¹ * X ^ (p - 1) - C a⁻¹
    let β : E := α⁻¹
    h.Monic ∧
    (∀ i, v (h.coeff i) ≤ 1) ∧
    vE β < 1 ∧
    Polynomial.aeval β h = 0 ∧
    vE (Polynomial.aeval β h.derivative) ^ p = (v a)⁻¹ ^ (2 * p - 2) := by
  intro h β
  have hp2 : 2 ≤ p := hp.out.two_le
  have ha_ne : a ≠ 0 := by
    intro h0; subst h0; rw [v.map_zero] at ha; exact not_lt_of_ge zero_le (lt_trans zero_lt_one ha)
  have hvainv_lt : v a⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ ha
  obtain ⟨hα_gt, hα_pow⟩ := artin_schreier_root_val_pow v vE hv_ext p ha hα
  have hα_ne : α ≠ 0 := by
    intro h0; subst h0; rw [vE.map_zero] at hα_gt
    exact not_lt_of_ge zero_le (lt_trans zero_lt_one hα_gt)
  have hβ_lt : vE β < 1 := by
    dsimp only [β]
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hα_gt
  have hh_monic : h.Monic := by
    dsimp only [h]
    have hdeg1 : (C a⁻¹ * X ^ (p - 1) - C a⁻¹ : Polynomial K).natDegree < p := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le a⁻¹ (p - 1)) (by omega)
      · rw [Polynomial.natDegree_C]; omega
    have hdegX : (X ^ p : Polynomial K).natDegree = p := Polynomial.natDegree_X_pow p
    rw [show X ^ p + C a⁻¹ * X ^ (p - 1) - C a⁻¹ = X ^ p + (C a⁻¹ * X ^ (p - 1) - C a⁻¹) by ring]
    exact (Polynomial.monic_X_pow p).add_of_left
      (Polynomial.degree_lt_degree (by rw [hdegX]; exact hdeg1))
  have hh_int : ∀ i, v (h.coeff i) ≤ 1 := by
    intro i
    dsimp only [h]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    refine (v.map_sub _ _).trans (max_le ((v.map_add _ _).trans (max_le ?_ ?_)) ?_)
    · split_ifs <;> simp
    · split_ifs
      · exact hvainv_lt.le
      · simp
    · split_ifs
      · exact hvainv_lt.le
      · simp
  have hβ_root : Polynomial.aeval β h = 0 := by
    dsimp only [h, β]
    simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_inv₀]
    have hαE : algebraMap K E a ≠ 0 := (map_ne_zero (algebraMap K E)).mpr ha_ne
    have hmul : (algebraMap K E a * α ^ p) *
        ((α⁻¹) ^ p + (algebraMap K E a)⁻¹ * (α⁻¹) ^ (p - 1) - (algebraMap K E a)⁻¹) = 0 := by
      have hpow_split : α ^ p = α * α ^ (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
      calc (algebraMap K E a * α ^ p) *
            ((α⁻¹) ^ p + (algebraMap K E a)⁻¹ * (α⁻¹) ^ (p - 1) - (algebraMap K E a)⁻¹)
          = algebraMap K E a * (α ^ p * (α⁻¹) ^ p) +
              (algebraMap K E a * (algebraMap K E a)⁻¹) * (α * (α ^ (p - 1) * (α⁻¹) ^ (p - 1))) -
              (algebraMap K E a * (algebraMap K E a)⁻¹) * α ^ p := by
            conv_lhs => rw [mul_sub, mul_add]
            conv_lhs =>
              arg 1; arg 2
              rw [hpow_split]
            ring
        _ = algebraMap K E a + α - α ^ p := by
            rw [← mul_pow, mul_inv_cancel₀ hα_ne, one_pow, mul_one,
              ← mul_pow, mul_inv_cancel₀ hα_ne, one_pow, mul_one,
              mul_inv_cancel₀ hαE, one_mul, one_mul]
        _ = 0 := by rw [← hα]; ring
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hαE (pow_ne_zero p hα_ne))
  have hh_deriv : h.derivative = -C a⁻¹ * X ^ (p - 2) := by
    dsimp only [h]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_C_mul, Polynomial.derivative_C, sub_zero, CharP.cast_eq_zero,
      map_zero, zero_mul, zero_add]
    have hcast : ((p - 1 : ℕ) : Polynomial K) = -1 := by
      have h1 : ((p - 1 : ℕ) : K) + ((1 : ℕ) : K) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hp.out.one_le, CharP.cast_eq_zero K p]
      have h2 : ((p - 1 : ℕ) : K) = -1 := eq_neg_of_add_eq_zero_left (by simpa using h1)
      rw [← C_eq_natCast, h2, map_neg, map_one]
    rw [C_eq_natCast, hcast]
    have hsub2 : p - 1 - 1 = p - 2 := by omega
    rw [hsub2]
    ring
  have hderiv_val : vE (Polynomial.aeval β h.derivative) ^ p = (v a)⁻¹ ^ (2 * p - 2) := by
    rw [hh_deriv]
    dsimp only [β]
    simp only [map_mul, map_neg, Polynomial.aeval_C, map_inv₀, map_pow, Polynomial.aeval_X,
      vE.map_mul, vE.map_neg, hv_ext]
    rw [mul_pow, ← pow_mul, mul_comm (p - 2) p, pow_mul, inv_pow (vE α) p, hα_pow]
    rw [show 2 * p - 2 = p + (p - 2) by omega, pow_add]
  exact ⟨hh_monic, hh_int, hβ_lt, hβ_root, hderiv_val⟩

/-- **Artin–Schreier Sharp Different Floor (Refuting `Wild_1` on Imperfect $\mathbb{F}_p((t))$):**
Let `(E, vE)` be a discrete Artin–Schreier extension of `(K, v)` given by `α ^ p - α = t ^ (-r)`
(`r ≥ 1`, `¬ p ∣ r`, `0 < v t < 1`) with uniformizer `πE` (`vE πE ^ p = v t`) and valuation-preserving
Galois automorphism `σ : E ≃ₐ[K] E` sending `α ↦ α + 1`.
Suppose `β = α⁻¹` factors as `β = u₀ * πE ^ r` with `vE u₀ = 1` and
`vE (σ u₀ - u₀) < vE (σ πE - πE) / vE πE` (automatic whenever `u₀ ∈ O_K[πE]` has `vE (σ u₀ - u₀) ≤ vE (σ πE - πE)`
since `vE πE < 1`!). Then:
1. **`vE (σ πE - πE) = vE πE ^ (r + 1)`** (the exact Hasse–Arf lower ramification jump `i = r`!),
2. For EVERY `u = ∑ j ∈ Finset.range p, algebraMap K E (c j) * πE ^ j` (`c j ∈ ValRing v`),
   **`vE (σ u - u) ≤ vE πE ^ (r + 1)`**,
3. Consequently, for EVERY nonzero iterate `k ∈ {1, ..., p-1}`,
   `vE (σ^[k] u - u) ≤ vE πE ^ (r + 1)`, so the derivative of the minimal polynomial
   `f_u(X) = ∏_{k < p} (X - σ^[k] u)` satisfies
   $$v_E\!\left(\prod_{k=1}^{p-1} (u - \sigma^k(u))\right)^p \le v(t)^{(p-1)(r+1)}.$$
As `r → ∞` (`¬ p ∣ r`), `v(t)^((p-1)(r+1))` shrinks below EVERY fixed `v(t₀) > 0`, refuting
`Wild_1` on $\mathbb{F}_p((t))$! -/
theorem artin_schreier_different_floor
    (v : Valuation K Γ₀) (vE : Valuation E Γ₀)
    (hv_ext : ∀ x : K, vE (algebraMap K E x) = v x)
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [CharP E p]
    {t : K} (ht_pos : 0 < v t) (ht_lt : v t < 1)
    {r : ℕ} (hr_pos : 1 ≤ r) (hr_ndvd : ¬ p ∣ r)
    {α πE u₀ : E}
    (hα : α ^ p - α = algebraMap K E (t ^ r)⁻¹)
    (hπE_pow : vE πE ^ p = v t)
    (hβ_fac : α⁻¹ = u₀ * πE ^ r)
    (hu₀_val : vE u₀ = 1)
    (σ : E ≃ₐ[K] E)
    (hσ_val : ∀ x : E, vE (σ x) = vE x)
    (hσ_α : σ α = α + 1)
    (hσ_u₀ : vE (σ u₀ - u₀) ≤ vE (σ πE - πE))
    (hσ_πE_lt : vE (σ πE - πE) < vE πE) :
    vE (σ πE - πE) = vE πE ^ (r + 1) ∧
    ∀ (c : ℕ → K), (∀ j < p, v (c j) ≤ 1) →
      let u : E := ∑ j ∈ Finset.range p, algebraMap K E (c j) * πE ^ j
      (∀ k : ℕ, vE ((σ^[k]) u - u) ≤ vE πE ^ (r + 1)) ∧
      vE (∏ k ∈ Finset.Ico 1 p, (u - (σ^[k]) u)) ^ p ≤ v t ^ ((p - 1) * (r + 1)) := by
  have ht_ne : t ≠ 0 := v.ne_zero_iff.mp ht_pos.ne'
  have hπE_pos : 0 < vE πE := by
    by_contra h0
    have h0' : vE πE = 0 := le_zero_iff.mp (not_lt.mp h0)
    rw [h0', zero_pow hp.out.ne_zero] at hπE_pow
    exact ht_pos.ne hπE_pow
  have hπE_lt1 : vE πE < 1 := by
    by_contra hge
    push Not at hge
    have h1 : (1 : Γ₀) ≤ vE πE ^ p := one_le_pow₀ hge
    rw [hπE_pow] at h1
    exact not_lt_of_ge h1 ht_lt
  have htr_lt1 : v (t ^ r) < 1 := by
    rw [map_pow]
    exact pow_lt_one' ht_lt (by omega)
  have ha_gt1 : 1 < v (t ^ r)⁻¹ := by
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨by rw [map_pow]; exact pow_pos ht_pos r, htr_lt1⟩
  obtain ⟨hα_gt1, hα_pow⟩ := artin_schreier_root_val_pow v vE hv_ext p ha_gt1 hα
  have hα_ne : α ≠ 0 := by
    intro h0; subst h0; rw [vE.map_zero] at hα_gt1
    exact not_lt_of_ge zero_le (lt_trans zero_lt_one hα_gt1)
  have hα1_ne : α + 1 ≠ 0 := by
    intro h0
    have h1 : α = -1 := eq_neg_of_add_eq_zero_left h0
    rw [h1, vE.map_neg, vE.map_one] at hα_gt1
    exact lt_irrefl 1 hα_gt1
  -- Step 1: Exact valuation `vE (σ α⁻¹ - α⁻¹) = vE πE ^ (2 * r)`.
  have hβ_val : vE α⁻¹ = vE πE ^ r := by
    rw [hβ_fac, vE.map_mul, hu₀_val, one_mul, map_pow]
  have hσβ_diff : vE (σ α⁻¹ - α⁻¹) = vE πE ^ (2 * r) := by
    have hcalc : σ α⁻¹ - α⁻¹ = -((α + 1)⁻¹ * α⁻¹) := by
      rw [map_inv₀, hσ_α]
      field_simp [hα_ne, hα1_ne]
      ring
    have hα1_val : vE (α + 1) = vE α := by
      have h1lt : vE (1 : E) < vE α := by simpa using hα_gt1
      rw [vE.map_add_of_distinct_val h1lt.ne', max_eq_left h1lt.le]
    rw [hcalc, vE.map_neg, vE.map_mul, map_inv₀, hα1_val, ← map_inv₀, hβ_val, ← pow_add, two_mul]
  -- Step 2: Expand `σ(u₀ * πE^r) - u₀ * πE^r = u₀ * (σ πE^r - πE^r) + (σ u₀ - u₀) * σ πE^r`
  -- and show the dominant term has valuation `vE πE ^ (r - 1) * vE (σ πE - πE)`.
  let δ : E := σ πE - πE
  have hδ_lt : vE δ < vE πE := hσ_πE_lt
  have hσπE_eq : σ πE = πE + δ := by dsimp only [δ]; ring
  have hπE_pow_diff : vE (σ πE ^ r - πE ^ r) = vE πE ^ (r - 1) * vE δ := by
    -- By binomial theorem `(πE + δ)^r - πE^r = r * πE^(r-1) * δ + ∑_{j=2}^r C(r,j) πE^(r-j) δ^j`.
    by_cases hδ0 : δ = 0
    · rw [hσπE_eq, hδ0, add_zero, sub_self, vE.map_zero, mul_zero]
    have hδ_pos : 0 < vE δ := zero_lt_iff.mpr (vE.ne_zero_iff.mpr hδ0)
    have hexp : (πE + δ) ^ r - πE ^ r =
        (r : E) * πE ^ (r - 1) * δ +
          ∑ j ∈ Finset.Ico 2 (r + 1), δ ^ j * πE ^ (r - j) * (r.choose j : E) := by
      rw [add_comm πE δ, add_pow]
      have hrange : Finset.range (r + 1) = insert 0 (insert 1 (Finset.Ico 2 (r + 1))) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange]
      have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Ico 2 (r + 1)) := by
        simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have h1_not : (1 : ℕ) ∉ Finset.Ico 2 (r + 1) := by
        simp only [Finset.mem_Ico]; omega
      rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not]
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
        pow_one, Nat.choose_one_right, Nat.sub_zero]
      ring
    rw [hσπE_eq, hexp]
    have hvr : vE (r : E) = 1 := val_natCast_eq_one_of_charP vE p hr_ndvd
    have hmain : vE ((r : E) * πE ^ (r - 1) * δ) = vE πE ^ (r - 1) * vE δ := by
      rw [vE.map_mul, vE.map_mul, hvr, one_mul, map_pow]
    have hmain_pos : 0 < vE πE ^ (r - 1) * vE δ := mul_pos (pow_pos hπE_pos _) hδ_pos
    have hrem : vE (∑ j ∈ Finset.Ico 2 (r + 1), δ ^ j * πE ^ (r - j) * (r.choose j : E)) <
        vE ((r : E) * πE ^ (r - 1) * δ) := by
      rw [hmain]
      refine HigherRV.val_finset_sum_lt vE _ _ hmain_pos fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      rw [vE.map_mul, vE.map_mul, map_pow, map_pow]
      have hchoose : vE (r.choose j : E) ≤ 1 := ((r.choose j : ℕ) : ValRing vE).2
      have hpow_lt : vE δ ^ j * vE πE ^ (r - j) < vE πE ^ (r - 1) * vE δ := by
        -- Write `δ^j * πE^(r-j) = δ * (δ^(j-1) * πE^(r-j))` and compare `δ^(j-1)` with `πE^(j-1)`.
        have hj1 : j - 1 + (r - j) = r - 1 := by omega
        have hδ_pow_lt : vE δ ^ (j - 1) < vE πE ^ (j - 1) := by
          have hj_pos : 1 ≤ j - 1 := by omega
          have hpow_strict : ∀ m : ℕ, 1 ≤ m → vE δ ^ m < vE πE ^ m := by
            intro m hm
            induction m with
            | zero => omega
            | succ l ih =>
              rcases eq_or_ne l 0 with rfl | hl
              · simpa using hδ_lt
              · rw [pow_succ, pow_succ]
                calc vE δ ^ l * vE δ ≤ vE δ ^ l * vE πE := mul_le_mul_of_nonneg_left hδ_lt.le zero_le
                  _ < vE πE ^ l * vE πE := mul_lt_mul_of_pos_right (ih (by omega)) hπE_pos
          exact hpow_strict (j - 1) hj_pos
        calc vE δ ^ j * vE πE ^ (r - j)
            = (vE δ ^ (j - 1) * vE πE ^ (r - j)) * vE δ := by
              conv_lhs => arg 1; rw [show j = (j - 1) + 1 by omega, pow_succ]
              ac_rfl
          _ < (vE πE ^ (j - 1) * vE πE ^ (r - j)) * vE δ := by
              have h1 := mul_lt_mul_of_pos_right hδ_pow_lt (pow_pos hπE_pos (r - j))
              exact mul_lt_mul_of_pos_right h1 hδ_pos
          _ = vE πE ^ (r - 1) * vE δ := by rw [← pow_add, hj1]
      calc vE δ ^ j * vE πE ^ (r - j) * vE (r.choose j : E)
          ≤ vE δ ^ j * vE πE ^ (r - j) * 1 := mul_le_mul_of_nonneg_left hchoose zero_le
        _ = vE δ ^ j * vE πE ^ (r - j) := mul_one _
        _ < vE πE ^ (r - 1) * vE δ := hpow_lt
    rw [vE.map_add_of_distinct_val hrem.ne', max_eq_left hrem.le, hmain]
  have hσβ_eq : vE (σ α⁻¹ - α⁻¹) = vE πE ^ (r - 1) * vE δ := by
    have hsplit : σ α⁻¹ - α⁻¹ =
        u₀ * (σ πE ^ r - πE ^ r) + (σ u₀ - u₀) * σ πE ^ r := by
      rw [hβ_fac, map_mul, map_pow]
      ring
    rw [hsplit]
    have hterm1 : vE (u₀ * (σ πE ^ r - πE ^ r)) = vE πE ^ (r - 1) * vE δ := by
      rw [vE.map_mul, hu₀_val, one_mul, hπE_pow_diff]
    have hδ_ne : δ ≠ 0 := by
      intro h0
      rw [h0, vE.map_zero, mul_zero] at hterm1
      have hterm2 : vE ((σ u₀ - u₀) * σ πE ^ r) = 0 := by
        have h0' : vE (σ u₀ - u₀) = 0 := by
          apply le_zero_iff.mp
          simpa [δ, h0] using hσ_u₀
        rw [vE.map_mul, h0', zero_mul]
      have htot : vE (σ α⁻¹ - α⁻¹) = 0 := by
        rw [hsplit]
        apply le_zero_iff.mp
        exact (vE.map_add _ _).trans (max_le hterm1.le hterm2.le)
      rw [hσβ_diff] at htot
      exact (pow_pos hπE_pos (2 * r)).ne' htot
    have hδ_pos : 0 < vE δ := zero_lt_iff.mpr (vE.ne_zero_iff.mpr hδ_ne)
    have hterm2_lt : vE ((σ u₀ - u₀) * σ πE ^ r) < vE (u₀ * (σ πE ^ r - πE ^ r)) := by
      rw [hterm1, vE.map_mul, map_pow, hσ_val]
      calc vE (σ u₀ - u₀) * vE πE ^ r
          ≤ vE δ * vE πE ^ r := mul_le_mul_of_nonneg_right hσ_u₀ zero_le
        _ = (vE πE ^ (r - 1) * vE δ) * vE πE := by
            conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
            ac_rfl
        _ < (vE πE ^ (r - 1) * vE δ) * 1 :=
            mul_lt_mul_of_pos_left hπE_lt1 (mul_pos (pow_pos hπE_pos _) hδ_pos)
        _ = vE πE ^ (r - 1) * vE δ := mul_one _
    rw [vE.map_add_of_distinct_val hterm2_lt.ne', max_eq_left hterm2_lt.le, hterm1]
  -- Step 3: Solve `vE πE ^ (r - 1) * vE δ = vE πE ^ (2 * r)` to get `vE δ = vE πE ^ (r + 1)`!
  have hjump : vE δ = vE πE ^ (r + 1) := by
    have hprod_eq : vE πE ^ (r - 1) * vE δ = vE πE ^ (r - 1) * vE πE ^ (r + 1) := by
      rw [← hσβ_eq, hσβ_diff, ← pow_add]
      congr 1; omega
    exact mul_left_cancel₀ (pow_pos hπE_pos (r - 1)).ne' hprod_eq
  refine ⟨hjump, fun c hc => ?_⟩
  intro u
  -- Step 4: For `u = ∑ c_j πE^j` with `v(c_j) ≤ 1`, prove `vE (σ u - u) ≤ vE δ`!
  have hstep1 : vE (σ u - u) ≤ vE πE ^ (r + 1) := by
    rw [← hjump]
    have hσu : σ u - u =
        ∑ j ∈ Finset.range p, algebraMap K E (c j) * (σ πE ^ j - πE ^ j) := by
      dsimp only [u]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, AlgEquiv.commutes, map_pow, mul_sub]
    rw [hσu]
    have hsum_le : ∀ (s : Finset ℕ) (F : ℕ → E),
        (∀ j ∈ s, vE (F j) ≤ vE δ) → vE (∑ j ∈ s, F j) ≤ vE δ := by
      intro s F hF
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (vE.map_add _ _).trans
          (max_le (hF a (Finset.mem_insert_self a s)) (ih fun j hj => hF j (Finset.mem_insert_of_mem hj)))
    refine hsum_le _ _ fun j hj => ?_
    have hjp : j < p := Finset.mem_range.mp hj
    rw [vE.map_mul, hv_ext]
    have hfac : σ πE ^ j - πE ^ j =
        δ * ∑ i ∈ Finset.range j, σ πE ^ i * πE ^ (j - 1 - i) := by
      have := geom_sum₂_mul (σ πE) πE j
      rw [mul_comm]
      exact this.symm
    have hgeom_le : vE (∑ i ∈ Finset.range j, σ πE ^ i * πE ^ (j - 1 - i)) ≤ 1 := by
      have h1 : ∀ (s : Finset ℕ) (F : ℕ → E), (∀ i ∈ s, vE (F i) ≤ 1) → vE (∑ i ∈ s, F i) ≤ 1 := by
        intro s F hF
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact (vE.map_add _ _).trans
            (max_le (hF a (Finset.mem_insert_self a s)) (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)))
      refine h1 _ _ fun i _ => ?_
      rw [vE.map_mul, map_pow, map_pow, hσ_val]
      exact mul_le_one' (pow_le_one' hπE_lt1.le i) (pow_le_one' hπE_lt1.le _)
    rw [hfac, vE.map_mul]
    calc v (c j) * (vE δ * vE (∑ i ∈ Finset.range j, σ πE ^ i * πE ^ (j - 1 - i)))
        ≤ 1 * (vE δ * 1) :=
          mul_le_mul' (hc j hjp) (mul_le_mul_of_nonneg_left hgeom_le zero_le)
      _ = vE δ := by rw [one_mul, mul_one]
  -- Step 5: Telescoping `σ^[k] u - u` gives `vE (σ^[k] u - u) ≤ vE πE ^ (r + 1)` for all `k`.
  have hiter : ∀ k : ℕ, vE ((σ^[k]) u - u) ≤ vE πE ^ (r + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hsplit : (σ^[m + 1]) u - u = σ ((σ^[m]) u - u) + (σ u - u) := by
        rw [Function.iterate_succ_apply', map_sub]
        ring
      rw [hsplit]
      refine (vE.map_add _ _).trans (max_le ?_ hstep1)
      rw [hσ_val]
      exact ih
  refine ⟨hiter, ?_⟩
  -- Step 6: Product over `k ∈ {1, ..., p - 1}` gives the exact different floor!
  rw [map_prod, ← Finset.prod_pow]
  have hcard : (Finset.Ico 1 p).card = p - 1 := Nat.card_Ico 1 p
  calc ∏ k ∈ Finset.Ico 1 p, vE (u - (σ^[k]) u) ^ p
      ≤ ∏ _k ∈ Finset.Ico 1 p, (vE πE ^ (r + 1)) ^ p := by
        refine Finset.prod_le_prod fun k _ => ?_
        have hk : vE (u - (σ^[k]) u) ≤ vE πE ^ (r + 1) := by
          rw [← neg_sub, vE.map_neg]
          exact hiter k
        exact pow_le_pow_left' hk p
    _ = ((vE πE ^ (r + 1)) ^ p) ^ (p - 1) := by rw [Finset.prod_const, hcard]
    _ = v t ^ ((p - 1) * (r + 1)) := by
        rw [← pow_mul, ← pow_mul,
          show (r + 1) * (p * (p - 1)) = p * ((p - 1) * (r + 1)) by ring, pow_mul, hπE_pow]

/-- **Ferocity of Nonstandard Artin–Schreier Extensions in `(N, w)` (`artin_schreier_ferocious_reduction`):**
Under any convex-subgroup coarsening `wK = coarsenValuation Δ v hΔ`, `wE = coarsenValuation Δ vE hΔ`
such that `wK t = 1` (standard uniformizer `t`) and `wK s < 1` (`s ∈ 𝔪_w`, nonstandard small!),
if `α ∈ E` satisfies the separable Artin–Schreier equation `α ^ p - α = (t * s ^ p)⁻¹`, then
`z = s * α ∈ O_{wE}ˣ` is a `wE`-unit satisfying
$$z^p - s^{p-1} z = t^{-1}, \qquad \text{and hence} \qquad (\mathrm{res}_{w_E}(z))^p = \mathrm{res}_{w_K}(t^{-1})$$
in the coarsened residue field! Thus a **separable** Artin–Schreier extension of `N` induces a
**purely inseparable** residue extension $k_w(t^{-1/p})/k_w$ (ferocity), proving `(N, w)` is not
tame even though it is defectless with divisible value group! -/
theorem artin_schreier_ferocious_reduction
    (v : Valuation K Γ₀) (vE : Valuation E Γ₀)
    (hv_ext : ∀ x : K, vE (algebraMap K E x) = v x)
    (Δ : Subgroup (ValGroup Γ₀)) (hΔ : IsMulConvex Δ)
    (p : ℕ) [hp : Fact p.Prime]
    {t s : K} (ht_w : coarsenValuation Δ v hΔ t = 1) (hs_w : coarsenValuation Δ v hΔ s < 1)
    (hs0 : s ≠ 0)
    {α : E} (hα : α ^ p - α = algebraMap K E (t * s ^ p)⁻¹) :
    let wE := coarsenValuation Δ vE hΔ
    let z : E := algebraMap K E s * α
    z ^ p - algebraMap K E (s ^ (p - 1)) * z = algebraMap K E t⁻¹ ∧
    wE z = 1 ∧
    ∀ (hzW : wE z ≤ 1) (htinvW : wE (algebraMap K E t⁻¹) ≤ 1),
      (resMap wE ⟨z, hzW⟩) ^ p = resMap wE ⟨algebraMap K E t⁻¹, htinvW⟩ := by
  intro wE z
  let wK := coarsenValuation Δ v hΔ
  have hp2 : 2 ≤ p := hp.out.two_le
  have ht0 : t ≠ 0 := by
    intro h0; subst h0; rw [wK.map_zero] at ht_w; exact zero_ne_one ht_w
  -- Algebraic identity: `(s α)^p - s^(p-1) (s α) = t⁻¹`.
  have hzeq : z ^ p - algebraMap K E (s ^ (p - 1)) * z = algebraMap K E t⁻¹ := by
    dsimp only [z]
    have hs_pow : algebraMap K E (s ^ (p - 1)) * (algebraMap K E s * α) =
        algebraMap K E (s ^ p) * α := by
      rw [← mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    rw [mul_pow, ← map_pow, hs_pow, ← mul_sub, hα, ← map_mul, mul_inv_rev]
    congr 1
    field_simp [ht0, hs0]
  -- Compute `wE z = 1`!
  have hwE_ext : ∀ x : K, wE (algebraMap K E x) = wK x := fun x => by
    change coarseValMap Δ hΔ (vE (algebraMap K E x)) = coarseValMap Δ hΔ (v x)
    rw [hv_ext]
  have hwE_tinv : wE (algebraMap K E t⁻¹) = 1 := by
    rw [hwE_ext, map_inv₀, ht_w, inv_one]
  have hwE_sp1 : wE (algebraMap K E (s ^ (p - 1))) < 1 := by
    rw [hwE_ext, map_pow]
    exact pow_lt_one' hs_w (by omega)
  have hwE_z : wE z = 1 := by
    -- If `wE z < 1`, both terms on LHS have `wE < 1`, contradicting `wE(t⁻¹) = 1`.
    -- If `1 < wE z`, `wE(z^p) = (wE z)^p > wE z > wE(s^(p-1) z)`, so `wE(t⁻¹) = (wE z)^p > 1`, contradiction!
    rcases lt_trichotomy (wE z) 1 with hlt | heq | hgt
    · exfalso
      have h1 : wE (z ^ p) < 1 := by rw [map_pow]; exact pow_lt_one' hlt hp.out.ne_zero
      have h2 : wE (algebraMap K E (s ^ (p - 1)) * z) < 1 := by
        rw [wE.map_mul]
        calc wE (algebraMap K E (s ^ (p - 1))) * wE z
            ≤ wE (algebraMap K E (s ^ (p - 1))) * 1 := mul_le_mul_of_nonneg_left hlt.le zero_le
          _ = wE (algebraMap K E (s ^ (p - 1))) := mul_one _
          _ < 1 := hwE_sp1
      have htot : wE (algebraMap K E t⁻¹) < 1 := by
        rw [← hzeq]
        exact (wE.map_sub _ _).trans_lt (max_lt h1 h2)
      rw [hwE_tinv] at htot
      exact lt_irrefl 1 htot
    · exact heq
    · exfalso
      have hpos : 0 < wE z := lt_trans zero_lt_one hgt
      have h2lt : wE (algebraMap K E (s ^ (p - 1)) * z) < wE (z ^ p) := by
        rw [wE.map_mul, map_pow]
        have h1 : wE (algebraMap K E (s ^ (p - 1))) * wE z < 1 * wE z :=
          mul_lt_mul_of_pos_right hwE_sp1 hpos
        rw [one_mul] at h1
        have hzp : wE z < wE z ^ p := by
          have hp1 : (1 : WithZero (CoarseGroup Δ hΔ)) < wE z ^ (p - 1) :=
            one_lt_pow₀ hgt (by omega)
          calc wE z = wE z * 1 := (mul_one _).symm
            _ < wE z * wE z ^ (p - 1) := mul_lt_mul_of_pos_left hp1 hpos
            _ = wE z ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
        simpa [map_pow] using h1.trans hzp
      have htot : wE (algebraMap K E t⁻¹) = wE (z ^ p) := by
        rw [← hzeq, sub_eq_add_neg, wE.map_add_of_distinct_val (by rw [wE.map_neg]; exact h2lt.ne'),
          wE.map_neg, max_eq_left h2lt.le]
      rw [hwE_tinv, map_pow] at htot
      have hgt_pow : (1 : WithZero (CoarseGroup Δ hΔ)) < wE z ^ p := one_lt_pow₀ hgt hp.out.ne_zero
      rw [← htot] at hgt_pow
      exact lt_irrefl 1 hgt_pow
  refine ⟨hzeq, hwE_z, fun hzW htinvW => ?_⟩
  -- Reduce `z ^ p - t⁻¹ = s^(p-1) * z ∈ MaxIdeal wE` mod `MaxIdeal wE`!
  have hdiff_lt : wE (z ^ p - algebraMap K E t⁻¹) < 1 := by
    have hre : z ^ p - algebraMap K E t⁻¹ = algebraMap K E (s ^ (p - 1)) * z := by
      rw [← hzeq]; ring
    rw [hre, wE.map_mul, hwE_z, mul_one]
    exact hwE_sp1
  have hzero : resMap wE (⟨z, hzW⟩ ^ p - ⟨algebraMap K E t⁻¹, htinvW⟩) = 0 := by
    rw [resMap_eq_zero_iff]
    simpa using hdiff_lt
  rw [map_sub, map_pow, sub_eq_zero] at hzero
  exact hzero

end ImperfectContrast

end MVLean.Research.LaurentDecidability.PerfectoidCoarsening
