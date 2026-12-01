/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.PerfectHullMonograph.ExternalLiterature
import MVLean.Research.PerfectHullMonograph.Section2_FieldsAndOdef
import MVLean.Research.PerfectHullMonograph.Section3_LocalAlgebra
import MVLean.Research.PerfectHullMonograph.Section4_CartierCore

/-!
# Section 4 (Part 2): Bounded Certificates, Circle Certificates, and Adapted Sections

This module formalizes the second half of Section 4 of *"Artin–Schreier non-covering in families
and the model theory of the perfect hull of `𝔽_p((t))`"* (`paper.tex` v5, lines 465–554 & 740–890),
building directly on `Section4_CartierCore`, `Section3_LocalAlgebra`, `Section2_FieldsAndOdef`,
and `ExternalLiterature` with **zero `sorry`** and **zero custom axioms**.

## Main Results
* **Definitions 4.6 & 4.9 (`def:locked`, `def:adapted`, `def:certificate`)**:
  - `discWindowVal`, `annulusWindowVal`, `annulusNonconstWindowVal`: algebraic windowed valuations
    over arbitrary-rank valued fields, bridged to `Section3_LocalAlgebra` via
    `discWindowVal_eq_windowedDiscVal`, `annulusWindowVal_eq_windowedAnnulusVal`,
    `berkovich_disc_pN_window_eq`, and `berkovich_annulus_pN_window_eq` (v5 `p * deg H` window).
  - `IsAnalyticOnOpenDisc`, `SplitsAnalyticallyOnDisc`: open-disc analyticity and Artin–Schreier
    splitting on `D = {v(Z) < 1}`.
  - `AdaptedPair`, `IsDiscCertPred`, `IsAnnulusCertPred`, `IsAnnulusSplitPred`,
    `effective_disc_cert_valRing_iff`, `effective_annulus_cert_valRing_iff`:
    adapted separating pairs `(x, β)` and bounded disc/annulus certificate predicates.
* **Theorem 4.10 (`thm:cert` — Bounded Certificate Theorem)**:
  - `exists_unit_pivot_basis`: Gaussian elimination / unit-pivot integral basis of `V°` from
    Cramer-minor maximization.
  - `gauss_norm_of_wp_eq_analytic`: unconditional Gauss-norm bound `v(w_n)^p ≤ max(1, v_D(g))` for
    any open-disc analytic `w` with `℘(w) = g`.
  - `wpCoeffNat_formalASNat` & `exists_bounded_formal_wp_solution`: exact formal/bounded analytic
    Artin–Schreier solution `z = -∑_{k ≥ 0} g^{p^k}` for any bounded `g` vanishing at `0`.
  - `eval_disc_series_mem_wp_of_bounded`: pointwise Cauchy convergence on `D(L'')` for any complete
    rank-1 Henselian extension `L''/L'`, giving `g(w) ∈ 𝔪_{L''} ⊆ ℘(L'')`.
  - `DiscCertificateContext.bounded_certificate_forward`, `bounded_certificate_backward`,
    `bounded_certificate_iff`, `isDiscCertificate_iff_pred`, `circle_certificate_from_disc`:
    complete proof of Theorem 4.10 including the **v5 window width `p * N = p * deg H`** for
    `v_D^{(pN)}(g) ≤ 1`.
  - `bounded_certificate_universal_transfer`, `bounded_certificate_transfer_with_coeffs`:
    arbitrary-rank perfect Henselian transfer of universal `LvalPure`-certificate sentences and
    refined nodal chart Laurent coefficients directly via `Section3_LocalAlgebra` Prop 3.9.
* **Corollary 4.12 (`cor:circle` & `cor:effective` — Circle Certificates & Effective Witness)**:
  - `circle_laurent_dominant_left`, `circle_laurent_dominant_right`, `circle_laurent_middle_circle`:
    exact strict dominance of `α₁ X₁` on `(0, λ/2)` and `β₁ π_q X₁^{-1}` on `(λ/2, λ)`, plus
    Remark 4.13 on the middle circle `γ = λ/2`.
  - `annulus_certificate_from_approx`: stability of the weighted Cramer certificate on circles and
    annuli via Lemma 4.1 (`formal_as_diff_int`) + Lemma 4.11 (`cramerProj_isometry`), with window
    width `p * N` (directly powering Theorem 6.3 for `Ψ_ann`).
  - `cramer_tied_minimizer_invariance`, `effective_cramer_witness_iff`:
    invariance under tied minor minimizers and effective finite quantifier-free reduction.
* **Lemma 4.14 (`lem:xexists` / `lem:adapt` — Existence of Adapted Sections & Degree Bounds)**:
  - `normalization_h1_vanishing_deg`, `normalization_h1_vanishing_marked`: exact normalization-sequence
    `H¹ = 0` degree inequalities on each component `E`.
  - `cartier_divisor_uniform_deg_bound`: uniform bounds on `deg H` and `p * deg H` in terms of
    `(g, n, d₀, B(g, n))`.
  - `exists_adapted_smooth_section`, `exists_adapted_split_node_section`,
    `exists_adapted_middle_circle_pair`: existence of adapted integral sections at smooth points,
    split nodes with prescribed slopes, and middle-circle pairs avoiding all zero loci of `dx`.
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph.Section4

open MVLean.Algebra.ValuedFields
open MVLean.Research.PerfectHullMonograph
open scoped NNReal

universe u v w

/-! ### Part 0: Bridge Between `ℝ≥0` and `WithZero (Multiplicative ℝ)` Valuations -/

section RankOneBridge

/-- Canonical multiplicative-with-zero embedding `ℝ≥0 →*₀ WithZero (Multiplicative ℝ)` sending
`0 ↦ 0` and `r > 0 ↦ exp(log r)` (order-preserving, matching `ExternalLiterature` `ℝ≥0` valuations
with `Section4_CartierCore` `WithZero (Multiplicative ℝ)` valuations). -/
def nnrealToWithZeroMult : ℝ≥0 →*₀ WithZero (Multiplicative ℝ) where
  toFun r :=
    if r = 0 then 0
    else ((Multiplicative.ofAdd (Real.log (r : ℝ)) : Multiplicative ℝ) :
      WithZero (Multiplicative ℝ))
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        simp only [ha, hb, hab, ↓reduceIte]
        rw [← WithZero.coe_mul]
        congr 1
        have ha_pos : (0 : ℝ) < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
        have hb_pos : (0 : ℝ) < (b : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb)
        rw [NNReal.coe_mul, Real.log_mul ha_pos.ne' hb_pos.ne', ofAdd_add]

theorem nnrealToWithZeroMult_strictMono : StrictMono nnrealToWithZeroMult := by
  intro a b hab
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := (pos_iff_ne_zero.mp hab)
    simp only [nnrealToWithZeroMult, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
      ↓reduceIte, hb]
    exact WithZero.zero_lt_coe _
  · have hb : b ≠ 0 := pos_iff_ne_zero.mp ((pos_iff_ne_zero.mpr ha).trans hab)
    simp only [nnrealToWithZeroMult, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, ha, hb, ↓reduceIte]
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
    have ha_pos : (0 : ℝ) < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
    exact Real.log_lt_log ha_pos (NNReal.coe_lt_coe.mpr hab)

theorem nnrealToWithZeroMult_mono : Monotone nnrealToWithZeroMult :=
  nnrealToWithZeroMult_strictMono.monotone

/-- Transport a rank-1 valuation `v : Valuation K ℝ≥0` (as in `ExternalLiterature`) to
`Valuation K (WithZero (Multiplicative ℝ))` (as in `Section4_CartierCore`). -/
def valNNRealToMult {K : Type u} [Field K] (v : Valuation K ℝ≥0) :
    Valuation K (WithZero (Multiplicative ℝ)) where
  toFun x := nnrealToWithZeroMult (v x)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp
  map_add_le_max' x y := by
    rcases le_total (v x) (v y) with h | h
    · rw [max_eq_right (nnrealToWithZeroMult_mono h)]
      exact nnrealToWithZeroMult_mono ((v.map_add x y).trans (max_le h le_rfl))
    · rw [max_eq_left (nnrealToWithZeroMult_mono h)]
      exact nnrealToWithZeroMult_mono ((v.map_add x y).trans (max_le le_rfl h))

theorem valNNRealToMult_le_one_iff {K : Type u} [Field K] (v : Valuation K ℝ≥0) (x : K) :
    valNNRealToMult v x ≤ 1 ↔ v x ≤ 1 := by
  change nnrealToWithZeroMult (v x) ≤ 1 ↔ v x ≤ 1
  rw [← map_one nnrealToWithZeroMult]
  exact nnrealToWithZeroMult_strictMono.le_iff_le

theorem valNNRealToMult_lt_one_iff {K : Type u} [Field K] (v : Valuation K ℝ≥0) (x : K) :
    valNNRealToMult v x < 1 ↔ v x < 1 := by
  change nnrealToWithZeroMult (v x) < 1 ↔ v x < 1
  rw [← map_one nnrealToWithZeroMult]
  exact nnrealToWithZeroMult_strictMono.lt_iff_lt

end RankOneBridge

/-! ### Part 1: Definitions 4.6 & 4.9 — Windowed Valuations, Analyticity, Adapted Pairs & Certificates -/

section WindowedValuationsAndAnalyticity

variable {F : Type u} [Field F] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

/-- Algebraic windowed disc valuation `v_D^{(W)}(h) = sup_{0 ≤ n ≤ W} v(c_n)` in multiplicative
convention (arbitrary valuation rank, matching `paper.tex` Definition 3.8).
Additive `v_D^{(W)}(h) ≥ 0` corresponds to `discWindowVal v W c ≤ 1`. -/
def discWindowVal (v : Valuation F Γ₀) (W : ℕ) (c : ℕ → F) : Γ₀ :=
  supZero (Finset.range (W + 1)) (fun n => v (c n))

theorem discWindowVal_le_iff (v : Valuation F Γ₀) (W : ℕ) (c : ℕ → F) (B : Γ₀) :
    discWindowVal v W c ≤ B ↔ ∀ n : ℕ, n ≤ W → v (c n) ≤ B := by
  unfold discWindowVal
  constructor
  · intro h n hn
    exact (le_supZero (f := fun n => v (c n)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans h
  · intro h
    exact supZero_le fun n hn => h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

theorem discWindowVal_mono (v : Valuation F Γ₀) {W₁ W₂ : ℕ} (hW : W₁ ≤ W₂) (c : ℕ → F) :
    discWindowVal v W₁ c ≤ discWindowVal v W₂ c :=
  supZero_mono (Finset.range_mono (Nat.add_le_add_right hW 1)) _

/-- Algebraic windowed annulus valuation `v_γ^{(W)}(h) = sup_{|n| ≤ W} v(a_n) · ρ^n` in
multiplicative convention (arbitrary valuation rank, where `ρ ∈ Γ₀ˣ` represents the circle radius
`v(X₁) = ρ`, i.e., `exp(-γ)` in rank 1). -/
def annulusWindowVal (v : Valuation F Γ₀) (W : ℕ) (ρ : Γ₀ˣ) (a : ℤ → F) : Γ₀ :=
  supZero (Finset.Icc (-(W : ℤ)) (W : ℤ)) (fun n => v (a n) * ((ρ ^ n : Γ₀ˣ) : Γ₀))

/-- Nonconstant windowed annulus valuation `sup_{0 < |n| ≤ W} v(a_n) · ρ^n` (used in `Ψ_ann`). -/
def annulusNonconstWindowVal (v : Valuation F Γ₀) (W : ℕ) (ρ : Γ₀ˣ) (a : ℤ → F) : Γ₀ :=
  supZero ((Finset.Icc (-(W : ℤ)) (W : ℤ)).erase 0) (fun n => v (a n) * ((ρ ^ n : Γ₀ˣ) : Γ₀))

theorem annulusWindowVal_le_iff (v : Valuation F Γ₀) (W : ℕ) (ρ : Γ₀ˣ) (a : ℤ → F) (B : Γ₀) :
    annulusWindowVal v W ρ a ≤ B ↔ ∀ n : ℤ, n.natAbs ≤ W → v (a n) * ((ρ ^ n : Γ₀ˣ) : Γ₀) ≤ B := by
  unfold annulusWindowVal
  constructor
  · intro h n hn
    have hmem : n ∈ Finset.Icc (-(W : ℤ)) (W : ℤ) := by
      rw [Finset.mem_Icc]
      have habs : |n| ≤ (W : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hn
      exact abs_le.mp habs
    exact (le_supZero (f := fun n => v (a n) * ((ρ ^ n : Γ₀ˣ) : Γ₀)) hmem).trans h
  · intro h
    refine supZero_le fun n hn => h n ?_
    rw [Finset.mem_Icc] at hn
    have habs : |n| ≤ (W : ℤ) := abs_le.mpr hn
    rw [← Int.natCast_natAbs] at habs
    exact_mod_cast habs

theorem annulusNonconstWindowVal_le_iff (v : Valuation F Γ₀) (W : ℕ) (ρ : Γ₀ˣ) (a : ℤ → F) (B : Γ₀) :
    annulusNonconstWindowVal v W ρ a ≤ B ↔
      ∀ n : ℤ, n ≠ 0 → n.natAbs ≤ W → v (a n) * ((ρ ^ n : Γ₀ˣ) : Γ₀) ≤ B := by
  unfold annulusNonconstWindowVal
  constructor
  · intro h n hn0 hn
    have hmem : n ∈ (Finset.Icc (-(W : ℤ)) (W : ℤ)).erase 0 := by
      rw [Finset.mem_erase, Finset.mem_Icc]
      refine ⟨hn0, ?_⟩
      have habs : |n| ≤ (W : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hn
      exact abs_le.mp habs
    exact (le_supZero (f := fun n => v (a n) * ((ρ ^ n : Γ₀ˣ) : Γ₀)) hmem).trans h
  · intro h
    refine supZero_le fun n hn => ?_
    rw [Finset.mem_erase, Finset.mem_Icc] at hn
    have habs : |n| ≤ (W : ℤ) := abs_le.mpr hn.2
    rw [← Int.natCast_natAbs] at habs
    exact h n hn.1 (by exact_mod_cast habs)

/-- Formal open-disc analyticity of a Taylor series `y = ∑ y_n Z^n` on `D = {v(Z) < 1}` over a
rank-1 valued field `(L', v)`: bounded on every closed subdisc `{v(Z) ≤ r}` with `r < 1`. -/
def IsAnalyticOnOpenDisc {L' : Type u} [Field L']
    (v : Valuation L' (WithZero (Multiplicative ℝ))) (y : ℕ → L') : Prop :=
  ∀ r : WithZero (Multiplicative ℝ), r < 1 →
    ∃ B : WithZero (Multiplicative ℝ), ∀ n : ℕ, v (y n) * r ^ n ≤ B

theorem isAnalyticOnOpenDisc_of_bdd {L' : Type u} [Field L']
    (v : Valuation L' (WithZero (Multiplicative ℝ))) {y : ℕ → L'}
    {B : WithZero (Multiplicative ℝ)} (hB : ∀ n : ℕ, v (y n) ≤ B) :
    IsAnalyticOnOpenDisc v y := by
  intro r hr
  refine ⟨B, fun n => ?_⟩
  have hrn : r ^ n ≤ 1 := pow_le_one' hr.le n
  calc v (y n) * r ^ n ≤ B * 1 := mul_le_mul' (hB n) hrn
    _ = B := mul_one B

theorem isAnalyticOnOpenDisc_sub {L' : Type u} [Field L']
    (v : Valuation L' (WithZero (Multiplicative ℝ))) {y₁ y₂ : ℕ → L'}
    (h₁ : IsAnalyticOnOpenDisc v y₁) (h₂ : IsAnalyticOnOpenDisc v y₂) :
    IsAnalyticOnOpenDisc v (fun n => y₁ n - y₂ n) := by
  intro r hr
  obtain ⟨B₁, hB₁⟩ := h₁ r hr
  obtain ⟨B₂, hB₂⟩ := h₂ r hr
  refine ⟨max B₁ B₂, fun n => ?_⟩
  have hsub := v.map_sub (y₁ n) (y₂ n)
  rcases le_total (v (y₁ n)) (v (y₂ n)) with hle | hle
  · rw [max_eq_right hle] at hsub
    exact (mul_le_mul' hsub le_rfl).trans ((hB₂ n).trans (le_max_right _ _))
  · rw [max_eq_left hle] at hsub
    exact (mul_le_mul' hsub le_rfl).trans ((hB₁ n).trans (le_max_left _ _))

theorem isAnalyticOnOpenDisc_add {L' : Type u} [Field L']
    (v : Valuation L' (WithZero (Multiplicative ℝ))) {y₁ y₂ : ℕ → L'}
    (h₁ : IsAnalyticOnOpenDisc v y₁) (h₂ : IsAnalyticOnOpenDisc v y₂) :
    IsAnalyticOnOpenDisc v (fun n => y₁ n + y₂ n) := by
  intro r hr
  obtain ⟨B₁, hB₁⟩ := h₁ r hr
  obtain ⟨B₂, hB₂⟩ := h₂ r hr
  refine ⟨max B₁ B₂, fun n => ?_⟩
  have hadd := v.map_add (y₁ n) (y₂ n)
  rcases le_total (v (y₁ n)) (v (y₂ n)) with hle | hle
  · rw [max_eq_right hle] at hadd
    exact (mul_le_mul' hadd le_rfl).trans ((hB₂ n).trans (le_max_right _ _))
  · rw [max_eq_left hle] at hadd
    exact (mul_le_mul' hadd le_rfl).trans ((hB₁ n).trans (le_max_left _ _))

/-- Analytic Artin–Schreier splitting of a Taylor series `a : ℕ → L'` on the open disc `D`:
there exists an analytic series `y : ℕ → L'` on `D` with `(y^p - y)_n = a_n` for all `n : ℕ`. -/
def SplitsAnalyticallyOnDisc (p : ℕ) {L' : Type u} [Field L']
    (v : Valuation L' (WithZero (Multiplicative ℝ))) (a : ℕ → L') : Prop :=
  ∃ y : ℕ → L', IsAnalyticOnOpenDisc v y ∧ ∀ n : ℕ, wpCoeffNat p y n = a n

/-- **Exact identification with `Section3_LocalAlgebra.windowedDiscVal` (`def:window`):** -/
theorem discWindowVal_eq_windowedDiscVal (v : Valuation F Γ₀) (W : ℕ) (c : ℕ → F) :
    discWindowVal v W c = windowedDiscVal v W c := by
  refine le_antisymm ?_ ?_
  · refine supZero_le fun n hn => ?_
    exact Finset.le_sup (f := fun n => v (c n)) hn
  · refine Finset.sup_le fun n hn => ?_
    exact le_supZero (f := fun n => v (c n)) hn

/-- **Exact identification with `Section3_LocalAlgebra.windowedAnnulusVal` (`def:window`):** -/
theorem annulusWindowVal_eq_windowedAnnulusVal (v : Valuation F Γ₀) (W : ℕ) (ρ : Γ₀ˣ) (a : ℤ → F) :
    annulusWindowVal v W ρ a = windowedAnnulusVal v W a ρ := by
  refine le_antisymm ?_ ?_
  · refine supZero_le fun n hn => ?_
    exact Finset.le_sup (f := fun n => v (a n) * ((ρ ^ n : Γ₀ˣ) : Γ₀)) hn
  · refine Finset.sup_le fun n hn => ?_
    exact le_supZero (f := fun n => v (a n) * ((ρ ^ n : Γ₀ˣ) : Γ₀)) hn

/-- **Bridge from `Section3_LocalAlgebra` Lemma 3.7(1) to the v5 `p * N` disc window:**
For any nonzero `g ∈ L(pH)` (pole degree `≤ p * N`) represented by `D : BerkovichDiscData v (p * N)`,
the `p * N`-windowed algebraic valuation equals the true type-II Gauss norm `D.v_eta D.h`. -/
theorem berkovich_disc_pN_window_eq {L : Type u} [Field L] {v : Valuation L ℝ≥0} {p N : ℕ}
    (D : BerkovichDiscData.{u} v (p * N)) :
    discWindowVal v (p * N) D.taylorCoeff = D.v_eta D.h ∧
    (discWindowVal (valNNRealToMult v) (p * N) D.taylorCoeff ≤ 1 ↔ D.v_eta D.h ≤ 1) := by
  have h1 : discWindowVal v (p * N) D.taylorCoeff = D.v_eta D.h := by
    rw [discWindowVal_eq_windowedDiscVal]
    exact windowedDiscVal_eq_v_eta D
  refine ⟨h1, ?_⟩
  rw [discWindowVal_le_iff]
  constructor
  · intro h
    rw [← h1, discWindowVal_le_iff]
    intro n hn
    exact (valNNRealToMult_le_one_iff v (D.taylorCoeff n)).mp (h n hn)
  · intro h n hn
    have hle : v (D.taylorCoeff n) ≤ 1 := by
      rw [← h1] at h
      exact (discWindowVal_le_iff v (p * N) D.taylorCoeff 1).mp h n hn
    exact (valNNRealToMult_le_one_iff v (D.taylorCoeff n)).mpr hle

/-- **Bridge from `Section3_LocalAlgebra` Lemma 3.7(2) to the v5 `p * N` annulus window:**
For any nonzero `g ∈ L(pH)` (pole degree `≤ p * N`) on a split-node annulus
`A : BerkovichAnnulusData v (p * N)` and ANY real radius `γ ∈ (0, -log(v π_q))` (rational OR
irrational), the `p * N`-windowed additive annulus valuation `windowedAnnulusValAdd v (p * N)`
attains the global minimum over all `n ∈ ℤ` at an index `|n| ≤ p * N`. -/
theorem berkovich_annulus_pN_window_eq {L : Type u} [Field L] {v : Valuation L ℝ≥0} {p N : ℕ}
    (A : BerkovichAnnulusData.{u} v (p * N)) {γ : ℝ} (hγ0 : 0 < γ)
    (hγL : γ < -Real.log (v A.pi_q : ℝ)) :
    ∃ n₀ : ℤ, n₀.natAbs ≤ p * N ∧ A.laurentCoeff n₀ ≠ 0 ∧
      windowedAnnulusValAdd v (p * N) A.laurentCoeff γ =
        ((annulusWeight v A.laurentCoeff γ n₀ : ℝ) : WithTop ℝ) ∧
      ∀ n : ℤ,
        windowedAnnulusValAdd v (p * N) A.laurentCoeff γ ≤
          addValReal v (A.laurentCoeff n) + (((n : ℝ) * γ : ℝ) : WithTop ℝ) :=
  windowedAnnulusValAdd_eq_min A hγ0 hγL

/-- **Definition 4.9 (`def:certificate`, arbitrary-rank windowed disc certificate):**
Over ANY valued field `(F, v)` of arbitrary valuation rank, a function with center value `f₀` and
certificate remainder Taylor coefficients `g_taylor` satisfies the v5 `p * N`-windowed disc
certificate iff `v_D^{(pN)}(g) ≤ 1` (additively `≥ 0`) and `f₀ ∈ ℘(F)`. -/
def IsDiscCertPred (v : Valuation F Γ₀) (p N : ℕ) (f₀ : F) (g_taylor : ℕ → F) : Prop :=
  discWindowVal v (p * N) g_taylor ≤ 1 ∧ ∃ c : F, Section4.wp p c = f₀

/-- **Definition 4.9 (`def:certificate`, arbitrary-rank windowed annulus certificate):**
Over ANY valued field `(F, v)` of arbitrary valuation rank and circle radius weight `ρ ∈ Γ₀ˣ`,
a remainder Laurent expansion `g_laurent` satisfies the nonconstant v5 `p * N`-windowed annulus
bound iff `sup_{0 < |n| ≤ pN} v(g_n) · ρ^n ≤ 1` (additively `≥ 0`). -/
def IsAnnulusCertPred (v : Valuation F Γ₀) (p N : ℕ) (ρ : Γ₀ˣ) (g_laurent : ℤ → F) : Prop :=
  annulusNonconstWindowVal v (p * N) ρ g_laurent ≤ 1

/-- **Arbitrary-rank annulus splitting predicate (`paper.tex` `Ψ_ann` case (II)):**
Every nonconstant mode `0 < |n| ≤ pN` has strictly positive additive weight (`< 1`
multiplicatively), and the constant term lies in `℘(F)`. -/
def IsAnnulusSplitPred (v : Valuation F Γ₀) (p N : ℕ) (ρ : Γ₀ˣ) (g_laurent : ℤ → F) : Prop :=
  annulusNonconstWindowVal v (p * N) ρ g_laurent < 1 ∧ ∃ c : F, Section4.wp p c = g_laurent 0

/-- **Effective `L_val` valuation-ring reduction of the disc certificate (`cor:effective`):**
Over any valued field `(F, v)`, the minor-maximality condition `∀ σ, v(det B_σ) ≤ v(det B_e)`
(with `det B_e ≠ 0`) and the v5 `p * N`-windowed certificate `v_D^{(pN)}(g) ≤ 1` reduce to a
finite conjunction of valuation-ring membership atoms `· ∈ ValRing v` (quantifier-free in `L_val`). -/
theorem effective_disc_cert_valRing_iff {V : Type w} [AddCommGroup V] [Module F V]
    {R N : ℕ} (b : Module.Basis (Fin R) F V) (c : Fin N → (V →ₗ[F] F))
    (v : Valuation F Γ₀) (e : Fin R → Fin N) (hdet : (evalSubMatrix b c e).det ≠ 0)
    (p : ℕ) (g_taylor : ℕ → F) :
    ((∀ σ : Fin R → Fin N, Function.Injective σ →
        v (evalSubMatrix b c σ).det ≤ v (evalSubMatrix b c e).det) ∧
      discWindowVal v (p * N) g_taylor ≤ 1) ↔
    ((∀ σ : Fin R → Fin N, Function.Injective σ →
        (evalSubMatrix b c σ).det / (evalSubMatrix b c e).det ∈ ValRing v) ∧
      (∀ k : ℕ, k ≤ p * N → g_taylor k ∈ ValRing v)) := by
  have hdet_pos : 0 < v (evalSubMatrix b c e).det :=
    lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff v).mpr hdet))
  constructor
  · rintro ⟨hmax, hwin⟩
    refine ⟨fun σ hσ => ?_, fun k hk => ?_⟩
    · change v ((evalSubMatrix b c σ).det / (evalSubMatrix b c e).det) ≤ 1
      rw [Valuation.map_div, div_le_one₀ hdet_pos]
      exact hmax σ hσ
    · exact (discWindowVal_le_iff v (p * N) g_taylor 1).mp hwin k hk
  · rintro ⟨hmax, hwin⟩
    refine ⟨fun σ hσ => ?_, (discWindowVal_le_iff v (p * N) g_taylor 1).mpr fun k hk => hwin k hk⟩
    have hmem : v ((evalSubMatrix b c σ).det / (evalSubMatrix b c e).det) ≤ 1 := hmax σ hσ
    rw [Valuation.map_div, div_le_one₀ hdet_pos] at hmem
    exact hmem

/-- **Effective `L_val` valuation-ring reduction of the weighted annulus certificate (`cor:effective`):**
When the circle radius weight is realized by `b_ρ ∈ Fˣ` (`v b_ρ = ρ`), both the weighted minor
maximality and the v5 `p * N`-windowed annulus bound reduce to a finite conjunction of
valuation-ring membership atoms `· ∈ ValRing v`. -/
theorem effective_annulus_cert_valRing_iff {V : Type w} [AddCommGroup V] [Module F V]
    {R N : ℕ} (b : Module.Basis (Fin R) F V)
    (c : { n : ℤ // n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0 } → (V →ₗ[F] F))
    (v : Valuation F Γ₀) (b_ρ : Fˣ)
    (e : Fin R → { n : ℤ // n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0 })
    (hdet : (evalSubMatrix b c e).det ≠ 0)
    (p : ℕ) (g_laurent : ℤ → F) :
    let ρ : Γ₀ˣ := Units.mk0 (v (b_ρ : F)) ((Valuation.ne_zero_iff v).mpr b_ρ.ne_zero)
    ((∀ σ : Fin R → { n : ℤ // n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0 },
        Function.Injective σ →
        v (evalSubMatrix b c σ).det * ∏ r : Fin R, ((ρ ^ (σ r).1 : Γ₀ˣ) : Γ₀) ≤
        v (evalSubMatrix b c e).det * ∏ r : Fin R, ((ρ ^ (e r).1 : Γ₀ˣ) : Γ₀)) ∧
      IsAnnulusCertPred v p N ρ g_laurent) ↔
    ((∀ σ : Fin R → { n : ℤ // n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0 },
        Function.Injective σ →
        ((evalSubMatrix b c σ).det * ∏ r : Fin R, ((b_ρ ^ (σ r).1 : Fˣ) : F)) /
        ((evalSubMatrix b c e).det * ∏ r : Fin R, ((b_ρ ^ (e r).1 : Fˣ) : F)) ∈ ValRing v) ∧
      (∀ n : ℤ, n ≠ 0 → n.natAbs ≤ p * N → g_laurent n * ((b_ρ ^ n : Fˣ) : F) ∈ ValRing v)) := by
  intro ρ
  let φ : Fˣ →* Γ₀ˣ :=
    { toFun := fun x => Units.mk0 (v (x : F)) ((Valuation.ne_zero_iff v).mpr x.ne_zero)
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp }
  have hzpow_val : ∀ n : ℤ, v ((b_ρ ^ n : Fˣ) : F) = ((ρ ^ n : Γ₀ˣ) : Γ₀) := fun n =>
    congrArg Units.val (map_zpow φ b_ρ n)
  have hprod_val : ∀ σ : Fin R → { n : ℤ // n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0 },
      v (∏ r : Fin R, ((b_ρ ^ (σ r).1 : Fˣ) : F)) =
        ∏ r : Fin R, ((ρ ^ (σ r).1 : Γ₀ˣ) : Γ₀) := by
    intro σ
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ => hzpow_val (σ r).1
  have hden_pos : 0 < v (evalSubMatrix b c e).det * ∏ r : Fin R, ((ρ ^ (e r).1 : Γ₀ˣ) : Γ₀) := by
    refine mul_pos (lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff v).mpr hdet))) ?_
    exact Finset.prod_pos fun r _ => lt_of_le_of_ne zero_le (Ne.symm (ρ ^ (e r).1).ne_zero)
  constructor
  · rintro ⟨hmax, hwin⟩
    refine ⟨fun σ hσ => ?_, fun n hn0 hn => ?_⟩
    · change v (((evalSubMatrix b c σ).det * ∏ r : Fin R, ((b_ρ ^ (σ r).1 : Fˣ) : F)) /
        ((evalSubMatrix b c e).det * ∏ r : Fin R, ((b_ρ ^ (e r).1 : Fˣ) : F))) ≤ 1
      rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, hprod_val σ, hprod_val e,
        div_le_one₀ hden_pos]
      exact hmax σ hσ
    · change v (g_laurent n * ((b_ρ ^ n : Fˣ) : F)) ≤ 1
      rw [Valuation.map_mul, hzpow_val n]
      exact (annulusNonconstWindowVal_le_iff v (p * N) ρ g_laurent 1).mp hwin n hn0 hn
  · rintro ⟨hmax, hwin⟩
    refine ⟨fun σ hσ => ?_, ?_⟩
    · have hmem : v (((evalSubMatrix b c σ).det * ∏ r : Fin R, ((b_ρ ^ (σ r).1 : Fˣ) : F)) /
          ((evalSubMatrix b c e).det * ∏ r : Fin R, ((b_ρ ^ (e r).1 : Fˣ) : F))) ≤ 1 := hmax σ hσ
      rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, hprod_val σ, hprod_val e,
        div_le_one₀ hden_pos] at hmem
      exact hmem
    · rw [IsAnnulusCertPred, annulusNonconstWindowVal_le_iff]
      intro n hn0 hn
      have hmem : v (g_laurent n * ((b_ρ ^ n : Fˣ) : F)) ≤ 1 := hwin n hn0 hn
      rwa [Valuation.map_mul, hzpow_val n] at hmem

/-- **Definition 4.9 (`def:adapted`):**
A pair `(x, β)` with `x ∈ F`, `β ∈ Lˣ` is *adapted* to a residue disc `D` at a type-II point `η`
if `v_η(x / β) = 1` (additive `0`), its reduction `ξ = res(x / β)` is separating (`p`-independent
over `k(C_η)^p`), `ξ` is regular at `ζ_D`, `dξ` has neither zero nor pole at `ζ_D`, and `x` has no
pole in `D` (so `dx = β ε dZ` is a unit on `D` and `div(dx)` is disjoint from `D`). -/
structure AdaptedPair (p : ℕ) [Fact p.Prime] {L : Type u} [Field L] {F : Type u} [Field F]
    [Algebra L F] [CharP F p] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v_eta : Valuation F Γ₀) (ordAtDisc : ResField v_eta → WithTop ℤ)
    (ordDerivAtDisc : ResField v_eta → WithTop ℤ) (hasNoPoleInDisc : F → Prop) where
  x : F
  β : Lˣ
  val_ratio_eq_one : v_eta (x / algebraMap L F (β : L)) = 1
  res_separating : pLinearIndepRes v_eta p (val_ratio_eq_one.le)
  res_regular_at_disc : (0 : WithTop ℤ) ≤
    ordAtDisc (resMap v_eta ⟨x / algebraMap L F (β : L), val_ratio_eq_one.le⟩)
  res_deriv_unit_at_disc :
    ordDerivAtDisc (resMap v_eta ⟨x / algebraMap L F (β : L), val_ratio_eq_one.le⟩) = 0
  no_pole_in_disc : hasNoPoleInDisc x

end WindowedValuationsAndAnalyticity

/-! ### Part 2: Core Analytic & Algebraic Ingredients for Theorem 4.10 (`thm:cert`) -/

section Theorem410Ingredients

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Gaussian elimination / unit-pivot integral basis (`paper.tex` Theorem 4.10, line 505):**
Over ANY valued field `(F, v)`, if `V` has `F`-basis `b : Fin R → V` and `c : I → (V →ₗ[F] F)`
is an injective finite family of evaluation forms, then there exists a pivot selection
`e : Fin R → I` and a basis `h : Fin R → V` of `V` such that:
1. `c (e r) (h j) = δ_{r, j}` (unit diagonal pivots),
2. `sup_{n ∈ I} v(c_n(h_j)) = 1` for every `j` (every basis vector has Gauss norm `1`), and
3. every `R × R` minor of `(c_n(h_j))` is integral (`≤ 1`) while the pivot minor is `1`. -/
theorem exists_unit_pivot_basis {F : Type u} [Field F] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] {V : Type w} [AddCommGroup V] [Module F V]
    {R : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis (Fin R) F V) (c : I → (V →ₗ[F] F)) (v : Valuation F Γ₀)
    (hinj : Function.Injective (fun h : V => fun n : I => c n h)) :
    ∃ (e : Fin R → I) (h : Module.Basis (Fin R) F V),
      Function.Injective e ∧
      (∀ r j : Fin R, c (e r) (h j) = if r = j then 1 else 0) ∧
      (∀ j : Fin R, supZero (Finset.univ : Finset I) (fun n => v (c n (h j))) = 1) ∧
      (evalSubMatrix h c e).det = 1 ∧
      (∀ σ : Fin R → I, v (evalSubMatrix h c σ).det ≤ 1) := by
  obtain ⟨e, hinj_e, hdet_e, hmax_e⟩ :=
    exists_cramer_maximizer_of_injective b c v (fun _ => 1) hinj
  -- Define the linear equivalence `Φ : (Fin R → F) ≃ₗ[F] V` given by `cramerProj b c e`.
  let evalE : V →ₗ[F] (Fin R → F) :=
    { toFun := fun x r => c (e r) x
      map_add' := fun x y => by ext r; simp
      map_smul' := fun a x => by ext r; simp }
  let Φ : (Fin R → F) ≃ₗ[F] V :=
    LinearEquiv.ofLinearMap (cramerProj b c e) evalE
      (LinearMap.ext fun x => cramerProj_self b c e hdet_e x)
      (LinearMap.ext fun z => funext fun r => cramerProj_eval b c e hdet_e z r)
  let h : Module.Basis (Fin R) F V := (Pi.basisFun F (Fin R)).map Φ
  have hh_apply : ∀ j : Fin R, h j = cramerProj b c e (Pi.single j 1) := by
    intro j
    simp [h, Φ, Pi.basisFun_apply]
  have hpivot : ∀ r j : Fin R, c (e r) (h j) = if r = j then 1 else 0 := by
    intro r j
    rw [hh_apply, cramerProj_eval b c e hdet_e (Pi.single j 1) r, Pi.single_apply]
  have hsub_one : evalSubMatrix h c e = 1 := by
    ext r j
    simp only [evalSubMatrix, Matrix.submatrix_apply, evalMatrix, id, Matrix.one_apply]
    exact hpivot r j
  have hnorm : ∀ j : Fin R, supZero (Finset.univ : Finset I) (fun n => v (c n (h j))) = 1 := by
    intro j
    rw [hh_apply]
    have hiso := cramerProj_isometry b c v (fun _ => 1) e hdet_e
      (fun σ _ => hmax_e σ) (Pi.single j 1)
    simp only [Units.val_one, one_mul] at hiso
    rw [hiso]
    refine le_antisymm ?_ ?_
    · refine supZero_le fun r _ => ?_
      by_cases hrj : r = j
      · subst hrj; simp
      · simp [Pi.single_eq_of_ne hrj]
    · have h1 : (1 : Γ₀) = v ((Pi.single j (1 : F) : Fin R → F) j) := by simp
      rw [h1]
      exact le_supZero (f := fun r : Fin R => v ((Pi.single j (1 : F) : Fin R → F) r))
        (Finset.mem_univ j)
  -- Express `evalMatrix h c = evalMatrix b c * (evalSubMatrix b c e)⁻¹` so every minor scales by
  -- `det(B_e)⁻¹` and therefore has valuation `≤ 1`.
  have hminor : ∀ σ : Fin R → I, v (evalSubMatrix h c σ).det ≤ 1 := by
    intro σ
    have hmul : evalSubMatrix h c σ = evalSubMatrix b c σ * (evalSubMatrix b c e)⁻¹ := by
      ext r j
      rw [Matrix.mul_apply]
      simp only [evalSubMatrix, Matrix.submatrix_apply, evalMatrix, id,
        hh_apply, cramerProj, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Module.Basis.equivFun_symm_apply, Matrix.mulVecLin_apply, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact mul_comm _ _
    rw [hmul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      Valuation.map_mul, map_inv₀, ← div_eq_mul_inv]
    have hdet_pos : 0 < v (evalSubMatrix b c e).det :=
      lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff v).mpr hdet_e))
    have hle := hmax_e σ
    simp only [Units.val_one, Finset.prod_const_one, mul_one] at hle
    exact (div_le_one₀ hdet_pos).mpr hle
  exact ⟨e, h, hinj_e, hpivot, hnorm, by rw [hsub_one, Matrix.det_one], hminor⟩

/-- **Exact formal right-inverse to `wpCoeffNat` (Theorem 4.10 `⇐`, `z = -∑_{k ≥ 0} g^{p^k}`):**
Over any characteristic-`p` commutative ring `R`, given `g : ℕ → R` with `g 0 = 0`, the series
`z_0 = 0`, `z_n = Y_n(g) = -∑_{s=0}^{v_p(n)} g_{n/p^s}^{p^s}` (`n ≥ 1`) satisfies
`(z^p - z)_n = g_n` for EVERY `n : ℕ`. -/
theorem wpCoeffNat_formalASNat {R : Type u} [CommRing R] [CharP R p]
    {g : ℕ → R} (hg0 : g 0 = 0) :
    let z : ℕ → R := fun n => if n = 0 then 0 else formalASNat p g n
    ∀ n : ℕ, wpCoeffNat p z n = g n := by
  intro z n
  by_cases hn0 : n = 0
  · subst hn0
    simp [wpCoeffNat, frobCoeffNat, z, zero_pow hp.out.ne_zero, hg0]
  · by_cases hdvd : p ∣ n
    · have hm0 : n / p ≠ 0 := by
        intro h0
        have hmul := Nat.mul_div_cancel' hdvd
        rw [h0, mul_zero] at hmul
        exact hn0 hmul.symm
      have hfac : (n / p).factorization p + 1 = n.factorization p := by
        have hmul : n = p * (n / p) := (Nat.mul_div_cancel' hdvd).symm
        conv_rhs => rw [hmul]
        rw [Nat.factorization_mul hp.out.ne_zero hm0, Finsupp.add_apply, hp.out.factorization_self]
        omega
      simp only [wpCoeffNat, frobCoeffNat, hdvd, ↓reduceIte, z, hm0, hn0]
      unfold formalASNat
      have hsum :
          ∑ s ∈ Finset.range ((n / p).factorization p + 1), ((g (n / p / p ^ s)) ^ p ^ s) ^ p =
            ∑ s ∈ Finset.range ((n / p).factorization p + 1), (g (n / p ^ (s + 1))) ^ p ^ (s + 1) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← pow_mul, ← pow_succ, Nat.div_div_eq_div_mul, ← pow_succ']
      rw [neg_pow_char, sum_pow_char, hsum, ← hfac,
        Finset.sum_range_succ' (fun s => (g (n / p ^ s)) ^ p ^ s) ((n / p).factorization p + 1)]
      simp only [pow_zero, Nat.div_one, pow_one]
      ring
    · have hfac0 : n.factorization p = 0 := by
        by_contra hne
        have hpos : 1 ≤ n.factorization p := Nat.pos_of_ne_zero hne
        have hord := Nat.ordProj_dvd n p
        exact hdvd ((Nat.pow_dvd_pow p hpos).trans hord |> fun h => by simpa using h)
      simp only [wpCoeffNat, frobCoeffNat, hdvd, ↓reduceIte, z, hn0, formalASNat, hfac0,
        Nat.zero_add, Finset.sum_range_one, pow_zero, Nat.div_one, pow_one]
      ring

/-- **Bounded analytic solution `z = -∑_{k ≥ 0} g^{p^k}` (Theorem 4.10 `⇐`):**
If `g : ℕ → L'` has `g 0 = 0` and `∀ n, v (g n) ≤ 1`, then `z_0 = 0`, `z_n = Y_n(g)` satisfies
`∀ n, v (z n) ≤ 1` (hence `IsAnalyticOnOpenDisc v z`) and `∀ n, wpCoeffNat p z n = g n`. -/
theorem exists_bounded_formal_wp_solution {L' : Type u} [Field L'] [CharP L' p]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L' Γ₀)
    {g : ℕ → L'} (hg0 : g 0 = 0) (hbdd : ∀ n : ℕ, v (g n) ≤ 1) :
    ∃ z : ℕ → L', z 0 = 0 ∧ (∀ n : ℕ, v (z n) ≤ 1) ∧ (∀ n : ℕ, wpCoeffNat p z n = g n) := by
  let z : ℕ → L' := fun n => if n = 0 then 0 else formalASNat p g n
  refine ⟨z, by simp [z], ?_, wpCoeffNat_formalASNat hg0⟩
  intro n
  by_cases hn0 : n = 0
  · simp [z, hn0]
  · simp only [z, hn0, ↓reduceIte, formalASNat, Valuation.map_neg]
    refine val_sum_le_of_forall v _ _ fun s _ => ?_
    rw [Valuation.map_pow]
    exact pow_le_one' (hbdd _) _

/-- **Unconditional open-disc Gauss-norm bound for `℘(w) = g` (Theorem 4.10, line 511):**
Over a rank-1 valued field `(L', v)`, if `w : ℕ → L'` is analytic on the open disc `D`
(`IsAnalyticOnOpenDisc v w`), `∀ n, wpCoeffNat p w n = g n`, and `∀ n, v (g n) ≤ μ` with `1 ≤ μ`,
then `∀ n : ℕ, v (w n) ^ p ≤ μ` (additively, `v_D(w) ≥ min(0, v_D(g) / p)`). -/
theorem gauss_norm_of_wp_eq_analytic {L' : Type u} [Field L']
    (v : Valuation L' (WithZero (Multiplicative ℝ)))
    {w g : ℕ → L'} {μ : WithZero (Multiplicative ℝ)}
    (hμ : 1 ≤ μ) (hg : ∀ n : ℕ, v (g n) ≤ μ)
    (hw_an : IsAnalyticOnOpenDisc v w) (hwp : ∀ n : ℕ, wpCoeffNat p w n = g n) :
    ∀ n : ℕ, v (w n) ^ p ≤ μ := by
  intro n₀
  by_contra hgt
  push Not at hgt
  set ν : WithZero (Multiplicative ℝ) := v (w n₀)
  have hν_gt1 : 1 < ν := by
    by_contra hle
    push Not at hle
    have hpow : ν ^ p ≤ 1 := pow_le_one' hle p
    exact not_lt_of_ge (hpow.trans hμ) hgt
  by_cases hn0 : n₀ = 0
  · subst hn0
    have h0 := hwp 0
    have hdvd0 : p ∣ 0 := dvd_zero p
    simp only [wpCoeffNat, frobCoeffNat, hdvd0, ↓reduceIte, Nat.zero_div] at h0
    have hlt : v (w 0) < v ((w 0) ^ p) := by
      rw [Valuation.map_pow]
      simpa using pow_lt_pow_right_of_one_lt_g0 hν_gt1 hp.out.one_lt
    have hv0 : v (g 0) = ν ^ p := by
      rw [← h0, sub_eq_add_neg, v.map_add_of_distinct_val (by rw [Valuation.map_neg]; exact hlt.ne'),
        Valuation.map_neg, max_eq_left hlt.le, Valuation.map_pow]
    exact not_lt_of_ge (hv0 ▸ hg 0) hgt
  · have hn0_pos : 0 < n₀ := Nat.pos_of_ne_zero hn0
    -- Inductively prove `v(w_{p^k n_0}) = ν^{p^k}` for all `k : ℕ`.
    have hgrowth : ∀ k : ℕ, v (w (p ^ k * n₀)) = ν ^ (p ^ k) := by
      intro k
      induction k with
      | zero => simp [ν]
      | succ k ih =>
        set m : ℕ := p ^ (k + 1) * n₀
        have hdvd : p ∣ m := ⟨p ^ k * n₀, by simp only [m, pow_succ', mul_assoc]⟩
        have hdiv : m / p = p ^ k * n₀ := by
          have hrew : m = p * (p ^ k * n₀) := by simp only [m, pow_succ', mul_assoc]
          rw [hrew, Nat.mul_div_cancel_left _ hp.out.pos]
        have hm := hwp m
        simp only [wpCoeffNat, frobCoeffNat, hdvd, ↓reduceIte, hdiv] at hm
        have hwm : w m = (w (p ^ k * n₀)) ^ p - g m := by
          calc w m = (w (p ^ k * n₀)) ^ p - ((w (p ^ k * n₀)) ^ p - w m) := by ring
            _ = (w (p ^ k * n₀)) ^ p - g m := by rw [hm]
        have hp_le : p ≤ p ^ (k + 1) := by
          simpa using Nat.pow_le_pow_right hp.out.pos (Nat.succ_pos k)
        have hpow_ge : ν ^ p ≤ ν ^ (p ^ (k + 1)) := by
          rcases eq_or_lt_of_le hp_le with heq | hlt
          · rw [← heq]
          · exact (pow_lt_pow_right_of_one_lt_g0 hν_gt1 hlt).le
        have hg_lt : v (g m) < v ((w (p ^ k * n₀)) ^ p) := by
          rw [Valuation.map_pow, ih, ← pow_mul, ← pow_succ]
          exact (hg m).trans_lt (hgt.trans_le hpow_ge)
        have hne : v ((w (p ^ k * n₀)) ^ p) ≠ v (-g m) := by
          rw [Valuation.map_neg]
          exact hg_lt.ne'
        rw [hwm, sub_eq_add_neg, v.map_add_of_distinct_val hne, Valuation.map_neg,
          max_eq_left hg_lt.le, Valuation.map_pow, ih, ← pow_mul, ← pow_succ]
    -- Contradict open-disc analyticity at radius `r = exp(-M_ν / (2 n_0)) < 1`.
    have hν_ne : ν ≠ 0 := (lt_trans zero_lt_one hν_gt1).ne'
    set Mν : ℝ := Multiplicative.toAdd (WithZero.unzero hν_ne)
    have hν_coe : ν = ((Multiplicative.ofAdd Mν : Multiplicative ℝ) :
        WithZero (Multiplicative ℝ)) := by simp [Mν]
    have hMν_pos : 0 < Mν := by
      have h1 : ((Multiplicative.ofAdd (0 : ℝ) : Multiplicative ℝ) :
          WithZero (Multiplicative ℝ)) <
          ((Multiplicative.ofAdd Mν : Multiplicative ℝ) : WithZero (Multiplicative ℝ)) := by
        simpa [← hν_coe] using hν_gt1
      exact WithZero.coe_lt_coe.mp h1
    have hn0_real : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn0_pos
    set ε : ℝ := Mν / (2 * (n₀ : ℝ))
    have hε_pos : 0 < ε := div_pos hMν_pos (by positivity)
    set r : WithZero (Multiplicative ℝ) :=
      ((Multiplicative.ofAdd (-ε) : Multiplicative ℝ) : WithZero (Multiplicative ℝ))
    have hr_lt1 : r < 1 := WithZero.coe_lt_coe.mpr (show -ε < 0 by linarith)
    obtain ⟨B, hB⟩ := hw_an r hr_lt1
    have hbound_real : ∀ k : ℕ,
        ((Multiplicative.ofAdd (((p : ℝ) ^ k) * (Mν / 2)) : Multiplicative ℝ) :
          WithZero (Multiplicative ℝ)) ≤ B := by
      intro k
      have hk := hB (p ^ k * n₀)
      rw [hgrowth k, hν_coe] at hk
      have hlhs :
          (((Multiplicative.ofAdd Mν : Multiplicative ℝ) :
              WithZero (Multiplicative ℝ)) ^ (p ^ k)) * r ^ (p ^ k * n₀) =
          ((Multiplicative.ofAdd (((p : ℝ) ^ k) * (Mν / 2)) : Multiplicative ℝ) :
            WithZero (Multiplicative ℝ)) := by
        rw [← WithZero.coe_pow, ← WithZero.coe_pow, ← WithZero.coe_mul]
        congr 1
        simp only [← ofAdd_nsmul, ← ofAdd_add, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
        congr 1
        have hcancel : (n₀ : ℝ) * (-ε) = -(Mν / 2) := by
          simp only [ε]
          field_simp [hn0_real.ne']
        calc (p : ℝ) ^ k * Mν + (p : ℝ) ^ k * (n₀ : ℝ) * -ε
            = (p : ℝ) ^ k * (Mν + (n₀ : ℝ) * (-ε)) := by ring
          _ = (p : ℝ) ^ k * (Mν + -(Mν / 2)) := by rw [hcancel]
          _ = (p : ℝ) ^ k * (Mν / 2) := by ring
      rwa [hlhs] at hk
    by_cases hB0 : B = 0
    · have h0 := hbound_real 0
      rw [hB0] at h0
      exact not_lt_of_ge h0 (WithZero.zero_lt_coe _)
    · set b : ℝ := Multiplicative.toAdd (WithZero.unzero hB0)
      have hB_coe : B = ((Multiplicative.ofAdd b : Multiplicative ℝ) :
          WithZero (Multiplicative ℝ)) := by simp [b]
      obtain ⟨k, hk⟩ := exists_nat_gt (b / (Mν / 2))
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
      have hM2_pos : 0 < Mν / 2 := half_pos hMν_pos
      have hgt_b : b < (p : ℝ) ^ k * (Mν / 2) := by
        have h1 : b < (k : ℝ) * (Mν / 2) := (div_lt_iff₀ hM2_pos).mp hk
        exact h1.trans_le (mul_le_mul_of_nonneg_right hpk hM2_pos.le)
      have hle := hbound_real k
      rw [hB_coe, WithZero.coe_le_coe] at hle
      exact not_lt_of_ge hle hgt_b

private lemma nnreal_pow_lt_of_lt_one {r ε : ℝ≥0} (hr : r < 1) (hε : 0 < ε) :
    ∃ N : ℕ, r ^ N < ε := by
  by_cases hr0 : r = 0
  · refine ⟨1, ?_⟩
    simpa [hr0] using hε
  · have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hr_lt1 : (r : ℝ) < 1 := NNReal.coe_lt_coe.mpr hr
    set d : ℝ := (1 - (r : ℝ)) / (r : ℝ)
    have hd_pos : 0 < d := div_pos (by linarith) hr_pos
    have h1d : (1 : ℝ) + d = 1 / (r : ℝ) := by
      simp only [d]
      field_simp [hr_pos.ne']
      ring
    have hbern : ∀ n : ℕ, 1 + (n : ℝ) * d ≤ (1 + d) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Nat.cast_succ]
        have hnd : 0 ≤ (n : ℝ) * d := mul_nonneg (Nat.cast_nonneg n) hd_pos.le
        nlinarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 / (ε : ℝ)) / d)
    refine ⟨N, ?_⟩
    rw [← NNReal.coe_lt_coe, NNReal.coe_pow]
    have hinv_lt : 1 / (ε : ℝ) < (1 / (r : ℝ)) ^ N := by
      have h1 : 1 / (ε : ℝ) < (N : ℝ) * d := (div_lt_iff₀ hd_pos).mp hN
      have h2 : (N : ℝ) * d < 1 + (N : ℝ) * d := by linarith
      calc 1 / (ε : ℝ) < 1 + (N : ℝ) * d := h1.trans h2
        _ ≤ (1 + d) ^ N := hbern N
        _ = (1 / (r : ℝ)) ^ N := by rw [h1d]
    rw [one_div_pow] at hinv_lt
    have hrN_pos : 0 < (r : ℝ) ^ N := pow_pos hr_pos N
    exact (one_div_lt_one_div hε_pos hrN_pos).mp hinv_lt

/-- **Pointwise convergence and Henselian Artin–Schreier splitting on `D(L'')` (`paper.tex`
Theorem 4.10, line 517):**
If `g = ∑_{n ≥ 1} c_n Z^n` has `c_0 = 0` and `∀ n, v''(c_n) ≤ 1` over a complete rank-1 Henselian
valued field `(L'', v'')` of char `p`, then for every `w ∈ 𝔪_{L''}` (`v'' w < 1`), the partial sums
`∑_{n < K} c_n w^n` converge in `L''` to an element `g_val ∈ 𝔪_{L''}` with `v'' g_val ≤ v'' w < 1`,
and therefore `g_val ∈ ℘(L'')` (by Lemma 2.3(1), `as_mem_range_of_val_lt_one`). -/
theorem eval_disc_series_mem_wp_of_bounded {L'' : Type u} [Field L''] [CharP L'' p]
    (v'' : Valuation L'' ℝ≥0) [HenselianLocalRing (ValRing v'')]
    (hcomp : IsCauchyCompleteRankOne v'')
    {c : ℕ → L''} (hc0 : c 0 = 0) (hcbdd : ∀ n : ℕ, v'' (c n) ≤ 1)
    {w : L''} (hw : v'' w < 1) :
    ∃ g_val : L'',
      (∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ K : ℕ, N ≤ K →
        v'' ((∑ n ∈ Finset.range K, c n * w ^ n) - g_val) < ε) ∧
      v'' g_val ≤ v'' w ∧
      v'' g_val < 1 ∧
      ∃ u : L'', v'' u < 1 ∧ Section4.wp p u = g_val := by
  let S : ℕ → L'' := fun K => ∑ n ∈ Finset.range K, c n * w ^ n
  have hdiff_le : ∀ m n : ℕ, m ≤ n → v'' (S n - S m) ≤ v'' w ^ m := by
    intro m n hmn
    have hsub : S n - S m = ∑ k ∈ Finset.Ico m n, c k * w ^ k := by
      simp only [S]
      have hsplit := Finset.sum_range_add_sum_Ico (fun k => c k * w ^ k) hmn
      exact (eq_sub_of_add_eq' hsplit).symm
    rw [hsub]
    refine val_sum_le_of_forall v'' _ _ fun k hk => ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    have hmk : m ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow : v'' w ^ k ≤ v'' w ^ m := pow_le_pow_of_le_one zero_le hw.le hmk
    calc v'' (c k) * v'' w ^ k ≤ 1 * v'' w ^ m := mul_le_mul' (hcbdd k) hpow
      _ = v'' w ^ m := one_mul _
  have hcauchy : ∀ ε : ℝ≥0, 0 < ε →
      ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → v'' (S m - S n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := nnreal_pow_lt_of_lt_one hw hε
    refine ⟨N, fun m n hm hn => ?_⟩
    rcases le_total m n with hmn | hnm
    · rw [← neg_sub, Valuation.map_neg]
      exact (hdiff_le m n hmn).trans_lt ((pow_le_pow_of_le_one zero_le hw.le hm).trans_lt hN)
    · exact (hdiff_le n m hnm).trans_lt ((pow_le_pow_of_le_one zero_le hw.le hn).trans_lt hN)
  obtain ⟨g_val, hconv⟩ := hcomp S hcauchy
  have hS_le : ∀ K : ℕ, v'' (S K) ≤ v'' w := by
    intro K
    refine val_sum_le_of_forall v'' _ _ fun n _ => ?_
    rcases n with _ | n
    · simp [hc0]
    · rw [Valuation.map_mul, Valuation.map_pow, pow_succ]
      have hpow : v'' w ^ n ≤ 1 := pow_le_one' hw.le n
      calc v'' (c (n + 1)) * (v'' w ^ n * v'' w)
          ≤ 1 * (1 * v'' w) := mul_le_mul' (hcbdd _) (mul_le_mul' hpow le_rfl)
        _ = v'' w := by simp
  have hg_le : v'' g_val ≤ v'' w := by
    by_contra hgt
    push Not at hgt
    have hg_pos : 0 < v'' g_val := lt_of_le_of_lt zero_le hgt
    obtain ⟨N, hN⟩ := hconv (v'' g_val) hg_pos
    have h1 := hN N le_rfl
    have h2 := hS_le N
    have hrew : g_val = S N - (S N - g_val) := by ring
    have hlt : v'' g_val < v'' g_val := by
      conv_lhs => rw [hrew]
      exact (v''.map_sub _ _).trans_lt (max_lt (h2.trans_lt hgt) h1)
    exact lt_irrefl _ hlt
  have hg_lt1 : v'' g_val < 1 := hg_le.trans_lt hw
  obtain ⟨u, hu_lt, hu_wp⟩ := as_mem_range_of_val_lt_one (p := p) v'' hg_lt1
  exact ⟨g_val, hconv, hg_le, hg_lt1, u, hu_lt, hu_wp⟩

end Theorem410Ingredients

/-! ### Part 3: Theorem 4.10 (`thm:cert`) — Bounded Certificate Theorem (v5 Window `p * N`) -/

section Theorem410BoundedCertificate

/-- Complete algebraic and analytic setup of **Theorem 4.10 (`thm:cert`)** on an open residue disc
`D` at a type-II point `η` over a rank-1 valued field `(L', v)` of characteristic `p`:
* A curve function field `F = L'(C)` with Cartier operator structure `D` (`CartierData p F`)
  and discrete valuation family `C` (`CurveDivisorData p D`).
* A type-II valuation `v_eta` on `F` extending `v`, with `v_eta(D.x) ≤ 1` and separating
  reduction `ξ` (`pLinearIndepRes`).
* Effective divisors `D₀, Dₓ` (disjoint from `D`) with `D.x ∈ L(Dₓ)` and `H = D₀ + div(dx) + 2 Dₓ`
  of degree `N = deg H`.
* Taylor expansion `taylor : F → ℕ → L'` (regular on `D` for functions in `L(pH)`), matching
  `wpCoeffNat` on `L(H)`, bounded by `v_eta`, satisfying **Lemma 3.7(1)** with window `N` on `L(H)`
  and **v5 window width `p * N`** on `L(pH)`, and witnessing Lemma 4.8 on locked `h ∈ L(pH)`.
* Basis `b` of `V° = {h ∈ L(H) : taylor h 0 = 0}` and a minor-maximizer `e : Fin R → Fin N`
  representing `Λ ⊆ {1, …, N}` with `det B_e ≠ 0`. -/
structure DiscCertificateContext (p : ℕ) [Fact p.Prime]
    (L' : Type u) [Field L'] [CharP L' p]
    (v : Valuation L' (WithZero (Multiplicative ℝ))) : Type (u + 1) where
  F : Type u
  [instFieldF : Field F]
  [instAlgLF : Algebra L' F]
  [instCharPF : CharP F p]
  D : CartierData p F
  C : CurveDivisorData.{u, u} p D
  v_eta : Valuation F (WithZero (Multiplicative ℝ))
  v_eta_extends : ∀ a : L', v_eta (algebraMap L' F a) = v a
  hx_val : v_eta D.x ≤ 1
  hx_sep : pLinearIndepRes v_eta p hx_val
  D₀ : C.Point → ℤ
  Dₓ : C.Point → ℤ
  hD₀_nonneg : ∀ P, 0 ≤ D₀ P
  hDₓ_nonneg : ∀ P, 0 ≤ Dₓ P
  hx_mem_Dx : D.x ∈ C.riemannRoch Dₓ
  /-- `N = deg H`. -/
  N : ℕ
  /-- Constant functions lie in `L(D₀)` (since `D₀ ≥ 0`). -/
  const_mem_D0 : ∀ a : L', algebraMap L' F a ∈ C.riemannRoch D₀
  /-- Taylor expansion map `h ↦ ([Z^n] h)_{n ≥ 0}` on `F` (linear over `L'`). -/
  taylor : F →ₗ[L'] (ℕ → L')
  taylor_const : ∀ a : L', taylor (algebraMap L' F a) = fun n => if n = 0 then a else 0
  /-- Compatibility of `taylor` with `℘(h) = h^p - h` for `h ∈ L(H)`. -/
  taylor_wp : ∀ h : F, h ∈ C.riemannRoch (C.cartierDivisor D₀ Dₓ) →
    ∀ n : ℕ, taylor (Section4.wp p h) n = wpCoeffNat p (taylor h) n
  /-- Gauss norm bound: every Taylor coefficient of `h ∈ L(pH)` has `v([Z^n] h) ≤ v_eta h`. -/
  taylor_le_eta : ∀ h : F, h ∈ C.riemannRoch (fun P => (p : ℤ) * C.cartierDivisor D₀ Dₓ P) →
    ∀ n : ℕ, v (taylor h n) ≤ v_eta h
  /-- **Window Lemma 3.7(1) on `L(H)`** (pole degree `≤ N`). -/
  window_H : ∀ h : F, h ∈ C.riemannRoch (C.cartierDivisor D₀ Dₓ) →
    v_eta h ≤ discWindowVal v N (taylor h)
  /-- **v5 Window Lemma 3.7(1) on `L(pH)`** (pole degree `≤ p * N`). -/
  window_pH : ∀ h : F, h ∈ C.riemannRoch (fun P => (p : ℤ) * C.cartierDivisor D₀ Dₓ P) →
    v_eta h ≤ discWindowVal v (p * N) (taylor h)
  /-- **Lemma 4.8 locked-reduction bridge**: a locked function `h ∈ L(pH)` has nonzero reduction
  differential at `ζ_D`, giving a prime-to-`p` dominant Taylor coefficient `m₀ ≥ 1`. -/
  locked_deriv_witness : ∀ h : F,
    h ∈ C.riemannRoch (fun P => (p : ℤ) * C.cartierDivisor D₀ Dₓ P) →
    IsLocked D v_eta h →
    ∃ m₀ : ℕ, 0 < m₀ ∧ ¬ p ∣ m₀ ∧ v (taylor h m₀) = v_eta h
  /-- Dimension `R = dim_{L'} V°` of `V° = {h ∈ L(H) : [Z^0] h = 0}`. -/
  R : ℕ
  /-- Subspace `V° = {h ∈ L(H) : [Z^0] h = 0}` as an `L'`-submodule of `F`. -/
  V0 : Submodule L' F
  mem_V0_iff : ∀ h : F, h ∈ V0 ↔ h ∈ C.riemannRoch (C.cartierDivisor D₀ Dₓ) ∧ taylor h 0 = 0
  basisV0 : Module.Basis (Fin R) L' V0
  /-- Minimizing pivot tuple `e : Fin R → Fin N` (`Λ = {e(r) + 1} ⊆ {1, …, N}`). -/
  pivot : Fin R → Fin N
  pivot_det_ne_zero :
    (evalSubMatrix basisV0 (fun k : Fin N =>
      { toFun := fun h : V0 => taylor h.1 (k.val + 1)
        map_add' := fun x y => by simp
        map_smul' := fun a x => by simp }) pivot).det ≠ 0
  pivot_maximizes : ∀ σ : Fin R → Fin N, Function.Injective σ →
    v (evalSubMatrix basisV0 (fun k : Fin N =>
      { toFun := fun h : V0 => taylor h.1 (k.val + 1)
        map_add' := fun x y => by simp
        map_smul' := fun a x => by simp }) σ).det ≤
    v (evalSubMatrix basisV0 (fun k : Fin N =>
      { toFun := fun h : V0 => taylor h.1 (k.val + 1)
        map_add' := fun x y => by simp
        map_smul' := fun a x => by simp }) pivot).det

attribute [instance] DiscCertificateContext.instFieldF DiscCertificateContext.instAlgLF
  DiscCertificateContext.instCharPF

namespace DiscCertificateContext

variable {p : ℕ} [hp : Fact p.Prime] {L' : Type u} [Field L'] [CharP L' p]
variable {v : Valuation L' (WithZero (Multiplicative ℝ))}
variable (ctx : DiscCertificateContext p L' v)

/-- The canonical divisor `H = D₀ + div(dx) + 2 Dₓ`. -/
def H : ctx.C.Point → ℤ :=
  ctx.C.cartierDivisor ctx.D₀ ctx.Dₓ

/-- The `N` linear Taylor evaluation forms `c_k(h) = [Z^{k+1}] h` (`0 ≤ k < N`) on `V°`. -/
def evalForm : Fin ctx.N → (ctx.V0 →ₗ[L'] L') := fun k =>
  { toFun := fun h : ctx.V0 => ctx.taylor h.1 (k.val + 1)
    map_add' := fun x y => by simp
    map_smul' := fun a x => by simp }

/-- Normalized function `f̃ = f - f(w₀)`. -/
def fTilde (f : ctx.F) : ctx.F :=
  f - algebraMap L' ctx.F (ctx.taylor f 0)

/-- The Cramer-projection certificate function `h° = P_Λ((Y_n(f̃))_{n ∈ Λ}) ∈ V°`. -/
def hCirc (f : ctx.F) : ctx.V0 :=
  cramerProj ctx.basisV0 ctx.evalForm ctx.pivot
    (fun r : Fin ctx.R => formalASNat p (ctx.taylor (ctx.fTilde f)) ((ctx.pivot r).val + 1))

/-- The certificate remainder `g = f̃ - ℘(h°) ∈ L(pH)`. -/
def gRem (f : ctx.F) : ctx.F :=
  ctx.fTilde f - Section4.wp p (ctx.hCirc f).1

/-- **Definition 4.9 (Windowed Disc Certificate Predicate, v5 window `p * N`):**
`v_D^{(pN)}(g) ≥ 0` (multiplicatively `≤ 1`) and `f(w₀) ∈ ℘(L')`. -/
def IsDiscCertificate (f : ctx.F) : Prop :=
  discWindowVal v (p * ctx.N) (ctx.taylor (ctx.gRem f)) ≤ 1 ∧
    ∃ c₀ : L', Section4.wp p c₀ = ctx.taylor f 0

theorem mem_pH_of_mem_H {h : ctx.F} (hh : h ∈ ctx.C.riemannRoch ctx.H) :
    h ∈ ctx.C.riemannRoch (fun P => (p : ℤ) * ctx.H P) := by
  refine ctx.C.riemannRoch_mono (fun P => ?_) hh
  have hH0 := ctx.C.cartierDivisor_nonneg ctx.hD₀_nonneg ctx.hDₓ_nonneg ctx.hx_mem_Dx P
  have hp1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.out.pos
  change ctx.C.cartierDivisor ctx.D₀ ctx.Dₓ P ≤ (p : ℤ) * ctx.C.cartierDivisor ctx.D₀ ctx.Dₓ P
  nlinarith

theorem fTilde_mem_D0 {f : ctx.F} (hf : f ∈ ctx.C.riemannRoch ctx.D₀) :
    ctx.fTilde f ∈ ctx.C.riemannRoch ctx.D₀ :=
  ctx.C.sub_mem_riemannRoch hf (ctx.const_mem_D0 _)

theorem fTilde_mem_H {f : ctx.F} (hf : f ∈ ctx.C.riemannRoch ctx.D₀) :
    ctx.fTilde f ∈ ctx.C.riemannRoch ctx.H :=
  ctx.C.riemannRoch_D0_subset_H ctx.hDₓ_nonneg ctx.hx_mem_Dx (ctx.fTilde_mem_D0 hf)

theorem taylor_fTilde (f : ctx.F) (n : ℕ) :
    ctx.taylor (ctx.fTilde f) n = if n = 0 then 0 else ctx.taylor f n := by
  unfold fTilde
  rw [map_sub, Pi.sub_apply, ctx.taylor_const]
  split_ifs with h0
  · subst h0; simp
  · simp [h0]

theorem gRem_mem_pH {f : ctx.F} (hf : f ∈ ctx.C.riemannRoch ctx.D₀) :
    ctx.gRem f ∈ ctx.C.riemannRoch (fun P => (p : ℤ) * ctx.H P) := by
  have hfH : ctx.fTilde f ∈ ctx.C.riemannRoch (fun P => (p : ℤ) * ctx.H P) :=
    ctx.mem_pH_of_mem_H (ctx.fTilde_mem_H hf)
  have hhH : (ctx.hCirc f).1 ∈ ctx.C.riemannRoch ctx.H :=
    (ctx.mem_V0_iff (ctx.hCirc f).1).mp (ctx.hCirc f).2 |>.1
  have hhp : (ctx.hCirc f).1 ^ p ∈ ctx.C.riemannRoch (fun P => (p : ℤ) * ctx.H P) :=
    ctx.C.pow_mem_riemannRoch hhH p
  have hh_pH : (ctx.hCirc f).1 ∈ ctx.C.riemannRoch (fun P => (p : ℤ) * ctx.H P) :=
    ctx.mem_pH_of_mem_H hhH
  unfold gRem
  rw [Section4.wp]
  exact ctx.C.sub_mem_riemannRoch hfH (ctx.C.sub_mem_riemannRoch hhp hh_pH)

theorem taylor_gRem_zero (f : ctx.F) : ctx.taylor (ctx.gRem f) 0 = 0 := by
  have hhH := (ctx.mem_V0_iff (ctx.hCirc f).1).mp (ctx.hCirc f).2
  unfold gRem
  rw [map_sub, Pi.sub_apply, ctx.taylor_fTilde]
  simp only [↓reduceIte, ctx.taylor_wp _ hhH.1 0]
  simp [wpCoeffNat, frobCoeffNat, hhH.2, zero_pow hp.out.ne_zero]

/-- On `V°`, `v_eta h ≤ sup_{r < R} v([Z^{e(r)+1}] h)` (Cramer projection norm-1 estimate,
`paper.tex` line 507). -/
theorem v_eta_le_sup_pivot (h : ctx.V0) :
    ctx.v_eta h.1 ≤ supZero (Finset.univ : Finset (Fin ctx.R))
      (fun r => v (ctx.taylor h.1 ((ctx.pivot r).val + 1))) := by
  have hh := (ctx.mem_V0_iff h.1).mp h.2
  have hwin : ctx.v_eta h.1 ≤ discWindowVal v ctx.N (ctx.taylor h.1) := ctx.window_H h.1 hh.1
  have hN_le : discWindowVal v ctx.N (ctx.taylor h.1) ≤
      supZero (Finset.univ : Finset (Fin ctx.N)) (fun k => v (ctx.evalForm k h)) := by
    refine supZero_le fun n hn => ?_
    rcases n with _ | k
    · rw [hh.2, Valuation.map_zero]
      exact zero_le
    · have hk : k < ctx.N := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hn)
      exact le_supZero (f := fun k : Fin ctx.N => v (ctx.evalForm k h)) (Finset.mem_univ ⟨k, hk⟩)
  have hcram := cramer_unweighted_isometry ctx.basisV0 ctx.evalForm v ctx.pivot
    ctx.pivot_det_ne_zero ctx.pivot_maximizes h
  rw [supZero_image] at hcram
  exact hwin.trans (hN_le.trans hcram.le)

/-- **Theorem 4.10 (`thm:cert`, forward direction `⇒`):**
If `f ∈ L(D₀)` splits analytically on `D`, then `f(w₀) ∈ ℘(L')` AND `v_eta(g) ≤ 1`,
`∀ k, v([Z^k] g) ≤ 1`, and in particular the v5 windowed certificate `v_D^{(pN)}(g) ≤ 1` holds! -/
theorem bounded_certificate_forward {f : ctx.F} (hf : f ∈ ctx.C.riemannRoch ctx.D₀)
    (hsplit : SplitsAnalyticallyOnDisc p v (ctx.taylor f)) :
    ctx.v_eta (ctx.gRem f) ≤ 1 ∧
      (∀ k : ℕ, v (ctx.taylor (ctx.gRem f) k) ≤ 1) ∧
      ctx.IsDiscCertificate f := by
  obtain ⟨y, hy_an, hy_wp⟩ := hsplit
  -- Step 1: Extract `f(w₀) = ℘(y₀) ∈ ℘(L')` and shift `ỹ = y - y₀` so `ỹ(0) = 0`.
  have hc0 : Section4.wp p (y 0) = ctx.taylor f 0 := by
    have h0 := hy_wp 0
    have hdvd0 : p ∣ 0 := dvd_zero p
    simpa [wpCoeffNat, frobCoeffNat, hdvd0, Section4.wp] using h0
  let yT : ℕ → L' := fun k => if k = 0 then 0 else y k
  have hyT_an : IsAnalyticOnOpenDisc v yT := by
    intro r hr
    obtain ⟨B, hB⟩ := hy_an r hr
    refine ⟨B, fun k => ?_⟩
    by_cases hk : k = 0
    · simp [yT, hk]
    · simp only [yT, hk, ↓reduceIte]
      exact hB k
  have hyT_wp : ∀ k : ℕ, wpCoeffNat p yT k = ctx.taylor (ctx.fTilde f) k := by
    intro k
    rw [ctx.taylor_fTilde]
    by_cases hk0 : k = 0
    · subst hk0
      simp [wpCoeffNat, frobCoeffNat, yT, zero_pow hp.out.ne_zero]
    · simp only [hk0, ↓reduceIte]
      have hkp : k / p = 0 → ¬ p ∣ k := by
        intro hdiv hdvd
        have hmul := Nat.mul_div_cancel' hdvd
        rw [hdiv, mul_zero] at hmul
        exact hk0 hmul.symm
      by_cases hdvd : p ∣ k
      · have hdiv_ne : k / p ≠ 0 := fun h0 => hkp h0 hdvd
        have hk := hy_wp k
        simp only [wpCoeffNat, frobCoeffNat, hdvd, ↓reduceIte, yT, hdiv_ne, hk0] at hk ⊢
        exact hk
      · have hk := hy_wp k
        simp only [wpCoeffNat, frobCoeffNat, hdvd, ↓reduceIte, yT, hk0] at hk ⊢
        exact hk
  -- Step 2: By Lemma 4.1 (`formal_as_exact_nat`), `[Z^k] ỹ = Y_k(f̃)` for all `k ≥ 1`.
  have hyT_formal : ∀ k : ℕ, k ≠ 0 → yT k = formalASNat p (ctx.taylor (ctx.fTilde f)) k :=
    formal_as_exact_nat (fun k hk => hyT_wp k)
  -- Step 3: Run Lemma 4.3 + Lemma 4.4 on `f̃ ∈ L(D₀) ⊆ L(H)`.
  have hfT_D0 : ctx.fTilde f ∈ ctx.C.riemannRoch ctx.D₀ := ctx.fTilde_mem_D0 hf
  -- No Cartier iterate `f̃_n` is locked at `η` (by Lemma 4.8).
  have hnot_locked : ∀ n : ℕ, ¬ IsLocked ctx.D ctx.v_eta (cartierIterF ctx.D (ctx.fTilde f) n) := by
    intro n hlock
    have hUn_H : cartierCumU ctx.D (ctx.fTilde f) n ∈ ctx.C.riemannRoch ctx.H :=
      ctx.C.cartierCumU_mem_H ctx.hD₀_nonneg ctx.hDₓ_nonneg ctx.hx_mem_Dx hfT_D0 n
    have hfn_pH : cartierIterF ctx.D (ctx.fTilde f) n ∈
        ctx.C.riemannRoch (fun P => (p : ℤ) * ctx.H P) :=
      ctx.C.cartierIterF_mem_pH ctx.hD₀_nonneg ctx.hDₓ_nonneg ctx.hx_mem_Dx hfT_D0 n
    obtain ⟨m₀, hm₀_pos, hndvd, hattain⟩ := ctx.locked_deriv_witness _ hfn_pH hlock
    let wn : ℕ → L' := fun k => yT k - ctx.taylor (cartierCumU ctx.D (ctx.fTilde f) n) k
    have hwn_an : IsAnalyticOnOpenDisc v wn :=
      isAnalyticOnOpenDisc_sub v hyT_an
        (isAnalyticOnOpenDisc_of_bdd v (ctx.taylor_le_eta _ (ctx.mem_pH_of_mem_H hUn_H)))
    have hwn_wp : ∀ k : ℕ, wpCoeffNat p wn k =
        ctx.taylor (cartierIterF ctx.D (ctx.fTilde f) n) k := by
      intro k
      rw [cartierIterF_eq_sub_wp, map_sub, Pi.sub_apply, ctx.taylor_wp _ hUn_H k, ← hyT_wp k]
      simp only [wpCoeffNat, frobCoeffNat, wn]
      split_ifs
      · rw [sub_pow_char]; ring
      · ring
    exact locknosplit_of_analytic_openDisc v hlock.1 (ctx.taylor_le_eta _ hfn_pH)
      hm₀_pos hndvd hattain (fun k _ => hwn_wp k) hwn_an
  -- Step 4: Bound `v(ỹ_k - [Z^k] h°)^p ≤ max 1 (v_eta f̃_n)` for EVERY `n` and `k`.
  have hdiff_pow_le : ∀ (n k : ℕ),
      v (yT k - ctx.taylor (ctx.hCirc f).1 k) ^ p ≤
        max 1 (ctx.v_eta (cartierIterF ctx.D (ctx.fTilde f) n)) := by
    intro n
    have hUn_H : cartierCumU ctx.D (ctx.fTilde f) n ∈ ctx.C.riemannRoch ctx.H :=
      ctx.C.cartierCumU_mem_H ctx.hD₀_nonneg ctx.hDₓ_nonneg ctx.hx_mem_Dx hfT_D0 n
    have hfn_pH : cartierIterF ctx.D (ctx.fTilde f) n ∈
        ctx.C.riemannRoch (fun P => (p : ℤ) * ctx.H P) :=
      ctx.C.cartierIterF_mem_pH ctx.hD₀_nonneg ctx.hDₓ_nonneg ctx.hx_mem_Dx hfT_D0 n
    set μn : WithZero (Multiplicative ℝ) := max 1 (ctx.v_eta (cartierIterF ctx.D (ctx.fTilde f) n))
    let wn : ℕ → L' := fun k => yT k - ctx.taylor (cartierCumU ctx.D (ctx.fTilde f) n) k
    have hwn_an : IsAnalyticOnOpenDisc v wn :=
      isAnalyticOnOpenDisc_sub v hyT_an
        (isAnalyticOnOpenDisc_of_bdd v (ctx.taylor_le_eta _ (ctx.mem_pH_of_mem_H hUn_H)))
    have hwn_wp : ∀ k : ℕ, wpCoeffNat p wn k =
        ctx.taylor (cartierIterF ctx.D (ctx.fTilde f) n) k := by
      intro k
      rw [cartierIterF_eq_sub_wp, map_sub, Pi.sub_apply, ctx.taylor_wp _ hUn_H k, ← hyT_wp k]
      simp only [wpCoeffNat, frobCoeffNat, wn]
      split_ifs
      · rw [sub_pow_char]; ring
      · ring
    have hwn_bound : ∀ k : ℕ, v (wn k) ^ p ≤ μn :=
      gauss_norm_of_wp_eq_analytic v (le_max_left _ _)
        (fun k => (ctx.taylor_le_eta _ hfn_pH k).trans (le_max_right _ _)) hwn_an hwn_wp
    -- Shift `U_n° = U_n - U_n(w₀) ∈ V°`.
    let Un_val0 : L' := ctx.taylor (cartierCumU ctx.D (ctx.fTilde f) n) 0
    let UnCirc_F : ctx.F := cartierCumU ctx.D (ctx.fTilde f) n - algebraMap L' ctx.F Un_val0
    have hUnCirc_mem : UnCirc_F ∈ ctx.V0 := by
      rw [ctx.mem_V0_iff]
      refine ⟨ctx.C.sub_mem_riemannRoch hUn_H
        (ctx.C.riemannRoch_D0_subset_H ctx.hDₓ_nonneg ctx.hx_mem_Dx (ctx.const_mem_D0 _)), ?_⟩
      simp [UnCirc_F, Un_val0, ctx.taylor_const]
    let UnCirc : ctx.V0 := ⟨UnCirc_F, hUnCirc_mem⟩
    have hUnCirc_taylor : ∀ k : ℕ,
        yT k - ctx.taylor UnCirc.1 k = if k = 0 then 0 else wn k := by
      intro k
      simp only [UnCirc, UnCirc_F, map_sub, Pi.sub_apply, ctx.taylor_const]
      by_cases hk0 : k = 0
      · subst hk0; simp [yT, Un_val0]
      · simp [hk0, wn]
    have hUnCirc_bound : ∀ k : ℕ, v (yT k - ctx.taylor UnCirc.1 k) ^ p ≤ μn := by
      intro k
      rw [hUnCirc_taylor k]
      split_ifs
      · simp [zero_pow hp.out.ne_zero]
      · exact hwn_bound k
    -- Since `P_Λ` fixes `U_n° ∈ V°`, `h° - U_n° = P_Λ((ỹ - U_n°)_Λ)`.
    let δ : ctx.V0 := ctx.hCirc f - UnCirc
    have hδ_eval : ∀ r : Fin ctx.R,
        ctx.taylor δ.1 ((ctx.pivot r).val + 1) =
          yT ((ctx.pivot r).val + 1) - ctx.taylor UnCirc.1 ((ctx.pivot r).val + 1) := by
      intro r
      have h1 : ctx.evalForm (ctx.pivot r) (ctx.hCirc f) =
          formalASNat p (ctx.taylor (ctx.fTilde f)) ((ctx.pivot r).val + 1) :=
        cramerProj_eval ctx.basisV0 ctx.evalForm ctx.pivot ctx.pivot_det_ne_zero _ r
      have h2 := hyT_formal ((ctx.pivot r).val + 1) (Nat.succ_ne_zero _)
      change ctx.taylor ((ctx.hCirc f).1 - UnCirc.1) ((ctx.pivot r).val + 1) = _
      rw [map_sub, Pi.sub_apply]
      change ctx.evalForm (ctx.pivot r) (ctx.hCirc f) - _ = _
      rw [h1, ← h2]
    have hδ_pow : ctx.v_eta δ.1 ^ p ≤ μn := by
      have hle := ctx.v_eta_le_sup_pivot δ
      have hsup_pow : (supZero (Finset.univ : Finset (Fin ctx.R))
          (fun r => v (ctx.taylor δ.1 ((ctx.pivot r).val + 1)))) ^ p ≤ μn := by
        have hpow_le : ∀ r : Fin ctx.R,
            v (ctx.taylor δ.1 ((ctx.pivot r).val + 1)) ^ p ≤ μn := by
          intro r
          rw [hδ_eval r]
          exact hUnCirc_bound ((ctx.pivot r).val + 1)
        by_cases hR0 : ctx.R = 0
        · have hsup0 : supZero (Finset.univ : Finset (Fin ctx.R))
              (fun r => v (ctx.taylor δ.1 ((ctx.pivot r).val + 1))) = 0 := by
            refine le_antisymm (supZero_le fun r _ => absurd r.isLt (by omega)) zero_le
          rw [hsup0, zero_pow hp.out.ne_zero]
          exact zero_le
        · have hne : (Finset.univ : Finset (Fin ctx.R)).Nonempty :=
            ⟨⟨0, Nat.pos_of_ne_zero hR0⟩, Finset.mem_univ _⟩
          obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin ctx.R))
            (fun r => v (ctx.taylor δ.1 ((ctx.pivot r).val + 1))) hne
          have hsup_eq : supZero (Finset.univ : Finset (Fin ctx.R))
              (fun r => v (ctx.taylor δ.1 ((ctx.pivot r).val + 1))) ≤
              v (ctx.taylor δ.1 ((ctx.pivot r₀).val + 1)) :=
            supZero_le fun r hr => hr₀ r hr
          exact (pow_le_pow_left' hsup_eq p).trans (hpow_le r₀)
      exact (pow_le_pow_left' hle p).trans hsup_pow
    -- Combine `(ỹ - U_n°) - (h° - U_n°)` by ultrametric triangle inequality.
    intro k
    have hδ_t : ctx.taylor δ.1 k = ctx.taylor (ctx.hCirc f).1 k - ctx.taylor UnCirc.1 k := by
      change ctx.taylor ((ctx.hCirc f).1 - UnCirc.1) k = _
      rw [map_sub, Pi.sub_apply]
    have hrew : yT k - ctx.taylor (ctx.hCirc f).1 k =
        (yT k - ctx.taylor UnCirc.1 k) - ctx.taylor δ.1 k := by
      rw [hδ_t]
      ring
    have hδ_H : δ.1 ∈ ctx.C.riemannRoch ctx.H := (ctx.mem_V0_iff δ.1).mp δ.2 |>.1
    have hδk : v (ctx.taylor δ.1 k) ^ p ≤ μn :=
      (pow_le_pow_left' (ctx.taylor_le_eta δ.1 (ctx.mem_pH_of_mem_H hδ_H) k) p).trans hδ_pow
    rw [hrew]
    have hsub := v.map_sub (yT k - ctx.taylor UnCirc.1 k) (ctx.taylor δ.1 k)
    rcases le_total (v (yT k - ctx.taylor UnCirc.1 k)) (v (ctx.taylor δ.1 k)) with hle | hle
    · rw [max_eq_right hle] at hsub
      exact (pow_le_pow_left' hsub p).trans hδk
    · rw [max_eq_left hle] at hsub
      exact (pow_le_pow_left' hsub p).trans (hUnCirc_bound k)
  -- Step 5: Let `n → ∞` using geometric contraction (Lemma 4.7) to deduce `v(ỹ_k - [Z^k] h°) ≤ 1`.
  have hdiff_le_one : ∀ k : ℕ, v (yT k - ctx.taylor (ctx.hCirc f).1 k) ≤ 1 := by
    intro k
    by_contra hgt
    push Not at hgt
    -- `v(ỹ_k - [Z^k] h°) > 1` contradicts `(v(...))^(p^(n+1)) ≤ max 1 (v_eta f̃)` for all `n`.
    have hall : ∀ n : ℕ,
        v (yT k - ctx.taylor (ctx.hCirc f).1 k) ^ (p ^ (n + 1)) ≤
          max 1 (ctx.v_eta (ctx.fTilde f)) := by
      intro n
      have h1 := hdiff_pow_le n k
      have h2 := cartierIterF_contraction_iterate ctx.D ctx.v_eta ctx.hx_val ctx.hx_sep
        (ctx.fTilde f) n (fun m _ => hnot_locked m)
      calc v (yT k - ctx.taylor (ctx.hCirc f).1 k) ^ (p ^ (n + 1))
          = (v (yT k - ctx.taylor (ctx.hCirc f).1 k) ^ p) ^ (p ^ n) := by
            rw [pow_succ', pow_mul]
        _ ≤ (max 1 (ctx.v_eta (cartierIterF ctx.D (ctx.fTilde f) n))) ^ (p ^ n) :=
            pow_le_pow_left' h1 _
        _ ≤ max 1 (ctx.v_eta (ctx.fTilde f)) := h2
    set α : WithZero (Multiplicative ℝ) := v (yT k - ctx.taylor (ctx.hCirc f).1 k)
    have hα_ne : α ≠ 0 := (lt_trans zero_lt_one hgt).ne'
    set a : ℝ := Multiplicative.toAdd (WithZero.unzero hα_ne)
    have hα_coe : α = ((Multiplicative.ofAdd a : Multiplicative ℝ) :
        WithZero (Multiplicative ℝ)) := by simp [a]
    have ha_pos : 0 < a := by
      have h1 : ((Multiplicative.ofAdd (0 : ℝ) : Multiplicative ℝ) :
          WithZero (Multiplicative ℝ)) <
          ((Multiplicative.ofAdd a : Multiplicative ℝ) : WithZero (Multiplicative ℝ)) := by
        simpa [← hα_coe] using hgt
      exact WithZero.coe_lt_coe.mp h1
    set M0 : ℝ := negAddVal ctx.v_eta (ctx.fTilde f)
    have hM0_coe : max 1 (ctx.v_eta (ctx.fTilde f)) =
        ((Multiplicative.ofAdd M0 : Multiplicative ℝ) : WithZero (Multiplicative ℝ)) :=
      max_one_val_eq_coe_negAddVal ctx.v_eta (ctx.fTilde f)
    obtain ⟨n, hn⟩ := exists_nat_gt (M0 / a)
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
    have hle_n := hall n
    change α ^ (p ^ (n + 1)) ≤ max 1 (ctx.v_eta (ctx.fTilde f)) at hle_n
    rw [hα_coe, hM0_coe, ← WithZero.coe_pow, WithZero.coe_le_coe, ← ofAdd_nsmul,
      Multiplicative.ofAdd_le, nsmul_eq_mul] at hle_n
    have hn_le_pn : (n : ℝ) ≤ ((p ^ (n + 1) : ℕ) : ℝ) := by
      have h1 : n ≤ p ^ n := hnat_all n
      have h2 : p ^ n ≤ p ^ (n + 1) := Nat.pow_le_pow_right hp.out.pos (Nat.le_succ n)
      exact_mod_cast h1.trans h2
    have hM0_lt : M0 < ((p ^ (n + 1) : ℕ) : ℝ) * a := by
      have h1 : M0 < (n : ℝ) * a := (div_lt_iff₀ ha_pos).mp hn
      exact h1.trans_le (mul_le_mul_of_nonneg_right hn_le_pn ha_pos.le)
    exact not_lt_of_ge hle_n hM0_lt
  -- Step 6: Conclude `v([Z^k] g) ≤ 1` for all `k`, hence `v_D^{(pN)}(g) ≤ 1` and `v_eta(g) ≤ 1`.
  have hg_coeff : ∀ k : ℕ, v (ctx.taylor (ctx.gRem f) k) ≤ 1 := by
    intro k
    have hhH := (ctx.mem_V0_iff (ctx.hCirc f).1).mp (ctx.hCirc f).2 |>.1
    have hgk : ctx.taylor (ctx.gRem f) k =
        wpCoeffNat p (fun m => yT m - ctx.taylor (ctx.hCirc f).1 m) k := by
      unfold gRem
      rw [map_sub, Pi.sub_apply, ctx.taylor_wp _ hhH k, ← hyT_wp k]
      simp only [wpCoeffNat, frobCoeffNat]
      split_ifs
      · rw [sub_pow_char]; ring
      · ring
    rw [hgk]
    simp only [wpCoeffNat, frobCoeffNat]
    refine (v.map_sub _ _).trans (max_le ?_ (hdiff_le_one k))
    split_ifs
    · rw [Valuation.map_pow]
      exact pow_le_one' (hdiff_le_one _) p
    · simp
  have hwin_pN : discWindowVal v (p * ctx.N) (ctx.taylor (ctx.gRem f)) ≤ 1 :=
    (discWindowVal_le_iff v (p * ctx.N) _ 1).mpr fun k _ => hg_coeff k
  have hv_eta_g : ctx.v_eta (ctx.gRem f) ≤ 1 :=
    (ctx.window_pH _ (ctx.gRem_mem_pH hf)).trans hwin_pN
  exact ⟨hv_eta_g, hg_coeff, hwin_pN, y 0, hc0⟩

/-- **Theorem 4.10 (`thm:cert`, reverse direction `⇐`):**
If `f ∈ L(D₀)` satisfies the v5 windowed certificate (`v_D^{(pN)}(g) ≤ 1` and `f(w₀) ∈ ℘(L')`),
then `f` splits analytically on `D` (via `y = c₀ + h° + z` with `z = -∑_{k ≥ 0} g^{p^k}`!). -/
theorem bounded_certificate_backward {f : ctx.F} (hf : f ∈ ctx.C.riemannRoch ctx.D₀)
    (hcert : ctx.IsDiscCertificate f) :
    SplitsAnalyticallyOnDisc p v (ctx.taylor f) := by
  rcases hcert with ⟨hwin, c₀, hc₀⟩
  have hv_eta_g : ctx.v_eta (ctx.gRem f) ≤ 1 :=
    (ctx.window_pH _ (ctx.gRem_mem_pH hf)).trans hwin
  have hg_bdd : ∀ n : ℕ, v (ctx.taylor (ctx.gRem f) n) ≤ 1 :=
    fun n => (ctx.taylor_le_eta _ (ctx.gRem_mem_pH hf) n).trans hv_eta_g
  obtain ⟨z, hz0, hz_bdd, hz_wp⟩ :=
    exists_bounded_formal_wp_solution (p := p) v (ctx.taylor_gRem_zero f) hg_bdd
  have hhH := (ctx.mem_V0_iff (ctx.hCirc f).1).mp (ctx.hCirc f).2
  let y : ℕ → L' := fun n => (if n = 0 then c₀ else 0) + ctx.taylor (ctx.hCirc f).1 n + z n
  have hy_an : IsAnalyticOnOpenDisc v y := by
    refine isAnalyticOnOpenDisc_add v ?_ (isAnalyticOnOpenDisc_of_bdd v hz_bdd)
    refine isAnalyticOnOpenDisc_add v ?_
      (isAnalyticOnOpenDisc_of_bdd v (ctx.taylor_le_eta _ (ctx.mem_pH_of_mem_H hhH.1)))
    refine isAnalyticOnOpenDisc_of_bdd v (B := v c₀) fun n => ?_
    split_ifs
    · exact le_rfl
    · simp
  refine ⟨y, hy_an, fun n => ?_⟩
  have hgn : ctx.taylor (ctx.gRem f) n =
      ctx.taylor (ctx.fTilde f) n - wpCoeffNat p (ctx.taylor (ctx.hCirc f).1) n := by
    unfold gRem
    rw [map_sub, Pi.sub_apply, ctx.taylor_wp _ hhH.1 n]
  by_cases hn0 : n = 0
  · subst hn0
    have hdvd0 : p ∣ 0 := dvd_zero p
    simp only [wpCoeffNat, frobCoeffNat, hdvd0, ↓reduceIte, Nat.zero_div, y, hhH.2, hz0, add_zero]
    exact hc₀
  · have hfn : ctx.taylor f n = ctx.taylor (ctx.fTilde f) n := by
      simp only [ctx.taylor_fTilde, hn0, ↓reduceIte]
    rw [hfn]
    have hsub : ctx.taylor (ctx.fTilde f) n =
        wpCoeffNat p (ctx.taylor (ctx.hCirc f).1) n + wpCoeffNat p z n := by
      rw [hz_wp n, hgn]
      ring
    rw [hsub]
    have hdiv_ne : p ∣ n → n / p ≠ 0 := by
      intro hdvd h0
      have hmul := Nat.mul_div_cancel' hdvd
      rw [h0, mul_zero] at hmul
      exact hn0 hmul.symm
    by_cases hdvd : p ∣ n
    · have hm0 := hdiv_ne hdvd
      simp only [wpCoeffNat, frobCoeffNat, hdvd, ↓reduceIte, y, hm0, hn0, zero_add]
      rw [add_pow_char]
      ring
    · simp only [wpCoeffNat, frobCoeffNat, hdvd, ↓reduceIte, y, hn0, zero_add]
      ring

/-- **Theorem 4.10 (`thm:cert`, full equivalence with v5 window `p * deg H`):**
For every `f ∈ L(D₀)`:
`f` splits analytically on `D` iff `v_D^{(pN)}(g) ≤ 1` (equivalently `v_D(g) ≤ 1`) and
`f(w₀) ∈ ℘(L')`. -/
theorem bounded_certificate_iff {f : ctx.F} (hf : f ∈ ctx.C.riemannRoch ctx.D₀) :
    SplitsAnalyticallyOnDisc p v (ctx.taylor f) ↔ ctx.IsDiscCertificate f :=
  ⟨fun h => (ctx.bounded_certificate_forward hf h).2.2, ctx.bounded_certificate_backward hf⟩

/-- Connection between `DiscCertificateContext.IsDiscCertificate` and the general arbitrary-rank
predicate `IsDiscCertPred`. -/
theorem isDiscCertificate_iff_pred (f : ctx.F) :
    ctx.IsDiscCertificate f ↔ IsDiscCertPred v p ctx.N (ctx.taylor f 0) (ctx.taylor (ctx.gRem f)) :=
  Iff.rfl

/-- **Corollary 4.12 (`cor:circle`, circle certificate via Theorem 4.10 with the same divisor `H`):**
When `D` is a residue class on a circle `η_γ` (`γ ≠ λ/2`) so that `v_D = v_{η_γ} = v_γ` on
functions regular in `]q[`, if `f ∈ L(D₀)` splits analytically on `D`, then the Theorem 4.10
certificate `h° ∈ L(H)` (with the **same** divisor `H = D₀ + div(dx) + 2 Dₓ`) satisfies
`v_γ(f̃ - ℘(h°)) ≤ 1` (additively `≥ 0`) and `v_D^{(pN)}(f̃ - ℘(h°)) ≤ 1`. -/
theorem circle_certificate_from_disc {f : ctx.F} (hf : f ∈ ctx.C.riemannRoch ctx.D₀)
    (hsplit : SplitsAnalyticallyOnDisc p v (ctx.taylor f)) :
    (ctx.hCirc f).1 ∈ ctx.C.riemannRoch ctx.H ∧
    ctx.v_eta (ctx.fTilde f - Section4.wp p (ctx.hCirc f).1) ≤ 1 ∧
    discWindowVal v (p * ctx.N) (ctx.taylor (ctx.fTilde f - Section4.wp p (ctx.hCirc f).1)) ≤ 1 := by
  have hfwd := ctx.bounded_certificate_forward hf hsplit
  exact ⟨((ctx.mem_V0_iff (ctx.hCirc f).1).mp (ctx.hCirc f).2).1, hfwd.1, hfwd.2.2.1⟩

end DiscCertificateContext

private lemma alls_isUniversal {L : FirstOrder.Language} {α : Type*} :
    ∀ {k : ℕ} {θ : L.BoundedFormula α k}, θ.IsUniversal → θ.alls.IsUniversal
  | 0, _, hθ => hθ
  | _ + 1, θ, hθ => alls_isUniversal (θ := θ.all) (FirstOrder.Language.BoundedFormula.IsUniversal.all hθ)

/-- **Arbitrary-rank universal transfer of the v5 `p * N` certificate (`paper.tex` Theorem 4.10
remark, lines 501–502, directly via `Section3_LocalAlgebra.prop_3_9_universal_transfer`):**
Any universal `LvalPure`-sentence `∀ x₁ … x_k, θ(x)` (such as the `p * N`-windowed implication
"`v_D^{(pN)}(g) ≥ 0 ∧ g(w₀) = 0 → g(w) ∈ 𝔪`") that holds in every complete rank-1 model of
`ACVF_{p,p}` holds in EVERY valued field `(F, v)` of characteristic `p` and arbitrary valuation
rank (with Chevalley's ACVF embedding supplied unconditionally by
`Section3_LocalAlgebra.exists_lvalPureEmbedding_acvf`). -/
theorem bounded_certificate_universal_transfer {p : ℕ} [Fact p.Prime]
    (acvf : ACVFCompleteness.{u} p)
    {k : ℕ} (θ : LvalPure.BoundedFormula Empty k) (hθ_qf : θ.IsQF)
    (hrank1 : ∀ M : CompleteRankOneACVF.{u} p,
      letI : LvalPure.Structure M.Carrier := M.toACVFModel.toLvalPureStructure
      M.Carrier ⊨ (FirstOrder.Language.BoundedFormula.alls θ : LvalPure.Sentence))
    {F : Type u} [Field F] [CharP F p]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) :
    letI := lvalPureStructure v
    F ⊨ (FirstOrder.Language.BoundedFormula.alls θ : LvalPure.Sentence) :=
  prop_3_9_universal_transfer acvf _ (alls_isUniversal hθ_qf.isUniversal) hrank1 v

/-- **Arbitrary-rank certificate transfer with refined chart Laurent coefficients (`paper.tex`
Theorem 4.10 + Proposition 3.9, via `Section3_LocalAlgebra.prop_3_9_transfer_with_coeffs`):**
Transfers any quantifier-free certificate condition `θ(y, P, a_n(h_k)(P))` (for `|n| ≤ p * N` on a
refined nodal chart family `fam` with `m₀ = 0` or `m₀ = 1`) from complete rank-1 `ACVF_{p,p}`
models to EVERY perfect Henselian valued field `(F, v)` of characteristic `p` and arbitrary rank. -/
theorem bounded_certificate_transfer_with_coeffs {p : ℕ} [Fact p.Prime]
    (acvf : ACVFCompleteness.{u} p)
    {k₁ : Type} [Field k₁] [Fintype k₁] [CharP k₁ p]
    {V : AffineChart k₁} {τ : MvPolynomial (Fin V.ambientDim) k₁} {R N m₀ : ℕ}
    {fam : RefinedNodeChartFamily p V τ R (p * N) m₀} (spec : RefinedNodeChartSpec.{u} fam)
    {q_vars : ℕ}
    (r : fam.Idx) (k : Fin R) (n : ℤ) (hn : n.natAbs ≤ p * N)
    (θ : LvalPure.BoundedFormula Empty (q_vars + (fam.refinedChart r).ambientDim + 1))
    (hθ_qf : θ.IsQF)
    (Φ : LvalPure.Sentence)
    (hΦ_spec : ∀ (M : ACVFModel.{u} p) [Algebra k₁ M.Carrier]
      (h₀M : ∀ c : k₁, algebraMap k₁ M.Carrier c ∈ M.valRing),
      (letI := M.toLvalPureStructure; M.Carrier ⊨ Φ) →
      letI : Algebra k₁ M.valRing :=
        (RingHom.codRestrict (algebraMap k₁ M.Carrier) M.valRing.toSubring h₀M).toAlgebra
      ∀ (y : Fin q_vars → M.Carrier)
        (P : (fam.refinedChart r).Point M.valRing)
        (a : M.Carrier),
        (((fam.refinedChart r).evalReg (fam.tauRefined r) P : M.valRing) : M.Carrier) ≠ 0 →
        ((fam.refinedChart r).evalReg (fam.tauRefined r) P : M.valRing) ∈
          IsLocalRing.maximalIdeal M.valRing →
        ((((fam.refinedChart r).evalReg (fam.tauRefined r) P : M.valRing) : M.Carrier) ^
          (m₀ * p ^ fam.frobExp)) * a ^ (p ^ fam.frobExp) =
          (((fam.refinedChart r).evalReg (fam.A_tilde r k n hn) P : M.valRing) : M.Carrier) →
        letI := M.toLvalPureStructure
        θ.Realize default
          (Fin.snoc (Fin.append y (fun i => ((P.1 i : M.valRing) : M.Carrier))) a))
    (hRank1 : ∀ C : CompleteRankOneACVF.{u} p,
      letI : LvalPure.Structure C.Carrier := C.toACVFModel.toLvalPureStructure
      C.Carrier ⊨ Φ)
    {F : Type u} [Field F] [CharP F p] [PerfectField F] [Algebra k₁ F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [HenselianLocalRing (ValRing v)]
    (h₀ : ∀ c : k₁, algebraMap k₁ F c ∈ ValRing v)
    (y : Fin q_vars → F)
    (P : letI : Algebra k₁ (ValRing v) :=
        (RingHom.codRestrict (algebraMap k₁ F) (ValRing v).toSubring h₀).toAlgebra
      (fam.refinedChart r).Point (ValRing v))
    (hτ_pos : letI : Algebra k₁ (ValRing v) :=
        (RingHom.codRestrict (algebraMap k₁ F) (ValRing v).toSubring h₀).toAlgebra
      0 < v (((fam.refinedChart r).evalReg (fam.tauRefined r) P : ValRing v) : F))
    (hτ_lt : letI : Algebra k₁ (ValRing v) :=
        (RingHom.codRestrict (algebraMap k₁ F) (ValRing v).toSubring h₀).toAlgebra
      v (((fam.refinedChart r).evalReg (fam.tauRefined r) P : ValRing v) : F) < 1) :
    letI := lvalPureStructure v
    letI : Algebra k₁ (ValRing v) :=
      (RingHom.codRestrict (algebraMap k₁ F) (ValRing v).toSubring h₀).toAlgebra
    θ.Realize default
      (Fin.snoc (Fin.append y (fun i => ((P.1 i : ValRing v) : F)))
        (spec.coeffVal (ValRing v) h₀ r P k n)) :=
  prop_3_9_transfer_with_coeffs acvf spec r k n hn θ hθ_qf Φ hΦ_spec hRank1 v h₀ y P hτ_pos hτ_lt

end Theorem410BoundedCertificate

/-! ### Part 4: Corollary 4.12 (`cor:circle`, `cor:effective`) — Circles, Annuli & Tied Minimizers -/

section Corollary412CirclesAndAnnuli

variable {F : Type u} [Field F] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Corollary 4.12 (`cor:circle`, left half-annulus `0 < γ < λ/2`):**
On an annulus `]q[` with `X₁ X₂ = π_q` (`0 < v π_q < 1`) and Laurent expansion
`x - a₀(x) = ∑_{n ≥ 1} α_n X₁^n + ∑_{n ≥ 1} β_n π_q^n X₁^{-n}` (`α_n, β_n ∈ 𝒪_L`,
`α₁, β₁ ∈ 𝒪_Lˣ`), at every radius `ρ ∈ Γ₀ˣ` in the left half-annulus (`v π_q < ρ²` and `ρ < 1`),
the `n = 1` term `α₁ X₁` STRICTLY dominates every other nonzero term (`n ≠ 0, 1`). -/
theorem circle_laurent_dominant_left (v : Valuation F Γ₀) {π_q : F}
    {a : ℤ → F}
    (hpos : ∀ n : ℕ, 1 ≤ n → v (a (n : ℤ)) ≤ 1)
    (hneg : ∀ n : ℕ, 1 ≤ n → v (a (-(n : ℤ))) ≤ v π_q ^ n)
    (hα1 : v (a 1) = 1)
    {ρ : Γ₀ˣ} (hρ_lt1 : (ρ : Γ₀) < 1) (hρ_left : v π_q < (ρ : Γ₀) ^ 2) :
    ∀ n : ℤ, n ≠ 0 → n ≠ 1 →
      v (a n) * ((ρ ^ n : Γ₀ˣ) : Γ₀) < v (a 1) * (ρ : Γ₀) := by
  have hρ_pos : (0 : Γ₀) < (ρ : Γ₀) := lt_of_le_of_ne zero_le (Ne.symm ρ.ne_zero)
  have hrhs : v (a 1) * (ρ : Γ₀) = (ρ : Γ₀) := by rw [hα1, one_mul]
  rw [hrhs]
  intro n hn0 hn1
  rcases Int.lt_trichotomy n 0 with hlt | rfl | hgt
  · -- Negative index `n = -m` (`m ≥ 1`): `v(a(-m)) * ρ^{-m} ≤ (v π_q / ρ)^m ≤ v π_q / ρ < ρ`.
    set m : ℕ := n.natAbs
    have hm_pos : 1 ≤ m := by
      have : n ≠ 0 := hn0
      have : 0 < n.natAbs := Int.natAbs_pos.mpr this
      omega
    have hn_eq : n = -(m : ℤ) := by
      have hneg_abs := Int.ofNat_natAbs_of_nonpos hlt.le
      omega
    rw [hn_eq]
    have hcoeff : v (a (-(m : ℤ))) ≤ v π_q ^ m := hneg m hm_pos
    have hzpow : ((ρ ^ (-(m : ℤ)) : Γ₀ˣ) : Γ₀) = ((ρ⁻¹ : Γ₀ˣ) : Γ₀) ^ m := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    rw [hzpow]
    have hstep1 : v (a (-(m : ℤ))) * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) ^ m ≤
        (v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀)) ^ m := by
      rw [mul_pow]
      exact mul_le_mul' hcoeff le_rfl
    have hquot_lt : v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) < (ρ : Γ₀) := by
      have h1 : v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) < ((ρ : Γ₀) ^ 2) * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) :=
        mul_lt_mul_of_pos_right hρ_left (lt_of_le_of_ne zero_le (Ne.symm (ρ⁻¹).ne_zero))
      have h2 : ((ρ : Γ₀) ^ 2) * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) = (ρ : Γ₀) := by
        rw [sq, mul_assoc, Units.mul_inv, mul_one]
      rwa [h2] at h1
    have hquot_lt1 : v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) < 1 := hquot_lt.trans hρ_lt1
    have hpow_le : (v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀)) ^ m ≤ v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm_pos
      rw [hk, add_comm, pow_succ]
      have hk1 : (v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀)) ^ k ≤ 1 := pow_le_one' hquot_lt1.le k
      calc (v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀)) ^ k * (v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀))
          ≤ 1 * (v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀)) := mul_le_mul' hk1 le_rfl
        _ = v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) := one_mul _
    exact (hstep1.trans hpow_le).trans_lt hquot_lt
  · exact absurd rfl hn0
  · -- Positive index `n = m ≥ 2`: `v(a(m)) * ρ^m ≤ ρ^m < ρ`.
    set m : ℕ := n.natAbs
    have hm_ge2 : 2 ≤ m := by
      have : (n : ℤ) ≥ 2 := by omega
      have hpos_abs := Int.natAbs_of_nonneg hgt.le
      omega
    have hn_eq : n = (m : ℤ) := (Int.natAbs_of_nonneg hgt.le).symm
    rw [hn_eq]
    have hcoeff : v (a (m : ℤ)) ≤ 1 := hpos m (by omega)
    have hzpow : ((ρ ^ (m : ℤ) : Γ₀ˣ) : Γ₀) = (ρ : Γ₀) ^ m := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rw [hzpow]
    have hstep1 : v (a (m : ℤ)) * (ρ : Γ₀) ^ m ≤ (ρ : Γ₀) ^ m := by
      calc v (a (m : ℤ)) * (ρ : Γ₀) ^ m ≤ 1 * (ρ : Γ₀) ^ m := mul_le_mul' hcoeff le_rfl
        _ = (ρ : Γ₀) ^ m := one_mul _
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm_ge2
    have hpow_lt : (ρ : Γ₀) ^ m < (ρ : Γ₀) := by
      rw [hk, show 2 + k = (1 + k) + 1 by omega, pow_succ]
      have hk1 : (ρ : Γ₀) ^ (1 + k) < 1 := by
        have hpos_exp : 1 + k ≠ 0 := by omega
        have := pow_lt_pow_of_lt_g0 hρ_lt1 hpos_exp
        simpa using this
      simpa using mul_lt_mul_of_pos_right hk1 hρ_pos
    exact hstep1.trans_lt hpow_lt

/-- **Corollary 4.12 (`cor:circle`, right half-annulus `λ/2 < γ < λ`):**
Symmetrically, at every radius `ρ ∈ Γ₀ˣ` in the right half-annulus (`v π_q < ρ` and `ρ² < v π_q`),
the `n = -1` term `β₁ π_q X₁^{-1}` STRICTLY dominates every other nonzero term (`n ≠ 0, -1`). -/
theorem circle_laurent_dominant_right (v : Valuation F Γ₀) {π_q : F}
    (hπ_pos : 0 < v π_q)
    {a : ℤ → F}
    (hpos : ∀ n : ℕ, 1 ≤ n → v (a (n : ℤ)) ≤ 1)
    (hneg : ∀ n : ℕ, 1 ≤ n → v (a (-(n : ℤ))) ≤ v π_q ^ n)
    (hβ1 : v (a (-1)) = v π_q)
    {ρ : Γ₀ˣ} (hπ_lt_ρ : v π_q < (ρ : Γ₀)) (hρ_right : (ρ : Γ₀) ^ 2 < v π_q) :
    ∀ n : ℤ, n ≠ 0 → n ≠ -1 →
      v (a n) * ((ρ ^ n : Γ₀ˣ) : Γ₀) < v (a (-1)) * ((ρ ^ (-1 : ℤ) : Γ₀ˣ) : Γ₀) := by
  have hρ_pos : (0 : Γ₀) < (ρ : Γ₀) := lt_of_le_of_ne zero_le (Ne.symm ρ.ne_zero)
  have hρinv_pos : (0 : Γ₀) < ((ρ⁻¹ : Γ₀ˣ) : Γ₀) := lt_of_le_of_ne zero_le (Ne.symm (ρ⁻¹).ne_zero)
  have hquot_lt1 : v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) < 1 := by
    have h1 := mul_lt_mul_of_pos_right hπ_lt_ρ hρinv_pos
    rwa [Units.mul_inv] at h1
  have hρ_lt_quot : (ρ : Γ₀) < v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) := by
    have h1 := mul_lt_mul_of_pos_right hρ_right hρinv_pos
    have h2 : (ρ : Γ₀) ^ 2 * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) = (ρ : Γ₀) := by
      rw [sq, mul_assoc, Units.mul_inv, mul_one]
    rwa [h2] at h1
  have hρ_lt1 : (ρ : Γ₀) < 1 := hρ_lt_quot.trans hquot_lt1
  have hrhs : v (a (-1)) * ((ρ ^ (-1 : ℤ) : Γ₀ˣ) : Γ₀) = v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) := by
    rw [hβ1, zpow_neg_one]
  rw [hrhs]
  intro n hn0 hnm1
  rcases Int.lt_trichotomy n 0 with hlt | rfl | hgt
  · -- Negative index `n = -m` (`m ≥ 2`): `v(a(-m)) * ρ^{-m} ≤ (v π_q / ρ)^m < v π_q / ρ`.
    set m : ℕ := n.natAbs
    have hm_ge2 : 2 ≤ m := by
      have : n ≤ -2 := by omega
      have hneg_abs := Int.ofNat_natAbs_of_nonpos hlt.le
      omega
    have hn_eq : n = -(m : ℤ) := by
      have hneg_abs := Int.ofNat_natAbs_of_nonpos hlt.le
      omega
    rw [hn_eq]
    have hzpow : ((ρ ^ (-(m : ℤ)) : Γ₀ˣ) : Γ₀) = ((ρ⁻¹ : Γ₀ˣ) : Γ₀) ^ m := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    rw [hzpow]
    have hstep1 : v (a (-(m : ℤ))) * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) ^ m ≤
        (v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀)) ^ m := by
      rw [mul_pow]
      exact mul_le_mul' (hneg m (by omega)) le_rfl
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm_ge2
    have hq_pos : 0 < v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) := mul_pos hπ_pos hρinv_pos
    have hpow_lt : (v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀)) ^ m < v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) := by
      rw [hk, show 2 + k = (1 + k) + 1 by omega, pow_succ]
      have hk1 : (v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀)) ^ (1 + k) < 1 := by
        simpa using pow_lt_pow_of_lt_g0 hquot_lt1 (show 1 + k ≠ 0 by omega)
      simpa using mul_lt_mul_of_pos_right hk1 hq_pos
    exact hstep1.trans_lt hpow_lt
  · exact absurd rfl hn0
  · -- Positive index `n = m ≥ 1`: `v(a(m)) * ρ^m ≤ ρ^m ≤ ρ < v π_q / ρ`.
    set m : ℕ := n.natAbs
    have hm_pos : 1 ≤ m := by
      have := Int.natAbs_pos.mpr hn0
      omega
    have hn_eq : n = (m : ℤ) := (Int.natAbs_of_nonneg hgt.le).symm
    rw [hn_eq]
    have hzpow : ((ρ ^ (m : ℤ) : Γ₀ˣ) : Γ₀) = (ρ : Γ₀) ^ m := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rw [hzpow]
    have hstep1 : v (a (m : ℤ)) * (ρ : Γ₀) ^ m ≤ (ρ : Γ₀) ^ m := by
      calc v (a (m : ℤ)) * (ρ : Γ₀) ^ m ≤ 1 * (ρ : Γ₀) ^ m := mul_le_mul' (hpos m hm_pos) le_rfl
        _ = (ρ : Γ₀) ^ m := one_mul _
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm_pos
    have hpow_le : (ρ : Γ₀) ^ m ≤ (ρ : Γ₀) := by
      rw [hk, add_comm, pow_succ]
      have hk1 : (ρ : Γ₀) ^ k ≤ 1 := pow_le_one' hρ_lt1.le k
      calc (ρ : Γ₀) ^ k * (ρ : Γ₀) ≤ 1 * (ρ : Γ₀) := mul_le_mul' hk1 le_rfl
        _ = (ρ : Γ₀) := one_mul _
    exact (hstep1.trans hpow_le).trans_lt hρ_lt_quot

/-- **Remark 4.13 (`rem:punctured`, middle circle `γ = λ/2`):**
When `ρ² = v π_q`, both `n = 1` and `n = -1` attain weight `ρ`, and EVERY index `|n| ≥ 2` has
strictly smaller weight `< ρ`. -/
theorem circle_laurent_middle_circle (v : Valuation F Γ₀) {π_q : F}
    {a : ℤ → F}
    (hpos : ∀ n : ℕ, 1 ≤ n → v (a (n : ℤ)) ≤ 1)
    (hneg : ∀ n : ℕ, 1 ≤ n → v (a (-(n : ℤ))) ≤ v π_q ^ n)
    (hα1 : v (a 1) = 1) (hβ1 : v (a (-1)) = v π_q)
    {ρ : Γ₀ˣ} (hρ_lt1 : (ρ : Γ₀) < 1) (hρ_mid : (ρ : Γ₀) ^ 2 = v π_q) :
    v (a 1) * (ρ : Γ₀) = (ρ : Γ₀) ∧
    v (a (-1)) * ((ρ ^ (-1 : ℤ) : Γ₀ˣ) : Γ₀) = (ρ : Γ₀) ∧
    ∀ n : ℤ, 2 ≤ n.natAbs → v (a n) * ((ρ ^ n : Γ₀ˣ) : Γ₀) < (ρ : Γ₀) := by
  have hρ_pos : (0 : Γ₀) < (ρ : Γ₀) := lt_of_le_of_ne zero_le (Ne.symm ρ.ne_zero)
  have hquot_eq : v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) = (ρ : Γ₀) := by
    rw [← hρ_mid, sq, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨by rw [hα1, one_mul], by rw [hβ1, zpow_neg_one]; exact hquot_eq, ?_⟩
  intro n hn2
  set m : ℕ := n.natAbs
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn2
  have hpow_lt : (ρ : Γ₀) ^ m < (ρ : Γ₀) := by
    rw [hk, show 2 + k = (1 + k) + 1 by omega, pow_succ]
    have hk1 : (ρ : Γ₀) ^ (1 + k) < 1 := by
      simpa using pow_lt_pow_of_lt_g0 hρ_lt1 (show 1 + k ≠ 0 by omega)
    simpa using mul_lt_mul_of_pos_right hk1 hρ_pos
  rcases Int.lt_trichotomy n 0 with hlt | rfl | hgt
  · have hn_eq : n = -(m : ℤ) := by
      have := Int.ofNat_natAbs_of_nonpos hlt.le
      omega
    rw [hn_eq]
    have hzpow : ((ρ ^ (-(m : ℤ)) : Γ₀ˣ) : Γ₀) = ((ρ⁻¹ : Γ₀ˣ) : Γ₀) ^ m := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    rw [hzpow]
    calc v (a (-(m : ℤ))) * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) ^ m
        ≤ v π_q ^ m * ((ρ⁻¹ : Γ₀ˣ) : Γ₀) ^ m := mul_le_mul' (hneg m (by omega)) le_rfl
      _ = (v π_q * ((ρ⁻¹ : Γ₀ˣ) : Γ₀)) ^ m := (mul_pow _ _ _).symm
      _ = (ρ : Γ₀) ^ m := by rw [hquot_eq]
      _ < (ρ : Γ₀) := hpow_lt
  · omega
  · have hn_eq : n = (m : ℤ) := (Int.natAbs_of_nonneg hgt.le).symm
    rw [hn_eq]
    have hzpow : ((ρ ^ (m : ℤ) : Γ₀ˣ) : Γ₀) = (ρ : Γ₀) ^ m := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rw [hzpow]
    calc v (a (m : ℤ)) * (ρ : Γ₀) ^ m
        ≤ 1 * (ρ : Γ₀) ^ m := mul_le_mul' (hpos m (by omega)) le_rfl
      _ = (ρ : Γ₀) ^ m := one_mul _
      _ < (ρ : Γ₀) := hpow_lt

/-- Finite index type `I_N = {n ∈ ℤ | 0 < |n| ≤ N}` for nonconstant annulus Laurent modes. -/
abbrev AnnulusIdx (N : ℕ) :=
  { n : ℤ // n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0 }

lemma annulusIdx_ne_zero {N : ℕ} (idx : AnnulusIdx N) : idx.1 ≠ 0 :=
  (Finset.mem_erase.mp idx.2).1

/-- **Weighted annulus certificate stability (`paper.tex` Corollary 4.12 + Theorem 6.3 `Ψ_ann`,
line 785; arbitrary valuation rank `Γ₀`!):**
Let `V°` have `F`-basis `b : Fin R → V°` and Laurent evaluation forms `a_n : V° →ₗ[F] F`
indexed by `AnnulusIdx N = {n ∈ ℤ | 0 < |n| ≤ N}` with circle weights `W(n) = ρ^n` (`ρ ∈ Γ₀ˣ`).
Let `e : Fin R → AnnulusIdx N` maximize `v(det B_σ) * ∏ r, ρ^{σ r}` with `det B_e ≠ 0`, and define
`h° := P_e((Y_n(a_f))_{n ∈ e}) ∈ V°`.
If there exists ANY `h ∈ V°` such that the remainder `a_r n := a_f n - wpCoeffInt p (a_h) n`
satisfies `∀ n ≠ 0, v(a_r n) * ρ^n ≤ 1`, then:
1. By **Lemma 4.1** (`formal_as_diff_int`), `v(a_h n - Y_n(a_f)) * ρ^n ≤ 1` for every `n ≠ 0`,
2. By **Lemma 4.11** (`cramerProj_isometry`), `∀ n : AnnulusIdx N, v(a_n(h - h°)) * ρ^n ≤ 1`, and
3. Consequently, whenever `a_diff` extends `a_n(h - h°)` with `v(a_diff n) * ρ^n ≤ 1` for all `n ≠ 0`
   (e.g. via Lemma 3.7(2) Window Lemma), the certificate remainder `a_g n := a_f n - wpCoeffInt p a_{h°} n`
   satisfies `annulusNonconstWindowVal v (p * N) ρ a_g ≤ 1` (contradicting `(I)` of `Ψ_ann`)! -/
theorem annulus_certificate_from_approx {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    {V : Type w} [AddCommGroup V] [Module F V] {R N : ℕ}
    (b : Module.Basis (Fin R) F V) (v : Valuation F Γ₀) (ρ : Γ₀ˣ)
    (a_V : V →ₗ[F] (ℤ → F))
    (e : Fin R → AnnulusIdx N)
    (hdet : (evalSubMatrix b (fun idx : AnnulusIdx N =>
      { toFun := fun h : V => a_V h idx.1
        map_add' := fun x y => by simp
        map_smul' := fun c x => by simp }) e).det ≠ 0)
    (hmax : ∀ σ : Fin R → AnnulusIdx N, Function.Injective σ →
      v (evalSubMatrix b (fun idx : AnnulusIdx N =>
        { toFun := fun h : V => a_V h idx.1
          map_add' := fun x y => by simp
          map_smul' := fun c x => by simp }) σ).det *
        ∏ r : Fin R, ((ρ ^ (σ r).1 : Γ₀ˣ) : Γ₀) ≤
      v (evalSubMatrix b (fun idx : AnnulusIdx N =>
        { toFun := fun h : V => a_V h idx.1
          map_add' := fun x y => by simp
          map_smul' := fun c x => by simp }) e).det *
        ∏ r : Fin R, ((ρ ^ (e r).1 : Γ₀ˣ) : Γ₀))
    {a_f : ℤ → F} {h : V}
    (hr : ∀ n : ℤ, n ≠ 0 →
      v (a_f n - wpCoeffInt p (a_V h) n) * ((ρ ^ n : Γ₀ˣ) : Γ₀) ≤ 1) :
    let evalI : AnnulusIdx N → (V →ₗ[F] F) := fun idx =>
      { toFun := fun x : V => a_V x idx.1
        map_add' := fun x y => by simp
        map_smul' := fun c x => by simp }
    let hCirc : V := cramerProj b evalI e (fun r => formalASInt p a_f (e r).1)
    (∀ n : ℤ, n ≠ 0 → v (a_V h n - formalASInt p a_f n) * ((ρ ^ n : Γ₀ˣ) : Γ₀) ≤ 1) ∧
    (∀ idx : AnnulusIdx N,
      v (a_V (h - hCirc) idx.1) * ((ρ ^ idx.1 : Γ₀ˣ) : Γ₀) ≤ 1) ∧
    ((∀ n : ℤ, n ≠ 0 → v (a_V (h - hCirc) n) * ((ρ ^ n : Γ₀ˣ) : Γ₀) ≤ 1) →
      annulusNonconstWindowVal v (p * N) ρ (fun n => a_f n - wpCoeffInt p (a_V hCirc) n) ≤ 1) := by
  intro evalI hCirc
  let r_seq : ℤ → F := fun n => a_f n - wpCoeffInt p (a_V h) n
  have hwp_r : ∀ n : ℤ, n ≠ 0 → wpCoeffInt p (a_V h) n = a_f n - r_seq n := by
    intro n _
    simp [r_seq]
  have hdiff_le : ∀ n : ℤ, n ≠ 0 →
      v (a_V h n - formalASInt p a_f n) * ((ρ ^ n : Γ₀ˣ) : Γ₀) ≤ 1 := by
    intro n hn
    rw [formal_as_diff_int hwp_r n hn]
    have hsum_le : v (∑ s ∈ Finset.range (vpInt p n + 1), (r_seq (n / (p : ℤ) ^ s)) ^ (p ^ s)) *
        ((ρ ^ n : Γ₀ˣ) : Γ₀) ≤ 1 := by
      have hterm : ∀ s ∈ Finset.range (vpInt p n + 1),
          v ((r_seq (n / (p : ℤ) ^ s)) ^ (p ^ s)) * ((ρ ^ n : Γ₀ˣ) : Γ₀) ≤ 1 := by
        intro s hs
        have hs_le : s ≤ vpInt p n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hdvd_nat : p ^ s ∣ n.natAbs :=
          (Nat.pow_dvd_pow p hs_le).trans (Nat.ordProj_dvd n.natAbs p)
        have hdvd_int : (p : ℤ) ^ s ∣ n := by
          rw [← Nat.cast_pow]
          exact Int.natCast_dvd.mpr hdvd_nat
        have hmul : (n / (p : ℤ) ^ s) * (p : ℤ) ^ s = n := Int.ediv_mul_cancel hdvd_int
        have hdiv_ne : n / (p : ℤ) ^ s ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hmul
          exact hn hmul.symm
        have hρ_pow : ((ρ ^ n : Γ₀ˣ) : Γ₀) = ((ρ ^ (n / (p : ℤ) ^ s) : Γ₀ˣ) : Γ₀) ^ (p ^ s) := by
          rw [← Units.val_pow_eq_pow_val]
          congr 1
          rw [← zpow_natCast (ρ ^ (n / (p : ℤ) ^ s)) (p ^ s), ← zpow_mul, Nat.cast_pow, hmul]
        rw [Valuation.map_pow, hρ_pow, ← mul_pow]
        exact pow_le_one' (hr (n / (p : ℤ) ^ s) hdiv_ne) (p ^ s)
      have hB : ∀ s ∈ Finset.range (vpInt p n + 1),
          v ((r_seq (n / (p : ℤ) ^ s)) ^ (p ^ s)) ≤ ((ρ ^ (-n) : Γ₀ˣ) : Γ₀) := by
        intro s hs
        have ht := hterm s hs
        have h1 := mul_le_mul' ht (le_refl ((ρ ^ (-n) : Γ₀ˣ) : Γ₀))
        rw [mul_assoc, one_mul] at h1
        have hcancel : ((ρ ^ n : Γ₀ˣ) : Γ₀) * ((ρ ^ (-n) : Γ₀ˣ) : Γ₀) = 1 := by
          rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
        rwa [hcancel, mul_one] at h1
      have hval := val_sum_le_of_forall v _ _ hB
      have h1 := mul_le_mul' hval (le_refl ((ρ ^ n : Γ₀ˣ) : Γ₀))
      have hcancel : ((ρ ^ (-n) : Γ₀ˣ) : Γ₀) * ((ρ ^ n : Γ₀ˣ) : Γ₀) = 1 := by
        rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
      rwa [hcancel] at h1
    exact hsum_le
  have hproj_le : ∀ idx : AnnulusIdx N,
      v (a_V (h - hCirc) idx.1) * ((ρ ^ idx.1 : Γ₀ˣ) : Γ₀) ≤ 1 := by
    have hdiff_eq : h - hCirc =
        cramerProj b evalI e (fun r => a_V h (e r).1 - formalASInt p a_f (e r).1) := by
      have hself : h = cramerProj b evalI e (fun r => a_V h (e r).1) :=
        (cramerProj_self b evalI e hdet h).symm
      conv_lhs => rw [hself]
      rw [← map_sub]
      rfl
    let W : AnnulusIdx N → Γ₀ˣ := fun idx => ρ ^ idx.1
    have hiso := cramerProj_isometry b evalI v W e hdet hmax
      (fun r => a_V h (e r).1 - formalASInt p a_f (e r).1)
    rw [← hdiff_eq] at hiso
    intro idx
    rw [mul_comm]
    have h1 : (W idx : Γ₀) * v (evalI idx (h - hCirc)) ≤
        supZero (Finset.univ : Finset (Fin R))
          (fun r => (W (e r) : Γ₀) * v (a_V h (e r).1 - formalASInt p a_f (e r).1)) := by
      rw [← hiso]
      exact le_supZero (f := fun j => (W j : Γ₀) * v (evalI j (h - hCirc))) (Finset.mem_univ idx)
    refine h1.trans (supZero_le fun r _ => ?_)
    rw [mul_comm]
    exact hdiff_le (e r).1 (annulusIdx_ne_zero (e r))
  -- Part 3: Bound the nonconstant `p * N` window of `g = f - ℘(h°) = r + ℘(h - h°)`.
  refine ⟨hdiff_le, hproj_le, fun hglobal => ?_⟩
  rw [annulusNonconstWindowVal_le_iff]
  intro n hn0 _
  have hrew : a_f n - wpCoeffInt p (a_V hCirc) n =
      r_seq n + wpCoeffInt p (a_V (h - hCirc)) n := by
    have hwp_sub : wpCoeffInt p (a_V (h - hCirc)) n =
        wpCoeffInt p (a_V h) n - wpCoeffInt p (a_V hCirc) n := by
      simp only [wpCoeffInt, frobCoeffInt, map_sub, Pi.sub_apply]
      split_ifs
      · rw [sub_pow_char]; ring
      · ring
    rw [hwp_sub]
    simp only [r_seq]
    ring
  have hwp_le : v (wpCoeffInt p (a_V (h - hCirc)) n) * ((ρ ^ n : Γ₀ˣ) : Γ₀) ≤ 1 := by
    simp only [wpCoeffInt, frobCoeffInt]
    have h1 : v (a_V (h - hCirc) n) * ((ρ ^ n : Γ₀ˣ) : Γ₀) ≤ 1 := hglobal n hn0
    have h2 : v (if (p : ℤ) ∣ n then (a_V (h - hCirc) (n / (p : ℤ))) ^ p else 0) *
        ((ρ ^ n : Γ₀ˣ) : Γ₀) ≤ 1 := by
      split_ifs with hdvd
      · have hmul : (n / (p : ℤ)) * (p : ℤ) = n := Int.ediv_mul_cancel hdvd
        have hdiv_ne : n / (p : ℤ) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hmul; exact hn0 hmul.symm
        have hρ_pow : ((ρ ^ n : Γ₀ˣ) : Γ₀) = ((ρ ^ (n / (p : ℤ)) : Γ₀ˣ) : Γ₀) ^ p := by
          rw [← Units.val_pow_eq_pow_val]
          congr 1
          rw [← zpow_natCast (ρ ^ (n / (p : ℤ))) p, ← zpow_mul, hmul]
        rw [Valuation.map_pow, hρ_pow, ← mul_pow]
        exact pow_le_one' (hglobal (n / (p : ℤ)) hdiv_ne) p
      · simp
    have hsub := v.map_sub
      (if (p : ℤ) ∣ n then (a_V (h - hCirc) (n / (p : ℤ))) ^ p else 0) (a_V (h - hCirc) n)
    rcases le_total
        (v (if (p : ℤ) ∣ n then (a_V (h - hCirc) (n / (p : ℤ))) ^ p else 0))
        (v (a_V (h - hCirc) n)) with hle | hle
    · rw [max_eq_right hle] at hsub
      exact (mul_le_mul' hsub le_rfl).trans h1
    · rw [max_eq_left hle] at hsub
      exact (mul_le_mul' hsub le_rfl).trans h2
  rw [hrew]
  have hadd := v.map_add (r_seq n) (wpCoeffInt p (a_V (h - hCirc)) n)
  rcases le_total (v (r_seq n)) (v (wpCoeffInt p (a_V (h - hCirc)) n)) with hle | hle
  · rw [max_eq_right hle] at hadd
    exact (mul_le_mul' hadd le_rfl).trans hwp_le
  · rw [max_eq_left hle] at hadd
    exact (mul_le_mul' hadd le_rfl).trans (hr n hn0)

/-- **Independence of tied Cramer-minor minimizers (Catch #4 / Corollary 4.12 `cor:effective`):**
If `e₁, e₂ : Fin R → I` BOTH maximize the weighted minor norm `v(det B_σ) * ∏ r, W(σ r)` with
nonzero determinant, and some `h ∈ V` approximates a target sequence `z : I → F` within `≤ 1`
(meaning `∀ n : I, W(n) * v(c_n(h) - z_n) ≤ 1`), then BOTH Cramer projections `P_{e₁}(z)` and
`P_{e₂}(z)` lie within `≤ 1` of `h` and of each other on ALL of `I`. -/
theorem cramer_tied_minimizer_invariance {V : Type w} [AddCommGroup V] [Module F V]
    {R : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis (Fin R) F V) (c : I → (V →ₗ[F] F))
    (v : Valuation F Γ₀) (W : I → Γ₀ˣ)
    {e₁ e₂ : Fin R → I}
    (hdet₁ : (evalSubMatrix b c e₁).det ≠ 0)
    (hmax₁ : ∀ σ : Fin R → I, Function.Injective σ →
      v (evalSubMatrix b c σ).det * ∏ r : Fin R, (W (σ r) : Γ₀) ≤
        v (evalSubMatrix b c e₁).det * ∏ r : Fin R, (W (e₁ r) : Γ₀))
    (hdet₂ : (evalSubMatrix b c e₂).det ≠ 0)
    (hmax₂ : ∀ σ : Fin R → I, Function.Injective σ →
      v (evalSubMatrix b c σ).det * ∏ r : Fin R, (W (σ r) : Γ₀) ≤
        v (evalSubMatrix b c e₂).det * ∏ r : Fin R, (W (e₂ r) : Γ₀))
    {z : I → F} {h : V} (happrox : ∀ n : I, (W n : Γ₀) * v (c n h - z n) ≤ 1) :
    (∀ n : I, (W n : Γ₀) * v (c n (h - cramerProj b c e₁ (z ∘ e₁))) ≤ 1) ∧
    (∀ n : I, (W n : Γ₀) * v (c n (h - cramerProj b c e₂ (z ∘ e₂))) ≤ 1) ∧
    (∀ n : I, (W n : Γ₀) * v (c n (cramerProj b c e₁ (z ∘ e₁) - cramerProj b c e₂ (z ∘ e₂))) ≤ 1) := by
  have hbound : ∀ (e : Fin R → I) (hdet : (evalSubMatrix b c e).det ≠ 0)
      (hmax : ∀ σ : Fin R → I, Function.Injective σ →
        v (evalSubMatrix b c σ).det * ∏ r : Fin R, (W (σ r) : Γ₀) ≤
          v (evalSubMatrix b c e).det * ∏ r : Fin R, (W (e r) : Γ₀)),
      ∀ n : I, (W n : Γ₀) * v (c n (h - cramerProj b c e (z ∘ e))) ≤ 1 := by
    intro e hdet hmax n
    have hdiff : h - cramerProj b c e (z ∘ e) =
        cramerProj b c e (fun r => c (e r) h - z (e r)) := by
      conv_lhs => rw [← cramerProj_self b c e hdet h]
      rw [← map_sub]
      rfl
    rw [hdiff]
    have hiso := cramerProj_isometry b c v W e hdet hmax (fun r => c (e r) h - z (e r))
    have h1 : (W n : Γ₀) * v (c n (cramerProj b c e (fun r => c (e r) h - z (e r)))) ≤
        supZero (Finset.univ : Finset (Fin R))
          (fun r => (W (e r) : Γ₀) * v (c (e r) h - z (e r))) := by
      rw [← hiso]
      exact le_supZero (f := fun m => (W m : Γ₀) *
        v (c m (cramerProj b c e (fun r => c (e r) h - z (e r))))) (Finset.mem_univ n)
    exact h1.trans (supZero_le fun r _ => happrox (e r))
  have h1 := hbound e₁ hdet₁ hmax₁
  have h2 := hbound e₂ hdet₂ hmax₂
  refine ⟨h1, h2, fun n => ?_⟩
  have hrew : c n (cramerProj b c e₁ (z ∘ e₁) - cramerProj b c e₂ (z ∘ e₂)) =
      c n (h - cramerProj b c e₂ (z ∘ e₂)) - c n (h - cramerProj b c e₁ (z ∘ e₁)) := by
    simp only [map_sub]
    ring
  rw [hrew]
  have hsub := v.map_sub (c n (h - cramerProj b c e₂ (z ∘ e₂)))
    (c n (h - cramerProj b c e₁ (z ∘ e₁)))
  rcases le_total (v (c n (h - cramerProj b c e₂ (z ∘ e₂))))
      (v (c n (h - cramerProj b c e₁ (z ∘ e₁)))) with hle | hle
  · rw [max_eq_right hle] at hsub
    exact (mul_le_mul' le_rfl hsub).trans (h1 n)
  · rw [max_eq_left hle] at hsub
    exact (mul_le_mul' le_rfl hsub).trans (h2 n)

/-- **Effective finite quantifier-free witness characterization (`cor:effective`, `#402` item 3):**
Given an injective family `c : I → (V →ₗ[F] F)`, the existential statement "there exists a
weighted-minor maximizer `e` with `det B_e ≠ 0` such that `P_e(z)` satisfies property `Q`" is
equivalent to a finite disjunction over `e : Fin R → I` of finite conjunctions of minor inequalities
(all decidably/first-order expressible in `L_val`). -/
theorem effective_cramer_witness_iff {V : Type w} [AddCommGroup V] [Module F V]
    {R : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis (Fin R) F V) (c : I → (V →ₗ[F] F))
    (v : Valuation F Γ₀) (W : I → Γ₀ˣ)
    (hinj : Function.Injective (fun h : V => fun n : I => c n h))
    (Q : (Fin R → I) → Prop)
    (hQ_indep : ∀ e₁ e₂ : Fin R → I,
      (evalSubMatrix b c e₁).det ≠ 0 →
      (∀ σ : Fin R → I, v (evalSubMatrix b c σ).det * ∏ r, (W (σ r) : Γ₀) ≤
        v (evalSubMatrix b c e₁).det * ∏ r, (W (e₁ r) : Γ₀)) →
      (evalSubMatrix b c e₂).det ≠ 0 →
      (∀ σ : Fin R → I, v (evalSubMatrix b c σ).det * ∏ r, (W (σ r) : Γ₀) ≤
        v (evalSubMatrix b c e₂).det * ∏ r, (W (e₂ r) : Γ₀)) →
      Q e₁ → Q e₂) :
    (∃ e : Fin R → I, (evalSubMatrix b c e).det ≠ 0 ∧
      (∀ σ : Fin R → I, v (evalSubMatrix b c σ).det * ∏ r, (W (σ r) : Γ₀) ≤
        v (evalSubMatrix b c e).det * ∏ r, (W (e r) : Γ₀)) ∧ Q e) ↔
    (∀ e : Fin R → I, (evalSubMatrix b c e).det ≠ 0 →
      (∀ σ : Fin R → I, v (evalSubMatrix b c σ).det * ∏ r, (W (σ r) : Γ₀) ≤
        v (evalSubMatrix b c e).det * ∏ r, (W (e r) : Γ₀)) → Q e) := by
  constructor
  · rintro ⟨e₁, hdet₁, hmax₁, hQ₁⟩ e₂ hdet₂ hmax₂
    exact hQ_indep e₁ e₂ hdet₁ hmax₁ hdet₂ hmax₂ hQ₁
  · intro hall
    obtain ⟨e₀, _, hdet₀, hmax₀⟩ := exists_cramer_maximizer_of_injective b c v W hinj
    exact ⟨e₀, hdet₀, hmax₀, hall e₀ hdet₀ hmax₀⟩

end Corollary412CirclesAndAnnuli

/-! ### Part 5: Lemma 4.14 (`lem:xexists` / `lem:adapt`) — Adapted Section Existence & Degree Bounds -/

section Lemma414AdaptedSections

/-- Degree of the auxiliary divisor `D_x = ∑_E (2 g_E + 2 val(E) + 2) P̃_E` on a single component
`E` of geometric genus `g_E` and node-branch valence `val(E)` (`paper.tex` line 541). -/
def componentDxDeg (gE valE : ℕ) : ℕ :=
  2 * gE + 2 * valE + 2

/-- **Lemma 4.14 normalization-sequence `H¹ = 0` degree inequality (`paper.tex` line 550):**
Prescribing values at all `val(E)` node branches together with a 1-jet at a smooth point or
split/self-node subtracts degree at most `(val(E) - 2) + 4 = val(E) + 2`, leaving degree
`≥ 2 g_E + val(E) > 2 g_E - 2`, which forces `H¹(Ẽ, -) = 0`. -/
theorem normalization_h1_vanishing_deg (gE valE : ℕ) :
    2 * (gE : ℤ) - 2 < (componentDxDeg gE valE : ℤ) - ((valE : ℤ) + 2) := by
  unfold componentDxDeg
  push_cast
  omega

/-- **Lemma 4.14 marked-point `H¹ = 0` degree inequality (`paper.tex` line 550):**
When `q = s_i(μ̄)` is a marked point, subtracting `s_i` and all `val(E)` node branches leaves
degree `≥ 2 g_E + val(E) + 1 > 2 g_E - 2`, forcing `H¹(𝒞_s, 𝒪(D_x - s_i)|_{𝒞_s}) = 0`. -/
theorem normalization_h1_vanishing_marked (gE valE : ℕ) :
    2 * (gE : ℤ) - 2 < (componentDxDeg gE valE : ℤ) - 1 - (valE : ℤ) := by
  unfold componentDxDeg
  push_cast
  omega

/-- **Uniform degree bound on the Cartier-invariant divisor `H = D₀ + div(dx) + 2 Dₓ`:**
If `deg D₀ ≤ d₀`, `deg Dₓ ≤ B`, and `deg(div dx) = 2 g - 2`, then
`deg H ≤ d₀ + 2 g - 2 + 2 B` and `p * deg H ≤ p * (d₀ + 2 g - 2 + 2 B)`, uniformly in
`(g, n, d₀, B)` and independent of the point `μ`, radius `γ`, and function `f`. -/
theorem cartier_divisor_uniform_deg_bound {p : ℕ} {g d₀ B : ℕ}
    {Point : Type*} (D₀ Dₓ Kₓ : Point →₀ ℤ)
    (hD₀ : D₀.sum (fun _ m => m) ≤ (d₀ : ℤ))
    (hDₓ : Dₓ.sum (fun _ m => m) ≤ (B : ℤ))
    (hKₓ : Kₓ.sum (fun _ m => m) = 2 * (g : ℤ) - 2) :
    (D₀ + Kₓ + (2 : ℤ) • Dₓ).sum (fun _ m => m) ≤ (d₀ : ℤ) + (2 * (g : ℤ) - 2) + 2 * (B : ℤ) ∧
    (p : ℤ) * (D₀ + Kₓ + (2 : ℤ) • Dₓ).sum (fun _ m => m) ≤
      (p : ℤ) * ((d₀ : ℤ) + (2 * (g : ℤ) - 2) + 2 * (B : ℤ)) := by
  have h1 : (D₀ + Kₓ + (2 : ℤ) • Dₓ).sum (fun _ m => m) =
      (D₀ + Kₓ).sum (fun _ m => m) + ((2 : ℤ) • Dₓ).sum (fun _ m => m) :=
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have h2 : (D₀ + Kₓ).sum (fun _ m => m) =
      D₀.sum (fun _ m => m) + Kₓ.sum (fun _ m => m) :=
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have h3 : ((2 : ℤ) • Dₓ).sum (fun _ m => m) = 2 * Dₓ.sum (fun _ m => m) := by
    rw [two_smul ℤ Dₓ, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    ring
  have hdeg : (D₀ + Kₓ + (2 : ℤ) • Dₓ).sum (fun _ m => m) ≤
      (d₀ : ℤ) + (2 * (g : ℤ) - 2) + 2 * (B : ℤ) := by
    rw [h1, h2, h3, hKₓ]
    linarith
  refine ⟨hdeg, ?_⟩
  have hp0 : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
  exact mul_le_mul_of_nonneg_left hdeg hp0

/-- **Lemma 4.14(1) (`lem:xexists`, smooth point):**
Bridging `ExternalLiterature.NodalCurveRiemannRoch` to the uniform Cartier certificate bound:
at every smooth `k_F`-point `q` of the stable model `𝒞`, there exists an integral adapted section
`x ∈ L(Dₓ)` with simple zero at `q` (`slope₁ ≠ 0`), `deg Dₓ ≤ B(g, n)`, and corresponding uniform
degree bound `deg H ≤ d₀ + 2 g - 2 + 2 B(g, n)`. -/
theorem exists_adapted_smooth_section {p : ℕ} [Fact p.Prime]
    (ext : ExternalLiterature.{u} p)
    (g n d₀ : ℕ) (hstab : 2 * g + n > 2)
    {F : Type u} [Field F] [Algebra (ext.moduli.moduliSpace g n hstab).k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [HenselianLocalRing (ValRing v)]
    (μ : (ext.moduli.moduliSpace g n hstab).SmoothPoint F)
    (q : (ext.moduli.moduliSpace g n hstab).SpecialPoint v μ (ResField v))
    (hq : (ext.moduli.moduliSpace g n hstab).isSmoothSpecial v μ q) :
    ∃ sec : AdaptedSectionData v ((ext.moduli.moduliSpace g n hstab).genericFiber μ).FunctionField,
      sec.degDx ≤ ext.riemannRoch.adapted_deg_bound g n ∧
      sec.slope₁ ≠ 0 ∧
      (d₀ : ℤ) + (2 * (g : ℤ) - 2) + 2 * (sec.degDx : ℤ) ≤
        (d₀ : ℤ) + (2 * (g : ℤ) - 2) + 2 * (ext.riemannRoch.adapted_deg_bound g n : ℤ) := by
  obtain ⟨sec, hdeg⟩ := ext.riemannRoch.exists_adapted_smooth ext.moduli g n hstab v μ q hq
  refine ⟨sec, hdeg, sec.slope₁_ne_zero, ?_⟩
  have hdegZ : (sec.degDx : ℤ) ≤ (ext.riemannRoch.adapted_deg_bound g n : ℤ) := by
    exact_mod_cast hdeg
  linarith

/-- **Lemma 4.14(2) (`lem:xexists`, split node with prescribed slopes):**
At every split node `q` of `𝒞_s` and for any prescribed nonzero branch slopes
`α₁, β₁ ∈ (ResField v)ˣ`, there exists an integral adapted section `x ∈ L(Dₓ)` vanishing at `q`
with branch slopes `(α₁, β₁)` and `deg Dₓ ≤ B(g, n)`. -/
theorem exists_adapted_split_node_section {p : ℕ} [Fact p.Prime]
    (ext : ExternalLiterature.{u} p)
    (g n d₀ : ℕ) (hstab : 2 * g + n > 2)
    {F : Type u} [Field F] [Algebra (ext.moduli.moduliSpace g n hstab).k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [HenselianLocalRing (ValRing v)]
    (μ : (ext.moduli.moduliSpace g n hstab).SmoothPoint F)
    (q : (ext.moduli.moduliSpace g n hstab).SpecialPoint v μ (ResField v))
    (hq : (ext.moduli.moduliSpace g n hstab).isSplitNodeSpecial v μ q)
    (α₁ β₁ : ResField v) (hα : α₁ ≠ 0) (hβ : β₁ ≠ 0) :
    ∃ sec : AdaptedSectionData v ((ext.moduli.moduliSpace g n hstab).genericFiber μ).FunctionField,
      sec.degDx ≤ ext.riemannRoch.adapted_deg_bound g n ∧
      sec.slope₁ = α₁ ∧ sec.slope₂ = β₁ ∧
      (d₀ : ℤ) + (2 * (g : ℤ) - 2) + 2 * (sec.degDx : ℤ) ≤
        (d₀ : ℤ) + (2 * (g : ℤ) - 2) + 2 * (ext.riemannRoch.adapted_deg_bound g n : ℤ) := by
  obtain ⟨sec, hdeg, hs1, hs2⟩ :=
    ext.riemannRoch.exists_adapted_split_node ext.moduli g n hstab v μ q hq α₁ β₁ hα hβ
  refine ⟨sec, hdeg, hs1, hs2, ?_⟩
  have hdegZ : (sec.degDx : ℤ) ≤ (ext.riemannRoch.adapted_deg_bound g n : ℤ) := by
    exact_mod_cast hdeg
  linarith

/-- **Middle-circle two-section cover (`paper.tex` Remark 4.13 & §6.1, line 740):**
Whenever `ResField v` has at least 3 elements (`∃ a ≠ 0, a ≠ 1`), at every split node `q` there
exist TWO integral adapted sections `sec₁, sec₂ ∈ L(Dₓ)` of degree `≤ B(g, n)` with distinct
slope ratios `sec₁.slope₂ / sec₁.slope₁ ≠ sec₂.slope₂ / sec₂.slope₁`, so for EVERY middle-circle
residue class `τ₀` and parameter `c̄ ≠ 0`, at least one of `sec₁, sec₂` has nonvanishing
differential at `τ₀` (`τ₀² ≠ (β̄₁/ᾱ₁) c̄`). -/
theorem exists_adapted_middle_circle_pair {p : ℕ} [Fact p.Prime]
    (ext : ExternalLiterature.{u} p)
    (g n : ℕ) (hstab : 2 * g + n > 2)
    {F : Type u} [Field F] [Algebra (ext.moduli.moduliSpace g n hstab).k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [HenselianLocalRing (ValRing v)]
    (μ : (ext.moduli.moduliSpace g n hstab).SmoothPoint F)
    (q : (ext.moduli.moduliSpace g n hstab).SpecialPoint v μ (ResField v))
    (hq : (ext.moduli.moduliSpace g n hstab).isSplitNodeSpecial v μ q)
    (hres3 : ∃ a : ResField v, a ≠ 0 ∧ a ≠ 1) :
    ∃ sec₁ sec₂ :
        AdaptedSectionData v ((ext.moduli.moduliSpace g n hstab).genericFiber μ).FunctionField,
      sec₁.degDx ≤ ext.riemannRoch.adapted_deg_bound g n ∧
      sec₂.degDx ≤ ext.riemannRoch.adapted_deg_bound g n ∧
      sec₁.slope₂ / sec₁.slope₁ ≠ sec₂.slope₂ / sec₂.slope₁ ∧
      ∀ (τ₀ cBar : ResField v), cBar ≠ 0 →
        τ₀ ^ 2 ≠ (sec₁.slope₂ / sec₁.slope₁) * cBar ∨
        τ₀ ^ 2 ≠ (sec₂.slope₂ / sec₂.slope₁) * cBar := by
  obtain ⟨a, ha0, ha1⟩ := hres3
  obtain ⟨sec₁, hdeg₁, hs1₁, hs2₁⟩ :=
    ext.riemannRoch.exists_adapted_split_node ext.moduli g n hstab v μ q hq 1 1
      one_ne_zero one_ne_zero
  obtain ⟨sec₂, hdeg₂, hs1₂, hs2₂⟩ :=
    ext.riemannRoch.exists_adapted_split_node ext.moduli g n hstab v μ q hq 1 a
      one_ne_zero ha0
  have hratio_ne : sec₁.slope₂ / sec₁.slope₁ ≠ sec₂.slope₂ / sec₂.slope₁ := by
    rw [hs1₁, hs2₁, hs1₂, hs2₂, div_one, div_one]
    exact ha1.symm
  refine ⟨sec₁, sec₂, hdeg₁, hdeg₂, hratio_ne, fun τ₀ cBar hcBar => ?_⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h1, h2⟩
  have heq : (sec₁.slope₂ / sec₁.slope₁) * cBar = (sec₂.slope₂ / sec₂.slope₁) * cBar :=
    h1.symm.trans h2
  exact hratio_ne (mul_right_cancel₀ hcBar heq)

end Lemma414AdaptedSections

end MVLean.Research.PerfectHullMonograph.Section4
