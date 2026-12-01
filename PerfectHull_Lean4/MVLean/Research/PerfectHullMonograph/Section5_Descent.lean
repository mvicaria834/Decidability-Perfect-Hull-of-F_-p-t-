/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import MVLean.Research.PerfectHullMonograph.Section5_NonCovering

/-!
# Section 5.3–5.4: Almost-Barycentre Descent and the Disc, Circle, and Pole Theorems

This file formalizes the second half of Section 5 of the v5 monograph
`paper.tex` (lines 644–715), building directly
on `MVLean.Research.PerfectHullMonograph.Section5_NonCovering` (Lemmas 5.2, 5.3, 5.5
and Theorem 5.4):

1. **Hilbert's Theorem 90** (`hilbert90_mul_cocycle_subgroup`, `hilbert90_mul_cocycle`):
   Unconditional proof via Dedekind's linear independence of automorphisms
   (`linearIndependent_algHom_toLinearMap`) with the exact v5 cocycle sign
   `d (σ * τ) = σ (d τ) * d σ ⇒ ∃ c ≠ 0, ∀ σ, d σ = σ c / c`.
2. **Theorem 5.6 (`thm:descent`) — Descent of Open Discs with Semilinear `G`-Action**:
   - *Step 1 (`descent_step1_linear_normalization`)*: Linear normalization via tame
     ramification (`α_N = π₁ x_N⁻¹`, `p^N ≡ 1 [MOD e₀]`), Hilbert's Theorem 90
     (`d_σ = ū_σ * res(α / σ(α)) = res(σ(c) / c)`, `a = α c`), yielding
     `G'_σ(Z') = σ(a)⁻¹ G_σ(a Z')` with `ū'_σ = 1` (i.e. `‖G'_σ 1 - 1‖ < 1`) and
     `‖G'_σ n‖ ≤ ‖a‖^(n - 1)` for `n ≥ 2`.
   - *Step 2 (`descent_step2_almost_barycentre`)*: Complete ultrametric `𝒪_{K'}`-algebra
     almost-barycentre Banach contraction using Lemma 5.5 (`almost_purity_normed`),
     proving eq. `(eq:cocyc)` and the exact contraction estimates
     `γ' ≥ γ + η / 2`, `β' ≥ min β (γ - v(λ))`, `v(z₁) ≥ γ - v(λ)`.
   - *Theorem 5.6(1) (`thm_descent_exists_KPoint`)*: Existence of a `K`-point `z_* ∈ 𝔪_{K'}`
     with `β_k ≥ β_*` and `γ_{k+1} ≥ γ_k + β_* / 2`.
   - *Theorem 5.6(2) (`thm_descent_closedDisc_bijection`)*: Genuine Tate algebra
     `TateAlgebra K' ρ` (`ρ ∈ Γ_K ∩ (0, ε)`), analytic isomorphism `Φ, Ψ ∈ TateAlgebra K' ρ`
     mapping `{v(x) ≥ ρ}` onto `{v(Z - z₀) ≥ ρ'}` (`ρ' = ρ + ε₁ ∈ ℚ Γ_K ∩ (0, ε)`)
     and restricting to a bijection between `{x ∈ K | v(x) ≥ ρ}` and the `K`-points
     of `{v(Z - z₀) ≥ ρ'}`.
3. **Theorem 5.7 (`thm:disc`) — Disc Theorem** (`thm_disc`):
   Openness + no isolated points + Theorem 5.6(1)–(2) + Theorem 5.4 (`thm_noncover`) +
   pigeonhole + gluing of normalized Artin–Schreier solutions.
4. **Theorem 5.8 (`thm:circle`) — Circle Theorem** (`thm_circle`):
   Branch-preserving semilinear `G`-action on an annulus `{0 < v(X₁) < λ}`, finding
   `γ ∈ (α, β)` and a `G`-stable residue class `D` of the circle `η_γ` forming a
   `SemilinearOpenDisc` with `D(K) ≠ ∅`.
5. **Theorem 5.9 (`thm:pole`) — Pole Theorem** (`thm_pole`):
   Polar finite peeling + implicit-function-theorem affine-coordinate series `u_k(T)`
   with zero constant term + negative-exponent perturbation + Lemma 5.3 + B. H. Neumann's
   lemma (`bh_neumann_coset_cover`), producing `w ∈ C(K) \ B` with `v(T(w)) > γ₁`,
   **v5 affine-coordinate proximity** `v(u_k(w)) > γ₁` for all `0 ≤ k ≤ M`, and
   `f_j(w) ∉ ℘(L')` for all `j`.
-/

noncomputable section

open scoped Classical BigOperators Topology
open Filter

namespace MVLean.Research.PerfectHullMonograph.Section5

/-! ## Section 5.5: Hilbert's Theorem 90 (Exact v5 Cocycle Sign) -/

section Hilbert90

/-- **Hilbert's Theorem 90 for any finite subgroup of field automorphisms**
(exact v5 cocycle convention `d (σ * τ) = σ (d τ) * d σ`):
Given a finite subgroup `H ≤ (k' ≃+* k')` of ring automorphisms of a field `k'` and a
1-cocycle `d : H → k'ˣ` satisfying `∀ σ τ : H, (d (σ * τ) : k') = σ (d τ) * d σ`,
there exists `c : k'ˣ` such that `∀ σ : H, (d σ : k') = σ c / c`.

Proof: Poincaré series `w(x) = ∑ τ : H, (d τ)⁻¹ * τ x` is nonzero for some `x : k'`
by Dedekind's theorem (`linearIndependent_algHom_toLinearMap` over `ℕ`), and satisfies
`σ (w x) = d σ * w x` for every `σ ∈ H`. -/
theorem hilbert90_mul_cocycle_subgroup {k' : Type*} [Field k']
    (H : Subgroup (k' ≃+* k')) [Fintype H]
    (d : H → k'ˣ)
    (hd : ∀ σ τ : H, ((d (σ * τ) : k'ˣ) : k') = (σ : k' ≃+* k') (d τ : k') * (d σ : k')) :
    ∃ c : k'ˣ, ∀ σ : H, ((d σ : k'ˣ) : k') = (σ : k' ≃+* k') (c : k') / (c : k') := by
  -- View each `τ ∈ H` as an `ℕ`-algebra homomorphism `k' →ₐ[ℕ] k'`.
  let φ : H → (k' →ₐ[ℕ] k') := fun τ =>
    { toRingHom := (τ : k' ≃+* k').toRingHom
      commutes' := fun n => by simp }
  have hφ_inj : Function.Injective φ := by
    intro τ₁ τ₂ h
    apply Subtype.ext
    ext x
    exact AlgHom.congr_fun h x
  -- Dedekind's lemma: `AlgHom.toLinearMap` is `k'`-linearly independent.
  have hli_all : LinearIndependent k' (AlgHom.toLinearMap : (k' →ₐ[ℕ] k') → (k' →ₗ[ℕ] k')) :=
    linearIndependent_algHom_toLinearMap ℕ k' k'
  have hli : LinearIndependent k' (fun τ : H => (φ τ).toLinearMap) :=
    hli_all.comp φ hφ_inj
  -- The linear combination `L := ∑ τ : H, ((d τ)⁻¹ : k') • (φ τ).toLinearMap` is nonzero.
  have hL_ne : (∑ τ : H, (((d τ)⁻¹ : k'ˣ) : k') • (φ τ).toLinearMap) ≠ 0 := by
    intro hzero
    rw [Fintype.linearIndependent_iff] at hli
    have h1 := hli (fun τ => (((d τ)⁻¹ : k'ˣ) : k')) hzero 1
    exact (d 1)⁻¹.ne_zero h1
  -- Hence there exists `x : k'` with `c₀ := ∑ τ : H, (d τ)⁻¹ * τ x ≠ 0`.
  have hx : ∃ x : k', (∑ τ : H, (((d τ)⁻¹ : k'ˣ) : k') * (τ : k' ≃+* k') x) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hL_ne
    ext x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    exact hall x
  obtain ⟨x, hc₀_ne⟩ := hx
  let c₀ : k' := ∑ τ : H, (((d τ)⁻¹ : k'ˣ) : k') * (τ : k' ≃+* k') x
  refine ⟨Units.mk0 c₀ hc₀_ne, fun σ => ?_⟩
  -- Compute `σ c₀ = d σ * c₀`.
  have hσc : (σ : k' ≃+* k') c₀ = (d σ : k') * c₀ := by
    dsimp only [c₀]
    rw [map_sum, Finset.mul_sum]
    -- Reindex the RHS sum by `τ ↦ σ * τ`.
    have hbij : ∑ τ : H, (d σ : k') * ((((d τ)⁻¹ : k'ˣ) : k') * (τ : k' ≃+* k') x) =
        ∑ τ : H, (d σ : k') * ((((d (σ * τ))⁻¹ : k'ˣ) : k') * ((σ * τ : H) : k' ≃+* k') x) := by
      refine (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ => rfl)).symm
    rw [hbij]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_mul]
    have hmul_x : (σ : k' ≃+* k') ((τ : k' ≃+* k') x) = ((σ * τ : H) : k' ≃+* k') x := rfl
    rw [hmul_x]
    -- Show `σ ((d τ)⁻¹) = d σ * (d (σ * τ))⁻¹`.
    have hinv : (σ : k' ≃+* k') (((d τ)⁻¹ : k'ˣ) : k') =
        (d σ : k') * (((d (σ * τ))⁻¹ : k'ˣ) : k') := by
      have hne1 : (σ : k' ≃+* k') (d τ : k') ≠ 0 :=
        (map_ne_zero (σ : k' ≃+* k')).mpr (d τ).ne_zero
      have hne2 : (d (σ * τ) : k') ≠ 0 := (d (σ * τ)).ne_zero
      have hcoc := hd σ τ
      have h1 : (σ : k' ≃+* k') (((d τ)⁻¹ : k'ˣ) : k') * (σ : k' ≃+* k') (d τ : k') = 1 := by
        rw [← map_mul]
        have : (((d τ)⁻¹ : k'ˣ) : k') * (d τ : k') = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [this, map_one]
      have h2 : (((d (σ * τ))⁻¹ : k'ˣ) : k') * (d (σ * τ) : k') = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc (σ : k' ≃+* k') (((d τ)⁻¹ : k'ˣ) : k')
          = (σ : k' ≃+* k') (((d τ)⁻¹ : k'ˣ) : k') *
              ((((d (σ * τ))⁻¹ : k'ˣ) : k') * (d (σ * τ) : k')) := by rw [h2, mul_one]
        _ = (σ : k' ≃+* k') (((d τ)⁻¹ : k'ˣ) : k') *
              ((((d (σ * τ))⁻¹ : k'ˣ) : k') * ((σ : k' ≃+* k') (d τ : k') * (d σ : k'))) := by
            rw [hcoc]
        _ = ((σ : k' ≃+* k') (((d τ)⁻¹ : k'ˣ) : k') * (σ : k' ≃+* k') (d τ : k')) *
              ((d σ : k') * (((d (σ * τ))⁻¹ : k'ˣ) : k')) := by ring
        _ = (d σ : k') * (((d (σ * τ))⁻¹ : k'ˣ) : k') := by rw [h1, one_mul]
    rw [hinv, mul_assoc]
  change ((d σ : k'ˣ) : k') = (σ : k' ≃+* k') c₀ / c₀
  rw [hσc, mul_div_cancel_right₀ _ hc₀_ne]

/-- **Hilbert's Theorem 90 for any finite Galois extension `k'/k`**
(exact v5 cocycle sign: `d (σ * τ) = σ (d τ) * d σ ⇒ ∃ c : k'ˣ, ∀ σ, d σ = σ c / c`). -/
theorem hilbert90_mul_cocycle {k k' : Type*} [Field k] [Field k'] [Algebra k k']
    [FiniteDimensional k k']
    (d : (k' ≃ₐ[k] k') → k'ˣ)
    (hd : ∀ σ τ : k' ≃ₐ[k] k', ((d (σ * τ) : k'ˣ) : k') = σ (d τ : k') * (d σ : k')) :
    ∃ c : k'ˣ, ∀ σ : k' ≃ₐ[k] k', ((d σ : k'ˣ) : k') = σ (c : k') / (c : k') := by
  let emb : (k' ≃ₐ[k] k') →* (k' ≃+* k') :=
    { toFun := fun σ => σ.toRingEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hemb_inj : Function.Injective emb := fun σ τ h => by
    ext x
    exact RingEquiv.congr_fun h x
  let H : Subgroup (k' ≃+* k') := emb.range
  let e : (k' ≃ₐ[k] k') ≃* H := MulEquiv.ofBijective (emb.rangeRestrict)
    ⟨fun σ τ h => hemb_inj (congrArg Subtype.val h), fun ⟨y, σ, hσ⟩ => ⟨σ, Subtype.ext hσ⟩⟩
  let _ : Fintype H := Fintype.ofEquiv (k' ≃ₐ[k] k') e.toEquiv
  let dH : H → k'ˣ := fun g => d (e.symm g)
  have hdH : ∀ g₁ g₂ : H, ((dH (g₁ * g₂) : k'ˣ) : k') = (g₁ : k' ≃+* k') (dH g₂ : k') * (dH g₁ : k') := by
    intro g₁ g₂
    dsimp only [dH]
    rw [map_mul]
    have hg₁ : ((g₁ : k' ≃+* k') : k' → k') = (e.symm g₁ : k' → k') := by
      have := congrArg Subtype.val (e.apply_symm_apply g₁)
      exact funext fun x => (RingEquiv.congr_fun this x).symm
    have h := hd (e.symm g₁) (e.symm g₂)
    simpa [hg₁] using h
  obtain ⟨c, hc⟩ := hilbert90_mul_cocycle_subgroup H dH hdH
  refine ⟨c, fun σ => ?_⟩
  have h := hc (e σ)
  dsimp only [dH] at h
  rw [e.symm_apply_apply] at h
  exact h

end Hilbert90

/-! ## Section 5.6: Residue Field Reduction, Inertia Characters, and Tame Uniformizer -/

section ResidueAndInertia

variable {p : ℕ} [Fact p.Prime]

/-- Valuation ring `𝒪_{K'} = {x : K' | ‖x‖ ≤ 1}` as a `ValuationSubring K'`. -/
def valRing (K' : Type*) [NormedField K'] [IsUltrametricDist K'] : ValuationSubring K' :=
  (nnNormValuation K').valuationSubring

theorem mem_valRing_iff {K' : Type*} [NormedField K'] [IsUltrametricDist K'] {x : K'} :
    x ∈ valRing K' ↔ ‖x‖ ≤ 1 := by
  change (nnNormValuation K') x ≤ 1 ↔ ‖x‖ ≤ 1
  change ‖x‖₊ ≤ 1 ↔ ‖x‖ ≤ 1
  exact_mod_cast Iff.rfl

/-- Residue field `k_{K'} = 𝒪_{K'} / 𝔪_{K'}`. -/
abbrev resField (K' : Type*) [NormedField K'] [IsUltrametricDist K'] : Type _ :=
  IsLocalRing.ResidueField (valRing K')

/-- Residue map `𝒪_{K'} →+* k_{K'}`. -/
def resMap (K' : Type*) [NormedField K'] [IsUltrametricDist K'] :
    valRing K' →+* resField K' :=
  IsLocalRing.residue (valRing K')

theorem resMap_eq_zero_iff {K' : Type*} [NormedField K'] [IsUltrametricDist K']
    (x : valRing K') : resMap K' x = 0 ↔ ‖(x : K')‖ < 1 := by
  rw [resMap, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  constructor
  · intro h
    by_contra hge
    push Not at hge
    have hle : ‖(x : K')‖ ≤ 1 := mem_valRing_iff.mp x.2
    have heq : ‖(x : K')‖ = 1 := le_antisymm hle hge
    have hx0 : (x : K') ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at heq
      norm_num at heq
    have hinv_mem : (x : K')⁻¹ ∈ valRing K' := by
      rw [mem_valRing_iff, norm_inv, heq, inv_one]
    apply h
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x : K')⁻¹, hinv_mem⟩, ?_⟩
    ext
    exact mul_inv_cancel₀ hx0
  · intro hlt hunit
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hunit
    have hmul : (x : K') * (y : K') = 1 := congrArg Subtype.val hy
    have h1 : (1 : ℝ) = ‖(x : K')‖ * ‖(y : K')‖ := by
      rw [← norm_mul, hmul, norm_one]
    have hyle : ‖(y : K')‖ ≤ 1 := mem_valRing_iff.mp y.2
    have hlt1 : ‖(x : K')‖ * ‖(y : K')‖ < 1 := by
      calc ‖(x : K')‖ * ‖(y : K')‖ ≤ ‖(x : K')‖ * 1 :=
            mul_le_mul_of_nonneg_left hyle (norm_nonneg _)
        _ = ‖(x : K')‖ := mul_one _
        _ < 1 := hlt
    linarith

theorem resMap_eq_iff {K' : Type*} [NormedField K'] [IsUltrametricDist K']
    (x y : valRing K') : resMap K' x = resMap K' y ↔ ‖(x : K') - (y : K')‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, resMap_eq_zero_iff]
  rfl

theorem resMap_surjective (K' : Type*) [NormedField K'] [IsUltrametricDist K'] :
    Function.Surjective (resMap K') :=
  IsLocalRing.residue_surjective

theorem resField_charP {K' : Type*} [NormedField K'] [CharP K' p] [IsUltrametricDist K'] :
    CharP (resField K') p := by
  have h1 : CharP (valRing K') p := by
    have hinj : Function.Injective (valRing K').subtype := Subtype.val_injective
    exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      apply hinj
      simp)
  exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    rw [← map_natCast (resMap K') p, CharP.cast_eq_zero (valRing K') p, map_zero])

/-- Package any `x : K'` with `‖x‖ ≤ 1` as an element of `valRing K'`. -/
def toValRing {K' : Type*} [NormedField K'] [IsUltrametricDist K']
    (x : K') (hx : ‖x‖ ≤ 1) : valRing K' :=
  ⟨x, mem_valRing_iff.mpr hx⟩

/-- Package any `x : K'` with `‖x‖ = 1` as a unit of `resField K'`. -/
def toResUnit {K' : Type*} [NormedField K'] [IsUltrametricDist K']
    (x : K') (hx : ‖x‖ = 1) : (resField K')ˣ :=
  Units.mk0 (resMap K' (toValRing x hx.le)) (by
    intro h0
    rw [resMap_eq_zero_iff] at h0
    change ‖x‖ < 1 at h0
    linarith)

@[simp]
theorem toResUnit_val {K' : Type*} [NormedField K'] [IsUltrametricDist K']
    (x : K') (hx : ‖x‖ = 1) :
    ((toResUnit x hx : (resField K')ˣ) : resField K') = resMap K' (toValRing x hx.le) := rfl

theorem toResUnit_mul {K' : Type*} [NormedField K'] [IsUltrametricDist K']
    {x y : K'} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    toResUnit (x * y) (by rw [norm_mul, hx, hy, mul_one]) = toResUnit x hx * toResUnit y hy := by
  apply Units.ext
  change resMap K' (toValRing (x * y) _) = resMap K' (toValRing x _) * resMap K' (toValRing y _)
  rw [← map_mul]
  rfl

theorem toResUnit_one {K' : Type*} [NormedField K'] [IsUltrametricDist K'] :
    toResUnit (1 : K') norm_one = 1 := by
  apply Units.ext
  change resMap K' (1 : valRing K') = 1
  exact map_one _

/-- Any isometric `K`-automorphism `σ : K' ≃ₐ[K] K'` restricts to an automorphism of `𝒪_{K'}`. -/
def valRingEquiv {K K' : Type*} [Field K] [NormedField K'] [Algebra K K'] [IsUltrametricDist K']
    (hiso : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖) (σ : K' ≃ₐ[K] K') :
    valRing K' ≃+* valRing K' where
  toFun x := ⟨σ x.1, mem_valRing_iff.mpr (by rw [hiso]; exact mem_valRing_iff.mp x.2)⟩
  invFun x := ⟨σ.symm x.1, mem_valRing_iff.mpr (by
    have h := hiso σ.symm x.1
    rw [h]
    exact mem_valRing_iff.mp x.2)⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (map_mul σ x.1 y.1)
  map_add' x y := Subtype.ext (map_add σ x.1 y.1)

/-- Reduction of an isometric `K`-automorphism `σ : K' ≃ₐ[K] K'` to an automorphism of `k_{K'}`. -/
def resEquiv {K K' : Type*} [Field K] [NormedField K'] [Algebra K K'] [IsUltrametricDist K']
    (hiso : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖) (σ : K' ≃ₐ[K] K') :
    resField K' ≃+* resField K' :=
  IsLocalRing.ResidueField.mapEquiv (valRingEquiv hiso σ)

theorem resEquiv_resMap {K K' : Type*} [Field K] [NormedField K'] [Algebra K K']
    [IsUltrametricDist K'] (hiso : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    (σ : K' ≃ₐ[K] K') (x : valRing K') :
    resEquiv hiso σ (resMap K' x) = resMap K' (valRingEquiv hiso σ x) := by
  have : IsLocalHom (valRingEquiv hiso σ).toRingHom :=
    ⟨fun a ha => by
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp ha
      refine isUnit_iff_exists_inv.mpr ⟨(valRingEquiv hiso σ).symm u, ?_⟩
      apply (valRingEquiv hiso σ).injective
      rw [map_mul, (valRingEquiv hiso σ).apply_symm_apply, map_one]
      exact hu⟩
  exact IsLocalRing.ResidueField.map_residue (valRingEquiv hiso σ).toRingHom x

/-- Group homomorphism `G →* (k_{K'} ≃+* k_{K'})`. -/
def resEquivHom {K K' : Type*} [Field K] [NormedField K'] [Algebra K K']
    [IsUltrametricDist K'] (hiso : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖) :
    (K' ≃ₐ[K] K') →* (resField K' ≃+* resField K') where
  toFun := resEquiv hiso
  map_one' := by
    ext z
    obtain ⟨x, rfl⟩ := resMap_surjective K' z
    rw [resEquiv_resMap]
    rfl
  map_mul' σ τ := by
    ext z
    obtain ⟨x, rfl⟩ := resMap_surjective K' z
    change resEquiv hiso (σ * τ) (resMap K' x) =
      resEquiv hiso σ (resEquiv hiso τ (resMap K' x))
    rw [resEquiv_resMap, resEquiv_resMap, resEquiv_resMap]
    rfl

theorem mem_ker_resEquivHom_iff {K K' : Type*} [Field K] [NormedField K'] [Algebra K K']
    [IsUltrametricDist K'] (hiso : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    (σ : K' ≃ₐ[K] K') :
    σ ∈ (resEquivHom hiso).ker ↔ ∀ x : K', ‖x‖ ≤ 1 → ‖σ x - x‖ < 1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h x hx
    have h1 : resEquiv hiso σ (resMap K' (toValRing x hx)) = resMap K' (toValRing x hx) := by
      change (resEquivHom hiso σ) (resMap K' (toValRing x hx)) = resMap K' (toValRing x hx)
      rw [h]
      rfl
    rw [resEquiv_resMap, resMap_eq_iff] at h1
    exact h1
  · intro h
    ext z
    obtain ⟨x, rfl⟩ := resMap_surjective K' z
    change resEquiv hiso σ (resMap K' x) = resMap K' x
    rw [resEquiv_resMap, resMap_eq_iff]
    exact h x.1 (mem_valRing_iff.mp x.2)

/-- **Pure group-theoretic lemma for tame inertia characters**:
Let `I` be a finite group, `k'` a field of characteristic `p`, and `ψ : I →* k'ˣ` a
homomorphism whose kernel is a `p`-group (`∀ σ ∈ ker ψ, ∃ k, σ^(p^k) = 1`).
Then EVERY homomorphism `χ : I →* k'ˣ` is a positive power of `ψ`:
`∃ m : ℕ, 1 ≤ m ∧ ∀ σ : I, χ σ = ψ σ ^ m`. -/
theorem exists_pos_pow_of_ker_pgroup {I : Type*} [Group I] [Finite I]
    {k' : Type*} [Field k'] [CharP k' p]
    (ψ χ : I →* k'ˣ)
    (hker : ∀ σ : I, ψ σ = 1 → ∃ k : ℕ, σ ^ (p ^ k) = 1) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ σ : I, χ σ = ψ σ ^ m := by
  -- Step 1: `ker ψ ≤ ker χ`, since `k'` has characteristic `p` so `x^(p^k) = 1 → x = 1`.
  have hker_le : ∀ σ : I, ψ σ = 1 → χ σ = 1 := by
    intro σ hψ
    obtain ⟨k, hk⟩ := hker σ hψ
    have hpow : ((χ σ : k'ˣ) : k') ^ (p ^ k) = 1 := by
      have : χ σ ^ (p ^ k) = 1 := by rw [← map_pow, hk, map_one]
      rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
    have hsub : (((χ σ : k'ˣ) : k') - 1) ^ (p ^ k) = 0 := by
      rw [sub_pow_char_pow, one_pow, hpow, sub_self]
    have heq1 : ((χ σ : k'ˣ) : k') = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
    exact Units.ext heq1
  -- Step 2: `H := ψ.range ≤ k'ˣ` is a finite subgroup of `k'ˣ`, hence cyclic!
  let H : Subgroup k'ˣ := ψ.range
  have : Finite H := Set.finite_range ψ
  let _ : Fintype H := Fintype.ofFinite H
  have : IsCyclic H := isCyclic_subgroup_units H
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  let d : ℕ := Fintype.card H
  have hd_pos : 0 < d := Fintype.card_pos
  -- Since `g ∈ H = ψ.range`, pick `σ₀ : I` with `ψ σ₀ = g.1`.
  obtain ⟨σ₀, hσ₀⟩ := g.2
  -- Step 3: `(χ σ₀)^d = 1` in `k'`.
  have hχσ₀_pow : ((χ σ₀ : k'ˣ) : k') ^ d = 1 := by
    have hg_pow : g ^ d = 1 := pow_card_eq_one
    have hψ_pow : ψ (σ₀ ^ d) = 1 := by
      rw [map_pow, hσ₀]
      exact congrArg Subtype.val hg_pow
    have hχ_pow : χ (σ₀ ^ d) = 1 := hker_le _ hψ_pow
    rw [map_pow] at hχ_pow
    rw [← Units.val_pow_eq_pow_val, hχ_pow, Units.val_one]
  -- Step 4: Every `h ∈ H` satisfies `(h : k')^d = 1`, giving `d` distinct roots of `X^d - 1`
  -- in `k'`, so `{x ∈ k' | x^d = 1} = {h : k' | h ∈ H}`, hence `χ σ₀ ∈ H`!
  let P : Polynomial k' := Polynomial.X ^ d - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : Polynomial k' => q.coeff d) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_one, ite_eq_left_iff.mpr (fun h => (h rfl).elim),
      ite_eq_right_iff.mpr (fun h => (hd_pos.ne' h).elim), sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hP_deg : P.natDegree = d := by
    dsimp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow d
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
      exact hd_pos
  let emb : H ↪ k' := ⟨fun h => (h.1 : k'), fun h₁ h₂ h => Subtype.ext (Units.ext h)⟩
  let S : Finset k' := Finset.univ.map emb
  have hS_card : S.card = d := by
    rw [Finset.card_map, Finset.card_univ]
  have hS_sub : ∀ x ∈ S, x ∈ P.roots := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨h, _, rfl⟩
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hh : h ^ d = 1 := pow_card_eq_one
    have hh' : ((h.1 : k'ˣ) : k') ^ d = 1 := by
      rw [← Units.val_pow_eq_pow_val]
      have h1 : h.1 ^ d = 1 := congrArg Subtype.val hh
      rw [h1, Units.val_one]
    change ((h.1 : k'ˣ) : k') ^ d - 1 = 0
    rw [hh', sub_self]
  -- If `χ σ₀ ∉ H`, then `insert (χ σ₀ : k') S` gives `d + 1` distinct roots of `P`, impossible!
  have hχσ₀_mem : χ σ₀ ∈ H := by
    by_contra hnot
    have hnotS : ((χ σ₀ : k'ˣ) : k') ∉ S := by
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨h, _, heq⟩
      have : h.1 = χ σ₀ := Units.ext heq
      exact hnot (this ▸ h.2)
    let S' : Finset k' := insert ((χ σ₀ : k'ˣ) : k') S
    have hS'_sub : S'.val ≤ P.roots := by
      rw [Multiset.le_iff_subset S'.nodup]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        simp [P, hχσ₀_pow]
      · exact hS_sub x hxS
    have hcard_le : S'.card ≤ P.natDegree :=
      (Multiset.card_le_card hS'_sub).trans (Polynomial.card_roots' P)
    rw [Finset.card_insert_of_notMem hnotS, hS_card, hP_deg] at hcard_le
    omega
  -- Step 5: Since `χ σ₀ ∈ H = ⟨g⟩`, `∃ k : ℤ, g ^ k = ⟨χ σ₀, hχσ₀_mem⟩`, so `∃ m : ℕ, 1 ≤ m ∧ g^m = ...`.
  obtain ⟨k, hk⟩ := hg ⟨χ σ₀, hχσ₀_mem⟩
  -- Convert `g ^ k` to a natural power `g ^ m` with `1 ≤ m` using `g ^ d = 1`.
  have hm_exists : ∃ m : ℕ, 1 ≤ m ∧ g ^ m = ⟨χ σ₀, hχσ₀_mem⟩ := by
    let r : ℕ := (k % (d : ℤ)).toNat
    have hr_mod : (r : ℤ) = k % (d : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hd_pos.ne'))
    have hgr : g ^ r = ⟨χ σ₀, hχσ₀_mem⟩ := by
      have hdiv : k = (d : ℤ) * (k / (d : ℤ)) + (r : ℤ) := by
        rw [hr_mod]
        exact (Int.mul_ediv_add_emod k (d : ℤ)).symm
      have hk' : g ^ k = ⟨χ σ₀, hχσ₀_mem⟩ := hk
      rw [← hk', hdiv, zpow_add, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow, one_mul,
        zpow_natCast]
    by_cases hr0 : r = 0
    · refine ⟨d, hd_pos, ?_⟩
      rw [pow_card_eq_one, ← pow_zero g, ← hr0, hgr]
    · exact ⟨r, Nat.pos_of_ne_zero hr0, hgr⟩
  obtain ⟨m, hm_pos, hgm⟩ := hm_exists
  refine ⟨m, hm_pos, fun σ => ?_⟩
  -- For any `σ : I`, `⟨ψ σ, ⟨σ, rfl⟩⟩ = g ^ t` for some `t : ℤ`, hence `ψ (σ * σ₀ ^ (-t)) = 1`.
  obtain ⟨t, ht⟩ := hg ⟨ψ σ, ⟨σ, rfl⟩⟩
  have hψ_triv : ψ (σ * σ₀ ^ (-t)) = 1 := by
    rw [map_mul, map_zpow, hσ₀]
    have ht' : (g.1 : k'ˣ) ^ t = ψ σ := congrArg Subtype.val ht
    rw [← ht', zpow_neg, mul_inv_cancel]
  have hχ_triv := hker_le _ hψ_triv
  rw [map_mul, map_zpow, zpow_neg, mul_inv_eq_one] at hχ_triv
  have hgm' : (g.1 : k'ˣ) ^ m = χ σ₀ := congrArg Subtype.val hgm
  have ht' : (g.1 : k'ˣ) ^ t = ψ σ := congrArg Subtype.val ht
  rw [hχ_triv, ← hgm', ← ht', ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

/-- **Tame uniformizer data for a finite Galois extension `K'/K`** of a complete perfect
ultrametric field `K` with uniformizer `t : K` (`‖t‖ = Real.exp (-1)`).
Captures the maximal tamely ramified uniformizer `π₁` of additive valuation `1 / e₀`
(`e₀ ≥ 1`, `p ∤ e₀`) whose inertia character `σ ↦ res(σ(π₁)/π₁)` has wild inertia
(`p`-group) as its kernel (`paper.tex` line 666). -/
structure TameUniformizer (p : ℕ) [Fact p.Prime] (K K' : Type*)
    [NormedField K] [NormedField K'] [Algebra K K'] [IsUltrametricDist K']
    (t : K) where
  e₀ : ℕ
  e₀_pos : 0 < e₀
  not_dvd_e₀ : ¬ p ∣ e₀
  π₁ : K'
  norm_π₁ : ‖π₁‖ = Real.exp (-(1 : ℝ) / (e₀ : ℝ))
  wild_inertia_pgroup :
    ∀ σ : K' ≃ₐ[K] K',
      (∀ x : K', ‖x‖ ≤ 1 → ‖σ x - x‖ < 1) →
      ‖σ π₁ / π₁ - 1‖ < 1 →
      ∃ k : ℕ, σ ^ (p ^ k) = 1

/-- Convenience lemma: if `π₁ ^ e₀ = ζ * algebraMap K K' t` with `‖ζ‖ = 1` and `‖t‖ = exp (-1)`,
then `‖π₁‖ = Real.exp (-1 / e₀)` automatically (`paper.tex` line 666). -/
theorem norm_eq_exp_neg_inv_of_pow_eq_unit_mul_t {K K' : Type*}
    [NormedField K] [NormedField K'] [Algebra K K']
    (hiso_alg : ∀ x : K, ‖algebraMap K K' x‖ = ‖x‖)
    {t : K} (ht : ‖t‖ = Real.exp (-1))
    {e₀ : ℕ} (he₀ : 0 < e₀) {π₁ ζ : K'} (hζ : ‖ζ‖ = 1)
    (hpow : π₁ ^ e₀ = ζ * algebraMap K K' t) :
    ‖π₁‖ = Real.exp (-(1 : ℝ) / (e₀ : ℝ)) := by
  have h1 : ‖π₁‖ ^ e₀ = (Real.exp (-(1 : ℝ) / (e₀ : ℝ))) ^ e₀ := by
    rw [← norm_pow, hpow, norm_mul, hζ, one_mul, hiso_alg, ht, ← Real.exp_nat_mul]
    congr 1
    have he₀_ne : (e₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he₀.ne'
    field_simp [he₀_ne]
  have hnn1 : 0 ≤ ‖π₁‖ := norm_nonneg _
  have hnn2 : 0 ≤ Real.exp (-(1 : ℝ) / (e₀ : ℝ)) := (Real.exp_pos _).le
  exact (pow_left_inj₀ hnn1 hnn2 he₀.ne').mp h1

/-- Trivial satisfiability constructor: when inertia is a `p`-group (e.g. unramified or wildly
ramified `K'/K`), `π₁ = algebraMap K K' t` with `e₀ = 1` is a `TameUniformizer`. -/
def TameUniformizer.of_wild_inertia {K K' : Type*}
    [NormedField K] [NormedField K'] [Algebra K K'] [IsUltrametricDist K']
    (hiso_alg : ∀ x : K, ‖algebraMap K K' x‖ = ‖x‖)
    {t : K} (ht : ‖t‖ = Real.exp (-1))
    (hwild : ∀ σ : K' ≃ₐ[K] K', (∀ x : K', ‖x‖ ≤ 1 → ‖σ x - x‖ < 1) →
      ∃ k : ℕ, σ ^ (p ^ k) = 1) :
    TameUniformizer p K K' t where
  e₀ := 1
  e₀_pos := Nat.one_pos
  not_dvd_e₀ := (Fact.out : p.Prime).not_dvd_one
  π₁ := algebraMap K K' t
  norm_π₁ := by rw [hiso_alg, ht]; simp
  wild_inertia_pgroup := fun σ hI _ => hwild σ hI

/-- **Shared Step 1 / Circle Theorem Cocycle Killer (`paper.tex` lines 666 & 701)**:
Given a family `u : (K' ≃ₐ[K] K') → K'` of units (`‖u σ‖ = 1`) whose reduction mod `𝔪_{K'}`
is a 1-cocycle (`‖u (σ * τ) - σ (u τ) * u σ‖ < 1`), and any target bound `δ > 0`:
1. There exists `α ∈ K'` with `0 < addVal α < δ` (specifically `addVal α = m / (e₀ * p^N) ∈ ℚ`)
   such that `σ ↦ res(u σ) * res(α / σ α)` is trivial on inertia `I`.
2. Consequently, by Hilbert's Theorem 90 (`hilbert90_mul_cocycle_subgroup`), there exists
   `c ∈ K'` with `‖c‖ = 1` such that `a := α * c` satisfies:
   - `a ≠ 0`, `0 < addVal a < δ`, and `∃ q : ℚ, addVal a = (q : ℝ)` (specifically `a` has
     rational valuation in `ℚ Γ_K`),
   - `∀ σ : K' ≃ₐ[K] K', ‖u σ * (a / σ a) - 1‖ < 1`! -/
theorem exists_cocycle_killer_with_alpha {K K' : Type*}
    [NormedField K] [CharP K p] [PerfectField K] [IsUltrametricDist K]
    [NormedField K'] [CharP K' p] [Algebra K K'] [FiniteDimensional K K'] [IsUltrametricDist K']
    (hiso_alg : ∀ x : K, ‖algebraMap K K' x‖ = ‖x‖)
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    {t : K} (ht : ‖t‖ = Real.exp (-1))
    (TU : TameUniformizer p K K' t)
    (u : (K' ≃ₐ[K] K') → K')
    (hu_norm : ∀ σ, ‖u σ‖ = 1)
    (hu_cocyc : ∀ σ τ, ‖u (σ * τ) - σ (u τ) * u σ‖ < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ α : K', α ≠ 0 ∧ 0 < addVal α ∧ addVal α < δ ∧ (∃ q : ℚ, addVal α = (q : ℝ)) ∧
      (∀ σ : K' ≃ₐ[K] K', (∀ x : K', ‖x‖ ≤ 1 → ‖σ x - x‖ < 1) →
        ‖u σ * (α / σ α) - 1‖ < 1) := by
  have : CharP (resField K') p := resField_charP (p := p)
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hπ₁_ne : TU.π₁ ≠ 0 := by
    intro h0
    have := TU.norm_π₁
    rw [h0, norm_zero] at this
    exact (Real.exp_pos _).ne this
  let I : Subgroup (K' ≃ₐ[K] K') := (resEquivHom hiso_G).ker
  -- Define inertia characters `ψ, χ : I →* (resField K')ˣ`.
  have hπ₁_quot_norm : ∀ σ : K' ≃ₐ[K] K', ‖σ TU.π₁ / TU.π₁‖ = 1 := fun σ => by
    rw [norm_div, hiso_G, div_self (norm_ne_zero_iff.mpr hπ₁_ne)]
  let ψ : I →* (resField K')ˣ :=
    { toFun := fun σ => toResUnit (σ.1 TU.π₁ / TU.π₁) (hπ₁_quot_norm σ.1)
      map_one' := by
        apply Units.ext
        change resMap K' (toValRing (TU.π₁ / TU.π₁) _) = 1
        simp only [div_self hπ₁_ne]
        exact map_one _
      map_mul' := fun σ τ => by
        apply Units.ext
        change resMap K' (toValRing ((σ.1 (τ.1 TU.π₁)) / TU.π₁) _) =
          resMap K' (toValRing (σ.1 TU.π₁ / TU.π₁) _) *
          resMap K' (toValRing (τ.1 TU.π₁ / TU.π₁) _)
        -- `σ(τ π₁) / π₁ = σ(τ π₁ / π₁) * (σ π₁ / π₁)` and `σ ∈ I` acts trivially on `resField K'`.
        have hrel : σ.1 (τ.1 TU.π₁) / TU.π₁ =
            σ.1 (τ.1 TU.π₁ / TU.π₁) * (σ.1 TU.π₁ / TU.π₁) := by
          rw [map_div₀]
          have hσπ : σ.1 TU.π₁ ≠ 0 := (map_ne_zero σ.1).mpr hπ₁_ne
          field_simp [hπ₁_ne, hσπ]
        have htriv : resMap K' (toValRing (σ.1 (τ.1 TU.π₁ / TU.π₁))
            (by rw [hiso_G, hπ₁_quot_norm])) =
            resMap K' (toValRing (τ.1 TU.π₁ / TU.π₁) (hπ₁_quot_norm τ.1).le) := by
          rw [resMap_eq_iff]
          exact (mem_ker_resEquivHom_iff hiso_G σ.1).mp σ.2 _ (hπ₁_quot_norm τ.1).le
        have hprod : toValRing (σ.1 (τ.1 TU.π₁) / TU.π₁) (hπ₁_quot_norm (σ.1 * τ.1)).le =
            toValRing (σ.1 (τ.1 TU.π₁ / TU.π₁)) (by rw [hiso_G, hπ₁_quot_norm]) *
            toValRing (σ.1 TU.π₁ / TU.π₁) (hπ₁_quot_norm σ.1).le :=
          Subtype.ext hrel
        rw [hprod, map_mul, htriv, mul_comm] }
  let χ : I →* (resField K')ˣ :=
    { toFun := fun σ => toResUnit (u σ.1) (hu_norm σ.1)
      map_one' := by
        apply Units.ext
        have h11 := hu_cocyc 1 1
        simp only [mul_one, AlgEquiv.one_apply] at h11
        have hsub : ‖u 1 * (1 - u 1)‖ < 1 := by
          have : u 1 * (1 - u 1) = u 1 - u 1 * u 1 := by ring
          rw [this]
          exact h11
        rw [norm_mul, hu_norm 1, one_mul, norm_sub_rev] at hsub
        change resMap K' (toValRing (u 1) _) = resMap K' (1 : valRing K')
        rw [resMap_eq_iff]
        exact hsub
      map_mul' := fun σ τ => by
        apply Units.ext
        change resMap K' (toValRing (u (σ.1 * τ.1)) _) =
          resMap K' (toValRing (u σ.1) _) * resMap K' (toValRing (u τ.1) _)
        have h1 : resMap K' (toValRing (u (σ.1 * τ.1)) (hu_norm _).le) =
            resMap K' (toValRing (σ.1 (u τ.1) * u σ.1)
              (by rw [norm_mul, hiso_G, hu_norm, hu_norm, mul_one])) := by
          rw [resMap_eq_iff]
          exact hu_cocyc σ.1 τ.1
        have h2 : resMap K' (toValRing (σ.1 (u τ.1)) (by rw [hiso_G, hu_norm])) =
            resMap K' (toValRing (u τ.1) (hu_norm τ.1).le) := by
          rw [resMap_eq_iff]
          exact (mem_ker_resEquivHom_iff hiso_G σ.1).mp σ.2 _ (hu_norm τ.1).le
        have hprod : toValRing (σ.1 (u τ.1) * u σ.1)
            (by rw [norm_mul, hiso_G, hu_norm, hu_norm, mul_one]) =
            toValRing (σ.1 (u τ.1)) (by rw [hiso_G, hu_norm]) *
            toValRing (u σ.1) (hu_norm σ.1).le := Subtype.ext rfl
        rw [h1, hprod, map_mul, h2, mul_comm] }
  -- Apply `exists_pos_pow_of_ker_pgroup`!
  have hker_pgroup : ∀ σ : I, ψ σ = 1 → ∃ k : ℕ, σ ^ (p ^ k) = 1 := by
    intro σ hψ1
    have hlt : ‖σ.1 TU.π₁ / TU.π₁ - 1‖ < 1 := by
      have hv := congrArg Units.val hψ1
      change resMap K' (toValRing (σ.1 TU.π₁ / TU.π₁) _) = resMap K' (1 : valRing K') at hv
      exact (resMap_eq_iff _ _).mp hv
    obtain ⟨k, hk⟩ := TU.wild_inertia_pgroup σ.1 ((mem_ker_resEquivHom_iff hiso_G σ.1).mp σ.2) hlt
    exact ⟨k, Subtype.ext hk⟩
  obtain ⟨m, hm_pos, hχ_eq⟩ := exists_pos_pow_of_ker_pgroup (p := p) ψ χ hker_pgroup
  -- Choose `N ≥ 1` with `p^N ≡ 1 [MOD e₀]` and `m / (e₀ * p^N) < δ`.
  have hcop : Nat.Coprime p TU.e₀ :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr TU.not_dvd_e₀
  let φe := Nat.totient TU.e₀
  have hφe_pos : 0 < φe := Nat.totient_pos.mpr TU.e₀_pos
  have hpe_mod : p ^ φe ≡ 1 [MOD TU.e₀] := Nat.ModEq.pow_totient hcop
  -- Choose `r ≥ 1` large enough that `(m : ℝ) / ((TU.e₀ : ℝ) * (p : ℝ)^(r * φe)) < δ`.
  obtain ⟨r, hr_gt⟩ := exists_nat_gt ((m : ℝ) / ((TU.e₀ : ℝ) * δ))
  let R : ℕ := max r 1
  let N : ℕ := R * φe
  have hN_pos : 0 < N := Nat.mul_pos (le_max_right r 1) hφe_pos
  have hpN_mod : p ^ N ≡ 1 [MOD TU.e₀] := by
    dsimp only [N]
    rw [mul_comm, pow_mul]
    simpa [one_pow] using hpe_mod.pow R
  have hpN_ge1 : 1 ≤ p ^ N := Nat.one_le_pow N p hp_pos
  have hdvd : TU.e₀ ∣ p ^ N - 1 := by
    rw [Nat.ModEq] at hpN_mod
    have hsub : (p ^ N - 1) % TU.e₀ = 0 := by
      have hdiv_mod := Nat.div_add_mod (p ^ N) TU.e₀
      by_cases he1 : TU.e₀ = 1
      · simp [he1, Nat.mod_one]
      · have h1mod : 1 % TU.e₀ = 1 := Nat.mod_eq_of_lt (by have := TU.e₀_pos; omega)
        rw [h1mod] at hpN_mod
        have hdecomp : p ^ N - 1 = TU.e₀ * (p ^ N / TU.e₀) := by omega
        rw [hdecomp, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hsub
  let qN : ℕ := (p ^ N - 1) / TU.e₀
  have hqN_mul : TU.e₀ * qN = p ^ N - 1 := Nat.mul_div_cancel' hdvd
  -- Construct `x_N = t ^ ((p^N - 1)/(e₀ p^N)) ∈ K` via `N`-fold inverse Frobenius on `t ^ qN`.
  let invFrob : K ≃+* K := (frobeniusEquiv K p).symm
  let xN : K := invFrob^[N] (t ^ qN)
  have hxN_pow : xN ^ (p ^ N) = t ^ qN := by
    have hiter : ∀ k : ℕ, ∀ y : K, (invFrob^[k] y) ^ (p ^ k) = y := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply', pow_succ', pow_mul]
        have hstep : (invFrob (invFrob^[k] y)) ^ p = invFrob^[k] y := by
          change frobeniusEquiv K p (invFrob (invFrob^[k] y)) = invFrob^[k] y
          exact (frobeniusEquiv K p).apply_symm_apply _
        rw [hstep, ih y]
    exact hiter N (t ^ qN)
  have hxN_norm : ‖xN‖ = Real.exp (-((qN : ℝ) / ((p : ℝ) ^ N))) := by
    have hpow_eq : ‖xN‖ ^ (p ^ N) = (Real.exp (-((qN : ℝ) / ((p : ℝ) ^ N)))) ^ (p ^ N) := by
      rw [← norm_pow, hxN_pow, norm_pow, ht, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      have hpN_ne : ((p : ℝ) ^ N) ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hp_pos.ne')
      push_cast
      field_simp [hpN_ne]
    exact (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le (pow_ne_zero N hp_pos.ne')).mp hpow_eq
  have hxN_ne : xN ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hxN_norm
    exact (Real.exp_pos _).ne hxN_norm
  -- Construct `α_N = π₁ * (algebraMap K K' x_N)⁻¹` and `α = α_N ^ m`.
  let αN : K' := TU.π₁ * (algebraMap K K' xN)⁻¹
  have hαN_norm : ‖αN‖ = Real.exp (-(1 : ℝ) / ((TU.e₀ : ℝ) * (p : ℝ) ^ N)) := by
    dsimp only [αN]
    rw [norm_mul, norm_inv, hiso_alg, TU.norm_π₁, hxN_norm, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    have he₀_ne : (TU.e₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr TU.e₀_pos.ne'
    have hpN_ne : (p : ℝ) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hp_pos.ne')
    have hqN_cast : (TU.e₀ : ℝ) * (qN : ℝ) = (p : ℝ) ^ N - 1 := by
      have h1 : ((TU.e₀ * qN : ℕ) : ℝ) = ((p ^ N - 1 : ℕ) : ℝ) := by exact_mod_cast hqN_mul
      rw [Nat.cast_mul, Nat.cast_sub hpN_ge1, Nat.cast_pow, Nat.cast_one] at h1
      exact h1
    field_simp [he₀_ne, hpN_ne]
    linarith
  have hαN_ne : αN ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hαN_norm
    exact (Real.exp_pos _).ne hαN_norm
  let α : K' := αN ^ m
  have hα_ne : α ≠ 0 := pow_ne_zero m hαN_ne
  have hα_norm : ‖α‖ = Real.exp (-((m : ℝ) / ((TU.e₀ : ℝ) * (p : ℝ) ^ N))) := by
    dsimp only [α]
    rw [norm_pow, hαN_norm, ← Real.exp_nat_mul]
    congr 1
    ring
  have hα_val : addVal α = (m : ℝ) / ((TU.e₀ : ℝ) * (p : ℝ) ^ N) :=
    ((norm_eq_exp_neg_iff _).mp hα_norm).2
  have hm_pos' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have he₀_pos' : (0 : ℝ) < (TU.e₀ : ℝ) := Nat.cast_pos.mpr TU.e₀_pos
  have hp_pos' : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hα_val_pos : 0 < addVal α := by
    rw [hα_val]
    positivity
  have hα_val_lt : addVal α < δ := by
    rw [hα_val]
    have hpN_gt : (r : ℝ) < (p : ℝ) ^ N := by
      have h1 : R ≤ N := Nat.le_mul_of_pos_right R hφe_pos
      have h2 : r ≤ R := le_max_left r 1
      have h3 : N < p ^ N := Nat.lt_pow_self hp_gt1
      have h4 : r < p ^ N := lt_of_le_of_lt (h2.trans h1) h3
      exact_mod_cast h4
    have hden_pos : 0 < (TU.e₀ : ℝ) * (p : ℝ) ^ N := by positivity
    rw [div_lt_iff₀ hden_pos]
    have h1 : (m : ℝ) < (r : ℝ) * ((TU.e₀ : ℝ) * δ) :=
      (div_lt_iff₀ (by positivity)).mp hr_gt
    have h2 : (r : ℝ) * ((TU.e₀ : ℝ) * δ) < (p : ℝ) ^ N * ((TU.e₀ : ℝ) * δ) :=
      mul_lt_mul_of_pos_right hpN_gt (by positivity)
    linarith
  have hα_val_rat : ∃ q : ℚ, addVal α = (q : ℝ) := by
    refine ⟨(m : ℚ) / ((TU.e₀ : ℚ) * (p : ℚ) ^ N), ?_⟩
    rw [hα_val]
    push_cast
    rfl
  refine ⟨α, hα_ne, hα_val_pos, hα_val_lt, hα_val_rat, fun σ hσI => ?_⟩
  -- For `σ ∈ I`, `σ α / α = (σ π₁ / π₁)^m`, so `res(u σ * (α / σ α)) = χ σ * (ψ σ)⁻¹^m = 1`!
  have hσαN : σ αN / αN = σ TU.π₁ / TU.π₁ := by
    dsimp only [αN]
    rw [map_mul, map_inv₀, AlgEquiv.commutes]
    have hax_ne : algebraMap K K' xN ≠ 0 := (map_ne_zero (algebraMap K K')).mpr hxN_ne
    field_simp [hπ₁_ne, hax_ne]
  have hσα : σ α / α = (σ TU.π₁ / TU.π₁) ^ m := by
    dsimp only [α]
    rw [map_pow, ← div_pow, hσαN]
  have hσ_mem : σ ∈ I := (mem_ker_resEquivHom_iff hiso_G σ).mpr hσI
  have hχψ := hχ_eq ⟨σ, hσ_mem⟩
  have h1 : toResUnit (u σ) (hu_norm σ) =
      (toResUnit (σ TU.π₁ / TU.π₁) (hπ₁_quot_norm σ)) ^ m := hχψ
  have hpow_res : toResUnit (σ α / α) (by rw [norm_div, hiso_G, div_self (norm_ne_zero_iff.mpr hα_ne)]) =
      (toResUnit (σ TU.π₁ / TU.π₁) (hπ₁_quot_norm σ)) ^ m := by
    apply Units.ext
    change resMap K' (toValRing (σ α / α) _) =
      (resMap K' (toValRing (σ TU.π₁ / TU.π₁) _)) ^ m
    rw [← map_pow]
    congr 1
    apply Subtype.ext
    simpa [toValRing] using hσα
  have heq_res : toResUnit (u σ) (hu_norm σ) =
      toResUnit (σ α / α) (by rw [norm_div, hiso_G, div_self (norm_ne_zero_iff.mpr hα_ne)]) :=
    h1.trans hpow_res.symm
  -- Multiply by `toResUnit (α / σ α)` to get `1`!
  have hα_norm_q : ‖σ α / α‖ = 1 := by
    rw [norm_div, hiso_G, div_self (norm_ne_zero_iff.mpr hα_ne)]
  have hα_inv_norm : ‖α / σ α‖ = 1 := by
    rw [norm_div, hiso_G, div_self (norm_ne_zero_iff.mpr hα_ne)]
  have hprod_one : toResUnit (u σ * (α / σ α))
      (by rw [norm_mul, hu_norm, hα_inv_norm, mul_one]) = 1 := by
    rw [toResUnit_mul (hu_norm σ) hα_inv_norm, heq_res, ← toResUnit_mul hα_norm_q hα_inv_norm]
    have hmul1 : (σ α / α) * (α / σ α) = 1 := by
      have hσα_ne : σ α ≠ 0 := (map_ne_zero σ).mpr hα_ne
      field_simp [hα_ne, hσα_ne]
    apply Units.ext
    change resMap K' (toValRing ((σ α / α) * (α / σ α)) _) = 1
    simp only [hmul1]
    exact map_one _
  have hv := congrArg Units.val hprod_one
  change resMap K' (toValRing (u σ * (α / σ α)) _) = resMap K' (1 : valRing K') at hv
  exact (resMap_eq_iff _ _).mp hv

/-- **Full Hilbert 90 + Tame Inertia Cocycle Trivialization (`paper.tex` lines 666 & 701)**:
Given `u : G → K'` with `‖u σ‖ = 1` and `‖u (σ * τ) - σ (u τ) * u σ‖ < 1`, and ANY `α ∈ K'^\times`
such that `σ ↦ u σ * (α / σ α)` is trivial mod `𝔪_{K'}` on inertia `I`, there exists
`c ∈ K'` with `‖c‖ = 1` such that `∀ σ : G, ‖u σ * ((α * c) / σ (α * c)) - 1‖ < 1`
(equivalently, `res(u σ * (α / σ α)) = res(σ c / c)` — **exact v5 sign**!). -/
theorem exists_unit_hilbert90_of_inertia_trivial {K K' : Type*}
    [Field K] [NormedField K'] [Algebra K K'] [FiniteDimensional K K'] [IsUltrametricDist K']
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    (u : (K' ≃ₐ[K] K') → K')
    (hu_norm : ∀ σ, ‖u σ‖ = 1)
    (hu_cocyc : ∀ σ τ, ‖u (σ * τ) - σ (u τ) * u σ‖ < 1)
    {α : K'} (hα_ne : α ≠ 0)
    (hI_triv : ∀ σ : K' ≃ₐ[K] K', (∀ x : K', ‖x‖ ≤ 1 → ‖σ x - x‖ < 1) →
      ‖u σ * (α / σ α) - 1‖ < 1) :
    ∃ c : K', ‖c‖ = 1 ∧ ∀ σ : K' ≃ₐ[K] K', ‖u σ * ((α * c) / σ (α * c)) - 1‖ < 1 := by
  have hαq_norm : ∀ σ : K' ≃ₐ[K] K', ‖α / σ α‖ = 1 := fun σ => by
    rw [norm_div, hiso_G, div_self (norm_ne_zero_iff.mpr hα_ne)]
  have hd_norm : ∀ σ : K' ≃ₐ[K] K', ‖u σ * (α / σ α)‖ = 1 := fun σ => by
    rw [norm_mul, hu_norm, hαq_norm, mul_one]
  let d₀ : (K' ≃ₐ[K] K') → (resField K')ˣ :=
    fun σ => toResUnit (u σ * (α / σ α)) (hd_norm σ)
  -- `d₀` satisfies the 1-cocycle law `d₀ (σ * τ) = (resEquiv σ) (d₀ τ) * d₀ σ`.
  have hd₀_cocyc : ∀ σ τ : K' ≃ₐ[K] K',
      (d₀ (σ * τ) : resField K') = resEquiv hiso_G σ (d₀ τ : resField K') * (d₀ σ : resField K') := by
    intro σ τ
    change resMap K' (toValRing (u (σ * τ) * (α / (σ * τ) α)) _) =
      resEquiv hiso_G σ (resMap K' (toValRing (u τ * (α / τ α)) _)) *
      resMap K' (toValRing (u σ * (α / σ α)) _)
    rw [resEquiv_resMap, ← map_mul, resMap_eq_iff]
    -- Show `‖u (σ * τ) * (α / σ (τ α)) - σ (u τ * (α / τ α)) * (u σ * (α / σ α))‖ < 1`.
    have hσα_ne : σ α ≠ 0 := (map_ne_zero σ).mpr hα_ne
    have hστα_ne : σ (τ α) ≠ 0 := (map_ne_zero σ).mpr ((map_ne_zero τ).mpr hα_ne)
    have hrew : u (σ * τ) * (α / (σ * τ) α) -
        σ (u τ * (α / τ α)) * (u σ * (α / σ α)) =
        (u (σ * τ) - σ (u τ) * u σ) * (α / σ (τ α)) := by
      rw [AlgEquiv.mul_apply, map_mul, map_div₀]
      field_simp [hα_ne, hσα_ne, hστα_ne]
    change ‖u (σ * τ) * (α / (σ * τ) α) - σ (u τ * (α / τ α)) * (u σ * (α / σ α))‖ < 1
    rw [hrew, norm_mul]
    have hq : ‖α / σ (τ α)‖ = 1 := by
      rw [norm_div, hiso_G, hiso_G, div_self (norm_ne_zero_iff.mpr hα_ne)]
    rw [hq, mul_one]
    exact hu_cocyc σ τ
  -- `d₀` is trivial on `ker (resEquivHom hiso_G)`.
  have hd₀_ker : ∀ σ : K' ≃ₐ[K] K', σ ∈ (resEquivHom hiso_G).ker → d₀ σ = 1 := by
    intro σ hσ
    apply Units.ext
    change resMap K' (toValRing (u σ * (α / σ α)) _) = resMap K' (1 : valRing K')
    rw [resMap_eq_iff]
    exact hI_triv σ ((mem_ker_resEquivHom_iff hiso_G σ).mp hσ)
  -- Hence `d₀` is constant on fibers of `resEquivHom hiso_G`!
  have hd₀_fiber : ∀ σ₁ σ₂ : K' ≃ₐ[K] K',
      resEquivHom hiso_G σ₁ = resEquivHom hiso_G σ₂ → d₀ σ₁ = d₀ σ₂ := by
    intro σ₁ σ₂ heq
    have hmem : σ₁⁻¹ * σ₂ ∈ (resEquivHom hiso_G).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
    have htriv : d₀ (σ₁⁻¹ * σ₂) = 1 := hd₀_ker _ hmem
    have h := hd₀_cocyc σ₁ (σ₁⁻¹ * σ₂)
    rw [mul_inv_cancel_left, htriv, Units.val_one, map_one, one_mul] at h
    exact (Units.ext h).symm
  -- Descend `d₀` to the finite subgroup `H := (resEquivHom hiso_G).range ≤ (resField K' ≃+* resField K')`.
  let H : Subgroup (resField K' ≃+* resField K') := (resEquivHom hiso_G).range
  have : Finite H := Set.finite_range (resEquivHom hiso_G)
  let _ : Fintype H := Fintype.ofFinite H
  let dH : H → (resField K')ˣ := fun g => d₀ (Classical.choose g.2)
  have hdH_apply : ∀ σ : K' ≃ₐ[K] K',
      dH ⟨resEquivHom hiso_G σ, ⟨σ, rfl⟩⟩ = d₀ σ := fun σ =>
    hd₀_fiber _ _ (Classical.choose_spec (⟨σ, rfl⟩ : resEquivHom hiso_G σ ∈ H))
  have hdH_cocyc : ∀ g₁ g₂ : H,
      ((dH (g₁ * g₂) : (resField K')ˣ) : resField K') =
        (g₁ : resField K' ≃+* resField K') (dH g₂ : resField K') * (dH g₁ : resField K') := by
    intro g₁ g₂
    obtain ⟨σ₁, hσ₁⟩ := g₁.2
    obtain ⟨σ₂, hσ₂⟩ := g₂.2
    have hg₁ : g₁ = ⟨resEquivHom hiso_G σ₁, ⟨σ₁, rfl⟩⟩ := Subtype.ext hσ₁.symm
    have hg₂ : g₂ = ⟨resEquivHom hiso_G σ₂, ⟨σ₂, rfl⟩⟩ := Subtype.ext hσ₂.symm
    have hg₁₂ : g₁ * g₂ = ⟨resEquivHom hiso_G (σ₁ * σ₂), ⟨σ₁ * σ₂, rfl⟩⟩ := by
      apply Subtype.ext
      change (g₁ : resField K' ≃+* resField K') * g₂ = resEquivHom hiso_G (σ₁ * σ₂)
      rw [← hσ₁, ← hσ₂, map_mul]
    rw [hg₁₂, hdH_apply, hg₁, hg₂, hdH_apply, hdH_apply]
    exact hd₀_cocyc σ₁ σ₂
  -- Apply Hilbert's Theorem 90 to `(H, dH)`!
  obtain ⟨cBar, hcBar⟩ := hilbert90_mul_cocycle_subgroup H dH hdH_cocyc
  -- Lift `cBar ∈ (resField K')ˣ` to `c ∈ valRing K'` with `‖c‖ = 1`.
  obtain ⟨c_val, hc_res⟩ := resMap_surjective K' (cBar : resField K')
  have hc_norm : ‖(c_val : K')‖ = 1 := by
    have hle : ‖(c_val : K')‖ ≤ 1 := mem_valRing_iff.mp c_val.2
    have hnotlt : ¬ ‖(c_val : K')‖ < 1 := by
      intro hlt
      have h0 := (resMap_eq_zero_iff c_val).mpr hlt
      rw [hc_res] at h0
      exact cBar.ne_zero h0
    exact le_antisymm hle (not_lt.mp hnotlt)
  refine ⟨(c_val : K'), hc_norm, fun σ => ?_⟩
  have hσc_eq : (d₀ σ : resField K') = resEquiv hiso_G σ (cBar : resField K') / (cBar : resField K') := by
    have h := hcBar ⟨resEquivHom hiso_G σ, ⟨σ, rfl⟩⟩
    rw [hdH_apply] at h
    exact h
  have hc_ne : (c_val : K') ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; norm_num)
  have hσc_ne : σ (c_val : K') ≠ 0 := (map_ne_zero σ).mpr hc_ne
  have hσα_ne : σ α ≠ 0 := (map_ne_zero σ).mpr hα_ne
  have hfactor : u σ * ((α * (c_val : K')) / σ (α * (c_val : K'))) =
      (u σ * (α / σ α)) * ((c_val : K') / σ (c_val : K')) := by
    rw [map_mul]
    field_simp [hα_ne, hc_ne, hσα_ne, hσc_ne]
  rw [hfactor]
  have hcq_norm : ‖(c_val : K') / σ (c_val : K')‖ = 1 := by
    rw [norm_div, hiso_G, hc_norm, div_one]
  -- Compute `resMap` of the product and show it equals `1`!
  have hres_one : resMap K' (toValRing ((u σ * (α / σ α)) * ((c_val : K') / σ (c_val : K')))
      (by rw [norm_mul, hd_norm, hcq_norm, mul_one])) = resMap K' (1 : valRing K') := by
    have hprod : toValRing ((u σ * (α / σ α)) * ((c_val : K') / σ (c_val : K')))
        (by rw [norm_mul, hd_norm, hcq_norm, mul_one]) =
        toValRing (u σ * (α / σ α)) (hd_norm σ).le *
        toValRing ((c_val : K') / σ (c_val : K')) hcq_norm.le := Subtype.ext rfl
    rw [hprod, map_mul, map_one]
    change (d₀ σ : resField K') * resMap K' (toValRing ((c_val : K') / σ (c_val : K')) hcq_norm.le) = 1
    rw [hσc_eq]
    have hinv_res : resMap K' (toValRing ((c_val : K') / σ (c_val : K')) hcq_norm.le) =
        (cBar : resField K') / resEquiv hiso_G σ (cBar : resField K') := by
      have hσc_res : resMap K' (valRingEquiv hiso_G σ c_val) =
          resEquiv hiso_G σ (cBar : resField K') := by
        rw [← hc_res, resEquiv_resMap]
      have hσc_bar_ne : resEquiv hiso_G σ (cBar : resField K') ≠ 0 :=
        (map_ne_zero (resEquiv hiso_G σ)).mpr cBar.ne_zero
      rw [eq_div_iff hσc_bar_ne, ← hσc_res, ← map_mul]
      have hmul_eq : toValRing ((c_val : K') / σ (c_val : K')) hcq_norm.le *
          valRingEquiv hiso_G σ c_val = c_val := by
        apply Subtype.ext
        change ((c_val : K') / σ (c_val : K')) * σ (c_val : K') = (c_val : K')
        exact div_mul_cancel₀ _ hσc_ne
      rw [hmul_eq, hc_res]
    rw [hinv_res]
    have hσc_bar_ne : resEquiv hiso_G σ (cBar : resField K') ≠ 0 :=
      (map_ne_zero (resEquiv hiso_G σ)).mpr cBar.ne_zero
    field_simp [cBar.ne_zero, hσc_bar_ne]
  exact (resMap_eq_iff _ _).mp hres_one

end ResidueAndInertia

/-! ## Section 5.7: Open Discs with Semilinear `G`-Action and Step 1 Linear Normalization -/

section SemilinearDiscAndStep1

variable {p : ℕ} [Fact p.Prime]

/-- Evaluate an integral power series `F : ℕ → K'` (`∀ n, ‖F n‖ ≤ 1`) at `z : K'`. -/
def evalUnitDisc {K' : Type*} [NormedField K'] (F : ℕ → K') (z : K') : K' :=
  ∑' n : ℕ, F n * z ^ n

/-- Apply `σ : K' ≃ₐ[K] K'` to the coefficients of a power series `F : ℕ → K'`. -/
def mapSeriesCoeff {K K' : Type*} [Field K] [Field K'] [Algebra K K']
    (σ : K' ≃ₐ[K] K') (F : ℕ → K') : ℕ → K' :=
  fun n => σ (F n)

theorem summable_evalUnitDisc {K' : Type*} [NormedField K'] [CompleteSpace K']
    [IsUltrametricDist K'] {F : ℕ → K'} (hF : ∀ n, ‖F n‖ ≤ 1) {z : K'} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => F n * z ^ n) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz)
  rw [norm_mul, norm_pow]
  calc ‖F n‖ * ‖z‖ ^ n ≤ 1 * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right (hF n) (pow_nonneg (norm_nonneg z) n)
    _ = ‖z‖ ^ n := one_mul _

theorem norm_evalUnitDisc_le {K' : Type*} [NormedField K'] [CompleteSpace K']
    [IsUltrametricDist K'] {F : ℕ → K'} (hF : ∀ n, ‖F n‖ ≤ 1) {z : K'} (hz : ‖z‖ < 1) :
    ‖evalUnitDisc F z‖ ≤ max ‖F 0‖ ‖z‖ := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n => ?_
  rcases n with _ | n
  · simp
  · rw [norm_mul, norm_pow]
    calc ‖F (n + 1)‖ * ‖z‖ ^ (n + 1) ≤ 1 * ‖z‖ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (hF (n + 1)) (pow_nonneg (norm_nonneg z) _)
      _ = ‖z‖ ^ (n + 1) := one_mul _
      _ ≤ ‖z‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg z) hz.le (Nat.succ_pos n)
      _ = ‖z‖ := pow_one _
      _ ≤ max ‖F 0‖ ‖z‖ := le_max_right _ _

theorem norm_evalUnitDisc_lt_one {K' : Type*} [NormedField K'] [CompleteSpace K']
    [IsUltrametricDist K'] {F : ℕ → K'} (hF : ∀ n, ‖F n‖ ≤ 1) (hF0 : ‖F 0‖ < 1)
    {z : K'} (hz : ‖z‖ < 1) :
    ‖evalUnitDisc F z‖ < 1 :=
  (norm_evalUnitDisc_le hF hz).trans_lt (max_lt hF0 hz)

theorem evalUnitDisc_map_apply {K K' : Type*} [Field K] [NormedField K'] [Algebra K K']
    [CompleteSpace K'] [IsUltrametricDist K']
    (hiso : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    (σ : K' ≃ₐ[K] K') {F : ℕ → K'} (hF : ∀ n, ‖F n‖ ≤ 1) {z : K'} (hz : ‖z‖ < 1) :
    σ (evalUnitDisc F z) = evalUnitDisc (mapSeriesCoeff σ F) (σ z) := by
  have hcont : Continuous σ := by
    have hisom : Isometry σ := Isometry.of_dist_eq fun x y => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, hiso]
    exact hisom.continuous
  have htsum := ((summable_evalUnitDisc hF hz).hasSum.map σ.toAddMonoidHom hcont).tsum_eq
  rw [evalUnitDisc, evalUnitDisc]
  change σ.toAddMonoidHom (∑' n : ℕ, F n * z ^ n) = _
  rw [← htsum]
  congr 1
  ext n
  simp [mapSeriesCoeff, map_mul, map_pow]

/-- Helper: ultrametric finite sum bound `‖∑ i ∈ s, f i‖ ≤ C` when `∀ i ∈ s, ‖f i‖ ≤ C` and `0 ≤ C`. -/
theorem norm_finset_sum_le_of_forall_le {ι A : Type*} [SeminormedAddCommGroup A] [IsUltrametricDist A]
    {s : Finset ι} {f : ι → A} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  induction s using Finset.induction_on with
  | empty => simp [hC]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Exact linear approximation bound on `{‖z‖ < 1}`:
`‖evalUnitDisc F z - (F 0 + F 1 * z)‖ ≤ ‖z‖ ^ 2`. -/
theorem norm_evalUnitDisc_sub_linear_le {K' : Type*} [NormedField K'] [CompleteSpace K']
    [IsUltrametricDist K'] {F : ℕ → K'} (hF : ∀ n, ‖F n‖ ≤ 1) {z : K'} (hz : ‖z‖ < 1) :
    ‖evalUnitDisc F z - (F 0 + F 1 * z)‖ ≤ ‖z‖ ^ 2 := by
  have hsum := summable_evalUnitDisc hF hz
  have hsum1 : Summable (fun n : ℕ => F (n + 1) * z ^ (n + 1)) :=
    hsum.comp_injective Nat.succ_injective
  have hsplit : evalUnitDisc F z - (F 0 + F 1 * z) =
      ∑' n : ℕ, F (n + 2) * z ^ (n + 2) := by
    rw [evalUnitDisc, hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
    simp only [pow_zero, mul_one]
    ring
  rw [hsplit]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (sq_nonneg _) fun n => ?_
  rw [norm_mul, norm_pow]
  calc ‖F (n + 2)‖ * ‖z‖ ^ (n + 2) ≤ 1 * ‖z‖ ^ (n + 2) :=
        mul_le_mul_of_nonneg_right (hF (n + 2)) (pow_nonneg (norm_nonneg z) _)
    _ = ‖z‖ ^ (n + 2) := one_mul _
    _ ≤ ‖z‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg z) hz.le (by omega)

/-- Any integral power series `F` with `‖F 1‖ = 1` is an **isometry** (hence injective)
on the open unit disc `{‖z‖ < 1}`! -/
theorem norm_evalUnitDisc_sub_eq {K' : Type*} [NormedField K'] [CompleteSpace K']
    [IsUltrametricDist K'] {F : ℕ → K'} (hF : ∀ n, ‖F n‖ ≤ 1) (hF1 : ‖F 1‖ = 1)
    {z₁ z₂ : K'} (hz₁ : ‖z₁‖ < 1) (hz₂ : ‖z₂‖ < 1) :
    ‖evalUnitDisc F z₁ - evalUnitDisc F z₂‖ = ‖z₁ - z₂‖ := by
  by_cases heq : z₁ = z₂
  · subst heq; simp
  have hsum₁ := summable_evalUnitDisc hF hz₁
  have hsum₂ := summable_evalUnitDisc hF hz₂
  have hdiff : evalUnitDisc F z₁ - evalUnitDisc F z₂ =
      F 1 * (z₁ - z₂) + ∑' n : ℕ, F (n + 2) * (z₁ ^ (n + 2) - z₂ ^ (n + 2)) := by
    rw [evalUnitDisc, evalUnitDisc, ← hsum₁.tsum_sub hsum₂]
    have hsub := hsum₁.sub hsum₂
    have hsub1 : Summable (fun n : ℕ => F (n + 1) * z₁ ^ (n + 1) - F (n + 1) * z₂ ^ (n + 1)) :=
      hsub.comp_injective Nat.succ_injective
    rw [hsub.tsum_eq_zero_add, hsub1.tsum_eq_zero_add]
    simp only [pow_zero, mul_one, sub_self, zero_add, pow_one, ← mul_sub]
  have htail_lt : ‖∑' n : ℕ, F (n + 2) * (z₁ ^ (n + 2) - z₂ ^ (n + 2))‖ < ‖F 1 * (z₁ - z₂)‖ := by
    have hr : max ‖z₁‖ ‖z₂‖ < 1 := max_lt hz₁ hz₂
    have hle : ‖∑' n : ℕ, F (n + 2) * (z₁ ^ (n + 2) - z₂ ^ (n + 2))‖ ≤
        max ‖z₁‖ ‖z₂‖ * ‖z₁ - z₂‖ := by
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n => ?_
      have hpow_sub : z₁ ^ (n + 2) - z₂ ^ (n + 2) =
          (z₁ - z₂) * ∑ i ∈ Finset.range (n + 2), z₁ ^ i * z₂ ^ (n + 1 - i) := by
        rw [mul_comm, ← geom_sum₂_mul z₁ z₂ (n + 2)]
        rfl
      rw [hpow_sub, norm_mul, norm_mul]
      have hsum_le : ‖∑ i ∈ Finset.range (n + 2), z₁ ^ i * z₂ ^ (n + 1 - i)‖ ≤
          max ‖z₁‖ ‖z₂‖ := by
        refine norm_finset_sum_le_of_forall_le (by positivity) fun i hi => ?_
        have hi' : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖z₁‖ ^ i * ‖z₂‖ ^ (n + 1 - i)
            ≤ (max ‖z₁‖ ‖z₂‖) ^ i * (max ‖z₁‖ ‖z₂‖) ^ (n + 1 - i) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) i)
                (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _) (by positivity) (by positivity)
          _ = (max ‖z₁‖ ‖z₂‖) ^ (i + (n + 1 - i)) := (pow_add _ _ _).symm
          _ = (max ‖z₁‖ ‖z₂‖) ^ (n + 1) := by rw [Nat.add_sub_of_le hi']
          _ ≤ (max ‖z₁‖ ‖z₂‖) ^ 1 := pow_le_pow_of_le_one (by positivity) hr.le (Nat.succ_pos n)
          _ = max ‖z₁‖ ‖z₂‖ := pow_one _
      calc ‖F (n + 2)‖ * (‖z₁ - z₂‖ * ‖∑ i ∈ Finset.range (n + 2), z₁ ^ i * z₂ ^ (n + 1 - i)‖)
          ≤ 1 * (‖z₁ - z₂‖ * max ‖z₁‖ ‖z₂‖) := by
            refine mul_le_mul (hF _) (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _))
              (by positivity) zero_le_one
        _ = max ‖z₁‖ ‖z₂‖ * ‖z₁ - z₂‖ := by ring
    rw [norm_mul, hF1, one_mul]
    calc ‖∑' n : ℕ, F (n + 2) * (z₁ ^ (n + 2) - z₂ ^ (n + 2))‖
        ≤ max ‖z₁‖ ‖z₂‖ * ‖z₁ - z₂‖ := hle
      _ < 1 * ‖z₁ - z₂‖ := mul_lt_mul_of_pos_right hr (norm_pos_iff.mpr (sub_ne_zero.mpr heq))
      _ = ‖z₁ - z₂‖ := one_mul _
  rw [hdiff, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm htail_lt.ne',
    max_eq_left htail_lt.le, norm_mul, hF1, one_mul]

/-- **Open disc with semilinear `G`-action (`paper.tex` §5.3, line 645)**:
The open unit disc `{z ∈ K' | ‖z‖ < 1}` over a finite Galois extension `K'/K` equipped with
integral power series `G_σ ∈ 𝒪_{K'}[[Z]]` (`σ ∈ Gal(K'/K)`) satisfying `G_σ(0) ∈ 𝔪_{K'}`,
`G'_σ(0) ∈ 𝒪_{K'}^\times`, and the cocycle law `G_{σ τ} = (σ G_τ) ∘ G_σ`. -/
structure SemilinearOpenDisc (K K' : Type*) [Field K] [NormedField K']
    [Algebra K K'] [CompleteSpace K'] [IsUltrametricDist K'] where
  G : (K' ≃ₐ[K] K') → ℕ → K'
  coeff_le_one : ∀ σ n, ‖G σ n‖ ≤ 1
  coeff_zero_lt_one : ∀ σ, ‖G σ 0‖ < 1
  coeff_one_eq_one : ∀ σ, ‖G σ 1‖ = 1
  cocycle : ∀ (σ τ : K' ≃ₐ[K] K') (z : K'), ‖z‖ < 1 →
    evalUnitDisc (G (σ * τ)) z =
      evalUnitDisc (mapSeriesCoeff σ (G τ)) (evalUnitDisc (G σ) z)

/-- A `K`-point of an open disc with semilinear `G`-action: `z ∈ 𝔪_{K'}` with
`σ(z) = G_σ(z)` for all `σ ∈ Gal(K'/K)`. -/
def SemilinearOpenDisc.IsKPoint {K K' : Type*} [Field K] [NormedField K']
    [Algebra K K'] [CompleteSpace K'] [IsUltrametricDist K']
    (D : SemilinearOpenDisc K K') (z : K') : Prop :=
  ‖z‖ < 1 ∧ ∀ σ : K' ≃ₐ[K] K', σ z = evalUnitDisc (D.G σ) z

/-- **Linear-level cocycle law modulo `𝔪_{K'}`**:
Derived directly from the pointwise cocycle rule on `{‖z‖ < 1}` by evaluating at an element
`z ∈ K'` with `max (‖c_σ‖, ‖c_τ‖, ‖c_{σ τ}‖) < ‖z‖ < 1`! -/
theorem SemilinearOpenDisc.linear_cocycle_mod_maxIdeal {K K' : Type*}
    [NormedField K] [CharP K p] [PerfectField K] [IsUltrametricDist K]
    [NormedField K'] [Algebra K K'] [CompleteSpace K'] [IsUltrametricDist K']
    (hiso_alg : ∀ x : K, ‖algebraMap K K' x‖ = ‖x‖)
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    {t : K} (ht : ‖t‖ = Real.exp (-1))
    (D : SemilinearOpenDisc K K') (σ τ : K' ≃ₐ[K] K') :
    ‖D.G (σ * τ) 1 - σ (D.G τ 1) * D.G σ 1‖ < 1 := by
  let M : ℝ := max (max ‖D.G σ 0‖ ‖D.G τ 0‖) ‖D.G (σ * τ) 0‖
  have hM_lt : M < 1 := max_lt (max_lt (D.coeff_zero_lt_one σ) (D.coeff_zero_lt_one τ))
    (D.coeff_zero_lt_one (σ * τ))
  -- Pick `z ∈ K'` with `M < ‖z‖ < 1` using `exists_elem_norm_eq_exp_neg_zinvp`.
  have hδ_pos : 0 < -Real.log (max M (1 / 2)) := by
    have hlt1 : max M (1 / 2) < 1 := max_lt hM_lt (by norm_num)
    have hpos : 0 < max M (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    linarith [Real.log_neg hpos hlt1]
  obtain ⟨q, hq, hq_pos, hq_lt⟩ := exists_zinvp_in_Ioo (p := p) hδ_pos
  obtain ⟨zK, _, hzK_norm⟩ := exists_elem_norm_eq_exp_neg_zinvp (p := p) ht hq
  let z : K' := algebraMap K K' zK
  have hz_norm : ‖z‖ = Real.exp (-(q : ℝ)) := by rw [hiso_alg, hzK_norm]
  have hz_pos : 0 < ‖z‖ := by rw [hz_norm]; exact Real.exp_pos _
  have hz_lt1 : ‖z‖ < 1 := by
    rw [hz_norm, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hM_lt_z : M < ‖z‖ := by
    have hpos : 0 < max M (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have h1 : max M (1 / 2) < Real.exp (-(q : ℝ)) := by
      rw [← Real.exp_log hpos]
      exact Real.exp_lt_exp.mpr (by linarith)
    exact lt_of_le_of_lt (le_max_left _ _) (hz_norm ▸ h1)
  have hMσ : ‖D.G σ 0‖ < ‖z‖ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hM_lt_z
  have hMτ : ‖D.G τ 0‖ < ‖z‖ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hM_lt_z
  have hMστ : ‖D.G (σ * τ) 0‖ < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hM_lt_z
  -- 1. `‖G_σ(z) - u_σ z‖ < ‖z‖` and `‖G_σ(z)‖ = ‖z‖`.
  have hGσ_lin : ‖evalUnitDisc (D.G σ) z - D.G σ 1 * z‖ < ‖z‖ := by
    have h1 := norm_evalUnitDisc_sub_linear_le (D.coeff_le_one σ) hz_lt1
    have hrew : evalUnitDisc (D.G σ) z - D.G σ 1 * z =
        (evalUnitDisc (D.G σ) z - (D.G σ 0 + D.G σ 1 * z)) + D.G σ 0 := by ring
    rw [hrew]
    calc ‖(evalUnitDisc (D.G σ) z - (D.G σ 0 + D.G σ 1 * z)) + D.G σ 0‖
        ≤ max ‖evalUnitDisc (D.G σ) z - (D.G σ 0 + D.G σ 1 * z)‖ ‖D.G σ 0‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ ≤ max (‖z‖ ^ 2) ‖D.G σ 0‖ := max_le_max h1 le_rfl
      _ < ‖z‖ := max_lt (by nlinarith) hMσ
  have hGσ_norm : ‖evalUnitDisc (D.G σ) z‖ = ‖z‖ := by
    have hrew : evalUnitDisc (D.G σ) z =
        D.G σ 1 * z + (evalUnitDisc (D.G σ) z - D.G σ 1 * z) := by ring
    have hmain : ‖D.G σ 1 * z‖ = ‖z‖ := by rw [norm_mul, D.coeff_one_eq_one σ, one_mul]
    rw [hrew, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hmain]; exact hGσ_lin.ne'),
      hmain, max_eq_left hGσ_lin.le]
  -- 2. `‖(σ G_τ)(G_σ(z)) - σ(u_τ) * G_σ(z)‖ < ‖z‖`.
  have hσGτ_le : ∀ n, ‖mapSeriesCoeff σ (D.G τ) n‖ ≤ 1 := fun n => by
    rw [mapSeriesCoeff, hiso_G]; exact D.coeff_le_one τ n
  have hGσ_lt1 : ‖evalUnitDisc (D.G σ) z‖ < 1 := hGσ_norm.symm ▸ hz_lt1
  have hσGτ_lin : ‖evalUnitDisc (mapSeriesCoeff σ (D.G τ)) (evalUnitDisc (D.G σ) z) -
      σ (D.G τ 1) * evalUnitDisc (D.G σ) z‖ < ‖z‖ := by
    have h1 := norm_evalUnitDisc_sub_linear_le hσGτ_le hGσ_lt1
    have hrew : evalUnitDisc (mapSeriesCoeff σ (D.G τ)) (evalUnitDisc (D.G σ) z) -
        σ (D.G τ 1) * evalUnitDisc (D.G σ) z =
        (evalUnitDisc (mapSeriesCoeff σ (D.G τ)) (evalUnitDisc (D.G σ) z) -
          (mapSeriesCoeff σ (D.G τ) 0 + mapSeriesCoeff σ (D.G τ) 1 * evalUnitDisc (D.G σ) z)) +
          mapSeriesCoeff σ (D.G τ) 0 := by
      dsimp only [mapSeriesCoeff]
      ring
    rw [hrew]
    calc ‖_‖
        ≤ max ‖evalUnitDisc (mapSeriesCoeff σ (D.G τ)) (evalUnitDisc (D.G σ) z) -
            (mapSeriesCoeff σ (D.G τ) 0 + mapSeriesCoeff σ (D.G τ) 1 * evalUnitDisc (D.G σ) z)‖
            ‖mapSeriesCoeff σ (D.G τ) 0‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ max (‖evalUnitDisc (D.G σ) z‖ ^ 2) ‖D.G τ 0‖ := by
          refine max_le_max h1 ?_
          rw [mapSeriesCoeff, hiso_G]
      _ = max (‖z‖ ^ 2) ‖D.G τ 0‖ := by rw [hGσ_norm]
      _ < ‖z‖ := max_lt (by nlinarith) hMτ
  -- 3. `‖G_{σ τ}(z) - u_{σ τ} z‖ < ‖z‖`.
  have hGστ_lin : ‖evalUnitDisc (D.G (σ * τ)) z - D.G (σ * τ) 1 * z‖ < ‖z‖ := by
    have h1 := norm_evalUnitDisc_sub_linear_le (D.coeff_le_one (σ * τ)) hz_lt1
    have hrew : evalUnitDisc (D.G (σ * τ)) z - D.G (σ * τ) 1 * z =
        (evalUnitDisc (D.G (σ * τ)) z - (D.G (σ * τ) 0 + D.G (σ * τ) 1 * z)) +
          D.G (σ * τ) 0 := by ring
    rw [hrew]
    calc ‖_‖ ≤ max (‖z‖ ^ 2) ‖D.G (σ * τ) 0‖ :=
          (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max h1 le_rfl)
      _ < ‖z‖ := max_lt (by nlinarith) hMστ
  -- 4. Combine via the cocycle rule `G_{σ τ}(z) = (σ G_τ)(G_σ(z))`!
  have hdiff : (D.G (σ * τ) 1 - σ (D.G τ 1) * D.G σ 1) * z =
      (evalUnitDisc (mapSeriesCoeff σ (D.G τ)) (evalUnitDisc (D.G σ) z) -
        σ (D.G τ 1) * evalUnitDisc (D.G σ) z) +
      σ (D.G τ 1) * (evalUnitDisc (D.G σ) z - D.G σ 1 * z) -
      (evalUnitDisc (D.G (σ * τ)) z - D.G (σ * τ) 1 * z) := by
    rw [← D.cocycle σ τ z hz_lt1]
    ring
  have hlt_z : ‖(D.G (σ * τ) 1 - σ (D.G τ 1) * D.G σ 1) * z‖ < ‖z‖ := by
    rw [hdiff]
    have hmid : ‖σ (D.G τ 1) * (evalUnitDisc (D.G σ) z - D.G σ 1 * z)‖ < ‖z‖ := by
      rw [norm_mul, hiso_G, D.coeff_one_eq_one τ, one_mul]
      exact hGσ_lin
    exact (norm_sub_le_max_ultra _ _).trans_lt
      (max_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hσGτ_lin hmid)) hGστ_lin)
  rw [norm_mul] at hlt_z
  exact (mul_lt_iff_lt_one_left hz_pos).mp hlt_z

/-- Rescaling a `SemilinearOpenDisc` by `Z = a Z'` (`0 < ‖a‖ < 1`, `∀ σ, ‖G_σ 0‖ < ‖a‖`):
`G'_σ(Z') = σ(a)⁻¹ G_σ(a Z')` has coefficients `G'_σ n = (σ a)⁻¹ * G_σ n * a^n`. -/
def SemilinearOpenDisc.rescale {K K' : Type*} [Field K] [NormedField K']
    [Algebra K K'] [CompleteSpace K'] [IsUltrametricDist K']
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    (D : SemilinearOpenDisc K K')
    {a : K'} (ha_ne : a ≠ 0) (ha_lt1 : ‖a‖ < 1) (ha_gt_c : ∀ σ, ‖D.G σ 0‖ < ‖a‖) :
    SemilinearOpenDisc K K' where
  G := fun σ n => (σ a)⁻¹ * D.G σ n * a ^ n
  coeff_le_one := fun σ n => by
    rw [norm_mul, norm_mul, norm_inv, hiso_G, norm_pow]
    rcases n with _ | n
    · rw [pow_zero, mul_one, ← div_eq_inv_mul]
      exact (div_le_one (norm_pos_iff.mpr ha_ne)).mpr (ha_gt_c σ).le
    · calc ‖a‖⁻¹ * ‖D.G σ (n + 1)‖ * ‖a‖ ^ (n + 1)
          ≤ ‖a‖⁻¹ * 1 * ‖a‖ ^ (n + 1) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (D.coeff_le_one σ (n + 1)) (by positivity))
              (by positivity)
        _ = ‖a‖ ^ n := by
            rw [mul_one, pow_succ', ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha_ne), one_mul]
        _ ≤ 1 := pow_le_one₀ (norm_nonneg a) ha_lt1.le
  coeff_zero_lt_one := fun σ => by
    rw [pow_zero, mul_one, norm_mul, norm_inv, hiso_G, ← div_eq_inv_mul]
    exact (div_lt_one (norm_pos_iff.mpr ha_ne)).mpr (ha_gt_c σ)
  coeff_one_eq_one := fun σ => by
    rw [pow_one, norm_mul, norm_mul, norm_inv, hiso_G, D.coeff_one_eq_one σ, mul_one,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha_ne)]
  cocycle := fun σ τ z hz => by
    have haz_lt : ‖a * z‖ < 1 := by
      rw [norm_mul]
      calc ‖a‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ha_lt1.le (norm_nonneg z)
        _ = ‖z‖ := one_mul _
        _ < 1 := hz
    have hev_rescale : ∀ (ρ : K' ≃ₐ[K] K') (w : K'), ‖w‖ < 1 →
        evalUnitDisc (fun n => (ρ a)⁻¹ * D.G ρ n * a ^ n) w =
          (ρ a)⁻¹ * evalUnitDisc (D.G ρ) (a * w) := by
      intro ρ w _
      rw [evalUnitDisc, evalUnitDisc, ← tsum_mul_left]
      congr 1
      ext n
      rw [mul_pow]
      ring
    rw [hev_rescale (σ * τ) z hz, hev_rescale σ z hz, D.cocycle σ τ (a * z) haz_lt]
    -- Expand `evalUnitDisc (mapSeriesCoeff σ (G' τ)) ((σ a)⁻¹ * G_σ(a z))`.
    rw [evalUnitDisc, evalUnitDisc, ← tsum_mul_left]
    congr 1
    ext n
    simp only [mapSeriesCoeff, map_mul, map_inv₀, map_pow]
    have hσa_ne : σ a ≠ 0 := (map_ne_zero σ).mpr ha_ne
    rw [mul_pow, inv_pow]
    have hcancel : σ a ^ n * (σ a ^ n)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero n hσa_ne)
    change ((σ * τ) a)⁻¹ * (σ (D.G τ n) * evalUnitDisc (D.G σ) (a * z) ^ n) =
      (σ (τ a))⁻¹ * σ (D.G τ n) * σ a ^ n * ((σ a ^ n)⁻¹ * evalUnitDisc (D.G σ) (a * z) ^ n)
    calc ((σ * τ) a)⁻¹ * (σ (D.G τ n) * evalUnitDisc (D.G σ) (a * z) ^ n)
        = (σ (τ a))⁻¹ * σ (D.G τ n) * 1 * evalUnitDisc (D.G σ) (a * z) ^ n := by
          rw [AlgEquiv.mul_apply]; ring
      _ = (σ (τ a))⁻¹ * σ (D.G τ n) * (σ a ^ n * (σ a ^ n)⁻¹) *
            evalUnitDisc (D.G σ) (a * z) ^ n := by rw [hcancel]
      _ = (σ (τ a))⁻¹ * σ (D.G τ n) * σ a ^ n *
            ((σ a ^ n)⁻¹ * evalUnitDisc (D.G σ) (a * z) ^ n) := by ring

theorem SemilinearOpenDisc.rescale_eval {K K' : Type*} [Field K] [NormedField K']
    [Algebra K K'] [CompleteSpace K'] [IsUltrametricDist K']
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    (D : SemilinearOpenDisc K K')
    {a : K'} (ha_ne : a ≠ 0) (ha_lt1 : ‖a‖ < 1) (ha_gt_c : ∀ σ, ‖D.G σ 0‖ < ‖a‖)
    (σ : K' ≃ₐ[K] K') (z : K') :
    evalUnitDisc ((D.rescale hiso_G ha_ne ha_lt1 ha_gt_c).G σ) z =
      (σ a)⁻¹ * evalUnitDisc (D.G σ) (a * z) := by
  change ∑' n : ℕ, ((σ a)⁻¹ * D.G σ n * a ^ n) * z ^ n =
    (σ a)⁻¹ * ∑' n : ℕ, D.G σ n * (a * z) ^ n
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [mul_pow]
  ring

theorem SemilinearOpenDisc.rescale_isKPoint {K K' : Type*} [Field K] [NormedField K']
    [Algebra K K'] [CompleteSpace K'] [IsUltrametricDist K']
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    (D : SemilinearOpenDisc K K')
    {a : K'} (ha_ne : a ≠ 0) (ha_lt1 : ‖a‖ < 1) (ha_gt_c : ∀ σ, ‖D.G σ 0‖ < ‖a‖)
    {z' : K'} (hz' : (D.rescale hiso_G ha_ne ha_lt1 ha_gt_c).IsKPoint z') :
    D.IsKPoint (a * z') := by
  refine ⟨?_, fun σ => ?_⟩
  · rw [norm_mul]
    calc ‖a‖ * ‖z'‖ ≤ 1 * ‖z'‖ := mul_le_mul_of_nonneg_right ha_lt1.le (norm_nonneg z')
      _ = ‖z'‖ := one_mul _
      _ < 1 := hz'.1
  · have h := hz'.2 σ
    rw [D.rescale_eval hiso_G ha_ne ha_lt1 ha_gt_c σ z'] at h
    have hσa_ne : σ a ≠ 0 := (map_ne_zero σ).mpr ha_ne
    rw [map_mul, h, mul_inv_cancel_left₀ hσa_ne]

/-- **Theorem 5.6, Step 1: Linear Normalization (`paper.tex` line 666)**:
Given an open disc `D` with semilinear `G`-action and ANY threshold `δ > 0` with
`∀ σ, ‖D.G σ 0‖ < Real.exp (-δ)`? More generally, given ANY `δ > 0`, there exists `a ∈ K'` with:
- `a ≠ 0`, `0 < addVal a < δ` (so `‖a‖ < 1`), and `addVal a ∈ ℚ`,
- assuming `∀ σ, ‖D.G σ 0‖ < ‖a‖` (which we achieve automatically by passing
  `δ ≤ min_σ addVal (D.G σ 0)` when `D.G σ 0 ≠ 0`, or ANY `δ > 0` when `D.G σ 0 = 0`!),
  the rescaled disc `D' = D.rescale a` satisfies:
  1. `‖D'.G σ 1 - 1‖ < 1` for ALL `σ ∈ Gal(K'/K)` (**exact v5 sign!**),
  2. `‖D'.G σ n‖ ≤ ‖a‖ ^ (n - 1)` for ALL `σ` and ALL `n ≥ 2`! -/
theorem descent_step1_linear_normalization {K K' : Type*}
    [NormedField K] [CharP K p] [PerfectField K] [IsUltrametricDist K]
    [NormedField K'] [CharP K' p] [Algebra K K'] [FiniteDimensional K K']
    [CompleteSpace K'] [IsUltrametricDist K']
    (hiso_alg : ∀ x : K, ‖algebraMap K K' x‖ = ‖x‖)
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    {t : K} (ht : ‖t‖ = Real.exp (-1))
    (TU : TameUniformizer p K K' t)
    (D : SemilinearOpenDisc K K')
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : K', ∃ (ha_ne : a ≠ 0) (ha_lt1 : ‖a‖ < 1) (ha_gt_c : ∀ σ, ‖D.G σ 0‖ < ‖a‖),
      0 < addVal a ∧ addVal a < δ ∧ (∃ q : ℚ, addVal a = (q : ℝ)) ∧
      (∀ σ : K' ≃ₐ[K] K', ‖(D.rescale hiso_G ha_ne ha_lt1 ha_gt_c).G σ 1 - 1‖ < 1) ∧
      (∀ (σ : K' ≃ₐ[K] K') (n : ℕ), 2 ≤ n →
        ‖(D.rescale hiso_G ha_ne ha_lt1 ha_gt_c).G σ n‖ ≤ ‖a‖ ^ (n - 1)) := by
  -- Shrink `δ` to `δ' > 0` so that `Real.exp (-δ') > max_σ ‖D.G σ 0‖`.
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun σ : K' ≃ₐ[K] K' => ‖D.G σ 0‖)
  have hM_lt1 : M < 1 := by
    rw [Finset.sup'_lt_iff]
    exact fun σ _ => D.coeff_zero_lt_one σ
  have hM_le : ∀ σ : K' ≃ₐ[K] K', ‖D.G σ 0‖ ≤ M := fun σ =>
    Finset.le_sup' (fun τ : K' ≃ₐ[K] K' => ‖D.G τ 0‖) (Finset.mem_univ σ)
  let δ₀ : ℝ := -Real.log (max M (1 / 2))
  have hδ₀_pos : 0 < δ₀ := by
    have hlt1 : max M (1 / 2) < 1 := max_lt hM_lt1 (by norm_num)
    have hpos : 0 < max M (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    linarith [Real.log_neg hpos hlt1]
  let δ' : ℝ := min δ δ₀
  have hδ'_pos : 0 < δ' := lt_min hδ hδ₀_pos
  -- Apply `exists_cocycle_killer_with_alpha` + `exists_unit_hilbert90_of_inertia_trivial`!
  obtain ⟨α, hα_ne, hα_pos, hα_lt, hα_rat, hα_triv⟩ :=
    exists_cocycle_killer_with_alpha (p := p) hiso_alg hiso_G ht TU
      (fun σ => D.G σ 1) D.coeff_one_eq_one (D.linear_cocycle_mod_maxIdeal (p := p) hiso_alg hiso_G ht)
      hδ'_pos
  obtain ⟨c, hc_norm, hc_triv⟩ :=
    exists_unit_hilbert90_of_inertia_trivial hiso_G
      (fun σ => D.G σ 1) D.coeff_one_eq_one (D.linear_cocycle_mod_maxIdeal (p := p) hiso_alg hiso_G ht)
      hα_ne hα_triv
  let a : K' := α * c
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; norm_num)
  have ha_ne : a ≠ 0 := mul_ne_zero hα_ne hc_ne
  have ha_norm_eq : ‖a‖ = ‖α‖ := by rw [norm_mul, hc_norm, mul_one]
  have ha_val_eq : addVal a = addVal α := by simp only [addVal, ha_norm_eq]
  have ha_lt1 : ‖a‖ < 1 := by
    rw [norm_eq_exp_neg_addVal ha_ne, ha_val_eq, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have ha_gt_c : ∀ σ, ‖D.G σ 0‖ < ‖a‖ := fun σ => by
    have hpos : 0 < max M (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have h1 : M < ‖a‖ := by
      calc M ≤ max M (1 / 2) := le_max_left _ _
        _ = Real.exp (-δ₀) := by dsimp only [δ₀]; rw [neg_neg, Real.exp_log hpos]
        _ < Real.exp (-addVal a) := Real.exp_lt_exp.mpr (by
            have : addVal a < δ₀ := by rw [ha_val_eq]; exact hα_lt.trans_le (min_le_right _ _)
            linarith)
        _ = ‖a‖ := (norm_eq_exp_neg_addVal ha_ne).symm
    exact (hM_le σ).trans_lt h1
  refine ⟨a, ha_ne, ha_lt1, ha_gt_c, ha_val_eq ▸ hα_pos,
    ha_val_eq ▸ hα_lt.trans_le (min_le_left _ _), ha_val_eq ▸ hα_rat, ?_, ?_⟩
  · intro σ
    have hrew : (D.rescale hiso_G ha_ne ha_lt1 ha_gt_c).G σ 1 =
        D.G σ 1 * (a / σ a) := by
      change (σ a)⁻¹ * D.G σ 1 * a ^ 1 = D.G σ 1 * (a / σ a)
      rw [pow_one, div_eq_mul_inv]
      ring
    rw [hrew]
    exact hc_triv σ
  · intro σ n hn
    change ‖(σ a)⁻¹ * D.G σ n * a ^ n‖ ≤ ‖a‖ ^ (n - 1)
    rw [norm_mul, norm_mul, norm_inv, hiso_G, norm_pow]
    have hpow_split : ‖a‖ ^ n = ‖a‖ * ‖a‖ ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [pow_succ, mul_comm]
    calc ‖a‖⁻¹ * ‖D.G σ n‖ * ‖a‖ ^ n
        ≤ ‖a‖⁻¹ * 1 * ‖a‖ ^ n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (D.coeff_le_one σ n) (by positivity))
            (by positivity)
      _ = ‖a‖ ^ (n - 1) := by
          rw [mul_one, hpow_split, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha_ne), one_mul]

/-- Centering a `SemilinearOpenDisc` at a `K`-point `z₀` (`W = Z - z₀`):
`G⁰_σ(W) := G_σ(z₀ + W) - σ(z₀) = G_σ(z₀ + W) - G_σ(z₀)` has constant term `0`,
coefficients `b_{σ, m} = ∑'_{k : ℕ} G_σ (m + k) * ((m + k).choose m) * z₀^k` for `m ≥ 1`,
and satisfies `evalUnitDisc (G⁰_σ) w = evalUnitDisc (G_σ) (z₀ + w) - σ z₀` for all `‖w‖ < 1`! -/
def centerCoeff {K' : Type*} [NormedField K'] (F : ℕ → K') (z₀ : K') : ℕ → K'
  | 0 => 0
  | m + 1 => ∑' k : ℕ, F (m + 1 + k) * (((m + 1 + k).choose (m + 1) : ℕ) : K') * z₀ ^ k

theorem norm_centerCoeff_le_one {K' : Type*} [NormedField K'] [CompleteSpace K']
    [IsUltrametricDist K'] {F : ℕ → K'} (hF : ∀ n, ‖F n‖ ≤ 1) {z₀ : K'} (hz₀ : ‖z₀‖ < 1)
    (m : ℕ) : ‖centerCoeff F z₀ m‖ ≤ 1 := by
  rcases m with _ | m
  · simp [centerCoeff]
  · refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun k => ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖F (m + 1 + k)‖ * ‖(((m + 1 + k).choose (m + 1) : ℕ) : K')‖ ≤ 1 := by
      calc ‖F (m + 1 + k)‖ * ‖(((m + 1 + k).choose (m + 1) : ℕ) : K')‖
          ≤ 1 * 1 := mul_le_mul (hF _) (norm_natCast_le_one _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ‖F (m + 1 + k)‖ * ‖(((m + 1 + k).choose (m + 1) : ℕ) : K')‖ * ‖z₀‖ ^ k
        ≤ 1 * 1 := mul_le_mul h1 (pow_le_one₀ (norm_nonneg _) hz₀.le) (by positivity) zero_le_one
      _ = 1 := one_mul 1

theorem norm_centerCoeff_one_eq_one {K' : Type*} [NormedField K'] [CompleteSpace K']
    [IsUltrametricDist K'] {F : ℕ → K'} (hF : ∀ n, ‖F n‖ ≤ 1) (hF1 : ‖F 1‖ = 1)
    {z₀ : K'} (hz₀ : ‖z₀‖ < 1) : ‖centerCoeff F z₀ 1‖ = 1 := by
  have hsum : Summable (fun k : ℕ => F (1 + k) * (((1 + k).choose 1 : ℕ) : K') * z₀ ^ k) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
      tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z₀) hz₀)
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖F (1 + k)‖ * ‖(((1 + k).choose 1 : ℕ) : K')‖ ≤ 1 := by
      calc ‖F (1 + k)‖ * ‖(((1 + k).choose 1 : ℕ) : K')‖
          ≤ 1 * 1 := mul_le_mul (hF _) (norm_natCast_le_one _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ‖F (1 + k)‖ * ‖(((1 + k).choose 1 : ℕ) : K')‖ * ‖z₀‖ ^ k
        ≤ 1 * ‖z₀‖ ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ‖z₀‖ ^ k := one_mul _
  change ‖∑' k : ℕ, F (1 + k) * (((1 + k).choose 1 : ℕ) : K') * z₀ ^ k‖ = 1
  rw [hsum.tsum_eq_zero_add]
  simp only [add_zero, Nat.choose_self, Nat.cast_one, mul_one, pow_zero]
  have htail_lt : ‖∑' k : ℕ, F (1 + (k + 1)) * (((1 + (k + 1)).choose 1 : ℕ) : K') * z₀ ^ (k + 1)‖ < 1 := by
    refine (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg z₀) fun k => ?_).trans_lt hz₀
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖F (1 + (k + 1))‖ * ‖(((1 + (k + 1)).choose 1 : ℕ) : K')‖ ≤ 1 := by
      calc ‖F (1 + (k + 1))‖ * ‖(((1 + (k + 1)).choose 1 : ℕ) : K')‖
          ≤ 1 * 1 := mul_le_mul (hF _) (norm_natCast_le_one _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ‖F (1 + (k + 1))‖ * ‖(((1 + (k + 1)).choose 1 : ℕ) : K')‖ * ‖z₀‖ ^ (k + 1)
        ≤ 1 * ‖z₀‖ ^ (k + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ‖z₀‖ ^ (k + 1) := one_mul _
      _ ≤ ‖z₀‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg z₀) hz₀.le (Nat.succ_pos k)
      _ = ‖z₀‖ := pow_one _
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hF1]; exact htail_lt.ne'),
    hF1, max_eq_left htail_lt.le]

/-- Evaluation identity for `centerCoeff`:
`evalUnitDisc (centerCoeff F z₀) w = evalUnitDisc F (z₀ + w) - evalUnitDisc F z₀`
for all `‖z₀‖ < 1`, `‖w‖ < 1`. -/
theorem evalUnitDisc_centerCoeff {K' : Type*} [NormedField K'] [CompleteSpace K']
    [IsUltrametricDist K'] {F : ℕ → K'} (hF : ∀ n, ‖F n‖ ≤ 1)
    {z₀ w : K'} (hz₀ : ‖z₀‖ < 1) (hw : ‖w‖ < 1) :
    evalUnitDisc (centerCoeff F z₀) w = evalUnitDisc F (z₀ + w) - evalUnitDisc F z₀ := by
  -- Use Fubini (`Summable.tsum_prod` / `tsum_comm'`) on `g : ℕ × ℕ → K'`,
  -- `g (m, k) := F (m + k) * ((m + k).choose m) * z₀^k * w^m`.
  let r : ℝ := max ‖z₀‖ ‖w‖
  have hr_lt : r < 1 := max_lt hz₀ hw
  let g : ℕ × ℕ → K' := fun p => F (p.1 + p.2) * (((p.1 + p.2).choose p.1 : ℕ) : K') * z₀ ^ p.2 * w ^ p.1
  have hg_norm : ∀ p : ℕ × ℕ, ‖g p‖ ≤ r ^ (p.1 + p.2) := fun ⟨m, k⟩ => by
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 : ‖F (m + k)‖ * ‖(((m + k).choose m : ℕ) : K')‖ ≤ 1 := by
      calc ‖F (m + k)‖ * ‖(((m + k).choose m : ℕ) : K')‖
          ≤ 1 * 1 := mul_le_mul (hF _) (norm_natCast_le_one _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ‖F (m + k)‖ * ‖(((m + k).choose m : ℕ) : K')‖ * ‖z₀‖ ^ k * ‖w‖ ^ m
        ≤ 1 * r ^ k * r ^ m := by
          refine mul_le_mul (mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) k)
            (by positivity) zero_le_one)
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) m) (by positivity) (by positivity)
      _ = r ^ (m + k) := by rw [one_mul, ← pow_add, add_comm]
  have hg_sum : Summable g := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff_norm_tendsto_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_cofinite]
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hr_lt
    -- `{p : ℕ × ℕ | ε ≤ ‖g p‖} ⊆ (Finset.range N ×ˢ Finset.range N)`.
    refine ((Finset.range N ×ˢ Finset.range N).finite_toSet).subset fun p hp => ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), not_lt] at hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    by_contra hnot
    have hge : N ≤ p.1 + p.2 := by
      by_cases h1 : p.1 < N
      · have h2 : N ≤ p.2 := not_lt.mp (fun h => hnot ⟨h1, h⟩)
        omega
      · omega
    have hlt : ‖g p‖ < ε :=
      (hg_norm p).trans_lt ((pow_le_pow_of_le_one (by positivity) hr_lt.le hge).trans_lt hN)
    linarith
  -- Compute `∑' p, g p` in TWO ways:
  -- Way 1: Sum by `m` first (outer `m`, inner `k`): `evalUnitDisc F z₀ + evalUnitDisc (centerCoeff F z₀) w`.
  have hway1 : ∑' p : ℕ × ℕ, g p = evalUnitDisc F z₀ + evalUnitDisc (centerCoeff F z₀) w := by
    rw [hg_sum.tsum_prod]
    have houter : Summable (fun m : ℕ => ∑' k : ℕ, g (m, k)) := by
      rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
        tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ r) hr_lt)
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
      exact (hg_norm (m, k)).trans (pow_le_pow_of_le_one (by positivity) hr_lt.le (Nat.le_add_right m k))
    rw [houter.tsum_eq_zero_add]
    congr 1
    · rw [evalUnitDisc]
      congr 1; ext k
      simp [g]
    · rw [evalUnitDisc, (summable_evalUnitDisc (norm_centerCoeff_le_one hF hz₀) hw).tsum_eq_zero_add]
      simp only [centerCoeff, zero_mul, zero_add]
      congr 1; ext m
      rw [← tsum_mul_right]
  -- Way 2: Group by diagonal `n = m + k`!
  let diag : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, i⟩ => (i.1, n - i.1)
      invFun := fun ⟨m, k⟩ => ⟨m + k, ⟨m, Nat.lt_succ_of_le (Nat.le_add_right m k)⟩⟩
      left_inv := fun ⟨n, ⟨i, hi⟩⟩ => by
        refine Sigma.ext (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)) ?_
        exact Fin.heq_ext_iff (by
          change (i + (n - i)) + 1 = n + 1
          rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)]) |>.mpr rfl
      right_inv := fun ⟨m, k⟩ => by
        ext
        · rfl
        · simp }
  have hway2 : ∑' p : ℕ × ℕ, g p = evalUnitDisc F (z₀ + w) := by
    rw [← diag.tsum_eq g]
    have hsum_sig : Summable (fun c => g (diag c)) := hg_sum.comp_injective diag.injective
    rw [hsum_sig.tsum_sigma]
    rw [evalUnitDisc]
    congr 1
    ext n
    rw [tsum_fintype, add_comm z₀ w, add_pow, Finset.mul_sum]
    -- Reorder `∑ i : Fin (n + 1)` vs `∑ m ∈ Finset.range (n + 1)`.
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
    change F (i.1 + (n - i.1)) * (((i.1 + (n - i.1)).choose i.1 : ℕ) : K') *
        z₀ ^ (n - i.1) * w ^ i.1 =
      F n * (w ^ i.1 * z₀ ^ (n - i.1) * (n.choose i.1 : K'))
    rw [Nat.add_sub_of_le hi]
    ring
  linear_combination hway2 - hway1

/-- Centering `D : SemilinearOpenDisc K K'` at a `K`-point `z₀` gives a `SemilinearOpenDisc`
with `G⁰_σ 0 = 0`! -/
def SemilinearOpenDisc.centerAt {K K' : Type*} [Field K] [NormedField K']
    [Algebra K K'] [CompleteSpace K'] [IsUltrametricDist K']
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    (D : SemilinearOpenDisc K K') {z₀ : K'} (hz₀ : D.IsKPoint z₀) :
    SemilinearOpenDisc K K' where
  G := fun σ => centerCoeff (D.G σ) z₀
  coeff_le_one := fun σ m => norm_centerCoeff_le_one (D.coeff_le_one σ) hz₀.1 m
  coeff_zero_lt_one := fun σ => by simp [centerCoeff]
  coeff_one_eq_one := fun σ => norm_centerCoeff_one_eq_one (D.coeff_le_one σ) (D.coeff_one_eq_one σ) hz₀.1
  cocycle := fun σ τ w hw => by
    rw [evalUnitDisc_centerCoeff (D.coeff_le_one (σ * τ)) hz₀.1 hw]
    -- Show `mapSeriesCoeff σ (centerCoeff (D.G τ) z₀) = centerCoeff (mapSeriesCoeff σ (D.G τ)) (σ z₀)`.
    have hmap : mapSeriesCoeff σ (centerCoeff (D.G τ) z₀) =
        centerCoeff (mapSeriesCoeff σ (D.G τ)) (σ z₀) := by
      ext m
      rcases m with _ | m
      · simp [mapSeriesCoeff, centerCoeff]
      · simp only [mapSeriesCoeff, centerCoeff]
        have hcont : Continuous σ := (Isometry.of_dist_eq fun x y => by
          rw [dist_eq_norm, dist_eq_norm, ← map_sub, hiso_G]).continuous
        have hsum : Summable (fun k : ℕ =>
            D.G τ (m + 1 + k) * (((m + 1 + k).choose (m + 1) : ℕ) : K') * z₀ ^ k) := by
          rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
            tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
            (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z₀) hz₀.1)
          rw [norm_mul, norm_mul, norm_pow]
          have h1 : ‖D.G τ (m + 1 + k)‖ * ‖(((m + 1 + k).choose (m + 1) : ℕ) : K')‖ ≤ 1 := by
            calc ‖D.G τ (m + 1 + k)‖ * ‖(((m + 1 + k).choose (m + 1) : ℕ) : K')‖
                ≤ 1 * 1 := mul_le_mul (D.coeff_le_one τ _) (norm_natCast_le_one _)
                  (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc ‖D.G τ (m + 1 + k)‖ * ‖(((m + 1 + k).choose (m + 1) : ℕ) : K')‖ * ‖z₀‖ ^ k
              ≤ 1 * ‖z₀‖ ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = ‖z₀‖ ^ k := one_mul _
        have htsum := (hsum.hasSum.map σ.toAddMonoidHom hcont).tsum_eq
        change σ.toAddMonoidHom (∑' k : ℕ, _) = _
        rw [← htsum]
        congr 1; ext k
        simp [map_mul, map_pow, map_natCast]
    rw [hmap]
    have hσGτ_le : ∀ n, ‖mapSeriesCoeff σ (D.G τ) n‖ ≤ 1 := fun n => by
      rw [mapSeriesCoeff, hiso_G]; exact D.coeff_le_one τ n
    have hσz₀_lt : ‖σ z₀‖ < 1 := by rw [hiso_G]; exact hz₀.1
    have hG0σ_lt : ‖evalUnitDisc (centerCoeff (D.G σ) z₀) w‖ < 1 :=
      norm_evalUnitDisc_lt_one (norm_centerCoeff_le_one (D.coeff_le_one σ) hz₀.1)
        (by simp [centerCoeff]) hw
    rw [evalUnitDisc_centerCoeff hσGτ_le hσz₀_lt hG0σ_lt,
      evalUnitDisc_centerCoeff (D.coeff_le_one σ) hz₀.1 hw]
    have h1 : σ z₀ + (evalUnitDisc (D.G σ) (z₀ + w) - evalUnitDisc (D.G σ) z₀) =
        evalUnitDisc (D.G σ) (z₀ + w) := by
      rw [hz₀.2 σ]; ring
    rw [h1]
    have hz₀w_lt : ‖z₀ + w‖ < 1 := (IsUltrametricDist.norm_add_le_max z₀ w).trans_lt (max_lt hz₀.1 hw)
    rw [← D.cocycle σ τ (z₀ + w) hz₀w_lt]
    have h2 : evalUnitDisc (mapSeriesCoeff σ (D.G τ)) (σ z₀) =
        evalUnitDisc (D.G (σ * τ)) z₀ := by
      rw [← evalUnitDisc_map_apply hiso_G σ (D.coeff_le_one τ) hz₀.1, ← hz₀.2 τ,
        ← AlgEquiv.mul_apply, hz₀.2 (σ * τ)]
    rw [h2]

theorem SemilinearOpenDisc.centerAt_coeff_zero {K K' : Type*} [Field K] [NormedField K']
    [Algebra K K'] [CompleteSpace K'] [IsUltrametricDist K']
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    (D : SemilinearOpenDisc K K') {z₀ : K'} (hz₀ : D.IsKPoint z₀) (σ : K' ≃ₐ[K] K') :
    (D.centerAt hiso_G hz₀).G σ 0 = 0 := rfl

theorem SemilinearOpenDisc.centerAt_isKPoint_iff {K K' : Type*} [Field K] [NormedField K']
    [Algebra K K'] [CompleteSpace K'] [IsUltrametricDist K']
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    (D : SemilinearOpenDisc K K') {z₀ : K'} (hz₀ : D.IsKPoint z₀) {w : K'} (hw : ‖w‖ < 1) :
    (D.centerAt hiso_G hz₀).IsKPoint w ↔ D.IsKPoint (z₀ + w) := by
  have hz₀w_lt : ‖z₀ + w‖ < 1 := (IsUltrametricDist.norm_add_le_max z₀ w).trans_lt (max_lt hz₀.1 hw)
  constructor
  · intro ⟨_, h⟩
    refine ⟨hz₀w_lt, fun σ => ?_⟩
    have hσ := h σ
    change σ w = evalUnitDisc (centerCoeff (D.G σ) z₀) w at hσ
    rw [evalUnitDisc_centerCoeff (D.coeff_le_one σ) hz₀.1 hw, ← hz₀.2 σ] at hσ
    rw [map_add]
    linear_combination hσ
  · intro ⟨_, h⟩
    refine ⟨hw, fun σ => ?_⟩
    change σ w = evalUnitDisc (centerCoeff (D.G σ) z₀) w
    rw [evalUnitDisc_centerCoeff (D.coeff_le_one σ) hz₀.1 hw, ← hz₀.2 σ, ← h σ, map_add]
    ring

end SemilinearDiscAndStep1

/-! ## Section 5.8: Theorem 5.6 Step 2 — Almost-Barycentre Banach Contraction -/

section Step2AlmostBarycentre

variable {p : ℕ} [Fact p.Prime]

/-- Complete ultrametric `𝒪_{K'}`-algebra `A` with exact `K'`-scalar norm compatibility and an
isometric `G`-action extending the `G`-action on `K'` (`paper.tex` §5.3, Step 2, line 668).
Instantiated by BOTH `A = K'` (Theorem 5.6(1)) and `A = TateAlgebra K' ρ` (Theorem 5.6(2)). -/
structure UltrametricGAlgebra (K K' A : Type*)
    [Field K] [NormedField K'] [Algebra K K']
    [NormedCommRing A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] [Algebra K' A] where
  norm_algebraMap_mul : ∀ (c : K') (x : A), ‖algebraMap K' A c * x‖ = ‖c‖ * ‖x‖
  act : (K' ≃ₐ[K] K') →* (A ≃+* A)
  act_isom : ∀ (σ : K' ≃ₐ[K] K') (x : A), ‖act σ x‖ = ‖x‖
  act_algebraMap : ∀ (σ : K' ≃ₐ[K] K') (c : K'),
    act σ (algebraMap K' A c) = algebraMap K' A (σ c)

/-- Ultrametric subtraction norm bound in any seminormed additive group. -/
theorem norm_sub_le_max_ultra' {A : Type*} [SeminormedAddCommGroup A] [IsUltrametricDist A]
    (x y : A) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (by rw [norm_neg])

theorem UltrametricGAlgebra.norm_algebraMap {K K' A : Type*}
    [Field K] [NormedField K'] [Algebra K K']
    [NormedCommRing A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] [Algebra K' A]
    (GA : UltrametricGAlgebra K K' A) (c : K') :
    ‖algebraMap K' A c‖ = ‖c‖ := by
  have h := GA.norm_algebraMap_mul c 1
  rwa [mul_one, norm_one, mul_one] at h

theorem UltrametricGAlgebra.norm_natCast_le_one {K K' A : Type*}
    [Field K] [NormedField K'] [Algebra K K'] [IsUltrametricDist K']
    [NormedCommRing A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] [Algebra K' A]
    (GA : UltrametricGAlgebra K K' A) (n : ℕ) :
    ‖(n : A)‖ ≤ 1 := by
  rw [← map_natCast (algebraMap K' A), GA.norm_algebraMap]
  exact Section5.norm_natCast_le_one n

/-- Evaluate an integral power series `F : ℕ → K'` (`∀ n, ‖F n‖ ≤ 1`) at `x : A` (`‖x‖ < 1`). -/
def evalA {K' A : Type*} [NormedField K'] [NormedCommRing A] [Algebra K' A]
    (F : ℕ → K') (x : A) : A :=
  ∑' n : ℕ, algebraMap K' A (F n) * x ^ n

/-- Formal derivative `F'(x) = ∑' n, (n + 1) * F (n + 1) * x ^ n` evaluated at `x : A`. -/
def derivA {K' A : Type*} [NormedField K'] [NormedCommRing A] [Algebra K' A]
    (F : ℕ → K') (x : A) : A :=
  ∑' n : ℕ, algebraMap K' A (((n + 1 : ℕ) : K') * F (n + 1)) * x ^ n

theorem norm_pow_le_pow {A : Type*} [NormedCommRing A] [NormOneClass A] (x : A) (n : ℕ) :
    ‖x ^ n‖ ≤ ‖x‖ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg x))

theorem summable_evalA {K K' A : Type*} [Field K] [NormedField K'] [Algebra K K']
    [NormedCommRing A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] [Algebra K' A]
    (GA : UltrametricGAlgebra K K' A) {F : ℕ → K'} (hF : ∀ n, ‖F n‖ ≤ 1)
    {x : A} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => algebraMap K' A (F n) * x ^ n) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg x) hx)
  rw [GA.norm_algebraMap_mul]
  calc ‖F n‖ * ‖x ^ n‖ ≤ 1 * ‖x‖ ^ n :=
        mul_le_mul (hF n) (norm_pow_le_pow x n) (norm_nonneg _) zero_le_one
    _ = ‖x‖ ^ n := one_mul _

theorem summable_derivA {K K' A : Type*} [Field K] [NormedField K'] [Algebra K K']
    [IsUltrametricDist K']
    [NormedCommRing A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] [Algebra K' A]
    (GA : UltrametricGAlgebra K K' A) {F : ℕ → K'} (hF : ∀ n, ‖F n‖ ≤ 1)
    {x : A} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => algebraMap K' A (((n + 1 : ℕ) : K') * F (n + 1)) * x ^ n) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg x) hx)
  rw [GA.norm_algebraMap_mul, norm_mul]
  have hc : ‖((n + 1 : ℕ) : K')‖ * ‖F (n + 1)‖ ≤ 1 := by
    calc ‖((n + 1 : ℕ) : K')‖ * ‖F (n + 1)‖
        ≤ 1 * 1 := mul_le_mul (Section5.norm_natCast_le_one _) (hF _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc ‖((n + 1 : ℕ) : K')‖ * ‖F (n + 1)‖ * ‖x ^ n‖
      ≤ 1 * ‖x‖ ^ n := mul_le_mul hc (norm_pow_le_pow x n) (norm_nonneg _) zero_le_one
    _ = ‖x‖ ^ n := one_mul _

theorem UltrametricGAlgebra.act_continuous {K K' A : Type*}
    [Field K] [NormedField K'] [Algebra K K']
    [NormedCommRing A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] [Algebra K' A]
    (GA : UltrametricGAlgebra K K' A) (σ : K' ≃ₐ[K] K') :
    Continuous (GA.act σ) :=
  (Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, GA.act_isom]).continuous

theorem UltrametricGAlgebra.act_evalA {K K' A : Type*}
    [Field K] [NormedField K'] [Algebra K K']
    [NormedCommRing A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] [Algebra K' A]
    (GA : UltrametricGAlgebra K K' A) (σ : K' ≃ₐ[K] K')
    {F : ℕ → K'} (hF : ∀ n, ‖F n‖ ≤ 1) {x : A} (hx : ‖x‖ < 1) :
    GA.act σ (evalA F x) = evalA (mapSeriesCoeff σ F) (GA.act σ x) := by
  have hsum := summable_evalA GA hF hx
  have htsum := (hsum.hasSum.map (GA.act σ).toAddMonoidHom (GA.act_continuous σ)).tsum_eq
  rw [evalA, evalA]
  change (GA.act σ).toAddMonoidHom (∑' n : ℕ, algebraMap K' A (F n) * x ^ n) = _
  rw [← htsum]
  congr 1; ext n
  simp [mapSeriesCoeff, map_mul, map_pow, GA.act_algebraMap]

theorem UltrametricGAlgebra.act_derivA {K K' A : Type*}
    [Field K] [NormedField K'] [Algebra K K'] [IsUltrametricDist K']
    [NormedCommRing A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] [Algebra K' A]
    (GA : UltrametricGAlgebra K K' A) (σ : K' ≃ₐ[K] K')
    {F : ℕ → K'} (hF : ∀ n, ‖F n‖ ≤ 1) {x : A} (hx : ‖x‖ < 1) :
    GA.act σ (derivA F x) = derivA (mapSeriesCoeff σ F) (GA.act σ x) := by
  have hsum := summable_derivA GA hF hx
  have htsum := (hsum.hasSum.map (GA.act σ).toAddMonoidHom (GA.act_continuous σ)).tsum_eq
  rw [derivA, derivA]
  change (GA.act σ).toAddMonoidHom (∑' n : ℕ, _) = _
  rw [← htsum]
  congr 1; ext n
  simp [mapSeriesCoeff, map_mul, map_pow, map_natCast, GA.act_algebraMap]

/-- **Ultrametric Taylor Bound in `A`** (`paper.tex` line 672):
For any integral power series `F : ℕ → K'` (`∀ n, ‖F n‖ ≤ 1`) and `Y, δ : A` with
`‖Y‖ < 1`, `‖δ‖ < 1`:
`‖evalA F (Y + δ) - evalA F Y - derivA F Y * δ‖ ≤ ‖δ‖ ^ 2`. -/
theorem norm_evalA_taylor_le {K K' A : Type*}
    [Field K] [NormedField K'] [Algebra K K'] [IsUltrametricDist K']
    [NormedCommRing A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] [Algebra K' A]
    (GA : UltrametricGAlgebra K K' A) {F : ℕ → K'} (hF : ∀ n, ‖F n‖ ≤ 1)
    {Y δ : A} (hY : ‖Y‖ < 1) (hδ : ‖δ‖ < 1) :
    ‖evalA F (Y + δ) - evalA F Y - derivA F Y * δ‖ ≤ ‖δ‖ ^ 2 := by
  have hYδ : ‖Y + δ‖ < 1 := (IsUltrametricDist.norm_add_le_max Y δ).trans_lt (max_lt hY hδ)
  have hsum1 := summable_evalA GA hF hYδ
  have hsum2 := summable_evalA GA hF hY
  have hsum3 : Summable (fun n : ℕ => algebraMap K' A (((n + 1 : ℕ) : K') * F (n + 1)) * Y ^ n * δ) :=
    (summable_derivA GA hF hY).mul_right δ
  -- Express `evalA F (Y + δ) - evalA F Y - derivA F Y * δ` as a `tsum` starting at `m + 2`.
  have hdiff : evalA F (Y + δ) - evalA F Y - derivA F Y * δ =
      ∑' m : ℕ, algebraMap K' A (F (m + 2)) *
        ((Y + δ) ^ (m + 2) - Y ^ (m + 2) - ((m + 2 : ℕ) : A) * Y ^ (m + 1) * δ) := by
    have h12 : evalA F (Y + δ) - evalA F Y =
        ∑' n : ℕ, algebraMap K' A (F (n + 1)) * ((Y + δ) ^ (n + 1) - Y ^ (n + 1)) := by
      rw [evalA, evalA, ← hsum1.tsum_sub hsum2]
      have hsub := hsum1.sub hsum2
      rw [hsub.tsum_eq_zero_add]
      simp only [pow_zero, mul_one, sub_self, zero_add, ← mul_sub]
    have h12_sum : Summable (fun n : ℕ => algebraMap K' A (F (n + 1)) * ((Y + δ) ^ (n + 1) - Y ^ (n + 1))) := by
      have := (hsum1.sub hsum2).comp_injective Nat.succ_injective
      simpa only [Function.comp_def, ← mul_sub] using this
    have hmul_deriv : derivA F Y * δ =
        ∑' n : ℕ, algebraMap K' A (((n + 1 : ℕ) : K') * F (n + 1)) * Y ^ n * δ :=
      ((summable_derivA GA hF hY).hasSum.mul_right δ).tsum_eq.symm
    rw [h12, hmul_deriv, ← h12_sum.tsum_sub hsum3]
    have htot := h12_sum.sub hsum3
    rw [htot.tsum_eq_zero_add]
    have h0 : algebraMap K' A (F 1) * ((Y + δ) ^ 1 - Y ^ 1) -
        algebraMap K' A (((1 : ℕ) : K') * F 1) * Y ^ 0 * δ = 0 := by
      simp only [pow_one, pow_zero, Nat.cast_one, one_mul, mul_one]
      ring
    rw [h0, zero_add]
    congr 1; ext m
    rw [map_mul, map_natCast]
    ring
  rw [hdiff]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (sq_nonneg _) fun m => ?_
  rw [GA.norm_algebraMap_mul]
  -- Expand `(Y + δ)^(m + 2) - Y^(m + 2) - (m + 2) * Y^(m + 1) * δ` via binomial theorem!
  have hbinom : (Y + δ) ^ (m + 2) - Y ^ (m + 2) - ((m + 2 : ℕ) : A) * Y ^ (m + 1) * δ =
      ∑ k ∈ Finset.range (m + 1),
        δ ^ (k + 2) * Y ^ (m - k) * (((m + 2).choose (k + 2) : ℕ) : A) := by
    rw [add_comm Y δ, add_pow δ Y (m + 2), Finset.sum_range_succ', Finset.sum_range_succ']
    have hc1 : (m + 2).choose 1 = m + 2 := Nat.choose_one_right (m + 2)
    have hsub1 : m + 2 - 1 = m + 1 := by omega
    rw [hc1, hsub1]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hsum_eq : ∑ k ∈ Finset.range (m + 1),
        δ ^ (k + 1 + 1) * Y ^ (m + 2 - (k + 1 + 1)) * (((m + 2).choose (k + 1 + 1) : ℕ) : A) =
        ∑ k ∈ Finset.range (m + 1),
          δ ^ (k + 2) * Y ^ (m - k) * (((m + 2).choose (k + 2) : ℕ) : A) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : m + 2 - (k + 1 + 1) = m - k := by omega
      rw [hsub]
    rw [hsum_eq]
    ring
  rw [hbinom]
  have hsum_le : ‖∑ k ∈ Finset.range (m + 1),
      δ ^ (k + 2) * Y ^ (m - k) * (((m + 2).choose (k + 2) : ℕ) : A)‖ ≤ ‖δ‖ ^ 2 := by
    refine norm_finset_sum_le_of_forall_le (sq_nonneg _) fun k _ => ?_
    calc ‖δ ^ (k + 2) * Y ^ (m - k) * (((m + 2).choose (k + 2) : ℕ) : A)‖
        ≤ ‖δ ^ (k + 2) * Y ^ (m - k)‖ * ‖(((m + 2).choose (k + 2) : ℕ) : A)‖ := norm_mul_le _ _
      _ ≤ (‖δ ^ (k + 2)‖ * ‖Y ^ (m - k)‖) * 1 :=
          mul_le_mul (norm_mul_le _ _) (GA.norm_natCast_le_one _) (norm_nonneg _) (by positivity)
      _ ≤ (‖δ‖ ^ (k + 2) * ‖Y‖ ^ (m - k)) * 1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (norm_pow_le_pow δ (k + 2)) (norm_pow_le_pow Y (m - k))
              (norm_nonneg _) (by positivity)) zero_le_one
      _ = ‖δ‖ ^ 2 * (‖δ‖ ^ k * ‖Y‖ ^ (m - k)) := by rw [mul_one, pow_add]; ring
      _ ≤ ‖δ‖ ^ 2 * (1 * 1) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul (pow_le_one₀ (norm_nonneg δ) hδ.le) (pow_le_one₀ (norm_nonneg Y) hY.le)
              (by positivity) zero_le_one) (sq_nonneg _)
      _ = ‖δ‖ ^ 2 := by ring
  calc ‖F (m + 2)‖ * ‖∑ k ∈ Finset.range (m + 1),
          δ ^ (k + 2) * Y ^ (m - k) * (((m + 2).choose (k + 2) : ℕ) : A)‖
      ≤ 1 * ‖δ‖ ^ 2 := mul_le_mul (hF _) hsum_le (norm_nonneg _) zero_le_one
    _ = ‖δ‖ ^ 2 := one_mul _

/-- **Derivative Lipschitz bound in `A`**:
For any integral power series `F` (`∀ n, ‖F n‖ ≤ 1`) and `Y, δ : A` with `‖Y‖ < 1, ‖δ‖ < 1`:
`‖derivA F (Y + δ) - derivA F Y‖ ≤ ‖δ‖`. -/
theorem norm_derivA_sub_le {K K' A : Type*}
    [Field K] [NormedField K'] [Algebra K K'] [IsUltrametricDist K']
    [NormedCommRing A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] [Algebra K' A]
    (GA : UltrametricGAlgebra K K' A) {F : ℕ → K'} (hF : ∀ n, ‖F n‖ ≤ 1)
    {Y δ : A} (hY : ‖Y‖ < 1) (hδ : ‖δ‖ < 1) :
    ‖derivA F (Y + δ) - derivA F Y‖ ≤ ‖δ‖ := by
  have hYδ : ‖Y + δ‖ < 1 := (IsUltrametricDist.norm_add_le_max Y δ).trans_lt (max_lt hY hδ)
  have hsum1 := summable_derivA GA hF hYδ
  have hsum2 := summable_derivA GA hF hY
  rw [derivA, derivA, ← hsum1.tsum_sub hsum2]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg δ) fun n => ?_
  rw [← mul_sub, GA.norm_algebraMap_mul]
  have hc : ‖((n + 1 : ℕ) : K') * F (n + 1)‖ ≤ 1 := by
    rw [norm_mul]
    calc ‖((n + 1 : ℕ) : K')‖ * ‖F (n + 1)‖
        ≤ 1 * 1 := mul_le_mul (Section5.norm_natCast_le_one _) (hF _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rcases n with _ | n
  · simp
  · have hpow_sub : (Y + δ) ^ (n + 1) - Y ^ (n + 1) =
        δ * ∑ i ∈ Finset.range (n + 1), (Y + δ) ^ i * Y ^ (n - i) := by
      have h := geom_sum₂_mul (Y + δ) Y (n + 1)
      have hsub : Y + δ - Y = δ := by ring
      rw [hsub, mul_comm] at h
      exact h.symm
    have hsum_le : ‖∑ i ∈ Finset.range (n + 1), (Y + δ) ^ i * Y ^ (n - i)‖ ≤ 1 := by
      refine norm_finset_sum_le_of_forall_le zero_le_one fun i _ => ?_
      calc ‖(Y + δ) ^ i * Y ^ (n - i)‖
          ≤ ‖(Y + δ) ^ i‖ * ‖Y ^ (n - i)‖ := norm_mul_le _ _
        _ ≤ ‖Y + δ‖ ^ i * ‖Y‖ ^ (n - i) :=
            mul_le_mul (norm_pow_le_pow _ _) (norm_pow_le_pow _ _) (norm_nonneg _) (by positivity)
        _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (norm_nonneg _) hYδ.le)
            (pow_le_one₀ (norm_nonneg _) hY.le) (by positivity) zero_le_one
        _ = 1 := one_mul 1
    rw [hpow_sub]
    calc ‖((n + 1 + 1 : ℕ) : K') * F (n + 1 + 1)‖ *
          ‖δ * ∑ i ∈ Finset.range (n + 1), (Y + δ) ^ i * Y ^ (n - i)‖
        ≤ 1 * (‖δ‖ * 1) := mul_le_mul hc
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg δ)))
            (norm_nonneg _) zero_le_one
      _ = ‖δ‖ := by ring

/-- **Equation `(eq:cocyc)` (`paper.tex` lines 669–671)**:
For `Φ : A` (`‖Φ‖ < 1`) with `c_σ := evalA (G σ) Φ - act σ Φ` (`‖c_σ‖ < 1`) and
`u_σ := derivA (G σ) Φ`:
`act σ (c_τ) = c_{σ * τ} - c_σ + e_{σ, τ}` with
`‖e_{σ, τ}‖ ≤ ‖c_σ‖ * max ‖act σ (u_τ) - 1‖ ‖c_σ‖`! -/
theorem descent_eq_cocyc {K K' A : Type*}
    [Field K] [NormedField K'] [Algebra K K'] [IsUltrametricDist K']
    [NormedCommRing A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] [Algebra K' A]
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    (GA : UltrametricGAlgebra K K' A)
    {G : (K' ≃ₐ[K] K') → ℕ → K'} (hG : ∀ σ n, ‖G σ n‖ ≤ 1)
    {Φ : A} (hΦ : ‖Φ‖ < 1)
    (hcocyc : ∀ σ τ : K' ≃ₐ[K] K',
      evalA (G (σ * τ)) Φ = evalA (mapSeriesCoeff σ (G τ)) (evalA (G σ) Φ))
    (hc_lt1 : ∀ σ : K' ≃ₐ[K] K', ‖evalA (G σ) Φ - GA.act σ Φ‖ < 1) :
    ∃ e : (K' ≃ₐ[K] K') → (K' ≃ₐ[K] K') → A,
      (∀ σ τ : K' ≃ₐ[K] K',
        GA.act σ (evalA (G τ) Φ - GA.act τ Φ) =
          (evalA (G (σ * τ)) Φ - GA.act (σ * τ) Φ) - (evalA (G σ) Φ - GA.act σ Φ) + e σ τ) ∧
      (∀ σ τ : K' ≃ₐ[K] K',
        ‖e σ τ‖ ≤ ‖evalA (G σ) Φ - GA.act σ Φ‖ *
          max ‖GA.act σ (derivA (G τ) Φ) - 1‖ ‖evalA (G σ) Φ - GA.act σ Φ‖) := by
  let c : (K' ≃ₐ[K] K') → A := fun σ => evalA (G σ) Φ - GA.act σ Φ
  let u : (K' ≃ₐ[K] K') → A := fun σ => derivA (G σ) Φ
  let R : (K' ≃ₐ[K] K') → (K' ≃ₐ[K] K') → A := fun σ τ =>
    evalA (mapSeriesCoeff σ (G τ)) (GA.act σ Φ + c σ) -
      evalA (mapSeriesCoeff σ (G τ)) (GA.act σ Φ) -
      derivA (mapSeriesCoeff σ (G τ)) (GA.act σ Φ) * c σ
  let e : (K' ≃ₐ[K] K') → (K' ≃ₐ[K] K') → A := fun σ τ =>
    -((GA.act σ (u τ) - 1) * c σ + R σ τ)
  refine ⟨e, fun σ τ => ?_, fun σ τ => ?_⟩
  · have hsum_Gσ : GA.act σ Φ + c σ = evalA (G σ) Φ := by dsimp only [c]; ring
    have hact_ev : evalA (mapSeriesCoeff σ (G τ)) (GA.act σ Φ) = GA.act σ (evalA (G τ) Φ) :=
      (GA.act_evalA σ (hG τ) hΦ).symm
    have hact_dr : derivA (mapSeriesCoeff σ (G τ)) (GA.act σ Φ) = GA.act σ (u τ) :=
      (GA.act_derivA σ (hG τ) hΦ).symm
    have hmul_act : GA.act σ (GA.act τ Φ) = GA.act (σ * τ) Φ := by
      rw [map_mul]; rfl
    have hR : R σ τ = evalA (G (σ * τ)) Φ - GA.act σ (evalA (G τ) Φ) - GA.act σ (u τ) * c σ := by
      dsimp only [R]
      rw [hsum_Gσ, ← hcocyc σ τ, hact_ev, hact_dr]
    dsimp only [e]
    rw [hR, map_sub, hmul_act]
    dsimp only [c]
    ring
  · have hσGτ_le : ∀ n, ‖mapSeriesCoeff σ (G τ) n‖ ≤ 1 := fun n => by
      rw [mapSeriesCoeff, hiso_G]; exact hG τ n
    have hσΦ_lt1 : ‖GA.act σ Φ‖ < 1 := by rw [GA.act_isom]; exact hΦ
    have hR_le : ‖R σ τ‖ ≤ ‖c σ‖ ^ 2 :=
      norm_evalA_taylor_le GA hσGτ_le hσΦ_lt1 (hc_lt1 σ)
    dsimp only [e]
    rw [norm_neg]
    calc ‖(GA.act σ (u τ) - 1) * c σ + R σ τ‖
        ≤ max ‖(GA.act σ (u τ) - 1) * c σ‖ ‖R σ τ‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ max (‖GA.act σ (u τ) - 1‖ * ‖c σ‖) (‖c σ‖ * ‖c σ‖) :=
          max_le_max (norm_mul_le _ _) (by rw [← sq]; exact hR_le)
      _ = ‖c σ‖ * max ‖GA.act σ (u τ) - 1‖ ‖c σ‖ := by
          rw [mul_comm ‖GA.act σ (u τ) - 1‖ ‖c σ‖, mul_max_of_nonneg _ _ (norm_nonneg _)]

/-- **Step 2 One-Step Almost-Barycentre Contraction (`paper.tex` lines 674–679)**:
Given `Φ : A` (`‖Φ‖ < 1`), `γ > 0`, `β > 0`, `∀ σ, ‖c_σ(Φ)‖ ≤ exp (-γ)`,
`∀ σ, ‖u_σ(Φ) - 1‖ ≤ exp (-β)`, and `θ ∈ 𝒪_{K'}` with `λ = Tr_{K'/K}(θ) ≠ 0`,
`0 < addVal λ < min β γ / 4`, the shift
`z₁ = -λ⁻¹ ∑_τ τ(θ) c_τ(Φ)` satisfies:
1. `‖z₁‖ ≤ exp (-(γ - addVal λ))` (so `‖z₁‖ < 1` and `‖Φ + z₁‖ < 1`),
2. `∀ σ, ‖c_σ(Φ + z₁)‖ ≤ exp (-(γ + min β γ / 2))`,
3. `∀ σ, ‖u_σ(Φ + z₁) - 1‖ ≤ exp (-min β (γ - addVal λ))`! -/
theorem descent_step2_one_step {K K' A : Type*}
    [NormedField K] [NormedField K'] [Algebra K K'] [FiniteDimensional K K'] [IsGalois K K']
    [IsUltrametricDist K']
    [NormedCommRing A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] [Algebra K' A]
    (hiso_alg : ∀ x : K, ‖algebraMap K K' x‖ = ‖x‖)
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    (GA : UltrametricGAlgebra K K' A)
    {G : (K' ≃ₐ[K] K') → ℕ → K'} (hG : ∀ σ n, ‖G σ n‖ ≤ 1)
    {Φ : A} (hΦ : ‖Φ‖ < 1)
    (hcocyc : ∀ σ τ : K' ≃ₐ[K] K',
      evalA (G (σ * τ)) Φ = evalA (mapSeriesCoeff σ (G τ)) (evalA (G σ) Φ))
    {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hc_le : ∀ σ : K' ≃ₐ[K] K', ‖evalA (G σ) Φ - GA.act σ Φ‖ ≤ Real.exp (-γ))
    (hu_le : ∀ σ : K' ≃ₐ[K] K', ‖derivA (G σ) Φ - 1‖ ≤ Real.exp (-β))
    {θ : K'} (hθ_le : ‖θ‖ ≤ 1)
    (hlam_ne : Algebra.trace K K' θ ≠ 0)
    (hlam_pos : 0 < addVal (Algebra.trace K K' θ))
    (hlam_lt : addVal (Algebra.trace K K' θ) < min β γ / 4) :
    let lam := Algebra.trace K K' θ
    let z₁ : A := -(algebraMap K' A (algebraMap K K' lam)⁻¹) *
      ∑ τ : K' ≃ₐ[K] K', algebraMap K' A (τ θ) * (evalA (G τ) Φ - GA.act τ Φ)
    ‖z₁‖ ≤ Real.exp (-(γ - addVal lam)) ∧
    ‖z₁‖ < 1 ∧ ‖Φ + z₁‖ < 1 ∧
    (∀ σ : K' ≃ₐ[K] K', ‖evalA (G σ) (Φ + z₁) - GA.act σ (Φ + z₁)‖ ≤ Real.exp (-(γ + min β γ / 2))) ∧
    (∀ σ : K' ≃ₐ[K] K', ‖derivA (G σ) (Φ + z₁) - 1‖ ≤ Real.exp (-min β (γ - addVal lam))) := by
  intro lam z₁
  let c : (K' ≃ₐ[K] K') → A := fun σ => evalA (G σ) Φ - GA.act σ Φ
  let u : (K' ≃ₐ[K] K') → A := fun σ => derivA (G σ) Φ
  let η : ℝ := min β γ
  have hη_pos : 0 < η := lt_min hβ hγ
  have hη_le_β : η ≤ β := min_le_left β γ
  have hη_le_γ : η ≤ γ := min_le_right β γ
  have hc_lt1 : ∀ σ, ‖c σ‖ < 1 := fun σ =>
    (hc_le σ).trans_lt (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith))
  have hlam_inv_norm : ‖(algebraMap K K' lam)⁻¹‖ = Real.exp (addVal lam) := by
    rw [norm_inv, hiso_alg, norm_eq_exp_neg_addVal hlam_ne, ← Real.exp_neg, neg_neg]
  -- Bound `‖z₁‖ ≤ exp (-(γ - addVal lam))` and `< 1`.
  have hz₁_le : ‖z₁‖ ≤ Real.exp (-(γ - addVal lam)) := by
    dsimp only [z₁]
    rw [neg_mul, norm_neg, GA.norm_algebraMap_mul, hlam_inv_norm]
    have hsum_le : ‖∑ τ : K' ≃ₐ[K] K', algebraMap K' A (τ θ) * c τ‖ ≤ Real.exp (-γ) := by
      refine norm_finset_sum_le_of_forall_le (Real.exp_pos _).le fun τ _ => ?_
      rw [GA.norm_algebraMap_mul, hiso_G]
      calc ‖θ‖ * ‖c τ‖ ≤ 1 * Real.exp (-γ) :=
            mul_le_mul hθ_le (hc_le τ) (norm_nonneg _) zero_le_one
        _ = Real.exp (-γ) := one_mul _
    calc Real.exp (addVal lam) * ‖∑ τ : K' ≃ₐ[K] K', algebraMap K' A (τ θ) * c τ‖
        ≤ Real.exp (addVal lam) * Real.exp (-γ) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
      _ = Real.exp (-(γ - addVal lam)) := by rw [← Real.exp_add]; congr 1; ring
  have hz₁_lt1 : ‖z₁‖ < 1 :=
    hz₁_le.trans_lt (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith))
  have hΦz₁_lt1 : ‖Φ + z₁‖ < 1 :=
    (IsUltrametricDist.norm_add_le_max Φ z₁).trans_lt (max_lt hΦ hz₁_lt1)
  -- Apply `descent_eq_cocyc`!
  obtain ⟨e, he_eq, he_norm⟩ := descent_eq_cocyc hiso_G GA hG hΦ hcocyc hc_lt1
  refine ⟨hz₁_le, hz₁_lt1, hΦz₁_lt1, fun σ => ?_, fun σ => ?_⟩
  · -- Compute `GA.act σ z₁ = z₁ + c σ - E σ` where `E σ = lam⁻¹ * ∑ τ, (σ * τ) θ * e σ τ`.
    let Eσ : A := algebraMap K' A (algebraMap K K' lam)⁻¹ *
      ∑ τ : K' ≃ₐ[K] K', algebraMap K' A ((σ * τ) θ) * e σ τ
    have hact_z₁ : GA.act σ z₁ = z₁ + c σ - Eσ := by
      dsimp only [z₁, Eσ]
      rw [map_mul, map_neg, GA.act_algebraMap, map_inv₀, AlgEquiv.commutes, map_sum]
      have hsum_act : ∑ τ : K' ≃ₐ[K] K', GA.act σ (algebraMap K' A (τ θ) * c τ) =
          (∑ τ : K' ≃ₐ[K] K', algebraMap K' A (τ θ) * c τ) -
          algebraMap K' A (algebraMap K K' lam) * c σ +
          (∑ τ : K' ≃ₐ[K] K', algebraMap K' A ((σ * τ) θ) * e σ τ) := by
        have hstep : ∀ τ : K' ≃ₐ[K] K',
            GA.act σ (algebraMap K' A (τ θ) * c τ) =
              algebraMap K' A ((σ * τ) θ) * c (σ * τ) -
              algebraMap K' A ((σ * τ) θ) * c σ +
              algebraMap K' A ((σ * τ) θ) * e σ τ := fun τ => by
          rw [map_mul, GA.act_algebraMap, he_eq σ τ]
          change algebraMap K' A ((σ * τ) θ) * (c (σ * τ) - c σ + e σ τ) = _
          ring
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        congr 1
        congr 1
        · exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)
        · rw [← Finset.sum_mul, ← map_sum,
            Fintype.sum_equiv (Equiv.mulLeft σ) (fun τ => (σ * τ) θ) (fun τ => τ θ) (fun _ => rfl),
            ← trace_eq_sum_automorphisms θ]
      rw [hsum_act]
      have hlam_cancel : algebraMap K' A (algebraMap K K' lam)⁻¹ *
          algebraMap K' A (algebraMap K K' lam) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ ((map_ne_zero (algebraMap K K')).mpr hlam_ne), map_one]
      calc -(algebraMap K' A (algebraMap K K' lam)⁻¹) *
            ((∑ τ : K' ≃ₐ[K] K', algebraMap K' A (τ θ) * c τ) -
              algebraMap K' A (algebraMap K K' lam) * c σ +
              ∑ τ : K' ≃ₐ[K] K', algebraMap K' A ((σ * τ) θ) * e σ τ)
          = -(algebraMap K' A (algebraMap K K' lam)⁻¹) *
              (∑ τ : K' ≃ₐ[K] K', algebraMap K' A (τ θ) * c τ) +
            (algebraMap K' A (algebraMap K K' lam)⁻¹ * algebraMap K' A (algebraMap K K' lam)) * c σ -
            algebraMap K' A (algebraMap K K' lam)⁻¹ *
              (∑ τ : K' ≃ₐ[K] K', algebraMap K' A ((σ * τ) θ) * e σ τ) := by ring
        _ = -(algebraMap K' A (algebraMap K K' lam)⁻¹) *
              (∑ τ : K' ≃ₐ[K] K', algebraMap K' A (τ θ) * c τ) + c σ -
            algebraMap K' A (algebraMap K K' lam)⁻¹ *
              (∑ τ : K' ≃ₐ[K] K', algebraMap K' A ((σ * τ) θ) * e σ τ) := by
            rw [hlam_cancel, one_mul]
    -- Exact identity (`paper.tex` line 676):
    -- `c_σ(Φ + z₁) = (u_σ - 1) * z₁ + (G_σ(Φ + z₁) - G_σ(Φ) - u_σ * z₁) + Eσ`.
    have hc_new : evalA (G σ) (Φ + z₁) - GA.act σ (Φ + z₁) =
        (u σ - 1) * z₁ + (evalA (G σ) (Φ + z₁) - evalA (G σ) Φ - u σ * z₁) + Eσ := by
      rw [map_add, hact_z₁]
      dsimp only [c]
      ring
    rw [hc_new]
    -- Bound each of the 3 terms by `Real.exp (-(γ + η / 2))`!
    have ht1 : ‖(u σ - 1) * z₁‖ ≤ Real.exp (-(γ + η / 2)) := by
      calc ‖(u σ - 1) * z₁‖ ≤ ‖u σ - 1‖ * ‖z₁‖ := norm_mul_le _ _
        _ ≤ Real.exp (-β) * Real.exp (-(γ - addVal lam)) :=
            mul_le_mul (hu_le σ) hz₁_le (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (-(γ + β - addVal lam)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(γ + η / 2)) := Real.exp_le_exp.mpr (by linarith)
    have ht2 : ‖evalA (G σ) (Φ + z₁) - evalA (G σ) Φ - u σ * z₁‖ ≤ Real.exp (-(γ + η / 2)) := by
      calc ‖evalA (G σ) (Φ + z₁) - evalA (G σ) Φ - u σ * z₁‖
          ≤ ‖z₁‖ ^ 2 := norm_evalA_taylor_le GA (hG σ) hΦ hz₁_lt1
        _ ≤ (Real.exp (-(γ - addVal lam))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz₁_le 2
        _ = Real.exp (-(2 * (γ - addVal lam))) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ Real.exp (-(γ + η / 2)) := Real.exp_le_exp.mpr (by linarith)
    have ht3 : ‖Eσ‖ ≤ Real.exp (-(γ + η / 2)) := by
      dsimp only [Eσ]
      rw [GA.norm_algebraMap_mul, hlam_inv_norm]
      have hEsum : ‖∑ τ : K' ≃ₐ[K] K', algebraMap K' A ((σ * τ) θ) * e σ τ‖ ≤
          Real.exp (-(γ + η)) := by
        refine norm_finset_sum_le_of_forall_le (Real.exp_pos _).le fun τ _ => ?_
        rw [GA.norm_algebraMap_mul, hiso_G]
        have huτ : ‖GA.act σ (u τ) - 1‖ ≤ Real.exp (-β) := by
          have : GA.act σ (u τ) - 1 = GA.act σ (u τ - 1) := by rw [map_sub, map_one]
          rw [this, GA.act_isom]
          exact hu_le τ
        have he_le : ‖e σ τ‖ ≤ Real.exp (-(γ + η)) := by
          calc ‖e σ τ‖ ≤ ‖c σ‖ * max ‖GA.act σ (u τ) - 1‖ ‖c σ‖ := he_norm σ τ
            _ ≤ Real.exp (-γ) * max (Real.exp (-β)) (Real.exp (-γ)) :=
                mul_le_mul (hc_le σ) (max_le_max huτ (hc_le σ)) (by positivity) (Real.exp_pos _).le
            _ ≤ Real.exp (-γ) * Real.exp (-η) :=
                mul_le_mul_of_nonneg_left
                  (max_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith)))
                  (Real.exp_pos _).le
            _ = Real.exp (-(γ + η)) := by rw [← Real.exp_add]; congr 1; ring
        calc ‖θ‖ * ‖e σ τ‖ ≤ 1 * Real.exp (-(γ + η)) :=
              mul_le_mul hθ_le he_le (norm_nonneg _) zero_le_one
          _ = Real.exp (-(γ + η)) := one_mul _
      calc Real.exp (addVal lam) * ‖∑ τ : K' ≃ₐ[K] K', algebraMap K' A ((σ * τ) θ) * e σ τ‖
          ≤ Real.exp (addVal lam) * Real.exp (-(γ + η)) :=
            mul_le_mul_of_nonneg_left hEsum (Real.exp_pos _).le
        _ = Real.exp (-(γ + η - addVal lam)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(γ + η / 2)) := Real.exp_le_exp.mpr (by linarith)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht1 ht2)) ht3)
  · -- Bound `‖u_σ(Φ + z₁) - 1‖ ≤ Real.exp (-min β (γ - addVal lam))`!
    have hsplit : derivA (G σ) (Φ + z₁) - 1 =
        (derivA (G σ) Φ - 1) + (derivA (G σ) (Φ + z₁) - derivA (G σ) Φ) := by ring
    rw [hsplit]
    have hdiff_le : ‖derivA (G σ) (Φ + z₁) - derivA (G σ) Φ‖ ≤ Real.exp (-(γ - addVal lam)) :=
      (norm_derivA_sub_le GA (hG σ) hΦ hz₁_lt1).trans hz₁_le
    calc ‖(derivA (G σ) Φ - 1) + (derivA (G σ) (Φ + z₁) - derivA (G σ) Φ)‖
        ≤ max ‖derivA (G σ) Φ - 1‖ ‖derivA (G σ) (Φ + z₁) - derivA (G σ) Φ‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ ≤ max (Real.exp (-β)) (Real.exp (-(γ - addVal lam))) := max_le_max (hu_le σ) hdiff_le
      _ ≤ Real.exp (-min β (γ - addVal lam)) :=
          max_le (Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _)))
            (Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _)))

/-- **Ultrametric Cauchy sequence criterion**: if `‖f (k + 1) - f k‖ ≤ C * q ^ k` with `0 ≤ q < 1`,
then `f` is Cauchy, and for every `m ≤ n`, `‖f n - f m‖ ≤ C * q ^ m`! -/
theorem cauchySeq_of_ultra_geom_succ {A : Type*} [SeminormedAddCommGroup A] [IsUltrametricDist A]
    {f : ℕ → A} {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ k : ℕ, ‖f (k + 1) - f k‖ ≤ C * q ^ k) :
    CauchySeq f ∧ ∀ m n : ℕ, m ≤ n → ‖f n - f m‖ ≤ C * q ^ m := by
  have hbound : ∀ m n : ℕ, m ≤ n → ‖f n - f m‖ ≤ C * q ^ m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp [mul_nonneg hC (pow_nonneg hq0 m)]
    | succ n hmn ih =>
      have hrew : f (n + 1) - f m = (f (n + 1) - f n) + (f n - f m) := by abel
      rw [hrew]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
      exact (hstep n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le hmn) hC)
  refine ⟨?_, hbound⟩
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C * q ^ N < ε := by
    by_cases hC0 : C = 0
    · exact ⟨0, by simp [hC0, hε]⟩
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hCpos) hq1
      exact ⟨N, (lt_div_iff₀' hCpos).mp hN⟩
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  rcases le_total m n with hmn | hnm
  · rw [norm_sub_rev]
    calc ‖f n - f m‖ ≤ C * q ^ m := hbound m n hmn
      _ ≤ C * q ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le hm) hC
      _ < ε := hN
  · calc ‖f m - f n‖ ≤ C * q ^ n := hbound n m hnm
      _ ≤ C * q ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le hn) hC
      _ < ε := hN

/-- Continuity of `evalA F` on any closed ball `{x : A | ‖x‖ ≤ r}` with `r < 1`
(in fact `1`-Lipschitz: `‖evalA F x - evalA F y‖ ≤ ‖x - y‖`!). -/
theorem norm_evalA_sub_le {K K' A : Type*}
    [Field K] [NormedField K'] [Algebra K K']
    [NormedCommRing A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] [Algebra K' A]
    (GA : UltrametricGAlgebra K K' A) {F : ℕ → K'} (hF : ∀ n, ‖F n‖ ≤ 1)
    {x y : A} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖evalA F x - evalA F y‖ ≤ ‖x - y‖ := by
  have hsum1 := summable_evalA GA hF hx
  have hsum2 := summable_evalA GA hF hy
  rw [evalA, evalA, ← hsum1.tsum_sub hsum2]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n => ?_
  rw [← mul_sub, GA.norm_algebraMap_mul]
  rcases n with _ | n
  · simp
  · have hpow_sub : x ^ (n + 1) - y ^ (n + 1) =
        (x - y) * ∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i) := by
      rw [mul_comm, ← geom_sum₂_mul x y (n + 1)]
      rfl
    have hsum_le : ‖∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i)‖ ≤ 1 := by
      refine norm_finset_sum_le_of_forall_le zero_le_one fun i _ => ?_
      calc ‖x ^ i * y ^ (n - i)‖ ≤ ‖x ^ i‖ * ‖y ^ (n - i)‖ := norm_mul_le _ _
        _ ≤ ‖x‖ ^ i * ‖y‖ ^ (n - i) :=
            mul_le_mul (norm_pow_le_pow _ _) (norm_pow_le_pow _ _) (norm_nonneg _) (by positivity)
        _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (norm_nonneg _) hx.le)
            (pow_le_one₀ (norm_nonneg _) hy.le) (by positivity) zero_le_one
        _ = 1 := one_mul 1
    rw [hpow_sub]
    calc ‖F (n + 1)‖ * ‖(x - y) * ∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i)‖
        ≤ 1 * (‖x - y‖ * 1) := mul_le_mul (hF _)
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)))
            (norm_nonneg _) zero_le_one
      _ = ‖x - y‖ := by ring

/-- **Unified Step 2 Iteration Theorem (`paper.tex` lines 680 & 682)**:
Iterates `descent_step2_one_step` in ANY `UltrametricGAlgebra K K' A` using Lemma 5.5
(`almost_purity_small_trace`), converging to a fixed point `Φ ∈ A` with
`‖Φ‖ < 1`, `‖Φ - Φ₀‖ ≤ Real.exp (-(γ₀ - δ_tr))`, and `∀ σ, act σ Φ = evalA (G σ) Φ`!
Used verbatim for BOTH Theorem 5.6(1) (`A = K'`, `Φ₀ = 0`) and Theorem 5.6(2)
(`A = TateAlgebra K' ρ`, `Φ₀ = X`)! -/
theorem descent_step2_iterate {K K' A : Type*}
    [NormedField K] [CharP K p] [PerfectField K] [IsUltrametricDist K]
    [NormedField K'] [Algebra K K'] [FiniteDimensional K K'] [IsGalois K K'] [IsUltrametricDist K']
    [NormedCommRing A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] [Algebra K' A]
    (hiso_alg : ∀ x : K, ‖algebraMap K K' x‖ = ‖x‖)
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    {t : K} (ht : ‖t‖ = Real.exp (-1))
    (GA : UltrametricGAlgebra K K' A)
    {G : (K' ≃ₐ[K] K') → ℕ → K'} (hG : ∀ σ n, ‖G σ n‖ ≤ 1)
    (hcocyc : ∀ (σ τ : K' ≃ₐ[K] K') (Ψ : A), ‖Ψ‖ < 1 →
      evalA (G (σ * τ)) Ψ = evalA (mapSeriesCoeff σ (G τ)) (evalA (G σ) Ψ))
    {Φ₀ : A} (hΦ₀ : ‖Φ₀‖ < 1)
    {γ₀ β_star δ_tr : ℝ}
    (hβ_pos : 0 < β_star) (_hβ_le_γ : β_star ≤ γ₀)
    (hδ_pos : 0 < δ_tr) (hδ_le : δ_tr ≤ β_star / 4) (hβ_le_sub : β_star ≤ γ₀ - δ_tr)
    (hc₀ : ∀ σ : K' ≃ₐ[K] K', ‖evalA (G σ) Φ₀ - GA.act σ Φ₀‖ ≤ Real.exp (-γ₀))
    (hu₀ : ∀ σ : K' ≃ₐ[K] K', ‖derivA (G σ) Φ₀ - 1‖ ≤ Real.exp (-β_star)) :
    ∃ Φ : A, ‖Φ‖ < 1 ∧ ‖Φ - Φ₀‖ ≤ Real.exp (-(γ₀ - δ_tr)) ∧
      ∀ σ : K' ≃ₐ[K] K', GA.act σ Φ = evalA (G σ) Φ := by
  -- Use Lemma 5.5 (`almost_purity_small_trace`) ONCE to fix a single `θ ∈ 𝒪_{K'}` with
  -- `0 < addVal (Tr θ) < δ_tr` (since `δ_tr ≤ β_star / 4 ≤ min β_star γ_k / 4` for ALL `k`!).
  have hdense : ∃ x : K, x ≠ 0 ∧ 0 < addVal x ∧ addVal x < δ_tr := by
    obtain ⟨q, hq, hq_pos, hq_lt⟩ := exists_zinvp_in_Ioo (p := p) hδ_pos
    obtain ⟨x, hx0, hxn⟩ := exists_elem_norm_eq_exp_neg_zinvp (p := p) ht hq
    have hval : addVal x = (q : ℝ) := ((norm_eq_exp_neg_iff _).mp hxn).2
    exact ⟨x, hx0, hval ▸ hq_pos, hval ▸ hq_lt⟩
  obtain ⟨θ, hθ_le, hlam_ne, hlam_pos, hlam_lt⟩ :=
    almost_purity_small_trace (p := p) hiso_alg hδ_pos hdense
  let lam := Algebra.trace K K' θ
  -- Define the iteration `Φ_k` by recursion: `Φ_{k+1} = Φ_k + z₁(Φ_k)`.
  let step : A → A := fun Ψ =>
    Ψ + (-(algebraMap K' A (algebraMap K K' lam)⁻¹) *
      ∑ τ : K' ≃ₐ[K] K', algebraMap K' A (τ θ) * (evalA (G τ) Ψ - GA.act τ Ψ))
  let Φseq : ℕ → A := fun k => step^[k] Φ₀
  let γ : ℕ → ℝ := fun k => γ₀ + (k : ℝ) * (β_star / 2)
  -- Prove by induction the invariants at every `k : ℕ`:
  -- `‖Φseq k‖ < 1`, `∀ σ, ‖c_σ(Φseq k)‖ ≤ exp (-γ k)`, `∀ σ, ‖u_σ(Φseq k) - 1‖ ≤ exp (-β_star)`,
  -- and `‖Φseq (k + 1) - Φseq k‖ ≤ exp (-(γ k - δ_tr))`.
  have hinv : ∀ k : ℕ, ‖Φseq k‖ < 1 ∧
      (∀ σ : K' ≃ₐ[K] K', ‖evalA (G σ) (Φseq k) - GA.act σ (Φseq k)‖ ≤ Real.exp (-γ k)) ∧
      (∀ σ : K' ≃ₐ[K] K', ‖derivA (G σ) (Φseq k) - 1‖ ≤ Real.exp (-β_star)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hΦ₀, ?_, hu₀⟩
      simpa [Φseq, γ] using hc₀
    | succ k ih =>
      rcases ih with ⟨hΦk, hck, huk⟩
      have hγk_ge : β_star ≤ γ k := by
        dsimp only [γ]
        have : (0 : ℝ) ≤ (k : ℝ) * (β_star / 2) := by positivity
        linarith
      have hγk_pos : 0 < γ k := lt_of_lt_of_le hβ_pos hγk_ge
      have hmin_eq : min β_star (γ k) = β_star := min_eq_left hγk_ge
      have hlam_lt_k : addVal lam < min β_star (γ k) / 4 := by
        rw [hmin_eq]
        exact hlam_lt.trans_le hδ_le
      have hstep_k := descent_step2_one_step hiso_alg hiso_G GA hG hΦk
        (fun σ τ => hcocyc σ τ (Φseq k) hΦk) hγk_pos hβ_pos hck huk hθ_le hlam_ne hlam_pos hlam_lt_k
      have hΦsucc : Φseq (k + 1) = step (Φseq k) := Function.iterate_succ_apply' step k Φ₀
      rw [hΦsucc]
      refine ⟨hstep_k.2.2.1, fun σ => ?_, fun σ => ?_⟩
      · have h1 := hstep_k.2.2.2.1 σ
        rw [hmin_eq] at h1
        have hγsucc : γ (k + 1) = γ k + β_star / 2 := by
          dsimp only [γ]; push_cast; ring
        rw [hγsucc]
        exact h1
      · have h2 := hstep_k.2.2.2.2 σ
        have hmin2 : min β_star (γ k - addVal lam) = β_star := by
          apply min_eq_left
          have : (0 : ℝ) ≤ (k : ℝ) * (β_star / 2) := by positivity
          dsimp only [γ]
          linarith
        rw [hmin2] at h2
        exact h2
  -- Geometric shift bound: `‖Φseq (k + 1) - Φseq k‖ ≤ exp (-(γ₀ - δ_tr)) * (exp (-β_star / 2)) ^ k`.
  have hshift : ∀ k : ℕ, ‖Φseq (k + 1) - Φseq k‖ ≤
      Real.exp (-(γ₀ - δ_tr)) * (Real.exp (-(β_star / 2))) ^ k := by
    intro k
    rcases hinv k with ⟨hΦk, hck, huk⟩
    have hγk_ge : β_star ≤ γ k := by
      dsimp only [γ]
      have : (0 : ℝ) ≤ (k : ℝ) * (β_star / 2) := by positivity
      linarith
    have hmin_eq : min β_star (γ k) = β_star := min_eq_left hγk_ge
    have hstep_k := descent_step2_one_step hiso_alg hiso_G GA hG hΦk
      (fun σ τ => hcocyc σ τ (Φseq k) hΦk) (lt_of_lt_of_le hβ_pos hγk_ge) hβ_pos
      hck huk hθ_le hlam_ne hlam_pos (by rw [hmin_eq]; exact hlam_lt.trans_le hδ_le)
    have hΦsucc : Φseq (k + 1) - Φseq k =
        -(algebraMap K' A (algebraMap K K' lam)⁻¹) *
          ∑ τ : K' ≃ₐ[K] K', algebraMap K' A (τ θ) * (evalA (G τ) (Φseq k) - GA.act τ (Φseq k)) := by
      have hsucc : Φseq (k + 1) = step (Φseq k) := Function.iterate_succ_apply' step k Φ₀
      rw [hsucc]
      dsimp only [step]
      ring
    rw [hΦsucc]
    calc ‖_‖ ≤ Real.exp (-(γ k - addVal lam)) := hstep_k.1
      _ ≤ Real.exp (-(γ k - δ_tr)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(γ₀ - δ_tr)) * (Real.exp (-(β_star / 2))) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; dsimp only [γ]; ring
  -- Apply `cauchySeq_of_ultra_geom_succ` and `CompleteSpace A`!
  have hq_lt1 : Real.exp (-(β_star / 2)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  obtain ⟨hcauchy, hdist_bound⟩ := cauchySeq_of_ultra_geom_succ
    (Real.exp_pos _).le (Real.exp_pos _).le hq_lt1 hshift
  obtain ⟨Φ, hΦ_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- Show `‖Φ - Φ₀‖ ≤ Real.exp (-(γ₀ - δ_tr))` and `‖Φ‖ < 1`.
  have hdiff_le : ‖Φ - Φ₀‖ ≤ Real.exp (-(γ₀ - δ_tr)) := by
    have htend : Tendsto (fun n : ℕ => ‖Φseq n - Φ₀‖) atTop (nhds ‖Φ - Φ₀‖) :=
      (hΦ_lim.sub tendsto_const_nhds).norm
    exact le_of_tendsto htend (Eventually.of_forall fun n => by
      have h := hdist_bound 0 n (Nat.zero_le n)
      simpa only [pow_zero, mul_one, Φseq, Function.iterate_zero, id_eq] using h)
  have hΦ_lt1 : ‖Φ‖ < 1 := by
    have h1 : Real.exp (-(γ₀ - δ_tr)) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    have hrew : Φ = Φ₀ + (Φ - Φ₀) := by ring
    rw [hrew]
    exact (IsUltrametricDist.norm_add_le_max Φ₀ (Φ - Φ₀)).trans_lt
      (max_lt hΦ₀ (hdiff_le.trans_lt h1))
  refine ⟨Φ, hΦ_lt1, hdiff_le, fun σ => ?_⟩
  -- Pass `‖evalA (G σ) (Φseq k) - GA.act σ (Φseq k)‖ ≤ exp (-γ k) → 0` to the limit!
  have hev_lim : Tendsto (fun k : ℕ => evalA (G σ) (Φseq k)) atTop (nhds (evalA (G σ) Φ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendsto_nhds] at hΦ_lim
    filter_upwards [hΦ_lim ε hε] with k hk
    rw [dist_eq_norm] at hk ⊢
    exact (norm_evalA_sub_le GA (hG σ) (hinv k).1 hΦ_lt1).trans_lt hk
  have hact_lim : Tendsto (fun k : ℕ => GA.act σ (Φseq k)) atTop (nhds (GA.act σ Φ)) :=
    (GA.act_continuous σ).continuousAt.tendsto.comp hΦ_lim
  have hdiff_lim : Tendsto (fun k : ℕ => evalA (G σ) (Φseq k) - GA.act σ (Φseq k))
      atTop (nhds (evalA (G σ) Φ - GA.act σ Φ)) := hev_lim.sub hact_lim
  have hzero_lim : Tendsto (fun k : ℕ => evalA (G σ) (Φseq k) - GA.act σ (Φseq k))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => (hinv k).2.1 σ) ?_
    have hrew : (fun k : ℕ => Real.exp (-γ k)) =
        (fun k : ℕ => Real.exp (-γ₀) * (Real.exp (-(β_star / 2))) ^ k) := by
      ext k; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp only [γ]; ring
    rw [hrew]
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hq_lt1).const_mul (Real.exp (-γ₀))
  have hsub0 : evalA (G σ) Φ - GA.act σ Φ = 0 := tendsto_nhds_unique hdiff_lim hzero_lim
  exact (sub_eq_zero.mp hsub0).symm

/-- Trivial `UltrametricGAlgebra K K' K'` instance on `A = K'` itself. -/
def ultrametricGAlgebraSelf {K K' : Type*}
    [Field K] [NormedField K'] [Algebra K K'] [CompleteSpace K'] [IsUltrametricDist K']
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖) :
    UltrametricGAlgebra K K' K' where
  norm_algebraMap_mul := fun c x => by simp [norm_mul]
  act :=
    { toFun := fun σ => σ.toRingEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  act_isom := fun σ x => hiso_G σ x
  act_algebraMap := fun _ _ => rfl

/-- **Theorem 5.6(1) (`thm:descent`, part 1 — Existence of a `K`-point)** (`paper.tex` lines 658, 680):
Every open disc `D` with semilinear `G`-action over `K'/K` has a `K`-point `z_* ∈ 𝔪_{K'}`
(`∀ σ : K' ≃ₐ[K] K', σ z_* = G_σ(z_*)`)! -/
theorem thm_descent_exists_KPoint {K K' : Type*}
    [NormedField K] [CharP K p] [PerfectField K] [IsUltrametricDist K]
    [NormedField K'] [CharP K' p] [Algebra K K'] [FiniteDimensional K K'] [IsGalois K K']
    [CompleteSpace K'] [IsUltrametricDist K']
    (hiso_alg : ∀ x : K, ‖algebraMap K K' x‖ = ‖x‖)
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    {t : K} (ht : ‖t‖ = Real.exp (-1))
    (TU : TameUniformizer p K K' t)
    (D : SemilinearOpenDisc K K') :
    ∃ z_star : K', D.IsKPoint z_star := by
  -- Step 1: linear normalization!
  obtain ⟨a, ha_ne, ha_lt1, ha_gt_c, _, _, _, hu'_lt1, _⟩ :=
    descent_step1_linear_normalization (p := p) hiso_alg hiso_G ht TU D one_pos
  let D' := D.rescale hiso_G ha_ne ha_lt1 ha_gt_c
  -- Compute initial positive valuations `γ₀` (from `max_σ ‖D'.G σ 0‖ < 1`) and `β₀` (from `max_σ ‖D'.G σ 1 - 1‖ < 1`).
  let Mc : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun σ : K' ≃ₐ[K] K' => ‖D'.G σ 0‖)
  let Mb : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun σ : K' ≃ₐ[K] K' => ‖D'.G σ 1 - 1‖)
  have hMc_lt1 : Mc < 1 := by
    rw [Finset.sup'_lt_iff]; exact fun σ _ => D'.coeff_zero_lt_one σ
  have hMb_lt1 : Mb < 1 := by
    rw [Finset.sup'_lt_iff]; exact fun σ _ => hu'_lt1 σ
  let γ₀ : ℝ := -Real.log (max Mc (1 / 2))
  let β₀ : ℝ := -Real.log (max Mb (1 / 2))
  have hγ₀_pos : 0 < γ₀ := by
    have hpos : 0 < max Mc (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hlt1 : max Mc (1 / 2) < 1 := max_lt hMc_lt1 (by norm_num)
    linarith [Real.log_neg hpos hlt1]
  have hβ₀_pos : 0 < β₀ := by
    have hpos : 0 < max Mb (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hlt1 : max Mb (1 / 2) < 1 := max_lt hMb_lt1 (by norm_num)
    linarith [Real.log_neg hpos hlt1]
  let β_star : ℝ := min β₀ (3 / 4 * γ₀)
  have hβ_pos : 0 < β_star := lt_min hβ₀_pos (by linarith)
  have hβ_le_γ : β_star ≤ γ₀ := (min_le_right _ _).trans (by linarith)
  have hβ_le_sub : β_star ≤ γ₀ - β_star / 4 := by
    have : β_star ≤ 3 / 4 * γ₀ := min_le_right _ _
    linarith
  let GA := ultrametricGAlgebraSelf hiso_G
  have hc₀ : ∀ σ : K' ≃ₐ[K] K', ‖evalA (D'.G σ) (0 : K') - GA.act σ 0‖ ≤ Real.exp (-γ₀) := by
    intro σ
    have hev0 : evalA (D'.G σ) (0 : K') = D'.G σ 0 := by
      rw [evalA, tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
      simp
    rw [hev0, map_zero, sub_zero]
    have hpos : 0 < max Mc (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have h1 : Real.exp (-γ₀) = max Mc (1 / 2) := by
      dsimp only [γ₀]; rw [neg_neg, Real.exp_log hpos]
    rw [h1]
    exact (Finset.le_sup' (fun τ : K' ≃ₐ[K] K' => ‖D'.G τ 0‖) (Finset.mem_univ σ)).trans (le_max_left _ _)
  have hu₀ : ∀ σ : K' ≃ₐ[K] K', ‖derivA (D'.G σ) (0 : K') - 1‖ ≤ Real.exp (-β_star) := by
    intro σ
    have hdr0 : derivA (D'.G σ) (0 : K') = D'.G σ 1 := by
      rw [derivA, tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
      simp
    rw [hdr0]
    have hpos : 0 < max Mb (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have h1 : Real.exp (-β₀) = max Mb (1 / 2) := by
      dsimp only [β₀]; rw [neg_neg, Real.exp_log hpos]
    calc ‖D'.G σ 1 - 1‖
        ≤ Mb := Finset.le_sup' (fun τ : K' ≃ₐ[K] K' => ‖D'.G τ 1 - 1‖) (Finset.mem_univ σ)
      _ ≤ Real.exp (-β₀) := by rw [h1]; exact le_max_left _ _
      _ ≤ Real.exp (-β_star) := Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _))
  -- Run Step 2 iteration in `A = K'`!
  obtain ⟨z', hz'_lt1, _, hz'_fix⟩ :=
    descent_step2_iterate (p := p) hiso_alg hiso_G ht GA D'.coeff_le_one
      (fun σ τ z hz => D'.cocycle σ τ z hz)
      (by simp) hβ_pos hβ_le_γ (by positivity : 0 < β_star / 4) le_rfl hβ_le_sub hc₀ hu₀
  exact ⟨a * z', D.rescale_isKPoint hiso_G ha_ne ha_lt1 ha_gt_c ⟨hz'_lt1, hz'_fix⟩⟩

end Step2AlmostBarycentre

/-! ## Section 5.9: Genuine Tate Algebra `K'⟨x / ϖ_ρ⟩` and Theorem 5.6(2) -/

section TateAlgebraAndPart2

variable {p : ℕ} [Fact p.Prime]

/-- The Tate algebra `K'⟨x / ϖ_ρ⟩` of power series `∑_{n ≥ 0} c_n X^n` converging on the
closed disc `{‖x‖ ≤ Real.exp (-ρ)}` (`‖c_n‖ * (Real.exp (-ρ)) ^ n → 0`), equipped with the
Gauss norm `‖f‖_ρ = ⨆ n, ‖f.coeff n‖ * (Real.exp (-ρ)) ^ n` (`paper.tex` line 682). -/
@[ext]
structure TateAlgebra (K' : Type*) [NormedField K'] (ρ : ℝ) where
  coeff : ℕ → K'
  tendsto_zero : Tendsto (fun n : ℕ => ‖coeff n‖ * (Real.exp (-ρ)) ^ n) atTop (nhds 0)

namespace TateAlgebra

variable {K' : Type*} [NormedField K'] {ρ : ℝ}

/-- Embedding of `TateAlgebra K' ρ` into formal power series `PowerSeries K'`. -/
def toPowerSeries (f : TateAlgebra K' ρ) : PowerSeries K' :=
  PowerSeries.mk f.coeff

theorem toPowerSeries_injective : Function.Injective (toPowerSeries (K' := K') (ρ := ρ)) := by
  intro f g h
  ext n
  have := congrArg (fun s : PowerSeries K' => PowerSeries.coeff n s) h
  simpa [toPowerSeries, PowerSeries.coeff_mk] using this

theorem bddAbove_terms (f : TateAlgebra K' ρ) :
    BddAbove (Set.range (fun n : ℕ => ‖f.coeff n‖ * (Real.exp (-ρ)) ^ n)) := by
  have h1 : ∀ᶠ n in atTop, ‖f.coeff n‖ * (Real.exp (-ρ)) ^ n < 1 := by
    have := Metric.tendsto_nhds.mp f.tendsto_zero 1 one_pos
    filter_upwards [this] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    exact hn
  rw [Filter.eventually_atTop] at h1
  obtain ⟨N, hN⟩ := h1
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨max 1 ((Finset.range (N + 1)).sup' hne (fun n => ‖f.coeff n‖ * (Real.exp (-ρ)) ^ n)), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N + 1
  · exact (Finset.le_sup' (fun k => ‖f.coeff k‖ * (Real.exp (-ρ)) ^ k)
      (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
  · exact (hN n (by omega)).le.trans (le_max_left _ _)

/-- Zero element of `TateAlgebra K' ρ`. -/
def tateZero : TateAlgebra K' ρ :=
  ⟨0, by simp⟩

/-- Unit `1` of `TateAlgebra K' ρ`. -/
def tateOne : TateAlgebra K' ρ :=
  ⟨fun n => if n = 0 then 1 else 0, by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h0 : n ≠ 0 := by omega
    simp [h0]⟩

/-- Addition on `TateAlgebra K' ρ`. -/
def tateAdd (f g : TateAlgebra K' ρ) : TateAlgebra K' ρ :=
  ⟨fun n => f.coeff n + g.coeff n, by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (by simpa [add_zero] using f.tendsto_zero.add g.tendsto_zero)
    have h := norm_add_le (f.coeff n) (g.coeff n)
    calc ‖f.coeff n + g.coeff n‖ * (Real.exp (-ρ)) ^ n
        ≤ (‖f.coeff n‖ + ‖g.coeff n‖) * (Real.exp (-ρ)) ^ n :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = ‖f.coeff n‖ * (Real.exp (-ρ)) ^ n + ‖g.coeff n‖ * (Real.exp (-ρ)) ^ n := by ring⟩

/-- Negation on `TateAlgebra K' ρ`. -/
def tateNeg (f : TateAlgebra K' ρ) : TateAlgebra K' ρ :=
  ⟨fun n => -f.coeff n, by
    simpa [norm_neg] using f.tendsto_zero⟩

/-- Cauchy product on `TateAlgebra K' ρ`. -/
def tateMul [IsUltrametricDist K'] (f g : TateAlgebra K' ρ) : TateAlgebra K' ρ :=
  ⟨fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f.coeff p.1 * g.coeff p.2, by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨Mf, hMf⟩ := bddAbove_terms f
    obtain ⟨Mg, hMg⟩ := bddAbove_terms g
    let M : ℝ := max 1 (max Mf Mg)
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hf_le : ∀ k : ℕ, ‖f.coeff k‖ * (Real.exp (-ρ)) ^ k ≤ M := fun k =>
      (hMf ⟨k, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hg_le : ∀ k : ℕ, ‖g.coeff k‖ * (Real.exp (-ρ)) ^ k ≤ M := fun k =>
      (hMg ⟨k, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hεM : 0 < ε / (2 * M) := by positivity
    have hf_ev := Metric.tendsto_nhds.mp f.tendsto_zero (ε / (2 * M)) hεM
    have hg_ev := Metric.tendsto_nhds.mp g.tendsto_zero (ε / (2 * M)) hεM
    rw [Filter.eventually_atTop] at hf_ev hg_ev ⊢
    obtain ⟨Nf, hNf⟩ := hf_ev
    obtain ⟨Ng, hNg⟩ := hg_ev
    refine ⟨2 * max Nf Ng, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hsum_le : ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f.coeff p.1 * g.coeff p.2‖ *
        (Real.exp (-ρ)) ^ n ≤ ε / 2 := by
      have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          ‖f.coeff p.1 * g.coeff p.2‖ ≤ (ε / 2) / (Real.exp (-ρ)) ^ n := by
        intro p hp
        have hadd : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Real.exp (-ρ)) ^ n),
          norm_mul, ← hadd, pow_add]
        have hrew : ‖f.coeff p.1‖ * ‖g.coeff p.2‖ * ((Real.exp (-ρ)) ^ p.1 * (Real.exp (-ρ)) ^ p.2) =
            (‖f.coeff p.1‖ * (Real.exp (-ρ)) ^ p.1) * (‖g.coeff p.2‖ * (Real.exp (-ρ)) ^ p.2) := by ring
        rw [hrew]
        by_cases h1 : max Nf Ng ≤ p.1
        · have hf1 := hNf p.1 ((le_max_left Nf Ng).trans h1)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hf1
          calc (‖f.coeff p.1‖ * (Real.exp (-ρ)) ^ p.1) * (‖g.coeff p.2‖ * (Real.exp (-ρ)) ^ p.2)
              ≤ (ε / (2 * M)) * M :=
                mul_le_mul hf1.le (hg_le p.2) (by positivity) (by positivity)
            _ = ε / 2 := by field_simp [hM_pos.ne']
        · have h2 : max Nf Ng ≤ p.2 := by omega
          have hg2 := hNg p.2 ((le_max_right Nf Ng).trans h2)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hg2
          calc (‖f.coeff p.1‖ * (Real.exp (-ρ)) ^ p.1) * (‖g.coeff p.2‖ * (Real.exp (-ρ)) ^ p.2)
              ≤ M * (ε / (2 * M)) :=
                mul_le_mul (hf_le p.1) hg2.le (by positivity) hM_pos.le
            _ = ε / 2 := by field_simp [hM_pos.ne']
      have hle := norm_finset_sum_le_of_forall_le (by positivity) hterm
      exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans
        (by rw [div_mul_cancel₀ _ (by positivity)])
    linarith⟩

/-- Scalar multiplication by `K'` on `TateAlgebra K' ρ`. -/
instance : SMul K' (TateAlgebra K' ρ) where
  smul a f := ⟨fun n => a * f.coeff n, by
    simpa [norm_mul, mul_assoc, mul_zero] using f.tendsto_zero.const_mul ‖a‖⟩

/-- Constant power series `C a ∈ TateAlgebra K' ρ`. -/
def C (a : K') : TateAlgebra K' ρ :=
  ⟨fun n => if n = 0 then a else 0, by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h0 : n ≠ 0 := by omega
    simp [h0]⟩

/-- Coordinate variable `X ∈ TateAlgebra K' ρ`. -/
def X : TateAlgebra K' ρ :=
  ⟨fun n => if n = 1 then 1 else 0, by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have h1 : n ≠ 1 := by omega
    simp [h1]⟩

theorem toPowerSeries_tateZero : toPowerSeries (tateZero (K' := K') (ρ := ρ)) = 0 := by
  ext n; simp [toPowerSeries, tateZero]

theorem toPowerSeries_tateOne : toPowerSeries (tateOne (K' := K') (ρ := ρ)) = 1 := by
  ext n
  simp only [toPowerSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one, tateOne]

theorem toPowerSeries_tateAdd (f g : TateAlgebra K' ρ) :
    toPowerSeries (tateAdd f g) = toPowerSeries f + toPowerSeries g := by
  ext n; simp [toPowerSeries, tateAdd]

theorem toPowerSeries_tateNeg (f : TateAlgebra K' ρ) :
    toPowerSeries (tateNeg f) = -toPowerSeries f := by
  ext n; simp [toPowerSeries, tateNeg]

theorem toPowerSeries_tateMul [IsUltrametricDist K'] (f g : TateAlgebra K' ρ) :
    toPowerSeries (tateMul f g) = toPowerSeries f * toPowerSeries g := by
  ext n
  simp [toPowerSeries, tateMul, PowerSeries.coeff_mul]

/-- `CommRing` instance on `TateAlgebra K' ρ` pulled back along `toPowerSeries` (single canonical
source of `Zero`, `One`, `Add`, `Neg`, `Sub`, `Mul` — zero typeclass diamonds!). -/
instance [IsUltrametricDist K'] : CommRing (TateAlgebra K' ρ) where
  zero := tateZero
  one := tateOne
  add := tateAdd
  neg := tateNeg
  mul := tateMul
  add_assoc a b c := toPowerSeries_injective (by
    change toPowerSeries (tateAdd (tateAdd a b) c) = toPowerSeries (tateAdd a (tateAdd b c))
    simp only [toPowerSeries_tateAdd, add_assoc])
  zero_add a := toPowerSeries_injective (by
    change toPowerSeries (tateAdd tateZero a) = toPowerSeries a
    simp only [toPowerSeries_tateAdd, toPowerSeries_tateZero, zero_add])
  add_zero a := toPowerSeries_injective (by
    change toPowerSeries (tateAdd a tateZero) = toPowerSeries a
    simp only [toPowerSeries_tateAdd, toPowerSeries_tateZero, add_zero])
  nsmul := @nsmulRec _ ⟨tateZero⟩ ⟨tateAdd⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec _ ⟨tateZero⟩ ⟨tateAdd⟩ ⟨tateNeg⟩ (@nsmulRec _ ⟨tateZero⟩ ⟨tateAdd⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := toPowerSeries_injective (by
    change toPowerSeries (tateAdd (tateNeg a) a) = toPowerSeries tateZero
    simp only [toPowerSeries_tateAdd, toPowerSeries_tateNeg, toPowerSeries_tateZero, neg_add_cancel])
  add_comm a b := toPowerSeries_injective (by
    change toPowerSeries (tateAdd a b) = toPowerSeries (tateAdd b a)
    simp only [toPowerSeries_tateAdd, add_comm])
  mul_assoc a b c := toPowerSeries_injective (by
    change toPowerSeries (tateMul (tateMul a b) c) = toPowerSeries (tateMul a (tateMul b c))
    simp only [toPowerSeries_tateMul, mul_assoc])
  one_mul a := toPowerSeries_injective (by
    change toPowerSeries (tateMul tateOne a) = toPowerSeries a
    simp only [toPowerSeries_tateMul, toPowerSeries_tateOne, one_mul])
  mul_one a := toPowerSeries_injective (by
    change toPowerSeries (tateMul a tateOne) = toPowerSeries a
    simp only [toPowerSeries_tateMul, toPowerSeries_tateOne, mul_one])
  left_distrib a b c := toPowerSeries_injective (by
    change toPowerSeries (tateMul a (tateAdd b c)) = toPowerSeries (tateAdd (tateMul a b) (tateMul a c))
    simp only [toPowerSeries_tateMul, toPowerSeries_tateAdd, left_distrib])
  right_distrib a b c := toPowerSeries_injective (by
    change toPowerSeries (tateMul (tateAdd a b) c) = toPowerSeries (tateAdd (tateMul a c) (tateMul b c))
    simp only [toPowerSeries_tateMul, toPowerSeries_tateAdd, right_distrib])
  zero_mul a := toPowerSeries_injective (by
    change toPowerSeries (tateMul tateZero a) = toPowerSeries tateZero
    simp only [toPowerSeries_tateMul, toPowerSeries_tateZero, zero_mul])
  mul_zero a := toPowerSeries_injective (by
    change toPowerSeries (tateMul a tateZero) = toPowerSeries tateZero
    simp only [toPowerSeries_tateMul, toPowerSeries_tateZero, mul_zero])
  mul_comm a b := toPowerSeries_injective (by
    change toPowerSeries (tateMul a b) = toPowerSeries (tateMul b a)
    simp only [toPowerSeries_tateMul, mul_comm])

@[simp] theorem zero_coeff [IsUltrametricDist K'] (n : ℕ) : (0 : TateAlgebra K' ρ).coeff n = 0 := rfl
@[simp] theorem one_coeff [IsUltrametricDist K'] (n : ℕ) : (1 : TateAlgebra K' ρ).coeff n = if n = 0 then 1 else 0 := rfl
@[simp] theorem add_coeff [IsUltrametricDist K'] (f g : TateAlgebra K' ρ) (n : ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n := rfl
@[simp] theorem neg_coeff [IsUltrametricDist K'] (f : TateAlgebra K' ρ) (n : ℕ) : (-f).coeff n = -f.coeff n := rfl
@[simp] theorem sub_coeff [IsUltrametricDist K'] (f g : TateAlgebra K' ρ) (n : ℕ) :
    (f - g).coeff n = f.coeff n - g.coeff n := by
  change f.coeff n + (-g.coeff n) = f.coeff n - g.coeff n
  ring
@[simp] theorem mul_coeff [IsUltrametricDist K'] (f g : TateAlgebra K' ρ) (n : ℕ) :
    (f * g).coeff n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f.coeff p.1 * g.coeff p.2 := rfl
@[simp] theorem smul_coeff (a : K') (f : TateAlgebra K' ρ) (n : ℕ) :
    (a • f).coeff n = a * f.coeff n := rfl
@[simp] theorem C_coeff (a : K') (n : ℕ) : (C (ρ := ρ) a).coeff n = if n = 0 then a else 0 := rfl
@[simp] theorem X_coeff (n : ℕ) : (X (K' := K') (ρ := ρ)).coeff n = if n = 1 then 1 else 0 := rfl

/-- `Algebra K' (TateAlgebra K' ρ)` via constant series `C`. -/
instance [IsUltrametricDist K'] : Algebra K' (TateAlgebra K' ρ) where
  algebraMap :=
    { toFun := C
      map_one' := by ext n; simp [C]
      map_mul' := fun a b => by
        ext n
        simp only [C_coeff, mul_coeff]
        rcases n with _ | n
        · simp
        · simp only [Nat.succ_ne_zero, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun p hp => ?_
          have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          by_cases h1 : p.1 = 0
          · have h2 : p.2 ≠ 0 := by omega
            simp [h2]
          · simp [h1]
      map_zero' := by ext n; simp [C]
      map_add' := fun a b => by ext n; simp only [C_coeff, add_coeff]; split_ifs <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' a f := by
    ext n
    simp only [smul_coeff, mul_coeff, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Finset.sum_eq_single (0, n)]
    · simp
    · intro p hp hne
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have h1 : p.1 ≠ 0 := by
        intro h0
        apply hne
        ext
        · exact h0
        · omega
      simp [h1]
    · intro hnot
      exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n))).elim

theorem algebraMap_mul_eq_smul [IsUltrametricDist K'] (a : K') (f : TateAlgebra K' ρ) :
    algebraMap K' (TateAlgebra K' ρ) a * f = a • f :=
  (Algebra.smul_def a f).symm

/-- Gauss norm on `TateAlgebra K' ρ`: `‖f‖_ρ = ⨆ n, ‖f.coeff n‖ * (Real.exp (-ρ)) ^ n`. -/
def gaussNorm (f : TateAlgebra K' ρ) : ℝ :=
  ⨆ n : ℕ, ‖f.coeff n‖ * (Real.exp (-ρ)) ^ n

theorem gaussNorm_nonneg (f : TateAlgebra K' ρ) : 0 ≤ gaussNorm f :=
  Real.iSup_nonneg fun n => by positivity

theorem term_le_gaussNorm (f : TateAlgebra K' ρ) (n : ℕ) :
    ‖f.coeff n‖ * (Real.exp (-ρ)) ^ n ≤ gaussNorm f :=
  le_ciSup (bddAbove_terms f) n

theorem gaussNorm_le_iff {f : TateAlgebra K' ρ} {C : ℝ} (_hC : 0 ≤ C) :
    gaussNorm f ≤ C ↔ ∀ n : ℕ, ‖f.coeff n‖ * (Real.exp (-ρ)) ^ n ≤ C :=
  ⟨fun h n => (term_le_gaussNorm f n).trans h, fun h => ciSup_le h⟩

theorem gaussNorm_zero [IsUltrametricDist K'] : gaussNorm (0 : TateAlgebra K' ρ) = 0 :=
  le_antisymm ((gaussNorm_le_iff le_rfl).mpr fun n => by simp) (gaussNorm_nonneg 0)

theorem gaussNorm_one [IsUltrametricDist K'] : gaussNorm (1 : TateAlgebra K' ρ) = 1 := by
  apply le_antisymm
  · rw [gaussNorm_le_iff zero_le_one]
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]
  · have h0 := term_le_gaussNorm (1 : TateAlgebra K' ρ) 0
    simpa using h0

theorem gaussNorm_X : gaussNorm (X (K' := K') (ρ := ρ)) = Real.exp (-ρ) := by
  apply le_antisymm
  · rw [gaussNorm_le_iff (Real.exp_pos _).le]
    intro n
    by_cases hn : n = 1
    · subst hn; simp
    · simp [hn, (Real.exp_pos _).le]
  · have h1 := term_le_gaussNorm (X (K' := K') (ρ := ρ)) 1
    simpa using h1

theorem gaussNorm_eq_zero_iff [IsUltrametricDist K'] (f : TateAlgebra K' ρ) :
    gaussNorm f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext n
    have hle : ‖f.coeff n‖ * (Real.exp (-ρ)) ^ n ≤ 0 := h ▸ term_le_gaussNorm f n
    have h0 : ‖f.coeff n‖ ≤ 0 := by
      have hr : 0 < (Real.exp (-ρ)) ^ n := by positivity
      nlinarith
    exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
  · rintro rfl; exact gaussNorm_zero

theorem gaussNorm_neg [IsUltrametricDist K'] (f : TateAlgebra K' ρ) : gaussNorm (-f) = gaussNorm f := by
  simp [gaussNorm, norm_neg]

theorem gaussNorm_add_le_max [IsUltrametricDist K'] (f g : TateAlgebra K' ρ) :
    gaussNorm (f + g) ≤ max (gaussNorm f) (gaussNorm g) := by
  rw [gaussNorm_le_iff (le_trans (gaussNorm_nonneg f) (le_max_left _ _))]
  intro n
  simp only [add_coeff]
  calc ‖f.coeff n + g.coeff n‖ * (Real.exp (-ρ)) ^ n
      ≤ max ‖f.coeff n‖ ‖g.coeff n‖ * (Real.exp (-ρ)) ^ n :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (by positivity)
    _ = max (‖f.coeff n‖ * (Real.exp (-ρ)) ^ n) (‖g.coeff n‖ * (Real.exp (-ρ)) ^ n) :=
        max_mul_of_nonneg _ _ (by positivity)
    _ ≤ max (gaussNorm f) (gaussNorm g) :=
        max_le_max (term_le_gaussNorm f n) (term_le_gaussNorm g n)

theorem gaussNorm_sub_le_max [IsUltrametricDist K'] (f g : TateAlgebra K' ρ) :
    gaussNorm (f - g) ≤ max (gaussNorm f) (gaussNorm g) := by
  rw [sub_eq_add_neg]
  exact (gaussNorm_add_le_max f (-g)).trans (by rw [gaussNorm_neg])

theorem gaussNorm_mul_le [IsUltrametricDist K'] (f g : TateAlgebra K' ρ) :
    gaussNorm (f * g) ≤ gaussNorm f * gaussNorm g := by
  rw [gaussNorm_le_iff (mul_nonneg (gaussNorm_nonneg f) (gaussNorm_nonneg g))]
  intro n
  simp only [mul_coeff]
  have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖f.coeff p.1 * g.coeff p.2‖ ≤ (gaussNorm f * gaussNorm g) / (Real.exp (-ρ)) ^ n := by
    intro p hp
    have hadd : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Real.exp (-ρ)) ^ n), norm_mul, ← hadd, pow_add]
    have hrew : ‖f.coeff p.1‖ * ‖g.coeff p.2‖ * ((Real.exp (-ρ)) ^ p.1 * (Real.exp (-ρ)) ^ p.2) =
        (‖f.coeff p.1‖ * (Real.exp (-ρ)) ^ p.1) * (‖g.coeff p.2‖ * (Real.exp (-ρ)) ^ p.2) := by ring
    rw [hrew]
    exact mul_le_mul (term_le_gaussNorm f p.1) (term_le_gaussNorm g p.2) (by positivity)
      (gaussNorm_nonneg f)
  have hnonneg : 0 ≤ (gaussNorm f * gaussNorm g) / (Real.exp (-ρ)) ^ n :=
    div_nonneg (mul_nonneg (gaussNorm_nonneg f) (gaussNorm_nonneg g)) (by positivity)
  have hle := norm_finset_sum_le_of_forall_le hnonneg hterm
  exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans
    (by rw [div_mul_cancel₀ _ (by positivity)])

theorem gaussNorm_smul (a : K') (f : TateAlgebra K' ρ) :
    gaussNorm (a • f) = ‖a‖ * gaussNorm f := by
  apply le_antisymm
  · rw [gaussNorm_le_iff (mul_nonneg (norm_nonneg a) (gaussNorm_nonneg f))]
    intro n
    simp only [smul_coeff, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (term_le_gaussNorm f n) (norm_nonneg a)
  · by_cases ha : a = 0
    · subst ha; simp [gaussNorm_nonneg]
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      rw [← le_div_iff₀' ha_pos, gaussNorm_le_iff (div_nonneg (gaussNorm_nonneg _) ha_pos.le)]
      intro n
      rw [le_div_iff₀' ha_pos]
      have h := term_le_gaussNorm (a • f) n
      simpa [smul_coeff, norm_mul, mul_assoc] using h

/-- `NormedCommRing`, `NormOneClass`, and `IsUltrametricDist` instances on `TateAlgebra K' ρ`! -/
instance [IsUltrametricDist K'] : NormedCommRing (TateAlgebra K' ρ) where
  norm := gaussNorm
  dist f g := gaussNorm (f - g)
  dist_self f := by rw [sub_self, gaussNorm_zero]
  dist_comm f g := by rw [← gaussNorm_neg, neg_sub]
  dist_triangle f g h := by
    have hrew : f - h = (f - g) + (g - h) := by ring
    rw [hrew]
    exact (gaussNorm_add_le_max _ _).trans
      (max_le (le_add_of_nonneg_right (gaussNorm_nonneg _))
        (le_add_of_nonneg_left (gaussNorm_nonneg _)))
  eq_of_dist_eq_zero := fun {f g} h => sub_eq_zero.mp ((gaussNorm_eq_zero_iff (f - g)).mp h)
  dist_eq f g := by
    change gaussNorm (f - g) = gaussNorm (-f + g)
    rw [← gaussNorm_neg]
    congr 1; ring
  norm_mul_le := gaussNorm_mul_le

theorem norm_def [IsUltrametricDist K'] (f : TateAlgebra K' ρ) :
    ‖f‖ = gaussNorm f := rfl

instance [IsUltrametricDist K'] : NormOneClass (TateAlgebra K' ρ) where
  norm_one := gaussNorm_one

instance [IsUltrametricDist K'] : IsUltrametricDist (TateAlgebra K' ρ) where
  dist_triangle_max f g h := by
    change gaussNorm (f - h) ≤ max (gaussNorm (f - g)) (gaussNorm (g - h))
    have hrew : f - h = (f - g) + (g - h) := by ring
    rw [hrew]
    exact gaussNorm_add_le_max (f - g) (g - h)

/-- **Banach Completeness of `TateAlgebra K' ρ`** when `K'` is complete! -/
instance [CompleteSpace K'] [IsUltrametricDist K'] : CompleteSpace (TateAlgebra K' ρ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf => ?_
  -- For each `n : ℕ`, `k ↦ (f k).coeff n` is Cauchy in `K'`, hence converges to `c n : K'`.
  have hcoeff_cauchy : ∀ n : ℕ, CauchySeq (fun k : ℕ => (f k).coeff n) := by
    intro n
    rw [Metric.cauchySeq_iff] at hf ⊢
    intro ε hε
    have hr_pos : 0 < (Real.exp (-ρ)) ^ n := by positivity
    obtain ⟨N, hN⟩ := hf (ε * (Real.exp (-ρ)) ^ n) (by positivity)
    refine ⟨N, fun k hk m hm => ?_⟩
    have hkm := hN k hk m hm
    rw [dist_eq_norm] at hkm ⊢
    have hterm : ‖(f k - f m).coeff n‖ * (Real.exp (-ρ)) ^ n ≤ ‖f k - f m‖ :=
      term_le_gaussNorm (f k - f m) n
    simp only [sub_coeff] at hterm
    have hlt : ‖(f k).coeff n - (f m).coeff n‖ * (Real.exp (-ρ)) ^ n < ε * (Real.exp (-ρ)) ^ n :=
      hterm.trans_lt hkm
    exact (mul_lt_mul_iff_left₀ hr_pos).mp hlt
  choose c hc using fun n => cauchySeq_tendsto_of_complete (hcoeff_cauchy n)
  -- Uniform bound from Cauchyness: for any `ε > 0`, ∃ N, ∀ k ≥ N, ∀ n, ‖(f k).coeff n - c n‖ * r^n ≤ ε.
  have hunif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ n : ℕ,
      ‖(f k).coeff n - c n‖ * (Real.exp (-ρ)) ^ n ≤ ε := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hf
    obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun k hk n => ?_⟩
    have htend : Tendsto (fun m : ℕ => ‖(f k).coeff n - (f m).coeff n‖ * (Real.exp (-ρ)) ^ n)
        atTop (nhds (‖(f k).coeff n - c n‖ * (Real.exp (-ρ)) ^ n)) :=
      ((tendsto_const_nhds.sub (hc n)).norm).mul tendsto_const_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have hkm := hN k hk m hm
    rw [dist_eq_norm] at hkm
    have hterm := term_le_gaussNorm (f k - f m) n
    simp only [sub_coeff] at hterm
    exact hterm.trans hkm.le
  -- `c` belongs to `TateAlgebra K' ρ` (`‖c n‖ * r^n → 0`).
  have hc_tendsto : Tendsto (fun n : ℕ => ‖c n‖ * (Real.exp (-ρ)) ^ n) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif (ε / 2) (by positivity)
    have hfN := Metric.tendsto_nhds.mp (f N).tendsto_zero (ε / 2) (by positivity)
    filter_upwards [hfN] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn ⊢
    have hdiff : c n = (f N).coeff n - ((f N).coeff n - c n) := by ring
    rw [hdiff]
    calc ‖(f N).coeff n - ((f N).coeff n - c n)‖ * (Real.exp (-ρ)) ^ n
        ≤ max ‖(f N).coeff n‖ ‖(f N).coeff n - c n‖ * (Real.exp (-ρ)) ^ n :=
          mul_le_mul_of_nonneg_right (norm_sub_le_max_ultra _ _) (by positivity)
      _ = max (‖(f N).coeff n‖ * (Real.exp (-ρ)) ^ n) (‖(f N).coeff n - c n‖ * (Real.exp (-ρ)) ^ n) :=
          max_mul_of_nonneg _ _ (by positivity)
      _ ≤ ε / 2 := max_le hn.le (hN N le_rfl n)
      _ < ε := by linarith
  let L : TateAlgebra K' ρ := ⟨c, hc_tendsto⟩
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := hunif (ε / 2) (by positivity)
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  rw [dist_eq_norm]
  have hle : ‖f k - L‖ ≤ ε / 2 :=
    (gaussNorm_le_iff (by positivity)).mpr fun n => by
      simpa [sub_coeff, L] using hN k hk n
  linarith

/-- Galois action on coefficients of `TateAlgebra K' ρ`. -/
def mapEquiv {K : Type*} [Field K] [Algebra K K'] [IsUltrametricDist K']
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖) (σ : K' ≃ₐ[K] K') :
    TateAlgebra K' ρ ≃+* TateAlgebra K' ρ where
  toFun f := ⟨fun n => σ (f.coeff n), by
    simpa [hiso_G] using f.tendsto_zero⟩
  invFun f := ⟨fun n => σ.symm (f.coeff n), by
    have hsymm : ∀ x : K', ‖σ.symm x‖ = ‖x‖ := fun x => hiso_G σ.symm x
    simpa [hsymm] using f.tendsto_zero⟩
  left_inv f := by ext n; exact σ.symm_apply_apply (f.coeff n)
  right_inv f := by ext n; exact σ.apply_symm_apply (f.coeff n)
  map_mul' f g := by
    ext n
    simp only [mul_coeff, map_sum, map_mul]
  map_add' f g := by
    ext n
    simp only [add_coeff, map_add]

/-- `UltrametricGAlgebra K K' (TateAlgebra K' ρ)`! -/
def ultrametricGAlgebra {K : Type*} [Field K] [Algebra K K'] [CompleteSpace K']
    [IsUltrametricDist K'] (ρ : ℝ)
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖) :
    UltrametricGAlgebra K K' (TateAlgebra K' ρ) where
  norm_algebraMap_mul := fun c f => by
    rw [algebraMap_mul_eq_smul, norm_def, gaussNorm_smul]
    rfl
  act :=
    { toFun := mapEquiv hiso_G
      map_one' := by ext f n; rfl
      map_mul' := fun σ τ => by ext f n; rfl }
  act_isom := fun σ f => by
    change gaussNorm (mapEquiv hiso_G σ f) = gaussNorm f
    simp [gaussNorm, mapEquiv, hiso_G]
  act_algebraMap := fun σ c => by
    ext n
    change σ (if n = 0 then c else 0) = if n = 0 then σ c else 0
    split_ifs <;> simp

/-- Evaluation of `f ∈ TateAlgebra K' ρ` at `x ∈ K'` via genuine ultrametric `tsum`. -/
def eval (f : TateAlgebra K' ρ) (x : K') : K' :=
  ∑' n : ℕ, f.coeff n * x ^ n

theorem summable_eval [CompleteSpace K'] [IsUltrametricDist K']
    (f : TateAlgebra K' ρ) {x : K'} (hx : ‖x‖ ≤ Real.exp (-ρ)) :
    Summable (fun n : ℕ => f.coeff n * x ^ n) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) f.tendsto_zero
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx n) (norm_nonneg _)

theorem norm_eval_le [CompleteSpace K'] [IsUltrametricDist K']
    (f : TateAlgebra K' ρ) {x : K'} (hx : ‖x‖ ≤ Real.exp (-ρ)) :
    ‖f.eval x‖ ≤ ‖f‖ := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg f) fun n => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx n) (norm_nonneg _)).trans
    (term_le_gaussNorm f n)

theorem eval_zero [IsUltrametricDist K'] (x : K') : (0 : TateAlgebra K' ρ).eval x = 0 := by simp [eval]

theorem eval_one [IsUltrametricDist K'] (x : K') : (1 : TateAlgebra K' ρ).eval x = 1 := by
  rw [eval, tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp

theorem eval_C (a x : K') : (C (ρ := ρ) a).eval x = a := by
  rw [eval, tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp

theorem eval_X (x : K') : (X (K' := K') (ρ := ρ)).eval x = x := by
  rw [eval, tsum_eq_single 1 (fun n hn => by simp [hn])]
  simp

theorem eval_add [CompleteSpace K'] [IsUltrametricDist K']
    (f g : TateAlgebra K' ρ) {x : K'} (hx : ‖x‖ ≤ Real.exp (-ρ)) :
    (f + g).eval x = f.eval x + g.eval x := by
  rw [eval, eval, eval, ← (summable_eval f hx).tsum_add (summable_eval g hx)]
  congr 1; ext n; simp [add_mul]

theorem eval_sub [CompleteSpace K'] [IsUltrametricDist K']
    (f g : TateAlgebra K' ρ) {x : K'} (hx : ‖x‖ ≤ Real.exp (-ρ)) :
    (f - g).eval x = f.eval x - g.eval x := by
  rw [eval, eval, eval, ← (summable_eval f hx).tsum_sub (summable_eval g hx)]
  congr 1; ext n; simp [sub_mul]

theorem eval_mul [CompleteSpace K'] [IsUltrametricDist K']
    (f g : TateAlgebra K' ρ) {x : K'} (hx : ‖x‖ ≤ Real.exp (-ρ)) :
    (f * g).eval x = f.eval x * g.eval x := by
  -- Use Fubini on `ℕ × ℕ` with `h (i, j) = (f.coeff i * x^i) * (g.coeff j * x^j)`.
  let h : ℕ × ℕ → K' := fun p => (f.coeff p.1 * x ^ p.1) * (g.coeff p.2 * x ^ p.2)
  have hh_sum : Summable h := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff_norm_tendsto_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_cofinite]
    let M : ℝ := max 1 (max ‖f‖ ‖g‖)
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hf_ev := Metric.tendsto_nhds.mp f.tendsto_zero (ε / M) (by positivity)
    have hg_ev := Metric.tendsto_nhds.mp g.tendsto_zero (ε / M) (by positivity)
    rw [Filter.eventually_atTop] at hf_ev hg_ev
    obtain ⟨Nf, hNf⟩ := hf_ev
    obtain ⟨Ng, hNg⟩ := hg_ev
    let N := max Nf Ng
    refine ((Finset.range N ×ˢ Finset.range N).finite_toSet).subset fun p hp => ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), not_lt] at hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    by_contra hnot
    have hterm_le : ∀ (q : TateAlgebra K' ρ) (k : ℕ),
        ‖q.coeff k * x ^ k‖ ≤ ‖q.coeff k‖ * (Real.exp (-ρ)) ^ k := fun q k => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx k) (norm_nonneg _)
    have hlt : ‖h p‖ < ε := by
      dsimp only [h]
      rw [norm_mul]
      by_cases h1 : N ≤ p.1
      · have hf1 := hNf p.1 ((le_max_left Nf Ng).trans h1)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hf1
        have hg1 : ‖g.coeff p.2 * x ^ p.2‖ ≤ M :=
          (hterm_le g p.2).trans ((term_le_gaussNorm g p.2).trans ((le_max_right _ _).trans (le_max_right _ _)))
        calc ‖f.coeff p.1 * x ^ p.1‖ * ‖g.coeff p.2 * x ^ p.2‖
            ≤ (‖f.coeff p.1‖ * (Real.exp (-ρ)) ^ p.1) * M :=
              mul_le_mul (hterm_le f p.1) hg1 (norm_nonneg _) (by positivity)
          _ < (ε / M) * M := mul_lt_mul_of_pos_right hf1 hM_pos
          _ = ε := div_mul_cancel₀ ε hM_pos.ne'
      · have h2 : N ≤ p.2 := by
          by_contra h2'
          exact hnot ⟨by omega, by omega⟩
        have hg2 := hNg p.2 ((le_max_right Nf Ng).trans h2)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hg2
        have hf2 : ‖f.coeff p.1 * x ^ p.1‖ ≤ M :=
          (hterm_le f p.1).trans ((term_le_gaussNorm f p.1).trans ((le_max_left _ _).trans (le_max_right _ _)))
        calc ‖f.coeff p.1 * x ^ p.1‖ * ‖g.coeff p.2 * x ^ p.2‖
            ≤ M * (‖g.coeff p.2‖ * (Real.exp (-ρ)) ^ p.2) :=
              mul_le_mul hf2 (hterm_le g p.2) (norm_nonneg _) hM_pos.le
          _ < M * (ε / M) := mul_lt_mul_of_pos_left hg2 hM_pos
          _ = ε := mul_div_cancel₀ ε hM_pos.ne'
    linarith
  have hway1 : ∑' p : ℕ × ℕ, h p = f.eval x * g.eval x := by
    rw [hh_sum.tsum_prod]
    simp_rw [h, tsum_mul_left]
    rw [tsum_mul_right]
    rfl
  let diag : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, i⟩ => (i.1, n - i.1)
      invFun := fun ⟨i, j⟩ => ⟨i + j, ⟨i, Nat.lt_succ_of_le (Nat.le_add_right i j)⟩⟩
      left_inv := fun ⟨n, ⟨i, hi⟩⟩ => by
        refine Sigma.ext (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)) ?_
        exact Fin.heq_ext_iff (by
          change (i + (n - i)) + 1 = n + 1
          rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)]) |>.mpr rfl
      right_inv := fun ⟨i, j⟩ => by ext <;> simp }
  have hway2 : ∑' p : ℕ × ℕ, h p = (f * g).eval x := by
    rw [← diag.tsum_eq h]
    have hsum_sig : Summable (fun c => h (diag c)) := hh_sum.comp_injective diag.injective
    rw [hsum_sig.tsum_sigma, eval]
    congr 1; ext n
    rw [tsum_fintype, mul_coeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j),
      Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
    change (f.coeff i.1 * x ^ i.1) * (g.coeff (n - i.1) * x ^ (n - i.1)) =
      f.coeff i.1 * g.coeff (n - i.1) * x ^ n
    have hpow : x ^ i.1 * x ^ (n - i.1) = x ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hi]
    calc (f.coeff i.1 * x ^ i.1) * (g.coeff (n - i.1) * x ^ (n - i.1))
        = f.coeff i.1 * g.coeff (n - i.1) * (x ^ i.1 * x ^ (n - i.1)) := by ring
      _ = f.coeff i.1 * g.coeff (n - i.1) * x ^ n := by rw [hpow]
  rw [← hway2, hway1]

theorem eval_pow [CompleteSpace K'] [IsUltrametricDist K']
    (f : TateAlgebra K' ρ) (n : ℕ) {x : K'} (hx : ‖x‖ ≤ Real.exp (-ρ)) :
    (f ^ n).eval x = (f.eval x) ^ n := by
  induction n with
  | zero => simp [eval_one]
  | succ n ih => rw [pow_succ, pow_succ, eval_mul _ _ hx, ih]

theorem eval_smul [CompleteSpace K'] [IsUltrametricDist K']
    (a : K') (f : TateAlgebra K' ρ) {x : K'} (hx : ‖x‖ ≤ Real.exp (-ρ)) :
    (a • f).eval x = a * f.eval x := by
  rw [← algebraMap_mul_eq_smul, eval_mul _ _ hx]
  exact congrArg (· * f.eval x) (eval_C a x)

theorem eval_continuous [CompleteSpace K'] [IsUltrametricDist K']
    {x : K'} (hx : ‖x‖ ≤ Real.exp (-ρ)) :
    Continuous (fun f : TateAlgebra K' ρ => f.eval x) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  refine ⟨ε, hε, fun g hfg => ?_⟩
  rw [dist_eq_norm] at hfg ⊢
  rw [← eval_sub g f hx]
  exact (norm_eval_le (g - f) hx).trans_lt hfg

theorem eval_tsum [CompleteSpace K'] [IsUltrametricDist K']
    {ι : Type*} {f : ι → TateAlgebra K' ρ} (hf : Summable f)
    {x : K'} (hx : ‖x‖ ≤ Real.exp (-ρ)) :
    (∑' i, f i).eval x = ∑' i, (f i).eval x := by
  let evHom : TateAlgebra K' ρ →+ K' :=
    { toFun := fun g => g.eval x
      map_zero' := eval_zero x
      map_add' := fun g₁ g₂ => eval_add g₁ g₂ hx }
  have htsum := (hf.hasSum.map evHom (eval_continuous hx)).tsum_eq
  exact htsum.symm

theorem eval_evalA [CompleteSpace K'] [IsUltrametricDist K']
    {K : Type*} [Field K] [Algebra K K']
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    {F : ℕ → K'} (hF : ∀ n, ‖F n‖ ≤ 1)
    {Φ : TateAlgebra K' ρ} (hΦ : ‖Φ‖ < 1) {x : K'} (hx : ‖x‖ ≤ Real.exp (-ρ)) :
    (evalA F Φ).eval x = evalUnitDisc F (Φ.eval x) := by
  have hsum := summable_evalA (ultrametricGAlgebra ρ hiso_G) hF hΦ
  rw [evalA, eval_tsum hsum hx, evalUnitDisc]
  congr 1; ext n
  rw [algebraMap_mul_eq_smul, eval_smul _ _ hx, eval_pow _ _ hx]

theorem eval_mapEquiv {K : Type*} [Field K] [Algebra K K'] [CompleteSpace K']
    [IsUltrametricDist K']
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    (σ : K' ≃ₐ[K] K') (f : TateAlgebra K' ρ) {x : K'} (hx : ‖x‖ ≤ Real.exp (-ρ)) :
    (mapEquiv hiso_G σ f).eval (σ x) = σ (f.eval x) := by
  have hcont : Continuous σ := (Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hiso_G]).continuous
  have htsum := ((summable_eval f hx).hasSum.map σ.toAddMonoidHom hcont).tsum_eq
  rw [eval, eval]
  change _ = σ.toAddMonoidHom (∑' n : ℕ, f.coeff n * x ^ n)
  rw [← htsum]
  congr 1; ext n
  simp [mapEquiv, map_mul, map_pow]

/-- **Identity Theorem for `TateAlgebra K' ρ`**:
If `f ∈ TateAlgebra K' ρ` satisfies `f.eval x = 0` for all `x ∈ K'` with `‖x‖ ≤ Real.exp (-ρ)`
(given any sequence of nonzero points `x_k → 0`, e.g. powers of a uniformizer `t : K`),
then `f = 0`! -/
theorem eq_zero_of_eval_eq_zero {K : Type*} [NormedField K] [Algebra K K']
    [CompleteSpace K'] [IsUltrametricDist K']
    (hiso_alg : ∀ x : K, ‖algebraMap K K' x‖ = ‖x‖)
    {t : K} (ht : ‖t‖ = Real.exp (-1))
    {f : TateAlgebra K' ρ}
    (hzero : ∀ x : K', ‖x‖ ≤ Real.exp (-ρ) → f.eval x = 0) :
    f = 0 := by
  by_contra hne
  have hex : ∃ n : ℕ, f.coeff n ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (by ext n; exact hall n)
  let n₀ := Nat.find hex
  have hn₀_ne : f.coeff n₀ ≠ 0 := Nat.find_spec hex
  have hlt_zero : ∀ k < n₀, f.coeff k = 0 := fun k hk => not_not.mp (Nat.find_min hex hk)
  -- Pick `m : ℕ` large enough that `x := (algebraMap K K' t) ^ m` satisfies:
  -- `0 < ‖x‖ ≤ exp (-ρ)` AND `‖x‖ / exp (-ρ) * ‖f‖ / exp (-ρ)^n₀ < ‖f.coeff n₀‖`!
  have hr_pos : 0 < Real.exp (-ρ) := Real.exp_pos _
  have hcn₀_pos : 0 < ‖f.coeff n₀‖ := norm_pos_iff.mpr hn₀_ne
  let r_target : ℝ := min (Real.exp (-ρ))
    ((‖f.coeff n₀‖ * (Real.exp (-ρ)) ^ (n₀ + 1)) / (2 * (‖f‖ + 1)))
  have hrt_pos : 0 < r_target := lt_min hr_pos (by positivity)
  have ht_lt1 : Real.exp (-1) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hrt_pos ht_lt1
  let x : K' := (algebraMap K K' t) ^ m
  have hx_norm : ‖x‖ = (Real.exp (-1)) ^ m := by
    dsimp only [x]; rw [norm_pow, hiso_alg, ht]
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; positivity)
  have hx_lt_rt : ‖x‖ < r_target := hx_norm.symm ▸ hm
  have hx_le_r : ‖x‖ ≤ Real.exp (-ρ) := (hx_lt_rt.le).trans (min_le_left _ _)
  -- Split `f.eval x = f.coeff n₀ * x^n₀ + ∑' k, f.coeff (n₀ + 1 + k) * x^(n₀ + 1 + k)`!
  have hsum := summable_eval f hx_le_r
  have hsplit : f.eval x = f.coeff n₀ * x ^ n₀ +
      ∑' k : ℕ, f.coeff (n₀ + 1 + k) * x ^ (n₀ + 1 + k) := by
    rw [eval, ← hsum.sum_add_tsum_nat_add (n₀ + 1), Finset.sum_range_succ,
      Finset.sum_eq_zero (fun k hk => by rw [hlt_zero k (Finset.mem_range.mp hk), zero_mul]),
      zero_add]
    congr 1
    exact tsum_congr fun k => by rw [add_comm k (n₀ + 1)]
  have htail_lt : ‖∑' k : ℕ, f.coeff (n₀ + 1 + k) * x ^ (n₀ + 1 + k)‖ < ‖f.coeff n₀ * x ^ n₀‖ := by
    have hle : ‖∑' k : ℕ, f.coeff (n₀ + 1 + k) * x ^ (n₀ + 1 + k)‖ ≤
        (‖f‖ / (Real.exp (-ρ)) ^ (n₀ + 1)) * ‖x‖ ^ (n₀ + 1) := by
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
      rw [norm_mul, norm_pow]
      have hterm := term_le_gaussNorm f (n₀ + 1 + k)
      have hratio : ‖x‖ ^ (n₀ + 1 + k) / (Real.exp (-ρ)) ^ (n₀ + 1 + k) ≤
          ‖x‖ ^ (n₀ + 1) / (Real.exp (-ρ)) ^ (n₀ + 1) := by
        rw [pow_add ‖x‖ (n₀ + 1) k, pow_add (Real.exp (-ρ)) (n₀ + 1) k, mul_div_mul_comm]
        have hq : ‖x‖ ^ k / (Real.exp (-ρ)) ^ k ≤ 1 :=
          (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (norm_nonneg x) hx_le_r k)
        calc (‖x‖ ^ (n₀ + 1) / (Real.exp (-ρ)) ^ (n₀ + 1)) * (‖x‖ ^ k / (Real.exp (-ρ)) ^ k)
            ≤ (‖x‖ ^ (n₀ + 1) / (Real.exp (-ρ)) ^ (n₀ + 1)) * 1 :=
              mul_le_mul_of_nonneg_left hq (by positivity)
          _ = ‖x‖ ^ (n₀ + 1) / (Real.exp (-ρ)) ^ (n₀ + 1) := mul_one _
      calc ‖f.coeff (n₀ + 1 + k)‖ * ‖x‖ ^ (n₀ + 1 + k)
          = (‖f.coeff (n₀ + 1 + k)‖ * (Real.exp (-ρ)) ^ (n₀ + 1 + k)) *
              (‖x‖ ^ (n₀ + 1 + k) / (Real.exp (-ρ)) ^ (n₀ + 1 + k)) := by
            field_simp [(pow_pos hr_pos _).ne']
        _ ≤ ‖f‖ * (‖x‖ ^ (n₀ + 1) / (Real.exp (-ρ)) ^ (n₀ + 1)) :=
            mul_le_mul hterm hratio (by positivity) (norm_nonneg f)
        _ = (‖f‖ / (Real.exp (-ρ)) ^ (n₀ + 1)) * ‖x‖ ^ (n₀ + 1) := by ring
    have hxn_pos : 0 < ‖x‖ ^ n₀ := pow_pos (norm_pos_iff.mpr hx_ne) n₀
    have hx_lt2 : ‖x‖ < (‖f.coeff n₀‖ * (Real.exp (-ρ)) ^ (n₀ + 1)) / (2 * (‖f‖ + 1)) :=
      hx_lt_rt.trans_le (min_le_right _ _)
    rw [norm_mul, norm_pow]
    calc ‖∑' k : ℕ, f.coeff (n₀ + 1 + k) * x ^ (n₀ + 1 + k)‖
        ≤ (‖f‖ / (Real.exp (-ρ)) ^ (n₀ + 1)) * ‖x‖ ^ (n₀ + 1) := hle
      _ = ((‖f‖ / (Real.exp (-ρ)) ^ (n₀ + 1)) * ‖x‖) * ‖x‖ ^ n₀ := by rw [pow_succ]; ring
      _ ≤ (((‖f‖ + 1) / (Real.exp (-ρ)) ^ (n₀ + 1)) * ‖x‖) * ‖x‖ ^ n₀ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)) hxn_pos.le
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ < (‖f.coeff n₀‖ / 2) * ‖x‖ ^ n₀ := by
          refine mul_lt_mul_of_pos_right ?_ hxn_pos
          calc ((‖f‖ + 1) / (Real.exp (-ρ)) ^ (n₀ + 1)) * ‖x‖
              < ((‖f‖ + 1) / (Real.exp (-ρ)) ^ (n₀ + 1)) *
                  ((‖f.coeff n₀‖ * (Real.exp (-ρ)) ^ (n₀ + 1)) / (2 * (‖f‖ + 1))) :=
                mul_lt_mul_of_pos_left hx_lt2 (by positivity)
            _ = ‖f.coeff n₀‖ / 2 := by
                have h1 : (Real.exp (-ρ)) ^ (n₀ + 1) ≠ 0 := (pow_pos hr_pos _).ne'
                have h2 : ‖f‖ + 1 ≠ 0 := by linarith [norm_nonneg f]
                field_simp [h1, h2]
      _ < ‖f.coeff n₀‖ * ‖x‖ ^ n₀ := by nlinarith
  have hnorm_pos : 0 < ‖f.eval x‖ := by
    rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm htail_lt.ne',
      max_eq_left htail_lt.le, norm_mul, norm_pow]
    exact mul_pos hcn₀_pos (pow_pos (norm_pos_iff.mpr hx_ne) n₀)
  rw [hzero x hx_le_r, norm_zero] at hnorm_pos
  exact lt_irrefl 0 hnorm_pos

/-- Lifting a `SemilinearOpenDisc` cocycle from `K'` to `TateAlgebra K' ρ` via the Identity Theorem! -/
theorem cocycle_in_tateAlgebra {K : Type*} [NormedField K] [Algebra K K']
    [CompleteSpace K'] [IsUltrametricDist K']
    (hiso_alg : ∀ x : K, ‖algebraMap K K' x‖ = ‖x‖)
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    {t : K} (ht : ‖t‖ = Real.exp (-1))
    (D : SemilinearOpenDisc K K')
    (σ τ : K' ≃ₐ[K] K') {Φ : TateAlgebra K' ρ} (hΦ : ‖Φ‖ < 1) :
    evalA (D.G (σ * τ)) Φ = evalA (mapSeriesCoeff σ (D.G τ)) (evalA (D.G σ) Φ) := by
  have hGσΦ_lt1 : ‖evalA (D.G σ) Φ‖ < 1 := by
    refine (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n => ?_).trans_lt
      (max_lt (D.coeff_zero_lt_one σ) hΦ)
    rw [(ultrametricGAlgebra ρ hiso_G).norm_algebraMap_mul]
    rcases n with _ | n
    · simp
    · calc ‖D.G σ (n + 1)‖ * ‖Φ ^ (n + 1)‖
          ≤ 1 * ‖Φ‖ ^ (n + 1) := mul_le_mul (D.coeff_le_one σ _) (norm_pow_le_pow Φ _)
              (norm_nonneg _) zero_le_one
        _ = ‖Φ‖ ^ (n + 1) := one_mul _
        _ ≤ ‖Φ‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg Φ) hΦ.le (Nat.succ_pos n)
        _ = ‖Φ‖ := pow_one _
        _ ≤ max ‖D.G σ 0‖ ‖Φ‖ := le_max_right _ _
  have hσGτ_le : ∀ n, ‖mapSeriesCoeff σ (D.G τ) n‖ ≤ 1 := fun n => by
    rw [mapSeriesCoeff, hiso_G]; exact D.coeff_le_one τ n
  apply sub_eq_zero.mp
  refine eq_zero_of_eval_eq_zero hiso_alg ht fun x hx => ?_
  rw [eval_sub _ _ hx, eval_evalA hiso_G (D.coeff_le_one (σ * τ)) hΦ hx,
    eval_evalA hiso_G hσGτ_le hGσΦ_lt1 hx, eval_evalA hiso_G (D.coeff_le_one σ) hΦ hx,
    D.cocycle σ τ (Φ.eval x) ((norm_eval_le Φ hx).trans_lt hΦ), sub_self]

/-- **Composition of `h ∈ TateAlgebra K' ρ` with `Ψ ∈ TateAlgebra K' ρ` (`‖Ψ‖ ≤ exp (-ρ)`)**:
`comp h Ψ = ∑' n, (h.coeff n) • Ψ ^ n`. -/
def comp [IsUltrametricDist K'] (h Ψ : TateAlgebra K' ρ) : TateAlgebra K' ρ :=
  ∑' n : ℕ, h.coeff n • Ψ ^ n

theorem summable_comp [CompleteSpace K'] [IsUltrametricDist K']
    (h : TateAlgebra K' ρ) {Ψ : TateAlgebra K' ρ} (hΨ : ‖Ψ‖ ≤ Real.exp (-ρ)) :
    Summable (fun n : ℕ => h.coeff n • Ψ ^ n) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h.tendsto_zero
  rw [norm_def, gaussNorm_smul]
  exact mul_le_mul_of_nonneg_left
    ((norm_pow_le_pow Ψ n).trans (pow_le_pow_left₀ (norm_nonneg Ψ) hΨ n)) (norm_nonneg _)

theorem norm_comp_le [CompleteSpace K'] [IsUltrametricDist K']
    (h : TateAlgebra K' ρ) {Ψ : TateAlgebra K' ρ} (hΨ : ‖Ψ‖ ≤ Real.exp (-ρ)) :
    ‖comp h Ψ‖ ≤ ‖h‖ := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg h) fun n => ?_
  rw [norm_def, gaussNorm_smul]
  exact (mul_le_mul_of_nonneg_left
    ((norm_pow_le_pow Ψ n).trans (pow_le_pow_left₀ (norm_nonneg Ψ) hΨ n))
    (norm_nonneg _)).trans (term_le_gaussNorm h n)

theorem norm_comp_sub_le [CompleteSpace K'] [IsUltrametricDist K']
    (h : TateAlgebra K' ρ) {Ψ₁ Ψ₂ : TateAlgebra K' ρ}
    (hΨ₁ : ‖Ψ₁‖ ≤ Real.exp (-ρ)) (hΨ₂ : ‖Ψ₂‖ ≤ Real.exp (-ρ)) :
    ‖comp h Ψ₁ - comp h Ψ₂‖ ≤ (‖h‖ / Real.exp (-ρ)) * ‖Ψ₁ - Ψ₂‖ := by
  have hr_pos : 0 < Real.exp (-ρ) := Real.exp_pos _
  have hsum1 := summable_comp h hΨ₁
  have hsum2 := summable_comp h hΨ₂
  rw [comp, comp, ← hsum1.tsum_sub hsum2]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n => ?_
  have hsub_smul : h.coeff n • Ψ₁ ^ n - h.coeff n • Ψ₂ ^ n = h.coeff n • (Ψ₁ ^ n - Ψ₂ ^ n) := by
    rw [← algebraMap_mul_eq_smul, ← algebraMap_mul_eq_smul, ← algebraMap_mul_eq_smul, mul_sub]
  rw [hsub_smul, norm_def, gaussNorm_smul]
  rcases n with _ | n
  · simp only [pow_zero, sub_self, gaussNorm_zero, mul_zero]
    positivity
  · have hpow_sub : Ψ₁ ^ (n + 1) - Ψ₂ ^ (n + 1) =
        (Ψ₁ - Ψ₂) * ∑ i ∈ Finset.range (n + 1), Ψ₁ ^ i * Ψ₂ ^ (n - i) := by
      rw [mul_comm, ← geom_sum₂_mul Ψ₁ Ψ₂ (n + 1)]
      rfl
    have hsum_le : ‖∑ i ∈ Finset.range (n + 1), Ψ₁ ^ i * Ψ₂ ^ (n - i)‖ ≤ (Real.exp (-ρ)) ^ n := by
      refine norm_finset_sum_le_of_forall_le (by positivity) fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc ‖Ψ₁ ^ i * Ψ₂ ^ (n - i)‖ ≤ ‖Ψ₁ ^ i‖ * ‖Ψ₂ ^ (n - i)‖ := norm_mul_le _ _
        _ ≤ ‖Ψ₁‖ ^ i * ‖Ψ₂‖ ^ (n - i) :=
            mul_le_mul (norm_pow_le_pow _ _) (norm_pow_le_pow _ _) (norm_nonneg _) (by positivity)
        _ ≤ (Real.exp (-ρ)) ^ i * (Real.exp (-ρ)) ^ (n - i) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hΨ₁ i)
              (pow_le_pow_left₀ (norm_nonneg _) hΨ₂ _) (by positivity) (by positivity)
        _ = (Real.exp (-ρ)) ^ (i + (n - i)) := (pow_add _ _ _).symm
        _ = (Real.exp (-ρ)) ^ n := by rw [Nat.add_sub_of_le hi']
    have hterm := term_le_gaussNorm h (n + 1)
    rw [pow_succ'] at hterm
    have hcoeff_le : ‖h.coeff (n + 1)‖ * (Real.exp (-ρ)) ^ n ≤ ‖h‖ / Real.exp (-ρ) := by
      rw [le_div_iff₀ hr_pos, norm_def]
      linarith
    rw [hpow_sub]
    calc ‖h.coeff (n + 1)‖ * ‖(Ψ₁ - Ψ₂) * ∑ i ∈ Finset.range (n + 1), Ψ₁ ^ i * Ψ₂ ^ (n - i)‖
        ≤ ‖h.coeff (n + 1)‖ * (‖Ψ₁ - Ψ₂‖ * (Real.exp (-ρ)) ^ n) :=
          mul_le_mul_of_nonneg_left
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)))
            (norm_nonneg _)
      _ = (‖h.coeff (n + 1)‖ * (Real.exp (-ρ)) ^ n) * ‖Ψ₁ - Ψ₂‖ := by ring
      _ ≤ (‖h‖ / Real.exp (-ρ)) * ‖Ψ₁ - Ψ₂‖ :=
          mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)

theorem eval_comp [CompleteSpace K'] [IsUltrametricDist K']
    (h : TateAlgebra K' ρ) {Ψ : TateAlgebra K' ρ} (hΨ : ‖Ψ‖ ≤ Real.exp (-ρ))
    {x : K'} (hx : ‖x‖ ≤ Real.exp (-ρ)) :
    (comp h Ψ).eval x = h.eval (Ψ.eval x) := by
  rw [comp, eval_tsum (summable_comp h hΨ) hx, eval]
  congr 1; ext n
  rw [eval_smul _ _ hx, eval_pow _ _ hx]

/-- **BGR §5.1 Analytic Inverse (`paper.tex` line 682)**:
If `Φ ∈ TateAlgebra K' ρ` satisfies `‖Φ - X‖ < Real.exp (-ρ)`, then there exists
`Ψ ∈ TateAlgebra K' ρ` with `‖Ψ - X‖ ≤ ‖Φ - X‖ < Real.exp (-ρ)` such that:
1. `comp Φ Ψ = X`,
2. For all `y ∈ K'` with `‖y‖ ≤ Real.exp (-ρ)`: `‖Ψ.eval y‖ ≤ Real.exp (-ρ)` and `Φ.eval (Ψ.eval y) = y`,
3. For all `x₁, x₂ ∈ K'` with `‖x₁‖, ‖x₂‖ ≤ Real.exp (-ρ)`: `‖Φ.eval x₁ - Φ.eval x₂‖ = ‖x₁ - x₂‖`
   (isometry, hence injective!),
4. For all `x ∈ K'` with `‖x‖ ≤ Real.exp (-ρ)`: `‖Φ.eval x‖ ≤ Real.exp (-ρ)` and `Ψ.eval (Φ.eval x) = x`! -/
theorem exists_analytic_inverse [CompleteSpace K'] [IsUltrametricDist K']
    {Φ : TateAlgebra K' ρ} (hΦ : ‖Φ - X‖ < Real.exp (-ρ)) :
    ∃ Ψ : TateAlgebra K' ρ,
      ‖Ψ - X‖ ≤ ‖Φ - X‖ ∧
      comp Φ Ψ = X ∧
      (∀ x : K', ‖x‖ ≤ Real.exp (-ρ) → ‖Φ.eval x‖ ≤ Real.exp (-ρ)) ∧
      (∀ y : K', ‖y‖ ≤ Real.exp (-ρ) → ‖Ψ.eval y‖ ≤ Real.exp (-ρ)) ∧
      (∀ x₁ x₂ : K', ‖x₁‖ ≤ Real.exp (-ρ) → ‖x₂‖ ≤ Real.exp (-ρ) →
        ‖Φ.eval x₁ - Φ.eval x₂‖ = ‖x₁ - x₂‖) ∧
      (∀ y : K', ‖y‖ ≤ Real.exp (-ρ) → Φ.eval (Ψ.eval y) = y) ∧
      (∀ x : K', ‖x‖ ≤ Real.exp (-ρ) → Ψ.eval (Φ.eval x) = x) := by
  let h : TateAlgebra K' ρ := Φ - X
  have hr_pos : 0 < Real.exp (-ρ) := Real.exp_pos _
  let q : ℝ := ‖h‖ / Real.exp (-ρ)
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg h) hr_pos.le
  have hq1 : q < 1 := (div_lt_one hr_pos).mpr hΦ
  have hX_norm : ‖(X : TateAlgebra K' ρ)‖ = Real.exp (-ρ) := gaussNorm_X
  -- Banach iteration `Ψ_{k+1} = X - comp h Ψ_k`, starting from `Ψ₀ = X`!
  let T : TateAlgebra K' ρ → TateAlgebra K' ρ := fun Ψ => X - comp h Ψ
  let Ψseq : ℕ → TateAlgebra K' ρ := fun k => T^[k] X
  have hΨ_norm : ∀ k : ℕ, ‖Ψseq k - X‖ ≤ ‖h‖ ∧ ‖Ψseq k‖ ≤ Real.exp (-ρ) := by
    intro k
    induction k with
    | zero => simp [Ψseq, hX_norm]
    | succ k ih =>
      have hsucc : Ψseq (k + 1) = T (Ψseq k) := Function.iterate_succ_apply' T k X
      rw [hsucc]
      dsimp only [T]
      have hsub : X - comp h (Ψseq k) - X = -comp h (Ψseq k) := by ring
      have h1 : ‖X - comp h (Ψseq k) - X‖ ≤ ‖h‖ := by
        rw [hsub, norm_neg]
        exact norm_comp_le h ih.2
      refine ⟨h1, ?_⟩
      exact (norm_sub_le_max_ultra' X (comp h (Ψseq k))).trans
        (max_le hX_norm.le ((norm_comp_le h ih.2).trans hΦ.le))
  have hstep : ∀ k : ℕ, ‖Ψseq (k + 1) - Ψseq k‖ ≤ ‖h‖ * q ^ k := by
    intro k
    induction k with
    | zero =>
      have h1 : Ψseq 1 = X - comp h X := rfl
      have h0 : Ψseq 0 = X := rfl
      rw [zero_add, h1, h0, pow_zero, mul_one]
      have hrew : X - comp h X - X = -comp h X := by ring
      rw [hrew, norm_neg]
      exact norm_comp_le h hX_norm.le
    | succ k ih =>
      have h2 : Ψseq (k + 2) = T (Ψseq (k + 1)) := Function.iterate_succ_apply' T (k + 1) X
      have h1 : Ψseq (k + 1) = T (Ψseq k) := Function.iterate_succ_apply' T k X
      have hrew : Ψseq (k + 2) - Ψseq (k + 1) =
          -(comp h (Ψseq (k + 1)) - comp h (Ψseq k)) := by
        rw [h2, h1]; dsimp only [T]; ring
      rw [hrew, norm_neg]
      calc ‖comp h (Ψseq (k + 1)) - comp h (Ψseq k)‖
          ≤ q * ‖Ψseq (k + 1) - Ψseq k‖ := norm_comp_sub_le h (hΨ_norm (k + 1)).2 (hΨ_norm k).2
        _ ≤ q * (‖h‖ * q ^ k) := mul_le_mul_of_nonneg_left ih hq0
        _ = ‖h‖ * q ^ (k + 1) := by rw [pow_succ]; ring
  obtain ⟨hcauchy, _⟩ := cauchySeq_of_ultra_geom_succ (norm_nonneg h) hq0 hq1 hstep
  obtain ⟨Ψ, hΨ_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hΨ_sub_X : ‖Ψ - X‖ ≤ ‖h‖ :=
    le_of_tendsto (hΨ_lim.sub tendsto_const_nhds).norm (Eventually.of_forall fun k => (hΨ_norm k).1)
  have hΨ_le_r : ‖Ψ‖ ≤ Real.exp (-ρ) :=
    le_of_tendsto hΨ_lim.norm (Eventually.of_forall fun k => (hΨ_norm k).2)
  -- Fixed point equation `Ψ = X - comp h Ψ`!
  have hΨ_fix : Ψ = X - comp h Ψ := by
    have hT_lim : Tendsto (fun k : ℕ => T (Ψseq k)) atTop (nhds (T Ψ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      rw [Metric.tendsto_nhds] at hΨ_lim
      filter_upwards [hΨ_lim ε hε] with k hk
      rw [dist_eq_norm] at hk ⊢
      have hrew : T (Ψseq k) - T Ψ = -(comp h (Ψseq k) - comp h Ψ) := by dsimp only [T]; ring
      rw [hrew, norm_neg]
      calc ‖comp h (Ψseq k) - comp h Ψ‖
          ≤ q * ‖Ψseq k - Ψ‖ := norm_comp_sub_le h (hΨ_norm k).2 hΨ_le_r
        _ ≤ 1 * ‖Ψseq k - Ψ‖ := mul_le_mul_of_nonneg_right hq1.le (norm_nonneg _)
        _ = ‖Ψseq k - Ψ‖ := one_mul _
        _ < ε := hk
    have hshift_lim : Tendsto (fun k : ℕ => T (Ψseq k)) atTop (nhds Ψ) := by
      have : (fun k : ℕ => T (Ψseq k)) = (fun k : ℕ => Ψseq (k + 1)) := by
        funext k; exact (Function.iterate_succ_apply' T k X).symm
      rw [this]
      exact hΨ_lim.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hshift_lim hT_lim
  -- Show `comp Φ Ψ = X`!
  have hcomp_eq : comp Φ Ψ = X := by
    have hΦ_eq : Φ = X + h := by dsimp only [h]; ring
    have hcomp_add : comp (X + h) Ψ = comp X Ψ + comp h Ψ := by
      rw [comp, comp, comp, ← (summable_comp X hΨ_le_r).tsum_add (summable_comp h hΨ_le_r)]
      congr 1; funext n
      simp only [add_coeff, ← algebraMap_mul_eq_smul, map_add, add_mul]
    have hcomp_X : comp X Ψ = Ψ := by
      rw [comp, tsum_eq_single 1 (fun n hn => by simp [hn])]
      simp
    rw [hΦ_eq, hcomp_add, hcomp_X]
    linear_combination hΨ_fix
  -- Check isometry of `Φ.eval` on `{‖x‖ ≤ exp (-ρ)}`!
  have hΦ_le_r : ‖Φ‖ ≤ Real.exp (-ρ) := by
    have hΦ_eq : Φ = X + h := by dsimp only [h]; ring
    rw [hΦ_eq]
    exact (gaussNorm_add_le_max X h).trans (max_le hX_norm.le hΦ.le)
  have hΦ_isom : ∀ x₁ x₂ : K', ‖x₁‖ ≤ Real.exp (-ρ) → ‖x₂‖ ≤ Real.exp (-ρ) →
      ‖Φ.eval x₁ - Φ.eval x₂‖ = ‖x₁ - x₂‖ := by
    intro x₁ x₂ hx₁ hx₂
    by_cases heq : x₁ = x₂
    · subst heq; simp
    have hΦ_eq : Φ = X + h := by dsimp only [h]; ring
    have hdiff : Φ.eval x₁ - Φ.eval x₂ = (x₁ - x₂) + (h.eval x₁ - h.eval x₂) := by
      rw [hΦ_eq, eval_add _ _ hx₁, eval_add _ _ hx₂, eval_X, eval_X]
      ring
    have hh_lip : ‖h.eval x₁ - h.eval x₂‖ ≤ q * ‖x₁ - x₂‖ := by
      -- Apply `norm_comp_sub_le` to constant series `C x₁, C x₂`!
      have hCx₁ : ‖C (ρ := ρ) x₁‖ ≤ Real.exp (-ρ) := by
        rw [norm_def, gaussNorm_le_iff hr_pos.le]
        intro n; by_cases hn : n = 0
        · subst hn; simpa using hx₁
        · simp [hn, hr_pos.le]
      have hCx₂ : ‖C (ρ := ρ) x₂‖ ≤ Real.exp (-ρ) := by
        rw [norm_def, gaussNorm_le_iff hr_pos.le]
        intro n; by_cases hn : n = 0
        · subst hn; simpa using hx₂
        · simp [hn, hr_pos.le]
      have hev : (comp h (C x₁) - comp h (C x₂)).eval 0 = h.eval x₁ - h.eval x₂ := by
        have h0 : ‖(0 : K')‖ ≤ Real.exp (-ρ) := by rw [norm_zero]; exact hr_pos.le
        rw [eval_sub _ _ h0, eval_comp h hCx₁ h0, eval_comp h hCx₂ h0, eval_C, eval_C]
      have hCsub : ‖C (ρ := ρ) x₁ - C (ρ := ρ) x₂‖ = ‖x₁ - x₂‖ := by
        have : C (ρ := ρ) x₁ - C (ρ := ρ) x₂ = C (ρ := ρ) (x₁ - x₂) := by
          ext n; simp only [sub_coeff, C_coeff]; split_ifs <;> simp
        rw [this, norm_def]
        apply le_antisymm
        · rw [gaussNorm_le_iff (norm_nonneg _)]
          intro n; by_cases hn : n = 0
          · subst hn; simp
          · simp [hn, norm_nonneg]
        · have h0 := term_le_gaussNorm (C (ρ := ρ) (x₁ - x₂)) 0
          simpa using h0
      calc ‖h.eval x₁ - h.eval x₂‖
          = ‖(comp h (C x₁) - comp h (C x₂)).eval 0‖ := by rw [hev]
        _ ≤ ‖comp h (C x₁) - comp h (C x₂)‖ := norm_eval_le _ (by rw [norm_zero]; exact hr_pos.le)
        _ ≤ q * ‖C x₁ - C x₂‖ := norm_comp_sub_le h hCx₁ hCx₂
        _ = q * ‖x₁ - x₂‖ := by rw [hCsub]
    have hlt : ‖h.eval x₁ - h.eval x₂‖ < ‖x₁ - x₂‖ :=
      hh_lip.trans_lt (by
        calc q * ‖x₁ - x₂‖ < 1 * ‖x₁ - x₂‖ :=
              mul_lt_mul_of_pos_right hq1 (norm_pos_iff.mpr (sub_ne_zero.mpr heq))
          _ = ‖x₁ - x₂‖ := one_mul _)
    rw [hdiff, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  have hΦΨ : ∀ y : K', ‖y‖ ≤ Real.exp (-ρ) → Φ.eval (Ψ.eval y) = y := fun y hy => by
    rw [← eval_comp Φ hΨ_le_r hy, hcomp_eq, eval_X]
  refine ⟨Ψ, hΨ_sub_X, hcomp_eq,
    fun x hx => (norm_eval_le Φ hx).trans hΦ_le_r,
    fun y hy => (norm_eval_le Ψ hy).trans hΨ_le_r,
    hΦ_isom, hΦΨ, fun x hx => ?_⟩
  have hΦx_le : ‖Φ.eval x‖ ≤ Real.exp (-ρ) := (norm_eval_le Φ hx).trans hΦ_le_r
  have hΨΦx_le : ‖Ψ.eval (Φ.eval x)‖ ≤ Real.exp (-ρ) := (norm_eval_le Ψ hΦx_le).trans hΨ_le_r
  have heq_Φ : Φ.eval (Ψ.eval (Φ.eval x)) = Φ.eval x := hΦΨ (Φ.eval x) hΦx_le
  have h0 : ‖Ψ.eval (Φ.eval x) - x‖ = 0 := by
    rw [← hΦ_isom _ _ hΨΦx_le hx, heq_Φ, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

end TateAlgebra

/-- **Theorem 5.6(2) (`thm:descent`, part 2 — Closed-Disc Analytic Isomorphism & `K`-Point Bijection)**
(`paper.tex` lines 659, 682):
Let `D` be an open disc with semilinear `G`-action over `K'/K` and let `z₀` be a `K`-point of `D`.
For every `ε > 0`, there exist:
- `ρ ∈ Γ_K ∩ (0, ε)` (specifically `ρ = (q_ρ : ℝ)` with `IsZInvP p q_ρ`),
- `a ∈ K'^\times` with `0 < addVal a < ε / 2` and `addVal a ∈ ℚ` (so `ρ' := ρ + addVal a ∈ ℚ Γ_K ∩ (0, ε)`),
- mutual-inverse Tate series `Φ, Ψ ∈ TateAlgebra K' ρ` with `‖Φ - X‖ < exp (-ρ)` and `‖Ψ - X‖ < exp (-ρ)`,
such that `x ↦ z₀ + a * Φ.eval x` is a bijection from `{x ∈ K' | ‖x‖ ≤ exp (-ρ)}` onto
`{z ∈ K' | ‖z - z₀‖ ≤ exp (-ρ')}` (with analytic inverse `z ↦ Ψ.eval (a⁻¹ * (z - z₀))`),
AND maps `{x ∈ K | ‖x‖ ≤ exp (-ρ)}` **bijectively** onto the set of `K`-points of `D` in
`{z ∈ K' | ‖z - z₀‖ ≤ exp (-ρ')}`! -/
theorem thm_descent_closedDisc_bijection {K K' : Type*}
    [NormedField K] [CharP K p] [PerfectField K] [IsUltrametricDist K]
    [NormedField K'] [CharP K' p] [Algebra K K'] [FiniteDimensional K K'] [IsGalois K K']
    [CompleteSpace K'] [IsUltrametricDist K']
    (hiso_alg : ∀ x : K, ‖algebraMap K K' x‖ = ‖x‖)
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    {t : K} (ht : ‖t‖ = Real.exp (-1))
    (TU : TameUniformizer p K K' t)
    (D : SemilinearOpenDisc K K')
    {z₀ : K'} (hz₀ : D.IsKPoint z₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (q_ρ : ℚ) (a : K') (Φ Ψ : TateAlgebra K' (q_ρ : ℝ)),
      IsZInvP p q_ρ ∧
      0 < (q_ρ : ℝ) ∧ (q_ρ : ℝ) < ε / 2 ∧
      a ≠ 0 ∧ 0 < addVal a ∧ addVal a < ε / 2 ∧ (∃ q_a : ℚ, addVal a = (q_a : ℝ)) ∧
      ‖Φ - TateAlgebra.X‖ < Real.exp (-(q_ρ : ℝ)) ∧
      ‖Ψ - TateAlgebra.X‖ < Real.exp (-(q_ρ : ℝ)) ∧
      TateAlgebra.comp Φ Ψ = TateAlgebra.X ∧
      -- Closed-disc analytic isomorphism `{v(x) ≥ ρ} ↔ {v(Z - z₀) ≥ ρ'}` (`ρ' = ρ + addVal a < ε`)!
      (∀ x : K', ‖x‖ ≤ Real.exp (-(q_ρ : ℝ)) →
        ‖(z₀ + a * Φ.eval x) - z₀‖ ≤ Real.exp (-((q_ρ : ℝ) + addVal a)) ∧
        Ψ.eval (a⁻¹ * ((z₀ + a * Φ.eval x) - z₀)) = x) ∧
      (∀ z : K', ‖z - z₀‖ ≤ Real.exp (-((q_ρ : ℝ) + addVal a)) →
        ‖Ψ.eval (a⁻¹ * (z - z₀))‖ ≤ Real.exp (-(q_ρ : ℝ)) ∧
        z₀ + a * Φ.eval (Ψ.eval (a⁻¹ * (z - z₀))) = z) ∧
      -- Bijection on `K`-points!
      (∀ x : K, ‖x‖ ≤ Real.exp (-(q_ρ : ℝ)) →
        D.IsKPoint (z₀ + a * Φ.eval (algebraMap K K' x))) ∧
      (∀ z : K', ‖z - z₀‖ ≤ Real.exp (-((q_ρ : ℝ) + addVal a)) → D.IsKPoint z →
        ∃! x : K, ‖x‖ ≤ Real.exp (-(q_ρ : ℝ)) ∧ z₀ + a * Φ.eval (algebraMap K K' x) = z) := by
  -- 1. Centre `D` at `z₀` (so `c_σ = 0`) and apply Step 1 with `δ = ε / 2`!
  let D0 := D.centerAt hiso_G hz₀
  obtain ⟨a, ha_ne, ha_lt1, ha_gt_c, ha_pos, ha_lt_eps2, ha_rat, hu'_lt1, ha_high⟩ :=
    descent_step1_linear_normalization (p := p) hiso_alg hiso_G ht TU D0 (by positivity : 0 < ε / 2)
  let D' := D0.rescale hiso_G ha_ne ha_lt1 ha_gt_c
  have hD'0 : ∀ σ : K' ≃ₐ[K] K', D'.G σ 0 = 0 := fun σ => by
    change (σ a)⁻¹ * D0.G σ 0 * a ^ 0 = 0
    rw [D.centerAt_coeff_zero hiso_G hz₀ σ, mul_zero, zero_mul]
  -- 2. Choose `ρ = (q_ρ : ℝ) ∈ Γ_K ∩ (0, ε / 2)` via `exists_zinvp_in_Ioo`!
  obtain ⟨q_ρ, hq_ρ, hρ_pos, hρ_lt_eps2⟩ := exists_zinvp_in_Ioo (p := p) (by positivity : 0 < ε / 2)
  let ρ : ℝ := (q_ρ : ℝ)
  -- 3. Set up Step 2 in `A = TateAlgebra K' ρ` with `Φ₀ = X`!
  let GA := TateAlgebra.ultrametricGAlgebra ρ hiso_G
  let Mb : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun σ : K' ≃ₐ[K] K' => ‖D'.G σ 1 - 1‖)
  have hMb_lt1 : Mb < 1 := by
    rw [Finset.sup'_lt_iff]; exact fun σ _ => hu'_lt1 σ
  let β₀ : ℝ := -Real.log (max Mb (1 / 2))
  have hβ₀_pos : 0 < β₀ := by
    have hpos : 0 < max Mb (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hlt1 : max Mb (1 / 2) < 1 := max_lt hMb_lt1 (by norm_num)
    linarith [Real.log_neg hpos hlt1]
  have hu'_le_exp : ∀ σ : K' ≃ₐ[K] K', ‖D'.G σ 1 - 1‖ ≤ Real.exp (-β₀) := fun σ => by
    have hpos : 0 < max Mb (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have h1 : Real.exp (-β₀) = max Mb (1 / 2) := by
      dsimp only [β₀]; rw [neg_neg, Real.exp_log hpos]
    rw [h1]
    exact (Finset.le_sup' (fun τ : K' ≃ₐ[K] K' => ‖D'.G τ 1 - 1‖) (Finset.mem_univ σ)).trans (le_max_left _ _)
  let ε₁ : ℝ := addVal a
  let κ : ℝ := min β₀ (ε₁ + ρ)
  have hκ_pos : 0 < κ := lt_min hβ₀_pos (by linarith)
  have hX_norm : ‖(TateAlgebra.X : TateAlgebra K' ρ)‖ = Real.exp (-ρ) := TateAlgebra.gaussNorm_X
  have hX_lt1 : ‖(TateAlgebra.X : TateAlgebra K' ρ)‖ < 1 := by
    rw [hX_norm, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have ha_norm : ‖a‖ = Real.exp (-ε₁) := norm_eq_exp_neg_addVal ha_ne
  -- Verify initial bounds at `Φ₀ = X`:
  -- `‖c_σ(X)‖_ρ ≤ exp (-(ρ + κ))` and `‖u_σ(X) - 1‖_ρ ≤ exp (-κ)`!
  have hc₀ : ∀ σ : K' ≃ₐ[K] K',
      ‖evalA (D'.G σ) (TateAlgebra.X : TateAlgebra K' ρ) - GA.act σ TateAlgebra.X‖ ≤
        Real.exp (-(ρ + κ)) := by
    intro σ
    have hactX : GA.act σ (TateAlgebra.X : TateAlgebra K' ρ) = TateAlgebra.X := by
      ext n; change σ (if n = 1 then 1 else 0) = if n = 1 then 1 else 0
      split_ifs <;> simp
    rw [hactX]
    have hsum := summable_evalA GA (D'.coeff_le_one σ) hX_lt1
    have hsum1 : Summable (fun n : ℕ => algebraMap K' (TateAlgebra K' ρ) (D'.G σ (n + 1)) *
        (TateAlgebra.X : TateAlgebra K' ρ) ^ (n + 1)) :=
      hsum.comp_injective Nat.succ_injective
    have hsplit : evalA (D'.G σ) (TateAlgebra.X : TateAlgebra K' ρ) - TateAlgebra.X =
        algebraMap K' (TateAlgebra K' ρ) (D'.G σ 1 - 1) * TateAlgebra.X +
        ∑' n : ℕ, algebraMap K' (TateAlgebra K' ρ) (D'.G σ (n + 2)) *
          (TateAlgebra.X : TateAlgebra K' ρ) ^ (n + 2) := by
      rw [evalA, hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add, hD'0 σ, map_zero, zero_mul, zero_add]
      simp only [map_sub, map_one, sub_mul, one_mul]
      ring
    rw [hsplit]
    have ht1 : ‖algebraMap K' (TateAlgebra K' ρ) (D'.G σ 1 - 1) * TateAlgebra.X‖ ≤
        Real.exp (-(ρ + κ)) := by
      rw [GA.norm_algebraMap_mul, hX_norm]
      calc ‖D'.G σ 1 - 1‖ * Real.exp (-ρ)
          ≤ Real.exp (-β₀) * Real.exp (-ρ) :=
            mul_le_mul_of_nonneg_right (hu'_le_exp σ) (Real.exp_pos _).le
        _ = Real.exp (-(ρ + β₀)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(ρ + κ)) := Real.exp_le_exp.mpr (by linarith [min_le_left β₀ (ε₁ + ρ)])
    have ht2 : ‖∑' n : ℕ, algebraMap K' (TateAlgebra K' ρ) (D'.G σ (n + 2)) *
        (TateAlgebra.X : TateAlgebra K' ρ) ^ (n + 2)‖ ≤ Real.exp (-(ρ + κ)) := by
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (Real.exp_pos _).le fun n => ?_
      rw [GA.norm_algebraMap_mul]
      have hcn : ‖D'.G σ (n + 2)‖ ≤ Real.exp (-ε₁) ^ (n + 1) := by
        simpa [ha_norm] using ha_high σ (n + 2) (by omega)
      have hXn : ‖(TateAlgebra.X : TateAlgebra K' ρ) ^ (n + 2)‖ ≤ Real.exp (-ρ) ^ (n + 2) :=
        (norm_pow_le_pow _ _).trans (by rw [hX_norm])
      have hprod_lt1 : Real.exp (-(ε₁ + ρ)) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      calc ‖D'.G σ (n + 2)‖ * ‖(TateAlgebra.X : TateAlgebra K' ρ) ^ (n + 2)‖
          ≤ Real.exp (-ε₁) ^ (n + 1) * Real.exp (-ρ) ^ (n + 2) :=
            mul_le_mul hcn hXn (norm_nonneg _) (by positivity)
        _ = (Real.exp (-ε₁) * Real.exp (-ρ)) ^ (n + 1) * Real.exp (-ρ) := by
            rw [mul_pow, pow_succ]; ring
        _ = Real.exp (-(ε₁ + ρ)) ^ (n + 1) * Real.exp (-ρ) := by
            rw [← Real.exp_add, ← neg_add]
        _ ≤ Real.exp (-(ε₁ + ρ)) ^ 1 * Real.exp (-ρ) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (Real.exp_pos _).le hprod_lt1 (Nat.succ_pos n))
              (Real.exp_pos _).le
        _ = Real.exp (-(ρ + (ε₁ + ρ))) := by rw [pow_one, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(ρ + κ)) := Real.exp_le_exp.mpr (by linarith [min_le_right β₀ (ε₁ + ρ)])
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht1 ht2)
  have hu₀ : ∀ σ : K' ≃ₐ[K] K',
      ‖derivA (D'.G σ) (TateAlgebra.X : TateAlgebra K' ρ) - 1‖ ≤ Real.exp (-κ) := by
    intro σ
    have hsum := summable_derivA GA (D'.coeff_le_one σ) hX_lt1
    have hsplit : derivA (D'.G σ) (TateAlgebra.X : TateAlgebra K' ρ) - 1 =
        algebraMap K' (TateAlgebra K' ρ) (D'.G σ 1 - 1) +
        ∑' n : ℕ, algebraMap K' (TateAlgebra K' ρ) (((n + 2 : ℕ) : K') * D'.G σ (n + 2)) *
          (TateAlgebra.X : TateAlgebra K' ρ) ^ (n + 1) := by
      rw [derivA, hsum.tsum_eq_zero_add]
      simp only [pow_zero, mul_one, map_sub, map_one]
      have h0 : algebraMap K' (TateAlgebra K' ρ) (((0 + 1 : ℕ) : K') * D'.G σ 1) =
          algebraMap K' (TateAlgebra K' ρ) (D'.G σ 1) := by simp
      rw [h0]
      abel
    rw [hsplit]
    have ht1 : ‖algebraMap K' (TateAlgebra K' ρ) (D'.G σ 1 - 1)‖ ≤ Real.exp (-κ) := by
      rw [GA.norm_algebraMap]
      exact (hu'_le_exp σ).trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_left β₀ (ε₁ + ρ))))
    have ht2 : ‖∑' n : ℕ, algebraMap K' (TateAlgebra K' ρ) (((n + 2 : ℕ) : K') * D'.G σ (n + 2)) *
        (TateAlgebra.X : TateAlgebra K' ρ) ^ (n + 1)‖ ≤ Real.exp (-κ) := by
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (Real.exp_pos _).le fun n => ?_
      rw [GA.norm_algebraMap_mul, norm_mul]
      have hcn : ‖D'.G σ (n + 2)‖ ≤ Real.exp (-ε₁) ^ (n + 1) := by
        simpa [ha_norm] using ha_high σ (n + 2) (by omega)
      have hXn : ‖(TateAlgebra.X : TateAlgebra K' ρ) ^ (n + 1)‖ ≤ Real.exp (-ρ) ^ (n + 1) :=
        (norm_pow_le_pow _ _).trans (by rw [hX_norm])
      have hprod_lt1 : Real.exp (-(ε₁ + ρ)) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      calc ‖((n + 2 : ℕ) : K')‖ * ‖D'.G σ (n + 2)‖ * ‖(TateAlgebra.X : TateAlgebra K' ρ) ^ (n + 1)‖
          ≤ 1 * Real.exp (-ε₁) ^ (n + 1) * Real.exp (-ρ) ^ (n + 1) :=
            mul_le_mul (mul_le_mul (Section5.norm_natCast_le_one _) hcn (norm_nonneg _) zero_le_one)
              hXn (norm_nonneg _) (by positivity)
        _ = Real.exp (-(ε₁ + ρ)) ^ (n + 1) := by
            rw [one_mul, ← mul_pow, ← Real.exp_add]; congr 2; ring
        _ ≤ Real.exp (-(ε₁ + ρ)) ^ 1 :=
            pow_le_pow_of_le_one (Real.exp_pos _).le hprod_lt1 (Nat.succ_pos n)
        _ ≤ Real.exp (-κ) := by rw [pow_one]; exact Real.exp_le_exp.mpr (neg_le_neg (min_le_right β₀ (ε₁ + ρ)))
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht1 ht2)
  -- 4. Run Step 2 iteration in `TateAlgebra K' ρ` with `γ₀ = ρ + κ`, `β_* = κ`, `δ_tr = min κ ρ / 4`!
  let δ_tr : ℝ := min κ ρ / 4
  have hδ_pos : 0 < δ_tr := by dsimp only [δ_tr]; exact div_pos (lt_min hκ_pos hρ_pos) (by norm_num)
  have hδ_le : δ_tr ≤ κ / 4 := div_le_div_of_nonneg_right (min_le_left κ ρ) (by norm_num)
  have hκ_le_sub : κ ≤ (ρ + κ) - δ_tr := by
    have : δ_tr ≤ ρ / 4 := div_le_div_of_nonneg_right (min_le_right κ ρ) (by norm_num)
    linarith
  obtain ⟨Φ, hΦ_lt1, hΦ_diff, hΦ_fix⟩ :=
    descent_step2_iterate (p := p) hiso_alg hiso_G ht GA D'.coeff_le_one
      (fun σ τ Ψ hΨ => TateAlgebra.cocycle_in_tateAlgebra hiso_alg hiso_G ht D' σ τ hΨ)
      hX_lt1 hκ_pos (by linarith) hδ_pos hδ_le hκ_le_sub hc₀ hu₀
  -- Notice `‖Φ - X‖ ≤ exp (-(ρ + κ - δ_tr)) < exp (-ρ)`!
  have hΦ_sub_X : ‖Φ - TateAlgebra.X‖ < Real.exp (-ρ) :=
    hΦ_diff.trans_lt (Real.exp_lt_exp.mpr (by
      have : δ_tr ≤ κ / 4 := hδ_le
      linarith))
  -- 5. Apply BGR §5.1 Analytic Inverse (`TateAlgebra.exists_analytic_inverse`)!
  obtain ⟨Ψ, hΨ_sub_X_le, hcomp_eq, hΦ_maps, hΨ_maps, hΦ_isom, hΦΨ, hΨΦ⟩ :=
    TateAlgebra.exists_analytic_inverse hΦ_sub_X
  have hΨ_sub_X : ‖Ψ - TateAlgebra.X‖ < Real.exp (-ρ) := hΨ_sub_X_le.trans_lt hΦ_sub_X
  -- Helper: `∀ x, ‖x‖ ≤ exp (-ρ) → ‖a * Φ.eval x‖ ≤ exp (-(ρ + ε₁))`.
  have hmul_norm : ∀ x : K', ‖x‖ ≤ Real.exp (-ρ) →
      ‖(z₀ + a * Φ.eval x) - z₀‖ ≤ Real.exp (-(ρ + ε₁)) := fun x hx => by
    have hrew : (z₀ + a * Φ.eval x) - z₀ = a * Φ.eval x := by ring
    rw [hrew, norm_mul, ha_norm]
    calc Real.exp (-ε₁) * ‖Φ.eval x‖ ≤ Real.exp (-ε₁) * Real.exp (-ρ) :=
          mul_le_mul_of_nonneg_left (hΦ_maps x hx) (Real.exp_pos _).le
      _ = Real.exp (-(ρ + ε₁)) := by rw [← Real.exp_add]; congr 1; ring
  have hdiv_norm : ∀ z : K', ‖z - z₀‖ ≤ Real.exp (-(ρ + ε₁)) →
      ‖a⁻¹ * (z - z₀)‖ ≤ Real.exp (-ρ) := fun z hz => by
    rw [norm_mul, norm_inv, ha_norm, ← Real.exp_neg, neg_neg]
    calc Real.exp ε₁ * ‖z - z₀‖ ≤ Real.exp ε₁ * Real.exp (-(ρ + ε₁)) :=
          mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
      _ = Real.exp (-ρ) := by rw [← Real.exp_add]; congr 1; ring
  -- Helper: for any `x ∈ K'` with `‖x‖ ≤ exp (-ρ)`, `Φ.eval x` has norm `< 1`,
  -- and `σ (Φ.eval x) = evalUnitDisc (D'.G σ) (Φ.eval (σ x))`!
  have hΦ_sigma : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖x‖ ≤ Real.exp (-ρ) →
      σ (Φ.eval x) = evalUnitDisc (D'.G σ) (Φ.eval (σ x)) := fun σ x hx => by
    have hσx : ‖σ x‖ ≤ Real.exp (-ρ) := by rw [hiso_G]; exact hx
    rw [← TateAlgebra.eval_mapEquiv hiso_G σ Φ hx]
    change (GA.act σ Φ).eval (σ x) = _
    rw [hΦ_fix σ, TateAlgebra.eval_evalA hiso_G (D'.coeff_le_one σ) hΦ_lt1 hσx]
  refine ⟨q_ρ, a, Φ, Ψ, hq_ρ, hρ_pos, hρ_lt_eps2, ha_ne, ha_pos, ha_lt_eps2, ha_rat,
    hΦ_sub_X, hΨ_sub_X, hcomp_eq, ?_, ?_, ?_, ?_⟩
  · -- Forward closed-disc map
    intro x hx
    refine ⟨hmul_norm x hx, ?_⟩
    have hrew : a⁻¹ * (z₀ + a * Φ.eval x - z₀) = Φ.eval x := by
      have : z₀ + a * Φ.eval x - z₀ = a * Φ.eval x := by ring
      rw [this, inv_mul_cancel_left₀ ha_ne]
    rw [hrew]
    exact hΨΦ x hx
  · -- Inverse closed-disc map
    intro z hz
    have hu := hdiv_norm z hz
    refine ⟨hΨ_maps _ hu, ?_⟩
    rw [hΦΨ _ hu, mul_inv_cancel_left₀ ha_ne]
    ring
  · -- `K`-points forward: `x ∈ K, ‖x‖ ≤ exp (-ρ) → D.IsKPoint (z₀ + a * Φ.eval (algebraMap K K' x))`
    intro x hx
    have hx' : ‖algebraMap K K' x‖ ≤ Real.exp (-ρ) := by rw [hiso_alg]; exact hx
    have hΦx_lt1 : ‖Φ.eval (algebraMap K K' x)‖ < 1 :=
      (hΦ_maps _ hx').trans_lt (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith))
    have hD'_pt : D'.IsKPoint (Φ.eval (algebraMap K K' x)) := by
      refine ⟨hΦx_lt1, fun σ => ?_⟩
      rw [hΦ_sigma σ _ hx', AlgEquiv.commutes]
    have hD0_pt : D0.IsKPoint (a * Φ.eval (algebraMap K K' x)) :=
      D0.rescale_isKPoint hiso_G ha_ne ha_lt1 ha_gt_c hD'_pt
    exact (D.centerAt_isKPoint_iff hiso_G hz₀ hD0_pt.1).mp hD0_pt
  · -- `K`-points backward (existence & uniqueness of `x ∈ K`)!
    intro z hz hz_pt
    have hu := hdiv_norm z hz
    let x' : K' := Ψ.eval (a⁻¹ * (z - z₀))
    have hx'_le : ‖x'‖ ≤ Real.exp (-ρ) := hΨ_maps _ hu
    have hΦx'_eq : Φ.eval x' = a⁻¹ * (z - z₀) := hΦΨ _ hu
    have hz_eq : z₀ + a * Φ.eval x' = z := by rw [hΦx'_eq, mul_inv_cancel_left₀ ha_ne]; ring
    -- Show `∀ σ : K' ≃ₐ[K] K', σ x' = x'`!
    have hx'_fixed : ∀ σ : K' ≃ₐ[K] K', σ x' = x' := by
      intro σ
      have hΦx'_lt1 : ‖Φ.eval x'‖ < 1 :=
        (hΦ_maps x' hx'_le).trans_lt (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith))
      have haΦ_lt1 : ‖a * Φ.eval x'‖ < 1 := by
        rw [norm_mul]
        calc ‖a‖ * ‖Φ.eval x'‖ ≤ 1 * ‖Φ.eval x'‖ := mul_le_mul_of_nonneg_right ha_lt1.le (norm_nonneg _)
          _ = ‖Φ.eval x'‖ := one_mul _
          _ < 1 := hΦx'_lt1
      have hD0_pt : D0.IsKPoint (a * Φ.eval x') :=
        (D.centerAt_isKPoint_iff hiso_G hz₀ haΦ_lt1).mpr (hz_eq.symm ▸ hz_pt)
      -- From `D0.IsKPoint (a * Φ.eval x')`, deduce `σ (Φ.eval x') = evalUnitDisc (D'.G σ) (Φ.eval x')`!
      have hσΦ_eq : σ (Φ.eval x') = evalUnitDisc (D'.G σ) (Φ.eval x') := by
        rw [D0.rescale_eval hiso_G ha_ne ha_lt1 ha_gt_c σ (Φ.eval x'), ← hD0_pt.2 σ, map_mul,
          inv_mul_cancel_left₀ ((map_ne_zero σ).mpr ha_ne)]
      -- Compare with `hΦ_sigma σ x' hx'_le : σ (Φ.eval x') = evalUnitDisc (D'.G σ) (Φ.eval (σ x'))`!
      have hev_eq : evalUnitDisc (D'.G σ) (Φ.eval (σ x')) = evalUnitDisc (D'.G σ) (Φ.eval x') :=
        (hΦ_sigma σ x' hx'_le).symm.trans hσΦ_eq
      have hσx'_le : ‖σ x'‖ ≤ Real.exp (-ρ) := by rw [hiso_G]; exact hx'_le
      have hΦσx'_lt1 : ‖Φ.eval (σ x')‖ < 1 :=
        (hΦ_maps _ hσx'_le).trans_lt (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith))
      -- `evalUnitDisc (D'.G σ)` is an isometry (hence injective!) on `{‖w‖ < 1}`!
      have hΦ_eq : Φ.eval (σ x') = Φ.eval x' := by
        have h0 : ‖Φ.eval (σ x') - Φ.eval x'‖ = 0 := by
          rw [← norm_evalUnitDisc_sub_eq (D'.coeff_le_one σ) (D'.coeff_one_eq_one σ) hΦσx'_lt1 hΦx'_lt1,
            hev_eq, sub_self, norm_zero]
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      -- `Φ.eval` is an isometry (hence injective!) on `{‖w‖ ≤ exp (-ρ)}`!
      have h0 : ‖σ x' - x'‖ = 0 := by
        rw [← hΦ_isom _ _ hσx'_le hx'_le, hΦ_eq, sub_self, norm_zero]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    -- By Galois theory (`IsGalois.fixedField_top`), `x' ∈ Set.range (algebraMap K K')`!
    have hx'_mem_bot : x' ∈ (⊥ : IntermediateField K K') := by
      rw [← IsGalois.fixedField_top (F := K) (E := K')]
      intro ⟨σ, _⟩
      exact hx'_fixed σ
    obtain ⟨xK, hxK_eq⟩ := IntermediateField.mem_bot.mp hx'_mem_bot
    refine ⟨xK, ⟨by rw [← hiso_alg, hxK_eq]; exact hx'_le, by rw [hxK_eq]; exact hz_eq⟩, ?_⟩
    rintro yK ⟨hyK_le, hyK_eq⟩
    have hΦ_eq : Φ.eval (algebraMap K K' yK) = Φ.eval (algebraMap K K' xK) := by
      have h1 : a * Φ.eval (algebraMap K K' yK) = a * Φ.eval (algebraMap K K' xK) := by
        rw [hxK_eq]
        linear_combination hyK_eq - hz_eq
      exact mul_left_cancel₀ ha_ne h1
    have h0 : ‖algebraMap K K' yK - algebraMap K K' xK‖ = 0 := by
      rw [← hΦ_isom _ _ (by rw [hiso_alg]; exact hyK_le) (hxK_eq ▸ hx'_le), hΦ_eq, sub_self, norm_zero]
    exact (algebraMap K K').injective (sub_eq_zero.mp (norm_eq_zero.mp h0))

end TateAlgebraAndPart2

/-! ## Section 5.10: Theorem 5.7 (`thm:disc`) — The Disc Theorem over `𝔽̂₀` -/

section TheoremDisc

variable {p : ℕ} [Fact p.Prime]

/-- Base change of a Tate series `f : TateAlgebra K' ρ` along an isometric field embedding
`algebraMap K' L'` to `TateAlgebra L' ρ`. -/
def TateAlgebra.mapCoeffs {K' L' : Type*} [NormedField K'] [NormedField L'] [Algebra K' L']
    {ρ : ℝ} (hiso : ∀ x : K', ‖algebraMap K' L' x‖ = ‖x‖) (f : TateAlgebra K' ρ) :
    TateAlgebra L' ρ where
  coeff n := algebraMap K' L' (f.coeff n)
  tendsto_zero := by simpa [hiso] using f.tendsto_zero

theorem TateAlgebra.norm_mapCoeffs {K' L' : Type*} [NormedField K'] [NormedField L'] [Algebra K' L']
    [IsUltrametricDist K'] [IsUltrametricDist L']
    {ρ : ℝ} (hiso : ∀ x : K', ‖algebraMap K' L' x‖ = ‖x‖) (f : TateAlgebra K' ρ) :
    ‖f.mapCoeffs hiso‖ = ‖f‖ := by
  change (⨆ n : ℕ, ‖algebraMap K' L' (f.coeff n)‖ * (Real.exp (-ρ)) ^ n) =
    ⨆ n : ℕ, ‖f.coeff n‖ * (Real.exp (-ρ)) ^ n
  simp_rw [hiso]

theorem TateAlgebra.mapCoeffs_X {K' L' : Type*} [NormedField K'] [NormedField L'] [Algebra K' L']
    {ρ : ℝ} (hiso : ∀ x : K', ‖algebraMap K' L' x‖ = ‖x‖) :
    (TateAlgebra.X (K' := K') (ρ := ρ)).mapCoeffs hiso = TateAlgebra.X := by
  ext n
  change algebraMap K' L' (if n = 1 then 1 else 0) = if n = 1 then 1 else 0
  split_ifs <;> simp

theorem TateAlgebra.mapCoeffs_sub {K' L' : Type*} [NormedField K'] [NormedField L'] [Algebra K' L']
    [IsUltrametricDist K'] [IsUltrametricDist L']
    {ρ : ℝ} (hiso : ∀ x : K', ‖algebraMap K' L' x‖ = ‖x‖) (f g : TateAlgebra K' ρ) :
    (f - g).mapCoeffs hiso = f.mapCoeffs hiso - g.mapCoeffs hiso := by
  ext n
  simp only [mapCoeffs, sub_coeff, map_sub]

theorem TateAlgebra.mapCoeffs_add {K' L' : Type*} [NormedField K'] [NormedField L'] [Algebra K' L']
    [IsUltrametricDist K'] [IsUltrametricDist L']
    {ρ : ℝ} (hiso : ∀ x : K', ‖algebraMap K' L' x‖ = ‖x‖) (f g : TateAlgebra K' ρ) :
    (f + g).mapCoeffs hiso = f.mapCoeffs hiso + g.mapCoeffs hiso := by
  ext n
  change algebraMap K' L' (f.coeff n + g.coeff n) = _
  simp [map_add, mapCoeffs]

theorem TateAlgebra.mapCoeffs_mul {K' L' : Type*} [NormedField K'] [NormedField L'] [Algebra K' L']
    [IsUltrametricDist K'] [IsUltrametricDist L']
    {ρ : ℝ} (hiso : ∀ x : K', ‖algebraMap K' L' x‖ = ‖x‖) (f g : TateAlgebra K' ρ) :
    (f * g).mapCoeffs hiso = f.mapCoeffs hiso * g.mapCoeffs hiso := by
  ext n
  change algebraMap K' L' (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, f.coeff q.1 * g.coeff q.2) = _
  simp [map_sum, map_mul, mapCoeffs]

theorem TateAlgebra.mapCoeffs_pow {K' L' : Type*} [NormedField K'] [NormedField L'] [Algebra K' L']
    [IsUltrametricDist K'] [IsUltrametricDist L']
    {ρ : ℝ} (hiso : ∀ x : K', ‖algebraMap K' L' x‖ = ‖x‖) (f : TateAlgebra K' ρ) (n : ℕ) :
    (f ^ n).mapCoeffs hiso = (f.mapCoeffs hiso) ^ n := by
  induction n with
  | zero =>
    ext m
    change algebraMap K' L' (if m = 0 then 1 else 0) = if m = 0 then 1 else 0
    split_ifs <;> simp
  | succ n ih => rw [pow_succ, pow_succ, mapCoeffs_mul, ih]

theorem TateAlgebra.mapCoeffs_smul {K' L' : Type*} [NormedField K'] [NormedField L'] [Algebra K' L']
    {ρ : ℝ} (hiso : ∀ x : K', ‖algebraMap K' L' x‖ = ‖x‖) (a : K') (f : TateAlgebra K' ρ) :
    (a • f).mapCoeffs hiso = (algebraMap K' L' a) • (f.mapCoeffs hiso) := by
  ext n
  change algebraMap K' L' (a * f.coeff n) = _
  simp [map_mul, mapCoeffs]

theorem TateAlgebra.mapCoeffs_comp {K' L' : Type*} [NormedField K'] [NormedField L'] [Algebra K' L']
    [CompleteSpace K'] [IsUltrametricDist K'] [CompleteSpace L'] [IsUltrametricDist L']
    {ρ : ℝ} (hiso : ∀ x : K', ‖algebraMap K' L' x‖ = ‖x‖)
    (Φ Ψ : TateAlgebra K' ρ) (hΨ : ‖Ψ‖ ≤ Real.exp (-ρ)) :
    (TateAlgebra.comp Φ Ψ).mapCoeffs hiso =
      TateAlgebra.comp (Φ.mapCoeffs hiso) (Ψ.mapCoeffs hiso) := by
  let hom : TateAlgebra K' ρ →+ TateAlgebra L' ρ :=
    { toFun := TateAlgebra.mapCoeffs hiso
      map_zero' := by ext n; simp [mapCoeffs]
      map_add' := TateAlgebra.mapCoeffs_add hiso }
  have hcont : Continuous hom := (Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖a.mapCoeffs hiso - b.mapCoeffs hiso‖ = ‖a - b‖
    rw [← mapCoeffs_sub, norm_mapCoeffs]).continuous
  have htsum := ((TateAlgebra.summable_comp Φ hΨ).hasSum.map hom hcont).tsum_eq
  rw [TateAlgebra.comp, TateAlgebra.comp]
  change hom (∑' n : ℕ, Φ.coeff n • Ψ ^ n) = _
  rw [← htsum]
  congr 1; funext n
  change (Φ.coeff n • Ψ ^ n).mapCoeffs hiso = _
  rw [mapCoeffs_smul, mapCoeffs_pow]
  rfl

theorem TateAlgebra.eval_mapCoeffs {K' L' : Type*} [NormedField K'] [NormedField L'] [Algebra K' L']
    [CompleteSpace K'] [IsUltrametricDist K'] [CompleteSpace L'] [IsUltrametricDist L']
    {ρ : ℝ} (hiso : ∀ x : K', ‖algebraMap K' L' x‖ = ‖x‖)
    (f : TateAlgebra K' ρ) {x : K'} (hx : ‖x‖ ≤ Real.exp (-ρ)) :
    (f.mapCoeffs hiso).eval (algebraMap K' L' x) = algebraMap K' L' (f.eval x) := by
  have hcont : Continuous (algebraMap K' L') := (Isometry.of_dist_eq fun a b => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hiso]).continuous
  have htsum := ((TateAlgebra.summable_eval f hx).hasSum.map (algebraMap K' L').toAddMonoidHom hcont).tsum_eq
  rw [TateAlgebra.eval, TateAlgebra.eval]
  change _ = (algebraMap K' L').toAddMonoidHom (∑' n : ℕ, f.coeff n * x ^ n)
  rw [← htsum]
  congr 1; funext n
  simp [mapCoeffs, map_mul, map_pow]

/-- Every element of `TateAlgebra L' ρ` is automatically an `OpenDiscAnalytic L' ρ`! -/
def TateAlgebra.toOpenDiscAnalytic {L' : Type*} [NormedField L'] {ρ : ℝ}
    (f : TateAlgebra L' ρ) : OpenDiscAnalytic L' ρ where
  coeff := f.coeff
  tendsto_zero := fun ρ' hρ' => by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) f.tendsto_zero
    have hle : Real.exp (-ρ') ≤ Real.exp (-ρ) := Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hle n) (norm_nonneg _)

/-- Restriction of an `OpenDiscAnalytic L' r` to `TateAlgebra L' ρ` for any `ρ > r`. -/
def OpenDiscAnalytic.toTateAlgebra {L' : Type*} [NormedField L'] {r ρ : ℝ}
    (f : OpenDiscAnalytic L' r) (hρ : r < ρ) : TateAlgebra L' ρ where
  coeff := f.coeff
  tendsto_zero := f.tendsto_zero ρ hρ

/-- Lipschitz continuity of `OpenDiscAnalytic.eval` on any closed subdisc `{‖x‖ ≤ exp (-ρ)}` (`ρ > r`). -/
theorem OpenDiscAnalytic.eval_lipschitz {L' : Type*} [NormedField L'] [CompleteSpace L']
    [IsUltrametricDist L'] {r ρ : ℝ} (f : OpenDiscAnalytic L' r) (hρ : r < ρ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y : L', ‖x‖ ≤ Real.exp (-ρ) → ‖y‖ ≤ Real.exp (-ρ) →
      ‖f.eval x - f.eval y‖ ≤ M * ‖x - y‖ := by
  let g : TateAlgebra L' ρ := f.toTateAlgebra hρ
  let M : ℝ := (‖g‖ + 1) / Real.exp (-ρ)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  refine ⟨M, hM_pos, fun x y hx hy => ?_⟩
  have hx_lt : ‖x‖ < Real.exp (-r) := hx.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  have hy_lt : ‖y‖ < Real.exp (-r) := hy.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  have hsum1 := f.summable_eval hx_lt
  have hsum2 := f.summable_eval hy_lt
  rw [OpenDiscAnalytic.eval, OpenDiscAnalytic.eval, ← hsum1.tsum_sub hsum2]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n => ?_
  rw [← mul_sub, norm_mul]
  rcases n with _ | n
  · simp [show 0 ≤ M * ‖x - y‖ by positivity]
  · have hpow_sub : x ^ (n + 1) - y ^ (n + 1) =
        (x - y) * ∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i) := by
      rw [mul_comm, ← geom_sum₂_mul x y (n + 1)]
      rfl
    have hsum_le : ‖∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i)‖ ≤ (Real.exp (-ρ)) ^ n := by
      refine norm_finset_sum_le_of_forall_le (by positivity) fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖x‖ ^ i * ‖y‖ ^ (n - i)
          ≤ (Real.exp (-ρ)) ^ i * (Real.exp (-ρ)) ^ (n - i) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx i)
              (pow_le_pow_left₀ (norm_nonneg _) hy _) (by positivity) (by positivity)
        _ = (Real.exp (-ρ)) ^ (i + (n - i)) := (pow_add _ _ _).symm
        _ = (Real.exp (-ρ)) ^ n := by rw [Nat.add_sub_of_le hi']
    have hterm := TateAlgebra.term_le_gaussNorm g (n + 1)
    rw [pow_succ'] at hterm
    have hc_le : ‖f.coeff (n + 1)‖ * (Real.exp (-ρ)) ^ n ≤ M := by
      dsimp only [M]
      rw [le_div_iff₀ (Real.exp_pos (-ρ))]
      have hgn : g.gaussNorm = ‖g‖ := rfl
      change ‖g.coeff (n + 1)‖ * Real.exp (-ρ) ^ n * Real.exp (-ρ) ≤ ‖g‖ + 1
      linarith
    rw [hpow_sub, norm_mul]
    calc ‖f.coeff (n + 1)‖ * (‖x - y‖ * ‖∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i)‖)
        ≤ ‖f.coeff (n + 1)‖ * (‖x - y‖ * (Real.exp (-ρ)) ^ n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)) (norm_nonneg _)
      _ = (‖f.coeff (n + 1)‖ * (Real.exp (-ρ)) ^ n) * ‖x - y‖ := by ring
      _ ≤ M * ‖x - y‖ := mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)

/-- Re-centering an `OpenDiscAnalytic L' 0` at `z₀ : L'` (`‖z₀‖ < 1`):
`(f.shift z₀ hz₀).eval w = f.eval (z₀ + w)` for all `‖w‖ < 1`! -/
def OpenDiscAnalytic.shift {L' : Type*} [NormedField L'] [CompleteSpace L'] [IsUltrametricDist L']
    (f : OpenDiscAnalytic L' 0) (z₀ : L') (hz₀ : ‖z₀‖ < 1) : OpenDiscAnalytic L' 0 where
  coeff m := ∑' k : ℕ, f.coeff (m + k) * (((m + k).choose m : ℕ) : L') * z₀ ^ k
  tendsto_zero := fun ρ hρ => by
    let r₁ : ℝ := max ‖z₀‖ (Real.exp (-ρ))
    have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
    have hr₁_lt1 : r₁ < 1 := max_lt hz₀ (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith))
    let r₂ : ℝ := (r₁ + 1) / 2
    have hr₁_lt_r₂ : r₁ < r₂ := by dsimp only [r₂]; linarith
    have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁_lt_r₂
    have hr₂_lt1 : r₂ < 1 := by dsimp only [r₂]; linarith
    let ρ₂ : ℝ := -Real.log r₂
    have hρ₂_pos : 0 < ρ₂ := by dsimp only [ρ₂]; linarith [Real.log_neg hr₂_pos hr₂_lt1]
    have hρ₂_exp : Real.exp (-ρ₂) = r₂ := by dsimp only [ρ₂]; rw [neg_neg, Real.exp_log hr₂_pos]
    let g₂ : TateAlgebra L' ρ₂ := f.toTateAlgebra hρ₂_pos
    have hcoeff_bd : ∀ n : ℕ, ‖f.coeff n‖ * r₂ ^ n ≤ ‖g₂‖ := fun n => by
      simpa [TateAlgebra.norm_def, g₂, OpenDiscAnalytic.toTateAlgebra, hρ₂_exp] using
        TateAlgebra.term_le_gaussNorm g₂ n
    let q : ℝ := r₁ / r₂
    have hq_pos : 0 ≤ q := div_nonneg hr₁_pos.le hr₂_pos.le
    have hq_lt1 : q < 1 := (div_lt_one hr₂_pos).mpr hr₁_lt_r₂
    refine squeeze_zero (fun m => by positivity) (fun m => ?_)
      (by simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos hq_lt1).const_mul ‖g₂‖)
    have hterm_le : ‖∑' k : ℕ, f.coeff (m + k) * (((m + k).choose m : ℕ) : L') * z₀ ^ k‖ *
        (Real.exp (-ρ)) ^ m ≤ ‖g₂‖ * q ^ m := by
      rw [← le_div_iff₀ (by positivity : (0 : ℝ) < (Real.exp (-ρ)) ^ m)]
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Real.exp (-ρ)) ^ m),
        norm_mul, norm_mul, norm_pow]
      have hz_le : ‖z₀‖ ^ k ≤ r₁ ^ k := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) k
      have hr_le : (Real.exp (-ρ)) ^ m ≤ r₁ ^ m :=
        pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) m
      have hnat : ‖(((m + k).choose m : ℕ) : L')‖ ≤ 1 := Section5.norm_natCast_le_one _
      calc ‖f.coeff (m + k)‖ * ‖(((m + k).choose m : ℕ) : L')‖ * ‖z₀‖ ^ k * (Real.exp (-ρ)) ^ m
          ≤ ‖f.coeff (m + k)‖ * 1 * r₁ ^ k * r₁ ^ m := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hnat (norm_nonneg _))
              hz_le (by positivity) (by positivity)) hr_le (by positivity) (by positivity)
        _ = (‖f.coeff (m + k)‖ * r₂ ^ (m + k)) * q ^ (m + k) := by
            have hqpow : r₂ ^ (m + k) * q ^ (m + k) = r₁ ^ (m + k) := by
              rw [← mul_pow]
              congr 1
              dsimp only [q]
              exact mul_div_cancel₀ r₁ hr₂_pos.ne'
            rw [mul_one, mul_assoc ‖f.coeff (m + k)‖, ← pow_add, add_comm k m, mul_assoc, hqpow]
        _ ≤ ‖g₂‖ * q ^ m :=
            mul_le_mul (hcoeff_bd (m + k))
              (pow_le_pow_of_le_one hq_pos hq_lt1.le (Nat.le_add_right m k))
              (by positivity) (norm_nonneg g₂)
    exact hterm_le

theorem OpenDiscAnalytic.eval_shift {L' : Type*} [NormedField L'] [CompleteSpace L']
    [IsUltrametricDist L'] (f : OpenDiscAnalytic L' 0) {z₀ w : L'} (hz₀ : ‖z₀‖ < 1) (hw : ‖w‖ < 1) :
    (f.shift z₀ hz₀).eval w = f.eval (z₀ + w) := by
  let r₁ : ℝ := max (max ‖z₀‖ ‖w‖) (1 / 2)
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr₁_lt1 : r₁ < 1 := max_lt (max_lt hz₀ hw) (by norm_num)
  let r₂ : ℝ := (r₁ + 1) / 2
  have hr₁_lt_r₂ : r₁ < r₂ := by dsimp only [r₂]; linarith
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁_lt_r₂
  have hr₂_lt1 : r₂ < 1 := by dsimp only [r₂]; linarith
  let ρ₂ : ℝ := -Real.log r₂
  have hρ₂_pos : 0 < ρ₂ := by dsimp only [ρ₂]; linarith [Real.log_neg hr₂_pos hr₂_lt1]
  have hρ₂_exp : Real.exp (-ρ₂) = r₂ := by dsimp only [ρ₂]; rw [neg_neg, Real.exp_log hr₂_pos]
  let g₂ : TateAlgebra L' ρ₂ := f.toTateAlgebra hρ₂_pos
  have hcoeff_bd : ∀ n : ℕ, ‖f.coeff n‖ * r₂ ^ n ≤ ‖g₂‖ := fun n => by
    simpa [TateAlgebra.norm_def, g₂, OpenDiscAnalytic.toTateAlgebra, hρ₂_exp] using
      TateAlgebra.term_le_gaussNorm g₂ n
  let q : ℝ := r₁ / r₂
  have hq_pos : 0 ≤ q := div_nonneg hr₁_pos.le hr₂_pos.le
  have hq_lt1 : q < 1 := (div_lt_one hr₂_pos).mpr hr₁_lt_r₂
  let g : ℕ × ℕ → L' := fun p =>
    f.coeff (p.1 + p.2) * (((p.1 + p.2).choose p.1 : ℕ) : L') * z₀ ^ p.2 * w ^ p.1
  have hg_norm : ∀ p : ℕ × ℕ, ‖g p‖ ≤ ‖g₂‖ * q ^ (p.1 + p.2) := fun ⟨m, k⟩ => by
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have hz_le : ‖z₀‖ ^ k ≤ r₁ ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) ((le_max_left _ _).trans (le_max_left _ _)) k
    have hw_le : ‖w‖ ^ m ≤ r₁ ^ m :=
      pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans (le_max_left _ _)) m
    have hnat : ‖(((m + k).choose m : ℕ) : L')‖ ≤ 1 := Section5.norm_natCast_le_one _
    calc ‖f.coeff (m + k)‖ * ‖(((m + k).choose m : ℕ) : L')‖ * ‖z₀‖ ^ k * ‖w‖ ^ m
        ≤ ‖f.coeff (m + k)‖ * 1 * r₁ ^ k * r₁ ^ m := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hnat (norm_nonneg _))
            hz_le (by positivity) (by positivity)) hw_le (by positivity) (by positivity)
      _ = (‖f.coeff (m + k)‖ * r₂ ^ (m + k)) * q ^ (m + k) := by
          have hqpow : r₂ ^ (m + k) * q ^ (m + k) = r₁ ^ (m + k) := by
            rw [← mul_pow]
            congr 1
            dsimp only [q]
            exact mul_div_cancel₀ r₁ hr₂_pos.ne'
          rw [mul_one, mul_assoc ‖f.coeff (m + k)‖, ← pow_add, add_comm k m, mul_assoc, hqpow]
      _ ≤ ‖g₂‖ * q ^ (m + k) := mul_le_mul_of_nonneg_right (hcoeff_bd (m + k)) (by positivity)
  have hg_sum : Summable g := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff_norm_tendsto_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_cofinite]
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith [norm_nonneg g₂] : 0 < ‖g₂‖ + 1)) hq_lt1
    refine ((Finset.range N ×ˢ Finset.range N).finite_toSet).subset fun p hp => ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), not_lt] at hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    by_contra hnot
    have hge : N ≤ p.1 + p.2 := by
      by_cases h1 : p.1 < N
      · have h2 : N ≤ p.2 := not_lt.mp (fun h => hnot ⟨h1, h⟩)
        omega
      · omega
    have hlt : ‖g p‖ < ε := by
      calc ‖g p‖ ≤ ‖g₂‖ * q ^ (p.1 + p.2) := hg_norm p
        _ ≤ (‖g₂‖ + 1) * q ^ N :=
            mul_le_mul (by linarith) (pow_le_pow_of_le_one hq_pos hq_lt1.le hge) (by positivity)
              (by linarith [norm_nonneg g₂])
        _ < (‖g₂‖ + 1) * (ε / (‖g₂‖ + 1)) := mul_lt_mul_of_pos_left hN (by linarith [norm_nonneg g₂])
        _ = ε := mul_div_cancel₀ ε (by linarith [norm_nonneg g₂])
    linarith
  have hway1 : ∑' p : ℕ × ℕ, g p = (f.shift z₀ hz₀).eval w := by
    rw [hg_sum.tsum_prod, OpenDiscAnalytic.eval]
    congr 1; funext m
    rw [OpenDiscAnalytic.shift, ← tsum_mul_right]
  let diag : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, i⟩ => (i.1, n - i.1)
      invFun := fun ⟨m, k⟩ => ⟨m + k, ⟨m, Nat.lt_succ_of_le (Nat.le_add_right m k)⟩⟩
      left_inv := fun ⟨n, ⟨i, hi⟩⟩ => by
        refine Sigma.ext (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)) ?_
        exact Fin.heq_ext_iff (by
          change (i + (n - i)) + 1 = n + 1
          rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)]) |>.mpr rfl
      right_inv := fun ⟨m, k⟩ => by ext <;> simp }
  have hway2 : ∑' p : ℕ × ℕ, g p = f.eval (z₀ + w) := by
    rw [← diag.tsum_eq g]
    have hsum_sig : Summable (fun c => g (diag c)) := hg_sum.comp_injective diag.injective
    rw [hsum_sig.tsum_sigma, OpenDiscAnalytic.eval]
    congr 1; funext n
    rw [tsum_fintype, add_comm z₀ w, add_pow, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
    change f.coeff (i.1 + (n - i.1)) * (((i.1 + (n - i.1)).choose i.1 : ℕ) : L') *
        z₀ ^ (n - i.1) * w ^ i.1 = f.coeff n * (w ^ i.1 * z₀ ^ (n - i.1) * (n.choose i.1 : L'))
    rw [Nat.add_sub_of_le hi]
    ring
  rw [← hway1, hway2]

/-- Forward composition `g ∘ (a • Φ)` as an `OpenDiscAnalytic L' ρ` (`g` on `{‖z‖ < 1}`,
`0 < ‖a‖ < 1`, `‖Φ‖ ≤ exp (-ρ)`). -/
theorem exists_comp_forward_openDisc {L' : Type*} [NormedField L'] [CompleteSpace L']
    [IsUltrametricDist L'] {ρ : ℝ} (hρ_pos : 0 < ρ)
    (g : OpenDiscAnalytic L' 0) {a : L'} (ha_lt1 : ‖a‖ < 1)
    {Φ : TateAlgebra L' ρ} (hΦ_le : ‖Φ‖ ≤ Real.exp (-ρ)) :
    ∃ h : OpenDiscAnalytic L' ρ, ∀ x : L', ‖x‖ < Real.exp (-ρ) →
      h.eval x = g.eval (a * Φ.eval x) := by
  have haΦ_lt1 : ‖a • Φ‖ < 1 := by
    rw [TateAlgebra.norm_def, TateAlgebra.gaussNorm_smul]
    have hr_lt1 : Real.exp (-ρ) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    calc ‖a‖ * ‖Φ‖ ≤ 1 * Real.exp (-ρ) := mul_le_mul ha_lt1.le hΦ_le (norm_nonneg _) zero_le_one
      _ = Real.exp (-ρ) := one_mul _
      _ < 1 := hr_lt1
  have hsum : Summable (fun m : ℕ => g.coeff m • (a • Φ) ^ m) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
      tendsto_zero_iff_norm_tendsto_zero]
    let r₁ : ℝ := max ‖a • Φ‖ (1 / 2)
    have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hr₁_lt1 : r₁ < 1 := max_lt haΦ_lt1 (by norm_num)
    let ρ₁ : ℝ := -Real.log r₁
    have hρ₁_pos : 0 < ρ₁ := by dsimp only [ρ₁]; linarith [Real.log_neg hr₁_pos hr₁_lt1]
    have hρ₁_exp : Real.exp (-ρ₁) = r₁ := by dsimp only [ρ₁]; rw [neg_neg, Real.exp_log hr₁_pos]
    refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) (g.tendsto_zero ρ₁ hρ₁_pos)
    rw [TateAlgebra.norm_def, TateAlgebra.gaussNorm_smul, ← TateAlgebra.norm_def, hρ₁_exp]
    exact mul_le_mul_of_nonneg_left
      ((norm_pow_le_pow _ m).trans (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) m))
      (norm_nonneg _)
  let H : TateAlgebra L' ρ := ∑' m : ℕ, g.coeff m • (a • Φ) ^ m
  refine ⟨H.toOpenDiscAnalytic, fun x hx => ?_⟩
  change H.eval x = g.eval (a * Φ.eval x)
  rw [TateAlgebra.eval_tsum hsum hx.le, OpenDiscAnalytic.eval]
  congr 1; funext m
  rw [TateAlgebra.eval_smul _ _ hx.le, TateAlgebra.eval_pow _ _ hx.le,
    TateAlgebra.eval_smul _ _ hx.le]

/-- Backward composition `y ∘ (Ψ ∘ a⁻¹)` as an `OpenDiscAnalytic L' (ρ + addVal a)`:
given `y : OpenDiscAnalytic L' ρ`, `a ≠ 0` (`‖a‖ = exp (-ε₁)`), and `Ψ : TateAlgebra L' ρ` with
`‖Ψ - X‖ < exp (-ρ)`, produces `Y : OpenDiscAnalytic L' (ρ + addVal a)` such that for ALL
`w : L'` with `‖w‖ < exp (-(ρ + addVal a))`, `Y.eval w = y.eval (Ψ.eval (a⁻¹ * w))`! -/
theorem exists_comp_backward_openDisc {K L' : Type*} [NormedField K] [NormedField L'] [Algebra K L']
    [CompleteSpace L'] [IsUltrametricDist L']
    (hiso_alg : ∀ x : K, ‖algebraMap K L' x‖ = ‖x‖)
    {t : K} (ht : ‖t‖ = Real.exp (-1))
    {ρ : ℝ} (y : OpenDiscAnalytic L' ρ)
    {a : L'} (ha_ne : a ≠ 0)
    {Ψ : TateAlgebra L' ρ} (hΨ_sub : ‖Ψ - TateAlgebra.X‖ < Real.exp (-ρ)) :
    ∃ Y : OpenDiscAnalytic L' (ρ + addVal a),
      ∀ w : L', ‖w‖ < Real.exp (-(ρ + addVal a)) →
        Y.eval w = y.eval (Ψ.eval (a⁻¹ * w)) := by
  let ε₁ : ℝ := addVal a
  have ha_norm : ‖a‖ = Real.exp (-ε₁) := norm_eq_exp_neg_addVal ha_ne
  let htilde : TateAlgebra L' ρ := Ψ - TateAlgebra.X
  -- Helper: for ANY `ρ'' > ρ + ε₁`, build `Y_{ρ''} : TateAlgebra L' ρ''` matching `y(Ψ(a⁻¹ w))` on `{‖w‖ ≤ exp (-ρ'')}`!
  have hbuild : ∀ ρ'' : ℝ, ρ + ε₁ < ρ'' →
      ∃ Yρ : TateAlgebra L' ρ'', ∀ w : L', ‖w‖ ≤ Real.exp (-ρ'') →
        Yρ.eval w = y.eval (Ψ.eval (a⁻¹ * w)) := by
    intro ρ'' hρ''
    let U : TateAlgebra L' ρ'' := a⁻¹ • TateAlgebra.X
    have hU_norm : ‖U‖ = Real.exp (-(ρ'' - ε₁)) := by
      dsimp only [U]
      rw [TateAlgebra.norm_def, TateAlgebra.gaussNorm_smul, TateAlgebra.gaussNorm_X, norm_inv,
        ha_norm, ← Real.exp_neg, neg_neg, ← Real.exp_add]
      congr 1; ring
    have hU_lt : ‖U‖ < Real.exp (-ρ) := by
      rw [hU_norm]; exact Real.exp_lt_exp.mpr (by linarith)
    -- Summability of `∑' m, htilde.coeff m • U^m` in `TateAlgebra L' ρ''`:
    have hsum_ht : Summable (fun m : ℕ => htilde.coeff m • U ^ m) := by
      rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
        tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) htilde.tendsto_zero
      rw [TateAlgebra.norm_def, TateAlgebra.gaussNorm_smul]
      exact mul_le_mul_of_nonneg_left
        ((norm_pow_le_pow U m).trans (pow_le_pow_left₀ (norm_nonneg U) hU_lt.le m))
        (norm_nonneg _)
    let ΨU : TateAlgebra L' ρ'' := U + ∑' m : ℕ, htilde.coeff m • U ^ m
    have hΨU_norm_lt : ‖ΨU‖ < Real.exp (-ρ) := by
      have htail_le : ‖∑' m : ℕ, htilde.coeff m • U ^ m‖ ≤ ‖htilde‖ := by
        refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg htilde) fun m => ?_
        rw [TateAlgebra.norm_def, TateAlgebra.gaussNorm_smul]
        exact (mul_le_mul_of_nonneg_left
          ((norm_pow_le_pow U m).trans (pow_le_pow_left₀ (norm_nonneg U) hU_lt.le m))
          (norm_nonneg _)).trans (TateAlgebra.term_le_gaussNorm htilde m)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt hU_lt (htail_le.trans_lt hΨ_sub))
    -- Pick `ρ₁ > ρ` with `‖ΨU‖ ≤ Real.exp (-ρ₁)`!
    let r₁ : ℝ := max ‖ΨU‖ (Real.exp (-(ρ + 1)))
    have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
    have hr₁_lt : r₁ < Real.exp (-ρ) :=
      max_lt hΨU_norm_lt (Real.exp_lt_exp.mpr (by linarith))
    let ρ₁ : ℝ := -Real.log r₁
    have hρ₁_gt : ρ < ρ₁ := by
      dsimp only [ρ₁]
      have hlog := Real.log_lt_log hr₁_pos hr₁_lt
      rw [Real.log_exp] at hlog
      linarith
    have hρ₁_exp : Real.exp (-ρ₁) = r₁ := by dsimp only [ρ₁]; rw [neg_neg, Real.exp_log hr₁_pos]
    have hsum_y : Summable (fun m : ℕ => y.coeff m • ΨU ^ m) := by
      rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
        tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) (y.tendsto_zero ρ₁ hρ₁_gt)
      rw [TateAlgebra.norm_def, TateAlgebra.gaussNorm_smul, hρ₁_exp]
      exact mul_le_mul_of_nonneg_left
        ((norm_pow_le_pow ΨU m).trans (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) m))
        (norm_nonneg _)
    let Yρ : TateAlgebra L' ρ'' := ∑' m : ℕ, y.coeff m • ΨU ^ m
    refine ⟨Yρ, fun w hw => ?_⟩
    have hΨU_ev : ΨU.eval w = Ψ.eval (a⁻¹ * w) := by
      have haw_le : ‖a⁻¹ * w‖ ≤ Real.exp (-ρ) := by
        rw [norm_mul, norm_inv, ha_norm, ← Real.exp_neg, neg_neg]
        calc Real.exp ε₁ * ‖w‖ ≤ Real.exp ε₁ * Real.exp (-ρ'') :=
              mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le
          _ = Real.exp (-(ρ'' - ε₁)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-ρ) := Real.exp_le_exp.mpr (by linarith)
      have hU_ev : U.eval w = a⁻¹ * w := by
        dsimp only [U]; rw [TateAlgebra.eval_smul _ _ hw, TateAlgebra.eval_X]
      have hΨ_eq : Ψ = TateAlgebra.X + htilde := by dsimp only [htilde]; ring
      rw [TateAlgebra.eval_add _ _ hw, hU_ev, TateAlgebra.eval_tsum hsum_ht hw]
      conv_rhs => rw [hΨ_eq, TateAlgebra.eval_add _ _ haw_le, TateAlgebra.eval_X]
      congr 1
      rw [TateAlgebra.eval]
      congr 1; funext m
      rw [TateAlgebra.eval_smul _ _ hw, TateAlgebra.eval_pow _ _ hw, hU_ev]
    rw [TateAlgebra.eval_tsum hsum_y hw, OpenDiscAnalytic.eval]
    congr 1; funext m
    rw [TateAlgebra.eval_smul _ _ hw, TateAlgebra.eval_pow _ _ hw, hΨU_ev]
  -- Pick reference radius `ρ₀ := ρ + ε₁ + 1` and show every `Y_{ρ''}` has the EXACT same coefficients!
  obtain ⟨Y₀, hY₀⟩ := hbuild (ρ + ε₁ + 1) (by linarith)
  have hsame : ∀ (ρ'' : ℝ) (hρ'' : ρ + ε₁ < ρ'') (Yρ : TateAlgebra L' ρ''),
      (∀ w : L', ‖w‖ ≤ Real.exp (-ρ'') → Yρ.eval w = y.eval (Ψ.eval (a⁻¹ * w))) →
      Yρ.coeff = Y₀.coeff := by
    intro ρ'' hρ'' Yρ hYρ
    let R : ℝ := max ρ'' (ρ + ε₁ + 1)
    let YρR : TateAlgebra L' R :=
      ⟨Yρ.coeff, by
        refine squeeze_zero (fun n => by positivity) (fun n => ?_) Yρ.tendsto_zero
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith [le_max_left ρ'' (ρ + ε₁ + 1)])) n)
          (norm_nonneg _)⟩
    let Y₀R : TateAlgebra L' R :=
      ⟨Y₀.coeff, by
        refine squeeze_zero (fun n => by positivity) (fun n => ?_) Y₀.tendsto_zero
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith [le_max_right ρ'' (ρ + ε₁ + 1)])) n)
          (norm_nonneg _)⟩
    have hdiff0 : YρR - Y₀R = 0 := by
      refine TateAlgebra.eq_zero_of_eval_eq_zero hiso_alg ht fun w hw => ?_
      rw [TateAlgebra.eval_sub _ _ hw]
      have hw1 : ‖w‖ ≤ Real.exp (-ρ'') := hw.trans (Real.exp_le_exp.mpr (by linarith [le_max_left ρ'' (ρ + ε₁ + 1)]))
      have hw2 : ‖w‖ ≤ Real.exp (-(ρ + ε₁ + 1)) := hw.trans (Real.exp_le_exp.mpr (by linarith [le_max_right ρ'' (ρ + ε₁ + 1)]))
      have hev1 : YρR.eval w = Yρ.eval w := rfl
      have hev2 : Y₀R.eval w = Y₀.eval w := rfl
      rw [hev1, hev2, hYρ w hw1, hY₀ w hw2, sub_self]
    funext n
    have hcn := congrArg (fun f : TateAlgebra L' R => f.coeff n) hdiff0
    simp only [TateAlgebra.sub_coeff, TateAlgebra.zero_coeff] at hcn
    exact sub_eq_zero.mp hcn
  let Y : OpenDiscAnalytic L' (ρ + ε₁) :=
    { coeff := Y₀.coeff
      tendsto_zero := fun ρ'' hρ'' => by
        obtain ⟨Yρ, hYρ⟩ := hbuild ρ'' hρ''
        rw [← hsame ρ'' hρ'' Yρ hYρ]
        exact Yρ.tendsto_zero }
  refine ⟨Y, fun w hw => ?_⟩
  by_cases hw0 : w = 0
  · subst hw0
    have h0le : ‖(0 : L')‖ ≤ Real.exp (-(ρ + ε₁ + 1)) := by rw [norm_zero]; exact (Real.exp_pos _).le
    exact hY₀ 0 h0le
  · have hρw : ρ + ε₁ < addVal w := (norm_lt_exp_neg_iff hw0 (ρ + ε₁)).mp hw
    obtain ⟨Yρ, hYρ⟩ := hbuild (addVal w) hρw
    have hw_le : ‖w‖ ≤ Real.exp (-addVal w) := (norm_eq_exp_neg_addVal hw0).le
    have hcoeff_eq : Y.coeff = Yρ.coeff := (hsame (addVal w) hρw Yρ hYρ).symm
    change ∑' n : ℕ, Y.coeff n * w ^ n = _
    rw [hcoeff_eq]
    exact hYρ w hw_le

/-- **Gluing uniqueness for Artin–Schreier solutions on nested open discs** (`paper.tex` line 693):
If `y₁ : OpenDiscAnalytic L' r₁` and `y₂ : OpenDiscAnalytic L' r₂` have `y₁.coeff 0 = y₂.coeff 0`
and satisfy `wp p (y₁.eval w) = wp p (y₂.eval w)` on `{‖w‖ < exp (-max r₁ r₂)}`,
then `y₁.coeff = y₂.coeff` identically! -/
theorem openDiscAnalytic_wp_eq_of_coeff_zero_eq {K L' : Type*}
    [NormedField K] [NormedField L'] [CharP L' p] [Algebra K L']
    [CompleteSpace L'] [IsUltrametricDist L']
    (hiso_alg : ∀ x : K, ‖algebraMap K L' x‖ = ‖x‖)
    {t : K} (ht : ‖t‖ = Real.exp (-1))
    {r₁ r₂ : ℝ} (y₁ : OpenDiscAnalytic L' r₁) (y₂ : OpenDiscAnalytic L' r₂)
    (h0 : y₁.coeff 0 = y₂.coeff 0)
    (hwp : ∀ w : L', ‖w‖ < Real.exp (-max r₁ r₂) → wp p (y₁.eval w) = wp p (y₂.eval w)) :
    y₁.coeff = y₂.coeff := by
  let r : ℝ := max r₁ r₂ + 1
  let D : TateAlgebra L' r :=
    y₁.toTateAlgebra (by dsimp only [r]; linarith [le_max_left r₁ r₂]) -
    y₂.toTateAlgebra (by dsimp only [r]; linarith [le_max_right r₁ r₂])
  have hD0 : D.coeff 0 = 0 := by
    simp only [D, TateAlgebra.sub_coeff, OpenDiscAnalytic.toTateAlgebra, h0, sub_self]
  -- Pick `R ≥ r` large enough that `∀ w, ‖w‖ ≤ exp (-R) → ‖D.eval w‖ < 1`.
  let R : ℝ := max r (r + Real.log (‖D‖ + 1) + 1)
  have hR_ge : r ≤ R := le_max_left _ _
  have hD_lt1 : ∀ w : L', ‖w‖ ≤ Real.exp (-R) → ‖D.eval w‖ < 1 := by
    intro w hw
    have hw_r : ‖w‖ ≤ Real.exp (-r) := hw.trans (Real.exp_le_exp.mpr (by linarith))
    have hsum := TateAlgebra.summable_eval D hw_r
    rw [TateAlgebra.eval, hsum.tsum_eq_zero_add, hD0, zero_mul, zero_add]
    have hle : ‖∑' n : ℕ, D.coeff (n + 1) * w ^ (n + 1)‖ ≤ ‖D‖ * Real.exp (-(R - r)) := by
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n => ?_
      rw [norm_mul, norm_pow]
      have hterm := TateAlgebra.term_le_gaussNorm D (n + 1)
      have hq_le1 : Real.exp (-(R - r)) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      have hpow_le : ‖w‖ ^ (n + 1) ≤ (Real.exp (-r)) ^ (n + 1) * Real.exp (-(R - r)) := by
        calc ‖w‖ ^ (n + 1) ≤ (Real.exp (-R)) ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg w) hw _
          _ = (Real.exp (-r) * Real.exp (-(R - r))) ^ (n + 1) := by
              congr 1; rw [← Real.exp_add]; congr 1; ring
          _ = (Real.exp (-r)) ^ (n + 1) * (Real.exp (-(R - r))) ^ (n + 1) := mul_pow _ _ _
          _ ≤ (Real.exp (-r)) ^ (n + 1) * (Real.exp (-(R - r))) ^ 1 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (Real.exp_pos _).le hq_le1 (Nat.succ_pos n)) (by positivity)
          _ = (Real.exp (-r)) ^ (n + 1) * Real.exp (-(R - r)) := by rw [pow_one]
      calc ‖D.coeff (n + 1)‖ * ‖w‖ ^ (n + 1)
          ≤ ‖D.coeff (n + 1)‖ * ((Real.exp (-r)) ^ (n + 1) * Real.exp (-(R - r))) :=
            mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
        _ = (‖D.coeff (n + 1)‖ * (Real.exp (-r)) ^ (n + 1)) * Real.exp (-(R - r)) := by ring
        _ ≤ ‖D‖ * Real.exp (-(R - r)) := mul_le_mul_of_nonneg_right hterm (Real.exp_pos _).le
    have hexp_lt : Real.exp (-(R - r)) < 1 / (‖D‖ + 1) := by
      have h1 : Real.log (‖D‖ + 1) < R - r := by linarith [le_max_right r (r + Real.log (‖D‖ + 1) + 1)]
      have hD1_pos : 0 < ‖D‖ + 1 := by linarith [norm_nonneg D]
      rw [lt_div_iff₀ hD1_pos, ← Real.exp_log hD1_pos, ← Real.exp_add]
      exact (Real.exp_lt_exp.mpr (by linarith)).trans_eq Real.exp_zero
    calc ‖∑' n : ℕ, D.coeff (n + 1) * w ^ (n + 1)‖
        ≤ ‖D‖ * Real.exp (-(R - r)) := hle
      _ ≤ (‖D‖ + 1) * Real.exp (-(R - r)) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ < (‖D‖ + 1) * (1 / (‖D‖ + 1)) := mul_lt_mul_of_pos_left hexp_lt (by linarith [norm_nonneg D])
      _ = 1 := mul_one_div_cancel (by linarith [norm_nonneg D])
  -- On `{‖w‖ ≤ exp (-R)}`, `wp p (D.eval w) = 0` and `‖D.eval w‖ < 1` force `D.eval w = 0`!
  let DR : TateAlgebra L' R :=
    ⟨D.coeff, by
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) D.tendsto_zero
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) n)
        (norm_nonneg _)⟩
  have hDR0 : DR = 0 := by
    refine TateAlgebra.eq_zero_of_eval_eq_zero hiso_alg ht fun w hw => ?_
    change D.eval w = 0
    have hw_r : ‖w‖ ≤ Real.exp (-r) := hw.trans (Real.exp_le_exp.mpr (by linarith))
    have hw_max : ‖w‖ < Real.exp (-max r₁ r₂) := hw_r.trans_lt (Real.exp_lt_exp.mpr (by dsimp only [r]; linarith))
    have hD_ev : D.eval w = y₁.eval w - y₂.eval w := by
      dsimp only [D]
      rw [TateAlgebra.eval_sub _ _ hw_r]
      rfl
    have hwp0 : wp p (D.eval w) = 0 := by
      rw [hD_ev, wp_sub, hwp w hw_max, sub_self]
    have hpow_eq : (D.eval w) ^ p = D.eval w := sub_eq_zero.mp hwp0
    have hnorm_lt1 : ‖D.eval w‖ < 1 := hD_lt1 w hw
    by_contra hne
    have hpos : 0 < ‖D.eval w‖ := norm_pos_iff.mpr hne
    have hlt_pow : ‖D.eval w‖ ^ p < ‖D.eval w‖ := by
      have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
      calc ‖D.eval w‖ ^ p = ‖D.eval w‖ * ‖D.eval w‖ ^ (p - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p)]
            rw [pow_succ, mul_comm]
        _ < ‖D.eval w‖ * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ hpos.le hnorm_lt1 (by omega)) hpos
        _ = ‖D.eval w‖ := mul_one _
    have heq_norm : ‖D.eval w‖ ^ p = ‖D.eval w‖ := by rw [← norm_pow, hpow_eq]
    linarith
  funext n
  have hcn := congrArg (fun f : TateAlgebra L' R => f.coeff n) hDR0
  simp only [DR, D, TateAlgebra.sub_coeff, TateAlgebra.zero_coeff, OpenDiscAnalytic.toTateAlgebra] at hcn
  exact sub_eq_zero.mp hcn

/-- **Theorem 5.7 (`thm:disc` — Disc Theorem over `𝔽̂₀`)** (`paper.tex` lines 688–694):
Let `D` be an open disc with semilinear `G`-action over a finite Galois extension `K'/K`,
let `L'/K` be a finite extension containing `K'` (with `TateResidueTrace p K L' t`),
let `f₁, ..., f_N` be analytic on the open unit disc `D_{L'}`, and let `B ⊂ D(K')` be finite.
If no `f_j` splits analytically on `D_{L'}`, then there exists a `K`-point `w ∈ D(K) \ B`
such that `f_j(w) ∉ ℘(L')` for ALL `j : Fin N`! -/
theorem thm_disc {K K' L' : Type*}
    [NormedField K] [CharP K p] [PerfectField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedField K'] [CharP K' p] [Algebra K K'] [FiniteDimensional K K'] [IsGalois K K']
    [CompleteSpace K'] [IsUltrametricDist K']
    [NormedField L'] [CharP L' p] [Algebra K L'] [Algebra K' L'] [IsScalarTower K K' L']
    [FiniteDimensional K L'] [CompleteSpace L'] [IsUltrametricDist L'] [Algebra (ZMod p) L']
    (hiso_KK' : ∀ x : K, ‖algebraMap K K' x‖ = ‖x‖)
    (hiso_K'L' : ∀ x : K', ‖algebraMap K' L' x‖ = ‖x‖)
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    {t : K} (ht : ‖t‖ = Real.exp (-1))
    (TU : TameUniformizer p K K' t)
    (T_tate : TateResidueTrace p K L' t)
    (D : SemilinearOpenDisc K K')
    {N : ℕ} (f : Fin N → OpenDiscAnalytic L' 0)
    (B : Finset K')
    (hnosplit : ∀ j : Fin N, ¬ SplitsAnalytically p (f j)) :
    ∃ w : K', D.IsKPoint w ∧ w ∉ B ∧
      ∀ j : Fin N, ¬ InWP p ((f j).eval (algebraMap K' L' w)) := by
  -- Step A: Show it suffices to find ONE uncovered `K`-point `w₁ ∈ D(K)` (then openness + Thm 5.6(2)
  -- produces infinitely many uncovered `K`-points, hence one outside the finite set `B`!).
  suffices hex1 : ∃ w₁ : K', D.IsKPoint w₁ ∧ ∀ j : Fin N, ¬ InWP p ((f j).eval (algebraMap K' L' w₁)) by
    obtain ⟨w₁, hw₁_pt, hw₁_uncov⟩ := hex1
    -- Pick a closed subdisc `{‖z‖ ≤ exp (-ρ_sub)}` (`ρ_sub > 0`) containing `w₁`!
    let r_sub : ℝ := max ‖w₁‖ (1 / 2)
    have hr_sub_pos : 0 < r_sub := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hr_sub_lt1 : r_sub < 1 := max_lt hw₁_pt.1 (by norm_num)
    let ρ_sub : ℝ := -Real.log r_sub
    have hρ_sub_pos : 0 < ρ_sub := by dsimp only [ρ_sub]; linarith [Real.log_neg hr_sub_pos hr_sub_lt1]
    have hρ_sub_exp : Real.exp (-ρ_sub) = r_sub := by dsimp only [ρ_sub]; rw [neg_neg, Real.exp_log hr_sub_pos]
    have hw₁_le : ‖algebraMap K' L' w₁‖ ≤ Real.exp (-ρ_sub) := by
      rw [hiso_K'L', hρ_sub_exp]; exact le_max_left _ _
    -- Lipschitz constants `M_j > 0` for each `f_j` on `{‖z‖ ≤ exp (-ρ_sub)}`:
    choose M hM_pos hM_lip using fun j : Fin N => (f j).eval_lipschitz hρ_sub_pos
    let Mmax : ℝ := 1 + ∑ j : Fin N, M j
    have hMmax_pos : 0 < Mmax := by
      have : 0 ≤ ∑ j : Fin N, M j := Finset.sum_nonneg fun j _ => (hM_pos j).le
      linarith
    have hMj_le : ∀ j : Fin N, M j ≤ Mmax := fun j => by
      have h1 : M j ≤ ∑ i : Fin N, M i :=
        Finset.single_le_sum (fun i _ => (hM_pos i).le) (Finset.mem_univ j)
      linarith
    -- Any `w : K'` with `‖w - w₁‖ < min r_sub (1 / Mmax)` satisfies `∀ j, ¬ InWP p (f_j(w))`!
    let δ : ℝ := min r_sub (1 / Mmax)
    have hδ_pos : 0 < δ := lt_min hr_sub_pos (by positivity)
    have hopen : ∀ w : K', ‖w - w₁‖ < δ → ∀ j : Fin N, ¬ InWP p ((f j).eval (algebraMap K' L' w)) := by
      intro w hw_close j hwp
      have hw_le : ‖algebraMap K' L' w‖ ≤ Real.exp (-ρ_sub) := by
        rw [hiso_K'L', hρ_sub_exp]
        have hrew : w = w₁ + (w - w₁) := by ring
        rw [hrew]
        exact (IsUltrametricDist.norm_add_le_max w₁ (w - w₁)).trans
          (max_le (le_max_left _ _) (hw_close.le.trans (min_le_left _ _)))
      have hdiff_lt1 : ‖(f j).eval (algebraMap K' L' w) - (f j).eval (algebraMap K' L' w₁)‖ < 1 := by
        calc ‖(f j).eval (algebraMap K' L' w) - (f j).eval (algebraMap K' L' w₁)‖
            ≤ M j * ‖algebraMap K' L' w - algebraMap K' L' w₁‖ := hM_lip j _ _ hw_le hw₁_le
          _ = M j * ‖w - w₁‖ := by rw [← map_sub, hiso_K'L']
          _ ≤ Mmax * ‖w - w₁‖ := mul_le_mul_of_nonneg_right (hMj_le j) (norm_nonneg _)
          _ < Mmax * (1 / Mmax) := mul_lt_mul_of_pos_left (hw_close.trans_le (min_le_right _ _)) hMmax_pos
          _ = 1 := mul_one_div_cancel hMmax_pos.ne'
      have hdiff_wp := inWP_of_norm_lt_one (p := p) hdiff_lt1
      have hsub := inWP_sub hwp hdiff_wp
      have hrew : (f j).eval (algebraMap K' L' w) -
          ((f j).eval (algebraMap K' L' w) - (f j).eval (algebraMap K' L' w₁)) =
          (f j).eval (algebraMap K' L' w₁) := by ring
      rw [hrew] at hsub
      exact hw₁_uncov j hsub
    -- Apply Theorem 5.6(2) at `w₁` to produce infinitely many `K`-points within `δ` of `w₁`!
    have ht_lt1 : Real.exp (-1) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    obtain ⟨q_ρ, a, Φ, Ψ, _, _, _, ha_ne, _, _, _, hΦ_sub, _, _, hfwd, _, hK_fwd, hK_bwd⟩ :=
      thm_descent_closedDisc_bijection (p := p) hiso_KK' hiso_G ht TU D hw₁_pt one_pos
    have hw₁_ball : ‖w₁ - w₁‖ ≤ Real.exp (-((q_ρ : ℝ) + addVal a)) := by
      rw [sub_self, norm_zero]; exact (Real.exp_pos _).le
    obtain ⟨x₀, ⟨hx₀_le, hx₀_eq⟩, _⟩ := hK_bwd w₁ hw₁_ball hw₁_pt
    have hΦx₀_zero : Φ.eval (algebraMap K K' x₀) = 0 := by
      have : a * Φ.eval (algebraMap K K' x₀) = 0 := by linear_combination hx₀_eq
      exact (mul_eq_zero.mp this).resolve_left ha_ne
    -- Use `TateAlgebra.exists_analytic_inverse` on `Φ` to get the isometry property!
    obtain ⟨_, _, _, _, _, hΦ_isom, _, _⟩ := TateAlgebra.exists_analytic_inverse hΦ_sub
    let target2 : ℝ := min (Real.exp (-(q_ρ : ℝ))) (δ / (‖a‖ + 1))
    have htarget2_pos : 0 < target2 := lt_min (Real.exp_pos _) (by positivity)
    obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one htarget2_pos ht_lt1
    let seq2 : ℕ → K' := fun k => w₁ + a * Φ.eval (algebraMap K K' (x₀ + t ^ (m₁ + k)))
    have hxk_le : ∀ k : ℕ, ‖x₀ + t ^ (m₁ + k)‖ ≤ Real.exp (-(q_ρ : ℝ)) := fun k => by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx₀_le ?_)
      rw [norm_pow, ht]
      exact (pow_le_pow_of_le_one (Real.exp_pos _).le ht_lt1.le (Nat.le_add_right m₁ k)).trans
        (hm₁.le.trans (min_le_left _ _))
    have hseq2_inj : Function.Injective seq2 := by
      intro k₁ k₂ heq
      have h1 := (hfwd (algebraMap K K' (x₀ + t ^ (m₁ + k₁))) (by rw [hiso_KK']; exact hxk_le k₁)).2
      have h2 := (hfwd (algebraMap K K' (x₀ + t ^ (m₁ + k₂))) (by rw [hiso_KK']; exact hxk_le k₂)).2
      have halg_eq : algebraMap K K' (x₀ + t ^ (m₁ + k₁)) = algebraMap K K' (x₀ + t ^ (m₁ + k₂)) := by
        rw [← h1, ← h2]; dsimp only [seq2] at heq; rw [heq]
      have hpow_eq : t ^ (m₁ + k₁) = t ^ (m₁ + k₂) :=
        add_left_cancel ((algebraMap K K').injective halg_eq)
      have hnorm_eq : (Real.exp (-1)) ^ (m₁ + k₁) = (Real.exp (-1)) ^ (m₁ + k₂) := by
        have := congrArg norm hpow_eq
        simpa [norm_pow, ht] using this
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul] at hnorm_eq
      have hnat_eq : ((m₁ + k₁ : ℕ) : ℝ) * (-1) = ((m₁ + k₂ : ℕ) : ℝ) * (-1) :=
        Real.exp_injective hnorm_eq
      have hnat : m₁ + k₁ = m₁ + k₂ := by exact_mod_cast (by linarith : ((m₁ + k₁ : ℕ) : ℝ) = ((m₁ + k₂ : ℕ) : ℝ))
      omega
    -- By pigeonhole (`Infinite.exists_notMem_finset`), there is `k : ℕ` with `seq2 k ∉ B`!
    have hex_notB : ∃ k : ℕ, seq2 k ∉ B := by
      by_contra hall
      push Not at hall
      have hfin : (Set.range seq2).Finite :=
        B.finite_toSet.subset (by rintro _ ⟨k, rfl⟩; exact hall k)
      exact Set.infinite_range_of_injective hseq2_inj hfin
    obtain ⟨k, hk_notB⟩ := hex_notB
    refine ⟨seq2 k, hK_fwd (x₀ + t ^ (m₁ + k)) (hxk_le k), hk_notB, hopen (seq2 k) ?_⟩
    have hdiff : seq2 k - w₁ = a * (Φ.eval (algebraMap K K' (x₀ + t ^ (m₁ + k))) -
        Φ.eval (algebraMap K K' x₀)) := by
      dsimp only [seq2]; rw [hΦx₀_zero, sub_zero]; ring
    rw [hdiff, norm_mul,
      hΦ_isom _ _ (by rw [hiso_KK']; exact hxk_le k) (by rw [hiso_KK']; exact hx₀_le),
      ← map_sub, hiso_KK', add_sub_cancel_left, norm_pow, ht]
    calc ‖a‖ * Real.exp (-1) ^ (m₁ + k)
        ≤ (‖a‖ + 1) * Real.exp (-1) ^ m₁ :=
          mul_le_mul (by linarith)
            (pow_le_pow_of_le_one (Real.exp_pos _).le ht_lt1.le (Nat.le_add_right m₁ k))
            (by positivity) (by linarith [norm_nonneg a])
      _ < (‖a‖ + 1) * (δ / (‖a‖ + 1)) :=
          mul_lt_mul_of_pos_left (hm₁.trans_le (min_le_right _ _)) (by linarith [norm_nonneg a])
      _ = δ := mul_div_cancel₀ δ (by linarith [norm_nonneg a])
  -- Step B: Find ONE uncovered `K`-point by contradiction!
  by_contra hcov_all
  push Not at hcov_all
  -- Fix a `K`-point `z₀ ∈ D(K)` by Theorem 5.6(1)!
  obtain ⟨z₀, hz₀⟩ := thm_descent_exists_KPoint (p := p) hiso_KK' hiso_G ht TU D
  have hz₀L_lt1 : ‖algebraMap K' L' z₀‖ < 1 := by rw [hiso_K'L']; exact hz₀.1
  -- Shift each `f j` to `g j := (f j).shift (algebraMap K' L' z₀)`!
  let g : Fin N → OpenDiscAnalytic L' 0 := fun j => (f j).shift (algebraMap K' L' z₀) hz₀L_lt1
  have hiso_KL' : ∀ x : K, ‖algebraMap K L' x‖ = ‖x‖ := fun x => by
    rw [IsScalarTower.algebraMap_apply K K' L', hiso_K'L', hiso_KK']
  -- For each `k : ℕ`, apply Theorem 5.6(2) with `ε = 1 / (k + 1)` and Theorem 5.4 (`thm_noncover`)!
  have hsplit_k : ∀ k : ℕ, ∃ (j : Fin N) (ρ' : ℝ) (Y : OpenDiscAnalytic L' ρ'),
      0 < ρ' ∧ ρ' < 1 / ((k : ℝ) + 1) ∧
      ∀ w : L', ‖w‖ < Real.exp (-ρ') → wp p (Y.eval w) = (g j).eval w := by
    intro k
    have hεk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨q_ρ, a, Φ, Ψ, _, hρ_pos, hρ_lt, ha_ne, ha_pos, ha_lt, _, hΦ_sub, hΨ_sub, hcomp_eq,
      _, _, hK_fwd, _⟩ :=
      thm_descent_closedDisc_bijection (p := p) hiso_KK' hiso_G ht TU D hz₀ hεk
    let ρ : ℝ := (q_ρ : ℝ)
    let aL : L' := algebraMap K' L' a
    have haL_ne : aL ≠ 0 := (map_ne_zero (algebraMap K' L')).mpr ha_ne
    have haL_val : addVal aL = addVal a := by simp only [addVal, aL, hiso_K'L']
    have haL_lt1 : ‖aL‖ < 1 := by
      rw [norm_eq_exp_neg_addVal haL_ne, haL_val, ← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    let ΦL : TateAlgebra L' ρ := Φ.mapCoeffs hiso_K'L'
    let ΨL : TateAlgebra L' ρ := Ψ.mapCoeffs hiso_K'L'
    have hΦL_sub : ‖ΦL - TateAlgebra.X‖ < Real.exp (-ρ) := by
      rw [← TateAlgebra.mapCoeffs_X hiso_K'L', ← TateAlgebra.mapCoeffs_sub, TateAlgebra.norm_mapCoeffs]
      exact hΦ_sub
    have hΨL_sub : ‖ΨL - TateAlgebra.X‖ < Real.exp (-ρ) := by
      rw [← TateAlgebra.mapCoeffs_X hiso_K'L', ← TateAlgebra.mapCoeffs_sub, TateAlgebra.norm_mapCoeffs]
      exact hΨ_sub
    have hΦL_le : ‖ΦL‖ ≤ Real.exp (-ρ) := by
      have hrew : ΦL = TateAlgebra.X + (ΦL - TateAlgebra.X) := by ring
      rw [hrew]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le TateAlgebra.gaussNorm_X.le hΦL_sub.le)
    have hΨL_le : ‖ΨL‖ ≤ Real.exp (-ρ) := by
      have hrew : ΨL = TateAlgebra.X + (ΨL - TateAlgebra.X) := by ring
      rw [hrew]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le TateAlgebra.gaussNorm_X.le hΨL_sub.le)
    have hcompL : TateAlgebra.comp ΦL ΨL = TateAlgebra.X := by
      have hΨ_le : ‖Ψ‖ ≤ Real.exp (-ρ) := by
        have hrew : Ψ = TateAlgebra.X + (Ψ - TateAlgebra.X) := by ring
        rw [hrew]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le TateAlgebra.gaussNorm_X.le hΨ_sub.le)
      rw [← TateAlgebra.mapCoeffs_comp hiso_K'L' Φ Ψ hΨ_le, hcomp_eq, TateAlgebra.mapCoeffs_X]
    -- Form forward compositions `h j := (g j) ∘ (aL • ΦL)` on `{‖x‖ < exp (-ρ)}`!
    choose h hh_ev using fun j : Fin N =>
      exists_comp_forward_openDisc hρ_pos (g j) haL_lt1 hΦL_le
    -- Verify `h` covers every `x ∈ K` with `‖x‖ < exp (-ρ)`!
    have hcov_h : ∀ x : K, ‖x‖ < Real.exp (-ρ) →
        ∃ j : Fin N, InWP p ((h j).eval (algebraMap K L' x)) := by
      intro x hx
      have hx' : ‖algebraMap K L' x‖ < Real.exp (-ρ) := by rw [hiso_KL']; exact hx
      obtain ⟨j, hj_wp⟩ := hcov_all (z₀ + a * Φ.eval (algebraMap K K' x)) (hK_fwd x hx.le)
      refine ⟨j, ?_⟩
      rw [hh_ev j _ hx']
      have hev_eq : aL * ΦL.eval (algebraMap K L' x) =
          algebraMap K' L' (a * Φ.eval (algebraMap K K' x)) := by
        rw [IsScalarTower.algebraMap_apply K K' L',
          TateAlgebra.eval_mapCoeffs hiso_K'L' Φ (by rw [hiso_KK']; exact hx.le),
          map_mul]
      rw [hev_eq]
      have haΦ_lt1 : ‖algebraMap K' L' (a * Φ.eval (algebraMap K K' x))‖ < 1 := by
        rw [hiso_K'L', norm_mul]
        have hΦx_le : ‖Φ.eval (algebraMap K K' x)‖ ≤ Real.exp (-ρ) := by
          have h1 := TateAlgebra.norm_eval_le Φ (by rw [hiso_KK']; exact hx.le)
          have hΦ_le : ‖Φ‖ ≤ Real.exp (-ρ) := by
            have hrew : Φ = TateAlgebra.X + (Φ - TateAlgebra.X) := by ring
            rw [hrew]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans
              (max_le TateAlgebra.gaussNorm_X.le hΦ_sub.le)
          exact h1.trans hΦ_le
        calc ‖a‖ * ‖Φ.eval (algebraMap K K' x)‖ ≤ 1 * Real.exp (-ρ) :=
              mul_le_mul (by rw [← hiso_K'L']; exact haL_lt1.le) hΦx_le (norm_nonneg _) zero_le_one
          _ = Real.exp (-ρ) := one_mul _
          _ < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
      rw [OpenDiscAnalytic.eval_shift (f j) hz₀L_lt1 haΦ_lt1, ← map_add]
      exact hj_wp
    -- Apply **Theorem 5.4 (`thm_noncover`)**!
    obtain ⟨j, y, hy⟩ := thm_noncover (p := p) T_tate h hcov_h
    -- Compose `y` with `ΨL ∘ aL⁻¹` via `exists_comp_backward_openDisc`!
    obtain ⟨Y, hY_ev⟩ := exists_comp_backward_openDisc hiso_KL' ht y haL_ne hΨL_sub
    refine ⟨j, ρ + addVal aL, Y, by rw [haL_val]; linarith, by rw [haL_val]; linarith, fun w hw => ?_⟩
    rw [hY_ev w hw]
    have hau_lt : ‖aL⁻¹ * w‖ < Real.exp (-ρ) := by
      rw [norm_mul, norm_inv, norm_eq_exp_neg_addVal haL_ne, ← Real.exp_neg, neg_neg]
      calc Real.exp (addVal aL) * ‖w‖ < Real.exp (addVal aL) * Real.exp (-(ρ + addVal aL)) :=
            mul_lt_mul_of_pos_left hw (Real.exp_pos _)
        _ = Real.exp (-ρ) := by rw [← Real.exp_add]; congr 1; ring
    have hΨ_lt : ‖ΨL.eval (aL⁻¹ * w)‖ < Real.exp (-ρ) := by
      have hrew : ΨL = TateAlgebra.X + (ΨL - TateAlgebra.X) := by ring
      rw [hrew, TateAlgebra.eval_add _ _ hau_lt.le, TateAlgebra.eval_X]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt hau_lt ((TateAlgebra.norm_eval_le _ hau_lt.le).trans_lt hΨL_sub))
    rw [hy _ hΨ_lt, hh_ev j _ hΨ_lt]
    -- Finally `aL * ΦL.eval (ΨL.eval (aL⁻¹ * w)) = w` via `hcompL`!
    have hΦΨw : ΦL.eval (ΨL.eval (aL⁻¹ * w)) = aL⁻¹ * w := by
      rw [← TateAlgebra.eval_comp ΦL hΨL_le hau_lt.le, hcompL, TateAlgebra.eval_X]
    rw [hΦΨw, mul_inv_cancel_left₀ haL_ne]
  -- Pigeonhole on `Fin N` (`Finite.exists_infinite_fiber`): some `j_* : Fin N` occurs infinitely often!
  choose jk ρk Yk hρk_pos hρk_lt hYk_wp using hsplit_k
  obtain ⟨j_star, hj_inf⟩ := Finite.exists_infinite_fiber jk
  -- Pick one reference `k₀` with `jk k₀ = j_star`, and normalize all `Yk k` at `0`!
  have hfiber_inf : (jk ⁻¹' {j_star}).Infinite := Set.infinite_coe_iff.mp hj_inf
  obtain ⟨k₀, hk₀⟩ := hfiber_inf.nonempty
  let c₀ : L' := (Yk k₀).coeff 0
  have hwp_c₀ : wp p c₀ = (g j_star).coeff 0 := by
    have h0 := hYk_wp k₀ 0 (by rw [norm_zero]; exact Real.exp_pos _)
    have hevY : (Yk k₀).eval 0 = c₀ := by
      rw [OpenDiscAnalytic.eval, tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
      simp [c₀]
    have hevg : (g j_star).eval 0 = (g j_star).coeff 0 := by
      rw [OpenDiscAnalytic.eval, tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
      simp
    have hk₀' : jk k₀ = j_star := hk₀
    rwa [hevY, hk₀', hevg] at h0
  -- For any `k` with `jk k = j_star`, normalize `Yk k` by subtracting `d_k := (Yk k).coeff 0 - c₀`!
  have hnorm_k : ∀ k : ℕ, jk k = j_star →
      ∃ Yn : OpenDiscAnalytic L' (ρk k), Yn.coeff 0 = c₀ ∧
        ∀ w : L', ‖w‖ < Real.exp (-ρk k) → wp p (Yn.eval w) = (g j_star).eval w := by
    intro k hk
    let dk : L' := (Yk k).coeff 0 - c₀
    have hwp_dk : wp p dk = 0 := by
      have h0 := hYk_wp k 0 (by rw [norm_zero]; exact Real.exp_pos _)
      have hevY : (Yk k).eval 0 = (Yk k).coeff 0 := by
        rw [OpenDiscAnalytic.eval, tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
        simp
      have hevg : (g j_star).eval 0 = (g j_star).coeff 0 := by
        rw [OpenDiscAnalytic.eval, tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
        simp
      rw [hevY, hk, hevg] at h0
      dsimp only [dk]
      rw [wp_sub, h0, hwp_c₀, sub_self]
    let Yn : OpenDiscAnalytic L' (ρk k) :=
      { coeff := fun n => if n = 0 then c₀ else (Yk k).coeff n
        tendsto_zero := fun ρ hρ => by
          refine ((Yk k).tendsto_zero ρ hρ).congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have h0 : n ≠ 0 := by omega
          simp [h0] }
    refine ⟨Yn, by simp [Yn], fun w hw => ?_⟩
    have hYn_ev : Yn.eval w = (Yk k).eval w - dk := by
      have hsum1 := Yn.summable_eval hw
      have hsum2 := (Yk k).summable_eval hw
      rw [OpenDiscAnalytic.eval, OpenDiscAnalytic.eval, hsum1.tsum_eq_zero_add, hsum2.tsum_eq_zero_add]
      have htail : (∑' b : ℕ, Yn.coeff (b + 1) * w ^ (b + 1)) =
          ∑' b : ℕ, (Yk k).coeff (b + 1) * w ^ (b + 1) :=
        tsum_congr fun b => by simp [Yn]
      rw [htail]
      simp only [Yn, ↓reduceIte, pow_zero, mul_one, dk]
      abel
    rw [hYn_ev, wp_sub, hwp_dk, sub_zero, ← hk]
    exact hYk_wp k w hw
  -- Glue all normalized `Yn` into a SINGLE `Y_all : OpenDiscAnalytic L' 0` splitting `g j_star`!
  obtain ⟨Y₀, hY₀_c0, hY₀_wp⟩ := hnorm_k k₀ hk₀
  have hglue_coeff : ∀ (k : ℕ) (hk : jk k = j_star) (Yn : OpenDiscAnalytic L' (ρk k)),
      Yn.coeff 0 = c₀ →
      (∀ w : L', ‖w‖ < Real.exp (-ρk k) → wp p (Yn.eval w) = (g j_star).eval w) →
      Yn.coeff = Y₀.coeff := fun k _ Yn hYn0 hYn_wp =>
    openDiscAnalytic_wp_eq_of_coeff_zero_eq (p := p) hiso_KL' ht Yn Y₀ (hYn0.trans hY₀_c0.symm)
      fun w hw => by
        rw [hYn_wp w (hw.trans_le (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _)))),
          hY₀_wp w (hw.trans_le (Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))))]
  -- For EVERY `ρ > 0`, there is `k` with `jk k = j_star` and `ρk k < ρ`!
  have hex_small_k : ∀ ρ : ℝ, 0 < ρ → ∃ k : ℕ, jk k = j_star ∧ ρk k < ρ := by
    intro ρ hρ
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ρ)
    have hnotfin : ¬ (jk ⁻¹' {j_star} ⊆ (Finset.range (N₀ + 1) : Set ℕ)) := fun hsub =>
      hfiber_inf ((Finset.range (N₀ + 1)).finite_toSet.subset hsub)
    rw [Set.not_subset] at hnotfin
    obtain ⟨k, hk_mem, hk_not⟩ := hnotfin
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hk_not
    refine ⟨k, hk_mem, (hρk_lt k).trans ?_⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have h1 : 1 < (N₀ : ℝ) * ρ := (div_lt_iff₀ hρ).mp hN₀
    have h2 : (N₀ : ℝ) < (k : ℝ) + 1 := by exact_mod_cast (by omega : N₀ < k + 1)
    nlinarith
  let Y_all : OpenDiscAnalytic L' 0 :=
    { coeff := Y₀.coeff
      tendsto_zero := fun ρ hρ => by
        obtain ⟨k, hk, hρk_lt_ρ⟩ := hex_small_k ρ hρ
        obtain ⟨Yn, hYn0, hYn_wp⟩ := hnorm_k k hk
        rw [← hglue_coeff k hk Yn hYn0 hYn_wp]
        exact Yn.tendsto_zero ρ hρk_lt_ρ }
  -- `Y_all` splits `g j_star` on `{‖w‖ < 1}`!
  have hg_split : ∀ w : L', ‖w‖ < 1 → wp p (Y_all.eval w) = (g j_star).eval w := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      exact hY₀_wp 0 (by rw [norm_zero]; exact Real.exp_pos _)
    · have hval_pos : 0 < addVal w := (norm_lt_exp_neg_iff hw0 0).mp (by simpa using hw)
      obtain ⟨k, hk, hρk_lt_w⟩ := hex_small_k (addVal w) hval_pos
      obtain ⟨Yn, hYn0, hYn_wp⟩ := hnorm_k k hk
      have hw_lt : ‖w‖ < Real.exp (-ρk k) := (norm_lt_exp_neg_iff hw0 (ρk k)).mpr hρk_lt_w
      have hcoeff : Y_all.coeff = Yn.coeff := (hglue_coeff k hk Yn hYn0 hYn_wp).symm
      change wp p (∑' n : ℕ, Y_all.coeff n * w ^ n) = _
      rw [hcoeff]
      exact hYn_wp w hw_lt
  -- Shift `Y_all` back by `-algebraMap K' L' z₀` to split `f j_star` on `{‖z‖ < 1}` — CONTRADICTION!
  have hneg_z₀ : ‖-(algebraMap K' L' z₀)‖ < 1 := by rwa [norm_neg]
  let Y_orig : OpenDiscAnalytic L' 0 := Y_all.shift (-(algebraMap K' L' z₀)) hneg_z₀
  apply hnosplit j_star
  refine ⟨Y_orig, fun z hz => ?_⟩
  have hz1 : ‖z‖ < 1 := by simpa using hz
  rw [OpenDiscAnalytic.eval_shift Y_all hneg_z₀ hz1]
  have hzw_lt1 : ‖-(algebraMap K' L' z₀) + z‖ < 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hneg_z₀ hz1)
  rw [hg_split _ hzw_lt1]
  dsimp only [g]
  rw [OpenDiscAnalytic.eval_shift (f j_star) hz₀L_lt1 hzw_lt1]
  have hcancel : algebraMap K' L' z₀ + (-(algebraMap K' L' z₀) + z) = z := by ring
  rw [hcancel]

end TheoremDisc

/-! ## Section 5.11: Theorem 5.8 (`thm:circle`) — The Circle Theorem over `𝔽̂₀` -/

section TheoremCircle

variable {p : ℕ} [Fact p.Prime]

/-- Negative binomial coefficient `(-1)^j * ((n + j).choose j)` for `(1 + u)^{-(n + 1)}`. -/
def negBinomCoeff (K' : Type*) [Field K'] (n j : ℕ) : K' :=
  (-1 : K') ^ j * (((n + j).choose j : ℕ) : K')

theorem norm_negBinomCoeff_le_one {K' : Type*} [NormedField K'] [IsUltrametricDist K']
    (n j : ℕ) : ‖negBinomCoeff K' n j‖ ≤ 1 := by
  dsimp only [negBinomCoeff]
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact Section5.norm_natCast_le_one _

/-- Negative binomial power series identity on `{‖u‖ < 1}`:
`(1 + u) ^ (n + 1) * ∑' j, negBinomCoeff K' n j * u ^ j = 1`, hence
`((1 + u)⁻¹) ^ (n + 1) = ∑' j, negBinomCoeff K' n j * u ^ j`! -/
theorem inv_one_add_pow_eq_tsum {K' : Type*} [NormedField K'] [CompleteSpace K']
    [IsUltrametricDist K'] (n : ℕ) {u : K'} (hu : ‖u‖ < 1) :
    ((1 + u)⁻¹) ^ (n + 1) = ∑' j : ℕ, negBinomCoeff K' n j * u ^ j := by
  have h1u_ne : 1 + u ≠ 0 := by
    intro h0
    have hu1 : u = -1 := eq_neg_of_add_eq_zero_right h0
    rw [hu1, norm_neg, norm_one] at hu
    exact lt_irrefl 1 hu
  have hsum : ∀ m : ℕ, Summable (fun j : ℕ => negBinomCoeff K' m j * u ^ j) := fun m => by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
      tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg u) hu)
    rw [norm_mul, norm_pow]
    calc ‖negBinomCoeff K' m j‖ * ‖u‖ ^ j ≤ 1 * ‖u‖ ^ j :=
          mul_le_mul_of_nonneg_right (norm_negBinomCoeff_le_one m j) (by positivity)
      _ = ‖u‖ ^ j := one_mul _
  -- Step 1: By induction on `n`, `(1 + u)^(n + 1) * ∑' j, negBinomCoeff K' n j * u ^ j = 1`!
  have hmul_one : ∀ m : ℕ, (1 + u) ^ (m + 1) * ∑' j : ℕ, negBinomCoeff K' m j * u ^ j = 1 := by
    intro m
    induction m with
    | zero =>
      -- Base `m = 0`: `(1 + u) * ∑' j, (-u)^j = 1`!
      rw [pow_one]
      have hs0 := hsum 0
      have hterm0 : (fun j : ℕ => negBinomCoeff K' 0 j * u ^ j) = (fun j : ℕ => (-u) ^ j) := by
        funext j
        simp only [negBinomCoeff, zero_add, Nat.choose_self, Nat.cast_one, mul_one]
        rw [← mul_pow, neg_one_mul]
      rw [hterm0] at hs0 ⊢
      have hmul : (1 + u) * ∑' j : ℕ, (-u) ^ j =
          (∑' j : ℕ, (-u) ^ j) - ∑' j : ℕ, (-u) ^ (j + 1) := by
        rw [add_mul, one_mul, ← tsum_mul_left, ← hs0.tsum_add (hs0.mul_left u)]
        have hstep : (∑' j : ℕ, ((-u) ^ j + u * (-u) ^ j)) =
            ∑' j : ℕ, ((-u) ^ j - (-u) ^ (j + 1)) := by
          congr 1; funext j; rw [pow_succ']; ring
        have hs0_succ : Summable (fun j : ℕ => (-u) ^ (j + 1)) :=
          hs0.comp_injective Nat.succ_injective
        rw [hstep, hs0.tsum_sub hs0_succ]
      rw [hmul, hs0.tsum_eq_zero_add]
      simp
    | succ m ih =>
      -- Inductive step: `(1 + u) * ∑' j, negBinomCoeff K' (m + 1) j * u^j = ∑' j, negBinomCoeff K' m j * u^j`!
      have hstep : (1 + u) * ∑' j : ℕ, negBinomCoeff K' (m + 1) j * u ^ j =
          ∑' j : ℕ, negBinomCoeff K' m j * u ^ j := by
        have hs := hsum (m + 1)
        rw [add_mul, one_mul, ← tsum_mul_left, hs.tsum_eq_zero_add]
        have hs1 : Summable (fun j : ℕ => negBinomCoeff K' (m + 1) (j + 1) * u ^ (j + 1)) :=
          hs.comp_injective Nat.succ_injective
        rw [add_assoc, ← hs1.tsum_add (hs.mul_left u), (hsum m).tsum_eq_zero_add]
        congr 1
        · simp [negBinomCoeff]
        · congr 1; funext j
          -- Pascal's rule: `(m + 1 + (j + 1)).choose (j + 1) = (m + (j + 1)).choose (j + 1) + (m + 1 + j).choose j`!
          have hpascal : ((m + 1 + (j + 1)).choose (j + 1) : K') =
              ((m + (j + 1)).choose (j + 1) : K') + ((m + 1 + j).choose j : K') := by
            have hnat : (m + 1 + (j + 1)).choose (j + 1) =
                (m + 1 + j).choose j + (m + 1 + j).choose (j + 1) := by
              have : m + 1 + (j + 1) = (m + 1 + j) + 1 := by omega
              rw [this, Nat.choose_succ_succ]
            have hrew : m + 1 + j = m + (j + 1) := by omega
            have hcast : (((m + 1 + (j + 1)).choose (j + 1) : ℕ) : K') =
                (((m + 1 + j).choose j : ℕ) : K') + (((m + 1 + j).choose (j + 1) : ℕ) : K') := by
              rw [← Nat.cast_add, hnat]
            rw [hcast, hrew]; ring
          dsimp only [negBinomCoeff]
          rw [hpascal, pow_succ (-1 : K') j, pow_succ u j]
          ring
      rw [pow_succ, mul_assoc, hstep, ih]
  have h1 := hmul_one n
  rw [inv_pow]
  exact (eq_inv_of_mul_eq_one_right h1).symm

/-- Evaluate a Laurent series `c : ℤ → K'` on an open annulus `{exp (-lam) < ‖x‖ < 1}` by
splitting into constant term + positive powers + negative powers. -/
def evalAnnulus {K' : Type*} [NormedField K'] (c : ℤ → K') (x : K') : K' :=
  c 0 + (∑' n : ℕ, c ((n + 1 : ℕ) : ℤ) * x ^ (n + 1)) +
    (∑' n : ℕ, c (-((n + 1 : ℕ) : ℤ)) * (x⁻¹) ^ (n + 1))

theorem summable_evalAnnulus_pos {K' : Type*} [NormedField K'] [CompleteSpace K']
    [IsUltrametricDist K'] {c : ℤ → K'} (hpos : ∀ n : ℕ, ‖c (n : ℤ)‖ ≤ 1)
    {x : K'} (hx_lt1 : ‖x‖ < 1) :
    Summable (fun n : ℕ => c ((n + 1 : ℕ) : ℤ) * x ^ (n + 1)) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg x) hx_lt1).comp (tendsto_add_atTop_nat 1))
  rw [norm_mul, norm_pow]
  calc ‖c ((n + 1 : ℕ) : ℤ)‖ * ‖x‖ ^ (n + 1) ≤ 1 * ‖x‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (hpos (n + 1)) (by positivity)
    _ = ‖x‖ ^ (n + 1) := one_mul _

theorem summable_evalAnnulus_neg {K' : Type*} [NormedField K'] [CompleteSpace K']
    [IsUltrametricDist K'] {lam : ℝ} {c : ℤ → K'}
    (hneg : ∀ n : ℕ, ‖c (-(n : ℤ))‖ ≤ (Real.exp (-lam)) ^ n)
    {x : K'} (hx_gt : Real.exp (-lam) < ‖x‖) :
    Summable (fun n : ℕ => c (-((n + 1 : ℕ) : ℤ)) * (x⁻¹) ^ (n + 1)) := by
  have hx_pos : 0 < ‖x‖ := (Real.exp_pos _).trans hx_gt
  let q : ℝ := Real.exp (-lam) / ‖x‖
  have hq0 : 0 ≤ q := div_nonneg (Real.exp_pos _).le hx_pos.le
  have hq1 : q < 1 := (div_lt_one hx_pos).mpr hx_gt
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1))
  rw [norm_mul, norm_pow, norm_inv]
  calc ‖c (-((n + 1 : ℕ) : ℤ))‖ * ‖x‖⁻¹ ^ (n + 1)
      ≤ (Real.exp (-lam)) ^ (n + 1) * ‖x‖⁻¹ ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (hneg (n + 1)) (by positivity)
    _ = q ^ (n + 1) := by dsimp only [q]; rw [div_eq_mul_inv, mul_pow]

theorem norm_evalAnnulus_sub_zero_lt_one {K' : Type*} [NormedField K'] [CompleteSpace K']
    [IsUltrametricDist K'] {lam : ℝ} {c : ℤ → K'}
    (hpos : ∀ n : ℕ, ‖c (n : ℤ)‖ ≤ 1)
    (hneg : ∀ n : ℕ, ‖c (-(n : ℤ))‖ ≤ (Real.exp (-lam)) ^ n)
    {x : K'} (hx_gt : Real.exp (-lam) < ‖x‖) (hx_lt1 : ‖x‖ < 1) :
    ‖evalAnnulus c x - c 0‖ < 1 := by
  have hx_pos : 0 < ‖x‖ := (Real.exp_pos _).trans hx_gt
  have hrew : evalAnnulus c x - c 0 =
      (∑' n : ℕ, c ((n + 1 : ℕ) : ℤ) * x ^ (n + 1)) +
      (∑' n : ℕ, c (-((n + 1 : ℕ) : ℤ)) * (x⁻¹) ^ (n + 1)) := by
    dsimp only [evalAnnulus]; ring
  rw [hrew]
  have hp_lt1 : ‖∑' n : ℕ, c ((n + 1 : ℕ) : ℤ) * x ^ (n + 1)‖ < 1 := by
    refine (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg x) fun n => ?_).trans_lt hx_lt1
    rw [norm_mul, norm_pow]
    calc ‖c ((n + 1 : ℕ) : ℤ)‖ * ‖x‖ ^ (n + 1) ≤ 1 * ‖x‖ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (hpos (n + 1)) (by positivity)
      _ = ‖x‖ ^ (n + 1) := one_mul _
      _ ≤ ‖x‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg x) hx_lt1.le (Nat.succ_pos n)
      _ = ‖x‖ := pow_one _
  have hn_lt1 : ‖∑' n : ℕ, c (-((n + 1 : ℕ) : ℤ)) * (x⁻¹) ^ (n + 1)‖ < 1 := by
    let q : ℝ := Real.exp (-lam) / ‖x‖
    have hq0 : 0 ≤ q := div_nonneg (Real.exp_pos _).le hx_pos.le
    have hq1 : q < 1 := (div_lt_one hx_pos).mpr hx_gt
    refine (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hq0 fun n => ?_).trans_lt hq1
    rw [norm_mul, norm_pow, norm_inv]
    calc ‖c (-((n + 1 : ℕ) : ℤ))‖ * ‖x‖⁻¹ ^ (n + 1)
        ≤ (Real.exp (-lam)) ^ (n + 1) * ‖x‖⁻¹ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (hneg (n + 1)) (by positivity)
      _ = q ^ (n + 1) := by dsimp only [q]; rw [div_eq_mul_inv, mul_pow]
      _ ≤ q ^ 1 := pow_le_pow_of_le_one hq0 hq1.le (Nat.succ_pos n)
      _ = q := pow_one _
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hp_lt1 hn_lt1)

/-- **Open annulus of thickness `lam > 0` with branch-preserving semilinear `G`-action**
(`paper.tex` lines 696–702): `σ(X₁) = X₁ * ε_σ(X₁)` where `ε_σ` is a unit on
`{0 < v(X₁) < lam}` whose dominant term on every circle is the constant `e_σ = ε_σ(0) ∈ 𝒪_{K'}^\times`. -/
structure BranchPreservingAnnulus (K K' : Type*) [Field K] [NormedField K']
    [Algebra K K'] [CompleteSpace K'] [IsUltrametricDist K'] (lam : ℝ) where
  lam_pos : 0 < lam
  eps : (K' ≃ₐ[K] K') → ℤ → K'
  coeff_zero_norm : ∀ σ, ‖eps σ 0‖ = 1
  coeff_pos_le : ∀ σ (n : ℕ), ‖eps σ (n : ℤ)‖ ≤ 1
  coeff_neg_le : ∀ σ (n : ℕ), ‖eps σ (-(n : ℤ))‖ ≤ (Real.exp (-lam)) ^ n
  cocycle : ∀ (σ τ : K' ≃ₐ[K] K') (x : K'),
    Real.exp (-lam) < ‖x‖ → ‖x‖ < 1 →
    x * evalAnnulus (eps (σ * τ)) x =
      (x * evalAnnulus (eps σ) x) *
        evalAnnulus (fun n => σ (eps τ n)) (x * evalAnnulus (eps σ) x)

/-- Power-series expansion of `ε(b * (τ + z))` around `z = 0` for `‖b‖ ∈ (exp (-lam), 1)`, `‖τ‖ = 1`! -/
def annulusShiftCoeff {K' : Type*} [NormedField K'] (c : ℤ → K') (b τ : K') (j : ℕ) : K' :=
  (if j = 0 then c 0 else 0) +
  (∑' n : ℕ, c ((n + 1 : ℕ) : ℤ) * b ^ (n + 1) * (((n + 1).choose j : ℕ) : K') * τ ^ (n + 1 - j)) +
  (∑' n : ℕ, c (-((n + 1 : ℕ) : ℤ)) * (b⁻¹) ^ (n + 1) * (τ⁻¹) ^ (n + 1 + j) * negBinomCoeff K' n j)

/-- Helper: positive-exponent Fubini identity for `annulusShiftCoeff`. -/
theorem annulusShift_pos_fubini {K' : Type*} [NormedField K'] [CompleteSpace K']
    [IsUltrametricDist K'] {c : ℤ → K'} (hpos : ∀ n : ℕ, ‖c (n : ℤ)‖ ≤ 1)
    {b τ z : K'} (hb_lt1 : ‖b‖ < 1) (hτ : ‖τ‖ = 1) (hz : ‖z‖ < 1) :
    Summable (fun j : ℕ =>
      (∑' n : ℕ, c ((n + 1 : ℕ) : ℤ) * b ^ (n + 1) * (((n + 1).choose j : ℕ) : K') *
        τ ^ (n + 1 - j)) * z ^ j) ∧
    (∑' j : ℕ,
      (∑' n : ℕ, c ((n + 1 : ℕ) : ℤ) * b ^ (n + 1) * (((n + 1).choose j : ℕ) : K') *
        τ ^ (n + 1 - j)) * z ^ j) =
      ∑' n : ℕ, c ((n + 1 : ℕ) : ℤ) * (b * (τ + z)) ^ (n + 1) := by
  let s : ℝ := max ‖b‖ ‖z‖
  have hs_lt1 : s < 1 := max_lt hb_lt1 hz
  have hs_nn : 0 ≤ s := le_trans (norm_nonneg b) (le_max_left _ _)
  let pos_term : ℕ × ℕ → K' := fun p =>
    c ((p.2 + 1 : ℕ) : ℤ) * b ^ (p.2 + 1) * (((p.2 + 1).choose p.1 : ℕ) : K') *
      τ ^ (p.2 + 1 - p.1) * z ^ p.1
  have hpos_prod_sum : Summable pos_term := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff_norm_tendsto_zero,
      Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_cofinite]
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hs_lt1
    refine ((Finset.range N ×ˢ Finset.range N).finite_toSet).subset fun p hp => ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), not_lt] at hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    by_contra hnot
    have hge : N ≤ p.1 + (p.2 + 1) := by
      by_cases h1 : p.1 < N
      · have h2 : N ≤ p.2 := not_lt.mp (fun h => hnot ⟨h1, h⟩)
        omega
      · omega
    have hnorm_p : ‖pos_term p‖ ≤ s ^ (p.1 + (p.2 + 1)) := by
      dsimp only [pos_term]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, hτ, one_pow, mul_one]
      have h1 : ‖c ((p.2 + 1 : ℕ) : ℤ)‖ * ‖b‖ ^ (p.2 + 1) ≤ s ^ (p.2 + 1) := by
        calc ‖c ((p.2 + 1 : ℕ) : ℤ)‖ * ‖b‖ ^ (p.2 + 1) ≤ 1 * s ^ (p.2 + 1) :=
              mul_le_mul (hpos _) (pow_le_pow_left₀ (norm_nonneg b) (le_max_left _ _) _)
                (by positivity) zero_le_one
          _ = s ^ (p.2 + 1) := one_mul _
      calc ‖c ((p.2 + 1 : ℕ) : ℤ)‖ * ‖b‖ ^ (p.2 + 1) * ‖(((p.2 + 1).choose p.1 : ℕ) : K')‖ * ‖z‖ ^ p.1
          ≤ s ^ (p.2 + 1) * 1 * s ^ p.1 := by
            refine mul_le_mul (mul_le_mul h1 (Section5.norm_natCast_le_one _) (norm_nonneg _) (by positivity))
              (pow_le_pow_left₀ (norm_nonneg z) (le_max_right _ _) _) (by positivity) (by positivity)
        _ = s ^ (p.1 + (p.2 + 1)) := by rw [mul_one, ← pow_add, add_comm]
    have hlt : ‖pos_term p‖ < ε :=
      hnorm_p.trans_lt ((pow_le_pow_of_le_one hs_nn hs_lt1.le hge).trans_lt hN)
    linarith
  have hterm_eq : ∀ j : ℕ,
      (∑' n : ℕ, c ((n + 1 : ℕ) : ℤ) * b ^ (n + 1) * (((n + 1).choose j : ℕ) : K') *
        τ ^ (n + 1 - j)) * z ^ j = ∑' n : ℕ, pos_term (j, n) := fun j =>
    (tsum_mul_right).symm
  have hsum_outer : Summable (fun j : ℕ => ∑' n : ℕ, pos_term (j, n)) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
      tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz)
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n => ?_
    dsimp only [pos_term]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, hτ, one_pow, mul_one]
    have h1 : ‖c ((n + 1 : ℕ) : ℤ)‖ * ‖b‖ ^ (n + 1) ≤ 1 := by
      calc ‖c ((n + 1 : ℕ) : ℤ)‖ * ‖b‖ ^ (n + 1) ≤ 1 * 1 :=
            mul_le_mul (hpos _) (pow_le_one₀ (norm_nonneg b) hb_lt1.le) (by positivity) zero_le_one
        _ = 1 := one_mul 1
    calc ‖c ((n + 1 : ℕ) : ℤ)‖ * ‖b‖ ^ (n + 1) * ‖(((n + 1).choose j : ℕ) : K')‖ * ‖z‖ ^ j
        ≤ 1 * 1 * ‖z‖ ^ j :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 (Section5.norm_natCast_le_one _) (norm_nonneg _) zero_le_one) (by positivity)
      _ = ‖z‖ ^ j := by ring
  refine ⟨by simpa only [hterm_eq] using hsum_outer, ?_⟩
  simp_rw [hterm_eq]
  have hswap : (∑' j : ℕ, ∑' n : ℕ, pos_term (j, n)) = ∑' n : ℕ, ∑' j : ℕ, pos_term (j, n) := by
    have hswap_sum : Summable (fun c : ℕ × ℕ => pos_term ((Equiv.prodComm ℕ ℕ) c)) :=
      hpos_prod_sum.comp_injective (Equiv.prodComm ℕ ℕ).injective
    rw [← hpos_prod_sum.tsum_prod, ← (Equiv.prodComm ℕ ℕ).tsum_eq pos_term, hswap_sum.tsum_prod]
    rfl
  rw [hswap]
  congr 1; funext n
  rw [tsum_eq_sum (s := Finset.range (n + 2)) (fun j hj => by
    have hgt : n + 1 < j := by simp only [Finset.mem_range, not_lt] at hj; omega
    simp [pos_term, Nat.choose_eq_zero_of_lt hgt])]
  rw [mul_pow, add_comm τ z, add_pow z τ (n + 1), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [pos_term]
  ring

/-- Helper: negative-exponent Fubini identity for `annulusShiftCoeff`. -/
theorem annulusShift_neg_fubini {K' : Type*} [NormedField K'] [CompleteSpace K']
    [IsUltrametricDist K'] {lam : ℝ} {c : ℤ → K'}
    (hneg : ∀ n : ℕ, ‖c (-(n : ℤ))‖ ≤ (Real.exp (-lam)) ^ n)
    {b τ z : K'} (hb_gt : Real.exp (-lam) < ‖b‖) (hτ : ‖τ‖ = 1) (hz : ‖z‖ < 1) :
    Summable (fun j : ℕ =>
      (∑' n : ℕ, c (-((n + 1 : ℕ) : ℤ)) * (b⁻¹) ^ (n + 1) * (τ⁻¹) ^ (n + 1 + j) *
        negBinomCoeff K' n j) * z ^ j) ∧
    (∑' j : ℕ,
      (∑' n : ℕ, c (-((n + 1 : ℕ) : ℤ)) * (b⁻¹) ^ (n + 1) * (τ⁻¹) ^ (n + 1 + j) *
        negBinomCoeff K' n j) * z ^ j) =
      ∑' n : ℕ, c (-((n + 1 : ℕ) : ℤ)) * ((b * (τ + z))⁻¹) ^ (n + 1) := by
  have hb_pos : 0 < ‖b‖ := (Real.exp_pos _).trans hb_gt
  have hτ_ne : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; norm_num)
  have hq_lt1 : Real.exp (-lam) / ‖b‖ < 1 := (div_lt_one hb_pos).mpr hb_gt
  let s : ℝ := max (Real.exp (-lam) / ‖b‖) ‖z‖
  have hs_lt1 : s < 1 := max_lt hq_lt1 hz
  have hs_nn : 0 ≤ s := le_trans (norm_nonneg z) (le_max_right _ _)
  let neg_term : ℕ × ℕ → K' := fun p =>
    c (-((p.2 + 1 : ℕ) : ℤ)) * (b⁻¹) ^ (p.2 + 1) * (τ⁻¹) ^ (p.2 + 1 + p.1) *
      negBinomCoeff K' p.2 p.1 * z ^ p.1
  have hneg_prod_sum : Summable neg_term := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff_norm_tendsto_zero,
      Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_cofinite]
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hs_lt1
    refine ((Finset.range N ×ˢ Finset.range N).finite_toSet).subset fun p hp => ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), not_lt] at hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    by_contra hnot
    have hge : N ≤ p.1 + (p.2 + 1) := by
      by_cases h1 : p.1 < N
      · have h2 : N ≤ p.2 := not_lt.mp (fun h => hnot ⟨h1, h⟩)
        omega
      · omega
    have hnorm_p : ‖neg_term p‖ ≤ s ^ (p.1 + (p.2 + 1)) := by
      dsimp only [neg_term]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
        norm_inv, norm_inv, hτ, inv_one, one_pow, mul_one]
      have h1 : ‖c (-((p.2 + 1 : ℕ) : ℤ))‖ * ‖b‖⁻¹ ^ (p.2 + 1) ≤ s ^ (p.2 + 1) := by
        calc ‖c (-((p.2 + 1 : ℕ) : ℤ))‖ * ‖b‖⁻¹ ^ (p.2 + 1)
            ≤ (Real.exp (-lam)) ^ (p.2 + 1) * ‖b‖⁻¹ ^ (p.2 + 1) :=
              mul_le_mul_of_nonneg_right (hneg _) (by positivity)
          _ = (Real.exp (-lam) / ‖b‖) ^ (p.2 + 1) := by rw [div_eq_mul_inv, mul_pow]
          _ ≤ s ^ (p.2 + 1) := pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
      calc ‖c (-((p.2 + 1 : ℕ) : ℤ))‖ * ‖b‖⁻¹ ^ (p.2 + 1) * ‖negBinomCoeff K' p.2 p.1‖ * ‖z‖ ^ p.1
          ≤ s ^ (p.2 + 1) * 1 * s ^ p.1 := by
            refine mul_le_mul (mul_le_mul h1 (norm_negBinomCoeff_le_one _ _) (norm_nonneg _) (by positivity))
              (pow_le_pow_left₀ (norm_nonneg z) (le_max_right _ _) _) (by positivity) (by positivity)
        _ = s ^ (p.1 + (p.2 + 1)) := by rw [mul_one, ← pow_add, add_comm]
    have hlt : ‖neg_term p‖ < ε :=
      hnorm_p.trans_lt ((pow_le_pow_of_le_one hs_nn hs_lt1.le hge).trans_lt hN)
    linarith
  have hterm_eq : ∀ j : ℕ,
      (∑' n : ℕ, c (-((n + 1 : ℕ) : ℤ)) * (b⁻¹) ^ (n + 1) * (τ⁻¹) ^ (n + 1 + j) *
        negBinomCoeff K' n j) * z ^ j = ∑' n : ℕ, neg_term (j, n) := fun j =>
    (tsum_mul_right).symm
  have hsum_outer : Summable (fun j : ℕ => ∑' n : ℕ, neg_term (j, n)) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
      tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz)
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n => ?_
    dsimp only [neg_term]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
      norm_inv, norm_inv, hτ, inv_one, one_pow, mul_one]
    have h1 : ‖c (-((n + 1 : ℕ) : ℤ))‖ * ‖b‖⁻¹ ^ (n + 1) ≤ 1 := by
      calc ‖c (-((n + 1 : ℕ) : ℤ))‖ * ‖b‖⁻¹ ^ (n + 1)
          ≤ (Real.exp (-lam)) ^ (n + 1) * ‖b‖⁻¹ ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (hneg _) (by positivity)
        _ = (Real.exp (-lam) / ‖b‖) ^ (n + 1) := by rw [div_eq_mul_inv, mul_pow]
        _ ≤ 1 := pow_le_one₀ (by positivity) hq_lt1.le
    calc ‖c (-((n + 1 : ℕ) : ℤ))‖ * ‖b‖⁻¹ ^ (n + 1) * ‖negBinomCoeff K' n j‖ * ‖z‖ ^ j
        ≤ 1 * 1 * ‖z‖ ^ j :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 (norm_negBinomCoeff_le_one _ _) (norm_nonneg _) zero_le_one) (by positivity)
      _ = ‖z‖ ^ j := by ring
  refine ⟨by simpa only [hterm_eq] using hsum_outer, ?_⟩
  simp_rw [hterm_eq]
  have hswap : (∑' j : ℕ, ∑' n : ℕ, neg_term (j, n)) = ∑' n : ℕ, ∑' j : ℕ, neg_term (j, n) := by
    have hswap_sum : Summable (fun c : ℕ × ℕ => neg_term ((Equiv.prodComm ℕ ℕ) c)) :=
      hneg_prod_sum.comp_injective (Equiv.prodComm ℕ ℕ).injective
    rw [← hneg_prod_sum.tsum_prod, ← (Equiv.prodComm ℕ ℕ).tsum_eq neg_term, hswap_sum.tsum_prod]
    rfl
  rw [hswap]
  congr 1; funext n
  have hτz_lt1 : ‖τ⁻¹ * z‖ < 1 := by rw [norm_mul, norm_inv, hτ, inv_one, one_mul]; exact hz
  have hfactor : ((b * (τ + z))⁻¹) ^ (n + 1) =
      (b⁻¹) ^ (n + 1) * (τ⁻¹) ^ (n + 1) * ((1 + τ⁻¹ * z)⁻¹) ^ (n + 1) := by
    have h1 : b * (τ + z) = b * τ * (1 + τ⁻¹ * z) := by field_simp [hτ_ne]
    rw [h1, mul_inv, mul_inv, mul_pow, mul_pow]
  rw [hfactor, inv_one_add_pow_eq_tsum n hτz_lt1, ← tsum_mul_left, ← tsum_mul_left]
  congr 1; funext j
  dsimp only [neg_term]
  rw [mul_pow, pow_add (τ⁻¹) (n + 1) j]
  ring

theorem evalUnitDisc_annulusShiftCoeff {K' : Type*} [NormedField K'] [CompleteSpace K']
    [IsUltrametricDist K'] {lam : ℝ} {c : ℤ → K'}
    (hpos : ∀ n : ℕ, ‖c (n : ℤ)‖ ≤ 1)
    (hneg : ∀ n : ℕ, ‖c (-(n : ℤ))‖ ≤ (Real.exp (-lam)) ^ n)
    {b τ : K'} (hb_gt : Real.exp (-lam) < ‖b‖) (hb_lt1 : ‖b‖ < 1) (hτ : ‖τ‖ = 1) :
    let r : ℝ := max ‖b‖ (Real.exp (-lam) / ‖b‖)
    r < 1 ∧
    ‖annulusShiftCoeff c b τ 0 - c 0‖ ≤ r ∧
    (∀ j : ℕ, 1 ≤ j → ‖annulusShiftCoeff c b τ j‖ ≤ r) ∧
    (∀ z : K', ‖z‖ < 1 → evalUnitDisc (annulusShiftCoeff c b τ) z = evalAnnulus c (b * (τ + z))) := by
  intro r
  have hb_pos : 0 < ‖b‖ := (Real.exp_pos _).trans hb_gt
  have hq_lt1 : Real.exp (-lam) / ‖b‖ < 1 := (div_lt_one hb_pos).mpr hb_gt
  have hr_lt1 : r < 1 := max_lt hb_lt1 hq_lt1
  have hr_nn : 0 ≤ r := le_trans (norm_nonneg b) (le_max_left _ _)
  have hpos_sum_le : ∀ j : ℕ,
      ‖∑' n : ℕ, c ((n + 1 : ℕ) : ℤ) * b ^ (n + 1) * (((n + 1).choose j : ℕ) : K') *
          τ ^ (n + 1 - j)‖ ≤ r := fun j => by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hr_nn fun n => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hτ, one_pow, mul_one]
    have hc1 : ‖c ((n + 1 : ℕ) : ℤ)‖ * ‖b‖ ^ (n + 1) ≤ r := by
      calc ‖c ((n + 1 : ℕ) : ℤ)‖ * ‖b‖ ^ (n + 1) ≤ 1 * ‖b‖ ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (hpos (n + 1)) (by positivity)
        _ = ‖b‖ ^ (n + 1) := one_mul _
        _ ≤ ‖b‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg b) hb_lt1.le (Nat.succ_pos n)
        _ = ‖b‖ := pow_one _
        _ ≤ r := le_max_left _ _
    calc ‖c ((n + 1 : ℕ) : ℤ)‖ * ‖b‖ ^ (n + 1) * ‖(((n + 1).choose j : ℕ) : K')‖
        ≤ r * 1 := mul_le_mul hc1 (Section5.norm_natCast_le_one _) (norm_nonneg _) hr_nn
      _ = r := mul_one _
  have hneg_sum_le : ∀ j : ℕ,
      ‖∑' n : ℕ, c (-((n + 1 : ℕ) : ℤ)) * (b⁻¹) ^ (n + 1) * (τ⁻¹) ^ (n + 1 + j) *
          negBinomCoeff K' n j‖ ≤ r := fun j => by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hr_nn fun n => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_inv, hτ, inv_one,
      one_pow, mul_one]
    have hc1 : ‖c (-((n + 1 : ℕ) : ℤ))‖ * ‖b‖⁻¹ ^ (n + 1) ≤ r := by
      calc ‖c (-((n + 1 : ℕ) : ℤ))‖ * ‖b‖⁻¹ ^ (n + 1)
          ≤ (Real.exp (-lam)) ^ (n + 1) * ‖b‖⁻¹ ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (hneg (n + 1)) (by positivity)
        _ = (Real.exp (-lam) / ‖b‖) ^ (n + 1) := by rw [div_eq_mul_inv, mul_pow]
        _ ≤ (Real.exp (-lam) / ‖b‖) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) hq_lt1.le (Nat.succ_pos n)
        _ = Real.exp (-lam) / ‖b‖ := pow_one _
        _ ≤ r := le_max_right _ _
    calc ‖c (-((n + 1 : ℕ) : ℤ))‖ * ‖b‖⁻¹ ^ (n + 1) * ‖negBinomCoeff K' n j‖
        ≤ r * 1 := mul_le_mul hc1 (norm_negBinomCoeff_le_one n j) (norm_nonneg _) hr_nn
      _ = r := mul_one _
  refine ⟨hr_lt1, ?_, ?_, fun z hz => ?_⟩
  · have hrew : annulusShiftCoeff c b τ 0 - c 0 =
        (∑' n : ℕ, c ((n + 1 : ℕ) : ℤ) * b ^ (n + 1) * (((n + 1).choose 0 : ℕ) : K') * τ ^ (n + 1 - 0)) +
        (∑' n : ℕ, c (-((n + 1 : ℕ) : ℤ)) * (b⁻¹) ^ (n + 1) * (τ⁻¹) ^ (n + 1 + 0) * negBinomCoeff K' n 0) := by
      dsimp only [annulusShiftCoeff]; simp; ring
    rw [hrew]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hpos_sum_le 0) (hneg_sum_le 0))
  · intro j hj
    have hj0 : j ≠ 0 := by omega
    have hrew : annulusShiftCoeff c b τ j =
        (∑' n : ℕ, c ((n + 1 : ℕ) : ℤ) * b ^ (n + 1) * (((n + 1).choose j : ℕ) : K') * τ ^ (n + 1 - j)) +
        (∑' n : ℕ, c (-((n + 1 : ℕ) : ℤ)) * (b⁻¹) ^ (n + 1) * (τ⁻¹) ^ (n + 1 + j) * negBinomCoeff K' n j) := by
      dsimp only [annulusShiftCoeff]; simp [hj0]
    rw [hrew]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hpos_sum_le j) (hneg_sum_le j))
  · have hconst_sum : Summable (fun j : ℕ => (if j = 0 then c 0 else 0) * z ^ j) :=
      summable_of_ne_finset_zero (s := {0}) fun j hj => by
        have hj0 : j ≠ 0 := by simpa using hj
        simp [hj0]
    obtain ⟨hpos_s, hpos_eq⟩ := annulusShift_pos_fubini hpos hb_lt1 hτ hz
    obtain ⟨hneg_s, hneg_eq⟩ := annulusShift_neg_fubini hneg hb_gt hτ hz
    have hsplit_ev : evalUnitDisc (annulusShiftCoeff c b τ) z =
        (∑' j : ℕ, (if j = 0 then c 0 else 0) * z ^ j) +
        (∑' j : ℕ, (∑' n : ℕ, c ((n + 1 : ℕ) : ℤ) * b ^ (n + 1) * (((n + 1).choose j : ℕ) : K') *
          τ ^ (n + 1 - j)) * z ^ j) +
        (∑' j : ℕ, (∑' n : ℕ, c (-((n + 1 : ℕ) : ℤ)) * (b⁻¹) ^ (n + 1) * (τ⁻¹) ^ (n + 1 + j) *
          negBinomCoeff K' n j) * z ^ j) := by
      rw [evalUnitDisc, ← hconst_sum.tsum_add hpos_s, ← (hconst_sum.add hpos_s).tsum_add hneg_s]
      congr 1; funext j
      simp only [annulusShiftCoeff, add_mul]
    rw [hsplit_ev, hpos_eq, hneg_eq, evalAnnulus]
    congr 1; congr 1
    rw [tsum_eq_single 0 (fun j hj => by simp [hj])]; simp

/-- **Theorem 5.8 (`thm:circle` — Circle Theorem over `𝔽̂₀`)** (`paper.tex` lines 696–702):
Let `A` be a branch-preserving annulus of thickness `lam > 0` with semilinear `G`-action over
`K'/K`, and let `(α, β) ⊆ (0, lam)` be a nonempty open interval.
Then there exist `γ ∈ (α, β)`, `b ∈ K'^\times` with `addVal b = γ`, a unit `τ ∈ 𝒪_{K'}^\times`,
and an induced `SemilinearOpenDisc` `D` on the residue class `Z = X₁ / b - τ` of the circle `η_γ`
(satisfying `evalUnitDisc (D.G σ) z = (b / σ b) * (τ + z) * evalAnnulus (A.eps σ) (b * (τ + z)) - σ τ`
for all `‖z‖ < 1`), such that **`D` has a `K`-point** `z₀` (hence `x₀ := b * (τ + z₀)` is a
`G`-invariant point on the circle `addVal x₀ = γ`), and Theorem 5.7 (`thm_disc`) applies to `D`! -/
theorem thm_circle {K K' : Type*}
    [NormedField K] [CharP K p] [PerfectField K] [IsUltrametricDist K]
    [NormedField K'] [CharP K' p] [Algebra K K'] [FiniteDimensional K K'] [IsGalois K K']
    [CompleteSpace K'] [IsUltrametricDist K']
    (hiso_alg : ∀ x : K, ‖algebraMap K K' x‖ = ‖x‖)
    (hiso_G : ∀ (σ : K' ≃ₐ[K] K') (x : K'), ‖σ x‖ = ‖x‖)
    {t : K} (ht : ‖t‖ = Real.exp (-1))
    (TU : TameUniformizer p K K' t)
    {lam α β : ℝ} (A : BranchPreservingAnnulus K K' lam)
    (hα_pos : 0 < α) (hαβ : α < β) (hβ_lt : β < lam) :
    ∃ (γ : ℝ) (b τ : K') (D : SemilinearOpenDisc K K'),
      α < γ ∧ γ < β ∧
      b ≠ 0 ∧ addVal b = γ ∧ ‖τ‖ = 1 ∧
      (∀ (σ : K' ≃ₐ[K] K') (z : K'), ‖z‖ < 1 →
        evalUnitDisc (D.G σ) z =
          (b / σ b) * (τ + z) * evalAnnulus (A.eps σ) (b * (τ + z)) - σ τ) ∧
      (∃ z₀ : K', D.IsKPoint z₀ ∧
        ∀ σ : K' ≃ₐ[K] K', σ (b * (τ + z₀)) =
          (b * (τ + z₀)) * evalAnnulus (A.eps σ) (b * (τ + z₀))) := by
  -- Step 1: Derive the 1-cocycle law mod `𝔪_{K'}` for `e_σ := A.eps σ 0`!
  have he_cocyc : ∀ σ τ' : K' ≃ₐ[K] K', ‖A.eps (σ * τ') 0 - σ (A.eps τ' 0) * A.eps σ 0‖ < 1 := by
    intro σ τ'
    obtain ⟨q₀, hq₀, hq₀_pos, hq₀_lt⟩ := exists_zinvp_in_Ioo (p := p) A.lam_pos
    obtain ⟨xK, hxK0, hxKn⟩ := exists_elem_norm_eq_exp_neg_zinvp (p := p) ht hq₀
    let x : K' := algebraMap K K' xK
    have hx_norm : ‖x‖ = Real.exp (-(q₀ : ℝ)) := by rw [hiso_alg, hxKn]
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact (Real.exp_pos _).ne')
    have hx_gt : Real.exp (-lam) < ‖x‖ := by rw [hx_norm]; exact Real.exp_lt_exp.mpr (by linarith)
    have hx_lt1 : ‖x‖ < 1 := by rw [hx_norm, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    have hεσ_diff : ‖evalAnnulus (A.eps σ) x - A.eps σ 0‖ < 1 :=
      norm_evalAnnulus_sub_zero_lt_one (A.coeff_pos_le σ) (A.coeff_neg_le σ) hx_gt hx_lt1
    have hεστ_diff : ‖evalAnnulus (A.eps (σ * τ')) x - A.eps (σ * τ') 0‖ < 1 :=
      norm_evalAnnulus_sub_zero_lt_one (A.coeff_pos_le (σ * τ')) (A.coeff_neg_le (σ * τ')) hx_gt hx_lt1
    have hεσ_norm : ‖evalAnnulus (A.eps σ) x‖ = 1 := by
      have hrew : evalAnnulus (A.eps σ) x = A.eps σ 0 + (evalAnnulus (A.eps σ) x - A.eps σ 0) := by ring
      rw [hrew, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [A.coeff_zero_norm σ]; exact hεσ_diff.ne'), A.coeff_zero_norm σ, max_eq_left hεσ_diff.le]
    let y : K' := x * evalAnnulus (A.eps σ) x
    have hy_norm : ‖y‖ = ‖x‖ := by dsimp only [y]; rw [norm_mul, hεσ_norm, mul_one]
    have hσετ_pos : ∀ n : ℕ, ‖σ (A.eps τ' (n : ℤ))‖ ≤ 1 := fun n => by
      rw [hiso_G]; exact A.coeff_pos_le τ' n
    have hσετ_neg : ∀ n : ℕ, ‖σ (A.eps τ' (-(n : ℤ)))‖ ≤ (Real.exp (-lam)) ^ n := fun n => by
      rw [hiso_G]; exact A.coeff_neg_le τ' n
    have hσετ_diff : ‖evalAnnulus (fun n => σ (A.eps τ' n)) y - σ (A.eps τ' 0)‖ < 1 :=
      norm_evalAnnulus_sub_zero_lt_one hσετ_pos hσετ_neg (hy_norm.symm ▸ hx_gt) (hy_norm.symm ▸ hx_lt1)
    -- Divide `A.cocycle σ τ' x hx_gt hx_lt1` by `x`:
    have hcoc_div : evalAnnulus (A.eps (σ * τ')) x =
        evalAnnulus (A.eps σ) x * evalAnnulus (fun n => σ (A.eps τ' n)) y := by
      have h := A.cocycle σ τ' x hx_gt hx_lt1
      exact mul_left_cancel₀ hx_ne (by rw [h, mul_assoc])
    have hrew : A.eps (σ * τ') 0 - σ (A.eps τ' 0) * A.eps σ 0 =
        (A.eps (σ * τ') 0 - evalAnnulus (A.eps (σ * τ')) x) +
        evalAnnulus (A.eps σ) x * (evalAnnulus (fun n => σ (A.eps τ' n)) y - σ (A.eps τ' 0)) +
        σ (A.eps τ' 0) * (evalAnnulus (A.eps σ) x - A.eps σ 0) := by
      rw [hcoc_div]; ring
    rw [hrew]
    have ht1 : ‖A.eps (σ * τ') 0 - evalAnnulus (A.eps (σ * τ')) x‖ < 1 := by
      rwa [norm_sub_rev]
    have ht2 : ‖evalAnnulus (A.eps σ) x * (evalAnnulus (fun n => σ (A.eps τ' n)) y - σ (A.eps τ' 0))‖ < 1 := by
      rw [norm_mul, hεσ_norm, one_mul]; exact hσετ_diff
    have ht3 : ‖σ (A.eps τ' 0) * (evalAnnulus (A.eps σ) x - A.eps σ 0)‖ < 1 := by
      rw [norm_mul, hiso_G, A.coeff_zero_norm τ', one_mul]; exact hεσ_diff
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ht1 ht2)) ht3)
  -- Step 2: Kill the inertia character using `exists_cocycle_killer_with_alpha`!
  obtain ⟨α₀, hα₀_ne, _, _, _, hα₀_triv⟩ :=
    exists_cocycle_killer_with_alpha (p := p) hiso_alg hiso_G ht TU
      (fun σ => A.eps σ 0) A.coeff_zero_norm he_cocyc one_pos
  -- Step 3: Shift `addVal α₀` into `(α, β)` by an element `xK ∈ K^\times` (`addVal xK ∈ ℤ[1/p]`)!
  obtain ⟨q, hq, hq_gt, hq_lt⟩ := exists_zinvp_in_Ioo (p := p) (by linarith : α - addVal α₀ < β - addVal α₀)
  obtain ⟨xK, hxK_ne, hxK_norm⟩ := exists_elem_norm_eq_exp_neg_zinvp (p := p) ht hq
  let b : K' := α₀ * algebraMap K K' xK
  have hb_ne : b ≠ 0 := mul_ne_zero hα₀_ne ((map_ne_zero (algebraMap K K')).mpr hxK_ne)
  have hγ_eq : addVal b = addVal α₀ + (q : ℝ) := by
    dsimp only [b]
    rw [addVal_mul hα₀_ne ((map_ne_zero (algebraMap K K')).mpr hxK_ne)]
    have hxq : addVal (algebraMap K K' xK) = (q : ℝ) :=
      ((norm_eq_exp_neg_iff _).mp (by rw [hiso_alg, hxK_norm])).2
    rw [hxq]
  let γ : ℝ := addVal b
  have hαγ : α < γ := by dsimp only [γ]; linarith
  have hγβ : γ < β := by dsimp only [γ]; linarith
  have hb_norm : ‖b‖ = Real.exp (-γ) := norm_eq_exp_neg_addVal hb_ne
  have hb_gt : Real.exp (-lam) < ‖b‖ := by rw [hb_norm]; exact Real.exp_lt_exp.mpr (by linarith)
  have hb_lt1 : ‖b‖ < 1 := by rw [hb_norm, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  -- `b / σ b = α₀ / σ α₀`, so `b` still kills inertia!
  have hb_triv : ∀ σ : K' ≃ₐ[K] K', (∀ x : K', ‖x‖ ≤ 1 → ‖σ x - x‖ < 1) →
      ‖A.eps σ 0 * (b / σ b) - 1‖ < 1 := by
    intro σ hσI
    have hq_eq : b / σ b = α₀ / σ α₀ := by
      dsimp only [b]
      rw [map_mul, AlgEquiv.commutes]
      have hax_ne : algebraMap K K' xK ≠ 0 := (map_ne_zero (algebraMap K K')).mpr hxK_ne
      have hσα₀_ne : σ α₀ ≠ 0 := (map_ne_zero σ).mpr hα₀_ne
      field_simp [hax_ne, hσα₀_ne]
    rw [hq_eq]
    exact hα₀_triv σ hσI
  -- Step 4: Hilbert's Theorem 90 gives a fixed point `τ ∈ 𝒪_{K'}^\times` (`‖τ‖ = 1`)!
  obtain ⟨τ, hτ_norm, hτ_fix⟩ :=
    exists_unit_hilbert90_of_inertia_trivial hiso_G (fun σ => A.eps σ 0) A.coeff_zero_norm he_cocyc
      hb_ne hb_triv
  have hτ_ne : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ_norm]; norm_num)
  -- Step 5: Construct the induced `SemilinearOpenDisc` `D` on `Z = X₁ / b - τ`!
  let cShift : (K' ≃ₐ[K] K') → ℕ → K' := fun σ => annulusShiftCoeff (A.eps σ) b τ
  let G_disc : (K' ≃ₐ[K] K') → ℕ → K' := fun σ j =>
    match j with
    | 0 => (b / σ b) * τ * cShift σ 0 - σ τ
    | j + 1 => (b / σ b) * (τ * cShift σ (j + 1) + cShift σ j)
  have hshift_props : ∀ σ : K' ≃ₐ[K] K',
      let r : ℝ := max ‖b‖ (Real.exp (-lam) / ‖b‖)
      r < 1 ∧ ‖cShift σ 0 - A.eps σ 0‖ ≤ r ∧
      (∀ j : ℕ, 1 ≤ j → ‖cShift σ j‖ ≤ r) ∧
      (∀ z : K', ‖z‖ < 1 → evalUnitDisc (cShift σ) z = evalAnnulus (A.eps σ) (b * (τ + z))) := fun σ =>
    evalUnitDisc_annulusShiftCoeff (A.coeff_pos_le σ) (A.coeff_neg_le σ) hb_gt hb_lt1 hτ_norm
  have hbq_norm : ∀ σ : K' ≃ₐ[K] K', ‖b / σ b‖ = 1 := fun σ => by
    rw [norm_div, hiso_G, div_self (norm_ne_zero_iff.mpr hb_ne)]
  have hc0_norm : ∀ σ : K' ≃ₐ[K] K', ‖cShift σ 0‖ = 1 := fun σ => by
    have hsp := hshift_props σ
    have hlt : ‖cShift σ 0 - A.eps σ 0‖ < 1 := hsp.2.1.trans_lt hsp.1
    have hrew : cShift σ 0 = A.eps σ 0 + (cShift σ 0 - A.eps σ 0) := by ring
    rw [hrew, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [A.coeff_zero_norm σ]; exact hlt.ne'), A.coeff_zero_norm σ, max_eq_left hlt.le]
  have hG0_lt1 : ∀ σ : K' ≃ₐ[K] K', ‖G_disc σ 0‖ < 1 := fun σ => by
    have hsp := hshift_props σ
    have h1 : ‖(b / σ b) * τ * A.eps σ 0 - σ τ‖ < 1 := by
      have hrew : (b / σ b) * τ * A.eps σ 0 - σ τ = σ τ * (A.eps σ 0 * ((b * τ) / σ (b * τ)) - 1) := by
        have hmul : σ (b * τ) = σ b * σ τ := map_mul σ b τ
        rw [hmul]
        have hσb_ne : σ b ≠ 0 := (map_ne_zero σ).mpr hb_ne
        have hστ_ne : σ τ ≠ 0 := (map_ne_zero σ).mpr hτ_ne
        field_simp [hσb_ne, hστ_ne]
      rw [hrew, norm_mul, hiso_G, hτ_norm, one_mul]
      exact hτ_fix σ
    have hrew : G_disc σ 0 = ((b / σ b) * τ * A.eps σ 0 - σ τ) + (b / σ b) * τ * (cShift σ 0 - A.eps σ 0) := by
      dsimp only [G_disc]; ring
    rw [hrew]
    have h2 : ‖(b / σ b) * τ * (cShift σ 0 - A.eps σ 0)‖ < 1 := by
      rw [norm_mul, norm_mul, hbq_norm, hτ_norm, one_mul, one_mul]
      exact hsp.2.1.trans_lt hsp.1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)
  have hG1_eq1 : ∀ σ : K' ≃ₐ[K] K', ‖G_disc σ 1‖ = 1 := fun σ => by
    have hsp := hshift_props σ
    dsimp only [G_disc]
    rw [norm_mul, hbq_norm, one_mul]
    have hlt : ‖τ * cShift σ 1‖ < ‖cShift σ 0‖ := by
      rw [norm_mul, hτ_norm, one_mul, hc0_norm σ]
      exact (hsp.2.2.1 1 le_rfl).trans_lt hsp.1
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le, hc0_norm σ]
  have hG_le1 : ∀ σ n, ‖G_disc σ n‖ ≤ 1 := fun σ n => by
    rcases n with _ | n
    · exact (hG0_lt1 σ).le
    · have hsp := hshift_props σ
      dsimp only [G_disc]
      rw [norm_mul, hbq_norm, one_mul]
      have h1 : ‖τ * cShift σ (n + 1)‖ ≤ 1 := by
        rw [norm_mul, hτ_norm, one_mul]
        exact (hsp.2.2.1 (n + 1) (Nat.succ_pos n)).trans hsp.1.le
      have h2 : ‖cShift σ n‖ ≤ 1 := by
        rcases n with _ | m
        · exact (hc0_norm σ).le
        · exact (hsp.2.2.1 (m + 1) (Nat.succ_pos m)).trans hsp.1.le
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  -- Evaluation formula: `evalUnitDisc (G_disc σ) z = (b / σ b) * (τ + z) * evalAnnulus (A.eps σ) (b * (τ + z)) - σ τ`!
  have hG_eval : ∀ (σ : K' ≃ₐ[K] K') (z : K'), ‖z‖ < 1 →
      evalUnitDisc (G_disc σ) z =
        (b / σ b) * (τ + z) * evalAnnulus (A.eps σ) (b * (τ + z)) - σ τ := by
    intro σ z hz
    have hc_le1 : ∀ n, ‖cShift σ n‖ ≤ 1 := fun n => by
      rcases n with _ | m
      · exact (hc0_norm σ).le
      · exact ((hshift_props σ).2.2.1 (m + 1) (Nat.succ_pos m)).trans (hshift_props σ).1.le
    have hsum_c := summable_evalUnitDisc hc_le1 hz
    have hsum_G := summable_evalUnitDisc (hG_le1 σ) hz
    rw [← (hshift_props σ).2.2.2 z hz, evalUnitDisc, hsum_G.tsum_eq_zero_add]
    have hG_tail : (∑' n : ℕ, G_disc σ (n + 1) * z ^ (n + 1)) =
        (b / σ b) * (τ * (evalUnitDisc (cShift σ) z - cShift σ 0) + z * evalUnitDisc (cShift σ) z) := by
      have h1 : evalUnitDisc (cShift σ) z - cShift σ 0 =
          ∑' n : ℕ, cShift σ (n + 1) * z ^ (n + 1) := by
        rw [evalUnitDisc, hsum_c.tsum_eq_zero_add]; simp
      have h2 : z * evalUnitDisc (cShift σ) z = ∑' n : ℕ, cShift σ n * z ^ (n + 1) := by
        rw [evalUnitDisc, ← tsum_mul_left]
        congr 1; funext n; rw [pow_succ]; ring
      have hs1 : Summable (fun n : ℕ => τ * (cShift σ (n + 1) * z ^ (n + 1))) :=
        (hsum_c.comp_injective Nat.succ_injective).mul_left τ
      have hs2 : Summable (fun n : ℕ => cShift σ n * z ^ (n + 1)) := by
        have h := hsum_c.mul_right z
        have heq : (fun n : ℕ => cShift σ n * z ^ n * z) = (fun n : ℕ => cShift σ n * z ^ (n + 1)) := by
          funext n; rw [pow_succ]; ring
        rwa [heq] at h
      rw [h1, h2, ← tsum_mul_left, ← hs1.tsum_add hs2, ← tsum_mul_left]
      congr 1; funext n
      dsimp only [G_disc]
      ring
    rw [hG_tail]
    dsimp only [G_disc]
    simp only [pow_zero, mul_one]
    ring
  -- Construct `D : SemilinearOpenDisc K K'`!
  let D : SemilinearOpenDisc K K' :=
    { G := G_disc
      coeff_le_one := hG_le1
      coeff_zero_lt_one := hG0_lt1
      coeff_one_eq_one := hG1_eq1
      cocycle := fun σ τ' z hz => by
        have hGσ_lt1 : ‖evalUnitDisc (G_disc σ) z‖ < 1 :=
          norm_evalUnitDisc_lt_one (hG_le1 σ) (hG0_lt1 σ) hz
        -- Apply `evalUnitDisc_map_apply` to relate `mapSeriesCoeff σ (G_disc τ')` to `A.cocycle`!
        have hσ_inv : ∀ w : K', ‖w‖ < 1 →
            evalUnitDisc (mapSeriesCoeff σ (G_disc τ')) w =
              σ (evalUnitDisc (G_disc τ') (σ.symm w)) := fun w hw => by
          have hsymm_lt1 : ‖σ.symm w‖ < 1 := by
            have := hiso_G σ.symm w; rwa [this]
          rw [evalUnitDisc_map_apply hiso_G σ (hG_le1 τ') hsymm_lt1, σ.apply_symm_apply]
        rw [hG_eval (σ * τ') z hz, hσ_inv _ hGσ_lt1]
        have hsymm_Gσ_lt1 : ‖σ.symm (evalUnitDisc (G_disc σ) z)‖ < 1 := by
          have := hiso_G σ.symm (evalUnitDisc (G_disc σ) z); rwa [this]
        have hσ_ev : σ (b / τ' b * (τ + σ.symm (evalUnitDisc (G_disc σ) z)) *
            evalAnnulus (A.eps τ') (b * (τ + σ.symm (evalUnitDisc (G_disc σ) z))) - τ' τ) =
            σ b / σ (τ' b) * (σ τ + evalUnitDisc (G_disc σ) z) *
            σ (evalAnnulus (A.eps τ') (b * (τ + σ.symm (evalUnitDisc (G_disc σ) z)))) - σ (τ' τ) := by
          rw [map_sub, map_mul, map_mul, map_div₀, map_add, σ.apply_symm_apply]
        rw [hG_eval τ' _ hsymm_Gσ_lt1, hσ_ev]
        -- Simplify `σ (b * (τ + σ.symm (G_disc σ z)))`!
        have harg : σ (b * (τ + σ.symm (evalUnitDisc (G_disc σ) z))) =
            (b * (τ + z)) * evalAnnulus (A.eps σ) (b * (τ + z)) := by
          rw [map_mul, map_add, σ.apply_symm_apply, hG_eval σ z hz]
          have hσb_ne : σ b ≠ 0 := (map_ne_zero σ).mpr hb_ne
          field_simp [hσb_ne]
          ring
        -- Commute `σ` with `evalAnnulus (A.eps τ')`!
        have hτz_norm : ‖τ + z‖ = 1 := by
          rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hτ_norm]; exact hz.ne'),
            hτ_norm, max_eq_left hz.le]
        have hx_norm : ‖b * (τ + z)‖ = ‖b‖ := by rw [norm_mul, hτz_norm, mul_one]
        have hx_gt : Real.exp (-lam) < ‖b * (τ + z)‖ := hx_norm.symm ▸ hb_gt
        have hx_lt1 : ‖b * (τ + z)‖ < 1 := hx_norm.symm ▸ hb_lt1
        have hεσ_norm : ‖evalAnnulus (A.eps σ) (b * (τ + z))‖ = 1 := by
          have hd := norm_evalAnnulus_sub_zero_lt_one (A.coeff_pos_le σ) (A.coeff_neg_le σ) hx_gt hx_lt1
          have hrew : evalAnnulus (A.eps σ) (b * (τ + z)) =
              A.eps σ 0 + (evalAnnulus (A.eps σ) (b * (τ + z)) - A.eps σ 0) := by ring
          rw [hrew, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
            (by rw [A.coeff_zero_norm σ]; exact hd.ne'), A.coeff_zero_norm σ, max_eq_left hd.le]
        have hy_gt : Real.exp (-lam) < ‖b * (τ + σ.symm (evalUnitDisc (G_disc σ) z))‖ := by
          rw [← hiso_G σ, harg, norm_mul, hεσ_norm, mul_one]; exact hx_gt
        have hy_lt1 : ‖b * (τ + σ.symm (evalUnitDisc (G_disc σ) z))‖ < 1 := by
          rw [← hiso_G σ, harg, norm_mul, hεσ_norm, mul_one]; exact hx_lt1
        have hσ_ann : σ (evalAnnulus (A.eps τ') (b * (τ + σ.symm (evalUnitDisc (G_disc σ) z)))) =
            evalAnnulus (fun n => σ (A.eps τ' n))
              ((b * (τ + z)) * evalAnnulus (A.eps σ) (b * (τ + z))) := by
          have hcont : Continuous σ := (Isometry.of_dist_eq fun x y => by
            rw [dist_eq_norm, dist_eq_norm, ← map_sub, hiso_G]).continuous
          have hp_s := summable_evalAnnulus_pos (A.coeff_pos_le τ') hy_lt1
          have hn_s := summable_evalAnnulus_neg (A.coeff_neg_le τ') hy_gt
          rw [evalAnnulus, evalAnnulus, map_add, map_add]
          congr 1
          · congr 1
            have ht1 := (hp_s.hasSum.map σ.toAddMonoidHom hcont).tsum_eq
            change σ.toAddMonoidHom (∑' n : ℕ, _) = _
            rw [← ht1]
            congr 1; funext n
            simp [map_mul, map_pow, harg]
          · have ht2 := (hn_s.hasSum.map σ.toAddMonoidHom hcont).tsum_eq
            change σ.toAddMonoidHom (∑' n : ℕ, _) = _
            rw [← ht2]
            congr 1; funext n
            change σ (A.eps τ' (-((n + 1 : ℕ) : ℤ)) *
                (b * (τ + σ.symm (evalUnitDisc (G_disc σ) z)))⁻¹ ^ (n + 1)) = _
            rw [map_mul, map_pow, map_inv₀, harg]
        rw [hσ_ann, hG_eval σ z hz]
        have hcoc := A.cocycle σ τ' (b * (τ + z)) hx_gt hx_lt1
        have hσb_ne : σ b ≠ 0 := (map_ne_zero σ).mpr hb_ne
        have hστb_ne : σ (τ' b) ≠ 0 := (map_ne_zero σ).mpr ((map_ne_zero τ').mpr hb_ne)
        change (b / σ (τ' b)) * (τ + z) * evalAnnulus (A.eps (σ * τ')) (b * (τ + z)) - σ (τ' τ) =
          σ b / σ (τ' b) * (σ τ + ((b / σ b) * (τ + z) * evalAnnulus (A.eps σ) (b * (τ + z)) - σ τ)) *
            evalAnnulus (fun n => σ (A.eps τ' n)) ((b * (τ + z)) * evalAnnulus (A.eps σ) (b * (τ + z))) -
          σ (τ' τ)
        have hstep1 : σ b / σ (τ' b) *
            (σ τ + ((b / σ b) * (τ + z) * evalAnnulus (A.eps σ) (b * (τ + z)) - σ τ)) *
            evalAnnulus (fun n => σ (A.eps τ' n)) ((b * (τ + z)) * evalAnnulus (A.eps σ) (b * (τ + z))) =
            (σ (τ' b))⁻¹ * ((b * (τ + z) * evalAnnulus (A.eps σ) (b * (τ + z))) *
              evalAnnulus (fun n => σ (A.eps τ' n)) ((b * (τ + z)) * evalAnnulus (A.eps σ) (b * (τ + z)))) := by
          field_simp [hσb_ne, hστb_ne]
          ring
        rw [hstep1, ← hcoc]
        field_simp [hστb_ne] }
  -- Step 6: Apply Theorem 5.6(1) (`thm_descent_exists_KPoint`) to `D`!
  obtain ⟨z₀, hz₀⟩ := thm_descent_exists_KPoint (p := p) hiso_alg hiso_G ht TU D
  refine ⟨γ, b, τ, D, hαγ, hγβ, hb_ne, rfl, hτ_norm, hG_eval, z₀, hz₀, fun σ => ?_⟩
  have h1 := hz₀.2 σ
  rw [hG_eval σ z₀ hz₀.1] at h1
  have hσb_ne : σ b ≠ 0 := (map_ne_zero σ).mpr hb_ne
  rw [map_mul, map_add, h1]
  field_simp [hσb_ne]
  ring

end TheoremCircle

/-! ## Section 5.12: Theorem 5.9 (`thm:pole`) — The Pole Theorem with v5 Affine-Coordinate Proximity -/

section TheoremPole

variable {p : ℕ} [Fact p.Prime]

/-- **Polar finite peeling (`paper.tex` line 705)**:
Every polynomial `F ∈ L'[Y]` with `F.coeff 0 = 0` over a perfect field `L'` of characteristic `p`
decomposes as `F = wp p P + T` where `P.coeff 0 = 0`, `T.coeff 0 = 0`, and every nonzero term of
`T` has degree NOT divisible by `p` (`∀ k ∈ T.support, ¬ p ∣ k`). -/
theorem poly_peeling_unweighted {L' : Type*} [Field L'] [CharP L' p] [PerfectField L']
    (F : Polynomial L') (hF0 : F.coeff 0 = 0) :
    ∃ P T : Polynomial L', P.coeff 0 = 0 ∧ T.coeff 0 = 0 ∧
      (∀ k ∈ T.support, ¬ p ∣ k) ∧ F = wp p P + T := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  have : CharP (Polynomial L') p := Polynomial.charP
  -- Strong induction on `n = F.natDegree`!
  suffices hall : ∀ n : ℕ, ∀ G : Polynomial L', G.natDegree ≤ n → G.coeff 0 = 0 →
      ∃ P T : Polynomial L', P.coeff 0 = 0 ∧ T.coeff 0 = 0 ∧
        (∀ k ∈ T.support, ¬ p ∣ k) ∧ G = wp p P + T from
    hall F.natDegree F le_rfl hF0
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hG_deg hG0
    by_cases hG_zero : G = 0
    · exact ⟨0, 0, by simp, by simp, by simp, by simp [hG_zero, wp_zero]⟩
    · let d := G.natDegree
      have hd_pos : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        have hlead : G.coeff d = 0 := by rw [hd0]; exact hG0
        exact hG_zero (Polynomial.leadingCoeff_eq_zero.mp hlead)
      let c := G.coeff d
      let G_lo : Polynomial L' := G - Polynomial.monomial d c
      have hGlo_deg : G_lo.natDegree < d := by
        by_cases hlo0 : G_lo = 0
        · rw [hlo0, Polynomial.natDegree_zero]; exact hd_pos
        · rw [Polynomial.natDegree_lt_iff_degree_lt hlo0]
          rw [Polynomial.degree_lt_iff_coeff_zero]
          intro m hm
          simp only [G_lo, Polynomial.coeff_sub, Polynomial.coeff_monomial, Finsupp.single_apply]
          by_cases hmd : d = m
          · subst hmd; simp [c]
          · have hgt : G.natDegree < m := by omega
            simp [hmd, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      have hGlo0 : G_lo.coeff 0 = 0 := by
        simp [G_lo, Polynomial.coeff_monomial, hd_pos.ne', hG0]
      have hd_sub_lt : d - 1 < n := lt_of_lt_of_le (Nat.sub_lt hd_pos Nat.one_pos) hG_deg
      by_cases hdvd : p ∣ d
      · -- Peel `c * Y^d = wp p (c^{1/p} * Y^{d/p}) + c^{1/p} * Y^{d/p}` where `d/p < d`!
        let m := d / p
        have hdm : m * p = d := Nat.div_mul_cancel hdvd
        have hm_pos : 0 < m :=
          Nat.pos_of_ne_zero fun hm0 => by
            rw [hm0, zero_mul] at hdm
            exact hd_pos.ne' hdm.symm
        have hm_lt : m < d := by
          have h1 : m * 1 < m * p := Nat.mul_lt_mul_of_pos_left hp_gt1 hm_pos
          rw [mul_one, hdm] at h1
          exact h1
        let a : L' := (frobeniusEquiv L' p).symm c
        have ha_pow : a ^ p = c := (frobeniusEquiv L' p).apply_symm_apply c
        let G_next : Polynomial L' := G_lo + Polynomial.monomial m a
        have hGnext_deg : G_next.natDegree ≤ d - 1 := by
          have h1 : G_lo.natDegree ≤ d - 1 := Nat.le_sub_one_of_lt hGlo_deg
          have h2 : m ≤ d - 1 := Nat.le_sub_one_of_lt hm_lt
          exact (Polynomial.natDegree_add_le _ _).trans
            (max_le h1 ((Polynomial.natDegree_monomial_le a).trans h2))
        have hGnext0 : G_next.coeff 0 = 0 := by
          simp [G_next, hGlo0, Polynomial.coeff_monomial, hm_pos.ne']
        obtain ⟨P, T, hP0, hT0, hT_supp, hGnext_eq⟩ :=
          ih (d - 1) hd_sub_lt G_next hGnext_deg hGnext0
        let P' : Polynomial L' := P + Polynomial.monomial m a
        have hP'0 : P'.coeff 0 = 0 := by
          simp [P', hP0, Polynomial.coeff_monomial, hm_pos.ne']
        refine ⟨P', T, hP'0, hT0, hT_supp, ?_⟩
        have hwp_mon : wp p (Polynomial.monomial m a) =
            Polynomial.monomial d c - Polynomial.monomial m a := by
          change (Polynomial.monomial m a) ^ p - Polynomial.monomial m a = _
          rw [Polynomial.monomial_pow, ha_pow, hdm]
        have hG_eq : G = G_next + (Polynomial.monomial d c - Polynomial.monomial m a) := by
          dsimp only [G_next, G_lo]; ring
        rw [hG_eq, hGnext_eq, ← hwp_mon, wp_add]
        ring
      · -- `p ∤ d`: keep `c * Y^d` in `T` and recurse on `G_lo`!
        obtain ⟨P, T, hP0, hT0, hT_supp, hGlo_eq⟩ :=
          ih (d - 1) hd_sub_lt G_lo (Nat.le_sub_one_of_lt hGlo_deg) hGlo0
        let T' : Polynomial L' := T + Polynomial.monomial d c
        have hT'0 : T'.coeff 0 = 0 := by
          simp [T', hT0, Polynomial.coeff_monomial, hd_pos.ne']
        have hT'_supp : ∀ k ∈ T'.support, ¬ p ∣ k := by
          intro k hk
          rw [Polynomial.mem_support_iff] at hk
          simp only [T', Polynomial.coeff_add, Polynomial.coeff_monomial, Finsupp.single_apply] at hk
          by_cases hdk : d = k
          · subst hdk; exact hdvd
          · simp only [hdk, ↓reduceIte, add_zero] at hk
            exact hT_supp k (Polynomial.mem_support_iff.mpr hk)
        refine ⟨P, T', hP0, hT'0, hT'_supp, ?_⟩
        have hG_eq : G = G_lo + Polynomial.monomial d c := by dsimp only [G_lo]; ring
        rw [hG_eq, hGlo_eq]
        ring

/-- Negative-exponent perturbation bound (first order):
`‖(1 + u)⁻¹ ^ k - 1‖ ≤ ‖u‖` for all `k : ℕ` and `‖u‖ < 1`. -/
theorem norm_one_add_inv_pow_sub_one_le {L' : Type*} [NormedField L'] [IsUltrametricDist L']
    {u : L'} (hu : ‖u‖ < 1) (k : ℕ) :
    ‖(1 + u)⁻¹ ^ k - 1‖ ≤ ‖u‖ := by
  have h1u_norm : ‖(1 : L') + u‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hu.ne'),
      norm_one, max_eq_left hu.le]
  have h1u_ne : (1 : L') + u ≠ 0 := norm_ne_zero_iff.mp (by rw [h1u_norm]; norm_num)
  have hrew : (1 + u)⁻¹ ^ k - 1 = (1 - (1 + u) ^ k) / (1 + u) ^ k := by
    rw [inv_pow]
    field_simp [pow_ne_zero k h1u_ne]
  rw [hrew, norm_div, norm_pow, h1u_norm, one_pow, div_one, norm_sub_rev]
  exact norm_one_add_pow_sub_one_le hu.le k

/-- **Negative-exponent perturbation bound (second order, `paper.tex` line 713)**:
`‖(1 + u)⁻¹ ^ k - (1 - (k : L') * u)‖ ≤ ‖u‖ ^ 2` for all `k : ℕ` and `‖u‖ < 1`,
justifying the polar derivative coefficient `β_j = ∑_k (-k) ã_{j, -k} x^{-k}`! -/
theorem norm_one_add_inv_pow_sub_linear_le {L' : Type*} [NormedField L'] [IsUltrametricDist L']
    {u : L'} (hu : ‖u‖ < 1) (k : ℕ) :
    ‖(1 + u)⁻¹ ^ k - (1 - (k : L') * u)‖ ≤ ‖u‖ ^ 2 := by
  have h1u_norm : ‖(1 : L') + u‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hu.ne'),
      norm_one, max_eq_left hu.le]
  have h1u_ne : (1 : L') + u ≠ 0 := norm_ne_zero_iff.mp (by rw [h1u_norm]; norm_num)
  have hrew : (1 + u)⁻¹ ^ k - (1 - (k : L') * u) =
      (1 - (1 - (k : L') * u) * (1 + u) ^ k) / (1 + u) ^ k := by
    rw [inv_pow]
    field_simp [pow_ne_zero k h1u_ne]
  rw [hrew, norm_div, norm_pow, h1u_norm, one_pow, div_one]
  let R : L' := (1 + u) ^ k - 1 - (k : L') * u
  have hR_le : ‖R‖ ≤ ‖u‖ ^ 2 := norm_one_add_pow_sub_linear_le hu.le k
  have hnum : 1 - (1 - (k : L') * u) * (1 + u) ^ k =
      ((k : L') * u) ^ 2 - (1 - (k : L') * u) * R := by
    dsimp only [R]; ring
  rw [hnum]
  have ht1 : ‖((k : L') * u) ^ 2‖ ≤ ‖u‖ ^ 2 := by
    rw [norm_pow, norm_mul]
    calc (‖(k : L')‖ * ‖u‖) ^ 2 ≤ (1 * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (Section5.norm_natCast_le_one k) (norm_nonneg u)) 2
      _ = ‖u‖ ^ 2 := by ring
  have ht2 : ‖(1 - (k : L') * u) * R‖ ≤ ‖u‖ ^ 2 := by
    have h1ku : ‖1 - (k : L') * u‖ ≤ 1 := by
      refine (norm_sub_le_max_ultra _ _).trans (max_le (by simp) ?_)
      rw [norm_mul]
      calc ‖(k : L')‖ * ‖u‖ ≤ 1 * 1 := mul_le_mul (Section5.norm_natCast_le_one k) hu.le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [norm_mul]
    calc ‖1 - (k : L') * u‖ * ‖R‖ ≤ 1 * ‖u‖ ^ 2 :=
          mul_le_mul h1ku hR_le (norm_nonneg _) zero_le_one
      _ = ‖u‖ ^ 2 := one_mul _
  exact (norm_sub_le_max_ultra _ _).trans (max_le ht1 ht2)

/-- For any `g : OpenDiscAnalytic F ρ₀` with zero constant term `g.coeff 0 = 0` and ANY `ε > 0`,
there exists a threshold `R > ρ₀` such that `∀ x : F, ‖x‖ ≤ exp (-R) → ‖g.eval x‖ < ε`!
Used in Theorem 5.9 for BOTH the v5 affine coordinates `u_k(T)` (`ε = exp (-γ₁)`) and
the regular remainders `r_j(T)` (`ε = 1`)! -/
theorem OpenDiscAnalytic.eventually_norm_lt_of_coeff_zero {F : Type*}
    [NormedField F] [CompleteSpace F] [IsUltrametricDist F]
    {ρ₀ : ℝ} (g : OpenDiscAnalytic F ρ₀) (hg0 : g.coeff 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ρ₀ < R ∧ ∀ x : F, ‖x‖ ≤ Real.exp (-R) → ‖g.eval x‖ < ε := by
  let ρ₁ : ℝ := ρ₀ + 1
  let gT : TateAlgebra F ρ₁ := g.toTateAlgebra (by dsimp only [ρ₁]; linarith)
  let M : ℝ := ‖gT‖ + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith [norm_nonneg gT]
  let R : ℝ := max (ρ₁ + 1) (ρ₁ + Real.log (M / ε) + 1)
  have hR_gt_ρ₁ : ρ₁ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨R, by linarith, fun x hx => ?_⟩
  have hx_lt : ‖x‖ < Real.exp (-ρ₀) := hx.trans_lt (Real.exp_lt_exp.mpr (by linarith))
  have hsum := g.summable_eval hx_lt
  rw [OpenDiscAnalytic.eval, hsum.tsum_eq_zero_add, hg0, zero_mul, zero_add]
  have hle : ‖∑' n : ℕ, g.coeff (n + 1) * x ^ (n + 1)‖ ≤ ‖gT‖ * Real.exp (-(R - ρ₁)) := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n => ?_
    rw [norm_mul, norm_pow]
    have hterm : ‖g.coeff (n + 1)‖ * (Real.exp (-ρ₁)) ^ (n + 1) ≤ ‖gT‖ :=
      TateAlgebra.term_le_gaussNorm gT (n + 1)
    have hq_le1 : Real.exp (-(R - ρ₁)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    have hpow_le : ‖x‖ ^ (n + 1) ≤ (Real.exp (-ρ₁)) ^ (n + 1) * Real.exp (-(R - ρ₁)) := by
      calc ‖x‖ ^ (n + 1) ≤ (Real.exp (-R)) ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg x) hx _
        _ = (Real.exp (-ρ₁) * Real.exp (-(R - ρ₁))) ^ (n + 1) := by
            congr 1; rw [← Real.exp_add]; congr 1; ring
        _ = (Real.exp (-ρ₁)) ^ (n + 1) * (Real.exp (-(R - ρ₁))) ^ (n + 1) := mul_pow _ _ _
        _ ≤ (Real.exp (-ρ₁)) ^ (n + 1) * (Real.exp (-(R - ρ₁))) ^ 1 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (Real.exp_pos _).le hq_le1 (Nat.succ_pos n)) (by positivity)
        _ = (Real.exp (-ρ₁)) ^ (n + 1) * Real.exp (-(R - ρ₁)) := by rw [pow_one]
    calc ‖g.coeff (n + 1)‖ * ‖x‖ ^ (n + 1)
        ≤ ‖g.coeff (n + 1)‖ * ((Real.exp (-ρ₁)) ^ (n + 1) * Real.exp (-(R - ρ₁))) :=
          mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
      _ = (‖g.coeff (n + 1)‖ * (Real.exp (-ρ₁)) ^ (n + 1)) * Real.exp (-(R - ρ₁)) := by ring
      _ ≤ ‖gT‖ * Real.exp (-(R - ρ₁)) := mul_le_mul_of_nonneg_right hterm (Real.exp_pos _).le
  have hexp_lt : Real.exp (-(R - ρ₁)) < ε / M := by
    have h1 : Real.log (M / ε) < R - ρ₁ := by
      linarith [le_max_right (ρ₁ + 1) (ρ₁ + Real.log (M / ε) + 1)]
    have hdiv_pos : 0 < M / ε := by positivity
    rw [lt_div_iff₀ hM_pos]
    calc Real.exp (-(R - ρ₁)) * M = Real.exp (-(R - ρ₁)) * (M / ε) * ε := by
          field_simp [hε.ne']
      _ = Real.exp (-(R - ρ₁) + Real.log (M / ε)) * ε := by
          rw [Real.exp_add, Real.exp_log hdiv_pos]
      _ < Real.exp 0 * ε := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by linarith)) hε
      _ = ε := by rw [Real.exp_zero, one_mul]
  calc ‖∑' n : ℕ, g.coeff (n + 1) * x ^ (n + 1)‖
      ≤ ‖gT‖ * Real.exp (-(R - ρ₁)) := hle
    _ ≤ M * Real.exp (-(R - ρ₁)) := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (Real.exp_pos _).le
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hexp_lt hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Helper: `f a ≤ s.fold max b f` for every `a ∈ s`. -/
theorem le_fold_max_of_mem {α : Type*} {s : Finset α} {b : ℝ} {f : α → ℝ} {a : α}
    (ha : a ∈ s) : f a ≤ s.fold max b f := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.notMem_empty a ha).elim
  | insert x s hx ih =>
    rw [Finset.fold_insert hx]
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact le_max_left _ _
    · exact (ih has).trans (le_max_right _ _)

/-- **Theorem 5.9 (`thm:pole` — Pole Theorem over `𝔽̂₀` WITH v5 Affine-Coordinate Proximity)**
(`paper.tex` lines 704–714):
Let `Pt` be the `K`-points `C(K)` of a smooth projective curve `C ⊆ ℙ^M_K`, parametrized near
`P ∈ C(K)` by a local parameter `T_val` on `{x ∈ K | ‖x‖ < exp (-ρ₀)}` (`pt_inj`), with affine
coordinates `u_coord k` (`0 ≤ k ≤ M`) expressed by implicit-function-theorem convergent power
series `u_series k : OpenDiscAnalytic K ρ₀` with zero constant term `(u_series k).coeff 0 = 0`.
Let `L'/K` be finite (with `TateResidueTrace p K L' t`), and let `f₁, ..., f_N : Pt → L'` have
Laurent expansions at `P` modulo `℘(L')`:
`f_j(pt x) ≡ c_j + polar_j(x⁻¹) + r_j(x) (mod ℘(L'))` (`(polar_j).coeff 0 = 0`, `(r_j).coeff 0 = 0`),
such that after polar finite peeling (`polar_j = wp p P_j + T_j`, `T_j` supported on `p ∤ k`),
for EVERY `j : Fin N`, either `T_j ≠ 0` or `c_j ∉ ℘(L')`.

Then for EVERY `γ₁ : ℝ` and EVERY finite set `B : Finset Pt`, there exists `w : Pt` such that:
1. `w ∉ B`,
2. `T_val w ≠ 0 ∧ γ₁ < addVal (T_val w)` (i.e. `v(T(w)) > γ₁`),
3. **v5 affine-coordinate proximity**: `∀ k : Fin (M + 1), ‖u_coord k w‖ < Real.exp (-γ₁)`
   (equivalently `u_coord k w = 0 ∨ γ₁ < addVal (u_coord k w)`, i.e. `v(u_k(w)) > γ₁` for all `0 ≤ k ≤ M`!),
4. `∀ j : Fin N, ¬ InWP p (f j w)`! -/
theorem thm_pole {K L' Pt : Type*}
    [NormedField K] [CharP K p] [PerfectField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedField L'] [CharP L' p] [Algebra K L'] [FiniteDimensional K L']
    [CompleteSpace L'] [IsUltrametricDist L'] [Algebra (ZMod p) L']
    {t : K} (T_tate : TateResidueTrace p K L' t)
    {M N : ℕ} {ρ₀ : ℝ}
    (pt : {x : K // ‖x‖ < Real.exp (-ρ₀)} → Pt)
    (pt_inj : Function.Injective pt)
    (T_val : Pt → K)
    (hT_val : ∀ x : {x : K // ‖x‖ < Real.exp (-ρ₀)}, T_val (pt x) = x.1)
    (u_coord : Fin (M + 1) → Pt → K)
    (u_series : Fin (M + 1) → OpenDiscAnalytic K ρ₀)
    (hu_zero : ∀ k : Fin (M + 1), (u_series k).coeff 0 = 0)
    (hu_eq : ∀ (k : Fin (M + 1)) (x : {x : K // ‖x‖ < Real.exp (-ρ₀)}),
      u_coord k (pt x) = (u_series k).eval x.1)
    (f : Fin N → Pt → L')
    (c : Fin N → L')
    (T_polar : Fin N → Polynomial L')
    (hT_zero : ∀ j : Fin N, (T_polar j).coeff 0 = 0)
    (hT_supp : ∀ j : Fin N, ∀ k ∈ (T_polar j).support, ¬ p ∣ k)
    (r_ser : Fin N → OpenDiscAnalytic L' ρ₀)
    (hr_zero : ∀ j : Fin N, (r_ser j).coeff 0 = 0)
    (hf_laurent : ∀ (j : Fin N) (x : {x : K // ‖x‖ < Real.exp (-ρ₀)}), x.1 ≠ 0 →
      InWP p (f j (pt x) - (c j + (T_polar j).eval (algebraMap K L' x.1)⁻¹ +
        (r_ser j).eval (algebraMap K L' x.1))))
    (hnondeg : ∀ j : Fin N, T_polar j ≠ 0 ∨ ¬ InWP p (c j))
    (γ₁ : ℝ) (B : Finset Pt) :
    ∃ w : Pt, w ∉ B ∧ T_val w ≠ 0 ∧ γ₁ < addVal (T_val w) ∧
      (∀ k : Fin (M + 1), ‖u_coord k w‖ < Real.exp (-γ₁)) ∧
      (∀ j : Fin N, ¬ InWP p (f j w)) := by
  classical
  -- Step 1: Uniform threshold `R₁ > max ρ₀ γ₁` controlling ALL `u_series k` (`< exp (-γ₁)`)
  -- and ALL regular remainders `r_ser j` (`< 1`)!
  choose Ru hRu_gt hRu_lt using fun k : Fin (M + 1) =>
    (u_series k).eventually_norm_lt_of_coeff_zero (hu_zero k) (Real.exp_pos (-γ₁))
  choose Rr hRr_gt hRr_lt using fun j : Fin N =>
    (r_ser j).eventually_norm_lt_of_coeff_zero (hr_zero j) one_pos
  let R₁ : ℝ := max (max ρ₀ γ₁ + 1)
    (max (Finset.univ.sup' ⟨⟨0, Nat.succ_pos M⟩, Finset.mem_univ _⟩ Ru)
      (Finset.univ.fold max (ρ₀ + 1) Rr))
  have hR₁_gt_ρ₀ : ρ₀ < R₁ := lt_of_lt_of_le (by linarith [le_max_left ρ₀ γ₁]) (le_max_left _ _)
  have hR₁_gt_γ₁ : γ₁ < R₁ := lt_of_lt_of_le (by linarith [le_max_right ρ₀ γ₁]) (le_max_left _ _)
  have hR₁_ge_Ru : ∀ k : Fin (M + 1), Ru k ≤ R₁ := fun k =>
    (Finset.le_sup' Ru (Finset.mem_univ k)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hR₁_ge_Rr : ∀ j : Fin N, Rr j ≤ R₁ := fun j => by
    have hfold : Rr j ≤ Finset.univ.fold max (ρ₀ + 1) Rr :=
      le_fold_max_of_mem (Finset.mem_univ j)
    exact hfold.trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Step 2: Threshold `R₂` so that for every active `j` (`T_polar j ≠ 0`), at radius `ρ ≥ R₂`,
  -- the leading term `k_j := (T_polar j).natDegree` (`≥ 1`, `p ∤ k_j`) is STRICTLY dominant
  -- with strictly negative weight `-M_j < 0`!
  let J_act : Finset (Fin N) := Finset.univ.filter (fun j => T_polar j ≠ 0)
  have hdom_threshold : ∀ j : Fin N, T_polar j ≠ 0 →
      ∃ Rj : ℝ, 0 < Rj ∧ ∀ ρ : ℝ, Rj ≤ ρ →
        let d := (T_polar j).natDegree
        1 ≤ d ∧ ¬ p ∣ d ∧
        1 < ‖(T_polar j).coeff d‖ * (Real.exp ρ) ^ d ∧
        ∀ k ∈ (T_polar j).support, k ≠ d →
          ‖(T_polar j).coeff k‖ * (Real.exp ρ) ^ k < ‖(T_polar j).coeff d‖ * (Real.exp ρ) ^ d := by
    intro j hj_ne
    let d := (T_polar j).natDegree
    have hd_lead_ne : (T_polar j).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hj_ne
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hcz : (T_polar j).coeff d = 0 := by rw [hd0]; exact hT_zero j
      exact hd_lead_ne hcz
    have hd_mem : d ∈ (T_polar j).support := Polynomial.mem_support_iff.mpr hd_lead_ne
    have hd_ndvd : ¬ p ∣ d := hT_supp j d hd_mem
    have hcd_pos : 0 < ‖(T_polar j).coeff d‖ := norm_pos_iff.mpr hd_lead_ne
    let Bcoeff : ℝ := 1 + ∑ k ∈ (T_polar j).support, ‖(T_polar j).coeff k‖
    have hB_pos : 0 < Bcoeff := by
      have : 0 ≤ ∑ k ∈ (T_polar j).support, ‖(T_polar j).coeff k‖ :=
        Finset.sum_nonneg fun k _ => norm_nonneg _
      linarith
    let Rj : ℝ := max 1 (max (-Real.log ‖(T_polar j).coeff d‖ + 1) (Real.log (Bcoeff / ‖(T_polar j).coeff d‖) + 1))
    refine ⟨Rj, lt_of_lt_of_le one_pos (le_max_left _ _), fun ρ hρ => ⟨hd_pos, hd_ndvd, ?_, ?_⟩⟩
    · -- `1 < ‖coeff d‖ * exp (d * ρ)`
      have hρ_gt : -Real.log ‖(T_polar j).coeff d‖ < ρ := by
        have := (le_max_left (-Real.log ‖(T_polar j).coeff d‖ + 1) _).trans ((le_max_right 1 _).trans hρ)
        linarith
      have hρ_pos : 0 < ρ := lt_of_lt_of_le one_pos ((le_max_left 1 _).trans hρ)
      have hdρ : -Real.log ‖(T_polar j).coeff d‖ < (d : ℝ) * ρ := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        nlinarith
      rw [← Real.exp_nat_mul, ← Real.exp_log hcd_pos, ← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    · -- For `k ∈ support`, `k ≠ d`: `k + 1 ≤ d`, so `exp ((d - k) * ρ) ≥ exp ρ > Bcoeff / ‖coeff d‖ ≥ ‖coeff k‖ / ‖coeff d‖`!
      intro k hk hne
      have hk_le : k ≤ d := Polynomial.le_natDegree_of_mem_supp k hk
      have hk_lt : k < d := lt_of_le_of_ne hk_le hne
      have hck_le : ‖(T_polar j).coeff k‖ ≤ Bcoeff := by
        have h1 : ‖(T_polar j).coeff k‖ ≤ ∑ i ∈ (T_polar j).support, ‖(T_polar j).coeff i‖ :=
          Finset.single_le_sum (fun i _ => norm_nonneg _) hk
        linarith
      have hρ_gt : Real.log (Bcoeff / ‖(T_polar j).coeff d‖) < ρ := by
        have := (le_max_right (-Real.log ‖(T_polar j).coeff d‖ + 1) _).trans ((le_max_right 1 _).trans hρ)
        linarith
      have hρ_pos : 0 < ρ := lt_of_lt_of_le one_pos ((le_max_left 1 _).trans hρ)
      have hgap : (1 : ℝ) ≤ ((d - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - k)
      have hexp_gt : Bcoeff / ‖(T_polar j).coeff d‖ < Real.exp (((d - k : ℕ) : ℝ) * ρ) := by
        rw [← Real.exp_log (div_pos hB_pos hcd_pos)]
        exact Real.exp_lt_exp.mpr (by nlinarith)
      have hpow_split : (Real.exp ρ) ^ d = (Real.exp ρ) ^ k * (Real.exp ρ) ^ (d - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk_le]
      have hpow_dk : (Real.exp ρ) ^ (d - k) = Real.exp (((d - k : ℕ) : ℝ) * ρ) :=
        (Real.exp_nat_mul ρ (d - k)).symm
      rw [hpow_split, hpow_dk]
      calc ‖(T_polar j).coeff k‖ * (Real.exp ρ) ^ k
          ≤ Bcoeff * (Real.exp ρ) ^ k := mul_le_mul_of_nonneg_right hck_le (by positivity)
        _ = (‖(T_polar j).coeff d‖ * (Bcoeff / ‖(T_polar j).coeff d‖)) * (Real.exp ρ) ^ k := by
            rw [mul_div_cancel₀ _ hcd_pos.ne']
        _ < (‖(T_polar j).coeff d‖ * Real.exp (((d - k : ℕ) : ℝ) * ρ)) * (Real.exp ρ) ^ k :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hexp_gt hcd_pos) (by positivity)
        _ = ‖(T_polar j).coeff d‖ * ((Real.exp ρ) ^ k * Real.exp (((d - k : ℕ) : ℝ) * ρ)) := by ring
  -- Combine `R₁` and all `Rj` (`j ∈ J_act`) into a single radius `ρ = (q_ρ : ℝ) ∈ ℤ[1/p]`!
  let Rj_val : Fin N → ℝ := fun j =>
    if hj : T_polar j ≠ 0 then (hdom_threshold j hj).choose else 1
  let R_all : ℝ := max R₁ (Finset.univ.fold max 1 Rj_val)
  obtain ⟨q_ρ, hq_ρ, hρ_gt, _⟩ := exists_zinvp_in_Ioo (p := p) (by linarith : R_all < R_all + 1)
  let ρ : ℝ := (q_ρ : ℝ)
  have hρ_ge_R₁ : R₁ ≤ ρ := (le_max_left R₁ _).trans hρ_gt.le
  have hρ_gt_ρ₀ : ρ₀ < ρ := lt_of_lt_of_le hR₁_gt_ρ₀ hρ_ge_R₁
  have hρ_gt_γ₁ : γ₁ < ρ := lt_of_lt_of_le hR₁_gt_γ₁ hρ_ge_R₁
  -- Helper: ANY `x : K` with `‖x‖ = Real.exp (-ρ)` lies in `{‖x‖ < exp (-ρ₀)}`, satisfies
  -- `v(T) = ρ > γ₁`, `∀ k, ‖u_coord k (pt x)‖ < exp (-γ₁)`, AND `∀ j, ‖r_ser j (x)‖ < 1`!
  have hcircle_props : ∀ x : K, ‖x‖ = Real.exp (-ρ) →
      ∃ hx : ‖x‖ < Real.exp (-ρ₀),
        x ≠ 0 ∧ γ₁ < addVal x ∧
        (∀ k : Fin (M + 1), ‖u_coord k (pt ⟨x, hx⟩)‖ < Real.exp (-γ₁)) ∧
        (∀ j : Fin N, InWP p (f j (pt ⟨x, hx⟩)) ↔
          InWP p (c j + (T_polar j).eval (algebraMap K L' x)⁻¹)) := by
    intro x hxn
    have hx_lt_ρ₀ : ‖x‖ < Real.exp (-ρ₀) := by rw [hxn]; exact Real.exp_lt_exp.mpr (by linarith)
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hxn]; exact (Real.exp_pos _).ne')
    have hx_val : addVal x = ρ := ((norm_eq_exp_neg_iff ρ).mp hxn).2
    refine ⟨hx_lt_ρ₀, hx_ne, hx_val ▸ hρ_gt_γ₁, fun k => ?_, fun j => ?_⟩
    · rw [hu_eq k ⟨x, hx_lt_ρ₀⟩]
      exact hRu_lt k x (by rw [hxn]; exact Real.exp_le_exp.mpr (by linarith [hR₁_ge_Ru k]))
    · have hr_lt1 : ‖(r_ser j).eval (algebraMap K L' x)‖ < 1 :=
        hRr_lt j (algebraMap K L' x) (by
          rw [T_tate.isom_algebraMap, hxn]
          exact Real.exp_le_exp.mpr (by linarith [hR₁_ge_Rr j]))
      have hr_wp : InWP p ((r_ser j).eval (algebraMap K L' x)) := inWP_of_norm_lt_one (p := p) hr_lt1
      have hlaur := hf_laurent j ⟨x, hx_lt_ρ₀⟩ hx_ne
      constructor
      · intro hfw
        have h1 := inWP_sub hfw hlaur
        have h2 := inWP_sub h1 hr_wp
        have hrew : f j (pt ⟨x, hx_lt_ρ₀⟩) -
            (f j (pt ⟨x, hx_lt_ρ₀⟩) - (c j + (T_polar j).eval (algebraMap K L' x)⁻¹ +
              (r_ser j).eval (algebraMap K L' x))) -
            (r_ser j).eval (algebraMap K L' x) =
            c j + (T_polar j).eval (algebraMap K L' x)⁻¹ := by ring
        rwa [hrew] at h2
      · intro hct
        have h1 := inWP_add hlaur (inWP_add hct hr_wp)
        have hrew : (f j (pt ⟨x, hx_lt_ρ₀⟩) - (c j + (T_polar j).eval (algebraMap K L' x)⁻¹ +
            (r_ser j).eval (algebraMap K L' x))) +
            ((c j + (T_polar j).eval (algebraMap K L' x)⁻¹) +
              (r_ser j).eval (algebraMap K L' x)) = f j (pt ⟨x, hx_lt_ρ₀⟩) := by ring
        rwa [hrew] at h1
  -- Step 3: Apply `multiscale_avoidance` at `ρ₂ := -ρ` to `J_act` (with `y = x⁻¹`, `‖y‖ = exp ρ`)!
  obtain ⟨x₀, hx₀_ne, hx₀_norm⟩ := exists_elem_norm_eq_exp_neg_zinvp (p := p) T_tate.norm_t hq_ρ
  let y₀ : K := x₀⁻¹
  have hy₀_norm : ‖y₀‖ = Real.exp (-(-ρ)) := by
    dsimp only [y₀]; rw [norm_inv, hx₀_norm, ← Real.exp_neg]
  let ndom_act : {j : Fin N // j ∈ J_act} → ℕ := fun j => (T_polar j.1).natDegree
  let M_act : {j : Fin N // j ∈ J_act} → ℝ := fun j =>
    Real.log (‖(T_polar j.1).coeff (ndom_act j)‖ * (Real.exp ρ) ^ (ndom_act j))
  have hT_dom_act : ∀ j : {j : Fin N // j ∈ J_act},
      0 < M_act j ∧ 1 ≤ ndom_act j ∧ ¬ p ∣ ndom_act j ∧
      ‖(T_polar j.1).coeff (ndom_act j)‖ * (Real.exp (-(-ρ))) ^ (ndom_act j) = Real.exp (M_act j) ∧
      ∀ n ∈ (T_polar j.1).support, n ≠ ndom_act j →
        ‖(T_polar j.1).coeff n‖ * (Real.exp (-(-ρ))) ^ n < Real.exp (M_act j) := by
    intro ⟨j, hj_mem⟩
    have hj_ne : T_polar j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
    have hRj_le : (hdom_threshold j hj_ne).choose ≤ ρ := by
      have h1 : Rj_val j ≤ Finset.univ.fold max 1 Rj_val :=
        le_fold_max_of_mem (Finset.mem_univ j)
      have h2 : Rj_val j = (hdom_threshold j hj_ne).choose := by
        dsimp only [Rj_val]
        split_ifs
        rfl
      exact (h2 ▸ h1).trans ((le_max_right R₁ _).trans hρ_gt.le)
    obtain ⟨hd1, hd_ndvd, hgt1, hstrict⟩ := (hdom_threshold j hj_ne).choose_spec.2 ρ hRj_le
    have hpos_dom : 0 < ‖(T_polar j).coeff (T_polar j).natDegree‖ * (Real.exp ρ) ^ (T_polar j).natDegree :=
      zero_lt_one.trans hgt1
    have hM_pos : 0 < M_act ⟨j, hj_mem⟩ := Real.log_pos hgt1
    have hexp_M : Real.exp (M_act ⟨j, hj_mem⟩) =
        ‖(T_polar j).coeff (T_polar j).natDegree‖ * (Real.exp ρ) ^ (T_polar j).natDegree :=
      Real.exp_log hpos_dom
    refine ⟨hM_pos, hd1, hd_ndvd, ?_, ?_⟩
    · rw [neg_neg, hexp_M]
    · intro n hn hne
      rw [neg_neg, hexp_M]
      exact hstrict n hn hne
  let Mset : Finset ℝ := Finset.univ.image M_act
  let scales : List ℝ := Mset.sort (· ≤ ·)
  have hscales_mem : ∀ s : ℝ, s ∈ scales ↔ s ∈ Mset := fun s => Finset.mem_sort (· ≤ ·)
  have hscales_pos : ∀ s ∈ scales, 0 < s := by
    intro s hs
    rw [hscales_mem] at hs
    rcases Finset.mem_image.mp hs with ⟨j, _, rfl⟩
    exact (hT_dom_act j).1
  have hscales_sorted : scales.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort Mset (· ≤ ·)
    have hnd := Finset.sort_nodup Mset (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        (fun heq => hij.ne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)))
  obtain ⟨y_star, hy_star_norm, hy_star_avoid⟩ :=
    multiscale_avoidance (p := p) T_tate (-ρ) (fun j => c j.1) (fun j => T_polar j.1) M_act ndom_act
      hT_dom_act scales hscales_pos hscales_sorted 0 le_rfl hscales_pos
      (fun j => Or.inr ((hscales_mem _).mpr (Finset.mem_image_of_mem M_act (Finset.mem_univ j))))
      y₀ hy₀_norm (fun j hle => absurd hle (not_le.mpr (hT_dom_act j).1))
  let x_star : K := y_star⁻¹
  have hx_star_norm : ‖x_star‖ = Real.exp (-ρ) := by
    dsimp only [x_star]; rw [norm_inv, hy_star_norm, neg_neg, ← Real.exp_neg]
  have hx_star_ne : x_star ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_star_norm]; exact (Real.exp_pos _).ne')
  -- Step 4: Avoid the finite set `B` by perturbing `x_star` to `x' = x_star * (1 + t^m)` for large `m`!
  -- This preserves `‖x'‖ = exp (-ρ)` (hence `v(T) > γ₁` and ALL `v(u_k) > γ₁`!) AND preserves
  -- `f_j(pt x') ∉ ℘(L')` via `norm_one_add_inv_pow_sub_one_le`!
  let Mmax : ℝ := Finset.univ.fold max 0 M_act
  let δ_B : ℝ := min (1 / 2) (Real.exp (-(Mmax + 1)))
  have hδB_pos : 0 < δ_B := lt_min (by norm_num) (Real.exp_pos _)
  have ht_lt1 : Real.exp (-1) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hδB_pos ht_lt1
  have hpert_norm : ∀ k : ℕ, ‖x_star * (1 + t ^ (m₀ + k))‖ = Real.exp (-ρ) := fun k => by
    have htm_lt1 : ‖t ^ (m₀ + k)‖ < 1 := by
      rw [norm_pow, T_tate.norm_t]
      exact (pow_le_pow_of_le_one (Real.exp_pos _).le ht_lt1.le (Nat.le_add_right m₀ k)).trans_lt
        (hm₀.trans_le ((min_le_left _ _).trans (by norm_num)))
    have h1u : ‖(1 : K) + t ^ (m₀ + k)‖ = 1 := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact htm_lt1.ne'),
        norm_one, max_eq_left htm_lt1.le]
    rw [norm_mul, hx_star_norm, h1u, mul_one]
  let xseq : ℕ → {x : K // ‖x‖ < Real.exp (-ρ₀)} := fun k =>
    ⟨x_star * (1 + t ^ (m₀ + k)), by rw [hpert_norm k]; exact Real.exp_lt_exp.mpr (by linarith)⟩
  have hpt_inj : Function.Injective (fun k : ℕ => pt (xseq k)) := by
    intro k₁ k₂ heq
    have h1 : (xseq k₁).1 = (xseq k₂).1 := congrArg Subtype.val (pt_inj heq)
    have h2 : 1 + t ^ (m₀ + k₁) = 1 + t ^ (m₀ + k₂) := mul_left_cancel₀ hx_star_ne h1
    have h3 : t ^ (m₀ + k₁) = t ^ (m₀ + k₂) := add_left_cancel h2
    have h4 : (Real.exp (-1)) ^ (m₀ + k₁) = (Real.exp (-1)) ^ (m₀ + k₂) := by
      have := congrArg norm h3; simpa [norm_pow, T_tate.norm_t] using this
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul] at h4
    have h5 : ((m₀ + k₁ : ℕ) : ℝ) * (-1) = ((m₀ + k₂ : ℕ) : ℝ) * (-1) := Real.exp_injective h4
    have h6 : m₀ + k₁ = m₀ + k₂ := by exact_mod_cast (by linarith : ((m₀ + k₁ : ℕ) : ℝ) = ((m₀ + k₂ : ℕ) : ℝ))
    omega
  have hex_k : ∃ k : ℕ, pt (xseq k) ∉ B := by
    by_contra hall
    push Not at hall
    have hfin : (Set.range (fun k : ℕ => pt (xseq k))).Finite :=
      B.finite_toSet.subset (by rintro _ ⟨k, rfl⟩; exact hall k)
    exact Set.infinite_range_of_injective hpt_inj hfin
  obtain ⟨k, hk_notB⟩ := hex_k
  obtain ⟨hx_lt, hx_ne, hx_val_gt, hu_prox, hf_iff⟩ := hcircle_props (xseq k).1 (hpert_norm k)
  refine ⟨pt (xseq k), hk_notB, by rw [hT_val]; exact hx_ne, by rw [hT_val]; exact hx_val_gt,
    hu_prox, fun j => ?_⟩
  rw [hf_iff j]
  by_cases hj_act : T_polar j = 0
  · rw [hj_act, Polynomial.eval_zero, add_zero]
    exact (hnondeg j).resolve_left (not_not.mpr hj_act)
  · -- Active `j`: compare `(T_polar j).eval ((xseq k)⁻¹)` with `(T_polar j).eval (x_star⁻¹)`!
    have hj_mem : j ∈ J_act := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_act⟩
    let jA : {i : Fin N // i ∈ J_act} := ⟨j, hj_mem⟩
    have havoid_star : ¬ InWP p (c j + (T_polar j).eval (algebraMap K L' x_star)⁻¹) := by
      have h1 := hy_star_avoid jA
      have hinv : (algebraMap K L' x_star)⁻¹ = algebraMap K L' y_star := by
        rw [← map_inv₀]; dsimp only [x_star]; rw [inv_inv]
      rwa [hinv]
    -- Show `‖(T_polar j).eval ((xseq k)⁻¹) - (T_polar j).eval (x_star⁻¹)‖ < 1`!
    let uL : L' := algebraMap K L' (t ^ (m₀ + k))
    have huL_lt_δB : ‖uL‖ < δ_B := by
      dsimp only [uL]
      rw [T_tate.isom_algebraMap, norm_pow, T_tate.norm_t]
      exact (pow_le_pow_of_le_one (Real.exp_pos _).le ht_lt1.le (Nat.le_add_right m₀ k)).trans_lt hm₀
    have huL_lt1 : ‖uL‖ < 1 := huL_lt_δB.trans_le ((min_le_left _ _).trans (by norm_num))
    have hdiff_lt1 : ‖(T_polar j).eval (algebraMap K L' (xseq k).1)⁻¹ -
        (T_polar j).eval (algebraMap K L' x_star)⁻¹‖ < 1 := by
      have harg_eq : (algebraMap K L' (xseq k).1)⁻¹ =
          (algebraMap K L' x_star)⁻¹ * (1 + uL)⁻¹ := by
        change (algebraMap K L' (x_star * (1 + t ^ (m₀ + k))))⁻¹ = _
        rw [map_mul, map_add, map_one, mul_inv, mul_comm]
      rw [harg_eq, Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def,
        Polynomial.sum_def, ← Finset.sum_sub_distrib]
      have hterm_eq : ∀ n ∈ (T_polar j).support,
          (T_polar j).coeff n * ((algebraMap K L' x_star)⁻¹ * (1 + uL)⁻¹) ^ n -
          (T_polar j).coeff n * (algebraMap K L' x_star)⁻¹ ^ n =
          (T_polar j).coeff n * (algebraMap K L' x_star)⁻¹ ^ n * ((1 + uL)⁻¹ ^ n - 1) := fun n _ => by
        rw [mul_pow]; ring
      rw [Finset.sum_congr rfl hterm_eq]
      have hbound : ∀ n ∈ (T_polar j).support,
          ‖(T_polar j).coeff n * (algebraMap K L' x_star)⁻¹ ^ n * ((1 + uL)⁻¹ ^ n - 1)‖ ≤
            Real.exp (M_act jA) * ‖uL‖ := by
        intro n hn
        rw [norm_mul, norm_mul, norm_pow, norm_inv, T_tate.isom_algebraMap, hx_star_norm,
          ← Real.exp_neg, neg_neg]
        have hdom := hT_dom_act jA
        have hcoeff_le : ‖(T_polar j).coeff n‖ * (Real.exp ρ) ^ n ≤ Real.exp (M_act jA) := by
          by_cases hnd : n = ndom_act jA
          · subst hnd; simpa [neg_neg] using hdom.2.2.2.1.le
          · have hlt : ‖(T_polar j).coeff n‖ * (Real.exp ρ) ^ n < Real.exp (M_act jA) := by
              simpa [neg_neg] using hdom.2.2.2.2 n hn hnd
            exact hlt.le
        exact mul_le_mul hcoeff_le (norm_one_add_inv_pow_sub_one_le huL_lt1 n)
          (norm_nonneg _) (Real.exp_pos _).le
      refine (norm_finset_sum_le_of_forall_le (by positivity) hbound).trans_lt ?_
      have hM_le : M_act jA ≤ Mmax :=
        le_fold_max_of_mem (Finset.mem_univ jA)
      calc Real.exp (M_act jA) * ‖uL‖
          < Real.exp (M_act jA) * Real.exp (-(Mmax + 1)) :=
            mul_lt_mul_of_pos_left (huL_lt_δB.trans_le (min_le_right _ _)) (Real.exp_pos _)
        _ = Real.exp (M_act jA - (Mmax + 1)) := by rw [← Real.exp_add, sub_eq_add_neg]
        _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    intro hwp
    have hdiff_wp := inWP_of_norm_lt_one (p := p) hdiff_lt1
    have hsub := inWP_sub hwp hdiff_wp
    have hrew : (c j + (T_polar j).eval (algebraMap K L' (xseq k).1)⁻¹) -
        ((T_polar j).eval (algebraMap K L' (xseq k).1)⁻¹ -
          (T_polar j).eval (algebraMap K L' x_star)⁻¹) =
        c j + (T_polar j).eval (algebraMap K L' x_star)⁻¹ := by ring
    rw [hrew] at hsub
    exact havoid_star hsub

end TheoremPole

end MVLean.Research.PerfectHullMonograph.Section5

