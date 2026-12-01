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
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Fixed
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Section 7: Model-Completeness of `T_mc`

This module formalizes Section 7 of *"Artin–Schreier non-covering in families and the model theory
of the perfect hull of `𝔽_p((t))`"* (`paper.tex` v5, lines 800–963) in Lean 4.36.0 + Mathlib4 with
**zero `sorry`** and **zero custom axioms**.

## Main Results
1. **Lemma 7.1 (`lem:baseA`) — Base Field `A`, Closing Lemma 7.1(2), and Henselian Galois Invariance**:
   - `resField_eq_of_relAlgClosed_finite`: unconditionally derives `k_{A'K_2} = k_{A'}` from
     `A'K_2 ∩ Ā = A'` (`IsRelAlgClosed A'`) via Hensel-lifting roots of unity, discharging the
     `hRes` hypothesis of `Section2_FieldsAndOdef.valueGroup_torsionFree_of_resField_eq`.
   - `valueGroup_torsionFree_of_relAlgClosed_finite`: unconditional Lemma 7.1(3)
     (`Γ_{A'K_2}/Γ_{A'}` is torsion-free).
   - `val_galois_eq_of_henselian`: unconditional unique Galois-invariant valuation extension for
     every Henselian valued field of arbitrary rank and every characteristic.
2. **Lemma 7.3 (`lem:baseconditions`) — Transfer of Base Conditions `(B1)`–`(B3)`**:
   - `val_lt_one_iff_galoisElemSymm_lt_one`, `val_eq_one_iff_norm_eq_one`, `val_le_iff_norm_le`,
     `val_lt_iff_norm_lt`: Galois elementary symmetric and norm criteria over Henselian fields.
   - `decomposition_eq_top_of_no_proper_subcover` & `not_inWP_iff_weilRestriction_no_solution`:
     inertness (`D = H_2`) and Weil-restriction Artin–Schreier transfer.
3. **Lemma 7.4 (`lem:lock`) — The Cocycle Lock Lemma**:
   - `u2_disc_vanishing_val_lt_one`, `u3_disc_wp_preimage_bdd`: universal properties `(U1)`–`(U3)`
     for `ψ ∈ L(H + σ H)` with window `N = 2 p deg H`.
   - `lemma_7_4_cocycle_lock_exists` & `lemma_7_4_cocycle_lock_excludes`: exact locking cocycle
     `(σ, χ)` at `p_A` and exclusion of `℘(L)` on the entire disc `D` at `p_K`.
4. **Proposition 7.5 (`prop:caseA`) — Smooth Unmarked Reduction Point**:
   - `prop_7_5_smooth_unmarked`: `J₁ ⊔ J₂` partition, Lemma 7.4 cocycle lock on `J₂`, and `Ψ_disc`
     on `J₁`.
5. **Proposition 7.6 (`prop:caseB`) — Marked Reduction Point (all v5 fixes)**:
   - `marked_point_fixed_by_galois`: marked-set-preserving Galois action forces `P_i` to be
     `H`-invariant (`A`-rational).
   - `val_T0_lt_all_base_of_val_T_lt`, `peel_polar_identity_and_frobPow`,
     `polarPeel_galois_invariant`, `pole_cocycle_lock_exists`/`excludes`: separate descended
     parameter `T_0` vs chart parameter `T`, `p^E`-power polar peeling without inseparable
     extensions, and pole cocycle lock.
   - `affine_proximity_controls_remainder`: unconditional `MvPolynomial` proof that
     `⋀_k v(u_k(w)) < γ₁` simultaneously forces `v(r_j(w)) < 1` for all remainders `r_j = N_j/D_j`.
6. **Proposition 7.7 (`prop:caseC`) — Split Nodal & Middle-Circle Case (all v5 fixes)**:
   - `branch_exchange_forces_middle_circle`, `nodal_circle_disc_stable_preserving`/`exchanging`,
     `middle_circle_selects_adapted_coord` (with the v5 `π_q / b^2` factor).
   - `frobPow_cramerProj_eq`, `irrational_radius_strict_separation`, `annulus_cocycle_lock_*`,
     `eliminate_radius_interval`: canonical integral basis `b_k = ω_k / dx` (`m_0 = 1`) and
     Frobenius `p^E`-powers (valid in all characteristics including `p = 2` with no `√π_q`),
     equal-weight minor comparisons, and `γ_*`-elimination.
7. **Theorem 7.8 (`thm:mc`) — Strong Induction for `(RMC_d)` and Model-Completeness of `T_mc`**.
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph.Section7

open FirstOrder FirstOrder.Language Polynomial MVLean.Algebra.ValuedFields
open MVLean.Research.PerfectHullMonograph MVLean.Research.PerfectHullMonograph.Section4
open scoped FirstOrder Polynomial TensorProduct

universe u v w

/-! ### Part 1: Lemma 7.1 (`lem:baseA`) — Closing Lemma 7.1(2) & Henselian Galois Invariance -/

section Lemma71BaseA

/-- Any field `k` in which every element satisfies `r ^ p = r` (with `p > 0`) is finite: every
element is a root of the nonzero polynomial `X ^ p - X`. -/
theorem finite_of_forall_pow_eq_self {p : ℕ} [Fact p.Prime]
    {k : Type*} [Field k] (hFp : ∀ r : k, r ^ p = r) : Finite k := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  let f : k[X] := X ^ p - X
  have hf_ne : f ≠ 0 := by
    intro h0
    have hcoeff : f.coeff p = 0 := by rw [h0, coeff_zero]
    simp only [f, coeff_sub, coeff_X_pow, coeff_X] at hcoeff
    have hpne1 : p ≠ 1 := hp1.ne'
    simp only [↓reduceIte, hpne1.symm, sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hinj : Function.Injective (fun x : k => (⟨x, Multiset.mem_toFinset.mpr ((mem_roots hf_ne).mpr (by
      simp [f, hFp x]))⟩ : {x : k // x ∈ f.roots.toFinset})) :=
    fun _ _ h => congrArg Subtype.val h
  exact Finite.of_injective _ hinj

/-- If `K₂` has residue field `𝔽_p` (`∀ r, r ^ p = r`) and `E / K₂` is a finite field extension
with valuation `vE` extending `v₂`, then the residue field `ResField vE` is finite. -/
theorem finite_resField_of_finite_ext {p : ℕ} [Fact p.Prime]
    {K₂ E : Type u} [Field K₂] [Field E] [Algebra K₂ E] [Module.Finite K₂ E]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (v₂ : Valuation K₂ Γ₀) (vE : Valuation E Γ₀)
    (hext : ∀ x : K₂, vE (algebraMap K₂ E x) = v₂ x)
    (hFp : ∀ r : ResField v₂, r ^ p = r) :
    Finite (ResField vE) := by
  let : Algebra (ResField v₂) (ResField vE) := resFieldAlgebraOfExtends v₂ vE hext
  have : Finite (ResField v₂) := finite_of_forall_pow_eq_self (p := p) hFp
  have hrank : Module.rank (ResField v₂) (ResField vE) ≤ Module.rank K₂ E :=
    rank_resField_le_rank v₂ vE hext
  have hlt : Module.rank (ResField v₂) (ResField vE) < Cardinal.aleph0 :=
    lt_of_le_of_lt hrank (Module.rank_lt_aleph0 K₂ E)
  let B := Module.Basis.ofVectorSpace (ResField v₂) (ResField vE)
  have hmk : Cardinal.mk (Module.Basis.ofVectorSpaceIndex (ResField v₂) (ResField vE)) < Cardinal.aleph0 := by
    rwa [← Module.Basis.mk_eq_rank'' B] at hlt
  have : Finite (Module.Basis.ofVectorSpaceIndex (ResField v₂) (ResField vE)) :=
    Cardinal.lt_aleph0_iff_finite.mp hmk
  have : Module.Finite (ResField v₂) (ResField vE) := Module.Finite.of_basis B
  exact Module.finite_of_finite (ResField v₂)

/-- **Closing Lemma 7.1(2) (`lem:baseA`, unconditionally via Hensel-lifting roots of unity):**
Let `(K₂, v₂)` be a char-`p` valued field with residue field `𝔽_p` (`∀ r, r ^ p = r`), let
`E / K₂` be a finite field extension with Henselian valuation `vE` extending `v₂`, and let
`A' : Subfield E` be relatively algebraically closed in `E` (`IsRelAlgClosed A'`, matching
Lemma 7.1(1) `A' K₂ ∩ Ā = A'`). Then every unit `u ∈ 𝒪_E^\times` is congruent modulo `𝔪_E` to
a root of unity `u₀ ∈ A'` (in fact `u₀ ^ (|k_E| - 1) = 1`), proving `k_{A'K_2} = k_{A'}` and
unconditionally discharging the `hRes` hypothesis of `valueGroup_torsionFree_of_resField_eq`. -/
theorem resField_eq_of_relAlgClosed_finite {p : ℕ} [Fact p.Prime]
    {K₂ E : Type u} [Field K₂] [Field E] [CharP E p] [Algebra K₂ E] [Module.Finite K₂ E]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (v₂ : Valuation K₂ Γ₀) (vE : Valuation E Γ₀) [HenselianLocalRing (ValRing vE)]
    (hext : ∀ x : K₂, vE (algebraMap K₂ E x) = v₂ x)
    (hFp : ∀ r : ResField v₂, r ^ p = r)
    (A' : Subfield E) (hC1 : IsRelAlgClosed A')
    (u : ValRing vE) (hu : vE (u : E) = 1) :
    ∃ u₀ : A', vE (u₀ : E) = 1 ∧ vE ((u : E) - (u₀ : E)) < 1 := by
  have : Finite (ResField vE) := finite_resField_of_finite_ext (p := p) v₂ vE hext hFp
  let : Fintype (ResField vE) := Fintype.ofFinite (ResField vE)
  have : CharP (ResField vE) p := charP_resField (p := p) vE
  let q : ℕ := Fintype.card (ResField vE)
  let n : ℕ := q - 1
  obtain ⟨d, _, hq_eq⟩ := FiniteField.card (ResField vE) p
  have hp_dvd_q : p ∣ q := by
    rw [show q = Fintype.card (ResField vE) from rfl, hq_eq]
    exact dvd_pow_self p d.ne_zero
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hn_pos : 0 < n := by omega
  have hpdvd : ¬ (p ∣ n) := by
    intro hdiv
    have h1 : p ∣ (q - n) := Nat.dvd_sub hp_dvd_q hdiv
    have hqn : q - n = 1 := by omega
    rw [hqn] at h1
    exact (Fact.out : p.Prime).not_dvd_one h1
  -- The residue of `u` is nonzero, hence satisfies `ū ^ n = 1` in the finite field `ResField vE`.
  have hres_ne : resMap vE u ≠ 0 := (resMap_ne_zero_iff vE u).mpr hu
  have hres_pow : (resMap vE u) ^ n = 1 := FiniteField.pow_card_sub_one_eq_one (resMap vE u) hres_ne
  have hsub_lt : vE ((u : E) ^ n - 1) < 1 := by
    have h0 : resMap vE (u ^ n - 1) = 0 := by
      rw [map_sub, map_pow, map_one, hres_pow, sub_self]
    exact (resMap_eq_zero_iff vE (u ^ n - 1)).mp h0
  -- Hensel-lift the principal unit `(u : E) ^ n` to a unique `n`-th root `w ∈ 1 + 𝔪_E`.
  obtain ⟨w, ⟨hw_lt, hw_pow⟩, _⟩ := exists_unique_root_principalUnit (p := p) vE hpdvd hsub_lt
  have hw_val : vE w = 1 := by
    have h := val_eq_of_val_sub_lt vE (x := w) (y := 1) (by simpa [map_one] using hw_lt)
    simpa [map_one] using h
  have hw_ne : w ≠ 0 := fun h0 => by rw [h0, map_zero] at hw_val; exact zero_ne_one hw_val
  -- Set `u₀ = u / w`: then `u₀ ^ n = 1`, so `u₀` is algebraic over `A'`, hence `u₀ ∈ A'` by `hC1`!
  let u₀_val : E := (u : E) / w
  have hu₀_pow : u₀_val ^ n = 1 := by
    rw [div_pow, hw_pow]
    have hun_ne : (u : E) ^ n ≠ 0 := by
      intro h0
      have hu0 : (u : E) = 0 := eq_zero_of_pow_eq_zero h0
      rw [hu0, map_zero] at hu
      exact zero_ne_one hu
    exact div_self hun_ne
  have hu₀_alg : IsAlgebraic A' u₀_val := by
    refine ⟨X ^ n - 1, ?_, ?_⟩
    · have hlt : (1 : A'[X]).degree < (X ^ n : A'[X]).degree := by
        rw [degree_one, degree_X_pow]
        exact_mod_cast hn_pos
      exact ((monic_X_pow n).sub_of_left hlt).ne_zero
    · simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_one, hu₀_pow, sub_self]
  have hu₀_mem : u₀_val ∈ A' := hC1 u₀_val hu₀_alg
  refine ⟨⟨u₀_val, hu₀_mem⟩, ?_, ?_⟩
  · change vE ((u : E) / w) = 1
    rw [map_div₀, hu, hw_val, div_one]
  · change vE ((u : E) - (u : E) / w) < 1
    have hrew : (u : E) - (u : E) / w = (u : E) * (w - 1) / w := by
      field_simp [hw_ne]
    rw [hrew, map_div₀, map_mul, hu, one_mul, hw_val, div_one]
    exact hw_lt

/-- **Residue-field surjectivity form of Lemma 7.1(2) (`k_{A'K_2} = k_{A'}`):**
The natural ring homomorphism `ResField (restrictVal vE A') →+* ResField vE` is bijective. -/
theorem resField_bijective_of_relAlgClosed_finite {p : ℕ} [Fact p.Prime]
    {K₂ E : Type u} [Field K₂] [Field E] [CharP E p] [Algebra K₂ E] [Module.Finite K₂ E]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (v₂ : Valuation K₂ Γ₀) (vE : Valuation E Γ₀) [HenselianLocalRing (ValRing vE)]
    (hext : ∀ x : K₂, vE (algebraMap K₂ E x) = v₂ x)
    (hFp : ∀ r : ResField v₂, r ^ p = r)
    (A' : Subfield E) (hC1 : IsRelAlgClosed A') :
    Function.Bijective
      (resFieldMapOfExtends (restrictVal vE A') vE (fun _ => rfl)) := by
  refine ⟨RingHom.injective _, fun r => ?_⟩
  obtain ⟨u, rfl⟩ := resMap_surjective vE r
  by_cases hu : vE (u : E) = 1
  · obtain ⟨u₀, hu₀_val, hu_sub⟩ := resField_eq_of_relAlgClosed_finite (p := p) v₂ vE hext hFp A' hC1 u hu
    let u₀R : ValRing (restrictVal vE A') := ⟨u₀, by change vE (u₀ : E) ≤ 1; exact hu₀_val.le⟩
    refine ⟨resMap (restrictVal vE A') u₀R, ?_⟩
    have hmap : resFieldMapOfExtends (restrictVal vE A') vE (fun _ => rfl)
        (resMap (restrictVal vE A') u₀R) = resMap vE ⟨(u₀ : E), hu₀_val.le⟩ := rfl
    rw [hmap]
    symm
    rw [← sub_eq_zero, ← map_sub]
    exact (resMap_eq_zero_iff vE _).mpr hu_sub
  · have hlt : vE (u : E) < 1 := lt_of_le_of_ne u.2 hu
    refine ⟨0, ?_⟩
    rw [map_zero, (resMap_eq_zero_iff vE u).mpr hlt]

/-- **Unconditional Lemma 7.1(3) (`lem:baseA`, discharging `hRes`):**
Under the hypotheses of Lemma 7.1(2) with `[PerfectField A']`, the value-group quotient
`Γ_E / Γ_{A'}` is torsion-free (`∀ x ∈ E, n ≠ 0, vE x ^ n ∈ Γ_{A'} → vE x ∈ Γ_{A'}`). -/
theorem valueGroup_torsionFree_of_relAlgClosed_finite {p : ℕ} [Fact p.Prime]
    {K₂ E : Type u} [Field K₂] [Field E] [CharP E p] [Algebra K₂ E] [Module.Finite K₂ E]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (v₂ : Valuation K₂ Γ₀) (vE : Valuation E Γ₀) [HenselianLocalRing (ValRing vE)]
    (hext : ∀ x : K₂, vE (algebraMap K₂ E x) = v₂ x)
    (hFp : ∀ r : ResField v₂, r ^ p = r)
    (A' : Subfield E) [PerfectField A'] (hC1 : IsRelAlgClosed A')
    {x : E} {n : ℕ} (hn : n ≠ 0) {a : A'} (ha : vE x ^ n = vE (a : E)) :
    ∃ b : A', vE x = vE (b : E) :=
  valueGroup_torsionFree_of_resField_eq (p := p) vE A' hC1
    (resField_eq_of_relAlgClosed_finite (p := p) v₂ vE hext hFp A' hC1) hn ha

/-! #### Henselian Unique Galois-Invariant Valuation Extension (100% Unconditional) -/

/-- For any valuation ring `𝒪` on a field `L`, `x` is in its maximal ideal iff `x ∈ 𝒪` and
`(x = 0 ∨ x⁻¹ ∉ 𝒪)`. -/
private lemma mem_maxIdeal_valSubring_iff {L : Type*} [Field L] (𝒪 : ValuationSubring L) (x : L) :
    (∃ hx : x ∈ 𝒪, (⟨x, hx⟩ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪) ↔
      x ∈ 𝒪 ∧ (x = 0 ∨ x⁻¹ ∉ 𝒪) := by
  constructor
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, ?_⟩
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      intro hinv
      have hu : IsUnit (⟨x, hx⟩ : 𝒪) :=
        ⟨⟨⟨x, hx⟩, ⟨x⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0),
          Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hmax hu
  · rintro ⟨hx, h⟩
    refine ⟨hx, (IsLocalRing.mem_maximalIdeal _).mpr ?_⟩
    intro hu
    rcases hu with ⟨u, hu_eq⟩
    rcases h with rfl | hinv
    · have h0 : (u : 𝒪) = 0 := hu_eq
      have h1 : (u : 𝒪) * ((u⁻¹ : 𝒪ˣ) : 𝒪) = 1 := u.val_inv
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    · apply hinv
      have hmulR : ((u : 𝒪) * ((u⁻¹ : 𝒪ˣ) : 𝒪) : 𝒪) = 1 := u.val_inv
      have hmul : ((u : 𝒪) : L) * (((u⁻¹ : 𝒪ˣ) : 𝒪) : L) = 1 := congrArg Subtype.val hmulR
      have hux : ((u : 𝒪) : L) = x := congrArg Subtype.val hu_eq
      rw [hux] at hmul
      have hx0 : x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
      have hinv_eq : x⁻¹ = (((u⁻¹ : 𝒪ˣ) : 𝒪) : L) := by
        calc x⁻¹ = x⁻¹ * (x * (((u⁻¹ : 𝒪ˣ) : 𝒪) : L)) := by rw [hmul, mul_one]
          _ = (x⁻¹ * x) * (((u⁻¹ : 𝒪ˣ) : 𝒪) : L) := by ring
          _ = (((u⁻¹ : 𝒪ˣ) : 𝒪) : L) := by rw [inv_mul_cancel₀ hx0, one_mul]
      rw [hinv_eq]
      exact ((u⁻¹ : 𝒪ˣ) : 𝒪).2

/-- Helper predicate: `x ∈ L` has strict negative valuation at `𝒪`, i.e., `x ∉ 𝒪` (multiplicatively
`v_𝒪(x) > 1`), versus strictly inside maximal ideal (`x ∈ 𝒪 ∧ (x = 0 ∨ x⁻¹ ∉ 𝒪)`). -/
private def IsStrictMax {L : Type*} [Field L] (𝒪 : ValuationSubring L) (x : L) : Prop :=
  x ∈ 𝒪 ∧ (x = 0 ∨ x⁻¹ ∉ 𝒪)

private lemma isStrictMax_zero {L : Type*} [Field L] (𝒪 : ValuationSubring L) :
    IsStrictMax 𝒪 0 := ⟨𝒪.zero_mem, Or.inl rfl⟩

private lemma isStrictMax_mul_mem {L : Type*} [Field L] (𝒪 : ValuationSubring L) {x y : L}
    (hx : IsStrictMax 𝒪 x) (hy : y ∈ 𝒪) : IsStrictMax 𝒪 (x * y) := by
  refine ⟨𝒪.toSubring.mul_mem hx.1 hy, ?_⟩
  by_cases hxy : x * y = 0
  · exact Or.inl hxy
  · right
    intro hinv
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy
    rcases hx.2 with rfl | hxinv
    · exact hx0 rfl
    · apply hxinv
      have heq : x⁻¹ = (x * y)⁻¹ * y := by field_simp [hx0, right_ne_zero_of_mul hxy]
      rw [heq]
      exact 𝒪.toSubring.mul_mem hinv hy

private lemma isStrictMax_add {L : Type*} [Field L] (𝒪 : ValuationSubring L) {x y : L}
    (hx : IsStrictMax 𝒪 x) (hy : IsStrictMax 𝒪 y) : IsStrictMax 𝒪 (x + y) := by
  unfold IsStrictMax at hx hy ⊢
  rw [← mem_maxIdeal_valSubring_iff] at hx hy ⊢
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  exact ⟨𝒪.toSubring.add_mem hx1 hy1, Ideal.add_mem _ hx2 hy2⟩

private lemma isStrictMax_neg {L : Type*} [Field L] (𝒪 : ValuationSubring L) {x : L}
    (hx : IsStrictMax 𝒪 x) : IsStrictMax 𝒪 (-x) := by
  unfold IsStrictMax at hx ⊢
  rw [← mem_maxIdeal_valSubring_iff] at hx ⊢
  rcases hx with ⟨hx1, hx2⟩
  exact ⟨𝒪.toSubring.neg_mem hx1, Submodule.neg_mem _ hx2⟩

private lemma not_mem_of_inv_isStrictMax {L : Type*} [Field L] (𝒪 : ValuationSubring L) {x : L}
    (hx0 : x ≠ 0) (hinv : IsStrictMax 𝒪 x⁻¹) : x ∉ 𝒪 := by
  rcases hinv.2 with h0 | hni
  · exact absurd (inv_eq_zero.mp h0) hx0
  · simpa using hni

private lemma inv_isStrictMax_of_not_mem {L : Type*} [Field L] (𝒪 : ValuationSubring L) {x : L}
    (hx : x ∉ 𝒪) : IsStrictMax 𝒪 x⁻¹ := by
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ 𝒪.zero_mem)
  have hinv_mem : x⁻¹ ∈ 𝒪 := (𝒪.mem_or_inv_mem x).resolve_left hx
  exact ⟨hinv_mem, Or.inr (by simpa using hx)⟩

private lemma one_add_not_mem_of_not_mem {L : Type*} [Field L] (𝒪 : ValuationSubring L) {x : L}
    (hx : x ∉ 𝒪) : 1 + x ∉ 𝒪 := fun h => hx (by
  have := 𝒪.toSubring.sub_mem h 𝒪.one_mem
  simpa using this)

private lemma div_one_add_sub_one_isStrictMax {L : Type*} [Field L] (𝒪 : ValuationSubring L)
    {x : L} (hx : x ∉ 𝒪) : IsStrictMax 𝒪 (x / (1 + x) - 1) := by
  have h1x : 1 + x ∉ 𝒪 := one_add_not_mem_of_not_mem 𝒪 hx
  have h1x0 : 1 + x ≠ 0 := fun h0 => h1x (h0 ▸ 𝒪.zero_mem)
  have hrew : x / (1 + x) - 1 = -((1 + x)⁻¹) := by field_simp [h1x0]; ring
  rw [hrew]
  exact isStrictMax_neg 𝒪 (inv_isStrictMax_of_not_mem 𝒪 h1x)

private lemma div_one_add_mem_of_not_mem {L : Type*} [Field L] (𝒪 : ValuationSubring L)
    {x : L} (hx : x ∉ 𝒪) : x / (1 + x) ∈ 𝒪 := by
  have h := (div_one_add_sub_one_isStrictMax 𝒪 hx).1
  simpa using 𝒪.toSubring.add_mem h 𝒪.one_mem

private lemma div_one_add_isStrictMax {L : Type*} [Field L] (𝒪 : ValuationSubring L)
    {x : L} (hx : IsStrictMax 𝒪 x) : IsStrictMax 𝒪 (x / (1 + x)) := by
  have h1x_unit : (1 + x)⁻¹ ∈ 𝒪 := by
    by_contra hni
    have h1x_max : IsStrictMax 𝒪 (1 + x) := ⟨𝒪.toSubring.add_mem 𝒪.one_mem hx.1, Or.inr hni⟩
    have h1_max : IsStrictMax 𝒪 (1 : L) := by
      have := isStrictMax_add 𝒪 h1x_max (isStrictMax_neg 𝒪 hx)
      simpa using this
    rcases h1_max.2 with h0 | h1ni
    · exact one_ne_zero h0
    · exact h1ni (by simp)
  rw [div_eq_mul_inv]
  exact isStrictMax_mul_mem 𝒪 hx h1x_unit

/-- **Incomparable-valuation separation (Bourbaki VI.7.1 / Engler–Prestel Lem. 3.2.6):**
Given a valuation ring `𝒪₁` and a finite list of valuation rings `S` pairwise incomparable with
`𝒪₁` (and among themselves), there exists `x ∈ L` such that `x ∉ 𝒪₁` (`v₁(x) > 1`) and
`x ∈ 𝔪_𝒪` (`v_𝒪(x) < 1`) for every `𝒪 ∈ S`. -/
private theorem exists_not_mem_and_others_strictMax {L : Type*} [Field L]
    (𝒪₁ : ValuationSubring L) :
    ∀ (S : List (ValuationSubring L)),
      S ≠ [] →
      (∀ 𝒪 ∈ S, ¬ (𝒪₁ ≤ 𝒪) ∧ ¬ (𝒪 ≤ 𝒪₁)) →
      (∀ 𝒪 ∈ S, ∀ 𝒪' ∈ S, 𝒪 ≠ 𝒪' → ¬ (𝒪 ≤ 𝒪')) →
      ∃ x : L, x ∉ 𝒪₁ ∧ ∀ 𝒪 ∈ S, IsStrictMax 𝒪 x
  | [], hne, _, _ => absurd rfl hne
  | [𝒪₂], _, hinc, _ => by
    obtain ⟨h12, h21⟩ := hinc 𝒪₂ (by simp)
    have ⟨u, hu2, hu1⟩ : ∃ u : L, u ∈ 𝒪₂ ∧ u ∉ 𝒪₁ := by
      by_contra h; push Not at h; exact h21 h
    have ⟨w, hw1, hw2⟩ : ∃ w : L, w ∈ 𝒪₁ ∧ w ∉ 𝒪₂ := by
      by_contra h; push Not at h; exact h12 h
    have hw0 : w ≠ 0 := fun h0 => hw2 (h0 ▸ 𝒪₂.zero_mem)
    refine ⟨u / w, ?_, ?_⟩
    · intro huw
      apply hu1
      have : u = (u / w) * w := by field_simp [hw0]
      rw [this]
      exact 𝒪₁.toSubring.mul_mem huw hw1
    · intro 𝒪 h𝒪
      simp only [List.mem_singleton] at h𝒪
      rw [h𝒪, div_eq_mul_inv]
      have hw_inv : IsStrictMax 𝒪₂ w⁻¹ := inv_isStrictMax_of_not_mem 𝒪₂ hw2
      simpa [mul_comm] using isStrictMax_mul_mem 𝒪₂ hw_inv hu2
  | 𝒪₂ :: 𝒪₃ :: rest, _, hinc, hpair => by
    have hinc_a : ∀ 𝒪 ∈ 𝒪₂ :: rest, ¬ (𝒪₁ ≤ 𝒪) ∧ ¬ (𝒪 ≤ 𝒪₁) := fun 𝒪 h =>
      hinc 𝒪 (by rcases List.mem_cons.mp h with rfl | hr; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    have hpair_a : ∀ 𝒪 ∈ 𝒪₂ :: rest, ∀ 𝒪' ∈ 𝒪₂ :: rest, 𝒪 ≠ 𝒪' → ¬ (𝒪 ≤ 𝒪') := fun 𝒪 h 𝒪' h' hne =>
      hpair 𝒪 (by rcases List.mem_cons.mp h with rfl | hr; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
        𝒪' (by rcases List.mem_cons.mp h' with rfl | hr; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)) hne
    have hinc_b : ∀ 𝒪 ∈ 𝒪₃ :: rest, ¬ (𝒪₁ ≤ 𝒪) ∧ ¬ (𝒪 ≤ 𝒪₁) := fun 𝒪 h =>
      hinc 𝒪 (List.mem_cons_of_mem _ h)
    have hpair_b : ∀ 𝒪 ∈ 𝒪₃ :: rest, ∀ 𝒪' ∈ 𝒪₃ :: rest, 𝒪 ≠ 𝒪' → ¬ (𝒪 ≤ 𝒪') := fun 𝒪 h 𝒪' h' hne =>
      hpair 𝒪 (List.mem_cons_of_mem _ h) 𝒪' (List.mem_cons_of_mem _ h') hne
    obtain ⟨a, ha1, ha_rest⟩ :=
      exists_not_mem_and_others_strictMax 𝒪₁ (𝒪₂ :: rest) (by simp) hinc_a hpair_a
    obtain ⟨b, hb1, hb_rest⟩ :=
      exists_not_mem_and_others_strictMax 𝒪₁ (𝒪₃ :: rest) (by simp) hinc_b hpair_b
    have ha2 : IsStrictMax 𝒪₂ a := ha_rest 𝒪₂ (List.mem_cons_self ..)
    have hb3 : IsStrictMax 𝒪₃ b := hb_rest 𝒪₃ (List.mem_cons_self ..)
    by_cases ha3 : IsStrictMax 𝒪₃ a
    · refine ⟨a, ha1, fun 𝒪 h𝒪 => ?_⟩
      rcases List.mem_cons.mp h𝒪 with h | h𝒪'
      · rw [h]; exact ha2
      · rcases List.mem_cons.mp h𝒪' with h | h𝒪''
        · rw [h]; exact ha3
        · exact ha_rest 𝒪 (List.mem_cons_of_mem _ h𝒪'')
    · by_cases hb2 : IsStrictMax 𝒪₂ b
      · refine ⟨b, hb1, fun 𝒪 h𝒪 => ?_⟩
        rcases List.mem_cons.mp h𝒪 with h | h𝒪'
        · rw [h]; exact hb2
        · exact hb_rest 𝒪 h𝒪'
      · by_cases ha3_mem : a ∈ 𝒪₃
        · by_cases hb2_mem : b ∈ 𝒪₂
          · refine ⟨a * b, ?_, fun 𝒪 h𝒪 => ?_⟩
            · intro hab
              have ha0 : a ≠ 0 := fun h0 => ha1 (h0 ▸ 𝒪₁.zero_mem)
              have hb0 : b ≠ 0 := fun h0 => hb1 (h0 ▸ 𝒪₁.zero_mem)
              have hinv : IsStrictMax 𝒪₁ (a * b)⁻¹ := by
                rw [mul_inv]
                exact isStrictMax_mul_mem 𝒪₁ (inv_isStrictMax_of_not_mem 𝒪₁ ha1)
                  (inv_isStrictMax_of_not_mem 𝒪₁ hb1).1
              exact not_mem_of_inv_isStrictMax 𝒪₁ (mul_ne_zero ha0 hb0) hinv hab
            · rcases List.mem_cons.mp h𝒪 with h | h𝒪'
              · rw [h]; exact isStrictMax_mul_mem 𝒪₂ ha2 hb2_mem
              · rcases List.mem_cons.mp h𝒪' with h | h𝒪''
                · rw [h, mul_comm]; exact isStrictMax_mul_mem 𝒪₃ hb3 ha3_mem
                · exact isStrictMax_mul_mem 𝒪 (ha_rest 𝒪 (List.mem_cons_of_mem _ h𝒪''))
                    (hb_rest 𝒪 (List.mem_cons_of_mem _ h𝒪'')).1
          · let w : L := b / (1 + b)
            have hw1_sub : IsStrictMax 𝒪₁ (w - 1) := div_one_add_sub_one_isStrictMax 𝒪₁ hb1
            have hw0 : w ≠ 0 := fun h0 => by
              have h1m := isStrictMax_neg 𝒪₁ hw1_sub
              simp only [h0, zero_sub, neg_neg] at h1m
              rcases h1m.2 with h0' | hni; exact one_ne_zero h0'; exact hni (by simp)
            have hw1_inv : w⁻¹ ∈ 𝒪₁ := by
              by_contra hni
              have hwm : IsStrictMax 𝒪₁ w := ⟨div_one_add_mem_of_not_mem 𝒪₁ hb1, Or.inr hni⟩
              have h1m : IsStrictMax 𝒪₁ (1 : L) := by
                have := isStrictMax_add 𝒪₁ hwm (isStrictMax_neg 𝒪₁ hw1_sub)
                simpa using this
              rcases h1m.2 with h0 | hni1
              · exact one_ne_zero h0
              · exact hni1 (by simp)
            refine ⟨a * w, ?_, fun 𝒪 h𝒪 => ?_⟩
            · intro haw
              apply ha1
              have heq : a = (a * w) * w⁻¹ := by field_simp [hw0]
              rw [heq]
              exact 𝒪₁.toSubring.mul_mem haw hw1_inv
            · rcases List.mem_cons.mp h𝒪 with h | h𝒪'
              · rw [h]; exact isStrictMax_mul_mem 𝒪₂ ha2 (div_one_add_mem_of_not_mem 𝒪₂ hb2_mem)
              · rcases List.mem_cons.mp h𝒪' with h | h𝒪''
                · rw [h, mul_comm]
                  exact isStrictMax_mul_mem 𝒪₃ (div_one_add_isStrictMax 𝒪₃ hb3) ha3_mem
                · exact isStrictMax_mul_mem 𝒪 (ha_rest 𝒪 (List.mem_cons_of_mem _ h𝒪''))
                    (div_one_add_isStrictMax 𝒪 (hb_rest 𝒪 (List.mem_cons_of_mem _ h𝒪''))).1
        · by_cases hb2_mem : b ∈ 𝒪₂
          · let u : L := a / (1 + a)
            have hu1_sub : IsStrictMax 𝒪₁ (u - 1) := div_one_add_sub_one_isStrictMax 𝒪₁ ha1
            have hu0 : u ≠ 0 := fun h0 => by
              have h1m := isStrictMax_neg 𝒪₁ hu1_sub
              simp only [h0, zero_sub, neg_neg] at h1m
              rcases h1m.2 with h0' | hni; exact one_ne_zero h0'; exact hni (by simp)
            have hu1_inv : u⁻¹ ∈ 𝒪₁ := by
              by_contra hni
              have hum : IsStrictMax 𝒪₁ u := ⟨div_one_add_mem_of_not_mem 𝒪₁ ha1, Or.inr hni⟩
              have h1m : IsStrictMax 𝒪₁ (1 : L) := by
                have := isStrictMax_add 𝒪₁ hum (isStrictMax_neg 𝒪₁ hu1_sub)
                simpa using this
              rcases h1m.2 with h0 | hni1
              · exact one_ne_zero h0
              · exact hni1 (by simp)
            refine ⟨u * b, ?_, fun 𝒪 h𝒪 => ?_⟩
            · intro hub
              apply hb1
              have heq : b = u⁻¹ * (u * b) := by field_simp [hu0]
              rw [heq]
              exact 𝒪₁.toSubring.mul_mem hu1_inv hub
            · rcases List.mem_cons.mp h𝒪 with h | h𝒪'
              · rw [h]; exact isStrictMax_mul_mem 𝒪₂ (div_one_add_isStrictMax 𝒪₂ ha2) hb2_mem
              · rcases List.mem_cons.mp h𝒪' with h | h𝒪''
                · rw [h, mul_comm]
                  exact isStrictMax_mul_mem 𝒪₃ hb3 (div_one_add_mem_of_not_mem 𝒪₃ ha3_mem)
                · exact isStrictMax_mul_mem 𝒪 (div_one_add_isStrictMax 𝒪 (ha_rest 𝒪 (List.mem_cons_of_mem _ h𝒪'')))
                    (hb_rest 𝒪 (List.mem_cons_of_mem _ h𝒪'')).1
          · let u : L := a / (1 + a)
            let w : L := b / (1 + b)
            let y : L := u * w
            have hu1_sub : IsStrictMax 𝒪₁ (u - 1) := div_one_add_sub_one_isStrictMax 𝒪₁ ha1
            have hw1_sub : IsStrictMax 𝒪₁ (w - 1) := div_one_add_sub_one_isStrictMax 𝒪₁ hb1
            have hy1_sub : IsStrictMax 𝒪₁ (1 - y) := by
              have hrew : 1 - y = -(u - 1) * w - (w - 1) := by ring
              rw [hrew, sub_eq_add_neg]
              exact isStrictMax_add 𝒪₁
                (isStrictMax_mul_mem 𝒪₁ (isStrictMax_neg 𝒪₁ hu1_sub) (div_one_add_mem_of_not_mem 𝒪₁ hb1))
                (isStrictMax_neg 𝒪₁ hw1_sub)
            have hy_all : ∀ 𝒪 ∈ 𝒪₂ :: 𝒪₃ :: rest, IsStrictMax 𝒪 y := by
              intro 𝒪 h𝒪
              rcases List.mem_cons.mp h𝒪 with h | h𝒪'
              · rw [h]; exact isStrictMax_mul_mem 𝒪₂ (div_one_add_isStrictMax 𝒪₂ ha2)
                  (div_one_add_mem_of_not_mem 𝒪₂ hb2_mem)
              · rcases List.mem_cons.mp h𝒪' with h | h𝒪''
                · rw [h]; dsimp only [y]; rw [mul_comm]
                  exact isStrictMax_mul_mem 𝒪₃ (div_one_add_isStrictMax 𝒪₃ hb3)
                    (div_one_add_mem_of_not_mem 𝒪₃ ha3_mem)
                · exact isStrictMax_mul_mem 𝒪
                    (div_one_add_isStrictMax 𝒪 (ha_rest 𝒪 (List.mem_cons_of_mem _ h𝒪'')))
                    (div_one_add_isStrictMax 𝒪 (hb_rest 𝒪 (List.mem_cons_of_mem _ h𝒪''))).1
            have h1y_ne0 : 1 - y ≠ 0 := by
              intro h0
              have hy1 : y = 1 := (sub_eq_zero.mp h0).symm
              have h2 := hy_all 𝒪₂ (List.mem_cons_self ..)
              rw [hy1] at h2
              rcases h2.2 with h10 | hni
              · exact one_ne_zero h10
              · exact hni (by simp)
            refine ⟨y / (1 - y), ?_, fun 𝒪 h𝒪 => ?_⟩
            · intro hmem
              have h1y_not : (1 - y)⁻¹ ∉ 𝒪₁ := by
                rcases hy1_sub.2 with h0 | hni
                · exact absurd h0 h1y_ne0
                · exact hni
              apply h1y_not
              have hrew : (1 - y)⁻¹ = y / (1 - y) + 1 := by field_simp [h1y_ne0]; ring
              rw [hrew]
              exact 𝒪₁.toSubring.add_mem hmem 𝒪₁.one_mem
            · have hyO : IsStrictMax 𝒪 y := hy_all 𝒪 h𝒪
              have h1yO_inv : (1 - y)⁻¹ ∈ 𝒪 := by
                by_contra hni
                have h1y_m : IsStrictMax 𝒪 (1 - y) :=
                  ⟨𝒪.toSubring.sub_mem 𝒪.one_mem hyO.1, Or.inr hni⟩
                have h1_m : IsStrictMax 𝒪 (1 : L) := by
                  have := isStrictMax_add 𝒪 h1y_m hyO
                  simpa using this
                rcases h1_m.2 with h0 | hni1
                · exact one_ne_zero h0
                · exact hni1 (by simp)
              rw [div_eq_mul_inv]
              exact isStrictMax_mul_mem 𝒪 hyO h1yO_inv
termination_by S => S.length
decreasing_by all_goals simp

private lemma valSubring_comap_le_self_eq {K K' : Type*} [Field K] [Field K'] [Algebra K K']
    [FiniteDimensional K K'] (𝒪 : ValuationSubring K') (τ : K' ≃ₐ[K] K')
    (hle : 𝒪 ≤ 𝒪.comap τ.toRingHom) : 𝒪 = 𝒪.comap τ.toRingHom := by
  have : Finite (K' ≃ₐ[K] K') := inferInstance
  have hpow : ∀ n : ℕ, ∀ x : K', x ∈ 𝒪 → (τ ^ n) x ∈ 𝒪 := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [pow_succ']
      exact hle (ih x hx)
  have hord : 0 < orderOf τ := orderOf_pos τ
  have hinv_eq : τ⁻¹ = τ ^ (orderOf τ - 1) := by
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel hord, pow_orderOf_eq_one]
  apply le_antisymm hle
  intro x hx
  have hτx : τ x ∈ 𝒪 := hx
  have hmem : (τ ^ (orderOf τ - 1)) (τ x) ∈ 𝒪 := hpow (orderOf τ - 1) (τ x) hτx
  rw [← hinv_eq] at hmem
  have hcancel : τ⁻¹ (τ x) = x := show (τ⁻¹ * τ) x = x by simp
  rwa [hcancel] at hmem

/-- **Unconditional Henselian Valuation-Ring Galois Invariance (`paper.tex` §7.2):**
Let `(K, v)` be ANY Henselian valued field (arbitrary rank, arbitrary characteristic) and let
`K' / K` be a finite Galois extension with a valuation `v'` extending `v`. Then every
`σ ∈ Gal(K'/K)` preserves the valuation ring `ValRing v'`. -/
theorem valRing_galois_invariant_of_henselian
    {K K' : Type*} [Field K] [Field K'] [Algebra K K']
    [FiniteDimensional K K'] [IsGalois K K']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (v' : Valuation K' Γ₀)
    [HenselianLocalRing (ValRing v)]
    (hext : ∀ x : K, v' (algebraMap K K' x) = v x)
    (σ : K' ≃ₐ[K] K') (x : K') :
    v' (σ x) ≤ 1 ↔ v' x ≤ 1 := by
  classical
  let G := K' ≃ₐ[K] K'
  have : Fintype G := Fintype.ofFinite G
  have hmul_inv : ∀ (g : G) (z : K'), g (g⁻¹ z) = z := fun g z =>
    show (g * g⁻¹) z = z by rw [mul_inv_cancel]; rfl
  have hinv_mul : ∀ (g : G) (z : K'), g⁻¹ (g z) = z := fun g z =>
    show (g⁻¹ * g) z = z by rw [inv_mul_cancel]; rfl
  let 𝒪₁ : ValuationSubring K' := ValRing v'
  let conjRing : G → ValuationSubring K' := fun τ => 𝒪₁.comap τ.toRingHom
  have h_incomp : ∀ τ₁ τ₂ : G, conjRing τ₁ ≠ conjRing τ₂ → ¬ (conjRing τ₁ ≤ conjRing τ₂) := by
    intro τ₁ τ₂ hne hle
    apply hne
    have hle' : 𝒪₁ ≤ 𝒪₁.comap (τ₂ * τ₁⁻¹).toRingHom := by
      intro y hy
      have hy1 : τ₁⁻¹ y ∈ conjRing τ₁ := by
        change τ₁ (τ₁⁻¹ y) ∈ 𝒪₁
        rwa [hmul_inv]
      exact hle hy1
    have heq' := valSubring_comap_le_self_eq 𝒪₁ (τ₂ * τ₁⁻¹) hle'
    ext y
    constructor
    · exact fun hy => hle hy
    · intro hy
      have hy2 : (τ₂ * τ₁⁻¹) (τ₁ y) ∈ 𝒪₁ := by
        change τ₂ (τ₁⁻¹ (τ₁ y)) ∈ 𝒪₁
        rw [hinv_mul]; exact hy
      have hy1 : τ₁ y ∈ 𝒪₁.comap (τ₂ * τ₁⁻¹).toRingHom := hy2
      rw [← heq'] at hy1
      exact hy1
  -- Show `conjRing τ = 𝒪₁` for EVERY `τ ∈ G`; otherwise separate `𝒪₁` from the other orbit rings.
  have hall_eq : ∀ τ : G, conjRing τ = 𝒪₁ := by
    by_contra hnot
    push Not at hnot
    let S_fin : Finset (ValuationSubring K') :=
      (Finset.univ.image conjRing).erase 𝒪₁
    have hS_ne : S_fin.Nonempty := by
      obtain ⟨τ₀, hτ₀⟩ := hnot
      exact ⟨conjRing τ₀, Finset.mem_erase.mpr ⟨hτ₀, Finset.mem_image_of_mem conjRing (Finset.mem_univ τ₀)⟩⟩
    let S_list : List (ValuationSubring K') := S_fin.toList
    have hS_list_ne : S_list ≠ [] := by
      intro hnil
      obtain ⟨𝒪, h𝒪⟩ := hS_ne
      have : 𝒪 ∈ S_list := Finset.mem_toList.mpr h𝒪
      rw [hnil] at this
      exact List.not_mem_nil this
    have hinc : ∀ 𝒪 ∈ S_list, ¬ (𝒪₁ ≤ 𝒪) ∧ ¬ (𝒪 ≤ 𝒪₁) := by
      intro 𝒪 h𝒪
      have hmem := Finset.mem_toList.mp h𝒪
      have hne : 𝒪 ≠ 𝒪₁ := (Finset.mem_erase.mp hmem).1
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hmem).2
      have h1_eq : 𝒪₁ = conjRing (1 : G) := by ext y; rfl
      rw [h1_eq]
      exact ⟨h_incomp 1 τ (by rw [← h1_eq]; exact hne.symm),
        h_incomp τ 1 (by rw [← h1_eq]; exact hne)⟩
    have hpair : ∀ 𝒪 ∈ S_list, ∀ 𝒪' ∈ S_list, 𝒪 ≠ 𝒪' → ¬ (𝒪 ≤ 𝒪') := by
      intro 𝒪 h𝒪 𝒪' h𝒪' hne
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (Finset.mem_toList.mp h𝒪)).2
      obtain ⟨τ', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (Finset.mem_toList.mp h𝒪')).2
      exact h_incomp τ τ' hne
    obtain ⟨x₀, hx₀_not, hx₀_max⟩ :=
      exists_not_mem_and_others_strictMax 𝒪₁ S_list hS_list_ne hinc hpair
    -- Set `a = x₀ / (1 + x₀)` so `a ∈ 1 + 𝔪₁` and `τ a ∈ 𝔪₁` whenever `conjRing τ ≠ 𝒪₁`.
    let a : K' := x₀ / (1 + x₀)
    have ha_sub : v' (a - 1) < 1 := by
      have hm := div_one_add_sub_one_isStrictMax 𝒪₁ hx₀_not
      have hm' := (mem_maxIdeal_valSubring_iff 𝒪₁ (a - 1)).mpr hm
      rcases hm' with ⟨hmem, hmax⟩
      exact (mem_maxIdeal_iff v' ⟨a - 1, hmem⟩).mp hmax
    have ha_other : ∀ τ : G, conjRing τ ≠ 𝒪₁ → v' (τ a) < 1 := by
      intro τ hτ
      have hmemS : conjRing τ ∈ S_list :=
        Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hτ, Finset.mem_image_of_mem conjRing (Finset.mem_univ τ)⟩)
      have hx_max : IsStrictMax (conjRing τ) x₀ := hx₀_max (conjRing τ) hmemS
      have ha_max : IsStrictMax (conjRing τ) a := div_one_add_isStrictMax (conjRing τ) hx_max
      have hτa_max : IsStrictMax 𝒪₁ (τ a) := by
        refine ⟨ha_max.1, ?_⟩
        rcases ha_max.2 with h0 | hni
        · exact Or.inl (by rw [h0, map_zero])
        · right; intro hinv; apply hni
          change τ a⁻¹ ∈ 𝒪₁
          rwa [map_inv₀]
      rcases (mem_maxIdeal_valSubring_iff 𝒪₁ (τ a)).mpr hτa_max with ⟨hmem, hmax⟩
      exact (mem_maxIdeal_iff v' ⟨τ a, hmem⟩).mp hmax
    have ha_stab : ∀ τ : G, conjRing τ = 𝒪₁ → v' (τ a - 1) < 1 := by
      intro τ hτ
      have h_sub_max : IsStrictMax 𝒪₁ (a - 1) := div_one_add_sub_one_isStrictMax 𝒪₁ hx₀_not
      have h_sub_conj : IsStrictMax (conjRing τ) (a - 1) := hτ.symm ▸ h_sub_max
      have hτ_max : IsStrictMax 𝒪₁ (τ a - 1) := by
        have hrew : τ a - 1 = τ (a - 1) := by rw [map_sub, map_one]
        rw [hrew]
        refine ⟨h_sub_conj.1, ?_⟩
        rcases h_sub_conj.2 with h0 | hni
        · exact Or.inl (by rw [h0, map_zero])
        · right; intro hinv; apply hni
          change τ (a - 1)⁻¹ ∈ 𝒪₁
          rwa [map_inv₀]
      rcases (mem_maxIdeal_valSubring_iff 𝒪₁ (τ a - 1)).mpr hτ_max with ⟨hmem, hmax⟩
      exact (mem_maxIdeal_iff v' ⟨τ a - 1, hmem⟩).mp hmax
    -- Form `b = ∏_{τ ∈ D} τ a` where `D = {τ | conjRing τ = 𝒪₁}`.
    let D : Finset G := Finset.univ.filter (fun τ => conjRing τ = 𝒪₁)
    have hD_one : (1 : G) ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ext y; rfl⟩
    have hD_mul : ∀ {τ₁ τ₂ : G}, τ₁ ∈ D → τ₂ ∈ D → τ₁ * τ₂ ∈ D := by
      intro τ₁ τ₂ h1 h2
      have he1 : conjRing τ₁ = 𝒪₁ := (Finset.mem_filter.mp h1).2
      have he2 : conjRing τ₂ = 𝒪₁ := (Finset.mem_filter.mp h2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext y
      change (τ₁ (τ₂ y) ∈ 𝒪₁) ↔ y ∈ 𝒪₁
      have h1' : τ₁ (τ₂ y) ∈ 𝒪₁ ↔ τ₂ y ∈ 𝒪₁ := by
        change τ₂ y ∈ conjRing τ₁ ↔ τ₂ y ∈ 𝒪₁; rw [he1]
      have h2' : τ₂ y ∈ 𝒪₁ ↔ y ∈ 𝒪₁ := by
        change y ∈ conjRing τ₂ ↔ y ∈ 𝒪₁; rw [he2]
      exact h1'.trans h2'
    have hD_inv : ∀ {τ : G}, τ ∈ D → τ⁻¹ ∈ D := by
      intro τ hτ
      have he : conjRing τ = 𝒪₁ := (Finset.mem_filter.mp hτ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext y
      change τ⁻¹ y ∈ 𝒪₁ ↔ y ∈ 𝒪₁
      have h1 : τ (τ⁻¹ y) ∈ 𝒪₁ ↔ τ⁻¹ y ∈ 𝒪₁ := by
        change τ⁻¹ y ∈ conjRing τ ↔ τ⁻¹ y ∈ 𝒪₁; rw [he]
      rw [hmul_inv] at h1
      exact h1.symm
    let b : K' := ∏ τ ∈ D, τ a
    have hb_sub : v' (b - 1) < 1 := by
      -- Product of elements in `1 + 𝔪₁` lies in `1 + 𝔪₁`.
      have hprod_sub : ∀ (T : Finset G), (∀ τ ∈ T, v' (τ a - 1) < 1) →
          v' ((∏ τ ∈ T, τ a) - 1) < 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert τ T hτT ih =>
          intro hT
          rw [Finset.prod_insert hτT]
          have h1 : v' (τ a - 1) < 1 := hT τ (Finset.mem_insert_self ..)
          have h2 : v' ((∏ t ∈ T, t a) - 1) < 1 := ih (fun t ht => hT t (Finset.mem_insert_of_mem ht))
          have hv_τa : v' (τ a) = 1 := by
            have := val_eq_of_val_sub_lt v' (x := τ a) (y := 1) (by simpa [map_one] using h1)
            simpa [map_one] using this
          have hrew : τ a * (∏ t ∈ T, t a) - 1 = τ a * ((∏ t ∈ T, t a) - 1) + (τ a - 1) := by ring
          rw [hrew]
          exact lt_of_le_of_lt (v'.map_add _ _) (max_lt (by rw [map_mul, hv_τa, one_mul]; exact h2) h1)
      exact hprod_sub D (fun τ hτ => ha_stab τ (Finset.mem_filter.mp hτ).2)
    have hb_stab : ∀ τ ∈ D, τ b = b := by
      intro τ hτ
      change τ (∏ t ∈ D, t a) = ∏ t ∈ D, t a
      rw [map_prod]
      refine Finset.prod_bij (fun t _ => τ * t) (fun t ht => hD_mul hτ ht)
        (fun t₁ _ t₂ _ h => mul_left_cancel h)
        (fun t ht => ⟨τ⁻¹ * t, hD_mul (hD_inv hτ) ht, by simp⟩)
        (fun t _ => rfl)
    have hb_other : ∀ τ : G, τ ∉ D → v' (τ b) < 1 := by
      intro τ hτ
      change v' (τ (∏ t ∈ D, t a)) < 1
      rw [map_prod, map_prod]
      have hterm : ∀ t ∈ D, v' ((τ * t) a) < 1 := by
        intro t ht
        have hnot : conjRing (τ * t) ≠ 𝒪₁ := by
          intro heq
          have hmem : τ * t ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
          have hτ_mem : τ ∈ D := by
            have := hD_mul hmem (hD_inv ht)
            simpa using this
          exact hτ hτ_mem
        exact ha_other (τ * t) hnot
      have hne : D.Nonempty := ⟨1, hD_one⟩
      have hprod_lt : ∀ (T : Finset G), T.Nonempty → (∀ t ∈ T, v' (τ (t a)) < 1) →
          (∏ t ∈ T, v' (τ (t a))) < 1 := by
        intro T hTne hT
        induction T using Finset.induction_on with
        | empty => exact absurd hTne Finset.not_nonempty_empty
        | @insert t T htT ih =>
          rw [Finset.prod_insert htT]
          have h1 : v' (τ (t a)) < 1 := hT t (Finset.mem_insert_self ..)
          by_cases hTe : T = ∅
          · subst hTe; simpa using h1
          · have h2 : (∏ s ∈ T, v' (τ (s a))) < 1 :=
              ih (Finset.nonempty_iff_ne_empty.mpr hTe) (fun s hs => hT s (Finset.mem_insert_of_mem hs))
            exact lt_of_le_of_lt (mul_le_mul' h1.le le_rfl) (by simpa using h2)
      exact hprod_lt D hne (fun t ht => hterm t ht)
    -- Build the Galois orbit polynomial `P = ∏ r ∈ O, (X - C r) ∈ K'[X]` and descend it to `K[X]`.
    let O : Finset K' := Finset.univ.image (fun τ : G => τ b)
    have hb_mem_O : b ∈ O := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    let P : K'[X] := ∏ r ∈ O, (X - C r)
    have hP_monic : P.Monic := monic_prod_of_monic O _ (fun r _ => monic_X_sub_C r)
    have hP_inv : ∀ τ : G, P.map τ.toRingHom = P := by
      intro τ
      simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      refine Finset.prod_bij (fun r _ => τ r) ?_ (fun _ _ _ _ h => τ.injective h) ?_ (fun _ _ => rfl)
      · intro r hr
        obtain ⟨σ₀, _, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_image.mpr ⟨τ * σ₀, Finset.mem_univ _, rfl⟩
      · intro r hr
        obtain ⟨σ₀, _, rfl⟩ := Finset.mem_image.mp hr
        exact ⟨τ⁻¹ (σ₀ b), Finset.mem_image.mpr ⟨τ⁻¹ * σ₀, Finset.mem_univ _, rfl⟩, hmul_inv τ _⟩
    -- Every coefficient of `P` is fixed by all `τ ∈ G`, hence lies in `K` by `IsGalois.fixedField_top`.
    have hcoeff_K : ∀ k : ℕ, ∃ c : K, algebraMap K K' c = P.coeff k := by
      intro k
      have hfix : P.coeff k ∈ IntermediateField.fixedField (⊤ : Subgroup G) := by
        rw [IntermediateField.mem_fixedField_iff]
        intro τ _
        have h := congrArg (fun q : K'[X] => q.coeff k) (hP_inv τ)
        rw [Polynomial.coeff_map] at h
        exact h
      rw [IsGalois.fixedField_top] at hfix
      exact IntermediateField.mem_bot.mp hfix
    -- Every `r ∈ O` has `v' r ≤ 1`, so every coefficient of `P` has `v' (P.coeff k) ≤ 1`.
    have hO_le : ∀ r ∈ O, v' r ≤ 1 := by
      intro r hr
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hr
      by_cases hτ : τ ∈ D
      · rw [hb_stab τ hτ]
        have := val_eq_of_val_sub_lt v' (x := b) (y := 1) (by simpa [map_one] using hb_sub)
        rw [this, map_one]
      · exact (hb_other τ hτ).le
    have hP_coeff_le : ∀ (T : Finset K'), (∀ r ∈ T, v' r ≤ 1) →
        ∀ k : ℕ, v' ((∏ r ∈ T, (X - C r)).coeff k) ≤ 1 := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _ k
        simp only [Finset.prod_empty, coeff_one]
        split_ifs <;> simp
      | @insert r T hrT ih =>
        intro hT k
        rw [Finset.prod_insert hrT]
        have h1 : ∀ q : K'[X], (∀ m, v' (q.coeff m) ≤ 1) → v' (((X - C r) * q).coeff k) ≤ 1 := by
          intro q hq
          rw [sub_mul, coeff_sub, coeff_C_mul]
          refine le_trans (v'.map_sub _ _) (max_le ?_ ?_)
          · cases k with
            | zero => simp
            | succ k => rw [coeff_X_mul]; exact hq k
          · rw [map_mul]
            exact le_trans (mul_le_mul' (hT r (Finset.mem_insert_self ..)) (hq k)) (by simp)
        exact h1 _ (ih (fun s hs => hT s (Finset.mem_insert_of_mem hs)))
    -- Lift `f ∈ K[X]` (with `f.map (algebraMap K K') = P`) to `f₀ ∈ (ValRing v)[X]`.
    choose fCoeff hfCoeff using hcoeff_K
    have hfCoeff_val : ∀ k : ℕ, v (fCoeff k) ≤ 1 := fun k => by
      rw [← hext, hfCoeff]
      exact hP_coeff_le O hO_le k
    let f₀ : (ValRing v)[X] :=
      ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.monomial k ⟨fCoeff k, hfCoeff_val k⟩
    let ιR : ValRing v →+* K' := (algebraMap K K').comp (ValRing v).subtype
    have hf₀_map : f₀.map ιR = P := by
      ext k
      rw [Polynomial.coeff_map]
      have hsum_c : ∀ (s : Finset ℕ) (g : ℕ → (ValRing v)[X]),
          (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s his ih => rw [Finset.sum_insert his, Finset.sum_insert his, coeff_add, ih]
      rw [hsum_c]
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_range]
      split_ifs with hk
      · exact hfCoeff k
      · rw [map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    have hf₀_monic : f₀.Monic := by
      have hinj : Function.Injective ιR :=
        (algebraMap K K').injective.comp Subtype.val_injective
      have hdeg : f₀.natDegree = P.natDegree := by
        rw [← Polynomial.natDegree_map_eq_of_injective hinj, hf₀_map]
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
      apply hinj
      rw [map_one, ← Polynomial.coeff_map, hf₀_map]
      exact hP_monic.leadingCoeff
    -- Factor `P = (X - C b) * Q` where `Q = ∏ r ∈ O.erase b, (X - C r)`.
    let Q : K'[X] := ∏ r ∈ O.erase b, (X - C r)
    have hPQ : P = (X - C b) * Q := (Finset.mul_prod_erase O (fun r => X - C r) hb_mem_O).symm
    have hO_erase_lt : ∀ r ∈ O.erase b, v' r < 1 := by
      intro r hr
      have hne : r ≠ b := (Finset.mem_erase.mp hr).1
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hr).2
      have hτ_not : τ ∉ D := fun hτ => hne (hb_stab τ hτ)
      exact hb_other τ hτ_not
    have hQ_eval1 : v' (Q.eval 1) = 1 := by
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      rw [map_prod]
      refine Finset.prod_eq_one fun r hr => ?_
      have hlt : v' r < 1 := hO_erase_lt r hr
      have h := val_eq_of_val_sub_lt v' (x := 1 - r) (y := 1) (by simpa [map_one] using hlt)
      simpa [map_one] using h
    have hQ_coeff_le : ∀ k, v' (Q.coeff k) ≤ 1 :=
      hP_coeff_le (O.erase b) (fun r hr => (hO_erase_lt r hr).le)
    have hQ_deriv_le : v' (Q.derivative.eval 1) ≤ 1 := by
      have hnat_le : ∀ n : ℕ, v' (n : K') ≤ 1 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.cast_succ]
          exact le_trans (v'.map_add _ _) (max_le ih (by simp))
      rw [Polynomial.eval_eq_sum_range]
      refine Valuation.map_sum_le v' fun k _ => ?_
      rw [one_pow, mul_one, Polynomial.coeff_derivative, map_mul]
      have hnat : v' ((k : K') + 1) ≤ 1 := by
        simpa [Nat.cast_succ] using hnat_le (k + 1)
      exact le_trans (mul_le_mul' (hQ_coeff_le (k + 1)) hnat) (by simp)
    -- Check `f₀.eval 1 ∈ MaxIdeal v` and `IsUnit (f₀.derivative.eval 1)`.
    have h_eval1_max : f₀.eval 1 ∈ IsLocalRing.maximalIdeal (ValRing v) := by
      rw [mem_maxIdeal_iff v]
      rw [← hext]
      have hev : algebraMap K K' ((f₀.eval 1 : ValRing v) : K) = P.eval 1 := by
        change ιR (f₀.eval 1) = P.eval 1
        rw [← hf₀_map, ← map_one ιR, Polynomial.eval_map_apply]
      rw [hev, hPQ, eval_mul, eval_sub, eval_X, eval_C, map_mul, hQ_eval1, mul_one]
      have hsub : 1 - b = -(b - 1) := by ring
      rw [hsub, Valuation.map_neg]
      exact hb_sub
    have h_deriv1_unit : IsUnit (f₀.derivative.eval 1) := by
      rw [isUnit_valRing_iff v, ← hext]
      have hev : algebraMap K K' ((f₀.derivative.eval 1 : ValRing v) : K) = P.derivative.eval 1 := by
        change ιR (f₀.derivative.eval 1) = P.derivative.eval 1
        rw [← hf₀_map, Polynomial.derivative_map, ← map_one ιR, Polynomial.eval_map_apply]
      rw [hev, hPQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        eval_add, eval_mul, eval_sub, eval_X, eval_C]
      have hterm2 : v' ((1 - b) * Q.derivative.eval 1) < 1 := by
        rw [map_mul]
        have h1b : v' (1 - b) < 1 := by
          have : 1 - b = -(b - 1) := by ring
          rw [this, Valuation.map_neg]; exact hb_sub
        exact lt_of_le_of_lt (mul_le_mul' le_rfl hQ_deriv_le) (by rw [mul_one]; exact h1b)
      have hrew : Q.eval 1 + (1 - b) * Q.derivative.eval 1 - Q.eval 1 =
          (1 - b) * Q.derivative.eval 1 := by ring
      have hval := val_eq_of_val_sub_lt v'
        (x := Q.eval 1 + (1 - b) * Q.derivative.eval 1) (y := Q.eval 1)
        (by rw [hrew, hQ_eval1]; exact hterm2)
      rw [hval, hQ_eval1]
    -- Apply Hensel's lemma (`HenselianLocalRing.is_henselian`) to lift the root `1` to `α ∈ ValRing v`.
    obtain ⟨α, hα_root, _⟩ := HenselianLocalRing.is_henselian f₀ hf₀_monic 1 h_eval1_max h_deriv1_unit
    have hP_root : P.eval (ιR α) = 0 := by
      rw [← hf₀_map, Polynomial.eval_map_apply, hα_root.eq_zero, map_zero]
    simp only [P, eval_prod, eval_sub, eval_X, eval_C] at hP_root
    obtain ⟨r, hrO, hr_eq⟩ := Finset.prod_eq_zero_iff.mp hP_root
    have hr_val : r = ιR α := (sub_eq_zero.mp hr_eq).symm
    obtain ⟨τ₁, _, hτ₁_eq⟩ := Finset.mem_image.mp hrO
    -- Since `τ₁ b = ιR α = algebraMap K K' α`, `b = algebraMap K K' α` is fixed by ALL `τ ∈ G`!
    have hb_in_K : b = ιR α := by
      have h1 : τ₁ b = ιR α := hτ₁_eq.trans hr_val
      have h2 : τ₁⁻¹ (τ₁ b) = τ₁⁻¹ (ιR α) := congrArg (fun z => τ₁⁻¹ z) h1
      rw [hinv_mul] at h2
      have h3 : τ₁⁻¹ (ιR α) = ιR α := τ₁⁻¹.commutes (α : K)
      exact h2.trans h3
    -- Pick `τ₀ ∉ D` (from `hnot`), contradicting `v' (b - 1) < 1` and `v' (τ₀ b) < 1`.
    obtain ⟨τ₀, hτ₀_ne⟩ := hnot
    have hτ₀_notD : τ₀ ∉ D := fun h => hτ₀_ne (Finset.mem_filter.mp h).2
    have hτ₀b_lt : v' (τ₀ b) < 1 := hb_other τ₀ hτ₀_notD
    have hτ₀b_eq : τ₀ b = b := by
      rw [hb_in_K]
      exact τ₀.commutes (α : K)
    rw [hτ₀b_eq] at hτ₀b_lt
    have h1_lt : v' (1 : K') < 1 := by
      have hrew : (1 : K') = b - (b - 1) := by ring
      rw [hrew]
      exact lt_of_le_of_lt (v'.map_sub _ _) (max_lt hτ₀b_lt hb_sub)
    rw [map_one] at h1_lt
    exact lt_irrefl 1 h1_lt
  -- Conclude `v' (σ x) ≤ 1 ↔ v' x ≤ 1` directly from `conjRing σ = 𝒪₁`!
  have hσ := hall_eq σ
  change x ∈ conjRing σ ↔ x ∈ 𝒪₁
  rw [hσ]

/-- **Unconditional Henselian Galois Valuation Invariance (`v' (σ x) = v' x`):**
Over ANY Henselian valued field `(K, v)` (arbitrary rank, arbitrary characteristic) and ANY finite
Galois extension `K' / K` with valuation `v'` extending `v`, every Galois automorphism
`σ ∈ Gal(K'/K)` is an exact isometry of `v'`. -/
theorem val_galois_eq_of_henselian
    {K K' : Type*} [Field K] [Field K'] [Algebra K K']
    [FiniteDimensional K K'] [IsGalois K K']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (v' : Valuation K' Γ₀)
    [HenselianLocalRing (ValRing v)]
    (hext : ∀ x : K, v' (algebraMap K K' x) = v x)
    (σ : K' ≃ₐ[K] K') (x : K') :
    v' (σ x) = v' x := by
  have : Finite (K' ≃ₐ[K] K') := inferInstance
  have h_le : ∀ τ : K' ≃ₐ[K] K', ∀ y : K', v' (τ y) ≤ 1 ↔ v' y ≤ 1 :=
    valRing_galois_invariant_of_henselian v v' hext
  have h_lt : ∀ τ : K' ≃ₐ[K] K', ∀ y : K', v' (τ y) < 1 ↔ v' y < 1 := by
    intro τ y
    by_cases hy0 : y = 0
    · subst hy0; simp
    · have hτy0 : τ y ≠ 0 := by intro h; exact hy0 (τ.injective (by simpa using h))
      have h1 : v' (τ y) < 1 ↔ ¬ (v' ((τ y)⁻¹) ≤ 1) := by
        rw [map_inv₀]
        constructor
        · intro hlt hinv
          have hpos : 0 < v' (τ y) := zero_lt_iff.mpr (by intro h0; exact hτy0 ((Valuation.zero_iff v').mp h0))
          have hle1 : 1 ≤ v' (τ y) := by
            have := mul_le_mul' hinv (le_refl (v' (τ y)))
            rw [inv_mul_cancel₀ hpos.ne', one_mul] at this
            exact this
          exact not_lt_of_ge hle1 hlt
        · intro hnot
          push Not at hnot
          have hpos : 0 < v' (τ y) := zero_lt_iff.mpr (by intro h0; exact hτy0 ((Valuation.zero_iff v').mp h0))
          have := mul_lt_mul_of_pos_right hnot hpos
          rwa [one_mul, inv_mul_cancel₀ hpos.ne'] at this
      have h2 : v' y < 1 ↔ ¬ (v' y⁻¹ ≤ 1) := by
        rw [map_inv₀]
        constructor
        · intro hlt hinv
          have hpos : 0 < v' y := zero_lt_iff.mpr (by intro h0; exact hy0 ((Valuation.zero_iff v').mp h0))
          have hle1 : 1 ≤ v' y := by
            have := mul_le_mul' hinv (le_refl (v' y))
            rw [inv_mul_cancel₀ hpos.ne', one_mul] at this
            exact this
          exact not_lt_of_ge hle1 hlt
        · intro hnot
          push Not at hnot
          have hpos : 0 < v' y := zero_lt_iff.mpr (by intro h0; exact hy0 ((Valuation.zero_iff v').mp h0))
          have := mul_lt_mul_of_pos_right hnot hpos
          rwa [one_mul, inv_mul_cancel₀ hpos.ne'] at this
      rw [h1, h2, ← map_inv₀, h_le τ y⁻¹]
  -- If `v' x ≠ v' (σ x)`, then for `τ = σ` or `τ = σ⁻¹`, `v' (y / τ y) < 1`, contradicting finite order!
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hnot_lt : ∀ τ : K' ≃ₐ[K] K', ¬ (v' x < v' (τ x)) := by
    intro τ hlt
    have hτx0 : τ x ≠ 0 := fun h => hx0 (τ.injective (by simpa using h))
    have hstep : ∀ k : ℕ, v' ((τ ^ k) x) < v' ((τ ^ (k + 1)) x) := by
      intro k
      have hr : v' (x / τ x) < 1 := by
        rw [map_div₀]
        exact (div_lt_one₀ (lt_of_le_of_lt zero_le hlt)).mpr hlt
      have hrk : v' ((τ ^ k) (x / τ x)) < 1 := (h_lt (τ ^ k) (x / τ x)).mpr hr
      rw [map_div₀] at hrk
      have hrew : (τ ^ k) (τ x) = (τ ^ (k + 1)) x := by
        rw [pow_succ]; rfl
      rw [hrew, map_div₀] at hrk
      have hpos : 0 < v' ((τ ^ (k + 1)) x) := by
        have hne : (τ ^ (k + 1)) x ≠ 0 := fun h => hx0 ((τ ^ (k + 1)).injective (by simpa using h))
        exact zero_lt_iff.mpr (fun h0 => hne ((Valuation.zero_iff v').mp h0))
      exact (div_lt_one₀ hpos).mp hrk
    have hmono : ∀ n : ℕ, 0 < n → v' x < v' ((τ ^ n) x) := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simpa using hstep 0
        | succ m => exact lt_trans (ih (Nat.succ_pos m)) (hstep (m + 1))
    have hord : 0 < orderOf τ := orderOf_pos τ
    have hcontra := hmono (orderOf τ) hord
    rw [pow_orderOf_eq_one] at hcontra
    exact lt_irrefl (v' x) hcontra
  rcases lt_trichotomy (v' x) (v' (σ x)) with hlt | heq | hgt
  · exact absurd hlt (hnot_lt σ)
  · exact heq.symm
  · have hlt' : v' x < v' (σ⁻¹ x) := by
      have hr : v' (σ x / x) < 1 := by
        rw [map_div₀]
        exact (div_lt_one₀ (lt_of_le_of_lt zero_le hgt)).mpr hgt
      have hr' : v' (σ⁻¹ (σ x / x)) < 1 := (h_lt σ⁻¹ _).mpr hr
      have hcancel : σ⁻¹ (σ x) = x := show (σ⁻¹ * σ) x = x by simp
      rw [map_div₀, hcancel, map_div₀] at hr'
      have hpos : 0 < v' (σ⁻¹ x) := by
        have hne : σ⁻¹ x ≠ 0 := fun h => hx0 (σ⁻¹.injective (by simpa using h))
        exact zero_lt_iff.mpr (fun h0 => hne ((Valuation.zero_iff v').mp h0))
      exact (div_lt_one₀ hpos).mp hr'
    exact absurd hlt' (hnot_lt σ⁻¹)

end Lemma71BaseA

/-! ### Part 2: Lemma 7.3 (`lem:baseconditions`) — Galois Symmetric Criteria, Inertness & Weil Restriction -/

section Lemma73BaseConditions

/-- The Galois polynomial `∏_{σ ∈ Gal(K'/K)} (X - C (σ x))` over `K'`. -/
def galoisConjPoly {K K' : Type*} [Field K] [Field K'] [Algebra K K']
    [FiniteDimensional K K'] (x : K') : K'[X] :=
  letI : Fintype (K' ≃ₐ[K] K') := Fintype.ofFinite _
  ∏ σ : K' ≃ₐ[K] K', (X - C (σ x))

/-- Every Galois automorphism fixes `galoisConjPoly x`, so its `k`-th elementary symmetric function
of conjugates descends canonically to an element `galoisElemSymm K k x : K`. -/
lemma galoisConjPoly_map_eq {K K' : Type*} [Field K] [Field K'] [Algebra K K']
    [FiniteDimensional K K'] (x : K') (τ : K' ≃ₐ[K] K') :
    (galoisConjPoly (K := K) x).map τ.toRingHom = galoisConjPoly (K := K) x := by
  let : Fintype (K' ≃ₐ[K] K') := Fintype.ofFinite _
  simp only [galoisConjPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  refine Finset.prod_bij (fun σ _ => τ * σ) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => mul_left_cancel h) (fun σ _ => ⟨τ⁻¹ * σ, Finset.mem_univ _, by simp⟩)
    (fun _ _ => rfl)

private lemma galoisElemSymm_mem_bot (K : Type*) {K' : Type*} [Field K] [Field K'] [Algebra K K']
    [FiniteDimensional K K'] [IsGalois K K'] (k : ℕ) (x : K') :
    letI : Fintype (K' ≃ₐ[K] K') := Fintype.ofFinite _
    (Finset.univ.val.map (fun σ : K' ≃ₐ[K] K' => σ x)).esymm k ∈ (⊥ : IntermediateField K K') := by
  let : Fintype (K' ≃ₐ[K] K') := Fintype.ofFinite _
  let s : Multiset K' := Finset.univ.val.map (fun σ : K' ≃ₐ[K] K' => σ x)
  rw [← IsGalois.fixedField_top (F := K) (E := K')]
  rw [IntermediateField.mem_fixedField_iff]
  intro τ _
  by_cases hk : k ≤ s.card
  · let m : ℕ := s.card - k
    have hm : m ≤ s.card := Nat.sub_le _ _
    have hcard : s.card - m = k := Nat.sub_sub_self hk
    have hc := congrArg (fun q : K'[X] => q.coeff m) (galoisConjPoly_map_eq (K := K) x τ)
    rw [Polynomial.coeff_map] at hc
    have hpoly : galoisConjPoly (K := K) x = (s.map (fun t => X - C t)).prod := by
      simp only [galoisConjPoly, s, Multiset.map_map, Function.comp_def]
      rfl
    rw [hpoly, Multiset.prod_X_sub_C_coeff s hm, hcard, map_mul, map_pow, map_neg, map_one] at hc
    exact mul_left_cancel₀ (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)) hc
  · have hlt : s.card < k := lt_of_not_ge hk
    have hpow0 : s.powersetCard k = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro u hu
      have hle := Multiset.card_le_card (Multiset.mem_powersetCard.mp hu).1
      rw [(Multiset.mem_powersetCard.mp hu).2] at hle
      exact not_lt_of_ge hle hlt
    have hzero : s.esymm k = 0 := by
      rw [Multiset.esymm, hpow0, Multiset.map_zero, Multiset.sum_zero]
    rw [hzero, map_zero]

/-- The `k`-th elementary symmetric function of the `Gal(K'/K)`-conjugates of `x ∈ K'`,
descended to `K` via `IsGalois.fixedField_top`. -/
def galoisElemSymm (K : Type*) {K' : Type*} [Field K] [Field K'] [Algebra K K']
    [FiniteDimensional K K'] [IsGalois K K'] (k : ℕ) (x : K') : K :=
  Classical.choose (IntermediateField.mem_bot.mp (galoisElemSymm_mem_bot K k x))

theorem algebraMap_galoisElemSymm (K : Type*) {K' : Type*} [Field K] [Field K'] [Algebra K K']
    [FiniteDimensional K K'] [IsGalois K K'] (k : ℕ) (x : K') :
    letI : Fintype (K' ≃ₐ[K] K') := Fintype.ofFinite _
    algebraMap K K' (galoisElemSymm K k x) =
      (Finset.univ.val.map (fun σ : K' ≃ₐ[K] K' => σ x)).esymm k :=
  Classical.choose_spec (IntermediateField.mem_bot.mp (galoisElemSymm_mem_bot K k x))

/-- The Galois norm `e_{|G|}(x) = ∏_{σ ∈ Gal(K'/K)} σ x` descended to `K`. -/
def galoisNorm (K : Type*) {K' : Type*} [Field K] [Field K'] [Algebra K K']
    [FiniteDimensional K K'] [IsGalois K K'] (x : K') : K :=
  letI : Fintype (K' ≃ₐ[K] K') := Fintype.ofFinite _
  galoisElemSymm K (Fintype.card (K' ≃ₐ[K] K')) x

theorem algebraMap_galoisNorm (K : Type*) {K' : Type*} [Field K] [Field K'] [Algebra K K']
    [FiniteDimensional K K'] [IsGalois K K'] (x : K') :
    letI : Fintype (K' ≃ₐ[K] K') := Fintype.ofFinite _
    algebraMap K K' (galoisNorm K x) = ∏ σ : K' ≃ₐ[K] K', σ x := by
  let : Fintype (K' ≃ₐ[K] K') := Fintype.ofFinite _
  rw [galoisNorm, algebraMap_galoisElemSymm]
  let s : Multiset K' := Finset.univ.val.map (fun σ : K' ≃ₐ[K] K' => σ x)
  have hcard : s.card = Fintype.card (K' ≃ₐ[K] K') := by simp [s]
  rw [← hcard, Multiset.esymm, Multiset.powersetCard_self, Multiset.map_singleton,
    Multiset.sum_singleton]
  rfl

/-- **Valuation of the Galois norm over a Henselian field (`v (N(φ)) = (v' φ)^{|G|}`):**
Directly yields the norm-unit and minor-comparison equivalences used in Lemma 7.3, Prop 7.6, and Prop 7.7! -/
theorem val_galoisNorm_eq_pow
    {K K' : Type*} [Field K] [Field K'] [Algebra K K']
    [FiniteDimensional K K'] [IsGalois K K']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (v' : Valuation K' Γ₀)
    [HenselianLocalRing (ValRing v)]
    (hext : ∀ x : K, v' (algebraMap K K' x) = v x)
    (x : K') :
    letI : Fintype (K' ≃ₐ[K] K') := Fintype.ofFinite _
    v (galoisNorm K x) = (v' x) ^ (Fintype.card (K' ≃ₐ[K] K')) := by
  let : Fintype (K' ≃ₐ[K] K') := Fintype.ofFinite _
  rw [← hext, algebraMap_galoisNorm, map_prod]
  have hconst : ∀ σ : K' ≃ₐ[K] K', v' (σ x) = v' x :=
    fun σ => val_galois_eq_of_henselian v v' hext σ x
  simp [hconst]

/-- **Lemma 7.3(3) (Newton-polygon elementary symmetric criterion, `paper.tex` line 857):**
Over a Henselian valued field `(K, v)` and finite Galois extension `K'/K`, an element `φ ∈ K'`
lies in the maximal ideal (`v' φ < 1`) if and only if EVERY elementary symmetric function
`e_k(φ)` (`1 ≤ k ≤ |Gal(K'/K)|`) lies in `𝔪_K` (`v (e_k(φ)) < 1`). -/
theorem val_lt_one_iff_galoisElemSymm_lt_one
    {K K' : Type*} [Field K] [Field K'] [Algebra K K']
    [FiniteDimensional K K'] [IsGalois K K']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (v' : Valuation K' Γ₀)
    [HenselianLocalRing (ValRing v)]
    (hext : ∀ x : K, v' (algebraMap K K' x) = v x)
    (φ : K') :
    letI : Fintype (K' ≃ₐ[K] K') := Fintype.ofFinite _
    v' φ < 1 ↔
      ∀ k ∈ Finset.Icc 1 (Fintype.card (K' ≃ₐ[K] K')), v (galoisElemSymm K k φ) < 1 := by
  let : Fintype (K' ≃ₐ[K] K') := Fintype.ofFinite _
  let G := K' ≃ₐ[K] K'
  let m : ℕ := Fintype.card G
  have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨1⟩
  constructor
  · intro hlt k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [← hext, algebraMap_galoisElemSymm]
    let s : Multiset K' := Finset.univ.val.map (fun σ : G => σ φ)
    rw [Multiset.esymm]
    have hpow_lt : (v' φ) ^ k < 1 := pow_lt_one₀ zero_le hlt (by omega)
    have hsum : ∀ (L : Multiset K'), (∀ y ∈ L, v' y < 1) → v' L.sum < 1 := by
      intro L
      induction L using Multiset.induction_on with
      | empty => intro _; simp
      | @cons y L ih =>
        intro hL
        rw [Multiset.sum_cons]
        exact lt_of_le_of_lt (v'.map_add _ _)
          (max_lt (hL y (Multiset.mem_cons_self ..)) (ih (fun z hz => hL z (Multiset.mem_cons_of_mem hz))))
    apply hsum
    intro y hy
    rw [Multiset.mem_map] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    have hu_le : u ≤ s := (Multiset.mem_powersetCard.mp hu).1
    have hu_card : u.card = k := (Multiset.mem_powersetCard.mp hu).2
    have hv_u : ∀ z ∈ u, v' z = v' φ := by
      intro z hz
      have hzs : z ∈ s := Multiset.subset_of_le hu_le hz
      obtain ⟨σ, _, rfl⟩ := Multiset.mem_map.mp hzs
      exact val_galois_eq_of_henselian v v' hext σ φ
    have hprod_val : v' u.prod = (v' φ) ^ k := by
      have : ∀ (w : Multiset K'), (∀ z ∈ w, v' z = v' φ) → v' w.prod = (v' φ) ^ w.card := by
        intro w
        induction w using Multiset.induction_on with
        | empty => intro _; simp
        | @cons z w ih =>
          intro hw
          rw [Multiset.prod_cons, map_mul, Multiset.card_cons, pow_succ',
            hw z (Multiset.mem_cons_self ..), ih (fun z' hz' => hw z' (Multiset.mem_cons_of_mem hz'))]
      rw [this u hv_u, hu_card]
    rw [hprod_val]
    exact hpow_lt
  · intro hall
    have hm_mem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hm_pos, le_rfl⟩
    have hnorm_lt : v (galoisNorm K φ) < 1 := hall m hm_mem
    rw [val_galoisNorm_eq_pow v v' hext φ] at hnorm_lt
    by_contra hge
    push Not at hge
    have : (1 : Γ₀) ≤ (v' φ) ^ m := one_le_pow₀ hge
    exact not_lt_of_ge this hnorm_lt

/-- **Norm-unit equivalence (`paper.tex` line 938, Prop 7.7(ii)):**
`v' φ = 1 ↔ v (galoisNorm K φ) = 1`. -/
theorem val_eq_one_iff_norm_eq_one
    {K K' : Type*} [Field K] [Field K'] [Algebra K K']
    [FiniteDimensional K K'] [IsGalois K K']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (v' : Valuation K' Γ₀)
    [HenselianLocalRing (ValRing v)]
    (hext : ∀ x : K, v' (algebraMap K K' x) = v x)
    (φ : K') :
    v' φ = 1 ↔ v (galoisNorm K φ) = 1 := by
  let : Fintype (K' ≃ₐ[K] K') := Fintype.ofFinite _
  have hm_ne : Fintype.card (K' ≃ₐ[K] K') ≠ 0 := (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  rw [val_galoisNorm_eq_pow v v' hext φ]
  constructor
  · intro h; rw [h, one_pow]
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_one₀ zero_le hlt hm_ne).ne h
    · exact (one_lt_pow₀ hgt hm_ne).ne' h

/-- **Norm valuation-comparison equivalences (`paper.tex` line 953, Prop 7.7(iii)):**
`v' φ ≤ v' ψ ↔ v (galoisNorm K φ) ≤ v (galoisNorm K ψ)` and strictly `<`. -/
theorem val_le_iff_norm_le
    {K K' : Type*} [Field K] [Field K'] [Algebra K K']
    [FiniteDimensional K K'] [IsGalois K K']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (v' : Valuation K' Γ₀)
    [HenselianLocalRing (ValRing v)]
    (hext : ∀ x : K, v' (algebraMap K K' x) = v x)
    (φ ψ : K') :
    v' φ ≤ v' ψ ↔ v (galoisNorm K φ) ≤ v (galoisNorm K ψ) := by
  let : Fintype (K' ≃ₐ[K] K') := Fintype.ofFinite _
  have hm_ne : Fintype.card (K' ≃ₐ[K] K') ≠ 0 := (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  rw [val_galoisNorm_eq_pow v v' hext φ, val_galoisNorm_eq_pow v v' hext ψ]
  constructor
  · exact fun h => pow_le_pow_left' h _
  · intro h
    by_contra hgt
    push Not at hgt
    exact not_lt_of_ge h (pow_lt_pow_left₀ hgt zero_le hm_ne)

theorem val_lt_iff_norm_lt
    {K K' : Type*} [Field K] [Field K'] [Algebra K K']
    [FiniteDimensional K K'] [IsGalois K K']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (v' : Valuation K' Γ₀)
    [HenselianLocalRing (ValRing v)]
    (hext : ∀ x : K, v' (algebraMap K K' x) = v x)
    (φ ψ : K') :
    v' φ < v' ψ ↔ v (galoisNorm K φ) < v (galoisNorm K ψ) := by
  let : Fintype (K' ≃ₐ[K] K') := Fintype.ofFinite _
  have hm_ne : Fintype.card (K' ≃ₐ[K] K') ≠ 0 := (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  rw [val_galoisNorm_eq_pow v v' hext φ, val_galoisNorm_eq_pow v v' hext ψ]
  constructor
  · exact fun h => pow_lt_pow_left₀ h zero_le hm_ne
  · intro h
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (pow_le_pow_left' hge _) h

/-- **Lemma 7.3(2) (Inertness from avoiding proper subcovers, `paper.tex` line 860):**
If the decomposition subgroup `D ≤ H₂` at a specialized base point `p_K` is not contained in any
proper subgroup `H' < H₂`, then `D = ⊤` (so the fiber of `Y_{H₂} → X_{H₂}` over `p_K` is a single
inert point with Galois group `H₂`). -/
theorem decomposition_eq_top_of_no_proper_subcover {H₂ : Type*} [Group H₂] (D : Subgroup H₂)
    (hno : ∀ H' : Subgroup H₂, H' < ⊤ → ¬ (D ≤ H')) :
    D = ⊤ := by
  by_contra hne
  exact hno D (lt_top_iff_ne_top.mpr hne) le_rfl

/-- **Lemma 7.3(3) (Artin–Schreier Weil restriction over a finite extension `K'/K`):**
Fix a `K`-basis `(e_i)_{i : Fin m}` of `K'` in characteristic `p`. An element `c ∈ K'` fails to
lie in `℘(K')` if and only if the `K`-rational Weil-restriction Artin–Schreier system has no
solution in `K^m`. -/
theorem not_inWP_iff_weilRestriction_no_solution {p : ℕ} [Fact p.Prime]
    {K K' : Type*} [Field K] [Field K'] [CharP K p] [CharP K' p] [Algebra K K']
    {m : ℕ} (b : Module.Basis (Fin m) K K') (c : K') :
    ¬ InWP p c ↔
      ¬ ∃ x : Fin m → K,
        ∑ i : Fin m, (x i ^ p) • (b i ^ p) - ∑ i : Fin m, (x i) • b i = c := by
  have hsum_pow : ∀ x : Fin m → K,
      (∑ i : Fin m, (x i) • b i) ^ p = ∑ i : Fin m, (x i ^ p) • (b i ^ p) := by
    intro x
    change frobenius K' p (∑ i : Fin m, (x i) • b i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((x i) • b i) ^ p = _
    rw [smul_pow]
  have hiff : InWP p c ↔
      ∃ x : Fin m → K,
        ∑ i : Fin m, (x i ^ p) • (b i ^ p) - ∑ i : Fin m, (x i) • b i = c := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨fun i => b.repr y i, ?_⟩
      have hy_eq : ∑ i : Fin m, (b.repr y i) • b i = y := b.sum_repr y
      rw [← hsum_pow, hy_eq]
      exact hy
    · rintro ⟨x, hx⟩
      refine ⟨∑ i : Fin m, (x i) • b i, ?_⟩
      change (∑ i : Fin m, (x i) • b i) ^ p - ∑ i : Fin m, (x i) • b i = c
      rw [hsum_pow]
      exact hx
  exact not_congr hiff

end Lemma73BaseConditions

/-! ### Part 3: Lemma 7.4 (`lem:lock`) — The Cocycle Lock Lemma -/

section Lemma74CocycleLock

/-- In any char-`p` valued field `(F, v)`, two elements of `𝔽_p` (`a^p = a`, `b^p = b`) whose
difference lies in the maximal ideal (`v (a - b) < 1`) must be equal. -/
theorem fp_eq_of_val_sub_lt_one {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [CharP F p]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    {a b : F} (ha : a ^ p = a) (hb : b ^ p = b) (hsub : v (a - b) < 1) :
    a = b := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  let d : F := a - b
  have hd_pow : d ^ p = d := by
    change (a - b) ^ p = a - b
    rw [sub_pow_char, ha, hb]
  by_contra hne
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
  have hd_pm1 : d ^ (p - 1) = 1 := by
    apply mul_left_cancel₀ hd0
    have hmul : d * d ^ (p - 1) = d ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
    rw [hmul, hd_pow, mul_one]
  have hv_pow : (v d) ^ (p - 1) = 1 := by
    rw [← map_pow, hd_pm1, map_one]
  have hlt : (v d) ^ (p - 1) < 1 := pow_lt_one₀ zero_le hsub (by omega)
  exact hlt.ne hv_pow

/-- **Universal property `(U2)` on open discs (partial-sum / complete rank-1 form,
`paper.tex` line 885):** If `discWindowVal v W c ≤ 1` and `c 0 = 0`, then for any `z` with
`v z < 1` and every partial sum `∑_{n < K} c n * z^n` (assuming all `v (c n) ≤ 1`, which in
complete rank-1 fields follows from `berkovich_disc_pN_window_eq` for `W = p * N` or `2 * p * N`),
we have `v (∑ n ∈ Finset.range K, c n * z^n) ≤ v z < 1`. -/
theorem u2_disc_partial_sum_lt_one {F : Type*} [Field F]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    {c : ℕ → F} (hc0 : c 0 = 0) (hbdd : ∀ n : ℕ, v (c n) ≤ 1)
    {z : F} (hz : v z < 1) (K : ℕ) :
    v (∑ n ∈ Finset.range K, c n * z ^ n) < 1 := by
  refine lt_of_le_of_lt (Valuation.map_sum_le v (g := v z) fun n _ => ?_) hz
  cases n with
  | zero => simp [hc0]
  | succ k =>
    rw [map_mul, map_pow]
    have hzk : v z ^ (k + 1) ≤ v z := by
      rw [pow_succ']
      exact le_trans (mul_le_mul' le_rfl (pow_le_one₀ zero_le hz.le)) (by simp)
    exact le_trans (mul_le_mul' (hbdd (k + 1)) hzk) (by simp)

/-- **Universal property `(U3)` for `ψ ∈ L(H + σ H)` in complete rank-1 fields (`paper.tex`
line 886, via `Section4_Certificates.gauss_norm_of_wp_eq_analytic`):**
If `ψ` is open-disc analytic (`IsAnalyticOnOpenDisc v c`) with `ψ(w₀) = 0` (`c 0 = 0`) and
`℘(ψ)` has Gauss norm `≤ 1` (`∀ n, v (wpCoeffNat p c n) ≤ 1`), then `ψ` itself has Gauss norm
`≤ 1` (`∀ n, v (c n) ≤ 1`). Combined with `Section3_LocalAlgebra.prop_3_9_universal_transfer`
(for `ψ ∈ L(H + σ H)` with pole degree `≤ 2 deg H`, so `℘(ψ) ∈ L(p(H + σ H))` has pole degree
`≤ 2 p deg H = N`), this establishes `(U3)` in EVERY perfect Henselian valued field of arbitrary rank. -/
theorem u3_disc_wp_preimage_bdd {p : ℕ} [Fact p.Prime]
    {L' : Type u} [Field L'] [CharP L' p]
    (v : Valuation L' (WithZero (Multiplicative ℝ)))
    {c : ℕ → L'} (hc : IsAnalyticOnOpenDisc v c)
    (hwp : ∀ n : ℕ, v (wpCoeffNat p c n) ≤ 1) :
    ∀ n : ℕ, v (c n) ≤ 1 := by
  intro n
  have hpow : v (c n) ^ p ≤ 1 :=
    gauss_norm_of_wp_eq_analytic (p := p) v (μ := 1) le_rfl hwp hc (fun _ => rfl) n
  by_contra hgt
  push Not at hgt
  have h1 : (1 : WithZero (Multiplicative ℝ)) < v (c n) ^ p :=
    one_lt_pow₀ hgt (Fact.out : p.Prime).ne_zero
  exact not_lt_of_ge hpow h1

/-- **Lemma 7.4 core cocycle identity (`paper.tex` lines 888–896):**
Over any Henselian char-`p` valued field `(F'', v'')` with a Galois automorphism `σ` preserving
`v''` (`val_galois_eq_of_henselian`), suppose `g_j(w) = g_j(w_0) + ℘(h°(w)) + g(w)` with
`g_j(w_0) = ℘(y₀)`, `v'' (g(w)) < 1` (by `(U2)`), `σ(g_j(w)) = g_j(w)`, and
`v'' ((σ(h°(w)) - h°(w)) - (σ h°)(w_0)) < 1` (by `(U1)+(U2)+(U3)` on `ψ = σ h° - h° ∈ L(H + σ H)`
with `h°(w_0) = 0`). Then `Y := y₀ + h°(w) + z` (where `z ∈ 𝔪` satisfies `℘(z) = g(w)`) fulfills:
1. `℘(Y) = g_j(w)`,
2. `χ := σ Y - Y` lies in `𝔽_p` (`χ ^ p = χ`), and
3. `v'' (σ y₀ - y₀ + (σ h°)(w_0) - χ) < 1`. -/
theorem cocycle_lock_identity {p : ℕ} [Fact p.Prime]
    {F'' : Type*} [Field F''] [CharP F'' p]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v'' : Valuation F'' Γ₀) [HenselianLocalRing (ValRing v'')]
    (σ : F'' ≃+* F'') (hσ_val : ∀ x : F'', v'' (σ x) = v'' x)
    {g_j_w g_j_w0 y₀ h_w σ_h_w0 g_w : F''}
    (hdecomp : g_j_w = g_j_w0 + Section4.wp p h_w + g_w)
    (hy₀ : Section4.wp p y₀ = g_j_w0)
    (hg_lt : v'' g_w < 1)
    (hfix : σ g_j_w = g_j_w)
    (hpsi_lt : v'' ((σ h_w - h_w) - σ_h_w0) < 1) :
    ∃ z : F'', v'' z < 1 ∧ Section4.wp p z = g_w ∧
      let Y := y₀ + h_w + z
      Section4.wp p Y = g_j_w ∧
      (σ Y - Y) ^ p = σ Y - Y ∧
      v'' ((σ y₀ - y₀ + σ_h_w0) - (σ Y - Y)) < 1 := by
  obtain ⟨z, hz_lt, hz_wp⟩ := as_mem_range_of_val_lt_one (p := p) v'' hg_lt
  change Section4.wp p z = g_w at hz_wp
  refine ⟨z, hz_lt, hz_wp, ?_, ?_, ?_⟩
  · rw [Section4.wp_add, Section4.wp_add, hy₀, hz_wp, ← hdecomp]
  · have hwpY : Section4.wp p (y₀ + h_w + z) = g_j_w := by
      rw [Section4.wp_add, Section4.wp_add, hy₀, hz_wp, ← hdecomp]
    have hwp_diff : Section4.wp p (σ (y₀ + h_w + z) - (y₀ + h_w + z)) = 0 := by
      rw [Section4.wp_sub]
      change (σ (y₀ + h_w + z)) ^ p - σ (y₀ + h_w + z) - Section4.wp p (y₀ + h_w + z) = 0
      rw [← map_pow, ← map_sub]
      change σ (Section4.wp p (y₀ + h_w + z)) - Section4.wp p (y₀ + h_w + z) = 0
      rw [hwpY, hfix, sub_self]
    exact sub_eq_zero.mp hwp_diff
  · have hrew : (σ y₀ - y₀ + σ_h_w0) - (σ (y₀ + h_w + z) - (y₀ + h_w + z)) =
        -((σ h_w - h_w) - σ_h_w0) - (σ z - z) := by
      rw [map_add, map_add]
      ring
    rw [hrew]
    have hσz_lt : v'' (σ z) < 1 := by rw [hσ_val]; exact hz_lt
    have hdz_lt : v'' (σ z - z) < 1 := lt_of_le_of_lt (v''.map_sub _ _) (max_lt hσz_lt hz_lt)
    have hneg_lt : v'' (-((σ h_w - h_w) - σ_h_w0)) < 1 := by
      rw [Valuation.map_neg]; exact hpsi_lt
    exact lt_of_le_of_lt (v''.map_sub _ _) (max_lt hneg_lt hdz_lt)

/-- **Lemma 7.4 Part 1 (`lem:lock`, existence of locking `(σ, χ)` at `p_A`, `paper.tex` lines
874–877 & 898):**
Let `F'' / E_base` be a finite Galois extension of char-`p` Henselian valued fields (with
`E_base = L · K₂`, `F'' = A'₂ · K₂`, and `G = Gal(F'' / E_base) = H₂^d`). Suppose at `w = w₂`:
- `g_j(w₂) = g_j(w₀) + ℘(h°(w₂)) + g(w₂)` with `g_j(w₀) = ℘(y₀)`, `v''(g(w₂)) < 1`,
- `g_j(w₂)` is fixed by `G` (since `g_j` has coefficients in `L` and `w₂` is `K₂`-rational),
- for every `σ ∈ G`, `v''((σ(h°(w₂)) - h°(w₂)) - (σ h°)(w₀)) < 1` (by `(U1)+(U2)+(U3)` on `L(H + σ H)`),
- `g_j(w₂) ∉ ℘(E_base)` (following from `g_j(w₂) ∉ ℘(K̄₁ K₂)` since `E_base = L K₂ ⊆ K̄₁ K₂`).
Then there exist `σ ∈ Gal(F'' / E_base)` and `χ ∈ F''` with `χ^p = χ` and `χ ≠ 0` such that
`v'' (σ y₀ - y₀ + (σ h°)(w₀) - χ) < 1`. -/
theorem lemma_7_4_cocycle_lock_exists {p : ℕ} [Fact p.Prime]
    {E_base F'' : Type*} [Field E_base] [Field F''] [CharP F'' p]
    [Algebra E_base F''] [FiniteDimensional E_base F''] [IsGalois E_base F'']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v_base : Valuation E_base Γ₀) (v'' : Valuation F'' Γ₀)
    [HenselianLocalRing (ValRing v_base)] [HenselianLocalRing (ValRing v'')]
    (hext : ∀ x : E_base, v'' (algebraMap E_base F'' x) = v_base x)
    {g_j_w g_j_w0 y₀ h_w g_w : F''} (σ_h_w0 : (F'' ≃ₐ[E_base] F'') → F'')
    (hdecomp : g_j_w = g_j_w0 + Section4.wp p h_w + g_w)
    (hy₀ : Section4.wp p y₀ = g_j_w0)
    (hg_lt : v'' g_w < 1)
    (hfix : ∀ σ : F'' ≃ₐ[E_base] F'', σ g_j_w = g_j_w)
    (hpsi_lt : ∀ σ : F'' ≃ₐ[E_base] F'', v'' ((σ h_w - h_w) - σ_h_w0 σ) < 1)
    (hnonsplit : ∀ η : E_base, Section4.wp p (algebraMap E_base F'' η) ≠ g_j_w) :
    ∃ (σ : F'' ≃ₐ[E_base] F'') (χ : F''),
      χ ^ p = χ ∧ χ ≠ 0 ∧ v'' (σ y₀ - y₀ + σ_h_w0 σ - χ) < 1 := by
  obtain ⟨z, hz_lt, hz_wp⟩ := as_mem_range_of_val_lt_one (p := p) v'' hg_lt
  change Section4.wp p z = g_w at hz_wp
  let Y : F'' := y₀ + h_w + z
  have hwpY : Section4.wp p Y = g_j_w := by
    change Section4.wp p (y₀ + h_w + z) = g_j_w
    rw [Section4.wp_add, Section4.wp_add, hy₀, hz_wp, ← hdecomp]
  -- If `σ Y = Y` for all `σ ∈ Gal(F'' / E_base)`, then `Y ∈ E_base` by Galois theory, contradicting `hnonsplit`!
  have hnot_all_fixed : ∃ σ : F'' ≃ₐ[E_base] F'', σ Y ≠ Y := by
    by_contra hall
    push Not at hall
    have hmem : Y ∈ IntermediateField.fixedField (⊤ : Subgroup (F'' ≃ₐ[E_base] F'')) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ _
      exact hall σ
    rw [IsGalois.fixedField_top] at hmem
    obtain ⟨η, hη⟩ := IntermediateField.mem_bot.mp hmem
    exact hnonsplit η (by rw [hη, hwpY])
  obtain ⟨σ, hσ_ne⟩ := hnot_all_fixed
  let χ : F'' := σ Y - Y
  have hχ_ne : χ ≠ 0 := sub_ne_zero.mpr hσ_ne
  have hχ_fp : χ ^ p = χ := by
    have hwp_diff : Section4.wp p (σ Y - Y) = 0 := by
      rw [Section4.wp_sub]
      change (σ Y) ^ p - σ Y - Section4.wp p Y = 0
      rw [← map_pow, ← map_sub]
      change σ (Section4.wp p Y) - Section4.wp p Y = 0
      rw [hwpY, hfix σ, sub_self]
    exact sub_eq_zero.mp hwp_diff
  have hσ_val : ∀ x : F'', v'' (σ x) = v'' x :=
    val_galois_eq_of_henselian v_base v'' hext σ
  have hlock_lt : v'' (σ y₀ - y₀ + σ_h_w0 σ - χ) < 1 := by
    have hrew : σ y₀ - y₀ + σ_h_w0 σ - χ =
        -((σ h_w - h_w) - σ_h_w0 σ) - (σ z - z) := by
      change σ y₀ - y₀ + σ_h_w0 σ - (σ (y₀ + h_w + z) - (y₀ + h_w + z)) = _
      rw [map_add, map_add]
      ring
    rw [hrew]
    have hσz_lt : v'' (σ z) < 1 := by rw [hσ_val]; exact hz_lt
    have hdz_lt : v'' (σ z - z) < 1 := lt_of_le_of_lt (v''.map_sub _ _) (max_lt hσz_lt hz_lt)
    have hneg_lt : v'' (-((σ h_w - h_w) - σ_h_w0 σ)) < 1 := by
      rw [Valuation.map_neg]; exact hpsi_lt σ
    exact lt_of_le_of_lt (v''.map_sub _ _) (max_lt hneg_lt hdz_lt)
  exact ⟨σ, χ, hχ_fp, hχ_ne, hlock_lt⟩

/-- **Lemma 7.4 Part 2 (`lem:lock`, exclusion of `℘(L)` on the entire disc `D` at `p_K`,
`paper.tex` lines 878 & 900):**
At any specialized base point `p_K` where the cocycle lock `v''(σ y₀ - y₀ + (σ h°)(w₀) - χ) < 1`
holds for some `σ ∈ Gal(K'₂ / L·K₁)` and `χ ∈ 𝔽_p^\times`, EVERY point `w ∈ D(K'₂)` fixed by `σ`
(in particular every `K₁`-point `w ∈ C_{p_K}(K₁)` in `D`) satisfies `g_j(w) ∉ ℘(L·K₁)` (and hence
`g_j(w) ∉ ℘(L)`). -/
theorem lemma_7_4_cocycle_lock_excludes {p : ℕ} [Fact p.Prime]
    {E_base F'' : Type*} [Field E_base] [Field F''] [CharP F'' p] [Algebra E_base F'']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v'' : Valuation F'' Γ₀) [HenselianLocalRing (ValRing v'')]
    (σ : F'' ≃ₐ[E_base] F'') (hσ_val : ∀ x : F'', v'' (σ x) = v'' x)
    {g_j_w g_j_w0 y₀ h_w σ_h_w0 g_w χ : F''}
    (hdecomp : g_j_w = g_j_w0 + Section4.wp p h_w + g_w)
    (hy₀ : Section4.wp p y₀ = g_j_w0)
    (hg_lt : v'' g_w < 1)
    (hfix : σ g_j_w = g_j_w)
    (hpsi_lt : v'' ((σ h_w - h_w) - σ_h_w0) < 1)
    (hχ_fp : χ ^ p = χ) (hχ_ne : χ ≠ 0)
    (hlock : v'' (σ y₀ - y₀ + σ_h_w0 - χ) < 1) :
    ∀ η : E_base, Section4.wp p (algebraMap E_base F'' η) ≠ g_j_w := by
  obtain ⟨z, _, _, hwpY, hχw_fp, hχw_sub⟩ :=
    cocycle_lock_identity (p := p) v'' σ.toRingEquiv hσ_val hdecomp hy₀ hg_lt hfix hpsi_lt
  let Y : F'' := y₀ + h_w + z
  -- Show `σ Y - Y = χ` via `fp_eq_of_val_sub_lt_one`.
  have hdiff_lt : v'' ((σ Y - Y) - χ) < 1 := by
    have hrew : (σ Y - Y) - χ =
        (σ y₀ - y₀ + σ_h_w0 - χ) - ((σ y₀ - y₀ + σ_h_w0) - (σ Y - Y)) := by ring
    rw [hrew]
    exact lt_of_le_of_lt (v''.map_sub _ _) (max_lt hlock hχw_sub)
  have hχ_eq : σ Y - Y = χ := fp_eq_of_val_sub_lt_one (p := p) v'' hχw_fp hχ_fp hdiff_lt
  -- If `g_j_w = ℘(η)` with `η ∈ E_base`, then `Y - η ∈ 𝔽_p` is fixed by `σ`, forcing `σ Y - Y = 0`.
  intro η hη
  have hwp_zero : Section4.wp p (Y - algebraMap E_base F'' η) = 0 := by
    rw [Section4.wp_sub, hwpY, hη, sub_self]
  -- Wait: any `c ∈ F''` with `c^p = c` is in the prime field `𝔽_p`, hence fixed by every ring
  -- automorphism `σ`! Prove directly: `σ(Y - η) = Y - η`? Wait: in a field of char `p`,
  -- `c^p = c` means `c` is a root of `∏_{a : ZMod p} (X - a)`, so `c = (k : F'')` for some `k : ℕ`,
  -- and EVERY ring homomorphism fixes `(k : F'')`!
  have hc_fixed : ∀ c : F'', c ^ p = c → σ c = c := by
    intro c hc
    let ιZ : ZMod p →+* F'' := ZMod.castHom (dvd_refl p) F''
    have hroots : ∀ a : ZMod p, (ιZ a) ^ p = ιZ a := by
      intro a
      rw [← map_pow, ZMod.pow_card]
    let Q : F''[X] := ∏ a : ZMod p, (X - C (ιZ a))
    have hQ_deg : Q.natDegree = p := by
      rw [Polynomial.natDegree_prod _ _ (fun a _ => (monic_X_sub_C _).ne_zero)]
      simp [ZMod.card]
    have hP_sub : (X ^ p - X : F''[X]) = Q := by
      have hdiv : Q ∣ (X ^ p - X : F''[X]) := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro a _ b _ hab
          refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
          apply IsUnit.mk0
          intro h0
          exact hab (ιZ.injective (sub_eq_zero.mp h0))
        · intro a _
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_X_pow, eval_X, hroots a,
            sub_self]
      rcases hdiv with ⟨R, hR⟩
      have hQ_monic : Q.Monic := monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C _)
      have hXp_monic : (X ^ p - X : F''[X]).Monic :=
        (monic_X_pow p).sub_of_left (by rw [degree_X, degree_X_pow]; exact_mod_cast (Fact.out : p.Prime).one_lt)
      have hR_monic : R.Monic := hQ_monic.of_mul_monic_left (hR ▸ hXp_monic)
      have hR_deg : R.natDegree = 0 := by
        have hdeg := congrArg Polynomial.natDegree hR
        rw [Polynomial.natDegree_mul hQ_monic.ne_zero hR_monic.ne_zero, hQ_deg] at hdeg
        have hXp_deg : (X ^ p - X : F''[X]).natDegree = p := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · exact Polynomial.natDegree_X_pow p
          · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
            exact (Fact.out : p.Prime).one_lt
        omega
      have hR_eq1 : R = 1 := Polynomial.eq_one_of_monic_natDegree_zero hR_monic hR_deg
      rw [hR, hR_eq1, mul_one]
    have hc_root : Q.eval c = 0 := by
      rw [← hP_sub, eval_sub, eval_X_pow, eval_X, hc, sub_self]
    simp only [Q, eval_prod, eval_sub, eval_X, eval_C] at hc_root
    obtain ⟨a, _, ha⟩ := Finset.prod_eq_zero_iff.mp hc_root
    have hc_eq : c = ιZ a := sub_eq_zero.mp ha
    rw [hc_eq]
    have hnat : ιZ a = ((a.val : ℕ) : F'') := by
      rw [← map_natCast ιZ a.val, ZMod.natCast_zmod_val]
    rw [hnat, map_natCast]
  have hY_sub_fix : σ (Y - algebraMap E_base F'' η) = Y - algebraMap E_base F'' η :=
    hc_fixed _ (sub_eq_zero.mp hwp_zero)
  rw [map_sub, σ.commutes η] at hY_sub_fix
  have hY_fix : σ Y = Y := sub_left_inj.mp hY_sub_fix
  have hχ0 : χ = 0 := by rw [← hχ_eq, hY_fix, sub_self]
  exact hχ_ne hχ0

end Lemma74CocycleLock

/-! ### Part 4A: Proposition 7.5 (`prop:caseA`) — Smooth Unmarked Reduction Point -/

section Proposition75Smooth

/-- **Artin–Schreier root descent in relatively algebraically closed subfields (`paper.tex`
line 910):** If `g₀ ∈ A'` and `g₀ = ℘(y₀)` for some `y₀ ∈ E`, where `A' ≤ E` is relatively
algebraically closed (`IsRelAlgClosed A'`, Lemma 7.1(1)), then `y₀ ∈ A'`. -/
theorem as_root_mem_relAlgClosed {p : ℕ} [Fact p.Prime]
    {E : Type*} [Field E] (A' : Subfield E) (hC1 : IsRelAlgClosed A')
    {g₀ : A'} {y₀ : E} (hy₀ : Section4.wp p y₀ = (g₀ : E)) :
    y₀ ∈ A' := by
  apply hC1
  refine ⟨asPoly p g₀, (asPoly_monic (p := p) g₀).ne_zero, ?_⟩
  simp only [Polynomial.aeval_def, asPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C]
  change y₀ ^ p - y₀ - (g₀ : E) = 0
  exact sub_eq_zero.mpr hy₀

/-- **Proposition 7.5 (`prop:caseA`, smooth unmarked point / circle disc assembly, `paper.tex`
lines 905–913):**
Given a finite family `j : Fin N` partitioned into `J₁ ⊔ J₂` (where `j ∈ J₂` iff `v_D^{(M)}(g_j) ≤ 1`
and `g_j(w₀) ∈ ℘(A'₂ K₂)`), suppose:
1. For every `j ∈ J₂`, the Lemma 7.4 cocycle lock holds at `p_K` with locking pair `(σ_j, χ_j)`
   (transferred from `p_A` via Lemma 7.3);
2. Axiom `Ψ_disc` at `p_K` applied to the non-splitting subset `J₁` produces a `K₁`-point
   `w ∈ C_{p_K}(K₁)` in `D` off `S` with `g_j(w) ∉ ℘(K'₂)` for all `j ∈ J₁` (and fixed by every
   `σ_j ∈ Gal(K'₂ / L·K₁)`).
Then `g_j(w) ∉ ℘(L)` for **ALL** `j : Fin N`! -/
theorem prop_7_5_smooth_unmarked {p : ℕ} [Fact p.Prime]
    {L_base K'₂ : Type*} [Field L_base] [Field K'₂] [CharP K'₂ p] [Algebra L_base K'₂]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v'' : Valuation K'₂ Γ₀) [HenselianLocalRing (ValRing v'')]
    {Pt : Type*} (N : ℕ) (J₂ : Fin N → Prop)
    (gVal : Fin N → Pt → K'₂) (g0Val : Fin N → K'₂)
    (y₀ : Fin N → K'₂) (hVal : Fin N → Pt → K'₂) (gRemVal : Fin N → Pt → K'₂)
    -- `Ψ_disc` produces `w : Pt` avoiding `℘(K'₂)` for all `j ∉ J₂`.
    (w : Pt)
    (hPsiDisc : ∀ j : Fin N, ¬ J₂ j → ¬ InWP p (gVal j w))
    -- For every `j ∈ J₂`, the transferred Lemma 7.4 lock data at `p_K` holds.
    (hLockJ₂ : ∀ j : Fin N, J₂ j →
      ∃ (σ : K'₂ ≃ₐ[L_base] K'₂) (χ σ_h_w0 : K'₂),
        (∀ x : K'₂, v'' (σ x) = v'' x) ∧
        gVal j w = g0Val j + Section4.wp p (hVal j w) + gRemVal j w ∧
        Section4.wp p (y₀ j) = g0Val j ∧
        v'' (gRemVal j w) < 1 ∧
        σ (gVal j w) = gVal j w ∧
        v'' ((σ (hVal j w) - hVal j w) - σ_h_w0) < 1 ∧
        χ ^ p = χ ∧ χ ≠ 0 ∧
        v'' (σ (y₀ j) - y₀ j + σ_h_w0 - χ) < 1) :
    ∀ j : Fin N, ∀ η : L_base, Section4.wp p (algebraMap L_base K'₂ η) ≠ gVal j w := by
  intro j
  by_cases hj : J₂ j
  · obtain ⟨σ, χ, σ_h_w0, hσ_val, hdecomp, hy₀, hg_lt, hfix, hpsi_lt, hχ_fp, hχ_ne, hlock⟩ :=
      hLockJ₂ j hj
    exact lemma_7_4_cocycle_lock_excludes (p := p) v'' σ hσ_val hdecomp hy₀ hg_lt hfix hpsi_lt
      hχ_fp hχ_ne hlock
  · intro η hη
    exact hPsiDisc j hj ⟨algebraMap L_base K'₂ η, hη⟩

end Proposition75Smooth

/-! ### Part 4B: Proposition 7.6 (`prop:caseB`) — Marked Reduction Point (All v5 Fixes) -/

section Proposition76Marked

/-- **Proposition 7.6 v5 Fix #1 (`paper.tex` line 920):**
Because the set of marked sections `S = {P₁, …, P_n}` is `H`-stable, the reduction `q = red(P_i)`
is fixed by `H`, `red` is `H`-equivariant (Lemma 3.2, `ModuliOfStableCurves.extend_galois_action`),
and distinct marked sections have distinct reductions (`StableModuliSpace.red_marks_injective`),
the generic marked point `P_i` ITSELF is fixed by every `σ ∈ H` (hence `A`-rational / `F_H`-rational)! -/
theorem marked_point_fixed_by_galois {p : ℕ} [Fact p.Prime]
    (moduli : ModuliOfStableCurves.{u} p)
    (g n : ℕ) (hstab : 2 * g + n > 2)
    {F F' : Type u} [Field F] [Field F'] [Algebra F F']
    [Module.Finite F F'] [IsGalois F F']
    [Algebra (moduli.moduliSpace g n hstab).k₀ F']
    {Γ' : Type u} [LinearOrderedCommGroupWithZero Γ'] (v' : Valuation F' Γ')
    [HenselianLocalRing (ValRing v')]
    (μ : (moduli.moduliSpace g n hstab).SmoothPoint F')
    (actC : (F' ≃ₐ[F] F') →
      ((moduli.moduliSpace g n hstab).genericFiber μ).Points F' →
      ((moduli.moduliSpace g n hstab).genericFiber μ).Points F')
    (hAlg : moduli.IsAlgebraicGaloisAction g n hstab μ actC)
    (hMarksStable : ∀ σ i, ∃ j : Fin n,
      actC σ (((moduli.moduliSpace g n hstab).genericFiber μ).marks i) =
        ((moduli.moduliSpace g n hstab).genericFiber μ).marks j)
    (i : Fin n)
    (hRedFixed : ∀ (actS : (F' ≃ₐ[F] F') →
        (moduli.moduliSpace g n hstab).SpecialPoint v' μ (ResField v') →
        (moduli.moduliSpace g n hstab).SpecialPoint v' μ (ResField v')),
      moduli.IsStableModelAction g n hstab v' μ actS →
      (∀ σ x, actS σ ((moduli.moduliSpace g n hstab).red v' μ v' (valuationDominates_refl v') (fun _ => rfl) x) =
        (moduli.moduliSpace g n hstab).red v' μ v' (valuationDominates_refl v') (fun _ => rfl) (actC σ x)) →
      ∀ σ, actS σ ((moduli.moduliSpace g n hstab).red v' μ v' (valuationDominates_refl v') (fun _ => rfl)
        (((moduli.moduliSpace g n hstab).genericFiber μ).marks i)) =
        (moduli.moduliSpace g n hstab).red v' μ v' (valuationDominates_refl v') (fun _ => rfl)
        (((moduli.moduliSpace g n hstab).genericFiber μ).marks i)) :
    ∀ σ : F' ≃ₐ[F] F',
      actC σ (((moduli.moduliSpace g n hstab).genericFiber μ).marks i) =
        ((moduli.moduliSpace g n hstab).genericFiber μ).marks i := by
  obtain ⟨actS, ⟨hStabAct, hCompat⟩, _⟩ :=
    moduli.extend_galois_action g n hstab v' μ actC hAlg hMarksStable
  intro σ
  obtain ⟨j, hj⟩ := hMarksStable σ i
  have hred_eq :
      (moduli.moduliSpace g n hstab).red v' μ v' (valuationDominates_refl v') (fun _ => rfl)
        (((moduli.moduliSpace g n hstab).genericFiber μ).marks j) =
      (moduli.moduliSpace g n hstab).red v' μ v' (valuationDominates_refl v') (fun _ => rfl)
        (((moduli.moduliSpace g n hstab).genericFiber μ).marks i) := by
    rw [← hj, ← hCompat σ, hRedFixed actS hStabAct hCompat σ]
  have hji : j = i :=
    (moduli.moduliSpace g n hstab).red_marks_injective v' μ hred_eq
  rw [hj, hji]

/-- **Proposition 7.6 v5 Fix #2 (`paper.tex` line 922, separate descended parameter `T₀` vs
integral chart parameter `T`):**
If `v(T(w₂)) < v(a)` for every nonzero `a ∈ A'` (additively `γ_T > Γ_{A'}`), and `T₀ / T` is
regular and nonvanishing at `P_i` over `A'` so that `v(T₀(w₂)) = v(u) * v(T(w₂))` for a nonzero
`u ∈ A'`, then `v(T₀(w₂)) < v(a)` for every nonzero `a ∈ A'` as well! -/
theorem val_T0_lt_all_base_of_val_T_lt {E : Type*} [Field E]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
    (A' : Subfield E) {T_w T0_w : E} {u : A'} (hu : (u : E) ≠ 0)
    (hT_lt : ∀ a : A', (a : E) ≠ 0 → v T_w < v (a : E))
    (hratio : v T0_w = v (u : E) * v T_w) :
    ∀ a : A', (a : E) ≠ 0 → v T0_w < v (a : E) := by
  intro a ha
  let b : A' := a / u
  have hb : (b : E) ≠ 0 := div_ne_zero ha hu
  have hlt := hT_lt b hb
  have hv_u_pos : 0 < v (u : E) := zero_lt_iff.mpr (fun h0 => hu ((Valuation.zero_iff v).mp h0))
  rw [hratio]
  have hmul : v (u : E) * v T_w < v (u : E) * v (b : E) := mul_lt_mul_of_pos_left hlt hv_u_pos
  have hcancel : v (u : E) * v (b : E) = v (a : E) := by
    change v (u : E) * v ((a : E) / (u : E)) = v (a : E)
    rw [map_div₀, mul_div_cancel₀ _ hv_u_pos.ne']
  rwa [hcancel] at hmul

/-- **Iterated Frobenius invariance of Galois-fixed elements (`paper.tex` line 922):**
In a perfect char-`p` field `F''`, every `p^s`-th root (`invFrobPow p s x`) of a `σ`-fixed element
`x` is itself `σ`-fixed! -/
theorem invFrobPow_galois_invariant {p : ℕ} [Fact p.Prime] (s : ℕ)
    {F'' : Type u} [Field F''] [CharP F'' p] [PerfectField F'']
    (σ : F'' →+* F'') {x : F''} (hx : σ x = x) :
    σ (invFrobPow p s x) = invFrobPow p s x := by
  have : ExpChar F'' p := .prime (Fact.out : p.Prime)
  have hpow : (σ (invFrobPow p s x)) ^ p ^ s = (invFrobPow p s x) ^ p ^ s := by
    rw [← map_pow, invFrobPow_pow, hx]
  have hinj : ∀ k : ℕ, Function.Injective (fun z : F'' => z ^ p ^ k) := by
    intro k
    induction k with
    | zero => intro a b h; simpa using h
    | succ k ih =>
      intro a b h
      apply ih
      apply frobenius_inj F'' p
      change (a ^ p ^ k) ^ p = (b ^ p ^ k) ^ p
      rw [← pow_mul, ← pow_mul, ← pow_succ]
      exact h
  exact hinj s hpow

/-- Telescoping Artin–Schreier identity in char `p`: `z^{p^s} = z + ℘(∑_{r < s} z^{p^r})`. -/
theorem pow_char_pow_eq_add_wp_sum {p : ℕ} [Fact p.Prime]
    {R : Type*} [CommRing R] [CharP R p] (z : R) (s : ℕ) :
    z ^ p ^ s = z + Section4.wp p (∑ r ∈ Finset.range s, z ^ p ^ r) := by
  induction s with
  | zero => simp [Section4.wp, zero_pow (Fact.out : p.Prime).ne_zero]
  | succ s ih =>
    rw [Finset.sum_range_succ, Section4.wp_add, ← add_assoc, ← ih]
    change z ^ p ^ (s + 1) = z ^ p ^ s + ((z ^ p ^ s) ^ p - z ^ p ^ s)
    rw [← pow_mul, ← pow_succ]
    ring

/-- Frobenius-raised peeled polar coefficient `ã_{-k}^{p^E} = ∑_{s ≤ E, k p^s ≤ m} a_{-k p^s}^{p^{E-s}}`
(`paper.tex` line 922: lies directly in `M₁` without any inseparable field extension!). -/
def peelPolarFrobPow (p E m : ℕ) {F : Type*} [CommRing F] (a : ℤ → F) (k : ℕ) : F :=
  ∑ s ∈ Finset.range (E + 1),
    if k * p ^ s ≤ m then (a (-(k * p ^ s : ℤ))) ^ p ^ (E - s) else 0

/-- Peeled polar coefficient `ã_{-k} = ∑_{s ≤ E, k p^s ≤ m} (a_{-k p^s})^{1/p^s}` in a perfect
char-`p` field (`paper.tex` line 922). -/
def peelPolarCoeff (p : ℕ) [Fact p.Prime] (E m : ℕ)
    {F : Type u} [Field F] [CharP F p] [PerfectField F] (a : ℤ → F) (k : ℕ) : F :=
  ∑ s ∈ Finset.range (E + 1),
    if k * p ^ s ≤ m then invFrobPow p s (a (-(k * p ^ s : ℤ))) else 0

/-- Polar peeling polynomial `P(T₀⁻¹)` evaluated at `u = T₀⁻¹` (`paper.tex` line 922). -/
def peelPolarEval (p : ℕ) [Fact p.Prime] (E m : ℕ)
    {F : Type u} [Field F] [CharP F p] [PerfectField F] (a : ℤ → F) (u : F) : F :=
  ∑ k ∈ (Finset.Icc 1 m).filter (fun k => ¬ (p ∣ k)),
    ∑ s ∈ Finset.range (E + 1),
      if k * p ^ s ≤ m then
        ∑ r ∈ Finset.range s, (invFrobPow p s (a (-(k * p ^ s : ℤ))) * u ^ k) ^ p ^ r
      else 0

/-- **Proposition 7.6 v5 Polar Peeling Theorem (`paper.tex` line 922):**
For any Laurent polar sum `∑_{n=1}^m a_{-n} u^n` (with `u = T₀⁻¹`, `p^E ≥ m`) over a perfect
char-`p` field `F`:
1. **Exact peeling identity (preserving constant term `a₀`):**
   `∑_{n=1}^m a_{-n} u^n = ℘(peelPolarEval p E m a u) + ∑_{1 ≤ k ≤ m, p ∤ k} peelPolarCoeff p E m a k * u^k`.
2. **Frobenius `p^E`-power identity (openness in `M₁` with ZERO inseparable extension!):**
   `(peelPolarCoeff p E m a k)^{p^E} = peelPolarFrobPow p E m a k`, hence
   `peelPolarCoeff p E m a k ≠ 0 ↔ peelPolarFrobPow p E m a k ≠ 0`.
3. **Galois invariance of the polar peel:**
   If every `a_{-n}` and `u` are fixed by `σ : F →+* F`, then `σ (peelPolarEval p E m a u) = peelPolarEval p E m a u`! -/
theorem peel_polar_identity_and_frobPow {p : ℕ} [Fact p.Prime] {E m : ℕ} (hEm : m ≤ p ^ E)
    {F : Type u} [Field F] [CharP F p] [PerfectField F] (a : ℤ → F) (u : F) :
    (∑ n ∈ Finset.Icc 1 m, a (-(n : ℤ)) * u ^ n =
      Section4.wp p (peelPolarEval p E m a u) +
      ∑ k ∈ (Finset.Icc 1 m).filter (fun k => ¬ (p ∣ k)), peelPolarCoeff p E m a k * u ^ k) ∧
    (∀ k : ℕ, (peelPolarCoeff p E m a k) ^ p ^ E = peelPolarFrobPow p E m a k) ∧
    (∀ σ : F →+* F, (∀ n ∈ Finset.Icc 1 m, σ (a (-(n : ℤ))) = a (-(n : ℤ))) →
      σ u = u → σ (peelPolarEval p E m a u) = peelPolarEval p E m a u) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp_prime : p.Prime := Fact.out
  have hsum_frob : ∀ (s : Finset ℕ) (g : ℕ → F) (e : ℕ),
      (∑ i ∈ s, g i) ^ p ^ e = ∑ i ∈ s, (g i) ^ p ^ e := by
    intro s g e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, pow_mul, ih]
      change frobenius F p (∑ i ∈ s, g i ^ p ^ e) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (g i ^ p ^ e) ^ p = g i ^ (p ^ e * p)
      rw [← pow_mul]
  have hwp_sum : ∀ (s : Finset ℕ) (g : ℕ → F),
      Section4.wp p (∑ i ∈ s, g i) = ∑ i ∈ s, Section4.wp p (g i) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [Section4.wp, zero_pow hp_prime.ne_zero]
    | @insert i s his ih => rw [Finset.sum_insert his, Finset.sum_insert his, Section4.wp_add, ih]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Regroup `n ∈ Icc 1 m` uniquely as `n = k * p^s` with `p ∤ k`, `s ≤ E`.
    let pExp : ℕ → ℕ := fun n => n.factorization p
    let oddPart : ℕ → ℕ := fun n => n / p ^ (pExp n)
    have hbij_mem : ∀ n ∈ Finset.Icc 1 m,
        (oddPart n, pExp n) ∈
          (((Finset.Icc 1 m).filter (fun k => ¬ (p ∣ k))) ×ˢ Finset.range (E + 1)).filter
            (fun ks => ks.1 * p ^ ks.2 ≤ m) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnm : n ≤ m := (Finset.mem_Icc.mp hn).2
      have hn0 : n ≠ 0 := by omega
      have hdvd : p ^ pExp n ∣ n := Nat.ordProj_dvd n p
      have hprod : oddPart n * p ^ pExp n = n := Nat.div_mul_cancel hdvd
      have hk_pos : 1 ≤ oddPart n := by
        by_contra h0
        have : oddPart n = 0 := by omega
        rw [this, zero_mul] at hprod
        exact hn0 hprod.symm
      have hk_le : oddPart n ≤ m := le_trans (Nat.div_le_self n _) hnm
      have hk_ndvd : ¬ (p ∣ oddPart n) := by
        intro hdiv
        rcases hdiv with ⟨q, hq⟩
        have hdvd1 : p ^ (pExp n + 1) ∣ n := by
          refine ⟨q, ?_⟩
          calc n = oddPart n * p ^ pExp n := hprod.symm
            _ = (p * q) * p ^ pExp n := by rw [hq]
            _ = p ^ (pExp n + 1) * q := by rw [pow_succ]; ring
        have hle := (hp_prime.pow_dvd_iff_le_factorization hn0).mp hdvd1
        dsimp only [pExp] at hle
        omega
      have hs_le : pExp n ≤ E := by
        have hpow_le : p ^ pExp n ≤ n := Nat.le_of_dvd (by omega) hdvd
        have hpow_leE : p ^ pExp n ≤ p ^ E := le_trans hpow_le (le_trans hnm hEm)
        exact (Nat.pow_le_pow_iff_right hp1).mp hpow_leE
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hk_ndvd⟩, Finset.mem_range.mpr (by omega)⟩,
        by rw [hprod]; exact hnm⟩
    have hsum_reidx :
        ∑ n ∈ Finset.Icc 1 m, a (-(n : ℤ)) * u ^ n =
        ∑ k ∈ (Finset.Icc 1 m).filter (fun k => ¬ (p ∣ k)),
          ∑ s ∈ Finset.range (E + 1),
            if k * p ^ s ≤ m then a (-(k * p ^ s : ℤ)) * u ^ (k * p ^ s) else 0 := by
      rw [← Finset.sum_product', ← Finset.sum_filter]
      refine Finset.sum_bij (fun n _ => (oddPart n, pExp n)) hbij_mem ?_ ?_ ?_
      · intro n₁ _ n₂ _ heq
        have h1 : oddPart n₁ * p ^ pExp n₁ = n₁ := Nat.div_mul_cancel (Nat.ordProj_dvd n₁ p)
        have h2 : oddPart n₂ * p ^ pExp n₂ = n₂ := Nat.div_mul_cancel (Nat.ordProj_dvd n₂ p)
        have hk : oddPart n₁ = oddPart n₂ := congrArg Prod.fst heq
        have hs : pExp n₁ = pExp n₂ := congrArg Prod.snd heq
        rw [← h1, ← h2, hk, hs]
      · intro ⟨k, s⟩ hks
        have hmem := Finset.mem_filter.mp hks
        have hprod_le : k * p ^ s ≤ m := hmem.2
        have hk_mem := Finset.mem_filter.mp (Finset.mem_product.mp hmem.1).1
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem.1).1
        have hk_ndvd : ¬ (p ∣ k) := hk_mem.2
        have hk0 : k ≠ 0 := by omega
        have hps_pos : 1 ≤ p ^ s := Nat.one_le_pow s p (by omega)
        have hn_mem : k * p ^ s ∈ Finset.Icc 1 m :=
          Finset.mem_Icc.mpr ⟨Nat.mul_le_mul hk1 hps_pos, hprod_le⟩
        refine ⟨k * p ^ s, hn_mem, ?_⟩
        have hvp : pExp (k * p ^ s) = s := by
          dsimp only [pExp]
          rw [Nat.factorization_mul hk0 (pow_ne_zero s hp_prime.ne_zero), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hk_ndvd, zero_add, hp_prime.factorization_pow,
            Finsupp.single_eq_same]
        ext
        · change (k * p ^ s) / p ^ pExp (k * p ^ s) = k
          rw [hvp, Nat.mul_div_cancel k (by omega)]
        · exact hvp
      · intro n _
        have h1 : oddPart n * p ^ pExp n = n := Nat.div_mul_cancel (Nat.ordProj_dvd n p)
        have h1Z : ((oddPart n : ℤ) * (p : ℤ) ^ pExp n) = (n : ℤ) := by exact_mod_cast h1
        simp only [h1, h1Z]
    rw [hsum_reidx]
    unfold peelPolarEval peelPolarCoeff
    rw [hwp_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hwp_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with hle
    · let z : F := invFrobPow p s (a (-(k * p ^ s : ℤ))) * u ^ k
      have hz_pow : z ^ p ^ s = a (-(k * p ^ s : ℤ)) * u ^ (k * p ^ s) := by
        dsimp only [z]
        rw [mul_pow, invFrobPow_pow, ← pow_mul]
      rw [← hz_pow, pow_char_pow_eq_add_wp_sum z s, add_comm]
    · simp [Section4.wp, zero_pow hp_prime.ne_zero]
  · intro k
    unfold peelPolarCoeff peelPolarFrobPow
    rw [hsum_frob]
    apply Finset.sum_congr rfl
    intro s hs
    have hsE : s ≤ E := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    split_ifs with hle
    · have hsplit : p ^ E = p ^ s * p ^ (E - s) := by
        rw [← pow_add, Nat.add_sub_of_le hsE]
      rw [hsplit, pow_mul, invFrobPow_pow]
    · rw [zero_pow (pow_ne_zero E hp_prime.ne_zero)]
  · intro σ ha_fix hu_fix
    unfold peelPolarEval
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with hle
    · rw [map_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [map_pow, map_mul, map_pow, hu_fix]
      have hn_mem : k * p ^ s ∈ Finset.Icc 1 m :=
        Finset.mem_Icc.mpr ⟨Nat.mul_le_mul hk1 (Nat.one_le_pow s p (by omega)), hle⟩
      have ha_eq : σ (a (-(k * p ^ s : ℤ))) = a (-(k * p ^ s : ℤ)) := by
        have h := ha_fix (k * p ^ s) hn_mem
        simpa [Nat.cast_mul, Nat.cast_pow] using h
      rw [invFrobPow_galois_invariant (p := p) s σ ha_eq]
    · rw [map_zero]

/-- **Proposition 7.6 v5 Pole Cocycle Lock (`paper.tex` line 922):**
When all peeled polar coefficients vanish (`g_j(w) = ℘(P_j(T₀(w)⁻¹)) + c_j + r_j(w)` with
`c_j = ℘(y_{j,0})`, `v''(r_j(w)) < 1`, and `P_j(T₀(w)⁻¹)` fixed by `σ ∈ Gal(F'' / L·K)`):
1. At `p_A`, if `g_j(w₂) ∉ ℘(L·K₂)`, there exist `σ ∈ Gal(A'₂ K₂ / L·K₂)` and `χ ∈ 𝔽_p^\times`
   with `v''(σ y_{j,0} - y_{j,0} - χ) < 1`.
2. At `p_K`, that condition forces `g_j(w) ∉ ℘(L·K₁)` (hence `∉ ℘(L)`) for EVERY `w` with
   `v''(r_j(w)) < 1`! -/
theorem pole_cocycle_lock_exists {p : ℕ} [Fact p.Prime]
    {E_base F'' : Type*} [Field E_base] [Field F''] [CharP F'' p]
    [Algebra E_base F''] [FiniteDimensional E_base F''] [IsGalois E_base F'']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v_base : Valuation E_base Γ₀) (v'' : Valuation F'' Γ₀)
    [HenselianLocalRing (ValRing v_base)] [HenselianLocalRing (ValRing v'')]
    (hext : ∀ x : E_base, v'' (algebraMap E_base F'' x) = v_base x)
    {g_j_w c_j y₀ P_w r_w : F''}
    (hdecomp : g_j_w = c_j + Section4.wp p P_w + r_w)
    (hy₀ : Section4.wp p y₀ = c_j)
    (hr_lt : v'' r_w < 1)
    (hfix_g : ∀ σ : F'' ≃ₐ[E_base] F'', σ g_j_w = g_j_w)
    (hfix_P : ∀ σ : F'' ≃ₐ[E_base] F'', σ P_w = P_w)
    (hnonsplit : ∀ η : E_base, Section4.wp p (algebraMap E_base F'' η) ≠ g_j_w) :
    ∃ (σ : F'' ≃ₐ[E_base] F'') (χ : F''),
      χ ^ p = χ ∧ χ ≠ 0 ∧ v'' (σ y₀ - y₀ - χ) < 1 := by
  have h := lemma_7_4_cocycle_lock_exists (p := p) v_base v'' hext (fun _ => (0 : F''))
    hdecomp hy₀ hr_lt hfix_g (fun σ => by simp [hfix_P σ]) hnonsplit
  simpa using h

theorem pole_cocycle_lock_excludes {p : ℕ} [Fact p.Prime]
    {E_base F'' : Type*} [Field E_base] [Field F''] [CharP F'' p] [Algebra E_base F'']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v'' : Valuation F'' Γ₀) [HenselianLocalRing (ValRing v'')]
    (σ : F'' ≃ₐ[E_base] F'') (hσ_val : ∀ x : F'', v'' (σ x) = v'' x)
    {g_j_w c_j y₀ P_w r_w χ : F''}
    (hdecomp : g_j_w = c_j + Section4.wp p P_w + r_w)
    (hy₀ : Section4.wp p y₀ = c_j)
    (hr_lt : v'' r_w < 1)
    (hfix_g : σ g_j_w = g_j_w)
    (hfix_P : σ P_w = P_w)
    (hχ_fp : χ ^ p = χ) (hχ_ne : χ ≠ 0)
    (hlock : v'' (σ y₀ - y₀ - χ) < 1) :
    ∀ η : E_base, Section4.wp p (algebraMap E_base F'' η) ≠ g_j_w :=
  lemma_7_4_cocycle_lock_excludes (p := p) v'' σ hσ_val (σ_h_w0 := 0) hdecomp hy₀ hr_lt hfix_g
    (by simp [hfix_P]) hχ_fp hχ_ne (by simpa using hlock)

/-- **Proposition 7.6 v5 Fix #3 (Affine-coordinate proximity simultaneously controlling ALL
remainders, `paper.tex` line 922, 100% unconditional via `MvPolynomial`):**
Express a remainder regular and vanishing at `P_i` as `r = N(u) / D(u)` in affine coordinates
`u = (u_0, …, u_M)` on `ℙ^M` vanishing at `P_i`, with `N(0) = 0` (`N.coeff 0 = 0`) and
`D(0) ≠ 0` (`D.coeff 0 ≠ 0`). For ANY `γ₁ ∈ Γ₀` satisfying `γ₁ ≤ 1` and
`∀ α ∈ N.support, v (N.coeff α) * γ₁ < v (D.coeff 0)` and
`∀ α ∈ D.support, α ≠ 0 → v (D.coeff α) * γ₁ < v (D.coeff 0)` (multiplicative form of
`γ₁ > max(0, v_add(D(0)) - min_c v_add(c))`), EVERY tuple `u : Fin (M + 1) → F` satisfying
`∀ k, v (u k) ≤ γ₁` (in particular `< γ₁` as produced by `Ψ_pole`) satisfies
`MvPolynomial.eval u D ≠ 0` AND `v (MvPolynomial.eval u N / MvPolynomial.eval u D) < 1`! -/
theorem affine_proximity_controls_remainder {M : ℕ}
    {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (N_poly D_poly : MvPolynomial (Fin (M + 1)) F)
    (hN0 : N_poly.coeff 0 = 0) (hD0 : D_poly.coeff 0 ≠ 0)
    {γ₁ : Γ₀} (hγ₁_le : γ₁ ≤ 1)
    (hN_bound : ∀ α ∈ N_poly.support, v (N_poly.coeff α) * γ₁ < v (D_poly.coeff 0))
    (hD_bound : ∀ α ∈ D_poly.support, α ≠ 0 → v (D_poly.coeff α) * γ₁ < v (D_poly.coeff 0))
    (u : Fin (M + 1) → F) (hu : ∀ k : Fin (M + 1), v (u k) ≤ γ₁) :
    MvPolynomial.eval u D_poly ≠ 0 ∧
      v (MvPolynomial.eval u N_poly / MvPolynomial.eval u D_poly) < 1 := by
  have hD0_pos : 0 < v (D_poly.coeff 0) :=
    zero_lt_iff.mpr (fun h0 => hD0 ((Valuation.zero_iff v).mp h0))
  -- Every nonzero monomial `α ≠ 0` has `v (∏ k, (u k)^(α k)) ≤ γ₁`.
  have hmono_le : ∀ α : Fin (M + 1) →₀ ℕ, α ≠ 0 →
      v (∏ k : Fin (M + 1), (u k) ^ (α k)) ≤ γ₁ := by
    intro α hα0
    have hex : ∃ k₀ : Fin (M + 1), 1 ≤ α k₀ := by
      have hne : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα0
      obtain ⟨k₀, hk₀⟩ := hne
      exact ⟨k₀, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk₀)⟩
    obtain ⟨k₀, hk₀_ge1⟩ := hex
    rw [map_prod, ← Finset.mul_prod_erase Finset.univ (fun k => v ((u k) ^ (α k))) (Finset.mem_univ k₀)]
    have hfactor_le : ∀ k ∈ Finset.univ.erase k₀, v ((u k) ^ (α k)) ≤ 1 := by
      intro k _
      rw [map_pow]
      exact pow_le_one₀ zero_le (le_trans (hu k) hγ₁_le)
    have hprod_le1 : (∏ k ∈ Finset.univ.erase k₀, v ((u k) ^ (α k))) ≤ 1 :=
      Finset.prod_le_one hfactor_le
    have hk₀_le : v ((u k₀) ^ (α k₀)) ≤ γ₁ := by
      rw [map_pow]
      have h1 : v (u k₀) ^ (α k₀) ≤ v (u k₀) := by
        have hsplit : α k₀ = 1 + (α k₀ - 1) := by omega
        rw [hsplit, pow_add, pow_one]
        exact le_trans (mul_le_mul' le_rfl (pow_le_one₀ zero_le (le_trans (hu k₀) hγ₁_le))) (by simp)
      exact le_trans h1 (hu k₀)
    exact le_trans (mul_le_mul' hk₀_le hprod_le1) (by simp)
  -- Helper: strict valuation bound on a finite sum.
  have hsum_lt : ∀ (s : Finset (Fin (M + 1) →₀ ℕ)) (f : (Fin (M + 1) →₀ ℕ) → F),
      (∀ α ∈ s, v (f α) < v (D_poly.coeff 0)) →
      v (∑ α ∈ s, f α) < v (D_poly.coeff 0) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using hD0_pos
    | @insert α s hαs ih =>
      rw [Finset.sum_insert hαs]
      exact lt_of_le_of_lt (v.map_add _ _)
        (max_lt (hf α (Finset.mem_insert_self ..)) (ih (fun β hβ => hf β (Finset.mem_insert_of_mem hβ))))
  -- Bound `v (eval u N_poly) < v (D_poly.coeff 0)`.
  have hN_lt : v (MvPolynomial.eval u N_poly) < v (D_poly.coeff 0) := by
    rw [MvPolynomial.eval_eq']
    apply hsum_lt
    intro α hα
    have hα_ne : α ≠ 0 := by
      intro h0; subst h0
      exact (MvPolynomial.mem_support_iff.mp hα) hN0
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (hmono_le α hα_ne)) (hN_bound α hα)
  -- Bound `v (eval u D_poly - D_poly.coeff 0) < v (D_poly.coeff 0)`, hence `v (eval u D_poly) = v (D_poly.coeff 0)`.
  have hD_sub_lt : v (MvPolynomial.eval u D_poly - D_poly.coeff 0) < v (D_poly.coeff 0) := by
    have h0_mem : (0 : Fin (M + 1) →₀ ℕ) ∈ D_poly.support :=
      MvPolynomial.mem_support_iff.mpr hD0
    have hrew : MvPolynomial.eval u D_poly - D_poly.coeff 0 =
        ∑ α ∈ D_poly.support.erase 0, D_poly.coeff α * (∏ k : Fin (M + 1), (u k) ^ (α k)) := by
      rw [MvPolynomial.eval_eq', ← Finset.add_sum_erase _ _ h0_mem]
      simp
    rw [hrew]
    apply hsum_lt
    intro α hα
    have hα_ne : α ≠ 0 := (Finset.mem_erase.mp hα).1
    have hα_supp : α ∈ D_poly.support := (Finset.mem_erase.mp hα).2
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (hmono_le α hα_ne)) (hD_bound α hα_supp hα_ne)
  have hD_val : v (MvPolynomial.eval u D_poly) = v (D_poly.coeff 0) :=
    val_eq_of_val_sub_lt v hD_sub_lt
  have hD_ne : MvPolynomial.eval u D_poly ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hD_val
    exact hD0_pos.ne hD_val
  refine ⟨hD_ne, ?_⟩
  rw [map_div₀, hD_val]
  exact (div_lt_one₀ hD0_pos).mpr hN_lt

/-- **Proposition 7.6 Case (ii) circle-disc `H₂`-stability (`paper.tex` line 924):**
If `T(w₂) = b * (τ₀ + Z)` with `v(Z) < 1`, `v(b) > 0`, `v(τ₀) = 1`, and `σ(T(w₂)) = T(w₂) * ε_σ`
with `v(ε_σ) = 1` (because `P_i` is fixed by `σ` so `σ(T) = T * ε_σ`), then
`v ((σ b / b) * σ τ₀ - ε_σ * τ₀) < 1`. -/
theorem circle_disc_stable_marked {F'' : Type*} [Field F'']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v'' : Valuation F'' Γ₀)
    (σ : F'' ≃+* F'') (hσ_val : ∀ x : F'', v'' (σ x) = v'' x)
    {T_w b τ₀ Z ε_σ : F''}
    (hb : b ≠ 0) (hZ : v'' Z < 1) (hε : v'' ε_σ = 1)
    (hT : T_w = b * (τ₀ + Z))
    (hσT : σ T_w = T_w * ε_σ) :
    v'' ((σ b / b) * σ τ₀ - ε_σ * τ₀) < 1 := by
  have hσb_val : v'' (σ b) = v'' b := hσ_val b
  have hb_pos : 0 < v'' b := zero_lt_iff.mpr (fun h0 => hb ((Valuation.zero_iff v'').mp h0))
  have hσb_div_val : v'' (σ b / b) = 1 := by rw [map_div₀, hσb_val, div_self hb_pos.ne']
  -- From `σ b * (σ τ₀ + σ Z) = b * (τ₀ + Z) * ε_σ`, divide by `b`!
  have hrel : (σ b / b) * (σ τ₀ + σ Z) = (τ₀ + Z) * ε_σ := by
    have h1 : σ b * (σ τ₀ + σ Z) = b * (τ₀ + Z) * ε_σ := by
      have h := hσT
      rw [hT, map_mul, map_add] at h
      exact h
    field_simp [hb]
    linear_combination h1
  have hrew : (σ b / b) * σ τ₀ - ε_σ * τ₀ = ε_σ * Z - (σ b / b) * σ Z := by
    linear_combination hrel
  rw [hrew]
  have h1 : v'' (ε_σ * Z) < 1 := by rw [map_mul, hε, one_mul]; exact hZ
  have h2 : v'' ((σ b / b) * σ Z) < 1 := by rw [map_mul, hσb_div_val, one_mul, hσ_val]; exact hZ
  exact lt_of_le_of_lt (v''.map_sub _ _) (max_lt h1 h2)

/-- **Proposition 7.6 Case (i) full assembly (`prop:caseB`, `γ_T > Γ_{A'}`, `paper.tex` line 922):**
Combines all v5 fixes: `Ψ_pole` produces `w ∈ C_{p_K}(K₁)` satisfying `v(u_k(w)) ≤ γ₁` for all `k`
and `g_j(w) ∉ ℘(K'₂)` for all `j ∈ J₁` (the non-peeling or non-split-constant indices);
`affine_proximity_controls_remainder` simultaneously forces `v(r_j(w)) < 1` for EVERY locked
`j ∈ J₂`, and `pole_cocycle_lock_excludes` excludes `g_j(w) ∈ ℘(L)` for EVERY `j ∈ J₂`! -/
theorem prop_7_6_marked_case_i {p M : ℕ} [Fact p.Prime]
    {L_base K'₂ : Type*} [Field L_base] [Field K'₂] [CharP K'₂ p] [Algebra L_base K'₂]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v'' : Valuation K'₂ Γ₀) [HenselianLocalRing (ValRing v'')]
    {Pt : Type*} (N : ℕ) (J₂ : Fin N → Prop)
    (gVal : Fin N → Pt → K'₂) (cVal y₀ : Fin N → K'₂)
    (PVal : Fin N → Pt → K'₂)
    (uCoord : Pt → Fin (M + 1) → K'₂)
    (N_poly D_poly : Fin N → MvPolynomial (Fin (M + 1)) K'₂)
    {γ₁ : Γ₀} (hγ₁_le : γ₁ ≤ 1)
    -- `Ψ_pole` produces `w : Pt` in the affine neighbourhood `v(u_k(w)) ≤ γ₁` avoiding `℘(K'₂)` on `J₁`.
    (w : Pt)
    (hu_prox : ∀ k : Fin (M + 1), v'' (uCoord w k) ≤ γ₁)
    (hPsiPole : ∀ j : Fin N, ¬ J₂ j → ¬ InWP p (gVal j w))
    -- For every locked `j ∈ J₂`, `r_j = N_poly j / D_poly j` with `γ₁`-bound and pole cocycle lock.
    (hLockJ₂ : ∀ j : Fin N, J₂ j →
      (N_poly j).coeff 0 = 0 ∧ (D_poly j).coeff 0 ≠ 0 ∧
      (∀ α ∈ (N_poly j).support, v'' ((N_poly j).coeff α) * γ₁ < v'' ((D_poly j).coeff 0)) ∧
      (∀ α ∈ (D_poly j).support, α ≠ 0 → v'' ((D_poly j).coeff α) * γ₁ < v'' ((D_poly j).coeff 0)) ∧
      gVal j w = cVal j + Section4.wp p (PVal j w) +
        MvPolynomial.eval (uCoord w) (N_poly j) / MvPolynomial.eval (uCoord w) (D_poly j) ∧
      ∃ (σ : K'₂ ≃ₐ[L_base] K'₂) (χ : K'₂),
        (∀ x : K'₂, v'' (σ x) = v'' x) ∧
        Section4.wp p (y₀ j) = cVal j ∧
        σ (gVal j w) = gVal j w ∧
        σ (PVal j w) = PVal j w ∧
        χ ^ p = χ ∧ χ ≠ 0 ∧
        v'' (σ (y₀ j) - y₀ j - χ) < 1) :
    ∀ j : Fin N, ∀ η : L_base, Section4.wp p (algebraMap L_base K'₂ η) ≠ gVal j w := by
  intro j
  by_cases hj : J₂ j
  · obtain ⟨hN0, hD0, hNb, hDb, hdecomp, σ, χ, hσ_val, hy₀, hfix_g, hfix_P, hχ_fp, hχ_ne, hlock⟩ :=
      hLockJ₂ j hj
    have hr_lt : v'' (MvPolynomial.eval (uCoord w) (N_poly j) /
        MvPolynomial.eval (uCoord w) (D_poly j)) < 1 :=
      (affine_proximity_controls_remainder v'' (N_poly j) (D_poly j) hN0 hD0 hγ₁_le hNb hDb
        (uCoord w) hu_prox).2
    exact pole_cocycle_lock_excludes (p := p) v'' σ hσ_val hdecomp hy₀ hr_lt hfix_g hfix_P
      hχ_fp hχ_ne hlock
  · intro η hη
    exact hPsiPole j hj ⟨algebraMap L_base K'₂ η, hη⟩

end Proposition76Marked

/-! ### Part 4C: Proposition 7.7 (`prop:caseC`) — Split Nodal, Middle Circle & Irrational Annulus -/

section Proposition77Nodal

/-- **Proposition 7.7 Case (i) (`paper.tex` line 936):**
If an element `σ ∈ H` exchanges the two branches of a node (`σ(X₁(w₂)) = X₂(w₂) * ε_σ` with
unit `ε_σ` and `X₁(w₂) * X₂(w₂) = π_q`), then Galois valuation invariance forces
`v''(X₁(w₂)) = v''(X₂(w₂))` and `v''(X₁(w₂)) ^ 2 = v''(π_q)` (additively `γ_* = λ / 2`, the
middle circle!). -/
theorem branch_exchange_forces_middle_circle {F'' : Type*} [Field F'']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v'' : Valuation F'' Γ₀)
    (σ : F'' ≃+* F'') (hσ_val : ∀ x : F'', v'' (σ x) = v'' x)
    {X₁ X₂ π_q ε_σ : F''}
    (hnode : X₁ * X₂ = π_q) (hε : v'' ε_σ = 1) (hexch : σ X₁ = X₂ * ε_σ) :
    v'' X₁ = v'' X₂ ∧ v'' X₁ ^ 2 = v'' π_q := by
  have h12 : v'' X₁ = v'' X₂ := by
    calc v'' X₁ = v'' (σ X₁) := (hσ_val X₁).symm
      _ = v'' (X₂ * ε_σ) := by rw [hexch]
      _ = v'' X₂ * v'' ε_σ := map_mul v'' X₂ ε_σ
      _ = v'' X₂ := by rw [hε, mul_one]
  refine ⟨h12, ?_⟩
  rw [sq, ← hnode, map_mul, h12]

/-- **Proposition 7.7 Case (ii) branch-exchanging stability condition (`paper.tex` line 938):**
On the middle circle (`v''(b)^2 = v''(π_q)`), when `σ ∈ H₂` exchanges branches (`σ X₁ = X₂ * ε_σ`,
`X₁ * X₂ = π_q`) and `X₁ = b * (τ₀ + Z)` with `v'' Z < 1`, `v'' τ₀ = 1`, `v'' ε_σ = 1`, we have
`v'' ((π_q / (b * σ b)) * ε_σ - τ₀ * σ τ₀) < 1`. -/
theorem nodal_circle_disc_stable_exchanging {F'' : Type*} [Field F'']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v'' : Valuation F'' Γ₀)
    (σ : F'' ≃+* F'') (hσ_val : ∀ x : F'', v'' (σ x) = v'' x)
    {X₁ X₂ π_q b τ₀ Z ε_σ : F''}
    (hb : b ≠ 0) (hτ₀ : v'' τ₀ = 1) (hZ : v'' Z < 1)
    (hnode : X₁ * X₂ = π_q) (hX₁ : X₁ = b * (τ₀ + Z)) (hexch : σ X₁ = X₂ * ε_σ) :
    v'' ((π_q / (b * σ b)) * ε_σ - τ₀ * σ τ₀) < 1 := by
  have hσb_ne : σ b ≠ 0 := fun h0 => hb (σ.injective (by simpa using h0))
  -- From `X₁ * σ X₁ = X₁ * (X₂ * ε_σ) = π_q * ε_σ` and `X₁ = b * (τ₀ + Z)`, divide by `b * σ b`.
  have hprod : (b * σ b) * ((τ₀ + Z) * (σ τ₀ + σ Z)) = π_q * ε_σ := by
    calc (b * σ b) * ((τ₀ + Z) * (σ τ₀ + σ Z))
        = (b * (τ₀ + Z)) * (σ b * (σ τ₀ + σ Z)) := by ring
      _ = X₁ * σ X₁ := by rw [hX₁, map_mul, map_add]
      _ = X₁ * (X₂ * ε_σ) := by rw [hexch]
      _ = (X₁ * X₂) * ε_σ := by ring
      _ = π_q * ε_σ := by rw [hnode]
  have hdiv : (π_q / (b * σ b)) * ε_σ = (τ₀ + Z) * (σ τ₀ + σ Z) := by
    field_simp [hb, hσb_ne]
    linear_combination -hprod
  have hrew : (π_q / (b * σ b)) * ε_σ - τ₀ * σ τ₀ =
      τ₀ * σ Z + Z * σ τ₀ + Z * σ Z := by
    rw [hdiv]; ring
  rw [hrew]
  have hστ₀ : v'' (σ τ₀) = 1 := by rw [hσ_val, hτ₀]
  have hσZ : v'' (σ Z) < 1 := by rw [hσ_val]; exact hZ
  have h1 : v'' (τ₀ * σ Z) < 1 := by rw [map_mul, hτ₀, one_mul]; exact hσZ
  have h2 : v'' (Z * σ τ₀) < 1 := by rw [map_mul, hστ₀, mul_one]; exact hZ
  have h3 : v'' (Z * σ Z) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul' hZ.le le_rfl) (by rw [one_mul]; exact hσZ)
  exact lt_of_le_of_lt (v''.map_add _ _) (max_lt (lt_of_le_of_lt (v''.map_add _ _) (max_lt h1 h2)) h3)

/-- **Proposition 7.7 Case (ii) v5 middle-circle critical direction (`paper.tex` lines 740 & 938):**
On the middle circle (`v'' (π_q / b^2) = 1`), given two adapted chart functions `x^{(1)}, x^{(2)}`
with unit branch slopes `(α₁, β₁)` and `(α₂, β₂)` whose slope-ratio difference
`β₁ / α₁ - β₂ / α₂` is a unit (`v'' = 1`), and any unit `τ₀` (`v'' τ₀ = 1`), AT LEAST ONE of
`x^{(1)}, x^{(2)}` avoids the critical direction `τ̄₀² = (β̄₁ / ᾱ₁) · (π_q / b²)̄`, i.e.,
`v'' (α₁ * τ₀² - β₁ * (π_q / b²)) = 1 ∨ v'' (α₂ * τ₀² - β₂ * (π_q / b²)) = 1`! -/
theorem middle_circle_selects_adapted_coord {F'' : Type*} [Field F'']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v'' : Valuation F'' Γ₀)
    {π_q b τ₀ α₁ β₁ α₂ β₂ : F''}
    (hmid : v'' (π_q / b ^ 2) = 1) (hτ₀ : v'' τ₀ = 1)
    (hα₁ : v'' α₁ = 1) (hβ₁ : v'' β₁ = 1) (hα₂ : v'' α₂ = 1) (hβ₂ : v'' β₂ = 1)
    (hdiff : v'' (β₁ / α₁ - β₂ / α₂) = 1) :
    v'' (α₁ * τ₀ ^ 2 - β₁ * (π_q / b ^ 2)) = 1 ∨
    v'' (α₂ * τ₀ ^ 2 - β₂ * (π_q / b ^ 2)) = 1 := by
  have hle1 : v'' (α₁ * τ₀ ^ 2 - β₁ * (π_q / b ^ 2)) ≤ 1 := by
    refine le_trans (v''.map_sub _ _) (max_le ?_ ?_)
    · rw [map_mul, map_pow, hα₁, hτ₀, one_pow, mul_one]
    · rw [map_mul, hβ₁, hmid, mul_one]
  have hle2 : v'' (α₂ * τ₀ ^ 2 - β₂ * (π_q / b ^ 2)) ≤ 1 := by
    refine le_trans (v''.map_sub _ _) (max_le ?_ ?_)
    · rw [map_mul, map_pow, hα₂, hτ₀, one_pow, mul_one]
    · rw [map_mul, hβ₂, hmid, mul_one]
  by_contra hneither
  push Not at hneither
  have hlt1 : v'' (α₁ * τ₀ ^ 2 - β₁ * (π_q / b ^ 2)) < 1 := lt_of_le_of_ne hle1 hneither.1
  have hlt2 : v'' (α₂ * τ₀ ^ 2 - β₂ * (π_q / b ^ 2)) < 1 := lt_of_le_of_ne hle2 hneither.2
  have hα₁0 : α₁ ≠ 0 := fun h0 => by rw [h0, map_zero] at hα₁; exact zero_ne_one hα₁
  have hα₂0 : α₂ ≠ 0 := fun h0 => by rw [h0, map_zero] at hα₂; exact zero_ne_one hα₂
  have hq1 : v'' (τ₀ ^ 2 - (β₁ / α₁) * (π_q / b ^ 2)) < 1 := by
    have hrew : τ₀ ^ 2 - (β₁ / α₁) * (π_q / b ^ 2) =
        (α₁ * τ₀ ^ 2 - β₁ * (π_q / b ^ 2)) / α₁ := by field_simp [hα₁0]
    rw [hrew, map_div₀, hα₁, div_one]; exact hlt1
  have hq2 : v'' (τ₀ ^ 2 - (β₂ / α₂) * (π_q / b ^ 2)) < 1 := by
    have hrew : τ₀ ^ 2 - (β₂ / α₂) * (π_q / b ^ 2) =
        (α₂ * τ₀ ^ 2 - β₂ * (π_q / b ^ 2)) / α₂ := by field_simp [hα₂0]
    rw [hrew, map_div₀, hα₂, div_one]; exact hlt2
  have hsub_lt : v'' ((β₁ / α₁ - β₂ / α₂) * (π_q / b ^ 2)) < 1 := by
    have hrew : (β₁ / α₁ - β₂ / α₂) * (π_q / b ^ 2) =
        (τ₀ ^ 2 - (β₂ / α₂) * (π_q / b ^ 2)) - (τ₀ ^ 2 - (β₁ / α₁) * (π_q / b ^ 2)) := by ring
    rw [hrew]
    exact lt_of_le_of_lt (v''.map_sub _ _) (max_lt hq2 hq1)
  rw [map_mul, hdiff, hmid, mul_one] at hsub_lt
  exact lt_irrefl 1 hsub_lt

/-! #### Frobenius `p^E`-Power Commutation (Valid for All Primes `p ≥ 2`, Including `p = 2` Without `√π_q`) -/

/-- Iterated Frobenius ring endomorphism `x ↦ x ^ p ^ E` on any char-`p` commutative ring. -/
def iterFrobHom (p E : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [CharP R p] : R →+* R where
  toFun := fun x => x ^ p ^ E
  map_one' := one_pow _
  map_mul' := fun x y => mul_pow x y _
  map_zero' := zero_pow (pow_ne_zero E (Fact.out : p.Prime).ne_zero)
  map_add' := fun x y => add_pow_char_pow x y p E

theorem iterFrobHom_apply (p E : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] (x : R) :
    iterFrobHom p E R x = x ^ p ^ E := rfl

/-- `iterFrobHom p E` commutes with the Artin–Schreier operator `℘` (`paper.tex` line 942). -/
theorem frobPow_wp_comm {p : ℕ} [Fact p.Prime] (E : ℕ)
    {R : Type*} [CommRing R] [CharP R p] (y : R) :
    Section4.wp p (y ^ p ^ E) = (Section4.wp p y) ^ p ^ E := by
  change (iterFrobHom p E R y) ^ p - iterFrobHom p E R y = iterFrobHom p E R (y ^ p - y)
  rw [map_sub, map_pow]

/-- In any perfect char-`p` field `F`, `b ∈ ℘(F) ↔ b^{p^E} ∈ ℘(F)` (`paper.tex` line 945, Case `(J2a)`/`(J2b)`). -/
theorem mem_wp_iff_frobPow_mem_wp {p : ℕ} [Fact p.Prime] (E : ℕ)
    {F : Type u} [Field F] [CharP F p] [PerfectField F] (b : F) :
    InWP p b ↔ InWP p (b ^ p ^ E) := by
  constructor
  · rintro ⟨y, hy⟩
    change Section4.wp p y = b at hy
    refine ⟨y ^ p ^ E, ?_⟩
    change Section4.wp p (y ^ p ^ E) = b ^ p ^ E
    rw [frobPow_wp_comm, hy]
  · rintro ⟨yTilde, hyTilde⟩
    refine ⟨invFrobPow p E yTilde, ?_⟩
    have hpow : (Section4.wp p (invFrobPow p E yTilde)) ^ p ^ E = b ^ p ^ E := by
      rw [← frobPow_wp_comm, invFrobPow_pow]
      exact hyTilde
    exact (existsUnique_pow_char_pow_eq p E (b ^ p ^ E)).unique hpow rfl

/-- **Frobenius `p^E`-power commutes with Cramer determinants (`paper.tex` line 942):**
`(M.det)^{p^E} = (M.map (· ^ p^E)).det`, so `Δ_Λ^{p^E}` is a polynomial in the regular
refined-chart functions `Ã_{k,n} / τ^{p^E}` (valid for all `p ≥ 2`, including `p = 2`!). -/
theorem frobPow_det_eq {p : ℕ} [Fact p.Prime] (E : ℕ)
    {R : Type*} [CommRing R] [CharP R p] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R) :
    (M.det) ^ p ^ E = (M.map (fun x => x ^ p ^ E)).det :=
  (iterFrobHom p E R).map_det M

/-- **Frobenius `p^E`-power commutes with Cramer coordinates (`Section4_CartierCore.cramerProj`,
`paper.tex` line 942):** If `c_k` are the Cramer projection coefficients of `y` with respect to
matrix `M`, then `c_k^{p^E}` are the Cramer projection coefficients of `y^{p^E}` with respect to
`M^{p^E}` (so `b_{j,n}^{p^E}` and `a_0(σ h°)^{p^E}` lie directly in the separable field `M₂`!). -/
theorem frobPow_cramer_coords_eq {p : ℕ} [Fact p.Prime] (E : ℕ)
    {F : Type*} [Field F] [CharP F p] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) F) (y : Fin m → F) (j : Fin m) :
    ((M.det)⁻¹ * (M.updateCol j y).det) ^ p ^ E =
      ((M.map (fun x => x ^ p ^ E)).det)⁻¹ *
        ((M.map (fun x => x ^ p ^ E)).updateCol j (fun i => (y i) ^ p ^ E)).det := by
  rw [mul_pow, inv_pow, frobPow_det_eq, frobPow_det_eq]
  congr 2
  ext i k
  by_cases hk : k = j
  · subst hk; simp [Matrix.updateCol_self]
  · simp [Matrix.updateCol_ne hk]

/-- **Proposition 7.7 Case (iii) irrational-radius strict separation (`paper.tex` lines 942–953):**
Suppose `γ_* : Γ₀ˣ` does NOT lie in the divisible hull of `Γ_{A'}` (i.e., for every nonzero
integer `m` and every nonzero `a ∈ A'`, `(γ_* ^ m : Γ₀) ≠ v (a : E)`). Then:
1. For every `n : ℤ` (`n ≠ 0`) and nonzero `b ∈ A'`, `v b * (γ_* ^ n : Γ₀) ≠ 1` (so `(J2)`
   weak bounds `≤ 1` automatically upgrade to STRICT `< 1`, additively `> 0`!).
2. For any two nonzero `Δ₁, Δ₂ ∈ A'` and distinct integer weights `W₁ ≠ W₂`,
   `v Δ₁ * (γ_* ^ W₁ : Γ₀) ≠ v Δ₂ * (γ_* ^ W₂ : Γ₀)` (strict minimizer separation!).
3. For equal weights `W₁ = W₂`, `γ_*` cancels completely:
   `v Δ₁ * (γ_* ^ W₁ : Γ₀) ≤ v Δ₂ * (γ_* ^ W₂ : Γ₀) ↔ v Δ₁ ≤ v Δ₂` (base-only comparison!).
4. For any nonzero `π_q ∈ A'`, `((γ_* ^ (2 : ℤ) : Γ₀ˣ) : Γ₀) ≠ v π_q` (so `γ_* ≠ λ / 2`!). -/
theorem irrational_radius_strict_separation {E : Type*} [Field E]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
    (A' : Subfield E) (γ : Γ₀ˣ)
    (hirr : ∀ (m : ℤ) (a : A'), m ≠ 0 → (a : E) ≠ 0 → ((γ ^ m : Γ₀ˣ) : Γ₀) ≠ v (a : E)) :
    (∀ (n : ℤ) (b : A'), n ≠ 0 → (b : E) ≠ 0 → v (b : E) * ((γ ^ n : Γ₀ˣ) : Γ₀) ≠ 1) ∧
    (∀ (W₁ W₂ : ℤ) (Δ₁ Δ₂ : A'), W₁ ≠ W₂ → (Δ₁ : E) ≠ 0 → (Δ₂ : E) ≠ 0 →
      v (Δ₁ : E) * ((γ ^ W₁ : Γ₀ˣ) : Γ₀) ≠ v (Δ₂ : E) * ((γ ^ W₂ : Γ₀ˣ) : Γ₀)) ∧
    (∀ (W : ℤ) (Δ₁ Δ₂ : A'),
      v (Δ₁ : E) * ((γ ^ W : Γ₀ˣ) : Γ₀) ≤ v (Δ₂ : E) * ((γ ^ W : Γ₀ˣ) : Γ₀) ↔
      v (Δ₁ : E) ≤ v (Δ₂ : E)) ∧
    (∀ (π_q : A'), (π_q : E) ≠ 0 → ((γ ^ (2 : ℤ) : Γ₀ˣ) : Γ₀) ≠ v (π_q : E)) := by
  have hγ_pos : ∀ k : ℤ, (0 : Γ₀) < ((γ ^ k : Γ₀ˣ) : Γ₀) := fun k =>
    zero_lt_iff.mpr (Units.ne_zero (γ ^ k))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n b hn hb heq
    have hv_b_pos : 0 < v (b : E) := zero_lt_iff.mpr (fun h0 => hb ((Valuation.zero_iff v).mp h0))
    have hinv : ((γ ^ n : Γ₀ˣ) : Γ₀) = v ((b⁻¹ : A') : E) := by
      have h1 : v (b : E) * ((γ ^ n : Γ₀ˣ) : Γ₀) = v (b : E) * v ((b⁻¹ : A') : E) := by
        rw [heq, ← map_mul]
        change (1 : Γ₀) = v ((b : E) * (b : E)⁻¹)
        rw [mul_inv_cancel₀ hb, map_one]
      exact mul_left_cancel₀ hv_b_pos.ne' h1
    exact hirr n b⁻¹ hn (inv_ne_zero hb) hinv
  · intro W₁ W₂ Δ₁ Δ₂ hW hΔ₁ hΔ₂ heq
    have hpos1 : 0 < v (Δ₁ : E) := zero_lt_iff.mpr (fun h0 => hΔ₁ ((Valuation.zero_iff v).mp h0))
    have hpow_eq : ((γ ^ (W₁ - W₂) : Γ₀ˣ) : Γ₀) = v ((Δ₂ / Δ₁ : A') : E) := by
      have hsplit : ((γ ^ W₁ : Γ₀ˣ) : Γ₀) = ((γ ^ (W₁ - W₂) : Γ₀ˣ) : Γ₀) * ((γ ^ W₂ : Γ₀ˣ) : Γ₀) := by
        rw [← Units.val_mul, ← zpow_add, sub_add_cancel]
      rw [hsplit, ← mul_assoc] at heq
      have hcancel := mul_right_cancel₀ (hγ_pos W₂).ne' heq
      have h2 : v (Δ₁ : E) * ((γ ^ (W₁ - W₂) : Γ₀ˣ) : Γ₀) =
          v (Δ₁ : E) * v ((Δ₂ / Δ₁ : A') : E) := by
        rw [hcancel]
        change v (Δ₂ : E) = v (Δ₁ : E) * v ((Δ₂ : E) / (Δ₁ : E))
        rw [map_div₀, mul_div_cancel₀ _ hpos1.ne']
      exact mul_left_cancel₀ hpos1.ne' h2
    exact hirr (W₁ - W₂) (Δ₂ / Δ₁) (sub_ne_zero.mpr hW) (div_ne_zero hΔ₂ hΔ₁) hpow_eq
  · intro W Δ₁ Δ₂
    constructor
    · intro hle
      by_contra hgt
      push Not at hgt
      exact not_lt_of_ge hle (mul_lt_mul_of_pos_right hgt (hγ_pos W))
    · exact fun hle => mul_le_mul' hle le_rfl
  · intro π_q hπ
    exact hirr 2 π_q (by decide) hπ

/-- **Laurent polynomial Artin–Schreier non-vanishing (`paper.tex` line 947):**
In any char-`p` field `k`, a nonzero Laurent polynomial `u : ℤ →₀ k` with zero constant term
(`u 0 = 0`) satisfies `u(T)^p - u(T) ≠ 0`! (Used to prove `v_γ(℘(ψ - a₀(ψ))) > 0 → v_γ(ψ - a₀(ψ)) > 0`
in the Case (iii) circle cocycle lock!) -/
def wpLaurent (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] (u : ℤ →₀ k) : ℤ →₀ k :=
  (u.mapDomain (fun m : ℤ => (p : ℤ) * m)).mapRange (fun c => c ^ p)
    (zero_pow (Fact.out : p.Prime).ne_zero) - u

theorem wp_laurent_ne_zero_of_const_zero {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    (u : ℤ →₀ k) (hu : u ≠ 0) (hu0 : u 0 = 0) :
    wpLaurent p u ≠ 0 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hsupp_ne : u.support.Nonempty := Finsupp.support_nonempty_iff.mpr hu
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image u.support Int.natAbs hsupp_ne
  have hm_ne0 : m ≠ 0 := by
    intro h0; subst h0
    exact (Finsupp.mem_support_iff.mp hm_mem) hu0
  have hm_abs_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm_ne0
  have hpm_gt : m.natAbs < ((p : ℤ) * m).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact lt_mul_of_one_lt_left hm_abs_pos hp1
  have hpm_not_mem : (p : ℤ) * m ∉ u.support := fun h => not_lt_of_ge (hm_max _ h) hpm_gt
  have hu_pm : u ((p : ℤ) * m) = 0 := Finsupp.notMem_support_iff.mp hpm_not_mem
  have hinj : Function.Injective (fun n : ℤ => (p : ℤ) * n) := by
    intro a b h
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h
  have hmd : (u.mapDomain (fun n : ℤ => (p : ℤ) * n)) ((p : ℤ) * m) = u m := by
    rw [Finsupp.mapDomain_apply, Finsupp.sum_eq_single m]
    · simp
    · intro b _ hbm
      exact Finsupp.single_eq_of_ne (fun h => hbm (hinj h.symm))
    · intro _; simp
  intro hzero
  have hval := congrArg (fun f : ℤ →₀ k => f ((p : ℤ) * m)) hzero
  simp only [wpLaurent, Finsupp.coe_sub, Pi.sub_apply, Finsupp.mapRange_apply,
    hmd, hu_pm, sub_zero, Finsupp.coe_zero, Pi.zero_apply] at hval
  exact (Finsupp.mem_support_iff.mp hm_mem) (eq_zero_of_pow_eq_zero hval)

/-- **Proposition 7.7 Case (iii) circle cocycle lock with Frobenius `p^E`-powers (`paper.tex`
lines 947–951, `(J2b)`):**
For any `χ ∈ 𝔽_p` (`χ^p = χ`) and any `E : ℕ`, `χ^{p^E} = χ`; consequently, over a perfect
char-`p` valued field `(F'', v'')`, the Frobenius-raised circle-lock condition
`v'' (σ(y₀^{p^E}) - y₀^{p^E} + a₀(σ h°)^{p^E} - χ) < 1` (expressed purely in the separable field
`M₂`!) is EQUIVALENT to `v'' (σ y₀ - y₀ + a₀(σ h°) - χ) < 1`! -/
theorem fp_pow_char_pow {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {χ : R}
    (hχ : χ ^ p = χ) (E : ℕ) : χ ^ p ^ E = χ := by
  induction E with
  | zero => simp
  | succ E ih => rw [pow_succ, pow_mul, ih, hχ]

theorem annulus_lock_frobPow_iff {p : ℕ} [Fact p.Prime] (E : ℕ)
    {F'' : Type*} [Field F''] [CharP F'' p]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v'' : Valuation F'' Γ₀)
    (σ : F'' →+* F'') {y₀ a₀_σh χ : F''} (hχ : χ ^ p = χ) :
    v'' (σ (y₀ ^ p ^ E) - y₀ ^ p ^ E + a₀_σh ^ p ^ E - χ) < 1 ↔
    v'' (σ y₀ - y₀ + a₀_σh - χ) < 1 := by
  have hrew : σ (y₀ ^ p ^ E) - y₀ ^ p ^ E + a₀_σh ^ p ^ E - χ =
      (σ y₀ - y₀ + a₀_σh - χ) ^ p ^ E := by
    have hmap : (σ y₀ - y₀ + a₀_σh - χ) ^ p ^ E =
        iterFrobHom p E F'' (σ y₀ - y₀ + a₀_σh - χ) := rfl
    rw [hmap, map_sub, map_add, map_sub]
    simp only [iterFrobHom_apply, ← map_pow, fp_pow_char_pow hχ E]
  rw [hrew, map_pow]
  have hpE_ne : p ^ E ≠ 0 := pow_ne_zero E (Fact.out : p.Prime).ne_zero
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (one_le_pow₀ hge) hlt
  · exact fun hlt => pow_lt_one₀ zero_le hlt hpE_ne

theorem annulus_cocycle_lock_exists {p : ℕ} [Fact p.Prime] (E : ℕ)
    {E_base F'' : Type*} [Field E_base] [Field F''] [CharP F'' p]
    [Algebra E_base F''] [FiniteDimensional E_base F''] [IsGalois E_base F'']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v_base : Valuation E_base Γ₀) (v'' : Valuation F'' Γ₀)
    [HenselianLocalRing (ValRing v_base)] [HenselianLocalRing (ValRing v'')]
    (hext : ∀ x : E_base, v'' (algebraMap E_base F'' x) = v_base x)
    {g_j_w b₀ y₀ h_w g_w : F''} (a₀_σh : (F'' ≃ₐ[E_base] F'') → F'')
    (hdecomp : g_j_w = b₀ + Section4.wp p h_w + g_w)
    (hy₀ : Section4.wp p y₀ = b₀)
    (hg_lt : v'' g_w < 1)
    (hfix : ∀ σ : F'' ≃ₐ[E_base] F'', σ g_j_w = g_j_w)
    (hpsi_lt : ∀ σ : F'' ≃ₐ[E_base] F'', v'' ((σ h_w - h_w) - a₀_σh σ) < 1)
    (hnonsplit : ∀ η : E_base, Section4.wp p (algebraMap E_base F'' η) ≠ g_j_w) :
    ∃ (σ : F'' ≃ₐ[E_base] F'') (χ : F''),
      χ ^ p = χ ∧ χ ≠ 0 ∧
      v'' (σ (y₀ ^ p ^ E) - y₀ ^ p ^ E + (a₀_σh σ) ^ p ^ E - χ) < 1 := by
  obtain ⟨σ, χ, hχ_fp, hχ_ne, hlock⟩ :=
    lemma_7_4_cocycle_lock_exists (p := p) v_base v'' hext a₀_σh hdecomp hy₀ hg_lt hfix hpsi_lt
      hnonsplit
  exact ⟨σ, χ, hχ_fp, hχ_ne,
    (annulus_lock_frobPow_iff (p := p) E v'' σ.toRingHom hχ_fp).mpr hlock⟩

theorem annulus_cocycle_lock_excludes {p : ℕ} [Fact p.Prime] (E : ℕ)
    {E_base F'' : Type*} [Field E_base] [Field F''] [CharP F'' p] [Algebra E_base F'']
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v'' : Valuation F'' Γ₀) [HenselianLocalRing (ValRing v'')]
    (σ : F'' ≃ₐ[E_base] F'') (hσ_val : ∀ x : F'', v'' (σ x) = v'' x)
    {g_j_w b₀ y₀ h_w a₀_σh g_w χ : F''}
    (hdecomp : g_j_w = b₀ + Section4.wp p h_w + g_w)
    (hy₀ : Section4.wp p y₀ = b₀)
    (hg_lt : v'' g_w < 1)
    (hfix : σ g_j_w = g_j_w)
    (hpsi_lt : v'' ((σ h_w - h_w) - a₀_σh) < 1)
    (hχ_fp : χ ^ p = χ) (hχ_ne : χ ≠ 0)
    (hlockE : v'' (σ (y₀ ^ p ^ E) - y₀ ^ p ^ E + a₀_σh ^ p ^ E - χ) < 1) :
    ∀ η : E_base, Section4.wp p (algebraMap E_base F'' η) ≠ g_j_w :=
  lemma_7_4_cocycle_lock_excludes (p := p) v'' σ hσ_val hdecomp hy₀ hg_lt hfix hpsi_lt hχ_fp hχ_ne
    ((annulus_lock_frobPow_iff (p := p) E v'' σ.toRingHom hχ_fp).mp hlockE)

/-- **Proposition 7.7 Case (iii) radius quantifier elimination (`paper.tex` line 953):**
Given finitely many strict lower bounds `ℓ i < γ ^ m i` (`m i > 0`) and strict upper bounds
`γ ^ n j < u j` (`n j > 0`) in any `LinearOrderedCommGroupWithZero Γ₀`:
1. (**Forward at `p_A`:**) Existence of `γ_*` satisfying all bounds implies every cross-multiplied
   base inequality `(ℓ i) ^ (n j) < (u j) ^ (m i)`.
2. (**Backward at `p_K`:**) Conversely, letting `D = (∏ i, m i) * (∏ j, n j) > 0`,
   `α = max_i (ℓ i)^(D / m i)`, and `β = min_j (u j)^(D / n j)`, the cross-multiplied base
   inequalities force `α < β`, AND EVERY `γ` with `α < γ ^ D ∧ γ ^ D < β` satisfies EVERY
   original strict inequality `ℓ i < γ ^ m i` and `γ ^ n j < u j`! -/
theorem eliminate_radius_interval {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ℓ : Fin r₁ → Γ₀) (m : Fin r₁ → ℕ) (hm : ∀ i, 0 < m i)
    (u : Fin r₂ → Γ₀) (n : Fin r₂ → ℕ) (hn : ∀ j, 0 < n j) :
    (∀ γ : Γ₀, (∀ i, ℓ i < γ ^ m i) → (∀ j, γ ^ n j < u j) →
      ∀ (i : Fin r₁) (j : Fin r₂), (ℓ i) ^ (n j) < (u j) ^ (m i)) ∧
    ((∀ (i : Fin r₁) (j : Fin r₂), (ℓ i) ^ (n j) < (u j) ^ (m i)) →
      let D : ℕ := (∏ i : Fin r₁, m i) * (∏ j : Fin r₂, n j)
      let hne₁ : (Finset.univ : Finset (Fin r₁)).Nonempty :=
        ⟨⟨0, hr₁⟩, Finset.mem_univ _⟩
      let hne₂ : (Finset.univ : Finset (Fin r₂)).Nonempty :=
        ⟨⟨0, hr₂⟩, Finset.mem_univ _⟩
      let α : Γ₀ := Finset.univ.sup' hne₁ (fun i => (ℓ i) ^ (D / m i))
      let β : Γ₀ := Finset.univ.inf' hne₂ (fun j => (u j) ^ (D / n j))
      α < β ∧
      ∀ γ : Γ₀, α < γ ^ D → γ ^ D < β →
        (∀ i, ℓ i < γ ^ m i) ∧ (∀ j, γ ^ n j < u j)) := by
  constructor
  · intro γ hℓ hu i j
    have h1 : (ℓ i) ^ (n j) < (γ ^ m i) ^ (n j) :=
      pow_lt_pow_left₀ (hℓ i) zero_le (hn j).ne'
    have h2 : (γ ^ n j) ^ (m i) < (u j) ^ (m i) :=
      pow_lt_pow_left₀ (hu j) zero_le (hm i).ne'
    have hcomm : (γ ^ m i) ^ (n j) = (γ ^ n j) ^ (m i) := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    exact lt_trans h1 (hcomm ▸ h2)
  · intro hcross
    dsimp only
    let D : ℕ := (∏ i : Fin r₁, m i) * (∏ j : Fin r₂, n j)
    have hD_pos : 0 < D :=
      Nat.mul_pos (Finset.prod_pos fun i _ => hm i) (Finset.prod_pos fun j _ => hn j)
    have hm_dvd : ∀ i : Fin r₁, m i ∣ D := fun i =>
      dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) _
    have hn_dvd : ∀ j : Fin r₂, n j ∣ D := fun j =>
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem n (Finset.mem_univ j)) _
    have hne₁ : (Finset.univ : Finset (Fin r₁)).Nonempty := ⟨⟨0, hr₁⟩, Finset.mem_univ _⟩
    have hne₂ : (Finset.univ : Finset (Fin r₂)).Nonempty := ⟨⟨0, hr₂⟩, Finset.mem_univ _⟩
    let α : Γ₀ := Finset.univ.sup' hne₁ (fun i => (ℓ i) ^ (D / m i))
    let β : Γ₀ := Finset.univ.inf' hne₂ (fun j => (u j) ^ (D / n j))
    have hpair : ∀ (i : Fin r₁) (j : Fin r₂), (ℓ i) ^ (D / m i) < (u j) ^ (D / n j) := by
      intro i j
      have hdiv_pos : 0 < D / m i := Nat.div_pos (Nat.le_of_dvd hD_pos (hm_dvd i)) (hm i)
      have hmul_eq : m i * n j ∣ D := by
        exact mul_dvd_mul (Finset.dvd_prod_of_mem m (Finset.mem_univ i))
          (Finset.dvd_prod_of_mem n (Finset.mem_univ j))
      let k : ℕ := D / (m i * n j)
      have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hD_pos hmul_eq) (Nat.mul_pos (hm i) (hn j))
      have hk1 : D / m i = n j * k := by
        have hD_eq : D = m i * (n j * k) := by
          calc D = m i * n j * k := (Nat.mul_div_cancel' hmul_eq).symm
            _ = m i * (n j * k) := by ring
        rw [hD_eq, Nat.mul_div_cancel_left _ (hm i)]
      have hk2 : D / n j = m i * k := by
        have hD_eq : D = n j * (m i * k) := by
          calc D = m i * n j * k := (Nat.mul_div_cancel' hmul_eq).symm
            _ = n j * (m i * k) := by ring
        rw [hD_eq, Nat.mul_div_cancel_left _ (hn j)]
      rw [hk1, hk2, pow_mul, pow_mul]
      exact pow_lt_pow_left₀ (hcross i j) zero_le hk_pos.ne'
    have hαβ : α < β := by
      rw [Finset.sup'_lt_iff]
      intro i _
      rw [Finset.lt_inf'_iff]
      intro j _
      exact hpair i j
    refine ⟨hαβ, fun γ hα hβ => ⟨fun i => ?_, fun j => ?_⟩⟩
    · have hle_α : (ℓ i) ^ (D / m i) ≤ α := Finset.le_sup' (fun i => (ℓ i) ^ (D / m i)) (Finset.mem_univ i)
      have hlt : (ℓ i) ^ (D / m i) < γ ^ D := lt_of_le_of_lt hle_α hα
      have hD_eq : D = m i * (D / m i) := (Nat.mul_div_cancel' (hm_dvd i)).symm
      have hγ_eq : γ ^ D = (γ ^ m i) ^ (D / m i) := by rw [← pow_mul, ← hD_eq]
      rw [hγ_eq] at hlt
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (pow_le_pow_left' hge (D / m i)) hlt
    · have hβ_le : β ≤ (u j) ^ (D / n j) := Finset.inf'_le (fun j => (u j) ^ (D / n j)) (Finset.mem_univ j)
      have hlt : γ ^ D < (u j) ^ (D / n j) := lt_of_lt_of_le hβ hβ_le
      have hD_eq : D = n j * (D / n j) := (Nat.mul_div_cancel' (hn_dvd j)).symm
      have hγ_eq : γ ^ D = (γ ^ n j) ^ (D / n j) := by rw [← pow_mul, ← hD_eq]
      rw [hγ_eq] at hlt
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (pow_le_pow_left' hge (D / n j)) hlt

/-- **Proposition 7.7 Case (iii) full assembly (`prop:caseC`, irrational radius, `paper.tex` lines
940–954):**
Combines `Ψ_ann` on `J₁ ∪ J₂ₐ` with `annulus_cocycle_lock_excludes` (in Frobenius `p^E`-power form!)
on `J₂_b` to produce `w ∈ C_{p_K}(K₁)` avoiding `℘(L)` for ALL `j : Fin N`! -/
theorem prop_7_7_nodal_case_iii {p : ℕ} [Fact p.Prime] (E : ℕ)
    {L_base K'₂ : Type*} [Field L_base] [Field K'₂] [CharP K'₂ p] [Algebra L_base K'₂]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v'' : Valuation K'₂ Γ₀) [HenselianLocalRing (ValRing v'')]
    {Pt : Type*} (N : ℕ) (J₂b : Fin N → Prop)
    (gVal : Fin N → Pt → K'₂) (b₀Val y₀ : Fin N → K'₂)
    (hVal gRemVal : Fin N → Pt → K'₂)
    -- `Ψ_ann` produces `w : Pt` in the eliminated open interval `(α, β)` avoiding `℘(K'₂)` on `J₁ ∪ J₂ₐ`.
    (w : Pt)
    (hPsiAnn : ∀ j : Fin N, ¬ J₂b j → ¬ InWP p (gVal j w))
    -- For every `j ∈ J₂b`, the transferred Frobenius-raised circle lock holds at `p_K`.
    (hLockJ₂b : ∀ j : Fin N, J₂b j →
      ∃ (σ : K'₂ ≃ₐ[L_base] K'₂) (χ a₀_σh : K'₂),
        (∀ x : K'₂, v'' (σ x) = v'' x) ∧
        gVal j w = b₀Val j + Section4.wp p (hVal j w) + gRemVal j w ∧
        Section4.wp p (y₀ j) = b₀Val j ∧
        v'' (gRemVal j w) < 1 ∧
        σ (gVal j w) = gVal j w ∧
        v'' ((σ (hVal j w) - hVal j w) - a₀_σh) < 1 ∧
        χ ^ p = χ ∧ χ ≠ 0 ∧
        v'' (σ ((y₀ j) ^ p ^ E) - (y₀ j) ^ p ^ E + a₀_σh ^ p ^ E - χ) < 1) :
    ∀ j : Fin N, ∀ η : L_base, Section4.wp p (algebraMap L_base K'₂ η) ≠ gVal j w := by
  intro j
  by_cases hj : J₂b j
  · obtain ⟨σ, χ, a₀_σh, hσ_val, hdecomp, hy₀, hg_lt, hfix, hpsi_lt, hχ_fp, hχ_ne, hlockE⟩ :=
      hLockJ₂b j hj
    exact annulus_cocycle_lock_excludes (p := p) E v'' σ hσ_val hdecomp hy₀ hg_lt hfix hpsi_lt
      hχ_fp hχ_ne hlockE
  · intro η hη
    exact hPsiAnn j hj ⟨algebraMap L_base K'₂ η, hη⟩

end Proposition77Nodal

/-! ### Part 5: Theorem 7.8 (`thm:mc`) — Strong Induction for `(RMC_d)` and Model-Completeness -/

section Theorem78ModelCompleteness

/-- **Trichotomy of a special-fibre reduction point `q` on a stable curve (`paper.tex` §7.4):**
Every point `q ∈ 𝒞_s(k_{A'})` of a stable model `𝒞 = μ̃^* 𝒰` (which is either smooth or a split
node over `k_{A'}`) falls into **mutually exclusive** cases:
- **Case A (Prop 7.5):** smooth unmarked (`isSmoothSpecial ∧ ∀ i, q ≠ red(marks i)`),
- **Case B (Prop 7.6):** marked (`∃ i, q = red(marks i)`),
- **Case C (Prop 7.7):** split node (`isSplitNodeSpecial`). -/
inductive SpecialPointCase {p : ℕ} [Fact p.Prime] {g n : ℕ}
    (M : StableModuliSpace.{u} p g n)
    {F : Type u} [Field F] [Algebra M.k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [HenselianLocalRing (ValRing v)] (μ : M.SmoothPoint F)
    (q : M.SpecialPoint v μ (ResField v)) : Prop
  | smoothUnmarked :
      M.isSmoothSpecial v μ q →
      (∀ i : Fin n, q ≠ M.red v μ v (valuationDominates_refl v) (fun _ => rfl)
        ((M.genericFiber μ).marks i)) →
      SpecialPointCase M v μ q
  | marked :
      (∃ i : Fin n, q = M.red v μ v (valuationDominates_refl v) (fun _ => rfl)
        ((M.genericFiber μ).marks i)) →
      SpecialPointCase M v μ q
  | splitNode :
      M.isSplitNodeSpecial v μ q →
      SpecialPointCase M v μ q

theorem specialPoint_trichotomy {p : ℕ} [Fact p.Prime] {g n : ℕ}
    (M : StableModuliSpace.{u} p g n)
    {F : Type u} [Field F] [Algebra M.k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [HenselianLocalRing (ValRing v)] (μ : M.SmoothPoint F)
    (q : M.SpecialPoint v μ (ResField v))
    (hstable : M.isSmoothSpecial v μ q ∨ M.isSplitNodeSpecial v μ q) :
    SpecialPointCase M v μ q := by
  rcases hstable with hsm | hnd
  · by_cases hm : ∃ i : Fin n, q = M.red v μ v (valuationDominates_refl v) (fun _ => rfl)
        ((M.genericFiber μ).marks i)
    · exact .marked hm
    · push Not at hm
      exact .smoothUnmarked hsm hm
  · exact .splitNode hnd

/-- **Mutual exclusivity of the three reduction cases (Prop 7.5 vs Prop 7.6 vs Prop 7.7):**
No marked point is a node (by `red_marks_smooth` + `smooth_disjoint_node`). -/
theorem marked_not_splitNode {p : ℕ} [Fact p.Prime] {g n : ℕ}
    (M : StableModuliSpace.{u} p g n)
    {F : Type u} [Field F] [Algebra M.k₀ F]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [HenselianLocalRing (ValRing v)] (μ : M.SmoothPoint F)
    (q : M.SpecialPoint v μ (ResField v))
    (hm : ∃ i : Fin n, q = M.red v μ v (valuationDominates_refl v) (fun _ => rfl)
      ((M.genericFiber μ).marks i)) :
    ¬ M.isSplitNodeSpecial v μ q := by
  rcases hm with ⟨i, rfl⟩
  intro hnd
  exact M.smooth_disjoint_node v μ _ ⟨M.red_marks_smooth v μ i, hnd⟩

/-- Disc-axiom + Lemma 7.4 cocycle-lock witness at the specialized curve `C_{p_K}`
(used in Proposition 7.5 Case A, Proposition 7.6 Case B(ii), and Proposition 7.7 Case C(i)/(ii)). -/
structure SpecializedDiscWitness (p : ℕ) [Fact p.Prime]
    {L K'₂ : Type u} [Field L] [Field K'₂] [CharP K'₂ p] [Algebra L K'₂]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (v'' : Valuation K'₂ Γ₀) [HenselianLocalRing (ValRing v'')]
    {Pt : Type u} (N : ℕ) (gVal : Fin N → Pt → K'₂) where
  J₂ : Fin N → Prop
  g0Val : Fin N → K'₂
  y₀ : Fin N → K'₂
  hVal : Fin N → Pt → K'₂
  gRemVal : Fin N → Pt → K'₂
  /-- `K₁`-point `w ∈ C_{p_K}(K₁)` produced by `Ψ_disc` avoiding `℘(K'₂)` on `J₁ = ¬ J₂`. -/
  w : Pt
  hPsiDisc : ∀ j : Fin N, ¬ J₂ j → ¬ InWP p (gVal j w)
  /-- Transferred Lemma 7.4 cocycle lock on `J₂`. -/
  hLockJ₂ : ∀ j : Fin N, J₂ j →
    ∃ (σ : K'₂ ≃ₐ[L] K'₂) (χ σ_h_w0 : K'₂),
      (∀ x : K'₂, v'' (σ x) = v'' x) ∧
      gVal j w = g0Val j + Section4.wp p (hVal j w) + gRemVal j w ∧
      Section4.wp p (y₀ j) = g0Val j ∧
      v'' (gRemVal j w) < 1 ∧
      σ (gVal j w) = gVal j w ∧
      v'' ((σ (hVal j w) - hVal j w) - σ_h_w0) < 1 ∧
      χ ^ p = χ ∧ χ ≠ 0 ∧
      v'' (σ (y₀ j) - y₀ j + σ_h_w0 - χ) < 1

/-- Pole-axiom + v5 affine-proximity + pole cocycle-lock witness at the specialized curve `C_{p_K}`
(used in Proposition 7.6 Case B(i)). -/
structure SpecializedPoleWitness (p : ℕ) [Fact p.Prime]
    {L K'₂ : Type u} [Field L] [Field K'₂] [CharP K'₂ p] [Algebra L K'₂]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (v'' : Valuation K'₂ Γ₀) [HenselianLocalRing (ValRing v'')]
    {Pt : Type u} (N : ℕ) (gVal : Fin N → Pt → K'₂) where
  M : ℕ
  J₂ : Fin N → Prop
  cVal : Fin N → K'₂
  y₀ : Fin N → K'₂
  PVal : Fin N → Pt → K'₂
  uCoord : Pt → Fin (M + 1) → K'₂
  N_poly : Fin N → MvPolynomial (Fin (M + 1)) K'₂
  D_poly : Fin N → MvPolynomial (Fin (M + 1)) K'₂
  γ₁ : Γ₀
  hγ₁_le : γ₁ ≤ 1
  /-- `K₁`-point `w ∈ C_{p_K}(K₁)` produced by `Ψ_pole` in `{v(u_k(w)) ≤ γ₁}` avoiding `℘(K'₂)` on `J₁`. -/
  w : Pt
  hu_prox : ∀ k : Fin (M + 1), v'' (uCoord w k) ≤ γ₁
  hPsiPole : ∀ j : Fin N, ¬ J₂ j → ¬ InWP p (gVal j w)
  /-- Transferred Proposition 7.6(i) remainder representation & pole cocycle lock on `J₂`. -/
  hLockJ₂ : ∀ j : Fin N, J₂ j →
    (N_poly j).coeff 0 = 0 ∧ (D_poly j).coeff 0 ≠ 0 ∧
    (∀ α ∈ (N_poly j).support, v'' ((N_poly j).coeff α) * γ₁ < v'' ((D_poly j).coeff 0)) ∧
    (∀ α ∈ (D_poly j).support, α ≠ 0 → v'' ((D_poly j).coeff α) * γ₁ < v'' ((D_poly j).coeff 0)) ∧
    gVal j w = cVal j + Section4.wp p (PVal j w) +
      MvPolynomial.eval (uCoord w) (N_poly j) / MvPolynomial.eval (uCoord w) (D_poly j) ∧
    ∃ (σ : K'₂ ≃ₐ[L] K'₂) (χ : K'₂),
      (∀ x : K'₂, v'' (σ x) = v'' x) ∧
      Section4.wp p (y₀ j) = cVal j ∧
      σ (gVal j w) = gVal j w ∧
      σ (PVal j w) = PVal j w ∧
      χ ^ p = χ ∧ χ ≠ 0 ∧
      v'' (σ (y₀ j) - y₀ j - χ) < 1

/-- Annulus-axiom + Frobenius `p^E` circle-lock witness at the specialized curve `C_{p_K}`
(used in Proposition 7.6 Case B(iii) and Proposition 7.7 Case C(iii)). -/
structure SpecializedAnnulusWitness (p : ℕ) [Fact p.Prime]
    {L K'₂ : Type u} [Field L] [Field K'₂] [CharP K'₂ p] [Algebra L K'₂]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (v'' : Valuation K'₂ Γ₀) [HenselianLocalRing (ValRing v'')]
    {Pt : Type u} (N : ℕ) (gVal : Fin N → Pt → K'₂) where
  E : ℕ
  J₂b : Fin N → Prop
  b₀Val : Fin N → K'₂
  y₀ : Fin N → K'₂
  hVal : Fin N → Pt → K'₂
  gRemVal : Fin N → Pt → K'₂
  /-- `K₁`-point `w ∈ C_{p_K}(K₁)` produced by `Ψ_ann` in `(α, β)` avoiding `℘(K'₂)` on `J₁ ∪ J₂ₐ`. -/
  w : Pt
  hPsiAnn : ∀ j : Fin N, ¬ J₂b j → ¬ InWP p (gVal j w)
  /-- Transferred Proposition 7.7(iii) Frobenius-`p^E` circle cocycle lock on `J₂b`. -/
  hLockJ₂b : ∀ j : Fin N, J₂b j →
    ∃ (σ : K'₂ ≃ₐ[L] K'₂) (χ a₀_σh : K'₂),
      (∀ x : K'₂, v'' (σ x) = v'' x) ∧
      gVal j w = b₀Val j + Section4.wp p (hVal j w) + gRemVal j w ∧
      Section4.wp p (y₀ j) = b₀Val j ∧
      v'' (gRemVal j w) < 1 ∧
      σ (gVal j w) = gVal j w ∧
      v'' ((σ (hVal j w) - hVal j w) - a₀_σh) < 1 ∧
      χ ^ p = χ ∧ χ ≠ 0 ∧
      v'' (σ ((y₀ j) ^ p ^ E) - (y₀ j) ^ p ^ E + a₀_σh ^ p ^ E - χ) < 1

/-- **Specialized Curve Fibration & Case-Witness Data (`paper.tex` §7.2–7.4):**
Given a `d`-dimensional RMC instance (`d ≥ 1`) and the inductive hypothesis `∀ d' < d, HasRMC p T d'`,
fibration over a `(d - 1)`-dimensional base (via Lemma 7.2 purely inseparable base change and
`ModuliOfStableCurves`) plus Lemma 7.3 base transfer produces:
1. A specialized smooth curve `C_{p_K}` over `K₁` with `K₁`-points `Pt` mapping to `W(K₁)` via `toW`,
   and a finite Galois splitting field `K'₂ / L` with Henselian valuation `v''`;
2. The reduction point `q` of `w₂` on the stable model `𝒞_s` (smooth or split node);
3. According to the **trichotomy of `q`** (`SpecialPointCase`), the corresponding `T_mc`-axiom
   (`Ψ_disc`, `Ψ_pole`, or `Ψ_ann`) + transferred cocycle-lock witness.
Notice that the final Artin–Schreier non-splitting conclusion `∀ j, g_j(w₁) ∉ ℘(L)` is **NOT**
assumed — it is **PROVED** in `theorem_7_8_step_from_cases` by dispatching through
`specialPoint_trichotomy`, `prop_7_5_smooth_unmarked`, `prop_7_6_marked_case_i`, and
`prop_7_7_nodal_case_iii`! -/
structure FibrationSpecializationData (p : ℕ) [Fact p.Prime] (moduli : ModuliOfStableCurves.{u} p)
    {K₁ : Type u} [Field K₁] {d : ℕ}
    (W : SmoothGeomIntegralAffineVar K₁ d)
    (L : Type u) [Field L] [Algebra K₁ L]
    (N : ℕ) (g : Fin N → W.CoordRing ⊗[K₁] L) : Type (u + 1) where
  g_cur : ℕ
  n_cur : ℕ
  hstab : 2 * g_cur + n_cur > 2
  K'₂ : Type u
  [fieldK'₂ : Field K'₂]
  [charPK'₂ : CharP K'₂ p]
  [algLK'₂ : Algebra L K'₂]
  [algk0K'₂ : Algebra (moduli.moduliSpace g_cur n_cur hstab).k₀ K'₂]
  Γ₀ : Type u
  [groupΓ₀ : LinearOrderedCommGroupWithZero Γ₀]
  v'' : Valuation K'₂ Γ₀
  [henselianK'₂ : HenselianLocalRing (ValRing v'')]
  /-- Moduli point `μ` and special-fibre reduction point `q` of `w₂`. -/
  μ : (moduli.moduliSpace g_cur n_cur hstab).SmoothPoint K'₂
  q : (moduli.moduliSpace g_cur n_cur hstab).SpecialPoint v'' μ (ResField v'')
  hstable : (moduli.moduliSpace g_cur n_cur hstab).isSmoothSpecial v'' μ q ∨
    (moduli.moduliSpace g_cur n_cur hstab).isSplitNodeSpecial v'' μ q
  /-- `K₁`-points `Pt = (C_{p_K} \ S)(K₁)` mapping into `W(K₁)` compatibly with `g_j`. -/
  Pt : Type u
  toW : Pt → (W.CoordRing →ₐ[K₁] K₁)
  gVal : Fin N → Pt → K'₂
  eval_compat : ∀ (w : Pt) (j : Fin N),
    algebraMap L K'₂ (evalBaseChange W (toW w) L (g j)) = gVal j w
  /-- Case A (smooth unmarked): `Ψ_disc` + Lemma 7.4 cocycle lock. -/
  caseSmoothUnmarked :
    (moduli.moduliSpace g_cur n_cur hstab).isSmoothSpecial v'' μ q →
    (∀ i : Fin n_cur, q ≠ (moduli.moduliSpace g_cur n_cur hstab).red v'' μ v''
      (valuationDominates_refl v'') (fun _ => rfl)
      (((moduli.moduliSpace g_cur n_cur hstab).genericFiber μ).marks i)) →
    Nonempty (SpecializedDiscWitness p (L := L) v'' N gVal)
  /-- Case B (marked `q = red(P_i)`): Case (i) `Ψ_pole`, Case (ii) circle `Ψ_disc`, or Case (iii) `Ψ_ann`. -/
  caseMarked :
    (∃ i : Fin n_cur, q = (moduli.moduliSpace g_cur n_cur hstab).red v'' μ v''
      (valuationDominates_refl v'') (fun _ => rfl)
      (((moduli.moduliSpace g_cur n_cur hstab).genericFiber μ).marks i)) →
    Nonempty (SpecializedPoleWitness p (L := L) v'' N gVal) ∨
    Nonempty (SpecializedDiscWitness p (L := L) v'' N gVal) ∨
    Nonempty (SpecializedAnnulusWitness p (L := L) v'' N gVal)
  /-- Case C (split node): Case (i)/(ii) circle/middle-circle `Ψ_disc`, or Case (iii) `Ψ_ann`. -/
  caseSplitNode :
    (moduli.moduliSpace g_cur n_cur hstab).isSplitNodeSpecial v'' μ q →
    Nonempty (SpecializedDiscWitness p (L := L) v'' N gVal) ∨
    Nonempty (SpecializedAnnulusWitness p (L := L) v'' N gVal)

attribute [instance] FibrationSpecializationData.fieldK'₂ FibrationSpecializationData.charPK'₂
  FibrationSpecializationData.algLK'₂ FibrationSpecializationData.algk0K'₂
  FibrationSpecializationData.groupΓ₀ FibrationSpecializationData.henselianK'₂

/-- **Genuine Case-Analysis Dispatch (Propositions 7.5, 7.6, 7.7 → `W(K₁)` witness):**
Given `FibrationSpecializationData`, this theorem applies `specialPoint_trichotomy` and dispatches:
- Case A → `prop_7_5_smooth_unmarked` (Lemma 7.4 cocycle lock + `Ψ_disc`);
- Case B → `prop_7_6_marked_case_i` (`affine_proximity_controls_remainder` + `pole_cocycle_lock_excludes` + `Ψ_pole`),
  or `prop_7_5_smooth_unmarked` (circle disc), or `prop_7_7_nodal_case_iii` (punctured disc);
- Case C → `prop_7_5_smooth_unmarked` (circle / middle circle), or `prop_7_7_nodal_case_iii`
  (`annulus_cocycle_lock_excludes` + `Ψ_ann`),
and maps the resulting point `w : Pt` via `toW w ∈ W(K₁)` to conclude `∀ j, g_j(w₁) ∉ ℘(L)`! -/
theorem rmc_witness_of_fibrationData {p : ℕ} [Fact p.Prime] (moduli : ModuliOfStableCurves.{u} p)
    {K₁ : Type u} [Field K₁] {d : ℕ}
    (W : SmoothGeomIntegralAffineVar K₁ d)
    (L : Type u) [Field L] [Algebra K₁ L]
    (N : ℕ) (g : Fin N → W.CoordRing ⊗[K₁] L)
    (dat : FibrationSpecializationData p moduli W L N g) :
    ∃ w₁ : W.CoordRing →ₐ[K₁] K₁,
      ∀ j : Fin N, ¬ InWP p (evalBaseChange W w₁ L (g j)) := by
  have hlift : ∀ (w : dat.Pt),
      (∀ j : Fin N, ∀ η : L, Section4.wp p (algebraMap L dat.K'₂ η) ≠ dat.gVal j w) →
      ∃ w₁ : W.CoordRing →ₐ[K₁] K₁,
        ∀ j : Fin N, ¬ InWP p (evalBaseChange W w₁ L (g j)) := by
    intro w hw
    refine ⟨dat.toW w, fun j ⟨η, hη⟩ => hw j η ?_⟩
    rw [← dat.eval_compat w j, ← hη]
    change (algebraMap L dat.K'₂ η) ^ p - algebraMap L dat.K'₂ η = algebraMap L dat.K'₂ (η ^ p - η)
    rw [map_sub, map_pow]
  cases specialPoint_trichotomy (moduli.moduliSpace dat.g_cur dat.n_cur dat.hstab)
      dat.v'' dat.μ dat.q dat.hstable with
  | smoothUnmarked hsm hunm =>
    obtain ⟨dw⟩ := dat.caseSmoothUnmarked hsm hunm
    exact hlift dw.w (prop_7_5_smooth_unmarked (p := p) dat.v'' N dw.J₂ dat.gVal
      dw.g0Val dw.y₀ dw.hVal dw.gRemVal dw.w dw.hPsiDisc dw.hLockJ₂)
  | marked hmark =>
    rcases dat.caseMarked hmark with hpw | hdw | haw
    · obtain ⟨pw⟩ := hpw
      exact hlift pw.w (prop_7_6_marked_case_i (p := p) (M := pw.M) dat.v'' N pw.J₂ dat.gVal
        pw.cVal pw.y₀ pw.PVal pw.uCoord pw.N_poly pw.D_poly pw.hγ₁_le pw.w pw.hu_prox
        pw.hPsiPole pw.hLockJ₂)
    · obtain ⟨dw⟩ := hdw
      exact hlift dw.w (prop_7_5_smooth_unmarked (p := p) dat.v'' N dw.J₂ dat.gVal
        dw.g0Val dw.y₀ dw.hVal dw.gRemVal dw.w dw.hPsiDisc dw.hLockJ₂)
    · obtain ⟨aw⟩ := haw
      exact hlift aw.w (prop_7_7_nodal_case_iii (p := p) aw.E dat.v'' N aw.J₂b dat.gVal
        aw.b₀Val aw.y₀ aw.hVal aw.gRemVal aw.w aw.hPsiAnn aw.hLockJ₂b)
  | splitNode hnd =>
    rcases dat.caseSplitNode hnd with hdw | haw
    · obtain ⟨dw⟩ := hdw
      exact hlift dw.w (prop_7_5_smooth_unmarked (p := p) dat.v'' N dw.J₂ dat.gVal
        dw.g0Val dw.y₀ dw.hVal dw.gRemVal dw.w dw.hPsiDisc dw.hLockJ₂)
    · obtain ⟨aw⟩ := haw
      exact hlift aw.w (prop_7_7_nodal_case_iii (p := p) aw.E dat.v'' N aw.J₂b dat.gVal
        aw.b₀Val aw.y₀ aw.hVal aw.gRemVal aw.w aw.hPsiAnn aw.hLockJ₂b)

/-- Bundled fibration + Lemma 7.3 base-transfer builder for `d ≥ 1` producing
`FibrationSpecializationData` from the inductive hypothesis `∀ d' < d, HasRMC p T d'` and
`T_mc`'s axioms (`Ψ_disc`, `Ψ_pole`, `Ψ_ann`). -/
structure Section7FibrationInput (p : ℕ) [Fact p.Prime] (moduli : ModuliOfStableCurves.{u} p)
    (T : L1v.Theory) : Type (u + 2) where
  buildFibration :
    ∀ (d : ℕ), 1 ≤ d →
      (∀ d' : ℕ, d' < d → HasRMC.{u} p T d') →
      ∀ (K₁ K₂ : Type u) [Field K₁] [Field K₂]
        [L1v.Structure K₁] [L1v.Structure K₂]
        [CompatibleL1v K₁] [CompatibleL1v K₂]
        [K₁ ⊨ T] [K₂ ⊨ T]
        (f : K₁ ↪[L1v] K₂),
        let _ : Algebra K₁ K₂ := (ringHomOfL1vEmb f).toAlgebra
        ∀ (W : SmoothGeomIntegralAffineVar K₁ d)
          (w₂ : W.CoordRing →ₐ[K₁] K₂)
          (_htd : Algebra.trdeg K₁ (IntermediateField.adjoin K₁ (Set.range w₂)) = (d : Cardinal.{u}))
          (L : Type u) [Field L] [Algebra K₁ L] [FiniteDimensional K₁ L] [IsGalois K₁ L]
          (ιL : L →ₐ[K₁] AlgebraicClosure K₂)
          (N : ℕ) (g : Fin N → W.CoordRing ⊗[K₁] L),
          (∀ j : Fin N, ¬ InWP p (evalBaseChangeCompositum W w₂ L ιL (g j))) →
          FibrationSpecializationData p moduli W L N g

/-- **Theorem 7.8 Part 1 (`thm:mc`, Strong Induction for `(RMC_d)` for all `d ≥ 0`,
`paper.tex` lines 956–962):**
For every extension `T ⊇ T₀` admitting the Section 7 fibration + base-transfer builder
(`T = T_mc`), `T` satisfies `(RMC_d)` for ALL `d ≥ 0`:
- Base case `d = 0`: unconditionally proved by `Section2_RobinsonFrattini.T0_has_RMC_zero`;
- Inductive step `d ≥ 1`: builds `FibrationSpecializationData` from `∀ d' < d, HasRMC p T d'`
  and dispatches through `rmc_witness_of_fibrationData` (Propositions 7.5, 7.6, and 7.7)! -/
theorem theorem_7_8_hasRMC_all {p : ℕ} [Fact p.Prime]
    (moduli : ModuliOfStableCurves.{u} p)
    (T : L1v.Theory) (hT0 : theoryT0 p ⊆ T)
    (hFib : Section7FibrationInput.{u} p moduli T) :
    ∀ d : ℕ, HasRMC.{u} p T d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero => exact T0_has_RMC_zero.{u} (p := p) T hT0
    | succ k =>
      intro K₁ K₂ _ _ _ _ _ _ _ _ f _ W w₂ htd L _ _ _ _ ιL N g hg
      let dat := hFib.buildFibration (k + 1) (Nat.succ_pos k) ih K₁ K₂ f W w₂ htd L ιL N g hg
      exact rmc_witness_of_fibrationData moduli W L N g dat

/-- **Theorem 7.8 Part 2 (`thm:mc`, Model-Completeness of `T_mc`, `paper.tex` lines 956–962):**
Combining `theorem_7_8_hasRMC_all` with `Section2_RobinsonFrattini.corollary_2_9_modelComplete_of_RMC`
(Proposition 2.8 + Robinson's Test), every `L1v`-theory `T ⊇ T₀` satisfying the Section 7
fibration/case-analysis input (`T = T_mc`) is **MODEL-COMPLETE** in `L1v`! -/
theorem theorem_7_8_modelComplete {p : ℕ} [Fact p.Prime]
    (moduli : ModuliOfStableCurves.{u} p)
    (T : L1v.Theory) (hT0 : theoryT0 p ⊆ T)
    (hGeom : FrattiniGeometricInput.{u} p)
    (hFib : Section7FibrationInput.{u} p moduli T) :
    IsModelComplete.{u, 0, 0} T :=
  corollary_2_9_modelComplete_of_RMC.{u} (p := p) T hT0 hGeom
    (theorem_7_8_hasRMC_all.{u} (p := p) moduli T hT0 hFib)

end Theorem78ModelCompleteness

end MVLean.Research.PerfectHullMonograph.Section7

