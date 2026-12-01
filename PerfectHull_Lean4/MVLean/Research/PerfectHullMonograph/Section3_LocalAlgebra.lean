/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.PerfectHullMonograph.ExternalLiterature
import MVLean.Algebra.ValuedFields.Basic
import MVLean.Algebra.ValuedFields.Henselian
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Domain
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Section 3: Stable Models, Degree Reduction, Finite Windows, and Universal `ACVF_{p,p}` Transfer

This module formalizes Section 3.4–3.5 of *"Artin–Schreier non-covering in families and the model
theory of the perfect hull of `𝔽_p((t))`"* (`paper.tex`, v5), directly in Lean 4.36.0 + Mathlib4
with **zero `sorry`** and **zero custom global `axiom`s**.

## Main Results

* **Fundamental Inequality & Gauss Valuation (`finrank_resField_le_finrank`,
  `gauss_val_of_transcendental_res`)**:
  - Direct arbitrary-rank proof of the residue-degree fundamental inequality
    `[ResField v : ResField (v|_F)] ≤ [E : F]` for any finite field extension `E / F`.
  - Direct proof that if `v(h) = 1` and `h̃ = res(h)` is transcendental over `k_L`, then
    `v|_{L(h)}` is the Gauss valuation, `h` is transcendental over `L`, and
    `ResField(v|_{L(h)}) ⊆ k_L(h̃)`.
* **Lemma 3.6 (`lem:degred`, `lemma_3_6_deg_reduction_base`, `lemma_3_6_deg_reduction`)**:
  - For any `h ∈ K_Cˣ` with `v_η(h) = 1` (additively `0`) and reduction `h̃ ∈ ResField v_η`,
    `deg(h̃) ≤ deg(h)` (proved completely unconditionally in Lean 4!).
* **Laurent Polynomial Degree (`laurentPoly_natAbs_le_funcDeg`)**:
  - Direct proof via Mathlib's `RatFunc.finrank_eq_max_natDegree` that a nonzero Laurent polynomial
    `∑_{n ∈ I} c_n T^n ∈ RatFunc k` with extreme exponents `a ≤ b` satisfies
    `max(|a|, |b|) ≤ max(b, 0) - min(a, 0) ≤ deg(f)`.
* **Lemma 3.7 (`lem:window`)**:
  - Part (1) (`lemma_3_7_window_disc`): Open residue disc window `0 ≤ n ≤ N`, attaining
    `v_D(h) = max_{0 ≤ n ≤ N} v([Z^n] h)` (additively `min_{0 ≤ n ≤ N}`).
  - Part (2) (`lemma_3_7_window_annulus`): Open annulus window `|n| ≤ N` for **every** real
    `γ ∈ (0, -log(v π_q))`, proving attainment (using `h ≠ 0`) and `|n| ≤ N` for **both**
    rational `γ ∈ ℚ Γ_L` (via Lemma 3.6 + Laurent polynomial degree) **and** irrational
    `γ ∉ ℚ Γ_L` (via pairwise distinctness + uniform tail bound on `[γ/2, (γ + lam)/2]` +
    persistence of the unique minimum at a nearby rational radius `γ' = q * lam ∈ (0, lam) ∩ ℚ Γ_L`).
* **Definition 3.8 (`def:window`)**:
  - Algebraic windowed valuations `windowedDiscVal`, `windowedAnnulusVal` (arbitrary rank `Γ₀`),
    additive rank-1 forms `windowedDiscValAdd`, `windowedAnnulusValAdd`, chart-evaluated form
    `windowedAnnulusValOfChart`, and coincidence with the true Gauss valuations in rank 1
    (`windowedDiscVal_eq_v_eta`, `windowedAnnulusValAdd_eq_min`).
* **Proposition 3.9 (`prop:transfer`)**:
  - Unique `p^E`-th root `invFrobPow` in any perfect field of characteristic `p`, commuting with
    ring homomorphisms, yielding `coeffVal = invFrobPow p E (Ã_{k,n}(P) / τ(P)^{m₀ p^E})`
    for both `m₀ = 0` (Proposition 3.4) and `m₀ = 1` (v5 Remark 3.5).
  - Chevalley valuation extension (`exists_lvalPureEmbedding_acvf`) embedding every valued field
    `(F, v)` of characteristic `p` (arbitrary rank, nontrivial or trivial) into an `ACVFModel p`.
  - Universal `ℒ_val`-transfer (`prop_3_9_universal_transfer`) and full coefficient-function
    transfer (`prop_3_9_transfer_with_coeffs`) from complete rank-1 `ACVF_{p,p}` to **every**
    perfect Henselian valued field of characteristic `p`.
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph

open MVLean.Algebra.ValuedFields Polynomial FirstOrder
open scoped NNReal

universe u v w

/-! ### Part 1: Fundamental Inequality, Gauss Valuation, and Lemma 3.6 (`lem:degred`) -/

section FundamentalInequality

variable {F : Type u} [Field F] {E : Type u} [Field E] [Algebra F E]
variable {Γ₀ : Type w} [LinearOrderedCommGroupWithZero Γ₀]
variable (vF : Valuation F Γ₀) (vE : Valuation E Γ₀)
variable (hext : ∀ a : F, vE (algebraMap F E a) = vF a)

/-- Lifting a `ResField vF`-linearly independent family in `ResField vE` to elements of
`ValRing vE ⊆ E` yields an `F`-linearly independent family in `E`. -/
theorem linearIndependent_lift_of_res {ι : Type*}
    {b : ι → ResField vE} {a : ι → ValRing vE}
    (ha : ∀ i, resMap vE (a i) = b i)
    (hb : letI := resFieldAlgebraOfExtends vF vE hext
      LinearIndependent (ResField vF) b) :
    LinearIndependent F (fun i => (a i : E)) := by
  classical
  let _ : Algebra (ResField vF) (ResField vE) := resFieldAlgebraOfExtends vF vE hext
  rw [linearIndependent_iff'] at hb ⊢
  intro s c hc
  by_contra hne
  push Not at hne
  let s₀ : Finset ι := s.filter (fun i => c i ≠ 0)
  have hs₀ : s₀.Nonempty := by
    obtain ⟨i, his, hci⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨his, hci⟩⟩
  obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image s₀ (fun i => vF (c i)) hs₀
  have hj_s : j ∈ s := (Finset.mem_filter.mp hj_mem).1
  have hcj_ne : c j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
  have hvcj_pos : 0 < vF (c j) := zero_lt_iff.mpr (vF.ne_zero_iff.mpr hcj_ne)
  have hd_mem : ∀ i ∈ s, c i / c j ∈ ValRing vF := by
    intro i hi
    change vF (c i / c j) ≤ 1
    rw [map_div₀, div_le_one₀ hvcj_pos]
    by_cases hci : c i = 0
    · rw [hci, map_zero]; exact zero_le
    · exact hj_max i (Finset.mem_filter.mpr ⟨hi, hci⟩)
  let dVal : ι → ValRing vF := fun i =>
    if hi : i ∈ s then ⟨c i / c j, hd_mem i hi⟩ else 0
  have hsum_val : ∑ i ∈ s, valRingMapOfExtends vF vE hext (dVal i) * a i = 0 := by
    apply Subtype.ext
    push_cast
    have hEq : (∑ i ∈ s, ((valRingMapOfExtends vF vE hext (dVal i) : ValRing vE) : E) * (a i : E)) =
        (algebraMap F E (c j))⁻¹ * (∑ i ∈ s, c i • (a i : E)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hd_i : ((valRingMapOfExtends vF vE hext (dVal i) : ValRing vE) : E) =
          algebraMap F E (c i / c j) := by
        simp [dVal, hi, valRingMapOfExtends]
      rw [hd_i, Algebra.smul_def, map_div₀, div_eq_inv_mul, mul_assoc]
    rw [hEq, hc, mul_zero]
  have hsum_res : ∑ i ∈ s, (resMap vF (dVal i)) • b i = 0 := by
    have h0 := congrArg (resMap vE) hsum_val
    rw [map_zero, map_sum] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ha i, Algebra.smul_def]
    congr 1
  have hdj_zero : resMap vF (dVal j) = 0 := hb s (fun i => resMap vF (dVal i)) hsum_res j hj_s
  have hdj_one : dVal j = 1 := by
    apply Subtype.ext
    simp [dVal, hj_s, div_self hcj_ne]
  rw [hdj_one, map_one] at hdj_zero
  exact one_ne_zero hdj_zero

/-- **Fundamental Inequality (rank form)**: For any valuation `vE` extending `vF` on a field
extension `E / F`, `Module.rank (ResField vF) (ResField vE) ≤ Module.rank F E`. -/
theorem rank_resField_le_rank :
    letI := resFieldAlgebraOfExtends vF vE hext
    Module.rank (ResField vF) (ResField vE) ≤ Module.rank F E := by
  let _ : Algebra (ResField vF) (ResField vE) := resFieldAlgebraOfExtends vF vE hext
  let B := Module.Basis.ofVectorSpace (ResField vF) (ResField vE)
  have hlift : ∀ i, ∃ a : ValRing vE, resMap vE a = B i :=
    fun i => resMap_surjective vE (B i)
  choose a ha using hlift
  have hli : LinearIndependent F (fun i => (a i : E)) :=
    linearIndependent_lift_of_res vF vE hext ha B.linearIndependent
  have hcard := hli.cardinal_lift_le_rank
  have hB : Cardinal.mk (Module.Basis.ofVectorSpaceIndex (ResField vF) (ResField vE)) =
      Module.rank (ResField vF) (ResField vE) := by
    simpa [B] using B.mk_eq_rank''
  simpa [hB] using hcard

/-- **Fundamental Inequality (finite-dimensional form)**: If `E / F` is a finite field extension
and `vE` extends `vF`, then `ResField vE` is finite-dimensional over `ResField vF` and
`[ResField vE : ResField vF] ≤ [E : F]`. -/
theorem finrank_resField_le_finrank [Module.Finite F E] :
    letI := resFieldAlgebraOfExtends vF vE hext
    Module.Finite (ResField vF) (ResField vE) ∧
      Module.finrank (ResField vF) (ResField vE) ≤ Module.finrank F E := by
  let _ : Algebra (ResField vF) (ResField vE) := resFieldAlgebraOfExtends vF vE hext
  have hrank : Module.rank (ResField vF) (ResField vE) ≤ Module.rank F E :=
    rank_resField_le_rank vF vE hext
  have hlt : Module.rank (ResField vF) (ResField vE) < Cardinal.aleph0 :=
    lt_of_le_of_lt hrank (Module.rank_lt_aleph0 F E)
  have hfin : Module.Finite (ResField vF) (ResField vE) :=
    Module.finite_of_rank_eq_nat (Cardinal.lt_aleph0.mp hlt).choose_spec
  refine ⟨hfin, ?_⟩
  have h1 : (Module.finrank (ResField vF) (ResField vE) : Cardinal) =
      Module.rank (ResField vF) (ResField vE) := Module.finrank_eq_rank _ _
  have h2 : (Module.finrank F E : Cardinal) = Module.rank F E := Module.finrank_eq_rank F E
  exact Nat.cast_le.mp (by rw [h1, h2]; exact hrank)

end FundamentalInequality

section GaussValuationAndDegRed

variable {L : Type u} [Field L] {K_C : Type u} [Field K_C] [Algebra L K_C]
variable {Γ₀ : Type w} [LinearOrderedCommGroupWithZero Γ₀]
variable (vL : Valuation L Γ₀) (v : Valuation K_C Γ₀)
variable (hext : ∀ a : L, v (algebraMap L K_C a) = vL a)

/-- Helper: If `h ∈ ValRing v` has residue `h̃` transcendental over `ResField vL`, then for every
polynomial `P ∈ L[X]`, `v (aeval h P) = P.support.sup (fun i => vL (P.coeff i))` (the Gauss
valuation on `L[h]`). -/
theorem gauss_val_of_transcendental_res {h : K_C} (vh : v h = 1)
    (htrans : letI := resFieldAlgebraOfExtends vL v hext
      ¬ IsAlgebraic (ResField vL) (resMap v ⟨h, vh.le⟩))
    (P : Polynomial L) :
    v (Polynomial.aeval h P) = P.support.sup (fun i => vL (P.coeff i)) := by
  let _ : Algebra (ResField vL) (ResField v) := resFieldAlgebraOfExtends vL v hext
  by_cases hP : P = 0
  · simp [hP]
    exact bot_eq_zero.symm
  have hsupp : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
  obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image P.support (fun i => vL (P.coeff i)) hsupp
  have hcj_ne : P.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj_mem
  have hvcj_pos : 0 < vL (P.coeff j) := zero_lt_iff.mpr (vL.ne_zero_iff.mpr hcj_ne)
  have hsup_eq : P.support.sup (fun i => vL (P.coeff i)) = vL (P.coeff j) := by
    apply le_antisymm
    · exact Finset.sup_le fun i hi => hj_max i hi
    · exact Finset.le_sup (f := fun i => vL (P.coeff i)) hj_mem
  rw [hsup_eq]
  have hcoeff_le : ∀ i : ℕ, P.coeff i / P.coeff j ∈ ValRing vL := by
    intro i
    change vL (P.coeff i / P.coeff j) ≤ 1
    rw [map_div₀, div_le_one₀ hvcj_pos]
    by_cases hi : i ∈ P.support
    · exact hj_max i hi
    · rw [Polynomial.notMem_support_iff.mp hi, map_zero]; exact zero_le
  let Qval : Polynomial (ValRing vL) :=
    ∑ i ∈ P.support, Polynomial.monomial i ⟨P.coeff i / P.coeff j, hcoeff_le i⟩
  have hQval_coeff : ∀ i, Qval.coeff i =
      if i ∈ P.support then ⟨P.coeff i / P.coeff j, hcoeff_le i⟩ else 0 := by
    intro i
    have hsum : Qval.coeff i = ∑ c ∈ P.support,
        (Polynomial.monomial c (⟨P.coeff c / P.coeff j, hcoeff_le c⟩ : ValRing vL)).coeff i :=
      map_sum (Polynomial.lcoeff (ValRing vL) i) _ P.support
    rw [hsum]
    by_cases hi : i ∈ P.support
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro c _ hci; simp [Polynomial.coeff_monomial, hci]
      · intro hni; exact absurd hi hni
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun c hc => ?_
      have hci : c ≠ i := fun h => hi (h ▸ hc)
      simp [Polynomial.coeff_monomial, hci]
  have hQval_eval : ((Polynomial.aeval (⟨h, vh.le⟩ : ValRing v)
        (Qval.map (valRingMapOfExtends vL v hext)) : ValRing v) : K_C) =
      (algebraMap L K_C (P.coeff j))⁻¹ * Polynomial.aeval h P := by
    have hmap : Qval.map (valRingMapOfExtends vL v hext) =
        ∑ i ∈ P.support, Polynomial.monomial i
          (valRingMapOfExtends vL v hext ⟨P.coeff i / P.coeff j, hcoeff_le i⟩) := by
      simp only [Qval, Polynomial.map_sum, Polynomial.map_monomial]
    rw [hmap, map_sum]
    push_cast
    have hP_sum : Polynomial.aeval h P =
        ∑ i ∈ P.support, algebraMap L K_C (P.coeff i) * h ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      rfl
    rw [hP_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.aeval_monomial]
    change algebraMap L K_C (P.coeff i / P.coeff j) * h ^ i = _
    rw [map_div₀, div_eq_inv_mul, mul_assoc]
  let Qbar : Polynomial (ResField vL) := Qval.map (resMap vL)
  have hQbar_ne : Qbar ≠ 0 := by
    intro h0
    have hc : Qbar.coeff j = 0 := by rw [h0]; simp
    rw [Polynomial.coeff_map, hQval_coeff j] at hc
    simp only [hj_mem, ↓reduceIte] at hc
    have h1 : (⟨P.coeff j / P.coeff j, hcoeff_le j⟩ : ValRing vL) = 1 :=
      Subtype.ext (div_self hcj_ne)
    rw [h1, map_one] at hc
    exact one_ne_zero hc
  have hres_eq : resMap v (Polynomial.aeval (⟨h, vh.le⟩ : ValRing v)
        (Qval.map (valRingMapOfExtends vL v hext))) =
      Polynomial.aeval (resMap v ⟨h, vh.le⟩) Qbar := by
    have hmap1 : Qval.map (valRingMapOfExtends vL v hext) =
        ∑ i ∈ P.support, Polynomial.monomial i
          (valRingMapOfExtends vL v hext ⟨P.coeff i / P.coeff j, hcoeff_le i⟩) := by
      simp only [Qval, Polynomial.map_sum, Polynomial.map_monomial]
    have hmap2 : Qbar =
        ∑ i ∈ P.support, Polynomial.monomial i
          (resMap vL ⟨P.coeff i / P.coeff j, hcoeff_le i⟩) := by
      simp only [Qbar, Qval, Polynomial.map_sum, Polynomial.map_monomial]
    rw [hmap1, hmap2, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow]
    congr 1
  have hres_ne : resMap v (Polynomial.aeval (⟨h, vh.le⟩ : ValRing v)
        (Qval.map (valRingMapOfExtends vL v hext))) ≠ 0 := by
    rw [hres_eq]
    intro h0
    exact htrans ⟨Qbar, hQbar_ne, h0⟩
  have hval_one : v ((Polynomial.aeval (⟨h, vh.le⟩ : ValRing v)
      (Qval.map (valRingMapOfExtends vL v hext)) : ValRing v) : K_C) = 1 :=
    (resMap_ne_zero_iff v _).mp hres_ne
  rw [hQval_eval, map_mul, map_inv₀, hext] at hval_one
  have hvcj_ne : vL (P.coeff j) ≠ 0 := vL.ne_zero_iff.mpr hcj_ne
  calc
    v (Polynomial.aeval h P)
      = vL (P.coeff j) * ((vL (P.coeff j))⁻¹ * v (Polynomial.aeval h P)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hvcj_ne, one_mul]
    _ = vL (P.coeff j) * 1 := by rw [hval_one]
    _ = vL (P.coeff j) := mul_one _

/-- If `v h = 1` and `res(h)` is transcendental over `ResField vL`, then `h` is transcendental
over `L`. -/
theorem not_isAlgebraic_of_transcendental_res {h : K_C} (vh : v h = 1)
    (htrans : letI := resFieldAlgebraOfExtends vL v hext
      ¬ IsAlgebraic (ResField vL) (resMap v ⟨h, vh.le⟩)) :
    ¬ IsAlgebraic L h := by
  rintro ⟨P, hP_ne, hP_eval⟩
  have hgauss := gauss_val_of_transcendental_res vL v hext vh htrans P
  rw [hP_eval, map_zero] at hgauss
  obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hP_ne
  have hle : vL (P.coeff j) ≤ 0 := by
    rw [hgauss]
    exact Finset.le_sup (f := fun i => vL (P.coeff i)) hj
  have hne : vL (P.coeff j) ≠ 0 := vL.ne_zero_iff.mpr (Polynomial.mem_support_iff.mp hj)
  exact hne (le_zero_iff.mp hle)

/-- Core finiteness & degree inequality for `k_L(h̃) ⊆ ResField v` when `h̃` is transcendental over
`k_L`: `ResField v` is finite over `k_L(h̃)` and `[ResField v : k_L(h̃)] ≤ [K_C : L(h)]`. -/
theorem resField_adjoin_finite_and_le
    {h : K_C} (vh : v h = 1)
    (htr_L : letI := resFieldAlgebraOfExtends vL v hext
      ¬ IsAlgebraic (ResField vL) (resMap v ⟨h, vh.le⟩))
    (hfin : Module.Finite (IntermediateField.adjoin L ({h} : Set K_C)) K_C) :
    letI := resFieldAlgebraOfExtends vL v hext
    let K_htilde := IntermediateField.adjoin (ResField vL) ({resMap v ⟨h, vh.le⟩} : Set (ResField v))
    Module.Finite K_htilde (ResField v) ∧
      Module.finrank K_htilde (ResField v) ≤
        Module.finrank (IntermediateField.adjoin L ({h} : Set K_C)) K_C := by
  let _ : Algebra (ResField vL) (ResField v) := resFieldAlgebraOfExtends vL v hext
  let Lh : IntermediateField L K_C := IntermediateField.adjoin L ({h} : Set K_C)
  let vLh : Valuation Lh Γ₀ := v.comap Lh.subtype
  have hext_Lh : ∀ x : Lh, v (algebraMap Lh K_C x) = vLh x := fun _ => rfl
  let _ : Algebra (ResField vLh) (ResField v) := resFieldAlgebraOfExtends vLh v hext_Lh
  have hfund := finrank_resField_le_finrank vLh v hext_Lh
  have _ : Module.Finite (ResField vLh) (ResField v) := hfund.1
  let K_htilde : IntermediateField (ResField vL) (ResField v) :=
    IntermediateField.adjoin (ResField vL) ({resMap v ⟨h, vh.le⟩} : Set (ResField v))
  have himg_le : ∀ r : ResField vLh,
      algebraMap (ResField vLh) (ResField v) r ∈ K_htilde := by
    intro r
    obtain ⟨⟨x, hx_val⟩, rfl⟩ := resMap_surjective vLh r
    have hmap_eq : algebraMap (ResField vLh) (ResField v) (resMap vLh ⟨x, hx_val⟩) =
        resMap v ⟨x.1, hx_val⟩ := by
      let _ : IsLocalHom (valRingMapOfExtends vLh v hext_Lh) :=
        isLocalHom_valRingMapOfExtends vLh v hext_Lh
      exact IsLocalRing.ResidueField.map_residue (valRingMapOfExtends vLh v hext_Lh) ⟨x, hx_val⟩
    rw [hmap_eq]
    obtain ⟨P, Q, hx_eq⟩ := (IntermediateField.mem_adjoin_simple_iff L x.1).mp x.2
    by_cases hQ0 : Polynomial.aeval h Q = 0
    · have hx0 : x.1 = 0 := by rw [hx_eq, hQ0, div_zero]
      have hval0 : (⟨x.1, hx_val⟩ : ValRing v) = 0 := Subtype.ext hx0
      rw [hval0, map_zero]
      exact K_htilde.zero_mem
    have hQ_ne : Q ≠ 0 := fun h0 => hQ0 (by simp [h0])
    have hQsupp : Q.support.Nonempty := Polynomial.support_nonempty.mpr hQ_ne
    obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image Q.support (fun i => vL (Q.coeff i)) hQsupp
    have hcj_ne : Q.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj_mem
    have hvcj_pos : 0 < vL (Q.coeff j) := zero_lt_iff.mpr (vL.ne_zero_iff.mpr hcj_ne)
    have hvQ : v (Polynomial.aeval h Q) = vL (Q.coeff j) := by
      rw [gauss_val_of_transcendental_res vL v hext vh htr_L Q]
      exact le_antisymm (Finset.sup_le fun i hi => hj_max i hi)
        (Finset.le_sup (f := fun i => vL (Q.coeff i)) hj_mem)
    have hvP_le : v (Polynomial.aeval h P) ≤ vL (Q.coeff j) := by
      have hvx : v (Polynomial.aeval h P / Polynomial.aeval h Q) ≤ 1 := by
        have hx_le : v x.1 ≤ 1 := hx_val
        rwa [hx_eq] at hx_le
      rw [map_div₀, hvQ, div_le_one₀ hvcj_pos] at hvx
      exact hvx
    have hPcoeff : ∀ i, P.coeff i / Q.coeff j ∈ ValRing vL := by
      intro i
      change vL (P.coeff i / Q.coeff j) ≤ 1
      rw [map_div₀, div_le_one₀ hvcj_pos]
      by_cases hi : i ∈ P.support
      · exact (Finset.le_sup (f := fun k => vL (P.coeff k)) hi).trans
          (by rw [← gauss_val_of_transcendental_res vL v hext vh htr_L P]; exact hvP_le)
      · rw [Polynomial.notMem_support_iff.mp hi, map_zero]; exact zero_le
    have hQcoeff : ∀ i, Q.coeff i / Q.coeff j ∈ ValRing vL := by
      intro i
      change vL (Q.coeff i / Q.coeff j) ≤ 1
      rw [map_div₀, div_le_one₀ hvcj_pos]
      by_cases hi : i ∈ Q.support
      · exact hj_max i hi
      · rw [Polynomial.notMem_support_iff.mp hi, map_zero]; exact zero_le
    let P1 : ValRing v := ⟨(algebraMap L K_C (Q.coeff j))⁻¹ * Polynomial.aeval h P, by
      change v ((algebraMap L K_C (Q.coeff j))⁻¹ * Polynomial.aeval h P) ≤ 1
      rw [map_mul, map_inv₀, hext, ← div_eq_inv_mul, div_le_one₀ hvcj_pos]
      exact hvP_le⟩
    let Q1 : ValRing v := ⟨(algebraMap L K_C (Q.coeff j))⁻¹ * Polynomial.aeval h Q, by
      change v ((algebraMap L K_C (Q.coeff j))⁻¹ * Polynomial.aeval h Q) ≤ 1
      rw [map_mul, map_inv₀, hext, hvQ, inv_mul_cancel₀ (ne_of_gt hvcj_pos)]⟩
    have hQ1_unit : v (Q1 : K_C) = 1 := by
      change v ((algebraMap L K_C (Q.coeff j))⁻¹ * Polynomial.aeval h Q) = 1
      rw [map_mul, map_inv₀, hext, hvQ, inv_mul_cancel₀ (ne_of_gt hvcj_pos)]
    have hQ1_res_ne : resMap v Q1 ≠ 0 := (resMap_ne_zero_iff v Q1).mpr hQ1_unit
    have hmul_eq : (⟨x.1, hx_val⟩ : ValRing v) * Q1 = P1 := by
      apply Subtype.ext
      change x.1 * ((algebraMap L K_C (Q.coeff j))⁻¹ * Polynomial.aeval h Q) =
        (algebraMap L K_C (Q.coeff j))⁻¹ * Polynomial.aeval h P
      rw [hx_eq]
      have hcjK : algebraMap L K_C (Q.coeff j) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap L K_C).injective).mpr hcj_ne
      field_simp [hQ0, hcjK]
    have hres_div : resMap v ⟨x.1, hx_val⟩ = resMap v P1 / resMap v Q1 := by
      rw [eq_div_iff hQ1_res_ne, ← map_mul, hmul_eq]
    rw [hres_div]
    have hpoly_mem : ∀ (R : Polynomial L) (hR : ∀ i, R.coeff i / Q.coeff j ∈ ValRing vL)
        (hval : (algebraMap L K_C (Q.coeff j))⁻¹ * Polynomial.aeval h R ∈ ValRing v),
        resMap v ⟨(algebraMap L K_C (Q.coeff j))⁻¹ * Polynomial.aeval h R, hval⟩ ∈ K_htilde := by
      intro R hR hval
      let Rval : ValRing v :=
        ∑ i ∈ R.support, valRingMapOfExtends vL v hext ⟨R.coeff i / Q.coeff j, hR i⟩ *
          (⟨h, vh.le⟩ : ValRing v) ^ i
      have hReq : (⟨(algebraMap L K_C (Q.coeff j))⁻¹ * Polynomial.aeval h R, hval⟩ : ValRing v) =
          Rval := by
        apply Subtype.ext
        simp only [Rval, valRingMapOfExtends, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        push_cast
        have hRsum : Polynomial.aeval h R = ∑ i ∈ R.support, algebraMap L K_C (R.coeff i) * h ^ i := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]; rfl
        rw [hRsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_div₀, div_eq_inv_mul, mul_assoc]
      rw [hReq, map_sum]
      refine K_htilde.sum_mem fun i _ => ?_
      rw [map_mul, map_pow]
      have hmem_h : resMap v ⟨h, vh.le⟩ ∈ K_htilde :=
        IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
      refine K_htilde.mul_mem ?_ (pow_mem hmem_h i)
      let _ : IsLocalHom (valRingMapOfExtends vL v hext) :=
        isLocalHom_valRingMapOfExtends vL v hext
      have hcomm : resMap v (valRingMapOfExtends vL v hext ⟨R.coeff i / Q.coeff j, hR i⟩) =
          algebraMap (ResField vL) (ResField v) (resMap vL ⟨R.coeff i / Q.coeff j, hR i⟩) :=
        (IsLocalRing.ResidueField.map_residue (valRingMapOfExtends vL v hext) _).symm
      rw [hcomm]
      exact K_htilde.algebraMap_mem _
    exact K_htilde.div_mem (hpoly_mem P hPcoeff _) (hpoly_mem Q hQcoeff _)
  let φ : ResField vLh →+* K_htilde :=
    (algebraMap (ResField vLh) (ResField v)).codRestrict K_htilde.toSubring himg_le
  let _ : Algebra (ResField vLh) K_htilde := φ.toAlgebra
  have _ : IsScalarTower (ResField vLh) K_htilde (ResField v) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfin_top : Module.Finite K_htilde (ResField v) :=
    Module.Finite.of_restrictScalars_finite (ResField vLh) K_htilde (ResField v)
  refine ⟨hfin_top, ?_⟩
  have hmul := Module.finrank_mul_finrank (ResField vLh) K_htilde (ResField v)
  have hpos : 0 < Module.finrank (ResField vLh) K_htilde := by
    have _ : Module.Finite (ResField vLh) K_htilde :=
      Module.Finite.of_injective
        (IsScalarTower.toAlgHom (ResField vLh) K_htilde (ResField v)).toLinearMap
        (algebraMap K_htilde (ResField v)).injective
    exact Module.finrank_pos
  have hle_fin : Module.finrank K_htilde (ResField v) ≤ Module.finrank (ResField vLh) (ResField v) := by
    calc
      Module.finrank K_htilde (ResField v)
        = 1 * Module.finrank K_htilde (ResField v) := (one_mul _).symm
      _ ≤ Module.finrank (ResField vLh) K_htilde * Module.finrank K_htilde (ResField v) :=
          Nat.mul_le_mul_right _ hpos
      _ = Module.finrank (ResField vLh) (ResField v) := hmul
  exact hle_fin.trans hfund.2

/-- **Lemma 3.6 (`lem:degred`, base residue field form)**: For `h ∈ K_Cˣ` with `v(h) = 1` and
reduction `h̃ = res(h) ∈ ResField v`, `funcDeg (ResField vL) h̃ ≤ funcDeg L h`. -/
theorem lemma_3_6_deg_reduction_base
    {h : K_C} (vh : v h = 1)
    (hfin : ¬ IsAlgebraic L h →
      Module.Finite (IntermediateField.adjoin L ({h} : Set K_C)) K_C) :
    letI := resFieldAlgebraOfExtends vL v hext
    funcDeg (ResField vL) (resMap v ⟨h, vh.le⟩) ≤ funcDeg L h := by
  let _ : Algebra (ResField vL) (ResField v) := resFieldAlgebraOfExtends vL v hext
  unfold funcDeg
  by_cases htr_L : IsAlgebraic (ResField vL) (resMap v ⟨h, vh.le⟩)
  · simp only [htr_L, ↓reduceIte]; exact Nat.zero_le _
  have htr_h : ¬ IsAlgebraic L h :=
    not_isAlgebraic_of_transcendental_res vL v hext vh htr_L
  simp only [htr_L, htr_h, ↓reduceIte]
  exact (resField_adjoin_finite_and_le vL v hext vh htr_L (hfin htr_h)).2

/-- Helper: Tower monotonicity `A ≤ B → [E : B] ≤ [E : A]` for intermediate fields with `[E : A]` finite. -/
theorem finrank_le_of_intermediate_le {K E : Type u} [Field K] [Field E] [Algebra K E]
    {A B : IntermediateField K E} (hAB : A ≤ B) [Module.Finite A E] :
    Module.finrank B E ≤ Module.finrank A E := by
  let Bb := Module.Basis.ofVectorSpace B E
  have hli : LinearIndependent A (fun i => Bb i) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hB : LinearIndependent B (fun j => Bb j) := Bb.linearIndependent
    rw [linearIndependent_iff'] at hB
    have hcB : ∑ j ∈ s, (⟨(c j : E), hAB (c j).2⟩ : B) • Bb j = 0 := hc
    have h0 : (⟨(c i : E), hAB (c i).2⟩ : B) = 0 := hB s (fun j => ⟨(c j : E), hAB (c j).2⟩) hcB i hi
    exact Subtype.ext (congrArg (fun z : B => (z : E)) h0)
  have hrank : Module.rank B E ≤ Module.rank A E := by
    have hcard := hli.cardinal_lift_le_rank
    have hBb : Cardinal.mk (Module.Basis.ofVectorSpaceIndex B E) = Module.rank B E := by
      simpa [Bb] using Bb.mk_eq_rank''
    simpa [hBb] using hcard
  have hlt : Module.rank B E < Cardinal.aleph0 := lt_of_le_of_lt hrank (Module.rank_lt_aleph0 A E)
  have _ : Module.Finite B E :=
    Module.finite_of_rank_eq_nat (Cardinal.lt_aleph0.mp hlt).choose_spec
  have h1 : (Module.finrank B E : Cardinal) = Module.rank B E := Module.finrank_eq_rank B E
  have h2 : (Module.finrank A E : Cardinal) = Module.rank A E := Module.finrank_eq_rank A E
  exact Nat.cast_le.mp (by rw [h1, h2]; exact hrank)

/-- Helper: Congruence of `Module.finrank` along an equality of intermediate fields. -/
theorem finrank_intermediate_congr {K E : Type u} [Field K] [Field E] [Algebra K E]
    {A B : IntermediateField K E} (h : A = B) :
    Module.finrank A E = Module.finrank B E := by
  subst h; rfl

/-- **Lemma 3.6 (`lem:degred`, general constant field `k_η`)**: Let `h ∈ K_Cˣ` have `v(h) = 1`
(additive `0`) with reduction `h̃ = res(h) ∈ ResField v`, and let `k_η` be any intermediate
constant field between `ResField vL` and `ResField v`. Then `deg_{k_η}(h̃) ≤ deg_L(h)`. -/
theorem lemma_3_6_deg_reduction
    (k_eta : letI := resFieldAlgebraOfExtends vL v hext
      IntermediateField (ResField vL) (ResField v))
    {h : K_C} (vh : v h = 1)
    (hfin : ¬ IsAlgebraic L h →
      Module.Finite (IntermediateField.adjoin L ({h} : Set K_C)) K_C) :
    letI := resFieldAlgebraOfExtends vL v hext
    funcDeg (k_eta : Type u) (resMap v ⟨h, vh.le⟩) ≤ funcDeg L h := by
  let _ : Algebra (ResField vL) (ResField v) := resFieldAlgebraOfExtends vL v hext
  unfold funcDeg
  by_cases htr_k : IsAlgebraic (k_eta : Type u) (resMap v ⟨h, vh.le⟩)
  · simp only [htr_k, ↓reduceIte]; exact Nat.zero_le _
  have htr_L : ¬ IsAlgebraic (ResField vL) (resMap v ⟨h, vh.le⟩) := by
    intro halg
    obtain ⟨P, hP_ne, hP_eval⟩ := halg
    apply htr_k
    refine ⟨P.map (algebraMap (ResField vL) k_eta), Polynomial.map_ne_zero hP_ne, ?_⟩
    simpa [Polynomial.aeval_map_algebraMap] using hP_eval
  have htr_h : ¬ IsAlgebraic L h :=
    not_isAlgebraic_of_transcendental_res vL v hext vh htr_L
  simp only [htr_k, htr_h, ↓reduceIte]
  have hcore := resField_adjoin_finite_and_le vL v hext vh htr_L (hfin htr_h)
  let K_htilde : IntermediateField (ResField vL) (ResField v) :=
    IntermediateField.adjoin (ResField vL) ({resMap v ⟨h, vh.le⟩} : Set (ResField v))
  let K_top : IntermediateField (k_eta : Type u) (ResField v) :=
    IntermediateField.adjoin (k_eta : Type u) ({resMap v ⟨h, vh.le⟩} : Set (ResField v))
  have _ : Module.Finite K_htilde (ResField v) := hcore.1
  have hsub : K_htilde ≤ K_top.restrictScalars (ResField vL) := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy; subst hy
    exact IntermediateField.subset_adjoin (k_eta : Type u) ({resMap v ⟨h, vh.le⟩} : Set (ResField v))
      (Set.mem_singleton _)
  have hle_res : Module.finrank (K_top.restrictScalars (ResField vL)) (ResField v) ≤
      Module.finrank K_htilde (ResField v) :=
    finrank_le_of_intermediate_le hsub
  have htop_eq : Module.finrank K_top (ResField v) =
      Module.finrank (K_top.restrictScalars (ResField vL)) (ResField v) := rfl
  rw [htop_eq]
  exact hle_res.trans hcore.2

end GaussValuationAndDegRed

/-! ### Part 2: Laurent Polynomial Degree & Lemma 3.7 (`lem:window`) -/

section LaurentPolyDegree

variable {k : Type u} [Field k]

/-- Helper: If `f = P / Q ∈ RatFunc k` with `P, Q ∈ k[X]` coprime and `P ≠ 0, Q ≠ 0`, then
`f.num.natDegree = P.natDegree` and `f.denom.natDegree = Q.natDegree`. -/
theorem ratFunc_natDegree_eq_of_coprime {f : RatFunc k} {P Q : Polynomial k}
    (hf : f = algebraMap (Polynomial k) (RatFunc k) P / algebraMap (Polynomial k) (RatFunc k) Q)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hcop : IsCoprime P Q) :
    f.num.natDegree = P.natDegree ∧ f.denom.natDegree = Q.natDegree := by
  have hQ_alg : algebraMap (Polynomial k) (RatFunc k) Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ
  have hP_alg : algebraMap (Polynomial k) (RatFunc k) P ≠ 0 := RatFunc.algebraMap_ne_zero hP
  have hf_ne : f ≠ 0 := by rw [hf]; exact div_ne_zero hP_alg hQ_alg
  have hcross : P * f.denom = f.num * Q := by
    apply RatFunc.algebraMap_injective k
    have hd_alg : algebraMap (Polynomial k) (RatFunc k) f.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero f.denom_ne_zero
    rw [map_mul, map_mul]
    have hnum : algebraMap (Polynomial k) (RatFunc k) f.num /
        algebraMap (Polynomial k) (RatFunc k) f.denom =
        algebraMap (Polynomial k) (RatFunc k) P /
        algebraMap (Polynomial k) (RatFunc k) Q := by
      rw [RatFunc.num_div_denom, hf]
    exact ((div_eq_div_iff hd_alg hQ_alg).mp hnum).symm
  have hdvd_num1 : f.num ∣ P := by rw [hf]; exact RatFunc.num_div_dvd P hQ
  have hdvd_num2 : P ∣ f.num :=
    hcop.dvd_of_dvd_mul_right ⟨f.denom, hcross.symm⟩
  have hdvd_den1 : f.denom ∣ Q := by rw [hf]; exact RatFunc.denom_div_dvd P Q
  have hdvd_den2 : Q ∣ f.denom :=
    hcop.symm.dvd_of_dvd_mul_left ⟨f.num, hcross.trans (mul_comm _ _)⟩
  exact ⟨le_antisymm (Polynomial.natDegree_le_of_dvd hdvd_num1 hP)
      (Polynomial.natDegree_le_of_dvd hdvd_num2 (RatFunc.num_ne_zero hf_ne)),
    le_antisymm (Polynomial.natDegree_le_of_dvd hdvd_den1 hQ)
      (Polynomial.natDegree_le_of_dvd hdvd_den2 f.denom_ne_zero)⟩

/-- Direct proof (`paper.tex` line 368): A nonzero Laurent polynomial
`f = ∑_{n ∈ I} c_n T^n ∈ RatFunc k` (with `c_n ≠ 0` for all `n ∈ I`, `I` nonempty) with extreme
exponents `a = I.min' ≤ b = I.max'` has rational-function degree
`funcDeg k f ≥ max(b, 0) - min(a, 0) ≥ max(|a|, |b|) ≥ |n|` for every `n ∈ I`. -/
theorem laurentPoly_natAbs_le_funcDeg {I : Finset ℤ} (hI : I.Nonempty)
    (c : ℤ → k) (hc : ∀ n ∈ I, c n ≠ 0) :
    let f : RatFunc k := ∑ n ∈ I, RatFunc.C (c n) * (RatFunc.X : RatFunc k) ^ n
    ∀ n ∈ I, n.natAbs ≤ funcDeg k f := by
  intro f n hn
  let a : ℤ := I.min' hI
  let b : ℤ := I.max' hI
  have ha_mem : a ∈ I := Finset.min'_mem I hI
  have hb_mem : b ∈ I := Finset.max'_mem I hI
  have ha_le : ∀ m ∈ I, a ≤ m := fun m hm => Finset.min'_le I m hm
  have hle_b : ∀ m ∈ I, m ≤ b := fun m hm => Finset.le_max' I m hm
  have hn_bound : n.natAbs ≤ max a.natAbs b.natAbs := by
    have h1 : a ≤ n := ha_le n hn
    have h2 : n ≤ b := hle_b n hn
    omega
  by_cases hab0 : a = 0 ∧ b = 0
  · have hn0 : n = 0 := by
      have h1 := ha_le n hn
      have h2 := hle_b n hn
      omega
    simp [hn0]
  let m : ℕ := (-a).toNat
  have hm_ge : ∀ r ∈ I, (0 : ℤ) ≤ r + (m : ℤ) := by
    intro r hr
    have h1 := ha_le r hr
    omega
  let Q : Polynomial k := Polynomial.X ^ m
  let P : Polynomial k := ∑ r ∈ I, Polynomial.C (c r) * Polynomial.X ^ (r + (m : ℤ)).toNat
  have hQ_ne : Q ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  have hQ_alg_ne : algebraMap (Polynomial k) (RatFunc k) Q ≠ 0 :=
    RatFunc.algebraMap_ne_zero hQ_ne
  have hf_eq : f = algebraMap (Polynomial k) (RatFunc k) P /
      algebraMap (Polynomial k) (RatFunc k) Q := by
    rw [eq_div_iff hQ_alg_ne]
    simp only [f, P, Q, map_sum, map_mul, map_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr0 : (0 : ℤ) ≤ r + (m : ℤ) := hm_ge r hr
    have hC : algebraMap (Polynomial k) (RatFunc k) (Polynomial.C (c r)) = RatFunc.C (c r) :=
      RatFunc.algebraMap_C (c r)
    have hX : algebraMap (Polynomial k) (RatFunc k) Polynomial.X = (RatFunc.X : RatFunc k) :=
      RatFunc.algebraMap_X
    rw [hC, hX, mul_assoc]
    congr 1
    rw [← zpow_natCast (RatFunc.X : RatFunc k) m, ← zpow_add₀ RatFunc.X_ne_zero,
      ← zpow_natCast (RatFunc.X : RatFunc k) (r + (m : ℤ)).toNat, Int.toNat_of_nonneg hr0]
  have hP_coeff : ∀ d : ℕ, P.coeff d =
      ∑ r ∈ I, if (r + (m : ℤ)).toNat = d then c r else 0 := by
    intro d
    have hsum : P.coeff d = ∑ r ∈ I,
        (Polynomial.C (c r) * Polynomial.X ^ (r + (m : ℤ)).toNat).coeff d :=
      map_sum (Polynomial.lcoeff k d) _ I
    rw [hsum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : (r + (m : ℤ)).toNat = d
    · simp [h]
    · simp [h, Ne.symm h]
  have hinj_exp : ∀ r₁ ∈ I, ∀ r₂ ∈ I, (r₁ + (m : ℤ)).toNat = (r₂ + (m : ℤ)).toNat → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := hm_ge r₁ hr₁
    have h2 := hm_ge r₂ hr₂
    omega
  let dP : ℕ := (b + (m : ℤ)).toNat
  have hP_coeff_top : P.coeff dP = c b := by
    rw [hP_coeff dP, Finset.sum_eq_single b]
    · simp [dP]
    · intro r hr hrb
      have hne : (r + (m : ℤ)).toNat ≠ dP := fun heq => hrb (hinj_exp r hr b hb_mem heq)
      simp [hne]
    · intro hb_not; exact absurd hb_mem hb_not
  have hP_coeff_gt : ∀ d : ℕ, dP < d → P.coeff d = 0 := by
    intro d hd
    rw [hP_coeff d]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hne : (r + (m : ℤ)).toNat ≠ d := by
      have h1 := hle_b r hr
      have h2 := hm_ge r hr
      omega
    simp [hne]
  have hP_ne : P ≠ 0 := by
    intro h0
    have := hP_coeff_top
    rw [h0, Polynomial.coeff_zero] at this
    exact hc b hb_mem this.symm
  have hP_deg : P.natDegree = dP := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro d hd
      exact hP_coeff_gt d hd
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hP_coeff_top]; exact hc b hb_mem)
  have hQ_deg : Q.natDegree = m := Polynomial.natDegree_X_pow m
  have hcop : IsCoprime P Q := by
    by_cases hm0 : m = 0
    · simp only [Q, hm0, pow_zero]
      exact isCoprime_one_right
    · have ha_zero : (a + (m : ℤ)).toNat = 0 := by omega
      have hP0 : P.coeff 0 = c a := by
        rw [hP_coeff 0, Finset.sum_eq_single a]
        · simp [ha_zero]
        · intro r hr hra
          have hne : (r + (m : ℤ)).toNat ≠ 0 := fun heq =>
            hra (hinj_exp r hr a ha_mem (heq.trans ha_zero.symm))
          simp [hne]
        · intro ha_not; exact absurd ha_mem ha_not
      have hX_not_dvd : ¬ Polynomial.X ∣ P := by
        rintro ⟨R, hR⟩
        have h0 : P.coeff 0 = 0 := by rw [hR]; simp
        rw [hP0] at h0
        exact hc a ha_mem h0
      have hcopX : IsCoprime P Polynomial.X :=
        (Polynomial.irreducible_X.isRelPrime_iff_not_dvd.mpr hX_not_dvd).symm.isCoprime
      exact hcopX.pow_right
  have hdegs := ratFunc_natDegree_eq_of_coprime hf_eq hP_ne hQ_ne hcop
  have hab : a ≤ b := ha_le b hb_mem
  have hmax_ge : max a.natAbs b.natAbs ≤ max f.num.natDegree f.denom.natDegree := by
    rw [hdegs.1, hdegs.2, hP_deg, hQ_deg]
    dsimp only [dP, m]
    omega
  have hmax_pos : 1 ≤ max f.num.natDegree f.denom.natDegree := by
    have : 1 ≤ max a.natAbs b.natAbs := by omega
    exact this.trans hmax_ge
  have hf_ne_C : ¬ ∃ r : k, f = RatFunc.C r := by
    rintro ⟨r, hr⟩
    rw [hr] at hmax_pos
    simp at hmax_pos
  have hf_trans : ¬ IsAlgebraic k f := RatFunc.transcendental_of_ne_C f hf_ne_C
  unfold funcDeg
  simp only [hf_trans, ↓reduceIte]
  rw [RatFunc.finrank_eq_max_natDegree]
  exact hn_bound.trans hmax_ge

end LaurentPolyDegree

section WindowLemma

variable {L : Type u} [Field L] {v : Valuation L ℝ≥0}

/-- **Lemma 3.7(1) (`lem:window`, disc case)**: On an open residue disc `D` at a type-II point `η`
avoiding poles of a nonzero function `h` of pole degree `≤ N`, the Gauss valuation `v_D(h) = v_η(h)`
is attained at some Taylor index `0 ≤ n ≤ N`:
`v_η(h) = max_{0 ≤ n ≤ N} v([Z^n] h)` (additively `min_{0 ≤ n ≤ N} v_add([Z^n] h)`). -/
theorem lemma_3_7_window_disc {N : ℕ} (D : BerkovichDiscData.{u} v N) :
    (∃ n : ℕ, n ≤ N ∧ v (D.taylorCoeff n) = D.v_eta D.h) ∧
    D.v_eta D.h = (Finset.range (N + 1)).sup (fun n => v (D.taylorCoeff n)) := by
  have hle_all : ∀ n : ℕ, v (D.taylorCoeff n) ≤ D.v_eta D.h := by
    intro n
    rw [D.v_eta_eq_iSup]
    exact le_ciSup D.bddAbove_coeffs n
  have hex : ∃ n : ℕ, n ≤ N ∧ v (D.taylorCoeff n) = D.v_eta D.h := by
    by_contra hall
    push Not at hall
    have hlt_all : ∀ n : ℕ, n ≤ N → v (D.taylorCoeff n) < D.v_eta D.h :=
      fun n hn => lt_of_le_of_ne (hle_all n) (hall n hn)
    have hpos : D.v_eta D.h ≠ 0 := D.v_eta.ne_zero_iff.mpr D.h_ne_zero
    let h_norm : D.FuncField := D.h / algebraMap D.L' D.FuncField D.normalizer
    have vh_norm : D.v_eta h_norm = 1 := by
      simp only [h_norm, map_div₀, D.v_eta_extends, D.normalizer_val, div_self hpos]
    let htilde : ResField D.v_eta := resMap D.v_eta ⟨h_norm, vh_norm.le⟩
    have htilde_ne : htilde ≠ 0 := (resMap_ne_zero_iff D.v_eta _).mpr vh_norm
    have hord_ge : ((N + 1 : ℕ) : WithTop ℤ) ≤ D.ordAtDisc htilde :=
      D.ordAtDisc_ge_of_taylor_lt hlt_all
    let _ : Algebra (ResField D.v') (ResField D.v_eta) :=
      resFieldAlgebraOfExtends D.v' D.v_eta D.v_eta_extends
    by_cases halg : IsAlgebraic (D.resConstField : Type u) htilde
    · have hmem : htilde ∈ D.resConstField := D.resConstField_relAlgClosed htilde halg
      have hord0 : D.ordAtDisc htilde = 0 := D.ordAtDisc_const htilde hmem htilde_ne
      rw [hord0] at hord_ge
      have hle0 : ((N + 1 : ℕ) : ℤ) ≤ 0 := WithTop.coe_le_coe.mp hord_ge
      omega
    · have hord_le : D.ordAtDisc htilde ≤ ((Module.finrank
          (IntermediateField.adjoin (D.resConstField : Type u) ({htilde} : Set (ResField D.v_eta)))
          (ResField D.v_eta) : ℕ) : WithTop ℤ) :=
        D.ordAtDisc_le_deg htilde htilde_ne halg
      have hnorm_ne : D.normalizer ≠ 0 := by
        intro h0
        have := D.normalizer_val
        rw [h0, map_zero] at this
        exact hpos this.symm
      have hnorm_alg_ne : algebraMap D.L' D.FuncField D.normalizer ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap D.L' D.FuncField).injective).mpr hnorm_ne
      have hadj_eq : IntermediateField.adjoin D.L' ({h_norm} : Set D.FuncField) =
          IntermediateField.adjoin D.L' ({D.h} : Set D.FuncField) := by
        apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]
          intro x hx
          rw [Set.mem_singleton_iff] at hx; subst hx
          exact (IntermediateField.adjoin D.L' ({D.h} : Set D.FuncField)).div_mem
            (IntermediateField.subset_adjoin _ _ (Set.mem_singleton D.h))
            ((IntermediateField.adjoin D.L' ({D.h} : Set D.FuncField)).algebraMap_mem D.normalizer)
        · rw [IntermediateField.adjoin_le_iff]
          intro x hx
          rw [Set.mem_singleton_iff] at hx; subst hx
          have hrecover : D.h = h_norm * algebraMap D.L' D.FuncField D.normalizer := by
            simp only [h_norm]
            rw [div_mul_cancel₀ _ hnorm_alg_ne]
          rw [hrecover]
          exact (IntermediateField.adjoin D.L' ({h_norm} : Set D.FuncField)).mul_mem
            (IntermediateField.subset_adjoin _ _ (Set.mem_singleton h_norm))
            ((IntermediateField.adjoin D.L' ({h_norm} : Set D.FuncField)).algebraMap_mem D.normalizer)
      have halg_iff : IsAlgebraic D.L' h_norm ↔ IsAlgebraic D.L' D.h := by
        have h1 : ∀ {x : D.FuncField} {c : D.L'}, c ≠ 0 →
            IsAlgebraic D.L' x → IsAlgebraic D.L' (x * algebraMap D.L' D.FuncField c) :=
          fun _ hx => ((isAlgebraic_iff_isIntegral.mp hx).mul isIntegral_algebraMap).isAlgebraic
        constructor
        · intro hx
          have hrec : D.h = h_norm * algebraMap D.L' D.FuncField D.normalizer := by
            simp only [h_norm]
            rw [div_mul_cancel₀ _ hnorm_alg_ne]
          rw [hrec]
          exact h1 hnorm_ne hx
        · intro hx
          have hrec : h_norm = D.h * algebraMap D.L' D.FuncField D.normalizer⁻¹ := by
            simp only [h_norm, map_inv₀, div_eq_mul_inv]
          rw [hrec]
          exact h1 (inv_ne_zero hnorm_ne) hx
      have hfin_norm : ¬ IsAlgebraic D.L' h_norm →
          Module.Finite (IntermediateField.adjoin D.L' ({h_norm} : Set D.FuncField)) D.FuncField := by
        intro htr
        rw [hadj_eq]
        exact D.finite_over_h (fun h => htr (halg_iff.mpr h))
      have hdeg_red := lemma_3_6_deg_reduction D.v' D.v_eta D.v_eta_extends
        D.resConstField vh_norm hfin_norm
      have hdeg_norm_eq : funcDeg D.L' h_norm = funcDeg D.L' D.h := by
        unfold funcDeg
        by_cases hh : IsAlgebraic D.L' D.h
        · simp only [hh, halg_iff.mpr hh, ↓reduceIte]
        · simp only [hh, halg_iff.not.mpr hh, ↓reduceIte]
          exact finrank_intermediate_congr hadj_eq
      have hdeg_tilde_eq : funcDeg (D.resConstField : Type u) htilde =
          Module.finrank
            (IntermediateField.adjoin (D.resConstField : Type u) ({htilde} : Set (ResField D.v_eta)))
            (ResField D.v_eta) := by
        unfold funcDeg
        simp only [halg, ↓reduceIte]
      have hle_N : Module.finrank
          (IntermediateField.adjoin (D.resConstField : Type u) ({htilde} : Set (ResField D.v_eta)))
          (ResField D.v_eta) ≤ N := by
        rw [← hdeg_tilde_eq]
        exact hdeg_red.trans (hdeg_norm_eq.le.trans D.deg_h_le)
      have hcomb : ((N + 1 : ℕ) : WithTop ℤ) ≤ ((N : ℕ) : WithTop ℤ) :=
        hord_ge.trans (hord_le.trans (WithTop.coe_le_coe.mpr (by exact_mod_cast hle_N)))
      have hle_int : ((N + 1 : ℕ) : ℤ) ≤ (N : ℤ) := WithTop.coe_le_coe.mp hcomb
      omega
  refine ⟨hex, ?_⟩
  apply le_antisymm
  · obtain ⟨n, hn, hvn⟩ := hex
    rw [← hvn]
    exact Finset.le_sup (f := fun i => v (D.taylorCoeff i)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · exact Finset.sup_le fun n _ => hle_all n

/-- Helper: `(Real.exp x) ^ (m : ℤ) = Real.exp ((m : ℝ) * x)` for every `x : ℝ` and `m : ℤ`. -/
theorem real_exp_zpow (x : ℝ) (m : ℤ) : (Real.exp x) ^ m = Real.exp ((m : ℝ) * x) := by
  cases m with
  | ofNat k =>
    change (Real.exp x) ^ (k : ℤ) = Real.exp (((k : ℤ) : ℝ) * x)
    rw [zpow_natCast, Int.cast_natCast, ← Real.exp_nat_mul]
  | negSucc k =>
    rw [zpow_negSucc, Int.cast_negSucc, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast
    ring

/-- Additive weight `v_add(a_n) + n * γ = -log(v(a_n)) + n * γ` of the `n`-th Laurent term at
radius `γ : ℝ` (for nonzero `a_n`). -/
def annulusWeight (v : Valuation L ℝ≥0) (a : ℤ → L) (γ : ℝ) (n : ℤ) : ℝ :=
  -Real.log (v (a n) : ℝ) + (n : ℝ) * γ

/-- Helper: At a rational radius `γ ∈ (0, -log(v π_q)) ∩ ℚ Γ_L`, every minimizing index `n` of
`annulusWeight v A.laurentCoeff γ` satisfies `|n| ≤ N`. -/
theorem lemma_3_7_window_annulus_rational {N : ℕ} (A : BerkovichAnnulusData.{u} v N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγL : γ < -Real.log (v A.pi_q : ℝ)) (hrat : γ ∈ addValDivHull v) :
    ∀ n : ℤ, A.laurentCoeff n ≠ 0 →
      (∀ m : ℤ, A.laurentCoeff m ≠ 0 →
        annulusWeight v A.laurentCoeff γ n ≤ annulusWeight v A.laurentCoeff γ m) →
      n.natAbs ≤ N := by
  intro n hn hmin
  let C := A.circlePoint γ hγ0 hγL hrat
  let _ : Algebra (ResField C.v') (ResField C.v_gamma) :=
    resFieldAlgebraOfExtends C.v' C.v_gamma C.v_gamma_extends
  have hterm_val : ∀ m : ℤ, A.laurentCoeff m ≠ 0 →
      (C.v' (algebraMap L C.L' (A.laurentCoeff m) * C.radiusElem ^ m) : ℝ) =
        Real.exp (-annulusWeight v A.laurentCoeff γ m) := by
    intro m hm
    have hvm_pos : (0 : ℝ) < (v (A.laurentCoeff m) : ℝ) :=
      NNReal.coe_pos.mpr (zero_lt_iff.mpr (v.ne_zero_iff.mpr hm))
    rw [map_mul, map_zpow₀, C.v'_extends, NNReal.coe_mul, NNReal.coe_zpow, C.radiusElem_val]
    rw [← Real.exp_log hvm_pos, real_exp_zpow, ← Real.exp_add]
    congr 1
    simp only [annulusWeight]
    ring
  have hC_ne : C.minIndices.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hpos : C.v_gamma C.h ≠ 0 := C.v_gamma.ne_zero_iff.mpr C.h_ne_zero
    have hred := C.red_eq_laurentPoly
    rw [hemp, Finset.sum_empty] at hred
    have hnorm_val : C.v_gamma (C.h / algebraMap C.L' C.FuncField C.normalizer) = 1 := by
      rw [map_div₀, C.v_gamma_extends, C.normalizer_val, div_self hpos]
    have hres_ne : resMap C.v_gamma ⟨C.h / algebraMap C.L' C.FuncField C.normalizer, hnorm_val.le⟩ ≠ 0 :=
      (resMap_ne_zero_iff C.v_gamma _).mpr hnorm_val
    exact hres_ne (C.resIsoRatFunc.injective (by simpa using hred))
  have ⟨m₀, hm₀⟩ := hC_ne
  obtain ⟨hm₀_ne, hm₀_eq⟩ := (C.mem_minIndices m₀).mp hm₀
  have hn_ge : C.v_gamma C.h ≤ C.v' (algebraMap L C.L' (A.laurentCoeff n) * C.radiusElem ^ n) := by
    rw [← hm₀_eq, ← NNReal.coe_le_coe, hterm_val m₀ hm₀_ne, hterm_val n hn]
    exact Real.exp_le_exp.mpr (neg_le_neg (hmin m₀ hm₀_ne))
  have hn_eq : C.v' (algebraMap L C.L' (A.laurentCoeff n) * C.radiusElem ^ n) = C.v_gamma C.h :=
    le_antisymm (C.v_gamma_ge_term n) hn_ge
  have hn_mem : n ∈ C.minIndices := (C.mem_minIndices n).mpr ⟨hn, hn_eq⟩
  let coeffRes : ℤ → ResField C.v' := fun m =>
    resMap C.v' ⟨algebraMap L C.L' (A.laurentCoeff m) * C.radiusElem ^ m / C.normalizer, by
      change C.v' (algebraMap L C.L' (A.laurentCoeff m) * C.radiusElem ^ m / C.normalizer) ≤ 1
      have hpos : 0 < C.v' C.normalizer := by
        rw [C.normalizer_val]; exact zero_lt_iff.mpr (C.v_gamma.ne_zero_iff.mpr C.h_ne_zero)
      rw [map_div₀, div_le_one₀ hpos, C.normalizer_val]
      exact C.v_gamma_ge_term m⟩
  have hcoeff_ne : ∀ m ∈ C.minIndices, coeffRes m ≠ 0 := by
    intro m hm
    obtain ⟨_, hm_eq⟩ := (C.mem_minIndices m).mp hm
    refine (resMap_ne_zero_iff C.v' _).mpr ?_
    change C.v' (algebraMap L C.L' (A.laurentCoeff m) * C.radiusElem ^ m / C.normalizer) = 1
    rw [map_div₀, hm_eq, C.normalizer_val, div_self (C.v_gamma.ne_zero_iff.mpr C.h_ne_zero)]
  have hpos : C.v_gamma C.h ≠ 0 := C.v_gamma.ne_zero_iff.mpr C.h_ne_zero
  let h_norm : C.FuncField := C.h / algebraMap C.L' C.FuncField C.normalizer
  have vh_norm : C.v_gamma h_norm = 1 := by
    simp only [h_norm, map_div₀, C.v_gamma_extends, C.normalizer_val, div_self hpos]
  let htilde : ResField C.v_gamma := resMap C.v_gamma ⟨h_norm, vh_norm.le⟩
  have hn_le_f : n.natAbs ≤ funcDeg (ResField C.v') (C.resIsoRatFunc htilde) := by
    have h := laurentPoly_natAbs_le_funcDeg hC_ne coeffRes hcoeff_ne n hn_mem
    have hred_eq : C.resIsoRatFunc htilde =
        ∑ m ∈ C.minIndices, RatFunc.C (coeffRes m) * (RatFunc.X : RatFunc (ResField C.v')) ^ m :=
      C.red_eq_laurentPoly
    rwa [hred_eq]
  have hdeg_iso : funcDeg (ResField C.v') (C.resIsoRatFunc htilde) =
      funcDeg (ResField C.v') htilde := by
    unfold funcDeg
    have halg_iff : IsAlgebraic (ResField C.v') (C.resIsoRatFunc htilde) ↔
        IsAlgebraic (ResField C.v') htilde := by
      constructor
      · rintro ⟨P, hP_ne, hP_eval⟩
        refine ⟨P, hP_ne, C.resIsoRatFunc.injective ?_⟩
        rw [map_zero, ← hP_eval]
        exact (Polynomial.aeval_algHom_apply C.resIsoRatFunc.toAlgHom htilde P).symm
      · rintro ⟨P, hP_ne, hP_eval⟩
        refine ⟨P, hP_ne, ?_⟩
        change Polynomial.aeval (C.resIsoRatFunc.toAlgHom htilde) P = 0
        rw [Polynomial.aeval_algHom_apply, hP_eval, map_zero]
    by_cases halg : IsAlgebraic (ResField C.v') htilde
    · simp only [halg, halg_iff.mpr halg, ↓reduceIte]
    · simp only [halg, halg_iff.not.mpr halg, ↓reduceIte]
      let E₁ := IntermediateField.adjoin (ResField C.v') ({htilde} : Set (ResField C.v_gamma))
      let E₂ := IntermediateField.adjoin (ResField C.v')
        ({C.resIsoRatFunc htilde} : Set (RatFunc (ResField C.v')))
      have hmap_adjoin : IntermediateField.map C.resIsoRatFunc.toAlgHom E₁ = E₂ := by
        simp only [E₁, E₂, IntermediateField.adjoin_map, Set.image_singleton, AlgEquiv.coe_toAlgHom]
      let eSub : E₁ ≃ₐ[ResField C.v'] E₂ :=
        (IntermediateField.equivMap E₁ C.resIsoRatFunc.toAlgHom).trans
          (IntermediateField.equivOfEq hmap_adjoin)
      exact (Algebra.finrank_eq_of_equiv_equiv eSub.toRingEquiv C.resIsoRatFunc.toRingEquiv (by
        ext r; rfl)).symm
  have hnorm_ne : C.normalizer ≠ 0 := by
    intro h0
    have := C.normalizer_val
    rw [h0, map_zero] at this
    exact hpos this.symm
  have hnorm_alg_ne : algebraMap C.L' C.FuncField C.normalizer ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap C.L' C.FuncField).injective).mpr hnorm_ne
  have hadj_eq : IntermediateField.adjoin C.L' ({h_norm} : Set C.FuncField) =
      IntermediateField.adjoin C.L' ({C.h} : Set C.FuncField) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
      exact (IntermediateField.adjoin C.L' ({C.h} : Set C.FuncField)).div_mem
        (IntermediateField.subset_adjoin _ _ (Set.mem_singleton C.h))
        ((IntermediateField.adjoin C.L' ({C.h} : Set C.FuncField)).algebraMap_mem C.normalizer)
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
      have hrec : C.h = h_norm * algebraMap C.L' C.FuncField C.normalizer := by
        simp only [h_norm]
        rw [div_mul_cancel₀ _ hnorm_alg_ne]
      rw [hrec]
      exact (IntermediateField.adjoin C.L' ({h_norm} : Set C.FuncField)).mul_mem
        (IntermediateField.subset_adjoin _ _ (Set.mem_singleton h_norm))
        ((IntermediateField.adjoin C.L' ({h_norm} : Set C.FuncField)).algebraMap_mem C.normalizer)
  have halg_iff_h : IsAlgebraic C.L' h_norm ↔ IsAlgebraic C.L' C.h := by
    have h1 : ∀ {x : C.FuncField} {c : C.L'}, c ≠ 0 →
        IsAlgebraic C.L' x → IsAlgebraic C.L' (x * algebraMap C.L' C.FuncField c) :=
      fun _ hx => ((isAlgebraic_iff_isIntegral.mp hx).mul isIntegral_algebraMap).isAlgebraic
    constructor
    · intro hx
      have hrec : C.h = h_norm * algebraMap C.L' C.FuncField C.normalizer := by
        simp only [h_norm]
        rw [div_mul_cancel₀ _ hnorm_alg_ne]
      rw [hrec]; exact h1 hnorm_ne hx
    · intro hx
      have hrec : h_norm = C.h * algebraMap C.L' C.FuncField C.normalizer⁻¹ := by
        simp only [h_norm, map_inv₀, div_eq_mul_inv]
      rw [hrec]; exact h1 (inv_ne_zero hnorm_ne) hx
  have hfin_norm : ¬ IsAlgebraic C.L' h_norm →
      Module.Finite (IntermediateField.adjoin C.L' ({h_norm} : Set C.FuncField)) C.FuncField := by
    intro htr; rw [hadj_eq]; exact C.finite_over_h (fun h => htr (halg_iff_h.mpr h))
  have hdeg_base := lemma_3_6_deg_reduction_base C.v' C.v_gamma C.v_gamma_extends vh_norm hfin_norm
  have hdeg_norm_eq : funcDeg C.L' h_norm = funcDeg C.L' C.h := by
    unfold funcDeg
    by_cases hh : IsAlgebraic C.L' C.h
    · simp only [hh, halg_iff_h.mpr hh, ↓reduceIte]
    · simp only [hh, halg_iff_h.not.mpr hh, ↓reduceIte]
      exact finrank_intermediate_congr hadj_eq
  calc
    n.natAbs ≤ funcDeg (ResField C.v') (C.resIsoRatFunc htilde) := hn_le_f
    _ = funcDeg (ResField C.v') htilde := hdeg_iso
    _ ≤ funcDeg C.L' h_norm := hdeg_base
    _ = funcDeg C.L' C.h := hdeg_norm_eq
    _ ≤ N := C.deg_h_le

/-- **Lemma 3.7(2) (`lem:window`, full real annulus case — rational AND irrational `γ`)**:
On an open annulus `0 < v_add(X₁) < v_add(π_q)` containing no pole of a nonzero function `h`
(pole degree `≤ N`), for **every** real `γ ∈ (0, -log(v π_q))` (both `γ ∈ ℚ Γ_L` and
`γ ∉ ℚ Γ_L`):
1. The minimum of `v_add(a_n) + n * γ` over `{ n : ℤ | a_n ≠ 0 }` is attained.
2. Every minimizing index `n` satisfies `|n| ≤ N`. -/
theorem lemma_3_7_window_annulus {N : ℕ} (A : BerkovichAnnulusData.{u} v N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγL : γ < -Real.log (v A.pi_q : ℝ)) :
    (∃ n₀ : ℤ, A.laurentCoeff n₀ ≠ 0 ∧
      ∀ n : ℤ, A.laurentCoeff n ≠ 0 →
        annulusWeight v A.laurentCoeff γ n₀ ≤ annulusWeight v A.laurentCoeff γ n) ∧
    (∀ n : ℤ, A.laurentCoeff n ≠ 0 →
      (∀ m : ℤ, A.laurentCoeff m ≠ 0 →
        annulusWeight v A.laurentCoeff γ n ≤ annulusWeight v A.laurentCoeff γ m) →
      n.natAbs ≤ N) := by
  let lam : ℝ := -Real.log (v A.pi_q : ℝ)
  have hγ_lt_lam : γ < lam := hγL
  have hlam_pos : 0 < lam := lt_trans hγ0 hγ_lt_lam
  have hattain : ∃ n₀ : ℤ, A.laurentCoeff n₀ ≠ 0 ∧
      ∀ n : ℤ, A.laurentCoeff n ≠ 0 →
        annulusWeight v A.laurentCoeff γ n₀ ≤ annulusWeight v A.laurentCoeff γ n := by
    obtain ⟨n₁, hn₁⟩ := A.exists_coeff_ne_zero
    let B : ℝ := annulusWeight v A.laurentCoeff γ n₁
    have hfin : { n : ℤ | A.laurentCoeff n ≠ 0 ∧ annulusWeight v A.laurentCoeff γ n ≤ B }.Finite :=
      A.converges γ hγ0 hγL B
    let S : Finset ℤ := hfin.toFinset
    have hS_ne : S.Nonempty := ⟨n₁, hfin.mem_toFinset.mpr ⟨hn₁, le_rfl⟩⟩
    obtain ⟨n₀, hn₀_mem, hn₀_min⟩ :=
      Finset.exists_min_image S (annulusWeight v A.laurentCoeff γ) hS_ne
    have hn₀_ne : A.laurentCoeff n₀ ≠ 0 := (hfin.mem_toFinset.mp hn₀_mem).1
    have hn₀_leB : annulusWeight v A.laurentCoeff γ n₀ ≤ B := (hfin.mem_toFinset.mp hn₀_mem).2
    refine ⟨n₀, hn₀_ne, fun n hn => ?_⟩
    by_cases hleB : annulusWeight v A.laurentCoeff γ n ≤ B
    · exact hn₀_min n (hfin.mem_toFinset.mpr ⟨hn, hleB⟩)
    · exact hn₀_leB.trans (le_of_not_ge hleB)
  refine ⟨hattain, ?_⟩
  intro n₀ hn₀ hmin₀
  by_cases hrat : γ ∈ addValDivHull v
  · exact lemma_3_7_window_annulus_rational A hγ0 hγL hrat n₀ hn₀ hmin₀
  have hstrict : ∀ n : ℤ, A.laurentCoeff n ≠ 0 → n ≠ n₀ →
      annulusWeight v A.laurentCoeff γ n₀ < annulusWeight v A.laurentCoeff γ n := by
    intro n hn hne
    refine lt_of_le_of_ne (hmin₀ n hn) ?_
    intro heq
    apply hrat
    have hdiff_ne : (n : ℝ) - (n₀ : ℝ) ≠ 0 := by
      intro h0
      have : (n : ℝ) = (n₀ : ℝ) := sub_eq_zero.mp h0
      exact hne (Int.cast_injective this)
    have hdiv_ne : A.laurentCoeff n₀ / A.laurentCoeff n ≠ 0 := div_ne_zero hn₀ hn
    have hv0_pos : (0 : ℝ) < (v (A.laurentCoeff n₀) : ℝ) :=
      NNReal.coe_pos.mpr (zero_lt_iff.mpr (v.ne_zero_iff.mpr hn₀))
    have hvn_pos : (0 : ℝ) < (v (A.laurentCoeff n) : ℝ) :=
      NNReal.coe_pos.mpr (zero_lt_iff.mpr (v.ne_zero_iff.mpr hn))
    have hlog_div : -Real.log (v (A.laurentCoeff n₀ / A.laurentCoeff n) : ℝ) =
        -Real.log (v (A.laurentCoeff n₀) : ℝ) - (-Real.log (v (A.laurentCoeff n) : ℝ)) := by
      rw [map_div₀, NNReal.coe_div, Real.log_div hv0_pos.ne' hvn_pos.ne']
      ring
    refine ⟨((1 : ℚ) / ((n - n₀ : ℤ) : ℚ)),
      -Real.log (v (A.laurentCoeff n₀ / A.laurentCoeff n) : ℝ),
      ⟨A.laurentCoeff n₀ / A.laurentCoeff n, hdiv_ne, rfl⟩, ?_⟩
    rw [hlog_div]
    simp only [annulusWeight] at heq
    have hcast : (((1 : ℚ) / ((n - n₀ : ℤ) : ℚ) : ℚ) : ℝ) = 1 / ((n : ℝ) - (n₀ : ℝ)) := by
      push_cast; ring
    rw [hcast]
    field_simp [hdiff_ne]
    linarith
  let r₁ : ℝ := γ / 2
  let r₂ : ℝ := (γ + lam) / 2
  have hr₁0 : 0 < r₁ := by dsimp only [r₁]; linarith
  have hr₁γ : r₁ < γ := by dsimp only [r₁]; linarith
  have hγr₂ : γ < r₂ := by dsimp only [r₂]; linarith
  have hr₂L : r₂ < lam := by dsimp only [r₂]; linarith
  have hr₁L : r₁ < lam := lt_trans hr₁γ hγ_lt_lam
  have hr₂0 : 0 < r₂ := lt_trans hγ0 hγr₂
  let m₀ : ℝ := annulusWeight v A.laurentCoeff γ n₀
  have hfin₁ : { n : ℤ | A.laurentCoeff n ≠ 0 ∧ annulusWeight v A.laurentCoeff r₁ n ≤ m₀ + 1 }.Finite :=
    A.converges r₁ hr₁0 hr₁L (m₀ + 1)
  have hfin₂ : { n : ℤ | A.laurentCoeff n ≠ 0 ∧ annulusWeight v A.laurentCoeff r₂ n ≤ m₀ + 1 }.Finite :=
    A.converges r₂ hr₂0 hr₂L (m₀ + 1)
  let S : Finset ℤ := (hfin₁.toFinset ∪ hfin₂.toFinset).erase n₀
  have hbound_interval : ∀ γ' : ℝ, r₁ ≤ γ' → γ' ≤ r₂ → ∀ n : ℤ,
      min (annulusWeight v A.laurentCoeff r₁ n) (annulusWeight v A.laurentCoeff r₂ n) ≤
        annulusWeight v A.laurentCoeff γ' n := by
    intro γ' h1 h2 n
    simp only [annulusWeight]
    by_cases hn_sign : (0 : ℤ) ≤ n
    · refine min_le_of_left_le ?_
      have hnR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_sign
      linarith [mul_le_mul_of_nonneg_left h1 hnR]
    · refine min_le_of_right_le ?_
      have hnR : (n : ℝ) ≤ 0 := by
        have : n ≤ 0 := le_of_lt (not_le.mp hn_sign)
        exact_mod_cast this
      linarith [mul_le_mul_of_nonpos_left h2 hnR]
  have hgap : ∃ δ : ℝ, 0 < δ ∧
      ∀ n ∈ S, δ ≤ (annulusWeight v A.laurentCoeff γ n - m₀) / (|(n : ℝ) - (n₀ : ℝ)| + 1) := by
    by_cases hS : S.Nonempty
    · obtain ⟨n_min, hn_min_mem, hn_min_le⟩ := Finset.exists_min_image S
        (fun n => (annulusWeight v A.laurentCoeff γ n - m₀) / (|(n : ℝ) - (n₀ : ℝ)| + 1)) hS
      have hne_n₀ : n_min ≠ n₀ := (Finset.mem_erase.mp hn_min_mem).1
      have hne_a : A.laurentCoeff n_min ≠ 0 := by
        have hmem_union := (Finset.mem_erase.mp hn_min_mem).2
        rcases Finset.mem_union.mp hmem_union with h1 | h2
        · exact (hfin₁.mem_toFinset.mp h1).1
        · exact (hfin₂.mem_toFinset.mp h2).1
      have hpos_num : 0 < annulusWeight v A.laurentCoeff γ n_min - m₀ :=
        sub_pos.mpr (hstrict n_min hne_a hne_n₀)
      have hpos_den : 0 < |(n_min : ℝ) - (n₀ : ℝ)| + 1 := by positivity
      exact ⟨_, div_pos hpos_num hpos_den, hn_min_le⟩
    · refine ⟨1, zero_lt_one, fun n hn => absurd ⟨n, hn⟩ hS⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hgap
  let ε : ℝ := min (min (γ - r₁) (r₂ - γ)) (min (1 / (|(n₀ : ℝ)| + 1)) δ)
  have hε_pos : 0 < ε := by
    refine lt_min (lt_min (sub_pos.mpr hr₁γ) (sub_pos.mpr hγr₂))
      (lt_min (div_pos zero_lt_one (by positivity)) hδ_pos)
  have hdiv_lt : (γ - ε) / lam < (γ + ε) / lam := div_lt_div_of_pos_right (by linarith) hlam_pos
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hdiv_lt
  let γ' : ℝ := (q : ℝ) * lam
  have hγ'_gt : γ - ε < γ' := by
    have := (div_lt_iff₀ hlam_pos).mp hq1
    linarith
  have hγ'_lt : γ' < γ + ε := by
    have := (lt_div_iff₀ hlam_pos).mp hq2
    linarith
  have hγ'_abs : |γ' - γ| < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hε_r₁ : ε ≤ γ - r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_r₂ : ε ≤ r₂ - γ := (min_le_left _ _).trans (min_le_right _ _)
  have hε_n₀ : ε ≤ 1 / (|(n₀ : ℝ)| + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hε_δ : ε ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hγ'_r₁ : r₁ ≤ γ' := by linarith
  have hγ'_r₂ : γ' ≤ r₂ := by linarith
  have hγ'0 : 0 < γ' := lt_of_lt_of_le hr₁0 hγ'_r₁
  have hγ'L : γ' < lam := lt_of_le_of_lt hγ'_r₂ hr₂L
  have hγ'_rat : γ' ∈ addValDivHull v := by
    have hpi_ne : A.pi_q ≠ 0 := v.ne_zero_iff.mp (ne_of_gt A.pi_q_val_pos)
    exact ⟨q, lam, ⟨A.pi_q, hpi_ne, rfl⟩, rfl⟩
  have hmin' : ∀ n : ℤ, A.laurentCoeff n ≠ 0 →
      annulusWeight v A.laurentCoeff γ' n₀ ≤ annulusWeight v A.laurentCoeff γ' n := by
    intro n hn
    by_cases hnn₀ : n = n₀
    · rw [hnn₀]
    by_cases hnS : n ∈ S
    · have hgap_n := hδ_le n hnS
      have hden_pos : 0 < |(n : ℝ) - (n₀ : ℝ)| + 1 := by positivity
      have hmul_gap : δ * (|(n : ℝ) - (n₀ : ℝ)| + 1) ≤ annulusWeight v A.laurentCoeff γ n - m₀ :=
        (le_div_iff₀ hden_pos).mp hgap_n
      have hstep : |((n : ℝ) - (n₀ : ℝ)) * (γ' - γ)| ≤
          |(n : ℝ) - (n₀ : ℝ)| * ε := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hγ'_abs.le (abs_nonneg _)
      have hdiff_eq : annulusWeight v A.laurentCoeff γ' n - annulusWeight v A.laurentCoeff γ' n₀ =
          (annulusWeight v A.laurentCoeff γ n - m₀) + ((n : ℝ) - (n₀ : ℝ)) * (γ' - γ) := by
        simp only [annulusWeight, m₀]
        ring
      have hle_neg : -(((n : ℝ) - (n₀ : ℝ)) * (γ' - γ)) ≤ |(n : ℝ) - (n₀ : ℝ)| * ε :=
        (neg_le_abs _).trans hstep
      have hε_bound : |(n : ℝ) - (n₀ : ℝ)| * ε ≤ δ * (|(n : ℝ) - (n₀ : ℝ)| + 1) := by
        calc
          |(n : ℝ) - (n₀ : ℝ)| * ε
            ≤ |(n : ℝ) - (n₀ : ℝ)| * δ := mul_le_mul_of_nonneg_left hε_δ (abs_nonneg _)
          _ = δ * |(n : ℝ) - (n₀ : ℝ)| := mul_comm _ _
          _ ≤ δ * (|(n : ℝ) - (n₀ : ℝ)| + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      linarith
    · have hnot_union : n ∉ hfin₁.toFinset ∪ hfin₂.toFinset := by
        intro hu
        exact hnS (Finset.mem_erase.mpr ⟨hnn₀, hu⟩)
      have hgt₁ : m₀ + 1 < annulusWeight v A.laurentCoeff r₁ n := by
        by_contra hle
        exact hnot_union (Finset.mem_union_left _ (hfin₁.mem_toFinset.mpr ⟨hn, not_lt.mp hle⟩))
      have hgt₂ : m₀ + 1 < annulusWeight v A.laurentCoeff r₂ n := by
        by_contra hle
        exact hnot_union (Finset.mem_union_right _ (hfin₂.mem_toFinset.mpr ⟨hn, not_lt.mp hle⟩))
      have htail : m₀ + 1 < annulusWeight v A.laurentCoeff γ' n :=
        lt_of_lt_of_le (lt_min hgt₁ hgt₂) (hbound_interval γ' hγ'_r₁ hγ'_r₂ n)
      have hn₀_move : annulusWeight v A.laurentCoeff γ' n₀ ≤ m₀ + 1 := by
        have hdiff : annulusWeight v A.laurentCoeff γ' n₀ - m₀ = (n₀ : ℝ) * (γ' - γ) := by
          simp only [annulusWeight, m₀]; ring
        have habs : (n₀ : ℝ) * (γ' - γ) ≤ |(n₀ : ℝ)| * ε := by
          calc
            (n₀ : ℝ) * (γ' - γ) ≤ |(n₀ : ℝ) * (γ' - γ)| := le_abs_self _
            _ = |(n₀ : ℝ)| * |γ' - γ| := abs_mul _ _
            _ ≤ |(n₀ : ℝ)| * ε := mul_le_mul_of_nonneg_left hγ'_abs.le (abs_nonneg _)
        have h1 : |(n₀ : ℝ)| * ε ≤ 1 := by
          have hpos_d : (0 : ℝ) < |(n₀ : ℝ)| + 1 := by positivity
          calc
            |(n₀ : ℝ)| * ε
              ≤ |(n₀ : ℝ)| * (1 / (|(n₀ : ℝ)| + 1)) :=
                mul_le_mul_of_nonneg_left hε_n₀ (abs_nonneg _)
            _ = |(n₀ : ℝ)| / (|(n₀ : ℝ)| + 1) := by ring
            _ ≤ 1 := (div_le_one hpos_d).mpr (by linarith)
        linarith
      exact hn₀_move.trans htail.le
  exact lemma_3_7_window_annulus_rational A hγ'0 hγ'L hγ'_rat n₀ hn₀ hmin'

end WindowLemma

/-! ### Part 3: Definition 3.8 (`def:window`) — Algebraic Windowed Valuations -/

section WindowedValuations

/-- **Definition 3.8(1) (`def:window`, arbitrary rank, multiplicative)**:
The algebraic windowed disc valuation `v_D^{(N)}(h) = max_{0 ≤ n ≤ N} v([Z^n] h)`
(additively `min_{0 ≤ n ≤ N} v_add([Z^n] h)`) over any valued field `(F, v)` of arbitrary rank. -/
def windowedDiscVal {F : Type u} [Field F] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) (N : ℕ) (c : ℕ → F) : Γ₀ :=
  (Finset.range (N + 1)).sup (fun n => v (c n))

/-- **Definition 3.8(2) (`def:window`, arbitrary rank, multiplicative)**:
The algebraic windowed annulus valuation `v_γ^{(N)}(h) = max_{|n| ≤ N} (v(a_n) * γ^n)`
(additively `min_{|n| ≤ N} (v_add(a_n) + n * γ)`) over any valued field `(F, v)` of arbitrary rank
and radius `γ : Γ₀ˣ`. -/
def windowedAnnulusVal {F : Type u} [Field F] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) (N : ℕ) (a : ℤ → F) (γ : Γ₀ˣ) : Γ₀ :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).sup (fun n => v (a n) * ((γ ^ n : Γ₀ˣ) : Γ₀))

/-- Additive rank-1 windowed disc valuation `v_D^{(N)}(h) = min_{0 ≤ n ≤ N} v_add(c_n) ∈ ℝ ∪ {∞}`. -/
def windowedDiscValAdd {L : Type u} [Field L] (v : Valuation L ℝ≥0) (N : ℕ) (c : ℕ → L) :
    WithTop ℝ :=
  (Finset.range (N + 1)).inf (fun n => addValReal v (c n))

/-- Additive rank-1 windowed annulus valuation
`v_γ^{(N)}(h) = min_{|n| ≤ N} (v_add(a_n) + n * γ) ∈ ℝ ∪ {∞}` for any real radius `γ : ℝ`. -/
def windowedAnnulusValAdd {L : Type u} [Field L] (v : Valuation L ℝ≥0) (N : ℕ) (a : ℤ → L)
    (γ : ℝ) : WithTop ℝ :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).inf (fun n => addValReal v (a n) + (((n : ℝ) * γ : ℝ) : WithTop ℝ))

/-- Characterization of `v_D^{(N)}(h) ≤ 1` (additively `v_D^{(N)}(h) ≥ 0`) as a finite conjunction
of coefficient valuation inequalities (`0 ≤ n ≤ N`). -/
theorem windowedDiscVal_le_one_iff {F : Type u} [Field F] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (N : ℕ) (c : ℕ → F) :
    windowedDiscVal v N c ≤ 1 ↔ ∀ n : ℕ, n ≤ N → v (c n) ≤ 1 := by
  simp only [windowedDiscVal, Finset.sup_le_iff, Finset.mem_range, Nat.lt_succ_iff]

/-- Characterization of `v_γ^{(N)}(h) ≤ 1` (additively `v_γ^{(N)}(h) ≥ 0`) as a finite conjunction
of weighted Laurent coefficient inequalities (`|n| ≤ N`). -/
theorem windowedAnnulusVal_le_one_iff {F : Type u} [Field F] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (N : ℕ) (a : ℤ → F) (γ : Γ₀ˣ) :
    windowedAnnulusVal v N a γ ≤ 1 ↔
      ∀ n : ℤ, n.natAbs ≤ N → v (a n) * ((γ ^ n : Γ₀ˣ) : Γ₀) ≤ 1 := by
  simp only [windowedAnnulusVal, Finset.sup_le_iff, Finset.mem_Icc]
  constructor
  · intro h n hn
    exact h n ⟨by omega, by omega⟩
  · intro h n ⟨h1, h2⟩
    exact h n (by omega)

/-- Algebraic windowed annulus valuation directly from a refined chart `fam` (`RefinedNodeChartSpec`)
at any point `P ∈ 𝒱'_r(𝒪_F)` over any arbitrary-rank perfect Henselian valued field `(F, v)`
(`paper.tex` Definition 3.8). -/
def windowedAnnulusValOfChart {p : ℕ} [Fact p.Prime] {k₁ : Type} [Field k₁] [Fintype k₁]
    [CharP k₁ p] {V : AffineChart k₁} {τ : MvPolynomial (Fin V.ambientDim) k₁} {R N m₀ : ℕ}
    {fam : RefinedNodeChartFamily p V τ R N m₀} (spec : RefinedNodeChartSpec.{u} fam)
    {F : Type u} [Field F] [CharP F p] [PerfectField F] [Algebra k₁ F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [HenselianLocalRing (ValRing v)]
    (h₀ : ∀ c : k₁, algebraMap k₁ F c ∈ ValRing v)
    (r : fam.Idx)
    (P : letI : Algebra k₁ (ValRing v) :=
        (RingHom.codRestrict (algebraMap k₁ F) (ValRing v).toSubring h₀).toAlgebra
      (fam.refinedChart r).Point (ValRing v))
    (k : Fin R) (γ : Γ₀ˣ) : Γ₀ :=
  windowedAnnulusVal v N (spec.coeffVal (ValRing v) h₀ r P k) γ

/-- **Coincidence of `v_D^{(N)}` with the true Gauss valuation `v_η` in rank 1** (immediate from
Lemma 3.7(1), `paper.tex` line 378). -/
theorem windowedDiscVal_eq_v_eta {L : Type u} [Field L] {v : Valuation L ℝ≥0} {N : ℕ}
    (D : BerkovichDiscData.{u} v N) :
    windowedDiscVal v N D.taylorCoeff = D.v_eta D.h :=
  (lemma_3_7_window_disc D).2.symm

/-- **Coincidence of `v_γ^{(N)}` with the true annulus Gauss valuation in rank 1** (immediate from
Lemma 3.7(2), `paper.tex` line 378): for every real `γ ∈ (0, -log(v π_q))`, `windowedAnnulusValAdd`
equals the global minimum of `addValReal v (a_n) + n * γ` over all `n ∈ ℤ`. -/
theorem windowedAnnulusValAdd_eq_min {L : Type u} [Field L] {v : Valuation L ℝ≥0} {N : ℕ}
    (A : BerkovichAnnulusData.{u} v N) {γ : ℝ} (hγ0 : 0 < γ)
    (hγL : γ < -Real.log (v A.pi_q : ℝ)) :
    ∃ n₀ : ℤ, n₀.natAbs ≤ N ∧ A.laurentCoeff n₀ ≠ 0 ∧
      windowedAnnulusValAdd v N A.laurentCoeff γ =
        ((annulusWeight v A.laurentCoeff γ n₀ : ℝ) : WithTop ℝ) ∧
      ∀ n : ℤ,
        windowedAnnulusValAdd v N A.laurentCoeff γ ≤
          addValReal v (A.laurentCoeff n) + (((n : ℝ) * γ : ℝ) : WithTop ℝ) := by
  obtain ⟨⟨n₀, hn₀_ne, hn₀_min⟩, hbound⟩ := lemma_3_7_window_annulus A hγ0 hγL
  have hn₀_le : n₀.natAbs ≤ N := hbound n₀ hn₀_ne hn₀_min
  have hn₀_mem : n₀ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hterm_eq : ∀ n : ℤ, A.laurentCoeff n ≠ 0 →
      addValReal v (A.laurentCoeff n) + (((n : ℝ) * γ : ℝ) : WithTop ℝ) =
        ((annulusWeight v A.laurentCoeff γ n : ℝ) : WithTop ℝ) := by
    intro n hn
    rw [addValReal_ne_zero v hn]
    rfl
  have hwin_eq : windowedAnnulusValAdd v N A.laurentCoeff γ =
      ((annulusWeight v A.laurentCoeff γ n₀ : ℝ) : WithTop ℝ) := by
    apply le_antisymm
    · calc
        windowedAnnulusValAdd v N A.laurentCoeff γ
          ≤ addValReal v (A.laurentCoeff n₀) + (((n₀ : ℝ) * γ : ℝ) : WithTop ℝ) :=
            Finset.inf_le hn₀_mem
        _ = ((annulusWeight v A.laurentCoeff γ n₀ : ℝ) : WithTop ℝ) := hterm_eq n₀ hn₀_ne
    · refine Finset.le_inf fun n _ => ?_
      by_cases hn : A.laurentCoeff n = 0
      · rw [hn, addValReal_zero, WithTop.top_add]; exact le_top
      · rw [hterm_eq n hn]
        exact WithTop.coe_le_coe.mpr (hn₀_min n hn)
  refine ⟨n₀, hn₀_le, hn₀_ne, hwin_eq, fun n => ?_⟩
  rw [hwin_eq]
  by_cases hn : A.laurentCoeff n = 0
  · rw [hn, addValReal_zero, WithTop.top_add]; exact le_top
  · rw [hterm_eq n hn]
    exact WithTop.coe_le_coe.mpr (hn₀_min n hn)

end WindowedValuations

/-! ### Part 4: Unique `p^E`-th Roots, Chevalley Extension, and Proposition 3.9 (`prop:transfer`) -/

section TransferPrinciple

/-- In any perfect field `F` of prime characteristic `p`, every element `y : F` has a **unique**
`p^E`-th root `x : F` (`x ^ (p ^ E) = y`). -/
theorem existsUnique_pow_char_pow_eq (p : ℕ) [Fact p.Prime] (E : ℕ)
    {F : Type u} [Field F] [CharP F p] [PerfectField F] (y : F) :
    ∃! x : F, x ^ (p ^ E) = y := by
  have _ : PerfectRing F p := PerfectField.toPerfectRing p
  have hbij : Function.Bijective (iterateFrobenius F p E) := bijective_iterateFrobenius F p E
  obtain ⟨x, hx⟩ := hbij.2 y
  refine ⟨x, ?_, ?_⟩
  · simpa [iterateFrobenius_def] using hx
  · intro z hz
    apply hbij.1
    simpa [iterateFrobenius_def] using hz.trans hx.symm

/-- The unique `p^E`-th root `y^{1/p^E}` in a perfect field `F` of characteristic `p`. -/
def invFrobPow (p : ℕ) [Fact p.Prime] (E : ℕ) {F : Type u} [Field F] [CharP F p] [PerfectField F]
    (y : F) : F :=
  (existsUnique_pow_char_pow_eq p E y).choose

@[simp]
theorem invFrobPow_pow (p : ℕ) [Fact p.Prime] (E : ℕ) {F : Type u} [Field F] [CharP F p]
    [PerfectField F] (y : F) :
    (invFrobPow p E y) ^ (p ^ E) = y :=
  (existsUnique_pow_char_pow_eq p E y).choose_spec.1

theorem pow_invFrobPow_eq (p : ℕ) [Fact p.Prime] (E : ℕ) {F : Type u} [Field F] [CharP F p]
    [PerfectField F] {x y : F} (h : x ^ (p ^ E) = y) :
    x = invFrobPow p E y :=
  (existsUnique_pow_char_pow_eq p E y).choose_spec.2 x h

/-- Unique `p^E`-th roots commute with arbitrary ring homomorphisms between perfect fields of
characteristic `p`. -/
theorem map_invFrobPow (p : ℕ) [Fact p.Prime] (E : ℕ)
    {F : Type u} [Field F] [CharP F p] [PerfectField F]
    {K : Type v} [Field K] [CharP K p] [PerfectField K]
    (f : F →+* K) (y : F) :
    f (invFrobPow p E y) = invFrobPow p E (f y) := by
  apply pow_invFrobPow_eq p E
  rw [← map_pow, invFrobPow_pow]

/-- **Exact rational evaluation of node Laurent coefficients (`paper.tex` Prop 3.4(1) & Rem 3.5)**:
In any perfect Henselian valued field `(F, v)` of characteristic `p` (arbitrary rank), for any
`P ∈ 𝒱'_r(𝒪_F)` with `0 < v(τ(P)) < 1` (i.e. `τ(P) ∈ 𝔪_F \ {0}`), the Laurent coefficient
`a_n(h_k)(P)` equals the unique `p^E`-th root in `F` of the rational evaluation
`Ã_{k,n}(P) / τ(P)^{m₀ p^E}` (with `m₀ = 0` in Prop 3.4 and `m₀ = 1` in v5 Remark 3.5). -/
theorem coeffVal_eq_invFrobPow_div {p : ℕ} [Fact p.Prime] {k₁ : Type} [Field k₁] [Fintype k₁]
    [CharP k₁ p] {V : AffineChart k₁} {τ : MvPolynomial (Fin V.ambientDim) k₁} {R N m₀ : ℕ}
    {fam : RefinedNodeChartFamily p V τ R N m₀} (spec : RefinedNodeChartSpec.{u} fam)
    {F : Type u} [Field F] [CharP F p] [PerfectField F] [Algebra k₁ F]
    (𝒪 : ValuationSubring F) [HenselianLocalRing 𝒪]
    (h₀ : ∀ c : k₁, algebraMap k₁ F c ∈ 𝒪)
    (r : fam.Idx)
    (P : letI : Algebra k₁ 𝒪 :=
        (RingHom.codRestrict (algebraMap k₁ F) 𝒪.toSubring h₀).toAlgebra
      (fam.refinedChart r).Point 𝒪)
    (k : Fin R) (n : ℤ) (hn : n.natAbs ≤ N)
    (hτ_ne : letI : Algebra k₁ 𝒪 :=
        (RingHom.codRestrict (algebraMap k₁ F) 𝒪.toSubring h₀).toAlgebra
      (((fam.refinedChart r).evalReg (fam.tauRefined r) P : 𝒪) : F) ≠ 0)
    (hτ_mem : letI : Algebra k₁ 𝒪 :=
        (RingHom.codRestrict (algebraMap k₁ F) 𝒪.toSubring h₀).toAlgebra
      ((fam.refinedChart r).evalReg (fam.tauRefined r) P : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪) :
    letI : Algebra k₁ 𝒪 :=
      (RingHom.codRestrict (algebraMap k₁ F) 𝒪.toSubring h₀).toAlgebra
    spec.coeffVal 𝒪 h₀ r P k n =
      invFrobPow p fam.frobExp
        ((((fam.refinedChart r).evalReg (fam.A_tilde r k n hn) P : 𝒪) : F) /
          ((((fam.refinedChart r).evalReg (fam.tauRefined r) P : 𝒪) : F) ^ (m₀ * p ^ fam.frobExp))) := by
  let _ : Algebra k₁ 𝒪 :=
    (RingHom.codRestrict (algebraMap k₁ F) 𝒪.toSubring h₀).toAlgebra
  apply pow_invFrobPow_eq p fam.frobExp
  have heq := spec.coeffVal_pow_eq 𝒪 h₀ r P k n hn hτ_ne hτ_mem
  rw [mul_pow, ← pow_mul] at heq
  have hpow_ne : (((fam.refinedChart r).evalReg (fam.tauRefined r) P : 𝒪) : F) ^ (m₀ * p ^ fam.frobExp) ≠ 0 :=
    pow_ne_zero _ hτ_ne
  exact eq_div_of_mul_eq hpow_ne (by rw [mul_comm]; exact heq)

/-- Helper: Extending a proper valuation subring `𝒪` of `F` to `AlgebraicClosure F` via
Chevalley's theorem (`IsLocalRing.exists_factor_valuationRing`) yields a genuine `LvalPure`
embedding into an `ACVFModel p`. -/
theorem exists_lvalPureEmbedding_acvf_of_ne_top (p : ℕ) [Fact p.Prime]
    {F : Type u} [Field F] [CharP F p] (𝒪 : ValuationSubring F) (hne : 𝒪 ≠ ⊤) :
    ∃ (M : ACVFModel.{u} p),
      Nonempty (@FirstOrder.Language.Embedding LvalPure F M.Carrier
        (lvalPureStructureOfSubring 𝒪) M.toLvalPureStructure) := by
  let f : 𝒪 →+* AlgebraicClosure F := (algebraMap F (AlgebraicClosure F)).comp 𝒪.subtype
  obtain ⟨A, hA_sub, hA_loc⟩ := IsLocalRing.exists_factor_valuationRing f
  have hdom : ∀ x : F, x ∈ 𝒪 ↔ algebraMap F (AlgebraicClosure F) x ∈ A := by
    intro x
    constructor
    · intro hx
      exact hA_sub ⟨x, hx⟩
    · intro hAx
      by_contra hx
      have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ 𝒪.zero_mem)
      have hxinv : x⁻¹ ∈ 𝒪 := (ValuationSubring.mem_or_inv_mem 𝒪 x).resolve_left hx
      have hnot_unit : ¬ IsUnit (⟨x⁻¹, hxinv⟩ : 𝒪) := by
        intro hu
        obtain ⟨u, hu_eq⟩ := hu
        have h1 : ((u : 𝒪) : F) * ((↑u⁻¹ : 𝒪) : F) = 1 := by
          exact_mod_cast congrArg (fun z : 𝒪 => (z : F)) (Units.mul_inv u)
        have h2 : ((u : 𝒪) : F) = x⁻¹ := congrArg (fun z : 𝒪 => (z : F)) hu_eq
        rw [h2] at h1
        have huinv : ((↑u⁻¹ : 𝒪) : F) = x := ((inv_mul_eq_one₀ hx0).mp h1).symm
        exact hx (huinv ▸ (↑u⁻¹ : 𝒪).2)
      have hunit_A : IsUnit (f.codRestrict A.toSubring hA_sub ⟨x⁻¹, hxinv⟩) := by
        rw [isUnit_iff_exists_inv]
        refine ⟨⟨algebraMap F (AlgebraicClosure F) x, hAx⟩, ?_⟩
        apply Subtype.ext
        change algebraMap F (AlgebraicClosure F) x⁻¹ * algebraMap F (AlgebraicClosure F) x = 1
        rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
      exact hnot_unit (hA_loc.map_nonunit _ hunit_A)
  have hA_ne : A ≠ ⊤ := by
    intro htop
    apply hne
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    exact (hdom x).mpr (by rw [htop]; trivial)
  have _ : CharP (AlgebraicClosure F) p :=
    (RingHom.charP_iff_charP (algebraMap F (AlgebraicClosure F)) p).mp inferInstance
  let M : ACVFModel.{u} p :=
    { Carrier := AlgebraicClosure F
      valRing := A
      nontrivial_valRing := hA_ne }
  exact ⟨M, ⟨lvalPureEmbedding 𝒪 A (algebraMap F (AlgebraicClosure F)) hdom⟩⟩

/-- **Universal embedding into `ACVF_{p,p}`**: **Every** valued field `(F, 𝒪)` of characteristic `p`
(arbitrary rank, whether `𝒪` is nontrivial or trivial!) embeds as an `LvalPure`-substructure into
an `ACVFModel.{u} p`. -/
theorem exists_lvalPureEmbedding_acvf (p : ℕ) [Fact p.Prime]
    {F : Type u} [Field F] [CharP F p] (𝒪 : ValuationSubring F) :
    ∃ (M : ACVFModel.{u} p),
      Nonempty (@FirstOrder.Language.Embedding LvalPure F M.Carrier
        (lvalPureStructureOfSubring 𝒪) M.toLvalPureStructure) := by
  by_cases hne : 𝒪 ≠ ⊤
  · exact exists_lvalPureEmbedding_acvf_of_ne_top p 𝒪 hne
  · push Not at hne
    classical
    let vRat := RatFunc.inftyValuation F
    have hRat_ne : ValRing vRat ≠ ⊤ := valRing_ne_top_of_isNontrivial vRat
    have _ : CharP (RatFunc F) p :=
      (RingHom.charP_iff_charP (algebraMap F (RatFunc F)) p).mp inferInstance
    obtain ⟨M, ⟨e₂⟩⟩ := exists_lvalPureEmbedding_acvf_of_ne_top p (ValRing vRat) hRat_ne
    have hdom₁ : ∀ x : F, x ∈ 𝒪 ↔ algebraMap F (RatFunc F) x ∈ ValRing vRat := by
      intro x
      rw [hne]
      simp only [ValuationSubring.mem_top, true_iff]
      change vRat (RatFunc.C x) ≤ 1
      by_cases hx : x = 0
      · simp [hx]
      · simp [vRat, RatFunc.inftyValuation.C F hx]
    let e₁ := lvalPureEmbedding 𝒪 (ValRing vRat) (algebraMap F (RatFunc F)) hdom₁
    let _ := lvalPureStructureOfSubring 𝒪
    let _ := lvalPureStructureOfSubring (ValRing vRat)
    let _ := M.toLvalPureStructure
    exact ⟨M, ⟨e₂.comp e₁⟩⟩

/-- **Proposition 3.9(A) (`prop:transfer`, pure universal `ℒ_val`-transfer)**:
If a universal `LvalPure`-sentence `φ` holds in every complete algebraically closed valued field
of rank one and characteristic `p` (`CompleteRankOneACVF p`), then `φ` holds in **every** valued
field `(F, v)` of characteristic `p` (arbitrary rank). -/
theorem prop_3_9_universal_transfer {p : ℕ} [Fact p.Prime]
    (hACVF : ACVFCompleteness.{u} p)
    (φ : LvalPure.Sentence) (hφ : φ.IsUniversal)
    (hRank1 : ∀ M : CompleteRankOneACVF.{u} p,
      letI : LvalPure.Structure M.Carrier := M.toACVFModel.toLvalPureStructure
      M.Carrier ⊨ φ)
    {F : Type u} [Field F] [CharP F p]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) :
    letI := lvalPureStructure v
    F ⊨ φ := by
  obtain ⟨C⟩ := hACVF.exists_completeRankOne
  have hC : letI := C.toACVFModel.toLvalPureStructure; C.toACVFModel.Carrier ⊨ φ := hRank1 C
  obtain ⟨M, ⟨emb⟩⟩ := exists_lvalPureEmbedding_acvf p (ValRing v)
  have hM : letI := M.toLvalPureStructure; M.Carrier ⊨ φ :=
    (hACVF.elementarilyEquivalent C.toACVFModel M φ).mp hC
  let _ := lvalPureStructure v
  let _ := M.toLvalPureStructure
  have hreal := hφ.realize_embedding emb (v := default) (xs := default)
  have hM' : FirstOrder.Language.BoundedFormula.Realize φ
      (emb ∘ (default : Empty → F)) (emb ∘ (default : Fin 0 → F)) := by
    change FirstOrder.Language.BoundedFormula.Realize φ default default at hM
    rwa [Subsingleton.elim (emb ∘ (default : Empty → F)) default,
         Subsingleton.elim (emb ∘ (default : Fin 0 → F)) default]
  exact hreal hM'

/-- **Proposition 3.9(B) (`prop:transfer`, full coefficient-function transfer matching v5 `paper.tex`
lines 382–388)**:
Let `fam` be a refined nodal chart family (`m₀ = 0` from Proposition 3.4 or `m₀ = 1` from v5
Remark 3.5) with `spec : RefinedNodeChartSpec fam`, and let `θ(y, P, a)` be a quantifier-free
`LvalPure`-formula in free parameters `y`, chart coordinates `P`, and Laurent coefficient values
`a = (a_n(h_k)(P))`. Suppose that in every complete algebraically closed rank-1 valued field of
characteristic `p`, `θ(y, P, a)` holds whenever `P` satisfies the chart equations with
`τ(P) ∈ 𝔪 \ {0}` and `a` satisfies the defining polynomial equation
`τ(P)^{m₀ p^E} * a^{p^E} = Ã_{k,n}(P)` (encoded as a universal `LvalPure`-sentence `Φ`).
Then in **every** perfect Henselian valued field `(F, v)` of characteristic `p` (arbitrary rank),
for every `y` and every `P ∈ 𝒱'_r(𝒪_F)` with `0 < v(τ(P)) < 1`, the actual coefficient value
`a_n(h_k)(P) = invFrobPow p E (Ã_{k,n}(P) / τ(P)^{m₀ p^E}) = spec.coeffVal (ValRing v) h₀ r P k n`
satisfies `θ(y, P, a)` in `F`. -/
theorem prop_3_9_transfer_with_coeffs {p : ℕ} [Fact p.Prime]
    (hACVF : ACVFCompleteness.{u} p)
    {k₁ : Type} [Field k₁] [Fintype k₁] [CharP k₁ p]
    {V : AffineChart k₁} {τ : MvPolynomial (Fin V.ambientDim) k₁} {R N m₀ : ℕ}
    {fam : RefinedNodeChartFamily p V τ R N m₀} (spec : RefinedNodeChartSpec.{u} fam)
    {q_vars : ℕ}
    (r : fam.Idx) (k : Fin R) (n : ℤ) (hn : n.natAbs ≤ N)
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
        (spec.coeffVal (ValRing v) h₀ r P k n)) := by
  let _ : Algebra k₁ (ValRing v) :=
    (RingHom.codRestrict (algebraMap k₁ F) (ValRing v).toSubring h₀).toAlgebra
  have hτ_ne : (((fam.refinedChart r).evalReg (fam.tauRefined r) P : ValRing v) : F) ≠ 0 :=
    v.ne_zero_iff.mp (ne_of_gt hτ_pos)
  have hτ_max : ((fam.refinedChart r).evalReg (fam.tauRefined r) P : ValRing v) ∈ MaxIdeal v :=
    (mem_maxIdeal_iff v _).mpr hτ_lt
  have hne_top : ValRing v ≠ ⊤ := by
    have _ : v.IsNontrivial :=
      ⟨(((fam.refinedChart r).evalReg (fam.tauRefined r) P : ValRing v) : F),
        ne_of_gt hτ_pos, ne_of_lt hτ_lt⟩
    exact valRing_ne_top_of_isNontrivial v
  let fVal : ValRing v →+* AlgebraicClosure F :=
    (algebraMap F (AlgebraicClosure F)).comp (ValRing v).subtype
  obtain ⟨A, hA_sub, hA_loc⟩ := IsLocalRing.exists_factor_valuationRing fVal
  have hdom : ∀ x : F, x ∈ ValRing v ↔ algebraMap F (AlgebraicClosure F) x ∈ A := by
    intro x
    constructor
    · intro hx; exact hA_sub ⟨x, hx⟩
    · intro hAx
      by_contra hx
      have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ (ValRing v).zero_mem)
      have hxinv : x⁻¹ ∈ ValRing v := (ValuationSubring.mem_or_inv_mem (ValRing v) x).resolve_left hx
      have hnot_unit : ¬ IsUnit (⟨x⁻¹, hxinv⟩ : ValRing v) := by
        intro hu
        obtain ⟨u, hu_eq⟩ := hu
        have h1 : ((u : ValRing v) : F) * ((↑u⁻¹ : ValRing v) : F) = 1 := by
          exact_mod_cast congrArg (fun z : ValRing v => (z : F)) (Units.mul_inv u)
        have h2 : ((u : ValRing v) : F) = x⁻¹ := congrArg (fun z : ValRing v => (z : F)) hu_eq
        rw [h2] at h1
        have huinv : ((↑u⁻¹ : ValRing v) : F) = x := ((inv_mul_eq_one₀ hx0).mp h1).symm
        exact hx (huinv ▸ (↑u⁻¹ : ValRing v).2)
      have hunit_A : IsUnit (fVal.codRestrict A.toSubring hA_sub ⟨x⁻¹, hxinv⟩) := by
        rw [isUnit_iff_exists_inv]
        refine ⟨⟨algebraMap F (AlgebraicClosure F) x, hAx⟩, ?_⟩
        apply Subtype.ext
        change algebraMap F (AlgebraicClosure F) x⁻¹ * algebraMap F (AlgebraicClosure F) x = 1
        rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
      exact hnot_unit (hA_loc.map_nonunit _ hunit_A)
  have hA_ne : A ≠ ⊤ := by
    intro htop; apply hne_top; ext x
    simp only [ValuationSubring.mem_top, iff_true]
    exact (hdom x).mpr (by rw [htop]; trivial)
  have _ : CharP (AlgebraicClosure F) p :=
    (RingHom.charP_iff_charP (algebraMap F (AlgebraicClosure F)) p).mp inferInstance
  let M : ACVFModel.{u} p :=
    { Carrier := AlgebraicClosure F
      valRing := A
      nontrivial_valRing := hA_ne }
  obtain ⟨C⟩ := hACVF.exists_completeRankOne
  have hM_Phi : letI := M.toLvalPureStructure; M.Carrier ⊨ Φ :=
    (hACVF.elementarilyEquivalent C.toACVFModel M Φ).mp (hRank1 C)
  let _ : Algebra k₁ M.Carrier := Algebra.compHom M.Carrier (algebraMap k₁ F)
  have h₀M : ∀ c : k₁, algebraMap k₁ M.Carrier c ∈ M.valRing := fun c => (hdom _).mp (h₀ c)
  let _ : Algebra k₁ M.valRing :=
    (RingHom.codRestrict (algebraMap k₁ M.Carrier) M.valRing.toSubring h₀M).toAlgebra
  let φVal : ValRing v →ₐ[k₁] M.valRing :=
    { toRingHom := fVal.codRestrict M.valRing.toSubring hA_sub
      commutes' := fun _ => Subtype.ext rfl }
  let PM : (fam.refinedChart r).Point M.valRing := (fam.refinedChart r).mapPoint φVal P
  let aF : F := spec.coeffVal (ValRing v) h₀ r P k n
  let aM : M.Carrier := algebraMap F M.Carrier aF
  have hτM_eq : (((fam.refinedChart r).evalReg (fam.tauRefined r) PM : M.valRing) : M.Carrier) =
      algebraMap F M.Carrier (((fam.refinedChart r).evalReg (fam.tauRefined r) P : ValRing v) : F) := by
    rw [AffineChart.evalReg_mapPoint φVal (fam.tauRefined r) P]
    rfl
  have hAM_eq : (((fam.refinedChart r).evalReg (fam.A_tilde r k n hn) PM : M.valRing) : M.Carrier) =
      algebraMap F M.Carrier (((fam.refinedChart r).evalReg (fam.A_tilde r k n hn) P : ValRing v) : F) := by
    rw [AffineChart.evalReg_mapPoint φVal (fam.A_tilde r k n hn) P]
    rfl
  have hτM_ne : (((fam.refinedChart r).evalReg (fam.tauRefined r) PM : M.valRing) : M.Carrier) ≠ 0 := by
    rw [hτM_eq]
    exact (map_ne_zero_iff _ (algebraMap F M.Carrier).injective).mpr hτ_ne
  have hτM_max : ((fam.refinedChart r).evalReg (fam.tauRefined r) PM : M.valRing) ∈
      IsLocalRing.maximalIdeal M.valRing := by
    rw [AffineChart.evalReg_mapPoint φVal (fam.tauRefined r) P]
    rw [IsLocalRing.mem_maximalIdeal] at hτ_max ⊢
    intro hu
    exact hτ_max (hA_loc.map_nonunit _ hu)
  have hpowM : ((((fam.refinedChart r).evalReg (fam.tauRefined r) PM : M.valRing) : M.Carrier) ^
        (m₀ * p ^ fam.frobExp)) * aM ^ (p ^ fam.frobExp) =
      (((fam.refinedChart r).evalReg (fam.A_tilde r k n hn) PM : M.valRing) : M.Carrier) := by
    rw [hτM_eq, hAM_eq]
    have hF := spec.coeffVal_pow_eq (ValRing v) h₀ r P k n hn hτ_ne hτ_max
    rw [mul_pow, ← pow_mul] at hF
    have hmap := congrArg (algebraMap F M.Carrier) hF
    simpa only [aM, aF, map_mul, map_pow] using hmap
  have hθM := hΦ_spec M h₀M hM_Phi (fun i => algebraMap F M.Carrier (y i)) PM aM hτM_ne hτM_max hpowM
  let emb := lvalPureEmbedding (ValRing v) M.valRing (algebraMap F M.Carrier) hdom
  let _ := lvalPureStructure v
  let _ := M.toLvalPureStructure
  rw [← hθ_qf.realize_embedding emb]
  have hvec : emb ∘ Fin.snoc (Fin.append y (fun i => ((P.1 i : ValRing v) : F))) aF =
      Fin.snoc (Fin.append (fun i => algebraMap F M.Carrier (y i))
        (fun i => ((PM.1 i : M.valRing) : M.Carrier))) aM := by
    funext idx
    refine Fin.lastCases ?_ ?_ idx
    · simp only [Function.comp_apply, Fin.snoc_last]; rfl
    · intro j
      simp only [Function.comp_apply, Fin.snoc_castSucc]
      refine Fin.addCases ?_ ?_ j
      · intro i; simp only [Fin.append_left]; rfl
      · intro i; simp only [Fin.append_right]; rfl
  rw [hvec]
  convert hθM using 1

end TransferPrinciple

end MVLean.Research.PerfectHullMonograph
