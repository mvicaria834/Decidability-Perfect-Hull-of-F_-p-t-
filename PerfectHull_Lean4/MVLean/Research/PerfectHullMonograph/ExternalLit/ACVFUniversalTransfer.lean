/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.PerfectHullMonograph.ExternalLiterature
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Basic.Countable.Small
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.MinimalAxioms

/-!
# Completeness of `ACVF_{p,p}` (Robinson 1956) and Complete Rank-1 Model

This module proves and instantiates `ACVFCompleteness.{u} p` from
`MVLean.Research.PerfectHullMonograph.ExternalLiterature` with zero `sorry` and zero custom axioms:

1. **Complete rank-1 model of `ACVF_{p,p}` (`completeRankOneACVF`)**:
   Constructs `L_hat = UniformSpace.Completion (AlgebraicClosure (LaurentSeries (ZMod p)))`,
   proves it is perfect (limit of `p`-th roots in a dense algebraically closed subfield) and
   algebraically closed (characteristic-`p` Krasner approximation), and lifts to universe `u`.
2. **Non-principal ultrapowers and `ℵ₁`-saturation**:
   Builds a non-principal ultrapower `M* = M^ℕ / 𝒰` of any `ACVFModel.{u} p`, shows it is an
   `ACVFModel.{u} p` elementarily equivalent to `M` via Mathlib's Łoś theorem, and proves
   countable saturation (`ultrapower_countable_sat`).
3. **Conjugacy of valuation extensions on countable algebraic closures**:
   Proves incomparability of valuation rings on algebraic extensions, pigeonhole separation for
   valuation rings, conjugacy on finite normal extensions via `minpoly.exists_algEquiv_of_root'`,
   and lifting to countable algebraic closures via König's lemma.
4. **Robinson completeness of `ACVF_{p,p}` (`acvfCompleteness`)**:
   Constructs a back-and-forth system of valued-field isomorphisms between countable algebraically
   closed subfields of `M₁*` and `M₂*` using finite Swiss-cheese realization + `ℵ₁`-saturation +
   algebraic-closure conjugacy, establishing `M₁ ⊨ φ ↔ M₂ ⊨ φ` for every `LvalPure.Sentence φ`.
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph.ExternalLit.ACVF

open MVLean.Research.PerfectHullMonograph
open MVLean.Algebra.ValuedFields
open FirstOrder FirstOrder.Language Polynomial Filter
open scoped NNReal LaurentSeries

universe u v

/-! ### Section 1: Complete Rank-1 Model of `ACVF_{p,p}` -/

section CompleteRankOneModel

variable (p : ℕ) [hp : Fact p.Prime]

/-- Monotone group-with-zero embedding `WithZero (Multiplicative ℤ) →*₀ ℝ≥0` sending
`exp n ↦ (2 : ℝ≥0) ^ n`. -/
private def zpowTwoHom : WithZero (Multiplicative ℤ) →*₀ ℝ≥0 where
  toFun a :=
    if a = 0 then 0 else (2 : ℝ≥0) ^ (WithZero.log a)
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        simp only [ha, hb, hab, ↓reduceIte, WithZero.log_mul ha hb]
        exact zpow_add₀ (by norm_num : (2 : ℝ≥0) ≠ 0) _ _

private lemma zpowTwoHom_strictMono : StrictMono zpowTwoHom := by
  intro a b hab
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := ne_of_gt hab
    simp only [zpowTwoHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, ↓reduceIte, hb]
    exact zpow_pos (by norm_num : (0 : ℝ≥0) < 2) _
  · have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hab)
    simp only [zpowTwoHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, ha, hb, ↓reduceIte]
    have hlog : WithZero.log a < WithZero.log b := by
      have ha' := WithZero.exp_log ha
      have hb' := WithZero.exp_log hb
      rw [← ha', ← hb'] at hab
      exact WithZero.exp_lt_exp.mp hab
    exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ≥0) < 2) hlog

private abbrev BaseField (p : ℕ) [Fact p.Prime] := LaurentSeries (ZMod p)
private abbrev AlgClBase (p : ℕ) [Fact p.Prime] := AlgebraicClosure (BaseField p)

/-- Rank-one valuation witness on `LaurentSeries (ZMod p)`. -/
private local instance instRankOneLaurentSeriesZMod :
    Valuation.RankOne (Valued.v : Valuation (BaseField p) (WithZero (Multiplicative ℤ))) where
  hom' := zpowTwoHom.comp MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := zpowTwoHom_strictMono.comp MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    refine ⟨HahnSeries.single 1 (1 : ZMod p), ?_, ?_⟩
    · rw [LaurentSeries.valuation_single_zpow]
      exact WithZero.exp_ne_zero
    · rw [LaurentSeries.valuation_single_zpow]
      intro h
      simp at h

private local instance instCharPBase : CharP (BaseField p) p :=
  (RingHom.charP_iff_charP (HahnSeries.C (R := ZMod p) (Γ := ℤ)) p).mp inferInstance

private local instance instNontrivNormBase : NontriviallyNormedField (BaseField p) :=
  Valued.toNontriviallyNormedField (BaseField p) (WithZero (Multiplicative ℤ))

private local instance instUltraBase : IsUltrametricDist (BaseField p) :=
  ⟨fun x y z => by
    refine (Valuation.norm_add_le
      (Valued.v : Valuation (BaseField p) (WithZero (Multiplicative ℤ))) (x - y) (y - z)).trans_eq' ?_
    simp only [sub_add_sub_cancel]; rfl⟩

private local instance instAlgBaseAlgCl : Algebra (BaseField p) (AlgClBase p) := inferInstance

private local instance instIsAlgAlgCl : Algebra.IsAlgebraic (BaseField p) (AlgClBase p) :=
  AlgebraicClosure.isAlgebraic _

private local instance instNormAlgCl : NormedField (AlgClBase p) :=
  spectralNorm.normedField (BaseField p) (AlgClBase p)

private local instance instNontrivNormAlgCl : NontriviallyNormedField (AlgClBase p) :=
  spectralNorm.nontriviallyNormedField (BaseField p) (AlgClBase p)

private local instance instNormAlgAlgCl : NormedAlgebra (BaseField p) (AlgClBase p) :=
  spectralNorm.normedAlgebra (BaseField p) (AlgClBase p)

private local instance instUltraAlgCl : IsUltrametricDist (AlgClBase p) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := BaseField p) (L := AlgClBase p))

private local instance instCharPAlgCl : CharP (AlgClBase p) p :=
  (RingHom.charP_iff_charP (algebraMap (BaseField p) (AlgClBase p)) p).mp (instCharPBase p)

private local instance instUniformContinuousConstSMul :
    UniformContinuousConstSMul (BaseField p) (AlgClBase p) :=
  uniformContinuousConstSMul_of_continuousConstSMul (BaseField p) (AlgClBase p)

private local instance instValuedAlgCl : Valued (AlgClBase p) ℝ≥0 := NormedField.toValued

private abbrev CompleteAlgCl (p : ℕ) [Fact p.Prime] :=
  UniformSpace.Completion (AlgClBase p)

private local instance instValuedComplete : Valued (CompleteAlgCl p) ℝ≥0 :=
  Valued.valuedCompletion

private local instance instRankOneComplete :
    Valuation.RankOne (Valued.v : Valuation (CompleteAlgCl p) ℝ≥0) where
  hom' := MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := AlgClBase p)
    refine ⟨(x : CompleteAlgCl p), ?_, ?_⟩
    · change Valued.extensionValuation (x : CompleteAlgCl p) ≠ 0
      rw [Valued.extensionValuation_apply_coe]
      change (‖x‖₊ : ℝ≥0) ≠ 0
      intro h0
      have : ‖x‖ = 0 := by simpa using congrArg (fun r : ℝ≥0 => (r : ℝ)) h0
      linarith
    · change Valued.extensionValuation (x : CompleteAlgCl p) ≠ 1
      rw [Valued.extensionValuation_apply_coe]
      change (‖x‖₊ : ℝ≥0) ≠ 1
      intro h1
      have : ‖x‖ = 1 := by simpa using congrArg (fun r : ℝ≥0 => (r : ℝ)) h1
      linarith

private local instance instNormComplete : NormedField (CompleteAlgCl p) := inferInstance

private local instance instNontrivNormComplete : NontriviallyNormedField (CompleteAlgCl p) where
  non_trivial := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := AlgClBase p)
    exact ⟨(x : CompleteAlgCl p), by simpa using hx⟩

private local instance instUltraComplete : IsUltrametricDist (CompleteAlgCl p) :=
  IsUltrametricDist.of_normedAlgebra (BaseField p)

private local instance instCharPComplete : CharP (CompleteAlgCl p) p :=
  (RingHom.charP_iff_charP (algebraMap (AlgClBase p) (CompleteAlgCl p)) p).mp (instCharPAlgCl p)

/-- If `K` is an algebraically closed dense subfield of a complete normed field `L`
of characteristic `p`, then `L` is perfect. -/
private theorem perfectField_of_denseRange_algClosed {K L : Type*} [Field K] [CharP K p]
    [IsAlgClosed K] [NormedField L] [CompleteSpace L] [CharP L p] [Algebra K L]
    (hi : DenseRange (algebraMap K L)) : PerfectField L := by
  have : ExpChar L p := ExpChar.prime hp.out
  have hsurj : Function.Surjective (frobenius L p) := by
    intro x
    have hseq : ∀ n : ℕ, ∃ a : K, ‖algebraMap K L a - x‖ < (1 / 2 : ℝ) ^ n := by
      intro n
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
      obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp hi x ((1 / 2 : ℝ) ^ n) hpos
      exact ⟨a, by rwa [dist_eq_norm, norm_sub_rev] at ha⟩
    choose a ha using hseq
    have hroot : ∀ n : ℕ, ∃ b : K, b ^ p = a n := fun n =>
      IsAlgClosed.exists_pow_nat_eq (a n) hp.out.pos
    choose b hb using hroot
    have hca : CauchySeq (fun n => algebraMap K L (b n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hεp : 0 < ε ^ p / 2 := by positivity
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hεp (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have hsub_pow : (algebraMap K L (b m) - algebraMap K L (b n)) ^ p =
          algebraMap K L (a m) - algebraMap K L (a n) := by
        rw [sub_pow_char, ← map_pow, ← map_pow, hb m, hb n]
      have hnorm_pow : ‖algebraMap K L (b m) - algebraMap K L (b n)‖ ^ p =
          ‖algebraMap K L (a m) - algebraMap K L (a n)‖ := by
        rw [← norm_pow, hsub_pow]
      have hpow_le : ∀ k : ℕ, N ≤ k → (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N := fun k hk =>
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      have htri : ‖algebraMap K L (a m) - algebraMap K L (a n)‖ < ε ^ p := by
        calc ‖algebraMap K L (a m) - algebraMap K L (a n)‖
            = ‖(algebraMap K L (a m) - x) - (algebraMap K L (a n) - x)‖ := by ring_nf
          _ ≤ ‖algebraMap K L (a m) - x‖ + ‖algebraMap K L (a n) - x‖ := norm_sub_le _ _
          _ < (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ n := add_lt_add (ha m) (ha n)
          _ ≤ (1 / 2 : ℝ) ^ N + (1 / 2 : ℝ) ^ N := add_le_add (hpow_le m hm) (hpow_le n hn)
          _ < ε ^ p / 2 + ε ^ p / 2 := add_lt_add hN hN
          _ = ε ^ p := by ring
      rw [← hnorm_pow] at htri
      by_contra hge
      push Not at hge
      have : ε ^ p ≤ ‖algebraMap K L (b m) - algebraMap K L (b n)‖ ^ p :=
        pow_le_pow_left₀ hε.le hge p
      linarith
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hca
    refine ⟨y, ?_⟩
    change y ^ p = x
    have hy_pow : Tendsto (fun n => (algebraMap K L (b n)) ^ p) atTop (nhds (y ^ p)) :=
      (continuous_pow p).continuousAt.tendsto.comp hy
    have ha_tendsto : Tendsto (fun n => algebraMap K L (a n)) atTop (nhds x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      exact lt_of_lt_of_le (ha n) (le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) hN.le)
    have heq_fn : (fun n => (algebraMap K L (b n)) ^ p) = (fun n => algebraMap K L (a n)) := by
      ext n
      rw [← map_pow, hb n]
    rw [heq_fn] at hy_pow
    exact tendsto_nhds_unique hy_pow ha_tendsto
  have : PerfectRing L p := PerfectRing.ofSurjective L p hsurj
  exact PerfectRing.toPerfectField L p

/-- Characteristic-`p` Krasner transfer: if `K` is an algebraically closed dense subfield of a
complete ultrametric perfect nontrivially normed field `L`, then `L` is algebraically closed. -/
private theorem isAlgClosed_of_denseRange_perfect {K L : Type*} [Field K]
    [NontriviallyNormedField L] [CompleteSpace L] [PerfectField L] [IsUltrametricDist L]
    [Algebra K L] (hi : DenseRange (algebraMap K L)) [IsAlgClosed K] : IsAlgClosed L := by
  apply IsAlgClosed.of_exists_root
  intro f fmon firr
  have fnatdeg0 : f.natDegree ≠ 0 := (Irreducible.natDegree_pos firr).ne'
  let F := f.SplittingField
  let _ : NormedField F := spectralNorm.normedField L F
  let _ : NormedAlgebra L F := spectralNorm.normedAlgebra L F
  let a := rootOfSplits (SplittingField.splits f)
      (by simpa using degree_ne_of_natDegree_ne fnatdeg0)
  have fa0 : f.aeval a = 0 := by
    rw [← eval_map_algebraMap]
    exact eval_rootOfSplits (Polynomial.SplittingField.splits f)
      (by simpa using degree_ne_of_natDegree_ne fnatdeg0)
  classical
  let S : Finset F := {x ∈ (f.rootSet F).toFinset | x ≠ a}
  let δ : ℝ := if hS : S.Nonempty then Finset.min' (S.image fun x => ‖a - x‖)
      (Finset.image_nonempty.mpr hS) else 1
  have norm_sub_le : ∀ a' : F, IsConjRoot L a a' → a ≠ a' → δ ≤ ‖a - a'‖ := by
    intro a' conj ne
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · apply Finset.min'_le (S.image fun x => ‖a - x‖) (‖a - a'‖)
      apply Finset.mem_image_of_mem
      simp only [minpoly.eq_of_irreducible_of_monic firr fa0 fmon, Finset.mem_filter,
        Set.mem_toFinset, S]
      rw [← (isConjRoot_iff_mem_minpoly_rootSet ⟨f, fmon, fa0⟩)]
      exact ⟨conj, ne.symm⟩
    · simp only [ne_eq, Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
        Set.mem_toFinset, not_not, S] at hS
      rw [isConjRoot_iff_mem_minpoly_rootSet ⟨f, fmon, fa0⟩,
          ← minpoly.eq_of_irreducible_of_monic firr fa0 fmon] at conj
      exact (ne (hS conj).symm).elim
  have δpos : δ > 0 := by
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · simp only [gt_iff_lt, Finset.lt_min'_iff, Finset.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      rintro a' ha'
      simp only [Finset.mem_filter, Set.mem_toFinset, S] at ha'
      rw [norm_pos_iff, sub_ne_zero]
      exact ha'.2.symm
    · linarith
  have hε : (δ / (max ‖a‖ 1)) ^ f.natDegree / (f.natDegree + 1) > 0 := by positivity
  obtain ⟨g, gmon, gdeg, gcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hi fmon hε
  obtain ⟨b, hb, hab⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
      hε fa0 fmon (gmon.map _) (gdeg ▸ (g.natDegree_map _)) gcoeff
      (by simpa [Polynomial.map_map] using (IsAlgClosed.splits g).map ((algebraMap L F).comp _))
  have hab : ‖a - b‖ < δ := by
    rw [← Real.rpow_natCast, ← mul_comm_div, div_self, one_mul,
        ← Real.rpow_mul (div_pos δpos (by positivity)).le, mul_inv_cancel₀] at hab
    · simpa [mul_assoc, div_mul_cancel₀ _ (by positivity : (max ‖a‖ 1) > 0).ne'] using hab
    · simp [fnatdeg0]
    · positivity
  have bbot : b ∈ (⊥ : IntermediateField L F) := by
    rw [Polynomial.aroots_def, Splits.roots_map ((IsAlgClosed.splits g).map _),
        Multiset.mem_map] at hb
    obtain ⟨bCp, _, hbCp⟩ := hb
    rw [IntermediateField.mem_bot]
    exact ⟨bCp, hbCp⟩
  simp only [Polynomial.mem_roots', ne_eq, Polynomial.map_eq_zero, Polynomial.IsRoot.def,
    Polynomial.eval_map_algebraMap] at hb
  have abot : a ∈ (⊥ : IntermediateField L F) := by
    have masp : ((minpoly L a).map (algebraMap L F)).Splits := by
      simpa [minpoly.eq_of_irreducible_of_monic firr fa0 fmon] using
        (Polynomial.SplittingField.splits f)
    simpa [IntermediateField.adjoin_simple_eq_bot_iff.mpr bbot] using
      IsKrasner.krasner (PerfectField.separable_of_irreducible (minpoly.irreducible ⟨f, fmon, fa0⟩))
        masp ⟨(g.map _), gmon.map _, hb.2⟩
        (fun a' hconj hne => lt_of_lt_of_le hab (norm_sub_le a' hconj hne))
  obtain ⟨a₀, ha₀⟩ := IntermediateField.mem_bot.mp abot
  refine ⟨a₀, ?_⟩
  apply_fun algebraMap L F
  · rwa [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, ha₀, map_zero]
  · exact RingHom.injective _

private local instance instPerfectComplete : PerfectField (CompleteAlgCl p) :=
  perfectField_of_denseRange_algClosed p UniformSpace.Completion.denseRange_coe

private local instance instIsAlgClosedComplete : IsAlgClosed (CompleteAlgCl p) :=
  isAlgClosed_of_denseRange_perfect UniformSpace.Completion.denseRange_coe

/-- Concrete complete rank-1 model of `ACVF_{p,p}` in `Type 0`. -/
def completeRankOneACVF0 : CompleteRankOneACVF.{0} p where
  Carrier := CompleteAlgCl p
  val := NormedField.valuation
  instNontrivial := {
    exists_val_nontrivial := by
      obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := CompleteAlgCl p)
      refine ⟨x, ?_, ?_⟩
      · intro h0
        have : ‖x‖ = 0 := by
          simpa [NormedField.valuation_apply] using congrArg (fun r : ℝ≥0 => (r : ℝ)) h0
        linarith
      · intro h1
        have : ‖x‖ = 1 := by
          simpa [NormedField.valuation_apply] using congrArg (fun r : ℝ≥0 => (r : ℝ)) h1
        linarith }
  complete := by
    intro a ha
    have hca : CauchySeq a := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := ha ⟨ε, hε.le⟩ (by exact_mod_cast hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have hlt : ‖a m - a n‖₊ < ⟨ε, hε.le⟩ := hN m n hm hn
      exact NNReal.coe_lt_coe.mpr hlt
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hca
    refine ⟨x, fun ε hε => ?_⟩
    rw [Metric.tendsto_atTop] at hx
    obtain ⟨N, hN⟩ := hx (ε : ℝ) (by exact_mod_cast hε)
    refine ⟨N, fun n hn => ?_⟩
    have hlt := hN n hn
    rw [dist_eq_norm] at hlt
    exact NNReal.coe_lt_coe.mp hlt

/-- Universe-lifted `CompleteRankOneACVF.{u} p` via `ULift.{u}` of `completeRankOneACVF0 p`. -/
def completeRankOneACVF : CompleteRankOneACVF.{u} p :=
  let M0 := completeRankOneACVF0 p
  let e : ULift.{u} M0.Carrier ≃+* M0.Carrier := ULift.ringEquiv
  letI : CharP (ULift.{u} M0.Carrier) p :=
    (RingHom.charP_iff_charP e.toRingHom p).mpr M0.instCharP
  letI : IsAlgClosed (ULift.{u} M0.Carrier) := by
    apply IsAlgClosed.of_exists_root
    intro f _ hirr
    have hdeg : (f.map e.toRingHom).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective e.injective]
      intro h0
      have hnat : f.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      exact (Irreducible.natDegree_pos hirr).ne' hnat
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (f.map e.toRingHom) hdeg
    refine ⟨e.symm r, ?_⟩
    apply e.injective
    rw [map_zero]
    have hev : e (f.eval (e.symm r)) = (f.map e.toRingHom).eval (e (e.symm r)) := by
      rw [Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ f (RingHom.id _) e.toRingHom (e.symm r)).trans (by simp)
    rw [hev, e.apply_symm_apply]
    exact hr
  let v : Valuation (ULift.{u} M0.Carrier) ℝ≥0 := M0.val.comap e.toRingHom
  { Carrier := ULift.{u} M0.Carrier
    val := v
    instNontrivial := {
      exists_val_nontrivial := by
        obtain ⟨x, hx0, hx1⟩ := M0.instNontrivial.exists_val_nontrivial
        refine ⟨e.symm x, ?_, ?_⟩
        · change M0.val (e (e.symm x)) ≠ 0
          rwa [e.apply_symm_apply]
        · change M0.val (e (e.symm x)) ≠ 1
          rwa [e.apply_symm_apply] }
    complete := by
      intro a ha
      obtain ⟨x, hx⟩ := M0.complete (fun n => e (a n)) (fun ε hε => by
        obtain ⟨N, hN⟩ := ha ε hε
        refine ⟨N, fun m n hm hn => ?_⟩
        have h := hN m n hm hn
        change M0.val (e (a m - a n)) < ε at h
        rwa [map_sub] at h)
      refine ⟨e.symm x, fun ε hε => ?_⟩
      obtain ⟨N, hN⟩ := hx ε hε
      refine ⟨N, fun n hn => ?_⟩
      change M0.val (e (a n - e.symm x)) < ε
      rw [map_sub, e.apply_symm_apply]
      exact hN n hn }

theorem exists_completeRankOneACVF : Nonempty (CompleteRankOneACVF.{u} p) :=
  ⟨completeRankOneACVF p⟩

end CompleteRankOneModel

/-! ### Section 2: Non-Principal Ultrapowers, `ACVFModel` Structure, and `ℵ₁`-Saturation -/

section UltrapowerSaturation

/-- A fixed non-principal ultrafilter on `ℕ` (extending the cofinite filter). -/
def nonprincipalUltrafilterNat : Ultrafilter ℕ :=
  Ultrafilter.of (cofinite : Filter ℕ)

theorem tail_mem_nonprincipalUltrafilterNat (N : ℕ) :
    {k : ℕ | N ≤ k} ∈ (nonprincipalUltrafilterNat : Filter ℕ) := by
  apply Ultrafilter.of_le (cofinite : Filter ℕ)
  rw [mem_cofinite]
  have hsub : ({k : ℕ | N ≤ k}ᶜ : Set ℕ) ⊆ Set.Iio N := by
    intro k hk
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hk
    exact hk
  exact (Set.finite_lt_nat N).subset hsub

/-- Countable (`ℵ₁`) saturation for any non-principal ultrapower over `ℕ`. -/
theorem ultrapower_countable_sat {M : Type u} [Nonempty M]
    (𝒰 : Ultrafilter ℕ) (h𝒰 : ∀ N : ℕ, {k : ℕ | N ≤ k} ∈ (𝒰 : Filter ℕ))
    (Q : ℕ → ℕ → M → Prop)
    (hfin : ∀ N : ℕ, ∀ᶠ k in (𝒰 : Filter ℕ), ∃ x : M, ∀ i ≤ N, Q i k x) :
    ∃ c : ℕ → M, ∀ i : ℕ, ∀ᶠ k in (𝒰 : Filter ℕ), Q i k (c k) := by
  classical
  let T : ℕ → Set ℕ := fun N =>
    {k : ℕ | N ≤ k ∧ ∃ x : M, ∀ i ≤ N, Q i k x}
  have hT_mem : ∀ N : ℕ, T N ∈ (𝒰 : Filter ℕ) := fun N =>
    Filter.inter_mem (h𝒰 N) (hfin N)
  let c : ℕ → M := fun k =>
    if h0 : ∃ N ≤ k, ∃ x : M, ∀ i ≤ N, Q i k x then
      let S : Finset ℕ := (Finset.range (k + 1)).filter (fun N => ∃ x : M, ∀ i ≤ N, Q i k x)
      have hSne : S.Nonempty := by
        obtain ⟨N, hNk, hx⟩ := h0
        exact ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hNk), hx⟩⟩
      let Nmax := S.max' hSne
      have hNmax : ∃ x : M, ∀ i ≤ Nmax, Q i k x :=
        (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      Classical.choose hNmax
    else
      Classical.arbitrary M
  refine ⟨c, fun i => Filter.mem_of_superset (hT_mem i) (fun k hk => ?_)⟩
  rcases hk with ⟨hik, x, hx⟩
  have h0 : ∃ N ≤ k, ∃ y : M, ∀ j ≤ N, Q j k y := ⟨i, hik, x, hx⟩
  change Q i k (c k)
  simp only [c, h0, ↓reduceDIte]
  let S : Finset ℕ := (Finset.range (k + 1)).filter (fun N => ∃ y : M, ∀ j ≤ N, Q j k y)
  have hiS : i ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hik), x, hx⟩
  have hSne : S.Nonempty := ⟨i, hiS⟩
  have hle : i ≤ S.max' hSne := Finset.le_max' S i hiS
  have hspec := Classical.choose_spec (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  exact hspec i hle

/-- Underlying carrier of the ultrapower of `M` along `nonprincipalUltrafilterNat`. -/
abbrev UltraCarrier (M : Type u) :=
  (nonprincipalUltrafilterNat : Filter ℕ).Product (fun _ : ℕ => M)

/-- Quotient projection `(ℕ → M) → UltraCarrier M`. -/
def ultraMk {M : Type u} (f : ℕ → M) : UltraCarrier M :=
  (f : UltraCarrier M)

lemma ultraMk_eq_iff {M : Type u} {f g : ℕ → M} :
    ultraMk f = ultraMk g ↔ ∀ᶠ k in (nonprincipalUltrafilterNat : Filter ℕ), f k = g k :=
  Quotient.eq''

section UltraField

variable {K : Type u} [Field K]

private def ultraAdd : UltraCarrier K → UltraCarrier K → UltraCarrier K :=
  Quotient.map₂ (fun f g k => f k + g k) (fun _ _ h₁ _ _ h₂ =>
    Filter.mem_of_superset (Filter.inter_mem h₁ h₂) fun _ ⟨ha, hb⟩ => by
      change _ + _ = _ + _
      rw [show _ = _ from ha, show _ = _ from hb])

private def ultraNeg : UltraCarrier K → UltraCarrier K :=
  Quotient.map (fun f k => -f k) (fun _ _ h =>
    Filter.mem_of_superset h fun _ ha => by
      change -_ = -_
      rw [show _ = _ from ha])

private def ultraMul : UltraCarrier K → UltraCarrier K → UltraCarrier K :=
  Quotient.map₂ (fun f g k => f k * g k) (fun _ _ h₁ _ _ h₂ =>
    Filter.mem_of_superset (Filter.inter_mem h₁ h₂) fun _ ⟨ha, hb⟩ => by
      change _ * _ = _ * _
      rw [show _ = _ from ha, show _ = _ from hb])

private def ultraInv : UltraCarrier K → UltraCarrier K :=
  Quotient.map (fun f k => (f k)⁻¹) (fun _ _ h =>
    Filter.mem_of_superset h fun _ ha => by
      change _⁻¹ = _⁻¹
      rw [show _ = _ from ha])

private def ultraZero : UltraCarrier K := ultraMk (fun _ => (0 : K))
private def ultraOne : UltraCarrier K := ultraMk (fun _ => (1 : K))

@[instance_reducible]
private def ultraField : Field (UltraCarrier K) :=
  letI : Zero (UltraCarrier K) := ⟨ultraZero⟩
  letI : One (UltraCarrier K) := ⟨ultraOne⟩
  letI : Add (UltraCarrier K) := ⟨ultraAdd⟩
  letI : Neg (UltraCarrier K) := ⟨ultraNeg⟩
  letI : Mul (UltraCarrier K) := ⟨ultraMul⟩
  letI : Inv (UltraCarrier K) := ⟨ultraInv⟩
  let instCR : CommRing (UltraCarrier K) :=
    { zero := ultraZero
      one := ultraOne
      add := ultraAdd
      neg := ultraNeg
      mul := ultraMul
      add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun f g h =>
        ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k => add_assoc (f k) (g k) (h k))
      zero_add := fun a => Quotient.inductionOn a fun f =>
        ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k => zero_add (f k))
      add_zero := fun a => Quotient.inductionOn a fun f =>
        ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k => add_zero (f k))
      add_comm := fun a b => Quotient.inductionOn₂ a b fun f g =>
        ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k => add_comm (f k) (g k))
      neg_add_cancel := fun a => Quotient.inductionOn a fun f =>
        ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k => neg_add_cancel (f k))
      nsmul := nsmulRec
      zsmul := zsmulRec
      mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun f g h =>
        ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k => mul_assoc (f k) (g k) (h k))
      one_mul := fun a => Quotient.inductionOn a fun f =>
        ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k => one_mul (f k))
      mul_one := fun a => Quotient.inductionOn a fun f =>
        ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k => mul_one (f k))
      left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun f g h =>
        ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k => left_distrib (f k) (g k) (h k))
      right_distrib := fun a b c => Quotient.inductionOn₃ a b c fun f g h =>
        ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k => right_distrib (f k) (g k) (h k))
      zero_mul := fun a => Quotient.inductionOn a fun f =>
        ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k => zero_mul (f k))
      mul_zero := fun a => Quotient.inductionOn a fun f =>
        ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k => mul_zero (f k))
      mul_comm := fun a b => Quotient.inductionOn₂ a b fun f g =>
        ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k => mul_comm (f k) (g k)) }
  { instCR with
    inv := ultraInv
    exists_pair_ne := ⟨ultraZero, ultraOne, fun h => by
      have h' := ultraMk_eq_iff.mp h
      have hfalse : ∀ᶠ _ : ℕ in (nonprincipalUltrafilterNat : Filter ℕ), False :=
        h'.mono fun _ hk => zero_ne_one hk
      exact (nonprincipalUltrafilterNat.empty_notMem) (by simp [Filter.eventually_iff] at hfalse)⟩
    mul_inv_cancel := fun a ha => by
      refine Quotient.inductionOn a (fun f hf => ?_) ha
      have hne : ∀ᶠ k in (nonprincipalUltrafilterNat : Filter ℕ), f k ≠ 0 := by
        rw [Ultrafilter.eventually_not]
        intro h0
        exact hf (ultraMk_eq_iff.mpr h0)
      exact ultraMk_eq_iff.mpr (hne.mono fun k hk => mul_inv_cancel₀ hk)
    inv_zero := ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun _ => inv_zero)
    nnqsmul := _
    qsmul := _ }

private local instance instUltraField : Field (UltraCarrier K) := ultraField

private def ultraDiagHom (K : Type u) [Field K] : K →+* UltraCarrier K where
  toFun := fun x => ultraMk (fun _ => x)
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

private lemma ultraMk_pow (f : ℕ → K) (n : ℕ) :
    (ultraMk f) ^ n = ultraMk (fun k => (f k) ^ n) := by
  induction n with
  | zero =>
    exact ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k => (pow_zero (f k)).symm)
  | succ n ih =>
    rw [pow_succ, ih]
    exact ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k => (pow_succ (f k) n).symm)

private lemma ultraMk_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → K) :
    (∑ i ∈ s, ultraMk (F i)) = ultraMk (fun k => ∑ i ∈ s, F i k) := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih]
    exact ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k =>
      (Finset.sum_insert ha (f := fun i => F i k)).symm)

end UltraField

/-- Ultrapower of an `ACVFModel.{u} p` along `nonprincipalUltrafilterNat`. -/
def ultrapowerACVFModel {p : ℕ} [Fact p.Prime] (M : ACVFModel.{u} p) : ACVFModel.{u} p :=
  letI : Field (UltraCarrier M.Carrier) := ultraField
  letI : CharP (UltraCarrier M.Carrier) p :=
    (RingHom.charP_iff_charP (ultraDiagHom M.Carrier) p).mp M.instCharP
  letI : IsAlgClosed (UltraCarrier M.Carrier) := by
    classical
    apply IsAlgClosed.of_exists_root
    intro P hPmon hPirr
    have hd_pos : 0 < P.natDegree := Irreducible.natDegree_pos hPirr
    set d := P.natDegree
    have hrep : ∀ i : Fin (d + 1), ∃ f : ℕ → M.Carrier, ultraMk f = P.coeff i.val := fun i =>
      Quotient.exists_rep (P.coeff i.val)
    choose cf hcf using hrep
    have hlead : ∀ᶠ k in (nonprincipalUltrafilterNat : Filter ℕ), cf ⟨d, Nat.lt_succ_self d⟩ k = 1 := by
      apply ultraMk_eq_iff.mp
      rw [hcf ⟨d, Nat.lt_succ_self d⟩]
      exact hPmon.leadingCoeff
    let Pk : ℕ → Polynomial M.Carrier := fun k =>
      ∑ i : Fin (d + 1), Polynomial.monomial i.val (cf i k)
    have hPk_root : ∀ k : ℕ, cf ⟨d, Nat.lt_succ_self d⟩ k = 1 →
        ∃ r : M.Carrier, (Pk k).eval r = 0 := by
      intro k hk1
      have hdeg : (Pk k).degree ≠ 0 := by
        have hcoeff_d : (Pk k).coeff d = 1 := by
          have hcsum : (Pk k).coeff d = ∑ i : Fin (d + 1), (Polynomial.monomial i.val (cf i k)).coeff d := by
            have h1 := map_sum (Polynomial.lcoeff M.Carrier d)
              (fun i : Fin (d + 1) => Polynomial.monomial i.val (cf i k)) Finset.univ
            exact h1
          rw [hcsum, Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
          · simp [hk1]
          · intro j _ hj
            have hne : j.val ≠ d := fun h => hj (Fin.ext h)
            simp [Polynomial.coeff_monomial, hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hne0 : Pk k ≠ 0 := fun h0 => by
          rw [h0, Polynomial.coeff_zero] at hcoeff_d
          exact zero_ne_one hcoeff_d
        have hle : d ≤ (Pk k).natDegree :=
          Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact one_ne_zero)
        have hpos : 0 < (Pk k).natDegree := lt_of_lt_of_le hd_pos hle
        rw [Polynomial.degree_eq_natDegree hne0]
        exact_mod_cast hpos.ne'
      exact IsAlgClosed.exists_root (Pk k) hdeg
    let r : ℕ → M.Carrier := fun k =>
      if h : cf ⟨d, Nat.lt_succ_self d⟩ k = 1 then Classical.choose (hPk_root k h) else 0
    refine ⟨ultraMk r, ?_⟩
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range]
    have heq : (∑ i : Fin (d + 1), P.coeff i.val * (ultraMk r) ^ i.val) =
        ultraMk (fun k => ∑ i : Fin (d + 1), cf i k * (r k) ^ i.val) := by
      rw [← ultraMk_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hcf i, ultraMk_pow]
      rfl
    rw [heq]
    refine ultraMk_eq_iff.mpr (hlead.mono fun k hk1 => ?_)
    have hspec := Classical.choose_spec (hPk_root k hk1)
    have hrk : r k = Classical.choose (hPk_root k hk1) := by simp [r, hk1]
    rw [hrk]
    have heval : (Pk k).eval (Classical.choose (hPk_root k hk1)) =
        ∑ i : Fin (d + 1), cf i k * (Classical.choose (hPk_root k hk1)) ^ i.val := by
      have h1 := map_sum (Polynomial.evalRingHom (Classical.choose (hPk_root k hk1)))
        (fun i : Fin (d + 1) => Polynomial.monomial i.val (cf i k)) Finset.univ
      simpa only [Pk, Polynomial.coe_evalRingHom, Polynomial.eval_monomial] using h1
    rw [← heval]
    exact hspec
  let V : ValuationSubring (UltraCarrier M.Carrier) :=
    { carrier := { x | Quotient.liftOn x
        (fun f => ∀ᶠ k in (nonprincipalUltrafilterNat : Filter ℕ), f k ∈ M.valRing)
        (fun f g hfg => propext ⟨fun hf =>
          Filter.mem_of_superset (Filter.inter_mem hf hfg) fun k ⟨hk1, hk2⟩ => by
            have h1 : f k ∈ M.valRing := hk1
            have h2 : f k = g k := hk2
            show g k ∈ M.valRing
            exact h2 ▸ h1,
          fun hg =>
          Filter.mem_of_superset (Filter.inter_mem hg hfg) fun k ⟨hk1, hk2⟩ => by
            have h1 : g k ∈ M.valRing := hk1
            have h2 : f k = g k := hk2
            show f k ∈ M.valRing
            exact h2.symm ▸ h1⟩) }
      zero_mem' := Filter.Eventually.of_forall fun _ => zero_mem M.valRing
      one_mem' := Filter.Eventually.of_forall fun _ => one_mem M.valRing
      add_mem' := fun {a b} ha hb => by
        refine Quotient.inductionOn₂ a b (fun f g hf hg => ?_) ha hb
        exact Filter.mem_of_superset (Filter.inter_mem hf hg) fun k ⟨h1, h2⟩ =>
          add_mem (show f k ∈ M.valRing from h1) (show g k ∈ M.valRing from h2)
      neg_mem' := fun {a} ha => by
        refine Quotient.inductionOn a (fun f hf => ?_) ha
        exact hf.mono fun k hk => neg_mem (show f k ∈ M.valRing from hk)
      mul_mem' := fun {a b} ha hb => by
        refine Quotient.inductionOn₂ a b (fun f g hf hg => ?_) ha hb
        exact Filter.mem_of_superset (Filter.inter_mem hf hg) fun k ⟨h1, h2⟩ =>
          mul_mem (show f k ∈ M.valRing from h1) (show g k ∈ M.valRing from h2)
      mem_or_inv_mem' := fun a => by
        refine Quotient.inductionOn a fun f => ?_
        have hor : ∀ᶠ k in (nonprincipalUltrafilterNat : Filter ℕ),
            f k ∈ M.valRing ∨ (f k)⁻¹ ∈ M.valRing :=
          Filter.Eventually.of_forall fun k => M.valRing.mem_or_inv_mem (f k)
        exact Ultrafilter.eventually_or.mp hor }
  { Carrier := UltraCarrier M.Carrier
    valRing := V
    nontrivial_valRing := by
      intro htop
      have hex : ∃ x : M.Carrier, x ∉ M.valRing := by
        by_contra hall
        push Not at hall
        apply M.nontrivial_valRing
        ext x
        exact ⟨fun _ => trivial, fun _ => hall x⟩
      obtain ⟨x, hx⟩ := hex
      have hmem : ultraMk (fun _ => x) ∈ V := by rw [htop]; trivial
      have hfalse : ∀ᶠ _ : ℕ in (nonprincipalUltrafilterNat : Filter ℕ), False :=
        hmem.mono fun _ hk => hx hk
      exact nonprincipalUltrafilterNat.empty_notMem (by simp [Filter.eventually_iff] at hfalse) }

theorem mem_ultrapower_valRing_iff {p : ℕ} [Fact p.Prime] (M : ACVFModel.{u} p)
    (f : ℕ → M.Carrier) :
    ultraMk f ∈ (ultrapowerACVFModel M).valRing ↔
      ∀ᶠ k in (nonprincipalUltrafilterNat : Filter ℕ), f k ∈ M.valRing :=
  Iff.rfl

/-- Łoś's theorem for `ultrapowerACVFModel M`: `M` and `M*` satisfy the exact same `LvalPure`
sentences. -/
theorem ultrapowerACVFModel_sentence_iff {p : ℕ} [Fact p.Prime] (M : ACVFModel.{u} p)
    (φ : LvalPure.Sentence) :
    (let _ := (ultrapowerACVFModel M).toLvalPureStructure;
      (ultrapowerACVFModel M).Carrier ⊨ φ) ↔
    (let _ := M.toLvalPureStructure; M.Carrier ⊨ φ) := by
  let _ : LvalPure.Structure M.Carrier := M.toLvalPureStructure
  have hstruct_eq : (ultrapowerACVFModel M).toLvalPureStructure =
      FirstOrder.Language.Ultraproduct.structure (L := LvalPure)
        (M := fun _ : ℕ => M.Carrier) (u := nonprincipalUltrafilterNat) := by
    ext n fn x
    · cases fn with
      | zero =>
        change ultraMk (fun _ => (0 : M.Carrier)) = _
        have hx : x = fun i : Fin 0 => ((Fin.elim0 i : ℕ → M.Carrier) : UltraCarrier M.Carrier) := by
          ext i; exact Fin.elim0 i
        rw [hx]
        exact (Ultraproduct.funMap_cast (L := LvalPure) (M := fun _ : ℕ => M.Carrier)
          (u := nonprincipalUltrafilterNat) (ValPureFunc.zero : LvalPure.Functions 0) Fin.elim0).symm
      | one =>
        change ultraMk (fun _ => (1 : M.Carrier)) = _
        have hx : x = fun i : Fin 0 => ((Fin.elim0 i : ℕ → M.Carrier) : UltraCarrier M.Carrier) := by
          ext i; exact Fin.elim0 i
        rw [hx]
        exact (Ultraproduct.funMap_cast (L := LvalPure) (M := fun _ : ℕ => M.Carrier)
          (u := nonprincipalUltrafilterNat) (ValPureFunc.one : LvalPure.Functions 0) Fin.elim0).symm
      | neg =>
        obtain ⟨f, hf⟩ := Quotient.exists_rep (x 0)
        have hx : x = fun _ : Fin 1 => (f : UltraCarrier M.Carrier) := by
          ext i; fin_cases i; exact hf.symm
        rw [hx]
        exact (Ultraproduct.funMap_cast (L := LvalPure) (M := fun _ : ℕ => M.Carrier)
          (u := nonprincipalUltrafilterNat) (ValPureFunc.neg : LvalPure.Functions 1) (fun _ => f)).symm
      | add =>
        obtain ⟨f, hf⟩ := Quotient.exists_rep (x 0)
        obtain ⟨g, hg⟩ := Quotient.exists_rep (x 1)
        have hx : x = fun i : Fin 2 => (Fin.cases f (fun _ => g) i : UltraCarrier M.Carrier) := by
          ext i; fin_cases i
          · exact hf.symm
          · exact hg.symm
        rw [hx]
        exact (Ultraproduct.funMap_cast (L := LvalPure) (M := fun _ : ℕ => M.Carrier)
          (u := nonprincipalUltrafilterNat) (ValPureFunc.add : LvalPure.Functions 2)
          (Fin.cases f (fun _ => g))).symm
      | mul =>
        obtain ⟨f, hf⟩ := Quotient.exists_rep (x 0)
        obtain ⟨g, hg⟩ := Quotient.exists_rep (x 1)
        have hx : x = fun i : Fin 2 => (Fin.cases f (fun _ => g) i : UltraCarrier M.Carrier) := by
          ext i; fin_cases i
          · exact hf.symm
          · exact hg.symm
        rw [hx]
        exact (Ultraproduct.funMap_cast (L := LvalPure) (M := fun _ : ℕ => M.Carrier)
          (u := nonprincipalUltrafilterNat) (ValPureFunc.mul : LvalPure.Functions 2)
          (Fin.cases f (fun _ => g))).symm
    · cases fn with
      | isValRing =>
        obtain ⟨f, hf⟩ := Quotient.exists_rep (x 0)
        have hx : x = fun _ : Fin 1 => (f : UltraCarrier M.Carrier) := by
          ext i; fin_cases i; exact hf.symm
        rw [hx]
        exact Iff.rfl
  change @FirstOrder.Language.Sentence.Realize LvalPure (UltraCarrier M.Carrier)
      (ultrapowerACVFModel M).toLvalPureStructure φ ↔ M.Carrier ⊨ φ
  rw [hstruct_eq]
  rw [FirstOrder.Language.Ultraproduct.sentence_realize]
  simp only [Filter.eventually_const]

end UltrapowerSaturation

/-! ### Section 3: Conjugacy of Valuation Extensions on Countable Algebraic Closures -/

section ValuationConjugacy

/-- Membership in the maximal ideal of a valuation subring `𝒪` of a field `E`. -/
lemma mem_maxIdeal_valRing_iff {E : Type u} [Field E] (𝒪 : ValuationSubring E) (x : 𝒪) :
    x ∈ IsLocalRing.maximalIdeal 𝒪 ↔ x.1 = 0 ∨ x.1⁻¹ ∉ 𝒪 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_exists_inv]
  constructor
  · intro h
    by_cases hx0 : x.1 = 0
    · exact Or.inl hx0
    · refine Or.inr (fun hinv => h ⟨⟨x.1⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩)
  · rintro (hx0 | hnot) ⟨y, hy⟩
    · have h0 : x.1 * y.1 = 1 := congrArg Subtype.val hy
      rw [hx0, zero_mul] at h0
      exact zero_ne_one h0
    · have h0 : x.1 * y.1 = 1 := congrArg Subtype.val hy
      have hx0 : x.1 ≠ 0 := fun h => by rw [h, zero_mul] at h0; exact zero_ne_one h0
      have hy_eq : y.1 = x.1⁻¹ := mul_left_cancel₀ hx0 (h0.trans (mul_inv_cancel₀ hx0).symm)
      exact hnot (hy_eq ▸ y.2)

/-- Valuation rings of an algebraic extension `E / K` with the same restriction to `K` are
pairwise incomparable: `𝒪₁ ≤ 𝒪₂ → 𝒪₁ = 𝒪₂`. -/
theorem valRing_eq_of_le_of_isAlgebraic {K E : Type u} [Field K] [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] (𝒪₁ 𝒪₂ : ValuationSubring E)
    (hle : 𝒪₁ ≤ 𝒪₂)
    (hres : ∀ a : K, algebraMap K E a ∈ 𝒪₁ ↔ algebraMap K E a ∈ 𝒪₂) :
    𝒪₁ = 𝒪₂ := by
  ext x
  refine ⟨fun hx => hle hx, fun hx₂ => ?_⟩
  by_contra hx₁
  have hx0 : x ≠ 0 := fun h0 => hx₁ (h0 ▸ zero_mem 𝒪₁)
  have hinv_mem₁ : x⁻¹ ∈ 𝒪₁ := (𝒪₁.mem_or_inv_mem x).resolve_left hx₁
  have hinv_max : (⟨x⁻¹, hinv_mem₁⟩ : 𝒪₁) ∈ IsLocalRing.maximalIdeal 𝒪₁ :=
    (mem_maxIdeal_valRing_iff 𝒪₁ ⟨x⁻¹, hinv_mem₁⟩).mpr (Or.inr (by simpa [inv_inv] using hx₁))
  obtain ⟨P, hP0, hPx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  have hsupp : P.support.Nonempty := Polynomial.support_nonempty.mpr hP0
  have hmax : ∀ (S : Finset ℕ), S.Nonempty → (∀ i ∈ S, P.coeff i ≠ 0) →
      ∃ j₀ ∈ S, ∀ i ∈ S, algebraMap K E (P.coeff i / P.coeff j₀) ∈ 𝒪₂ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro hne; exact (Finset.not_nonempty_empty hne).elim
    | @insert a s ha ih =>
      intro _ hne0
      by_cases hs : s.Nonempty
      · obtain ⟨j₀, hj₀s, hj₀⟩ := ih hs (fun i hi => hne0 i (Finset.mem_insert_of_mem hi))
        have ha0 : P.coeff a ≠ 0 := hne0 a (Finset.mem_insert_self a s)
        have hj0 : P.coeff j₀ ≠ 0 := hne0 j₀ (Finset.mem_insert_of_mem hj₀s)
        rcases 𝒪₂.mem_or_inv_mem (algebraMap K E (P.coeff a / P.coeff j₀)) with h | h
        · refine ⟨j₀, Finset.mem_insert_of_mem hj₀s, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact h
          · exact hj₀ i his
        · have hinv : algebraMap K E (P.coeff j₀ / P.coeff a) ∈ 𝒪₂ := by
            simpa [map_div₀, inv_div] using h
          refine ⟨a, Finset.mem_insert_self a s, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | his
          · rw [div_self ha0, map_one]; exact one_mem 𝒪₂
          · have hmul : algebraMap K E (P.coeff i / P.coeff a) =
                algebraMap K E (P.coeff i / P.coeff j₀) *
                algebraMap K E (P.coeff j₀ / P.coeff a) := by
              rw [← map_mul]; congr 1; field_simp [ha0, hj0]
            rw [hmul]; exact mul_mem (hj₀ i his) hinv
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        have ha0 : P.coeff a ≠ 0 := hne0 a (Finset.mem_insert_self a ∅)
        refine ⟨a, Finset.mem_insert_self a ∅, fun i hi => ?_⟩
        rw [Finset.mem_singleton.mp hi, div_self ha0, map_one]
        exact one_mem 𝒪₂
  obtain ⟨j₀, hj₀_mem, hj₀⟩ := hmax P.support hsupp (fun _ hi => Polynomial.mem_support_iff.mp hi)
  have hc0 : P.coeff j₀ ≠ 0 := Polynomial.mem_support_iff.mp hj₀_mem
  let Q : Polynomial K := Polynomial.C (P.coeff j₀)⁻¹ * P
  have hQ_coeff : ∀ i : ℕ, algebraMap K E (Q.coeff i) ∈ 𝒪₂ := by
    intro i
    simp only [Q, Polynomial.coeff_C_mul]
    by_cases hi : i ∈ P.support
    · simpa [div_eq_inv_mul] using hj₀ i hi
    · rw [Polynomial.notMem_support_iff.mp hi, mul_zero, map_zero]; exact zero_mem 𝒪₂
  have hQ_j₀ : Q.coeff j₀ = 1 := by
    simp [Q, Polynomial.coeff_C_mul, inv_mul_cancel₀ hc0]
  classical
  let unitIdx : Finset ℕ := (Finset.range (Q.natDegree + 1)).filter
    (fun i => (⟨algebraMap K E (Q.coeff i), hQ_coeff i⟩ : 𝒪₂) ∉ IsLocalRing.maximalIdeal 𝒪₂)
  have hj₀_unit : j₀ ∈ unitIdx := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hQ_j₀]; exact one_ne_zero
    · simp only [hQ_j₀, map_one]
      intro h1
      exact (IsLocalRing.maximalIdeal.isMaximal 𝒪₂).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hunit_ne : unitIdx.Nonempty := ⟨j₀, hj₀_unit⟩
  let m := unitIdx.max' hunit_ne
  have hm_mem : m ∈ unitIdx := Finset.max'_mem unitIdx hunit_ne
  have hm_not_max : (⟨algebraMap K E (Q.coeff m), hQ_coeff m⟩ : 𝒪₂) ∉ IsLocalRing.maximalIdeal 𝒪₂ :=
    (Finset.mem_filter.mp hm_mem).2
  have hQm_ne : Q.coeff m ≠ 0 := by
    intro h0
    apply hm_not_max
    have : (⟨algebraMap K E (Q.coeff m), hQ_coeff m⟩ : 𝒪₂) = 0 := Subtype.ext (by simp [h0])
    rw [this]; exact (IsLocalRing.maximalIdeal 𝒪₂).zero_mem
  have hQx : Polynomial.aeval x Q = 0 := by
    simp [Q, hPx]
  have hQm_inv_mem₂ : algebraMap K E (Q.coeff m)⁻¹ ∈ 𝒪₂ := by
    have hnot := (mem_maxIdeal_valRing_iff 𝒪₂ ⟨algebraMap K E (Q.coeff m), hQ_coeff m⟩).not.mp hm_not_max
    push Not at hnot
    simpa [map_inv₀] using hnot.2
  have hmax₂_le_max₁ : ∀ z : E, (hz : z ∈ 𝒪₂) → (⟨z, hz⟩ : 𝒪₂) ∈ IsLocalRing.maximalIdeal 𝒪₂ →
      ∃ hz₁ : z ∈ 𝒪₁, (⟨z, hz₁⟩ : 𝒪₁) ∈ IsLocalRing.maximalIdeal 𝒪₁ := by
    intro z hz hzm
    rcases (mem_maxIdeal_valRing_iff 𝒪₂ ⟨z, hz⟩).mp hzm with hz0 | hznot
    · change z = 0 at hz0
      subst hz0
      exact ⟨zero_mem 𝒪₁, (IsLocalRing.maximalIdeal 𝒪₁).zero_mem⟩
    · have hz₁ : z ∈ 𝒪₁ := (𝒪₁.mem_or_inv_mem z).resolve_right (fun hinv => hznot (hle hinv))
      refine ⟨hz₁, (mem_maxIdeal_valRing_iff 𝒪₁ ⟨z, hz₁⟩).mpr (Or.inr fun hinv => hznot (hle hinv))⟩
  have hsum0 : ∑ i ∈ Finset.range (Q.natDegree + 1),
      algebraMap K E (Q.coeff i) * x ^ i = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at hQx
    exact hQx
  have hm_lt : m ∈ Finset.range (Q.natDegree + 1) := (Finset.mem_filter.mp hm_mem).1
  let tail : E := ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => m < i),
    algebraMap K E (Q.coeff i) * x ^ i
  let head : E := ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => i < m),
    algebraMap K E (Q.coeff i) * x ^ i
  have hsplit : head + algebraMap K E (Q.coeff m) * x ^ m + tail = 0 := by
    have hdisj1 : Disjoint ((Finset.range (Q.natDegree + 1)).filter (fun i => i < m)) {m} := by
      simp
    have hdisj2 : Disjoint (((Finset.range (Q.natDegree + 1)).filter (fun i => i < m)) ∪ {m})
        ((Finset.range (Q.natDegree + 1)).filter (fun i => m < i)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hi1 hi2
      rcases hi1 with ⟨_, hlt⟩ | rfl <;> omega
    have hunion : (((Finset.range (Q.natDegree + 1)).filter (fun i => i < m)) ∪ {m}) ∪
        ((Finset.range (Q.natDegree + 1)).filter (fun i => m < i)) =
        Finset.range (Q.natDegree + 1) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ((⟨hi, _⟩ | rfl) | ⟨hi, _⟩)
        · exact hi
        · exact hm_lt
        · exact hi
      · intro hi
        rcases lt_trichotomy i m with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨hi, hlt⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨hi, hgt⟩
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton] at hsum0
    exact hsum0
  have htail_mem₂ : tail ∈ 𝒪₂ :=
    sum_mem fun i _ => mul_mem (hQ_coeff i) (pow_mem hx₂ i)
  have htail_max₂ : (⟨tail, htail_mem₂⟩ : 𝒪₂) ∈ IsLocalRing.maximalIdeal 𝒪₂ := by
    have htail_eq : (⟨tail, htail_mem₂⟩ : 𝒪₂) =
        ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => m < i),
          (⟨algebraMap K E (Q.coeff i), hQ_coeff i⟩ : 𝒪₂) * ⟨x ^ i, pow_mem hx₂ i⟩ := by
      apply Subtype.ext; simp [tail]
    rw [htail_eq]
    apply Ideal.sum_mem
    intro i hi
    have ⟨hi_r, hi_gt⟩ := Finset.mem_filter.mp hi
    have hi_not_unit : i ∉ unitIdx := fun hiu =>
      not_lt_of_ge (Finset.le_max' unitIdx i hiu) hi_gt
    have hi_max : (⟨algebraMap K E (Q.coeff i), hQ_coeff i⟩ : 𝒪₂) ∈ IsLocalRing.maximalIdeal 𝒪₂ := by
      by_contra hnm
      exact hi_not_unit (Finset.mem_filter.mpr ⟨hi_r, hnm⟩)
    exact Ideal.mul_mem_right _ _ hi_max
  obtain ⟨htail_mem₁, htail_max₁⟩ := hmax₂_le_max₁ tail htail_mem₂ htail_max₂
  have h1_eq : (1 : E) =
      -(algebraMap K E (Q.coeff m)⁻¹ * head * (x⁻¹) ^ m +
        algebraMap K E (Q.coeff m)⁻¹ * tail * (x⁻¹) ^ m) := by
    have hcm0 : algebraMap K E (Q.coeff m) ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective _)).mpr hQm_ne
    have hmul : algebraMap K E (Q.coeff m)⁻¹ * (head + algebraMap K E (Q.coeff m) * x ^ m + tail) * (x⁻¹) ^ m = 0 := by
      rw [hsplit, mul_zero, zero_mul]
    have hmid : algebraMap K E (Q.coeff m)⁻¹ * (algebraMap K E (Q.coeff m) * x ^ m) * (x⁻¹) ^ m = 1 := by
      rw [map_inv₀, ← mul_assoc, inv_mul_cancel₀ hcm0, one_mul, ← mul_pow, mul_inv_cancel₀ hx0, one_pow]
    linear_combination hmul - hmid
  have hQm_inv_mem₁ : algebraMap K E (Q.coeff m)⁻¹ ∈ 𝒪₁ := (hres _).mpr hQm_inv_mem₂
  have hterm2_mem₁ : algebraMap K E (Q.coeff m)⁻¹ * tail * (x⁻¹) ^ m ∈ 𝒪₁ :=
    mul_mem (mul_mem hQm_inv_mem₁ htail_mem₁) (pow_mem hinv_mem₁ m)
  have hterm2_max₁ : (⟨algebraMap K E (Q.coeff m)⁻¹ * tail * (x⁻¹) ^ m, hterm2_mem₁⟩ : 𝒪₁) ∈
      IsLocalRing.maximalIdeal 𝒪₁ := by
    have heq : (⟨algebraMap K E (Q.coeff m)⁻¹ * tail * (x⁻¹) ^ m, hterm2_mem₁⟩ : 𝒪₁) =
        ⟨algebraMap K E (Q.coeff m)⁻¹, hQm_inv_mem₁⟩ *
        ⟨tail, htail_mem₁⟩ * ⟨(x⁻¹) ^ m, pow_mem hinv_mem₁ m⟩ := Subtype.ext rfl
    rw [heq]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ htail_max₁)
  have hhead_term : ∀ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => i < m),
      ∃ hmem : algebraMap K E (Q.coeff m)⁻¹ * (algebraMap K E (Q.coeff i) * x ^ i) * (x⁻¹) ^ m ∈ 𝒪₁,
      (⟨algebraMap K E (Q.coeff m)⁻¹ * (algebraMap K E (Q.coeff i) * x ^ i) * (x⁻¹) ^ m, hmem⟩ : 𝒪₁) ∈
        IsLocalRing.maximalIdeal 𝒪₁ := by
    intro i hi
    have him : i < m := (Finset.mem_filter.mp hi).2
    have hpow_eq : x ^ i * (x⁻¹) ^ m = (x⁻¹) ^ (m - i) := by
      have hm_eq : m = i + (m - i) := by omega
      conv_lhs => rw [hm_eq, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, one_mul]
    have hval_eq : algebraMap K E (Q.coeff m)⁻¹ * (algebraMap K E (Q.coeff i) * x ^ i) * (x⁻¹) ^ m =
        (algebraMap K E (Q.coeff m)⁻¹ * algebraMap K E (Q.coeff i)) * (x⁻¹) ^ (m - i) := by
      rw [← hpow_eq]; ring
    have hQi_mem₁ : algebraMap K E (Q.coeff i) ∈ 𝒪₁ := (hres _).mpr (hQ_coeff i)
    have hmem : algebraMap K E (Q.coeff m)⁻¹ * (algebraMap K E (Q.coeff i) * x ^ i) * (x⁻¹) ^ m ∈ 𝒪₁ := by
      rw [hval_eq]
      exact mul_mem (mul_mem hQm_inv_mem₁ hQi_mem₁) (pow_mem hinv_mem₁ (m - i))
    refine ⟨hmem, ?_⟩
    have hpow_max : (⟨(x⁻¹) ^ (m - i), pow_mem hinv_mem₁ (m - i)⟩ : 𝒪₁) ∈
        IsLocalRing.maximalIdeal 𝒪₁ := by
      have hmi : m - i = (m - i - 1) + 1 := by omega
      have heq : (⟨(x⁻¹) ^ (m - i), pow_mem hinv_mem₁ (m - i)⟩ : 𝒪₁) =
          ⟨(x⁻¹) ^ (m - i - 1), pow_mem hinv_mem₁ _⟩ * ⟨x⁻¹, hinv_mem₁⟩ := by
        apply Subtype.ext; change (x⁻¹) ^ (m - i) = (x⁻¹) ^ (m - i - 1) * x⁻¹
        conv_lhs => rw [hmi, pow_succ]
      rw [heq]
      exact Ideal.mul_mem_left _ _ hinv_max
    have heq : (⟨algebraMap K E (Q.coeff m)⁻¹ * (algebraMap K E (Q.coeff i) * x ^ i) * (x⁻¹) ^ m, hmem⟩ : 𝒪₁) =
        ⟨algebraMap K E (Q.coeff m)⁻¹ * algebraMap K E (Q.coeff i), mul_mem hQm_inv_mem₁ hQi_mem₁⟩ *
        ⟨(x⁻¹) ^ (m - i), pow_mem hinv_mem₁ (m - i)⟩ := Subtype.ext hval_eq
    rw [heq]
    exact Ideal.mul_mem_left _ _ hpow_max
  have hterm1_eq : algebraMap K E (Q.coeff m)⁻¹ * head * (x⁻¹) ^ m =
      ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => i < m),
        algebraMap K E (Q.coeff m)⁻¹ * (algebraMap K E (Q.coeff i) * x ^ i) * (x⁻¹) ^ m := by
    simp only [head, Finset.mul_sum, Finset.sum_mul]
  have hterm1_mem₁ : algebraMap K E (Q.coeff m)⁻¹ * head * (x⁻¹) ^ m ∈ 𝒪₁ := by
    rw [hterm1_eq]
    exact sum_mem fun i hi => (hhead_term i hi).1
  have hterm1_max₁ : (⟨algebraMap K E (Q.coeff m)⁻¹ * head * (x⁻¹) ^ m, hterm1_mem₁⟩ : 𝒪₁) ∈
      IsLocalRing.maximalIdeal 𝒪₁ := by
    have heq : (⟨algebraMap K E (Q.coeff m)⁻¹ * head * (x⁻¹) ^ m, hterm1_mem₁⟩ : 𝒪₁) =
        ∑ i ∈ ((Finset.range (Q.natDegree + 1)).filter (fun i => i < m)).attach,
          ⟨algebraMap K E (Q.coeff m)⁻¹ * (algebraMap K E (Q.coeff i.1) * x ^ i.1) * (x⁻¹) ^ m,
            (hhead_term i.1 i.2).1⟩ := by
      apply Subtype.ext
      change algebraMap K E (Q.coeff m)⁻¹ * head * (x⁻¹) ^ m = 𝒪₁.subtype _
      rw [hterm1_eq, map_sum 𝒪₁.subtype]
      exact (Finset.sum_attach _ (fun i =>
        algebraMap K E (Q.coeff m)⁻¹ * (algebraMap K E (Q.coeff i) * x ^ i) * (x⁻¹) ^ m)).symm
    rw [heq]
    exact Ideal.sum_mem _ fun i _ => (hhead_term i.1 i.2).2
  have h1_max₁ : (1 : 𝒪₁) ∈ IsLocalRing.maximalIdeal 𝒪₁ := by
    have heq : (1 : 𝒪₁) = -(⟨algebraMap K E (Q.coeff m)⁻¹ * head * (x⁻¹) ^ m, hterm1_mem₁⟩ +
        ⟨algebraMap K E (Q.coeff m)⁻¹ * tail * (x⁻¹) ^ m, hterm2_mem₁⟩) := Subtype.ext h1_eq
    rw [heq]
    exact neg_mem (Ideal.add_mem _ hterm1_max₁ hterm2_max₁)
  exact (IsLocalRing.maximalIdeal.isMaximal 𝒪₁).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h1_max₁ isUnit_one)

/-- Pigeonhole separation lemma for valuation rings: given a valuation ring `V₀` and finitely many
valuation rings `V₁, ..., V_m` each incomparable with `V₀`, there exists `z ∈ 𝔪₀` with `z ∉ V_i`
for every `i`. -/
theorem exists_mem_maxIdeal_not_mem_others {E : Type u} [Field E]
    (V₀ : ValuationSubring E) :
    ∀ (m : ℕ) (Vs : Fin m → ValuationSubring E),
      (∀ i : Fin m, ¬ (V₀ ≤ Vs i) ∧ ¬ (Vs i ≤ V₀)) →
      ∃ z : E, ∃ hz : z ∈ V₀, (⟨z, hz⟩ : V₀) ∈ IsLocalRing.maximalIdeal V₀ ∧
        ∀ i : Fin m, z ∉ Vs i := by
  intro m
  induction m with
  | zero =>
    intro _ _
    exact ⟨0, zero_mem V₀, (IsLocalRing.maximalIdeal V₀).zero_mem, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro Vs hinc
    obtain ⟨a, ha₀, hamax, hanot⟩ := ih (fun i : Fin m => Vs i.castSucc) (fun i => hinc i.castSucc)
    by_cases ha_last : a ∉ Vs (Fin.last m)
    · refine ⟨a, ha₀, hamax, fun i => ?_⟩
      refine Fin.lastCases ha_last (fun j => hanot j) i
    · push Not at ha_last
      have ⟨h0_not_le, hlast_not_le⟩ := hinc (Fin.last m)
      have ⟨u, hu0, hu_not⟩ : ∃ u : E, u ∈ V₀ ∧ u ∉ Vs (Fin.last m) := by
        by_contra h; push Not at h; exact h0_not_le h
      have ⟨v, hv_last, hv_not0⟩ : ∃ v : E, v ∈ Vs (Fin.last m) ∧ v ∉ V₀ := by
        by_contra h; push Not at h; exact hlast_not_le h
      let b : E := u * v⁻¹
      have hv_inv_mem0 : v⁻¹ ∈ V₀ := (V₀.mem_or_inv_mem v).resolve_left hv_not0
      have hv_inv_max0 : (⟨v⁻¹, hv_inv_mem0⟩ : V₀) ∈ IsLocalRing.maximalIdeal V₀ :=
        (mem_maxIdeal_valRing_iff V₀ ⟨v⁻¹, hv_inv_mem0⟩).mpr (Or.inr (by simpa [inv_inv] using hv_not0))
      have hb0 : b ∈ V₀ := mul_mem hu0 hv_inv_mem0
      have hbmax0 : (⟨b, hb0⟩ : V₀) ∈ IsLocalRing.maximalIdeal V₀ := by
        have heq : (⟨b, hb0⟩ : V₀) = ⟨u, hu0⟩ * ⟨v⁻¹, hv_inv_mem0⟩ := Subtype.ext rfl
        rw [heq]; exact Ideal.mul_mem_left _ _ hv_inv_max0
      have hb_not_last : b ∉ Vs (Fin.last m) := by
        intro hb_in
        have hv0 : v ≠ 0 := fun h => hv_not0 (h ▸ zero_mem V₀)
        have : u = b * v := by simp [b, hv0]
        rw [this] at hu_not
        exact hu_not (mul_mem hb_in hv_last)
      have huniq : ∀ i : Fin m, ∀ k₁ k₂ : Fin (m + 1),
          a + b ^ (k₁.val + 1) ∈ Vs i.castSucc →
          a + b ^ (k₂.val + 1) ∈ Vs i.castSucc → k₁ = k₂ := by
        intro i k₁ k₂ h₁ h₂
        by_contra hne
        wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
        · exact this k₂ k₁ h₂ h₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (Fin.ext h.symm)))
        have hb_not_i : b ∉ Vs i.castSucc := by
          intro hbi
          have hpow : b ^ (k₁.val + 1) ∈ Vs i.castSucc := pow_mem hbi _
          have ha_in : a ∈ Vs i.castSucc := by simpa using sub_mem h₁ hpow
          exact hanot i ha_in
        have hb_ne0 : b ≠ 0 := fun h0 => hb_not_i (h0 ▸ zero_mem (Vs i.castSucc))
        have hbinv_mem : b⁻¹ ∈ Vs i.castSucc :=
          ((Vs i.castSucc).mem_or_inv_mem b).resolve_left hb_not_i
        have hbinv_max : (⟨b⁻¹, hbinv_mem⟩ : Vs i.castSucc) ∈
            IsLocalRing.maximalIdeal (Vs i.castSucc) :=
          (mem_maxIdeal_valRing_iff _ ⟨b⁻¹, hbinv_mem⟩).mpr (Or.inr (by simpa [inv_inv] using hb_not_i))
        have hdiff : b ^ (k₂.val + 1) - b ^ (k₁.val + 1) ∈ Vs i.castSucc := by
          have := sub_mem h₂ h₁
          simpa [add_sub_add_left_eq_sub] using this
        have hfactor : b ^ (k₂.val + 1) - b ^ (k₁.val + 1) =
            b ^ (k₂.val + 1) * (1 - (b⁻¹) ^ (k₂.val - k₁.val)) := by
          have h1 : b ^ (k₂.val + 1) * (b⁻¹) ^ (k₂.val - k₁.val) = b ^ (k₁.val + 1) := by
            have hk : k₂.val + 1 = (k₁.val + 1) + (k₂.val - k₁.val) := by omega
            rw [hk, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hb_ne0, one_pow, mul_one]
          rw [mul_sub, mul_one, h1]
        have hpow_max : (⟨(b⁻¹) ^ (k₂.val - k₁.val), pow_mem hbinv_mem _⟩ :
            Vs i.castSucc) ∈ IsLocalRing.maximalIdeal (Vs i.castSucc) := by
          have hsplit : k₂.val - k₁.val = (k₂.val - k₁.val - 1) + 1 := by omega
          have heq : (⟨(b⁻¹) ^ (k₂.val - k₁.val), pow_mem hbinv_mem _⟩ :
              Vs i.castSucc) = ⟨(b⁻¹) ^ (k₂.val - k₁.val - 1), pow_mem hbinv_mem _⟩ *
                ⟨b⁻¹, hbinv_mem⟩ := by
            apply Subtype.ext; change (b⁻¹) ^ (k₂.val - k₁.val) = (b⁻¹) ^ (k₂.val - k₁.val - 1) * b⁻¹
            conv_lhs => rw [hsplit, pow_succ]
          rw [heq]; exact Ideal.mul_mem_left _ _ hbinv_max
        have hnot_max : (⟨1 - (b⁻¹) ^ (k₂.val - k₁.val),
            sub_mem (one_mem _) (pow_mem hbinv_mem _)⟩ : Vs i.castSucc) ∉
            IsLocalRing.maximalIdeal (Vs i.castSucc) := by
          intro hmem
          have h1m : (1 : Vs i.castSucc) ∈ IsLocalRing.maximalIdeal (Vs i.castSucc) := by
            have heq : (1 : Vs i.castSucc) =
                ⟨1 - (b⁻¹) ^ (k₂.val - k₁.val), sub_mem (one_mem _) (pow_mem hbinv_mem _)⟩ +
                ⟨(b⁻¹) ^ (k₂.val - k₁.val), pow_mem hbinv_mem _⟩ := by
              apply Subtype.ext; change (1 : E) = (1 - (b⁻¹) ^ (k₂.val - k₁.val)) + (b⁻¹) ^ (k₂.val - k₁.val); ring
            rw [heq]; exact Ideal.add_mem _ hmem hpow_max
          exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
        have hnot' := (mem_maxIdeal_valRing_iff (Vs i.castSucc)
          ⟨1 - (b⁻¹) ^ (k₂.val - k₁.val), sub_mem (one_mem _) (pow_mem hbinv_mem _)⟩).not.mp hnot_max
        push Not at hnot'
        have hne_u : 1 - (b⁻¹) ^ (k₂.val - k₁.val) ≠ 0 := hnot'.1
        have hinv_unit_mem : (1 - (b⁻¹) ^ (k₂.val - k₁.val))⁻¹ ∈ Vs i.castSucc := hnot'.2
        have hpow_in : b ^ (k₂.val + 1) ∈ Vs i.castSucc := by
          have hcalc : b ^ (k₂.val + 1) =
              (b ^ (k₂.val + 1) - b ^ (k₁.val + 1)) * (1 - (b⁻¹) ^ (k₂.val - k₁.val))⁻¹ := by
            rw [hfactor, mul_assoc, mul_inv_cancel₀ hne_u, mul_one]
          rw [hcalc]
          exact mul_mem hdiff hinv_unit_mem
        have hb_in : b ∈ Vs i.castSucc := by
          by_contra hnot
          have hinv := ((Vs i.castSucc).mem_or_inv_mem b).resolve_left hnot
          have h1 : b ^ (k₂.val + 1) * (b⁻¹) ^ k₂.val = b := by
            rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hb_ne0, one_pow, mul_one]
          exact hnot (h1 ▸ mul_mem hpow_in (pow_mem hinv _))
        exact hb_not_i hb_in
      classical
      let bad : Finset (Fin (m + 1)) :=
        Finset.univ.filter (fun k => ∃ i : Fin m, a + b ^ (k.val + 1) ∈ Vs i.castSucc)
      have hbad_card : bad.card ≤ m := by
        by_cases hm0 : m = 0
        · subst hm0
          have hempty : bad = ∅ := by
            ext k
            simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨i, _⟩
            exact Fin.elim0 i
          simp [hempty]
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
          let f : Fin (m + 1) → Fin m := fun k =>
            if h : ∃ i : Fin m, a + b ^ (k.val + 1) ∈ Vs i.castSucc then Classical.choose h else ⟨0, hm_pos⟩
          have hinj : Set.InjOn f (bad : Set (Fin (m + 1))) := by
            intro k₁ hk₁ k₂ hk₂ heq
            have h1 : ∃ i : Fin m, a + b ^ (k₁.val + 1) ∈ Vs i.castSucc :=
              (Finset.mem_filter.mp hk₁).2
            have h2 : ∃ i : Fin m, a + b ^ (k₂.val + 1) ∈ Vs i.castSucc :=
              (Finset.mem_filter.mp hk₂).2
            simp only [f, h1, h2, ↓reduceDIte] at heq
            have hi1 := Classical.choose_spec h1
            have hi2 := Classical.choose_spec h2
            rw [heq] at hi1
            exact huniq (Classical.choose h2) k₁ k₂ hi1 hi2
          calc bad.card = (bad.image f).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = m := Fintype.card_fin m
      have hex_good : ∃ k : Fin (m + 1), k ∉ bad := by
        by_contra hall
        push Not at hall
        have huniv : bad = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [huniv, Finset.card_univ, Fintype.card_fin] at hbad_card
        omega
      obtain ⟨k, hk_not_bad⟩ := hex_good
      have hk_avoid : ∀ i : Fin m, a + b ^ (k.val + 1) ∉ Vs i.castSucc := fun i hi =>
        hk_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ k, i, hi⟩)
      have hzk0 : a + b ^ (k.val + 1) ∈ V₀ := add_mem ha₀ (pow_mem hb0 _)
      have hzk_max : (⟨a + b ^ (k.val + 1), hzk0⟩ : V₀) ∈ IsLocalRing.maximalIdeal V₀ := by
        have hpow_max : (⟨b ^ (k.val + 1), pow_mem hb0 _⟩ : V₀) ∈ IsLocalRing.maximalIdeal V₀ := by
          have heq : (⟨b ^ (k.val + 1), pow_mem hb0 _⟩ : V₀) =
              ⟨b ^ k.val, pow_mem hb0 _⟩ * ⟨b, hb0⟩ := Subtype.ext (pow_succ b k.val)
          rw [heq]; exact Ideal.mul_mem_left _ _ hbmax0
        have heq : (⟨a + b ^ (k.val + 1), hzk0⟩ : V₀) =
            ⟨a, ha₀⟩ + ⟨b ^ (k.val + 1), pow_mem hb0 _⟩ := Subtype.ext rfl
        rw [heq]; exact Ideal.add_mem _ hamax hpow_max
      have hzk_not_last : a + b ^ (k.val + 1) ∉ Vs (Fin.last m) := by
        intro hmem
        have hpow_in : b ^ (k.val + 1) ∈ Vs (Fin.last m) := by simpa using sub_mem hmem ha_last
        have hb_ne0 : b ≠ 0 := fun h0 => hb_not_last (h0 ▸ zero_mem (Vs (Fin.last m)))
        have hbinv := ((Vs (Fin.last m)).mem_or_inv_mem b).resolve_left hb_not_last
        have h1 : b ^ (k.val + 1) * (b⁻¹) ^ k.val = b := by
          rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hb_ne0, one_pow, mul_one]
        exact hb_not_last (h1 ▸ mul_mem hpow_in (pow_mem hbinv _))
      refine ⟨a + b ^ (k.val + 1), hzk0, hzk_max, fun i => ?_⟩
      exact Fin.lastCases hzk_not_last hk_avoid i

/-- Conjugacy of valuation extensions on any finite normal extension `E / K`. -/
theorem exists_algEquiv_valRing_finite_normal {K E : Type u} [Field K] [Field E] [Algebra K E]
    [Module.Finite K E] [Normal K E]
    (𝒪₁ 𝒪₂ : ValuationSubring E)
    (hres : ∀ a : K, algebraMap K E a ∈ 𝒪₁ ↔ algebraMap K E a ∈ 𝒪₂) :
    ∃ σ : E ≃ₐ[K] E, ∀ x : E, x ∈ 𝒪₁ ↔ σ x ∈ 𝒪₂ := by
  classical
  by_contra hnone
  push Not at hnone
  have : Fintype (E ≃ₐ[K] E) := Fintype.ofFinite (E ≃ₐ[K] E)
  let eG : Fin (Fintype.card (E ≃ₐ[K] E)) ≃ (E ≃ₐ[K] E) := (Fintype.equivFin (E ≃ₐ[K] E)).symm
  let pullV : (E ≃ₐ[K] E) → ValuationSubring E := fun σ =>
    { carrier := { x | σ x ∈ 𝒪₁ }
      zero_mem' := by change σ 0 ∈ 𝒪₁; rw [map_zero]; exact zero_mem 𝒪₁
      one_mem' := by change σ 1 ∈ 𝒪₁; rw [map_one]; exact one_mem 𝒪₁
      add_mem' := fun hx hy => by
        change σ (_ + _) ∈ 𝒪₁; rw [map_add]
        exact add_mem (show σ _ ∈ 𝒪₁ from hx) (show σ _ ∈ 𝒪₁ from hy)
      neg_mem' := fun hx => by
        change σ (-_) ∈ 𝒪₁; rw [map_neg]
        exact neg_mem (show σ _ ∈ 𝒪₁ from hx)
      mul_mem' := fun hx hy => by
        change σ (_ * _) ∈ 𝒪₁; rw [map_mul]
        exact mul_mem (show σ _ ∈ 𝒪₁ from hx) (show σ _ ∈ 𝒪₁ from hy)
      mem_or_inv_mem' := fun x => by
        change σ x ∈ 𝒪₁ ∨ σ x⁻¹ ∈ 𝒪₁
        simpa [map_inv₀] using 𝒪₁.mem_or_inv_mem (σ x) }
  have hpull_res : ∀ σ : E ≃ₐ[K] E, ∀ a : K,
      algebraMap K E a ∈ pullV σ ↔ algebraMap K E a ∈ 𝒪₂ := by
    intro σ a
    change σ (algebraMap K E a) ∈ 𝒪₁ ↔ algebraMap K E a ∈ 𝒪₂
    rw [σ.commutes]
    exact hres a
  have hinc : ∀ i : Fin (Fintype.card (E ≃ₐ[K] E)),
      ¬ (𝒪₂ ≤ pullV (eG i)) ∧ ¬ (pullV (eG i) ≤ 𝒪₂) := by
    intro i
    have hne : pullV (eG i) ≠ 𝒪₂ := by
      intro heq
      obtain ⟨x, hx⟩ := hnone (eG i).symm
      have h1 : x ∈ 𝒪₁ ↔ (eG i).symm x ∈ pullV (eG i) := by
        change x ∈ 𝒪₁ ↔ (eG i) ((eG i).symm x) ∈ 𝒪₁
        simp
      rw [heq] at h1
      rcases hx with ⟨h, hn⟩ | ⟨hn, h⟩
      · exact hn (h1.mp h)
      · exact hn (h1.mpr h)
    exact ⟨fun hle => hne (valRing_eq_of_le_of_isAlgebraic 𝒪₂ (pullV (eG i)) hle
        (fun a => (hpull_res (eG i) a).symm)).symm,
      fun hle => hne (valRing_eq_of_le_of_isAlgebraic (pullV (eG i)) 𝒪₂ hle (hpull_res (eG i)))⟩
  obtain ⟨z, hz2, hzmax2, hznot⟩ :=
    exists_mem_maxIdeal_not_mem_others 𝒪₂ (Fintype.card (E ≃ₐ[K] E)) (fun i => pullV (eG i)) hinc
  have hz_ne0 : z ≠ 0 := by
    intro h0
    have := hznot (eG.symm (AlgEquiv.refl))
    rw [eG.apply_symm_apply, h0] at this
    exact this (zero_mem (pullV AlgEquiv.refl))
  let x : E := z⁻¹
  have hx_conj_in1 : ∀ σ : E ≃ₐ[K] E, σ x ∈ 𝒪₁ := by
    intro σ
    have hnot : z ∉ pullV σ := by
      simpa [eG.apply_symm_apply] using hznot (eG.symm σ)
    exact ((pullV σ).mem_or_inv_mem z).resolve_left hnot
  have hx_alg : IsAlgebraic K x := Algebra.IsAlgebraic.isAlgebraic x
  let P : Polynomial K := minpoly K x
  have hP_mon : P.Monic := minpoly.monic hx_alg.isIntegral
  have hP_splits : (P.map (algebraMap K E)).Splits := Normal.splits (F := K) (K := E) inferInstance x
  have hP_roots_in1 : ∀ r ∈ (P.map (algebraMap K E)).roots, r ∈ 𝒪₁ := by
    intro r hr
    have hne0 : P.map (algebraMap K E) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hx_alg.isIntegral)
    have hev : Polynomial.aeval r P = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hne0).mp hr
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hx_alg hev
    rw [← hσ]
    exact hx_conj_in1 σ
  have hP_coeffs_in1 : ∀ i : ℕ, algebraMap K E (P.coeff i) ∈ 𝒪₁ := by
    have hprod : P.map (algebraMap K E) =
        ((P.map (algebraMap K E)).roots.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
      have h1 := Polynomial.Splits.eq_prod_roots hP_splits
      have hlc : (P.map (algebraMap K E)).leadingCoeff = 1 := hP_mon.map (algebraMap K E)
      simpa [hlc] using h1
    have hprod_mem : ∀ (s : Multiset E), (∀ r ∈ s, r ∈ 𝒪₁) →
        ∀ i : ℕ, ((s.map (fun r => Polynomial.X - Polynomial.C r)).prod).coeff i ∈ 𝒪₁ := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty =>
        intro i
        simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
        split_ifs <;> [exact one_mem 𝒪₁; exact zero_mem 𝒪₁]
      | cons r s ih =>
        have hr : r ∈ 𝒪₁ := hs r (Multiset.mem_cons_self r s)
        have hs' : ∀ r' ∈ s, r' ∈ 𝒪₁ := fun r' hr' => hs r' (Multiset.mem_cons_of_mem hr')
        intro i
        rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_C_mul]
        apply sub_mem
        · cases i with
          | zero => simp [zero_mem 𝒪₁]
          | succ j => simpa [Polynomial.coeff_X_mul] using ih hs' j
        · exact mul_mem hr (ih hs' i)
    intro i
    rw [← Polynomial.coeff_map, hprod]
    exact hprod_mem _ hP_roots_in1 i
  have hP_coeffs_in2 : ∀ i : ℕ, algebraMap K E (P.coeff i) ∈ 𝒪₂ :=
    fun i => (hres _).mp (hP_coeffs_in1 i)
  have hPx : Polynomial.aeval x P = 0 := minpoly.aeval K x
  have hsum : ∑ i ∈ Finset.range (P.natDegree + 1), algebraMap K E (P.coeff i) * x ^ i = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at hPx
    exact hPx
  rw [Finset.sum_range_succ, hP_mon.coeff_natDegree, map_one, one_mul] at hsum
  have h1_eq : (1 : E) = -(∑ i ∈ Finset.range P.natDegree,
      algebraMap K E (P.coeff i) * z ^ (P.natDegree - i)) := by
    have hmul : (∑ i ∈ Finset.range P.natDegree, algebraMap K E (P.coeff i) * x ^ i + x ^ P.natDegree) *
        z ^ P.natDegree = 0 := by rw [hsum, zero_mul]
    rw [add_mul, Finset.sum_mul, ← mul_pow, inv_mul_cancel₀ hz_ne0, one_pow] at hmul
    have hterm : ∀ i ∈ Finset.range P.natDegree,
        algebraMap K E (P.coeff i) * x ^ i * z ^ P.natDegree =
          algebraMap K E (P.coeff i) * z ^ (P.natDegree - i) := by
      intro i hi
      have hlt : i < P.natDegree := Finset.mem_range.mp hi
      have hsplit : P.natDegree = i + (P.natDegree - i) := by omega
      rw [mul_assoc]
      congr 1
      conv_lhs => rw [hsplit, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hz_ne0, one_pow, one_mul]
    rw [Finset.sum_congr rfl hterm] at hmul
    linear_combination hmul
  have hsum_mem2 : (∑ i ∈ Finset.range P.natDegree,
      algebraMap K E (P.coeff i) * z ^ (P.natDegree - i)) ∈ 𝒪₂ :=
    sum_mem fun i _ => mul_mem (hP_coeffs_in2 i) (pow_mem hz2 _)
  have hsum_max2 : (⟨∑ i ∈ Finset.range P.natDegree,
      algebraMap K E (P.coeff i) * z ^ (P.natDegree - i), hsum_mem2⟩ : 𝒪₂) ∈
      IsLocalRing.maximalIdeal 𝒪₂ := by
    have heq : (⟨∑ i ∈ Finset.range P.natDegree,
        algebraMap K E (P.coeff i) * z ^ (P.natDegree - i), hsum_mem2⟩ : 𝒪₂) =
        ∑ i ∈ Finset.range P.natDegree,
          ⟨algebraMap K E (P.coeff i), hP_coeffs_in2 i⟩ *
          ⟨z ^ (P.natDegree - i), pow_mem hz2 _⟩ := by
      apply Subtype.ext; simp
    rw [heq]
    apply Ideal.sum_mem
    intro i hi
    have hlt : i < P.natDegree := Finset.mem_range.mp hi
    have hsplit : P.natDegree - i = (P.natDegree - i - 1) + 1 := by omega
    have hpow_max : (⟨z ^ (P.natDegree - i), pow_mem hz2 _⟩ : 𝒪₂) ∈
        IsLocalRing.maximalIdeal 𝒪₂ := by
      have heq' : (⟨z ^ (P.natDegree - i), pow_mem hz2 _⟩ : 𝒪₂) =
          ⟨z ^ (P.natDegree - i - 1), pow_mem hz2 _⟩ * ⟨z, hz2⟩ := by
        apply Subtype.ext; change z ^ (P.natDegree - i) = z ^ (P.natDegree - i - 1) * z
        conv_lhs => rw [hsplit, pow_succ]
      rw [heq']; exact Ideal.mul_mem_left _ _ hzmax2
    exact Ideal.mul_mem_left _ _ hpow_max
  have h1_max2 : (1 : 𝒪₂) ∈ IsLocalRing.maximalIdeal 𝒪₂ := by
    have heq : (1 : 𝒪₂) = -⟨∑ i ∈ Finset.range P.natDegree,
        algebraMap K E (P.coeff i) * z ^ (P.natDegree - i), hsum_mem2⟩ := Subtype.ext h1_eq
    rw [heq]; exact neg_mem hsum_max2
  exact (IsLocalRing.maximalIdeal.isMaximal 𝒪₂).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h1_max2 isUnit_one)

/-- Helper restriction map for `konig_inverse_limit`. -/
private def konigResLE {S : ℕ → Type u} (res : ∀ n, S (n + 1) → S n) :
    ∀ {n m : ℕ}, n ≤ m → S m → S n
  | _n, 0, h => fun x => cast (congrArg S (Nat.le_zero.mp h).symm) x
  | n, m + 1, h =>
    if heq : n = m + 1 then fun x => cast (congrArg S heq.symm) x
    else fun x => konigResLE res (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)) (res m x)

private lemma konigResLE_refl {S : ℕ → Type u} (res : ∀ n, S (n + 1) → S n)
    (n : ℕ) (x : S n) : konigResLE res le_rfl x = x := by
  cases n with
  | zero => rfl
  | succ m => simp [konigResLE]

private lemma konigResLE_succ {S : ℕ → Type u} (res : ∀ n, S (n + 1) → S n)
    {n m : ℕ} (h : n ≤ m) (x : S (m + 1)) :
    konigResLE res (Nat.le_succ_of_le h) x = konigResLE res h (res m x) := by
  have hne' : n ≠ m + 1 := by omega
  simp [konigResLE, hne']

private lemma konigResLE_trans {S : ℕ → Type u} (res : ∀ n, S (n + 1) → S n)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (x : S c) :
    konigResLE res hab (konigResLE res hbc x) = konigResLE res (le_trans hab hbc) x := by
  induction c with
  | zero =>
    have hb0 : b = 0 := Nat.le_zero.mp hbc
    subst hb0
    have ha0 : a = 0 := Nat.le_zero.mp hab
    subst ha0
    simp [konigResLE_refl]
  | succ c ih =>
    rcases eq_or_lt_of_le hbc with rfl | hlt
    · rw [konigResLE_refl]
    · have hbc' : b ≤ c := Nat.lt_succ_iff.mp hlt
      rw [konigResLE_succ res hbc', ih hbc', ← konigResLE_succ res (le_trans hab hbc')]

private lemma konigResLE_step {S : ℕ → Type u} (res : ∀ n, S (n + 1) → S n)
    {n m : ℕ} (h : n + 1 ≤ m) (x : S m) :
    res n (konigResLE res h x) = konigResLE res (Nat.le_of_succ_le h) x := by
  have h1 := konigResLE_trans res (Nat.le_succ n) h x
  rw [konigResLE_succ res le_rfl, konigResLE_refl] at h1
  exact h1

/-- Abstract König's lemma for inverse systems of finite nonempty sets indexed by `ℕ`. -/
private theorem konig_inverse_limit {S : ℕ → Type u}
    [∀ n, Finite (S n)] (hne : ∀ n, Nonempty (S n))
    (res : ∀ n, S (n + 1) → S n) :
    ∃ f : ∀ n, S n, ∀ n, res n (f (n + 1)) = f n := by
  classical
  let Good : ∀ n, S n → Prop := fun n x =>
    ∀ m (hnm : n ≤ m), ∃ y : S m, konigResLE res hnm y = x
  have hex_good0 : ∃ x : S 0, Good 0 x := by
    by_contra hnone
    push Not at hnone
    have hbad : ∀ x : S 0, ∃ m : ℕ, ∀ y : S m, konigResLE res (Nat.zero_le m) y ≠ x := fun x => by
      have hx := hnone x
      simp only [Good, not_forall, not_exists] at hx
      obtain ⟨m, _, hm⟩ := hx
      exact ⟨m, hm⟩
    choose M hM using hbad
    have : Fintype (S 0) := Fintype.ofFinite (S 0)
    let Mmax := Finset.univ.sup M
    obtain ⟨y⟩ := hne Mmax
    let x₀ : S 0 := konigResLE res (Nat.zero_le Mmax) y
    have hle : M x₀ ≤ Mmax := Finset.le_sup (Finset.mem_univ x₀)
    exact hM x₀ (konigResLE res hle y) (konigResLE_trans res (Nat.zero_le (M x₀)) hle y)
  have hstep : ∀ n (x : S n), Good n x → ∃ x' : S (n + 1), Good (n + 1) x' ∧ res n x' = x := by
    intro n x hx
    by_contra hnone
    push Not at hnone
    have : Fintype (S (n + 1)) := Fintype.ofFinite (S (n + 1))
    let Fib : Finset (S (n + 1)) := Finset.univ.filter (fun x' => res n x' = x)
    have hbad : ∀ x' ∈ Fib, ∃ m : ℕ, ∃ hm : n + 1 ≤ m, ∀ y : S m, konigResLE res hm y ≠ x' := by
      intro x' hx'
      have hng : ¬ Good (n + 1) x' := fun hg => hnone x' hg (Finset.mem_filter.mp hx').2
      simp only [Good, not_forall, not_exists] at hng
      exact hng
    let M : S (n + 1) → ℕ := fun x' =>
      if h : x' ∈ Fib then Classical.choose (hbad x' h) else n + 1
    let Mmax := max (n + 1) (Fib.sup M)
    have hnm : n ≤ Mmax := le_trans (Nat.le_succ n) (le_max_left _ _)
    obtain ⟨y, hy⟩ := hx Mmax hnm
    have hn1m : n + 1 ≤ Mmax := le_max_left _ _
    let x' : S (n + 1) := konigResLE res hn1m y
    have hres_x' : res n x' = x := (konigResLE_step res hn1m y).trans hy
    have hx'F : x' ∈ Fib := Finset.mem_filter.mpr ⟨Finset.mem_univ x', hres_x'⟩
    obtain ⟨hm1, hm2⟩ := Classical.choose_spec (hbad x' hx'F)
    have hle : M x' ≤ Mmax := le_trans (Finset.le_sup hx'F) (le_max_right _ _)
    have hMx'_eq : M x' = Classical.choose (hbad x' hx'F) := by simp [M, hx'F]
    rw [hMx'_eq] at hle
    exact hm2 (konigResLE res hle y) (konigResLE_trans res hm1 hle y)
  let seq : ∀ n, { x : S n // Good n x } := fun n =>
    Nat.rec ⟨Classical.choose hex_good0, Classical.choose_spec hex_good0⟩
      (fun k ih =>
        let h := hstep k ih.1 ih.2
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩) n
  refine ⟨fun n => (seq n).1, fun n => ?_⟩
  exact (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2

private def normalChain {K Kbar : Type u} [Field K] [Field Kbar] [Algebra K Kbar]
    (enum : ℕ → Kbar) : ℕ → IntermediateField K Kbar
  | 0 => ⊥
  | k + 1 => IntermediateField.normalClosure K
      ↥(normalChain enum k ⊔ IntermediateField.adjoin K ({enum k} : Set Kbar)) Kbar

/-- Conjugacy of valuation extensions on a countable algebraic closure `K̄ / K`. -/
theorem exists_algEquiv_valRing_countable_algClosed {K Kbar : Type u} [Field K] [Field Kbar]
    [Algebra K Kbar] [Algebra.IsAlgebraic K Kbar] [IsAlgClosed Kbar] [Countable Kbar]
    (𝒪₁ 𝒪₂ : ValuationSubring Kbar)
    (hres : ∀ a : K, algebraMap K Kbar a ∈ 𝒪₁ ↔ algebraMap K Kbar a ∈ 𝒪₂) :
    ∃ σ : Kbar ≃ₐ[K] Kbar, ∀ x : Kbar, x ∈ 𝒪₁ ↔ σ x ∈ 𝒪₂ := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat Kbar
  let L : ℕ → IntermediateField K Kbar := normalChain enum
  have hL_mono : ∀ n, L n ≤ L (n + 1) := by
    intro n
    exact le_trans le_sup_left (IntermediateField.le_normalClosure _)
  have hL_mono_le : ∀ {m n : ℕ}, n ≤ m → L n ≤ L m := by
    intro m n hnm
    induction m with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hnm with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) (hL_mono k)
  have hL_enum : ∀ n, enum n ∈ L (n + 1) := by
    intro n
    have hmem : enum n ∈ IntermediateField.adjoin K ({enum n} : Set Kbar) :=
      IntermediateField.mem_adjoin_simple_self K (enum n)
    have hle : IntermediateField.adjoin K ({enum n} : Set Kbar) ≤ L (n + 1) :=
      le_trans le_sup_right (IntermediateField.le_normalClosure _)
    exact hle hmem
  have hL_normal : ∀ n, Normal K ↥(L n) := by
    have : Normal K Kbar := { toIsAlgebraic := inferInstance, splits' := fun x => IsAlgClosed.splits _ }
    intro n
    cases n with
    | zero =>
      exact inferInstanceAs (Normal K ↥(⊥ : IntermediateField K Kbar))
    | succ k =>
      exact normalClosure.normal K
        ↥(L k ⊔ IntermediateField.adjoin K ({enum k} : Set Kbar)) Kbar
  have hL_finite : ∀ n, Module.Finite K ↥(L n) := by
    intro n
    induction n with
    | zero =>
      exact inferInstanceAs (Module.Finite K ↥(⊥ : IntermediateField K Kbar))
    | succ k ih =>
      have : FiniteDimensional K ↥(L k) := ih
      have : FiniteDimensional K ↥(IntermediateField.adjoin K ({enum k} : Set Kbar)) :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (enum k)).isIntegral
      have : FiniteDimensional K ↥(L k ⊔ IntermediateField.adjoin K ({enum k} : Set Kbar)) :=
        IntermediateField.finiteDimensional_sup (L k) _
      exact normalClosure.is_finiteDimensional K
        ↥(L k ⊔ IntermediateField.adjoin K ({enum k} : Set Kbar)) Kbar
  let V1 : ∀ n, ValuationSubring ↥(L n) := fun n =>
    { carrier := { x | (x : Kbar) ∈ 𝒪₁ }
      zero_mem' := zero_mem 𝒪₁
      one_mem' := one_mem 𝒪₁
      add_mem' := fun hx hy => add_mem (show (_ : Kbar) ∈ 𝒪₁ from hx) (show (_ : Kbar) ∈ 𝒪₁ from hy)
      neg_mem' := fun hx => neg_mem (show (_ : Kbar) ∈ 𝒪₁ from hx)
      mul_mem' := fun hx hy => mul_mem (show (_ : Kbar) ∈ 𝒪₁ from hx) (show (_ : Kbar) ∈ 𝒪₁ from hy)
      mem_or_inv_mem' := fun x => by
        change (x : Kbar) ∈ 𝒪₁ ∨ ((x⁻¹ : ↥(L n)) : Kbar) ∈ 𝒪₁
        exact 𝒪₁.mem_or_inv_mem (x : Kbar) }
  let V2 : ∀ n, ValuationSubring ↥(L n) := fun n =>
    { carrier := { x | (x : Kbar) ∈ 𝒪₂ }
      zero_mem' := zero_mem 𝒪₂
      one_mem' := one_mem 𝒪₂
      add_mem' := fun hx hy => add_mem (show (_ : Kbar) ∈ 𝒪₂ from hx) (show (_ : Kbar) ∈ 𝒪₂ from hy)
      neg_mem' := fun hx => neg_mem (show (_ : Kbar) ∈ 𝒪₂ from hx)
      mul_mem' := fun hx hy => mul_mem (show (_ : Kbar) ∈ 𝒪₂ from hx) (show (_ : Kbar) ∈ 𝒪₂ from hy)
      mem_or_inv_mem' := fun x => by
        change (x : Kbar) ∈ 𝒪₂ ∨ ((x⁻¹ : ↥(L n)) : Kbar) ∈ 𝒪₂
        exact 𝒪₂.mem_or_inv_mem (x : Kbar) }
  let S : ℕ → Type u := fun n =>
    { τ : ↥(L n) ≃ₐ[K] ↥(L n) // ∀ x : ↥(L n), x ∈ V1 n ↔ τ x ∈ V2 n }
  have : ∀ n, Finite (S n) := fun n => by
    have := hL_finite n
    exact Subtype.finite
  have hS_ne : ∀ n, Nonempty (S n) := fun n => by
    have := hL_finite n
    have := hL_normal n
    obtain ⟨τ, hτ⟩ := exists_algEquiv_valRing_finite_normal (V1 n) (V2 n) (fun a => hres a)
    exact ⟨⟨τ, hτ⟩⟩
  let incl : ∀ n, ↥(L n) →ₐ[K] ↥(L (n + 1)) := fun n => IntermediateField.inclusion (hL_mono n)
  let res : ∀ n, S (n + 1) → S n := fun n τ =>
    haveI : Normal K ↥(L n) := hL_normal n
    letI : Algebra ↥(L n) ↥(L (n + 1)) := (incl n).toAlgebra
    haveI : IsScalarTower K ↥(L n) ↥(L (n + 1)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let τ' : ↥(L n) ≃ₐ[K] ↥(L n) := τ.1.restrictNormal ↥(L n)
    ⟨τ', fun x => by
      have hcomm : (incl n) (τ' x) = τ.1 (incl n x) :=
        AlgEquiv.restrictNormal_commutes τ.1 ↥(L n) x
      have hval : ((τ' x : ↥(L n)) : Kbar) = ((τ.1 (incl n x) : ↥(L (n + 1))) : Kbar) :=
        congrArg Subtype.val hcomm
      change (x : Kbar) ∈ 𝒪₁ ↔ ((τ' x : ↥(L n)) : Kbar) ∈ 𝒪₂
      rw [hval]
      exact τ.2 (incl n x)⟩
  obtain ⟨f, hf⟩ := konig_inverse_limit hS_ne res
  have hf_compat : ∀ n (x : ↥(L n)), (((f (n + 1)).1 (incl n x) : ↥(L (n + 1))) : Kbar) =
      (((f n).1 x : ↥(L n)) : Kbar) := by
    intro n x
    have h2 : (res n (f (n + 1))).1 x = (f n).1 x := congrArg (fun s => s.1 x) (hf n)
    have : Normal K ↥(L n) := hL_normal n
    let _ : Algebra ↥(L n) ↥(L (n + 1)) := (incl n).toAlgebra
    have : IsScalarTower K ↥(L n) ↥(L (n + 1)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hcomm := AlgEquiv.restrictNormal_commutes (f (n + 1)).1 ↥(L n) x
    exact (congrArg Subtype.val hcomm).symm.trans (congrArg Subtype.val h2)
  have hf_compat_le : ∀ {m n : ℕ} (hnm : n ≤ m) (x : ↥(L n)),
      (((f m).1 ⟨x.1, hL_mono_le hnm x.2⟩ : ↥(L m)) : Kbar) = (((f n).1 x : ↥(L n)) : Kbar) := by
    intro m n hnm
    induction m with
    | zero =>
      intro x
      have hn0 : n = 0 := by omega
      subst hn0; rfl
    | succ m ih =>
      intro x
      rcases eq_or_lt_of_le hnm with rfl | hlt
      · rfl
      · have hle : n ≤ m := Nat.lt_succ_iff.mp hlt
        exact (hf_compat m ⟨x.1, hL_mono_le hle x.2⟩).trans (ih hle x)
  have hcover : ∀ x : Kbar, ∃ n : ℕ, x ∈ L n := fun x => by
    obtain ⟨k, hk⟩ := henum x
    exact ⟨k + 1, hk ▸ hL_enum k⟩
  let σFun : Kbar → Kbar := fun x =>
    let n := Classical.choose (hcover x)
    ((f n).1 ⟨x, Classical.choose_spec (hcover x)⟩ : Kbar)
  have hσ_eq : ∀ (n : ℕ) (x : Kbar) (hx : x ∈ L n), σFun x = ((f n).1 ⟨x, hx⟩ : Kbar) := by
    intro n x hx
    set m := Classical.choose (hcover x)
    have hm : x ∈ L m := Classical.choose_spec (hcover x)
    show ((f m).1 ⟨x, hm⟩ : Kbar) = ((f n).1 ⟨x, hx⟩ : Kbar)
    rcases le_total m n with hmn | hnm
    · exact (hf_compat_le hmn ⟨x, hm⟩).symm
    · exact hf_compat_le hnm ⟨x, hx⟩
  let σHom : Kbar →ₐ[K] Kbar :=
    { toFun := σFun
      map_one' := by
        rw [hσ_eq 0 1 (L 0).one_mem]
        change (((f 0).1 1 : ↥(L 0)) : Kbar) = 1
        simp
      map_mul' := fun x y => by
        obtain ⟨nx, hnx⟩ := hcover x
        obtain ⟨ny, hny⟩ := hcover y
        let N := max nx ny
        have hNx : x ∈ L N := hL_mono_le (le_max_left _ _) hnx
        have hNy : y ∈ L N := hL_mono_le (le_max_right _ _) hny
        rw [hσ_eq N (x * y) ((L N).mul_mem hNx hNy), hσ_eq N x hNx, hσ_eq N y hNy]
        change (((f N).1 (⟨x, hNx⟩ * ⟨y, hNy⟩) : ↥(L N)) : Kbar) = _
        rw [map_mul]; rfl
      map_zero' := by
        rw [hσ_eq 0 0 (L 0).zero_mem]
        change (((f 0).1 0 : ↥(L 0)) : Kbar) = 0
        simp
      map_add' := fun x y => by
        obtain ⟨nx, hnx⟩ := hcover x
        obtain ⟨ny, hny⟩ := hcover y
        let N := max nx ny
        have hNx : x ∈ L N := hL_mono_le (le_max_left _ _) hnx
        have hNy : y ∈ L N := hL_mono_le (le_max_right _ _) hny
        rw [hσ_eq N (x + y) ((L N).add_mem hNx hNy), hσ_eq N x hNx, hσ_eq N y hNy]
        change (((f N).1 (⟨x, hNx⟩ + ⟨y, hNy⟩) : ↥(L N)) : Kbar) = _
        rw [map_add]; rfl
      commutes' := fun a => by
        rw [hσ_eq 0 (algebraMap K Kbar a) ((L 0).algebraMap_mem a)]
        change (((f 0).1 (algebraMap K ↥(L 0) a) : ↥(L 0)) : Kbar) = algebraMap K Kbar a
        rw [(f 0).1.commutes]; rfl }
  have hsurj : Function.Surjective σHom := by
    intro y
    obtain ⟨n, hn⟩ := hcover y
    let x : ↥(L n) := (f n).1.symm ⟨y, hn⟩
    refine ⟨x.1, ?_⟩
    change σFun x.1 = y
    rw [hσ_eq n x.1 x.2]
    change (((f n).1 ((f n).1.symm ⟨y, hn⟩) : ↥(L n)) : Kbar) = y
    simp
  let σ : Kbar ≃ₐ[K] Kbar := AlgEquiv.ofBijective σHom ⟨σHom.injective, hsurj⟩
  refine ⟨σ, fun x => ?_⟩
  obtain ⟨n, hn⟩ := hcover x
  change x ∈ 𝒪₁ ↔ σFun x ∈ 𝒪₂
  rw [hσ_eq n x hn]
  exact (f n).2 ⟨x, hn⟩

end ValuationConjugacy

/-! ### Section 4: Swiss-Cheese Realization, Back-and-Forth, and Robinson Completeness -/

section RobinsonCompleteness

section ValPreorder

variable {E : Type u} [Field E] (𝒪 : ValuationSubring E)

/-- Multiplicative valuation comparison `v(x) ≤ v(y)` directly in terms of `𝒪`. -/
def valLe (x y : E) : Prop := x = 0 ∨ (y ≠ 0 ∧ x / y ∈ 𝒪)

/-- Strict multiplicative valuation comparison `v(x) < v(y)`. -/
def valLt (x y : E) : Prop := ¬ valLe 𝒪 y x

/-- Valuation equality `v(x) = v(y)`. -/
def valEq (x y : E) : Prop := valLe 𝒪 x y ∧ valLe 𝒪 y x

lemma valLe_refl (x : E) : valLe 𝒪 x x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr ⟨hx, by rw [div_self hx]; exact one_mem 𝒪⟩

lemma valLe_zero_left (y : E) : valLe 𝒪 0 y := Or.inl rfl

lemma valLe_zero_right {x : E} : valLe 𝒪 x 0 ↔ x = 0 := by
  simp [valLe]

lemma valLe_one_iff (x : E) : valLe 𝒪 x 1 ↔ x ∈ 𝒪 := by
  simp only [valLe, ne_eq, one_ne_zero, not_false_eq_true, div_one, true_and]
  exact ⟨fun h => h.elim (fun h0 => h0 ▸ zero_mem 𝒪) id, fun h => Or.inr h⟩

lemma valLe_trans {x y z : E} (hxy : valLe 𝒪 x y) (hyz : valLe 𝒪 y z) : valLe 𝒪 x z := by
  rcases hxy with rfl | ⟨hy0, hxy⟩
  · exact Or.inl rfl
  · rcases hyz with rfl | ⟨hz0, hyz⟩
    · exact (hy0 rfl).elim
    · refine Or.inr ⟨hz0, ?_⟩
      have hmul : x / z = (x / y) * (y / z) := by field_simp [hy0, hz0]
      rw [hmul]; exact mul_mem hxy hyz

lemma valLe_total (x y : E) : valLe 𝒪 x y ∨ valLe 𝒪 y x := by
  by_cases hx : x = 0
  · exact Or.inl (Or.inl hx)
  · by_cases hy : y = 0
    · exact Or.inr (Or.inl hy)
    · rcases 𝒪.mem_or_inv_mem (x / y) with h | h
      · exact Or.inl (Or.inr ⟨hy, h⟩)
      · exact Or.inr (Or.inr ⟨hx, by simpa [inv_div] using h⟩)

lemma valLt_iff_not_valLe (x y : E) : valLt 𝒪 x y ↔ ¬ valLe 𝒪 y x := Iff.rfl

lemma valLe_of_valLt {x y : E} (h : valLt 𝒪 x y) : valLe 𝒪 x y :=
  (valLe_total 𝒪 x y).resolve_right h

lemma valLt_of_valLt_of_valLe {x y z : E} (hxy : valLt 𝒪 x y) (hyz : valLe 𝒪 y z) :
    valLt 𝒪 x z :=
  fun hzx => hxy (valLe_trans 𝒪 hyz hzx)

lemma valLt_of_valLe_of_valLt {x y z : E} (hxy : valLe 𝒪 x y) (hyz : valLt 𝒪 y z) :
    valLt 𝒪 x z :=
  fun hzx => hyz (valLe_trans 𝒪 hzx hxy)

lemma valLt_trans {x y z : E} (hxy : valLt 𝒪 x y) (hyz : valLt 𝒪 y z) : valLt 𝒪 x z :=
  valLt_of_valLt_of_valLe 𝒪 hxy (valLe_of_valLt 𝒪 hyz)

lemma valEq_refl (x : E) : valEq 𝒪 x x := ⟨valLe_refl 𝒪 x, valLe_refl 𝒪 x⟩
lemma valEq_symm {x y : E} (h : valEq 𝒪 x y) : valEq 𝒪 y x := ⟨h.2, h.1⟩
lemma valEq_trans {x y z : E} (h₁ : valEq 𝒪 x y) (h₂ : valEq 𝒪 y z) : valEq 𝒪 x z :=
  ⟨valLe_trans 𝒪 h₁.1 h₂.1, valLe_trans 𝒪 h₂.2 h₁.2⟩

lemma valLe_mul {x₁ y₁ x₂ y₂ : E} (h₁ : valLe 𝒪 x₁ y₁) (h₂ : valLe 𝒪 x₂ y₂) :
    valLe 𝒪 (x₁ * x₂) (y₁ * y₂) := by
  rcases h₁ with rfl | ⟨hy₁, h1⟩
  · simp [valLe]
  · rcases h₂ with rfl | ⟨hy₂, h2⟩
    · simp [valLe]
    · refine Or.inr ⟨mul_ne_zero hy₁ hy₂, ?_⟩
      have hdiv : (x₁ * x₂) / (y₁ * y₂) = (x₁ / y₁) * (x₂ / y₂) := by field_simp [hy₁, hy₂]
      rw [hdiv]; exact mul_mem h1 h2

lemma valEq_mul {x₁ y₁ x₂ y₂ : E} (h₁ : valEq 𝒪 x₁ y₁) (h₂ : valEq 𝒪 x₂ y₂) :
    valEq 𝒪 (x₁ * x₂) (y₁ * y₂) :=
  ⟨valLe_mul 𝒪 h₁.1 h₂.1, valLe_mul 𝒪 h₁.2 h₂.2⟩

lemma valEq_pow {x y : E} (h : valEq 𝒪 x y) (n : ℕ) : valEq 𝒪 (x ^ n) (y ^ n) := by
  induction n with
  | zero => simp [valEq_refl]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact valEq_mul 𝒪 ih h

lemma valLe_mul_cancel_left {c x y : E} (hc : c ≠ 0) :
    valLe 𝒪 (c * x) (c * y) ↔ valLe 𝒪 x y := by
  constructor
  · intro h
    have hinv := valLe_mul 𝒪 (valLe_refl 𝒪 c⁻¹) h
    simpa [← mul_assoc, inv_mul_cancel₀ hc] using hinv
  · exact valLe_mul 𝒪 (valLe_refl 𝒪 c)

lemma valLt_mul_cancel_left {c x y : E} (hc : c ≠ 0) :
    valLt 𝒪 (c * x) (c * y) ↔ valLt 𝒪 x y :=
  not_congr (valLe_mul_cancel_left 𝒪 hc)

lemma valLt_mul {x₁ y₁ x₂ y₂ : E} (h₁ : valLt 𝒪 x₁ y₁) (h₂ : valLe 𝒪 x₂ y₂) (hy₂ : y₂ ≠ 0) :
    valLt 𝒪 (x₁ * x₂) (y₁ * y₂) := by
  by_cases hx₂ : x₂ = 0
  · subst hx₂
    rw [mul_zero]
    intro hle
    rcases hle with h0 | ⟨hx0, _⟩
    · have hy₁ : y₁ ≠ 0 := fun hy1 => h₁ (hy1 ▸ valLe_zero_left 𝒪 x₁)
      exact mul_ne_zero hy₁ hy₂ h0
    · exact hx0 rfl
  · intro hle
    have h1 := valLe_mul 𝒪 hle (valLe_refl 𝒪 y₂⁻¹)
    have h2 : valLe 𝒪 (y₁ * y₂ * y₂⁻¹) (x₁ * x₂ * y₂⁻¹) := h1
    rw [mul_assoc, mul_inv_cancel₀ hy₂, mul_one] at h2
    have h3 : valLe 𝒪 (x₁ * (x₂ * y₂⁻¹)) (x₁ * 1) := by
      apply valLe_mul 𝒪 (valLe_refl 𝒪 x₁)
      rw [valLe_one_iff]
      rcases h₂ with h0 | ⟨_, hm⟩
      · exact (hx₂ h0).elim
      · simpa [div_eq_mul_inv] using hm
    rw [mul_one, ← mul_assoc] at h3
    exact h₁ (valLe_trans 𝒪 h2 h3)

lemma valLe_pow_iff {x y : E} {k : ℕ} (hk : 0 < k) :
    valLe 𝒪 (x ^ k) (y ^ k) ↔ valLe 𝒪 x y := by
  constructor
  · intro h
    by_contra hnot
    have hlt : valLt 𝒪 y x := hnot
    have hpow_lt : ∀ m : ℕ, 0 < m → valLt 𝒪 (y ^ m) (x ^ m) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simpa using hlt
        · rw [pow_succ, pow_succ]
          have hx0 : x ≠ 0 := fun h0 => hlt (h0 ▸ valLe_zero_left 𝒪 y)
          exact valLt_mul 𝒪 (ih (Nat.pos_of_ne_zero hm0)) (valLe_of_valLt 𝒪 hlt) hx0
    exact hpow_lt k hk h
  · intro h
    clear hk
    induction k with
    | zero => simp [valLe_refl]
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact valLe_mul 𝒪 ih h

lemma valLt_pow_iff {x y : E} {k : ℕ} (hk : 0 < k) :
    valLt 𝒪 (x ^ k) (y ^ k) ↔ valLt 𝒪 x y :=
  not_congr (valLe_pow_iff 𝒪 hk)

lemma valLe_add_of_valLe {x y z : E} (hx : valLe 𝒪 x z) (hy : valLe 𝒪 y z) :
    valLe 𝒪 (x + y) z := by
  by_cases hz : z = 0
  · subst hz
    rw [valLe_zero_right] at hx hy ⊢
    simp [hx, hy]
  · refine Or.inr ⟨hz, ?_⟩
    rw [add_div]
    have hx' : x / z ∈ 𝒪 := hx.elim (fun h0 => by simp [h0, zero_mem 𝒪]) (fun h => h.2)
    have hy' : y / z ∈ 𝒪 := hy.elim (fun h0 => by simp [h0, zero_mem 𝒪]) (fun h => h.2)
    exact add_mem hx' hy'

lemma valLe_neg (x : E) : valLe 𝒪 (-x) x := by
  by_cases hx : x = 0
  · subst hx; exact Or.inl (by simp)
  · refine Or.inr ⟨hx, ?_⟩
    rw [neg_div, div_self hx]
    exact neg_mem (one_mem 𝒪)

lemma valEq_neg (x : E) : valEq 𝒪 (-x) x :=
  ⟨valLe_neg 𝒪 x, by simpa using valLe_neg 𝒪 (-x)⟩

/-- Strict ultrametric equality: if `v(x) < v(y)`, then `v(x + y) = v(y)`. -/
lemma valEq_add_of_valLt {x y : E} (h : valLt 𝒪 x y) : valEq 𝒪 (x + y) y := by
  refine ⟨valLe_add_of_valLe 𝒪 (valLe_of_valLt 𝒪 h) (valLe_refl 𝒪 y), ?_⟩
  by_contra hnot
  have hlt : valLt 𝒪 (x + y) y := hnot
  have hy_eq : y = (x + y) + (-x) := by ring
  rcases valLe_total 𝒪 (x + y) (-x) with h12 | h21
  · have hle : valLe 𝒪 ((x + y) + (-x)) (-x) := valLe_add_of_valLe 𝒪 h12 (valLe_refl 𝒪 (-x))
    rw [← hy_eq] at hle
    exact h (valLe_trans 𝒪 hle (valLe_neg 𝒪 x))
  · have hle : valLe 𝒪 ((x + y) + (-x)) (x + y) := valLe_add_of_valLe 𝒪 (valLe_refl 𝒪 (x + y)) h21
    rw [← hy_eq] at hle
    exact hlt hle

lemma valEq_zero_iff {x y : E} (h : valEq 𝒪 x y) : x = 0 ↔ y = 0 := by
  constructor
  · intro hx; subst hx; exact (valLe_zero_right 𝒪).mp h.2
  · intro hy; subst hy; exact (valLe_zero_right 𝒪).mp h.1

lemma valLe_finset_min {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → E) :
    ∃ i ∈ s, ∀ j ∈ s, valLe 𝒪 (f i) (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    by_cases hsn : s.Nonempty
    · obtain ⟨i, his, hi⟩ := ih hsn
      rcases valLe_total 𝒪 (f a) (f i) with h | h
      · refine ⟨a, Finset.mem_insert_self a s, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact valLe_refl 𝒪 _
        · exact valLe_trans 𝒪 h (hi j hjs)
      · refine ⟨i, Finset.mem_insert_of_mem his, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact h
        · exact hi j hjs
    · rw [Finset.not_nonempty_iff_eq_empty] at hsn
      subst hsn
      exact ⟨a, Finset.mem_insert_self a ∅, fun j hj => by
        rw [Finset.mem_singleton.mp hj]; exact valLe_refl 𝒪 _⟩

lemma valLe_finset_max {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → E) :
    ∃ i ∈ s, ∀ j ∈ s, valLe 𝒪 (f j) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    by_cases hsn : s.Nonempty
    · obtain ⟨i, his, hi⟩ := ih hsn
      rcases valLe_total 𝒪 (f i) (f a) with h | h
      · refine ⟨a, Finset.mem_insert_self a s, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact valLe_refl 𝒪 _
        · exact valLe_trans 𝒪 (hi j hjs) h
      · refine ⟨i, Finset.mem_insert_of_mem his, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact h
        · exact hi j hjs
    · rw [Finset.not_nonempty_iff_eq_empty] at hsn
      subst hsn
      exact ⟨a, Finset.mem_insert_self a ∅, fun j hj => by
        rw [Finset.mem_singleton.mp hj]; exact valLe_refl 𝒪 _⟩

/-- Every element of an algebraically closed valued field `E` integral over `𝒪` lies in `𝒪`. -/
lemma mem_valRing_of_monic_root {P : Polynomial 𝒪} (hP : P.Monic) {u : E}
    (hu : (P.map 𝒪.subtype).eval u = 0) : u ∈ 𝒪 := by
  by_contra hu_not
  have hu0 : u ≠ 0 := fun h0 => hu_not (h0 ▸ zero_mem 𝒪)
  have hinv_mem : u⁻¹ ∈ 𝒪 := (𝒪.mem_or_inv_mem u).resolve_left hu_not
  have hinv_max : (⟨u⁻¹, hinv_mem⟩ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪 :=
    (mem_maxIdeal_valRing_iff 𝒪 ⟨u⁻¹, hinv_mem⟩).mpr (Or.inr (by simpa [inv_inv] using hu_not))
  have hsum : ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : E) * u ^ i = 0 := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective Subtype.coe_injective] at hu
    simpa [Polynomial.coeff_map] using hu
  rw [Finset.sum_range_succ, hP.coeff_natDegree, OneMemClass.coe_one, one_mul] at hsum
  have h1_eq : (1 : E) = -(∑ i ∈ Finset.range P.natDegree,
      (P.coeff i : E) * (u⁻¹) ^ (P.natDegree - i)) := by
    have hmul : (∑ i ∈ Finset.range P.natDegree, (P.coeff i : E) * u ^ i + u ^ P.natDegree) *
        (u⁻¹) ^ P.natDegree = 0 := by rw [hsum, zero_mul]
    rw [add_mul, Finset.sum_mul, ← mul_pow, mul_inv_cancel₀ hu0, one_pow] at hmul
    have hterm : ∀ i ∈ Finset.range P.natDegree,
        (P.coeff i : E) * u ^ i * (u⁻¹) ^ P.natDegree =
          (P.coeff i : E) * (u⁻¹) ^ (P.natDegree - i) := by
      intro i hi
      have hlt : i < P.natDegree := Finset.mem_range.mp hi
      have hsplit : P.natDegree = i + (P.natDegree - i) := by omega
      rw [mul_assoc]; congr 1
      conv_lhs => rw [hsplit, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu0, one_pow, one_mul]
    rw [Finset.sum_congr rfl hterm] at hmul
    linear_combination hmul
  have hsum_mem : (∑ i ∈ Finset.range P.natDegree,
      (P.coeff i : E) * (u⁻¹) ^ (P.natDegree - i)) ∈ 𝒪 :=
    sum_mem fun i _ => mul_mem (P.coeff i).2 (pow_mem hinv_mem _)
  have hsum_max : (⟨∑ i ∈ Finset.range P.natDegree,
      (P.coeff i : E) * (u⁻¹) ^ (P.natDegree - i), hsum_mem⟩ : 𝒪) ∈
      IsLocalRing.maximalIdeal 𝒪 := by
    have heq : (⟨∑ i ∈ Finset.range P.natDegree,
        (P.coeff i : E) * (u⁻¹) ^ (P.natDegree - i), hsum_mem⟩ : 𝒪) =
        ∑ i ∈ Finset.range P.natDegree,
          P.coeff i * ⟨(u⁻¹) ^ (P.natDegree - i), pow_mem hinv_mem _⟩ := by
      apply Subtype.ext; simp
    rw [heq]
    apply Ideal.sum_mem
    intro i hi
    have hlt : i < P.natDegree := Finset.mem_range.mp hi
    have hsplit : P.natDegree - i = (P.natDegree - i - 1) + 1 := by omega
    have hpow_max : (⟨(u⁻¹) ^ (P.natDegree - i), pow_mem hinv_mem _⟩ : 𝒪) ∈
        IsLocalRing.maximalIdeal 𝒪 := by
      have heq' : (⟨(u⁻¹) ^ (P.natDegree - i), pow_mem hinv_mem _⟩ : 𝒪) =
          ⟨(u⁻¹) ^ (P.natDegree - i - 1), pow_mem hinv_mem _⟩ * ⟨u⁻¹, hinv_mem⟩ := by
        apply Subtype.ext; change (u⁻¹) ^ (P.natDegree - i) = (u⁻¹) ^ (P.natDegree - i - 1) * u⁻¹
        conv_lhs => rw [hsplit, pow_succ]
      rw [heq']; exact Ideal.mul_mem_left _ _ hinv_max
    exact Ideal.mul_mem_left _ _ hpow_max
  have h1_max : (1 : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪 := by
    have heq : (1 : 𝒪) = -⟨∑ i ∈ Finset.range P.natDegree,
        (P.coeff i : E) * (u⁻¹) ^ (P.natDegree - i), hsum_mem⟩ := Subtype.ext h1_eq
    rw [heq]; exact neg_mem hsum_max
  exact (IsLocalRing.maximalIdeal.isMaximal 𝒪).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h1_max isUnit_one)

/-- In an algebraically closed valued field `(E, 𝒪)`, for any finite set `T ⊆ 𝒪`, there exists
a unit `u ∈ 𝒪ˣ` such that `u - t ∈ 𝒪ˣ` (i.e. `valEq 𝒪 (u - t) 1`) for every `t ∈ T`. -/
lemma exists_unit_avoid_residues [IsAlgClosed E] (T : Finset E) (hT : ∀ t ∈ T, t ∈ 𝒪) :
    ∃ u : E, valEq 𝒪 u 1 ∧ ∀ t ∈ T, valEq 𝒪 (u - t) 1 := by
  classical
  -- Include 0 in T so u ≠ 0 mod 𝔪 automatically!
  let T' : Finset 𝒪 := (insert (0 : E) T).attach.image (fun x =>
    ⟨x.1, by
      rcases Finset.mem_insert.mp x.2 with hx0 | hx
      · rw [hx0]; exact zero_mem 𝒪
      · exact hT x.1 hx⟩)
  let H : Polynomial 𝒪 := 1 + ∏ t ∈ T', (Polynomial.X - Polynomial.C t)
  have hT'_pos : 0 < T'.card := by
    apply Finset.card_pos.mpr
    refine ⟨0, Finset.mem_image.mpr ⟨⟨0, Finset.mem_insert_self 0 T⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hprod_mon : (∏ t ∈ T', (Polynomial.X - Polynomial.C t)).Monic :=
    Polynomial.monic_prod_of_monic T' _ (fun t _ => Polynomial.monic_X_sub_C t)
  have hprod_deg : (∏ t ∈ T', (Polynomial.X - Polynomial.C t)).natDegree = T'.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C t)]
    simp
  have hH_mon : H.Monic := by
    change (1 + ∏ t ∈ T', (Polynomial.X - Polynomial.C t)).Monic
    rw [add_comm]
    apply Polynomial.Monic.add_of_left hprod_mon
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hprod_mon.ne_zero, hprod_deg]
    exact_mod_cast hT'_pos
  have hH_deg_pos : 0 < H.natDegree := by
    have hdeg_eq : H.degree = (T'.card : WithBot ℕ) := by
      change (1 + ∏ t ∈ T', (Polynomial.X - Polynomial.C t)).degree = _
      rw [add_comm, Polynomial.degree_add_eq_left_of_degree_lt]
      · rw [Polynomial.degree_eq_natDegree hprod_mon.ne_zero, hprod_deg]
      · rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hprod_mon.ne_zero, hprod_deg]
        exact_mod_cast hT'_pos
    have hne : H ≠ 0 := hH_mon.ne_zero
    rw [Polynomial.degree_eq_natDegree hne] at hdeg_eq
    have : H.natDegree = T'.card := WithBot.coe_injective hdeg_eq
    omega
  have hmap_deg : (H.map 𝒪.subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective Subtype.coe_injective,
      Polynomial.degree_eq_natDegree hH_mon.ne_zero]
    exact_mod_cast hH_deg_pos.ne'
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (H.map 𝒪.subtype) hmap_deg
  have hu_mem : u ∈ 𝒪 := mem_valRing_of_monic_root 𝒪 hH_mon hu
  have hu_eval : H.eval ⟨u, hu_mem⟩ = 0 := by
    apply Subtype.ext
    change ((H.eval (⟨u, hu_mem⟩ : 𝒪) : 𝒪) : E) = 0
    have h1 := Polynomial.hom_eval₂ H (RingHom.id 𝒪) 𝒪.subtype (⟨u, hu_mem⟩ : 𝒪)
    rw [RingHom.comp_id] at h1
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hu
    exact h1.trans hu
  have hprod_eval : (∏ t ∈ T', ((⟨u, hu_mem⟩ : 𝒪) - t)) = -1 := by
    have h1 : (1 : 𝒪) + ∏ t ∈ T', ((⟨u, hu_mem⟩ : 𝒪) - t) = 0 := by
      simpa [H, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_prod] using hu_eval
    linear_combination h1
  have hunit_each : ∀ t ∈ T', valEq 𝒪 (u - (t : E)) 1 := by
    intro t ht
    have hnot_max : ((⟨u, hu_mem⟩ : 𝒪) - t) ∉ IsLocalRing.maximalIdeal 𝒪 := by
      intro hmem
      have hprod_max : (∏ s ∈ T', ((⟨u, hu_mem⟩ : 𝒪) - s)) ∈ IsLocalRing.maximalIdeal 𝒪 := by
        rw [← Finset.mul_prod_erase _ _ ht]
        exact Ideal.mul_mem_right _ _ hmem
      rw [hprod_eval] at hprod_max
      have h1_max : (1 : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪 := by
        simpa using neg_mem hprod_max
      exact (IsLocalRing.maximalIdeal.isMaximal 𝒪).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1_max isUnit_one)
    have hnot' := (mem_maxIdeal_valRing_iff 𝒪 ((⟨u, hu_mem⟩ : 𝒪) - t)).not.mp hnot_max
    push Not at hnot'
    have hne : u - (t : E) ≠ 0 := hnot'.1
    have hinv : (u - (t : E))⁻¹ ∈ 𝒪 := hnot'.2
    exact ⟨(valLe_one_iff 𝒪 _).mpr (sub_mem hu_mem t.2), Or.inr ⟨hne, by simpa using hinv⟩⟩
  refine ⟨u, ?_, fun t ht => ?_⟩
  · have h0 : (0 : 𝒪) ∈ T' :=
      Finset.mem_image.mpr ⟨⟨0, Finset.mem_insert_self 0 T⟩, Finset.mem_attach _ _, rfl⟩
    simpa using hunit_each 0 h0
  · have ht' : (⟨t, hT t ht⟩ : 𝒪) ∈ T' :=
      Finset.mem_image.mpr ⟨⟨t, Finset.mem_insert_of_mem ht⟩, Finset.mem_attach _ _, rfl⟩
    exact hunit_each ⟨t, hT t ht⟩ ht'

end ValPreorder

/-- Finite Swiss-cheese realization lemma: for algebraically closed valued subfields
`iso : F₁ ≃+* F₂` inside `M₁, M₂ : ACVFModel p`, any `a ∉ F₁`, and any finite set `S` of
pairs of nonzero polynomials in `F₁[X]`, there exists `b : M₂.Carrier` realizing the exact
same valuation inequalities `P(a)/Q(a) ∈ 𝒪₁ ↔ f(P)(b)/f(Q)(b) ∈ 𝒪₂` and nonvanishing. -/
theorem exists_swissCheese_witness {p : ℕ} [Fact p.Prime] (M₁ M₂ : ACVFModel.{u} p)
    (F₁ : Subfield M₁.Carrier) (F₂ : Subfield M₂.Carrier)
    [IsAlgClosed F₁] [IsAlgClosed F₂]
    (iso : F₁ ≃+* F₂)
    (hiso : ∀ x : F₁, (x : M₁.Carrier) ∈ M₁.valRing ↔ (iso x : M₂.Carrier) ∈ M₂.valRing)
    (a : M₁.Carrier) (ha : a ∉ F₁)
    (S : Finset (Polynomial F₁ × Polynomial F₁))
    (hS : ∀ pq ∈ S, pq.1 ≠ 0 ∧ pq.2 ≠ 0) :
    ∃ b : M₂.Carrier, ∀ pq ∈ S,
      let fP := pq.1.map (F₂.subtype.comp iso.toRingHom)
      let fQ := pq.2.map (F₂.subtype.comp iso.toRingHom)
      fP.eval b ≠ 0 ∧ fQ.eval b ≠ 0 ∧
      ((pq.1.map F₁.subtype).eval a / (pq.2.map F₁.subtype).eval a ∈ M₁.valRing ↔
        fP.eval b / fQ.eval b ∈ M₂.valRing) := by
  classical
  let ι₁ : F₁ →+* M₁.Carrier := F₁.subtype
  let ι₂ : F₂ →+* M₂.Carrier := F₂.subtype
  let φ : F₁ →+* M₂.Carrier := ι₂.comp iso.toRingHom
  have hφ_mem : ∀ x : F₁, ι₁ x ∈ M₁.valRing ↔ φ x ∈ M₂.valRing := fun x => hiso x
  have hφ_valLe : ∀ x y : F₁, valLe M₁.valRing (ι₁ x) (ι₁ y) ↔ valLe M₂.valRing (φ x) (φ y) := by
    intro x y
    by_cases hx : x = 0
    · subst hx; simp [valLe]
    · by_cases hy : y = 0
      · subst hy
        have hx1 : ι₁ x ≠ 0 := (map_ne_zero_iff ι₁ Subtype.coe_injective).mpr hx
        have hx2 : φ x ≠ 0 := (map_ne_zero_iff φ (Subtype.coe_injective.comp iso.injective)).mpr hx
        simp [valLe, hx1, hx2]
      · have hx1 : ι₁ x ≠ 0 := (map_ne_zero_iff ι₁ Subtype.coe_injective).mpr hx
        have hy1 : ι₁ y ≠ 0 := (map_ne_zero_iff ι₁ Subtype.coe_injective).mpr hy
        have hx2 : φ x ≠ 0 := (map_ne_zero_iff φ (Subtype.coe_injective.comp iso.injective)).mpr hx
        have hy2 : φ y ≠ 0 := (map_ne_zero_iff φ (Subtype.coe_injective.comp iso.injective)).mpr hy
        simp only [valLe, hx1, hy1, hx2, hy2, false_or, ne_eq, not_false_eq_true, true_and]
        rw [← map_div₀ ι₁, ← map_div₀ φ]
        exact hφ_mem (x / y)
  have hφ_valLt : ∀ x y : F₁, valLt M₁.valRing (ι₁ x) (ι₁ y) ↔ valLt M₂.valRing (φ x) (φ y) :=
    fun x y => not_congr (hφ_valLe y x)
  have hφ_valEq : ∀ x y : F₁, valEq M₁.valRing (ι₁ x) (ι₁ y) ↔ valEq M₂.valRing (φ x) (φ y) :=
    fun x y => and_congr (hφ_valLe x y) (hφ_valLe y x)
  -- Collect all roots of all P, Q appearing in S, plus 0.
  let R : Finset F₁ := insert 0 (S.biUnion fun pq => pq.1.roots.toFinset ∪ pq.2.roots.toFinset)
  have hR_ne : R.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  obtain ⟨r₀, hr₀R, hr₀_min⟩ := valLe_finset_min M₁.valRing R hR_ne (fun r => a - ι₁ r)
  let δ : M₁.Carrier := a - ι₁ r₀
  have hδ0 : δ ≠ 0 := fun h0 => ha (by
    have : a = ι₁ r₀ := sub_eq_zero.mp h0
    rw [this]; exact r₀.2)
  -- For every r ∈ R, express v(a - r) in terms of δ and v(r₀ - r).
  have ha_sub_gt : ∀ r ∈ R, valLt M₁.valRing δ (ι₁ (r₀ - r)) →
      valEq M₁.valRing (a - ι₁ r) (ι₁ (r₀ - r)) := by
    intro r _ hlt
    have heq : a - ι₁ r = δ + ι₁ (r₀ - r) := by simp [δ, map_sub]
    rw [heq]
    exact valEq_add_of_valLt M₁.valRing hlt
  have ha_sub_le : ∀ r ∈ R, valLe M₁.valRing (ι₁ (r₀ - r)) δ →
      valEq M₁.valRing (a - ι₁ r) δ := by
    intro r hr hle
    have heq : a - ι₁ r = δ + ι₁ (r₀ - r) := by simp [δ, map_sub]
    exact ⟨heq ▸ valLe_add_of_valLe M₁.valRing (valLe_refl M₁.valRing δ) hle, hr₀_min r hr⟩
  -- For any nonzero P ∈ F₁[X] whose roots all lie in R, compute c_P and m_P.
  let cOf : Polynomial F₁ → F₁ := fun P =>
    P.leadingCoeff * ((P.roots.filter (fun r => valLt M₁.valRing δ (ι₁ (r₀ - r)))).map
      (fun r => r₀ - r)).prod
  let mOf : Polynomial F₁ → ℕ := fun P =>
    (P.roots.filter (fun r => valLe M₁.valRing (ι₁ (r₀ - r)) δ)).card
  have hcOf_ne0 : ∀ P : Polynomial F₁, P ≠ 0 → cOf P ≠ 0 := by
    intro P hP
    apply mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP)
    apply Multiset.prod_ne_zero
    intro h0mem
    obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp h0mem
    have hlt := (Multiset.mem_filter.mp hr).2
    rw [hr0, map_zero] at hlt
    exact hlt (valLe_zero_left M₁.valRing δ)
  have hval_a_eq : ∀ P : Polynomial F₁, P ≠ 0 → (∀ r ∈ P.roots, r ∈ R) →
      valEq M₁.valRing ((P.map ι₁).eval a) (ι₁ (cOf P) * δ ^ (mOf P)) := by
    intro P hP hroots
    have hsplit : P = Polynomial.C P.leadingCoeff * (P.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
      Polynomial.Splits.eq_prod_roots (IsAlgClosed.splits P)
    have heval : (P.map ι₁).eval a = ι₁ P.leadingCoeff * (P.roots.map (fun r => a - ι₁ r)).prod := by
      conv_lhs => rw [hsplit]
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map, Multiset.map_map]
      congr 2
      exact Multiset.map_congr rfl fun r _ => by simp
    rw [heval]
    have hprod_eq : ∀ (s : Multiset F₁), (∀ r ∈ s, r ∈ R) →
        valEq M₁.valRing (s.map (fun r => a - ι₁ r)).prod
          (ι₁ ((s.filter (fun r => valLt M₁.valRing δ (ι₁ (r₀ - r)))).map (fun r => r₀ - r)).prod *
            δ ^ (s.filter (fun r => valLe M₁.valRing (ι₁ (r₀ - r)) δ)).card) := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp [valEq_refl]
      | cons r s ih =>
        have hrR : r ∈ R := hs r (Multiset.mem_cons_self r s)
        have hsR : ∀ r' ∈ s, r' ∈ R := fun r' hr' => hs r' (Multiset.mem_cons_of_mem hr')
        have hih := ih hsR
        rw [Multiset.map_cons, Multiset.prod_cons]
        by_cases hlt : valLt M₁.valRing δ (ι₁ (r₀ - r))
        · have hnotle : ¬ valLe M₁.valRing (ι₁ (r₀ - r)) δ := hlt
          rw [Multiset.filter_cons_of_pos s hlt, Multiset.filter_cons_of_neg s hnotle,
            Multiset.map_cons, Multiset.prod_cons, map_mul, mul_assoc]
          exact valEq_mul M₁.valRing (ha_sub_gt r hrR hlt) hih
        · have hle : valLe M₁.valRing (ι₁ (r₀ - r)) δ := not_not.mp hlt
          rw [Multiset.filter_cons_of_neg s hlt, Multiset.filter_cons_of_pos s hle,
            Multiset.card_cons, pow_succ]
          have h1 := valEq_mul M₁.valRing (ha_sub_le r hrR hle) hih
          have hring : δ * (ι₁ ((Multiset.filter (fun r => valLt M₁.valRing δ (ι₁ (r₀ - r))) s).map
              (fun r => r₀ - r)).prod * δ ^ (Multiset.filter (fun r => valLe M₁.valRing (ι₁ (r₀ - r)) δ) s).card) =
            ι₁ ((Multiset.filter (fun r => valLt M₁.valRing δ (ι₁ (r₀ - r))) s).map
              (fun r => r₀ - r)).prod * (δ ^ (Multiset.filter (fun r => valLe M₁.valRing (ι₁ (r₀ - r)) δ) s).card * δ) := by
            ring
          rwa [hring] at h1
    have h1 := valEq_mul M₁.valRing (valEq_refl M₁.valRing (ι₁ P.leadingCoeff)) (hprod_eq P.roots hroots)
    simpa [cOf, mOf, map_mul, mul_assoc] using h1
  -- Helper: given b = φ r₀ + w with w ≠ 0 satisfying the matching behavior on R, deduce the conclusion!
  have hfinish : ∀ (b w : M₂.Carrier), w ≠ 0 →
      (∀ r ∈ R, valLt M₁.valRing δ (ι₁ (r₀ - r)) → valEq M₂.valRing (b - φ r) (φ (r₀ - r))) →
      (∀ r ∈ R, valLe M₁.valRing (ι₁ (r₀ - r)) δ → valEq M₂.valRing (b - φ r) w) →
      (∀ pq ∈ S, valLe M₁.valRing (ι₁ (cOf pq.1) * δ ^ (mOf pq.1)) (ι₁ (cOf pq.2) * δ ^ (mOf pq.2)) ↔
        valLe M₂.valRing (φ (cOf pq.1) * w ^ (mOf pq.1)) (φ (cOf pq.2) * w ^ (mOf pq.2))) →
      ∀ pq ∈ S,
        let fP := pq.1.map φ
        let fQ := pq.2.map φ
        fP.eval b ≠ 0 ∧ fQ.eval b ≠ 0 ∧
        ((pq.1.map ι₁).eval a / (pq.2.map ι₁).eval a ∈ M₁.valRing ↔ fP.eval b / fQ.eval b ∈ M₂.valRing) := by
    intro b w hw0 hb_gt hb_le hcmp
    have hval_b_eq : ∀ P : Polynomial F₁, P ≠ 0 → (∀ r ∈ P.roots, r ∈ R) →
        valEq M₂.valRing ((P.map φ).eval b) (φ (cOf P) * w ^ (mOf P)) := by
      intro P hP hroots
      have hsplit : P = Polynomial.C P.leadingCoeff * (P.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
        Polynomial.Splits.eq_prod_roots (IsAlgClosed.splits P)
      have heval : (P.map φ).eval b = φ P.leadingCoeff * (P.roots.map (fun r => b - φ r)).prod := by
        conv_lhs => rw [hsplit]
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
          Multiset.map_map, Multiset.map_map]
        congr 2
        exact Multiset.map_congr rfl fun r _ => by simp
      rw [heval]
      have hprod_eq : ∀ (s : Multiset F₁), (∀ r ∈ s, r ∈ R) →
          valEq M₂.valRing (s.map (fun r => b - φ r)).prod
            (φ ((s.filter (fun r => valLt M₁.valRing δ (ι₁ (r₀ - r)))).map (fun r => r₀ - r)).prod *
              w ^ (s.filter (fun r => valLe M₁.valRing (ι₁ (r₀ - r)) δ)).card) := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp [valEq_refl]
        | cons r s ih =>
          have hrR : r ∈ R := hs r (Multiset.mem_cons_self r s)
          have hsR : ∀ r' ∈ s, r' ∈ R := fun r' hr' => hs r' (Multiset.mem_cons_of_mem hr')
          have hih := ih hsR
          rw [Multiset.map_cons, Multiset.prod_cons]
          by_cases hlt : valLt M₁.valRing δ (ι₁ (r₀ - r))
          · have hnotle : ¬ valLe M₁.valRing (ι₁ (r₀ - r)) δ := hlt
            rw [Multiset.filter_cons_of_pos s hlt, Multiset.filter_cons_of_neg s hnotle,
              Multiset.map_cons, Multiset.prod_cons, map_mul, mul_assoc]
            exact valEq_mul M₂.valRing (hb_gt r hrR hlt) hih
          · have hle : valLe M₁.valRing (ι₁ (r₀ - r)) δ := not_not.mp hlt
            rw [Multiset.filter_cons_of_neg s hlt, Multiset.filter_cons_of_pos s hle,
              Multiset.card_cons, pow_succ]
            have h1 := valEq_mul M₂.valRing (hb_le r hrR hle) hih
            have hring : w * (φ ((Multiset.filter (fun r => valLt M₁.valRing δ (ι₁ (r₀ - r))) s).map
                (fun r => r₀ - r)).prod * w ^ (Multiset.filter (fun r => valLe M₁.valRing (ι₁ (r₀ - r)) δ) s).card) =
              φ ((Multiset.filter (fun r => valLt M₁.valRing δ (ι₁ (r₀ - r))) s).map
                (fun r => r₀ - r)).prod * (w ^ (Multiset.filter (fun r => valLe M₁.valRing (ι₁ (r₀ - r)) δ) s).card * w) := by
              ring
            rwa [hring] at h1
      have h1 := valEq_mul M₂.valRing (valEq_refl M₂.valRing (φ P.leadingCoeff)) (hprod_eq P.roots hroots)
      simpa [cOf, mOf, map_mul, mul_assoc] using h1
    intro pq hpq
    have ⟨hP0, hQ0⟩ := hS pq hpq
    have hP_roots : ∀ r ∈ pq.1.roots, r ∈ R := fun r hr =>
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨pq, hpq, Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hr)⟩)
    have hQ_roots : ∀ r ∈ pq.2.roots, r ∈ R := fun r hr =>
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨pq, hpq, Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hr)⟩)
    have hPa := hval_a_eq pq.1 hP0 hP_roots
    have hQa := hval_a_eq pq.2 hQ0 hQ_roots
    have hPb := hval_b_eq pq.1 hP0 hP_roots
    have hQb := hval_b_eq pq.2 hQ0 hQ_roots
    have hcP1 : ι₁ (cOf pq.1) ≠ 0 := (map_ne_zero_iff ι₁ Subtype.coe_injective).mpr (hcOf_ne0 pq.1 hP0)
    have hcQ1 : ι₁ (cOf pq.2) ≠ 0 := (map_ne_zero_iff ι₁ Subtype.coe_injective).mpr (hcOf_ne0 pq.2 hQ0)
    have hcP2 : φ (cOf pq.1) ≠ 0 := (map_ne_zero_iff φ (Subtype.coe_injective.comp iso.injective)).mpr (hcOf_ne0 pq.1 hP0)
    have hcQ2 : φ (cOf pq.2) ≠ 0 := (map_ne_zero_iff φ (Subtype.coe_injective.comp iso.injective)).mpr (hcOf_ne0 pq.2 hQ0)
    have hPa0 : (pq.1.map ι₁).eval a ≠ 0 := (valEq_zero_iff M₁.valRing hPa).not.mpr (mul_ne_zero hcP1 (pow_ne_zero _ hδ0))
    have hQa0 : (pq.2.map ι₁).eval a ≠ 0 := (valEq_zero_iff M₁.valRing hQa).not.mpr (mul_ne_zero hcQ1 (pow_ne_zero _ hδ0))
    have hPb0 : (pq.1.map φ).eval b ≠ 0 := (valEq_zero_iff M₂.valRing hPb).not.mpr (mul_ne_zero hcP2 (pow_ne_zero _ hw0))
    have hQb0 : (pq.2.map φ).eval b ≠ 0 := (valEq_zero_iff M₂.valRing hQb).not.mpr (mul_ne_zero hcQ2 (pow_ne_zero _ hw0))
    refine ⟨hPb0, hQb0, ?_⟩
    have h1 : (pq.1.map ι₁).eval a / (pq.2.map ι₁).eval a ∈ M₁.valRing ↔
        valLe M₁.valRing ((pq.1.map ι₁).eval a) ((pq.2.map ι₁).eval a) := by
      simp [valLe, hPa0, hQa0]
    have h2 : (pq.1.map φ).eval b / (pq.2.map φ).eval b ∈ M₂.valRing ↔
        valLe M₂.valRing ((pq.1.map φ).eval b) ((pq.2.map φ).eval b) := by
      simp [valLe, hPb0, hQb0]
    rw [h1, h2]
    have h1' : valLe M₁.valRing ((pq.1.map ι₁).eval a) ((pq.2.map ι₁).eval a) ↔
        valLe M₁.valRing (ι₁ (cOf pq.1) * δ ^ (mOf pq.1)) (ι₁ (cOf pq.2) * δ ^ (mOf pq.2)) :=
      ⟨fun h => valLe_trans M₁.valRing (valLe_trans M₁.valRing hPa.2 h) hQa.1,
       fun h => valLe_trans M₁.valRing (valLe_trans M₁.valRing hPa.1 h) hQa.2⟩
    have h2' : valLe M₂.valRing ((pq.1.map φ).eval b) ((pq.2.map φ).eval b) ↔
        valLe M₂.valRing (φ (cOf pq.1) * w ^ (mOf pq.1)) (φ (cOf pq.2) * w ^ (mOf pq.2)) :=
      ⟨fun h => valLe_trans M₂.valRing (valLe_trans M₂.valRing hPb.2 h) hQb.1,
       fun h => valLe_trans M₂.valRing (valLe_trans M₂.valRing hPb.1 h) hQb.2⟩
    rw [h1', h2']
    exact hcmp pq hpq
  -- Split into Case 1 (δ has valuation in v(F₁ˣ)) and Case 2 (δ has valuation outside v(F₁ˣ)).
  by_cases hcase : ∃ d : F₁, d ≠ 0 ∧ valEq M₁.valRing δ (ι₁ d)
  · -- Case 1: δ has the same valuation as some nonzero d ∈ F₁.
    obtain ⟨d, hd0, hδd⟩ := hcase
    let Req : Finset F₁ := R.filter (fun r => valEq M₁.valRing (ι₁ (r₀ - r)) (ι₁ d))
    let T : Finset M₂.Carrier := Req.image (fun r => -(φ ((r₀ - r) / d)))
    have hT_mem : ∀ t ∈ T, t ∈ M₂.valRing := by
      intro t ht
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
      have hreq := (Finset.mem_filter.mp hr).2
      have hdiv1 : ι₁ ((r₀ - r) / d) ∈ M₁.valRing := by
        rw [map_div₀]
        have hd1 : ι₁ d ≠ 0 := (map_ne_zero_iff ι₁ Subtype.coe_injective).mpr hd0
        rcases hreq.1 with h0 | ⟨_, hm⟩
        · rw [h0, zero_div]; exact zero_mem M₁.valRing
        · exact hm
      exact neg_mem ((hφ_mem _).mp hdiv1)
    obtain ⟨u, hu1, hu_avoid⟩ := exists_unit_avoid_residues M₂.valRing T hT_mem
    let w : M₂.Carrier := φ d * u
    have hφd0 : φ d ≠ 0 := (map_ne_zero_iff φ (Subtype.coe_injective.comp iso.injective)).mpr hd0
    have hu0 : u ≠ 0 := (valEq_zero_iff M₂.valRing hu1).not.mpr one_ne_zero
    have hw0 : w ≠ 0 := mul_ne_zero hφd0 hu0
    have hw_eq : valEq M₂.valRing w (φ d) := by
      simpa [w] using valEq_mul M₂.valRing (valEq_refl M₂.valRing (φ d)) hu1
    let b : M₂.Carrier := φ r₀ + w
    refine ⟨b, hfinish b w hw0 ?_ ?_ ?_⟩
    · intro r _ hlt
      have hlt_d : valLt M₁.valRing (ι₁ d) (ι₁ (r₀ - r)) :=
        valLt_of_valLe_of_valLt M₁.valRing hδd.2 hlt
      have hlt2 : valLt M₂.valRing w (φ (r₀ - r)) :=
        valLt_of_valLe_of_valLt M₂.valRing hw_eq.1 ((hφ_valLt d (r₀ - r)).mp hlt_d)
      have heq : b - φ r = w + φ (r₀ - r) := by simp [b, map_sub]; ring
      rw [heq]
      exact valEq_add_of_valLt M₂.valRing hlt2
    · intro r hr hle
      have hle_d : valLe M₁.valRing (ι₁ (r₀ - r)) (ι₁ d) := valLe_trans M₁.valRing hle hδd.1
      by_cases heq_d : valLe M₁.valRing (ι₁ d) (ι₁ (r₀ - r))
      · have hr_eq : r ∈ Req := Finset.mem_filter.mpr ⟨hr, hle_d, heq_d⟩
        have ht_in : -(φ ((r₀ - r) / d)) ∈ T := Finset.mem_image.mpr ⟨r, hr_eq, rfl⟩
        have huv : valEq M₂.valRing (u + φ ((r₀ - r) / d)) 1 := by
          simpa [sub_neg_eq_add] using hu_avoid _ ht_in
        have hfac : b - φ r = φ d * (u + φ ((r₀ - r) / d)) := by
          simp only [b, w, map_sub, map_div₀]
          field_simp [hφd0]
          ring
        rw [hfac]
        exact valEq_trans M₂.valRing
          (by simpa using valEq_mul M₂.valRing (valEq_refl M₂.valRing (φ d)) huv)
          (valEq_symm M₂.valRing hw_eq)
      · have hlt_d : valLt M₁.valRing (ι₁ (r₀ - r)) (ι₁ d) := heq_d
        have hlt2 : valLt M₂.valRing (φ (r₀ - r)) w :=
          valLt_of_valLt_of_valLe M₂.valRing ((hφ_valLt (r₀ - r) d).mp hlt_d) hw_eq.2
        have heq : b - φ r = φ (r₀ - r) + w := by simp [b, map_sub]; ring
        rw [heq]
        exact valEq_add_of_valLt M₂.valRing hlt2
    · intro pq _
      have hl1 : valEq M₁.valRing (ι₁ (cOf pq.1) * δ ^ (mOf pq.1)) (ι₁ (cOf pq.1 * d ^ (mOf pq.1))) := by
        simpa [map_mul, map_pow] using
          valEq_mul M₁.valRing (valEq_refl M₁.valRing (ι₁ (cOf pq.1))) (valEq_pow M₁.valRing hδd (mOf pq.1))
      have hr1 : valEq M₁.valRing (ι₁ (cOf pq.2) * δ ^ (mOf pq.2)) (ι₁ (cOf pq.2 * d ^ (mOf pq.2))) := by
        simpa [map_mul, map_pow] using
          valEq_mul M₁.valRing (valEq_refl M₁.valRing (ι₁ (cOf pq.2))) (valEq_pow M₁.valRing hδd (mOf pq.2))
      have hl2 : valEq M₂.valRing (φ (cOf pq.1) * w ^ (mOf pq.1)) (φ (cOf pq.1 * d ^ (mOf pq.1))) := by
        simpa [map_mul, map_pow] using
          valEq_mul M₂.valRing (valEq_refl M₂.valRing (φ (cOf pq.1))) (valEq_pow M₂.valRing hw_eq (mOf pq.1))
      have hr2 : valEq M₂.valRing (φ (cOf pq.2) * w ^ (mOf pq.2)) (φ (cOf pq.2 * d ^ (mOf pq.2))) := by
        simpa [map_mul, map_pow] using
          valEq_mul M₂.valRing (valEq_refl M₂.valRing (φ (cOf pq.2))) (valEq_pow M₂.valRing hw_eq (mOf pq.2))
      have hA : valLe M₁.valRing (ι₁ (cOf pq.1) * δ ^ (mOf pq.1)) (ι₁ (cOf pq.2) * δ ^ (mOf pq.2)) ↔
          valLe M₁.valRing (ι₁ (cOf pq.1 * d ^ (mOf pq.1))) (ι₁ (cOf pq.2 * d ^ (mOf pq.2))) :=
        ⟨fun h => valLe_trans M₁.valRing (valLe_trans M₁.valRing hl1.2 h) hr1.1,
         fun h => valLe_trans M₁.valRing (valLe_trans M₁.valRing hl1.1 h) hr1.2⟩
      have hB : valLe M₂.valRing (φ (cOf pq.1) * w ^ (mOf pq.1)) (φ (cOf pq.2) * w ^ (mOf pq.2)) ↔
          valLe M₂.valRing (φ (cOf pq.1 * d ^ (mOf pq.1))) (φ (cOf pq.2 * d ^ (mOf pq.2))) :=
        ⟨fun h => valLe_trans M₂.valRing (valLe_trans M₂.valRing hl2.2 h) hr2.1,
         fun h => valLe_trans M₂.valRing (valLe_trans M₂.valRing hl2.1 h) hr2.2⟩
      rw [hA, hB]
      exact hφ_valLe _ _
  · -- Case 2: δ does not match the valuation of any nonzero d ∈ F₁.
    push Not at hcase
    have hstrict : ∀ t : F₁, t ≠ 0 → valLt M₁.valRing (ι₁ t) δ ∨ valLt M₁.valRing δ (ι₁ t) := by
      intro t ht
      by_cases h1 : valLe M₁.valRing δ (ι₁ t)
      · by_cases h2 : valLe M₁.valRing (ι₁ t) δ
        · exact (hcase t ht ⟨h1, h2⟩).elim
        · exact Or.inr h2
      · exact Or.inl h1
    -- For each (P, Q) ∈ S with mOf P ≠ mOf Q, choose a root d_{P,Q} ∈ F₁ of (c_Q/c_P) or (c_P/c_Q).
    let dPair : Polynomial F₁ × Polynomial F₁ → F₁ := fun pq =>
      if h : pq ∈ S ∧ mOf pq.1 ≠ mOf pq.2 then
        if hgt : mOf pq.2 < mOf pq.1 then
          Classical.choose (IsAlgClosed.exists_pow_nat_eq (cOf pq.2 / cOf pq.1) (Nat.sub_pos_of_lt hgt))
        else
          Classical.choose (IsAlgClosed.exists_pow_nat_eq (cOf pq.1 / cOf pq.2)
            (Nat.sub_pos_of_lt (lt_of_le_of_ne (not_lt.mp hgt) h.2)))
      else 1
    have hdPair_gt : ∀ pq ∈ S, (hgt : mOf pq.2 < mOf pq.1) →
        dPair pq ^ (mOf pq.1 - mOf pq.2) = cOf pq.2 / cOf pq.1 := by
      intro pq hpq hgt
      have hne : mOf pq.1 ≠ mOf pq.2 := hgt.ne'
      have hd : dPair pq = Classical.choose
          (IsAlgClosed.exists_pow_nat_eq (cOf pq.2 / cOf pq.1) (Nat.sub_pos_of_lt hgt)) := by
        dsimp only [dPair]
        rw [dite_eq_left_of_eq_true (eq_true (And.intro hpq hne)), dite_eq_left_of_eq_true (eq_true hgt)]
      rw [hd]
      exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (cOf pq.2 / cOf pq.1) (Nat.sub_pos_of_lt hgt))
    have hdPair_lt : ∀ pq ∈ S, (hlt : mOf pq.1 < mOf pq.2) →
        dPair pq ^ (mOf pq.2 - mOf pq.1) = cOf pq.1 / cOf pq.2 := by
      intro pq hpq hlt
      have hne : mOf pq.1 ≠ mOf pq.2 := hlt.ne
      have hng : ¬ (mOf pq.2 < mOf pq.1) := not_lt_of_gt hlt
      have hd : dPair pq = Classical.choose
          (IsAlgClosed.exists_pow_nat_eq (cOf pq.1 / cOf pq.2) (Nat.sub_pos_of_lt hlt)) := by
        dsimp only [dPair]
        rw [dite_eq_left_of_eq_true (eq_true (And.intro hpq hne)), dite_eq_right_of_eq_false (eq_false hng)]
      rw [hd]
      exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (cOf pq.1 / cOf pq.2) (Nat.sub_pos_of_lt hlt))
    have hdPair_ne0 : ∀ pq ∈ S, dPair pq ≠ 0 := by
      intro pq hpq
      by_cases hne : mOf pq.1 ≠ mOf pq.2
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · intro h0
          have hpow := hdPair_lt pq hpq hlt
          rw [h0, zero_pow (Nat.sub_pos_of_lt hlt).ne'] at hpow
          exact div_ne_zero (hcOf_ne0 pq.1 (hS pq hpq).1) (hcOf_ne0 pq.2 (hS pq hpq).2) hpow.symm
        · intro h0
          have hpow := hdPair_gt pq hpq hgt
          rw [h0, zero_pow (Nat.sub_pos_of_lt hgt).ne'] at hpow
          exact div_ne_zero (hcOf_ne0 pq.2 (hS pq hpq).2) (hcOf_ne0 pq.1 (hS pq hpq).1) hpow.symm
      · simp [dPair, hne]
    -- Collect all comparison points C ⊆ F₁ˣ.
    let C : Finset F₁ := ((R.erase r₀).image (fun r => r₀ - r)) ∪ (S.image dPair)
    have hC_ne0 : ∀ t ∈ C, t ≠ 0 := by
      intro t ht
      rcases Finset.mem_union.mp ht with h1 | h2
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h1
        exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hr).symm
      · obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp h2
        exact hdPair_ne0 pq hpq
    let L : Finset F₁ := C.filter (fun t => valLt M₁.valRing (ι₁ t) δ)
    let U : Finset F₁ := C.filter (fun t => valLt M₁.valRing δ (ι₁ t))
    -- Pick a nonzero element π ∈ 𝔪_{M₂} (exists because M₂.valRing ≠ ⊤).
    have hex_pi : ∃ π : M₂.Carrier, π ≠ 0 ∧ valLt M₂.valRing π 1 := by
      have hex_out : ∃ y : M₂.Carrier, y ∉ M₂.valRing := by
        by_contra hall; push Not at hall
        apply M₂.nontrivial_valRing; ext x; exact ⟨fun _ => trivial, fun _ => hall x⟩
      obtain ⟨y, hy⟩ := hex_out
      have hy0 : y ≠ 0 := fun h0 => hy (h0 ▸ zero_mem M₂.valRing)
      refine ⟨y⁻¹, inv_ne_zero hy0, ?_⟩
      intro hle
      rcases hle with h0 | ⟨_, hmem⟩
      · exact one_ne_zero h0
      · exact hy (by simpa [div_inv_eq_mul] using hmem)
    obtain ⟨π, hπ0, hπ_lt⟩ := hex_pi
    -- Construct w ∈ M₂ˣ strictly between φ(L) and φ(U)!
    have hex_w : ∃ w : M₂.Carrier, w ≠ 0 ∧
        (∀ l ∈ L, valLt M₂.valRing (φ l) w) ∧
        (∀ u ∈ U, valLt M₂.valRing w (φ u)) := by
      by_cases hL : L.Nonempty
      · obtain ⟨lmax, hlmaxL, hlmax⟩ := valLe_finset_max M₂.valRing L hL (fun l => φ l)
        have hlmax0 : φ lmax ≠ 0 :=
          (map_ne_zero_iff φ (Subtype.coe_injective.comp iso.injective)).mpr
            (hC_ne0 lmax (Finset.mem_filter.mp hlmaxL).1)
        by_cases hU : U.Nonempty
        · obtain ⟨umin, huminU, humin⟩ := valLe_finset_min M₂.valRing U hU (fun u => φ u)
          have humin0 : φ umin ≠ 0 :=
            (map_ne_zero_iff φ (Subtype.coe_injective.comp iso.injective)).mpr
              (hC_ne0 umin (Finset.mem_filter.mp huminU).1)
          have hlu1 : valLt M₁.valRing (ι₁ lmax) (ι₁ umin) :=
            valLt_trans M₁.valRing (Finset.mem_filter.mp hlmaxL).2 (Finset.mem_filter.mp huminU).2
          have hlu2 : valLt M₂.valRing (φ lmax) (φ umin) := (hφ_valLt lmax umin).mp hlu1
          obtain ⟨w, hw_sq⟩ := IsAlgClosed.exists_pow_nat_eq (φ lmax * φ umin) (by norm_num : 0 < 2)
          have hw0 : w ≠ 0 := fun h0 => by
            rw [h0, zero_pow two_ne_zero] at hw_sq
            exact mul_ne_zero hlmax0 humin0 hw_sq.symm
          have hlw : valLt M₂.valRing (φ lmax) w := by
            rw [← valLt_pow_iff M₂.valRing (by norm_num : 0 < 2), hw_sq, pow_two]
            exact (valLt_mul_cancel_left M₂.valRing hlmax0).mpr hlu2
          have hwu : valLt M₂.valRing w (φ umin) := by
            rw [← valLt_pow_iff M₂.valRing (by norm_num : 0 < 2), hw_sq, pow_two, mul_comm (φ lmax)]
            exact (valLt_mul_cancel_left M₂.valRing humin0).mpr hlu2
          exact ⟨w, hw0,
            fun l hl => valLt_of_valLe_of_valLt M₂.valRing (hlmax l hl) hlw,
            fun u hu => valLt_of_valLt_of_valLe M₂.valRing hwu (humin u hu)⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hU
          let w := φ lmax * π⁻¹
          have hw0 : w ≠ 0 := mul_ne_zero hlmax0 (inv_ne_zero hπ0)
          have h1lt : valLt M₂.valRing 1 π⁻¹ := by
            have := (valLt_mul_cancel_left M₂.valRing (inv_ne_zero hπ0)).mpr hπ_lt
            simpa [inv_mul_cancel₀ hπ0] using this
          have hlw : valLt M₂.valRing (φ lmax) w := by
            simpa [w] using (valLt_mul_cancel_left M₂.valRing hlmax0).mpr h1lt
          exact ⟨w, hw0,
            fun l hl => valLt_of_valLe_of_valLt M₂.valRing (hlmax l hl) hlw,
            fun u hu => by simp [hU] at hu⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hL
        by_cases hU : U.Nonempty
        · obtain ⟨umin, huminU, humin⟩ := valLe_finset_min M₂.valRing U hU (fun u => φ u)
          have humin0 : φ umin ≠ 0 :=
            (map_ne_zero_iff φ (Subtype.coe_injective.comp iso.injective)).mpr
              (hC_ne0 umin (Finset.mem_filter.mp huminU).1)
          let w := φ umin * π
          have hw0 : w ≠ 0 := mul_ne_zero humin0 hπ0
          have hwu : valLt M₂.valRing w (φ umin) := by
            simpa [w] using (valLt_mul_cancel_left M₂.valRing humin0).mpr hπ_lt
          exact ⟨w, hw0,
            fun l hl => by simp [hL] at hl,
            fun u hu => valLt_of_valLt_of_valLe M₂.valRing hwu (humin u hu)⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hU
          exact ⟨1, one_ne_zero, fun l hl => by simp [hL] at hl, fun u hu => by simp [hU] at hu⟩
    obtain ⟨w, hw0, hLw, hwU⟩ := hex_w
    let b : M₂.Carrier := φ r₀ + w
    refine ⟨b, hfinish b w hw0 ?_ ?_ ?_⟩
    · intro r hr hlt
      have hrne : r ≠ r₀ := by
        intro heq; subst heq; simp only [sub_self, map_zero] at hlt
        exact hlt (valLe_zero_left M₁.valRing δ)
      have hmemC : r₀ - r ∈ C :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrne, hr⟩, rfl⟩)
      have hmemU : r₀ - r ∈ U := Finset.mem_filter.mpr ⟨hmemC, hlt⟩
      have heq : b - φ r = w + φ (r₀ - r) := by simp [b, map_sub]; ring
      rw [heq]
      exact valEq_add_of_valLt M₂.valRing (hwU _ hmemU)
    · intro r hr hle
      by_cases hrr0 : r = r₀
      · subst hrr0
        have heq : b - φ r = w := by simp [b]
        rw [heq]; exact valEq_refl M₂.valRing w
      · have hlt : valLt M₁.valRing (ι₁ (r₀ - r)) δ := by
          rcases hstrict (r₀ - r) (sub_ne_zero.mpr (Ne.symm hrr0)) with h1 | h2
          · exact h1
          · exact (h2 hle).elim
        have hmemC : r₀ - r ∈ C :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrr0, hr⟩, rfl⟩)
        have hmemL : r₀ - r ∈ L := Finset.mem_filter.mpr ⟨hmemC, hlt⟩
        have heq : b - φ r = φ (r₀ - r) + w := by simp [b, map_sub]; ring
        rw [heq]
        exact valEq_add_of_valLt M₂.valRing (hLw _ hmemL)
    · intro pq hpq
      have ⟨hP0, hQ0⟩ := hS pq hpq
      have hcP0 : cOf pq.1 ≠ 0 := hcOf_ne0 pq.1 hP0
      have hcQ0 : cOf pq.2 ≠ 0 := hcOf_ne0 pq.2 hQ0
      have hcP1 : ι₁ (cOf pq.1) ≠ 0 := (map_ne_zero_iff ι₁ Subtype.coe_injective).mpr hcP0
      have hcQ1 : ι₁ (cOf pq.2) ≠ 0 := (map_ne_zero_iff ι₁ Subtype.coe_injective).mpr hcQ0
      have hcP2 : φ (cOf pq.1) ≠ 0 := (map_ne_zero_iff φ (Subtype.coe_injective.comp iso.injective)).mpr hcP0
      have hcQ2 : φ (cOf pq.2) ≠ 0 := (map_ne_zero_iff φ (Subtype.coe_injective.comp iso.injective)).mpr hcQ0
      rcases lt_trichotomy (mOf pq.1) (mOf pq.2) with hlt | heq | hgt
      · -- mOf P < mOf Q: let k = mOf Q - mOf P > 0, d = dPair pq with d^k = cP / cQ.
        set k := mOf pq.2 - mOf pq.1
        have hk : 0 < k := Nat.sub_pos_of_lt hlt
        have hd_pow := hdPair_lt pq hpq hlt
        have hdC : dPair pq ∈ C := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨pq, hpq, rfl⟩)
        have hsplit : mOf pq.2 = mOf pq.1 + k := by omega
        have h1 : valLe M₁.valRing (ι₁ (cOf pq.1) * δ ^ (mOf pq.1)) (ι₁ (cOf pq.2) * δ ^ (mOf pq.2)) ↔
            valLe M₁.valRing (ι₁ (dPair pq)) δ := by
          rw [hsplit, pow_add, ← mul_assoc, mul_comm (ι₁ (cOf pq.2)), mul_assoc,
            mul_comm (ι₁ (cOf pq.1)), valLe_mul_cancel_left M₁.valRing (pow_ne_zero _ hδ0)]
          have hdiv_eq : ι₁ (cOf pq.1) = ι₁ (cOf pq.2) * ι₁ (dPair pq) ^ k := by
            rw [← map_pow, hd_pow, ← map_mul, mul_div_cancel₀ _ hcQ0]
          rw [hdiv_eq, valLe_mul_cancel_left M₁.valRing hcQ1, valLe_pow_iff M₁.valRing hk]
        have h2 : valLe M₂.valRing (φ (cOf pq.1) * w ^ (mOf pq.1)) (φ (cOf pq.2) * w ^ (mOf pq.2)) ↔
            valLe M₂.valRing (φ (dPair pq)) w := by
          rw [hsplit, pow_add, ← mul_assoc, mul_comm (φ (cOf pq.2)), mul_assoc,
            mul_comm (φ (cOf pq.1)), valLe_mul_cancel_left M₂.valRing (pow_ne_zero _ hw0)]
          have hdiv_eq : φ (cOf pq.1) = φ (cOf pq.2) * φ (dPair pq) ^ k := by
            rw [← map_pow, hd_pow, ← map_mul, mul_div_cancel₀ _ hcQ0]
          rw [hdiv_eq, valLe_mul_cancel_left M₂.valRing hcQ2, valLe_pow_iff M₂.valRing hk]
        rw [h1, h2]
        rcases hstrict (dPair pq) (hdPair_ne0 pq hpq) with hL' | hU'
        · have hmemL : dPair pq ∈ L := Finset.mem_filter.mpr ⟨hdC, hL'⟩
          exact iff_of_true (valLe_of_valLt M₁.valRing hL') (valLe_of_valLt M₂.valRing (hLw _ hmemL))
        · have hmemU : dPair pq ∈ U := Finset.mem_filter.mpr ⟨hdC, hU'⟩
          exact iff_of_false hU' (hwU _ hmemU)
      · -- mOf P = mOf Q: powers cancel!
        rw [heq, mul_comm (ι₁ (cOf pq.1)), mul_comm (ι₁ (cOf pq.2)),
          mul_comm (φ (cOf pq.1)), mul_comm (φ (cOf pq.2)),
          valLe_mul_cancel_left M₁.valRing (pow_ne_zero _ hδ0),
          valLe_mul_cancel_left M₂.valRing (pow_ne_zero _ hw0)]
        exact hφ_valLe _ _
      · -- mOf Q < mOf P: let k = mOf P - mOf Q > 0, d = dPair pq with d^k = cQ / cP.
        set k := mOf pq.1 - mOf pq.2
        have hk : 0 < k := Nat.sub_pos_of_lt hgt
        have hd_pow := hdPair_gt pq hpq hgt
        have hdC : dPair pq ∈ C := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨pq, hpq, rfl⟩)
        have hsplit : mOf pq.1 = mOf pq.2 + k := by omega
        have h1 : valLe M₁.valRing (ι₁ (cOf pq.1) * δ ^ (mOf pq.1)) (ι₁ (cOf pq.2) * δ ^ (mOf pq.2)) ↔
            valLe M₁.valRing δ (ι₁ (dPair pq)) := by
          rw [hsplit, pow_add, ← mul_assoc, mul_comm (ι₁ (cOf pq.1)), mul_assoc,
            mul_comm (ι₁ (cOf pq.2)), valLe_mul_cancel_left M₁.valRing (pow_ne_zero _ hδ0)]
          have hdiv_eq : ι₁ (cOf pq.2) = ι₁ (cOf pq.1) * ι₁ (dPair pq) ^ k := by
            rw [← map_pow, hd_pow, ← map_mul, mul_div_cancel₀ _ hcP0]
          rw [hdiv_eq, valLe_mul_cancel_left M₁.valRing hcP1, valLe_pow_iff M₁.valRing hk]
        have h2 : valLe M₂.valRing (φ (cOf pq.1) * w ^ (mOf pq.1)) (φ (cOf pq.2) * w ^ (mOf pq.2)) ↔
            valLe M₂.valRing w (φ (dPair pq)) := by
          rw [hsplit, pow_add, ← mul_assoc, mul_comm (φ (cOf pq.1)), mul_assoc,
            mul_comm (φ (cOf pq.2)), valLe_mul_cancel_left M₂.valRing (pow_ne_zero _ hw0)]
          have hdiv_eq : φ (cOf pq.2) = φ (cOf pq.1) * φ (dPair pq) ^ k := by
            rw [← map_pow, hd_pow, ← map_mul, mul_div_cancel₀ _ hcP0]
          rw [hdiv_eq, valLe_mul_cancel_left M₂.valRing hcP2, valLe_pow_iff M₂.valRing hk]
        rw [h1, h2]
        rcases hstrict (dPair pq) (hdPair_ne0 pq hpq) with hL' | hU'
        · have hmemL : dPair pq ∈ L := Finset.mem_filter.mpr ⟨hdC, hL'⟩
          exact iff_of_false hL' (hLw _ hmemL)
        · have hmemU : dPair pq ∈ U := Finset.mem_filter.mpr ⟨hdC, hU'⟩
          exact iff_of_true (valLe_of_valLt M₁.valRing hU') (valLe_of_valLt M₂.valRing (hwU _ hmemU))

/-- Countability of `Polynomial F` for a countable ring `F`. -/
private lemma countable_polynomial {F : Type u} [Semiring F] [Countable F] :
    Countable (Polynomial F) := by
  have hinj : Function.Injective (fun P : Polynomial F => (List.range (P.natDegree + 1)).map P.coeff) := by
    intro P Q hPQ
    ext n
    have hlen : P.natDegree + 1 = Q.natDegree + 1 := by
      have := congrArg List.length hPQ
      simpa using this
    by_cases hn : n < P.natDegree + 1
    · have h1 := congrArg (fun l => l[n]?) hPQ
      simp [List.getElem?_map, List.getElem?_range hn, List.getElem?_range (hlen ▸ hn)] at h1
      exact h1
    · have hP0 : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hQ0 : Q.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hP0, hQ0]
  exact Function.Injective.countable hinj

/-- Countability of an algebraic extension `E / F` over a countable field `F`. -/
private lemma countable_of_isAlgebraic {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    [Algebra.IsAlgebraic F E] [Countable F] : Countable E := by
  classical
  have : Countable (Polynomial F) := countable_polynomial
  let rootSetOf : { P : Polynomial F // P ≠ 0 } → Set E := fun P =>
    { x : E | Polynomial.aeval x P.1 = 0 }
  have hfin : ∀ P : { P : Polynomial F // P ≠ 0 }, (rootSetOf P).Finite := by
    intro P
    have hmap : P.1.map (algebraMap F E) ≠ 0 := Polynomial.map_ne_zero P.2
    refine (P.1.map (algebraMap F E)).roots.toFinset.finite_toSet.subset ?_
    intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap, Polynomial.IsRoot.def,
      Polynomial.eval_map]
    exact hx
  have hcover : (Set.univ : Set E) = ⋃ P : { P : Polynomial F // P ≠ 0 }, rootSetOf P := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    obtain ⟨P, hP0, hPx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) x
    exact ⟨⟨P, hP0⟩, hPx⟩
  have hcnt : (Set.univ : Set E).Countable := by
    rw [hcover]
    exact Set.countable_iUnion fun P => (hfin P).countable
  exact Set.countable_univ_iff.mp hcnt

/-- Lift any ring isomorphism `f : K₁ ≃+* K₂` to a ring isomorphism `L₁ ≃+* L₂` between algebraic
closures `L₁ / K₁` and `L₂ / K₂`. -/
private lemma exists_ringEquiv_isAlgClosure {K₁ K₂ L₁ L₂ : Type u} [Field K₁] [Field K₂]
    [Field L₁] [Field L₂] [Algebra K₁ L₁] [Algebra K₂ L₂]
    [IsAlgClosure K₁ L₁] [IsAlgClosure K₂ L₂] (f : K₁ ≃+* K₂) :
    ∃ g : L₁ ≃+* L₂, ∀ c : K₁, g (algebraMap K₁ L₁ c) = algebraMap K₂ L₂ (f c) := by
  let _ : Algebra K₁ L₂ := ((algebraMap K₂ L₂).comp f.toRingHom).toAlgebra
  have hAlg : Algebra.IsAlgebraic K₁ L₂ := by
    constructor
    intro y
    obtain ⟨P, hP0, hPy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K₂) y
    refine ⟨P.map f.symm.toRingHom, Polynomial.map_ne_zero hP0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : ((algebraMap K₂ L₂).comp f.toRingHom).comp f.symm.toRingHom = algebraMap K₂ L₂ := by
      ext c; simp
    exact hcomp.symm ▸ hPy
  have hCl : IsAlgClosure K₁ L₂ := ⟨IsAlgClosure.isAlgClosed K₂, hAlg⟩
  let g : L₁ ≃ₐ[K₁] L₂ := @IsAlgClosure.equiv K₁ _ _ L₁ L₂ _ _ _ _ hCl _ _ _
  exact ⟨g.toRingEquiv, fun c => g.commutes c⟩

/-- A partial `LvalPure`-isomorphism between countable algebraically closed subfields of two models
of `ACVF_{p,p}`. -/
structure CountableAlgClosedPartialIso {p : ℕ} [Fact p.Prime] (M₁ M₂ : ACVFModel.{u} p) where
  F₁ : Subfield M₁.Carrier
  F₂ : Subfield M₂.Carrier
  countable₁ : Countable F₁
  countable₂ : Countable F₂
  algClosed₁ : IsAlgClosed F₁
  algClosed₂ : IsAlgClosed F₂
  iso : F₁ ≃+* F₂
  map_valRing : ∀ x : F₁, (x : M₁.Carrier) ∈ M₁.valRing ↔ (iso x : M₂.Carrier) ∈ M₂.valRing

/-- Symmetry of partial isomorphisms. -/
def CountableAlgClosedPartialIso.symm {p : ℕ} [Fact p.Prime] {M₁ M₂ : ACVFModel.{u} p}
    (π : CountableAlgClosedPartialIso M₁ M₂) : CountableAlgClosedPartialIso M₂ M₁ where
  F₁ := π.F₂
  F₂ := π.F₁
  countable₁ := π.countable₂
  countable₂ := π.countable₁
  algClosed₁ := π.algClosed₂
  algClosed₂ := π.algClosed₁
  iso := π.iso.symm
  map_valRing := fun y => by
    simpa [π.iso.apply_symm_apply] using (π.map_valRing (π.iso.symm y)).symm

/-- Every element of a valued field of characteristic `p` that is algebraic over `𝔽_p` lies in the
valuation ring (since every nonzero element is a root of unity). -/
private lemma mem_valRing_of_isAlgebraic_zmod {p : ℕ} [hp : Fact p.Prime]
    {K : Type u} [Field K] [CharP K p] [Algebra (ZMod p) K] (𝒪 : ValuationSubring K)
    {x : K} (hx : _root_.IsAlgebraic (ZMod p) x) : x ∈ 𝒪 := by
  by_cases hx0 : x = 0
  · exact hx0 ▸ zero_mem 𝒪
  · let S := IntermediateField.adjoin (ZMod p) ({x} : Set K)
    have : FiniteDimensional (ZMod p) ↥S :=
      IntermediateField.adjoin.finiteDimensional hx.isIntegral
    have : Finite ↥S := Module.finite_of_finite (ZMod p)
    let x' : ↥S := ⟨x, IntermediateField.mem_adjoin_simple_self (ZMod p) x⟩
    have hx'0 : x' ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
    let _ : Fintype (↥S)ˣ := Fintype.ofFinite _
    let u : (↥S)ˣ := Units.mk0 x' hx'0
    have hpow : u ^ Fintype.card (↥S)ˣ = 1 := pow_card_eq_one
    set m := Fintype.card (↥S)ˣ
    have hm_pos : 0 < m := Fintype.card_pos
    have hxm : x ^ m = 1 := by
      have h1 : (u : ↥S) ^ m = 1 := by simpa using congrArg Units.val hpow
      exact congrArg Subtype.val h1
    by_contra hnot
    have hinv_mem : x⁻¹ ∈ 𝒪 := (𝒪.mem_or_inv_mem x).resolve_left hnot
    have hinv_max : (⟨x⁻¹, hinv_mem⟩ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪 :=
      (mem_maxIdeal_valRing_iff 𝒪 ⟨x⁻¹, hinv_mem⟩).mpr (Or.inr (by simpa [inv_inv] using hnot))
    have hinv_pow : (x⁻¹) ^ m = 1 := by rw [inv_pow, hxm, inv_one]
    have h1_max : (1 : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪 := by
      have hm_eq : m = (m - 1) + 1 := by omega
      have heq : (1 : 𝒪) = ⟨(x⁻¹) ^ (m - 1), pow_mem hinv_mem _⟩ * ⟨x⁻¹, hinv_mem⟩ := by
        apply Subtype.ext
        change (1 : K) = (x⁻¹) ^ (m - 1) * x⁻¹
        rw [← pow_succ, ← hm_eq, hinv_pow]
      rw [heq]; exact Ideal.mul_mem_left _ _ hinv_max
    exact (IsLocalRing.maximalIdeal.isMaximal 𝒪).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1_max isUnit_one)

/-- Base partial isomorphism between the algebraic closures of `𝔽_p` inside `M₁` and `M₂`. -/
def basePartialIso {p : ℕ} [Fact p.Prime] (M₁ M₂ : ACVFModel.{u} p) :
    CountableAlgClosedPartialIso M₁ M₂ :=
  letI : Algebra (ZMod p) M₁.Carrier := (ZMod.castHom (dvd_refl p) M₁.Carrier).toAlgebra
  letI : Algebra (ZMod p) M₂.Carrier := (ZMod.castHom (dvd_refl p) M₂.Carrier).toAlgebra
  let A₁ : IntermediateField (ZMod p) M₁.Carrier := algebraicClosure (ZMod p) M₁.Carrier
  let A₂ : IntermediateField (ZMod p) M₂.Carrier := algebraicClosure (ZMod p) M₂.Carrier
  let e : ↥A₁ ≃ₐ[ZMod p] ↥A₂ := IsAlgClosure.equiv (ZMod p) ↥A₁ ↥A₂
  { F₁ := A₁.toSubfield
    F₂ := A₂.toSubfield
    countable₁ := countable_of_isAlgebraic (F := ZMod p) (E := ↥A₁)
    countable₂ := countable_of_isAlgebraic (F := ZMod p) (E := ↥A₂)
    algClosed₁ := IsAlgClosure.isAlgClosed (R := ZMod p) (K := ↥A₁)
      (self := algebraicClosure.isAlgClosure (ZMod p) M₁.Carrier)
    algClosed₂ := IsAlgClosure.isAlgClosed (R := ZMod p) (K := ↥A₂)
      (self := algebraicClosure.isAlgClosure (ZMod p) M₂.Carrier)
    iso := e.toRingEquiv
    map_valRing := fun x => by
      have hx1 : (x : M₁.Carrier) ∈ M₁.valRing :=
        mem_valRing_of_isAlgebraic_zmod M₁.valRing (mem_algebraicClosure_iff.mp x.2)
      have hx2 : ((e x : ↥A₂) : M₂.Carrier) ∈ M₂.valRing :=
        mem_valRing_of_isAlgebraic_zmod M₂.valRing (mem_algebraicClosure_iff.mp (e x).2)
      exact iff_of_true hx1 hx2 }

private def ultraMkM {p : ℕ} [Fact p.Prime] (M : ACVFModel.{u} p) (f : ℕ → M.Carrier) :
    (ultrapowerACVFModel M).Carrier := ultraMk f

private lemma ultrapower_ultraMk_sum {p : ℕ} [Fact p.Prime] (M : ACVFModel.{u} p)
    {ι : Type*} (s : Finset ι) (F : ι → ℕ → M.Carrier) :
    (∑ i ∈ s, ultraMkM M (F i)) = ultraMkM M (fun k => ∑ i ∈ s, F i k) := by
  let _ : Field (UltraCarrier M.Carrier) := ultraField
  exact ultraMk_sum s F

private lemma ultrapower_ultraMk_pow {p : ℕ} [Fact p.Prime] (M : ACVFModel.{u} p)
    (f : ℕ → M.Carrier) (n : ℕ) :
    (ultraMkM M f) ^ n = ultraMkM M (fun k => (f k) ^ n) := by
  let _ : Field (UltraCarrier M.Carrier) := ultraField
  exact ultraMk_pow f n

private lemma ultrapower_ultraMk_mul {p : ℕ} [Fact p.Prime] (M : ACVFModel.{u} p)
    (f g : ℕ → M.Carrier) :
    ultraMkM M f * ultraMkM M g = ultraMkM M (fun k => f k * g k) :=
  rfl

private lemma forth_align_valRing {K₁ K₂ : Type u} [Field K₁] [Field K₂] [Countable K₁]
    {E₁ E₂ : Type u} [Field E₁] [Field E₂] [IsAlgClosed E₁] [IsAlgClosed E₂]
    [Algebra K₁ E₁] [Algebra K₂ E₂]
    (𝒪₁ : ValuationSubring E₁) (𝒪₂ : ValuationSubring E₂)
    (f₁ : K₁ ≃+* K₂)
    (hf₁_val : ∀ x : K₁, algebraMap K₁ E₁ x ∈ 𝒪₁ ↔ algebraMap K₂ E₂ (f₁ x) ∈ 𝒪₂) :
    ∃ iso' : ↥(algebraicClosure K₁ E₁) ≃+* ↥(algebraicClosure K₂ E₂),
      (∀ x : ↥(algebraicClosure K₁ E₁),
        (x : E₁) ∈ 𝒪₁ ↔ ((iso' x : ↥(algebraicClosure K₂ E₂)) : E₂) ∈ 𝒪₂) ∧
      (∀ c : K₁, ((iso' (algebraMap K₁ _ c) : ↥(algebraicClosure K₂ E₂)) : E₂) =
        algebraMap K₂ E₂ (f₁ c)) := by
  let K1' := algebraicClosure K₁ E₁
  let K2' := algebraicClosure K₂ E₂
  have h1' : IsAlgClosure K₁ ↥K1' := algebraicClosure.isAlgClosure K₁ E₁
  have h2' : IsAlgClosure K₂ ↥K2' := algebraicClosure.isAlgClosure K₂ E₂
  have : Algebra.IsAlgebraic K₁ ↥K1' := h1'.isAlgebraic
  have : IsAlgClosed ↥K1' := IsAlgClosure.isAlgClosed (R := K₁) (K := ↥K1') (self := h1')
  have : Countable ↥K1' := countable_of_isAlgebraic (F := K₁) (E := ↥K1')
  obtain ⟨g, hg⟩ := exists_ringEquiv_isAlgClosure (L₁ := ↥K1') (L₂ := ↥K2') f₁
  let 𝒪₁' : ValuationSubring ↥K1' :=
    { carrier := { x | (x : E₁) ∈ 𝒪₁ }
      zero_mem' := zero_mem 𝒪₁
      one_mem' := one_mem 𝒪₁
      add_mem' := fun hx hy => add_mem (show (_ : E₁) ∈ 𝒪₁ from hx) (show (_ : E₁) ∈ 𝒪₁ from hy)
      neg_mem' := fun hx => neg_mem (show (_ : E₁) ∈ 𝒪₁ from hx)
      mul_mem' := fun hx hy => mul_mem (show (_ : E₁) ∈ 𝒪₁ from hx) (show (_ : E₁) ∈ 𝒪₁ from hy)
      mem_or_inv_mem' := fun x => by
        change (x : E₁) ∈ 𝒪₁ ∨ ((x⁻¹ : ↥K1') : E₁) ∈ 𝒪₁
        exact 𝒪₁.mem_or_inv_mem (x : E₁) }
  let 𝒪₂' : ValuationSubring ↥K1' :=
    { carrier := { x | ((g x : ↥K2') : E₂) ∈ 𝒪₂ }
      zero_mem' := by change ((g 0 : ↥K2') : E₂) ∈ 𝒪₂; simp [zero_mem]
      one_mem' := by change ((g 1 : ↥K2') : E₂) ∈ 𝒪₂; simp [one_mem]
      add_mem' := fun hx hy => by
        change ((g (_ + _) : ↥K2') : E₂) ∈ 𝒪₂
        rw [map_add]; exact add_mem (show _ ∈ 𝒪₂ from hx) (show _ ∈ 𝒪₂ from hy)
      neg_mem' := fun hx => by
        change ((g (-_) : ↥K2') : E₂) ∈ 𝒪₂
        rw [map_neg]; exact neg_mem (show _ ∈ 𝒪₂ from hx)
      mul_mem' := fun hx hy => by
        change ((g (_ * _) : ↥K2') : E₂) ∈ 𝒪₂
        rw [map_mul]; exact mul_mem (show _ ∈ 𝒪₂ from hx) (show _ ∈ 𝒪₂ from hy)
      mem_or_inv_mem' := fun x => by
        change ((g x : ↥K2') : E₂) ∈ 𝒪₂ ∨ ((g x⁻¹ : ↥K2') : E₂) ∈ 𝒪₂
        simpa [map_inv₀] using 𝒪₂.mem_or_inv_mem ((g x : ↥K2') : E₂) }
  have hres_eq : ∀ c : K₁, algebraMap K₁ ↥K1' c ∈ 𝒪₁' ↔ algebraMap K₁ ↥K1' c ∈ 𝒪₂' := by
    intro c
    change (algebraMap K₁ E₁ c) ∈ 𝒪₁ ↔ ((g (algebraMap K₁ ↥K1' c) : ↥K2') : E₂) ∈ 𝒪₂
    rw [hg c]
    exact hf₁_val c
  obtain ⟨σ, hσ⟩ := exists_algEquiv_valRing_countable_algClosed 𝒪₁' 𝒪₂' hres_eq
  refine ⟨σ.toRingEquiv.trans g, fun x => hσ x, fun c => ?_⟩
  change ((g (σ (algebraMap K₁ ↥K1' c)) : ↥K2') : E₂) = _
  rw [σ.commutes, hg c]
  rfl

private lemma eventually_all_finset_nat {α : Type*} (s : Finset α) (P : α → ℕ → Prop)
    (h : ∀ i ∈ s, ∀ᶠ k in (nonprincipalUltrafilterNat : Filter ℕ), P i k) :
    ∀ᶠ k in (nonprincipalUltrafilterNat : Filter ℕ), ∀ i ∈ s, P i k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ hi => (Finset.notMem_empty _ hi).elim
  | @insert a s ha ih =>
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact (ha'.and hs').mono fun k ⟨h1, h2⟩ i hi => by
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact h1
      · exact h2 i his

/-- Forth step between non-principal ultrapowers `M₁*` and `M₂*`: any partial isomorphism `π`
extends to one whose domain contains `a : (ultrapowerACVFModel M₁).Carrier`. -/
theorem forthPartialIso {p : ℕ} [Fact p.Prime] (M₁ M₂ : ACVFModel.{u} p)
    (π : CountableAlgClosedPartialIso (ultrapowerACVFModel M₁) (ultrapowerACVFModel M₂))
    (a : (ultrapowerACVFModel M₁).Carrier) :
    ∃ π' : CountableAlgClosedPartialIso (ultrapowerACVFModel M₁) (ultrapowerACVFModel M₂),
      ∃ hle1 : π.F₁ ≤ π'.F₁, π.F₂ ≤ π'.F₂ ∧ a ∈ π'.F₁ ∧
      ∀ x : π.F₁, (π'.iso ⟨x.1, hle1 x.2⟩ : (ultrapowerACVFModel M₂).Carrier) =
        (π.iso x : (ultrapowerACVFModel M₂).Carrier) := by
  classical
  by_cases ha : a ∈ π.F₁
  · exact ⟨π, le_rfl, le_rfl, ha, fun _ => rfl⟩
  · let _ : Countable π.F₁ := π.countable₁
    let _ : Countable π.F₂ := π.countable₂
    let _ : IsAlgClosed π.F₁ := π.algClosed₁
    let _ : IsAlgClosed π.F₂ := π.algClosed₂
    have : Countable (Polynomial π.F₁) := countable_polynomial
    let Pairs := { pq : Polynomial π.F₁ × Polynomial π.F₁ // pq.1 ≠ 0 ∧ pq.2 ≠ 0 }
    have : Nonempty Pairs := ⟨⟨(1, 1), one_ne_zero, one_ne_zero⟩⟩
    have : Countable Pairs := Subtype.countable
    obtain ⟨enum, henum⟩ := exists_surjective_nat Pairs
    let M1u := ultrapowerACVFModel M₁
    let M2u := ultrapowerACVFModel M₂
    have hrep : ∀ y : π.F₂, ∃ f : ℕ → M₂.Carrier, ultraMk f = (y : M2u.Carrier) :=
      fun y => Quotient.exists_rep (y : M2u.Carrier)
    choose rep hrep_eq using hrep
    let evalCoord : Polynomial π.F₁ → ℕ → M₂.Carrier → M₂.Carrier := fun P k x =>
      ∑ i ∈ Finset.range (P.natDegree + 1), rep (π.iso (P.coeff i)) k * x ^ i
    have hevalCoord_ultra : ∀ (P : Polynomial π.F₁) (c : ℕ → M₂.Carrier) (x : M2u.Carrier),
        x = (ultraMk c : M2u.Carrier) →
        (P.map ((π.F₂).subtype.comp π.iso.toRingHom)).eval x =
          (ultraMk (fun k => evalCoord P k (c k)) : M2u.Carrier) := by
      intro P c x hx
      rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective
        (Subtype.coe_injective.comp π.iso.injective), hx]
      change (∑ i ∈ Finset.range (P.natDegree + 1),
        (P.map (π.F₂.subtype.comp π.iso.toRingHom)).coeff i * ultraMkM M₂ c ^ i) =
        ultraMkM M₂ (fun k => evalCoord P k (c k))
      rw [← ultrapower_ultraMk_sum M₂]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_map, RingHom.comp_apply, Subfield.coe_subtype]
      have hr : (π.iso.toRingHom (P.coeff i) : M2u.Carrier) = ultraMkM M₂ (rep (π.iso (P.coeff i))) :=
        (hrep_eq (π.iso (P.coeff i))).symm
      rw [hr, ultrapower_ultraMk_pow M₂, ultrapower_ultraMk_mul M₂]
    let Cond : ℕ → ℕ → M₂.Carrier → Prop := fun i k x =>
      let pq := (enum i).1
      evalCoord pq.1 k x ≠ 0 ∧ evalCoord pq.2 k x ≠ 0 ∧
      (((pq.1.map π.F₁.subtype).eval a / (pq.2.map π.F₁.subtype).eval a ∈ M1u.valRing) ↔
        (evalCoord pq.1 k x / evalCoord pq.2 k x ∈ M₂.valRing))
    have hfin : ∀ N : ℕ, ∀ᶠ k in (nonprincipalUltrafilterNat : Filter ℕ),
        ∃ x : M₂.Carrier, ∀ i ≤ N, Cond i k x := by
      intro N
      let S : Finset (Polynomial π.F₁ × Polynomial π.F₁) :=
        (Finset.range (N + 1)).image (fun i => (enum i).1)
      have hS : ∀ pq ∈ S, pq.1 ≠ 0 ∧ pq.2 ≠ 0 := by
        intro pq hpq
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpq
        exact (enum i).2
      obtain ⟨b, hb⟩ := exists_swissCheese_witness M1u M2u π.F₁ π.F₂ π.iso π.map_valRing a ha S hS
      obtain ⟨bc, hbc⟩ := Quotient.exists_rep b
      have hcond_each : ∀ i ∈ Finset.range (N + 1),
          ∀ᶠ k in (nonprincipalUltrafilterNat : Filter ℕ), Cond i k (bc k) := by
        intro i hi
        have hmemS : (enum i).1 ∈ S := Finset.mem_image.mpr ⟨i, hi, rfl⟩
        obtain ⟨hP0, hQ0, hiff⟩ := hb (enum i).1 hmemS
        have hP_eq : ((enum i).1.1.map (π.F₂.subtype.comp π.iso.toRingHom)).eval b =
            (ultraMk (fun k => evalCoord (enum i).1.1 k (bc k)) : M2u.Carrier) :=
          hevalCoord_ultra _ bc b hbc.symm
        have hQ_eq : ((enum i).1.2.map (π.F₂.subtype.comp π.iso.toRingHom)).eval b =
            (ultraMk (fun k => evalCoord (enum i).1.2 k (bc k)) : M2u.Carrier) :=
          hevalCoord_ultra _ bc b hbc.symm
        have hP_ev : ∀ᶠ k in (nonprincipalUltrafilterNat : Filter ℕ), evalCoord (enum i).1.1 k (bc k) ≠ 0 := by
          rw [Ultrafilter.eventually_not]
          intro h0; apply hP0; rw [hP_eq]; exact ultraMk_eq_iff.mpr h0
        have hQ_ev : ∀ᶠ k in (nonprincipalUltrafilterNat : Filter ℕ), evalCoord (enum i).1.2 k (bc k) ≠ 0 := by
          rw [Ultrafilter.eventually_not]
          intro h0; apply hQ0; rw [hQ_eq]; exact ultraMk_eq_iff.mpr h0
        have hdiv_eq : ((enum i).1.1.map (π.F₂.subtype.comp π.iso.toRingHom)).eval b /
            ((enum i).1.2.map (π.F₂.subtype.comp π.iso.toRingHom)).eval b =
            (ultraMk (fun k => evalCoord (enum i).1.1 k (bc k) / evalCoord (enum i).1.2 k (bc k)) : M2u.Carrier) := by
          rw [hP_eq, hQ_eq]
          let _ : Field (UltraCarrier M₂.Carrier) := ultraField
          change (ultraMk _ : UltraCarrier M₂.Carrier) * (ultraMk _ : UltraCarrier M₂.Carrier)⁻¹ = _
          exact ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k => (div_eq_mul_inv _ _).symm)
        have hiff_ev : ∀ᶠ k in (nonprincipalUltrafilterNat : Filter ℕ),
            ((((enum i).1.1.map π.F₁.subtype).eval a / ((enum i).1.2.map π.F₁.subtype).eval a ∈ M1u.valRing) ↔
              (evalCoord (enum i).1.1 k (bc k) / evalCoord (enum i).1.2 k (bc k) ∈ M₂.valRing)) := by
          by_cases hL : ((enum i).1.1.map π.F₁.subtype).eval a / ((enum i).1.2.map π.F₁.subtype).eval a ∈ M1u.valRing
          · have hR : (ultraMk (fun k => evalCoord (enum i).1.1 k (bc k) / evalCoord (enum i).1.2 k (bc k)) : M2u.Carrier) ∈
                M2u.valRing := hdiv_eq ▸ hiff.mp hL
            exact ((mem_ultrapower_valRing_iff M₂ _).mp hR).mono fun k hk => iff_of_true hL hk
          · have hR : (ultraMk (fun k => evalCoord (enum i).1.1 k (bc k) / evalCoord (enum i).1.2 k (bc k)) : M2u.Carrier) ∉
                M2u.valRing := fun h => hL (hiff.mpr (hdiv_eq.symm ▸ h))
            have hnot_ev : ∀ᶠ k in (nonprincipalUltrafilterNat : Filter ℕ),
                evalCoord (enum i).1.1 k (bc k) / evalCoord (enum i).1.2 k (bc k) ∉ M₂.valRing := by
              rw [Ultrafilter.eventually_not]
              exact fun h => hR ((mem_ultrapower_valRing_iff M₂ _).mpr h)
            exact hnot_ev.mono fun k hk => iff_of_false hL hk
        exact (hP_ev.and (hQ_ev.and hiff_ev)).mono fun k ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩
      have hall := eventually_all_finset_nat (Finset.range (N + 1)) (fun i k => Cond i k (bc k)) hcond_each
      exact hall.mono fun k hk => ⟨bc k, fun i hi => hk i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
    have : Nonempty M₂.Carrier := ⟨0⟩
    obtain ⟨c, hc⟩ := ultrapower_countable_sat nonprincipalUltrafilterNat
      tail_mem_nonprincipalUltrafilterNat Cond hfin
    let b : M2u.Carrier := ultraMk c
    have hb_all : ∀ P Q : Polynomial π.F₁, P ≠ 0 → Q ≠ 0 →
        (P.map (π.F₂.subtype.comp π.iso.toRingHom)).eval b ≠ 0 ∧
        (Q.map (π.F₂.subtype.comp π.iso.toRingHom)).eval b ≠ 0 ∧
        ((P.map π.F₁.subtype).eval a / (Q.map π.F₁.subtype).eval a ∈ M1u.valRing ↔
          (P.map (π.F₂.subtype.comp π.iso.toRingHom)).eval b /
            (Q.map (π.F₂.subtype.comp π.iso.toRingHom)).eval b ∈ M2u.valRing) := by
      intro P Q hP0 hQ0
      obtain ⟨i, hi⟩ := henum ⟨(P, Q), hP0, hQ0⟩
      have hci := hc i
      have hi1 : (enum i).1.1 = P := congrArg (fun x => x.1.1) hi
      have hi2 : (enum i).1.2 = Q := congrArg (fun x => x.1.2) hi
      have hP_eq : (P.map (π.F₂.subtype.comp π.iso.toRingHom)).eval b =
          (ultraMk (fun k => evalCoord P k (c k)) : M2u.Carrier) := hevalCoord_ultra P c b rfl
      have hQ_eq : (Q.map (π.F₂.subtype.comp π.iso.toRingHom)).eval b =
          (ultraMk (fun k => evalCoord Q k (c k)) : M2u.Carrier) := hevalCoord_ultra Q c b rfl
      have hPb0 : (P.map (π.F₂.subtype.comp π.iso.toRingHom)).eval b ≠ 0 := by
        intro h0
        rw [hP_eq] at h0
        have hev0 := ultraMk_eq_iff.mp h0
        have hfalse : ∀ᶠ _ : ℕ in (nonprincipalUltrafilterNat : Filter ℕ), False :=
          (hci.and hev0).mono fun k ⟨⟨h1, _, _⟩, h2⟩ => (hi1 ▸ h1) h2
        exact nonprincipalUltrafilterNat.empty_notMem (by simp [Filter.eventually_iff] at hfalse)
      have hQb0 : (Q.map (π.F₂.subtype.comp π.iso.toRingHom)).eval b ≠ 0 := by
        intro h0
        rw [hQ_eq] at h0
        have hev0 := ultraMk_eq_iff.mp h0
        have hfalse : ∀ᶠ _ : ℕ in (nonprincipalUltrafilterNat : Filter ℕ), False :=
          (hci.and hev0).mono fun k ⟨⟨_, h1, _⟩, h2⟩ => (hi2 ▸ h1) h2
        exact nonprincipalUltrafilterNat.empty_notMem (by simp [Filter.eventually_iff] at hfalse)
      refine ⟨hPb0, hQb0, ?_⟩
      have hdiv_eq : (P.map (π.F₂.subtype.comp π.iso.toRingHom)).eval b /
          (Q.map (π.F₂.subtype.comp π.iso.toRingHom)).eval b =
          (ultraMk (fun k => evalCoord P k (c k) / evalCoord Q k (c k)) : M2u.Carrier) := by
        rw [hP_eq, hQ_eq]
        let _ : Field (UltraCarrier M₂.Carrier) := ultraField
        change (ultraMk _ : UltraCarrier M₂.Carrier) * (ultraMk _ : UltraCarrier M₂.Carrier)⁻¹ = _
        exact ultraMk_eq_iff.mpr (Filter.Eventually.of_forall fun k => (div_eq_mul_inv _ _).symm)
      rw [hdiv_eq]
      have hmem_iff : (ultraMk (fun k => evalCoord P k (c k) / evalCoord Q k (c k)) : M2u.Carrier) ∈ M2u.valRing ↔
          ∀ᶠ k in (nonprincipalUltrafilterNat : Filter ℕ), evalCoord P k (c k) / evalCoord Q k (c k) ∈ M₂.valRing :=
        mem_ultrapower_valRing_iff M₂ _
      refine Iff.trans ?_ hmem_iff.symm
      by_cases hL : (P.map π.F₁.subtype).eval a / (Q.map π.F₁.subtype).eval a ∈ M1u.valRing
      · refine iff_of_true hL (hci.mono fun k ⟨_, _, hiff⟩ => ?_)
        rw [hi1, hi2] at hiff
        exact hiff.mp hL
      · refine iff_of_false hL (fun hR => ?_)
        have hfalse : ∀ᶠ _ : ℕ in (nonprincipalUltrafilterNat : Filter ℕ), False :=
          (hci.and hR).mono fun k ⟨⟨_, _, hiff⟩, hk⟩ => by
            rw [hi1, hi2] at hiff
            exact hL (hiff.mpr hk)
        exact nonprincipalUltrafilterNat.empty_notMem (by simp [Filter.eventually_iff] at hfalse)
    let _ : Algebra π.F₁ M1u.Carrier := π.F₁.subtype.toAlgebra
    let _ : Algebra π.F₂ M2u.Carrier := π.F₂.subtype.toAlgebra
    have ha_trans : ∀ P : Polynomial π.F₁, P ≠ 0 → (P.map π.F₁.subtype).eval a ≠ 0 := by
      intro P hP hev
      have halg : _root_.IsAlgebraic π.F₁ a := ⟨P, hP, by rwa [Polynomial.aeval_def, ← Polynomial.eval_map]⟩
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (minpoly π.F₁ a) (by
        have hpos := minpoly.natDegree_pos halg.isIntegral
        rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero halg.isIntegral)]
        exact_mod_cast hpos.ne')
      have hirr := minpoly.irreducible halg.isIntegral
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hnotu : ¬ IsUnit (Polynomial.X - Polynomial.C r) := fun hu => by
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [Polynomial.natDegree_X_sub_C] at this
        omega
      have huq : IsUnit q := (hirr.isUnit_or_isUnit hq).resolve_left hnotu
      have hmon := minpoly.monic halg.isIntegral
      have hq_eq : q = 1 := by
        have h1 : (minpoly π.F₁ a).leadingCoeff = q.leadingCoeff := by
          rw [hq, Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C r).leadingCoeff, one_mul]
        rw [hmon.leadingCoeff] at h1
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit huq)]
        have hc0 : q.coeff 0 = 1 := by
          have := h1.symm
          rwa [Polynomial.leadingCoeff, Polynomial.natDegree_eq_zero_of_isUnit huq] at this
        rw [hc0, map_one]
      have hmin : minpoly π.F₁ a = Polynomial.X - Polynomial.C r := by rw [hq, hq_eq, mul_one]
      have ha_eq : a = (r : M1u.Carrier) := by
        have h0 := minpoly.aeval π.F₁ a
        rw [hmin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h0
        exact sub_eq_zero.mp h0
      exact ha (ha_eq ▸ r.2)
    have hb_trans : ∀ P : Polynomial π.F₁, P ≠ 0 →
        (P.map (π.F₂.subtype.comp π.iso.toRingHom)).eval b ≠ 0 :=
      fun P hP => (hb_all P 1 hP one_ne_zero).1
    let K1 : IntermediateField π.F₁ M1u.Carrier := IntermediateField.adjoin π.F₁ ({a} : Set M1u.Carrier)
    let K2 : IntermediateField π.F₂ M2u.Carrier := IntermediateField.adjoin π.F₂ ({b} : Set M2u.Carrier)
    let eval1 : Polynomial π.F₁ →+* M1u.Carrier := Polynomial.evalRingHom a |>.comp (Polynomial.mapRingHom π.F₁.subtype)
    let eval2 : Polynomial π.F₁ →+* M2u.Carrier := Polynomial.evalRingHom b |>.comp
      (Polynomial.mapRingHom (π.F₂.subtype.comp π.iso.toRingHom))
    have heval1_inj : Function.Injective eval1 := by
      rw [injective_iff_map_eq_zero]; intro P hP; by_contra hP0; exact ha_trans P hP0 hP
    have heval2_inj : Function.Injective eval2 := by
      rw [injective_iff_map_eq_zero]; intro P hP; by_contra hP0; exact hb_trans P hP0 hP
    let emb1 : RatFunc π.F₁ →+* M1u.Carrier := IsFractionRing.lift heval1_inj
    let emb2 : RatFunc π.F₁ →+* M2u.Carrier := IsFractionRing.lift heval2_inj
    have hemb1_mem : ∀ z : RatFunc π.F₁, emb1 z ∈ K1 := by
      intro z
      obtain ⟨P, Q, _, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial π.F₁) z
      rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      have hmemP : ∀ R : Polynomial π.F₁, eval1 R ∈ K1 := fun R => by
        change (R.map π.F₁.subtype).eval a ∈ K1
        rw [Polynomial.eval_eq_sum_range]
        refine sum_mem fun i _ => mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self π.F₁ a) i)
        rw [Polynomial.coeff_map]
        exact K1.algebraMap_mem (R.coeff i)
      exact div_mem (hmemP P) (hmemP Q)
    have hemb2_mem : ∀ z : RatFunc π.F₁, emb2 z ∈ K2 := by
      intro z
      obtain ⟨P, Q, _, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial π.F₁) z
      rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      have hmemP : ∀ R : Polynomial π.F₁, eval2 R ∈ K2 := fun R => by
        change (R.map (π.F₂.subtype.comp π.iso.toRingHom)).eval b ∈ K2
        rw [Polynomial.eval_eq_sum_range]
        refine sum_mem fun i _ => mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self π.F₂ b) i)
        rw [Polynomial.coeff_map]
        exact K2.algebraMap_mem (π.iso (R.coeff i))
      exact div_mem (hmemP P) (hmemP Q)
    have hemb1_surj : ∀ x : ↥K1, ∃ z : RatFunc π.F₁, emb1 z = x.1 := by
      intro x
      have hle : K1 ≤ (emb1.fieldRange).toIntermediateField (fun c => by
        refine ⟨algebraMap (Polynomial π.F₁) (RatFunc π.F₁) (Polynomial.C c), ?_⟩
        rw [IsFractionRing.lift_algebraMap]
        simp [eval1]; rfl) := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        refine ⟨algebraMap (Polynomial π.F₁) (RatFunc π.F₁) Polynomial.X, ?_⟩
        rw [IsFractionRing.lift_algebraMap]
        simp [eval1]
      exact hle x.2
    have hemb2_surj : ∀ y : ↥K2, ∃ z : RatFunc π.F₁, emb2 z = y.1 := by
      intro y
      have hle : K2 ≤ (emb2.fieldRange).toIntermediateField (fun c => by
        refine ⟨algebraMap (Polynomial π.F₁) (RatFunc π.F₁) (Polynomial.C (π.iso.symm c)), ?_⟩
        rw [IsFractionRing.lift_algebraMap]
        simp [eval2]; rfl) := by
        rw [IntermediateField.adjoin_le_iff]
        intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        refine ⟨algebraMap (Polynomial π.F₁) (RatFunc π.F₁) Polynomial.X, ?_⟩
        rw [IsFractionRing.lift_algebraMap]
        simp [eval2]
      exact hle y.2
    let e1 : RatFunc π.F₁ ≃+* ↥K1 :=
      RingEquiv.ofBijective (emb1.codRestrict K1.toSubring hemb1_mem)
        ⟨fun _ _ h => emb1.injective (congrArg Subtype.val h),
         fun x => let ⟨z, hz⟩ := hemb1_surj x; ⟨z, Subtype.ext hz⟩⟩
    let e2 : RatFunc π.F₁ ≃+* ↥K2 :=
      RingEquiv.ofBijective (emb2.codRestrict K2.toSubring hemb2_mem)
        ⟨fun _ _ h => emb2.injective (congrArg Subtype.val h),
         fun y => let ⟨z, hz⟩ := hemb2_surj y; ⟨z, Subtype.ext hz⟩⟩
    let f₁ : ↥K1 ≃+* ↥K2 := e1.symm.trans e2
    have hf₁_val : ∀ x : ↥K1, (x : M1u.Carrier) ∈ M1u.valRing ↔ (f₁ x : M2u.Carrier) ∈ M2u.valRing := by
      intro x
      obtain ⟨z, hz⟩ := hemb1_surj x
      have hx_eq : x = e1 z := Subtype.ext hz.symm
      rw [hx_eq]
      have hf1z : f₁ (e1 z) = e2 z := by simp [f₁]
      rw [hf1z]
      change emb1 z ∈ M1u.valRing ↔ emb2 z ∈ M2u.valRing
      obtain ⟨P, Q, hQ_mem, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial π.F₁) z
      have hQ0 : Q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hQ_mem
      rw [map_div₀, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap,
        IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
      by_cases hP0 : P = 0
      · subst hP0; simp [eval1, zero_mem]
      · exact (hb_all P Q hP0 hQ0).2.2
    have hf₁_extends : ∀ x : π.F₁,
        (f₁ ⟨x.1, K1.algebraMap_mem x⟩ : M2u.Carrier) = (π.iso x : M2u.Carrier) := by
      intro x
      have h1 : e1 (algebraMap (Polynomial π.F₁) (RatFunc π.F₁) (Polynomial.C x)) =
          ⟨x.1, K1.algebraMap_mem x⟩ := by
        apply Subtype.ext
        change emb1 (algebraMap (Polynomial π.F₁) (RatFunc π.F₁) (Polynomial.C x)) = x.1
        rw [IsFractionRing.lift_algebraMap]; simp [eval1]
      rw [← h1]
      have h2 : f₁ (e1 (algebraMap (Polynomial π.F₁) (RatFunc π.F₁) (Polynomial.C x))) =
          e2 (algebraMap (Polynomial π.F₁) (RatFunc π.F₁) (Polynomial.C x)) := by simp [f₁]
      rw [h2]
      change emb2 (algebraMap (Polynomial π.F₁) (RatFunc π.F₁) (Polynomial.C x)) = (π.iso x : M2u.Carrier)
      rw [IsFractionRing.lift_algebraMap]; simp [eval2]
    let _ : Algebra ↥K1 M1u.Carrier := K1.toSubfield.subtype.toAlgebra
    let _ : Algebra ↥K2 M2u.Carrier := K2.toSubfield.subtype.toAlgebra
    let K1' : IntermediateField ↥K1 M1u.Carrier := algebraicClosure ↥K1 M1u.Carrier
    let K2' : IntermediateField ↥K2 M2u.Carrier := algebraicClosure ↥K2 M2u.Carrier
    have : Countable (RatFunc π.F₁) := by
      have hsurj : Function.Surjective (fun pq : Polynomial π.F₁ × { Q : Polynomial π.F₁ // Q ≠ 0 } =>
          algebraMap (Polynomial π.F₁) (RatFunc π.F₁) pq.1 /
          algebraMap (Polynomial π.F₁) (RatFunc π.F₁) pq.2.1) := by
        intro z
        obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial π.F₁) z
        exact ⟨⟨P, ⟨Q, mem_nonZeroDivisors_iff_ne_zero.mp hQ⟩⟩, rfl⟩
      exact hsurj.countable
    have : Countable ↥K1 := e1.surjective.countable
    have : Countable ↥K2 := e2.surjective.countable
    have : Countable ↥K1' := countable_of_isAlgebraic (F := ↥K1) (E := ↥K1')
    have : Countable ↥K2' := countable_of_isAlgebraic (F := ↥K2) (E := ↥K2')
    have : IsAlgClosed ↥K1' := IsAlgClosure.isAlgClosed (R := ↥K1) (K := ↥K1')
      (self := algebraicClosure.isAlgClosure ↥K1 M1u.Carrier)
    have : IsAlgClosed ↥K2' := IsAlgClosure.isAlgClosed (R := ↥K2) (K := ↥K2')
      (self := algebraicClosure.isAlgClosure ↥K2 M2u.Carrier)
    obtain ⟨iso', hiso'_val, hiso'_comm⟩ :=
      forth_align_valRing M1u.valRing M2u.valRing f₁ hf₁_val
    have hle1 : π.F₁ ≤ K1'.toSubfield := fun x hx =>
      K1'.algebraMap_mem ⟨x, K1.algebraMap_mem ⟨x, hx⟩⟩
    have hle2 : π.F₂ ≤ K2'.toSubfield := fun y hy =>
      K2'.algebraMap_mem ⟨y, K2.algebraMap_mem ⟨y, hy⟩⟩
    have ha_mem : a ∈ K1'.toSubfield :=
      K1'.algebraMap_mem ⟨a, IntermediateField.mem_adjoin_simple_self π.F₁ a⟩
    refine ⟨{
      F₁ := K1'.toSubfield
      F₂ := K2'.toSubfield
      countable₁ := inferInstance
      countable₂ := inferInstance
      algClosed₁ := inferInstance
      algClosed₂ := inferInstance
      iso := iso'
      map_valRing := hiso'_val }, hle1, hle2, ha_mem, fun x => ?_⟩
    have hx_alg : (⟨x.1, hle1 x.2⟩ : ↥K1') = algebraMap ↥K1 ↥K1' ⟨x.1, K1.algebraMap_mem x⟩ := rfl
    change ((iso' ⟨x.1, hle1 x.2⟩ : ↥K2') : M2u.Carrier) = (π.iso x : M2u.Carrier)
    rw [hx_alg, hiso'_comm]
    exact hf₁_extends x

/-- Back step by symmetry of `forthPartialIso`. -/
theorem backPartialIso {p : ℕ} [Fact p.Prime] (M₁ M₂ : ACVFModel.{u} p)
    (π : CountableAlgClosedPartialIso (ultrapowerACVFModel M₁) (ultrapowerACVFModel M₂))
    (b : (ultrapowerACVFModel M₂).Carrier) :
    ∃ π' : CountableAlgClosedPartialIso (ultrapowerACVFModel M₁) (ultrapowerACVFModel M₂),
      ∃ hle1 : π.F₁ ≤ π'.F₁, π.F₂ ≤ π'.F₂ ∧ b ∈ π'.F₂ ∧
      ∀ x : π.F₁, (π'.iso ⟨x.1, hle1 x.2⟩ : (ultrapowerACVFModel M₂).Carrier) =
        (π.iso x : (ultrapowerACVFModel M₂).Carrier) := by
  obtain ⟨π'', hle2, hle1, hb, hext⟩ := forthPartialIso M₂ M₁ π.symm b
  refine ⟨π''.symm, hle1, hle2, hb, fun x => ?_⟩
  change (π''.iso.symm ⟨x.1, hle1 x.2⟩ : (ultrapowerACVFModel M₂).Carrier) =
    (π.iso x : (ultrapowerACVFModel M₂).Carrier)
  have h1 := hext (π.iso x)
  change (π''.iso ⟨(π.iso x : (ultrapowerACVFModel M₂).Carrier), hle2 (π.iso x).2⟩ :
      (ultrapowerACVFModel M₁).Carrier) = (π.iso.symm (π.iso x) : (ultrapowerACVFModel M₁).Carrier) at h1
  rw [π.iso.symm_apply_apply] at h1
  have h2 : π''.iso ⟨(π.iso x).1, hle2 (π.iso x).2⟩ = ⟨x.1, hle1 x.2⟩ := Subtype.ext h1
  have h3 := congrArg π''.iso.symm h2
  rw [π''.iso.symm_apply_apply] at h3
  exact congrArg Subtype.val h3.symm

/-- Term evaluation inside a subfield commutes with any partial isomorphism `π`. -/
private lemma lvalPure_term_realize_partialIso {p : ℕ} [Fact p.Prime]
    {M₁ M₂ : ACVFModel.{u} p} (π : CountableAlgClosedPartialIso M₁ M₂)
    {n : ℕ} (t : LvalPure.Term (Empty ⊕ Fin n)) (xs : Fin n → π.F₁) :
    ∃ val : π.F₁,
      @FirstOrder.Language.Term.realize LvalPure M₁.Carrier M₁.toLvalPureStructure _
        (Sum.elim Empty.elim (fun i => (xs i : M₁.Carrier))) t = (val : M₁.Carrier) ∧
      @FirstOrder.Language.Term.realize LvalPure M₂.Carrier M₂.toLvalPureStructure _
        (Sum.elim Empty.elim (fun i => (π.iso (xs i) : M₂.Carrier))) t = (π.iso val : M₂.Carrier) := by
  induction t with
  | var v =>
    rcases v with e | i
    · exact Empty.elim e
    · exact ⟨xs i, rfl, rfl⟩
  | @func k fn ts ih =>
    cases fn with
    | zero => exact ⟨0, rfl, by change (0 : M₂.Carrier) = (π.iso 0 : M₂.Carrier); simp⟩
    | one => exact ⟨1, rfl, by change (1 : M₂.Carrier) = (π.iso 1 : M₂.Carrier); simp⟩
    | neg =>
      obtain ⟨v0, hv0₁, hv0₂⟩ := ih 0
      refine ⟨-v0, ?_, ?_⟩
      · change -(@FirstOrder.Language.Term.realize LvalPure M₁.Carrier M₁.toLvalPureStructure _ _ (ts 0)) =
          -(v0 : M₁.Carrier)
        rw [hv0₁]
      · change -(@FirstOrder.Language.Term.realize LvalPure M₂.Carrier M₂.toLvalPureStructure _ _ (ts 0)) =
          (π.iso (-v0) : M₂.Carrier)
        rw [hv0₂, map_neg]; rfl
    | add =>
      obtain ⟨v0, hv0₁, hv0₂⟩ := ih 0
      obtain ⟨v1, hv1₁, hv1₂⟩ := ih 1
      refine ⟨v0 + v1, ?_, ?_⟩
      · change (@FirstOrder.Language.Term.realize LvalPure M₁.Carrier M₁.toLvalPureStructure _ _ (ts 0)) +
          (@FirstOrder.Language.Term.realize LvalPure M₁.Carrier M₁.toLvalPureStructure _ _ (ts 1)) =
          (v0 : M₁.Carrier) + (v1 : M₁.Carrier)
        rw [hv0₁, hv1₁]
      · change (@FirstOrder.Language.Term.realize LvalPure M₂.Carrier M₂.toLvalPureStructure _ _ (ts 0)) +
          (@FirstOrder.Language.Term.realize LvalPure M₂.Carrier M₂.toLvalPureStructure _ _ (ts 1)) =
          (π.iso (v0 + v1) : M₂.Carrier)
        rw [hv0₂, hv1₂, map_add]; rfl
    | mul =>
      obtain ⟨v0, hv0₁, hv0₂⟩ := ih 0
      obtain ⟨v1, hv1₁, hv1₂⟩ := ih 1
      refine ⟨v0 * v1, ?_, ?_⟩
      · change (@FirstOrder.Language.Term.realize LvalPure M₁.Carrier M₁.toLvalPureStructure _ _ (ts 0)) *
          (@FirstOrder.Language.Term.realize LvalPure M₁.Carrier M₁.toLvalPureStructure _ _ (ts 1)) =
          (v0 : M₁.Carrier) * (v1 : M₁.Carrier)
        rw [hv0₁, hv1₁]
      · change (@FirstOrder.Language.Term.realize LvalPure M₂.Carrier M₂.toLvalPureStructure _ _ (ts 0)) *
          (@FirstOrder.Language.Term.realize LvalPure M₂.Carrier M₂.toLvalPureStructure _ _ (ts 1)) =
          (π.iso (v0 * v1) : M₂.Carrier)
        rw [hv0₂, hv1₂, map_mul]; rfl

/-- Back-and-forth elementary equivalence for all `LvalPure` bounded formulas between `M₁*` and `M₂*`. -/
theorem realize_iff_of_partialIso {p : ℕ} [Fact p.Prime] (M₁ M₂ : ACVFModel.{u} p) :
    ∀ {n : ℕ} (ψ : LvalPure.BoundedFormula Empty n)
      (π : CountableAlgClosedPartialIso (ultrapowerACVFModel M₁) (ultrapowerACVFModel M₂))
      (xs : Fin n → π.F₁),
      @FirstOrder.Language.BoundedFormula.Realize LvalPure (ultrapowerACVFModel M₁).Carrier
        (ultrapowerACVFModel M₁).toLvalPureStructure _ _ ψ Empty.elim
        (fun i => (xs i : (ultrapowerACVFModel M₁).Carrier)) ↔
      @FirstOrder.Language.BoundedFormula.Realize LvalPure (ultrapowerACVFModel M₂).Carrier
        (ultrapowerACVFModel M₂).toLvalPureStructure _ _ ψ Empty.elim
        (fun i => (π.iso (xs i) : (ultrapowerACVFModel M₂).Carrier)) := by
  intro n ψ
  induction ψ with
  | falsum => intro _ _; exact Iff.rfl
  | equal t₁ t₂ =>
    intro π xs
    obtain ⟨v₁, hv₁₁, hv₁₂⟩ := lvalPure_term_realize_partialIso π t₁ xs
    obtain ⟨v₂, hv₂₁, hv₂₂⟩ := lvalPure_term_realize_partialIso π t₂ xs
    change @FirstOrder.Language.Term.realize LvalPure _ (ultrapowerACVFModel M₁).toLvalPureStructure _ _ t₁ =
        @FirstOrder.Language.Term.realize LvalPure _ (ultrapowerACVFModel M₁).toLvalPureStructure _ _ t₂ ↔
      @FirstOrder.Language.Term.realize LvalPure _ (ultrapowerACVFModel M₂).toLvalPureStructure _ _ t₁ =
        @FirstOrder.Language.Term.realize LvalPure _ (ultrapowerACVFModel M₂).toLvalPureStructure _ _ t₂
    rw [hv₁₁, hv₂₁, hv₁₂, hv₂₂]
    exact ⟨fun h => by rw [Subtype.ext h], fun h => congrArg Subtype.val (π.iso.injective (Subtype.ext h))⟩
  | rel r ts =>
    intro π xs
    cases r with
    | isValRing =>
      obtain ⟨v, hv₁, hv₂⟩ := lvalPure_term_realize_partialIso π (ts 0) xs
      change (@FirstOrder.Language.Term.realize LvalPure _ (ultrapowerACVFModel M₁).toLvalPureStructure _ _ (ts 0)) ∈
          (ultrapowerACVFModel M₁).valRing ↔
        (@FirstOrder.Language.Term.realize LvalPure _ (ultrapowerACVFModel M₂).toLvalPureStructure _ _ (ts 0)) ∈
          (ultrapowerACVFModel M₂).valRing
      rw [hv₁, hv₂]
      exact π.map_valRing v
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro π xs
    exact imp_congr (ih₁ π xs) (ih₂ π xs)
  | @all k ψ ih =>
    intro π xs
    constructor
    · intro h y
      obtain ⟨π', hle1, _, hy, hext⟩ := backPartialIso M₁ M₂ π y
      let a' : π'.F₁ := π'.iso.symm ⟨y, hy⟩
      let xs' : Fin (k + 1) → π'.F₁ :=
        Fin.snoc (fun i => ⟨(xs i).1, hle1 (xs i).2⟩) a'
      have h1 : (fun i : Fin (k + 1) => (xs' i : (ultrapowerACVFModel M₁).Carrier)) =
          Fin.snoc (fun i => (xs i : (ultrapowerACVFModel M₁).Carrier)) (a' : (ultrapowerACVFModel M₁).Carrier) := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [xs']
      have h2 : (fun i : Fin (k + 1) => (π'.iso (xs' i) : (ultrapowerACVFModel M₂).Carrier)) =
          Fin.snoc (fun i => (π.iso (xs i) : (ultrapowerACVFModel M₂).Carrier)) y := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [xs', a']
        · intro j; simp [xs', hext (xs j)]
      have hsat1 := h (a' : (ultrapowerACVFModel M₁).Carrier)
      rw [← h1] at hsat1
      have hsat2 := (ih π' xs').mp hsat1
      rwa [h2] at hsat2
    · intro h x
      obtain ⟨π', hle1, _, hx, hext⟩ := forthPartialIso M₁ M₂ π x
      let a' : π'.F₁ := ⟨x, hx⟩
      let xs' : Fin (k + 1) → π'.F₁ :=
        Fin.snoc (fun i => ⟨(xs i).1, hle1 (xs i).2⟩) a'
      have h1 : (fun i : Fin (k + 1) => (xs' i : (ultrapowerACVFModel M₁).Carrier)) =
          Fin.snoc (fun i => (xs i : (ultrapowerACVFModel M₁).Carrier)) x := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [xs', a']
      have h2 : (fun i : Fin (k + 1) => (π'.iso (xs' i) : (ultrapowerACVFModel M₂).Carrier)) =
          Fin.snoc (fun i => (π.iso (xs i) : (ultrapowerACVFModel M₂).Carrier))
            (π'.iso a' : (ultrapowerACVFModel M₂).Carrier) := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [xs']
        · intro j; simp [xs', hext (xs j)]
      have hsat2 := h (π'.iso a' : (ultrapowerACVFModel M₂).Carrier)
      rw [← h2] at hsat2
      have hsat1 := (ih π' xs').mpr hsat2
      rwa [h1] at hsat1

/-- **Robinson (1956) Completeness of `ACVF_{p,p}`**: any two models `M₁, M₂` of `ACVF_{p,p}`
satisfy the exact same first-order `LvalPure`-sentences. -/
theorem acvf_elementarilyEquivalent {p : ℕ} [Fact p.Prime] (M₁ M₂ : ACVFModel.{u} p)
    (φ : LvalPure.Sentence) :
    (let _ := M₁.toLvalPureStructure; M₁.Carrier ⊨ φ) ↔
    (let _ := M₂.toLvalPureStructure; M₂.Carrier ⊨ φ) := by
  rw [← ultrapowerACVFModel_sentence_iff M₁ φ, ← ultrapowerACVFModel_sentence_iff M₂ φ]
  have h := realize_iff_of_partialIso M₁ M₂ φ (basePartialIso (ultrapowerACVFModel M₁) (ultrapowerACVFModel M₂))
    Fin.elim0
  have h1 : (fun i : Fin 0 => ((Fin.elim0 i : (basePartialIso (ultrapowerACVFModel M₁)
      (ultrapowerACVFModel M₂)).F₁) : (ultrapowerACVFModel M₁).Carrier)) = default :=
    Subsingleton.elim _ _
  have h2 : (fun i : Fin 0 => (((basePartialIso (ultrapowerACVFModel M₁)
      (ultrapowerACVFModel M₂)).iso (Fin.elim0 i)) : (ultrapowerACVFModel M₂).Carrier)) = default :=
    Subsingleton.elim _ _
  have h3 : Empty.elim = (default : Empty → (ultrapowerACVFModel M₁).Carrier) := Subsingleton.elim _ _
  have h4 : Empty.elim = (default : Empty → (ultrapowerACVFModel M₂).Carrier) := Subsingleton.elim _ _
  simpa [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize, h1, h2, h3, h4] using h

/-- **Main Instance**: Full zero-`sorry`, zero-custom-axiom discharge of `ACVFCompleteness.{u} p`
from `MVLean.Research.PerfectHullMonograph.ExternalLiterature`. -/
theorem acvfCompleteness (p : ℕ) [Fact p.Prime] : ACVFCompleteness.{u} p where
  exists_completeRankOne := exists_completeRankOneACVF p
  elementarilyEquivalent := acvf_elementarilyEquivalent

end RobinsonCompleteness

end MVLean.Research.PerfectHullMonograph.ExternalLit.ACVF

