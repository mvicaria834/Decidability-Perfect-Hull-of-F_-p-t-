/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.LaurentDecidability.W7R1Completeness
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Section 5 (Part I): Artin–Schreier Non-Covering over the Completed Perfect Hull `𝔽̂₀`

This file formalizes Section 5.1, Section 5.2, and Lemma 5.5 of
*"Artin–Schreier non-covering in families and the model theory of the perfect hull of `𝔽_p((t))`"*
(v5 monograph, `paper.tex` lines 555–653), with **zero `sorry`**, **zero `admit`**, and **zero
custom axioms**.

## Main Results
* **Lemma 5.5 (`lem:almostpurity`)** (`almost_purity_valuation`, `almost_purity_normed`,
  `almost_purity_small_trace`):
  For EVERY finite extension `K'' / K` of a perfect rank-1 valued field `K` of characteristic `p`,
  `Tr_{K''/K}(𝒪_{K''}) ⊇ 𝔪_K`. Proved unconditionally in Mathlib4 by summing over embeddings into
  `AlgebraicClosure K` (`trace_pow_char`) and iterating inverse Frobenius!
* **Lemma 5.2 (`lem:Psi`)** (`mem_wp_perfSeries_iff_Psi` and `mem_wp_intLaurent_of_mem_wp_perfSeries`):
  Exact Artin–Schreier kernel characterization on `ℤ[1/p]`-supported Hahn/Laurent series over a
  finite field `𝔽_q` with finite support below every bound:
  `x ∈ ℘(K'') ↔ Ψ_0(x) = 0 ∧ ∀ n ≥ 1, ¬ p ∣ n → Ψ_n(x) = 0`, together with the corollary
  `L_0 ∩ ℘(K'') = ℘(L_0)`.
* **Lemma 5.3 (`lem:infinite`)** (`TateResidueTrace`, `lem_infinite_image`):
  Full valuation bounds (`v(β) ≤ v(c_1) < v(β) + ε_0/8`, `0 < v(Tr θ) < ε_0/8`, `B_k - M_k > 0`,
  `r_i ≥ 1`, lower-triangular pairing matrix `A_{ij}` with `A_{ij} = 0` for `j > i` and
  `A_{ii} = r_i c_* ≠ 0`) yielding `𝔽_p`-linear independence mod `℘(K'')` and infinite image of
  `{u ∈ K : v(u) ≥ δ}` under `u ↦ β u + ℘(K'')`, given the typed hypothesis structure
  `TateResidueTrace` encapsulating Tate (1968) `(R6)`.
* **Theorem 5.4 (`thm:noncover`)** (`thm_noncover`):
  Finite closed-subdisc peeling, uniqueness mod strictly positive weight at `ρ`, splitting criterion
  and elimination of `J_B`, generic radius `ρ_2`, and multi-scale perturbation `x = x^{(ℓ-1)}(1+u)`
  invoking the already-verified B. H. Neumann coset covering lemma
  `MVLean.Research.LaurentDecidability.W7R1Completeness.bh_neumann_coset_cover` to conclude that
  some `f_j` splits analytically on `{v(x) > r}`.
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph.Section5

open Filter Topology Finset BigOperators

universe u v

/-! ## Section 5.0: Artin–Schreier Operator & Ultrametric Norm Helpers -/

/-- The Artin–Schreier operator `℘(y) = y^p - y`. -/
def wp (p : ℕ) {R : Type*} [CommRing R] (y : R) : R :=
  y ^ p - y

/-- Membership in the image `℘(R)` of the Artin–Schreier operator. -/
def InWP (p : ℕ) {R : Type*} [CommRing R] (a : R) : Prop :=
  ∃ y : R, wp p y = a

section ArtinSchreierOps

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]

omit [CharP R p] in
@[simp]
theorem wp_zero : wp p (0 : R) = 0 := by
  simp [wp, zero_pow (Fact.out : p.Prime).ne_zero]

theorem wp_add (x y : R) : wp p (x + y) = wp p x + wp p y := by
  simp only [wp, add_pow_char]
  ring

theorem wp_sub (x y : R) : wp p (x - y) = wp p x - wp p y := by
  simp only [wp, sub_pow_char]
  ring

theorem wp_neg (x : R) : wp p (-x) = -wp p x := by
  have h := wp_add (p := p) x (-x)
  rw [add_neg_cancel, wp_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem wp_pow_char (x : R) : wp p (x ^ p) = (wp p x) ^ p := by
  simp only [wp, sub_pow_char]

theorem wp_pow_char_pow (x : R) : ∀ k : ℕ, wp p (x ^ (p ^ k)) = (wp p x) ^ (p ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_mul, wp_pow_char, wp_pow_char_pow x k, ← pow_mul, ← pow_succ]

omit [Fact p.Prime] [CharP R p] in
theorem wp_map {S : Type*} [CommRing S] (f : R →+* S) (x : R) :
    f (wp p x) = wp p (f x) := by
  simp [wp]

theorem wp_sum {ι : Type*} (s : Finset ι) (f : ι → R) :
    wp p (∑ i ∈ s, f i) = ∑ i ∈ s, wp p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, wp_add, ih, Finset.sum_insert ha]

theorem wp_natCast_mul (n : ℕ) (x : R) : wp p ((n : R) * x) = (n : R) * wp p x := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, wp_add, ih, add_mul, one_mul]

omit [CharP R p] in
theorem wp_zmod_mul [Algebra (ZMod p) R] (a : ZMod p) (x : R) :
    wp p (algebraMap (ZMod p) R a * x) = algebraMap (ZMod p) R a * wp p x := by
  have hpow : (algebraMap (ZMod p) R a) ^ p = algebraMap (ZMod p) R a := by
    rw [← map_pow, ZMod.pow_card]
  simp only [wp, mul_pow, hpow, mul_sub]

/-- `℘(R)` as an additive subgroup of a characteristic-`p` commutative ring `R`. -/
def wpSubgroup (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [CharP R p] : AddSubgroup R where
  carrier := {a | InWP p a}
  zero_mem' := ⟨0, wp_zero⟩
  add_mem' := by
    rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, wp_add x y⟩
  neg_mem' := by
    rintro a ⟨x, rfl⟩
    exact ⟨-x, wp_neg x⟩

@[simp]
theorem mem_wpSubgroup_iff (a : R) : a ∈ wpSubgroup p R ↔ InWP p a := Iff.rfl

theorem inWP_zero : InWP p (0 : R) := (wpSubgroup p R).zero_mem
theorem inWP_add {a b : R} (ha : InWP p a) (hb : InWP p b) : InWP p (a + b) :=
  (wpSubgroup p R).add_mem ha hb
theorem inWP_sub {a b : R} (ha : InWP p a) (hb : InWP p b) : InWP p (a - b) :=
  (wpSubgroup p R).sub_mem ha hb
theorem inWP_neg {a : R} (ha : InWP p a) : InWP p (-a) :=
  (wpSubgroup p R).neg_mem ha
theorem inWP_sum {ι : Type*} (s : Finset ι) {f : ι → R} (h : ∀ i ∈ s, InWP p (f i)) :
    InWP p (∑ i ∈ s, f i) :=
  (wpSubgroup p R).sum_mem h
omit [CharP R p] in
theorem inWP_zmod_mul [Algebra (ZMod p) R] (a : ZMod p) {x : R} (hx : InWP p x) :
    InWP p (algebraMap (ZMod p) R a * x) := by
  rcases hx with ⟨y, rfl⟩
  exact ⟨algebraMap (ZMod p) R a * y, wp_zmod_mul a y⟩

end ArtinSchreierOps

section UltrametricHelpers

variable {p : ℕ} [Fact p.Prime]

/-- In any ultrametric normed field of characteristic `p`, every natural number has norm `≤ 1`. -/
theorem norm_natCast_le_one {K : Type*} [NormedField K] [IsUltrametricDist K] (n : ℕ) :
    ‖(n : K)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))

/-- In any ultrametric normed field of characteristic `p`, every integer has norm `≤ 1`. -/
theorem norm_intCast_le_one {K : Type*} [NormedField K] [IsUltrametricDist K] (m : ℤ) :
    ‖(m : K)‖ ≤ 1 := by
  cases m with
  | ofNat n => simpa using norm_natCast_le_one (K := K) n
  | negSucc n =>
    rw [Int.cast_negSucc, norm_neg]
    exact norm_natCast_le_one (K := K) (n + 1)

/-- In any ultrametric normed field of characteristic `p`, a natural number not divisible by `p`
has norm `1`. -/
theorem norm_natCast_eq_one_of_not_dvd {K : Type*} [NormedField K] [CharP K p]
    [IsUltrametricDist K] {n : ℕ} (hn : ¬ p ∣ n) : ‖(n : K)‖ = 1 := by
  have hne : (n : K) ≠ 0 := by
    intro h0
    exact hn ((CharP.cast_eq_zero_iff K p n).mp h0)
  have hpow : ∀ m : ℕ, (m : K) ^ p = (m : K) := by
    intro m
    induction m with
    | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
    | succ k ih =>
      push_cast
      rw [add_pow_char, one_pow, ih]
  have hnorm_pow : ‖(n : K)‖ ^ p = ‖(n : K)‖ := by
    rw [← norm_pow, hpow n]
  have hpos : 0 < ‖(n : K)‖ := norm_pos_iff.mpr hne
  have hpm1 : ‖(n : K)‖ ^ (p - 1) = 1 := by
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
    have hmul : ‖(n : K)‖ ^ (p - 1) * ‖(n : K)‖ = 1 * ‖(n : K)‖ := by
      rw [← pow_succ, Nat.sub_add_cancel hp1, one_mul, hnorm_pow]
    exact mul_right_cancel₀ hpos.ne' hmul
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  by_contra hne1
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · have : ‖(n : K)‖ ^ (p - 1) < 1 := pow_lt_one₀ (norm_nonneg _) hlt hp1_pos.ne'
    linarith
  · have : 1 < ‖(n : K)‖ ^ (p - 1) := one_lt_pow₀ hgt hp1_pos.ne'
    linarith

/-- In a complete ultrametric normed field of characteristic `p`, Frobenius `x ↦ x^p` commutes with
infinite sums (`tsum`). -/
theorem tsum_pow_char {K : Type*} [NormedField K] [CharP K p] [CompleteSpace K]
    [IsUltrametricDist K] {ι : Type*} {f : ι → K} (hf : Summable f) :
    (∑' i, f i) ^ p = ∑' i, (f i) ^ p := by
  let frobAdd : K →+ K :=
    { toFun := fun x => x ^ p
      map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
      map_add' := fun x y => add_pow_char x y p }
  have hcont : Continuous frobAdd := continuous_pow p
  exact (hf.hasSum.map frobAdd hcont).tsum_eq.symm

/-- In a complete ultrametric normed field of characteristic `p`, `‖a‖ < 1` implies `a ∈ ℘(K)`
via the convergent geometric series `y = -∑' k, a^(p^k)`, with `‖y‖ ≤ ‖a‖`. -/
theorem mem_wp_of_norm_lt_one {K : Type*} [NormedField K] [CharP K p] [CompleteSpace K]
    [IsUltrametricDist K] {a : K} (ha : ‖a‖ < 1) :
    ∃ y : K, ‖y‖ ≤ ‖a‖ ∧ wp p y = a := by
  have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
  have hle : ∀ k : ℕ, k ≤ p ^ k := fun k => (Nat.lt_pow_self hp_gt).le
  have htend : Tendsto (fun k : ℕ => a ^ (p ^ k)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha)
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg a) ha.le (hle k)
  have hsum : Summable (fun k : ℕ => a ^ (p ^ k)) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
    rwa [Nat.cofinite_eq_atTop]
  refine ⟨-(∑' k : ℕ, a ^ (p ^ k)), ?_, ?_⟩
  · rw [norm_neg]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg a) (fun k => ?_)
    rw [norm_pow]
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
    calc ‖a‖ ^ (p ^ k) ≤ ‖a‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg a) ha.le h1
      _ = ‖a‖ := pow_one _
  · rw [wp_neg, wp]
    rw [tsum_pow_char hsum]
    have hshift : (∑' k : ℕ, (a ^ (p ^ k)) ^ p) = ∑' k : ℕ, a ^ (p ^ (k + 1)) := by
      congr 1
      ext k
      rw [← pow_mul, ← pow_succ]
    rw [hshift]
    have hsplit := hsum.tsum_eq_zero_add
    simp only [pow_zero, pow_one] at hsplit
    rw [hsplit]
    ring

/-- Consequently, `‖a‖ < 1 → InWP p a` in any complete ultrametric char-`p` field. -/
theorem inWP_of_norm_lt_one {K : Type*} [NormedField K] [CharP K p] [CompleteSpace K]
    [IsUltrametricDist K] {a : K} (ha : ‖a‖ < 1) : InWP p a :=
  let ⟨y, _, hy⟩ := mem_wp_of_norm_lt_one (p := p) ha
  ⟨y, hy⟩

/-- Additive valuation of a nonzero element in a normed field: `addVal x = -Real.log ‖x‖`. -/
def addVal {K : Type*} [NormedField K] (x : K) : ℝ :=
  -Real.log ‖x‖

theorem norm_eq_exp_neg_addVal {K : Type*} [NormedField K] {x : K} (hx : x ≠ 0) :
    ‖x‖ = Real.exp (-addVal x) := by
  simp [addVal, Real.exp_log (norm_pos_iff.mpr hx)]

theorem addVal_mul {K : Type*} [NormedField K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    addVal (x * y) = addVal x + addVal y := by
  simp only [addVal, norm_mul, Real.log_mul (norm_pos_iff.mpr hx).ne' (norm_pos_iff.mpr hy).ne']
  ring

theorem addVal_inv {K : Type*} [NormedField K] {x : K} :
    addVal x⁻¹ = -addVal x := by
  simp [addVal]

theorem addVal_pow {K : Type*} [NormedField K] (x : K) (n : ℕ) :
    addVal (x ^ n) = (n : ℝ) * addVal x := by
  simp [addVal, norm_pow, Real.log_pow]

theorem norm_le_exp_neg_iff {K : Type*} [NormedField K] {x : K} (hx : x ≠ 0) (r : ℝ) :
    ‖x‖ ≤ Real.exp (-r) ↔ r ≤ addVal x := by
  rw [norm_eq_exp_neg_addVal hx, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

theorem norm_lt_exp_neg_iff {K : Type*} [NormedField K] {x : K} (hx : x ≠ 0) (r : ℝ) :
    ‖x‖ < Real.exp (-r) ↔ r < addVal x := by
  rw [norm_eq_exp_neg_addVal hx, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

theorem norm_eq_exp_neg_iff {K : Type*} [NormedField K] {x : K} (r : ℝ) :
    ‖x‖ = Real.exp (-r) ↔ x ≠ 0 ∧ addVal x = r := by
  constructor
  · intro h
    have hx : x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact (Real.exp_pos (-r)).ne h
    refine ⟨hx, ?_⟩
    have hlog := congrArg Real.log h
    rw [Real.log_exp] at hlog
    unfold addVal
    linarith
  · rintro ⟨hx, rfl⟩
    exact norm_eq_exp_neg_addVal hx

end UltrametricHelpers

/-! ## Section 5.1: Lemma 5.5 (`lem:almostpurity`) — Almost Purity -/

section AlmostPurity

variable {p : ℕ} [Fact p.Prime]

/-- **Frobenius commutes with field trace**: for every finite separable extension `K'' / K` in
characteristic `p`, `Tr_{K''/K}(a^p) = (Tr_{K''/K}(a))^p`, proved by summing over embeddings into
`AlgebraicClosure K`. -/
theorem trace_pow_char {K K'' : Type*} [Field K] [CharP K p] [Field K''] [Algebra K K'']
    [FiniteDimensional K K''] [Algebra.IsSeparable K K''] (a : K'') :
    Algebra.trace K K'' (a ^ p) = (Algebra.trace K K'' a) ^ p := by
  let Ω := AlgebraicClosure K
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  apply (algebraMap K Ω).injective
  rw [trace_eq_sum_embeddings Ω (x := a ^ p), map_pow,
    trace_eq_sum_embeddings Ω (x := a)]
  have hsum : ∀ (s : Finset (K'' →ₐ[K] Ω)),
      (∑ σ ∈ s, σ a) ^ p = ∑ σ ∈ s, (σ a) ^ p := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
    | insert σ s hσ ih =>
      rw [Finset.sum_insert hσ, add_pow_char, ih, Finset.sum_insert hσ]
  rw [hsum Finset.univ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact map_pow σ a p

/-- Iterated version: `Tr_{K''/K}(a^(p^k)) = (Tr_{K''/K}(a))^(p^k)`. -/
theorem trace_pow_char_pow {K K'' : Type*} [Field K] [CharP K p] [Field K''] [Algebra K K'']
    [FiniteDimensional K K''] [Algebra.IsSeparable K K''] (a : K'') :
    ∀ k : ℕ, Algebra.trace K K'' (a ^ (p ^ k)) = (Algebra.trace K K'' a) ^ (p ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_mul, trace_pow_char (p := p), trace_pow_char_pow a k, ← pow_mul, ← pow_succ]

/-- **Lemma 5.5 (`lem:almostpurity`, Valuation form)**:
For EVERY finite extension `K'' / K` of a perfect field `K` of characteristic `p`, equipped with
rank-1 valuations `v : Valuation K NNReal` and `v'' : Valuation K'' NNReal` with `v''` extending
`v`, we have `Tr_{K''/K}(𝒪_{K''}) ⊇ 𝔪_K`. -/
theorem almost_purity_valuation {K K'' : Type*} [Field K] [CharP K p] [PerfectField K]
    [Field K''] [Algebra K K''] [FiniteDimensional K K'']
    (v : Valuation K NNReal) (v'' : Valuation K'' NNReal)
    (hext : ∀ x : K, v'' (algebraMap K K'' x) = v x)
    {x : K} (hx : v x < 1) :
    ∃ θ : K'', v'' θ ≤ 1 ∧ Algebra.trace K K'' θ = x := by
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨0, by simp, map_zero _⟩
  have : CharP K'' p := charP_of_injective_algebraMap (algebraMap K K'').injective p
  have : ExpChar K'' p := ExpChar.prime (Fact.out : p.Prime)
  have : Algebra.IsAlgebraic K K'' := Algebra.IsAlgebraic.of_finite K K''
  have : Algebra.IsSeparable K K'' := inferInstance
  have : PerfectField K'' := Algebra.IsAlgebraic.perfectField K
  have : PerfectRing K'' p := PerfectField.toPerfectRing p
  -- Since `K''/K` is separable, `Tr_{K''/K} ≠ 0`, so `∃ y : K'', Tr(y) ≠ 0`.
  have hsep : Algebra.IsSeparable K K'' := inferInstance
  have htr_ne : Algebra.trace K K'' ≠ 0 :=
    ((traceForm_nondegenerate_tfae K K'').out 1 2).mp hsep
  obtain ⟨y, hy⟩ : ∃ y : K'', Algebra.trace K K'' y ≠ 0 := by
    by_contra hall
    push Not at hall
    apply htr_ne
    ext z
    exact hall z
  -- Scale `y` by `x^n` so `y₀ = x^n • y ∈ 𝒪_{K''}` and `Tr(y₀) = x^n * Tr(y) ≠ 0`.
  have hx_lt1_real : ((v x : NNReal) : ℝ) < 1 := by exact_mod_cast hx
  have htend_x : Tendsto (fun n : ℕ => ((v x : NNReal) : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _) hx_lt1_real
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v x ^ n * v'' y ≤ 1 := by
    by_cases hy0 : v'' y = 0
    · exact ⟨0, by simp [hy0]⟩
    · have hy_pos : (0 : ℝ) < (v'' y : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy0)
      have hinv_pos : (0 : ℝ) < ((v'' y : ℝ))⁻¹ := inv_pos.mpr hy_pos
      have hev := (tendsto_order.mp htend_x).2 ((v'' y : ℝ))⁻¹ hinv_pos
      obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp hev
      refine ⟨n, ?_⟩
      have hreal : ((v x : NNReal) : ℝ) ^ n * (v'' y : ℝ) ≤ 1 := by
        have := (hn n le_rfl).le
        calc ((v x : NNReal) : ℝ) ^ n * (v'' y : ℝ)
            ≤ ((v'' y : ℝ))⁻¹ * (v'' y : ℝ) := by gcongr
          _ = 1 := inv_mul_cancel₀ hy_pos.ne'
      exact_mod_cast hreal
  let y₀ : K'' := algebraMap K K'' (x ^ n) * y
  have hy₀_le : v'' y₀ ≤ 1 := by
    rw [map_mul, hext, map_pow]
    exact hn
  let z₀ : K := Algebra.trace K K'' y₀
  have hz₀_ne : z₀ ≠ 0 := by
    change Algebra.trace K K'' (algebraMap K K'' (x ^ n) * y) ≠ 0
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero n hx0) hy
  have hz₀_pos : (0 : ℝ) < (v z₀ : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hz₀_ne))
  -- Pick `k : ℕ` so large that `v(x)^(p^k) ≤ v(z₀)`.
  have hev_z := (tendsto_order.mp htend_x).2 (v z₀ : ℝ) hz₀_pos
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hev_z
  have hpk_ge : k ≤ p ^ k := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have hxk_le : v x ^ (p ^ k) ≤ v z₀ := by
    have h1 : ((v x : NNReal) : ℝ) ^ (p ^ k) ≤ ((v x : NNReal) : ℝ) ^ k :=
      pow_le_pow_of_le_one (NNReal.coe_nonneg _) hx_lt1_real.le hpk_ge
    have h2 : ((v x : NNReal) : ℝ) ^ k < (v z₀ : ℝ) := hk k le_rfl
    exact_mod_cast h1.trans h2.le
  -- Let `y_k = y₀^{1/p^k} ∈ K''` via the inverse iterated Frobenius automorphism.
  let yk : K'' := (iterateFrobeniusEquiv K'' p k).symm y₀
  have hyk_pow : yk ^ (p ^ k) = y₀ := by
    have h1 := (iterateFrobeniusEquiv K'' p k).apply_symm_apply y₀
    rw [iterateFrobeniusEquiv_def] at h1
    exact h1
  have hyk_le : v'' yk ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hpow_gt : (1 : NNReal) < v'' yk ^ (p ^ k) :=
      one_lt_pow₀ hgt (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
    rw [← map_pow, hyk_pow] at hpow_gt
    exact not_lt_of_ge hy₀_le hpow_gt
  let zk : K := Algebra.trace K K'' yk
  have hzk_pow : zk ^ (p ^ k) = z₀ := by
    change (Algebra.trace K K'' yk) ^ (p ^ k) = Algebra.trace K K'' y₀
    rw [← trace_pow_char_pow (p := p), hyk_pow]
  have hzk_ne : zk ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero)] at hzk_pow
    exact hz₀_ne hzk_pow.symm
  have hvx_le_vzk : v x ≤ v zk := by
    by_contra hlt
    push Not at hlt
    have hpow_lt : v zk ^ (p ^ k) < v x ^ (p ^ k) :=
      pow_lt_pow_left₀ hlt zero_le (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
    rw [← map_pow, hzk_pow] at hpow_lt
    exact not_lt_of_ge hxk_le hpow_lt
  -- Set `θ = (x * zk⁻¹) • yk ∈ 𝒪_{K''}`, giving `Tr(θ) = x`.
  let c : K := x * zk⁻¹
  have hc_le : v c ≤ 1 := by
    rw [map_mul, map_inv₀]
    exact mul_inv_le_one_of_le₀ hvx_le_vzk zero_le
  refine ⟨algebraMap K K'' c * yk, ?_, ?_⟩
  · rw [map_mul, hext]
    calc v c * v'' yk ≤ 1 * 1 := mul_le_mul' hc_le hyk_le
      _ = 1 := one_mul 1
  · rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    show x * zk⁻¹ * zk = x
    rw [mul_assoc, inv_mul_cancel₀ hzk_ne, mul_one]

/-- Helper: construct a `Valuation K NNReal` from any ultrametric `NormedField K`. -/
def nnNormValuation (K : Type*) [NormedField K] [IsUltrametricDist K] : Valuation K NNReal where
  toFun x := ‖x‖₊
  map_zero' := nnNorm_zero
  map_one' := nnNorm_one
  map_mul' := nnNorm_mul
  map_add_le_max' x y := IsUltrametricDist.isNonarchimedean_nnNorm x y

/-- **Lemma 5.5 (`lem:almostpurity`, Normed-Field form)**:
For EVERY finite extension `K'' / K` of a perfect ultrametric normed field `K` of char `p`
with `algebraMap K K''` isometric, `Tr_{K''/K}(𝒪_{K''}) ⊇ 𝔪_K`. -/
theorem almost_purity_normed {K K'' : Type*} [NormedField K] [CharP K p] [PerfectField K]
    [IsUltrametricDist K] [NormedField K''] [Algebra K K''] [FiniteDimensional K K'']
    [IsUltrametricDist K''] (hiso : ∀ x : K, ‖algebraMap K K'' x‖ = ‖x‖)
    {x : K} (hx : ‖x‖ < 1) :
    ∃ θ : K'', ‖θ‖ ≤ 1 ∧ Algebra.trace K K'' θ = x := by
  have hext : ∀ y : K, nnNormValuation K'' (algebraMap K K'' y) = nnNormValuation K y := fun y => by
    ext
    exact hiso y
  have hx' : nnNormValuation K x < 1 := by
    change ‖x‖₊ < 1
    exact_mod_cast hx
  obtain ⟨θ, hθ_le, hθ_tr⟩ := almost_purity_valuation (p := p)
    (nnNormValuation K) (nnNormValuation K'') hext hx'
  exact ⟨θ, by exact_mod_cast hθ_le, hθ_tr⟩

/-- **Corollary of Lemma 5.5**: Given any `ε > 0` and an element `x ∈ K` with `0 < v(x) < ε`
(i.e. `exp (-ε) < ‖x‖ < 1`), there exists `θ ∈ 𝒪_{K''}` with `0 < v(Tr θ) < ε`. -/
theorem almost_purity_small_trace {K K'' : Type*} [NormedField K] [CharP K p] [PerfectField K]
    [IsUltrametricDist K] [NormedField K''] [Algebra K K''] [FiniteDimensional K K'']
    [IsUltrametricDist K''] (hiso : ∀ x : K, ‖algebraMap K K'' x‖ = ‖x‖)
    {ε : ℝ} (_hε : 0 < ε)
    (hdense : ∃ x : K, x ≠ 0 ∧ 0 < addVal x ∧ addVal x < ε) :
    ∃ θ : K'', ‖θ‖ ≤ 1 ∧ Algebra.trace K K'' θ ≠ 0 ∧
      0 < addVal (Algebra.trace K K'' θ) ∧ addVal (Algebra.trace K K'' θ) < ε := by
  obtain ⟨x, hx0, hx_pos, hx_lt⟩ := hdense
  have hxn : ‖x‖ < 1 := by
    rw [← Real.exp_zero, ← neg_zero]
    exact (norm_lt_exp_neg_iff hx0 0).mpr hx_pos
  obtain ⟨θ, hθ_le, hθ_tr⟩ := almost_purity_normed (p := p) hiso hxn
  exact ⟨θ, hθ_le, by rw [hθ_tr]; exact hx0, by rw [hθ_tr]; exact hx_pos, by rw [hθ_tr]; exact hx_lt⟩

end AlmostPurity

/-! ## Section 5.2: Lemma 5.2 (`lem:Psi`) — Exact Artin–Schreier Kernel Characterization -/

section LemmaPsi

variable {p : ℕ} [Fact p.Prime]

/-- Predicate for `q ∈ ℤ[1/p] ⊆ ℚ`. -/
def IsZInvP (p : ℕ) (q : ℚ) : Prop :=
  ∃ (m : ℤ) (a : ℕ), q = (m : ℚ) / (p : ℚ) ^ a

theorem isZInvP_zero (p : ℕ) : IsZInvP p 0 := ⟨0, 0, by simp⟩
theorem isZInvP_intCast (p : ℕ) (m : ℤ) : IsZInvP p (m : ℚ) := ⟨m, 0, by simp⟩

omit [Fact p.Prime] in
theorem isZInvP_mul_pow_p {q : ℚ} (hq : IsZInvP p q) (k : ℕ) :
    IsZInvP p (q * (p : ℚ) ^ k) := by
  obtain ⟨m, a, rfl⟩ := hq
  refine ⟨m * (p : ℤ) ^ k, a, ?_⟩
  push_cast
  ring

omit [Fact p.Prime] in
theorem isZInvP_div_p {q : ℚ} (hq : IsZInvP p q) :
    IsZInvP p (q / (p : ℚ)) := by
  obtain ⟨m, a, rfl⟩ := hq
  refine ⟨m, a + 1, ?_⟩
  rw [pow_succ, div_div]

omit [Fact p.Prime] in
theorem isZInvP_neg_nat_mul_zpow (n : ℕ) (j : ℤ) :
    IsZInvP p (-(n : ℚ) * (p : ℚ) ^ j) := by
  cases j with
  | ofNat k =>
    refine ⟨-(n : ℤ) * (p : ℤ) ^ k, 0, ?_⟩
    simp
  | negSucc k =>
    refine ⟨-(n : ℤ), k + 1, ?_⟩
    simp [zpow_negSucc, div_eq_mul_inv]

/-- Any subset of `ℚ` that is finite below every rational bound is partially well-ordered. -/
theorem isPWO_of_finite_below {S : Set ℚ} (hfin : ∀ B : ℚ, {q ∈ S | q ≤ B}.Finite) : S.IsPWO := by
  rw [Set.isPWO_iff_isWF]
  change WellFounded (fun x y : S => x.1 < y.1)
  rw [WellFounded.wellFounded_iff_has_min]
  intro U hU
  obtain ⟨b, hb⟩ := hU
  have hV_fin : (U ∩ {x : S | x.1 ≤ b.1}).Finite := by
    refine ((hfin b.1).preimage (Subtype.val_injective.injOn)).subset ?_
    rintro x ⟨_, hxle⟩
    exact ⟨x.2, hxle⟩
  have hne : (U ∩ {x : S | x.1 ≤ b.1}).Nonempty := ⟨b, hb, show b.1 ≤ b.1 from le_rfl⟩
  let F : Finset S := hV_fin.toFinset
  have hFne : F.Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨x, hV_fin.mem_toFinset.mpr hx⟩
  let m : S := F.min' hFne
  have hm_mem : m ∈ U ∩ {x : S | x.1 ≤ b.1} := hV_fin.mem_toFinset.mp (Finset.min'_mem F hFne)
  refine ⟨m, hm_mem.1, fun y hy hlt => ?_⟩
  have hy_le_b : y.1 ≤ b.1 := le_trans (le_of_lt hlt) hm_mem.2
  have hyF : y ∈ F := hV_fin.mem_toFinset.mpr ⟨hy, hy_le_b⟩
  exact not_lt_of_ge (Finset.min'_le F y hyF) hlt

/-- Every strictly negative element of `ℤ[1/p]` has a unique representation `-n * p^j`
with `n : ℕ`, `0 < n`, `¬ p ∣ n`, and `j : ℤ`. -/
theorem exists_unique_neg_zinvp {q : ℚ} (hq : IsZInvP p q) (hneg : q < 0) :
    ∃ (n : ℕ) (j : ℤ), 0 < n ∧ ¬ p ∣ n ∧ q = -(n : ℚ) * (p : ℚ) ^ j := by
  obtain ⟨m, a, rfl⟩ := hq
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpa_pos : (0 : ℚ) < (p : ℚ) ^ a := pow_pos hp_pos a
  have hm_neg : (m : ℚ) < 0 := by
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (div_nonneg hge hpa_pos.le) hneg
  have hm_int_neg : m < 0 := by exact_mod_cast hm_neg
  let M : ℕ := (-m).toNat
  have hM_pos : 0 < M := by omega
  have hM_cast : (M : ℤ) = -m := Int.toNat_of_nonneg (by omega)
  let b : ℕ := M.factorization p
  let n : ℕ := M / p ^ b
  have hpb_dvd : p ^ b ∣ M := Nat.ordProj_dvd M p
  have hM_eq : n * p ^ b = M := Nat.div_mul_cancel hpb_dvd
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 => by
    rw [hn0, zero_mul] at hM_eq
    omega
  have hn_ndvd : ¬ p ∣ n := Nat.not_dvd_ordCompl (Fact.out : p.Prime) hM_pos.ne'
  refine ⟨n, (b : ℤ) - (a : ℤ), hn_pos, hn_ndvd, ?_⟩
  have hm_eq : (m : ℚ) = -(M : ℚ) := by
    have : (m : ℚ) = -((M : ℤ) : ℚ) := by rw [hM_cast]; push_cast; ring
    simpa using this
  have hM_q : (M : ℚ) = (n : ℚ) * (p : ℚ) ^ b := by exact_mod_cast hM_eq.symm
  rw [hm_eq, hM_q, zpow_sub₀ hp_pos.ne', zpow_natCast, zpow_natCast]
  ring

theorem neg_zinvp_unique {n₁ n₂ : ℕ} {j₁ j₂ : ℤ}
    (_hn₁ : 0 < n₁) (hnd₁ : ¬ p ∣ n₁) (_hn₂ : 0 < n₂) (hnd₂ : ¬ p ∣ n₂)
    (heq : -(n₁ : ℚ) * (p : ℚ) ^ j₁ = -(n₂ : ℚ) * (p : ℚ) ^ j₂) :
    n₁ = n₂ ∧ j₁ = j₂ := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
  have h1 : (n₁ : ℚ) * (p : ℚ) ^ j₁ = (n₂ : ℚ) * (p : ℚ) ^ j₂ := by linarith
  have hge_case : ∀ {a b : ℕ} {x y : ℤ}, ¬ p ∣ b → x ≥ y →
      (a : ℚ) * (p : ℚ) ^ x = (b : ℚ) * (p : ℚ) ^ y → a = b ∧ x = y := by
    intro a b x y hndb hxy heq'
    let d : ℕ := (x - y).toNat
    have hd : (d : ℤ) = x - y := Int.toNat_of_nonneg (by omega)
    have hpow_eq : (p : ℚ) ^ x = (p : ℚ) ^ y * (p : ℚ) ^ d := by
      rw [← zpow_natCast, hd, ← zpow_add₀ hp_ne]
      congr 1; omega
    rw [hpow_eq] at heq'
    have hmul : (a : ℚ) * (p : ℚ) ^ d = (b : ℚ) := by
      have hy_ne : (p : ℚ) ^ y ≠ 0 := zpow_ne_zero y hp_ne
      apply mul_right_cancel₀ hy_ne
      linarith
    have hnat : a * p ^ d = b := by exact_mod_cast hmul
    have hd0 : d = 0 := by
      by_contra hdne
      have : p ∣ b := by
        rw [← hnat]
        exact dvd_mul_of_dvd_right (dvd_pow_self p hdne) a
      exact hndb this
    have hxy_eq : x = y := by omega
    rw [hd0, pow_zero, mul_one] at hnat
    exact ⟨hnat, hxy_eq⟩
  rcases le_total j₂ j₁ with hle | hle
  · exact hge_case hnd₂ hle h1
  · obtain ⟨h2, h3⟩ := hge_case hnd₁ hle h1.symm
    exact ⟨h2.symm, h3.symm⟩

/-- The completion `K'' = \widehat{\mathbb{F}_q((s))^{1/p^\infty}}` inside `HahnSeries ℚ k`:
series supported on `ℤ[1/p]` whose support is finite below every rational bound `B`. -/
def IsPerfSeries (p : ℕ) {k : Type*} [Field k] (x : HahnSeries ℚ k) : Prop :=
  (∀ q ∈ x.support, IsZInvP p q) ∧ (∀ B : ℚ, {q ∈ x.support | q ≤ B}.Finite)

theorem isPerfSeries_zero (p : ℕ) {k : Type*} [Field k] : IsPerfSeries p (0 : HahnSeries ℚ k) :=
  ⟨fun _ h => by simp at h, fun _ => by simp⟩

omit [Fact p.Prime] in
theorem isPerfSeries_add {k : Type*} [Field k] {x y : HahnSeries ℚ k}
    (hx : IsPerfSeries p x) (hy : IsPerfSeries p y) : IsPerfSeries p (x + y) := by
  refine ⟨fun q hq => ?_, fun B => ?_⟩
  · have hmem : q ∈ x.support ∪ y.support := HahnSeries.support_add_subset x y hq
    rcases hmem with h1 | h2
    · exact hx.1 q h1
    · exact hy.1 q h2
  · refine ((hx.2 B).union (hy.2 B)).subset fun q hq => ?_
    rcases HahnSeries.support_add_subset x y hq.1 with h1 | h2
    · exact Or.inl ⟨h1, hq.2⟩
    · exact Or.inr ⟨h2, hq.2⟩

omit [Fact p.Prime] in
theorem isPerfSeries_single {k : Type*} [Field k] {q : ℚ} (hq : IsZInvP p q) (c : k) :
    IsPerfSeries p (HahnSeries.single q c) := by
  refine ⟨fun r hr => ?_, fun B => ?_⟩
  · have hrq : r = q := by
      have := HahnSeries.support_single_subset hr
      simpa using this
    rwa [hrq]
  · exact (Set.finite_singleton q).subset fun r hr => HahnSeries.support_single_subset hr.1

omit [Fact p.Prime] in
/-- Characteristic `p` on `HahnSeries ℚ k` for any field `k` of characteristic `p`. -/
theorem hahnSeries_charP {k : Type*} [Field k] [CharP k p] : CharP (HahnSeries ℚ k) p := by
  have hinj : Function.Injective (HahnSeries.C : k →+* HahnSeries ℚ k) := by
    intro a b hab
    have h0 := congrArg (fun f : HahnSeries ℚ k => f.coeff 0) hab
    simpa [HahnSeries.C_apply] using h0
  exact charP_of_injective_ringHom hinj p

/-- **Frobenius coefficient formula on `HahnSeries ℚ k`** (any field `k` of char `p`):
`(f ^ p).coeff q = (f.coeff (q / p)) ^ p`. -/
theorem hahn_coeff_pow_prime {k : Type*} [Field k] [CharP k p] (f : HahnSeries ℚ k) (q : ℚ) :
    (f ^ p).coeff q = (f.coeff (q / (p : ℚ))) ^ p := by
  have : CharP (HahnSeries ℚ k) p := hahnSeries_charP (p := p)
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let q0 : ℚ := q / (p : ℚ)
  let f_lt : HahnSeries ℚ k :=
    { coeff := fun x => if x < q0 then f.coeff x else 0
      isPWO_support' := f.isPWO_support.mono fun x hx => by
        simp only [Function.mem_support] at hx
        split_ifs at hx with h
        · exact (HahnSeries.mem_support f x).mpr hx
        · exact (hx rfl).elim }
  let f_gt : HahnSeries ℚ k :=
    { coeff := fun x => if q0 < x then f.coeff x else 0
      isPWO_support' := f.isPWO_support.mono fun x hx => by
        simp only [Function.mem_support] at hx
        split_ifs at hx with h
        · exact (HahnSeries.mem_support f x).mpr hx
        · exact (hx rfl).elim }
  have hsplit : f = f_lt + HahnSeries.single q0 (f.coeff q0) + f_gt := by
    ext x
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_single]
    have hlt_c : f_lt.coeff x = if x < q0 then f.coeff x else 0 := rfl
    have hgt_c : f_gt.coeff x = if q0 < x then f.coeff x else 0 := rfl
    rw [hlt_c, hgt_c]
    rcases lt_trichotomy x q0 with hlt | rfl | hgt
    · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
    · simp
    · simp [hgt, hgt.ne', not_lt.mpr hgt.le]
  have hpow_lt : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ (f_lt ^ n).support, x < (n : ℚ) * q0 := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · intro x hx
        rw [pow_one, HahnSeries.mem_support] at hx
        change (if x < q0 then f.coeff x else 0) ≠ 0 at hx
        split_ifs at hx with h
        · simpa using h
        · exact (hx rfl).elim
      · intro x hx
        rw [pow_succ, HahnSeries.mem_support, HahnSeries.coeff_mul] at hx
        obtain ⟨y, hy, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        rw [Finset.mem_antidiagonal] at hy
        have h1 : y.1 < (m : ℚ) * q0 := ih (Nat.pos_of_ne_zero hm) y.1 hy.1
        have h2 : y.2 < q0 := by
          have hy2 := (HahnSeries.mem_support f_lt y.2).mp hy.2.1
          change (if y.2 < q0 then f.coeff y.2 else 0) ≠ 0 at hy2
          split_ifs at hy2 with h
          · exact h
          · exact (hy2 rfl).elim
        rw [← hy.2.2]; push_cast; linarith
  have hpow_gt : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ (f_gt ^ n).support, (n : ℚ) * q0 < x := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · intro x hx
        rw [pow_one, HahnSeries.mem_support] at hx
        change (if q0 < x then f.coeff x else 0) ≠ 0 at hx
        split_ifs at hx with h
        · simpa using h
        · exact (hx rfl).elim
      · intro x hx
        rw [pow_succ, HahnSeries.mem_support, HahnSeries.coeff_mul] at hx
        obtain ⟨y, hy, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        rw [Finset.mem_antidiagonal] at hy
        have h1 : (m : ℚ) * q0 < y.1 := ih (Nat.pos_of_ne_zero hm) y.1 hy.1
        have h2 : q0 < y.2 := by
          have hy2 := (HahnSeries.mem_support f_gt y.2).mp hy.2.1
          change (if q0 < y.2 then f.coeff y.2 else 0) ≠ 0 at hy2
          split_ifs at hy2 with h
          · exact h
          · exact (hy2 rfl).elim
        rw [← hy.2.2]; push_cast; linarith
  have hlt0 : (f_lt ^ p).coeff q = 0 := by
    by_contra hne
    have hlt := hpow_lt p (Fact.out : p.Prime).one_le q ((HahnSeries.mem_support _ _).mpr hne)
    have hmul : (p : ℚ) * q0 = q := mul_div_cancel₀ q hp_pos.ne'
    linarith
  have hgt0 : (f_gt ^ p).coeff q = 0 := by
    by_contra hne
    have hgt := hpow_gt p (Fact.out : p.Prime).one_le q ((HahnSeries.mem_support _ _).mpr hne)
    have hmul : (p : ℚ) * q0 = q := mul_div_cancel₀ q hp_pos.ne'
    linarith
  have hsingle_pow : (HahnSeries.single q0 (f.coeff q0)) ^ p =
      HahnSeries.single q ((f.coeff q0) ^ p) := by
    have hmul_pow : ∀ n : ℕ, (HahnSeries.single q0 (f.coeff q0)) ^ n =
        HahnSeries.single ((n : ℚ) * q0) ((f.coeff q0) ^ n) := by
      intro n
      induction n with
      | zero => simp [HahnSeries.single_zero_one]
      | succ m ih =>
        rw [pow_succ, ih, HahnSeries.single_mul_single, pow_succ]
        congr 1; push_cast; ring
    rw [hmul_pow p, mul_div_cancel₀ q hp_pos.ne']
  conv_lhs => rw [hsplit]
  rw [add_pow_char, add_pow_char, HahnSeries.coeff_add, HahnSeries.coeff_add,
    hlt0, hgt0, zero_add, add_zero, hsingle_pow, HahnSeries.coeff_single_same]

/-- Integer powers of Frobenius `c ↦ c^(p^m)` (`m : ℤ`) on a finite field `k` of char `p`. -/
def frobZPow (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Finite k] [CharP k p] (m : ℤ) :
    k ≃+* k :=
  haveI : ExpChar k p := ExpChar.prime (Fact.out : p.Prime)
  haveI : PerfectField k := PerfectField.ofFinite
  haveI : PerfectRing k p := PerfectField.toPerfectRing p
  match m with
  | Int.ofNat n => iterateFrobeniusEquiv k p n
  | Int.negSucc n => (iterateFrobeniusEquiv k p (n + 1)).symm

theorem frobZPow_zero {k : Type*} [Field k] [Finite k] [CharP k p] (c : k) :
    frobZPow p k 0 c = c := by
  change iterateFrobeniusEquiv k p 0 c = c
  simp

theorem frobZPow_one {k : Type*} [Field k] [Finite k] [CharP k p] (c : k) :
    frobZPow p k 1 c = c ^ p := by
  change iterateFrobeniusEquiv k p 1 c = c ^ p
  rw [iterateFrobeniusEquiv_def, pow_one]

theorem frobZPow_add {k : Type*} [Field k] [Finite k] [CharP k p] (m n : ℤ) (c : k) :
    frobZPow p k (m + n) c = frobZPow p k m (frobZPow p k n c) := by
  have : ExpChar k p := ExpChar.prime (Fact.out : p.Prime)
  have : PerfectField k := PerfectField.ofFinite
  have : PerfectRing k p := PerfectField.toPerfectRing p
  have hstep : ∀ (r : ℤ) (x : k), frobZPow p k (r + 1) x = (frobZPow p k r x) ^ p := by
    intro r x
    cases r with
    | ofNat a =>
      change iterateFrobeniusEquiv k p (a + 1) x = (iterateFrobeniusEquiv k p a x) ^ p
      simp only [iterateFrobeniusEquiv_def, pow_succ, pow_mul]
    | negSucc a =>
      cases a with
      | zero =>
        show frobZPow p k 0 x = ((iterateFrobeniusEquiv k p 1).symm x) ^ p
        rw [frobZPow_zero]
        have := (iterateFrobeniusEquiv k p 1).apply_symm_apply x
        rw [iterateFrobeniusEquiv_def, pow_one] at this
        exact this.symm
      | succ b =>
        show (iterateFrobeniusEquiv k p (b + 1)).symm x =
          ((iterateFrobeniusEquiv k p (b + 2)).symm x) ^ p
        apply (iterateFrobeniusEquiv k p (b + 1)).injective
        rw [RingEquiv.apply_symm_apply]
        have h1 : iterateFrobeniusEquiv k p (b + 1) (((iterateFrobeniusEquiv k p (b + 2)).symm x) ^ p)
            = iterateFrobeniusEquiv k p (b + 2) ((iterateFrobeniusEquiv k p (b + 2)).symm x) := by
          simp only [iterateFrobeniusEquiv_def, ← pow_mul, ← pow_succ']
        rw [h1, RingEquiv.apply_symm_apply]
  induction m using Int.induction_on with
  | zero => simp [frobZPow_zero]
  | succ a ih =>
    have hadd : (↑a + 1 : ℤ) + n = (↑a + n) + 1 := by ring
    rw [hadd, hstep, ih, hstep]
  | pred a ih =>
    have hadd : (-(↑a) - 1 : ℤ) + n = (-(↑a) + n) - 1 := by ring
    apply (frobZPow p k 1).injective
    rw [frobZPow_one, frobZPow_one]
    have hL : (frobZPow p k (-(↑a) + n - 1) c) ^ p = frobZPow p k (-(↑a) + n) c := by
      rw [← hstep]; ring_nf
    have hR : (frobZPow p k (-(↑a) - 1) (frobZPow p k n c)) ^ p =
        frobZPow p k (-(↑a)) (frobZPow p k n c) := by
      rw [← hstep]; ring_nf
    rw [hadd, hL, hR, ih]

theorem frobZPow_sub_one_pow {k : Type*} [Field k] [Finite k] [CharP k p] (j : ℤ) (c : k) :
    frobZPow p k (-j) (c ^ p) = frobZPow p k (-(j - 1)) c := by
  have h1 : -(j - 1) = -j + 1 := by ring
  rw [h1, frobZPow_add, frobZPow_one]

/-- The constant-term Artin–Schreier invariant `Ψ_0(x) = Tr_{𝔽_q/𝔽_p}(c_0(x))`. -/
def Psi0 {k : Type*} [Field k] [Algebra (ZMod p) k] (x : HahnSeries ℚ k) : ZMod p :=
  Algebra.trace (ZMod p) k (x.coeff 0)

/-- The `n`-th polar Artin–Schreier invariant (`n ≥ 1`, `p ∤ n`):
`Ψ_n(x) = ∑_{j ∈ ℤ} c_{-n p^j}(x)^{p^{-j}}`. -/
def PsiN (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [Finite k] [CharP k p]
    (x : HahnSeries ℚ k) (n : ℕ) : k :=
  ∑ᶠ j : ℤ, frobZPow p k (-j) (x.coeff (-(n : ℚ) * (p : ℚ) ^ j))

/-- For a finite field `k` of char `p`, `c ∈ ℘(k) ↔ Tr_{k/𝔽_p}(c) = 0` (unconditional finite-field
additive Hilbert 90 via rank-nullity!). -/
theorem finiteField_mem_wp_iff_trace_eq_zero {k : Type*} [Field k] [Finite k] [CharP k p]
    [Algebra (ZMod p) k] (c : k) :
    InWP p c ↔ Algebra.trace (ZMod p) k c = 0 := by
  classical
  have : FiniteDimensional (ZMod p) k := Module.Finite.of_finite
  have : PerfectField (ZMod p) := PerfectField.ofFinite
  have : Algebra.IsAlgebraic (ZMod p) k := Algebra.IsAlgebraic.of_finite (ZMod p) k
  have : Algebra.IsSeparable (ZMod p) k := inferInstance
  let wpMap : k →ₗ[ZMod p] k :=
    { toFun := fun y => wp p y
      map_add' := wp_add
      map_smul' := fun a y => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        exact wp_zmod_mul a y }
  have hle : LinearMap.range wpMap ≤ LinearMap.ker (Algebra.trace (ZMod p) k) := by
    rintro _ ⟨y, rfl⟩
    change Algebra.trace (ZMod p) k (y ^ p - y) = 0
    rw [map_sub, trace_pow_char (p := p), ZMod.pow_card, sub_self]
  constructor
  · rintro ⟨y, rfl⟩
    exact hle ⟨y, rfl⟩
  · intro htr
    have hker_wp_eq : LinearMap.ker wpMap = LinearMap.range (Algebra.linearMap (ZMod p) k) := by
      ext y
      simp only [LinearMap.mem_ker, LinearMap.mem_range, wpMap, LinearMap.coe_mk, AddHom.coe_mk,
        Algebra.linearMap_apply]
      constructor
      · intro hy
        have hroot : (Polynomial.X ^ p - Polynomial.X : Polynomial k).IsRoot y := by
          simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
          exact hy
        let S : Finset k := Finset.univ.image (algebraMap (ZMod p) k)
        have hS_card : S.card = p := by
          rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) k).injective,
            Finset.card_univ, ZMod.card]
        have hpoly_ne : (Polynomial.X ^ p - Polynomial.X : Polynomial k) ≠ 0 := by
          intro h0
          have hc := congrArg (fun P : Polynomial k => P.coeff p) h0
          have h1p : (1 : ℕ) ≠ p := (Fact.out : p.Prime).one_lt.ne
          simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_X,
            h1p, sub_zero, Polynomial.coeff_zero] at hc
          exact one_ne_zero hc
        have hdeg : (Polynomial.X ^ p - Polynomial.X : Polynomial k).natDegree ≤ p := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · simp
          · simpa using (Fact.out : p.Prime).one_le
        have hS_sub : ∀ a ∈ S, a ∈ (Polynomial.X ^ p - Polynomial.X : Polynomial k).roots := by
          intro a ha
          rw [Polynomial.mem_roots hpoly_ne]
          rcases Finset.mem_image.mp ha with ⟨z, _, rfl⟩
          simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            ← map_pow, ZMod.pow_card, sub_self]
        have hy_mem : y ∈ S := by
          by_contra hyS
          have hsub : (insert y S).val ≤ (Polynomial.X ^ p - Polynomial.X : Polynomial k).roots := by
            rw [Multiset.le_iff_subset (Finset.nodup _)]
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzS
            · exact (Polynomial.mem_roots hpoly_ne).mpr hroot
            · exact hS_sub z hzS
          have hcard_le := Multiset.card_le_card hsub
          rw [Finset.card_val, Finset.card_insert_of_notMem hyS, hS_card] at hcard_le
          have hroots_le := Polynomial.card_roots' (Polynomial.X ^ p - Polynomial.X : Polynomial k)
          omega
        rcases Finset.mem_image.mp hy_mem with ⟨z, _, rfl⟩
        exact ⟨z, rfl⟩
      · rintro ⟨z, rfl⟩
        simp only [wp, ← map_pow, ZMod.pow_card, sub_self]
    have hrank_ker_wp : Module.finrank (ZMod p) (LinearMap.ker wpMap) = 1 := by
      rw [hker_wp_eq]
      have hinj : Function.Injective (Algebra.linearMap (ZMod p) k) :=
        (algebraMap (ZMod p) k).injective
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self]
    have htr_surj : Function.Surjective (Algebra.trace (ZMod p) k) := by
      have hsep : Algebra.IsSeparable (ZMod p) k := inferInstance
      have htr_ne : Algebra.trace (ZMod p) k ≠ 0 :=
        ((traceForm_nondegenerate_tfae (ZMod p) k).out 1 2).mp hsep
      obtain ⟨y, hy⟩ : ∃ y : k, Algebra.trace (ZMod p) k y ≠ 0 := by
        by_contra hall
        push Not at hall
        apply htr_ne
        ext z
        exact hall z
      intro z
      refine ⟨(z * (Algebra.trace (ZMod p) k y)⁻¹) • y, ?_⟩
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy, mul_one]
    have hrank_range_tr : Module.finrank (ZMod p) (LinearMap.range (Algebra.trace (ZMod p) k)) = 1 := by
      rw [LinearMap.range_eq_top.mpr htr_surj, finrank_top, Module.finrank_self]
    have hr1 := LinearMap.finrank_range_add_finrank_ker wpMap
    have hr2 := LinearMap.finrank_range_add_finrank_ker (Algebra.trace (ZMod p) k)
    have heq_rank : Module.finrank (ZMod p) (LinearMap.range wpMap) =
        Module.finrank (ZMod p) (LinearMap.ker (Algebra.trace (ZMod p) k)) := by
      omega
    have heq_sub : LinearMap.range wpMap = LinearMap.ker (Algebra.trace (ZMod p) k) :=
      Submodule.eq_of_le_of_finrank_eq hle heq_rank
    have hc_mem : c ∈ LinearMap.range wpMap := by
      rw [heq_sub]
      exact htr
    rcases hc_mem with ⟨y, hy⟩
    exact ⟨y, hy⟩

/-- Support finiteness helper for `PsiN`: for `x` with `IsPerfSeries p x` and `n > 0`,
only finitely many `j : ℤ` have `x.coeff (-n * p^j) ≠ 0`. -/
theorem finite_support_psiN_terms {k : Type*} [Field k] [Finite k] [CharP k p]
    {x : HahnSeries ℚ k} (hx : IsPerfSeries p x) {n : ℕ} (hn : 0 < n) :
    (Function.support (fun j : ℤ => frobZPow p k (-j) (x.coeff (-(n : ℚ) * (p : ℚ) ^ j)))).Finite := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  let f : ℤ → ℚ := fun j => -(n : ℚ) * (p : ℚ) ^ j
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    have hpow : (p : ℚ) ^ j₁ = (p : ℚ) ^ j₂ := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr hn_pos.ne')
      exact h
    exact zpow_right_injective₀ hp_pos hp_gt1.ne' hpow
  refine ((hx.2 0).preimage hf_inj.injOn).subset ?_
  intro j hj
  simp only [Function.mem_support] at hj
  have hc_ne : x.coeff (f j) ≠ 0 := by
    intro h0
    apply hj
    change frobZPow p k (-j) (x.coeff (f j)) = 0
    rw [h0, map_zero]
  have hlt0 : f j ≤ 0 := by
    have : (0 : ℚ) < (p : ℚ) ^ j := zpow_pos hp_pos j
    dsimp only [f]
    nlinarith
  exact ⟨(HahnSeries.mem_support x _).mpr hc_ne, hlt0⟩

/-- **Lemma 5.2 (`lem:Psi`)**: On `ℤ[1/p]`-supported Laurent series over a finite field `k = 𝔽_q`
with finite support below every bound,
`x ∈ ℘(K'') ↔ Ψ_0(x) = 0 ∧ ∀ n ≥ 1, ¬ p ∣ n → Ψ_n(x) = 0`. -/
theorem mem_wp_perfSeries_iff_Psi {k : Type*} [Field k] [Finite k] [CharP k p]
    [Algebra (ZMod p) k] {x : HahnSeries ℚ k} (hx : IsPerfSeries p x) :
    (∃ z : HahnSeries ℚ k, IsPerfSeries p z ∧ wp p z = x) ↔
      Psi0 (p := p) x = 0 ∧ ∀ n : ℕ, 0 < n → ¬ p ∣ n → PsiN p x n = 0 := by
  classical
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, ?_⟩
    · unfold Psi0
      rw [wp, HahnSeries.coeff_sub, hahn_coeff_pow_prime (p := p), zero_div]
      exact (finiteField_mem_wp_iff_trace_eq_zero (p := p) _).mp ⟨z.coeff 0, rfl⟩
    · intro n hn _
      unfold PsiN
      let g : ℤ → k := fun j => frobZPow p k (-j) (z.coeff (-(n : ℚ) * (p : ℚ) ^ j))
      have hg_fin : (Function.support g).Finite := finite_support_psiN_terms (p := p) hz hn
      have hterm : ∀ j : ℤ,
          frobZPow p k (-j) ((wp p z).coeff (-(n : ℚ) * (p : ℚ) ^ j)) = g (j - 1) - g j := by
        intro j
        rw [wp, HahnSeries.coeff_sub, hahn_coeff_pow_prime (p := p), map_sub]
        have hdiv : -(n : ℚ) * (p : ℚ) ^ j / (p : ℚ) = -(n : ℚ) * (p : ℚ) ^ (j - 1) := by
          rw [zpow_sub_one₀ hp_ne]; ring
        rw [hdiv, frobZPow_sub_one_pow (p := p)]
      simp_rw [hterm]
      have hsub1_inj : Function.Injective (fun j : ℤ => j - 1) := fun _ _ h => sub_left_inj.mp h
      have hshift_fin : (Function.support (fun j : ℤ => g (j - 1))).Finite :=
        (hg_fin.preimage hsub1_inj.injOn).subset fun j hj => hj
      rw [finsum_sub_distrib hshift_fin hg_fin]
      have hshift_eq : (∑ᶠ j : ℤ, g (j - 1)) = ∑ᶠ j : ℤ, g j :=
        finsum_comp_equiv (Equiv.subRight (1 : ℤ))
      rw [hshift_eq, sub_self]
  · rintro ⟨hPsi0, hPsiN⟩
    -- 1. Constant part `z_0 ∈ k` with `z_0^p - z_0 = x.coeff 0`.
    obtain ⟨z0, hz0⟩ := (finiteField_mem_wp_iff_trace_eq_zero (p := p) (x.coeff 0)).mpr hPsi0
    let z_zero : HahnSeries ℚ k := HahnSeries.single 0 z0
    -- 2. Positive part `z_pos`: `z_pos.coeff q = - ∑ᶠ m : ℕ, (x_pos.coeff (q / p^m))^(p^m)`.
    let x_pos_c : ℚ → k := fun q => if 0 < q then x.coeff q else 0
    have hpos_lower : ∃ δ : ℚ, 0 < δ ∧ ∀ q : ℚ, x_pos_c q ≠ 0 → δ ≤ q := by
      let S₁ : Finset ℚ := ((hx.2 1).subset fun q hq => hq).toFinset.filter (fun q => 0 < q)
      by_cases hne : S₁.Nonempty
      · let δ := S₁.min' hne
        have hδ_mem := Finset.min'_mem S₁ hne
        simp only [S₁, Finset.mem_filter, Set.Finite.mem_toFinset] at hδ_mem
        refine ⟨δ, hδ_mem.2, fun q hq => ?_⟩
        have hq_pos : 0 < q := by by_contra hle; simp [x_pos_c, hle] at hq
        have hq_supp : q ∈ x.support := by
          rw [HahnSeries.mem_support]; simpa [x_pos_c, hq_pos] using hq
        by_cases hq1 : q ≤ 1
        · exact Finset.min'_le S₁ q (by
            simp only [S₁, Finset.mem_filter, Set.Finite.mem_toFinset]
            exact ⟨⟨hq_supp, hq1⟩, hq_pos⟩)
        · push Not at hq1
          exact hδ_mem.1.2.trans hq1.le
      · refine ⟨1, zero_lt_one, fun q hq => ?_⟩
        have hq_pos : 0 < q := by by_contra hle; simp [x_pos_c, hle] at hq
        have hq_supp : q ∈ x.support := by
          rw [HahnSeries.mem_support]; simpa [x_pos_c, hq_pos] using hq
        by_contra hlt
        push Not at hlt
        apply hne
        refine ⟨q, ?_⟩
        simp only [S₁, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨⟨hq_supp, hlt.le⟩, hq_pos⟩
    obtain ⟨δ, hδ_pos, hδ_le⟩ := hpos_lower
    have hzpos_term_fin : ∀ q : ℚ,
        (Function.support (fun m : ℕ => (x_pos_c (q / (p : ℚ) ^ m)) ^ (p ^ m))).Finite := by
      intro q
      by_cases hq_pos : 0 < q
      · obtain ⟨N, hN⟩ := exists_nat_gt (q / δ)
        refine (Set.finite_lt_nat N).subset fun m hm => ?_
        simp only [Function.mem_support] at hm
        have hc_ne : x_pos_c (q / (p : ℚ) ^ m) ≠ 0 := fun h0 =>
          hm (by rw [h0, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)])
        have hle := hδ_le _ hc_ne
        have hpm_le : (p : ℚ) ^ m ≤ q / δ := by
          rw [le_div_iff₀ hδ_pos]
          have := (le_div_iff₀ (pow_pos hp_pos m)).mp hle
          linarith
        have hm_le_pm : (m : ℚ) ≤ (p : ℚ) ^ m := by
          exact_mod_cast (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
        have : (m : ℚ) < (N : ℚ) := lt_of_le_of_lt (hm_le_pm.trans hpm_le) hN
        exact_mod_cast this
      · refine Set.finite_empty.subset fun m hm => ?_
        simp only [Function.mem_support] at hm
        have hdiv_le : q / (p : ℚ) ^ m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hq_pos)
          (pow_nonneg hp_pos.le m)
        have h0 : x_pos_c (q / (p : ℚ) ^ m) = 0 := by simp [x_pos_c, not_lt.mpr hdiv_le]
        exact hm (by rw [h0, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)])
    let zpos_c : ℚ → k := fun q => - ∑ᶠ m : ℕ, (x_pos_c (q / (p : ℚ) ^ m)) ^ (p ^ m)
    have hzpos_supp_below : ∀ B : ℚ, {q : ℚ | zpos_c q ≠ 0 ∧ q ≤ B}.Finite := by
      intro B
      by_cases hB : B ≤ 0
      · refine Set.finite_empty.subset fun q ⟨hq_ne, hq_le⟩ => ?_
        have hq0 : q ≤ 0 := hq_le.trans hB
        have hz0' : zpos_c q = 0 := by
          have hall0 : ∀ m : ℕ, (x_pos_c (q / (p : ℚ) ^ m)) ^ (p ^ m) = 0 := fun m => by
            have hdiv : q / (p : ℚ) ^ m ≤ 0 := div_nonpos_of_nonpos_of_nonneg hq0 (pow_nonneg hp_pos.le m)
            simp [x_pos_c, not_lt.mpr hdiv, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)]
          dsimp only [zpos_c]
          simp [hall0]
        exact hq_ne hz0'
      · push Not at hB
        obtain ⟨N, hN⟩ := exists_nat_gt (B / δ)
        let S_r : Set ℚ := {r ∈ x.support | r ≤ B}
        have hSr_fin : S_r.Finite := hx.2 B
        have hprod_fin : (S_r ×ˢ (Set.Iio N)).Finite := hSr_fin.prod (Set.finite_lt_nat N)
        refine (hprod_fin.image (fun pair : ℚ × ℕ => pair.1 * (p : ℚ) ^ pair.2)).subset ?_
        rintro q ⟨hq_ne, hq_le⟩
        have hsum_ne : (∑ᶠ m : ℕ, (x_pos_c (q / (p : ℚ) ^ m)) ^ (p ^ m)) ≠ 0 :=
          neg_ne_zero.mp hq_ne
        have ⟨m, hm_ne⟩ : ∃ m : ℕ, (x_pos_c (q / (p : ℚ) ^ m)) ^ (p ^ m) ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hsum_ne
          simp [hall]
        have hc_ne : x_pos_c (q / (p : ℚ) ^ m) ≠ 0 := fun h0 =>
          hm_ne (by rw [h0, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)])
        let r : ℚ := q / (p : ℚ) ^ m
        have hr_ge : δ ≤ r := hδ_le r hc_ne
        have hr_pos : 0 < r := hδ_pos.trans_le hr_ge
        have hr_supp : r ∈ x.support := by
          rw [HahnSeries.mem_support]
          have h1 : x_pos_c r ≠ 0 := hc_ne
          dsimp only [x_pos_c] at h1
          rwa [ite_eq_left_iff.mpr (fun h => (h hr_pos).elim)] at h1
        have hpm_ge1 : (1 : ℚ) ≤ (p : ℚ) ^ m := one_le_pow₀ hp_gt1.le
        have hr_le : r ≤ B := by
          have : r ≤ r * (p : ℚ) ^ m := le_mul_of_one_le_right hr_pos.le hpm_ge1
          have hrp : r * (p : ℚ) ^ m = q := div_mul_cancel₀ q (pow_ne_zero m hp_ne)
          linarith
        have hm_lt : m < N := by
          have hrp : r * (p : ℚ) ^ m = q := div_mul_cancel₀ q (pow_ne_zero m hp_ne)
          have hpm_le : (p : ℚ) ^ m ≤ B / δ := by
            rw [le_div_iff₀ hδ_pos]
            nlinarith
          have hm_le_pm : (m : ℚ) ≤ (p : ℚ) ^ m := by
            exact_mod_cast (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
          have : (m : ℚ) < (N : ℚ) := lt_of_le_of_lt (hm_le_pm.trans hpm_le) hN
          exact_mod_cast this
        refine ⟨(r, m), ⟨⟨hr_supp, hr_le⟩, hm_lt⟩, ?_⟩
        exact div_mul_cancel₀ q (pow_ne_zero m hp_ne)
    have hzpos_pwo : (Function.support zpos_c).IsPWO :=
      isPWO_of_finite_below (fun B => hzpos_supp_below B)
    let z_pos : HahnSeries ℚ k :=
      { coeff := zpos_c
        isPWO_support' := hzpos_pwo }
    have hzpos_perf : IsPerfSeries p z_pos := by
      refine ⟨fun q hq => ?_, fun B => hzpos_supp_below B⟩
      rw [HahnSeries.mem_support] at hq
      have hsum_ne : (∑ᶠ m : ℕ, (x_pos_c (q / (p : ℚ) ^ m)) ^ (p ^ m)) ≠ 0 := neg_ne_zero.mp hq
      have ⟨m, hm_ne⟩ : ∃ m : ℕ, (x_pos_c (q / (p : ℚ) ^ m)) ^ (p ^ m) ≠ 0 := by
        by_contra hall; push Not at hall; apply hsum_ne; simp [hall]
      have hc_ne : x_pos_c (q / (p : ℚ) ^ m) ≠ 0 := fun h0 =>
        hm_ne (by rw [h0, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)])
      have hr_pos : 0 < q / (p : ℚ) ^ m := by
        by_contra hle; simp [x_pos_c, hle] at hc_ne
      have hr_supp : q / (p : ℚ) ^ m ∈ x.support := by
        rw [HahnSeries.mem_support]
        dsimp only [x_pos_c] at hc_ne
        rwa [ite_eq_left_iff.mpr (fun h => (h hr_pos).elim)] at hc_ne
      have := isZInvP_mul_pow_p (p := p) (hx.1 _ hr_supp) m
      rwa [div_mul_cancel₀ q (pow_ne_zero m hp_ne)] at this
    have hzpos_wp : ∀ q : ℚ, (wp p z_pos).coeff q = x_pos_c q := by
      intro q
      rw [wp, HahnSeries.coeff_sub, hahn_coeff_pow_prime (p := p)]
      change (zpos_c (q / (p : ℚ))) ^ p - zpos_c q = x_pos_c q
      have hpow_sum : (zpos_c (q / (p : ℚ))) ^ p =
          - ∑ᶠ m : ℕ, (x_pos_c (q / (p : ℚ) ^ (m + 1))) ^ (p ^ (m + 1)) := by
        let F : k →+ k := (frobZPow p k 1).toAddMonoidHom
        have hF : ∀ c : k, F c = c ^ p := frobZPow_one (p := p)
        rw [← hF]
        dsimp only [zpos_c]
        rw [map_neg, map_finsum F (hzpos_term_fin (q / (p : ℚ)))]
        congr 1
        refine finsum_congr fun m => ?_
        rw [hF, ← pow_mul, ← pow_succ, div_div, ← pow_succ']
      rw [hpow_sum]
      dsimp only [zpos_c]
      let g : ℕ → k := fun m => (x_pos_c (q / (p : ℚ) ^ m)) ^ (p ^ m)
      have hg_fin : (Function.support g).Finite := hzpos_term_fin q
      have hsplit_nat : (∑ᶠ m : ℕ, g m) = g 0 + ∑ᶠ m : ℕ, g (m + 1) := by
        obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ m ∈ hg_fin.toFinset, m < N + 1 :=
          ⟨hg_fin.toFinset.sup id + 1, fun m hm =>
            Nat.lt_succ_of_le ((Finset.le_sup (f := id) hm).trans (Nat.le_succ _))⟩
        have h1 : (∑ᶠ m : ℕ, g m) = ∑ m ∈ Finset.range (N + 1), g m := by
          rw [finsum_eq_sum_of_support_subset g (s := Finset.range (N + 1))]
          intro m hm
          rw [Finset.coe_range, Set.mem_Iio]
          exact hN m (hg_fin.mem_toFinset.mpr hm)
        have h2 : (∑ᶠ m : ℕ, g (m + 1)) = ∑ m ∈ Finset.range N, g (m + 1) := by
          rw [finsum_eq_sum_of_support_subset (fun m => g (m + 1)) (s := Finset.range N)]
          intro m hm
          rw [Finset.coe_range, Set.mem_Iio]
          have hlt := hN (m + 1) (hg_fin.mem_toFinset.mpr hm)
          omega
        rw [h1, h2, Finset.sum_range_succ', add_comm]
      have hg0 : g 0 = x_pos_c q := by simp [g]
      have hres : -(∑ᶠ m : ℕ, g (m + 1)) - -(∑ᶠ m : ℕ, g m) = x_pos_c q := by
        rw [hsplit_nat, hg0]
        ring
      exact hres
    -- 3. Negative part `z_neg` using closed-form Frobenius sum!
    let gFun : ℕ → ℤ → k := fun n j => frobZPow p k (-j) (x.coeff (-(n : ℚ) * (p : ℚ) ^ j))
    let zneg_c : ℚ → k := fun q =>
      if h : IsZInvP p q ∧ q < 0 then
        let n := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose
        let m := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose_spec.choose
        frobZPow p k m (∑ᶠ j : ℤ, if m < j then gFun n j else 0)
      else 0
    have hzneg_at : ∀ (n : ℕ) (m : ℤ), 0 < n → ¬ p ∣ n →
        zneg_c (-(n : ℚ) * (p : ℚ) ^ m) =
          frobZPow p k m (∑ᶠ j : ℤ, if m < j then gFun n j else 0) := by
      intro n m hn hnd
      have hq_z : IsZInvP p (-(n : ℚ) * (p : ℚ) ^ m) := isZInvP_neg_nat_mul_zpow (p := p) n m
      have hq_neg : -(n : ℚ) * (p : ℚ) ^ m < 0 := by
        have h1 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
        have h2 : (0 : ℚ) < (p : ℚ) ^ m := zpow_pos hp_pos m
        nlinarith
      dsimp only [zneg_c]
      split_ifs with h
      · have hspec := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose_spec.choose_spec
        obtain ⟨hn_eq, hm_eq⟩ := neg_zinvp_unique (p := p) hspec.1 hspec.2.1 hn hnd hspec.2.2.symm
        have hfn : ∀ (n₁ n₂ : ℕ) (m₁ m₂ : ℤ), n₁ = n₂ → m₁ = m₂ →
            frobZPow p k m₁ (∑ᶠ j : ℤ, if m₁ < j then gFun n₁ j else 0) =
              frobZPow p k m₂ (∑ᶠ j : ℤ, if m₂ < j then gFun n₂ j else 0) := by
          rintro _ _ _ _ rfl rfl; rfl
        exact hfn _ _ _ _ hn_eq hm_eq
      · exact (h ⟨hq_z, hq_neg⟩).elim
    have hzneg_supp_fin : (Function.support zneg_c).Finite := by
      let Sneg : Finset ℚ := ((hx.2 0).subset fun q hq => hq).toFinset.filter (fun q => q < 0)
      by_cases hSempty : Sneg = ∅
      · refine Set.finite_empty.subset fun q hq => ?_
        simp only [Function.mem_support] at hq
        dsimp only [zneg_c] at hq
        split_ifs at hq with h
        · set n := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose
          set m := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose_spec.choose
          have hspec := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose_spec.choose_spec
          have hsum_ne : (∑ᶠ j : ℤ, if m < j then gFun n j else 0) ≠ 0 := by
            intro h0; apply hq; rw [h0, map_zero]
          have ⟨j, hj_ne⟩ : ∃ j : ℤ, (if m < j then gFun n j else 0) ≠ 0 := by
            by_contra hall; push Not at hall; apply hsum_ne; simp [hall]
          split_ifs at hj_ne with hmj
          · have hc_ne : x.coeff (-(n : ℚ) * (p : ℚ) ^ j) ≠ 0 := by
              intro h0; apply hj_ne; dsimp only [gFun]; rw [h0, map_zero]
            have hlt0 : -(n : ℚ) * (p : ℚ) ^ j < 0 := by
              have h1 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hspec.1
              have h2 : (0 : ℚ) < (p : ℚ) ^ j := zpow_pos hp_pos j
              nlinarith
            have hmem : -(n : ℚ) * (p : ℚ) ^ j ∈ Sneg := by
              simp only [Sneg, Finset.mem_filter, Set.Finite.mem_toFinset]
              exact ⟨⟨(HahnSeries.mem_support x _).mpr hc_ne, hlt0.le⟩, hlt0⟩
            rw [hSempty] at hmem
            exact (Finset.notMem_empty _ hmem).elim
          · exact hj_ne rfl
        · exact hq rfl
      · have hSne : Sneg.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
        let getN : ℚ → ℕ := fun r =>
          if h : IsZInvP p r ∧ r < 0 then (exists_unique_neg_zinvp (p := p) h.1 h.2).choose else 0
        let getJ : ℚ → ℤ := fun r =>
          if h : IsZInvP p r ∧ r < 0 then
            (exists_unique_neg_zinvp (p := p) h.1 h.2).choose_spec.choose
          else 0
        let Nset : Finset ℕ := Sneg.image getN
        let Jset : Finset ℤ := Sneg.image getJ
        have hJne : Jset.Nonempty := hSne.image getJ
        let jmin : ℤ := Jset.min' hJne
        let jmax : ℤ := Jset.max' hJne
        let Box : Finset ℚ :=
          (Nset ×ˢ Finset.Ico jmin jmax).image (fun pair : ℕ × ℤ => -(pair.1 : ℚ) * (p : ℚ) ^ pair.2)
        refine Box.finite_toSet.subset fun q hq => ?_
        simp only [Function.mem_support] at hq
        dsimp only [zneg_c] at hq
        split_ifs at hq with h
        · set n := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose
          set m := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose_spec.choose
          have hspec := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose_spec.choose_spec
          have hsum_ne : (∑ᶠ j : ℤ, if m < j then gFun n j else 0) ≠ 0 := by
            intro h0; apply hq; rw [h0, map_zero]
          have ⟨j, hj_ne⟩ : ∃ j : ℤ, (if m < j then gFun n j else 0) ≠ 0 := by
            by_contra hall; push Not at hall; apply hsum_ne; simp [hall]
          have hmj : m < j := by by_contra hle; simp [hle] at hj_ne
          have hgj_ne : gFun n j ≠ 0 := by simpa [hmj] using hj_ne
          have hc_ne : x.coeff (-(n : ℚ) * (p : ℚ) ^ j) ≠ 0 := by
            intro h0; apply hgj_ne; dsimp only [gFun]; rw [h0, map_zero]
          let r : ℚ := -(n : ℚ) * (p : ℚ) ^ j
          have hr_lt0 : r < 0 := by
            have h1 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hspec.1
            have h2 : (0 : ℚ) < (p : ℚ) ^ j := zpow_pos hp_pos j
            dsimp only [r]; nlinarith
          have hr_mem : r ∈ Sneg := by
            simp only [Sneg, Finset.mem_filter, Set.Finite.mem_toFinset]
            exact ⟨⟨(HahnSeries.mem_support x _).mpr hc_ne, hr_lt0.le⟩, hr_lt0⟩
          have hr_z : IsZInvP p r := isZInvP_neg_nat_mul_zpow (p := p) n j
          have hgetN_r : getN r = n := by
            dsimp only [getN]
            split_ifs with hr
            · have hs := (exists_unique_neg_zinvp (p := p) hr.1 hr.2).choose_spec.choose_spec
              exact (neg_zinvp_unique (p := p) hs.1 hs.2.1 hspec.1 hspec.2.1 hs.2.2.symm).1
            · exact (hr ⟨hr_z, hr_lt0⟩).elim
          have hgetJ_r : getJ r = j := by
            dsimp only [getJ]
            split_ifs with hr
            · have hs := (exists_unique_neg_zinvp (p := p) hr.1 hr.2).choose_spec.choose_spec
              exact (neg_zinvp_unique (p := p) hs.1 hs.2.1 hspec.1 hspec.2.1 hs.2.2.symm).2
            · exact (hr ⟨hr_z, hr_lt0⟩).elim
          have hn_mem : n ∈ Nset := by
            rw [← hgetN_r]; exact Finset.mem_image_of_mem getN hr_mem
          have hj_le_max : j ≤ jmax :=
            Finset.le_max' Jset j (by rw [← hgetJ_r]; exact Finset.mem_image_of_mem getJ hr_mem)
          have hm_lt_max : m < jmax := lt_of_lt_of_le hmj hj_le_max
          have hm_ge_min : jmin ≤ m := by
            by_contra hlt_min
            push Not at hlt_min
            have hall_gt : ∀ j' : ℤ, (if m < j' then gFun n j' else 0) = gFun n j' := by
              intro j'
              by_cases hj'0 : gFun n j' = 0
              · simp [hj'0]
              · have hc' : x.coeff (-(n : ℚ) * (p : ℚ) ^ j') ≠ 0 := by
                  intro h0; apply hj'0; dsimp only [gFun]; rw [h0, map_zero]
                let r' : ℚ := -(n : ℚ) * (p : ℚ) ^ j'
                have hr'_lt0 : r' < 0 := by
                  have h1 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hspec.1
                  have h2 : (0 : ℚ) < (p : ℚ) ^ j' := zpow_pos hp_pos j'
                  dsimp only [r']; nlinarith
                have hr'_mem : r' ∈ Sneg := by
                  simp only [Sneg, Finset.mem_filter, Set.Finite.mem_toFinset]
                  exact ⟨⟨(HahnSeries.mem_support x _).mpr hc', hr'_lt0.le⟩, hr'_lt0⟩
                have hr'_z : IsZInvP p r' := isZInvP_neg_nat_mul_zpow (p := p) n j'
                have hgetJ_r' : getJ r' = j' := by
                  dsimp only [getJ]
                  split_ifs with hr'
                  · have hs := (exists_unique_neg_zinvp (p := p) hr'.1 hr'.2).choose_spec.choose_spec
                    exact (neg_zinvp_unique (p := p) hs.1 hs.2.1 hspec.1 hspec.2.1 hs.2.2.symm).2
                  · exact (hr' ⟨hr'_z, hr'_lt0⟩).elim
                have hj'_ge : jmin ≤ j' :=
                  Finset.min'_le Jset j' (by rw [← hgetJ_r']; exact Finset.mem_image_of_mem getJ hr'_mem)
                have hmj' : m < j' := lt_of_lt_of_le hlt_min hj'_ge
                simp [hmj']
            have hsum0 : (∑ᶠ j' : ℤ, if m < j' then gFun n j' else 0) = PsiN p x n :=
              finsum_congr hall_gt
            rw [hsum0, hPsiN n hspec.1 hspec.2.1] at hsum_ne
            exact hsum_ne rfl
          simp only [Finset.mem_coe, Box, Finset.mem_image, Finset.mem_product, Finset.mem_Ico]
          exact ⟨(n, m), ⟨hn_mem, hm_ge_min, hm_lt_max⟩, hspec.2.2.symm⟩
        · exact (hq rfl).elim
    let z_neg : HahnSeries ℚ k :=
      { coeff := zneg_c
        isPWO_support' := hzneg_supp_fin.isPWO }
    have hzneg_perf : IsPerfSeries p z_neg := by
      refine ⟨fun q hq => ?_, fun B => hzneg_supp_fin.subset (fun q h => h.1)⟩
      rw [HahnSeries.mem_support] at hq
      change zneg_c q ≠ 0 at hq
      dsimp only [zneg_c] at hq
      split_ifs at hq with h
      · exact h.1
      · exact (hq rfl).elim
    have hzneg_wp : ∀ q : ℚ, (wp p z_neg).coeff q = if q < 0 then x.coeff q else 0 := by
      intro q
      rw [wp, HahnSeries.coeff_sub, hahn_coeff_pow_prime (p := p)]
      change (zneg_c (q / (p : ℚ))) ^ p - zneg_c q = if q < 0 then x.coeff q else 0
      by_cases hq_neg : q < 0
      · rw [ite_eq_left_iff.mpr (fun h => (h hq_neg).elim)]
        by_cases hq_z : IsZInvP p q
        · obtain ⟨n, m, hn, hnd, rfl⟩ := exists_unique_neg_zinvp (p := p) hq_z hq_neg
          have hdiv : -(n : ℚ) * (p : ℚ) ^ m / (p : ℚ) = -(n : ℚ) * (p : ℚ) ^ (m - 1) := by
            rw [zpow_sub_one₀ hp_ne]; ring
          rw [hdiv, hzneg_at n (m - 1) hn hnd, hzneg_at n m hn hnd]
          rw [← frobZPow_one (p := p), ← frobZPow_add (p := p)]
          have h1m : (1 : ℤ) + (m - 1) = m := by ring
          rw [h1m, ← map_sub]
          have hg_fin : (Function.support (gFun n)).Finite := finite_support_psiN_terms (p := p) hx hn
          have hf1 : (Function.support (fun j : ℤ => if m - 1 < j then gFun n j else 0)).Finite :=
            hg_fin.subset fun j hj => by
              simp only [Function.mem_support] at hj ⊢
              intro h0; apply hj; simp [h0]
          have hf2 : (Function.support (fun j : ℤ => if m < j then gFun n j else 0)).Finite :=
            hg_fin.subset fun j hj => by
              simp only [Function.mem_support] at hj ⊢
              intro h0; apply hj; simp [h0]
          rw [← finsum_sub_distrib hf1 hf2]
          have hdiff : (fun j : ℤ => (if m - 1 < j then gFun n j else 0) -
              (if m < j then gFun n j else 0)) = fun j : ℤ => if j = m then gFun n m else 0 := by
            ext j
            by_cases hjm : j = m
            · subst hjm; simp
            · have hiff : (m - 1 < j) ↔ (m < j) := by omega
              by_cases hlt : m < j
              · simp [hlt, hiff.mpr hlt, hjm]
              · simp [hlt, mt hiff.mp hlt, hjm]
          rw [hdiff, finsum_eq_single (fun j : ℤ => if j = m then gFun n m else 0) m
            (fun j hj => ite_eq_right_iff.mpr (fun h => (hj h).elim)),
            ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
          dsimp only [gFun]
          rw [← frobZPow_add (p := p), add_neg_cancel, frobZPow_zero (p := p)]
        · have hx0 : x.coeff q = 0 := by
            by_contra hne
            exact hq_z (hx.1 q ((HahnSeries.mem_support x q).mpr hne))
          have hqp_nz : ¬ IsZInvP p (q / (p : ℚ)) := by
            intro hqp
            have := isZInvP_mul_pow_p (p := p) hqp 1
            rw [pow_one, div_mul_cancel₀ q hp_ne] at this
            exact hq_z this
          have h1 : zneg_c (q / (p : ℚ)) = 0 := by
            dsimp only [zneg_c]; split_ifs with h; exact (hqp_nz h.1).elim; rfl
          have h2 : zneg_c q = 0 := by
            dsimp only [zneg_c]; split_ifs with h; exact (hq_z h.1).elim; rfl
          rw [h1, h2, hx0, zero_pow (Fact.out : p.Prime).ne_zero, sub_zero]
      · rw [ite_eq_right_iff.mpr (fun h => (hq_neg h).elim)]
        have hqp_nn : ¬ (q / (p : ℚ) < 0) := by
          push Not at hq_neg ⊢
          exact div_nonneg hq_neg hp_pos.le
        have h1 : zneg_c (q / (p : ℚ)) = 0 := by
          dsimp only [zneg_c]; split_ifs with h; exact (hqp_nn h.2).elim; rfl
        have h2 : zneg_c q = 0 := by
          dsimp only [zneg_c]; split_ifs with h; exact (hq_neg h.2).elim; rfl
        rw [h1, h2, zero_pow (Fact.out : p.Prime).ne_zero, sub_zero]
    have : CharP (HahnSeries ℚ k) p := hahnSeries_charP (p := p)
    refine ⟨z_neg + z_zero + z_pos,
      isPerfSeries_add (isPerfSeries_add hzneg_perf (isPerfSeries_single (isZInvP_zero p) z0)) hzpos_perf, ?_⟩
    rw [wp_add, wp_add]
    ext q
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hzneg_wp q, hzpos_wp q]
    have hzz_wp : (wp p z_zero).coeff q = if q = 0 then x.coeff 0 else 0 := by
      rw [wp, HahnSeries.coeff_sub, hahn_coeff_pow_prime (p := p)]
      dsimp only [z_zero]
      rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
      by_cases hq0 : q = 0
      · subst hq0
        simp only [zero_div, ↓reduceIte]
        exact hz0
      · have hqp0 : q / (p : ℚ) ≠ 0 := div_ne_zero hq0 hp_ne
        simp [hq0, hqp0, zero_pow (Fact.out : p.Prime).ne_zero]
    rw [hzz_wp]
    rcases lt_trichotomy q 0 with hlt | rfl | hgt
    · simp [hlt, hlt.ne, x_pos_c, not_lt.mpr hlt.le]
    · simp [x_pos_c]
    · simp [hgt, hgt.ne', x_pos_c, not_lt.mpr hgt.le]

/-- **Corollary of Lemma 5.2 (used in Lemma 5.3, `paper.tex` line 607)**:
`L_0 ∩ ℘(K'') = ℘(L_0)`: if `x` has integer support (`x ∈ 𝔽_q((s))`) and lies in `℘(K'')`,
then there is `z` with integer support (`z ∈ 𝔽_q((s))`) and `℘(z) = x`. -/
theorem mem_wp_intLaurent_of_mem_wp_perfSeries {k : Type*} [Field k] [Finite k] [CharP k p]
    [Algebra (ZMod p) k] {x : HahnSeries ℚ k}
    (hx_int : ∀ q ∈ x.support, ∃ m : ℤ, q = (m : ℚ))
    (hx_fin : ∀ B : ℚ, {q ∈ x.support | q ≤ B}.Finite)
    (hx_wp : ∃ z : HahnSeries ℚ k, IsPerfSeries p z ∧ wp p z = x) :
    ∃ z : HahnSeries ℚ k, (∀ q ∈ z.support, ∃ m : ℤ, q = (m : ℚ)) ∧
      IsPerfSeries p z ∧ wp p z = x := by
  classical
  have hx_perf : IsPerfSeries p x :=
    ⟨fun q hq => let ⟨m, hm⟩ := hx_int q hq; hm ▸ isZInvP_intCast p m, hx_fin⟩
  obtain ⟨hPsi0, hPsiN⟩ := (mem_wp_perfSeries_iff_Psi (p := p) hx_perf).mp hx_wp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
  obtain ⟨z0, hz0⟩ := (finiteField_mem_wp_iff_trace_eq_zero (p := p) (x.coeff 0)).mpr hPsi0
  let z_zero : HahnSeries ℚ k := HahnSeries.single 0 z0
  let x_pos_c : ℚ → k := fun q => if 0 < q then x.coeff q else 0
  have hpos_ge1 : ∀ q : ℚ, x_pos_c q ≠ 0 → (1 : ℚ) ≤ q := by
    intro q hq
    have hq_pos : 0 < q := by by_contra hle; simp [x_pos_c, hle] at hq
    have hq_supp : q ∈ x.support := by
      rw [HahnSeries.mem_support]; dsimp only [x_pos_c] at hq
      rwa [ite_eq_left_iff.mpr (fun h => (h hq_pos).elim)] at hq
    obtain ⟨m, rfl⟩ := hx_int q hq_supp
    have hm_pos : (0 : ℤ) < m := by exact_mod_cast hq_pos
    exact_mod_cast hm_pos
  have hzpos_term_fin : ∀ q : ℚ,
      (Function.support (fun m : ℕ => (x_pos_c (q / (p : ℚ) ^ m)) ^ (p ^ m))).Finite := by
    intro q
    by_cases hq_pos : 0 < q
    · obtain ⟨N, hN⟩ := exists_nat_gt q
      refine (Set.finite_lt_nat N).subset fun m hm => ?_
      simp only [Function.mem_support] at hm
      have hc_ne : x_pos_c (q / (p : ℚ) ^ m) ≠ 0 := fun h0 =>
        hm (by rw [h0, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)])
      have h1 := hpos_ge1 _ hc_ne
      have hpm_le : (p : ℚ) ^ m ≤ q := by
        have := (le_div_iff₀ (pow_pos hp_pos m)).mp h1
        linarith
      have hm_le : (m : ℚ) ≤ (p : ℚ) ^ m := by
        exact_mod_cast (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
      exact_mod_cast (lt_of_le_of_lt (hm_le.trans hpm_le) hN)
    · refine Set.finite_empty.subset fun m hm => ?_
      simp only [Function.mem_support] at hm
      have hdiv : q / (p : ℚ) ^ m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hq_pos)
        (pow_nonneg hp_pos.le m)
      have h0 : x_pos_c (q / (p : ℚ) ^ m) = 0 := by simp [x_pos_c, not_lt.mpr hdiv]
      exact hm (by rw [h0, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)])
  let zpos_c : ℚ → k := fun q => - ∑ᶠ m : ℕ, (x_pos_c (q / (p : ℚ) ^ m)) ^ (p ^ m)
  have hzpos_int : ∀ q : ℚ, zpos_c q ≠ 0 → ∃ d : ℤ, 0 < d ∧ q = (d : ℚ) := by
    intro q hq
    have hsum_ne : (∑ᶠ m : ℕ, (x_pos_c (q / (p : ℚ) ^ m)) ^ (p ^ m)) ≠ 0 := neg_ne_zero.mp hq
    have ⟨m, hm_ne⟩ : ∃ m : ℕ, (x_pos_c (q / (p : ℚ) ^ m)) ^ (p ^ m) ≠ 0 := by
      by_contra hall; push Not at hall; apply hsum_ne; simp [hall]
    have hc_ne : x_pos_c (q / (p : ℚ) ^ m) ≠ 0 := fun h0 =>
      hm_ne (by rw [h0, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)])
    have hr_pos : 0 < q / (p : ℚ) ^ m := by by_contra hle; simp [x_pos_c, hle] at hc_ne
    have hr_supp : q / (p : ℚ) ^ m ∈ x.support := by
      rw [HahnSeries.mem_support]; dsimp only [x_pos_c] at hc_ne
      rwa [ite_eq_left_iff.mpr (fun h => (h hr_pos).elim)] at hc_ne
    obtain ⟨d0, hd0⟩ := hx_int _ hr_supp
    have hd0_pos : 0 < d0 := by
      have : (0 : ℚ) < (d0 : ℚ) := hd0 ▸ hr_pos
      exact_mod_cast this
    refine ⟨d0 * (p : ℤ) ^ m, mul_pos hd0_pos (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m), ?_⟩
    have hq_eq : q = (q / (p : ℚ) ^ m) * (p : ℚ) ^ m := (div_mul_cancel₀ q (pow_ne_zero m hp_ne)).symm
    rw [hq_eq, hd0]; push_cast; ring
  have hzpos_fin_below : ∀ B : ℚ, {q : ℚ | zpos_c q ≠ 0 ∧ q ≤ B}.Finite := by
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt B
    refine ((Set.finite_lt_nat N).image (fun n : ℕ => (n : ℚ))).subset fun q ⟨hq_ne, hq_le⟩ => ?_
    obtain ⟨d, hd_pos, rfl⟩ := hzpos_int q hq_ne
    refine ⟨d.toNat, ?_, ?_⟩
    · have h1 : (d.toNat : ℚ) = (d : ℚ) := by
        have h2 : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd_pos.le
        exact_mod_cast h2
      have : (d.toNat : ℚ) < (N : ℚ) := lt_of_le_of_lt (h1 ▸ hq_le) hN
      exact_mod_cast this
    · dsimp only
      have h2 : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd_pos.le
      exact_mod_cast h2
  have hzpos_pwo : (Function.support zpos_c).IsPWO :=
    isPWO_of_finite_below (fun B => hzpos_fin_below B)
  let z_pos : HahnSeries ℚ k := { coeff := zpos_c, isPWO_support' := hzpos_pwo }
  have hzpos_wp : ∀ q : ℚ, (wp p z_pos).coeff q = x_pos_c q := by
    intro q
    rw [wp, HahnSeries.coeff_sub, hahn_coeff_pow_prime (p := p)]
    change (zpos_c (q / (p : ℚ))) ^ p - zpos_c q = x_pos_c q
    have hpow_sum : (zpos_c (q / (p : ℚ))) ^ p =
        - ∑ᶠ m : ℕ, (x_pos_c (q / (p : ℚ) ^ (m + 1))) ^ (p ^ (m + 1)) := by
      let F : k →+ k := (frobZPow p k 1).toAddMonoidHom
      have hF : ∀ c : k, F c = c ^ p := frobZPow_one (p := p)
      rw [← hF]
      dsimp only [zpos_c]
      rw [map_neg, map_finsum F (hzpos_term_fin (q / (p : ℚ)))]
      congr 1
      refine finsum_congr fun m => ?_
      rw [hF, ← pow_mul, ← pow_succ, div_div, ← pow_succ']
    rw [hpow_sum]
    dsimp only [zpos_c]
    let g : ℕ → k := fun m => (x_pos_c (q / (p : ℚ) ^ m)) ^ (p ^ m)
    have hg_fin : (Function.support g).Finite := hzpos_term_fin q
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ m ∈ hg_fin.toFinset, m < N + 1 :=
      ⟨hg_fin.toFinset.sup id + 1, fun m hm =>
        Nat.lt_succ_of_le ((Finset.le_sup (f := id) hm).trans (Nat.le_succ _))⟩
    have h1 : (∑ᶠ m : ℕ, g m) = ∑ m ∈ Finset.range (N + 1), g m := by
      rw [finsum_eq_sum_of_support_subset g (s := Finset.range (N + 1))]
      intro m hm; rw [Finset.coe_range, Set.mem_Iio]; exact hN m (hg_fin.mem_toFinset.mpr hm)
    have h2 : (∑ᶠ m : ℕ, g (m + 1)) = ∑ m ∈ Finset.range N, g (m + 1) := by
      rw [finsum_eq_sum_of_support_subset (fun m => g (m + 1)) (s := Finset.range N)]
      intro m hm; rw [Finset.coe_range, Set.mem_Iio]
      have := hN (m + 1) (hg_fin.mem_toFinset.mpr hm); omega
    have hsplit : (∑ᶠ m : ℕ, g m) = x_pos_c q + ∑ᶠ m : ℕ, g (m + 1) := by
      rw [h1, h2, Finset.sum_range_succ', add_comm]; simp [g]
    change -(∑ᶠ m : ℕ, g (m + 1)) - -(∑ᶠ m : ℕ, g m) = x_pos_c q
    rw [hsplit]; ring
  let gFun : ℕ → ℤ → k := fun n j => frobZPow p k (-j) (x.coeff (-(n : ℚ) * (p : ℚ) ^ j))
  have hj_nonneg : ∀ {n : ℕ} {j : ℤ}, 0 < n → ¬ p ∣ n → gFun n j ≠ 0 → 0 ≤ j := by
    intro n j _ hnd hgj
    have hc_ne : x.coeff (-(n : ℚ) * (p : ℚ) ^ j) ≠ 0 := by
      intro h0; apply hgj; dsimp only [gFun]; rw [h0, map_zero]
    obtain ⟨d, hd⟩ := hx_int _ ((HahnSeries.mem_support x _).mpr hc_ne)
    by_contra hlt
    push Not at hlt
    let a : ℕ := (-j).toNat
    have ha_pos : 0 < a := by omega
    have hj_eq : j = -(a : ℤ) := by omega
    rw [hj_eq, zpow_neg, zpow_natCast] at hd
    have hmul : -(n : ℚ) = (d : ℚ) * (p : ℚ) ^ a := by
      have hpa : (p : ℚ) ^ a ≠ 0 := pow_ne_zero a hp_ne
      calc -(n : ℚ) = -(n : ℚ) * ((p : ℚ) ^ a)⁻¹ * (p : ℚ) ^ a := by field_simp [hpa]
        _ = (d : ℚ) * (p : ℚ) ^ a := by rw [hd]
    have hint : -(n : ℤ) = d * (p : ℤ) ^ a := by exact_mod_cast hmul
    have hdvd_int : (p : ℤ) ∣ -(n : ℤ) := by
      rw [hint]
      exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) ha_pos.ne') d
    have hdvd_n : p ∣ n := Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvd_int)
    exact hnd hdvd_n
  let zneg_c : ℚ → k := fun q =>
    if h : IsZInvP p q ∧ q < 0 then
      let n := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose
      let m := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose_spec.choose
      frobZPow p k m (∑ᶠ j : ℤ, if m < j then gFun n j else 0)
    else 0
  have hzneg_at : ∀ (n : ℕ) (m : ℤ), 0 < n → ¬ p ∣ n →
      zneg_c (-(n : ℚ) * (p : ℚ) ^ m) =
        frobZPow p k m (∑ᶠ j : ℤ, if m < j then gFun n j else 0) := by
    intro n m hn hnd
    have hq_z : IsZInvP p (-(n : ℚ) * (p : ℚ) ^ m) := isZInvP_neg_nat_mul_zpow (p := p) n m
    have hq_neg : -(n : ℚ) * (p : ℚ) ^ m < 0 := by
      have h1 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
      have h2 : (0 : ℚ) < (p : ℚ) ^ m := zpow_pos hp_pos m
      nlinarith
    dsimp only [zneg_c]
    split_ifs with h
    · have hspec := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose_spec.choose_spec
      obtain ⟨hn_eq, hm_eq⟩ := neg_zinvp_unique (p := p) hspec.1 hspec.2.1 hn hnd hspec.2.2.symm
      have hfn : ∀ (n₁ n₂ : ℕ) (m₁ m₂ : ℤ), n₁ = n₂ → m₁ = m₂ →
          frobZPow p k m₁ (∑ᶠ j : ℤ, if m₁ < j then gFun n₁ j else 0) =
            frobZPow p k m₂ (∑ᶠ j : ℤ, if m₂ < j then gFun n₂ j else 0) := by
        rintro _ _ _ _ rfl rfl; rfl
      exact hfn _ _ _ _ hn_eq hm_eq
    · exact (h ⟨hq_z, hq_neg⟩).elim
  have hzneg_int : ∀ q : ℚ, zneg_c q ≠ 0 → ∃ d : ℤ, q = (d : ℚ) := by
    intro q hq
    dsimp only [zneg_c] at hq
    split_ifs at hq with h
    · set n := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose
      set m := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose_spec.choose
      have hspec := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose_spec.choose_spec
      have hsum_ne : (∑ᶠ j : ℤ, if m < j then gFun n j else 0) ≠ 0 := by
        intro h0; apply hq; rw [h0, map_zero]
      have hm_nn : 0 ≤ m := by
        by_contra hlt
        push Not at hlt
        have hall : ∀ j : ℤ, (if m < j then gFun n j else 0) = gFun n j := by
          intro j
          by_cases hgj : gFun n j = 0
          · simp [hgj]
          · have hj0 : 0 ≤ j := hj_nonneg hspec.1 hspec.2.1 hgj
            have : m < j := lt_of_lt_of_le hlt hj0
            simp [this]
        have heq : (∑ᶠ j : ℤ, if m < j then gFun n j else 0) = PsiN p x n := finsum_congr hall
        rw [heq, hPsiN n hspec.1 hspec.2.1] at hsum_ne
        exact hsum_ne rfl
      refine ⟨-(n : ℤ) * (p : ℤ) ^ m.toNat, ?_⟩
      have hq_eq : q = -(n : ℚ) * (p : ℚ) ^ m := hspec.2.2
      rw [hq_eq]
      have hm_eq : m = (m.toNat : ℤ) := (Int.toNat_of_nonneg hm_nn).symm
      conv_lhs => rw [hm_eq, zpow_natCast]
      push_cast; ring
    · exact (hq rfl).elim
  have hzneg_fin : (Function.support zneg_c).Finite := by
    let Sneg : Finset ℚ := (hx_fin 0).toFinset
    by_cases hSempty : Sneg = ∅
    · refine Set.finite_empty.subset fun q hq => ?_
      simp only [Function.mem_support] at hq
      dsimp only [zneg_c] at hq
      split_ifs at hq with h
      · set n := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose
        set m := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose_spec.choose
        have hspec := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose_spec.choose_spec
        have hsum_ne : (∑ᶠ j : ℤ, if m < j then gFun n j else 0) ≠ 0 := by
          intro h0; apply hq; rw [h0, map_zero]
        have ⟨j, hj_ne⟩ : ∃ j : ℤ, (if m < j then gFun n j else 0) ≠ 0 := by
          by_contra hall; push Not at hall; apply hsum_ne; simp [hall]
        split_ifs at hj_ne with hmj
        · have hc_ne : x.coeff (-(n : ℚ) * (p : ℚ) ^ j) ≠ 0 := by
            intro h0; apply hj_ne; dsimp only [gFun]; rw [h0, map_zero]
          have hlt0 : -(n : ℚ) * (p : ℚ) ^ j ≤ 0 := by
            have h1 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hspec.1
            have h2 : (0 : ℚ) < (p : ℚ) ^ j := zpow_pos hp_pos j
            nlinarith
          have hmem : -(n : ℚ) * (p : ℚ) ^ j ∈ Sneg :=
            (hx_fin 0).mem_toFinset.mpr ⟨(HahnSeries.mem_support x _).mpr hc_ne, hlt0⟩
          rw [hSempty] at hmem
          exact (Finset.notMem_empty _ hmem).elim
        · exact hj_ne rfl
      · exact hq rfl
    · have hSne : Sneg.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
      let B : ℚ := Sneg.min' hSne
      obtain ⟨M, hM⟩ := exists_nat_gt (-B)
      refine ((Set.finite_lt_nat M).image (fun n : ℕ => -(n : ℚ))).subset fun q hq => ?_
      simp only [Function.mem_support] at hq
      obtain ⟨d, hd_eq⟩ := hzneg_int q hq
      have hq_neg : q < 0 := by
        dsimp only [zneg_c] at hq; split_ifs at hq with h; exact h.2; exact (hq rfl).elim
      have hd_neg : d < 0 := by
        have : (d : ℚ) < 0 := hd_eq ▸ hq_neg
        exact_mod_cast this
      have hB_le_q : B ≤ q := by
        dsimp only [zneg_c] at hq
        split_ifs at hq with h
        · set n := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose
          set m := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose_spec.choose
          have hspec := (exists_unique_neg_zinvp (p := p) h.1 h.2).choose_spec.choose_spec
          have hsum_ne : (∑ᶠ j : ℤ, if m < j then gFun n j else 0) ≠ 0 := by
            intro h0; apply hq; rw [h0, map_zero]
          have ⟨j, hj_ne⟩ : ∃ j : ℤ, (if m < j then gFun n j else 0) ≠ 0 := by
            by_contra hall; push Not at hall; apply hsum_ne; simp [hall]
          have hmj : m < j := by by_contra hle; simp [hle] at hj_ne
          have hgj : gFun n j ≠ 0 := by simpa [hmj] using hj_ne
          have hc_ne : x.coeff (-(n : ℚ) * (p : ℚ) ^ j) ≠ 0 := by
            intro h0; apply hgj; dsimp only [gFun]; rw [h0, map_zero]
          have hlt0 : -(n : ℚ) * (p : ℚ) ^ j ≤ 0 := by
            have h1 : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hspec.1
            have h2 : (0 : ℚ) < (p : ℚ) ^ j := zpow_pos hp_pos j
            nlinarith
          have hmem : -(n : ℚ) * (p : ℚ) ^ j ∈ Sneg :=
            (hx_fin 0).mem_toFinset.mpr ⟨(HahnSeries.mem_support x _).mpr hc_ne, hlt0⟩
          have hB_le : B ≤ -(n : ℚ) * (p : ℚ) ^ j := Finset.min'_le Sneg _ hmem
          have hpow_le : (p : ℚ) ^ m ≤ (p : ℚ) ^ j :=
            zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) hmj.le
          have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hspec.1
          rw [hspec.2.2]
          nlinarith
        · exact (hq rfl).elim
      refine ⟨(-d).toNat, ?_, ?_⟩
      · have hcast : ((-d).toNat : ℚ) = -(d : ℚ) := by
          have : ((-d).toNat : ℤ) = -d := Int.toNat_of_nonneg (by omega)
          have : ((-d).toNat : ℚ) = ((-d : ℤ) : ℚ) := by exact_mod_cast this
          simpa using this
        have : ((-d).toNat : ℚ) < (M : ℚ) := by
          rw [hcast, ← hd_eq]; linarith
        exact_mod_cast this
      · dsimp only
        have : ((-d).toNat : ℤ) = -d := Int.toNat_of_nonneg (by omega)
        have h1 : ((-d).toNat : ℚ) = -(d : ℚ) := by
          have : ((-d).toNat : ℚ) = ((-d : ℤ) : ℚ) := by exact_mod_cast this
          simpa using this
        rw [h1, neg_neg, ← hd_eq]
  let z_neg : HahnSeries ℚ k := { coeff := zneg_c, isPWO_support' := hzneg_fin.isPWO }
  have hzneg_wp : ∀ q : ℚ, (wp p z_neg).coeff q = if q < 0 then x.coeff q else 0 := by
    intro q
    rw [wp, HahnSeries.coeff_sub, hahn_coeff_pow_prime (p := p)]
    change (zneg_c (q / (p : ℚ))) ^ p - zneg_c q = if q < 0 then x.coeff q else 0
    by_cases hq_neg : q < 0
    · rw [ite_eq_left_iff.mpr (fun h => (h hq_neg).elim)]
      by_cases hq_z : IsZInvP p q
      · obtain ⟨n, m, hn, hnd, rfl⟩ := exists_unique_neg_zinvp (p := p) hq_z hq_neg
        have hdiv : -(n : ℚ) * (p : ℚ) ^ m / (p : ℚ) = -(n : ℚ) * (p : ℚ) ^ (m - 1) := by
          rw [zpow_sub_one₀ hp_ne]; ring
        rw [hdiv, hzneg_at n (m - 1) hn hnd, hzneg_at n m hn hnd]
        rw [← frobZPow_one (p := p), ← frobZPow_add (p := p)]
        have h1m : (1 : ℤ) + (m - 1) = m := by ring
        rw [h1m, ← map_sub]
        have hg_fin : (Function.support (gFun n)).Finite := finite_support_psiN_terms (p := p) hx_perf hn
        have hf1 : (Function.support (fun j : ℤ => if m - 1 < j then gFun n j else 0)).Finite :=
          hg_fin.subset fun j hj => by
            simp only [Function.mem_support] at hj ⊢; intro h0; apply hj; simp [h0]
        have hf2 : (Function.support (fun j : ℤ => if m < j then gFun n j else 0)).Finite :=
          hg_fin.subset fun j hj => by
            simp only [Function.mem_support] at hj ⊢; intro h0; apply hj; simp [h0]
        rw [← finsum_sub_distrib hf1 hf2]
        have hdiff : (fun j : ℤ => (if m - 1 < j then gFun n j else 0) -
            (if m < j then gFun n j else 0)) = fun j : ℤ => if j = m then gFun n m else 0 := by
          ext j
          by_cases hjm : j = m
          · subst hjm; simp
          · have hiff : (m - 1 < j) ↔ (m < j) := by omega
            by_cases hlt : m < j
            · simp [hlt, hiff.mpr hlt, hjm]
            · simp [hlt, mt hiff.mp hlt, hjm]
        rw [hdiff, finsum_eq_single (fun j : ℤ => if j = m then gFun n m else 0) m
          (fun j hj => ite_eq_right_iff.mpr (fun h => (hj h).elim)),
          ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
        dsimp only [gFun]
        rw [← frobZPow_add (p := p), add_neg_cancel, frobZPow_zero (p := p)]
      · have hx0 : x.coeff q = 0 := by
          by_contra hne; exact hq_z (hx_perf.1 q ((HahnSeries.mem_support x q).mpr hne))
        have hqp_nz : ¬ IsZInvP p (q / (p : ℚ)) := by
          intro hqp
          have := isZInvP_mul_pow_p (p := p) hqp 1
          rw [pow_one, div_mul_cancel₀ q hp_ne] at this; exact hq_z this
        have h1 : zneg_c (q / (p : ℚ)) = 0 := by
          dsimp only [zneg_c]; split_ifs with h; exact (hqp_nz h.1).elim; rfl
        have h2 : zneg_c q = 0 := by
          dsimp only [zneg_c]; split_ifs with h; exact (hq_z h.1).elim; rfl
        rw [h1, h2, hx0, zero_pow (Fact.out : p.Prime).ne_zero, sub_zero]
    · rw [ite_eq_right_iff.mpr (fun h => (hq_neg h).elim)]
      have hqp_nn : ¬ (q / (p : ℚ) < 0) := by
        push Not at hq_neg ⊢; exact div_nonneg hq_neg hp_pos.le
      have h1 : zneg_c (q / (p : ℚ)) = 0 := by
        dsimp only [zneg_c]; split_ifs with h; exact (hqp_nn h.2).elim; rfl
      have h2 : zneg_c q = 0 := by
        dsimp only [zneg_c]; split_ifs with h; exact (hq_neg h.2).elim; rfl
      rw [h1, h2, zero_pow (Fact.out : p.Prime).ne_zero, sub_zero]
  have : CharP (HahnSeries ℚ k) p := hahnSeries_charP (p := p)
  let z : HahnSeries ℚ k := z_neg + z_zero + z_pos
  have hz_int : ∀ q ∈ z.support, ∃ m : ℤ, q = (m : ℚ) := by
    intro q hq
    rcases HahnSeries.support_add_subset (z_neg + z_zero) z_pos hq with h12 | h3
    · rcases HahnSeries.support_add_subset z_neg z_zero h12 with h1 | h2
      · exact hzneg_int q ((HahnSeries.mem_support z_neg q).mp h1)
      · have hq0 : q = 0 := by simpa using HahnSeries.support_single_subset h2
        exact ⟨0, by simp [hq0]⟩
    · obtain ⟨d, _, hd⟩ := hzpos_int q ((HahnSeries.mem_support z_pos q).mp h3)
      exact ⟨d, hd⟩
  have hz_perf : IsPerfSeries p z := by
    refine ⟨fun q hq => let ⟨m, hm⟩ := hz_int q hq; hm ▸ isZInvP_intCast p m, ?_⟩
    intro B
    refine ((hzneg_fin.union ((isPerfSeries_single (p := p) (isZInvP_zero p) z0).2 B)).union
      (hzpos_fin_below B)).subset ?_
    rintro q ⟨hq, hqB⟩
    rcases HahnSeries.support_add_subset (z_neg + z_zero) z_pos hq with h12 | h3
    · rcases HahnSeries.support_add_subset z_neg z_zero h12 with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨h2, hqB⟩)
    · exact Or.inr ⟨(HahnSeries.mem_support z_pos q).mp h3, hqB⟩
  refine ⟨z, hz_int, hz_perf, ?_⟩
  dsimp only [z]
  rw [wp_add, wp_add]
  ext q
  rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hzneg_wp q, hzpos_wp q]
  have hzz_wp : (wp p z_zero).coeff q = if q = 0 then x.coeff 0 else 0 := by
    rw [wp, HahnSeries.coeff_sub, hahn_coeff_pow_prime (p := p)]
    dsimp only [z_zero]
    rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
    by_cases hq0 : q = 0
    · subst hq0; simp only [zero_div, ↓reduceIte]; exact hz0
    · have hqp0 : q / (p : ℚ) ≠ 0 := div_ne_zero hq0 hp_ne
      simp [hq0, hqp0, zero_pow (Fact.out : p.Prime).ne_zero]
  rw [hzz_wp]
  rcases lt_trichotomy q 0 with hlt | rfl | hgt
  · simp [hlt, hlt.ne, x_pos_c, not_lt.mpr hlt.le]
  · simp [x_pos_c]
  · simp [hgt, hgt.ne', x_pos_c, not_lt.mpr hgt.le]

end LemmaPsi

/-! ## Section 5.3: Lemma 5.3 (`lem:infinite`) — Infinite Artin–Schreier Image via Tate `(R6)` -/

section LemmaInfinite

variable {p : ℕ} [Fact p.Prime]

/-- `ℤ[1/p]` is dense in `ℝ`: every nonempty open interval `(a, b)` contains some `q ∈ ℤ[1/p]`. -/
theorem exists_zinvp_in_Ioo {a b : ℝ} (hab : a < b) :
    ∃ q : ℚ, IsZInvP p q ∧ a < (q : ℝ) ∧ (q : ℝ) < b := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (b - a))
  have hpk_gt : (1 : ℝ) / (b - a) < (p : ℝ) ^ k := by
    have hle : (k : ℝ) ≤ (p : ℝ) ^ k := by
      exact_mod_cast (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    exact lt_of_lt_of_le hk hle
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
  have hstep : 1 < (b - a) * (p : ℝ) ^ k := by
    have := (div_lt_iff₀ hba).mp hpk_gt
    linarith
  let m : ℤ := ⌊a * (p : ℝ) ^ k⌋ + 1
  have hm_gt : a * (p : ℝ) ^ k < (m : ℝ) := by
    dsimp only [m]
    push_cast
    exact Int.lt_floor_add_one _
  have hm_le : (m : ℝ) ≤ a * (p : ℝ) ^ k + 1 := by
    dsimp only [m]
    push_cast
    linarith [Int.floor_le (a * (p : ℝ) ^ k)]
  have hm_lt : (m : ℝ) < b * (p : ℝ) ^ k := by linarith
  refine ⟨(m : ℚ) / (p : ℚ) ^ k, ⟨m, k, rfl⟩, ?_, ?_⟩
  · push_cast
    exact (lt_div_iff₀ hpk_pos).mpr hm_gt
  · push_cast
    exact (div_lt_iff₀ hpk_pos).mpr hm_lt

/-- Every nonempty open interval `(a, b)` contains some `q ∈ ℤ[1/p]` outside any finite set `F`. -/
theorem exists_zinvp_in_Ioo_notMem_finset {a b : ℝ} (hab : a < b) (F : Finset ℝ) :
    ∃ q : ℚ, IsZInvP p q ∧ a < (q : ℝ) ∧ (q : ℝ) < b ∧ (q : ℝ) ∉ F := by
  classical
  -- Induct on `F.card` (or `Finset.induction_on`) by shrinking the interval `(a, b)` away from each element!
  induction F using Finset.induction_on generalizing a b with
  | empty =>
    obtain ⟨q, hq, ha, hb⟩ := exists_zinvp_in_Ioo (p := p) hab
    exact ⟨q, hq, ha, hb, Finset.notMem_empty _⟩
  | insert c s _ ih =>
    by_cases hc : a < c ∧ c < b
    · obtain ⟨q, hq, ha, hlt, hns⟩ := ih hc.1
      refine ⟨q, hq, ha, hlt.trans hc.2, ?_⟩
      intro hmem
      rcases Finset.mem_insert.mp hmem with hqc | hqs
      · linarith
      · exact hns hqs
    · obtain ⟨q, hq, ha, hb, hns⟩ := ih hab
      refine ⟨q, hq, ha, hb, ?_⟩
      intro hmem
      rcases Finset.mem_insert.mp hmem with hqc | hqs
      · apply hc
        exact ⟨hqc ▸ ha, hqc ▸ hb⟩
      · exact hns hqs

/-- Helper: `(Real.exp x) ^ m = Real.exp ((m : ℝ) * x)` for any integer `m : ℤ`. -/
theorem real_exp_zpow (x : ℝ) (m : ℤ) : Real.exp x ^ m = Real.exp ((m : ℝ) * x) := by
  cases m with
  | ofNat n =>
    change Real.exp x ^ (n : ℤ) = Real.exp (((n : ℤ) : ℝ) * x)
    rw [zpow_natCast, ← Real.exp_nat_mul]
    simp
  | negSucc n =>
    rw [zpow_negSucc, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast
    ring

/-- In a perfect ultrametric char-`p` normed field `K` with `t ∈ K` of norm `exp (-1)`
(additive valuation `1`), every `q ∈ ℤ[1/p]` is realized as `addVal x = q` for some `x ∈ Kˣ`. -/
theorem exists_elem_norm_eq_exp_neg_zinvp {K : Type*} [NormedField K] [CharP K p] [PerfectField K]
    [IsUltrametricDist K] {t : K} (ht : ‖t‖ = Real.exp (-1)) {q : ℚ} (hq : IsZInvP p q) :
    ∃ x : K, x ≠ 0 ∧ ‖x‖ = Real.exp (-(q : ℝ)) := by
  have : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  have : PerfectRing K p := PerfectField.toPerfectRing p
  obtain ⟨m, a, rfl⟩ := hq
  let ta : K := (iterateFrobeniusEquiv K p a).symm t
  have hta_pow : ta ^ (p ^ a) = t := by
    have h1 := (iterateFrobeniusEquiv K p a).apply_symm_apply t
    rw [iterateFrobeniusEquiv_def] at h1
    exact h1
  have hta_ne : ta ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero a (Fact.out : p.Prime).ne_zero)] at hta_pow
    have ht0 : t ≠ 0 := by
      intro ht0; rw [ht0, norm_zero] at ht; exact (Real.exp_pos (-1)).ne ht
    exact ht0 hta_pow.symm
  have hpa_pos : (0 : ℝ) < (p : ℝ) ^ a := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) a
  have hta_norm : ‖ta‖ = Real.exp (-(1 : ℝ) / (p : ℝ) ^ a) := by
    have hpow_eq : ‖ta‖ ^ (p ^ a) = (Real.exp (-(1 : ℝ) / (p : ℝ) ^ a)) ^ (p ^ a) := by
      rw [← norm_pow, hta_pow, ht, ← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp [hpa_pos.ne']
    have hne0 : p ^ a ≠ 0 := pow_ne_zero a (Fact.out : p.Prime).ne_zero
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_pow_left₀ hlt (norm_nonneg _) hne0).ne hpow_eq
    · exact (pow_lt_pow_left₀ hgt (Real.exp_pos _).le hne0).ne' hpow_eq
  refine ⟨ta ^ m, zpow_ne_zero m hta_ne, ?_⟩
  rw [norm_zpow, hta_norm, real_exp_zpow]
  congr 1
  push_cast
  ring

/-- Explicit strictly increasing sequence of `L` integers in `(a, b]` prime to `p`
whenever `p * L ≤ b - a`. -/
theorem exists_coprime_seq_in_Ioc (a b : ℤ) (L : ℕ) (hL : (p : ℤ) * (L : ℤ) ≤ b - a) :
    ∃ r : Fin L → ℤ, StrictMono r ∧ ∀ i : Fin L, a < r i ∧ r i ≤ b ∧ ¬ (p : ℤ) ∣ r i := by
  have hp_ge2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  let r : Fin L → ℤ := fun i =>
    if (p : ℤ) ∣ (a + (p : ℤ) * (i.1 : ℤ) + 1) then
      a + (p : ℤ) * (i.1 : ℤ) + 2
    else
      a + (p : ℤ) * (i.1 : ℤ) + 1
  refine ⟨r, ?_, ?_⟩
  · intro i j hij
    have hij' : (i.1 : ℤ) + 1 ≤ (j.1 : ℤ) := by exact_mod_cast hij
    dsimp only [r]
    split_ifs <;> nlinarith
  · intro i
    have hi_lt : (i.1 : ℤ) + 1 ≤ (L : ℤ) := by exact_mod_cast i.2
    dsimp only [r]
    split_ifs with hdvd
    · refine ⟨by nlinarith, by nlinarith, ?_⟩
      intro hdvd2
      have hsub : (p : ℤ) ∣ ((a + (p : ℤ) * (i.1 : ℤ) + 2) - (a + (p : ℤ) * (i.1 : ℤ) + 1)) :=
        dvd_sub hdvd2 hdvd
      have h1 : (p : ℤ) ∣ 1 := by simpa using hsub
      have hle1 : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one h1
      omega
    · exact ⟨by nlinarith, by nlinarith, hdvd⟩

/-- Lower-triangular matrix criterion over `ZMod p`: if `A i j = 0` for all `i < j` and `A i i ≠ 0`
for all `i`, then the rows of `A` are `ZMod p`-linearly independent. -/
theorem linearIndependent_of_lowerTriangular_pairing {L : ℕ} (A : Fin L → Fin L → ZMod p)
    (hupper : ∀ i j : Fin L, i < j → A i j = 0)
    (hdiag : ∀ i : Fin L, A i i ≠ 0)
    (α : Fin L → ZMod p)
    (hzero : ∀ j : Fin L, ∑ i : Fin L, α i * A i j = 0) :
    ∀ i : Fin L, α i = 0 := by
  classical
  by_contra hne
  push Not at hne
  let S : Finset (Fin L) := Finset.univ.filter (fun i => α i ≠ 0)
  have hSne : S.Nonempty := by
    rcases hne with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : Fin L := S.max' hSne
  have hi₀_mem : i₀ ∈ S := Finset.max'_mem S hSne
  have hα_i₀ : α i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hsum := hzero i₀
  have hsingle : (∑ i : Fin L, α i * A i i₀) = α i₀ * A i₀ i₀ := by
    refine Finset.sum_eq_single i₀ ?_ (fun h => (h (Finset.mem_univ i₀)).elim)
    intro i _ hne_i
    rcases lt_or_gt_of_ne hne_i with hlt | hgt
    · rw [hupper i i₀ hlt, mul_zero]
    · have hi0 : α i = 0 := by
        by_contra hi_ne
        have him : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_ne⟩
        exact not_lt_of_ge (Finset.le_max' S i him) hgt
      rw [hi0, zero_mul]
  rw [hsingle] at hsum
  exact mul_ne_zero hα_i₀ (hdiag i₀) hsum

/-- The additive subgroup `G_δ = {u ∈ K : v(u) ≥ δ}` (i.e. `‖u‖ ≤ Real.exp (-δ)`). -/
def ballAddSubgroup (K : Type*) [NormedField K] [IsUltrametricDist K] (δ : ℝ) : AddSubgroup K where
  carrier := {u : K | ‖u‖ ≤ Real.exp (-δ)}
  zero_mem' := by simp [(Real.exp_pos _).le]
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  neg_mem' := fun {a} ha => by
    change ‖-a‖ ≤ Real.exp (-δ)
    rwa [norm_neg]

@[simp]
theorem mem_ballAddSubgroup_iff {K : Type*} [NormedField K] [IsUltrametricDist K] {δ : ℝ} {u : K} :
    u ∈ ballAddSubgroup K δ ↔ ‖u‖ ≤ Real.exp (-δ) := Iff.rfl

/-- The kernel subgroup `{u ∈ G_δ : β * u ∈ ℘(K'')}` of `u ↦ β u + ℘(K'')` on `G_δ`. -/
def kernelSubgroup (p : ℕ) [Fact p.Prime] (K K'' : Type*)
    [NormedField K] [IsUltrametricDist K]
    [NormedField K''] [CharP K'' p] [Algebra K K'']
    (β : K'') (δ : ℝ) : AddSubgroup (ballAddSubgroup K δ) where
  carrier := {u | InWP p (β * algebraMap K K'' u.1)}
  zero_mem' := by simp [inWP_zero]
  add_mem' := fun {a b} ha hb => by
    change InWP p (β * algebraMap K K'' (a.1 + b.1))
    rw [map_add, mul_add]
    exact inWP_add ha hb
  neg_mem' := fun {a} ha => by
    change InWP p (β * algebraMap K K'' (-a.1))
    rw [map_neg, mul_neg]
    exact inWP_neg ha

@[simp]
theorem mem_kernelSubgroup_iff {K K'' : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedField K''] [CharP K'' p] [Algebra K K''] {β : K''} {δ : ℝ}
    {u : ballAddSubgroup K δ} :
    u ∈ kernelSubgroup p K K'' β δ ↔ InWP p (β * algebraMap K K'' u.1) := Iff.rfl

/-- **Typed hypothesis structure for Tate's residue trace formula `(R6)` (Tate 1968) and the
local-field tower `K_{m₀} = 𝔽_p((t₀)) ⊆ L₀ = 𝔽_q((s)) ⊆ K'' = \widehat{L₀^{1/p^∞}}`**
(matching `paper.tex` lines 597–613, Lemma 5.3).
Never declared as a global `axiom`: passed explicitly as a hypothesis structure! -/
structure TateResidueTrace (p : ℕ) [Fact p.Prime] (K K'' : Type*)
    [NormedField K] [CharP K p] [PerfectField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedField K''] [CharP K'' p] [Algebra K K''] [FiniteDimensional K K'']
    [CompleteSpace K''] [IsUltrametricDist K''] (t : K) where
  /-- Uniformizer norm normalization `v(t) = 1`, i.e. `‖t‖ = exp (-1)`. -/
  norm_t : ‖t‖ = Real.exp (-1)
  /-- Isometric inclusion `K ↪ K''`. -/
  isom_algebraMap : ∀ x : K, ‖algebraMap K K'' x‖ = ‖x‖
  /-- Ultrametric trace contraction `v(Tr_{K''/K}(z)) ≥ v(z)` (`‖Tr z‖ ≤ ‖z‖`). -/
  norm_trace_le : ∀ z : K'', ‖Algebra.trace K K'' z‖ ≤ ‖z‖
  /-- Finite level `m₀` with local field `K₀ = 𝔽_p((t₀)) ⊆ K` and `L₀ = 𝔽_q((s)) ⊆ K''`. -/
  m₀ : ℕ
  K₀ : Subfield K
  L₀ : Subfield K''
  t₀ : K₀
  t₀_pow : (t₀ : K) ^ (p ^ m₀) = t
  map_K₀_le_L₀ : ∀ x : K₀, algebraMap K K'' x.1 ∈ L₀
  trace_mem_K₀ : ∀ x : L₀, Algebra.trace K K'' x.1 ∈ K₀
  /-- `K₀ = 𝔽_p((t₀))` has discrete `t₀`-adic value group `(1 / p^m₀) ℤ`. -/
  K₀_val_discrete : ∀ y : K₀, y.1 ≠ 0 → ∃ d : ℤ, ‖y.1‖ = Real.exp (-(d : ℝ) / (p : ℝ) ^ m₀)
  /-- Density of `L₀^{1/p^∞}` inside `K''`. -/
  approx_L₀_root : ∀ (z : K'') {ε : ℝ}, 0 < ε →
    ∃ (z_fin : K'') (k : ℕ), z_fin ^ (p ^ k) ∈ L₀ ∧ ‖z - z_fin‖ < ε
  /-- `L₀ ∩ ℘(K'') = ℘(L₀)` (proved for series in Lemma 5.2 `mem_wp_intLaurent_of_mem_wp_perfSeries`). -/
  wp_inter_L₀ : ∀ x : L₀, InWP p x.1 → ∃ z : L₀, wp p z.1 = x.1
  /-- Discrete `t₀`-Laurent coefficients on `K₀ = 𝔽_p((t₀))` with valuation and shift properties. -/
  coeffK₀ : K₀ → ℤ → ZMod p
  coeffK₀_eq_zero_of_lt : ∀ (y : K₀) (B : ℤ),
    ‖(y : K)‖ ≤ Real.exp (-(B : ℝ) / (p : ℝ) ^ m₀) → ∀ d : ℤ, d < B → coeffK₀ y d = 0
  coeffK₀_leading_ne_zero : ∀ (y : K₀) (d : ℤ),
    ‖(y : K)‖ = Real.exp (-(d : ℝ) / (p : ℝ) ^ m₀) → coeffK₀ y d ≠ 0
  coeffK₀_mul_t₀_zpow : ∀ (y : K₀) (s d : ℤ),
    coeffK₀ (t₀ ^ s * y) d = coeffK₀ y (d - s)
  /-- **Schmid–Witt + Tate `(R6)` trace formula for residues**:
  For every `a ∈ 𝒪_{L₀}` (`‖a‖ ≤ 1`) and `r ≥ 1` prime to `p`, the pairing
  `x ↦ Tr_{𝔽_q/𝔽_p}(Res_s(x d(1 + a^p t₀^r)/(1 + a^p t₀^r)))` is an additive homomorphism
  `L₀ →+ ZMod p` annihilating `℘(L₀)` and computed on `K₀` by Tate's residue trace formula `(R6)`. -/
  pair : (a : L₀) → ‖(a : K'')‖ ≤ 1 → (r : ℕ) → 1 ≤ r → ¬ p ∣ r → (L₀ →+ ZMod p)
  pair_wp : ∀ (a : L₀) (ha : ‖(a : K'')‖ ≤ 1) (r : ℕ) (hr : 1 ≤ r) (hnd : ¬ p ∣ r) (z : L₀),
    pair a ha r hr hnd ⟨wp p z.1, L₀.sub_mem (L₀.pow_mem z.2 p) z.2⟩ = 0
  pair_tate_R6 : ∀ (a : L₀) (ha : ‖(a : K'')‖ ≤ 1) (r : ℕ) (hr : 1 ≤ r) (hnd : ¬ p ∣ r)
    (x : L₀) (B : ℤ) (N : ℕ)
    (_hB : ∀ m : ℕ, 1 ≤ m →
      ‖Algebra.trace K K'' (x.1 * a.1 ^ (p * m))‖ ≤ Real.exp ((B : ℝ) / (p : ℝ) ^ m₀))
    (_hN : ∀ m : ℕ, N < m → B < (m : ℤ) * (r : ℤ)),
    pair a ha r hr hnd x =
      (r : ZMod p) * ∑ m ∈ Finset.Icc 1 N,
        (-1 : ZMod p) ^ (m - 1) *
          coeffK₀ ⟨Algebra.trace K K'' (x.1 * a.1 ^ (p * m)),
            trace_mem_K₀ ⟨x.1 * a.1 ^ (p * m), L₀.mul_mem x.2 (L₀.pow_mem a.2 _)⟩⟩
            (-((m : ℤ) * (r : ℤ)))

/-- Helper: `algebraMap (ZMod p) K'' α` always lies in any subfield `L₀ : Subfield K''`. -/
theorem zmod_algebraMap_mem_subfield {K'' : Type*} [Field K''] [CharP K'' p] [Algebra (ZMod p) K'']
    (L₀ : Subfield K'') (α : ZMod p) : algebraMap (ZMod p) K'' α ∈ L₀ := by
  have hcast : algebraMap (ZMod p) K'' α = (α.val : K'') := by
    conv_lhs => rw [← ZMod.natCast_zmod_val α]
    exact map_natCast (algebraMap (ZMod p) K'') α.val
  rw [hcast]
  exact natCast_mem L₀ α.val

/-- Helper: any `AddMonoidHom` `f : L₀ →+ ZMod p` preserves scalar multiplication by `ZMod p`
(viewed as `algebraMap (ZMod p) K'' α`). -/
theorem addMonoidHom_zmod_mul {K'' : Type*} [Field K''] [CharP K'' p] [Algebra (ZMod p) K'']
    {L₀ : Subfield K''} (f : L₀ →+ ZMod p) (α : ZMod p) (x : L₀) :
    f ⟨algebraMap (ZMod p) K'' α * x.1,
        L₀.mul_mem (zmod_algebraMap_mem_subfield (p := p) L₀ α) x.2⟩ = α * f x := by
  have hcast : algebraMap (ZMod p) K'' α = (α.val : K'') := by
    conv_lhs => rw [← ZMod.natCast_zmod_val α]
    exact map_natCast (algebraMap (ZMod p) K'') α.val
  have hsub : (⟨algebraMap (ZMod p) K'' α * x.1,
      L₀.mul_mem (zmod_algebraMap_mem_subfield (p := p) L₀ α) x.2⟩ : L₀) = α.val • x := by
    apply Subtype.ext
    change algebraMap (ZMod p) K'' α * x.1 = L₀.subtype (α.val • x)
    rw [map_nsmul, Subfield.coe_subtype, hcast, nsmul_eq_mul]
  rw [hsub, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- Standalone pairing-matrix entry computation via Tate `(R6)` (`paper.tex` lines 609–613),
proving `A_{ij} = 0` for `j > i` and `A_{ii} = r_i * coeffK₀ T_k (-M_k)`. -/
theorem tate_pairing_matrix_entry {K K'' : Type*}
    [NormedField K] [CharP K p] [PerfectField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedField K''] [CharP K'' p] [Algebra K K''] [FiniteDimensional K K'']
    [CompleteSpace K''] [IsUltrametricDist K'']
    {t : K} (T : TateResidueTrace p K K'' t)
    (βk ak : T.L₀) (hak_le : ‖ak.1‖ ≤ 1)
    (Mk Bk : ℤ) (hBk_sub_Mk_pos : (0 : ℤ) < Bk - Mk)
    (ht₀_norm : ‖T.t₀.1‖ = Real.exp (-(1 : ℝ) / (p : ℝ) ^ T.m₀))
    (hTr_βa_bound : ∀ m : ℕ, 1 ≤ m →
      ‖Algebra.trace K K'' (βk.1 * ak.1 ^ (p * m))‖ ≤ Real.exp ((Bk : ℝ) / (p : ℝ) ^ T.m₀))
    (Tk : T.K₀) (hTk_def : Tk.1 = Algebra.trace K K'' (βk.1 * ak.1 ^ p))
    (hTk_norm : ‖Tk.1‖ = Real.exp (-((-Mk : ℤ) : ℝ) / (p : ℝ) ^ T.m₀))
    (ri rj : ℤ) (_hri_gt : Bk - Mk < ri) (hrj_gt : Bk - Mk < rj) (hri_le_rj : ri ≤ rj)
    (rjN : ℕ) (hrj_cast : (rjN : ℤ) = rj) (hrj_ge1 : 1 ≤ rjN) (hrj_ndvd : ¬ p ∣ rjN) :
    T.pair ak hak_le rjN hrj_ge1 hrj_ndvd
      ⟨βk.1 * algebraMap K K'' (T.t₀ ^ (Mk - ri)).1,
        T.L₀.mul_mem βk.2 (T.map_K₀_le_L₀ (T.t₀ ^ (Mk - ri)))⟩ =
      if ri = rj then (rjN : ZMod p) * T.coeffK₀ Tk (-Mk) else 0 := by
  let wi : T.K₀ := T.t₀ ^ (Mk - ri)
  let bwi : T.L₀ := ⟨βk.1 * algebraMap K K'' wi.1, T.L₀.mul_mem βk.2 (T.map_K₀_le_L₀ wi)⟩
  let Bij : ℤ := Bk - (Mk - ri)
  have hwi_norm : ‖wi.1‖ = Real.exp (-((Mk - ri : ℤ) : ℝ) / (p : ℝ) ^ T.m₀) := by
    have hcoe : wi.1 = T.t₀.1 ^ (Mk - ri) := map_zpow₀ T.K₀.subtype T.t₀ (Mk - ri)
    rw [hcoe, norm_zpow, ht₀_norm, real_exp_zpow]
    congr 1; ring
  have hBij_bound : ∀ m : ℕ, 1 ≤ m →
      ‖Algebra.trace K K'' (bwi.1 * ak.1 ^ (p * m))‖ ≤
        Real.exp ((Bij : ℝ) / (p : ℝ) ^ T.m₀) := by
    intro m hm
    have hfactor : bwi.1 * ak.1 ^ (p * m) =
        algebraMap K K'' wi.1 * (βk.1 * ak.1 ^ (p * m)) := by
      dsimp only [bwi]; ring
    rw [hfactor, ← Algebra.smul_def, map_smul, smul_eq_mul, norm_mul, hwi_norm]
    calc Real.exp (-((Mk - ri : ℤ) : ℝ) / (p : ℝ) ^ T.m₀) *
          ‖Algebra.trace K K'' (βk.1 * ak.1 ^ (p * m))‖
        ≤ Real.exp (-((Mk - ri : ℤ) : ℝ) / (p : ℝ) ^ T.m₀) *
            Real.exp ((Bk : ℝ) / (p : ℝ) ^ T.m₀) :=
          mul_le_mul_of_nonneg_left (hTr_βa_bound m hm) (Real.exp_pos _).le
      _ = Real.exp ((Bij : ℝ) / (p : ℝ) ^ T.m₀) := by
          rw [← Real.exp_add]; congr 1; dsimp only [Bij]; push_cast; ring
  let N : ℕ := max 1 (Bij.toNat + 1)
  have hN_cond : ∀ m : ℕ, N < m → Bij < (m : ℤ) * (rjN : ℤ) := by
    intro m hm
    have h1 : (Bij.toNat + 1 : ℕ) < m := lt_of_le_of_lt (le_max_right _ _) hm
    have h2 : Bij ≤ (Bij.toNat : ℤ) := Int.self_le_toNat Bij
    have h3 : (1 : ℤ) ≤ (rjN : ℤ) := by exact_mod_cast hrj_ge1
    have h4 : (m : ℤ) ≤ (m : ℤ) * (rjN : ℤ) := le_mul_of_one_le_right (Int.natCast_nonneg m) h3
    omega
  change T.pair ak hak_le rjN hrj_ge1 hrj_ndvd bwi = _
  rw [T.pair_tate_R6 ak hak_le rjN hrj_ge1 hrj_ndvd bwi Bij N hBij_bound hN_cond]
  have hterm_ge2 : ∀ m ∈ Finset.Icc 1 N, m ≠ 1 →
      (-1 : ZMod p) ^ (m - 1) *
        T.coeffK₀ ⟨Algebra.trace K K'' (bwi.1 * ak.1 ^ (p * m)),
          T.trace_mem_K₀ ⟨bwi.1 * ak.1 ^ (p * m),
            T.L₀.mul_mem bwi.2 (T.L₀.pow_mem ak.2 _)⟩⟩
          (-((m : ℤ) * (rjN : ℤ))) = 0 := by
    intro m hm hm1
    have hm_ge2 : 2 ≤ m := by
      have h1 := (Finset.mem_Icc.mp hm).1; omega
    let ym : T.K₀ := ⟨Algebra.trace K K'' (βk.1 * ak.1 ^ (p * m)),
      T.trace_mem_K₀ ⟨βk.1 * ak.1 ^ (p * m), T.L₀.mul_mem βk.2 (T.L₀.pow_mem ak.2 _)⟩⟩
    have hsub_eq : (⟨Algebra.trace K K'' (bwi.1 * ak.1 ^ (p * m)),
        T.trace_mem_K₀ ⟨bwi.1 * ak.1 ^ (p * m),
          T.L₀.mul_mem bwi.2 (T.L₀.pow_mem ak.2 _)⟩⟩ : T.K₀) =
        T.t₀ ^ (Mk - ri) * ym := by
      apply Subtype.ext
      change Algebra.trace K K'' (βk.1 * algebraMap K K'' wi.1 * ak.1 ^ (p * m)) =
        wi.1 * Algebra.trace K K'' (βk.1 * ak.1 ^ (p * m))
      have hfac : βk.1 * algebraMap K K'' wi.1 * ak.1 ^ (p * m) =
          algebraMap K K'' wi.1 * (βk.1 * ak.1 ^ (p * m)) := by ring
      rw [hfac, ← Algebra.smul_def, map_smul, smul_eq_mul]
    rw [hsub_eq, T.coeffK₀_mul_t₀_zpow]
    have hlt_negBk : -((m : ℤ) * (rjN : ℤ)) - (Mk - ri) < -Bk := by
      rw [hrj_cast]
      have hrj_pos : 0 < rj := lt_trans hBk_sub_Mk_pos hrj_gt
      have hm2_int : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_ge2
      nlinarith
    have hB_le : ‖ym.1‖ ≤ Real.exp (-((-Bk : ℤ) : ℝ) / (p : ℝ) ^ T.m₀) := by
      have := hTr_βa_bound m (by omega)
      simpa using this
    rw [T.coeffK₀_eq_zero_of_lt ym (-Bk) hB_le _ hlt_negBk, mul_zero]
  have h1_mem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩
  rw [Finset.sum_eq_single 1 hterm_ge2 (fun h => (h h1_mem).elim)]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one, mul_one]
  have hm1_eq : (⟨Algebra.trace K K'' (bwi.1 * ak.1 ^ p),
      T.trace_mem_K₀ ⟨bwi.1 * ak.1 ^ p,
        T.L₀.mul_mem bwi.2 (T.L₀.pow_mem ak.2 p)⟩⟩ : T.K₀) =
      T.t₀ ^ (Mk - ri) * Tk := by
    apply Subtype.ext
    change Algebra.trace K K'' (βk.1 * algebraMap K K'' wi.1 * ak.1 ^ p) = wi.1 * Tk.1
    rw [hTk_def]
    have hfac : βk.1 * algebraMap K K'' wi.1 * ak.1 ^ p =
        algebraMap K K'' wi.1 * (βk.1 * ak.1 ^ p) := by ring
    rw [hfac, ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [hm1_eq, T.coeffK₀_mul_t₀_zpow, hrj_cast]
  split_ifs with heq
  · subst heq
    have hidx : -ri - (Mk - ri) = -Mk := by ring
    rw [hidx]
  · have hlt : ri < rj := lt_of_le_of_ne hri_le_rj heq
    have hidx_lt : -rj - (Mk - ri) < -Mk := by omega
    rw [T.coeffK₀_eq_zero_of_lt Tk (-Mk) hTk_norm.le _ hidx_lt, mul_zero]

/-- **Lemma 5.3 (`lem:infinite`, Linear-Independence Core)**:
Given `TateResidueTrace p K K'' t`, any `β ∈ K''ˣ`, any `δ ∈ ℤ[1/p]` with `v(β) + δ < 0`,
and any `L : ℕ`, there exist `L` elements `u₁, ..., u_L ∈ G_δ = {u ∈ K : v(u) ≥ δ}` such that
`β u₁, ..., β u_L` are `𝔽_p`-linearly independent modulo `℘(K'')`. -/
theorem lem_infinite_linear_independent {K K'' : Type*}
    [NormedField K] [CharP K p] [PerfectField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedField K''] [CharP K'' p] [Algebra K K''] [FiniteDimensional K K'']
    [CompleteSpace K''] [IsUltrametricDist K''] [Algebra (ZMod p) K'']
    {t : K} (T : TateResidueTrace p K K'' t)
    {β : K''} (hβ : β ≠ 0) {δ : ℚ} (hδ : IsZInvP p δ)
    (hneg : addVal β + (δ : ℝ) < 0) (L : ℕ) :
    ∃ u : Fin L → ballAddSubgroup K (δ : ℝ),
      ∀ α : Fin L → ZMod p,
        InWP p (∑ i : Fin L, algebraMap (ZMod p) K'' (α i) * (β * algebraMap K K'' (u i).1)) →
        ∀ i : Fin L, α i = 0 := by
  have : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  have : PerfectRing K p := PerfectField.toPerfectRing p
  have : Algebra.IsAlgebraic K K'' := Algebra.IsAlgebraic.of_finite K K''
  have : Algebra.IsSeparable K K'' := inferInstance
  have : PerfectField K'' := Algebra.IsAlgebraic.perfectField K
  have : ExpChar K'' p := ExpChar.prime (Fact.out : p.Prime)
  have : PerfectRing K'' p := PerfectField.toPerfectRing p
  -- Step 1: `ε₀ = -(v(β) + δ) > 0`; choose `θ ∈ 𝒪_{K''}` with `0 < v(Tr θ) < ε₀/8` via Lemma 5.5!
  let ε₀ : ℝ := -(addVal β + (δ : ℝ))
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; linarith
  have hdense_θ : ∃ x : K, x ≠ 0 ∧ 0 < addVal x ∧ addVal x < ε₀ / 8 := by
    obtain ⟨q, hq, hq0, hq8⟩ := exists_zinvp_in_Ioo (p := p) (a := 0) (b := ε₀ / 8) (by linarith)
    obtain ⟨x, hx0, hxn⟩ := exists_elem_norm_eq_exp_neg_zinvp (p := p) T.norm_t hq
    have hx_val : addVal x = (q : ℝ) := ((norm_eq_exp_neg_iff (q : ℝ)).mp hxn).2
    exact ⟨x, hx0, hx_val ▸ hq0, hx_val ▸ hq8⟩
  obtain ⟨θ, hθ_le, hTrθ_ne, hTrθ_pos, hTrθ_lt⟩ :=
    almost_purity_small_trace (p := p) T.isom_algebraMap (ε := ε₀ / 8) (by linarith) hdense_θ
  -- Step 2: Choose `c₁ ∈ Kˣ` with `v(β) ≤ v(c₁) < v(β) + ε₀/8`, set `a_* = c₁ β⁻¹ θ ∈ 𝒪_{K''}`.
  obtain ⟨q₁, hq₁, hq₁_gt, hq₁_lt⟩ :=
    exists_zinvp_in_Ioo (p := p) (a := addVal β) (b := addVal β + ε₀ / 8) (by linarith)
  obtain ⟨c₁, hc₁_ne, hc₁_norm⟩ := exists_elem_norm_eq_exp_neg_zinvp (p := p) T.norm_t hq₁
  have hc₁_val : addVal c₁ = (q₁ : ℝ) := ((norm_eq_exp_neg_iff (q₁ : ℝ)).mp hc₁_norm).2
  have hc₁_ge : addVal β ≤ addVal c₁ := hc₁_val ▸ hq₁_gt.le
  have hc₁_lt : addVal c₁ < addVal β + ε₀ / 8 := hc₁_val ▸ hq₁_lt
  let a_star : K'' := algebraMap K K'' c₁ * β⁻¹ * θ
  have ha_star_le : ‖a_star‖ ≤ 1 := by
    dsimp only [a_star]
    rw [norm_mul, norm_mul, T.isom_algebraMap, norm_inv,
      norm_eq_exp_neg_addVal hc₁_ne, norm_eq_exp_neg_addVal hβ]
    have hratio : Real.exp (-addVal c₁) * (Real.exp (-addVal β))⁻¹ ≤ 1 := by
      rw [← Real.exp_neg, ← Real.exp_add, Real.exp_le_one_iff]
      linarith
    calc Real.exp (-addVal c₁) * (Real.exp (-addVal β))⁻¹ * ‖θ‖
        ≤ 1 * 1 := mul_le_mul hratio hθ_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hTr_ba : Algebra.trace K K'' (β * a_star) = c₁ * Algebra.trace K K'' θ := by
    have hmul : β * a_star = algebraMap K K'' c₁ * θ := by
      dsimp only [a_star]
      calc β * (algebraMap K K'' c₁ * β⁻¹ * θ)
          = algebraMap K K'' c₁ * (β * β⁻¹) * θ := by ring
        _ = algebraMap K K'' c₁ * θ := by rw [mul_inv_cancel₀ hβ, mul_one]
    rw [hmul, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have hTr_ba_ne : Algebra.trace K K'' (β * a_star) ≠ 0 := by
    rw [hTr_ba]; exact mul_ne_zero hc₁_ne hTrθ_ne
  have hTr_ba_val : addVal (Algebra.trace K K'' (β * a_star)) =
      addVal c₁ + addVal (Algebra.trace K K'' θ) := by
    rw [hTr_ba, addVal_mul hc₁_ne hTrθ_ne]
  have hTr_ba_gt : addVal β < addVal (Algebra.trace K K'' (β * a_star)) := by linarith
  have hTr_ba_lt : addVal (Algebra.trace K K'' (β * a_star)) < addVal β + ε₀ / 4 := by linarith
  -- Step 3: Truncate `β = β_fin + β_tail` and `a_* = a_fin + a_tail` in `L₀^{1/p^∞}`.
  have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have hTr_pos : 0 < ‖Algebra.trace K K'' (β * a_star)‖ := norm_pos_iff.mpr hTr_ba_ne
  let η₁ : ℝ := min ‖β‖ (min (Real.exp (δ : ℝ)) ‖Algebra.trace K K'' (β * a_star)‖)
  have hη₁_pos : 0 < η₁ := lt_min hβ_pos (lt_min (Real.exp_pos _) hTr_pos)
  obtain ⟨β_fin, k₁, hβ_fin_L₀, hβ_diff⟩ := T.approx_L₀_root β hη₁_pos
  have hβ_diff_lt_norm : ‖β - β_fin‖ < ‖β‖ := lt_of_lt_of_le hβ_diff (min_le_left _ _)
  have hβ_diff_lt_exp : ‖β - β_fin‖ < Real.exp (δ : ℝ) :=
    lt_of_lt_of_le hβ_diff ((min_le_right _ _).trans (min_le_left _ _))
  have hβ_diff_lt_Tr : ‖β - β_fin‖ < ‖Algebra.trace K K'' (β * a_star)‖ :=
    lt_of_lt_of_le hβ_diff ((min_le_right _ _).trans (min_le_right _ _))
  have hβ_fin_norm : ‖β_fin‖ = ‖β‖ := by
    have hsub : β_fin = β + -(β - β_fin) := by ring
    have hlt : ‖-(β - β_fin)‖ < ‖β‖ := by rwa [norm_neg]
    rw [hsub, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  have hβ_fin_ne : β_fin ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hβ_fin_norm; exact hβ_pos.ne hβ_fin_norm
  let η₂ : ℝ := min 1 (‖Algebra.trace K K'' (β * a_star)‖ / ‖β‖)
  have hη₂_pos : 0 < η₂ := lt_min zero_lt_one (div_pos hTr_pos hβ_pos)
  obtain ⟨a_fin, k₂, ha_fin_L₀, ha_diff⟩ := T.approx_L₀_root a_star hη₂_pos
  have ha_diff_lt1 : ‖a_star - a_fin‖ < 1 := lt_of_lt_of_le ha_diff (min_le_left _ _)
  have ha_diff_lt_ratio : ‖a_star - a_fin‖ < ‖Algebra.trace K K'' (β * a_star)‖ / ‖β‖ :=
    lt_of_lt_of_le ha_diff (min_le_right _ _)
  have ha_fin_le : ‖a_fin‖ ≤ 1 := by
    have hsub : a_fin = a_star + -(a_star - a_fin) := by ring
    rw [hsub]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha_star_le ?_)
    rw [norm_neg]; exact ha_diff_lt1.le
  -- Prove `‖Tr(β_fin * a_fin)‖ = ‖Tr(β * a_*)‖`!
  have hTr_diff_lt : ‖Algebra.trace K K'' (β * a_star) - Algebra.trace K K'' (β_fin * a_fin)‖ <
      ‖Algebra.trace K K'' (β * a_star)‖ := by
    rw [← map_sub]
    refine (T.norm_trace_le _).trans_lt ?_
    have hsplit : β * a_star - β_fin * a_fin = (β - β_fin) * a_star + β_fin * (a_star - a_fin) := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      calc ‖β - β_fin‖ * ‖a_star‖ ≤ ‖β - β_fin‖ * 1 :=
            mul_le_mul_of_nonneg_left ha_star_le (norm_nonneg _)
        _ = ‖β - β_fin‖ := mul_one _
        _ < ‖Algebra.trace K K'' (β * a_star)‖ := hβ_diff_lt_Tr
    · rw [norm_mul, hβ_fin_norm]
      exact (lt_div_iff₀' hβ_pos).mp ha_diff_lt_ratio
  have hTr_fin_norm : ‖Algebra.trace K K'' (β_fin * a_fin)‖ = ‖Algebra.trace K K'' (β * a_star)‖ := by
    have hsub : Algebra.trace K K'' (β_fin * a_fin) =
        Algebra.trace K K'' (β * a_star) +
          -(Algebra.trace K K'' (β * a_star) - Algebra.trace K K'' (β_fin * a_fin)) := by ring
    have hlt : ‖-(Algebra.trace K K'' (β * a_star) - Algebra.trace K K'' (β_fin * a_fin))‖ <
        ‖Algebra.trace K K'' (β * a_star)‖ := by rwa [norm_neg]
    rw [hsub, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  have hTr_fin_ne : Algebra.trace K K'' (β_fin * a_fin) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hTr_fin_norm; exact hTr_pos.ne hTr_fin_norm
  let v₀ : ℝ := addVal (Algebra.trace K K'' (β_fin * a_fin))
  have hv₀_eq : v₀ = addVal (Algebra.trace K K'' (β * a_star)) := by
    dsimp only [v₀, addVal]; rw [hTr_fin_norm]
  have hv₀_gt : addVal β < v₀ := hv₀_eq ▸ hTr_ba_gt
  have hv₀_lt : v₀ < addVal β + ε₀ / 4 := hv₀_eq ▸ hTr_ba_lt
  -- Step 4: Choose `k₀` with `β_fin^(p^k₀), a_fin^(p^k₀) ∈ L₀` and `p^(k₀+m₀) δ ∈ ℤ`.
  obtain ⟨mδ, aδ, hδ_eq⟩ := hδ
  let k₀ : ℕ := max (max k₁ k₂) aδ
  have hL₀_pow : ∀ {z : K''} {a b : ℕ}, z ^ (p ^ a) ∈ T.L₀ → a ≤ b → z ^ (p ^ b) ∈ T.L₀ := by
    intro z a b hza hab
    have hpow : z ^ (p ^ b) = (z ^ (p ^ a)) ^ (p ^ (b - a)) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hab]
    rw [hpow]
    exact T.L₀.pow_mem hza _
  let β₀ : T.L₀ := ⟨β_fin ^ (p ^ k₀), hL₀_pow hβ_fin_L₀ (le_trans (le_max_left _ _) (le_max_left _ _))⟩
  let a₀ : T.L₀ := ⟨a_fin ^ (p ^ k₀), hL₀_pow ha_fin_L₀ (le_trans (le_max_right _ _) (le_max_left _ _))⟩
  let T₀ : T.K₀ := ⟨Algebra.trace K K'' (β₀.1 * a₀.1), T.trace_mem_K₀ ⟨β₀.1 * a₀.1, T.L₀.mul_mem β₀.2 a₀.2⟩⟩
  have hT₀_eq : T₀.1 = (Algebra.trace K K'' (β_fin * a_fin)) ^ (p ^ k₀) := by
    change Algebra.trace K K'' (β_fin ^ (p ^ k₀) * a_fin ^ (p ^ k₀)) = _
    rw [← mul_pow, trace_pow_char_pow (p := p)]
  have hT₀_ne : T₀.1 ≠ 0 := by
    rw [hT₀_eq]; exact pow_ne_zero _ hTr_fin_ne
  obtain ⟨d₀, hd₀⟩ := T.K₀_val_discrete T₀ hT₀_ne
  -- Note `(d₀ : ℝ) = p^(k₀ + m₀) * v₀`!
  have hd₀_val : (d₀ : ℝ) = (p : ℝ) ^ (k₀ + T.m₀) * v₀ := by
    have h1 : ‖T₀.1‖ = Real.exp (-((p : ℝ) ^ k₀ * v₀)) := by
      rw [hT₀_eq, norm_pow, norm_eq_exp_neg_addVal hTr_fin_ne, ← Real.exp_nat_mul]
      congr 1; dsimp only [v₀]; push_cast; ring
    have h2 := hd₀.symm.trans h1
    have h3 := Real.exp_injective h2
    have hpm₀_pos : (0 : ℝ) < (p : ℝ) ^ T.m₀ := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    rw [neg_div] at h3
    have h4 : (d₀ : ℝ) / (p : ℝ) ^ T.m₀ = (p : ℝ) ^ k₀ * v₀ := neg_inj.mp h3
    have h5 : (d₀ : ℝ) = (p : ℝ) ^ k₀ * v₀ * (p : ℝ) ^ T.m₀ := (div_eq_iff hpm₀_pos.ne').mp h4
    rw [pow_add]
    linarith
  -- Choose `k > k₀` large enough so `(1/2) * ε₀ * p^(k + m₀) - 1 ≥ p * L`!
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨K_big, hK_big⟩ := exists_nat_gt (((p : ℝ) * (L : ℝ) + 1) / (ε₀ / 2))
  let k : ℕ := max (k₀ + 1) K_big
  have hk_gt : k₀ < k := lt_of_lt_of_le (Nat.lt_succ_self k₀) (le_max_left _ _)
  have hk_ge_big : K_big ≤ k := le_max_right _ _
  have hpk_ge_big : ((p : ℝ) * (L : ℝ) + 1) / (ε₀ / 2) < (p : ℝ) ^ (k + T.m₀) := by
    have h1 : (K_big : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_big
    have h2 : (k : ℝ) ≤ (k + T.m₀ : ℕ) := by exact_mod_cast Nat.le_add_right k T.m₀
    have h3 : ((k + T.m₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ (k + T.m₀) := by
      exact_mod_cast (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    linarith
  have hgap_real : (p : ℝ) * (L : ℝ) < (ε₀ / 2) * (p : ℝ) ^ (k + T.m₀) - 1 := by
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < ε₀ / 2)).mp hpk_ge_big
    linarith
  -- Define `β_k`, `a_k`, `T_k`, `M_k`, `D_k`, `B_k` exactly as in `paper.tex` line 599!
  let βk : T.L₀ := ⟨β_fin ^ (p ^ k), hL₀_pow β₀.2 hk_gt.le⟩
  let ak : T.L₀ := ⟨a_fin ^ (p ^ (k - 1)), hL₀_pow a₀.2 (Nat.le_sub_one_of_lt hk_gt)⟩
  have hak_le : ‖ak.1‖ ≤ 1 := by
    change ‖a_fin ^ (p ^ (k - 1))‖ ≤ 1
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ha_fin_le
  have hak_pow_p : ak.1 ^ p = a_fin ^ (p ^ k) := by
    change (a_fin ^ (p ^ (k - 1))) ^ p = a_fin ^ (p ^ k)
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  let Tk : T.K₀ := ⟨Algebra.trace K K'' (βk.1 * ak.1 ^ p),
    T.trace_mem_K₀ ⟨βk.1 * ak.1 ^ p, T.L₀.mul_mem βk.2 (T.L₀.pow_mem ak.2 p)⟩⟩
  have hTk_eq : Tk.1 = T₀.1 ^ (p ^ (k - k₀)) := by
    change Algebra.trace K K'' (β_fin ^ (p ^ k) * ak.1 ^ p) = _
    rw [hak_pow_p, ← mul_pow, hT₀_eq, ← pow_mul, ← pow_add,
      trace_pow_char_pow (p := p), Nat.add_sub_of_le hk_gt.le]
  let Mk : ℤ := -(d₀ * (p : ℤ) ^ (k - k₀))
  have hMk_real : (Mk : ℝ) = -((p : ℝ) ^ (k + T.m₀) * v₀) := by
    dsimp only [Mk]
    push_cast
    rw [hd₀_val]
    have hexp : k₀ + T.m₀ + (k - k₀) = k + T.m₀ := by omega
    calc -((p : ℝ) ^ (k₀ + T.m₀) * v₀ * (p : ℝ) ^ (k - k₀))
        = -((p : ℝ) ^ (k₀ + T.m₀) * (p : ℝ) ^ (k - k₀) * v₀) := by ring
      _ = -((p : ℝ) ^ (k₀ + T.m₀ + (k - k₀)) * v₀) := by rw [← pow_add]
      _ = -((p : ℝ) ^ (k + T.m₀) * v₀) := by rw [hexp]
  have hTk_norm : ‖Tk.1‖ = Real.exp (-((-Mk : ℤ) : ℝ) / (p : ℝ) ^ T.m₀) := by
    rw [hTk_eq, norm_pow, hd₀, ← Real.exp_nat_mul]
    congr 1
    dsimp only [Mk]
    push_cast
    ring
  let Dk : ℤ := mδ * (p : ℤ) ^ (k + T.m₀ - aδ)
  have hDk_real : (Dk : ℝ) = (p : ℝ) ^ (k + T.m₀) * (δ : ℝ) := by
    dsimp only [Dk]
    rw [hδ_eq]
    have ha_le : aδ ≤ k + T.m₀ := le_trans (le_trans (le_max_right _ _) hk_gt.le) (Nat.le_add_right _ _)
    push_cast
    have hpa_ne : (p : ℝ) ^ aδ ≠ 0 := pow_ne_zero aδ hp_pos.ne'
    have hsplit : (p : ℝ) ^ (k + T.m₀) = (p : ℝ) ^ aδ * (p : ℝ) ^ (k + T.m₀ - aδ) := by
      rw [← pow_add, Nat.add_sub_of_le ha_le]
    rw [hsplit]
    field_simp [hpa_ne]
  let Bk : ℤ := ⌈-((p : ℝ) ^ (k + T.m₀) * addVal β)⌉
  have hBk_ge : -((p : ℝ) ^ (k + T.m₀) * addVal β) ≤ (Bk : ℝ) := Int.le_ceil _
  have hBk_lt : (Bk : ℝ) < -((p : ℝ) ^ (k + T.m₀) * addVal β) + 1 := Int.ceil_lt_add_one _
  -- Check `B_k - M_k > 0` (the crucial v5 inequality!) and `(M_k - D_k) - (B_k - M_k) ≥ p * L`!
  have hpkm_pos : (0 : ℝ) < (p : ℝ) ^ (k + T.m₀) := pow_pos hp_pos _
  have hBk_sub_Mk_pos : (0 : ℤ) < Bk - Mk := by
    have hreal : (0 : ℝ) < ((Bk - Mk : ℤ) : ℝ) := by
      push_cast
      rw [hMk_real]
      have : 0 < (p : ℝ) ^ (k + T.m₀) * (v₀ - addVal β) := mul_pos hpkm_pos (sub_pos.mpr hv₀_gt)
      linarith
    exact_mod_cast hreal
  have hgap_int : (p : ℤ) * (L : ℤ) ≤ (Mk - Dk) - (Bk - Mk) := by
    have hreal : ((p : ℤ) * (L : ℤ) : ℝ) < (((Mk - Dk) - (Bk - Mk) : ℤ) : ℝ) := by
      push_cast
      rw [hMk_real, hDk_real]
      have hdiff_v : 2 * (v₀ - addVal β) < ε₀ / 2 := by linarith
      have h1 : (ε₀ / 2) * (p : ℝ) ^ (k + T.m₀) <
          (p : ℝ) ^ (k + T.m₀) * (ε₀ - 2 * (v₀ - addVal β)) := by
        nlinarith
      have h2 : (p : ℝ) ^ (k + T.m₀) * (ε₀ - 2 * (v₀ - addVal β)) - 1 <
          (-( (p : ℝ) ^ (k + T.m₀) * v₀) - (p : ℝ) ^ (k + T.m₀) * (δ : ℝ)) -
            ((Bk : ℝ) - -((p : ℝ) ^ (k + T.m₀) * v₀)) := by
        dsimp only [ε₀]
        linarith
      linarith
    have hlt_int : (p : ℤ) * (L : ℤ) < (Mk - Dk) - (Bk - Mk) := by exact_mod_cast hreal
    exact hlt_int.le
  -- Step 5: Pick `r₁ < ... < r_L` in `(B_k - M_k, M_k - D_k]` prime to `p`!
  obtain ⟨rZ, hrZ_mono, hrZ_prop⟩ :=
    exists_coprime_seq_in_Ioc (p := p) (Bk - Mk) (Mk - Dk) L hgap_int
  let rN : Fin L → ℕ := fun i => (rZ i).toNat
  have hrN_cast : ∀ i : Fin L, (rN i : ℤ) = rZ i := fun i => by
    have hpos : 0 < rZ i := lt_trans hBk_sub_Mk_pos (hrZ_prop i).1
    exact Int.toNat_of_nonneg hpos.le
  have hrN_ge1 : ∀ i : Fin L, 1 ≤ rN i := fun i => by
    have hpos : 0 < rZ i := lt_trans hBk_sub_Mk_pos (hrZ_prop i).1
    have := hrN_cast i
    omega
  have hrN_ndvd : ∀ i : Fin L, ¬ p ∣ rN i := fun i hdvd => by
    have h1 : (p : ℤ) ∣ (rN i : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
    rw [hrN_cast i] at h1
    exact (hrZ_prop i).2.2 h1
  -- Norm of `t₀` is `exp (-1 / p^m₀)`.
  have ht₀_ne : T.t₀.1 ≠ 0 := by
    intro h0
    have hpow := T.t₀_pow
    rw [h0, zero_pow (pow_ne_zero T.m₀ (Fact.out : p.Prime).ne_zero)] at hpow
    have ht_norm := T.norm_t
    rw [← hpow, norm_zero] at ht_norm
    exact (Real.exp_pos (-1)).ne ht_norm
  have hpm₀_pos : (0 : ℝ) < (p : ℝ) ^ T.m₀ := pow_pos hp_pos T.m₀
  have ht₀_norm : ‖T.t₀.1‖ = Real.exp (-(1 : ℝ) / (p : ℝ) ^ T.m₀) := by
    have hpow_eq : ‖T.t₀.1‖ ^ (p ^ T.m₀) = (Real.exp (-(1 : ℝ) / (p : ℝ) ^ T.m₀)) ^ (p ^ T.m₀) := by
      rw [← norm_pow, T.t₀_pow, T.norm_t, ← Real.exp_nat_mul]
      congr 1; push_cast; field_simp [hpm₀_pos.ne']
    have hne0 : p ^ T.m₀ ≠ 0 := pow_ne_zero T.m₀ (Fact.out : p.Prime).ne_zero
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_pow_left₀ hlt (norm_nonneg _) hne0).ne hpow_eq
    · exact (pow_lt_pow_left₀ hgt (Real.exp_pos _).le hne0).ne' hpow_eq
  -- Define `w_i = t₀^(M_k - r_i) ∈ K₀` and `u_i = w_i^(1/p^k) ∈ G_δ ⊆ K`.
  let w : Fin L → T.K₀ := fun i => T.t₀ ^ (Mk - rZ i)
  let u_raw : Fin L → K := fun i => (iterateFrobeniusEquiv K p k).symm (w i).1
  have hu_pow : ∀ i : Fin L, (u_raw i) ^ (p ^ k) = (w i).1 := fun i => by
    have h1 := (iterateFrobeniusEquiv K p k).apply_symm_apply (w i).1
    rw [iterateFrobeniusEquiv_def] at h1
    exact h1
  have hu_mem : ∀ i : Fin L, u_raw i ∈ ballAddSubgroup K (δ : ℝ) := fun i => by
    rw [mem_ballAddSubgroup_iff]
    have hw_norm : ‖(w i).1‖ = Real.exp (-((Mk - rZ i : ℤ) : ℝ) / (p : ℝ) ^ T.m₀) := by
      have hcoe : (w i).1 = T.t₀.1 ^ (Mk - rZ i) := map_zpow₀ T.K₀.subtype T.t₀ (Mk - rZ i)
      rw [hcoe, norm_zpow, ht₀_norm, real_exp_zpow]
      congr 1; ring
    have hu_norm_pow : ‖u_raw i‖ ^ (p ^ k) ≤ (Real.exp (-(δ : ℝ))) ^ (p ^ k) := by
      rw [← norm_pow, hu_pow i, hw_norm, ← Real.exp_nat_mul, Real.exp_le_exp]
      have hge_Dk : Dk ≤ Mk - rZ i := by have := (hrZ_prop i).2.1; omega
      have hge_real : (Dk : ℝ) ≤ ((Mk - rZ i : ℤ) : ℝ) := by exact_mod_cast hge_Dk
      rw [hDk_real] at hge_real
      have hdiv : (p : ℝ) ^ k * (δ : ℝ) ≤ ((Mk - rZ i : ℤ) : ℝ) / (p : ℝ) ^ T.m₀ := by
        rw [le_div_iff₀ hpm₀_pos]
        rw [pow_add] at hge_real
        linarith
      have hneg_div : -(((Mk - rZ i : ℤ) : ℝ)) / (p : ℝ) ^ T.m₀ =
          -(((Mk - rZ i : ℤ) : ℝ) / (p : ℝ) ^ T.m₀) := neg_div _ _
      rw [hneg_div]
      push_cast at hdiv ⊢
      linarith
    by_contra hgt
    push Not at hgt
    have hlt_pow := pow_lt_pow_left₀ hgt (Real.exp_pos _).le
      (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
    exact not_lt_of_ge hu_norm_pow hlt_pow
  let u : Fin L → ballAddSubgroup K (δ : ℝ) := fun i => ⟨u_raw i, hu_mem i⟩
  -- Step 6: Compute the pairing matrix `A i j = pair a_k r_j (β_k * w_i)` via Tate `(R6)`!
  let bw : Fin L → T.L₀ := fun i =>
    ⟨βk.1 * algebraMap K K'' (w i).1, T.L₀.mul_mem βk.2 (T.map_K₀_le_L₀ (w i))⟩
  let A : Fin L → Fin L → ZMod p := fun i j =>
    T.pair ak hak_le (rN j) (hrN_ge1 j) (hrN_ndvd j) (bw i)
  have hβk_norm : ‖βk.1‖ = ‖β‖ ^ (p ^ k) := by
    change ‖β_fin ^ (p ^ k)‖ = ‖β‖ ^ (p ^ k)
    rw [norm_pow, hβ_fin_norm]
  have hTr_βa_bound : ∀ m : ℕ, 1 ≤ m →
      ‖Algebra.trace K K'' (βk.1 * ak.1 ^ (p * m))‖ ≤ Real.exp ((Bk : ℝ) / (p : ℝ) ^ T.m₀) := by
    intro m _
    refine (T.norm_trace_le _).trans ?_
    rw [norm_mul, hβk_norm, norm_pow]
    have h1 : ‖ak.1‖ ^ (p * m) ≤ 1 := pow_le_one₀ (norm_nonneg _) hak_le
    calc ‖β‖ ^ (p ^ k) * ‖ak.1‖ ^ (p * m)
        ≤ ‖β‖ ^ (p ^ k) * 1 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg _) _)
      _ = ‖β‖ ^ (p ^ k) := mul_one _
      _ = Real.exp (-((p : ℝ) ^ k * addVal β)) := by
          rw [norm_eq_exp_neg_addVal hβ, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp ((Bk : ℝ) / (p : ℝ) ^ T.m₀) := by
          rw [Real.exp_le_exp, le_div_iff₀ hpm₀_pos]
          rw [pow_add] at hBk_ge
          linarith
  have hA_compute : ∀ i j : Fin L, i ≤ j →
      A i j = if rZ i = rZ j then (rN j : ZMod p) * T.coeffK₀ Tk (-Mk) else 0 := fun i j hij =>
    tate_pairing_matrix_entry (p := p) T βk ak hak_le Mk Bk hBk_sub_Mk_pos ht₀_norm
      hTr_βa_bound Tk rfl hTk_norm (rZ i) (rZ j) (hrZ_prop i).1 (hrZ_prop j).1
      (hrZ_mono.monotone hij) (rN j) (hrN_cast j) (hrN_ge1 j) (hrN_ndvd j)
  have hA_upper : ∀ i j : Fin L, i < j → A i j = 0 := fun i j hlt => by
    rw [hA_compute i j hlt.le, ite_eq_right_iff.mpr (fun h => ((hrZ_mono hlt).ne h).elim)]
  have hA_diag : ∀ i : Fin L, A i i ≠ 0 := fun i => by
    rw [hA_compute i i le_rfl, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
    have hr_ne : (rN i : ZMod p) ≠ 0 := by
      intro h0
      exact hrN_ndvd i ((ZMod.natCast_eq_zero_iff (rN i) p).mp h0)
    have hc_star_ne : T.coeffK₀ Tk (-Mk) ≠ 0 := T.coeffK₀_leading_ne_zero Tk (-Mk) hTk_norm
    exact mul_ne_zero hr_ne hc_star_ne
  -- Step 7 & 8: Conclude `𝔽_p`-linear independence of `β * u_i` modulo `℘(K'')`!
  refine ⟨u, fun α hwp => ?_⟩
  have hwp_fin : InWP p (∑ i : Fin L,
      algebraMap (ZMod p) K'' (α i) * (β_fin * algebraMap K K'' (u i).1)) := by
    have hdiff_wp : InWP p (∑ i : Fin L,
        algebraMap (ZMod p) K'' (α i) * ((β - β_fin) * algebraMap K K'' (u i).1)) := by
      refine inWP_sum Finset.univ fun i _ => inWP_zmod_mul (α i) ?_
      refine inWP_of_norm_lt_one (p := p) ?_
      rw [norm_mul, T.isom_algebraMap]
      calc ‖β - β_fin‖ * ‖(u i).1‖
          ≤ ‖β - β_fin‖ * Real.exp (-(δ : ℝ)) :=
            mul_le_mul_of_nonneg_left (u i).2 (norm_nonneg _)
        _ < Real.exp (δ : ℝ) * Real.exp (-(δ : ℝ)) :=
            mul_lt_mul_of_pos_right hβ_diff_lt_exp (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsub := inWP_sub hwp hdiff_wp
    have heq : (∑ i : Fin L, algebraMap (ZMod p) K'' (α i) * (β * algebraMap K K'' (u i).1)) -
        (∑ i : Fin L, algebraMap (ZMod p) K'' (α i) * ((β - β_fin) * algebraMap K K'' (u i).1)) =
        ∑ i : Fin L, algebraMap (ZMod p) K'' (α i) * (β_fin * algebraMap K K'' (u i).1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rwa [heq] at hsub
  have hwp_L₀ : InWP p (∑ i : Fin L, algebraMap (ZMod p) K'' (α i) * (bw i).1) := by
    rcases hwp_fin with ⟨y, hy⟩
    refine ⟨y ^ (p ^ k), ?_⟩
    rw [wp_pow_char_pow (p := p), hy]
    have hsum_pow : ∀ (m : ℕ) (g : Fin L → K''),
        (∑ i : Fin L, g i) ^ (p ^ m) = ∑ i : Fin L, (g i) ^ (p ^ m) := by
      intro m
      induction m with
      | zero => intro g; simp
      | succ m ih =>
        intro g
        rw [pow_succ, pow_mul, ih]
        have hstep : ∀ (s : Finset (Fin L)), (∑ i ∈ s, g i ^ p ^ m) ^ p = ∑ i ∈ s, (g i ^ p ^ m) ^ p := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
          | insert a s ha ihs => rw [Finset.sum_insert ha, add_pow_char, ihs, Finset.sum_insert ha]
        rw [hstep Finset.univ]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← pow_mul, ← pow_succ]
    rw [hsum_pow k]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, mul_pow]
    have hα_pow : ∀ m : ℕ, (algebraMap (ZMod p) K'' (α i)) ^ (p ^ m) = algebraMap (ZMod p) K'' (α i) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, pow_mul, ihm, ← map_pow, ZMod.pow_card]
    rw [hα_pow k, ← map_pow, hu_pow i]
  let elemL₀ : Fin L → T.L₀ := fun i =>
    ⟨algebraMap (ZMod p) K'' (α i) * (bw i).1,
      T.L₀.mul_mem (zmod_algebraMap_mem_subfield (p := p) T.L₀ (α i)) (bw i).2⟩
  let sumL₀ : T.L₀ := ∑ i : Fin L, elemL₀ i
  have hsumL₀_val : sumL₀.1 = ∑ i : Fin L, algebraMap (ZMod p) K'' (α i) * (bw i).1 := by
    change (↑(∑ i : Fin L, elemL₀ i) : K'') = _
    simp [elemL₀]
  obtain ⟨zL, hzL⟩ := T.wp_inter_L₀ sumL₀ (hsumL₀_val.symm ▸ hwp_L₀)
  refine linearIndependent_of_lowerTriangular_pairing A hA_upper hA_diag α fun j => ?_
  have hpair0 := T.pair_wp ak hak_le (rN j) (hrN_ge1 j) (hrN_ndvd j) zL
  have heq_sub : (⟨wp p zL.1, T.L₀.sub_mem (T.L₀.pow_mem zL.2 p) zL.2⟩ : T.L₀) = sumL₀ :=
    Subtype.ext hzL
  rw [heq_sub] at hpair0
  rw [map_sum] at hpair0
  have hterm_eq : ∀ i : Fin L,
      T.pair ak hak_le (rN j) (hrN_ge1 j) (hrN_ndvd j) (elemL₀ i) = α i * A i j := fun i =>
    addMonoidHom_zmod_mul (p := p) (T.pair ak hak_le (rN j) (hrN_ge1 j) (hrN_ndvd j)) (α i) (bw i)
  simp_rw [hterm_eq] at hpair0
  exact hpair0

/-- **Lemma 5.3 (`lem:infinite`, Infinite Index / Quotient Form)**:
Under `TateResidueTrace p K K'' t`, for any `β ∈ K''ˣ` and `δ ∈ ℤ[1/p]` with `v(β) + δ < 0`,
the kernel of `u ↦ β u + ℘(K'')` on `G_δ = {u ∈ K : v(u) ≥ δ}` has **infinite index** in `G_δ`! -/
theorem lem_infinite_quotient {K K'' : Type*}
    [NormedField K] [CharP K p] [PerfectField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedField K''] [CharP K'' p] [Algebra K K''] [FiniteDimensional K K'']
    [CompleteSpace K''] [IsUltrametricDist K''] [Algebra (ZMod p) K'']
    {t : K} (T : TateResidueTrace p K K'' t)
    {β : K''} (hβ : β ≠ 0) {δ : ℚ} (hδ : IsZInvP p δ)
    (hneg : addVal β + (δ : ℝ) < 0) :
    Infinite (ballAddSubgroup K (δ : ℝ) ⧸ kernelSubgroup p K K'' β (δ : ℝ)) := by
  by_contra hnotinf
  rw [not_infinite_iff_finite] at hnotinf
  let _ : Fintype (ballAddSubgroup K (δ : ℝ) ⧸ kernelSubgroup p K K'' β (δ : ℝ)) :=
    Fintype.ofFinite _
  let N := Fintype.card (ballAddSubgroup K (δ : ℝ) ⧸ kernelSubgroup p K K'' β (δ : ℝ))
  obtain ⟨u, hu_indep⟩ := lem_infinite_linear_independent (p := p) T hβ hδ hneg (N + 1)
  let f : Fin (N + 1) → ballAddSubgroup K (δ : ℝ) ⧸ kernelSubgroup p K K'' β (δ : ℝ) :=
    fun i => QuotientAddGroup.mk' (kernelSubgroup p K K'' β (δ : ℝ)) (u i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hker : u i - u j ∈ kernelSubgroup p K K'' β (δ : ℝ) := by
      have h1 := (QuotientAddGroup.eq).mp hij
      have h2 := (kernelSubgroup p K K'' β (δ : ℝ)).neg_mem h1
      simpa [sub_eq_add_neg, add_comm] using h2
    rw [mem_kernelSubgroup_iff] at hker
    classical
    let α : Fin (N + 1) → ZMod p := fun k => if k = i then 1 else if k = j then -1 else 0
    have hsum_eq : (∑ k : Fin (N + 1),
        algebraMap (ZMod p) K'' (α k) * (β * algebraMap K K'' (u k).1)) =
        β * algebraMap K K'' (u i - u j).1 := by
      have hsub : (∑ k : Fin (N + 1),
          algebraMap (ZMod p) K'' (α k) * (β * algebraMap K K'' (u k).1)) =
          (β * algebraMap K K'' (u i).1) + -(β * algebraMap K K'' (u j).1) := by
        rw [Finset.sum_eq_add i j hne (fun k _ hk => by simp [α, hk.1, hk.2])
          (fun h => (h (Finset.mem_univ i)).elim) (fun h => (h (Finset.mem_univ j)).elim)]
        simp [α, Ne.symm hne]
      rw [hsub]
      change β * algebraMap K K'' (u i).1 + -(β * algebraMap K K'' (u j).1) =
        β * algebraMap K K'' ((u i).1 - (u j).1)
      rw [map_sub, mul_sub]
      ring
    have hα0 := hu_indep α (hsum_eq.symm ▸ hker) i
    simp [α] at hα0
  have hcard := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_fin] at hcard
  omega

end LemmaInfinite

/-! ## Section 5.4: Theorem 5.4 (`thm:noncover`) — Non-Covering of Open Discs -/

section TheoremNonCover

variable {p : ℕ} [Fact p.Prime]

/-- An analytic function `f = ∑_{n ≥ 0} a_n x^n` on the open disc `{v(x) > r}`
(i.e. `{x : ‖x‖ < Real.exp (-r)}`) over a complete ultrametric field `K''`. -/
structure OpenDiscAnalytic (K'' : Type*) [NormedField K''] (r : ℝ) where
  coeff : ℕ → K''
  tendsto_zero : ∀ ρ : ℝ, r < ρ →
    Tendsto (fun n : ℕ => ‖coeff n‖ * (Real.exp (-ρ)) ^ n) atTop (nhds 0)

/-- Evaluation of an analytic function on `{v(x) > r}` via genuine ultrametric `tsum`. -/
def OpenDiscAnalytic.eval {K'' : Type*} [NormedField K''] {r : ℝ}
    (f : OpenDiscAnalytic K'' r) (x : K'') : K'' :=
  ∑' n : ℕ, f.coeff n * x ^ n

/-- Summability of `∑' n, f.coeff n * x ^ n` for every `x` in the open disc `{‖x‖ < exp (-r)}`. -/
theorem OpenDiscAnalytic.summable_eval {K'' : Type*} [NormedField K''] [CompleteSpace K'']
    [IsUltrametricDist K''] {r : ℝ} (f : OpenDiscAnalytic K'' r) {x : K''}
    (hx : ‖x‖ < Real.exp (-r)) :
    Summable (fun n : ℕ => f.coeff n * x ^ n) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  -- Pick `ρ > r` with `‖x‖ ≤ Real.exp (-ρ)`.
  obtain ⟨ρ, hρ_gt, hx_le⟩ : ∃ ρ : ℝ, r < ρ ∧ ‖x‖ ≤ Real.exp (-ρ) := by
    by_cases hx0 : x = 0
    · exact ⟨r + 1, by linarith, by rw [hx0, norm_zero]; exact (Real.exp_pos _).le⟩
    · refine ⟨addVal x, (norm_lt_exp_neg_iff hx0 r).mp hx, (norm_eq_exp_neg_addVal hx0).le⟩
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (f.tendsto_zero ρ hρ_gt)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx_le n) (norm_nonneg _)

/-- An analytic function `f` on `{v(x) > r}` *splits analytically* if `∃ y` analytic on
`{v(x) > r}` with `℘(y(x)) = f(x)` for all `x` in `{v(x) > r}`. -/
def SplitsAnalytically (p : ℕ) {K'' : Type*} [NormedField K''] {r : ℝ}
    (f : OpenDiscAnalytic K'' r) : Prop :=
  ∃ y : OpenDiscAnalytic K'' r, ∀ x : K'', ‖x‖ < Real.exp (-r) → wp p (y.eval x) = f.eval x

/-- Ultrametric subtraction norm bound: `‖x - y‖ ≤ max ‖x‖ ‖y‖`. -/
theorem norm_sub_le_max_ultra {K'' : Type*} [NormedField K''] [IsUltrametricDist K''] (x y : K'') :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (by rw [norm_neg])

/-- Coefficient formula for `Q ^ p` over any char-`p` commutative ring:
`(Q ^ p).coeff m = if p ∣ m then (Q.coeff (m / p)) ^ p else 0`. -/
theorem poly_coeff_pow_char {R : Type*} [CommRing R] [CharP R p] (Q : Polynomial R) (m : ℕ) :
    (Q ^ p).coeff m = if p ∣ m then (Q.coeff (m / p)) ^ p else 0 := by
  induction Q using Polynomial.induction_on' generalizing m with
  | add P Q ihP ihQ =>
    rw [add_pow_char, Polynomial.coeff_add, ihP, ihQ, Polynomial.coeff_add]
    split_ifs with h
    · rw [add_pow_char]
    · simp
  | monomial n a =>
    rw [Polynomial.monomial_pow, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : n * p = m
    · subst h
      have hdvd : p ∣ n * p := dvd_mul_left p n
      have hdiv : n * p / p = n := Nat.mul_div_cancel n (Fact.out : p.Prime).pos
      simp [hdvd, hdiv]
    · by_cases hdvd : p ∣ m
      · have hne : n ≠ m / p := by
          intro heq
          apply h
          rw [heq, Nat.div_mul_cancel hdvd]
        simp [h, hdvd, hne, zero_pow (Fact.out : p.Prime).ne_zero]
      · simp [h, hdvd]

/-- Polynomial `wp` identity on coefficients. -/
theorem poly_coeff_wp {R : Type*} [CommRing R] [CharP R p] (Q : Polynomial R) (m : ℕ) :
    (wp p Q).coeff m = (if p ∣ m then (Q.coeff (m / p)) ^ p else 0) - Q.coeff m := by
  rw [wp, Polynomial.coeff_sub, poly_coeff_pow_char (p := p)]

/-- Reduced form of an analytic function `f` at radius `ρ > r` (`paper.tex` lines 624–628):
`f = ℘(P) + c + T + R`, where `P, T` are polynomials, `T` is supported on `{n ≥ 1 | p ∤ n}`
with every nonzero term of weight `≤ 0` at `ρ`, and `R` has `R 0 = 0` and strictly positive weight
(uniform bound `≤ θ < 1`) at `ρ`. -/
structure ReducedForm (p : ℕ) {K'' : Type*} [NormedField K''] {r : ℝ}
    (f : OpenDiscAnalytic K'' r) (ρ : ℝ) where
  P : Polynomial K''
  c : K''
  T : Polynomial K''
  R : ℕ → K''
  T_supp : ∀ n : ℕ, T.coeff n ≠ 0 → 1 ≤ n ∧ ¬ p ∣ n ∧ 1 ≤ ‖T.coeff n‖ * (Real.exp (-ρ)) ^ n
  R_zero : R 0 = 0
  R_tendsto : Tendsto (fun n : ℕ => ‖R n‖ * (Real.exp (-ρ)) ^ n) atTop (nhds 0)
  R_bound : ∃ θ : ℝ, θ < 1 ∧ ∀ n : ℕ, 1 ≤ n → ‖R n‖ * (Real.exp (-ρ)) ^ n ≤ θ
  coeff_eq : ∀ n : ℕ, f.coeff n = (wp p P).coeff n + (Polynomial.C c + T).coeff n + R n

/-- Explicit telescoping peeling of a single monomial `a X^(m * p^s)` (`paper.tex` line 624):
`monomial (m * p^s) a = wp p P_mono + monomial m (a^{1/p^s})`. -/
theorem monomial_peeling {K'' : Type*} [NormedField K''] [CharP K'' p] [ExpChar K'' p]
    [PerfectRing K'' p] (a : K'') (m s : ℕ) :
    ∃ P : Polynomial K'',
      Polynomial.monomial (m * p ^ s) a =
        wp p P + Polynomial.monomial m ((iterateFrobeniusEquiv K'' p s).symm a) := by
  cases s with
  | zero =>
    refine ⟨0, ?_⟩
    have h0 : (iterateFrobeniusEquiv K'' p 0).symm a = a := by
      apply (iterateFrobeniusEquiv K'' p 0).injective
      rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_zero_apply]
    simp only [pow_zero, mul_one, wp_zero, zero_add, h0]
  | succ k =>
    let Ptot : Polynomial K'' :=
      ∑ i ∈ Finset.range (k + 1),
        Polynomial.monomial (m * p ^ (k - i)) ((iterateFrobeniusEquiv K'' p (i + 1)).symm a)
    refine ⟨Ptot, ?_⟩
    have : CharP (Polynomial K'') p := Polynomial.charP
    dsimp only [Ptot]
    rw [wp_sum]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        wp p (Polynomial.monomial (m * p ^ (k - i)) ((iterateFrobeniusEquiv K'' p (i + 1)).symm a)) =
          Polynomial.monomial (m * p ^ (k + 1 - i)) ((iterateFrobeniusEquiv K'' p i).symm a) -
            Polynomial.monomial (m * p ^ (k - i)) ((iterateFrobeniusEquiv K'' p (i + 1)).symm a) := by
      intro i hi
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [wp, Polynomial.monomial_pow]
      congr 1
      have hexp : m * p ^ (k - i) * p = m * p ^ (k + 1 - i) := by
        have h1 : k + 1 - i = (k - i) + 1 := by omega
        rw [h1, pow_succ]; ring
      have hval : ((iterateFrobeniusEquiv K'' p (i + 1)).symm a) ^ p =
          (iterateFrobeniusEquiv K'' p i).symm a := by
        apply (iterateFrobeniusEquiv K'' p i).injective
        rw [RingEquiv.apply_symm_apply]
        have h2 : iterateFrobeniusEquiv K'' p i (((iterateFrobeniusEquiv K'' p (i + 1)).symm a) ^ p) =
            iterateFrobeniusEquiv K'' p (i + 1) ((iterateFrobeniusEquiv K'' p (i + 1)).symm a) := by
          simp only [iterateFrobeniusEquiv_def, ← pow_mul, ← pow_succ']
        rw [h2, RingEquiv.apply_symm_apply]
      rw [hexp, hval]
    rw [Finset.sum_congr rfl hterm]
    let F : ℕ → Polynomial K'' := fun i =>
      Polynomial.monomial (m * p ^ (k + 1 - i)) ((iterateFrobeniusEquiv K'' p i).symm a)
    have hterm2 : ∀ i ∈ Finset.range (k + 1),
        Polynomial.monomial (m * p ^ (k + 1 - i)) ((iterateFrobeniusEquiv K'' p i).symm a) -
          Polynomial.monomial (m * p ^ (k - i)) ((iterateFrobeniusEquiv K'' p (i + 1)).symm a) =
        F i - F (i + 1) := by
      intro i _
      dsimp only [F]
      have hsub : k + 1 - (i + 1) = k - i := by omega
      rw [hsub]
    rw [Finset.sum_congr rfl hterm2, Finset.sum_range_sub']
    dsimp only [F]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, mul_one]
    have h0 : (iterateFrobeniusEquiv K'' p 0).symm a = a := by
      apply (iterateFrobeniusEquiv K'' p 0).injective
      rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_zero_apply]
    rw [h0, sub_add_cancel]

/-- **Theorem 5.4, Step 1 (Existence of Reduced Forms at every `ρ > r`)**:
Finite peeling yields `f = ℘(P) + c + T + R` with `c = f.coeff 0`. -/
theorem exists_reduced_form {K'' : Type*} [NormedField K''] [CharP K'' p] [PerfectField K'']
    [CompleteSpace K''] [IsUltrametricDist K''] {r : ℝ} (f : OpenDiscAnalytic K'' r)
    {ρ : ℝ} (hρ : r < ρ) :
    ∃ rf : ReducedForm p f ρ, rf.c = f.coeff 0 := by
  classical
  have : ExpChar K'' p := ExpChar.prime (Fact.out : p.Prime)
  have : PerfectRing K'' p := PerfectField.toPerfectRing p
  have hev := (tendsto_order.mp (f.tendsto_zero ρ hρ)).2 (1 / 2) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let S : Finset ℕ :=
    (Finset.Ico 1 N₀).filter (fun n => 1 ≤ ‖f.coeff n‖ * (Real.exp (-ρ)) ^ n)
  let peelP : ℕ → Polynomial K'' := fun n =>
    let s := n.factorization p
    let m := n / p ^ s
    (monomial_peeling (p := p) (f.coeff n) m s).choose
  let peelT : ℕ → Polynomial K'' := fun n =>
    let s := n.factorization p
    let m := n / p ^ s
    Polynomial.monomial m ((iterateFrobeniusEquiv K'' p s).symm (f.coeff n))
  have hpeel_eq : ∀ n : ℕ, 1 ≤ n →
      Polynomial.monomial n (f.coeff n) = wp p (peelP n) + peelT n := by
    intro n _
    let s := n.factorization p
    let m := n / p ^ s
    have hm_eq : m * p ^ s = n := Nat.div_mul_cancel (Nat.ordProj_dvd n p)
    have h := (monomial_peeling (p := p) (f.coeff n) m s).choose_spec
    have hLHS : Polynomial.monomial (m * p ^ s) (f.coeff n) = Polynomial.monomial n (f.coeff n) := by
      rw [hm_eq]
    rw [← hLHS]
    exact h
  let P : Polynomial K'' := ∑ n ∈ S, peelP n
  let Traw : Polynomial K'' := ∑ n ∈ S, peelT n
  let T : Polynomial K'' :=
    ∑ m ∈ Traw.support.filter (fun m => 1 ≤ ‖Traw.coeff m‖ * (Real.exp (-ρ)) ^ m),
      Polynomial.monomial m (Traw.coeff m)
  let Rextra : Polynomial K'' := Traw - T
  let R : ℕ → K'' := fun n =>
    (if n = 0 ∨ n ∈ S then 0 else f.coeff n) + Rextra.coeff n
  have hTraw_supp : ∀ m : ℕ, Traw.coeff m ≠ 0 → 1 ≤ m ∧ ¬ p ∣ m := by
    intro m hm
    change (Polynomial.lcoeff K'' m) Traw ≠ 0 at hm
    dsimp only [Traw] at hm
    rw [map_sum] at hm
    obtain ⟨n, hnS, hn_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hn_ge1 : 1 ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hnS).1).1
    change (peelT n).coeff m ≠ 0 at hn_ne
    dsimp only [peelT] at hn_ne
    rw [Polynomial.coeff_monomial, Finsupp.single_apply] at hn_ne
    split_ifs at hn_ne with hmeq
    · subst hmeq
      have hpos : 0 < n / p ^ (n.factorization p) := by
        have h1 : (n / p ^ (n.factorization p)) * p ^ (n.factorization p) = n :=
          Nat.div_mul_cancel (Nat.ordProj_dvd n p)
        exact Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_mul] at h1
          exact (Nat.pos_iff_ne_zero.mp hn_ge1) h1.symm
      exact ⟨hpos, Nat.not_dvd_ordCompl (Fact.out : p.Prime) (by omega)⟩
    · exact (hn_ne rfl).elim
  have hT_coeff : ∀ m : ℕ, T.coeff m =
      if 1 ≤ ‖Traw.coeff m‖ * (Real.exp (-ρ)) ^ m then Traw.coeff m else 0 := by
    intro m
    change (Polynomial.lcoeff K'' m) T = _
    dsimp only [T]
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hcond : 1 ≤ ‖Traw.coeff m‖ * (Real.exp (-ρ)) ^ m
    · rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim)]
      by_cases hm0 : Traw.coeff m = 0
      · rw [hm0]
        refine Finset.sum_eq_zero fun k hk => ?_
        split_ifs with hkm
        · subst hkm; exact hm0
        · rfl
      · have hm_mem : m ∈ Traw.support.filter (fun k => 1 ≤ ‖Traw.coeff k‖ * (Real.exp (-ρ)) ^ k) :=
          Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hm0, hcond⟩
        rw [Finset.sum_eq_single m (fun k _ hkm => ite_eq_right_iff.mpr (fun h => (hkm h).elim))
          (fun h => (h hm_mem).elim)]
        simp
    · rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim)]
      refine Finset.sum_eq_zero fun k hk => ?_
      split_ifs with hkm
      · subst hkm
        exact (hcond (Finset.mem_filter.mp hk).2).elim
      · rfl
  have hT_supp : ∀ m : ℕ, T.coeff m ≠ 0 → 1 ≤ m ∧ ¬ p ∣ m ∧ 1 ≤ ‖T.coeff m‖ * (Real.exp (-ρ)) ^ m := by
    intro m hm
    rw [hT_coeff m] at hm
    split_ifs at hm with hcond
    · have h1 := hTraw_supp m hm
      rw [hT_coeff m, ite_eq_left_iff.mpr (fun h => (h hcond).elim)]
      exact ⟨h1.1, h1.2, hcond⟩
    · exact (hm rfl).elim
  have hRextra_coeff : ∀ m : ℕ, Rextra.coeff m =
      if 1 ≤ ‖Traw.coeff m‖ * (Real.exp (-ρ)) ^ m then 0 else Traw.coeff m := by
    intro m
    dsimp only [Rextra]
    rw [Polynomial.coeff_sub, hT_coeff m]
    split_ifs <;> simp
  have hR_zero : R 0 = 0 := by
    dsimp only [R]
    rw [ite_eq_left_iff.mpr (fun h => (h (Or.inl rfl)).elim), zero_add, hRextra_coeff 0]
    have hT0 : Traw.coeff 0 = 0 := by
      by_contra hne; exact Nat.not_succ_le_zero 0 (hTraw_supp 0 hne).1
    simp [hT0]
  have hR_lt1 : ∀ n : ℕ, 1 ≤ n → ‖R n‖ * (Real.exp (-ρ)) ^ n < 1 := by
    intro n hn
    dsimp only [R]
    have h1 : ‖(if n = 0 ∨ n ∈ S then 0 else f.coeff n)‖ * (Real.exp (-ρ)) ^ n < 1 := by
      split_ifs with h
      · simp
      · push Not at h
        by_cases hlt : n < N₀
        · by_contra hge
          push Not at hge
          exact h.2 (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn, hlt⟩, hge⟩)
        · push Not at hlt
          exact (hN₀ n hlt).trans (by norm_num)
    have h2 : ‖Rextra.coeff n‖ * (Real.exp (-ρ)) ^ n < 1 := by
      rw [hRextra_coeff n]
      split_ifs with hge
      · simp
      · exact lt_of_not_ge hge
    calc ‖(if n = 0 ∨ n ∈ S then 0 else f.coeff n) + Rextra.coeff n‖ * (Real.exp (-ρ)) ^ n
        ≤ max ‖(if n = 0 ∨ n ∈ S then 0 else f.coeff n)‖ ‖Rextra.coeff n‖ * (Real.exp (-ρ)) ^ n :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _)
            (pow_nonneg (Real.exp_pos _).le n)
      _ = max (‖(if n = 0 ∨ n ∈ S then 0 else f.coeff n)‖ * (Real.exp (-ρ)) ^ n)
            (‖Rextra.coeff n‖ * (Real.exp (-ρ)) ^ n) :=
          max_mul_of_nonneg _ _ (pow_nonneg (Real.exp_pos _).le n)
      _ < 1 := max_lt h1 h2
  have hR_tendsto : Tendsto (fun n : ℕ => ‖R n‖ * (Real.exp (-ρ)) ^ n) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n =>
        mul_nonneg (norm_nonneg _) (pow_nonneg (Real.exp_pos _).le n)) ?_ (f.tendsto_zero ρ hρ)
    rw [Filter.eventually_atTop]
    refine ⟨Rextra.natDegree + 1, fun n hn => ?_⟩
    have hre0 : Rextra.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    dsimp only [R]
    rw [hre0, add_zero]
    split_ifs
    · simp [mul_nonneg (norm_nonneg _) (pow_nonneg (Real.exp_pos _).le n)]
    · exact le_rfl
  have hR_bound : ∃ θ : ℝ, θ < 1 ∧ ∀ n : ℕ, 1 ≤ n → ‖R n‖ * (Real.exp (-ρ)) ^ n ≤ θ := by
    have hevR := (tendsto_order.mp hR_tendsto).2 (1 / 2) (by norm_num)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hevR
    by_cases hM1 : (Finset.Ico 1 M).Nonempty
    · let θ₀ : ℝ := (Finset.Ico 1 M).sup' hM1 (fun n => ‖R n‖ * (Real.exp (-ρ)) ^ n)
      have hθ₀_lt : θ₀ < 1 := by
        rw [Finset.sup'_lt_iff]
        intro n hn
        exact hR_lt1 n (Finset.mem_Ico.mp hn).1
      refine ⟨max (1 / 2) θ₀, max_lt (by norm_num) hθ₀_lt, fun n hn => ?_⟩
      by_cases hlt : n < M
      · exact le_trans (Finset.le_sup' (f := fun k => ‖R k‖ * (Real.exp (-ρ)) ^ k)
          (Finset.mem_Ico.mpr ⟨hn, hlt⟩)) (le_max_right _ _)
      · push Not at hlt
        exact le_trans (hM n hlt).le (le_max_left _ _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hM1
      refine ⟨1 / 2, by norm_num, fun n hn => ?_⟩
      have hge : M ≤ n := by
        by_contra hlt
        push Not at hlt
        have : n ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨hn, hlt⟩
        rw [hM1] at this
        exact Finset.notMem_empty n this
      exact (hM n hge).le
  have hcoeff_eq : ∀ n : ℕ, f.coeff n = (wp p P).coeff n + (Polynomial.C (f.coeff 0) + T).coeff n + R n := by
    intro n
    have : CharP (Polynomial K'') p := Polynomial.charP
    have hpoly : (∑ k ∈ S, Polynomial.monomial k (f.coeff k)) = wp p P + T + Rextra := by
      dsimp only [P, Rextra]
      rw [wp_sum, add_assoc, add_sub_cancel, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      exact hpeel_eq k (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
    have hc := congrArg (Polynomial.lcoeff K'' n) hpoly
    rw [map_sum] at hc
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_add] at hc
    have hLHS : (∑ k ∈ S, (Polynomial.monomial k (f.coeff k)).coeff n) =
        if n ∈ S then f.coeff n else 0 := by
      simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hnS : n ∈ S
      · rw [ite_eq_left_iff.mpr (fun h => (h hnS).elim),
          Finset.sum_eq_single n (fun k _ hkn => ite_eq_right_iff.mpr (fun h => (hkn h).elim))
            (fun h => (h hnS).elim)]
        simp
      · rw [ite_eq_right_iff.mpr (fun h => (hnS h).elim)]
        refine Finset.sum_eq_zero fun k hk => ?_
        split_ifs with hkn
        · subst hkn; exact (hnS hk).elim
        · rfl
    rw [hLHS] at hc
    have h0nS : 0 ∉ S := fun h0 => by
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h0).1).1
      omega
    rw [Polynomial.coeff_add, Polynomial.coeff_C]
    dsimp only [R]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [h0nS, ↓reduceIte, true_or, zero_add] at hc ⊢
      linear_combination hc
    · by_cases hnS : n ∈ S
      · simp only [hn0, hnS, ↓reduceIte, or_true, zero_add] at hc ⊢
        linear_combination hc
      · simp only [hn0, hnS, ↓reduceIte, or_self, zero_add] at hc ⊢
        linear_combination hc
  exact ⟨⟨P, f.coeff 0, T, R, hT_supp, hR_zero, hR_tendsto, hR_bound, hcoeff_eq⟩, rfl⟩

/-- On `{‖x‖ ≤ exp (-ρ)}`, a reduced form satisfies `f(x) ∈ ℘(K'') ↔ c + T(x) ∈ ℘(K'')`
(`paper.tex` line 632). -/
theorem reduced_form_eval_iff_inWP {K'' : Type*} [NormedField K''] [CharP K'' p]
    [CompleteSpace K''] [IsUltrametricDist K''] {r ρ : ℝ} (hρ : r < ρ)
    {f : OpenDiscAnalytic K'' r} (rf : ReducedForm p f ρ)
    {x : K''} (hx : ‖x‖ ≤ Real.exp (-ρ)) :
    InWP p (f.eval x) ↔ InWP p (rf.c + rf.T.eval x) := by
  have hx_disc : ‖x‖ < Real.exp (-r) := lt_of_le_of_lt hx (Real.exp_lt_exp.mpr (by linarith))
  have hsum_f : Summable (fun n : ℕ => f.coeff n * x ^ n) := f.summable_eval hx_disc
  have hsum_R : Summable (fun n : ℕ => rf.R n * x ^ n) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
      tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) rf.R_tendsto
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx n) (norm_nonneg _)
  have hpoly_tsum : ∀ Q : Polynomial K'', (∑' n : ℕ, Q.coeff n * x ^ n) = Q.eval x := by
    intro Q
    rw [tsum_eq_sum (s := Finset.range (Q.natDegree + 1)) (fun n hn => by
      rw [Finset.mem_range, not_lt] at hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul])]
    rw [Polynomial.eval_eq_sum_range]
  have hsum_poly : ∀ Q : Polynomial K'', Summable (fun n : ℕ => Q.coeff n * x ^ n) := fun Q =>
    summable_of_ne_finset_zero (s := Finset.range (Q.natDegree + 1)) fun n hn => by
      rw [Finset.mem_range, not_lt] at hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have heval_eq : f.eval x = wp p (rf.P.eval x) + (rf.c + rf.T.eval x) + ∑' n : ℕ, rf.R n * x ^ n := by
    unfold OpenDiscAnalytic.eval
    have hfun : (fun n : ℕ => f.coeff n * x ^ n) =
        fun n => ((wp p rf.P).coeff n * x ^ n + (Polynomial.C rf.c + rf.T).coeff n * x ^ n) +
          rf.R n * x ^ n := by
      ext n; rw [rf.coeff_eq n]; ring
    rw [hfun, Summable.tsum_add ((hsum_poly (wp p rf.P)).add (hsum_poly (Polynomial.C rf.c + rf.T))) hsum_R,
      Summable.tsum_add (hsum_poly (wp p rf.P)) (hsum_poly (Polynomial.C rf.c + rf.T)),
      hpoly_tsum, hpoly_tsum]
    simp [wp]
  -- Show `‖∑' n, rf.R n * x ^ n‖ < 1`, hence `∈ ℘(K'')`!
  have hR_wp : InWP p (∑' n : ℕ, rf.R n * x ^ n) := by
    obtain ⟨θ, hθ_lt, hθ_bound⟩ := rf.R_bound
    refine inWP_of_norm_lt_one (p := p) (lt_of_le_of_lt ?_ (max_lt hθ_lt zero_lt_one))
    -- Actually bound directly by `max 0 θ < 1`!
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (le_max_right θ 0) fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [rf.R_zero]
    · rw [norm_mul, norm_pow]
      calc ‖rf.R n‖ * ‖x‖ ^ n
          ≤ ‖rf.R n‖ * (Real.exp (-ρ)) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx n) (norm_nonneg _)
        _ ≤ θ := hθ_bound n (Nat.pos_of_ne_zero hn)
        _ ≤ max θ 0 := le_max_left _ _
  --Wait: let's fix `max θ 0` vs `max_lt`: `max θ 0 < 1`!
  rw [heval_eq]
  have hP_wp : InWP p (wp p (rf.P.eval x)) := ⟨rf.P.eval x, rfl⟩
  constructor
  · intro hf_wp
    have h1 := inWP_sub (inWP_sub hf_wp hR_wp) hP_wp
    have hrew : (wp p (rf.P.eval x) + (rf.c + rf.T.eval x) + ∑' n, rf.R n * x ^ n) -
        (∑' n, rf.R n * x ^ n) - wp p (rf.P.eval x) = rf.c + rf.T.eval x := by ring
    rwa [hrew] at h1
  · intro hcT_wp
    exact inWP_add (inWP_add hP_wp hcT_wp) hR_wp

/-- **Theorem 5.4, Step 2 (Uniqueness of Reduced Forms modulo Strictly Positive Weight at `ρ`)**
(`paper.tex` line 630): if `℘(Q) = T - T' + c'' - R''` with `Q` a polynomial, `T, T'` supported
on `{n ≥ 1 | p ∤ n}`, and `R''` of strictly positive weight at `ρ`, then every term of `T - T'`
has strictly positive weight at `ρ` and `c'' ∈ ℘(K'')`. -/
theorem reduced_form_unique_mod_pos_weight {K'' : Type*} [NormedField K''] [CharP K'' p]
    [IsUltrametricDist K''] {ρ : ℝ}
    {Q T T' : Polynomial K''} {c'' : K''} {R'' : ℕ → K''}
    (hT_supp : ∀ n : ℕ, T.coeff n ≠ 0 → 1 ≤ n ∧ ¬ p ∣ n)
    (hT'_supp : ∀ n : ℕ, T'.coeff n ≠ 0 → 1 ≤ n ∧ ¬ p ∣ n)
    (hR''_zero : R'' 0 = 0)
    (hR''_lt1 : ∀ n : ℕ, 1 ≤ n → ‖R'' n‖ * (Real.exp (-ρ)) ^ n < 1)
    (heq : ∀ m : ℕ, (wp p Q).coeff m = (T - T' + Polynomial.C c'').coeff m - R'' m) :
    (∀ n : ℕ, 1 ≤ n → ¬ p ∣ n → ‖(T - T').coeff n‖ * (Real.exp (-ρ)) ^ n < 1) ∧ InWP p c'' := by
  have hTT'_zero : ∀ m : ℕ, (m = 0 ∨ p ∣ m) → (T - T').coeff m = 0 := by
    intro m hm
    rw [Polynomial.coeff_sub]
    have hT0 : T.coeff m = 0 := by
      by_contra hne
      have h := hT_supp m hne
      rcases hm with rfl | hdvd
      · omega
      · exact h.2 hdvd
    have hT'0 : T'.coeff m = 0 := by
      by_contra hne
      have h := hT'_supp m hne
      rcases hm with rfl | hdvd
      · omega
      · exact h.2 hdvd
    rw [hT0, hT'0, sub_self]
  refine ⟨?_, ?_⟩
  · intro n hn hnd
    by_contra hge
    push Not at hge
    -- Base case `k = 0`: `‖Q.coeff n‖ * exp (-ρ)^n ≥ 1`.
    have hbase : 1 ≤ ‖Q.coeff n‖ * (Real.exp (-ρ)) ^ n := by
      have hmn := heq n
      rw [poly_coeff_wp (p := p), ite_eq_right_iff.mpr (fun h => (hnd h).elim), zero_sub,
        Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h => by omega),
        add_zero] at hmn
      have hQ_eq : -Q.coeff n = (T - T').coeff n + (-R'' n) := by rw [hmn]; ring
      have hR_lt : ‖-R'' n‖ < ‖(T - T').coeff n‖ := by
        rw [norm_neg]
        have hpos : 0 < (Real.exp (-ρ)) ^ n := pow_pos (Real.exp_pos _) n
        have h1 := hR''_lt1 n hn
        nlinarith
      have hQ_norm : ‖Q.coeff n‖ = ‖(T - T').coeff n‖ := by
        rw [← norm_neg (Q.coeff n), hQ_eq,
          IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hR_lt.ne', max_eq_left hR_lt.le]
      rw [hQ_norm]
      exact hge
    -- Inductive step: `∀ k, 1 ≤ ‖Q.coeff (p^k * n)‖ * exp (-ρ)^(p^k * n)`.
    have hind : ∀ k : ℕ, 1 ≤ ‖Q.coeff (p ^ k * n)‖ * (Real.exp (-ρ)) ^ (p ^ k * n) := by
      intro k
      induction k with
      | zero => simpa using hbase
      | succ k ih =>
        let m : ℕ := p ^ (k + 1) * n
        have hm_pos : 1 ≤ m := Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) hn
        have hm_dvd : p ∣ m := by
          dsimp only [m]; rw [pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left p _) n
        have hm_div : m / p = p ^ k * n := by
          dsimp only [m]
          have hrew : p ^ (k + 1) * n = p * (p ^ k * n) := by rw [pow_succ]; ring
          rw [hrew, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
        have hcm := heq m
        rw [poly_coeff_wp (p := p), ite_eq_left_iff.mpr (fun h => (h hm_dvd).elim), hm_div,
          Polynomial.coeff_add, hTT'_zero m (Or.inr hm_dvd), zero_add, Polynomial.coeff_C,
          ite_eq_right_iff.mpr (fun h => by omega), zero_sub] at hcm
        have hQ_eq : Q.coeff m = (Q.coeff (p ^ k * n)) ^ p + R'' m := by
          linear_combination -hcm
        have hpow_ge : 1 ≤ ‖(Q.coeff (p ^ k * n)) ^ p‖ * (Real.exp (-ρ)) ^ m := by
          have hm_exp : (Real.exp (-ρ)) ^ m = ((Real.exp (-ρ)) ^ (p ^ k * n)) ^ p := by
            rw [← pow_mul]; congr 1; dsimp only [m]; rw [pow_succ]; ring
          rw [norm_pow, hm_exp, ← mul_pow]
          exact one_le_pow₀ ih
        have hR_lt : ‖R'' m‖ < ‖(Q.coeff (p ^ k * n)) ^ p‖ := by
          have hpos : 0 < (Real.exp (-ρ)) ^ m := pow_pos (Real.exp_pos _) m
          have h1 := hR''_lt1 m hm_pos
          nlinarith
        have hQm_norm : ‖Q.coeff m‖ = ‖(Q.coeff (p ^ k * n)) ^ p‖ := by
          rw [hQ_eq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hR_lt.ne', max_eq_left hR_lt.le]
        rw [hQm_norm]
        exact hpow_ge
    -- Contradiction: pick `k = Q.natDegree + 1`, so `p^k * n > Q.natDegree` and `Q.coeff (p^k * n) = 0`!
    let k := Q.natDegree + 1
    have hgt : Q.natDegree < p ^ k * n := by
      have h1 : k < p ^ k := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
      have h2 : p ^ k ≤ p ^ k * n := Nat.le_mul_of_pos_right _ hn
      omega
    have h0 := hind k
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, norm_zero, zero_mul] at h0
    linarith
  · -- Constant term `m = 0`: `wp p (Q.coeff 0) = c''`!
    have hc0 := heq 0
    rw [poly_coeff_wp (p := p), ite_eq_left_iff.mpr (fun h => (h (dvd_zero p)).elim),
      Nat.zero_div, Polynomial.coeff_add, hTT'_zero 0 (Or.inl rfl), zero_add,
      Polynomial.coeff_C, ite_eq_left_iff.mpr (fun h => (h rfl).elim), hR''_zero, sub_zero] at hc0
    exact ⟨Q.coeff 0, hc0⟩

/-- **Monotonicity corollary (`paper.tex` line 630)**: if `r < ρ' < ρ` and `rf_ρ.T ≠ 0`, then
`rf_ρ'.T` has a term of STRICTLY NEGATIVE weight at `ρ'` (i.e. `‖coeff n‖ * exp (-ρ')^n > 1`). -/
theorem reduced_form_neg_weight_of_smaller_radius {K'' : Type*} [NormedField K''] [CharP K'' p]
    [IsUltrametricDist K''] {r ρ' ρ : ℝ} (_hr : r < ρ') (hρ' : ρ' < ρ)
    {f : OpenDiscAnalytic K'' r} (rf_ρ : ReducedForm p f ρ) (rf_ρ' : ReducedForm p f ρ')
    (hT_ne : rf_ρ.T ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ ¬ p ∣ n ∧ 1 < ‖rf_ρ'.T.coeff n‖ * (Real.exp (-ρ')) ^ n := by
  have hQ_eq : ∀ m : ℕ, (wp p (rf_ρ.P - rf_ρ'.P)).coeff m =
      (rf_ρ'.T - rf_ρ.T + Polynomial.C (rf_ρ'.c - rf_ρ.c)).coeff m - (rf_ρ.R m - rf_ρ'.R m) := by
    intro m
    have : CharP (Polynomial K'') p := Polynomial.charP
    rw [wp_sub, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C]
    have h1 := rf_ρ.coeff_eq m
    have h2 := rf_ρ'.coeff_eq m
    rw [Polynomial.coeff_add, Polynomial.coeff_C] at h1 h2
    split_ifs at h1 h2 ⊢ <;> linear_combination h2 - h1
  have hRdiff_lt1 : ∀ n : ℕ, 1 ≤ n → ‖rf_ρ.R n - rf_ρ'.R n‖ * (Real.exp (-ρ)) ^ n < 1 := by
    intro n hn
    obtain ⟨θ₁, hθ₁_lt, hθ₁⟩ := rf_ρ.R_bound
    obtain ⟨θ₂, hθ₂_lt, hθ₂⟩ := rf_ρ'.R_bound
    have h1 : ‖rf_ρ.R n‖ * (Real.exp (-ρ)) ^ n < 1 := (hθ₁ n hn).trans_lt hθ₁_lt
    have h2 : ‖rf_ρ'.R n‖ * (Real.exp (-ρ)) ^ n < 1 := by
      have hexp_le : (Real.exp (-ρ)) ^ n ≤ (Real.exp (-ρ')) ^ n :=
        pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) n
      calc ‖rf_ρ'.R n‖ * (Real.exp (-ρ)) ^ n
          ≤ ‖rf_ρ'.R n‖ * (Real.exp (-ρ')) ^ n :=
            mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
        _ ≤ θ₂ := hθ₂ n hn
        _ < 1 := hθ₂_lt
    calc ‖rf_ρ.R n - rf_ρ'.R n‖ * (Real.exp (-ρ)) ^ n
        ≤ max ‖rf_ρ.R n‖ ‖rf_ρ'.R n‖ * (Real.exp (-ρ)) ^ n :=
          mul_le_mul_of_nonneg_right (norm_sub_le_max_ultra _ _)
            (pow_nonneg (Real.exp_pos _).le n)
      _ = max (‖rf_ρ.R n‖ * (Real.exp (-ρ)) ^ n) (‖rf_ρ'.R n‖ * (Real.exp (-ρ)) ^ n) :=
          max_mul_of_nonneg _ _ (pow_nonneg (Real.exp_pos _).le n)
      _ < 1 := max_lt h1 h2
  have huniq := (reduced_form_unique_mod_pos_weight (p := p) (ρ := ρ)
    (fun n hn => ⟨(rf_ρ'.T_supp n hn).1, (rf_ρ'.T_supp n hn).2.1⟩)
    (fun n hn => ⟨(rf_ρ.T_supp n hn).1, (rf_ρ.T_supp n hn).2.1⟩)
    (by simp [rf_ρ.R_zero, rf_ρ'.R_zero]) hRdiff_lt1 hQ_eq).1
  -- Pick `n` with `rf_ρ.T.coeff n ≠ 0`.
  obtain ⟨n, hn_ne⟩ : ∃ n : ℕ, rf_ρ.T.coeff n ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hT_ne
    ext m
    exact hall m
  have ⟨hn_ge1, hn_ndvd, hn_ge⟩ := rf_ρ.T_supp n hn_ne
  have hdiff_lt := huniq n hn_ge1 hn_ndvd
  have hnorm_eq : ‖rf_ρ'.T.coeff n‖ = ‖rf_ρ.T.coeff n‖ := by
    have hsplit : rf_ρ'.T.coeff n = (rf_ρ'.T - rf_ρ.T).coeff n + rf_ρ.T.coeff n := by
      rw [Polynomial.coeff_sub]; ring
    have hlt : ‖(rf_ρ'.T - rf_ρ.T).coeff n‖ < ‖rf_ρ.T.coeff n‖ := by
      have hpos : 0 < (Real.exp (-ρ)) ^ n := pow_pos (Real.exp_pos _) n
      nlinarith
    rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]
  refine ⟨n, hn_ge1, hn_ndvd, ?_⟩
  rw [hnorm_eq]
  have hpos_coeff : 0 < ‖rf_ρ.T.coeff n‖ := norm_pos_iff.mpr hn_ne
  have hexp_lt : (Real.exp (-ρ)) ^ n < (Real.exp (-ρ')) ^ n :=
    pow_lt_pow_left₀ (Real.exp_lt_exp.mpr (by linarith)) (Real.exp_pos _).le (by omega)
  calc (1 : ℝ) ≤ ‖rf_ρ.T.coeff n‖ * (Real.exp (-ρ)) ^ n := hn_ge
    _ < ‖rf_ρ.T.coeff n‖ * (Real.exp (-ρ')) ^ n :=
      mul_lt_mul_of_pos_left hexp_lt hpos_coeff

/-- Formal uniqueness of power-series Artin–Schreier solutions with fixed constant term `y 0`. -/
theorem formal_as_coeff_unique {K'' : Type*} [CommRing K'']
    {y₁ y₂ : ℕ → K''} (h0 : y₁ 0 = y₂ 0)
    (hstep : ∀ n : ℕ, 1 ≤ n →
      (if p ∣ n then (y₁ (n / p)) ^ p else 0) - y₁ n =
      (if p ∣ n then (y₂ (n / p)) ^ p else 0) - y₂ n) :
    ∀ n : ℕ, y₁ n = y₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact h0
    · have h1 := hstep n (Nat.pos_of_ne_zero hn)
      by_cases hdvd : p ∣ n
      · have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (Fact.out : p.Prime).one_lt
        rw [ite_eq_left_iff.mpr (fun h => (h hdvd).elim),
            ite_eq_left_iff.mpr (fun h => (h hdvd).elim), ih (n / p) hlt] at h1
        linear_combination -h1
      · rw [ite_eq_right_iff.mpr (fun h => (hdvd h).elim),
            ite_eq_right_iff.mpr (fun h => (hdvd h).elim), zero_sub, zero_sub] at h1
        exact neg_inj.mp h1

/-- **Theorem 5.4, Step 3 (Splitting Criterion)** (`paper.tex` line 632):
If `f.coeff 0 ∈ ℘(K'')` and `T_{f, ρ} = 0` for every `ρ > r`, then `f` splits analytically on
`{v(x) > r}`! -/
theorem splitsAnalytically_of_all_reduced_zero {K'' : Type*} [NormedField K''] [CharP K'' p]
    [PerfectField K''] [CompleteSpace K''] [IsUltrametricDist K''] {r : ℝ}
    {f : OpenDiscAnalytic K'' r}
    (hc0 : InWP p (f.coeff 0))
    (hTall : ∀ ρ : ℝ, r < ρ → ∃ rf : ReducedForm p f ρ, rf.T = 0) :
    SplitsAnalytically p f := by
  obtain ⟨y₀, hy₀⟩ := hc0
  -- For any `ρ > r`, construct `y_ρ : ℕ → K''` solving `wp` formally with `y_ρ 0 = y₀` and `y_ρ n * exp(-ρ)^n → 0`!
  have hbuild : ∀ ρ : ℝ, r < ρ →
      ∃ y : ℕ → K'',
        y 0 = y₀ ∧
        (∀ n : ℕ, 1 ≤ n → (if p ∣ n then (y (n / p)) ^ p else 0) - y n = f.coeff n) ∧
        Tendsto (fun n : ℕ => ‖y n‖ * (Real.exp (-ρ)) ^ n) atTop (nhds 0) := by
    intro ρ hρ
    obtain ⟨rf, hT0⟩ := hTall ρ hρ
    let c₀ : K'' := y₀ - rf.P.coeff 0
    let z : ℕ → K'' := fun n =>
      if n = 0 then 0
      else - ∑ k ∈ Finset.range (n.factorization p + 1), (rf.R (n / p ^ k)) ^ (p ^ k)
    let y : ℕ → K'' := fun n => (Polynomial.C c₀ + rf.P).coeff n + z n
    have hy0_eq : y 0 = y₀ := by
      dsimp only [y, z, c₀]
      simp
    have hz_step : ∀ n : ℕ, 1 ≤ n →
        (if p ∣ n then (z (n / p)) ^ p else 0) - z n = rf.R n := by
      intro n hn
      have hn0 : n ≠ 0 := by omega
      have hsum_pow : ∀ (s : Finset ℕ) (g : ℕ → K''),
          (∑ k ∈ s, g k) ^ p = ∑ k ∈ s, (g k) ^ p := by
        intro s g
        classical
        induction s using Finset.induction_on with
        | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
      by_cases hdvd : p ∣ n
      · rw [ite_eq_left_iff.mpr (fun h => (h hdvd).elim)]
        have hnp_ne : n / p ≠ 0 := by
          intro h0
          have := Nat.mul_div_cancel' hdvd
          rw [h0, mul_zero] at this; omega
        have hfac : n.factorization p = (n / p).factorization p + 1 := by
          have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
          conv_lhs => rw [← hmul]
          rw [Nat.factorization_mul (Fact.out : p.Prime).ne_zero hnp_ne, Finsupp.add_apply,
            (Fact.out : p.Prime).factorization_self, add_comm]
        dsimp only [z]
        rw [ite_eq_right_iff.mpr (fun h => (hnp_ne h).elim),
            ite_eq_right_iff.mpr (fun h => (hn0 h).elim), hfac]
        have hneg_pow : ∀ a : K'', (-a) ^ p = -(a ^ p) := fun a => by
          have h1 : (-a + a) ^ p = 0 := by rw [neg_add_cancel, zero_pow (Fact.out : p.Prime).ne_zero]
          rw [add_pow_char] at h1
          exact eq_neg_of_add_eq_zero_left h1
        rw [hneg_pow, hsum_pow, Finset.sum_range_succ' (f := fun k => (rf.R (n / p ^ k)) ^ (p ^ k))]
        have hshift : (∑ k ∈ Finset.range ((n / p).factorization p + 1),
            ((rf.R (n / p / p ^ k)) ^ (p ^ k)) ^ p) =
            ∑ k ∈ Finset.range ((n / p).factorization p + 1),
              (rf.R (n / p ^ (k + 1))) ^ (p ^ (k + 1)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.div_div_eq_div_mul, ← pow_succ', ← pow_mul, ← pow_succ]
        rw [hshift]
        simp only [pow_zero, Nat.div_one, pow_one]
        ring
      · rw [ite_eq_right_iff.mpr (fun h => (hdvd h).elim), zero_sub]
        have hfac0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hdvd
        dsimp only [z]
        rw [ite_eq_right_iff.mpr (fun h => (hn0 h).elim), hfac0]
        simp
    have hy_step : ∀ n : ℕ, 1 ≤ n →
        (if p ∣ n then (y (n / p)) ^ p else 0) - y n = f.coeff n := by
      intro n hn
      have h1 : (if p ∣ n then (y (n / p)) ^ p else 0) - y n =
          (wp p (Polynomial.C c₀ + rf.P)).coeff n + ((if p ∣ n then (z (n / p)) ^ p else 0) - z n) := by
        rw [poly_coeff_wp (p := p)]
        dsimp only [y]
        split_ifs with hdvd
        · rw [add_pow_char]; ring
        · ring
      rw [h1, hz_step n hn]
      have : CharP (Polynomial K'') p := Polynomial.charP
      rw [wp_add, Polynomial.coeff_add]
      have hCc0 : (wp p (Polynomial.C c₀)).coeff n = 0 := by
        rw [poly_coeff_wp (p := p)]
        have hn0 : n ≠ 0 := by omega
        split_ifs with hdvd
        · by_cases hnp : n / p = 0
          · exfalso
            have := Nat.mul_div_cancel' hdvd
            rw [hnp, mul_zero] at this; omega
          · rw [Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h => (hnp h).elim),
                Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h => (hn0 h).elim),
                zero_pow (Fact.out : p.Prime).ne_zero, sub_self]
        · rw [Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h => (hn0 h).elim), sub_zero]
      rw [hCc0, zero_add]
      have hfc := rf.coeff_eq n
      rw [hT0, add_zero, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h => by omega), add_zero] at hfc
      exact hfc.symm
    have hz_tendsto : Tendsto (fun n : ℕ => ‖z n‖ * (Real.exp (-ρ)) ^ n) atTop (nhds 0) := by
      obtain ⟨θ, hθ_lt, hθ_bound⟩ := rf.R_bound
      let θ₀ : ℝ := max θ 0
      have hθ₀_nn : 0 ≤ θ₀ := le_max_right _ _
      have hθ₀_lt : θ₀ < 1 := max_lt hθ_lt zero_lt_one
      rw [Metric.tendsto_atTop]
      intro ε hε
      -- Pick `K₁` so `θ₀ ^ (p ^ K₁) < ε`.
      have htend_θ : Tendsto (fun k : ℕ => θ₀ ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀_nn hθ₀_lt
      obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend_θ).2 ε hε)
      -- Pick `M₁` so for all `m ≥ M₁`, `‖rf.R m‖ * exp (-ρ)^m < ε`.
      obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp rf.R_tendsto).2 ε hε)
      refine ⟨max 1 (M₁ * p ^ K₁), fun n hn => ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hn_big : M₁ * p ^ K₁ ≤ n := le_trans (le_max_right _ _) hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (Real.exp_pos _).le n))]
      dsimp only [z]
      rw [ite_eq_right_iff.mpr (fun h => by omega), norm_neg]
      have hterm_lt : ∀ k ∈ Finset.range (n.factorization p + 1),
          ‖(rf.R (n / p ^ k)) ^ (p ^ k)‖ * (Real.exp (-ρ)) ^ n < ε := by
        intro k hk
        have hk_le : k ≤ n.factorization p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpk_dvd : p ^ k ∣ n := dvd_trans (pow_dvd_pow p hk_le) (Nat.ordProj_dvd n p)
        let m : ℕ := n / p ^ k
        have hm_mul : m * p ^ k = n := Nat.div_mul_cancel hpk_dvd
        have hm_ge1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => by
          rw [hm0, zero_mul] at hm_mul
          exact (Nat.pos_iff_ne_zero.mp hn1) hm_mul.symm
        have hnorm_eq : ‖(rf.R m) ^ (p ^ k)‖ * (Real.exp (-ρ)) ^ n =
            (‖rf.R m‖ * (Real.exp (-ρ)) ^ m) ^ (p ^ k) := by
          rw [norm_pow, ← hm_mul, pow_mul, mul_pow]
        rw [hnorm_eq]
        by_cases hk_big : K₁ ≤ k
        · have hpk_ge : K₁ ≤ p ^ k := le_trans hk_big (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
          calc (‖rf.R m‖ * (Real.exp (-ρ)) ^ m) ^ (p ^ k)
              ≤ θ₀ ^ (p ^ k) := pow_le_pow_left₀
                (mul_nonneg (norm_nonneg _) (pow_nonneg (Real.exp_pos _).le m))
                ((hθ_bound m hm_ge1).trans (le_max_left _ _)) _
            _ < ε := hK₁ (p ^ k) hpk_ge
        · push Not at hk_big
          have hm_ge_M1 : M₁ ≤ m := by
            have hpk_le : p ^ k ≤ p ^ K₁ := pow_le_pow_right₀ (Fact.out : p.Prime).one_le hk_big.le
            have h1 : M₁ * p ^ k ≤ M₁ * p ^ K₁ := Nat.mul_le_mul_left M₁ hpk_le
            have h2 : M₁ * p ^ k ≤ m * p ^ k := le_trans h1 (hm_mul.symm ▸ hn_big)
            exact Nat.le_of_mul_le_mul_right h2 (pow_pos (Fact.out : p.Prime).pos k)
          have hRm_lt : ‖rf.R m‖ * (Real.exp (-ρ)) ^ m < ε := hM₁ m hm_ge_M1
          have hRm_le1 : ‖rf.R m‖ * (Real.exp (-ρ)) ^ m ≤ 1 :=
            (hθ_bound m hm_ge1).trans hθ_lt.le
          have hpk_ge1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
          calc (‖rf.R m‖ * (Real.exp (-ρ)) ^ m) ^ (p ^ k)
              ≤ (‖rf.R m‖ * (Real.exp (-ρ)) ^ m) ^ 1 :=
                pow_le_pow_of_le_one (mul_nonneg (norm_nonneg _) (pow_nonneg (Real.exp_pos _).le m))
                  hRm_le1 hpk_ge1
            _ = ‖rf.R m‖ * (Real.exp (-ρ)) ^ m := pow_one _
            _ < ε := hRm_lt
      have hsum_le : ‖∑ k ∈ Finset.range (n.factorization p + 1), (rf.R (n / p ^ k)) ^ (p ^ k)‖ *
          (Real.exp (-ρ)) ^ n < ε := by
        have hpos_exp : 0 < (Real.exp (-ρ)) ^ n := pow_pos (Real.exp_pos _) n
        have hnorm_lt : ‖∑ k ∈ Finset.range (n.factorization p + 1), (rf.R (n / p ^ k)) ^ (p ^ k)‖ <
            ε / (Real.exp (-ρ)) ^ n := by
          obtain ⟨k₀, hk₀_mem, hk₀_le⟩ :=
            IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
              ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
              (fun k => (rf.R (n / p ^ k)) ^ (p ^ k))
          exact lt_of_le_of_lt hk₀_le ((lt_div_iff₀ hpos_exp).mpr (hterm_lt k₀ hk₀_mem))
        exact (lt_div_iff₀ hpos_exp).mp hnorm_lt
      exact hsum_le
    have hy_tendsto : Tendsto (fun n : ℕ => ‖y n‖ * (Real.exp (-ρ)) ^ n) atTop (nhds 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n =>
          mul_nonneg (norm_nonneg _) (pow_nonneg (Real.exp_pos _).le n)) ?_ hz_tendsto
      rw [Filter.eventually_atTop]
      refine ⟨(Polynomial.C c₀ + rf.P).natDegree + 1, fun n hn => ?_⟩
      dsimp only [y]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_add]
    exact ⟨y, hy0_eq, hy_step, hy_tendsto⟩
  -- Pick `y_base` at `ρ₀ = r + 1`; by formal uniqueness, it agrees with `y_ρ` for ALL `ρ > r`!
  obtain ⟨y_base, hy_base0, hy_base_step, _⟩ := hbuild (r + 1) (by linarith)
  have hy_tendsto_all : ∀ ρ : ℝ, r < ρ →
      Tendsto (fun n : ℕ => ‖y_base n‖ * (Real.exp (-ρ)) ^ n) atTop (nhds 0) := by
    intro ρ hρ
    obtain ⟨y_ρ, hy_ρ0, hy_ρ_step, hy_ρ_tendsto⟩ := hbuild ρ hρ
    have heq : y_base = y_ρ := funext fun n =>
      formal_as_coeff_unique (p := p) (hy_base0.trans hy_ρ0.symm)
        (fun m hm => (hy_base_step m hm).trans (hy_ρ_step m hm).symm) n
    rwa [heq]
  let y : OpenDiscAnalytic K'' r := ⟨y_base, hy_tendsto_all⟩
  refine ⟨y, fun x hx => ?_⟩
  have hsum_y : Summable (fun n : ℕ => y.coeff n * x ^ n) := y.summable_eval hx
  have hsum_f : Summable (fun n : ℕ => f.coeff n * x ^ n) := f.summable_eval hx
  have hsum_yp : Summable (fun n : ℕ => (y.coeff n * x ^ n) ^ p) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
      tendsto_zero_iff_norm_tendsto_zero]
    have h0' : Tendsto (fun n : ℕ => y.coeff n * x ^ n) atTop (nhds 0) := by
      have h1 := (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).mp hsum_y
      rwa [Nat.cofinite_eq_atTop] at h1
    have h0 := tendsto_zero_iff_norm_tendsto_zero.mp h0'
    simpa [norm_pow, zero_pow (Fact.out : p.Prime).ne_zero] using h0.pow p
  -- Evaluate `wp p (y.eval x) = (∑' n, (y_n x^n)^p) - (∑' n, y_n x^n)` and reindex by `m = p * n`!
  rw [wp, OpenDiscAnalytic.eval, tsum_pow_char (p := p) hsum_y]
  have hreindex : (∑' n : ℕ, (y.coeff n * x ^ n) ^ p) =
      ∑' m : ℕ, (if p ∣ m then (y.coeff (m / p)) ^ p else 0) * x ^ m := by
    let g : ℕ → K'' := fun m => (if p ∣ m then (y.coeff (m / p)) ^ p else 0) * x ^ m
    have hmul_inj : Function.Injective (fun n : ℕ => p * n) :=
      mul_right_injective₀ (Fact.out : p.Prime).ne_zero
    have houtside : ∀ m : ℕ, m ∉ Set.range (fun n : ℕ => p * n) → g m = 0 := by
      intro m hm
      have hndvd : ¬ p ∣ m := fun ⟨k, hk⟩ => hm ⟨k, hk.symm⟩
      simp [g, hndvd]
    have hg_comp : ∀ n : ℕ, g (p * n) = (y.coeff n * x ^ n) ^ p := fun n => by
      dsimp only [g]
      have hdvd : p ∣ p * n := dvd_mul_right p n
      have hdiv : p * n / p = n := Nat.mul_div_cancel_left n (Fact.out : p.Prime).pos
      rw [ite_eq_left_iff.mpr (fun h => (h hdvd).elim), hdiv, mul_pow, ← pow_mul, mul_comm n p]
    have hhas : HasSum g (∑' n : ℕ, (y.coeff n * x ^ n) ^ p) :=
      (hmul_inj.hasSum_iff houtside).mp (by
        have hcomp : g ∘ (fun n : ℕ => p * n) = fun n => (y.coeff n * x ^ n) ^ p := funext hg_comp
        rw [hcomp]
        exact hsum_yp.hasSum)
    exact hhas.tsum_eq.symm
  rw [hreindex]
  have hsum_g : Summable (fun m : ℕ => (if p ∣ m then (y.coeff (m / p)) ^ p else 0) * x ^ m) := by
    have hadd : (fun m : ℕ => (if p ∣ m then (y.coeff (m / p)) ^ p else 0) * x ^ m) =
        fun m => f.coeff m * x ^ m + y.coeff m * x ^ m := by
      ext m
      rcases eq_or_ne m 0 with rfl | hm
      · simp only [dvd_zero, ↓reduceIte, Nat.zero_div, pow_zero, mul_one]
        change (y_base 0) ^ p = f.coeff 0 + y_base 0
        rw [hy_base0, ← hy₀, wp]; ring
      · have hs := hy_base_step m (Nat.pos_of_ne_zero hm)
        change ((if p ∣ m then (y_base (m / p)) ^ p else 0) : K'') * x ^ m =
          f.coeff m * x ^ m + y_base m * x ^ m
        linear_combination hs * x ^ m
    rw [hadd]
    exact hsum_f.add hsum_y
  rw [← Summable.tsum_sub hsum_g hsum_y]
  unfold OpenDiscAnalytic.eval
  congr 1
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [dvd_zero, ↓reduceIte, Nat.zero_div, pow_zero, mul_one]
    change (y_base 0) ^ p - y_base 0 = f.coeff 0
    rw [hy_base0]; exact hy₀
  · have hs := hy_base_step m (Nat.pos_of_ne_zero hm)
    change (if p ∣ m then (y_base (m / p)) ^ p else 0) * x ^ m - y_base m * x ^ m = f.coeff m * x ^ m
    linear_combination hs * x ^ m

/-- Ultrametric first-order remainder bound for `(1 + u)^n - 1`: `‖(1 + u)^n - 1‖ ≤ ‖u‖`
whenever `‖u‖ ≤ 1`. -/
theorem norm_one_add_pow_sub_one_le {K'' : Type*} [NormedField K''] [IsUltrametricDist K'']
    {u : K''} (hu : ‖u‖ ≤ 1) (n : ℕ) :
    ‖(1 + u) ^ n - 1‖ ≤ ‖u‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1u : ‖1 + u‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max 1 u).trans (max_le (by simp) hu)
    have hsplit : (1 + u) ^ (k + 1) - 1 = ((1 + u) ^ k - 1) * (1 + u) + u := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul]
    calc ‖(1 + u) ^ k - 1‖ * ‖1 + u‖ ≤ ‖u‖ * 1 := mul_le_mul ih h1u (norm_nonneg _) (norm_nonneg _)
      _ = ‖u‖ := mul_one _

/-- Ultrametric second-order remainder bound for `(1 + u)^n - 1 - n * u`:
`‖(1 + u)^n - 1 - n * u‖ ≤ ‖u‖^2` whenever `‖u‖ ≤ 1`. -/
theorem norm_one_add_pow_sub_linear_le {K'' : Type*} [NormedField K''] [IsUltrametricDist K'']
    {u : K''} (hu : ‖u‖ ≤ 1) (n : ℕ) :
    ‖(1 + u) ^ n - 1 - (n : K'') * u‖ ≤ ‖u‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1u : ‖1 + u‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max 1 u).trans (max_le (by simp) hu)
    have hsplit : (1 + u) ^ (k + 1) - 1 - ((k + 1 : ℕ) : K'') * u =
        ((1 + u) ^ k - 1 - (k : K'') * u) * (1 + u) + (k : K'') * u ^ 2 := by
      push_cast; ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖(1 + u) ^ k - 1 - (k : K'') * u‖ * ‖1 + u‖
          ≤ ‖u‖ ^ 2 * 1 := mul_le_mul ih h1u (norm_nonneg _) (sq_nonneg _)
        _ = ‖u‖ ^ 2 := mul_one _
    · rw [norm_mul, norm_pow]
      calc ‖(k : K'')‖ * ‖u‖ ^ 2 ≤ 1 * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (norm_natCast_le_one k) (sq_nonneg _)
        _ = ‖u‖ ^ 2 := one_mul _

/-- Polynomial perturbation expansion `T(x₀(1 + u)) = T(x₀) + β * u + Q(u)`. -/
theorem poly_perturb_expansion {K'' : Type*} [CommRing K''] (T : Polynomial K'') (x₀ u : K'') :
    T.eval (x₀ * (1 + u)) =
      T.eval x₀ +
        (∑ n ∈ T.support, (n : K'') * T.coeff n * x₀ ^ n) * u +
        ∑ n ∈ T.support, T.coeff n * x₀ ^ n * ((1 + u) ^ n - 1 - (n : K'') * u) := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.eval_eq_sum, Polynomial.sum_def,
    Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_pow]
  ring

/-- Polynomial first-order perturbation difference `T(x₀(1 + u)) - T(x₀)`. -/
theorem poly_perturb_diff {K'' : Type*} [CommRing K''] (T : Polynomial K'') (x₀ u : K'') :
    T.eval (x₀ * (1 + u)) - T.eval x₀ =
      ∑ n ∈ T.support, T.coeff n * x₀ ^ n * ((1 + u) ^ n - 1) := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.eval_eq_sum, Polynomial.sum_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_pow]
  ring

/-- **Multi-scale perturbation induction (`paper.tex` lines 636–642)** invoking B. H. Neumann's
coset covering lemma `MVLean.Research.LaurentDecidability.W7R1Completeness.bh_neumann_coset_cover`
and Lemma 5.3 (`lem_infinite_quotient`) at each positive scale `M_ℓ`! -/
theorem multiscale_avoidance {K K'' : Type*}
    [NormedField K] [CharP K p] [PerfectField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedField K''] [CharP K'' p] [Algebra K K''] [FiniteDimensional K K'']
    [CompleteSpace K''] [IsUltrametricDist K''] [Algebra (ZMod p) K'']
    {t : K} (T_tate : TateResidueTrace p K K'' t)
    {J : Type*} [Fintype J]
    (ρ₂ : ℝ) (c : J → K'') (Tpoly : J → Polynomial K'') (M : J → ℝ) (ndom : J → ℕ)
    (hT_dom : ∀ j : J,
      0 < M j ∧ 1 ≤ ndom j ∧ ¬ p ∣ ndom j ∧
      ‖(Tpoly j).coeff (ndom j)‖ * (Real.exp (-ρ₂)) ^ (ndom j) = Real.exp (M j) ∧
      ∀ n ∈ (Tpoly j).support, n ≠ ndom j →
        ‖(Tpoly j).coeff n‖ * (Real.exp (-ρ₂)) ^ n < Real.exp (M j))
    (scales : List ℝ) (hscales_pos : ∀ s ∈ scales, 0 < s)
    (hscales_sorted : scales.Pairwise (· < ·))
    (Mprev : ℝ) (hMprev_nn : 0 ≤ Mprev) (hMprev_lt : ∀ s ∈ scales, Mprev < s)
    (hall_scales : ∀ j : J, M j ≤ Mprev ∨ M j ∈ scales)
    (x₀ : K) (hx₀_norm : ‖x₀‖ = Real.exp (-ρ₂))
    (hx₀_avoid : ∀ j : J, M j ≤ Mprev → ¬ InWP p (c j + (Tpoly j).eval (algebraMap K K'' x₀))) :
    ∃ x : K, ‖x‖ = Real.exp (-ρ₂) ∧
      ∀ j : J, ¬ InWP p (c j + (Tpoly j).eval (algebraMap K K'' x)) := by
  classical
  induction scales generalizing Mprev x₀ with
  | nil =>
    refine ⟨x₀, hx₀_norm, fun j => ?_⟩
    rcases hall_scales j with hle | hmem
    · exact hx₀_avoid j hle
    · simp at hmem
  | cons Mcur rest ih =>
    have hMcur_pos : 0 < Mcur := hscales_pos Mcur List.mem_cons_self
    have hMprev_lt_cur : Mprev < Mcur := hMprev_lt Mcur List.mem_cons_self
    have hrest_gt_cur : ∀ s ∈ rest, Mcur < s := (List.pairwise_cons.mp hscales_sorted).1
    have hrest_sorted : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hscales_sorted).2
    have hmax_lt : max Mprev (Mcur / 2) < Mcur := max_lt hMprev_lt_cur (by linarith)
    -- Pick `δ ∈ ℤ[1/p]` with `max Mprev (Mcur / 2) < δ < Mcur`!
    obtain ⟨δq, hδq, hδ_gt, hδ_lt⟩ := exists_zinvp_in_Ioo (p := p) hmax_lt
    have hδ_gt_prev : Mprev < (δq : ℝ) := lt_of_le_of_lt (le_max_left _ _) hδ_gt
    have hδ_gt_half : Mcur / 2 < (δq : ℝ) := lt_of_le_of_lt (le_max_right _ _) hδ_gt
    have hδ_pos : 0 < (δq : ℝ) := lt_of_le_of_lt hMprev_nn hδ_gt_prev
    -- Active indices at the current scale `M j = Mcur`:
    let S_cur : Finset J := Finset.univ.filter (fun j => M j = Mcur)
    let e_cur : Fin S_cur.card ≃ S_cur := (Fintype.equivFinOfCardEq (Fintype.card_coe S_cur)).symm
    let x₀'' : K'' := algebraMap K K'' x₀
    have hx₀''_norm : ‖x₀''‖ = Real.exp (-ρ₂) := by
      dsimp only [x₀'']; rw [T_tate.isom_algebraMap, hx₀_norm]
    let β : J → K'' := fun j =>
      ∑ n ∈ (Tpoly j).support, (n : K'') * (Tpoly j).coeff n * x₀'' ^ n
    have hβ_norm : ∀ j : J, M j = Mcur → ‖β j‖ = Real.exp Mcur := by
      intro j hjM
      obtain ⟨_, _, hnd, hdom_eq, hdom_strict⟩ := hT_dom j
      rw [hjM] at hdom_eq hdom_strict
      have hdom_mem : ndom j ∈ (Tpoly j).support := by
        rw [Polynomial.mem_support_iff]
        intro h0
        rw [h0, norm_zero, zero_mul] at hdom_eq
        exact (Real.exp_pos Mcur).ne hdom_eq
      have hterm_dom : ‖(ndom j : K'') * (Tpoly j).coeff (ndom j) * x₀'' ^ (ndom j)‖ =
          Real.exp Mcur := by
        rw [norm_mul, norm_mul, norm_natCast_eq_one_of_not_dvd (p := p) hnd, one_mul,
          norm_pow, hx₀''_norm]
        exact hdom_eq
      have hother_lt : ∀ n ∈ (Tpoly j).support.erase (ndom j),
          ‖(n : K'') * (Tpoly j).coeff n * x₀'' ^ n‖ < Real.exp Mcur := by
        intro n hn
        have hne : n ≠ ndom j := (Finset.mem_erase.mp hn).1
        have hmem : n ∈ (Tpoly j).support := (Finset.mem_erase.mp hn).2
        rw [norm_mul, norm_mul, norm_pow, hx₀''_norm]
        calc ‖(n : K'')‖ * ‖(Tpoly j).coeff n‖ * (Real.exp (-ρ₂)) ^ n
            ≤ 1 * ‖(Tpoly j).coeff n‖ * (Real.exp (-ρ₂)) ^ n := by
              have h1 := norm_natCast_le_one (K := K'') n
              have h2 : 0 ≤ ‖(Tpoly j).coeff n‖ * (Real.exp (-ρ₂)) ^ n :=
                mul_nonneg (norm_nonneg _) (pow_nonneg (Real.exp_pos _).le n)
              nlinarith
          _ = ‖(Tpoly j).coeff n‖ * (Real.exp (-ρ₂)) ^ n := by ring
          _ < Real.exp Mcur := hdom_strict n hmem hne
      have hrest_lt : ‖∑ n ∈ (Tpoly j).support.erase (ndom j),
          (n : K'') * (Tpoly j).coeff n * x₀'' ^ n‖ < Real.exp Mcur := by
        rcases ((Tpoly j).support.erase (ndom j)).eq_empty_or_nonempty with hemp | hne
        · rw [hemp, Finset.sum_empty, norm_zero]; exact Real.exp_pos Mcur
        · obtain ⟨n₀, hn₀, hle⟩ :=
            IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
              (fun n => (n : K'') * (Tpoly j).coeff n * x₀'' ^ n)
          exact lt_of_le_of_lt hle (hother_lt n₀ hn₀)
      dsimp only [β]
      rw [← Finset.add_sum_erase _ _ hdom_mem,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hterm_dom]; exact hrest_lt.ne'),
        max_eq_left (by rw [hterm_dom]; exact hrest_lt.le), hterm_dom]
    have hQ_wp : ∀ (j : J), M j = Mcur → ∀ u : ballAddSubgroup K (δq : ℝ),
        InWP p (∑ n ∈ (Tpoly j).support, (Tpoly j).coeff n * x₀'' ^ n *
          ((1 + algebraMap K K'' u.1) ^ n - 1 - (n : K'') * algebraMap K K'' u.1)) := by
      intro j hjM u
      obtain ⟨_, _, _, hdom_eq, hdom_strict⟩ := hT_dom j
      rw [hjM] at hdom_eq hdom_strict
      have hu_norm : ‖algebraMap K K'' u.1‖ ≤ Real.exp (-(δq : ℝ)) := by
        rw [T_tate.isom_algebraMap]; exact u.2
      have hu_le1 : ‖algebraMap K K'' u.1‖ ≤ 1 :=
        hu_norm.trans (Real.exp_le_one_iff.mpr (by linarith))
      refine inWP_of_norm_lt_one (p := p) ?_
      rcases (Tpoly j).support.eq_empty_or_nonempty with hemp | hne
      · rw [hemp, Finset.sum_empty, norm_zero]; exact zero_lt_one
      · obtain ⟨n₀, hn₀, hle⟩ :=
          IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
            (fun n => (Tpoly j).coeff n * x₀'' ^ n *
              ((1 + algebraMap K K'' u.1) ^ n - 1 - (n : K'') * algebraMap K K'' u.1))
        refine lt_of_le_of_lt hle ?_
        rw [norm_mul, norm_mul, norm_pow, hx₀''_norm]
        have hterm_le : ‖(Tpoly j).coeff n₀‖ * (Real.exp (-ρ₂)) ^ n₀ ≤ Real.exp Mcur := by
          by_cases heq : n₀ = ndom j
          · subst heq; exact hdom_eq.le
          · exact (hdom_strict n₀ hn₀ heq).le
        have hrem_le : ‖(1 + algebraMap K K'' u.1) ^ n₀ - 1 - (n₀ : K'') * algebraMap K K'' u.1‖ ≤
            (Real.exp (-(δq : ℝ))) ^ 2 :=
          (norm_one_add_pow_sub_linear_le hu_le1 n₀).trans
            (pow_le_pow_left₀ (norm_nonneg _) hu_norm 2)
        calc ‖(Tpoly j).coeff n₀‖ * (Real.exp (-ρ₂)) ^ n₀ *
              ‖(1 + algebraMap K K'' u.1) ^ n₀ - 1 - (n₀ : K'') * algebraMap K K'' u.1‖
            ≤ Real.exp Mcur * (Real.exp (-(δq : ℝ))) ^ 2 :=
              mul_le_mul hterm_le hrem_le (norm_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (Mcur - 2 * (δq : ℝ)) := by
              rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    let G := ballAddSubgroup K (δq : ℝ)
    let Ksub : Fin S_cur.card → AddSubgroup G := fun idx =>
      kernelSubgroup p K K'' (β (e_cur idx).1) (δq : ℝ)
    let cshift : Fin S_cur.card → G := fun idx =>
      let j := (e_cur idx).1
      if h : ∃ u : G, InWP p (c j + (Tpoly j).eval (x₀'' * (1 + algebraMap K K'' u.1))) then
        h.choose
      else 0
    have hKsub_inf : ∀ idx : Fin S_cur.card, Infinite (G ⧸ Ksub idx) := by
      intro idx
      let j := (e_cur idx).1
      have hjM : M j = Mcur := (Finset.mem_filter.mp (e_cur idx).2).2
      have hβn := hβ_norm j hjM
      have hβ_ne : β j ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hβn; exact (Real.exp_pos Mcur).ne hβn
      have hβ_val : addVal (β j) = -Mcur := by
        have h1 : ‖β j‖ = Real.exp (-(-Mcur)) := by simpa using hβn
        exact ((norm_eq_exp_neg_iff (-Mcur)).mp h1).2
      have hneg : addVal (β j) + (δq : ℝ) < 0 := by rw [hβ_val]; linarith
      exact lem_infinite_quotient (p := p) T_tate hβ_ne hδq hneg
    -- **B. H. Neumann's Coset Covering Lemma** (imported directly from `W7R1Completeness`!)
    obtain ⟨u_good, hu_good⟩ :=
      MVLean.Research.LaurentDecidability.W7R1Completeness.bh_neumann_coset_cover Ksub cshift hKsub_inf
    let x₁ : K := x₀ * (1 + u_good.1)
    have h1u_norm : ‖(1 : K) + u_good.1‖ = 1 := by
      have hu_lt1 : ‖u_good.1‖ < ‖(1 : K)‖ := by
        rw [norm_one]
        exact lt_of_le_of_lt u_good.2 (Real.exp_lt_one_iff.mpr (by linarith))
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hu_lt1.ne', max_eq_left hu_lt1.le, norm_one]
    have hx₁_norm : ‖x₁‖ = Real.exp (-ρ₂) := by
      dsimp only [x₁]; rw [norm_mul, hx₀_norm, h1u_norm, mul_one]
    have hx₁_avoid : ∀ j : J, M j ≤ Mcur →
        ¬ InWP p (c j + (Tpoly j).eval (algebraMap K K'' x₁)) := by
      intro j hjle hwp
      have hx₁_map : algebraMap K K'' x₁ = x₀'' * (1 + algebraMap K K'' u_good.1) := by
        dsimp only [x₁, x₀'']; rw [map_mul, map_add, map_one]
      rw [hx₁_map] at hwp
      rcases lt_or_eq_of_le hjle with hjlt | hjM
      · -- Case `M j < Mcur`: then `M j ≤ Mprev`, and `T_j(x₁) - T_j(x₀) ∈ 𝔪_{K''} ⊆ ℘(K'')`!
        have hj_prev : M j ≤ Mprev := by
          rcases hall_scales j with hle | hmem
          · exact hle
          · rcases List.mem_cons.mp hmem with heq | hrest
            · linarith
            · linarith [hrest_gt_cur (M j) hrest]
        obtain ⟨_, _, _, hdom_eq, hdom_strict⟩ := hT_dom j
        have hu_norm : ‖algebraMap K K'' u_good.1‖ ≤ Real.exp (-(δq : ℝ)) := by
          rw [T_tate.isom_algebraMap]; exact u_good.2
        have hu_le1 : ‖algebraMap K K'' u_good.1‖ ≤ 1 :=
          hu_norm.trans (Real.exp_le_one_iff.mpr (by linarith))
        have hdiff_wp : InWP p ((Tpoly j).eval (x₀'' * (1 + algebraMap K K'' u_good.1)) -
            (Tpoly j).eval x₀'') := by
          rw [poly_perturb_diff]
          refine inWP_of_norm_lt_one (p := p) ?_
          rcases (Tpoly j).support.eq_empty_or_nonempty with hemp | hne
          · rw [hemp, Finset.sum_empty, norm_zero]; exact zero_lt_one
          · obtain ⟨n₀, hn₀, hle⟩ :=
              IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
                (fun n => (Tpoly j).coeff n * x₀'' ^ n * ((1 + algebraMap K K'' u_good.1) ^ n - 1))
            refine lt_of_le_of_lt hle ?_
            rw [norm_mul, norm_mul, norm_pow, hx₀''_norm]
            have hterm_le : ‖(Tpoly j).coeff n₀‖ * (Real.exp (-ρ₂)) ^ n₀ ≤ Real.exp (M j) := by
              by_cases heq : n₀ = ndom j
              · subst heq; exact hdom_eq.le
              · exact (hdom_strict n₀ hn₀ heq).le
            have h1u_le : ‖(1 + algebraMap K K'' u_good.1) ^ n₀ - 1‖ ≤ Real.exp (-(δq : ℝ)) :=
              (norm_one_add_pow_sub_one_le hu_le1 n₀).trans hu_norm
            calc ‖(Tpoly j).coeff n₀‖ * (Real.exp (-ρ₂)) ^ n₀ *
                  ‖(1 + algebraMap K K'' u_good.1) ^ n₀ - 1‖
                ≤ Real.exp (M j) * Real.exp (-(δq : ℝ)) :=
                  mul_le_mul hterm_le h1u_le (norm_nonneg _) (Real.exp_pos _).le
              _ = Real.exp (M j - (δq : ℝ)) := by rw [← Real.exp_add]; rfl
              _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hwp0 := inWP_sub hwp hdiff_wp
        have hrew : (c j + (Tpoly j).eval (x₀'' * (1 + algebraMap K K'' u_good.1))) -
            ((Tpoly j).eval (x₀'' * (1 + algebraMap K K'' u_good.1)) - (Tpoly j).eval x₀'') =
            c j + (Tpoly j).eval x₀'' := by ring
        rw [hrew] at hwp0
        exact hx₀_avoid j hj_prev hwp0
      · -- Case `M j = Mcur`: `u_good - cshift idx ∈ Ksub idx`, contradicting `hu_good idx`!
        let jS : S_cur := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjM⟩⟩
        let idx : Fin S_cur.card := e_cur.symm jS
        have heidx : (e_cur idx).1 = j := by simp [idx, jS]
        have hex : ∃ u : G, InWP p (c j + (Tpoly j).eval (x₀'' * (1 + algebraMap K K'' u.1))) :=
          ⟨u_good, hwp⟩
        have hcshift_wp : InWP p (c j + (Tpoly j).eval (x₀'' * (1 + algebraMap K K'' (cshift idx).1))) := by
          have h1 : ∃ u : G, InWP p (c (e_cur idx).1 +
              (Tpoly (e_cur idx).1).eval (x₀'' * (1 + algebraMap K K'' u.1))) := by
            simpa [heidx] using hex
          have hcs : cshift idx = h1.choose := by
            dsimp only [cshift]
            simp only [h1, ↓reduceDIte]
          rw [hcs]
          simpa [heidx] using h1.choose_spec
        -- Subtracting the two expansions eliminates `c j + T_j(x₀'')` and `Q_j ∈ ℘(K'')`, leaving `β_j * (u_good - cshift idx) ∈ ℘(K'')`!
        have hexp_good : InWP p (c j + (Tpoly j).eval x₀'' + β j * algebraMap K K'' u_good.1) := by
          rw [poly_perturb_expansion] at hwp
          have hsub := inWP_sub hwp (hQ_wp j hjM u_good)
          have hrew : (c j + ((Tpoly j).eval x₀'' + β j * algebraMap K K'' u_good.1 +
              ∑ n ∈ (Tpoly j).support, (Tpoly j).coeff n * x₀'' ^ n *
                ((1 + algebraMap K K'' u_good.1) ^ n - 1 - (n : K'') * algebraMap K K'' u_good.1))) -
              (∑ n ∈ (Tpoly j).support, (Tpoly j).coeff n * x₀'' ^ n *
                ((1 + algebraMap K K'' u_good.1) ^ n - 1 - (n : K'') * algebraMap K K'' u_good.1)) =
              c j + (Tpoly j).eval x₀'' + β j * algebraMap K K'' u_good.1 := by ring
          rwa [hrew] at hsub
        have hexp_shift : InWP p (c j + (Tpoly j).eval x₀'' + β j * algebraMap K K'' (cshift idx).1) := by
          rw [poly_perturb_expansion] at hcshift_wp
          have hsub := inWP_sub hcshift_wp (hQ_wp j hjM (cshift idx))
          have hrew : (c j + ((Tpoly j).eval x₀'' + β j * algebraMap K K'' (cshift idx).1 +
              ∑ n ∈ (Tpoly j).support, (Tpoly j).coeff n * x₀'' ^ n *
                ((1 + algebraMap K K'' (cshift idx).1) ^ n - 1 - (n : K'') * algebraMap K K'' (cshift idx).1))) -
              (∑ n ∈ (Tpoly j).support, (Tpoly j).coeff n * x₀'' ^ n *
                ((1 + algebraMap K K'' (cshift idx).1) ^ n - 1 - (n : K'') * algebraMap K K'' (cshift idx).1)) =
              c j + (Tpoly j).eval x₀'' + β j * algebraMap K K'' (cshift idx).1 := by ring
          rwa [hrew] at hsub
        have hker_wp := inWP_sub hexp_good hexp_shift
        have hker_rew : (c j + (Tpoly j).eval x₀'' + β j * algebraMap K K'' u_good.1) -
            (c j + (Tpoly j).eval x₀'' + β j * algebraMap K K'' (cshift idx).1) =
            β j * algebraMap K K'' (u_good - cshift idx).1 := by
          change _ = β j * algebraMap K K'' (u_good.1 - (cshift idx).1)
          rw [map_sub, mul_sub]; ring
        rw [hker_rew] at hker_wp
        apply hu_good idx
        change InWP p (β (e_cur idx).1 * algebraMap K K'' (u_good - cshift idx).1)
        rwa [heidx]
    -- Advance induction to `rest` with `Mprev := Mcur` and `x₀ := x₁`!
    have hall_rest : ∀ j : J, M j ≤ Mcur ∨ M j ∈ rest := fun j => by
      rcases hall_scales j with hle | hmem
      · exact Or.inl (hle.trans hMprev_lt_cur.le)
      · rcases List.mem_cons.mp hmem with heq | hrest
        · exact Or.inl heq.le
        · exact Or.inr hrest
    exact ih (fun s hs => hscales_pos s (List.mem_cons_of_mem Mcur hs)) hrest_sorted
      Mcur hMcur_pos.le hrest_gt_cur hall_rest x₁ hx₁_norm hx₁_avoid

/-- **Theorem 5.4 (`thm:noncover` — Non-Covering of Open Discs over `K'' / 𝔽̂₀`)**
(`paper.tex` lines 619–642):
Let `K'' / K` be a finite extension with `TateResidueTrace p K K'' t`, `r ∈ ℤ[1/p]`, and
`f₁, ..., f_N` analytic on `{v(x) > r}` over `K''`. If every `x ∈ K` with `v(x) > r` satisfies
`f_j(x) ∈ ℘(K'')` for some `j`, then some `f_j` splits analytically on `{v(x) > r}`! -/
theorem thm_noncover {K K'' : Type*}
    [NormedField K] [CharP K p] [PerfectField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedField K''] [CharP K'' p] [Algebra K K''] [FiniteDimensional K K'']
    [CompleteSpace K''] [IsUltrametricDist K''] [Algebra (ZMod p) K'']
    {t : K} (T_tate : TateResidueTrace p K K'' t)
    {r : ℝ} {N : ℕ} (f : Fin N → OpenDiscAnalytic K'' r)
    (hcover : ∀ x : K, ‖x‖ < Real.exp (-r) → ∃ j : Fin N, InWP p ((f j).eval (algebraMap K K'' x))) :
    ∃ j : Fin N, SplitsAnalytically p (f j) := by
  classical
  have : Algebra.IsAlgebraic K K'' := Algebra.IsAlgebraic.of_finite K K''
  have : PerfectField K'' := Algebra.IsAlgebraic.perfectField K
  by_contra hnosplit
  push Not at hnosplit
  -- Partition `Fin N` into `J_B = {j | ∀ ρ > r, ∀ rf : ReducedForm p (f j) ρ, rf.T = 0}` and `J_act = J_Bᶜ`!
  let isJB : Fin N → Prop := fun j => ∀ ρ : ℝ, r < ρ → ∃ rf : ReducedForm p (f j) ρ, rf.T = 0
  -- Every `j` in `J_B` has `f_j(0) ∉ ℘(K'')` and covers NOTHING on `{‖x‖ < exp (-r)}`!
  have hJB_uncov : ∀ j : Fin N, isJB j → ∀ x : K, ‖x‖ < Real.exp (-r) →
      ¬ InWP p ((f j).eval (algebraMap K K'' x)) := by
    intro j hjB x hx
    have hc0_not : ¬ InWP p ((f j).coeff 0) := fun hc0 =>
      hnosplit j (splitsAnalytically_of_all_reduced_zero (p := p) hc0 hjB)
    by_cases hx0 : x = 0
    · subst hx0
      have hev0 : (f j).eval (algebraMap K K'' 0) = (f j).coeff 0 := by
        rw [map_zero, OpenDiscAnalytic.eval,
          tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
        simp
      rwa [hev0]
    · have hρ_gt : r < addVal x := (norm_lt_exp_neg_iff hx0 r).mp hx
      obtain ⟨rf, hrf_c⟩ := exists_reduced_form (p := p) (f j) hρ_gt
      obtain ⟨rf0, hrf0_T⟩ := hjB (addVal x) hρ_gt
      -- Compare `rf` and `rf0` at `ρ = addVal x`: uniqueness gives `rf.T = 0` (every term has weight < 1 yet ≥ 1) and `rf0.c - rf.c ∈ ℘(K'')`!
      have hQ_eq : ∀ m : ℕ, (wp p (rf.P - rf0.P)).coeff m =
          (rf0.T - rf.T + Polynomial.C (rf0.c - rf.c)).coeff m - (rf.R m - rf0.R m) := by
        intro m
        have : CharP (Polynomial K'') p := Polynomial.charP
        rw [wp_sub, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C]
        have h1 := rf.coeff_eq m
        have h2 := rf0.coeff_eq m
        rw [Polynomial.coeff_add, Polynomial.coeff_C] at h1 h2
        split_ifs at h1 h2 ⊢ <;> linear_combination h2 - h1
      have hRdiff_lt1 : ∀ n : ℕ, 1 ≤ n → ‖rf.R n - rf0.R n‖ * (Real.exp (-addVal x)) ^ n < 1 := by
        intro n hn
        obtain ⟨θ₁, hθ₁_lt, hθ₁⟩ := rf.R_bound
        obtain ⟨θ₂, hθ₂_lt, hθ₂⟩ := rf0.R_bound
        calc ‖rf.R n - rf0.R n‖ * (Real.exp (-addVal x)) ^ n
            ≤ max ‖rf.R n‖ ‖rf0.R n‖ * (Real.exp (-addVal x)) ^ n :=
              mul_le_mul_of_nonneg_right (norm_sub_le_max_ultra _ _)
                (pow_nonneg (Real.exp_pos _).le n)
          _ = max (‖rf.R n‖ * (Real.exp (-addVal x)) ^ n) (‖rf0.R n‖ * (Real.exp (-addVal x)) ^ n) :=
              max_mul_of_nonneg _ _ (pow_nonneg (Real.exp_pos _).le n)
          _ < 1 := max_lt ((hθ₁ n hn).trans_lt hθ₁_lt) ((hθ₂ n hn).trans_lt hθ₂_lt)
      have huniq := reduced_form_unique_mod_pos_weight (p := p) (ρ := addVal x)
        (fun n hn => ⟨(rf0.T_supp n hn).1, (rf0.T_supp n hn).2.1⟩)
        (fun n hn => ⟨(rf.T_supp n hn).1, (rf.T_supp n hn).2.1⟩)
        (by simp [rf.R_zero, rf0.R_zero]) hRdiff_lt1 hQ_eq
      have hrf0_c_not : ¬ InWP p rf0.c := fun hwp_c => by
        have h1 := inWP_sub hwp_c huniq.2
        have hrew : rf0.c - (rf0.c - rf.c) = (f j).coeff 0 := by rw [hrf_c]; ring
        rw [hrew] at h1
        exact hc0_not h1
      have hx_le : ‖algebraMap K K'' x‖ ≤ Real.exp (-addVal x) := by
        rw [T_tate.isom_algebraMap, norm_eq_exp_neg_addVal hx0]
      rw [reduced_form_eval_iff_inWP (p := p) hρ_gt rf0 hx_le, hrf0_T, Polynomial.eval_zero, add_zero]
      exact hrf0_c_not
  -- Let `J_act := Finset.univ.filter (fun j : Fin N => ¬ isJB j)`.
  let J_act : Finset (Fin N) := Finset.univ.filter (fun j => ¬ isJB j)
  by_cases hJempty : J_act = ∅
  · -- If `J_act = ∅`, then `x = 0` is uncovered!
    have h0_lt : ‖(0 : K)‖ < Real.exp (-r) := by rw [norm_zero]; exact Real.exp_pos _
    obtain ⟨j, hj⟩ := hcover 0 h0_lt
    have hjB : isJB j := by
      by_contra hnotB
      have hmem : j ∈ J_act := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnotB⟩
      rw [hJempty] at hmem
      exact Finset.notMem_empty j hmem
    exact hJB_uncov j hjB 0 h0_lt hj
  -- Otherwise `J_act` is nonempty!
  have hJne : J_act.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJempty
  -- For each `j ∈ J_act`, pick `ρ'_j > r` and a reduced form `rf'_j` at `ρ'_j` with `T ≠ 0`.
  have hact_witness : ∀ j ∈ J_act, ∃ ρ' : ℝ, r < ρ' ∧ ∃ rf : ReducedForm p (f j) ρ', rf.T ≠ 0 := by
    intro j hj
    have hnotB : ¬ isJB j := (Finset.mem_filter.mp hj).2
    dsimp only [isJB] at hnotB
    push Not at hnotB
    obtain ⟨ρ', hρ', hTne⟩ := hnotB
    obtain ⟨rf, _⟩ := exists_reduced_form (p := p) (f j) hρ'
    exact ⟨ρ', hρ', rf, hTne rf⟩
  let ρ'_fn : J_act → ℝ := fun j => (hact_witness j.1 j.2).choose
  have hρ'_gt : ∀ j : J_act, r < ρ'_fn j := fun j => (hact_witness j.1 j.2).choose_spec.1
  let ρ'_min : ℝ := (Finset.univ : Finset J_act).inf' (by
    rcases hJne with ⟨j, hj⟩; exact ⟨⟨j, hj⟩, Finset.mem_univ _⟩) ρ'_fn
  have hr_lt_min : r < ρ'_min := by
    rw [Finset.lt_inf'_iff]
    intro j _
    exact hρ'_gt j
  -- Pick `ρ₁ ∈ (r, ρ'_min) ∩ ℤ[1/p]`.
  obtain ⟨ρ₁q, _, hρ₁_gt, hρ₁_lt_min⟩ := exists_zinvp_in_Ioo (p := p) hr_lt_min
  let ρ₁ : ℝ := (ρ₁q : ℝ)
  -- Take reduced forms `rf₁ j` at `ρ₁` for every `j : J_act`; by monotonicity each `T_j` has a term of strictly negative weight at `ρ₁`!
  let rf₁ : (j : J_act) → ReducedForm p (f j.1) ρ₁ := fun j =>
    (exists_reduced_form (p := p) (f j.1) hρ₁_gt).choose
  have hneg_at_ρ₁ : ∀ j : J_act,
      ∃ n : ℕ, 1 ≤ n ∧ ¬ p ∣ n ∧ 1 < ‖(rf₁ j).T.coeff n‖ * (Real.exp (-ρ₁)) ^ n := by
    intro j
    have hρ₁_lt : ρ₁ < ρ'_fn j := lt_of_lt_of_le hρ₁_lt_min (Finset.inf'_le ρ'_fn (Finset.mem_univ j))
    obtain ⟨rf', hT'ne⟩ := (hact_witness j.1 j.2).choose_spec.2
    exact reduced_form_neg_weight_of_smaller_radius (p := p) hρ₁_gt hρ₁_lt rf' (rf₁ j) hT'ne
  -- For each `j : J_act`, pick a witness exponent `n₁ j` with `1 < ‖(rf₁ j).T.coeff (n₁ j)‖ * exp (-ρ₁)^(n₁ j)`,
  -- and compute an explicit `ε_j > 0` such that `1 < ‖coeff (n₁ j)‖ * exp (-ρ)^(n₁ j)` for ALL `ρ < ρ₁ + ε_j`!
  let n₁ : J_act → ℕ := fun j => (hneg_at_ρ₁ j).choose
  have hn₁_spec : ∀ j : J_act,
      1 ≤ n₁ j ∧ ¬ p ∣ n₁ j ∧ 1 < ‖(rf₁ j).T.coeff (n₁ j)‖ * (Real.exp (-ρ₁)) ^ (n₁ j) :=
    fun j => (hneg_at_ρ₁ j).choose_spec
  let ε_fn : J_act → ℝ := fun j =>
    Real.log (‖(rf₁ j).T.coeff (n₁ j)‖ * (Real.exp (-ρ₁)) ^ (n₁ j)) / (n₁ j : ℝ)
  have hε_pos : ∀ j : J_act, 0 < ε_fn j := fun j => by
    have hspec := hn₁_spec j
    have hlog : 0 < Real.log (‖(rf₁ j).T.coeff (n₁ j)‖ * (Real.exp (-ρ₁)) ^ (n₁ j)) :=
      Real.log_pos hspec.2.2
    have hn_pos : (0 : ℝ) < (n₁ j : ℝ) := by exact_mod_cast hspec.1
    exact div_pos hlog hn_pos
  let ε : ℝ := (Finset.univ : Finset J_act).inf' (by
    rcases hJne with ⟨j, hj⟩; exact ⟨⟨j, hj⟩, Finset.mem_univ _⟩) ε_fn
  have hε_gt0 : 0 < ε := by
    rw [Finset.lt_inf'_iff]; intro j _; exact hε_pos j
  -- Collect the finite set `F_bad` of equal-weight crossing radii `(log ‖a_{n1}‖ - log ‖a_{n2}‖) / (n1 - n2)`!
  let badPair : J_act → ℕ × ℕ → ℝ := fun j pair =>
    (Real.log ‖(rf₁ j).T.coeff pair.1‖ - Real.log ‖(rf₁ j).T.coeff pair.2‖) /
      ((pair.1 : ℝ) - (pair.2 : ℝ))
  let F_bad : Finset ℝ :=
    (Finset.univ : Finset J_act).biUnion fun j =>
      ((rf₁ j).T.support ×ˢ (rf₁ j).T.support).image (badPair j)
  -- Pick generic `ρ₂ ∈ (ρ₁, ρ₁ + ε) ∩ ℤ[1/p]` outside `F_bad`!
  obtain ⟨ρ₂q, hρ₂q, hρ₂_gt, hρ₂_lt, hρ₂_notbad⟩ :=
    exists_zinvp_in_Ioo_notMem_finset (p := p) (a := ρ₁) (b := ρ₁ + ε) (by linarith) F_bad
  let ρ₂ : ℝ := (ρ₂q : ℝ)
  -- At `ρ₂`, every `j : J_act` has strict negative weight at `n₁ j` AND pairwise distinct term weights!
  have hρ₂_neg : ∀ j : J_act, 1 < ‖(rf₁ j).T.coeff (n₁ j)‖ * (Real.exp (-ρ₂)) ^ (n₁ j) := by
    intro j
    have hspec := hn₁_spec j
    have hε_le : ε ≤ ε_fn j := Finset.inf'_le ε_fn (Finset.mem_univ j)
    have hρ₂_lt_j : ρ₂ < ρ₁ + ε_fn j := lt_of_lt_of_le hρ₂_lt (by linarith)
    have hn_pos : (0 : ℝ) < (n₁ j : ℝ) := by exact_mod_cast hspec.1
    have h1 : (n₁ j : ℝ) * (ρ₂ - ρ₁) <
        Real.log (‖(rf₁ j).T.coeff (n₁ j)‖ * (Real.exp (-ρ₁)) ^ (n₁ j)) := by
      have hlt : ρ₂ - ρ₁ < ε_fn j := by linarith
      dsimp only [ε_fn] at hlt
      have := (lt_div_iff₀ hn_pos).mp hlt
      linarith
    have hpos_val : 0 < ‖(rf₁ j).T.coeff (n₁ j)‖ * (Real.exp (-ρ₁)) ^ (n₁ j) :=
      lt_trans zero_lt_one hspec.2.2
    have hexp : Real.exp ((n₁ j : ℝ) * (ρ₂ - ρ₁)) <
        ‖(rf₁ j).T.coeff (n₁ j)‖ * (Real.exp (-ρ₁)) ^ (n₁ j) := by
      calc Real.exp ((n₁ j : ℝ) * (ρ₂ - ρ₁))
          < Real.exp (Real.log (‖(rf₁ j).T.coeff (n₁ j)‖ * (Real.exp (-ρ₁)) ^ (n₁ j))) :=
            Real.exp_lt_exp.mpr h1
        _ = ‖(rf₁ j).T.coeff (n₁ j)‖ * (Real.exp (-ρ₁)) ^ (n₁ j) := Real.exp_log hpos_val
    have hmul : (Real.exp (-ρ₁)) ^ (n₁ j) =
        (Real.exp (-ρ₂)) ^ (n₁ j) * Real.exp ((n₁ j : ℝ) * (ρ₂ - ρ₁)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    rw [hmul] at hexp
    have hexp_pos : 0 < Real.exp ((n₁ j : ℝ) * (ρ₂ - ρ₁)) := Real.exp_pos _
    nlinarith
  have hρ₂_distinct : ∀ (j : J_act) (a b : ℕ),
      a ∈ (rf₁ j).T.support → b ∈ (rf₁ j).T.support → a ≠ b →
      ‖(rf₁ j).T.coeff a‖ * (Real.exp (-ρ₂)) ^ a ≠ ‖(rf₁ j).T.coeff b‖ * (Real.exp (-ρ₂)) ^ b := by
    intro j a b ha hb hab heq
    apply hρ₂_notbad
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩⟩
    dsimp only [badPair]
    have ha_pos : 0 < ‖(rf₁ j).T.coeff a‖ := norm_pos_iff.mpr (Polynomial.mem_support_iff.mp ha)
    have hb_pos : 0 < ‖(rf₁ j).T.coeff b‖ := norm_pos_iff.mpr (Polynomial.mem_support_iff.mp hb)
    have hlog := congrArg Real.log heq
    rw [Real.log_mul ha_pos.ne' (pow_pos (Real.exp_pos _) a).ne',
        Real.log_mul hb_pos.ne' (pow_pos (Real.exp_pos _) b).ne',
        Real.log_pow, Real.log_pow, Real.log_exp] at hlog
    have hsub_ne : (a : ℝ) - (b : ℝ) ≠ 0 := by
      intro h0
      have : (a : ℝ) = (b : ℝ) := sub_eq_zero.mp h0
      exact hab (by exact_mod_cast this)
    exact (div_eq_iff hsub_ne).mpr (by linarith)
  -- For each `j : J_act`, pick the UNIQUE dominant exponent `ndom j` maximizing `‖coeff n‖ * exp(-ρ₂)^n`!
  have hT_nonempty : ∀ j : J_act, (rf₁ j).T.support.Nonempty := fun j => by
    refine ⟨n₁ j, Polynomial.mem_support_iff.mpr fun h0 => ?_⟩
    have hlt := hρ₂_neg j
    rw [h0, norm_zero, zero_mul] at hlt
    linarith
  have hdom_ex : ∀ j : J_act,
      ∃ n : ℕ, n ∈ (rf₁ j).T.support ∧
        ∀ m ∈ (rf₁ j).T.support,
          ‖(rf₁ j).T.coeff m‖ * (Real.exp (-ρ₂)) ^ m ≤ ‖(rf₁ j).T.coeff n‖ * (Real.exp (-ρ₂)) ^ n :=
    fun j => Finset.exists_max_image (rf₁ j).T.support
      (fun m => ‖(rf₁ j).T.coeff m‖ * (Real.exp (-ρ₂)) ^ m) (hT_nonempty j)
  let ndom : J_act → ℕ := fun j => (hdom_ex j).choose
  let M : J_act → ℝ := fun j => Real.log (‖(rf₁ j).T.coeff (ndom j)‖ * (Real.exp (-ρ₂)) ^ (ndom j))
  have hT_dom : ∀ j : J_act,
      0 < M j ∧ 1 ≤ ndom j ∧ ¬ p ∣ ndom j ∧
      ‖(rf₁ j).T.coeff (ndom j)‖ * (Real.exp (-ρ₂)) ^ (ndom j) = Real.exp (M j) ∧
      ∀ n ∈ (rf₁ j).T.support, n ≠ ndom j →
        ‖(rf₁ j).T.coeff n‖ * (Real.exp (-ρ₂)) ^ n < Real.exp (M j) := by
    intro j
    have hmem := (hdom_ex j).choose_spec.1
    have hmax := (hdom_ex j).choose_spec.2
    have hsupp := (rf₁ j).T_supp (ndom j) (Polynomial.mem_support_iff.mp hmem)
    have hn1_mem : n₁ j ∈ (rf₁ j).T.support := by
      rw [Polynomial.mem_support_iff]
      intro h0; have hlt := hρ₂_neg j; rw [h0, norm_zero, zero_mul] at hlt; linarith
    have hval_gt1 : 1 < ‖(rf₁ j).T.coeff (ndom j)‖ * (Real.exp (-ρ₂)) ^ (ndom j) :=
      lt_of_lt_of_le (hρ₂_neg j) (hmax (n₁ j) hn1_mem)
    have hval_pos : 0 < ‖(rf₁ j).T.coeff (ndom j)‖ * (Real.exp (-ρ₂)) ^ (ndom j) :=
      lt_trans zero_lt_one hval_gt1
    have hexp_eq : Real.exp (M j) = ‖(rf₁ j).T.coeff (ndom j)‖ * (Real.exp (-ρ₂)) ^ (ndom j) :=
      Real.exp_log hval_pos
    refine ⟨Real.log_pos hval_gt1, hsupp.1, hsupp.2.1, hexp_eq.symm, fun n hn hne => ?_⟩
    rw [hexp_eq]
    exact lt_of_le_of_ne (hmax n hn) (hρ₂_distinct j n (ndom j) hn hmem hne)
  -- Pick `x₀ ∈ K` with `‖x₀‖ = Real.exp (-ρ₂)` (exists since `ρ₂ ∈ ℤ[1/p]`)!
  obtain ⟨x₀, _, hx₀_norm⟩ := exists_elem_norm_eq_exp_neg_zinvp (p := p) T_tate.norm_t hρ₂q
  -- Sort the distinct positive scales `M j` into a strictly increasing `List ℝ`!
  let Mset : Finset ℝ := (Finset.univ : Finset J_act).image M
  let scales : List ℝ := Mset.sort (· ≤ ·)
  have hscales_mem : ∀ s : ℝ, s ∈ scales ↔ s ∈ Mset := fun s => Finset.mem_sort (· ≤ ·)
  have hscales_pos : ∀ s ∈ scales, 0 < s := by
    intro s hs
    rw [hscales_mem] at hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    exact (hT_dom j).1
  have hscales_sorted : scales.Pairwise (· < ·) := by
    have hle : scales.Pairwise (· ≤ ·) := Finset.pairwise_sort Mset (· ≤ ·)
    have hnd : scales.Nodup := Finset.sort_nodup Mset (· ≤ ·)
    exact (hle.and hnd).imp fun {a b} h => lt_of_le_of_ne h.1 h.2
  -- Invoke multi-scale perturbation (`multiscale_avoidance` + `bh_neumann_coset_cover`)!
  obtain ⟨x_final, hx_norm, hx_avoid⟩ :=
    multiscale_avoidance (p := p) T_tate ρ₂ (fun j => (rf₁ j).c) (fun j => (rf₁ j).T) M ndom
      hT_dom scales hscales_pos hscales_sorted 0 le_rfl hscales_pos
      (fun j => Or.inr ((hscales_mem (M j)).mpr (Finset.mem_image_of_mem M (Finset.mem_univ j))))
      x₀ hx₀_norm (fun j hj => by linarith [(hT_dom j).1])
  -- Contradiction: `x_final ∈ K` has `‖x_final‖ = exp (-ρ₂) < exp (-r)`, yet NO `f_j` covers it!
  have hx_disc : ‖x_final‖ < Real.exp (-r) := by
    rw [hx_norm, Real.exp_lt_exp]; linarith
  obtain ⟨j, hj_wp⟩ := hcover x_final hx_disc
  by_cases hjB : isJB j
  · exact hJB_uncov j hjB x_final hx_disc hj_wp
  · let jA : J_act := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjB⟩⟩
    have hx_le_ρ₁ : ‖algebraMap K K'' x_final‖ ≤ Real.exp (-ρ₁) := by
      rw [T_tate.isom_algebraMap, hx_norm, Real.exp_le_exp]; linarith
    have hiff := reduced_form_eval_iff_inWP (p := p) hρ₁_gt (rf₁ jA) hx_le_ρ₁
    exact hx_avoid jA (hiff.mp hj_wp)

end TheoremNonCover

end MVLean.Research.PerfectHullMonograph.Section5
