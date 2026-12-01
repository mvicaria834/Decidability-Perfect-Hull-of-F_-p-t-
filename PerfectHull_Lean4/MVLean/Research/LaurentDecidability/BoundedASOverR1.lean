/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.LaurentDecidability.CoupledArtinSchreier
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.Data.Rat.Lemmas

/-!
# Valuation-Bounded Coupled Artin–Schreier Over $L$ and the Exact $\exists\forall$ Boundary of $R_1$

This module formalizes our Wave 3 investigation of **Frontier P1(ii)**: simultaneous valuation-bounded
Artin–Schreier systems over the completed perfection $L = \widehat{\mathbb{F}_p((t))^{\mathrm{perf}}}$
and directly inside the countable semiperfect chain ring
$R_1 = \mathcal{O}_L / t \mathcal{O}_L = \mathbb{F}_p[t^{1/p^\infty}]/(t)$, contrasted sharply with
the tame Hahn truncation $R_{\mathrm{Hahn}} = \mathcal{O}_{\mathbb{F}_p((t^{\mathbb{Z}[1/p]}))} / t \mathcal{O}$.

## Main Unconditional Results

1. **Section 1 (`BoundedFieldAS`): Exact Valuation-Bounded & Truncated AS Over Perfect $(L, v)$**
   - `bounded_wp_iff_of_nonneg` & `bounded_wp_iff_of_neg`: For $B \ge 0$,
     $(\exists y \in L,\, v(y) \ge -B \land y^p - y = a) \iff (a \in \wp(L) \land v(a) \ge -p B)$;
     for $B < 0$ (over residue field $\mathbb{F}_p$), $\iff v(a) \ge -B$.
   - `approx_bounded_wp_subcritical_iff`, `approx_bounded_wp_critical_iff`,
     `approx_bounded_wp_supercritical_iff`: Complete 3-regime classification of approximate bounded
     AS $v(y) \ge -B \land v(y^p - y - a) \ge \gamma$ ($B > 0$) according to $\gamma > 0$,
     $\gamma = 0$, and $\gamma < 0$.
   - `coupled_bounded_AS_ball_exact` & `coupled_linear_bounded_AS_exact`: Bounding $v(y_i) \ge -B_i$
     in exact coupled polynomial AS over $L$ shrinks the $x$-domain without disabling the $N \gg 0$
     Frobenius-shrinking step of Wave 1's `exact_coupled_AS_image`!

2. **Section 2 (`TruncationModels`): Unified `HahnSeries ℚ (ZMod p)` Models for $R_1 \subset R_{\mathrm{Hahn}}$**
   - Exact `IsZInvP p q`, `InRHahn p f`, `InR1 p f`, `TruncEq f g` (`∀ q < 1, f.coeff q = g.coeff q`),
     and the unconditional 3-piece Frobenius identity `hahn_coeff_pow_prime`:
     `(f ^ p).coeff q = f.coeff (q / p)` for **every** `f : HahnSeries ℚ (ZMod p)`.

3. **Section 3 (`SingleRowR1Classification`): Complete 6-Regime Classification of $z^p - \beta z \equiv c \pmod t$ in $R_1$ vs. $R_{\mathrm{Hahn}}$**
   - `R1_single_zero_surjective`, `R1_single_unit_iff`, `R1_single_supercritical_surjective`,
     `R1_single_critical_iff`, `R1_single_subcritical_iff`, and constructive Hensel unit reduction
     `R1_hensel_unit_root` + `R1_asOp_unit_reduction`.
   - Explicit well-ordered Hahn solver `RHahn_single_as_solvable_of_digit` proving exact
     $R_{\mathrm{Hahn}} \setminus R_1$ gap theorems across critical (`R1_vs_RHahn_critical_gap`),
     subcritical non-$\mathbb{Z}[1/p]$ (`R1_vs_RHahn_subcritical_nonZ1p_gap` at $p = 3, \beta = t^{1/3}$),
     and infinite vs. $\le 1$ codimension separation (`R1_vs_RHahn_codim_separation`).
   - Exact critical-shell moving-$\varpi$ law `R1_critical_shell_moving_varpi_iff` and sharp
     $p = 2$ contrast `p2_critical_shell_contrast` ($\varpi_1 = t^{1/2}$ unsolvable vs.
     $\varpi_2 = t^{1/2} + t^{3/4}$ solved by $z = 1 + t^{1/4}$).

4. **Section 4 (`CoupledBoundedR1`): Survival of Coupled Multi-Row Affineness Over $R_1$**
   - Canonical transfer `R1_subcritical_iff_L_inWP` and `R1_critical_iff_L_inWP_add_O`, and the
     flagship multi-row theorem `coupled_bounded_R1_exact_affine` proving that fixed-$\varpi$
     coupled polynomial bounded AS on open balls over $\mathcal{O}_L / t \mathcal{O}_L$ retains
     exact affine $\mathbb{F}_p$-subspace images (for arbitrary linear or nonlinear polynomials!).

5. **Section 5 (`HigherMooreR1`): General Degree-$p^n$ Moore Polynomials in $R_1$ vs. $R_{\mathrm{Hahn}}$**
   - `moore_supercritical_surjective`: For ALL primes $p$ and ALL $n \ge 1$,
     $z^{p^n} + \sum_{k < n} \beta_k z^{p^k} \equiv c \pmod t$ is unconditionally surjective on $R_1$
     whenever every $\beta_k$ has support $> 1 - p^{-(n - k)}$.
   - `moore_pure_critical_no_root` & `moore_pure_critical_RHahn_root`: Degree-$p^n$ critical
     obstruction separating $R_1$ from $R_{\mathrm{Hahn}}$ for all $p, n \ge 1$.
   - `moore4_double_critical_iff`, `moore4_double_critical_no_root_one`,
     `moore4_double_critical_RHahn_root_one`: Exact $\mathbb{F}_4$-ray invariant (3-periodic
     sums $S_0 = S_1 = S_2$) for the irreducible double-critical Moore equation
     $z^4 + t^{1/2} z^2 + t^{3/4} z \equiv c \pmod t$ over $\mathbb{F}_2$, strictly beyond degree $p$.

6. **Section 6 (`NestedHeisenbergR1`): Non-Abelian 2-Step Nested Bounded AS Phase Transition**
   - `R1_critical_kernel_eq`: Exact kernel $\ker(\mathcal{A}_{t^{1 - 1/p}}) = \mathfrak{m}_{R_1}^{1/p}$.
   - `nested_heisenberg_deep_canonical`, `nested_heisenberg_deep_separation_F2`, and
     `nested_heisenberg_shallow_surjective`: Sharp phase transition at $v(c_2) = 1/2$ for
     $z_1^2 + t^{1/2} z_1 \equiv c_1,\; z_2^2 + t^{1/2} z_2 \equiv z_1 c_2 \pmod t$ in $R_1$ —
     shallow $c_2$ ($v(c_2) < 1/2$) collapses completely, while deep $c_2$ ($v(c_2) \ge 1/2$)
     produces a canonical bilinear Massey-product obstruction escaping single-layer additive theory.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.BoundedASOverR1

open MVLean.Research.LaurentDecidability.CoupledAS
open Polynomial Finset

/-! ## Section 1: Valuation-Bounded & Approximate Artin–Schreier Over Perfect $(L, v)$ -/

section BoundedFieldAS

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

/-- Basic monotonicity of `HasValGe`. -/
theorem hasValGe_mono {x : L} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (hx : HasValGe v x r₂) :
    HasValGe v x r₁ := by
  rcases hx with rfl | hx
  · exact Or.inl rfl
  · exact Or.inr (h.trans hx)

theorem hasValGe_of_hasValGt {x : L} {r : ℝ} (hx : HasValGt v x r) : HasValGe v x r := by
  rcases hx with rfl | hx
  · exact Or.inl rfl
  · exact Or.inr hx.le

theorem hasValGe_neg {x : L} {r : ℝ} (hx : HasValGe v x r) : HasValGe v (-x) r := by
  rcases hx with rfl | hx
  · left; simp
  · right; rw [addVal_neg]; exact hx

theorem hasValGe_add {x y : L} {r : ℝ} (hx : HasValGe v x r) (hy : HasValGe v y r) :
    HasValGe v (x + y) r := by
  by_cases hx0 : x = 0
  · subst hx0; simpa using hy
  · by_cases hy0 : y = 0
    · subst hy0; simpa using hx
    · by_cases hxy : x + y = 0
      · exact Or.inl hxy
      · exact Or.inr (le_trans (le_min (hx.resolve_left hx0) (hy.resolve_left hy0))
          (addVal_add_ge_min v hx0 hy0 hxy))

theorem hasValGe_sub {x y : L} {r : ℝ} (hx : HasValGe v x r) (hy : HasValGe v y r) :
    HasValGe v (x - y) r := by
  rw [sub_eq_add_neg]
  exact hasValGe_add v hx (hasValGe_neg v hy)

theorem hasValGe_mul {x y : L} {r₁ r₂ : ℝ} (hx : HasValGe v x r₁) (hy : HasValGe v y r₂) :
    HasValGe v (x * y) (r₁ + r₂) := by
  by_cases hx0 : x = 0
  · subst hx0; left; simp
  · by_cases hy0 : y = 0
    · subst hy0; left; simp
    · rcases hx with rfl | hx
      · exact (hx0 rfl).elim
      · rcases hy with rfl | hy
        · exact (hy0 rfl).elim
        · right; rw [addVal_mul v hx0 hy0]; linarith

theorem hasValGe_pow {x : L} {r : ℝ} (hx : HasValGe v x r) (n : ℕ) :
    HasValGe v (x ^ n) ((n : ℝ) * r) := by
  induction n with
  | zero => right; simp [addVal_one]
  | succ k ih =>
    rw [pow_succ]
    have h := hasValGe_mul v ih hx
    rwa [show ((k : ℝ) * r + r) = ((k + 1 : ℕ) : ℝ) * r by push_cast; ring] at h

theorem hasValGt_zero_of_hasValGe_pos {x : L} {r : ℝ} (hr : 0 < r) (hx : HasValGe v x r) :
    HasValGt v x 0 := by
  rcases hx with rfl | hx
  · exact Or.inl rfl
  · exact Or.inr (lt_of_lt_of_le hr hx)

omit [CharP L p] in
/-- **Exact Valuation-Bounded Artin–Schreier Equivalence ($B \ge 0$):**
Over ANY rank-1 char-$p$ valued field `(L, v)`, for ANY $B \ge 0$ and $a \in L$:
`∃ y, HasValGe v y (-B) ∧ wp p y = a` **if and only if** `InWP p a ∧ HasValGe v a (-p * B)`!
Crucially, once $a \in \wp(L)$ satisfies $v(a) \ge -p B$, *every* Artin–Schreier root $y$
automatically satisfies $v(y) \ge -B$. -/
theorem bounded_wp_iff_of_nonneg {B : ℝ} (hB : 0 ≤ B) (a : L) :
    (∃ y : L, HasValGe v y (-B) ∧ wp p y = a) ↔
    (InWP p a ∧ HasValGe v a (-(p : ℝ) * B)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨y, rfl⟩, ?_⟩
    unfold wp
    have hyp : HasValGe v (y ^ p) (-(p : ℝ) * B) := by
      have h := hasValGe_pow v hy p
      rwa [show (p : ℝ) * (-B) = -(p : ℝ) * B by ring] at h
    have hy' : HasValGe v y (-(p : ℝ) * B) := hasValGe_mono v (by nlinarith) hy
    exact hasValGe_sub v hyp hy'
  · rintro ⟨⟨y, rfl⟩, ha⟩
    refine ⟨y, ?_, rfl⟩
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    · right
      by_contra hlt
      push Not at hlt
      have hy_neg : addVal v y < 0 := by linarith
      have hyp_lt : addVal v (y ^ p) < addVal v y := by
        rw [addVal_pow v hy0 p]; nlinarith
      have hneg_y : -y ≠ 0 := neg_ne_zero.mpr hy0
      have hlt_neg : addVal v (y ^ p) < addVal v (-y) := by
        rw [addVal_neg]; exact hyp_lt
      have ⟨hw_ne, hw_val⟩ := addVal_add_eq_left v (pow_ne_zero p hy0) hneg_y hlt_neg
      have hwp_eq : wp p y = y ^ p + (-y) := by unfold wp; ring
      rw [hwp_eq] at ha
      rcases ha with h0 | hge
      · exact hw_ne h0
      · rw [hw_val, addVal_pow v hy0 p] at hge
        nlinarith

/-- **Exact Valuation-Bounded Artin–Schreier Equivalence ($B < 0$, strictly inside $\mathfrak{m}_L$):**
Over a rank-1 char-$p$ valued field `(L, v)` with $\mathfrak{m}_L \subseteq \wp(L)$ and residue
field $\mathbb{F}_p$, for any $\gamma > 0$ (`B = -γ < 0`),
`∃ y, HasValGe v y γ ∧ wp p y = a` **if and only if** `HasValGe v a γ`! -/
theorem bounded_wp_iff_of_pos_bound
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hResFp : ∀ y : L, HasValGe v y 0 → ∃ c : ZMod p, HasValGt v (y - zcast p c) 0)
    {γ : ℝ} (hγ : 0 < γ) (a : L) :
    (∃ y : L, HasValGe v y γ ∧ wp p y = a) ↔ HasValGe v a γ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  constructor
  · rintro ⟨y, hy, rfl⟩
    unfold wp
    have hyp : HasValGe v (y ^ p) γ := hasValGe_mono v (by nlinarith) (hasValGe_pow v hy p)
    exact hasValGe_sub v hyp hy
  · intro ha
    have ha_gt : HasValGt v a 0 := hasValGt_zero_of_hasValGe_pos v hγ ha
    have ha_lt1 : v a < 1 := (val_lt_one_iff_hasValGt_zero v a).mpr ha_gt
    obtain ⟨y, hy_eq⟩ := hHensel a ha_lt1
    have hy_ge0 : HasValGe v y 0 := by
      have h := (bounded_wp_iff_of_nonneg v p (le_refl 0) a).mpr
        ⟨⟨y, hy_eq⟩, by simpa using hasValGe_mono v hγ.le ha⟩
      -- Every root satisfies `HasValGe v y 0` (proven by same contradiction if `addVal v y < 0`):
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · right
        by_contra hlt; push Not at hlt
        have hyp_lt : addVal v (y ^ p) < addVal v (-y) := by
          rw [addVal_neg, addVal_pow v hy0 p]; nlinarith
        have ⟨hw_ne, hw_val⟩ := addVal_add_eq_left v (pow_ne_zero p hy0) (neg_ne_zero.mpr hy0) hyp_lt
        have hwp_eq : a = y ^ p + (-y) := by rw [← hy_eq, wp]; ring
        rw [hwp_eq] at ha
        rcases ha with h0 | hge
        · exact hw_ne h0
        · rw [hw_val, addVal_pow v hy0 p] at hge; nlinarith
    obtain ⟨c, hc⟩ := hResFp y hy_ge0
    let y' : L := y - zcast p c
    have hy'_eq : wp p y' = a := by
      dsimp only [y']
      rw [wp_sub, hy_eq]
      have hz0 : wp p (zcast p c : L) = 0 := by unfold wp; rw [zcast_pow_p, sub_self]
      rw [hz0, sub_zero]
    refine ⟨y', ?_, hy'_eq⟩
    by_cases hy'0 : y' = 0
    · exact Or.inl hy'0
    · rcases hc with h0 | hpos
      · exact (hy'0 h0).elim
      · have hlt : addVal v (-y') < addVal v (y' ^ p) := by
          rw [addVal_neg, addVal_pow v hy'0 p]; nlinarith
        have ⟨hw_ne, hw_val⟩ := addVal_add_eq_left v (neg_ne_zero.mpr hy'0) (pow_ne_zero p hy'0) hlt
        have ha_rew : a = (-y') + y' ^ p := by rw [← hy'_eq, wp]; ring
        rw [ha_rew] at ha
        rcases ha with h0 | hge
        · exact (hw_ne h0).elim
        · right; rw [hw_val, addVal_neg] at hge; exact hge

/-- **Exact Valuation of Iterated Inverse Frobenius in a Perfect Rank-1 Valued Field:**
`addVal v (frobInv p k a) = addVal v a / p ^ k`. -/
theorem addVal_frobInv [PerfectRing L p] {a : L} (ha : a ≠ 0) (k : ℕ) :
    addVal v (frobInv p k a) = addVal v a / ((p : ℝ) ^ k) := by
  have hne : frobInv p k a ≠ 0 := by
    intro h0
    have := frobInv_pow_p_iter p k a
    rw [h0, zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero)] at this
    exact ha this.symm
  have hpow := addVal_pow v hne (p ^ k)
  rw [frobInv_pow_p_iter] at hpow
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) k
  push_cast at hpow
  rw [eq_div_iff hp_pos.ne']
  linarith

theorem hasValGe_frobInv [PerfectRing L p] {a : L} {r : ℝ} (ha : HasValGe v a r) (k : ℕ) :
    HasValGe v (frobInv p k a) (r / ((p : ℝ) ^ k)) := by
  by_cases ha0 : a = 0
  · subst ha0; left; exact map_zero _
  · rcases ha with rfl | ha
    · exact (ha0 rfl).elim
    · right
      rw [addVal_frobInv v p ha0 k]
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) k
      exact div_le_div_of_nonneg_right ha hp_pos.le

/-- **Approximate Bounded AS Trichotomy — Subcritical ($\gamma > 0$):**
Whenever $B > 0$ and $\gamma > 0$, solving $y^p - y \equiv a \pmod{\gamma}$ with $v(y) \ge -B$
is **equivalent** to exact solvability $a \in \wp(L) \land v(a) \ge -p B$! -/
theorem approx_bounded_wp_subcritical_iff
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {B γ : ℝ} (hB : 0 < B) (hγ : 0 < γ) (a : L) :
    (∃ y : L, HasValGe v y (-B) ∧ HasValGe v (wp p y - a) γ) ↔
    (InWP p a ∧ HasValGe v a (-(p : ℝ) * B)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  constructor
  · rintro ⟨y, hy, herr⟩
    have herr_lt1 : v (wp p y - a) < 1 :=
      (val_lt_one_iff_hasValGt_zero v _).mpr (hasValGt_zero_of_hasValGe_pos v hγ herr)
    have hwp_err : InWP p (wp p y - a) := hHensel _ herr_lt1
    have ha_wp : InWP p a := by
      have h : a = wp p y - (wp p y - a) := by ring
      rw [h]; exact inWP_sub p ⟨y, rfl⟩ hwp_err
    have hwpy_ge : HasValGe v (wp p y) (-(p : ℝ) * B) :=
      ((bounded_wp_iff_of_nonneg v p hB.le (wp p y)).mp ⟨y, hy, rfl⟩).2
    have ha_ge : HasValGe v a (-(p : ℝ) * B) := by
      have h : a = wp p y - (wp p y - a) := by ring
      rw [h]; exact hasValGe_sub v hwpy_ge (hasValGe_mono v (by nlinarith) herr)
    exact ⟨ha_wp, ha_ge⟩
  · intro h
    obtain ⟨y, hy, hyeq⟩ := (bounded_wp_iff_of_nonneg v p hB.le a).mpr h
    exact ⟨y, hy, by rw [hyeq, sub_self]; exact Or.inl rfl⟩

omit [CharP L p] in
/-- **Approximate Bounded AS Trichotomy — Critical ($\gamma = 0$):**
Whenever $B > 0$ and $\gamma = 0$, solving $y^p - y \equiv a \pmod{\mathcal{O}_L}$ with
$v(y) \ge -B$ is **equivalent** to $a \in \wp(L) + \mathcal{O}_L \land v(a) \ge -p B$! -/
theorem approx_bounded_wp_critical_iff
    {B : ℝ} (hB : 0 < B) (a : L) :
    (∃ y : L, HasValGe v y (-B) ∧ HasValGe v (wp p y - a) 0) ↔
    ((∃ r : L, HasValGe v r 0 ∧ InWP p (a - r)) ∧ HasValGe v a (-(p : ℝ) * B)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  constructor
  · rintro ⟨y, hy, herr⟩
    have hwpy_ge : HasValGe v (wp p y) (-(p : ℝ) * B) :=
      ((bounded_wp_iff_of_nonneg v p hB.le (wp p y)).mp ⟨y, hy, rfl⟩).2
    refine ⟨⟨a - wp p y, ?_, ⟨y, by ring⟩⟩, ?_⟩
    · have : a - wp p y = -(wp p y - a) := by ring
      rw [this]; exact hasValGe_neg v herr
    · have : a = wp p y - (wp p y - a) := by ring
      rw [this]; exact hasValGe_sub v hwpy_ge (hasValGe_mono v (by nlinarith) herr)
  · rintro ⟨⟨r, hr, ⟨y, hyeq⟩⟩, ha⟩
    have hsub_ge : HasValGe v (a - r) (-(p : ℝ) * B) :=
      hasValGe_sub v ha (hasValGe_mono v (by nlinarith) hr)
    have hy_ge : HasValGe v y (-B) := by
      have h := (bounded_wp_iff_of_nonneg v p hB.le (a - r)).mpr ⟨⟨y, hyeq⟩, hsub_ge⟩
      -- Any root of `wp p y = a - r` satisfies `HasValGe v y (-B)`:
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · right
        by_contra hlt; push Not at hlt
        have hyp_lt : addVal v (y ^ p) < addVal v (-y) := by
          rw [addVal_neg, addVal_pow v hy0 p]; nlinarith
        have ⟨hw_ne, hw_val⟩ := addVal_add_eq_left v (pow_ne_zero p hy0) (neg_ne_zero.mpr hy0) hyp_lt
        have heq : a - r = y ^ p + (-y) := by rw [← hyeq, wp]; ring
        rw [heq] at hsub_ge
        rcases hsub_ge with h0 | hge
        · exact hw_ne h0
        · rw [hw_val, addVal_pow v hy0 p] at hge; nlinarith
    refine ⟨y, hy_ge, ?_⟩
    have : wp p y - a = -r := by rw [hyeq]; ring
    rw [this]; exact hasValGe_neg v hr

/-- **Approximate Bounded AS Trichotomy — Supercritical ($\gamma < 0$):**
Over ANY perfect rank-1 valued field `(L, v)`, whenever $B > 0$ and $\gamma < 0$,
`∃ y, HasValGe v y (-B) ∧ HasValGe v (wp p y - a) γ` holds **if and only if**
`HasValGe v a (min (-p * B) γ)` — unconditionally solvable by finite reverse-Frobenius peeling
`y_N = ∑_{k=1}^N F^{-k}(a)`! -/
theorem approx_bounded_wp_supercritical_iff [PerfectRing L p]
    {B γ : ℝ} (hB : 0 < B) (hγ : γ < 0) (a : L) :
    (∃ y : L, HasValGe v y (-B) ∧ HasValGe v (wp p y - a) γ) ↔
    HasValGe v a (min (-(p : ℝ) * B) γ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by linarith
  constructor
  · rintro ⟨y, hy, herr⟩
    have hwpy_ge : HasValGe v (wp p y) (-(p : ℝ) * B) :=
      ((bounded_wp_iff_of_nonneg v p hB.le (wp p y)).mp ⟨y, hy, rfl⟩).2
    have ha_rew : a = wp p y - (wp p y - a) := by ring
    rw [ha_rew]
    exact hasValGe_sub v (hasValGe_mono v (min_le_left _ _) hwpy_ge)
      (hasValGe_mono v (min_le_right _ _) herr)
  · intro ha
    by_cases hle : γ ≤ -(p : ℝ) * B
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [wp_zero, zero_sub]
      rw [min_eq_right hle] at ha
      exact hasValGe_neg v ha
    · push Not at hle
      rw [min_eq_left hle.le] at ha
      -- Choose `N ≥ 1` so `-(p * B) / p ^ N ≥ γ`, i.e., `p ^ N ≥ (p * B) / (-γ)`!
      obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 ≤ N ∧ (p : ℝ) * B / (-γ) ≤ (p : ℝ) ^ N := by
        obtain ⟨n, hn⟩ := exists_nat_gt ((p : ℝ) * B / (-γ))
        refine ⟨max n 1, le_max_right _ _, ?_⟩
        have h1 : (max n 1 : ℝ) ≤ (p : ℝ) ^ (max n 1) := by
          have hnat : max n 1 ≤ p ^ max n 1 := by
            have h2 := Nat.lt_two_pow_self (n := max n 1)
            have h3 := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le (max n 1)
            omega
          exact_mod_cast hnat
        have h2 : (n : ℝ) ≤ (max n 1 : ℝ) := by exact_mod_cast le_max_left n 1
        linarith
      -- Telescoping sum `y := ∑ k ∈ Finset.range N, frobInv p (k + 1) a`!
      let y : L := ∑ k ∈ Finset.range N, frobInv p (k + 1) a
      have hy_ge : HasValGe v y (-B) := by
        have hsum_ge : ∀ n : ℕ, HasValGe v (∑ k ∈ Finset.range n, frobInv p (k + 1) a) (-B) := by
          intro n
          induction n with
          | zero => left; simp
          | succ k ih =>
            rw [Finset.sum_range_succ]
            apply hasValGe_add v ih
            have hfk := hasValGe_frobInv v p ha (k + 1)
            apply hasValGe_mono v _ hfk
            have hp_pos : (0 : ℝ) < (p : ℝ) ^ (k + 1) := pow_pos (by linarith) (k + 1)
            rw [le_div_iff₀ hp_pos]
            have hpow : (p : ℝ) ≤ (p : ℝ) ^ (k + 1) := by
              rw [pow_succ']
              have h1 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ (by linarith)
              nlinarith
            nlinarith
        exact hsum_ge N
      have htele : wp p y = a - frobInv p N a := by
        dsimp only [y]
        rw [wp_sum]
        have hstep (k : ℕ) : wp p (frobInv p (k + 1) a) = frobInv p k a - frobInv p (k + 1) a := by
          unfold wp
          congr 1
          rw [frobInv_succ, frobeniusEquiv_symm_pow_p]
        simp_rw [hstep]
        have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (frobInv p k a - frobInv p (k + 1) a) =
            frobInv p 0 a - frobInv p n a := by
          intro n
          induction n with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ, ih]; ring
        rw [htel N, frobInv_zero]
      refine ⟨y, hy_ge, ?_⟩
      rw [htele, show a - frobInv p N a - a = -frobInv p N a by ring]
      apply hasValGe_neg v
      have hfn := hasValGe_frobInv v p ha N
      apply hasValGe_mono v _ hfn
      have hpN_pos : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (by linarith) N
      have hneg_pos : 0 < -γ := by linarith
      rw [le_div_iff₀ hpN_pos]
      have hmul := (div_le_iff₀ hneg_pos).mp hN.2
      nlinarith

/-- **THEOREM 1 (Survival of Wave-1 Theorem 2.1 for Exact Valuation-Bounded Coupled AS Over $L$):**
Whenever $x \in B^\circ(x_0, r)$ automatically satisfies the valuation bounds
`HasValGe v ((f i).eval x - α i) (-p * B i)` ($B_i \ge 0$), bounding every Artin–Schreier witness
$v(y_i) \ge -B_i$ does **NOT** break Wave 1's `exact_coupled_AS_image` — the exact solvability
criterion remains the identical affine $\mathbb{F}_p$-subspace cut out by `collapsedSubspace`! -/
theorem coupled_bounded_AS_ball_exact [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {m : ℕ} (f : Fin m → Polynomial L) (x₀ : L) (r : ℝ)
    (B : Fin m → ℝ) (hB : ∀ i, 0 ≤ B i) (α : Fin m → L)
    (hdom : ∀ x : L, HasValGt v (x - x₀) r → ∀ i : Fin m,
      HasValGe v ((f i).eval x - α i) (-(p : ℝ) * B i)) :
    (∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m,
      ∃ y : L, HasValGe v y (-(B i)) ∧ wp p y = (f i).eval x - α i) ↔
    (∀ c ∈ collapsedSubspace v p (fun i => shiftPoly (f i) x₀) r,
      ASEq p (∑ i : Fin m, zcast p (c i) * (f i).eval x₀)
             (∑ i : Fin m, zcast p (c i) * α i)) := by
  have hequiv :
      (∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m,
        ∃ y : L, HasValGe v y (-(B i)) ∧ wp p y = (f i).eval x - α i) ↔
      (∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m, ASEq p ((f i).eval x) (α i)) := by
    constructor
    · rintro ⟨x, hx, hy⟩
      refine ⟨x, hx, fun i => ?_⟩
      exact ((bounded_wp_iff_of_nonneg v p (hB i) _).mp (hy i)).1
    · rintro ⟨x, hx, has⟩
      refine ⟨x, hx, fun i => ?_⟩
      exact (bounded_wp_iff_of_nonneg v p (hB i) _).mpr ⟨has i, hdom x hx i⟩
  rw [hequiv]
  exact exact_coupled_AS_image v p hHensel hNontriv f x₀ r α

/-- **Corollary (Linear Coupled Bounded AS Domain Reduction Over $L$):**
For linear rows $f_i(x) = a_i x + b_i$ ($a_i \neq 0$) and bounds $B_i \ge 0$, every row's
valuation bound `HasValGe v (a_i * x + b_i) (-p * B_i)` is an exact ultrametric closed ball
around `-b_i / a_i`, so on any open ball $B^\circ(x_*, r_*)$ contained in their intersection
(with `r_* ≥ -p * B_i - addVal v a_i` and `HasValGe v (a_i * x_* + b_i) (-p * B_i)`),
`coupled_bounded_AS_ball_exact` gives the exact affine solvability criterion! -/
theorem coupled_linear_bounded_AS_exact [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {m : ℕ} (a b : Fin m → L) (B : Fin m → ℝ) (hB : ∀ i, 0 ≤ B i)
    (xStar : L) (rStar : ℝ)
    (hcenter : ∀ i : Fin m, HasValGe v (a i * xStar + b i) (-(p : ℝ) * B i))
    (hradius : ∀ i : Fin m, HasValGe v (a i) (-(p : ℝ) * B i - rStar)) :
    let f : Fin m → Polynomial L := fun i => Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)
    (∃ x : L, HasValGt v (x - xStar) rStar ∧ ∀ i : Fin m,
      ∃ y : L, HasValGe v y (-(B i)) ∧ wp p y = a i * x + b i) ↔
    (∀ c ∈ collapsedSubspace v p (fun i => shiftPoly (f i) xStar) rStar,
      InWP p (∑ i : Fin m, zcast p (c i) * (a i * xStar + b i))) := by
  intro f
  have hdom : ∀ x : L, HasValGt v (x - xStar) rStar → ∀ i : Fin m,
      HasValGe v ((f i).eval x - 0) (-(p : ℝ) * B i) := by
    intro x hx i
    simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sub_zero]
    have hsplit : a i * x + b i = (a i * xStar + b i) + a i * (x - xStar) := by ring
    rw [hsplit]
    apply hasValGe_add v (hcenter i)
    have hm := hasValGe_mul v (hradius i) (hasValGe_of_hasValGt v hx)
    rwa [show -(p : ℝ) * B i - rStar + rStar = -(p : ℝ) * B i by ring] at hm
  have hmain := coupled_bounded_AS_ball_exact v p hHensel hNontriv f xStar rStar B hB (fun _ => 0) hdom
  have hlhs : (∃ x : L, HasValGt v (x - xStar) rStar ∧ ∀ i : Fin m,
      ∃ y : L, HasValGe v y (-(B i)) ∧ wp p y = (f i).eval x - 0) ↔
      (∃ x : L, HasValGt v (x - xStar) rStar ∧ ∀ i : Fin m,
      ∃ y : L, HasValGe v y (-(B i)) ∧ wp p y = a i * x + b i) := by
    simp [f]
  have hrhs : (∀ c ∈ collapsedSubspace v p (fun i => shiftPoly (f i) xStar) rStar,
      ASEq p (∑ i : Fin m, zcast p (c i) * (f i).eval xStar)
             (∑ i : Fin m, zcast p (c i) * (0 : L))) ↔
      (∀ c ∈ collapsedSubspace v p (fun i => shiftPoly (f i) xStar) rStar,
      InWP p (∑ i : Fin m, zcast p (c i) * (a i * xStar + b i))) := by
    simp [f, ASEq]
  rw [← hlhs, ← hrhs]
  exact hmain

end BoundedFieldAS

/-! ## Section 2: Unified `HahnSeries ℚ (ZMod p)` Models for $R_1 \subset R_{\mathrm{Hahn}}$ -/

section TruncationModels

/-- The ambient Hahn field `𝔽_p((t^ℚ))`, hosting BOTH $R_1$ (finite support in $[0, 1) \cap \mathbb{Z}[1/p]$)
and $R_{\mathrm{Hahn}}$ (arbitrary well-ordered support in $[0, 1) \cap \mathbb{Z}[1/p]$)! -/
abbrev HSeries (p : ℕ) := HahnSeries ℚ (ZMod p)

private theorem mem_supp {p : ℕ} {f : HSeries p} {q : ℚ} :
    q ∈ f.support ↔ f.coeff q ≠ 0 := HahnSeries.mem_support f q

/-- Membership of a rational exponent in $\mathbb{Z}[1/p]$. -/
def IsZInvP (p : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (k : ℕ), q = (a : ℚ) / (p : ℚ) ^ k

/-- Nonnegative well-ordered series with support in $\mathbb{Z}[1/p]_{\ge 0}$ (modeling $\mathcal{O}_{M_{\mathrm{Hahn}}}$). -/
def InRHahn (p : ℕ) (f : HSeries p) : Prop :=
  ∀ q ∈ f.support, 0 ≤ q ∧ IsZInvP p q

/-- Nonnegative finitely-supported polynomials in $\mathbb{F}_p[t^{\mathbb{Z}[1/p]_{\ge 0}}]$
(modeling $R_1 = \mathbb{F}_p[t^{1/p^\infty}]/(t)$ via `TruncEq`!). -/
def InR1 (p : ℕ) (f : HSeries p) : Prop :=
  InRHahn p f ∧ f.support.Finite

/-- Equivalence modulo $(t^{\ge 1})$ in `HSeries p` (the exact congruence of $R_1$ and $R_{\mathrm{Hahn}}$!). -/
def TruncEq {p : ℕ} (f g : HSeries p) : Prop :=
  ∀ q : ℚ, q < 1 → f.coeff q = g.coeff q

/-- Monomial `t^q` in `HSeries p`. -/
abbrev tQ (p : ℕ) (q : ℚ) : HSeries p := HahnSeries.single q (1 : ZMod p)

/-- Artin–Schreier-type operator `z^p - β * z` on `HSeries p`. -/
def asOp (p : ℕ) (β z : HSeries p) : HSeries p := z ^ p - β * z

/-- `TruncEq` reflexivity, symmetry, transitivity, and ring congruence lemmas. -/
theorem truncEq_refl {p : ℕ} (f : HSeries p) : TruncEq f f := fun _ _ => rfl
theorem truncEq_symm {p : ℕ} {f g : HSeries p} (h : TruncEq f g) : TruncEq g f :=
  fun q hq => (h q hq).symm
theorem truncEq_trans {p : ℕ} {f g h : HSeries p} (h1 : TruncEq f g) (h2 : TruncEq g h) :
    TruncEq f h := fun q hq => (h1 q hq).trans (h2 q hq)

theorem truncEq_add {p : ℕ} {f₁ g₁ f₂ g₂ : HSeries p}
    (h1 : TruncEq f₁ g₁) (h2 : TruncEq f₂ g₂) : TruncEq (f₁ + f₂) (g₁ + g₂) := by
  intro q hq
  rw [HahnSeries.coeff_add, HahnSeries.coeff_add, h1 q hq, h2 q hq]

theorem truncEq_sub {p : ℕ} {f₁ g₁ f₂ g₂ : HSeries p}
    (h1 : TruncEq f₁ g₁) (h2 : TruncEq f₂ g₂) : TruncEq (f₁ - f₂) (g₁ - g₂) := by
  intro q hq
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, h1 q hq, h2 q hq]

theorem truncEq_mul_nonneg {p : ℕ} {f₁ g₁ f₂ g₂ : HSeries p}
    (hf₁ : ∀ q ∈ f₁.support, 0 ≤ q) (hg₁ : ∀ q ∈ g₁.support, 0 ≤ q)
    (hf₂ : ∀ q ∈ f₂.support, 0 ≤ q) (hg₂ : ∀ q ∈ g₂.support, 0 ≤ q)
    (h1 : TruncEq f₁ g₁) (h2 : TruncEq f₂ g₂) : TruncEq (f₁ * f₂) (g₁ * g₂) := by
  intro q hq
  rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul]
  have hsub (a b : HSeries p) (ha : ∀ x ∈ a.support, 0 ≤ x) (hb : ∀ x ∈ b.support, 0 ≤ x) :
      ∀ x ∈ Finset.antidiagonal a.isPWO_support b.isPWO_support q,
        x.1 < 1 ∧ x.2 < 1 := by
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    obtain ⟨hx1, hx2, hsum⟩ := hx
    have h10 := ha x.1 hx1
    have h20 := hb x.2 hx2
    constructor <;> linarith
  -- Compare via difference `(f₁ * f₂ - g₁ * g₂).coeff q = 0`:
  have hzero (a b : HSeries p) (ha : ∀ x ∈ a.support, 0 ≤ x) (hb : ∀ x ∈ b.support, 0 ≤ x)
      (ha1 : ∀ x < 1, a.coeff x = 0) : (a * b).coeff q = 0 := by
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hxlt := hsub a b ha hb x hx
    rw [ha1 x.1 hxlt.1, zero_mul]
  have hzeroR (a b : HSeries p) (ha : ∀ x ∈ a.support, 0 ≤ x) (hb : ∀ x ∈ b.support, 0 ≤ x)
      (hb1 : ∀ x < 1, b.coeff x = 0) : (a * b).coeff q = 0 := by
    rw [mul_comm]; exact hzero b a hb ha hb1
  have hdiff_nn (a b : HSeries p) (ha : ∀ x ∈ a.support, 0 ≤ x) (hb : ∀ x ∈ b.support, 0 ≤ x) :
      ∀ x ∈ (a - b).support, 0 ≤ x := by
    intro x hx
    have hmem : x ∈ a.support ∪ b.support := by
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have ha0 : a.coeff x = 0 := by simpa [mem_supp] using hnot.1
      have hb0 : b.coeff x = 0 := by simpa [mem_supp] using hnot.2
      rw [mem_supp, HahnSeries.coeff_sub, ha0, hb0, sub_self] at hx
      exact hx rfl
    rcases hmem with h | h
    · exact ha x h
    · exact hb x h
  have h1' : ((f₁ - g₁) * f₂).coeff q = 0 :=
    hzero _ _ (hdiff_nn f₁ g₁ hf₁ hg₁) hf₂ fun x hx => by
      rw [HahnSeries.coeff_sub, h1 x hx, sub_self]
  have h2' : (g₁ * (f₂ - g₂)).coeff q = 0 :=
    hzeroR _ _ hg₁ (hdiff_nn f₂ g₂ hf₂ hg₂) fun x hx => by
      rw [HahnSeries.coeff_sub, h2 x hx, sub_self]
  have hsplit : f₁ * f₂ - g₁ * g₂ = (f₁ - g₁) * f₂ + g₁ * (f₂ - g₂) := by ring
  have h0 : (f₁ * f₂ - g₁ * g₂).coeff q = 0 := by
    rw [hsplit, HahnSeries.coeff_add, h1', h2', add_zero]
  rw [HahnSeries.coeff_sub] at h0
  exact sub_eq_zero.mp h0

theorem truncEq_pow_nonneg {p : ℕ} {f g : HSeries p}
    (hf : ∀ q ∈ f.support, 0 ≤ q) (hg : ∀ q ∈ g.support, 0 ≤ q)
    (h : TruncEq f g) (n : ℕ) : TruncEq (f ^ n) (g ^ n) := by
  induction n with
  | zero => simp [truncEq_refl]
  | succ k ih =>
    have hpow_nn (a : HSeries p) (ha : ∀ q ∈ a.support, 0 ≤ q) (m : ℕ) :
        ∀ q ∈ (a ^ m).support, 0 ≤ q := by
      induction m with
      | zero =>
        intro q hq
        have h1 : (1 : HSeries p) = HahnSeries.single 0 1 := rfl
        rw [pow_zero, h1, mem_supp, HahnSeries.coeff_single] at hq
        split_ifs at hq with heq
        · linarith
        · exact (hq rfl).elim
      | succ m ihm =>
        intro q hq
        rw [pow_succ, mem_supp, HahnSeries.coeff_mul] at hq
        obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
        rw [Finset.mem_antidiagonal] at hx
        have h1 := ihm x.1 hx.1
        have h2 := ha x.2 hx.2.1
        linarith
    rw [pow_succ, pow_succ]
    exact truncEq_mul_nonneg (hpow_nn f hf k) (hpow_nn g hg k) hf hg ih h

/-! ### Closure of `IsZInvP`, `InRHahn`, and `InR1` -/

theorem isZInvP_zero (p : ℕ) [Fact p.Prime] : IsZInvP p 0 := ⟨0, 0, by simp⟩
theorem isZInvP_one (p : ℕ) [Fact p.Prime] : IsZInvP p 1 := ⟨1, 0, by simp⟩
theorem isZInvP_intCast (p : ℕ) [Fact p.Prime] (a : ℤ) : IsZInvP p (a : ℚ) := ⟨a, 0, by simp⟩

theorem isZInvP_add {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : IsZInvP p q₁) (h2 : IsZInvP p q₂) : IsZInvP p (q₁ + q₂) := by
  obtain ⟨a₁, k₁, rfl⟩ := h1
  obtain ⟨a₂, k₂, rfl⟩ := h2
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨a₁ * (p : ℤ) ^ k₂ + a₂ * (p : ℤ) ^ k₁, k₁ + k₂, ?_⟩
  push_cast
  rw [pow_add]
  field_simp [pow_ne_zero k₁ hp, pow_ne_zero k₂ hp]

theorem isZInvP_neg {p : ℕ} {q : ℚ} (h : IsZInvP p q) : IsZInvP p (-q) := by
  obtain ⟨a, k, rfl⟩ := h
  exact ⟨-a, k, by push_cast; ring⟩

theorem isZInvP_sub {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : IsZInvP p q₁) (h2 : IsZInvP p q₂) : IsZInvP p (q₁ - q₂) := by
  rw [sub_eq_add_neg]; exact isZInvP_add h1 (isZInvP_neg h2)

theorem isZInvP_mul {p : ℕ} [Fact p.Prime] {q₁ q₂ : ℚ}
    (h1 : IsZInvP p q₁) (h2 : IsZInvP p q₂) : IsZInvP p (q₁ * q₂) := by
  obtain ⟨a₁, k₁, rfl⟩ := h1
  obtain ⟨a₂, k₂, rfl⟩ := h2
  refine ⟨a₁ * a₂, k₁ + k₂, ?_⟩
  push_cast; rw [pow_add]; ring

theorem isZInvP_div_p {p : ℕ} [Fact p.Prime] {q : ℚ} (h : IsZInvP p q) :
    IsZInvP p (q / (p : ℚ)) := by
  obtain ⟨a, k, rfl⟩ := h
  refine ⟨a, k + 1, ?_⟩
  rw [pow_succ, div_div]

theorem isZInvP_div_pow_p {p : ℕ} [Fact p.Prime] {q : ℚ} (h : IsZInvP p q) (m : ℕ) :
    IsZInvP p (q / (p : ℚ) ^ m) := by
  obtain ⟨a, k, rfl⟩ := h
  refine ⟨a, k + m, ?_⟩
  rw [pow_add, div_div]

theorem isZInvP_mul_p {p : ℕ} [Fact p.Prime] {q : ℚ} (h : IsZInvP p q) :
    IsZInvP p ((p : ℚ) * q) := by
  have hp : IsZInvP p (p : ℚ) := ⟨p, 0, by simp⟩
  exact isZInvP_mul hp h

theorem inRHahn_zero (p : ℕ) : InRHahn p 0 := fun _ h => by simp at h
theorem inR1_zero (p : ℕ) : InR1 p 0 := ⟨inRHahn_zero p, by simp⟩

theorem inRHahn_single {p : ℕ} {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP p q) (c : ZMod p) :
    InRHahn p (HahnSeries.single q c) := by
  intro x hx
  rw [mem_supp, HahnSeries.coeff_single] at hx
  split_ifs at hx with h
  · subst h; exact ⟨hq0, hqp⟩
  · exact (hx rfl).elim

theorem inR1_single {p : ℕ} {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP p q) (c : ZMod p) :
    InR1 p (HahnSeries.single q c) := by
  refine ⟨inRHahn_single hq0 hqp c, ?_⟩
  apply (Set.finite_singleton q).subset
  intro x hx
  rw [mem_supp, HahnSeries.coeff_single] at hx
  split_ifs at hx with h
  · exact h
  · exact (hx rfl).elim

theorem inR1_one (p : ℕ) [Fact p.Prime] : InR1 p 1 :=
  inR1_single le_rfl (isZInvP_zero p) 1

theorem inRHahn_add {p : ℕ} [Fact p.Prime] {f g : HSeries p}
    (hf : InRHahn p f) (hg : InRHahn p g) : InRHahn p (f + g) := by
  intro q hq
  by_cases h1 : q ∈ f.support
  · exact hf q h1
  · have hf0 : f.coeff q = 0 := by simpa [mem_supp] using h1
    rw [mem_supp, HahnSeries.coeff_add, hf0, zero_add] at hq
    exact hg q (mem_supp.mpr hq)

theorem inRHahn_neg {p : ℕ} {f : HSeries p} (hf : InRHahn p f) : InRHahn p (-f) := by
  intro q hq
  rw [mem_supp, HahnSeries.coeff_neg, neg_ne_zero] at hq
  exact hf q (mem_supp.mpr hq)

theorem inRHahn_sub {p : ℕ} [Fact p.Prime] {f g : HSeries p}
    (hf : InRHahn p f) (hg : InRHahn p g) : InRHahn p (f - g) := by
  rw [sub_eq_add_neg]; exact inRHahn_add hf (inRHahn_neg hg)

theorem inRHahn_mul {p : ℕ} [Fact p.Prime] {f g : HSeries p}
    (hf : InRHahn p f) (hg : InRHahn p g) : InRHahn p (f * g) := by
  intro q hq
  rw [mem_supp, HahnSeries.coeff_mul] at hq
  obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  rw [Finset.mem_antidiagonal] at hx
  obtain ⟨h1, h2, hsum⟩ := hx
  rw [← hsum]
  exact ⟨by linarith [(hf x.1 h1).1, (hg x.2 h2).1], isZInvP_add (hf x.1 h1).2 (hg x.2 h2).2⟩

theorem inR1_add {p : ℕ} [Fact p.Prime] {f g : HSeries p}
    (hf : InR1 p f) (hg : InR1 p g) : InR1 p (f + g) := by
  refine ⟨inRHahn_add hf.1 hg.1, (hf.2.union hg.2).subset ?_⟩
  intro q hq
  by_cases h1 : q ∈ f.support
  · exact Or.inl h1
  · have hf0 : f.coeff q = 0 := by simpa [mem_supp] using h1
    rw [mem_supp, HahnSeries.coeff_add, hf0, zero_add] at hq
    exact Or.inr (mem_supp.mpr hq)

theorem inR1_neg {p : ℕ} {f : HSeries p} (hf : InR1 p f) : InR1 p (-f) := by
  refine ⟨inRHahn_neg hf.1, hf.2.subset ?_⟩
  intro q hq
  rw [mem_supp, HahnSeries.coeff_neg, neg_ne_zero] at hq
  exact mem_supp.mpr hq

theorem inR1_sub {p : ℕ} [Fact p.Prime] {f g : HSeries p}
    (hf : InR1 p f) (hg : InR1 p g) : InR1 p (f - g) := by
  rw [sub_eq_add_neg]; exact inR1_add hf (inR1_neg hg)

theorem inR1_mul {p : ℕ} [Fact p.Prime] {f g : HSeries p}
    (hf : InR1 p f) (hg : InR1 p g) : InR1 p (f * g) := by
  refine ⟨inRHahn_mul hf.1 hg.1, ?_⟩
  have hfin : (Set.image (fun x : ℚ × ℚ => x.1 + x.2) (f.support ×ˢ g.support)).Finite :=
    (hf.2.prod hg.2).image _
  apply hfin.subset
  intro q hq
  rw [mem_supp, HahnSeries.coeff_mul] at hq
  obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  rw [Finset.mem_antidiagonal] at hx
  exact ⟨x, ⟨hx.1, hx.2.1⟩, hx.2.2⟩

theorem inR1_pow {p : ℕ} [Fact p.Prime] {f : HSeries p} (hf : InR1 p f) (n : ℕ) :
    InR1 p (f ^ n) := by
  induction n with
  | zero => exact inR1_one p
  | succ k ih => rw [pow_succ]; exact inR1_mul ih hf

theorem support_finite_single {p : ℕ} (q : ℚ) (c : ZMod p) :
    (HahnSeries.single q c : HSeries p).support.Finite := by
  apply (Set.finite_singleton q).subset
  intro x hx
  rw [mem_supp, HahnSeries.coeff_single] at hx
  split_ifs at hx with h
  · exact h
  · exact (hx rfl).elim

theorem support_finite_add {p : ℕ} {f g : HSeries p}
    (hf : f.support.Finite) (hg : g.support.Finite) : (f + g).support.Finite := by
  apply (hf.union hg).subset
  intro q hq
  by_cases h1 : q ∈ f.support
  · exact Or.inl h1
  · have hf0 : f.coeff q = 0 := by simpa [mem_supp] using h1
    rw [mem_supp, HahnSeries.coeff_add, hf0, zero_add] at hq
    exact Or.inr (mem_supp.mpr hq)

theorem support_finite_neg {p : ℕ} {f : HSeries p} (hf : f.support.Finite) :
    (-f).support.Finite := by
  apply hf.subset
  intro q hq
  rw [mem_supp, HahnSeries.coeff_neg, neg_ne_zero] at hq
  exact mem_supp.mpr hq

theorem support_finite_sub {p : ℕ} {f g : HSeries p}
    (hf : f.support.Finite) (hg : g.support.Finite) : (f - g).support.Finite := by
  rw [sub_eq_add_neg]; exact support_finite_add hf (support_finite_neg hg)

theorem support_finite_mul {p : ℕ} {f g : HSeries p}
    (hf : f.support.Finite) (hg : g.support.Finite) : (f * g).support.Finite := by
  apply ((hf.prod hg).image (fun x : ℚ × ℚ => x.1 + x.2)).subset
  intro q hq
  rw [mem_supp, HahnSeries.coeff_mul] at hq
  obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  rw [Finset.mem_antidiagonal] at hx
  exact ⟨x, ⟨hx.1, hx.2.1⟩, hx.2.2⟩

theorem support_finite_pow {p : ℕ} {f : HSeries p} (hf : f.support.Finite) (n : ℕ) :
    (f ^ n).support.Finite := by
  induction n with
  | zero => exact support_finite_single 0 1
  | succ k ih => rw [pow_succ]; exact support_finite_mul ih hf

theorem inR1_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (g : ι → HSeries p)
    (h : ∀ i ∈ s, InR1 p (g i)) : InR1 p (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inR1_zero p
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inR1_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Characteristic `p` on `HSeries p = HahnSeries ℚ (ZMod p)`. -/
theorem hSeries_charP (p : ℕ) [Fact p.Prime] : CharP (HSeries p) p := by
  have hinj : Function.Injective (HahnSeries.C : ZMod p →+* HSeries p) := by
    intro a b hab
    have h0 := congrArg (fun f : HSeries p => f.coeff 0) hab
    simpa [HahnSeries.C_apply] using h0
  exact charP_of_injective_ringHom hinj p

/-- **Unconditional Frobenius Coefficient Formula on `HahnSeries ℚ (ZMod p)`:**
For EVERY prime `p`, EVERY well-ordered Hahn series `f : HSeries p` (finite OR infinite support!),
and EVERY `q : ℚ`: `(f ^ p).coeff q = f.coeff (q / p)`! -/
theorem hahn_coeff_pow_prime (p : ℕ) [Fact p.Prime] (f : HSeries p) (q : ℚ) :
    (f ^ p).coeff q = f.coeff (q / (p : ℚ)) := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let q0 : ℚ := q / (p : ℚ)
  -- 3-piece split `f = f_lt + single q0 (f.coeff q0) + f_gt`!
  let f_lt : HSeries p :=
    HahnSeries.mk (fun x => if x < q0 then f.coeff x else 0)
      (f.isPWO_support.mono fun x hx => by
        simp only [Function.mem_support] at hx
        split_ifs at hx with h
        · exact mem_supp.mpr hx
        · exact (hx rfl).elim)
  let f_gt : HSeries p :=
    HahnSeries.mk (fun x => if q0 < x then f.coeff x else 0)
      (f.isPWO_support.mono fun x hx => by
        simp only [Function.mem_support] at hx
        split_ifs at hx with h
        · exact mem_supp.mpr hx
        · exact (hx rfl).elim)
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
  -- Any power `g ^ n` with `supp(g) < q0` (resp. `> q0`) has `supp(g ^ n) < n * q0` (resp. `> n * q0`)!
  have hpow_lt : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ (f_lt ^ n).support, x < (n : ℚ) * q0 := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · intro x hx
        rw [pow_one, mem_supp] at hx
        change (if x < q0 then f.coeff x else 0) ≠ 0 at hx
        split_ifs at hx with h
        · simpa using h
        · exact (hx rfl).elim
      · intro x hx
        rw [pow_succ, mem_supp, HahnSeries.coeff_mul] at hx
        obtain ⟨y, hy, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        rw [Finset.mem_antidiagonal] at hy
        have h1 : y.1 < (k : ℚ) * q0 := ih (Nat.pos_of_ne_zero hk) y.1 hy.1
        have h2 : y.2 < q0 := by
          have hy2 := hy.2.1
          rw [mem_supp] at hy2
          change (if y.2 < q0 then f.coeff y.2 else 0) ≠ 0 at hy2
          split_ifs at hy2 with h
          · exact h
          · exact (hy2 rfl).elim
        rw [← hy.2.2]; push_cast; linarith
  have hpow_gt : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ (f_gt ^ n).support, (n : ℚ) * q0 < x := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · intro x hx
        rw [pow_one, mem_supp] at hx
        change (if q0 < x then f.coeff x else 0) ≠ 0 at hx
        split_ifs at hx with h
        · simpa using h
        · exact (hx rfl).elim
      · intro x hx
        rw [pow_succ, mem_supp, HahnSeries.coeff_mul] at hx
        obtain ⟨y, hy, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        rw [Finset.mem_antidiagonal] at hy
        have h1 : (k : ℚ) * q0 < y.1 := ih (Nat.pos_of_ne_zero hk) y.1 hy.1
        have h2 : q0 < y.2 := by
          have hy2 := hy.2.1
          rw [mem_supp] at hy2
          change (if q0 < y.2 then f.coeff y.2 else 0) ≠ 0 at hy2
          split_ifs at hy2 with h
          · exact h
          · exact (hy2 rfl).elim
        rw [← hy.2.2]; push_cast; linarith
  have hlt0 : (f_lt ^ p).coeff q = 0 := by
    by_contra hne
    have h := hpow_lt p (Fact.out : p.Prime).pos q (mem_supp.mpr hne)
    dsimp only [q0] at h
    rw [mul_div_cancel₀ q hp_pos.ne'] at h
    exact lt_irrefl q h
  have hgt0 : (f_gt ^ p).coeff q = 0 := by
    by_contra hne
    have h := hpow_gt p (Fact.out : p.Prime).pos q (mem_supp.mpr hne)
    dsimp only [q0] at h
    rw [mul_div_cancel₀ q hp_pos.ne'] at h
    exact lt_irrefl q h
  conv_lhs => rw [hsplit]
  rw [add_pow_char, add_pow_char, HahnSeries.coeff_add, HahnSeries.coeff_add,
    hlt0, hgt0, zero_add, add_zero, HahnSeries.single_pow, nsmul_eq_mul, ZMod.pow_card]
  have hmul : (p : ℚ) * q0 = q := mul_div_cancel₀ q hp_pos.ne'
  rw [hmul, HahnSeries.coeff_single_same]

/-- Iterated Frobenius coefficient formula: `(f ^ (p ^ n)).coeff q = f.coeff (q / p ^ n)`. -/
theorem hahn_coeff_pow_prime_iter (p : ℕ) [Fact p.Prime] (n : ℕ) (f : HSeries p) (q : ℚ) :
    (f ^ (p ^ n)).coeff q = f.coeff (q / (p : ℚ) ^ n) := by
  induction n generalizing q with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, hahn_coeff_pow_prime, ih, div_div, ← pow_succ']

/-- Exact inverse Frobenius `F⁻¹` on `HSeries p` (maps `t^q ↦ t^{q / p}`), preserving `InR1` and `InRHahn`! -/
def hahnFrobInv (p : ℕ) [Fact p.Prime] (f : HSeries p) : HSeries p :=
  HahnSeries.mk (fun q => f.coeff ((p : ℚ) * q)) (by
    rw [Set.isPWO_iff_isWF, Set.isWF_iff_no_descending_seq]
    intro g hg hmem
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hwf := Set.isWF_iff_no_descending_seq.mp f.isPWO_support.isWF
    apply hwf (fun n => (p : ℚ) * g n) (fun a b hab => mul_lt_mul_of_pos_left (hg hab) hp_pos)
    intro n
    exact mem_supp.mpr (hmem n))

theorem hahnFrobInv_coeff (p : ℕ) [Fact p.Prime] (f : HSeries p) (q : ℚ) :
    (hahnFrobInv p f).coeff q = f.coeff ((p : ℚ) * q) := rfl

theorem hahnFrobInv_pow_p (p : ℕ) [Fact p.Prime] (f : HSeries p) :
    (hahnFrobInv p f) ^ p = f := by
  ext q
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [hahn_coeff_pow_prime, hahnFrobInv_coeff, mul_div_cancel₀ q hp]

theorem inR1_hahnFrobInv (p : ℕ) [Fact p.Prime] {f : HSeries p} (hf : InR1 p f) :
    InR1 p (hahnFrobInv p f) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [mem_supp, hahnFrobInv_coeff] at hq
    have hmem := hf.1 ((p : ℚ) * q) (mem_supp.mpr hq)
    refine ⟨by nlinarith [hmem.1], ?_⟩
    have hdiv := isZInvP_div_p hmem.2
    rwa [mul_div_cancel_left₀ q hp_pos.ne'] at hdiv
  · apply (hf.2.image (fun x : ℚ => x / (p : ℚ))).subset
    intro q hq
    rw [mem_supp, hahnFrobInv_coeff] at hq
    exact ⟨(p : ℚ) * q, mem_supp.mpr hq, mul_div_cancel_left₀ q hp_pos.ne'⟩

/-- Truncation projection `truncOne f` keeping only exponents `< 1`. -/
def truncOne {p : ℕ} (f : HSeries p) : HSeries p :=
  HahnSeries.mk (fun q => if q < 1 then f.coeff q else 0)
    (f.isPWO_support.mono fun q hq => by
      simp only [Function.mem_support] at hq
      split_ifs at hq with h
      · exact mem_supp.mpr hq
      · exact (hq rfl).elim)

theorem truncOne_coeff {p : ℕ} (f : HSeries p) (q : ℚ) :
    (truncOne f).coeff q = if q < 1 then f.coeff q else 0 := rfl

theorem truncOne_truncEq {p : ℕ} (f : HSeries p) : TruncEq (truncOne f) f := fun q hq => by
  rw [truncOne_coeff, ite_eq_left hq]

theorem inR1_truncOne {p : ℕ} {f : HSeries p} (hf : InR1 p f) : InR1 p (truncOne f) := by
  have hsub : (truncOne f).support ⊆ f.support := fun q hq => by
    rw [mem_supp, truncOne_coeff] at hq
    split_ifs at hq with h
    · exact mem_supp.mpr hq
    · exact (hq rfl).elim
  exact ⟨fun q hq => hf.1 q (hsub hq), hf.2.subset hsub⟩

end TruncationModels

/-! ## Section 3: Complete Exact Single-Row Classification of $z^p - \beta z \equiv c \pmod t$ in $R_1$ vs. $R_{\mathrm{Hahn}}$ -/

section SingleRowR1Classification

/-- **Regime 1 ($\beta = 0$):** Always solvable in $R_1$ via `hahnFrobInv`. -/
theorem R1_single_zero_surjective (p : ℕ) [Fact p.Prime] {c : HSeries p} (hc : InR1 p c) :
    ∃ z : HSeries p, InR1 p z ∧ TruncEq (asOp p 0 z) c := by
  refine ⟨hahnFrobInv p c, inR1_hahnFrobInv p hc, ?_⟩
  unfold asOp
  rw [zero_mul, sub_zero, hahnFrobInv_pow_p]
  exact truncEq_refl c

/-- **Regime 2 (Supercritical $\alpha > 1 - 1/p$):**
For ANY $\beta \in R_1$ whose support lies strictly above $1 - 1/p$ (`∀ q ∈ β.support, 1 - 1/p < q`),
`z^p - β * z ≡ c (mod t)` is **UNCONDITIONALLY SOLVABLE** in $R_1$ for EVERY $c \in R_1$! -/
theorem R1_single_supercritical_surjective (p : ℕ) [Fact p.Prime]
    {β c : HSeries p} (hβ : InR1 p β) (hc : InR1 p c)
    (hsuper : ∀ q ∈ β.support, 1 - (1 : ℚ) / (p : ℚ) < q) :
    ∃ z : HSeries p, InR1 p z ∧ TruncEq (asOp p β z) c := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  -- Find strict gap `ε > 0` with `∀ q ∈ β.support, 1 - 1/p + ε ≤ q` (possible since `β.support` is finite!)
  have hex_eps : ∃ ε : ℚ, 0 < ε ∧ ∀ q ∈ β.support, 1 - (1 : ℚ) / (p : ℚ) + ε ≤ q := by
    by_cases hempty : β.support = ∅
    · exact ⟨1, one_pos, fun q hq => by rw [hempty] at hq; exact hq.elim⟩
    · let S : Finset ℚ := hβ.2.toFinset
      have hSne : S.Nonempty := by
        obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hempty
        exact ⟨q, hβ.2.mem_toFinset.mpr hq⟩
      let qmin := S.min' hSne
      have hqmin_mem : qmin ∈ β.support := hβ.2.mem_toFinset.mp (Finset.min'_mem S hSne)
      have hqmin_gt : 1 - (1 : ℚ) / (p : ℚ) < qmin := hsuper qmin hqmin_mem
      refine ⟨qmin - (1 - (1 : ℚ) / (p : ℚ)), by linarith, fun q hq => ?_⟩
      have hle : qmin ≤ q := Finset.min'_le S q (hβ.2.mem_toFinset.mpr hq)
      linarith
  obtain ⟨ε, hε, hβ_ge⟩ := hex_eps
  -- Recursive terms: `z_0 = F⁻¹(c)`, `z_{k+1} = F⁻¹(truncOne (β * z_k))`!
  let step : ℕ → HSeries p := Nat.rec (hahnFrobInv p c) (fun _ cur => hahnFrobInv p (truncOne (β * cur)))
  have hstep_R1 : ∀ k : ℕ, InR1 p (step k) := by
    intro k; induction k with
    | zero => exact inR1_hahnFrobInv p hc
    | succ k ih => exact inR1_hahnFrobInv p (inR1_truncOne (inR1_mul hβ ih))
  -- Lower bound on support of `step k`: `1/p - q ≤ (1/p) / p^k - k * (ε / p)`? Simpler:
  -- Track `δ k := (1 / p) - k * (ε / p)`! Check: if `q ≥ 1/p - δ` then in `β * cur`, exponent is
  -- `≥ (1 - 1/p + ε) + (1/p - δ) = 1 + ε - δ`, and after `F⁻¹` it is `≥ 1/p - (δ - ε) / p`!
  -- Even simpler: `step k` has support `≥ min (1/p) (k * (ε / p))`!
  -- Wait: check induction on `∀ q ∈ (step k).support, (1 : ℚ) / p - (1 / p) / p^k + ...` —
  -- NO, even simpler: track `γ k` with `γ 0 = 0`, `γ (k+1) = ((1 - 1/p + ε) + γ k) / p`!
  -- Observe `1/p - γ k` satisfies:
  --   `1/p - γ (k+1) = (1/p - γ k) / p - ε / p ≤ (1/p - γ k) - ε / p` whenever `γ k ≤ 1/p`!
  -- So `γ k ≥ min (1/p) (k * (ε / p))`!
  let lb : ℕ → ℚ := fun k => min ((1 : ℚ) / (p : ℚ)) ((k : ℚ) * (ε / (p : ℚ)))
  have hstep_lb : ∀ k : ℕ, ∀ q ∈ (step k).support, lb k ≤ q := by
    intro k
    induction k with
    | zero =>
      intro q hq
      have h0 := (hstep_R1 0).1 q hq
      dsimp only [lb]; simp [h0.1]
    | succ k ih =>
      intro q hq
      change q ∈ (hahnFrobInv p (truncOne (β * step k))).support at hq
      rw [mem_supp, hahnFrobInv_coeff, truncOne_coeff] at hq
      split_ifs at hq with hlt1
      · rw [HahnSeries.coeff_mul] at hq
        obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
        rw [Finset.mem_antidiagonal] at hx
        have h1 : 1 - (1 : ℚ) / (p : ℚ) + ε ≤ x.1 := hβ_ge x.1 hx.1
        have h2 : lb k ≤ x.2 := ih x.2 hx.2.1
        have hsum : (p : ℚ) * q = x.1 + x.2 := hx.2.2.symm
        -- Case split on `lb k = 1/p` vs `lb k = k * (ε / p)`:
        have hgoal : (p : ℚ) * lb (k + 1) ≤ (p : ℚ) * q := by
          dsimp only [lb] at h2 ⊢
          rcases le_total ((1 : ℚ) / (p : ℚ)) ((k : ℚ) * (ε / (p : ℚ))) with hle | hle
          · rw [min_eq_left hle] at h2
            have hle' : (1 : ℚ) / (p : ℚ) ≤ ((k + 1 : ℕ) : ℚ) * (ε / (p : ℚ)) := by
              have hpos : 0 < ε / (p : ℚ) := div_pos hε hp_pos
              push_cast; nlinarith
            rw [min_eq_left hle']
            rw [mul_div_cancel₀ 1 hp_pos.ne']
            linarith
          · rw [min_eq_right hle] at h2
            have hstep_le : (p : ℚ) * (((k + 1 : ℕ) : ℚ) * (ε / (p : ℚ))) ≤
                (1 - (1 : ℚ) / (p : ℚ) + ε) + (k : ℚ) * (ε / (p : ℚ)) := by
              have hmul : (p : ℚ) * (ε / (p : ℚ)) = ε := mul_div_cancel₀ ε hp_pos.ne'
              have h1 : (p : ℚ) * (((k + 1 : ℕ) : ℚ) * (ε / (p : ℚ))) = (k : ℚ) * ε + ε := by
                push_cast; rw [show (p : ℚ) * (((k : ℚ) + 1) * (ε / (p : ℚ))) =
                  ((k : ℚ) + 1) * ((p : ℚ) * (ε / (p : ℚ))) by ring, hmul]; ring
              rw [h1]
              -- Need `k * ε ≤ 1 - 1/p + k * (ε / p)`, i.e. `k * (ε / p) * (p - 1) ≤ (p - 1) / p`,
              -- which holds precisely because `k * (ε / p) ≤ 1 / p` (`hle`)!
              have h2' : (k : ℚ) * ε = (p : ℚ) * ((k : ℚ) * (ε / (p : ℚ))) := by
                rw [show (p : ℚ) * ((k : ℚ) * (ε / (p : ℚ))) = (k : ℚ) * ((p : ℚ) * (ε / (p : ℚ))) by ring, hmul]
              have h3 : (1 : ℚ) - (1 : ℚ) / (p : ℚ) = ((p : ℚ) - 1) * ((1 : ℚ) / (p : ℚ)) := by
                field_simp [hp_pos.ne']
              rw [h2', h3]
              nlinarith
            have hmin : (p : ℚ) * min ((1 : ℚ) / (p : ℚ)) (((k + 1 : ℕ) : ℚ) * (ε / (p : ℚ))) ≤
                (p : ℚ) * (((k + 1 : ℕ) : ℚ) * (ε / (p : ℚ))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hp_pos.le
            linarith
        exact le_of_mul_le_mul_left hgoal hp_pos
      · exact (hq rfl).elim
  -- Choose `N` so `(N : ℚ) * (ε / p) ≥ 1 / p` (i.e. `N * ε ≥ 1`), forcing `∀ q ∈ (β * step N).support, 1 ≤ q`!
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℚ) / ε)
  have hN_lb : lb N = (1 : ℚ) / (p : ℚ) := by
    dsimp only [lb]
    apply min_eq_left
    have h1 : (1 : ℚ) < (N : ℚ) * ε := (div_lt_iff₀ hε).mp hN
    rw [div_le_iff₀ hp_pos]
    have h2 : (N : ℚ) * (ε / (p : ℚ)) * (p : ℚ) = (N : ℚ) * ε := by field_simp [hp_pos.ne']
    linarith
  have htail0 : TruncEq (β * step N) 0 := by
    intro q hq
    rw [HahnSeries.coeff_zero]
    by_contra hne
    rw [HahnSeries.coeff_mul] at hne
    obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finset.mem_antidiagonal] at hx
    have h1 := hβ_ge x.1 hx.1
    have h2 := hstep_lb N x.2 hx.2.1
    rw [hN_lb] at h2
    linarith [hx.2.2]
  -- Telescoping sum `z := ∑ k ∈ Finset.range (N + 1), step k` solves `z^p - β * z ≡ c (mod t)`!
  let z : HSeries p := ∑ k ∈ Finset.range (N + 1), step k
  refine ⟨z, inR1_sum _ _ fun k _ => hstep_R1 k, ?_⟩
  have _ : CharP (HSeries p) p := hSeries_charP p
  unfold asOp
  have hzp : z ^ p = ∑ k ∈ Finset.range (N + 1), (step k) ^ p := by dsimp only [z]; rw [sum_pow_char]
  have hstep_pow : ∀ k : ℕ, (step (k + 1)) ^ p = truncOne (β * step k) := fun k =>
    hahnFrobInv_pow_p p (truncOne (β * step k))
  have hstep0_pow : (step 0) ^ p = c := hahnFrobInv_pow_p p c
  intro q hq
  rw [HahnSeries.coeff_sub, hzp, Finset.mul_sum, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
  rw [Finset.sum_range_succ', hstep0_pow]
  rw [Finset.sum_range_succ]
  have hmid : ∑ k ∈ Finset.range N, ((step (k + 1)) ^ p).coeff q =
      ∑ k ∈ Finset.range N, (β * step k).coeff q := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hstep_pow k, truncOne_coeff, ite_eq_left hq]
  have hlast : (β * step N).coeff q = 0 := by simpa using htail0 q hq
  rw [hmid, hlast, add_zero]
  ring

/-- **Regime 3 (Unit $\beta = u_0 + \beta_+$ with $u_0 \neq 0$, $v(\beta_+) > 0$):**
`z^p - β * z ≡ c (mod t)` is solvable in $R_1$ **IFF** `∃ z₀ : ZMod p, z₀ ^ p - β.coeff 0 * z₀ = c.coeff 0`
(i.e. `β.coeff 0 ≠ 1 ∨ c.coeff 0 = 0`)! -/
theorem R1_single_unit_iff (p : ℕ) [Fact p.Prime]
    {β c : HSeries p} (hβ : InR1 p β) (hc : InR1 p c) (hβ0 : β.coeff 0 ≠ 0) :
    (∃ z : HSeries p, InR1 p z ∧ TruncEq (asOp p β z) c) ↔
    (β.coeff 0 ≠ 1 ∨ c.coeff 0 = 0) := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  constructor
  · rintro ⟨z, hz, heq⟩
    by_cases hu : β.coeff 0 = 1
    · right
      have h0 := heq 0 (by norm_num)
      unfold asOp at h0
      rw [HahnSeries.coeff_sub, hahn_coeff_pow_prime, zero_div] at h0
      have hmul0 : (β * z).coeff 0 = β.coeff 0 * z.coeff 0 := by
        rw [HahnSeries.coeff_mul]
        by_cases hz0 : (0 : ℚ) ∈ z.support
        · rw [Finset.sum_eq_single ((0 : ℚ), (0 : ℚ))]
          · intro x hx hne
            rw [Finset.mem_antidiagonal] at hx
            have h1 := (hβ.1 x.1 hx.1).1
            have h2 := (hz.1 x.2 hx.2.1).1
            have hx1 : x.1 = 0 := by linarith [hx.2.2]
            have hx2 : x.2 = 0 := by linarith [hx.2.2]
            exact (hne (Prod.ext hx1 hx2)).elim
          · intro hnot
            exfalso; apply hnot
            rw [Finset.mem_antidiagonal]
            exact ⟨mem_supp.mpr hβ0, hz0, by ring⟩
        · have hz0' : z.coeff 0 = 0 := by simpa [mem_supp] using hz0
          rw [hz0', mul_zero]
          apply Finset.sum_eq_zero
          intro x hx
          rw [Finset.mem_antidiagonal] at hx
          have h1 := (hβ.1 x.1 hx.1).1
          have h2 := (hz.1 x.2 hx.2.1).1
          have hx2 : x.2 = 0 := by linarith [hx.2.2]
          rw [hx2, hz0', mul_zero]
      rw [hmul0, hu, one_mul, sub_self] at h0
      exact h0.symm
    · exact Or.inl hu
  · intro hcond
    -- First invert `β` mod `t`: since `β.coeff 0 ≠ 0` and `β ∈ R_1`, construct `βinv ∈ R_1` with `β * βinv ≡ 1 (mod t)`!
    have hex_inv : ∃ βinv : HSeries p, InR1 p βinv ∧ TruncEq (β * βinv) 1 := by
      let u0inv : ZMod p := (β.coeff 0)⁻¹
      let r : HSeries p := 1 - HahnSeries.single (0 : ℚ) u0inv * β
      have hr_R1 : InR1 p r := inR1_sub (inR1_one p) (inR1_mul (inR1_single le_rfl (isZInvP_zero p) _) hβ)
      have hr_pos : ∀ q ∈ r.support, 0 < q := by
        intro q hq
        have hge := (hr_R1.1 q hq).1
        by_contra hle
        have hq0 : q = 0 := le_antisymm (not_lt.mp hle) hge
        subst hq0
        rw [mem_supp] at hq
        apply hq
        dsimp only [r]
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, sub_zero]
        have h10 : (1 : HSeries p).coeff 0 = 1 := by
          change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff 0 = 1; simp
        rw [h10, inv_mul_cancel₀ hβ0, sub_self]
      obtain ⟨δ, hδ, hr_ge⟩ : ∃ δ : ℚ, 0 < δ ∧ ∀ q ∈ r.support, δ ≤ q := by
        by_cases hempty : r.support = ∅
        · exact ⟨1, one_pos, fun q hq => by rw [hempty] at hq; exact hq.elim⟩
        · let S := hr_R1.2.toFinset
          have hSne : S.Nonempty := by
            obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hempty
            exact ⟨q, hr_R1.2.mem_toFinset.mpr hq⟩
          refine ⟨S.min' hSne, hr_pos _ (hr_R1.2.mem_toFinset.mp (Finset.min'_mem S hSne)), fun q hq =>
            Finset.min'_le S q (hr_R1.2.mem_toFinset.mpr hq)⟩
      obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℚ) / δ)
      have hrN_ge : ∀ q ∈ (r ^ N).support, 1 ≤ q := by
        have hpow_ge : ∀ m : ℕ, ∀ q ∈ (r ^ m).support, (m : ℚ) * δ ≤ q := by
          intro m; induction m with
          | zero =>
            intro q hq
            have h1 : (1 : HSeries p) = HahnSeries.single 0 1 := rfl
            rw [pow_zero, h1, mem_supp, HahnSeries.coeff_single] at hq
            split_ifs at hq with h
            · rw [h]; simp
            · exact (hq rfl).elim
          | succ m ihm =>
            intro q hq
            rw [pow_succ, mem_supp, HahnSeries.coeff_mul] at hq
            obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
            rw [Finset.mem_antidiagonal] at hx
            have h1 := ihm x.1 hx.1
            have h2 := hr_ge x.2 hx.2.1
            rw [← hx.2.2]; push_cast; linarith
        intro q hq
        have h1 : (1 : ℚ) < (N : ℚ) * δ := (div_lt_iff₀ hδ).mp hN
        linarith [hpow_ge N q hq]
      let s : HSeries p := ∑ k ∈ Finset.range N, r ^ k
      let βinv : HSeries p := HahnSeries.single (0 : ℚ) u0inv * s
      refine ⟨βinv, inR1_mul (inR1_single le_rfl (isZInvP_zero p) _)
        (inR1_sum _ _ fun k _ => inR1_pow hr_R1 k), ?_⟩
      have hgeom : (1 - r) * s = 1 - r ^ N := by
        dsimp only [s]
        have := geom_sum_mul r N
        have hcomm : (1 - r) * ∑ k ∈ Finset.range N, r ^ k = -((∑ k ∈ Finset.range N, r ^ k) * (r - 1)) := by ring
        rw [hcomm, this]; ring
      have hprod : β * βinv = 1 - r ^ N := by
        have h1r : 1 - r = HahnSeries.single (0 : ℚ) u0inv * β := by dsimp only [r]; ring
        calc β * βinv = (HahnSeries.single (0 : ℚ) u0inv * β) * s := by dsimp only [βinv]; ring
          _ = (1 - r) * s := by rw [← h1r]
          _ = 1 - r ^ N := hgeom
      intro q hq
      rw [hprod, HahnSeries.coeff_sub]
      have hrN0 : (r ^ N).coeff q = 0 := by
        by_contra hne; linarith [hrN_ge q (mem_supp.mpr hne)]
      rw [hrN0, sub_zero]
    obtain ⟨βinv, hβinv, hβ_mul⟩ := hex_inv
    -- Choose constant term `z0 : ZMod p` with `z0 - β_0 * z0 = c_0` (since `z0^p = z0` in `ZMod p`!)
    let z0 : ZMod p := if β.coeff 0 = 1 then 0 else c.coeff 0 * (1 - β.coeff 0)⁻¹
    have hz0_eq : z0 - β.coeff 0 * z0 = c.coeff 0 := by
      dsimp only [z0]
      split_ifs with h1
      · rcases hcond with hne | hc0
        · exact (hne h1).elim
        · rw [hc0]; ring
      · have hne : (1 : ZMod p) - β.coeff 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
        have : c.coeff 0 * (1 - β.coeff 0)⁻¹ - β.coeff 0 * (c.coeff 0 * (1 - β.coeff 0)⁻¹) =
            c.coeff 0 * ((1 - β.coeff 0) * (1 - β.coeff 0)⁻¹) := by ring
        rw [this, mul_inv_cancel₀ hne, mul_one]
    -- Residual `d := c - asOp p β (single 0 z0)` has support strictly `> 0`!
    let z_init : HSeries p := HahnSeries.single (0 : ℚ) z0
    let d : HSeries p := c - asOp p β z_init
    have hd_R1 : InR1 p d := inR1_sub hc (inR1_sub (inR1_pow (inR1_single le_rfl (isZInvP_zero p) _) p)
      (inR1_mul hβ (inR1_single le_rfl (isZInvP_zero p) _)))
    have hd_pos : ∀ q ∈ d.support, 0 < q := by
      intro q hq
      have hge := (hd_R1.1 q hq).1
      by_contra hle
      have hq0 : q = 0 := le_antisymm (not_lt.mp hle) hge
      subst hq0
      rw [mem_supp] at hq
      apply hq
      dsimp only [d, asOp, z_init]
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, hahn_coeff_pow_prime, zero_div,
        HahnSeries.coeff_single, ite_eq_left rfl, mul_comm, HahnSeries.coeff_single_mul, sub_zero,
        mul_comm, hz0_eq, sub_self]
    -- Forward iteration `w_0 = -truncOne (βinv * d)`, `w_{k+1} = truncOne (βinv * w_k ^ p)` raises support by factor `p`!
    let wstep : ℕ → HSeries p :=
      Nat.rec (truncOne (-βinv * d)) (fun _ cur => truncOne (βinv * cur ^ p))
    have hw_R1 : ∀ k : ℕ, InR1 p (wstep k) := by
      intro k; induction k with
      | zero => exact inR1_truncOne (inR1_mul (inR1_neg hβinv) hd_R1)
      | succ k ih => exact inR1_truncOne (inR1_mul hβinv (inR1_pow ih p))
    obtain ⟨δ, hδ, hd_ge⟩ : ∃ δ : ℚ, 0 < δ ∧ ∀ q ∈ d.support, δ ≤ q := by
      by_cases hempty : d.support = ∅
      · exact ⟨1, one_pos, fun q hq => by rw [hempty] at hq; exact hq.elim⟩
      · let S := hd_R1.2.toFinset
        have hSne : S.Nonempty := by
          obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hempty
          exact ⟨q, hd_R1.2.mem_toFinset.mpr hq⟩
        refine ⟨S.min' hSne, hd_pos _ (hd_R1.2.mem_toFinset.mp (Finset.min'_mem S hSne)), fun q hq =>
          Finset.min'_le S q (hd_R1.2.mem_toFinset.mpr hq)⟩
    have hw_ge : ∀ k : ℕ, ∀ q ∈ (wstep k).support, (p : ℚ) ^ k * δ ≤ q := by
      intro k; induction k with
      | zero =>
        intro q hq
        change q ∈ (truncOne (-βinv * d)).support at hq
        rw [mem_supp, truncOne_coeff] at hq
        split_ifs at hq with hlt
        · rw [HahnSeries.coeff_mul] at hq
          obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
          rw [Finset.mem_antidiagonal] at hx
          have h1 := ((inR1_neg hβinv).1 x.1 hx.1).1
          have h2 := hd_ge x.2 hx.2.1
          rw [pow_zero, one_mul, ← hx.2.2]; linarith
        · exact (hq rfl).elim
      | succ k ih =>
        intro q hq
        change q ∈ (truncOne (βinv * (wstep k) ^ p)).support at hq
        rw [mem_supp, truncOne_coeff] at hq
        split_ifs at hq with hlt
        · rw [HahnSeries.coeff_mul] at hq
          obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
          rw [Finset.mem_antidiagonal] at hx
          have h1 := (hβinv.1 x.1 hx.1).1
          have hx2 := hx.2.1
          rw [mem_supp, hahn_coeff_pow_prime] at hx2
          have h2 := ih (x.2 / (p : ℚ)) (mem_supp.mpr hx2)
          have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
          have h2' : (p : ℚ) ^ (k + 1) * δ ≤ x.2 := by
            rw [pow_succ']
            have hm := mul_le_mul_of_nonneg_left h2 hp_pos.le
            rwa [mul_div_cancel₀ x.2 hp_pos.ne', ← mul_assoc] at hm
          rw [← hx.2.2]; linarith
        · exact (hq rfl).elim
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℚ) / δ)
    have hpN_ge : (1 : ℚ) ≤ (p : ℚ) ^ N * δ := by
      have h1 : (1 : ℚ) < (N : ℚ) * δ := (div_lt_iff₀ hδ).mp hN
      have h2 : (N : ℚ) ≤ (p : ℚ) ^ N := by
        have hnat : N ≤ p ^ N := le_trans (Nat.lt_two_pow_self (n := N)).le
          (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le N)
        exact_mod_cast hnat
      nlinarith
    have hwN_zero : TruncEq ((wstep N) ^ p) 0 := by
      intro q hq
      rw [HahnSeries.coeff_zero, hahn_coeff_pow_prime]
      by_contra hne
      have h := hw_ge N (q / (p : ℚ)) (mem_supp.mpr hne)
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hq1 : (p : ℚ) ≤ q := by
        have hm := mul_le_mul_of_nonneg_left (hpN_ge.trans h) hp_pos.le
        rwa [mul_one, mul_div_cancel₀ q hp_pos.ne'] at hm
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
      linarith
    let w : HSeries p := ∑ k ∈ Finset.range (N + 1), wstep k
    have hw_in : InR1 p w := inR1_sum _ _ fun k _ => hw_R1 k
    have hw_sol : TruncEq (asOp p β w) d := by
      unfold asOp
      have hwp : w ^ p = ∑ k ∈ Finset.range (N + 1), (wstep k) ^ p := by dsimp only [w]; rw [sum_pow_char]
      have hβw0 : TruncEq (β * wstep 0) (-d) := by
        have h1 := truncEq_mul_nonneg (fun q hq => (hβ.1 q hq).1) (fun q hq => (hβ.1 q hq).1)
          (fun q hq => ((hw_R1 0).1 q hq).1) (fun q hq => ((inR1_mul (inR1_neg hβinv) hd_R1).1 q hq).1)
          (truncEq_refl β) (truncOne_truncEq (-βinv * d))
        have h2 : β * (-βinv * d) = -(β * βinv) * d := by ring
        rw [h2] at h1
        have h3 := truncEq_mul_nonneg (fun q hq => (inRHahn_mul hβ.1 hβinv.1 q hq).1)
          (fun q hq => ((inR1_one p).1 q hq).1) (fun q hq => (hd_R1.1 q hq).1)
          (fun q hq => (hd_R1.1 q hq).1) hβ_mul (truncEq_refl d)
        intro q hq
        rw [h1 q hq, neg_mul, HahnSeries.coeff_neg, HahnSeries.coeff_neg, h3 q hq, one_mul]
      have hβwk (k : ℕ) : TruncEq (β * wstep (k + 1)) ((wstep k) ^ p) := by
        have h1 := truncEq_mul_nonneg (fun q hq => (hβ.1 q hq).1) (fun q hq => (hβ.1 q hq).1)
          (fun q hq => ((hw_R1 (k + 1)).1 q hq).1)
          (fun q hq => ((inR1_mul hβinv (inR1_pow (hw_R1 k) p)).1 q hq).1)
          (truncEq_refl β) (truncOne_truncEq (βinv * (wstep k) ^ p))
        have h2 : β * (βinv * (wstep k) ^ p) = (β * βinv) * (wstep k) ^ p := by ring
        rw [h2] at h1
        have h3 := truncEq_mul_nonneg (fun q hq => (inRHahn_mul hβ.1 hβinv.1 q hq).1)
          (fun q hq => ((inR1_one p).1 q hq).1)
          (fun q hq => ((inR1_pow (hw_R1 k) p).1 q hq).1)
          (fun q hq => ((inR1_pow (hw_R1 k) p).1 q hq).1) hβ_mul (truncEq_refl _)
        intro q hq
        rw [h1 q hq, h3 q hq, one_mul]
      intro q hq
      rw [HahnSeries.coeff_sub, hwp, Finset.mul_sum, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hmid : ∑ k ∈ Finset.range N, (β * wstep (k + 1)).coeff q =
          ∑ k ∈ Finset.range N, ((wstep k) ^ p).coeff q := by
        apply Finset.sum_congr rfl; intro k _; exact hβwk k q hq
      have hlast : ((wstep N) ^ p).coeff q = 0 := by simpa using hwN_zero q hq
      have hfirst : (β * wstep 0).coeff q = -d.coeff q := by
        simpa [HahnSeries.coeff_neg] using hβw0 q hq
      rw [hmid, hlast, hfirst]; ring
    refine ⟨z_init + w, inR1_add (inR1_single le_rfl (isZInvP_zero p) _) hw_in, ?_⟩
    have hadd : asOp p β (z_init + w) = asOp p β z_init + asOp p β w := by
      unfold asOp; rw [add_pow_char, mul_add]; ring
    intro q hq
    rw [hadd, HahnSeries.coeff_add, hw_sol q hq]
    dsimp only [d]; rw [HahnSeries.coeff_sub]; ring

/-- **Exact Twisted Ray Invariant $\Psi_{u_0, \delta_0}^{(E)}(c)$:**
For $u_0 \in \mathbb{F}_p^\times$, threshold $E = p B \le 1$, and primitive ray $\delta_0 \in (B, p B]$:
sums `u0⁻¹^k * c.coeff (E - δ₀ / p^k)` over all `k : ℕ` with `E - δ₀ / p^k ∈ c.support`! -/
def twistedRayInv (p : ℕ) (u0 : ZMod p) (E δ0 : ℚ) (c : HSeries p) : ZMod p := by
  classical
  exact if hfin : c.support.Finite then
    ∑ q ∈ hfin.toFinset,
      if h : ∃ k : ℕ, q = E - δ0 / (p : ℚ) ^ k then
        (u0⁻¹) ^ (Nat.find h) * c.coeff q
      else 0
  else 0

/-- Helper: in `twistedRayInv`, the step index `k` with `q = E - δ0 / p^k` is unique whenever `δ0 > 0`. -/
private theorem ray_step_unique (p : ℕ) [Fact p.Prime] {E δ0 : ℚ} (hδ0 : 0 < δ0) {k₁ k₂ : ℕ}
    (heq : E - δ0 / (p : ℚ) ^ k₁ = E - δ0 / (p : ℚ) ^ k₂) : k₁ = k₂ := by
  have h1 : δ0 / (p : ℚ) ^ k₁ = δ0 / (p : ℚ) ^ k₂ := by linarith
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpow : (p : ℚ) ^ k₁ = (p : ℚ) ^ k₂ := by
    have hmul : δ0 * (p : ℚ) ^ k₂ = δ0 * (p : ℚ) ^ k₁ := by
      have := (div_eq_div_iff (pow_pos hp_pos k₁).ne' (pow_pos hp_pos k₂).ne').mp h1
      linarith
    exact (mul_left_cancel₀ hδ0.ne' hmul).symm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_pow_right₀ hp_gt1 hlt).ne hpow
  · exact (pow_lt_pow_right₀ hp_gt1 hgt).ne' hpow

/-- Explicit finite-range evaluation of `twistedRayInv` when every ray term in `c.support` has `k < K`. -/
theorem twistedRayInv_eq_sum_range (p : ℕ) [Fact p.Prime] (u0 : ZMod p) {E δ0 : ℚ} (hδ0 : 0 < δ0)
    {c : HSeries p} (hc : c.support.Finite) (K : ℕ)
    (hK : ∀ k : ℕ, K ≤ k → c.coeff (E - δ0 / (p : ℚ) ^ k) = 0) :
    twistedRayInv p u0 E δ0 c = ∑ k ∈ Finset.range K, (u0⁻¹) ^ k * c.coeff (E - δ0 / (p : ℚ) ^ k) := by
  classical
  have hdef : twistedRayInv p u0 E δ0 c =
      ∑ q ∈ hc.toFinset,
        if h : ∃ k : ℕ, q = E - δ0 / (p : ℚ) ^ k then
          (u0⁻¹) ^ (Nat.find h) * c.coeff q
        else 0 := by
    unfold twistedRayInv
    simp only [hc, ↓reduceDIte]
  rw [hdef]
  let filtQ := hc.toFinset.filter (fun q => ∃ k : ℕ, q = E - δ0 / (p : ℚ) ^ k)
  have hQsub : (∑ q ∈ hc.toFinset,
        if h : ∃ k : ℕ, q = E - δ0 / (p : ℚ) ^ k then (u0⁻¹) ^ (Nat.find h) * c.coeff q else 0) =
      ∑ q ∈ filtQ,
        if h : ∃ k : ℕ, q = E - δ0 / (p : ℚ) ^ k then (u0⁻¹) ^ (Nat.find h) * c.coeff q else 0 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnot
    have hnex : ¬ ∃ k : ℕ, q = E - δ0 / (p : ℚ) ^ k := fun h => hnot (Finset.mem_filter.mpr ⟨hq, h⟩)
    simp only [hnex, ↓reduceDIte]
  rw [hQsub]
  symm
  let filtK := (Finset.range K).filter (fun k => E - δ0 / (p : ℚ) ^ k ∈ hc.toFinset)
  have hKsub : ∑ k ∈ Finset.range K, (u0⁻¹) ^ k * c.coeff (E - δ0 / (p : ℚ) ^ k) =
      ∑ k ∈ filtK, (u0⁻¹) ^ k * c.coeff (E - δ0 / (p : ℚ) ^ k) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hnot
    simp only [Finset.mem_filter, hk, true_and, Set.Finite.mem_toFinset, mem_supp,
      not_not] at hnot
    rw [hnot, mul_zero]
  rw [hKsub]
  apply Finset.sum_bij (fun k _ => E - δ0 / (p : ℚ) ^ k)
  · intro k hk
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, ⟨k, rfl⟩⟩
  · intro k₁ _ k₂ _ heq; exact ray_step_unique p hδ0 heq
  · intro q hq
    obtain ⟨hq_mem, ⟨k, rfl⟩⟩ := Finset.mem_filter.mp hq
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hq_mem⟩, rfl⟩
    by_contra hge
    have h0 := hK k (not_lt.mp hge)
    exact (mem_supp.mp (hc.mem_toFinset.mp hq_mem)) h0
  · intro k _
    have hex : ∃ j : ℕ, E - δ0 / (p : ℚ) ^ k = E - δ0 / (p : ℚ) ^ j := ⟨k, rfl⟩
    have hfind : Nat.find hex = k := ray_step_unique p hδ0 (Nat.find_spec hex).symm
    simp only [hex, ↓reduceDIte, hfind]

/-- **Core Telescoping Lemma:** For EVERY `z ∈ R_1`, `u0 ≠ 0`, `α ∈ (0, 1 - 1/p]`, `B = α / (p - 1)`,
and EVERY primitive ray `δ0 ∈ (B, p * B]`:
`twistedRayInv p u0 (p * B) δ0 (truncOne (asOp p (single α u0) z)) = 0`! -/
theorem twistedRayInv_asOp_eq_zero (p : ℕ) [Fact p.Prime] {u0 : ZMod p} (hu0 : u0 ≠ 0)
    {α : ℚ} (hα0 : 0 < α) (hα1 : α ≤ 1 - (1 : ℚ) / (p : ℚ))
    {δ0 : ℚ} (hδ_lo : α / ((p : ℚ) - 1) < δ0) (_hδ_hi : δ0 ≤ (p : ℚ) * (α / ((p : ℚ) - 1)))
    {z : HSeries p} (hz : InR1 p z) :
    twistedRayInv p u0 ((p : ℚ) * (α / ((p : ℚ) - 1))) δ0
      (truncOne (asOp p (HahnSeries.single α u0) z)) = 0 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  let B : ℚ := α / ((p : ℚ) - 1)
  let E : ℚ := (p : ℚ) * B
  have hB_pos : 0 < B := div_pos hα0 hpm1_pos
  have hδ0_pos : 0 < δ0 := lt_trans hB_pos hδ_lo
  have hE_le1 : E ≤ 1 := by
    dsimp only [E, B]
    have h1 : (p : ℚ) * (α / ((p : ℚ) - 1)) ≤ 1 ↔ α ≤ ((p : ℚ) - 1) / (p : ℚ) := by
      rw [mul_div_assoc', div_le_one hpm1_pos, le_div_iff₀ hp_pos]; ring_nf
    rw [h1]
    have h2 : ((p : ℚ) - 1) / (p : ℚ) = 1 - (1 : ℚ) / (p : ℚ) := by field_simp [hp_pos.ne']
    rwa [h2]
  -- Since `z.support` is finite, find `K` so NO element of `z.support` lies in `[B - δ0 / p^K, B)`!
  have hex_K : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → z.coeff (B - δ0 / (p : ℚ) ^ (k + 1)) = 0 := by
    let S_lt := (hz.2.toFinset).filter (fun q => q < B)
    by_cases hSne : S_lt.Nonempty
    · let qmax := S_lt.max' hSne
      have hqmax_lt : qmax < B := (Finset.mem_filter.mp (Finset.max'_mem S_lt hSne)).2
      have hgap : 0 < B - qmax := by linarith
      obtain ⟨K, hK⟩ := exists_nat_gt (δ0 / (B - qmax))
      refine ⟨K, fun k hk => ?_⟩
      by_contra hne
      have hmem : B - δ0 / (p : ℚ) ^ (k + 1) ∈ S_lt := by
        refine Finset.mem_filter.mpr ⟨hz.2.mem_toFinset.mpr (mem_supp.mpr hne), ?_⟩
        have hpos : 0 < δ0 / (p : ℚ) ^ (k + 1) := div_pos hδ0_pos (pow_pos hp_pos _)
        linarith
      have hle : B - δ0 / (p : ℚ) ^ (k + 1) ≤ qmax := Finset.le_max' S_lt _ hmem
      have h1 : δ0 / (B - qmax) < (p : ℚ) ^ (k + 1) := by
        have hnat : K ≤ p ^ (k + 1) := le_trans (by omega : K ≤ k + 1)
          (le_trans (Nat.lt_two_pow_self (n := k + 1)).le
            (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le (k + 1)))
        have h2 : (K : ℚ) ≤ (p : ℚ) ^ (k + 1) := by exact_mod_cast hnat
        linarith
      have h2 : δ0 / (p : ℚ) ^ (k + 1) < B - qmax := by
        rw [div_lt_iff₀ (pow_pos hp_pos _)]
        have := (div_lt_iff₀ hgap).mp h1
        linarith
      linarith
    · refine ⟨0, fun k _ => ?_⟩
      by_contra hne
      have hmem : B - δ0 / (p : ℚ) ^ (k + 1) ∈ S_lt :=
        Finset.mem_filter.mpr ⟨hz.2.mem_toFinset.mpr (mem_supp.mpr hne), by
          have : 0 < δ0 / (p : ℚ) ^ (k + 1) := div_pos hδ0_pos (pow_pos hp_pos _)
          linarith⟩
      exact hSne ⟨_, hmem⟩
  obtain ⟨K, hK⟩ := hex_K
  let f : HSeries p := truncOne (asOp p (HahnSeries.single α u0) z)
  have hf_fin : f.support.Finite := by
    have h1 : (asOp p (HahnSeries.single α u0) z).support.Finite :=
      support_finite_sub (support_finite_pow hz.2 p)
        (support_finite_mul (support_finite_single α u0) hz.2)
    apply h1.subset
    intro q hq
    rw [mem_supp, truncOne_coeff] at hq
    split_ifs at hq with hlt
    · exact mem_supp.mpr hq
    · exact (hq rfl).elim
  -- Exact term formula at `E - δ0 / p^k < E ≤ 1`!
  have hB_eq : E - α = B := by
    dsimp only [E, B]; field_simp [hpm1_pos.ne']; ring
  have hcoeff_k (k : ℕ) : f.coeff (E - δ0 / (p : ℚ) ^ k) =
      z.coeff (B - δ0 / (p : ℚ) ^ (k + 1)) - u0 * z.coeff (B - δ0 / (p : ℚ) ^ k) := by
    have hlt1 : E - δ0 / (p : ℚ) ^ k < 1 := by
      have hpos : 0 < δ0 / (p : ℚ) ^ k := div_pos hδ0_pos (pow_pos hp_pos k)
      linarith
    dsimp only [f, asOp]
    rw [truncOne_coeff, ite_eq_left hlt1, HahnSeries.coeff_sub, hahn_coeff_pow_prime,
      HahnSeries.coeff_single_mul]
    have hdiv : (E - δ0 / (p : ℚ) ^ k) / (p : ℚ) = B - δ0 / (p : ℚ) ^ (k + 1) := by
      dsimp only [E]
      rw [sub_div, mul_div_cancel_left₀ B hp_pos.ne', div_div, ← pow_succ]
    have hsub : E - δ0 / (p : ℚ) ^ k - α = B - δ0 / (p : ℚ) ^ k := by linarith [hB_eq]
    rw [hdiv, hsub]
  have hK1 : ∀ k : ℕ, K + 1 ≤ k → f.coeff (E - δ0 / (p : ℚ) ^ k) = 0 := by
    intro k hk
    rw [hcoeff_k k]
    have h1 := hK k (by omega)
    have h2 : z.coeff (B - δ0 / (p : ℚ) ^ k) = 0 := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact hK k' (by omega)
    rw [h1, h2, mul_zero, sub_self]
  rw [twistedRayInv_eq_sum_range p u0 hδ0_pos hf_fin (K + 1) hK1]
  simp_rw [hcoeff_k]
  -- Telescoping sum `∑ k ∈ range (K+1), (u0⁻¹)^k * (y (k+1) - u0 * y k) = (u0⁻¹)^K * y (K+1) - u0 * y 0`!
  let y : ℕ → ZMod p := fun k => z.coeff (B - δ0 / (p : ℚ) ^ k)
  have hy0 : y 0 = 0 := by
    dsimp only [y]; rw [pow_zero, div_one]
    by_contra hne
    have hnn := (hz.1 (B - δ0) (mem_supp.mpr hne)).1
    linarith [hδ_lo]
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (u0⁻¹) ^ k * (y (k + 1) - u0 * y k) =
      (u0⁻¹) ^ n * y (n + 1) - u0 * y 0 := by
    intro n; induction n with
    | zero => simp [pow_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hmul : (u0⁻¹) ^ (m + 1) * u0 = (u0⁻¹) ^ m := by
        rw [pow_succ, mul_assoc, inv_mul_cancel₀ hu0, mul_one]
      calc (u0⁻¹) ^ m * y (m + 1) - u0 * y 0 + (u0⁻¹) ^ (m + 1) * (y (m + 2) - u0 * y (m + 1))
          = (u0⁻¹) ^ (m + 1) * y (m + 2) - u0 * y 0 +
            ((u0⁻¹) ^ m - (u0⁻¹) ^ (m + 1) * u0) * y (m + 1) := by ring
        _ = (u0⁻¹) ^ (m + 1) * y (m + 2) - u0 * y 0 := by rw [hmul, sub_self, zero_mul, add_zero]
  change ∑ k ∈ Finset.range (K + 1), (u0⁻¹) ^ k * (y (k + 1) - u0 * y k) = 0
  rw [htel K, hy0, mul_zero, sub_zero]
  have hyK : y (K + 1) = 0 := hK K le_rfl
  rw [hyK, mul_zero]

/-- Helper: every `q < E` with `0 ≤ q` (where `E = p * B > 0`) decomposes uniquely as
`q = E - δ0 / p^k` with `B < δ0 ≤ E` and `k : ℕ`! -/
private theorem exists_ray_decomp (p : ℕ) [Fact p.Prime] {B : ℚ} (_hB : 0 < B) {q : ℚ}
    (hq0 : 0 ≤ q) (hqE : q < (p : ℚ) * B) :
    ∃ (δ0 : ℚ) (k : ℕ), B < δ0 ∧ δ0 ≤ (p : ℚ) * B ∧ q = (p : ℚ) * B - δ0 / (p : ℚ) ^ k := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let δ : ℚ := (p : ℚ) * B - q
  have hδ_pos : 0 < δ := by linarith
  have hδ_le : δ ≤ (p : ℚ) * B := by linarith
  -- Exists `n : ℕ` with `B < p^n * δ`!
  have hex : ∃ n : ℕ, B < (p : ℚ) ^ n * δ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (B / δ)
    refine ⟨n, ?_⟩
    have h1 : B < (n : ℚ) * δ := (div_lt_iff₀ hδ_pos).mp hn
    have h2 : (n : ℚ) ≤ (p : ℚ) ^ n := by
      have hnat : n ≤ p ^ n := le_trans (Nat.lt_two_pow_self (n := n)).le
        (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le n)
      exact_mod_cast hnat
    nlinarith
  classical
  let k := Nat.find hex
  have hk_gt : B < (p : ℚ) ^ k * δ := Nat.find_spec hex
  have hk_le : (p : ℚ) ^ k * δ ≤ (p : ℚ) * B := by
    cases hk0 : k with
    | zero => simpa using hδ_le
    | succ m =>
      have hm : ¬ (B < (p : ℚ) ^ m * δ) := Nat.find_min hex (by omega)
      have hm_le : (p : ℚ) ^ m * δ ≤ B := not_lt.mp hm
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hm_le hp_pos.le
  refine ⟨(p : ℚ) ^ k * δ, k, hk_gt, hk_le, ?_⟩
  rw [mul_div_cancel_left₀ δ (pow_pos hp_pos k).ne']
  dsimp only [δ]; ring

/-- Helper: in `exists_ray_decomp`, the primitive ray `δ0 ∈ (B, p * B]` is UNIQUE! -/
private theorem ray_decomp_unique (p : ℕ) [Fact p.Prime] {B : ℚ} (hB : 0 < B)
    {δ₁ δ₂ : ℚ} {k₁ k₂ : ℕ}
    (h1lo : B < δ₁) (h1hi : δ₁ ≤ (p : ℚ) * B)
    (h2lo : B < δ₂) (h2hi : δ₂ ≤ (p : ℚ) * B)
    (heq : (p : ℚ) * B - δ₁ / (p : ℚ) ^ k₁ = (p : ℚ) * B - δ₂ / (p : ℚ) ^ k₂) :
    δ₁ = δ₂ ∧ k₁ = k₂ := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hdiv : δ₁ / (p : ℚ) ^ k₁ = δ₂ / (p : ℚ) ^ k₂ := by linarith
  have hk : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, k₂ = k₁ + (d + 1) := ⟨k₂ - k₁ - 1, by omega⟩
      rw [pow_add, ← div_div] at hdiv
      have h1 : δ₁ = δ₂ / (p : ℚ) ^ (d + 1) := by
        have hm := congrArg (· * (p : ℚ) ^ k₁) hdiv
        rw [div_mul_cancel₀ _ (pow_pos hp_pos k₁).ne', div_right_comm,
          div_mul_cancel₀ _ (pow_pos hp_pos k₁).ne'] at hm
        exact hm
      have hpow : (p : ℚ) ≤ (p : ℚ) ^ (d + 1) := by
        rw [pow_succ']
        have h1' : (1 : ℚ) ≤ (p : ℚ) ^ d := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
        nlinarith
      have h2 : δ₂ / (p : ℚ) ^ (d + 1) ≤ B := by
        rw [div_le_iff₀ (pow_pos hp_pos _)]; nlinarith
      linarith
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, k₁ = k₂ + (d + 1) := ⟨k₁ - k₂ - 1, by omega⟩
      rw [pow_add, ← div_div] at hdiv
      have h1 : δ₂ = δ₁ / (p : ℚ) ^ (d + 1) := by
        have hm := congrArg (· * (p : ℚ) ^ k₂) hdiv.symm
        rw [div_mul_cancel₀ _ (pow_pos hp_pos k₂).ne', div_right_comm,
          div_mul_cancel₀ _ (pow_pos hp_pos k₂).ne'] at hm
        exact hm
      have hpow : (p : ℚ) ≤ (p : ℚ) ^ (d + 1) := by
        rw [pow_succ']
        have h1' : (1 : ℚ) ≤ (p : ℚ) ^ d := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
        nlinarith
      have h2 : δ₁ / (p : ℚ) ^ (d + 1) ≤ B := by
        rw [div_le_iff₀ (pow_pos hp_pos _)]; nlinarith
      linarith
  subst hk
  have hm := congrArg (· * (p : ℚ) ^ k₁) hdiv
  simp only [div_mul_cancel₀ _ (pow_pos hp_pos k₁).ne'] at hm
  exact ⟨hm, rfl⟩

/-- Helper: solving `z^p - u0 * t^α * z ≡ c_gt (mod t)` in `R_1` when `c_gt` has support strictly above `E = p * B`! -/
private theorem R1_solve_above_threshold (p : ℕ) [Fact p.Prime] {u0 : ZMod p} (hu0 : u0 ≠ 0)
    {α : ℚ} (hα0 : 0 < α) (hαp : IsZInvP p α)
    {c_gt : HSeries p} (hc : InR1 p c_gt)
    (hgt : ∀ q ∈ c_gt.support, (p : ℚ) * (α / ((p : ℚ) - 1)) < q) :
    ∃ z : HSeries p, InR1 p z ∧ TruncEq (asOp p (HahnSeries.single α u0) z) c_gt := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  let B : ℚ := α / ((p : ℚ) - 1)
  let E : ℚ := (p : ℚ) * B
  have hE_sub : E - α = B := by dsimp only [E, B]; field_simp [hpm1_pos.ne']; ring
  -- Strict gap `ε > 0` with `∀ q ∈ c_gt.support, E + ε ≤ q`!
  obtain ⟨ε, hε, hc_ge⟩ : ∃ ε : ℚ, 0 < ε ∧ ∀ q ∈ c_gt.support, E + ε ≤ q := by
    by_cases hempty : c_gt.support = ∅
    · exact ⟨1, one_pos, fun q hq => by rw [hempty] at hq; exact hq.elim⟩
    · let S := hc.2.toFinset
      have hSne : S.Nonempty := by
        obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hempty
        exact ⟨q, hc.2.mem_toFinset.mpr hq⟩
      let qmin := S.min' hSne
      have hqmin := hgt qmin (hc.2.mem_toFinset.mp (Finset.min'_mem S hSne))
      refine ⟨qmin - E, by linarith, fun q hq => ?_⟩
      have hle := Finset.min'_le S q (hc.2.mem_toFinset.mpr hq)
      linarith
  -- Forward shift operator `shiftNeg f := single (-α) (u0⁻¹) * f`!
  let invβ : HSeries p := HahnSeries.single (-α) (u0⁻¹)
  have hmul_invβ (f : HSeries p) : HahnSeries.single α u0 * (invβ * f) = f := by
    dsimp only [invβ]
    rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hu0]
    exact one_mul f
  -- Iterate `w 0 = truncOne (-invβ * c_gt)`, `w (k+1) = truncOne (invβ * (w k)^p)`!
  let wstep : ℕ → HSeries p :=
    Nat.rec (truncOne (-(invβ * c_gt))) (fun _ cur => truncOne (invβ * cur ^ p))
  -- Prove simultaneously: support `≥ B + p^k * ε` (hence `≥ 0`!), `IsZInvP`, and `Finite`!
  have hw_spec : ∀ k : ℕ, InR1 p (wstep k) ∧ ∀ q ∈ (wstep k).support, B + (p : ℚ) ^ k * ε ≤ q := by
    intro k; induction k with
    | zero =>
      have hsupp : ∀ q ∈ (wstep 0).support, B + (p : ℚ) ^ 0 * ε ≤ q ∧ IsZInvP p q := by
        intro q hq
        change q ∈ (truncOne (-(invβ * c_gt))).support at hq
        rw [mem_supp, truncOne_coeff] at hq
        split_ifs at hq with hlt
        · rw [HahnSeries.coeff_neg, neg_ne_zero] at hq
          dsimp only [invβ] at hq
          rw [HahnSeries.coeff_single_mul, sub_neg_eq_add] at hq
          have hmem : q + α ∈ c_gt.support := mem_supp.mpr (right_ne_zero_of_mul hq)
          have h1 := hc_ge (q + α) hmem
          have h2 := (hc.1 (q + α) hmem).2
          refine ⟨by rw [pow_zero, one_mul]; linarith [hE_sub], ?_⟩
          have hsub := isZInvP_sub h2 hαp
          rwa [add_sub_cancel_right] at hsub
        · exact (hq rfl).elim
      have hfin : (wstep 0).support.Finite := by
        have h1 := support_finite_neg (support_finite_mul (support_finite_single (-α) u0⁻¹) hc.2)
        apply h1.subset
        intro q hq
        change q ∈ (truncOne (-(invβ * c_gt))).support at hq
        rw [mem_supp, truncOne_coeff] at hq
        split_ifs at hq with hlt
        · exact mem_supp.mpr hq
        · exact (hq rfl).elim
      have hB_pos : 0 < B := div_pos hα0 hpm1_pos
      exact ⟨⟨fun q hq => ⟨by linarith [(hsupp q hq).1, hB_pos, hε], (hsupp q hq).2⟩, hfin⟩,
        fun q hq => (hsupp q hq).1⟩
    | succ k ih =>
      obtain ⟨ih_R1, ih_ge⟩ := ih
      have hsupp : ∀ q ∈ (wstep (k + 1)).support, B + (p : ℚ) ^ (k + 1) * ε ≤ q ∧ IsZInvP p q := by
        intro q hq
        change q ∈ (truncOne (invβ * (wstep k) ^ p)).support at hq
        rw [mem_supp, truncOne_coeff] at hq
        split_ifs at hq with hlt
        · dsimp only [invβ] at hq
          rw [HahnSeries.coeff_single_mul, sub_neg_eq_add, hahn_coeff_pow_prime] at hq
          have hmem : (q + α) / (p : ℚ) ∈ (wstep k).support :=
            mem_supp.mpr (right_ne_zero_of_mul hq)
          have h1 := ih_ge _ hmem
          have h2 := (ih_R1.1 _ hmem).2
          have hq_ge : B + (p : ℚ) ^ (k + 1) * ε ≤ q := by
            have hm := mul_le_mul_of_nonneg_left h1 hp_pos.le
            rw [mul_div_cancel₀ (q + α) hp_pos.ne'] at hm
            rw [pow_succ']
            have h3 : (p : ℚ) * (B + (p : ℚ) ^ k * ε) = E + (p : ℚ) * (p : ℚ) ^ k * ε := by
              dsimp only [E]; ring
            linarith [hE_sub, h3]
          refine ⟨hq_ge, ?_⟩
          have hmul := isZInvP_mul_p h2
          rw [mul_div_cancel₀ (q + α) hp_pos.ne'] at hmul
          have hsub := isZInvP_sub hmul hαp
          rwa [add_sub_cancel_right] at hsub
        · exact (hq rfl).elim
      have hfin : (wstep (k + 1)).support.Finite := by
        have h1 := support_finite_mul (support_finite_single (-α) u0⁻¹) (support_finite_pow ih_R1.2 p)
        apply h1.subset
        intro q hq
        change q ∈ (truncOne (invβ * (wstep k) ^ p)).support at hq
        rw [mem_supp, truncOne_coeff] at hq
        split_ifs at hq with hlt
        · exact mem_supp.mpr hq
        · exact (hq rfl).elim
      have hB_pos : 0 < B := div_pos hα0 hpm1_pos
      have hp_nn : (0 : ℚ) ≤ (p : ℚ) ^ (k + 1) * ε := mul_nonneg (pow_nonneg hp_pos.le _) hε.le
      exact ⟨⟨fun q hq => ⟨by linarith [(hsupp q hq).1, hB_pos, hp_nn], (hsupp q hq).2⟩, hfin⟩,
        fun q hq => (hsupp q hq).1⟩
  -- Choose `N` so `(p : ℚ) ^ N * ε ≥ 1`, forcing `(wstep N) ^ p ≡ 0 (mod t)`!
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℚ) / ε)
  have hwN0 : TruncEq ((wstep N) ^ p) 0 := by
    intro q hq
    rw [HahnSeries.coeff_zero, hahn_coeff_pow_prime]
    by_contra hne
    have h1 := (hw_spec N).2 (q / (p : ℚ)) (mem_supp.mpr hne)
    have h2 : (1 : ℚ) < (N : ℚ) * ε := (div_lt_iff₀ hε).mp hN
    have h3 : (N : ℚ) ≤ (p : ℚ) ^ N := by
      have hnat : N ≤ p ^ N := le_trans (Nat.lt_two_pow_self (n := N)).le
        (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le N)
      exact_mod_cast hnat
    have hB_pos : 0 < B := div_pos hα0 hpm1_pos
    have h4 : (1 : ℚ) ≤ q / (p : ℚ) := by nlinarith
    have h5 : (p : ℚ) ≤ q := by
      have hm := mul_le_mul_of_nonneg_left h4 hp_pos.le
      rwa [mul_one, mul_div_cancel₀ q hp_pos.ne'] at hm
    linarith
  let z : HSeries p := ∑ k ∈ Finset.range (N + 1), wstep k
  refine ⟨z, inR1_sum _ _ fun k _ => (hw_spec k).1, ?_⟩
  unfold asOp
  have hzp : z ^ p = ∑ k ∈ Finset.range (N + 1), (wstep k) ^ p := by dsimp only [z]; rw [sum_pow_char]
  have hβw0 : TruncEq (HahnSeries.single α u0 * wstep 0) (-c_gt) := by
    intro q hq
    rw [HahnSeries.coeff_single_mul]
    change u0 * (truncOne (-(invβ * c_gt))).coeff (q - α) = (-c_gt).coeff q
    rw [truncOne_coeff, ite_eq_left (by linarith : q - α < 1), HahnSeries.coeff_neg]
    dsimp only [invβ]
    rw [HahnSeries.coeff_single_mul, sub_neg_eq_add, sub_add_cancel, HahnSeries.coeff_neg]
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
  have hβwk (k : ℕ) : TruncEq (HahnSeries.single α u0 * wstep (k + 1)) ((wstep k) ^ p) := by
    intro q hq
    rw [HahnSeries.coeff_single_mul]
    change u0 * (truncOne (invβ * (wstep k) ^ p)).coeff (q - α) = ((wstep k) ^ p).coeff q
    rw [truncOne_coeff, ite_eq_left (by linarith : q - α < 1)]
    dsimp only [invβ]
    rw [HahnSeries.coeff_single_mul, sub_neg_eq_add, sub_add_cancel]
    rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
  intro q hq
  rw [HahnSeries.coeff_sub, hzp, Finset.mul_sum, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∑ k ∈ Finset.range N, (HahnSeries.single α u0 * wstep (k + 1)).coeff q =
      ∑ k ∈ Finset.range N, ((wstep k) ^ p).coeff q := by
    apply Finset.sum_congr rfl; intro k _; exact hβwk k q hq
  have hlast : ((wstep N) ^ p).coeff q = 0 := by simpa using hwN0 q hq
  have hfirst : (HahnSeries.single α u0 * wstep 0).coeff q = -c_gt.coeff q := by
    simpa [HahnSeries.coeff_neg] using hβw0 q hq
  rw [hmid, hlast, hfirst]; ring

/-- **Regimes 4 & 5 (COMPLETE EXACT CRITICAL & SUBCRITICAL CLASSIFICATION IN $R_1$):**
For EVERY prime `p`, `u0 ≠ 0`, `α ∈ (0, 1 - 1/p]` with `IsZInvP p α`, `B = α / (p - 1)`,
`E = p * B ≤ 1`, and ANY `c ∈ R_1`:
`∃ z ∈ R_1, z^p - u0 * t^α * z ≡ c (mod t)` **IF AND ONLY IF**:
1. For EVERY primitive ray `δ0 ∈ (B, E]`, the twisted ray invariant vanishes:
   `twistedRayInv p u0 E δ0 (truncOne c) = 0`, **AND**
2. If `E < 1` and `u0 = 1`, the threshold digit vanishes: `c.coeff E = 0`! -/
theorem R1_single_crit_subcrit_iff (p : ℕ) [Fact p.Prime] {u0 : ZMod p} (hu0 : u0 ≠ 0)
    {α : ℚ} (hα0 : 0 < α) (hα1 : α ≤ 1 - (1 : ℚ) / (p : ℚ)) (hαp : IsZInvP p α)
    {c : HSeries p} (hc : InR1 p c) :
    (∃ z : HSeries p, InR1 p z ∧ TruncEq (asOp p (HahnSeries.single α u0) z) c) ↔
    ((∀ δ0 : ℚ, α / ((p : ℚ) - 1) < δ0 → δ0 ≤ (p : ℚ) * (α / ((p : ℚ) - 1)) →
        twistedRayInv p u0 ((p : ℚ) * (α / ((p : ℚ) - 1))) δ0 (truncOne c) = 0) ∧
     ((p : ℚ) * (α / ((p : ℚ) - 1)) < 1 → u0 = 1 → c.coeff ((p : ℚ) * (α / ((p : ℚ) - 1))) = 0)) := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    linarith
  set B : ℚ := α / ((p : ℚ) - 1)
  set E : ℚ := (p : ℚ) * B
  have hB_pos : 0 < B := div_pos hα0 hpm1_pos
  have hE_le1 : E ≤ 1 := by
    dsimp only [E, B]
    have h1 : (p : ℚ) * (α / ((p : ℚ) - 1)) ≤ 1 ↔ α ≤ ((p : ℚ) - 1) / (p : ℚ) := by
      rw [mul_div_assoc', div_le_one hpm1_pos, le_div_iff₀ hp_pos]; ring_nf
    rw [h1]
    have h2 : ((p : ℚ) - 1) / (p : ℚ) = 1 - (1 : ℚ) / (p : ℚ) := by field_simp [hp_pos.ne']
    rwa [h2]
  have hE_sub : E - α = B := by dsimp only [E, B]; field_simp [hpm1_pos.ne']; ring
  constructor
  · rintro ⟨z, hz, htr⟩
    refine ⟨fun δ0 hlo hhi => ?_, fun hElt1 hu1 => ?_⟩
    · have hteq : truncOne (asOp p (HahnSeries.single α u0) z) = truncOne c := by
        ext q; rw [truncOne_coeff, truncOne_coeff]; split_ifs with hlt
        · exact htr q hlt
        · rfl
      rw [← hteq]
      exact twistedRayInv_asOp_eq_zero p hu0 hα0 hα1 hlo hhi hz
    · have hE := htr E hElt1
      unfold asOp at hE
      rw [HahnSeries.coeff_sub, hahn_coeff_pow_prime, HahnSeries.coeff_single_mul, hE_sub, hu1, one_mul] at hE
      have hdiv : E / (p : ℚ) = B := mul_div_cancel_left₀ B hp_pos.ne'
      rw [hdiv, sub_self] at hE
      exact hE.symm
  · rintro ⟨hrays, hdig⟩
    -- Split `truncOne c = c_lt + c_eq + c_gt`!
    let tc := truncOne c
    have htc : InR1 p tc := inR1_truncOne hc
    let c_lt : HSeries p := HahnSeries.mk (fun q => if q < E then tc.coeff q else 0)
      (tc.isPWO_support.mono fun q hq => by
        simp only [Function.mem_support] at hq; split_ifs at hq with h
        · exact mem_supp.mpr hq
        · exact (hq rfl).elim)
    let c_eq : HSeries p := HahnSeries.single E (tc.coeff E)
    let c_gt : HSeries p := HahnSeries.mk (fun q => if E < q then tc.coeff q else 0)
      (tc.isPWO_support.mono fun q hq => by
        simp only [Function.mem_support] at hq; split_ifs at hq with h
        · exact mem_supp.mpr hq
        · exact (hq rfl).elim)
    have hsplit : tc = c_lt + c_eq + c_gt := by
      ext q
      rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_single]
      have hlt_c : c_lt.coeff q = if q < E then tc.coeff q else 0 := rfl
      have hgt_c : c_gt.coeff q = if E < q then tc.coeff q else 0 := rfl
      rw [hlt_c, hgt_c]
      rcases lt_trichotomy q E with hlt | rfl | hgt
      · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
      · simp
      · simp [hgt, hgt.ne', not_lt.mpr hgt.le]
    -- Part 1: Solve `c_gt` via `R1_solve_above_threshold`!
    have hc_gt_R1 : InR1 p c_gt := by
      have hsub : c_gt.support ⊆ tc.support := fun q hq => by
        rw [mem_supp] at hq; change (if E < q then tc.coeff q else 0) ≠ 0 at hq
        split_ifs at hq with h
        · exact mem_supp.mpr hq
        · exact (hq rfl).elim
      exact ⟨fun q hq => htc.1 q (hsub hq), htc.2.subset hsub⟩
    have hc_gt_gt : ∀ q ∈ c_gt.support, E < q := fun q hq => by
      rw [mem_supp] at hq; change (if E < q then tc.coeff q else 0) ≠ 0 at hq
      split_ifs at hq with h
      · exact h
      · exact (hq rfl).elim
    obtain ⟨z_gt, hz_gt_R1, hz_gt_sol⟩ := R1_solve_above_threshold p hu0 hα0 hαp hc_gt_R1 hc_gt_gt
    -- Part 2: Solve `c_eq` explicitly!
    have hex_zeq : ∃ z_eq : HSeries p, InR1 p z_eq ∧ asOp p (HahnSeries.single α u0) z_eq = c_eq := by
      by_cases hcE : tc.coeff E = 0
      · refine ⟨0, inR1_zero p, ?_⟩
        unfold asOp; rw [zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, sub_zero]
        dsimp only [c_eq]; rw [hcE, map_zero]
      · have hElt1 : E < 1 := by
          by_contra hge
          have h0 : tc.coeff E = 0 := by dsimp only [tc]; rw [truncOne_coeff, ite_eq_right hge]
          exact hcE h0
        have hu1 : u0 ≠ 1 := fun h => hcE (by dsimp only [tc]; rw [truncOne_coeff, ite_eq_left hElt1]; exact hdig hElt1 h)
        have hE_zinv : IsZInvP p E := (htc.1 E (mem_supp.mpr hcE)).2
        have hB_zinv : IsZInvP p B := by
          have h := isZInvP_div_p hE_zinv
          rwa [show E / (p : ℚ) = B from mul_div_cancel_left₀ B hp_pos.ne'] at h
        let val : ZMod p := tc.coeff E * (1 - u0)⁻¹
        refine ⟨HahnSeries.single B val, inR1_single hB_pos.le hB_zinv val, ?_⟩
        unfold asOp
        rw [HahnSeries.single_pow, nsmul_eq_mul, ZMod.pow_card, HahnSeries.single_mul_single]
        have hmulE : (p : ℚ) * B = E := rfl
        have haddE : α + B = E := by linarith [hE_sub]
        rw [hmulE, haddE, ← HahnSeries.single_sub]
        dsimp only [c_eq]
        congr 1
        dsimp only [val]
        have hne : (1 : ZMod p) - u0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
        calc tc.coeff E * (1 - u0)⁻¹ - u0 * (tc.coeff E * (1 - u0)⁻¹)
            = tc.coeff E * ((1 - u0) * (1 - u0)⁻¹) := by ring
          _ = tc.coeff E := by rw [mul_inv_cancel₀ hne, mul_one]
    obtain ⟨z_eq, hz_eq_R1, hz_eq_sol⟩ := hex_zeq
    -- Part 3: Solve `c_lt` ray-by-ray over the finite set of primitive rays hit by `c_lt.support`!
    classical
    let S_lt : Finset ℚ := htc.2.toFinset.filter (fun q => q < E)
    have hray_of (q : ℚ) (hq : q ∈ S_lt) : ∃ δ0 : ℚ, B < δ0 ∧ δ0 ≤ E ∧ ∃ k : ℕ, q = E - δ0 / (p : ℚ) ^ k := by
      have hmem := Finset.mem_filter.mp hq
      have h0 := (htc.1 q (htc.2.mem_toFinset.mp hmem.1)).1
      obtain ⟨δ0, k, hlo, hhi, heq⟩ := exists_ray_decomp p hB_pos h0 hmem.2
      exact ⟨δ0, hlo, hhi, k, heq⟩
    let rayOf : ℚ → ℚ := fun q =>
      if h : q ∈ S_lt then Classical.choose (hray_of q h) else E
    let stepOf : ℚ → ℕ := fun q =>
      if h : q ∈ S_lt then Classical.choose (Classical.choose_spec (hray_of q h)).2.2 else 0
    have hrayOf_spec (q : ℚ) (hq : q ∈ S_lt) :
        B < rayOf q ∧ rayOf q ≤ E ∧ q = E - rayOf q / (p : ℚ) ^ (stepOf q) := by
      dsimp only [rayOf, stepOf]
      simp only [hq, ↓reduceDIte]
      have h1 := Classical.choose_spec (hray_of q hq)
      exact ⟨h1.1, h1.2.1, Classical.choose_spec h1.2.2⟩
    let rays : Finset ℚ := S_lt.image rayOf
    -- For each `δ0 ∈ rays`, build the finite ray solution `z_ray δ0 ∈ InR1 p`!
    let Kmax : ℕ := S_lt.sup stepOf
    let yRec (δ0 : ℚ) : ℕ → ZMod p :=
      Nat.rec 0 (fun k cur => u0 * cur + tc.coeff (E - δ0 / (p : ℚ) ^ k))
    have hyRec_formula (δ0 : ℚ) (hlo : B < δ0) (hhi : δ0 ≤ E) (n : ℕ) :
        (u0⁻¹) ^ n * yRec δ0 (n + 1) =
        ∑ k ∈ Finset.range (n + 1), (u0⁻¹) ^ k * tc.coeff (E - δ0 / (p : ℚ) ^ k) := by
      induction n with
      | zero => simp [yRec]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        change (u0⁻¹) ^ (m + 1) * (u0 * yRec δ0 (m + 1) + tc.coeff (E - δ0 / (p : ℚ) ^ (m + 1))) = _
        have hmul : (u0⁻¹) ^ (m + 1) * u0 = (u0⁻¹) ^ m := by
          rw [pow_succ, mul_assoc, inv_mul_cancel₀ hu0, mul_one]
        rw [mul_add, ← mul_assoc, hmul]
    have hyRec_end (δ0 : ℚ) (hδ0 : δ0 ∈ rays) : yRec δ0 (Kmax + 1) = 0 := by
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
      have ⟨hlo, hhi, _⟩ := hrayOf_spec q0 hq0
      have hδ0_pos : 0 < rayOf q0 := lt_trans hB_pos hlo
      have hK_van : ∀ k : ℕ, Kmax + 1 ≤ k → tc.coeff (E - rayOf q0 / (p : ℚ) ^ k) = 0 := by
        intro k hk
        by_contra hne
        have hq_mem : E - rayOf q0 / (p : ℚ) ^ k ∈ S_lt := by
          refine Finset.mem_filter.mpr ⟨htc.2.mem_toFinset.mpr (mem_supp.mpr hne), ?_⟩
          have : 0 < rayOf q0 / (p : ℚ) ^ k := div_pos hδ0_pos (pow_pos hp_pos k)
          linarith
        have ⟨hlo', hhi', heq'⟩ := hrayOf_spec _ hq_mem
        have ⟨_, hk_eq⟩ := ray_decomp_unique p hB_pos hlo hhi hlo' hhi' heq'
        have hle : stepOf (E - rayOf q0 / (p : ℚ) ^ k) ≤ Kmax := Finset.le_sup (f := stepOf) hq_mem
        omega
      have hsum0 := hrays (rayOf q0) hlo hhi
      rw [twistedRayInv_eq_sum_range p u0 hδ0_pos htc.2 (Kmax + 1) hK_van] at hsum0
      have hf := hyRec_formula (rayOf q0) hlo hhi Kmax
      rw [hsum0] at hf
      have hpow_ne : (u0⁻¹) ^ Kmax ≠ 0 := pow_ne_zero _ (inv_ne_zero hu0)
      exact (mul_eq_zero.mp hf).resolve_left hpow_ne
    -- Define `z_ray δ0 := ∑ k ∈ range (Kmax + 1), single (B - δ0 / p^(k+1)) (yRec δ0 (k+1))`!
    let zRay (δ0 : ℚ) : HSeries p :=
      ∑ k ∈ Finset.range (Kmax + 1), HahnSeries.single (B - δ0 / (p : ℚ) ^ (k + 1)) (yRec δ0 (k + 1))
    -- Check `InR1 p (zRay δ0)` by showing whenever `yRec δ0 (k+1) ≠ 0`, `0 ≤ B - δ0 / p^(k+1)` AND `IsZInvP`!
    have hzRay_R1 (δ0 : ℚ) (hδ0 : δ0 ∈ rays) : InR1 p (zRay δ0) := by
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
      have ⟨hlo, hhi, _⟩ := hrayOf_spec q0 hq0
      have hδ0_pos : 0 < rayOf q0 := lt_trans hB_pos hlo
      -- Prove by induction on `k`: `yRec (rayOf q0) (k+1) ≠ 0 → 0 ≤ B - rayOf q0 / p^(k+1) ∧ IsZInvP p (B - rayOf q0 / p^(k+1))`!
      have hy_good : ∀ k : ℕ, yRec (rayOf q0) (k + 1) ≠ 0 →
          0 ≤ B - rayOf q0 / (p : ℚ) ^ (k + 1) ∧ IsZInvP p (B - rayOf q0 / (p : ℚ) ^ (k + 1)) := by
        intro k; induction k with
        | zero =>
          intro hne
          change u0 * 0 + tc.coeff (E - rayOf q0 / (p : ℚ) ^ 0) ≠ 0 at hne
          rw [mul_zero, zero_add] at hne
          have hmem := htc.1 _ (mem_supp.mpr hne)
          have hdiv : B - rayOf q0 / (p : ℚ) ^ 1 = (E - rayOf q0 / (p : ℚ) ^ 0) / (p : ℚ) := by
            dsimp only [E]; field_simp [hp_pos.ne']
          rw [hdiv]
          exact ⟨div_nonneg hmem.1 hp_pos.le, isZInvP_div_p hmem.2⟩
        | succ k ih =>
          intro hne
          change u0 * yRec (rayOf q0) (k + 1) + tc.coeff (E - rayOf q0 / (p : ℚ) ^ (k + 1)) ≠ 0 at hne
          have hdiv : B - rayOf q0 / (p : ℚ) ^ (k + 2) =
              (E - rayOf q0 / (p : ℚ) ^ (k + 1)) / (p : ℚ) := by
            dsimp only [E]; rw [pow_succ]; field_simp [hp_pos.ne']
          by_cases hc_ne : tc.coeff (E - rayOf q0 / (p : ℚ) ^ (k + 1)) ≠ 0
          · have hmem := htc.1 _ (mem_supp.mpr hc_ne)
            rw [hdiv]; exact ⟨div_nonneg hmem.1 hp_pos.le, isZInvP_div_p hmem.2⟩
          · push Not at hc_ne
            rw [hc_ne, add_zero] at hne
            have ⟨hprev0, hprevp⟩ := ih (right_ne_zero_of_mul hne)
            have hstep_eq : B - rayOf q0 / (p : ℚ) ^ (k + 2) =
                (α + (B - rayOf q0 / (p : ℚ) ^ (k + 1))) / (p : ℚ) := by
              rw [hdiv]; congr 1; linarith [hE_sub]
            rw [hstep_eq]
            exact ⟨div_nonneg (by linarith) hp_pos.le, isZInvP_div_p (isZInvP_add hαp hprevp)⟩
      apply inR1_sum
      intro k _
      by_cases hne : yRec (rayOf q0) (k + 1) = 0
      · rw [hne, map_zero]; exact inR1_zero p
      · have ⟨hnn, hzp⟩ := hy_good k hne
        exact inR1_single hnn hzp _
    -- Exact evaluation of `asOp p (single α u0) (zRay δ0)`!
    have hzRay_asOp (δ0 : ℚ) (hδ0 : δ0 ∈ rays) (q : ℚ) :
        (asOp p (HahnSeries.single α u0) (zRay δ0)).coeff q =
        if q < E ∧ ∃ k ≤ Kmax, q = E - δ0 / (p : ℚ) ^ k then tc.coeff q else 0 := by
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
      have ⟨hlo, hhi, _⟩ := hrayOf_spec q0 hq0
      have hδ0_pos : 0 < rayOf q0 := lt_trans hB_pos hlo
      unfold asOp
      dsimp only [zRay]
      rw [sum_pow_char, Finset.mul_sum, HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
      have hterm1 (k : ℕ) : ((HahnSeries.single (B - rayOf q0 / (p : ℚ) ^ (k + 1))
          (yRec (rayOf q0) (k + 1)) : HSeries p) ^ p).coeff q =
          if q = E - rayOf q0 / (p : ℚ) ^ k then yRec (rayOf q0) (k + 1) else 0 := by
        rw [HahnSeries.single_pow, nsmul_eq_mul, ZMod.pow_card, HahnSeries.coeff_single]
        have heq : (p : ℚ) * (B - rayOf q0 / (p : ℚ) ^ (k + 1)) = E - rayOf q0 / (p : ℚ) ^ k := by
          dsimp only [E]; rw [pow_succ']; field_simp [hp_pos.ne']
        rw [heq]; by_cases h : q = E - rayOf q0 / (p : ℚ) ^ k <;> simp [h]
      have hterm2 (k : ℕ) : (HahnSeries.single α u0 * HahnSeries.single (B - rayOf q0 / (p : ℚ) ^ (k + 1))
          (yRec (rayOf q0) (k + 1)) : HSeries p).coeff q =
          if q = E - rayOf q0 / (p : ℚ) ^ (k + 1) then u0 * yRec (rayOf q0) (k + 1) else 0 := by
        rw [HahnSeries.single_mul_single, HahnSeries.coeff_single]
        have heq : α + (B - rayOf q0 / (p : ℚ) ^ (k + 1)) = E - rayOf q0 / (p : ℚ) ^ (k + 1) := by
          linarith [hE_sub]
        rw [heq]; by_cases h : q = E - rayOf q0 / (p : ℚ) ^ (k + 1) <;> simp [h]
      simp_rw [hterm1, hterm2]
      by_cases hcond : q < E ∧ ∃ k ≤ Kmax, q = E - rayOf q0 / (p : ℚ) ^ k
      · rw [ite_eq_left hcond]
        obtain ⟨_, k, hk_le, rfl⟩ := hcond
        have hs1 : ∑ j ∈ Finset.range (Kmax + 1),
            (if E - rayOf q0 / (p : ℚ) ^ k = E - rayOf q0 / (p : ℚ) ^ j then yRec (rayOf q0) (j + 1) else 0) =
            yRec (rayOf q0) (k + 1) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            rw [ite_eq_right (fun h => hjk (ray_step_unique p hδ0_pos h).symm)]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        have hs2 : ∑ j ∈ Finset.range (Kmax + 1),
            (if E - rayOf q0 / (p : ℚ) ^ k = E - rayOf q0 / (p : ℚ) ^ (j + 1) then u0 * yRec (rayOf q0) (j + 1) else 0) =
            u0 * yRec (rayOf q0) k := by
          cases k with
          | zero =>
            change _ = u0 * 0; rw [mul_zero]
            apply Finset.sum_eq_zero; intro j _
            rw [ite_eq_right (fun h => by have := ray_step_unique p hδ0_pos h; omega)]
          | succ m =>
            rw [Finset.sum_eq_single m]
            · simp
            · intro j _ hjm
              rw [ite_eq_right (fun h => hjm (by have := ray_step_unique p hδ0_pos h; omega))]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        rw [hs1, hs2]
        change (u0 * yRec (rayOf q0) k + tc.coeff (E - rayOf q0 / (p : ℚ) ^ k)) - u0 * yRec (rayOf q0) k = _
        ring
      · rw [ite_eq_right hcond]
        have hs1 : ∑ j ∈ Finset.range (Kmax + 1),
            (if q = E - rayOf q0 / (p : ℚ) ^ j then yRec (rayOf q0) (j + 1) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have hj_le : j ≤ Kmax := by have := Finset.mem_range.mp hj; omega
          rw [ite_eq_right (fun heq => by
            apply hcond
            refine ⟨by rw [heq]; have : 0 < rayOf q0 / (p : ℚ) ^ j := div_pos hδ0_pos (pow_pos hp_pos j); linarith,
              j, hj_le, heq⟩)]
        have hs2 : ∑ j ∈ Finset.range (Kmax + 1),
            (if q = E - rayOf q0 / (p : ℚ) ^ (j + 1) then u0 * yRec (rayOf q0) (j + 1) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have hj_le : j ≤ Kmax := by have := Finset.mem_range.mp hj; omega
          by_cases hjK : j = Kmax
          · subst hjK
            split_ifs with heq
            · have hend := hyRec_end (rayOf q0) (Finset.mem_image.mpr ⟨q0, hq0, rfl⟩)
              rw [hend, mul_zero]
            · rfl
          · rw [ite_eq_right (fun heq => by
              apply hcond
              refine ⟨by rw [heq]; have : 0 < rayOf q0 / (p : ℚ) ^ (j + 1) := div_pos hδ0_pos (pow_pos hp_pos _); linarith,
                j + 1, by omega, heq⟩)]
        rw [hs1, hs2, sub_self]
    let z_lt : HSeries p := ∑ δ0 ∈ rays, zRay δ0
    have hz_lt_R1 : InR1 p z_lt := inR1_sum rays zRay hzRay_R1
    have hz_lt_sol : asOp p (HahnSeries.single α u0) z_lt = c_lt := by
      have has_sum : asOp p (HahnSeries.single α u0) z_lt =
          ∑ δ0 ∈ rays, asOp p (HahnSeries.single α u0) (zRay δ0) := by
        unfold asOp; dsimp only [z_lt]; rw [sum_pow_char, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [has_sum]
      ext q
      rw [HahnSeries.coeff_sum]
      change _ = if q < E then tc.coeff q else 0
      by_cases hq_mem : q ∈ S_lt
      · have hqE : q < E := (Finset.mem_filter.mp hq_mem).2
        rw [ite_eq_left hqE]
        have ⟨hlo, hhi, heq⟩ := hrayOf_spec q hq_mem
        have hstep_le : stepOf q ≤ Kmax := Finset.le_sup (f := stepOf) hq_mem
        rw [Finset.sum_eq_single (rayOf q)]
        · rw [hzRay_asOp (rayOf q) (Finset.mem_image.mpr ⟨q, hq_mem, rfl⟩) q]
          rw [ite_eq_left ⟨hqE, stepOf q, hstep_le, heq⟩]
        · intro δ0 hδ0 hne
          rw [hzRay_asOp δ0 hδ0 q]
          obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp hδ0
          have ⟨hlo1, hhi1, _⟩ := hrayOf_spec q1 hq1
          rw [ite_eq_right]
          rintro ⟨_, k, _, heq1⟩
          have ⟨hdeq, _⟩ := ray_decomp_unique p hB_pos hlo hhi hlo1 hhi1 (heq.symm.trans heq1)
          exact hne hdeq.symm
        · intro hnot; exact absurd (Finset.mem_image.mpr ⟨q, hq_mem, rfl⟩) hnot
      · have hzero : (if q < E then tc.coeff q else 0) = 0 := by
          split_ifs with hlt
          · by_contra hne
            exact hq_mem (Finset.mem_filter.mpr ⟨htc.2.mem_toFinset.mpr (mem_supp.mpr hne), hlt⟩)
          · rfl
        rw [hzero]
        apply Finset.sum_eq_zero
        intro δ0 hδ0
        rw [hzRay_asOp δ0 hδ0 q]
        split_ifs with hcnd
        · by_contra hne
          exact hq_mem (Finset.mem_filter.mpr ⟨htc.2.mem_toFinset.mpr (mem_supp.mpr hne), hcnd.1⟩)
        · rfl
    -- Combine `z := z_lt + z_eq + z_gt`!
    refine ⟨z_lt + z_eq + z_gt, inR1_add (inR1_add hz_lt_R1 hz_eq_R1) hz_gt_R1, ?_⟩
    have has_add (a b : HSeries p) :
        asOp p (HahnSeries.single α u0) (a + b) =
        asOp p (HahnSeries.single α u0) a + asOp p (HahnSeries.single α u0) b := by
      unfold asOp; rw [add_pow_char, mul_add]; ring
    intro q hq
    rw [has_add, has_add, hz_lt_sol, hz_eq_sol, HahnSeries.coeff_add, HahnSeries.coeff_add,
      hz_gt_sol q hq]
    have := congrArg (fun f : HSeries p => f.coeff q) hsplit
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add] at this
    rw [← this]
    dsimp only [tc]; rw [truncOne_coeff, ite_eq_left hq]

/-- **Constructive Hensel $d$-th Root in $R_1$:**
For every prime `p`, `d ≥ 1` with `¬ p ∣ d`, and every principal unit `u ∈ R_1` (`u.coeff 0 = 1`),
there exists a principal unit `w ∈ R_1` (`w.coeff 0 = 1`) with `TruncEq (w ^ d) u`! -/
theorem R1_hensel_unit_root (p d : ℕ) [Fact p.Prime] (hnd : ¬ p ∣ d)
    {u : HSeries p} (hu : InR1 p u) (hu0 : u.coeff 0 = 1) :
    ∃ w : HSeries p, InR1 p w ∧ w.coeff 0 = 1 ∧ TruncEq (w ^ d) u := by
  have hd_ne : (d : ZMod p) ≠ 0 := fun h => hnd ((ZMod.natCast_eq_zero_iff d p).mp h)
  -- Find minimal positive gap `δ > 0` in `(u - 1).support`!
  let r0 : HSeries p := u - 1
  have hr0_R1 : InR1 p r0 := inR1_sub hu (inR1_one p)
  have hr0_pos : ∀ q ∈ r0.support, 0 < q := by
    intro q hq
    have hnn := (hr0_R1.1 q hq).1
    by_contra hle
    have hq0 : q = 0 := le_antisymm (not_lt.mp hle) hnn
    subst hq0; rw [mem_supp] at hq
    apply hq; dsimp only [r0]; rw [HahnSeries.coeff_sub, hu0]
    have h10 : (1 : HSeries p).coeff 0 = 1 := by
      change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff 0 = 1; simp
    rw [h10, sub_self]
  obtain ⟨δ, hδ, hr0_ge⟩ : ∃ δ : ℚ, 0 < δ ∧ ∀ q ∈ r0.support, δ ≤ q := by
    by_cases hempty : r0.support = ∅
    · exact ⟨1, one_pos, fun q hq => by rw [hempty] at hq; exact hq.elim⟩
    · let S := hr0_R1.2.toFinset
      have hSne : S.Nonempty := by
        obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hempty
        exact ⟨q, hr0_R1.2.mem_toFinset.mpr hq⟩
      refine ⟨S.min' hSne, hr0_pos _ (hr0_R1.2.mem_toFinset.mp (Finset.min'_mem S hSne)), fun q hq =>
        Finset.min'_le S q (hr0_R1.2.mem_toFinset.mpr hq)⟩
  -- Auxiliary binomial error: for `w = 1 + a` (`a` supported on `≥ δ`) and `e` supported on `≥ m*δ`,
  -- `(w + d⁻¹ * e)^d - w^d - e` has support `≥ (m + 1) * δ`!
  have hstep : ∀ (m : ℕ), 1 ≤ m → ∀ (w : HSeries p), InR1 p w →
      (∀ q ∈ (w - 1).support, δ ≤ q) →
      (∀ q ∈ (u - w ^ d).support, (m : ℚ) * δ ≤ q) →
      ∃ w' : HSeries p, InR1 p w' ∧ (∀ q ∈ (w' - 1).support, δ ≤ q) ∧
        (∀ q ∈ (u - w' ^ d).support, ((m + 1 : ℕ) : ℚ) * δ ≤ q) := by
    intro m hm w hw hw1 hdiff
    let e : HSeries p := u - w ^ d
    have he_R1 : InR1 p e := inR1_sub hu (inR1_pow hw d)
    let s : HSeries p := HahnSeries.single (0 : ℚ) ((d : ZMod p)⁻¹) * e
    have hs_R1 : InR1 p s := inR1_mul (inR1_single le_rfl (isZInvP_zero p) _) he_R1
    have hs_ge : ∀ q ∈ s.support, (m : ℚ) * δ ≤ q := by
      intro q hq; dsimp only [s] at hq
      rw [mem_supp, HahnSeries.coeff_single_mul, sub_zero] at hq
      exact hdiff q (mem_supp.mpr (right_ne_zero_of_mul hq))
    let w' : HSeries p := w + s
    refine ⟨w', inR1_add hw hs_R1, ?_, ?_⟩
    · intro q hq
      have hrew : w' - 1 = (w - 1) + s := by dsimp only [w']; ring
      rw [hrew] at hq
      by_cases h1 : q ∈ (w - 1).support
      · exact hw1 q h1
      · have hw0 : (w - 1).coeff q = 0 := by simpa [mem_supp] using h1
        rw [mem_supp, HahnSeries.coeff_add, hw0, zero_add] at hq
        have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
        nlinarith [hs_ge q (mem_supp.mpr hq)]
    · -- Prove by induction on `k` that `(w + s)^k - w^k - k * s` has support `≥ (m + 1) * δ`!
      have hpow_lin : ∀ k : ℕ, ∀ q ∈ ((w + s) ^ k - w ^ k - (k : HSeries p) * s).support,
          ((m + 1 : ℕ) : ℚ) * δ ≤ q := by
        intro k; induction k with
        | zero => intro q hq; simp at hq
        | succ k ih =>
          have hident : (w + s) ^ (k + 1) - w ^ (k + 1) - ((k + 1 : ℕ) : HSeries p) * s =
              w * ((w + s) ^ k - w ^ k - (k : HSeries p) * s) +
              (k : HSeries p) * (w - 1) * s +
              ((w + s) ^ k - 1) * s := by
            rw [pow_succ', pow_succ']; push_cast; ring
          rw [hident]
          -- Show each of the 3 pieces has support `≥ (m + 1) * δ`!
          have hge_add (A B : HSeries p) (hA : ∀ q ∈ A.support, ((m + 1 : ℕ) : ℚ) * δ ≤ q)
              (hB : ∀ q ∈ B.support, ((m + 1 : ℕ) : ℚ) * δ ≤ q) :
              ∀ q ∈ (A + B).support, ((m + 1 : ℕ) : ℚ) * δ ≤ q := by
            intro q hq
            by_cases h1 : q ∈ A.support
            · exact hA q h1
            · have h0 : A.coeff q = 0 := by simpa [mem_supp] using h1
              rw [mem_supp, HahnSeries.coeff_add, h0, zero_add] at hq
              exact hB q (mem_supp.mpr hq)
          have hge_mul (A B : HSeries p) (r₁ r₂ : ℚ)
              (hA : ∀ q ∈ A.support, r₁ ≤ q) (hB : ∀ q ∈ B.support, r₂ ≤ q) :
              ∀ q ∈ (A * B).support, r₁ + r₂ ≤ q := by
            intro q hq
            rw [mem_supp, HahnSeries.coeff_mul] at hq
            obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
            rw [Finset.mem_antidiagonal] at hx
            rw [← hx.2.2]; linarith [hA x.1 hx.1, hB x.2 hx.2.1]
          have hnat_ge (n : ℕ) : ∀ q ∈ ((n : HSeries p)).support, (0 : ℚ) ≤ q := by
            intro q hq
            have hcast : (n : HSeries p) = HahnSeries.single (0 : ℚ) (n : ZMod p) := by
              rw [← HahnSeries.C_apply, map_natCast]
            rw [hcast, mem_supp, HahnSeries.coeff_single] at hq
            split_ifs at hq with h
            · rw [h]
            · exact (hq rfl).elim
          have hwps_sub1 : ∀ j : ℕ, ∀ q ∈ ((w + s) ^ j - 1).support, δ ≤ q := by
            intro j; induction j with
            | zero => intro q hq; simp at hq
            | succ j ihj =>
              have hrew : (w + s) ^ (j + 1) - 1 = (w + s) * ((w + s) ^ j - 1) + ((w - 1) + s) := by
                rw [pow_succ']; ring
              rw [hrew]
              have hA := hge_mul (w + s) ((w + s) ^ j - 1) 0 δ
                (fun q hq => ((inR1_add hw hs_R1).1 q hq).1) ihj
              have hB : ∀ q ∈ ((w - 1) + s).support, δ ≤ q := by
                intro q hq
                by_cases h1 : q ∈ (w - 1).support
                · exact hw1 q h1
                · have h0 : (w - 1).coeff q = 0 := by simpa [mem_supp] using h1
                  rw [mem_supp, HahnSeries.coeff_add, h0, zero_add] at hq
                  have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
                  nlinarith [hs_ge q (mem_supp.mpr hq)]
              intro q hq
              by_cases h1 : q ∈ ((w + s) * ((w + s) ^ j - 1)).support
              · linarith [hA q h1]
              · have h0 : ((w + s) * ((w + s) ^ j - 1)).coeff q = 0 := by simpa [mem_supp] using h1
                rw [mem_supp, HahnSeries.coeff_add, h0, zero_add] at hq
                exact hB q (mem_supp.mpr hq)
          have hP1 : ∀ q ∈ (w * ((w + s) ^ k - w ^ k - (k : HSeries p) * s)).support,
              ((m + 1 : ℕ) : ℚ) * δ ≤ q := by
            intro q hq; linarith [hge_mul w _ 0 (((m + 1 : ℕ) : ℚ) * δ) (fun x hx => (hw.1 x hx).1) ih q hq]
          have hP2 : ∀ q ∈ ((k : HSeries p) * (w - 1) * s).support, ((m + 1 : ℕ) : ℚ) * δ ≤ q := by
            have hk_w := hge_mul (k : HSeries p) (w - 1) 0 δ (hnat_ge k) hw1
            intro q hq
            have h := hge_mul _ s (0 + δ) ((m : ℚ) * δ) hk_w hs_ge q hq
            push_cast; linarith
          have hP3 : ∀ q ∈ (((w + s) ^ k - 1) * s).support, ((m + 1 : ℕ) : ℚ) * δ ≤ q := by
            intro q hq
            have h := hge_mul _ s δ ((m : ℚ) * δ) (hwps_sub1 k) hs_ge q hq
            push_cast; linarith
          exact hge_add _ _ (hge_add _ _ hP1 hP2) hP3
      have hd_s : (d : HSeries p) * s = e := by
        dsimp only [s]
        have hcast : (d : HSeries p) = HahnSeries.single (0 : ℚ) (d : ZMod p) := by
          rw [← HahnSeries.C_apply, map_natCast]
        rw [hcast, ← mul_assoc, HahnSeries.single_mul_single, add_zero, mul_inv_cancel₀ hd_ne]
        exact one_mul e
      have hfinal : u - w' ^ d = -((w + s) ^ d - w ^ d - (d : HSeries p) * s) := by
        dsimp only [w']; rw [hd_s]; dsimp only [e]; ring
      intro q hq
      rw [hfinal, mem_supp, HahnSeries.coeff_neg, neg_ne_zero] at hq
      exact hpow_lin d q (mem_supp.mpr hq)
  -- Iterate `hstep` from `m = 1, w = 1` up to `N` with `N * δ ≥ 1`!
  have hind : ∀ N : ℕ, ∃ w : HSeries p, InR1 p w ∧
      (∀ q ∈ (w - 1).support, δ ≤ q) ∧ (∀ q ∈ (u - w ^ d).support, ((N + 1 : ℕ) : ℚ) * δ ≤ q) := by
    intro N; induction N with
    | zero =>
      refine ⟨1, inR1_one p, fun q hq => by simp at hq, ?_⟩
      simpa [one_pow, r0] using hr0_ge
    | succ N ih =>
      obtain ⟨w, hw, hw1, hdiff⟩ := ih
      exact hstep (N + 1) (by omega) w hw hw1 hdiff
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℚ) / δ)
  obtain ⟨w, hw, hw1, hdiff⟩ := hind N
  refine ⟨w, hw, ?_, ?_⟩
  · have h0 : (w - 1).coeff 0 = 0 := by
      by_contra hne; linarith [hw1 0 (mem_supp.mpr hne)]
    rw [HahnSeries.coeff_sub] at h0
    have h10 : (1 : HSeries p).coeff 0 = 1 := by
      change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff 0 = 1; simp
    rw [h10] at h0; exact sub_eq_zero.mp h0
  · intro q hq
    have h0 : (u - w ^ d).coeff q = 0 := by
      by_contra hne
      have h1 := hdiff q (mem_supp.mpr hne)
      have h2 : (1 : ℚ) < (N : ℚ) * δ := (div_lt_iff₀ hδ).mp hN
      push_cast at h1; linarith
    rw [HahnSeries.coeff_sub] at h0
    exact (sub_eq_zero.mp h0).symm

/-- **Unit-Twist Reduction for `asOp` in $R_1$:**
If `β = u0 * t^α * u_tilde` with `u_tilde ∈ R_1` (`u_tilde.coeff 0 = 1`), choosing `w ∈ R_1`
with `w^(p-1) ≡ u_tilde (mod t)` via `R1_hensel_unit_root` and `winv ∈ R_1` with `w * winv ≡ 1`
gives an exact equivalence between `asOp p β z ≡ c (mod t)` and monomial
`asOp p (single α u0) z_tilde ≡ winv^p * c (mod t)`! -/
theorem R1_asOp_unit_reduction (p : ℕ) [Fact p.Prime] {u0 : ZMod p}
    {α : ℚ} (hα0 : 0 ≤ α) (hαp : IsZInvP p α)
    {u_tilde c : HSeries p} (hu : InR1 p u_tilde) (hu0 : u_tilde.coeff 0 = 1) (hc : InR1 p c) :
    ∃ (w winv : HSeries p), InR1 p w ∧ InR1 p winv ∧ w.coeff 0 = 1 ∧
      TruncEq (w ^ (p - 1)) u_tilde ∧ TruncEq (w * winv) 1 ∧
      ((∃ z : HSeries p, InR1 p z ∧ TruncEq (asOp p (HahnSeries.single α u0 * u_tilde) z) c) ↔
       (∃ z' : HSeries p, InR1 p z' ∧ TruncEq (asOp p (HahnSeries.single α u0) z') (winv ^ p * c))) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hnd : ¬ p ∣ (p - 1) := by
    intro hd
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  obtain ⟨w, hw_R1, hw0, hw_pow⟩ := R1_hensel_unit_root p (p - 1) hnd hu hu0
  -- Construct `winv ∈ R_1` with `TruncEq (w * winv) 1` (using `R1_single_unit_iff` or geometric series)!
  -- Even faster: `R1_hensel_unit_root` wasn't needed for inverse, just geometric series on `r = 1 - w`:
  have hex_inv : ∃ winv : HSeries p, InR1 p winv ∧ TruncEq (w * winv) 1 := by
    let r : HSeries p := 1 - w
    have hr_R1 : InR1 p r := inR1_sub (inR1_one p) hw_R1
    have hr_pos : ∀ q ∈ r.support, 0 < q := by
      intro q hq
      have hnn := (hr_R1.1 q hq).1
      by_contra hle
      have hq0 : q = 0 := le_antisymm (not_lt.mp hle) hnn
      subst hq0; rw [mem_supp] at hq
      apply hq; dsimp only [r]; rw [HahnSeries.coeff_sub, hw0]
      have h10 : (1 : HSeries p).coeff 0 = 1 := by
        change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff 0 = 1; simp
      rw [h10, sub_self]
    obtain ⟨δ, hδ, hr_ge⟩ : ∃ δ : ℚ, 0 < δ ∧ ∀ q ∈ r.support, δ ≤ q := by
      by_cases hempty : r.support = ∅
      · exact ⟨1, one_pos, fun q hq => by rw [hempty] at hq; exact hq.elim⟩
      · let S := hr_R1.2.toFinset
        have hSne : S.Nonempty := by
          obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hempty
          exact ⟨q, hr_R1.2.mem_toFinset.mpr hq⟩
        refine ⟨S.min' hSne, hr_pos _ (hr_R1.2.mem_toFinset.mp (Finset.min'_mem S hSne)), fun q hq =>
          Finset.min'_le S q (hr_R1.2.mem_toFinset.mpr hq)⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℚ) / δ)
    have hrN_ge : ∀ q ∈ (r ^ N).support, 1 ≤ q := by
      have hpow_ge : ∀ m : ℕ, ∀ q ∈ (r ^ m).support, (m : ℚ) * δ ≤ q := by
        intro m; induction m with
        | zero =>
          intro q hq
          have h1 : (1 : HSeries p) = HahnSeries.single 0 1 := rfl
          rw [pow_zero, h1, mem_supp, HahnSeries.coeff_single] at hq
          split_ifs at hq with h
          · rw [h]; simp
          · exact (hq rfl).elim
        | succ m ihm =>
          intro q hq
          rw [pow_succ, mem_supp, HahnSeries.coeff_mul] at hq
          obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
          rw [Finset.mem_antidiagonal] at hx
          rw [← hx.2.2]; push_cast; linarith [ihm x.1 hx.1, hr_ge x.2 hx.2.1]
      intro q hq
      have h1 : (1 : ℚ) < (N : ℚ) * δ := (div_lt_iff₀ hδ).mp hN
      linarith [hpow_ge N q hq]
    let winv : HSeries p := ∑ k ∈ Finset.range N, r ^ k
    refine ⟨winv, inR1_sum _ _ fun k _ => inR1_pow hr_R1 k, ?_⟩
    have hw_eq : w = 1 - r := by dsimp only [r]; ring
    have hprod : w * winv = 1 - r ^ N := by
      rw [hw_eq]; dsimp only [winv]
      have := geom_sum_mul r N
      have hcomm : (1 - r) * ∑ k ∈ Finset.range N, r ^ k = -((∑ k ∈ Finset.range N, r ^ k) * (r - 1)) := by ring
      rw [hcomm, this]; ring
    intro q hq
    rw [hprod, HahnSeries.coeff_sub]
    have hrN0 : (r ^ N).coeff q = 0 := by
      by_contra hne; linarith [hrN_ge q (mem_supp.mpr hne)]
    rw [hrN0, sub_zero]
  obtain ⟨winv, hwinv_R1, hwinv_mul⟩ := hex_inv
  have hnn (f : HSeries p) (hf : InR1 p f) : ∀ q ∈ f.support, 0 ≤ q := fun q hq => (hf.1 q hq).1
  have hwp_mul : TruncEq (w ^ p * winv ^ p) 1 := by
    rw [← mul_pow]
    simpa [one_pow] using truncEq_pow_nonneg (hnn _ (inR1_mul hw_R1 hwinv_R1)) (hnn _ (inR1_one p)) hwinv_mul p
  have hβ_R1 : InR1 p (HahnSeries.single α u0) := inR1_single hα0 hαp u0
  refine ⟨w, winv, hw_R1, hwinv_R1, hw0, hw_pow, hwinv_mul, ?_⟩
  constructor
  · rintro ⟨z, hz_R1, hsol⟩
    refine ⟨winv * z, inR1_mul hwinv_R1 hz_R1, ?_⟩
    -- Show `asOp (single α u0) (winv * z) ≡ winv^p * asOp (single α u0 * u_tilde) z (mod t)`!
    have h1 : TruncEq (winv ^ p * u_tilde) winv := by
      have ha := truncEq_mul_nonneg (hnn _ (inR1_pow hwinv_R1 p)) (hnn _ (inR1_pow hwinv_R1 p))
        (hnn _ hu) (hnn _ (inR1_pow hw_R1 (p - 1))) (truncEq_refl _) (truncEq_symm hw_pow)
      have hb : TruncEq ((w * winv) ^ (p - 1)) 1 := by
        simpa [one_pow] using truncEq_pow_nonneg (hnn _ (inR1_mul hw_R1 hwinv_R1)) (hnn _ (inR1_one p)) hwinv_mul (p - 1)
      have hc' : TruncEq ((w * winv) ^ (p - 1) * winv) winv := by
        simpa [one_mul] using truncEq_mul_nonneg (hnn _ (inR1_pow (inR1_mul hw_R1 hwinv_R1) (p - 1)))
          (hnn _ (inR1_one p)) (hnn _ hwinv_R1) (hnn _ hwinv_R1) hb (truncEq_refl _)
      have halg : winv ^ p * w ^ (p - 1) = (w * winv) ^ (p - 1) * winv := by
        have hwp : winv ^ (p - 1) * winv = winv ^ p := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
        rw [← hwp, mul_pow]; ring
      rw [halg] at ha
      exact truncEq_trans ha hc'
    have h2 : TruncEq (asOp p (HahnSeries.single α u0) (winv * z))
        (winv ^ p * asOp p (HahnSeries.single α u0 * u_tilde) z) := by
      unfold asOp
      rw [mul_pow, mul_sub]
      apply truncEq_sub (truncEq_refl _)
      have hL : HahnSeries.single α u0 * (winv * z) = (HahnSeries.single α u0 * z) * winv := by ring
      have hR : winv ^ p * (HahnSeries.single α u0 * u_tilde * z) =
          (HahnSeries.single α u0 * z) * (winv ^ p * u_tilde) := by ring
      rw [hL, hR]
      exact truncEq_mul_nonneg (hnn _ (inR1_mul hβ_R1 hz_R1)) (hnn _ (inR1_mul hβ_R1 hz_R1))
        (hnn _ hwinv_R1) (hnn _ (inR1_mul (inR1_pow hwinv_R1 p) hu))
        (truncEq_refl _) (truncEq_symm h1)
    have h3 : TruncEq (winv ^ p * asOp p (HahnSeries.single α u0 * u_tilde) z) (winv ^ p * c) :=
      truncEq_mul_nonneg (hnn _ (inR1_pow hwinv_R1 p)) (hnn _ (inR1_pow hwinv_R1 p))
        (hnn _ (inR1_sub (inR1_pow hz_R1 p) (inR1_mul (inR1_mul hβ_R1 hu) hz_R1)))
        (hnn _ hc) (truncEq_refl _) hsol
    exact truncEq_trans h2 h3
  · rintro ⟨z', hz'_R1, hsol⟩
    refine ⟨w * z', inR1_mul hw_R1 hz'_R1, ?_⟩
    have h1 : TruncEq (asOp p (HahnSeries.single α u0 * u_tilde) (w * z'))
        (w ^ p * asOp p (HahnSeries.single α u0) z') := by
      unfold asOp
      rw [mul_pow, mul_sub]
      apply truncEq_sub (truncEq_refl _)
      have hL : HahnSeries.single α u0 * u_tilde * (w * z') =
          (HahnSeries.single α u0 * z') * (u_tilde * w) := by ring
      have hR : w ^ p * (HahnSeries.single α u0 * z') =
          (HahnSeries.single α u0 * z') * (w ^ (p - 1) * w) := by
        have hwp : w ^ (p - 1) * w = w ^ p := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
        rw [← hwp]; ring
      rw [hL, hR]
      apply truncEq_mul_nonneg (hnn _ (inR1_mul hβ_R1 hz'_R1)) (hnn _ (inR1_mul hβ_R1 hz'_R1))
        (hnn _ (inR1_mul hu hw_R1)) (hnn _ (inR1_mul (inR1_pow hw_R1 (p - 1)) hw_R1))
        (truncEq_refl _)
      exact truncEq_mul_nonneg (hnn _ hu) (hnn _ (inR1_pow hw_R1 (p - 1)))
        (hnn _ hw_R1) (hnn _ hw_R1) (truncEq_symm hw_pow) (truncEq_refl _)
    have h2 : TruncEq (w ^ p * asOp p (HahnSeries.single α u0) z') (w ^ p * (winv ^ p * c)) :=
      truncEq_mul_nonneg (hnn _ (inR1_pow hw_R1 p)) (hnn _ (inR1_pow hw_R1 p))
        (hnn _ (inR1_sub (inR1_pow hz'_R1 p) (inR1_mul hβ_R1 hz'_R1)))
        (hnn _ (inR1_mul (inR1_pow hwinv_R1 p) hc)) (truncEq_refl _) hsol
    have h3 : TruncEq (w ^ p * (winv ^ p * c)) c := by
      rw [← mul_assoc]
      simpa [one_mul] using truncEq_mul_nonneg
        (hnn _ (inR1_mul (inR1_pow hw_R1 p) (inR1_pow hwinv_R1 p))) (hnn _ (inR1_one p))
        (hnn _ hc) (hnn _ hc) hwp_mul (truncEq_refl _)
    exact truncEq_trans (truncEq_trans h1 h2) h3

/-- Helper: the range of any strictly increasing sequence `γ : ℕ → ℚ` is `IsPWO`! -/
theorem isPWO_range_strictMono (γ : ℕ → ℚ) (hγ : StrictMono γ) : (Set.range γ).IsPWO := by
  rw [Set.isPWO_iff_isWF]
  rw [Set.isWF_iff_no_descending_seq]
  intro f hf
  by_contra hall
  have hmem : ∀ n : ℕ, ∃ k : ℕ, γ k = f n := fun n => hall n
  choose k hk using hmem
  have hstrict : ∀ n : ℕ, k (n + 1) < k n := by
    intro n
    have hlt : γ (k (n + 1)) < γ (k n) := by rw [hk, hk]; exact hf (Nat.lt_succ_self n)
    exact hγ.lt_iff_lt.mp hlt
  have hdesc : ∀ n : ℕ, k n + n ≤ k 0 := by
    intro n; induction n with
    | zero => simp
    | succ m ih => have := hstrict m; omega
  have := hdesc (k 0 + 1)
  omega

/-- **EXACT WELL-ORDERED HAHN SOLVER IN $R_{\mathrm{Hahn}}$:**
For EVERY prime `p`, `u0 ≠ 0`, `α ∈ (0, 1 - 1/p]` with `IsZInvP p α`, `B = α / (p - 1)`,
`E = p * B ≤ 1`, and ANY `c ∈ R_1`:
whenever `(E < 1 → u0 = 1 → c.coeff E = 0)` (in particular ALWAYS at critical `α = 1 - 1/p`,
ALWAYS when `B ∉ Z[1/p]`, and ALWAYS when `u0 ≠ 1`!), there EXISTS a well-ordered Hahn solution
`z ∈ InRHahn p` solving `z^p - u0 * t^α * z ≡ c (mod t)`! -/
theorem RHahn_single_as_solvable_of_digit (p : ℕ) [Fact p.Prime] {u0 : ZMod p} (hu0 : u0 ≠ 0)
    {α : ℚ} (hα0 : 0 < α) (_hα1 : α ≤ 1 - (1 : ℚ) / (p : ℚ)) (hαp : IsZInvP p α)
    {c : HSeries p} (hc : InR1 p c)
    (hdig : (p : ℚ) * (α / ((p : ℚ) - 1)) < 1 → u0 = 1 → c.coeff ((p : ℚ) * (α / ((p : ℚ) - 1))) = 0) :
    ∃ z : HSeries p, InRHahn p z ∧ TruncEq (asOp p (HahnSeries.single α u0) z) c := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  let B : ℚ := α / ((p : ℚ) - 1)
  let E : ℚ := (p : ℚ) * B
  have hB_pos : 0 < B := div_pos hα0 hpm1_pos
  have hE_sub : E - α = B := by dsimp only [E, B]; field_simp [hpm1_pos.ne']; ring
  -- Split `truncOne c = c_lt + c_eq + c_gt` exactly as in `R1_single_crit_subcrit_iff`!
  let tc := truncOne c
  have htc : InR1 p tc := inR1_truncOne hc
  let c_lt : HSeries p := HahnSeries.mk (fun q => if q < E then tc.coeff q else 0)
    (tc.isPWO_support.mono fun q hq => by
      simp only [Function.mem_support] at hq; split_ifs at hq with h
      · exact mem_supp.mpr hq
      · exact (hq rfl).elim)
  let c_eq : HSeries p := HahnSeries.single E (tc.coeff E)
  let c_gt : HSeries p := HahnSeries.mk (fun q => if E < q then tc.coeff q else 0)
    (tc.isPWO_support.mono fun q hq => by
      simp only [Function.mem_support] at hq; split_ifs at hq with h
      · exact mem_supp.mpr hq
      · exact (hq rfl).elim)
  have hsplit : tc = c_lt + c_eq + c_gt := by
    ext q
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_single]
    have hlt_c : c_lt.coeff q = if q < E then tc.coeff q else 0 := rfl
    have hgt_c : c_gt.coeff q = if E < q then tc.coeff q else 0 := rfl
    rw [hlt_c, hgt_c]
    rcases lt_trichotomy q E with hlt | rfl | hgt
    · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
    · simp
    · simp [hgt, hgt.ne', not_lt.mpr hgt.le]
  -- Part 1 (`c_gt`) and Part 2 (`c_eq`) are solved ALREADY in `InR1 p ⊆ InRHahn p`!
  have hc_gt_R1 : InR1 p c_gt := by
    have hsub : c_gt.support ⊆ tc.support := fun q hq => by
      rw [mem_supp] at hq; change (if E < q then tc.coeff q else 0) ≠ 0 at hq
      split_ifs at hq with h
      · exact mem_supp.mpr hq
      · exact (hq rfl).elim
    exact ⟨fun q hq => htc.1 q (hsub hq), htc.2.subset hsub⟩
  have hc_gt_gt : ∀ q ∈ c_gt.support, E < q := fun q hq => by
    rw [mem_supp] at hq; change (if E < q then tc.coeff q else 0) ≠ 0 at hq
    split_ifs at hq with h
    · exact h
    · exact (hq rfl).elim
  obtain ⟨z_gt, hz_gt_R1, hz_gt_sol⟩ := R1_solve_above_threshold p hu0 hα0 hαp hc_gt_R1 hc_gt_gt
  have hex_zeq : ∃ z_eq : HSeries p, InR1 p z_eq ∧ asOp p (HahnSeries.single α u0) z_eq = c_eq := by
    by_cases hcE : tc.coeff E = 0
    · refine ⟨0, inR1_zero p, ?_⟩
      unfold asOp; rw [zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, sub_zero]
      dsimp only [c_eq]; rw [hcE, map_zero]
    · have hElt1 : E < 1 := by
        by_contra hge
        exact hcE (by dsimp only [tc]; rw [truncOne_coeff, ite_eq_right hge])
      have hu1 : u0 ≠ 1 := fun h => hcE (by dsimp only [tc]; rw [truncOne_coeff, ite_eq_left hElt1]; exact hdig hElt1 h)
      have hE_zinv : IsZInvP p E := (htc.1 E (mem_supp.mpr hcE)).2
      have hB_zinv : IsZInvP p B := by
        have h := isZInvP_div_p hE_zinv
        rwa [show E / (p : ℚ) = B from mul_div_cancel_left₀ B hp_pos.ne'] at h
      let val : ZMod p := tc.coeff E * (1 - u0)⁻¹
      refine ⟨HahnSeries.single B val, inR1_single hB_pos.le hB_zinv val, ?_⟩
      unfold asOp
      rw [HahnSeries.single_pow, nsmul_eq_mul, ZMod.pow_card, HahnSeries.single_mul_single]
      have hmulE : (p : ℚ) * B = E := rfl
      have haddE : α + B = E := by linarith [hE_sub]
      rw [hmulE, haddE, ← HahnSeries.single_sub]
      dsimp only [c_eq]; congr 1; dsimp only [val]
      have hne : (1 : ZMod p) - u0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
      calc tc.coeff E * (1 - u0)⁻¹ - u0 * (tc.coeff E * (1 - u0)⁻¹)
          = tc.coeff E * ((1 - u0) * (1 - u0)⁻¹) := by ring
        _ = tc.coeff E := by rw [mul_inv_cancel₀ hne, mul_one]
  obtain ⟨z_eq, hz_eq_R1, hz_eq_sol⟩ := hex_zeq
  -- Part 3 (`c_lt`): solve EACH single term `single q (tc.coeff q)` (`q < E`) by an infinite
  -- strictly increasing well-ordered Hahn series `∑_{m=0}^∞ u0^m * c_q * t^{B - (E - q)/p^{m+1}}`!
  -- Wait: EVEN SIMPLER THAN GROUPING BY RAYS!! Solve `single q a` directly for EVERY `q ∈ S_lt`!
  let S_lt : Finset ℚ := htc.2.toFinset.filter (fun q => q < E)
  have hsingle_hahn (q : ℚ) (hq0 : 0 ≤ q) (hqE : q < E) (hqp : IsZInvP p q) (a : ZMod p) :
      ∃ z : HSeries p, InRHahn p z ∧ asOp p (HahnSeries.single α u0) z = HahnSeries.single q a := by
    let δ : ℚ := E - q
    have hδ_pos : 0 < δ := by linarith
    let γ : ℕ → ℚ := fun m => B - δ / (p : ℚ) ^ (m + 1)
    have hγ_strict : StrictMono γ := by
      intro m₁ m₂ hm
      dsimp only [γ]
      have hpow : (p : ℚ) ^ (m₁ + 1) < (p : ℚ) ^ (m₂ + 1) := pow_lt_pow_right₀ hp_gt1 (by omega)
      have hdiv : δ / (p : ℚ) ^ (m₂ + 1) < δ / (p : ℚ) ^ (m₁ + 1) :=
        div_lt_div_of_pos_left hδ_pos (pow_pos hp_pos _) hpow
      linarith
    have hγ0_eq : γ 0 = q / (p : ℚ) := by
      dsimp only [γ, δ, E]
      rw [pow_one, sub_div, mul_div_cancel_left₀ B hp_pos.ne']; ring
    have hγ_step (m : ℕ) : γ (m + 1) = (α + γ m) / (p : ℚ) := by
      dsimp only [γ]
      have h1 : α + (B - δ / (p : ℚ) ^ (m + 1)) = (p : ℚ) * B - δ / (p : ℚ) ^ (m + 1) := by
        dsimp only [E] at hE_sub; linarith
      conv_rhs => rw [h1, sub_div, mul_div_cancel_left₀ B hp_pos.ne', div_div, ← pow_succ]
    have hγ_good : ∀ m : ℕ, 0 ≤ γ m ∧ IsZInvP p (γ m) := by
      intro m; induction m with
      | zero => rw [hγ0_eq]; exact ⟨div_nonneg hq0 hp_pos.le, isZInvP_div_p hqp⟩
      | succ m ih =>
        rw [hγ_step m]; exact ⟨div_nonneg (by linarith [ih.1]) hp_pos.le, isZInvP_div_p (isZInvP_add hαp ih.2)⟩
    classical
    let b : ℚ → ZMod p := fun x =>
      if h : ∃ m : ℕ, γ m = x then u0 ^ (Nat.find h) * a else 0
    have hb_pwo : {x : ℚ | b x ≠ 0}.IsPWO := by
      apply (isPWO_range_strictMono γ hγ_strict).mono
      intro x hx
      change b x ≠ 0 at hx
      dsimp only [b] at hx
      split_ifs at hx with hex
      · exact hex
      · exact (hx rfl).elim
    let z : HSeries p := HahnSeries.mk b hb_pwo
    have hz_in : InRHahn p z := by
      intro x hx
      rw [mem_supp] at hx
      change b x ≠ 0 at hx
      dsimp only [b] at hx
      split_ifs at hx with hex
      · obtain ⟨m, rfl⟩ := hex; exact hγ_good m
      · exact (hx rfl).elim
    have hz_coeff (m : ℕ) : z.coeff (γ m) = u0 ^ m * a := by
      change b (γ m) = _
      dsimp only [b]
      have hex : ∃ k : ℕ, γ k = γ m := ⟨m, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hf : Nat.find hex = m := hγ_strict.injective (Nat.find_spec hex)
      rw [hf]
    have hz_coeff_not (x : ℚ) (hnot : ¬ ∃ m : ℕ, γ m = x) : z.coeff x = 0 := by
      change b x = 0; dsimp only [b]; simp only [hnot, ↓reduceDIte]
    refine ⟨z, hz_in, ?_⟩
    ext x
    unfold asOp
    rw [HahnSeries.coeff_sub, hahn_coeff_pow_prime, HahnSeries.coeff_single_mul, HahnSeries.coeff_single]
    by_cases hxq : x = q
    · rw [hxq, ite_eq_left rfl]
      have h2 : ¬ ∃ m : ℕ, γ m = q - α := by
        rintro ⟨m, hm⟩
        dsimp only [γ, δ] at hm
        have hmul : δ / (p : ℚ) ^ (m + 1) = δ := by dsimp only [δ]; linarith [hE_sub]
        have hpow1 : (1 : ℚ) < (p : ℚ) ^ (m + 1) := one_lt_pow₀ hp_gt1 (Nat.succ_ne_zero m)
        have hlt' : δ / (p : ℚ) ^ (m + 1) < δ := (div_lt_iff₀ (pow_pos hp_pos _)).mpr (by nlinarith)
        linarith
      rw [← hγ0_eq, hz_coeff 0, pow_zero, one_mul, hz_coeff_not _ h2, mul_zero, sub_zero]
    · rw [ite_eq_right hxq]
      by_cases hex : ∃ m : ℕ, γ m = x - α
      · obtain ⟨m, hm⟩ := hex
        have hdiv : x / (p : ℚ) = γ (m + 1) := by
          rw [hγ_step m]; congr 1; linarith
        rw [hdiv, ← hm, hz_coeff (m + 1), hz_coeff m, pow_succ', mul_assoc, sub_self]
      · have hnot2 : ¬ ∃ k : ℕ, γ k = x / (p : ℚ) := by
          rintro ⟨k, hk⟩
          cases k with
          | zero =>
            rw [hγ0_eq] at hk
            exact hxq (mul_right_cancel₀ (inv_ne_zero hp_pos.ne') (by simpa [div_eq_mul_inv] using hk.symm))
          | succ m =>
            apply hex; refine ⟨m, ?_⟩
            rw [hγ_step m] at hk
            have hm := mul_right_cancel₀ (inv_ne_zero hp_pos.ne') (by simpa [div_eq_mul_inv] using hk)
            linarith
        rw [hz_coeff_not _ hnot2, hz_coeff_not _ hex, mul_zero, sub_self]
  -- Sum `hsingle_hahn` over the finite set `S_lt`!
  have hex_zlt : ∃ z_lt : HSeries p, InRHahn p z_lt ∧ asOp p (HahnSeries.single α u0) z_lt = c_lt := by
    have hc_lt_eq : c_lt = ∑ q ∈ S_lt, HahnSeries.single q (tc.coeff q) := by
      ext x
      rw [HahnSeries.coeff_sum]
      simp_rw [HahnSeries.coeff_single]
      change (if x < E then tc.coeff x else 0) = _
      by_cases hx : x ∈ S_lt
      · have hxE : x < E := (Finset.mem_filter.mp hx).2
        rw [ite_eq_left hxE, Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; rw [ite_eq_right (Ne.symm hyx)]
        · intro hnot; exact absurd hx hnot
      · have h0 : (if x < E then tc.coeff x else 0) = 0 := by
          split_ifs with hlt
          · by_contra hne
            exact hx (Finset.mem_filter.mpr ⟨htc.2.mem_toFinset.mpr (mem_supp.mpr hne), hlt⟩)
          · rfl
        rw [h0]
        symm
        apply Finset.sum_eq_zero; intro y hy
        rw [ite_eq_right (fun (h : x = y) => hx (h ▸ hy))]
    have hsum_sol : ∀ s : Finset ℚ, (∀ q ∈ s, q ∈ S_lt) →
        ∃ z : HSeries p, InRHahn p z ∧
          asOp p (HahnSeries.single α u0) z = ∑ q ∈ s, HahnSeries.single q (tc.coeff q) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        intro _; refine ⟨0, inRHahn_zero p, ?_⟩
        unfold asOp; simp [zero_pow (Fact.out : p.Prime).ne_zero]
      | insert a s ha ih =>
        intro hs
        obtain ⟨z1, hz1_in, hz1_eq⟩ := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
        have haS := hs a (Finset.mem_insert_self a s)
        have ha_mem := Finset.mem_filter.mp haS
        have ha_prop := htc.1 a (htc.2.mem_toFinset.mp ha_mem.1)
        obtain ⟨z0, hz0_in, hz0_eq⟩ := hsingle_hahn a ha_prop.1 ha_mem.2 ha_prop.2 (tc.coeff a)
        refine ⟨z0 + z1, inRHahn_add hz0_in hz1_in, ?_⟩
        rw [Finset.sum_insert ha, ← hz0_eq, ← hz1_eq]
        unfold asOp; rw [add_pow_char, mul_add]; ring
    rw [hc_lt_eq]
    exact hsum_sol S_lt fun _ h => h
  obtain ⟨z_lt, hz_lt_in, hz_lt_sol⟩ := hex_zlt
  refine ⟨z_lt + z_eq + z_gt, inRHahn_add (inRHahn_add hz_lt_in hz_eq_R1.1) hz_gt_R1.1, ?_⟩
  have has_add (a b : HSeries p) :
      asOp p (HahnSeries.single α u0) (a + b) =
      asOp p (HahnSeries.single α u0) a + asOp p (HahnSeries.single α u0) b := by
    unfold asOp; rw [add_pow_char, mul_add]; ring
  intro q hq
  rw [has_add, has_add, hz_lt_sol, hz_eq_sol, HahnSeries.coeff_add, HahnSeries.coeff_add, hz_gt_sol q hq]
  have := congrArg (fun f : HSeries p => f.coeff q) hsplit
  rw [HahnSeries.coeff_add, HahnSeries.coeff_add] at this
  rw [← this]
  dsimp only [tc]; rw [truncOne_coeff, ite_eq_left hq]

/-- **Corollary 3A (Critical $R_{\mathrm{Hahn}} \setminus R_1$ Gap — Generalized Prop 1.3 for ALL $p, u_0 \neq 0$):**
At $\alpha = 1 - 1/p$ and ANY $u_0 \in \mathbb{F}_p^\times$, `z^p - u0 * t^{1 - 1/p} * z ≡ 1 (mod t)`
has **NO** solution in $R_1$, yet **ALWAYS** has a well-ordered solution in $R_{\mathrm{Hahn}}$! -/
theorem R1_vs_RHahn_critical_gap (p : ℕ) [Fact p.Prime] {u0 : ZMod p} (hu0 : u0 ≠ 0) :
    (¬ ∃ z : HSeries p, InR1 p z ∧ TruncEq (asOp p (HahnSeries.single (1 - (1 : ℚ) / p) u0) z) 1) ∧
    (∃ z : HSeries p, InRHahn p z ∧ TruncEq (asOp p (HahnSeries.single (1 - (1 : ℚ) / p) u0) z) 1) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hα0 : 0 < 1 - (1 : ℚ) / (p : ℚ) := by
    have : (1 : ℚ) / (p : ℚ) < 1 := (div_lt_one hp_pos).mpr hp_gt1; linarith
  have hαp : IsZInvP p (1 - (1 : ℚ) / (p : ℚ)) := isZInvP_sub (isZInvP_one p) (isZInvP_div_p (isZInvP_one p))
  have hE1 : (p : ℚ) * ((1 - (1 : ℚ) / (p : ℚ)) / ((p : ℚ) - 1)) = 1 := by
    have hpm1 : (p : ℚ) - 1 ≠ 0 := by linarith
    field_simp [hp_pos.ne', hpm1]
  have hB : (1 - (1 : ℚ) / (p : ℚ)) / ((p : ℚ) - 1) = (1 : ℚ) / (p : ℚ) := by
    have hpm1 : (p : ℚ) - 1 ≠ 0 := by linarith
    field_simp [hp_pos.ne', hpm1]
  constructor
  · rw [R1_single_crit_subcrit_iff p hu0 hα0 le_rfl hαp (inR1_one p)]
    rintro ⟨hrays, _⟩
    have h0 := hrays 1 (by rw [hB]; exact (div_lt_one hp_pos).mpr hp_gt1) (by rw [hE1])
    rw [hE1] at h0
    have hK : ∀ k : ℕ, 1 ≤ k → (truncOne (1 : HSeries p)).coeff (1 - (1 : ℚ) / (p : ℚ) ^ k) = 0 := by
      intro k hk
      rw [truncOne_coeff]
      split_ifs with hlt
      · change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff _ = 0
        rw [HahnSeries.coeff_single, ite_eq_right]
        have h1 : (1 : ℚ) < (p : ℚ) ^ k := one_lt_pow₀ hp_gt1 (by omega)
        have h2 : (1 : ℚ) / (p : ℚ) ^ k < 1 := (div_lt_one (pow_pos hp_pos k)).mpr h1
        linarith
      · rfl
    rw [twistedRayInv_eq_sum_range p u0 one_pos (inR1_truncOne (inR1_one p)).2 1 hK] at h0
    simp only [Finset.sum_range_one, pow_zero, one_mul, div_one, sub_self, truncOne_coeff,
      zero_lt_one, ↓reduceIte] at h0
    have h10 : (1 : HSeries p).coeff 0 = 1 := by
      change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff 0 = 1; simp
    rw [h10] at h0
    exact one_ne_zero h0
  · exact RHahn_single_as_solvable_of_digit p hu0 hα0 le_rfl hαp (inR1_one p) (fun hlt _ => by linarith [hE1])

/-- **Corollary 3B (Subcritical Non-$\mathbb{Z}[1/p]$ Gap at $p = 3, \alpha = 1/3, B = 1/6 \notin \mathbb{Z}[1/3]$):**
`z^3 - t^{1/3} * z ≡ 1 (mod t)` has **NO** solution in $R_1$, yet **HAS** a solution in $R_{\mathrm{Hahn}}$! -/
theorem R1_vs_RHahn_subcritical_nonZ1p_gap :
    (¬ IsZInvP 3 ((1 : ℚ) / 6)) ∧
    (¬ ∃ z : HSeries 3, InR1 3 z ∧ TruncEq (asOp 3 (HahnSeries.single ((1 : ℚ) / 3) 1) z) 1) ∧
    (∃ z : HSeries 3, InRHahn 3 z ∧ TruncEq (asOp 3 (HahnSeries.single ((1 : ℚ) / 3) 1) z) 1) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hαp : IsZInvP 3 ((1 : ℚ) / 3) := ⟨1, 1, by norm_num⟩
  have hnot : ¬ IsZInvP 3 ((1 : ℚ) / 6) := by
    rintro ⟨a, k, heq⟩
    have hpow : ((3 : ℚ) ^ k) ≠ 0 := by positivity
    have h1 : (3 : ℚ) ^ k = 6 * (a : ℚ) := by
      have hm := congrArg (· * (6 * (3 : ℚ) ^ k)) heq
      norm_num at hm
      field_simp [hpow] at hm
      linarith
    have h1z : (3 : ℤ) ^ k = 6 * a := by exact_mod_cast h1
    have h2 : (2 : ℤ) ∣ (3 : ℤ) ^ k := ⟨3 * a, by linarith⟩
    have h2n : 2 ∣ 3 ^ k := by exact_mod_cast h2
    have hprime : Nat.Prime 2 := by decide
    have h23 : 2 ∣ 3 := hprime.dvd_of_dvd_pow h2n
    omega
  refine ⟨hnot, ?_, ?_⟩
  · rw [R1_single_crit_subcrit_iff 3 one_ne_zero (by norm_num) (by norm_num) hαp (inR1_one 3)]
    rintro ⟨hrays, _⟩
    have hE : ((3 : ℕ) : ℚ) * (((1 : ℚ) / 3) / (((3 : ℕ) : ℚ) - 1)) = (1 : ℚ) / 2 := by norm_num
    have hB : ((1 : ℚ) / 3) / (((3 : ℕ) : ℚ) - 1) = (1 : ℚ) / 6 := by norm_num
    have h0 := hrays ((1 : ℚ) / 2) (by rw [hB]; norm_num) (by rw [hE])
    rw [hE] at h0
    have hK : ∀ k : ℕ, 1 ≤ k →
        (truncOne (1 : HSeries 3)).coeff ((1 : ℚ) / 2 - ((1 : ℚ) / 2) / ((3 : ℕ) : ℚ) ^ k) = 0 := by
      intro k hk
      rw [truncOne_coeff]
      split_ifs with hlt
      · change (HahnSeries.single (0 : ℚ) (1 : ZMod 3)).coeff _ = 0
        rw [HahnSeries.coeff_single, ite_eq_right]
        have h1 : (1 : ℚ) < (3 : ℚ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
        have h2 : ((1 : ℚ) / 2) / ((3 : ℕ) : ℚ) ^ k < (1 : ℚ) / 2 := by
          norm_num; exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
        linarith
      · rfl
    rw [twistedRayInv_eq_sum_range 3 1 (by norm_num) (inR1_truncOne (inR1_one 3)).2 1 hK] at h0
    simp only [Finset.sum_range_one, pow_zero, one_mul, div_one, sub_self, truncOne_coeff,
      zero_lt_one, ↓reduceIte] at h0
    have h10 : (1 : HSeries 3).coeff 0 = 1 := by
      change (HahnSeries.single (0 : ℚ) (1 : ZMod 3)).coeff 0 = 1; simp
    rw [h10] at h0
    exact one_ne_zero h0
  · apply RHahn_single_as_solvable_of_digit 3 one_ne_zero (by norm_num) (by norm_num) hαp (inR1_one 3)
    intro _ _
    have hE : ((3 : ℕ) : ℚ) * (((1 : ℚ) / 3) / (((3 : ℕ) : ℚ) - 1)) = (1 : ℚ) / 2 := by norm_num
    rw [hE]
    change (HahnSeries.single (0 : ℚ) (1 : ZMod 3)).coeff ((1 : ℚ) / 2) = 0
    rw [HahnSeries.coeff_single, ite_eq_right (by norm_num)]

/-- **Corollary 3C (Codimension $\ge 2$ in $R_1$ vs. Codimension $\le 1$ in $R_{\mathrm{Hahn}}$):**
For EVERY prime `p` and EVERY critical/subcritical `α ∈ (0, 1 - 1/p]` with `IsZInvP p α`:
1. In **$R_{\mathrm{Hahn}}$**: EVERY pair `c₁, c₂ ∈ R_1` admits a **nonzero** `(a₁, a₂) ∈ 𝔽_p²`
   such that `a₁ * c₁ + a₂ * c₂` is solvable (`dim(R_Hahn / A_{t^α}) ≤ 1`)!
2. In **$R_1$**: there exist explicit `c₁, c₂ ∈ R_1` with **NO** nonzero `(a₁, a₂) ∈ 𝔽_p²`
   making `a₁ * c₁ + a₂ * c₂` solvable (`dim(R_1 / A_{t^α}) ≥ 2`, separating $R_1$ from $R_{\mathrm{Hahn}}$
   at EVERY single critical or subcritical scale)! -/
theorem R1_vs_RHahn_codim_separation (p : ℕ) [Fact p.Prime]
    {α : ℚ} (hα0 : 0 < α) (hα1 : α ≤ 1 - (1 : ℚ) / (p : ℚ)) (hαp : IsZInvP p α) :
    (∀ c₁ c₂ : HSeries p, InR1 p c₁ → InR1 p c₂ →
      ∃ a₁ a₂ : ZMod p, (a₁ ≠ 0 ∨ a₂ ≠ 0) ∧
        ∃ z : HSeries p, InRHahn p z ∧
          TruncEq (asOp p (HahnSeries.single α 1) z)
            (HahnSeries.single 0 a₁ * c₁ + HahnSeries.single 0 a₂ * c₂)) ∧
    (∃ c₁ c₂ : HSeries p, InR1 p c₁ ∧ InR1 p c₂ ∧
      ∀ a₁ a₂ : ZMod p, (a₁ ≠ 0 ∨ a₂ ≠ 0) →
        ¬ ∃ z : HSeries p, InR1 p z ∧
          TruncEq (asOp p (HahnSeries.single α 1) z)
            (HahnSeries.single 0 a₁ * c₁ + HahnSeries.single 0 a₂ * c₂)) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  let B : ℚ := α / ((p : ℚ) - 1)
  let E : ℚ := (p : ℚ) * B
  have hB_pos : 0 < B := div_pos hα0 hpm1_pos
  have hE_le1 : E ≤ 1 := by
    dsimp only [E, B]
    have h1 : (p : ℚ) * (α / ((p : ℚ) - 1)) ≤ 1 ↔ α ≤ ((p : ℚ) - 1) / (p : ℚ) := by
      rw [mul_div_assoc', div_le_one hpm1_pos, le_div_iff₀ hp_pos]; ring_nf
    rw [h1]
    have h2 : ((p : ℚ) - 1) / (p : ℚ) = 1 - (1 : ℚ) / (p : ℚ) := by field_simp [hp_pos.ne']
    rwa [h2]
  constructor
  · intro c₁ c₂ hc₁ hc₂
    by_cases h1 : c₁.coeff E = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      have hcomb : InR1 p (HahnSeries.single 0 (1 : ZMod p) * c₁ + HahnSeries.single 0 (0 : ZMod p) * c₂) :=
        inR1_add (inR1_mul (inR1_single le_rfl (isZInvP_zero p) 1) hc₁)
          (inR1_mul (inR1_single le_rfl (isZInvP_zero p) 0) hc₂)
      apply RHahn_single_as_solvable_of_digit p one_ne_zero hα0 hα1 hαp hcomb
      intro _ _
      rw [HahnSeries.coeff_add, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, sub_zero,
        one_mul, zero_mul, add_zero, h1]
    · refine ⟨c₂.coeff E, -(c₁.coeff E), Or.inr (neg_ne_zero.mpr h1), ?_⟩
      have hcomb : InR1 p (HahnSeries.single 0 (c₂.coeff E) * c₁ + HahnSeries.single 0 (-(c₁.coeff E)) * c₂) :=
        inR1_add (inR1_mul (inR1_single le_rfl (isZInvP_zero p) _) hc₁)
          (inR1_mul (inR1_single le_rfl (isZInvP_zero p) _) hc₂)
      apply RHahn_single_as_solvable_of_digit p one_ne_zero hα0 hα1 hαp hcomb
      intro _ _
      rw [HahnSeries.coeff_add, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, sub_zero]
      ring
  · -- Pick `c₁ = 1` (at exponent `0`, ray `δ₁ = E`) and `c₂ = t^{α / p^2}` (exponent `0 < α / p^2 < E`, ray `δ₂ ≠ E`)!
    -- Wait: check if `E - α / p^2` lies on a DIFFERENT ray from `E`!
    -- Since `E - α / p^2 = E - (p - 1) B / p^2 = B * (p - (p-1)/p^2) ∈ (B, E)`!
    -- YES!! `B < E - α / p^2 < E`! So `δ₂ := E - α / p^2` is ALREADY in `(B, E]` AND strictly `< E = δ₁`!!
    let q₂ : ℚ := α / (p : ℚ) ^ 2
    have hq₂_pos : 0 < q₂ := div_pos hα0 (pow_pos hp_pos 2)
    have hq₂_zinv : IsZInvP p q₂ := isZInvP_div_pow_p hαp 2
    have hδ₂_lo : B < E - q₂ := by
      dsimp only [q₂, E, B]
      have h1 : α = ((p : ℚ) - 1) * (α / ((p : ℚ) - 1)) := by field_simp [hpm1_pos.ne']
      have h2 : α / (p : ℚ) ^ 2 < α := (div_lt_iff₀ (pow_pos hp_pos 2)).mpr (by
        have : (1 : ℚ) < (p : ℚ) ^ 2 := one_lt_pow₀ hp_gt1 (by norm_num); nlinarith)
      linarith [show (p : ℚ) * (α / ((p : ℚ) - 1)) - α = α / ((p : ℚ) - 1) by field_simp [hpm1_pos.ne']; ring]
    have hδ₂_lt : E - q₂ < E := by linarith
    have hq₂_lt1 : q₂ < 1 := by linarith [hδ₂_lo, hE_le1, hB_pos]
    let c₁ : HSeries p := 1
    let c₂ : HSeries p := tQ p q₂
    refine ⟨c₁, c₂, inR1_one p, inR1_single hq₂_pos.le hq₂_zinv 1, fun a₁ a₂ ha => ?_⟩
    have hcomb_R1 : InR1 p (HahnSeries.single 0 a₁ * c₁ + HahnSeries.single 0 a₂ * c₂) :=
      inR1_add (inR1_mul (inR1_single le_rfl (isZInvP_zero p) _) (inR1_one p))
        (inR1_mul (inR1_single le_rfl (isZInvP_zero p) _) (inR1_single hq₂_pos.le hq₂_zinv 1))
    rw [R1_single_crit_subcrit_iff p one_ne_zero hα0 hα1 hαp hcomb_R1]
    rintro ⟨hrays, _⟩
    have hcomb_eq : HahnSeries.single 0 a₁ * c₁ + HahnSeries.single 0 a₂ * c₂ =
        HahnSeries.single (0 : ℚ) a₁ + HahnSeries.single q₂ a₂ := by
      dsimp only [c₁, c₂]
      rw [mul_one, HahnSeries.single_mul_single, zero_add, mul_one]
    have htc_eq : truncOne (HahnSeries.single 0 a₁ * c₁ + HahnSeries.single 0 a₂ * c₂) =
        HahnSeries.single (0 : ℚ) a₁ + HahnSeries.single q₂ a₂ := by
      rw [hcomb_eq]; ext q
      rw [truncOne_coeff, HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
      split_ifs with hlt h0 h2
      · rfl
      · rfl
      · rfl
      · rfl
      · linarith
      · linarith
      · linarith
      · simp
    rcases ha with ha1 | ha2
    · -- Evaluate `hrays` at `δ0 = E` (hits ONLY `q = 0`, NOT `q = q₂`!):
      have h0 := hrays E (by dsimp only [E]; nlinarith) le_rfl
      rw [htc_eq] at h0
      have hK : ∀ k : ℕ, 1 ≤ k →
          (HahnSeries.single (0 : ℚ) a₁ + HahnSeries.single q₂ a₂ : HSeries p).coeff (E - E / (p : ℚ) ^ k) = 0 := by
        intro k hk
        rw [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
        have hne0 : E - E / (p : ℚ) ^ k ≠ 0 := by
          have h1 : (1 : ℚ) < (p : ℚ) ^ k := one_lt_pow₀ hp_gt1 (by omega)
          have h2 : E / (p : ℚ) ^ k < E := (div_lt_iff₀ (pow_pos hp_pos k)).mpr (by dsimp only [E]; nlinarith)
          linarith
        have hneq2 : E - E / (p : ℚ) ^ k ≠ q₂ := by
          intro heq
          have heq' : (p : ℚ) * B - E / (p : ℚ) ^ k = (p : ℚ) * B - (E - q₂) / (p : ℚ) ^ 0 := by
            rw [pow_zero, div_one]; change E - E / (p : ℚ) ^ k = E - (E - q₂); linarith
          have ⟨hdeq, _⟩ := ray_decomp_unique p hB_pos (by nlinarith) le_rfl
            hδ₂_lo hδ₂_lt.le heq'
          linarith
        rw [ite_eq_right hne0, ite_eq_right hneq2, add_zero]
      rw [twistedRayInv_eq_sum_range p 1 (by dsimp only [E]; nlinarith)
        (support_finite_add (support_finite_single 0 a₁) (support_finite_single q₂ a₂)) 1 hK] at h0
      simp only [Finset.sum_range_one, pow_zero, one_mul, div_one, sub_self,
        HahnSeries.coeff_add, HahnSeries.coeff_single, ↓reduceIte,
        ite_eq_right (ne_of_lt hq₂_pos), add_zero] at h0
      exact ha1 h0
    · -- Evaluate `hrays` at `δ0 = E - q₂` (hits ONLY `q = q₂`, NOT `q = 0`!):
      have h0 := hrays (E - q₂) hδ₂_lo hδ₂_lt.le
      rw [htc_eq] at h0
      have hK : ∀ k : ℕ, 1 ≤ k →
          (HahnSeries.single (0 : ℚ) a₁ + HahnSeries.single q₂ a₂ : HSeries p).coeff
            (E - (E - q₂) / (p : ℚ) ^ k) = 0 := by
        intro k hk
        rw [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
        have hne0 : E - (E - q₂) / (p : ℚ) ^ k ≠ 0 := by
          have h1 : (1 : ℚ) < (p : ℚ) ^ k := one_lt_pow₀ hp_gt1 (by omega)
          have h2 : (E - q₂) / (p : ℚ) ^ k < E - q₂ :=
            (div_lt_iff₀ (pow_pos hp_pos k)).mpr (by nlinarith [hδ₂_lo, hB_pos])
          linarith
        have hneq2 : E - (E - q₂) / (p : ℚ) ^ k ≠ q₂ := by
          have h1 : (1 : ℚ) < (p : ℚ) ^ k := one_lt_pow₀ hp_gt1 (by omega)
          have h2 : (E - q₂) / (p : ℚ) ^ k < E - q₂ :=
            (div_lt_iff₀ (pow_pos hp_pos k)).mpr (by nlinarith [hδ₂_lo, hB_pos])
          linarith
        rw [ite_eq_right hne0, ite_eq_right hneq2, add_zero]
      rw [twistedRayInv_eq_sum_range p 1 (by linarith [hδ₂_lo, hB_pos])
        (support_finite_add (support_finite_single 0 a₁) (support_finite_single q₂ a₂)) 1 hK] at h0
      simp only [Finset.sum_range_one, pow_zero, one_mul, div_one, sub_sub_cancel,
        HahnSeries.coeff_add, HahnSeries.coeff_single, ↓reduceIte,
        ite_eq_right (ne_of_gt hq₂_pos), zero_add] at h0
      exact ha2 h0

/-- **Corollary 3D (Sharp Moving-$\varpi$ Critical-Shell Contrast at $p = 2$):**
At $p = 2$, BOTH $\varpi_1 = t^{1/2}$ and $\varpi_2 = t^{1/2} + t^{3/4}$ lie on the exact
critical shell $v(\varpi) = 1/2$ ($\varpi^2 \equiv 0 \pmod t$):
- `z^2 - ϖ₁ * z ≡ 1 (mod t)` has **NO** solution in $R_1$, whereas
- `z^2 - ϖ₂ * z ≡ 1 (mod t)` **HAS** explicit solution `z = 1 + t^{1/4} ∈ R_1`!
(Because $\varpi_2^{-1} = t^{-1/2} + t^{-1/4} + O(1) \in \wp(L) + \mathcal{O}_L$!) -/
theorem p2_critical_shell_contrast :
    let ϖ₁ : HSeries 2 := tQ 2 (1 / 2)
    let ϖ₂ : HSeries 2 := tQ 2 (1 / 2) + tQ 2 (3 / 4)
    InR1 2 ϖ₁ ∧ InR1 2 ϖ₂ ∧ TruncEq (ϖ₁ ^ 2) 0 ∧ TruncEq (ϖ₂ ^ 2) 0 ∧
    (¬ ∃ z : HSeries 2, InR1 2 z ∧ TruncEq (asOp 2 ϖ₁ z) 1) ∧
    (∃ z : HSeries 2, InR1 2 z ∧ TruncEq (asOp 2 ϖ₂ z) 1) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have _ : CharP (HSeries 2) 2 := hSeries_charP 2
  intro ϖ₁ ϖ₂
  have h12 : IsZInvP 2 (1 / 2) := ⟨1, 1, by norm_num⟩
  have h34 : IsZInvP 2 (3 / 4) := ⟨3, 2, by norm_num⟩
  have h14 : IsZInvP 2 (1 / 4) := ⟨1, 2, by norm_num⟩
  have hϖ₁ : InR1 2 ϖ₁ := inR1_single (by norm_num) h12 1
  have hϖ₂ : InR1 2 ϖ₂ := inR1_add hϖ₁ (inR1_single (by norm_num) h34 1)
  refine ⟨hϖ₁, hϖ₂, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [HahnSeries.coeff_zero, hahn_coeff_pow_prime]
    change (HahnSeries.single ((1 : ℚ) / 2) (1 : ZMod 2)).coeff (q / (2 : ℚ)) = 0
    rw [HahnSeries.coeff_single, ite_eq_right (by linarith)]
  · intro q hq
    rw [HahnSeries.coeff_zero, hahn_coeff_pow_prime]
    dsimp only [ϖ₂]
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single,
      ite_eq_right (by linarith), ite_eq_right (by linarith), add_zero]
  · have hgap := (R1_vs_RHahn_critical_gap 2 one_ne_zero).1
    have heq : (1 : ℚ) - (1 : ℚ) / (2 : ℕ) = (1 : ℚ) / 2 := by norm_num
    rw [heq] at hgap
    exact hgap
  · refine ⟨1 + tQ 2 (1 / 4), inR1_add (inR1_one 2) (inR1_single (by norm_num) h14 1), ?_⟩
    intro q hq
    unfold asOp
    dsimp only [ϖ₂]
    have hexp : (1 + tQ 2 (1 / 4)) ^ 2 - (tQ 2 (1 / 2) + tQ 2 (3 / 4)) * (1 + tQ 2 (1 / 4)) =
        1 - tQ 2 1 := by
      have hsq : (1 + tQ 2 (1 / 4) : HSeries 2) ^ 2 = 1 + tQ 2 (1 / 2) := by
        rw [add_pow_char, one_pow, HahnSeries.single_pow, nsmul_eq_mul, one_pow]
        congr 1; congr 1; norm_num
      rw [hsq, add_mul, mul_add, mul_add, mul_one, mul_one,
        HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]
      have h1 : (1 : ℚ) / 2 + (1 : ℚ) / 4 = 3 / 4 := by norm_num
      have h2 : (3 : ℚ) / 4 + (1 : ℚ) / 4 = 1 := by norm_num
      rw [h1, h2]
      have hchar2 : ∀ a : HSeries 2, a + a = 0 := fun a => by
        have h20 : (2 : HSeries 2) = 0 := by
          have := CharP.cast_eq_zero (HSeries 2) 2
          simpa using this
        calc a + a = (2 : HSeries 2) * a := by ring
          _ = 0 := by rw [h20, zero_mul]
      calc 1 + tQ 2 (1 / 2) - (tQ 2 (1 / 2) + tQ 2 (3 / 4) + (tQ 2 (3 / 4) + tQ 2 1))
          = 1 + (tQ 2 (1 / 2) - tQ 2 (1 / 2)) - (tQ 2 (3 / 4) + tQ 2 (3 / 4)) - tQ 2 1 := by ring
        _ = 1 - tQ 2 1 := by rw [sub_self, hchar2, add_zero, sub_zero]
    rw [hexp, HahnSeries.coeff_sub]
    change (1 : HSeries 2).coeff q - (HahnSeries.single (1 : ℚ) (1 : ZMod 2)).coeff q = (1 : HSeries 2).coeff q
    rw [HahnSeries.coeff_single, ite_eq_right (ne_of_lt hq), sub_zero]

end SingleRowR1Classification


/-! ## Section 4: Survival of Coupled Multi-Row Affineness Over $R_1 = \mathcal{O}_L / t \mathcal{O}_L$ -/

section CoupledBoundedR1

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))

/-- Basic valuation identity for multiplicative inverses. -/
theorem addVal_inv {a : L} (ha : a ≠ 0) : addVal v a⁻¹ = -addVal v a := by
  have h := addVal_mul v ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, addVal_one] at h
  linarith

/-- Any integral polynomial `g ∈ O_L[X]` evaluated at `x ∈ O_L` stays in `O_L`. -/
theorem hasValGe_eval_of_coeff_ge_zero {g : Polynomial L} {x : L}
    (hg : ∀ k : ℕ, HasValGe v (g.coeff k) 0) (hx : HasValGe v x 0) :
    HasValGe v (g.eval x) 0 := by
  rw [Polynomial.eval_eq_sum]
  unfold Polynomial.sum
  have hsum : ∀ s : Finset ℕ, HasValGe v (∑ k ∈ s, g.coeff k * x ^ k) 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => left; simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      apply hasValGe_add v _ ih
      have hpow : HasValGe v (x ^ a) 0 := by
        simpa using hasValGe_pow v hx a
      simpa using hasValGe_mul v (hg a) hpow
  exact hsum g.support

variable (p : ℕ) [Fact p.Prime] [CharP L p]

omit [CharP L p] in
/-- Exact algebraic rescaling identity:
`wp p (ϖ⁻¹ * z) = (ϖ ^ p)⁻¹ * (z ^ p - ϖ ^ (p - 1) * z)`. -/
private theorem wp_inv_mul_eq {ϖ : L} (hϖ : ϖ ≠ 0) (z : L) :
    wp p (ϖ⁻¹ * z) = (ϖ ^ p)⁻¹ * (z ^ p - ϖ ^ (p - 1) * z) := by
  have hpow : ϖ ^ (p - 1) * ϖ = ϖ ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  have hne : ϖ ^ p ≠ 0 := pow_ne_zero p hϖ
  have h1 : (ϖ ^ p)⁻¹ * ϖ ^ (p - 1) = ϖ⁻¹ := by
    calc (ϖ ^ p)⁻¹ * ϖ ^ (p - 1)
        = (ϖ ^ p)⁻¹ * (ϖ ^ (p - 1) * ϖ) * ϖ⁻¹ := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hϖ, mul_one]
      _ = (ϖ ^ p)⁻¹ * ϖ ^ p * ϖ⁻¹ := by rw [hpow]
      _ = ϖ⁻¹ := by rw [inv_mul_cancel₀ hne, one_mul]
  unfold wp
  rw [mul_pow, inv_pow, mul_sub, ← mul_assoc, h1]

/-- **Canonical Transfer (Subcritical Shell $0 < v(\varpi) < 1/p$):**
Over any char-$p$ rank-1 Henselian valued field `(L, v)` (`hHensel`), for any `ϖ` with
`0 < addVal v ϖ < 1 / p` and any `c ∈ O_L`:
`∃ z ∈ O_L, z^p - ϖ^(p-1) * z ≡ c (mod t O_L)` **IF AND ONLY IF** `(ϖ^p)⁻¹ * c ∈ wp(L)`! -/
theorem R1_subcritical_iff_L_inWP
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {ϖ c : L} (hϖ : ϖ ≠ 0) (hϖ0 : 0 < addVal v ϖ) (hϖ1 : addVal v ϖ < 1 / (p : ℝ))
    (hc : HasValGe v c 0) :
    (∃ z : L, HasValGe v z 0 ∧ HasValGe v (z ^ p - ϖ ^ (p - 1) * z - c) 1) ↔
    InWP p ((ϖ ^ p)⁻¹ * c) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hγ : 0 < 1 - (p : ℝ) * addVal v ϖ := by
    have hlt := (lt_div_iff₀ hp_pos).mp hϖ1
    linarith
  have hϖp_ne : ϖ ^ p ≠ 0 := pow_ne_zero p hϖ
  have hϖp_val : addVal v (ϖ ^ p) = (p : ℝ) * addVal v ϖ := addVal_pow v hϖ p
  have hϖpinv_val : addVal v (ϖ ^ p)⁻¹ = -(p : ℝ) * addVal v ϖ := by
    rw [addVal_inv v hϖp_ne, hϖp_val]; ring
  have hrescale :
      (∃ z : L, HasValGe v z 0 ∧ HasValGe v (z ^ p - ϖ ^ (p - 1) * z - c) 1) ↔
      (∃ y : L, HasValGe v y (-addVal v ϖ) ∧
        HasValGe v (wp p y - (ϖ ^ p)⁻¹ * c) (1 - (p : ℝ) * addVal v ϖ)) := by
    constructor
    · rintro ⟨z, hz, herr⟩
      refine ⟨ϖ⁻¹ * z, ?_, ?_⟩
      · have h1 := hasValGe_mul v (Or.inr (addVal_inv v hϖ).ge : HasValGe v ϖ⁻¹ (-addVal v ϖ)) hz
        rwa [add_zero] at h1
      · have heq : wp p (ϖ⁻¹ * z) - (ϖ ^ p)⁻¹ * c = (ϖ ^ p)⁻¹ * (z ^ p - ϖ ^ (p - 1) * z - c) := by
          rw [wp_inv_mul_eq p hϖ z]; ring
        rw [heq]
        have h1 := hasValGe_mul v (Or.inr hϖpinv_val.ge : HasValGe v (ϖ ^ p)⁻¹ (-(p : ℝ) * addVal v ϖ)) herr
        rwa [show -(p : ℝ) * addVal v ϖ + 1 = 1 - (p : ℝ) * addVal v ϖ by ring] at h1
    · rintro ⟨y, hy, herr⟩
      refine ⟨ϖ * y, ?_, ?_⟩
      · have h1 := hasValGe_mul v (Or.inr le_rfl : HasValGe v ϖ (addVal v ϖ)) hy
        rwa [add_neg_cancel] at h1
      · have hinv : ϖ⁻¹ * (ϖ * y) = y := by rw [← mul_assoc, inv_mul_cancel₀ hϖ, one_mul]
        have heq : (ϖ * y) ^ p - ϖ ^ (p - 1) * (ϖ * y) - c =
            ϖ ^ p * (wp p y - (ϖ ^ p)⁻¹ * c) := by
          have hw := wp_inv_mul_eq p hϖ (ϖ * y)
          rw [hinv] at hw
          rw [hw, mul_sub, mul_inv_cancel_left₀ hϖp_ne, mul_inv_cancel_left₀ hϖp_ne]
        rw [heq]
        have h1 := hasValGe_mul v (Or.inr hϖp_val.ge : HasValGe v (ϖ ^ p) ((p : ℝ) * addVal v ϖ)) herr
        rwa [show (p : ℝ) * addVal v ϖ + (1 - (p : ℝ) * addVal v ϖ) = 1 by ring] at h1
  rw [hrescale, approx_bounded_wp_subcritical_iff v p hHensel hϖ0 hγ ((ϖ ^ p)⁻¹ * c)]
  have hc_bound : HasValGe v ((ϖ ^ p)⁻¹ * c) (-(p : ℝ) * addVal v ϖ) := by
    have h1 := hasValGe_mul v (Or.inr hϖpinv_val.ge : HasValGe v (ϖ ^ p)⁻¹ (-(p : ℝ) * addVal v ϖ)) hc
    rwa [add_zero] at h1
  exact ⟨fun h => h.1, fun h => ⟨h, hc_bound⟩⟩

omit [CharP L p] in
/-- **Canonical Transfer (Critical Shell $v(\varpi) = 1/p$):**
On the exact critical shell `addVal v ϖ = 1 / p`, for ANY `c ∈ O_L`:
`∃ z ∈ O_L, z^p - ϖ^(p-1) * z ≡ c (mod t O_L)` **IF AND ONLY IF**
`(ϖ^p)⁻¹ * c ∈ wp(L) + O_L`! -/
theorem R1_critical_iff_L_inWP_add_O
    {ϖ c : L} (hϖ : ϖ ≠ 0) (hϖ1 : addVal v ϖ = 1 / (p : ℝ))
    (hc : HasValGe v c 0) :
    (∃ z : L, HasValGe v z 0 ∧ HasValGe v (z ^ p - ϖ ^ (p - 1) * z - c) 1) ↔
    (∃ r : L, HasValGe v r 0 ∧ InWP p ((ϖ ^ p)⁻¹ * c - r)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hϖ0 : 0 < addVal v ϖ := by rw [hϖ1]; exact one_div_pos.mpr hp_pos
  have hpϖ : (p : ℝ) * addVal v ϖ = 1 := by rw [hϖ1, mul_one_div_cancel hp_pos.ne']
  have hϖp_ne : ϖ ^ p ≠ 0 := pow_ne_zero p hϖ
  have hϖp_val : addVal v (ϖ ^ p) = 1 := by rw [addVal_pow v hϖ p, hpϖ]
  have hϖpinv_val : addVal v (ϖ ^ p)⁻¹ = -1 := by rw [addVal_inv v hϖp_ne, hϖp_val]
  have hrescale :
      (∃ z : L, HasValGe v z 0 ∧ HasValGe v (z ^ p - ϖ ^ (p - 1) * z - c) 1) ↔
      (∃ y : L, HasValGe v y (-addVal v ϖ) ∧ HasValGe v (wp p y - (ϖ ^ p)⁻¹ * c) 0) := by
    constructor
    · rintro ⟨z, hz, herr⟩
      refine ⟨ϖ⁻¹ * z, ?_, ?_⟩
      · have h1 := hasValGe_mul v (Or.inr (addVal_inv v hϖ).ge : HasValGe v ϖ⁻¹ (-addVal v ϖ)) hz
        rwa [add_zero] at h1
      · have heq : wp p (ϖ⁻¹ * z) - (ϖ ^ p)⁻¹ * c = (ϖ ^ p)⁻¹ * (z ^ p - ϖ ^ (p - 1) * z - c) := by
          rw [wp_inv_mul_eq p hϖ z]; ring
        rw [heq]
        have h1 := hasValGe_mul v (Or.inr hϖpinv_val.ge : HasValGe v (ϖ ^ p)⁻¹ (-1)) herr
        rwa [neg_add_cancel] at h1
    · rintro ⟨y, hy, herr⟩
      refine ⟨ϖ * y, ?_, ?_⟩
      · have h1 := hasValGe_mul v (Or.inr le_rfl : HasValGe v ϖ (addVal v ϖ)) hy
        rwa [add_neg_cancel] at h1
      · have hinv : ϖ⁻¹ * (ϖ * y) = y := by rw [← mul_assoc, inv_mul_cancel₀ hϖ, one_mul]
        have heq : (ϖ * y) ^ p - ϖ ^ (p - 1) * (ϖ * y) - c =
            ϖ ^ p * (wp p y - (ϖ ^ p)⁻¹ * c) := by
          have hw := wp_inv_mul_eq p hϖ (ϖ * y)
          rw [hinv] at hw
          rw [hw, mul_sub, mul_inv_cancel_left₀ hϖp_ne, mul_inv_cancel_left₀ hϖp_ne]
        rw [heq]
        have h1 := hasValGe_mul v (Or.inr hϖp_val.ge : HasValGe v (ϖ ^ p) 1) herr
        rwa [add_zero] at h1
  rw [hrescale, approx_bounded_wp_critical_iff v p hϖ0 ((ϖ ^ p)⁻¹ * c)]
  have hc_bound : HasValGe v ((ϖ ^ p)⁻¹ * c) (-(p : ℝ) * addVal v ϖ) := by
    have h1 := hasValGe_mul v (Or.inr hϖpinv_val.ge : HasValGe v (ϖ ^ p)⁻¹ (-1)) hc
    rw [add_zero] at h1
    rwa [show -(p : ℝ) * addVal v ϖ = -1 by linarith]
  exact ⟨fun h => h.1, fun h => ⟨h, hc_bound⟩⟩

/-- **Exact Moving-$\varpi$ Critical-Shell Criterion (Refining Prop 1.3 Across the Entire Shell):**
For ANY critical-shell $\varpi \in L$ (`addVal v ϖ = 1 / p`):
`∃ z ∈ O_L, z^p - ϖ^(p-1) * z ≡ 1 (mod t O_L)` **IF AND ONLY IF** `ϖ⁻¹ ∈ wp(L) + O_L`! -/
theorem R1_critical_shell_moving_varpi_iff
    {ϖ : L} (hϖ : ϖ ≠ 0) (hϖ1 : addVal v ϖ = 1 / (p : ℝ)) :
    (∃ z : L, HasValGe v z 0 ∧ HasValGe v (z ^ p - ϖ ^ (p - 1) * z - 1) 1) ↔
    (∃ r : L, HasValGe v r 0 ∧ InWP p (ϖ⁻¹ - r)) := by
  have h1 : HasValGe v (1 : L) 0 := Or.inr (by simp [addVal_one])
  rw [R1_critical_iff_L_inWP_add_O v p hϖ hϖ1 h1]
  have hdiff : InWP p ((ϖ ^ p)⁻¹ - ϖ⁻¹) := by
    rw [← inv_pow]
    exact asEq_pow_p p ϖ⁻¹
  constructor
  · rintro ⟨r, hr, hwp⟩
    rw [mul_one] at hwp
    refine ⟨r, hr, ?_⟩
    have heq : ϖ⁻¹ - r = ((ϖ ^ p)⁻¹ - r) - ((ϖ ^ p)⁻¹ - ϖ⁻¹) := by ring
    rw [heq]; exact inWP_sub p hwp hdiff
  · rintro ⟨r, hr, hwp⟩
    refine ⟨r, hr, ?_⟩
    rw [mul_one]
    have heq : (ϖ ^ p)⁻¹ - r = (ϖ⁻¹ - r) + ((ϖ ^ p)⁻¹ - ϖ⁻¹) := by ring
    rw [heq]; exact inWP_add p hwp hdiff

/-- **FLAGSHIP COUPLED BOUNDED $R_1$ THEOREM (Survival of Wave-1 Theorem 2.1 Over $R_1$):**
Over any perfect char-$p$ rank-1 Henselian valued field `(L, v)` (`hHensel`, `hNontriv`),
for ANY `m` fixed subcritical scales `0 < v(ϖ_i) < 1/p`, ANY polynomials `g_1, ..., g_m ∈ L[X]`
(linear OR nonlinear!) and any open ball `B°(x₀, r)` mapping into `O_L` (`hdom`):
the simultaneous coupled bounded system in `R_1 = O_L / t O_L`
$$z_i^p - \varpi_i^{p-1} z_i \equiv g_i(x) - c_i \pmod{t \mathcal{O}_L} \qquad (i = 1, \dots, m)$$
has a shared witness `x ∈ B°(x₀, r)` **IF AND ONLY IF** the target tuple `(c_1, ..., c_m)` lies in
the **EXACT AFFINE $\mathbb{F}_p$-SUBSPACE** cut out by `collapsedSubspace` of the rescaled
polynomials `f_i := (ϖ_i^p)⁻¹ * g_i`! -/
theorem coupled_bounded_R1_exact_affine [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {m : ℕ} (ϖ : Fin m → L)
    (hϖ_ne : ∀ i, ϖ i ≠ 0)
    (hϖ_pos : ∀ i, 0 < addVal v (ϖ i))
    (hϖ_sub : ∀ i, addVal v (ϖ i) < 1 / (p : ℝ))
    (g : Fin m → Polynomial L) (x₀ : L) (r : ℝ) (c : Fin m → L)
    (hdom : ∀ x : L, HasValGt v (x - x₀) r → ∀ i : Fin m, HasValGe v ((g i).eval x - c i) 0) :
    let f : Fin m → Polynomial L := fun i => Polynomial.C ((ϖ i ^ p)⁻¹) * g i
    (∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m,
      ∃ z : L, HasValGe v z 0 ∧
        HasValGe v (z ^ p - ϖ i ^ (p - 1) * z - ((g i).eval x - c i)) 1) ↔
    (∀ d ∈ collapsedSubspace v p (fun i => shiftPoly (f i) x₀) r,
      ASEq p (∑ i : Fin m, zcast p (d i) * ((ϖ i ^ p)⁻¹ * (g i).eval x₀))
             (∑ i : Fin m, zcast p (d i) * ((ϖ i ^ p)⁻¹ * c i))) := by
  intro f
  let α : Fin m → L := fun i => (ϖ i ^ p)⁻¹ * c i
  have hequiv :
      (∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m,
        ∃ z : L, HasValGe v z 0 ∧
          HasValGe v (z ^ p - ϖ i ^ (p - 1) * z - ((g i).eval x - c i)) 1) ↔
      (∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m, ASEq p ((f i).eval x) (α i)) := by
    constructor
    · rintro ⟨x, hx, hsol⟩
      refine ⟨x, hx, fun i => ?_⟩
      have hwp := (R1_subcritical_iff_L_inWP v p hHensel (hϖ_ne i) (hϖ_pos i) (hϖ_sub i)
        (hdom x hx i)).mp (hsol i)
      simpa [ASEq, f, α, mul_sub] using hwp
    · rintro ⟨x, hx, hsol⟩
      refine ⟨x, hx, fun i => ?_⟩
      apply (R1_subcritical_iff_L_inWP v p hHensel (hϖ_ne i) (hϖ_pos i) (hϖ_sub i)
        (hdom x hx i)).mpr
      simpa [ASEq, f, α, mul_sub] using hsol i
  rw [hequiv]
  simpa [f, α] using exact_coupled_AS_image v p hHensel hNontriv f x₀ r α

/-- **Integral Specialization of `coupled_bounded_R1_exact_affine`:**
For ANY integral polynomials `g_1, ..., g_m ∈ O_L[X]`, ANY center `x₀ ∈ O_L`, ANY radius `r ≥ 0`,
and ANY integral targets `c_1, ..., c_m ∈ O_L`, `hdom` holds automatically! -/
theorem coupled_bounded_R1_integral_exact_affine [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {m : ℕ} (ϖ : Fin m → L)
    (hϖ_ne : ∀ i, ϖ i ≠ 0)
    (hϖ_pos : ∀ i, 0 < addVal v (ϖ i))
    (hϖ_sub : ∀ i, addVal v (ϖ i) < 1 / (p : ℝ))
    (g : Fin m → Polynomial L) (hg : ∀ i k, HasValGe v ((g i).coeff k) 0)
    (x₀ : L) (hx₀ : HasValGe v x₀ 0) (r : ℝ) (hr : 0 ≤ r)
    (c : Fin m → L) (hc : ∀ i, HasValGe v (c i) 0) :
    let f : Fin m → Polynomial L := fun i => Polynomial.C ((ϖ i ^ p)⁻¹) * g i
    (∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m,
      ∃ z : L, HasValGe v z 0 ∧
        HasValGe v (z ^ p - ϖ i ^ (p - 1) * z - ((g i).eval x - c i)) 1) ↔
    (∀ d ∈ collapsedSubspace v p (fun i => shiftPoly (f i) x₀) r,
      ASEq p (∑ i : Fin m, zcast p (d i) * ((ϖ i ^ p)⁻¹ * (g i).eval x₀))
             (∑ i : Fin m, zcast p (d i) * ((ϖ i ^ p)⁻¹ * c i))) := by
  apply coupled_bounded_R1_exact_affine v p hHensel hNontriv ϖ hϖ_ne hϖ_pos hϖ_sub g x₀ r c
  intro x hx i
  have hx_ge : HasValGe v x 0 := by
    have hdx : HasValGe v (x - x₀) 0 := hasValGe_mono v hr (hasValGe_of_hasValGt v hx)
    have hrew : x = (x - x₀) + x₀ := by ring
    rw [hrew]; exact hasValGe_add v hdx hx₀
  exact hasValGe_sub v (hasValGe_eval_of_coeff_ge_zero v (hg i) hx_ge) (hc i)

end CoupledBoundedR1

/-! ## Section 5: Higher-Degree Additive / Moore Polynomials in $R_1$ vs. $R_{\mathrm{Hahn}}$ -/

section HigherMooreR1

/-- General degree-$p^n$ monic additive (Moore) polynomial operator on `HSeries p`:
`mooreOp p n β z = z ^ (p ^ n) + ∑ k : Fin n, β k * z ^ (p ^ k)`. -/
def mooreOp (p n : ℕ) (β : Fin n → HSeries p) (z : HSeries p) : HSeries p :=
  z ^ (p ^ n) + ∑ k : Fin n, β k * z ^ (p ^ (k : ℕ))

/-- Iterated inverse Frobenius `F^{-n}` on `HSeries p`. -/
def hahnFrobInvIter (p : ℕ) [Fact p.Prime] : ℕ → HSeries p → HSeries p
  | 0, f => f
  | k + 1, f => hahnFrobInv p (hahnFrobInvIter p k f)

theorem hahnFrobInvIter_coeff (p : ℕ) [Fact p.Prime] (n : ℕ) (f : HSeries p) (q : ℚ) :
    (hahnFrobInvIter p n f).coeff q = f.coeff ((p : ℚ) ^ n * q) := by
  induction n generalizing q with
  | zero => simp [hahnFrobInvIter]
  | succ k ih =>
    rw [hahnFrobInvIter, hahnFrobInv_coeff, ih, ← mul_assoc, ← pow_succ]

theorem hahnFrobInvIter_pow (p : ℕ) [Fact p.Prime] (n : ℕ) (f : HSeries p) :
    (hahnFrobInvIter p n f) ^ (p ^ n) = f := by
  ext q
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [hahn_coeff_pow_prime_iter, hahnFrobInvIter_coeff, mul_div_cancel₀ q (pow_ne_zero n hp)]

theorem inR1_hahnFrobInvIter (p : ℕ) [Fact p.Prime] (n : ℕ) {f : HSeries p} (hf : InR1 p f) :
    InR1 p (hahnFrobInvIter p n f) := by
  induction n with
  | zero => exact hf
  | succ k ih => exact inR1_hahnFrobInv p ih

/-- **THEOREM 5A (General Degree-$p^n$ Moore Supercriticality Over $R_1$ — ALL Primes $p$, ALL $n$):**
Whenever every coefficient `β k` (`k : Fin n`) has support strictly above the critical Moore
threshold `1 - 1 / p ^ (n - k)`, the equation
$$z^{p^n} + \sum_{k=0}^{n-1} \beta_k z^{p^k} \equiv c \pmod t$$
is **UNCONDITIONALLY SOLVABLE** in $R_1$ for EVERY $c \in R_1$! -/
theorem moore_supercritical_surjective (p n : ℕ) [Fact p.Prime]
    {β : Fin n → HSeries p} {c : HSeries p}
    (hβ : ∀ k : Fin n, InR1 p (β k)) (hc : InR1 p c)
    (hsuper : ∀ k : Fin n, ∀ q ∈ (β k).support, 1 - (1 : ℚ) / (p : ℚ) ^ (n - (k : ℕ)) < q) :
    ∃ z : HSeries p, InR1 p z ∧ TruncEq (mooreOp p n β z) c := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpn_pos : (0 : ℚ) < (p : ℚ) ^ n := pow_pos hp_pos n
  have hex_eps : ∃ ε : ℚ, 0 < ε ∧
      ∀ k : Fin n, ∀ q ∈ (β k).support, 1 - (1 : ℚ) / (p : ℚ) ^ (n - (k : ℕ)) + ε ≤ q := by
    have hk_eps (k : Fin n) : ∃ εk : ℚ, 0 < εk ∧
        ∀ q ∈ (β k).support, 1 - (1 : ℚ) / (p : ℚ) ^ (n - (k : ℕ)) + εk ≤ q := by
      by_cases hempty : (β k).support = ∅
      · exact ⟨1, one_pos, fun q hq => by rw [hempty] at hq; exact hq.elim⟩
      · let S := (hβ k).2.toFinset
        have hSne : S.Nonempty := by
          obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hempty
          exact ⟨q, (hβ k).2.mem_toFinset.mpr hq⟩
        let qmin := S.min' hSne
        have hgt := hsuper k qmin ((hβ k).2.mem_toFinset.mp (Finset.min'_mem S hSne))
        refine ⟨qmin - (1 - (1 : ℚ) / (p : ℚ) ^ (n - (k : ℕ))), by linarith, fun q hq => ?_⟩
        have hle := Finset.min'_le S q ((hβ k).2.mem_toFinset.mpr hq)
        linarith
    choose εk hεk_pos hεk_le using hk_eps
    by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
    · refine ⟨Finset.univ.inf' hne εk, (Finset.lt_inf'_iff hne).mpr fun k _ => hεk_pos k, fun k q hq => ?_⟩
      have h1 := Finset.inf'_le εk (Finset.mem_univ k)
      linarith [hεk_le k q hq]
    · refine ⟨1, one_pos, fun k _ _ => (hne ⟨k, Finset.mem_univ k⟩).elim⟩
  obtain ⟨ε, hε, hβ_ge⟩ := hex_eps
  let tailOf (cur : HSeries p) : HSeries p := ∑ k : Fin n, β k * cur ^ (p ^ (k : ℕ))
  let step : ℕ → HSeries p :=
    Nat.rec (hahnFrobInvIter p n c) (fun _ cur => hahnFrobInvIter p n (truncOne (-(tailOf cur))))
  have hstep_R1 : ∀ m : ℕ, InR1 p (step m) := by
    intro m; induction m with
    | zero => exact inR1_hahnFrobInvIter p n hc
    | succ m ih =>
      exact inR1_hahnFrobInvIter p n (inR1_truncOne (inR1_neg
        (inR1_sum Finset.univ _ fun k _ => inR1_mul (hβ k) (inR1_pow ih _))))
  let lb : ℕ → ℚ := fun m => min ((1 : ℚ) / (p : ℚ) ^ n) ((m : ℚ) * (ε / (p : ℚ) ^ n))
  have hstep_lb : ∀ m : ℕ, ∀ q ∈ (step m).support, lb m ≤ q := by
    intro m; induction m with
    | zero =>
      intro q hq
      have h0 := (hstep_R1 0).1 q hq
      dsimp only [lb]; simp [h0.1]
    | succ m ih =>
      intro q hq
      change q ∈ (hahnFrobInvIter p n (truncOne (-(tailOf (step m))))).support at hq
      rw [mem_supp, hahnFrobInvIter_coeff, truncOne_coeff] at hq
      split_ifs at hq with hlt1
      · rw [HahnSeries.coeff_neg, neg_ne_zero] at hq
        dsimp only [tailOf] at hq
        rw [HahnSeries.coeff_sum] at hq
        obtain ⟨k, _, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
        rw [HahnSeries.coeff_mul] at hk_ne
        obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk_ne
        rw [Finset.mem_antidiagonal] at hx
        have h1 := hβ_ge k x.1 hx.1
        have hx2 := hx.2.1
        rw [mem_supp, hahn_coeff_pow_prime_iter] at hx2
        have h2 := ih _ (mem_supp.mpr hx2)
        have hpk_pos : (0 : ℚ) < (p : ℚ) ^ (k : ℕ) := pow_pos hp_pos (k : ℕ)
        have hx2_ge : (p : ℚ) ^ (k : ℕ) * lb m ≤ x.2 := by
          have hm := mul_le_mul_of_nonneg_left h2 hpk_pos.le
          rwa [mul_div_cancel₀ x.2 hpk_pos.ne'] at hm
        have hkn : (k : ℕ) + (n - (k : ℕ)) = n := Nat.add_sub_cancel' (le_of_lt k.isLt)
        have hdiv_pow : (p : ℚ) ^ (k : ℕ) / (p : ℚ) ^ n = 1 / (p : ℚ) ^ (n - (k : ℕ)) := by
          rw [div_eq_div_iff hpn_pos.ne' (pow_pos hp_pos _).ne', one_mul, ← pow_add, hkn]
        have hsum_eq : (p : ℚ) ^ n * q = x.1 + x.2 := hx.2.2.symm
        rcases le_total ((1 : ℚ) / (p : ℚ) ^ n) ((m : ℚ) * (ε / (p : ℚ) ^ n)) with hle | hle
        · rw [show lb m = 1 / (p : ℚ) ^ n from min_eq_left hle] at hx2_ge
          rw [mul_one_div, hdiv_pow] at hx2_ge
          linarith
        · rw [show lb m = (m : ℚ) * (ε / (p : ℚ) ^ n) from min_eq_right hle] at hx2_ge
          have hme_le1 : (m : ℚ) * ε ≤ 1 := by
            have hm := mul_le_mul_of_nonneg_right hle hpn_pos.le
            have hL : (1 : ℚ) / (p : ℚ) ^ n * (p : ℚ) ^ n = 1 := div_mul_cancel₀ 1 hpn_pos.ne'
            have hR : (m : ℚ) * (ε / (p : ℚ) ^ n) * (p : ℚ) ^ n = (m : ℚ) * ε := by
              rw [mul_assoc, div_mul_cancel₀ ε hpn_pos.ne']
            linarith
          have hpnk_ge1 : 1 ≤ n - (k : ℕ) := by omega
          have hpnk_gt1 : (1 : ℚ) < (p : ℚ) ^ (n - (k : ℕ)) := one_lt_pow₀ hp_gt1 (by omega)
          have hfrac_lt1 : (1 : ℚ) / (p : ℚ) ^ (n - (k : ℕ)) < 1 :=
            (div_lt_one (pow_pos hp_pos _)).mpr hpnk_gt1
          have hterm2 : (p : ℚ) ^ (k : ℕ) * ((m : ℚ) * (ε / (p : ℚ) ^ n)) =
              ((m : ℚ) * ε) * ((1 : ℚ) / (p : ℚ) ^ (n - (k : ℕ))) := by
            have : (p : ℚ) ^ (k : ℕ) * ((m : ℚ) * (ε / (p : ℚ) ^ n)) =
                ((m : ℚ) * ε) * ((p : ℚ) ^ (k : ℕ) / (p : ℚ) ^ n) := by ring
            rw [this, hdiv_pow]
          have hgoal : (p : ℚ) ^ n * lb (m + 1) ≤ (p : ℚ) ^ n * q := by
            have hmin : (p : ℚ) ^ n * lb (m + 1) ≤
                (p : ℚ) ^ n * (((m + 1 : ℕ) : ℚ) * (ε / (p : ℚ) ^ n)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hpn_pos.le
            have hsimp : (p : ℚ) ^ n * (((m + 1 : ℕ) : ℚ) * (ε / (p : ℚ) ^ n)) =
                (m : ℚ) * ε + ε := by
              push_cast
              have : (p : ℚ) ^ n * (((m : ℚ) + 1) * (ε / (p : ℚ) ^ n)) =
                  ((m : ℚ) + 1) * ((p : ℚ) ^ n * (ε / (p : ℚ) ^ n)) := by ring
              rw [this, mul_div_cancel₀ ε hpn_pos.ne']; ring
            have hnonneg : 0 ≤ (1 - (1 : ℚ) / (p : ℚ) ^ (n - (k : ℕ))) * (1 - (m : ℚ) * ε) :=
              mul_nonneg (by linarith) (by linarith)
            rw [hterm2] at hx2_ge
            linarith
          exact le_of_mul_le_mul_left hgoal hpn_pos
      · exact (hq rfl).elim
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℚ) / ε)
  have hN_lb : lb N = (1 : ℚ) / (p : ℚ) ^ n := by
    dsimp only [lb]
    apply min_eq_left
    have h1 : (1 : ℚ) < (N : ℚ) * ε := (div_lt_iff₀ hε).mp hN
    have h2 : (N : ℚ) * (ε / (p : ℚ) ^ n) = ((N : ℚ) * ε) / (p : ℚ) ^ n := by ring
    rw [h2]
    exact div_le_div_of_nonneg_right h1.le hpn_pos.le
  have htail0 : TruncEq (tailOf (step N)) 0 := by
    intro q hq
    rw [HahnSeries.coeff_zero]
    dsimp only [tailOf]
    rw [HahnSeries.coeff_sum]
    apply Finset.sum_eq_zero
    intro k _
    by_contra hne
    rw [HahnSeries.coeff_mul] at hne
    obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finset.mem_antidiagonal] at hx
    have h1 := hβ_ge k x.1 hx.1
    have hx2 := hx.2.1
    rw [mem_supp, hahn_coeff_pow_prime_iter] at hx2
    have h2 := hstep_lb N _ (mem_supp.mpr hx2)
    rw [hN_lb] at h2
    have hpk_pos : (0 : ℚ) < (p : ℚ) ^ (k : ℕ) := pow_pos hp_pos (k : ℕ)
    have hkn : (k : ℕ) + (n - (k : ℕ)) = n := Nat.add_sub_cancel' (le_of_lt k.isLt)
    have hdiv_pow : (p : ℚ) ^ (k : ℕ) / (p : ℚ) ^ n = 1 / (p : ℚ) ^ (n - (k : ℕ)) := by
      rw [div_eq_div_iff hpn_pos.ne' (pow_pos hp_pos _).ne', one_mul, ← pow_add, hkn]
    have hx2_ge : (1 : ℚ) / (p : ℚ) ^ (n - (k : ℕ)) ≤ x.2 := by
      have hm := mul_le_mul_of_nonneg_left h2 hpk_pos.le
      rw [mul_div_cancel₀ x.2 hpk_pos.ne', mul_one_div, hdiv_pow] at hm
      exact hm
    linarith [hx.2.2]
  let z : HSeries p := ∑ m ∈ Finset.range (N + 1), step m
  refine ⟨z, inR1_sum _ _ fun m _ => hstep_R1 m, ?_⟩
  have hzp_iter (j : ℕ) : z ^ (p ^ j) = ∑ m ∈ Finset.range (N + 1), (step m) ^ (p ^ j) := by
    dsimp only [z]; rw [sum_pow_char_pow]
  have htail_sum : tailOf z = ∑ m ∈ Finset.range (N + 1), tailOf (step m) := by
    dsimp only [tailOf]
    simp_rw [hzp_iter, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hstep0 : (step 0) ^ (p ^ n) = c := hahnFrobInvIter_pow p n c
  have hstep_succ (m : ℕ) : (step (m + 1)) ^ (p ^ n) = truncOne (-(tailOf (step m))) :=
    hahnFrobInvIter_pow p n _
  intro q hq
  unfold mooreOp
  change (z ^ (p ^ n) + tailOf z).coeff q = c.coeff q
  rw [HahnSeries.coeff_add, hzp_iter n, htail_sum, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
  rw [Finset.sum_range_succ', hstep0, Finset.sum_range_succ]
  have hmid : ∑ m ∈ Finset.range N, ((step (m + 1)) ^ (p ^ n)).coeff q =
      ∑ m ∈ Finset.range N, -(tailOf (step m)).coeff q := by
    apply Finset.sum_congr rfl; intro m _
    rw [hstep_succ m, truncOne_coeff, ite_eq_left hq, HahnSeries.coeff_neg]
  have hlast : (tailOf (step N)).coeff q = 0 := by simpa using htail0 q hq
  rw [hmid, Finset.sum_neg_distrib, hlast, add_zero]
  ring

/-- **THEOREM 5B (Degree-$p^n$ Pure Critical Separation Between $R_1$ and $R_{\mathrm{Hahn}}$):**
For EVERY prime `p` and EVERY `n ≥ 1`, the pure degree-$p^n$ critical equation
$$z^{p^n} - t^{1 - 1/p^n} z \equiv 1 \pmod t$$
has **NO** solution in $R_1$, yet **ALWAYS** has a well-ordered solution in $R_{\mathrm{Hahn}}$! -/
theorem moore_pure_critical_separation (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    let β : Fin n → HSeries p := fun k =>
      if (k : ℕ) = 0 then HahnSeries.single (1 - (1 : ℚ) / (p : ℚ) ^ n) (-1) else 0
    (¬ ∃ z : HSeries p, InR1 p z ∧ TruncEq (mooreOp p n β z) 1) ∧
    (∃ z : HSeries p, InRHahn p z ∧ TruncEq (mooreOp p n β z) 1) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpn_gt1 : (1 : ℚ) < (p : ℚ) ^ n := one_lt_pow₀ hp_gt1 (by omega)
  have hpn_pos : (0 : ℚ) < (p : ℚ) ^ n := by linarith
  intro β
  have hmoore_eq (z : HSeries p) :
      mooreOp p n β z = z ^ (p ^ n) - tQ p (1 - (1 : ℚ) / (p : ℚ) ^ n) * z := by
    unfold mooreOp
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
    · dsimp only [β]
      simp only [↓reduceIte, pow_zero, pow_one]
      have hneg : HahnSeries.single (1 - (1 : ℚ) / (p : ℚ) ^ n) (-1 : ZMod p) =
          -tQ p (1 - (1 : ℚ) / (p : ℚ) ^ n) := by
        ext x; rw [HahnSeries.coeff_neg, HahnSeries.coeff_single, HahnSeries.coeff_single]
        split_ifs <;> simp
      rw [hneg, neg_mul]; ring
    · intro k _ hne
      have hk0 : (k : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
      dsimp only [β]; simp [hk0]
    · intro hnot; exact absurd h0 hnot
  constructor
  · rintro ⟨z, hz, hsol⟩
    let B : ℚ := 1 / (p : ℚ) ^ n
    have hex_K : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → z.coeff (B - 1 / (p : ℚ) ^ (n * (k + 1))) = 0 := by
      let S_lt := hz.2.toFinset.filter (fun q => q < B)
      by_cases hSne : S_lt.Nonempty
      · let qmax := S_lt.max' hSne
        have hgap : 0 < B - qmax := by linarith [(Finset.mem_filter.mp (Finset.max'_mem S_lt hSne)).2]
        obtain ⟨K, hK⟩ := exists_nat_gt (1 / (B - qmax))
        refine ⟨K, fun k hk => ?_⟩
        by_contra hne
        have hmem : B - 1 / (p : ℚ) ^ (n * (k + 1)) ∈ S_lt :=
          Finset.mem_filter.mpr ⟨hz.2.mem_toFinset.mpr (mem_supp.mpr hne), by
            have : (0 : ℚ) < 1 / (p : ℚ) ^ (n * (k + 1)) := one_div_pos.mpr (pow_pos hp_pos _)
            linarith⟩
        have hle := Finset.le_max' S_lt _ hmem
        have hnat : K ≤ p ^ (n * (k + 1)) := by
          have h1 : K ≤ n * (k + 1) := by nlinarith
          exact le_trans h1 (le_trans (Nat.lt_two_pow_self (n := n * (k + 1))).le
            (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _))
        have h1 : 1 / (B - qmax) < (p : ℚ) ^ (n * (k + 1)) := lt_of_lt_of_le hK (by exact_mod_cast hnat)
        have h2 : 1 / (p : ℚ) ^ (n * (k + 1)) < B - qmax := by
          rw [div_lt_iff₀ (pow_pos hp_pos _)]
          have := (div_lt_iff₀ hgap).mp h1; linarith
        linarith
      · refine ⟨0, fun k _ => ?_⟩
        by_contra hne
        exact hSne ⟨_, Finset.mem_filter.mpr ⟨hz.2.mem_toFinset.mpr (mem_supp.mpr hne), by
          have : (0 : ℚ) < 1 / (p : ℚ) ^ (n * (k + 1)) := one_div_pos.mpr (pow_pos hp_pos _)
          linarith⟩⟩
    obtain ⟨K, hK⟩ := hex_K
    let y : ℕ → ZMod p := fun k => z.coeff (B - 1 / (p : ℚ) ^ (n * k))
    have hy0 : y 0 = 0 := by
      dsimp only [y, B]; simp only [mul_zero, pow_zero, div_one]
      by_contra hne
      have hnn := (hz.1 _ (mem_supp.mpr hne)).1
      have hBlt1 : (1 : ℚ) / (p : ℚ) ^ n < 1 := (div_lt_one hpn_pos).mpr hpn_gt1
      linarith
    have hcoeff (k : ℕ) : (mooreOp p n β z).coeff (1 - 1 / (p : ℚ) ^ (n * k)) = y (k + 1) - y k := by
      rw [hmoore_eq, HahnSeries.coeff_sub, hahn_coeff_pow_prime_iter, HahnSeries.coeff_single_mul, one_mul]
      have hdiv : (1 - 1 / (p : ℚ) ^ (n * k)) / (p : ℚ) ^ n = B - 1 / (p : ℚ) ^ (n * (k + 1)) := by
        dsimp only [B]
        rw [sub_div, div_div, ← pow_add, show n * k + n = n * (k + 1) by ring]
      have hsub : 1 - 1 / (p : ℚ) ^ (n * k) - (1 - 1 / (p : ℚ) ^ n) = B - 1 / (p : ℚ) ^ (n * k) := by
        dsimp only [B]; ring
      rw [hdiv, hsub]
    have hsum_lhs : ∑ k ∈ Finset.range (K + 1), (mooreOp p n β z).coeff (1 - 1 / (p : ℚ) ^ (n * k)) = 0 := by
      simp_rw [hcoeff]
      have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, (y (k + 1) - y k) = y m - y 0 := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      rw [htel (K + 1), hy0]; dsimp only [y]; rw [hK K le_rfl, sub_self]
    have hsum_rhs : ∑ k ∈ Finset.range (K + 1), (mooreOp p n β z).coeff (1 - 1 / (p : ℚ) ^ (n * k)) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp only [mul_zero, pow_zero, div_one, sub_self]
        rw [hsol 0 zero_lt_one]
        change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff 0 = 1; simp
      · intro k _ hk0
        have hlt1 : 1 - 1 / (p : ℚ) ^ (n * k) < 1 := by
          have : (0 : ℚ) < 1 / (p : ℚ) ^ (n * k) := one_div_pos.mpr (pow_pos hp_pos _)
          linarith
        rw [hsol _ hlt1]
        change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff _ = 0
        rw [HahnSeries.coeff_single, ite_eq_right]
        have hgt1 : (1 : ℚ) < (p : ℚ) ^ (n * k) := one_lt_pow₀ hp_gt1 (mul_ne_zero (by omega) hk0)
        have : (1 : ℚ) / (p : ℚ) ^ (n * k) < 1 := (div_lt_one (pow_pos hp_pos _)).mpr hgt1
        linarith
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos K)) hnot
    exact one_ne_zero (hsum_rhs.symm.trans hsum_lhs)
  · let γ : ℕ → ℚ := fun m => 1 / (p : ℚ) ^ n - 1 / (p : ℚ) ^ (n * (m + 1))
    have hγ_strict : StrictMono γ := by
      intro m₁ m₂ hm; dsimp only [γ]
      have hpow : (p : ℚ) ^ (n * (m₁ + 1)) < (p : ℚ) ^ (n * (m₂ + 1)) :=
        pow_lt_pow_right₀ hp_gt1 (by nlinarith)
      have hdiv : 1 / (p : ℚ) ^ (n * (m₂ + 1)) < 1 / (p : ℚ) ^ (n * (m₁ + 1)) :=
        div_lt_div_of_pos_left one_pos (pow_pos hp_pos _) hpow
      linarith
    have hγ_good (m : ℕ) : 0 ≤ γ m ∧ IsZInvP p (γ m) := by
      refine ⟨?_, isZInvP_sub (isZInvP_div_pow_p (isZInvP_one p) n)
        (isZInvP_div_pow_p (isZInvP_one p) (n * (m + 1)))⟩
      dsimp only [γ]
      have hle : (p : ℚ) ^ n ≤ (p : ℚ) ^ (n * (m + 1)) :=
        pow_le_pow_right₀ hp_gt1.le (by nlinarith)
      have hdiv : 1 / (p : ℚ) ^ (n * (m + 1)) ≤ 1 / (p : ℚ) ^ n :=
        div_le_div_of_nonneg_left zero_le_one hpn_pos hle
      linarith
    classical
    let b : ℚ → ZMod p := fun x => if ∃ m : ℕ, γ m = x then 1 else 0
    have hb_pwo : {x : ℚ | b x ≠ 0}.IsPWO := by
      apply (isPWO_range_strictMono γ hγ_strict).mono
      intro x hx; change b x ≠ 0 at hx; dsimp only [b] at hx
      split_ifs at hx with hex
      · exact hex
      · exact (hx rfl).elim
    let z : HSeries p := HahnSeries.mk b hb_pwo
    have hz_in : InRHahn p z := by
      intro x hx; rw [mem_supp] at hx; change b x ≠ 0 at hx; dsimp only [b] at hx
      split_ifs at hx with hex
      · obtain ⟨m, rfl⟩ := hex; exact hγ_good m
      · exact (hx rfl).elim
    refine ⟨z, hz_in, fun x _ => ?_⟩
    rw [hmoore_eq, HahnSeries.coeff_sub, hahn_coeff_pow_prime_iter, HahnSeries.coeff_single_mul, one_mul]
    change b (x / (p : ℚ) ^ n) - b (x - (1 - 1 / (p : ℚ) ^ n)) =
      (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff x
    rw [HahnSeries.coeff_single]
    by_cases hx0 : x = 0
    · rw [hx0, ite_eq_left rfl, zero_div]
      have hex1 : ∃ m : ℕ, γ m = 0 := ⟨0, by dsimp only [γ]; simp⟩
      have hnex2 : ¬ ∃ m : ℕ, γ m = 0 - (1 - 1 / (p : ℚ) ^ n) := by
        rintro ⟨m, hm⟩
        have hnn := (hγ_good m).1
        have hlt1 : (1 : ℚ) / (p : ℚ) ^ n < 1 := (div_lt_one hpn_pos).mpr hpn_gt1
        linarith
      dsimp only [b]; rw [ite_eq_left hex1, ite_eq_right hnex2, sub_zero]
    · rw [ite_eq_right hx0]
      have hiff : (∃ m : ℕ, γ m = x / (p : ℚ) ^ n) ↔ (∃ m : ℕ, γ m = x - (1 - 1 / (p : ℚ) ^ n)) := by
        constructor
        · rintro ⟨m, hm⟩
          cases m with
          | zero =>
            have hγ0 : γ 0 = 0 := by dsimp only [γ]; simp
            rw [hγ0] at hm
            exact (hx0 (by
              have := congrArg (· * (p : ℚ) ^ n) hm.symm
              simpa [div_mul_cancel₀ _ hpn_pos.ne'] using this)).elim
          | succ m =>
            refine ⟨m, ?_⟩
            have hx_eq : x = (p : ℚ) ^ n * γ (m + 1) := by
              rw [hm, mul_div_cancel₀ x hpn_pos.ne']
            rw [hx_eq]; dsimp only [γ]
            rw [mul_sub, mul_one_div_cancel hpn_pos.ne']
            have hpow : (p : ℚ) ^ n * (1 / (p : ℚ) ^ (n * (m + 1 + 1))) = 1 / (p : ℚ) ^ (n * (m + 1)) := by
              rw [show n * (m + 1 + 1) = n + n * (m + 1) by ring, pow_add, mul_one_div,
                div_mul_eq_div_div, div_self hpn_pos.ne']
            rw [hpow]; ring
        · rintro ⟨m, hm⟩
          refine ⟨m + 1, ?_⟩
          have hx_eq : x = (1 - 1 / (p : ℚ) ^ n) + γ m := by linarith
          rw [hx_eq]; dsimp only [γ]
          have h1 : 1 - 1 / (p : ℚ) ^ n + (1 / (p : ℚ) ^ n - 1 / (p : ℚ) ^ (n * (m + 1))) =
              1 - 1 / (p : ℚ) ^ (n * (m + 1)) := by ring
          rw [h1, sub_div, div_div, ← pow_add, show n * (m + 1) + n = n * (m + 1 + 1) by ring]
      dsimp only [b]
      by_cases hex : ∃ m : ℕ, γ m = x / (p : ℚ) ^ n
      · rw [ite_eq_left hex, ite_eq_left (hiff.mp hex), sub_self]
      · rw [ite_eq_right hex, ite_eq_right (mt hiff.mpr hex), sub_self]

/-! ### Double-Critical Degree-4 Irreducible Moore Equation $z^4 + t^{1/2} z^2 + t^{3/4} z \equiv c \pmod t$ over $\mathbb{F}_2$ -/

/-- Double-critical degree-4 Moore operator over $\mathbb{F}_2$ (characteristic polynomial
$X^2 + X + 1$ irreducible over $\mathbb{F}_2$, splitting over $\mathbb{F}_4$). -/
private theorem zmod2_add_self : ∀ a : ZMod 2, a + a = 0 := by decide
private theorem zmod2_eq_iff : ∀ a b : ZMod 2, a = b ↔ a + b = 0 := by decide
private theorem zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by decide
private theorem zmod2_cancel5 : ∀ a b d e f : ZMod 2,
    (a + b) + ((d + e + a) + (f + d + e)) = f + b := by decide
private theorem zmod2_rec3 : ∀ a b c0 c1 c2 : ZMod 2,
    let y2 := b + a + c0
    let y3 := y2 + b + c1
    let y4 := y3 + y2 + c2
    y3 = a + (c0 + c1) ∧ y4 = b + (c1 + c2) := by decide
private theorem zmod2_cancel3 : ∀ a b d : ZMod 2, a + b + d + a + b = d := by decide

def moore4Op (z : HSeries 2) : HSeries 2 :=
  z ^ 4 + tQ 2 (1 / 2) * z ^ 2 + tQ 2 (3 / 4) * z

private theorem moore4Op_sum {ι : Type*} (s : Finset ι) (g : ι → HSeries 2) :
    moore4Op (∑ i ∈ s, g i) = ∑ i ∈ s, moore4Op (g i) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have _ : CharP (HSeries 2) 2 := hSeries_charP 2
  unfold moore4Op
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, sum_pow_char_pow, sum_pow_char,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

/-- The 3-periodic $\mathbb{F}_4$-ray sum `S_r(δ0, c) = ∑_{k ≡ r (mod 3)} c_{1 - δ0 / 2^k}`
on a primitive ray `δ0 ∈ (1/2, 1]`. -/
def moore4RaySum (r : Fin 3) (δ0 : ℚ) (c : HSeries 2) : ZMod 2 := by
  classical
  exact if hfin : c.support.Finite then
    ∑ q ∈ hfin.toFinset,
      if h : ∃ k : ℕ, q = 1 - δ0 / (2 : ℚ) ^ k then
        if Nat.find h % 3 = (r : ℕ) then c.coeff q else 0
      else 0
  else 0

theorem moore4RaySum_eq_sum_range (r : Fin 3) {δ0 : ℚ} (hδ0 : 0 < δ0)
    {c : HSeries 2} (hc : c.support.Finite) (M : ℕ)
    (hM : ∀ k : ℕ, 3 * M ≤ k → c.coeff (1 - δ0 / (2 : ℚ) ^ k) = 0) :
    moore4RaySum r δ0 c = ∑ m ∈ Finset.range M, c.coeff (1 - δ0 / (2 : ℚ) ^ (3 * m + (r : ℕ))) := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hdef : moore4RaySum r δ0 c =
      ∑ q ∈ hc.toFinset,
        if h : ∃ k : ℕ, q = 1 - δ0 / (2 : ℚ) ^ k then
          if Nat.find h % 3 = (r : ℕ) then c.coeff q else 0
        else 0 := by
    unfold moore4RaySum; simp only [hc, ↓reduceDIte]
  rw [hdef]
  let filtQ := hc.toFinset.filter (fun q => ∃ m : ℕ, q = 1 - δ0 / (2 : ℚ) ^ (3 * m + (r : ℕ)))
  have hQsub : (∑ q ∈ hc.toFinset,
        if h : ∃ k : ℕ, q = 1 - δ0 / (2 : ℚ) ^ k then
          if Nat.find h % 3 = (r : ℕ) then c.coeff q else 0
        else 0) =
      ∑ q ∈ filtQ, c.coeff q := by
    have hsubQ : filtQ ⊆ hc.toFinset := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsubQ]
    · apply Finset.sum_congr rfl; intro q hq
      obtain ⟨_, m, rfl⟩ := Finset.mem_filter.mp hq
      have hex : ∃ k : ℕ, 1 - δ0 / (2 : ℚ) ^ (3 * m + (r : ℕ)) = 1 - δ0 / (2 : ℚ) ^ k := ⟨3 * m + (r : ℕ), rfl⟩
      have hfind : Nat.find hex = 3 * m + (r : ℕ) := by
        have hsp := Nat.find_spec hex
        have : ((2 : ℕ) : ℚ) = 2 := by norm_num
        exact ray_step_unique 2 (E := 1) hδ0 (by rw [this]; exact hsp.symm)
      have hmod : (3 * m + (r : ℕ)) % 3 = (r : ℕ) := by omega
      simp only [hex, ↓reduceDIte, hfind, hmod, ↓reduceIte]
    · intro q hq hnot
      split_ifs with hex hmod
      · exfalso; apply hnot
        refine Finset.mem_filter.mpr ⟨hq, Nat.find hex / 3, ?_⟩
        have hdiv : 3 * (Nat.find hex / 3) + (r : ℕ) = Nat.find hex := by omega
        rw [hdiv]; exact Nat.find_spec hex
      · rfl
      · rfl
  rw [hQsub]
  symm
  let filtM := (Finset.range M).filter (fun m => 1 - δ0 / (2 : ℚ) ^ (3 * m + (r : ℕ)) ∈ hc.toFinset)
  have hMsub : ∑ m ∈ Finset.range M, c.coeff (1 - δ0 / (2 : ℚ) ^ (3 * m + (r : ℕ))) =
      ∑ m ∈ filtM, c.coeff (1 - δ0 / (2 : ℚ) ^ (3 * m + (r : ℕ))) := by
    symm; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hm hnot
    simp only [Finset.mem_filter, hm, true_and, Set.Finite.mem_toFinset, mem_supp, not_not] at hnot
    exact hnot
  rw [hMsub]
  apply Finset.sum_bij (fun m _ => 1 - δ0 / (2 : ℚ) ^ (3 * m + (r : ℕ)))
  · intro m hm; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).2, ⟨m, rfl⟩⟩
  · intro m₁ _ m₂ _ heq
    have : 3 * m₁ + (r : ℕ) = 3 * m₂ + (r : ℕ) :=
      ray_step_unique 2 (E := 1) hδ0 (by norm_num at heq ⊢; exact heq)
    omega
  · intro q hq
    obtain ⟨hq_mem, m, rfl⟩ := Finset.mem_filter.mp hq
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hq_mem⟩, rfl⟩
    by_contra hge
    have h0 := hM (3 * m + (r : ℕ)) (by omega)
    exact (mem_supp.mp (hc.mem_toFinset.mp hq_mem)) h0
  · intro _ _; rfl

/-- **THEOREM 5C (Exact $\mathbb{F}_4$-Ray Invariant Classification for Irreducible Double-Critical Moore):**
For EVERY `c ∈ R_1` over $\mathbb{F}_2$:
`∃ z ∈ R_1, z^4 + t^{1/2} z^2 + t^{3/4} z ≡ c (mod t)` **IF AND ONLY IF**
on EVERY primitive ray `δ0 ∈ (1/2, 1]`, the three 3-periodic ray sums agree:
`moore4RaySum 0 δ0 (truncOne c) = moore4RaySum 1 δ0 (truncOne c) ∧ moore4RaySum 1 δ0 (truncOne c) = moore4RaySum 2 δ0 (truncOne c)`! -/
theorem moore4_double_critical_iff {c : HSeries 2} (hc : InR1 2 c) :
    (∃ z : HSeries 2, InR1 2 z ∧ TruncEq (moore4Op z) c) ↔
    (∀ δ0 : ℚ, (1 : ℚ) / 2 < δ0 → δ0 ≤ 1 →
      moore4RaySum 0 δ0 (truncOne c) = moore4RaySum 1 δ0 (truncOne c) ∧
      moore4RaySum 1 δ0 (truncOne c) = moore4RaySum 2 δ0 (truncOne c)) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have _ : CharP (HSeries 2) 2 := hSeries_charP 2
  have hz2_add_self := zmod2_add_self
  have hz2_eq_iff := zmod2_eq_iff
  constructor
  · rintro ⟨z, hz, hsol⟩ δ0 hlo _hhi
    have hδ0_pos : 0 < δ0 := by linarith
    have hex_M : ∃ M : ℕ, (∀ k : ℕ, 3 * M ≤ k → z.coeff (1 / 4 - δ0 / (2 : ℚ) ^ k) = 0) ∧
        (∀ k : ℕ, 3 * M ≤ k → (truncOne c).coeff (1 - δ0 / (2 : ℚ) ^ k) = 0) := by
      let Sz := hz.2.toFinset.filter (fun q => q < (1 : ℚ) / 4)
      let Sc := (inR1_truncOne hc).2.toFinset.filter (fun q => q < 1)
      obtain ⟨Mz, hMz⟩ : ∃ Mz : ℕ, ∀ k : ℕ, Mz ≤ k → z.coeff (1 / 4 - δ0 / (2 : ℚ) ^ k) = 0 := by
        by_cases hne : Sz.Nonempty
        · let qm := Sz.max' hne
          have hgap : 0 < 1 / 4 - qm := by linarith [(Finset.mem_filter.mp (Finset.max'_mem Sz hne)).2]
          obtain ⟨K, hK⟩ := exists_nat_gt (δ0 / (1 / 4 - qm))
          refine ⟨K, fun k hk => ?_⟩
          by_contra hne'
          have hmem : 1 / 4 - δ0 / (2 : ℚ) ^ k ∈ Sz :=
            Finset.mem_filter.mpr ⟨hz.2.mem_toFinset.mpr (mem_supp.mpr hne'), by
              have : (0 : ℚ) < δ0 / (2 : ℚ) ^ k := div_pos hδ0_pos (by positivity)
              linarith⟩
          have hle := Finset.le_max' Sz _ hmem
          have hnat : K ≤ 2 ^ k := le_trans hk (Nat.lt_two_pow_self (n := k)).le
          have h1 : δ0 / (1 / 4 - qm) < (2 : ℚ) ^ k := lt_of_lt_of_le hK (by exact_mod_cast hnat)
          have h2 : δ0 / (2 : ℚ) ^ k < 1 / 4 - qm := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hgap).mp h1; linarith
          linarith
        · exact ⟨0, fun k _ => by
            by_contra hne'
            exact hne ⟨_, Finset.mem_filter.mpr ⟨hz.2.mem_toFinset.mpr (mem_supp.mpr hne'), by
              have : (0 : ℚ) < δ0 / (2 : ℚ) ^ k := div_pos hδ0_pos (by positivity); linarith⟩⟩⟩
      obtain ⟨Mc, hMc⟩ : ∃ Mc : ℕ, ∀ k : ℕ, Mc ≤ k → (truncOne c).coeff (1 - δ0 / (2 : ℚ) ^ k) = 0 := by
        by_cases hne : Sc.Nonempty
        · let qm := Sc.max' hne
          have hgap : 0 < 1 - qm := by linarith [(Finset.mem_filter.mp (Finset.max'_mem Sc hne)).2]
          obtain ⟨K, hK⟩ := exists_nat_gt (δ0 / (1 - qm))
          refine ⟨K, fun k hk => ?_⟩
          by_contra hne'
          have hmem : 1 - δ0 / (2 : ℚ) ^ k ∈ Sc :=
            Finset.mem_filter.mpr ⟨(inR1_truncOne hc).2.mem_toFinset.mpr (mem_supp.mpr hne'), by
              have : (0 : ℚ) < δ0 / (2 : ℚ) ^ k := div_pos hδ0_pos (by positivity); linarith⟩
          have hle := Finset.le_max' Sc _ hmem
          have hnat : K ≤ 2 ^ k := le_trans hk (Nat.lt_two_pow_self (n := k)).le
          have h1 : δ0 / (1 - qm) < (2 : ℚ) ^ k := lt_of_lt_of_le hK (by exact_mod_cast hnat)
          have h2 : δ0 / (2 : ℚ) ^ k < 1 - qm := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hgap).mp h1; linarith
          linarith
        · exact ⟨0, fun k _ => by
            by_contra hne'
            exact hne ⟨_, Finset.mem_filter.mpr ⟨(inR1_truncOne hc).2.mem_toFinset.mpr (mem_supp.mpr hne'), by
              have : (0 : ℚ) < δ0 / (2 : ℚ) ^ k := div_pos hδ0_pos (by positivity); linarith⟩⟩⟩
      refine ⟨max Mz Mc + 1, fun k hk => hMz k (by omega), fun k hk => hMc k (by omega)⟩
    obtain ⟨M, hMz, hMc⟩ := hex_M
    let y : ℕ → ZMod 2 := fun k => z.coeff (1 / 4 - δ0 / (2 : ℚ) ^ k)
    have hy0 : y 0 = 0 := by
      dsimp only [y]; rw [pow_zero, div_one]
      by_contra hne; linarith [(hz.1 _ (mem_supp.mpr hne)).1]
    have hy1 : y 1 = 0 := by
      dsimp only [y]; rw [pow_one]
      by_contra hne; linarith [(hz.1 _ (mem_supp.mpr hne)).1]
    have hck (k : ℕ) : (truncOne c).coeff (1 - δ0 / (2 : ℚ) ^ k) = y (k + 2) + y (k + 1) + y k := by
      have hlt1 : 1 - δ0 / (2 : ℚ) ^ k < 1 := by
        have : (0 : ℚ) < δ0 / (2 : ℚ) ^ k := div_pos hδ0_pos (by positivity); linarith
      rw [truncOne_coeff, ite_eq_left hlt1, ← hsol _ hlt1]
      unfold moore4Op
      rw [HahnSeries.coeff_add, HahnSeries.coeff_add,
        show (4 : ℕ) = 2 ^ 2 by norm_num, hahn_coeff_pow_prime_iter,
        HahnSeries.coeff_single_mul, one_mul, hahn_coeff_pow_prime,
        HahnSeries.coeff_single_mul, one_mul]
      have h1 : (1 - δ0 / (2 : ℚ) ^ k) / ((2 : ℕ) : ℚ) ^ 2 = 1 / 4 - δ0 / (2 : ℚ) ^ (k + 2) := by
        norm_num; rw [pow_add]; ring
      have h2 : (1 - δ0 / (2 : ℚ) ^ k - 1 / 2) / ((2 : ℕ) : ℚ) = 1 / 4 - δ0 / (2 : ℚ) ^ (k + 1) := by
        norm_num; rw [pow_succ]; ring
      have h3 : 1 - δ0 / (2 : ℚ) ^ k - 3 / 4 = 1 / 4 - δ0 / (2 : ℚ) ^ k := by ring
      rw [h1, h2, h3]
    rw [moore4RaySum_eq_sum_range 0 hδ0_pos (inR1_truncOne hc).2 M hMc,
        moore4RaySum_eq_sum_range 1 hδ0_pos (inR1_truncOne hc).2 M hMc,
        moore4RaySum_eq_sum_range 2 hδ0_pos (inR1_truncOne hc).2 M hMc]
    have htel (r : ℕ) : ∀ m : ℕ,
        ∑ j ∈ Finset.range m, ((truncOne c).coeff (1 - δ0 / (2 : ℚ) ^ (3 * j + r)) +
          (truncOne c).coeff (1 - δ0 / (2 : ℚ) ^ (3 * j + (r + 1)))) =
        y (3 * m + r) + y r := by
      intro m; induction m with
      | zero => simp [hz2_add_self]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, hck (3 * m + r), hck (3 * m + (r + 1))]
        have h1 : 3 * m + (r + 1) + 2 = 3 * (m + 1) + r := by omega
        have h2 : 3 * m + (r + 1) + 1 = 3 * m + r + 2 := by omega
        have h3 : 3 * m + (r + 1) = 3 * m + r + 1 := by omega
        rw [h1, h2, h3]
        have hcancel := zmod2_cancel5
        exact hcancel _ _ _ _ _
    constructor
    · rw [hz2_eq_iff, ← Finset.sum_add_distrib]
      have h01 := htel 0 M
      simp only [Fin.val_zero, Fin.val_one]
      rw [h01, hy0, add_zero, add_zero]; exact hMz (3 * M) le_rfl
    · rw [hz2_eq_iff, ← Finset.sum_add_distrib]
      have h12 := htel 1 M
      simp only [Fin.val_one, Fin.val_two]
      rw [h12, hy1, add_zero]; exact hMz (3 * M + 1) (by omega)
  · intro hrays
    classical
    let tc := truncOne c
    have htc : InR1 2 tc := inR1_truncOne hc
    let S := htc.2.toFinset
    have hB_pos : (0 : ℚ) < 1 / 2 := by norm_num
    have hray_of (q : ℚ) (hq : q ∈ S) :
        ∃ δ0 : ℚ, (1 : ℚ) / 2 < δ0 ∧ δ0 ≤ 1 ∧ ∃ k : ℕ, q = 1 - δ0 / (2 : ℚ) ^ k := by
      have hmem := htc.2.mem_toFinset.mp hq
      have h0 := (htc.1 q hmem).1
      have hlt1 : q < 1 := by
        rw [mem_supp] at hmem; dsimp only [tc] at hmem; rw [truncOne_coeff] at hmem
        split_ifs at hmem with h
        · exact h
        · exact (hmem rfl).elim
      obtain ⟨δ0, k, hlo, hhi, heq⟩ := exists_ray_decomp 2 hB_pos h0 (by norm_num; exact hlt1)
      norm_num at hhi heq
      exact ⟨δ0, hlo, hhi, k, heq⟩
    let rayOf : ℚ → ℚ := fun q => if h : q ∈ S then Classical.choose (hray_of q h) else 1
    let stepOf : ℚ → ℕ := fun q => if h : q ∈ S then Classical.choose (Classical.choose_spec (hray_of q h)).2.2 else 0
    have hrayOf_spec (q : ℚ) (hq : q ∈ S) :
        (1 : ℚ) / 2 < rayOf q ∧ rayOf q ≤ 1 ∧ q = 1 - rayOf q / (2 : ℚ) ^ (stepOf q) := by
      dsimp only [rayOf, stepOf]; simp only [hq, ↓reduceDIte]
      have h1 := Classical.choose_spec (hray_of q hq)
      exact ⟨h1.1, h1.2.1, Classical.choose_spec h1.2.2⟩
    let rays : Finset ℚ := S.image rayOf
    let Kmax : ℕ := S.sup stepOf
    let M : ℕ := Kmax / 3 + 1
    have h3M : Kmax + 1 ≤ 3 * M := by omega
    let yPair (δ0 : ℚ) : ℕ → ZMod 2 × ZMod 2 :=
      Nat.rec (0, 0) (fun k cur => (cur.2, cur.1 + cur.2 + tc.coeff (1 - δ0 / (2 : ℚ) ^ k)))
    let y (δ0 : ℚ) (k : ℕ) : ZMod 2 := (yPair δ0 k).1
    have hy0 (δ0 : ℚ) : y δ0 0 = 0 := rfl
    have hy1 (δ0 : ℚ) : y δ0 1 = 0 := rfl
    have hy_step (δ0 : ℚ) (k : ℕ) :
        y δ0 (k + 2) = y δ0 (k + 1) + y δ0 k + tc.coeff (1 - δ0 / (2 : ℚ) ^ k) := by
      change (yPair δ0 (k + 1)).2 = (yPair δ0 k).2 + (yPair δ0 k).1 + tc.coeff (1 - δ0 / (2 : ℚ) ^ k)
      change ((yPair δ0 k).1 + (yPair δ0 k).2 + tc.coeff (1 - δ0 / (2 : ℚ) ^ k)) = _
      ring
    have hy_3m (δ0 : ℚ) : ∀ m : ℕ,
        y δ0 (3 * m) = ∑ j ∈ Finset.range m, (tc.coeff (1 - δ0 / (2 : ℚ) ^ (3 * j)) +
          tc.coeff (1 - δ0 / (2 : ℚ) ^ (3 * j + 1))) ∧
        y δ0 (3 * m + 1) = ∑ j ∈ Finset.range m, (tc.coeff (1 - δ0 / (2 : ℚ) ^ (3 * j + 1)) +
          tc.coeff (1 - δ0 / (2 : ℚ) ^ (3 * j + 2))) := by
      intro m; induction m with
      | zero => simp [hy0, hy1]
      | succ m ih =>
        have h2 := hy_step δ0 (3 * m)
        have h3 := hy_step δ0 (3 * m + 1)
        have h4 := hy_step δ0 (3 * m + 2)
        have h3m_succ : 3 * (m + 1) = 3 * m + 1 + 2 := by omega
        have h3m_succ1 : 3 * (m + 1) + 1 = 3 * m + 2 + 2 := by omega
        have halg := zmod2_rec3
        obtain ⟨hA, hB⟩ := halg (y δ0 (3 * m)) (y δ0 (3 * m + 1))
          (tc.coeff (1 - δ0 / (2 : ℚ) ^ (3 * m)))
          (tc.coeff (1 - δ0 / (2 : ℚ) ^ (3 * m + 1)))
          (tc.coeff (1 - δ0 / (2 : ℚ) ^ (3 * m + 2)))
        constructor
        · rw [Finset.sum_range_succ, ← ih.1, h3m_succ, h3]
          have : 3 * m + 1 + 1 = 3 * m + 2 := by omega
          rw [this, h2]; exact hA
        · rw [Finset.sum_range_succ, ← ih.2, h3m_succ1, h4]
          have h5 : 3 * m + 2 + 1 = 3 * m + 1 + 2 := by omega
          have h6 : 3 * m + 1 + 1 = 3 * m + 2 := by omega
          rw [h5, h3, h6, h2]; exact hB
    have hy_end (δ0 : ℚ) (hδ0 : δ0 ∈ rays) : y δ0 (3 * M) = 0 ∧ y δ0 (3 * M + 1) = 0 := by
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
      have ⟨hlo, hhi, _⟩ := hrayOf_spec q0 hq0
      have hδ0_pos : 0 < rayOf q0 := by linarith
      have hM_van : ∀ k : ℕ, 3 * M ≤ k → tc.coeff (1 - rayOf q0 / (2 : ℚ) ^ k) = 0 := by
        intro k hk
        by_contra hne
        have hq_mem : 1 - rayOf q0 / (2 : ℚ) ^ k ∈ S := htc.2.mem_toFinset.mpr (mem_supp.mpr hne)
        have ⟨hlo', hhi', heq'⟩ := hrayOf_spec _ hq_mem
        have ⟨_, hk_eq⟩ := ray_decomp_unique 2 hB_pos (k₁ := k)
          (k₂ := stepOf (1 - rayOf q0 / (2 : ℚ) ^ k)) hlo (by norm_num; exact hhi)
          hlo' (by norm_num; exact hhi') (by norm_num at heq' ⊢; exact heq')
        have hle := Finset.le_sup (f := stepOf) hq_mem
        omega
      obtain ⟨h01, h12⟩ := hrays (rayOf q0) hlo hhi
      change moore4RaySum 0 (rayOf q0) tc = moore4RaySum 1 (rayOf q0) tc at h01
      change moore4RaySum 1 (rayOf q0) tc = moore4RaySum 2 (rayOf q0) tc at h12
      rw [moore4RaySum_eq_sum_range 0 hδ0_pos htc.2 M hM_van,
          moore4RaySum_eq_sum_range 1 hδ0_pos htc.2 M hM_van] at h01
      rw [moore4RaySum_eq_sum_range 1 hδ0_pos htc.2 M hM_van,
          moore4RaySum_eq_sum_range 2 hδ0_pos htc.2 M hM_van] at h12
      obtain ⟨hA, hB⟩ := hy_3m (rayOf q0) M
      refine ⟨?_, ?_⟩
      · rw [hA, Finset.sum_add_distrib]
        exact (hz2_eq_iff _ _).mp (by simpa using h01)
      · rw [hB, Finset.sum_add_distrib]
        exact (hz2_eq_iff _ _).mp (by simpa using h12)
    let zRay (δ0 : ℚ) : HSeries 2 :=
      ∑ k ∈ Finset.range (3 * M), HahnSeries.single (1 / 4 - δ0 / (2 : ℚ) ^ (k + 2)) (y δ0 (k + 2))
    have hzRay_R1 (δ0 : ℚ) (hδ0 : δ0 ∈ rays) : InR1 2 (zRay δ0) := by
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
      have ⟨_, hhi, heq⟩ := hrayOf_spec q0 hq0
      have hq0_zp : IsZInvP 2 q0 := (htc.1 q0 (htc.2.mem_toFinset.mp hq0)).2
      have hδ0_zp : IsZInvP 2 (rayOf q0) := by
        have h1 : rayOf q0 = (1 - q0) * (2 : ℚ) ^ (stepOf q0) := by
          have hpow : (2 : ℚ) ^ (stepOf q0) ≠ 0 := by positivity
          have : rayOf q0 / (2 : ℚ) ^ (stepOf q0) = 1 - q0 := by linarith
          exact (div_eq_iff hpow).mp this
        rw [h1]
        exact isZInvP_mul (isZInvP_sub (isZInvP_one 2) hq0_zp)
          ⟨(2 : ℤ) ^ (stepOf q0), 0, by simp⟩
      apply inR1_sum; intro k _
      apply inR1_single
      · have hpow : (4 : ℚ) ≤ (2 : ℚ) ^ (k + 2) := by
          have : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hdiv : rayOf q0 / (2 : ℚ) ^ (k + 2) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      · exact isZInvP_sub ⟨1, 2, by norm_num⟩ (isZInvP_div_pow_p hδ0_zp (k + 2))
    have hzRay_op (δ0 : ℚ) (hδ0 : δ0 ∈ rays) (q : ℚ) :
        (moore4Op (zRay δ0)).coeff q =
        if ∃ k < 3 * M, q = 1 - δ0 / (2 : ℚ) ^ k then tc.coeff q else 0 := by
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
      have ⟨hlo, _, _⟩ := hrayOf_spec q0 hq0
      have hδ0_pos : 0 < rayOf q0 := by linarith
      dsimp only [zRay]
      rw [moore4Op_sum, HahnSeries.coeff_sum]
      have hterm (k : ℕ) : (moore4Op (HahnSeries.single (1 / 4 - rayOf q0 / (2 : ℚ) ^ (k + 2))
          (y (rayOf q0) (k + 2)))).coeff q =
          (if q = 1 - rayOf q0 / (2 : ℚ) ^ k then y (rayOf q0) (k + 2) else 0) +
          (if q = 1 - rayOf q0 / (2 : ℚ) ^ (k + 1) then y (rayOf q0) (k + 2) else 0) +
          (if q = 1 - rayOf q0 / (2 : ℚ) ^ (k + 2) then y (rayOf q0) (k + 2) else 0) := by
        unfold moore4Op
        rw [HahnSeries.coeff_add, HahnSeries.coeff_add,
          HahnSeries.single_pow, nsmul_eq_mul,
          show (y (rayOf q0) (k + 2)) ^ 4 = y (rayOf q0) (k + 2) from by
            have := ZMod.pow_card (y (rayOf q0) (k + 2))
            calc _ = ((y (rayOf q0) (k + 2)) ^ 2) ^ 2 := by ring
              _ = _ := by rw [this, this],
          HahnSeries.single_pow, nsmul_eq_mul, ZMod.pow_card,
          HahnSeries.single_mul_single, one_mul, HahnSeries.single_mul_single, one_mul,
          HahnSeries.coeff_single, HahnSeries.coeff_single, HahnSeries.coeff_single]
        have e1 : ((4 : ℕ) : ℚ) * (1 / 4 - rayOf q0 / (2 : ℚ) ^ (k + 2)) = 1 - rayOf q0 / (2 : ℚ) ^ k := by
          norm_num; rw [pow_add]; ring
        have e2 : (1 : ℚ) / 2 + ((2 : ℕ) : ℚ) * (1 / 4 - rayOf q0 / (2 : ℚ) ^ (k + 2)) =
            1 - rayOf q0 / (2 : ℚ) ^ (k + 1) := by
          norm_num; rw [pow_succ]; ring
        have e3 : (3 : ℚ) / 4 + (1 / 4 - rayOf q0 / (2 : ℚ) ^ (k + 2)) =
            1 - rayOf q0 / (2 : ℚ) ^ (k + 2) := by ring
        rw [e1, e2, e3]
        congr 1; congr 1
        · by_cases h : q = 1 - rayOf q0 / (2 : ℚ) ^ k <;> simp [h]
        · by_cases h : q = 1 - rayOf q0 / (2 : ℚ) ^ (k + 1) <;> simp [h]
        · by_cases h : q = 1 - rayOf q0 / (2 : ℚ) ^ (k + 2) <;> simp [h]
      simp_rw [hterm, Finset.sum_add_distrib]
      have huniq {a b : ℕ} (h : 1 - rayOf q0 / (2 : ℚ) ^ a = 1 - rayOf q0 / (2 : ℚ) ^ b) : a = b :=
        ray_step_unique 2 (E := 1) hδ0_pos (by norm_num at h ⊢; exact h)
      by_cases hex : ∃ j < 3 * M, q = 1 - rayOf q0 / (2 : ℚ) ^ j
      · rw [ite_eq_left hex]
        obtain ⟨j, hj, rfl⟩ := hex
        have hs0 : ∑ k ∈ Finset.range (3 * M),
            (if 1 - rayOf q0 / (2 : ℚ) ^ j = 1 - rayOf q0 / (2 : ℚ) ^ k then y (rayOf q0) (k + 2) else 0) =
            y (rayOf q0) (j + 2) := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; rw [ite_eq_right (fun h => hkj (huniq h).symm)]
          · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
        have hs1 : ∑ k ∈ Finset.range (3 * M),
            (if 1 - rayOf q0 / (2 : ℚ) ^ j = 1 - rayOf q0 / (2 : ℚ) ^ (k + 1) then y (rayOf q0) (k + 2) else 0) =
            y (rayOf q0) (j + 1) := by
          cases j with
          | zero =>
            rw [zero_add, hy1]; apply Finset.sum_eq_zero; intro k _
            rw [ite_eq_right (fun h => by have := huniq h; omega)]
          | succ j' =>
            rw [Finset.sum_eq_single j']
            · simp
            · intro k _ hkj; rw [ite_eq_right (fun h => by have := huniq h; omega)]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        have hs2 : ∑ k ∈ Finset.range (3 * M),
            (if 1 - rayOf q0 / (2 : ℚ) ^ j = 1 - rayOf q0 / (2 : ℚ) ^ (k + 2) then y (rayOf q0) (k + 2) else 0) =
            y (rayOf q0) j := by
          cases j with
          | zero =>
            rw [hy0]; apply Finset.sum_eq_zero; intro k _
            rw [ite_eq_right (fun h => by have := huniq h; omega)]
          | succ j1 =>
            cases j1 with
            | zero =>
              rw [zero_add, hy1]; apply Finset.sum_eq_zero; intro k _
              rw [ite_eq_right (fun h => by have := huniq h; omega)]
            | succ j' =>
              rw [Finset.sum_eq_single j']
              · simp
              · intro k _ hkj; rw [ite_eq_right (fun h => by have := huniq h; omega)]
              · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        rw [hs0, hs1, hs2, hy_step]
        have h3 := zmod2_cancel3
        exact h3 _ _ _
      · rw [ite_eq_right hex]
        obtain ⟨hend0, hend1⟩ := hy_end (rayOf q0) (Finset.mem_image.mpr ⟨q0, hq0, rfl⟩)
        have hs0 : ∑ k ∈ Finset.range (3 * M),
            (if q = 1 - rayOf q0 / (2 : ℚ) ^ k then y (rayOf q0) (k + 2) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          rw [ite_eq_right (fun h => hex ⟨k, Finset.mem_range.mp hk, h⟩)]
        have hs1 : ∑ k ∈ Finset.range (3 * M),
            (if q = 1 - rayOf q0 / (2 : ℚ) ^ (k + 1) then y (rayOf q0) (k + 2) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          have hk_lt := Finset.mem_range.mp hk
          by_cases hk1 : k + 1 < 3 * M
          · rw [ite_eq_right (fun h => hex ⟨k + 1, hk1, h⟩)]
          · have hk_eq : k + 2 = 3 * M + 1 := by omega
            split_ifs
            · rw [hk_eq, hend1]
            · rfl
        have hs2 : ∑ k ∈ Finset.range (3 * M),
            (if q = 1 - rayOf q0 / (2 : ℚ) ^ (k + 2) then y (rayOf q0) (k + 2) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          have hk_lt := Finset.mem_range.mp hk
          by_cases hk2 : k + 2 < 3 * M
          · rw [ite_eq_right (fun h => hex ⟨k + 2, hk2, h⟩)]
          · have hcases : k + 2 = 3 * M ∨ k + 2 = 3 * M + 1 := by omega
            split_ifs
            · rcases hcases with h | h <;> rw [h] <;> assumption
            · rfl
        rw [hs0, hs1, hs2, add_zero, add_zero]
    let z : HSeries 2 := ∑ δ0 ∈ rays, zRay δ0
    refine ⟨z, inR1_sum rays zRay hzRay_R1, fun q hq => ?_⟩
    have hq_tc : tc.coeff q = c.coeff q := by dsimp only [tc]; rw [truncOne_coeff, ite_eq_left hq]
    rw [← hq_tc]
    dsimp only [z]
    rw [moore4Op_sum, HahnSeries.coeff_sum]
    by_cases hqS : q ∈ S
    · have ⟨hlo, hhi, heq⟩ := hrayOf_spec q hqS
      have hst_lt : stepOf q < 3 * M := lt_of_le_of_lt (Finset.le_sup (f := stepOf) hqS) (by omega)
      rw [Finset.sum_eq_single (rayOf q)]
      · rw [hzRay_op (rayOf q) (Finset.mem_image.mpr ⟨q, hqS, rfl⟩) q,
          ite_eq_left ⟨stepOf q, hst_lt, heq⟩]
      · intro δ0 hδ0 hne
        rw [hzRay_op δ0 hδ0 q, ite_eq_right]
        obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp hδ0
        have ⟨hlo1, hhi1, _⟩ := hrayOf_spec q1 hq1
        rintro ⟨k, _, heq1⟩
        have ⟨hdeq, _⟩ := ray_decomp_unique 2 hB_pos (k₁ := stepOf q) (k₂ := k) hlo (by norm_num; exact hhi)
          hlo1 (by norm_num; exact hhi1) (by have h := heq.symm.trans heq1; norm_num at h ⊢; exact h)
        exact hne hdeq.symm
      · intro hnot; exact absurd (Finset.mem_image.mpr ⟨q, hqS, rfl⟩) hnot
    · have h0 : tc.coeff q = 0 := by
        by_contra hne; exact hqS (htc.2.mem_toFinset.mpr (mem_supp.mpr hne))
      rw [h0]
      apply Finset.sum_eq_zero; intro δ0 hδ0
      rw [hzRay_op δ0 hδ0 q]
      split_ifs
      · exact h0
      · rfl

/-- **Corollary 5D (Irreducible Double-Critical Separation at $c = 1$ vs. $c = 1 + t^{1/2} + t^{3/4}$):**
For $z^4 + t^{1/2} z^2 + t^{3/4} z \equiv c \pmod t$ over $\mathbb{F}_2$:
1. `c = 1` has **NO** solution in $R_1$ (`S_0 = 1, S_1 = S_2 = 0` on ray $\delta_0 = 1$);
2. `c = 1 + t^{1/2} + t^{3/4}` **HAS** solution `z = 1` in $R_1$ (`S_0 = S_1 = S_2 = 1`);
3. `c = 1` **HAS** an explicit period-3 Fibonacci well-ordered solution in $R_{\mathrm{Hahn}}$! -/
theorem moore4_double_critical_separation :
    (¬ ∃ z : HSeries 2, InR1 2 z ∧ TruncEq (moore4Op z) 1) ∧
    (∃ z : HSeries 2, InR1 2 z ∧ TruncEq (moore4Op z) (1 + tQ 2 (1 / 2) + tQ 2 (3 / 4))) ∧
    (∃ z : HSeries 2, InRHahn 2 z ∧ TruncEq (moore4Op z) 1) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [moore4_double_critical_iff (inR1_one 2)]
    intro hrays
    obtain ⟨h01, _⟩ := hrays 1 (by norm_num) le_rfl
    have hM : ∀ k : ℕ, 3 * 1 ≤ k → (truncOne (1 : HSeries 2)).coeff (1 - (1 : ℚ) / (2 : ℚ) ^ k) = 0 := by
      intro k hk
      rw [truncOne_coeff]; split_ifs with hlt
      · change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff _ = 0
        rw [HahnSeries.coeff_single, ite_eq_right]
        have hpow : (1 : ℚ) < (2 : ℚ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
        have : (1 : ℚ) / (2 : ℚ) ^ k < 1 := (div_lt_one (by positivity)).mpr hpow
        linarith
      · rfl
    rw [moore4RaySum_eq_sum_range 0 one_pos (inR1_truncOne (inR1_one 2)).2 1 hM,
        moore4RaySum_eq_sum_range 1 one_pos (inR1_truncOne (inR1_one 2)).2 1 hM] at h01
    simp only [Finset.sum_range_one, mul_zero, zero_add, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      div_one, sub_self, truncOne_coeff, zero_lt_one, ↓reduceIte] at h01
    have h12_lt : (1 : ℚ) - (1 : ℚ) / 2 < 1 := by norm_num
    rw [ite_eq_left h12_lt] at h01
    change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff 0 =
      (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff (1 - 1 / 2) at h01
    rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single, ite_eq_right (by norm_num)] at h01
    exact one_ne_zero h01
  · refine ⟨1, inR1_one 2, ?_⟩
    unfold moore4Op; simp [one_pow, mul_one, truncEq_refl]
  · let γ : ℕ → ℚ := fun k => 1 / 4 - 1 / (2 : ℚ) ^ (k + 2)
    have hγ_strict : StrictMono γ := by
      intro k₁ k₂ hk; dsimp only [γ]
      have hpow : (2 : ℚ) ^ (k₁ + 2) < (2 : ℚ) ^ (k₂ + 2) := pow_lt_pow_right₀ (by norm_num) (by omega)
      have hdiv : 1 / (2 : ℚ) ^ (k₂ + 2) < 1 / (2 : ℚ) ^ (k₁ + 2) :=
        div_lt_div_of_pos_left one_pos (by positivity) hpow
      linarith
    have hγ_good (k : ℕ) : 0 ≤ γ k ∧ IsZInvP 2 (γ k) := by
      refine ⟨?_, isZInvP_sub ⟨1, 2, by norm_num⟩ (isZInvP_div_pow_p (isZInvP_one 2) (k + 2))⟩
      dsimp only [γ]
      have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ (k + 2) := by
        have : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have : 1 / (2 : ℚ) ^ (k + 2) ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) h4
      linarith
    let fib : ℕ → ZMod 2 := fun k => if (k + 2) % 3 = 1 then 0 else 1
    classical
    let b : ℚ → ZMod 2 := fun x => if h : ∃ k : ℕ, γ k = x then fib (Nat.find h) else 0
    have hb_pwo : {x : ℚ | b x ≠ 0}.IsPWO := by
      apply (isPWO_range_strictMono γ hγ_strict).mono
      intro x hx; change b x ≠ 0 at hx; dsimp only [b] at hx
      split_ifs at hx with hex
      · exact hex
      · exact (hx rfl).elim
    let z : HSeries 2 := HahnSeries.mk b hb_pwo
    have hz_in : InRHahn 2 z := by
      intro x hx; rw [mem_supp] at hx; change b x ≠ 0 at hx; dsimp only [b] at hx
      split_ifs at hx with hex
      · obtain ⟨k, rfl⟩ := hex; exact hγ_good k
      · exact (hx rfl).elim
    have hz_at (k : ℕ) : z.coeff (γ k) = fib k := by
      change b (γ k) = fib k; dsimp only [b]
      have hex : ∃ j : ℕ, γ j = γ k := ⟨k, rfl⟩
      simp only [hex, ↓reduceDIte, hγ_strict.injective (Nat.find_spec hex)]
    have hz_not (x : ℚ) (hnot : ¬ ∃ k : ℕ, γ k = x) : z.coeff x = 0 := by
      change b x = 0; dsimp only [b]; simp only [hnot, ↓reduceDIte]
    refine ⟨z, hz_in, fun x _ => ?_⟩
    unfold moore4Op
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add,
      show (4 : ℕ) = 2 ^ 2 by norm_num, hahn_coeff_pow_prime_iter,
      HahnSeries.coeff_single_mul, one_mul, hahn_coeff_pow_prime,
      HahnSeries.coeff_single_mul, one_mul]
    change _ = (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff x
    rw [HahnSeries.coeff_single]
    by_cases hex : ∃ j : ℕ, x = 1 - 1 / (2 : ℚ) ^ j
    · obtain ⟨j, rfl⟩ := hex
      have hdiv4 : (1 - 1 / (2 : ℚ) ^ j) / ((2 : ℕ) : ℚ) ^ 2 = γ j := by
        dsimp only [γ]; norm_num; rw [pow_add]; ring
      rw [hdiv4, hz_at j]
      match j with
      | 0 =>
        have hx0 : (1 : ℚ) - 1 / (2 : ℚ) ^ 0 = 0 := by norm_num
        rw [hx0, ite_eq_left rfl]
        have hnot1 : ¬ ∃ k : ℕ, γ k = (0 - 1 / 2) / ((2 : ℕ) : ℚ) := by
          rintro ⟨k, hk⟩; linarith [(hγ_good k).1]
        have hnot2 : ¬ ∃ k : ℕ, γ k = 0 - 3 / 4 := by
          rintro ⟨k, hk⟩; linarith [(hγ_good k).1]
        rw [hz_not _ hnot1, hz_not _ hnot2, add_zero, add_zero]
        dsimp only [fib]; norm_num
      | 1 =>
        have hx1 : (1 : ℚ) - 1 / (2 : ℚ) ^ 1 ≠ 0 := by norm_num
        rw [ite_eq_right hx1]
        have hdiv2 : (1 - 1 / (2 : ℚ) ^ 1 - 1 / 2) / ((2 : ℕ) : ℚ) = γ 0 := by
          dsimp only [γ]; norm_num
        have hnot2 : ¬ ∃ k : ℕ, γ k = 1 - 1 / (2 : ℚ) ^ 1 - 3 / 4 := by
          rintro ⟨k, hk⟩; linarith [(hγ_good k).1]
        rw [hdiv2, hz_at 0, hz_not _ hnot2, add_zero]
        dsimp only [fib]; norm_num; exact zmod2_two_eq_zero
      | m + 2 =>
        have hxm : (1 : ℚ) - 1 / (2 : ℚ) ^ (m + 2) ≠ 0 := by
          have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ (m + 2) := by
            have : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          have : 1 / (2 : ℚ) ^ (m + 2) ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) h4
          linarith
        rw [ite_eq_right hxm]
        have hdiv2 : (1 - 1 / (2 : ℚ) ^ (m + 2) - 1 / 2) / ((2 : ℕ) : ℚ) = γ (m + 1) := by
          dsimp only [γ]; norm_num; rw [pow_succ]; ring
        have hsub3 : 1 - 1 / (2 : ℚ) ^ (m + 2) - 3 / 4 = γ m := by dsimp only [γ]; ring
        rw [hdiv2, hsub3, hz_at (m + 1), hz_at m]
        dsimp only [fib]
        have hmod : (m + 2) % 3 = 0 ∨ (m + 2) % 3 = 1 ∨ (m + 2) % 3 = 2 := by omega
        rcases hmod with h | h | h
        · have h1 : (m + 1 + 2) % 3 = 1 := by omega
          have h2 : (m + 2 + 2) % 3 = 2 := by omega
          rw [h, h1, h2]; norm_num; exact zmod2_two_eq_zero
        · have h1 : (m + 1 + 2) % 3 = 2 := by omega
          have h2 : (m + 2 + 2) % 3 = 0 := by omega
          rw [h, h1, h2]; norm_num; exact zmod2_two_eq_zero
        · have h1 : (m + 1 + 2) % 3 = 0 := by omega
          have h2 : (m + 2 + 2) % 3 = 1 := by omega
          rw [h, h1, h2]; norm_num; exact zmod2_two_eq_zero
    · have hne0 : x ≠ 0 := fun h => hex ⟨0, by rw [h]; norm_num⟩
      rw [ite_eq_right hne0]
      have hnot4 : ¬ ∃ k : ℕ, γ k = x / ((2 : ℕ) : ℚ) ^ 2 := by
        rintro ⟨k, hk⟩; apply hex; refine ⟨k, ?_⟩
        have hx := congrArg (· * (4 : ℚ)) hk
        dsimp only [γ] at hx; norm_num at hx
        have h1 : (1 / 4 - ((2 : ℚ) ^ (k + 2))⁻¹) * 4 = 1 - 1 / (2 : ℚ) ^ k := by
          rw [← one_div, pow_add]; ring
        linarith
      have hnot2 : ¬ ∃ k : ℕ, γ k = (x - 1 / 2) / ((2 : ℕ) : ℚ) := by
        rintro ⟨k, hk⟩; apply hex; refine ⟨k + 1, ?_⟩
        have hx := congrArg (· * (2 : ℚ)) hk
        dsimp only [γ] at hx; norm_num at hx
        have h1 : (1 / 4 - ((2 : ℚ) ^ (k + 2))⁻¹) * 2 = 1 / 2 - 1 / (2 : ℚ) ^ (k + 1) := by
          rw [← one_div, pow_succ]; ring
        linarith
      have hnot1 : ¬ ∃ k : ℕ, γ k = x - 3 / 4 := by
        rintro ⟨k, hk⟩; apply hex; refine ⟨k + 2, ?_⟩
        dsimp only [γ] at hk; linarith
      rw [hz_not _ hnot4, hz_not _ hnot2, hz_not _ hnot1, add_zero, add_zero]

end HigherMooreR1

/-! ## Section 6: Non-Abelian 2-Step Nested (Heisenberg) Bounded AS Phase Transition in $R_1$ -/

section NestedHeisenbergR1

/-- **THEOREM 6A (Exact Critical Kernel $\ker(\mathcal{A}_{t^{1 - 1/p}}) = \mathfrak{m}_{R_1}^{1/p}$ — ALL Primes $p$):**
For EVERY prime `p` and EVERY `h ∈ R_1`:
`z^p - t^{1 - 1/p} * z ≡ 0 (mod t)` holds for `z = h` **IF AND ONLY IF** `∀ q ∈ h.support, 1 / p ≤ q`! -/
theorem R1_critical_kernel_eq (p : ℕ) [Fact p.Prime] {h : HSeries p} (hh : InR1 p h) :
    TruncEq (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) h) 0 ↔
    ∀ q ∈ h.support, (1 : ℚ) / (p : ℚ) ≤ q := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · intro hker
    by_contra hnot
    push Not at hnot
    let S := hh.2.toFinset.filter (fun q => q < (1 : ℚ) / (p : ℚ))
    have hSne : S.Nonempty := by
      obtain ⟨q, hq, hlt⟩ := hnot
      exact ⟨q, Finset.mem_filter.mpr ⟨hh.2.mem_toFinset.mpr hq, hlt⟩⟩
    let qmin := S.min' hSne
    have hqmin_mem : qmin ∈ h.support := hh.2.mem_toFinset.mp (Finset.mem_filter.mp (Finset.min'_mem S hSne)).1
    have hqmin_lt : qmin < (1 : ℚ) / (p : ℚ) := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hqmin_ne : h.coeff qmin ≠ 0 := mem_supp.mp hqmin_mem
    have hpq_lt1 : (p : ℚ) * qmin < 1 := by
      have hm := mul_lt_mul_of_pos_left hqmin_lt hp_pos
      rwa [mul_one_div_cancel hp_pos.ne'] at hm
    have h0 := hker ((p : ℚ) * qmin) hpq_lt1
    unfold asOp at h0
    rw [HahnSeries.coeff_zero, HahnSeries.coeff_sub, hahn_coeff_pow_prime,
      mul_div_cancel_left₀ qmin hp_pos.ne', HahnSeries.coeff_single_mul, one_mul] at h0
    have hprev_lt : (p : ℚ) * qmin - (1 - (1 : ℚ) / (p : ℚ)) < qmin := by
      have h1 : ((p : ℚ) - 1) * qmin < ((p : ℚ) - 1) * ((1 : ℚ) / (p : ℚ)) :=
        mul_lt_mul_of_pos_left hqmin_lt (by linarith)
      have h2 : ((p : ℚ) - 1) * ((1 : ℚ) / (p : ℚ)) = 1 - (1 : ℚ) / (p : ℚ) := by
        field_simp [hp_pos.ne']
      linarith
    have hprev0 : h.coeff ((p : ℚ) * qmin - (1 - (1 : ℚ) / (p : ℚ))) = 0 := by
      by_contra hne
      have hmem : (p : ℚ) * qmin - (1 - (1 : ℚ) / (p : ℚ)) ∈ S :=
        Finset.mem_filter.mpr ⟨hh.2.mem_toFinset.mpr (mem_supp.mpr hne), lt_trans hprev_lt hqmin_lt⟩
      linarith [Finset.min'_le S _ hmem]
    rw [hprev0, sub_zero] at h0
    exact hqmin_ne h0
  · intro hge q hq
    unfold asOp
    rw [HahnSeries.coeff_zero, HahnSeries.coeff_sub, hahn_coeff_pow_prime,
      HahnSeries.coeff_single_mul, one_mul]
    have h1 : h.coeff (q / (p : ℚ)) = 0 := by
      by_contra hne
      have := hge _ (mem_supp.mpr hne)
      have hm := mul_le_mul_of_nonneg_left this hp_pos.le
      rw [mul_one_div_cancel hp_pos.ne', mul_div_cancel₀ q hp_pos.ne'] at hm
      linarith
    have h2 : h.coeff (q - (1 - (1 : ℚ) / (p : ℚ))) = 0 := by
      by_contra hne; linarith [hge _ (mem_supp.mpr hne)]
    rw [h1, h2, sub_self]

/-- **THEOREM 6B (Canonical Deep Bilinear Coupling — ALL Primes $p$):**
Whenever `c₂ ∈ R_1` lies in the deep ideal `v(c₂) ≥ 1 - 1/p`, ANY two solutions `z₁, z₁' ∈ R_1`
of Row 1 (`asOp p (t^{1 - 1/p}) z₁ ≡ c₁ (mod t)`) produce the **EXACT SAME** Row-2 target
`z₁ * c₂ ≡ z₁' * c₂ (mod t)`! -/
theorem nested_heisenberg_deep_canonical (p : ℕ) [Fact p.Prime]
    {c₁ c₂ z₁ z₁' : HSeries p} (_hc₂ : InR1 p c₂) (hz₁ : InR1 p z₁) (hz₁' : InR1 p z₁')
    (hdeep : ∀ q ∈ c₂.support, 1 - (1 : ℚ) / (p : ℚ) ≤ q)
    (h1 : TruncEq (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z₁) c₁)
    (h1' : TruncEq (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z₁') c₁) :
    TruncEq (z₁ * c₂) (z₁' * c₂) := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  let h : HSeries p := z₁ - z₁'
  have hh_R1 : InR1 p h := inR1_sub hz₁ hz₁'
  have hh_ker : TruncEq (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) h) 0 := by
    intro q hq
    have hlin : asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) h =
        asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z₁ - asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z₁' := by
      unfold asOp; dsimp only [h]; rw [sub_pow_char, mul_sub]; ring
    rw [hlin, HahnSeries.coeff_sub, HahnSeries.coeff_zero, h1 q hq, h1' q hq, sub_self]
  have hh_ge := (R1_critical_kernel_eq p hh_R1).mp hh_ker
  intro q hq
  have hdiff0 : (h * c₂).coeff q = 0 := by
    by_contra hne
    rw [HahnSeries.coeff_mul] at hne
    obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finset.mem_antidiagonal] at hx
    linarith [hh_ge x.1 hx.1, hdeep x.2 hx.2.1, hx.2.2]
  have heq : h * c₂ = z₁ * c₂ - z₁' * c₂ := by dsimp only [h]; ring
  rw [heq, HahnSeries.coeff_sub] at hdiff0
  exact sub_eq_zero.mp hdiff0

/-- **THEOREM 6C (Deep Bilinear Massey-Product Obstruction Separating $R_1$ from $R_{\mathrm{Hahn}}$ at $p = 2$):**
For the 2-step nested Heisenberg system
$$z_1^2 - t^{1/2} z_1 \equiv c_1 \pmod t, \qquad z_2^2 - t^{1/2} z_2 \equiv z_1 c_2 \pmod t$$
at deep $c_2 = t^{1/2} + t^{3/4}$ (which is solvable ALONE in $R_1$):
1. $c_1 = 1 + t^{1/2}$ is jointly solvable with $c_2$ in $R_1$ (`z_1 = 1, z_2 = t^{1/4}`);
2. $c_1' = t^{1/4} + t^{5/8}$ is solvable ALONE in $R_1$ (`z_1 = t^{1/8}`), yet $(c_1', c_2)$ has
   **NO** joint solution $(z_1, z_2) \in R_1^2$;
3. $(c_1', c_2)$ **HAS** a joint solution $(z_1, z_2) \in R_{\mathrm{Hahn}}^2$! -/
theorem nested_heisenberg_deep_separation_F2 :
    let β : HSeries 2 := tQ 2 (1 / 2)
    let c₂ : HSeries 2 := tQ 2 (1 / 2) + tQ 2 (3 / 4)
    let c₁_good : HSeries 2 := 1 + tQ 2 (1 / 2)
    let c₁_bad : HSeries 2 := tQ 2 (1 / 4) + tQ 2 (5 / 8)
    (∃ z : HSeries 2, InR1 2 z ∧ TruncEq (asOp 2 β z) c₂) ∧
    (∃ z₁ z₂ : HSeries 2, InR1 2 z₁ ∧ InR1 2 z₂ ∧ TruncEq (asOp 2 β z₁) c₁_good ∧ TruncEq (asOp 2 β z₂) (z₁ * c₂)) ∧
    (∃ z₁ : HSeries 2, InR1 2 z₁ ∧ TruncEq (asOp 2 β z₁) c₁_bad) ∧
    (¬ ∃ z₁ z₂ : HSeries 2, InR1 2 z₁ ∧ InR1 2 z₂ ∧ TruncEq (asOp 2 β z₁) c₁_bad ∧ TruncEq (asOp 2 β z₂) (z₁ * c₂)) ∧
    (∃ z₁ z₂ : HSeries 2, InRHahn 2 z₁ ∧ InRHahn 2 z₂ ∧ TruncEq (asOp 2 β z₁) c₁_bad ∧ TruncEq (asOp 2 β z₂) (z₁ * c₂)) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have _ : CharP (HSeries 2) 2 := hSeries_charP 2
  have hneg2 : ∀ a : HSeries 2, -a = a := fun a => by
    have h20 : (2 : HSeries 2) = 0 := by have := CharP.cast_eq_zero (HSeries 2) 2; simpa using this
    apply eq_of_sub_eq_zero
    calc -a - a = -(2 : HSeries 2) * a := by ring
      _ = 0 := by rw [h20, neg_zero, zero_mul]
  have hsub2 : ∀ a b : HSeries 2, a - b = a + b := fun a b => by rw [sub_eq_add_neg, hneg2]
  intro β c₂ c₁_good c₁_bad
  have h12 : IsZInvP 2 (1 / 2) := ⟨1, 1, by norm_num⟩
  have h34 : IsZInvP 2 (3 / 4) := ⟨3, 2, by norm_num⟩
  have h14 : IsZInvP 2 (1 / 4) := ⟨1, 2, by norm_num⟩
  have h18 : IsZInvP 2 (1 / 8) := ⟨1, 3, by norm_num⟩
  have h58 : IsZInvP 2 (5 / 8) := ⟨5, 3, by norm_num⟩
  have h78 : IsZInvP 2 (7 / 8) := ⟨7, 3, by norm_num⟩
  have hc₂_R1 : InR1 2 c₂ := inR1_add (inR1_single (by norm_num) h12 1) (inR1_single (by norm_num) h34 1)
  have ht14_sol : asOp 2 β (tQ 2 (1 / 4)) = c₂ := by
    unfold asOp; dsimp only [β, c₂]; rw [hsub2, HahnSeries.single_pow, nsmul_eq_mul, one_pow,
      HahnSeries.single_mul_single, one_mul]
    congr 1; · congr 1; norm_num
    · congr 1; norm_num
  have ht18_sol : asOp 2 β (tQ 2 (1 / 8)) = c₁_bad := by
    unfold asOp; dsimp only [β, c₁_bad]; rw [hsub2, HahnSeries.single_pow, nsmul_eq_mul, one_pow,
      HahnSeries.single_mul_single, one_mul]
    congr 1; · congr 1; norm_num
    · congr 1; norm_num
  have hprod_bad : tQ 2 (1 / 8) * c₂ = tQ 2 (5 / 8) + tQ 2 (7 / 8) := by
    dsimp only [c₂]; rw [mul_add, HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]
    congr 1; · congr 1; norm_num
    · congr 1; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨tQ 2 (1 / 4), inR1_single (by norm_num) h14 1, by rw [ht14_sol]; exact truncEq_refl _⟩
  · refine ⟨1, tQ 2 (1 / 4), inR1_one 2, inR1_single (by norm_num) h14 1, ?_, ?_⟩
    · unfold asOp; dsimp only [β, c₁_good]; rw [hsub2, one_pow, mul_one]; exact truncEq_refl _
    · rw [one_mul, ht14_sol]; exact truncEq_refl _
  · exact ⟨tQ 2 (1 / 8), inR1_single (by norm_num) h18 1, by rw [ht18_sol]; exact truncEq_refl _⟩
  · rintro ⟨z₁, z₂, hz₁, hz₂, h1, h2⟩
    have hdeep : ∀ q ∈ c₂.support, 1 - (1 : ℚ) / ((2 : ℕ) : ℚ) ≤ q := by
      intro q hq; dsimp only [c₂] at hq
      rw [mem_supp, HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single] at hq
      split_ifs at hq <;> norm_num at * <;> linarith
    have hβ_eq : β = tQ 2 (1 - (1 : ℚ) / ((2 : ℕ) : ℚ)) := by dsimp only [β]; congr 1; norm_num
    have hcan := nested_heisenberg_deep_canonical 2 hc₂_R1 hz₁ (inR1_single (by norm_num) h18 1) hdeep
      (by rwa [← hβ_eq]) (by rw [← hβ_eq, ht18_sol]; exact truncEq_refl _)
    have h2' : TruncEq (asOp 2 (HahnSeries.single (1 / 2) 1) z₂) (tQ 2 (5 / 8) + tQ 2 (7 / 8)) := by
      rw [← hprod_bad]; exact truncEq_trans h2 hcan
    have ht_R1 : InR1 2 (tQ 2 (5 / 8) + tQ 2 (7 / 8)) :=
      inR1_add (inR1_single (by norm_num) h58 1) (inR1_single (by norm_num) h78 1)
    have hcond := (R1_single_crit_subcrit_iff 2 one_ne_zero (by norm_num) (by norm_num) h12 ht_R1).mp ⟨z₂, hz₂, h2'⟩
    have hray := hcond.1 (3 / 4) (by norm_num) (by norm_num)
    have hE1 : ((2 : ℕ) : ℚ) * (((1 : ℚ) / 2) / (((2 : ℕ) : ℚ) - 1)) = 1 := by norm_num
    rw [hE1] at hray
    have hK : ∀ k : ℕ, 2 ≤ k →
        (truncOne (tQ 2 (5 / 8) + tQ 2 (7 / 8))).coeff (1 - (3 / 4 : ℚ) / ((2 : ℕ) : ℚ) ^ k) = 0 := by
      intro k hk
      rw [truncOne_coeff]; split_ifs with hlt
      · rw [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
        have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ k := by
          have : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) hk
          linarith
        have hle : (3 / 4 : ℚ) / ((2 : ℕ) : ℚ) ^ k ≤ 3 / 16 := by
          norm_num; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hne58 : 1 - (3 / 4 : ℚ) / ((2 : ℕ) : ℚ) ^ k ≠ 5 / 8 := by linarith
        have hne78 : 1 - (3 / 4 : ℚ) / ((2 : ℕ) : ℚ) ^ k ≠ 7 / 8 := by
          intro heq
          have hpow : (2 : ℚ) ^ k = 6 := by
            norm_num at heq
            have h1 : (3 : ℚ) / 4 / (2 : ℚ) ^ k = 1 / 8 := by linarith
            have h2 := (div_eq_iff (by positivity : (2 : ℚ) ^ k ≠ 0)).mp h1
            linarith
          have hnat : 2 ^ k = 6 := by exact_mod_cast hpow
          have h3 : k ≤ 2 ∨ 3 ≤ k := by omega
          rcases h3 with h3 | h3
          · have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) h3; omega
          · have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h3; omega
        rw [ite_eq_right hne58, ite_eq_right hne78, add_zero]
      · rfl
    rw [twistedRayInv_eq_sum_range 2 1 (by norm_num) (inR1_truncOne ht_R1).2 2 hK] at hray
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hray
    norm_num [truncOne_coeff, HahnSeries.coeff_add, HahnSeries.coeff_single] at hray
  · have hprod_R1 : InR1 2 (tQ 2 (1 / 8) * c₂) :=
      inR1_mul (inR1_single (by norm_num) h18 1) hc₂_R1
    obtain ⟨z₂, hz₂, hz₂_sol⟩ :=
      RHahn_single_as_solvable_of_digit 2 one_ne_zero (by norm_num) (by norm_num) h12 hprod_R1
        (fun hlt _ => by norm_num at hlt)
    exact ⟨tQ 2 (1 / 8), z₂, (inR1_single (by norm_num) h18 1).1, hz₂,
      by rw [ht18_sol]; exact truncEq_refl _, hz₂_sol⟩

/-- Helper: additivity of `twistedRayInv` on finitely-supported series. -/
private theorem twistedRayInv_add (p : ℕ) [Fact p.Prime] (u0 : ZMod p) {E δ0 : ℚ} (hδ0 : 0 < δ0)
    {f g : HSeries p} (hf : f.support.Finite) (hg : g.support.Finite) :
    twistedRayInv p u0 E δ0 (f + g) = twistedRayInv p u0 E δ0 f + twistedRayInv p u0 E δ0 g := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hex_K (a : HSeries p) (ha : a.support.Finite) :
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k → a.coeff (E - δ0 / (p : ℚ) ^ k) = 0 := by
    let S := ha.toFinset.filter (fun q => q < E)
    by_cases hne : S.Nonempty
    · let qm := S.max' hne
      have hgap : 0 < E - qm := by linarith [(Finset.mem_filter.mp (Finset.max'_mem S hne)).2]
      obtain ⟨K, hK⟩ := exists_nat_gt (δ0 / (E - qm))
      refine ⟨K, fun k hk => ?_⟩
      by_contra hne'
      have hmem : E - δ0 / (p : ℚ) ^ k ∈ S :=
        Finset.mem_filter.mpr ⟨ha.mem_toFinset.mpr (mem_supp.mpr hne'), by
          have : 0 < δ0 / (p : ℚ) ^ k := div_pos hδ0 (pow_pos hp_pos k); linarith⟩
      have hle := Finset.le_max' S _ hmem
      have hnat : K ≤ p ^ k := le_trans hk (le_trans (Nat.lt_two_pow_self (n := k)).le
        (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le k))
      have h1 : δ0 / (E - qm) < (p : ℚ) ^ k := lt_of_lt_of_le hK (by exact_mod_cast hnat)
      have h2 : δ0 / (p : ℚ) ^ k < E - qm := by
        rw [div_lt_iff₀ (pow_pos hp_pos k)]
        have := (div_lt_iff₀ hgap).mp h1; linarith
      linarith
    · exact ⟨0, fun k _ => by
        by_contra hne'
        exact hne ⟨_, Finset.mem_filter.mpr ⟨ha.mem_toFinset.mpr (mem_supp.mpr hne'), by
          have : 0 < δ0 / (p : ℚ) ^ k := div_pos hδ0 (pow_pos hp_pos k); linarith⟩⟩⟩
  obtain ⟨Kf, hKf⟩ := hex_K f hf
  obtain ⟨Kg, hKg⟩ := hex_K g hg
  let K := max Kf Kg
  have hKfg : ∀ k : ℕ, K ≤ k → (f + g).coeff (E - δ0 / (p : ℚ) ^ k) = 0 := fun k hk => by
    rw [HahnSeries.coeff_add, hKf k (le_trans (le_max_left _ _) hk),
      hKg k (le_trans (le_max_right _ _) hk), add_zero]
  rw [twistedRayInv_eq_sum_range p u0 hδ0 (support_finite_add hf hg) K hKfg,
      twistedRayInv_eq_sum_range p u0 hδ0 hf K (fun k hk => hKf k (le_trans (le_max_left _ _) hk)),
      twistedRayInv_eq_sum_range p u0 hδ0 hg K (fun k hk => hKg k (le_trans (le_max_right _ _) hk)),
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [HahnSeries.coeff_add, mul_add]

/-- **THEOREM 6D (Sharp Phase Transition — Shallow $v(c_2) < 1/2$ Collapses Completely in $R_1$):**
For EVERY shallow $c_2 = t^\gamma \cdot u \in R_1$ with $0 \le \gamma < 1/2$ ($\gamma \in \mathbb{Z}[1/2]$,
$u \in R_1$, $u_0 = 1$) and EVERY $c_1 \in R_1$ solvable in Row 1, there ALWAYS exists a joint
solution $(z_1, z_2) \in R_1^2$ of the 2-step nested Heisenberg system
$$z_1^2 - t^{1/2} z_1 \equiv c_1 \pmod t, \qquad z_2^2 - t^{1/2} z_2 \equiv z_1 c_2 \pmod t$$
obtained by shifting $z_1$ by an element $h \in \ker(\mathcal{A}_{t^{1/2}}) = \mathfrak{m}_{R_1}^{1/2}$! -/
theorem nested_heisenberg_shallow_surjective
    {γ : ℚ} (hγ0 : 0 ≤ γ) (hγ_lt : γ < (1 : ℚ) / 2) (hγp : IsZInvP 2 γ)
    {u c₁ : HSeries 2} (hu : InR1 2 u) (hu0 : u.coeff 0 = 1)
    (hsol1 : ∃ z₁ : HSeries 2, InR1 2 z₁ ∧ TruncEq (asOp 2 (tQ 2 (1 / 2)) z₁) c₁) :
    ∃ z₁ z₂ : HSeries 2, InR1 2 z₁ ∧ InR1 2 z₂ ∧
      TruncEq (asOp 2 (tQ 2 (1 / 2)) z₁) c₁ ∧
      TruncEq (asOp 2 (tQ 2 (1 / 2)) z₂) (z₁ * (tQ 2 γ * u)) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have _ : CharP (HSeries 2) 2 := hSeries_charP 2
  have h12 : IsZInvP 2 (1 / 2) := ⟨1, 1, by norm_num⟩
  have hB_pos : (0 : ℚ) < 1 / 2 := by norm_num
  have hex_uinv : ∃ uinv : HSeries 2, InR1 2 uinv ∧ TruncEq (u * uinv) 1 := by
    let r : HSeries 2 := 1 - u
    have hr_R1 : InR1 2 r := inR1_sub (inR1_one 2) hu
    have hr_pos : ∀ q ∈ r.support, 0 < q := by
      intro q hq
      have hnn := (hr_R1.1 q hq).1
      by_contra hle
      have hq0 : q = 0 := le_antisymm (not_lt.mp hle) hnn
      subst hq0; rw [mem_supp] at hq
      apply hq; dsimp only [r]; rw [HahnSeries.coeff_sub, hu0]
      change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff 0 - 1 = 0; simp
    obtain ⟨δ, hδ, hr_ge⟩ : ∃ δ : ℚ, 0 < δ ∧ ∀ q ∈ r.support, δ ≤ q := by
      by_cases hempty : r.support = ∅
      · exact ⟨1, one_pos, fun q hq => by rw [hempty] at hq; exact hq.elim⟩
      · let S := hr_R1.2.toFinset
        have hSne : S.Nonempty := by
          obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hempty
          exact ⟨q, hr_R1.2.mem_toFinset.mpr hq⟩
        exact ⟨S.min' hSne, hr_pos _ (hr_R1.2.mem_toFinset.mp (Finset.min'_mem S hSne)),
          fun q hq => Finset.min'_le S q (hr_R1.2.mem_toFinset.mpr hq)⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℚ) / δ)
    have hrN_ge : ∀ q ∈ (r ^ N).support, 1 ≤ q := by
      have hpow_ge : ∀ m : ℕ, ∀ q ∈ (r ^ m).support, (m : ℚ) * δ ≤ q := by
        intro m; induction m with
        | zero =>
          intro q hq
          have h1 : (1 : HSeries 2) = HahnSeries.single 0 1 := rfl
          rw [pow_zero, h1, mem_supp, HahnSeries.coeff_single] at hq
          split_ifs at hq with h
          · rw [h]; simp
          · exact (hq rfl).elim
        | succ m ihm =>
          intro q hq
          rw [pow_succ, mem_supp, HahnSeries.coeff_mul] at hq
          obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
          rw [Finset.mem_antidiagonal] at hx
          rw [← hx.2.2]; push_cast; linarith [ihm x.1 hx.1, hr_ge x.2 hx.2.1]
      intro q hq
      have h1 : (1 : ℚ) < (N : ℚ) * δ := (div_lt_iff₀ hδ).mp hN
      linarith [hpow_ge N q hq]
    refine ⟨∑ k ∈ Finset.range N, r ^ k, inR1_sum _ _ fun k _ => inR1_pow hr_R1 k, fun q hq => ?_⟩
    have hprod : u * ∑ k ∈ Finset.range N, r ^ k = 1 - r ^ N := by
      have hu_eq : u = 1 - r := by dsimp only [r]; ring
      rw [hu_eq]
      have hcomm : (1 - r) * ∑ k ∈ Finset.range N, r ^ k = -((∑ k ∈ Finset.range N, r ^ k) * (r - 1)) := by ring
      rw [hcomm, geom_sum_mul]; ring
    rw [hprod, HahnSeries.coeff_sub]
    have hrN0 : (r ^ N).coeff q = 0 := by by_contra hne; linarith [hrN_ge q (mem_supp.mpr hne)]
    rw [hrN0, sub_zero]
  obtain ⟨uinv, huinv_R1, hu_mul⟩ := hex_uinv
  obtain ⟨z₁₀, hz₁₀_R1, hz₁₀_sol⟩ := hsol1
  let c₂ : HSeries 2 := tQ 2 γ * u
  have hc₂_R1 : InR1 2 c₂ := inR1_mul (inR1_single hγ0 hγp 1) hu
  let w : HSeries 2 := truncOne (z₁₀ * c₂)
  have hw_R1 : InR1 2 w := inR1_truncOne (inR1_mul hz₁₀_R1 hc₂_R1)
  classical
  let S := hw_R1.2.toFinset
  have hray_of (q : ℚ) (hq : q ∈ S) :
      ∃ δ0 : ℚ, (1 : ℚ) / 2 < δ0 ∧ δ0 ≤ 1 ∧ ∃ k : ℕ, q = 1 - δ0 / (2 : ℚ) ^ k := by
    have hmem := hw_R1.2.mem_toFinset.mp hq
    have h0 := (hw_R1.1 q hmem).1
    have hlt1 : q < 1 := by
      rw [mem_supp] at hmem; dsimp only [w] at hmem; rw [truncOne_coeff] at hmem
      split_ifs at hmem with h
      · exact h
      · exact (hmem rfl).elim
    obtain ⟨δ0, k, hlo, hhi, heq⟩ := exists_ray_decomp 2 hB_pos h0 (by norm_num; exact hlt1)
    norm_num at hhi heq
    exact ⟨δ0, hlo, hhi, k, heq⟩
  let rayOf : ℚ → ℚ := fun q => if h : q ∈ S then Classical.choose (hray_of q h) else 1
  let stepOf : ℚ → ℕ := fun q => if h : q ∈ S then Classical.choose (Classical.choose_spec (hray_of q h)).2.2 else 0
  have hrayOf_spec (q : ℚ) (hq : q ∈ S) :
      (1 : ℚ) / 2 < rayOf q ∧ rayOf q ≤ 1 ∧ q = 1 - rayOf q / (2 : ℚ) ^ (stepOf q) := by
    dsimp only [rayOf, stepOf]; simp only [hq, ↓reduceDIte]
    have h1 := Classical.choose_spec (hray_of q hq)
    exact ⟨h1.1, h1.2.1, Classical.choose_spec h1.2.2⟩
  let rays : Finset ℚ := S.image rayOf
  have hgap_pos : 0 < (1 : ℚ) / 2 - γ := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ((1 : ℚ) / 2 - γ))
  have h2K_inv : (1 : ℚ) / (2 : ℚ) ^ K < (1 : ℚ) / 2 - γ := by
    have hnat : K ≤ 2 ^ K := (Nat.lt_two_pow_self (n := K)).le
    have h1 : 1 / ((1 : ℚ) / 2 - γ) < (2 : ℚ) ^ K := lt_of_lt_of_le hK (by exact_mod_cast hnat)
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hgap_pos).mp h1; linarith
  let aRay (δ0 : ℚ) : ZMod 2 := twistedRayInv 2 1 1 δ0 w
  let h0 : HSeries 2 := ∑ δ0 ∈ rays, HahnSeries.single (1 - δ0 / (2 : ℚ) ^ K - γ) (aRay δ0)
  have hh0_ge : ∀ q ∈ h0.support, (1 : ℚ) / 2 ≤ q := by
    intro q hq
    dsimp only [h0] at hq
    rw [mem_supp, HahnSeries.coeff_sum] at hq
    obtain ⟨δ0, hδ0, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
    have ⟨_, hhi, _⟩ := hrayOf_spec q0 hq0
    rw [HahnSeries.coeff_single] at hne
    split_ifs at hne with heq
    · have hdiv : rayOf q0 / (2 : ℚ) ^ K ≤ 1 / (2 : ℚ) ^ K :=
        div_le_div_of_nonneg_right hhi (by positivity)
      linarith
    · exact (hne rfl).elim
  have hh0_R1 : InR1 2 h0 := by
    apply inR1_sum; intro δ0 hδ0
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
    have ⟨_, hhi, heq⟩ := hrayOf_spec q0 hq0
    have hq0_zp : IsZInvP 2 q0 := (hw_R1.1 q0 (hw_R1.2.mem_toFinset.mp hq0)).2
    have hδ0_zp : IsZInvP 2 (rayOf q0) := by
      have h1 : rayOf q0 = (1 - q0) * (2 : ℚ) ^ (stepOf q0) := by
        have hpow : (2 : ℚ) ^ (stepOf q0) ≠ 0 := by positivity
        exact (div_eq_iff hpow).mp (by linarith)
      rw [h1]
      exact isZInvP_mul (isZInvP_sub (isZInvP_one 2) hq0_zp) ⟨(2 : ℤ) ^ (stepOf q0), 0, by simp⟩
    have hdiv : rayOf q0 / (2 : ℚ) ^ K ≤ 1 / (2 : ℚ) ^ K :=
      div_le_div_of_nonneg_right hhi (by positivity)
    exact inR1_single (by linarith)
      (isZInvP_sub (isZInvP_sub (isZInvP_one 2) (isZInvP_div_pow_p hδ0_zp K)) hγp) _
  let h : HSeries 2 := h0 * uinv
  have hh_R1 : InR1 2 h := inR1_mul hh0_R1 huinv_R1
  have hh_ge : ∀ q ∈ h.support, (1 : ℚ) / 2 ≤ q := by
    intro q hq; dsimp only [h] at hq
    rw [mem_supp, HahnSeries.coeff_mul] at hq
    obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    rw [Finset.mem_antidiagonal] at hx
    linarith [hh0_ge x.1 hx.1, (huinv_R1.1 x.2 hx.2.1).1, hx.2.2]
  let z₁ : HSeries 2 := z₁₀ + h
  have hz₁_R1 : InR1 2 z₁ := inR1_add hz₁₀_R1 hh_R1
  have hz₁_sol : TruncEq (asOp 2 (tQ 2 (1 / 2)) z₁) c₁ := by
    have hh_ker : TruncEq (asOp 2 (tQ 2 (1 / 2)) h) 0 := by
      have h1 : (1 : ℚ) - (1 : ℚ) / ((2 : ℕ) : ℚ) = 1 / 2 := by norm_num
      have h2 : (1 : ℚ) / ((2 : ℕ) : ℚ) = 1 / 2 := by norm_num
      rw [← h1]
      exact (R1_critical_kernel_eq 2 hh_R1).mpr (by rwa [h2])
    intro q hq
    have hlin : asOp 2 (tQ 2 (1 / 2)) z₁ = asOp 2 (tQ 2 (1 / 2)) z₁₀ + asOp 2 (tQ 2 (1 / 2)) h := by
      unfold asOp; dsimp only [z₁]; rw [add_pow_char, mul_add]; ring
    rw [hlin, HahnSeries.coeff_add, hz₁₀_sol q hq, hh_ker q hq, HahnSeries.coeff_zero, add_zero]
  let corr : HSeries 2 := ∑ δ0 ∈ rays, HahnSeries.single (1 - δ0 / (2 : ℚ) ^ K) (aRay δ0)
  have hcorr_eq : h0 * tQ 2 γ = corr := by
    dsimp only [h0, corr]; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro δ0 _
    rw [HahnSeries.single_mul_single, mul_one, sub_add_cancel]
  have htrunc_eq : truncOne (z₁ * c₂) = w + corr := by
    have h1 : TruncEq (h * c₂) corr := by
      have hassoc : h * c₂ = (h0 * tQ 2 γ) * (u * uinv) := by dsimp only [h, c₂]; ring
      rw [hassoc, hcorr_eq]
      have hcorr_nn : ∀ q ∈ corr.support, 0 ≤ q := by
        rw [← hcorr_eq]; exact fun q hq => ((inR1_mul hh0_R1 (inR1_single hγ0 hγp 1)).1 q hq).1
      simpa [mul_one] using truncEq_mul_nonneg hcorr_nn hcorr_nn
        (fun q hq => ((inR1_mul hu huinv_R1).1 q hq).1) (fun q hq => ((inR1_one 2).1 q hq).1)
        (truncEq_refl corr) hu_mul
    have hcorr_lt1 : ∀ q ∈ corr.support, q < 1 := by
      intro q hq; dsimp only [corr] at hq
      rw [mem_supp, HahnSeries.coeff_sum] at hq
      obtain ⟨δ0, hδ0, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
      have ⟨hlo, _, _⟩ := hrayOf_spec q0 hq0
      rw [HahnSeries.coeff_single] at hne
      split_ifs at hne with heq
      · have : (0 : ℚ) < rayOf q0 / (2 : ℚ) ^ K := div_pos (by linarith) (by positivity)
        linarith
      · exact (hne rfl).elim
    ext q
    rw [truncOne_coeff, HahnSeries.coeff_add]
    split_ifs with hlt
    · dsimp only [z₁]; rw [add_mul, HahnSeries.coeff_add, h1 q hlt]
      dsimp only [w]; rw [truncOne_coeff, ite_eq_left hlt]
    · have hw0 : w.coeff q = 0 := by dsimp only [w]; rw [truncOne_coeff, ite_eq_right hlt]
      have hc0 : corr.coeff q = 0 := by by_contra hne; linarith [hcorr_lt1 q (mem_supp.mpr hne)]
      rw [hw0, hc0, add_zero]
  have hz₁c₂_R1 : InR1 2 (z₁ * c₂) := inR1_mul hz₁_R1 hc₂_R1
  have hcorr_fin : corr.support.Finite := by
    rw [← hcorr_eq]; exact (inR1_mul hh0_R1 (inR1_single hγ0 hγp 1)).2
  have hray_van : ∀ δ : ℚ, (1 : ℚ) / 2 < δ → δ ≤ 1 →
      twistedRayInv 2 1 1 δ (truncOne (z₁ * c₂)) = 0 := by
    intro δ hlo hhi
    have hδ_pos : 0 < δ := by linarith
    rw [htrunc_eq, twistedRayInv_add 2 1 hδ_pos hw_R1.2 hcorr_fin]
    have hcorr_inv : twistedRayInv 2 1 1 δ corr = if δ ∈ rays then aRay δ else 0 := by
      have hK_corr : ∀ k : ℕ, K + 1 ≤ k → corr.coeff (1 - δ / ((2 : ℕ) : ℚ) ^ k) = 0 := by
        intro k hk
        dsimp only [corr]; rw [HahnSeries.coeff_sum]
        apply Finset.sum_eq_zero; intro δ0 hδ0
        obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
        have ⟨hlo0, hhi0, _⟩ := hrayOf_spec q0 hq0
        rw [HahnSeries.coeff_single, ite_eq_right]
        intro heq
        have ⟨_, hk_eq⟩ := ray_decomp_unique 2 hB_pos (k₁ := k) (k₂ := K) hlo (by norm_num; exact hhi)
          hlo0 (by norm_num; exact hhi0) (by norm_num at heq ⊢; exact heq)
        omega
      rw [twistedRayInv_eq_sum_range 2 1 hδ_pos hcorr_fin (K + 1) hK_corr]
      rw [Finset.sum_eq_single K]
      · simp only [inv_one, one_pow, one_mul]
        dsimp only [corr]; rw [HahnSeries.coeff_sum]
        by_cases hmem : δ ∈ rays
        · rw [ite_eq_left hmem, Finset.sum_eq_single δ]
          · simp
          · intro δ0 hδ0 hne
            obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
            have ⟨hlo0, hhi0, _⟩ := hrayOf_spec q0 hq0
            rw [HahnSeries.coeff_single, ite_eq_right]
            intro heq
            have ⟨hdeq, _⟩ := ray_decomp_unique 2 hB_pos (k₁ := K) (k₂ := K) hlo (by norm_num; exact hhi)
              hlo0 (by norm_num; exact hhi0) (by norm_num at heq ⊢; exact heq)
            exact hne hdeq.symm
          · intro hnot; exact absurd hmem hnot
        · rw [ite_eq_right hmem]
          apply Finset.sum_eq_zero; intro δ0 hδ0
          obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
          have ⟨hlo0, hhi0, _⟩ := hrayOf_spec q0 hq0
          rw [HahnSeries.coeff_single, ite_eq_right]
          intro heq
          have ⟨hdeq, _⟩ := ray_decomp_unique 2 hB_pos (k₁ := K) (k₂ := K) hlo (by norm_num; exact hhi)
            hlo0 (by norm_num; exact hhi0) (by norm_num at heq ⊢; exact heq)
          exact hmem (hdeq ▸ hδ0)
      · intro k _ hkK
        simp only [inv_one, one_pow, one_mul]
        dsimp only [corr]; rw [HahnSeries.coeff_sum]
        apply Finset.sum_eq_zero; intro δ0 hδ0
        obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
        have ⟨hlo0, hhi0, _⟩ := hrayOf_spec q0 hq0
        rw [HahnSeries.coeff_single, ite_eq_right]
        intro heq
        have ⟨_, hk_eq⟩ := ray_decomp_unique 2 hB_pos (k₁ := k) (k₂ := K) hlo (by norm_num; exact hhi)
          hlo0 (by norm_num; exact hhi0) (by norm_num at heq ⊢; exact heq)
        exact hkK hk_eq
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self K)) hnot
    rw [hcorr_inv]
    by_cases hmem : δ ∈ rays
    · rw [ite_eq_left hmem]
      change aRay δ + aRay δ = 0
      exact zmod2_add_self _
    · rw [ite_eq_right hmem, add_zero]
      have hK0 : ∀ k : ℕ, 0 ≤ k → w.coeff (1 - δ / ((2 : ℕ) : ℚ) ^ k) = 0 := by
        intro k _
        by_contra hne
        have hqS : 1 - δ / ((2 : ℕ) : ℚ) ^ k ∈ S := hw_R1.2.mem_toFinset.mpr (mem_supp.mpr hne)
        have ⟨hlo0, hhi0, heq0⟩ := hrayOf_spec _ hqS
        have ⟨hdeq, _⟩ := ray_decomp_unique 2 hB_pos (k₁ := k)
          (k₂ := stepOf (1 - δ / ((2 : ℕ) : ℚ) ^ k)) hlo (by norm_num; exact hhi)
          hlo0 (by norm_num; exact hhi0) (by norm_num at heq0 ⊢; exact heq0)
        exact hmem (hdeq ▸ Finset.mem_image.mpr ⟨_, hqS, rfl⟩)
      rw [twistedRayInv_eq_sum_range 2 1 hδ_pos hw_R1.2 0 hK0]
      simp
  obtain ⟨z₂, hz₂_R1, hz₂_sol⟩ :=
    (R1_single_crit_subcrit_iff 2 one_ne_zero (by norm_num) (by norm_num) h12 hz₁c₂_R1).mpr
      ⟨fun δ hlo hhi => by
        have hB' : ((1 : ℚ) / 2) / (((2 : ℕ) : ℚ) - 1) = 1 / 2 := by norm_num
        have hE' : ((2 : ℕ) : ℚ) * (((1 : ℚ) / 2) / (((2 : ℕ) : ℚ) - 1)) = 1 := by norm_num
        rw [hE']; exact hray_van δ (by linarith [hB']) (by linarith [hE']),
       fun hlt _ => by norm_num at hlt⟩
  exact ⟨z₁, z₂, hz₁_R1, hz₂_R1, hz₁_sol, hz₂_sol⟩

end NestedHeisenbergR1

end MVLean.Research.LaurentDecidability.BoundedASOverR1
