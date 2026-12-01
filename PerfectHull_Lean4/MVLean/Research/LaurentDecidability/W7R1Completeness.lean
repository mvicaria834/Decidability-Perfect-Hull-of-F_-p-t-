/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.LaurentDecidability.R1AntiHahn
import MVLean.Research.LaurentDecidability.R1UnitFilterDepth3
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.FilterProduct

/-!
# Wave 7 (`w7-r1-qe` — Frontier A): $R_1$ Completeness, $\mathcal{L}_{\mathrm{wild}}$ QE, & Nonstandard $R_1^*$ Spine

This module formalizes our Wave 7 results on Frontier A (`R_1` completeness, expanded-language
model completeness / quantifier elimination, `R_1` vs `R_half` / `RM4Quot`, and nonstandard
ultrapower spine behavior) over `R1Quot p` $= \mathbb{F}_p[t^{1/p^\infty}]/(t)$:

1. **Section 1 (Target 1A — APF Truncation-Ring Collapse $R(M_\infty) \cong R_1$ & Incompleteness of $\{\Phi_N\}$):**
   - `APFTowerRing` & `apfTowerRingEquiv`: For EVERY prime $p \ge 2$, any directed union
     $R = \bigcup_{K \in \mathbb{N}} S_K$ of subrings $S_K \simeq+* R_1$ obeying the equal-char
     Fontaine–Wintenberger APF $p$-th-power conductor-extraction law ($\pi_{K+1}^p = \pi_K$ mod $t$,
     with uniform fractional-root gap $\varepsilon > 0$) is **literally ring-isomorphic to $R_1$**
     (`R1Quot p ≃+* R`)!
   - `herbrand_Mhalf_apf_gap`, `herbrand_MASall_apf_gap`, `herbrand_all_prime_elem_p_gap`:
     Exact Herbrand conductor arithmetic showing $M_{\mathrm{half}}$ ($c_K = 6 \cdot 2^K - 11$),
     $M_{\mathrm{AS\text{-}all}} = L^{\mathrm{elem}\text{-}2}$ ($c_K = 2 \cdot 2^K - 3$), and
     every infinite elementary abelian $p$-tower over $\mathbb{F}_p((t))$ satisfy the APF threshold,
     together with `as_stage1_conductor_extraction_p2` (explicit $K=1$ identity
     $t = (s/(1+s))^2 + s^3/(1+s^2)$ in `HSeries 2`) and `apfTowerRing_nonvacuous`!
   - `M4Subfield_preserves_AS_from_KN`, `r1ToRM4`, `r1ToRM4_injective`, `RM4_reflects_AS`:
     Unconditional proof at $p = 2$ that `RM4Quot` preserves and reflects ALL binary Artin–Schreier
     predicates $P_{\mathrm{AS}}(b, c)$ from `R1Quot 2` across all 6 regimes!
   - `RM4_satisfies_PhiN` & `PhiN_schema_incomplete_for_R1`: **ALL-$N$** proof that
     `RM4Quot ⊨ PhiN 2 N` for EVERY $N \ge 1$ alongside `ThetaAS 2`, yet `¬ ThetaMoore4 RM4Quot`
     while `ThetaMoore4 (R1Quot 2)` — proving unconditionally that
     $\{\Phi_N : N \ge 1\} \cup \{\Theta'_{\mathrm{AS}}\}$ is strictly incomplete for $\mathrm{Th}(R_1)$!

2. **Section 2 (Target 1B — Non-Model-Completeness Hierarchy & Exact Linear $\mathcal{L}_{\mathrm{wild}}$ QE):**
   - `asExtEmbed_preserves_leadingVal`, `asExtEmbed_preserves_dvd`, `R1_not_model_complete_Lring`:
     All-prime proof in `FirstOrder.Language.ring` (and $\mathcal{L}_{\mathrm{ring}} \cup \{\mid\}$)
     that `asExtEmbed p : R1Quot p ↪ R1Quot p` is a valuation- and divisibility-preserving
     non-elementary embedding, proving $\mathrm{Th}(R_1)$ is NOT model-complete in pure
     $\mathcal{L}_{\mathrm{ring}}$ or $\mathcal{L}_{\mathrm{ring}} \cup \{\mid\}$.
   - `moore4ExtEmbed`, `moore4ExtEmbed_injective`, `moore4ExtEmbed_preserves_leadingVal`,
     `moore4ExtEmbed_kills_moore4`, `moore4ExtEmbed_preserves_and_reflects_AS`,
     `R1_not_model_complete_Lring_div_PAS`:
     Explicit degree-4 Moore embedding $\psi_{M4} : R_1 \hookrightarrow R_1$ at $p = 2$ sending
     $t^{1/2^n} \mapsto u^{1/2^n}(1 + u^{1/2^{n+1}} + u^{3/2^{n+2}})^{-1}$ that preserves and
     reflects divisibility AND ALL binary $P_{\mathrm{AS}}(b, c)$, yet kills Moore-4 — proving
     $\mathrm{Th}(R_1)$ is STILL NOT model-complete in $\mathcal{L}_{\mathrm{ring}} \cup \{\mid, P_{\mathrm{AS}}\}$!
   - `bh_neumann_coset_cover`, `R1_mod_H_infinite`, `R1_Lwild_linear_QE`, `R1_Lwild_linear_QE_global`:
     All-prime ($p \ge 2$) **exact quantifier elimination** for arbitrary positive + negative
     linear $\mathcal{L}_{\mathrm{wild}}(H, \mid)$-systems on arbitrary balls $w_0 + \mathfrak{m}_{R_1}^{> r}$!

3. **Section 3 (Target 1C — Nonstandard Ultrapower $R_1^\mathcal{U}$ Spine & Prime/Annihilator Duality):**
   - `R1_finite_ray_shift` (all primes $p$) & `R1_moore4_finite_shift` ($p = 2$):
     Exact telescoping shift identities $z_n^p - \beta z_n = 1 - t^{1 - 1/p^n}$ and
     $w_n^4 + t^{1/2} w_n^2 + t^{3/4} w_n = 1 + t^{1 - 1/2^{3n}}$.
   - `R1_quot_by_inv_pow_equiv_R1` & `R1_falsifies_PsiM` vs `RmQuot_satisfies_PsiM`:
     Exact self-similarity vs non-$p$-power quotient dichotomy.
   - `R1Ultra p`: Genuine nonprincipal ultrapower `Filter.Germ (omegaUltra : Filter ℕ) (R1Quot p)`
     (with `omegaUltra := Ultrafilter.of Filter.cofinite`) carrying prime ideal `PStdUltra p` and
     square-zero infinitesimal top-end ideal `IInfUltra p`:
     * `IInfUltra_eq_ann_PStdUltra`: $I_{\mathrm{inf}} = \mathrm{Ann}_{R_1^\mathcal{U}}(P_{\mathrm{std}})$ and $I_{\mathrm{inf}}^2 = 0$;
     * `R1Ultra_H_add_IInf_eq_univ`, `R1Ultra_quot_IInf_AS_surj`, `R1Ultra_quot_IInf_Moore4_kill`:
       $H(R_1^\mathcal{U}) + I_{\mathrm{inf}} = R_1^\mathcal{U}$, collapsing $\Theta'_{\mathrm{AS}}$ and
       $\Theta_{\mathrm{Moore}_4}$ in $R_1^\mathcal{U} / I_{\mathrm{inf}}$;
     * `R1Ultra_IInf_mod_H_iso`: exact additive isomorphism
       $I_{\mathrm{inf}} / (I_{\mathrm{inf}} \cap H(R_1^\mathcal{U})) \xrightarrow{\sim} R_1^\mathcal{U} / H(R_1^\mathcal{U})$;
     * `R1Ultra_kfold_inter_add_IInf_iff`: exact sharp duality
       $(H_{x_0}^* \cap \dots \cap H_{x_{k-1}}^*) + I_{\mathrm{inf}} = R_1^\mathcal{U} \iff
        \forall c,\; \sum c_i x_i \in P_{\mathrm{std}} \to \sum c_i x_i = 0$;
     * `R1Ultra_mod_PStd_wild_subcrit`: non-tameness of the infinitesimal residue ring
       $R_1^\mathcal{U} / P_{\mathrm{std}} = \mathcal{O}_{k_{v_0}}$!
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.W7R1Completeness

open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open MVLean.Research.LaurentDecidability.R1UnitFilterDepth3
open MVLean.Research.LaurentDecidability.R1AntiHahn
open Finset

/-! ## Section 0: Shared Utilities -/

section SharedUtilities

private theorem mem_supp {p : ℕ} {f : HSeries p} {q : ℚ} :
    q ∈ f.support ↔ f.coeff q ≠ 0 := HahnSeries.mem_support f q

private theorem isZInvP_inv_pow' (p n : ℕ) [Fact p.Prime] :
    IsZInvP p ((1 : ℚ) / (p : ℚ) ^ n) := ⟨1, n, by simp⟩

private theorem monomR1_pow' (p : ℕ) [Fact p.Prime] {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP p q)
    (m : ℕ) :
    monomR1 p q hq0 hqp ^ m =
      monomR1 p ((m : ℚ) * q) (by positivity) (isZInvP_mul (isZInvP_intCast p m) hqp) := by
  unfold monomR1
  rw [← mkR1_pow, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
  exact truncEq_refl _

private theorem monomR1_mul' (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ}
    (h10 : 0 ≤ q₁) (h1p : IsZInvP p q₁) (h20 : 0 ≤ q₂) (h2p : IsZInvP p q₂) :
    monomR1 p q₁ h10 h1p * monomR1 p q₂ h20 h2p =
      monomR1 p (q₁ + q₂) (by linarith) (isZInvP_add h1p h2p) := by
  unfold monomR1
  rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, HahnSeries.single_mul_single, one_mul]
  exact truncEq_refl _

private theorem monomR1_eq_zero_of_ge_one' (p : ℕ) [Fact p.Prime] {q : ℚ}
    (hq0 : 0 ≤ q) (hqp : IsZInvP p q) (hq1 : 1 ≤ q) :
    monomR1 p q hq0 hqp = 0 := by
  unfold monomR1; rw [← mkR1_zero, mkR1_eq_iff]
  intro r hr
  rw [HahnSeries.coeff_zero, tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]

private theorem r1Coeff_sum (p : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (q : ℚ) (hq1 : q < 1) (g : ι → R1Quot p) :
    r1Coeff p q hq1 (∑ i ∈ s, g i) = ∑ i ∈ s, r1Coeff p q hq1 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r1Coeff_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, r1Coeff_add, ih]

private theorem r1Coeff_mkScalar_mul (p : ℕ) [Fact p.Prime] (q : ℚ) (hq1 : q < 1)
    (c : ZMod p) (x : R1Quot p) :
    r1Coeff p q hq1 (mkScalar p c * x) = c * r1Coeff p q hq1 x := by
  induction x using Quotient.inductionOn' with
  | h f =>
    have hf_in : InR1 p f.1 := f.2
    have hmk : Quotient.mk'' f = mkR1 p f.1 hf_in := rfl
    rw [hmk, mkScalar, ← mkR1_mul, r1Coeff_mkR1, r1Coeff_mkR1,
      HahnSeries.coeff_single_mul, sub_zero]

private theorem mkScalar_sum (p : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι) (g : ι → ZMod p) :
    mkScalar p (∑ i ∈ s, g i) = ∑ i ∈ s, mkScalar p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mkScalar_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mkScalar_add, ih]

private theorem mkScalar_neg' (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    mkScalar p (-c) = -mkScalar p c := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mkScalar_add, neg_add_cancel, mkScalar_zero]

private theorem mkScalar_sub' (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    mkScalar p (a - b) = mkScalar p a - mkScalar p b := by
  rw [sub_eq_add_neg, mkScalar_add, mkScalar_neg', sub_eq_add_neg]

private theorem mkScalar_natCast' (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (m : R1Quot p) = mkScalar p (m : ZMod p) := by
  induction m with
  | zero => simp [mkScalar_zero]
  | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]

private theorem mkScalar_zmod_val' (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    ((c.val : ℕ) : R1Quot p) = mkScalar p c := by
  rw [mkScalar_natCast', ZMod.natCast_zmod_val]

private theorem r1Quot_ext_coeff (p : ℕ) [Fact p.Prime] {x y : R1Quot p}
    (h : ∀ q : ℚ, (hq1 : q < 1) → r1Coeff p q hq1 x = r1Coeff p q hq1 y) : x = y := by
  induction x using Quotient.inductionOn' with
  | h fx =>
    induction y using Quotient.inductionOn' with
    | h fy =>
      have hfx_in : InR1 p fx.1 := fx.2
      have hfy_in : InR1 p fy.1 := fy.2
      have h1 : Quotient.mk'' fx = mkR1 p fx.1 hfx_in := rfl
      have h2 : Quotient.mk'' fy = mkR1 p fy.1 hfy_in := rfl
      rw [h1, h2, mkR1_eq_iff]
      intro q hq
      have := h q hq
      rwa [h1, h2, r1Coeff_mkR1, r1Coeff_mkR1] at this

/-- Non-strict valuation lower bound $x \in \mathfrak{m}_{R_1}^{\ge r}$ inside `R1Quot p`:
all coefficients strictly below `r` vanish. -/
def R1ValGe (p : ℕ) [Fact p.Prime] (r : ℚ) (x : R1Quot p) : Prop :=
  ∀ q : ℚ, (hq1 : q < 1) → q < r → r1Coeff p q hq1 x = 0

theorem r1ValGe_zero (p : ℕ) [Fact p.Prime] (r : ℚ) : R1ValGe p r 0 :=
  fun q hq1 _ => r1Coeff_zero p q hq1

theorem r1ValGe_add (p : ℕ) [Fact p.Prime] {r : ℚ} {x y : R1Quot p}
    (hx : R1ValGe p r x) (hy : R1ValGe p r y) : R1ValGe p r (x + y) :=
  fun q hq1 hqr => by rw [r1Coeff_add, hx q hq1 hqr, hy q hq1 hqr, add_zero]

theorem r1ValGe_sub (p : ℕ) [Fact p.Prime] {r : ℚ} {x y : R1Quot p}
    (hx : R1ValGe p r x) (hy : R1ValGe p r y) : R1ValGe p r (x - y) :=
  fun q hq1 hqr => by rw [r1Coeff_sub, hx q hq1 hqr, hy q hq1 hqr, sub_zero]

theorem r1ValGe_mul (p : ℕ) [Fact p.Prime] {r₁ r₂ : ℚ} {x y : R1Quot p}
    (hx : R1ValGe p r₁ x) (hy : R1ValGe p r₂ y) : R1ValGe p (r₁ + r₂) (x * y) := by
  induction x using Quotient.inductionOn' with
  | h fx =>
    induction y using Quotient.inductionOn' with
    | h fy =>
      have hfx_in : InR1 p fx.1 := fx.2
      have hfy_in : InR1 p fy.1 := fy.2
      have h1 : Quotient.mk'' fx = mkR1 p fx.1 hfx_in := rfl
      have h2 : Quotient.mk'' fy = mkR1 p fy.1 hfy_in := rfl
      rw [h1] at hx ⊢; rw [h2] at hy ⊢
      intro q hq1 hqr
      rw [← mkR1_mul, r1Coeff_mkR1, HahnSeries.coeff_mul]
      apply Finset.sum_eq_zero; intro t ht
      rw [Finset.mem_antidiagonal] at ht
      have ht1_nn := (hfx_in.1 t.1 ht.1).1
      have ht2_nn := (hfy_in.1 t.2 ht.2.1).1
      have ht1_lt1 : t.1 < 1 := by linarith [ht.2.2]
      have ht2_lt1 : t.2 < 1 := by linarith [ht.2.2]
      by_cases hlt1 : t.1 < r₁
      · have h0 := hx t.1 ht1_lt1 hlt1; rw [r1Coeff_mkR1] at h0; rw [h0, zero_mul]
      · have hlt2 : t.2 < r₂ := by linarith [ht.2.2]
        have h0 := hy t.2 ht2_lt1 hlt2; rw [r1Coeff_mkR1] at h0; rw [h0, mul_zero]

theorem r1ValGe_mono (p : ℕ) [Fact p.Prime] {r₁ r₂ : ℚ} (hle : r₁ ≤ r₂) {x : R1Quot p}
    (hx : R1ValGe p r₂ x) : R1ValGe p r₁ x :=
  fun q hq1 hq => hx q hq1 (lt_of_lt_of_le hq hle)

theorem r1ValGe_one_iff_eq_zero (p : ℕ) [Fact p.Prime] {x : R1Quot p} :
    R1ValGe p 1 x ↔ x = 0 := by
  constructor
  · intro h; apply r1Quot_ext_coeff p; intro q hq1; rw [h q hq1 hq1, r1Coeff_zero]
  · rintro rfl; exact r1ValGe_zero p 1

theorem r1ValGe_zero_all (p : ℕ) [Fact p.Prime] (x : R1Quot p) : R1ValGe p 0 x := by
  induction x using Quotient.inductionOn' with
  | h f =>
    have hf_in : InR1 p f.1 := f.2
    have hmk : Quotient.mk'' f = mkR1 p f.1 hf_in := rfl
    rw [hmk]; intro q hq1 hq0; rw [r1Coeff_mkR1]
    by_contra hne; linarith [(hf_in.1 q (mem_supp.mpr hne)).1]

theorem mul_eq_zero_of_valGe_valGt (p : ℕ) [Fact p.Prime] {r : ℚ} {u m : R1Quot p}
    (hu : R1ValGe p (1 - r) u) (hm : R1ValGt p r m) : u * m = 0 := by
  induction u using Quotient.inductionOn' with
  | h fu =>
    induction m using Quotient.inductionOn' with
    | h fm =>
      have hfu_in : InR1 p fu.1 := fu.2
      have hfm_in : InR1 p fm.1 := fm.2
      have h1 : Quotient.mk'' fu = mkR1 p fu.1 hfu_in := rfl
      have h2 : Quotient.mk'' fm = mkR1 p fm.1 hfm_in := rfl
      rw [h1] at hu ⊢; rw [h2] at hm ⊢
      rw [← mkR1_mul, ← mkR1_zero, mkR1_eq_iff]
      intro q hq; rw [HahnSeries.coeff_zero]; by_contra hne
      rw [HahnSeries.coeff_mul] at hne
      obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finset.mem_antidiagonal] at ht
      have ht1_nn := (hfu_in.1 t.1 ht.1).1
      have ht2_nn := (hfm_in.1 t.2 ht.2.1).1
      have ht1_lt1 : t.1 < 1 := by linarith [ht.2.2]
      have ht2_lt1 : t.2 < 1 := by linarith [ht.2.2]
      have ht1_ge : 1 - r ≤ t.1 := by
        by_contra hlt; exact (mem_supp.mp ht.1) (by simpa [r1Coeff_mkR1] using hu t.1 ht1_lt1 (not_le.mp hlt))
      have ht2_gt : r < t.2 := by
        by_contra hle; exact (mem_supp.mp ht.2.1) (by simpa [r1Coeff_mkR1] using hm t.2 ht2_lt1 (not_lt.mp hle))
      linarith [ht.2.2]

/-- Exact divisibility characterization in the chain ring `R1Quot p`:
`x ∣ y` iff (`x = 0 → y = 0`) and whenever `x` has leading valuation `a < 1`, `R1ValGe p a y`. -/
theorem R1_dvd_iff_valGe (p : ℕ) [Fact p.Prime] (x y : R1Quot p) :
    x ∣ y ↔ (x = 0 → y = 0) ∧ ∀ (a : ℚ) (ha1 : a < 1), HasLeadingVal p a ha1 x → R1ValGe p a y := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨fun hx => by rw [hx, zero_mul], fun a ha1 hlead => ?_⟩
    have hx_ge : R1ValGe p a x := fun q hq1 hqa => hlead.2 q hqa
    have hz_ge : R1ValGe p 0 z := r1ValGe_zero_all p z
    simpa [add_zero] using r1ValGe_mul p hx_ge hz_ge
  · rintro ⟨h0, hval⟩
    by_cases hx : x = 0
    · rw [hx, h0 hx]
    · obtain ⟨a, ha1, ha0, hap, hlead⟩ := exists_leadingVal_of_ne_zero p hx
      have hy_ge : R1ValGe p a y := hval a ha1 hlead
      induction x using Quotient.inductionOn' with
      | h fx =>
        induction y using Quotient.inductionOn' with
        | h fy =>
          have hfx_in : InR1 p fx.1 := fx.2
          have hfy_in : InR1 p fy.1 := fy.2
          have h1 : Quotient.mk'' fx = mkR1 p fx.1 hfx_in := rfl
          have h2 : Quotient.mk'' fy = mkR1 p fy.1 hfy_in := rfl
          rw [h1] at hlead ⊢; rw [h2] at hy_ge ⊢
          let fx_t := truncOne fx.1
          let fy_t := truncOne fy.1
          have hfxt : InR1 p fx_t := inR1_truncOne hfx_in
          have hfyt : InR1 p fy_t := inR1_truncOne hfy_in
          have hfxt_ge : ∀ q ∈ fx_t.support, a ≤ q := fun q hq => by
            dsimp only [fx_t] at hq; rw [mem_supp, truncOne_coeff] at hq
            split_ifs at hq with hlt
            · by_contra hlt'; exact hq (by simpa [r1Coeff_mkR1] using hlead.2 q (not_le.mp hlt'))
            · exact (hq rfl).elim
          have hfyt_ge : ∀ q ∈ fy_t.support, a ≤ q := fun q hq => by
            dsimp only [fy_t] at hq; rw [mem_supp, truncOne_coeff] at hq
            split_ifs at hq with hlt
            · by_contra hlt'; exact hq (by simpa [r1Coeff_mkR1] using hy_ge q hlt (not_le.mp hlt'))
            · exact (hq rfl).elim
          let u : HSeries p := tQ p (-a) * fx_t
          have hu_R1 : InR1 p u := by
            refine ⟨fun q hq => ?_, support_finite_mul (support_finite_single (-a) 1) hfxt.2⟩
            dsimp only [u] at hq; rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
            have hm := mem_supp.mpr hq
            refine ⟨by linarith [hfxt_ge _ hm], ?_⟩
            have hzp := isZInvP_sub (hfxt.1 _ hm).2 hap; rwa [add_sub_cancel_right] at hzp
          have hu0 : u.coeff 0 ≠ 0 := by
            dsimp only [u]; rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, zero_add]
            dsimp only [fx_t]; rw [truncOne_coeff, ite_eq_left ha1]; exact hlead.1
          obtain ⟨uinv, huinv_R1, _, hu_mul⟩ := R1_unit_inv_general p hu_R1 hu0
          let v : HSeries p := tQ p (-a) * fy_t
          have hv_R1 : InR1 p v := by
            refine ⟨fun q hq => ?_, support_finite_mul (support_finite_single (-a) 1) hfyt.2⟩
            dsimp only [v] at hq; rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
            have hm := mem_supp.mpr hq
            refine ⟨by linarith [hfyt_ge _ hm], ?_⟩
            have hzp := isZInvP_sub (hfyt.1 _ hm).2 hap; rwa [add_sub_cancel_right] at hzp
          refine ⟨mkR1 p (uinv * v) (inR1_mul huinv_R1 hv_R1), ?_⟩
          have hfx_eq : mkR1 p fx.1 hfx_in = mkR1 p fx_t hfxt :=
            (mkR1_eq_iff p hfx_in hfxt).mpr (truncEq_symm (truncOne_truncEq fx.1))
          have hfy_eq : mkR1 p fy.1 hfy_in = mkR1 p fy_t hfyt :=
            (mkR1_eq_iff p hfy_in hfyt).mpr (truncEq_symm (truncOne_truncEq fy.1))
          rw [hfx_eq, hfy_eq, ← mkR1_mul, mkR1_eq_iff]
          have hfxu : fx_t = tQ p a * u := by
            dsimp only [u]; rw [← mul_assoc, tQ, tQ, HahnSeries.single_mul_single, add_neg_cancel, one_mul]
            exact (one_mul fx_t).symm
          have hfyv : fy_t = tQ p a * v := by
            dsimp only [v]; rw [← mul_assoc, tQ, tQ, HahnSeries.single_mul_single, add_neg_cancel, one_mul]
            exact (one_mul fy_t).symm
          have hprod : fx_t * (uinv * v) = (u * uinv) * fy_t := by
            rw [hfxu, hfyv]; ring
          rw [hprod]
          have htr := truncEq_mul_nonneg
            (fun q hq => ((inR1_mul hu_R1 huinv_R1).1 q hq).1)
            (fun q hq => ((inR1_one p).1 q hq).1)
            (fun q hq => (hfyt.1 q hq).1)
            (fun q hq => (hfyt.1 q hq).1)
            hu_mul (truncEq_refl fy_t)
          simpa [one_mul] using truncEq_symm htr

end SharedUtilities

/-! ## Section 1 (Target 1A): APF Truncation-Ring Collapse ($R(M_\infty) \cong R_1$) & Incompleteness of $\{\Phi_N\}$ -/

section Target1A_APFCollapseAndRM4

/-! ### Part 1A.1: General All-Prime APF Truncation-Ring Isomorphism Theorem -/

/-- Support-denominator predicate inside `R1Quot p`: `x` lies in the finite layer
$\mathbb{F}_p[t^{1/p^M}]/(t)$, i.e., every nonzero coefficient at $q < 1$ has $q = r / p^M$ for some $r \in \mathbb{N}$. -/
def InR1Layer (p M : ℕ) [Fact p.Prime] (x : R1Quot p) : Prop :=
  ∀ q : ℚ, (hq1 : q < 1) → r1Coeff p q hq1 x ≠ 0 → ∃ r : ℕ, q = (r : ℚ) / (p : ℚ) ^ M

theorem inR1Layer_zero (p M : ℕ) [Fact p.Prime] : InR1Layer p M 0 :=
  fun q hq1 hne => absurd (r1Coeff_zero p q hq1) hne

theorem inR1Layer_add (p M : ℕ) [Fact p.Prime] {x y : R1Quot p}
    (hx : InR1Layer p M x) (hy : InR1Layer p M y) : InR1Layer p M (x + y) := by
  intro q hq1 hne
  rw [r1Coeff_add] at hne
  by_cases hx0 : r1Coeff p q hq1 x = 0
  · rw [hx0, zero_add] at hne; exact hy q hq1 hne
  · exact hx q hq1 hx0

theorem inR1Layer_mul (p M : ℕ) [Fact p.Prime] {x y : R1Quot p}
    (hx : InR1Layer p M x) (hy : InR1Layer p M y) : InR1Layer p M (x * y) := by
  induction x using Quotient.inductionOn' with
  | h fx =>
    induction y using Quotient.inductionOn' with
    | h fy =>
      have hfx_in : InR1 p fx.1 := fx.2
      have hfy_in : InR1 p fy.1 := fy.2
      have h1 : Quotient.mk'' fx = mkR1 p fx.1 hfx_in := rfl
      have h2 : Quotient.mk'' fy = mkR1 p fy.1 hfy_in := rfl
      rw [h1] at hx ⊢; rw [h2] at hy ⊢
      intro q hq1 hne
      rw [← mkR1_mul, r1Coeff_mkR1, HahnSeries.coeff_mul] at hne
      obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finset.mem_antidiagonal] at ht
      have ht1_lt1 : t.1 < 1 := by linarith [(hfy_in.1 t.2 ht.2.1).1, ht.2.2]
      have ht2_lt1 : t.2 < 1 := by linarith [(hfx_in.1 t.1 ht.1).1, ht.2.2]
      obtain ⟨r₁, hr₁⟩ := hx t.1 ht1_lt1 (by rw [r1Coeff_mkR1]; exact mem_supp.mp ht.1)
      obtain ⟨r₂, hr₂⟩ := hy t.2 ht2_lt1 (by rw [r1Coeff_mkR1]; exact mem_supp.mp ht.2.1)
      refine ⟨r₁ + r₂, ?_⟩
      rw [← ht.2.2, hr₁, hr₂]; push_cast; ring

theorem inR1Layer_pow (p M : ℕ) [Fact p.Prime] {x : R1Quot p} (hx : InR1Layer p M x) (k : ℕ) :
    InR1Layer p M (x ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]; intro q hq1 hne
    have h1 : (1 : R1Quot p) = mkR1 p 1 (inR1_one p) := rfl
    rw [h1, r1Coeff_mkR1] at hne
    change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff q ≠ 0 at hne
    rw [HahnSeries.coeff_single] at hne
    split_ifs at hne with h0
    · exact ⟨0, by rw [h0]; simp⟩
    · exact (hne rfl).elim
  | succ k ih => rw [pow_succ]; exact inR1Layer_mul p M ih hx

theorem inR1Layer_mono (p : ℕ) [Fact p.Prime] {M₁ M₂ : ℕ} (hle : M₁ ≤ M₂) {x : R1Quot p}
    (hx : InR1Layer p M₁ x) : InR1Layer p M₂ x := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  intro q hq1 hne
  obtain ⟨r, rfl⟩ := hx q hq1 hne
  refine ⟨r * p ^ (M₂ - M₁), ?_⟩
  have hpow : (p : ℚ) ^ M₂ = (p : ℚ) ^ M₁ * (p : ℚ) ^ (M₂ - M₁) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  push_cast; rw [hpow]
  field_simp [(pow_pos hp_pos M₁).ne', (pow_pos hp_pos (M₂ - M₁)).ne']

theorem inR1Layer_monom (p M r : ℕ) [Fact p.Prime] :
    InR1Layer p M (monomR1 p ((r : ℚ) / (p : ℚ) ^ M) (by positivity) ⟨r, M, by simp⟩) := by
  intro q hq1 hne
  unfold monomR1 at hne
  rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single] at hne
  split_ifs at hne with heq
  · exact ⟨r, heq⟩
  · exact (hne rfl).elim

/-- Every element of `R1Quot p` lies in some finite layer `InR1Layer p M`. -/
theorem exists_inR1Layer (p : ℕ) [Fact p.Prime] (x : R1Quot p) :
    ∃ M : ℕ, InR1Layer p M x := by
  induction x using Quotient.inductionOn' with
  | h f =>
    have hf_in : InR1 p f.1 := f.2
    have hmk : Quotient.mk'' f = mkR1 p f.1 hf_in := rfl
    rw [hmk]
    classical
    let S := hf_in.2.toFinset.filter (fun q => q < 1)
    have hfin : ∀ T : Finset ℚ, (∀ q ∈ T, 0 ≤ q ∧ IsZInvP p q) →
        ∃ M : ℕ, ∀ q ∈ T, ∃ r : ℕ, q = (r : ℚ) / (p : ℚ) ^ M := by
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
      intro T; induction T using Finset.induction_on with
      | empty => intro _; exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
      | insert a T ha ih =>
        intro hT
        obtain ⟨M₁, hM₁⟩ := ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
        have ha_mem := hT a (Finset.mem_insert_self a T)
        obtain ⟨ra, Ma, ha_eq⟩ := exists_nat_div_pow_of_nonneg_isZInvP p ha_mem.1 ha_mem.2
        let M := max M₁ Ma
        refine ⟨M, fun q hq => ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hqT
        · refine ⟨ra * p ^ (M - Ma), ?_⟩
          have hpow : (p : ℚ) ^ M = (p : ℚ) ^ Ma * (p : ℚ) ^ (M - Ma) := by
            rw [← pow_add, Nat.add_sub_cancel' (le_max_right M₁ Ma)]
          rw [ha_eq]; push_cast; rw [hpow]
          field_simp [(pow_pos hp_pos Ma).ne', (pow_pos hp_pos (M - Ma)).ne']
        · obtain ⟨rq, hq_eq⟩ := hM₁ q hqT
          refine ⟨rq * p ^ (M - M₁), ?_⟩
          have hpow : (p : ℚ) ^ M = (p : ℚ) ^ M₁ * (p : ℚ) ^ (M - M₁) := by
            rw [← pow_add, Nat.add_sub_cancel' (le_max_left M₁ Ma)]
          rw [hq_eq]; push_cast; rw [hpow]
          field_simp [(pow_pos hp_pos M₁).ne', (pow_pos hp_pos (M - M₁)).ne']
    obtain ⟨M, hM⟩ := hfin S (fun q hq => hf_in.1 q (hf_in.2.mem_toFinset.mp (Finset.mem_filter.mp hq).1))
    refine ⟨M, fun q hq1 hne => ?_⟩
    rw [r1Coeff_mkR1] at hne
    exact hM q (Finset.mem_filter.mpr ⟨hf_in.2.mem_toFinset.mpr (mem_supp.mpr hne), hq1⟩)

/-- Explicit polynomial expansion of any element in `InR1Layer p M` in powers of $t^{1/p^M}$. -/
theorem eq_sum_of_inR1Layer (p M : ℕ) [Fact p.Prime] {x : R1Quot p} (hx : InR1Layer p M x) :
    x = ∑ r : Fin (p ^ M),
      mkScalar p (r1Coeff p ((r : ℚ) / (p : ℚ) ^ M) (by
        have hp_pos : (0 : ℚ) < (p : ℚ) ^ M := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) M
        rw [div_lt_one hp_pos]; exact_mod_cast r.isLt) x) *
      monomR1 p ((1 : ℚ) / (p : ℚ) ^ M) (by positivity) (isZInvP_inv_pow' p M) ^ (r : ℕ) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) ^ M := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) M
  apply r1Quot_ext_coeff p
  intro q hq1
  rw [r1Coeff_sum]
  by_cases hx0 : r1Coeff p q hq1 x = 0
  · rw [hx0]; symm; apply Finset.sum_eq_zero; intro r _
    rw [r1Coeff_mkScalar_mul, monomR1_pow', monomR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single]
    split_ifs with heq
    · have hrq : (r : ℚ) / (p : ℚ) ^ M = q := by rw [heq]; ring
      have hcoeff : r1Coeff p ((r : ℚ) / (p : ℚ) ^ M) (by
        rw [div_lt_one hp_pos]; exact_mod_cast r.isLt) x = r1Coeff p q hq1 x := by
        congr 1
      rw [hcoeff, hx0, zero_mul]
    · rw [mul_zero]
  · obtain ⟨r, rfl⟩ := hx q hq1 hx0
    have hr_lt : r < p ^ M := by
      have : (r : ℚ) < (p : ℚ) ^ M := (div_lt_one hp_pos).mp hq1
      exact_mod_cast this
    rw [Finset.sum_eq_single (⟨r, hr_lt⟩ : Fin (p ^ M))]
    · rw [r1Coeff_mkScalar_mul, monomR1_pow', monomR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single,
        ite_eq_left (by ring), mul_one]
    · intro r' _ hne
      rw [r1Coeff_mkScalar_mul, monomR1_pow', monomR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single,
        ite_eq_right, mul_zero]
      intro heq
      apply hne; apply Fin.ext
      have h1 : ((r' : ℕ) : ℚ) / (p : ℚ) ^ M = (r : ℚ) / (p : ℚ) ^ M := by linarith [show ((r' : ℕ) : ℚ) * (1 / (p : ℚ) ^ M) = ((r' : ℕ) : ℚ) / (p : ℚ) ^ M by ring]
      have h2 : ((r' : ℕ) : ℚ) = (r : ℚ) := by
        have := congrArg (· * (p : ℚ) ^ M) h1
        rwa [div_mul_cancel₀ _ hp_pos.ne', div_mul_cancel₀ _ hp_pos.ne'] at this
      exact_mod_cast h2
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- **TARGET 1A — EQUAL-CHARACTERISTIC APF TOWER STRUCTURE (`APFTowerRing`):**
Models any directed union $R = \bigcup_{K \in \mathbb{N}} S_K$ of subrings $S_K \simeq+* R_1$
(such as $R_{\mathrm{half}} = \bigcup_K R(M_K)$ or $R(L^{\mathrm{elem}\text{-}p})$) satisfying the
exact equal-characteristic Fontaine–Wintenberger $p$-th-power conductor-extraction law:
1. `pi_pow_p`: $\pi_{K+1}^p = \pi_K$ literally in $R$ (coming from $\pi_K = \pi_{K+1}^p + \Delta_{K+1}$
   with $v_t(\Delta_{K+1}) \ge 1$);
2. `apf_step`: for a uniform rational gap $\varepsilon > 0$ and all $K \ge 0$, $n \ge 1$, the
   fractional-root difference $\pi_K^{1/p^n} - \pi_{K+1}^{1/p^{n-1}}$ lies in $S_{K+1}$ at layer
   $K + 1 + n$ with valuation $\ge (1/p^K + \varepsilon) / p^n$. -/
structure APFTowerRing (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] where
  sub : ℕ → Subring R
  mono : ∀ K : ℕ, sub K ≤ sub (K + 1)
  cover : ∀ x : R, ∃ K : ℕ, x ∈ sub K
  iso : ∀ K : ℕ, R1Quot p ≃+* sub K
  ε : ℚ
  hε : 0 < ε
  pi_pow_p : ∀ K : ℕ,
    ((iso (K + 1) (monomR1 p ((1 : ℚ) / (p : ℚ) ^ (K + 1)) (by positivity)
        (isZInvP_inv_pow' p (K + 1)))).1) ^ p =
    (iso K (monomR1 p ((1 : ℚ) / (p : ℚ) ^ K) (by positivity) (isZInvP_inv_pow' p K))).1
  apf_step : ∀ (K n : ℕ), 1 ≤ n →
    ∃ d : R1Quot p,
      InR1Layer p (K + 1 + n) d ∧
      R1ValGe p (((1 : ℚ) / (p : ℚ) ^ K + ε) / (p : ℚ) ^ n) d ∧
      (iso K (monomR1 p ((1 : ℚ) / (p : ℚ) ^ (K + n)) (by positivity)
        (isZInvP_inv_pow' p (K + n)))).1 =
      (iso (K + 1) (monomR1 p ((1 : ℚ) / (p : ℚ) ^ (K + n)) (by positivity)
        (isZInvP_inv_pow' p (K + n)))).1 +
      (iso (K + 1) d).1

/-- Canonical tower generator $\pi_K := \mathrm{iso}_K(t^{1/p^K}) \in R$. -/
def APFTowerRing.pi {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (T : APFTowerRing p R) (K : ℕ) : R :=
  (T.iso K (monomR1 p ((1 : ℚ) / (p : ℚ) ^ K) (by positivity) (isZInvP_inv_pow' p K))).1

private theorem APFTowerRing.pi_zero {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (T : APFTowerRing p R) : T.pi 0 = 0 := by
  unfold APFTowerRing.pi
  have h0 : monomR1 p ((1 : ℚ) / (p : ℚ) ^ 0) (by positivity) (isZInvP_inv_pow' p 0) = 0 := by
    apply monomR1_eq_zero_of_ge_one'; norm_num
  rw [h0, map_zero]; rfl

private theorem APFTowerRing.pi_pow_iter {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (T : APFTowerRing p R) (K k : ℕ) : T.pi (K + k) ^ (p ^ k) = T.pi K := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show K + (k + 1) = (K + k) + 1 by omega, pow_succ', pow_mul]
    have hstep : T.pi (K + k + 1) ^ p = T.pi (K + k) := T.pi_pow_p (K + k)
    rw [hstep, ih]

private theorem APFTowerRing.pi_pow_wellDef {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (T : APFTowerRing p R) {a₁ n₁ a₂ n₂ : ℕ}
    (heq : (a₁ : ℚ) / (p : ℚ) ^ n₁ = (a₂ : ℚ) / (p : ℚ) ^ n₂) :
    T.pi n₁ ^ a₁ = T.pi n₂ ^ a₂ := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hle_case : ∀ a b n m : ℕ, n ≤ m → (a : ℚ) / (p : ℚ) ^ n = (b : ℚ) / (p : ℚ) ^ m →
      T.pi n ^ a = T.pi m ^ b := by
    intro a b n m hnm hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hb : b = a * p ^ k := by
      have h1 : (a : ℚ) * (p : ℚ) ^ k = (b : ℚ) := by
        have hm := congrArg (· * (p : ℚ) ^ (n + k)) hq
        rw [div_mul_cancel₀ _ (pow_pos hp_pos (n + k)).ne', pow_add,
          ← mul_assoc, div_mul_cancel₀ _ (pow_pos hp_pos n).ne'] at hm
        exact hm
      exact_mod_cast h1.symm
    rw [hb, mul_comm, pow_mul, T.pi_pow_iter]
  rcases le_total n₁ n₂ with h | h
  · exact hle_case a₁ a₂ n₁ n₂ h heq
  · exact (hle_case a₂ a₁ n₂ n₁ h heq.symm).symm

private def APFTowerRing.monomImg {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (T : APFTowerRing p R) (q : ℚ) : R := by
  classical
  exact if h : ∃ an : ℕ × ℕ, q = (an.1 : ℚ) / (p : ℚ) ^ an.2 then
    T.pi (Classical.choose h).2 ^ (Classical.choose h).1
  else 0

private theorem APFTowerRing.monomImg_eq {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (T : APFTowerRing p R) (a n : ℕ) :
    T.monomImg ((a : ℚ) / (p : ℚ) ^ n) = T.pi n ^ a := by
  classical
  have hex : ∃ an : ℕ × ℕ, (a : ℚ) / (p : ℚ) ^ n = (an.1 : ℚ) / (p : ℚ) ^ an.2 := ⟨(a, n), rfl⟩
  unfold APFTowerRing.monomImg
  simp only [hex, ↓reduceDIte]
  exact T.pi_pow_wellDef (Classical.choose_spec hex).symm

private theorem APFTowerRing.monomImg_zero {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (T : APFTowerRing p R) : T.monomImg 0 = 1 := by
  have h := T.monomImg_eq 0 0
  simp only [Nat.cast_zero, pow_zero, div_one] at h
  exact h

private theorem APFTowerRing.monomImg_ge_one {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (T : APFTowerRing p R) {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP p q) (hq1 : 1 ≤ q) :
    T.monomImg q = 0 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨a, n, rfl⟩ := exists_nat_div_pow_of_nonneg_isZInvP p hq0 hqp
  rw [T.monomImg_eq]
  have hge : p ^ n ≤ a := by
    have : (p : ℚ) ^ n ≤ (a : ℚ) := by
      have hm := mul_le_mul_of_nonneg_right hq1 (pow_pos hp_pos n).le
      rwa [one_mul, div_mul_cancel₀ _ (pow_pos hp_pos n).ne'] at hm
    exact_mod_cast this
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
  rw [pow_add, show T.pi n ^ p ^ n = T.pi 0 from by simpa using T.pi_pow_iter 0 n,
    T.pi_zero, zero_mul]

private theorem APFTowerRing.monomImg_add {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (T : APFTowerRing p R) {q₁ q₂ : ℚ}
    (h10 : 0 ≤ q₁) (h1p : IsZInvP p q₁) (h20 : 0 ≤ q₂) (h2p : IsZInvP p q₂) :
    T.monomImg (q₁ + q₂) = T.monomImg q₁ * T.monomImg q₂ := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨a₁, n₁, rfl⟩ := exists_nat_div_pow_of_nonneg_isZInvP p h10 h1p
  obtain ⟨a₂, n₂, rfl⟩ := exists_nat_div_pow_of_nonneg_isZInvP p h20 h2p
  let N := max n₁ n₂
  have hq1 : (a₁ : ℚ) / (p : ℚ) ^ n₁ = ((a₁ * p ^ (N - n₁) : ℕ) : ℚ) / (p : ℚ) ^ N := by
    have hpow : (p : ℚ) ^ N = (p : ℚ) ^ n₁ * (p : ℚ) ^ (N - n₁) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_max_left _ _)]
    push_cast; rw [hpow]; field_simp [(pow_pos hp_pos n₁).ne', (pow_pos hp_pos (N - n₁)).ne']
  have hq2 : (a₂ : ℚ) / (p : ℚ) ^ n₂ = ((a₂ * p ^ (N - n₂) : ℕ) : ℚ) / (p : ℚ) ^ N := by
    have hpow : (p : ℚ) ^ N = (p : ℚ) ^ n₂ * (p : ℚ) ^ (N - n₂) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_max_right _ _)]
    push_cast; rw [hpow]; field_simp [(pow_pos hp_pos n₂).ne', (pow_pos hp_pos (N - n₂)).ne']
  rw [hq1, hq2, ← add_div, ← Nat.cast_add, T.monomImg_eq, T.monomImg_eq, T.monomImg_eq, pow_add]

private theorem APFTowerRing.charP_R {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (T : APFTowerRing p R) : CharP R p := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  refine ⟨fun n => ?_⟩
  have hcast : ((n : R1Quot p)) = 0 ↔ (n : R) = 0 := by
    have hmap : (T.iso 0 (n : R1Quot p)).1 = (n : R) := by
      rw [map_natCast]; exact SubringClass.coe_natCast (T.sub 0) n
    constructor
    · intro h0; rw [← hmap, h0, map_zero]; rfl
    · intro h0
      have hsub : T.iso 0 (n : R1Quot p) = 0 := Subtype.ext (by rw [hmap, h0]; rfl)
      exact (map_eq_zero_iff (T.iso 0) (T.iso 0).injective).mp hsub
  rw [← hcast]
  exact CharP.cast_eq_zero_iff (R1Quot p) p n

/-- Canonical ring homomorphism $\Phi_T : R_1 \to R$ sending $t^{1/p^K} \mapsto \pi_K \in S_K \subset R$. -/
def APFTowerRing.toRingHom {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (T : APFTowerRing p R) : R1Quot p →+* R := by
  classical
  have hchar : CharP R p := T.charP_R
  have hcast_add (a b : ZMod p) : (((a + b).val : ℕ) : R) = ((a.val : ℕ) : R) + ((b.val : ℕ) : R) := by
    have h1 : (((a + b).val : ℕ) : R1Quot p) = ((a.val : ℕ) : R1Quot p) + ((b.val : ℕ) : R1Quot p) := by
      rw [mkScalar_zmod_val', mkScalar_zmod_val', mkScalar_zmod_val', mkScalar_add]
    have hmap := congrArg (fun x => (T.iso 0 x).1) h1
    simp only [map_add, map_natCast, Subring.coe_add, SubringClass.coe_natCast] at hmap
    exact hmap
  have hcast_mul (a b : ZMod p) : (((a * b).val : ℕ) : R) = ((a.val : ℕ) : R) * ((b.val : ℕ) : R) := by
    have h1 : (((a * b).val : ℕ) : R1Quot p) = ((a.val : ℕ) : R1Quot p) * ((b.val : ℕ) : R1Quot p) := by
      rw [mkScalar_zmod_val', mkScalar_zmod_val', mkScalar_zmod_val', mkScalar_mul]
    have hmap := congrArg (fun x => (T.iso 0 x).1) h1
    simp only [map_mul, map_natCast, Subring.coe_mul, SubringClass.coe_natCast] at hmap
    exact hmap
  have hcast_one : (((1 : ZMod p).val : ℕ) : R) = 1 := by
    have h1 : (((1 : ZMod p).val : ℕ) : R1Quot p) = 1 := by rw [mkScalar_zmod_val', mkScalar_one]
    have hmap := congrArg (fun x => (T.iso 0 x).1) h1
    simp only [map_natCast, map_one, SubringClass.coe_natCast, OneMemClass.coe_one] at hmap
    exact hmap
  have hcast_sum (s : Finset ℚ) (g : ℚ → ZMod p) :
      ((((∑ i ∈ s, g i).val : ℕ)) : R) = ∑ i ∈ s, ((g i).val : R) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hcast_add, ih]
  let subHom : R1Subring p →+* R :=
    { toFun := fun f => ∑ q ∈ f.2.2.toFinset, ((f.1.coeff q).val : R) * T.monomImg q
      map_zero' := by simp
      map_one' := by
        have h1 : (1 : R1Subring p).1 = HahnSeries.single (0 : ℚ) (1 : ZMod p) := rfl
        have hsupp : (1 : R1Subring p).2.2.toFinset = {0} := by
          ext q; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, mem_supp, h1,
            HahnSeries.coeff_single]
          by_cases h : 0 = q
          · subst h; simp
          · simp [Ne.symm h]
        rw [hsupp, Finset.sum_singleton, h1, HahnSeries.coeff_single_same, hcast_one,
          T.monomImg_zero, one_mul]
      map_add' := fun a b => by
        let S := a.2.2.toFinset ∪ b.2.2.toFinset
        have hS (f : R1Subring p) (hf : f.2.2.toFinset ⊆ S) :
            ∑ q ∈ f.2.2.toFinset, ((f.1.coeff q).val : R) * T.monomImg q =
              ∑ q ∈ S, ((f.1.coeff q).val : R) * T.monomImg q := by
          apply Finset.sum_subset hf; intro q _ hnot
          rw [Set.Finite.mem_toFinset, mem_supp, not_not] at hnot
          rw [hnot]; simp
        have hab_sub : (a + b).2.2.toFinset ⊆ S := by
          intro q hq
          rw [Set.Finite.mem_toFinset, mem_supp] at hq
          change (a.1 + b.1).coeff q ≠ 0 at hq
          rw [HahnSeries.coeff_add] at hq
          by_cases ha : a.1.coeff q = 0
          · rw [ha, zero_add] at hq
            exact Finset.mem_union_right _ (b.2.2.mem_toFinset.mpr (mem_supp.mpr hq))
          · exact Finset.mem_union_left _ (a.2.2.mem_toFinset.mpr (mem_supp.mpr ha))
        rw [hS (a + b) hab_sub, hS a Finset.subset_union_left, hS b Finset.subset_union_right,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro q _
        change (((a.1 + b.1).coeff q).val : R) * T.monomImg q = _
        rw [HahnSeries.coeff_add, hcast_add, add_mul]
      map_mul' := fun a b => by
        let Sa := a.2.2.toFinset
        let Sb := b.2.2.toFinset
        let Sab := (a * b).2.2.toFinset
        let S := Sa.image₂ (· + ·) Sb
        have hsub : Sab ⊆ S := by
          intro q hq
          rw [Set.Finite.mem_toFinset, mem_supp] at hq
          change (a.1 * b.1).coeff q ≠ 0 at hq
          rw [HahnSeries.coeff_mul] at hq
          obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
          rw [Finset.mem_antidiagonal] at ht
          exact Finset.mem_image₂.mpr
            ⟨t.1, a.2.2.mem_toFinset.mpr ht.1, t.2, b.2.2.mem_toFinset.mpr ht.2.1, ht.2.2⟩
        have hlhs : ∑ q ∈ Sab, (((a * b).1.coeff q).val : R) * T.monomImg q =
            ∑ q ∈ S, (((a * b).1.coeff q).val : R) * T.monomImg q := by
          apply Finset.sum_subset hsub; intro q _ hnot
          rw [Set.Finite.mem_toFinset, mem_supp, not_not] at hnot
          rw [hnot]; simp
        rw [hlhs, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hterm (q : ℚ) :
            (((a * b).1.coeff q).val : R) * T.monomImg q =
              ∑ p₁ ∈ Sa, ∑ p₂ ∈ Sb, if p₁ + p₂ = q then
                (((a.1.coeff p₁).val : R) * T.monomImg p₁) *
                  (((b.1.coeff p₂).val : R) * T.monomImg p₂) else 0 := by
          change (((a.1 * b.1).coeff q).val : R) * T.monomImg q = _
          rw [HahnSeries.coeff_mul]
          have hanti : ∑ t ∈ Finset.antidiagonal a.1.isPWO_support b.1.isPWO_support q,
                a.1.coeff t.1 * b.1.coeff t.2 =
              ∑ p₁ ∈ Sa, ∑ p₂ ∈ Sb, if p₁ + p₂ = q then a.1.coeff p₁ * b.1.coeff p₂ else 0 := by
            rw [← Finset.sum_product', ← Finset.sum_filter]
            apply Finset.sum_congr
            · ext t
              simp only [Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_product,
                Sa, Sb, Set.Finite.mem_toFinset]
              exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
            · intro _ _; rfl
          rw [hanti, hcast_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro p₁ hp₁
          rw [hcast_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro p₂ hp₂
          split_ifs with heq
          · subst heq
            have h1 := a.2.1 p₁ (a.2.2.mem_toFinset.mp hp₁)
            have h2 := b.2.1 p₂ (b.2.2.mem_toFinset.mp hp₂)
            rw [hcast_mul, T.monomImg_add h1.1 h1.2 h2.1 h2.2]; ring
          · simp
        simp_rw [hterm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p₁ hp₁
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p₂ hp₂
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image₂.mpr ⟨p₁, hp₁, p₂, hp₂, rfl⟩)] }
  exact Ideal.Quotient.lift (R1TruncIdeal p) subHom (by
    intro f hf
    dsimp only [subHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    apply Finset.sum_eq_zero; intro q hq
    have hmem := f.2.2.mem_toFinset.mp hq
    have hge1 : 1 ≤ q := by
      by_contra hlt; exact (mem_supp.mp hmem) (hf q (not_le.mp hlt))
    rw [T.monomImg_ge_one (f.2.1 q hmem).1 (f.2.1 q hmem).2 hge1, mul_zero])

theorem APFTowerRing.toRingHom_monom {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (T : APFTowerRing p R) {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP p q) :
    T.toRingHom (monomR1 p q hq0 hqp) = T.monomImg q := by
  classical
  unfold APFTowerRing.toRingHom monomR1 mkR1
  rw [Ideal.Quotient.lift_mk]
  dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hsupp : (inR1_single hq0 hqp (1 : ZMod p)).2.toFinset = {q} := by
    ext r; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, mem_supp,
      HahnSeries.coeff_single]
    by_cases h : q = r
    · subst h; simp
    · simp [Ne.symm h]
  rw [hsupp, Finset.sum_singleton, tQ, HahnSeries.coeff_single_same]
  have h1 : (((1 : ZMod p).val : ℕ) : R) = 1 := by
    have h1' : (((1 : ZMod p).val : ℕ) : R1Quot p) = 1 := by rw [mkScalar_zmod_val', mkScalar_one]
    have hmap := congrArg (fun x => (T.iso 0 x).1) h1'
    simp only [map_natCast, map_one, SubringClass.coe_natCast, OneMemClass.coe_one] at hmap
    exact hmap
  rw [h1, one_mul]

private theorem subring_coe_finset_sum {R : Type*} [CommRing R] (S : Subring R)
    {ι : Type*} (s : Finset ι) (g : ι → S) :
    ((∑ i ∈ s, g i : S) : R) = ∑ i ∈ s, (g i : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Subring.coe_add, ih]

/-- On every finite layer `InR1Layer p K`, `T.toRingHom` literally agrees with `(T.iso K ·).1`! -/
theorem APFTowerRing.toRingHom_eq_iso_of_inLayer {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (T : APFTowerRing p R) {K : ℕ} {x : R1Quot p} (hx : InR1Layer p K x) :
    T.toRingHom x = (T.iso K x).1 := by
  rw [eq_sum_of_inR1Layer p K hx, map_sum, map_sum]
  change ∑ r : Fin (p ^ K), _ = ((∑ r : Fin (p ^ K), _ : T.sub K) : R)
  rw [subring_coe_finset_sum]
  apply Finset.sum_congr rfl; intro r _
  rw [map_mul, map_pow, map_mul, map_pow, Subring.coe_mul, SubmonoidClass.coe_pow]
  have hsc (c : ZMod p) : T.toRingHom (mkScalar p c) = (T.iso K (mkScalar p c)).1 := by
    rw [← mkScalar_zmod_val' p c, map_natCast, map_natCast, SubringClass.coe_natCast]
  have hmon : T.toRingHom (monomR1 p ((1 : ℚ) / (p : ℚ) ^ K) (by positivity) (isZInvP_inv_pow' p K)) =
      (T.iso K (monomR1 p ((1 : ℚ) / (p : ℚ) ^ K) (by positivity) (isZInvP_inv_pow' p K))).1 := by
    rw [T.toRingHom_monom]
    have h1 := T.monomImg_eq 1 K
    simp only [Nat.cast_one, pow_one] at h1
    exact h1
  rw [hsc, hmon]

/-- **TARGET 1A — FLAGSHIP THEOREM 1.1 (Equal-Characteristic APF Truncation-Ring Collapse):**
For EVERY prime $p \ge 2$ and EVERY APF tower ring `T : APFTowerRing p R`, the canonical map
`T.toRingHom : R1Quot p →+* R` is a **BIJECTIVE RING ISOMORPHISM** `R1Quot p ≃+* R`!
In particular, EVERY strictly APF wild $p$-tower over $\mathbb{F}_p((t))$ with residue field
$\mathbb{F}_p$ (including $R_{\mathrm{half}}$ and $R(L^{\mathrm{elem}\text{-}p})$!) collapses
literally to $R_1$ as a ring! -/
def apfTowerRingEquiv {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (T : APFTowerRing p R) : R1Quot p ≃+* R := by
  have hinj : Function.Injective T.toRingHom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨K, hK⟩ := exists_inR1Layer p x
    rw [T.toRingHom_eq_iso_of_inLayer hK] at hx
    have hsub : T.iso K x = 0 := Subtype.ext hx
    exact (map_eq_zero_iff (T.iso K) (T.iso K).injective).mp hsub
  have hsurj : Function.Surjective T.toRingHom := by
    -- Outer strong induction on root depth `n`: for ALL `K`, every `x` in `InR1Layer p (K + n)`
    -- maps via `T.iso K` into `Set.range T.toRingHom`!
    have hmain : ∀ n : ℕ, ∀ (K : ℕ) (x : R1Quot p), InR1Layer p (K + n) x →
        ∃ y : R1Quot p, T.toRingHom y = (T.iso K x).1 := by
      intro n; induction n with
      | zero =>
        intro K x hx
        exact ⟨x, T.toRingHom_eq_iso_of_inLayer (by simpa using hx)⟩
      | succ n ih =>
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
        have hstep_pos : 0 < T.ε / (p : ℚ) ^ (n + 1) := div_pos T.hε (pow_pos hp_pos (n + 1))
        -- Inner descending valuation induction on `steps : ℕ`!
        have hsteps : ∀ steps : ℕ, ∀ (K : ℕ) (x : R1Quot p),
            InR1Layer p (K + (n + 1)) x →
            R1ValGe p (1 - (steps : ℚ) * (T.ε / (p : ℚ) ^ (n + 1))) x →
            ∃ y : R1Quot p, T.toRingHom y = (T.iso K x).1 := by
          intro steps; induction steps with
          | zero =>
            intro K x _ hval
            simp only [Nat.cast_zero, zero_mul, sub_zero] at hval
            have hx0 : x = 0 := (r1ValGe_one_iff_eq_zero p).mp hval
            exact ⟨0, by rw [hx0, map_zero, map_zero]; rfl⟩
          | succ s ihs =>
            intro K x hlay hval
            let V : ℚ := 1 - ((s + 1 : ℕ) : ℚ) * (T.ε / (p : ℚ) ^ (n + 1))
            -- Expand `x = ∑ r : Fin (p^(K+n+1)), c_r * (t^{1/p^{K+n+1}})^r`
            -- and show every nonzero summand lies in `Set.range T.toRingHom`!
            have hmem_sum : ∀ (S : Finset (Fin (p ^ (K + (n + 1))))) (g : Fin (p ^ (K + (n + 1))) → R),
                (∀ r ∈ S, ∃ y : R1Quot p, T.toRingHom y = g r) →
                ∃ y : R1Quot p, T.toRingHom y = ∑ r ∈ S, g r := by
              classical
              intro S g hS; induction S using Finset.induction_on with
              | empty => exact ⟨0, by simp⟩
              | insert a S ha ihS =>
                obtain ⟨y₁, hy₁⟩ := hS a (Finset.mem_insert_self a S)
                obtain ⟨y₂, hy₂⟩ := ihS (fun r hr => hS r (Finset.mem_insert_of_mem hr))
                exact ⟨y₁ + y₂, by rw [Finset.sum_insert ha, map_add, hy₁, hy₂]⟩
            rw [eq_sum_of_inR1Layer p (K + (n + 1)) hlay, map_sum]
            change ∃ y : R1Quot p, T.toRingHom y = ((∑ r : Fin (p ^ (K + (n + 1))), _ : T.sub K) : R)
            rw [subring_coe_finset_sum]
            apply hmem_sum
            intro r _
            let hr1 : ((r : ℕ) : ℚ) / (p : ℚ) ^ (K + (n + 1)) < 1 := by
              rw [div_lt_one (pow_pos hp_pos _)]; exact_mod_cast r.isLt
            let cr : ZMod p := r1Coeff p (((r : ℕ) : ℚ) / (p : ℚ) ^ (K + (n + 1))) hr1 x
            by_cases hcr : cr = 0
            · refine ⟨0, ?_⟩
              change T.toRingHom 0 = (T.iso K (mkScalar p cr * _)).1
              rw [hcr, mkScalar_zero, zero_mul, map_zero, map_zero]; rfl
            · -- Since `cr ≠ 0`, `r / p^{K+n+1} ≥ V`!
              have hr_ge : V ≤ ((r : ℕ) : ℚ) / (p : ℚ) ^ (K + (n + 1)) := by
                by_contra hlt
                exact hcr (hval _ hr1 (not_le.mp hlt))
              -- Use `T.apf_step K (n + 1)` to replace `gen K (n + 1) = gen (K + 1) n + iso (K + 1) d`!
              obtain ⟨d, hd_lay, hd_val, hd_eq⟩ := T.apf_step K (n + 1) (by omega)
              let g_next : R1Quot p := monomR1 p ((1 : ℚ) / (p : ℚ) ^ (K + (n + 1))) (by positivity)
                (isZInvP_inv_pow' p (K + (n + 1)))
              have hpow_eq : (T.iso K (g_next ^ (r : ℕ))).1 =
                  ((T.iso (K + 1) g_next).1 + (T.iso (K + 1) d).1) ^ (r : ℕ) := by
                rw [map_pow, SubmonoidClass.coe_pow, hd_eq]
              have hbin : ((T.iso (K + 1) g_next).1 + (T.iso (K + 1) d).1) ^ (r : ℕ) =
                  ∑ j ∈ Finset.range ((r : ℕ) + 1),
                    (((r : ℕ).choose j : ℕ) : R) *
                      (T.iso (K + 1) (g_next ^ ((r : ℕ) - j) * d ^ j)).1 := by
                rw [add_comm, add_pow]
                apply Finset.sum_congr rfl; intro j _
                rw [map_mul, map_pow, map_pow, Subring.coe_mul, SubmonoidClass.coe_pow,
                  SubmonoidClass.coe_pow]; ring
              -- Show EVERY binomial summand `j ∈ range (r + 1)` lies in `Set.range T.toRingHom`!
              have hbin_mem : ∀ j ∈ Finset.range ((r : ℕ) + 1),
                  ∃ y : R1Quot p, T.toRingHom y =
                    (((r : ℕ).choose j : ℕ) : R) *
                      (T.iso (K + 1) (g_next ^ ((r : ℕ) - j) * d ^ j)).1 := by
                intro j hj
                have hj_le : j ≤ (r : ℕ) := by have := Finset.mem_range.mp hj; omega
                have hinner : ∃ y : R1Quot p, T.toRingHom y =
                    (T.iso (K + 1) (g_next ^ ((r : ℕ) - j) * d ^ j)).1 := by
                  rcases eq_or_ne j 0 with rfl | hj0
                  · -- `j = 0`: `g_next ^ r` lies in `InR1Layer p ((K + 1) + n)`! Apply outer IH `ih`!
                    rw [Nat.sub_zero, pow_zero, mul_one]
                    apply ih (K + 1)
                    have hlay_g : InR1Layer p ((K + 1) + n) g_next := by
                      have heqK : (K + 1) + n = K + (n + 1) := by omega
                      rw [heqK]; dsimp only [g_next]
                      simpa using inR1Layer_monom p (K + (n + 1)) 1
                    exact inR1Layer_pow p ((K + 1) + n) hlay_g (r : ℕ)
                  · -- `j ≥ 1`: apply inner IH `ihs` at stage `K + 1`!
                    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
                    apply ihs (K + 1)
                    · -- Layer check: `g_next ^ (r - j) * d ^ j` lies in `InR1Layer p ((K + 1) + (n + 1))`!
                      have hlay_g : InR1Layer p ((K + 1) + (n + 1)) g_next := by
                        apply inR1Layer_mono p (by omega : K + (n + 1) ≤ (K + 1) + (n + 1))
                        dsimp only [g_next]; simpa using inR1Layer_monom p (K + (n + 1)) 1
                      exact inR1Layer_mul p _ (inR1Layer_pow p _ hlay_g _)
                        (inR1Layer_pow p _ hd_lay j)
                    · -- Valuation check: `(r - j)/p^{K+n+1} + j*(1/p^K + ε)/p^{n+1} ≥ 1 - s*(ε/p^{n+1})`!
                      have hval_g : R1ValGe p ((((r : ℕ) - j : ℕ) : ℚ) / (p : ℚ) ^ (K + (n + 1)))
                          (g_next ^ ((r : ℕ) - j)) := by
                        dsimp only [g_next]; rw [monomR1_pow']
                        intro q hq1 hqlt; rw [monomR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single,
                          ite_eq_right]
                        intro heq; rw [heq] at hqlt
                        have : (((r : ℕ) - j : ℕ) : ℚ) * (1 / (p : ℚ) ^ (K + (n + 1))) =
                            (((r : ℕ) - j : ℕ) : ℚ) / (p : ℚ) ^ (K + (n + 1)) := by ring
                        linarith
                      have hval_d : ∀ m : ℕ, R1ValGe p
                          ((m : ℚ) * (((1 : ℚ) / (p : ℚ) ^ K + T.ε) / (p : ℚ) ^ (n + 1))) (d ^ m) := by
                        intro m; induction m with
                        | zero => simp [r1ValGe_zero_all]
                        | succ m ihm =>
                          rw [pow_succ d m]
                          have hmul := r1ValGe_mul p ihm hd_val
                          have hcast : ((m + 1 : ℕ) : ℚ) * (((1 : ℚ) / (p : ℚ) ^ K + T.ε) / (p : ℚ) ^ (n + 1)) =
                              (m : ℚ) * (((1 : ℚ) / (p : ℚ) ^ K + T.ε) / (p : ℚ) ^ (n + 1)) +
                                (((1 : ℚ) / (p : ℚ) ^ K + T.ε) / (p : ℚ) ^ (n + 1)) := by push_cast; ring
                          rwa [hcast]
                      apply r1ValGe_mono p _ (r1ValGe_mul p hval_g (hval_d j))
                      have hsub_cast : (((r : ℕ) - j : ℕ) : ℚ) = ((r : ℕ) : ℚ) - (j : ℚ) :=
                        Nat.cast_sub hj_le
                      have hpow_split : (p : ℚ) ^ (K + (n + 1)) = (p : ℚ) ^ K * (p : ℚ) ^ (n + 1) :=
                        pow_add (p : ℚ) K (n + 1)
                      have hcancel : (((r : ℕ) - j : ℕ) : ℚ) / (p : ℚ) ^ (K + (n + 1)) +
                          (j : ℚ) * (((1 : ℚ) / (p : ℚ) ^ K + T.ε) / (p : ℚ) ^ (n + 1)) =
                          ((r : ℚ) / (p : ℚ) ^ (K + (n + 1))) + (j : ℚ) * (T.ε / (p : ℚ) ^ (n + 1)) := by
                        rw [hsub_cast, hpow_split]
                        field_simp [(pow_pos hp_pos K).ne', (pow_pos hp_pos (n + 1)).ne']
                        ring
                      rw [hcancel]
                      have hj_rat : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj1
                      have hV_eq : V = 1 - (s : ℚ) * (T.ε / (p : ℚ) ^ (n + 1)) -
                          (T.ε / (p : ℚ) ^ (n + 1)) := by
                        dsimp only [V]; push_cast; ring
                      nlinarith
                obtain ⟨y, hy⟩ := hinner
                exact ⟨(((r : ℕ).choose j : ℕ) : R1Quot p) * y, by rw [map_mul, map_natCast, hy]⟩
              -- Combine binomial sum and multiply by scalar `cr`!
              have hsum_bin : ∃ y : R1Quot p, T.toRingHom y = (T.iso K (g_next ^ (r : ℕ))).1 := by
                rw [hpow_eq, hbin]
                have haux : ∀ S : Finset ℕ, (∀ j ∈ S, ∃ y : R1Quot p, T.toRingHom y =
                    (((r : ℕ).choose j : ℕ) : R) * (T.iso (K + 1) (g_next ^ ((r : ℕ) - j) * d ^ j)).1) →
                    ∃ y : R1Quot p, T.toRingHom y = ∑ j ∈ S,
                      (((r : ℕ).choose j : ℕ) : R) * (T.iso (K + 1) (g_next ^ ((r : ℕ) - j) * d ^ j)).1 := by
                  classical
                  intro S; induction S using Finset.induction_on with
                  | empty => intro _; exact ⟨0, by simp⟩
                  | insert a S ha ihS =>
                    intro hS
                    obtain ⟨y₁, hy₁⟩ := hS a (Finset.mem_insert_self a S)
                    obtain ⟨y₂, hy₂⟩ := ihS (fun j hj => hS j (Finset.mem_insert_of_mem hj))
                    exact ⟨y₁ + y₂, by rw [Finset.sum_insert ha, map_add, hy₁, hy₂]⟩
                exact haux _ hbin_mem
              obtain ⟨y, hy⟩ := hsum_bin
              refine ⟨mkScalar p cr * y, ?_⟩
              change T.toRingHom (mkScalar p cr * y) = (T.iso K (mkScalar p cr * g_next ^ (r : ℕ))).1
              rw [map_mul, map_mul, Subring.coe_mul, ← mkScalar_zmod_val' p cr, map_natCast,
                map_natCast, SubringClass.coe_natCast, hy]
        -- Choose `steps` large enough that `1 - steps * (ε / p^(n+1)) ≤ 0`!
        intro K x hx
        obtain ⟨steps, hst⟩ := exists_nat_gt ((p : ℚ) ^ (n + 1) / T.ε)
        have hle0 : 1 - (steps : ℚ) * (T.ε / (p : ℚ) ^ (n + 1)) ≤ 0 := by
          have h1 : (p : ℚ) ^ (n + 1) < (steps : ℚ) * T.ε := (div_lt_iff₀ T.hε).mp hst
          have h2 : 1 < (steps : ℚ) * (T.ε / (p : ℚ) ^ (n + 1)) := by
            rw [← mul_div_assoc, one_lt_div (pow_pos hp_pos (n + 1))]; exact h1
          linarith
        exact hsteps steps K x hx (r1ValGe_mono p hle0 (r1ValGe_zero_all p x))
    intro r
    obtain ⟨K, hrK⟩ := T.cover r
    let x := (T.iso K).symm ⟨r, hrK⟩
    have hx_eq : (T.iso K x).1 = r := congrArg Subtype.val ((T.iso K).apply_symm_apply ⟨r, hrK⟩)
    obtain ⟨M, hM⟩ := exists_inR1Layer p x
    have hM' : InR1Layer p (K + M) x := inR1Layer_mono p (Nat.le_add_left M K) hM
    obtain ⟨y, hy⟩ := hmain M K x hM'
    exact ⟨y, hy.trans hx_eq⟩
  exact RingEquiv.ofBijective T.toRingHom ⟨hinj, hsurj⟩

/-- **TARGET 1A — EXACT HERBRAND CONDUCTOR ARITHMETIC ($M_{\mathrm{half}}$ at $p = 2$):**
For upper ramification breaks $u_K = 6 K - 5$ ($K \ge 1$), the recursive Herbrand lower conductor
$c_1 = 1$, $c_{K+1} = c_K + 2^K (u_{K+1} - u_K)$ equals $6 \cdot 2^K - 11$ for all $K \ge 2$
(and $1$ for $K = 1$), giving $v_t(\Delta_K) = (c_K + 2)/2^K \ge 3/2 > 1$ for ALL $K \ge 1$! -/
def herbrandConductor (p : ℕ) (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => u 1
  | k + 2 => herbrandConductor p u (k + 1) + p ^ (k + 1) * (u (k + 2) - u (k + 1))

theorem herbrand_Mhalf_formula (K : ℕ) (hK : 2 ≤ K) :
    herbrandConductor 2 (fun j => 6 * j - 5) K = 6 * 2 ^ K - 11 := by
  induction K with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 1 with rfl | hk1
    · rfl
    · have hk2 : 2 ≤ k := by omega
      have hrec : herbrandConductor 2 (fun j => 6 * j - 5) (k + 1) =
          herbrandConductor 2 (fun j => 6 * j - 5) k +
            2 ^ k * ((6 * (k + 1) - 5) - (6 * k - 5)) := by
        cases k with
        | zero => omega
        | succ m => rfl
      rw [hrec, ih hk2]
      have hdiff : 6 * (k + 1) - 5 - (6 * k - 5) = 6 := by omega
      have hge : 11 ≤ 6 * 2 ^ k := by
        have : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk2)
        omega
      rw [hdiff, pow_succ]
      omega

theorem herbrand_Mhalf_apf_gap (K : ℕ) (hK : 1 ≤ K) :
    (3 : ℚ) / 2 ≤ ((herbrandConductor 2 (fun j => 6 * j - 5) K : ℚ) + 2) / (2 : ℚ) ^ K := by
  rcases eq_or_ne K 1 with rfl | hK1
  · norm_num [herbrandConductor]
  · have hK2 : 2 ≤ K := by omega
    rw [herbrand_Mhalf_formula K hK2]
    have hpow4 : 4 ≤ 2 ^ K := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hK2)
    have hle : 11 ≤ 6 * 2 ^ K := by omega
    rw [Nat.cast_sub hle]; push_cast
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) (by positivity)]
    have hpow4q : (4 : ℚ) ≤ (2 : ℚ) ^ K := by exact_mod_cast hpow4
    linarith

/-- **TARGET 1A — EXACT HERBRAND CONDUCTOR ARITHMETIC ($M_{\mathrm{AS\text{-}all}} = L^{\mathrm{elem}\text{-}2}$):**
For all odd breaks $u_K = 2K - 1$, $c_K = 2 \cdot 2^K - 3$ and $v_t(\Delta_K) = (c_K + 2)/2^K \ge 3/2 > 1$ for ALL $K \ge 1$! -/
theorem herbrand_MASall_formula (K : ℕ) (hK : 1 ≤ K) :
    herbrandConductor 2 (fun j => 2 * j - 1) K = 2 * 2 ^ K - 3 := by
  induction K with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rfl
    · have hk1 : 1 ≤ k := by omega
      have hrec : herbrandConductor 2 (fun j => 2 * j - 1) (k + 1) =
          herbrandConductor 2 (fun j => 2 * j - 1) k +
            2 ^ k * ((2 * (k + 1) - 1) - (2 * k - 1)) := by
        cases k with
        | zero => omega
        | succ m => rfl
      rw [hrec, ih hk1]
      have hdiff : 2 * (k + 1) - 1 - (2 * k - 1) = 2 := by omega
      have hge : 3 ≤ 2 * 2 ^ k := by
        have : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk1)
        omega
      rw [hdiff, pow_succ]
      omega

theorem herbrand_MASall_apf_gap (K : ℕ) (hK : 1 ≤ K) :
    (3 : ℚ) / 2 ≤ ((herbrandConductor 2 (fun j => 2 * j - 1) K : ℚ) + 2) / (2 : ℚ) ^ K := by
  rw [herbrand_MASall_formula K hK]
  have hpow2 : 2 ≤ 2 ^ K := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hK)
  have hle : 3 ≤ 2 * 2 ^ K := by omega
  rw [Nat.cast_sub hle]; push_cast
  rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) (by positivity)]
  have hpow2q : (2 : ℚ) ≤ (2 : ℚ) ^ K := by exact_mod_cast hpow2
  linarith

/-- **TARGET 1A — ALL-PRIME ELEMENTARY-ABELIAN APF LOWER BOUND:**
For EVERY prime $p \ge 2$ and ANY strictly increasing sequence of upper ramification breaks
$1 \le u_1 < u_2 < \dots$, we have $c_K \ge p^{K-1}$ for all $K \ge 1$, hence
$p \cdot v_t(\Delta_K) = \frac{(p - 1)c_K + p}{p^{K-1}} \ge p - 1 + \frac{p}{p^{K-1}} > 1$ for all $K \ge 2$
(and $\ge 1 + (p-1)/p > 1$ at $K = 1$)! -/
theorem herbrand_all_prime_elem_p_gap (p : ℕ) [Fact p.Prime] (u : ℕ → ℕ)
    (hu1 : 1 ≤ u 1) (hmono : ∀ j, 1 ≤ j → u j < u (j + 1)) (K : ℕ) (hK : 1 ≤ K) :
    p ^ (K - 1) ≤ herbrandConductor p u K := by
  cases K with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simpa [herbrandConductor] using hu1
    | succ m =>
      change p ^ (m + 1) ≤ herbrandConductor p u (m + 1) + p ^ (m + 1) * (u (m + 2) - u (m + 1))
      have hdiff : 1 ≤ u (m + 2) - u (m + 1) := by
        have hlt := hmono (m + 1) (by omega)
        have heq : m + 1 + 1 = m + 2 := by omega
        rw [heq] at hlt; omega
      have hmul : p ^ (m + 1) ≤ p ^ (m + 1) * (u (m + 2) - u (m + 1)) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega

/-- **TARGET 1A — EXPLICIT STAGE-1 CONDUCTOR EXTRACTION IN `HSeries 2`:**
Inside `HSeries 2`, for $t = s^2/(1 + s) = \mathrm{asExtT}\,2$, splitting into even and odd
powers of $s$ gives the EXACT identity $t = \pi_1^2 + \Delta_1$ where $\pi_1 = s/(1 + s) = \sum_{k \ge 1} s^k$
and $\Delta_1 = s^3/(1 + s^2) = \sum_{k \ge 0} s^{2k+3}$, with exact valuation $v_s(\Delta_1) = 3$
(i.e. $v_t(\Delta_1) = 3/2 > 1$, so $\pi_1^2 \equiv t \equiv 0 \pmod t$)! -/
theorem as_stage1_conductor_extraction_p2 :
    let pi1 : HSeries 2 := tQ 2 1 * asExtUnit 2
    ∃ (Δ1 : HSeries 2),
      asExtT 2 = pi1 ^ 2 + Δ1 ∧
      Δ1.coeff 3 = 1 ∧
      ∀ q < (3 : ℚ), Δ1.coeff q = 0 := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro pi1
  have hpi1_coeff : ∀ q : ℚ, pi1.coeff q = if ∃ k : ℕ, 1 ≤ k ∧ q = (k : ℚ) then (1 : ZMod 2) else 0 := by
    intro q
    dsimp only [pi1]
    rw [tQ, HahnSeries.coeff_single_mul, one_mul]
    change (if ∃ k : ℕ, q - 1 = (k : ℚ) * ((2 : ℚ) - 1) then (1 : ZMod 2) else 0) = _
    have hiff : (∃ k : ℕ, q - 1 = (k : ℚ) * ((2 : ℚ) - 1)) ↔ (∃ k : ℕ, 1 ≤ k ∧ q = (k : ℚ)) := by
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k + 1, by omega, ?_⟩
        push_cast; linarith
      · rintro ⟨k, hk1, rfl⟩
        refine ⟨k - 1, ?_⟩
        rw [Nat.cast_sub hk1]; ring
    by_cases h : ∃ k : ℕ, q - 1 = (k : ℚ) * ((2 : ℚ) - 1)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  refine ⟨asExtT 2 - pi1 ^ 2, by ring, ?_, ?_⟩
  · rw [HahnSeries.coeff_sub, hahn_coeff_pow_prime 2 pi1 3, hpi1_coeff]
    have hT3 : (asExtT 2).coeff 3 = 1 := by
      unfold asExtT
      rw [tQ, HahnSeries.coeff_single_mul, one_mul]
      change (if ∃ k : ℕ, (3 : ℚ) - (2 : ℕ) = (k : ℚ) * ((2 : ℚ) - 1) then (1 : ZMod 2) else 0) = 1
      rw [ite_eq_left ⟨1, by norm_num⟩]
    have hp3 : (if ∃ k : ℕ, 1 ≤ k ∧ (3 : ℚ) / (2 : ℕ) = (k : ℚ) then (1 : ZMod 2) else 0) = 0 := by
      rw [ite_eq_right]; rintro ⟨k, _, hk⟩
      have hnat : 3 = 2 * k := by
        have : (3 : ℚ) = (2 * k : ℚ) := by norm_num at hk; linarith
        exact_mod_cast this
      omega
    rw [hT3, hp3, sub_zero]
  · intro q hq3
    rw [HahnSeries.coeff_sub, hahn_coeff_pow_prime 2 pi1 q, hpi1_coeff]
    have hT : (asExtT 2).coeff q = if ∃ k : ℕ, q = (k + 2 : ℚ) then (1 : ZMod 2) else 0 := by
      unfold asExtT
      rw [tQ, HahnSeries.coeff_single_mul, one_mul]
      change (if ∃ k : ℕ, q - (2 : ℕ) = (k : ℚ) * ((2 : ℚ) - 1) then (1 : ZMod 2) else 0) = _
      have hiff : (∃ k : ℕ, q - (2 : ℕ) = (k : ℚ) * ((2 : ℚ) - 1)) ↔ (∃ k : ℕ, q = (k + 2 : ℚ)) := by
        constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by norm_num at hk ⊢; linarith⟩
      by_cases h : ∃ k : ℕ, q - (2 : ℕ) = (k : ℚ) * ((2 : ℚ) - 1)
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
    have hP : (if ∃ k : ℕ, 1 ≤ k ∧ q / (2 : ℕ) = (k : ℚ) then (1 : ZMod 2) else 0) =
        if ∃ k : ℕ, 1 ≤ k ∧ q = (2 * k : ℚ) then (1 : ZMod 2) else 0 := by
      have hiff : (∃ k : ℕ, 1 ≤ k ∧ q / (2 : ℕ) = (k : ℚ)) ↔ (∃ k : ℕ, 1 ≤ k ∧ q = (2 * k : ℚ)) := by
        constructor <;> rintro ⟨k, hk1, hk⟩ <;> exact ⟨k, hk1, by norm_num at hk ⊢; linarith⟩
      by_cases h : ∃ k : ℕ, 1 ≤ k ∧ q / (2 : ℕ) = (k : ℚ)
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
    rw [hT, hP]
    by_cases hq2 : q = 2
    · subst hq2
      rw [ite_eq_left ⟨0, by norm_num⟩, ite_eq_left ⟨1, le_rfl, by norm_num⟩, sub_self]
    · have hnotT : ¬ ∃ k : ℕ, q = (k + 2 : ℚ) := by
        rintro ⟨k, rfl⟩
        rcases eq_or_ne k 0 with rfl | hk0
        · exact hq2 (by norm_num)
        · have : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
          linarith
      have hnotP : ¬ ∃ k : ℕ, 1 ≤ k ∧ q = (2 * k : ℚ) := by
        rintro ⟨k, hk1, rfl⟩
        rcases eq_or_ne k 1 with rfl | hk2
        · exact hq2 (by norm_num)
        · have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 2 ≤ k)
          linarith
      rw [ite_eq_right hnotT, ite_eq_right hnotP, sub_self]

/-- **Non-vacuity of `APFTowerRing` for ALL primes $p \ge 2$:**
Explicit realization of `APFTowerRing p (R1Quot p)` via constant subrings `⊤` (and confirming
`apfTowerRingEquiv` is non-vacuous and yields an actual ring automorphism of `R1Quot p`!). -/
def apfTowerRing_nonvacuous (p : ℕ) [Fact p.Prime] : APFTowerRing p (R1Quot p) where
  sub := fun _ => ⊤
  mono := fun _ => le_rfl
  cover := fun _ => ⟨0, trivial⟩
  iso := fun _ => (Subring.topEquiv (R := R1Quot p)).symm
  ε := 1
  hε := one_pos
  pi_pow_p := fun K => by
    change (monomR1 p ((1 : ℚ) / (p : ℚ) ^ (K + 1)) (by positivity) (isZInvP_inv_pow' p (K + 1))) ^ p =
      monomR1 p ((1 : ℚ) / (p : ℚ) ^ K) (by positivity) (isZInvP_inv_pow' p K)
    rw [monomR1_pow']; unfold monomR1; rw [mkR1_eq_iff]
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have heq : (p : ℚ) * (1 / (p : ℚ) ^ (K + 1)) = 1 / (p : ℚ) ^ K := by
      rw [pow_succ]; field_simp [hp_pos.ne', (pow_pos hp_pos K).ne']
    rw [heq]; exact truncEq_refl _
  apf_step := fun K n _ => ⟨0, inR1Layer_zero p _, r1ValGe_zero p _, by simp⟩

/-! ### Part 1A.2: Zero-Axiom Proof of `RM4Quot ⊨ PhiN 2 N` (All $N \ge 1$) & Strict Incompleteness of $\{\Phi_N\}$ -/

private theorem zmod2_add_self' (u : ZMod 2) : u + u = 0 := by revert u; decide

private theorem zmod2_eq_one_of_ne_zero' (u : ZMod 2) (h : u ≠ 0) : u = 1 := by
  revert u h; decide

private theorem hSeries2_add_self' (x : HSeries 2) : x + x = 0 := by
  ext q; rw [HahnSeries.coeff_add, HahnSeries.coeff_zero]; exact zmod2_add_self' (x.coeff q)

private theorem hSeries2_neg_eq' (x : HSeries 2) : -x = x :=
  (neg_eq_iff_add_eq_zero.mpr (hSeries2_add_self' x))

private theorem hSeries2_sub_eq_add' (x y : HSeries 2) : x - y = x + y := by
  rw [sub_eq_add_neg, hSeries2_neg_eq']

private theorem hSeries2_add_sq' (x y : HSeries 2) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have _ : CharP (HSeries 2) 2 := hSeries_charP 2
  exact add_pow_char x y 2

private theorem hSeries2_coeff_sq' (x : HSeries 2) (q : ℚ) :
    (x ^ 2).coeff q = x.coeff (q / 2) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  simpa using hahn_coeff_pow_prime 2 x q

/-- Pulling Artin–Schreier solvability down any finite complete Moore-4 tower after lifting
its base above `KNSubfield N₀`. -/
theorem isCompleteM4Tower_liftBase_preserves_AS (N₀ : ℕ) {E : Subfield (HSeries 2)}
    (hE : IsCompleteM4Tower E) :
    ∃ (E' : Subfield (HSeries 2)) (M : ℕ),
      IsCompleteM4Tower E' ∧ E ≤ E' ∧ N₀ ≤ M ∧ KNSubfield M ≤ E' ∧
      ∀ b ∈ KNSubfield M, (∃ u ∈ E', u ^ 2 + u = b) → ∃ u ∈ KNSubfield M, u ^ 2 + u = b := by
  induction hE with
  | base N =>
    exact ⟨KNSubfield (max N₀ N), max N₀ N, IsCompleteM4Tower.base _,
      KNSubfield_mono (le_max_right _ _), le_max_left _ _, le_rfl, fun _ _ h => h⟩
  | step hE' a ha ih =>
    obtain ⟨E₁, M, hE₁, hle, hNM, hME₁, hpres⟩ := ih
    let E₂ := Subfield.closure (insert (moore4SolveHahn a) (E₁ : Set (HSeries 2)))
    refine ⟨E₂, M, IsCompleteM4Tower.step hE₁ a (hle ha), ?_, hNM,
      le_trans hME₁ (fun x hx => Subfield.subset_closure (Set.mem_insert_of_mem _ hx)), ?_⟩
    · rw [Subfield.closure_le]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxE
      · exact Subfield.subset_closure (Set.mem_insert _ _)
      · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (hle hxE))
    · intro b hb hsol
      rw [moore4_adjunction_preserves_AS _ (hle ha) (moore4SolveHahn_spec a) (hME₁ hb)] at hsol
      exact hpres b hb hsol

/-- **TARGET 1A — UNCONDITIONAL AS REFLECTION FROM `M4Subfield` TO `KNSubfield`:**
For ANY $N \in \mathbb{N}$ and ANY $b \in K_N = \mathbb{F}_2((t^{1/2^N}))$, if $b \in \wp(M_{M4})$
then $b \in \wp(K_M)$ ALREADY for some $M \ge N$! -/
theorem M4Subfield_preserves_AS_from_KN {N : ℕ} {b : HSeries 2} (hb : b ∈ KNSubfield N)
    (hsol : ∃ u ∈ M4Subfield, u ^ 2 + u = b) :
    ∃ M : ℕ, N ≤ M ∧ ∃ u ∈ KNSubfield M, u ^ 2 + u = b := by
  obtain ⟨u, ⟨E, hE, huE⟩, husol⟩ := hsol
  obtain ⟨E', M, _, hEE', hNM, _, hpres⟩ := isCompleteM4Tower_liftBase_preserves_AS N hE
  exact ⟨M, hNM, hpres b (KNSubfield_mono hNM hb) ⟨u, hEE' huE, husol⟩⟩

/-- Every element of `R1Subring 2` lies in `KNSubfield N` for some `N` (hence in `M4Ring`). -/
theorem inR1_mem_KNSubfield {f : HSeries 2} (hf : InR1 2 f) :
    ∃ N : ℕ, f ∈ KNSubfield N := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  classical
  have hfin : ∀ S : Finset ℚ, (∀ q ∈ S, IsZInvP 2 q) →
      ∃ N : ℕ, ∀ q ∈ S, ∃ m : ℤ, q = (m : ℚ) / (2 : ℚ) ^ N := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _; exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert a S ha ih =>
      intro hS
      obtain ⟨N₁, hN₁⟩ := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
      obtain ⟨ma, Na, ha_eq⟩ := hS a (Finset.mem_insert_self a S)
      let N := max N₁ Na
      refine ⟨N, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · refine ⟨ma * (2 : ℤ) ^ (N - Na), ?_⟩
        have hpow : (2 : ℚ) ^ N = (2 : ℚ) ^ Na * (2 : ℚ) ^ (N - Na) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_max_right N₁ Na)]
        rw [ha_eq]; push_cast; rw [hpow]
        field_simp [(by positivity : (2 : ℚ) ^ Na ≠ 0), (by positivity : (2 : ℚ) ^ (N - Na) ≠ 0)]
      · obtain ⟨mq, hq_eq⟩ := hN₁ q hqS
        refine ⟨mq * (2 : ℤ) ^ (N - N₁), ?_⟩
        have hpow : (2 : ℚ) ^ N = (2 : ℚ) ^ N₁ * (2 : ℚ) ^ (N - N₁) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_max_left N₁ Na)]
        rw [hq_eq]; push_cast; rw [hpow]
        field_simp [(by positivity : (2 : ℚ) ^ N₁ ≠ 0), (by positivity : (2 : ℚ) ^ (N - N₁) ≠ 0)]
  obtain ⟨N, hN⟩ := hfin hf.2.toFinset (fun q hq => (hf.1 q (hf.2.mem_toFinset.mp hq)).2)
  exact ⟨N, fun q hq => hN q (hf.2.mem_toFinset.mpr hq)⟩

theorem inR1_mem_M4Ring {f : HSeries 2} (hf : InR1 2 f) : f ∈ M4Ring := by
  obtain ⟨N, hN⟩ := inR1_mem_KNSubfield hf
  refine ⟨⟨KNSubfield N, IsCompleteM4Tower.base N, hN⟩, fun q hq => ?_⟩
  by_contra hne
  linarith [(hf.1 q (mem_supp.mpr hne)).1]

/-- Canonical injective ring homomorphism $R_1 \hookrightarrow R(M_{M4})$ at $p = 2$. -/
def r1ToRM4 : R1Quot 2 →+* RM4Quot :=
  Ideal.Quotient.lift (R1TruncIdeal 2)
    ((Ideal.Quotient.mk M4TruncIdeal).comp
      { toFun := fun f => ⟨f.1, inR1_mem_M4Ring f.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl })
    (fun f hf => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hf)

theorem r1ToRM4_mkR1 {f : HSeries 2} (hf : InR1 2 f) :
    r1ToRM4 (mkR1 2 f hf) = Ideal.Quotient.mk M4TruncIdeal ⟨f, inR1_mem_M4Ring hf⟩ := rfl

theorem r1ToRM4_injective : Function.Injective r1ToRM4 := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Quotient.inductionOn' with
  | h f =>
    have hf_in : InR1 2 f.1 := f.2
    have hmk : Quotient.mk'' f = mkR1 2 f.1 hf_in := rfl
    rw [hmk] at hx ⊢
    rw [r1ToRM4_mkR1, Ideal.Quotient.eq_zero_iff_mem] at hx
    rw [← mkR1_zero, mkR1_eq_iff]
    exact hx

/-- **TARGET 1A / 1B ENGINE — FULL BINARY ARTIN–SCHREIER REFLECTION FROM `RM4Quot` TO `R1Quot 2`:**
For EVERY $b, c \in R_1$ (covering ALL 6 regimes: zero, unit, subcritical, critical, and supercritical!),
$$(\exists z \in R(M_{M4}),\; z^2 - \iota(b) z = \iota(c)) \;\Longleftrightarrow\; (\exists z \in R_1,\; z^2 - b z = c)!$$ -/
theorem RM4_reflects_AS (b c : R1Quot 2) :
    (∃ z : RM4Quot, z ^ 2 - r1ToRM4 b * z = r1ToRM4 c) ↔
    (∃ z : R1Quot 2, z ^ 2 - b * z = c) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  constructor
  swap
  · rintro ⟨z, hz⟩
    exact ⟨r1ToRM4 z, by rw [← map_pow, ← map_mul, ← map_sub, hz]⟩
  · rintro ⟨z, hz⟩
    by_cases hb0 : b = 0
    · -- Regime 1 (Zero): Frobenius is surjective on `R1Quot 2`!
      subst hb0
      induction c using Quotient.inductionOn' with
      | h fc =>
        have hfc_in : InR1 2 fc.1 := fc.2
        have hmk : Quotient.mk'' fc = mkR1 2 fc.1 hfc_in := rfl
        rw [hmk]
        obtain ⟨zh, hzh, hsol⟩ := R1_single_zero_surjective 2 hfc_in
        refine ⟨mkR1 2 zh hzh, ?_⟩
        rw [zero_mul, sub_zero, ← mkR1_pow, mkR1_eq_iff]
        simpa [asOp] using hsol
    · obtain ⟨a, ha1, ha0, hap, hlead⟩ := exists_leadingVal_of_ne_zero 2 hb0
      induction b using Quotient.inductionOn' with
      | h fb =>
        induction c using Quotient.inductionOn' with
        | h fc =>
          have hfb_in : InR1 2 fb.1 := fb.2
          have hfc_in : InR1 2 fc.1 := fc.2
          have hmkb : Quotient.mk'' fb = mkR1 2 fb.1 hfb_in := rfl
          have hmkc : Quotient.mk'' fc = mkR1 2 fc.1 hfc_in := rfl
          rw [hmkb] at hlead hz ⊢; rw [hmkc] at hz ⊢
          let fb_t : HSeries 2 := truncOne fb.1
          have hfbt_R1 : InR1 2 fb_t := inR1_truncOne hfb_in
          have hfb_eq : mkR1 2 fb.1 hfb_in = mkR1 2 fb_t hfbt_R1 :=
            (mkR1_eq_iff 2 hfb_in hfbt_R1).mpr (truncEq_symm (truncOne_truncEq fb.1))
          have hfbt_ge : ∀ q ∈ fb_t.support, a ≤ q := fun q hq => by
            dsimp only [fb_t] at hq; rw [mem_supp, truncOne_coeff] at hq
            split_ifs at hq with hlt
            · by_contra hlt'; exact hq (by simpa [r1Coeff_mkR1] using hlead.2 q (not_le.mp hlt'))
            · exact (hq rfl).elim
          have hfbt_a : fb_t.coeff a ≠ 0 := by
            dsimp only [fb_t]; rw [truncOne_coeff, ite_eq_left ha1]; exact hlead.1
          by_cases hsuper : (1 : ℚ) / 2 < a
          · -- Regime 2 (Supercritical `a > 1/2`): unconditionally solvable in `R1Quot 2`!
            obtain ⟨zh, hzh, hsol⟩ := R1_single_supercritical_surjective 2 hfbt_R1 hfc_in
              (fun q hq => by have := hfbt_ge q hq; norm_num at hsuper ⊢; linarith)
            refine ⟨mkR1 2 zh hzh, ?_⟩
            rw [hfb_eq, ← mkR1_pow, ← mkR1_mul]
            change mkR1 2 (asOp 2 fb_t zh) (inR1_sub (inR1_pow hzh 2) (inR1_mul hfbt_R1 hzh)) = mkR1 2 fc.1 hfc_in
            exact (mkR1_eq_iff 2 _ _).mpr hsol
          · by_cases ha_zero : a = 0
            · -- Regime 3 (Unit `a = 0`): over `𝔽_2`, `fb_t.coeff 0 = 1`, solvable iff `fc.coeff 0 = 0`!
              subst ha_zero
              have hfc0 : fc.1.coeff 0 = 0 := by
                induction z using Quotient.inductionOn' with
                | h fz =>
                  have hmkz : Quotient.mk'' fz = Ideal.Quotient.mk M4TruncIdeal fz := rfl
                  rw [hmkz, r1ToRM4_mkR1, r1ToRM4_mkR1, ← map_pow, ← map_mul, ← map_sub,
                    Ideal.Quotient.eq] at hz
                  have h0 := hz 0 zero_lt_one
                  change (fz.1 ^ 2 - fb.1 * fz.1 - fc.1).coeff 0 = 0 at h0
                  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, hSeries2_coeff_sq', zero_div] at h0
                  have hmul0 : (fb.1 * fz.1).coeff 0 = fb.1.coeff 0 * fz.1.coeff 0 := by
                    rw [HahnSeries.coeff_mul, Finset.sum_eq_single ((0 : ℚ), (0 : ℚ))]
                    · intro t ht ht0
                      rw [Finset.mem_antidiagonal] at ht
                      have h1nn := (hfb_in.1 t.1 ht.1).1
                      have h2nn : 0 ≤ t.2 := by by_contra hlt; exact (mem_supp.mp ht.2.1) (fz.2.2 t.2 (not_le.mp hlt))
                      exact absurd (Prod.ext (by linarith [ht.2.2]) (by linarith [ht.2.2])) ht0
                    · intro hnot
                      by_cases h1 : fb.1.coeff 0 = 0
                      · rw [h1, zero_mul]
                      · by_cases h2 : fz.1.coeff 0 = 0
                        · rw [h2, mul_zero]
                        · exact absurd (Finset.mem_antidiagonal.mpr ⟨mem_supp.mpr h1, mem_supp.mpr h2, add_zero 0⟩) hnot
                  rw [hmul0] at h0
                  have hfb0_eq1 : fb.1.coeff 0 = 1 := zmod2_eq_one_of_ne_zero' _ hlead.1
                  rw [hfb0_eq1, one_mul, sub_self, zero_sub, neg_eq_zero] at h0
                  exact h0
              obtain ⟨zh, hzh, hsol⟩ := (R1_single_unit_iff 2 hfbt_R1 hfc_in hfbt_a).mpr (Or.inr hfc0)
              refine ⟨mkR1 2 zh hzh, ?_⟩
              rw [hfb_eq, ← mkR1_pow, ← mkR1_mul]
              change mkR1 2 (asOp 2 fb_t zh) (inR1_sub (inR1_pow hzh 2) (inR1_mul hfbt_R1 hzh)) = mkR1 2 fc.1 hfc_in
              exact (mkR1_eq_iff 2 _ _).mpr hsol
            · -- Regimes 4–5 (Subcritical & Critical: `0 < a ≤ 1/2`)!
              have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
              have ha_le : a ≤ 1 / 2 := not_lt.mp hsuper
              induction z using Quotient.inductionOn' with
              | h fz =>
                have hmkz : Quotient.mk'' fz = Ideal.Quotient.mk M4TruncIdeal fz := rfl
                rw [hfb_eq] at hz ⊢
                rw [hmkz, r1ToRM4_mkR1, r1ToRM4_mkR1, ← map_pow, ← map_mul, ← map_sub,
                  Ideal.Quotient.eq] at hz
                -- `fb_t ≠ 0` and `fb_t.order = a`!
                have hfbt_ne : fb_t ≠ 0 := fun h0 => hfbt_a (by rw [h0, HahnSeries.coeff_zero])
                have hfbt_ord : fb_t.order = a := by
                  apply le_antisymm
                  · exact HahnSeries.order_le_of_coeff_ne_zero hfbt_a
                  · exact hfbt_ge _ (mem_supp.mpr (HahnSeries.coeff_order_eq_zero.not.mpr hfbt_ne))
                -- Put `fb_t` and `fc.1` into a common `KNSubfield N₀`!
                obtain ⟨N₁, hN₁⟩ := inR1_mem_KNSubfield hfbt_R1
                obtain ⟨N₂, hN₂⟩ := inR1_mem_KNSubfield fc.2
                let N₀ := max N₁ N₂
                have hfbt_K : fb_t ∈ KNSubfield N₀ := KNSubfield_mono (le_max_left _ _) hN₁
                have hfc_K : fc.1 ∈ KNSubfield N₀ := KNSubfield_mono (le_max_right _ _) hN₂
                have hK_le_M4 : KNSubfield N₀ ≤ M4Subfield := fun x hx =>
                  ⟨KNSubfield N₀, IsCompleteM4Tower.base N₀, hx⟩
                -- Set `u := fb_t⁻¹ * fz.1 ∈ M4Subfield` and `r := u^2 + u + (fb_t⁻¹)^2 * fc.1`!
                let u : HSeries 2 := fb_t⁻¹ * fz.1
                have hu_M4 : u ∈ M4Subfield :=
                  M4Subfield.mul_mem (hK_le_M4 ((KNSubfield N₀).inv_mem hfbt_K)) fz.2.1
                let b_tgt : HSeries 2 := (fb_t⁻¹) ^ 2 * fc.1
                have hbtgt_K : b_tgt ∈ KNSubfield N₀ :=
                  (KNSubfield N₀).mul_mem ((KNSubfield N₀).pow_mem ((KNSubfield N₀).inv_mem hfbt_K) 2) hfc_K
                let r : HSeries 2 := u ^ 2 + u + b_tgt
                have hr_M4 : r ∈ M4Subfield :=
                  M4Subfield.add_mem (M4Subfield.add_mem (M4Subfield.pow_mem hu_M4 2) hu_M4) (hK_le_M4 hbtgt_K)
                have hr_eq : r = (fb_t⁻¹) ^ 2 * (fz.1 ^ 2 - fb_t * fz.1 - fc.1) := by
                  dsimp only [r, u, b_tgt]
                  rw [hSeries2_sub_eq_add', hSeries2_sub_eq_add', mul_pow, mul_add, mul_add]
                  congr 1; congr 1
                  calc fb_t⁻¹ * fz.1 = (fb_t⁻¹ * (fb_t⁻¹ * fb_t)) * fz.1 := by
                        rw [inv_mul_cancel₀ hfbt_ne, mul_one]
                    _ = fb_t⁻¹ ^ 2 * (fb_t * fz.1) := by ring
                -- Order of `(fb_t⁻¹)^2` is `-2 * a`, and `fz^2 - fb_t*fz - fc` vanishes below `1`,
                -- so every support point of `r` is `≥ 1 - 2*a ≥ 0`!
                have hfbinv_ord : (fb_t⁻¹).order = -a := by
                  have h1 := HahnSeries.order_mul_of_ne_zero (x := fb_t) (y := fb_t⁻¹)
                    (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hfbt_ne)
                      (HahnSeries.leadingCoeff_ne_zero.mpr (inv_ne_zero hfbt_ne)))
                  rw [mul_inv_cancel₀ hfbt_ne, HahnSeries.order_one, hfbt_ord] at h1; linarith
                have hfbinv2_ord : ((fb_t⁻¹) ^ 2).order = -2 * a := by
                  rw [sq]
                  have h2 := HahnSeries.order_mul_of_ne_zero (x := fb_t⁻¹) (y := fb_t⁻¹)
                    (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr (inv_ne_zero hfbt_ne))
                      (HahnSeries.leadingCoeff_ne_zero.mpr (inv_ne_zero hfbt_ne)))
                  linarith
                have hr_ge : ∀ q < 1 - 2 * a, r.coeff q = 0 := by
                  intro q hq
                  rw [hr_eq, HahnSeries.coeff_mul]
                  apply Finset.sum_eq_zero; intro t ht
                  rw [Finset.mem_antidiagonal] at ht
                  have ht1_ge : -2 * a ≤ t.1 := by
                    rw [← hfbinv2_ord]; exact HahnSeries.order_le_of_coeff_ne_zero (mem_supp.mp ht.1)
                  have ht2_lt1 : t.2 < 1 := by linarith [ht.2.2]
                  have h0 := hz t.2 ht2_lt1
                  change (fz.1 ^ 2 - fb_t * fz.1 - fc.1).coeff t.2 = 0 at h0
                  rw [h0, mul_zero]
                -- Split `r = r0 + r_pos` where `r0 = single 0 (r.coeff 0)`!
                let r0 : HSeries 2 := HahnSeries.single (0 : ℚ) (r.coeff 0)
                have hr0_K : r0 ∈ KNSubfield N₀ := fun q hq => by
                  dsimp only [r0] at hq; rw [mem_supp, HahnSeries.coeff_single] at hq
                  split_ifs at hq with h0
                  · exact ⟨0, by rw [h0]; simp⟩
                  · exact (hq rfl).elim
                let r_pos : HSeries 2 := r + r0
                have hrpos_M4 : r_pos ∈ M4Subfield := M4Subfield.add_mem hr_M4 (hK_le_M4 hr0_K)
                have hrpos_gt : ∀ q ≤ (0 : ℚ), r_pos.coeff q = 0 := fun q hq => by
                  dsimp only [r_pos, r0]; rw [HahnSeries.coeff_add, HahnSeries.coeff_single]
                  rcases lt_or_eq_of_le hq with hlt | rfl
                  · rw [ite_eq_right hlt.ne, add_zero]; exact hr_ge q (by linarith)
                  · rw [ite_eq_left rfl]; exact zmod2_add_self' (r.coeff 0)
                obtain ⟨v, hv_M4, hvsol⟩ := M4Subfield_AS_henselian hrpos_M4 hrpos_gt
                -- Now `(u + v)^2 + (u + v) = b_tgt + r0 ∈ KNSubfield N₀`!
                have huv_sol : (u + v) ^ 2 + (u + v) = b_tgt + r0 := by
                  rw [hSeries2_add_sq']
                  calc u ^ 2 + v ^ 2 + (u + v) = (u ^ 2 + u) + (v ^ 2 + v) := by ring
                    _ = (u ^ 2 + u) + r_pos := by rw [hvsol]
                    _ = ((u ^ 2 + u) + (u ^ 2 + u)) + (b_tgt + r0) := by dsimp only [r_pos, r]; ring
                    _ = b_tgt + r0 := by rw [hSeries2_add_self', zero_add]
                obtain ⟨M, hNM, w, hw_K, hwsol⟩ := M4Subfield_preserves_AS_from_KN
                  ((KNSubfield N₀).add_mem hbtgt_K hr0_K) ⟨u + v, M4Subfield.add_mem hu_M4 hv_M4, huv_sol⟩
                -- Bound `w.order ≥ -a`!
                have hw_ge : ∀ q < -a, w.coeff q = 0 := by
                  by_contra hnot; push Not at hnot
                  obtain ⟨q, hq, hqne⟩ := hnot
                  have hw0 : w ≠ 0 := fun h0 => hqne (by rw [h0, HahnSeries.coeff_zero])
                  have hord_lt : w.order < -a := lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero hqne) hq
                  have h2ord : 2 * w.order < w.order := by linarith
                  have hc_ord := congrArg (fun f : HSeries 2 => f.coeff (2 * w.order)) hwsol
                  rw [HahnSeries.coeff_add, hSeries2_coeff_sq', show 2 * w.order / 2 = w.order by ring,
                    HahnSeries.coeff_eq_zero_of_lt_order h2ord, add_zero] at hc_ord
                  have hrhs0 : (b_tgt + r0).coeff (2 * w.order) = 0 := by
                    rw [HahnSeries.coeff_add]
                    have hb0' : b_tgt.coeff (2 * w.order) = 0 := by
                      dsimp only [b_tgt]; rw [HahnSeries.coeff_mul]
                      apply Finset.sum_eq_zero; intro t ht
                      rw [Finset.mem_antidiagonal] at ht
                      have h1ge : -2 * a ≤ t.1 := by
                        rw [← hfbinv2_ord]; exact HahnSeries.order_le_of_coeff_ne_zero (mem_supp.mp ht.1)
                      have h2nn := (fc.2.1 t.2 ht.2.1).1
                      linarith [ht.2.2]
                    have hr0' : r0.coeff (2 * w.order) = 0 := by
                      dsimp only [r0]; rw [HahnSeries.coeff_single, ite_eq_right (by linarith)]
                    rw [hb0', hr0', add_zero]
                  rw [hrhs0] at hc_ord
                  exact (HahnSeries.coeff_order_eq_zero.not.mpr hw0) hc_ord
                -- Lift `z' := truncOne (fb_t * w)` into `InR1 2`!
                let fw : HSeries 2 := fb_t * w
                have hfw_K : fw ∈ KNSubfield M :=
                  (KNSubfield M).mul_mem (KNSubfield_mono hNM hfbt_K) hw_K
                have hfw_nn : ∀ q < (0 : ℚ), fw.coeff q = 0 := fun q hq => by
                  dsimp only [fw]; rw [HahnSeries.coeff_mul]
                  apply Finset.sum_eq_zero; intro t ht
                  rw [Finset.mem_antidiagonal] at ht
                  have h1ge := hfbt_ge t.1 ht.1
                  have h2ge : -a ≤ t.2 := by
                    by_contra hlt; exact (mem_supp.mp ht.2.1) (hw_ge t.2 (not_le.mp hlt))
                  linarith [ht.2.2]
                let z' : HSeries 2 := truncOne fw
                have hz'_R1 : InR1 2 z' := by
                  refine ⟨fun q hq => ?_, ?_⟩
                  · dsimp only [z'] at hq; rw [mem_supp, truncOne_coeff] at hq
                    split_ifs at hq with hq1
                    · have hnn : 0 ≤ q := by by_contra hlt; exact hq (hfw_nn q (not_le.mp hlt))
                      obtain ⟨m, hm⟩ := hfw_K q (mem_supp.mpr hq)
                      exact ⟨hnn, ⟨m, M, hm⟩⟩
                    · exact (hq rfl).elim
                  · let Sfin : Finset ℚ := (Finset.range (2 ^ M)).image (fun k : ℕ => (k : ℚ) / (2 : ℚ) ^ M)
                    refine (Sfin.finite_toSet).subset fun q hq => ?_
                    dsimp only [z'] at hq; rw [mem_supp, truncOne_coeff] at hq
                    split_ifs at hq with hq1
                    · have hnn : 0 ≤ q := by by_contra hlt; exact hq (hfw_nn q (not_le.mp hlt))
                      obtain ⟨m, hm⟩ := hfw_K q (mem_supp.mpr hq)
                      have hm0 : (0 : ℤ) ≤ m := by
                        have : (0 : ℚ) ≤ (m : ℚ) := by
                          have := mul_nonneg hnn (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ M)
                          rwa [hm, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ M ≠ 0)] at this
                        exact_mod_cast this
                      have hmlt : m.toNat < 2 ^ M := by
                        have : (m : ℚ) < (2 : ℚ) ^ M := by
                          have := mul_lt_mul_of_pos_right hq1 (by positivity : (0 : ℚ) < (2 : ℚ) ^ M)
                          rwa [hm, one_mul, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ M ≠ 0)] at this
                        have h1 : (m.toNat : ℚ) = (m : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hm0
                        rw [← h1] at this; exact_mod_cast this
                      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m.toNat, Finset.mem_range.mpr hmlt, by
                        rw [show ((m.toNat : ℕ) : ℚ) = (m : ℚ) by exact_mod_cast Int.toNat_of_nonneg hm0]
                        exact hm.symm⟩)
                    · exact (hq rfl).elim
                refine ⟨mkR1 2 z' hz'_R1, ?_⟩
                rw [← mkR1_pow, ← mkR1_mul]
                change mkR1 2 (z' ^ 2 - fb_t * z') (inR1_sub (inR1_pow hz'_R1 2) (inR1_mul hfbt_R1 hz'_R1)) =
                  mkR1 2 fc.1 hfc_in
                rw [mkR1_eq_iff]
                -- Note `z' ≡ fw (mod t)` and `fw^2 - fb_t * fw = fb_t^2 * (w^2 + w) = fc.1 + fb_t^2 * r0`!
                have htr_z : TruncEq z' fw := truncOne_truncEq fw
                have hfw_nn' : ∀ q ∈ fw.support, 0 ≤ q := fun q hq => by
                  by_contra hlt; exact (mem_supp.mp hq) (hfw_nn q (not_le.mp hlt))
                have hz'_nn' : ∀ q ∈ z'.support, 0 ≤ q := fun q hq => (hz'_R1.1 q hq).1
                have hsq_tr : TruncEq (z' ^ 2) (fw ^ 2) := by
                  rw [sq, sq]; exact truncEq_mul_nonneg hz'_nn' hfw_nn' hz'_nn' hfw_nn' htr_z htr_z
                have hmul_tr : TruncEq (fb_t * z') (fb_t * fw) :=
                  truncEq_mul_nonneg (fun q hq => (hfbt_R1.1 q hq).1) (fun q hq => (hfbt_R1.1 q hq).1)
                    hz'_nn' hfw_nn' (truncEq_refl fb_t) htr_z
                have hfw_alg : fw ^ 2 - fb_t * fw = fc.1 + fb_t ^ 2 * r0 := by
                  dsimp only [fw]
                  rw [hSeries2_sub_eq_add', mul_pow, ← mul_assoc, ← sq, ← mul_add, hwsol, mul_add]
                  dsimp only [b_tgt]
                  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hfbt_ne, one_pow, one_mul]
                have hfbr0_zero : TruncEq (fb_t ^ 2 * r0) 0 := by
                  intro q hq; rw [HahnSeries.coeff_zero]
                  by_cases ha_lt : a < 1 / 2
                  · -- `r.coeff 0 = 0` because `0 < 1 - 2a`, so `r0 = 0`!
                    have hr0_0 : r0 = 0 := by
                      dsimp only [r0]; rw [hr_ge 0 (by linarith), HahnSeries.single_eq_zero]
                    rw [hr0_0, mul_zero, HahnSeries.coeff_zero]
                  · -- `a = 1/2`, so `fb_t^2` has support `≥ 2a = 1`!
                    have ha_eq : a = 1 / 2 := le_antisymm ha_le (not_lt.mp ha_lt)
                    rw [HahnSeries.coeff_mul]; apply Finset.sum_eq_zero; intro t ht
                    rw [Finset.mem_antidiagonal] at ht
                    have ht2_0 : t.2 = 0 := by
                      dsimp only [r0] at ht; have h2 := mem_supp.mp ht.2.1
                      rw [HahnSeries.coeff_single] at h2; split_ifs at h2 with h0
                      · exact h0
                      · exact (h2 rfl).elim
                    have ht1_ge : 1 ≤ t.1 := by
                      have h1 := mem_supp.mp ht.1; rw [hSeries2_coeff_sq'] at h1
                      have := hfbt_ge (t.1 / 2) (mem_supp.mpr h1); linarith
                    linarith [ht.2.2]
                intro q hq
                rw [HahnSeries.coeff_sub, hsq_tr q hq, hmul_tr q hq, ← HahnSeries.coeff_sub,
                  hfw_alg, HahnSeries.coeff_add, hfbr0_zero q hq, HahnSeries.coeff_zero, add_zero]

/-- **TARGET 1A — NEW HEADLINE THEOREM (`RM4Quot ⊨ PhiN 2 N` FOR ALL $N \ge 1$):**
Fills the open Tier-3 cell of Wave 6's 4-Tier Cartography: `RM4Quot` satisfies the ENTIRE
finite-layer non-leakage schema $\Phi_N$ for EVERY $N \ge 1$ (zero axioms, witnessed by
$y = \iota(t^{1/2^N})$ via `RM4_reflects_AS` + `R1_satisfies_PhiN`)! -/
theorem RM4_satisfies_PhiN (N : ℕ) (hN : 1 ≤ N) : PhiN 2 N RM4Quot := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨y₀, hy₀_zero, hy₀_ne, hy₀_spec⟩ := R1_satisfies_PhiN 2 N hN
  refine ⟨r1ToRM4 y₀, ?_, ?_, ?_⟩
  · rw [← map_pow, hy₀_zero, map_zero]
  · intro h0; apply hy₀_ne
    exact r1ToRM4_injective (by rw [map_pow, h0, map_zero])
  · intro c ⟨z, hz⟩
    have hpoly : (∑ k : Fin (2 ^ N), ((c k).val : RM4Quot) * r1ToRM4 y₀ ^ (k : ℕ)) =
        r1ToRM4 (∑ k : Fin (2 ^ N), ((c k).val : R1Quot 2) * y₀ ^ (k : ℕ)) := by
      rw [map_sum]; apply Finset.sum_congr rfl; intro k _
      rw [map_mul, map_natCast, map_pow]
    rw [← map_pow, hpoly] at hz
    have hR1 : ∃ z' : R1Quot 2,
        z' ^ 2 - y₀ ^ (2 ^ N - 2 ^ (N - 1)) * z' =
          ∑ k : Fin (2 ^ N), ((c k).val : R1Quot 2) * y₀ ^ (k : ℕ) :=
      (RM4_reflects_AS _ _).mp ⟨z, hz⟩
    obtain ⟨d, hd⟩ := hy₀_spec c hR1
    refine ⟨d, ?_⟩
    have hmap := congrArg r1ToRM4 hd
    simp only [map_sub, map_pow, map_mul, map_sum, map_natCast] at hmap
    exact hmap

/-- **TARGET 1A — STRICT INCOMPLETENESS OF $\{\Phi_N : N \ge 1\} \cup \{\Theta'_{\mathrm{AS}}\}$ FOR $\mathrm{Th}(R_1)$:**
`R1Quot 2` and `RM4Quot` BOTH satisfy `∀ N ≥ 1, PhiN 2 N` AND `ThetaAS 2`, yet are separated
at the parameter-free $\exists\forall$ level by `ThetaMoore4`! -/
theorem PhiN_schema_incomplete_for_R1 :
    ((∀ N : ℕ, 1 ≤ N → PhiN 2 N (R1Quot 2)) ∧ ThetaAS 2 (R1Quot 2) ∧ ThetaMoore4 (R1Quot 2)) ∧
    ((∀ N : ℕ, 1 ≤ N → PhiN 2 N RM4Quot) ∧ ThetaAS 2 RM4Quot ∧ ¬ ThetaMoore4 RM4Quot) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact ⟨⟨fun N hN => R1_satisfies_PhiN 2 N hN, R1_satisfies_ThetaAS 2, R1_satisfies_ThetaMoore4⟩,
    ⟨fun N hN => RM4_satisfies_PhiN N hN, RM4_satisfies_ThetaAS, RM4_falsifies_ThetaMoore4⟩⟩

end Target1A_APFCollapseAndRM4

/-! ## Section 2 (Target 1B): Non-Model-Completeness Hierarchy & Exact Linear $\mathcal{L}_{\mathrm{wild}}$ QE -/

section Target1B_ModelCompletenessAndLwildQE

/-! ### Part 2A: Non-Model-Completeness in $\mathcal{L}_{\mathrm{ring}}$ and $\mathcal{L}_{\mathrm{ring}} \cup \{\mid\}$ (All Primes $p \ge 2$) -/

/-- `asExtEmbed p` preserves exact leading valuations on `R1Quot p` for EVERY prime $p \ge 2$. -/
theorem asExtEmbed_preserves_leadingVal (p : ℕ) [Fact p.Prime] {a : ℚ} {ha1 : a < 1}
    (x : R1Quot p) :
    HasLeadingVal p a ha1 (asExtEmbed p x) ↔ HasLeadingVal p a ha1 x := by
  classical
  have hval_eval : ∀ (z : R1Quot p) (b : ℚ) (hb1 : b < 1),
      HasLeadingVal p b hb1 z → HasLeadingVal p b hb1 (asExtEmbed p z) := by
    intro z b hb1 hlead
    induction z using Quotient.inductionOn' with
    | h fx =>
      have hfx_in : InR1 p fx.1 := fx.2
      have hmk : Quotient.mk'' fx = mkR1 p fx.1 hfx_in := rfl
      have hmk' : Quotient.mk'' fx = Ideal.Quotient.mk (R1TruncIdeal p) fx := rfl
      rw [hmk] at hlead
      rw [hmk']
      have heval_le : ∀ y : ℚ, (hy1 : y < 1) → y ≤ b →
          r1Coeff p y hy1 (asExtEmbed p (Ideal.Quotient.mk (R1TruncIdeal p) fx)) = fx.1.coeff y := by
        intro y hy1 hyb
        unfold asExtEmbed; rw [Ideal.Quotient.lift_mk]
        dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [r1Coeff_sum]
        by_cases hy_mem : y ∈ fx.2.2.toFinset
        · rw [Finset.sum_eq_single y]
          · have hqm := fx.2.2.mem_toFinset.mp hy_mem
            rw [r1Coeff_mkScalar_mul, (asExtMonom_leadingVal p (hfx_in.1 y hqm).1 hy1 (hfx_in.1 y hqm).2).1, mul_one]
          · intro q hq hqy
            have hqm := fx.2.2.mem_toFinset.mp hq
            rw [r1Coeff_mkScalar_mul]
            by_cases hlt : q < y
            · have hq0 := hlead.2 q (lt_of_lt_of_le hlt hyb)
              rw [r1Coeff_mkR1] at hq0; rw [hq0, zero_mul]
            · have hgt : y < q := lt_of_le_of_ne (not_lt.mp hlt) hqy.symm
              by_cases hq1 : q < 1
              · rw [(asExtMonom_leadingVal p (hfx_in.1 q hqm).1 hq1 (hfx_in.1 q hqm).2).2 y hgt, mul_zero]
              · rw [asExtMonom_ge_one p (hfx_in.1 q hqm).1 (hfx_in.1 q hqm).2 (not_lt.mp hq1), r1Coeff_zero, mul_zero]
          · intro hnot; exact absurd hy_mem hnot
        · have hy0 : fx.1.coeff y = 0 := by
            by_contra hne; exact hy_mem (fx.2.2.mem_toFinset.mpr (mem_supp.mpr hne))
          rw [hy0]; apply Finset.sum_eq_zero; intro q hq
          have hqm := fx.2.2.mem_toFinset.mp hq
          have hqy : q ≠ y := fun h => hy_mem (h ▸ hq)
          rw [r1Coeff_mkScalar_mul]
          by_cases hlt : q < y
          · have hq0 := hlead.2 q (lt_of_lt_of_le hlt hyb)
            rw [r1Coeff_mkR1] at hq0; rw [hq0, zero_mul]
          · have hgt : y < q := lt_of_le_of_ne (not_lt.mp hlt) hqy.symm
            by_cases hq1 : q < 1
            · rw [(asExtMonom_leadingVal p (hfx_in.1 q hqm).1 hq1 (hfx_in.1 q hqm).2).2 y hgt, mul_zero]
            · rw [asExtMonom_ge_one p (hfx_in.1 q hqm).1 (hfx_in.1 q hqm).2 (not_lt.mp hq1), r1Coeff_zero, mul_zero]
      refine ⟨?_, fun y hy => ?_⟩
      · rw [heval_le b hb1 le_rfl]; exact hlead.1
      · rw [heval_le y (lt_trans hy hb1) hy.le]
        have h0 := hlead.2 y hy; rwa [r1Coeff_mkR1] at h0
  constructor
  · intro hlead_img
    have hx_ne : x ≠ 0 := by
      intro hx0; rw [hx0, map_zero] at hlead_img
      exact hlead_img.1 (r1Coeff_zero p a ha1)
    obtain ⟨b, hb1, _, _, hlead_x⟩ := exists_leadingVal_of_ne_zero p hx_ne
    have hlead_img_b := hval_eval x b hb1 hlead_x
    have hab : a = b := leadingVal_unique p hlead_img hlead_img_b
    subst hab; exact hlead_x
  · exact hval_eval x a ha1

/-- `asExtEmbed p` preserves AND reflects ring divisibility `x ∣ y` in `R1Quot p` (all primes $p \ge 2$). -/
theorem asExtEmbed_preserves_dvd (p : ℕ) [Fact p.Prime] (x y : R1Quot p) :
    asExtEmbed p x ∣ asExtEmbed p y ↔ x ∣ y := by
  constructor
  · intro hdvd
    rw [R1_dvd_iff_valGe] at hdvd ⊢
    refine ⟨fun hx0 => asExtEmbed_injective p (by rw [map_zero]; exact hdvd.1 (by rw [hx0, map_zero])),
      fun a ha1 hleadx => ?_⟩
    have hleady : R1ValGe p a (asExtEmbed p y) :=
      hdvd.2 a ha1 ((asExtEmbed_preserves_leadingVal p x).mpr hleadx)
    by_cases hy0 : y = 0
    · rw [hy0]; exact r1ValGe_zero p a
    · obtain ⟨b, hb1, _, _, hleady_orig⟩ := exists_leadingVal_of_ne_zero p hy0
      have hleady_img := (asExtEmbed_preserves_leadingVal p y).mpr hleady_orig
      have hab : a ≤ b := by
        by_contra hlt
        exact hleady_img.1 (hleady b hb1 (not_le.mp hlt))
      intro q hq1 hqa
      exact hleady_orig.2 q (lt_of_lt_of_le hqa hab)
  · rintro ⟨z, rfl⟩; exact ⟨asExtEmbed p z, map_mul (asExtEmbed p) x z⟩

open scoped FirstOrder in
/-- Helper: power term $t^n$ in `FirstOrder.Language.ring`. -/
def ringTermPow {α : Type*} (t : FirstOrder.Language.ring.Term α) : ℕ → FirstOrder.Language.ring.Term α
  | 0 => FirstOrder.Language.Term.func FirstOrder.Ring.oneFunc Fin.elim0
  | n + 1 => FirstOrder.Language.Term.func FirstOrder.Ring.mulFunc ![ringTermPow t n, t]

private theorem ringTermPow_realize {R : Type*} [Ring R] [FirstOrder.Ring.CompatibleRing R]
    {α : Type*} (v : α → R) (t : FirstOrder.Language.ring.Term α) (n : ℕ) :
    (ringTermPow t n).realize v = (t.realize v) ^ n := by
  induction n with
  | zero =>
    simp [ringTermPow, FirstOrder.Ring.CompatibleRing.funMap_one]
  | succ n ih =>
    simp [ringTermPow, FirstOrder.Ring.CompatibleRing.funMap_mul, ih, pow_succ]

/-- Existential $\mathcal{L}_{\mathrm{ring}}$-formula $\varphi_{\mathrm{AS}, p}(x_0) \equiv \exists z,\; z^p + (-(x_0 \cdot z)) = 1$. -/
def critASFormula (p : ℕ) : FirstOrder.Language.ring.Formula (Fin 1) :=
  let zTerm : FirstOrder.Language.ring.Term (Fin 1 ⊕ Fin 1) :=
    FirstOrder.Language.Term.var (Sum.inr 0)
  let xTerm : FirstOrder.Language.ring.Term (Fin 1 ⊕ Fin 1) :=
    FirstOrder.Language.Term.var (Sum.inl 0)
  let negMul : FirstOrder.Language.ring.Term (Fin 1 ⊕ Fin 1) :=
    FirstOrder.Language.Term.func FirstOrder.Ring.negFunc
      ![FirstOrder.Language.Term.func FirstOrder.Ring.mulFunc ![xTerm, zTerm]]
  let lhs : FirstOrder.Language.ring.Term (Fin 1 ⊕ Fin 1) :=
    FirstOrder.Language.Term.func FirstOrder.Ring.addFunc ![ringTermPow zTerm p, negMul]
  let rhs : FirstOrder.Language.ring.Term (Fin 1 ⊕ Fin 1) :=
    FirstOrder.Language.Term.func FirstOrder.Ring.oneFunc Fin.elim0
  (lhs.bdEqual rhs).ex

theorem critASFormula_isExistential (p : ℕ) : (critASFormula p).IsExistential :=
  FirstOrder.Language.BoundedFormula.IsExistential.ex
    (FirstOrder.Language.BoundedFormula.IsExistential.of_isQF
      (FirstOrder.Language.BoundedFormula.IsQF.of_isAtomic
        (FirstOrder.Language.BoundedFormula.IsAtomic.equal _ _)))

theorem critASFormula_realize {R : Type*} [Ring R] [FirstOrder.Ring.CompatibleRing R]
    (p : ℕ) (b : R) :
    (critASFormula p).Realize (fun _ : Fin 1 => b) ↔ ∃ z : R, z ^ p - b * z = 1 := by
  unfold critASFormula FirstOrder.Language.Formula.Realize
  rw [FirstOrder.Language.BoundedFormula.realize_ex]
  constructor <;> rintro ⟨z, hz⟩ <;> refine ⟨z, ?_⟩
  · rw [FirstOrder.Language.BoundedFormula.realize_bdEqual] at hz
    simp only [FirstOrder.Language.Term.realize, FirstOrder.Ring.CompatibleRing.funMap_add,
      FirstOrder.Ring.CompatibleRing.funMap_neg, FirstOrder.Ring.CompatibleRing.funMap_mul,
      FirstOrder.Ring.CompatibleRing.funMap_one, ringTermPow_realize, Matrix.cons_val_zero,
      Matrix.cons_val_one, Sum.elim_inl, Sum.elim_inr] at hz
    rwa [sub_eq_add_neg]
  · rw [FirstOrder.Language.BoundedFormula.realize_bdEqual]
    simp only [FirstOrder.Language.Term.realize, FirstOrder.Ring.CompatibleRing.funMap_add,
      FirstOrder.Ring.CompatibleRing.funMap_neg, FirstOrder.Ring.CompatibleRing.funMap_mul,
      FirstOrder.Ring.CompatibleRing.funMap_one, ringTermPow_realize, Matrix.cons_val_zero,
      Matrix.cons_val_one, Sum.elim_inl, Sum.elim_inr]
    rwa [← sub_eq_add_neg]

open scoped FirstOrder in
/-- **TARGET 1B — HEADLINE THEOREM 2.1 ($\mathrm{Th}_{\mathcal{L}_{\mathrm{ring}}}(R_1)$ IS NOT MODEL-COMPLETE, ALL PRIMES $p \ge 2$):**
For EVERY prime $p \ge 2$, the explicit first-order $\mathcal{L}_{\mathrm{ring}}$-embedding
`emb := ringHomToLangEmbedding (asExtEmbed p) (asExtEmbed_injective p) : R1Quot p ↪[L_ring] R1Quot p`
is **NON-ELEMENTARY** (and even preserves & reflects ring divisibility `∣`): the existential
$\mathcal{L}_{\mathrm{ring}}$-formula `critASFormula p` (`∃ z, z^p - x_0 * z = 1`) fails at
`betaR1 p` yet holds at `emb (betaR1 p)`. Thus $\mathrm{Th}(R_1)$ is NOT model-complete (and
does NOT have quantifier elimination) in pure $\mathcal{L}_{\mathrm{ring}}$ or $\mathcal{L}_{\mathrm{ring}} \cup \{\mid\}$! -/
theorem R1_not_model_complete_Lring (p : ℕ) [Fact p.Prime]
    [FirstOrder.Ring.CompatibleRing (R1Quot p)] :
    ∃ (emb : R1Quot p ↪[FirstOrder.Language.ring] R1Quot p)
      (φ : FirstOrder.Language.ring.Formula (Fin 1)),
      φ.IsExistential ∧
      (∀ x y : R1Quot p, emb x ∣ emb y ↔ x ∣ y) ∧
      ¬ φ.Realize (fun _ => betaR1 p) ∧
      φ.Realize (fun _ => emb (betaR1 p)) := by
  let emb : R1Quot p ↪[FirstOrder.Language.ring] R1Quot p :=
    ringHomToLangEmbedding (asExtEmbed p) (asExtEmbed_injective p)
  refine ⟨emb, critASFormula p, critASFormula_isExistential p,
    asExtEmbed_preserves_dvd p, ?_, ?_⟩
  · rw [critASFormula_realize]; exact (asExtEmbed_kills_crit_AS p).1
  · rw [critASFormula_realize]; exact (asExtEmbed_kills_crit_AS p).2

/-! ### Part 2B: Explicit `moore4ExtEmbed` & Non-Model-Completeness in $\mathcal{L}_{\mathrm{ring}} \cup \{\mid, P_{\mathrm{AS}}\}$ ($p = 2$) -/

private theorem isZInvP_three_div_pow2 (k : ℕ) : IsZInvP 2 ((3 : ℚ) / (2 : ℚ) ^ k) :=
  ⟨3, k, by simp⟩

/-- The finite polynomial inverse $(1 + u^{1/2^{n+1}} + u^{3/2^{n+2}})^{-1} =
\sum_{k < 2^{n+1}} (u^{1/2^{n+1}} + u^{3/2^{n+2}})^k$ in `R1Quot 2`. -/
def moore4UnitInv (n : ℕ) : R1Quot 2 :=
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let δ : R1Quot 2 :=
    monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow' 2 (n + 1)) +
    monomR1 2 ((3 : ℚ) / (2 : ℚ) ^ (n + 2)) (by positivity) (isZInvP_three_div_pow2 (n + 2))
  ∑ k ∈ Finset.range (2 ^ (n + 1)), δ ^ k

private theorem moore4Delta_valGe (n : ℕ) :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    R1ValGe 2 ((1 : ℚ) / (2 : ℚ) ^ (n + 1))
      (monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow' 2 (n + 1)) +
       monomR1 2 ((3 : ℚ) / (2 : ℚ) ^ (n + 2)) (by positivity) (isZInvP_three_div_pow2 (n + 2))) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply r1ValGe_add
  · intro q hq1 hlt
    unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hlt.ne]
  · intro q hq1 hlt
    unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right]
    have hgt : (1 : ℚ) / (2 : ℚ) ^ (n + 1) < (3 : ℚ) / (2 : ℚ) ^ (n + 2) := by
      rw [pow_succ (2 : ℚ) (n + 1)]
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (n + 1) := by positivity
      rw [div_lt_div_iff₀ hpos (by positivity)]; linarith
    linarith

private theorem moore4UnitInv_mul (n : ℕ) :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    (1 + monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow' 2 (n + 1)) +
      monomR1 2 ((3 : ℚ) / (2 : ℚ) ^ (n + 2)) (by positivity) (isZInvP_three_div_pow2 (n + 2))) *
      moore4UnitInv n = 1 := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  let δ : R1Quot 2 :=
    monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow' 2 (n + 1)) +
    monomR1 2 ((3 : ℚ) / (2 : ℚ) ^ (n + 2)) (by positivity) (isZInvP_three_div_pow2 (n + 2))
  have h1add : 1 + δ = 1 - δ := by
    rw [sub_eq_add_neg]; congr 1
    exact (neg_eq_iff_add_eq_zero.mpr (CharTwo.add_self_eq_zero δ)).symm
  have hδpow : δ ^ (2 ^ (n + 1)) = 0 := by
    rw [← r1ValGe_one_iff_eq_zero 2]
    have hpow_ge : ∀ m : ℕ, R1ValGe 2 ((m : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (n + 1))) (δ ^ m) := by
      intro m; induction m with
      | zero => simp [r1ValGe_zero_all]
      | succ m ih =>
        rw [pow_succ δ m]
        have hmul := r1ValGe_mul 2 ih (moore4Delta_valGe n)
        have hcast : ((m + 1 : ℕ) : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) =
            (m : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) + (1 : ℚ) / (2 : ℚ) ^ (n + 1) := by
          push_cast; ring
        rwa [hcast]
    have h1 := hpow_ge (2 ^ (n + 1))
    have heq : ((2 ^ (n + 1) : ℕ) : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) = 1 := by
      push_cast; field_simp [(by positivity : (2 : ℚ) ^ (n + 1) ≠ 0)]
    rwa [heq] at h1
  show (1 + monomR1 2 _ _ _ + monomR1 2 _ _ _) * (∑ k ∈ Finset.range (2 ^ (n + 1)), δ ^ k) = 1
  rw [add_assoc, show monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) _ _ +
      monomR1 2 ((3 : ℚ) / (2 : ℚ) ^ (n + 2)) _ _ = δ from rfl, h1add, mul_comm, geom_sum_mul_neg,
    hδpow, sub_zero]

/-- Generator $\psi_{M4}(t^{1/2^n}) := u^{1/2^n} \cdot (1 + u^{1/2^{n+1}} + u^{3/2^{n+2}})^{-1}$ in `R1Quot 2`. -/
def moore4Gen (n : ℕ) : R1Quot 2 :=
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ n) (by positivity) (isZInvP_inv_pow' 2 n) * moore4UnitInv n

theorem moore4Gen_zero : moore4Gen 0 = 0 := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  change monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ 0) (by positivity) (isZInvP_inv_pow' 2 0) * moore4UnitInv 0 = 0
  have h0 : monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ 0) (by positivity) (isZInvP_inv_pow' 2 0) = 0 := by
    apply monomR1_eq_zero_of_ge_one'; norm_num
  rw [h0, zero_mul]

theorem moore4Gen_sq (n : ℕ) : moore4Gen (n + 1) ^ 2 = moore4Gen n := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  unfold moore4Gen; rw [mul_pow]
  have h1 : monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow' 2 (n + 1)) ^ 2 =
      monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ n) (by positivity) (isZInvP_inv_pow' 2 n) := by
    rw [monomR1_pow']; unfold monomR1; rw [mkR1_eq_iff]
    have heq : ((2 : ℕ) : ℚ) * (1 / (2 : ℚ) ^ (n + 1)) = 1 / (2 : ℚ) ^ n := by
      rw [pow_succ]; push_cast; field_simp [(by positivity : (2 : ℚ) ^ n ≠ 0)]
    rw [heq]; exact truncEq_refl _
  have h2 : moore4UnitInv (n + 1) ^ 2 = moore4UnitInv n := by
    let a1 := monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ (n + 2)) (by positivity) (isZInvP_inv_pow' 2 (n + 2))
    let b1 := monomR1 2 ((3 : ℚ) / (2 : ℚ) ^ (n + 3)) (by positivity) (isZInvP_three_div_pow2 (n + 3))
    let a0 := monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow' 2 (n + 1))
    let b0 := monomR1 2 ((3 : ℚ) / (2 : ℚ) ^ (n + 2)) (by positivity) (isZInvP_three_div_pow2 (n + 2))
    have ha : a1 ^ 2 = a0 := by
      dsimp only [a1, a0]; rw [monomR1_pow']; unfold monomR1; rw [mkR1_eq_iff]
      have heq : ((2 : ℕ) : ℚ) * (1 / (2 : ℚ) ^ (n + 2)) = 1 / (2 : ℚ) ^ (n + 1) := by
        rw [pow_succ]; push_cast; field_simp [(by positivity : (2 : ℚ) ^ (n + 1) ≠ 0)]
      rw [heq]; exact truncEq_refl _
    have hb : b1 ^ 2 = b0 := by
      dsimp only [b1, b0]; rw [monomR1_pow']; unfold monomR1; rw [mkR1_eq_iff]
      have heq : ((2 : ℕ) : ℚ) * (3 / (2 : ℚ) ^ (n + 3)) = 3 / (2 : ℚ) ^ (n + 2) := by
        rw [pow_succ]; push_cast; field_simp [(by positivity : (2 : ℚ) ^ (n + 2) ≠ 0)]
      rw [heq]; exact truncEq_refl _
    have hm1 : (1 + a1 + b1) * moore4UnitInv (n + 1) = 1 := moore4UnitInv_mul (n + 1)
    have hm0 : (1 + a0 + b0) * moore4UnitInv n = 1 := moore4UnitInv_mul n
    have hpow := congrArg (· ^ 2) hm1
    rw [mul_pow, one_pow, add_pow_char _ _ 2, add_pow_char _ _ 2, one_pow, ha, hb] at hpow
    calc moore4UnitInv (n + 1) ^ 2
        = (moore4UnitInv n * (1 + a0 + b0)) * moore4UnitInv (n + 1) ^ 2 := by
          rw [mul_comm (moore4UnitInv n), hm0, one_mul]
      _ = moore4UnitInv n * ((1 + a0 + b0) * moore4UnitInv (n + 1) ^ 2) := by ring
      _ = moore4UnitInv n := by rw [hpow, mul_one]
  rw [h1, h2]

private theorem moore4Gen_pow_iter (n k : ℕ) : moore4Gen (n + k) ^ (2 ^ k) = moore4Gen n := by
  induction k with
  | zero => simp
  | succ k ih => rw [show n + (k + 1) = (n + k) + 1 by omega, pow_succ', pow_mul, moore4Gen_sq, ih]

private theorem moore4Gen_pow_wellDef {a₁ n₁ a₂ n₂ : ℕ}
    (heq : (a₁ : ℚ) / (2 : ℚ) ^ n₁ = (a₂ : ℚ) / (2 : ℚ) ^ n₂) :
    moore4Gen n₁ ^ a₁ = moore4Gen n₂ ^ a₂ := by
  have hle_case : ∀ a b n m : ℕ, n ≤ m → (a : ℚ) / (2 : ℚ) ^ n = (b : ℚ) / (2 : ℚ) ^ m →
      moore4Gen n ^ a = moore4Gen m ^ b := by
    intro a b n m hnm hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hb : b = a * 2 ^ k := by
      have h1 : (a : ℚ) * (2 : ℚ) ^ k = (b : ℚ) := by
        have hm := congrArg (· * (2 : ℚ) ^ (n + k)) hq
        rw [div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ (n + k) ≠ 0), pow_add,
          ← mul_assoc, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ n ≠ 0)] at hm
        exact hm
      exact_mod_cast h1.symm
    rw [hb, mul_comm, pow_mul, moore4Gen_pow_iter]
  rcases le_total n₁ n₂ with h | h
  · exact hle_case a₁ a₂ n₁ n₂ h heq
  · exact (hle_case a₂ a₁ n₂ n₁ h heq.symm).symm

/-- Image of $t^q$ ($q \in \mathbb{Z}[1/2]_{\ge 0}$) under the degree-4 Moore embedding $\psi_{M4}$. -/
def moore4Monom (q : ℚ) : R1Quot 2 := by
  classical
  exact if h : ∃ an : ℕ × ℕ, q = (an.1 : ℚ) / (2 : ℚ) ^ an.2 then
    moore4Gen (Classical.choose h).2 ^ (Classical.choose h).1
  else 0

theorem moore4Monom_eq (a n : ℕ) :
    moore4Monom ((a : ℚ) / (2 : ℚ) ^ n) = moore4Gen n ^ a := by
  classical
  have hex : ∃ an : ℕ × ℕ, (a : ℚ) / (2 : ℚ) ^ n = (an.1 : ℚ) / (2 : ℚ) ^ an.2 := ⟨(a, n), rfl⟩
  unfold moore4Monom; simp only [hex, ↓reduceDIte]
  exact moore4Gen_pow_wellDef (Classical.choose_spec hex).symm

private theorem moore4Monom_zero : moore4Monom 0 = 1 := by
  have h := moore4Monom_eq 0 0; simpa using h

private theorem moore4Monom_ge_one {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP 2 q) (hq1 : 1 ≤ q) :
    moore4Monom q = 0 := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨a, n, rfl⟩ := exists_nat_div_pow_of_nonneg_isZInvP 2 hq0 hqp
  simp only [Nat.cast_ofNat] at hq1 ⊢
  rw [moore4Monom_eq]
  have hge : 2 ^ n ≤ a := by
    have : (2 : ℚ) ^ n ≤ (a : ℚ) := by
      have hm := mul_le_mul_of_nonneg_right hq1 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ n)
      rwa [one_mul, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ n ≠ 0)] at hm
    exact_mod_cast this
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
  rw [pow_add, show moore4Gen n ^ 2 ^ n = moore4Gen 0 from by simpa using moore4Gen_pow_iter 0 n,
    moore4Gen_zero, zero_mul]

private theorem moore4Monom_add {q₁ q₂ : ℚ}
    (h10 : 0 ≤ q₁) (h1p : IsZInvP 2 q₁) (h20 : 0 ≤ q₂) (h2p : IsZInvP 2 q₂) :
    moore4Monom (q₁ + q₂) = moore4Monom q₁ * moore4Monom q₂ := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨a₁, n₁, rfl⟩ := exists_nat_div_pow_of_nonneg_isZInvP 2 h10 h1p
  obtain ⟨a₂, n₂, rfl⟩ := exists_nat_div_pow_of_nonneg_isZInvP 2 h20 h2p
  simp only [Nat.cast_ofNat]
  let N := max n₁ n₂
  have hq1 : (a₁ : ℚ) / (2 : ℚ) ^ n₁ = ((a₁ * 2 ^ (N - n₁) : ℕ) : ℚ) / (2 : ℚ) ^ N := by
    have hpow : (2 : ℚ) ^ N = (2 : ℚ) ^ n₁ * (2 : ℚ) ^ (N - n₁) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_max_left _ _)]
    push_cast; rw [hpow]; field_simp [(by positivity : (2 : ℚ) ^ n₁ ≠ 0), (by positivity : (2 : ℚ) ^ (N - n₁) ≠ 0)]
  have hq2 : (a₂ : ℚ) / (2 : ℚ) ^ n₂ = ((a₂ * 2 ^ (N - n₂) : ℕ) : ℚ) / (2 : ℚ) ^ N := by
    have hpow : (2 : ℚ) ^ N = (2 : ℚ) ^ n₂ * (2 : ℚ) ^ (N - n₂) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_max_right _ _)]
    push_cast; rw [hpow]; field_simp [(by positivity : (2 : ℚ) ^ n₂ ≠ 0), (by positivity : (2 : ℚ) ^ (N - n₂) ≠ 0)]
  rw [hq1, hq2, ← add_div, ← Nat.cast_add, moore4Monom_eq, moore4Monom_eq, moore4Monom_eq, pow_add]

theorem moore4Monom_leadingVal {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hqp : IsZInvP 2 q) :
    r1Coeff 2 q hq1 (moore4Monom q) = 1 ∧
    ∀ y : ℚ, (hy : y < q) → r1Coeff 2 y (lt_trans hy hq1) (moore4Monom q) = 0 := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨a, n, rfl⟩ := exists_nat_div_pow_of_nonneg_isZInvP 2 hq0 hqp
  simp only [Nat.cast_ofNat] at hq1 ⊢
  rw [moore4Monom_eq]; unfold moore4Gen; rw [mul_pow, monomR1_pow']
  -- `moore4UnitInv n = 1 + m` with `R1ValGe 2 (1 / 2^(n+1)) m`!
  let δ : R1Quot 2 :=
    monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow' 2 (n + 1)) +
    monomR1 2 ((3 : ℚ) / (2 : ℚ) ^ (n + 2)) (by positivity) (isZInvP_three_div_pow2 (n + 2))
  have hu_split : ∃ m : R1Quot 2, moore4UnitInv n = 1 + m ∧ R1ValGe 2 ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) m := by
    have hpos : 0 < 2 ^ (n + 1) := by positivity
    refine ⟨∑ k ∈ (Finset.range (2 ^ (n + 1))).erase 0, δ ^ k, ?_, ?_⟩
    · unfold moore4UnitInv; dsimp only [δ]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hpos), pow_zero]
    · intro r hr1 hrlt
      rw [r1Coeff_sum]; apply Finset.sum_eq_zero; intro k hk
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hk)
      have hdk : R1ValGe 2 ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) (δ ^ k) := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
        rw [pow_succ δ k']
        have hmul := r1ValGe_mul 2 (r1ValGe_zero_all 2 (δ ^ k')) (moore4Delta_valGe n)
        rw [zero_add] at hmul
        exact hmul
      exact hdk r hr1 hrlt
  obtain ⟨m, hm_eq, hm_ge⟩ := hu_split
  -- Therefore `(moore4UnitInv n) ^ a = 1 + m'` with `R1ValGe 2 (1 / 2^(n+1)) m'`!
  have hpow_u : ∀ k : ℕ, ∃ m' : R1Quot 2, (1 + m) ^ k = 1 + m' ∧ R1ValGe 2 ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) m' := by
    intro k; induction k with
    | zero => exact ⟨0, by simp, r1ValGe_zero 2 _⟩
    | succ k ih =>
      obtain ⟨m', hm'eq, hm'ge⟩ := ih
      refine ⟨m' + m + m' * m, by rw [pow_succ, hm'eq]; ring, ?_⟩
      apply r1ValGe_add 2 (r1ValGe_add 2 hm'ge hm_ge)
      apply r1ValGe_mono 2 _ (r1ValGe_mul 2 hm'ge hm_ge)
      have : (0 : ℚ) ≤ (1 : ℚ) / (2 : ℚ) ^ (n + 1) := by positivity
      linarith
  obtain ⟨m', hm'eq, hm'ge⟩ := hpow_u a
  rw [hm_eq, hm'eq, mul_add, mul_one]
  have hqa : ((a : ℕ) : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ n) = (a : ℚ) / (2 : ℚ) ^ n := by ring
  have hprod_ge : R1ValGe 2 ((a : ℚ) / (2 : ℚ) ^ n + (1 : ℚ) / (2 : ℚ) ^ (n + 1))
      (monomR1 2 (((a : ℕ) : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ n)) (by positivity)
        (isZInvP_mul (isZInvP_intCast 2 a) (isZInvP_inv_pow' 2 n)) * m') := by
    have hmon_ge : R1ValGe 2 ((a : ℚ) / (2 : ℚ) ^ n)
        (monomR1 2 (((a : ℕ) : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ n)) (by positivity)
          (isZInvP_mul (isZInvP_intCast 2 a) (isZInvP_inv_pow' 2 n))) := by
      intro r hr1 hrlt; unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right]
      linarith
    exact r1ValGe_mul 2 hmon_ge hm'ge
  have hδpos : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ (n + 1) := by positivity
  constructor
  · rw [r1Coeff_add, hprod_ge _ hq1 (by linarith), add_zero]
    unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_left hqa.symm]
  · intro y hy
    rw [r1Coeff_add, hprod_ge y (lt_trans hy hq1) (by linarith), add_zero]
    unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]

/-- **TARGET 1B — EXPLICIT DEGREE-4 MOORE EXTENSION EMBEDDING $\psi_{M4} : R_1 \hookrightarrow R_1$ ($p = 2$):**
Models $R_1 = R(L) \hookrightarrow R(L(w)) \cong R_1$ ($w^4 + w^2 + w = t^{-1}$, $s = w^{-1}$,
$t = s^4 / (1 + s^2 + s^3)$) via $t^{1/2^n} \mapsto u^{1/2^n}(1 + u^{1/2^{n+1}} + u^{3/2^{n+2}})^{-1}$! -/
def moore4ExtEmbed : R1Quot 2 →+* R1Quot 2 := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let subHom : R1Subring 2 →+* R1Quot 2 :=
    { toFun := fun f => ∑ q ∈ f.2.2.toFinset, mkScalar 2 (f.1.coeff q) * moore4Monom q
      map_zero' := by simp
      map_one' := by
        have h1 : (1 : R1Subring 2).1 = HahnSeries.single (0 : ℚ) (1 : ZMod 2) := rfl
        have hsupp : (1 : R1Subring 2).2.2.toFinset = {0} := by
          ext q; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, mem_supp, h1,
            HahnSeries.coeff_single]
          by_cases h : 0 = q
          · subst h; simp
          · simp [Ne.symm h]
        rw [hsupp, Finset.sum_singleton, h1, HahnSeries.coeff_single_same, mkScalar_one,
          moore4Monom_zero, one_mul]
      map_add' := fun a b => by
        let S := a.2.2.toFinset ∪ b.2.2.toFinset
        have hS (f : R1Subring 2) (hf : f.2.2.toFinset ⊆ S) :
            ∑ q ∈ f.2.2.toFinset, mkScalar 2 (f.1.coeff q) * moore4Monom q =
              ∑ q ∈ S, mkScalar 2 (f.1.coeff q) * moore4Monom q := by
          apply Finset.sum_subset hf; intro q _ hnot
          rw [Set.Finite.mem_toFinset, mem_supp, not_not] at hnot
          rw [hnot, mkScalar_zero, zero_mul]
        have hab_sub : (a + b).2.2.toFinset ⊆ S := by
          intro q hq; rw [Set.Finite.mem_toFinset, mem_supp] at hq
          change (a.1 + b.1).coeff q ≠ 0 at hq; rw [HahnSeries.coeff_add] at hq
          by_cases ha : a.1.coeff q = 0
          · rw [ha, zero_add] at hq; exact Finset.mem_union_right _ (b.2.2.mem_toFinset.mpr (mem_supp.mpr hq))
          · exact Finset.mem_union_left _ (a.2.2.mem_toFinset.mpr (mem_supp.mpr ha))
        rw [hS (a + b) hab_sub, hS a Finset.subset_union_left, hS b Finset.subset_union_right,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro q _
        change mkScalar 2 ((a.1 + b.1).coeff q) * moore4Monom q = _
        rw [HahnSeries.coeff_add, mkScalar_add, add_mul]
      map_mul' := fun a b => by
        let Sa := a.2.2.toFinset
        let Sb := b.2.2.toFinset
        let Sab := (a * b).2.2.toFinset
        let S := Sa.image₂ (· + ·) Sb
        have hsub : Sab ⊆ S := by
          intro q hq; rw [Set.Finite.mem_toFinset, mem_supp] at hq
          change (a.1 * b.1).coeff q ≠ 0 at hq; rw [HahnSeries.coeff_mul] at hq
          obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
          rw [Finset.mem_antidiagonal] at ht
          exact Finset.mem_image₂.mpr
            ⟨t.1, a.2.2.mem_toFinset.mpr ht.1, t.2, b.2.2.mem_toFinset.mpr ht.2.1, ht.2.2⟩
        have hlhs : ∑ q ∈ Sab, mkScalar 2 ((a * b).1.coeff q) * moore4Monom q =
            ∑ q ∈ S, mkScalar 2 ((a * b).1.coeff q) * moore4Monom q := by
          apply Finset.sum_subset hsub; intro q _ hnot
          rw [Set.Finite.mem_toFinset, mem_supp, not_not] at hnot
          rw [hnot, mkScalar_zero, zero_mul]
        rw [hlhs, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        have hterm (q : ℚ) :
            mkScalar 2 ((a * b).1.coeff q) * moore4Monom q =
              ∑ p₁ ∈ Sa, ∑ p₂ ∈ Sb, if p₁ + p₂ = q then
                (mkScalar 2 (a.1.coeff p₁) * moore4Monom p₁) *
                  (mkScalar 2 (b.1.coeff p₂) * moore4Monom p₂) else 0 := by
          change mkScalar 2 ((a.1 * b.1).coeff q) * moore4Monom q = _
          rw [HahnSeries.coeff_mul]
          have hanti : ∑ t ∈ Finset.antidiagonal a.1.isPWO_support b.1.isPWO_support q,
                a.1.coeff t.1 * b.1.coeff t.2 =
              ∑ p₁ ∈ Sa, ∑ p₂ ∈ Sb, if p₁ + p₂ = q then a.1.coeff p₁ * b.1.coeff p₂ else 0 := by
            rw [← Finset.sum_product', ← Finset.sum_filter]
            apply Finset.sum_congr
            · ext t; simp only [Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_product,
                Sa, Sb, Set.Finite.mem_toFinset]
              exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
            · intro _ _; rfl
          rw [hanti, mkScalar_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro p₁ hp₁
          rw [mkScalar_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro p₂ hp₂
          split_ifs with heq
          · subst heq
            have h1 := a.2.1 p₁ (a.2.2.mem_toFinset.mp hp₁)
            have h2 := b.2.1 p₂ (b.2.2.mem_toFinset.mp hp₂)
            rw [mkScalar_mul, moore4Monom_add h1.1 h1.2 h2.1 h2.2]; ring
          · rw [mkScalar_zero, zero_mul]
        simp_rw [hterm]
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p₁ hp₁
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p₂ hp₂
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image₂.mpr ⟨p₁, hp₁, p₂, hp₂, rfl⟩)] }
  exact Ideal.Quotient.lift (R1TruncIdeal 2) subHom (by
    intro f hf
    dsimp only [subHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    apply Finset.sum_eq_zero; intro q hq
    have hmem := f.2.2.mem_toFinset.mp hq
    have hge1 : 1 ≤ q := by by_contra hlt; exact (mem_supp.mp hmem) (hf q (not_le.mp hlt))
    rw [moore4Monom_ge_one (f.2.1 q hmem).1 (f.2.1 q hmem).2 hge1, mul_zero])

theorem moore4ExtEmbed_monom {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP 2 q) :
    moore4ExtEmbed (monomR1 2 q hq0 hqp) = moore4Monom q := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  unfold moore4ExtEmbed monomR1 mkR1
  rw [Ideal.Quotient.lift_mk]
  dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hsupp : (inR1_single hq0 hqp (1 : ZMod 2)).2.toFinset = {q} := by
    ext r; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, mem_supp, HahnSeries.coeff_single]
    by_cases h : q = r
    · subst h; simp
    · simp [Ne.symm h]
  rw [hsupp, Finset.sum_singleton, tQ, HahnSeries.coeff_single_same, mkScalar_one, one_mul]

theorem moore4ExtEmbed_preserves_leadingVal {a : ℚ} {ha1 : a < 1} (x : R1Quot 2) :
    HasLeadingVal 2 a ha1 (moore4ExtEmbed x) ↔ HasLeadingVal 2 a ha1 x := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hval_eval : ∀ (z : R1Quot 2) (b : ℚ) (hb1 : b < 1),
      HasLeadingVal 2 b hb1 z → HasLeadingVal 2 b hb1 (moore4ExtEmbed z) := by
    intro z b hb1 hlead
    induction z using Quotient.inductionOn' with
    | h fx =>
      have hfx_in : InR1 2 fx.1 := fx.2
      have hmk : Quotient.mk'' fx = mkR1 2 fx.1 hfx_in := rfl
      have hmk' : Quotient.mk'' fx = Ideal.Quotient.mk (R1TruncIdeal 2) fx := rfl
      rw [hmk] at hlead; rw [hmk']
      have heval_le : ∀ y : ℚ, (hy1 : y < 1) → y ≤ b →
          r1Coeff 2 y hy1 (moore4ExtEmbed (Ideal.Quotient.mk (R1TruncIdeal 2) fx)) = fx.1.coeff y := by
        intro y hy1 hyb
        unfold moore4ExtEmbed; rw [Ideal.Quotient.lift_mk]
        dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [r1Coeff_sum]
        by_cases hy_mem : y ∈ fx.2.2.toFinset
        · rw [Finset.sum_eq_single y]
          · have hqm := fx.2.2.mem_toFinset.mp hy_mem
            rw [r1Coeff_mkScalar_mul, (moore4Monom_leadingVal (hfx_in.1 y hqm).1 hy1 (hfx_in.1 y hqm).2).1, mul_one]
          · intro q hq hqy
            have hqm := fx.2.2.mem_toFinset.mp hq
            rw [r1Coeff_mkScalar_mul]
            by_cases hlt : q < y
            · have hq0 := hlead.2 q (lt_of_lt_of_le hlt hyb)
              rw [r1Coeff_mkR1] at hq0; rw [hq0, zero_mul]
            · have hgt : y < q := lt_of_le_of_ne (not_lt.mp hlt) hqy.symm
              by_cases hq1 : q < 1
              · rw [(moore4Monom_leadingVal (hfx_in.1 q hqm).1 hq1 (hfx_in.1 q hqm).2).2 y hgt, mul_zero]
              · rw [moore4Monom_ge_one (hfx_in.1 q hqm).1 (hfx_in.1 q hqm).2 (not_lt.mp hq1), r1Coeff_zero, mul_zero]
          · intro hnot; exact absurd hy_mem hnot
        · have hy0 : fx.1.coeff y = 0 := by
            by_contra hne; exact hy_mem (fx.2.2.mem_toFinset.mpr (mem_supp.mpr hne))
          rw [hy0]; apply Finset.sum_eq_zero; intro q hq
          have hqm := fx.2.2.mem_toFinset.mp hq
          have hqy : q ≠ y := fun h => hy_mem (h ▸ hq)
          rw [r1Coeff_mkScalar_mul]
          by_cases hlt : q < y
          · have hq0 := hlead.2 q (lt_of_lt_of_le hlt hyb)
            rw [r1Coeff_mkR1] at hq0; rw [hq0, zero_mul]
          · have hgt : y < q := lt_of_le_of_ne (not_lt.mp hlt) hqy.symm
            by_cases hq1 : q < 1
            · rw [(moore4Monom_leadingVal (hfx_in.1 q hqm).1 hq1 (hfx_in.1 q hqm).2).2 y hgt, mul_zero]
            · rw [moore4Monom_ge_one (hfx_in.1 q hqm).1 (hfx_in.1 q hqm).2 (not_lt.mp hq1), r1Coeff_zero, mul_zero]
      refine ⟨?_, fun y hy => ?_⟩
      · rw [heval_le b hb1 le_rfl]; exact hlead.1
      · rw [heval_le y (lt_trans hy hb1) hy.le]
        have h0 := hlead.2 y hy; rwa [r1Coeff_mkR1] at h0
  constructor
  · intro hlead_img
    have hx_ne : x ≠ 0 := by
      intro hx0; rw [hx0, map_zero] at hlead_img
      exact hlead_img.1 (r1Coeff_zero 2 a ha1)
    obtain ⟨b, hb1, _, _, hlead_x⟩ := exists_leadingVal_of_ne_zero 2 hx_ne
    have hab : a = b := leadingVal_unique 2 hlead_img (hval_eval x b hb1 hlead_x)
    subst hab; exact hlead_x
  · exact hval_eval x a ha1

theorem moore4ExtEmbed_injective : Function.Injective moore4ExtEmbed := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [injective_iff_map_eq_zero]
  intro x hx; by_contra hne
  obtain ⟨a, ha1, _, _, hlead⟩ := exists_leadingVal_of_ne_zero 2 hne
  have himg := (moore4ExtEmbed_preserves_leadingVal x).mpr hlead
  rw [hx] at himg; exact himg.1 (r1Coeff_zero 2 a ha1)

theorem moore4ExtEmbed_preserves_dvd (x y : R1Quot 2) :
    moore4ExtEmbed x ∣ moore4ExtEmbed y ↔ x ∣ y := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  constructor
  · intro hdvd
    rw [R1_dvd_iff_valGe] at hdvd ⊢
    refine ⟨fun hx0 => moore4ExtEmbed_injective (by rw [map_zero]; exact hdvd.1 (by rw [hx0, map_zero])),
      fun a ha1 hleadx => ?_⟩
    have hleady := hdvd.2 a ha1 ((moore4ExtEmbed_preserves_leadingVal x).mpr hleadx)
    by_cases hy0 : y = 0
    · rw [hy0]; exact r1ValGe_zero 2 a
    · obtain ⟨b, hb1, _, _, hleady_orig⟩ := exists_leadingVal_of_ne_zero 2 hy0
      have hleady_img := (moore4ExtEmbed_preserves_leadingVal y).mpr hleady_orig
      have hab : a ≤ b := by by_contra hlt; exact hleady_img.1 (hleady b hb1 (not_le.mp hlt))
      intro q hq1 hqa; exact hleady_orig.2 q (lt_of_lt_of_le hqa hab)
  · rintro ⟨z, rfl⟩; exact ⟨moore4ExtEmbed z, map_mul moore4ExtEmbed x z⟩

private theorem isZInvP_one_div_4 : IsZInvP 2 ((1 : ℚ) / 4) := ⟨1, 2, by norm_num⟩

/-- **Exact 3-line kill of the degree-4 Moore equation under `moore4ExtEmbed`:**
At $\alpha = t^{1/4}$, $z^4 + \alpha^2 z^2 + \alpha^3 z = 1$ has NO solution in `R1Quot 2`,
yet its image under `moore4ExtEmbed` IS solved by $V = \mathrm{moore4UnitInv}\,2 = (1 + u^{1/8} + u^{3/16})^{-1}$! -/
theorem moore4ExtEmbed_kills_moore4 :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    let α : R1Quot 2 := monomR1 2 ((1 : ℚ) / 4) (by norm_num) isZInvP_one_div_4
    (¬ ∃ z : R1Quot 2, z ^ 4 + α ^ 2 * z ^ 2 + α ^ 3 * z = 1) ∧
    (∃ z : R1Quot 2, z ^ 4 + (moore4ExtEmbed α) ^ 2 * z ^ 2 + (moore4ExtEmbed α) ^ 3 * z = 1) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  intro _ α
  constructor
  · rintro ⟨z, hz⟩
    induction z using Quotient.inductionOn' with
    | h fz =>
      have hfz_in : InR1 2 fz.1 := fz.2
      have hmk : Quotient.mk'' fz = mkR1 2 fz.1 hfz_in := rfl
      rw [hmk] at hz
      have hα2 : α ^ 2 = mkR1 2 (tQ 2 (1 / 2)) (inR1_single (by norm_num) ⟨1, 1, by norm_num⟩ 1) := by
        dsimp only [α]; rw [monomR1_pow']; unfold monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
      have hα3 : α ^ 3 = mkR1 2 (tQ 2 (3 / 4)) (inR1_single (by norm_num) ⟨3, 2, by norm_num⟩ 1) := by
        dsimp only [α]; rw [monomR1_pow']; unfold monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
      rw [hα2, hα3, ← mkR1_pow, ← mkR1_pow, ← mkR1_mul, ← mkR1_mul, ← mkR1_add, ← mkR1_add,
        show (1 : R1Quot 2) = mkR1 2 1 (inR1_one 2) from rfl, mkR1_eq_iff] at hz
      exact moore4_double_critical_separation.1 ⟨fz.1, hfz_in, hz⟩
  · refine ⟨moore4UnitInv 2, ?_⟩
    have hα_img : moore4ExtEmbed α = moore4Gen 2 := by
      dsimp only [α]; rw [moore4ExtEmbed_monom]
      have h14 : ((1 : ℚ) / 4) = ((1 : ℕ) : ℚ) / (2 : ℚ) ^ 2 := by norm_num
      rw [h14, moore4Monom_eq, pow_one]
    rw [hα_img]; unfold moore4Gen
    let u14 := monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ 2) (by positivity) (isZInvP_inv_pow' 2 2)
    let a := monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ 3) (by positivity) (isZInvP_inv_pow' 2 3)
    let b := monomR1 2 ((3 : ℚ) / (2 : ℚ) ^ 4) (by positivity) (isZInvP_three_div_pow2 4)
    have ha4 : a ^ 4 = u14 ^ 2 := by
      dsimp only [a, u14]; rw [monomR1_pow', monomR1_pow']; unfold monomR1; rw [mkR1_eq_iff]
      norm_num; exact truncEq_refl _
    have hb4 : b ^ 4 = u14 ^ 3 := by
      dsimp only [b, u14]; rw [monomR1_pow', monomR1_pow']; unfold monomR1; rw [mkR1_eq_iff]
      norm_num; exact truncEq_refl _
    have hm : (1 + a + b) * moore4UnitInv 2 = 1 := moore4UnitInv_mul 2
    have hm4 := congrArg (· ^ 4) hm
    have hpow4_add : ∀ x y : R1Quot 2, (x + y) ^ 4 = x ^ 4 + y ^ 4 := fun x y => by
      have h2 := add_pow_char x y 2
      calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
        _ = (x ^ 2 + y ^ 2) ^ 2 := by rw [h2]
        _ = (x ^ 2) ^ 2 + (y ^ 2) ^ 2 := add_pow_char _ _ 2
        _ = x ^ 4 + y ^ 4 := by ring
    rw [mul_pow, one_pow, hpow4_add, hpow4_add, one_pow, ha4, hb4] at hm4
    calc moore4UnitInv 2 ^ 4 + (u14 * moore4UnitInv 2) ^ 2 * moore4UnitInv 2 ^ 2 +
            (u14 * moore4UnitInv 2) ^ 3 * moore4UnitInv 2
        = (1 + u14 ^ 2 + u14 ^ 3) * moore4UnitInv 2 ^ 4 := by ring
      _ = 1 := hm4

/-- `M4Subfield` is closed under square roots (`hahnFrobInv 2`), i.e., `M4Subfield` is perfect! -/
theorem M4Subfield_perfect {f : HSeries 2} (hf : f ∈ M4Subfield) :
    hahnFrobInv 2 f ∈ M4Subfield := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  -- `hahnFrobInv 2` is a ring homomorphism on `HSeries 2` (and preserves inverses)!
  have hfrob_add : ∀ x y : HSeries 2, hahnFrobInv 2 (x + y) = hahnFrobInv 2 x + hahnFrobInv 2 y := by
    intro x y; ext q
    change (x + y).coeff (2 * q) = x.coeff (2 * q) + y.coeff (2 * q)
    exact HahnSeries.coeff_add
  have hfrob_mul : ∀ x y : HSeries 2, hahnFrobInv 2 (x * y) = hahnFrobInv 2 x * hahnFrobInv 2 y := by
    intro x y
    have hsq : (hahnFrobInv 2 (x * y)) ^ 2 = (hahnFrobInv 2 x * hahnFrobInv 2 y) ^ 2 := by
      rw [mul_pow, hahnFrobInv_pow_p, hahnFrobInv_pow_p, hahnFrobInv_pow_p]
    have hsub : (hahnFrobInv 2 (x * y) + hahnFrobInv 2 x * hahnFrobInv 2 y) ^ 2 = 0 := by
      rw [hSeries2_add_sq', hsq, hSeries2_add_self']
    have hzero : hahnFrobInv 2 (x * y) + hahnFrobInv 2 x * hahnFrobInv 2 y = 0 := eq_zero_of_pow_eq_zero hsub
    calc hahnFrobInv 2 (x * y) = hahnFrobInv 2 (x * y) + 0 := (add_zero _).symm
      _ = hahnFrobInv 2 (x * y) + (hahnFrobInv 2 x * hahnFrobInv 2 y + hahnFrobInv 2 x * hahnFrobInv 2 y) := by
            rw [hSeries2_add_self']
      _ = (hahnFrobInv 2 (x * y) + hahnFrobInv 2 x * hahnFrobInv 2 y) + hahnFrobInv 2 x * hahnFrobInv 2 y := by ring
      _ = hahnFrobInv 2 x * hahnFrobInv 2 y := by rw [hzero, zero_add]
  have hfrob_one : hahnFrobInv 2 1 = 1 := by
    have hsq : (hahnFrobInv 2 1 + 1) ^ 2 = 0 := by
      rw [hSeries2_add_sq', hahnFrobInv_pow_p, one_pow, hSeries2_add_self']
    have h0 := eq_zero_of_pow_eq_zero hsq
    calc hahnFrobInv 2 1 = (hahnFrobInv 2 1 + 1) + 1 := by rw [add_assoc, hSeries2_add_self', add_zero]
      _ = 1 := by rw [h0, zero_add]
  have hfrob_zero : hahnFrobInv 2 0 = 0 := by
    ext q; change (0 : HSeries 2).coeff (2 * q) = 0; simp
  have hfrob_inv : ∀ x : HSeries 2, hahnFrobInv 2 (x⁻¹) = (hahnFrobInv 2 x)⁻¹ := by
    intro x
    by_cases hx : x = 0
    · rw [hx, inv_zero, hfrob_zero, inv_zero]
    · have hfx : hahnFrobInv 2 x ≠ 0 := fun h0 => hx (by rw [← hahnFrobInv_pow_p 2 x, h0, zero_pow (by decide)])
      have hmul : hahnFrobInv 2 x * hahnFrobInv 2 (x⁻¹) = 1 := by
        rw [← hfrob_mul, mul_inv_cancel₀ hx, hfrob_one]
      exact (inv_eq_of_mul_eq_one_right hmul).symm
  have htower : ∀ {E : Subfield (HSeries 2)}, IsCompleteM4Tower E →
      ∃ E' : Subfield (HSeries 2), IsCompleteM4Tower E' ∧ ∀ x ∈ E, hahnFrobInv 2 x ∈ E' := by
    intro E hE; induction hE with
    | base N =>
      refine ⟨KNSubfield (N + 1), IsCompleteM4Tower.base (N + 1), fun x hx q hq => ?_⟩
      rw [mem_supp] at hq
      change x.coeff (2 * q) ≠ 0 at hq
      obtain ⟨m, hm⟩ := hx (2 * q) (mem_supp.mpr hq)
      refine ⟨m, ?_⟩
      rw [pow_succ]
      have h1 : (2 : ℚ) * q = (m : ℚ) / (2 : ℚ) ^ N := hm
      field_simp [(by positivity : (2 : ℚ) ^ N ≠ 0)] at h1 ⊢
      linarith
    | @step E₀ hE' a ha ih =>
      obtain ⟨E₁, hE₁, hmap⟩ := ih
      let a' := hahnFrobInv 2 a
      let E₂ := Subfield.closure (insert (moore4SolveHahn a') (E₁ : Set (HSeries 2)))
      refine ⟨E₂, IsCompleteM4Tower.step hE₁ a' (hmap a ha), ?_⟩
      -- Show `{x | hahnFrobInv 2 x ∈ E₂}` is a subfield containing `E₀` and `moore4SolveHahn a`!
      let P : Subfield (HSeries 2) :=
        { carrier := {x | hahnFrobInv 2 x ∈ E₂}
          mul_mem' := fun hx hy => by change hahnFrobInv 2 (_ * _) ∈ E₂; rw [hfrob_mul]; exact E₂.mul_mem hx hy
          one_mem' := by change hahnFrobInv 2 1 ∈ E₂; rw [hfrob_one]; exact E₂.one_mem
          add_mem' := fun hx hy => by change hahnFrobInv 2 (_ + _) ∈ E₂; rw [hfrob_add]; exact E₂.add_mem hx hy
          zero_mem' := by change hahnFrobInv 2 0 ∈ E₂; rw [hfrob_zero]; exact E₂.zero_mem
          neg_mem' := fun hx => by change hahnFrobInv 2 (-_) ∈ E₂; rw [hSeries2_neg_eq']; exact hx
          inv_mem' := fun {x} hx => by change hahnFrobInv 2 x⁻¹ ∈ E₂; rw [hfrob_inv]; exact E₂.inv_mem hx }
      have hle : Subfield.closure (insert (moore4SolveHahn a) (E₀ : Set (HSeries 2))) ≤ P := by
        rw [Subfield.closure_le]
        intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hxE
        · -- `hahnFrobInv 2 (moore4SolveHahn a) = moore4SolveHahn a'` by `hSeries2_moore4_unique`!
          have heq : hahnFrobInv 2 (moore4SolveHahn a) = moore4SolveHahn a' := by
            apply hSeries2_moore4_unique
            have hspec := moore4SolveHahn_spec a
            have h4 : (hahnFrobInv 2 (moore4SolveHahn a)) ^ 4 =
                hahnFrobInv 2 (moore4SolveHahn a ^ 4) := by
              have h2 : ∀ z : HSeries 2, hahnFrobInv 2 (z ^ 2) = hahnFrobInv 2 z ^ 2 := fun z => by
                rw [sq, sq, hfrob_mul]
              calc hahnFrobInv 2 (moore4SolveHahn a) ^ 4
                  = (hahnFrobInv 2 (moore4SolveHahn a) ^ 2) ^ 2 := by ring
                _ = hahnFrobInv 2 ((moore4SolveHahn a ^ 2) ^ 2) := by rw [← h2, ← h2]
                _ = hahnFrobInv 2 (moore4SolveHahn a ^ 4) := by congr 1; ring
            have h2' : (hahnFrobInv 2 (moore4SolveHahn a)) ^ 2 =
                hahnFrobInv 2 (moore4SolveHahn a ^ 2) := by rw [sq, sq, hfrob_mul]
            rw [h4, h2', ← hfrob_add, ← hfrob_add, hspec, moore4SolveHahn_spec a']
          change hahnFrobInv 2 (moore4SolveHahn a) ∈ E₂
          rw [heq]; exact Subfield.subset_closure (Set.mem_insert _ _)
        · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (hmap x hxE))
      exact fun x hx => hle hx
  obtain ⟨E, hE, hfE⟩ := hf
  obtain ⟨E', hE', hmap⟩ := htower hE
  exact ⟨E', hE', hmap f hfE⟩

/-- **TARGET 1B — FULL BINARY ARTIN–SCHREIER PRESERVATION & REFLECTION FOR `moore4ExtEmbed`:**
Via the exact factorization $\theta \circ \psi_{M4} = \mathrm{r1ToRM4} : R_1 \hookrightarrow R(M_{M4})$
(sending $u^{1/2^n} \mapsto (w_0^{-4})^{1/2^n} \bmod t$ where $w_0^4 + w_0^2 + w_0 = t^{-1}$ in $M_{M4}$),
`moore4ExtEmbed` preserves AND reflects ALL binary Artin–Schreier predicates $P_{\mathrm{AS}}(b, c)$! -/
theorem moore4ExtEmbed_preserves_and_reflects_AS (b c : R1Quot 2) :
    (∃ z : R1Quot 2, z ^ 2 - moore4ExtEmbed b * z = moore4ExtEmbed c) ↔
    (∃ z : R1Quot 2, z ^ 2 - b * z = c) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  constructor
  swap
  · rintro ⟨z, hz⟩
    exact ⟨moore4ExtEmbed z, by rw [← map_pow, ← map_mul, ← map_sub, hz]⟩
  · -- Construct `theta : R1Quot 2 →+* RM4Quot` with `theta.comp moore4ExtEmbed = r1ToRM4`!
    have ht_neg1_M4 : tQ 2 (-1) ∈ M4Subfield :=
      ⟨KNSubfield 0, IsCompleteM4Tower.base 0, fun q hq => by
        rw [mem_supp, tQ, HahnSeries.coeff_single] at hq
        split_ifs at hq with heq
        · exact ⟨-1, by rw [heq]; norm_num⟩
        · exact (hq rfl).elim⟩
    have ht_1_M4 : tQ 2 1 ∈ M4Subfield :=
      ⟨KNSubfield 0, IsCompleteM4Tower.base 0, fun q hq => by
        rw [mem_supp, tQ, HahnSeries.coeff_single] at hq
        split_ifs at hq with heq
        · exact ⟨1, by rw [heq]; norm_num⟩
        · exact (hq rfl).elim⟩
    let w0 : HSeries 2 := moore4SolveHahn (tQ 2 (-1))
    have hw0_M4 : w0 ∈ M4Subfield := M4Subfield_moore4_closed ht_neg1_M4
    have hw0_spec : w0 ^ 4 + w0 ^ 2 + w0 = tQ 2 (-1) := moore4SolveHahn_spec _
    have hw0_ne : w0 ≠ 0 := by
      intro h0; rw [h0] at hw0_spec
      have hc := congrArg (fun f : HSeries 2 => f.coeff (-1)) hw0_spec
      simp [tQ] at hc
    let s : HSeries 2 := w0⁻¹
    have hs_M4 : s ∈ M4Subfield := M4Subfield.inv_mem hw0_M4
    have hs_eq : s ^ 4 = tQ 2 1 * (1 + s ^ 2 + s ^ 3) := by
      have hmul : (w0 ^ 4 + w0 ^ 2 + w0) * s ^ 4 = 1 + s ^ 2 + s ^ 3 := by
        dsimp only [s]
        have hws : w0 * w0⁻¹ = 1 := mul_inv_cancel₀ hw0_ne
        calc (w0 ^ 4 + w0 ^ 2 + w0) * (w0⁻¹) ^ 4
            = (w0 * w0⁻¹) ^ 4 + (w0 * w0⁻¹) ^ 2 * (w0⁻¹) ^ 2 + (w0 * w0⁻¹) * (w0⁻¹) ^ 3 := by ring
          _ = 1 + (w0⁻¹) ^ 2 + (w0⁻¹) ^ 3 := by rw [hws]; ring
      rw [hw0_spec] at hmul
      have ht_inv : tQ 2 1 * tQ 2 (-1) = 1 := by
        rw [tQ, tQ, HahnSeries.single_mul_single, add_neg_cancel, one_mul]; rfl
      calc s ^ 4 = (tQ 2 1 * tQ 2 (-1)) * s ^ 4 := by rw [ht_inv, one_mul]
        _ = tQ 2 1 * (tQ 2 (-1) * s ^ 4) := by ring
        _ = tQ 2 1 * (1 + s ^ 2 + s ^ 3) := by rw [hmul]
    -- Show `w0.order = -1/4`, hence `s.order = 1/4` and `(s^4).order = 1`!
    have hs_ord_ge : (1 : ℚ) / 4 ≤ s.order := by
      -- Since `w0^4 + w0^2 + w0 = t^{-1}`, `w0.order ≥ -1/4` (if `< -1/4`, `4 * w0.order < -1`)!
      have hw0_ord_ge : -(1 : ℚ) / 4 ≤ w0.order := by
        by_contra hlt
        have h4 : 4 * w0.order < -1 := by linarith
        have h42 : 4 * w0.order < 2 * w0.order := by linarith
        have h41 : 4 * w0.order < w0.order := by linarith
        have hc := congrArg (fun f : HSeries 2 => f.coeff (4 * w0.order)) hw0_spec
        have hpow4 : (w0 ^ 4).coeff (4 * w0.order) = w0.coeff w0.order := by
          rw [show w0 ^ 4 = (w0 ^ 2) ^ 2 by ring, hSeries2_coeff_sq', hSeries2_coeff_sq']
          congr 1; ring
        rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hpow4, hSeries2_coeff_sq',
          show 4 * w0.order / 2 = 2 * w0.order by ring,
          HahnSeries.coeff_eq_zero_of_lt_order (by linarith : 2 * w0.order < w0.order),
          HahnSeries.coeff_eq_zero_of_lt_order h41, add_zero, add_zero, tQ, HahnSeries.coeff_single,
          ite_eq_right h4.ne] at hc
        exact (HahnSeries.coeff_order_eq_zero.not.mpr hw0_ne) hc
      have hw0_ord_le : w0.order ≤ -(1 : ℚ) / 4 := by
        by_contra hgt
        have h4gt : -1 < 4 * w0.order := by linarith
        have h2gt : -1 < 2 * w0.order := by linarith
        have h1gt : -1 < w0.order := by linarith
        have hc := congrArg (fun f : HSeries 2 => f.coeff (-1)) hw0_spec
        have hpow4 : (w0 ^ 4).coeff (-1) = w0.coeff (-(1 : ℚ) / 4) := by
          rw [show w0 ^ 4 = (w0 ^ 2) ^ 2 by ring, hSeries2_coeff_sq', hSeries2_coeff_sq']
          congr 1; norm_num
        rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hpow4, hSeries2_coeff_sq',
          HahnSeries.coeff_eq_zero_of_lt_order (by linarith),
          HahnSeries.coeff_eq_zero_of_lt_order (by linarith),
          HahnSeries.coeff_eq_zero_of_lt_order (by linarith),
          add_zero, add_zero, tQ, HahnSeries.coeff_single_same] at hc
        exact zero_ne_one hc
      have hs_ord : s.order = -w0.order := by
        have h1 := HahnSeries.order_mul_of_ne_zero (x := w0) (y := s)
          (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hw0_ne)
            (HahnSeries.leadingCoeff_ne_zero.mpr (inv_ne_zero hw0_ne)))
        rw [show w0 * s = 1 from mul_inv_cancel₀ hw0_ne, HahnSeries.order_one] at h1; linarith
      linarith
    have hs4_ge1 : ∀ q < (1 : ℚ), (s ^ 4).coeff q = 0 := fun q hq => by
      have hpow4 : (s ^ 4).coeff q = s.coeff (q / 4) := by
        rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hSeries2_coeff_sq', hSeries2_coeff_sq']; congr 1; ring
      rw [hpow4]; exact HahnSeries.coeff_eq_zero_of_lt_order (by linarith)
    -- Iterated Frobenius inverse `frobIter n f = (hahnFrobInv 2)^[n] f`:
    let frobIter : ℕ → HSeries 2 → HSeries 2 := fun n f => (hahnFrobInv 2)^[n] f
    have hfrobIter_coeff : ∀ n (f : HSeries 2) (q : ℚ),
        (frobIter n f).coeff q = f.coeff ((2 : ℚ) ^ n * q) := by
      intro n; induction n with
      | zero => intro f q; simp [frobIter]
      | succ n ih =>
        intro f q
        change (frobIter n (hahnFrobInv 2 f)).coeff q = _
        rw [ih]
        change f.coeff (2 * ((2 : ℚ) ^ n * q)) = f.coeff ((2 : ℚ) ^ (n + 1) * q)
        rw [pow_succ]; congr 1; ring
    have hfrobIter_M4 : ∀ n {f : HSeries 2}, f ∈ M4Subfield → frobIter n f ∈ M4Subfield := by
      intro n; induction n with
      | zero => intro f hf; exact hf
      | succ n ih =>
        intro f hf
        change (hahnFrobInv 2)^[n + 1] f ∈ M4Subfield
        rw [Function.iterate_succ_apply']
        exact M4Subfield_perfect (ih hf)
    have hfrobIter_sq : ∀ n (f : HSeries 2), (frobIter (n + 1) f) ^ 2 = frobIter n f := by
      intro n f; ext q
      rw [hSeries2_coeff_sq', hfrobIter_coeff, hfrobIter_coeff, pow_succ]
      congr 1; ring
    -- Define `sRoot n := frobIter n (s ^ 4) ∈ M4Ring`!
    have hsRoot_M4Ring : ∀ n : ℕ, frobIter n (s ^ 4) ∈ M4Ring := fun n =>
      ⟨hfrobIter_M4 n (M4Subfield.pow_mem hs_M4 4), fun q hq => by
        rw [hfrobIter_coeff]; exact hs4_ge1 _ (by nlinarith [pow_pos (by norm_num : (0 : ℚ) < 2) n])⟩
    let θGen : ℕ → RM4Quot := fun n => Ideal.Quotient.mk M4TruncIdeal ⟨frobIter n (s ^ 4), hsRoot_M4Ring n⟩
    have hθGen_zero : θGen 0 = 0 := by
      dsimp only [θGen]; rw [Ideal.Quotient.eq_zero_iff_mem]
      intro q hq; exact hs4_ge1 q hq
    have hθGen_sq : ∀ n : ℕ, θGen (n + 1) ^ 2 = θGen n := fun n => by
      dsimp only [θGen]; rw [← map_pow, Ideal.Quotient.eq]
      intro q _; change ((frobIter (n + 1) (s ^ 4)) ^ 2 - frobIter n (s ^ 4)).coeff q = 0
      rw [hfrobIter_sq, sub_self, HahnSeries.coeff_zero]
    -- Build `theta : R1Quot 2 →+* RM4Quot` sending `u^{1/2^n} ↦ θGen n`!
    have hθGen_iter : ∀ n k : ℕ, θGen (n + k) ^ (2 ^ k) = θGen n := by
      intro n k; induction k with
      | zero => simp
      | succ k ih => rw [show n + (k + 1) = (n + k) + 1 by omega, pow_succ', pow_mul, hθGen_sq, ih]
    have hθGen_wellDef : ∀ {a₁ n₁ a₂ n₂ : ℕ},
        (a₁ : ℚ) / (2 : ℚ) ^ n₁ = (a₂ : ℚ) / (2 : ℚ) ^ n₂ → θGen n₁ ^ a₁ = θGen n₂ ^ a₂ := by
      have hle : ∀ a b n m : ℕ, n ≤ m → (a : ℚ) / (2 : ℚ) ^ n = (b : ℚ) / (2 : ℚ) ^ m →
          θGen n ^ a = θGen m ^ b := by
        intro a b n m hnm hq
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
        have hb : b = a * 2 ^ k := by
          have h1 : (a : ℚ) * (2 : ℚ) ^ k = (b : ℚ) := by
            have hm := congrArg (· * (2 : ℚ) ^ (n + k)) hq
            rw [div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ (n + k) ≠ 0), pow_add,
              ← mul_assoc, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ n ≠ 0)] at hm
            exact hm
          exact_mod_cast h1.symm
        rw [hb, mul_comm, pow_mul, hθGen_iter]
      intro a₁ n₁ a₂ n₂ heq
      rcases le_total n₁ n₂ with h | h
      · exact hle a₁ a₂ n₁ n₂ h heq
      · exact (hle a₂ a₁ n₂ n₁ h heq.symm).symm
    classical
    let θMonom : ℚ → RM4Quot := fun q =>
      if h : ∃ an : ℕ × ℕ, q = (an.1 : ℚ) / (2 : ℚ) ^ an.2 then
        θGen (Classical.choose h).2 ^ (Classical.choose h).1
      else 0
    have hθMonom_eq : ∀ a n : ℕ, θMonom ((a : ℚ) / (2 : ℚ) ^ n) = θGen n ^ a := by
      intro a n
      have hex : ∃ an : ℕ × ℕ, (a : ℚ) / (2 : ℚ) ^ n = (an.1 : ℚ) / (2 : ℚ) ^ an.2 := ⟨(a, n), rfl⟩
      dsimp only [θMonom]; simp only [hex, ↓reduceDIte]
      exact hθGen_wellDef (Classical.choose_spec hex).symm
    have hθMonom_zero : θMonom 0 = 1 := by have h := hθMonom_eq 0 0; simpa using h
    have hθMonom_ge1 : ∀ {q : ℚ}, 0 ≤ q → IsZInvP 2 q → 1 ≤ q → θMonom q = 0 := by
      intro q hq0 hqp hq1
      obtain ⟨a, n, rfl⟩ := exists_nat_div_pow_of_nonneg_isZInvP 2 hq0 hqp
      simp only [Nat.cast_ofNat] at hq1 ⊢
      rw [hθMonom_eq]
      have hge : 2 ^ n ≤ a := by
        have : (2 : ℚ) ^ n ≤ (a : ℚ) := by
          have hm := mul_le_mul_of_nonneg_right hq1 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ n)
          rwa [one_mul, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ n ≠ 0)] at hm
        exact_mod_cast this
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [pow_add, show θGen n ^ 2 ^ n = θGen 0 from by simpa using hθGen_iter 0 n, hθGen_zero, zero_mul]
    have hθMonom_add : ∀ {q₁ q₂ : ℚ}, 0 ≤ q₁ → IsZInvP 2 q₁ → 0 ≤ q₂ → IsZInvP 2 q₂ →
        θMonom (q₁ + q₂) = θMonom q₁ * θMonom q₂ := by
      intro q₁ q₂ h10 h1p h20 h2p
      obtain ⟨a₁, n₁, rfl⟩ := exists_nat_div_pow_of_nonneg_isZInvP 2 h10 h1p
      obtain ⟨a₂, n₂, rfl⟩ := exists_nat_div_pow_of_nonneg_isZInvP 2 h20 h2p
      simp only [Nat.cast_ofNat]
      let N := max n₁ n₂
      have hq1 : (a₁ : ℚ) / (2 : ℚ) ^ n₁ = ((a₁ * 2 ^ (N - n₁) : ℕ) : ℚ) / (2 : ℚ) ^ N := by
        have hpow : (2 : ℚ) ^ N = (2 : ℚ) ^ n₁ * (2 : ℚ) ^ (N - n₁) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_max_left _ _)]
        push_cast; rw [hpow]; field_simp [(by positivity : (2 : ℚ) ^ n₁ ≠ 0), (by positivity : (2 : ℚ) ^ (N - n₁) ≠ 0)]
      have hq2 : (a₂ : ℚ) / (2 : ℚ) ^ n₂ = ((a₂ * 2 ^ (N - n₂) : ℕ) : ℚ) / (2 : ℚ) ^ N := by
        have hpow : (2 : ℚ) ^ N = (2 : ℚ) ^ n₂ * (2 : ℚ) ^ (N - n₂) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_max_right _ _)]
        push_cast; rw [hpow]; field_simp [(by positivity : (2 : ℚ) ^ n₂ ≠ 0), (by positivity : (2 : ℚ) ^ (N - n₂) ≠ 0)]
      rw [hq1, hq2, ← add_div, ← Nat.cast_add, hθMonom_eq, hθMonom_eq, hθMonom_eq, pow_add]
    have hcast2_add : ∀ x y : ZMod 2, (((x + y).val : ℕ) : RM4Quot) = (x.val : RM4Quot) + (y.val : RM4Quot) := by
      intro x y
      have h1 : (((x + y).val : ℕ) : R1Quot 2) = (x.val : R1Quot 2) + (y.val : R1Quot 2) := by
        rw [mkScalar_zmod_val', mkScalar_zmod_val', mkScalar_zmod_val', mkScalar_add]
      have hmap := congrArg r1ToRM4 h1
      simp only [map_add, map_natCast] at hmap; exact hmap
    have hcast2_mul : ∀ x y : ZMod 2, (((x * y).val : ℕ) : RM4Quot) = (x.val : RM4Quot) * (y.val : RM4Quot) := by
      intro x y
      have h1 : (((x * y).val : ℕ) : R1Quot 2) = (x.val : R1Quot 2) * (y.val : R1Quot 2) := by
        rw [mkScalar_zmod_val', mkScalar_zmod_val', mkScalar_zmod_val', mkScalar_mul]
      have hmap := congrArg r1ToRM4 h1
      simp only [map_mul, map_natCast] at hmap; exact hmap
    have hcast2_sum : ∀ (S : Finset ℚ) (g : ℚ → ZMod 2),
        ((((∑ i ∈ S, g i).val : ℕ)) : RM4Quot) = ∑ i ∈ S, ((g i).val : RM4Quot) := by
      intro S g; induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hcast2_add, ih]
    let θSub : R1Subring 2 →+* RM4Quot :=
      { toFun := fun f => ∑ q ∈ f.2.2.toFinset, ((f.1.coeff q).val : RM4Quot) * θMonom q
        map_zero' := by simp
        map_one' := by
          have h1 : (1 : R1Subring 2).1 = HahnSeries.single (0 : ℚ) (1 : ZMod 2) := rfl
          have hsupp : (1 : R1Subring 2).2.2.toFinset = {0} := by
            ext q; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, mem_supp, h1, HahnSeries.coeff_single]
            by_cases h : 0 = q
            · subst h; simp
            · simp [Ne.symm h]
          rw [hsupp, Finset.sum_singleton, h1, HahnSeries.coeff_single_same, hθMonom_zero, mul_one]
          rfl
        map_add' := fun f₁ f₂ => by
          let S := f₁.2.2.toFinset ∪ f₂.2.2.toFinset
          have hS (f : R1Subring 2) (hf : f.2.2.toFinset ⊆ S) :
              ∑ q ∈ f.2.2.toFinset, ((f.1.coeff q).val : RM4Quot) * θMonom q =
                ∑ q ∈ S, ((f.1.coeff q).val : RM4Quot) * θMonom q := by
            apply Finset.sum_subset hf; intro q _ hnot
            rw [Set.Finite.mem_toFinset, mem_supp, not_not] at hnot; rw [hnot]; simp
          have hab_sub : (f₁ + f₂).2.2.toFinset ⊆ S := by
            intro q hq; rw [Set.Finite.mem_toFinset, mem_supp] at hq
            change (f₁.1 + f₂.1).coeff q ≠ 0 at hq; rw [HahnSeries.coeff_add] at hq
            by_cases ha : f₁.1.coeff q = 0
            · rw [ha, zero_add] at hq; exact Finset.mem_union_right _ (f₂.2.2.mem_toFinset.mpr (mem_supp.mpr hq))
            · exact Finset.mem_union_left _ (f₁.2.2.mem_toFinset.mpr (mem_supp.mpr ha))
          rw [hS (f₁ + f₂) hab_sub, hS f₁ Finset.subset_union_left, hS f₂ Finset.subset_union_right,
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro q _
          change (((f₁.1 + f₂.1).coeff q).val : RM4Quot) * θMonom q = _
          rw [HahnSeries.coeff_add, hcast2_add, add_mul]
        map_mul' := fun f₁ f₂ => by
          let Sa := f₁.2.2.toFinset
          let Sb := f₂.2.2.toFinset
          let Sab := (f₁ * f₂).2.2.toFinset
          let S := Sa.image₂ (· + ·) Sb
          have hsub : Sab ⊆ S := by
            intro q hq; rw [Set.Finite.mem_toFinset, mem_supp] at hq
            change (f₁.1 * f₂.1).coeff q ≠ 0 at hq; rw [HahnSeries.coeff_mul] at hq
            obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
            rw [Finset.mem_antidiagonal] at ht
            exact Finset.mem_image₂.mpr
              ⟨t.1, f₁.2.2.mem_toFinset.mpr ht.1, t.2, f₂.2.2.mem_toFinset.mpr ht.2.1, ht.2.2⟩
          have hlhs : ∑ q ∈ Sab, (((f₁ * f₂).1.coeff q).val : RM4Quot) * θMonom q =
              ∑ q ∈ S, (((f₁ * f₂).1.coeff q).val : RM4Quot) * θMonom q := by
            apply Finset.sum_subset hsub; intro q _ hnot
            rw [Set.Finite.mem_toFinset, mem_supp, not_not] at hnot; rw [hnot]; simp
          rw [hlhs, Finset.sum_mul]; simp_rw [Finset.mul_sum]
          have hterm (q : ℚ) :
              (((f₁ * f₂).1.coeff q).val : RM4Quot) * θMonom q =
                ∑ p₁ ∈ Sa, ∑ p₂ ∈ Sb, if p₁ + p₂ = q then
                  (((f₁.1.coeff p₁).val : RM4Quot) * θMonom p₁) *
                    (((f₂.1.coeff p₂).val : RM4Quot) * θMonom p₂) else 0 := by
            change (((f₁.1 * f₂.1).coeff q).val : RM4Quot) * θMonom q = _
            rw [HahnSeries.coeff_mul]
            have hanti : ∑ t ∈ Finset.antidiagonal f₁.1.isPWO_support f₂.1.isPWO_support q,
                  f₁.1.coeff t.1 * f₂.1.coeff t.2 =
                ∑ p₁ ∈ Sa, ∑ p₂ ∈ Sb, if p₁ + p₂ = q then f₁.1.coeff p₁ * f₂.1.coeff p₂ else 0 := by
              rw [← Finset.sum_product', ← Finset.sum_filter]
              apply Finset.sum_congr
              · ext t; simp only [Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_product,
                  Sa, Sb, Set.Finite.mem_toFinset]
                exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
              · intro _ _; rfl
            rw [hanti, hcast2_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro p₁ hp₁
            rw [hcast2_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro p₂ hp₂
            split_ifs with heq
            · subst heq
              have h1 := f₁.2.1 p₁ (f₁.2.2.mem_toFinset.mp hp₁)
              have h2 := f₂.2.1 p₂ (f₂.2.2.mem_toFinset.mp hp₂)
              rw [hcast2_mul, hθMonom_add h1.1 h1.2 h2.1 h2.2]; ring
            · simp
          simp_rw [hterm]
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p₁ hp₁
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p₂ hp₂
          rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image₂.mpr ⟨p₁, hp₁, p₂, hp₂, rfl⟩)] }
    let theta : R1Quot 2 →+* RM4Quot :=
      Ideal.Quotient.lift (R1TruncIdeal 2) θSub (by
        intro f hf
        dsimp only [θSub, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        apply Finset.sum_eq_zero; intro q hq
        have hmem := f.2.2.mem_toFinset.mp hq
        have hge1 : 1 ≤ q := by by_contra hlt; exact (mem_supp.mp hmem) (hf q (not_le.mp hlt))
        rw [hθMonom_ge1 (f.2.1 q hmem).1 (f.2.1 q hmem).2 hge1, mul_zero])
    have htheta_monom : ∀ {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP 2 q),
        theta (monomR1 2 q hq0 hqp) = θMonom q := by
      intro q hq0 hqp
      dsimp only [theta]; unfold monomR1 mkR1; rw [Ideal.Quotient.lift_mk]
      dsimp only [θSub, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      have hsupp : (inR1_single hq0 hqp (1 : ZMod 2)).2.toFinset = {q} := by
        ext r; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, mem_supp, HahnSeries.coeff_single]
        by_cases h : q = r
        · subst h; simp
        · simp [Ne.symm h]
      rw [hsupp, Finset.sum_singleton, tQ, HahnSeries.coeff_single_same]
      change ((1 : ℕ) : RM4Quot) * θMonom q = θMonom q; simp
    -- Verify `theta (moore4Gen n) = r1ToRM4 (monomR1 2 (1 / 2^n))`!
    have htheta_gen : ∀ n : ℕ,
        theta (moore4Gen n) =
          r1ToRM4 (monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ n) (by positivity) (isZInvP_inv_pow' 2 n)) := by
      intro n
      -- In `HSeries 2`, `frobIter n (s^4) = tQ 2 (1/2^n) * (1 + frobIter (n+1) (s^4) + (frobIter (n+2) (s^4))^3)`!
      have hkey_H : frobIter n (s ^ 4) =
          tQ 2 ((1 : ℚ) / (2 : ℚ) ^ n) *
            (1 + frobIter (n + 1) (s ^ 4) + (frobIter (n + 2) (s ^ 4)) ^ 3) := by
        -- Raise both sides to the `2^n`-th power in char 2!
        have hadd_p : ∀ k : ℕ, ∀ u v : HSeries 2, (u + v) ^ (2 ^ k) = u ^ (2 ^ k) + v ^ (2 ^ k) := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            intro u v; rw [pow_succ, pow_mul, ih, hSeries2_add_sq', ← pow_mul, ← pow_mul, ← pow_succ]
        have hpow_inj : ∀ m : ℕ, ∀ x y : HSeries 2, x ^ (2 ^ m) = y ^ (2 ^ m) → x = y := by
          intro m x y hxy
          have hsub : (x + y) ^ (2 ^ m) = 0 := by rw [hadd_p, hxy, hSeries2_add_self']
          have h0 := eq_zero_of_pow_eq_zero hsub
          calc x = (x + y) + y := by rw [add_assoc, hSeries2_add_self', add_zero]
            _ = y := by rw [h0, zero_add]
        have hfrob_pow : ∀ k (f : HSeries 2), (frobIter k f) ^ (2 ^ k) = f := by
          intro k; induction k with
          | zero => intro f; simp [frobIter]
          | succ k ih =>
            intro f; rw [pow_succ', pow_mul, hfrobIter_sq, ih]
        apply hpow_inj n
        rw [hfrob_pow, mul_pow, hadd_p, hadd_p, one_pow]
        have ht_pow : tQ 2 ((1 : ℚ) / (2 : ℚ) ^ n) ^ (2 ^ n) = tQ 2 1 := by
          rw [tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
          congr 1; push_cast; field_simp [(by positivity : (2 : ℚ) ^ n ≠ 0)]
        have hs1_pow : (frobIter (n + 1) (s ^ 4)) ^ (2 ^ n) = s ^ 2 := by
          apply hpow_inj 1
          rw [pow_one, ← pow_mul, show 2 ^ n * 2 = 2 ^ (n + 1) by rw [pow_succ], hfrob_pow]; ring
        have hs2_pow : ((frobIter (n + 2) (s ^ 4)) ^ 3) ^ (2 ^ n) = s ^ 3 := by
          rw [← pow_mul, mul_comm 3 (2 ^ n), pow_mul]
          congr 1
          apply hpow_inj 2
          rw [show 2 ^ 2 = 4 by norm_num, ← pow_mul,
            show 2 ^ n * 4 = 2 ^ (n + 2) by rw [pow_succ, pow_succ]; ring, hfrob_pow]
        rw [ht_pow, hs1_pow, hs2_pow]; exact hs_eq
      -- Project `hkey_H` to `RM4Quot`!
      let a_n := monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow' 2 (n + 1))
      let b_n := monomR1 2 ((3 : ℚ) / (2 : ℚ) ^ (n + 2)) (by positivity) (isZInvP_three_div_pow2 (n + 2))
      have hkey_Q : θGen n = r1ToRM4 (monomR1 2 ((1 : ℚ) / (2 : ℚ) ^ n) (by positivity)
          (isZInvP_inv_pow' 2 n)) * theta (1 + a_n + b_n) := by
        rw [map_add, map_add, map_one]
        have ha_img : theta a_n = θGen (n + 1) := by
          dsimp only [a_n]; rw [htheta_monom]
          have h := hθMonom_eq 1 (n + 1); simpa using h
        have hb_img : theta b_n = θGen (n + 2) ^ 3 := by
          dsimp only [b_n]; rw [htheta_monom]
          have h := hθMonom_eq 3 (n + 2); simpa using h
        rw [ha_img, hb_img]
        dsimp only [θGen]; unfold monomR1; rw [r1ToRM4_mkR1]
        rw [← map_pow, show (1 : RM4Quot) = Ideal.Quotient.mk M4TruncIdeal 1 from rfl,
          ← map_add, ← map_add, ← map_mul, Ideal.Quotient.eq]
        intro q _
        change (frobIter n (s ^ 4) -
          tQ 2 ((1 : ℚ) / (2 : ℚ) ^ n) *
            (1 + frobIter (n + 1) (s ^ 4) + (frobIter (n + 2) (s ^ 4)) ^ 3)).coeff q = 0
        rw [← hkey_H, sub_self, HahnSeries.coeff_zero]
      unfold moore4Gen
      rw [map_mul, htheta_monom]
      have h1 := hθMonom_eq 1 n; simp only [Nat.cast_one, pow_one] at h1
      rw [h1, hkey_Q, mul_assoc, ← map_mul, moore4UnitInv_mul n, map_one, mul_one]
    -- Hence `theta (moore4ExtEmbed x) = r1ToRM4 x` for ALL `x : R1Quot 2`!
    have hcomp : ∀ x : R1Quot 2, theta (moore4ExtEmbed x) = r1ToRM4 x := by
      intro x
      obtain ⟨M, hM⟩ := exists_inR1Layer 2 x
      rw [eq_sum_of_inR1Layer 2 M hM, map_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl; intro r _
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
        ← mkScalar_zmod_val' 2, map_natCast, map_natCast, map_natCast,
        moore4ExtEmbed_monom]
      simp only [Nat.cast_ofNat]
      have h1 := moore4Monom_eq 1 M; simp only [Nat.cast_one, pow_one] at h1
      rw [h1, htheta_gen M]
    -- Now reflect AS solvability in 2 lines via `RM4_reflects_AS`!
    rintro ⟨z, hz⟩
    have hRM4 : (theta z) ^ 2 - r1ToRM4 b * theta z = r1ToRM4 c := by
      have hmap := congrArg theta hz
      simp only [map_sub, map_pow, map_mul, hcomp] at hmap
      exact hmap
    exact (RM4_reflects_AS b c).mp ⟨theta z, hRM4⟩

/-- Expanded first-order language $\mathcal{L}_{\mathrm{ring}} \cup \{\mid, P_{\mathrm{AS}}\}$
with ring operations plus binary divisibility `dvd` and binary Artin–Schreier solvability `asPred`. -/
inductive LRingDivPASRel : ℕ → Type
  | dvd : LRingDivPASRel 2
  | asPred : LRingDivPASRel 2

def LRingDivPAS : FirstOrder.Language where
  Functions := FirstOrder.Language.ring.Functions
  Relations := LRingDivPASRel

/-- Canonical `LRingDivPAS`-structure on `R1Quot p`: ring operations, `x ∣ y`, and `∃ z, z^p - b*z = c`. -/
@[instance_reducible]
def R1Quot_LRingDivPAS_struct (p : ℕ) [Fact p.Prime] :
    LRingDivPAS.Structure (R1Quot p) where
  funMap {_n} f x := match f with
    | .add => x 0 + x 1
    | .mul => x 0 * x 1
    | .neg => -x 0
    | .zero => 0
    | .one => 1
  RelMap {_n} r x := match r with
    | .dvd => x 0 ∣ x 1
    | .asPred => ∃ z : R1Quot p, z ^ p - x 0 * z = x 1

open scoped FirstOrder in
/-- **TARGET 1B — HEADLINE THEOREM 2.2 ($\mathrm{Th}(R_1)$ IS STILL NOT MODEL-COMPLETE IN $\mathcal{L}_{\mathrm{ring}} \cup \{\mid, P_{\mathrm{AS}}\}$):**
At $p = 2$, `moore4ExtEmbed` lifts to a genuine first-order `LRingDivPAS`-embedding
`emb : R1Quot 2 ↪[LRingDivPAS] R1Quot 2` (preserving AND reflecting `+`, `*`, `-`, `0`, `1`,
divisibility `∣`, AND ALL binary Artin–Schreier predicates `∃ z, z^2 - b*z = c`!),
yet fails to reflect the pure-ring existential Moore-4 formula `∃ z, z^4 + x_0^2 * z^2 + x_0^3 * z = 1`! -/
theorem R1_not_model_complete_Lring_div_PAS :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    let _ : LRingDivPAS.Structure (R1Quot 2) := R1Quot_LRingDivPAS_struct 2
    ∃ (emb : R1Quot 2 ↪[LRingDivPAS] R1Quot 2) (α : R1Quot 2),
      (¬ ∃ z : R1Quot 2, z ^ 4 + α ^ 2 * z ^ 2 + α ^ 3 * z = 1) ∧
      (∃ z : R1Quot 2, z ^ 4 + (emb α) ^ 2 * z ^ 2 + (emb α) ^ 3 * z = 1) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : LRingDivPAS.Structure (R1Quot 2) := R1Quot_LRingDivPAS_struct 2
  let emb : R1Quot 2 ↪[LRingDivPAS] R1Quot 2 :=
    { toFun := moore4ExtEmbed
      inj' := moore4ExtEmbed_injective
      map_fun' := fun {_n} fn x => by
        cases fn
        · exact map_add moore4ExtEmbed (x 0) (x 1)
        · exact map_mul moore4ExtEmbed (x 0) (x 1)
        · exact map_neg moore4ExtEmbed (x 0)
        · exact map_zero moore4ExtEmbed
        · exact map_one moore4ExtEmbed
      map_rel' := fun {_n} r x => by
        cases r
        · exact moore4ExtEmbed_preserves_dvd (x 0) (x 1)
        · exact moore4ExtEmbed_preserves_and_reflects_AS (x 0) (x 1) }
  exact ⟨emb, monomR1 2 ((1 : ℚ) / 4) (by norm_num) isZInvP_one_div_4, moore4ExtEmbed_kills_moore4⟩

/-! ### Part 2C: Exact Linear $\mathcal{L}_{\mathrm{wild}}(H, \mid)$ Quantifier Elimination in `R1Quot p` -/

private theorem mkR1_neg' {p : ℕ} [Fact p.Prime] {f : HSeries p} (hf : InR1 p f) :
    -mkR1 p f hf = mkR1 p (-f) (inR1_neg hf) := rfl

private theorem r1Coeff_neg' (p : ℕ) [Fact p.Prime] (q : ℚ) (hq1 : q < 1) (x : R1Quot p) :
    r1Coeff p q hq1 (-x) = -r1Coeff p q hq1 x := by
  have h := r1Coeff_sub p q hq1 0 x
  rw [zero_sub, r1Coeff_zero, zero_sub] at h
  exact h

/-- Helper: grouped form of B. H. Neumann's Coset-Cover Lemma (infinite-index case). -/
private theorem bh_neumann_grouped {G : Type*} [AddCommGroup G] :
    ∀ (L : List (AddSubgroup G × Finset G)),
      (∀ p ∈ L, Infinite (G ⧸ p.1)) →
      ∃ g : G, ∀ p ∈ L, ∀ c ∈ p.2, g - c ∉ p.1 := by
  have hlen : ∀ (n : ℕ) (L : List (AddSubgroup G × Finset G)), L.length = n →
      (∀ p ∈ L, Infinite (G ⧸ p.1)) →
      ∃ g : G, ∀ p ∈ L, ∀ c ∈ p.2, g - c ∉ p.1 := by
    intro n; induction n with
    | zero =>
      intro L hL _; cases L with
      | nil => exact ⟨0, fun _ hp => nomatch hp⟩
      | cons _ _ => simp at hL
    | succ n ih =>
      intro L hL hinf; cases L with
      | nil => simp at hL
      | cons hd tl =>
        rcases hd with ⟨K, F⟩
        classical
        have htl_len : tl.length = n := by simpa using hL
        have hK_inf : Infinite (G ⧸ K) := hinf (K, F) List.mem_cons_self
        have htl_inf : ∀ p ∈ tl, Infinite (G ⧸ p.1) := fun p hp => hinf p (List.mem_cons_of_mem _ hp)
        -- Step 1: Pick `x₀ : G` avoiding every coset `c + K` (`c ∈ F`)!
        obtain ⟨q₀, hq₀⟩ :=
          (Set.infinite_univ (α := G ⧸ K)).exists_notMem_finset (F.image (QuotientAddGroup.mk' K))
        obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk'_surjective K q₀
        have hx₀ : ∀ c ∈ F, x₀ - c ∉ K := by
          intro c hc hmem
          apply hq₀.2
          refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
          change (c : G ⧸ K) = (x₀ : G ⧸ K)
          rw [QuotientAddGroup.eq]
          have hneg : -c + x₀ = x₀ - c := by abel
          rwa [hneg]
        -- Step 2: Suppose for contradiction that every `g ∈ G` lies in some coset of `(K, F) :: tl`.
        by_contra hcov
        push Not at hcov
        -- Then `x₀ + K` is covered entirely by `tl`!
        have hx₀K_cov : ∀ y ∈ K, ∃ p ∈ tl, ∃ d ∈ p.2, (x₀ + y) - d ∈ p.1 := by
          intro y hy
          obtain ⟨p, hp, c, hc, hmem⟩ := hcov (x₀ + y)
          rcases List.mem_cons.mp hp with rfl | htl_mem
          · exfalso
            have hsub : x₀ - c = ((x₀ + y) - c) - y := by abel
            exact hx₀ c hc (hsub ▸ K.sub_mem hmem hy)
          · exact ⟨p, htl_mem, c, hc, hmem⟩
        -- Step 3: Translate `tl`'s cover of `x₀ + K` onto every `c + K` (`c ∈ F`)!
        let tl' : List (AddSubgroup G × Finset G) :=
          tl.map (fun p => (p.1, p.2 ∪ F.biUnion (fun c => p.2.image (fun d => d + (c - x₀)))))
        have htl'_len : tl'.length = n := by dsimp only [tl']; rw [List.length_map, htl_len]
        have htl'_inf : ∀ p ∈ tl', Infinite (G ⧸ p.1) := by
          intro p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact htl_inf q hq
        obtain ⟨g, hg⟩ := ih tl' htl'_len htl'_inf
        -- Now `g` avoids `tl` AND every `c + K` (`c ∈ F`), contradicting `hcov g`!
        obtain ⟨p, hp, c, hc, hmem⟩ := hcov g
        rcases List.mem_cons.mp hp with rfl | htl_mem
        · obtain ⟨q, hq_tl, d, hd, hqd⟩ := hx₀K_cov (g - c) hmem
          have hq'_mem : (q.1, q.2 ∪ F.biUnion (fun c' => q.2.image (fun d' => d' + (c' - x₀)))) ∈ tl' :=
            List.mem_map.mpr ⟨q, hq_tl, rfl⟩
          have hd'_mem : d + (c - x₀) ∈ q.2 ∪ F.biUnion (fun c' => q.2.image (fun d' => d' + (c' - x₀))) :=
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩)
          have heq : g - (d + (c - x₀)) = (x₀ + (g - c)) - d := by abel
          exact hg _ hq'_mem _ hd'_mem (heq ▸ hqd)
        · have hp'_mem : (p.1, p.2 ∪ F.biUnion (fun c' => p.2.image (fun d' => d' + (c' - x₀)))) ∈ tl' :=
            List.mem_map.mpr ⟨p, htl_mem, rfl⟩
          exact hg _ hp'_mem c (Finset.mem_union_left _ hc) hmem
  exact fun L hinf => hlen L.length L rfl hinf

/-- **B. H. Neumann's Coset-Cover Lemma (Infinite-Index Case):**
An abelian group $G$ cannot be covered by finitely many cosets $c_j + K_j$ ($j \in \mathrm{Fin}\,m$)
of subgroups $K_j \le G$ all having infinite index $[G : K_j] = \infty$. -/
theorem bh_neumann_coset_cover {G : Type*} [AddCommGroup G] {m : ℕ}
    (K : Fin m → AddSubgroup G) (c : Fin m → G)
    (hinf : ∀ j : Fin m, Infinite (G ⧸ K j)) :
    ∃ g : G, ∀ j : Fin m, g - c j ∉ K j := by
  let L : List (AddSubgroup G × Finset G) := (List.finRange m).map (fun j => (K j, {c j}))
  have hL_inf : ∀ p ∈ L, Infinite (G ⧸ p.1) := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact hinf j
  obtain ⟨g, hg⟩ := bh_neumann_grouped L hL_inf
  refine ⟨g, fun j => ?_⟩
  have hmem : (K j, {c j}) ∈ L := List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  exact hg (K j, {c j}) hmem (c j) (Finset.mem_singleton_self _)

/-- The critical Artin–Schreier image $H = \mathrm{im}(\mathcal{A}_\beta)$ as an additive subgroup of `R1Quot p`. -/
def HSubgroup (p : ℕ) [Fact p.Prime] : AddSubgroup (R1Quot p) where
  carrier := {y | InH p y}
  add_mem' := inH_add p
  zero_mem' := inH_zero p
  neg_mem' := inH_neg p

/-- **Infinite Cokernel $[R_1 : H] = \infty$ (All Primes $p \ge 2$):**
The family $t^{1 - 1/p - 1/p^{n+2}}$ ($n \in \mathbb{N}$) represents pairwise distinct cosets
in `R1Quot p ⧸ HSubgroup p` because each $\delta_n = 1/p + 1/p^{n+2} \in (1/p, 1)$ lies on a
strictly distinct primitive ray! -/
theorem R1_mod_H_infinite (p : ℕ) [Fact p.Prime] :
    Infinite (R1Quot p ⧸ HSubgroup p) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by linarith
  let δ : ℕ → ℚ := fun n => (1 : ℚ) / (p : ℚ) + (1 : ℚ) / (p : ℚ) ^ (n + 2)
  let q : ℕ → ℚ := fun n => 1 - δ n
  have hδ_gt : ∀ n : ℕ, (1 : ℚ) / (p : ℚ) < δ n := fun n => by
    dsimp only [δ]; linarith [div_pos one_pos (pow_pos hp_pos (n + 2))]
  have hδ_lt1 : ∀ n : ℕ, δ n < 1 := fun n => by
    dsimp only [δ]
    have h1 : (1 : ℚ) / (p : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have hpow : (4 : ℚ) ≤ (p : ℚ) ^ (n + 2) := by
      have h2n : (2 : ℚ) ^ 2 ≤ (p : ℚ) ^ 2 := pow_le_pow_left₀ (by norm_num) hp2 2
      have hle : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ (n + 2) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      linarith [show (2 : ℚ) ^ 2 = 4 by norm_num]
    have h2 : (1 : ℚ) / (p : ℚ) ^ (n + 2) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hpow
    linarith
  have hq0 : ∀ n : ℕ, 0 ≤ q n := fun n => by dsimp only [q]; linarith [hδ_lt1 n]
  have hq1 : ∀ n : ℕ, q n < 1 := fun n => by
    dsimp only [q]; linarith [hδ_gt n, div_pos one_pos hp_pos]
  have hqp : ∀ n : ℕ, IsZInvP p (q n) := fun n =>
    isZInvP_sub (isZInvP_one p)
      (isZInvP_add (isZInvP_inv_pow' p 1 |> fun h => by simpa using h) (isZInvP_inv_pow' p (n + 2)))
  let x : ℕ → R1Quot p := fun n => monomR1 p (q n) (hq0 n) (hqp n)
  -- Injectivity of `n ↦ (x n : R1Quot p ⧸ HSubgroup p)`:
  have hinj : Function.Injective (fun n : ℕ => (x n : R1Quot p ⧸ HSubgroup p)) := by
    intro n₁ n₂ heq
    by_contra hne
    rw [QuotientAddGroup.eq] at heq
    -- `-x n₁ + x n₂ ∈ HSubgroup p`, so `x n₁ - x n₂ ∈ InH p`!
    have hinH : InH p (x n₁ - x n₂) := by
      have hneg := inH_neg p heq
      have hrew : -(-x n₁ + x n₂) = x n₁ - x n₂ := by abel
      rwa [hrew] at hneg
    have hdiff_in : InR1 p (tQ p (q n₁) - tQ p (q n₂)) :=
      inR1_sub (inR1_single (hq0 n₁) (hqp n₁) 1) (inR1_single (hq0 n₂) (hqp n₂) 1)
    have hdiff_eq : x n₁ - x n₂ = mkR1 p (tQ p (q n₁) - tQ p (q n₂)) hdiff_in := by
      dsimp only [x]; unfold monomR1
      rw [sub_eq_add_neg, mkR1_neg', ← mkR1_add, mkR1_eq_iff, sub_eq_add_neg]
      exact truncEq_refl _
    rw [hdiff_eq, inH_mkR1_iff, R1_crit_solvable_iff p hdiff_in] at hinH
    -- Evaluate `twistedRayInv p 1 1 (δ n₁) (truncOne (tQ p (q n₁) - tQ p (q n₂)))`!
    have hray0 := hinH (δ n₁) (hδ_gt n₁) (hδ_lt1 n₁).le
    have hq_ne : q n₁ ≠ q n₂ := by
      intro hqq
      have hδeq : δ n₁ = δ n₂ := by dsimp only [q] at hqq; linarith
      dsimp only [δ] at hδeq
      have hpeq : (p : ℚ) ^ (n₁ + 2) = (p : ℚ) ^ (n₂ + 2) := by
        have h1 : (1 : ℚ) / (p : ℚ) ^ (n₁ + 2) = (1 : ℚ) / (p : ℚ) ^ (n₂ + 2) := by linarith
        simpa using h1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_pow_right₀ hp_gt1 (by omega : n₁ + 2 < n₂ + 2)).ne hpeq
      · exact (pow_lt_pow_right₀ hp_gt1 (by omega : n₂ + 2 < n₁ + 2)).ne' hpeq
    -- Compute `truncOne (tQ p (q n₁) - tQ p (q n₂)) = tQ p (q n₁) - tQ p (q n₂)`:
    let f : HSeries p := tQ p (q n₁) - tQ p (q n₂)
    have htr : truncOne f = f := by
      ext r; rw [truncOne_coeff]; split_ifs with hr
      · rfl
      · dsimp only [f]; rw [HahnSeries.coeff_sub, tQ, tQ, HahnSeries.coeff_single,
          HahnSeries.coeff_single, ite_eq_right (by linarith [hq1 n₁]),
          ite_eq_right (by linarith [hq1 n₂]), sub_self]
    rw [htr] at hray0
    have hsupp_eq : f.support = {q n₁, q n₂} := by
      ext r; simp only [mem_supp, Set.mem_insert_iff, Set.mem_singleton_iff]
      dsimp only [f]; rw [HahnSeries.coeff_sub, tQ, tQ, HahnSeries.coeff_single, HahnSeries.coeff_single]
      by_cases h1 : r = q n₁
      · subst h1; simp [hq_ne]
      · by_cases h2 : r = q n₂
        · subst h2; simp [h1]
        · simp [h1, h2]
    have hfin : f.support.Finite := by rw [hsupp_eq]; exact Set.toFinite _
    unfold twistedRayInv at hray0
    rw [dite_eq_left hfin] at hray0
    have htoFin : hfin.toFinset = {q n₁, q n₂} := by
      ext r; simp [hsupp_eq]
    rw [htoFin, Finset.sum_pair hq_ne] at hray0
    have hhit1 : ∃ k : ℕ, q n₁ = 1 - δ n₁ / (p : ℚ) ^ k := ⟨0, by simp [q]⟩
    have hhit2 : ¬ ∃ k : ℕ, q n₂ = 1 - δ n₁ / (p : ℚ) ^ k := by
      rintro ⟨k, hk⟩
      have hδeq : δ n₂ = δ n₁ / (p : ℚ) ^ k := by dsimp only [q] at hk; linarith
      cases k with
      | zero =>
        simp only [pow_zero, div_one] at hδeq
        exact hq_ne (by dsimp only [q]; linarith)
      | succ k' =>
        have hpk : (p : ℚ) ≤ (p : ℚ) ^ (k' + 1) := by
          simpa using pow_le_pow_right₀ hp_gt1.le (Nat.succ_pos k')
        have hle1 : δ n₁ / (p : ℚ) ^ (k' + 1) ≤ δ n₁ / (p : ℚ) :=
          div_le_div_of_nonneg_left (by linarith [hδ_gt n₁, div_pos one_pos hp_pos]) hp_pos hpk
        have hlt2 : δ n₁ / (p : ℚ) < 1 / (p : ℚ) :=
          div_lt_div_of_pos_right (hδ_lt1 n₁) hp_pos
        linarith [hδ_gt n₂]
    rw [dite_eq_left hhit1, dite_eq_right hhit2, add_zero, inv_one, one_pow, one_mul] at hray0
    have hcoeff1 : f.coeff (q n₁) = 1 := by
      dsimp only [f]; rw [HahnSeries.coeff_sub, tQ, tQ, HahnSeries.coeff_single_same,
        HahnSeries.coeff_single, ite_eq_right hq_ne, sub_zero]
    rw [hcoeff1] at hray0
    exact one_ne_zero hray0
  exact Infinite.of_injective _ hinj

/-- Helper: active-independent tuple (no nontrivial $\mathbb{F}_p$-combination has valuation $\ge 1 - r$)
is simultaneously surjective onto `Fin s → R1Quot p` from `m ∈ m^{> r}`! -/
private theorem R1_active_indep_surj (p : ℕ) [Fact p.Prime] {s : ℕ}
    (u : Fin s → R1Quot p) (r : ℚ)
    (hact : ∀ μ : Fin s → ZMod p, R1ValGe p (1 - r) (∑ i : Fin s, mkScalar p (μ i) * u i) →
      ∀ i : Fin s, μ i = 0)
    (t : Fin s → R1Quot p) :
    ∃ m : R1Quot p, R1ValGt p r m ∧ ∀ i : Fin s, InH p (u i * m - t i) := by
  have hlin : FpLinIndep p u := fun μ h0 => hact μ (h0 ▸ r1ValGe_zero p (1 - r))
  obtain ⟨a, ha1, e, A, B, hmono, he_lead, he_eq, hu_eq⟩ := R1_fp_echelon_basis p s u hlin
  -- Show `r < 1 - a i` for every `i : Fin s`!
  have hr_all : ∀ i : Fin s, r < 1 - a i := by
    intro i; by_contra hle; push Not at hle
    have hval_e : R1ValGe p (1 - r) (e i) := fun q hq1 hqlt =>
      (he_lead i).2 q (by linarith)
    rw [he_eq i] at hval_e
    have hA0 := hact (A i) hval_e
    have he0 : e i = 0 := by
      rw [he_eq i]; apply Finset.sum_eq_zero; intro j _
      rw [hA0 j, mkScalar_zero, zero_mul]
    exact (he_lead i).1 (he0 ▸ r1Coeff_zero p (a i) (ha1 i))
  let t_e : Fin s → R1Quot p := fun j => ∑ l : Fin s, mkScalar p (A j l) * t l
  obtain ⟨m, hm_val, hm_H⟩ := R1_echelon_surj_kfold p s a ha1 hmono e he_lead r hr_all t_e
  -- Recover `B * A = I` from `u i = ∑ j, B i j * (∑ l, A j l * u l)` + `hlin`:
  have hsc_sum : ∀ (S : Finset (Fin s)) (g : Fin s → ZMod p),
      mkScalar p (∑ j ∈ S, g j) = ∑ j ∈ S, mkScalar p (g j) := by
    intro S g; induction S using Finset.induction_on with
    | empty => simp [mkScalar_zero]
    | insert j S hj ihS => rw [Finset.sum_insert hj, Finset.sum_insert hj, mkScalar_add, ihS]
  have hsc_sub : ∀ u₁ u₂ : ZMod p, mkScalar p (u₁ - u₂) = mkScalar p u₁ - mkScalar p u₂ := by
    intro u₁ u₂; rw [sub_eq_add_neg, mkScalar_add, sub_eq_add_neg]; congr 1
    apply eq_neg_of_add_eq_zero_left; rw [← mkScalar_add, neg_add_cancel, mkScalar_zero]
  have hBA : ∀ i l : Fin s, (∑ j : Fin s, B i j * A j l) = if l = i then 1 else 0 := by
    intro i
    have hzero : (∑ l : Fin s,
        mkScalar p ((∑ j : Fin s, B i j * A j l) - if l = i then 1 else 0) * u l) = 0 := by
      have h1 : (∑ l : Fin s, mkScalar p (∑ j : Fin s, B i j * A j l) * u l) = u i := by
        conv_rhs => rw [hu_eq i]
        simp_rw [he_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro l _
        rw [hsc_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        rw [mkScalar_mul, mul_assoc]
      have h2 : (∑ l : Fin s, mkScalar p (if l = i then 1 else 0) * u l) = u i := by
        rw [Finset.sum_eq_single i]
        · simp [mkScalar_one]
        · intro l _ hli; simp [hli, mkScalar_zero]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      simp_rw [hsc_sub, sub_mul, Finset.sum_sub_distrib, h1, h2, sub_self]
    intro l
    exact sub_eq_zero.mp (hlin _ hzero l)
  refine ⟨m, hm_val, fun i => ?_⟩
  have hcomb : u i * m - t i = ∑ j : Fin s, mkScalar p (B i j) * (e j * m - t_e j) := by
    have h1 : u i * m = ∑ j : Fin s, mkScalar p (B i j) * (e j * m) := by
      conv_lhs => rw [hu_eq i, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; ring
    have h2 : t i = ∑ j : Fin s, mkScalar p (B i j) * t_e j := by
      dsimp only [t_e]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · have h3 : (∑ j : Fin s, mkScalar p (B i j) * (mkScalar p (A j i) * t i)) =
            mkScalar p (∑ j : Fin s, B i j * A j i) * t i := by
          rw [hsc_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _; rw [mkScalar_mul, mul_assoc]
        rw [h3, hBA i i, ite_eq_left rfl, mkScalar_one, one_mul]
      · intro l _ hli
        have h3 : (∑ j : Fin s, mkScalar p (B i j) * (mkScalar p (A j l) * t l)) =
            mkScalar p (∑ j : Fin s, B i j * A j l) * t l := by
          rw [hsc_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _; rw [mkScalar_mul, mul_assoc]
        rw [h3, hBA i l, ite_eq_right hli, mkScalar_zero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [h1, h2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hcomb]
  exact inH_sum p _ _ fun j _ => inH_smul p (B i j) (hm_H j)

/-- **TARGET 1B — HEADLINE THEOREM 2.3 (Exact Linear $\mathcal{L}_{\mathrm{wild}}(H, \mid)$-Quantifier Elimination, All Primes $p \ge 2$):**
For EVERY prime $p \ge 2$, EVERY $k, m : \mathbb{N}$, ANY linear positive+negative $H$-system on
ANY open valuation ball $w \in w_0 + \mathfrak{m}_{R_1}^{> r}$ ($r < 1$):
$$\exists w \in w_0 + \mathfrak{m}_{R_1}^{> r},\;
  \Bigl(\bigwedge_{i < k} H(x_i w - c_i)\Bigr) \land \Bigl(\bigwedge_{j < m} \neg H(y_j w - d_j)\Bigr)$$
is **EXACTLY EQUIVALENT** to the finite quantifier-free $\mathcal{L}_{\mathrm{ring}} \cup \{\mid, H\}$-condition
asserting compatibility on all $\mathbb{F}_p$-linear combinations vanishing mod $\mathfrak{m}_{R_1}^{\ge 1 - r}$! -/
theorem R1_Lwild_linear_QE (p : ℕ) [Fact p.Prime] {k m : ℕ}
    (x c : Fin k → R1Quot p) (y d : Fin m → R1Quot p)
    (w₀ : R1Quot p) {r : ℚ} :
    (∃ w : R1Quot p, R1ValGt p r (w - w₀) ∧
      (∀ i : Fin k, InH p (x i * w - c i)) ∧
      (∀ j : Fin m, ¬ InH p (y j * w - d j))) ↔
    (∀ lam : Fin k → ZMod p, R1ValGe p (1 - r) (∑ i : Fin k, mkScalar p (lam i) * x i) →
      InH p (∑ i : Fin k, mkScalar p (lam i) * (x i * w₀ - c i))) ∧
    (∀ j : Fin m, ∀ lam : Fin k → ZMod p,
      R1ValGe p (1 - r) (y j - ∑ i : Fin k, mkScalar p (lam i) * x i) →
      ¬ InH p ((y j * w₀ - d j) - ∑ i : Fin k, mkScalar p (lam i) * (x i * w₀ - c i))) := by
  constructor
  · -- Forward direction: elementary from `mul_eq_zero_of_valGe_valGt` + `InH` subgroup closure!
    rintro ⟨w, hw, hpos, hneg⟩
    set δ : R1Quot p := w - w₀
    have hw_eq : w = w₀ + δ := by dsimp only [δ]; ring
    refine ⟨fun lam hval => ?_, fun j lam hval hbad => ?_⟩
    · have hkill : (∑ i : Fin k, mkScalar p (lam i) * x i) * δ = 0 :=
        mul_eq_zero_of_valGe_valGt p hval hw
      have hrew : (∑ i : Fin k, mkScalar p (lam i) * (x i * w₀ - c i)) =
          (∑ i : Fin k, mkScalar p (lam i) * (x i * w - c i)) -
            (∑ i : Fin k, mkScalar p (lam i) * x i) * δ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; rw [hw_eq]; ring
      rw [hrew, hkill, sub_zero]
      exact inH_sum p _ _ fun i _ => inH_smul p (lam i) (hpos i)
    · have hkill : (y j - ∑ i : Fin k, mkScalar p (lam i) * x i) * δ = 0 :=
        mul_eq_zero_of_valGe_valGt p hval hw
      have hrew : y j * w - d j =
          ((y j * w₀ - d j) - ∑ i : Fin k, mkScalar p (lam i) * (x i * w₀ - c i)) +
          (∑ i : Fin k, mkScalar p (lam i) * (x i * w - c i)) +
          (y j - ∑ i : Fin k, mkScalar p (lam i) * x i) * δ := by
        rw [sub_mul, Finset.sum_mul]
        have hsum_eq : (∑ i : Fin k, mkScalar p (lam i) * (x i * w - c i)) -
            (∑ i : Fin k, mkScalar p (lam i) * (x i * w₀ - c i)) =
            ∑ i : Fin k, mkScalar p (lam i) * x i * δ := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _; rw [hw_eq]; ring
        have hy_eq : y j * w - y j * w₀ = y j * δ := by rw [hw_eq]; ring
        linear_combination hy_eq - hsum_eq
      apply hneg j
      rw [hrew, hkill, add_zero]
      exact inH_add p hbad (inH_sum p _ _ fun i _ => inH_smul p (lam i) (hpos i))
  · -- Backward direction: maximal active-independent basis + `R1_active_indep_surj` + B. H. Neumann!
    rintro ⟨hcomp_pos, hcomp_neg⟩
    classical
    let c' : Fin k → R1Quot p := fun i => c i - x i * w₀
    let d' : Fin m → R1Quot p := fun j => d j - y j * w₀
    -- Define active-independence for subsets `S ⊆ Fin k` mod `m^{≥ 1 - r}`:
    let ActiveIndep : Finset (Fin k) → Prop := fun S =>
      ∀ μ : Fin k → ZMod p, (∀ i, i ∉ S → μ i = 0) →
        R1ValGe p (1 - r) (∑ i : Fin k, mkScalar p (μ i) * x i) → ∀ i : Fin k, μ i = 0
    let goodSets : Finset (Finset (Fin k)) := Finset.univ.filter ActiveIndep
    have hempty_good : (∅ : Finset (Fin k)) ∈ goodSets := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun μ hsupp _ i => hsupp i (Finset.notMem_empty i)⟩
    obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image goodSets Finset.card ⟨∅, hempty_good⟩
    have hS_indep : ActiveIndep S := (Finset.mem_filter.mp hS_mem).2
    -- Step 1: Every `i : Fin k` depends on `S` mod `m^{≥ 1 - r}`!
    have hdep : ∀ i : Fin k, ∃ lam : Fin k → ZMod p, (∀ l, l ∉ S → lam l = 0) ∧
        R1ValGe p (1 - r) (x i - ∑ l : Fin k, mkScalar p (lam l) * x l) := by
      intro i
      by_cases hiS : i ∈ S
      · refine ⟨fun l => if l = i then 1 else 0, fun l hl => by simp [show l ≠ i from fun h => hl (h ▸ hiS)], ?_⟩
        have hsum : (∑ l : Fin k, mkScalar p (if l = i then 1 else 0) * x l) = x i := by
          rw [Finset.sum_eq_single i]
          · simp [mkScalar_one]
          · intro l _ hli; simp [hli, mkScalar_zero]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        rw [hsum, sub_self]; exact r1ValGe_zero p (1 - r)
      · have hnot_good : ¬ ActiveIndep (insert i S) := by
          intro hgood
          have hcard := hS_max (insert i S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)
          rw [Finset.card_insert_of_notMem hiS] at hcard; omega
        dsimp only [ActiveIndep] at hnot_good
        push Not at hnot_good
        obtain ⟨μ, hμ_supp, hμ_val, i₀, hμi₀⟩ := hnot_good
        have hμi_ne : μ i ≠ 0 := by
          intro hμi0
          have hsuppS : ∀ l, l ∉ S → μ l = 0 := fun l hl => by
            by_cases hli : l = i
            · exact hli ▸ hμi0
            · exact hμ_supp l (by simp [Finset.mem_insert, hli, hl])
          exact hμi₀ (hS_indep μ hsuppS hμ_val i₀)
        let lam : Fin k → ZMod p := fun l => if l = i then 0 else -(μ i)⁻¹ * μ l
        refine ⟨lam, fun l hl => ?_, ?_⟩
        · dsimp only [lam]; split_ifs with hli
          · rfl
          · rw [hμ_supp l (by simp [Finset.mem_insert, hli, hl]), mul_zero]
        · have hrew : x i - ∑ l : Fin k, mkScalar p (lam l) * x l =
              mkScalar p (μ i)⁻¹ * ∑ l : Fin k, mkScalar p (μ l) * x l := by
            rw [Finset.mul_sum]
            conv_rhs => rw [← Finset.add_sum_erase Finset.univ (fun l => mkScalar p (μ i)⁻¹ * (mkScalar p (μ l) * x l)) (Finset.mem_univ i)]
            conv_lhs => rw [← Finset.add_sum_erase Finset.univ (fun l => mkScalar p (lam l) * x l) (Finset.mem_univ i)]
            have hlam_i : lam i = 0 := by simp [lam]
            rw [hlam_i, mkScalar_zero, zero_mul, zero_add, ← mul_assoc, ← mkScalar_mul,
              inv_mul_cancel₀ hμi_ne, mkScalar_one, one_mul, sub_eq_add_neg]
            congr 1
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro l hl
            have hli : l ≠ i := Finset.ne_of_mem_erase hl
            dsimp only [lam]; rw [ite_eq_right hli, ← mul_assoc, ← mkScalar_mul]
            have hneg_sc : ∀ u : ZMod p, mkScalar p (-u) = -mkScalar p u := fun u => by
              apply eq_neg_of_add_eq_zero_left; rw [← mkScalar_add, neg_add_cancel, mkScalar_zero]
            rw [neg_mul, hneg_sc, neg_mul, neg_neg]
          rw [hrew]
          have hmul := r1ValGe_mul p (r1ValGe_zero_all p (mkScalar p (μ i)⁻¹)) hμ_val
          rwa [zero_add] at hmul
    -- Enumerate `S` via `eS : Fin S.card ≃ S`!
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let uS : Fin S.card → R1Quot p := fun a => x (eS a).1
    have huS_act : ∀ μ : Fin S.card → ZMod p,
        R1ValGe p (1 - r) (∑ a : Fin S.card, mkScalar p (μ a) * uS a) → ∀ a, μ a = 0 := by
      intro μ hval a
      let μ' : Fin k → ZMod p := fun i => if h : i ∈ S then μ (eS.symm ⟨i, h⟩) else 0
      have hsum_eq : (∑ i : Fin k, mkScalar p (μ' i) * x i) =
          ∑ a : Fin S.card, mkScalar p (μ a) * uS a := by
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [μ', hi, mkScalar_zero])]
        rw [← Finset.sum_attach S]
        refine (Fintype.sum_equiv eS (fun a => mkScalar p (μ a) * uS a)
          (fun b : S => mkScalar p (μ' b.1) * x b.1) fun a => ?_).symm
        dsimp only [μ', uS]; rw [dite_eq_left (eS a).2, Equiv.symm_apply_apply]
      have h0 := hS_indep μ' (fun i hi => by simp [μ', hi]) (hsum_eq.symm ▸ hval) (eS a).1
      dsimp only [μ'] at h0; rw [dite_eq_left (eS a).2, Equiv.symm_apply_apply] at h0; exact h0
    -- Step 2: Solve all `S`-positive clauses via `R1_active_indep_surj`!
    obtain ⟨m₀, hm₀_val, hm₀_S⟩ := R1_active_indep_surj p uS r huS_act (fun a => c' (eS a).1)
    -- Any `m` with `R1ValGt p r m` and `∀ a, InH p (uS a * m - c' (eS a))` solves ALL `k` positive clauses!
    have hall_pos : ∀ m : R1Quot p, R1ValGt p r m →
        (∀ a : Fin S.card, InH p (uS a * m - c' (eS a).1)) →
        ∀ i : Fin k, InH p (x i * m - c' i) := by
      intro m hm_val hm_S i
      obtain ⟨lam, hlam_supp, hlam_val⟩ := hdep i
      -- Build `lam_full := e_i - lam` to apply `hcomp_pos`:
      let lam' : Fin k → ZMod p := fun l => (if l = i then 1 else 0) - lam l
      have hsc_sub : ∀ u₁ u₂ : ZMod p, mkScalar p (u₁ - u₂) = mkScalar p u₁ - mkScalar p u₂ := by
        intro u₁ u₂; rw [sub_eq_add_neg, mkScalar_add, sub_eq_add_neg]; congr 1
        apply eq_neg_of_add_eq_zero_left; rw [← mkScalar_add, neg_add_cancel, mkScalar_zero]
      have hsum_x : (∑ l : Fin k, mkScalar p (lam' l) * x l) =
          x i - ∑ l : Fin k, mkScalar p (lam l) * x l := by
        dsimp only [lam']; simp_rw [hsc_sub, sub_mul, Finset.sum_sub_distrib]
        congr 1; rw [Finset.sum_eq_single i]
        · simp [mkScalar_one]
        · intro l _ hli; simp [hli, mkScalar_zero]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      have hcomp_i : InH p ((x i * w₀ - c i) - ∑ l : Fin k, mkScalar p (lam l) * (x l * w₀ - c l)) := by
        have hc := hcomp_pos lam' (hsum_x.symm ▸ hlam_val)
        have hsum_c : (∑ l : Fin k, mkScalar p (lam' l) * (x l * w₀ - c l)) =
            (x i * w₀ - c i) - ∑ l : Fin k, mkScalar p (lam l) * (x l * w₀ - c l) := by
          dsimp only [lam']; simp_rw [hsc_sub, sub_mul, Finset.sum_sub_distrib]
          congr 1; rw [Finset.sum_eq_single i]
          · simp [mkScalar_one]
          · intro l _ hli; simp [hli, mkScalar_zero]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        rwa [hsum_c] at hc
      have hkill : (x i - ∑ l : Fin k, mkScalar p (lam l) * x l) * m = 0 :=
        mul_eq_zero_of_valGe_valGt p hlam_val hm_val
      have hrew : x i * m - c' i =
          (∑ l : Fin k, mkScalar p (lam l) * (x l * m - c' l)) +
          ((x i * w₀ - c i) - ∑ l : Fin k, mkScalar p (lam l) * (x l * w₀ - c l)) +
          (x i - ∑ l : Fin k, mkScalar p (lam l) * x l) * m := by
        dsimp only [c']; rw [sub_mul, Finset.sum_mul]
        have h1 : (∑ l : Fin k, mkScalar p (lam l) * (x l * m - (c l - x l * w₀))) -
            (∑ l : Fin k, mkScalar p (lam l) * (x l * w₀ - c l)) =
            ∑ l : Fin k, mkScalar p (lam l) * x l * m := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro l _; ring
        linear_combination -h1
      rw [hrew, hkill, add_zero]
      refine inH_add p (inH_sum p _ _ fun l _ => ?_) hcomp_i
      by_cases hlS : l ∈ S
      · have ha := hm_S (eS.symm ⟨l, hlS⟩)
        dsimp only [uS] at ha
        have heq : (eS (eS.symm ⟨l, hlS⟩)).1 = l := congrArg Subtype.val (Equiv.apply_symm_apply eS ⟨l, hlS⟩)
        rw [heq] at ha; exact inH_smul p (lam l) ha
      · rw [hlam_supp l hlS, mkScalar_zero, zero_mul]; exact inH_zero p
    -- Step 3: Define the homogeneous shift subgroup `W := {η | R1ValGt p r η ∧ ∀ a, InH p (uS a * η)}`!
    let W : AddSubgroup (R1Quot p) :=
      { carrier := {η | R1ValGt p r η ∧ ∀ a : Fin S.card, InH p (uS a * η)}
        zero_mem' := ⟨r1ValGt_zero p r, fun a => by rw [mul_zero]; exact inH_zero p⟩
        add_mem' := fun {η₁ η₂} h₁ h₂ =>
          ⟨r1ValGt_add p h₁.1 h₂.1, fun a => by rw [mul_add]; exact inH_add p (h₁.2 a) (h₂.2 a)⟩
        neg_mem' := fun {η} h =>
          ⟨fun q hq1 hle => by rw [r1Coeff_neg', h.1 q hq1 hle, neg_zero],
           fun a => by rw [mul_neg]; exact inH_neg p (h.2 a)⟩ }
    -- Classify each `j : Fin m` into frozen (depends on `x` mod `m^{≥ 1 - r}`) vs free!
    let IsFrozen : Fin m → Prop := fun j =>
      ∃ lam : Fin k → ZMod p, R1ValGe p (1 - r) (y j - ∑ i : Fin k, mkScalar p (lam i) * x i)
    -- For every FREE `j`, `η ↦ (y j * η : R1Quot p ⧸ HSubgroup p)` is SURJECTIVE from `W` onto `R1Quot p ⧸ HSubgroup p`!
    have hfree_surj : ∀ j : Fin m, ¬ IsFrozen j →
        ∀ t : R1Quot p, ∃ η : W, InH p (y j * η.1 - t) := by
      intro j hnot_f t
      -- Adjoin `y j` to `uS` as `u' : Fin (S.card + 1) → R1Quot p`!
      let u' : Fin (S.card + 1) → R1Quot p := Fin.cons (y j) uS
      have hu'_act : ∀ μ : Fin (S.card + 1) → ZMod p,
          R1ValGe p (1 - r) (∑ a : Fin (S.card + 1), mkScalar p (μ a) * u' a) → ∀ a, μ a = 0 := by
        intro μ hval
        rw [Fin.sum_univ_succ] at hval
        dsimp only [u'] at hval
        simp only [Fin.cons_zero, Fin.cons_succ] at hval
        have hμ0 : μ 0 = 0 := by
          by_contra hne
          apply hnot_f
          let lam : Fin k → ZMod p := fun i =>
            if h : i ∈ S then -(μ 0)⁻¹ * μ (eS.symm ⟨i, h⟩).succ else 0
          refine ⟨lam, ?_⟩
          have hsum_eq : (∑ i : Fin k, mkScalar p (lam i) * x i) =
              -(mkScalar p (μ 0)⁻¹ * ∑ a : Fin S.card, mkScalar p (μ a.succ) * uS a) := by
            rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [lam, hi, mkScalar_zero])]
            rw [← Finset.sum_attach S, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine (Fintype.sum_equiv eS
              (fun a => -(mkScalar p (μ 0)⁻¹ * (mkScalar p (μ a.succ) * uS a)))
              (fun b : S => mkScalar p (lam b.1) * x b.1) fun a => ?_).symm
            dsimp only [lam, uS]; rw [dite_eq_left (eS a).2, Equiv.symm_apply_apply]
            have hneg_sc : ∀ u : ZMod p, mkScalar p (-u) = -mkScalar p u := fun u => by
              apply eq_neg_of_add_eq_zero_left; rw [← mkScalar_add, neg_add_cancel, mkScalar_zero]
            rw [neg_mul, hneg_sc, mkScalar_mul, neg_mul, mul_assoc]
          have hrew : y j - ∑ i : Fin k, mkScalar p (lam i) * x i =
              mkScalar p (μ 0)⁻¹ * (mkScalar p (μ 0) * y j + ∑ a : Fin S.card, mkScalar p (μ a.succ) * uS a) := by
            rw [hsum_eq, sub_neg_eq_add, mul_add, ← mul_assoc, ← mkScalar_mul, inv_mul_cancel₀ hne,
              mkScalar_one, one_mul]
          rw [hrew]
          have hmul := r1ValGe_mul p (r1ValGe_zero_all p (mkScalar p (μ 0)⁻¹)) hval
          rwa [zero_add] at hmul
        rw [hμ0, mkScalar_zero, zero_mul, zero_add] at hval
        have htail := huS_act (fun a => μ a.succ) hval
        intro a; exact Fin.cases hμ0 htail a
      obtain ⟨η, hη_val, hη_H⟩ := R1_active_indep_surj p u' r hu'_act (Fin.cons t (fun _ => 0))
      have hη_W : η ∈ W := ⟨hη_val, fun a => by
        have h := hη_H a.succ; dsimp only [u'] at h; simpa using h⟩
      refine ⟨⟨η, hη_W⟩, ?_⟩
      have h0 := hη_H 0; dsimp only [u'] at h0; simpa using h0
    -- Build the finite list of bad cosets `(K_j, {η_j})` inside `W` for all free `j` having a bad witness!
    let badList : List (AddSubgroup W × Finset W) :=
      (List.finRange m).filterMap (fun j =>
        if _hf : ¬ IsFrozen j then
          if hb : ∃ η₀ : W, InH p (y j * (m₀ + η₀.1) - d' j) then
            let φ : W →+ R1Quot p ⧸ HSubgroup p :=
              { toFun := fun η => (y j * η.1 : R1Quot p ⧸ HSubgroup p)
                map_zero' := by change ((y j * 0 : R1Quot p) : R1Quot p ⧸ HSubgroup p) = 0; simp
                map_add' := fun η₁ η₂ => by
                  change ((y j * (η₁.1 + η₂.1) : R1Quot p) : R1Quot p ⧸ HSubgroup p) = _
                  rw [mul_add]; rfl }
            some (φ.ker, {Classical.choose hb})
          else none
        else none)
    have hbad_inf : ∀ q ∈ badList, Infinite (W ⧸ q.1) := by
      intro q hq
      obtain ⟨j, _, hfm⟩ := List.mem_filterMap.mp hq
      split_ifs at hfm with hnf hb
      · injection hfm with hq_eq
        rw [← hq_eq]
        let φ : W →+ R1Quot p ⧸ HSubgroup p :=
          { toFun := fun η => (y j * η.1 : R1Quot p ⧸ HSubgroup p)
            map_zero' := by change ((y j * 0 : R1Quot p) : R1Quot p ⧸ HSubgroup p) = 0; simp
            map_add' := fun η₁ η₂ => by
              change ((y j * (η₁.1 + η₂.1) : R1Quot p) : R1Quot p ⧸ HSubgroup p) = _
              rw [mul_add]; rfl }
        have hsurj : Function.Surjective φ := by
          intro q_cos
          obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective (HSubgroup p) q_cos
          obtain ⟨η, hη⟩ := hfree_surj j hnf t
          refine ⟨η, ?_⟩
          change ((y j * η.1 : R1Quot p) : R1Quot p ⧸ HSubgroup p) = (t : R1Quot p ⧸ HSubgroup p)
          rw [QuotientAddGroup.eq]
          have hneg := inH_neg p hη
          have hrew : -(y j * η.1 - t) = -(y j * η.1) + t := by abel
          rwa [hrew] at hneg
        let equiv := QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
        have _ : Infinite (R1Quot p ⧸ HSubgroup p) := R1_mod_H_infinite p
        exact Equiv.infinite_iff equiv.toEquiv |>.mpr inferInstance
    obtain ⟨η, hη_good⟩ := bh_neumann_grouped badList hbad_inf
    -- Assemble `w := w₀ + (m₀ + η.1)`!
    let m_tot : R1Quot p := m₀ + η.1
    have hm_tot_val : R1ValGt p r m_tot := r1ValGt_add p hm₀_val η.2.1
    have hm_tot_S : ∀ a : Fin S.card, InH p (uS a * m_tot - c' (eS a).1) := fun a => by
      have hrew : uS a * (m₀ + η.1) - c' (eS a).1 = (uS a * m₀ - c' (eS a).1) + uS a * η.1 := by ring
      rw [hrew]; exact inH_add p (hm₀_S a) (η.2.2 a)
    have hm_tot_pos : ∀ i : Fin k, InH p (x i * m_tot - c' i) := hall_pos m_tot hm_tot_val hm_tot_S
    refine ⟨w₀ + m_tot, ?_, ?_, ?_⟩
    · have hsub : (w₀ + m_tot) - w₀ = m_tot := by ring
      rwa [hsub]
    · intro i
      have hrew : x i * (w₀ + m_tot) - c i = x i * m_tot - c' i := by dsimp only [c']; ring
      rw [hrew]; exact hm_tot_pos i
    · intro j hbad
      have hbad' : InH p (y j * m_tot - d' j) := by
        have hrew : y j * m_tot - d' j = y j * (w₀ + m_tot) - d j := by dsimp only [d']; ring
        rwa [hrew]
      by_cases hf : IsFrozen j
      · obtain ⟨lam, hlam_val⟩ := hf
        have hkill : (y j - ∑ i : Fin k, mkScalar p (lam i) * x i) * m_tot = 0 :=
          mul_eq_zero_of_valGe_valGt p hlam_val hm_tot_val
        have hrew : (y j * w₀ - d j) - ∑ i : Fin k, mkScalar p (lam i) * (x i * w₀ - c i) =
            (y j * m_tot - d' j) - (∑ i : Fin k, mkScalar p (lam i) * (x i * m_tot - c' i)) -
            (y j - ∑ i : Fin k, mkScalar p (lam i) * x i) * m_tot := by
          dsimp only [c', d']; rw [sub_mul, Finset.sum_mul]
          have h1 : (∑ i : Fin k, mkScalar p (lam i) * (x i * m_tot - (c i - x i * w₀))) -
              (∑ i : Fin k, mkScalar p (lam i) * (x i * w₀ - c i)) =
              ∑ i : Fin k, mkScalar p (lam i) * x i * m_tot := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro i _; ring
          linear_combination h1
        apply hcomp_neg j lam hlam_val
        rw [hrew, hkill, sub_zero]
        exact inH_sub p hbad' (inH_sum p _ _ fun i _ => inH_smul p (lam i) (hm_tot_pos i))
      · have hb : ∃ η₀ : W, InH p (y j * (m₀ + η₀.1) - d' j) := ⟨η, hbad'⟩
        let φ : W →+ R1Quot p ⧸ HSubgroup p :=
          { toFun := fun η' => (y j * η'.1 : R1Quot p ⧸ HSubgroup p)
            map_zero' := by change ((y j * 0 : R1Quot p) : R1Quot p ⧸ HSubgroup p) = 0; simp
            map_add' := fun η₁ η₂ => by
              change ((y j * (η₁.1 + η₂.1) : R1Quot p) : R1Quot p ⧸ HSubgroup p) = _
              rw [mul_add]; rfl }
        have hmem_bad : (φ.ker, {Classical.choose hb}) ∈ badList := by
          refine List.mem_filterMap.mpr ⟨j, List.mem_finRange j, ?_⟩
          rw [dite_eq_left hf, dite_eq_left hb]
        apply hη_good (φ.ker, {Classical.choose hb}) hmem_bad (Classical.choose hb)
          (Finset.mem_singleton_self _)
        change ((y j * (η - Classical.choose hb).1 : R1Quot p) : R1Quot p ⧸ HSubgroup p) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        have hrew : y j * (η - Classical.choose hb).1 =
            (y j * (m₀ + η.1) - d' j) - (y j * (m₀ + (Classical.choose hb).1) - d' j) := by
          change y j * (η.1 - (Classical.choose hb).1) = _; ring
        rw [hrew]
        exact inH_sub p hbad' (Classical.choose_spec hb)

/-- **Corollary (Global Linear $\mathcal{L}_{\mathrm{ring}} \cup \{H\}$-Quantifier Elimination in `R1Quot p`):**
Specializing `R1_Lwild_linear_QE` to $r = -1$ and $w_0 = 0$ eliminates ALL valuation predicates
and gives exact global QF elimination in pure $\mathcal{L}_{\mathrm{ring}} \cup \{H\}$! -/
theorem R1_Lwild_linear_QE_global (p : ℕ) [Fact p.Prime] {k m : ℕ}
    (x c : Fin k → R1Quot p) (y d : Fin m → R1Quot p) :
    (∃ w : R1Quot p, (∀ i : Fin k, InH p (x i * w - c i)) ∧
      (∀ j : Fin m, ¬ InH p (y j * w - d j))) ↔
    (∀ lam : Fin k → ZMod p, (∑ i : Fin k, mkScalar p (lam i) * x i) = 0 →
      InH p (∑ i : Fin k, mkScalar p (lam i) * c i)) ∧
    (∀ j : Fin m, ∀ lam : Fin k → ZMod p, y j = ∑ i : Fin k, mkScalar p (lam i) * x i →
      ¬ InH p (d j - ∑ i : Fin k, mkScalar p (lam i) * c i)) := by
  have hval_ge2 : ∀ z : R1Quot p, R1ValGe p (1 - (-1 : ℚ)) z ↔ z = 0 := fun z => by
    constructor
    · intro h; rw [← r1ValGe_one_iff_eq_zero p]; exact r1ValGe_mono p (by norm_num) h
    · rintro rfl; exact r1ValGe_zero p _
  have hval_gt_neg1 : ∀ w : R1Quot p, R1ValGt p (-1 : ℚ) (w - 0) := fun w => by
    rw [sub_zero]; intro q hq1 hle
    induction w using Quotient.inductionOn' with
    | h f =>
      have hf_in : InR1 p f.1 := f.2
      have hmk : Quotient.mk'' f = mkR1 p f.1 hf_in := rfl
      rw [hmk, r1Coeff_mkR1]
      by_contra hne
      have hnn := (hf_in.1 q (mem_supp.mpr hne)).1
      linarith
  have hqe := R1_Lwild_linear_QE p x c y d 0 (r := -1)
  have hlhs : (∃ w : R1Quot p, R1ValGt p (-1) (w - 0) ∧
      (∀ i : Fin k, InH p (x i * w - c i)) ∧ (∀ j : Fin m, ¬ InH p (y j * w - d j))) ↔
      (∃ w : R1Quot p, (∀ i : Fin k, InH p (x i * w - c i)) ∧
      (∀ j : Fin m, ¬ InH p (y j * w - d j))) :=
    ⟨fun ⟨w, _, hp, hn⟩ => ⟨w, hp, hn⟩, fun ⟨w, hp, hn⟩ => ⟨w, hval_gt_neg1 w, hp, hn⟩⟩
  rw [← hlhs, hqe]
  simp only [mul_zero, zero_sub, hval_ge2, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun lam h0 => ?_, fun j lam heq hbad => ?_⟩
    · have h := inH_neg p (h1 lam h0)
      have hrew : -(∑ i : Fin k, mkScalar p (lam i) * -c i) = ∑ i : Fin k, mkScalar p (lam i) * c i := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; ring
      rwa [hrew] at h
    · apply h2 j lam heq
      have h := inH_neg p hbad
      have hrew : -(d j - ∑ i : Fin k, mkScalar p (lam i) * c i) =
          -d j - ∑ i : Fin k, mkScalar p (lam i) * -c i := by
        rw [neg_sub, sub_eq_add_neg, add_comm]
        have hsum : ∑ i : Fin k, mkScalar p (lam i) * -c i = -(∑ i : Fin k, mkScalar p (lam i) * c i) := by
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; ring
        rw [hsum, sub_neg_eq_add]
      rwa [hrew] at h
  · rintro ⟨h1, h2⟩
    refine ⟨fun lam h0 => ?_, fun j lam heq hbad => ?_⟩
    · have h := inH_neg p (h1 lam h0)
      have hrew : -(∑ i : Fin k, mkScalar p (lam i) * c i) = ∑ i : Fin k, mkScalar p (lam i) * -c i := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; ring
      rwa [hrew] at h
    · apply h2 j lam heq
      have h := inH_neg p hbad
      have hrew : -(-d j - ∑ i : Fin k, mkScalar p (lam i) * -c i) =
          d j - ∑ i : Fin k, mkScalar p (lam i) * c i := by
        have hsum : ∑ i : Fin k, mkScalar p (lam i) * -c i = -(∑ i : Fin k, mkScalar p (lam i) * c i) := by
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; ring
        rw [hsum, sub_neg_eq_add]; ring
      rwa [hrew] at h

end Target1B_ModelCompletenessAndLwildQE

/-! ## Section 3 (Target 1C): Nonstandard Ultrapower `R1Ultra p` Spine, Ideals $P_{\mathrm{std}} / I_{\mathrm{inf}}$, Wild Concentration, & Back-and-Forth Obstruction -/

section Target1C_NonstandardSpine

/-! ### Part 3A: Exact Finite Ray-Shift Identities, Self-Similarity Spine, & $\Psi_m$ Separation -/

private theorem isZInvP_rayStep (p k : ℕ) [Fact p.Prime] :
    IsZInvP p ((1 : ℚ) / (p : ℚ) - (1 : ℚ) / (p : ℚ) ^ (k + 1)) :=
  isZInvP_sub ⟨1, 1, by simp⟩ ⟨1, k + 1, by simp⟩

private theorem rayStep_nonneg (p k : ℕ) [Fact p.Prime] :
    0 ≤ (1 : ℚ) / (p : ℚ) - (1 : ℚ) / (p : ℚ) ^ (k + 1) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hle : (p : ℚ) ≤ (p : ℚ) ^ (k + 1) := by
    simpa using pow_le_pow_right₀ hp1 (Nat.succ_pos k)
  linarith [one_div_le_one_div_of_le hp_pos hle]

/-- **TARGET 1C — LEMMA 3.1 (Exact Finite Ray-Shift Identity, All Primes $p \ge 2$):**
For EVERY prime $p \ge 2$ and EVERY $n : \mathbb{N}$,
$$z_n := \sum_{k < n} t^{1/p - 1/p^{k+1}} \in R_1$$
satisfies the exact telescoping Artin–Schreier shift identity
$$z_n^p - \beta z_n = 1 - t^{1 - 1/p^n} = 1 - \mathrm{topEndR1}\,p\,n!$$ -/
theorem R1_finite_ray_shift (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let z : R1Quot p :=
      ∑ k ∈ Finset.range n,
        monomR1 p ((1 : ℚ) / (p : ℚ) - (1 : ℚ) / (p : ℚ) ^ (k + 1))
          (rayStep_nonneg p k) (isZInvP_rayStep p k)
    z ^ p - betaR1 p * z = 1 - topEndR1 p n := by
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpow_add : ∀ x y : R1Quot p, (x + y) ^ p = x ^ p + y ^ p := fun x y => add_pow_char x y p
  induction n with
  | zero =>
    change (0 : R1Quot p) ^ p - betaR1 p * 0 = 1 - topEndR1 p 0
    have htop0 : topEndR1 p 0 = 1 := by
      unfold topEndR1; change mkR1 p (tQ p (1 - 1 / (p : ℚ) ^ 0)) _ = mkR1 p 1 (inR1_one p)
      rw [mkR1_eq_iff]; simp only [pow_zero, div_one, sub_self]
      exact truncEq_refl _
    rw [zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, sub_zero, htop0, sub_self]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ, hpow_add, mul_add]
    set S : R1Quot p := ∑ k ∈ Finset.range n,
      monomR1 p ((1 : ℚ) / (p : ℚ) - (1 : ℚ) / (p : ℚ) ^ (k + 1))
        (rayStep_nonneg p k) (isZInvP_rayStep p k)
    set a : R1Quot p :=
      monomR1 p ((1 : ℚ) / (p : ℚ) - (1 : ℚ) / (p : ℚ) ^ (n + 1))
        (rayStep_nonneg p n) (isZInvP_rayStep p n)
    have ha_pow : a ^ p = topEndR1 p n := by
      dsimp only [a]; rw [monomR1_pow']; unfold monomR1 topEndR1; rw [mkR1_eq_iff]
      have heq : (p : ℚ) * ((1 : ℚ) / (p : ℚ) - (1 : ℚ) / (p : ℚ) ^ (n + 1)) =
          1 - (1 : ℚ) / (p : ℚ) ^ n := by
        rw [pow_succ (p : ℚ) n]; field_simp [hp_pos.ne', (pow_pos hp_pos n).ne']
      rw [heq]; exact truncEq_refl _
    have ha_mul : betaR1 p * a = topEndR1 p (n + 1) := by
      dsimp only [a]; unfold betaR1 monomR1 topEndR1
      rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, HahnSeries.single_mul_single, one_mul]
      have heq : 1 - (1 : ℚ) / (p : ℚ) + ((1 : ℚ) / (p : ℚ) - (1 : ℚ) / (p : ℚ) ^ (n + 1)) =
          1 - (1 : ℚ) / (p : ℚ) ^ (n + 1) := by ring
      rw [heq]; exact truncEq_refl _
    calc (S ^ p + a ^ p) - (betaR1 p * S + betaR1 p * a)
        = (S ^ p - betaR1 p * S) + a ^ p - betaR1 p * a := by ring
      _ = (1 - topEndR1 p n) + topEndR1 p n - topEndR1 p (n + 1) := by rw [ih, ha_pow, ha_mul]
      _ = 1 - topEndR1 p (n + 1) := by ring

private theorem isZInvP_m4Step (k : ℕ) :
    IsZInvP 2 ((1 : ℚ) / 4 - (1 : ℚ) / (2 : ℚ) ^ (k + 2)) :=
  isZInvP_sub ⟨1, 2, by norm_num⟩ ⟨1, k + 2, by simp⟩

private theorem m4Step_nonneg (k : ℕ) :
    0 ≤ (1 : ℚ) / 4 - (1 : ℚ) / (2 : ℚ) ^ (k + 2) := by
  have hle : (4 : ℚ) ≤ (2 : ℚ) ^ (k + 2) := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (show 2 ≤ k + 2 by omega)
    norm_num at h; exact h
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 4) hle]

/-- **TARGET 1C — LEMMA 3.2 (Exact Finite Moore-4 Shift Identity at $p = 2$):**
For EVERY $n : \mathbb{N}$, the explicit element
$$w_n := \sum_{j < n} \bigl(t^{1/4 - 1/2^{3j+2}} + t^{1/4 - 1/2^{3j+3}}\bigr) \in R_1$$
satisfies the exact single-monomial telescoping Moore-4 identity
$$w_n^4 + t^{1/2} w_n^2 + t^{3/4} w_n = 1 + t^{1 - 1/2^{3n}} = 1 + \mathrm{topEndR1}\,2\,(3n)!$$ -/
theorem R1_moore4_finite_shift (n : ℕ) :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    let α : R1Quot 2 := monomR1 2 ((1 : ℚ) / 4) (by norm_num) isZInvP_one_div_4
    let step : ℕ → R1Quot 2 := fun k =>
      monomR1 2 ((1 : ℚ) / 4 - (1 : ℚ) / (2 : ℚ) ^ (k + 2)) (m4Step_nonneg k) (isZInvP_m4Step k)
    let w : R1Quot 2 := ∑ j ∈ Finset.range n, (step (3 * j) + step (3 * j + 1))
    w ^ 4 + α ^ 2 * w ^ 2 + α ^ 3 * w = 1 + topEndR1 2 (3 * n) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have _ : CharP (R1Quot 2) 2 := R1Quot_charP 2
  dsimp only
  let α : R1Quot 2 := monomR1 2 ((1 : ℚ) / 4) (by norm_num) isZInvP_one_div_4
  let step : ℕ → R1Quot 2 := fun k =>
    monomR1 2 ((1 : ℚ) / 4 - (1 : ℚ) / (2 : ℚ) ^ (k + 2)) (m4Step_nonneg k) (isZInvP_m4Step k)
  let M4 : R1Quot 2 → R1Quot 2 := fun u => u ^ 4 + α ^ 2 * u ^ 2 + α ^ 3 * u
  have hM4_add : ∀ u v : R1Quot 2, M4 (u + v) = M4 u + M4 v := by
    intro u v; dsimp only [M4]
    have h2 := add_pow_char u v 2
    have h4 : (u + v) ^ 4 = u ^ 4 + v ^ 4 := by
      calc (u + v) ^ 4 = ((u + v) ^ 2) ^ 2 := by ring
        _ = (u ^ 2 + v ^ 2) ^ 2 := by rw [h2]
        _ = (u ^ 2) ^ 2 + (v ^ 2) ^ 2 := add_pow_char _ _ 2
        _ = u ^ 4 + v ^ 4 := by ring
    rw [h4, h2]; ring
  have hα2 : α ^ 2 = monomR1 2 ((1 : ℚ) / 2) (by norm_num) ⟨1, 1, by norm_num⟩ := by
    dsimp only [α]; rw [monomR1_pow']; unfold monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
  have hα3 : α ^ 3 = monomR1 2 ((3 : ℚ) / 4) (by norm_num) ⟨3, 2, by norm_num⟩ := by
    dsimp only [α]; rw [monomR1_pow']; unfold monomR1; rw [mkR1_eq_iff]; norm_num; exact truncEq_refl _
  have hM4_step : ∀ k : ℕ, M4 (step k) = topEndR1 2 k + topEndR1 2 (k + 1) + topEndR1 2 (k + 2) := by
    intro k; dsimp only [M4, step]
    have h1 : monomR1 2 ((1 : ℚ) / 4 - 1 / (2 : ℚ) ^ (k + 2)) (m4Step_nonneg k) (isZInvP_m4Step k) ^ 4 =
        topEndR1 2 k := by
      rw [monomR1_pow']; unfold monomR1 topEndR1; rw [mkR1_eq_iff]
      have heq : ((4 : ℕ) : ℚ) * ((1 : ℚ) / 4 - 1 / (2 : ℚ) ^ (k + 2)) = 1 - 1 / (2 : ℚ) ^ k := by
        rw [pow_add (2 : ℚ) k 2]; push_cast; field_simp [(by positivity : (2 : ℚ) ^ k ≠ 0)]; ring
      rw [heq]; exact truncEq_refl _
    have h2 : α ^ 2 * monomR1 2 ((1 : ℚ) / 4 - 1 / (2 : ℚ) ^ (k + 2)) (m4Step_nonneg k) (isZInvP_m4Step k) ^ 2 =
        topEndR1 2 (k + 1) := by
      rw [hα2, monomR1_pow']; unfold monomR1 topEndR1
      rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, HahnSeries.single_mul_single, one_mul]
      have heq : (1 : ℚ) / 2 + ((2 : ℕ) : ℚ) * ((1 : ℚ) / 4 - 1 / (2 : ℚ) ^ (k + 2)) =
          1 - 1 / (2 : ℚ) ^ (k + 1) := by
        rw [pow_succ (2 : ℚ) (k + 1)]; push_cast
        field_simp [(by positivity : (2 : ℚ) ^ (k + 1) ≠ 0)]; ring
      rw [heq]; exact truncEq_refl _
    have h3 : α ^ 3 * monomR1 2 ((1 : ℚ) / 4 - 1 / (2 : ℚ) ^ (k + 2)) (m4Step_nonneg k) (isZInvP_m4Step k) =
        topEndR1 2 (k + 2) := by
      rw [hα3]; unfold monomR1 topEndR1
      rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, HahnSeries.single_mul_single, one_mul]
      have heq : (3 : ℚ) / 4 + ((1 : ℚ) / 4 - 1 / (2 : ℚ) ^ (k + 2)) = 1 - 1 / (2 : ℚ) ^ (k + 2) := by ring
      rw [heq]; exact truncEq_refl _
    rw [h1, h2, h3]
  have hM4_pair : ∀ j : ℕ, M4 (step (3 * j) + step (3 * j + 1)) =
      topEndR1 2 (3 * j) + topEndR1 2 (3 * j + 3) := by
    intro j
    rw [hM4_add, hM4_step (3 * j), hM4_step (3 * j + 1)]
    have hmid1 : topEndR1 2 (3 * j + 1) + topEndR1 2 (3 * j + 1) = 0 := CharTwo.add_self_eq_zero _
    have hmid2 : topEndR1 2 (3 * j + 2) + topEndR1 2 (3 * j + 2) = 0 := CharTwo.add_self_eq_zero _
    calc topEndR1 2 (3 * j) + topEndR1 2 (3 * j + 1) + topEndR1 2 (3 * j + 2) +
            (topEndR1 2 (3 * j + 1) + topEndR1 2 (3 * j + 1 + 1) + topEndR1 2 (3 * j + 1 + 2))
        = topEndR1 2 (3 * j) + (topEndR1 2 (3 * j + 1) + topEndR1 2 (3 * j + 1)) +
          (topEndR1 2 (3 * j + 2) + topEndR1 2 (3 * j + 2)) + topEndR1 2 (3 * j + 3) := by ring
      _ = topEndR1 2 (3 * j) + topEndR1 2 (3 * j + 3) := by rw [hmid1, hmid2]; ring
  change M4 (∑ j ∈ Finset.range n, (step (3 * j) + step (3 * j + 1))) = 1 + topEndR1 2 (3 * n)
  induction n with
  | zero =>
    have htop0 : topEndR1 2 0 = 1 := by
      unfold topEndR1; change mkR1 2 (tQ 2 (1 - 1 / (2 : ℚ) ^ 0)) _ = mkR1 2 1 (inR1_one 2)
      rw [mkR1_eq_iff]; simp only [pow_zero, div_one, sub_self]; exact truncEq_refl _
    simp only [Finset.range_zero, Finset.sum_empty, Nat.mul_zero, htop0]
    rw [CharTwo.add_self_eq_zero]; dsimp only [M4]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, hM4_add, ih, hM4_pair n]
    have hcancel : topEndR1 2 (3 * n) + topEndR1 2 (3 * n) = 0 := CharTwo.add_self_eq_zero _
    rw [show 3 * (n + 1) = 3 * n + 3 by omega]
    calc 1 + topEndR1 2 (3 * n) + (topEndR1 2 (3 * n) + topEndR1 2 (3 * n + 3))
        = 1 + (topEndR1 2 (3 * n) + topEndR1 2 (3 * n)) + topEndR1 2 (3 * n + 3) := by ring
      _ = 1 + topEndR1 2 (3 * n + 3) := by rw [hcancel, add_zero]

/-- **TARGET 1C — THEOREM 3.3 (Exact Self-Similarity of `R1Quot p` Modulo $t^{1/p^k}$):**
For EVERY prime $p \ge 2$ and EVERY $k : \mathbb{N}$, the quotient
$$R_1 / (t^{1/p^k}) \;\simeq_{+\!*}\; R_1$$
is explicitly ring-isomorphic to $R_1$ itself! -/
noncomputable def R1_quot_by_inv_pow_equiv_R1 (p k : ℕ) [Fact p.Prime] :
    (R1Quot p ⧸ Ideal.span (Set.singleton (monomR1 p ((1 : ℚ) / (p : ℚ) ^ k) (by positivity)
      (isZInvP_inv_pow' p k)))) ≃+* R1Quot p := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have heq_zpow : (p : ℚ) ^ (-(k : ℤ)) = (1 : ℚ) / (p : ℚ) ^ k := by
    rw [zpow_neg, zpow_natCast, one_div]
  let e := R1_pow_scale_trunc_equiv p (-(k : ℤ))
  -- Lift `e.toRingHom ∘ Ideal.Quotient.mk (R1MTruncIdeal p (p^(-k)))` through `R1TruncIdeal p`!
  let π : R1Quot p →+* R1Quot p :=
    Ideal.Quotient.lift (R1TruncIdeal p)
      (e.toRingHom.comp (Ideal.Quotient.mk (R1MTruncIdeal p ((p : ℚ) ^ (-(k : ℤ)))))) (by
        intro f hf
        rw [RingHom.comp_apply, map_eq_zero_iff e.toRingHom e.injective, Ideal.Quotient.eq_zero_iff_mem]
        intro q hq
        have hle1 : (p : ℚ) ^ (-(k : ℤ)) ≤ 1 := by
          rw [heq_zpow]; exact div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
            (by positivity)
        exact hf q (lt_of_lt_of_le hq hle1))
  have hsurj : Function.Surjective π := by
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    induction z using Quotient.inductionOn' with
    | h f => exact ⟨Ideal.Quotient.mk (R1TruncIdeal p) f, rfl⟩
  have hker : RingHom.ker π = Ideal.span (Set.singleton (monomR1 p ((1 : ℚ) / (p : ℚ) ^ k) (by positivity)
      (isZInvP_inv_pow' p k))) := by
    let gen : R1Quot p := monomR1 p ((1 : ℚ) / (p : ℚ) ^ k) (by positivity) (isZInvP_inv_pow' p k)
    ext x
    rw [RingHom.mem_ker]
    change π x = 0 ↔ x ∈ Ideal.span {gen}
    rw [Ideal.mem_span_singleton]
    dsimp only [gen]
    induction x using Quotient.inductionOn' with
    | h f =>
      have hf_in : InR1 p f.1 := f.2
      have hmk : Quotient.mk'' f = mkR1 p f.1 hf_in := rfl
      rw [hmk]
      change e (Ideal.Quotient.mk (R1MTruncIdeal p ((p : ℚ) ^ (-(k : ℤ)))) f) = 0 ↔ _
      rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]
      have hval_iff : R1ValGe p ((1 : ℚ) / (p : ℚ) ^ k) (mkR1 p f.1 hf_in) ↔
          f ∈ R1MTruncIdeal p ((p : ℚ) ^ (-(k : ℤ))) := by
        constructor
        · intro h q hq
          rw [heq_zpow] at hq
          have hq1 : q < 1 := lt_of_lt_of_le hq
            (div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)) (by positivity))
          have hc := h q hq1 hq
          rwa [r1Coeff_mkR1] at hc
        · intro h q hq1 hqlt
          rw [r1Coeff_mkR1]; exact h q (by rwa [heq_zpow])
      rw [← hval_iff, R1_dvd_iff_valGe]
      rcases k with _ | k'
      · simp only [pow_zero, div_one]
        have hm0 : monomR1 p 1 (by positivity) (isZInvP_one p) = 0 := by
          apply monomR1_eq_zero_of_ge_one'; exact le_rfl
        constructor
        · intro h
          refine ⟨fun _ => (r1ValGe_one_iff_eq_zero p).mp h, fun a ha1 ha => ?_⟩
          exact absurd (hm0 ▸ r1Coeff_zero p a ha1) ha.1
        · intro h
          exact (r1ValGe_one_iff_eq_zero p).mpr (h.1 hm0)
      · have hlt1 : (1 : ℚ) / (p : ℚ) ^ (k' + 1) < 1 := by
          rw [div_lt_one (pow_pos hp_pos _)]
          exact one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (Nat.succ_ne_zero _)
        have hlead : HasLeadingVal p ((1 : ℚ) / (p : ℚ) ^ (k' + 1)) hlt1
            (monomR1 p ((1 : ℚ) / (p : ℚ) ^ (k' + 1)) (by positivity) (isZInvP_inv_pow' p (k' + 1))) := by
          refine ⟨?_, fun y hy => ?_⟩
          · unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero
          · unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hy.ne]
        constructor
        · intro h
          refine ⟨fun h0 => absurd (congrArg (r1Coeff p _ hlt1) h0) (by rw [r1Coeff_zero]; exact hlead.1),
            fun a ha1 ha => ?_⟩
          rw [leadingVal_unique p ha hlead]; exact h
        · intro h; exact h.2 _ hlt1 hlead
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

/-- Pure-ring $\Sigma_2$ ($\exists\forall$) sentence asserting that the $m$-nilpotent ideal
$\{y \in R : y^m = 0\}$ is principal! -/
def PsiM (m : ℕ) (R : Type*) [CommRing R] : Prop :=
  ∃ x : R, x ^ m = 0 ∧ ∀ y : R, y ^ m = 0 → x ∣ y

/-- Helper: leading-valuation power law on `HSeries p` — if `f.coeff a ≠ 0` and `f.coeff q = 0` for `q < a`,
then `(f ^ m).coeff (m * a) = (f.coeff a) ^ m` and `(f ^ m).coeff q = 0` for `q < m * a`. -/
private theorem hseries_pow_leading {p : ℕ} [Fact p.Prime] {f : HSeries p} {a : ℚ}
    (ha_ne : f.coeff a ≠ 0) (ha_min : ∀ q < a, f.coeff q = 0) (m : ℕ) :
    (f ^ m).coeff ((m : ℚ) * a) = (f.coeff a) ^ m ∧
    ∀ q < (m : ℚ) * a, (f ^ m).coeff q = 0 := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    refine ⟨by change (1 : HSeries p).coeff 0 = 1; simp, fun q hq => ?_⟩
    change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff q = 0
    rw [HahnSeries.coeff_single, ite_eq_right hq.ne]
  | succ m ih =>
    rw [pow_succ f m, pow_succ (f.coeff a) m]
    have hcast : ((m + 1 : ℕ) : ℚ) * a = (m : ℚ) * a + a := by push_cast; ring
    rw [hcast]
    constructor
    · rw [HahnSeries.coeff_mul]
      have hmem : ((m : ℚ) * a, a) ∈ Finset.antidiagonal (f ^ m).isPWO_support f.isPWO_support ((m : ℚ) * a + a) := by
        rw [Finset.mem_antidiagonal]
        refine ⟨mem_supp.mpr (by rw [ih.1]; exact pow_ne_zero m ha_ne), mem_supp.mpr ha_ne, rfl⟩
      rw [Finset.sum_eq_single ((m : ℚ) * a, a)]
      · rw [ih.1]
      · intro t ht hne
        rw [Finset.mem_antidiagonal] at ht
        by_cases h1 : t.1 < (m : ℚ) * a
        · rw [ih.2 t.1 h1, zero_mul]
        · by_cases h2 : t.2 < a
          · rw [ha_min t.2 h2, mul_zero]
          · exfalso; apply hne; ext <;> linarith [ht.2.2]
      · intro hnot; exact absurd hmem hnot
    · intro q hq
      rw [HahnSeries.coeff_mul]; apply Finset.sum_eq_zero; intro t ht
      rw [Finset.mem_antidiagonal] at ht
      by_cases h1 : t.1 < (m : ℚ) * a
      · rw [ih.2 t.1 h1, zero_mul]
      · rw [ha_min t.2 (by linarith [ht.2.2]), mul_zero]

/-- **TARGET 1C — THEOREM 3.4(a) (`R1Quot p` Falsifies $\Psi_m$ for ALL $m \ge 2$ with $p \nmid m$):**
Unlike `RmQuot p m`, the $m$-nilpotent radical $\{y \in R_1 : y^m = 0\}$ is NEVER principal
when $p \nmid m$ ($m \ge 2$), because $1/m \notin \mathbb{Z}[1/p]$! -/
theorem R1_falsifies_PsiM (p m : ℕ) [Fact p.Prime] (hm : 2 ≤ m) (hndvd : ¬ p ∣ m) :
    ¬ PsiM m (R1Quot p) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  rintro ⟨x, hxm, hgen⟩
  -- First, `x ≠ 0` (since `topEndR1 p m ≠ 0` yet `(topEndR1 p m)^m = 0`):
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hpow_gt : (m : ℚ) < (p : ℚ) ^ m := by
      have h1 : m < 2 ^ m := Nat.lt_two_pow_self
      have h2 : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp_prime.two_le m
      exact_mod_cast lt_of_lt_of_le h1 h2
    have htop_m0 : topEndR1 p m ^ m = 0 := by
      unfold topEndR1; rw [← mkR1_pow, ← mkR1_zero, mkR1_eq_iff]
      intro q hq
      rw [tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul, HahnSeries.coeff_single, HahnSeries.coeff_zero]
      apply ite_eq_right
      have hge1 : (1 : ℚ) ≤ (m : ℚ) * (1 - 1 / (p : ℚ) ^ m) := by
        have h1 : (m : ℚ) / (p : ℚ) ^ m < 1 := (div_lt_one (pow_pos hp_pos m)).mpr hpow_gt
        have h2 : (m : ℚ) * (1 - 1 / (p : ℚ) ^ m) = (m : ℚ) - (m : ℚ) / (p : ℚ) ^ m := by ring
        have hm2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
        linarith
      linarith
    have hdvd0 : (0 : R1Quot p) ∣ topEndR1 p m := hx0 ▸ hgen (topEndR1 p m) htop_m0
    have htop0 : topEndR1 p m = 0 := zero_dvd_iff.mp hdvd0
    have hlt1 : 1 - (1 : ℚ) / (p : ℚ) ^ m < 1 := by linarith [div_pos one_pos (pow_pos hp_pos m)]
    have hc := congrArg (r1Coeff p (1 - 1 / (p : ℚ) ^ m) hlt1) htop0
    rw [r1Coeff_zero] at hc
    unfold topEndR1 at hc; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same] at hc
    exact one_ne_zero hc
  -- Extract leading valuation `a < 1` of `x` (and note `a ∈ Z[1/p]`):
  obtain ⟨a, ha1, _, ha_zp, ha_lead⟩ := exists_leadingVal_of_ne_zero p hx_ne
  obtain ⟨fx, hfx⟩ : ∃ fx : R1Subring p, Quotient.mk'' fx = x := Quotient.exists_rep x
  have hfx_in : InR1 p fx.1 := fx.2
  have hx_eq : x = mkR1 p fx.1 hfx_in := hfx.symm
  have hfx_a_ne : fx.1.coeff a ≠ 0 := by
    have h := ha_lead.1; rwa [hx_eq, r1Coeff_mkR1] at h
  have hfx_a_min : ∀ q < a, fx.1.coeff q = 0 := by
    intro q hq
    have h := ha_lead.2 q hq; rwa [hx_eq, r1Coeff_mkR1] at h
  -- Show `1 ≤ m * a` (otherwise `(fx^m).coeff (m*a) = (fx.coeff a)^m ≠ 0`, contradicting `x^m = 0`):
  have hma_ge1 : (1 : ℚ) ≤ (m : ℚ) * a := by
    by_contra hlt; push Not at hlt
    have hc := congrArg (r1Coeff p ((m : ℚ) * a) hlt) hxm
    rw [hx_eq, ← mkR1_pow, r1Coeff_mkR1, r1Coeff_zero,
      (hseries_pow_leading hfx_a_ne hfx_a_min m).1] at hc
    exact pow_ne_zero m hfx_a_ne hc
  -- Show `1 < m * a` strictly (since `a ∈ Z[1/p]` and `¬ p ∣ m`!):
  have hma_gt1 : (1 : ℚ) < (m : ℚ) * a := by
    rcases lt_or_eq_of_le hma_ge1 with hgt | heq
    · exact hgt
    · exfalso
      obtain ⟨u, k, hak⟩ := ha_zp
      have hmul : (m : ℚ) * (u : ℚ) = (p : ℚ) ^ k := by
        have h1 : (m : ℚ) * ((u : ℚ) / (p : ℚ) ^ k) = 1 := by rw [← hak]; exact heq.symm
        have h2 := congrArg (· * (p : ℚ) ^ k) h1
        rw [one_mul, mul_assoc, div_mul_cancel₀ _ (pow_pos hp_pos k).ne'] at h2
        exact h2
      have hmul_int : (m : ℤ) * u = (p : ℤ) ^ k := by exact_mod_cast hmul
      have hmul_nat : m * u.natAbs = p ^ k := by
        have h := congrArg Int.natAbs hmul_int
        simpa [Int.natAbs_mul, Int.natAbs_pow] using h
      have hmdvd : m ∣ p ^ k := ⟨u.natAbs, hmul_nat.symm⟩
      obtain ⟨q, hq_prime, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hqp : q ∣ p := hq_prime.dvd_of_dvd_pow (dvd_trans hqm hmdvd)
      have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hqp
      exact hndvd (hq_eq ▸ hqm)
  -- Pick `k` with `1 / p^k < a - 1/m` and `N := ⌊p^k / m⌋ + 1`, so `1/m < N / p^k < a`!
  have hgap : 0 < a - 1 / (m : ℚ) := by
    have : 1 / (m : ℚ) < a := by rw [div_lt_iff₀ hm_pos]; linarith
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 : ℚ) / (p : ℚ) ^ k < a - 1 / (m : ℚ) := by
    obtain ⟨K, hK⟩ := exists_nat_gt ((1 : ℚ) / (a - 1 / (m : ℚ)))
    refine ⟨K, ?_⟩
    have hlt_p : (K : ℚ) < (p : ℚ) ^ K := by
      have h1 : K < 2 ^ K := Nat.lt_two_pow_self
      have h2 : 2 ^ K ≤ p ^ K := Nat.pow_le_pow_left hp_prime.two_le K
      exact_mod_cast lt_of_lt_of_le h1 h2
    have hgt : 1 / (a - 1 / (m : ℚ)) < (p : ℚ) ^ K := lt_trans hK hlt_p
    rw [div_lt_iff₀ (pow_pos hp_pos K), mul_comm, ← div_lt_iff₀ hgap]; exact hgt
  let N : ℕ := p ^ k / m + 1
  have hN_gt : (1 : ℚ) / (m : ℚ) < (N : ℚ) / (p : ℚ) ^ k := by
    rw [div_lt_div_iff₀ hm_pos (pow_pos hp_pos k), one_mul]
    have hnat : p ^ k < N * m := by
      dsimp only [N]; have := Nat.lt_div_mul_add (a := p ^ k) (b := m) (by omega : 0 < m)
      linarith
    exact_mod_cast hnat
  have hN_lt : (N : ℚ) / (p : ℚ) ^ k < a := by
    have hnat : (N - 1) * m ≤ p ^ k := by dsimp only [N]; simp [Nat.div_mul_le_self]
    have hq : ((N : ℚ) - 1) * (m : ℚ) ≤ (p : ℚ) ^ k := by
      have : ((N - 1 : ℕ) : ℚ) * (m : ℚ) ≤ (p : ℚ) ^ k := by exact_mod_cast hnat
      rwa [Nat.cast_sub (by dsimp only [N]; exact Nat.succ_pos _), Nat.cast_one] at this
    have hle : (N : ℚ) / (p : ℚ) ^ k ≤ 1 / (m : ℚ) + 1 / (p : ℚ) ^ k := by
      rw [div_le_iff₀ (pow_pos hp_pos k)]
      have h1 : ((N : ℚ) - 1) ≤ (p : ℚ) ^ k / (m : ℚ) := (le_div_iff₀ hm_pos).mpr hq
      have h2 : (1 / (m : ℚ) + 1 / (p : ℚ) ^ k) * (p : ℚ) ^ k = (p : ℚ) ^ k / (m : ℚ) + 1 := by
        field_simp [(pow_pos hp_pos k).ne', hm_pos.ne']
      linarith
    linarith
  have hN_zp : IsZInvP p ((N : ℚ) / (p : ℚ) ^ k) := ⟨N, k, by simp⟩
  let y : R1Quot p := monomR1 p ((N : ℚ) / (p : ℚ) ^ k) (by positivity) hN_zp
  have hym : y ^ m = 0 := by
    dsimp only [y]; rw [monomR1_pow']; apply monomR1_eq_zero_of_ge_one'
    have hgt1 : (1 : ℚ) < (m : ℚ) * ((N : ℚ) / (p : ℚ) ^ k) := by
      have := mul_lt_mul_of_pos_left hN_gt hm_pos
      rwa [mul_one_div_cancel hm_pos.ne'] at this
    linarith
  have hdvd : x ∣ y := hgen y hym
  -- Yet `x ∣ y` implies `R1ValGe p a y` (via `R1_dvd_iff_valGe`), contradicting `y.coeff (N/p^k) = 1 ≠ 0`!
  have hy_ge : R1ValGe p a y := ((R1_dvd_iff_valGe p x y).mp hdvd).2 a ha1 ha_lead
  have hc0 := hy_ge ((N : ℚ) / (p : ℚ) ^ k) (lt_trans hN_lt ha1) hN_lt
  dsimp only [y] at hc0; unfold monomR1 at hc0
  rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same] at hc0
  exact one_ne_zero hc0

/-- **TARGET 1C — THEOREM 3.4(b) (`RmQuot p m` Satisfies $\Psi_m$ for ALL $m \ge 1$):**
In $R_m = \mathbb{F}_p[s^{1/p^\infty}] / (s^m)$, the ideal $\{y : y^m = 0\}$ IS principal,
generated by $x = s^1$! Together with `R1_falsifies_PsiM`, this gives a single explicit
$\exists\forall$ pure-ring separator between $R_1$ and $R_m$ whenever $p \nmid m$ ($m \ge 2$). -/
theorem RmQuot_satisfies_PsiM (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    PsiM m (RmQuot p (m : ℚ)) := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  let s1Sub : R1Subring p := ⟨tQ p 1, inR1_single zero_le_one (isZInvP_one p) 1⟩
  let x : RmQuot p (m : ℚ) := Ideal.Quotient.mk (R1MTruncIdeal p (m : ℚ)) s1Sub
  refine ⟨x, ?_, ?_⟩
  · change Ideal.Quotient.mk (R1MTruncIdeal p (m : ℚ)) (s1Sub ^ m) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    intro q hq
    change ((tQ p 1) ^ m).coeff q = 0
    rw [tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one, HahnSeries.coeff_single]
    exact ite_eq_right hq.ne
  · intro y hym
    induction y using Quotient.inductionOn' with
    | h fy =>
      have hfy_in : InR1 p fy.1 := fy.2
      have hym_mem : fy ^ m ∈ R1MTruncIdeal p (m : ℚ) := by
        have hmk : Ideal.Quotient.mk (R1MTruncIdeal p (m : ℚ)) (fy ^ m) = 0 := by
          rw [map_pow]; exact hym
        exact (Ideal.Quotient.eq_zero_iff_mem).mp hmk
      -- Show `∀ q < 1, fy.1.coeff q = 0`!
      have hvan1 : ∀ q < (1 : ℚ), fy.1.coeff q = 0 := by
        by_contra hnot; push Not at hnot
        -- Pick minimum `a < 1` in `fy.1.support`!
        classical
        let S := hfy_in.2.toFinset
        obtain ⟨q₀, hq₀1, hq₀ne⟩ := hnot
        have hSne : S.Nonempty := ⟨q₀, hfy_in.2.mem_toFinset.mpr (mem_supp.mpr hq₀ne)⟩
        let a := S.min' hSne
        have ha_mem : a ∈ S := Finset.min'_mem S hSne
        have ha_ne : fy.1.coeff a ≠ 0 := mem_supp.mp (hfy_in.2.mem_toFinset.mp ha_mem)
        have ha_min : ∀ q < a, fy.1.coeff q = 0 := fun q hq => by
          by_contra hne
          have hle := Finset.min'_le S q (hfy_in.2.mem_toFinset.mpr (mem_supp.mpr hne))
          linarith
        have ha_lt1 : a < 1 := lt_of_le_of_lt
          (Finset.min'_le S q₀ (hfy_in.2.mem_toFinset.mpr (mem_supp.mpr hq₀ne))) hq₀1
        have hma_lt : (m : ℚ) * a < (m : ℚ) := by nlinarith
        have h0 : (fy.1 ^ m).coeff ((m : ℚ) * a) = 0 := hym_mem ((m : ℚ) * a) hma_lt
        rw [(hseries_pow_leading ha_ne ha_min m).1] at h0
        exact pow_ne_zero m ha_ne h0
      -- Hence `g := tQ p (-1) * fy.1 ∈ R1Subring p` satisfies `s1Sub * g = fy`!
      let g : HSeries p := tQ p (-1) * fy.1
      have hg_in : InR1 p g := by
        refine ⟨fun q hq => ?_, ?_⟩
        · dsimp only [g] at hq
          rw [mem_supp, tQ, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
          have hmem := mem_supp.mpr hq
          have hge1 : (1 : ℚ) ≤ q + 1 := by
            by_contra hlt; exact hq (hvan1 (q + 1) (not_le.mp hlt))
          have hzp := isZInvP_sub (hfy_in.1 _ hmem).2 (isZInvP_one p)
          rw [add_sub_cancel_right] at hzp
          exact ⟨by linarith, hzp⟩
        · have hsub : g.support ⊆ (fun r => r - 1) '' fy.1.support := by
            intro q hq; dsimp only [g] at hq
            rw [mem_supp, tQ, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
            exact ⟨q + 1, mem_supp.mpr hq, by ring⟩
          exact (hfy_in.2.image _).subset hsub
      refine ⟨Ideal.Quotient.mk (R1MTruncIdeal p (m : ℚ)) ⟨g, hg_in⟩, ?_⟩
      change Ideal.Quotient.mk (R1MTruncIdeal p (m : ℚ)) fy =
        Ideal.Quotient.mk (R1MTruncIdeal p (m : ℚ)) (s1Sub * ⟨g, hg_in⟩)
      congr 1; apply Subtype.ext
      change fy.1 = tQ p 1 * (tQ p (-1) * fy.1)
      rw [← mul_assoc, tQ, tQ, HahnSeries.single_mul_single, add_neg_cancel, one_mul]
      change fy.1 = 1 * fy.1; rw [one_mul]

/-! ### Part 3B: Genuine Nonprincipal Ultrapower `R1Ultra p`, Ideal Duality, Wild Concentration, & Non-Tameness -/

/-- Canonical nonprincipal ultrafilter on $\mathbb{N}$ extending the cofinite filter. -/
noncomputable def omegaUltra : Ultrafilter ℕ :=
  Ultrafilter.of Filter.cofinite

/-- Every tail $\{n \in \mathbb{N} : N \le n\}$ belongs to `omegaUltra`. -/
theorem eventually_ge_omegaUltra (N : ℕ) : ∀ᶠ n in (omegaUltra : Filter ℕ), N ≤ n :=
  Ultrafilter.of_le Filter.cofinite
    (Filter.mem_cofinite.mpr ((Set.finite_lt_nat N).subset (fun n hn => by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hn
      exact hn)))

/-- The genuine nonprincipal ultrapower $R_1^\mathcal{U} = \prod_\mathcal{U} R_1$ (an $\aleph_1$-saturated
elementary extension of $R_1$!). -/
abbrev R1Ultra (p : ℕ) [Fact p.Prime] := Filter.Germ (omegaUltra : Filter ℕ) (R1Quot p)

/-- Diagonal ring homomorphism $R_1 \hookrightarrow R_1^\mathcal{U}$ sending $x \mapsto (x, x, \dots)_\mathcal{U}$. -/
def diagUltra (p : ℕ) [Fact p.Prime] : R1Quot p →+* R1Ultra p where
  toFun x := (fun _ : ℕ => x : R1Ultra p)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem diagUltra_injective (p : ℕ) [Fact p.Prime] : Function.Injective (diagUltra p) := by
  intro x y hxy
  have hev : ∀ᶠ _ : ℕ in (omegaUltra : Filter ℕ), x = y := Filter.Germ.coe_eq.mp hxy
  obtain ⟨_, h⟩ := hev.exists
  exact h

/-- Critical parameter $\beta^* = \mathrm{diagUltra}\,p\,(\beta) \in R_1^\mathcal{U}$. -/
def betaUltra (p : ℕ) [Fact p.Prime] : R1Ultra p := diagUltra p (betaR1 p)

/-- Helper: `monomR1 p (1 / p ^ (n + 1))` divides `z` in `R1Quot p` iff `R1ValGe p (1 / p ^ (n + 1)) z`. -/
private theorem monom_inv_pow_dvd_iff (p n : ℕ) [Fact p.Prime] (z : R1Quot p) :
    monomR1 p ((1 : ℚ) / (p : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow' p (n + 1)) ∣ z ↔
    R1ValGe p ((1 : ℚ) / (p : ℚ) ^ (n + 1)) z := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlt1 : (1 : ℚ) / (p : ℚ) ^ (n + 1) < 1 := by
    rw [div_lt_one (pow_pos hp_pos _)]
    exact one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (Nat.succ_ne_zero _)
  have hlead : HasLeadingVal p ((1 : ℚ) / (p : ℚ) ^ (n + 1)) hlt1
      (monomR1 p ((1 : ℚ) / (p : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow' p (n + 1))) := by
    refine ⟨?_, fun y hy => ?_⟩
    · unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero
    · unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hy.ne]
  rw [R1_dvd_iff_valGe]
  constructor
  · intro h; exact h.2 _ hlt1 hlead
  · intro h
    refine ⟨fun h0 => absurd (congrArg (r1Coeff p _ hlt1) h0) (by rw [r1Coeff_zero]; exact hlead.1),
      fun a ha1 ha => ?_⟩
    rw [leadingVal_unique p ha hlead]; exact h

/-- Helper: `topEndR1 p (n + 1)` divides `z` in `R1Quot p` iff `R1ValGe p (1 - 1 / p ^ (n + 1)) z`. -/
private theorem topEnd_dvd_iff (p n : ℕ) [Fact p.Prime] (z : R1Quot p) :
    topEndR1 p (n + 1) ∣ z ↔ R1ValGe p (1 - (1 : ℚ) / (p : ℚ) ^ (n + 1)) z := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlt1 : 1 - (1 : ℚ) / (p : ℚ) ^ (n + 1) < 1 := by linarith [div_pos one_pos (pow_pos hp_pos (n + 1))]
  have hlead : HasLeadingVal p (1 - (1 : ℚ) / (p : ℚ) ^ (n + 1)) hlt1 (topEndR1 p (n + 1)) := by
    refine ⟨?_, fun y hy => ?_⟩
    · unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same]; exact one_ne_zero
    · unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right hy.ne]
  rw [R1_dvd_iff_valGe]
  constructor
  · intro h; exact h.2 _ hlt1 hlead
  · intro h
    refine ⟨fun h0 => absurd (congrArg (r1Coeff p _ hlt1) h0) (by rw [r1Coeff_zero]; exact hlead.1),
      fun a ha1 ha => ?_⟩
    rw [leadingVal_unique p ha hlead]; exact h

/-- Helper: divisibility by a constant `diagUltra p a` in `R1Ultra p` is coordinatewise divisibility a.e. -/
private theorem diagUltra_dvd_iff (p : ℕ) [Fact p.Prime] (a : R1Quot p) (f : ℕ → R1Quot p) :
    diagUltra p a ∣ (f : R1Ultra p) ↔ ∀ᶠ k in (omegaUltra : Filter ℕ), a ∣ f k := by
  constructor
  · rintro ⟨q, hq⟩
    induction q using Filter.Germ.inductionOn with
    | h g =>
      have hev : ∀ᶠ k in (omegaUltra : Filter ℕ), f k = a * g k := Filter.Germ.coe_eq.mp hq
      exact hev.mono fun k hk => ⟨g k, hk⟩
  · intro hev
    classical
    let g : ℕ → R1Quot p := fun k => if h : a ∣ f k then Classical.choose h else 0
    refine ⟨(g : R1Ultra p), Filter.Germ.coe_eq.mpr (hev.mono fun k hk => ?_)⟩
    change f k = a * g k
    dsimp only [g]; rw [dite_eq_left hk]
    exact Classical.choose_spec hk

/-- **The standard-valuation prime ideal** $P_{\mathrm{std}} := \{x \in R_1^\mathcal{U} : \exists n,\, t^{1/p^{n+1}} \mid x\}$. -/
def PStdUltra (p : ℕ) [Fact p.Prime] : Ideal (R1Ultra p) where
  carrier := {x | ∃ n : ℕ, diagUltra p (monomR1 p ((1 : ℚ) / (p : ℚ) ^ (n + 1))
    (by positivity) (isZInvP_inv_pow' p (n + 1))) ∣ x}
  zero_mem' := ⟨0, dvd_zero _⟩
  add_mem' := fun {x y} ⟨n₁, hx⟩ ⟨n₂, hy⟩ => by
    let N := max n₁ n₂
    have hdiv (m : ℕ) (hm : m ≤ N) :
        diagUltra p (monomR1 p ((1 : ℚ) / (p : ℚ) ^ (N + 1)) (by positivity) (isZInvP_inv_pow' p (N + 1))) ∣
        diagUltra p (monomR1 p ((1 : ℚ) / (p : ℚ) ^ (m + 1)) (by positivity) (isZInvP_inv_pow' p (m + 1))) := by
      apply map_dvd (diagUltra p)
      rw [monom_inv_pow_dvd_iff]
      intro q hq1 hqlt
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hle : (1 : ℚ) / (p : ℚ) ^ (N + 1) ≤ (1 : ℚ) / (p : ℚ) ^ (m + 1) :=
        one_div_le_one_div_of_le (pow_pos hp_pos _)
          (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega))
      unfold monomR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]
    exact ⟨N, dvd_add (dvd_trans (hdiv n₁ (le_max_left _ _)) hx)
      (dvd_trans (hdiv n₂ (le_max_right _ _)) hy)⟩
  smul_mem' := fun c {x} ⟨n, hx⟩ => ⟨n, dvd_mul_of_dvd_right hx c⟩

/-- **TARGET 1C — THEOREM 3.5(a) (`PStdUltra p` is a Prime Ideal of `R1Ultra p`, All Primes $p \ge 2$):**
$P_{\mathrm{std}} = \{x : \exists n,\, t^{1/p^{n+1}} \mid x\}$ is a genuine prime ideal of $R_1^\mathcal{U}$
(its quotient $R_1^\mathcal{U} / P_{\mathrm{std}} = \mathcal{O}_{k_{v_0}}$ is the valuation ring of the
coarsened residue field at the standard convex subgroup!). -/
theorem PStdUltra_isPrime (p : ℕ) [Fact p.Prime] : (PStdUltra p).IsPrime := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  rw [Ideal.isPrime_iff]
  constructor
  · intro htop
    have h1 : (1 : R1Ultra p) ∈ PStdUltra p := htop ▸ Submodule.mem_top
    obtain ⟨n, hdvd⟩ := h1
    have hev := (diagUltra_dvd_iff p _ (fun _ => (1 : R1Quot p))).mp hdvd
    obtain ⟨_, h0⟩ := hev.exists
    rw [monom_inv_pow_dvd_iff] at h0
    have hc := h0 0 one_pos (div_pos one_pos (pow_pos hp_pos (n + 1)))
    change r1Coeff p 0 one_pos (mkR1 p 1 (inR1_one p)) = 0 at hc
    rw [r1Coeff_mkR1] at hc
    simp at hc
  · intro x y hxy
    induction x using Filter.Germ.inductionOn with
    | h fx =>
      induction y using Filter.Germ.inductionOn with
      | h fy =>
        obtain ⟨n, hdvd⟩ := hxy
        have hev : ∀ᶠ k in (omegaUltra : Filter ℕ),
            R1ValGe p ((1 : ℚ) / (p : ℚ) ^ (n + 1)) (fx k * fy k) :=
          ((diagUltra_dvd_iff p _ (fun k => fx k * fy k)).mp hdvd).mono
            (fun k hk => (monom_inv_pow_dvd_iff p n _).mp hk)
        -- For each `k`, `v(fx k * fy k) ≥ 1/p^(n+1)` implies `v(fx k) ≥ 1/p^(n+2)` OR `v(fy k) ≥ 1/p^(n+2)`!
        have hor : ∀ᶠ k in (omegaUltra : Filter ℕ),
            R1ValGe p ((1 : ℚ) / (p : ℚ) ^ (n + 2)) (fx k) ∨
            R1ValGe p ((1 : ℚ) / (p : ℚ) ^ (n + 2)) (fy k) := by
          refine hev.mono fun k hk => ?_
          by_contra hboth; push Not at hboth
          have hfx_ne : fx k ≠ 0 := fun h0 => hboth.1 (h0 ▸ r1ValGe_zero p _)
          have hfy_ne : fy k ≠ 0 := fun h0 => hboth.2 (h0 ▸ r1ValGe_zero p _)
          obtain ⟨a, ha1, _, _, ha_lead⟩ := exists_leadingVal_of_ne_zero p hfx_ne
          obtain ⟨b, hb1, _, _, hb_lead⟩ := exists_leadingVal_of_ne_zero p hfy_ne
          have ha_lt : a < (1 : ℚ) / (p : ℚ) ^ (n + 2) := by
            by_contra hge; exact hboth.1 (fun q hq1 hlt => ha_lead.2 q (lt_of_lt_of_le hlt (not_lt.mp hge)))
          have hb_lt : b < (1 : ℚ) / (p : ℚ) ^ (n + 2) := by
            by_contra hge; exact hboth.2 (fun q hq1 hlt => hb_lead.2 q (lt_of_lt_of_le hlt (not_lt.mp hge)))
          have hab_lt : a + b < (1 : ℚ) / (p : ℚ) ^ (n + 1) := by
            have h2p : (2 : ℚ) / (p : ℚ) ^ (n + 2) ≤ (1 : ℚ) / (p : ℚ) ^ (n + 1) := by
              rw [pow_succ (p : ℚ) (n + 1), div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [pow_pos hp_pos (n + 1)]
            have hsum2 : (1 : ℚ) / (p : ℚ) ^ (n + 2) + (1 : ℚ) / (p : ℚ) ^ (n + 2) =
                (2 : ℚ) / (p : ℚ) ^ (n + 2) := by ring
            linarith
          have hab_lt1 : a + b < 1 := lt_trans hab_lt
            (by rw [div_lt_one (pow_pos hp_pos _)]; exact one_lt_pow₀ (by linarith) (Nat.succ_ne_zero _))
          -- Compute `(fx k * fy k).coeff (a + b) = (fx k).coeff a * (fy k).coeff b ≠ 0`!
          obtain ⟨gx, hgx⟩ : ∃ gx : R1Subring p, Quotient.mk'' gx = fx k := Quotient.exists_rep (fx k)
          obtain ⟨gy, hgy⟩ : ∃ gy : R1Subring p, Quotient.mk'' gy = fy k := Quotient.exists_rep (fy k)
          have hgx_in : InR1 p gx.1 := gx.2
          have hgy_in : InR1 p gy.1 := gy.2
          have hfx_eq : fx k = mkR1 p gx.1 hgx_in := hgx.symm
          have hfy_eq : fy k = mkR1 p gy.1 hgy_in := hgy.symm
          have hgx_ne : gx.1.coeff a ≠ 0 := by have h := ha_lead.1; rwa [hfx_eq, r1Coeff_mkR1] at h
          have hgy_ne : gy.1.coeff b ≠ 0 := by have h := hb_lead.1; rwa [hfy_eq, r1Coeff_mkR1] at h
          have hgx_min : ∀ q < a, gx.1.coeff q = 0 := fun q hq => by
            have h := ha_lead.2 q hq; rwa [hfx_eq, r1Coeff_mkR1] at h
          have hgy_min : ∀ q < b, gy.1.coeff q = 0 := fun q hq => by
            have h := hb_lead.2 q hq; rwa [hfy_eq, r1Coeff_mkR1] at h
          have hzero := hk (a + b) hab_lt1 hab_lt
          rw [hfx_eq, hfy_eq, ← mkR1_mul, r1Coeff_mkR1, HahnSeries.coeff_mul] at hzero
          have hmem : (a, b) ∈ Finset.antidiagonal gx.1.isPWO_support gy.1.isPWO_support (a + b) := by
            rw [Finset.mem_antidiagonal]; exact ⟨mem_supp.mpr hgx_ne, mem_supp.mpr hgy_ne, rfl⟩
          rw [Finset.sum_eq_single (a, b)] at hzero
          · exact mul_ne_zero hgx_ne hgy_ne hzero
          · intro t ht hne; rw [Finset.mem_antidiagonal] at ht
            by_cases h1 : t.1 < a
            · rw [hgx_min t.1 h1, zero_mul]
            · by_cases h2 : t.2 < b
              · rw [hgy_min t.2 h2, mul_zero]
              · exfalso; apply hne; ext <;> linarith [ht.2.2]
          · intro hnot; exact absurd hmem hnot
        rcases Ultrafilter.eventually_or.mp hor with hx_ev | hy_ev
        · left; exact ⟨n + 1, (diagUltra_dvd_iff p _ fx).mpr
            (hx_ev.mono fun k hk => (monom_inv_pow_dvd_iff p (n + 1) _).mpr hk)⟩
        · right; exact ⟨n + 1, (diagUltra_dvd_iff p _ fy).mpr
            (hy_ev.mono fun k hk => (monom_inv_pow_dvd_iff p (n + 1) _).mpr hk)⟩

/-- **The infinitesimal top-end ideal** $I_{\mathrm{inf}} := \{x \in R_1^\mathcal{U} : \forall n,\, t^{1 - 1/p^{n+1}} \mid x\}$. -/
def IInfUltra (p : ℕ) [Fact p.Prime] : Ideal (R1Ultra p) where
  carrier := {x | ∀ n : ℕ, diagUltra p (topEndR1 p (n + 1)) ∣ x}
  zero_mem' := fun _ => dvd_zero _
  add_mem' := fun hx hy n => dvd_add (hx n) (hy n)
  smul_mem' := fun c {_} hx n => dvd_mul_of_dvd_right (hx n) c

/-- **TARGET 1C — THEOREM 3.5(b) (`IInfUltra p` is Nontrivial, Square-Zero, and Exact Annihilator of `PStdUltra p`):**
1. $I_{\mathrm{inf}}^2 = 0$;
2. $I_{\mathrm{inf}} \neq 0$ (witnessed by $\eta^* = (t^{1 - 1/p^{n+1}})_\mathcal{U} \in I_{\mathrm{inf}} \setminus \{0\}$);
3. $I_{\mathrm{inf}} = \mathrm{Ann}_{R_1^\mathcal{U}}(P_{\mathrm{std}})$! -/
theorem IInfUltra_sq_zero (p : ℕ) [Fact p.Prime] {x y : R1Ultra p}
    (hx : x ∈ IInfUltra p) (hy : y ∈ IInfUltra p) : x * y = 0 := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  obtain ⟨a, ha⟩ := hx 0
  obtain ⟨b, hb⟩ := hy 0
  rw [ha, hb]
  have hsq0 : topEndR1 p 1 * topEndR1 p 1 = 0 := by
    unfold topEndR1; rw [← mkR1_mul, ← mkR1_zero, mkR1_eq_iff, tQ, HahnSeries.single_mul_single, one_mul]
    intro q hq
    rw [HahnSeries.coeff_single, HahnSeries.coeff_zero]; apply ite_eq_right
    have h1p : (1 : ℚ) / (p : ℚ) ^ 1 ≤ 1 / 2 := by
      rw [pow_one]; exact one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have h0 : diagUltra p (topEndR1 p 1) * diagUltra p (topEndR1 p 1) = 0 := by
    rw [← map_mul, hsq0, map_zero]
  calc diagUltra p (topEndR1 p 1) * a * (diagUltra p (topEndR1 p 1) * b)
      = (diagUltra p (topEndR1 p 1) * diagUltra p (topEndR1 p 1)) * (a * b) := by ring
    _ = 0 := by rw [h0, zero_mul]

theorem IInfUltra_nontrivial (p : ℕ) [Fact p.Prime] :
    ∃ η : R1Ultra p, η ∈ IInfUltra p ∧ η ≠ 0 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  let η : R1Ultra p := (fun k : ℕ => topEndR1 p (k + 1) : R1Ultra p)
  refine ⟨η, fun n => ?_, ?_⟩
  · rw [diagUltra_dvd_iff]
    refine (eventually_ge_omegaUltra n).mono fun k hk => ?_
    rw [topEnd_dvd_iff]
    intro q hq1 hqlt
    have hle : (1 : ℚ) / (p : ℚ) ^ (k + 1) ≤ (1 : ℚ) / (p : ℚ) ^ (n + 1) :=
      one_div_le_one_div_of_le (pow_pos hp_pos _) (pow_le_pow_right₀ hp1 (by omega))
    unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]
  · intro h0
    have hev : ∀ᶠ k in (omegaUltra : Filter ℕ), topEndR1 p (k + 1) = 0 := Filter.Germ.coe_eq.mp h0
    obtain ⟨k, hk⟩ := hev.exists
    have hlt1 : 1 - (1 : ℚ) / (p : ℚ) ^ (k + 1) < 1 := by linarith [div_pos one_pos (pow_pos hp_pos (k + 1))]
    have hc := congrArg (r1Coeff p (1 - 1 / (p : ℚ) ^ (k + 1)) hlt1) hk
    rw [r1Coeff_zero] at hc; unfold topEndR1 at hc
    rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same] at hc
    exact one_ne_zero hc

theorem IInfUltra_eq_ann_PStdUltra (p : ℕ) [Fact p.Prime] (x : R1Ultra p) :
    x ∈ IInfUltra p ↔ ∀ y ∈ PStdUltra p, x * y = 0 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  constructor
  · intro hx y ⟨n, b, hb⟩
    obtain ⟨a, ha⟩ := hx n
    have hkill : topEndR1 p (n + 1) *
        monomR1 p ((1 : ℚ) / (p : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow' p (n + 1)) = 0 := by
      unfold topEndR1 monomR1; rw [← mkR1_mul, ← mkR1_zero, mkR1_eq_iff, tQ, tQ,
        HahnSeries.single_mul_single, one_mul]
      intro q hq
      rw [HahnSeries.coeff_single, HahnSeries.coeff_zero]; apply ite_eq_right; linarith
    have h0 : diagUltra p (topEndR1 p (n + 1)) *
        diagUltra p (monomR1 p ((1 : ℚ) / (p : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow' p (n + 1))) = 0 := by
      rw [← map_mul, hkill, map_zero]
    rw [ha, hb]
    calc diagUltra p (topEndR1 p (n + 1)) * a * (diagUltra p (monomR1 p _ _ _) * b)
        = (diagUltra p (topEndR1 p (n + 1)) * diagUltra p (monomR1 p _ _ _)) * (a * b) := by ring
      _ = 0 := by rw [h0, zero_mul]
  · intro hann n
    induction x using Filter.Germ.inductionOn with
    | h fx =>
      have hmemP : diagUltra p (monomR1 p ((1 : ℚ) / (p : ℚ) ^ (n + 1))
          (by positivity) (isZInvP_inv_pow' p (n + 1))) ∈ PStdUltra p := ⟨n, dvd_rfl⟩
      have hmul0 := hann _ hmemP
      have hev : ∀ᶠ k in (omegaUltra : Filter ℕ),
          fx k * monomR1 p ((1 : ℚ) / (p : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow' p (n + 1)) = 0 :=
        Filter.Germ.coe_eq.mp hmul0
      rw [diagUltra_dvd_iff]
      refine hev.mono fun k hk => ?_
      rw [topEnd_dvd_iff]
      intro q hq1 hqlt
      have hqp_lt1 : q + (1 : ℚ) / (p : ℚ) ^ (n + 1) < 1 := by linarith
      have hc := congrArg (r1Coeff p (q + (1 : ℚ) / (p : ℚ) ^ (n + 1)) hqp_lt1) hk
      rw [r1Coeff_zero] at hc
      induction hfk : fx k using Quotient.inductionOn' with
      | h g =>
        have hg_in : InR1 p g.1 := g.2
        have hmk : Quotient.mk'' g = mkR1 p g.1 hg_in := rfl
        rw [hfk, hmk] at hc
        rw [hmk, r1Coeff_mkR1]
        unfold monomR1 at hc
        rw [← mkR1_mul, r1Coeff_mkR1, mul_comm, tQ, HahnSeries.coeff_single_mul,
          one_mul, add_sub_cancel_right] at hc
        exact hc

/-- Critical Artin–Schreier image $H^* = \mathrm{im}(\mathcal{A}_{\beta^*})$ in `R1Ultra p`. -/
def InHUltra (p : ℕ) [Fact p.Prime] (y : R1Ultra p) : Prop :=
  ∃ z : R1Ultra p, z ^ p - betaUltra p * z = y

/-- $H^*$ as an additive subgroup of `R1Ultra p`. -/
def HSubgroupUltra (p : ℕ) [Fact p.Prime] : AddSubgroup (R1Ultra p) where
  carrier := {y | InHUltra p y}
  zero_mem' := ⟨0, by
    rw [zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, sub_self]⟩
  add_mem' := fun {a b} ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ => by
    refine ⟨z₁ + z₂, ?_⟩
    have hpow : (z₁ + z₂) ^ p = z₁ ^ p + z₂ ^ p := by
      induction z₁ using Filter.Germ.inductionOn with
      | h f₁ =>
        induction z₂ using Filter.Germ.inductionOn with
        | h f₂ =>
          have _ : CharP (R1Quot p) p := R1Quot_charP p
          exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun k => add_pow_char (f₁ k) (f₂ k) p)
    rw [hpow, mul_add, ← hz₁, ← hz₂]; ring
  neg_mem' := fun {a} ⟨z, hz⟩ => by
    refine ⟨-z, ?_⟩
    have hneg : (-z) ^ p = -(z ^ p) := by
      induction z using Filter.Germ.inductionOn with
      | h f =>
        have _ : CharP (R1Quot p) p := R1Quot_charP p
        exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun k => by
          have h := add_pow_char (f k) (-(f k)) p
          rw [add_neg_cancel, zero_pow (Fact.out : p.Prime).ne_zero] at h
          exact eq_neg_of_add_eq_zero_right h.symm)
    rw [hneg, mul_neg, ← hz]; ring

/-- Helper: `InHUltra p (f : R1Ultra p)` iff `∀ᶠ k, InH p (f k)` (Łoś's theorem for $H$). -/
private theorem inHUltra_iff_eventually (p : ℕ) [Fact p.Prime] (f : ℕ → R1Quot p) :
    InHUltra p (f : R1Ultra p) ↔ ∀ᶠ k in (omegaUltra : Filter ℕ), InH p (f k) := by
  constructor
  · rintro ⟨z, hz⟩
    induction z using Filter.Germ.inductionOn with
    | h gz =>
      have hev : ∀ᶠ k in (omegaUltra : Filter ℕ), gz k ^ p - betaR1 p * gz k = f k :=
        Filter.Germ.coe_eq.mp hz
      exact hev.mono fun k hk => ⟨gz k, hk⟩
  · intro hev
    classical
    let gz : ℕ → R1Quot p := fun k => if h : InH p (f k) then Classical.choose h else 0
    refine ⟨(gz : R1Ultra p), Filter.Germ.coe_eq.mpr (hev.mono fun k hk => ?_)⟩
    change gz k ^ p - betaR1 p * gz k = f k
    dsimp only [gz]; rw [dite_eq_left hk]
    exact Classical.choose_spec hk

theorem one_not_inHUltra (p : ℕ) [Fact p.Prime] : ¬ InHUltra p 1 := by
  intro h
  have hev := (inHUltra_iff_eventually p (fun _ => (1 : R1Quot p))).mp h
  obtain ⟨_, h1⟩ := hev.exists
  exact (asExtEmbed_kills_crit_AS p).1 h1

/-- **TARGET 1C — THEOREM 3.6(a) (Exact Nonstandard Density $H^* + I_{\mathrm{inf}} = R_1^\mathcal{U}$):**
EVERY element $f \in R_1^\mathcal{U}$ decomposes as $f = (z^p - \beta^* z) + m$ with $m \in I_{\mathrm{inf}}$! -/
theorem R1Ultra_H_add_IInf_eq_univ (p : ℕ) [Fact p.Prime] (f : R1Ultra p) :
    ∃ z m : R1Ultra p, m ∈ IInfUltra p ∧ (z ^ p - betaUltra p * z) + m = f := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  induction f using Filter.Germ.inductionOn with
  | h ff =>
    classical
    -- For each `k : ℕ`, apply `R1_asOp_crit_dense` to `ff k` at tolerance `ε_k = 1 / p^(k+1)`!
    have hex : ∀ k : ℕ, ∃ z w : R1Quot p,
        R1ValGe p (1 - (1 : ℚ) / (p : ℚ) ^ (k + 1)) w ∧ (z ^ p - betaR1 p * z) + w = ff k := by
      intro k
      obtain ⟨fk, hfk⟩ : ∃ fk : R1Subring p, Quotient.mk'' fk = ff k := Quotient.exists_rep (ff k)
      have hfk_in : InR1 p fk.1 := fk.2
      have hfk_eq : ff k = mkR1 p fk.1 hfk_in := hfk.symm
      obtain ⟨zH, wH, hzH_in, hwH_in, hwH_supp, hsol⟩ :=
        R1_asOp_crit_dense p hfk_in (div_pos one_pos (pow_pos hp_pos (k + 1)))
      refine ⟨mkR1 p zH hzH_in, mkR1 p (-wH) (inR1_neg hwH_in), ?_, ?_⟩
      · intro q hq1 hqlt
        rw [r1Coeff_mkR1, HahnSeries.coeff_neg]
        by_contra hne
        have hmem : q ∈ wH.support := mem_supp.mpr (fun h0 => hne (by rw [h0, neg_zero]))
        linarith [(hwH_supp q hmem).1]
      · rw [hfk_eq, ← mkR1_pow]
        unfold betaR1; rw [← mkR1_mul, sub_eq_add_neg, mkR1_neg', ← mkR1_add, ← mkR1_add, mkR1_eq_iff]
        intro q hq
        have hs := hsol q hq
        unfold asOp at hs
        have h1 : (zH ^ p + -(tQ p (1 - 1 / (p : ℚ)) * zH) + -wH).coeff q =
            (zH ^ p - tQ p (1 - 1 / (p : ℚ)) * zH).coeff q - wH.coeff q := by
          rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_neg,
            HahnSeries.coeff_neg, HahnSeries.coeff_sub]; ring
        rw [h1, hs, HahnSeries.coeff_add]; ring
    let gz : ℕ → R1Quot p := fun k => Classical.choose (hex k)
    let gm : ℕ → R1Quot p := fun k => Classical.choose (Classical.choose_spec (hex k))
    have hspec : ∀ k : ℕ, R1ValGe p (1 - (1 : ℚ) / (p : ℚ) ^ (k + 1)) (gm k) ∧
        (gz k ^ p - betaR1 p * gz k) + gm k = ff k :=
      fun k => Classical.choose_spec (Classical.choose_spec (hex k))
    refine ⟨(gz : R1Ultra p), (gm : R1Ultra p), ?_,
      Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun k => (hspec k).2)⟩
    intro n
    rw [diagUltra_dvd_iff]
    refine (eventually_ge_omegaUltra n).mono fun k hk => ?_
    rw [topEnd_dvd_iff]
    have hle : (1 : ℚ) / (p : ℚ) ^ (k + 1) ≤ (1 : ℚ) / (p : ℚ) ^ (n + 1) :=
      one_div_le_one_div_of_le (pow_pos hp_pos _) (pow_le_pow_right₀ hp1 (by omega))
    exact r1ValGe_mono p (by linarith) (hspec k).1

/-- **TARGET 1C — THEOREM 3.6(b) (Wild Collapse of $\Theta'_{\mathrm{AS}}$ in $R_1^\mathcal{U} / I_{\mathrm{inf}}$):**
Every critical Artin–Schreier equation $z^p - \bar{\beta} z = \bar{f}$ IS solvable in $R_1^\mathcal{U} / I_{\mathrm{inf}}$! -/
theorem R1Ultra_quot_IInf_AS_surj (p : ℕ) [Fact p.Prime] (y : R1Ultra p ⧸ IInfUltra p) :
    ∃ z : R1Ultra p ⧸ IInfUltra p,
      z ^ p - Ideal.Quotient.mk (IInfUltra p) (betaUltra p) * z = y := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨z, m, hm, heq⟩ := R1Ultra_H_add_IInf_eq_univ p f
  refine ⟨Ideal.Quotient.mk (IInfUltra p) z, ?_⟩
  rw [← map_pow, ← map_mul, ← map_sub, Ideal.Quotient.eq]
  have hsub : (z ^ p - betaUltra p * z) - f = -m := by linear_combination heq
  rw [hsub]; exact (IInfUltra p).neg_mem hm

/-- **TARGET 1C — THEOREM 3.6(c) (Wild Collapse of $\Theta_{\mathrm{Moore}_4}$ in $R_1^\mathcal{U} / I_{\mathrm{inf}}$ at $p = 2$):**
At $p = 2$, the hyperfinite Moore-4 shift $(w_{n+1})_\mathcal{U}$ solves
$w^4 + \overline{t^{1/2}} w^2 + \overline{t^{3/4}} w = 1$ in $R_1^\mathcal{U} / I_{\mathrm{inf}}$! -/
theorem R1Ultra_quot_IInf_Moore4_kill :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    let α : R1Ultra 2 := diagUltra 2 (monomR1 2 ((1 : ℚ) / 4) (by norm_num) isZInvP_one_div_4)
    ∃ w : R1Ultra 2 ⧸ IInfUltra 2,
      w ^ 4 + (Ideal.Quotient.mk (IInfUltra 2) α) ^ 2 * w ^ 2 +
        (Ideal.Quotient.mk (IInfUltra 2) α) ^ 3 * w = 1 := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  dsimp only
  let α1 : R1Quot 2 := monomR1 2 ((1 : ℚ) / 4) (by norm_num) isZInvP_one_div_4
  let step : ℕ → R1Quot 2 := fun k =>
    monomR1 2 ((1 : ℚ) / 4 - (1 : ℚ) / (2 : ℚ) ^ (k + 2)) (m4Step_nonneg k) (isZInvP_m4Step k)
  let fw : ℕ → R1Quot 2 := fun n => ∑ j ∈ Finset.range (n + 1), (step (3 * j) + step (3 * j + 1))
  let wU : R1Ultra 2 := (fw : R1Ultra 2)
  refine ⟨Ideal.Quotient.mk (IInfUltra 2) wU, ?_⟩
  change Ideal.Quotient.mk (IInfUltra 2) (wU ^ 4 + diagUltra 2 α1 ^ 2 * wU ^ 2 + diagUltra 2 α1 ^ 3 * wU) =
    Ideal.Quotient.mk (IInfUltra 2) 1
  rw [Ideal.Quotient.eq]
  have heq_rem : wU ^ 4 + diagUltra 2 α1 ^ 2 * wU ^ 2 + diagUltra 2 α1 ^ 3 * wU - 1 =
      (fun n : ℕ => topEndR1 2 (3 * (n + 1)) : R1Ultra 2) := by
    refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun n => ?_)
    have hshift := R1_moore4_finite_shift (n + 1)
    change fw n ^ 4 + α1 ^ 2 * fw n ^ 2 + α1 ^ 3 * fw n - 1 = topEndR1 2 (3 * (n + 1))
    linear_combination hshift
  rw [heq_rem]
  intro m
  rw [diagUltra_dvd_iff]
  refine (eventually_ge_omegaUltra m).mono fun n hn => ?_
  rw [topEnd_dvd_iff]
  intro q hq1 hqlt
  have hle : (1 : ℚ) / (2 : ℚ) ^ (3 * (n + 1)) ≤ (1 : ℚ) / (2 : ℚ) ^ (m + 1) :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega))
  unfold topEndR1; rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]

/-- **TARGET 1C — THEOREM 3.6(d) (Exact Wild-Quotient Concentration in $I_{\mathrm{inf}}$):**
100% of the critical Artin–Schreier cokernel $R_1^\mathcal{U} / H^*$ concentrates canonically inside
the infinitesimal ideal $I_{\mathrm{inf}}$:
$$I_{\mathrm{inf}} / (I_{\mathrm{inf}} \cap H^*) \;\simeq_+\; R_1^\mathcal{U} / H^*!$$ -/
noncomputable def R1Ultra_IInf_mod_H_iso (p : ℕ) [Fact p.Prime] :
    ((IInfUltra p).toAddSubgroup ⧸
      (HSubgroupUltra p).comap (IInfUltra p).toAddSubgroup.subtype) ≃+
    (R1Ultra p ⧸ HSubgroupUltra p) := by
  let φ : (IInfUltra p).toAddSubgroup →+ (R1Ultra p ⧸ HSubgroupUltra p) :=
    (QuotientAddGroup.mk' (HSubgroupUltra p)).comp (IInfUltra p).toAddSubgroup.subtype
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective (HSubgroupUltra p) q
    obtain ⟨z, m, hm, heq⟩ := R1Ultra_H_add_IInf_eq_univ p f
    refine ⟨⟨m, hm⟩, ?_⟩
    change (m : R1Ultra p ⧸ HSubgroupUltra p) = (f : R1Ultra p ⧸ HSubgroupUltra p)
    rw [QuotientAddGroup.eq]
    have hsub : -m + f = z ^ p - betaUltra p * z := by linear_combination -heq
    exact ⟨z, hsub.symm⟩
  have hker : φ.ker = (HSubgroupUltra p).comap (IInfUltra p).toAddSubgroup.subtype := by
    ext ⟨m, hm⟩
    simp only [φ, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    rfl
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

/-- **TARGET 1C — THEOREM 3.7 (Exact Nonstandard $k$-Fold Sharp Density Duality in $R_1^\mathcal{U}$):**
For EVERY prime $p \ge 2$, EVERY $k : \mathbb{N}$, and EVERY tuple $x : \mathrm{Fin}\,k \to R_1^\mathcal{U}$:
$$(H_{x_0}^* \cap \dots \cap H_{x_{k-1}}^*) + I_{\mathrm{inf}} = R_1^\mathcal{U}$$
if and only if EVERY $\mathbb{F}_p$-linear combination $\sum c_i x_i$ lying in $P_{\mathrm{std}}$
is already $0$ in $R_1^\mathcal{U}$! (For $\mathbb{F}_p$-linearly independent $x_i$, this says
precisely that the images $\overline{x}_0, \dots, \overline{x}_{k-1} \in R_1^\mathcal{U} / P_{\mathrm{std}}$
are $\mathbb{F}_p$-linearly independent!) -/
theorem R1Ultra_kfold_inter_add_IInf_iff (p : ℕ) [Fact p.Prime] {k : ℕ}
    (x : Fin k → R1Ultra p) :
    (∀ f : R1Ultra p, ∃ w m : R1Ultra p,
      (∀ i : Fin k, InHUltra p (x i * w)) ∧ m ∈ IInfUltra p ∧ w + m = f) ↔
    (∀ c : Fin k → ZMod p,
      (∑ i : Fin k, diagUltra p (mkScalar p (c i)) * x i) ∈ PStdUltra p →
      (∑ i : Fin k, diagUltra p (mkScalar p (c i)) * x i) = 0) := by
  classical
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  -- Choose coordinatewise representatives `fx i : ℕ → R1Quot p` for each `x i`:
  have hrep : ∀ i : Fin k, ∃ g : ℕ → R1Quot p, (g : R1Ultra p) = x i := fun i =>
    Quotient.exists_rep (x i)
  let fx : Fin k → ℕ → R1Quot p := fun i => Classical.choose (hrep i)
  have hfx : ∀ i : Fin k, (fx i : R1Ultra p) = x i := fun i => Classical.choose_spec (hrep i)
  have hsum_germ : ∀ c : Fin k → ZMod p,
      (∑ i : Fin k, diagUltra p (mkScalar p (c i)) * x i) =
      ((fun n : ℕ => ∑ i : Fin k, mkScalar p (c i) * fx i n) : R1Ultra p) := by
    intro c
    have hS : ∀ (S : Finset (Fin k)),
        (∑ i ∈ S, diagUltra p (mkScalar p (c i)) * x i) =
        ((fun n : ℕ => ∑ i ∈ S, mkScalar p (c i) * fx i n) : R1Ultra p) := by
      intro S; induction S using Finset.induction_on with
      | empty => simp; rfl
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, ih, ← hfx a]
        refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun n => ?_)
        change mkScalar p (c a) * fx a n + ∑ i ∈ S, mkScalar p (c i) * fx i n =
          ∑ i ∈ insert a S, mkScalar p (c i) * fx i n
        rw [Finset.sum_insert ha]
    exact hS Finset.univ
  constructor
  · -- Forward direction: if `y = ∑ c_i x_i ∈ PStdUltra p` and `y ≠ 0`, use `R1_kfold_density_sharp`!
    intro hdense c hyP
    by_contra hy_ne
    obtain ⟨N, hdvdN⟩ := hyP
    let yseq : ℕ → R1Quot p := fun n => ∑ i : Fin k, mkScalar p (c i) * fx i n
    have hy_eq : (∑ i : Fin k, diagUltra p (mkScalar p (c i)) * x i) = (yseq : R1Ultra p) :=
      hsum_germ c
    rw [hy_eq] at hdvdN hy_ne
    have hval_ev : ∀ᶠ n in (omegaUltra : Filter ℕ),
        R1ValGe p ((1 : ℚ) / (p : ℚ) ^ (N + 1)) (yseq n) :=
      ((diagUltra_dvd_iff p _ yseq).mp hdvdN).mono fun n hn => (monom_inv_pow_dvd_iff p N _).mp hn
    have hne_ev : ∀ᶠ n in (omegaUltra : Filter ℕ), yseq n ≠ 0 := by
      rw [Ultrafilter.eventually_not]
      intro h0; exact hy_ne (Filter.Germ.coe_eq.mpr h0)
    -- At every `n` in `hval_ev ∩ hne_ev`, `yseq n` has leading valuation `V_n ≥ 1/p^(N+1)`, so `1 - V_n ≤ 1 - 1/p^(N+1)`!
    let r₀ : ℚ := 1 - (1 : ℚ) / (p : ℚ) ^ (N + 1)
    have hex_bad : ∀ n : ℕ, R1ValGe p ((1 : ℚ) / (p : ℚ) ^ (N + 1)) (yseq n) ∧ yseq n ≠ 0 →
        ∃ f : R1Quot p, ¬ ∃ w m : R1Quot p,
          (∀ i : Fin k, InHx p (fx i n) w) ∧ R1ValGt p r₀ m ∧ w + m = f := by
      rintro n ⟨hge, hne⟩
      obtain ⟨V, hV1, _, _, hVlead⟩ := exists_leadingVal_of_ne_zero p hne
      have hV_ge : (1 : ℚ) / (p : ℚ) ^ (N + 1) ≤ V := by
        by_contra hlt; exact hVlead.1 (hge V hV1 (not_le.mp hlt))
      exact R1_kfold_density_sharp p (fun i => fx i n) c hV1 hVlead (by dsimp only [r₀]; linarith)
    let fbad : ℕ → R1Quot p := fun n =>
      if h : R1ValGe p ((1 : ℚ) / (p : ℚ) ^ (N + 1)) (yseq n) ∧ yseq n ≠ 0 then
        Classical.choose (hex_bad n h)
      else 0
    obtain ⟨wU, mU, hwU, hmU, hwm⟩ := hdense (fbad : R1Ultra p)
    induction wU using Filter.Germ.inductionOn with
    | h fw =>
      induction mU using Filter.Germ.inductionOn with
      | h fm =>
        -- `mU ∈ IInfUltra p` implies `topEndR1 p (N + 2) ∣ fm n` a.e., hence `R1ValGt p r₀ (fm n)` a.e.!
        have hm_ev : ∀ᶠ n in (omegaUltra : Filter ℕ), R1ValGt p r₀ (fm n) := by
          have hd := (diagUltra_dvd_iff p _ fm).mp (hmU (N + 1))
          refine hd.mono fun n hn q hq1 hqr => ?_
          have hge := (topEnd_dvd_iff p (N + 1) _).mp hn
          have hlt_step : r₀ < 1 - (1 : ℚ) / (p : ℚ) ^ (N + 2) := by
            dsimp only [r₀]
            have hlt : (1 : ℚ) / (p : ℚ) ^ (N + 2) < (1 : ℚ) / (p : ℚ) ^ (N + 1) := by
              rw [div_lt_div_iff₀ (pow_pos hp_pos _) (pow_pos hp_pos _), one_mul, one_mul]
              exact pow_lt_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by omega)
            linarith
          exact hge q hq1 (lt_of_le_of_lt hqr hlt_step)
        have hw_all_ev : ∀ᶠ n in (omegaUltra : Filter ℕ), ∀ i : Fin k, InHx p (fx i n) (fw n) := by
          rw [Filter.eventually_all]
          intro i
          have hi := hwU i
          rw [← hfx i] at hi
          exact (inHUltra_iff_eventually p (fun n => fx i n * fw n)).mp hi
        have hsum_ev : ∀ᶠ n in (omegaUltra : Filter ℕ), fw n + fm n = fbad n :=
          Filter.Germ.coe_eq.mp hwm
        have hcomb := (((hval_ev.and hne_ev).and hm_ev).and hw_all_ev).and hsum_ev
        obtain ⟨n, ⟨⟨⟨hge, hne⟩, hmn⟩, hwn⟩, hsn⟩ := hcomb.exists
        have hspec := Classical.choose_spec (hex_bad n ⟨hge, hne⟩)
        apply hspec
        refine ⟨fw n, fm n, hwn, hmn, ?_⟩
        rw [hsn]; dsimp only [fbad]; rw [dite_eq_left ⟨hge, hne⟩]
  · -- Backward direction: maximal F_p-independent subset `S ⊆ Fin k` + `N(n)` diagonalization + `R1_active_indep_surj`!
    intro hnoP fU
    -- Pick a maximal `ZMod p`-linearly independent subset `S ⊆ Fin k` of `x` in `R1Ultra p`:
    let LinIndepU : Finset (Fin k) → Prop := fun S =>
      ∀ μ : Fin k → ZMod p, (∀ i, i ∉ S → μ i = 0) →
        (∑ i : Fin k, diagUltra p (mkScalar p (μ i)) * x i) = 0 → ∀ i : Fin k, μ i = 0
    let goodSets : Finset (Finset (Fin k)) := Finset.univ.filter LinIndepU
    have hempty_good : (∅ : Finset (Fin k)) ∈ goodSets :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun μ hsupp _ i => hsupp i (Finset.notMem_empty i)⟩
    obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image goodSets Finset.card ⟨∅, hempty_good⟩
    have hS_indep : LinIndepU S := (Finset.mem_filter.mp hS_mem).2
    -- Every `x i` is an exact `ZMod p`-linear combination of `{x l : l ∈ S}` in `R1Ultra p`!
    have hdep : ∀ i : Fin k, ∃ lam : Fin k → ZMod p, (∀ l, l ∉ S → lam l = 0) ∧
        x i = ∑ l : Fin k, diagUltra p (mkScalar p (lam l)) * x l := by
      intro i
      by_cases hiS : i ∈ S
      · refine ⟨fun l => if l = i then 1 else 0, fun l hl => by simp [show l ≠ i from fun h => hl (h ▸ hiS)], ?_⟩
        rw [Finset.sum_eq_single i]
        · simp [mkScalar_one]
        · intro l _ hli; simp [hli, mkScalar_zero]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      · have hnot_good : ¬ LinIndepU (insert i S) := by
          intro hgood
          have hcard := hS_max (insert i S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)
          rw [Finset.card_insert_of_notMem hiS] at hcard; omega
        dsimp only [LinIndepU] at hnot_good; push Not at hnot_good
        obtain ⟨μ, hμ_supp, hμ0, i₀, hμi₀⟩ := hnot_good
        have hμi_ne : μ i ≠ 0 := by
          intro h0
          exact hμi₀ (hS_indep μ (fun l hl => by
            by_cases hli : l = i
            · exact hli ▸ h0
            · exact hμ_supp l (by simp [Finset.mem_insert, hli, hl])) hμ0 i₀)
        let lam : Fin k → ZMod p := fun l => if l = i then 0 else -(μ i)⁻¹ * μ l
        refine ⟨lam, fun l hl => ?_, ?_⟩
        · dsimp only [lam]; split_ifs with hli
          · rfl
          · rw [hμ_supp l (by simp [Finset.mem_insert, hli, hl]), mul_zero]
        · have hneg_sc : ∀ u : ZMod p, diagUltra p (mkScalar p (-u)) = -diagUltra p (mkScalar p u) := fun u => by
            rw [← map_neg]; congr 1
            apply eq_neg_of_add_eq_zero_left; rw [← mkScalar_add, neg_add_cancel, mkScalar_zero]
          have hmul0 := congrArg (diagUltra p (mkScalar p (μ i)⁻¹) * ·) hμ0
          rw [mul_zero, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← mul_assoc, ← map_mul, ← mkScalar_mul, inv_mul_cancel₀ hμi_ne, mkScalar_one,
            map_one, one_mul] at hmul0
          rw [← Finset.add_sum_erase Finset.univ (fun l => diagUltra p (mkScalar p (lam l)) * x l)
            (Finset.mem_univ i)]
          have hlam_i : lam i = 0 := by simp [lam]
          rw [hlam_i, mkScalar_zero, map_zero, zero_mul, zero_add]
          apply eq_of_sub_eq_zero
          have hsum_eq : ∑ l ∈ Finset.univ.erase i, diagUltra p (mkScalar p (lam l)) * x l =
              -(∑ l ∈ Finset.univ.erase i, diagUltra p (mkScalar p (μ i)⁻¹) *
                (diagUltra p (mkScalar p (μ l)) * x l)) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro l hl
            dsimp only [lam]; rw [ite_eq_right (Finset.ne_of_mem_erase hl), neg_mul, hneg_sc,
              mkScalar_mul, map_mul, neg_mul, mul_assoc]
          rw [hsum_eq, sub_neg_eq_add, hmul0]
    -- Enumerate `S` via `eS : Fin S.card ≃ S`:
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let uS : Fin S.card → ℕ → R1Quot p := fun a n => fx (eS a).1 n
    -- For every `M : ℕ`, define the `omegaUltra`-large set `A M` where `uS` is active-indep mod `1/p^(M+1)`:
    let GoodAt : ℕ → ℕ → Prop := fun M n =>
      ∀ μ : Fin S.card → ZMod p,
        R1ValGe p ((1 : ℚ) / (p : ℚ) ^ (M + 1)) (∑ a : Fin S.card, mkScalar p (μ a) * uS a n) →
        ∀ a : Fin S.card, μ a = 0
    have hGood_ev : ∀ M : ℕ, ∀ᶠ n in (omegaUltra : Filter ℕ), GoodAt M n := by
      intro M
      -- Finite intersection over all nonzero `μ : Fin S.card → ZMod p`!
      have hμ_ev : ∀ μ : Fin S.card → ZMod p,
          ∀ᶠ n in (omegaUltra : Filter ℕ),
            R1ValGe p ((1 : ℚ) / (p : ℚ) ^ (M + 1)) (∑ a : Fin S.card, mkScalar p (μ a) * uS a n) →
            ∀ a : Fin S.card, μ a = 0 := by
        intro μ
        by_cases hμ0 : ∀ a : Fin S.card, μ a = 0
        · exact Filter.Eventually.of_forall fun _ _ => hμ0
        · -- `μ` is nonzero, so `∑ μ_a x_{eS a} ≠ 0`, hence `∉ PStdUltra p`, hence `¬ R1ValGe (1/p^(M+1))` a.e.!
          let c : Fin k → ZMod p := fun i => if h : i ∈ S then μ (eS.symm ⟨i, h⟩) else 0
          have hc_supp : ∀ i, i ∉ S → c i = 0 := fun i hi => by simp [c, hi]
          have hc_ne : (∑ i : Fin k, diagUltra p (mkScalar p (c i)) * x i) ≠ 0 := by
            intro h0; apply hμ0; intro a
            have ha := hS_indep c hc_supp h0 (eS a).1
            dsimp only [c] at ha; rw [dite_eq_left (eS a).2, Equiv.symm_apply_apply] at ha; exact ha
          have hc_notP : (∑ i : Fin k, diagUltra p (mkScalar p (c i)) * x i) ∉ PStdUltra p :=
            fun hP => hc_ne (hnoP c hP)
          have hsum_eq : ∀ n : ℕ, (∑ i : Fin k, mkScalar p (c i) * fx i n) =
              ∑ a : Fin S.card, mkScalar p (μ a) * uS a n := fun n => by
            rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [c, hi, mkScalar_zero])]
            rw [← Finset.sum_attach S]
            refine (Fintype.sum_equiv eS (fun a => mkScalar p (μ a) * uS a n)
              (fun b : S => mkScalar p (c b.1) * fx b.1 n) fun a => ?_).symm
            dsimp only [c, uS]; rw [dite_eq_left (eS a).2, Equiv.symm_apply_apply]
          have hnot_dvd : ¬ diagUltra p (monomR1 p ((1 : ℚ) / (p : ℚ) ^ (M + 1)) (by positivity)
              (isZInvP_inv_pow' p (M + 1))) ∣
              ((fun n => ∑ a : Fin S.card, mkScalar p (μ a) * uS a n) : R1Ultra p) := by
            intro hdvd; apply hc_notP; refine ⟨M, ?_⟩
            rw [hsum_germ c]; convert hdvd using 2; exact funext hsum_eq
          rw [diagUltra_dvd_iff] at hnot_dvd
          have hnot_ev := Ultrafilter.eventually_not.mpr hnot_dvd
          refine hnot_ev.mono fun n hn hval => ?_
          exact absurd ((monom_inv_pow_dvd_iff p M _).mpr hval) hn
      exact Filter.eventually_all.mpr hμ_ev
    -- Now diagonalize `N(n) := max({0} ∪ {M ≤ n | GoodAt M n})`!
    induction fU using Filter.Germ.inductionOn with
    | h ff =>
      let Nof : ℕ → ℕ := fun n =>
        ((Finset.range (n + 1)).filter (fun M => GoodAt M n)).sup id
      have hNof_good : ∀ n : ℕ, GoodAt 0 n → GoodAt (Nof n) n := by
        intro n h0
        let T := (Finset.range (n + 1)).filter (fun M => GoodAt M n)
        have h0T : 0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), h0⟩
        have hTne : T.Nonempty := ⟨0, h0T⟩
        have hmax_mem : T.sup id ∈ T := by
          obtain ⟨M, hMT, hMmax⟩ := Finset.exists_max_image T id hTne
          have hsup_eq : T.sup id = M := le_antisymm
            (Finset.sup_le fun x hx => hMmax x hx) (Finset.le_sup (f := id) hMT)
          rwa [hsup_eq]
        exact (Finset.mem_filter.mp hmax_mem).2
      have hNof_ge : ∀ M n : ℕ, M ≤ n → GoodAt M n → M ≤ Nof n := fun M n hMn hGM =>
        Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hGM⟩)
      -- For each `n` with `GoodAt 0 n`, `R1_active_indep_surj` at `r = 1 - 1/p^(Nof n + 1)` gives `m_n`!
      have hsolve : ∀ n : ℕ, GoodAt 0 n →
          ∃ m : R1Quot p, R1ValGt p (1 - (1 : ℚ) / (p : ℚ) ^ (Nof n + 1)) m ∧
            ∀ a : Fin S.card, InH p (uS a n * m - uS a n * ff n) := by
        intro n h0
        have hact : ∀ μ : Fin S.card → ZMod p,
            R1ValGe p (1 - (1 - (1 : ℚ) / (p : ℚ) ^ (Nof n + 1)))
              (∑ a : Fin S.card, mkScalar p (μ a) * uS a n) →
            ∀ a : Fin S.card, μ a = 0 := by
          intro μ hval
          rw [sub_sub_cancel] at hval
          exact hNof_good n h0 μ hval
        exact R1_active_indep_surj p (fun a => uS a n) (1 - (1 : ℚ) / (p : ℚ) ^ (Nof n + 1))
          hact (fun a => uS a n * ff n)
      let fm : ℕ → R1Quot p := fun n => if h : GoodAt 0 n then Classical.choose (hsolve n h) else 0
      let fw : ℕ → R1Quot p := fun n => ff n - fm n
      refine ⟨(fw : R1Ultra p), (fm : R1Ultra p), ?_, ?_, ?_⟩
      · -- Show `∀ i : Fin k, InHUltra p (x i * fw)`!
        have hS_H : ∀ l ∈ S, InHUltra p (x l * (fw : R1Ultra p)) := by
          intro l hl
          rw [← hfx l]
          refine (inHUltra_iff_eventually p (fun n => fx l n * fw n)).mpr ?_
          refine (hGood_ev 0).mono fun n h0 => ?_
          have hspec := (Classical.choose_spec (hsolve n h0)).2 (eS.symm ⟨l, hl⟩)
          have hl_eq : (eS (eS.symm ⟨l, hl⟩)).1 = l :=
            congrArg Subtype.val (Equiv.apply_symm_apply eS ⟨l, hl⟩)
          dsimp only [uS] at hspec; rw [hl_eq] at hspec
          have hfm_eq : fm n = Classical.choose (hsolve n h0) := by dsimp only [fm]; rw [dite_eq_left h0]
          have hrew : fx l n * fw n = -(fx l n * fm n - fx l n * ff n) := by dsimp only [fw]; ring
          rw [hrew, hfm_eq]; exact inH_neg p hspec
        intro i
        obtain ⟨lam, hlam_supp, hlam_eq⟩ := hdep i
        rw [hlam_eq, Finset.sum_mul]
        -- Closure of `HSubgroupUltra p` under `Finset.sum` and `diagUltra (mkScalar _)`!
        have hH_smul : ∀ (c : ZMod p) {u : R1Ultra p}, InHUltra p u →
            InHUltra p (diagUltra p (mkScalar p c) * u) := by
          intro c u hu
          induction u using Filter.Germ.inductionOn with
          | h gu =>
            have hev := (inHUltra_iff_eventually p gu).mp hu
            exact (inHUltra_iff_eventually p (fun n => mkScalar p c * gu n)).mpr
              (hev.mono fun n hn => inH_smul p c hn)
        have hH_sum : ∀ (T : Finset (Fin k)) (g : Fin k → R1Ultra p),
            (∀ l ∈ T, InHUltra p (g l)) → InHUltra p (∑ l ∈ T, g l) := by
          intro T g hg; induction T using Finset.induction_on with
          | empty => exact (HSubgroupUltra p).zero_mem
          | insert a T ha ih =>
            rw [Finset.sum_insert ha]
            exact (HSubgroupUltra p).add_mem (hg a (Finset.mem_insert_self a T))
              (ih fun l hl => hg l (Finset.mem_insert_of_mem hl))
        refine hH_sum Finset.univ _ fun l _ => ?_
        by_cases hlS : l ∈ S
        · rw [mul_assoc]; exact hH_smul (lam l) (hS_H l hlS)
        · rw [hlam_supp l hlS, mkScalar_zero, map_zero, zero_mul, zero_mul]
          exact (HSubgroupUltra p).zero_mem
      · -- Show `fm ∈ IInfUltra p`!
        intro M
        rw [diagUltra_dvd_iff]
        refine (((hGood_ev 0).and (hGood_ev M)).and (eventually_ge_omegaUltra M)).mono ?_
        rintro n ⟨⟨h0, hGM⟩, hMn⟩
        rw [topEnd_dvd_iff]
        have hle_N : M ≤ Nof n := hNof_ge M n hMn hGM
        have hfm_eq : fm n = Classical.choose (hsolve n h0) := by dsimp only [fm]; rw [dite_eq_left h0]
        have hgt := (Classical.choose_spec (hsolve n h0)).1
        rw [hfm_eq]
        intro q hq1 hqlt
        have hle : (1 : ℚ) / (p : ℚ) ^ (Nof n + 1) ≤ (1 : ℚ) / (p : ℚ) ^ (M + 1) :=
          one_div_le_one_div_of_le (pow_pos hp_pos _) (pow_le_pow_right₀ hp1 (by omega))
        exact hgt q hq1 (by linarith)
      · exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun n => by dsimp only [fw]; ring)

/-- **TARGET 1C — THEOREM 3.8 (Exact Back-and-Forth Obstruction: $R_1^\mathcal{U} / P_{\mathrm{std}}$ is WILD / Non-Tame!):**
For EVERY prime $p \ge 2$, the infinitesimal-valuation element
$$\varepsilon^* := (t^{1/p^{n+2}})_\mathcal{U} \in R_1^\mathcal{U}$$
satisfies $\varepsilon^* \notin P_{\mathrm{std}}$ (so $\overline{\varepsilon^*} \neq 0$ in the
coarsened residue domain $R_1^\mathcal{U} / P_{\mathrm{std}}$), YET the subcritical Artin–Schreier
equation
$$z^p - (\overline{\varepsilon^*})^{p-1} z = (\overline{\varepsilon^*})^{p-1}$$
has **NO SOLUTION** in $R_1^\mathcal{U} / P_{\mathrm{std}}$!
Unlike $R_{\mathrm{Hahn}}^*$ (whose coarsened residue field is algebraically closed / tame),
coarsening $R_1^*$ by the standard convex subgroup reproduces the exact same wild Artin–Schreier
obstruction! -/
theorem R1Ultra_mod_PStd_wild_subcrit (p : ℕ) [Fact p.Prime] :
    let eps : R1Ultra p :=
      (fun n : ℕ => monomR1 p ((1 : ℚ) / (p : ℚ) ^ (n + 2)) (by positivity)
        (isZInvP_inv_pow' p (n + 2)) : R1Ultra p)
    eps ∉ PStdUltra p ∧
    ¬ ∃ z : R1Ultra p ⧸ PStdUltra p,
      z ^ p - (Ideal.Quotient.mk (PStdUltra p) eps) ^ (p - 1) * z =
        (Ideal.Quotient.mk (PStdUltra p) eps) ^ (p - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.one_lt
  dsimp only
  let feps : ℕ → R1Quot p := fun n =>
    monomR1 p ((1 : ℚ) / (p : ℚ) ^ (n + 2)) (by positivity) (isZInvP_inv_pow' p (n + 2))
  let eps : R1Ultra p := (feps : R1Ultra p)
  constructor
  · -- Part 1: `eps ∉ PStdUltra p`!
    rintro ⟨N, hdvd⟩
    have hev := (diagUltra_dvd_iff p _ feps).mp hdvd
    obtain ⟨n, hn_dvd, hn_ge⟩ := (hev.and (eventually_ge_omegaUltra N)).exists
    have hval := (monom_inv_pow_dvd_iff p N _).mp hn_dvd
    have hlt : (1 : ℚ) / (p : ℚ) ^ (n + 2) < (1 : ℚ) / (p : ℚ) ^ (N + 1) := by
      rw [div_lt_div_iff₀ (pow_pos hp_pos _) (pow_pos hp_pos _), one_mul, one_mul]
      exact pow_lt_pow_right₀ hp_gt1 (by omega)
    have hlt1 : (1 : ℚ) / (p : ℚ) ^ (n + 2) < 1 := by
      rw [div_lt_one (pow_pos hp_pos _)]; exact one_lt_pow₀ hp_gt1 (by omega)
    have hc := hval ((1 : ℚ) / (p : ℚ) ^ (n + 2)) hlt1 hlt
    dsimp only [feps] at hc; unfold monomR1 at hc
    rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same] at hc
    exact one_ne_zero hc
  · -- Part 2: `z^p - eps^(p-1) * z = eps^(p-1)` has NO solution mod `PStdUltra p`!
    rintro ⟨zQ, hzQ⟩
    obtain ⟨zU, rfl⟩ := Ideal.Quotient.mk_surjective zQ
    rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, Ideal.Quotient.eq] at hzQ
    obtain ⟨N, hdvd⟩ := hzQ
    induction zU using Filter.Germ.inductionOn with
    | h fz =>
      have hev := (diagUltra_dvd_iff p _ (fun n => fz n ^ p - feps n ^ (p - 1) * fz n - feps n ^ (p - 1))).mp hdvd
      obtain ⟨n, hn_dvd, hn_ge⟩ := (hev.and (eventually_ge_omegaUltra N)).exists
      have hvalN := (monom_inv_pow_dvd_iff p N _).mp hn_dvd
      -- Set `q0 := 1 / p^(n+2)`. Notice `p * q0 = 1 / p^(n+1) ≤ 1 / p^(N+1) < 1`!
      set q0 : ℚ := (1 : ℚ) / (p : ℚ) ^ (n + 2)
      have hq0_pos : 0 < q0 := div_pos one_pos (pow_pos hp_pos (n + 2))
      have hpq0_eq : (p : ℚ) * q0 = (1 : ℚ) / (p : ℚ) ^ (n + 1) := by
        dsimp only [q0]; rw [pow_succ (p : ℚ) (n + 1)]
        field_simp [hp_pos.ne', (pow_pos hp_pos (n + 1)).ne']
      have hpq0_le : (p : ℚ) * q0 ≤ (1 : ℚ) / (p : ℚ) ^ (N + 1) := by
        rw [hpq0_eq]; exact one_div_le_one_div_of_le (pow_pos hp_pos _) (pow_le_pow_right₀ hp_gt1.le (by omega))
      have hpq0_lt1 : (p : ℚ) * q0 < 1 := by
        rw [hpq0_eq, div_lt_one (pow_pos hp_pos _)]; exact one_lt_pow₀ hp_gt1 (Nat.succ_ne_zero _)
      have hval : R1ValGe p ((p : ℚ) * q0) (fz n ^ p - feps n ^ (p - 1) * fz n - feps n ^ (p - 1)) :=
        r1ValGe_mono p hpq0_le hvalN
      -- Lift `fz n` to a Hahn series representative `g : R1Subring p`!
      obtain ⟨g, hg⟩ : ∃ g : R1Subring p, Quotient.mk'' g = fz n := Quotient.exists_rep (fz n)
      have hg_in : InR1 p g.1 := g.2
      have hfz_eq : fz n = mkR1 p g.1 hg_in := hg.symm
      have hfeps_pm1 : feps n ^ (p - 1) =
          mkR1 p (tQ p (((p - 1 : ℕ) : ℚ) * q0))
            (inR1_single (by positivity)
              ⟨((p - 1 : ℕ) : ℤ), n + 2, by dsimp only [q0]; rw [Int.cast_natCast]; ring⟩ 1) := by
        dsimp only [feps]; rw [monomR1_pow']; unfold monomR1; rw [mkR1_eq_iff]; exact truncEq_refl _
      -- Helper: for EVERY `r < p * q0`, `(g.1 ^ p - t^{(p-1) q0} * g.1 - t^{(p-1) q0}).coeff r = 0`!
      have hcoeff0 : ∀ r : ℚ, r < (p : ℚ) * q0 →
          g.1.coeff (r / (p : ℚ)) - g.1.coeff (r - ((p - 1 : ℕ) : ℚ) * q0) -
            (if r = ((p - 1 : ℕ) : ℚ) * q0 then (1 : ZMod p) else 0) = 0 := by
        intro r hr
        have hr1 : r < 1 := lt_trans hr hpq0_lt1
        have h0 := hval r hr1 hr
        rw [hfz_eq, hfeps_pm1, ← mkR1_pow, ← mkR1_mul, sub_eq_add_neg, sub_eq_add_neg,
          mkR1_neg', mkR1_neg', ← mkR1_add, ← mkR1_add, r1Coeff_mkR1] at h0
        rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_neg, HahnSeries.coeff_neg,
          hahn_coeff_pow_prime p g.1 r, tQ, HahnSeries.coeff_single_mul, one_mul,
          HahnSeries.coeff_single] at h0
        by_cases hreq : r = ((p - 1 : ℕ) : ℚ) * q0
        · simp only [hreq, ↓reduceIte, sub_eq_add_neg] at h0 ⊢; exact h0
        · simp only [hreq, ↓reduceIte, sub_eq_add_neg] at h0 ⊢; exact h0
      have hpm1_cast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
        rw [Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one]
      -- Step 1: `g.1.coeff 0 = 0` (from `r = 0 < p * q0`)!
      have hg0 : g.1.coeff 0 = 0 := by
        have h0 := hcoeff0 0 (mul_pos hp_pos hq0_pos)
        have hneg_lt : (0 : ℚ) - ((p - 1 : ℕ) : ℚ) * q0 < 0 := by
          rw [hpm1_cast]; nlinarith
        have hneg_zero : g.1.coeff (0 - ((p - 1 : ℕ) : ℚ) * q0) = 0 := by
          by_contra hne; linarith [(hg_in.1 _ (mem_supp.mpr hne)).1]
        rw [zero_div, hneg_zero, ite_eq_right (by rw [hpm1_cast]; nlinarith), sub_zero, sub_zero] at h0
        exact h0
      -- Step 2: By induction on `k`, `g.1.coeff (q0 - q0 / p^(k+1)) = 1` for EVERY `k : ℕ`!
      have hray1 : ∀ k : ℕ, g.1.coeff (q0 - q0 / (p : ℚ) ^ (k + 1)) = 1 := by
        intro k; induction k with
        | zero =>
          -- Evaluate `hcoeff0` at `r = (p - 1) * q0 < p * q0`:
          have h0 := hcoeff0 (((p - 1 : ℕ) : ℚ) * q0) (by rw [hpm1_cast]; nlinarith)
          rw [sub_self, hg0, ite_eq_left rfl, sub_zero] at h0
          have hdiv : ((p - 1 : ℕ) : ℚ) * q0 / (p : ℚ) = q0 - q0 / (p : ℚ) ^ (0 + 1) := by
            rw [hpm1_cast, pow_one]; field_simp [hp_pos.ne']
          rw [hdiv] at h0
          exact sub_eq_zero.mp h0
        | succ k ih =>
          -- Evaluate `hcoeff0` at `r = p * q0 - q0 / p^(k+1) < p * q0`:
          let r : ℚ := (p : ℚ) * q0 - q0 / (p : ℚ) ^ (k + 1)
          have hr_lt : r < (p : ℚ) * q0 := by
            dsimp only [r]; linarith [div_pos hq0_pos (pow_pos hp_pos (k + 1))]
          have h0 := hcoeff0 r hr_lt
          have hdiv : r / (p : ℚ) = q0 - q0 / (p : ℚ) ^ (k + 2) := by
            dsimp only [r]; rw [pow_succ (p : ℚ) (k + 1)]
            field_simp [hp_pos.ne', (pow_pos hp_pos (k + 1)).ne']
          have hsub : r - ((p - 1 : ℕ) : ℚ) * q0 = q0 - q0 / (p : ℚ) ^ (k + 1) := by
            dsimp only [r]; rw [hpm1_cast]; ring
          have hr_ne : r ≠ ((p - 1 : ℕ) : ℚ) * q0 := by
            dsimp only [r]; rw [hpm1_cast]
            have hlt1 : q0 / (p : ℚ) ^ (k + 1) < q0 := by
              rw [div_lt_iff₀ (pow_pos hp_pos (k + 1))]
              exact lt_mul_of_one_lt_right hq0_pos (one_lt_pow₀ hp_gt1 (Nat.succ_ne_zero k))
            linarith
          rw [hdiv, hsub, ih, ite_eq_right hr_ne, sub_zero] at h0
          exact sub_eq_zero.mp h0
      -- Contradiction: `k ↦ q0 - q0 / p^(k+1)` injects `ℕ` into the FINITE set `g.1.support`!
      have hinj : Function.Injective (fun k : ℕ => q0 - q0 / (p : ℚ) ^ (k + 1)) := by
        intro k₁ k₂ heq
        have h1 : q0 / (p : ℚ) ^ (k₁ + 1) = q0 / (p : ℚ) ^ (k₂ + 1) := by linarith
        have hpow : (p : ℚ) ^ (k₁ + 1) = (p : ℚ) ^ (k₂ + 1) := by
          have hm := (div_eq_div_iff (pow_pos hp_pos _).ne' (pow_pos hp_pos _).ne').mp h1
          exact (mul_left_cancel₀ hq0_pos.ne' hm).symm
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (pow_lt_pow_right₀ hp_gt1 (by omega : k₁ + 1 < k₂ + 1)).ne hpow
        · exact (pow_lt_pow_right₀ hp_gt1 (by omega : k₂ + 1 < k₁ + 1)).ne' hpow
      have hinf : Set.Infinite (Set.range (fun k : ℕ => q0 - q0 / (p : ℚ) ^ (k + 1))) :=
        Set.infinite_range_of_injective hinj
      have hsub : Set.range (fun k : ℕ => q0 - q0 / (p : ℚ) ^ (k + 1)) ⊆ g.1.support := by
        rintro _ ⟨k, rfl⟩
        rw [mem_supp, hray1 k]; exact one_ne_zero
      exact hinf (hg_in.2.subset hsub)

end Target1C_NonstandardSpine

end MVLean.Research.LaurentDecidability.W7R1Completeness
