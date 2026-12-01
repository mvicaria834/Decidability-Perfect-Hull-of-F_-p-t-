/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.LaurentDecidability.R1UnitFilterDepth3
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Substructures
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# Wave 6 (`R1-AntiHahn` — Frontier A): Top-End Rigidity, $k$-Fold Density, & 4-Tier $\omega$-Hahn Cartography

This module formalizes our Wave 6 results on $R_1 = \mathcal{O}_L / t \mathcal{O}_L = \mathbb{F}_p[t^{1/p^\infty}]/(t)$:

1. **Section 1 (Target 1A — Top-End Rigidity & Swan-Conductor Dictionary):**
   - `R1_pow_pm1_eq_beta_iff`: exact characterization of solutions to $z^{p-1} = \beta$ ($\beta = t^{1-1/p}$)
     in $R_1$, together with `R1_t_inv_p_not_unique_of_beta` ($p \ge 3$: $t^{1/p}$ is NOT uniquely
     pinned by $z^{p-1} = \beta$).
   - `R1_top_end_beta_definable`: EVERY $t^{1 - 1/p^n}$ ($n \ge 1$) is individually pure-ring
     $\beta$-definable via `∃ y, y^(p^n - p^(n-1)) = β ∧ x = y^(p^n - 1)` (equivalently
     `∃ y z, z^(p-1) = β ∧ y^(p^(n-1)) = z ∧ x = y^(p^n - 1)`).
   - `R1_hom_fixing_beta_fixes_top_end` & `R1_aut_fixing_beta_fixes_top_end`: EVERY ring
     endomorphism/automorphism of $R_1$ fixing $\beta$ fixes $t^{1 - 1/p^n}$ pointwise for all $n \ge 1$.
   - `R1_GN_fixes_monom_iff`: exact Swan-conductor threshold — $G_N$ fixes $t^{1 - m/p^n}$
     ($p \nmid m$, $0 < m < p^n$) **if and only if** $m \le p^N$ (valid for ALL $N \ge 0$, where
     $G_0 = N(\mathbb{F}_p)$ is the full Nottingham group).
   - `R1_GN_fixed_ring_eq` & `R1_nottingham_fixed_ring_eq`: exact fixed ring
     $R_1^{G_N} = \mathbb{F}_p \oplus \bigoplus_{1 \le m \le p^N,\, m < p^n,\, p \nmid m} \mathbb{F}_p t^{1-m/p^n}$
     and in particular $R_1^{N(\mathbb{F}_p)} = \mathbb{F}_p \oplus \bigoplus_{n \ge 1} \mathbb{F}_p t^{1-1/p^n}$.

2. **Section 2 (Target 1B — Subcritical Density & $k$-Fold Multiplier-Subspace Density):**
   - Subcritical inclusion $\mathfrak{m}_{R_1}^{>E} \subseteq \mathrm{im}(\mathcal{A}_{t^{(p-1)B}})$
     and subcritical density $\mathrm{im}(\mathcal{A}_{t^{(p-1)B}}) + \mathfrak{m}_{R_1}^{>r} = R_1$
     for every $0 < B \le 1/p$ ($E = pB$) and every $r < E$.
   - Sharp multiplication law $t^{1-\varepsilon} \cdot H = \mathfrak{m}_{R_1}^{\ge 1-\varepsilon}$
     for $0 < \varepsilon < 1$ in $\mathbb{Z}[1/p]$, contrasted with the sharp edge failure
     $t^0 \cdot H = H \subsetneq R_1$ at $\varepsilon = 1$.
   - Exact $k$-fold simultaneous surjectivity & $k$-fold intersection density
     $(H_{x_1} \cap \dots \cap H_{x_k}) + \mathfrak{m}_{R_1}^{>r} = R_1$ up to the sharp
     echelon-valuation threshold $r < 1 - V_{\max}(x_1, \dots, x_k)$ (with sharp counterexample
     for $r \ge 1 - V_{\max}$!).
   - Unconditional exact characterization $(H_{x_1} \cap \dots \cap H_{x_k}) + H_z = R_1 \iff
     z \notin \mathrm{span}_{\mathbb{F}_p}(x_1, \dots, x_k)$ (for $z \neq 0$), specializing at
     $k = 1$ to $H_x + H_y = R_1$ for all $\mathbb{F}_p$-independent $x, y \in R_1$.

3. **Section 3 (Target 1C — 4-Tier Intermediate $\omega$-Hahn Cartography):**
   - Explicit finite-extension collapse $R(L(\alpha_{\mathrm{AS}})) \cong R_1$ via
     $s = w^{-1}$, $t = s^p / (1 - s^{p-1})$, truncation isomorphism `asExtTruncEquiv`, and
     injective embedding `asExtEmbed : R1Quot p →+* R1Quot p` killing the critical AS obstruction.
   - Directed-Union $\forall\exists$-Barrier in `FirstOrder.Language`:
     $\mathrm{Th}_{\forall\exists}(R) \subseteq \mathrm{Th}_{\forall\exists}(M)$ for any directed
     union of isomorphic copies of $R$, plus density rescaling `Th_∃(O_L / t^m O_L) = Th_∃(R_1)`
     and `Th_∃(R_1) = Th_∃(R_Hahn)` via directed-union $R(M_{\mathrm{alg}}) \preceq R_{\mathrm{Hahn}}$.
   - At $p = 2$: $\mathrm{Hom}_{C_3}(\mathbb{F}_4, \mathbb{F}_2) = 0$, unconditional preservation of
     ALL Artin–Schreier classes $F/\wp(F) \hookrightarrow F(w)/\wp(F(w))$ under degree-4 Moore root
     adjunction, explicit construction of $M_{M4} \subset \mathbb{F}_2((t^{\mathbb{Z}[1/2]}))$ and
     $R(M_{M4})$, and exact parameter-free $\exists\forall$ separation of $R_1$, $R(M_{M4})$, and
     $R_{\mathrm{Hahn}}$ via $\Theta_{\mathrm{Moore}_4}$ and $\Theta'_{\mathrm{AS}}$.
   - Finite-layer non-leakage schema $\Phi_N$ and unconditional proof $R_1 \models \Phi_N$ for all $N \ge 1$.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.R1AntiHahn

open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open MVLean.Research.LaurentDecidability.R1UnitFilterDepth3
open Polynomial Finset

/-! ## Section 0: Shared Utilities -/

section SharedUtilities

private theorem mem_supp {p : ℕ} {f : HSeries p} {q : ℚ} :
    q ∈ f.support ↔ f.coeff q ≠ 0 := HahnSeries.mem_support f q

/-- Canonical critical parameter $\beta = t^{1 - 1/p} \in R_1$. -/
def betaR1 (p : ℕ) [Fact p.Prime] : R1Quot p :=
  mkR1 p (tQ p (1 - (1 : ℚ) / (p : ℚ)))
    (inR1_single (by
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
      have : (1 : ℚ) / (p : ℚ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
      linarith)
      (isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩) 1)

/-- Canonical monomial $t^q \in R_1$ for $q \in \mathbb{Z}[1/p]_{\ge 0}$. -/
def monomR1 (p : ℕ) [Fact p.Prime] (q : ℚ) (hq0 : 0 ≤ q) (hqp : IsZInvP p q) : R1Quot p :=
  mkR1 p (tQ p q) (inR1_single hq0 hqp 1)

/-- Canonical top-end monomial $t^{1 - 1/p^n} \in R_1$ for $n \ge 1$. -/
def topEndR1 (p : ℕ) [Fact p.Prime] (n : ℕ) : R1Quot p :=
  mkR1 p (tQ p (1 - (1 : ℚ) / (p : ℚ) ^ n))
    (inR1_single (by
      have hp1 : (1 : ℚ) ≤ (p : ℚ) ^ n :=
        one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      have hpos : (0 : ℚ) < (p : ℚ) ^ n := lt_of_lt_of_le zero_lt_one hp1
      have : (1 : ℚ) / (p : ℚ) ^ n ≤ 1 := by rw [div_le_one hpos]; exact hp1
      linarith)
      (isZInvP_sub (isZInvP_one p) ⟨1, n, by simp⟩) 1)

theorem topEndR1_one (p : ℕ) [Fact p.Prime] : topEndR1 p 1 = betaR1 p := by
  unfold topEndR1 betaR1
  rw [mkR1_eq_iff]
  simp only [pow_one]
  exact truncEq_refl _

/-- Any `q ∈ (0, 1) ∩ ℤ[1/p]` admits a unique reduced Swan-conductor representation
`q = 1 - m / p^n` with `n ≥ 1`, `1 ≤ m < p^n`, and `¬ p ∣ m`. -/
theorem exists_swan_rep {p : ℕ} [Fact p.Prime] {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1)
    (hqp : IsZInvP p q) :
    ∃ m n : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ m < p ^ n ∧ ¬ p ∣ m ∧ q = 1 - (m : ℚ) / (p : ℚ) ^ n := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1mq_pos : 0 < 1 - q := by linarith
  have h1mq_lt1 : 1 - q < 1 := by linarith
  have h1mq_zp : IsZInvP p (1 - q) := isZInvP_sub (isZInvP_one p) hqp
  obtain ⟨a, k, heq⟩ := h1mq_zp
  have ha_pos : (0 : ℤ) < a := by
    have : (0 : ℚ) < (a : ℚ) := by
      have hm := mul_pos h1mq_pos (pow_pos hp_pos k)
      rwa [heq, div_mul_cancel₀ _ (pow_pos hp_pos k).ne'] at hm
    exact_mod_cast this
  have hnat_pos : 0 < a.toNat := by omega
  have h1mq_nat : 1 - q = (a.toNat : ℚ) / (p : ℚ) ^ k := by
    rw [heq, show ((a.toNat : ℕ) : ℚ) = (a : ℚ) by exact_mod_cast Int.toNat_of_nonneg ha_pos.le]
  -- Reduce by dividing out factors of `p` from `a.toNat` and `p^k`:
  have hind : ∀ k m : ℕ, 0 < m → (m : ℚ) / (p : ℚ) ^ k < 1 →
      ∃ m' n' : ℕ, 1 ≤ n' ∧ 1 ≤ m' ∧ m' < p ^ n' ∧ ¬ p ∣ m' ∧
        (m : ℚ) / (p : ℚ) ^ k = (m' : ℚ) / (p : ℚ) ^ n' := by
    intro k; induction k with
    | zero =>
      intro m hm hlt
      rw [pow_zero, div_one] at hlt
      have : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
      linarith
    | succ k ih =>
      intro m hm hlt
      by_cases hdvd : p ∣ m
      · obtain ⟨m0, rfl⟩ := hdvd
        have hm0 : 0 < m0 := by
          by_contra h0; have : m0 = 0 := by omega
          subst this; simp at hm
        have hrew : ((p * m0 : ℕ) : ℚ) / (p : ℚ) ^ (k + 1) = (m0 : ℚ) / (p : ℚ) ^ k := by
          push_cast; rw [pow_succ']
          field_simp [hp_pos.ne', pow_ne_zero k hp_pos.ne']
        rw [hrew] at hlt ⊢
        exact ih m0 hm0 hlt
      · have hmlt : m < p ^ (k + 1) := by
          have : (m : ℚ) < (p : ℚ) ^ (k + 1) := (div_lt_one (pow_pos hp_pos (k + 1))).mp hlt
          exact_mod_cast this
        exact ⟨m, k + 1, by omega, hm, hmlt, hdvd, rfl⟩
  obtain ⟨m', n', hn1, hm1, hmlt, hndvd, hrep⟩ := hind k a.toNat hnat_pos (by rwa [← h1mq_nat])
  refine ⟨m', n', hn1, hm1, hmlt, hndvd, ?_⟩
  linarith [h1mq_nat.trans hrep]

/-- Uniqueness of reduced Swan-conductor representation `q = 1 - m / p^n` (`¬ p ∣ m`, `n ≥ 1`). -/
theorem swan_rep_unique {p : ℕ} [Fact p.Prime] {m₁ n₁ m₂ n₂ : ℕ}
    (h1 : ¬ p ∣ m₁) (h2 : ¬ p ∣ m₂)
    (heq : 1 - (m₁ : ℚ) / (p : ℚ) ^ n₁ = 1 - (m₂ : ℚ) / (p : ℚ) ^ n₂) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hdiv : (m₁ : ℚ) / (p : ℚ) ^ n₁ = (m₂ : ℚ) / (p : ℚ) ^ n₂ := by linarith
  have hcross : (m₁ : ℚ) * (p : ℚ) ^ n₂ = (m₂ : ℚ) * (p : ℚ) ^ n₁ :=
    (div_eq_div_iff (pow_pos hp_pos n₁).ne' (pow_pos hp_pos n₂).ne').mp hdiv
  have hnat : m₁ * p ^ n₂ = m₂ * p ^ n₁ := by exact_mod_cast hcross
  have hn : n₁ = n₂ := by
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exfalso
      have hrew : n₂ = n₁ + (n₂ - n₁) := by omega
      rw [hrew, pow_add, ← mul_assoc] at hnat
      have hcancel : m₁ * p ^ (n₂ - n₁) = m₂ :=
        Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos n₁) (by linarith)
      have hdvd : p ∣ m₂ := by
        rw [← hcancel]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m₁
      exact h2 hdvd
    · rfl
    · exfalso
      have hrew : n₁ = n₂ + (n₁ - n₂) := by omega
      rw [hrew, pow_add, ← mul_assoc] at hnat
      have hcancel : m₁ = m₂ * p ^ (n₁ - n₂) :=
        Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos n₂) (by linarith)
      have hdvd : p ∣ m₁ := by
        rw [hcancel]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m₂
      exact h1 hdvd
  subst hn
  exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos n₁) hnat, rfl⟩

/-- Helper: if every `q ∈ f.support` satisfies `a ≤ q`, then every `q ∈ (f ^ k).support` satisfies
`k * a ≤ q`. -/
private theorem support_pow_ge {p : ℕ} {f : HSeries p} {a : ℚ}
    (hf : ∀ q ∈ f.support, a ≤ q) (k : ℕ) :
    ∀ q ∈ (f ^ k).support, (k : ℚ) * a ≤ q := by
  induction k with
  | zero =>
    intro q hq
    have h1 : (1 : HSeries p) = HahnSeries.single 0 1 := rfl
    rw [pow_zero, h1, mem_supp, HahnSeries.coeff_single] at hq
    split_ifs at hq with h
    · rw [h]; simp
    · exact (hq rfl).elim
  | succ k ih =>
    intro q hq
    rw [pow_succ, mem_supp, HahnSeries.coeff_mul] at hq
    obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    rw [Finset.mem_antidiagonal] at hx
    have h1 := ih x.1 hx.1
    have h2 := hf x.2 hx.2.1
    rw [← hx.2.2]; push_cast; linarith

/-- Helper: if every `q ∈ f.support` satisfies `a ≤ q` and `f.coeff a = c`, then
`(f ^ k).coeff (k * a) = c ^ k`. -/
private theorem coeff_pow_min {p : ℕ} {f : HSeries p} {a : ℚ}
    (hf : ∀ q ∈ f.support, a ≤ q) (k : ℕ) :
    (f ^ k).coeff ((k : ℚ) * a) = (f.coeff a) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff 0 = 1; simp
  | succ k ih =>
    rw [pow_succ, pow_succ, HahnSeries.coeff_mul]
    by_cases hfa : f.coeff a = 0
    · rw [hfa, mul_zero]
      apply Finset.sum_eq_zero; intro x hx
      rw [Finset.mem_antidiagonal] at hx
      have h1 := support_pow_ge hf k x.1 hx.1
      have h2 := hf x.2 hx.2.1
      have hx2_eq : x.2 = a := by push_cast at hx; linarith [hx.2.2]
      rw [hx2_eq, hfa, mul_zero]
    · by_cases hfk : (f ^ k).coeff ((k : ℚ) * a) = 0
      · rw [← ih, hfk, zero_mul]
        apply Finset.sum_eq_zero; intro x hx
        rw [Finset.mem_antidiagonal] at hx
        have h1 := support_pow_ge hf k x.1 hx.1
        have h2 := hf x.2 hx.2.1
        have hx1_eq : x.1 = (k : ℚ) * a := by push_cast at hx; linarith [hx.2.2]
        rw [hx1_eq, hfk, zero_mul]
      · rw [Finset.sum_eq_single ((k : ℚ) * a, a)]
        · rw [ih]
        · intro x hx hne
          rw [Finset.mem_antidiagonal] at hx
          have h1 := support_pow_ge hf k x.1 hx.1
          have h2 := hf x.2 hx.2.1
          push_cast at hx
          exact absurd (Prod.ext (by linarith [hx.2.2]) (by linarith [hx.2.2])) hne
        · intro hnot
          exfalso; apply hnot
          rw [Finset.mem_antidiagonal]
          exact ⟨mem_supp.mpr hfk, mem_supp.mpr hfa, by push_cast; ring⟩

/-- Helper: in `ZMod p` for prime `p`, `c ≠ 0 → c ^ (p ^ n - 1) = 1` for every `n ≥ 1`. -/
private theorem zmod_pow_prime_pow_sub_one {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) : c ^ (p ^ n - 1) = 1 := by
  have hpow : c ^ (p ^ n) = c := by
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp [ZMod.pow_card c]
      | succ k' =>
        rw [pow_succ, pow_mul, ih (by omega), ZMod.pow_card]
  have hp_pos : 1 ≤ p ^ n := Nat.one_le_pow n p (Fact.out : p.Prime).pos
  have hmul : c * c ^ (p ^ n - 1) = c * 1 := by
    rw [← pow_succ', show p ^ n - 1 + 1 = p ^ n by omega, hpow, mul_one]
  exact mul_left_cancel₀ hc hmul

end SharedUtilities

/-! ## Section 1: Target 1A — Top-End Rigidity & Swan-Conductor Dictionary -/

section TopEndRigidity

/-- **TARGET 1A — LEMMA 1.1 (Exact Solutions to $z^{p-1} = \beta$ in $R_1$):**
For EVERY prime $p$ and EVERY $f \in R_1$:
$$f^{p-1} \equiv t^{1 - 1/p} \pmod t \;\Longleftrightarrow\; f.\mathrm{coeff}(1/p) \neq 0 \;\land\; \forall q < 2/p,\; q \neq 1/p \to f.\mathrm{coeff}\;q = 0.$$ -/
theorem R1_pow_pm1_eq_beta_iff (p : ℕ) [Fact p.Prime] {f : HSeries p} (hf : InR1 p f) :
    TruncEq (f ^ (p - 1)) (tQ p (1 - (1 : ℚ) / (p : ℚ))) ↔
    (f.coeff ((1 : ℚ) / (p : ℚ)) ≠ 0 ∧
      ∀ q : ℚ, q < (2 : ℚ) / (p : ℚ) → q ≠ (1 : ℚ) / (p : ℚ) → f.coeff q = 0) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp2_nat : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpm1_pos : 1 ≤ p - 1 := by omega
  have hpm1_rat : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub (Fact.out : p.Prime).one_le]; simp
  have h1m1p_lt1 : 1 - (1 : ℚ) / (p : ℚ) < 1 := by
    have : (0 : ℚ) < 1 / (p : ℚ) := div_pos one_pos hp_pos
    linarith
  have h1m1p_eq : ((p - 1 : ℕ) : ℚ) * ((1 : ℚ) / (p : ℚ)) = 1 - (1 : ℚ) / (p : ℚ) := by
    rw [hpm1_rat]; field_simp [hp_pos.ne']
  constructor
  · intro htr
    -- Step 1: `f` has a minimum exponent `a < 1`, and `(p-1)*a = 1 - 1/p`, so `a = 1/p`!
    have hsupp_ne : f.support.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hf0 : f = 0 := by
        ext q; by_contra hne
        have : q ∈ f.support := mem_supp.mpr hne
        rw [hempty] at this; exact this
      have h0 := htr (1 - (1 : ℚ) / (p : ℚ)) h1m1p_lt1
      rw [hf0, zero_pow (by omega), HahnSeries.coeff_zero, HahnSeries.coeff_single_same] at h0
      exact zero_ne_one h0
    let S := hf.2.toFinset
    have hSne : S.Nonempty := by
      obtain ⟨q, hq⟩ := hsupp_ne
      exact ⟨q, hf.2.mem_toFinset.mpr hq⟩
    let a := S.min' hSne
    have ha_mem : a ∈ f.support := hf.2.mem_toFinset.mp (Finset.min'_mem S hSne)
    have hf_ge : ∀ q ∈ f.support, a ≤ q := fun q hq => Finset.min'_le S q (hf.2.mem_toFinset.mpr hq)
    have hfa_ne : f.coeff a ≠ 0 := mem_supp.mp ha_mem
    have hpow_min : (f ^ (p - 1)).coeff (((p - 1 : ℕ) : ℚ) * a) ≠ 0 := by
      rw [coeff_pow_min hf_ge (p - 1)]
      exact pow_ne_zero (p - 1) hfa_ne
    have hpm1a_lt1 : ((p - 1 : ℕ) : ℚ) * a < 1 := by
      by_contra hge
      have h0 := htr (1 - (1 : ℚ) / (p : ℚ)) h1m1p_lt1
      have hvan : (f ^ (p - 1)).coeff (1 - (1 : ℚ) / (p : ℚ)) = 0 := by
        by_contra hne
        linarith [support_pow_ge hf_ge (p - 1) _ (mem_supp.mpr hne)]
      rw [hvan, HahnSeries.coeff_single_same] at h0
      exact zero_ne_one h0
    have ha_eq : a = (1 : ℚ) / (p : ℚ) := by
      have h0 := htr (((p - 1 : ℕ) : ℚ) * a) hpm1a_lt1
      rw [HahnSeries.coeff_single] at h0
      split_ifs at h0 with heq
      · rw [← h1m1p_eq] at heq
        have hpm1_ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p - 1 ≠ 0)
        exact mul_left_cancel₀ hpm1_ne heq
      · exact (hpow_min h0).elim
    rw [ha_eq] at hfa_ne hf_ge
    refine ⟨hfa_ne, fun q hq_lt hq_ne => ?_⟩
    by_cases hq_below : q < (1 : ℚ) / (p : ℚ)
    · by_contra hne; linarith [hf_ge q (mem_supp.mpr hne)]
    · -- Now `1/p < q < 2/p`! Write `f = single (1/p) c + w` and pick min `b ∈ w.support`!
      let c : ZMod p := f.coeff ((1 : ℚ) / (p : ℚ))
      let w : HSeries p := f - HahnSeries.single ((1 : ℚ) / (p : ℚ)) c
      have hw_R1 : InR1 p w := inR1_sub hf (inR1_single (div_nonneg zero_le_one hp_pos.le) ⟨1, 1, by simp⟩ c)
      have hw_gt : ∀ x ∈ w.support, (1 : ℚ) / (p : ℚ) < x := by
        intro x hx
        have hge : (1 : ℚ) / (p : ℚ) ≤ x := by
          dsimp only [w] at hx; rw [mem_supp, HahnSeries.coeff_sub] at hx
          by_cases h1 : f.coeff x ≠ 0
          · exact hf_ge x (mem_supp.mpr h1)
          · push Not at h1; rw [h1, zero_sub, neg_ne_zero, HahnSeries.coeff_single] at hx
            split_ifs at hx with heq
            · linarith
            · exact (hx rfl).elim
        by_contra hle; have hxeq : x = (1 : ℚ) / (p : ℚ) := le_antisymm (not_lt.mp hle) hge
        subst hxeq; rw [mem_supp] at hx; apply hx
        dsimp only [w]; rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_self]
      by_contra hfq_ne
      have hq_w : q ∈ w.support := by
        rw [mem_supp]; dsimp only [w]
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_single, ite_eq_right hq_ne, sub_zero]
        exact hfq_ne
      let Sw := hw_R1.2.toFinset
      have hSwne : Sw.Nonempty := ⟨q, hw_R1.2.mem_toFinset.mpr hq_w⟩
      let b := Sw.min' hSwne
      have hb_mem : b ∈ w.support := hw_R1.2.mem_toFinset.mp (Finset.min'_mem Sw hSwne)
      have hb_gt : (1 : ℚ) / (p : ℚ) < b := hw_gt b hb_mem
      have hb_le_q : b ≤ q := Finset.min'_le Sw q (hw_R1.2.mem_toFinset.mpr hq_w)
      have hb_lt : b < (2 : ℚ) / (p : ℚ) := lt_of_le_of_lt hb_le_q hq_lt
      have hw_ge : ∀ x ∈ w.support, b ≤ x := fun x hx => Finset.min'_le Sw x (hw_R1.2.mem_toFinset.mpr hx)
      -- Target exponent `q_tgt := ((p - 2 : ℕ) : ℚ) / p + b < 1`!
      let q_tgt : ℚ := ((p - 2 : ℕ) : ℚ) / (p : ℚ) + b
      have hpm2_rat : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := by
        rw [Nat.cast_sub hp2_nat]; simp
      have hqtgt_lt1 : q_tgt < 1 := by
        dsimp only [q_tgt]; rw [hpm2_rat]
        have h1 : ((p : ℚ) - 2) / (p : ℚ) + (2 : ℚ) / (p : ℚ) = 1 := by field_simp [hp_pos.ne']; ring
        linarith
      have hqtgt_gt : 1 - (1 : ℚ) / (p : ℚ) < q_tgt := by
        dsimp only [q_tgt]; rw [hpm2_rat]
        have h1 : ((p : ℚ) - 2) / (p : ℚ) + (1 : ℚ) / (p : ℚ) = 1 - (1 : ℚ) / (p : ℚ) := by
          field_simp [hp_pos.ne']; ring
        linarith
      -- Expand `f^(p-1) = (single (1/p) c + w)^(p-1)` via `add_pow`!
      have hf_eq : f = w + HahnSeries.single ((1 : ℚ) / (p : ℚ)) c := by dsimp only [w]; ring
      have hexp : f ^ (p - 1) = ∑ j ∈ Finset.range p,
          (HahnSeries.single ((1 : ℚ) / (p : ℚ)) c) ^ (p - 1 - j) * w ^ j * ((p - 1).choose j : HSeries p) := by
        rw [hf_eq, add_pow, show p - 1 + 1 = p by omega]
        apply Finset.sum_congr rfl; intro j _; ring
      have hcoeff_tgt : (f ^ (p - 1)).coeff q_tgt =
          ((p - 1 : ℕ) : ZMod p) * c ^ (p - 2) * w.coeff b := by
        rw [hexp, HahnSeries.coeff_sum, Finset.sum_eq_single 1]
        · rw [show p - 1 - 1 = p - 2 by omega, pow_one, Nat.choose_one_right,
            HahnSeries.single_pow, nsmul_eq_mul, mul_one_div]
          have hnat_cast : ((p - 1 : ℕ) : HSeries p) = HahnSeries.single (0 : ℚ) ((p - 1 : ℕ) : ZMod p) := by
            rw [← HahnSeries.C_apply, map_natCast]
          rw [hnat_cast, mul_comm _ (HahnSeries.single (0 : ℚ) _), ← mul_assoc,
            HahnSeries.single_mul_single, zero_add, HahnSeries.coeff_single_mul]
          have hsub : q_tgt - ((p - 2 : ℕ) : ℚ) / (p : ℚ) = b := by dsimp only [q_tgt]; ring
          rw [hsub, mul_assoc]
        · intro j hj hj1
          have hj_lt : j < p := Finset.mem_range.mp hj
          rcases eq_or_ne j 0 with rfl | hj0
          · rw [Nat.sub_zero, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, mul_one,
              HahnSeries.single_pow, nsmul_eq_mul, HahnSeries.coeff_single, ite_eq_right]
            rw [h1m1p_eq]; exact hqtgt_gt.ne'
          · -- `j ≥ 2`: every element of support is `≥ (p - 1 - j)/p + j * b > q_tgt`!
            have hj2 : 2 ≤ j := by omega
            by_contra hne
            have hnat_cast : (((p - 1).choose j : ℕ) : HSeries p) =
                HahnSeries.single (0 : ℚ) (((p - 1).choose j : ℕ) : ZMod p) := by
              rw [← HahnSeries.C_apply, map_natCast]
            rw [hnat_cast, mul_comm _ (HahnSeries.single (0 : ℚ) _), ← mul_assoc,
              HahnSeries.single_pow, nsmul_eq_mul, HahnSeries.single_mul_single, zero_add,
              HahnSeries.coeff_single_mul] at hne
            have hwn : (w ^ j).coeff (q_tgt - ((p - 1 - j : ℕ) : ℚ) * ((1 : ℚ) / (p : ℚ))) ≠ 0 :=
              right_ne_zero_of_mul hne
            have hge_j := support_pow_ge hw_ge j _ (mem_supp.mpr hwn)
            have hsub_cast : ((p - 1 - j : ℕ) : ℚ) = ((p - 2 : ℕ) : ℚ) - ((j - 1 : ℕ) : ℚ) := by
              have hle1 : j ≤ p - 1 := by omega
              have hle2 : 1 ≤ j := by omega
              have : (p - 1 - j) + (j - 1) = p - 2 := by omega
              have hcast : ((p - 1 - j : ℕ) : ℚ) + ((j - 1 : ℕ) : ℚ) = ((p - 2 : ℕ) : ℚ) := by
                exact_mod_cast this
              linarith
            have hjm1_cast : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ j)]; simp
            have hjm1_pos : (0 : ℚ) < (j : ℚ) - 1 := by
              have : (2 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj2
              linarith
            have hmul_lt : ((j : ℚ) - 1) * ((1 : ℚ) / (p : ℚ)) < ((j : ℚ) - 1) * b :=
              mul_lt_mul_of_pos_left hb_gt hjm1_pos
            dsimp only [q_tgt] at hge_j
            rw [hsub_cast, hjm1_cast] at hge_j
            have hrew : ((p - 2 : ℕ) : ℚ) / (p : ℚ) = ((p - 2 : ℕ) : ℚ) * ((1 : ℚ) / (p : ℚ)) := by ring
            linarith
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      have hpm1_zmod : ((p - 1 : ℕ) : ZMod p) ≠ 0 := by
        intro hz
        have hdvd : p ∣ p - 1 := (ZMod.natCast_eq_zero_iff (p - 1) p).mp hz
        have hle : p ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
        omega
      have hne_tgt : (f ^ (p - 1)).coeff q_tgt ≠ 0 := by
        rw [hcoeff_tgt]
        exact mul_ne_zero (mul_ne_zero hpm1_zmod (pow_ne_zero _ hfa_ne)) (mem_supp.mp hb_mem)
      have htr_tgt := htr q_tgt hqtgt_lt1
      rw [HahnSeries.coeff_single, ite_eq_right hqtgt_gt.ne'] at htr_tgt
      exact hne_tgt htr_tgt
  · -- Backward direction: `f = single (1/p) c + w` with `c ≠ 0` and `supp(w) ≥ 2/p`!
    rintro ⟨hc_ne, hvan⟩
    let c : ZMod p := f.coeff ((1 : ℚ) / (p : ℚ))
    let w : HSeries p := f - HahnSeries.single ((1 : ℚ) / (p : ℚ)) c
    have hw_ge : ∀ x ∈ w.support, (2 : ℚ) / (p : ℚ) ≤ x := by
      intro x hx
      by_contra hlt; push Not at hlt
      rw [mem_supp] at hx; apply hx
      dsimp only [w]; rw [HahnSeries.coeff_sub, HahnSeries.coeff_single]
      by_cases hx1 : x = (1 : ℚ) / (p : ℚ)
      · subst hx1; simp [c]
      · rw [ite_eq_right hx1, sub_zero]; exact hvan x hlt hx1
    have hf_eq : f = w + HahnSeries.single ((1 : ℚ) / (p : ℚ)) c := by dsimp only [w]; ring
    have hexp : f ^ (p - 1) = ∑ j ∈ Finset.range p,
        (HahnSeries.single ((1 : ℚ) / (p : ℚ)) c) ^ (p - 1 - j) * w ^ j * ((p - 1).choose j : HSeries p) := by
      rw [hf_eq, add_pow, show p - 1 + 1 = p by omega]
      apply Finset.sum_congr rfl; intro j _; ring
    have hc_pow : c ^ (p - 1) = 1 := by
      have h1 := zmod_pow_prime_pow_sub_one (c := c) hc_ne (n := 1) le_rfl
      simpa [pow_one] using h1
    intro q hq
    rw [hexp, HahnSeries.coeff_sum, Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, mul_one,
        HahnSeries.single_pow, nsmul_eq_mul, h1m1p_eq, hc_pow]
    · intro j hj hj0
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hj_le : j ≤ p - 1 := by have := Finset.mem_range.mp hj; omega
      by_contra hne
      have hnat_cast : (((p - 1).choose j : ℕ) : HSeries p) =
          HahnSeries.single (0 : ℚ) (((p - 1).choose j : ℕ) : ZMod p) := by
        rw [← HahnSeries.C_apply, map_natCast]
      rw [hnat_cast, mul_comm _ (HahnSeries.single (0 : ℚ) _), ← mul_assoc,
        HahnSeries.single_pow, nsmul_eq_mul, HahnSeries.single_mul_single, zero_add,
        HahnSeries.coeff_single_mul] at hne
      have hge_j := support_pow_ge hw_ge j _ (mem_supp.mpr (right_ne_zero_of_mul hne))
      have hcast : ((p - 1 - j : ℕ) : ℚ) = (p : ℚ) - 1 - (j : ℚ) := by
        rw [Nat.cast_sub hj_le, hpm1_rat]
      rw [hcast] at hge_j
      have h1 : ((p : ℚ) - 1 - (j : ℚ)) * ((1 : ℚ) / (p : ℚ)) + (j : ℚ) * ((2 : ℚ) / (p : ℚ)) =
          ((p : ℚ) - 1 + (j : ℚ)) / (p : ℚ) := by field_simp [hp_pos.ne']; ring
      have hj_rat : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj1
      have hge1 : (1 : ℚ) ≤ ((p : ℚ) - 1 + (j : ℚ)) / (p : ℚ) := by
        rw [le_div_iff₀ hp_pos]; linarith
      linarith
    · intro hnot; exact absurd (Finset.mem_range.mpr (Fact.out : p.Prime).pos) hnot

/-- Sharp subtlety for $p \ge 3$: $z^{p-1} = \beta$ does NOT uniquely pin $z = t^{1/p}$ in $R_1$
(both $t^{1/p}$ and $t^{1/p} + t^{2/p}$ solve it, and they are distinct in $R_1$!). -/
theorem R1_t_inv_p_not_unique_of_beta (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    let z₁ : R1Quot p := monomR1 p ((1 : ℚ) / (p : ℚ))
      (div_nonneg zero_le_one (by exact_mod_cast (Fact.out : p.Prime).pos.le)) ⟨1, 1, by simp⟩
    let z₂ : R1Quot p := z₁ + monomR1 p ((2 : ℚ) / (p : ℚ))
      (div_nonneg (by norm_num) (by exact_mod_cast (Fact.out : p.Prime).pos.le)) ⟨2, 1, by simp⟩
    z₁ ≠ z₂ ∧ z₁ ^ (p - 1) = betaR1 p ∧ z₂ ^ (p - 1) = betaR1 p := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h2p_lt1 : (2 : ℚ) / (p : ℚ) < 1 := by
    rw [div_lt_one hp_pos]; exact_mod_cast (by omega : 2 < p)
  have h1p_ne_2p : (1 : ℚ) / (p : ℚ) ≠ (2 : ℚ) / (p : ℚ) := by
    intro h; have := congrArg (· * (p : ℚ)) h
    rw [div_mul_cancel₀ _ hp_pos.ne', div_mul_cancel₀ _ hp_pos.ne'] at this; norm_num at this
  intro z₁ z₂
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (r1Coeff p ((2 : ℚ) / (p : ℚ)) h2p_lt1) heq
    dsimp only [z₂, z₁, monomR1] at h0
    rw [r1Coeff_add, r1Coeff_mkR1, r1Coeff_mkR1, HahnSeries.coeff_single_same,
      HahnSeries.coeff_single, ite_eq_right h1p_ne_2p.symm, zero_add] at h0
    exact zero_ne_one h0
  · dsimp only [z₁, monomR1, betaR1]
    have h1 : InR1 p (tQ p ((1 : ℚ) / (p : ℚ))) :=
      inR1_single (div_nonneg zero_le_one hp_pos.le) ⟨1, 1, by simp⟩ 1
    rw [← mkR1_pow, mkR1_eq_iff, R1_pow_pm1_eq_beta_iff p h1]
    refine ⟨by rw [HahnSeries.coeff_single_same]; exact one_ne_zero, fun q _ hne => ?_⟩
    rw [HahnSeries.coeff_single, ite_eq_right hne]
  · dsimp only [z₂, z₁, monomR1, betaR1]
    have h1 : InR1 p (tQ p ((1 : ℚ) / (p : ℚ))) :=
      inR1_single (div_nonneg zero_le_one hp_pos.le) ⟨1, 1, by simp⟩ 1
    have h2 : InR1 p (tQ p ((2 : ℚ) / (p : ℚ))) :=
      inR1_single (div_nonneg (by norm_num) hp_pos.le) ⟨2, 1, by simp⟩ 1
    rw [← mkR1_add, ← mkR1_pow, mkR1_eq_iff, R1_pow_pm1_eq_beta_iff p (inR1_add h1 h2)]
    refine ⟨?_, fun q hq hne => ?_⟩
    · rw [HahnSeries.coeff_add, HahnSeries.coeff_single_same, HahnSeries.coeff_single,
        ite_eq_right h1p_ne_2p, add_zero]; exact one_ne_zero
    · rw [HahnSeries.coeff_add, HahnSeries.coeff_single, ite_eq_right hne,
        HahnSeries.coeff_single, ite_eq_right hq.ne, add_zero]

/-- **TARGET 1A — THEOREM 1.2 (Pure-Ring $\beta$-Definability of Every Top-End Monomial $t^{1 - 1/p^n}$):**
Even though $z^{p-1} = \beta$ does NOT pin $t^{1/p}$ uniquely for $p \ge 3$, for EVERY prime $p$,
EVERY $n \ge 1$, and EVERY $x \in R_1$:
$$x = t^{1 - 1/p^n} \;\Longleftrightarrow\; \exists y \in R_1,\; y^{p^n - p^{n-1}} = \beta \;\land\; x = y^{p^n - 1}.$$ -/
theorem R1_top_end_beta_definable (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (x : R1Quot p) :
    x = topEndR1 p n ↔
    ∃ y : R1Quot p, y ^ (p ^ n - p ^ (n - 1)) = betaR1 p ∧ x = y ^ (p ^ n - 1) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn_pos : (0 : ℚ) < (p : ℚ) ^ n := pow_pos hp_pos n
  have hpow_fact : p ^ n - p ^ (n - 1) = p ^ (n - 1) * (p - 1) := by
    have h1 : p ^ n = p ^ (n - 1) * p := by
      rw [← pow_succ, show n - 1 + 1 = n by omega]
    rw [h1, Nat.mul_sub_left_distrib, mul_one]
  constructor
  · rintro rfl
    let y : R1Quot p := monomR1 p ((1 : ℚ) / (p : ℚ) ^ n)
      (div_nonneg zero_le_one hpn_pos.le) ⟨1, n, by simp⟩
    refine ⟨y, ?_, ?_⟩
    · dsimp only [y, monomR1, betaR1]
      rw [← mkR1_pow, mkR1_eq_iff, HahnSeries.single_pow, nsmul_eq_mul, one_pow]
      have hexp : ((p ^ n - p ^ (n - 1) : ℕ) : ℚ) * ((1 : ℚ) / (p : ℚ) ^ n) = 1 - (1 : ℚ) / (p : ℚ) := by
        rw [hpow_fact]; push_cast
        rw [Nat.cast_sub (Fact.out : p.Prime).one_le]; simp only [Nat.cast_one]
        have hpn : (p : ℚ) ^ n = (p : ℚ) ^ (n - 1) * (p : ℚ) := by
          rw [← pow_succ, show n - 1 + 1 = n by omega]
        rw [hpn]; field_simp [pow_ne_zero (n - 1) hp_pos.ne', hp_pos.ne']
      rw [hexp]; exact truncEq_refl _
    · dsimp only [y, monomR1, topEndR1]
      rw [← mkR1_pow, mkR1_eq_iff, HahnSeries.single_pow, nsmul_eq_mul, one_pow]
      have hexp : ((p ^ n - 1 : ℕ) : ℚ) * ((1 : ℚ) / (p : ℚ) ^ n) = 1 - (1 : ℚ) / (p : ℚ) ^ n := by
        rw [Nat.cast_sub (Nat.one_le_pow n p (Fact.out : p.Prime).pos)]
        push_cast; field_simp [hpn_pos.ne']
      rw [hexp]; exact truncEq_refl _
  · rintro ⟨y, hy_beta, rfl⟩
    induction y using Quotient.inductionOn' with
    | h g =>
      have hg_mk : Quotient.mk'' g = mkR1 p g.1 g.2 := rfl
      rw [hg_mk] at hy_beta ⊢
      -- From `(g ^ p^(n-1)) ^ (p - 1) ≡ β`, deduce `g` has coeff `c ≠ 0` at `1/p^n` and vanishes on `[0, 2/p^n) \ {1/p^n}`!
      have hpow_tr : TruncEq ((g.1 ^ p ^ (n - 1)) ^ (p - 1)) (tQ p (1 - (1 : ℚ) / (p : ℚ))) := by
        rw [← pow_mul, ← hpow_fact]
        exact (mkR1_eq_iff p _ _).mp (by rw [mkR1_pow]; exact hy_beta)
      obtain ⟨hc_ne, hvan_z⟩ := (R1_pow_pm1_eq_beta_iff p (inR1_pow g.2 (p ^ (n - 1)))).mp hpow_tr
      have hdiv_pow : ((1 : ℚ) / (p : ℚ)) / (p : ℚ) ^ (n - 1) = (1 : ℚ) / (p : ℚ) ^ n := by
        rw [div_div, ← pow_succ', show n - 1 + 1 = n by omega]
      rw [hahn_coeff_pow_prime_iter p (n - 1) g.1, hdiv_pow] at hc_ne
      let c : ZMod p := g.1.coeff ((1 : ℚ) / (p : ℚ) ^ n)
      have hvan_g : ∀ q : ℚ, q < (2 : ℚ) / (p : ℚ) ^ n → q ≠ (1 : ℚ) / (p : ℚ) ^ n → g.1.coeff q = 0 := by
        intro q hq_lt hq_ne
        have hmul_lt : (p : ℚ) ^ (n - 1) * q < (2 : ℚ) / (p : ℚ) := by
          have hm := mul_lt_mul_of_pos_left hq_lt (pow_pos hp_pos (n - 1))
          have hrew : (p : ℚ) ^ (n - 1) * ((2 : ℚ) / (p : ℚ) ^ n) = (2 : ℚ) / (p : ℚ) := by
            have hpn : (p : ℚ) ^ n = (p : ℚ) ^ (n - 1) * (p : ℚ) := by
              rw [← pow_succ, show n - 1 + 1 = n by omega]
            rw [hpn]; field_simp [pow_ne_zero (n - 1) hp_pos.ne', hp_pos.ne']
          linarith
        have hmul_ne : (p : ℚ) ^ (n - 1) * q ≠ (1 : ℚ) / (p : ℚ) := by
          intro h
          apply hq_ne
          have hpn : (p : ℚ) ^ n = (p : ℚ) ^ (n - 1) * (p : ℚ) := by
            rw [← pow_succ, show n - 1 + 1 = n by omega]
          have h1 := congrArg (· / (p : ℚ) ^ (n - 1)) h
          rw [mul_div_cancel_left₀ q (pow_pos hp_pos (n - 1)).ne', hdiv_pow] at h1
          exact h1
        have h0 := hvan_z ((p : ℚ) ^ (n - 1) * q) hmul_lt hmul_ne
        rw [hahn_coeff_pow_prime_iter p (n - 1) g.1,
          mul_div_cancel_left₀ q (pow_pos hp_pos (n - 1)).ne'] at h0
        exact h0
      -- Write `g.1 = single (1/p^n) c + u` with `supp(u) ≥ 2/p^n`, expand `g.1 ^ (p^n - 1)` mod `t`!
      let u : HSeries p := g.1 - HahnSeries.single ((1 : ℚ) / (p : ℚ) ^ n) c
      have hu_ge : ∀ q ∈ u.support, (2 : ℚ) / (p : ℚ) ^ n ≤ q := by
        intro q hq; by_contra hlt; push Not at hlt
        rw [mem_supp] at hq; apply hq; dsimp only [u]
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_single]
        by_cases hq1 : q = (1 : ℚ) / (p : ℚ) ^ n
        · subst hq1; simp [c]
        · rw [ite_eq_right hq1, sub_zero]; exact hvan_g q hlt hq1
      have hg_eq : g.1 = u + HahnSeries.single ((1 : ℚ) / (p : ℚ) ^ n) c := by dsimp only [u]; ring
      have hpn_ge1 : 1 ≤ p ^ n := Nat.one_le_pow n p (Fact.out : p.Prime).pos
      have hexp : g.1 ^ (p ^ n - 1) = ∑ j ∈ Finset.range (p ^ n),
          (HahnSeries.single ((1 : ℚ) / (p : ℚ) ^ n) c) ^ (p ^ n - 1 - j) * u ^ j *
            ((p ^ n - 1).choose j : HSeries p) := by
        rw [hg_eq, add_pow, show p ^ n - 1 + 1 = p ^ n by omega]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [← mkR1_pow p g.2 (p ^ n - 1), topEndR1, mkR1_eq_iff]
      intro q hq
      rw [hexp, HahnSeries.coeff_sum, Finset.sum_eq_single 0]
      · rw [Nat.sub_zero, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, mul_one,
          HahnSeries.single_pow, nsmul_eq_mul, zmod_pow_prime_pow_sub_one hc_ne hn]
        have hexp1 : ((p ^ n - 1 : ℕ) : ℚ) * ((1 : ℚ) / (p : ℚ) ^ n) = 1 - (1 : ℚ) / (p : ℚ) ^ n := by
          rw [Nat.cast_sub hpn_ge1]; push_cast; field_simp [hpn_pos.ne']
        rw [hexp1]
      · intro j hj hj0
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have hj_le : j ≤ p ^ n - 1 := by have := Finset.mem_range.mp hj; omega
        by_contra hne
        have hnat_cast : (((p ^ n - 1).choose j : ℕ) : HSeries p) =
            HahnSeries.single (0 : ℚ) (((p ^ n - 1).choose j : ℕ) : ZMod p) := by
          rw [← HahnSeries.C_apply, map_natCast]
        rw [hnat_cast, mul_comm _ (HahnSeries.single (0 : ℚ) _), ← mul_assoc,
          HahnSeries.single_pow, nsmul_eq_mul, HahnSeries.single_mul_single, zero_add,
          HahnSeries.coeff_single_mul] at hne
        have hge_j := support_pow_ge hu_ge j _ (mem_supp.mpr (right_ne_zero_of_mul hne))
        have hcast : ((p ^ n - 1 - j : ℕ) : ℚ) = (p : ℚ) ^ n - 1 - (j : ℚ) := by
          rw [Nat.cast_sub hj_le, Nat.cast_sub hpn_ge1]; push_cast; ring
        rw [hcast] at hge_j
        have h1 : ((p : ℚ) ^ n - 1 - (j : ℚ)) * ((1 : ℚ) / (p : ℚ) ^ n) +
            (j : ℚ) * ((2 : ℚ) / (p : ℚ) ^ n) = ((p : ℚ) ^ n - 1 + (j : ℚ)) / (p : ℚ) ^ n := by
          field_simp [hpn_pos.ne']; ring
        have hj_rat : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj1
        have hge1 : (1 : ℚ) ≤ ((p : ℚ) ^ n - 1 + (j : ℚ)) / (p : ℚ) ^ n := by
          rw [le_div_iff₀ hpn_pos]; linarith
        linarith
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Equivalent two-variable formulation of `R1_top_end_beta_definable`:
`x = t^{1 - 1/p^n} ↔ ∃ y z, z^(p - 1) = β ∧ y^(p^(n - 1)) = z ∧ x = y^(p^n - 1)`. -/
theorem R1_top_end_beta_definable_two_var (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (x : R1Quot p) :
    x = topEndR1 p n ↔
    ∃ y z : R1Quot p, z ^ (p - 1) = betaR1 p ∧ y ^ (p ^ (n - 1)) = z ∧ x = y ^ (p ^ n - 1) := by
  rw [R1_top_end_beta_definable p hn]
  have hpow_fact : p ^ n - p ^ (n - 1) = p ^ (n - 1) * (p - 1) := by
    have h1 : p ^ n = p ^ (n - 1) * p := by rw [← pow_succ, show n - 1 + 1 = n by omega]
    rw [h1, Nat.mul_sub_left_distrib, mul_one]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, y ^ (p ^ (n - 1)), ?_, rfl, rfl⟩
    rw [← pow_mul, ← hpow_fact]; exact hy
  · rintro ⟨y, z, hz, rfl, rfl⟩
    refine ⟨y, ?_, rfl⟩
    rw [hpow_fact, pow_mul]; exact hz

/-- **TARGET 1A — THEOREM 1.3 (Top-End Rigidity for ALL Ring Endomorphisms & Automorphisms Fixing $\beta$):**
Every ring homomorphism $\sigma : R_1 \to R_1$ fixing $\beta = t^{1 - 1/p}$ fixes EVERY top-end
monomial $t^{1 - 1/p^n}$ ($n \ge 1$) pointwise! -/
theorem R1_hom_fixing_beta_fixes_top_end (p : ℕ) [Fact p.Prime]
    (σ : R1Quot p →+* R1Quot p) (hβ : σ (betaR1 p) = betaR1 p) {n : ℕ} (hn : 1 ≤ n) :
    σ (topEndR1 p n) = topEndR1 p n := by
  obtain ⟨y, hy_beta, hy_eq⟩ := (R1_top_end_beta_definable p hn (topEndR1 p n)).mp rfl
  rw [R1_top_end_beta_definable p hn]
  refine ⟨σ y, ?_, ?_⟩
  · rw [← map_pow, hy_beta, hβ]
  · rw [← map_pow, ← hy_eq]

/-- Automorphism specialization of `R1_hom_fixing_beta_fixes_top_end` (`σ ∈ Aut_ring(R_1 / β)`). -/
theorem R1_aut_fixing_beta_fixes_top_end (p : ℕ) [Fact p.Prime]
    (σ : R1Quot p ≃+* R1Quot p) (hβ : σ (betaR1 p) = betaR1 p) {n : ℕ} (hn : 1 ≤ n) :
    σ (topEndR1 p n) = topEndR1 p n :=
  R1_hom_fixing_beta_fixes_top_end p σ.toRingHom hβ hn

private theorem nottAut_mkScalar (p : ℕ) [Fact p.Prime] {F : ℕ → ZMod p}
    (hF0 : F 0 = 0) (hF1 : F 1 = 1) (c : ZMod p) :
    nottAut p F hF0 hF1 (mkScalar p c) = mkScalar p c :=
  nottHom_mkScalar p hF0 c

/-- Helper: elementary single-shift Nottingham series $F_d(t) = t + t^{1 + d}$ ($d \ge 1$). -/
def shiftSeries (p d : ℕ) (j : ℕ) : ZMod p :=
  if j = 1 then 1 else if j = 1 + d then 1 else 0

theorem shiftSeries_inGN (p N d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) (hdvd : p ^ N ∣ d) :
    InGN p N (shiftSeries p d) := by
  refine ⟨by unfold shiftSeries; simp [show (0 : ℕ) ≠ 1 + d by omega],
    by unfold shiftSeries; simp, fun j hj => ?_⟩
  unfold shiftSeries at hj
  by_cases hj1 : j = 1
  · exact ⟨0, by omega⟩
  · rw [ite_eq_right hj1] at hj
    split_ifs at hj with hjd
    · obtain ⟨r, hr⟩ := hdvd
      exact ⟨r, by rw [hjd, hr, mul_comm]⟩
    · exact (hj rfl).elim

/-- Action of `shiftSeries p d` on any reduced monomial $t^{1 - m/p^n}$ ($1 \le m < p^n$, $p \nmid m$):
- If $d \ge m$, it fixes $t^{1 - m/p^n}$ identically;
- If $d < m$ and $2 d \ge m$, it shifts $t^{1 - m/p^n}$ by the SINGLE monomial
  $(-m) \cdot t^{1 - (m - d)/p^n}$! -/
theorem nottAut_shiftSeries_monom (p : ℕ) [Fact p.Prime] {d m n : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hmlt : m < p ^ n) :
    let q : ℚ := 1 - (m : ℚ) / (p : ℚ) ^ n
    let hq0 : 0 ≤ q := by
      have hp : (0 : ℚ) < (p : ℚ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
      have : (m : ℚ) / (p : ℚ) ^ n < 1 := (div_lt_one hp).mpr (by exact_mod_cast hmlt)
      linarith
    let hqp : IsZInvP p q := isZInvP_sub (isZInvP_one p) ⟨m, n, by simp⟩
    let F := shiftSeries p d
    (m ≤ d → nottAut p F (shiftSeries_inGN p 0 d hd (one_dvd d)).1
        (shiftSeries_inGN p 0 d hd (one_dvd d)).2.1 (monomR1 p q hq0 hqp) = monomR1 p q hq0 hqp) ∧
    (d < m → m ≤ 2 * d →
      nottAut p F (shiftSeries_inGN p 0 d hd (one_dvd d)).1
        (shiftSeries_inGN p 0 d hd (one_dvd d)).2.1 (monomR1 p q hq0 hqp) - monomR1 p q hq0 hqp =
      mkScalar p (-(m : ZMod p)) *
        monomR1 p (1 - ((m - d : ℕ) : ℚ) / (p : ℚ) ^ n) (by
          have hp : (0 : ℚ) < (p : ℚ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
          have : ((m - d : ℕ) : ℚ) / (p : ℚ) ^ n < 1 := (div_lt_one hp).mpr (by exact_mod_cast (by omega : m - d < p ^ n))
          linarith) (isZInvP_sub (isZInvP_one p) ⟨((m - d : ℕ) : ℤ), n, by simp⟩)) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn_pos : (0 : ℚ) < (p : ℚ) ^ n := pow_pos hp_pos n
  have h1_lt_pn : 1 < p ^ n := by omega
  intro q hq0 hqp F
  let a : ℕ := p ^ n - m
  have ha_eq : q = (a : ℚ) / (p : ℚ) ^ n := by
    dsimp only [q, a]
    rw [Nat.cast_sub hmlt.le]; push_cast; field_simp [hpn_pos.ne']
  have hmon_apply : nottAut p F (shiftSeries_inGN p 0 d hd (one_dvd d)).1
      (shiftSeries_inGN p 0 d hd (one_dvd d)).2.1 (monomR1 p q hq0 hqp) =
      mkR1 p ((nottRoot p F n) ^ a) (inR1_pow (nottRoot_inR1 p F n) a) := by
    have hnm : nottMonom p F q = (mkR1 p (nottRoot p F n) (nottRoot_inR1 p F n)) ^ a := by
      rw [ha_eq, nottMonom_eq_pow]
    rw [nottAut_apply, monomR1, nottHom_mkR1_single p _ hq0 hqp 1, mkScalar_one, one_mul, hnm, ← mkR1_pow]
  -- Compute `nottRoot p F n` explicitly!
  have hroot_cases : nottRoot p F n =
      if 1 + d < p ^ n then tQ p (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ n) + tQ p (1 / (p : ℚ) ^ n)
      else tQ p (1 / (p : ℚ) ^ n) := by
    unfold nottRoot
    split_ifs with hlt
    · have hP : polyTrunc F (p ^ n) = Polynomial.X ^ (1 + d) + Polynomial.X := by
        ext j; rw [polyTrunc_coeff, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_X_pow]
        dsimp only [F, shiftSeries]
        split_ifs <;> first | omega | simp
      rw [hP, map_add, map_pow]
      have hX : evalTpow p n Polynomial.X = tQ p (1 / (p : ℚ) ^ n) := by simp [evalTpow]
      rw [hX, HahnSeries.single_pow, nsmul_eq_mul, one_pow, mul_one_div]
    · have hP : polyTrunc F (p ^ n) = Polynomial.X := by
        ext j; rw [polyTrunc_coeff, Polynomial.coeff_X]
        dsimp only [F, shiftSeries]
        by_cases hj1 : j = 1
        · subst hj1; simp [h1_lt_pn]
        · rw [ite_eq_right (Ne.symm hj1)]
          split_ifs with hjlt hjd
          · omega
          · rfl
          · rfl
      rw [hP]; simp [evalTpow]
  constructor
  · intro hmd
    rw [hmon_apply, monomR1, mkR1_eq_iff]
    by_cases hlt : 1 + d < p ^ n
    · rw [hroot_cases, ite_eq_left hlt, add_pow]
      intro x hx
      rw [HahnSeries.coeff_sum, Finset.sum_eq_single 0]
      · rw [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
          HahnSeries.single_pow, nsmul_eq_mul, one_pow, mul_one_div, ← ha_eq]
      · intro j hj hj0
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have hj_le : j ≤ a := by have := Finset.mem_range.mp hj; omega
        have hnat_cast : ((a.choose j : ℕ) : HSeries p) = HahnSeries.single (0 : ℚ) ((a.choose j : ℕ) : ZMod p) := by
          rw [← HahnSeries.C_apply, map_natCast]
        rw [hnat_cast, HahnSeries.single_pow, HahnSeries.single_pow, nsmul_eq_mul, nsmul_eq_mul,
          one_pow, one_pow, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
          one_mul, one_mul, add_zero, HahnSeries.coeff_single, ite_eq_right]
        have hexp_ge1 : (1 : ℚ) ≤ (j : ℚ) * (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ n) + ((a - j : ℕ) : ℚ) * (1 / (p : ℚ) ^ n) := by
          have h1 : (j : ℚ) * (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ n) + ((a - j : ℕ) : ℚ) * (1 / (p : ℚ) ^ n) =
              ((a + j * d : ℕ) : ℚ) / (p : ℚ) ^ n := by
            rw [Nat.cast_sub hj_le]; push_cast; field_simp [hpn_pos.ne']; ring
          rw [h1, one_le_div hpn_pos]
          have hnat_ge : p ^ n ≤ a + j * d := by
            have hjd : d ≤ j * d := Nat.le_mul_of_pos_left d hj1
            dsimp only [a]; omega
          exact_mod_cast hnat_ge
        linarith
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ a)) hnot
    · rw [hroot_cases, ite_eq_right hlt, HahnSeries.single_pow, nsmul_eq_mul, one_pow,
        mul_one_div, ← ha_eq]
      exact truncEq_refl _
  · intro hdm hm2d
    have hlt : 1 + d < p ^ n := by omega
    rw [hmon_apply, monomR1, monomR1, mkScalar, ← mkR1_mul]
    have hsub_mk : mkR1 p ((nottRoot p F n) ^ a) (inR1_pow (nottRoot_inR1 p F n) a) -
        mkR1 p (tQ p q) (inR1_single hq0 hqp 1) =
        mkR1 p ((nottRoot p F n) ^ a - tQ p q) (inR1_sub (inR1_pow (nottRoot_inR1 p F n) a) (inR1_single hq0 hqp 1)) := rfl
    rw [hsub_mk, mkR1_eq_iff, hroot_cases, ite_eq_left hlt, add_pow]
    have ha_zmod : (a : ZMod p) = -(m : ZMod p) := by
      have h1 : a + m = p ^ n := by dsimp only [a]; omega
      have h2 : (a : ZMod p) + (m : ZMod p) = 0 := by
        rw [← Nat.cast_add, h1, Nat.cast_pow, ZMod.natCast_self, zero_pow (by omega)]
      exact eq_neg_of_add_eq_zero_left h2
    have hq_shift : (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ n) + ((a - 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ n) =
        1 - ((m - d : ℕ) : ℚ) / (p : ℚ) ^ n := by
      have ha1 : 1 ≤ a := by dsimp only [a]; omega
      rw [Nat.cast_sub ha1, Nat.cast_sub hdm.le]
      dsimp only [a]; rw [Nat.cast_sub hmlt.le]; push_cast
      field_simp [hpn_pos.ne']; ring
    intro x hx
    rw [HahnSeries.coeff_sub, HahnSeries.single_mul_single, zero_add, mul_one]
    have hsplit : ∑ j ∈ Finset.range (a + 1),
        (tQ p (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ n)) ^ j * (tQ p (1 / (p : ℚ) ^ n)) ^ (a - j) * (a.choose j : HSeries p) =
        tQ p q + HahnSeries.single (1 - ((m - d : ℕ) : ℚ) / (p : ℚ) ^ n) (-(m : ZMod p)) +
        ∑ j ∈ Finset.Ico 2 (a + 1),
          (tQ p (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ n)) ^ j * (tQ p (1 / (p : ℚ) ^ n)) ^ (a - j) * (a.choose j : HSeries p) := by
      have ha1 : 1 ≤ a := by dsimp only [a]; omega
      have hrange : Finset.range (a + 1) = insert 0 (insert 1 (Finset.Ico 2 (a + 1))) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h0 : (tQ p (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ n)) ^ 0 * (tQ p (1 / (p : ℚ) ^ n)) ^ (a - 0) * (a.choose 0 : HSeries p) = tQ p q := by
        rw [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
          HahnSeries.single_pow, nsmul_eq_mul, one_pow, mul_one_div, ← ha_eq]
      have h1 : (tQ p (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ n)) ^ 1 * (tQ p (1 / (p : ℚ) ^ n)) ^ (a - 1) * (a.choose 1 : HSeries p) =
          HahnSeries.single (1 - ((m - d : ℕ) : ℚ) / (p : ℚ) ^ n) (-(m : ZMod p)) := by
        rw [pow_one, Nat.choose_one_right, HahnSeries.single_pow, nsmul_eq_mul, one_pow]
        have hnat_cast : ((a : ℕ) : HSeries p) = HahnSeries.single (0 : ℚ) (a : ZMod p) := by
          rw [← HahnSeries.C_apply, map_natCast]
        rw [hnat_cast, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
          one_mul, one_mul, add_zero, hq_shift, ha_zmod]
      rw [h0, h1]; ring
    rw [hsplit, HahnSeries.coeff_add, HahnSeries.coeff_add]
    have hhi0 : (∑ j ∈ Finset.Ico 2 (a + 1),
        (tQ p (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ n)) ^ j * (tQ p (1 / (p : ℚ) ^ n)) ^ (a - j) * (a.choose j : HSeries p)).coeff x = 0 := by
      rw [HahnSeries.coeff_sum]
      apply Finset.sum_eq_zero; intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
      have hj_le : j ≤ a := by have := (Finset.mem_Ico.mp hj).2; omega
      have hnat_cast : ((a.choose j : ℕ) : HSeries p) = HahnSeries.single (0 : ℚ) ((a.choose j : ℕ) : ZMod p) := by
        rw [← HahnSeries.C_apply, map_natCast]
      rw [hnat_cast, HahnSeries.single_pow, HahnSeries.single_pow, nsmul_eq_mul, nsmul_eq_mul,
        one_pow, one_pow, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
        one_mul, one_mul, add_zero, HahnSeries.coeff_single, ite_eq_right]
      have hexp_ge1 : (1 : ℚ) ≤ (j : ℚ) * (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ n) + ((a - j : ℕ) : ℚ) * (1 / (p : ℚ) ^ n) := by
        have h1 : (j : ℚ) * (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ n) + ((a - j : ℕ) : ℚ) * (1 / (p : ℚ) ^ n) =
            ((a + j * d : ℕ) : ℚ) / (p : ℚ) ^ n := by
          rw [Nat.cast_sub hj_le]; push_cast; field_simp [hpn_pos.ne']; ring
        rw [h1, one_le_div hpn_pos]
        have hnat_ge : p ^ n ≤ a + j * d := by
          have h2d : 2 * d ≤ j * d := Nat.mul_le_mul_right d hj2
          dsimp only [a]; omega
        exact_mod_cast hnat_ge
      linarith
    rw [hhi0, add_zero]; ring

/-- Any $F \in G_N$ ($N \ge 0$) fixes EVERY monomial $t^{1 - m/p^n}$ with $1 \le m \le p^N$ ($m < p^n$). -/
theorem nottAut_GN_fixes_monom_of_le (p : ℕ) [Fact p.Prime] {N m n : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ p ^ N) (hmlt : m < p ^ n)
    {F : ℕ → ZMod p} (hF : InGN p N F) :
    let q : ℚ := 1 - (m : ℚ) / (p : ℚ) ^ n
    let hq0 : 0 ≤ q := by
      have hp : (0 : ℚ) < (p : ℚ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
      have : (m : ℚ) / (p : ℚ) ^ n < 1 := (div_lt_one hp).mpr (by exact_mod_cast hmlt)
      linarith
    let hqp : IsZInvP p q := isZInvP_sub (isZInvP_one p) ⟨m, n, by simp⟩
    nottAut p F hF.1 hF.2.1 (monomR1 p q hq0 hqp) = monomR1 p q hq0 hqp := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn_pos : (0 : ℚ) < (p : ℚ) ^ n := pow_pos hp_pos n
  have h1_lt_pn : 1 < p ^ n := by omega
  intro q hq0 hqp
  let a : ℕ := p ^ n - m
  have ha_eq : q = (a : ℚ) / (p : ℚ) ^ n := by
    dsimp only [q, a]
    rw [Nat.cast_sub hmlt.le]; push_cast; field_simp [hpn_pos.ne']
  have hnm : nottMonom p F q = (mkR1 p (nottRoot p F n) (nottRoot_inR1 p F n)) ^ a := by
    rw [ha_eq, nottMonom_eq_pow]
  rw [nottAut_apply, monomR1, nottHom_mkR1_single p _ hq0 hqp 1, mkScalar_one, one_mul, hnm,
    ← mkR1_pow, mkR1_eq_iff]
  -- Write `nottRoot p F n = u + t^{1/p^n}` where every exponent in `u.support` is `≥ (1 + p^N) / p^n`!
  let u : HSeries p := nottRoot p F n - tQ p (1 / (p : ℚ) ^ n)
  have hu_ge : ∀ x ∈ u.support, ((1 + p ^ N : ℕ) : ℚ) / (p : ℚ) ^ n ≤ x := by
    intro x hx
    have hx_root : x ∈ (nottRoot p F n).support ∧ x ≠ 1 / (p : ℚ) ^ n := by
      dsimp only [u] at hx; rw [mem_supp, HahnSeries.coeff_sub, HahnSeries.coeff_single] at hx
      by_cases hx1 : x = 1 / (p : ℚ) ^ n
      · subst hx1; rw [ite_eq_left rfl] at hx
        have hroot1 : (nottRoot p F n).coeff (1 / (p : ℚ) ^ n) = 1 := by
          rw [nottRoot, show (1 : ℚ) / (p : ℚ) ^ n = ((1 : ℕ) : ℚ) / (p : ℚ) ^ n by simp,
            evalTpow_coeff_div, polyTrunc_coeff, ite_eq_left h1_lt_pn, hF.2.1]
        rw [hroot1, sub_self] at hx; exact (hx rfl).elim
      · rw [ite_eq_right hx1, sub_zero] at hx; exact ⟨mem_supp.mpr hx, hx1⟩
    obtain ⟨j, rfl, hj_ne⟩ := evalTpow_support_subset p n _ hx_root.1
    rw [polyTrunc_coeff] at hj_ne
    split_ifs at hj_ne with hjlt
    · obtain ⟨r, hr⟩ := hF.2.2 j hj_ne
      have hr1 : 1 ≤ r := by
        by_contra h0; have hr0 : r = 0 := by omega
        subst hr0; simp at hr; subst hr
        exact hx_root.2 (by simp)
      have hj_ge : 1 + p ^ N ≤ j := by
        have : p ^ N ≤ r * p ^ N := Nat.le_mul_of_pos_left (p ^ N) hr1
        omega
      exact div_le_div_of_nonneg_right (by exact_mod_cast hj_ge) hpn_pos.le
    · exact (hj_ne rfl).elim
  have hroot_eq : nottRoot p F n = u + tQ p (1 / (p : ℚ) ^ n) := by dsimp only [u]; ring
  rw [hroot_eq, add_pow]
  intro x hx
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single 0]
  · rw [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
      HahnSeries.single_pow, nsmul_eq_mul, one_pow, mul_one_div, ← ha_eq]
  · intro j hj hj0
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    have hj_le : j ≤ a := by have := Finset.mem_range.mp hj; omega
    by_contra hne
    have hnat_cast : ((a.choose j : ℕ) : HSeries p) = HahnSeries.single (0 : ℚ) ((a.choose j : ℕ) : ZMod p) := by
      rw [← HahnSeries.C_apply, map_natCast]
    have hrew : u ^ j * (tQ p (1 / (p : ℚ) ^ n)) ^ (a - j) * (a.choose j : HSeries p) =
        HahnSeries.single (((a - j : ℕ) : ℚ) * (1 / (p : ℚ) ^ n)) ((a.choose j : ℕ) : ZMod p) * u ^ j := by
      rw [hnat_cast, HahnSeries.single_pow, nsmul_eq_mul, one_pow]
      calc u ^ j * HahnSeries.single (((a - j : ℕ) : ℚ) * (1 / (p : ℚ) ^ n)) 1 *
              HahnSeries.single (0 : ℚ) ((a.choose j : ℕ) : ZMod p)
          = (HahnSeries.single (((a - j : ℕ) : ℚ) * (1 / (p : ℚ) ^ n)) 1 *
              HahnSeries.single (0 : ℚ) ((a.choose j : ℕ) : ZMod p)) * u ^ j := by ring
        _ = HahnSeries.single (((a - j : ℕ) : ℚ) * (1 / (p : ℚ) ^ n)) ((a.choose j : ℕ) : ZMod p) * u ^ j := by
            rw [HahnSeries.single_mul_single, add_zero, one_mul]
    rw [hrew, HahnSeries.coeff_single_mul] at hne
    have hge_j := support_pow_ge hu_ge j _ (mem_supp.mpr (right_ne_zero_of_mul hne))
    have h1 : ((a - j : ℕ) : ℚ) * (1 / (p : ℚ) ^ n) + (j : ℚ) * (((1 + p ^ N : ℕ) : ℚ) / (p : ℚ) ^ n) =
        ((a + j * p ^ N : ℕ) : ℚ) / (p : ℚ) ^ n := by
      rw [Nat.cast_sub hj_le]; push_cast; field_simp [hpn_pos.ne']; ring
    have hnat_ge : p ^ n ≤ a + j * p ^ N := by
      have : p ^ N ≤ j * p ^ N := Nat.le_mul_of_pos_left (p ^ N) hj1
      dsimp only [a]; omega
    have hge1 : (1 : ℚ) ≤ ((a + j * p ^ N : ℕ) : ℚ) / (p : ℚ) ^ n := by
      rw [one_le_div hpn_pos]; exact_mod_cast hnat_ge
    linarith
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ a)) hnot

/-- **TARGET 1A — THEOREM 1.4 (Exact Swan-Conductor Threshold for $G_N$, ALL $N \ge 0$):**
For EVERY prime $p$, EVERY $N \ge 0$ (including $G_0 = N(\mathbb{F}_p)$!), EVERY $n \ge 1$, and
EVERY $m$ with $0 < m < p^n$ and $p \nmid m$:
$$G_N \text{ fixes } t^{1 - m/p^n} \;\Longleftrightarrow\; m \le p^N!$$ -/
theorem R1_GN_fixes_monom_iff (p : ℕ) [Fact p.Prime] (N : ℕ) {m n : ℕ}
    (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hmlt : m < p ^ n) (hndvd : ¬ p ∣ m) :
    let q : ℚ := 1 - (m : ℚ) / (p : ℚ) ^ n
    let hq0 : 0 ≤ q := by
      have hp : (0 : ℚ) < (p : ℚ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
      have : (m : ℚ) / (p : ℚ) ^ n < 1 := (div_lt_one hp).mpr (by exact_mod_cast hmlt)
      linarith
    let hqp : IsZInvP p q := isZInvP_sub (isZInvP_one p) ⟨m, n, by simp⟩
    (∀ F : ℕ → ZMod p, (hF : InGN p N F) →
      nottAut p F hF.1 hF.2.1 (monomR1 p q hq0 hqp) = monomR1 p q hq0 hqp) ↔
    m ≤ p ^ N := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn_pos : (0 : ℚ) < (p : ℚ) ^ n := pow_pos hp_pos n
  intro q hq0 hqp
  constructor
  · intro hfix
    by_contra hgt; push Not at hgt
    -- Choose `d := ((m - 1) / p^N) * p^N`: then `p^N ∣ d`, `1 ≤ d < m`, and `m ≤ 2 * d`!
    let d : ℕ := ((m - 1) / p ^ N) * p ^ N
    have hpN_pos : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
    have hq_pos : 1 ≤ (m - 1) / p ^ N := (Nat.le_div_iff_mul_le hpN_pos).mpr (by omega)
    have hd_ge : p ^ N ≤ d := Nat.le_mul_of_pos_left (p ^ N) hq_pos
    have hd_pos : 1 ≤ d := le_trans hpN_pos hd_ge
    have hd_lt : d < m := by
      have h1 : d ≤ m - 1 := Nat.div_mul_le_self (m - 1) (p ^ N)
      omega
    have hm_le_2d : m ≤ 2 * d := by
      have hmod : (m - 1) % p ^ N < p ^ N := Nat.mod_lt (m - 1) hpN_pos
      have hdiv_eq : d + (m - 1) % p ^ N = m - 1 := by
        dsimp only [d]; rw [mul_comm]; exact Nat.div_add_mod (m - 1) (p ^ N)
      omega
    have hF : InGN p N (shiftSeries p d) := shiftSeries_inGN p N d hd_pos (dvd_mul_left (p ^ N) _)
    have hshift := (nottAut_shiftSeries_monom p hd_pos hn hm1 hmlt).2 hd_lt hm_le_2d
    have heq := hfix (shiftSeries p d) hF
    rw [heq, sub_self] at hshift
    have hq'_lt1 : 1 - ((m - d : ℕ) : ℚ) / (p : ℚ) ^ n < 1 := by
      have : (0 : ℚ) < ((m - d : ℕ) : ℚ) / (p : ℚ) ^ n :=
        div_pos (by exact_mod_cast (by omega : 0 < m - d)) hpn_pos
      linarith
    have h0 := congrArg (r1Coeff p (1 - ((m - d : ℕ) : ℚ) / (p : ℚ) ^ n) hq'_lt1) hshift
    rw [r1Coeff_zero, mkScalar, monomR1, ← mkR1_mul, r1Coeff_mkR1,
      HahnSeries.single_mul_single, zero_add, mul_one, HahnSeries.coeff_single_same] at h0
    have hm_ne : (-(m : ZMod p)) ≠ 0 := by
      rw [neg_ne_zero]; intro hz
      exact hndvd ((ZMod.natCast_eq_zero_iff m p).mp hz)
    exact hm_ne h0.symm
  · intro hmN F hF
    exact nottAut_GN_fixes_monom_of_le p hm1 hmN hmlt hF

/-- **TARGET 1A — THEOREM 1.5 (Exact Fixed Ring $R_1^{G_N}$ for ALL $N \ge 0$):**
For EVERY prime $p$, EVERY $N \ge 0$, and EVERY $x \in R_1$:
$$(\forall F \in G_N,\; \sigma_F(x) = x) \;\Longleftrightarrow\;
\forall q \in (0, 1),\; \mathrm{r1Coeff}_q(x) \neq 0 \implies \exists m\, n,\; 1 \le m \le p^N \land m < p^n \land q = 1 - \frac{m}{p^n}.$$ -/
theorem R1_GN_fixed_ring_eq (p : ℕ) [Fact p.Prime] (N : ℕ) (x : R1Quot p) :
    (∀ F : ℕ → ZMod p, (hF : InGN p N F) → nottAut p F hF.1 hF.2.1 x = x) ↔
    (∀ q : ℚ, 0 < q → (hq1 : q < 1) → r1Coeff p q hq1 x ≠ 0 →
      ∃ m n : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ m ≤ p ^ N ∧ m < p ^ n ∧ ¬ p ∣ m ∧
        q = 1 - (m : ℚ) / (p : ℚ) ^ n) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpN_pos : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  induction x using Quotient.inductionOn' with
  | h f =>
    have hmk_q : Quotient.mk'' f = mkR1 p f.1 f.2 := rfl
    rw [hmk_q]
    classical
    -- Express `mkR1 p f.1 f.2 = ∑ q ∈ S_lt, mkScalar (f.1.coeff q) * monomR1 q` where `S_lt = f.support ∩ [0, 1)`:
    let S := f.2.2.toFinset.filter (fun q => q < 1)
    have hf_decomp : mkR1 p f.1 f.2 =
        ∑ q ∈ S, if h : q ∈ S then
          mkScalar p (f.1.coeff q) * monomR1 p q
            (f.2.1 q (f.2.2.mem_toFinset.mp (Finset.mem_filter.mp h).1)).1
            (f.2.1 q (f.2.2.mem_toFinset.mp (Finset.mem_filter.mp h).1)).2
        else 0 := by
      have hsum_eq : TruncEq f.1 (∑ q ∈ S, HahnSeries.single q (f.1.coeff q)) := by
        intro y hy
        rw [HahnSeries.coeff_sum]
        by_cases hyS : y ∈ S
        · rw [Finset.sum_eq_single y]
          · rw [HahnSeries.coeff_single_same]
          · intro q _ hqy; rw [HahnSeries.coeff_single, ite_eq_right hqy.symm]
          · intro hnot; exact absurd hyS hnot
        · have hy0 : f.1.coeff y = 0 := by
            by_contra hne
            exact hyS (Finset.mem_filter.mpr ⟨f.2.2.mem_toFinset.mpr (mem_supp.mpr hne), hy⟩)
          rw [hy0]; symm; apply Finset.sum_eq_zero; intro q hq
          rw [HahnSeries.coeff_single, ite_eq_right]
          intro heq; subst heq; exact hyS hq
      have hterm_in : ∀ q ∈ S, InR1 p (HahnSeries.single q (f.1.coeff q)) := fun q hq =>
        inR1_single (f.2.1 q (f.2.2.mem_toFinset.mp (Finset.mem_filter.mp hq).1)).1
          (f.2.1 q (f.2.2.mem_toFinset.mp (Finset.mem_filter.mp hq).1)).2 _
      have h1 := mkR1_sum p S (fun q => HahnSeries.single q (f.1.coeff q)) hterm_in
      rw [(mkR1_eq_iff p f.2 (inR1_sum S _ hterm_in)).mpr hsum_eq, h1]
      apply Finset.sum_congr rfl; intro q hq
      rw [dite_eq_left hq, dite_eq_left hq, mkScalar, monomR1, ← mkR1_mul, mkR1_eq_iff,
        HahnSeries.single_mul_single, zero_add, mul_one]
      exact truncEq_refl _
    constructor
    · intro hfix q hq0 hq1 hne
      -- Every `q ∈ S_pos` has a unique reduced Swan representation `(m(q), n(q))`!
      let S_pos := S.filter (fun y => 0 < y)
      have hrep_of : ∀ y ∈ S_pos, ∃ m n : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ m < p ^ n ∧ ¬ p ∣ m ∧
          y = 1 - (m : ℚ) / (p : ℚ) ^ n := fun y hy =>
        exists_swan_rep (Finset.mem_filter.mp hy).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
          (f.2.1 y (f.2.2.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1)).2
      let mOf (y : ℚ) : ℕ := if h : y ∈ S_pos then Classical.choose (hrep_of y h) else 0
      let nOf (y : ℚ) : ℕ := if h : y ∈ S_pos then Classical.choose (Classical.choose_spec (hrep_of y h)) else 0
      have hmn_spec (y : ℚ) (hy : y ∈ S_pos) :
          1 ≤ nOf y ∧ 1 ≤ mOf y ∧ mOf y < p ^ (nOf y) ∧ ¬ p ∣ mOf y ∧
          y = 1 - (mOf y : ℚ) / (p : ℚ) ^ (nOf y) := by
        dsimp only [mOf, nOf]; simp only [hy, ↓reduceDIte]
        exact Classical.choose_spec (Classical.choose_spec (hrep_of y hy))
      -- Suppose for contradiction `S_bad := {y ∈ S_pos | p^N < mOf y}` is nonempty!
      have hq_in_pos : q ∈ S_pos :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨f.2.2.mem_toFinset.mpr (mem_supp.mpr hne), hq1⟩, hq0⟩
      obtain ⟨hnq, hmq1, hmqlt, hmqndvd, hqeq⟩ := hmn_spec q hq_in_pos
      suffices hmq_le : mOf q ≤ p ^ N by exact ⟨mOf q, nOf q, hnq, hmq1, hmq_le, hmqlt, hmqndvd, hqeq⟩
      by_contra hbad_q; push Not at hbad_q
      let S_bad := S_pos.filter (fun y => p ^ N < mOf y)
      have hSbad_ne : S_bad.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq_in_pos, hbad_q⟩⟩
      -- Pick `q_max ∈ S_bad` maximizing `mOf`!
      obtain ⟨q_max, hqmax_mem, hqmax_max⟩ := Finset.exists_max_image S_bad mOf hSbad_ne
      let M_max : ℕ := mOf q_max
      have hM_gt : p ^ N < M_max := (Finset.mem_filter.mp hqmax_mem).2
      have hqmax_pos : q_max ∈ S_pos := (Finset.mem_filter.mp hqmax_mem).1
      -- Pick `d := ((M_max - 1) / p^N) * p^N`: then `p^N ∣ d`, `p^N ≤ d < M_max`, `M_max ≤ 2 * d`!
      let d : ℕ := ((M_max - 1) / p ^ N) * p ^ N
      have hq_div_pos : 1 ≤ (M_max - 1) / p ^ N := (Nat.le_div_iff_mul_le hpN_pos).mpr (by omega)
      have hd_ge : p ^ N ≤ d := Nat.le_mul_of_pos_left (p ^ N) hq_div_pos
      have hd_pos : 1 ≤ d := le_trans hpN_pos hd_ge
      have hd_lt : d < M_max := by
        have h1 : d ≤ M_max - 1 := Nat.div_mul_le_self (M_max - 1) (p ^ N)
        omega
      have hM_le_2d : M_max ≤ 2 * d := by
        have hmod : (M_max - 1) % p ^ N < p ^ N := Nat.mod_lt (M_max - 1) hpN_pos
        have hdiv_eq : d + (M_max - 1) % p ^ N = M_max - 1 := by
          dsimp only [d]; rw [mul_comm]; exact Nat.div_add_mod (M_max - 1) (p ^ N)
        omega
      -- Apply `F := shiftSeries p d ∈ G_N` to `mkR1 p f.1 f.2`!
      let F := shiftSeries p d
      have hF : InGN p N F := shiftSeries_inGN p N d hd_pos (dvd_mul_left (p ^ N) _)
      have hdiff0 : nottAut p F hF.1 hF.2.1 (mkR1 p f.1 f.2) - mkR1 p f.1 f.2 = 0 := by
        rw [hfix F hF, sub_self]
      -- Compute `nottAut F (mkR1 f) - mkR1 f` term-by-term over `S`!
      have hdiff_sum : nottAut p F hF.1 hF.2.1 (mkR1 p f.1 f.2) - mkR1 p f.1 f.2 =
          ∑ y ∈ S, if h : y ∈ S then
            mkScalar p (f.1.coeff y) *
              (nottAut p F hF.1 hF.2.1 (monomR1 p y
                (f.2.1 y (f.2.2.mem_toFinset.mp (Finset.mem_filter.mp h).1)).1
                (f.2.1 y (f.2.2.mem_toFinset.mp (Finset.mem_filter.mp h).1)).2) -
               monomR1 p y
                (f.2.1 y (f.2.2.mem_toFinset.mp (Finset.mem_filter.mp h).1)).1
                (f.2.1 y (f.2.2.mem_toFinset.mp (Finset.mem_filter.mp h).1)).2)
          else 0 := by
        conv_lhs => rw [hf_decomp]
        rw [map_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro y hy
        rw [dite_eq_left hy, dite_eq_left hy, map_mul, nottAut_mkScalar, mul_sub]
      -- Evaluate coefficient at `q_tgt := 1 - (M_max - d) / p^(nOf q_max) < 1`!
      obtain ⟨hn_max, hm1_max, hmlt_max, hndvd_max, hqeq_max⟩ := hmn_spec q_max hqmax_pos
      let q_tgt : ℚ := 1 - ((M_max - d : ℕ) : ℚ) / (p : ℚ) ^ (nOf q_max)
      have hqtgt_lt1 : q_tgt < 1 := by
        have h1 : (0 : ℚ) < ((M_max - d : ℕ) : ℚ) / (p : ℚ) ^ (nOf q_max) :=
          div_pos (by exact_mod_cast (by omega : 0 < M_max - d)) (pow_pos hp_pos _)
        dsimp only [q_tgt]; linarith
      have hcoeff_sum : ∀ (T : Finset ℚ) (g : ℚ → R1Quot p),
          r1Coeff p q_tgt hqtgt_lt1 (∑ y ∈ T, g y) = ∑ y ∈ T, r1Coeff p q_tgt hqtgt_lt1 (g y) := by
        intro T g; induction T using Finset.induction_on with
        | empty => simp [r1Coeff_zero]
        | insert y T hy ih => rw [Finset.sum_insert hy, Finset.sum_insert hy, r1Coeff_add, ih]
      have h0 := congrArg (r1Coeff p q_tgt hqtgt_lt1) hdiff0
      rw [hdiff_sum, hcoeff_sum, r1Coeff_zero] at h0
      rw [Finset.sum_eq_single q_max] at h0
      · -- The `q_max` term equals `f.1.coeff q_max * (-(M_max : ZMod p)) ≠ 0`!
        have hqmax_S : q_max ∈ S := (Finset.mem_filter.mp hqmax_pos).1
        rw [dite_eq_left hqmax_S] at h0
        have hshift := (nottAut_shiftSeries_monom p hd_pos hn_max hm1_max hmlt_max).2 hd_lt hM_le_2d
        have hmon_eq : monomR1 p q_max
            (f.2.1 q_max (f.2.2.mem_toFinset.mp (Finset.mem_filter.mp hqmax_S).1)).1
            (f.2.1 q_max (f.2.2.mem_toFinset.mp (Finset.mem_filter.mp hqmax_S).1)).2 =
            monomR1 p (1 - (M_max : ℚ) / (p : ℚ) ^ (nOf q_max)) (by
              have h1 : (M_max : ℚ) / (p : ℚ) ^ (nOf q_max) < 1 :=
                (div_lt_one (pow_pos hp_pos _)).mpr (by exact_mod_cast hmlt_max)
              linarith) (isZInvP_sub (isZInvP_one p) ⟨M_max, nOf q_max, by simp⟩) := by
          unfold monomR1; rw [mkR1_eq_iff, ← hqeq_max]; exact truncEq_refl _
        rw [hmon_eq, hshift, ← mul_assoc, ← mkScalar_mul, mkScalar, monomR1, ← mkR1_mul,
          r1Coeff_mkR1, HahnSeries.single_mul_single, zero_add, mul_one, HahnSeries.coeff_single_same] at h0
        have hfqmax_ne : f.1.coeff q_max ≠ 0 :=
          mem_supp.mp (f.2.2.mem_toFinset.mp (Finset.mem_filter.mp hqmax_S).1)
        have hM_ne : (-(M_max : ZMod p)) ≠ 0 := by
          rw [neg_ne_zero]; intro hz; exact hndvd_max ((ZMod.natCast_eq_zero_iff M_max p).mp hz)
        exact mul_ne_zero hfqmax_ne hM_ne h0
      · -- Every OTHER `y ∈ S`, `y ≠ q_max` contributes ZERO to `r1Coeff p q_tgt`!
        intro y hy hy_ne
        rw [dite_eq_left hy]
        have hy_mem := f.2.2.mem_toFinset.mp (Finset.mem_filter.mp hy).1
        have hy_nn := (f.2.1 y hy_mem).1
        rcases eq_or_lt_of_le hy_nn with hy0 | hy_pos
        · -- `y = 0`: `monomR1 0 = 1` is fixed!
          have h1 : monomR1 p y hy_nn (f.2.1 y hy_mem).2 = 1 := by
            unfold monomR1; rw [← mkR1_one, mkR1_eq_iff, ← hy0]; exact truncEq_refl _
          rw [h1, map_one, sub_self, mul_zero, r1Coeff_zero]
        · have hy_pos_mem : y ∈ S_pos := Finset.mem_filter.mpr ⟨hy, hy_pos⟩
          obtain ⟨hny, hmy1, hmylt, hmyndvd, hyeq⟩ := hmn_spec y hy_pos_mem
          have hmon_eq : monomR1 p y hy_nn (f.2.1 y hy_mem).2 =
              monomR1 p (1 - (mOf y : ℚ) / (p : ℚ) ^ (nOf y)) (by
                have h1 : (mOf y : ℚ) / (p : ℚ) ^ (nOf y) < 1 :=
                  (div_lt_one (pow_pos hp_pos _)).mpr (by exact_mod_cast hmylt)
                linarith) (isZInvP_sub (isZInvP_one p) ⟨mOf y, nOf y, by simp⟩) := by
            unfold monomR1; rw [mkR1_eq_iff, ← hyeq]; exact truncEq_refl _
          rw [hmon_eq]
          by_cases hmd : mOf y ≤ d
          · rw [(nottAut_shiftSeries_monom p hd_pos hny hmy1 hmylt).1 hmd, sub_self, mul_zero, r1Coeff_zero]
          · push Not at hmd
            have hy_bad : y ∈ S_bad := Finset.mem_filter.mpr ⟨hy_pos_mem, lt_of_le_of_lt hd_ge hmd⟩
            have hmy_le_M : mOf y ≤ M_max := hqmax_max y hy_bad
            have hshift := (nottAut_shiftSeries_monom p hd_pos hny hmy1 hmylt).2 hmd (le_trans hmy_le_M hM_le_2d)
            rw [hshift, ← mul_assoc, ← mkScalar_mul, mkScalar, monomR1, ← mkR1_mul,
              r1Coeff_mkR1, HahnSeries.single_mul_single, zero_add, mul_one,
              HahnSeries.coeff_single, ite_eq_right]
            -- Prove `q_tgt ≠ 1 - (mOf y - d) / p^(nOf y)`!
            intro heq_tgt
            rcases eq_or_ne N 0 with rfl | hN_ne
            · -- `N = 0`: `d = M_max - 1`, so `d < mOf y ≤ M_max` forces `mOf y = M_max` and `mOf y - d = 1 = M_max - d`!
              have hd_eq : d = M_max - 1 := by dsimp only [d]; simp
              have hmy_eq : mOf y = M_max := by omega
              have h1 : (1 : ℚ) - (1 : ℚ) / (p : ℚ) ^ (nOf q_max) = 1 - (1 : ℚ) / (p : ℚ) ^ (nOf y) := by
                dsimp only [q_tgt] at heq_tgt
                rwa [show M_max - d = 1 by omega, show mOf y - d = 1 by omega, Nat.cast_one] at heq_tgt
              have ⟨_, hneq⟩ := swan_rep_unique (p := p) (m₁ := 1) (m₂ := 1) (n₁ := nOf q_max) (n₂ := nOf y)
                (Fact.out : p.Prime).not_dvd_one (Fact.out : p.Prime).not_dvd_one (by simpa using h1)
              apply hy_ne
              rw [hyeq, hqeq_max, hmy_eq, hneq]
            · -- `N ≥ 1`: `p ∣ p^N ∣ d`, so `p ∤ (M_max - d)` and `p ∤ (mOf y - d)`!
              have hp_dvd_d : p ∣ d := dvd_trans (dvd_pow_self p hN_ne) (dvd_mul_left (p ^ N) _)
              have hndvd_M : ¬ p ∣ M_max := hndvd_max
              have hnd1 : ¬ p ∣ (M_max - d) := fun h => hndvd_M (by
                rw [show M_max = (M_max - d) + d by omega]; exact dvd_add h hp_dvd_d)
              have hnd2 : ¬ p ∣ (mOf y - d) := fun h => hmyndvd (by
                rw [show mOf y = (mOf y - d) + d by omega]; exact dvd_add h hp_dvd_d)
              dsimp only [q_tgt] at heq_tgt
              have ⟨hmd_eq, hneq⟩ := swan_rep_unique hnd1 hnd2 heq_tgt
              have hmy_eq : mOf y = M_max := by omega
              apply hy_ne
              rw [hyeq, hqeq_max, hmy_eq, hneq]
      · intro hnot; exact absurd (Finset.mem_filter.mp hqmax_pos).1 hnot
    · -- Backward direction: every term of `f` on `[0, 1)` is either `q = 0` or `q = 1 - m / p^n` with `m ≤ p^N`!
      intro hsupp F hF
      conv_lhs => rw [hf_decomp]
      conv_rhs => rw [hf_decomp]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro y hy
      rw [dite_eq_left hy, map_mul, nottAut_mkScalar]
      congr 1
      have hy_mem := f.2.2.mem_toFinset.mp (Finset.mem_filter.mp hy).1
      have hy_lt1 := (Finset.mem_filter.mp hy).2
      have hy_nn := (f.2.1 y hy_mem).1
      rcases eq_or_lt_of_le hy_nn with hy0 | hy_pos
      · have h1 : monomR1 p y hy_nn (f.2.1 y hy_mem).2 = 1 := by
          unfold monomR1; rw [← mkR1_one, mkR1_eq_iff, ← hy0]; exact truncEq_refl _
        rw [h1, map_one]
      · obtain ⟨m, n, _, hm1, hmN, hmlt, _, hyeq⟩ := hsupp y hy_pos hy_lt1 (mem_supp.mp hy_mem)
        have hmon_eq : monomR1 p y hy_nn (f.2.1 y hy_mem).2 =
            monomR1 p (1 - (m : ℚ) / (p : ℚ) ^ n) (by
              have h1 : (m : ℚ) / (p : ℚ) ^ n < 1 :=
                (div_lt_one (pow_pos hp_pos _)).mpr (by exact_mod_cast hmlt)
              linarith) (isZInvP_sub (isZInvP_one p) ⟨m, n, by simp⟩) := by
          unfold monomR1; rw [mkR1_eq_iff, ← hyeq]; exact truncEq_refl _
        rw [hmon_eq]
        exact nottAut_GN_fixes_monom_of_le p hm1 hmN hmlt hF

/-- **TARGET 1A — COROLLARY 1.6 (Exact Fixed Ring Under the Full Nottingham Group $N(\mathbb{F}_p) = G_0$):**
$$R_1^{N(\mathbb{F}_p)} = \mathbb{F}_p \oplus \bigoplus_{n \ge 1} \mathbb{F}_p \cdot t^{1 - 1/p^n}.$$ -/
theorem R1_nottingham_fixed_ring_eq (p : ℕ) [Fact p.Prime] (x : R1Quot p) :
    (∀ F : ℕ → ZMod p, (hF0 : F 0 = 0) → (hF1 : F 1 = 1) → nottAut p F hF0 hF1 x = x) ↔
    (∀ q : ℚ, 0 < q → (hq1 : q < 1) → r1Coeff p q hq1 x ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ q = 1 - (1 : ℚ) / (p : ℚ) ^ n) := by
  have hGN0 : ∀ F : ℕ → ZMod p, InGN p 0 F ↔ F 0 = 0 ∧ F 1 = 1 := fun F => by
    unfold InGN; simp only [pow_zero, mul_one]
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · rintro ⟨h0, h1⟩
      refine ⟨h0, h1, fun j hj => ?_⟩
      have hj1 : 1 ≤ j := by
        by_contra hlt; have hj0 : j = 0 := by omega
        subst hj0; exact hj h0
      exact ⟨j - 1, by omega⟩
  have h0 := R1_GN_fixed_ring_eq p 0 x
  constructor
  · intro hfix q hq0 hq1 hne
    have h1 := h0.mp (fun F hF => hfix F hF.1 hF.2.1) q hq0 hq1 hne
    obtain ⟨m, n, hn1, hm1, hm_le, _, _, hqeq⟩ := h1
    rw [pow_zero] at hm_le
    have hm_eq : m = 1 := by omega
    subst hm_eq
    exact ⟨n, hn1, by simpa using hqeq⟩
  · intro hsupp F hF0 hF1
    have hF : InGN p 0 F := (hGN0 F).mpr ⟨hF0, hF1⟩
    refine h0.mpr (fun q hq0 hq1 hne => ?_) F hF
    obtain ⟨n, hn1, hqeq⟩ := hsupp q hq0 hq1 hne
    have h1lt : 1 < p ^ n := by
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      calc 1 < 2 := by omega
        _ ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn1
    exact ⟨1, n, hn1, le_rfl, by simp, h1lt, (Fact.out : p.Prime).not_dvd_one, by simpa using hqeq⟩

end TopEndRigidity

/-! ## Section 2: Target 1B — Subcritical Density & $k$-Fold Multiplier-Subspace Density -/

section SubcriticalAndKFoldDensity

/-- Helper: strict truncation of an `HSeries p` to exponents `< E`. -/
def truncLt {p : ℕ} (E : ℚ) (f : HSeries p) : HSeries p where
  coeff q := if q < E then f.coeff q else 0
  isPWO_support' := f.isPWO_support'.mono (fun q hq => by
    simp only [Function.mem_support, ne_eq] at hq ⊢
    split_ifs at hq with h
    · exact hq
    · exact (hq rfl).elim)

theorem truncLt_coeff {p : ℕ} (E : ℚ) (f : HSeries p) (q : ℚ) :
    (truncLt E f).coeff q = if q < E then f.coeff q else 0 := rfl

theorem inR1_truncLt {p : ℕ} {E : ℚ} {f : HSeries p} (hf : InR1 p f) :
    InR1 p (truncLt E f) := by
  have hsub : (truncLt E f).support ⊆ f.support := fun q hq => by
    rw [mem_supp, truncLt_coeff] at hq
    split_ifs at hq with h
    · exact mem_supp.mpr hq
    · exact (hq rfl).elim
  exact ⟨fun q hq => hf.1 q (hsub hq), hf.2.subset hsub⟩

/-- **TARGET 1B — THEOREM 2.1 (Subcritical Ideal Inclusion $\mathfrak{m}_{R_1}^{> E} \subseteq \mathrm{im}(\mathcal{A}_{t^{(p-1)B}})$):**
For EVERY prime $p$, EVERY $B \in (0, 1/p] \cap \mathbb{Z}[1/p]$ (with $E = p B$, $\alpha = (p - 1) B$),
every $c \in R_1$ supported strictly above $E$ lies in $\mathrm{im}(\mathcal{A}_{t^\alpha})$! -/
theorem R1_subcritical_ideal_subset_im (p : ℕ) [Fact p.Prime] {B : ℚ}
    (hB0 : 0 < B) (hBle : B ≤ (1 : ℚ) / (p : ℚ)) (hBp : IsZInvP p B)
    {c : HSeries p} (hc : InR1 p c)
    (hc_gt : ∀ q ∈ c.support, (p : ℚ) * B < q) :
    ∃ z : HSeries p, InR1 p z ∧
      TruncEq (asOp p (tQ p (((p : ℚ) - 1) * B)) z) c := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  set α : ℚ := ((p : ℚ) - 1) * B
  have hα0 : 0 < α := mul_pos hpm1_pos hB0
  have hα_le : α ≤ 1 - (1 : ℚ) / (p : ℚ) := by
    have h1 : ((p : ℚ) - 1) * ((1 : ℚ) / (p : ℚ)) = 1 - (1 : ℚ) / (p : ℚ) := by
      field_simp [hp_pos.ne']
    have h2 := mul_le_mul_of_nonneg_left hBle hpm1_pos.le
    linarith
  have hαp : IsZInvP p α := isZInvP_mul (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) hBp
  have hdiv : α / ((p : ℚ) - 1) = B := mul_div_cancel_left₀ B hpm1_pos.ne'
  rw [R1_single_crit_subcrit_iff p one_ne_zero hα0 hα_le hαp hc, hdiv]
  refine ⟨fun δ0 hlo _ => ?_, fun _ => ?_⟩
  · have hδ0_pos : 0 < δ0 := lt_trans hB0 hlo
    have hK0 : ∀ k : ℕ, 0 ≤ k → (truncOne c).coeff ((p : ℚ) * B - δ0 / (p : ℚ) ^ k) = 0 := by
      intro k _
      rw [truncOne_coeff]
      split_ifs with hlt
      · by_contra hne
        have hgt := hc_gt _ (mem_supp.mpr hne)
        have hpos : 0 < δ0 / (p : ℚ) ^ k := div_pos hδ0_pos (pow_pos hp_pos k)
        linarith
      · rfl
    rw [twistedRayInv_eq_sum_range p 1 hδ0_pos (inR1_truncOne hc).2 0 hK0]; simp
  · intro _
    by_contra hne; exact lt_irrefl _ (hc_gt _ (mem_supp.mpr hne))

/-- **TARGET 1B — THEOREM 2.2 (Subcritical Density $\mathrm{im}(\mathcal{A}_{t^{(p-1)B}}) + \mathfrak{m}_{R_1}^{> r} = R_1$):**
For EVERY prime $p$, EVERY $B \in (0, 1/p] \cap \mathbb{Z}[1/p]$ ($E = p B$, $\alpha = (p - 1) B$),
EVERY $f \in R_1$, and EVERY $r < E$:
there exist $z, w \in R_1$ with $\mathrm{supp}(w) \subset (r, 1)$ such that
$$\mathcal{A}_{t^{(p-1)B}}(z) + w \equiv f \pmod t!$$ -/
theorem R1_subcritical_dense (p : ℕ) [Fact p.Prime] {B : ℚ}
    (hB0 : 0 < B) (hBle : B ≤ (1 : ℚ) / (p : ℚ)) (hBp : IsZInvP p B)
    {f : HSeries p} (hf : InR1 p f) {r : ℚ} (hr : r < (p : ℚ) * B) :
    ∃ z w : HSeries p, InR1 p z ∧ InR1 p w ∧
      (∀ q ∈ w.support, r < q ∧ q < 1) ∧
      TruncEq (asOp p (tQ p (((p : ℚ) - 1) * B)) z + w) f := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  set E : ℚ := (p : ℚ) * B
  set α : ℚ := ((p : ℚ) - 1) * B
  have hE_le1 : E ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hBle hp_pos.le
    rwa [mul_one_div_cancel hp_pos.ne'] at hm
  have hα0 : 0 < α := mul_pos (by linarith) hB0
  have hαp : IsZInvP p α := isZInvP_mul (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) hBp
  let β : HSeries p := tQ p α
  have hβ_R1 : InR1 p β := inR1_single hα0.le hαp 1
  -- Split `truncOne f = f_lo + f_hi` at threshold `E`!
  let f_lo : HSeries p := truncLt E (truncOne f)
  let f_hi : HSeries p := truncOne f - f_lo
  have hflo_R1 : InR1 p f_lo := inR1_truncLt (inR1_truncOne hf)
  have hfhi_R1 : InR1 p f_hi := inR1_sub (inR1_truncOne hf) hflo_R1
  have hflo_lt : ∀ q ∈ f_lo.support, q < E := fun q hq => by
    dsimp only [f_lo] at hq; rw [mem_supp, truncLt_coeff] at hq
    split_ifs at hq with h
    · exact h
    · exact (hq rfl).elim
  have hfhi_bounds : ∀ q ∈ f_hi.support, E ≤ q ∧ q < 1 := fun q hq => by
    dsimp only [f_hi, f_lo] at hq
    rw [mem_supp, HahnSeries.coeff_sub, truncLt_coeff, truncOne_coeff] at hq
    split_ifs at hq with h1 h2
    · exact (hq (sub_self _)).elim
    · exact ⟨not_lt.mp h2, h1⟩
    · exact (hq (by simp)).elim
    · exact (hq (by simp)).elim
  -- Reverse-Frobenius telescoping chain on `f_lo`:
  let step : ℕ → HSeries p :=
    Nat.rec (hahnFrobInv p f_lo) (fun _ cur => hahnFrobInv p (β * cur))
  have hstep_R1 : ∀ k : ℕ, InR1 p (step k) := fun k => by
    induction k with
    | zero => exact inR1_hahnFrobInv p hflo_R1
    | succ k ih => exact inR1_hahnFrobInv p (inR1_mul hβ_R1 ih)
  have hstep_bounds : ∀ k : ℕ, ∀ q ∈ (step k).support,
      B - B / (p : ℚ) ^ k ≤ q ∧ q < B := by
    intro k; induction k with
    | zero =>
      intro q hq
      have hnn := ((hstep_R1 0).1 q hq).1
      change q ∈ (hahnFrobInv p f_lo).support at hq
      rw [mem_supp, hahnFrobInv_coeff] at hq
      have hltE := hflo_lt ((p : ℚ) * q) (mem_supp.mpr hq)
      have hltB : q < B := lt_of_mul_lt_mul_left hltE hp_pos.le
      rw [pow_zero, div_one, sub_self]; exact ⟨hnn, hltB⟩
    | succ k ih =>
      intro q hq
      change q ∈ (hahnFrobInv p (β * step k)).support at hq
      rw [mem_supp, hahnFrobInv_coeff] at hq
      dsimp only [β] at hq; rw [HahnSeries.coeff_single_mul, one_mul] at hq
      have ⟨hlo, hhi⟩ := ih ((p : ℚ) * q - α) (mem_supp.mpr hq)
      have hmul_lo : (p : ℚ) * (B - B / (p : ℚ) ^ (k + 1)) ≤ (p : ℚ) * q := by
        have h1 : (p : ℚ) * (B - B / (p : ℚ) ^ (k + 1)) = E - B / (p : ℚ) ^ k := by
          dsimp only [E]; rw [pow_succ]; field_simp [hp_pos.ne']
        rw [h1]; dsimp only [E, α] at hlo ⊢; linarith
      have hmul_hi : (p : ℚ) * q < (p : ℚ) * B := by
        dsimp only [α] at hhi; linarith
      exact ⟨le_of_mul_le_mul_left hmul_lo hp_pos, lt_of_mul_lt_mul_left hmul_hi hp_pos.le⟩
  -- Pick `N` so `B / p^N < E - r`!
  have hgap : 0 < E - r := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (E - r))
  have hBdiv_lt : B / (p : ℚ) ^ N < E - r := by
    have hnat : N ≤ p ^ N := le_trans (Nat.lt_two_pow_self (n := N)).le
      (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le N)
    have h1 : (N : ℚ) ≤ (p : ℚ) ^ N := by exact_mod_cast hnat
    rw [div_lt_iff₀ (pow_pos hp_pos N)]
    have h2 := (div_lt_iff₀ hgap).mp (lt_of_lt_of_le hN h1)
    linarith
  let z : HSeries p := ∑ k ∈ Finset.range (N + 1), step k
  let w : HSeries p := f_hi + β * step N
  refine ⟨z, w, inR1_sum _ _ (fun k _ => hstep_R1 k), inR1_add hfhi_R1 (inR1_mul hβ_R1 (hstep_R1 N)),
    fun q hq => ?_, fun q hq => ?_⟩
  · dsimp only [w] at hq; rw [mem_supp, HahnSeries.coeff_add] at hq
    by_cases h1 : f_hi.coeff q ≠ 0
    · have ⟨hlo, hhi⟩ := hfhi_bounds q (mem_supp.mpr h1)
      exact ⟨by linarith, hhi⟩
    · push Not at h1; rw [h1, zero_add] at hq
      dsimp only [β] at hq; rw [HahnSeries.coeff_single_mul, one_mul] at hq
      have ⟨hlo, hhi⟩ := hstep_bounds N (q - α) (mem_supp.mpr hq)
      dsimp only [E, α] at hBdiv_lt hE_le1 ⊢
      exact ⟨by linarith, by linarith⟩
  · unfold asOp
    have hzp : z ^ p = ∑ k ∈ Finset.range (N + 1), (step k) ^ p := by dsimp only [z]; rw [sum_pow_char]
    rw [HahnSeries.coeff_add, HahnSeries.coeff_sub, hzp, Finset.mul_sum, HahnSeries.coeff_sum,
      HahnSeries.coeff_sum, Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : ((step 0) ^ p).coeff q = f_lo.coeff q := by
      change ((hahnFrobInv p f_lo) ^ p).coeff q = f_lo.coeff q
      rw [hahnFrobInv_pow_p]
    have hmid : ∑ k ∈ Finset.range N, ((step (k + 1)) ^ p).coeff q =
        ∑ k ∈ Finset.range N, (β * step k).coeff q := by
      apply Finset.sum_congr rfl; intro k _
      change ((hahnFrobInv p (β * step k)) ^ p).coeff q = (β * step k).coeff q
      rw [hahnFrobInv_pow_p]
    have hwq : w.coeff q = f_hi.coeff q + (β * step N).coeff q := HahnSeries.coeff_add
    have hfsplit : f_lo.coeff q + f_hi.coeff q = f.coeff q := by
      dsimp only [f_hi]; rw [HahnSeries.coeff_sub, truncOne_coeff, ite_eq_left hq]; ring
    rw [h0, hmid, hwq, ← hfsplit]; ring

/-- **TARGET 1B — THEOREM 2.3 (Exact Ideal Equality $t^{1 - \varepsilon} \cdot H = \mathfrak{m}_{R_1}^{\ge 1 - \varepsilon}$ for $0 < \varepsilon < 1$):**
For EVERY prime $p$ and EVERY $\varepsilon \in (0, 1) \cap \mathbb{Z}[1/p]$, multiplying $H = \mathrm{im}(\mathcal{A}_\beta)$
by $t^{1 - \varepsilon}$ produces the ENTIRE ideal $\mathfrak{m}_{R_1}^{\ge 1 - \varepsilon}$! -/
theorem R1_mul_crit_im_eq_ideal (p : ℕ) [Fact p.Prime] {ε : ℚ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hεp : IsZInvP p ε)
    {y : HSeries p} (hy : InR1 p y) :
    (∃ z : HSeries p, InR1 p z ∧
      TruncEq (tQ p (1 - ε) * asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z) y) ↔
    (∀ q : ℚ, q < 1 - ε → y.coeff q = 0) := by
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1mε_zp : IsZInvP p (1 - ε) := isZInvP_sub (isZInvP_one p) hεp
  constructor
  · rintro ⟨z, hz, htr⟩ q hq
    rw [← htr q (by linarith), HahnSeries.coeff_single_mul, one_mul]
    by_contra hne
    have hnn := ((inR1_sub (inR1_pow hz p) (inR1_mul (inR1_single (by
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
      have : (1 : ℚ) / (p : ℚ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
      linarith) (isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩) 1) hz)).1 _ (mem_supp.mpr hne)).1
    linarith
  · intro hvan
    -- Write `g := tQ (-(1 - ε)) * y ∈ R_1`, approximate `g` mod `m^{> ε}` by `A_β(z)` via `R1_asOp_crit_dense`!
    let g : HSeries p := tQ p (-(1 - ε)) * y
    have hg_R1 : InR1 p g := by
      refine ⟨fun q hq => ?_, support_finite_mul (support_finite_single (-(1 - ε)) 1) hy.2⟩
      dsimp only [g] at hq; rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
      have hge : 1 - ε ≤ q + (1 - ε) := by by_contra hlt; exact hq (hvan _ (not_le.mp hlt))
      have hzp := (hy.1 _ (mem_supp.mpr hq)).2
      refine ⟨by linarith, ?_⟩
      have hsub := isZInvP_sub hzp h1mε_zp; rwa [add_sub_cancel_right] at hsub
    obtain ⟨z, w, hz_R1, _, hw_supp, hsol⟩ := R1_asOp_crit_dense p hg_R1 h1mε_pos
    refine ⟨z, hz_R1, fun q hq => ?_⟩
    rw [HahnSeries.coeff_single_mul, one_mul]
    by_cases hlt : q < 1 - ε
    · rw [hvan q hlt]
      by_contra hne
      have hnn := ((inR1_sub (inR1_pow hz_R1 p) (inR1_mul (inR1_single (by
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
        have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
        have : (1 : ℚ) / (p : ℚ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
        linarith) (isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩) 1) hz_R1)).1 _ (mem_supp.mpr hne)).1
      linarith
    · have hqsub_lt1 : q - (1 - ε) < 1 := by linarith
      rw [hsol (q - (1 - ε)) hqsub_lt1, HahnSeries.coeff_add]
      have hg_coeff : g.coeff (q - (1 - ε)) = y.coeff q := by
        dsimp only [g]; rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, sub_add_cancel]
      have hw0 : w.coeff (q - (1 - ε)) = 0 := by
        by_contra hne
        have hgt := (hw_supp (q - (1 - ε)) (mem_supp.mpr hne)).1
        linarith
      rw [hg_coeff, hw0, add_zero]

/-- Sharp edge case at $\varepsilon = 1$: $t^{1 - 1} \cdot H = H \subsetneq R_1 = \mathfrak{m}_{R_1}^{\ge 0}$
(witnessed by $1 \notin H$). -/
theorem R1_mul_crit_im_edge_eps_one (p : ℕ) [Fact p.Prime] :
    ¬ ∃ z : HSeries p, InR1 p z ∧
      TruncEq (tQ p 0 * asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z) 1 := by
  rintro ⟨z, hz, htr⟩
  have h1 : tQ p 0 = (1 : HSeries p) := rfl
  rw [h1, one_mul] at htr
  exact R1_crit_single_monomial_not_solvable p le_rfl one_pos (isZInvP_zero p) one_ne_zero ⟨z, hz, htr⟩

/-! ### Multiplier Subspaces $H_x$ and Exact $k$-Fold Intersection Density in `R1Quot p` -/

/-- Critical Artin–Schreier image $H = \mathrm{im}(\mathcal{A}_\beta)$ inside `R1Quot p`. -/
def InH (p : ℕ) [Fact p.Prime] (y : R1Quot p) : Prop :=
  ∃ z : R1Quot p, z ^ p - betaR1 p * z = y

/-- Multiplier subspace $H_x = \{w \in R_1 : x w \in H\}$ inside `R1Quot p`. -/
def InHx (p : ℕ) [Fact p.Prime] (x w : R1Quot p) : Prop :=
  InH p (x * w)

/-- Strict valuation lower bound $x \in \mathfrak{m}_{R_1}^{> r}$ inside `R1Quot p`. -/
def R1ValGt (p : ℕ) [Fact p.Prime] (r : ℚ) (x : R1Quot p) : Prop :=
  ∀ q : ℚ, (hq1 : q < 1) → q ≤ r → r1Coeff p q hq1 x = 0

theorem inH_zero (p : ℕ) [Fact p.Prime] : InH p 0 :=
  ⟨0, by rw [zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, sub_self]⟩

theorem inH_add (p : ℕ) [Fact p.Prime] {a b : R1Quot p} (ha : InH p a) (hb : InH p b) :
    InH p (a + b) := by
  have _ : CharP (R1Quot p) p := by
    refine ⟨fun n => ?_⟩
    have hchar : CharP (HSeries p) p := hSeries_charP p
    rw [show (n : R1Quot p) = mkScalar p (n : ZMod p) from by
      induction n with
      | zero => simp [mkScalar_zero]
      | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]]
    constructor
    · intro h0
      have hc := congrArg (r1Coeff p 0 one_pos) h0
      rw [mkScalar, r1Coeff_mkR1, HahnSeries.coeff_single_same, r1Coeff_zero] at hc
      exact (ZMod.natCast_eq_zero_iff n p).mp hc
    · intro hdvd
      rw [(ZMod.natCast_eq_zero_iff n p).mpr hdvd, mkScalar_zero]
  obtain ⟨z₁, rfl⟩ := ha
  obtain ⟨z₂, rfl⟩ := hb
  refine ⟨z₁ + z₂, ?_⟩
  rw [add_pow_char, mul_add]; ring

theorem inH_neg (p : ℕ) [Fact p.Prime] {a : R1Quot p} (ha : InH p a) : InH p (-a) := by
  have _ : CharP (R1Quot p) p := by
    refine ⟨fun n => ?_⟩
    rw [show (n : R1Quot p) = mkScalar p (n : ZMod p) from by
      induction n with
      | zero => simp [mkScalar_zero]
      | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]]
    constructor
    · intro h0
      have hc := congrArg (r1Coeff p 0 one_pos) h0
      rw [mkScalar, r1Coeff_mkR1, HahnSeries.coeff_single_same, r1Coeff_zero] at hc
      exact (ZMod.natCast_eq_zero_iff n p).mp hc
    · intro hdvd
      rw [(ZMod.natCast_eq_zero_iff n p).mpr hdvd, mkScalar_zero]
  obtain ⟨z, rfl⟩ := ha
  refine ⟨-z, ?_⟩
  have hneg_pow : (-z) ^ p = -(z ^ p) := by
    have h1 := add_pow_char z (-z) p
    rw [add_neg_cancel, zero_pow (Fact.out : p.Prime).ne_zero] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  rw [hneg_pow, mul_neg]; ring

theorem inH_sub (p : ℕ) [Fact p.Prime] {a b : R1Quot p} (ha : InH p a) (hb : InH p b) :
    InH p (a - b) := by
  rw [sub_eq_add_neg]; exact inH_add p ha (inH_neg p hb)

theorem inH_smul (p : ℕ) [Fact p.Prime] (c : ZMod p) {a : R1Quot p} (ha : InH p a) :
    InH p (mkScalar p c * a) := by
  obtain ⟨z, rfl⟩ := ha
  refine ⟨mkScalar p c * z, ?_⟩
  have hcpow : (mkScalar p c) ^ p = mkScalar p c := by
    rw [mkScalar, ← mkR1_pow, mkR1_eq_iff, HahnSeries.single_pow, nsmul_eq_mul, mul_zero, ZMod.pow_card]
    exact truncEq_refl _
  rw [mul_pow, hcpow]; ring

theorem inH_sum (p : ℕ) [Fact p.Prime] {ι : Type*} (s : Finset ι) (g : ι → R1Quot p)
    (hg : ∀ i ∈ s, InH p (g i)) : InH p (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inH_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inH_add p (hg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))

theorem inH_mkR1_iff (p : ℕ) [Fact p.Prime] {f : HSeries p} (hf : InR1 p f) :
    InH p (mkR1 p f hf) ↔
    ∃ z : HSeries p, InR1 p z ∧ TruncEq (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z) f := by
  have hβ_in : InR1 p (tQ p (1 - (1 : ℚ) / (p : ℚ))) := inR1_single (by
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    have : (1 : ℚ) / (p : ℚ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
    linarith) (isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩) 1
  constructor
  · rintro ⟨z, hz⟩
    induction z using Quotient.inductionOn' with
    | h g =>
      have hg_in : InR1 p g.1 := g.2
      have hmk : Quotient.mk'' g = mkR1 p g.1 hg_in := rfl
      rw [hmk, betaR1, ← mkR1_pow p hg_in p, ← mkR1_mul] at hz
      have has_in : InR1 p (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) g.1) :=
        inR1_sub (inR1_pow hg_in p) (inR1_mul hβ_in hg_in)
      have hsub : mkR1 p (g.1 ^ p) (inR1_pow hg_in p) -
          mkR1 p (tQ p (1 - (1 : ℚ) / (p : ℚ)) * g.1) (inR1_mul hβ_in hg_in) =
          mkR1 p (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) g.1) has_in := rfl
      rw [hsub, mkR1_eq_iff] at hz
      exact ⟨g.1, hg_in, hz⟩
  · rintro ⟨z, hz, htr⟩
    refine ⟨mkR1 p z hz, ?_⟩
    rw [betaR1, ← mkR1_pow, ← mkR1_mul]
    have has_in : InR1 p (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z) :=
      inR1_sub (inR1_pow hz p) (inR1_mul hβ_in hz)
    have hsub : mkR1 p (z ^ p) (inR1_pow hz p) -
        mkR1 p (tQ p (1 - (1 : ℚ) / (p : ℚ)) * z) (inR1_mul hβ_in hz) =
        mkR1 p (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z) has_in := rfl
    rw [hsub, mkR1_eq_iff]
    exact htr

theorem r1ValGt_zero (p : ℕ) [Fact p.Prime] (r : ℚ) : R1ValGt p r 0 := fun q hq1 _ => r1Coeff_zero p q hq1

theorem r1ValGt_add (p : ℕ) [Fact p.Prime] {r : ℚ} {x y : R1Quot p}
    (hx : R1ValGt p r x) (hy : R1ValGt p r y) : R1ValGt p r (x + y) := fun q hq1 hqr => by
  rw [r1Coeff_add, hx q hq1 hqr, hy q hq1 hqr, add_zero]

theorem r1ValGt_mono (p : ℕ) [Fact p.Prime] {r₁ r₂ : ℚ} (hle : r₁ ≤ r₂) {x : R1Quot p}
    (hx : R1ValGt p r₂ x) : R1ValGt p r₁ x := fun q hq1 hq => hx q hq1 (le_trans hq hle)

/-- Every nonzero element of `R1Quot p` has a unique leading valuation `a ∈ [0, 1) ∩ ℤ[1/p]`. -/
theorem exists_leadingVal_of_ne_zero (p : ℕ) [Fact p.Prime] {x : R1Quot p} (hx : x ≠ 0) :
    ∃ (a : ℚ) (ha1 : a < 1), 0 ≤ a ∧ IsZInvP p a ∧ HasLeadingVal p a ha1 x := by
  induction x using Quotient.inductionOn' with
  | h f =>
    have hf_in : InR1 p f.1 := f.2
    have hmk : Quotient.mk'' f = mkR1 p f.1 hf_in := rfl
    rw [hmk] at hx ⊢
    classical
    let S := hf_in.2.toFinset.filter (fun q => q < 1)
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hx; rw [← mkR1_zero, mkR1_eq_iff]
      intro q hq; rw [HahnSeries.coeff_zero]; by_contra hne
      have hmem : q ∈ S := Finset.mem_filter.mpr ⟨hf_in.2.mem_toFinset.mpr (mem_supp.mpr hne), hq⟩
      rw [hempty] at hmem; exact Finset.notMem_empty q hmem
    let a := S.min' hSne
    have haS : a ∈ S := Finset.min'_mem S hSne
    have ha_supp : a ∈ f.1.support := hf_in.2.mem_toFinset.mp (Finset.mem_filter.mp haS).1
    have ha1 : a < 1 := (Finset.mem_filter.mp haS).2
    refine ⟨a, ha1, (hf_in.1 a ha_supp).1, (hf_in.1 a ha_supp).2, mem_supp.mp ha_supp, fun q hq => ?_⟩
    rw [r1Coeff_mkR1]; by_contra hne
    have hmem : q ∈ S := Finset.mem_filter.mpr ⟨hf_in.2.mem_toFinset.mpr (mem_supp.mpr hne), lt_trans hq ha1⟩
    linarith [Finset.min'_le S q hmem]

/-- Leading valuation is unique. -/
theorem leadingVal_unique (p : ℕ) [Fact p.Prime] {a₁ a₂ : ℚ} {h1 : a₁ < 1} {h2 : a₂ < 1}
    {x : R1Quot p} (hx1 : HasLeadingVal p a₁ h1 x) (hx2 : HasLeadingVal p a₂ h2 x) :
    a₁ = a₂ := by
  rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
  · exact absurd (hx2.2 a₁ hlt) hx1.1
  · exact heq
  · exact absurd (hx1.2 a₂ hgt) hx2.1

/-- Product of `e` (leading valuation `a`) and `m ∈ m_{R_1}^{> 1 - a}` vanishes in `R1Quot p`! -/
theorem mul_eq_zero_of_leadingVal_valGt (p : ℕ) [Fact p.Prime] {a : ℚ} {ha1 : a < 1}
    {e m : R1Quot p} (he : HasLeadingVal p a ha1 e) (hm : R1ValGt p (1 - a) m) :
    e * m = 0 := by
  induction e using Quotient.inductionOn' with
  | h fe =>
    induction m using Quotient.inductionOn' with
    | h fm =>
      have hfe_in : InR1 p fe.1 := fe.2
      have hfm_in : InR1 p fm.1 := fm.2
      have h1 : Quotient.mk'' fe = mkR1 p fe.1 hfe_in := rfl
      have h2 : Quotient.mk'' fm = mkR1 p fm.1 hfm_in := rfl
      rw [h1] at he ⊢; rw [h2] at hm ⊢
      rw [← mkR1_mul, ← mkR1_zero, mkR1_eq_iff]
      intro q hq; rw [HahnSeries.coeff_zero]; by_contra hne
      rw [HahnSeries.coeff_mul] at hne
      obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finset.mem_antidiagonal] at ht
      have ht1_nn := (fe.2.1 t.1 ht.1).1
      have ht2_nn := (fm.2.1 t.2 ht.2.1).1
      have ht1_lt1 : t.1 < 1 := by linarith [ht.2.2]
      have ht2_lt1 : t.2 < 1 := by linarith [ht.2.2]
      have ht1_ge : a ≤ t.1 := by
        by_contra hlt; exact (mem_supp.mp ht.1) (he.2 t.1 (not_le.mp hlt))
      have ht2_gt : 1 - a < t.2 := by
        by_contra hle; exact (mem_supp.mp ht.2.1) (hm t.2 ht2_lt1 (not_lt.mp hle))
      linarith [ht.2.2]

/-- Single-element density: if `e ∈ R1Quot p` has leading valuation `a < 1`, then for EVERY `r < 1 - a`
and EVERY `c : R1Quot p`, there exists `g ∈ m_{R_1}^{> r}` such that `e * g - c ∈ H`! -/
theorem R1_single_mult_dense (p : ℕ) [Fact p.Prime] {a : ℚ} {ha1 : a < 1}
    {e : R1Quot p} (he : HasLeadingVal p a ha1 e) {r : ℚ} (hr : r < 1 - a) (c : R1Quot p) :
    ∃ g : R1Quot p, R1ValGt p r g ∧ InH p (e * g - c) := by
  induction e using Quotient.inductionOn' with
  | h fe =>
    induction c using Quotient.inductionOn' with
    | h fc =>
      have hfe_in : InR1 p fe.1 := fe.2
      have hfc_in : InR1 p fc.1 := fc.2
      have h1 : Quotient.mk'' fe = mkR1 p fe.1 hfe_in := rfl
      have h2 : Quotient.mk'' fc = mkR1 p fc.1 hfc_in := rfl
      rw [h1] at he ⊢; rw [h2]
      have ha_supp : a ∈ fe.1.support := mem_supp.mpr he.1
      have ha0 : 0 ≤ a := (fe.2.1 a ha_supp).1
      have hap : IsZInvP p a := (fe.2.1 a ha_supp).2
      -- Replace `fe` by `fe_t := truncOne fe` so every element of `fe_t.support` is `≥ a`!
      let fe_t : HSeries p := truncOne fe.1
      have hfet_R1 : InR1 p fe_t := inR1_truncOne fe.2
      have hfet_ge : ∀ q ∈ fe_t.support, a ≤ q := fun q hq => by
        dsimp only [fe_t] at hq; rw [mem_supp, truncOne_coeff] at hq
        split_ifs at hq with hlt
        · by_contra hlt'; exact hq (he.2 q (not_le.mp hlt'))
        · exact (hq rfl).elim
      let u : HSeries p := tQ p (-a) * fe_t
      have hu_R1 : InR1 p u := by
        refine ⟨fun q hq => ?_, support_finite_mul (support_finite_single (-a) 1) hfet_R1.2⟩
        dsimp only [u] at hq; rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
        have hmem := mem_supp.mpr hq
        refine ⟨by linarith [hfet_ge _ hmem], ?_⟩
        have hsub := isZInvP_sub (hfet_R1.1 _ hmem).2 hap; rwa [add_sub_cancel_right] at hsub
      have hu0 : u.coeff 0 ≠ 0 := by
        dsimp only [u]; rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, zero_add]
        dsimp only [fe_t]; rw [truncOne_coeff, ite_eq_left ha1]; exact he.1
      obtain ⟨uinv, huinv_R1, _, hu_mul⟩ := R1_unit_inv_general p hu_R1 hu0
      -- Apply `R1_asOp_crit_dense` to `-fc` at threshold `a + max r 0 < 1`!
      let r' : ℚ := max r 0
      have hr'_lt : a + r' < 1 := by dsimp only [r']; rcases max_cases r 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      have hε_pos : 0 < 1 - (a + r') := by linarith
      obtain ⟨z, w, hz_R1, hw_R1, hw_supp, hsol⟩ := R1_asOp_crit_dense p (inR1_neg fc.2) hε_pos
      -- Set `g := (tQ (-a) * w) * uinv`: then `supp(g) > r' ≥ r` and `fe * g ≡ w ≡ A_β(z) + fc (mod t)`!
      let w_shift : HSeries p := tQ p (-a) * w
      have hwsh_gt : ∀ q ∈ w_shift.support, r' < q := fun q hq => by
        dsimp only [w_shift] at hq; rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
        have hlo := (hw_supp (q + a) (mem_supp.mpr hq)).1
        linarith
      have hwsh_R1 : InR1 p w_shift := by
        refine ⟨fun q hq => ?_, support_finite_mul (support_finite_single (-a) 1) hw_R1.2⟩
        have hgt := hwsh_gt q hq
        dsimp only [w_shift] at hq; rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
        have hzp := (hw_R1.1 _ (mem_supp.mpr hq)).2
        refine ⟨le_trans (le_max_right r 0) hgt.le, ?_⟩
        have hsub := isZInvP_sub hzp hap; rwa [add_sub_cancel_right] at hsub
      let g : HSeries p := w_shift * uinv
      have hg_R1 : InR1 p g := inR1_mul hwsh_R1 huinv_R1
      have hg_gt : ∀ q ∈ g.support, r < q := fun q hq => by
        dsimp only [g] at hq; rw [mem_supp, HahnSeries.coeff_mul] at hq
        obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
        rw [Finset.mem_antidiagonal] at ht
        have h1 := hwsh_gt t.1 ht.1
        have h2 := (huinv_R1.1 t.2 ht.2.1).1
        have h3 : r ≤ r' := le_max_left r 0
        linarith [ht.2.2]
      refine ⟨mkR1 p g hg_R1, fun q hq1 hqr => ?_, ?_⟩
      · rw [r1Coeff_mkR1]; by_contra hne; linarith [hg_gt q (mem_supp.mpr hne)]
      · have hfe_eq : mkR1 p fe.1 fe.2 = mkR1 p fe_t hfet_R1 :=
          (mkR1_eq_iff p fe.2 hfet_R1).mpr (truncEq_symm (truncOne_truncEq fe.1))
        rw [hfe_eq, ← mkR1_mul]
        have hsub_mk : mkR1 p (fe_t * g) (inR1_mul hfet_R1 hg_R1) - mkR1 p fc.1 fc.2 =
            mkR1 p (fe_t * g - fc.1) (inR1_sub (inR1_mul hfet_R1 hg_R1) fc.2) := rfl
        rw [hsub_mk, inH_mkR1_iff]
        refine ⟨z, hz_R1, ?_⟩
        have hfg_w : TruncEq (fe_t * g) w := by
          have hfe_u : fe_t = tQ p a * u := by
            dsimp only [u]; rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
            exact (one_mul fe_t).symm
          have htw : tQ p a * w_shift = w := by
            dsimp only [w_shift]; rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
            exact one_mul w
          have hassoc : fe_t * g = w * (u * uinv) := by
            rw [hfe_u]; dsimp only [g]
            calc tQ p a * u * (w_shift * uinv) = (tQ p a * w_shift) * (u * uinv) := by ring
              _ = w * (u * uinv) := by rw [htw]
          rw [hassoc]
          simpa [mul_one] using truncEq_mul_nonneg (fun q hq => (hw_R1.1 q hq).1) (fun q hq => (hw_R1.1 q hq).1)
            (fun q hq => ((inR1_mul hu_R1 huinv_R1).1 q hq).1) (fun q hq => ((inR1_one p).1 q hq).1)
            (truncEq_refl w) hu_mul
        intro q hq
        rw [hsol q hq, HahnSeries.coeff_add, HahnSeries.coeff_neg, HahnSeries.coeff_sub, hfg_w q hq]
        ring

/-- **TARGET 1B — LEMMA 2.4 (4-Line Inductive $k$-Fold Simultaneous Surjectivity on Echelon Bases):**
For ANY strictly increasing valuation tuple $0 \le a_0 < a_1 < \dots < a_{k-1} < 1$, ANY echelon
basis $e_0, \dots, e_{k-1} \in R_1$ with leading valuations $a_i$, ANY threshold $r < 1 - a_i$ (for all $i$),
and ANY targets $c_0, \dots, c_{k-1} \in R_1$:
there exists $m \in \mathfrak{m}_{R_1}^{> r}$ simultaneously solving $e_i m - c_i \in H$ for all $i$! -/
theorem R1_echelon_surj_kfold (p : ℕ) [Fact p.Prime] :
    ∀ (k : ℕ) (a : Fin k → ℚ) (ha1 : ∀ i, a i < 1) (_hmono : StrictMono a)
      (e : Fin k → R1Quot p) (_he : ∀ i, HasLeadingVal p (a i) (ha1 i) (e i))
      (r : ℚ) (_hr : ∀ i, r < 1 - a i) (c : Fin k → R1Quot p),
      ∃ m : R1Quot p, R1ValGt p r m ∧ ∀ i : Fin k, InH p (e i * m - c i) := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ r _ _; exact ⟨0, r1ValGt_zero p r, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro a ha1 hmono e he r hr c
    -- Step 1: Hit the top coordinate `Fin.last k` first using `R1_single_mult_dense`!
    obtain ⟨g₀, hg₀_val, hg₀_H⟩ := R1_single_mult_dense p (he (Fin.last k)) (hr (Fin.last k)) (c (Fin.last k))
    -- Step 2: Apply IH to `Fin.castSucc` at threshold `r' := 1 - a (Fin.last k)`!
    let r' : ℚ := 1 - a (Fin.last k)
    have hr'_lt : ∀ i : Fin k, r' < 1 - a i.castSucc := fun i => by
      have hlt : a i.castSucc < a (Fin.last k) := hmono (Fin.castSucc_lt_last i)
      dsimp only [r']; linarith
    obtain ⟨η, hη_val, hη_H⟩ := ih (fun i => a i.castSucc) (fun i => ha1 i.castSucc)
      (fun i j hij => hmono (Fin.castSucc_lt_castSucc_iff.mpr hij))
      (fun i => e i.castSucc) (fun i => he i.castSucc)
      r' hr'_lt (fun i => c i.castSucc - e i.castSucc * g₀)
    -- Step 3: Set `m := g₀ + η`!
    refine ⟨g₀ + η, r1ValGt_add p hg₀_val (r1ValGt_mono p (hr (Fin.last k)).le hη_val), fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hkill : e (Fin.last k) * η = 0 := mul_eq_zero_of_leadingVal_valGt p (he (Fin.last k)) hη_val
      have hrew : e (Fin.last k) * (g₀ + η) - c (Fin.last k) = e (Fin.last k) * g₀ - c (Fin.last k) := by
        rw [mul_add, hkill, add_zero]
      rwa [hrew]
    · have hrew : e j.castSucc * (g₀ + η) - c j.castSucc =
          e j.castSucc * η - (c j.castSucc - e j.castSucc * g₀) := by ring
      rw [hrew]; exact hη_H j

/-- $\mathbb{F}_p$-linear independence predicate in `R1Quot p`. -/
def FpLinIndep (p : ℕ) [Fact p.Prime] {k : ℕ} (x : Fin k → R1Quot p) : Prop :=
  ∀ c : Fin k → ZMod p, (∑ i : Fin k, mkScalar p (c i) * x i) = 0 → ∀ i : Fin k, c i = 0

/-- **TARGET 1B — LEMMA 2.5 (Exact Valuation-Echelon Basis for Any $\mathbb{F}_p$-Independent Tuple in $R_1$):**
Every $\mathbb{F}_p$-linearly independent tuple $x_0, \dots, x_{k-1} \in R_1$ admits an invertible
$\mathbb{F}_p$-linear change of basis to a strictly valuation-echelon basis $e_0, \dots, e_{k-1}$
with $0 \le a_0 < a_1 < \dots < a_{k-1} < 1$! -/
theorem R1_fp_echelon_basis (p : ℕ) [Fact p.Prime] :
    ∀ (k : ℕ) (x : Fin k → R1Quot p), FpLinIndep p x →
      ∃ (a : Fin k → ℚ) (ha1 : ∀ i, a i < 1) (e : Fin k → R1Quot p)
        (A B : Fin k → Fin k → ZMod p),
        StrictMono a ∧
        (∀ i, HasLeadingVal p (a i) (ha1 i) (e i)) ∧
        (∀ i, e i = ∑ j : Fin k, mkScalar p (A i j) * x j) ∧
        (∀ i, x i = ∑ j : Fin k, mkScalar p (B i j) * e j) := by
  intro k; induction k with
  | zero =>
    intro x _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro x hlin
    classical
    -- Every `x i ≠ 0` by linear independence:
    have hx_ne : ∀ i : Fin (k + 1), x i ≠ 0 := fun i h0 => by
      have hc := hlin (fun j => if j = i then 1 else 0) (by
        rw [Finset.sum_eq_single i]
        · simp [h0]
        · intro j _ hji; simp [hji, mkScalar_zero]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot) i
      simp at hc
    -- Extract leading valuation `vOf i` of each `x i`:
    let hex := fun i => exists_leadingVal_of_ne_zero p (hx_ne i)
    let vOf : Fin (k + 1) → ℚ := fun i => Classical.choose (hex i)
    have hv1 : ∀ i, vOf i < 1 := fun i => Classical.choose (Classical.choose_spec (hex i))
    have hv_lead : ∀ i, HasLeadingVal p (vOf i) (hv1 i) (x i) := fun i =>
      (Classical.choose_spec (Classical.choose_spec (hex i))).2.2
    -- Pick `i₀` minimizing `vOf` on `Fin (k + 1)`!
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (k + 1))) vOf
      ⟨0, Finset.mem_univ 0⟩
    let a₀ : ℚ := vOf i₀
    have ha₀1 : a₀ < 1 := hv1 i₀
    let e₀ : R1Quot p := x i₀
    have he₀ : HasLeadingVal p a₀ ha₀1 e₀ := hv_lead i₀
    let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i₀
    have hσ0 : σ 0 = i₀ := Equiv.swap_apply_left 0 i₀
    -- Eliminate leading `a₀`-coefficient from every `x (σ j.succ)`!
    let lam : Fin k → ZMod p := fun j =>
      r1Coeff p a₀ ha₀1 (x (σ j.succ)) * (r1Coeff p a₀ ha₀1 e₀)⁻¹
    let y : Fin k → R1Quot p := fun j => x (σ j.succ) - mkScalar p (lam j) * e₀
    have hy_van : ∀ j : Fin k, ∀ q : ℚ, (hq1 : q < 1) → q ≤ a₀ → r1Coeff p q hq1 (y j) = 0 := by
      intro j q hq1 hqa
      dsimp only [y]
      have hsc_coeff (c : ZMod p) (z : R1Quot p) :
          r1Coeff p q hq1 (mkScalar p c * z) = c * r1Coeff p q hq1 z := by
        induction z using Quotient.inductionOn' with
        | h g =>
          have hg_in : InR1 p g.1 := g.2
          have hg_mk : Quotient.mk'' g = mkR1 p g.1 hg_in := rfl
          rw [hg_mk, mkScalar, ← mkR1_mul, r1Coeff_mkR1, r1Coeff_mkR1,
            HahnSeries.coeff_single_mul, sub_zero]
      rw [r1Coeff_sub, hsc_coeff]
      rcases eq_or_lt_of_le hqa with rfl | hlt
      · dsimp only [lam]
        rw [mul_assoc, inv_mul_cancel₀ he₀.1, mul_one, sub_self]
      · have h1 : r1Coeff p q hq1 (x (σ j.succ)) = 0 :=
          (hv_lead (σ j.succ)).2 q (lt_of_lt_of_le hlt (hi₀_min (σ j.succ) (Finset.mem_univ _)))
        have h2 : r1Coeff p q hq1 e₀ = 0 := he₀.2 q hlt
        rw [h1, h2, mul_zero, sub_self]
    -- Show `y` is `ZMod p`-linearly independent!
    have hy_indep : FpLinIndep p y := by
      intro c hsum
      -- Rewrite `∑ j, c j * y j = ∑ i, d i * x i` via `σ`!
      let d_perm : Fin (k + 1) → ZMod p :=
        Fin.cons (-(∑ j : Fin k, c j * lam j)) c
      let d : Fin (k + 1) → ZMod p := fun i => d_perm (σ i)
      have hsum_d : (∑ i : Fin (k + 1), mkScalar p (d i) * x i) = 0 := by
        have hreindex := Fintype.sum_equiv σ (fun i => mkScalar p (d (σ i)) * x (σ i))
          (fun i => mkScalar p (d i) * x i) (fun _ => rfl)
        rw [← hreindex, Fin.sum_univ_succ]
        have h0 : d (σ 0) = -(∑ j : Fin k, c j * lam j) := by
          dsimp only [d]; rw [Equiv.swap_apply_self]; rfl
        have hs : ∀ j : Fin k, d (σ j.succ) = c j := fun j => by
          dsimp only [d]; rw [Equiv.swap_apply_self]; rfl
        have hsc_sum : ∀ (s : Finset (Fin k)) (g : Fin k → ZMod p),
            mkScalar p (∑ j ∈ s, g j) = ∑ j ∈ s, mkScalar p (g j) := by
          intro s g; induction s using Finset.induction_on with
          | empty => simp [mkScalar_zero]
          | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, mkScalar_add, ihs]
        have hsc_neg (u : ZMod p) : mkScalar p (-u) = -mkScalar p u := by
          apply eq_neg_of_add_eq_zero_left
          rw [← mkScalar_add, neg_add_cancel, mkScalar_zero]
        rw [h0, hσ0, hsc_neg, hsc_sum]
        simp_rw [hs, mkScalar_mul]
        have heq_y : -(∑ j : Fin k, mkScalar p (c j) * mkScalar p (lam j)) * e₀ +
            ∑ j : Fin k, mkScalar p (c j) * x (σ j.succ) =
            ∑ j : Fin k, mkScalar p (c j) * y j := by
          dsimp only [y]
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, neg_mul, Finset.sum_mul]
          simp_rw [mul_assoc]
          ring
        rw [heq_y, hsum]
      intro j
      have hdj := hlin d hsum_d (σ j.succ)
      dsimp only [d] at hdj; rw [Equiv.swap_apply_self] at hdj; exact hdj
    -- Apply IH to `y`!
    obtain ⟨a_t, ha1_t, e_t, A_t, B_t, hmono_t, he_t, he_eq_t, hy_eq_t⟩ := ih y hy_indep
    -- Show `a₀ < a_t j` for EVERY `j : Fin k`!
    have ha₀_lt_t : ∀ j : Fin k, a₀ < a_t j := by
      intro j; by_contra hle; push Not at hle
      have hvan_et : r1Coeff p (a_t j) (ha1_t j) (e_t j) = 0 := by
        rw [he_eq_t j]
        have hcsum : ∀ (s : Finset (Fin k)) (g : Fin k → R1Quot p),
            r1Coeff p (a_t j) (ha1_t j) (∑ l ∈ s, g l) = ∑ l ∈ s, r1Coeff p (a_t j) (ha1_t j) (g l) := by
          intro s g; induction s using Finset.induction_on with
          | empty => simp [r1Coeff_zero]
          | insert l s hl ihs => rw [Finset.sum_insert hl, Finset.sum_insert hl, r1Coeff_add, ihs]
        rw [hcsum]; apply Finset.sum_eq_zero; intro l _
        have hsc_coeff (c : ZMod p) (z : R1Quot p) :
            r1Coeff p (a_t j) (ha1_t j) (mkScalar p c * z) = c * r1Coeff p (a_t j) (ha1_t j) z := by
          induction z using Quotient.inductionOn' with
          | h g =>
            have hg_in : InR1 p g.1 := g.2
            have hg_mk : Quotient.mk'' g = mkR1 p g.1 hg_in := rfl
            rw [hg_mk, mkScalar, ← mkR1_mul, r1Coeff_mkR1, r1Coeff_mkR1,
              HahnSeries.coeff_single_mul, sub_zero]
        rw [hsc_coeff, hy_van l (a_t j) (ha1_t j) hle, mul_zero]
      exact (he_t j).1 hvan_et
    -- Assemble `a := Fin.cons a₀ a_t`, `e := Fin.cons e₀ e_t`, and matrices `A, B`!
    let a : Fin (k + 1) → ℚ := Fin.cons a₀ a_t
    have ha1 : ∀ i : Fin (k + 1), a i < 1 := Fin.cases ha₀1 ha1_t
    let e : Fin (k + 1) → R1Quot p := Fin.cons e₀ e_t
    have hmono : StrictMono a := by
      intro i₁ i₂ hlt
      refine Fin.cases (motive := fun i₁ => i₁ < i₂ → a i₁ < a i₂) ?_ (fun j₁ => ?_) i₁ hlt
      · refine Fin.cases (motive := fun i₂ => 0 < i₂ → a 0 < a i₂) ?_ (fun j₂ _ => ha₀_lt_t j₂) i₂
        intro h0; exact absurd h0 (lt_irrefl 0)
      · refine Fin.cases (motive := fun i₂ => j₁.succ < i₂ → a j₁.succ < a i₂) ?_
          (fun j₂ hlt' => hmono_t (Fin.succ_lt_succ_iff.mp hlt')) i₂
        intro h0; exact absurd h0 (Fin.not_lt_zero _)
    have he_lead : ∀ i : Fin (k + 1), HasLeadingVal p (a i) (ha1 i) (e i) :=
      Fin.cases he₀ he_t
    -- Row matrix `A` expressing `e i = ∑ j, A i j * x j`:
    let A_perm : Fin (k + 1) → Fin (k + 1) → ZMod p :=
      Fin.cons (Fin.cons 1 (fun _ => 0))
        (fun i => Fin.cons (-(∑ l : Fin k, A_t i l * lam l)) (fun l => A_t i l))
    let A : Fin (k + 1) → Fin (k + 1) → ZMod p := fun i j => A_perm i (σ j)
    -- Inverse matrix `B` expressing `x i = ∑ j, B i j * e j`:
    let B_perm : Fin (k + 1) → Fin (k + 1) → ZMod p :=
      Fin.cons (Fin.cons 1 (fun _ => 0))
        (fun j => Fin.cons (lam j) (fun l => B_t j l))
    let B : Fin (k + 1) → Fin (k + 1) → ZMod p := fun i l => B_perm (σ i) l
    have hsc_sum : ∀ (s : Finset (Fin k)) (g : Fin k → ZMod p),
        mkScalar p (∑ l ∈ s, g l) = ∑ l ∈ s, mkScalar p (g l) := by
      intro s g; induction s using Finset.induction_on with
      | empty => simp [mkScalar_zero]
      | insert l s hl ihs => rw [Finset.sum_insert hl, Finset.sum_insert hl, mkScalar_add, ihs]
    have hsc_neg (u : ZMod p) : mkScalar p (-u) = -mkScalar p u := by
      apply eq_neg_of_add_eq_zero_left
      rw [← mkScalar_add, neg_add_cancel, mkScalar_zero]
    refine ⟨a, ha1, e, A, B, hmono, he_lead, ?_, ?_⟩
    · intro i
      have hreindex := Fintype.sum_equiv σ (fun j => mkScalar p (A i (σ j)) * x (σ j))
        (fun j => mkScalar p (A i j) * x j) (fun _ => rfl)
      rw [← hreindex, Fin.sum_univ_succ]
      simp_rw [show ∀ j, A i (σ j) = A_perm i j from fun j => by dsimp only [A]; rw [Equiv.swap_apply_self]]
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [e, A_perm, hσ0, e₀, mkScalar_one, mkScalar_zero]
      · simp only [e, A_perm, Fin.cons_succ, Fin.cons_zero, hσ0]
        rw [he_eq_t i', hsc_neg, hsc_sum]
        dsimp only [y]
        simp_rw [mkScalar_mul, mul_sub]
        rw [Finset.sum_sub_distrib, neg_mul, Finset.sum_mul]
        simp_rw [mul_assoc]
        ring
    · intro i
      have hi_eq : x i = x (σ (σ i)) := by rw [Equiv.swap_apply_self]
      rw [hi_eq]
      generalize hidx : σ i = m
      dsimp only [B]; rw [hidx]
      rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun j => ?_) m
      · simp [B_perm, e, hσ0, e₀, mkScalar_one, mkScalar_zero]
      · simp only [B_perm, e, Fin.cons_succ, Fin.cons_zero]
        have hyj := hy_eq_t j
        dsimp only [y] at hyj
        rw [← hyj]; ring

/-- **TARGET 1B — THEOREM 2.6(a) (Exact $k$-Fold Simultaneous Surjectivity in `R1Quot p`):**
For ANY $\mathbb{F}_p$-linearly independent $x_0, \dots, x_{k-1} \in R_1$:
there exists an exact sharp echelon valuation threshold $V_{\max} \in [0, 1)$ (equal to
$\max_{c \in \mathbb{F}_p^k \setminus \{0\}} v(\sum c_i x_i)$ when $k \ge 1$) such that
for EVERY $r < 1 - V_{\max}$ and EVERY target tuple $c : \mathrm{Fin}\,k \to R_1$:
there exists $m \in \mathfrak{m}_{R_1}^{> r}$ satisfying $x_i m - c_i \in H$ for all $i$! -/
theorem R1_kfold_simultaneous_surj (p : ℕ) [Fact p.Prime] {k : ℕ}
    (x : Fin k → R1Quot p) (hlin : FpLinIndep p x) :
    ∃ (Vmax : ℚ) (_hV1 : Vmax < 1),
      (∀ (c : Fin k → ZMod p) (q : ℚ) (hq1 : q < 1),
        HasLeadingVal p q hq1 (∑ i : Fin k, mkScalar p (c i) * x i) → q ≤ Vmax) ∧
      (∀ r : ℚ, r < 1 - Vmax → ∀ c : Fin k → R1Quot p,
        ∃ m : R1Quot p, R1ValGt p r m ∧ ∀ i : Fin k, InH p (x i * m - c i)) := by
  obtain ⟨a, ha1, e, A, B, hmono, he_lead, he_eq, hx_eq⟩ := R1_fp_echelon_basis p k x hlin
  cases k with
  | zero =>
    refine ⟨0, one_pos, fun c q hq1 hlead => ?_, fun r _ _ => ⟨0, r1ValGt_zero p r, fun i => Fin.elim0 i⟩⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hlead
    exact (hlead.1 (r1Coeff_zero p q hq1)).elim
  | succ k' =>
    let Vmax : ℚ := a (Fin.last k')
    have hV1 : Vmax < 1 := ha1 (Fin.last k')
    have ha_le : ∀ i : Fin (k' + 1), a i ≤ Vmax := fun i =>
      hmono.monotone (Fin.le_last i)
    refine ⟨Vmax, hV1, ?_, ?_⟩
    · -- Every nonzero `∑ c_i x_i` has leading valuation `≤ Vmax`!
      intro c q hq1 hlead
      -- Express `∑ c_i x_i = ∑ j, d_j e_j` where `d_j = ∑ i, c_i B i j`:
      let d : Fin (k' + 1) → ZMod p := fun j => ∑ i : Fin (k' + 1), c i * B i j
      have hsc_sum : ∀ (s : Finset (Fin (k' + 1))) (g : Fin (k' + 1) → ZMod p),
          mkScalar p (∑ i ∈ s, g i) = ∑ i ∈ s, mkScalar p (g i) := by
        intro s g; induction s using Finset.induction_on with
        | empty => simp [mkScalar_zero]
        | insert i s hi ihs => rw [Finset.sum_insert hi, Finset.sum_insert hi, mkScalar_add, ihs]
      have hrew : (∑ i : Fin (k' + 1), mkScalar p (c i) * x i) =
          ∑ j : Fin (k' + 1), mkScalar p (d j) * e j := by
        trans (∑ i : Fin (k' + 1), ∑ j : Fin (k' + 1), mkScalar p (c i) * (mkScalar p (B i j) * e j))
        · apply Finset.sum_congr rfl; intro i _; rw [hx_eq i, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        dsimp only [d]; rw [hsc_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [mkScalar_mul, mul_assoc]
      rw [hrew] at hlead
      -- If `d` were all 0, `∑ d_j e_j = 0`, contradicting `hlead.1`:
      classical
      let S := (Finset.univ : Finset (Fin (k' + 1))).filter (fun j => d j ≠ 0)
      have hSne : S.Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h0 : (∑ j : Fin (k' + 1), mkScalar p (d j) * e j) = 0 := by
          apply Finset.sum_eq_zero; intro j _
          have hdj : d j = 0 := by
            by_contra hne
            have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
            rw [hempty] at hmem; exact Finset.notMem_empty j hmem
          rw [hdj, mkScalar_zero, zero_mul]
        rw [h0] at hlead; exact hlead.1 (r1Coeff_zero p q hq1)
      let j₀ := S.min' hSne
      have hj₀S : j₀ ∈ S := Finset.min'_mem S hSne
      have hdj₀ : d j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
      -- Prove `HasLeadingVal p (a j₀) _ (∑ d_j e_j)`, so `q = a j₀ ≤ Vmax`!
      have hlead_j₀ : HasLeadingVal p (a j₀) (ha1 j₀) (∑ j : Fin (k' + 1), mkScalar p (d j) * e j) := by
        have hcsum (y : ℚ) (hy1 : y < 1) (s : Finset (Fin (k' + 1))) (g : Fin (k' + 1) → R1Quot p) :
            r1Coeff p y hy1 (∑ j ∈ s, g j) = ∑ j ∈ s, r1Coeff p y hy1 (g j) := by
          induction s using Finset.induction_on with
          | empty => simp [r1Coeff_zero]
          | insert j s hj ihs => rw [Finset.sum_insert hj, Finset.sum_insert hj, r1Coeff_add, ihs]
        have hsc_coeff (y : ℚ) (hy1 : y < 1) (u : ZMod p) (z : R1Quot p) :
            r1Coeff p y hy1 (mkScalar p u * z) = u * r1Coeff p y hy1 z := by
          induction z using Quotient.inductionOn' with
          | h g =>
            have hg_in : InR1 p g.1 := g.2
            have hg_mk : Quotient.mk'' g = mkR1 p g.1 hg_in := rfl
            rw [hg_mk, mkScalar, ← mkR1_mul, r1Coeff_mkR1, r1Coeff_mkR1,
              HahnSeries.coeff_single_mul, sub_zero]
        refine ⟨?_, fun y hy => ?_⟩
        · rw [hcsum, Finset.sum_eq_single j₀]
          · rw [hsc_coeff]; exact mul_ne_zero hdj₀ (he_lead j₀).1
          · intro j _ hjj₀
            by_cases hdj : d j = 0
            · rw [hdj, mkScalar_zero, zero_mul, r1Coeff_zero]
            · have hlt : j₀ < j := lt_of_le_of_ne
                (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩)) hjj₀.symm
              rw [hsc_coeff, (he_lead j).2 (a j₀) (hmono hlt), mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
        · rw [hcsum]; apply Finset.sum_eq_zero; intro j _
          by_cases hdj : d j = 0
          · rw [hdj, mkScalar_zero, zero_mul, r1Coeff_zero]
          · have hle : a j₀ ≤ a j := hmono.monotone
              (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩))
            rw [hsc_coeff, (he_lead j).2 y (lt_of_lt_of_le hy hle), mul_zero]
      rw [leadingVal_unique p hlead hlead_j₀]
      exact ha_le j₀
    · -- Simultaneous surjectivity for `r < 1 - Vmax`:
      intro r hr c
      have hr_all : ∀ i : Fin (k' + 1), r < 1 - a i := fun i => by linarith [ha_le i]
      let c_e : Fin (k' + 1) → R1Quot p := fun j => ∑ l : Fin (k' + 1), mkScalar p (A j l) * c l
      obtain ⟨m, hm_val, hm_H⟩ := R1_echelon_surj_kfold p (k' + 1) a ha1 hmono e he_lead r hr_all c_e
      -- Invert `A` via `B`: `x i * m - c i = ∑ j, B i j * (e j * m - c_e j)`!
      -- Wait: `∑ j, B i j * A j l = δ_{i l}` automatically from `x i = ∑ j, B i j * (∑ l, A j l * x l)` + `FpLinIndep p x`!
      have hBA : ∀ i l : Fin (k' + 1), (∑ j : Fin (k' + 1), B i j * A j l) = if l = i then 1 else 0 := by
        intro i
        have hsc_sum : ∀ (s : Finset (Fin (k' + 1))) (g : Fin (k' + 1) → ZMod p),
            mkScalar p (∑ j ∈ s, g j) = ∑ j ∈ s, mkScalar p (g j) := by
          intro s g; induction s using Finset.induction_on with
          | empty => simp [mkScalar_zero]
          | insert j s hj ihs => rw [Finset.sum_insert hj, Finset.sum_insert hj, mkScalar_add, ihs]
        have hzero : (∑ l : Fin (k' + 1),
            mkScalar p ((∑ j : Fin (k' + 1), B i j * A j l) - if l = i then 1 else 0) * x l) = 0 := by
          have h1 : (∑ l : Fin (k' + 1), mkScalar p (∑ j : Fin (k' + 1), B i j * A j l) * x l) = x i := by
            conv_rhs => rw [hx_eq i]
            simp_rw [he_eq, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro l _
            rw [hsc_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro j _
            rw [mkScalar_mul, mul_assoc]
          have h2 : (∑ l : Fin (k' + 1), mkScalar p (if l = i then 1 else 0) * x l) = x i := by
            rw [Finset.sum_eq_single i]
            · simp [mkScalar_one]
            · intro l _ hli; simp [hli, mkScalar_zero]
            · intro hnot; exact absurd (Finset.mem_univ i) hnot
          have hsc_sub (u v : ZMod p) : mkScalar p (u - v) = mkScalar p u - mkScalar p v := by
            rw [sub_eq_add_neg, mkScalar_add, sub_eq_add_neg]
            congr 1; apply eq_neg_of_add_eq_zero_left
            rw [← mkScalar_add, neg_add_cancel, mkScalar_zero]
          simp_rw [hsc_sub, sub_mul, Finset.sum_sub_distrib, h1, h2, sub_self]
        intro l
        exact sub_eq_zero.mp (hlin _ hzero l)
      refine ⟨m, hm_val, fun i => ?_⟩
      have hsc_sum : ∀ (s : Finset (Fin (k' + 1))) (g : Fin (k' + 1) → ZMod p),
          mkScalar p (∑ j ∈ s, g j) = ∑ j ∈ s, mkScalar p (g j) := by
        intro s g; induction s using Finset.induction_on with
        | empty => simp [mkScalar_zero]
        | insert j s hj ihs => rw [Finset.sum_insert hj, Finset.sum_insert hj, mkScalar_add, ihs]
      have hcomb : x i * m - c i = ∑ j : Fin (k' + 1), mkScalar p (B i j) * (e j * m - c_e j) := by
        have h1 : x i * m = ∑ j : Fin (k' + 1), mkScalar p (B i j) * (e j * m) := by
          conv_lhs => rw [hx_eq i, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _; ring
        have h2 : c i = ∑ j : Fin (k' + 1), mkScalar p (B i j) * c_e j := by
          dsimp only [c_e]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single i]
          · have h3 : (∑ j : Fin (k' + 1), mkScalar p (B i j) * (mkScalar p (A j i) * c i)) =
                mkScalar p (∑ j : Fin (k' + 1), B i j * A j i) * c i := by
              rw [hsc_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro j _; rw [mkScalar_mul, mul_assoc]
            rw [h3, hBA i i, ite_eq_left rfl, mkScalar_one, one_mul]
          · intro l _ hli
            have h3 : (∑ j : Fin (k' + 1), mkScalar p (B i j) * (mkScalar p (A j l) * c l)) =
                mkScalar p (∑ j : Fin (k' + 1), B i j * A j l) * c l := by
              rw [hsc_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro j _; rw [mkScalar_mul, mul_assoc]
            rw [h3, hBA i l, ite_eq_right hli, mkScalar_zero, zero_mul]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        rw [h1, h2, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hcomb]
      exact inH_sum p _ _ fun j _ => inH_smul p (B i j) (hm_H j)

/-- **TARGET 1B — THEOREM 2.6(b) ($k$-Fold Intersection Density $(H_{x_0} \cap \dots \cap H_{x_{k-1}}) + \mathfrak{m}_{R_1}^{> r} = R_1$):**
For EVERY $\mathbb{F}_p$-linearly independent tuple $x : \mathrm{Fin}\,k \to R_1$ and EVERY $r < 1 - V_{\max}$:
$$(H_{x_0} \cap \dots \cap H_{x_{k-1}}) + \mathfrak{m}_{R_1}^{> r} = R_1!$$ -/
theorem R1_kfold_intersection_dense (p : ℕ) [Fact p.Prime] {k : ℕ}
    (x : Fin k → R1Quot p) (hlin : FpLinIndep p x) :
    ∃ (Vmax : ℚ) (_hV1 : Vmax < 1),
      (∀ (c : Fin k → ZMod p) (q : ℚ) (hq1 : q < 1),
        HasLeadingVal p q hq1 (∑ i : Fin k, mkScalar p (c i) * x i) → q ≤ Vmax) ∧
      (∀ r : ℚ, r < 1 - Vmax → ∀ f : R1Quot p,
        ∃ w m : R1Quot p, (∀ i : Fin k, InHx p (x i) w) ∧ R1ValGt p r m ∧ w + m = f) := by
  obtain ⟨Vmax, hV1, hmax, hsurj⟩ := R1_kfold_simultaneous_surj p x hlin
  refine ⟨Vmax, hV1, hmax, fun r hr f => ?_⟩
  obtain ⟨m, hm_val, hm_H⟩ := hsurj r hr (fun i => x i * f)
  refine ⟨f - m, m, fun i => ?_, hm_val, by ring⟩
  unfold InHx
  have hrew : x i * (f - m) = -(x i * m - x i * f) := by ring
  rw [hrew]; exact inH_neg p (hm_H i)

/-- **TARGET 1B — THEOREM 2.6(c) (Sharpness Counterexample at $r \ge 1 - V_{\max}$):**
For ANY $x : \mathrm{Fin}\,k \to R_1$, if SOME $\mathbb{F}_p$-linear combination $y = \sum c_i x_i$
has leading valuation $V < 1$, then for EVERY $r \ge 1 - V$,
$$(H_{x_0} \cap \dots \cap H_{x_{k-1}}) + \mathfrak{m}_{R_1}^{> r} \neq R_1!$$
In particular, $r < 1 - V_{\max}$ is EXACTLY sharp — and for $x_0 = 1$, $x_1 = 1 + t^{1/p}$
(where $1 - \max_i v(x_i) = 1$ yet $V_{\max} = v(x_1 - x_0) = 1/p$), density FAILS at every
$r \ge 1 - 1/p$! -/
theorem R1_kfold_density_sharp (p : ℕ) [Fact p.Prime] {k : ℕ}
    (x : Fin k → R1Quot p) (c : Fin k → ZMod p)
    {V : ℚ} (hV1 : V < 1)
    (hy : HasLeadingVal p V hV1 (∑ i : Fin k, mkScalar p (c i) * x i))
    {r : ℚ} (hr : 1 - V ≤ r) :
    ∃ f : R1Quot p, ¬ ∃ w m : R1Quot p,
      (∀ i : Fin k, InHx p (x i) w) ∧ R1ValGt p r m ∧ w + m = f := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let y : R1Quot p := ∑ i : Fin k, mkScalar p (c i) * x i
  obtain ⟨fy, hfy⟩ : ∃ fy : R1Subring p, Quotient.mk'' fy = y := Quotient.exists_rep y
  have hfy_in : InR1 p fy.1 := fy.2
  have hy_eq : (∑ i : Fin k, mkScalar p (c i) * x i) = mkR1 p fy.1 hfy_in := hfy.symm
  rw [hy_eq] at hy
  -- Isolate leading term `fy.coeff V * t^V` using `f = t^{1 - V - 1/p^M}` so `y * f` is a SINGLE monomial `< 1`!
  have hV_supp : V ∈ fy.1.support := mem_supp.mpr hy.1
  have hV0 : 0 ≤ V := (hfy_in.1 V hV_supp).1
  have hVp : IsZInvP p V := (hfy_in.1 V hV_supp).2
  let fy_t : HSeries p := truncOne fy.1
  have hfyt_R1 : InR1 p fy_t := inR1_truncOne hfy_in
  let r_hi : HSeries p := fy_t - HahnSeries.single V (fy.1.coeff V)
  have hrhi_R1 : InR1 p r_hi := inR1_sub hfyt_R1 (inR1_single hV0 hVp _)
  have hrhi_gt : ∀ q ∈ r_hi.support, V < q := fun q hq => by
    dsimp only [r_hi, fy_t] at hq
    rw [mem_supp, HahnSeries.coeff_sub, truncOne_coeff, HahnSeries.coeff_single] at hq
    by_cases hqV : q = V
    · subst hqV; rw [ite_eq_left hV1, ite_eq_left rfl, sub_self] at hq; exact (hq rfl).elim
    · rw [ite_eq_right hqV, sub_zero] at hq
      split_ifs at hq with hq1
      · by_contra hle; exact hq (hy.2 q (lt_of_le_of_ne (not_lt.mp hle) hqV))
      · exact (hq rfl).elim
  obtain ⟨η, hη_pos, hrhi_ge⟩ : ∃ η : ℚ, 0 < η ∧ ∀ q ∈ r_hi.support, V + η ≤ q := by
    by_cases hempty : r_hi.support = ∅
    · exact ⟨1, one_pos, fun q hq => by rw [hempty] at hq; exact hq.elim⟩
    · classical
      let S := hrhi_R1.2.toFinset
      have hSne : S.Nonempty := by
        obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hempty
        exact ⟨q, hrhi_R1.2.mem_toFinset.mpr hq⟩
      let qm := S.min' hSne
      refine ⟨qm - V, by linarith [hrhi_gt qm (hrhi_R1.2.mem_toFinset.mp (Finset.min'_mem S hSne))],
        fun q hq => by linarith [Finset.min'_le S q (hrhi_R1.2.mem_toFinset.mpr hq)]⟩
  let Bnd : ℚ := min η (1 - V)
  have hBnd_pos : 0 < Bnd := lt_min hη_pos (by linarith)
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((1 : ℚ) / Bnd)
  let M : ℕ := max M0 1
  set δ : ℚ := 1 / (p : ℚ) ^ M
  have hδ_pos : 0 < δ := div_pos one_pos (pow_pos hp_pos M)
  have hδ_lt : δ < Bnd := by
    have hnat : M0 ≤ p ^ M := le_trans (le_max_left M0 1)
      (le_trans (Nat.lt_two_pow_self (n := M)).le (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le M))
    have h2 : (M0 : ℚ) ≤ (p : ℚ) ^ M := by exact_mod_cast hnat
    dsimp only [δ]; rw [div_lt_iff₀ (pow_pos hp_pos M)]
    have h3 := (div_lt_iff₀ hBnd_pos).mp (lt_of_lt_of_le hM0 h2); linarith
  have hδ_η : δ < η := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_1mV : δ < 1 - V := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  have hδp : IsZInvP p δ := ⟨1, M, by simp [δ]⟩
  let e_exp : ℚ := 1 - V - δ
  let f : R1Quot p := monomR1 p e_exp (by dsimp only [e_exp]; linarith)
    (isZInvP_sub (isZInvP_sub (isZInvP_one p) hVp) hδp)
  refine ⟨f, ?_⟩
  rintro ⟨w, m, hw, hm_val, hwm⟩
  have hyw_H : InH p (mkR1 p fy.1 hfy_in * w) := by
    rw [← hy_eq, Finset.sum_mul]
    exact inH_sum p _ _ fun i _ => by rw [mul_assoc]; exact inH_smul p (c i) (hw i)
  have hym_0 : mkR1 p fy.1 hfy_in * m = 0 :=
    mul_eq_zero_of_leadingVal_valGt p hy (r1ValGt_mono p hr hm_val)
  have hyf_H : InH p (mkR1 p fy.1 hfy_in * f) := by
    rw [← hwm, mul_add, hym_0, add_zero]; exact hyw_H
  have hyf_single : mkR1 p fy.1 hfy_in * f =
      mkR1 p (HahnSeries.single (1 - δ) (fy.1.coeff V))
        (inR1_single (by linarith) (isZInvP_sub (isZInvP_one p) hδp) _) := by
    have hfy_eq : mkR1 p fy.1 hfy_in = mkR1 p fy_t hfyt_R1 :=
      (mkR1_eq_iff p hfy_in hfyt_R1).mpr (truncEq_symm (truncOne_truncEq fy.1))
    dsimp only [f, monomR1]
    rw [hfy_eq, ← mkR1_mul, mkR1_eq_iff]
    have hdec : fy_t * tQ p e_exp = HahnSeries.single (1 - δ) (fy.1.coeff V) + r_hi * tQ p e_exp := by
      have h1 : fy_t = HahnSeries.single V (fy.1.coeff V) + r_hi := by dsimp only [r_hi]; ring
      conv_lhs => rw [h1, add_mul, HahnSeries.single_mul_single, mul_one]
      rw [show V + e_exp = 1 - δ by dsimp only [e_exp]; ring]
    intro q hq; rw [hdec, HahnSeries.coeff_add]
    have hr0 : (r_hi * tQ p e_exp).coeff q = 0 := by
      by_contra hne; rw [mul_comm, HahnSeries.coeff_single_mul, one_mul] at hne
      have hge := hrhi_ge (q - e_exp) (mem_supp.mpr hne)
      dsimp only [e_exp] at hge; linarith
    rw [hr0, add_zero]
  rw [hyf_single, inH_mkR1_iff] at hyf_H
  exact R1_crit_single_monomial_not_solvable p (by linarith) (by linarith)
    (isZInvP_sub (isZInvP_one p) hδp) hy.1 hyf_H

/-- **TARGET 1B — THEOREM 2.7 (Exact Unconditional Characterization of $(H_{x_0} \cap \dots \cap H_{x_{k-1}}) + H_z = R_1$):**
For EVERY prime $p$, EVERY $\mathbb{F}_p$-linearly independent $x : \mathrm{Fin}\,k \to R_1$, and
EVERY nonzero $z \in R_1$:
$$(H_{x_0} \cap \dots \cap H_{x_{k-1}}) + H_z = R_1 \;\Longleftrightarrow\; z \notin \mathrm{span}_{\mathbb{F}_p}(x_0, \dots, x_{k-1})!$$
ZERO extra valuation hypothesis on $z$ is needed! -/
theorem R1_kfold_inter_add_Hz_iff (p : ℕ) [Fact p.Prime] {k : ℕ}
    (x : Fin k → R1Quot p) (hlin : FpLinIndep p x) {z : R1Quot p} (hz : z ≠ 0) :
    (∀ f : R1Quot p, ∃ w₁ w₂ : R1Quot p,
      (∀ i : Fin k, InHx p (x i) w₁) ∧ InHx p z w₂ ∧ w₁ + w₂ = f) ↔
    (¬ ∃ c : Fin k → ZMod p, z = ∑ i : Fin k, mkScalar p (c i) * x i) := by
  constructor
  · rintro hsum ⟨c, rfl⟩
    -- `z = ∑ c_i x_i ≠ 0` has some leading valuation `V < 1`, so `H_{x_0} ∩ ... ⊆ H_z ⊊ R_1`!
    obtain ⟨V, hV1, _, _, hy⟩ := exists_leadingVal_of_ne_zero p hz
    obtain ⟨f, hno⟩ := R1_kfold_density_sharp p x c hV1 hy (r := 1) (by linarith)
    obtain ⟨w₁, w₂, hw₁, hw₂, hwm⟩ := hsum f
    -- `z * w₁ ∈ H` and `z * w₂ ∈ H`, hence `z * f ∈ H`, contradicting `hno`? Wait: `f = f + 0` with `0 ∈ m^{> 1}`!
    have hzf : InH p ((∑ i : Fin k, mkScalar p (c i) * x i) * f) := by
      have h1 : InH p ((∑ i : Fin k, mkScalar p (c i) * x i) * w₁) := by
        rw [Finset.sum_mul]
        exact inH_sum p _ _ fun i _ => by rw [mul_assoc]; exact inH_smul p (c i) (hw₁ i)
      rw [← hwm, mul_add]
      exact inH_add p h1 hw₂
    -- Actually prove directly `∃ f, ¬ InHx p z f` via `R1_kfold_density_sharp` for `k = 1`, `x = ![z]`!
    obtain ⟨f', hno'⟩ := R1_kfold_density_sharp p (fun _ : Fin 1 => ∑ i : Fin k, mkScalar p (c i) * x i)
      (fun _ => 1) hV1 (by simpa [mkScalar_one] using hy) (r := 1) (by linarith)
    obtain ⟨u₁, u₂, hu₁, hu₂, hu12⟩ := hsum f'
    apply hno'
    refine ⟨f', 0, fun j => ?_, r1ValGt_zero p 1, add_zero f'⟩
    fin_cases j; unfold InHx
    have h1 : InH p ((∑ i : Fin k, mkScalar p (c i) * x i) * u₁) := by
      rw [Finset.sum_mul]
      exact inH_sum p _ _ fun i _ => by rw [mul_assoc]; exact inH_smul p (c i) (hu₁ i)
    rw [← hu12, mul_add]
    exact inH_add p h1 hu₂
  · intro hnotspan f
    -- Form the `(k + 1)`-tuple `x' := Fin.snoc x z`, which is `ZMod p`-linearly independent!
    let x' : Fin (k + 1) → R1Quot p := Fin.snoc x z
    have hlin' : FpLinIndep p x' := by
      intro c hsum
      rw [Fin.sum_univ_castSucc] at hsum
      simp only [x', Fin.snoc_castSucc, Fin.snoc_last] at hsum
      have hclast : c (Fin.last k) = 0 := by
        by_contra hne
        apply hnotspan
        refine ⟨fun i => -(c (Fin.last k))⁻¹ * c i.castSucc, ?_⟩
        have hmul := congrArg (mkScalar p (c (Fin.last k))⁻¹ * ·) hsum
        rw [mul_zero, mul_add, ← mul_assoc, ← mkScalar_mul, inv_mul_cancel₀ hne, mkScalar_one,
          one_mul, Finset.mul_sum] at hmul
        have hsc_neg (u : ZMod p) : mkScalar p (-u) = -mkScalar p u := by
          apply eq_neg_of_add_eq_zero_left
          rw [← mkScalar_add, neg_add_cancel, mkScalar_zero]
        have heq_neg : z = -(∑ i : Fin k, mkScalar p ((c (Fin.last k))⁻¹ * c i.castSucc) * x i) := by
          apply eq_neg_of_add_eq_zero_right
          convert hmul using 1
          congr 1; apply Finset.sum_congr rfl; intro i _
          rw [← mul_assoc, ← mkScalar_mul]
        rw [heq_neg, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro i _
        dsimp only
        rw [← neg_mul, ← hsc_neg, neg_mul]
      rw [hclast, mkScalar_zero, zero_mul, add_zero] at hsum
      intro i
      refine Fin.lastCases hclast (fun j => hlin (fun l => c l.castSucc) hsum j) i
    -- Apply `(k + 1)`-fold simultaneous surjectivity to `x'` at `r := 0 < 1 - Vmax` with target `(0, ..., 0, z * f)`!
    obtain ⟨Vmax, hV1, _, hsurj⟩ := R1_kfold_simultaneous_surj p x' hlin'
    obtain ⟨w₁, _, hw₁_H⟩ := hsurj 0 (by linarith) (Fin.snoc (fun _ : Fin k => (0 : R1Quot p)) (z * f))
    refine ⟨w₁, f - w₁, fun i => ?_, ?_, by ring⟩
    · have hi := hw₁_H i.castSucc
      simp only [x', Fin.snoc_castSucc, sub_zero] at hi
      exact hi
    · have hl := hw₁_H (Fin.last k)
      simp only [x', Fin.snoc_last] at hl
      unfold InHx
      have hrew : z * (f - w₁) = -(z * w₁ - z * f) := by ring
      rw [hrew]; exact inH_neg p hl

/-- **TARGET 1B — COROLLARY 2.8 ($H_x + H_y = R_1$ for All $\mathbb{F}_p$-Independent $x, y \in R_1$):** -/
theorem R1_Hx_add_Hy_eq_univ (p : ℕ) [Fact p.Prime] {x y : R1Quot p}
    (hxy : ∀ a b : ZMod p, mkScalar p a * x + mkScalar p b * y = 0 → a = 0 ∧ b = 0) :
    ∀ f : R1Quot p, ∃ w₁ w₂ : R1Quot p, InHx p x w₁ ∧ InHx p y w₂ ∧ w₁ + w₂ = f := by
  have hx_lin : FpLinIndep p (fun _ : Fin 1 => x) := fun c hsum i => by
    fin_cases i
    rw [Fin.sum_univ_one] at hsum
    exact (hxy (c 0) 0 (by simpa [mkScalar_zero] using hsum)).1
  have hy_ne : y ≠ 0 := fun h0 =>
    one_ne_zero (hxy 0 1 (by simp [h0, mkScalar_zero])).2
  have hnot : ¬ ∃ c : Fin 1 → ZMod p, y = ∑ i : Fin 1, mkScalar p (c i) * x := by
    rintro ⟨c, hy_eq⟩
    rw [Fin.sum_univ_one] at hy_eq
    have h0 : mkScalar p (c 0) * x + mkScalar p (-1) * y = 0 := by
      have hneg : mkScalar p (-1) = (-1 : R1Quot p) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← mkScalar_one, ← mkScalar_add, neg_add_cancel, mkScalar_zero]
      rw [hneg, hy_eq]; ring
    exact neg_ne_zero.mpr one_ne_zero (hxy (c 0) (-1) h0).2
  intro f
  obtain ⟨w₁, w₂, hw₁, hw₂, hsum⟩ := (R1_kfold_inter_add_Hz_iff p (fun _ : Fin 1 => x) hx_lin hy_ne).mpr hnot f
  exact ⟨w₁, w₂, hw₁ 0, hw₂, hsum⟩

end SubcriticalAndKFoldDensity

/-!
## Section 3: Target 1C — 4-Tier Intermediate $\omega$-Hahn Cartography

This section formalizes:
- **Part 3A:** Explicit finite-extension collapse $R(L(\alpha_{\mathrm{AS}})) \cong R_1$ via
  $s = w^{-1}$, $t = s^p / (1 - s^{p-1})$, exact truncation isomorphism `asExtTruncEquiv` (and
  general $p$-power rescaling `R1_pow_scale_trunc_equiv`), and the explicit injective
  non-elementary ring endomorphism `asExtEmbed : R1Quot p →+* R1Quot p` killing the critical
  Artin–Schreier obstruction.
- **Part 3B:** The general first-order Directed-Union $\forall\exists$-Barrier
  (`directed_union_ae_preservation`, `directed_union_exists_eq`), the genuine commutative ring
  `RHahnQuot p`, injective embedding `r1ToRHahn`, ring-language specialization, and
  $\mathrm{Th}_\exists(R_1) = \mathrm{Th}_\exists(R_{\mathrm{Hahn}})$ via directed-union
  $R(M_{\mathrm{alg}}) \equiv R_{\mathrm{Hahn}}$.
- **Part 3C ($p = 2$):** $\mathrm{Hom}_{C_3}(\mathbb{F}_4, \mathbb{F}_2) = 0$, elementary
  preservation of ALL Artin–Schreier classes under degree-4 Moore root adjunction, explicit
  zero-axiom construction of the complete-tower intermediate field $M_{M4} \le \mathbb{F}_2((t^{\mathbb{Q}}))$
  and its residue ring `RM4Quot`, and the complete parameter-free $\exists\forall$ 3-way
  separation of `R1Quot 2`, `RM4Quot`, and `RHahnQuot 2` via `ThetaMoore4` and `ThetaAS`.
- **Part 3D:** Finite-layer non-leakage schema $\Phi_N$, unconditional proof `R1_satisfies_PhiN`
  for all primes $p$ and all $N \ge 1$, and `RHahn_falsifies_PhiN`.
-/

section FourTierCartography

open scoped FirstOrder

theorem R1Quot_charP (p : ℕ) [Fact p.Prime] : CharP (R1Quot p) p := by
  refine ⟨fun n => ?_⟩
  have hcast : (n : R1Quot p) = mkScalar p (n : ZMod p) := by
    induction n with
    | zero => simp [mkScalar_zero]
    | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]
  rw [hcast]
  constructor
  · intro h0
    have hc := congrArg (r1Coeff p 0 one_pos) h0
    rw [mkScalar, r1Coeff_mkR1, HahnSeries.coeff_single_same, r1Coeff_zero] at hc
    exact (ZMod.natCast_eq_zero_iff n p).mp hc
  · intro hdvd
    rw [(ZMod.natCast_eq_zero_iff n p).mpr hdvd, mkScalar_zero]

/-! ### Part 3A: Explicit Finite-Extension Collapse $R(L(\alpha_{\mathrm{AS}})) \cong R_1$ -/

/-- The geometric unit series $u_{\mathrm{as}}(s) = (1 - s^{p-1})^{-1} = \sum_{k \ge 0} s^{k(p-1)}$
inside `HSeries p`. -/
def asExtUnit (p : ℕ) [Fact p.Prime] : HSeries p := by
  classical
  exact HahnSeries.mk
    (fun q => if ∃ k : ℕ, q = (k : ℚ) * ((p : ℚ) - 1) then (1 : ZMod p) else 0)
    ((isPWO_range_strictMono (fun k : ℕ => (k : ℚ) * ((p : ℚ) - 1)) (by
      intro k₁ k₂ hk
      have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hk' : (k₁ : ℚ) < (k₂ : ℚ) := by exact_mod_cast hk
      nlinarith)).mono fun q hq => by
        simp only [Function.mem_support] at hq
        split_ifs at hq with hex
        · obtain ⟨k, rfl⟩ := hex; exact ⟨k, rfl⟩
        · exact (hq rfl).elim)

/-- The parameter $t = s^p / (1 - s^{p-1}) = \sum_{k \ge 0} s^{p + k(p-1)}$ inside `HSeries p`
expressing the base uniformizer $t$ in terms of the AS uniformizer $s = w^{-1}$. -/
def asExtT (p : ℕ) [Fact p.Prime] : HSeries p :=
  tQ p (p : ℚ) * asExtUnit p

theorem inRHahn_asExtUnit (p : ℕ) [Fact p.Prime] : InRHahn p (asExtUnit p) := by
  classical
  intro q hq
  rw [mem_supp] at hq
  change (if ∃ k : ℕ, q = (k : ℚ) * ((p : ℚ) - 1) then (1 : ZMod p) else 0) ≠ 0 at hq
  split_ifs at hq with hex
  · obtain ⟨k, rfl⟩ := hex
    have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    refine ⟨by positivity, isZInvP_mul (isZInvP_intCast p k)
      (isZInvP_sub ⟨p, 0, by simp⟩ (isZInvP_one p))⟩
  · exact (hq rfl).elim

theorem asExtUnit_mul_inv (p : ℕ) [Fact p.Prime] :
    (1 - tQ p ((p : ℚ) - 1)) * asExtUnit p = 1 := by
  classical
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  ext q
  rw [sub_mul, one_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul]
  change (if ∃ k : ℕ, q = (k : ℚ) * ((p : ℚ) - 1) then (1 : ZMod p) else 0) -
    (if ∃ k : ℕ, q - ((p : ℚ) - 1) = (k : ℚ) * ((p : ℚ) - 1) then (1 : ZMod p) else 0) =
    (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff q
  rw [HahnSeries.coeff_single]
  by_cases h0 : q = 0
  · subst h0
    have h1 : ∃ k : ℕ, (0 : ℚ) = (k : ℚ) * ((p : ℚ) - 1) := ⟨0, by simp⟩
    have h2 : ¬ ∃ k : ℕ, (0 : ℚ) - ((p : ℚ) - 1) = (k : ℚ) * ((p : ℚ) - 1) := by
      rintro ⟨k, hk⟩; have : (0 : ℚ) ≤ (k : ℚ) * ((p : ℚ) - 1) := by positivity
      linarith
    rw [ite_eq_left h1, ite_eq_right h2, sub_zero, ite_eq_left rfl]
  · rw [ite_eq_right h0]
    by_cases h1 : ∃ k : ℕ, q = (k : ℚ) * ((p : ℚ) - 1)
    · obtain ⟨k, rfl⟩ := h1
      have hk_ne : k ≠ 0 := fun hk0 => h0 (by simp [hk0])
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      have h1' : ∃ j : ℕ, ((m + 1 : ℕ) : ℚ) * ((p : ℚ) - 1) = (j : ℚ) * ((p : ℚ) - 1) := ⟨m + 1, rfl⟩
      have h2' : ∃ j : ℕ, ((m + 1 : ℕ) : ℚ) * ((p : ℚ) - 1) - ((p : ℚ) - 1) = (j : ℚ) * ((p : ℚ) - 1) :=
        ⟨m, by push_cast; ring⟩
      rw [ite_eq_left h1', ite_eq_left h2', sub_self]
    · have h2 : ¬ ∃ j : ℕ, q - ((p : ℚ) - 1) = (j : ℚ) * ((p : ℚ) - 1) := by
        rintro ⟨j, hj⟩; apply h1; refine ⟨j + 1, ?_⟩; push_cast; linarith
      rw [ite_eq_right h1, ite_eq_right h2, sub_self]

/-- **TARGET 1C — PART 3A (Exact Field Identity for $L(\alpha_{\mathrm{AS}})$):**
With $w = s^{-1} = t_s^{-1}$ and $t = s^p / (1 - s^{p-1}) = \mathrm{asExtT}\, p$, we have
$(w^p - w) \cdot t = 1$ identically in `HSeries p` (i.e. $w^p - w = t^{-1}$). -/
theorem asExt_field_identity (p : ℕ) [Fact p.Prime] :
    (tQ p (-1) ^ p - tQ p (-1)) * asExtT p = 1 := by
  have hwp : tQ p (-1) ^ p = tQ p (-(p : ℚ)) := by
    rw [tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_neg_one]
  have hfac : tQ p (-1) ^ p - tQ p (-1) = tQ p (-(p : ℚ)) * (1 - tQ p ((p : ℚ) - 1)) := by
    rw [hwp, mul_sub, mul_one, tQ, tQ, tQ, HahnSeries.single_mul_single, one_mul,
      show -(p : ℚ) + ((p : ℚ) - 1) = -1 by ring]
  calc
    (tQ p (-1) ^ p - tQ p (-1)) * asExtT p
        = tQ p (-(p : ℚ)) * ((1 - tQ p ((p : ℚ) - 1)) * (tQ p (p : ℚ) * asExtUnit p)) := by
            rw [hfac, asExtT]; ring
    _ = (tQ p (-(p : ℚ)) * tQ p (p : ℚ)) * ((1 - tQ p ((p : ℚ) - 1)) * asExtUnit p) := by ring
    _ = 1 * 1 := by
          rw [asExtUnit_mul_inv p, tQ, tQ, HahnSeries.single_mul_single, neg_add_cancel, one_mul]
          rfl
    _ = 1 := one_mul 1

/-- Scaling ring homomorphism `scaleSeriesHom p c hc : HSeries p →+* HSeries p` sending
$t^q \mapsto t^{q / c}$ (so `(scaleSeriesHom p c hc f).coeff q = f.coeff (c * q)`). -/
def scaleSeries (p : ℕ) [Fact p.Prime] (c : ℚ) (hc : 0 < c) (f : HSeries p) : HSeries p :=
  HahnSeries.mk (fun q => f.coeff (c * q)) (by
    have hsub : Function.support (fun q => f.coeff (c * q)) ⊆ (fun r => r / c) '' f.support := by
      intro q hq
      simp only [Function.mem_support] at hq
      exact ⟨c * q, mem_supp.mpr hq, mul_div_cancel_left₀ q hc.ne'⟩
    have hmono : Monotone (fun r : ℚ => r / c) := fun a b hab =>
      div_le_div_of_nonneg_right hab hc.le
    exact (f.isPWO_support.image_of_monotone hmono).mono hsub)

theorem scaleSeries_coeff (p : ℕ) [Fact p.Prime] {c : ℚ} (hc : 0 < c) (f : HSeries p) (q : ℚ) :
    (scaleSeries p c hc f).coeff q = f.coeff (c * q) := rfl

def scaleSeriesHom (p : ℕ) [Fact p.Prime] (c : ℚ) (hc : 0 < c) : HSeries p →+* HSeries p where
  toFun := scaleSeries p c hc
  map_one' := by
    ext q; rw [scaleSeries_coeff]
    change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff (c * q) =
      (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff q
    rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
    have hiff : c * q = 0 ↔ q = 0 := by simp [hc.ne']
    by_cases hq : q = 0
    · simp [hq]
    · have hcq : c * q ≠ 0 := mt hiff.mp hq
      simp [hq, hcq]
  map_mul' f g := by
    ext q; rw [scaleSeries_coeff, HahnSeries.coeff_mul, HahnSeries.coeff_mul]
    symm
    apply Finset.sum_bij (fun y _ => (c * y.1, c * y.2))
    · intro y hy
      rw [Finset.mem_antidiagonal] at hy ⊢
      refine ⟨?_, ?_, by rw [← mul_add, hy.2.2]⟩
      · exact mem_supp.mpr (mem_supp.mp hy.1)
      · exact mem_supp.mpr (mem_supp.mp hy.2.1)
    · intro y₁ _ y₂ _ heq
      have h1 : c * y₁.1 = c * y₂.1 := congrArg Prod.fst heq
      have h2 : c * y₁.2 = c * y₂.2 := congrArg Prod.snd heq
      exact Prod.ext (mul_left_cancel₀ hc.ne' h1) (mul_left_cancel₀ hc.ne' h2)
    · intro x hx
      rw [Finset.mem_antidiagonal] at hx
      refine ⟨(x.1 / c, x.2 / c), ?_, Prod.ext (mul_div_cancel₀ _ hc.ne') (mul_div_cancel₀ _ hc.ne')⟩
      rw [Finset.mem_antidiagonal]
      refine ⟨?_, ?_, by rw [← add_div, hx.2.2, mul_div_cancel_left₀ q hc.ne']⟩
      · rw [mem_supp, scaleSeries_coeff, mul_div_cancel₀ _ hc.ne']; exact mem_supp.mp hx.1
      · rw [mem_supp, scaleSeries_coeff, mul_div_cancel₀ _ hc.ne']; exact mem_supp.mp hx.2.1
    · intro y _; rfl
  map_zero' := by ext q; simp [scaleSeries_coeff]
  map_add' f g := by ext q; simp [scaleSeries_coeff]

/-- The truncation ideal $(s^m)$ inside `R1Subring p` for any positive threshold `m > 0`. -/
def R1MTruncIdeal (p : ℕ) [Fact p.Prime] (m : ℚ) : Ideal (R1Subring p) where
  carrier := {f | ∀ q < m, f.1.coeff q = 0}
  add_mem' {a b} ha hb q hq := by
    change (a.1 + b.1).coeff q = 0
    rw [HahnSeries.coeff_add, ha q hq, hb q hq, add_zero]
  zero_mem' q _ := by change (0 : HSeries p).coeff q = 0; simp
  smul_mem' c {x} hx q hq := by
    change (c.1 * x.1).coeff q = 0
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero; intro t ht
    rw [Finset.mem_antidiagonal] at ht
    have ht1_nn := (c.2.1 t.1 ht.1).1
    rw [hx t.2 (by linarith [ht.2.2]), mul_zero]

/-- The truncated quotient ring $\mathbb{F}_p[s^{1/p^\infty}] / (s^m)$. -/
abbrev RmQuot (p : ℕ) [Fact p.Prime] (m : ℚ) := R1Subring p ⧸ R1MTruncIdeal p m

/-- Inside $\mathcal{O}_{H} = \mathrm{InRHahn}\, p$, the ideal generated by $t = s^p / (1 - s^{p-1})$
equals the ideal generated by $s^p$ (every $f \in \mathrm{InRHahn}\, p$ is divisible by `asExtT p`
in `InRHahn p` iff it vanishes below `p`). -/
theorem asExtT_ideal_eq_s_pow_p (p : ℕ) [Fact p.Prime] {f : HSeries p} (hf : InRHahn p f) :
    (∃ g : HSeries p, InRHahn p g ∧ f = asExtT p * g) ↔ (∀ q < (p : ℚ), f.coeff q = 0) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · rintro ⟨g, hg, rfl⟩ q hq
    rw [asExtT, mul_assoc, tQ, HahnSeries.coeff_single_mul, one_mul]
    have hprod : InRHahn p (asExtUnit p * g) := inRHahn_mul (inRHahn_asExtUnit p) hg
    by_contra hne
    have hnn := (hprod (q - (p : ℚ)) (mem_supp.mpr hne)).1
    linarith
  · intro hvan
    let h_shift : HSeries p := tQ p (-(p : ℚ)) * f
    have hh_R : InRHahn p h_shift := by
      intro q hq
      dsimp only [h_shift] at hq
      rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
      have hmem := mem_supp.mpr hq
      have hge : (p : ℚ) ≤ q + (p : ℚ) := by
        by_contra hlt; exact hq (hvan (q + (p : ℚ)) (not_le.mp hlt))
      have hzp : IsZInvP p q := by
        have := isZInvP_sub (hf _ hmem).2 (⟨p, 0, by simp⟩ : IsZInvP p (p : ℚ))
        rwa [add_sub_cancel_right] at this
      exact ⟨by linarith, hzp⟩
    let g : HSeries p := (1 - tQ p ((p : ℚ) - 1)) * h_shift
    have hinv_R : InRHahn p (1 - tQ p ((p : ℚ) - 1)) :=
      inRHahn_sub (inRHahn_single le_rfl (isZInvP_zero p) 1)
        (inRHahn_single (by linarith) (isZInvP_sub ⟨p, 0, by simp⟩ (isZInvP_one p)) 1)
    refine ⟨g, inRHahn_mul hinv_R hh_R, ?_⟩
    have htp_inv : tQ p (p : ℚ) * tQ p (-(p : ℚ)) = 1 := by
      rw [tQ, tQ, HahnSeries.single_mul_single, add_neg_cancel, one_mul]; rfl
    calc
      f = 1 * f := (one_mul f).symm
      _ = (tQ p (p : ℚ) * tQ p (-(p : ℚ))) * f := by rw [htp_inv]
      _ = tQ p (p : ℚ) * h_shift := by dsimp only [h_shift]; ring
      _ = tQ p (p : ℚ) * (1 * h_shift) := by rw [one_mul]
      _ = tQ p (p : ℚ) * (((1 - tQ p ((p : ℚ) - 1)) * asExtUnit p) * h_shift) := by
            rw [asExtUnit_mul_inv p]
      _ = asExtT p * g := by dsimp only [asExtT, g]; ring

/-- Helper: multiplying by `p^k` (`k : ℤ`) preserves `IsZInvP p`. -/
theorem isZInvP_mul_zpow (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : IsZInvP p q) (k : ℤ) :
    IsZInvP p ((p : ℚ) ^ k * q) := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    induction n with
    | zero => simpa using hq
    | succ n ih =>
      rw [pow_succ', mul_assoc]; exact isZInvP_mul_p ih
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [inv_mul_eq_div]
    exact isZInvP_div_pow_p hq (n + 1)

/-- **TARGET 1C — PART 3A ($p$-Power Rescaling & Finite-Extension Collapse):**
For EVERY `k : ℤ`, the rescaled quotient ring $\mathbb{F}_p[s^{1/p^\infty}] / (s^{p^k})$
is explicitly ring-isomorphic to $R_1 = \mathbb{F}_p[u^{1/p^\infty}] / (u)$ via $s^q \mapsto u^{q / p^k}$! -/
def R1_pow_scale_trunc_equiv (p : ℕ) [Fact p.Prime] (k : ℤ) :
    RmQuot p ((p : ℚ) ^ k) ≃+* R1Quot p := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc_pos : (0 : ℚ) < (p : ℚ) ^ k := zpow_pos hp_pos k
  have hci_pos : (0 : ℚ) < (p : ℚ) ^ (-k) := zpow_pos hp_pos (-k)
  let fwdSub : R1Subring p →+* R1Subring p :=
    { toFun := fun f => ⟨scaleSeriesHom p ((p : ℚ) ^ k) hc_pos f.1, by
        refine ⟨fun q hq => ?_, ?_⟩
        · rw [mem_supp] at hq
          change f.1.coeff ((p : ℚ) ^ k * q) ≠ 0 at hq
          have hmem := mem_supp.mpr hq
          refine ⟨by nlinarith [(f.2.1 _ hmem).1], ?_⟩
          have hzp := isZInvP_mul_zpow p (f.2.1 _ hmem).2 (-k)
          rwa [← mul_assoc, ← zpow_add₀ hp_pos.ne', neg_add_cancel, zpow_zero, one_mul] at hzp
        · have hsub : (scaleSeriesHom p ((p : ℚ) ^ k) hc_pos f.1).support ⊆
              (fun r => r / (p : ℚ) ^ k) '' f.1.support := by
            intro q hq
            rw [mem_supp] at hq; change f.1.coeff ((p : ℚ) ^ k * q) ≠ 0 at hq
            exact ⟨(p : ℚ) ^ k * q, mem_supp.mpr hq, mul_div_cancel_left₀ q hc_pos.ne'⟩
          exact (f.2.2.image _).subset hsub⟩
      map_one' := Subtype.ext (scaleSeriesHom p ((p : ℚ) ^ k) hc_pos).map_one
      map_mul' := fun a b => Subtype.ext ((scaleSeriesHom p ((p : ℚ) ^ k) hc_pos).map_mul a.1 b.1)
      map_zero' := Subtype.ext (scaleSeriesHom p ((p : ℚ) ^ k) hc_pos).map_zero
      map_add' := fun a b => Subtype.ext ((scaleSeriesHom p ((p : ℚ) ^ k) hc_pos).map_add a.1 b.1) }
  let bwdSub : R1Subring p →+* R1Subring p :=
    { toFun := fun f => ⟨scaleSeriesHom p ((p : ℚ) ^ (-k)) hci_pos f.1, by
        refine ⟨fun q hq => ?_, ?_⟩
        · rw [mem_supp] at hq
          change f.1.coeff ((p : ℚ) ^ (-k) * q) ≠ 0 at hq
          have hmem := mem_supp.mpr hq
          refine ⟨by nlinarith [(f.2.1 _ hmem).1], ?_⟩
          have hzp := isZInvP_mul_zpow p (f.2.1 _ hmem).2 k
          rwa [← mul_assoc, ← zpow_add₀ hp_pos.ne', add_neg_cancel, zpow_zero, one_mul] at hzp
        · have hsub : (scaleSeriesHom p ((p : ℚ) ^ (-k)) hci_pos f.1).support ⊆
              (fun r => r / (p : ℚ) ^ (-k)) '' f.1.support := by
            intro q hq
            rw [mem_supp] at hq; change f.1.coeff ((p : ℚ) ^ (-k) * q) ≠ 0 at hq
            exact ⟨(p : ℚ) ^ (-k) * q, mem_supp.mpr hq, mul_div_cancel_left₀ q hci_pos.ne'⟩
          exact (f.2.2.image _).subset hsub⟩
      map_one' := Subtype.ext (scaleSeriesHom p ((p : ℚ) ^ (-k)) hci_pos).map_one
      map_mul' := fun a b => Subtype.ext ((scaleSeriesHom p ((p : ℚ) ^ (-k)) hci_pos).map_mul a.1 b.1)
      map_zero' := Subtype.ext (scaleSeriesHom p ((p : ℚ) ^ (-k)) hci_pos).map_zero
      map_add' := fun a b => Subtype.ext ((scaleSeriesHom p ((p : ℚ) ^ (-k)) hci_pos).map_add a.1 b.1) }
  have hfb : ∀ f : R1Subring p, fwdSub (bwdSub f) = f := fun f => by
    apply Subtype.ext; ext q
    change f.1.coeff ((p : ℚ) ^ (-k) * ((p : ℚ) ^ k * q)) = f.1.coeff q
    rw [← mul_assoc, ← zpow_add₀ hp_pos.ne', neg_add_cancel, zpow_zero, one_mul]
  have hbf : ∀ f : R1Subring p, bwdSub (fwdSub f) = f := fun f => by
    apply Subtype.ext; ext q
    change f.1.coeff ((p : ℚ) ^ k * ((p : ℚ) ^ (-k) * q)) = f.1.coeff q
    rw [← mul_assoc, ← zpow_add₀ hp_pos.ne', add_neg_cancel, zpow_zero, one_mul]
  let fwd : RmQuot p ((p : ℚ) ^ k) →+* R1Quot p :=
    Ideal.Quotient.lift (R1MTruncIdeal p ((p : ℚ) ^ k))
      ((Ideal.Quotient.mk (R1TruncIdeal p)).comp fwdSub) (by
        intro f hf
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        intro q hq
        change f.1.coeff ((p : ℚ) ^ k * q) = 0
        exact hf ((p : ℚ) ^ k * q) (by nlinarith))
  let bwd : R1Quot p →+* RmQuot p ((p : ℚ) ^ k) :=
    Ideal.Quotient.lift (R1TruncIdeal p)
      ((Ideal.Quotient.mk (R1MTruncIdeal p ((p : ℚ) ^ k))).comp bwdSub) (by
        intro f hf
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        intro q hq
        change f.1.coeff ((p : ℚ) ^ (-k) * q) = 0
        have hlt : (p : ℚ) ^ (-k) * q < 1 := by
          have hmul := mul_lt_mul_of_pos_left hq hci_pos
          rwa [← zpow_add₀ hp_pos.ne', neg_add_cancel, zpow_zero] at hmul
        exact hf _ hlt)
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => by
        induction x using Quotient.inductionOn' with
        | h f =>
          change bwd (Ideal.Quotient.mk (R1TruncIdeal p) (fwdSub f)) = Ideal.Quotient.mk _ f
          dsimp only [bwd]; rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, hbf]
      right_inv := fun x => by
        induction x using Quotient.inductionOn' with
        | h f =>
          change fwd (Ideal.Quotient.mk (R1MTruncIdeal p ((p : ℚ) ^ k)) (bwdSub f)) = Ideal.Quotient.mk _ f
          dsimp only [fwd]; rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, hfb]
      map_mul' := fwd.map_mul
      map_add' := fwd.map_add }

/-- **TARGET 1C — EXPLICIT FINITE-EXTENSION COLLAPSE $R(L(\alpha_{\mathrm{AS}})) \cong R_1$:**
Since $t = s^p / (1 - s^{p-1})$ generates the same ideal $(s^p)$ in $\mathcal{O}_{L(\alpha_{\mathrm{AS}})}$,
the residue ring $R(L(\alpha_{\mathrm{AS}})) = \mathbb{F}_p[s^{1/p^\infty}] / (s^p)$ is
explicitly ring-isomorphic to $R_1 = \mathbb{F}_p[u^{1/p^\infty}] / (u)$! -/
def asExtTruncEquiv (p : ℕ) [Fact p.Prime] : RmQuot p (p : ℚ) ≃+* R1Quot p := by
  have h1 : (p : ℚ) ^ (1 : ℤ) = (p : ℚ) := zpow_one _
  rw [← h1]
  exact R1_pow_scale_trunc_equiv p 1

/-- Explicit polynomial inverse $(1 - u^{(p-1)/p^{n+1}})^{-1} = \sum_{k < p^{n+1}} u^{k(p-1)/p^{n+1}}$
inside `R1Quot p`! -/
def asExtUnitInv (p n : ℕ) [Fact p.Prime] : R1Quot p :=
  let x := monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (n + 1)) (by
    have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    positivity)
    (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (n + 1))
  ∑ k ∈ Finset.range (p ^ (n + 1)), x ^ k

private theorem monomR1_pow (p : ℕ) [Fact p.Prime] {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP p q)
    (m : ℕ) :
    monomR1 p q hq0 hqp ^ m =
      monomR1 p ((m : ℚ) * q) (by positivity) (isZInvP_mul (isZInvP_intCast p m) hqp) := by
  unfold monomR1
  rw [← mkR1_pow, mkR1_eq_iff, tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
  exact truncEq_refl _

private theorem monomR1_mul (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ}
    (h10 : 0 ≤ q₁) (h1p : IsZInvP p q₁) (h20 : 0 ≤ q₂) (h2p : IsZInvP p q₂) :
    monomR1 p q₁ h10 h1p * monomR1 p q₂ h20 h2p =
      monomR1 p (q₁ + q₂) (by linarith) (isZInvP_add h1p h2p) := by
  unfold monomR1
  rw [← mkR1_mul, mkR1_eq_iff, tQ, tQ, HahnSeries.single_mul_single, one_mul]
  exact truncEq_refl _

private theorem monomR1_eq_zero_of_ge_one (p : ℕ) [Fact p.Prime] {q : ℚ}
    (hq0 : 0 ≤ q) (hqp : IsZInvP p q) (hq1 : 1 ≤ q) :
    monomR1 p q hq0 hqp = 0 := by
  unfold monomR1; rw [← mkR1_zero, mkR1_eq_iff]
  intro r hr
  rw [HahnSeries.coeff_zero, tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]

private theorem asExtUnitInv_mul (p n : ℕ) [Fact p.Prime] :
    (1 - monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (n + 1)) (by
      have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      positivity)
      (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (n + 1))) *
      asExtUnitInv p n = 1 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  unfold asExtUnitInv
  dsimp only
  rw [mul_comm, geom_sum_mul_neg]
  have hzero : monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (n + 1))
      (by positivity)
      (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (n + 1)) ^
      (p ^ (n + 1)) = 0 := by
    rw [monomR1_pow]
    apply monomR1_eq_zero_of_ge_one
    have hmul : ((p ^ (n + 1) : ℕ) : ℚ) * (((p : ℚ) - 1) / (p : ℚ) ^ (n + 1)) = (p : ℚ) - 1 := by
      push_cast; field_simp [(pow_pos hp_pos (n + 1)).ne']
    linarith
  rw [hzero, sub_zero]

private theorem isZInvP_inv_pow (p n : ℕ) [Fact p.Prime] :
    IsZInvP p ((1 : ℚ) / (p : ℚ) ^ n) := ⟨1, n, by simp⟩

/-- The image of $t^{1/p^n}$ under the AS extension embedding $R_1 \hookrightarrow R(L(\alpha_{\mathrm{AS}})) \cong R_1$:
$\psi_n := u^{1/p^n} \cdot (1 - u^{(p-1)/p^{n+1}})^{-1} \in R_1$. -/
def asExtGen (p n : ℕ) [Fact p.Prime] : R1Quot p :=
  monomR1 p ((1 : ℚ) / (p : ℚ) ^ n) (by
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity) (isZInvP_inv_pow p n) * asExtUnitInv p n

theorem asExtGen_zero (p : ℕ) [Fact p.Prime] : asExtGen p 0 = 0 := by
  unfold asExtGen
  have h0 : monomR1 p ((1 : ℚ) / (p : ℚ) ^ 0) (by positivity) (isZInvP_inv_pow p 0) = 0 := by
    apply monomR1_eq_zero_of_ge_one; norm_num
  rw [h0, zero_mul]

theorem asExtGen_pow_p (p n : ℕ) [Fact p.Prime] :
    asExtGen p (n + 1) ^ p = asExtGen p n := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  unfold asExtGen
  rw [mul_pow]
  have h1 : monomR1 p ((1 : ℚ) / (p : ℚ) ^ (n + 1)) (by positivity) (isZInvP_inv_pow p (n + 1)) ^ p =
      monomR1 p ((1 : ℚ) / (p : ℚ) ^ n) (by positivity) (isZInvP_inv_pow p n) := by
    rw [monomR1_pow]; unfold monomR1; rw [mkR1_eq_iff]
    have heq : (p : ℚ) * (1 / (p : ℚ) ^ (n + 1)) = 1 / (p : ℚ) ^ n := by
      rw [pow_succ]; field_simp [hp_pos.ne', (pow_pos hp_pos n).ne']
    rw [heq]; exact truncEq_refl _
  have h2 : asExtUnitInv p (n + 1) ^ p = asExtUnitInv p n := by
    let x1 := monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (n + 2)) (by positivity)
      (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (n + 2))
    let x0 := monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ (n + 1)) (by positivity)
      (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (n + 1))
    have hxpow : x1 ^ p = x0 := by
      dsimp only [x1, x0]; rw [monomR1_pow]; unfold monomR1; rw [mkR1_eq_iff]
      have heq : (p : ℚ) * (((p : ℚ) - 1) / (p : ℚ) ^ (n + 2)) =
          ((p : ℚ) - 1) / (p : ℚ) ^ (n + 1) := by
        rw [pow_succ]; field_simp [hp_pos.ne', (pow_pos hp_pos (n + 1)).ne']
      rw [heq]; exact truncEq_refl _
    have hmul1 : (1 - x1) * asExtUnitInv p (n + 1) = 1 := asExtUnitInv_mul p (n + 1)
    have hmul0 : (1 - x0) * asExtUnitInv p n = 1 := asExtUnitInv_mul p n
    have hpow := congrArg (· ^ p) hmul1
    rw [mul_pow, one_pow, sub_pow_char, one_pow, hxpow] at hpow
    calc
      asExtUnitInv p (n + 1) ^ p = 1 * asExtUnitInv p (n + 1) ^ p := (one_mul _).symm
      _ = (asExtUnitInv p n * (1 - x0)) * asExtUnitInv p (n + 1) ^ p := by
            rw [mul_comm (asExtUnitInv p n), hmul0]
      _ = asExtUnitInv p n * ((1 - x0) * asExtUnitInv p (n + 1) ^ p) := by ring
      _ = asExtUnitInv p n * 1 := by rw [hpow]
      _ = asExtUnitInv p n := mul_one _
  rw [h1, h2]

theorem asExtGen_pow_iter (p n k : ℕ) [Fact p.Prime] :
    asExtGen p (n + k) ^ (p ^ k) = asExtGen p n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega, pow_succ', pow_mul, asExtGen_pow_p, ih]

theorem asExtGen_pow_wellDef (p : ℕ) [Fact p.Prime] {a₁ n₁ a₂ n₂ : ℕ}
    (heq : (a₁ : ℚ) / (p : ℚ) ^ n₁ = (a₂ : ℚ) / (p : ℚ) ^ n₂) :
    asExtGen p n₁ ^ a₁ = asExtGen p n₂ ^ a₂ := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hle_case : ∀ a b n m : ℕ, n ≤ m → (a : ℚ) / (p : ℚ) ^ n = (b : ℚ) / (p : ℚ) ^ m →
      asExtGen p n ^ a = asExtGen p m ^ b := by
    intro a b n m hnm hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hb : b = a * p ^ k := by
      have h1 : (a : ℚ) * (p : ℚ) ^ k = (b : ℚ) := by
        have hm := congrArg (· * (p : ℚ) ^ (n + k)) hq
        rw [div_mul_cancel₀ _ (pow_pos hp_pos (n + k)).ne', pow_add,
          ← mul_assoc, div_mul_cancel₀ _ (pow_pos hp_pos n).ne'] at hm
        exact hm
      exact_mod_cast h1.symm
    rw [hb, mul_comm, pow_mul, asExtGen_pow_iter]
  rcases le_total n₁ n₂ with h | h
  · exact hle_case a₁ a₂ n₁ n₂ h heq
  · exact (hle_case a₂ a₁ n₂ n₁ h heq.symm).symm

/-- For `q ∈ ℤ[1/p]_{≥ 0}`, `asExtMonom p q` is the well-defined image of `t^q` in `R1Quot p`. -/
def asExtMonom (p : ℕ) [Fact p.Prime] (q : ℚ) : R1Quot p := by
  classical
  exact if h : ∃ an : ℕ × ℕ, q = (an.1 : ℚ) / (p : ℚ) ^ an.2 then
    asExtGen p (Classical.choose h).2 ^ (Classical.choose h).1
  else 0

theorem asExtMonom_eq (p : ℕ) [Fact p.Prime] (a n : ℕ) :
    asExtMonom p ((a : ℚ) / (p : ℚ) ^ n) = asExtGen p n ^ a := by
  classical
  have hex : ∃ an : ℕ × ℕ, (a : ℚ) / (p : ℚ) ^ n = (an.1 : ℚ) / (p : ℚ) ^ an.2 := ⟨(a, n), rfl⟩
  unfold asExtMonom
  simp only [hex, ↓reduceDIte]
  exact asExtGen_pow_wellDef p (Classical.choose_spec hex).symm

theorem exists_nat_div_pow_of_nonneg_isZInvP (p : ℕ) [Fact p.Prime] {q : ℚ}
    (hq0 : 0 ≤ q) (hqp : IsZInvP p q) :
    ∃ a n : ℕ, q = (a : ℚ) / (p : ℚ) ^ n := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨z, n, rfl⟩ := hqp
  have hz0 : (0 : ℤ) ≤ z := by
    have : (0 : ℚ) ≤ (z : ℚ) := by
      have hm := mul_nonneg hq0 (pow_pos hp_pos n).le
      rwa [div_mul_cancel₀ _ (pow_pos hp_pos n).ne'] at hm
    exact_mod_cast this
  refine ⟨z.toNat, n, ?_⟩
  rw [show ((z.toNat : ℕ) : ℚ) = (z : ℚ) by exact_mod_cast Int.toNat_of_nonneg hz0]

theorem asExtMonom_zero (p : ℕ) [Fact p.Prime] : asExtMonom p 0 = 1 := by
  have h := asExtMonom_eq p 0 0
  simp only [Nat.cast_zero, pow_zero, div_one, pow_zero] at h
  exact h

theorem asExtMonom_ge_one (p : ℕ) [Fact p.Prime] {q : ℚ}
    (hq0 : 0 ≤ q) (hqp : IsZInvP p q) (hq1 : 1 ≤ q) :
    asExtMonom p q = 0 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨a, n, rfl⟩ := exists_nat_div_pow_of_nonneg_isZInvP p hq0 hqp
  rw [asExtMonom_eq]
  have hge : p ^ n ≤ a := by
    have : (p : ℚ) ^ n ≤ (a : ℚ) := by
      have hm := mul_le_mul_of_nonneg_right hq1 (pow_pos hp_pos n).le
      rwa [one_mul, div_mul_cancel₀ _ (pow_pos hp_pos n).ne'] at hm
    exact_mod_cast this
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
  rw [pow_add, show asExtGen p n ^ p ^ n = asExtGen p 0 from by
    have := asExtGen_pow_iter p 0 n; simpa using this, asExtGen_zero, zero_mul]

theorem asExtMonom_add (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ}
    (h10 : 0 ≤ q₁) (h1p : IsZInvP p q₁) (h20 : 0 ≤ q₂) (h2p : IsZInvP p q₂) :
    asExtMonom p (q₁ + q₂) = asExtMonom p q₁ * asExtMonom p q₂ := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨a₁, n₁, rfl⟩ := exists_nat_div_pow_of_nonneg_isZInvP p h10 h1p
  obtain ⟨a₂, n₂, rfl⟩ := exists_nat_div_pow_of_nonneg_isZInvP p h20 h2p
  let N := max n₁ n₂
  have hq1 : (a₁ : ℚ) / (p : ℚ) ^ n₁ = ((a₁ * p ^ (N - n₁) : ℕ) : ℚ) / (p : ℚ) ^ N := by
    have hle : n₁ ≤ N := le_max_left _ _
    have hpow : (p : ℚ) ^ N = (p : ℚ) ^ n₁ * (p : ℚ) ^ (N - n₁) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    push_cast; rw [hpow]
    field_simp [(pow_pos hp_pos n₁).ne', (pow_pos hp_pos (N - n₁)).ne']
  have hq2 : (a₂ : ℚ) / (p : ℚ) ^ n₂ = ((a₂ * p ^ (N - n₂) : ℕ) : ℚ) / (p : ℚ) ^ N := by
    have hle : n₂ ≤ N := le_max_right _ _
    have hpow : (p : ℚ) ^ N = (p : ℚ) ^ n₂ * (p : ℚ) ^ (N - n₂) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    push_cast; rw [hpow]
    field_simp [(pow_pos hp_pos n₂).ne', (pow_pos hp_pos (N - n₂)).ne']
  rw [hq1, hq2, ← add_div, ← Nat.cast_add, asExtMonom_eq, asExtMonom_eq, asExtMonom_eq, pow_add]

/-- Leading valuation property of `asExtMonom p q`: for `0 ≤ q < 1` in `ℤ[1/p]`,
`asExtMonom p q` has exact leading exponent `q` with leading coefficient `1`! -/
theorem asExtMonom_leadingVal (p : ℕ) [Fact p.Prime] {q : ℚ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hqp : IsZInvP p q) :
    r1Coeff p q hq1 (asExtMonom p q) = 1 ∧
    ∀ y : ℚ, (hy : y < q) → r1Coeff p y (lt_trans hy hq1) (asExtMonom p q) = 0 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨a, n, rfl⟩ := exists_nat_div_pow_of_nonneg_isZInvP p hq0 hqp
  rw [asExtMonom_eq]
  -- `asExtGen p n ^ a = monomR1 (a / p^n) * asExtUnitInv p n ^ a`, and `asExtUnitInv p n = 1 + m` with `supp(m) > 0`!
  unfold asExtGen
  rw [mul_pow, monomR1_pow]
  have haq : (a : ℚ) * ((1 : ℚ) / (p : ℚ) ^ n) = (a : ℚ) / (p : ℚ) ^ n := by ring
  -- Express `asExtUnitInv p n = mkR1 u` where `u.coeff 0 = 1` and `∀ r < 0, u.coeff r = 0`!
  let δ : ℚ := ((p : ℚ) - 1) / (p : ℚ) ^ (n + 1)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_zp : IsZInvP p δ :=
    isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) (n + 1)
  let uH : HSeries p := ∑ k ∈ Finset.range (p ^ (n + 1)), tQ p ((k : ℚ) * δ)
  have huH_R1 : InR1 p uH := inR1_sum _ _ fun k _ =>
    inR1_single (by positivity) (isZInvP_mul (isZInvP_intCast p k) hδ_zp) 1
  have huH_mk : asExtUnitInv p n = mkR1 p uH huH_R1 := by
    unfold asExtUnitInv; dsimp only
    have hsum : ∀ s : Finset ℕ,
        (∑ k ∈ s, monomR1 p δ hδ_pos.le hδ_zp ^ k) =
          mkR1 p (∑ k ∈ s, tQ p ((k : ℚ) * δ))
            (inR1_sum _ _ fun k _ => inR1_single (by positivity)
              (isZInvP_mul (isZInvP_intCast p k) hδ_zp) 1) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [mkR1_zero]
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, ih, monomR1_pow]
        unfold monomR1; rw [← mkR1_add, mkR1_eq_iff, Finset.sum_insert hk]
        exact truncEq_refl _
    exact hsum _
  have huH_0 : uH.coeff 0 = 1 := by
    dsimp only [uH]; rw [HahnSeries.coeff_sum, Finset.sum_eq_single 0]
    · simp [tQ]
    · intro k _ hk0
      rw [tQ, HahnSeries.coeff_single, ite_eq_right]
      have : (0 : ℚ) < (k : ℚ) * δ := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0) hδ_pos
      linarith
    · intro hnot
      exact absurd (Finset.mem_range.mpr (pow_pos (Fact.out : p.Prime).pos _)) hnot
  -- Compute `(tQ ((a : ℚ)/p^n) * uH ^ a)` directly!
  have huHa_0 : (uH ^ a).coeff 0 = 1 := by
    have hge0 : ∀ m : ℕ, (uH ^ m).coeff 0 = 1 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, HahnSeries.coeff_mul, Finset.sum_eq_single ((0 : ℚ), (0 : ℚ))]
        · rw [ih, huH_0, mul_one]
        · intro t ht ht0
          rw [Finset.mem_antidiagonal] at ht
          have h1nn := ((inR1_pow huH_R1 m).1 t.1 ht.1).1
          have h2nn := (huH_R1.1 t.2 ht.2.1).1
          have ht1 : t.1 = 0 := by linarith [ht.2.2]
          have ht2 : t.2 = 0 := by linarith [ht.2.2]
          exact absurd (Prod.ext ht1 ht2) ht0
        · intro hnot
          exact absurd (Finset.mem_antidiagonal.mpr ⟨mem_supp.mpr (by rw [ih]; exact one_ne_zero),
            mem_supp.mpr (by rw [huH_0]; exact one_ne_zero), add_zero 0⟩) hnot
    exact hge0 a
  have hprod_eq : monomR1 p ((a : ℚ) * ((1 : ℚ) / (p : ℚ) ^ n)) (by positivity)
      (isZInvP_mul (isZInvP_intCast p a) (isZInvP_inv_pow p n)) * asExtUnitInv p n ^ a =
      mkR1 p (tQ p ((a : ℚ) / (p : ℚ) ^ n) * uH ^ a)
        (inR1_mul (inR1_single hq0 hqp 1) (inR1_pow huH_R1 a)) := by
    rw [huH_mk, ← mkR1_pow]; unfold monomR1; rw [← mkR1_mul, mkR1_eq_iff, haq]
    exact truncEq_refl _
  rw [hprod_eq]
  constructor
  · rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_mul, one_mul, sub_self, huHa_0]
  · intro y hy
    rw [r1Coeff_mkR1, tQ, HahnSeries.coeff_single_mul, one_mul]
    by_contra hne
    have hnn := ((inR1_pow huH_R1 a).1 _ (mem_supp.mpr hne)).1
    linarith

/-- **TARGET 1C — PART 3A (Explicit Injective AS-Extension Embedding $R_1 \hookrightarrow R_1$):**
The ring homomorphism `asExtEmbed p : R1Quot p →+* R1Quot p` modeling the inclusion
$R_1 = \mathcal{O}_L / t \mathcal{O}_L \hookrightarrow \mathcal{O}_{L(\alpha_{\mathrm{AS}})} / t \mathcal{O}_{L(\alpha_{\mathrm{AS}})} \cong R_1$
via $t^{1/p^n} \mapsto u^{1/p^n} \cdot (1 - u^{(p-1)/p^{n+1}})^{-1} \pmod u$. -/
def asExtEmbed (p : ℕ) [Fact p.Prime] : R1Quot p →+* R1Quot p := by
  classical
  let subHom : R1Subring p →+* R1Quot p :=
    { toFun := fun f => ∑ q ∈ f.2.2.toFinset, mkScalar p (f.1.coeff q) * asExtMonom p q
      map_zero' := by simp
      map_one' := by
        have h1 : (1 : R1Subring p).1 = HahnSeries.single (0 : ℚ) (1 : ZMod p) := rfl
        have hsupp : (1 : R1Subring p).2.2.toFinset = {0} := by
          ext q; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, mem_supp, h1,
            HahnSeries.coeff_single]
          by_cases h : 0 = q
          · subst h; simp
          · simp [Ne.symm h]
        rw [hsupp, Finset.sum_singleton, h1, HahnSeries.coeff_single_same, mkScalar_one,
          asExtMonom_zero, one_mul]
      map_add' := fun a b => by
        let S := a.2.2.toFinset ∪ b.2.2.toFinset
        have hS (f : R1Subring p) (hf : f.2.2.toFinset ⊆ S) :
            ∑ q ∈ f.2.2.toFinset, mkScalar p (f.1.coeff q) * asExtMonom p q =
              ∑ q ∈ S, mkScalar p (f.1.coeff q) * asExtMonom p q := by
          apply Finset.sum_subset hf; intro q _ hnot
          rw [Set.Finite.mem_toFinset, mem_supp, not_not] at hnot
          rw [hnot, mkScalar_zero, zero_mul]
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
        change mkScalar p ((a.1 + b.1).coeff q) * asExtMonom p q = _
        rw [HahnSeries.coeff_add, mkScalar_add, add_mul]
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
          obtain ⟨t, ht, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
          rw [Finset.mem_antidiagonal] at ht
          have ht1 : t.1 ∈ Sa := a.2.2.mem_toFinset.mpr ht.1
          have ht2 : t.2 ∈ Sb := b.2.2.mem_toFinset.mpr ht.2.1
          exact Finset.mem_image₂.mpr ⟨t.1, ht1, t.2, ht2, ht.2.2⟩
        have hlhs : ∑ q ∈ Sab, mkScalar p ((a * b).1.coeff q) * asExtMonom p q =
            ∑ q ∈ S, mkScalar p ((a * b).1.coeff q) * asExtMonom p q := by
          apply Finset.sum_subset hsub; intro q _ hnot
          rw [Set.Finite.mem_toFinset, mem_supp, not_not] at hnot
          rw [hnot, mkScalar_zero, zero_mul]
        rw [hlhs, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hsc_sum (s : Finset ℚ) (g : ℚ → ZMod p) :
            mkScalar p (∑ i ∈ s, g i) = ∑ i ∈ s, mkScalar p (g i) := by
          induction s using Finset.induction_on with
          | empty => simp [mkScalar_zero]
          | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mkScalar_add, ih]
        have hterm (q : ℚ) :
            mkScalar p ((a * b).1.coeff q) * asExtMonom p q =
              ∑ p₁ ∈ Sa, ∑ p₂ ∈ Sb, if p₁ + p₂ = q then
                (mkScalar p (a.1.coeff p₁) * asExtMonom p p₁) *
                  (mkScalar p (b.1.coeff p₂) * asExtMonom p p₂) else 0 := by
          change mkScalar p ((a.1 * b.1).coeff q) * asExtMonom p q = _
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
          rw [hanti, hsc_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro p₁ hp₁
          rw [hsc_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro p₂ hp₂
          split_ifs with heq
          · subst heq
            have h1 := a.2.1 p₁ (a.2.2.mem_toFinset.mp hp₁)
            have h2 := b.2.1 p₂ (b.2.2.mem_toFinset.mp hp₂)
            rw [mkScalar_mul, asExtMonom_add p h1.1 h1.2 h2.1 h2.2]; ring
          · rw [mkScalar_zero, zero_mul]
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
    rw [asExtMonom_ge_one p (f.2.1 q hmem).1 (f.2.1 q hmem).2 hge1, mul_zero])

theorem asExtEmbed_monom (p : ℕ) [Fact p.Prime] {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP p q) :
    asExtEmbed p (monomR1 p q hq0 hqp) = asExtMonom p q := by
  classical
  unfold asExtEmbed monomR1 mkR1
  rw [Ideal.Quotient.lift_mk]
  dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have hsupp : (inR1_single hq0 hqp (1 : ZMod p)).2.toFinset = {q} := by
    ext r; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, mem_supp,
      HahnSeries.coeff_single]
    by_cases h : q = r
    · subst h; simp
    · simp [Ne.symm h]
  rw [hsupp, Finset.sum_singleton, tQ, HahnSeries.coeff_single_same, mkScalar_one, one_mul]

theorem asExtEmbed_beta (p : ℕ) [Fact p.Prime] :
    asExtEmbed p (betaR1 p) = asExtGen p 1 ^ (p - 1) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hβ0 : 0 ≤ (1 : ℚ) - (1 : ℚ) / (p : ℚ) := by
    have : (1 : ℚ) / (p : ℚ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
    linarith
  have hβp : IsZInvP p ((1 : ℚ) - (1 : ℚ) / (p : ℚ)) :=
    isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩
  have hβ_eq : betaR1 p = monomR1 p (1 - (1 : ℚ) / (p : ℚ)) hβ0 hβp := rfl
  rw [hβ_eq, asExtEmbed_monom]
  have hfrac : (1 : ℚ) - (1 : ℚ) / (p : ℚ) = ((p - 1 : ℕ) : ℚ) / (p : ℚ) ^ 1 := by
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    rw [pow_one, Nat.cast_sub hp1, Nat.cast_one]; field_simp [hp_pos.ne']
  rw [hfrac, asExtMonom_eq]

/-- **TARGET 1C — PART 3A (Injectivity of `asExtEmbed`):**
`asExtEmbed p : R1Quot p →+* R1Quot p` is strictly injective! -/
theorem asExtEmbed_injective (p : ℕ) [Fact p.Prime] : Function.Injective (asExtEmbed p) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  obtain ⟨a, ha1, _, _, hlead⟩ := exists_leadingVal_of_ne_zero p hne
  induction x using Quotient.inductionOn' with
  | h fx =>
    have hfx_in : InR1 p fx.1 := fx.2
    have hmk : Quotient.mk'' fx = mkR1 p fx.1 hfx_in := rfl
    have hmk' : Quotient.mk'' fx = Ideal.Quotient.mk (R1TruncIdeal p) fx := rfl
    rw [hmk] at hlead
    rw [hmk'] at hx
    have hcsum (s : Finset ℚ) (g : ℚ → R1Quot p) :
        r1Coeff p a ha1 (∑ i ∈ s, g i) = ∑ i ∈ s, r1Coeff p a ha1 (g i) := by
      induction s using Finset.induction_on with
      | empty => simp [r1Coeff_zero]
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, r1Coeff_add, ih]
    have hsc_coeff (u : ZMod p) (z : R1Quot p) :
        r1Coeff p a ha1 (mkScalar p u * z) = u * r1Coeff p a ha1 z := by
      induction z using Quotient.inductionOn' with
      | h g =>
        have hg_in : InR1 p g.1 := g.2
        have hg_mk : Quotient.mk'' g = mkR1 p g.1 hg_in := rfl
        rw [hg_mk, mkScalar, ← mkR1_mul, r1Coeff_mkR1, r1Coeff_mkR1,
          HahnSeries.coeff_single_mul, sub_zero]
    have heval : r1Coeff p a ha1 (asExtEmbed p (Ideal.Quotient.mk (R1TruncIdeal p) fx)) = fx.1.coeff a := by
      unfold asExtEmbed
      rw [Ideal.Quotient.lift_mk]
      dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [hcsum, Finset.sum_eq_single a]
      · have ha_mem := mem_supp.mpr hlead.1
        rw [hsc_coeff, (asExtMonom_leadingVal p (hfx_in.1 a ha_mem).1 ha1 (hfx_in.1 a ha_mem).2).1,
          mul_one]
      · intro q hq hqa
        have hq_mem := fx.2.2.mem_toFinset.mp hq
        rw [hsc_coeff]
        by_cases hlt : q < a
        · have hq0 := hlead.2 q hlt
          rw [r1Coeff_mkR1] at hq0
          rw [hq0, zero_mul]
        · have hgt : a < q := lt_of_le_of_ne (not_lt.mp hlt) hqa.symm
          by_cases hq1 : q < 1
          · rw [(asExtMonom_leadingVal p (hfx_in.1 q hq_mem).1 hq1 (hfx_in.1 q hq_mem).2).2 a hgt,
              mul_zero]
          · rw [asExtMonom_ge_one p (hfx_in.1 q hq_mem).1 (hfx_in.1 q hq_mem).2 (not_lt.mp hq1),
              r1Coeff_zero, mul_zero]
      · intro hnot
        exact absurd (fx.2.2.mem_toFinset.mpr (mem_supp.mpr hlead.1)) hnot
    rw [hx, r1Coeff_zero] at heval
    exact hlead.1 heval.symm

/-- **TARGET 1C — PART 3A (Non-Elementarity of `asExtEmbed`):**
The critical Artin–Schreier equation $z^p - \beta z = 1$ has NO solution in `R1Quot p`, yet its
image under the injective ring endomorphism `asExtEmbed p : R1Quot p →+* R1Quot p` HAS an explicit
solution $z = (1 - u^{(p-1)/p^2})^{-1} \in R_1$! -/
theorem asExtEmbed_kills_crit_AS (p : ℕ) [Fact p.Prime] :
    (¬ ∃ z : R1Quot p, z ^ p - betaR1 p * z = 1) ∧
    (∃ z : R1Quot p, z ^ p - asExtEmbed p (betaR1 p) * z = 1) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have _ : CharP (R1Quot p) p := R1Quot_charP p
  constructor
  · rintro ⟨z, hz⟩
    have h1 : InH p (1 : R1Quot p) := ⟨z, hz⟩
    have h1_mk : (1 : R1Quot p) = mkR1 p (1 : HSeries p) (inR1_one p) := rfl
    rw [h1_mk, inH_mkR1_iff] at h1
    obtain ⟨zh, hzh, htr⟩ := h1
    have hgap := (R1_vs_RHahn_critical_gap p (u0 := (1 : ZMod p)) one_ne_zero).1
    exact hgap ⟨zh, hzh, by simpa [tQ] using htr⟩
  · refine ⟨asExtUnitInv p 1, ?_⟩
    rw [asExtEmbed_beta]
    unfold asExtGen
    rw [mul_pow, monomR1_pow]
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    let x := monomR1 p (((p : ℚ) - 1) / (p : ℚ) ^ 2) (by positivity)
      (isZInvP_div_pow_p (isZInvP_sub (isZInvP_intCast p p) (isZInvP_one p)) 2)
    have hxp : monomR1 p (((p - 1 : ℕ) : ℚ) * ((1 : ℚ) / (p : ℚ) ^ 1)) (by positivity)
        (isZInvP_mul ⟨((p - 1 : ℕ) : ℤ), 0, by simp⟩ (isZInvP_inv_pow p 1)) = x ^ p := by
      dsimp only [x]; rw [monomR1_pow]; unfold monomR1; rw [mkR1_eq_iff]
      have heq : ((p - 1 : ℕ) : ℚ) * ((1 : ℚ) / (p : ℚ) ^ 1) =
          (p : ℚ) * (((p : ℚ) - 1) / (p : ℚ) ^ 2) := by
        rw [Nat.cast_sub hp1, Nat.cast_one, pow_one, sq]; field_simp [hp_pos.ne']
      rw [heq]; exact truncEq_refl _
    have hmul : (1 - x) * asExtUnitInv p 1 = 1 := asExtUnitInv_mul p 1
    have hpow := congrArg (· ^ p) hmul
    rw [mul_pow, one_pow, sub_pow_char, one_pow] at hpow
    rw [hxp]
    have hpow_y : asExtUnitInv p 1 ^ (p - 1) * asExtUnitInv p 1 = asExtUnitInv p 1 ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp1]
    calc
      asExtUnitInv p 1 ^ p - x ^ p * asExtUnitInv p 1 ^ (p - 1) * asExtUnitInv p 1
          = asExtUnitInv p 1 ^ p - x ^ p * (asExtUnitInv p 1 ^ (p - 1) * asExtUnitInv p 1) := by ring
      _ = asExtUnitInv p 1 ^ p - x ^ p * asExtUnitInv p 1 ^ p := by rw [hpow_y]
      _ = (1 - x ^ p) * asExtUnitInv p 1 ^ p := by ring
      _ = 1 := hpow

/-! ### Part 3B: Directed-Union $\forall\exists$-Barrier & $\mathrm{Th}_\exists(R_1) = \mathrm{Th}_\exists(R_{\mathrm{Hahn}})$ -/

/-- The syntactic class of $\forall\exists$ bounded formulas in ANY first-order language `L`:
arbitrary universal quantifiers followed by an existential formula (`IsExistential`). -/
inductive IsAllExist {L : FirstOrder.Language} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  | of_isExistential {n : ℕ} {φ : L.BoundedFormula α n} (h : φ.IsExistential) : IsAllExist φ
  | all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} (h : IsAllExist φ) : IsAllExist φ.all

private theorem exists_upper_of_fin_directed {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {ι : Type*} [Nonempty ι] (S : ι → L.Substructure M)
    (hdir : ∀ i j : ι, ∃ k : ι, S i ≤ S k ∧ S j ≤ S k)
    (hcov : ∀ x : M, ∃ i : ι, x ∈ S i) :
    ∀ {n : ℕ} (ys : Fin n → M), ∃ i : ι, ∀ j : Fin n, ys j ∈ S i := by
  intro n; induction n with
  | zero =>
    intro _; exact ⟨Classical.arbitrary ι, fun j => Fin.elim0 j⟩
  | succ n ih =>
    intro ys
    obtain ⟨i₁, hi₁⟩ := ih (Fin.init ys)
    obtain ⟨i₂, hi₂⟩ := hcov (ys (Fin.last n))
    obtain ⟨k, hk1, hk2⟩ := hdir i₁ i₂
    refine ⟨k, fun j => Fin.lastCases (hk2 hi₂) (fun j' => hk1 (hi₁ j')) j⟩

/-- **TARGET 1C — PART 3B (General First-Order Directed-Union $\forall\exists$-Barrier):**
In ANY first-order language `L`, if `M` is a directed union of substructures `S i ≤ M` each
isomorphic to `R`, then EVERY $\forall\exists$ sentence holding in `R` holds in `M`:
$$\mathrm{Th}_{\forall\exists}(R) \subseteq \mathrm{Th}_{\forall\exists}(M)!$$ -/
theorem directed_union_ae_preservation {L : FirstOrder.Language} {R M : Type*}
    [L.Structure R] [L.Structure M]
    {ι : Type*} [Nonempty ι] (S : ι → L.Substructure M)
    (hdir : ∀ i j : ι, ∃ k : ι, S i ≤ S k ∧ S j ≤ S k)
    (hcov : ∀ x : M, ∃ i : ι, x ∈ S i)
    (hiso : ∀ i : ι, Nonempty (S i ≃[L] R))
    (φ : L.Sentence) (hφ : IsAllExist φ) (hR : R ⊨ φ) :
    M ⊨ φ := by
  have hmain : ∀ {n : ℕ} {ψ : L.BoundedFormula Empty n}, IsAllExist ψ →
      (∀ (i : ι) (xs : Fin n → S i), ψ.Realize Empty.elim xs) →
      ∀ (ys : Fin n → M), ψ.Realize Empty.elim ys := by
    intro n ψ hAE
    induction hAE with
    | of_isExistential hE =>
      intro hS ys
      obtain ⟨i, hi⟩ := exists_upper_of_fin_directed S hdir hcov ys
      let xs : Fin _ → S i := fun j => ⟨ys j, hi j⟩
      have hreal := hE.realize_embedding (S i).subtype (hS i xs)
      have hcomp_v : (S i).subtype ∘ Empty.elim = Empty.elim := funext fun e => Empty.elim e
      have hcomp_x : (S i).subtype ∘ xs = ys := funext fun _ => rfl
      rwa [hcomp_v, hcomp_x] at hreal
    | all _ ih =>
      intro hS ys
      rw [FirstOrder.Language.BoundedFormula.realize_all]
      intro a
      apply ih
      · intro i xs'
        have hsnoc := (FirstOrder.Language.BoundedFormula.realize_all.mp (hS i (Fin.init xs')))
          (xs' (Fin.last _))
        rwa [Fin.snoc_init_self] at hsnoc
  have hdefM : (default : Empty → M) = Empty.elim := funext fun e => Empty.elim e
  have hfinM : (default : Fin 0 → M) = Fin.elim0 := funext fun j => Fin.elim0 j
  change FirstOrder.Language.BoundedFormula.Realize (M := M) φ default default
  rw [hdefM, hfinM]
  apply hmain hφ
  intro i xs
  have hxs : xs = default := funext fun j => Fin.elim0 j
  have hdefS : (Empty.elim : Empty → S i) = default := funext fun e => Empty.elim e
  rw [hxs, hdefS]
  obtain ⟨e⟩ := hiso i
  exact (FirstOrder.Language.StrongHomClass.realize_sentence e φ).mpr hR

/-- **TARGET 1C — PART 3B (Directed-Union Existential Theory Equality):**
Under the same directed-union hypothesis, `R` and `M` have IDENTICAL existential theories:
$$\mathrm{Th}_\exists(R) = \mathrm{Th}_\exists(M)!$$ -/
theorem directed_union_exists_eq {L : FirstOrder.Language} {R M : Type*}
    [L.Structure R] [L.Structure M]
    {ι : Type*} [Nonempty ι] (S : ι → L.Substructure M)
    (hdir : ∀ i j : ι, ∃ k : ι, S i ≤ S k ∧ S j ≤ S k)
    (hcov : ∀ x : M, ∃ i : ι, x ∈ S i)
    (hiso : ∀ i : ι, Nonempty (S i ≃[L] R))
    (φ : L.Sentence) (hφ : φ.IsExistential) :
    (R ⊨ φ) ↔ (M ⊨ φ) := by
  constructor
  · exact directed_union_ae_preservation S hdir hcov hiso φ (IsAllExist.of_isExistential hφ)
  · intro hM
    have hpull : ∀ {n : ℕ} {ψ : L.BoundedFormula Empty n}, ψ.IsExistential →
        ∀ (i : ι) (xs : Fin n → S i),
          ψ.Realize Empty.elim ((S i).subtype ∘ xs) →
          ∃ (k : ι) (hik : S i ≤ S k),
            ψ.Realize Empty.elim (fun j => (⟨(xs j : M), hik (xs j).2⟩ : S k)) := by
      intro n ψ hE
      induction hE with
      | of_isQF hQF =>
        intro i xs hreal
        refine ⟨i, le_rfl, ?_⟩
        have hcomp_v : (S i).subtype ∘ Empty.elim = Empty.elim := funext fun e => Empty.elim e
        rw [← hcomp_v] at hreal
        exact (hQF.realize_embedding (S i).subtype).mp hreal
      | ex _ ih =>
        intro i xs hreal
        rw [FirstOrder.Language.BoundedFormula.realize_ex] at hreal
        obtain ⟨a, ha⟩ := hreal
        obtain ⟨j, hj⟩ := hcov a
        obtain ⟨k₁, hik₁, hjk₁⟩ := hdir i j
        let xs' : Fin _ → S k₁ := Fin.snoc (fun r => ⟨(xs r : M), hik₁ (xs r).2⟩) ⟨a, hjk₁ hj⟩
        have hcomp : (S k₁).subtype ∘ xs' = Fin.snoc ((S i).subtype ∘ xs) a := by
          funext r
          refine Fin.lastCases ?_ (fun r' => ?_) r
          · simp [xs']
          · simp [xs']
        rw [← hcomp] at ha
        obtain ⟨k₂, hk₁₂, hreal₂⟩ := ih k₁ xs' ha
        refine ⟨k₂, le_trans hik₁ hk₁₂, ?_⟩
        rw [FirstOrder.Language.BoundedFormula.realize_ex]
        refine ⟨⟨a, hk₁₂ (hjk₁ hj)⟩, ?_⟩
        have hfun : Fin.snoc (fun j => (⟨(xs j : M), le_trans hik₁ hk₁₂ (xs j).2⟩ : S k₂))
            ⟨a, hk₁₂ (hjk₁ hj)⟩ = fun j => (⟨(xs' j : M), hk₁₂ (xs' j).2⟩ : S k₂) := by
          funext r
          refine Fin.lastCases ?_ (fun r' => ?_) r <;> simp [xs']
        rw [hfun]; exact hreal₂
    let i₀ : ι := Classical.arbitrary ι
    have hcomp : (S i₀).subtype ∘ (Fin.elim0 : Fin 0 → S i₀) = Fin.elim0 :=
      funext fun j => Fin.elim0 j
    have hM' : FirstOrder.Language.BoundedFormula.Realize (M := M) φ Empty.elim Fin.elim0 := by
      have hdef : (default : Empty → M) = Empty.elim := funext fun e => Empty.elim e
      have hfin : (default : Fin 0 → M) = Fin.elim0 := funext fun j => Fin.elim0 j
      rw [← hdef, ← hfin]; exact hM
    obtain ⟨k, hik, hk⟩ := hpull hφ i₀ Fin.elim0 (by rw [hcomp]; exact hM')
    obtain ⟨e⟩ := hiso k
    have hSk : S k ⊨ φ := by
      change FirstOrder.Language.BoundedFormula.Realize (M := S k) φ default default
      have hdef : (default : Empty → S k) = Empty.elim := funext fun e => Empty.elim e
      have hfun : (default : Fin 0 → S k) =
          fun j => ⟨((Fin.elim0 : Fin 0 → S i₀) j : M), hik ((Fin.elim0 : Fin 0 → S i₀) j).2⟩ :=
        funext fun j => Fin.elim0 j
      rw [hdef, hfun]; exact hk
    exact (FirstOrder.Language.StrongHomClass.realize_sentence e φ).mp hSk

/-- Genuine `Subring` of well-ordered Hahn series supported on `ℤ[1/p]_{≥ 0}`. -/
def RHahnSubring (p : ℕ) [Fact p.Prime] : Subring (HSeries p) where
  carrier := {f | InRHahn p f}
  mul_mem' := inRHahn_mul
  one_mem' := inRHahn_single le_rfl (isZInvP_zero p) 1
  add_mem' := inRHahn_add
  zero_mem' := inRHahn_zero p
  neg_mem' := inRHahn_neg

/-- The truncation ideal `t · O_H` inside `RHahnSubring p`. -/
def RHahnTruncIdeal (p : ℕ) [Fact p.Prime] : Ideal (RHahnSubring p) where
  carrier := {f | ∀ q < (1 : ℚ), f.1.coeff q = 0}
  add_mem' {a b} ha hb q hq := by
    change (a.1 + b.1).coeff q = 0
    rw [HahnSeries.coeff_add, ha q hq, hb q hq, add_zero]
  zero_mem' q _ := by change (0 : HSeries p).coeff q = 0; simp
  smul_mem' c {x} hx q hq := by
    change (c.1 * x.1).coeff q = 0
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero; intro t ht
    rw [Finset.mem_antidiagonal] at ht
    have ht1_nn := (c.2 t.1 ht.1).1
    rw [hx t.2 (by linarith [ht.2.2]), mul_zero]

/-- The genuine commutative quotient ring $R_{\mathrm{Hahn}} = \mathcal{O}_{\mathbb{F}_p((t^{\mathbb{Z}[1/p]}))} / t \mathcal{O}$. -/
abbrev RHahnQuot (p : ℕ) [Fact p.Prime] := RHahnSubring p ⧸ RHahnTruncIdeal p

def mkRHahn (p : ℕ) [Fact p.Prime] (f : HSeries p) (hf : InRHahn p f) : RHahnQuot p :=
  Ideal.Quotient.mk (RHahnTruncIdeal p) ⟨f, hf⟩

theorem mkRHahn_eq_iff (p : ℕ) [Fact p.Prime] {f g : HSeries p}
    (hf : InRHahn p f) (hg : InRHahn p g) :
    mkRHahn p f hf = mkRHahn p g hg ↔ TruncEq f g := by
  unfold mkRHahn
  rw [Ideal.Quotient.eq]
  constructor
  · intro h q hq
    have h0 : (f - g).coeff q = 0 := h q hq
    rw [HahnSeries.coeff_sub, sub_eq_zero] at h0; exact h0
  · intro h q hq
    change (f - g).coeff q = 0
    rw [HahnSeries.coeff_sub, h q hq, sub_self]

theorem RHahnQuot_charP (p : ℕ) [Fact p.Prime] : CharP (RHahnQuot p) p := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hsingle (m : ℕ) : (m : HSeries p) = HahnSeries.single (0 : ℚ) (m : ZMod p) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, Nat.cast_succ, ih, show (1 : HSeries p) = HahnSeries.single 0 1 from rfl,
        ← HahnSeries.single_add]
  rw [charP_iff]
  intro n
  have hn_in : InRHahn p (n : HSeries p) := by
    rw [hsingle n]; exact inRHahn_single le_rfl (isZInvP_zero p) _
  have hcast : (n : RHahnQuot p) = mkRHahn p (n : HSeries p) hn_in := by
    have hind (m : ℕ) : (m : RHahnQuot p) = mkRHahn p (m : HSeries p) (by
        rw [hsingle m]; exact inRHahn_single le_rfl (isZInvP_zero p) _) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Nat.cast_succ, ih]
        unfold mkRHahn
        rw [show (1 : RHahnQuot p) = Ideal.Quotient.mk (RHahnTruncIdeal p) 1 from rfl,
          ← map_add, Ideal.Quotient.eq]
        intro q _; change ((m : HSeries p) + 1 - ((m + 1 : ℕ) : HSeries p)).coeff q = 0
        rw [Nat.cast_succ, sub_self, HahnSeries.coeff_zero]
    exact hind n
  rw [hcast, show (0 : RHahnQuot p) = mkRHahn p 0 (inRHahn_zero p) from rfl, mkRHahn_eq_iff]
  constructor
  · intro h
    have h0 := h 0 zero_lt_one
    rw [HahnSeries.coeff_zero, hsingle n, HahnSeries.coeff_single_same] at h0
    exact (ZMod.natCast_eq_zero_iff n p).mp h0
  · intro hd q _
    rw [HahnSeries.coeff_zero]
    have hn0 : (n : HSeries p) = 0 := (CharP.cast_eq_zero_iff (HSeries p) p n).mpr hd
    rw [hn0, HahnSeries.coeff_zero]

/-- Canonical injective ring homomorphism $R_1 \hookrightarrow R_{\mathrm{Hahn}}$. -/
def r1ToRHahn (p : ℕ) [Fact p.Prime] : R1Quot p →+* RHahnQuot p :=
  Ideal.Quotient.lift (R1TruncIdeal p)
    ((Ideal.Quotient.mk (RHahnTruncIdeal p)).comp
      { toFun := fun f => ⟨f.1, f.2.1⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl })
    (fun f hf => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hf)

theorem r1ToRHahn_mkR1 (p : ℕ) [Fact p.Prime] {f : HSeries p} (hf : InR1 p f) :
    r1ToRHahn p (mkR1 p f hf) = mkRHahn p f hf.1 := rfl

theorem r1ToRHahn_injective (p : ℕ) [Fact p.Prime] : Function.Injective (r1ToRHahn p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Quotient.inductionOn' with
  | h f =>
    have hf_in : InR1 p f.1 := f.2
    have hmk : Quotient.mk'' f = mkR1 p f.1 hf_in := rfl
    rw [hmk] at hx ⊢
    rw [r1ToRHahn_mkR1, show (0 : RHahnQuot p) = mkRHahn p 0 (inRHahn_zero p) from rfl,
      mkRHahn_eq_iff] at hx
    rw [← mkR1_zero, mkR1_eq_iff]
    exact hx

/-- Convert an injective ring homomorphism `f : R →+* S` into a first-order `Language.ring` embedding. -/
def ringHomToLangEmbedding {R S : Type*} [Ring R] [Ring S]
    [FirstOrder.Ring.CompatibleRing R] [FirstOrder.Ring.CompatibleRing S]
    (f : R →+* S) (hf : Function.Injective f) :
    R ↪[FirstOrder.Language.ring] S where
  toFun := f
  inj' := hf
  map_fun' {n} fn x := by
    cases fn <;> simp [FirstOrder.Ring.CompatibleRing.funMap_add,
      FirstOrder.Ring.CompatibleRing.funMap_mul,
      FirstOrder.Ring.CompatibleRing.funMap_neg,
      FirstOrder.Ring.CompatibleRing.funMap_zero,
      FirstOrder.Ring.CompatibleRing.funMap_one]
  map_rel' {n} r := by cases r

/-- **TARGET 1C — PART 3B ($\mathrm{Th}_\exists(R_1) \subseteq \mathrm{Th}_\exists(R_{\mathrm{Hahn}})$):**
Every existential sentence in the language of rings `FirstOrder.Language.ring` that holds in
`R1Quot p` holds in `RHahnQuot p`. -/
theorem R1_exists_le_RHahn (p : ℕ) [Fact p.Prime]
    [FirstOrder.Ring.CompatibleRing (R1Quot p)]
    [FirstOrder.Ring.CompatibleRing (RHahnQuot p)]
    (φ : FirstOrder.Language.ring.Sentence) (hφ : φ.IsExistential)
    (hR1 : R1Quot p ⊨ φ) :
    RHahnQuot p ⊨ φ := by
  let emb : R1Quot p ↪[FirstOrder.Language.ring] RHahnQuot p :=
    ringHomToLangEmbedding (r1ToRHahn p) (r1ToRHahn_injective p)
  have hR1' : FirstOrder.Language.BoundedFormula.Realize (M := R1Quot p) φ Empty.elim Fin.elim0 := by
    have hdef : (@default (Empty → R1Quot p) Unique.instInhabited) = Empty.elim :=
      funext fun e => Empty.elim e
    have hfin : (@default (Fin 0 → R1Quot p) Unique.instInhabited) = Fin.elim0 :=
      funext fun j => Fin.elim0 j
    unfold FirstOrder.Language.Sentence.Realize FirstOrder.Language.Formula.Realize at hR1
    rwa [hdef, hfin] at hR1
  have hreal := hφ.realize_embedding emb hR1'
  have hv : emb ∘ Empty.elim = (@default (Empty → RHahnQuot p) Unique.instInhabited) :=
    funext fun e => Empty.elim e
  have hx : emb ∘ (Fin.elim0 : Fin 0 → R1Quot p) = (@default (Fin 0 → RHahnQuot p) Unique.instInhabited) :=
    funext fun j => Fin.elim0 j
  unfold FirstOrder.Language.Sentence.Realize FirstOrder.Language.Formula.Realize
  rwa [hv, hx] at hreal

/-- Convert a `Subring M` into a `FirstOrder.Language.ring.Substructure M`. -/
def subringToLangSubstructure {M : Type*} [Ring M] [FirstOrder.Ring.CompatibleRing M]
    (S : Subring M) : FirstOrder.Language.ring.Substructure M where
  carrier := S
  fun_mem {n} fn x hx := by
    cases fn
    · rw [FirstOrder.Ring.CompatibleRing.funMap_add]; exact S.add_mem (hx 0) (hx 1)
    · rw [FirstOrder.Ring.CompatibleRing.funMap_mul]; exact S.mul_mem (hx 0) (hx 1)
    · rw [FirstOrder.Ring.CompatibleRing.funMap_neg]; exact S.neg_mem (hx 0)
    · rw [FirstOrder.Ring.CompatibleRing.funMap_zero]; exact S.zero_mem
    · rw [FirstOrder.Ring.CompatibleRing.funMap_one]; exact S.one_mem

/-- **TARGET 1C — PART 3B (Ring-Language Directed-Union $\forall\exists$-Barrier for $R_1$):**
For ANY commutative ring `M` realized as a directed union of subrings `S i ≤ M` each ring-isomorphic
to `R1Quot p` (such as $R(M_{\mathrm{alg}})$ or $R_{\mathrm{half}}$):
1. $\mathrm{Th}_{\forall\exists}(R_1) \subseteq \mathrm{Th}_{\forall\exists}(M)$;
2. $\mathrm{Th}_\exists(R_1) = \mathrm{Th}_\exists(M)$. -/
theorem R1_directed_union_ring_barrier (p : ℕ) [Fact p.Prime] {M : Type*} [CommRing M]
    [FirstOrder.Ring.CompatibleRing (R1Quot p)] [FirstOrder.Ring.CompatibleRing M]
    {ι : Type*} [Nonempty ι] (S : ι → Subring M)
    (hdir : ∀ i j : ι, ∃ k : ι, S i ≤ S k ∧ S j ≤ S k)
    (hcov : ∀ x : M, ∃ i : ι, x ∈ S i)
    (hiso : ∀ i : ι, Nonempty (S i ≃+* R1Quot p)) :
    (∀ φ : FirstOrder.Language.ring.Sentence, IsAllExist φ → (R1Quot p ⊨ φ) → (M ⊨ φ)) ∧
    (∀ φ : FirstOrder.Language.ring.Sentence, φ.IsExistential → ((R1Quot p ⊨ φ) ↔ (M ⊨ φ))) := by
  let S' : ι → FirstOrder.Language.ring.Substructure M := fun i => subringToLangSubstructure (S i)
  have hdir' : ∀ i j : ι, ∃ k : ι, S' i ≤ S' k ∧ S' j ≤ S' k := hdir
  have hcov' : ∀ x : M, ∃ i : ι, x ∈ S' i := hcov
  have hiso' : ∀ i : ι, Nonempty (S' i ≃[FirstOrder.Language.ring] R1Quot p) := fun i => by
    obtain ⟨e⟩ := hiso i
    refine ⟨{
      toFun := fun x => e ⟨x.1, x.2⟩
      invFun := fun y => ⟨(e.symm y).1, (e.symm y).2⟩
      left_inv := fun x => by apply Subtype.ext; exact congrArg Subtype.val (e.symm_apply_apply ⟨x.1, x.2⟩)
      right_inv := fun y => e.apply_symm_apply y
      map_fun' := fun {n} fn x => by
        cases fn
        · have hsub : (FirstOrder.Language.Structure.funMap (L := FirstOrder.Language.ring)
              FirstOrder.Ring.addFunc x : S' i).1 = (x 0 : M) + (x 1 : M) :=
            FirstOrder.Ring.CompatibleRing.funMap_add (R := M) (fun k => (x k : M))
          rw [FirstOrder.Ring.CompatibleRing.funMap_add]
          change e ⟨(FirstOrder.Language.Structure.funMap FirstOrder.Ring.addFunc x : S' i).1, _⟩ =
            e ⟨(x 0).1, (x 0).2⟩ + e ⟨(x 1).1, (x 1).2⟩
          rw [← e.map_add]; congr 1; exact Subtype.ext hsub
        · have hsub : (FirstOrder.Language.Structure.funMap (L := FirstOrder.Language.ring)
              FirstOrder.Ring.mulFunc x : S' i).1 = (x 0 : M) * (x 1 : M) :=
            FirstOrder.Ring.CompatibleRing.funMap_mul (R := M) (fun k => (x k : M))
          rw [FirstOrder.Ring.CompatibleRing.funMap_mul]
          change e ⟨(FirstOrder.Language.Structure.funMap FirstOrder.Ring.mulFunc x : S' i).1, _⟩ =
            e ⟨(x 0).1, (x 0).2⟩ * e ⟨(x 1).1, (x 1).2⟩
          rw [← e.map_mul]; congr 1; exact Subtype.ext hsub
        · have hsub : (FirstOrder.Language.Structure.funMap (L := FirstOrder.Language.ring)
              FirstOrder.Ring.negFunc x : S' i).1 = -(x 0 : M) :=
            FirstOrder.Ring.CompatibleRing.funMap_neg (R := M) (fun k => (x k : M))
          rw [FirstOrder.Ring.CompatibleRing.funMap_neg]
          change e ⟨(FirstOrder.Language.Structure.funMap FirstOrder.Ring.negFunc x : S' i).1, _⟩ =
            -e ⟨(x 0).1, (x 0).2⟩
          rw [← e.map_neg]; congr 1; exact Subtype.ext hsub
        · have hsub : (FirstOrder.Language.Structure.funMap (L := FirstOrder.Language.ring)
              FirstOrder.Ring.zeroFunc x : S' i).1 = (0 : M) :=
            FirstOrder.Ring.CompatibleRing.funMap_zero (R := M) (fun k => (x k : M))
          rw [FirstOrder.Ring.CompatibleRing.funMap_zero]
          change e ⟨(FirstOrder.Language.Structure.funMap FirstOrder.Ring.zeroFunc x : S' i).1, _⟩ = 0
          rw [← e.map_zero]; congr 1; exact Subtype.ext hsub
        · have hsub : (FirstOrder.Language.Structure.funMap (L := FirstOrder.Language.ring)
              FirstOrder.Ring.oneFunc x : S' i).1 = (1 : M) :=
            FirstOrder.Ring.CompatibleRing.funMap_one (R := M) (fun k => (x k : M))
          rw [FirstOrder.Ring.CompatibleRing.funMap_one]
          change e ⟨(FirstOrder.Language.Structure.funMap FirstOrder.Ring.oneFunc x : S' i).1, _⟩ = 1
          rw [← e.map_one]; congr 1; exact Subtype.ext hsub
      map_rel' := fun {n} r => by cases r }⟩
  exact ⟨fun φ hφ => directed_union_ae_preservation S' hdir' hcov' hiso' φ hφ,
    fun φ hφ => directed_union_exists_eq S' hdir' hcov' hiso' φ hφ⟩

/-- **TARGET 1C — PART 3B (Consequence for $R_{\mathrm{Hahn}}$ via $R(M_{\mathrm{alg}}) \equiv R_{\mathrm{Hahn}}$):**
Whenever a ring `M` (such as $R(M_{\mathrm{alg}})$ for $M_{\mathrm{alg}} = L^{\mathrm{alg}} \cap \mathbb{F}_p((t^{\mathbb{Z}[1/p]}))$)
is both a directed union of subrings isomorphic to `R1Quot p` and elementarily equivalent to
`RHahnQuot p`, we immediately obtain $\mathrm{Th}_{\forall\exists}(R_1) \subseteq \mathrm{Th}_{\forall\exists}(R_{\mathrm{Hahn}})$
and $\mathrm{Th}_\exists(R_1) = \mathrm{Th}_\exists(R_{\mathrm{Hahn}})$! -/
theorem R1_Th_exists_eq_RHahn_of_alg_model (p : ℕ) [Fact p.Prime] {M : Type*} [CommRing M]
    [FirstOrder.Ring.CompatibleRing (R1Quot p)]
    [FirstOrder.Ring.CompatibleRing M]
    [FirstOrder.Ring.CompatibleRing (RHahnQuot p)]
    {ι : Type*} [Nonempty ι] (S : ι → Subring M)
    (hdir : ∀ i j : ι, ∃ k : ι, S i ≤ S k ∧ S j ≤ S k)
    (hcov : ∀ x : M, ∃ i : ι, x ∈ S i)
    (hiso : ∀ i : ι, Nonempty (S i ≃+* R1Quot p))
    (helem : ∀ φ : FirstOrder.Language.ring.Sentence, (M ⊨ φ) ↔ (RHahnQuot p ⊨ φ)) :
    (∀ φ : FirstOrder.Language.ring.Sentence, IsAllExist φ → (R1Quot p ⊨ φ) → (RHahnQuot p ⊨ φ)) ∧
    (∀ φ : FirstOrder.Language.ring.Sentence, φ.IsExistential → ((R1Quot p ⊨ φ) ↔ (RHahnQuot p ⊨ φ))) := by
  obtain ⟨hAE, hEx⟩ := R1_directed_union_ring_barrier p S hdir hcov hiso
  exact ⟨fun φ hφ hR1 => (helem φ).mp (hAE φ hφ hR1),
    fun φ hφ => (hEx φ hφ).trans (helem φ)⟩

/-! ### Part 3C ($p = 2$): $\mathrm{Hom}_{C_3}(\mathbb{F}_4, \mathbb{F}_2) = 0$, Explicit $M_{M4}$, & $\exists\forall$ 3-Way Separation -/

/-- The cyclic $C_3$-action on $\mathbb{F}_4 \cong \mathbb{F}_2 \times \mathbb{F}_2$
(corresponding to Frobenius on $\ker(X^4 + X^2 + X) \subset \mathbb{F}_8$ with basis $\theta, \theta^2$):
$(a, b) \mapsto (b, a + b)$. -/
def c3Act (v : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := (v.2, v.1 + v.2)

theorem c3Act_order_three (v : ZMod 2 × ZMod 2) : c3Act (c3Act (c3Act v)) = v := by
  rcases v with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

/-- **TARGET 1C — PART 3C ($\mathrm{Hom}_{C_3}(\mathbb{F}_4, \mathbb{F}_2) = 0$):**
Every $C_3$-invariant additive homomorphism $\mathbb{F}_4 \to \mathbb{F}_2$ is identically zero. -/
theorem hom_C3_F4_F2_eq_zero (f : ZMod 2 × ZMod 2 →+ ZMod 2)
    (hinv : ∀ v, f (c3Act v) = f v) : ∀ v, f v = 0 := by
  have h10 : f (1, 0) = f (0, 1) := by simpa [c3Act] using (hinv (1, 0)).symm
  have h01 : f (0, 1) = f (1, 1) := by simpa [c3Act] using (hinv (0, 1)).symm
  have hadd : f (1, 1) = f (1, 0) + f (0, 1) := by
    have hpair : ((1, 1) : ZMod 2 × ZMod 2) = (1, 0) + (0, 1) := by ext <;> decide
    rw [hpair, f.map_add]
  have hf10 : f (1, 0) = 0 := by
    have h2 : f (1, 0) = f (1, 0) + f (1, 0) := by
      calc f (1, 0) = f (0, 1) := h10
        _ = f (1, 1) := h01
        _ = f (1, 0) + f (0, 1) := hadd
        _ = f (1, 0) + f (1, 0) := by rw [← h10]
    have hchar : f (1, 0) + f (1, 0) = 0 := by
      have : ∀ x : ZMod 2, x + x = 0 := by decide
      exact this _
    rw [hchar] at h2; exact h2
  have hf01 : f (0, 1) = 0 := h10.symm.trans hf10
  have hf11 : f (1, 1) = 0 := h01.symm.trans hf01
  intro ⟨a, b⟩; fin_cases a <;> fin_cases b
  · exact f.map_zero
  · exact hf01
  · exact hf10
  · exact hf11

private theorem zmod2_add_self' (x : ZMod 2) : x + x = 0 := by
  revert x; decide

private theorem zmod2_sq (x : ZMod 2) : x ^ 2 = x := by
  revert x; decide

private theorem zmod2_cubic_ne_zero (x : ZMod 2) : x ^ 3 + x + 1 ≠ 0 := by
  revert x; decide

private theorem zmod2_ne_zero_eq_one (c : ZMod 2) (h : c ≠ 0) : c = 1 := by
  revert c h; decide

private theorem zmod2_sub_eq_add' (a b : ZMod 2) : a - b = a + b := by
  revert a b; decide

private theorem zmod2_cancel2 (a b : ZMod 2) : a + b + a = b := by
  revert a b; decide

private theorem hSeries2_add_self (x : HSeries 2) : x + x = 0 := by
  ext q; rw [HahnSeries.coeff_add, HahnSeries.coeff_zero]; exact zmod2_add_self' _

private theorem hSeries2_neg_eq (x : HSeries 2) : -x = x :=
  (add_eq_zero_iff_eq_neg.mp (hSeries2_add_self x)).symm

private theorem hSeries2_sub_eq_add (x y : HSeries 2) : x - y = x + y := by
  rw [sub_eq_add_neg, hSeries2_neg_eq]

private theorem hSeries2_add_sq (x y : HSeries 2) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have _ : CharP (HSeries 2) 2 := hSeries_charP 2
  exact add_pow_char x y 2

private theorem hSeries2_add_pow4 (x y : HSeries 2) : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have _ : CharP (HSeries 2) 2 := hSeries_charP 2
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
  exact add_pow_char_pow x y 2 2

private theorem hSeries2_coeff_sq (x : HSeries 2) (q : ℚ) :
    (x ^ 2).coeff q = x.coeff (q / 2) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h := hahn_coeff_pow_prime 2 x q
  norm_num at h
  exact h

private theorem hSeries2_coeff_pow4 (x : HSeries 2) (q : ℚ) :
    (x ^ 4).coeff q = x.coeff (q / 4) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hSeries2_coeff_sq, hSeries2_coeff_sq]
  congr 1; ring

/-- No element of the full Hahn field $H_2 = \mathbb{F}_2((t^{\mathbb{Q}}))$ is a root of
$X^3 + X + 1$ (since $k_{H_2} = \mathbb{F}_2$ has no $\mathbb{F}_8$). -/
theorem hSeries2_no_cubic_root (x : HSeries 2) : x ^ 3 + x + 1 ≠ 0 := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hlead : x.coeff x.order ≠ 0 := by
      rwa [ne_eq, HahnSeries.coeff_order_eq_zero]
    have hlead' : x.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hx0
    have hsq_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
    have hsq_ord : (x ^ 2).order = 2 * x.order := by
      rw [sq, HahnSeries.order_mul_of_ne_zero (mul_ne_zero hlead' hlead')]; ring
    have hsq_lead : (x ^ 2).coeff (2 * x.order) = x.coeff x.order ^ 2 := by
      rw [sq, show 2 * x.order = x.order + x.order by ring, HahnSeries.coeff_mul_order_add_order,
        HahnSeries.leadingCoeff_eq, sq]
    have hsq_lead' : (x ^ 2).leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hsq_ne
    have hcube_ord : (x ^ 3).order = 3 * x.order := by
      rw [show x ^ 3 = x ^ 2 * x by ring,
        HahnSeries.order_mul_of_ne_zero (mul_ne_zero hsq_lead' hlead'), hsq_ord]; ring
    have hcube_lead : (x ^ 3).coeff (3 * x.order) = x.coeff x.order ^ 3 := by
      rw [show x ^ 3 = x ^ 2 * x by ring,
        show 3 * x.order = (x ^ 2).order + x.order by rw [hsq_ord]; ring,
        HahnSeries.coeff_mul_order_add_order, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq,
        hsq_ord, hsq_lead]; ring
    intro heq
    rcases lt_trichotomy x.order 0 with hlt | hzero | hgt
    · have h := congrArg (fun f : HSeries 2 => f.coeff (3 * x.order)) heq
      rw [HahnSeries.coeff_zero, HahnSeries.coeff_add, HahnSeries.coeff_add, hcube_lead,
        HahnSeries.coeff_eq_zero_of_lt_order (by linarith : 3 * x.order < x.order)] at h
      have h10 : (1 : HSeries 2).coeff (3 * x.order) = 0 := by
        change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff (3 * x.order) = 0
        rw [HahnSeries.coeff_single, ite_eq_right (by linarith)]
      rw [h10, add_zero, add_zero] at h
      exact pow_ne_zero 3 hlead h
    · have h := congrArg (fun f : HSeries 2 => f.coeff 0) heq
      rw [HahnSeries.coeff_zero, HahnSeries.coeff_add, HahnSeries.coeff_add] at h
      have h3 : (x ^ 3).coeff 0 = x.coeff 0 ^ 3 := by
        have := hcube_lead; rwa [hzero, mul_zero] at this
      have h1 : (1 : HSeries 2).coeff 0 = 1 := by
        change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff 0 = 1
        rw [HahnSeries.coeff_single_same]
      rw [h3, h1] at h
      exact zmod2_cubic_ne_zero (x.coeff 0) h
    · have h := congrArg (fun f : HSeries 2 => f.coeff 0) heq
      rw [HahnSeries.coeff_zero, HahnSeries.coeff_add, HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_order (by rw [hcube_ord]; linarith : (0 : ℚ) < (x ^ 3).order),
        HahnSeries.coeff_eq_zero_of_lt_order hgt] at h
      have h1 : (1 : HSeries 2).coeff 0 = 1 := by
        change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff 0 = 1
        rw [HahnSeries.coeff_single_same]
      rw [h1, zero_add, zero_add] at h
      exact one_ne_zero h

/-- Uniqueness of degree-4 Moore roots in $H_2 = \mathbb{F}_2((t^{\mathbb{Q}}))$. -/
theorem hSeries2_moore4_unique {w₁ w₂ : HSeries 2}
    (h : w₁ ^ 4 + w₁ ^ 2 + w₁ = w₂ ^ 4 + w₂ ^ 2 + w₂) : w₁ = w₂ := by
  have h0 : (w₁ + w₂) ^ 4 + (w₁ + w₂) ^ 2 + (w₁ + w₂) = 0 := by
    rw [hSeries2_add_pow4, hSeries2_add_sq]
    have hr : (w₁ ^ 4 + w₂ ^ 4) + (w₁ ^ 2 + w₂ ^ 2) + (w₁ + w₂) =
        (w₁ ^ 4 + w₁ ^ 2 + w₁) + (w₂ ^ 4 + w₂ ^ 2 + w₂) := by ring
    rw [hr, h, hSeries2_add_self]
  have hfac : (w₁ + w₂) * ((w₁ + w₂) ^ 3 + (w₁ + w₂) + 1) = 0 := by
    linear_combination h0
  rcases mul_eq_zero.mp hfac with hv | hc
  · have := congrArg (· + w₂) hv
    rw [zero_add, add_assoc, hSeries2_add_self, add_zero] at this
    exact this
  · exact absurd hc (hSeries2_no_cubic_root (w₁ + w₂))

/-- Helper: cutoff bound for `a.coeff (q / 2^m)` when `q > 0`. -/
private theorem exists_moore4_pos_cutoff (a : HSeries 2) {q : ℚ} (hq : 0 < q) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → a.coeff (q / (2 : ℚ) ^ m) = 0 := by
  let S : Set ℚ := {r | r ∈ a.support ∧ ∃ m : ℕ, r = q / (2 : ℚ) ^ m}
  by_cases hne : S.Nonempty
  · have hwf : S.IsWF := a.isPWO_support.isWF.mono fun _ hr => hr.1
    let rmin := hwf.min hne
    have hmem : rmin ∈ S := hwf.min_mem hne
    obtain ⟨_, M, hM⟩ := hmem
    refine ⟨M + 1, fun m hm => ?_⟩
    by_contra hne0
    have hmS : q / (2 : ℚ) ^ m ∈ S := ⟨mem_supp.mpr hne0, m, rfl⟩
    have hlt : q / (2 : ℚ) ^ m < rmin := by
      rw [hM]
      exact div_lt_div_of_pos_left hq (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
    exact hwf.not_lt_min hne hmS hlt
  · refine ⟨0, fun m _ => ?_⟩
    by_contra hne0
    exact hne ⟨q / (2 : ℚ) ^ m, mem_supp.mpr hne0, m, rfl⟩

/-- Helper: cutoff bound for `a.coeff (2^m * q)` when `q < 0`. -/
private theorem exists_moore4_neg_cutoff (a : HSeries 2) {q : ℚ} (hq : q < 0) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → a.coeff ((2 : ℚ) ^ m * q) = 0 := by
  let S : Set ℚ := {r | r ∈ a.support ∧ ∃ m : ℕ, r = (2 : ℚ) ^ m * q}
  by_cases hne : S.Nonempty
  · have hwf : S.IsWF := a.isPWO_support.isWF.mono fun _ hr => hr.1
    let rmin := hwf.min hne
    have hmem : rmin ∈ S := hwf.min_mem hne
    obtain ⟨_, M, hM⟩ := hmem
    refine ⟨M + 1, fun m hm => ?_⟩
    by_contra hne0
    have hmS : (2 : ℚ) ^ m * q ∈ S := ⟨mem_supp.mpr hne0, m, rfl⟩
    have hlt : (2 : ℚ) ^ m * q < rmin := by
      rw [hM]
      have hpow : (2 : ℚ) ^ M < (2 : ℚ) ^ m := pow_lt_pow_right₀ (by norm_num) (by omega)
      nlinarith
    exact hwf.not_lt_min hne hmS hlt
  · refine ⟨0, fun m _ => ?_⟩
    by_contra hne0
    exact hne ⟨(2 : ℚ) ^ m * q, mem_supp.mpr hne0, m, rfl⟩

/-- Explicit global period-3 Fibonacci solver `moore4SolveHahn : HSeries 2 → HSeries 2` for
$w^4 + w^2 + w = a$ on the ENTIRE Hahn field $H_2 = \mathbb{F}_2((t^{\mathbb{Q}}))$! -/
def moore4SolveHahn (a : HSeries 2) : HSeries 2 := by
  classical
  let cf : ℚ → ZMod 2 := fun q =>
    if hpos : 0 < q then
      let M := Classical.choose (exists_moore4_pos_cutoff a hpos)
      ∑ m ∈ Finset.range M, if m % 3 ≠ 2 then a.coeff (q / (2 : ℚ) ^ m) else 0
    else if hneg : q < 0 then
      let M := Classical.choose (exists_moore4_neg_cutoff a hneg)
      ∑ m ∈ Finset.range M, if 2 ≤ m ∧ m % 3 ≠ 1 then a.coeff ((2 : ℚ) ^ m * q) else 0
    else
      a.coeff 0
  refine HahnSeries.mk cf ?_
  rw [Set.isPWO_iff_isWF, Set.isWF_iff_no_descending_seq]
  intro f hf hmem
  -- Every `f n` is in `Function.support cf`; either infinitely many are `> 0` or eventually `< 0`!
  by_cases hex_le0 : ∃ N : ℕ, f N ≤ 0
  · obtain ⟨N, hN⟩ := hex_le0
    -- Shift to `g k := f (N + 1 + k) < 0` (strictly decreasing, all `< 0`)!
    let g : ℕ → ℚ := fun k => f (N + 1 + k)
    have hg_anti : StrictAnti g := fun i j hij => hf (by omega)
    have hg_neg : ∀ k, g k < 0 := fun k => lt_of_lt_of_le (hf (by omega : N < N + 1 + k)) hN
    -- For each `k`, `cf (g k) ≠ 0`, so there exists `m k ≥ 2` with `2^(m k) * g k ∈ a.support`!
    have hex_m : ∀ k, ∃ m : ℕ, (2 : ℚ) ^ m * g k ∈ a.support := fun k => by
      have hne : cf (g k) ≠ 0 := hmem (N + 1 + k)
      dsimp only [cf] at hne
      rw [dite_eq_right (not_lt.mpr (hg_neg k).le), dite_eq_left (hg_neg k)] at hne
      obtain ⟨m, _, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      split_ifs at hmne with hc
      · exact ⟨m, mem_supp.mpr hmne⟩
      · exact (hmne rfl).elim
    let m : ℕ → ℕ := fun k => Classical.choose (hex_m k)
    let r : ℕ → ℚ := fun k => (2 : ℚ) ^ (m k) * g k
    have hr_supp : ∀ k, r k ∈ a.support := fun k => Classical.choose_spec (hex_m k)
    obtain ⟨φ, hφ_r⟩ := a.isPWO_support.exists_monotone_subseq hr_supp
    -- Since `r (φ k) = 2^(m (φ k)) * g (φ k)` is non-decreasing and `g (φ k) < 0` is strictly decreasing,
    -- `m (φ k)` MUST be strictly decreasing in `ℕ` — impossible!
    have hm_anti : StrictAnti (fun k => m (φ k)) := by
      intro i j hij
      have hrg : r (φ i) ≤ r (φ j) := hφ_r hij.le
      have hgg : g (φ j) < g (φ i) := hg_anti (φ.strictMono hij)
      have hgi_neg : g (φ i) < 0 := hg_neg (φ i)
      by_contra hnot
      have hle : m (φ i) ≤ m (φ j) := not_lt.mp hnot
      have hpow : (2 : ℚ) ^ m (φ i) ≤ (2 : ℚ) ^ m (φ j) :=
        pow_le_pow_right₀ (by norm_num) hle
      have h1 : (2 : ℚ) ^ m (φ j) * g (φ j) < (2 : ℚ) ^ m (φ j) * g (φ i) :=
        mul_lt_mul_of_pos_left hgg (by positivity)
      have h2 : (2 : ℚ) ^ m (φ j) * g (φ i) ≤ (2 : ℚ) ^ m (φ i) * g (φ i) := by
        nlinarith
      linarith
    have hcontra : ∀ k : ℕ, m (φ k) + k ≤ m (φ 0) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hlt : m (φ (k + 1)) < m (φ k) := hm_anti (Nat.lt_succ_self k)
        omega
    have := hcontra (m (φ 0) + 1)
    omega
  · push Not at hex_le0
    -- All `f k > 0`: for each `k`, there exists `m k` with `f k / 2^(m k) ∈ a.support`!
    have hex_m : ∀ k, ∃ m : ℕ, f k / (2 : ℚ) ^ m ∈ a.support := fun k => by
      have hne : cf (f k) ≠ 0 := hmem k
      dsimp only [cf] at hne
      rw [dite_eq_left (hex_le0 k)] at hne
      obtain ⟨m, _, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      split_ifs at hmne with hc
      · exact ⟨m, mem_supp.mpr hmne⟩
      · exact (hmne rfl).elim
    let m : ℕ → ℕ := fun k => Classical.choose (hex_m k)
    let r : ℕ → ℚ := fun k => f k / (2 : ℚ) ^ (m k)
    have hr_supp : ∀ k, r k ∈ a.support := fun k => Classical.choose_spec (hex_m k)
    obtain ⟨φ, hφ_r⟩ := a.isPWO_support.exists_monotone_subseq hr_supp
    have hm_anti : StrictAnti (fun k => m (φ k)) := by
      intro i j hij
      have hrg : r (φ i) ≤ r (φ j) := hφ_r hij.le
      have hff : f (φ j) < f (φ i) := hf (φ.strictMono hij)
      have hri_pos : 0 < r (φ i) := div_pos (hex_le0 (φ i)) (by positivity)
      by_contra hnot
      have hle : m (φ i) ≤ m (φ j) := not_lt.mp hnot
      have hpow : (2 : ℚ) ^ m (φ i) ≤ (2 : ℚ) ^ m (φ j) :=
        pow_le_pow_right₀ (by norm_num) hle
      have hfi : f (φ i) = (2 : ℚ) ^ m (φ i) * r (φ i) := by
        dsimp only [r]; field_simp [(pow_pos (by norm_num : (0 : ℚ) < 2) _).ne']
      have hfj : f (φ j) = (2 : ℚ) ^ m (φ j) * r (φ j) := by
        dsimp only [r]; field_simp [(pow_pos (by norm_num : (0 : ℚ) < 2) _).ne']
      have h1 : (2 : ℚ) ^ m (φ i) * r (φ i) ≤ (2 : ℚ) ^ m (φ j) * r (φ i) :=
        mul_le_mul_of_nonneg_right hpow hri_pos.le
      have h2 : (2 : ℚ) ^ m (φ j) * r (φ i) ≤ (2 : ℚ) ^ m (φ j) * r (φ j) :=
        mul_le_mul_of_nonneg_left hrg (by positivity)
      linarith
    have hcontra : ∀ k : ℕ, m (φ k) + k ≤ m (φ 0) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hlt : m (φ (k + 1)) < m (φ k) := hm_anti (Nat.lt_succ_self k)
        omega
    have := hcontra (m (φ 0) + 1)
    omega

private theorem moore4SolveHahn_coeff_pos (a : HSeries 2) {q : ℚ} (hq : 0 < q) (M : ℕ)
    (hM : ∀ m : ℕ, M ≤ m → a.coeff (q / (2 : ℚ) ^ m) = 0) :
    (moore4SolveHahn a).coeff q =
      ∑ m ∈ Finset.range M, if m % 3 ≠ 2 then a.coeff (q / (2 : ℚ) ^ m) else 0 := by
  classical
  change (if hpos : 0 < q then
      let M₀ := Classical.choose (exists_moore4_pos_cutoff a hpos)
      ∑ m ∈ Finset.range M₀, if m % 3 ≠ 2 then a.coeff (q / (2 : ℚ) ^ m) else 0
    else _) = _
  rw [dite_eq_left hq]
  dsimp only
  let M₀ := Classical.choose (exists_moore4_pos_cutoff a hq)
  have hM₀ : ∀ m : ℕ, M₀ ≤ m → a.coeff (q / (2 : ℚ) ^ m) = 0 :=
    Classical.choose_spec (exists_moore4_pos_cutoff a hq)
  let N := max M₀ M
  have h1 : ∑ m ∈ Finset.range M₀, (if m % 3 ≠ 2 then a.coeff (q / (2 : ℚ) ^ m) else 0) =
      ∑ m ∈ Finset.range N, (if m % 3 ≠ 2 then a.coeff (q / (2 : ℚ) ^ m) else 0) := by
    apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
    intro m _ hnot; simp only [Finset.mem_range, not_lt] at hnot
    rw [hM₀ m hnot]; simp
  have h2 : ∑ m ∈ Finset.range M, (if m % 3 ≠ 2 then a.coeff (q / (2 : ℚ) ^ m) else 0) =
      ∑ m ∈ Finset.range N, (if m % 3 ≠ 2 then a.coeff (q / (2 : ℚ) ^ m) else 0) := by
    apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
    intro m _ hnot; simp only [Finset.mem_range, not_lt] at hnot
    rw [hM m hnot]; simp
  exact h1.trans h2.symm

private theorem moore4SolveHahn_coeff_neg (a : HSeries 2) {q : ℚ} (hq : q < 0) (M : ℕ)
    (hM : ∀ m : ℕ, M ≤ m → a.coeff ((2 : ℚ) ^ m * q) = 0) :
    (moore4SolveHahn a).coeff q =
      ∑ m ∈ Finset.range M, if 2 ≤ m ∧ m % 3 ≠ 1 then a.coeff ((2 : ℚ) ^ m * q) else 0 := by
  classical
  change (if hpos : 0 < q then _
    else if hneg : q < 0 then
      let M₀ := Classical.choose (exists_moore4_neg_cutoff a hneg)
      ∑ m ∈ Finset.range M₀, if 2 ≤ m ∧ m % 3 ≠ 1 then a.coeff ((2 : ℚ) ^ m * q) else 0
    else _) = _
  rw [dite_eq_right (not_lt.mpr hq.le), dite_eq_left hq]
  dsimp only
  let M₀ := Classical.choose (exists_moore4_neg_cutoff a hq)
  have hM₀ : ∀ m : ℕ, M₀ ≤ m → a.coeff ((2 : ℚ) ^ m * q) = 0 :=
    Classical.choose_spec (exists_moore4_neg_cutoff a hq)
  let N := max M₀ M
  have h1 : ∑ m ∈ Finset.range M₀, (if 2 ≤ m ∧ m % 3 ≠ 1 then a.coeff ((2 : ℚ) ^ m * q) else 0) =
      ∑ m ∈ Finset.range N, (if 2 ≤ m ∧ m % 3 ≠ 1 then a.coeff ((2 : ℚ) ^ m * q) else 0) := by
    apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
    intro m _ hnot; simp only [Finset.mem_range, not_lt] at hnot
    rw [hM₀ m hnot]; simp
  have h2 : ∑ m ∈ Finset.range M, (if 2 ≤ m ∧ m % 3 ≠ 1 then a.coeff ((2 : ℚ) ^ m * q) else 0) =
      ∑ m ∈ Finset.range N, (if 2 ≤ m ∧ m % 3 ≠ 1 then a.coeff ((2 : ℚ) ^ m * q) else 0) := by
    apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
    intro m _ hnot; simp only [Finset.mem_range, not_lt] at hnot
    rw [hM m hnot]; simp
  exact h1.trans h2.symm

private theorem moore4SolveHahn_coeff_zero (a : HSeries 2) :
    (moore4SolveHahn a).coeff 0 = a.coeff 0 := by
  classical
  change (if hpos : (0 : ℚ) < 0 then
      ∑ m ∈ Finset.range (Classical.choose (exists_moore4_pos_cutoff a hpos)),
        if m % 3 ≠ 2 then a.coeff (0 / (2 : ℚ) ^ m) else 0
    else if hneg : (0 : ℚ) < 0 then
      ∑ m ∈ Finset.range (Classical.choose (exists_moore4_neg_cutoff a hneg)),
        if 2 ≤ m ∧ m % 3 ≠ 1 then a.coeff ((2 : ℚ) ^ m * 0) else 0
    else a.coeff 0) = a.coeff 0
  rw [dite_eq_right (lt_irrefl 0), dite_eq_right (lt_irrefl 0)]

/-- `moore4SolveHahn a` solves $w^4 + w^2 + w = a$ identically for EVERY `a : HSeries 2`! -/
theorem moore4SolveHahn_spec (a : HSeries 2) :
    moore4SolveHahn a ^ 4 + moore4SolveHahn a ^ 2 + moore4SolveHahn a = a := by
  ext q
  rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hSeries2_coeff_pow4, hSeries2_coeff_sq]
  rcases lt_trichotomy q 0 with hneg | rfl | hpos
  · obtain ⟨M, hM⟩ := exists_moore4_neg_cutoff a hneg
    have hq2 : q / 2 < 0 := by linarith
    have hq4 : q / 4 < 0 := by linarith
    have hM2 : ∀ m : ℕ, M + 1 ≤ m → a.coeff ((2 : ℚ) ^ m * (q / 2)) = 0 := fun m hm => by
      have hm1 : 1 ≤ m := by omega
      have hpow : (2 : ℚ) ^ m = (2 : ℚ) ^ (m - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hm1]
      have heq : (2 : ℚ) ^ m * (q / 2) = (2 : ℚ) ^ (m - 1) * q := by rw [hpow]; ring
      rw [heq]; exact hM (m - 1) (by omega)
    have hM4 : ∀ m : ℕ, M + 2 ≤ m → a.coeff ((2 : ℚ) ^ m * (q / 4)) = 0 := fun m hm => by
      have hm2 : 2 ≤ m := by omega
      have hpow : (2 : ℚ) ^ m = (2 : ℚ) ^ (m - 2) * 4 := by
        have h4 : (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
        rw [h4, ← pow_add, Nat.sub_add_cancel hm2]
      have heq : (2 : ℚ) ^ m * (q / 4) = (2 : ℚ) ^ (m - 2) * q := by rw [hpow]; ring
      rw [heq]; exact hM (m - 2) (by omega)
    rw [moore4SolveHahn_coeff_neg a hq4 (M + 4) (fun m hm => hM4 m (by omega)),
        moore4SolveHahn_coeff_neg a hq2 (M + 3) (fun m hm => hM2 m (by omega)),
        moore4SolveHahn_coeff_neg a hneg (M + 2) (fun m hm => hM m (by omega))]
    -- Re-index all three sums onto `k ∈ Finset.range (M + 2)`!
    have hs4 : ∑ m ∈ Finset.range (M + 4),
          (if 2 ≤ m ∧ m % 3 ≠ 1 then a.coeff ((2 : ℚ) ^ m * (q / 4)) else 0) =
        ∑ k ∈ Finset.range (M + 2),
          (if (k + 2) % 3 ≠ 1 then a.coeff ((2 : ℚ) ^ k * q) else 0) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.not_le.mpr (by omega : 0 < 2), Nat.not_le.mpr (by omega : 1 < 2),
        false_and, ↓reduceIte, add_zero]
      apply Finset.sum_congr rfl; intro k _
      have hk2 : 2 ≤ k + 2 := by omega
      have heq : (2 : ℚ) ^ (k + 2) * (q / 4) = (2 : ℚ) ^ k * q := by
        rw [pow_add]; ring
      simp only [hk2, true_and, heq]
    have hs2 : ∑ m ∈ Finset.range (M + 3),
          (if 2 ≤ m ∧ m % 3 ≠ 1 then a.coeff ((2 : ℚ) ^ m * (q / 2)) else 0) =
        ∑ k ∈ Finset.range (M + 2),
          (if 1 ≤ k ∧ (k + 1) % 3 ≠ 1 then a.coeff ((2 : ℚ) ^ k * q) else 0) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.not_le.mpr (by omega : 0 < 2), false_and, ↓reduceIte, add_zero]
      apply Finset.sum_congr rfl; intro k _
      have heq : (2 : ℚ) ^ (k + 1) * (q / 2) = (2 : ℚ) ^ k * q := by
        rw [pow_succ]; ring
      have hiff : (2 ≤ k + 1 ∧ (k + 1) % 3 ≠ 1) ↔ (1 ≤ k ∧ (k + 1) % 3 ≠ 1) := by omega
      simp only [hiff, heq]
    rw [hs4, hs2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      by_cases hk1 : k = 1
      · subst hk1; simp [zmod2_add_self']
      · have hge2 : 2 ≤ k := by omega
        have hge1 : 1 ≤ k := by omega
        simp only [hge1, hge2, true_and]
        have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hmod with h | h | h
        · have h1 : (k + 2) % 3 ≠ 1 := by omega
          have h2 : (k + 1) % 3 = 1 := by omega
          have h3 : k % 3 ≠ 1 := by omega
          simp [h1, h2, h3, zmod2_add_self']
        · have h1 : (k + 2) % 3 ≠ 1 := by omega
          have h2 : (k + 1) % 3 ≠ 1 := by omega
          have h3 : k % 3 = 1 := by omega
          simp [h1, h2, h3, zmod2_add_self']
        · have h1 : (k + 2) % 3 = 1 := by omega
          have h2 : (k + 1) % 3 ≠ 1 := by omega
          have h3 : k % 3 ≠ 1 := by omega
          simp [h1, h2, h3, zmod2_add_self']
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [zero_div, moore4SolveHahn_coeff_zero]
    rw [zmod2_add_self', zero_add]
  · obtain ⟨M, hM⟩ := exists_moore4_pos_cutoff a hpos
    have hq2 : 0 < q / 2 := by linarith
    have hq4 : 0 < q / 4 := by linarith
    have hM2 : ∀ m : ℕ, M ≤ m → a.coeff ((q / 2) / (2 : ℚ) ^ m) = 0 := fun m hm => by
      have heq : (q / 2) / (2 : ℚ) ^ m = q / (2 : ℚ) ^ (m + 1) := by rw [pow_succ]; ring
      rw [heq]; exact hM (m + 1) (by omega)
    have hM4 : ∀ m : ℕ, M ≤ m → a.coeff ((q / 4) / (2 : ℚ) ^ m) = 0 := fun m hm => by
      have heq : (q / 4) / (2 : ℚ) ^ m = q / (2 : ℚ) ^ (m + 2) := by rw [pow_add]; ring
      rw [heq]; exact hM (m + 2) (by omega)
    rw [moore4SolveHahn_coeff_pos a hq4 M hM4,
        moore4SolveHahn_coeff_pos a hq2 (M + 1) (fun m hm => hM2 m (by omega)),
        moore4SolveHahn_coeff_pos a hpos (M + 2) (fun m hm => hM m (by omega))]
    have hs4 : ∑ m ∈ Finset.range M, (if m % 3 ≠ 2 then a.coeff ((q / 4) / (2 : ℚ) ^ m) else 0) =
        ∑ k ∈ Finset.range (M + 2),
          (if 2 ≤ k ∧ (k - 2) % 3 ≠ 2 then a.coeff (q / (2 : ℚ) ^ k) else 0) := by
      symm
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.not_le.mpr (by omega : 0 < 2), Nat.not_le.mpr (by omega : 1 < 2),
        false_and, ↓reduceIte, add_zero]
      apply Finset.sum_congr rfl; intro m _
      have hm2 : 2 ≤ m + 2 := by omega
      have hsub : m + 2 - 2 = m := by omega
      have heq : q / (2 : ℚ) ^ (m + 2) = (q / 4) / (2 : ℚ) ^ m := by rw [pow_add]; ring
      simp only [hm2, true_and, hsub, heq]
    have hs2 : ∑ m ∈ Finset.range (M + 1), (if m % 3 ≠ 2 then a.coeff ((q / 2) / (2 : ℚ) ^ m) else 0) =
        ∑ k ∈ Finset.range (M + 2),
          (if 1 ≤ k ∧ (k - 1) % 3 ≠ 2 then a.coeff (q / (2 : ℚ) ^ k) else 0) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [Nat.not_le.mpr (by omega : 0 < 1), false_and, ↓reduceIte, add_zero]
      apply Finset.sum_congr rfl; intro m _
      have hm1 : 1 ≤ m + 1 := by omega
      have hsub : m + 1 - 1 = m := by omega
      have heq : q / (2 : ℚ) ^ (m + 1) = (q / 2) / (2 : ℚ) ^ m := by rw [pow_succ]; ring
      simp only [hm1, true_and, hsub, heq]
    rw [hs4, hs2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      by_cases hk1 : k = 1
      · subst hk1; simp [zmod2_add_self']
      · have hge2 : 2 ≤ k := by omega
        have hge1 : 1 ≤ k := by omega
        simp only [hge1, hge2, true_and]
        have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hmod with h | h | h
        · have h1 : (k - 2) % 3 ≠ 2 := by omega
          have h2 : (k - 1) % 3 = 2 := by omega
          have h3 : k % 3 ≠ 2 := by omega
          simp [h1, h2, h3, zmod2_add_self']
        · have h1 : (k - 2) % 3 = 2 := by omega
          have h2 : (k - 1) % 3 ≠ 2 := by omega
          have h3 : k % 3 ≠ 2 := by omega
          simp [h1, h2, h3, zmod2_add_self']
        · have h1 : (k - 2) % 3 ≠ 2 := by omega
          have h2 : (k - 1) % 3 ≠ 2 := by omega
          have h3 : k % 3 = 2 := by omega
          simp [h1, h2, h3, zmod2_add_self']
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- `moore4SolveHahn` preserves support inside `ℤ[1/2]`. -/
theorem moore4SolveHahn_isZInvP {a : HSeries 2} (ha : ∀ q ∈ a.support, IsZInvP 2 q) :
    ∀ q ∈ (moore4SolveHahn a).support, IsZInvP 2 q := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro q hq
  rw [mem_supp] at hq
  rcases lt_trichotomy q 0 with hneg | rfl | hpos
  · obtain ⟨M, hM⟩ := exists_moore4_neg_cutoff a hneg
    rw [moore4SolveHahn_coeff_neg a hneg M hM] at hq
    obtain ⟨m, _, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    split_ifs at hmne with hc
    · have hzp := ha _ (mem_supp.mpr hmne)
      have hdiv := isZInvP_div_pow_p hzp m
      norm_num at hdiv
      exact hdiv
    · exact (hmne rfl).elim
  · exact isZInvP_zero 2
  · obtain ⟨M, hM⟩ := exists_moore4_pos_cutoff a hpos
    rw [moore4SolveHahn_coeff_pos a hpos M hM] at hq
    obtain ⟨m, _, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    split_ifs at hmne with hc
    · have hzp := ha _ (mem_supp.mpr hmne)
      have hmul := isZInvP_mul_zpow 2 hzp (m : ℤ)
      simp only [zpow_natCast] at hmul
      norm_num at hmul
      rw [mul_div_cancel₀ _ (by positivity : (2 : ℚ) ^ m ≠ 0)] at hmul
      exact hmul
    · exact (hmne rfl).elim

/-! #### Elementary Degree-4 Moore Adjoining & Artin–Schreier Preservation -/

private theorem subfield_HSeries2_add_self (E : Subfield (HSeries 2)) (x : E) : x + x = 0 :=
  Subtype.ext (hSeries2_add_self x.1)

private theorem subfield_HSeries2_neg_eq (E : Subfield (HSeries 2)) (x : E) : -x = x :=
  Subtype.ext (hSeries2_neg_eq x.1)

private theorem subfield_HSeries2_sub_eq_add (E : Subfield (HSeries 2)) (x y : E) : x - y = x + y :=
  Subtype.ext (hSeries2_sub_eq_add x.1 y.1)

private theorem moore4_poly_no_quad_factor (E : Subfield (HSeries 2)) {a : HSeries 2} (ha : a ∈ E)
    (F Q : Polynomial E)
    (hFQ : (Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (⟨a, ha⟩ : E)) = F * Q)
    (hF2 : F.natDegree = 2) (hQ2 : Q.natDegree = 2) : False := by
  let P : Polynomial E := Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + Polynomial.C ⟨a, ha⟩
  have hP_c4 : P.coeff 4 = 1 := by
    dsimp only [P]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hF0 : F ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hF2; omega
  let lf : E := F.leadingCoeff
  have hlf_ne : lf ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF0
  let F' : Polynomial E := Polynomial.C lf⁻¹ * F
  let Q' : Polynomial E := Polynomial.C lf * Q
  have hF'Q' : P = F' * Q' := by
    dsimp only [P, F', Q']
    calc Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (⟨a, ha⟩ : E)
        = F * Q := hFQ
      _ = Polynomial.C (lf⁻¹ * lf) * (F * Q) := by rw [inv_mul_cancel₀ hlf_ne, map_one, one_mul]
      _ = (Polynomial.C lf⁻¹ * F) * (Polynomial.C lf * Q) := by rw [map_mul]; ring
  have hF'_deg : F'.natDegree = 2 := by
    dsimp only [F']; rw [mul_comm, Polynomial.natDegree_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero hlf_ne)), hF2]
  have hQ'_deg : Q'.natDegree = 2 := by
    dsimp only [Q']; rw [mul_comm, Polynomial.natDegree_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr hlf_ne), hQ2]
  have hF'_c2 : F'.coeff 2 = 1 := by
    have hfc2 : F.coeff 2 = lf := by
      dsimp only [lf]; rw [Polynomial.leadingCoeff, hF2]
    dsimp only [F']; rw [Polynomial.coeff_C_mul, hfc2, inv_mul_cancel₀ hlf_ne]
  have hQ'_c2 : Q'.coeff 2 = 1 := by
    have hP4 := congrArg (fun R : Polynomial E => R.coeff 4) hF'Q'
    have hmul4 : (F' * Q').coeff 4 = F'.coeff 2 * Q'.coeff 2 := by
      have h4 : (4 : ℕ) = F'.natDegree + Q'.natDegree := by omega
      rw [h4, Polynomial.coeff_mul_degree_add_degree, Polynomial.leadingCoeff, Polynomial.leadingCoeff,
        hF'_deg, hQ'_deg]
    rw [hP_c4, hmul4, hF'_c2, one_mul] at hP4
    exact hP4.symm
  let c : E := F'.coeff 1
  let r : E := F'.coeff 0
  let c' : E := Q'.coeff 1
  let s : E := Q'.coeff 0
  have hF'_eq : F' = Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C r := by
    ext k; rcases k with _ | _ | _ | k
    · simp [r]
    · simp [c]
    · simp [hF'_c2]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F'.natDegree < k + 3)]
      simp [Polynomial.coeff_X_pow]
  have hQ'_eq : Q' = Polynomial.X ^ 2 + Polynomial.C c' * Polynomial.X + Polynomial.C s := by
    ext k; rcases k with _ | _ | _ | k
    · simp [s]
    · simp [c']
    · simp [hQ'_c2]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q'.natDegree < k + 3)]
      simp [Polynomial.coeff_X_pow]
  have hP_exp : P = Polynomial.X ^ 4 + Polynomial.C (c + c') * Polynomial.X ^ 3 +
      Polynomial.C (r + s + c * c') * Polynomial.X ^ 2 +
      Polynomial.C (c * s + r * c') * Polynomial.X + Polynomial.C (r * s) := by
    rw [hF'Q', hF'_eq, hQ'_eq]; simp only [map_add, map_mul]; ring
  have hcoeff3 : c + c' = 0 := by
    have h := congrArg (fun R : Polynomial E => R.coeff 3) hP_exp
    have hl : P.coeff 3 = 0 := by dsimp only [P]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
    have hr : (Polynomial.X ^ 4 + Polynomial.C (c + c') * Polynomial.X ^ 3 +
        Polynomial.C (r + s + c * c') * Polynomial.X ^ 2 +
        Polynomial.C (c * s + r * c') * Polynomial.X + Polynomial.C (r * s)).coeff 3 = c + c' := by
      simp [-map_add, -map_mul, Polynomial.coeff_X_pow]
    rw [hl, hr] at h; exact h.symm
  have hcc' : c' = c := by
    have := congrArg (· + c) hcoeff3
    rw [zero_add, add_comm, ← add_assoc, subfield_HSeries2_add_self, zero_add] at this
    exact this
  have hcoeff2 : r + s + c * c' = 1 := by
    have h := congrArg (fun R : Polynomial E => R.coeff 2) hP_exp
    have hl : P.coeff 2 = 1 := by dsimp only [P]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
    have hr : (Polynomial.X ^ 4 + Polynomial.C (c + c') * Polynomial.X ^ 3 +
        Polynomial.C (r + s + c * c') * Polynomial.X ^ 2 +
        Polynomial.C (c * s + r * c') * Polynomial.X + Polynomial.C (r * s)).coeff 2 = r + s + c * c' := by
      simp [-map_add, -map_mul, Polynomial.coeff_X_pow]
    rw [hl, hr] at h; exact h.symm
  have hcoeff1 : c * s + r * c' = 1 := by
    have h := congrArg (fun R : Polynomial E => R.coeff 1) hP_exp
    have hl : P.coeff 1 = 1 := by dsimp only [P]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
    have hr : (Polynomial.X ^ 4 + Polynomial.C (c + c') * Polynomial.X ^ 3 +
        Polynomial.C (r + s + c * c') * Polynomial.X ^ 2 +
        Polynomial.C (c * s + r * c') * Polynomial.X + Polynomial.C (r * s)).coeff 1 = c * s + r * c' := by
      simp [-map_add, -map_mul, Polynomial.coeff_X_pow]
    rw [hl, hr] at h; exact h.symm
  rw [hcc'] at hcoeff2 hcoeff1
  have hrs : r + s = 1 + c ^ 2 := by
    have := congrArg (· + c * c) hcoeff2
    rw [add_assoc, subfield_HSeries2_add_self, add_zero, ← sq] at this
    exact this
  have hcub : c ^ 3 + c + 1 = 0 := by
    have h1 : c * (r + s) = 1 := by
      calc c * (r + s) = c * s + r * c := by ring
        _ = 1 := hcoeff1
    rw [hrs] at h1
    have h2 : c + c ^ 3 = 1 := by linear_combination h1
    have h3 := congrArg (· + 1) h2
    rw [subfield_HSeries2_add_self] at h3
    linear_combination h3
  exact hSeries2_no_cubic_root c.1 (by exact_mod_cast congrArg Subtype.val hcub)

/-- If `E ≤ HSeries 2` is any subfield and `w ∉ E` satisfies `w^4 + w^2 + w = a ∈ E`, then
`P(X) = X^4 + X^2 + X + a ∈ E[X]` has no divisor of degree `1, 2, 3`, and hence no nonzero
polynomial of degree `≤ 3` over `E` vanishes at `w`! -/
private theorem moore4_poly_no_low_deg_root (E : Subfield (HSeries 2)) {a w : HSeries 2}
    (ha : a ∈ E) (hw : w ^ 4 + w ^ 2 + w = a) (hw_not : w ∉ E)
    (D : Polynomial E) (hD0 : D ≠ 0) (hDdeg : D.natDegree ≤ 3) :
    D.eval₂ E.subtype w ≠ 0 := by
  classical
  let P : Polynomial E := Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + Polynomial.C ⟨a, ha⟩
  have hP_eval : P.eval₂ E.subtype w = 0 := by
    dsimp only [P]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    change w ^ 4 + w ^ 2 + w + a = 0
    rw [hw, hSeries2_add_self]
  have hP_deg : P.natDegree = 4 := by
    have hdeg_lt : (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (⟨a, ha⟩ : E)).natDegree < 4 := by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
      have h1 : (Polynomial.X ^ 2 + Polynomial.X : Polynomial E).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_add_le _ _) (by simp)
      have h2 : (Polynomial.C (⟨a, ha⟩ : E)).natDegree = 0 := Polynomial.natDegree_C _
      omega
    have hrew : P = Polynomial.X ^ 4 + (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C ⟨a, ha⟩) := by
      dsimp only [P]; ring
    rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hdeg_lt),
      Polynomial.natDegree_X_pow]
  have hP_ne : P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  -- First show any divisor `G ∣ P` has `G.natDegree = 0 ∨ G.natDegree = 4`!
  have hdvd_deg : ∀ G : Polynomial E, G ∣ P → G.natDegree = 0 ∨ G.natDegree = 4 := by
    intro G hGP
    obtain ⟨H, hGH⟩ := hGP
    have hG0 : G ≠ 0 := fun h0 => hP_ne (by rw [hGH, h0, zero_mul])
    have hH0 : H ≠ 0 := fun h0 => hP_ne (by rw [hGH, h0, mul_zero])
    have hsum : G.natDegree + H.natDegree = 4 := by
      rw [← Polynomial.natDegree_mul hG0 hH0, ← hGH, hP_deg]
    by_cases h04 : G.natDegree = 0 ∨ G.natDegree = 4
    · exact h04
    · exfalso
      have hno1 : ∀ F Q : Polynomial E, P = F * Q → F.natDegree = 1 → False := by
        intro F Q hFQ hF1
        have hF0 : F ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hF1; omega
        let c1 : E := F.coeff 1
        let c0 : E := F.coeff 0
        have hc1_ne : c1 ≠ 0 := by
          have h1 : c1 = F.leadingCoeff := by dsimp only [c1]; rw [Polynomial.leadingCoeff, hF1]
          rw [h1]; exact Polynomial.leadingCoeff_ne_zero.mpr hF0
        have hF_eq : F = Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := by
          ext k; rcases k with _ | _ | k
          · simp [c0]
          · simp [c1]
          · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < k + 2)]
            simp
        let r : E := c1⁻¹ * c0
        have hFr : F.eval r = 0 := by
          rw [hF_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_C]
          dsimp only [r]
          rw [← mul_assoc, mul_inv_cancel₀ hc1_ne, one_mul, subfield_HSeries2_add_self]
        have hPr : P.eval r = 0 := by rw [hFQ, Polynomial.eval_mul, hFr, zero_mul]
        have hPr' : r.1 ^ 4 + r.1 ^ 2 + r.1 + a = 0 := by
          have := congrArg Subtype.val hPr; simpa [P] using this
        have hr_eq : r.1 ^ 4 + r.1 ^ 2 + r.1 = a := by
          have := congrArg (· + a) hPr'
          rw [zero_add, add_assoc, hSeries2_add_self, add_zero] at this; exact this
        exact hw_not (hSeries2_moore4_unique (hw.trans hr_eq.symm) ▸ r.2)
      have hcases : G.natDegree = 1 ∨ G.natDegree = 2 ∨ G.natDegree = 3 := by omega
      rcases hcases with h1 | h2 | h3
      · exact hno1 G H hGH h1
      · exact moore4_poly_no_quad_factor E ha G H hGH h2 (by omega)
      · exact hno1 H G (by rw [mul_comm, ← hGH]) (by omega)
  -- Now finish via `gcd D P`:
  intro hDeval
  let G := EuclideanDomain.gcd D P
  have hGD : G ∣ D := EuclideanDomain.gcd_dvd_left D P
  have hGP : G ∣ P := EuclideanDomain.gcd_dvd_right D P
  have hG0 : G ≠ 0 := fun h0 => hP_ne (zero_dvd_iff.mp (h0 ▸ hGP))
  have hGdeg_le : G.natDegree ≤ 3 :=
    le_trans (Polynomial.natDegree_le_of_dvd hGD hD0) hDdeg
  have hGdeg0 : G.natDegree = 0 := by
    rcases hdvd_deg G hGP with h0 | h4
    · exact h0
    · omega
  have hGeval : G.eval₂ E.subtype w = 0 := by
    dsimp only [G]
    rw [EuclideanDomain.gcd_eq_gcd_ab D P, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_mul, hDeval, hP_eval, zero_mul, zero_mul, add_zero]
  rw [Polynomial.eq_C_of_natDegree_eq_zero hGdeg0, Polynomial.eval₂_C] at hGeval
  have hc0 : G.coeff 0 = 0 := Subtype.ext hGeval
  have hGzero : G = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hGdeg0, hc0, map_zero]
  exact hG0 hGzero

/-- Explicit 4-dimensional `E`-span `{c₀ + c₁ w + c₂ w^2 + c₃ w^3 : c_i ∈ E}` for a degree-4
Moore extension `w^4 + w^2 + w = a ∈ E` inside `HSeries 2`. -/
def moore4AdjSubfield (E : Subfield (HSeries 2)) {a w : HSeries 2}
    (ha : a ∈ E) (hw : w ^ 4 + w ^ 2 + w = a) : Subfield (HSeries 2) := by
  classical
  have hw4 : w ^ 4 = a + w + w ^ 2 := by
    have := congrArg (· + w ^ 2 + w) hw
    have hl : w ^ 4 + w ^ 2 + w + w ^ 2 + w = w ^ 4 := by
      have h1 : w ^ 2 + w ^ 2 = 0 := hSeries2_add_self _
      have h2 : w + w = 0 := hSeries2_add_self _
      linear_combination h1 + h2
    rw [hl] at this; linear_combination this
  have hw5 : w ^ 5 = a * w + w ^ 2 + w ^ 3 := by
    calc w ^ 5 = w * w ^ 4 := by ring
      _ = w * (a + w + w ^ 2) := by rw [hw4]
      _ = a * w + w ^ 2 + w ^ 3 := by ring
  have hw6 : w ^ 6 = a + w + (a + 1) * w ^ 2 + w ^ 3 := by
    calc w ^ 6 = w ^ 2 * w ^ 4 := by ring
      _ = w ^ 2 * (a + w + w ^ 2) := by rw [hw4]
      _ = a * w ^ 2 + w ^ 3 + w ^ 4 := by ring
      _ = a * w ^ 2 + w ^ 3 + (a + w + w ^ 2) := by rw [hw4]
      _ = a + w + (a + 1) * w ^ 2 + w ^ 3 := by ring
  let carrier : Set (HSeries 2) :=
    {x | ∃ c₀ c₁ c₂ c₃ : HSeries 2, c₀ ∈ E ∧ c₁ ∈ E ∧ c₂ ∈ E ∧ c₃ ∈ E ∧
      x = c₀ + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3}
  have hzero : (0 : HSeries 2) ∈ carrier :=
    ⟨0, 0, 0, 0, E.zero_mem, E.zero_mem, E.zero_mem, E.zero_mem, by ring⟩
  have hone : (1 : HSeries 2) ∈ carrier :=
    ⟨1, 0, 0, 0, E.one_mem, E.zero_mem, E.zero_mem, E.zero_mem, by ring⟩
  have hadd : ∀ {x y : HSeries 2}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier := by
    rintro x y ⟨c₀, c₁, c₂, c₃, hc0, hc1, hc2, hc3, rfl⟩ ⟨d₀, d₁, d₂, d₃, hd0, hd1, hd2, hd3, rfl⟩
    exact ⟨c₀ + d₀, c₁ + d₁, c₂ + d₂, c₃ + d₃,
      E.add_mem hc0 hd0, E.add_mem hc1 hd1, E.add_mem hc2 hd2, E.add_mem hc3 hd3, by ring⟩
  have hneg : ∀ {x : HSeries 2}, x ∈ carrier → -x ∈ carrier := fun hx => by
    rwa [hSeries2_neg_eq]
  have hmul : ∀ {x y : HSeries 2}, x ∈ carrier → y ∈ carrier → x * y ∈ carrier := by
    rintro x y ⟨c₀, c₁, c₂, c₃, hc0, hc1, hc2, hc3, rfl⟩ ⟨d₀, d₁, d₂, d₃, hd0, hd1, hd2, hd3, rfl⟩
    let e0 := c₀ * d₀ + (c₁ * d₃ + c₂ * d₂ + c₃ * d₁) * a + c₃ * d₃ * a
    let e1 := c₀ * d₁ + c₁ * d₀ + (c₁ * d₃ + c₂ * d₂ + c₃ * d₁) + (c₂ * d₃ + c₃ * d₂) * a + c₃ * d₃
    let e2 := c₀ * d₂ + c₁ * d₁ + c₂ * d₀ + (c₁ * d₃ + c₂ * d₂ + c₃ * d₁) + (c₂ * d₃ + c₃ * d₂) +
      c₃ * d₃ * (a + 1)
    let e3 := c₀ * d₃ + c₁ * d₂ + c₂ * d₁ + c₃ * d₀ + (c₂ * d₃ + c₃ * d₂) + c₃ * d₃
    refine ⟨e0, e1, e2, e3, ?_, ?_, ?_, ?_, ?_⟩
    · exact E.add_mem (E.add_mem (E.mul_mem hc0 hd0) (E.mul_mem (E.add_mem (E.add_mem (E.mul_mem hc1 hd3) (E.mul_mem hc2 hd2)) (E.mul_mem hc3 hd1)) ha)) (E.mul_mem (E.mul_mem hc3 hd3) ha)
    · exact E.add_mem (E.add_mem (E.add_mem (E.add_mem (E.mul_mem hc0 hd1) (E.mul_mem hc1 hd0)) (E.add_mem (E.add_mem (E.mul_mem hc1 hd3) (E.mul_mem hc2 hd2)) (E.mul_mem hc3 hd1))) (E.mul_mem (E.add_mem (E.mul_mem hc2 hd3) (E.mul_mem hc3 hd2)) ha)) (E.mul_mem hc3 hd3)
    · exact E.add_mem (E.add_mem (E.add_mem (E.add_mem (E.add_mem (E.mul_mem hc0 hd2) (E.mul_mem hc1 hd1)) (E.mul_mem hc2 hd0)) (E.add_mem (E.add_mem (E.mul_mem hc1 hd3) (E.mul_mem hc2 hd2)) (E.mul_mem hc3 hd1))) (E.add_mem (E.mul_mem hc2 hd3) (E.mul_mem hc3 hd2))) (E.mul_mem (E.mul_mem hc3 hd3) (E.add_mem ha E.one_mem))
    · exact E.add_mem (E.add_mem (E.add_mem (E.add_mem (E.add_mem (E.mul_mem hc0 hd3) (E.mul_mem hc1 hd2)) (E.mul_mem hc2 hd1)) (E.mul_mem hc3 hd0)) (E.add_mem (E.mul_mem hc2 hd3) (E.mul_mem hc3 hd2))) (E.mul_mem hc3 hd3)
    · dsimp only [e0, e1, e2, e3]
      linear_combination (c₁ * d₃ + c₂ * d₂ + c₃ * d₁) * hw4 +
        (c₂ * d₃ + c₃ * d₂) * hw5 + (c₃ * d₃) * hw6
  have heval_mem : ∀ Q : Polynomial E, Q.eval₂ E.subtype w ∈ carrier := by
    intro Q; induction Q using Polynomial.induction_on' with
    | add p q ihp ihq => rw [Polynomial.eval₂_add]; exact hadd ihp ihq
    | monomial n c =>
      rw [Polynomial.eval₂_monomial]
      have hwn : w ^ n ∈ carrier := by
        induction n with
        | zero => simpa using hone
        | succ n ihn =>
          rw [pow_succ]; exact hmul ihn ⟨0, 1, 0, 0, E.zero_mem, E.one_mem, E.zero_mem, E.zero_mem, by ring⟩
      change c.1 * w ^ n ∈ carrier
      exact hmul ⟨c.1, 0, 0, 0, c.2, E.zero_mem, E.zero_mem, E.zero_mem, by ring⟩ hwn
  refine
    { carrier := carrier
      mul_mem' := hmul
      one_mem' := hone
      add_mem' := hadd
      zero_mem' := hzero
      neg_mem' := hneg
      inv_mem' := fun {x} hx => ?_ }
  by_cases hx0 : x = 0
  · subst hx0; simpa using hzero
  · by_cases hwE : w ∈ E
    · rcases hx with ⟨c₀, c₁, c₂, c₃, hc0, hc1, hc2, hc3, rfl⟩
      have hxE : c₀ + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3 ∈ E :=
        E.add_mem (E.add_mem (E.add_mem hc0 (E.mul_mem hc1 hwE)) (E.mul_mem hc2 (E.pow_mem hwE 2)))
          (E.mul_mem hc3 (E.pow_mem hwE 3))
      exact ⟨(c₀ + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3)⁻¹, 0, 0, 0,
        E.inv_mem hxE, E.zero_mem, E.zero_mem, E.zero_mem, by ring⟩
    · rcases hx with ⟨c₀, c₁, c₂, c₃, hc0, hc1, hc2, hc3, rfl⟩
      let D : Polynomial E := Polynomial.C ⟨c₀, hc0⟩ + Polynomial.C ⟨c₁, hc1⟩ * Polynomial.X +
        Polynomial.C ⟨c₂, hc2⟩ * Polynomial.X ^ 2 + Polynomial.C ⟨c₃, hc3⟩ * Polynomial.X ^ 3
      let P : Polynomial E := Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + Polynomial.C ⟨a, ha⟩
      have hDx : D.eval₂ E.subtype w = c₀ + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3 := by
        dsimp only [D]; simp
      have hD0 : D ≠ 0 := fun h0 => hx0 (by rw [← hDx, h0, Polynomial.eval₂_zero])
      have hDdeg : D.natDegree ≤ 3 := by
        dsimp only [D]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
            exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
          · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      let G := EuclideanDomain.gcd D P
      have hGD : G ∣ D := EuclideanDomain.gcd_dvd_left D P
      have hGP : G ∣ P := EuclideanDomain.gcd_dvd_right D P
      have hP_eval : P.eval₂ E.subtype w = 0 := by
        dsimp only [P]
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
        change w ^ 4 + w ^ 2 + w + a = 0; rw [hw, hSeries2_add_self]
      have hGdeg : G.natDegree ≤ 3 := le_trans (Polynomial.natDegree_le_of_dvd hGD hD0) hDdeg
      have hG0 : G ≠ 0 := fun h0 => hD0 (zero_dvd_iff.mp (h0 ▸ hGD))
      have hGeval_ne : G.eval₂ E.subtype w ≠ 0 :=
        moore4_poly_no_low_deg_root E ha hw hwE G hG0 hGdeg
      -- `G ∣ P` and `G.natDegree ≤ 3` force `G.natDegree = 0`, else `G` would vanish at `w` or contradict!
      -- Wait: even simpler! `G ∣ P` implies `G.natDegree = 0` because `G ≠ 0` and if `1 ≤ G.natDegree ≤ 3`,
      -- wait: `G` DOES NOT vanish at `w`, so `P = G * H` gives `H.eval₂ w = 0` with `H.natDegree ≤ 3`!
      have hGdeg0 : G.natDegree = 0 := by
        by_contra hne0
        obtain ⟨H, hGH⟩ := hGP
        have hP_deg : P.natDegree = 4 := by
          dsimp only [P]
          have hrew : Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (⟨a, ha⟩ : E) =
              Polynomial.X ^ 4 + (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C ⟨a, ha⟩) := by ring
          rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
          rw [Polynomial.natDegree_X_pow]
          refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
          have h1 : (Polynomial.X ^ 2 + Polynomial.X : Polynomial E).natDegree ≤ 2 :=
            le_trans (Polynomial.natDegree_add_le _ _) (by simp)
          have h2 : (Polynomial.C (⟨a, ha⟩ : E)).natDegree = 0 := Polynomial.natDegree_C _
          omega
        have hP0 : P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
        have hH0 : H ≠ 0 := fun h0 => hP0 (by rw [hGH, h0, mul_zero])
        have hHdeg : H.natDegree ≤ 3 := by
          have := Polynomial.natDegree_mul hG0 hH0
          rw [← hGH, hP_deg] at this; omega
        have hHeval : H.eval₂ E.subtype w = 0 := by
          have := hP_eval
          rw [hGH, Polynomial.eval₂_mul] at this
          exact (mul_eq_zero.mp this).resolve_left hGeval_ne
        exact moore4_poly_no_low_deg_root E ha hw hwE H hH0 hHdeg hHeval
      let g₀ : E := G.coeff 0
      have hG_C : G = Polynomial.C g₀ := Polynomial.eq_C_of_natDegree_eq_zero hGdeg0
      have hg₀_ne : g₀ ≠ 0 := fun h0 => hG0 (by rw [hG_C, h0, map_zero])
      have hbez : (g₀ : HSeries 2) = (c₀ + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3) *
          (EuclideanDomain.gcdA D P).eval₂ E.subtype w := by
        have h := congrArg (Polynomial.eval₂ E.subtype w) (EuclideanDomain.gcd_eq_gcd_ab D P)
        change G.eval₂ E.subtype w = _ at h
        rw [hG_C, Polynomial.eval₂_C, Polynomial.eval₂_add, Polynomial.eval₂_mul,
          Polynomial.eval₂_mul, hDx, hP_eval, zero_mul, add_zero] at h
        exact h
      have hinv_eq : (c₀ + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3)⁻¹ =
          (g₀⁻¹ : E).1 * (EuclideanDomain.gcdA D P).eval₂ E.subtype w := by
        have hmul1 : (c₀ + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3) *
            ((g₀⁻¹ : E).1 * (EuclideanDomain.gcdA D P).eval₂ E.subtype w) = 1 := by
          calc (c₀ + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3) *
                ((g₀⁻¹ : E).1 * (EuclideanDomain.gcdA D P).eval₂ E.subtype w)
              = (g₀⁻¹ : E).1 * ((c₀ + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3) *
                  (EuclideanDomain.gcdA D P).eval₂ E.subtype w) := by ring
            _ = (g₀⁻¹ : E).1 * g₀.1 := by rw [← hbez]
            _ = 1 := by exact_mod_cast inv_mul_cancel₀ hg₀_ne
        exact inv_eq_of_mul_eq_one_right hmul1
      rw [hinv_eq]
      exact hmul ⟨(g₀⁻¹ : E).1, 0, 0, 0, (g₀⁻¹ : E).2, E.zero_mem, E.zero_mem, E.zero_mem, by ring⟩
        (heval_mem (EuclideanDomain.gcdA D P))

theorem moore4AdjSubfield_eq_closure (E : Subfield (HSeries 2)) {a w : HSeries 2}
    (ha : a ∈ E) (hw : w ^ 4 + w ^ 2 + w = a) :
    moore4AdjSubfield E ha hw = Subfield.closure (insert w (E : Set (HSeries 2))) := by
  apply le_antisymm
  · rintro x ⟨c₀, c₁, c₂, c₃, hc0, hc1, hc2, hc3, rfl⟩
    let S := Subfield.closure (insert w (E : Set (HSeries 2)))
    have hwS : w ∈ S := Subfield.subset_closure (Set.mem_insert w _)
    have hES : ∀ z ∈ E, z ∈ S := fun z hz => Subfield.subset_closure (Set.mem_insert_of_mem w hz)
    exact S.add_mem (S.add_mem (S.add_mem (hES c₀ hc0) (S.mul_mem (hES c₁ hc1) hwS))
      (S.mul_mem (hES c₂ hc2) (S.pow_mem hwS 2))) (S.mul_mem (hES c₃ hc3) (S.pow_mem hwS 3))
  · rw [Subfield.closure_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxE
    · exact ⟨0, 1, 0, 0, E.zero_mem, E.one_mem, E.zero_mem, E.zero_mem, by ring⟩
    · exact ⟨x, 0, 0, 0, hxE, E.zero_mem, E.zero_mem, E.zero_mem, by ring⟩

/-- **TARGET 1C — PART 3C (Unconditional Preservation of ALL Artin–Schreier Classes under Degree-4 Moore Adjunction):**
For EVERY subfield `E ≤ HSeries 2`, EVERY `a ∈ E`, EVERY root `w ∈ HSeries 2` of `w^4 + w^2 + w = a`,
and EVERY `b ∈ E`:
$$(\exists u \in E(w),\, u^2 + u = b) \;\Longleftrightarrow\; (\exists u \in E,\, u^2 + u = b)!$$ -/
theorem moore4_adjunction_preserves_AS (E : Subfield (HSeries 2)) {a w : HSeries 2}
    (ha : a ∈ E) (hw : w ^ 4 + w ^ 2 + w = a) {b : HSeries 2} (hb : b ∈ E) :
    (∃ u ∈ Subfield.closure (insert w (E : Set (HSeries 2))), u ^ 2 + u = b) ↔
    (∃ u ∈ E, u ^ 2 + u = b) := by
  constructor
  · rintro ⟨u, hu, hub⟩
    rw [← moore4AdjSubfield_eq_closure E ha hw] at hu
    by_cases hwE : w ∈ E
    · rcases hu with ⟨c₀, c₁, c₂, c₃, hc0, hc1, hc2, hc3, rfl⟩
      refine ⟨c₀ + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3, ?_, hub⟩
      exact E.add_mem (E.add_mem (E.add_mem hc0 (E.mul_mem hc1 hwE)) (E.mul_mem hc2 (E.pow_mem hwE 2)))
        (E.mul_mem hc3 (E.pow_mem hwE 3))
    · rcases hu with ⟨c₀, c₁, c₂, c₃, hc0, hc1, hc2, hc3, rfl⟩
      have hw4 : w ^ 4 = a + w + w ^ 2 := by
        have := congrArg (· + w ^ 2 + w) hw
        have hl : w ^ 4 + w ^ 2 + w + w ^ 2 + w = w ^ 4 := by
          linear_combination hSeries2_add_self (w ^ 2) + hSeries2_add_self w
        rw [hl] at this; linear_combination this
      have hw6 : w ^ 6 = a + w + (a + 1) * w ^ 2 + w ^ 3 := by
        calc w ^ 6 = w ^ 2 * w ^ 4 := by ring
          _ = w ^ 2 * (a + w + w ^ 2) := by rw [hw4]
          _ = a * w ^ 2 + w ^ 3 + w ^ 4 := by ring
          _ = a * w ^ 2 + w ^ 3 + (a + w + w ^ 2) := by rw [hw4]
          _ = a + w + (a + 1) * w ^ 2 + w ^ 3 := by ring
      -- Expand `u^2 + u + b = 0` in the `E`-basis `{1, w, w^2, w^3}`!
      let e0 := c₀ ^ 2 + c₀ + a * c₂ ^ 2 + a * c₃ ^ 2 + b
      let e1 := c₁ + c₂ ^ 2 + c₃ ^ 2
      let e2 := c₂ + c₁ ^ 2 + c₂ ^ 2 + (a + 1) * c₃ ^ 2
      let e3 := c₃ ^ 2 + c₃
      have he0 : e0 ∈ E := E.add_mem (E.add_mem (E.add_mem (E.add_mem (E.pow_mem hc0 2) hc0)
        (E.mul_mem ha (E.pow_mem hc2 2))) (E.mul_mem ha (E.pow_mem hc3 2))) hb
      have he1 : e1 ∈ E := E.add_mem (E.add_mem hc1 (E.pow_mem hc2 2)) (E.pow_mem hc3 2)
      have he2 : e2 ∈ E := E.add_mem (E.add_mem (E.add_mem hc2 (E.pow_mem hc1 2)) (E.pow_mem hc2 2))
        (E.mul_mem (E.add_mem ha E.one_mem) (E.pow_mem hc3 2))
      have he3 : e3 ∈ E := E.add_mem (E.pow_mem hc3 2) hc3
      have hsq : (c₀ + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3) ^ 2 =
          c₀ ^ 2 + c₁ ^ 2 * w ^ 2 + c₂ ^ 2 * w ^ 4 + c₃ ^ 2 * w ^ 6 := by
        rw [hSeries2_add_sq, hSeries2_add_sq, hSeries2_add_sq]; ring
      have hcomb : e0 + e1 * w + e2 * w ^ 2 + e3 * w ^ 3 = 0 := by
        have hzero : (c₀ + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3) ^ 2 +
            (c₀ + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3) + b = 0 := by
          rw [hub, hSeries2_add_self]
        dsimp only [e0, e1, e2, e3]
        linear_combination hzero - hsq - c₂ ^ 2 * hw4 - c₃ ^ 2 * hw6
      -- By `moore4_poly_no_low_deg_root`, all 4 coefficients `e0, e1, e2, e3` MUST vanish!
      let D : Polynomial E := Polynomial.C ⟨e0, he0⟩ + Polynomial.C ⟨e1, he1⟩ * Polynomial.X +
        Polynomial.C ⟨e2, he2⟩ * Polynomial.X ^ 2 + Polynomial.C ⟨e3, he3⟩ * Polynomial.X ^ 3
      have hD0 : D = 0 := by
        by_contra hne
        have hDdeg : D.natDegree ≤ 3 := by
          dsimp only [D]
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
            · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
              exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
            · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
          · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        exact moore4_poly_no_low_deg_root E ha hw hwE D hne hDdeg (by dsimp only [D]; simpa using hcomb)
      have he3_0 : e3 = 0 := by
        have := congrArg (fun Q : Polynomial E => (Q.coeff 3).1) hD0
        dsimp only [D] at this; simpa [Polynomial.coeff_X_pow] using this
      have he1_0 : e1 = 0 := by
        have := congrArg (fun Q : Polynomial E => (Q.coeff 1).1) hD0
        dsimp only [D] at this; simpa [Polynomial.coeff_X_pow] using this
      have he2_0 : e2 = 0 := by
        have := congrArg (fun Q : Polynomial E => (Q.coeff 2).1) hD0
        dsimp only [D] at this; simpa [Polynomial.coeff_X_pow] using this
      have he0_0 : e0 = 0 := by
        have := congrArg (fun Q : Polynomial E => (Q.coeff 0).1) hD0
        dsimp only [D] at this; simpa [Polynomial.coeff_X_pow] using this
      -- From `c₃ * (c₃ + 1) = e3 = 0`, split on `c₃ = 0` vs `c₃ = 1`!
      have hc3_cases : c₃ = 0 ∨ c₃ = 1 := by
        have hfac : c₃ * (c₃ + 1) = 0 := by linear_combination he3_0
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact Or.inl h0
        · right
          have := congrArg (· + 1) h1
          rw [zero_add, add_assoc, hSeries2_add_self, add_zero] at this; exact this
      have hc1_eq : c₁ = c₂ ^ 2 + c₃ ^ 2 := by
        have := congrArg (· + c₁) he1_0
        dsimp only [e1] at this
        have hl : c₁ + c₂ ^ 2 + c₃ ^ 2 + c₁ = c₂ ^ 2 + c₃ ^ 2 := by
          linear_combination hSeries2_add_self c₁
        rw [zero_add, hl] at this; exact this.symm
      rcases hc3_cases with hc3_0 | hc3_1
      · -- Case `c₃ = 0`: `c₂^4 + c₂^2 + c₂ = 0`, so `c₂ = 0`, hence `c₁ = 0` and `c₀^2 + c₀ = b`!
        have hc1_sq : c₁ ^ 2 = c₂ ^ 4 := by rw [hc1_eq, hc3_0]; ring
        have hc2_m4 : c₂ ^ 4 + c₂ ^ 2 + c₂ = 0 := by
          dsimp only [e2] at he2_0
          rw [hc1_sq, hc3_0] at he2_0; linear_combination he2_0
        have hc2_0 : c₂ = 0 := hSeries2_moore4_unique (by rw [hc2_m4]; ring)
        have hc0_sol : c₀ ^ 2 + c₀ = b := by
          dsimp only [e0] at he0_0
          rw [hc2_0, hc3_0] at he0_0
          have := congrArg (· + b) he0_0
          have hl : c₀ ^ 2 + c₀ + a * 0 ^ 2 + a * 0 ^ 2 + b + b = c₀ ^ 2 + c₀ := by
            linear_combination hSeries2_add_self b
          rw [zero_add, hl] at this; exact this
        exact ⟨c₀, hc0, hc0_sol⟩
      · -- Case `c₃ = 1`: `c₂^4 + c₂^2 + c₂ = a`, contradicting `w ∉ E` by uniqueness!
        have hc1_sq : c₁ ^ 2 = c₂ ^ 4 + 1 := by
          rw [hc1_eq, hc3_1, one_pow, hSeries2_add_sq]; ring
        have hc2_m4 : c₂ ^ 4 + c₂ ^ 2 + c₂ = a := by
          dsimp only [e2] at he2_0
          rw [hc1_sq, hc3_1] at he2_0
          have h11 : (1 : HSeries 2) + 1 = 0 := hSeries2_add_self 1
          have haa : a + a = 0 := hSeries2_add_self a
          linear_combination he2_0 - h11 - haa
        have hwc2 : w = c₂ := hSeries2_moore4_unique (hw.trans hc2_m4.symm)
        exact (hwE (hwc2 ▸ hc2)).elim
  · rintro ⟨u, hu, hub⟩
    exact ⟨u, Subfield.subset_closure (Set.mem_insert_of_mem w hu), hub⟩

/-! #### Complete Subfields of $H_2$, Finite Complete Moore-4 Towers, & Explicit `M4Subfield` / `RM4Quot` -/

/-- `HasOrderGe B f` means all exponents in `f.support` are `≥ B` (i.e. `∀ q < B, f.coeff q = 0`). -/
def HasOrderGe (B : ℚ) (f : HSeries 2) : Prop := ∀ q < B, f.coeff q = 0

/-- `TendstoOrder seq` means `v(seq n) → +∞` as `n → ∞`. -/
def TendstoOrder (seq : ℕ → HSeries 2) : Prop :=
  ∀ B : ℚ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → HasOrderGe B (seq n)

/-- Infinite Hahn sum `∑_{n=0}^∞ seq n` for any sequence `seq : ℕ → HSeries 2` with `v(seq n) → +∞`. -/
def hahnNatSum (seq : ℕ → HSeries 2) (h : TendstoOrder seq) : HSeries 2 := by
  classical
  let cf : ℚ → ZMod 2 := fun q =>
    let N := Classical.choose (h (q + 1))
    ∑ n ∈ Finset.range N, (seq n).coeff q
  refine HahnSeries.mk cf ?_
  rw [Set.isPWO_iff_isWF, Set.isWF_iff_no_descending_seq]
  intro f hf hmem
  -- Every `f k ≤ f 0 < f 0 + 1`, so only finitely many `n < N₀` can contribute to any `f k`!
  obtain ⟨N₀, hN₀⟩ := h (f 0 + 1)
  have hsub : ∀ k, f k ∈ ⋃ n ∈ Finset.range N₀, (seq n).support := fun k => by
    have hfk_le : f k ≤ f 0 := hf.antitone (Nat.zero_le k)
    have hne : cf (f k) ≠ 0 := hmem k
    dsimp only [cf] at hne
    obtain ⟨n, _, hnne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hn_lt : n < N₀ := by
      by_contra hge
      exact hnne (hN₀ n (not_lt.mp hge) (f k) (by linarith))
    exact Set.mem_biUnion (Finset.mem_range.mpr hn_lt) (mem_supp.mpr hnne)
  -- A finite union of PWO sets is PWO (hence WF)!
  have hunion_pwo : ∀ s : Finset ℕ, (⋃ n ∈ s, (seq n).support).IsPWO := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [Set.isPWO_empty]
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      exact (seq a).isPWO_support.union ih
  exact (Set.isWF_iff_no_descending_seq.mp (hunion_pwo (Finset.range N₀)).isWF) f hf hsub

theorem hahnNatSum_coeff (seq : ℕ → HSeries 2) (h : TendstoOrder seq) (q : ℚ) (M : ℕ)
    (hM : ∀ n : ℕ, M ≤ n → (seq n).coeff q = 0) :
    (hahnNatSum seq h).coeff q = ∑ n ∈ Finset.range M, (seq n).coeff q := by
  classical
  change (∑ n ∈ Finset.range (Classical.choose (h (q + 1))), (seq n).coeff q) = _
  let M₀ := Classical.choose (h (q + 1))
  have hM₀ : ∀ n : ℕ, M₀ ≤ n → (seq n).coeff q = 0 := fun n hn =>
    Classical.choose_spec (h (q + 1)) n hn q (by linarith)
  let K := max M₀ M
  have h1 : ∑ n ∈ Finset.range M₀, (seq n).coeff q = ∑ n ∈ Finset.range K, (seq n).coeff q := by
    apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
    intro n _ hnot; simp only [Finset.mem_range, not_lt] at hnot
    exact hM₀ n hnot
  have h2 : ∑ n ∈ Finset.range M, (seq n).coeff q = ∑ n ∈ Finset.range K, (seq n).coeff q := by
    apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
    intro n _ hnot; simp only [Finset.mem_range, not_lt] at hnot
    exact hM n hnot
  exact h1.trans h2.symm

theorem tendstoOrder_add {s₁ s₂ : ℕ → HSeries 2} (h₁ : TendstoOrder s₁) (h₂ : TendstoOrder s₂) :
    TendstoOrder (fun n => s₁ n + s₂ n) := fun B => by
  obtain ⟨N₁, hN₁⟩ := h₁ B; obtain ⟨N₂, hN₂⟩ := h₂ B
  refine ⟨max N₁ N₂, fun n hn q hq => ?_⟩
  rw [HahnSeries.coeff_add, hN₁ n (le_trans (le_max_left _ _) hn) q hq,
    hN₂ n (le_trans (le_max_right _ _) hn) q hq, add_zero]

theorem tendstoOrder_mul_right {s : ℕ → HSeries 2} (h : TendstoOrder s) (c : HSeries 2) :
    TendstoOrder (fun n => s n * c) := fun B => by
  by_cases hc0 : c = 0
  · refine ⟨0, fun n _ q _ => by simp [hc0]⟩
  · obtain ⟨N, hN⟩ := h (B - c.order)
    refine ⟨N, fun n hn q hq => ?_⟩
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero; intro t ht
    rw [Finset.mem_antidiagonal] at ht
    have ht2 : c.order ≤ t.2 := HahnSeries.order_le_of_coeff_ne_zero (mem_supp.mp ht.2.1)
    rw [hN n hn t.1 (by linarith [ht.2.2]), zero_mul]

theorem hahnNatSum_add {s₁ s₂ : ℕ → HSeries 2} (h₁ : TendstoOrder s₁) (h₂ : TendstoOrder s₂) :
    hahnNatSum (fun n => s₁ n + s₂ n) (tendstoOrder_add h₁ h₂) =
      hahnNatSum s₁ h₁ + hahnNatSum s₂ h₂ := by
  ext q
  obtain ⟨N₁, hN₁⟩ := h₁ (q + 1); obtain ⟨N₂, hN₂⟩ := h₂ (q + 1)
  let N := max N₁ N₂
  rw [HahnSeries.coeff_add,
    hahnNatSum_coeff _ _ q N (fun n hn => by
      rw [HahnSeries.coeff_add, hN₁ n (le_trans (le_max_left _ _) hn) q (by linarith),
        hN₂ n (le_trans (le_max_right _ _) hn) q (by linarith), add_zero]),
    hahnNatSum_coeff s₁ h₁ q N (fun n hn => hN₁ n (le_trans (le_max_left _ _) hn) q (by linarith)),
    hahnNatSum_coeff s₂ h₂ q N (fun n hn => hN₂ n (le_trans (le_max_right _ _) hn) q (by linarith)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro n _; rw [HahnSeries.coeff_add]

theorem hahnNatSum_mul_right {s : ℕ → HSeries 2} (h : TendstoOrder s) (c : HSeries 2) :
    hahnNatSum (fun n => s n * c) (tendstoOrder_mul_right h c) = hahnNatSum s h * c := by
  by_cases hc0 : c = 0
  · subst hc0; ext q
    rw [mul_zero, HahnSeries.coeff_zero, hahnNatSum_coeff _ _ q 0 (fun n _ => by simp)]
    simp
  · ext q
    obtain ⟨N, hN⟩ := h (q + 1 - c.order)
    have hmul_zero : ∀ n ≥ N, (s n * c).coeff q = 0 := fun n hn => by
      rw [HahnSeries.coeff_mul]; apply Finset.sum_eq_zero; intro t ht
      rw [Finset.mem_antidiagonal] at ht
      have ht2 : c.order ≤ t.2 := HahnSeries.order_le_of_coeff_ne_zero (mem_supp.mp ht.2.1)
      rw [hN n hn t.1 (by linarith [ht.2.2]), zero_mul]
    rw [hahnNatSum_coeff _ _ q N hmul_zero]
    -- Compare `(hahnNatSum s h * c).coeff q` with `((∑ n < N, s n) * c).coeff q`!
    let S_N : HSeries 2 := ∑ n ∈ Finset.range N, s n
    have hagree : ∀ r ≤ q - c.order, (hahnNatSum s h).coeff r = S_N.coeff r := fun r hr => by
      rw [hahnNatSum_coeff s h r N (fun n hn => hN n hn r (by linarith)),
        HahnSeries.coeff_sum]
    have hdiff_zero : ((hahnNatSum s h + S_N) * c).coeff q = 0 := by
      rw [HahnSeries.coeff_mul]; apply Finset.sum_eq_zero; intro t ht
      rw [Finset.mem_antidiagonal] at ht
      have ht2 : c.order ≤ t.2 := HahnSeries.order_le_of_coeff_ne_zero (mem_supp.mp ht.2.1)
      rw [HahnSeries.coeff_add, hagree t.1 (by linarith [ht.2.2]), zmod2_add_self', zero_mul]
    rw [add_mul, HahnSeries.coeff_add] at hdiff_zero
    have heq : (hahnNatSum s h * c).coeff q = (S_N * c).coeff q := by
      have := congrArg (· + (S_N * c).coeff q) hdiff_zero
      rw [zero_add, add_assoc, zmod2_add_self', add_zero] at this
      exact this
    rw [heq]; dsimp only [S_N]; rw [Finset.sum_mul, HahnSeries.coeff_sum]

/-- A subfield `K ≤ HSeries 2` is *complete* if it is closed under `hahnNatSum`. -/
def IsCompleteSubfield (K : Subfield (HSeries 2)) : Prop :=
  ∀ (seq : ℕ → HSeries 2) (h : TendstoOrder seq), (∀ n, seq n ∈ K) → hahnNatSum seq h ∈ K

/-- Every complete subfield `K ≤ HSeries 2` is automatically Artin–Schreier Henselian:
$\mathfrak{m}_K \subseteq \wp(K)$! -/
theorem isCompleteSubfield_AS_henselian {K : Subfield (HSeries 2)} (hK : IsCompleteSubfield K)
    {r : HSeries 2} (hrK : r ∈ K) (hr_pos : ∀ q ≤ (0 : ℚ), r.coeff q = 0) :
    ∃ v ∈ K, v ^ 2 + v = r := by
  by_cases hr0 : r = 0
  · subst hr0; exact ⟨0, K.zero_mem, by simp⟩
  · have hord_pos : 0 < r.order := by
      by_contra hle
      exact (HahnSeries.coeff_order_eq_zero.not.mpr hr0) (hr_pos r.order (not_lt.mp hle))
    have htend : TendstoOrder (fun n => r ^ (2 ^ n)) := by
      intro B
      obtain ⟨N, hN⟩ := exists_nat_gt (B / r.order)
      refine ⟨N, fun n hn q hq => ?_⟩
      have hpow_ge : ∀ m : ℕ, HasOrderGe ((2 : ℚ) ^ m * r.order) (r ^ (2 ^ m)) := by
        intro m; induction m with
        | zero =>
          intro x hx; simp only [pow_zero, one_mul, pow_one] at hx ⊢
          exact HahnSeries.coeff_eq_zero_of_lt_order hx
        | succ m ih =>
          intro x hx
          rw [pow_succ, pow_mul, hSeries2_coeff_sq]
          exact ih (x / 2) (by rw [pow_succ] at hx; linarith)
      have h2n : (n : ℚ) ≤ (2 : ℚ) ^ n := by
        have : n < 2 ^ n := Nat.lt_two_pow_self
        exact_mod_cast this.le
      have hBn : B < (2 : ℚ) ^ n * r.order := by
        have h1 : B / r.order < (n : ℚ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
        have h2 : B < (n : ℚ) * r.order := (div_lt_iff₀ hord_pos).mp h1
        nlinarith
      exact hpow_ge n q (lt_trans hq hBn)
    let v : HSeries 2 := hahnNatSum (fun n => r ^ (2 ^ n)) htend
    refine ⟨v, hK _ htend (fun n => K.pow_mem hrK _), ?_⟩
    ext q
    obtain ⟨N, hN⟩ := htend (max q (q / 2) + 1)
    rw [HahnSeries.coeff_add, hSeries2_coeff_sq,
      hahnNatSum_coeff _ htend (q / 2) N (fun n hn => hN n hn (q / 2) (by linarith [le_max_right q (q / 2)])),
      hahnNatSum_coeff _ htend q (N + 1) (fun n hn => hN n (by omega) q (by linarith [le_max_left q (q / 2)]))]
    have hshift : ∑ n ∈ Finset.range (N + 1), (r ^ (2 ^ n)).coeff q =
        r.coeff q + ∑ n ∈ Finset.range N, (r ^ (2 ^ n)).coeff (q / 2) := by
      rw [Finset.sum_range_succ', pow_zero, pow_one, add_comm]
      congr 1; apply Finset.sum_congr rfl; intro n _
      rw [pow_succ, pow_mul, hSeries2_coeff_sq]
    rw [hshift, ← add_assoc, add_comm (∑ n ∈ Finset.range N, (r ^ (2 ^ n)).coeff (q / 2)) (r.coeff q),
      add_assoc, zmod2_add_self', add_zero]

/-- **12-Line Finite-Dimensional Completeness Induction:**
If `K ≤ HSeries 2` is complete and `e : Fin d → HSeries 2` are `K`-linearly independent, then
the `K`-span of `e` is closed under `hahnNatSum`! -/
private theorem complete_span_fin {K : Subfield (HSeries 2)} (hK : IsCompleteSubfield K) :
    ∀ {d : ℕ} (e : Fin d → HSeries 2),
      (∀ c : Fin d → HSeries 2, (∀ i, c i ∈ K) → (∑ i, c i * e i) = 0 → ∀ i, c i = 0) →
      ∀ (seq : ℕ → HSeries 2) (h : TendstoOrder seq),
        (∀ n, ∃ c : Fin d → HSeries 2, (∀ i, c i ∈ K) ∧ seq n = ∑ i, c i * e i) →
        ∃ c : Fin d → HSeries 2, (∀ i, c i ∈ K) ∧ hahnNatSum seq h = ∑ i, c i * e i := by
  intro d; induction d with
  | zero =>
    intro e _ seq h hseq
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    ext q; rw [HahnSeries.coeff_zero, hahnNatSum_coeff seq h q 0]
    · simp
    · intro n _; obtain ⟨_, _, hn⟩ := hseq n; rw [hn]; simp
  | succ d ih =>
    intro e hlin seq h hseq
    let e_init : Fin d → HSeries 2 := fun i => e i.castSucc
    let e_last : HSeries 2 := e (Fin.last d)
    have hlin_init : ∀ c : Fin d → HSeries 2, (∀ i, c i ∈ K) → (∑ i, c i * e_init i) = 0 → ∀ i, c i = 0 := by
      intro c hc hsum i
      have hsum' : (∑ j : Fin (d + 1), Fin.snoc (α := fun _ => HSeries 2) c 0 j * e j) = 0 := by
        rw [Fin.sum_univ_castSucc]; simp [e_init, hsum]
      have h0 := hlin (Fin.snoc (α := fun _ => HSeries 2) c 0)
        (fun j => Fin.lastCases (by simp) (fun j' => by simpa using hc j') j) hsum' i.castSucc
      simpa using h0
    let V0 : Set (HSeries 2) := {x | ∃ c : Fin d → HSeries 2, (∀ i, c i ∈ K) ∧ x = ∑ i, c i * e_init i}
    have he_not_V0 : e_last ∉ V0 := by
      rintro ⟨c, hc, heq⟩
      have hsum : (∑ j : Fin (d + 1), Fin.snoc (α := fun _ => HSeries 2) c 1 j * e j) = 0 := by
        rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul]
        change (∑ i, c i * e_init i) + e_last = 0
        rw [← heq, hSeries2_add_self]
      have h1 := hlin (Fin.snoc (α := fun _ => HSeries 2) c 1)
        (fun j => Fin.lastCases (by simp) (fun j' => by simpa using hc j') j) hsum (Fin.last d)
      simp only [Fin.snoc_last] at h1
      exact one_ne_zero h1
    -- Step 1: Uniform distance bound `∃ M, ∀ x ∈ V0, ¬ HasOrderGe M (e_last + x)`!
    have hbound : ∃ M : ℚ, ∀ x ∈ V0, ¬ HasOrderGe M (e_last + x) := by
      by_contra hnot
      push Not at hnot
      choose x hxV hxOrd using fun n : ℕ => hnot (n : ℚ)
      let dseq : ℕ → HSeries 2 := fun n => match n with
        | 0 => x 0
        | k + 1 => x (k + 1) + x k
      have hdV : ∀ n, dseq n ∈ V0 := fun n => by
        cases n with
        | zero => exact hxV 0
        | succ k =>
          rcases hxV (k + 1) with ⟨c1, hc1, h1⟩
          rcases hxV k with ⟨c2, hc2, h2⟩
          refine ⟨fun i => c1 i + c2 i, fun i => K.add_mem (hc1 i) (hc2 i), ?_⟩
          dsimp only [dseq]; rw [h1, h2, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
      have hdtend : TendstoOrder dseq := by
        intro B
        obtain ⟨N, hN⟩ := exists_nat_gt B
        refine ⟨N + 1, fun n hn q hq => ?_⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hrew : dseq (k + 1) = (e_last + x (k + 1)) + (e_last + x k) := by
          dsimp only [dseq]; linear_combination -hSeries2_add_self e_last
        have hkN : (N : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : N ≤ k)
        have hqk1 : q < ((k + 1 : ℕ) : ℚ) := by push_cast; linarith
        rw [hrew, HahnSeries.coeff_add, hxOrd (k + 1) q hqk1, hxOrd k q (by linarith), add_zero]
      obtain ⟨c_lim, hc_lim, hlim_eq⟩ := ih e_init hlin_init dseq hdtend hdV
      have he_eq : e_last = hahnNatSum dseq hdtend := by
        ext q
        obtain ⟨N, hN⟩ := exists_nat_gt q
        have hN_zero : ∀ n : ℕ, N + 1 ≤ n → (dseq n).coeff q = 0 := fun n hn => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          have hrew : dseq (k + 1) = (e_last + x (k + 1)) + (e_last + x k) := by
            dsimp only [dseq]; linear_combination -hSeries2_add_self e_last
          have hkN : (N : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : N ≤ k)
          have hqk1 : q < ((k + 1 : ℕ) : ℚ) := by push_cast; linarith
          rw [hrew, HahnSeries.coeff_add, hxOrd (k + 1) q hqk1, hxOrd k q (by linarith), add_zero]
        rw [hahnNatSum_coeff dseq hdtend q (N + 1) hN_zero]
        have htele : ∀ m : ℕ, (∑ n ∈ Finset.range (m + 1), (dseq n).coeff q) = (x m).coeff q := by
          intro m; induction m with
          | zero => simp [dseq]
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm]
            dsimp only [dseq]; rw [HahnSeries.coeff_add, add_comm ((x (m + 1)).coeff q),
              ← add_assoc, zmod2_add_self', zero_add]
        rw [htele N]
        have h0 := hxOrd N q hN
        rw [HahnSeries.coeff_add] at h0
        have := congrArg (· + (x N).coeff q) h0
        rw [zero_add, add_assoc, zmod2_add_self', add_zero] at this
        exact this
      exact he_not_V0 ⟨c_lim, hc_lim, he_eq.trans hlim_eq⟩
    obtain ⟨M, hM⟩ := hbound
    -- Step 2: Decompose `seq n = ∑ c_init n i * e_init i + c_last n * e_last`, show `TendstoOrder c_last`!
    choose cn hcnK hcn_eq using hseq
    let c_last : ℕ → HSeries 2 := fun n => cn n (Fin.last d)
    have hclast_tend : TendstoOrder c_last := by
      intro B
      obtain ⟨N, hN⟩ := h (B + M)
      refine ⟨N, fun n hn => ?_⟩
      by_cases h0 : c_last n = 0
      · intro q _; simp [h0]
      · intro q hq
        by_contra hqne
        have hq0_lt : (c_last n).order < B := lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero hqne) hq
        let x : HSeries 2 := ∑ i : Fin d, ((c_last n)⁻¹ * cn n i.castSucc) * e_init i
        have hxV : x ∈ V0 := ⟨fun i => (c_last n)⁻¹ * cn n i.castSucc,
          fun i => K.mul_mem (K.inv_mem (hcnK n (Fin.last d))) (hcnK n i.castSucc), rfl⟩
        have hnotM : ¬ HasOrderGe M (e_last + x) := hM x hxV
        unfold HasOrderGe at hnotM; push Not at hnotM
        obtain ⟨q₁, hq₁M, hq₁ne⟩ := hnotM
        have hex_ne : e_last + x ≠ 0 := fun h0' => hq₁ne (by rw [h0', HahnSeries.coeff_zero])
        have hq1_lt : (e_last + x).order < M := lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero hq₁ne) hq₁M
        have hseq_fac : seq n = c_last n * (e_last + x) := by
          rw [hcn_eq n, Fin.sum_univ_castSucc]
          dsimp only [x, e_init, e_last, c_last]
          rw [mul_add, Finset.mul_sum, add_comm]
          congr 1; apply Finset.sum_congr rfl; intro i _
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
        have hlead1 : (c_last n).leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr h0
        have hlead2 : (e_last + x).leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hex_ne
        have hprod_ne : (seq n).coeff ((c_last n).order + (e_last + x).order) ≠ 0 := by
          rw [hseq_fac, HahnSeries.coeff_mul_order_add_order]
          exact mul_ne_zero hlead1 hlead2
        exact hprod_ne (hN n hn _ (by linarith))
    -- Step 3: Now `seq_init n := seq n + c_last n * e_last ∈ V0` has `TendstoOrder`, apply IH!
    let seq_init : ℕ → HSeries 2 := fun n => seq n + c_last n * e_last
    have hinit_tend : TendstoOrder seq_init :=
      tendstoOrder_add h (tendstoOrder_mul_right hclast_tend e_last)
    have hinit_V0 : ∀ n, seq_init n ∈ V0 := fun n => by
      refine ⟨fun i => cn n i.castSucc, fun i => hcnK n i.castSucc, ?_⟩
      dsimp only [seq_init, c_last, e_last, e_init]
      rw [hcn_eq n, Fin.sum_univ_castSucc, add_assoc, hSeries2_add_self, add_zero]
    obtain ⟨c_init_lim, hc_init_K, hinit_lim_eq⟩ := ih e_init hlin_init seq_init hinit_tend hinit_V0
    let s_last : HSeries 2 := hahnNatSum c_last hclast_tend
    have hslast_K : s_last ∈ K := hK c_last hclast_tend (fun n => hcnK n (Fin.last d))
    refine ⟨Fin.snoc c_init_lim s_last,
      fun j => Fin.lastCases (by simpa using hslast_K) (fun j' => by simpa using hc_init_K j') j, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    change hahnNatSum seq h = (∑ i, c_init_lim i * e_init i) + s_last * e_last
    rw [← hinit_lim_eq]
    have hsum_eq : hahnNatSum seq_init hinit_tend = hahnNatSum seq h + s_last * e_last := by
      dsimp only [seq_init, s_last]
      rw [hahnNatSum_add h (tendstoOrder_mul_right hclast_tend e_last),
        hahnNatSum_mul_right hclast_tend e_last]
    rw [hsum_eq, add_assoc, hSeries2_add_self, add_zero]

/-- Completeness is preserved under degree-4 Moore root adjunction! -/
theorem isCompleteSubfield_moore4Adj {E : Subfield (HSeries 2)} (hE : IsCompleteSubfield E)
    {a w : HSeries 2} (ha : a ∈ E) (hw : w ^ 4 + w ^ 2 + w = a) :
    IsCompleteSubfield (Subfield.closure (insert w (E : Set (HSeries 2)))) := by
  rw [← moore4AdjSubfield_eq_closure E ha hw]
  by_cases hwE : w ∈ E
  · intro seq h hseq
    have hseqE : ∀ n, seq n ∈ E := fun n => by
      rcases hseq n with ⟨c₀, c₁, c₂, c₃, hc0, hc1, hc2, hc3, heq⟩
      rw [heq]; exact E.add_mem (E.add_mem (E.add_mem hc0 (E.mul_mem hc1 hwE))
        (E.mul_mem hc2 (E.pow_mem hwE 2))) (E.mul_mem hc3 (E.pow_mem hwE 3))
    exact ⟨hahnNatSum seq h, 0, 0, 0, hE seq h hseqE, E.zero_mem, E.zero_mem, E.zero_mem, by ring⟩
  · let e : Fin 4 → HSeries 2 := ![1, w, w ^ 2, w ^ 3]
    have hlin : ∀ c : Fin 4 → HSeries 2, (∀ i, c i ∈ E) → (∑ i, c i * e i) = 0 → ∀ i, c i = 0 := by
      intro c hc hsum
      have hsum4 : c 0 + c 1 * w + c 2 * w ^ 2 + c 3 * w ^ 3 = 0 := by
        rw [Fin.sum_univ_four] at hsum; simpa [e] using hsum
      let D : Polynomial E := Polynomial.C ⟨c 0, hc 0⟩ + Polynomial.C ⟨c 1, hc 1⟩ * Polynomial.X +
        Polynomial.C ⟨c 2, hc 2⟩ * Polynomial.X ^ 2 + Polynomial.C ⟨c 3, hc 3⟩ * Polynomial.X ^ 3
      have hD0 : D = 0 := by
        by_contra hne
        have hDdeg : D.natDegree ≤ 3 := by
          dsimp only [D]
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
            · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
              exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
            · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
          · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        exact moore4_poly_no_low_deg_root E ha hw hwE D hne hDdeg (by dsimp only [D]; simpa using hsum4)
      intro i; fin_cases i
      · have := congrArg (fun Q : Polynomial E => (Q.coeff 0).1) hD0
        dsimp only [D] at this; simpa [Polynomial.coeff_X_pow] using this
      · have := congrArg (fun Q : Polynomial E => (Q.coeff 1).1) hD0
        dsimp only [D] at this; simpa [Polynomial.coeff_X_pow] using this
      · have := congrArg (fun Q : Polynomial E => (Q.coeff 2).1) hD0
        dsimp only [D] at this; simpa [Polynomial.coeff_X_pow] using this
      · have := congrArg (fun Q : Polynomial E => (Q.coeff 3).1) hD0
        dsimp only [D] at this; simpa [Polynomial.coeff_X_pow] using this
    intro seq h hseq
    have hseq' : ∀ n, ∃ c : Fin 4 → HSeries 2, (∀ i, c i ∈ E) ∧ seq n = ∑ i, c i * e i := fun n => by
      rcases hseq n with ⟨c₀, c₁, c₂, c₃, hc0, hc1, hc2, hc3, heq⟩
      refine ⟨![c₀, c₁, c₂, c₃], fun i => by fin_cases i <;> assumption, ?_⟩
      rw [Fin.sum_univ_four]; simpa [e] using heq
    obtain ⟨c, hc, hsum⟩ := complete_span_fin hE e hlin seq h hseq'
    refine ⟨c 0, c 1, c 2, c 3, hc 0, hc 1, hc 2, hc 3, ?_⟩
    rw [hsum, Fin.sum_univ_four]; simp [e]

private def InKN (N : ℕ) (f : HSeries 2) : Prop :=
  ∀ q ∈ f.support, ∃ m : ℤ, q = (m : ℚ) / (2 : ℚ) ^ N

private theorem inKN_zero (N : ℕ) : InKN N 0 := fun _ h => by simp at h

private theorem inKN_one (N : ℕ) : InKN N 1 := fun q h => by
  rw [mem_supp] at h
  change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff q ≠ 0 at h
  rw [HahnSeries.coeff_single] at h; split_ifs at h with h0
  · exact ⟨0, by simp [h0]⟩
  · exact (h rfl).elim

private theorem inKN_add {N : ℕ} {x y : HSeries 2} (hx : InKN N x) (hy : InKN N y) :
    InKN N (x + y) := fun q hq => by
  rw [mem_supp, HahnSeries.coeff_add] at hq
  by_cases h1 : x.coeff q = 0
  · rw [h1, zero_add] at hq; exact hy q (mem_supp.mpr hq)
  · exact hx q (mem_supp.mpr h1)

private theorem inKN_mul {N : ℕ} {x y : HSeries 2} (hx : InKN N x) (hy : InKN N y) :
    InKN N (x * y) := fun q hq => by
  rw [mem_supp, HahnSeries.coeff_mul] at hq
  obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  rw [Finset.mem_antidiagonal] at ht
  obtain ⟨m₁, hm₁⟩ := hx t.1 ht.1
  obtain ⟨m₂, hm₂⟩ := hy t.2 ht.2.1
  exact ⟨m₁ + m₂, by rw [← ht.2.2, hm₁, hm₂, ← add_div, Int.cast_add]⟩

private theorem inKN_pow {N : ℕ} {x : HSeries 2} (hx : InKN N x) (k : ℕ) : InKN N (x ^ k) := by
  induction k with
  | zero => simpa using inKN_one N
  | succ k ih => rw [pow_succ]; exact inKN_mul ih hx

private theorem inKN_hahnNatSum {N : ℕ} {seq : ℕ → HSeries 2} (h : TendstoOrder seq)
    (hseq : ∀ n, InKN N (seq n)) : InKN N (hahnNatSum seq h) := fun q hq => by
  obtain ⟨M, hM⟩ := h (q + 1)
  rw [mem_supp, hahnNatSum_coeff seq h q M (fun n hn => hM n hn q (by linarith))] at hq
  obtain ⟨n, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  exact hseq n q (mem_supp.mpr hne)

private theorem inKN_inv {N : ℕ} {f : HSeries 2} (hf : InKN N f) : InKN N f⁻¹ := by
  by_cases hf0 : f = 0
  · subst hf0; simpa using inKN_zero N
  · let q₀ := f.order
    have hq₀_supp : q₀ ∈ f.support := mem_supp.mpr (HahnSeries.coeff_order_eq_zero.not.mpr hf0)
    obtain ⟨m₀, hm₀⟩ := hf q₀ hq₀_supp
    have htneg : InKN N (tQ 2 (-q₀)) := fun q hq => by
      rw [mem_supp, tQ, HahnSeries.coeff_single] at hq
      split_ifs at hq with heq
      · exact ⟨-m₀, by rw [heq, hm₀, Int.cast_neg, neg_div]⟩
      · exact (hq rfl).elim
    let u : HSeries 2 := tQ 2 (-q₀) * f
    have hu_car : InKN N u := inKN_mul htneg hf
    have hu0 : u.coeff 0 = 1 := by
      dsimp only [u]; rw [tQ, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, zero_add]
      exact zmod2_ne_zero_eq_one _ (mem_supp.mp hq₀_supp)
    have hu_ge : ∀ q < (0 : ℚ), u.coeff q = 0 := fun q hq => by
      dsimp only [u]; rw [tQ, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by linarith)
    let m : HSeries 2 := 1 + u
    have hm_car : InKN N m := inKN_add (inKN_one N) hu_car
    have hm_pos : ∀ q < (1 : ℚ) / (2 : ℚ) ^ N, m.coeff q = 0 := fun q hq => by
      by_contra hne
      obtain ⟨k, hk⟩ := hm_car q (mem_supp.mpr hne)
      have hq_pos : 0 < q := by
        by_contra hle
        rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | rfl
        · dsimp only [m] at hne
          rw [HahnSeries.coeff_add, hu_ge q hlt, add_zero] at hne
          change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff q ≠ 0 at hne
          rw [HahnSeries.coeff_single, ite_eq_right hlt.ne] at hne; exact hne rfl
        · dsimp only [m] at hne; rw [HahnSeries.coeff_add, hu0] at hne
          have h10 : (1 : HSeries 2).coeff 0 = 1 := by
            change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff 0 = 1; simp
          rw [h10, zmod2_add_self'] at hne; exact hne rfl
      have hk_pos : (0 : ℤ) < k := by
        have : (0 : ℚ) < (k : ℚ) := by
          have hm := mul_pos hq_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ N)
          rwa [hk, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ N ≠ 0)] at hm
        exact_mod_cast this
      have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
      have hq_ge : (1 : ℚ) / (2 : ℚ) ^ N ≤ q := by
        rw [hk]; exact div_le_div_of_nonneg_right hk1 (by positivity)
      linarith
    have hmpow : ∀ n : ℕ, HasOrderGe ((n : ℚ) / (2 : ℚ) ^ N) (m ^ n) := by
      intro n; induction n with
      | zero =>
        intro q hq; simp only [Nat.cast_zero, zero_div] at hq
        rw [pow_zero]; change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff q = 0
        rw [HahnSeries.coeff_single, ite_eq_right hq.ne]
      | succ n ih =>
        intro q hq; rw [pow_succ, HahnSeries.coeff_mul]
        apply Finset.sum_eq_zero; intro t ht
        rw [Finset.mem_antidiagonal] at ht
        by_cases ht2 : t.2 < (1 : ℚ) / (2 : ℚ) ^ N
        · rw [hm_pos t.2 ht2, mul_zero]
        · have hle : (1 : ℚ) / (2 : ℚ) ^ N ≤ t.2 := not_lt.mp ht2
          have ht1 : t.1 < (n : ℚ) / (2 : ℚ) ^ N := by
            have hadd_div : ((n + 1 : ℕ) : ℚ) / (2 : ℚ) ^ N = (n : ℚ) / (2 : ℚ) ^ N + 1 / (2 : ℚ) ^ N := by
              push_cast; ring
            linarith [ht.2.2]
          rw [ih t.1 ht1, zero_mul]
    have htend : TendstoOrder (fun n => m ^ n) := fun B => by
      obtain ⟨K, hK⟩ := exists_nat_gt (B * (2 : ℚ) ^ N)
      refine ⟨K, fun n hn q hq => hmpow n q (lt_of_lt_of_le hq ?_)⟩
      have hKn : B * (2 : ℚ) ^ N ≤ (n : ℚ) := le_trans hK.le (by exact_mod_cast hn)
      exact (le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ N)).mpr hKn
    let uinv : HSeries 2 := hahnNatSum (fun n => m ^ n) htend
    have huinv_car : InKN N uinv := inKN_hahnNatSum htend (fun n => inKN_pow hm_car n)
    have htend1 : TendstoOrder (fun n => m ^ (n + 1)) := fun B => by
      obtain ⟨K, hK⟩ := htend B; exact ⟨K, fun n hn => hK (n + 1) (by omega)⟩
    have humul : u * uinv = 1 := by
      have hu_eq : u = 1 + m := by dsimp only [m]; rw [← add_assoc, hSeries2_add_self, zero_add]
      rw [hu_eq, add_mul, one_mul]
      have hmul_m : m * uinv = hahnNatSum (fun n => m ^ (n + 1)) htend1 := by
        dsimp only [uinv]; rw [mul_comm, ← hahnNatSum_mul_right htend m]
        ext q; obtain ⟨M, hM⟩ := htend (q + 1)
        rw [hahnNatSum_coeff _ _ q M (fun n hn => by rw [← pow_succ]; exact hM (n + 1) (by omega) q (by linarith)),
            hahnNatSum_coeff _ _ q M (fun n hn => hM (n + 1) (by omega) q (by linarith))]
        apply Finset.sum_congr rfl; intro n _; dsimp only; rw [pow_succ]
      ext q
      obtain ⟨M, hM⟩ := htend (q + 1)
      rw [HahnSeries.coeff_add, hmul_m,
        hahnNatSum_coeff _ htend q (M + 1) (fun n hn => hM n (by omega) q (by linarith)),
        hahnNatSum_coeff _ htend1 q M (fun n hn => hM (n + 1) (by omega) q (by linarith)),
        Finset.sum_range_succ', pow_zero]
      exact zmod2_cancel2 _ _
    have hfinv : f⁻¹ = tQ 2 (-q₀) * uinv := by
      have hmul1 : f * (tQ 2 (-q₀) * uinv) = 1 := by
        calc f * (tQ 2 (-q₀) * uinv) = (tQ 2 (-q₀) * f) * uinv := by rw [← mul_assoc, mul_comm f]
          _ = u * uinv := rfl
          _ = 1 := humul
      exact inv_eq_of_mul_eq_one_right hmul1
    rw [hfinv]; exact inKN_mul htneg huinv_car

/-- The complete discrete-valuation subfield $K_N = \mathbb{F}_2((t^{1/2^N})) \le H_2$. -/
def KNSubfield (N : ℕ) : Subfield (HSeries 2) where
  carrier := {f | InKN N f}
  mul_mem' := inKN_mul
  one_mem' := inKN_one N
  add_mem' := inKN_add
  zero_mem' := inKN_zero N
  neg_mem' := fun hx => by rwa [hSeries2_neg_eq]
  inv_mem' := fun _ hx => inKN_inv hx

theorem KNSubfield_complete (N : ℕ) : IsCompleteSubfield (KNSubfield N) :=
  fun _ h hseq => inKN_hahnNatSum h hseq

theorem KNSubfield_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) : KNSubfield N₁ ≤ KNSubfield N₂ := by
  intro f hf q hq
  obtain ⟨m, rfl⟩ := hf q hq
  refine ⟨m * 2 ^ (N₂ - N₁), ?_⟩
  push_cast
  have hpow : (2 : ℚ) ^ N₂ = (2 : ℚ) ^ N₁ * (2 : ℚ) ^ (N₂ - N₁) := by
    rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hpow]; field_simp [(by positivity : (2 : ℚ) ^ N₁ ≠ 0), (by positivity : (2 : ℚ) ^ (N₂ - N₁) ≠ 0)]

/-- In `KNSubfield N = 𝔽_2((t^{1/2^N}))`, `t^{-1}` is NOT an Artin–Schreier image! -/
theorem KNSubfield_no_AS_inv_t (N : ℕ) : ¬ ∃ u ∈ KNSubfield N, u ^ 2 + u = tQ 2 (-1) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  rintro ⟨u, huK, husol⟩
  have hu_ge : ∀ q < (-(1 : ℚ) / 2), u.coeff q = 0 := by
    by_contra hnot; push Not at hnot
    obtain ⟨q, hq, hqne⟩ := hnot
    have hu0 : u ≠ 0 := fun h0 => hqne (by rw [h0, HahnSeries.coeff_zero])
    have hord_lt : u.order < -(1 : ℚ) / 2 := lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero hqne) hq
    have h2ord : 2 * u.order < u.order := by linarith
    have h2ord_lt : 2 * u.order < -1 := by linarith
    have hc := congrArg (fun f : HSeries 2 => f.coeff (2 * u.order)) husol
    rw [HahnSeries.coeff_add, hSeries2_coeff_sq, show 2 * u.order / 2 = u.order by ring,
      HahnSeries.coeff_eq_zero_of_lt_order h2ord, add_zero, tQ, HahnSeries.coeff_single,
      ite_eq_right h2ord_lt.ne] at hc
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hu0) hc
  let z : HSeries 2 := truncOne (tQ 2 (1 / 2) * u)
  have hz_R1 : InR1 2 z := by
    refine ⟨fun q hq => ?_, ?_⟩
    · dsimp only [z] at hq; rw [mem_supp, truncOne_coeff] at hq
      split_ifs at hq with hq1
      · rw [tQ, HahnSeries.coeff_single_mul, one_mul] at hq
        have hge : 0 ≤ q := by
          by_contra hlt; exact hq (hu_ge (q - 1 / 2) (by linarith))
        obtain ⟨m, hm⟩ := huK (q - 1 / 2) (mem_supp.mpr hq)
        have hzp : IsZInvP 2 (q - 1 / 2) := ⟨m, N, hm⟩
        have hzp' := isZInvP_add hzp (⟨1, 1, by simp⟩ : IsZInvP 2 (1 / 2))
        rw [sub_add_cancel] at hzp'
        exact ⟨hge, hzp'⟩
      · exact (hq rfl).elim
    · -- `z.support` is a subset of `Finset.image (fun k : ℕ => k / 2^(N+1)) (Finset.range (2^(N+1)))`!
      let Sfin : Finset ℚ := (Finset.range (2 ^ (N + 1))).image (fun k : ℕ => (k : ℚ) / (2 : ℚ) ^ (N + 1))
      refine (Sfin.finite_toSet).subset fun q hq => ?_
      dsimp only [z] at hq; rw [mem_supp, truncOne_coeff] at hq
      split_ifs at hq with hq1
      · rw [tQ, HahnSeries.coeff_single_mul, one_mul] at hq
        have hge : 0 ≤ q := by by_contra hlt; exact hq (hu_ge (q - 1 / 2) (by linarith))
        obtain ⟨m, hm⟩ := huK (q - 1 / 2) (mem_supp.mpr hq)
        have hq_eq : q = ((2 * m + 2 ^ N : ℤ) : ℚ) / (2 : ℚ) ^ (N + 1) := by
          have : q = (m : ℚ) / (2 : ℚ) ^ N + 1 / 2 := by linarith
          rw [this, pow_succ]; push_cast
          field_simp [(by positivity : (2 : ℚ) ^ N ≠ 0)]
        let k_int : ℤ := 2 * m + 2 ^ N
        have hk0 : (0 : ℤ) ≤ k_int := by
          have : (0 : ℚ) ≤ (k_int : ℚ) := by
            have := mul_nonneg hge (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ (N + 1))
            rwa [hq_eq, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ (N + 1) ≠ 0)] at this
          exact_mod_cast this
        have hklt : k_int.toNat < 2 ^ (N + 1) := by
          have : (k_int : ℚ) < (2 : ℚ) ^ (N + 1) := by
            have := mul_lt_mul_of_pos_right hq1 (by positivity : (0 : ℚ) < (2 : ℚ) ^ (N + 1))
            rwa [hq_eq, one_mul, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ (N + 1) ≠ 0)] at this
          have h1 : (k_int.toNat : ℚ) = (k_int : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hk0
          rw [← h1] at this; exact_mod_cast this
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k_int.toNat, Finset.mem_range.mpr hklt, by
          rw [show ((k_int.toNat : ℕ) : ℚ) = (k_int : ℚ) by exact_mod_cast Int.toNat_of_nonneg hk0]
          exact hq_eq.symm⟩)
      · exact (hq rfl).elim
  have hz_sol : TruncEq (asOp 2 (tQ 2 (1 / 2)) z) 1 := by
    intro q hq
    unfold asOp
    rw [HahnSeries.coeff_sub, hSeries2_coeff_sq, tQ, HahnSeries.coeff_single_mul, one_mul]
    have hq2_lt : q / 2 < 1 := by linarith
    have hz1 : z.coeff (q / 2) = u.coeff (q / 2 - 1 / 2) := by
      dsimp only [z]; rw [truncOne_coeff, ite_eq_left hq2_lt, tQ, HahnSeries.coeff_single_mul, one_mul]
    have hz2 : z.coeff (q - 1 / 2) = u.coeff (q - 1) := by
      dsimp only [z]; rw [truncOne_coeff, ite_eq_left (by linarith : q - 1 / 2 < 1),
        tQ, HahnSeries.coeff_single_mul, one_mul]; congr 1; ring
    rw [hz1, hz2]
    have hc := congrArg (fun f : HSeries 2 => f.coeff (q - 1)) husol
    rw [HahnSeries.coeff_add, hSeries2_coeff_sq, show (q - 1) / 2 = q / 2 - 1 / 2 by ring,
      tQ, HahnSeries.coeff_single] at hc
    rw [zmod2_sub_eq_add', hc,
      show (1 : HSeries 2) = HahnSeries.single (0 : ℚ) (1 : ZMod 2) from rfl,
      HahnSeries.coeff_single]
    have hiff : q - 1 = -1 ↔ q = 0 := by constructor <;> intro h <;> linarith
    by_cases h0 : q = 0
    · rw [ite_eq_left (hiff.mpr h0), ite_eq_left h0]
    · rw [ite_eq_right (mt hiff.mp h0), ite_eq_right h0]
  have hgap := (R1_vs_RHahn_critical_gap 2 (u0 := 1) one_ne_zero).1
  have h12 : (1 : ℚ) - (1 : ℚ) / ((2 : ℕ) : ℚ) = 1 / 2 := by norm_num
  exact hgap ⟨z, hz_R1, by rw [h12]; exact hz_sol⟩

/-- Inductive family of finite complete Moore-4 towers over $K_N = \mathbb{F}_2((t^{1/2^N}))$ inside $H_2$. -/
inductive IsCompleteM4Tower : Subfield (HSeries 2) → Prop
  | base (N : ℕ) : IsCompleteM4Tower (KNSubfield N)
  | step {E : Subfield (HSeries 2)} (hE : IsCompleteM4Tower E) (a : HSeries 2) (ha : a ∈ E) :
      IsCompleteM4Tower (Subfield.closure (insert (moore4SolveHahn a) (E : Set (HSeries 2))))

theorem isCompleteM4Tower_complete {E : Subfield (HSeries 2)} (hE : IsCompleteM4Tower E) :
    IsCompleteSubfield E := by
  induction hE with
  | base N => exact KNSubfield_complete N
  | step _ a ha ih => exact isCompleteSubfield_moore4Adj ih ha (moore4SolveHahn_spec a)

theorem isCompleteM4Tower_no_AS_inv_t {E : Subfield (HSeries 2)} (hE : IsCompleteM4Tower E) :
    ¬ ∃ u ∈ E, u ^ 2 + u = tQ 2 (-1) := by
  have htinv_mem : ∀ {F : Subfield (HSeries 2)}, IsCompleteM4Tower F → tQ 2 (-1) ∈ F := by
    intro F hF; induction hF with
    | base N =>
      intro q hq; rw [mem_supp, tQ, HahnSeries.coeff_single] at hq
      split_ifs at hq with heq
      · refine ⟨-(2 ^ N : ℤ), ?_⟩
        rw [heq]; push_cast
        have hpos : (0 : ℚ) < (2 : ℚ) ^ N := by positivity
        field_simp [hpos.ne']
      · exact (hq rfl).elim
    | step _ a _ ih => exact Subfield.subset_closure (Set.mem_insert_of_mem _ ih)
  induction hE with
  | base N => exact KNSubfield_no_AS_inv_t N
  | step hE' a ha ih =>
    rw [moore4_adjunction_preserves_AS _ ha (moore4SolveHahn_spec a) (htinv_mem hE')]
    exact ih

theorem isCompleteM4Tower_directed {E₁ E₂ : Subfield (HSeries 2)}
    (h₁ : IsCompleteM4Tower E₁) (h₂ : IsCompleteM4Tower E₂) :
    ∃ E₃ : Subfield (HSeries 2), IsCompleteM4Tower E₃ ∧ E₁ ≤ E₃ ∧ E₂ ≤ E₃ := by
  induction h₁ with
  | base N₁ =>
    induction h₂ with
    | base N₂ =>
      exact ⟨KNSubfield (max N₁ N₂), IsCompleteM4Tower.base _,
        KNSubfield_mono (le_max_left _ _), KNSubfield_mono (le_max_right _ _)⟩
    | step h₂' a ha ih₂ =>
      obtain ⟨E₃', h₃', hle1, hle2⟩ := ih₂
      refine ⟨Subfield.closure (insert (moore4SolveHahn a) (E₃' : Set (HSeries 2))),
        IsCompleteM4Tower.step h₃' a (hle2 ha), ?_, ?_⟩
      · exact le_trans hle1 (fun x hx => Subfield.subset_closure (Set.mem_insert_of_mem _ hx))
      · rw [Subfield.closure_le]
        intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hxE
        · exact Subfield.subset_closure (Set.mem_insert _ _)
        · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (hle2 hxE))
  | step h₁' a ha ih₁ =>
    obtain ⟨E₃', h₃', hle1, hle2⟩ := ih₁
    refine ⟨Subfield.closure (insert (moore4SolveHahn a) (E₃' : Set (HSeries 2))),
      IsCompleteM4Tower.step h₃' a (hle1 ha), ?_, ?_⟩
    · rw [Subfield.closure_le]
      intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hxE
      · exact Subfield.subset_closure (Set.mem_insert _ _)
      · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (hle1 hxE))
    · exact le_trans hle2 (fun x hx => Subfield.subset_closure (Set.mem_insert_of_mem _ hx))

/-- **TARGET 1C — PART 3C (Explicit Intermediate Field $M_{M4} \le H_2$):**
The directed union of all finite complete degree-4 Moore towers over $L = \mathbb{F}_2((t))^{\mathrm{perf}}$
inside $H_2 = \mathbb{F}_2((t^{\mathbb{Q}}))$. -/
def M4Subfield : Subfield (HSeries 2) where
  carrier := {x | ∃ E : Subfield (HSeries 2), IsCompleteM4Tower E ∧ x ∈ E}
  zero_mem' := ⟨KNSubfield 0, IsCompleteM4Tower.base 0, (KNSubfield 0).zero_mem⟩
  one_mem' := ⟨KNSubfield 0, IsCompleteM4Tower.base 0, (KNSubfield 0).one_mem⟩
  neg_mem' := fun {_} ⟨E, hE, hx⟩ => ⟨E, hE, E.neg_mem hx⟩
  inv_mem' := fun {_} ⟨E, hE, hx⟩ => ⟨E, hE, E.inv_mem hx⟩
  add_mem' := fun {_ _} ⟨E₁, h₁, hx⟩ ⟨E₂, h₂, hy⟩ => by
    obtain ⟨E₃, h₃, hle1, hle2⟩ := isCompleteM4Tower_directed h₁ h₂
    exact ⟨E₃, h₃, E₃.add_mem (hle1 hx) (hle2 hy)⟩
  mul_mem' := fun {_ _} ⟨E₁, h₁, hx⟩ ⟨E₂, h₂, hy⟩ => by
    obtain ⟨E₃, h₃, hle1, hle2⟩ := isCompleteM4Tower_directed h₁ h₂
    exact ⟨E₃, h₃, E₃.mul_mem (hle1 hx) (hle2 hy)⟩

/-- Every element of `M4Subfield` has its degree-4 Moore root inside `M4Subfield`! -/
theorem M4Subfield_moore4_closed {a : HSeries 2} (ha : a ∈ M4Subfield) :
    moore4SolveHahn a ∈ M4Subfield := by
  obtain ⟨E, hE, haE⟩ := ha
  exact ⟨Subfield.closure (insert (moore4SolveHahn a) (E : Set (HSeries 2))),
    IsCompleteM4Tower.step hE a haE, Subfield.subset_closure (Set.mem_insert _ _)⟩

/-- `M4Subfield` is AS-Henselian ($\mathfrak{m}_{M_{M4}} \subseteq \wp(M_{M4})$)! -/
theorem M4Subfield_AS_henselian {r : HSeries 2} (hr : r ∈ M4Subfield)
    (hr_pos : ∀ q ≤ (0 : ℚ), r.coeff q = 0) :
    ∃ v ∈ M4Subfield, v ^ 2 + v = r := by
  obtain ⟨E, hE, hrE⟩ := hr
  obtain ⟨v, hvE, hvsol⟩ := isCompleteSubfield_AS_henselian (isCompleteM4Tower_complete hE) hrE hr_pos
  exact ⟨v, ⟨E, hE, hvE⟩, hvsol⟩

/-- `t^{-1}` remains UNSPLIT for Artin–Schreier in `M4Subfield`! -/
theorem M4Subfield_no_AS_inv_t : ¬ ∃ u ∈ M4Subfield, u ^ 2 + u = tQ 2 (-1) := by
  rintro ⟨u, ⟨E, hE, huE⟩, husol⟩
  exact isCompleteM4Tower_no_AS_inv_t hE ⟨u, huE, husol⟩

/-- Valuation ring $\mathcal{O}_{M_{M4}} = \{f \in M_{M4} : \forall q < 0,\, f_q = 0\}$. -/
def M4Ring : Subring (HSeries 2) where
  carrier := {f | f ∈ M4Subfield ∧ ∀ q < (0 : ℚ), f.coeff q = 0}
  zero_mem' := ⟨M4Subfield.zero_mem, fun _ _ => by simp⟩
  one_mem' := ⟨M4Subfield.one_mem, fun q hq => by
    change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff q = 0
    rw [HahnSeries.coeff_single, ite_eq_right hq.ne]⟩
  add_mem' := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ =>
    ⟨M4Subfield.add_mem hx1 hy1, fun q hq => by rw [HahnSeries.coeff_add, hx2 q hq, hy2 q hq, add_zero]⟩
  neg_mem' := fun ⟨hx1, hx2⟩ => ⟨M4Subfield.neg_mem hx1, fun q hq => by rw [hSeries2_neg_eq]; exact hx2 q hq⟩
  mul_mem' := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ =>
    ⟨M4Subfield.mul_mem hx1 hy1, fun q hq => by
      rw [HahnSeries.coeff_mul]; apply Finset.sum_eq_zero; intro t ht
      rw [Finset.mem_antidiagonal] at ht
      by_cases ht1 : t.1 < 0
      · rw [hx2 t.1 ht1, zero_mul]
      · rw [hy2 t.2 (by linarith [ht.2.2]), mul_zero]⟩

/-- Truncation ideal $t \mathcal{O}_{M_{M4}}$ inside `M4Ring`. -/
def M4TruncIdeal : Ideal M4Ring where
  carrier := {f | ∀ q < (1 : ℚ), f.1.coeff q = 0}
  zero_mem' := fun _ _ => by change (0 : HSeries 2).coeff _ = 0; simp
  add_mem' := fun {a b} ha hb q hq => by
    change (a.1 + b.1).coeff q = 0
    rw [HahnSeries.coeff_add, ha q hq, hb q hq, add_zero]
  smul_mem' := fun c x hx q hq => by
    change (c.1 * x.1).coeff q = 0
    rw [HahnSeries.coeff_mul]; apply Finset.sum_eq_zero; intro t ht
    rw [Finset.mem_antidiagonal] at ht
    have ht1_nn : 0 ≤ t.1 := by
      by_contra hlt; exact (mem_supp.mp ht.1) (c.2.2 t.1 (not_le.mp hlt))
    rw [hx t.2 (by linarith [ht.2.2]), mul_zero]

/-- **TARGET 1C — PART 3C (Genuine Residue Ring $R(M_{M4}) = \mathcal{O}_{M_{M4}} / t \mathcal{O}_{M_{M4}}$):** -/
abbrev RM4Quot := M4Ring ⧸ M4TruncIdeal

/-- Parameter-free $\exists\forall$ Artin–Schreier sentence $\Theta'_{\mathrm{AS}}$ over any commutative ring `R`. -/
def ThetaAS (p : ℕ) (R : Type*) [CommRing R] : Prop :=
  ∃ α : R, α ^ p = 0 ∧ ∀ z : R, z ^ p - α ^ (p - 1) * z ≠ 1

/-- Parameter-free $\exists\forall$ degree-4 Moore sentence $\Theta_{\mathrm{Moore}_4}$ over any commutative ring `R`. -/
def ThetaMoore4 (R : Type*) [CommRing R] : Prop :=
  ∃ α : R, α ^ 4 = 0 ∧ ∀ z : R, z ^ 4 + α ^ 2 * z ^ 2 + α ^ 3 * z ≠ 1

/-- `R1Quot p ⊨ ThetaAS p` (witness $\alpha = t^{1/p}$). -/
theorem R1_satisfies_ThetaAS (p : ℕ) [Fact p.Prime] : ThetaAS p (R1Quot p) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨monomR1 p ((1 : ℚ) / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow p 1), ?_, ?_⟩
  · rw [monomR1_pow]
    apply monomR1_eq_zero_of_ge_one
    rw [pow_one, mul_one_div, div_self hp_pos.ne']
  · have hpow : monomR1 p ((1 : ℚ) / (p : ℚ) ^ 1) (by positivity) (isZInvP_inv_pow p 1) ^ (p - 1) = betaR1 p := by
      rw [monomR1_pow]; unfold monomR1 betaR1; rw [mkR1_eq_iff]
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
      have heq : ((p - 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ 1) = 1 - 1 / (p : ℚ) := by
        rw [pow_one, Nat.cast_sub hp1, Nat.cast_one]; field_simp [hp_pos.ne']
      rw [heq]; exact truncEq_refl _
    rw [hpow]
    intro z hz
    exact (asExtEmbed_kills_crit_AS p).1 ⟨z, hz⟩

/-- `R1Quot 2 ⊨ ThetaMoore4` (witness $\alpha = t^{1/4}$). -/
theorem R1_satisfies_ThetaMoore4 : ThetaMoore4 (R1Quot 2) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h14_zp : IsZInvP 2 ((1 : ℚ) / 4) := ⟨1, 2, by norm_num⟩
  let α : R1Quot 2 := monomR1 2 ((1 : ℚ) / 4) (by norm_num) h14_zp
  refine ⟨α, ?_, ?_⟩
  · dsimp only [α]; rw [monomR1_pow]; apply monomR1_eq_zero_of_ge_one; norm_num
  · intro z hz
    induction z using Quotient.inductionOn' with
    | h fz =>
      have hfz_in : InR1 2 fz.1 := fz.2
      have hmk : Quotient.mk'' fz = mkR1 2 fz.1 hfz_in := rfl
      rw [hmk] at hz
      have hα2 : α ^ 2 = mkR1 2 (tQ 2 (1 / 2)) (inR1_single (by norm_num) ⟨1, 1, by norm_num⟩ 1) := by
        dsimp only [α]; rw [monomR1_pow]; unfold monomR1; rw [mkR1_eq_iff]
        norm_num; exact truncEq_refl _
      have hα3 : α ^ 3 = mkR1 2 (tQ 2 (3 / 4)) (inR1_single (by norm_num) ⟨3, 2, by norm_num⟩ 1) := by
        dsimp only [α]; rw [monomR1_pow]; unfold monomR1; rw [mkR1_eq_iff]
        norm_num; exact truncEq_refl _
      rw [hα2, hα3, ← mkR1_pow, ← mkR1_pow, ← mkR1_mul, ← mkR1_mul, ← mkR1_add, ← mkR1_add,
        show (1 : R1Quot 2) = mkR1 2 1 (inR1_one 2) from rfl, mkR1_eq_iff] at hz
      exact moore4_double_critical_separation.1 ⟨fz.1, hfz_in, hz⟩

/-- `RM4Quot ⊨ ThetaAS 2` (single-row Artin–Schreier invariants SURVIVE into $R(M_{M4})$!). -/
theorem RM4_satisfies_ThetaAS : ThetaAS 2 RM4Quot := by
  have ht12_M4 : tQ 2 (1 / 2) ∈ M4Ring := by
    refine ⟨⟨KNSubfield 1, IsCompleteM4Tower.base 1, fun q hq => ?_⟩, fun q hq => ?_⟩
    · rw [mem_supp, tQ, HahnSeries.coeff_single] at hq
      split_ifs at hq with heq
      · exact ⟨1, by rw [heq]; norm_num⟩
      · exact (hq rfl).elim
    · rw [tQ, HahnSeries.coeff_single, ite_eq_right (by linarith)]
  let α : RM4Quot := Ideal.Quotient.mk M4TruncIdeal ⟨tQ 2 (1 / 2), ht12_M4⟩
  refine ⟨α, ?_, ?_⟩
  · dsimp only [α]
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    intro q hq
    change (tQ 2 (1 / 2) ^ 2).coeff q = 0
    rw [tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul, HahnSeries.coeff_single,
      ite_eq_right (by linarith)]
  · intro z hz
    induction z using Quotient.inductionOn' with
    | h fz =>
      have hmk : Quotient.mk'' fz = Ideal.Quotient.mk M4TruncIdeal fz := rfl
      rw [hmk] at hz
      dsimp only [α] at hz
      rw [pow_one, ← map_pow, ← map_mul, ← map_sub,
        show (1 : RM4Quot) = Ideal.Quotient.mk M4TruncIdeal 1 from rfl,
        Ideal.Quotient.eq] at hz
      -- `fz^2 + t^{1/2} fz + 1` vanishes below `1`, so `u := t^{-1/2} fz ∈ M4Subfield` gives `u^2 + u = t^{-1} + r`!
      have ht_neg12 : tQ 2 (-(1 : ℚ) / 2) ∈ M4Subfield :=
        ⟨KNSubfield 1, IsCompleteM4Tower.base 1, fun q hq => by
          rw [mem_supp, tQ, HahnSeries.coeff_single] at hq
          split_ifs at hq with heq
          · exact ⟨-1, by rw [heq]; norm_num⟩
          · exact (hq rfl).elim⟩
      have ht_neg1 : tQ 2 (-1) ∈ M4Subfield :=
        ⟨KNSubfield 0, IsCompleteM4Tower.base 0, fun q hq => by
          rw [mem_supp, tQ, HahnSeries.coeff_single] at hq
          split_ifs at hq with heq
          · exact ⟨-1, by rw [heq]; norm_num⟩
          · exact (hq rfl).elim⟩
      let u : HSeries 2 := tQ 2 (-(1 : ℚ) / 2) * fz.1
      have hu_M4 : u ∈ M4Subfield := M4Subfield.mul_mem ht_neg12 fz.2.1
      let r : HSeries 2 := u ^ 2 + u + tQ 2 (-1)
      have hr_M4 : r ∈ M4Subfield := M4Subfield.add_mem (M4Subfield.add_mem (M4Subfield.pow_mem hu_M4 2) hu_M4) ht_neg1
      have hr_eq : r = tQ 2 (-1) * (fz.1 ^ 2 - tQ 2 (1 / 2) * fz.1 - 1) := by
        dsimp only [r, u]
        have hsq_t : tQ 2 (-(1 : ℚ) / 2) ^ 2 = tQ 2 (-1) := by
          rw [tQ, HahnSeries.single_pow, one_pow, nsmul_eq_mul]; congr 1; norm_num
        rw [hSeries2_sub_eq_add, hSeries2_sub_eq_add, mul_pow, hsq_t,
          mul_add, mul_add, mul_one, ← mul_assoc, tQ, tQ, HahnSeries.single_mul_single, one_mul]
        have heq : (-1 : ℚ) + 1 / 2 = -(1 : ℚ) / 2 := by norm_num
        rw [heq]
      have hr_pos : ∀ q ≤ (0 : ℚ), r.coeff q = 0 := fun q hq => by
        rcases lt_or_eq_of_le hq with hlt | rfl
        · rw [hr_eq, tQ, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
          exact hz (q + 1) (by linarith)
        · dsimp only [r]
          rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hSeries2_coeff_sq, zero_div,
            zmod2_add_self', zero_add, tQ, HahnSeries.coeff_single, ite_eq_right (by norm_num)]
      obtain ⟨v, hv_M4, hvsol⟩ := M4Subfield_AS_henselian hr_M4 hr_pos
      apply M4Subfield_no_AS_inv_t
      refine ⟨u + v, M4Subfield.add_mem hu_M4 hv_M4, ?_⟩
      rw [hSeries2_add_sq]
      calc u ^ 2 + v ^ 2 + (u + v) = (u ^ 2 + u) + (v ^ 2 + v) := by ring
        _ = (u ^ 2 + u) + r := by rw [hvsol]
        _ = (u ^ 2 + u) + (u ^ 2 + u + tQ 2 (-1)) := rfl
        _ = tQ 2 (-1) := by rw [← add_assoc, hSeries2_add_self, zero_add]

/-- `RM4Quot ⊨ ¬ ThetaMoore4` (degree-4 Moore obstruction is COMPLETELY KILLED in $R(M_{M4})$!). -/
theorem RM4_falsifies_ThetaMoore4 : ¬ ThetaMoore4 RM4Quot := by
  rintro ⟨α, hα4, hno⟩
  induction α using Quotient.inductionOn' with
  | h fα =>
    have hmk : Quotient.mk'' fα = Ideal.Quotient.mk M4TruncIdeal fα := rfl
    rw [hmk] at hα4 hno
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hα4
    by_cases hf0 : fα.1 = 0
    · apply hno 1
      have hα0 : Ideal.Quotient.mk M4TruncIdeal fα = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]; intro q _; simp [hf0]
      rw [hα0]; ring
    · -- Since `fα.1 ^ 4` vanishes below `1`, `fα.1.order ≥ 1/4 > 0`!
      have hord_ge : (1 : ℚ) / 4 ≤ fα.1.order := by
        by_contra hlt
        have h4lt : 4 * fα.1.order < 1 := by linarith
        have h0 : (fα.1 ^ 4).coeff (4 * fα.1.order) = 0 := hα4 (4 * fα.1.order) h4lt
        rw [hSeries2_coeff_pow4, show 4 * fα.1.order / 4 = fα.1.order by ring] at h0
        exact (HahnSeries.coeff_order_eq_zero.not.mpr hf0) h0
      let a : HSeries 2 := (fα.1⁻¹) ^ 4
      have ha_M4 : a ∈ M4Subfield := M4Subfield.pow_mem (M4Subfield.inv_mem fα.2.1) 4
      let w : HSeries 2 := moore4SolveHahn a
      have hw_M4 : w ∈ M4Subfield := M4Subfield_moore4_closed ha_M4
      have hw_spec : w ^ 4 + w ^ 2 + w = a := moore4SolveHahn_spec a
      let z : HSeries 2 := fα.1 * w
      have hz_M4 : z ∈ M4Subfield := M4Subfield.mul_mem fα.2.1 hw_M4
      have hz_nn : ∀ q < (0 : ℚ), z.coeff q = 0 := by
        by_cases hw0 : w = 0
        · intro q _; simp [z, hw0]
        · have hw_ord_ge : -fα.1.order ≤ w.order := by
            by_contra hlt
            have hw_neg : w.order < 0 := by linarith
            have h4w : 4 * w.order < 2 * w.order := by linarith
            have h4w1 : 4 * w.order < w.order := by linarith
            have hc := congrArg (fun f : HSeries 2 => f.coeff (4 * w.order)) hw_spec
            rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hSeries2_coeff_pow4, hSeries2_coeff_sq,
              show 4 * w.order / 4 = w.order by ring, show 4 * w.order / 2 = 2 * w.order by ring,
              HahnSeries.coeff_eq_zero_of_lt_order (by linarith : 2 * w.order < w.order),
              HahnSeries.coeff_eq_zero_of_lt_order h4w1, add_zero, add_zero] at hc
            have ha_zero : a.coeff (4 * w.order) = 0 := by
              -- `a = (fα⁻¹)^4` has `a.order = -4 * fα.order > 4 * w.order`!
              have hinv_ord : (fα.1⁻¹).order = -fα.1.order := by
                have h1 := HahnSeries.order_mul_of_ne_zero (x := fα.1) (y := fα.1⁻¹)
                  (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hf0)
                    (HahnSeries.leadingCoeff_ne_zero.mpr (inv_ne_zero hf0)))
                rw [mul_inv_cancel₀ hf0, HahnSeries.order_one] at h1; linarith
              have ha_ord : a.order = -4 * fα.1.order := by
                dsimp only [a]
                have h2 := HahnSeries.order_mul_of_ne_zero (x := fα.1⁻¹) (y := fα.1⁻¹)
                  (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr (inv_ne_zero hf0))
                    (HahnSeries.leadingCoeff_ne_zero.mpr (inv_ne_zero hf0)))
                rw [← sq] at h2
                have h4 := HahnSeries.order_mul_of_ne_zero (x := fα.1⁻¹ ^ 2) (y := fα.1⁻¹ ^ 2)
                  (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hf0)))
                    (HahnSeries.leadingCoeff_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hf0))))
                rw [show fα.1⁻¹ ^ 2 * fα.1⁻¹ ^ 2 = fα.1⁻¹ ^ 4 by ring] at h4
                linarith
              exact HahnSeries.coeff_eq_zero_of_lt_order (by linarith)
            rw [ha_zero] at hc
            exact (HahnSeries.coeff_order_eq_zero.not.mpr hw0) hc
          intro q hq
          have hz_ord : z.order = fα.1.order + w.order :=
            HahnSeries.order_mul_of_ne_zero (mul_ne_zero
              (HahnSeries.leadingCoeff_ne_zero.mpr hf0) (HahnSeries.leadingCoeff_ne_zero.mpr hw0))
          exact HahnSeries.coeff_eq_zero_of_lt_order (by linarith)
      have hz_eq : z ^ 4 + fα.1 ^ 2 * z ^ 2 + fα.1 ^ 3 * z = 1 := by
        dsimp only [z]
        calc (fα.1 * w) ^ 4 + fα.1 ^ 2 * (fα.1 * w) ^ 2 + fα.1 ^ 3 * (fα.1 * w)
            = fα.1 ^ 4 * (w ^ 4 + w ^ 2 + w) := by ring
          _ = fα.1 ^ 4 * (fα.1⁻¹ ^ 4) := by rw [hw_spec]
          _ = (fα.1 * fα.1⁻¹) ^ 4 := by rw [← mul_pow]
          _ = 1 := by rw [mul_inv_cancel₀ hf0, one_pow]
      apply hno (Ideal.Quotient.mk M4TruncIdeal ⟨z, hz_M4, hz_nn⟩)
      rw [← map_pow, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_add,
        show (1 : RM4Quot) = Ideal.Quotient.mk M4TruncIdeal 1 from rfl, Ideal.Quotient.eq]
      intro q _
      change (z ^ 4 + fα.1 ^ 2 * z ^ 2 + fα.1 ^ 3 * z - 1).coeff q = 0
      rw [hz_eq, sub_self, HahnSeries.coeff_zero]

/-- `RHahnQuot 2 ⊨ ¬ ThetaMoore4` (by the exact same global `moore4SolveHahn` solver!). -/
theorem RHahn_falsifies_ThetaMoore4 : ¬ ThetaMoore4 (RHahnQuot 2) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  rintro ⟨α, hα4, hno⟩
  induction α using Quotient.inductionOn' with
  | h fα =>
    have hmk : Quotient.mk'' fα = Ideal.Quotient.mk (RHahnTruncIdeal 2) fα := rfl
    rw [hmk] at hα4 hno
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hα4
    by_cases hf0 : fα.1 = 0
    · apply hno 1
      have hα0 : Ideal.Quotient.mk (RHahnTruncIdeal 2) fα = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]; intro q _; simp [hf0]
      rw [hα0]; ring
    · have hord_ge : (1 : ℚ) / 4 ≤ fα.1.order := by
        by_contra hlt
        have h0 : (fα.1 ^ 4).coeff (4 * fα.1.order) = 0 := hα4 (4 * fα.1.order) (by linarith)
        rw [hSeries2_coeff_pow4, show 4 * fα.1.order / 4 = fα.1.order by ring] at h0
        exact (HahnSeries.coeff_order_eq_zero.not.mpr hf0) h0
      -- Show `fα.1⁻¹` has support inside `ℤ[1/2]`!
      have hinv_zp : ∀ q ∈ (fα.1⁻¹).support, IsZInvP 2 q := by
        -- Use `HahnSeries.inv_def`: `fα⁻¹ = single (-order) (lead⁻¹) * hsum(powers (1 - single * fα))`!
        -- Wait: simpler — `ZInvPSubfield : Subfield (HSeries 2)`! Construct `m := 1 + tQ (-q₀) * fα`!
        let q₀ := fα.1.order
        have hq₀_mem : q₀ ∈ fα.1.support := mem_supp.mpr (HahnSeries.coeff_order_eq_zero.not.mpr hf0)
        have hq₀_zp : IsZInvP 2 q₀ := (fα.2 q₀ hq₀_mem).2
        let u : HSeries 2 := tQ 2 (-q₀) * fα.1
        have hu_zp : ∀ q ∈ u.support, IsZInvP 2 q := fun q hq => by
          dsimp only [u] at hq; rw [mem_supp, tQ, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
          have h := isZInvP_sub (fα.2 _ (mem_supp.mpr hq)).2 hq₀_zp
          rwa [add_sub_cancel_right] at h
        have hu0 : u.coeff 0 = 1 := by
          dsimp only [u]; rw [tQ, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, zero_add]
          exact zmod2_ne_zero_eq_one _ (mem_supp.mp hq₀_mem)
        have hu_ge : ∀ q < (0 : ℚ), u.coeff q = 0 := fun q hq => by
          dsimp only [u]; rw [tQ, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
          exact HahnSeries.coeff_eq_zero_of_lt_order (by linarith)
        let m : HSeries 2 := 1 + u
        have hm_pos : ∀ q ∈ m.support, 0 < q ∧ IsZInvP 2 q := fun q hq => by
          have hne := mem_supp.mp hq
          have hq0 : 0 < q := by
            by_contra hle
            rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | rfl
            · dsimp only [m] at hne; rw [HahnSeries.coeff_add, hu_ge q hlt, add_zero] at hne
              change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff q ≠ 0 at hne
              rw [HahnSeries.coeff_single, ite_eq_right hlt.ne] at hne; exact hne rfl
            · dsimp only [m] at hne; rw [HahnSeries.coeff_add, hu0] at hne
              have h10 : (1 : HSeries 2).coeff 0 = 1 := by
                change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff 0 = 1; simp
              rw [h10, zmod2_add_self'] at hne; exact hne rfl
          have hu_ne : u.coeff q ≠ 0 := by
            dsimp only [m] at hne; rw [HahnSeries.coeff_add] at hne
            have h10 : (1 : HSeries 2).coeff q = 0 := by
              change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff q = 0
              rw [HahnSeries.coeff_single, ite_eq_right hq0.ne']
            rwa [h10, zero_add] at hne
          exact ⟨hq0, hu_zp q (mem_supp.mpr hu_ne)⟩
        by_cases hm0 : m = 0
        · have hu1 : u = 1 := by
            have := congrArg (1 + ·) hm0
            dsimp only [m] at this; rw [add_zero, ← add_assoc, hSeries2_add_self, zero_add] at this
            exact this
          have hinv : fα.1⁻¹ = tQ 2 (-q₀) := inv_eq_of_mul_eq_one_left hu1
          intro q hq; rw [hinv, mem_supp, tQ, HahnSeries.coeff_single] at hq
          split_ifs at hq with heq
          · rw [heq]; exact isZInvP_neg hq₀_zp
          · exact (hq rfl).elim
        · have hm_ord : 0 < m.order := (hm_pos m.order (mem_supp.mpr (HahnSeries.coeff_order_eq_zero.not.mpr hm0))).1
          have hmpow : ∀ n : ℕ, HasOrderGe ((n : ℚ) * m.order) (m ^ n) := by
            intro n; induction n with
            | zero =>
              intro q hq; simp only [Nat.cast_zero, zero_mul] at hq
              rw [pow_zero]; change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff q = 0
              rw [HahnSeries.coeff_single, ite_eq_right hq.ne]
            | succ n ih =>
              intro q hq; rw [pow_succ, HahnSeries.coeff_mul]
              apply Finset.sum_eq_zero; intro t ht
              rw [Finset.mem_antidiagonal] at ht
              have ht2 : m.order ≤ t.2 := HahnSeries.order_le_of_coeff_ne_zero (mem_supp.mp ht.2.1)
              have ht1 : t.1 < (n : ℚ) * m.order := by push_cast at hq; linarith [ht.2.2]
              rw [ih t.1 ht1, zero_mul]
          have htend : TendstoOrder (fun n => m ^ n) := fun B => by
            obtain ⟨K, hK⟩ := exists_nat_gt (B / m.order)
            refine ⟨K, fun n hn q hq => hmpow n q (lt_of_lt_of_le hq ?_)⟩
            have h1 : B / m.order ≤ (n : ℚ) := le_trans hK.le (by exact_mod_cast hn)
            exact (div_le_iff₀ hm_ord).mp h1
          let uinv := hahnNatSum (fun n => m ^ n) htend
          have htend1 : TendstoOrder (fun n => m ^ (n + 1)) := fun B => by
            obtain ⟨K, hK⟩ := htend B; exact ⟨K, fun n hn => hK (n + 1) (by omega)⟩
          have hinv_eq : fα.1⁻¹ = tQ 2 (-q₀) * uinv := by
            have hmul1 : fα.1 * (tQ 2 (-q₀) * uinv) = 1 := by
              have hu_eq : u = 1 + m := by dsimp only [m]; rw [← add_assoc, hSeries2_add_self, zero_add]
              calc fα.1 * (tQ 2 (-q₀) * uinv) = (tQ 2 (-q₀) * fα.1) * uinv := by rw [← mul_assoc, mul_comm fα.1]
                _ = (1 + m) * uinv := by change u * uinv = _; rw [hu_eq]
                _ = 1 := by
                  rw [add_mul, one_mul]
                  have hmul_m : m * uinv = hahnNatSum (fun n => m ^ (n + 1)) htend1 := by
                    dsimp only [uinv]; rw [mul_comm, ← hahnNatSum_mul_right htend m]
                    ext q; obtain ⟨M, hM⟩ := htend (q + 1)
                    rw [hahnNatSum_coeff _ _ q M (fun n hn => by rw [← pow_succ]; exact hM (n + 1) (by omega) q (by linarith)),
                        hahnNatSum_coeff _ _ q M (fun n hn => hM (n + 1) (by omega) q (by linarith))]
                    apply Finset.sum_congr rfl; intro n _; dsimp only; rw [pow_succ]
                  ext q; obtain ⟨M, hM⟩ := htend (q + 1)
                  rw [HahnSeries.coeff_add, hmul_m,
                    hahnNatSum_coeff _ htend q (M + 1) (fun n hn => hM n (by omega) q (by linarith)),
                    hahnNatSum_coeff _ htend1 q M (fun n hn => hM (n + 1) (by omega) q (by linarith)),
                    Finset.sum_range_succ', pow_zero]
                  exact zmod2_cancel2 _ _
            exact inv_eq_of_mul_eq_one_right hmul1
          have hm_R : InRHahn 2 m := fun q hq => ⟨(hm_pos q hq).1.le, (hm_pos q hq).2⟩
          have hmpow_R : ∀ n, InRHahn 2 (m ^ n) := fun n => by
            induction n with
            | zero => exact inRHahn_single le_rfl (isZInvP_zero 2) 1
            | succ n ih => rw [pow_succ]; exact inRHahn_mul ih hm_R
          intro q hq
          rw [hinv_eq, mem_supp, tQ, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
          obtain ⟨M, hM⟩ := htend (q + q₀ + 1)
          rw [hahnNatSum_coeff _ htend (q + q₀) M (fun n hn => hM n hn _ (by linarith))] at hq
          obtain ⟨n, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
          have hzp := (hmpow_R n (q + q₀) (mem_supp.mpr hne)).2
          have hsub := isZInvP_sub hzp hq₀_zp
          rwa [add_sub_cancel_right] at hsub
      let a : HSeries 2 := (fα.1⁻¹) ^ 4
      have ha_zp : ∀ q ∈ a.support, IsZInvP 2 q := by
        have hmul_zp : ∀ {x y : HSeries 2}, (∀ q ∈ x.support, IsZInvP 2 q) →
            (∀ q ∈ y.support, IsZInvP 2 q) → ∀ q ∈ (x * y).support, IsZInvP 2 q := by
          intro x y hx hy q hq; rw [mem_supp, HahnSeries.coeff_mul] at hq
          obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
          rw [Finset.mem_antidiagonal] at ht
          rw [← ht.2.2]; exact isZInvP_add (hx t.1 ht.1) (hy t.2 ht.2.1)
        dsimp only [a]; rw [show fα.1⁻¹ ^ 4 = (fα.1⁻¹ * fα.1⁻¹) * (fα.1⁻¹ * fα.1⁻¹) by ring]
        exact hmul_zp (hmul_zp hinv_zp hinv_zp) (hmul_zp hinv_zp hinv_zp)
      let w : HSeries 2 := moore4SolveHahn a
      have hw_zp : ∀ q ∈ w.support, IsZInvP 2 q := moore4SolveHahn_isZInvP ha_zp
      have hw_spec : w ^ 4 + w ^ 2 + w = a := moore4SolveHahn_spec a
      let z : HSeries 2 := fα.1 * w
      have hz_R : InRHahn 2 z := by
        have hz_nn : ∀ q < (0 : ℚ), z.coeff q = 0 := by
          by_cases hw0 : w = 0
          · intro q _; simp [z, hw0]
          · have hw_ord_ge : -fα.1.order ≤ w.order := by
              by_contra hlt
              have hw_neg : w.order < 0 := by linarith
              have hc := congrArg (fun f : HSeries 2 => f.coeff (4 * w.order)) hw_spec
              rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hSeries2_coeff_pow4, hSeries2_coeff_sq,
                show 4 * w.order / 4 = w.order by ring, show 4 * w.order / 2 = 2 * w.order by ring,
                HahnSeries.coeff_eq_zero_of_lt_order (by linarith : 2 * w.order < w.order),
                HahnSeries.coeff_eq_zero_of_lt_order (by linarith : 4 * w.order < w.order),
                add_zero, add_zero] at hc
              have hinv_ord : (fα.1⁻¹).order = -fα.1.order := by
                have h1 := HahnSeries.order_mul_of_ne_zero (x := fα.1) (y := fα.1⁻¹)
                  (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hf0)
                    (HahnSeries.leadingCoeff_ne_zero.mpr (inv_ne_zero hf0)))
                rw [mul_inv_cancel₀ hf0, HahnSeries.order_one] at h1; linarith
              have ha_ord : a.order = -4 * fα.1.order := by
                dsimp only [a]
                have h2 := HahnSeries.order_mul_of_ne_zero (x := fα.1⁻¹) (y := fα.1⁻¹)
                  (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr (inv_ne_zero hf0))
                    (HahnSeries.leadingCoeff_ne_zero.mpr (inv_ne_zero hf0)))
                rw [← sq] at h2
                have h4 := HahnSeries.order_mul_of_ne_zero (x := fα.1⁻¹ ^ 2) (y := fα.1⁻¹ ^ 2)
                  (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hf0)))
                    (HahnSeries.leadingCoeff_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hf0))))
                rw [show fα.1⁻¹ ^ 2 * fα.1⁻¹ ^ 2 = fα.1⁻¹ ^ 4 by ring] at h4
                linarith
              rw [HahnSeries.coeff_eq_zero_of_lt_order (by linarith : 4 * w.order < a.order)] at hc
              exact (HahnSeries.coeff_order_eq_zero.not.mpr hw0) hc
            intro q hq
            have hz_ord : z.order = fα.1.order + w.order :=
              HahnSeries.order_mul_of_ne_zero (mul_ne_zero
                (HahnSeries.leadingCoeff_ne_zero.mpr hf0) (HahnSeries.leadingCoeff_ne_zero.mpr hw0))
            exact HahnSeries.coeff_eq_zero_of_lt_order (by linarith)
        intro q hq
        refine ⟨by by_contra hlt; exact (mem_supp.mp hq) (hz_nn q (not_le.mp hlt)), ?_⟩
        dsimp only [z] at hq; rw [mem_supp, HahnSeries.coeff_mul] at hq
        obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
        rw [Finset.mem_antidiagonal] at ht
        rw [← ht.2.2]; exact isZInvP_add (fα.2 t.1 ht.1).2 (hw_zp t.2 ht.2.1)
      have hz_eq : z ^ 4 + fα.1 ^ 2 * z ^ 2 + fα.1 ^ 3 * z = 1 := by
        dsimp only [z]
        calc (fα.1 * w) ^ 4 + fα.1 ^ 2 * (fα.1 * w) ^ 2 + fα.1 ^ 3 * (fα.1 * w)
            = fα.1 ^ 4 * (w ^ 4 + w ^ 2 + w) := by ring
          _ = fα.1 ^ 4 * (fα.1⁻¹ ^ 4) := by rw [hw_spec]
          _ = (fα.1 * fα.1⁻¹) ^ 4 := by rw [← mul_pow]
          _ = 1 := by rw [mul_inv_cancel₀ hf0, one_pow]
      apply hno (Ideal.Quotient.mk (RHahnTruncIdeal 2) ⟨z, hz_R⟩)
      rw [← map_pow, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_add,
        show (1 : RHahnQuot 2) = Ideal.Quotient.mk (RHahnTruncIdeal 2) 1 from rfl, Ideal.Quotient.eq]
      intro q _
      change (z ^ 4 + fα.1 ^ 2 * z ^ 2 + fα.1 ^ 3 * z - 1).coeff q = 0
      rw [hz_eq, sub_self, HahnSeries.coeff_zero]

/-! ### Part 3D: All-Prime Critical/Supercritical Surjectivity in $R_{\mathrm{Hahn}}$, 3-Way Separation, & Finite-Layer Non-Leakage $\Phi_N$ -/

/-- Truncation of an `HSeries p` strictly below `1 / p`. -/
private def truncLtInvP (p : ℕ) [Fact p.Prime] (f : HSeries p) : HSeries p :=
  HahnSeries.mk (fun q => if q < (1 : ℚ) / (p : ℚ) then f.coeff q else 0)
    (f.isPWO_support.mono fun q hq => by
      simp only [Function.mem_support] at hq
      split_ifs at hq with h
      · exact mem_supp.mpr hq
      · exact (hq rfl).elim)

private theorem truncLtInvP_coeff (p : ℕ) [Fact p.Prime] (f : HSeries p) (q : ℚ) :
    (truncLtInvP p f).coeff q = if q < (1 : ℚ) / (p : ℚ) then f.coeff q else 0 := rfl

private theorem inRHahn_hahnFrobInv (p : ℕ) [Fact p.Prime] {f : HSeries p} (hf : InRHahn p f) :
    InRHahn p (hahnFrobInv p f) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  intro q hq
  rw [mem_supp, hahnFrobInv_coeff] at hq
  have hmem := mem_supp.mpr hq
  refine ⟨by nlinarith [(hf _ hmem).1], ?_⟩
  have hdiv := isZInvP_div_p (hf _ hmem).2
  rwa [mul_div_cancel_left₀ q hp_pos.ne'] at hdiv

private theorem inRHahn_pow (p : ℕ) [Fact p.Prime] {f : HSeries p} (hf : InRHahn p f) (k : ℕ) :
    InRHahn p (f ^ k) := by
  induction k with
  | zero => exact inRHahn_single le_rfl (isZInvP_zero p) 1
  | succ k ih => rw [pow_succ]; exact inRHahn_mul ih hf

/-- **All-Prime Critical/Supercritical Surjectivity of $z^p - b z = 1$ in $R_{\mathrm{Hahn}}$:**
For EVERY prime $p$ and EVERY $b \in \mathrm{InRHahn}\, p$ vanishing below $1 - 1/p$, there exists
a well-ordered Hahn solution $z \in \mathrm{InRHahn}\, p$ with $z^p - b z \equiv 1 \pmod t$! -/
theorem RHahn_as_surj_one_of_ge_crit (p : ℕ) [Fact p.Prime] {b : HSeries p}
    (hb : InRHahn p b) (hb_ge : ∀ q < (1 : ℚ) - (1 : ℚ) / (p : ℚ), b.coeff q = 0) :
    ∃ z : HSeries p, InRHahn p z ∧ TruncEq (asOp p b z) 1 := by
  classical
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let zSeq : ℕ → HSeries p := Nat.rec (1 : HSeries p) (fun _ prev => truncLtInvP p (hahnFrobInv p (b * prev)))
  have hz_R : ∀ n, InRHahn p (zSeq n) := by
    intro n; induction n with
    | zero => exact inRHahn_single le_rfl (isZInvP_zero p) 1
    | succ n ih =>
      intro q hq
      change (truncLtInvP p (hahnFrobInv p (b * zSeq n))).coeff q ≠ 0 at hq
      rw [truncLtInvP_coeff] at hq; split_ifs at hq with hlt
      · exact inRHahn_hahnFrobInv p (inRHahn_mul hb ih) q (mem_supp.mpr hq)
      · exact (hq rfl).elim
  have hz_lt : ∀ n q, (1 : ℚ) / (p : ℚ) ≤ q → (zSeq n).coeff q = 0 := by
    intro n; cases n with
    | zero =>
      intro q hq
      change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff q = 0
      have hpos : (0 : ℚ) < 1 / (p : ℚ) := by positivity
      rw [HahnSeries.coeff_single, ite_eq_right (by linarith)]
    | succ n =>
      intro q hq
      change (truncLtInvP p _).coeff q = 0
      rw [truncLtInvP_coeff, ite_eq_right (not_lt.mpr hq)]
  have hz_ge : ∀ n q, q < (1 : ℚ) / (p : ℚ) - (1 : ℚ) / (p : ℚ) ^ (n + 1) → (zSeq n).coeff q = 0 := by
    intro n; induction n with
    | zero =>
      intro q hq; rw [pow_one, sub_self] at hq
      change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff q = 0
      rw [HahnSeries.coeff_single, ite_eq_right hq.ne]
    | succ n ih =>
      intro q hq
      change (truncLtInvP p (hahnFrobInv p (b * zSeq n))).coeff q = 0
      rw [truncLtInvP_coeff]; split_ifs with hlt
      · rw [hahnFrobInv_coeff, HahnSeries.coeff_mul]
        apply Finset.sum_eq_zero; intro t ht
        rw [Finset.mem_antidiagonal] at ht
        by_cases ht1 : t.1 < (1 : ℚ) - (1 : ℚ) / (p : ℚ)
        · rw [hb_ge t.1 ht1, zero_mul]
        · have hge1 : (1 : ℚ) - (1 : ℚ) / (p : ℚ) ≤ t.1 := not_lt.mp ht1
          have hmul : (p : ℚ) * q < 1 - (1 : ℚ) / (p : ℚ) ^ (n + 1) := by
            have h1 := mul_lt_mul_of_pos_left hq hp_pos
            have hr : (p : ℚ) * (1 / (p : ℚ) - 1 / (p : ℚ) ^ (n + 2)) =
                1 - 1 / (p : ℚ) ^ (n + 1) := by
              rw [pow_succ]; field_simp [hp_pos.ne', (pow_pos hp_pos (n + 1)).ne']
            linarith
          rw [ih t.2 (by linarith [ht.2.2]), mul_zero]
      · rfl
  have hex_cut : ∀ q : ℚ, q < (1 : ℚ) / (p : ℚ) →
      ∃ M : ℕ, ∀ n : ℕ, M ≤ n → ∀ r ≤ q, (zSeq n).coeff r = 0 := fun q hq => by
    have hgap_pos : 0 < (1 : ℚ) / (p : ℚ) - q := by linarith
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ((1 : ℚ) / (p : ℚ) - q))
    refine ⟨M, fun n hn r hr => hz_ge n r ?_⟩
    have hpow_ge : ((n + 1 : ℕ) : ℚ) ≤ (p : ℚ) ^ (n + 1) := by
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (n + 1) ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp2 (n + 1)
      exact_mod_cast le_trans h1.le h2
    have hinv_lt : (1 : ℚ) / (p : ℚ) ^ (n + 1) < (1 : ℚ) / (p : ℚ) - q := by
      have hlt1 : 1 / ((1 : ℚ) / (p : ℚ) - q) < (p : ℚ) ^ (n + 1) := by
        have hMn : (M : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
        push_cast at hpow_ge; linarith
      rw [div_lt_iff₀ (pow_pos hp_pos (n + 1))]
      have h2 := (div_lt_iff₀ hgap_pos).mp hlt1
      linarith
    linarith
  let cf : ℚ → ZMod p := fun q =>
    if hq : q < (1 : ℚ) / (p : ℚ) then
      ∑ n ∈ Finset.range (Classical.choose (hex_cut q hq)), (zSeq n).coeff q
    else 0
  have hcf_pwo : (Function.support cf).IsPWO := by
    rw [Set.isPWO_iff_isWF, Set.isWF_iff_no_descending_seq]
    intro f hf hmem
    have hf0_lt : f 0 < (1 : ℚ) / (p : ℚ) := by
      by_contra hge
      have hne : cf (f 0) ≠ 0 := hmem 0
      dsimp only [cf] at hne; rw [dite_eq_right hge] at hne; exact hne rfl
    obtain ⟨M₀, hM₀⟩ := hex_cut (f 0) hf0_lt
    have hsub : ∀ k, f k ∈ ⋃ n ∈ Finset.range M₀, (zSeq n).support := fun k => by
      have hfk_le : f k ≤ f 0 := hf.antitone (Nat.zero_le k)
      have hfk_lt : f k < (1 : ℚ) / (p : ℚ) := lt_of_le_of_lt hfk_le hf0_lt
      have hne : cf (f k) ≠ 0 := hmem k
      dsimp only [cf] at hne; rw [dite_eq_left hfk_lt] at hne
      obtain ⟨n, _, hnne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hn_lt : n < M₀ := by
        by_contra hge; exact hnne (hM₀ n (not_lt.mp hge) (f k) hfk_le)
      exact Set.mem_biUnion (Finset.mem_range.mpr hn_lt) (mem_supp.mpr hnne)
    have hunion : ∀ s : Finset ℕ, (⋃ n ∈ s, (zSeq n).support).IsPWO := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [Set.isPWO_empty]
      | insert a s ha ih => rw [Finset.set_biUnion_insert]; exact (zSeq a).isPWO_support.union ih
    exact (Set.isWF_iff_no_descending_seq.mp (hunion (Finset.range M₀)).isWF) f hf hsub
  let z : HSeries p := HahnSeries.mk cf hcf_pwo
  have hz_coeff : ∀ q (hq : q < (1 : ℚ) / (p : ℚ)) (M : ℕ),
      (∀ n : ℕ, M ≤ n → (zSeq n).coeff q = 0) →
      z.coeff q = ∑ n ∈ Finset.range M, (zSeq n).coeff q := fun q hq M hM => by
    change cf q = _; dsimp only [cf]; rw [dite_eq_left hq]
    let M₀ := Classical.choose (hex_cut q hq)
    have hM₀ : ∀ n : ℕ, M₀ ≤ n → (zSeq n).coeff q = 0 := fun n hn =>
      Classical.choose_spec (hex_cut q hq) n hn q le_rfl
    let K := max M₀ M
    have h1 : ∑ n ∈ Finset.range M₀, (zSeq n).coeff q = ∑ n ∈ Finset.range K, (zSeq n).coeff q := by
      apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
      intro n _ hnot; simp only [Finset.mem_range, not_lt] at hnot; exact hM₀ n hnot
    have h2 : ∑ n ∈ Finset.range M, (zSeq n).coeff q = ∑ n ∈ Finset.range K, (zSeq n).coeff q := by
      apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
      intro n _ hnot; simp only [Finset.mem_range, not_lt] at hnot; exact hM n hnot
    exact h1.trans h2.symm
  have hz_in : InRHahn p z := fun q hq => by
    rw [mem_supp] at hq
    change cf q ≠ 0 at hq; dsimp only [cf] at hq
    split_ifs at hq with hlt
    · obtain ⟨n, _, hnne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      exact hz_R n q (mem_supp.mpr hnne)
    · exact (hq rfl).elim
  refine ⟨z, hz_in, fun q hq => ?_⟩
  have hqp_lt : q / (p : ℚ) < (1 : ℚ) / (p : ℚ) := div_lt_div_of_pos_right hq hp_pos
  obtain ⟨M, hM⟩ := hex_cut (q / (p : ℚ)) hqp_lt
  let zM : HSeries p := ∑ n ∈ Finset.range (M + 1), zSeq n
  have hagree : ∀ r ≤ q / (p : ℚ), z.coeff r = zM.coeff r := fun r hr => by
    rw [hz_coeff r (lt_of_le_of_lt hr hqp_lt) (M + 1) (fun n hn => hM n (by omega) r hr),
      HahnSeries.coeff_sum]
  -- Compare `(asOp p b z).coeff q` with `(asOp p b zM).coeff q`!
  have hpow_eq : (z ^ p).coeff q = (zM ^ p).coeff q := by
    rw [hahn_coeff_pow_prime p z q, hahn_coeff_pow_prime p zM q, hagree (q / (p : ℚ)) le_rfl]
  have hmul_eq : (b * z).coeff q = (b * zM).coeff q := by
    have hdiff : (b * (z - zM)).coeff q = 0 := by
      rw [HahnSeries.coeff_mul]; apply Finset.sum_eq_zero; intro t ht
      rw [Finset.mem_antidiagonal] at ht
      have ht1 : (1 : ℚ) - (1 : ℚ) / (p : ℚ) ≤ t.1 := by
        by_contra hlt; exact (mem_supp.mp ht.1) (hb_ge t.1 (not_le.mp hlt))
      -- `t.2 = q - t.1 ≤ q - (1 - 1/p) < q / p` since `q < 1` and `p > 1`!
      have ht2_le : t.2 ≤ q / (p : ℚ) := by
        have h1 : q - (1 - 1 / (p : ℚ)) < q / (p : ℚ) := by
          have hsub : q / (p : ℚ) - (q - (1 - 1 / (p : ℚ))) = (1 - q) * ((p : ℚ) - 1) / (p : ℚ) := by
            field_simp [hp_pos.ne']; ring
          have hpos : 0 < (1 - q) * ((p : ℚ) - 1) / (p : ℚ) := by
            have : 0 < 1 - q := by linarith
            have : 0 < (p : ℚ) - 1 := by linarith
            positivity
          linarith
        linarith [ht.2.2]
      rw [HahnSeries.coeff_sub, hagree t.2 ht2_le, sub_self, mul_zero]
    rw [mul_sub, HahnSeries.coeff_sub, sub_eq_zero] at hdiff
    exact hdiff
  unfold asOp
  rw [HahnSeries.coeff_sub, hpow_eq, hmul_eq]
  -- Telescope `(zM ^ p).coeff q - (b * zM).coeff q`!
  have hzM_pow : zM ^ p = ∑ n ∈ Finset.range (M + 1), zSeq n ^ p := by
    dsimp only [zM]; exact sum_pow_char p _ _
  have hzM_mul : b * zM = ∑ n ∈ Finset.range (M + 1), b * zSeq n := by
    dsimp only [zM]; rw [Finset.mul_sum]
  rw [hzM_pow, hzM_mul, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
  have hstep : ∀ n : ℕ, (zSeq (n + 1) ^ p).coeff q = (b * zSeq n).coeff q := fun n => by
    rw [hahn_coeff_pow_prime p (zSeq (n + 1)) q]
    change (truncLtInvP p (hahnFrobInv p (b * zSeq n))).coeff (q / (p : ℚ)) = _
    rw [truncLtInvP_coeff, ite_eq_left hqp_lt, hahnFrobInv_coeff,
      mul_div_cancel₀ q hp_pos.ne']
  have hlast : (b * zSeq M).coeff q = 0 := by
    rw [HahnSeries.coeff_mul]; apply Finset.sum_eq_zero; intro t ht
    rw [Finset.mem_antidiagonal] at ht
    have ht1 : (1 : ℚ) - (1 : ℚ) / (p : ℚ) ≤ t.1 := by
      by_contra hlt; exact (mem_supp.mp ht.1) (hb_ge t.1 (not_le.mp hlt))
    have ht2_le : t.2 ≤ q / (p : ℚ) := by
      have hsub : q / (p : ℚ) - (q - (1 - 1 / (p : ℚ))) = (1 - q) * ((p : ℚ) - 1) / (p : ℚ) := by
        field_simp [hp_pos.ne']; ring
      have hpos : 0 < (1 - q) * ((p : ℚ) - 1) / (p : ℚ) := by
        have : 0 < 1 - q := by linarith
        have : 0 < (p : ℚ) - 1 := by linarith
        positivity
      linarith [ht.2.2]
    rw [hM M le_rfl t.2 ht2_le, mul_zero]
  rw [Finset.sum_range_succ', Finset.sum_range_succ, hlast, add_zero]
  simp_rw [hstep]
  have h0 : (zSeq 0 ^ p).coeff q = (1 : HSeries p).coeff q := by simp [zSeq]
  rw [h0, add_sub_cancel_left]

/-- **All-Prime Failure of $\Theta'_{\mathrm{AS}}$ in $R_{\mathrm{Hahn}}$:**
For EVERY prime $p$, `RHahnQuot p ⊨ ¬ ThetaAS p`! -/
theorem RHahn_falsifies_ThetaAS (p : ℕ) [Fact p.Prime] : ¬ ThetaAS p (RHahnQuot p) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rintro ⟨α, hαp, hno⟩
  induction α using Quotient.inductionOn' with
  | h fα =>
    have hmk : Quotient.mk'' fα = Ideal.Quotient.mk (RHahnTruncIdeal p) fα := rfl
    rw [hmk] at hαp hno
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hαp
    have hfα_ge : ∀ q < (1 : ℚ) / (p : ℚ), fα.1.coeff q = 0 := fun q hq => by
      have h0 : (fα.1 ^ p).coeff ((p : ℚ) * q) = 0 := hαp ((p : ℚ) * q) (by
        have := mul_lt_mul_of_pos_left hq hp_pos
        rwa [mul_one_div_cancel hp_pos.ne'] at this)
      rw [hahn_coeff_pow_prime p fα.1 ((p : ℚ) * q), mul_div_cancel_left₀ q hp_pos.ne'] at h0
      exact h0
    have hpow_ge : ∀ k : ℕ, ∀ q < (k : ℚ) / (p : ℚ), (fα.1 ^ k).coeff q = 0 := by
      intro k; induction k with
      | zero =>
        intro q hq; rw [Nat.cast_zero, zero_div] at hq
        rw [pow_zero]; change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff q = 0
        rw [HahnSeries.coeff_single, ite_eq_right hq.ne]
      | succ k ih =>
        intro q hq; rw [pow_succ, HahnSeries.coeff_mul]
        apply Finset.sum_eq_zero; intro t ht
        rw [Finset.mem_antidiagonal] at ht
        by_cases ht2 : t.2 < (1 : ℚ) / (p : ℚ)
        · rw [hfα_ge t.2 ht2, mul_zero]
        · have hge2 : (1 : ℚ) / (p : ℚ) ≤ t.2 := not_lt.mp ht2
          have ht1 : t.1 < (k : ℚ) / (p : ℚ) := by
            have : ((k + 1 : ℕ) : ℚ) / (p : ℚ) = (k : ℚ) / (p : ℚ) + 1 / (p : ℚ) := by push_cast; ring
            linarith [ht.2.2]
          rw [ih t.1 ht1, zero_mul]
    have hb_in : InRHahn p (fα.1 ^ (p - 1)) := inRHahn_pow p fα.2 (p - 1)
    have hb_ge : ∀ q < (1 : ℚ) - (1 : ℚ) / (p : ℚ), (fα.1 ^ (p - 1)).coeff q = 0 := fun q hq => by
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
      have heq : ((p - 1 : ℕ) : ℚ) / (p : ℚ) = 1 - 1 / (p : ℚ) := by
        rw [Nat.cast_sub hp1, Nat.cast_one]; field_simp [hp_pos.ne']
      exact hpow_ge (p - 1) q (by linarith)
    obtain ⟨z, hz_R, hz_sol⟩ := RHahn_as_surj_one_of_ge_crit p hb_in hb_ge
    apply hno (mkRHahn p z hz_R)
    have has_in : InRHahn p (asOp p (fα.1 ^ (p - 1)) z) :=
      inRHahn_sub (inRHahn_pow p hz_R p) (inRHahn_mul hb_in hz_R)
    have h1 : (mkRHahn p z hz_R) ^ p - (Ideal.Quotient.mk (RHahnTruncIdeal p) fα) ^ (p - 1) * mkRHahn p z hz_R =
        mkRHahn p (asOp p (fα.1 ^ (p - 1)) z) has_in := by
      unfold mkRHahn asOp
      rw [← map_pow, ← map_pow, ← map_mul, ← map_sub]; rfl
    rw [h1, show (1 : RHahnQuot p) = mkRHahn p 1 (inRHahn_single le_rfl (isZInvP_zero p) 1) from rfl,
      mkRHahn_eq_iff]
    exact hz_sol

/-- **TARGET 1C — COMPLETE 3-WAY PARAMETER-FREE $\exists\forall$ SEPARATION ($p = 2$):**
$R_1$, $R(M_{M4})$, and $R_{\mathrm{Hahn}}$ are pairwise separated at the parameter-free
$\exists\forall$ level in the language of rings by $(\Theta_{\mathrm{Moore}_4}, \Theta'_{\mathrm{AS}})$:
- `R1Quot 2`: `ThetaMoore4 ∧ ThetaAS 2`
- `RM4Quot`:  `¬ ThetaMoore4 ∧ ThetaAS 2`
- `RHahnQuot 2`: `¬ ThetaMoore4 ∧ ¬ ThetaAS 2` -/
theorem R1_RM4_RHahn_three_way_separation :
    (ThetaMoore4 (R1Quot 2) ∧ ThetaAS 2 (R1Quot 2)) ∧
    (¬ ThetaMoore4 RM4Quot ∧ ThetaAS 2 RM4Quot) ∧
    (¬ ThetaMoore4 (RHahnQuot 2) ∧ ¬ ThetaAS 2 (RHahnQuot 2)) := by
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact ⟨⟨R1_satisfies_ThetaMoore4, R1_satisfies_ThetaAS 2⟩,
    ⟨RM4_falsifies_ThetaMoore4, RM4_satisfies_ThetaAS⟩,
    ⟨RHahn_falsifies_ThetaMoore4, RHahn_falsifies_ThetaAS 2⟩⟩

/-! ### Part 3D: Finite-Layer Non-Leakage Schema $\Phi_N$ -/

/-- **TARGET 1C — PART 3D (Pure-Ring $\exists\forall$ Finite-Layer Non-Leakage Schema $\Phi_N$):**
For fixed prime $p$ and $N \ge 1$, $\Phi_N(R)$ asserts that there exists $y \in R$ with
$y^{p^N} = 0$ and $y^{p^N - 1} \ne 0$ such that for EVERY polynomial $P(y) = \sum_{k < p^N} c_k y^k$
over $\mathbb{F}_p$, if $z^p - y^{p^N - p^{N-1}} z = P(y)$ is solvable in $R$, then it is ALREADY
solvable by some polynomial $Q(y) \in \mathbb{F}_p[y]$!
(Note: since $c, d : \mathrm{Fin}(p^N) \to \mathrm{ZMod}\, p$ range over a fixed finite set of size
$p^{p^N}$, $\Phi_N$ is literally a single parameter-free $\exists\forall$ sentence in $\mathcal{L}_{\mathrm{ring}}$!) -/
def PhiN (p N : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] : Prop :=
  ∃ y : R, y ^ (p ^ N) = 0 ∧ y ^ (p ^ N - 1) ≠ 0 ∧
    ∀ c : Fin (p ^ N) → ZMod p,
      (∃ z : R, z ^ p - y ^ (p ^ N - p ^ (N - 1)) * z =
          ∑ k : Fin (p ^ N), (c k).val * y ^ (k : ℕ)) →
      (∃ d : Fin (p ^ N) → ZMod p,
        (∑ k : Fin (p ^ N), (d k).val * y ^ (k : ℕ)) ^ p -
          y ^ (p ^ N - p ^ (N - 1)) * (∑ k : Fin (p ^ N), (d k).val * y ^ (k : ℕ)) =
          ∑ k : Fin (p ^ N), (c k).val * y ^ (k : ℕ))

/-- **TARGET 1C — PART 3D ($R_1 \models \Phi_N$ for ALL Primes $p$ and ALL $N \ge 1$):**
Witnessed by $y = t^{1/p^N} \in R_1$: any solution $z \in R_1$ of $z^p - \beta z \equiv P(t^{1/p^N}) \pmod t$
has its `< 1/p` truncation automatically supported inside $\frac{1}{p^N} \mathbb{Z}_{\ge 0}$
(by the 5-line maximum-exponent contradiction on `z_other`)! -/
theorem R1_satisfies_PhiN (p N : ℕ) [Fact p.Prime] (hN : 1 ≤ N) : PhiN p N (R1Quot p) := by
  classical
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have _ : CharP (HSeries p) p := hSeries_charP p
  let y : R1Quot p := monomR1 p ((1 : ℚ) / (p : ℚ) ^ N) (by positivity) (isZInvP_inv_pow p N)
  have hcast_sc : ∀ u : ZMod p, (u.val : R1Quot p) = mkScalar p u := fun u => by
    have h1 : ∀ m : ℕ, (m : R1Quot p) = mkScalar p (m : ZMod p) := fun m => by
      induction m with
      | zero => simp [mkScalar_zero]
      | succ m ih => rw [Nat.cast_succ, Nat.cast_succ, ih, mkScalar_add, mkScalar_one]
    rw [h1 u.val, ZMod.natCast_zmod_val]
  refine ⟨y, ?_, ?_, ?_⟩
  · dsimp only [y]; rw [monomR1_pow]; apply monomR1_eq_zero_of_ge_one
    push_cast; field_simp [(pow_pos hp_pos N).ne']; rfl
  · dsimp only [y]; rw [monomR1_pow]
    have hlt1 : ((p ^ N - 1 : ℕ) : ℚ) * ((1 : ℚ) / (p : ℚ) ^ N) < 1 := by
      have h1 : 1 ≤ p ^ N := Nat.one_le_pow N p (Fact.out : p.Prime).pos
      rw [Nat.cast_sub h1, Nat.cast_one, mul_one_div, div_lt_one (pow_pos hp_pos N)]
      push_cast; linarith
    intro h0
    have hc := congrArg (r1Coeff p (((p ^ N - 1 : ℕ) : ℚ) * (1 / (p : ℚ) ^ N)) hlt1) h0
    rw [monomR1, r1Coeff_mkR1, tQ, HahnSeries.coeff_single_same, r1Coeff_zero] at hc
    exact one_ne_zero hc
  · -- First identify `y ^ (p^N - p^(N-1)) = betaR1 p`!
    have hyβ : y ^ (p ^ N - p ^ (N - 1)) = betaR1 p := by
      dsimp only [y]; rw [monomR1_pow]; unfold monomR1 betaR1; rw [mkR1_eq_iff]
      have hle : p ^ (N - 1) ≤ p ^ N := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
      have heq : ((p ^ N - p ^ (N - 1) : ℕ) : ℚ) * (1 / (p : ℚ) ^ N) = 1 - 1 / (p : ℚ) := by
        rw [Nat.cast_sub hle]; push_cast
        have hpow : (p : ℚ) ^ N = (p : ℚ) ^ (N - 1) * (p : ℚ) := by
          rw [← pow_succ, Nat.sub_add_cancel hN]
        rw [hpow]; field_simp [(pow_pos hp_pos (N - 1)).ne', hp_pos.ne']
      rw [heq]; exact truncEq_refl _
    -- Lift any polynomial `∑ c_k y^k` to `f_c : HSeries p`!
    have hpoly_mk : ∀ c : Fin (p ^ N) → ZMod p,
        (∑ k : Fin (p ^ N), (c k).val * y ^ (k : ℕ)) =
          mkR1 p (∑ k : Fin (p ^ N), HahnSeries.single (((k : ℕ) : ℚ) / (p : ℚ) ^ N) (c k))
            (inR1_sum _ _ fun k _ => inR1_single (by positivity) ⟨(k : ℕ), N, by simp⟩ (c k)) := fun c => by
      have hind : ∀ s : Finset (Fin (p ^ N)),
          (∑ k ∈ s, (c k).val * y ^ (k : ℕ)) =
            mkR1 p (∑ k ∈ s, HahnSeries.single (((k : ℕ) : ℚ) / (p : ℚ) ^ N) (c k))
              (inR1_sum _ _ fun k _ => inR1_single (by positivity) ⟨(k : ℕ), N, by simp⟩ (c k)) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [mkR1_zero]
        | insert k s hk ih =>
          rw [Finset.sum_insert hk, ih, hcast_sc]
          dsimp only [y]; rw [monomR1_pow]
          have hterm : mkScalar p (c k) * monomR1 p (((k : ℕ) : ℚ) * (1 / (p : ℚ) ^ N))
                (by positivity) (isZInvP_mul (isZInvP_intCast p (k : ℕ)) (isZInvP_inv_pow p N)) =
              mkR1 p (HahnSeries.single (((k : ℕ) : ℚ) / (p : ℚ) ^ N) (c k))
                (inR1_single (by positivity) ⟨(k : ℕ), N, by simp⟩ (c k)) := by
            unfold mkScalar monomR1; rw [← mkR1_mul, mkR1_eq_iff, tQ, HahnSeries.single_mul_single,
              zero_add, mul_one, mul_one_div]; exact truncEq_refl _
          rw [hterm, ← mkR1_add, mkR1_eq_iff, Finset.sum_insert hk]; exact truncEq_refl _
      exact hind Finset.univ
    intro c ⟨z, hz⟩
    rw [hyβ, hpoly_mk c] at hz
    let fc : HSeries p := ∑ k : Fin (p ^ N), HahnSeries.single (((k : ℕ) : ℚ) / (p : ℚ) ^ N) (c k)
    have hfc_R1 : InR1 p fc := inR1_sum _ _ fun k _ => inR1_single (by positivity) ⟨(k : ℕ), N, by simp⟩ (c k)
    have hfc_layer : ∀ q : ℚ, fc.coeff q ≠ 0 → ∃ k : ℕ, q = (k : ℚ) / (p : ℚ) ^ N := fun q hq => by
      dsimp only [fc] at hq; rw [HahnSeries.coeff_sum] at hq
      obtain ⟨k, _, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      rw [HahnSeries.coeff_single] at hkne; split_ifs at hkne with heq
      · exact ⟨k.1, heq⟩
      · exact (hkne rfl).elim
    have hH : InH p (mkR1 p fc hfc_R1) := ⟨z, hz⟩
    rw [inH_mkR1_iff] at hH
    obtain ⟨zh, hzh_R1, hzh_sol⟩ := hH
    -- Truncate `zh` strictly below `1/p`, then split into `z_layer` (in `1/p^N ℕ`) and `z_other`!
    let zt : HSeries p := truncLtInvP p zh
    have hzt_R1 : InR1 p zt := by
      refine ⟨fun q hq => ?_, hzh_R1.2.subset fun q hq => ?_⟩
      · dsimp only [zt] at hq; rw [mem_supp, truncLtInvP_coeff] at hq
        split_ifs at hq with hlt
        · exact hzh_R1.1 q (mem_supp.mpr hq)
        · exact (hq rfl).elim
      · dsimp only [zt] at hq; rw [mem_supp, truncLtInvP_coeff] at hq
        split_ifs at hq with hlt
        · exact mem_supp.mpr hq
        · exact (hq rfl).elim
    have hzt_sol : TruncEq (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) zt) fc := fun q hq => by
      rw [← hzh_sol q hq]; unfold asOp
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, hahn_coeff_pow_prime p zt q,
        hahn_coeff_pow_prime p zh q, tQ, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
        one_mul, one_mul]
      have h1 : zt.coeff (q / (p : ℚ)) = zh.coeff (q / (p : ℚ)) := by
        dsimp only [zt]; rw [truncLtInvP_coeff, ite_eq_left (div_lt_div_of_pos_right hq hp_pos)]
      have h2 : zt.coeff (q - (1 - 1 / (p : ℚ))) = zh.coeff (q - (1 - 1 / (p : ℚ))) := by
        dsimp only [zt]; rw [truncLtInvP_coeff, ite_eq_left (by linarith)]
      rw [h1, h2]
    let InLayer : ℚ → Prop := fun q => ∃ k : ℕ, q = (k : ℚ) / (p : ℚ) ^ N
    let z_layer : HSeries p := HahnSeries.mk (fun q => if InLayer q then zt.coeff q else 0)
      (zt.isPWO_support.mono fun q hq => by
        simp only [Function.mem_support] at hq; split_ifs at hq with h
        · exact mem_supp.mpr hq
        · exact (hq rfl).elim)
    let z_other : HSeries p := HahnSeries.mk (fun q => if InLayer q then 0 else zt.coeff q)
      (zt.isPWO_support.mono fun q hq => by
        simp only [Function.mem_support] at hq; split_ifs at hq with h
        · exact (hq rfl).elim
        · exact mem_supp.mpr hq)
    have hzt_split : zt = z_layer + z_other := by
      ext q; rw [HahnSeries.coeff_add]
      change zt.coeff q = (if InLayer q then zt.coeff q else 0) + (if InLayer q then 0 else zt.coeff q)
      split_ifs <;> simp
    have hzother_fin : z_other.support.Finite := hzt_R1.2.subset fun q hq => by
      rw [mem_supp] at hq; change (if InLayer q then 0 else zt.coeff q) ≠ 0 at hq
      split_ifs at hq with h
      · exact (hq rfl).elim
      · exact mem_supp.mpr hq
    -- 5-line maximum-exponent proof that `z_other = 0`!
    have hzother_zero : z_other = 0 := by
      by_contra hne
      have hSne : hzother_fin.toFinset.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hne; ext q; rw [HahnSeries.coeff_zero]; by_contra hqne
        have hmem : q ∈ hzother_fin.toFinset := hzother_fin.mem_toFinset.mpr (mem_supp.mpr hqne)
        rw [hempty] at hmem; exact Finset.notMem_empty q hmem
      let qmax := hzother_fin.toFinset.max' hSne
      have hqmax_supp : qmax ∈ z_other.support := hzother_fin.mem_toFinset.mp (Finset.max'_mem _ hSne)
      have hqmax_ne : z_other.coeff qmax ≠ 0 := mem_supp.mp hqmax_supp
      have hqmax_notL : ¬ InLayer qmax := by
        intro hL; change (if InLayer qmax then 0 else zt.coeff qmax) ≠ 0 at hqmax_ne
        rw [ite_eq_left hL] at hqmax_ne; exact hqmax_ne rfl
      have hqmax_lt : qmax < (1 : ℚ) / (p : ℚ) := by
        by_contra hge; change (if InLayer qmax then 0 else zt.coeff qmax) ≠ 0 at hqmax_ne
        rw [ite_eq_right hqmax_notL] at hqmax_ne
        dsimp only [zt] at hqmax_ne; rw [truncLtInvP_coeff, ite_eq_right hge] at hqmax_ne
        exact hqmax_ne rfl
      have hqmax_nn : 0 ≤ qmax := by
        have hzt_ne : zt.coeff qmax ≠ 0 := by
          change (if InLayer qmax then 0 else zt.coeff qmax) ≠ 0 at hqmax_ne
          rwa [ite_eq_right hqmax_notL] at hqmax_ne
        exact (hzt_R1.1 qmax (mem_supp.mpr hzt_ne)).1
      let r : ℚ := (1 : ℚ) - (1 : ℚ) / (p : ℚ) + qmax
      have hr_lt1 : r < 1 := by dsimp only [r]; linarith
      have hr_notL : ¬ InLayer r := by
        rintro ⟨k, hk⟩
        apply hqmax_notL
        have hle_p : p ^ (N - 1) ≤ p ^ N := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
        have hβ_eq : (1 : ℚ) - (1 : ℚ) / (p : ℚ) = ((p ^ N - p ^ (N - 1) : ℕ) : ℚ) / (p : ℚ) ^ N := by
          rw [Nat.cast_sub hle_p]; push_cast
          have hpow : (p : ℚ) ^ N = (p : ℚ) ^ (N - 1) * (p : ℚ) := by
            rw [← pow_succ, Nat.sub_add_cancel hN]
          rw [hpow]; field_simp [(pow_pos hp_pos (N - 1)).ne', hp_pos.ne']
        have hk_ge : p ^ N - p ^ (N - 1) ≤ k := by
          have : ((p ^ N - p ^ (N - 1) : ℕ) : ℚ) ≤ (k : ℚ) := by
            have hr_ge : (1 : ℚ) - 1 / (p : ℚ) ≤ r := by dsimp only [r]; linarith
            rw [hβ_eq, hk] at hr_ge
            exact (div_le_div_iff_of_pos_right (pow_pos hp_pos N)).mp hr_ge
          exact_mod_cast this
        refine ⟨k - (p ^ N - p ^ (N - 1)), ?_⟩
        have hr_def : qmax = r - (1 - 1 / (p : ℚ)) := by dsimp only [r]; ring
        rw [hr_def, hk, hβ_eq, ← sub_div, Nat.cast_sub hk_ge]
      -- Neither `fc` nor `asOp β z_layer` has a nonzero coeff at `r`!
      have hfc_r : fc.coeff r = 0 := by by_contra hne'; exact hr_notL (hfc_layer r hne')
      have hlay_r : (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z_layer).coeff r = 0 := by
        unfold asOp
        rw [HahnSeries.coeff_sub, hahn_coeff_pow_prime p z_layer r, tQ, HahnSeries.coeff_single_mul, one_mul]
        have h1 : z_layer.coeff (r / (p : ℚ)) = 0 := by
          change (if InLayer (r / (p : ℚ)) then zt.coeff (r / (p : ℚ)) else 0) = 0
          split_ifs with hL
          · exfalso; apply hr_notL
            obtain ⟨k, hk⟩ := hL
            refine ⟨p * k, ?_⟩; push_cast
            have hm := congrArg (· * (p : ℚ)) hk
            rw [div_mul_cancel₀ r hp_pos.ne'] at hm
            rw [hm]; ring
          · rfl
        have h2 : z_layer.coeff (r - (1 - 1 / (p : ℚ))) = 0 := by
          have hsub : r - (1 - 1 / (p : ℚ)) = qmax := by dsimp only [r]; ring
          rw [hsub]; change (if InLayer qmax then zt.coeff qmax else 0) = 0
          rw [ite_eq_right hqmax_notL]
        rw [h1, h2, sub_self]
      have hoth_r : (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z_other).coeff r = 0 := by
        have hsum_as : asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) zt =
            asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z_layer +
            asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z_other := by
          unfold asOp; rw [hzt_split, add_pow_char, mul_add]; ring
        have h := hzt_sol r hr_lt1
        rw [hsum_as, HahnSeries.coeff_add, hlay_r, zero_add, hfc_r] at h
        exact h
      unfold asOp at hoth_r
      rw [HahnSeries.coeff_sub, hahn_coeff_pow_prime p z_other r, tQ, HahnSeries.coeff_single_mul,
        one_mul, show r - (1 - 1 / (p : ℚ)) = qmax by dsimp only [r]; ring, sub_eq_zero] at hoth_r
      have hrp_supp : r / (p : ℚ) ∈ hzother_fin.toFinset :=
        hzother_fin.mem_toFinset.mpr (mem_supp.mpr (by rw [hoth_r]; exact hqmax_ne))
      have hrp_le : r / (p : ℚ) ≤ qmax := Finset.le_max' _ _ hrp_supp
      -- Contradiction: `r / p = (1 - 1/p + qmax) / p > qmax` since `qmax < 1/p`!
      have hrp_gt : qmax < r / (p : ℚ) := by
        dsimp only [r]
        have hdiff : (1 - 1 / (p : ℚ) + qmax) / (p : ℚ) - qmax =
            ((p : ℚ) - 1) * (1 / (p : ℚ) - qmax) / (p : ℚ) := by
          field_simp [hp_pos.ne']; ring
        have hpos : 0 < ((p : ℚ) - 1) * (1 / (p : ℚ) - qmax) / (p : ℚ) := by
          have : 0 < (p : ℚ) - 1 := by linarith
          have : 0 < 1 / (p : ℚ) - qmax := by linarith
          positivity
        linarith
      linarith
    -- Now `zt = z_layer` is supported ONLY on `{k / p^N : k < p^N}`!
    let d : Fin (p ^ N) → ZMod p := fun k => z_layer.coeff (((k : ℕ) : ℚ) / (p : ℚ) ^ N)
    refine ⟨d, ?_⟩
    rw [hyβ, hpoly_mk d, hpoly_mk c]
    have hzd_eq : (∑ k : Fin (p ^ N), HahnSeries.single (((k : ℕ) : ℚ) / (p : ℚ) ^ N) (d k)) = zt := by
      ext q
      rw [HahnSeries.coeff_sum]
      by_cases hL : InLayer q
      · obtain ⟨k, rfl⟩ := hL
        by_cases hk : k < p ^ N
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · dsimp only [d]; rw [HahnSeries.coeff_single_same, hzt_split, hzother_zero, add_zero]
          · intro j _ hjk
            rw [HahnSeries.coeff_single, ite_eq_right]
            intro heq; apply hjk; apply Fin.ext
            have hq_eq : ((j : ℕ) : ℚ) = (k : ℚ) := by
              have := congrArg (· * (p : ℚ) ^ N) heq
              rw [div_mul_cancel₀ _ (pow_pos hp_pos N).ne', div_mul_cancel₀ _ (pow_pos hp_pos N).ne'] at this
              exact this.symm
            exact_mod_cast hq_eq
          · intro hnot; exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin (p ^ N))) hnot
        · have hge1 : 1 ≤ (k : ℚ) / (p : ℚ) ^ N := by
            rw [one_le_div (pow_pos hp_pos N)]; exact_mod_cast (not_lt.mp hk)
          have hzt0 : zt.coeff ((k : ℚ) / (p : ℚ) ^ N) = 0 := by
            dsimp only [zt]; rw [truncLtInvP_coeff, ite_eq_right]
            have : (1 : ℚ) / (p : ℚ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
            linarith
          rw [hzt0]; apply Finset.sum_eq_zero; intro j _
          rw [HahnSeries.coeff_single, ite_eq_right]
          intro heq
          have hj_lt : ((j : ℕ) : ℚ) / (p : ℚ) ^ N < 1 := by
            rw [div_lt_one (pow_pos hp_pos N)]; exact_mod_cast j.2
          linarith
      · have hzt0 : zt.coeff q = 0 := by
          rw [hzt_split, hzother_zero, add_zero]
          change (if InLayer q then zt.coeff q else 0) = 0
          rw [ite_eq_right hL]
        rw [hzt0]; apply Finset.sum_eq_zero; intro j _
        rw [HahnSeries.coeff_single, ite_eq_right]
        intro heq; exact hL ⟨j.1, heq⟩
    have hzd_R1 : InR1 p (∑ k : Fin (p ^ N), HahnSeries.single (((k : ℕ) : ℚ) / (p : ℚ) ^ N) (d k)) :=
      inR1_sum _ _ fun k _ => inR1_single (by positivity) ⟨(k : ℕ), N, by simp⟩ (d k)
    have hmk_eq : mkR1 p (∑ k : Fin (p ^ N), HahnSeries.single (((k : ℕ) : ℚ) / (p : ℚ) ^ N) (d k)) hzd_R1 =
        mkR1 p zt hzt_R1 := by rw [mkR1_eq_iff, hzd_eq]; exact truncEq_refl _
    rw [hmk_eq]
    have hβ_in : InR1 p (tQ p (1 - (1 : ℚ) / (p : ℚ))) := inR1_single (by
      have : (1 : ℚ) / (p : ℚ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
      linarith) (isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩) 1
    have has_in : InR1 p (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) zt) :=
      inR1_sub (inR1_pow hzt_R1 p) (inR1_mul hβ_in hzt_R1)
    rw [betaR1, ← mkR1_pow, ← mkR1_mul]
    have hsub : mkR1 p (zt ^ p) (inR1_pow hzt_R1 p) -
        mkR1 p (tQ p (1 - (1 : ℚ) / (p : ℚ)) * zt) (inR1_mul hβ_in hzt_R1) =
        mkR1 p (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) zt) has_in := rfl
    rw [hsub, mkR1_eq_iff]
    exact hzt_sol

/-- **TARGET 1C — PART 3D ($R_{\mathrm{Hahn}} \models \neg \Phi_N$ for ALL Primes $p$ and ALL $N \ge 1$):**
For EVERY prime $p$ and EVERY $N \ge 1$, the constant polynomial $P(y) = 1$ ALWAYS leaks in
`RHahnQuot p` (solvable in `RHahnQuot p` via `RHahn_as_surj_one_of_ge_crit`, NEVER solvable inside
$\mathbb{F}_p[y]/(y^{p^N})$ for ANY $y$ with $y^{p^N} = 0, y^{p^N - 1} \ne 0$)! -/
theorem RHahn_falsifies_PhiN (p N : ℕ) [Fact p.Prime] (hN : 1 ≤ N) : ¬ PhiN p N (RHahnQuot p) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have _ : CharP (RHahnQuot p) p := RHahnQuot_charP p
  have hpN_pos : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  rintro ⟨y, hy0, hyne, hphi⟩
  -- Take `c_0 = 1, c_k = 0` (`k > 0`), so `∑ c_k y^k = 1`!
  let c1 : Fin (p ^ N) → ZMod p := fun k => if (k : ℕ) = 0 then 1 else 0
  have hc1_sum : (∑ k : Fin (p ^ N), (c1 k).val * y ^ (k : ℕ)) = 1 := by
    rw [Finset.sum_eq_single (⟨0, hpN_pos⟩ : Fin (p ^ N))]
    · simp [c1]
    · intro k _ hk
      have hk0 : (k : ℕ) ≠ 0 := fun h0 => hk (Fin.ext h0)
      dsimp only [c1]; rw [ite_eq_right hk0]; simp
    · intro hnot; exact absurd (Finset.mem_univ (⟨0, hpN_pos⟩ : Fin (p ^ N))) hnot
  -- Part 1: `∃ z ∈ RHahnQuot p, z^p - y^(p^N - p^(N-1)) z = 1` via `RHahn_as_surj_one_of_ge_crit`!
  have hsol_H : ∃ z : RHahnQuot p, z ^ p - y ^ (p ^ N - p ^ (N - 1)) * z = 1 := by
    induction y using Quotient.inductionOn' with
    | h fy =>
      have hmk : Quotient.mk'' fy = Ideal.Quotient.mk (RHahnTruncIdeal p) fy := rfl
      rw [hmk] at hy0 ⊢
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hy0
      have hfy_ge : ∀ q < (1 : ℚ) / (p : ℚ) ^ N, fy.1.coeff q = 0 := fun q hq => by
        have h0 : (fy.1 ^ (p ^ N)).coeff ((p : ℚ) ^ N * q) = 0 := hy0 ((p : ℚ) ^ N * q) (by
          have := mul_lt_mul_of_pos_left hq (pow_pos hp_pos N)
          rwa [mul_one_div_cancel (pow_pos hp_pos N).ne'] at this)
        rw [hahn_coeff_pow_prime_iter p N fy.1 ((p : ℚ) ^ N * q),
          mul_div_cancel_left₀ q (pow_pos hp_pos N).ne'] at h0
        exact h0
      have hpow_ge : ∀ k : ℕ, ∀ q < (k : ℚ) / (p : ℚ) ^ N, (fy.1 ^ k).coeff q = 0 := by
        intro k; induction k with
        | zero =>
          intro q hq; rw [Nat.cast_zero, zero_div] at hq
          rw [pow_zero]; change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff q = 0
          rw [HahnSeries.coeff_single, ite_eq_right hq.ne]
        | succ k ih =>
          intro q hq; rw [pow_succ, HahnSeries.coeff_mul]
          apply Finset.sum_eq_zero; intro t ht
          rw [Finset.mem_antidiagonal] at ht
          by_cases ht2 : t.2 < (1 : ℚ) / (p : ℚ) ^ N
          · rw [hfy_ge t.2 ht2, mul_zero]
          · have hge2 : (1 : ℚ) / (p : ℚ) ^ N ≤ t.2 := not_lt.mp ht2
            have ht1 : t.1 < (k : ℚ) / (p : ℚ) ^ N := by
              have : ((k + 1 : ℕ) : ℚ) / (p : ℚ) ^ N = (k : ℚ) / (p : ℚ) ^ N + 1 / (p : ℚ) ^ N := by
                push_cast; ring
              linarith [ht.2.2]
            rw [ih t.1 ht1, zero_mul]
      have hb_in : InRHahn p (fy.1 ^ (p ^ N - p ^ (N - 1))) := inRHahn_pow p fy.2 _
      have hb_ge : ∀ q < (1 : ℚ) - (1 : ℚ) / (p : ℚ), (fy.1 ^ (p ^ N - p ^ (N - 1))).coeff q = 0 := fun q hq => by
        have hle : p ^ (N - 1) ≤ p ^ N := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
        have heq : ((p ^ N - p ^ (N - 1) : ℕ) : ℚ) / (p : ℚ) ^ N = 1 - 1 / (p : ℚ) := by
          rw [Nat.cast_sub hle]; push_cast
          have hpow : (p : ℚ) ^ N = (p : ℚ) ^ (N - 1) * (p : ℚ) := by
            rw [← pow_succ, Nat.sub_add_cancel hN]
          rw [hpow]; field_simp [(pow_pos hp_pos (N - 1)).ne', hp_pos.ne']
        exact hpow_ge (p ^ N - p ^ (N - 1)) q (by linarith)
      obtain ⟨z, hz_R, hz_sol⟩ := RHahn_as_surj_one_of_ge_crit p hb_in hb_ge
      refine ⟨mkRHahn p z hz_R, ?_⟩
      have has_in : InRHahn p (asOp p (fy.1 ^ (p ^ N - p ^ (N - 1))) z) :=
        inRHahn_sub (inRHahn_pow p hz_R p) (inRHahn_mul hb_in hz_R)
      have h1 : (mkRHahn p z hz_R) ^ p - (Ideal.Quotient.mk (RHahnTruncIdeal p) fy) ^ (p ^ N - p ^ (N - 1)) * mkRHahn p z hz_R =
          mkRHahn p (asOp p (fy.1 ^ (p ^ N - p ^ (N - 1))) z) has_in := by
        unfold mkRHahn asOp; rw [← map_pow, ← map_pow, ← map_mul, ← map_sub]; rfl
      rw [h1, show (1 : RHahnQuot p) = mkRHahn p 1 (inRHahn_single le_rfl (isZInvP_zero p) 1) from rfl,
        mkRHahn_eq_iff]
      exact hz_sol
  -- Part 2: Apply `hphi c1` to get `d : Fin (p^N) → ZMod p`, then derive contradiction on ray `p^N - p^(N-j)`!
  obtain ⟨d, hd⟩ := hphi c1 (by rwa [hc1_sum])
  rw [hc1_sum] at hd
  have hlin_y : ∀ (a : Fin (p ^ N) → ZMod p),
      (∑ k : Fin (p ^ N), (a k).val * y ^ (k : ℕ)) = 0 → ∀ k, a k = 0 := by
    intro a hsum
    have hind : ∀ m : ℕ, (hm : m < p ^ N) → a ⟨m, hm⟩ = 0 := by
      intro m; induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro hm
        by_contra hne
        have hmul := congrArg (· * y ^ (p ^ N - 1 - m)) hsum
        rw [zero_mul, Finset.sum_mul, Finset.sum_eq_single (⟨m, hm⟩ : Fin (p ^ N))] at hmul
        · rw [mul_assoc, ← pow_add, show m + (p ^ N - 1 - m) = p ^ N - 1 by omega] at hmul
          let u : ZMod p := (a ⟨m, hm⟩)⁻¹
          have hmul2 := congrArg ((u.val : RHahnQuot p) * ·) hmul
          rw [mul_zero, ← mul_assoc, ← Nat.cast_mul] at hmul2
          have h1 : ((u.val * (a ⟨m, hm⟩).val : ℕ) : RHahnQuot p) = 1 := by
            have hmod : (u.val * (a ⟨m, hm⟩).val) % p = 1 := by
              have hprod : u * a ⟨m, hm⟩ = 1 := inv_mul_cancel₀ hne
              have hv := congrArg ZMod.val hprod
              rw [ZMod.val_mul, ZMod.val_one] at hv
              exact hv
            have hdiv : ∃ q, u.val * (a ⟨m, hm⟩).val = p * q + 1 :=
              ⟨(u.val * (a ⟨m, hm⟩).val) / p, by have := Nat.div_add_mod (u.val * (a ⟨m, hm⟩).val) p; omega⟩
            obtain ⟨q, hq⟩ := hdiv
            rw [hq, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (RHahnQuot p) p, zero_mul, zero_add, Nat.cast_one]
          rw [h1, one_mul] at hmul2
          exact hyne hmul2
        · intro k _ hkm
          by_cases hlt : (k : ℕ) < m
          · rw [ihm k.1 hlt k.2]; simp
          · have hgt : m < (k : ℕ) := lt_of_le_of_ne (not_lt.mp hlt) (fun heq => hkm (Fin.ext heq.symm))
            have hge : p ^ N ≤ (k : ℕ) + (p ^ N - 1 - m) := by omega
            obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hge
            rw [mul_assoc, ← pow_add, hr, pow_add, hy0, zero_mul, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ (⟨m, hm⟩ : Fin (p ^ N))) hnot
    intro k; exact hind k.1 k.2
  have hQ_pow : (∑ k : Fin (p ^ N), (d k).val * y ^ (k : ℕ)) ^ p =
      ∑ k : Fin (p ^ N), (if h : p ∣ (k : ℕ) then (d ⟨(k : ℕ) / p, lt_of_le_of_lt (Nat.div_le_self _ _) k.2⟩).val else 0) * y ^ (k : ℕ) := by
    rw [sum_pow_char]
    have hnat_pow : ∀ m : ℕ, ((m : RHahnQuot p) ^ p) = (m : RHahnQuot p) := fun m => by
      induction m with
      | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
      | succ m ih => rw [Nat.cast_succ, add_pow_char _ _ p, ih, one_pow]
    have hterm : ∀ k : Fin (p ^ N), ((d k).val * y ^ (k : ℕ)) ^ p = (d k).val * y ^ (p * (k : ℕ)) := fun k => by
      rw [mul_pow, ← pow_mul, mul_comm (k : ℕ) p, hnat_pow]
    simp_rw [hterm]
    have hpow_eq : p * p ^ (N - 1) = p ^ N := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hN]
    let filt := Finset.univ.filter (fun k : Fin (p ^ N) => (k : ℕ) < p ^ (N - 1))
    have h1 : ∑ k : Fin (p ^ N), (d k).val * y ^ (p * (k : ℕ)) =
        ∑ k ∈ filt, (d k).val * y ^ (p * (k : ℕ)) := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hge : p ^ N ≤ p * (k : ℕ) := le_trans hpow_eq.ge (Nat.mul_le_mul_left p hnot)
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hge
      rw [hr, pow_add, hy0, zero_mul, mul_zero]
    let filt2 := Finset.univ.filter (fun k : Fin (p ^ N) => p ∣ (k : ℕ))
    have h2' : ∑ k ∈ filt2, (if h : p ∣ (k : ℕ) then (d ⟨(k : ℕ) / p, lt_of_le_of_lt (Nat.div_le_self _ _) k.2⟩).val else 0) * y ^ (k : ℕ) =
        ∑ k ∈ filt2, (d ⟨(k : ℕ) / p, lt_of_le_of_lt (Nat.div_le_self _ _) k.2⟩).val * y ^ (k : ℕ) := by
      apply Finset.sum_congr rfl; intro k hk
      have hdv : p ∣ (k : ℕ) := (Finset.mem_filter.mp hk).2
      simp [hdv]
    rw [h1]
    have h2_full : ∑ k : Fin (p ^ N), (if h : p ∣ (k : ℕ) then (d ⟨(k : ℕ) / p, lt_of_le_of_lt (Nat.div_le_self _ _) k.2⟩).val else 0) * y ^ (k : ℕ) =
        ∑ k ∈ filt2, (d ⟨(k : ℕ) / p, lt_of_le_of_lt (Nat.div_le_self _ _) k.2⟩).val * y ^ (k : ℕ) := by
      rw [← h2']
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      simp [hnot]
    rw [h2_full]
    apply Finset.sum_bij (fun k hk => ⟨p * (k : ℕ), lt_of_lt_of_eq
      (Nat.mul_lt_mul_of_pos_left (Finset.mem_filter.mp hk).2 (Fact.out : p.Prime).pos) hpow_eq⟩)
    · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_mul_right p _⟩
    · intro k₁ _ k₂ _ heq
      have hmul : p * (k₁ : ℕ) = p * (k₂ : ℕ) := congrArg Fin.val heq
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos hmul)
    · intro k hk
      have hdv : p ∣ (k : ℕ) := (Finset.mem_filter.mp hk).2
      have hlt : (k : ℕ) / p < p ^ (N - 1) := by
        rw [Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos, mul_comm, hpow_eq]; exact k.2
      refine ⟨⟨(k : ℕ) / p, lt_of_lt_of_le hlt (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Fin.ext (Nat.mul_div_cancel' hdv)⟩
    · intro k _
      have hdiv : p * (k : ℕ) / p = (k : ℕ) := Nat.mul_div_right _ (Fact.out : p.Prime).pos
      simp [hdiv]
  have hQ_mul : y ^ (p ^ N - p ^ (N - 1)) * (∑ k : Fin (p ^ N), (d k).val * y ^ (k : ℕ)) =
      ∑ k : Fin (p ^ N), (if h : p ^ N - p ^ (N - 1) ≤ (k : ℕ) then
        (d ⟨(k : ℕ) - (p ^ N - p ^ (N - 1)), by omega⟩).val else 0) * y ^ (k : ℕ) := by
    rw [Finset.mul_sum]
    have hle_p : p ^ (N - 1) ≤ p ^ N := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
    let filt := Finset.univ.filter (fun k : Fin (p ^ N) => (k : ℕ) < p ^ (N - 1))
    have h1 : ∑ k : Fin (p ^ N), y ^ (p ^ N - p ^ (N - 1)) * ((d k).val * y ^ (k : ℕ)) =
        ∑ k ∈ filt, (d k).val * y ^ ((p ^ N - p ^ (N - 1)) + (k : ℕ)) := by
      have hrew : ∀ k : Fin (p ^ N), y ^ (p ^ N - p ^ (N - 1)) * ((d k).val * y ^ (k : ℕ)) =
          (d k).val * y ^ ((p ^ N - p ^ (N - 1)) + (k : ℕ)) := fun k => by rw [pow_add]; ring
      simp_rw [hrew]
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hge : p ^ N ≤ (p ^ N - p ^ (N - 1)) + (k : ℕ) := by omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hge
      rw [hr, pow_add, hy0, zero_mul, mul_zero]
    let filt2 := Finset.univ.filter (fun k : Fin (p ^ N) => p ^ N - p ^ (N - 1) ≤ (k : ℕ))
    have h2 : ∑ k : Fin (p ^ N), (if h : p ^ N - p ^ (N - 1) ≤ (k : ℕ) then
          (d ⟨(k : ℕ) - (p ^ N - p ^ (N - 1)), by omega⟩).val else 0) * y ^ (k : ℕ) =
        ∑ k ∈ filt2, (d ⟨(k : ℕ) - (p ^ N - p ^ (N - 1)), by omega⟩).val * y ^ (k : ℕ) := by
      have h2a : ∑ k ∈ filt2, (if h : p ^ N - p ^ (N - 1) ≤ (k : ℕ) then
            (d ⟨(k : ℕ) - (p ^ N - p ^ (N - 1)), by omega⟩).val else 0) * y ^ (k : ℕ) =
          ∑ k ∈ filt2, (d ⟨(k : ℕ) - (p ^ N - p ^ (N - 1)), by omega⟩).val * y ^ (k : ℕ) := by
        apply Finset.sum_congr rfl; intro k hk
        have hge : p ^ N - p ^ (N - 1) ≤ (k : ℕ) := (Finset.mem_filter.mp hk).2
        simp [hge]
      rw [← h2a]; symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      simp [hnot]
    rw [h1, h2]
    apply Finset.sum_bij (fun k hk => ⟨(p ^ N - p ^ (N - 1)) + (k : ℕ), by
      have hlt : (k : ℕ) < p ^ (N - 1) := (Finset.mem_filter.mp hk).2; omega⟩)
    · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro k₁ _ k₂ _ heq
      have hadd := congrArg Fin.val heq; dsimp only at hadd; exact Fin.ext (by omega)
    · intro k hk
      have hge : p ^ N - p ^ (N - 1) ≤ (k : ℕ) := (Finset.mem_filter.mp hk).2
      refine ⟨⟨(k : ℕ) - (p ^ N - p ^ (N - 1)), by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩
    · intro k _; simp
  let coeff : Fin (p ^ N) → ZMod p := fun k =>
    (if h : p ∣ (k : ℕ) then d ⟨(k : ℕ) / p, lt_of_le_of_lt (Nat.div_le_self _ _) k.2⟩ else 0) -
    (if h : p ^ N - p ^ (N - 1) ≤ (k : ℕ) then d ⟨(k : ℕ) - (p ^ N - p ^ (N - 1)), by omega⟩ else 0) -
    c1 k
  have hcast_zmod_sub : ∀ u v : ZMod p, ((u - v).val : RHahnQuot p) = (u.val : RHahnQuot p) - (v.val : RHahnQuot p) := fun u v => by
    apply eq_sub_of_add_eq
    rw [← Nat.cast_add]
    have hmod : ((u - v).val + v.val) % p = u.val := by
      have h1 := congrArg ZMod.val (sub_add_cancel u v)
      rwa [ZMod.val_add] at h1
    have hdiv : ∃ q, (u - v).val + v.val = p * q + u.val :=
      ⟨((u - v).val + v.val) / p, by have := Nat.div_add_mod ((u - v).val + v.val) p; omega⟩
    obtain ⟨q, hq⟩ := hdiv
    rw [hq, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (RHahnQuot p) p, zero_mul, zero_add]
  have hcoeff_sum : (∑ k : Fin (p ^ N), (coeff k).val * y ^ (k : ℕ)) = 0 := by
    have hterm : ∀ k : Fin (p ^ N), (coeff k).val * y ^ (k : ℕ) =
        ((if h : p ∣ (k : ℕ) then (d ⟨(k : ℕ) / p, lt_of_le_of_lt (Nat.div_le_self _ _) k.2⟩).val else 0) * y ^ (k : ℕ) -
         (if h : p ^ N - p ^ (N - 1) ≤ (k : ℕ) then (d ⟨(k : ℕ) - (p ^ N - p ^ (N - 1)), by omega⟩).val else 0) * y ^ (k : ℕ)) -
        (c1 k).val * y ^ (k : ℕ) := fun k => by
      dsimp only [coeff]
      rw [hcast_zmod_sub, hcast_zmod_sub, sub_mul, sub_mul]
      congr 1; congr 1
      · split_ifs <;> simp
      · split_ifs <;> simp
    simp_rw [hterm, Finset.sum_sub_distrib, ← hQ_pow, ← hQ_mul, hc1_sum, hd, sub_self]
  have hcoeff_zero : ∀ k : Fin (p ^ N), coeff k = 0 := hlin_y coeff hcoeff_sum
  have hray : ∀ j : ℕ, (hj : j ≤ N - 1) →
      d ⟨p ^ (N - 1) - p ^ (N - 1 - j), by
        have h1 : p ^ (N - 1) ≤ p ^ N := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
        have h2 : 0 < p ^ (N - 1 - j) := pow_pos (Fact.out : p.Prime).pos _
        omega⟩ = 1 := by
    intro j; induction j with
    | zero =>
      intro _
      have h0 := hcoeff_zero ⟨0, hpN_pos⟩
      have hge_not : ¬ (p ^ N - p ^ (N - 1) ≤ 0) := by
        have hlt : p ^ (N - 1) < p ^ N := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
        omega
      dsimp only [coeff] at h0
      simp only [dvd_zero, ↓reduceDIte, Nat.zero_div, hge_not, c1, ↓reduceIte, sub_zero, sub_eq_zero] at h0
      convert h0 using 2; apply Fin.ext; simp
    | succ j ih =>
      intro hj
      have hj_le : j ≤ N - 1 := by omega
      have hprev := ih hj_le
      have hk_lt : p ^ N - p ^ (N - 1 - j) < p ^ N := by
        have : 0 < p ^ (N - 1 - j) := pow_pos (Fact.out : p.Prime).pos _
        omega
      have hk_pos : p ^ N - p ^ (N - 1 - j) ≠ 0 := by
        have hlt : p ^ (N - 1 - j) < p ^ N := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
        omega
      have hk_div_p : p ∣ p ^ N - p ^ (N - 1 - j) := by
        have h1 : p ^ N = p * p ^ (N - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hN]
        have h2 : p ^ (N - 1 - j) = p * p ^ (N - 1 - (j + 1)) := by
          rw [mul_comm, ← pow_succ, show N - 1 - (j + 1) + 1 = N - 1 - j by omega]
        rw [h1, h2, ← Nat.mul_sub_left_distrib]; exact dvd_mul_right p _
      have hk_ge : p ^ N - p ^ (N - 1) ≤ p ^ N - p ^ (N - 1 - j) := by
        have hle : p ^ (N - 1 - j) ≤ p ^ (N - 1) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
        omega
      have h0 := hcoeff_zero ⟨p ^ N - p ^ (N - 1 - j), hk_lt⟩
      dsimp only [coeff] at h0
      simp only [hk_div_p, ↓reduceDIte, hk_ge, c1, hk_pos, ↓reduceIte, sub_zero, sub_eq_zero] at h0
      have hdiv_eq : (p ^ N - p ^ (N - 1 - j)) / p = p ^ (N - 1) - p ^ (N - 1 - (j + 1)) := by
        have h1 : p ^ N = p * p ^ (N - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hN]
        have h2 : p ^ (N - 1 - j) = p * p ^ (N - 1 - (j + 1)) := by
          rw [mul_comm, ← pow_succ, show N - 1 - (j + 1) + 1 = N - 1 - j by omega]
        rw [h1, h2, ← Nat.mul_sub_left_distrib, Nat.mul_div_right _ (Fact.out : p.Prime).pos]
      have hsub_eq : (p ^ N - p ^ (N - 1 - j)) - (p ^ N - p ^ (N - 1)) = p ^ (N - 1) - p ^ (N - 1 - j) := by
        have hle1 : p ^ (N - 1) ≤ p ^ N := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
        have hle2 : p ^ (N - 1 - j) ≤ p ^ (N - 1) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
        omega
      have hleft : (⟨(p ^ N - p ^ (N - 1 - j)) / p, lt_of_le_of_lt (Nat.div_le_self _ _) hk_lt⟩ : Fin (p ^ N)) =
          ⟨p ^ (N - 1) - p ^ (N - 1 - (j + 1)), by
            have h1 : p ^ (N - 1) ≤ p ^ N := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
            have h2 : 0 < p ^ (N - 1 - (j + 1)) := pow_pos (Fact.out : p.Prime).pos _
            omega⟩ := Fin.ext hdiv_eq
      have hright : (⟨(p ^ N - p ^ (N - 1 - j)) - (p ^ N - p ^ (N - 1)), by omega⟩ : Fin (p ^ N)) =
          ⟨p ^ (N - 1) - p ^ (N - 1 - j), by
            have h1 : p ^ (N - 1) ≤ p ^ N := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
            have h2 : 0 < p ^ (N - 1 - j) := pow_pos (Fact.out : p.Prime).pos _
            omega⟩ := Fin.ext hsub_eq
      rw [hleft, hright, hprev] at h0
      exact h0
  -- Now evaluate `hcoeff_zero` at `k := p^N - 1` (NOT divisible by `p`!): gives `0 - 1 - 0 = 0`, contradiction!
  have htop := hray (N - 1) le_rfl
  have hlast_lt : p ^ N - 1 < p ^ N := by omega
  have hlast_ndvd : ¬ p ∣ (p ^ N - 1) := by
    intro hdv
    have hp_dvd_pN : p ∣ p ^ N := dvd_pow_self p (by omega)
    have h1 : p ∣ 1 := by
      have := Nat.dvd_sub hp_dvd_pN hdv
      rwa [Nat.sub_sub_self (Nat.one_le_pow N p (Fact.out : p.Prime).pos)] at this
    exact (Fact.out : p.Prime).not_dvd_one h1
  have hlast_ge : p ^ N - p ^ (N - 1) ≤ p ^ N - 1 := by
    have : 1 ≤ p ^ (N - 1) := Nat.one_le_pow _ p (Fact.out : p.Prime).pos
    omega
  have hlast_pos : p ^ N - 1 ≠ 0 := by
    have : 2 ≤ p ^ N := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
    omega
  have h0 := hcoeff_zero ⟨p ^ N - 1, hlast_lt⟩
  dsimp only [coeff] at h0
  simp only [hlast_ndvd, ↓reduceDIte, hlast_ge, c1, hlast_pos, ↓reduceIte, zero_sub, sub_zero,
    neg_eq_zero] at h0
  have hsub_top : (p ^ N - 1) - (p ^ N - p ^ (N - 1)) = p ^ (N - 1) - p ^ (N - 1 - (N - 1)) := by
    have h1 : p ^ (N - 1) ≤ p ^ N := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
    have h2 : 1 ≤ p ^ (N - 1) := Nat.one_le_pow _ p (Fact.out : p.Prime).pos
    simp only [Nat.sub_self, pow_zero]; omega
  have hidx : (⟨(p ^ N - 1) - (p ^ N - p ^ (N - 1)), by omega⟩ : Fin (p ^ N)) =
      ⟨p ^ (N - 1) - p ^ (N - 1 - (N - 1)), by
        have h1 : p ^ (N - 1) ≤ p ^ N := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
        have h2 : 0 < p ^ (N - 1 - (N - 1)) := pow_pos (Fact.out : p.Prime).pos _
        omega⟩ := Fin.ext hsub_top
  rw [hidx, htop] at h0
  exact one_ne_zero h0

end FourTierCartography

end MVLean.Research.LaurentDecidability.R1AntiHahn
