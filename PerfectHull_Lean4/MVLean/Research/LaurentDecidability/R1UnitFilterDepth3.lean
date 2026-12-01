/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Probe 3: $\mathrm{Aut}_{\mathrm{ring}}(R_1)$, Depth-3 Heisenberg Washout, and $\forall$-Unit Filters

This module formalizes our Wave 5 investigation (**Probe 3 — Bet 2 Decisive Fork**) inside the
countable semiperfect chain ring
$$R_1 = \mathcal{O}_L / t \mathcal{O}_L = \mathbb{F}_p[t^{1/p^\infty}] / (t),$$
modeled both directly as `HSeries p = HahnSeries ℚ (ZMod p)` modulo `TruncEq` and as the genuine
commutative quotient ring `R1Quot p := R1Subring p ⧸ R1TruncIdeal p`.

## Main Unconditional Results

1. **Section 1 (`R1QuotAutomorphisms` — Probe A: Nottingham Automorphisms of $R_1$):**
   - `R1Quot p`: genuine `CommRing` quotient `R1Subring p ⧸ R1TruncIdeal p` with exact `mkR1_eq_iff`.
   - `nottAut p F`: genuine `RingEquiv (R1Quot p) (R1Quot p)` for every formal Nottingham series
     $F(t) = t + \sum_{j \ge 2} F(j) t^j \in \mathbb{F}_p[[t]]$, via constructive compositional
     inversion `fpsInv` and `nottHom_comp`.
   - `nottAut_fixes_layer` & `exists_layer_of_fin`: every finite parameter tuple in $R_1$ lies in
     some finite layer $\mathbb{F}_p[t^{1/p^N}]/(t)$, fixed pointwise by the congruence subgroup
     $G_N = \{t \cdot g(t^{p^N}) : g(0) = 1\} \le \mathrm{Aut}_{\mathrm{ring}}(R_1)$.
   - `nottAut_GN_orbit_card_ge`: for every $N \ge 1$, $k \ge 1$, and every $x \in R_1$ with leading
     exponent $1 / p^{N+k}$ (arbitrary finite support and unit tail), the $G_N$-orbit of $x$ has
     size $\ge p^{p^k - 1}$, via a mod-$p$ non-cancellation lemma.
   - `R1_no_aut_invariant_bounded_section` & `R1_no_aut_invariant_monomials`: no
     $\mathrm{Aut}_{\mathrm{ring}}(R_1 / \bar{a})$-invariant subset can define the pure monomials
     or any bounded-size cross-section of valuation shells.
   - `R1_naive_unit_not_surjective_p2`: sharp obstruction showing why naive fractional unit twists
     like $u = 1 + t^{1/4}$ at $p = 2$ fail surjectivity on $R_1$ (their inverse accumulates at
     $1/3 < 1$ inside $R_{\mathrm{Hahn}} \setminus R_1$).

2. **Section 2 (`Depth3HeisenbergWashout` — Probe B: Depth-3 & Arbitrary Depth-$d$ Washout):**
   - `R1_heisenberg_depth_d_val_washout`: for every prime $p$, every depth $d \ge 1$, every
     $a \in [0, 1/p) \cap \mathbb{Z}[1/p]$, and every unit-twisted deep chain $c_i = t^{1-1/p} u_i$,
     backwards peeling constructs $(z_0, \dots, z_d) \in R_1^{d+1}$ solving all $d$ nested rows
     with exact leading exponent $a$ on $z_0$.
   - `R1_heisenberg_cross_depth3_val_washout`: complete valuation-projection washout for the
     cross-coupled depth-3 system $\mathcal{A}_\beta(z_2) \equiv z_1 c_2$,
     $\mathcal{A}_\beta(z_3) \equiv z_1 z_2 c_3 \pmod t$ across ALL $a \in [0, 1/p) \cap \mathbb{Z}[1/p]$
     (trivial $z_3 = 0$ for $a \ge 1/(p(p+1))$ and one-shot linearized cancellation for
     $a < 1/(p(p+1))$).

3. **Section 3 (`ForallUnitFilters` — Probe C: Density, Pheidas Filters, Exact Stabilizers & Kernel Inclusion):**
   - `R1_asOp_crit_dense`: exact valuation-topology density
     $\mathrm{im}(\mathcal{A}_\beta) + \mathfrak{m}_{R_1}^{> 1 - \varepsilon} = R_1$ for all
     $\varepsilon > 0$.
   - `R1_pheidas_unit_filter_F1_collapse` & `R1_pheidas_tail_filter_F2_collapse`: unconditional
     collapse of both unit-invariant Pheidas filters `∃ u ∈ R_1^×, x u + y ∈ im(A_β)` and
     `∃ w ∈ y m_{R_1}, x + y + w ∈ im(A_β)` on arbitrary unit-twisted pairs.
   - `R1_heisenberg_right_stabilizer_eq`: exact all-prime characterization
     $\mathrm{Stab}_R(c_1) = (\mathbb{F}_p^\times + \mathfrak{m}_{R_1}^{1/p - a}) \cup \mathfrak{m}_{R_1}^{1 - a}$
     (purely valuation-dependent, completely invariant under unit twists of $z_1$).
   - `R1_heisenberg_kernel_inclusion_iff`: exact kernel inclusion classification
     $E(c_1, \cdot) \subseteq E(c_1', \cdot) \iff z_1' \in \mathbb{F}_p z_1 \pmod{\mathfrak{m}_{R_1}^{1/p}}$.
   - `R1_heisenberg_left_stabilizer_frob_shift` & `R1_heisenberg_left_stabilizer_no_frob2`: exact
     1-step Frobenius shift $t^{1 - p\alpha} u_2^p \in \mathrm{Stab}_L(t^{1-\alpha} u_2)$ for all
     $\alpha \in (0, 1/p^2]$ (including non-$p$-power $\alpha$), while $t^{1 - p^2\alpha} \notin \mathrm{Stab}_L(t^{1-\alpha})$
     for all $\alpha \in (0, 1/p^3]$.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.R1UnitFilterDepth3

open MVLean.Research.LaurentDecidability.BoundedASOverR1
open MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
open Polynomial Finset

/-! ## Section 0: Shared Utilities on `HSeries p` and `R_1` -/

section SharedUtilities

private theorem mem_supp {p : ℕ} {f : HSeries p} {q : ℚ} :
    q ∈ f.support ↔ f.coeff q ≠ 0 := HahnSeries.mem_support f q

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

private theorem exists_ray_decomp (p : ℕ) [Fact p.Prime] {B : ℚ} (_hB : 0 < B) {q : ℚ}
    (hq0 : 0 ≤ q) (hqE : q < (p : ℚ) * B) :
    ∃ (δ0 : ℚ) (k : ℕ), B < δ0 ∧ δ0 ≤ (p : ℚ) * B ∧ q = (p : ℚ) * B - δ0 / (p : ℚ) ^ k := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let δ : ℚ := (p : ℚ) * B - q
  have hδ_pos : 0 < δ := by linarith
  have hδ_le : δ ≤ (p : ℚ) * B := by linarith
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

private theorem ray_decomp_unique (p : ℕ) [Fact p.Prime] {B : ℚ} (_hB : 0 < B)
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
        have h1' : (1 : ℚ) ≤ (p : ℚ) ^ d :=
          one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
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
        have h1' : (1 : ℚ) ≤ (p : ℚ) ^ d :=
          one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
        nlinarith
      have h2 : δ₁ / (p : ℚ) ^ (d + 1) ≤ B := by
        rw [div_le_iff₀ (pow_pos hp_pos _)]; nlinarith
      linarith
  subst hk
  have hm := congrArg (· * (p : ℚ) ^ k₁) hdiv
  simp only [div_mul_cancel₀ _ (pow_pos hp_pos k₁).ne'] at hm
  exact ⟨hm, rfl⟩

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

/-- Any unit `u ∈ R_1` (`u.coeff 0 ≠ 0`) has an explicit inverse `uinv ∈ R_1` modulo `t`. -/
theorem R1_unit_inv_general (p : ℕ) [Fact p.Prime] {u : HSeries p} (hu : InR1 p u)
    (hu0 : u.coeff 0 ≠ 0) :
    ∃ uinv : HSeries p, InR1 p uinv ∧ uinv.coeff 0 = (u.coeff 0)⁻¹ ∧ TruncEq (u * uinv) 1 := by
  let c0 : ZMod p := u.coeff 0
  let c0inv : ZMod p := c0⁻¹
  let u1 : HSeries p := HahnSeries.single (0 : ℚ) c0inv * u
  have hu1_R1 : InR1 p u1 := inR1_mul (inR1_single le_rfl (isZInvP_zero p) c0inv) hu
  have hu1_0 : u1.coeff 0 = 1 := by
    dsimp only [u1]
    rw [HahnSeries.coeff_single_mul, sub_zero]
    exact inv_mul_cancel₀ hu0
  let r : HSeries p := 1 - u1
  have hr_R1 : InR1 p r := inR1_sub (inR1_one p) hu1_R1
  have hr_pos : ∀ q ∈ r.support, 0 < q := by
    intro q hq
    have hnn := (hr_R1.1 q hq).1
    by_contra hle
    have hq0 : q = 0 := le_antisymm (not_lt.mp hle) hnn
    subst hq0; rw [mem_supp] at hq
    apply hq; dsimp only [r]; rw [HahnSeries.coeff_sub, hu1_0]
    change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff 0 - 1 = 0; simp
  obtain ⟨δ, hδ, hr_ge⟩ : ∃ δ : ℚ, 0 < δ ∧ ∀ q ∈ r.support, δ ≤ q := by
    by_cases hempty : r.support = ∅
    · exact ⟨1, one_pos, fun q hq => by rw [hempty] at hq; exact hq.elim⟩
    · let S := hr_R1.2.toFinset
      have hSne : S.Nonempty := by
        obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hempty
        exact ⟨q, hr_R1.2.mem_toFinset.mpr hq⟩
      exact ⟨S.min' hSne, hr_pos _ (hr_R1.2.mem_toFinset.mp (Finset.min'_mem S hSne)),
        fun q hq => Finset.min'_le S q (hr_R1.2.mem_toFinset.mpr hq)⟩
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((1 : ℚ) / δ)
  let N : ℕ := max N0 1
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
  have hrN_ge : ∀ q ∈ (r ^ N).support, 1 ≤ q := by
    intro q hq
    have h1 : (1 : ℚ) < (N0 : ℚ) * δ := (div_lt_iff₀ hδ).mp hN0
    have h2 : (N0 : ℚ) ≤ (N : ℚ) := by exact_mod_cast le_max_left N0 1
    have h3 : (N0 : ℚ) * δ ≤ (N : ℚ) * δ := mul_le_mul_of_nonneg_right h2 hδ.le
    linarith [hpow_ge N q hq]
  let s : HSeries p := ∑ k ∈ Finset.range N, r ^ k
  have hs_R1 : InR1 p s := inR1_sum _ _ fun k _ => inR1_pow hr_R1 k
  have hs_0 : s.coeff 0 = 1 := by
    dsimp only [s]; rw [HahnSeries.coeff_sum]
    rw [Finset.sum_eq_single 0]
    · rw [pow_zero]; change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff 0 = 1; simp
    · intro k _ hk0
      by_contra hne
      have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      nlinarith [hpow_ge k 0 (mem_supp.mpr hne)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le one_pos (le_max_right N0 1))) hnot
  let uinv : HSeries p := HahnSeries.single (0 : ℚ) c0inv * s
  refine ⟨uinv, inR1_mul (inR1_single le_rfl (isZInvP_zero p) c0inv) hs_R1, ?_, fun q hq => ?_⟩
  · dsimp only [uinv]; rw [HahnSeries.coeff_single_mul, sub_zero, hs_0, mul_one]
  · have hprod : u * uinv = 1 - r ^ N := by
      have hu1_eq : u1 = 1 - r := by dsimp only [r]; ring
      have hcomm : (1 - r) * s = -(s * (r - 1)) := by ring
      calc u * uinv = (HahnSeries.single (0 : ℚ) c0inv * u) * s := by dsimp only [uinv]; ring
        _ = (1 - r) * s := by rw [← hu1_eq]
        _ = -(s * (r - 1)) := hcomm
        _ = 1 - r ^ N := by dsimp only [s]; rw [geom_sum_mul]; ring
    rw [hprod, HahnSeries.coeff_sub]
    have hrN0 : (r ^ N).coeff q = 0 := by by_contra hne; linarith [hrN_ge q (mem_supp.mpr hne)]
    rw [hrN0, sub_zero]

/-- Clean wrapper: critical solvability `z^p - t^{1-1/p} z ≡ c (mod t)` in `R_1` iff all primitive
ray invariants vanish. -/
theorem R1_crit_solvable_iff (p : ℕ) [Fact p.Prime] {c : HSeries p} (hc : InR1 p c) :
    (∃ z : HSeries p, InR1 p z ∧ TruncEq (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z) c) ↔
    (∀ δ0 : ℚ, (1 : ℚ) / (p : ℚ) < δ0 → δ0 ≤ 1 →
      twistedRayInv p 1 1 δ0 (truncOne c) = 0) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hα0 : (0 : ℚ) < 1 - (1 : ℚ) / (p : ℚ) := by
    have : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
    linarith
  have hαp : IsZInvP p (1 - (1 : ℚ) / (p : ℚ)) := isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩
  have hB : (1 - (1 : ℚ) / (p : ℚ)) / ((p : ℚ) - 1) = (1 : ℚ) / (p : ℚ) := by
    field_simp [hp_pos.ne', hpm1_pos.ne']
  rw [R1_single_crit_subcrit_iff p one_ne_zero hα0 le_rfl hαp hc, hB, mul_one_div_cancel hp_pos.ne']
  simp only [lt_irrefl, false_implies, and_true]

/-- Clean wrapper: exact critical kernel `ker(A_{t^{1-1/p}}) = m_{R_1}^{1/p}` in `R_1`. -/
theorem R1_crit_kernel_iff (p : ℕ) [Fact p.Prime] {h : HSeries p} (hh : InR1 p h) :
    TruncEq (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) h) 0 ↔
    (∀ q : ℚ, q < (1 : ℚ) / (p : ℚ) → h.coeff q = 0) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hα : ((p : ℚ) - 1) * ((1 : ℚ) / (p : ℚ)) = 1 - (1 : ℚ) / (p : ℚ) := by
    field_simp [hp_pos.ne']
  have h1mα : 1 - ((p : ℚ) - 1) * ((1 : ℚ) / (p : ℚ)) = (1 : ℚ) / (p : ℚ) := by linarith
  have hBp : IsZInvP p ((1 : ℚ) / (p : ℚ)) := ⟨1, 1, by simp⟩
  rw [← hα, R1_asOp_kernel_eq p (div_pos one_pos hp_pos) le_rfl hBp hh]
  constructor
  · rintro ⟨k, h', _, htr, hh'_ge⟩ q hq
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    have h1p_lt1 : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
    rw [htr q (lt_trans hq h1p_lt1), HahnSeries.coeff_add, HahnSeries.coeff_single,
      ite_eq_right hq.ne, zero_add]
    by_contra hne
    have hge := hh'_ge q (mem_supp.mpr hne)
    linarith
  · intro hvan
    refine ⟨0, truncOne h, inR1_truncOne hh, ?_, ?_⟩
    · intro q hq
      rw [HahnSeries.single_eq_zero, zero_add, truncOne_coeff, ite_eq_left hq]
    · intro q hq
      rw [mem_supp, truncOne_coeff] at hq
      split_ifs at hq with hlt
      · by_contra hlt'
        rw [h1mα] at hlt'
        exact hq (hvan q (not_le.mp hlt'))
      · exact (hq rfl).elim

/-- A single nonzero monomial `c * t^q` with `0 ≤ q < 1` is NEVER in `im(A_{t^{1-1/p}})` over `R_1`. -/
theorem R1_crit_single_monomial_not_solvable (p : ℕ) [Fact p.Prime] {q : ℚ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hqp : IsZInvP p q) {c : ZMod p} (hc : c ≠ 0) :
    ¬ ∃ z : HSeries p, InR1 p z ∧
      TruncEq (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z) (HahnSeries.single q c) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hB_pos : (0 : ℚ) < (1 : ℚ) / (p : ℚ) := div_pos one_pos hp_pos
  intro hsol
  have hcond := (R1_crit_solvable_iff p (inR1_single hq0 hqp c)).mp hsol
  obtain ⟨δ0, k0, hlo, hhi, heq⟩ := exists_ray_decomp p hB_pos hq0
    (by rwa [mul_one_div_cancel hp_pos.ne'])
  rw [mul_one_div_cancel hp_pos.ne'] at hhi heq
  have hδ0_pos : 0 < δ0 := lt_trans hB_pos hlo
  have hray := hcond δ0 hlo hhi
  have htr : truncOne (HahnSeries.single q c : HSeries p) = HahnSeries.single q c := by
    ext x; rw [truncOne_coeff, HahnSeries.coeff_single]
    by_cases h1 : x < 1
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 : x = q => h1 (h2 ▸ hq1))]
  rw [htr] at hray
  have hK : ∀ k : ℕ, k0 + 1 ≤ k → (HahnSeries.single q c : HSeries p).coeff (1 - δ0 / (p : ℚ) ^ k) = 0 := by
    intro k hk; rw [HahnSeries.coeff_single, ite_eq_right]
    intro h1; have := ray_step_unique p hδ0_pos (h1.trans heq); omega
  rw [twistedRayInv_eq_sum_range p 1 hδ0_pos (support_finite_single q c) (k0 + 1) hK,
    Finset.sum_eq_single k0] at hray
  · simp only [inv_one, one_pow, one_mul] at hray
    rw [HahnSeries.coeff_single, ite_eq_left heq.symm] at hray
    exact hc hray
  · intro k _ hkk0
    simp only [inv_one, one_pow, one_mul]
    rw [HahnSeries.coeff_single, ite_eq_right]
    intro h1; exact hkk0 (ray_step_unique p hδ0_pos (h1.trans heq))
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k0)) hnot

end SharedUtilities

/-! ## Section 1: Probe A — Genuine Quotient Ring `R1Quot p` & Nottingham Automorphisms $\mathrm{Aut}_{\mathrm{ring}}(R_1)$ -/

section R1QuotAutomorphisms

/-- The subring of `HSeries p` consisting of `InR1 p` elements ($\mathbb{F}_p[t^{\mathbb{Z}[1/p]_{\ge 0}}]$). -/
def R1Subring (p : ℕ) [Fact p.Prime] : Subring (HSeries p) where
  carrier := {f : HSeries p | InR1 p f}
  mul_mem' := fun ha hb => inR1_mul ha hb
  one_mem' := inR1_one p
  add_mem' := fun ha hb => inR1_add ha hb
  zero_mem' := inR1_zero p
  neg_mem' := fun ha => inR1_neg ha

/-- The truncation ideal $(t^{\ge 1})$ inside `R1Subring p`. -/
def R1TruncIdeal (p : ℕ) [Fact p.Prime] : Ideal (R1Subring p) where
  carrier := {f : R1Subring p | TruncEq f.1 0}
  add_mem' := fun {a b} ha hb q hq => by
    change (a.1 + b.1).coeff q = 0
    rw [HahnSeries.coeff_add, ha q hq, hb q hq, HahnSeries.coeff_zero, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c {x} hx q hq => by
    change (c.1 * x.1).coeff q = 0
    have htr := truncEq_mul_nonneg (fun y hy => (c.2.1 y hy).1) (fun y hy => (c.2.1 y hy).1)
      (fun y hy => (x.2.1 y hy).1) (fun y hy => ((inR1_zero p).1 y hy).1) (truncEq_refl c.1) hx
    simpa [mul_zero] using htr q hq

/-- The genuine commutative quotient ring $R_1 = \mathbb{F}_p[t^{1/p^\infty}]/(t)$. -/
abbrev R1Quot (p : ℕ) [Fact p.Prime] := R1Subring p ⧸ R1TruncIdeal p

/-- Canonical projection `InR1 p f → R1Quot p`. -/
def mkR1 (p : ℕ) [Fact p.Prime] (f : HSeries p) (hf : InR1 p f) : R1Quot p :=
  Ideal.Quotient.mk (R1TruncIdeal p) ⟨f, hf⟩

theorem mkR1_eq_iff (p : ℕ) [Fact p.Prime] {f g : HSeries p} (hf : InR1 p f) (hg : InR1 p g) :
    mkR1 p f hf = mkR1 p g hg ↔ TruncEq f g := by
  unfold mkR1
  rw [Ideal.Quotient.eq]
  constructor
  · intro h q hq
    have h0 := h q hq
    change (f - g).coeff q = 0 at h0
    rw [HahnSeries.coeff_sub] at h0
    exact sub_eq_zero.mp h0
  · intro h q hq
    change (f - g).coeff q = 0
    rw [HahnSeries.coeff_sub, h q hq, sub_self]

theorem mkR1_add (p : ℕ) [Fact p.Prime] {f g : HSeries p} (hf : InR1 p f) (hg : InR1 p g) :
    mkR1 p (f + g) (inR1_add hf hg) = mkR1 p f hf + mkR1 p g hg := rfl

theorem mkR1_mul (p : ℕ) [Fact p.Prime] {f g : HSeries p} (hf : InR1 p f) (hg : InR1 p g) :
    mkR1 p (f * g) (inR1_mul hf hg) = mkR1 p f hf * mkR1 p g hg := rfl

theorem mkR1_pow (p : ℕ) [Fact p.Prime] {f : HSeries p} (hf : InR1 p f) (n : ℕ) :
    mkR1 p (f ^ n) (inR1_pow hf n) = (mkR1 p f hf) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : mkR1 p (f ^ (k + 1)) (inR1_pow hf (k + 1)) =
        mkR1 p (f ^ k * f) (inR1_mul (inR1_pow hf k) hf) :=
      (mkR1_eq_iff p _ _).mpr (by rw [pow_succ]; exact truncEq_refl _)
    rw [h1, mkR1_mul p (inR1_pow hf k) hf, ih, pow_succ]

theorem mkR1_zero (p : ℕ) [Fact p.Prime] : mkR1 p 0 (inR1_zero p) = 0 := rfl
theorem mkR1_one (p : ℕ) [Fact p.Prime] : mkR1 p 1 (inR1_one p) = 1 := rfl

theorem mkR1_sum (p : ℕ) [Fact p.Prime] {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → HSeries p)
    (hg : ∀ i ∈ s, InR1 p (g i)) :
    mkR1 p (∑ i ∈ s, g i) (inR1_sum s g hg) = ∑ i ∈ s, (if h : i ∈ s then mkR1 p (g i) (hg i h) else 0) := by
  induction s using Finset.induction_on with
  | empty => simp [mkR1_zero]
  | insert a s ha ih =>
    have hga : InR1 p (g a) := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ i ∈ s, InR1 p (g i) := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have h1 : mkR1 p (∑ i ∈ insert a s, g i) (inR1_sum (insert a s) g hg) =
        mkR1 p (g a) hga + mkR1 p (∑ i ∈ s, g i) (inR1_sum s g hgs) := by
      rw [← mkR1_add]
      exact (mkR1_eq_iff p _ _).mpr (by rw [Finset.sum_insert ha]; exact truncEq_refl _)
    rw [h1, ih hgs, Finset.sum_insert ha, dite_eq_left (Finset.mem_insert_self a s)]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [dite_eq_left hi, dite_eq_left (Finset.mem_insert_of_mem hi)]

/-- Well-defined coefficient functional `R1Quot p → ZMod p` at any exponent `q < 1`. -/
def r1Coeff (p : ℕ) [Fact p.Prime] (q : ℚ) (hq : q < 1) (x : R1Quot p) : ZMod p :=
  Quotient.liftOn' x (fun f : R1Subring p => f.1.coeff q) (fun a b hab => by
    have hmem : a - b ∈ R1TruncIdeal p := (Submodule.quotientRel_def (R1TruncIdeal p)).mp hab
    have h0 := hmem q hq
    change (a.1 - b.1).coeff q = 0 at h0
    rw [HahnSeries.coeff_sub] at h0
    exact sub_eq_zero.mp h0)

theorem r1Coeff_mkR1 (p : ℕ) [Fact p.Prime] (q : ℚ) (hq : q < 1)
    {f : HSeries p} (hf : InR1 p f) :
    r1Coeff p q hq (mkR1 p f hf) = f.coeff q := rfl

theorem r1Coeff_add (p : ℕ) [Fact p.Prime] (q : ℚ) (hq : q < 1) (x y : R1Quot p) :
    r1Coeff p q hq (x + y) = r1Coeff p q hq x + r1Coeff p q hq y := by
  induction x using Quotient.inductionOn' with
  | h a =>
    induction y using Quotient.inductionOn' with
    | h b => exact HahnSeries.coeff_add

theorem r1Coeff_sub (p : ℕ) [Fact p.Prime] (q : ℚ) (hq : q < 1) (x y : R1Quot p) :
    r1Coeff p q hq (x - y) = r1Coeff p q hq x - r1Coeff p q hq y := by
  induction x using Quotient.inductionOn' with
  | h a =>
    induction y using Quotient.inductionOn' with
    | h b => exact HahnSeries.coeff_sub

theorem r1Coeff_zero (p : ℕ) [Fact p.Prime] (q : ℚ) (hq : q < 1) :
    r1Coeff p q hq 0 = 0 := HahnSeries.coeff_zero

private theorem poly_finset_sum_coeff {p : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (ZMod p)) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Formal power series truncation to a polynomial of degree `< M`. -/
def polyTrunc {p : ℕ} (F : ℕ → ZMod p) (M : ℕ) : Polynomial (ZMod p) :=
  ∑ j ∈ Finset.range M, Polynomial.C (F j) * Polynomial.X ^ j

theorem polyTrunc_coeff {p : ℕ} (F : ℕ → ZMod p) (M k : ℕ) :
    (polyTrunc F M).coeff k = if k < M then F k else 0 := by
  dsimp only [polyTrunc]
  rw [poly_finset_sum_coeff]
  by_cases hlt : k < M
  · rw [ite_eq_left hlt, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
  · rw [ite_eq_right hlt]
    apply Finset.sum_eq_zero; intro j hj
    have hne : k ≠ j := by have := Finset.mem_range.mp hj; omega
    simp [hne]

private theorem poly_pow_coeff_lt {p : ℕ} {P Q : Polynomial (ZMod p)} {m : ℕ}
    (hPQ : ∀ j < m, P.coeff j = Q.coeff j) (r : ℕ) :
    ∀ j < m, (P ^ r).coeff j = (Q ^ r).coeff j := by
  induction r with
  | zero => intro j _; simp
  | succ r ih =>
    intro j hj
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hxsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [ih x.1 (by omega), hPQ x.2 (by omega)]

private theorem poly_pow_coeff_eq_zero_of_zero_const {p : ℕ} {Q : Polynomial (ZMod p)}
    (hQ0 : Q.coeff 0 = 0) : ∀ (r j : ℕ), j < r → (Q ^ r).coeff j = 0 := by
  intro r; induction r with
  | zero => intro j hj; omega
  | succ r ih =>
    intro j hj
    rw [pow_succ, Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hxsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, hQ0, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

private theorem poly_comp_coeff_congr {p : ℕ} {P₁ P₂ Q₁ Q₂ : Polynomial (ZMod p)} {m : ℕ}
    (hQ10 : Q₁.coeff 0 = 0) (hQ20 : Q₂.coeff 0 = 0)
    (hP : ∀ j < m, P₁.coeff j = P₂.coeff j)
    (hQ : ∀ j < m, Q₁.coeff j = Q₂.coeff j) :
    ∀ k < m, (P₁.comp Q₁).coeff k = (P₂.comp Q₂).coeff k := by
  intro k hk
  have hcomp_eq (P Q : Polynomial (ZMod p)) (hQ0 : Q.coeff 0 = 0) :
      (P.comp Q).coeff k = ∑ j ∈ Finset.range m, P.coeff j * (Q ^ j).coeff k := by
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, poly_finset_sum_coeff]
    have hsupp_sub : P.support.filter (fun j => j < m) ⊆ Finset.range m := fun j hj =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    have h1 : (∑ j ∈ P.support, (Polynomial.C (P.coeff j) * Q ^ j).coeff k) =
        ∑ j ∈ P.support.filter (fun j => j < m), (Polynomial.C (P.coeff j) * Q ^ j).coeff k := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hnot
      have hge : m ≤ j := by
        by_contra hlt; exact hnot (Finset.mem_filter.mpr ⟨hj, not_le.mp hlt⟩)
      rw [Polynomial.coeff_C_mul, poly_pow_coeff_eq_zero_of_zero_const hQ0 j k (by omega), mul_zero]
    rw [h1]
    have h2 : ∑ j ∈ P.support.filter (fun j => j < m), (Polynomial.C (P.coeff j) * Q ^ j).coeff k =
        ∑ j ∈ Finset.range m, P.coeff j * (Q ^ j).coeff k := by
      trans (∑ j ∈ P.support.filter (fun j => j < m), P.coeff j * (Q ^ j).coeff k)
      · apply Finset.sum_congr rfl; intro j _; exact Polynomial.coeff_C_mul _
      · apply Finset.sum_subset hsupp_sub
        intro j hj hnot
        have hnot_supp : j ∉ P.support := fun hs =>
          hnot (Finset.mem_filter.mpr ⟨hs, Finset.mem_range.mp hj⟩)
        rw [Polynomial.notMem_support_iff.mp hnot_supp, zero_mul]
    exact h2
  rw [hcomp_eq P₁ Q₁ hQ10, hcomp_eq P₂ Q₂ hQ20]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hP j (Finset.mem_range.mp hj), poly_pow_coeff_lt hQ j k hk]

/-- Formal power series composition `(F ∘ G)(k)` for series with zero constant term. -/
def fpsComp {p : ℕ} (F G : ℕ → ZMod p) (k : ℕ) : ZMod p :=
  ((polyTrunc F (k + 1)).comp (polyTrunc G (k + 1))).coeff k

/-- Identity power series `idSeries(t) = t`. -/
def idSeries {p : ℕ} : ℕ → ZMod p := fun k => if k = 1 then 1 else 0

theorem fpsComp_eq_of_ge {p : ℕ} {F G : ℕ → ZMod p} (hG0 : G 0 = 0) {k M : ℕ} (hM : k < M) :
    fpsComp F G k = ((polyTrunc F M).comp (polyTrunc G M)).coeff k := by
  unfold fpsComp
  apply poly_comp_coeff_congr (m := k + 1)
  · rw [polyTrunc_coeff, ite_eq_left (by omega), hG0]
  · rw [polyTrunc_coeff, ite_eq_left (by omega), hG0]
  · intro j hj; rw [polyTrunc_coeff, polyTrunc_coeff, ite_eq_left hj, ite_eq_left (by omega)]
  · intro j hj; rw [polyTrunc_coeff, polyTrunc_coeff, ite_eq_left hj, ite_eq_left (by omega)]
  · omega

theorem fpsComp_zero {p : ℕ} {F G : ℕ → ZMod p} (hF0 : F 0 = 0) (_hG0 : G 0 = 0) :
    fpsComp F G 0 = 0 := by
  unfold fpsComp
  have hP : polyTrunc F 1 = 0 := by
    dsimp only [polyTrunc]; rw [Finset.sum_range_one, hF0, map_zero, zero_mul]
  rw [hP, Polynomial.zero_comp, Polynomial.coeff_zero]

theorem fpsComp_one {p : ℕ} {F G : ℕ → ZMod p} (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    fpsComp F G 1 = F 1 * G 1 := by
  unfold fpsComp
  have hP : polyTrunc F 2 = Polynomial.C (F 1) * Polynomial.X := by
    dsimp only [polyTrunc]; rw [Finset.sum_range_succ, Finset.sum_range_one, hF0]; simp
  have hQ : polyTrunc G 2 = Polynomial.C (G 1) * Polynomial.X := by
    dsimp only [polyTrunc]; rw [Finset.sum_range_succ, Finset.sum_range_one, hG0]; simp
  rw [hP, hQ, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul]
  simp

theorem fpsComp_id_left {p : ℕ} {G : ℕ → ZMod p} (hG0 : G 0 = 0) :
    fpsComp idSeries G = G := by
  funext k
  cases k with
  | zero => rw [fpsComp_zero (by simp [idSeries]) hG0, hG0]
  | succ k' =>
    unfold fpsComp
    have hP : polyTrunc (idSeries (p := p)) (k' + 2) = Polynomial.X := by
      ext j; rw [polyTrunc_coeff, Polynomial.coeff_X]
      dsimp only [idSeries]
      by_cases hj1 : j = 1
      · subst hj1; simp
      · simp [hj1, Ne.symm hj1]
    rw [hP, Polynomial.X_comp, polyTrunc_coeff, ite_eq_left (by omega)]

theorem fpsComp_id_right {p : ℕ} {F : ℕ → ZMod p} (hF0 : F 0 = 0) :
    fpsComp F idSeries = F := by
  funext k
  cases k with
  | zero => rw [fpsComp_zero hF0 (by simp [idSeries]), hF0]
  | succ k' =>
    unfold fpsComp
    have hQ : polyTrunc (idSeries (p := p)) (k' + 2) = Polynomial.X := by
      ext j; rw [polyTrunc_coeff, Polynomial.coeff_X]
      dsimp only [idSeries]
      by_cases hj1 : j = 1
      · subst hj1; simp
      · simp [hj1, Ne.symm hj1]
    rw [hQ, Polynomial.comp_X, polyTrunc_coeff, ite_eq_left (by omega)]

theorem fpsComp_assoc {p : ℕ} {F G H : ℕ → ZMod p} (hG0 : G 0 = 0) (hH0 : H 0 = 0) :
    fpsComp (fpsComp F G) H = fpsComp F (fpsComp G H) := by
  funext k
  let M : ℕ := k + 1
  have h1 : fpsComp (fpsComp F G) H k =
      ((polyTrunc (fpsComp F G) M).comp (polyTrunc H M)).coeff k := rfl
  have h2 : fpsComp F (fpsComp G H) k =
      ((polyTrunc F M).comp (polyTrunc (fpsComp G H) M)).coeff k := rfl
  rw [h1, h2]
  have hFG : ∀ j < M, (polyTrunc (fpsComp F G) M).coeff j =
      ((polyTrunc F M).comp (polyTrunc G M)).coeff j := by
    intro j hj
    rw [polyTrunc_coeff, ite_eq_left hj, fpsComp_eq_of_ge hG0 hj]
  have hGH : ∀ j < M, (polyTrunc (fpsComp G H) M).coeff j =
      ((polyTrunc G M).comp (polyTrunc H M)).coeff j := by
    intro j hj
    rw [polyTrunc_coeff, ite_eq_left hj, fpsComp_eq_of_ge hH0 hj]
  have hH_c0 : (polyTrunc H M).coeff 0 = 0 := by rw [polyTrunc_coeff, ite_eq_left (by omega), hH0]
  have hGH_c0 : (polyTrunc (fpsComp G H) M).coeff 0 = 0 := by
    rw [polyTrunc_coeff, ite_eq_left (by omega), fpsComp_zero hG0 hH0]
  have hGH'_c0 : ((polyTrunc G M).comp (polyTrunc H M)).coeff 0 = 0 := by
    rw [← hGH 0 (by omega)]; exact hGH_c0
  have hL := poly_comp_coeff_congr (m := M) hH_c0 hH_c0 hFG (fun _ _ => rfl) k (by omega)
  have hR := poly_comp_coeff_congr (P₁ := polyTrunc F M) (P₂ := polyTrunc F M) (m := M)
    hGH_c0 hGH'_c0 (fun _ _ => rfl) hGH k (by omega)
  rw [hL, hR, Polynomial.comp_assoc]

/-- Constructive compositional inverse `fpsInv F` of any Nottingham series `F` (`F 0 = 0, F 1 = 1`)
via well-founded recursion on `k : ℕ`. -/
def fpsInv {p : ℕ} (F : ℕ → ZMod p) (k : ℕ) : ZMod p :=
  WellFounded.fix Nat.lt_wfRel.wf (fun k rec =>
    if k = 0 then 0
    else if k = 1 then 1
    else
      -((polyTrunc F (k + 1)).comp
        (∑ j ∈ Finset.range k,
          Polynomial.C (if h : j < k then rec j h else 0) * Polynomial.X ^ j)).coeff k) k

theorem fpsInv_zero {p : ℕ} (F : ℕ → ZMod p) : fpsInv F 0 = 0 := by
  rw [fpsInv, WellFounded.fix_eq]; simp

theorem fpsInv_one {p : ℕ} (F : ℕ → ZMod p) : fpsInv F 1 = 1 := by
  rw [fpsInv, WellFounded.fix_eq]; simp

theorem fpsInv_ge_two {p : ℕ} (F : ℕ → ZMod p) {k : ℕ} (hk : 2 ≤ k) :
    fpsInv F k = -((polyTrunc F (k + 1)).comp (polyTrunc (fpsInv F) k)).coeff k := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  conv_lhs => rw [fpsInv, WellFounded.fix_eq]
  simp only [hk0, hk1, ↓reduceIte]
  apply congrArg (fun Q : Polynomial (ZMod p) => -((polyTrunc F (k + 1)).comp Q).coeff k)
  dsimp only [polyTrunc]
  apply Finset.sum_congr rfl
  intro j hj
  rw [dite_eq_left (Finset.mem_range.mp hj)]
  rfl

/-- Splitting identity: for `F 0 = 0, F 1 = 1, G 0 = 0` and `k ≥ 2`,
`fpsComp F G k = G k + ((polyTrunc F (k+1)).comp (polyTrunc G k)).coeff k`. -/
private theorem fpsComp_split_top {p : ℕ} {F G : ℕ → ZMod p}
    (hF0 : F 0 = 0) (hF1 : F 1 = 1) (hG0 : G 0 = 0) {k : ℕ} (hk : 2 ≤ k) :
    fpsComp F G k = G k + ((polyTrunc F (k + 1)).comp (polyTrunc G k)).coeff k := by
  unfold fpsComp
  let Q0 : Polynomial (ZMod p) := polyTrunc G k
  let Q1 : Polynomial (ZMod p) := polyTrunc G (k + 1)
  have hQ1_eq : Q1 = Q0 + Polynomial.C (G k) * Polynomial.X ^ k := by
    dsimp only [Q1, Q0, polyTrunc]; rw [Finset.sum_range_succ]
  have hQ0_0 : Q0.coeff 0 = 0 := by dsimp only [Q0]; rw [polyTrunc_coeff, ite_eq_left (by omega), hG0]
  have hQ1_0 : Q1.coeff 0 = 0 := by dsimp only [Q1]; rw [polyTrunc_coeff, ite_eq_left (by omega), hG0]
  -- Split `polyTrunc F (k + 1) = X + F_hi` where `F_hi = ∑ j ∈ Ico 2 (k + 1), C (F j) * X^j`!
  let F_hi : Polynomial (ZMod p) :=
    ∑ j ∈ Finset.Ico 2 (k + 1), Polynomial.C (F j) * Polynomial.X ^ j
  have hF_split : polyTrunc F (k + 1) = Polynomial.X + F_hi := by
    ext j
    rw [polyTrunc_coeff, Polynomial.coeff_add, Polynomial.coeff_X]
    dsimp only [F_hi]; rw [poly_finset_sum_coeff]
    by_cases hj0 : j = 0
    · subst hj0; simp [hF0]
    · by_cases hj1 : j = 1
      · subst hj1; simp [hF1, (by omega : 1 < k + 1)]
      · by_cases hjk : j < k + 1
        · rw [ite_eq_left hjk, ite_eq_right (Ne.symm hj1), zero_add, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [hij.symm]
          · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨by omega, hjk⟩) hnot
        · rw [ite_eq_right hjk, ite_eq_right (Ne.symm hj1), zero_add]
          symm; apply Finset.sum_eq_zero; intro i hi
          have hne : j ≠ i := by have := Finset.mem_Ico.mp hi; omega
          simp [hne]
  have hhi_eq : (F_hi.comp Q1).coeff k = (F_hi.comp Q0).coeff k := by
    dsimp only [F_hi]
    rw [Polynomial.sum_comp, Polynomial.sum_comp, poly_finset_sum_coeff,
      poly_finset_sum_coeff]
    apply Finset.sum_congr rfl; intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp,
      Polynomial.X_pow_comp, Polynomial.X_pow_comp, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    congr 1
    -- For `j ≥ 2`, `(Q1 ^ j).coeff k = (Q0 ^ j).coeff k` because `Q1 = Q0 + C(G k) * X^k` and `Q0.coeff 0 = 0`!
    have hpow_eq : ∀ m : ℕ, 2 ≤ m → (Q1 ^ m).coeff k = (Q0 ^ m).coeff k := by
      intro m hm
      have hQ_lt : ∀ i < k, Q1.coeff i = Q0.coeff i := fun i hi => by
        dsimp only [Q1, Q0]; rw [polyTrunc_coeff, polyTrunc_coeff, ite_eq_left (by omega), ite_eq_left hi]
      rw [show m = (m - 1) + 1 by omega, pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
      apply Finset.sum_congr rfl; intro x hx
      have hxsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 = 0
      · have h1 : (Q1 ^ (m - 1)).coeff 0 = 0 :=
          poly_pow_coeff_eq_zero_of_zero_const hQ1_0 (m - 1) 0 (by omega)
        have h2 : (Q0 ^ (m - 1)).coeff 0 = 0 :=
          poly_pow_coeff_eq_zero_of_zero_const hQ0_0 (m - 1) 0 (by omega)
        rw [hx1, h1, h2, zero_mul, zero_mul]
      · by_cases hx2 : x.2 = 0
        · rw [hx2, hQ1_0, hQ0_0, mul_zero, mul_zero]
        · rw [poly_pow_coeff_lt hQ_lt (m - 1) x.1 (by omega), hQ_lt x.2 (by omega)]
    exact hpow_eq j hj2
  rw [hF_split, Polynomial.add_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.X_comp,
    Polynomial.coeff_add, Polynomial.coeff_add, hhi_eq]
  have hQ0k : Q0.coeff k = 0 := by dsimp only [Q0]; rw [polyTrunc_coeff, ite_eq_right (lt_irrefl k)]
  have hQ1k : Q1.coeff k = G k := by dsimp only [Q1]; rw [polyTrunc_coeff, ite_eq_left (by omega)]
  rw [hQ0k, hQ1k, zero_add]

theorem fpsComp_fpsInv_right {p : ℕ} {F : ℕ → ZMod p} (hF0 : F 0 = 0) (hF1 : F 1 = 1) :
    fpsComp F (fpsInv F) = idSeries := by
  funext k
  match k with
  | 0 => rw [fpsComp_zero hF0 (fpsInv_zero F)]; simp [idSeries]
  | 1 => rw [fpsComp_one hF0 (fpsInv_zero F), hF1, fpsInv_one, mul_one]; simp [idSeries]
  | k + 2 =>
    rw [fpsComp_split_top hF0 hF1 (fpsInv_zero F) (by omega), fpsInv_ge_two F (by omega)]
    simp [idSeries]

theorem fpsComp_fpsInv_left {p : ℕ} {F : ℕ → ZMod p} (hF0 : F 0 = 0) (hF1 : F 1 = 1) :
    fpsComp (fpsInv F) F = idSeries := by
  let G := fpsInv F
  let H := fpsInv G
  have hG0 : G 0 = 0 := fpsInv_zero F
  have hG1 : G 1 = 1 := fpsInv_one F
  have hH0 : H 0 = 0 := fpsInv_zero G
  have hFG : fpsComp F G = idSeries := fpsComp_fpsInv_right hF0 hF1
  have hGH : fpsComp G H = idSeries := fpsComp_fpsInv_right hG0 hG1
  have hFH : F = H := calc
    F = fpsComp F idSeries := (fpsComp_id_right hF0).symm
    _ = fpsComp F (fpsComp G H) := by rw [hGH]
    _ = fpsComp (fpsComp F G) H := (fpsComp_assoc hG0 hH0).symm
    _ = fpsComp idSeries H := by rw [hFG]
    _ = H := fpsComp_id_left hH0
  change fpsComp G F = idSeries
  rw [hFH]
  exact hGH

/-- Evaluation homomorphism `Polynomial (ZMod p) →+* HSeries p` sending `X ↦ t^{1 / p^n}`. -/
def evalTpow (p : ℕ) [Fact p.Prime] (n : ℕ) : Polynomial (ZMod p) →+* HSeries p :=
  Polynomial.eval₂RingHom HahnSeries.C (tQ p (1 / (p : ℚ) ^ n))

private theorem evalTpow_apply (p : ℕ) [Fact p.Prime] (n : ℕ) (P : Polynomial (ZMod p)) :
    evalTpow p n P = Polynomial.eval₂ HahnSeries.C (tQ p (1 / (p : ℚ) ^ n)) P := rfl

private theorem evalTpow_C (p : ℕ) [Fact p.Prime] (n : ℕ) (c : ZMod p) :
    evalTpow p n (Polynomial.C c) = HahnSeries.single (0 : ℚ) c := by
  rw [evalTpow_apply, Polynomial.eval₂_C, HahnSeries.C_apply]

private theorem evalTpow_X (p : ℕ) [Fact p.Prime] (n : ℕ) :
    evalTpow p n Polynomial.X = tQ p (1 / (p : ℚ) ^ n) := by
  rw [evalTpow_apply, Polynomial.eval₂_X]

theorem evalTpow_inR1 (p : ℕ) [Fact p.Prime] (n : ℕ) (P : Polynomial (ZMod p)) :
    InR1 p (evalTpow p n P) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [evalTpow_apply, Polynomial.eval₂_eq_sum_range]
  apply inR1_sum; intro k _
  rw [HahnSeries.C_apply, HahnSeries.single_pow, nsmul_eq_mul, one_pow, HahnSeries.single_mul_single,
    zero_add, mul_one]
  exact inR1_single (mul_nonneg (Nat.cast_nonneg k) (div_nonneg zero_le_one (pow_nonneg hp_pos.le n)))
    (isZInvP_mul ⟨k, 0, by simp⟩ ⟨1, n, by simp⟩) (P.coeff k)

theorem evalTpow_coeff_div (p : ℕ) [Fact p.Prime] (n : ℕ) (P : Polynomial (ZMod p)) (k : ℕ) :
    (evalTpow p n P).coeff ((k : ℚ) / (p : ℚ) ^ n) = P.coeff k := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [evalTpow_apply, Polynomial.eval₂_eq_sum_range]
  rw [HahnSeries.coeff_sum]
  by_cases hlt : k < P.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · rw [HahnSeries.C_apply, HahnSeries.single_pow, nsmul_eq_mul, one_pow,
        HahnSeries.single_mul_single, zero_add, mul_one, mul_one_div, HahnSeries.coeff_single,
        ite_eq_left rfl]
    · intro j _ hjk
      rw [HahnSeries.C_apply, HahnSeries.single_pow, nsmul_eq_mul, one_pow,
        HahnSeries.single_mul_single, zero_add, mul_one, mul_one_div, HahnSeries.coeff_single,
        ite_eq_right]
      intro heq
      have h1 : (k : ℚ) = (j : ℚ) := by
        have hmul := congrArg (· * (p : ℚ) ^ n) heq
        rwa [div_mul_cancel₀ _ (pow_pos hp_pos n).ne',
          div_mul_cancel₀ _ (pow_pos hp_pos n).ne'] at hmul
      exact hjk (Nat.cast_injective h1).symm
    · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
  · have hP0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hP0]
    apply Finset.sum_eq_zero; intro j hj
    have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
    rw [HahnSeries.C_apply, HahnSeries.single_pow, nsmul_eq_mul, one_pow,
      HahnSeries.single_mul_single, zero_add, mul_one, mul_one_div, HahnSeries.coeff_single,
      ite_eq_right]
    intro heq
    have h1 : (k : ℚ) = (j : ℚ) := by
      have hmul := congrArg (· * (p : ℚ) ^ n) heq
      rwa [div_mul_cancel₀ _ (pow_pos hp_pos n).ne',
        div_mul_cancel₀ _ (pow_pos hp_pos n).ne'] at hmul
    exact hjk (Nat.cast_injective h1).symm

theorem evalTpow_support_subset (p : ℕ) [Fact p.Prime] (n : ℕ) (P : Polynomial (ZMod p))
    {q : ℚ} (hq : q ∈ (evalTpow p n P).support) :
    ∃ k : ℕ, q = (k : ℚ) / (p : ℚ) ^ n ∧ P.coeff k ≠ 0 := by
  rw [mem_supp, evalTpow_apply, Polynomial.eval₂_eq_sum_range,
    HahnSeries.coeff_sum] at hq
  obtain ⟨k, _, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  rw [HahnSeries.C_apply, HahnSeries.single_pow, nsmul_eq_mul, one_pow,
    HahnSeries.single_mul_single, zero_add, mul_one, mul_one_div, HahnSeries.coeff_single] at hkne
  split_ifs at hkne with heq
  · exact ⟨k, heq, hkne⟩
  · exact (hkne rfl).elim

/-- The $p^n$-th root image of $t$ under a Nottingham series $F$:
`nottRoot p F n = ∑_{j < p^n} F(j) t^{j / p^n} = evalTpow p n (polyTrunc F (p^n))`. -/
def nottRoot (p : ℕ) [Fact p.Prime] (F : ℕ → ZMod p) (n : ℕ) : HSeries p :=
  evalTpow p n (polyTrunc F (p ^ n))

theorem nottRoot_inR1 (p : ℕ) [Fact p.Prime] (F : ℕ → ZMod p) (n : ℕ) :
    InR1 p (nottRoot p F n) := evalTpow_inR1 p n _

theorem nottRoot_pow_p (p : ℕ) [Fact p.Prime] (F : ℕ → ZMod p) (n : ℕ) :
    TruncEq ((nottRoot p F (n + 1)) ^ p) (nottRoot p F n) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  intro q hq
  rw [hahn_coeff_pow_prime]
  by_cases hex : ∃ k : ℕ, q = (k : ℚ) / (p : ℚ) ^ n
  · obtain ⟨k, rfl⟩ := hex
    have hdiv : ((k : ℚ) / (p : ℚ) ^ n) / (p : ℚ) = (k : ℚ) / (p : ℚ) ^ (n + 1) := by
      rw [div_div, ← pow_succ]
    rw [hdiv, nottRoot, nottRoot, evalTpow_coeff_div, evalTpow_coeff_div, polyTrunc_coeff,
      polyTrunc_coeff]
    have hk_lt : k < p ^ n := by
      have h1 : (k : ℚ) < (p : ℚ) ^ n := (div_lt_one (pow_pos hp_pos n)).mp hq
      exact_mod_cast h1
    have hk_lt1 : k < p ^ (n + 1) := lt_of_lt_of_le hk_lt (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))
    rw [ite_eq_left hk_lt1, ite_eq_left hk_lt]
  · have h1 : (nottRoot p F n).coeff q = 0 := by
      by_contra hne
      obtain ⟨k, hkeq, _⟩ := evalTpow_support_subset p n _ (mem_supp.mpr hne)
      exact hex ⟨k, hkeq⟩
    have h2 : (nottRoot p F (n + 1)).coeff (q / (p : ℚ)) = 0 := by
      by_contra hne
      obtain ⟨k, hkeq, _⟩ := evalTpow_support_subset p (n + 1) _ (mem_supp.mpr hne)
      apply hex; refine ⟨k, ?_⟩
      have hmul := congrArg (· * (p : ℚ)) hkeq
      rw [div_mul_cancel₀ q hp_pos.ne', pow_succ, ← div_div, div_mul_cancel₀ _ hp_pos.ne'] at hmul
      exact hmul
    rw [h1, h2]

theorem nottRoot_pow_iter (p : ℕ) [Fact p.Prime] (F : ℕ → ZMod p) (n d : ℕ) :
    TruncEq ((nottRoot p F (n + d)) ^ (p ^ d)) (nottRoot p F n) := by
  induction d with
  | zero => simpa using truncEq_refl _
  | succ d ih =>
    have hrew : n + (d + 1) = (n + d) + 1 := by omega
    rw [hrew, pow_succ', pow_mul]
    have hstep := nottRoot_pow_p p F (n + d)
    have hpow := truncEq_pow_nonneg
      (fun q hq => ((inR1_pow (nottRoot_inR1 p F (n + d + 1)) p).1 q hq).1)
      (fun q hq => ((nottRoot_inR1 p F (n + d)).1 q hq).1) hstep (p ^ d)
    exact truncEq_trans hpow ih

theorem nottRoot_supp_ge (p : ℕ) [Fact p.Prime] {F : ℕ → ZMod p} (hF0 : F 0 = 0) (n : ℕ) :
    ∀ q ∈ (nottRoot p F n).support, (1 : ℚ) / (p : ℚ) ^ n ≤ q := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  intro q hq
  obtain ⟨k, rfl, hkne⟩ := evalTpow_support_subset p n _ hq
  rw [polyTrunc_coeff] at hkne
  split_ifs at hkne with hlt
  · have hk1 : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      subst hk0; exact hkne hF0
    have h1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
    exact div_le_div_of_nonneg_right h1 (pow_nonneg hp_pos.le n)
  · exact (hkne rfl).elim

/-- Any nonnegative `q ∈ ℤ[1/p]` has a natural representation `q = m / p^n`. -/
private theorem isZInvP_nonneg_nat {p : ℕ} [Fact p.Prime] {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP p q) :
    ∃ m n : ℕ, q = (m : ℚ) / (p : ℚ) ^ n := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨a, k, rfl⟩ := hqp
  have ha0 : (0 : ℤ) ≤ a := by
    have : (0 : ℚ) ≤ (a : ℚ) := by
      have hm := mul_nonneg hq0 (pow_nonneg hp_pos.le k)
      rwa [div_mul_cancel₀ _ (pow_pos hp_pos k).ne'] at hm
    exact_mod_cast this
  refine ⟨a.toNat, k, ?_⟩
  rw [show ((a.toNat : ℕ) : ℚ) = (a : ℚ) by exact_mod_cast Int.toNat_of_nonneg ha0]

/-- Image of a single monomial `t^q` (`q ∈ ℤ[1/p]_{≥ 0}`) in `R1Quot p` under Nottingham series `F`. -/
def nottMonom (p : ℕ) [Fact p.Prime] (F : ℕ → ZMod p) (q : ℚ) : R1Quot p := by
  classical
  exact if h : 0 ≤ q ∧ IsZInvP p q then
    let rep := isZInvP_nonneg_nat h.1 h.2
    (mkR1 p (nottRoot p F (Classical.choose (Classical.choose_spec rep)))
      (nottRoot_inR1 p F _)) ^ (Classical.choose rep)
  else 0

theorem nottMonom_eq_pow (p : ℕ) [Fact p.Prime] (F : ℕ → ZMod p) (m n : ℕ) :
    nottMonom p F ((m : ℚ) / (p : ℚ) ^ n) =
    (mkR1 p (nottRoot p F n) (nottRoot_inR1 p F n)) ^ m := by
  classical
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hcond : 0 ≤ (m : ℚ) / (p : ℚ) ^ n ∧ IsZInvP p ((m : ℚ) / (p : ℚ) ^ n) :=
    ⟨div_nonneg (Nat.cast_nonneg m) (pow_nonneg hp_pos.le n), ⟨m, n, by simp⟩⟩
  unfold nottMonom
  rw [dite_eq_left hcond]
  set m' := Classical.choose (isZInvP_nonneg_nat hcond.1 hcond.2)
  set n' := Classical.choose (Classical.choose_spec (isZInvP_nonneg_nat hcond.1 hcond.2))
  have heq : (m : ℚ) / (p : ℚ) ^ n = (m' : ℚ) / (p : ℚ) ^ n' :=
    Classical.choose_spec (Classical.choose_spec (isZInvP_nonneg_nat hcond.1 hcond.2))
  -- Put over common `max n n'`:
  have hreduce (a b d : ℕ) :
      (mkR1 p (nottRoot p F (b + d)) (nottRoot_inR1 p F (b + d))) ^ (a * p ^ d) =
      (mkR1 p (nottRoot p F b) (nottRoot_inR1 p F b)) ^ a := by
    rw [mul_comm, pow_mul, ← mkR1_pow]
    have htr := nottRoot_pow_iter p F b d
    rw [(mkR1_eq_iff p _ _).mpr htr]
  change (mkR1 p (nottRoot p F n') (nottRoot_inR1 p F n')) ^ m' =
    (mkR1 p (nottRoot p F n) (nottRoot_inR1 p F n)) ^ m
  rcases le_total n n' with hle | hle
  · obtain ⟨d, hd⟩ : ∃ d, n' = n + d := ⟨n' - n, by omega⟩
    have hm_eq : m' = m * p ^ d := by
      have h1 : (m : ℚ) * (p : ℚ) ^ (n + d) = (m' : ℚ) * (p : ℚ) ^ n :=
        (div_eq_div_iff (pow_pos hp_pos n).ne' (pow_pos hp_pos (n + d)).ne').mp (by rwa [← hd])
      rw [pow_add, ← mul_assoc] at h1
      have h2 : (m : ℚ) * (p : ℚ) ^ d = (m' : ℚ) := by
        have h3 : ((m : ℚ) * (p : ℚ) ^ d) * (p : ℚ) ^ n = (m' : ℚ) * (p : ℚ) ^ n := by linarith
        exact mul_right_cancel₀ (pow_pos hp_pos n).ne' h3
      exact_mod_cast h2.symm
    rw [hm_eq]
    have hmk_n : mkR1 p (nottRoot p F n') (nottRoot_inR1 p F n') =
        mkR1 p (nottRoot p F (n + d)) (nottRoot_inR1 p F (n + d)) :=
      (mkR1_eq_iff p _ _).mpr (by rw [hd]; exact truncEq_refl _)
    rw [hmk_n]
    exact hreduce m n d
  · obtain ⟨d, hd⟩ : ∃ d, n = n' + d := ⟨n - n', by omega⟩
    have hm_eq : m = m' * p ^ d := by
      have h1 : (m : ℚ) * (p : ℚ) ^ n' = (m' : ℚ) * (p : ℚ) ^ (n' + d) :=
        (div_eq_div_iff (pow_pos hp_pos (n' + d)).ne' (pow_pos hp_pos n').ne').mp (by rwa [← hd])
      rw [pow_add, ← mul_assoc] at h1
      have h2 : (m : ℚ) = (m' : ℚ) * (p : ℚ) ^ d := by
        have h3 : (m : ℚ) * (p : ℚ) ^ n' = ((m' : ℚ) * (p : ℚ) ^ d) * (p : ℚ) ^ n' := by linarith
        exact mul_right_cancel₀ (pow_pos hp_pos n').ne' h3
      exact_mod_cast h2
    rw [hm_eq]
    have hmk_n : mkR1 p (nottRoot p F n) (nottRoot_inR1 p F n) =
        mkR1 p (nottRoot p F (n' + d)) (nottRoot_inR1 p F (n' + d)) :=
      (mkR1_eq_iff p _ _).mpr (by rw [hd]; exact truncEq_refl _)
    rw [hmk_n]
    exact (hreduce m' n' d).symm

theorem nottMonom_zero (p : ℕ) [Fact p.Prime] (F : ℕ → ZMod p) :
    nottMonom p F 0 = 1 := by
  have h := nottMonom_eq_pow p F 0 0
  simpa using h

theorem nottMonom_add (p : ℕ) [Fact p.Prime] (F : ℕ → ZMod p) {q₁ q₂ : ℚ}
    (h10 : 0 ≤ q₁) (h1p : IsZInvP p q₁) (h20 : 0 ≤ q₂) (h2p : IsZInvP p q₂) :
    nottMonom p F (q₁ + q₂) = nottMonom p F q₁ * nottMonom p F q₂ := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨m₁, n₁, rfl⟩ := isZInvP_nonneg_nat h10 h1p
  obtain ⟨m₂, n₂, rfl⟩ := isZInvP_nonneg_nat h20 h2p
  let N := max n₁ n₂
  let M₁ := m₁ * p ^ (N - n₁)
  let M₂ := m₂ * p ^ (N - n₂)
  have hq1 : (m₁ : ℚ) / (p : ℚ) ^ n₁ = (M₁ : ℚ) / (p : ℚ) ^ N := by
    have hpow : (p : ℚ) ^ N = (p : ℚ) ^ n₁ * (p : ℚ) ^ (N - n₁) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_max_left n₁ n₂)]
    dsimp only [M₁]; push_cast; rw [hpow]
    field_simp [pow_ne_zero n₁ hp_pos.ne', pow_ne_zero (N - n₁) hp_pos.ne']
  have hq2 : (m₂ : ℚ) / (p : ℚ) ^ n₂ = (M₂ : ℚ) / (p : ℚ) ^ N := by
    have hpow : (p : ℚ) ^ N = (p : ℚ) ^ n₂ * (p : ℚ) ^ (N - n₂) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_max_right n₁ n₂)]
    dsimp only [M₂]; push_cast; rw [hpow]
    field_simp [pow_ne_zero n₂ hp_pos.ne', pow_ne_zero (N - n₂) hp_pos.ne']
  have hsum : (m₁ : ℚ) / (p : ℚ) ^ n₁ + (m₂ : ℚ) / (p : ℚ) ^ n₂ =
      ((M₁ + M₂ : ℕ) : ℚ) / (p : ℚ) ^ N := by
    rw [hq1, hq2]; push_cast; ring
  rw [hsum, hq1, hq2, nottMonom_eq_pow, nottMonom_eq_pow, nottMonom_eq_pow, pow_add]

theorem nottMonom_eq_zero_of_ge_one (p : ℕ) [Fact p.Prime] {F : ℕ → ZMod p} (hF0 : F 0 = 0)
    {q : ℚ} (hq1 : 1 ≤ q) : nottMonom p F q = 0 := by
  by_cases hcond : 0 ≤ q ∧ IsZInvP p q
  · obtain ⟨m, n, rfl⟩ := isZInvP_nonneg_nat hcond.1 hcond.2
    rw [nottMonom_eq_pow, ← mkR1_pow, ← mkR1_zero, mkR1_eq_iff]
    have hpow_ge : ∀ r : ℕ, ∀ x ∈ ((nottRoot p F n) ^ r).support, (r : ℚ) / (p : ℚ) ^ n ≤ x := by
      intro r; induction r with
      | zero =>
        intro x hx
        have h1 : (1 : HSeries p) = HahnSeries.single 0 1 := rfl
        rw [pow_zero, h1, mem_supp, HahnSeries.coeff_single] at hx
        split_ifs at hx with h
        · rw [h]; simp
        · exact (hx rfl).elim
      | succ r ihr =>
        intro x hx
        rw [pow_succ, mem_supp, HahnSeries.coeff_mul] at hx
        obtain ⟨y, hy, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        rw [Finset.mem_antidiagonal] at hy
        have h1 := ihr y.1 hy.1
        have h2 := nottRoot_supp_ge p hF0 n y.2 hy.2.1
        rw [← hy.2.2]; push_cast; linarith [add_div (r : ℚ) 1 ((p : ℚ) ^ n)]
    intro x hx
    rw [HahnSeries.coeff_zero]
    by_contra hne
    linarith [hpow_ge m x (mem_supp.mpr hne)]
  · classical
    unfold nottMonom
    rw [dite_eq_right hcond]

/-- Scalar embedding `ZMod p →+* R1Quot p`. -/
def mkScalar (p : ℕ) [Fact p.Prime] (c : ZMod p) : R1Quot p :=
  mkR1 p (HahnSeries.single (0 : ℚ) c) (inR1_single le_rfl (isZInvP_zero p) c)

theorem mkScalar_zero (p : ℕ) [Fact p.Prime] : mkScalar p 0 = 0 := by
  rw [mkScalar, ← mkR1_zero, mkR1_eq_iff, HahnSeries.single_eq_zero]
  exact truncEq_refl 0

theorem mkScalar_one (p : ℕ) [Fact p.Prime] : mkScalar p 1 = 1 := rfl

theorem mkScalar_add (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    mkScalar p (a + b) = mkScalar p a + mkScalar p b := by
  rw [mkScalar, mkScalar, mkScalar, ← mkR1_add, mkR1_eq_iff, HahnSeries.single_add]
  exact truncEq_refl _

theorem mkScalar_mul (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    mkScalar p (a * b) = mkScalar p a * mkScalar p b := by
  rw [mkScalar, mkScalar, mkScalar, ← mkR1_mul, mkR1_eq_iff, HahnSeries.single_mul_single, zero_add]
  exact truncEq_refl _

/-- Action of a Nottingham series `F` on `R1Subring p` landing in `R1Quot p`. -/
def nottEvalSub (p : ℕ) [Fact p.Prime] (F : ℕ → ZMod p) (f : R1Subring p) : R1Quot p := by
  classical
  exact ∑ q ∈ f.2.2.toFinset, mkScalar p (f.1.coeff q) * nottMonom p F q

theorem nottEvalSub_eq_sum_of_subset (p : ℕ) [Fact p.Prime] (F : ℕ → ZMod p) (f : R1Subring p)
    (S : Finset ℚ) (hS : ∀ q ∈ f.1.support, q ∈ S) :
    nottEvalSub p F f = ∑ q ∈ S, mkScalar p (f.1.coeff q) * nottMonom p F q := by
  classical
  unfold nottEvalSub
  apply Finset.sum_subset (fun q hq => hS q (f.2.2.mem_toFinset.mp hq))
  intro q _ hnot
  have h0 : f.1.coeff q = 0 := by
    by_contra hne; exact hnot (f.2.2.mem_toFinset.mpr (mem_supp.mpr hne))
  rw [h0, mkScalar_zero, zero_mul]

/-- The genuine ring endomorphism `nottHom p F : R1Quot p →+* R1Quot p` induced by any Nottingham
series `F` with `F 0 = 0`. -/
def nottHom (p : ℕ) [Fact p.Prime] (F : ℕ → ZMod p) (hF0 : F 0 = 0) : R1Quot p →+* R1Quot p :=
  Ideal.Quotient.lift (R1TruncIdeal p)
    { toFun := nottEvalSub p F
      map_one' := by
        have h1 : (1 : R1Subring p).1 = HahnSeries.single (0 : ℚ) (1 : ZMod p) := rfl
        rw [nottEvalSub_eq_sum_of_subset p F 1 {0} (fun q hq => by
          rw [h1, mem_supp, HahnSeries.coeff_single] at hq
          split_ifs at hq with h
          · exact Finset.mem_singleton.mpr h
          · exact (hq rfl).elim)]
        rw [Finset.sum_singleton, h1, HahnSeries.coeff_single_same, mkScalar_one, nottMonom_zero, one_mul]
      map_mul' := fun a b => by
        classical
        let Sa := a.2.2.toFinset
        let Sb := b.2.2.toFinset
        let Sab := (Sa ×ˢ Sb).image (fun x : ℚ × ℚ => x.1 + x.2)
        have hsub : ∀ q ∈ (a * b).1.support, q ∈ Sab := by
          intro q hq
          change q ∈ (a.1 * b.1).support at hq
          rw [mem_supp, HahnSeries.coeff_mul] at hq
          obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
          rw [Finset.mem_antidiagonal] at hx
          exact Finset.mem_image.mpr ⟨x, Finset.mem_product.mpr
            ⟨a.2.2.mem_toFinset.mpr hx.1, b.2.2.mem_toFinset.mpr hx.2.1⟩, hx.2.2⟩
        rw [nottEvalSub_eq_sum_of_subset p F (a * b) Sab hsub]
        unfold nottEvalSub
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        change _ = ∑ x ∈ Sa ×ˢ Sb,
          mkScalar p (a.1.coeff x.1) * nottMonom p F x.1 * (mkScalar p (b.1.coeff x.2) * nottMonom p F x.2)
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℚ × ℚ => x.1 + x.2) (t := Sab)
          (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)]
        apply Finset.sum_congr rfl
        intro q _
        have hcoeff : (a * b).1.coeff q =
            ∑ x ∈ (Sa ×ˢ Sb).filter (fun x => x.1 + x.2 = q), a.1.coeff x.1 * b.1.coeff x.2 := by
          change (a.1 * b.1).coeff q = _
          rw [HahnSeries.coeff_mul]
          apply Finset.sum_congr
          · ext x
            simp only [Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_product,
              Sa, Sb, Set.Finite.mem_toFinset]
            tauto
          · intro _ _; rfl
        rw [hcoeff]
        have hsc_sum : ∀ (t : Finset (ℚ × ℚ)) (g : ℚ × ℚ → ZMod p),
            mkScalar p (∑ x ∈ t, g x) = ∑ x ∈ t, mkScalar p (g x) := by
          intro t g; induction t using Finset.induction_on with
          | empty => simp [mkScalar_zero]
          | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, mkScalar_add, ih]
        rw [hsc_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x hx
        obtain ⟨hxprod, hsum⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hxprod
        have h1 := a.2.1 x.1 (a.2.2.mem_toFinset.mp hx1)
        have h2 := b.2.1 x.2 (b.2.2.mem_toFinset.mp hx2)
        rw [← hsum, mkScalar_mul, nottMonom_add p F h1.1 h1.2 h2.1 h2.2]
        ring
      map_zero' := by
        rw [nottEvalSub_eq_sum_of_subset p F 0 ∅ (fun q hq => by simp at hq)]
        simp
      map_add' := fun a b => by
        classical
        let S := a.2.2.toFinset ∪ b.2.2.toFinset
        rw [nottEvalSub_eq_sum_of_subset p F (a + b) S (fun q hq => by
              change q ∈ (a.1 + b.1).support at hq
              by_cases h1 : q ∈ a.1.support
              · exact Finset.mem_union_left _ (a.2.2.mem_toFinset.mpr h1)
              · have ha0 : a.1.coeff q = 0 := by simpa [mem_supp] using h1
                rw [mem_supp, HahnSeries.coeff_add, ha0, zero_add] at hq
                exact Finset.mem_union_right _ (b.2.2.mem_toFinset.mpr (mem_supp.mpr hq))),
            nottEvalSub_eq_sum_of_subset p F a S (fun q hq =>
              Finset.mem_union_left _ (a.2.2.mem_toFinset.mpr hq)),
            nottEvalSub_eq_sum_of_subset p F b S (fun q hq =>
              Finset.mem_union_right _ (b.2.2.mem_toFinset.mpr hq)),
            ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro q _
        change mkScalar p ((a.1 + b.1).coeff q) * nottMonom p F q = _
        rw [HahnSeries.coeff_add, mkScalar_add, add_mul] }
    (fun f hf => by
      classical
      unfold nottEvalSub
      apply Finset.sum_eq_zero; intro q hq
      have hne : f.1.coeff q ≠ 0 := mem_supp.mp (f.2.2.mem_toFinset.mp hq)
      have hge1 : 1 ≤ q := by
        by_contra hlt; exact hne (hf q (not_le.mp hlt))
      rw [nottMonom_eq_zero_of_ge_one p hF0 hge1, mul_zero])

theorem nottHom_mkR1_single (p : ℕ) [Fact p.Prime] {F : ℕ → ZMod p} (hF0 : F 0 = 0)
    {q : ℚ} (hq0 : 0 ≤ q) (hqp : IsZInvP p q) (c : ZMod p) :
    nottHom p F hF0 (mkR1 p (HahnSeries.single q c) (inR1_single hq0 hqp c)) =
    mkScalar p c * nottMonom p F q := by
  change nottEvalSub p F ⟨HahnSeries.single q c, inR1_single hq0 hqp c⟩ = _
  rw [nottEvalSub_eq_sum_of_subset p F _ {q} (fun x hx => by
    rw [mem_supp, HahnSeries.coeff_single] at hx
    split_ifs at hx with h
    · exact Finset.mem_singleton.mpr h
    · exact (hx rfl).elim)]
  rw [Finset.sum_singleton, HahnSeries.coeff_single_same]

theorem nottHom_mkScalar (p : ℕ) [Fact p.Prime] {F : ℕ → ZMod p} (hF0 : F 0 = 0) (c : ZMod p) :
    nottHom p F hF0 (mkScalar p c) = mkScalar p c := by
  change nottHom p F hF0 (mkR1 p (HahnSeries.single (0 : ℚ) c) (inR1_single le_rfl (isZInvP_zero p) c)) = _
  rw [nottHom_mkR1_single p hF0 le_rfl (isZInvP_zero p) c, nottMonom_zero, mul_one]

theorem nottHom_mkR1_tQ_div (p : ℕ) [Fact p.Prime] {F : ℕ → ZMod p} (hF0 : F 0 = 0) (n : ℕ) :
    nottHom p F hF0 (mkR1 p (tQ p (1 / (p : ℚ) ^ n))
      (inR1_single (div_nonneg zero_le_one (pow_nonneg (by exact_mod_cast (Fact.out : p.Prime).pos.le) n))
        ⟨1, n, by simp⟩ 1)) =
    mkR1 p (nottRoot p F n) (nottRoot_inR1 p F n) := by
  have h0 : 0 ≤ (1 : ℚ) / (p : ℚ) ^ n :=
    div_nonneg zero_le_one (pow_nonneg (by exact_mod_cast (Fact.out : p.Prime).pos.le) n)
  have hp : IsZInvP p ((1 : ℚ) / (p : ℚ) ^ n) := ⟨1, n, by simp⟩
  rw [nottHom_mkR1_single p hF0 h0 hp 1, mkScalar_one, one_mul]
  simpa using nottMonom_eq_pow p F 1 n

/-- Key ring-homomorphism extensionality: two ring homomorphisms `R1Quot p →+* R1Quot p` fixing
scalars and agreeing on every `t^{1 / p^n}` are equal! -/
theorem r1Quot_hom_ext (p : ℕ) [Fact p.Prime] (φ ψ : R1Quot p →+* R1Quot p)
    (hscal : ∀ c : ZMod p, φ (mkScalar p c) = ψ (mkScalar p c))
    (hroot : ∀ n : ℕ, φ (mkR1 p (tQ p (1 / (p : ℚ) ^ n))
        (inR1_single (div_nonneg zero_le_one (pow_nonneg (by exact_mod_cast (Fact.out : p.Prime).pos.le) n))
          ⟨1, n, by simp⟩ 1)) =
      ψ (mkR1 p (tQ p (1 / (p : ℚ) ^ n))
        (inR1_single (div_nonneg zero_le_one (pow_nonneg (by exact_mod_cast (Fact.out : p.Prime).pos.le) n))
          ⟨1, n, by simp⟩ 1))) :
    φ = ψ := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  ext f
  classical
  change φ (mkR1 p f.1 f.2) = ψ (mkR1 p f.1 f.2)
  have hf_eq : f.1 = ∑ q ∈ f.2.2.toFinset, HahnSeries.single q (f.1.coeff q) := by
    ext x; rw [HahnSeries.coeff_sum]
    by_cases hx : x ∈ f.1.support
    · rw [Finset.sum_eq_single x]
      · exact (HahnSeries.coeff_single_same x _).symm
      · intro q _ hqx; rw [HahnSeries.coeff_single, ite_eq_right hqx.symm]
      · intro hnot; exact absurd (f.2.2.mem_toFinset.mpr hx) hnot
    · have hx0 : f.1.coeff x = 0 := by simpa [mem_supp] using hx
      rw [hx0]; symm; apply Finset.sum_eq_zero; intro q hq
      rw [HahnSeries.coeff_single]; split_ifs with heq
      · subst heq; exact absurd (f.2.2.mem_toFinset.mp hq) hx
      · rfl
  have hmk : mkR1 p f.1 f.2 =
      ∑ q ∈ f.2.2.toFinset,
        if h : q ∈ f.2.2.toFinset then
          mkR1 p (HahnSeries.single q (f.1.coeff q))
            (inR1_single (f.2.1 q (f.2.2.mem_toFinset.mp h)).1 (f.2.1 q (f.2.2.mem_toFinset.mp h)).2 _)
        else 0 := by
    rw [← mkR1_sum]
    exact (mkR1_eq_iff p _ _).mpr (by rw [← hf_eq]; exact truncEq_refl _)
  rw [hmk, map_sum, map_sum]
  apply Finset.sum_congr rfl; intro q hq
  rw [dite_eq_left hq]
  have hq_mem := f.2.1 q (f.2.2.mem_toFinset.mp hq)
  obtain ⟨m, n, hqeq⟩ := isZInvP_nonneg_nat hq_mem.1 hq_mem.2
  have hsingle_eq : HahnSeries.single q (f.1.coeff q) =
      HahnSeries.single (0 : ℚ) (f.1.coeff q) * (tQ p (1 / (p : ℚ) ^ n)) ^ m := by
    rw [HahnSeries.single_pow, nsmul_eq_mul, one_pow, HahnSeries.single_mul_single, zero_add,
      mul_one, mul_one_div, ← hqeq]
  have ht_in : InR1 p (tQ p (1 / (p : ℚ) ^ n)) :=
    inR1_single (div_nonneg zero_le_one (pow_nonneg hp_pos.le n)) ⟨1, n, by simp⟩ 1
  have hmk_single : mkR1 p (HahnSeries.single q (f.1.coeff q)) (inR1_single hq_mem.1 hq_mem.2 _) =
      mkScalar p (f.1.coeff q) * (mkR1 p (tQ p (1 / (p : ℚ) ^ n)) ht_in) ^ m := by
    rw [← mkR1_pow, mkScalar, ← mkR1_mul]
    exact (mkR1_eq_iff p _ _).mpr (by rw [hsingle_eq]; exact truncEq_refl _)
  rw [hmk_single, map_mul, map_mul, map_pow, map_pow, hscal, hroot]

theorem nottHom_id (p : ℕ) [Fact p.Prime] :
    nottHom p idSeries (by simp [idSeries]) = RingHom.id (R1Quot p) := by
  apply r1Quot_hom_ext p
  · intro c; exact nottHom_mkScalar p _ c
  · intro n
    rw [nottHom_mkR1_tQ_div, RingHom.id_apply, mkR1_eq_iff]
    cases n with
    | zero =>
      intro q hq
      have h1 : (tQ p (1 / (p : ℚ) ^ 0)).coeff q = 0 := by
        rw [pow_zero, div_one, HahnSeries.coeff_single, ite_eq_right (by linarith)]
      have h0 : (nottRoot p idSeries 0).coeff q = 0 := by
        by_contra hne
        obtain ⟨k, _, hkne⟩ := evalTpow_support_subset p 0 _ (mem_supp.mpr hne)
        rw [polyTrunc_coeff] at hkne
        split_ifs at hkne with hlt
        · have hk0 : k = 0 := by rw [pow_zero] at hlt; omega
          subst hk0; exact hkne (by simp [idSeries])
        · exact hkne rfl
      rw [h0, h1]
    | succ n' =>
      have hp1 : 1 < p ^ (n' + 1) := by
        have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
        calc 1 < 2 := by omega
          _ ≤ p := hp2
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (n' + 1) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
      have hP : polyTrunc (idSeries (p := p)) (p ^ (n' + 1)) = Polynomial.X := by
        ext j; rw [polyTrunc_coeff, Polynomial.coeff_X]
        dsimp only [idSeries]
        by_cases hj1 : j = 1
        · subst hj1; simp [hp1]
        · simp [hj1, Ne.symm hj1]
      have heq : nottRoot p idSeries (n' + 1) = tQ p (1 / (p : ℚ) ^ (n' + 1)) := by
        dsimp only [nottRoot]; rw [hP, evalTpow]; simp
      rw [heq]; exact truncEq_refl _

/-- Functoriality of Nottingham homomorphisms: `nottHom G ∘ nottHom F = nottHom (fpsComp F G)`. -/
theorem nottHom_comp (p : ℕ) [Fact p.Prime] {F G : ℕ → ZMod p} (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    (nottHom p G hG0).comp (nottHom p F hF0) = nottHom p (fpsComp F G) (fpsComp_zero hF0 hG0) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply r1Quot_hom_ext p
  · intro c
    simp only [RingHom.comp_apply, nottHom_mkScalar]
  · intro n
    simp only [RingHom.comp_apply, nottHom_mkR1_tQ_div]
    -- Compute `nottHom G (mkR1 (evalTpow p n (polyTrunc F (p^n))))`!
    let PF := polyTrunc F (p ^ n)
    let PG := polyTrunc G (p ^ n)
    have hcomp_eval :
        nottHom p G hG0 (mkR1 p (nottRoot p F n) (nottRoot_inR1 p F n)) =
        mkR1 p (evalTpow p n (PF.comp PG)) (evalTpow_inR1 p n _) := by
      -- Express `nottRoot p F n = ∑ j ∈ range (p^n), single (j / p^n) (F j)`!
      have hroot_sum : nottRoot p F n =
          ∑ j ∈ Finset.range (p ^ n), HahnSeries.single ((j : ℚ) / (p : ℚ) ^ n) (F j) := by
        dsimp only [nottRoot, polyTrunc]
        rw [map_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [map_mul, map_pow, evalTpow_C, evalTpow_X,
          HahnSeries.single_pow, nsmul_eq_mul, one_pow,
          HahnSeries.single_mul_single, zero_add, mul_one, mul_one_div]
      have hterm_in (j : ℕ) : InR1 p (HahnSeries.single ((j : ℚ) / (p : ℚ) ^ n) (F j)) :=
        inR1_single (div_nonneg (Nat.cast_nonneg j) (pow_nonneg hp_pos.le n)) ⟨j, n, by simp⟩ (F j)
      have hmk_sum : mkR1 p (nottRoot p F n) (nottRoot_inR1 p F n) =
          ∑ j ∈ Finset.range (p ^ n),
            mkR1 p (HahnSeries.single ((j : ℚ) / (p : ℚ) ^ n) (F j)) (hterm_in j) := by
        have h1 := mkR1_sum p (Finset.range (p ^ n))
          (fun j => HahnSeries.single ((j : ℚ) / (p : ℚ) ^ n) (F j)) (fun j _ => hterm_in j)
        have h2 : mkR1 p (nottRoot p F n) (nottRoot_inR1 p F n) =
            mkR1 p (∑ j ∈ Finset.range (p ^ n), HahnSeries.single ((j : ℚ) / (p : ℚ) ^ n) (F j))
              (inR1_sum _ _ fun j _ => hterm_in j) :=
          (mkR1_eq_iff p _ _).mpr (by rw [hroot_sum]; exact truncEq_refl _)
        rw [h2, h1]
        apply Finset.sum_congr rfl; intro j hj; rw [dite_eq_left hj]
      rw [hmk_sum, map_sum]
      have hrhs : evalTpow p n (PF.comp PG) =
          ∑ j ∈ Finset.range (p ^ n),
            HahnSeries.single (0 : ℚ) (F j) * (nottRoot p G n) ^ j := by
        dsimp only [PF, polyTrunc]
        rw [Polynomial.sum_comp, map_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, map_mul, map_pow, evalTpow_C]
        rfl
      have hrhs_in (j : ℕ) : InR1 p (HahnSeries.single (0 : ℚ) (F j) * (nottRoot p G n) ^ j) :=
        inR1_mul (inR1_single le_rfl (isZInvP_zero p) (F j)) (inR1_pow (nottRoot_inR1 p G n) j)
      have hmk_rhs : mkR1 p (evalTpow p n (PF.comp PG)) (evalTpow_inR1 p n _) =
          ∑ j ∈ Finset.range (p ^ n),
            mkScalar p (F j) * (mkR1 p (nottRoot p G n) (nottRoot_inR1 p G n)) ^ j := by
        have h1 := mkR1_sum p (Finset.range (p ^ n))
          (fun j => HahnSeries.single (0 : ℚ) (F j) * (nottRoot p G n) ^ j) (fun j _ => hrhs_in j)
        have h2 : mkR1 p (evalTpow p n (PF.comp PG)) (evalTpow_inR1 p n _) =
            mkR1 p (∑ j ∈ Finset.range (p ^ n), HahnSeries.single (0 : ℚ) (F j) * (nottRoot p G n) ^ j)
              (inR1_sum _ _ fun j _ => hrhs_in j) :=
          (mkR1_eq_iff p _ _).mpr (by rw [hrhs]; exact truncEq_refl _)
        rw [h2, h1]
        apply Finset.sum_congr rfl; intro j hj
        rw [dite_eq_left hj,
          mkR1_mul p (inR1_single le_rfl (isZInvP_zero p) (F j)) (inR1_pow (nottRoot_inR1 p G n) j),
          mkR1_pow]; rfl
      rw [hmk_rhs]
      apply Finset.sum_congr rfl; intro j _
      rw [nottHom_mkR1_single p hG0 (div_nonneg (Nat.cast_nonneg j) (pow_nonneg hp_pos.le n))
        ⟨j, n, by simp⟩ (F j), nottMonom_eq_pow]
    rw [hcomp_eval, mkR1_eq_iff]
    intro q hq
    by_cases hex : ∃ k : ℕ, q = (k : ℚ) / (p : ℚ) ^ n
    · obtain ⟨k, rfl⟩ := hex
      have hk_lt : k < p ^ n := by
        have h1 : (k : ℚ) < (p : ℚ) ^ n := (div_lt_one (pow_pos hp_pos n)).mp hq
        exact_mod_cast h1
      rw [nottRoot, evalTpow_coeff_div, evalTpow_coeff_div, polyTrunc_coeff, ite_eq_left hk_lt]
      exact (fpsComp_eq_of_ge hG0 hk_lt).symm
    · have h1 : (evalTpow p n (PF.comp PG)).coeff q = 0 := by
        by_contra hne
        obtain ⟨k, hkeq, _⟩ := evalTpow_support_subset p n _ (mem_supp.mpr hne)
        exact hex ⟨k, hkeq⟩
      have h2 : (nottRoot p (fpsComp F G) n).coeff q = 0 := by
        by_contra hne
        obtain ⟨k, hkeq, _⟩ := evalTpow_support_subset p n _ (mem_supp.mpr hne)
        exact hex ⟨k, hkeq⟩
      rw [h1, h2]

private theorem nottHom_congr (p : ℕ) [Fact p.Prime] {F G : ℕ → ZMod p}
    (hFG : F = G) (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    nottHom p F hF0 = nottHom p G hG0 := by
  subst hFG; rfl

/-- **PROBE A — GENUINE NOTTINGHAM AUTOMORPHISM `nottAut : R1Quot p ≃+* R1Quot p`:**
Every formal Nottingham power series $F(t) = t + c_2 t^2 + c_3 t^3 + \cdots \in \mathbb{F}_p[[t]]$
defines a genuine bijective ring automorphism of $R_1 = \mathbb{F}_p[t^{1/p^\infty}]/(t)$! -/
def nottAut (p : ℕ) [Fact p.Prime] (F : ℕ → ZMod p) (hF0 : F 0 = 0) (hF1 : F 1 = 1) :
    R1Quot p ≃+* R1Quot p where
  toFun := nottHom p F hF0
  invFun := nottHom p (fpsInv F) (fpsInv_zero F)
  left_inv := fun x => by
    have hcomp : (nottHom p (fpsInv F) (fpsInv_zero F)).comp (nottHom p F hF0) = RingHom.id (R1Quot p) := by
      rw [nottHom_comp]
      exact (nottHom_congr p (fpsComp_fpsInv_right hF0 hF1) _ (by simp [idSeries])).trans (nottHom_id p)
    exact congrArg (fun φ : R1Quot p →+* R1Quot p => φ x) hcomp
  right_inv := fun x => by
    have hcomp : (nottHom p F hF0).comp (nottHom p (fpsInv F) (fpsInv_zero F)) = RingHom.id (R1Quot p) := by
      rw [nottHom_comp]
      exact (nottHom_congr p (fpsComp_fpsInv_left hF0 hF1) _ (by simp [idSeries])).trans (nottHom_id p)
    exact congrArg (fun φ : R1Quot p →+* R1Quot p => φ x) hcomp
  map_mul' := (nottHom p F hF0).map_mul
  map_add' := (nottHom p F hF0).map_add

theorem nottAut_apply (p : ℕ) [Fact p.Prime] (F : ℕ → ZMod p) (hF0 : F 0 = 0) (hF1 : F 1 = 1)
    (x : R1Quot p) :
    nottAut p F hF0 hF1 x = nottHom p F hF0 x := rfl

/-- The congruence subgroup $G_N = \{t \cdot g(t^{p^N}) \in \mathbb{F}_p[[t]] : g(0) = 1\}$. -/
def InGN (p N : ℕ) (F : ℕ → ZMod p) : Prop :=
  F 0 = 0 ∧ F 1 = 1 ∧ ∀ j : ℕ, F j ≠ 0 → ∃ m : ℕ, j = 1 + m * p ^ N

/-- Helper: every monomial in `P^r` has exponent `≡ r (mod d)` when every monomial of `P` has exponent `≡ 1 (mod d)`. -/
private theorem poly_pow_mod_one {p : ℕ} (d : ℕ) {P : Polynomial (ZMod p)}
    (hP : ∀ j : ℕ, P.coeff j ≠ 0 → ∃ m : ℕ, j = 1 + m * d) :
    ∀ (r j : ℕ), (P ^ r).coeff j ≠ 0 → ∃ m : ℕ, j = r + m * d := by
  intro r; induction r with
  | zero =>
    intro j hj
    rw [pow_zero, Polynomial.coeff_one] at hj
    split_ifs at hj with hj0
    · exact ⟨0, by omega⟩
    · exact (hj rfl).elim
  | succ r ih =>
    intro j hj
    rw [pow_succ, Polynomial.coeff_mul] at hj
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    have hxsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    obtain ⟨m₁, hm₁⟩ := ih x.1 (left_ne_zero_of_mul hne)
    obtain ⟨m₂, hm₂⟩ := hP x.2 (right_ne_zero_of_mul hne)
    exact ⟨m₁ + m₂, by rw [← hxsum, hm₁, hm₂]; ring⟩

private theorem poly_comp_mod_one {p : ℕ} (d : ℕ) {P Q : Polynomial (ZMod p)}
    (hP : ∀ j : ℕ, P.coeff j ≠ 0 → ∃ m : ℕ, j = 1 + m * d)
    (hQ : ∀ j : ℕ, Q.coeff j ≠ 0 → ∃ m : ℕ, j = 1 + m * d) :
    ∀ k : ℕ, (P.comp Q).coeff k ≠ 0 → ∃ m : ℕ, k = 1 + m * d := by
  intro k hk
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, poly_finset_sum_coeff] at hk
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  rw [Polynomial.coeff_C_mul] at hne
  obtain ⟨m₁, hm₁⟩ := hP j (left_ne_zero_of_mul hne)
  obtain ⟨m₂, hm₂⟩ := poly_pow_mod_one d hQ j k (right_ne_zero_of_mul hne)
  exact ⟨m₁ + m₂, by rw [hm₂, hm₁]; ring⟩

theorem inGN_comp {p N : ℕ} {F G : ℕ → ZMod p} (hF : InGN p N F) (hG : InGN p N G) :
    InGN p N (fpsComp F G) := by
  refine ⟨fpsComp_zero hF.1 hG.1, by rw [fpsComp_one hF.1 hG.1, hF.2.1, hG.2.1, mul_one], ?_⟩
  intro k hk
  apply poly_comp_mod_one (p ^ N) (P := polyTrunc F (k + 1)) (Q := polyTrunc G (k + 1))
  · intro j hj; rw [polyTrunc_coeff] at hj; split_ifs at hj with hlt
    · exact hF.2.2 j hj
    · exact (hj rfl).elim
  · intro j hj; rw [polyTrunc_coeff] at hj; split_ifs at hj with hlt
    · exact hG.2.2 j hj
    · exact (hj rfl).elim
  · exact hk

theorem inGN_inv {p N : ℕ} {F : ℕ → ZMod p} (hF : InGN p N F) :
    InGN p N (fpsInv F) := by
  refine ⟨fpsInv_zero F, fpsInv_one F, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    match k with
    | 0 => exact absurd (fpsInv_zero F) hk
    | 1 => exact ⟨0, by omega⟩
    | k' + 2 =>
      rw [fpsInv_ge_two F (by omega), neg_ne_zero] at hk
      apply poly_comp_mod_one (p ^ N) (P := polyTrunc F (k' + 3)) (Q := polyTrunc (fpsInv F) (k' + 2))
      · intro j hj; rw [polyTrunc_coeff] at hj; split_ifs at hj with hlt
        · exact hF.2.2 j hj
        · exact (hj rfl).elim
      · intro j hj; rw [polyTrunc_coeff] at hj; split_ifs at hj with hlt
        · exact ih j hlt hj
        · exact (hj rfl).elim
      · exact hk

/-- Predicate saying `x ∈ R1Quot p` lies in the finite layer $\mathbb{F}_p[t^{1/p^N}]/(t)$. -/
def InLayer (p N : ℕ) [Fact p.Prime] (x : R1Quot p) : Prop :=
  ∃ f : HSeries p, ∃ hf : InR1 p f, mkR1 p f hf = x ∧
    ∀ q ∈ f.support, ∃ m : ℕ, q = (m : ℚ) / (p : ℚ) ^ N

/-- Every finite parameter tuple in `R1Quot p` lies inside some single finite layer `InLayer p N` with `N ≥ 1`. -/
theorem exists_layer_of_fin (p : ℕ) [Fact p.Prime] {r : ℕ} (params : Fin r → R1Quot p) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ i : Fin r, InLayer p N (params i) := by
  classical
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hex_one (x : R1Quot p) : ∃ N : ℕ, InLayer p N x := by
    induction x using Quotient.inductionOn' with
    | h f =>
      let S := f.2.2.toFinset
      let expOf : ℚ → ℕ := fun q =>
        if h : q ∈ S then
          Classical.choose (Classical.choose_spec (isZInvP_nonneg_nat
            (f.2.1 q (f.2.2.mem_toFinset.mp h)).1 (f.2.1 q (f.2.2.mem_toFinset.mp h)).2))
        else 0
      let N := S.sup expOf
      refine ⟨N, f.1, f.2, rfl, fun q hq => ?_⟩
      have hqS : q ∈ S := f.2.2.mem_toFinset.mpr hq
      let rep := isZInvP_nonneg_nat (f.2.1 q hq).1 (f.2.1 q hq).2
      let m := Classical.choose rep
      let n := Classical.choose (Classical.choose_spec rep)
      have hqeq : q = (m : ℚ) / (p : ℚ) ^ n := Classical.choose_spec (Classical.choose_spec rep)
      have hn_le : n ≤ N := by
        have h1 : expOf q = n := by dsimp only [expOf]; rw [dite_eq_left hqS]
        rw [← h1]; exact Finset.le_sup (f := expOf) hqS
      refine ⟨m * p ^ (N - n), ?_⟩
      have hpow : (p : ℚ) ^ N = (p : ℚ) ^ n * (p : ℚ) ^ (N - n) := by
        rw [← pow_add, Nat.add_sub_cancel' hn_le]
      rw [hqeq]; push_cast; rw [hpow]
      field_simp [pow_ne_zero n hp_pos.ne', pow_ne_zero (N - n) hp_pos.ne']
  let Nof : Fin r → ℕ := fun i => Classical.choose (hex_one (params i))
  let N : ℕ := max 1 (Finset.univ.sup Nof)
  refine ⟨N, le_max_left _ _, fun i => ?_⟩
  obtain ⟨f, hf, hmk, hsupp⟩ := Classical.choose_spec (hex_one (params i))
  have hle : Nof i ≤ N := le_trans (Finset.le_sup (f := Nof) (Finset.mem_univ i)) (le_max_right _ _)
  refine ⟨f, hf, hmk, fun q hq => ?_⟩
  obtain ⟨m, rfl⟩ := hsupp q hq
  refine ⟨m * p ^ (N - Nof i), ?_⟩
  have hpow : (p : ℚ) ^ N = (p : ℚ) ^ (Nof i) * (p : ℚ) ^ (N - Nof i) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  push_cast; rw [hpow]
  change (m : ℚ) / (p : ℚ) ^ Nof i = (m : ℚ) * (p : ℚ) ^ (N - Nof i) / ((p : ℚ) ^ Nof i * (p : ℚ) ^ (N - Nof i))
  field_simp [pow_ne_zero (Nof i) hp_pos.ne', pow_ne_zero (N - Nof i) hp_pos.ne']

/-- **PROBE A — THEOREM 1A (Pointwise Layer Stabilizer):**
For every $N \ge 1$ and every $F \in G_N$, `nottAut p F` fixes EVERY element of the finite layer
$\mathbb{F}_p[t^{1/p^N}]/(t)$ pointwise! -/
theorem nottAut_fixes_layer (p : ℕ) [Fact p.Prime] {N : ℕ} (hN : 1 ≤ N)
    {F : ℕ → ZMod p} (hF : InGN p N F) {x : R1Quot p} (hx : InLayer p N x) :
    nottAut p F hF.1 hF.2.1 x = x := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpN_gt1 : 1 < p ^ N := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 1 < 2 := by omega
      _ ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ N := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hN
  have hrootN : nottRoot p F N = tQ p (1 / (p : ℚ) ^ N) := by
    have hP : polyTrunc F (p ^ N) = Polynomial.X := by
      ext j; rw [polyTrunc_coeff, Polynomial.coeff_X]
      by_cases hj1 : j = 1
      · subst hj1; simp [hpN_gt1, hF.2.1]
      · rw [ite_eq_right (Ne.symm hj1)]
        split_ifs with hlt
        · by_contra hne
          obtain ⟨m, hm⟩ := hF.2.2 j hne
          have hm0 : m = 0 := by
            by_contra hmne
            have h1 : 1 ≤ m := Nat.pos_of_ne_zero hmne
            have h2 : p ^ N ≤ m * p ^ N := Nat.le_mul_of_pos_left (p ^ N) h1
            omega
          subst hm0; simp at hm; omega
        · rfl
    dsimp only [nottRoot]; rw [hP, evalTpow_X]
  obtain ⟨f, hf, rfl, hsupp⟩ := hx
  rw [nottAut_apply]
  change nottEvalSub p F ⟨f, hf⟩ = mkR1 p f hf
  classical
  have hf_eq : f = ∑ q ∈ hf.2.toFinset, HahnSeries.single q (f.coeff q) := by
    ext y; rw [HahnSeries.coeff_sum]
    by_cases hy : y ∈ f.support
    · rw [Finset.sum_eq_single y]
      · exact (HahnSeries.coeff_single_same y _).symm
      · intro q _ hqy; rw [HahnSeries.coeff_single, ite_eq_right hqy.symm]
      · intro hnot; exact absurd (hf.2.mem_toFinset.mpr hy) hnot
    · have hy0 : f.coeff y = 0 := by simpa [mem_supp] using hy
      rw [hy0]; symm; apply Finset.sum_eq_zero; intro q hq
      rw [HahnSeries.coeff_single]; split_ifs with heq
      · subst heq; exact absurd (hf.2.mem_toFinset.mp hq) hy
      · rfl
  have hmk : mkR1 p f hf =
      ∑ q ∈ hf.2.toFinset,
        if h : q ∈ hf.2.toFinset then
          mkR1 p (HahnSeries.single q (f.coeff q))
            (inR1_single (hf.1 q (hf.2.mem_toFinset.mp h)).1 (hf.1 q (hf.2.mem_toFinset.mp h)).2 _)
        else 0 := by
    rw [← mkR1_sum]
    exact (mkR1_eq_iff p _ _).mpr (by rw [← hf_eq]; exact truncEq_refl _)
  rw [hmk]; unfold nottEvalSub
  apply Finset.sum_congr rfl; intro q hq
  rw [dite_eq_left hq]
  obtain ⟨m, hqeq⟩ := hsupp q (hf.2.mem_toFinset.mp hq)
  have hnm : nottMonom p F q = (mkR1 p (nottRoot p F N) (nottRoot_inR1 p F N)) ^ m := by
    rw [hqeq, nottMonom_eq_pow]
  rw [hnm]
  have ht_in : InR1 p (tQ p (1 / (p : ℚ) ^ N)) :=
    inR1_single (div_nonneg zero_le_one (pow_nonneg hp_pos.le N)) ⟨1, N, by simp⟩ 1
  have hmk_root : mkR1 p (nottRoot p F N) (nottRoot_inR1 p F N) =
      mkR1 p (tQ p (1 / (p : ℚ) ^ N)) ht_in :=
    (mkR1_eq_iff p _ _).mpr (by rw [hrootN]; exact truncEq_refl _)
  rw [hmk_root, ← mkR1_pow, mkScalar, ← mkR1_mul, mkR1_eq_iff]
  rw [HahnSeries.single_pow, nsmul_eq_mul, one_pow, HahnSeries.single_mul_single, zero_add,
    mul_one, mul_one_div, ← hqeq]
  exact truncEq_refl _

/-- Exact leading exponent predicate on `R1Quot p`: `x` has leading exponent `a < 1` iff
`r1Coeff p a x ≠ 0` and `r1Coeff p q x = 0` for all `q < a`. -/
def HasLeadingVal (p : ℕ) [Fact p.Prime] (a : ℚ) (ha : a < 1) (x : R1Quot p) : Prop :=
  r1Coeff p a ha x ≠ 0 ∧ ∀ q : ℚ, (hq : q < a) → r1Coeff p q (lt_trans hq ha) x = 0

/-- **PROBE A — THEOREM 1B (Exact Valuation Preservation):**
Every Nottingham automorphism `nottAut p F` preserves exact leading exponents and leading
coefficients on `R1Quot p`! -/
theorem nottAut_preserves_leading (p : ℕ) [Fact p.Prime] {F : ℕ → ZMod p}
    (hF0 : F 0 = 0) (hF1 : F 1 = 1) {a : ℚ} (ha : a < 1) {x : R1Quot p}
    (hx : HasLeadingVal p a ha x) :
    HasLeadingVal p a ha (nottAut p F hF0 hF1 x) ∧
    r1Coeff p a ha (nottAut p F hF0 hF1 x) = r1Coeff p a ha x := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  -- First prove for any `q ∈ ℤ[1/p]_{≥ 0}` that `nottMonom p F q - mkR1 (tQ q)` has support strictly `> q`!
  have hmonom_lead (q : ℚ) (hq0 : 0 ≤ q) (hqp : IsZInvP p q) :
      (∀ y : ℚ, (hy : y < 1) → y < q → r1Coeff p y hy (nottMonom p F q) = 0) ∧
      (∀ (hq1 : q < 1), r1Coeff p q hq1 (nottMonom p F q) = 1) := by
    obtain ⟨m, n, rfl⟩ := isZInvP_nonneg_nat hq0 hqp
    rw [nottMonom_eq_pow, ← mkR1_pow]
    have hpow_ge : ∀ r : ℕ, ∀ y ∈ ((nottRoot p F n) ^ r).support, (r : ℚ) / (p : ℚ) ^ n ≤ y := by
      intro r; induction r with
      | zero =>
        intro y hy
        have h1 : (1 : HSeries p) = HahnSeries.single 0 1 := rfl
        rw [pow_zero, h1, mem_supp, HahnSeries.coeff_single] at hy
        split_ifs at hy with h
        · rw [h]; simp
        · exact (hy rfl).elim
      | succ r ihr =>
        intro y hy
        rw [pow_succ, mem_supp, HahnSeries.coeff_mul] at hy
        obtain ⟨z, hz, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
        rw [Finset.mem_antidiagonal] at hz
        have h1 := ihr z.1 hz.1
        have h2 := nottRoot_supp_ge p hF0 n z.2 hz.2.1
        rw [← hz.2.2]; push_cast; linarith [add_div (r : ℚ) 1 ((p : ℚ) ^ n)]
    refine ⟨fun y hy hlt => ?_, fun hq1 => ?_⟩
    · rw [r1Coeff_mkR1]
      by_contra hne
      linarith [hpow_ge m y (mem_supp.mpr hne)]
    · rw [r1Coeff_mkR1]
      have hn_pos : 0 < n ∨ m = 0 := by
        rcases eq_or_ne m 0 with rfl | hm
        · exact Or.inr rfl
        · left; by_contra h0; have hn0 : n = 0 := by omega
          subst hn0; rw [pow_zero, div_one] at hq1
          have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hm
          linarith
      rcases hn_pos with hn_pos | rfl
      · have hp1 : 1 < p ^ n := by
          have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
          calc 1 < 2 := by omega
            _ ≤ p := hp2
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn_pos
        have hroot1 : (nottRoot p F n).coeff ((1 : ℚ) / (p : ℚ) ^ n) = 1 := by
          rw [nottRoot, show (1 : ℚ) / (p : ℚ) ^ n = ((1 : ℕ) : ℚ) / (p : ℚ) ^ n by simp,
            evalTpow_coeff_div, polyTrunc_coeff, ite_eq_left hp1, hF1]
        have hpow_lead : ∀ r : ℕ, ((nottRoot p F n) ^ r).coeff ((r : ℚ) / (p : ℚ) ^ n) = 1 := by
          intro r; induction r with
          | zero =>
            simp only [pow_zero, Nat.cast_zero, zero_div]
            change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff 0 = 1; simp
          | succ r ihr =>
            rw [pow_succ, HahnSeries.coeff_mul]
            rw [Finset.sum_eq_single ((r : ℚ) / (p : ℚ) ^ n, (1 : ℚ) / (p : ℚ) ^ n)]
            · rw [ihr, hroot1, mul_one]
            · intro z hz hne
              rw [Finset.mem_antidiagonal] at hz
              have h1 := hpow_ge r z.1 hz.1
              have h2 := nottRoot_supp_ge p hF0 n z.2 hz.2.1
              have hsum : (r : ℚ) / (p : ℚ) ^ n + 1 / (p : ℚ) ^ n = ((r + 1 : ℕ) : ℚ) / (p : ℚ) ^ n := by
                push_cast; ring
              exact absurd (Prod.ext (by linarith [hz.2.2, hsum]) (by linarith [hz.2.2, hsum])) hne
            · intro hnot
              exfalso; apply hnot
              rw [Finset.mem_antidiagonal]
              refine ⟨mem_supp.mpr (by rw [ihr]; exact one_ne_zero),
                mem_supp.mpr (by rw [hroot1]; exact one_ne_zero), by push_cast; ring⟩
        exact hpow_lead m
      · simp only [pow_zero, Nat.cast_zero, zero_div]
        change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff 0 = 1; simp
  -- Lift to arbitrary `x = mkR1 p f hf`!
  induction x using Quotient.inductionOn' with
  | h f =>
    rw [nottAut_apply]
    change HasLeadingVal p a ha (nottEvalSub p F f) ∧
      r1Coeff p a ha (nottEvalSub p F f) = f.1.coeff a
    classical
    have hcoeff_sum : ∀ (S : Finset ℚ) (g : ℚ → R1Quot p) (y : ℚ) (hy : y < 1),
        r1Coeff p y hy (∑ q ∈ S, g q) = ∑ q ∈ S, r1Coeff p y hy (g q) := by
      intro S g y hy
      induction S using Finset.induction_on with
      | empty => simp [r1Coeff_zero]
      | insert q S hq ih => rw [Finset.sum_insert hq, Finset.sum_insert hq, r1Coeff_add, ih]
    have hsc_coeff (c : ZMod p) (z : R1Quot p) (y : ℚ) (hy : y < 1) :
        r1Coeff p y hy (mkScalar p c * z) = c * r1Coeff p y hy z := by
      induction z using Quotient.inductionOn' with
      | h g =>
        change (HahnSeries.single (0 : ℚ) c * g.1).coeff y = c * g.1.coeff y
        rw [HahnSeries.coeff_single_mul, sub_zero]
    have hfa_ne : f.1.coeff a ≠ 0 := hx.1
    have hf_ge : ∀ q ∈ f.1.support, q < 1 → a ≤ q := by
      intro q hq hq1
      by_contra hlt
      exact (mem_supp.mp hq) (hx.2 q (not_le.mp hlt))
    have hcoeff_eval (y : ℚ) (hy : y < 1) (hyle : y ≤ a) :
        r1Coeff p y hy (nottEvalSub p F f) = if y = a then f.1.coeff a else 0 := by
      unfold nottEvalSub
      rw [hcoeff_sum]
      by_cases hya : y = a
      · subst hya; rw [ite_eq_left rfl]
        rw [Finset.sum_eq_single y]
        · rw [hsc_coeff, (hmonom_lead y (f.2.1 y (mem_supp.mpr hfa_ne)).1 (f.2.1 y (mem_supp.mpr hfa_ne)).2).2 hy, mul_one]
        · intro q hq hqy
          rw [hsc_coeff]
          have hqm := f.2.2.mem_toFinset.mp hq
          by_cases hq1 : q < 1
          · have hge := hf_ge q hqm hq1
            have hlt : y < q := lt_of_le_of_ne hge (Ne.symm hqy)
            rw [(hmonom_lead q (f.2.1 q hqm).1 (f.2.1 q hqm).2).1 y hy hlt, mul_zero]
          · rw [nottMonom_eq_zero_of_ge_one p hF0 (not_lt.mp hq1), r1Coeff_zero, mul_zero]
        · intro hnot; exact absurd (f.2.2.mem_toFinset.mpr (mem_supp.mpr hfa_ne)) hnot
      · rw [ite_eq_right hya]
        apply Finset.sum_eq_zero; intro q hq
        rw [hsc_coeff]
        have hqm := f.2.2.mem_toFinset.mp hq
        by_cases hq1 : q < 1
        · have hge := hf_ge q hqm hq1
          have hlt : y < q := lt_of_lt_of_le (lt_of_le_of_ne hyle hya) hge
          rw [(hmonom_lead q (f.2.1 q hqm).1 (f.2.1 q hqm).2).1 y hy hlt, mul_zero]
        · rw [nottMonom_eq_zero_of_ge_one p hF0 (not_lt.mp hq1), r1Coeff_zero, mul_zero]
    have ha_eq : r1Coeff p a ha (nottEvalSub p F f) = f.1.coeff a := by
      simpa using hcoeff_eval a ha le_rfl
    refine ⟨⟨by rw [ha_eq]; exact hfa_ne, fun q hq => ?_⟩, ha_eq⟩
    have := hcoeff_eval q (lt_trans hq ha) hq.le
    rwa [ite_eq_right hq.ne] at this

/-- Reduced representation of any positive `q ∈ ℤ[1/p]`: `q = a / p^s` with `a ≥ 1` and
`s = 0 ∨ ¬ p ∣ a`! -/
private theorem isZInvP_pos_reduced {p : ℕ} [Fact p.Prime] {q : ℚ} (hq0 : 0 < q) (hqp : IsZInvP p q) :
    ∃ a s : ℕ, 1 ≤ a ∧ (s = 0 ∨ ¬ p ∣ a) ∧ q = (a : ℚ) / (p : ℚ) ^ s := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨m, n, hqeq⟩ := isZInvP_nonneg_nat hq0.le hqp
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := by omega
    subst hm0; simp at hqeq; linarith
  -- Strong induction on `n`: divide out `p` whenever `n > 0` and `p ∣ m`!
  have hind : ∀ n m : ℕ, 0 < m →
      ∃ a s : ℕ, 1 ≤ a ∧ (s = 0 ∨ ¬ p ∣ a) ∧ (m : ℚ) / (p : ℚ) ^ n = (a : ℚ) / (p : ℚ) ^ s := by
    intro n; induction n with
    | zero => intro m hm; exact ⟨m, 0, hm, Or.inl rfl, rfl⟩
    | succ n ih =>
      intro m hm
      by_cases hdvd : p ∣ m
      · obtain ⟨m', rfl⟩ := hdvd
        have hm' : 0 < m' := by
          by_contra h0; have : m' = 0 := by omega
          subst this; simp at hm
        obtain ⟨a, s, ha1, hred, heq⟩ := ih m' hm'
        refine ⟨a, s, ha1, hred, ?_⟩
        rw [← heq]; push_cast; rw [pow_succ']
        field_simp [hp_pos.ne', pow_ne_zero n hp_pos.ne']
      · exact ⟨m, n + 1, hm, Or.inr hdvd, rfl⟩
  obtain ⟨a, s, ha1, hred, heq⟩ := hind n m hm_pos
  exact ⟨a, s, ha1, hred, hqeq.trans heq⟩

/-- **The 5-Line Mod-$p$ Non-Cancellation Lemma (`nottAut_GN_first_shift_ne`):**
Let $N \ge 1$, $k \ge 1$, $H \in G_N$ with first nonzero shift $d = m_0 p^N$ ($1 \le m_0 \le p^k - 1$,
so $1 + d < p^{N+k}$ and $H(j) = 0$ for all $1 < j < 1 + d$, $H(1 + d) \ne 0$).
Then for EVERY $x \in R_1$ with leading exponent $1 / p^{N+k}$ (arbitrary finite support & unit tail!):
$$\mathrm{coeff}_{(1 + d) / p^{N+k}}\bigl(\sigma_H(x) - x\bigr) = \mathrm{coeff}_{1 / p^{N+k}}(x) \cdot H(1 + d) \ne 0!$$ -/
theorem nottAut_GN_first_shift_ne (p : ℕ) [Fact p.Prime] {N k m₀ : ℕ}
    (hN : 1 ≤ N) (hm₀_lo : 1 ≤ m₀) (hm₀_hi : m₀ < p ^ k)
    {H : ℕ → ZMod p} (hH : InGN p N H)
    (hH_zero : ∀ j : ℕ, 1 < j → j < 1 + m₀ * p ^ N → H j = 0)
    (hH_ne : H (1 + m₀ * p ^ N) ≠ 0)
    {x : R1Quot p}
    (hx : HasLeadingVal p (1 / (p : ℚ) ^ (N + k))
      (by
        have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
        have h1 : (1 : ℚ) < (p : ℚ) ^ (N + k) := by
          have : (2 : ℚ) ≤ (p : ℚ) ^ (N + k) := by
            calc (2 : ℚ) ≤ (p : ℚ) := hp2
              _ = (p : ℚ) ^ 1 := (pow_one _).symm
              _ ≤ (p : ℚ) ^ (N + k) := pow_le_pow_right₀ (by linarith) (by omega)
          linarith
        exact (div_lt_one (by linarith)).mpr h1) x) :
    nottAut p H hH.1 hH.2.1 x ≠ x := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2_nat : 2 ≤ p := (Fact.out : p.Prime).two_le
  set d : ℕ := m₀ * p ^ N
  have hd_pos : 1 ≤ d := Nat.mul_pos hm₀_lo (Nat.pos_of_ne_zero (pow_ne_zero N (Fact.out : p.Prime).ne_zero))
  have h1d_lt : 1 + d < p ^ (N + k) := by
    have hmul : (m₀ + 1) * p ^ N ≤ p ^ k * p ^ N := Nat.mul_le_mul_right (p ^ N) hm₀_hi
    have hpN1 : 1 < p ^ N := calc
      1 < 2 := by omega
      _ ≤ p := hp2_nat
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ N := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hN
    rw [pow_add, mul_comm (p ^ N) (p ^ k)]
    dsimp only [d]; nlinarith
  have htgt_lt1 : ((1 + d : ℕ) : ℚ) / (p : ℚ) ^ (N + k) < 1 := by
    rw [div_lt_one (pow_pos hp_pos (N + k))]
    exact_mod_cast h1d_lt
  have ha_lt1 : (1 : ℚ) / (p : ℚ) ^ (N + k) < 1 := by
    rw [div_lt_one (pow_pos hp_pos (N + k))]
    have h1 : 1 < p ^ (N + k) := by omega
    exact_mod_cast h1
  -- Show `r1Coeff p ((1 + d) / p^(N+k)) (nottAut H x - x) = r1Coeff p (1 / p^(N+k)) x * H (1 + d) ≠ 0`!
  -- First, for ANY `q = a / p^s` reduced with `q ≥ 1 / p^(N+k)` and `q ≠ 1 / p^(N+k)`,
  -- `(nottRoot H s)^a - tQ q` has ZERO coefficient at `(1 + d) / p^(N+k)`!
  have hdiff_zero (q : ℚ) (hq_gt : (1 : ℚ) / (p : ℚ) ^ (N + k) < q) (hqp : IsZInvP p q) :
      r1Coeff p (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ (N + k)) htgt_lt1
        (nottMonom p H q - mkR1 p (tQ p q) (inR1_single (by
          have : (0 : ℚ) < 1 / (p : ℚ) ^ (N + k) := div_pos one_pos (pow_pos hp_pos _); linarith) hqp 1)) = 0 := by
    have hq_pos : 0 < q := lt_trans (div_pos one_pos (pow_pos hp_pos _)) hq_gt
    obtain ⟨a, s, ha1, hred, rfl⟩ := isZInvP_pos_reduced hq_pos hqp
    rw [nottMonom_eq_pow, ← mkR1_pow]
    have hdiff_mk : mkR1 p ((nottRoot p H s) ^ a) (inR1_pow (nottRoot_inR1 p H s) a) -
        mkR1 p (tQ p ((a : ℚ) / (p : ℚ) ^ s))
          (inR1_single (div_nonneg (Nat.cast_nonneg a) (pow_nonneg hp_pos.le s)) ⟨a, s, by simp⟩ 1) =
        mkR1 p ((nottRoot p H s) ^ a - tQ p ((a : ℚ) / (p : ℚ) ^ s))
          (inR1_sub (inR1_pow (nottRoot_inR1 p H s) a)
            (inR1_single (div_nonneg (Nat.cast_nonneg a) (pow_nonneg hp_pos.le s)) ⟨a, s, by simp⟩ 1)) := rfl
    rw [hdiff_mk, r1Coeff_mkR1]
    -- Write `nottRoot H s = evalTpow p s P` where `P = polyTrunc H (p^s)`:
    let P : Polynomial (ZMod p) := polyTrunc H (p ^ s)
    -- Handle `s = 0` cleanly first! When `s = 0`, `a / p^0 = a ≥ 1`, so BOTH terms vanish `< 1`!
    rcases eq_or_ne s 0 with rfl | hs_ne
    · rw [HahnSeries.coeff_sub]
      have h1 : ((nottRoot p H 0) ^ a).coeff (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ (N + k)) = 0 := by
        have h0 : nottRoot p H 0 = 0 := by
          dsimp only [nottRoot, polyTrunc]
          rw [pow_zero, Finset.sum_range_one, hH.1, map_zero, zero_mul, map_zero]
        rw [h0, zero_pow (by omega), HahnSeries.coeff_zero]
      have h2 : (tQ p ((a : ℚ) / (p : ℚ) ^ 0)).coeff (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ (N + k)) = 0 := by
        rw [pow_zero, div_one, HahnSeries.coeff_single, ite_eq_right]
        have ha_ge1 : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha1
        linarith
      rw [h1, h2, sub_self]
    · -- Now `s ≥ 1`, so `1 < p ^ s` and `¬ p ∣ a`!
      have hp_ndvd_a : ¬ p ∣ a := hred.resolve_left hs_ne
      have h1_lt_ps : 1 < p ^ s := calc
        1 < 2 := by omega
        _ ≤ p := hp2_nat
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ s := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.pos_of_ne_zero hs_ne)
      have hP_sub_clean : ∀ j : ℕ, (P - Polynomial.X).coeff j ≠ 0 →
          ∃ r : ℕ, j = 1 + r ∧ p ^ N ∣ r ∧ d ≤ r := by
        intro j hj
        rw [Polynomial.coeff_sub, polyTrunc_coeff, Polynomial.coeff_X] at hj
        by_cases hj1 : j = 1
        · subst hj1; simp only [↓reduceIte, ite_eq_left h1_lt_ps, hH.2.1, sub_self] at hj
          exact (hj rfl).elim
        · rw [ite_eq_right (Ne.symm hj1), sub_zero] at hj
          split_ifs at hj with hlt
          · obtain ⟨m, hm⟩ := hH.2.2 j hj
            have hm_pos : 1 ≤ m := by
              by_contra h0; have hm0 : m = 0 := by omega
              subst hm0; simp at hm; omega
            have hge_d : d ≤ m * p ^ N := by
              by_contra hlt_d
              have h1 : 1 < j := by
                have : 1 ≤ m * p ^ N := Nat.mul_pos hm_pos (Nat.pos_of_ne_zero (pow_ne_zero N (Fact.out : p.Prime).ne_zero))
                omega
              exact hj (hH_zero j h1 (by omega))
            exact ⟨m * p ^ N, hm, dvd_mul_left (p ^ N) m, hge_d⟩
          · exact (hj rfl).elim
      have hP_all : ∀ j : ℕ, P.coeff j ≠ 0 → ∃ r : ℕ, j = 1 + r ∧ p ^ N ∣ r := by
        intro j hj; rw [polyTrunc_coeff] at hj; split_ifs at hj with hlt
        · obtain ⟨m, hm⟩ := hH.2.2 j hj; exact ⟨m * p ^ N, hm, dvd_mul_left _ _⟩
        · exact (hj rfl).elim
      -- Show every nonzero coefficient of `P^a - X^a` has degree `a + R` with `p^N ∣ R` and `d ≤ R`!
      have hPa_sub : ∀ m : ℕ, 1 ≤ m → ∀ j : ℕ, (P ^ m - Polynomial.X ^ m).coeff j ≠ 0 →
          ∃ R : ℕ, j = m + R ∧ p ^ N ∣ R ∧ d ≤ R := by
        intro m hm; induction m with
        | zero => omega
        | succ m ih =>
          rcases eq_or_ne m 0 with rfl | hm0
          · simpa using hP_sub_clean
          · intro j hj
            have hsplit : P ^ (m + 1) - Polynomial.X ^ (m + 1) =
                (P ^ m - Polynomial.X ^ m) * P + Polynomial.X ^ m * (P - Polynomial.X) := by
              rw [pow_succ, pow_succ]; ring
            rw [hsplit, Polynomial.coeff_add] at hj
            by_cases h1 : ((P ^ m - Polynomial.X ^ m) * P).coeff j ≠ 0
            · rw [Polynomial.coeff_mul] at h1
              obtain ⟨z, hz, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
              have hzsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
              obtain ⟨R₁, hR₁, hdvd1, hge1⟩ := ih (Nat.pos_of_ne_zero hm0) z.1 (left_ne_zero_of_mul hne)
              obtain ⟨R₂, hR₂, hdvd2⟩ := hP_all z.2 (right_ne_zero_of_mul hne)
              exact ⟨R₁ + R₂, by rw [← hzsum, hR₁, hR₂]; ring, dvd_add hdvd1 hdvd2, by omega⟩
            · push Not at h1; rw [h1, zero_add] at hj
              rw [Polynomial.coeff_X_pow_mul'] at hj
              split_ifs at hj with hjm
              · obtain ⟨r, hr, hdvd, hge⟩ := hP_sub_clean (j - m) hj
                exact ⟨r, by omega, hdvd, hge⟩
              · exact (hj rfl).elim
      -- Notice `(nottRoot H s)^a - tQ (a / p^s) = evalTpow p s (P^a - X^a)`!
      have heval_diff : (nottRoot p H s) ^ a - tQ p ((a : ℚ) / (p : ℚ) ^ s) =
          evalTpow p s (P ^ a - Polynomial.X ^ a) := by
        rw [map_sub, map_pow, map_pow]
        congr 1
        rw [evalTpow_X, HahnSeries.single_pow, nsmul_eq_mul, one_pow, mul_one_div]
      rw [heval_diff]
      by_contra hne
      obtain ⟨j, hj_eq, hj_ne⟩ := evalTpow_support_subset p s _ (mem_supp.mpr hne)
      obtain ⟨R, rfl, hRdvd, hRge⟩ := hPa_sub a ha1 j hj_ne
      -- Now we have `((1 + d) : ℚ) / p^(N+k) = ((a + R) : ℚ) / p^s`!
      -- Apply the 3-case mod-p contradiction!
      rcases lt_trichotomy s (N + k) with hlt | rfl | hgt
      · -- `s < N + k`: `(a + R) * p^(N + k - s) = 1 + d`, LHS `≡ 0 (mod p)`, RHS `≡ 1 (mod p)`!
        have hnat : (a + R) * p ^ (N + k - s) = 1 + d := by
          have h1 : ((1 + d : ℕ) : ℚ) * (p : ℚ) ^ s = ((a + R : ℕ) : ℚ) * (p : ℚ) ^ (N + k) :=
            (div_eq_div_iff (pow_pos hp_pos (N + k)).ne' (pow_pos hp_pos s).ne').mp hj_eq
          rw [show N + k = s + (N + k - s) by omega, pow_add] at h1
          have h2 : ((1 + d : ℕ) : ℚ) = ((a + R : ℕ) : ℚ) * (p : ℚ) ^ (N + k - s) := by
            have h3 : ((1 + d : ℕ) : ℚ) * (p : ℚ) ^ s =
                (((a + R : ℕ) : ℚ) * (p : ℚ) ^ (N + k - s)) * (p : ℚ) ^ s := by linarith
            exact mul_right_cancel₀ (pow_pos hp_pos s).ne' h3
          exact_mod_cast h2.symm
        have hp_dvd_lhs : p ∣ (a + R) * p ^ (N + k - s) :=
          dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) (a + R)
        rw [hnat] at hp_dvd_lhs
        have hp_dvd_d : p ∣ d := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m₀
        have hp_dvd_1 : p ∣ 1 := (Nat.dvd_add_iff_left hp_dvd_d).mpr hp_dvd_lhs
        exact (Fact.out : p.Prime).not_dvd_one hp_dvd_1
      · -- `s = N + k`: `a + R = 1 + d`, while `a / p^(N+k) > 1 / p^(N+k)` gives `a ≥ 2`, `R ≥ d`, contradiction!
        have ha_gt1 : 1 < a := by
          have h1 : (1 : ℚ) < (a : ℚ) := (div_lt_div_iff_of_pos_right (pow_pos hp_pos (N + k))).mp hq_gt
          exact_mod_cast h1
        have hnat : 1 + d = a + R := by
          have h1 := (div_eq_div_iff (pow_pos hp_pos (N + k)).ne' (pow_pos hp_pos (N + k)).ne').mp hj_eq
          have h2 := mul_right_cancel₀ (pow_pos hp_pos (N + k)).ne' h1
          exact_mod_cast h2
        omega
      · -- `s > N + k`: `(1 + d) * p^(s - (N + k)) = a + R`, so `p ∣ a + R` and `p ∣ R` gives `p ∣ a`, contradiction!
        have hnat : (1 + d) * p ^ (s - (N + k)) = a + R := by
          have h1 : ((1 + d : ℕ) : ℚ) * (p : ℚ) ^ s = ((a + R : ℕ) : ℚ) * (p : ℚ) ^ (N + k) :=
            (div_eq_div_iff (pow_pos hp_pos (N + k)).ne' (pow_pos hp_pos s).ne').mp hj_eq
          rw [show s = (N + k) + (s - (N + k)) by omega, pow_add] at h1
          have h2 : ((1 + d : ℕ) : ℚ) * (p : ℚ) ^ (s - (N + k)) = ((a + R : ℕ) : ℚ) := by
            have h3 : (((1 + d : ℕ) : ℚ) * (p : ℚ) ^ (s - (N + k))) * (p : ℚ) ^ (N + k) =
                ((a + R : ℕ) : ℚ) * (p : ℚ) ^ (N + k) := by linarith
            exact mul_right_cancel₀ (pow_pos hp_pos (N + k)).ne' h3
          exact_mod_cast h2
        have hp_dvd_rhs : p ∣ a + R := by
          rw [← hnat]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) (1 + d)
        have hp_dvd_R : p ∣ R := dvd_trans (dvd_pow_self p (by omega)) hRdvd
        have hp_dvd_a : p ∣ a := (Nat.dvd_add_iff_left hp_dvd_R).mpr hp_dvd_rhs
        exact hp_ndvd_a hp_dvd_a
  -- Now evaluate `r1Coeff p ((1 + d) / p^(N+k)) (nottAut H x - x)` on `x = mkR1 f`!
  induction x using Quotient.inductionOn' with
  | h f =>
    intro heq
    have hmk_q : Quotient.mk'' f = mkR1 p f.1 f.2 := rfl
    rw [hmk_q] at heq hx
    have h0 : r1Coeff p (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ (N + k)) htgt_lt1
        (nottAut p H hH.1 hH.2.1 (mkR1 p f.1 f.2) - mkR1 p f.1 f.2) = 0 := by
      rw [heq, sub_self, r1Coeff_zero]
    classical
    have hf_eq : f.1 = ∑ q ∈ f.2.2.toFinset, HahnSeries.single q (f.1.coeff q) := by
      ext y; rw [HahnSeries.coeff_sum]
      by_cases hy : y ∈ f.1.support
      · rw [Finset.sum_eq_single y]
        · exact (HahnSeries.coeff_single_same y _).symm
        · intro q _ hqy; rw [HahnSeries.coeff_single, ite_eq_right hqy.symm]
        · intro hnot; exact absurd (f.2.2.mem_toFinset.mpr hy) hnot
      · have hy0 : f.1.coeff y = 0 := by simpa [mem_supp] using hy
        rw [hy0]; symm; apply Finset.sum_eq_zero; intro q hq
        rw [HahnSeries.coeff_single]; split_ifs with heq'
        · subst heq'; exact absurd (f.2.2.mem_toFinset.mp hq) hy
        · rfl
    have hmk_f : mkR1 p f.1 f.2 =
        ∑ q ∈ f.2.2.toFinset,
          if h : q ∈ f.2.2.toFinset then
            mkScalar p (f.1.coeff q) *
              mkR1 p (tQ p q) (inR1_single (f.2.1 q (f.2.2.mem_toFinset.mp h)).1
                (f.2.1 q (f.2.2.mem_toFinset.mp h)).2 1)
          else 0 := by
      have h1 := mkR1_sum p f.2.2.toFinset (fun q => HahnSeries.single q (f.1.coeff q))
        (fun q hq => inR1_single (f.2.1 q (f.2.2.mem_toFinset.mp hq)).1
          (f.2.1 q (f.2.2.mem_toFinset.mp hq)).2 _)
      have h2 : mkR1 p f.1 f.2 = mkR1 p (∑ q ∈ f.2.2.toFinset, HahnSeries.single q (f.1.coeff q))
          (inR1_sum _ _ fun q hq => inR1_single (f.2.1 q (f.2.2.mem_toFinset.mp hq)).1
            (f.2.1 q (f.2.2.mem_toFinset.mp hq)).2 _) :=
        (mkR1_eq_iff p _ _).mpr (by rw [← hf_eq]; exact truncEq_refl _)
      rw [h2, h1]
      apply Finset.sum_congr rfl; intro q hq
      rw [dite_eq_left hq, dite_eq_left hq, mkScalar, ← mkR1_mul, mkR1_eq_iff]
      rw [HahnSeries.single_mul_single, zero_add, mul_one]; exact truncEq_refl _
    have hdiff_sum : nottAut p H hH.1 hH.2.1 (mkR1 p f.1 f.2) - mkR1 p f.1 f.2 =
        ∑ q ∈ f.2.2.toFinset,
          if h : q ∈ f.2.2.toFinset then
            mkScalar p (f.1.coeff q) *
              (nottMonom p H q - mkR1 p (tQ p q) (inR1_single (f.2.1 q (f.2.2.mem_toFinset.mp h)).1
                (f.2.1 q (f.2.2.mem_toFinset.mp h)).2 1))
          else 0 := by
      rw [nottAut_apply]
      change nottEvalSub p H f - mkR1 p f.1 f.2 = _
      unfold nottEvalSub
      rw [hmk_f, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro q hq
      rw [dite_eq_left hq, dite_eq_left hq, mul_sub]
    have hcoeff_sum : ∀ (S : Finset ℚ) (g : ℚ → R1Quot p),
        r1Coeff p (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ (N + k)) htgt_lt1 (∑ q ∈ S, g q) =
        ∑ q ∈ S, r1Coeff p (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ (N + k)) htgt_lt1 (g q) := by
      intro S g; induction S using Finset.induction_on with
      | empty => simp [r1Coeff_zero]
      | insert q S hq ih => rw [Finset.sum_insert hq, Finset.sum_insert hq, r1Coeff_add, ih]
    have hsc_coeff (c : ZMod p) (z : R1Quot p) :
        r1Coeff p (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ (N + k)) htgt_lt1 (mkScalar p c * z) =
        c * r1Coeff p (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ (N + k)) htgt_lt1 z := by
      induction z using Quotient.inductionOn' with
      | h g =>
        have hg_in : InR1 p g.1 := g.2
        have hg_mk : Quotient.mk'' g = mkR1 p g.1 hg_in := rfl
        rw [hg_mk, mkScalar, ← mkR1_mul, r1Coeff_mkR1, r1Coeff_mkR1,
          HahnSeries.coeff_single_mul, sub_zero]
    rw [hdiff_sum, hcoeff_sum] at h0
    have hfa_ne : f.1.coeff (1 / (p : ℚ) ^ (N + k)) ≠ 0 := hx.1
    rw [Finset.sum_eq_single ((1 : ℚ) / (p : ℚ) ^ (N + k))] at h0
    · rw [dite_eq_left (f.2.2.mem_toFinset.mpr (mem_supp.mpr hfa_ne)), hsc_coeff] at h0
      have hterm : r1Coeff p (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ (N + k)) htgt_lt1
          (nottMonom p H (1 / (p : ℚ) ^ (N + k)) -
            mkR1 p (tQ p (1 / (p : ℚ) ^ (N + k)))
              (inR1_single (div_nonneg zero_le_one (pow_nonneg hp_pos.le _)) ⟨1, N + k, by simp⟩ 1)) =
          H (1 + d) := by
        have hmon : nottMonom p H (1 / (p : ℚ) ^ (N + k)) =
            mkR1 p (nottRoot p H (N + k)) (nottRoot_inR1 p H (N + k)) := by
          simpa using nottMonom_eq_pow p H 1 (N + k)
        rw [hmon, r1Coeff_sub, r1Coeff_mkR1, r1Coeff_mkR1]
        rw [nottRoot, evalTpow_coeff_div, polyTrunc_coeff, ite_eq_left h1d_lt]
        have hne_exp : (((1 + d : ℕ) : ℚ) / (p : ℚ) ^ (N + k)) ≠ 1 / (p : ℚ) ^ (N + k) := by
          intro h1
          have h2 : ((1 + d : ℕ) : ℚ) = (1 : ℚ) := by
            have hmul := congrArg (· * (p : ℚ) ^ (N + k)) h1
            rwa [div_mul_cancel₀ _ (pow_pos hp_pos (N + k)).ne',
              div_mul_cancel₀ _ (pow_pos hp_pos (N + k)).ne'] at hmul
          have h3 : 1 + d = 1 := by exact_mod_cast h2
          omega
        rw [HahnSeries.coeff_single, ite_eq_right hne_exp, sub_zero]
      rw [hterm] at h0
      exact mul_ne_zero hfa_ne hH_ne h0
    · intro q hq hqne
      rw [dite_eq_left hq, hsc_coeff]
      have hqm := f.2.2.mem_toFinset.mp hq
      by_cases hq1 : q < 1
      · have hge : (1 : ℚ) / (p : ℚ) ^ (N + k) ≤ q := by
          by_contra hlt
          have hzero : f.1.coeff q = 0 := hx.2 q (not_le.mp hlt)
          exact (mem_supp.mp hqm) hzero
        have hgt : (1 : ℚ) / (p : ℚ) ^ (N + k) < q := lt_of_le_of_ne hge (Ne.symm hqne)
        rw [hdiff_zero q hgt (f.2.1 q hqm).2, mul_zero]
      · have hqge1 : 1 ≤ q := not_lt.mp hq1
        rw [nottMonom_eq_zero_of_ge_one p hH.1 hqge1, r1Coeff_sub, r1Coeff_zero, r1Coeff_mkR1,
          HahnSeries.coeff_single, ite_eq_right (by linarith), sub_self, mul_zero]
    · intro hnot; exact absurd (f.2.2.mem_toFinset.mpr (mem_supp.mpr hfa_ne)) hnot

/-- Explicit $G_N$ series parametrized by `c : Fin (p^k - 1) → ZMod p`:
$F_c(t) = t + \sum_{m=1}^{p^k - 1} c(m-1) t^{1 + m p^N}$. -/
def gnSeries (p N k : ℕ) (c : Fin (p ^ k - 1) → ZMod p) (j : ℕ) : ZMod p :=
  if j = 1 then 1
  else if h : 1 < j ∧ p ^ N ∣ (j - 1) ∧ (j - 1) / p ^ N < p ^ k then
    c ⟨(j - 1) / p ^ N - 1, by
      have hm1 : 1 ≤ (j - 1) / p ^ N := by
        obtain ⟨m, hm⟩ := h.2.1
        have hpN_pos : 0 < p ^ N := by
          by_contra h0; have : p ^ N = 0 := by omega
          rw [this, zero_mul] at hm; omega
        rw [hm, Nat.mul_div_cancel_left m hpN_pos]
        by_contra h0; have : m = 0 := by omega
        subst this; simp at hm; omega
      omega⟩
  else 0

theorem gnSeries_inGN (p N k : ℕ) [Fact p.Prime] (c : Fin (p ^ k - 1) → ZMod p) :
    InGN p N (gnSeries p N k c) := by
  refine ⟨by simp [gnSeries], by simp [gnSeries], fun j hj => ?_⟩
  unfold gnSeries at hj
  by_cases hj1 : j = 1
  · exact ⟨0, by omega⟩
  · rw [ite_eq_right hj1] at hj
    split_ifs at hj with h
    · obtain ⟨m, hm⟩ := h.2.1
      exact ⟨m, by rw [mul_comm]; omega⟩
    · exact (hj rfl).elim

theorem gnSeries_eval_shift (p N k : ℕ) [Fact p.Prime] (c : Fin (p ^ k - 1) → ZMod p)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < p ^ k) :
    gnSeries p N k c (1 + m * p ^ N) = c ⟨m - 1, by omega⟩ := by
  have hpN_pos : 0 < p ^ N := Nat.pos_of_ne_zero (pow_ne_zero N (Fact.out : p.Prime).ne_zero)
  have h1lt : 1 < 1 + m * p ^ N := by have := Nat.mul_pos hm1 hpN_pos; omega
  have hdvd : p ^ N ∣ (1 + m * p ^ N - 1) := by
    rw [Nat.add_sub_cancel_left]; exact dvd_mul_left (p ^ N) m
  have hdiv : (1 + m * p ^ N - 1) / p ^ N = m := by
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel m hpN_pos]
  unfold gnSeries
  rw [ite_eq_right (by omega : 1 + m * p ^ N ≠ 1), dite_eq_left ⟨h1lt, hdvd, by rw [hdiv]; exact hmk⟩]
  congr 1; apply Fin.ext
  change (1 + m * p ^ N - 1) / p ^ N - 1 = m - 1
  rw [hdiv]

/-- **PROBE A — THEOREM 1C (Unbounded $G_N$-Orbit Injection — Size $\ge p^{p^k - 1}$):**
For EVERY prime $p$, EVERY $N \ge 1$, EVERY $k \ge 1$, and EVERY $x \in R_1$ with leading exponent
$1 / p^{N+k}$ (arbitrary finite support & arbitrary unit tail!), the map
$$c \;\longmapsto\; \sigma_{F_c}(x)$$
from $\mathrm{Fin}(p^k - 1) \to \mathbb{F}_p$ (cardinality $p^{p^k - 1}$) into the $G_N$-orbit of $x$
is **INJECTIVE**! -/
theorem nottAut_GN_orbit_injective (p : ℕ) [Fact p.Prime] {N k : ℕ} (hN : 1 ≤ N)
    {x : R1Quot p}
    (hx : HasLeadingVal p (1 / (p : ℚ) ^ (N + k))
      (by
        have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
        have h1 : (1 : ℚ) < (p : ℚ) ^ (N + k) := by
          have : (2 : ℚ) ≤ (p : ℚ) ^ (N + k) := by
            calc (2 : ℚ) ≤ (p : ℚ) := hp2
              _ = (p : ℚ) ^ 1 := (pow_one _).symm
              _ ≤ (p : ℚ) ^ (N + k) := pow_le_pow_right₀ (by linarith) (by omega)
          linarith
        exact (div_lt_one (by linarith)).mpr h1) x) :
    Function.Injective (fun c : Fin (p ^ k - 1) → ZMod p =>
      nottAut p (gnSeries p N k c) (gnSeries_inGN p N k c).1 (gnSeries_inGN p N k c).2.1 x) := by
  intro c₁ c₂ heq
  by_contra hne
  -- Find the SMALLEST `i : Fin (p^k - 1)` where `c₁ i ≠ c₂ i`!
  have hex : ∃ n : ℕ, ∃ hn : n < p ^ k - 1, c₁ ⟨n, hn⟩ ≠ c₂ ⟨n, hn⟩ := by
    by_contra hall; push Not at hall
    apply hne; funext ⟨n, hn⟩; exact hall n hn
  classical
  let i₀ : ℕ := Nat.find hex
  have hi₀_spec : ∃ hn : i₀ < p ^ k - 1, c₁ ⟨i₀, hn⟩ ≠ c₂ ⟨i₀, hn⟩ := Nat.find_spec hex
  obtain ⟨hi₀_lt, hci_ne⟩ := hi₀_spec
  have hi₀_min : ∀ n : ℕ, n < i₀ → ∀ hn : n < p ^ k - 1, c₁ ⟨n, hn⟩ = c₂ ⟨n, hn⟩ := by
    intro n hn hlt
    by_contra hne'
    exact Nat.find_min hex hn ⟨hlt, hne'⟩
  let m₀ : ℕ := i₀ + 1
  have hm₀_lo : 1 ≤ m₀ := by omega
  have hm₀_hi : m₀ < p ^ k := by omega
  let F₁ := gnSeries p N k c₁
  let F₂ := gnSeries p N k c₂
  have hF₁ := gnSeries_inGN p N k c₁
  have hF₂ := gnSeries_inGN p N k c₂
  -- Set `H := fpsComp F₂ (fpsInv F₁) ∈ G_N`: notice `nottAut H x = x`!
  let H := fpsComp F₂ (fpsInv F₁)
  have hH : InGN p N H := inGN_comp hF₂ (inGN_inv hF₁)
  have hH_fix : nottAut p H hH.1 hH.2.1 x = x := by
    have hcomp : nottHom p H hH.1 = (nottHom p (fpsInv F₁) (fpsInv_zero F₁)).comp (nottHom p F₂ hF₂.1) :=
      (nottHom_comp p hF₂.1 (fpsInv_zero F₁)).symm
    rw [nottAut_apply, hcomp, RingHom.comp_apply]
    have heq' : nottAut p F₁ hF₁.1 hF₁.2.1 x = nottAut p F₂ hF₂.1 hF₂.2.1 x := heq
    change nottHom p (fpsInv F₁) (fpsInv_zero F₁) (nottAut p F₂ hF₂.1 hF₂.2.1 x) = x
    rw [← heq']
    exact (nottAut p F₁ hF₁.1 hF₁.2.1).symm_apply_apply x
  -- Show `F₁` and `F₂` agree on `< 1 + m₀ * p^N`, and differ at `j₀ = 1 + m₀ * p^N`!
  let j₀ : ℕ := 1 + m₀ * p ^ N
  have hF_agree : ∀ j < j₀, F₁ j = F₂ j := by
    intro j hj
    dsimp only [F₁, F₂, gnSeries]
    by_cases hj1 : j = 1
    · simp [hj1]
    · rw [ite_eq_right hj1, ite_eq_right hj1]
      split_ifs with h
      · have hdiv_lt : (j - 1) / p ^ N < m₀ := by
          obtain ⟨m, hm⟩ := h.2.1
          have hpN_pos : 0 < p ^ N := Nat.pos_of_ne_zero (pow_ne_zero N (Fact.out : p.Prime).ne_zero)
          rw [hm, Nat.mul_div_cancel_left m hpN_pos]
          by_contra hge
          have h1 : m₀ * p ^ N ≤ m * p ^ N := Nat.mul_le_mul_right (p ^ N) (not_lt.mp hge)
          have h2 : j = 1 + m * p ^ N := by rw [mul_comm] at hm; omega
          dsimp only [j₀] at hj
          omega
        have hdiv_pos : 1 ≤ (j - 1) / p ^ N := by
          obtain ⟨m, hm⟩ := h.2.1
          have hpN_pos : 0 < p ^ N := Nat.pos_of_ne_zero (pow_ne_zero N (Fact.out : p.Prime).ne_zero)
          rw [hm, Nat.mul_div_cancel_left m hpN_pos]
          by_contra h0; have hm0 : m = 0 := by omega
          subst hm0; simp at hm; omega
        exact hi₀_min _ (by omega) _
      · rfl
  have hH_zero : ∀ j : ℕ, 1 < j → j < j₀ → H j = 0 := by
    intro j hj1 hjj0
    have heq1 : H j = fpsComp F₁ (fpsInv F₁) j := by
      unfold H fpsComp
      apply poly_comp_coeff_congr (m := j + 1)
      · rw [polyTrunc_coeff, ite_eq_left (by omega), fpsInv_zero]
      · rw [polyTrunc_coeff, ite_eq_left (by omega), fpsInv_zero]
      · intro r hr; rw [polyTrunc_coeff, polyTrunc_coeff, ite_eq_left hr, ite_eq_left hr]
        exact (hF_agree r (by omega)).symm
      · intro _ _; rfl
      · omega
    rw [heq1, fpsComp_fpsInv_right hF₁.1 hF₁.2.1]
    simp [idSeries, Nat.ne_of_gt hj1]
  have hH_ne : H j₀ ≠ 0 := by
    -- `polyTrunc F₂ (j₀ + 1) = polyTrunc F₁ (j₀ + 1) + C (F₂ j₀ - F₁ j₀) * X^{j₀}`!
    let Q := polyTrunc (fpsInv F₁) (j₀ + 1)
    have hPdiff : polyTrunc F₂ (j₀ + 1) =
        polyTrunc F₁ (j₀ + 1) + Polynomial.C (F₂ j₀ - F₁ j₀) * Polynomial.X ^ j₀ := by
      ext j; rw [Polynomial.coeff_add, polyTrunc_coeff, polyTrunc_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hjj0 : j = j₀
      · subst hjj0; simp
      · rw [ite_eq_right hjj0, add_zero]
        split_ifs with hlt
        · exact (hF_agree j (by omega)).symm
        · rfl
    have hH_val : H j₀ = F₂ j₀ - F₁ j₀ := by
      change ((polyTrunc F₂ (j₀ + 1)).comp Q).coeff j₀ = F₂ j₀ - F₁ j₀
      rw [hPdiff, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
        Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have h1 : ((polyTrunc F₁ (j₀ + 1)).comp Q).coeff j₀ = 0 := by
        change fpsComp F₁ (fpsInv F₁) j₀ = 0
        rw [fpsComp_fpsInv_right hF₁.1 hF₁.2.1]
        have hj0_gt1 : 1 < j₀ := by
          have : 0 < m₀ * p ^ N := Nat.mul_pos hm₀_lo (Nat.pos_of_ne_zero (pow_ne_zero N (Fact.out : p.Prime).ne_zero))
          omega
        simp [idSeries, Nat.ne_of_gt hj0_gt1]
      have hQ0 : Q.coeff 0 = 0 := by dsimp only [Q]; rw [polyTrunc_coeff, ite_eq_left (by omega), fpsInv_zero]
      have hQ1 : Q.coeff 1 = 1 := by
        dsimp only [Q]; rw [polyTrunc_coeff, ite_eq_left (by
          have : 0 < m₀ * p ^ N := Nat.mul_pos hm₀_lo (Nat.pos_of_ne_zero (pow_ne_zero N (Fact.out : p.Prime).ne_zero))
          omega), fpsInv_one]
      have hQpow : ∀ r : ℕ, (Q ^ r).coeff r = 1 := by
        intro r; induction r with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ, Polynomial.coeff_mul]
          rw [Finset.sum_eq_single (r, 1)]
          · rw [ihr, hQ1, mul_one]
          · intro z hz hne
            have hzsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
            by_cases hz2 : z.2 = 0
            · rw [hz2, hQ0, mul_zero]
            · have hz1_lt : z.1 < r := by
                by_contra hge
                apply hne
                exact Prod.ext (by omega) (by omega)
              rw [poly_pow_coeff_eq_zero_of_zero_const hQ0 r z.1 hz1_lt, zero_mul]
          · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot
      rw [h1, zero_add, hQpow j₀, mul_one]
    rw [hH_val]
    have hF1j0 : F₁ j₀ = c₁ ⟨i₀, hi₀_lt⟩ := gnSeries_eval_shift p N k c₁ hm₀_lo hm₀_hi
    have hF2j0 : F₂ j₀ = c₂ ⟨i₀, hi₀_lt⟩ := gnSeries_eval_shift p N k c₂ hm₀_lo hm₀_hi
    rw [hF1j0, hF2j0]
    exact sub_ne_zero.mpr (Ne.symm hci_ne)
  exact nottAut_GN_first_shift_ne p hN hm₀_lo hm₀_hi hH hH_zero hH_ne hx hH_fix

/-- **PROBE A — COROLLARY 1D (All-Quantifier Kill on Bounded Cross-Sections & Pure Monomials):**
For ANY prime $p$, ANY finite parameter tuple `params : Fin r → R1Quot p`, ANY bound $B \in \mathbb{N}$,
and ANY subset $S \subseteq R_1$ invariant under all ring automorphisms of $R_1$ fixing `params`:
1. If $S$ contains ANY element of leading exponent $1/p^{N+k}$ (where `params` lie in layer $N \ge 1$
   and $B < p^{p^k - 1}$), then $S$ contains a finite subset of cardinality $\ge p^{p^k - 1} > B$
   consisting of elements all sharing exact leading exponent $1/p^{N+k}$!
2. In particular, **NO** $\mathrm{Aut}_{\mathrm{ring}}(R_1 / \mathrm{params})$-invariant subset $S$
   can equal the pure monomials $\{c \cdot t^q \mid c \in \mathbb{F}_p^\times,\; q \in [0, 1) \cap \mathbb{Z}[1/p]\}$! -/
theorem R1_no_aut_invariant_bounded_section (p : ℕ) [Fact p.Prime] {r : ℕ}
    (params : Fin r → R1Quot p) (S : Set (R1Quot p))
    (hinv : ∀ σ : R1Quot p ≃+* R1Quot p, (∀ i : Fin r, σ (params i) = params i) →
      ∀ x ∈ S, σ x ∈ S) :
    ∃ N : ℕ, ∃ _hN : 1 ≤ N, ∀ (k : ℕ) (x : R1Quot p),
      (hx : HasLeadingVal p (1 / (p : ℚ) ^ (N + k))
        (by
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
          have h1 : (1 : ℚ) < (p : ℚ) ^ (N + k) := by
            have : (2 : ℚ) ≤ (p : ℚ) ^ (N + k) := by
              calc (2 : ℚ) ≤ (p : ℚ) := hp2
                _ = (p : ℚ) ^ 1 := (pow_one _).symm
                _ ≤ (p : ℚ) ^ (N + k) := pow_le_pow_right₀ (by linarith) (by omega)
            linarith
          exact (div_lt_one (by linarith)).mpr h1) x) →
      x ∈ S →
      ∃ T : Finset (R1Quot p), T.card = p ^ (p ^ k - 1) ∧
        ∀ y ∈ T, y ∈ S ∧ HasLeadingVal p (1 / (p : ℚ) ^ (N + k))
          (by
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
            have h1 : (1 : ℚ) < (p : ℚ) ^ (N + k) := by
              have : (2 : ℚ) ≤ (p : ℚ) ^ (N + k) := by
                calc (2 : ℚ) ≤ (p : ℚ) := hp2
                  _ = (p : ℚ) ^ 1 := (pow_one _).symm
                  _ ≤ (p : ℚ) ^ (N + k) := pow_le_pow_right₀ (by linarith) (by omega)
              linarith
            exact (div_lt_one (by linarith)).mpr h1) y := by
  classical
  obtain ⟨N, hN, hlay⟩ := exists_layer_of_fin p params
  refine ⟨N, hN, fun k x hx hxS => ?_⟩
  let φ : (Fin (p ^ k - 1) → ZMod p) → R1Quot p := fun c =>
    nottAut p (gnSeries p N k c) (gnSeries_inGN p N k c).1 (gnSeries_inGN p N k c).2.1 x
  have hinj : Function.Injective φ := nottAut_GN_orbit_injective p hN hx
  let T : Finset (R1Quot p) := Finset.univ.image φ
  refine ⟨T, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card]
  · intro y hy
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
    have hgn := gnSeries_inGN p N k c
    refine ⟨hinv (nottAut p (gnSeries p N k c) hgn.1 hgn.2.1)
      (fun i => nottAut_fixes_layer p hN hgn (hlay i)) x hxS, ?_⟩
    exact (nottAut_preserves_leading p hgn.1 hgn.2.1 _ hx).1

theorem R1_no_aut_invariant_monomials (p : ℕ) [Fact p.Prime] {r : ℕ}
    (params : Fin r → R1Quot p) (S : Set (R1Quot p))
    (hinv : ∀ σ : R1Quot p ≃+* R1Quot p, (∀ i : Fin r, σ (params i) = params i) →
      ∀ x ∈ S, σ x ∈ S) :
    S ≠ {x : R1Quot p | ∃ (c : ZMod p) (q : ℚ) (hq0 : 0 ≤ q) (_hq1 : q < 1) (hqp : IsZInvP p q),
          c ≠ 0 ∧ x = mkR1 p (HahnSeries.single q c) (inR1_single hq0 hqp c)} := by
  intro hEq
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨N, hN, hbound⟩ := R1_no_aut_invariant_bounded_section p params S hinv
  let a : ℚ := 1 / (p : ℚ) ^ (N + 1)
  have ha0 : 0 ≤ a := div_nonneg zero_le_one (pow_nonneg hp_pos.le _)
  have ha1 : a < 1 := by
    rw [div_lt_one (pow_pos hp_pos _)]
    have : 1 < p ^ (N + 1) := calc
      1 < 2 := by omega
      _ ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (N + 1) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
    exact_mod_cast this
  have hap : IsZInvP p a := ⟨1, N + 1, by simp [a]⟩
  let x₀ : R1Quot p := mkR1 p (tQ p a) (inR1_single ha0 hap 1)
  have hx₀_lead : HasLeadingVal p a ha1 x₀ := by
    refine ⟨by rw [r1Coeff_mkR1, HahnSeries.coeff_single_same]; exact one_ne_zero, fun q hq => ?_⟩
    rw [r1Coeff_mkR1, HahnSeries.coeff_single, ite_eq_right hq.ne]
  have hx₀S : x₀ ∈ S := by
    rw [hEq]; exact ⟨1, a, ha0, ha1, hap, one_ne_zero, rfl⟩
  obtain ⟨T, hTcard, hTmem⟩ := hbound 1 x₀ hx₀_lead hx₀S
  -- Every element of `T` has leading exponent `a` AND is a monomial `c * t^q`, forcing `q = a` and `|T| ≤ p - 1`!
  classical
  let M : Finset (R1Quot p) := (Finset.univ.filter (fun c : ZMod p => c ≠ 0)).image
    (fun c => mkR1 p (HahnSeries.single a c) (inR1_single ha0 hap c))
  have hT_sub : T ⊆ M := by
    intro y hy
    obtain ⟨hyS, hylead⟩ := hTmem y hy
    rw [hEq] at hyS
    obtain ⟨c, q, hq0, hq1, hqp, hcne, rfl⟩ := hyS
    have hqa : q = a := by
      by_contra hne
      have h0 : r1Coeff p a ha1 (mkR1 p (HahnSeries.single q c) (inR1_single hq0 hqp c)) = 0 := by
        rw [r1Coeff_mkR1, HahnSeries.coeff_single, ite_eq_right (Ne.symm hne)]
      exact hylead.1 h0
    subst hqa
    exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcne⟩, rfl⟩
  have hM_card : M.card ≤ p - 1 := by
    calc M.card ≤ (Finset.univ.filter (fun c : ZMod p => c ≠ 0)).card := Finset.card_image_le
      _ = p - 1 := by
        have h1 : (Finset.univ.filter (fun c : ZMod p => c ≠ 0)) = Finset.univ.erase (0 : ZMod p) := by
          ext c; simp
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hle : p ^ (p ^ 1 - 1) ≤ p - 1 := by
    rw [← hTcard]; exact le_trans (Finset.card_le_card hT_sub) hM_card
  rw [pow_one] at hle
  -- Contradiction: `p^(p-1) ≥ 2^(p-1) ≥ p > p - 1` for every prime `p ≥ 2`!
  have hgt : p - 1 < p ^ (p - 1) := by
    have h1 : p - 1 < 2 ^ (p - 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (p - 1) ≤ p ^ (p - 1) := Nat.pow_le_pow_left hp2 (p - 1)
    omega
  omega

private theorem prime_two_fact : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- **PROBE A — THEOREM 1E (Sharp Obstruction to Naive Fractional Unit Automorphisms on $R_1$):**
At $p = 2$, the naive unit twist $u = 1 + t^{1/4} \in 1 + \mathfrak{m}_{R_1}$ defines an injective
ring endomorphism $\sigma_u(t^q) = (t(1 + t^{1/4}))^q$ of $R_1$ that is **NOT** surjective on $R_1$:
there is **NO** $v \in R_1$ ($v_0 = 1$) satisfying the compositional inverse equation
$$v \cdot \bigl(1 + t^{1/4} v^{1/4}\bigr) \equiv 1 \pmod t,$$
because any solution is forced to have $v.\mathrm{coeff}((1 - 4^{-n})/3) = 1$ for ALL $n \in \mathbb{N}$
(infinite support accumulating at $1/3 < 1$ inside $R_{\mathrm{Hahn}} \setminus R_1$)! -/
theorem R1_naive_unit_not_surjective_p2 :
    let _ : Fact (Nat.Prime 2) := prime_two_fact
    ¬ ∃ v : HSeries 2, InR1 2 v ∧ v.coeff 0 = 1 ∧
      TruncEq (v * (1 + tQ 2 (1 / 4) * hahnFrobInv 2 (hahnFrobInv 2 v))) 1 := by
  dsimp only
  let _ : Fact (Nat.Prime 2) := prime_two_fact
  rintro ⟨v, hv_R1, hv0, htr⟩
  have heq_z2 : ∀ a b : ZMod 2, a + b = 0 → a = b := fun a b h => by
    have h2 : b + b = 0 := by
      rw [← two_mul]
      change ((2 : ℕ) : ZMod 2) * b = 0
      rw [ZMod.natCast_self, zero_mul]
    calc a = a + (b + b) := by rw [h2, add_zero]
      _ = (a + b) + b := (add_assoc a b b).symm
      _ = b := by rw [h, zero_add]
  -- Step 1: `v.coeff q = 0` for all `q ∈ (0, 1/4)`.
  have hv_gap : ∀ q : ℚ, 0 < q → q < (1 : ℚ) / 4 → v.coeff q = 0 := by
    intro q hq0 hq14
    have hq := htr q (by linarith)
    rw [mul_add, mul_one, HahnSeries.coeff_add] at hq
    have h1q : (1 : HSeries 2).coeff q = 0 := by
      change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff q = 0
      rw [HahnSeries.coeff_single, ite_eq_right hq0.ne']
    have hmul0 : (v * (tQ 2 (1 / 4) * hahnFrobInv 2 (hahnFrobInv 2 v))).coeff q = 0 := by
      rw [HahnSeries.coeff_mul]
      apply Finset.sum_eq_zero; intro x hx
      rw [Finset.mem_antidiagonal] at hx
      exfalso
      have h1 := (hv_R1.1 x.1 hx.1).1
      have hx2 := hx.2.1
      rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, hahnFrobInv_coeff, hahnFrobInv_coeff] at hx2
      have h2 := (hv_R1.1 _ (mem_supp.mpr hx2)).1
      linarith [hx.2.2]
    rw [hmul0, add_zero, h1q] at hq
    exact hq
  -- Step 2: For every `q ∈ [1/4, 1/3)`, `v.coeff q = v.coeff (4 * q - 1)`!
  have hv_rec : ∀ q : ℚ, (1 : ℚ) / 4 ≤ q → q < (1 : ℚ) / 3 → v.coeff q = v.coeff (4 * q - 1) := by
    intro q hqlo hqhi
    have hq := htr q (by linarith)
    rw [mul_add, mul_one, HahnSeries.coeff_add] at hq
    have h1q : (1 : HSeries 2).coeff q = 0 := by
      change (HahnSeries.single (0 : ℚ) (1 : ZMod 2)).coeff q = 0
      rw [HahnSeries.coeff_single, ite_eq_right (by linarith)]
    rw [h1q] at hq
    -- Show `(v * (tQ (1/4) * F^{-2}(v))).coeff q = v.coeff (4 * q - 1)`!
    have hmul : (v * (tQ 2 (1 / 4) * hahnFrobInv 2 (hahnFrobInv 2 v))).coeff q =
        v.coeff (4 * q - 1) := by
      rw [HahnSeries.coeff_mul]
      by_cases hmem : q ∈ (tQ 2 (1 / 4) * hahnFrobInv 2 (hahnFrobInv 2 v)).support
      · rw [Finset.sum_eq_single ((0 : ℚ), q)]
        · rw [hv0, one_mul, HahnSeries.coeff_single_mul, one_mul, hahnFrobInv_coeff,
            hahnFrobInv_coeff]
          exact congrArg v.coeff (by norm_num; ring)
        · intro x hx hne
          rw [Finset.mem_antidiagonal] at hx
          exfalso; apply hne
          have hx2 := hx.2.1
          rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, hahnFrobInv_coeff, hahnFrobInv_coeff] at hx2
          have h2 := (hv_R1.1 _ (mem_supp.mpr hx2)).1
          have hx1_nn := (hv_R1.1 x.1 hx.1).1
          have hx1_lt : x.1 < (1 : ℚ) / 4 := by linarith [hx.2.2]
          have hx1_0 : x.1 = 0 := by
            by_contra hne0
            exact (mem_supp.mp hx.1) (hv_gap x.1 (lt_of_le_of_ne hx1_nn (Ne.symm hne0)) hx1_lt)
          exact Prod.ext hx1_0 (by linarith [hx.2.2])
        · intro hnot
          exfalso; apply hnot
          rw [Finset.mem_antidiagonal]
          exact ⟨mem_supp.mpr (by rw [hv0]; exact one_ne_zero), hmem, zero_add q⟩
      · have h0 : v.coeff (4 * q - 1) = 0 := by
          have hnot : (tQ 2 (1 / 4) * hahnFrobInv 2 (hahnFrobInv 2 v)).coeff q = 0 := by
            simpa [mem_supp] using hmem
          rw [HahnSeries.coeff_single_mul, one_mul, hahnFrobInv_coeff, hahnFrobInv_coeff] at hnot
          rw [show ((2 : ℕ) : ℚ) * (((2 : ℕ) : ℚ) * (q - 1 / 4)) = 4 * q - 1 by norm_num; ring] at hnot
          exact hnot
        rw [h0]
        apply Finset.sum_eq_zero; intro x hx
        rw [Finset.mem_antidiagonal] at hx
        have hx2 := hx.2.1
        rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, hahnFrobInv_coeff, hahnFrobInv_coeff] at hx2
        have h2 := (hv_R1.1 _ (mem_supp.mpr hx2)).1
        have hx1_nn := (hv_R1.1 x.1 hx.1).1
        have hx1_lt : x.1 < (1 : ℚ) / 4 := by linarith [hx.2.2]
        have hx1_0 : x.1 = 0 := by
          by_contra hne0
          exact (mem_supp.mp hx.1) (hv_gap x.1 (lt_of_le_of_ne hx1_nn (Ne.symm hne0)) hx1_lt)
        have hx2_eq : x.2 = q := by linarith [hx.2.2]
        rw [hx2_eq] at hx
        exact absurd hx.2.1 hmem
    rw [hmul] at hq
    exact heq_z2 _ _ hq
  -- Step 3: Geometric sequence `e n = (1 - 1 / 4^n) / 3` has `v.coeff (e n) = 1` for ALL `n : ℕ`!
  let e : ℕ → ℚ := fun n => (1 - 1 / (4 : ℚ) ^ n) / 3
  have he_coeff : ∀ n : ℕ, v.coeff (e n) = 1 := by
    intro n; induction n with
    | zero => simpa [e] using hv0
    | succ n ih =>
      have h4pos : (0 : ℚ) < (4 : ℚ) ^ n := by positivity
      have hlo : (1 : ℚ) / 4 ≤ e (n + 1) := by
        dsimp only [e]; rw [pow_succ]
        have h1 : (1 : ℚ) / ((4 : ℚ) ^ n * 4) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by
            have : (1 : ℚ) ≤ (4 : ℚ) ^ n := one_le_pow₀ (by norm_num)
            linarith)
        linarith
      have hhi : e (n + 1) < (1 : ℚ) / 3 := by
        dsimp only [e]
        have : (0 : ℚ) < 1 / (4 : ℚ) ^ (n + 1) := by positivity
        linarith
      have hstep : 4 * e (n + 1) - 1 = e n := by
        dsimp only [e]; rw [pow_succ]; field_simp [h4pos.ne']; ring
      rw [hv_rec (e (n + 1)) hlo hhi, hstep, ih]
  have he_inj : Function.Injective e := by
    intro a b hab
    dsimp only [e] at hab
    have h1 : (1 : ℚ) / (4 : ℚ) ^ a = 1 / (4 : ℚ) ^ b := by linarith
    have h2 : (4 : ℚ) ^ a = (4 : ℚ) ^ b := by simpa using congrArg Inv.inv h1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 4) hlt).ne h2
    · exact (pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 4) hgt).ne' h2
  have hsub : Set.range e ⊆ v.support := by
    rintro _ ⟨n, rfl⟩
    rw [mem_supp, he_coeff n]; exact one_ne_zero
  exact Set.infinite_range_of_injective he_inj (hv_R1.2.subset hsub)

end R1QuotAutomorphisms

/-! ## Section 2: Probe B — Depth-3 & Arbitrary Depth-$d$ Heisenberg Valuation-Projection Washout -/

section Depth3HeisenbergWashout

/-- **PROBE B — THEOREM 2A (Arbitrary Depth-$d$ Linear Chain Valuation-Projection Washout — ALL Primes $p$):**
For EVERY prime $p$, EVERY depth $d \in \mathbb{N}$, EVERY valuation $a \in [0, 1/p) \cap \mathbb{Z}[1/p]$,
and EVERY unit-twisted deep chain $c_i = t^{1 - 1/p} u_i$ ($u_i \in R_1$, $(u_i)_0 = 1$):
there exists a tuple $z : \mathrm{Fin}(d + 1) \to R_1$ solving ALL $d$ nested critical Heisenberg rows
$$\mathcal{A}_{t^{1-1/p}}(z_{i+1}) \equiv z_i \cdot c_i \pmod t \qquad (0 \le i < d)$$
with **exact leading exponent $a$** on $z_0$ (`(z 0).coeff a = 1 ∧ ∀ q ∈ (z 0).support, a ≤ q`)!
Thus arbitrary-depth linear Heisenberg chains wash out valuation projections completely! -/
theorem R1_heisenberg_depth_d_val_washout (p : ℕ) [Fact p.Prime] :
    ∀ (d : ℕ) (a : ℚ), 0 ≤ a → a < (1 : ℚ) / (p : ℚ) → IsZInvP p a →
      ∀ (u : Fin d → HSeries p), (∀ i, InR1 p (u i)) → (∀ i, (u i).coeff 0 = 1) →
      ∃ z : Fin (d + 1) → HSeries p,
        (∀ j, InR1 p (z j)) ∧
        (z 0).coeff a = 1 ∧ (∀ q ∈ (z 0).support, a ≤ q) ∧
        ∀ i : Fin d,
          TruncEq (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) (z i.succ))
                  (z i.castSucc * (tQ p (1 - (1 : ℚ) / (p : ℚ)) * u i)) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  set α : ℚ := 1 - (1 : ℚ) / (p : ℚ)
  have hα0 : 0 < α := by
    have : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
    linarith
  have hαp : IsZInvP p α := isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩
  intro d; induction d with
  | zero =>
    intro a ha0 _ hap _ _ _
    refine ⟨fun _ => tQ p a, fun _ => inR1_single ha0 hap 1, HahnSeries.coeff_single_same a 1,
      fun q hq => ?_, fun i => i.elim0⟩
    rw [mem_supp, HahnSeries.coeff_single] at hq
    split_ifs at hq with heq
    · linarith
    · exact (hq rfl).elim
  | succ d ih =>
    intro a ha0 ha_lt hap u hu hu0
    let a' : ℚ := (1 : ℚ) / (p : ℚ) - ((1 : ℚ) / (p : ℚ) - a) / (p : ℚ)
    have ha_lt_a' : a < a' := by
      dsimp only [a']
      have h1 : ((1 : ℚ) / (p : ℚ) - a) / (p : ℚ) < (1 : ℚ) / (p : ℚ) - a := by
        rw [div_lt_iff₀ hp_pos]; nlinarith
      linarith
    have ha'_lt : a' < (1 : ℚ) / (p : ℚ) := by
      dsimp only [a']
      have : 0 < ((1 : ℚ) / (p : ℚ) - a) / (p : ℚ) := div_pos (by linarith) hp_pos
      linarith
    have ha'_zp : IsZInvP p a' :=
      isZInvP_sub ⟨1, 1, by simp⟩ (isZInvP_div_p (isZInvP_sub ⟨1, 1, by simp⟩ hap))
    obtain ⟨zTail, hzTail_R1, hzTail_c, hzTail_ge, hzTail_sol⟩ :=
      ih a' (le_trans ha0 ha_lt_a'.le) ha'_lt ha'_zp
        (fun i => u i.succ) (fun i => hu i.succ) (fun i => hu0 i.succ)
    -- Peel back: `base := tQ (-α) * asOp p (tQ α) (zTail 0)`, then `z₀ := base * (u 0)⁻¹`!
    obtain ⟨u0inv, hu0inv_R1, hu0inv_0, hu0_mul⟩ := R1_unit_inv_general p (hu 0) (by rw [hu0 0]; exact one_ne_zero)
    rw [hu0 0, inv_one] at hu0inv_0
    let w : HSeries p := asOp p (tQ p α) (zTail 0)
    have hw_R1 : InR1 p w := inR1_sub (inR1_pow (hzTail_R1 0) p) (inR1_mul (inR1_single hα0.le hαp 1) (hzTail_R1 0))
    have hpa' : (p : ℚ) * a' = α + a := by dsimp only [a', α]; field_simp [hp_pos.ne']; ring
    have hw_ge : ∀ q ∈ w.support, α + a ≤ q := by
      intro q hq; dsimp only [w, asOp] at hq
      rw [mem_supp, HahnSeries.coeff_sub, hahn_coeff_pow_prime, HahnSeries.coeff_single_mul, one_mul] at hq
      by_cases h1 : (zTail 0).coeff (q / (p : ℚ)) ≠ 0
      · have hge := hzTail_ge _ (mem_supp.mpr h1)
        have hm := mul_le_mul_of_nonneg_left hge hp_pos.le
        rw [mul_div_cancel₀ q hp_pos.ne', hpa'] at hm; exact hm
      · push Not at h1; rw [h1, zero_sub, neg_ne_zero] at hq
        have hge := hzTail_ge _ (mem_supp.mpr hq)
        linarith
    let base : HSeries p := tQ p (-α) * w
    have hbase_ge : ∀ q ∈ base.support, a ≤ q := by
      intro q hq; dsimp only [base] at hq
      rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
      linarith [hw_ge _ (mem_supp.mpr hq)]
    have hbase_R1 : InR1 p base := by
      refine ⟨fun q hq => ?_, support_finite_mul (support_finite_single (-α) 1) hw_R1.2⟩
      have hge := hbase_ge q hq
      dsimp only [base] at hq
      rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
      have hzp := (hw_R1.1 (q + α) (mem_supp.mpr hq)).2
      refine ⟨le_trans ha0 hge, ?_⟩
      have hsub := isZInvP_sub hzp hαp
      rwa [add_sub_cancel_right] at hsub
    have hbase_coeff : base.coeff a = 1 := by
      dsimp only [base, w, asOp]
      rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, HahnSeries.coeff_sub,
        hahn_coeff_pow_prime, HahnSeries.coeff_single_mul, one_mul, add_sub_cancel_right]
      have hdiv : (a + α) / (p : ℚ) = a' := by
        rw [div_eq_iff hp_pos.ne']; linarith [hpa']
      have ha_zero : (zTail 0).coeff a = 0 := by
        by_contra hne; linarith [hzTail_ge a (mem_supp.mpr hne)]
      rw [hdiv, hzTail_c, ha_zero, sub_zero]
    let z0 : HSeries p := base * u0inv
    have hz0_R1 : InR1 p z0 := inR1_mul hbase_R1 hu0inv_R1
    have hz0_ge : ∀ q ∈ z0.support, a ≤ q := by
      intro q hq; dsimp only [z0] at hq
      rw [mem_supp, HahnSeries.coeff_mul] at hq
      obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      rw [Finset.mem_antidiagonal] at hx
      linarith [hbase_ge x.1 hx.1, (hu0inv_R1.1 x.2 hx.2.1).1, hx.2.2]
    have hz0_coeff : z0.coeff a = 1 := by
      dsimp only [z0]; rw [HahnSeries.coeff_mul]
      rw [Finset.sum_eq_single (a, (0 : ℚ))]
      · rw [hbase_coeff, hu0inv_0, mul_one]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        have h1 := hbase_ge x.1 hx.1
        have h2 := (hu0inv_R1.1 x.2 hx.2.1).1
        exact absurd (Prod.ext (by linarith [hx.2.2]) (by linarith [hx.2.2])) hne
      · intro hnot; exfalso; apply hnot
        rw [Finset.mem_antidiagonal]
        exact ⟨mem_supp.mpr (by rw [hbase_coeff]; exact one_ne_zero),
          mem_supp.mpr (by rw [hu0inv_0]; exact one_ne_zero), add_zero a⟩
    have hrow0 : TruncEq w (z0 * (tQ p α * u 0)) := by
      have hbw : base * tQ p α = w := by
        dsimp only [base]
        rw [mul_comm (tQ p (-α)) w, mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one]
        exact mul_one w
      have hassoc : z0 * (tQ p α * u 0) = w * (u 0 * u0inv) := by
        dsimp only [z0]
        calc base * u0inv * (tQ p α * u 0) = (base * tQ p α) * (u 0 * u0inv) := by ring
          _ = w * (u 0 * u0inv) := by rw [hbw]
      rw [hassoc]
      have htr := truncEq_mul_nonneg (fun q hq => (hw_R1.1 q hq).1) (fun q hq => (hw_R1.1 q hq).1)
        (fun q hq => ((inR1_mul (hu 0) hu0inv_R1).1 q hq).1) (fun q hq => ((inR1_one p).1 q hq).1)
        (truncEq_refl w) hu0_mul
      rw [mul_one] at htr
      exact truncEq_symm htr
    refine ⟨Fin.cons z0 zTail, Fin.cases hz0_R1 hzTail_R1, by simpa using hz0_coeff,
      by simpa using hz0_ge, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Fin.cons_zero, Fin.cons_succ] using hrow0
    · simpa [Fin.cons_succ] using hzTail_sol j

/-- **PROBE B — THEOREM 2B (Cross-Coupled Depth-3 Valuation-Projection Washout — ALL Primes $p$):**
For EVERY prime $p$, EVERY valuation $a \in [0, 1/p) \cap \mathbb{Z}[1/p]$, and EVERY unit-twisted
deep pair $c_2 = t^{1 - 1/p} u_2$, $c_3 = t^{1 - 1/p} u_3$ ($u_2, u_3 \in R_1$, $(u_2)_0 = (u_3)_0 = 1$):
there exist $z_1, z_2, z_3 \in R_1$ solving the cross-coupled depth-3 Heisenberg system
$$\mathcal{A}_{t^{1-1/p}}(z_2) \equiv z_1 c_2 \pmod t, \qquad
\mathcal{A}_{t^{1-1/p}}(z_3) \equiv z_1 z_2 c_3 \pmod t$$
with **exact leading exponent $a$** on $z_1$ (`z₁.coeff a = 1 ∧ ∀ q ∈ z₁.support, a ≤ q`)!
- For $a \ge \frac{1}{p(p+1)}$: $z_1 z_2 c_3 \equiv 0 \pmod t$ (`z₃ = 0`).
- For $a < \frac{1}{p(p+1)}$: one-shot simultaneous linearized perturbation $\delta z_2$ near $1/p - a$
  kills every ray invariant of $z_1 z_2 c_3$ with zero quadratic/higher feedback mod $t$! -/
theorem R1_heisenberg_cross_depth3_val_washout (p : ℕ) [Fact p.Prime]
    {a : ℚ} (ha0 : 0 ≤ a) (ha_lt : a < (1 : ℚ) / (p : ℚ)) (hap : IsZInvP p a)
    {u₂ u₃ : HSeries p} (hu₂ : InR1 p u₂) (hu₂0 : u₂.coeff 0 = 1)
    (hu₃ : InR1 p u₃) (hu₃0 : u₃.coeff 0 = 1) :
    let β : HSeries p := tQ p (1 - (1 : ℚ) / (p : ℚ))
    let c₂ : HSeries p := β * u₂
    let c₃ : HSeries p := β * u₃
    ∃ z₁ z₂ z₃ : HSeries p, InR1 p z₁ ∧ InR1 p z₂ ∧ InR1 p z₃ ∧
      z₁.coeff a = 1 ∧ (∀ q ∈ z₁.support, a ≤ q) ∧
      TruncEq (asOp p β z₂) (z₁ * c₂) ∧
      TruncEq (asOp p β z₃) (z₁ * z₂ * c₃) := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  intro β c₂ c₃
  set α : ℚ := 1 - (1 : ℚ) / (p : ℚ)
  have hα0 : 0 < α := by
    have : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
    linarith
  have hαp : IsZInvP p α := isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩
  have hB_pos : (0 : ℚ) < (1 : ℚ) / (p : ℚ) := div_pos one_pos hp_pos
  have hc₂_R1 : InR1 p c₂ := inR1_mul (inR1_single hα0.le hαp 1) hu₂
  have hc₃_R1 : InR1 p c₃ := inR1_mul (inR1_single hα0.le hαp 1) hu₃
  obtain ⟨u₂inv, hu₂inv_R1, hu₂inv0, hu₂_mul⟩ := R1_unit_inv_general p hu₂ (by rw [hu₂0]; exact one_ne_zero)
  rw [hu₂0, inv_one] at hu₂inv0
  let a' : ℚ := (1 : ℚ) / (p : ℚ) - ((1 : ℚ) / (p : ℚ) - a) / (p : ℚ)
  have ha_lt_a' : a < a' := by
    dsimp only [a']
    have h1 : ((1 : ℚ) / (p : ℚ) - a) / (p : ℚ) < (1 : ℚ) / (p : ℚ) - a := by
      rw [div_lt_iff₀ hp_pos]; nlinarith
    linarith
  have ha'_zp : IsZInvP p a' :=
    isZInvP_sub ⟨1, 1, by simp⟩ (isZInvP_div_p (isZInvP_sub ⟨1, 1, by simp⟩ hap))
  let base : HSeries p := tQ p a - tQ p a'
  have hbase_R1 : InR1 p base :=
    inR1_sub (inR1_single ha0 hap 1) (inR1_single (le_trans ha0 ha_lt_a'.le) ha'_zp 1)
  have hbase_ge : ∀ q ∈ base.support, a ≤ q := by
    intro q hq; dsimp only [base] at hq
    rw [mem_supp, HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.coeff_single] at hq
    split_ifs at hq with h1 h2
    · linarith
    · linarith
    · linarith
    · exact (hq (by simp)).elim
  let z₁₀ : HSeries p := base * u₂inv
  let z₂₀ : HSeries p := tQ p a'
  have hz₁₀_R1 : InR1 p z₁₀ := inR1_mul hbase_R1 hu₂inv_R1
  have hz₂₀_R1 : InR1 p z₂₀ := inR1_single (le_trans ha0 ha_lt_a'.le) ha'_zp 1
  have hz₁₀_ge : ∀ q ∈ z₁₀.support, a ≤ q := by
    intro q hq; dsimp only [z₁₀] at hq
    rw [mem_supp, HahnSeries.coeff_mul] at hq
    obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    rw [Finset.mem_antidiagonal] at hx
    linarith [hbase_ge x.1 hx.1, (hu₂inv_R1.1 x.2 hx.2.1).1, hx.2.2]
  have hz₁₀_coeff : z₁₀.coeff a = 1 := by
    dsimp only [z₁₀]; rw [HahnSeries.coeff_mul]
    rw [Finset.sum_eq_single (a, (0 : ℚ))]
    · dsimp only [base]
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.coeff_single,
        ite_eq_left rfl, ite_eq_right ha_lt_a'.ne, sub_zero, hu₂inv0, one_mul]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      exact absurd (Prod.ext (by linarith [hbase_ge x.1 hx.1, (hu₂inv_R1.1 x.2 hx.2.1).1, hx.2.2])
        (by linarith [hbase_ge x.1 hx.1, (hu₂inv_R1.1 x.2 hx.2.1).1, hx.2.2])) hne
    · intro hnot; exfalso; apply hnot
      rw [Finset.mem_antidiagonal]
      refine ⟨mem_supp.mpr ?_, mem_supp.mpr (by rw [hu₂inv0]; exact one_ne_zero), add_zero a⟩
      dsimp only [base]
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.coeff_single,
        ite_eq_left rfl, ite_eq_right ha_lt_a'.ne, sub_zero]; exact one_ne_zero
  have hrow2_0 : TruncEq (asOp p β z₂₀) (z₁₀ * c₂) := by
    have has_eq : asOp p β z₂₀ = base * β := by
      unfold asOp; dsimp only [β, z₂₀, base]
      rw [HahnSeries.single_pow, nsmul_eq_mul, one_pow, HahnSeries.single_mul_single, one_mul,
        sub_mul, HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]
      have h1 : (p : ℚ) * a' = a + α := by dsimp only [a', α]; field_simp [hp_pos.ne']; ring
      have h2 : α + a' = a' + α := add_comm _ _
      rw [h1, h2]
    rw [has_eq]
    have hassoc : z₁₀ * c₂ = (base * β) * (u₂ * u₂inv) := by dsimp only [z₁₀, c₂]; ring
    rw [hassoc]
    have hbt_R1 : InR1 p (base * β) := inR1_mul hbase_R1 (inR1_single hα0.le hαp 1)
    have htr := truncEq_mul_nonneg
      (fun q hq => (hbt_R1.1 q hq).1) (fun q hq => (hbt_R1.1 q hq).1)
      (fun q hq => ((inR1_mul hu₂ hu₂inv_R1).1 q hq).1) (fun q hq => ((inR1_one p).1 q hq).1)
      (truncEq_refl _) hu₂_mul
    rw [mul_one] at htr
    exact truncEq_symm htr
  -- Case split on `1 / p ≤ a + a'` vs `a + a' < 1 / p`!
  by_cases hge : (1 : ℚ) / (p : ℚ) ≤ a + a'
  · -- Case 1: `z₁₀ * z₂₀ * c₃ ≡ 0 (mod t)`, solved trivially by `z₃ = 0`!
    refine ⟨z₁₀, z₂₀, 0, hz₁₀_R1, hz₂₀_R1, inR1_zero p, hz₁₀_coeff, hz₁₀_ge, hrow2_0, ?_⟩
    have h0 : asOp p β 0 = 0 := by unfold asOp; rw [zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, sub_zero]
    rw [h0]
    intro q hq
    rw [HahnSeries.coeff_zero]; symm; by_contra hne
    rw [HahnSeries.coeff_mul] at hne
    obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finset.mem_antidiagonal] at hx
    have hx1 := hx.1; rw [mem_supp, HahnSeries.coeff_mul] at hx1
    obtain ⟨y, hy, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx1
    rw [Finset.mem_antidiagonal] at hy
    have hy1 := hz₁₀_ge y.1 hy.1
    have hy2 : y.2 = a' := by
      have h := hy.2.1; dsimp only [z₂₀] at h
      rw [mem_supp, HahnSeries.coeff_single] at h; split_ifs at h with heq
      · exact heq
      · exact (h rfl).elim
    have hx2 : α ≤ x.2 := by
      have h := hx.2.1; dsimp only [c₃, β] at h
      rw [mem_supp, HahnSeries.coeff_single_mul, one_mul] at h
      have hnn := (hu₃.1 (x.2 - α) (mem_supp.mpr h)).1
      linarith
    linarith [hx.2.2, hy.2.2]
  · -- Case 2: `a + a' < 1 / p` (equivalently `a < 1 / (p * (p + 1))`) — one-shot linearized cancellation!
    push Not at hge
    let w₀ : HSeries p := truncOne (z₁₀ * z₂₀ * c₃)
    have hw₀_R1 : InR1 p w₀ := inR1_truncOne (inR1_mul (inR1_mul hz₁₀_R1 hz₂₀_R1) hc₃_R1)
    -- Tail `r := z₁₀ * u₃ - tQ a` has support strictly `> a`, hence `≥ a + η` for some `η > 0`!
    let r : HSeries p := z₁₀ * u₃ - tQ p a
    have hr_R1 : InR1 p r := inR1_sub (inR1_mul hz₁₀_R1 hu₃) (inR1_single ha0 hap 1)
    have hz₁₀u₃_ge : ∀ q ∈ (z₁₀ * u₃).support, a ≤ q := by
      intro q hq; rw [mem_supp, HahnSeries.coeff_mul] at hq
      obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      rw [Finset.mem_antidiagonal] at hx
      linarith [hz₁₀_ge x.1 hx.1, (hu₃.1 x.2 hx.2.1).1, hx.2.2]
    have hz₁₀u₃_coeff : (z₁₀ * u₃).coeff a = 1 := by
      rw [HahnSeries.coeff_mul, Finset.sum_eq_single (a, (0 : ℚ))]
      · rw [hz₁₀_coeff, hu₃0, mul_one]
      · intro x hx hne; rw [Finset.mem_antidiagonal] at hx
        exact absurd (Prod.ext (by linarith [hz₁₀_ge x.1 hx.1, (hu₃.1 x.2 hx.2.1).1, hx.2.2])
          (by linarith [hz₁₀_ge x.1 hx.1, (hu₃.1 x.2 hx.2.1).1, hx.2.2])) hne
      · intro hnot; exfalso; apply hnot
        rw [Finset.mem_antidiagonal]
        exact ⟨mem_supp.mpr (by rw [hz₁₀_coeff]; exact one_ne_zero),
          mem_supp.mpr (by rw [hu₃0]; exact one_ne_zero), add_zero a⟩
    have hr_gt : ∀ q ∈ r.support, a < q := by
      intro q hq
      have hge_a : a ≤ q := by
        dsimp only [r] at hq; rw [mem_supp, HahnSeries.coeff_sub] at hq
        by_cases h1 : (z₁₀ * u₃).coeff q ≠ 0
        · exact hz₁₀u₃_ge q (mem_supp.mpr h1)
        · push Not at h1; rw [h1, zero_sub, neg_ne_zero, HahnSeries.coeff_single] at hq
          split_ifs at hq with heq
          · linarith
          · exact (hq rfl).elim
      by_contra hle; have hqa : q = a := le_antisymm (not_lt.mp hle) hge_a
      subst hqa; rw [mem_supp] at hq; apply hq
      dsimp only [r]; rw [HahnSeries.coeff_sub, hz₁₀u₃_coeff, HahnSeries.coeff_single_same, sub_self]
    obtain ⟨η, hη_pos, hr_ge⟩ : ∃ η : ℚ, 0 < η ∧ ∀ q ∈ r.support, a + η ≤ q := by
      by_cases hempty : r.support = ∅
      · exact ⟨1, one_pos, fun q hq => by rw [hempty] at hq; exact hq.elim⟩
      · let S := hr_R1.2.toFinset
        have hSne : S.Nonempty := by
          obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hempty
          exact ⟨q, hr_R1.2.mem_toFinset.mpr hq⟩
        let qm := S.min' hSne
        have hqm_gt := hr_gt qm (hr_R1.2.mem_toFinset.mp (Finset.min'_mem S hSne))
        refine ⟨qm - a, by linarith, fun q hq => ?_⟩
        linarith [Finset.min'_le S q (hr_R1.2.mem_toFinset.mpr hq)]
    -- Algebraic gap identities from `gap₁ := 1/p - (a + a') > 0`!
    let gap₁ : ℚ := (1 : ℚ) / (p : ℚ) - (a + a')
    have hgap₁_pos : 0 < gap₁ := by dsimp only [gap₁]; linarith
    have ha'_sub_pa : a' - (p : ℚ) * a = ((p : ℚ) - 1) * gap₁ := by
      dsimp only [gap₁, a']; field_simp [hp_pos.ne']; ring
    have h1p_sub_pa : (1 : ℚ) / (p : ℚ) - ((p : ℚ) + 1) * a = (p : ℚ) * gap₁ := by
      dsimp only [gap₁, a']; field_simp [hp_pos.ne']; ring
    let M : ℚ := min (min gap₁ ((((p : ℚ) - 1) * gap₁) / (p : ℚ))) (min gap₁ η)
    have hM_pos : 0 < M := by
      have h1 : 0 < (((p : ℚ) - 1) * gap₁) / (p : ℚ) := div_pos (mul_pos (by linarith) hgap₁_pos) hp_pos
      exact lt_min (lt_min hgap₁_pos h1) (lt_min hgap₁_pos hη_pos)
    obtain ⟨K0, hK0⟩ := exists_nat_gt ((1 : ℚ) / M)
    let K : ℕ := max K0 1
    have hpK_lt : (1 : ℚ) / (p : ℚ) ^ K < M := by
      have h1 : 1 / M < (K0 : ℚ) := hK0
      have h2 : (K0 : ℚ) ≤ (p : ℚ) ^ K := by
        have hnat : K0 ≤ p ^ K := le_trans (le_max_left K0 1)
          (le_trans (Nat.lt_two_pow_self (n := K)).le (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le K))
        exact_mod_cast hnat
      rw [div_lt_iff₀ (pow_pos hp_pos K)]
      have h3 := (div_lt_iff₀ hM_pos).mp (lt_of_lt_of_le h1 h2)
      linarith
    have h1pK_gap₁ : (1 : ℚ) / (p : ℚ) ^ K < gap₁ :=
      lt_of_lt_of_le hpK_lt (le_trans (min_le_left _ _) (min_le_left _ _))
    have h1pK_gap₂ : (p : ℚ) / (p : ℚ) ^ K < a' - (p : ℚ) * a := by
      have h1 : (1 : ℚ) / (p : ℚ) ^ K < (((p : ℚ) - 1) * gap₁) / (p : ℚ) :=
        lt_of_lt_of_le hpK_lt (le_trans (min_le_left _ _) (min_le_right _ _))
      rw [ha'_sub_pa]
      have hm := mul_lt_mul_of_pos_left h1 hp_pos
      rwa [mul_one_div, mul_div_cancel₀ _ hp_pos.ne'] at hm
    have h1pK_gap₃ : (p : ℚ) / (p : ℚ) ^ K < (1 : ℚ) / (p : ℚ) - ((p : ℚ) + 1) * a := by
      have h1 : a' - (p : ℚ) * a < (1 : ℚ) / (p : ℚ) - ((p : ℚ) + 1) * a := by
        rw [ha'_sub_pa, h1p_sub_pa]; nlinarith
      linarith
    have h1pK_η : (1 : ℚ) / (p : ℚ) ^ K < η :=
      lt_of_lt_of_le hpK_lt (le_trans (min_le_right _ _) (min_le_right _ _))
    -- Decompose `w₀.support` into primitive rays!
    classical
    let S_w := hw₀_R1.2.toFinset
    have hray_of (q : ℚ) (hq : q ∈ S_w) :
        ∃ δ0 : ℚ, (1 : ℚ) / (p : ℚ) < δ0 ∧ δ0 ≤ 1 ∧ ∃ k : ℕ, q = 1 - δ0 / (p : ℚ) ^ k := by
      have hmem := hw₀_R1.2.mem_toFinset.mp hq
      have h0 := (hw₀_R1.1 q hmem).1
      have hlt1 : q < 1 := by
        rw [mem_supp] at hmem; dsimp only [w₀] at hmem; rw [truncOne_coeff] at hmem
        split_ifs at hmem with h
        · exact h
        · exact (hmem rfl).elim
      obtain ⟨δ0, k, hlo, hhi, heq⟩ := exists_ray_decomp p hB_pos h0
        (by rwa [mul_one_div_cancel hp_pos.ne'])
      rw [mul_one_div_cancel hp_pos.ne'] at hhi heq
      exact ⟨δ0, hlo, hhi, k, heq⟩
    let rayOf : ℚ → ℚ := fun q => if h : q ∈ S_w then Classical.choose (hray_of q h) else 1
    let stepOf : ℚ → ℕ := fun q => if h : q ∈ S_w then Classical.choose (Classical.choose_spec (hray_of q h)).2.2 else 0
    have hrayOf_spec (q : ℚ) (hq : q ∈ S_w) :
        (1 : ℚ) / (p : ℚ) < rayOf q ∧ rayOf q ≤ 1 ∧ q = 1 - rayOf q / (p : ℚ) ^ (stepOf q) := by
      dsimp only [rayOf, stepOf]; simp only [hq, ↓reduceDIte]
      have h1 := Classical.choose_spec (hray_of q hq)
      exact ⟨h1.1, h1.2.1, Classical.choose_spec h1.2.2⟩
    let rays : Finset ℚ := S_w.image rayOf
    let aRay (δ0 : ℚ) : ZMod p := -twistedRayInv p 1 1 δ0 w₀
    -- One-shot perturbation `dz₂ := ∑ δ₀ ∈ rays, single (1/p - a - δ₀ / p^K) (aRay δ₀)`!
    let dz₂ : HSeries p := ∑ δ0 ∈ rays, HahnSeries.single ((1 : ℚ) / (p : ℚ) - a - δ0 / (p : ℚ) ^ K) (aRay δ0)
    have hdz₂_bounds : ∀ q ∈ dz₂.support, (1 : ℚ) / (p : ℚ) - a - 1 / (p : ℚ) ^ K ≤ q ∧ q < (1 : ℚ) / (p : ℚ) - a := by
      intro q hq; dsimp only [dz₂] at hq
      rw [mem_supp, HahnSeries.coeff_sum] at hq
      obtain ⟨δ0, hδ0, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
      have ⟨hlo, hhi, _⟩ := hrayOf_spec q0 hq0
      rw [HahnSeries.coeff_single] at hne
      split_ifs at hne with heq
      · have hdiv_pos : 0 < rayOf q0 / (p : ℚ) ^ K := div_pos (lt_trans hB_pos hlo) (pow_pos hp_pos K)
        have hdiv_le : rayOf q0 / (p : ℚ) ^ K ≤ 1 / (p : ℚ) ^ K :=
          div_le_div_of_nonneg_right hhi (pow_nonneg hp_pos.le K)
        exact ⟨by linarith, by linarith⟩
      · exact (hne rfl).elim
    have hdz₂_gt_a' : ∀ q ∈ dz₂.support, a' < q := fun q hq => by
      have h1 := (hdz₂_bounds q hq).1
      dsimp only [gap₁] at h1pK_gap₁; linarith
    have hdz₂_R1 : InR1 p dz₂ := by
      apply inR1_sum; intro δ0 hδ0
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
      have ⟨_, hhi, heq⟩ := hrayOf_spec q0 hq0
      have hq0_zp : IsZInvP p q0 := (hw₀_R1.1 q0 (hw₀_R1.2.mem_toFinset.mp hq0)).2
      have hδ0_zp : IsZInvP p (rayOf q0) := by
        have h1 : rayOf q0 = (1 - q0) * (p : ℚ) ^ (stepOf q0) :=
          (div_eq_iff (pow_pos hp_pos _).ne').mp (by linarith)
        rw [h1]; exact isZInvP_mul (isZInvP_sub (isZInvP_one p) hq0_zp) ⟨(p : ℤ) ^ (stepOf q0), 0, by simp⟩
      have hdiv_le : rayOf q0 / (p : ℚ) ^ K ≤ 1 / (p : ℚ) ^ K :=
        div_le_div_of_nonneg_right hhi (pow_nonneg hp_pos.le K)
      dsimp only [gap₁] at h1pK_gap₁
      exact inR1_single (by linarith) (isZInvP_sub (isZInvP_sub ⟨1, 1, by simp⟩ hap) (isZInvP_div_pow_p hδ0_zp K)) _
    -- Induced `dz₁ := (tQ (-α) * asOp p β dz₂) * u₂inv`!
    let w_dz : HSeries p := asOp p β dz₂
    have hw_dz_R1 : InR1 p w_dz := inR1_sub (inR1_pow hdz₂_R1 p) (inR1_mul (inR1_single hα0.le hαp 1) hdz₂_R1)
    have hw_dz_ge : ∀ q ∈ w_dz.support, 1 - (p : ℚ) * a - (p : ℚ) / (p : ℚ) ^ K ≤ q := by
      intro q hq; dsimp only [w_dz, asOp] at hq
      rw [mem_supp, HahnSeries.coeff_sub, hahn_coeff_pow_prime, HahnSeries.coeff_single_mul, one_mul] at hq
      by_cases h1 : dz₂.coeff (q / (p : ℚ)) ≠ 0
      · have hlo := (hdz₂_bounds _ (mem_supp.mpr h1)).1
        have hm := mul_le_mul_of_nonneg_left hlo hp_pos.le
        rw [mul_div_cancel₀ q hp_pos.ne'] at hm
        have hrew : (p : ℚ) * ((1 : ℚ) / (p : ℚ) - a - 1 / (p : ℚ) ^ K) =
            1 - (p : ℚ) * a - (p : ℚ) / (p : ℚ) ^ K := by field_simp [hp_pos.ne']
        linarith
      · push Not at h1; rw [h1, zero_sub, neg_ne_zero] at hq
        have hlo := (hdz₂_bounds _ (mem_supp.mpr hq)).1
        -- Compare `α + (1/p - a - 1/p^K) = 1 - a - 1/p^K` with `1 - p*a - p/p^K`:
        have hge1 : 1 - (p : ℚ) * a - (p : ℚ) / (p : ℚ) ^ K ≤ α + ((1 : ℚ) / (p : ℚ) - a - 1 / (p : ℚ) ^ K) := by
          have hpow_pos : (0 : ℚ) < 1 / (p : ℚ) ^ K := div_pos one_pos (pow_pos hp_pos K)
          have hrew : (p : ℚ) / (p : ℚ) ^ K = (p : ℚ) * (1 / (p : ℚ) ^ K) := by ring
          dsimp only [α]; nlinarith
        linarith
    let base_dz : HSeries p := tQ p (-α) * w_dz
    have hbase_dz_ge : ∀ q ∈ base_dz.support, (1 : ℚ) / (p : ℚ) - (p : ℚ) * a - (p : ℚ) / (p : ℚ) ^ K ≤ q := by
      intro q hq; dsimp only [base_dz] at hq
      rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
      have := hw_dz_ge (q + α) (mem_supp.mpr hq)
      dsimp only [α] at this; linarith
    have hbase_dz_gt_a : ∀ q ∈ base_dz.support, a < q := fun q hq => by
      have := hbase_dz_ge q hq; linarith
    have hbase_dz_R1 : InR1 p base_dz := by
      refine ⟨fun q hq => ?_, support_finite_mul (support_finite_single (-α) 1) hw_dz_R1.2⟩
      have hgt := hbase_dz_gt_a q hq
      dsimp only [base_dz] at hq
      rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
      have hzp := (hw_dz_R1.1 (q + α) (mem_supp.mpr hq)).2
      refine ⟨le_trans ha0 hgt.le, ?_⟩
      have hsub := isZInvP_sub hzp hαp; rwa [add_sub_cancel_right] at hsub
    let dz₁ : HSeries p := base_dz * u₂inv
    have hdz₁_R1 : InR1 p dz₁ := inR1_mul hbase_dz_R1 hu₂inv_R1
    have hdz₁_ge : ∀ q ∈ dz₁.support, (1 : ℚ) / (p : ℚ) - (p : ℚ) * a - (p : ℚ) / (p : ℚ) ^ K ≤ q := by
      intro q hq; dsimp only [dz₁] at hq
      rw [mem_supp, HahnSeries.coeff_mul] at hq
      obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      rw [Finset.mem_antidiagonal] at hx
      linarith [hbase_dz_ge x.1 hx.1, (hu₂inv_R1.1 x.2 hx.2.1).1, hx.2.2]
    have hdz₁_gt_a : ∀ q ∈ dz₁.support, a < q := fun q hq => by
      have := hdz₁_ge q hq; linarith
    let z₁ : HSeries p := z₁₀ + dz₁
    let z₂ : HSeries p := z₂₀ + dz₂
    have hz₁_R1 : InR1 p z₁ := inR1_add hz₁₀_R1 hdz₁_R1
    have hz₂_R1 : InR1 p z₂ := inR1_add hz₂₀_R1 hdz₂_R1
    have hz₁_ge : ∀ q ∈ z₁.support, a ≤ q := by
      intro q hq; dsimp only [z₁] at hq; rw [mem_supp, HahnSeries.coeff_add] at hq
      by_cases h1 : z₁₀.coeff q ≠ 0
      · exact hz₁₀_ge q (mem_supp.mpr h1)
      · push Not at h1; rw [h1, zero_add] at hq; exact (hdz₁_gt_a q (mem_supp.mpr hq)).le
    have hz₁_coeff : z₁.coeff a = 1 := by
      dsimp only [z₁]; rw [HahnSeries.coeff_add, hz₁₀_coeff]
      have h0 : dz₁.coeff a = 0 := by by_contra hne; exact lt_irrefl a (hdz₁_gt_a a (mem_supp.mpr hne))
      rw [h0, add_zero]
    -- Row 2 holds: `asOp p β z₂ ≡ z₁ * c₂ (mod t)`!
    have hrow2 : TruncEq (asOp p β z₂) (z₁ * c₂) := by
      have hdz_row : TruncEq w_dz (dz₁ * c₂) := by
        have hbw : base_dz * β = w_dz := by
          dsimp only [base_dz, β]
          rw [mul_comm (tQ p (-α)) w_dz, mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one]
          exact mul_one w_dz
        have hassoc : dz₁ * c₂ = w_dz * (u₂ * u₂inv) := by
          dsimp only [dz₁, c₂]
          calc base_dz * u₂inv * (β * u₂) = (base_dz * β) * (u₂ * u₂inv) := by ring
            _ = w_dz * (u₂ * u₂inv) := by rw [hbw]
        rw [hassoc]
        have htr := truncEq_mul_nonneg (fun q hq => (hw_dz_R1.1 q hq).1) (fun q hq => (hw_dz_R1.1 q hq).1)
          (fun q hq => ((inR1_mul hu₂ hu₂inv_R1).1 q hq).1) (fun q hq => ((inR1_one p).1 q hq).1)
          (truncEq_refl _) hu₂_mul
        rw [mul_one] at htr; exact truncEq_symm htr
      intro q hq
      have hlin : asOp p β z₂ = asOp p β z₂₀ + w_dz := by
        dsimp only [z₂, w_dz]; unfold asOp; rw [add_pow_char, mul_add]; ring
      rw [hlin, HahnSeries.coeff_add, hrow2_0 q hq, hdz_row q hq]
      dsimp only [z₁]; rw [add_mul, HahnSeries.coeff_add]
    -- Compute `truncOne (z₁ * z₂ * c₃) = w₀ + prodCorr`!
    -- All 3 extra error terms `dz₁ * z₂ * c₃` and `r * dz₂ * β` vanish mod `t`!
    have hkill_dz₁ : TruncEq (dz₁ * z₂ * c₃) 0 := by
      intro q hq; rw [HahnSeries.coeff_zero]; by_contra hne
      rw [HahnSeries.coeff_mul] at hne
      obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finset.mem_antidiagonal] at hx
      have hx1 := hx.1; rw [mem_supp, HahnSeries.coeff_mul] at hx1
      obtain ⟨y, hy, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx1
      rw [Finset.mem_antidiagonal] at hy
      have hy1 := hdz₁_ge y.1 hy.1
      have hy2 : a' ≤ y.2 := by
        have h := hy.2.1; dsimp only [z₂] at h; rw [mem_supp, HahnSeries.coeff_add] at h
        by_cases h0 : z₂₀.coeff y.2 ≠ 0
        · dsimp only [z₂₀] at h0; rw [HahnSeries.coeff_single] at h0; split_ifs at h0 with heq
          · linarith
          · exact (h0 rfl).elim
        · push Not at h0; rw [h0, zero_add] at h; exact (hdz₂_gt_a' y.2 (mem_supp.mpr h)).le
      have hx2 : α ≤ x.2 := by
        have h := hx.2.1; dsimp only [c₃, β] at h
        rw [mem_supp, HahnSeries.coeff_single_mul, one_mul] at h
        linarith [(hu₃.1 (x.2 - α) (mem_supp.mpr h)).1]
      dsimp only [α] at hx2; linarith [hx.2.2, hy.2.2]
    have hkill_r : TruncEq (r * dz₂ * β) 0 := by
      intro q hq; rw [HahnSeries.coeff_zero]; by_contra hne
      rw [HahnSeries.coeff_mul] at hne
      obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finset.mem_antidiagonal] at hx
      have hx1 := hx.1; rw [mem_supp, HahnSeries.coeff_mul] at hx1
      obtain ⟨y, hy, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx1
      rw [Finset.mem_antidiagonal] at hy
      have hy1 := hr_ge y.1 hy.1
      have hy2 := (hdz₂_bounds y.2 hy.2.1).1
      have hx2 : x.2 = α := by
        have h := hx.2.1; dsimp only [β] at h
        rw [mem_supp, HahnSeries.coeff_single] at h; split_ifs at h with heq
        · exact heq
        · exact (h rfl).elim
      dsimp only [α] at hx2; linarith [hx.2.2, hy.2.2]
    let prodCorr : HSeries p := ∑ δ0 ∈ rays, HahnSeries.single (1 - δ0 / (p : ℚ) ^ K) (aRay δ0)
    have hprod_eq : tQ p a * dz₂ * β = prodCorr := by
      dsimp only [dz₂, β, prodCorr]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro δ0 _
      rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, mul_one]
      exact congrArg (fun q => HahnSeries.single q (aRay δ0)) (by ring)
    have hprod_lt1 : ∀ q ∈ prodCorr.support, q < 1 := by
      intro q hq; dsimp only [prodCorr] at hq
      rw [mem_supp, HahnSeries.coeff_sum] at hq
      obtain ⟨δ0, hδ0, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
      have ⟨hlo, _, _⟩ := hrayOf_spec q0 hq0
      rw [HahnSeries.coeff_single] at hne; split_ifs at hne with heq
      · have : 0 < rayOf q0 / (p : ℚ) ^ K := div_pos (lt_trans hB_pos hlo) (pow_pos hp_pos K)
        linarith
      · exact (hne rfl).elim
    have htrunc_eq : truncOne (z₁ * z₂ * c₃) = w₀ + prodCorr := by
      have hdecomp : z₁ * z₂ * c₃ = z₁₀ * z₂₀ * c₃ + tQ p a * dz₂ * β + r * dz₂ * β + dz₁ * z₂ * c₃ := by
        dsimp only [z₁, z₂, c₃, r]; ring
      ext q
      rw [truncOne_coeff, HahnSeries.coeff_add]
      split_ifs with hlt
      · rw [hdecomp, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_add,
          hkill_dz₁ q hlt, hkill_r q hlt, HahnSeries.coeff_zero, add_zero, add_zero, hprod_eq]
        dsimp only [w₀]; rw [truncOne_coeff, ite_eq_left hlt]
      · have hw0 : w₀.coeff q = 0 := by dsimp only [w₀]; rw [truncOne_coeff, ite_eq_right hlt]
        have hp0 : prodCorr.coeff q = 0 := by by_contra hne; linarith [hprod_lt1 q (mem_supp.mpr hne)]
        rw [hw0, hp0, add_zero]
    have hprod_fin : prodCorr.support.Finite := by
      rw [← hprod_eq]
      exact (inR1_mul (inR1_mul (inR1_single ha0 hap 1) hdz₂_R1) (inR1_single hα0.le hαp 1)).2
    have htgt_R1 : InR1 p (z₁ * z₂ * c₃) := inR1_mul (inR1_mul hz₁_R1 hz₂_R1) hc₃_R1
    obtain ⟨z₃, hz₃_R1, hz₃_sol⟩ := (R1_crit_solvable_iff p htgt_R1).mpr (fun δ hlo hhi => by
      have hδ_pos : 0 < δ := lt_trans hB_pos hlo
      rw [htrunc_eq, twistedRayInv_add p 1 hδ_pos hw₀_R1.2 hprod_fin]
      have hprod_inv : twistedRayInv p 1 1 δ prodCorr = if δ ∈ rays then aRay δ else 0 := by
        have hK_p : ∀ k : ℕ, K + 1 ≤ k → prodCorr.coeff (1 - δ / (p : ℚ) ^ k) = 0 := by
          intro k hk; dsimp only [prodCorr]; rw [HahnSeries.coeff_sum]
          apply Finset.sum_eq_zero; intro δ0 hδ0
          obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
          have ⟨hlo0, hhi0, _⟩ := hrayOf_spec q0 hq0
          rw [HahnSeries.coeff_single, ite_eq_right]
          intro heq'
          have ⟨_, hk_eq⟩ := ray_decomp_unique p hB_pos (k₁ := k) (k₂ := K)
            hlo (by rwa [mul_one_div_cancel hp_pos.ne'])
            hlo0 (by rwa [mul_one_div_cancel hp_pos.ne'])
            (by rw [mul_one_div_cancel hp_pos.ne']; exact heq')
          omega
        rw [twistedRayInv_eq_sum_range p 1 hδ_pos hprod_fin (K + 1) hK_p, Finset.sum_eq_single K]
        · simp only [inv_one, one_pow, one_mul]
          dsimp only [prodCorr]; rw [HahnSeries.coeff_sum]
          by_cases hmem : δ ∈ rays
          · rw [ite_eq_left hmem, Finset.sum_eq_single δ]
            · simp
            · intro δ0 hδ0 hne
              obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
              have ⟨hlo0, hhi0, _⟩ := hrayOf_spec q0 hq0
              rw [HahnSeries.coeff_single, ite_eq_right]
              intro heq'
              have ⟨hdeq, _⟩ := ray_decomp_unique p hB_pos (k₁ := K) (k₂ := K)
                hlo (by rwa [mul_one_div_cancel hp_pos.ne'])
                hlo0 (by rwa [mul_one_div_cancel hp_pos.ne'])
                (by rw [mul_one_div_cancel hp_pos.ne']; exact heq')
              exact hne hdeq.symm
            · intro hnot; exact absurd hmem hnot
          · rw [ite_eq_right hmem]
            apply Finset.sum_eq_zero; intro δ0 hδ0
            obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
            have ⟨hlo0, hhi0, _⟩ := hrayOf_spec q0 hq0
            rw [HahnSeries.coeff_single, ite_eq_right]
            intro heq'
            have ⟨hdeq, _⟩ := ray_decomp_unique p hB_pos (k₁ := K) (k₂ := K)
              hlo (by rwa [mul_one_div_cancel hp_pos.ne'])
              hlo0 (by rwa [mul_one_div_cancel hp_pos.ne'])
              (by rw [mul_one_div_cancel hp_pos.ne']; exact heq')
            exact hmem (hdeq ▸ hδ0)
        · intro k _ hkK
          simp only [inv_one, one_pow, one_mul]
          dsimp only [prodCorr]; rw [HahnSeries.coeff_sum]
          apply Finset.sum_eq_zero; intro δ0 hδ0
          obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
          have ⟨hlo0, hhi0, _⟩ := hrayOf_spec q0 hq0
          rw [HahnSeries.coeff_single, ite_eq_right]
          intro heq'
          have ⟨_, hk_eq⟩ := ray_decomp_unique p hB_pos (k₁ := k) (k₂ := K)
            hlo (by rwa [mul_one_div_cancel hp_pos.ne'])
            hlo0 (by rwa [mul_one_div_cancel hp_pos.ne'])
            (by rw [mul_one_div_cancel hp_pos.ne']; exact heq')
          exact hkK hk_eq
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self K)) hnot
      rw [hprod_inv]
      by_cases hmem : δ ∈ rays
      · rw [ite_eq_left hmem]; dsimp only [aRay]; ring
      · rw [ite_eq_right hmem, add_zero]
        have hK0 : ∀ k : ℕ, 0 ≤ k → w₀.coeff (1 - δ / (p : ℚ) ^ k) = 0 := by
          intro k _; by_contra hne
          have hqS : 1 - δ / (p : ℚ) ^ k ∈ S_w := hw₀_R1.2.mem_toFinset.mpr (mem_supp.mpr hne)
          have ⟨hlo0, hhi0, heq0⟩ := hrayOf_spec _ hqS
          have ⟨hdeq, _⟩ := ray_decomp_unique p hB_pos (k₁ := k) (k₂ := stepOf (1 - δ / (p : ℚ) ^ k))
            hlo (by rwa [mul_one_div_cancel hp_pos.ne'])
            hlo0 (by rwa [mul_one_div_cancel hp_pos.ne'])
            (by rw [mul_one_div_cancel hp_pos.ne']; exact heq0)
          exact hmem (hdeq ▸ Finset.mem_image.mpr ⟨_, hqS, rfl⟩)
        rw [twistedRayInv_eq_sum_range p 1 hδ_pos hw₀_R1.2 0 hK0]; simp)
    exact ⟨z₁, z₂, z₃, hz₁_R1, hz₂_R1, hz₃_R1, hz₁_coeff, hz₁_ge, hrow2, hz₃_sol⟩

end Depth3HeisenbergWashout

/-! ## Section 3: Probe C — Density, Pheidas Filters, Exact Stabilizers & Kernel Inclusion -/

section ForallUnitFilters

/-- The critical binary Heisenberg relation $E(c_1, c_2)$ in $R_1$:
`∃ z₁ z₂ ∈ R_1, A_{t^{1-1/p}}(z₁) ≡ c₁ ∧ A_{t^{1-1/p}}(z₂) ≡ z₁ * c₂ (mod t)`. -/
def HeisRel (p : ℕ) [Fact p.Prime] (c₁ c₂ : HSeries p) : Prop :=
  ∃ z₁ z₂ : HSeries p, InR1 p z₁ ∧ InR1 p z₂ ∧
    TruncEq (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z₁) c₁ ∧
    TruncEq (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z₂) (z₁ * c₂)

/-- **PROBE C — THEOREM 3A (Exact Valuation-Topology Density of $\mathrm{im}(\mathcal{A}_\beta)$ in $R_1$):**
For EVERY prime $p$, EVERY $f \in R_1$, and EVERY $\varepsilon > 0$:
there exist $z, w \in R_1$ such that $\mathrm{supp}(w) \subset (1 - \varepsilon, 1)$ and
$$\mathcal{A}_{t^{1-1/p}}(z) \equiv f + w \pmod t!$$ -/
theorem R1_asOp_crit_dense (p : ℕ) [Fact p.Prime] {f : HSeries p} (hf : InR1 p f)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ z w : HSeries p, InR1 p z ∧ InR1 p w ∧
      (∀ q ∈ w.support, 1 - ε < q ∧ q < 1) ∧
      TruncEq (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z) (f + w) := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  set α : ℚ := 1 - (1 : ℚ) / (p : ℚ)
  have hα0 : 0 < α := by
    have : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
    linarith
  have hαp : IsZInvP p α := isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩
  let β : HSeries p := tQ p α
  have hβ_R1 : InR1 p β := inR1_single hα0.le hαp 1
  -- Telescoping reverse-Frobenius chain `step 0 = F⁻¹(truncOne f)`, `step (k+1) = F⁻¹(truncOne (β * step k))`!
  let step : ℕ → HSeries p :=
    Nat.rec (hahnFrobInv p (truncOne f)) (fun _ cur => hahnFrobInv p (truncOne (β * cur)))
  have hstep_R1 : ∀ k : ℕ, InR1 p (step k) := by
    intro k; induction k with
    | zero => exact inR1_hahnFrobInv p (inR1_truncOne hf)
    | succ k ih => exact inR1_hahnFrobInv p (inR1_truncOne (inR1_mul hβ_R1 ih))
  have hstep_lb : ∀ k : ℕ, ∀ q ∈ (step k).support, (1 : ℚ) / (p : ℚ) - 1 / (p : ℚ) ^ (k + 1) ≤ q := by
    intro k; induction k with
    | zero =>
      intro q hq
      have hnn := ((hstep_R1 0).1 q hq).1
      rw [pow_one, sub_self]; exact hnn
    | succ k ih =>
      intro q hq
      change q ∈ (hahnFrobInv p (truncOne (β * step k))).support at hq
      rw [mem_supp, hahnFrobInv_coeff, truncOne_coeff] at hq
      split_ifs at hq with hlt
      · dsimp only [β] at hq
        rw [HahnSeries.coeff_single_mul, one_mul] at hq
        have hprev := ih ((p : ℚ) * q - α) (mem_supp.mpr hq)
        have hmul : (p : ℚ) * ((1 : ℚ) / (p : ℚ) - 1 / (p : ℚ) ^ (k + 2)) ≤ (p : ℚ) * q := by
          have h1 : (p : ℚ) * ((1 : ℚ) / (p : ℚ) - 1 / (p : ℚ) ^ (k + 2)) =
              1 - 1 / (p : ℚ) ^ (k + 1) := by
            rw [pow_succ]; field_simp [hp_pos.ne']
          rw [h1]; dsimp only [α] at hprev; linarith
        exact le_of_mul_le_mul_left hmul hp_pos
      · exact (hq rfl).elim
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℚ) / ε)
  have hpN_gt : (1 : ℚ) / (p : ℚ) ^ (N + 1) < ε := by
    have h1 : 1 / ε < (N : ℚ) := hN
    have hnat : N ≤ p ^ (N + 1) := le_trans (by omega : N ≤ N + 1)
      (le_trans (Nat.lt_two_pow_self (n := N + 1)).le
        (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le (N + 1)))
    have h2 : (N : ℚ) ≤ (p : ℚ) ^ (N + 1) := by exact_mod_cast hnat
    rw [div_lt_iff₀ (pow_pos hp_pos (N + 1))]
    have h3 := (div_lt_iff₀ hε).mp (lt_of_lt_of_le h1 h2)
    linarith
  let z : HSeries p := ∑ k ∈ Finset.range (N + 1), step k
  let w : HSeries p := -truncOne (β * step N)
  refine ⟨z, w, inR1_sum _ _ (fun k _ => hstep_R1 k), inR1_neg (inR1_truncOne (inR1_mul hβ_R1 (hstep_R1 N))),
    fun q hq => ?_, fun q hq => ?_⟩
  · dsimp only [w] at hq
    rw [mem_supp, HahnSeries.coeff_neg, neg_ne_zero, truncOne_coeff] at hq
    split_ifs at hq with hlt
    · dsimp only [β] at hq; rw [HahnSeries.coeff_single_mul, one_mul] at hq
      have hlb := hstep_lb N (q - α) (mem_supp.mpr hq)
      dsimp only [α] at hlb
      exact ⟨by linarith, hlt⟩
    · exact (hq rfl).elim
  · unfold asOp
    have hzp : z ^ p = ∑ k ∈ Finset.range (N + 1), (step k) ^ p := by dsimp only [z]; rw [sum_pow_char]
    rw [HahnSeries.coeff_sub, hzp, Finset.mul_sum, HahnSeries.coeff_sum, HahnSeries.coeff_sum,
      Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : ((step 0) ^ p).coeff q = f.coeff q := by
      change ((hahnFrobInv p (truncOne f)) ^ p).coeff q = f.coeff q
      rw [hahnFrobInv_pow_p, truncOne_coeff, ite_eq_left hq]
    have hmid : ∑ k ∈ Finset.range N, ((step (k + 1)) ^ p).coeff q =
        ∑ k ∈ Finset.range N, (β * step k).coeff q := by
      apply Finset.sum_congr rfl; intro k _
      change ((hahnFrobInv p (truncOne (β * step k))) ^ p).coeff q = (β * step k).coeff q
      rw [hahnFrobInv_pow_p, truncOne_coeff, ite_eq_left hq]
    have hwq : w.coeff q = -(β * step N).coeff q := by
      dsimp only [w]; rw [HahnSeries.coeff_neg, truncOne_coeff, ite_eq_left hq]
    rw [h0, hmid, HahnSeries.coeff_add, hwq]; ring

/-- **PROBE C — COROLLARY 3B (Complete Collapse of Unit-Invariant Pheidas Filters `F1` & `F2`):**
For EVERY prime $p$, EVERY $x = t^{1 - A} u_x$ ($0 < A \le 1$, $u_x \in R_1^\times$), and EVERY $y \in R_1$:
1. **(F1 — Unit-Multiplication Filter):** `∃ u ∈ R_1^×, x * u + y ∈ im(A_β)` ALWAYS holds (even with
   $u \in 1 + \mathfrak{m}_{R_1}$, completely independent of whether $v(x)$ and $v(y)$ share a $p$-ray!);
2. **(F2 — Tail Filter):** For EVERY $y = t^{1 - B} u_y$ ($0 < B \le 1$, $u_y \in R_1^\times$) and
   EVERY $x \in R_1$, `∃ m ∈ m_{R_1}, x + y + y * m ∈ im(A_β)` ALWAYS holds! -/
theorem R1_pheidas_unit_filter_F1_collapse (p : ℕ) [Fact p.Prime]
    {A : ℚ} (hA0 : 0 < A) (hA1 : A ≤ 1) (hAp : IsZInvP p A)
    {ux y : HSeries p} (hux : InR1 p ux) (hux0 : ux.coeff 0 ≠ 0) (hy : InR1 p y) :
    let β : HSeries p := tQ p (1 - (1 : ℚ) / (p : ℚ))
    let x : HSeries p := tQ p (1 - A) * ux
    ∃ u z : HSeries p, InR1 p u ∧ u.coeff 0 = 1 ∧ InR1 p z ∧
      TruncEq (asOp p β z) (x * u + y) := by
  intro β x
  have h1mA_zp : IsZInvP p (1 - A) := isZInvP_sub (isZInvP_one p) hAp
  have hx_R1 : InR1 p x := inR1_mul (inR1_single (by linarith) h1mA_zp 1) hux
  obtain ⟨uxinv, huxinv_R1, _, hux_mul⟩ := R1_unit_inv_general p hux hux0
  obtain ⟨z, w, hz_R1, hw_R1, hw_supp, hz_sol⟩ := R1_asOp_crit_dense p (inR1_add hx_R1 hy) hA0
  let m0 : HSeries p := tQ p (-(1 - A)) * w
  have hm0_pos : ∀ q ∈ m0.support, 0 < q := by
    intro q hq; dsimp only [m0] at hq
    rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
    linarith [(hw_supp (q + (1 - A)) (mem_supp.mpr hq)).1]
  have hm0_R1 : InR1 p m0 := by
    refine ⟨fun q hq => ?_, support_finite_mul (support_finite_single (-(1 - A)) 1) hw_R1.2⟩
    have hpos := hm0_pos q hq
    dsimp only [m0] at hq; rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
    have hzp := (hw_R1.1 (q + (1 - A)) (mem_supp.mpr hq)).2
    refine ⟨hpos.le, ?_⟩
    have hsub := isZInvP_sub hzp h1mA_zp; rwa [add_sub_cancel_right] at hsub
  let m : HSeries p := m0 * uxinv
  have hm_R1 : InR1 p m := inR1_mul hm0_R1 huxinv_R1
  have hm_pos : ∀ q ∈ m.support, 0 < q := by
    intro q hq; dsimp only [m] at hq
    rw [mem_supp, HahnSeries.coeff_mul] at hq
    obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    rw [Finset.mem_antidiagonal] at ht
    linarith [hm0_pos t.1 ht.1, (huxinv_R1.1 t.2 ht.2.1).1, ht.2.2]
  let u : HSeries p := 1 + m
  have hu_0 : u.coeff 0 = 1 := by
    dsimp only [u]; rw [HahnSeries.coeff_add]
    have h10 : (1 : HSeries p).coeff 0 = 1 := by
      change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff 0 = 1; simp
    have hm0' : m.coeff 0 = 0 := by by_contra hne; exact lt_irrefl (0 : ℚ) (hm_pos 0 (mem_supp.mpr hne))
    rw [h10, hm0', add_zero]
  refine ⟨u, z, inR1_add (inR1_one p) hm_R1, hu_0, hz_R1, ?_⟩
  have hxm_tr : TruncEq (x * m) w := by
    have hmw : tQ p (1 - A) * m0 = w := by
      dsimp only [m0]; rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      exact one_mul w
    have hassoc : x * m = w * (ux * uxinv) := by
      dsimp only [x, m]
      calc tQ p (1 - A) * ux * (m0 * uxinv) = (tQ p (1 - A) * m0) * (ux * uxinv) := by ring
        _ = w * (ux * uxinv) := by rw [hmw]
    rw [hassoc]
    simpa [mul_one] using truncEq_mul_nonneg (fun q hq => (hw_R1.1 q hq).1) (fun q hq => (hw_R1.1 q hq).1)
      (fun q hq => ((inR1_mul hux huxinv_R1).1 q hq).1) (fun q hq => ((inR1_one p).1 q hq).1)
      (truncEq_refl w) hux_mul
  intro q hq
  rw [hz_sol q hq]
  have hrew : x * u + y = x + y + x * m := by dsimp only [u]; ring
  rw [hrew, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_add,
    hxm_tr q hq]

theorem R1_pheidas_tail_filter_F2_collapse (p : ℕ) [Fact p.Prime]
    {B : ℚ} (hB0 : 0 < B) (hB1 : B ≤ 1) (hBp : IsZInvP p B)
    {x uy : HSeries p} (hx : InR1 p x) (huy : InR1 p uy) (huy0 : uy.coeff 0 ≠ 0) :
    let β : HSeries p := tQ p (1 - (1 : ℚ) / (p : ℚ))
    let y : HSeries p := tQ p (1 - B) * uy
    ∃ m z : HSeries p, InR1 p m ∧ (∀ q ∈ m.support, 0 < q) ∧ InR1 p z ∧
      TruncEq (asOp p β z) (x + y + y * m) := by
  intro β y
  obtain ⟨u, z, hu_R1, hu0, hz_R1, hsol⟩ :=
    R1_pheidas_unit_filter_F1_collapse p hB0 hB1 hBp huy huy0 hx
  let m : HSeries p := u - 1
  have hm_R1 : InR1 p m := inR1_sub hu_R1 (inR1_one p)
  have hm_pos : ∀ q ∈ m.support, 0 < q := by
    intro q hq
    have hnn := (hm_R1.1 q hq).1
    by_contra hle; have hq0 : q = 0 := le_antisymm (not_lt.mp hle) hnn
    subst hq0; rw [mem_supp] at hq; apply hq
    dsimp only [m]; rw [HahnSeries.coeff_sub, hu0]
    change 1 - (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff 0 = 0; simp
  refine ⟨m, z, hm_R1, hm_pos, hz_R1, fun q hq => ?_⟩
  rw [hsol q hq]
  have hrew : x + y + y * m = y * u + x := by dsimp only [m]; ring
  rw [hrew]

/-- Core single-monomial separator helper used for BOTH exact Right Stabilizer and Kernel Inclusion:
Given `z₁ ∈ R_1` with leading exponent `a ∈ [0, 1/p)` and ANY `r ∈ R_1` with min exponent `γ ∈ (0, 1 - a)`
(so `r = t^γ * u_r` with `u_r.coeff 0 ≠ 0`), constructs `x ∈ R_1` such that:
1. `z₁ * x ≡ A_β(z₂) (mod t)` (`HeisRel p (A_β(z₁)) x` holds!);
2. `z₁ * r * x` (or `r * x`) is congruent mod `t` to a SINGLE nonzero monomial `< 1` (`∉ im(A_β)`);
3. `r * x` is deep (`supp(r * x) > 1 - 1/p`), AND if `γ < 1/p - a`, then `x` itself is deep (`supp(x) > 1 - 1/p`)! -/
private theorem exists_single_monomial_separator (p : ℕ) [Fact p.Prime]
    {a γ : ℚ} (ha0 : 0 ≤ a) (ha_lt : a < (1 : ℚ) / (p : ℚ)) (hap : IsZInvP p a)
    (hγ0 : 0 < γ) (hγ_lt : a + γ < 1) (hγp : IsZInvP p γ)
    {z₁ r : HSeries p} (hz₁ : InR1 p z₁) (hz₁_c : z₁.coeff a ≠ 0) (hz₁_ge : ∀ q ∈ z₁.support, a ≤ q)
    (hr : InR1 p r) (hr_c : r.coeff γ ≠ 0) (hr_ge : ∀ q ∈ r.support, γ ≤ q) :
    ∃ (x z₂ : HSeries p) (qstar : ℚ) (cstar : ZMod p),
      InR1 p x ∧ InR1 p z₂ ∧ 0 ≤ qstar ∧ qstar < 1 ∧ IsZInvP p qstar ∧ cstar ≠ 0 ∧
      TruncEq (asOp p (tQ p (1 - (1 : ℚ) / (p : ℚ))) z₂) (z₁ * x) ∧
      TruncEq (z₁ * (r * x)) (HahnSeries.single qstar cstar) ∧
      (∀ q ∈ (r * x).support, 1 - (1 : ℚ) / (p : ℚ) < q) ∧
      (γ < (1 : ℚ) / (p : ℚ) - a → ∀ q ∈ x.support, 1 - (1 : ℚ) / (p : ℚ) < q) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  set α : ℚ := 1 - (1 : ℚ) / (p : ℚ)
  have hα0 : 0 < α := by
    have : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
    linarith
  have hαp : IsZInvP p α := isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩
  -- Factor `z₁ = t^a * u₁` with `u₁.coeff 0 = z₁.coeff a ≠ 0`, invert `u₁`!
  let u₁ : HSeries p := tQ p (-a) * z₁
  have hu₁_R1 : InR1 p u₁ := by
    refine ⟨fun q hq => ?_, support_finite_mul (support_finite_single (-a) 1) hz₁.2⟩
    dsimp only [u₁] at hq; rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hq
    have hmem := mem_supp.mpr hq
    refine ⟨by linarith [hz₁_ge _ hmem], ?_⟩
    have hsub := isZInvP_sub (hz₁.1 _ hmem).2 hap; rwa [add_sub_cancel_right] at hsub
  have hu₁0 : u₁.coeff 0 ≠ 0 := by
    dsimp only [u₁]; rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, zero_add]; exact hz₁_c
  obtain ⟨u₁inv, hu₁inv_R1, _, hu₁_mul⟩ := R1_unit_inv_general p hu₁_R1 hu₁0
  have hz₁_u₁ : z₁ = tQ p a * u₁ := by
    dsimp only [u₁]; rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    exact (one_mul z₁).symm
  -- Gap `η > 0` of `r - single γ (r.coeff γ)` strictly above `γ`!
  let r_hi : HSeries p := r - HahnSeries.single γ (r.coeff γ)
  have hr_hi_R1 : InR1 p r_hi := inR1_sub hr (inR1_single hγ0.le hγp _)
  have hr_hi_gt : ∀ q ∈ r_hi.support, γ < q := by
    intro q hq
    have hge : γ ≤ q := by
      dsimp only [r_hi] at hq; rw [mem_supp, HahnSeries.coeff_sub] at hq
      by_cases h1 : r.coeff q ≠ 0
      · exact hr_ge q (mem_supp.mpr h1)
      · push Not at h1; rw [h1, zero_sub, neg_ne_zero, HahnSeries.coeff_single] at hq
        split_ifs at hq with heq
        · linarith
        · exact (hq rfl).elim
    by_contra hle; have hqγ : q = γ := le_antisymm (not_lt.mp hle) hge
    subst hqγ; rw [mem_supp] at hq; apply hq
    dsimp only [r_hi]; rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_self]
  obtain ⟨η, hη_pos, hr_hi_ge⟩ : ∃ η : ℚ, 0 < η ∧ ∀ q ∈ r_hi.support, γ + η ≤ q := by
    by_cases hempty : r_hi.support = ∅
    · exact ⟨1, one_pos, fun q hq => by rw [hempty] at hq; exact hq.elim⟩
    · let S := hr_hi_R1.2.toFinset
      have hSne : S.Nonempty := by
        obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hempty
        exact ⟨q, hr_hi_R1.2.mem_toFinset.mpr hq⟩
      let qm := S.min' hSne
      refine ⟨qm - γ, by linarith [hr_hi_gt qm (hr_hi_R1.2.mem_toFinset.mp (Finset.min'_mem S hSne))], fun q hq => ?_⟩
      linarith [Finset.min'_le S q (hr_hi_R1.2.mem_toFinset.mpr hq)]
  -- Pick `M : ℕ` so `δ := 1 / p^M` is strictly smaller than ALL 5 positive gaps!
  let g_deep : ℚ := if h : γ < (1 : ℚ) / (p : ℚ) - a then (1 : ℚ) / (p : ℚ) - a - γ else 1
  have hg_deep_pos : 0 < g_deep := by dsimp only [g_deep]; split_ifs with h <;> linarith
  let Bnd : ℚ := min (min (1 - a - γ) η) (min (min (((p : ℚ) - 1) * γ) ((1 : ℚ) / (p : ℚ) - a)) g_deep)
  have hBnd_pos : 0 < Bnd := by
    have h1 : 0 < ((p : ℚ) - 1) * γ := mul_pos (by linarith) hγ0
    exact lt_min (lt_min (by linarith) hη_pos) (lt_min (lt_min h1 (by linarith)) hg_deep_pos)
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((1 : ℚ) / Bnd)
  let M : ℕ := max M0 1
  set δ : ℚ := 1 / (p : ℚ) ^ M
  have hδ_pos : 0 < δ := div_pos one_pos (pow_pos hp_pos M)
  have hδ_lt : δ < Bnd := by
    have hnat : M0 ≤ p ^ M := le_trans (le_max_left M0 1)
      (le_trans (Nat.lt_two_pow_self (n := M)).le (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le M))
    have h2 : (M0 : ℚ) ≤ (p : ℚ) ^ M := by exact_mod_cast hnat
    dsimp only [δ]; rw [div_lt_iff₀ (pow_pos hp_pos M)]
    have h3 := (div_lt_iff₀ hBnd_pos).mp (lt_of_lt_of_le hM0 h2)
    linarith
  have hδ_1 : δ < 1 - a - γ := lt_of_lt_of_le hδ_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ_η : δ < η := lt_of_lt_of_le hδ_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδ_pm1 : δ < ((p : ℚ) - 1) * γ :=
    lt_of_lt_of_le hδ_lt (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hδ_1pa : δ < (1 : ℚ) / (p : ℚ) - a :=
    lt_of_lt_of_le hδ_lt (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hδ_deep : δ < g_deep := lt_of_lt_of_le hδ_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδp : IsZInvP p δ := ⟨1, M, by simp [δ]⟩
  -- Define `e := 1 - a - γ - δ > 0`, `e₂ := α + (a + e)/p - a > e`, and `x := (t^e - t^{e₂}) * u₁⁻¹`!
  let e : ℚ := 1 - a - γ - δ
  have he_pos : 0 < e := by dsimp only [e]; linarith
  have hep : IsZInvP p e := isZInvP_sub (isZInvP_sub (isZInvP_sub (isZInvP_one p) hap) hγp) hδp
  let e₂ : ℚ := α + (a + e) / (p : ℚ) - a
  have hae_lt1 : a + e < 1 := by dsimp only [e]; linarith
  have he_lt_e₂ : e < e₂ := by
    dsimp only [e₂, α]
    have h1 : (p : ℚ) * (a + e) < (p : ℚ) * 1 := by nlinarith
    have h2 : a + e < 1 - (1 : ℚ) / (p : ℚ) + (a + e) / (p : ℚ) := by
      have h3 : (p : ℚ) * (1 - (1 : ℚ) / (p : ℚ) + (a + e) / (p : ℚ)) = (p : ℚ) - 1 + (a + e) := by
        field_simp [hp_pos.ne']
      have h4 : (p : ℚ) * (a + e) < (p : ℚ) - 1 + (a + e) := by nlinarith
      exact lt_of_mul_lt_mul_left (by linarith) hp_pos.le
    linarith
  have he₂p : IsZInvP p e₂ := isZInvP_sub (isZInvP_add hαp (isZInvP_div_p (isZInvP_add hap hep))) hap
  let diff_e : HSeries p := tQ p e - tQ p e₂
  have hdiff_R1 : InR1 p diff_e :=
    inR1_sub (inR1_single he_pos.le hep 1) (inR1_single (le_trans he_pos.le he_lt_e₂.le) he₂p 1)
  have hdiff_ge : ∀ q ∈ diff_e.support, e ≤ q := by
    intro q hq; dsimp only [diff_e] at hq
    rw [mem_supp, HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.coeff_single] at hq
    split_ifs at hq with h1 h2
    · linarith
    · linarith
    · linarith
    · exact (hq (by simp)).elim
  let x : HSeries p := diff_e * u₁inv
  have hx_R1 : InR1 p x := inR1_mul hdiff_R1 hu₁inv_R1
  have hx_ge : ∀ q ∈ x.support, e ≤ q := by
    intro q hq; dsimp only [x] at hq; rw [mem_supp, HahnSeries.coeff_mul] at hq
    obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    rw [Finset.mem_antidiagonal] at ht
    linarith [hdiff_ge t.1 ht.1, (hu₁inv_R1.1 t.2 ht.2.1).1, ht.2.2]
  let z₂ : HSeries p := tQ p ((a + e) / (p : ℚ))
  have hz₂_R1 : InR1 p z₂ :=
    inR1_single (div_nonneg (by linarith) hp_pos.le) (isZInvP_div_p (isZInvP_add hap hep)) 1
  have has_eq : asOp p (tQ p α) z₂ = tQ p a * diff_e := by
    unfold asOp; dsimp only [z₂, diff_e]
    rw [HahnSeries.single_pow, nsmul_eq_mul, one_pow, HahnSeries.single_mul_single, one_mul,
      mul_sub, HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul,
      mul_div_cancel₀ _ hp_pos.ne']
    rw [show α + (a + e) / (p : ℚ) = a + e₂ by dsimp only [e₂]; ring]
  have hz₁x_tr : TruncEq (z₁ * x) (tQ p a * diff_e) := by
    have hassoc : z₁ * x = (tQ p a * diff_e) * (u₁ * u₁inv) := by
      rw [hz₁_u₁]; dsimp only [x]; ring
    rw [hassoc]
    have hta_R1 : InR1 p (tQ p a * diff_e) := inR1_mul (inR1_single ha0 hap 1) hdiff_R1
    simpa [mul_one] using truncEq_mul_nonneg
      (fun q hq => (hta_R1.1 q hq).1) (fun q hq => (hta_R1.1 q hq).1)
      (fun q hq => ((inR1_mul hu₁_R1 hu₁inv_R1).1 q hq).1) (fun q hq => ((inR1_one p).1 q hq).1)
      (truncEq_refl _) hu₁_mul
  refine ⟨x, z₂, 1 - δ, r.coeff γ, hx_R1, hz₂_R1, by linarith, by linarith,
    isZInvP_sub (isZInvP_one p) hδp, hr_c,
    by rw [has_eq]; exact truncEq_symm hz₁x_tr, ?_, ?_, ?_⟩
  · -- `TruncEq (z₁ * (r * x)) (single (1 - δ) (r.coeff γ))`!
    have h1 : TruncEq (z₁ * (r * x)) (r * (tQ p a * diff_e)) := by
      have hassoc : z₁ * (r * x) = r * (z₁ * x) := by ring
      rw [hassoc]
      exact truncEq_mul_nonneg (fun q hq => (hr.1 q hq).1) (fun q hq => (hr.1 q hq).1)
        (fun q hq => ((inR1_mul hz₁ hx_R1).1 q hq).1)
        (fun q hq => ((inR1_mul (inR1_single ha0 hap 1) hdiff_R1).1 q hq).1)
        (truncEq_refl r) hz₁x_tr
    have h2 : TruncEq (r * (tQ p a * diff_e)) (HahnSeries.single (1 - δ) (r.coeff γ)) := by
      have hdecomp : r * (tQ p a * diff_e) =
          HahnSeries.single γ (r.coeff γ) * tQ p (a + e) +
          r_hi * tQ p (a + e) -
          r * tQ p (a + e₂) := by
        have hr_eq : r = HahnSeries.single γ (r.coeff γ) + r_hi := by dsimp only [r_hi]; ring
        have hta : tQ p a * diff_e = tQ p (a + e) - tQ p (a + e₂) := by
          dsimp only [diff_e]; rw [mul_sub, HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]
        rw [hta, mul_sub]
        congr 1
        conv_lhs => rw [hr_eq]
        rw [add_mul]
      have hlead : HahnSeries.single γ (r.coeff γ) * tQ p (a + e) = HahnSeries.single (1 - δ) (r.coeff γ) := by
        rw [HahnSeries.single_mul_single, mul_one]
        exact congrArg (fun q => HahnSeries.single q (r.coeff γ)) (by dsimp only [e]; ring)
      intro q hq
      rw [hdecomp, hlead, HahnSeries.coeff_sub, HahnSeries.coeff_add]
      have hrhi0 : (r_hi * tQ p (a + e)).coeff q = 0 := by
        by_contra hne; rw [mul_comm, HahnSeries.coeff_single_mul, one_mul] at hne
        have hge := hr_hi_ge (q - (a + e)) (mem_supp.mpr hne)
        dsimp only [e] at hge; linarith
      have hr20 : (r * tQ p (a + e₂)).coeff q = 0 := by
        by_contra hne; rw [mul_comm, HahnSeries.coeff_single_mul, one_mul] at hne
        have hge := hr_ge (q - (a + e₂)) (mem_supp.mpr hne)
        -- Check `γ + a + e₂ = γ + α + (a + e)/p > 1`!
        have hsum_gt : 1 < γ + (a + e₂) := by
          have h1 : (p : ℚ) * (γ + (a + e₂)) = (p : ℚ) * γ + (p : ℚ) - 1 + (a + e) := by
            dsimp only [e₂, α]; field_simp [hp_pos.ne']; ring
          have h2 : (p : ℚ) * 1 < (p : ℚ) * γ + (p : ℚ) - 1 + (a + e) := by
            dsimp only [e]; nlinarith
          exact lt_of_mul_lt_mul_left (by linarith) hp_pos.le
        linarith
      rw [hrhi0, hr20, add_zero, sub_zero]
    exact truncEq_trans h1 h2
  · -- `∀ q ∈ (r * x).support, α < q`!
    intro q hq; rw [mem_supp, HahnSeries.coeff_mul] at hq
    obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    rw [Finset.mem_antidiagonal] at ht
    have h1 := hr_ge t.1 ht.1
    have h2 := hx_ge t.2 ht.2.1
    dsimp only [α, e] at *; linarith [ht.2.2]
  · -- If `γ < 1/p - a`, then `∀ q ∈ x.support, α < q`!
    intro hγ_small q hq
    have h1 := hx_ge q hq
    have hgd : g_deep = (1 : ℚ) / (p : ℚ) - a - γ := by dsimp only [g_deep]; rw [dite_eq_left hγ_small]
    rw [hgd] at hδ_deep
    dsimp only [α, e] at *; linarith

/-- **PROBE C — THEOREM 3C (Exact All-Prime Right Stabilizer Classification of $E(c_1, \cdot)$):**
For EVERY prime $p$, EVERY $z_1 \in R_1$ with exact leading exponent $a \in [0, 1/p)$ (arbitrary
unit tail!), setting $c_1 := \mathcal{A}_{t^{1-1/p}}(z_1)$:
an element $h \in R_1$ belongs to the $\forall$-quantified right stabilizer
$$\mathrm{Stab}_R(c_1) := \{h \in R_1 \mid \forall x \in R_1,\; E(c_1, x) \to E(c_1, h x)\}$$
**IF AND ONLY IF**
$$h \in \bigl(\mathbb{F}_p^\times + \mathfrak{m}_{R_1}^{1/p - a}\bigr) \;\cup\; \mathfrak{m}_{R_1}^{1 - a}!$$
Crucially, $\mathrm{Stab}_R(c_1)$ depends **ONLY** on $a = v(z_1)$, is 100% invariant under unit
twists of $z_1$, and detects ZERO $p$-ray information! -/
theorem R1_heisenberg_right_stabilizer_eq (p : ℕ) [Fact p.Prime]
    {a : ℚ} (ha0 : 0 ≤ a) (ha_lt : a < (1 : ℚ) / (p : ℚ)) (hap : IsZInvP p a)
    {z₁₀ : HSeries p} (hz₁₀ : InR1 p z₁₀) (hz₁₀_c : z₁₀.coeff a ≠ 0)
    (hz₁₀_ge : ∀ q ∈ z₁₀.support, a ≤ q)
    {h : HSeries p} (hh : InR1 p h) :
    let β : HSeries p := tQ p (1 - (1 : ℚ) / (p : ℚ))
    let c₁ : HSeries p := asOp p β z₁₀
    (∀ x : HSeries p, InR1 p x → HeisRel p c₁ x → HeisRel p c₁ (h * x)) ↔
    ((∃ k : ZMod p, k ≠ 0 ∧ ∀ q ∈ (h - HahnSeries.single (0 : ℚ) k).support, (1 : ℚ) / (p : ℚ) - a ≤ q) ∨
     (∀ q ∈ h.support, 1 - a ≤ q)) := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  intro β c₁
  set α : ℚ := 1 - (1 : ℚ) / (p : ℚ)
  have hα0 : 0 < α := by
    have : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
    linarith
  have hαp : IsZInvP p α := isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩
  -- Helper: any `z₁` solving `asOp p β z₁ ≡ c₁` satisfies `∀ q < 1/p, z₁.coeff q = z₁₀.coeff q`,
  -- and for deep `y` (`supp(y) ≥ α`), `HeisRel p c₁ y ↔ ∃ z₂, asOp p β z₂ ≡ z₁₀ * y`!
  have hdeep_iff (y : HSeries p) (hy : InR1 p y) (hy_deep : ∀ q ∈ y.support, α ≤ q) :
      HeisRel p c₁ y ↔ ∃ z₂ : HSeries p, InR1 p z₂ ∧ TruncEq (asOp p β z₂) (z₁₀ * y) := by
    constructor
    · rintro ⟨z₁, z₂, hz₁, hz₂, h1, h2⟩
      have hcan := nested_heisenberg_deep_canonical p hy hz₁ hz₁₀ hy_deep h1 (truncEq_refl c₁)
      exact ⟨z₂, hz₂, truncEq_trans h2 hcan⟩
    · rintro ⟨z₂, hz₂, h2⟩
      exact ⟨z₁₀, z₂, hz₁₀, hz₂, truncEq_refl c₁, h2⟩
  constructor
  · intro hstab
    by_cases hh0 : h.coeff 0 = 0
    · -- Subcase A (`h.coeff 0 = 0`): must have `∀ q ∈ h.support, 1 - a ≤ q`!
      right
      by_contra hnot; push Not at hnot
      let S := hh.2.toFinset.filter (fun q => q < 1 - a)
      have hSne : S.Nonempty := by
        obtain ⟨q, hq, hlt⟩ := hnot
        exact ⟨q, Finset.mem_filter.mpr ⟨hh.2.mem_toFinset.mpr hq, hlt⟩⟩
      let γ := S.min' hSne
      have hγ_mem : γ ∈ h.support := hh.2.mem_toFinset.mp (Finset.mem_filter.mp (Finset.min'_mem S hSne)).1
      have hγ_lt : γ < 1 - a := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hγ_nn := (hh.1 γ hγ_mem).1
      have hγ_pos : 0 < γ := lt_of_le_of_ne hγ_nn (fun h0 => (mem_supp.mp hγ_mem) (by rw [← h0]; exact hh0))
      have hγ_ge : ∀ q ∈ h.support, γ ≤ q := by
        intro q hq
        by_cases hlt : q < 1 - a
        · exact Finset.min'_le S q (Finset.mem_filter.mpr ⟨hh.2.mem_toFinset.mpr hq, hlt⟩)
        · linarith
      obtain ⟨x, z₂, qstar, cstar, hx_R1, hz₂_R1, hq0, hq1, hqp, hcne, hsol_x, hsingle, hdeep, _⟩ :=
        exists_single_monomial_separator p ha0 ha_lt hap hγ_pos (by linarith) (hh.1 γ hγ_mem).2
          hz₁₀ hz₁₀_c hz₁₀_ge hh (mem_supp.mp hγ_mem) hγ_ge
      have hx_rel : HeisRel p c₁ x := ⟨z₁₀, z₂, hz₁₀, hz₂_R1, truncEq_refl c₁, hsol_x⟩
      have hhx_rel := hstab x hx_R1 hx_rel
      obtain ⟨w₂, hw₂_R1, hw₂_sol⟩ := (hdeep_iff (h * x) (inR1_mul hh hx_R1) (fun q hq => (hdeep q hq).le)).mp hhx_rel
      exact R1_crit_single_monomial_not_solvable p hq0 hq1 hqp hcne
        ⟨w₂, hw₂_R1, truncEq_trans hw₂_sol hsingle⟩
    · -- Subcase B (`h.coeff 0 = k ≠ 0`): must have `∀ q ∈ (h - C k).support, 1/p - a ≤ q`!
      left
      let k : ZMod p := h.coeff 0
      refine ⟨k, hh0, ?_⟩
      let r : HSeries p := h - HahnSeries.single (0 : ℚ) k
      have hr_R1 : InR1 p r := inR1_sub hh (inR1_single le_rfl (isZInvP_zero p) k)
      have hr0 : r.coeff 0 = 0 := by
        dsimp only [r]; rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_self]
      by_contra hnot; push Not at hnot
      let S := hr_R1.2.toFinset.filter (fun q => q < (1 : ℚ) / (p : ℚ) - a)
      have hSne : S.Nonempty := by
        obtain ⟨q, hq, hlt⟩ := hnot
        exact ⟨q, Finset.mem_filter.mpr ⟨hr_R1.2.mem_toFinset.mpr hq, hlt⟩⟩
      let γ := S.min' hSne
      have hγ_mem : γ ∈ r.support := hr_R1.2.mem_toFinset.mp (Finset.mem_filter.mp (Finset.min'_mem S hSne)).1
      have hγ_lt : γ < (1 : ℚ) / (p : ℚ) - a := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hγ_nn := (hr_R1.1 γ hγ_mem).1
      have hγ_pos : 0 < γ := lt_of_le_of_ne hγ_nn (fun h0 => (mem_supp.mp hγ_mem) (by rw [← h0]; exact hr0))
      have hγ_ge : ∀ q ∈ r.support, γ ≤ q := by
        intro q hq
        by_cases hlt : q < (1 : ℚ) / (p : ℚ) - a
        · exact Finset.min'_le S q (Finset.mem_filter.mpr ⟨hr_R1.2.mem_toFinset.mpr hq, hlt⟩)
        · linarith
      have haγ_lt1 : a + γ < 1 := by
        have : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
        linarith
      obtain ⟨x, z₂, qstar, cstar, hx_R1, hz₂_R1, hq0, hq1, hqp, hcne, hsol_x, hsingle, _, hx_deep⟩ :=
        exists_single_monomial_separator p ha0 ha_lt hap hγ_pos haγ_lt1 (hr_R1.1 γ hγ_mem).2
          hz₁₀ hz₁₀_c hz₁₀_ge hr_R1 (mem_supp.mp hγ_mem) hγ_ge
      have hx_rel : HeisRel p c₁ x := ⟨z₁₀, z₂, hz₁₀, hz₂_R1, truncEq_refl c₁, hsol_x⟩
      have hhx_rel := hstab x hx_R1 hx_rel
      have hhx_deep : ∀ q ∈ (h * x).support, α ≤ q := by
        intro q hq; rw [mem_supp, HahnSeries.coeff_mul] at hq
        obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
        rw [Finset.mem_antidiagonal] at ht
        linarith [(hh.1 t.1 ht.1).1, (hx_deep hγ_lt t.2 ht.2.1).le, ht.2.2]
      obtain ⟨w₂, hw₂_R1, hw₂_sol⟩ := (hdeep_iff (h * x) (inR1_mul hh hx_R1) hhx_deep).mp hhx_rel
      -- Subtract `k * z₂`: `asOp p β (w₂ - C k * z₂) ≡ z₁₀ * (r * x) ≡ single qstar cstar`!
      let ck : HSeries p := HahnSeries.single (0 : ℚ) k
      let diff_z : HSeries p := w₂ - ck * z₂
      have hdiff_R1 : InR1 p diff_z := inR1_sub hw₂_R1 (inR1_mul (inR1_single le_rfl (isZInvP_zero p) k) hz₂_R1)
      have hdiff_sol : TruncEq (asOp p β diff_z) (HahnSeries.single qstar cstar) := by
        have hlin : asOp p β diff_z = asOp p β w₂ - ck * asOp p β z₂ := by
          unfold asOp; dsimp only [diff_z, ck]
          rw [sub_pow_char, mul_pow, HahnSeries.single_pow, nsmul_eq_mul, mul_zero, ZMod.pow_card]
          ring
        have hsplit : z₁₀ * (h * x) - ck * (z₁₀ * x) = z₁₀ * (r * x) := by dsimp only [r, ck]; ring
        intro q hq
        rw [hlin, HahnSeries.coeff_sub, hw₂_sol q hq]
        have hck_sol : (ck * asOp p β z₂).coeff q = (ck * (z₁₀ * x)).coeff q := by
          dsimp only [ck]; rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, sub_zero, hsol_x q hq]
        rw [hck_sol, ← HahnSeries.coeff_sub, hsplit, hsingle q hq]
      exact R1_crit_single_monomial_not_solvable p hq0 hq1 hqp hcne ⟨diff_z, hdiff_R1, hdiff_sol⟩
  · -- Backward direction (`⇐`): pure 15-line algebra!
    rintro (⟨k, hk_ne, hr_ge⟩ | hh_deep) x hx ⟨z₁, z₂, hz₁, hz₂, h1, h2⟩
    · -- Case 1: `h = C k + r` with `supp(r) ≥ 1/p - a`, so `h` is a unit and `δ = -(z₁ * r) * h⁻¹ ∈ ker(A_β)`!
      have hz₁_ge : ∀ q ∈ z₁.support, a ≤ q := by
        intro q hq
        by_contra hlt
        have hker : TruncEq (asOp p β (z₁ - z₁₀)) 0 := by
          intro y hy
          have hlin : asOp p β (z₁ - z₁₀) = asOp p β z₁ - asOp p β z₁₀ := by
            unfold asOp; rw [sub_pow_char, mul_sub]; ring
          rw [hlin, HahnSeries.coeff_sub, HahnSeries.coeff_zero, h1 y hy, sub_self]
        have hvan := (R1_crit_kernel_iff p (inR1_sub hz₁ hz₁₀)).mp hker q (lt_trans (not_le.mp hlt) ha_lt)
        rw [HahnSeries.coeff_sub] at hvan
        have h0 : z₁₀.coeff q = 0 := by by_contra hne; linarith [hz₁₀_ge q (mem_supp.mpr hne)]
        rw [h0, sub_zero] at hvan
        exact (mem_supp.mp hq) hvan
      let r : HSeries p := h - HahnSeries.single (0 : ℚ) k
      have hr_R1 : InR1 p r := inR1_sub hh (inR1_single le_rfl (isZInvP_zero p) k)
      have hh0 : h.coeff 0 = k := by
        have hr0 : r.coeff 0 = 0 := by
          by_contra hne; linarith [hr_ge 0 (mem_supp.mpr hne)]
        dsimp only [r] at hr0; rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same] at hr0
        exact sub_eq_zero.mp hr0
      obtain ⟨hinv, hhinv_R1, _, hh_mul⟩ := R1_unit_inv_general p hh (by rw [hh0]; exact hk_ne)
      let δ : HSeries p := -(z₁ * r) * hinv
      have hδ_R1 : InR1 p δ := inR1_mul (inR1_neg (inR1_mul hz₁ hr_R1)) hhinv_R1
      have hδ_ge : ∀ q ∈ δ.support, (1 : ℚ) / (p : ℚ) ≤ q := by
        intro q hq; dsimp only [δ] at hq
        rw [mem_supp, HahnSeries.coeff_mul] at hq
        obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
        rw [Finset.mem_antidiagonal] at ht
        have ht1 := ht.1; rw [mem_supp, HahnSeries.coeff_neg, neg_ne_zero, HahnSeries.coeff_mul] at ht1
        obtain ⟨s, hs, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht1
        rw [Finset.mem_antidiagonal] at hs
        linarith [hz₁_ge s.1 hs.1, hr_ge s.2 hs.2.1, (hhinv_R1.1 t.2 ht.2.1).1, hs.2.2, ht.2.2]
      have hδ_ker : TruncEq (asOp p β δ) 0 :=
        (R1_crit_kernel_iff p hδ_R1).mpr fun q hq => by by_contra hne; linarith [hδ_ge q (mem_supp.mpr hne)]
      let ck : HSeries p := HahnSeries.single (0 : ℚ) k
      refine ⟨z₁ + δ, ck * z₂, inR1_add hz₁ hδ_R1,
        inR1_mul (inR1_single le_rfl (isZInvP_zero p) k) hz₂, ?_, ?_⟩
      · intro q hq
        have hlin : asOp p β (z₁ + δ) = asOp p β z₁ + asOp p β δ := by
          unfold asOp; rw [add_pow_char, mul_add]; ring
        rw [hlin, HahnSeries.coeff_add, h1 q hq, hδ_ker q hq, HahnSeries.coeff_zero, add_zero]
      · have hlhs : asOp p β (ck * z₂) = ck * asOp p β z₂ := by
          unfold asOp; dsimp only [ck]
          rw [mul_pow, HahnSeries.single_pow, nsmul_eq_mul, mul_zero, ZMod.pow_card]; ring
        have hzh : TruncEq ((z₁ + δ) * h) (ck * z₁) := by
          have hrew : (z₁ + δ) * h = ck * z₁ + z₁ * r * (1 - h * hinv) := by
            dsimp only [δ, r, ck]; ring
          rw [hrew]
          have h1m : TruncEq (1 - h * hinv) 0 := fun q hq => by
            rw [HahnSeries.coeff_sub, HahnSeries.coeff_zero, hh_mul q hq, sub_self]
          have hprod0 := truncEq_mul_nonneg
            (fun q hq => ((inR1_mul hz₁ hr_R1).1 q hq).1) (fun q hq => ((inR1_mul hz₁ hr_R1).1 q hq).1)
            (fun q hq => ((inR1_sub (inR1_one p) (inR1_mul hh hhinv_R1)).1 q hq).1)
            (fun q hq => ((inR1_zero p).1 q hq).1) (truncEq_refl _) h1m
          intro q hq
          rw [HahnSeries.coeff_add, hprod0 q hq, mul_zero, HahnSeries.coeff_zero, add_zero]
        have hrhs : TruncEq ((z₁ + δ) * (h * x)) (ck * (z₁ * x)) := by
          have hassoc : (z₁ + δ) * (h * x) = ((z₁ + δ) * h) * x := by ring
          have hassoc2 : ck * (z₁ * x) = (ck * z₁) * x := by ring
          rw [hassoc, hassoc2]
          exact truncEq_mul_nonneg
            (fun q hq => ((inR1_mul (inR1_add hz₁ hδ_R1) hh).1 q hq).1)
            (fun q hq => ((inR1_mul (inR1_single le_rfl (isZInvP_zero p) k) hz₁).1 q hq).1)
            (fun q hq => (hx.1 q hq).1) (fun q hq => (hx.1 q hq).1) hzh (truncEq_refl x)
        intro q hq
        rw [hlhs, hrhs q hq]
        dsimp only [ck]; rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, sub_zero, h2 q hq]
    · -- Case 2: `∀ q ∈ h.support, 1 - a ≤ q`, so `z₁ * (h * x) ≡ 0 (mod t)`, solved by `(z₁, 0)`!
      have hz₁_ge : ∀ q ∈ z₁.support, a ≤ q := by
        intro q hq
        by_contra hlt
        have hker : TruncEq (asOp p β (z₁ - z₁₀)) 0 := by
          intro y hy
          have hlin : asOp p β (z₁ - z₁₀) = asOp p β z₁ - asOp p β z₁₀ := by
            unfold asOp; rw [sub_pow_char, mul_sub]; ring
          rw [hlin, HahnSeries.coeff_sub, HahnSeries.coeff_zero, h1 y hy, sub_self]
        have hvan := (R1_crit_kernel_iff p (inR1_sub hz₁ hz₁₀)).mp hker q (lt_trans (not_le.mp hlt) ha_lt)
        rw [HahnSeries.coeff_sub] at hvan
        have h0 : z₁₀.coeff q = 0 := by by_contra hne; linarith [hz₁₀_ge q (mem_supp.mpr hne)]
        rw [h0, sub_zero] at hvan
        exact (mem_supp.mp hq) hvan
      refine ⟨z₁, 0, hz₁, inR1_zero p, h1, ?_⟩
      have h0 : asOp p β 0 = 0 := by unfold asOp; rw [zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, sub_zero]
      rw [h0]
      intro q hq; rw [HahnSeries.coeff_zero]; symm; by_contra hne
      rw [HahnSeries.coeff_mul] at hne
      obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finset.mem_antidiagonal] at ht
      have ht2 := ht.2.1; rw [mem_supp, HahnSeries.coeff_mul] at ht2
      obtain ⟨s, hs, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht2
      rw [Finset.mem_antidiagonal] at hs
      linarith [hz₁_ge t.1 ht.1, hh_deep s.1 hs.1, (hx.1 s.2 hs.2.1).1, ht.2.2, hs.2.2]

/-- **PROBE C — THEOREM 3D (Exact Kernel Inclusion Classification of $E(c_1, \cdot)$ — ALL Primes $p$):**
For EVERY prime $p$ and ANY $z_1, z_1' \in R_1$ (with $c_1 = \mathcal{A}_\beta(z_1)$, $c_1' = \mathcal{A}_\beta(z_1')$):
$$\bigl(\forall x \in R_1,\; E(c_1, x) \to E(c_1', x)\bigr) \;\Longleftrightarrow\;
\exists k \in \mathbb{F}_p,\; \forall q < \tfrac{1}{p},\; z_1'.\mathrm{coeff}\;q = k \cdot z_1.\mathrm{coeff}\;q!$$
Thus kernel inclusion collapses purely to $\mathbb{F}_p$-proportionality modulo $\mathfrak{m}_{R_1}^{1/p}$! -/
theorem R1_heisenberg_kernel_inclusion_iff (p : ℕ) [Fact p.Prime]
    {z₁ z₁' : HSeries p} (hz₁ : InR1 p z₁) (hz₁' : InR1 p z₁') :
    let β : HSeries p := tQ p (1 - (1 : ℚ) / (p : ℚ))
    (∀ x : HSeries p, InR1 p x → HeisRel p (asOp p β z₁) x → HeisRel p (asOp p β z₁') x) ↔
    ∃ k : ZMod p, ∀ q : ℚ, q < (1 : ℚ) / (p : ℚ) → z₁'.coeff q = k * z₁.coeff q := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  intro β
  set α : ℚ := 1 - (1 : ℚ) / (p : ℚ)
  have hα0 : 0 < α := by
    have : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
    linarith
  have hαp : IsZInvP p α := isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩
  have h1p_lt1 : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
  have hdeep_iff (z0 : HSeries p) (hz0 : InR1 p z0) (y : HSeries p) (hy : InR1 p y)
      (hy_deep : ∀ q ∈ y.support, α ≤ q) :
      HeisRel p (asOp p β z0) y ↔ ∃ z₂ : HSeries p, InR1 p z₂ ∧ TruncEq (asOp p β z₂) (z0 * y) := by
    constructor
    · rintro ⟨w₁, w₂, hw₁, hw₂, h1, h2⟩
      exact ⟨w₂, hw₂, truncEq_trans h2 (nested_heisenberg_deep_canonical p hy hw₁ hz0 hy_deep h1 (truncEq_refl _))⟩
    · rintro ⟨w₂, hw₂, h2⟩
      exact ⟨z0, w₂, hz0, hw₂, truncEq_refl _, h2⟩
  constructor
  · intro hincl
    -- Helper: if ANY `w ∈ R_1` has a nonzero coeff `< 1/p`, and `z` has NO support `< w_min`, we can isolate `w_min`!
    by_cases hz1_zero : ∀ q : ℚ, q < (1 : ℚ) / (p : ℚ) → z₁.coeff q = 0
    · -- `z₁ ∈ ker(A_β)`, so `c₁ ≡ 0` and `HeisRel p c₁ x` holds for ALL `x`!
      refine ⟨0, fun q hq => ?_⟩
      rw [zero_mul]
      by_contra hne
      -- Find min support element `a' < 1/p` of `z₁'`!
      let S := hz₁'.2.toFinset.filter (fun y => y < (1 : ℚ) / (p : ℚ))
      have hSne : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hz₁'.2.mem_toFinset.mpr (mem_supp.mpr hne), hq⟩⟩
      let a' := S.min' hSne
      have ha'_mem : a' ∈ z₁'.support := hz₁'.2.mem_toFinset.mp (Finset.mem_filter.mp (Finset.min'_mem S hSne)).1
      have ha'_lt : a' < (1 : ℚ) / (p : ℚ) := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have ha'_ge : ∀ y ∈ z₁'.support, a' ≤ y := fun y hy => by
        by_cases hlt : y < (1 : ℚ) / (p : ℚ)
        · exact Finset.min'_le S y (Finset.mem_filter.mpr ⟨hz₁'.2.mem_toFinset.mpr hy, hlt⟩)
        · linarith
      -- Isolate `a'` using `x := t^{1 - a' - 1/p^M}` (deep!)
      let r_hi := z₁' - HahnSeries.single a' (z₁'.coeff a')
      have hr_hi_R1 : InR1 p r_hi := inR1_sub hz₁' (inR1_single (hz₁'.1 a' ha'_mem).1 (hz₁'.1 a' ha'_mem).2 _)
      obtain ⟨η, hη_pos, hr_ge⟩ : ∃ η : ℚ, 0 < η ∧ ∀ y ∈ r_hi.support, a' + η ≤ y := by
        by_cases hempty : r_hi.support = ∅
        · exact ⟨1, one_pos, fun y hy => by rw [hempty] at hy; exact hy.elim⟩
        · let Sr := hr_hi_R1.2.toFinset
          have hSr : Sr.Nonempty := by
            obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hempty
            exact ⟨y, hr_hi_R1.2.mem_toFinset.mpr hy⟩
          let qm := Sr.min' hSr
          have hqm_gt : a' < qm := by
            have hqm_m := hr_hi_R1.2.mem_toFinset.mp (Finset.min'_mem Sr hSr)
            have hge : a' ≤ qm := by
              dsimp only [r_hi] at hqm_m; rw [mem_supp, HahnSeries.coeff_sub] at hqm_m
              by_cases h1 : z₁'.coeff qm ≠ 0
              · exact ha'_ge qm (mem_supp.mpr h1)
              · push Not at h1; rw [h1, zero_sub, neg_ne_zero, HahnSeries.coeff_single] at hqm_m
                split_ifs at hqm_m with heq
                · linarith
                · exact (hqm_m rfl).elim
            by_contra hle; have hqeq : qm = a' := le_antisymm (not_lt.mp hle) hge
            change qm ∈ r_hi.support at hqm_m
            rw [hqeq, mem_supp] at hqm_m; apply hqm_m
            dsimp only [r_hi]; rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_self]
          refine ⟨qm - a', by linarith, fun y hy => by linarith [Finset.min'_le Sr y (hr_hi_R1.2.mem_toFinset.mpr hy)]⟩
      let Bnd : ℚ := min η ((1 : ℚ) / (p : ℚ) - a')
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
      let e : ℚ := 1 - a' - δ
      have he_deep : α < e := by
        have : δ < (1 : ℚ) / (p : ℚ) - a' := lt_of_lt_of_le hδ_lt (min_le_right _ _)
        dsimp only [α, e]; linarith
      have hx_R1 : InR1 p (tQ p e) :=
        inR1_single (by linarith) (isZInvP_sub (isZInvP_sub (isZInvP_one p) (hz₁'.1 a' ha'_mem).2) ⟨1, M, by simp [δ]⟩) 1
      have h1_rel : HeisRel p (asOp p β z₁) (tQ p e) := by
        refine ⟨0, 0, inR1_zero p, inR1_zero p, ?_, ?_⟩
        · have h0 : asOp p β 0 = 0 := by unfold asOp; rw [zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, sub_zero]
          rw [h0]; exact truncEq_symm ((R1_crit_kernel_iff p hz₁).mpr hz1_zero)
        · unfold asOp; rw [zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, zero_mul, sub_zero]
          exact truncEq_refl 0
      have h2_rel := hincl (tQ p e) hx_R1 h1_rel
      have hx_deep : ∀ y ∈ (tQ p e).support, α ≤ y := by
        intro y hy; rw [mem_supp, HahnSeries.coeff_single] at hy; split_ifs at hy with heq
        · linarith
        · exact (hy rfl).elim
      obtain ⟨w₂, hw₂_R1, hw₂_sol⟩ := (hdeep_iff z₁' hz₁' (tQ p e) hx_R1 hx_deep).mp h2_rel
      have hsingle : TruncEq (z₁' * tQ p e) (HahnSeries.single (1 - δ) (z₁'.coeff a')) := by
        have hdec : z₁' * tQ p e = HahnSeries.single (1 - δ) (z₁'.coeff a') + r_hi * tQ p e := by
          have hr_eq : z₁' = HahnSeries.single a' (z₁'.coeff a') + r_hi := by dsimp only [r_hi]; ring
          conv_lhs => rw [hr_eq, add_mul, HahnSeries.single_mul_single, mul_one]
          rw [show a' + e = 1 - δ by dsimp only [e]; ring]
        intro y hy; rw [hdec, HahnSeries.coeff_add]
        have hr0 : (r_hi * tQ p e).coeff y = 0 := by
          by_contra hne'; rw [mul_comm, HahnSeries.coeff_single_mul, one_mul] at hne'
          have h1 := hr_ge (y - e) (mem_supp.mpr hne')
          have h2 : δ < η := lt_of_lt_of_le hδ_lt (min_le_left _ _)
          dsimp only [e] at h1; linarith
        rw [hr0, add_zero]
      exact R1_crit_single_monomial_not_solvable p (by linarith [(hz₁'.1 a' ha'_mem).1, lt_of_lt_of_le hδ_lt (min_le_right _ _)])
        (by linarith) (isZInvP_sub (isZInvP_one p) ⟨1, M, by simp [δ]⟩) (mem_supp.mp ha'_mem)
        ⟨w₂, hw₂_R1, truncEq_trans hw₂_sol hsingle⟩
    · -- `z₁` has a nonzero coeff `< 1/p`: let `a < 1/p` be its minimum exponent!
      push Not at hz1_zero
      let S₁ := hz₁.2.toFinset.filter (fun y => y < (1 : ℚ) / (p : ℚ))
      have hS₁ne : S₁.Nonempty := by
        obtain ⟨q, hq, hne⟩ := hz1_zero
        exact ⟨q, Finset.mem_filter.mpr ⟨hz₁.2.mem_toFinset.mpr (mem_supp.mpr hne), hq⟩⟩
      let a := S₁.min' hS₁ne
      have ha_mem : a ∈ z₁.support := hz₁.2.mem_toFinset.mp (Finset.mem_filter.mp (Finset.min'_mem S₁ hS₁ne)).1
      have ha_lt : a < (1 : ℚ) / (p : ℚ) := (Finset.mem_filter.mp (Finset.min'_mem S₁ hS₁ne)).2
      have ha0 : 0 ≤ a := (hz₁.1 a ha_mem).1
      have hap : IsZInvP p a := (hz₁.1 a ha_mem).2
      have hz₁_ge : ∀ y ∈ z₁.support, a ≤ y := fun y hy => by
        by_cases hlt : y < (1 : ℚ) / (p : ℚ)
        · exact Finset.min'_le S₁ y (Finset.mem_filter.mpr ⟨hz₁.2.mem_toFinset.mpr hy, hlt⟩)
        · linarith
      let k : ZMod p := z₁'.coeff a * (z₁.coeff a)⁻¹
      refine ⟨k, fun q hq => ?_⟩
      let r : HSeries p := z₁' - HahnSeries.single (0 : ℚ) k * z₁
      have hr_R1 : InR1 p r := inR1_sub hz₁' (inR1_mul (inR1_single le_rfl (isZInvP_zero p) k) hz₁)
      have hr_a : r.coeff a = 0 := by
        dsimp only [r, k]; rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, sub_zero,
          mul_assoc, inv_mul_cancel₀ (mem_supp.mp ha_mem), mul_one, sub_self]
      suffices hvan : ∀ y : ℚ, y < (1 : ℚ) / (p : ℚ) → r.coeff y = 0 by
        have h0 := hvan q hq
        dsimp only [r] at h0; rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, sub_zero] at h0
        exact sub_eq_zero.mp h0
      by_contra hnot; push Not at hnot
      let Sr := hr_R1.2.toFinset.filter (fun y => y < (1 : ℚ) / (p : ℚ))
      have hSrne : Sr.Nonempty := by
        obtain ⟨y, hy, hne⟩ := hnot
        exact ⟨y, Finset.mem_filter.mpr ⟨hr_R1.2.mem_toFinset.mpr (mem_supp.mpr hne), hy⟩⟩
      let a' := Sr.min' hSrne
      have ha'_mem : a' ∈ r.support := hr_R1.2.mem_toFinset.mp (Finset.mem_filter.mp (Finset.min'_mem Sr hSrne)).1
      have ha'_lt : a' < (1 : ℚ) / (p : ℚ) := (Finset.mem_filter.mp (Finset.min'_mem Sr hSrne)).2
      have ha'_ge : ∀ y ∈ r.support, a' ≤ y := fun y hy => by
        by_cases hlt : y < (1 : ℚ) / (p : ℚ)
        · exact Finset.min'_le Sr y (Finset.mem_filter.mpr ⟨hr_R1.2.mem_toFinset.mpr hy, hlt⟩)
        · linarith
      have ha'_ne_a : a' ≠ a := fun heq => (mem_supp.mp ha'_mem) (by rw [heq]; exact hr_a)
      rcases lt_or_gt_of_ne ha'_ne_a with ha'_lt_a | ha_lt_a'
      · -- Case `a' < a`: take deep `x = t^{1 - a' - δ}` killing `z₁ * x ≡ 0` while isolating `r * x`!
        let r_hi := r - HahnSeries.single a' (r.coeff a')
        have hr_hi_R1 : InR1 p r_hi := inR1_sub hr_R1 (inR1_single (hr_R1.1 a' ha'_mem).1 (hr_R1.1 a' ha'_mem).2 _)
        obtain ⟨η, hη_pos, hr_hi_ge⟩ : ∃ η : ℚ, 0 < η ∧ ∀ y ∈ r_hi.support, a' + η ≤ y := by
          by_cases hempty : r_hi.support = ∅
          · exact ⟨1, one_pos, fun y hy => by rw [hempty] at hy; exact hy.elim⟩
          · let S2 := hr_hi_R1.2.toFinset
            have hS2 : S2.Nonempty := by
              obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hempty
              exact ⟨y, hr_hi_R1.2.mem_toFinset.mpr hy⟩
            let qm := S2.min' hS2
            have hqm_gt : a' < qm := by
              have hqm_m := hr_hi_R1.2.mem_toFinset.mp (Finset.min'_mem S2 hS2)
              have hge : a' ≤ qm := by
                dsimp only [r_hi] at hqm_m; rw [mem_supp, HahnSeries.coeff_sub] at hqm_m
                by_cases h1 : r.coeff qm ≠ 0
                · exact ha'_ge qm (mem_supp.mpr h1)
                · push Not at h1; rw [h1, zero_sub, neg_ne_zero, HahnSeries.coeff_single] at hqm_m
                  split_ifs at hqm_m with heq
                  · linarith
                  · exact (hqm_m rfl).elim
              by_contra hle; have hqeq : qm = a' := le_antisymm (not_lt.mp hle) hge
              change qm ∈ r_hi.support at hqm_m
              rw [hqeq, mem_supp] at hqm_m; apply hqm_m
              dsimp only [r_hi]; rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_self]
            refine ⟨qm - a', by linarith, fun y hy => by linarith [Finset.min'_le S2 y (hr_hi_R1.2.mem_toFinset.mpr hy)]⟩
        let Bnd : ℚ := min (min (a - a') η) ((1 : ℚ) / (p : ℚ) - a')
        have hBnd_pos : 0 < Bnd := lt_min (lt_min (by linarith) hη_pos) (by linarith)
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
        let e : ℚ := 1 - a' - δ
        have he_deep : α < e := by
          have : δ < (1 : ℚ) / (p : ℚ) - a' := lt_of_lt_of_le hδ_lt (min_le_right _ _)
          dsimp only [α, e]; linarith
        have hx_R1 : InR1 p (tQ p e) :=
          inR1_single (by linarith) (isZInvP_sub (isZInvP_sub (isZInvP_one p) (hr_R1.1 a' ha'_mem).2) ⟨1, M, by simp [δ]⟩) 1
        have hz1x_0 : TruncEq (z₁ * tQ p e) 0 := by
          intro y hy; rw [HahnSeries.coeff_zero]; by_contra hne
          rw [mul_comm, HahnSeries.coeff_single_mul, one_mul] at hne
          have h1 := hz₁_ge (y - e) (mem_supp.mpr hne)
          have h2 : δ < a - a' := lt_of_lt_of_le hδ_lt (le_trans (min_le_left _ _) (min_le_left _ _))
          dsimp only [e] at h1; linarith
        have h1_rel : HeisRel p (asOp p β z₁) (tQ p e) := by
          refine ⟨z₁, 0, hz₁, inR1_zero p, truncEq_refl _, ?_⟩
          have h0 : asOp p β 0 = 0 := by unfold asOp; rw [zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, sub_zero]
          rw [h0]; exact truncEq_symm hz1x_0
        have h2_rel := hincl (tQ p e) hx_R1 h1_rel
        have hx_deep : ∀ y ∈ (tQ p e).support, α ≤ y := by
          intro y hy; rw [mem_supp, HahnSeries.coeff_single] at hy; split_ifs at hy with heq
          · linarith
          · exact (hy rfl).elim
        obtain ⟨w₂, hw₂_R1, hw₂_sol⟩ := (hdeep_iff z₁' hz₁' (tQ p e) hx_R1 hx_deep).mp h2_rel
        have hsingle : TruncEq (z₁' * tQ p e) (HahnSeries.single (1 - δ) (r.coeff a')) := by
          have hz'_eq : z₁' * tQ p e = HahnSeries.single (0 : ℚ) k * (z₁ * tQ p e) +
              HahnSeries.single (1 - δ) (r.coeff a') + r_hi * tQ p e := by
            have hr_eq : r = HahnSeries.single a' (r.coeff a') + r_hi := by dsimp only [r_hi]; ring
            have h1 : z₁' = HahnSeries.single (0 : ℚ) k * z₁ + r := by dsimp only [r]; ring
            have hre : r * tQ p e = HahnSeries.single (1 - δ) (r.coeff a') + r_hi * tQ p e := by
              conv_lhs => rw [hr_eq]
              rw [add_mul, HahnSeries.single_mul_single, mul_one]
              rw [show a' + e = 1 - δ by dsimp only [e]; ring]
            calc z₁' * tQ p e = (HahnSeries.single (0 : ℚ) k * z₁ + r) * tQ p e := by rw [h1]
              _ = HahnSeries.single (0 : ℚ) k * (z₁ * tQ p e) + r * tQ p e := by ring
              _ = HahnSeries.single (0 : ℚ) k * (z₁ * tQ p e) +
                  (HahnSeries.single (1 - δ) (r.coeff a') + r_hi * tQ p e) := by rw [hre]
              _ = HahnSeries.single (0 : ℚ) k * (z₁ * tQ p e) +
                  HahnSeries.single (1 - δ) (r.coeff a') + r_hi * tQ p e := by ring
          intro y hy; rw [hz'_eq, HahnSeries.coeff_add, HahnSeries.coeff_add]
          have h10 : (HahnSeries.single (0 : ℚ) k * (z₁ * tQ p e)).coeff y = 0 := by
            rw [HahnSeries.coeff_single_mul, sub_zero, hz1x_0 y hy, HahnSeries.coeff_zero, mul_zero]
          have hr0 : (r_hi * tQ p e).coeff y = 0 := by
            by_contra hne'; rw [mul_comm, HahnSeries.coeff_single_mul, one_mul] at hne'
            have h1 := hr_hi_ge (y - e) (mem_supp.mpr hne')
            have h2 : δ < η := lt_of_lt_of_le hδ_lt (le_trans (min_le_left _ _) (min_le_right _ _))
            dsimp only [e] at h1; linarith
          rw [h10, hr0, zero_add, add_zero]
        exact R1_crit_single_monomial_not_solvable p
          (by linarith [(hr_R1.1 a' ha'_mem).1, lt_of_lt_of_le hδ_lt (min_le_right _ _)])
          (by linarith) (isZInvP_sub (isZInvP_one p) ⟨1, M, by simp [δ]⟩) (mem_supp.mp ha'_mem)
          ⟨w₂, hw₂_R1, truncEq_trans hw₂_sol hsingle⟩
      · -- Case `a < a' < 1/p`: define `h_ratio := (tQ (-a) * r) * u₁⁻¹` with min exponent `γ = a' - a ∈ (0, 1/p - a)`
        -- and apply `exists_single_monomial_separator` directly!
        let u₁ : HSeries p := tQ p (-a) * z₁
        have hu₁_R1 : InR1 p u₁ := by
          refine ⟨fun y hy => ?_, support_finite_mul (support_finite_single (-a) 1) hz₁.2⟩
          dsimp only [u₁] at hy; rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hy
          refine ⟨by linarith [hz₁_ge _ (mem_supp.mpr hy)], ?_⟩
          have hsub := isZInvP_sub (hz₁.1 _ (mem_supp.mpr hy)).2 hap; rwa [add_sub_cancel_right] at hsub
        have hu₁0 : u₁.coeff 0 ≠ 0 := by
          dsimp only [u₁]; rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, zero_add]
          exact mem_supp.mp ha_mem
        obtain ⟨u₁inv, hu₁inv_R1, hu₁inv0, hu₁_mul⟩ := R1_unit_inv_general p hu₁_R1 hu₁0
        let r_shift : HSeries p := tQ p (-a) * r
        have hr_shift_ge : ∀ y ∈ r_shift.support, a' - a ≤ y := by
          intro y hy; dsimp only [r_shift] at hy
          rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hy
          linarith [ha'_ge (y + a) (mem_supp.mpr hy)]
        have hr_shift_R1 : InR1 p r_shift := by
          refine ⟨fun y hy => ?_, support_finite_mul (support_finite_single (-a) 1) hr_R1.2⟩
          have hge := hr_shift_ge y hy
          dsimp only [r_shift] at hy; rw [mem_supp, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add] at hy
          refine ⟨by linarith, ?_⟩
          have hsub := isZInvP_sub (hr_R1.1 _ (mem_supp.mpr hy)).2 hap; rwa [add_sub_cancel_right] at hsub
        have hr_shift_c : r_shift.coeff (a' - a) = r.coeff a' := by
          dsimp only [r_shift]; rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, sub_add_cancel]
        let h_rat : HSeries p := r_shift * u₁inv
        have hh_rat_R1 : InR1 p h_rat := inR1_mul hr_shift_R1 hu₁inv_R1
        have hh_rat_ge : ∀ y ∈ h_rat.support, a' - a ≤ y := by
          intro y hy; dsimp only [h_rat] at hy; rw [mem_supp, HahnSeries.coeff_mul] at hy
          obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
          rw [Finset.mem_antidiagonal] at ht
          linarith [hr_shift_ge t.1 ht.1, (hu₁inv_R1.1 t.2 ht.2.1).1, ht.2.2]
        have hh_rat_c : h_rat.coeff (a' - a) ≠ 0 := by
          dsimp only [h_rat]; rw [HahnSeries.coeff_mul]
          rw [Finset.sum_eq_single (a' - a, (0 : ℚ))]
          · rw [hr_shift_c, hu₁inv0]
            exact mul_ne_zero (mem_supp.mp ha'_mem) (inv_ne_zero hu₁0)
          · intro t ht hne; rw [Finset.mem_antidiagonal] at ht
            exact absurd (Prod.ext (by linarith [hr_shift_ge t.1 ht.1, (hu₁inv_R1.1 t.2 ht.2.1).1, ht.2.2])
              (by linarith [hr_shift_ge t.1 ht.1, (hu₁inv_R1.1 t.2 ht.2.1).1, ht.2.2])) hne
          · intro hnot; exfalso; apply hnot
            rw [Finset.mem_antidiagonal]
            exact ⟨mem_supp.mpr (by rw [hr_shift_c]; exact mem_supp.mp ha'_mem),
              mem_supp.mpr (by rw [hu₁inv0]; exact inv_ne_zero hu₁0), add_zero _⟩
        have hz₁_hrat : TruncEq (z₁ * h_rat) r := by
          have hz₁_u₁ : z₁ = tQ p a * u₁ := by
            dsimp only [u₁]; rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
            exact (one_mul z₁).symm
          have htr : tQ p a * r_shift = r := by
            dsimp only [r_shift]; rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
            exact one_mul r
          have hassoc : z₁ * h_rat = r * (u₁ * u₁inv) := by
            rw [hz₁_u₁]; dsimp only [h_rat]
            calc tQ p a * u₁ * (r_shift * u₁inv) = (tQ p a * r_shift) * (u₁ * u₁inv) := by ring
              _ = r * (u₁ * u₁inv) := by rw [htr]
          rw [hassoc]
          simpa [mul_one] using truncEq_mul_nonneg (fun q hq => (hr_R1.1 q hq).1) (fun q hq => (hr_R1.1 q hq).1)
            (fun q hq => ((inR1_mul hu₁_R1 hu₁inv_R1).1 q hq).1) (fun q hq => ((inR1_one p).1 q hq).1)
            (truncEq_refl r) hu₁_mul
        obtain ⟨x, z₂, qstar, cstar, hx_R1, hz₂_R1, hq0, hq1, hqp, hcne, hsol_x, hsingle, _, hx_deep⟩ :=
          exists_single_monomial_separator p ha0 ha_lt hap (by linarith : 0 < a' - a)
            (by linarith : a + (a' - a) < 1) (isZInvP_sub (hr_R1.1 a' ha'_mem).2 hap)
            hz₁ (mem_supp.mp ha_mem) hz₁_ge hh_rat_R1 hh_rat_c hh_rat_ge
        have h1_rel : HeisRel p (asOp p β z₁) x := ⟨z₁, z₂, hz₁, hz₂_R1, truncEq_refl _, hsol_x⟩
        have h2_rel := hincl x hx_R1 h1_rel
        obtain ⟨w₂, hw₂_R1, hw₂_sol⟩ :=
          (hdeep_iff z₁' hz₁' x hx_R1 (fun y hy => (hx_deep (by linarith) y hy).le)).mp h2_rel
        let ck : HSeries p := HahnSeries.single (0 : ℚ) k
        let diff_z : HSeries p := w₂ - ck * z₂
        have hdiff_R1 : InR1 p diff_z := inR1_sub hw₂_R1 (inR1_mul (inR1_single le_rfl (isZInvP_zero p) k) hz₂_R1)
        have hrx_tr : TruncEq (r * x) (HahnSeries.single qstar cstar) := by
          have h1 := truncEq_mul_nonneg
            (fun y hy => ((inR1_mul hz₁ hh_rat_R1).1 y hy).1) (fun y hy => (hr_R1.1 y hy).1)
            (fun y hy => (hx_R1.1 y hy).1) (fun y hy => (hx_R1.1 y hy).1) hz₁_hrat (truncEq_refl x)
          rw [mul_assoc] at h1
          exact truncEq_trans (truncEq_symm h1) hsingle
        have hdiff_sol : TruncEq (asOp p β diff_z) (HahnSeries.single qstar cstar) := by
          have hlin : asOp p β diff_z = asOp p β w₂ - ck * asOp p β z₂ := by
            unfold asOp; dsimp only [diff_z, ck]
            rw [sub_pow_char, mul_pow, HahnSeries.single_pow, nsmul_eq_mul, mul_zero, ZMod.pow_card]; ring
          have hsplit : z₁' * x - ck * (z₁ * x) = r * x := by dsimp only [r, ck]; ring
          intro y hy
          rw [hlin, HahnSeries.coeff_sub, hw₂_sol y hy]
          have hck_sol : (ck * asOp p β z₂).coeff y = (ck * (z₁ * x)).coeff y := by
            dsimp only [ck]; rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, sub_zero, hsol_x y hy]
          rw [hck_sol, ← HahnSeries.coeff_sub, hsplit, hrx_tr y hy]
        exact R1_crit_single_monomial_not_solvable p hq0 hq1 hqp hcne ⟨diff_z, hdiff_R1, hdiff_sol⟩
  · -- Backward direction (`⇐`): pure 10-line linearity!
    rintro ⟨k, hk⟩ x _ ⟨w₁, w₂, hw₁, hw₂, h1, h2⟩
    let ck : HSeries p := HahnSeries.single (0 : ℚ) k
    have hker : TruncEq (asOp p β (z₁' - ck * z₁)) 0 :=
      (R1_crit_kernel_iff p (inR1_sub hz₁' (inR1_mul (inR1_single le_rfl (isZInvP_zero p) k) hz₁))).mpr
        (fun q hq => by
          rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, sub_zero, hk q hq, sub_self])
    have hc_eq : TruncEq (asOp p β z₁') (ck * asOp p β z₁) := by
      have hlin : asOp p β (z₁' - ck * z₁) = asOp p β z₁' - ck * asOp p β z₁ := by
        unfold asOp; dsimp only [ck]
        rw [sub_pow_char, mul_pow, HahnSeries.single_pow, nsmul_eq_mul, mul_zero, ZMod.pow_card]; ring
      intro q hq
      have h0 := hker q hq
      rw [hlin, HahnSeries.coeff_sub, HahnSeries.coeff_zero] at h0
      exact sub_eq_zero.mp h0
    refine ⟨ck * w₁, ck * w₂, inR1_mul (inR1_single le_rfl (isZInvP_zero p) k) hw₁,
      inR1_mul (inR1_single le_rfl (isZInvP_zero p) k) hw₂, ?_, ?_⟩
    · have hlin : asOp p β (ck * w₁) = ck * asOp p β w₁ := by
        unfold asOp; dsimp only [ck]
        rw [mul_pow, HahnSeries.single_pow, nsmul_eq_mul, mul_zero, ZMod.pow_card]; ring
      intro q hq
      rw [hlin, hc_eq q hq]
      dsimp only [ck]; rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, sub_zero, h1 q hq]
    · have hlin : asOp p β (ck * w₂) = ck * asOp p β w₂ := by
        unfold asOp; dsimp only [ck]
        rw [mul_pow, HahnSeries.single_pow, nsmul_eq_mul, mul_zero, ZMod.pow_card]; ring
      intro q hq
      rw [hlin, mul_assoc]
      dsimp only [ck]; rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, sub_zero, h2 q hq]

/-- **PROBE C — THEOREM 3E (Left Stabilizer Exact 1-Step Frobenius Shift — ALL Primes $p$):**
For EVERY prime $p$, EVERY $\alpha \in (0, 1/p^2] \cap \mathbb{Z}[1/p]$ (including NON-$p$-power
$\alpha$ like $3/16$ at $p = 2$ or $2/27$ at $p = 3$!), and EVERY unit $u_2 \in R_1$:
setting $c_2 := t^{1 - \alpha} u_2$, the 1-step Frobenius shift $h := t^{1 - p \alpha} u_2^p$
belongs to the $\forall$-quantified left stabilizer $\mathrm{Stab}_L(c_2)$:
$$\forall c_1 \in R_1,\quad E(c_1, c_2) \implies E(h \cdot c_1, c_2)!$$ -/
theorem R1_heisenberg_left_stabilizer_frob_shift (p : ℕ) [Fact p.Prime]
    {α : ℚ} (hα0 : 0 < α) (hα_le : α ≤ 1 / (p : ℚ) ^ 2) (hαp : IsZInvP p α)
    {u₂ : HSeries p} (hu₂ : InR1 p u₂) :
    let c₂ : HSeries p := tQ p (1 - α) * u₂
    let h : HSeries p := tQ p (1 - (p : ℚ) * α) * u₂ ^ p
    ∀ c₁ : HSeries p, InR1 p c₁ → HeisRel p c₁ c₂ → HeisRel p (h * c₁) c₂ := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  intro c₂ h c₁ hc₁ ⟨z₁, z₂, hz₁, hz₂, h1, h2⟩
  set β_exp : ℚ := 1 - (1 : ℚ) / (p : ℚ)
  let β : HSeries p := tQ p β_exp
  have hpα_le : (p : ℚ) * α ≤ (1 : ℚ) / (p : ℚ) := by
    have hm := mul_le_mul_of_nonneg_left hα_le hp_pos.le
    have heq : (p : ℚ) * (1 / (p : ℚ) ^ 2) = 1 / (p : ℚ) := by field_simp [hp_pos.ne']
    linarith
  have h1p_ge_α : α ≤ (1 : ℚ) / (p : ℚ) := by
    have h1 : (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / (p : ℚ) := by
      rw [div_le_div_iff₀ (pow_pos hp_pos 2) hp_pos]; nlinarith
    linarith
  -- Step 1: Since `supp(z₁ * c₂) ≥ 1 - α`, every element of `z₂.support` is `≥ (1 - α) / p`!
  have hz₂_ge : ∀ q ∈ z₂.support, (1 - α) / (p : ℚ) ≤ q := by
    by_contra hnot; push Not at hnot
    let S := hz₂.2.toFinset.filter (fun q => q < (1 - α) / (p : ℚ))
    have hSne : S.Nonempty := by
      obtain ⟨q, hq, hlt⟩ := hnot
      exact ⟨q, Finset.mem_filter.mpr ⟨hz₂.2.mem_toFinset.mpr hq, hlt⟩⟩
    let qm := S.min' hSne
    have hqm_mem : qm ∈ z₂.support := hz₂.2.mem_toFinset.mp (Finset.mem_filter.mp (Finset.min'_mem S hSne)).1
    have hqm_lt : qm < (1 - α) / (p : ℚ) := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hpqm_lt : (p : ℚ) * qm < 1 - α := by
      have hm := mul_lt_mul_of_pos_left hqm_lt hp_pos
      rwa [mul_div_cancel₀ _ hp_pos.ne'] at hm
    have heq := h2 ((p : ℚ) * qm) (by linarith)
    unfold asOp at heq
    rw [HahnSeries.coeff_sub, hahn_coeff_pow_prime, mul_div_cancel_left₀ qm hp_pos.ne',
      HahnSeries.coeff_single_mul, one_mul] at heq
    have hprev_lt : (p : ℚ) * qm - β_exp < qm := by
      have hqm_1p : qm < (1 : ℚ) / (p : ℚ) := by
        have : (1 - α) / (p : ℚ) < (1 : ℚ) / (p : ℚ) := div_lt_div_of_pos_right (by linarith) hp_pos
        linarith
      have hp1p : (p : ℚ) * ((1 : ℚ) / (p : ℚ)) = 1 := mul_one_div_cancel hp_pos.ne'
      dsimp only [β_exp]; nlinarith
    have hprev0 : z₂.coeff ((p : ℚ) * qm - β_exp) = 0 := by
      by_contra hne
      have hmem : (p : ℚ) * qm - β_exp ∈ S :=
        Finset.mem_filter.mpr ⟨hz₂.2.mem_toFinset.mpr (mem_supp.mpr hne), lt_trans hprev_lt hqm_lt⟩
      linarith [Finset.min'_le S _ hmem]
    have hrhs0 : (z₁ * c₂).coeff ((p : ℚ) * qm) = 0 := by
      by_contra hne; rw [HahnSeries.coeff_mul] at hne
      obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finset.mem_antidiagonal] at ht
      have ht2 := ht.2.1; dsimp only [c₂] at ht2
      rw [mem_supp, HahnSeries.coeff_single_mul, one_mul] at ht2
      linarith [(hz₁.1 t.1 ht.1).1, (hu₂.1 (t.2 - (1 - α)) (mem_supp.mpr ht2)).1, ht.2.2]
    rw [hprev0, sub_zero, hrhs0] at heq
    exact (mem_supp.mp hqm_mem) heq
  -- Step 2: Explicit witness `w₁ := t^{1/p - α} * z₁ * u₂ + z₂`, `w₂ := 0`!
  let w₁_main : HSeries p := tQ p ((1 : ℚ) / (p : ℚ) - α) * z₁ * u₂
  have hw₁_main_R1 : InR1 p w₁_main :=
    inR1_mul (inR1_mul (inR1_single (by linarith) (isZInvP_sub ⟨1, 1, by simp⟩ hαp) 1) hz₁) hu₂
  let w₁ : HSeries p := w₁_main + z₂
  refine ⟨w₁, 0, inR1_add hw₁_main_R1 hz₂, inR1_zero p, ?_, ?_⟩
  · -- Verify `asOp p β w₁ ≡ h * c₁ (mod t)`!
    have hpow_main : w₁_main ^ p = h * z₁ ^ p := by
      dsimp only [w₁_main, h]
      rw [mul_pow, mul_pow, HahnSeries.single_pow, nsmul_eq_mul, one_pow]
      have hexp : (p : ℚ) * ((1 : ℚ) / (p : ℚ) - α) = 1 - (p : ℚ) * α := by
        field_simp [hp_pos.ne']
      rw [hexp]; ring
    have hlin_main : β * w₁_main = z₁ * c₂ := by
      dsimp only [β, w₁_main, c₂, β_exp]
      calc tQ p (1 - (1 : ℚ) / (p : ℚ)) * (tQ p ((1 : ℚ) / (p : ℚ) - α) * z₁ * u₂)
          = (tQ p (1 - (1 : ℚ) / (p : ℚ)) * tQ p ((1 : ℚ) / (p : ℚ) - α)) * z₁ * u₂ := by ring
        _ = tQ p (1 - α) * z₁ * u₂ := by
          rw [HahnSeries.single_mul_single, one_mul,
            show (1 - (1 : ℚ) / (p : ℚ)) + ((1 : ℚ) / (p : ℚ) - α) = 1 - α by ring]
        _ = z₁ * (tQ p (1 - α) * u₂) := by ring
    have hh_R1 : InR1 p h :=
      inR1_mul (inR1_single (by
        have : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
        linarith) (isZInvP_sub (isZInvP_one p) (isZInvP_mul_p hαp)) 1) (inR1_pow hu₂ p)
    have hkill_hβ : TruncEq (h * (β * z₁)) 0 := by
      intro q hq; rw [HahnSeries.coeff_zero]; by_contra hne
      have hrew : h * (β * z₁) = tQ p (2 - (1 : ℚ) / (p : ℚ) - (p : ℚ) * α) * (u₂ ^ p * z₁) := by
        dsimp only [h, β, β_exp]
        calc tQ p (1 - (p : ℚ) * α) * u₂ ^ p * (tQ p (1 - (1 : ℚ) / (p : ℚ)) * z₁)
            = (tQ p (1 - (p : ℚ) * α) * tQ p (1 - (1 : ℚ) / (p : ℚ))) * (u₂ ^ p * z₁) := by ring
          _ = tQ p (2 - (1 : ℚ) / (p : ℚ) - (p : ℚ) * α) * (u₂ ^ p * z₁) := by
            rw [HahnSeries.single_mul_single, one_mul,
              show (1 - (p : ℚ) * α) + (1 - (1 : ℚ) / (p : ℚ)) =
                2 - (1 : ℚ) / (p : ℚ) - (p : ℚ) * α by ring]
      rw [hrew, HahnSeries.coeff_single_mul, one_mul] at hne
      have hnn := ((inR1_mul (inR1_pow hu₂ p) hz₁).1 _ (mem_supp.mpr hne)).1
      have h2p : (1 : ℚ) ≤ 2 - (1 : ℚ) / (p : ℚ) - (p : ℚ) * α := by
        have h1 : (2 : ℚ) / (p : ℚ) ≤ 1 := by rw [div_le_one hp_pos]; exact hp2
        have h2 : (1 : ℚ) / (p : ℚ) + (1 : ℚ) / (p : ℚ) = 2 / (p : ℚ) := by ring
        linarith
      linarith
    intro q hq
    have hlin : asOp p β w₁ = h * z₁ ^ p - z₁ * c₂ + asOp p β z₂ := by
      unfold asOp; dsimp only [w₁]
      rw [add_pow_char, mul_add, hpow_main, hlin_main]; ring
    rw [hlin, HahnSeries.coeff_add, HahnSeries.coeff_sub, h2 q hq]
    have hcancel : (h * z₁ ^ p).coeff q - (z₁ * c₂).coeff q + (z₁ * c₂).coeff q = (h * z₁ ^ p).coeff q := by ring
    rw [hcancel]
    have htr_mul := truncEq_mul_nonneg (fun y hy => (hh_R1.1 y hy).1) (fun y hy => (hh_R1.1 y hy).1)
      (fun y hy => ((inR1_sub (inR1_pow hz₁ p) (inR1_mul (inR1_single (by
        have : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
        linarith) (isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩) 1) hz₁)).1 y hy).1)
      (fun y hy => (hc₁.1 y hy).1) (truncEq_refl h) h1
    rw [← htr_mul q hq]
    rw [mul_sub, HahnSeries.coeff_sub, hkill_hβ q hq, HahnSeries.coeff_zero, sub_zero]
  · -- Verify `w₁ * c₂ ≡ 0 (mod t)`!
    have h0 : asOp p β 0 = 0 := by unfold asOp; rw [zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, sub_zero]
    rw [h0]
    intro q hq; rw [HahnSeries.coeff_zero]; symm
    dsimp only [w₁]; rw [add_mul, HahnSeries.coeff_add]
    have h10 : (w₁_main * c₂).coeff q = 0 := by
      have hrew : w₁_main * c₂ = tQ p (1 + (1 : ℚ) / (p : ℚ) - 2 * α) * (z₁ * u₂ * u₂) := by
        dsimp only [w₁_main, c₂]
        calc tQ p ((1 : ℚ) / (p : ℚ) - α) * z₁ * u₂ * (tQ p (1 - α) * u₂)
            = (tQ p ((1 : ℚ) / (p : ℚ) - α) * tQ p (1 - α)) * (z₁ * u₂ * u₂) := by ring
          _ = tQ p (1 + (1 : ℚ) / (p : ℚ) - 2 * α) * (z₁ * u₂ * u₂) := by
            rw [HahnSeries.single_mul_single, one_mul,
              show ((1 : ℚ) / (p : ℚ) - α) + (1 - α) =
                1 + (1 : ℚ) / (p : ℚ) - 2 * α by ring]
      rw [hrew]; by_contra hne
      rw [HahnSeries.coeff_single_mul, one_mul] at hne
      have hnn := ((inR1_mul (inR1_mul hz₁ hu₂) hu₂).1 _ (mem_supp.mpr hne)).1
      have h2α : 2 * α ≤ (1 : ℚ) / (p : ℚ) := by
        have h1 : 2 / (p : ℚ) ^ 2 ≤ 1 / (p : ℚ) := by
          rw [div_le_div_iff₀ (pow_pos hp_pos 2) hp_pos]; nlinarith
        have h2 : 2 * (1 / (p : ℚ) ^ 2) = 2 / (p : ℚ) ^ 2 := by ring
        linarith
      linarith
    have h20 : (z₂ * c₂).coeff q = 0 := by
      by_contra hne; rw [HahnSeries.coeff_mul] at hne
      obtain ⟨t, ht, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finset.mem_antidiagonal] at ht
      have ht1 := hz₂_ge t.1 ht.1
      have ht2 := ht.2.1; dsimp only [c₂] at ht2
      rw [mem_supp, HahnSeries.coeff_single_mul, one_mul] at ht2
      have hnn := (hu₂.1 (t.2 - (1 - α)) (mem_supp.mpr ht2)).1
      -- Check `(1 - α) / p + (1 - α) ≥ 1`, i.e., `1 + 1/p - α * (1 + 1/p) ≥ 1`!
      have hge1 : (1 : ℚ) ≤ (1 - α) / (p : ℚ) + (1 - α) := by
        have h1 : (p : ℚ) ^ 2 * α ≤ 1 := by
          have hm := mul_le_mul_of_nonneg_left hα_le (pow_pos hp_pos 2).le
          rwa [mul_one_div_cancel (pow_pos hp_pos 2).ne'] at hm
        have h2 : (p : ℚ) ^ 3 * ((1 - α) / (p : ℚ) + (1 - α)) =
            (p : ℚ) ^ 3 + (p : ℚ) ^ 2 - (p : ℚ) * ((p : ℚ) ^ 2 * α) - (p : ℚ) ^ 2 * α := by
          field_simp [hp_pos.ne']; ring
        have h3 : (p : ℚ) ^ 3 ≤ (p : ℚ) ^ 3 + (p : ℚ) ^ 2 - (p : ℚ) * ((p : ℚ) ^ 2 * α) - (p : ℚ) ^ 2 * α := by
          nlinarith
        exact le_of_mul_le_mul_left (by linarith) (pow_pos hp_pos 3)
      linarith [ht.2.2]
    rw [h10, h20, add_zero]

/-- **PROBE C — THEOREM 3F (Failure of 2-Step Frobenius Shift in $\mathrm{Stab}_L$ — ALL Primes $p$):**
For EVERY prime $p$ and EVERY $\alpha \in (0, 1/p^3] \cap \mathbb{Z}[1/p]$,
$h_2 := t^{1 - p^2 \alpha}$ does **NOT** belong to $\mathrm{Stab}_L(t^{1 - \alpha})$ (witnessed
explicitly by $z_1 = t^\alpha$, where $E(\mathcal{A}_\beta(t^\alpha), t^{1-\alpha})$ holds while
$h_2 \cdot \mathcal{A}_\beta(t^\alpha) \equiv t^{1 - p(p-1)\alpha} \pmod t \notin \mathrm{im}(\mathcal{A}_\beta)$)!
Thus $\mathrm{Stab}_L$ recovers ONLY the fixed 1-step shift $\alpha \mapsto p\alpha$ (already given
by $x \mapsto x^p$), NEVER unbounded Pheidas scaling $A = p^k B$! -/
theorem R1_heisenberg_left_stabilizer_no_frob2 (p : ℕ) [Fact p.Prime]
    {α : ℚ} (hα0 : 0 < α) (hα_le : α ≤ 1 / (p : ℚ) ^ 3) (hαp : IsZInvP p α) :
    let β : HSeries p := tQ p (1 - (1 : ℚ) / (p : ℚ))
    let c₂ : HSeries p := tQ p (1 - α)
    let h₂ : HSeries p := tQ p (1 - (p : ℚ) ^ 2 * α)
    let c₁ : HSeries p := asOp p β (tQ p α)
    InR1 p c₁ ∧ HeisRel p c₁ c₂ ∧ ¬ HeisRel p (h₂ * c₁) c₂ := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  intro β c₂ h₂ c₁
  set β_exp : ℚ := 1 - (1 : ℚ) / (p : ℚ)
  have hβ0 : 0 < β_exp := by
    have : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
    linarith
  have hβp : IsZInvP p β_exp := isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩
  have hc₁_R1 : InR1 p c₁ :=
    inR1_sub (inR1_pow (inR1_single hα0.le hαp 1) p) (inR1_mul (inR1_single hβ0.le hβp 1) (inR1_single hα0.le hαp 1))
  refine ⟨hc₁_R1, ?_, ?_⟩
  · -- `HeisRel p c₁ c₂` holds via `z₁ = t^α, z₂ = 0` since `t^α * t^{1 - α} = t^1 ≡ 0 (mod t)`!
    refine ⟨tQ p α, 0, inR1_single hα0.le hαp 1, inR1_zero p, truncEq_refl c₁, ?_⟩
    have h0 : asOp p β 0 = 0 := by unfold asOp; rw [zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, sub_zero]
    rw [h0]; dsimp only [c₂]; rw [HahnSeries.single_mul_single, one_mul, add_sub_cancel]
    intro q hq; rw [HahnSeries.coeff_zero, HahnSeries.coeff_single, ite_eq_right (by linarith)]
  · -- `h₂ * c₁ ≡ t^{1 - p(p-1)α} (mod t)` is a single nonzero monomial `< 1`, not even in `im(A_β)`!
    rintro ⟨w₁, _, hw₁_R1, _, hw₁_sol, _⟩
    have hh₂c₁ : TruncEq (h₂ * c₁) (tQ p (1 - (p : ℚ) * ((p : ℚ) - 1) * α)) := by
      have hmul : h₂ * c₁ =
          tQ p (1 - (p : ℚ) * ((p : ℚ) - 1) * α) -
          tQ p (2 - (1 : ℚ) / (p : ℚ) - ((p : ℚ) ^ 2 - 1) * α) := by
        dsimp only [h₂, c₁, asOp, β, β_exp]
        rw [HahnSeries.single_pow, nsmul_eq_mul, one_pow, HahnSeries.single_mul_single, one_mul,
          mul_sub, HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]
        congr 1
        · exact congrArg (tQ p) (by ring)
        · exact congrArg (tQ p) (by ring)
      intro q hq; rw [hmul, HahnSeries.coeff_sub]
      have hge1 : (1 : ℚ) ≤ 2 - (1 : ℚ) / (p : ℚ) - ((p : ℚ) ^ 2 - 1) * α := by
        have h1 : (p : ℚ) ^ 3 * α ≤ 1 := by
          have hm := mul_le_mul_of_nonneg_left hα_le (pow_pos hp_pos 3).le
          rwa [mul_one_div_cancel (pow_pos hp_pos 3).ne'] at hm
        have h2 : (p : ℚ) ^ 3 * (2 - (1 : ℚ) / (p : ℚ) - ((p : ℚ) ^ 2 - 1) * α) =
            2 * (p : ℚ) ^ 3 - (p : ℚ) ^ 2 - ((p : ℚ) ^ 2 - 1) * ((p : ℚ) ^ 3 * α) := by
          field_simp [hp_pos.ne']
        have h3 : (p : ℚ) ^ 3 ≤ 2 * (p : ℚ) ^ 3 - (p : ℚ) ^ 2 - ((p : ℚ) ^ 2 - 1) * ((p : ℚ) ^ 3 * α) := by
          have hp2_ge : (4 : ℚ) ≤ (p : ℚ) ^ 2 := by nlinarith
          have hp3_ge : (2 : ℚ) * (p : ℚ) ^ 2 ≤ (p : ℚ) ^ 3 := by nlinarith
          have hterm : ((p : ℚ) ^ 2 - 1) * ((p : ℚ) ^ 3 * α) ≤ (p : ℚ) ^ 2 - 1 := by nlinarith
          linarith
        exact le_of_mul_le_mul_left (by linarith) (pow_pos hp_pos 3)
      have h20 : (tQ p (2 - (1 : ℚ) / (p : ℚ) - ((p : ℚ) ^ 2 - 1) * α)).coeff q = 0 := by
        rw [HahnSeries.coeff_single, ite_eq_right (by linarith)]
      rw [h20, sub_zero]
    have hq_pos : 0 ≤ 1 - (p : ℚ) * ((p : ℚ) - 1) * α := by
      have h1 : (p : ℚ) * ((p : ℚ) - 1) ≤ (p : ℚ) ^ 3 := by
        have hp2_le : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ 3 := by nlinarith
        nlinarith
      have h2 : (p : ℚ) * ((p : ℚ) - 1) * α ≤ (p : ℚ) ^ 3 * α := mul_le_mul_of_nonneg_right h1 hα0.le
      have h3 : (p : ℚ) ^ 3 * α ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left hα_le (pow_pos hp_pos 3).le
        rwa [mul_one_div_cancel (pow_pos hp_pos 3).ne'] at hm
      linarith
    have hq_lt1 : 1 - (p : ℚ) * ((p : ℚ) - 1) * α < 1 := by
      have : 0 < (p : ℚ) * ((p : ℚ) - 1) * α := mul_pos (mul_pos hp_pos (by linarith)) hα0
      linarith
    have hqp : IsZInvP p (1 - (p : ℚ) * ((p : ℚ) - 1) * α) :=
      isZInvP_sub (isZInvP_one p)
        (isZInvP_mul (isZInvP_mul ⟨p, 0, by simp⟩ (isZInvP_sub ⟨p, 0, by simp⟩ (isZInvP_one p))) hαp)
    exact R1_crit_single_monomial_not_solvable p hq_pos hq_lt1 hqp one_ne_zero
      ⟨w₁, hw₁_R1, truncEq_trans hw₁_sol hh₂c₁⟩

end ForallUnitFilters

end MVLean.Research.LaurentDecidability.R1UnitFilterDepth3
