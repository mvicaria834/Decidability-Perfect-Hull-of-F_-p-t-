/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.LaurentDecidability.BoundedASOverR1

/-!
# Non-Abelian Heisenberg Over Perfect $(L, v)$ and Multi-Parameter / Depth-$k$ $R_1$

This module formalizes our Wave 4 investigation (**Assignment W4-B**) of non-abelian
Heisenberg ($D_4 / \mathrm{Heis}_3(\mathbb{F}_p)$) Artin–Schreier equations in BOTH:

1. **Part I — Open-Ball Non-Abelian Heisenberg Over Perfect Rank-1 Valued Fields $(L, v)$:**
   For the 2-step non-abelian Heisenberg system
   $$z_1^p - z_1 = f_1(x) - \alpha, \qquad z_2^p - z_2 = z_1 f_2(x) + f_3(x) - \beta$$
   on an open ball $x \in B^\circ(x_0, r) \subset L$:
   - **Linear Uncollapsed $f_1$ (`perfect_linear_heisenberg_coupled_exact`,
     `perfect_linear_heisenberg_dichotomy`):** For fixed $\alpha \in L$ and any $m$ coupled
     Row-2 equations, solving Row 1 bijectively parametrizes $z_1 = z_{1,0} + \delta$ over the
     open ball $\delta \in B^\circ(0, (v(a) + r) / p)$, so by Wave 1's `exact_coupled_AS_image`
     the joint $(\beta_1, \dots, \beta_m)$-image is STILL an **exact affine $\mathbb{F}_p$-subspace**
     (for $m = 1$: exact singleton vs. full $L / \wp(L)$ dichotomy!).
   - **Arbitrary Collapsed $f_1$ (`perfect_collapsed_f1_heisenberg_trichotomy`):** For ANY degree
     $f_1$ collapsed at $r$, ANY polynomials $f_2, f_3 \in L[X]$ (arbitrary poles!), and ANY fixed
     $\alpha \in L$, finite Hensel truncation $H_K(u) = -\sum_{j < K} u^{p^j}$ reduces Row 2 on
     sub-balls $B^\circ(x_0, r')$ ($r' > r$) to pure polynomials, yielding an unconditional
     **3-way trichotomy**: the $\beta$-image is EITHER $\emptyset$, OR the exact finite
     $\mathbb{F}_p$-coset $\{[(z_{1,0} + k) f_2(x_0) + f_3(x_0)] \mid k \in \mathbb{F}_p\}$ (size
     $1$ or $p$), OR ALL of $L / \wp(L)$!
   - **Failure of Joint $(\alpha, \beta)$ Affineness (`perfect_heisenberg_joint_non_affine`):**
     For $f_1(X) = X$, $f_2(X) = \pi^{-1} X$, $f_3(X) = 0$ on $B^\circ(0, v(\pi))$ ($v(\pi) > 0$),
     the joint solvable set is valuation-stratified:
     $$\mathcal{S}(\alpha, \beta) \iff \exists u,\; \wp(u) = -\alpha \land ((v(u) \ge 0 \land \beta \in \wp(L)) \lor v(u) < 0),$$
     which is **NOT** an affine $\mathbb{F}_p$-subspace of $L \times L$ and does **NOT** descend
     to $L / \wp(L) \times L / \wp(L)$!

2. **Part II — Multi-Parameter, Model-Theoretic Wildness (IP & $\mathrm{TP}_2$), Depth-3 Massey
   Obstruction, and Valuation-Projection Dichotomy in $R_1 = \mathbb{F}_p[t^{1/p^\infty}]/(t)$:**
   - **Exact General Kernel (`R1_asOp_kernel_eq`):** For ALL primes $p$ and ALL $B \in (0, 1/p]$
     with `IsZInvP p B`, $\ker(\mathcal{A}_{t^{(p-1)B}}) = \mathbb{F}_p \cdot t^B + \mathfrak{m}_{R_1}^{1 - (p-1)B}$.
   - **Universal 3-Parameter Phase Boundary $\gamma_{\mathrm{crit}}(B_1, B_2) = (p-1)B_1 + p B_2 - 1$:**
     - `R1_heisenberg_multiparam_shallow_surjective`: ALL primes $p$, ALL $0 \le \gamma < \gamma_{\mathrm{crit}}$
       collapse unconditionally in $R_1$ via continuous kernel shifts.
     - `R1_heisenberg_multiparam_deep_canonical` & `R1_heisenberg_multiparam_deep_obstruction`:
       Deep $c_2$ collapses continuous kernel variation to a finite $\mathbb{F}_p$-coset, with an
       explicit all-prime subcritical-Row-1 witness failing for ALL $k \in \mathbb{F}_p$ in $R_1$
       while solvable in $R_{\mathrm{Hahn}}$.
   - **All-Prime IP Shattering (`R1_heisenberg_IP_shattering`) & Non-Abelian $\mathrm{TP}_2$
     (`R1_heisenberg_TP2_array`):** For ALL primes $p$, the pure binary Heisenberg relation
     $E(c_1, c_2)$ shatters every finite subset $S : \mathrm{Fin}\,N \to \mathrm{Bool}$ (proving
     $\mathrm{Th}(R_1)$ has **IP** / is **not NIP**!), and the 3-parameter formula
     $\mathcal{H}_p(c_1; c_2, d)$ witnesses **$\mathrm{TP}_2$** (proving $\mathrm{Th}(R_1)$ is
     **not $\mathrm{NTP}_2$**!), while the exact same formula is completely trivial over
     $R_{\mathrm{Hahn}}$!
   - **All-Prime 3-Step Massey-Product Obstruction (`R1_heisenberg_3step_separation`)** and
     **Valuation-Projection Unit Washout vs. Monomial Pinning
     (`R1_heisenberg_val_projection_surjective`, `p2_monomial_ray_pinning`)**.
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.HeisenbergPerfectR1

open MVLean.Research.LaurentDecidability.CoupledAS
open MVLean.Research.LaurentDecidability.BoundedASOverR1
open Polynomial Finset

/-! ## Section 1: Open-Ball Non-Abelian Heisenberg Over Perfect $(L, v)$ — Linear Uncollapsed $f_1$ -/

section PerfectHeisenbergLinear

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

omit [CharP L p] in
/-- For any negative valuation threshold $\gamma < 0$, $\wp(\delta)$ has valuation $> \gamma$
**if and only if** $\delta$ has valuation $> \gamma / p$. -/
theorem hasValGt_wp_iff_of_neg {γ : ℝ} (hγ : γ < 0) (δ : L) :
    HasValGt v (wp p δ) γ ↔ HasValGt v δ (γ / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  constructor
  · intro hwp
    by_cases hδ : δ = 0
    · exact Or.inl hδ
    · right
      by_contra hle; push Not at hle
      have hδ_neg : addVal v δ < 0 := lt_of_le_of_lt hle (div_neg_of_neg_of_pos hγ hp_pos)
      have hlt : addVal v (δ ^ p) < addVal v (-δ) := by
        rw [addVal_neg, addVal_pow v hδ p]; nlinarith
      have ⟨hne, hval⟩ := addVal_add_eq_left v (pow_ne_zero p hδ) (neg_ne_zero.mpr hδ) hlt
      have heq : wp p δ = δ ^ p + (-δ) := by unfold wp; ring
      rw [heq] at hwp
      rcases hwp with h0 | hgt
      · exact hne h0
      · rw [hval, addVal_pow v hδ p] at hgt
        have hm := (le_div_iff₀ hp_pos).mp hle
        linarith
  · intro hδ
    rcases hδ with rfl | hgt
    · rw [wp_zero]; exact Or.inl rfl
    · have h1 : HasValGt v (δ ^ p) γ := by
        have hpow := hasValGt_pow v (Or.inr hgt) (Nat.le_of_lt (Fact.out : p.Prime).one_lt)
        rwa [mul_div_cancel₀ γ hp_pos.ne'] at hpow
      have h2 : HasValGt v (-δ) γ := by
        have hγ_lt : γ < γ / (p : ℝ) := by
          rw [lt_div_iff₀ hp_pos]; nlinarith
        exact hasValGt_neg v (hasValGt_mono v hγ_lt.le (Or.inr hgt))
      have heq : wp p δ = δ ^ p + (-δ) := by unfold wp; ring
      rw [heq]
      exact hasValGt_add v h1 h2

/-- **PART I — THEOREM 1A (Exact Fixed-$\alpha$ Coupled Linear-Row Heisenberg Image Over $(L, v)$):**
Let $(L, v)$ be a perfect rank-1 char-$p$ valued field with $\mathfrak{m}_L \subseteq \wp(L)$
and nontrivial valuation. For ANY linear uncollapsed $f_1(X) = a X + b$ ($a \neq 0$,
$v(a) + r < 0$), ANY $m$ coupled Row-2 polynomial equations
$$z_1^p - z_1 = a x + b - \alpha, \qquad z_{2,i}^p - z_{2,i} = z_1 f_{2,i}(x) + f_{3,i}(x) - \beta_i$$
on the open ball $x \in B^\circ(x_0, r)$, and ANY fixed $\alpha \in L$:
there exist an explicit basepoint $(x_1, z_{1,0})$ solving Row 1 in $B^\circ(x_0, r)$ and explicit
polynomials $H : \mathrm{Fin}\,m \to L[\Delta]$ such that for EVERY target tuple
$\beta : \mathrm{Fin}\,m \to L$, simultaneous Heisenberg solvability holds **IF AND ONLY IF**
$\beta$ lies in the exact affine $\mathbb{F}_p$-subspace cut out by
`collapsedSubspace v p H ((addVal v a + r) / p)`! -/
theorem perfect_linear_heisenberg_coupled_exact [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {a b x₀ : L} {r : ℝ} (ha : a ≠ 0) (huncol : addVal v a + r < 0)
    {m : ℕ} (f₂ f₃ : Fin m → Polynomial L) (α : L) :
    ∃ (x₁ z₁₀ : L) (H : Fin m → Polynomial L),
      HasValGt v (x₁ - x₀) r ∧
      wp p z₁₀ = a * x₁ + b - α ∧
      (∀ i : Fin m, (H i).eval 0 = z₁₀ * (f₂ i).eval x₁ + (f₃ i).eval x₁) ∧
      ∀ β : Fin m → L,
        (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = a * x + b - α ∧
          ∀ i : Fin m, ASEq p (z₁ * (f₂ i).eval x + (f₃ i).eval x) (β i)) ↔
        (∀ c ∈ collapsedSubspace v p H ((addVal v a + r) / (p : ℝ)),
          ASEq p (∑ i : Fin m, zcast p (c i) * (z₁₀ * (f₂ i).eval x₁ + (f₃ i).eval x₁))
                 (∑ i : Fin m, zcast p (c i) * β i)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  let γ : ℝ := addVal v a + r
  have hγ_neg : γ < 0 := huncol
  let r_err : ℝ := γ / 2
  have hr_err_neg : r_err < 0 := by dsimp only [r_err]; linarith
  have hγ_lt_err : γ < r_err := by dsimp only [r_err]; linarith
  let c₀ : L := a * x₀ + b - α
  let B : ℝ := max 1 (|addVal v c₀| + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hc₀_ge : HasValGe v c₀ (min (-(p : ℝ) * B) r_err) := by
    by_cases hc : c₀ = 0
    · exact Or.inl hc
    · right
      have h1 : -|addVal v c₀| ≤ addVal v c₀ := neg_abs_le _
      have h2 : |addVal v c₀| + 1 ≤ B := le_max_right _ _
      exact le_trans (min_le_left _ _) (by nlinarith)
  obtain ⟨z₁₀, _, hz₁₀_err⟩ :=
    (approx_bounded_wp_supercritical_iff v p hB_pos hr_err_neg c₀).mpr hc₀_ge
  let x₁ : L := a⁻¹ * (wp p z₁₀ + α - b)
  have hx₁_wp : wp p z₁₀ = a * x₁ + b - α := by
    dsimp only [x₁]; rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]; ring
  have hx₁_ball : HasValGt v (x₁ - x₀) r := by
    have hdiff : x₁ - x₀ = a⁻¹ * (wp p z₁₀ - c₀) := by
      dsimp only [x₁, c₀]
      calc a⁻¹ * (wp p z₁₀ + α - b) - x₀
          = a⁻¹ * (wp p z₁₀ + α - b) - (a⁻¹ * a) * x₀ := by rw [inv_mul_cancel₀ ha, one_mul]
        _ = a⁻¹ * (wp p z₁₀ - (a * x₀ + b - α)) := by ring
    rw [hdiff]
    have hge_inv : HasValGe v a⁻¹ (-addVal v a) := Or.inr (le_of_eq (CoupledAS.addVal_inv v ha).symm)
    have hgt_err : HasValGt v (wp p z₁₀ - c₀) γ :=
      hasValGe_imp_hasValGt v hγ_lt_err hz₁₀_err
    have hmul := hasValGt_mul_of_ge_gt v hge_inv hgt_err
    have hsimp : -addVal v a + γ = r := by dsimp only [γ]; ring
    rwa [hsimp] at hmul
  let Xpoly : Polynomial L :=
    Polynomial.C x₁ + Polynomial.C a⁻¹ * (Polynomial.X ^ p - Polynomial.X)
  have hXpoly_eval (δ : L) : Xpoly.eval δ = x₁ + a⁻¹ * wp p δ := by
    simp [Xpoly, wp]
  let H : Fin m → Polynomial L := fun i =>
    (Polynomial.C z₁₀ + Polynomial.X) * (f₂ i).comp Xpoly + (f₃ i).comp Xpoly
  have hH_eval (i : Fin m) (δ : L) :
      (H i).eval δ = (z₁₀ + δ) * (f₂ i).eval (x₁ + a⁻¹ * wp p δ) + (f₃ i).eval (x₁ + a⁻¹ * wp p δ) := by
    simp [H, Polynomial.eval_comp, hXpoly_eval]
  have hH_zero (i : Fin m) : (H i).eval 0 = z₁₀ * (f₂ i).eval x₁ + (f₃ i).eval x₁ := by
    rw [hH_eval, add_zero, wp_zero, mul_zero, add_zero]
  refine ⟨x₁, z₁₀, H, hx₁_ball, hx₁_wp, hH_zero, fun β => ?_⟩
  -- Equivalence with `exact_coupled_AS_image` on `H` at center `0` and radius `γ / p`!
  have hparam : (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = a * x + b - α ∧
      ∀ i : Fin m, ASEq p (z₁ * (f₂ i).eval x + (f₃ i).eval x) (β i)) ↔
      (∃ δ : L, HasValGt v (δ - 0) (γ / (p : ℝ)) ∧ ∀ i : Fin m, ASEq p ((H i).eval δ) (β i)) := by
    constructor
    · rintro ⟨x, z₁, hx_ball, hwp1, hrow2⟩
      refine ⟨z₁ - z₁₀, ?_, ?_⟩
      · rw [sub_zero, ← hasValGt_wp_iff_of_neg v p hγ_neg]
        have hwp_diff : wp p (z₁ - z₁₀) = a * (x - x₁) := by
          rw [wp_sub, hwp1, hx₁_wp]; ring
        rw [hwp_diff]
        have hxx₁ : HasValGt v (x - x₁) r := by
          have hrew : x - x₁ = (x - x₀) - (x₁ - x₀) := by ring
          rw [hrew]; exact hasValGt_sub v hx_ball hx₁_ball
        have hmul := hasValGt_mul_of_ge_gt v (Or.inr le_rfl : HasValGe v a (addVal v a)) hxx₁
        exact hmul
      · intro i
        rw [hH_eval]
        have hxeq : x₁ + a⁻¹ * wp p (z₁ - z₁₀) = x := by
          have hwp_diff : wp p (z₁ - z₁₀) = a * (x - x₁) := by
            rw [wp_sub, hwp1, hx₁_wp]; ring
          rw [hwp_diff, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]; ring
        have hz₁eq : z₁₀ + (z₁ - z₁₀) = z₁ := by ring
        rw [hxeq, hz₁eq]
        exact hrow2 i
    · rintro ⟨δ, hδ_ball, hH_sol⟩
      rw [sub_zero] at hδ_ball
      let x : L := x₁ + a⁻¹ * wp p δ
      let z₁ : L := z₁₀ + δ
      refine ⟨x, z₁, ?_, ?_, ?_⟩
      · have hrew : x - x₀ = (x₁ - x₀) + a⁻¹ * wp p δ := by dsimp only [x]; ring
        rw [hrew]
        apply hasValGt_add v hx₁_ball
        have hwp_gt : HasValGt v (wp p δ) γ := (hasValGt_wp_iff_of_neg v p hγ_neg δ).mpr hδ_ball
        have hge_inv : HasValGe v a⁻¹ (-addVal v a) := Or.inr (le_of_eq (CoupledAS.addVal_inv v ha).symm)
        have hmul := hasValGt_mul_of_ge_gt v hge_inv hwp_gt
        have hsimp : -addVal v a + γ = r := by dsimp only [γ]; ring
        rwa [hsimp] at hmul
      · dsimp only [x, z₁]
        rw [wp_add, hx₁_wp, mul_add]
        have hmul_a : a * (a⁻¹ * wp p δ) = wp p δ := by
          rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
        rw [hmul_a]; ring
      · intro i
        have hi := hH_sol i
        rwa [hH_eval] at hi
  rw [hparam, exact_coupled_AS_image v p hHensel hNontriv H 0 (γ / (p : ℝ)) β]
  have hshift0 : (fun i : Fin m => shiftPoly (H i) 0) = H := by
    funext i; unfold shiftPoly; simp
  rw [hshift0]
  simp_rw [hH_zero]
  rfl

/-- **PART I — COROLLARY 1B (Exact 2-Way Dichotomy for Single-Row Linear-Uncollapsed Heisenberg):**
When $m = 1$ and $f_1(X) = a X + b$ is uncollapsed at $r$ ($v(a) + r < 0$), for EVERY fixed
$\alpha \in L$, the open-ball $\beta$-image of
$$z_1^p - z_1 = a x + b - \alpha, \qquad z_2^p - z_2 = z_1 f_2(x) + f_3(x) - \beta$$
is EITHER **all of $L / \wp(L)$** OR **a single exact coset**! -/
theorem perfect_linear_heisenberg_dichotomy [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {a b x₀ : L} {r : ℝ} (ha : a ≠ 0) (huncol : addVal v a + r < 0)
    (f₂ f₃ : Polynomial L) (α : L) :
    (∀ β : L, ∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = a * x + b - α ∧
      ASEq p (z₁ * f₂.eval x + f₃.eval x) β) ∨
    (∃ β₀ : L, ∀ β : L,
      (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = a * x + b - α ∧
        ASEq p (z₁ * f₂.eval x + f₃.eval x) β) ↔ ASEq p β₀ β) := by
  obtain ⟨x₁, z₁₀, H, _, _, _, hexact⟩ :=
    perfect_linear_heisenberg_coupled_exact v p hHensel hNontriv ha huncol
      (fun _ : Fin 1 => f₂) (fun _ : Fin 1 => f₃) α
  let V := collapsedSubspace v p H ((addVal v a + r) / (p : ℝ))
  by_cases hbot : V = ⊥
  · left
    intro β
    have h := (hexact (fun _ : Fin 1 => β)).mpr (by
      intro c hc
      change c ∈ V at hc
      rw [hbot, Submodule.mem_bot] at hc
      subst hc
      simpa using asEq_refl p (0 : L))
    rcases h with ⟨x, z₁, hx, hwp, hrow⟩
    exact ⟨x, z₁, hx, hwp, hrow 0⟩
  · right
    refine ⟨z₁₀ * f₂.eval x₁ + f₃.eval x₁, fun β => ?_⟩
    have hex_ne : ∃ c ∈ V, c ≠ 0 := by
      by_contra hall; push Not at hall
      apply hbot; rw [Submodule.eq_bot_iff]; exact hall
    obtain ⟨c₀, hc₀V, hc₀_ne⟩ := hex_ne
    have hc₀0 : c₀ 0 ≠ 0 := by
      intro hz; apply hc₀_ne; funext i; fin_cases i; exact hz
    have h1V : (fun _ : Fin 1 => (1 : ZMod p)) ∈ V := by
      have hsmul := V.smul_mem (c₀ 0)⁻¹ hc₀V
      have heq : (c₀ 0)⁻¹ • c₀ = (fun _ : Fin 1 => (1 : ZMod p)) := by
        funext i; fin_cases i; simp [inv_mul_cancel₀ hc₀0]
      rwa [heq] at hsmul
    have heq := hexact (fun _ : Fin 1 => β)
    constructor
    · rintro ⟨x, z₁, hx, hwp, hrow⟩
      have h := heq.mp ⟨x, z₁, hx, hwp, fun i => by fin_cases i; exact hrow⟩
      have h1 := h (fun _ : Fin 1 => (1 : ZMod p)) h1V
      simpa [zcast_one] using h1
    · intro haseq
      have h := heq.mpr (fun c _ => by
        rw [Fin.sum_univ_one, Fin.sum_univ_one]
        exact asEq_zcast_mul p (c 0) haseq)
      rcases h with ⟨x, z₁, hx, hwp, hrow⟩
      exact ⟨x, z₁, hx, hwp, hrow 0⟩

end PerfectHeisenbergLinear

/-! ## Section 2: Collapsed-$f_1$ Fixed-$\alpha$ Trichotomy & Joint $(\alpha, \beta)$ Non-Affineness -/

section PerfectHeisenbergCollapsed

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p]

/-- Over any field `L` of prime characteristic `p`, `wp p w = 0` iff `w = zcast p k` for some
`k : ZMod p`. -/
theorem wp_eq_zero_iff_exists_zcast (w : L) :
    wp p w = 0 ↔ ∃ k : ZMod p, (zcast p k : L) = w := by
  classical
  constructor
  · intro hwp
    let P : Polynomial L := Polynomial.X ^ p - Polynomial.X
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hdeg_Xp : (Polynomial.X ^ p : Polynomial L).natDegree = p := Polynomial.natDegree_X_pow p
    have hdeg_X : (Polynomial.X : Polynomial L).natDegree = 1 := Polynomial.natDegree_X
    have hdegP : P.natDegree = p := by
      dsimp only [P]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)]
      exact hdeg_Xp
    have hP_ne : P ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdegP; omega
    let S : Finset L := Finset.univ.image (fun k : ZMod p => (zcast p k : L))
    have hS_card : S.card = p := by
      rw [Finset.card_image_of_injective _ (ZMod.castHom (dvd_refl p) L).injective,
        Finset.card_univ, ZMod.card]
    have hS_sub : S ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      exact sub_eq_zero.mpr (zcast_pow_p p k)
    have hcard_le : P.roots.toFinset.card ≤ p := by
      calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = p := hdegP
    have hEq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hw_mem : w ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simpa [P, wp] using hwp
    rw [← hEq] at hw_mem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hw_mem
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    unfold wp; rw [zcast_pow_p, sub_self]

/-- Over any field `L` of prime characteristic `p`, `∏ k : ZMod p, (w - zcast p k) = wp p w`. -/
theorem prod_sub_zcast_eq_wp (w : L) :
    (∏ k : ZMod p, (w - (zcast p k : L))) = wp p w := by
  classical
  let P : Polynomial L := Polynomial.X ^ p - Polynomial.X
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hdegP : P.natDegree = p := by
    dsimp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp; omega), Polynomial.natDegree_X_pow]
  have hmonic : P.Monic := by
    dsimp only [P]
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff_sub_of_degree_lt]
    · exact (Polynomial.monic_X_pow p).leadingCoeff
    · rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      exact_mod_cast (Fact.out : p.Prime).one_lt
  have hP_ne : P ≠ 0 := hmonic.ne_zero
  let S : Finset L := Finset.univ.image (fun k : ZMod p => (zcast p k : L))
  have hS_card : S.card = p := by
    rw [Finset.card_image_of_injective _ (ZMod.castHom (dvd_refl p) L).injective,
      Finset.card_univ, ZMod.card]
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    exact sub_eq_zero.mpr (zcast_pow_p p k)
  have hroots_card_ge : p ≤ P.roots.card := by
    calc p = S.card := hS_card.symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hS_sub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
  have hroots_card : P.roots.card = P.natDegree :=
    le_antisymm (Polynomial.card_roots' P) (by omega)
  have htoFinset_eq : P.roots.toFinset = S :=
    (Finset.eq_of_subset_of_card_le hS_sub (by
      calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
        _ = p := by omega
        _ = S.card := hS_card.symm)).symm
  have hnodup : P.roots.Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup, htoFinset_eq, hS_card, hroots_card, hdegP]
  have hroots_val : P.roots = S.val := by
    rw [← htoFinset_eq, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  have hprod_poly : (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod = P :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hroots_card
  rw [hroots_val] at hprod_poly
  have hev := congrArg (Polynomial.eval w) hprod_poly
  change (∏ a ∈ S, (Polynomial.X - Polynomial.C a)).eval w = P.eval w at hev
  rw [Polynomial.eval_prod] at hev
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, P, Polynomial.eval_pow] at hev
  dsimp only [S] at hev
  rw [Finset.prod_image (fun x _ y _ h => (ZMod.castHom (dvd_refl p) L).injective h)] at hev
  exact hev

/-- **Positive-Valuation Hensel Root Lemma:** Under `hHensel : ∀ u, v u < 1 → InWP p u`,
for ANY $u \in L$ and ANY $\delta > 0$ with `HasValGe v u δ`, there exists a root $h \in L$
of $\wp(h) = u$ satisfying `HasValGe v h δ` (in particular `HasValGt v h 0`)! -/
theorem exists_wp_root_of_pos_val
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {u : L} {δ : ℝ} (hδ : 0 < δ) (hu : HasValGe v u δ) :
    ∃ h : L, wp p h = u ∧ HasValGe v h δ := by
  have hu_lt1 : v u < 1 :=
    (val_lt_one_iff_hasValGt_zero v u).mpr (hasValGt_zero_of_hasValGe_pos v hδ hu)
  obtain ⟨h₀, hh₀⟩ := hHensel u hu_lt1
  have hh₀_ge0 : HasValGe v h₀ 0 := by
    by_cases h0 : h₀ = 0
    · exact Or.inl h0
    · right
      by_contra hlt; push Not at hlt
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
      have hpow_lt : addVal v (h₀ ^ p) < addVal v (-h₀) := by
        rw [addVal_neg, addVal_pow v h0 p]; nlinarith
      have ⟨hne, hval⟩ := addVal_add_eq_left v (pow_ne_zero p h0) (neg_ne_zero.mpr h0) hpow_lt
      have heq : u = h₀ ^ p + (-h₀) := by rw [← hh₀]; unfold wp; ring
      rw [heq] at hu
      rcases hu with h0' | hge
      · exact hne h0'
      · rw [hval, addVal_pow v h0 p] at hge; nlinarith
  -- Find `k : ZMod p` with `HasValGt v (h₀ - zcast p k) 0` via `∏ k, (h₀ - zcast p k) = wp p h₀ = u`!
  have hex_k : ∃ k : ZMod p, HasValGt v (h₀ - (zcast p k : L)) 0 := by
    by_contra hall; push Not at hall
    have hprod_ge0 (k : ZMod p) : HasValGe v (h₀ - (zcast p k : L)) 0 :=
      CoupledAS.hasValGe_sub v hh₀_ge0 (hasValGe_zcast v p k)
    have hval0 (k : ZMod p) : h₀ - (zcast p k : L) ≠ 0 ∧ addVal v (h₀ - (zcast p k : L)) = 0 := by
      have hnot := hall k
      have hne : h₀ - (zcast p k : L) ≠ 0 := fun hz => hnot (Or.inl hz)
      have hle : addVal v (h₀ - (zcast p k : L)) ≤ 0 := by
        by_contra hgt; push Not at hgt; exact hnot (Or.inr hgt)
      have hge := (hprod_ge0 k).resolve_left hne
      exact ⟨hne, le_antisymm hle hge⟩
    have hprod_val : ∀ s : Finset (ZMod p),
        (∏ k ∈ s, (h₀ - (zcast p k : L))) ≠ 0 ∧
        addVal v (∏ k ∈ s, (h₀ - (zcast p k : L))) = 0 := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => exact ⟨one_ne_zero, addVal_one v⟩
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ⟨ha_ne, ha_val⟩ := hval0 a
        exact ⟨mul_ne_zero ha_ne ih.1, by rw [addVal_mul v ha_ne ih.1, ha_val, ih.2, add_zero]⟩
    have ⟨hp_ne, hp_val⟩ := hprod_val Finset.univ
    rw [prod_sub_zcast_eq_wp p h₀, hh₀] at hp_ne hp_val
    rcases hu with rfl | hge
    · exact hp_ne rfl
    · linarith
  obtain ⟨k, hk_gt⟩ := hex_k
  let h : L := h₀ - (zcast p k : L)
  have hwp_h : wp p h = u := by
    dsimp only [h]; rw [wp_sub, hh₀]
    have hk0 : wp p (zcast p k : L) = 0 := (wp_eq_zero_iff_exists_zcast p _).mpr ⟨k, rfl⟩
    rw [hk0, sub_zero]
  refine ⟨h, hwp_h, ?_⟩
  by_cases hh0' : h = 0
  · exact Or.inl hh0'
  · right
    have hh_pos : 0 < addVal v h := hk_gt.resolve_left hh0'
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hlt : addVal v (-h) < addVal v (h ^ p) := by
      rw [addVal_neg, addVal_pow v hh0' p]; nlinarith
    have ⟨hne, hval⟩ := addVal_add_eq_left v (neg_ne_zero.mpr hh0') (pow_ne_zero p hh0') hlt
    have heq : u = -h + h ^ p := by rw [← hwp_h]; unfold wp; ring
    rw [heq] at hu
    rcases hu with h0' | hge
    · exact (hne h0').elim
    · rw [hval, addVal_neg] at hge; exact hge

/-- Finite Hensel truncation polynomial $H_K(Y) = -\sum_{j=0}^{K-1} Y^{p^j}$. -/
def henselTruncPoly (K : ℕ) : Polynomial L :=
  -(∑ j ∈ Finset.range K, Polynomial.X ^ (p ^ j))

/-- Algebraic identity $\wp(H_K(u)) = u - u^{p^K}$ in characteristic $p$. -/
theorem wp_henselTruncPoly_eval (K : ℕ) (u : L) :
    wp p ((henselTruncPoly p K).eval u) = u - u ^ (p ^ K) := by
  induction K with
  | zero =>
    simp [henselTruncPoly, wp_zero]
  | succ k ih =>
    have hstep : (henselTruncPoly p (k + 1)).eval u =
        (henselTruncPoly p k).eval u - u ^ (p ^ k) := by
      simp [henselTruncPoly, Finset.sum_range_succ]; ring
    rw [hstep, wp_sub, ih]
    unfold wp
    rw [← pow_mul, ← pow_succ]
    ring

/-- **Arbitrary-Precision Hensel Truncation Error Bound:**
If `wp p h = u`, `HasValGt v h 0`, and `HasValGe v u δ` ($\delta > 0$), then for EVERY $K \in \mathbb{N}$:
`HasValGe v (h - (henselTruncPoly p K).eval u) ((p : ℝ) ^ K * δ)`! -/
theorem hasValGe_sub_henselTruncPoly {h u : L} {δ : ℝ} (hδ : 0 < δ)
    (hwp : wp p h = u) (hh_gt : HasValGt v h 0) (hu : HasValGe v u δ) (K : ℕ) :
    HasValGe v (h - (henselTruncPoly p K).eval u) ((p : ℝ) ^ K * δ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  let w : L := h - (henselTruncPoly p K).eval u
  have hwp_w : wp p w = u ^ (p ^ K) := by
    dsimp only [w]; rw [wp_sub, hwp, wp_henselTruncPoly_eval]; ring
  have hHK_gt : HasValGt v ((henselTruncPoly p K).eval u) 0 := by
    have hev : (henselTruncPoly p K).eval u = -(∑ j ∈ Finset.range K, u ^ (p ^ j)) := by
      dsimp only [henselTruncPoly]
      rw [Polynomial.eval_neg]
      congr 1
      change (Polynomial.evalRingHom u) (∑ j ∈ Finset.range K, (Polynomial.X : Polynomial L) ^ (p ^ j)) = _
      rw [map_sum]
      simp
    rw [hev]
    apply hasValGt_neg
    apply hasValGt_sum
    intro j _
    have hpj : (1 : ℝ) ≤ (p : ℝ) ^ j := one_le_pow₀ (by linarith)
    have hpow := CoupledAS.hasValGe_pow v hu (p ^ j)
    push_cast at hpow
    exact hasValGt_zero_of_hasValGe_pos v (by nlinarith) hpow
  have hw_gt : HasValGt v w 0 := hasValGt_sub v hh_gt hHK_gt
  have huK : HasValGe v (u ^ (p ^ K)) ((p : ℝ) ^ K * δ) := by
    have hpow := CoupledAS.hasValGe_pow v hu (p ^ K)
    simpa [Nat.cast_pow] using hpow
  by_cases hw0 : w = 0
  · exact Or.inl hw0
  · right
    have hw_pos : 0 < addVal v w := hw_gt.resolve_left hw0
    have hlt : addVal v (-w) < addVal v (w ^ p) := by
      rw [addVal_neg, addVal_pow v hw0 p]; nlinarith
    have ⟨hne, hval⟩ := addVal_add_eq_left v (neg_ne_zero.mpr hw0) (pow_ne_zero p hw0) hlt
    have heq : u ^ (p ^ K) = -w + w ^ p := by rw [← hwp_w]; unfold wp; ring
    rw [heq] at huK
    rcases huK with h0' | hge
    · exact (hne h0').elim
    · rw [hval, addVal_neg] at hge; exact hge

omit [Fact p.Prime] [CharP L p] in
/-- Any polynomial `g : Polynomial L` admits a uniform valuation lower bound on the closed ball
`HasValGe v Z r`. -/
theorem exists_poly_val_lower_bound (g : Polynomial L) (r : ℝ) :
    ∃ C : ℝ, ∀ Z : L, HasValGe v Z r → HasValGe v (g.eval Z) C := by
  classical
  by_cases hempty : g.support = ∅
  · refine ⟨0, fun Z _ => ?_⟩
    have hg0 : g = 0 := Polynomial.support_eq_empty.mp hempty
    rw [hg0, Polynomial.eval_zero]; exact Or.inl rfl
  · have hne : g.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    let C : ℝ := g.support.inf' hne (fun j => addVal v (g.coeff j) + (j : ℝ) * r)
    refine ⟨C, fun Z hZ => ?_⟩
    rw [Polynomial.eval_eq_sum]
    apply hasValGe_sum
    intro j hj
    have hcoeff_ne : g.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    have hC_le : C ≤ addVal v (g.coeff j) + (j : ℝ) * r := Finset.inf'_le _ hj
    have hmul := CoupledAS.hasValGe_mul v (Or.inr le_rfl : HasValGe v (g.coeff j) (addVal v (g.coeff j)))
      (CoupledAS.hasValGe_pow v hZ j)
    exact CoupledAS.hasValGe_mono v hC_le hmul

/-- **PART I — THEOREM 2A (Unconditional 3-Way Trichotomy for Collapsed-$f_1$ Open-Ball Heisenberg):**
Over ANY perfect rank-1 char-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$
and nontrivial valuation, for ANY polynomials $f_1, f_2, f_3 \in L[X]$ (arbitrary degrees,
arbitrary poles!) with `IsCollapsedAt v p (shiftPoly f₁ x₀) r` and ANY fixed $\alpha \in L$:
the $\beta$-image of
$$z_1^p - z_1 = f_1(x) - \alpha, \qquad z_2^p - z_2 = z_1 f_2(x) + f_3(x) - \beta \qquad (x \in B^\circ(x_0, r))$$
satisfies the **EXACT 3-WAY TRICHOTOMY**:
1. **Empty:** `∀ β, ¬ Solvable β` (when $f_1(x_0) - \alpha \notin \wp(L)$); OR
2. **Exact Finite $\mathbb{F}_p$-Coset (size $1$ or $p$):** $\exists z_{1,0},\; \wp(z_{1,0}) = f_1(x_0) - \alpha$
   and `∀ β, Solvable β ↔ ∃ k : ZMod p, ASEq p ((z₁₀ + zcast p k) * f₂.eval x₀ + f₃.eval x₀) β`; OR
3. **Full $L / \wp(L)$ Surjectivity:** `∀ β, Solvable β`! -/
theorem perfect_collapsed_f1_heisenberg_trichotomy [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (f₁ f₂ f₃ : Polynomial L) (x₀ : L) (r : ℝ)
    (hcol1 : IsCollapsedAt v p (shiftPoly f₁ x₀) r) (α : L) :
    (∀ β : L, ¬ ∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
      ASEq p (z₁ * f₂.eval x + f₃.eval x) β) ∨
    (∃ z₁₀ : L, wp p z₁₀ = f₁.eval x₀ - α ∧
      ∀ β : L, (∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
        ASEq p (z₁ * f₂.eval x + f₃.eval x) β) ↔
      ∃ k : ZMod p, ASEq p ((z₁₀ + (zcast p k : L)) * f₂.eval x₀ + f₃.eval x₀) β) ∨
    (∀ β : L, ∃ x z₁ : L, HasValGt v (x - x₀) r ∧ wp p z₁ = f₁.eval x - α ∧
      ASEq p (z₁ * f₂.eval x + f₃.eval x) β) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  by_cases hα : InWP p (f₁.eval x₀ - α)
  · obtain ⟨z₁₀, hz₁₀⟩ := hα
    let g₁ : Polynomial L := shiftPoly f₁ x₀
    let g₂ : Polynomial L := shiftPoly f₂ x₀
    let g₃ : Polynomial L := shiftPoly f₃ x₀
    -- Peel `g₁ - asReduce p g₁ = wp p P₁` with `P₁.eval 0 = 0`!
    obtain ⟨P₀, hP₀⟩ := asReduce_sub_mem_wp_poly p g₁
    let P₁ : Polynomial L := P₀ - Polynomial.C (P₀.coeff 0)
    have hP₁_zero : P₁.eval 0 = 0 := by simp [P₁, Polynomial.coeff_zero_eq_eval_zero]
    have hP₁_wp : wp p P₁ = g₁ - asReduce p g₁ := by
      have hc0 : (wp p P₀).coeff 0 = 0 := by
        rw [hP₀, Polynomial.coeff_sub, asReduce_coeff_zero, sub_self]
      have hwp0 : wp p (P₀.coeff 0) = 0 := by
        have hev : (wp p P₀).eval 0 = wp p (P₀.eval 0) := by
          simp [wp, Polynomial.eval_sub, Polynomial.eval_pow]
        rwa [Polynomial.coeff_zero_eq_eval_zero, hev, ← Polynomial.coeff_zero_eq_eval_zero] at hc0
      have hC0 : wp p (Polynomial.C (P₀.coeff 0)) = 0 := by
        simp only [wp, ← map_pow, ← map_sub]
        change Polynomial.C (wp p (P₀.coeff 0)) = 0
        rw [hwp0, map_zero]
      dsimp only [P₁]; rw [wp_sub, hC0, sub_zero, hP₀]
    let ε₁ : Polynomial L := asReduce p g₁ - Polynomial.C (g₁.eval 0)
    have hε₁_zero : ε₁.eval 0 = 0 := by
      dsimp only [ε₁]
      rw [Polynomial.eval_sub, Polynomial.eval_C, ← Polynomial.coeff_zero_eq_eval_zero,
        asReduce_coeff_zero, Polynomial.coeff_zero_eq_eval_zero, sub_self]
    have hε₁_val : ∀ r' : ℝ, r < r' → ∀ Z : L, HasValGt v Z r' →
        HasValGe v (ε₁.eval Z) (r' - r) := by
      intro r' hr' Z hZ
      rw [Polynomial.eval_eq_sum]
      apply hasValGe_sum
      intro j hj
      have hj_ne : j ≠ 0 := by
        intro h0; subst h0
        have hc0 : ε₁.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
        exact Polynomial.mem_support_iff.mp hj hc0
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj_ne
      have hcoeff_eq : ε₁.coeff j = (asReduce p g₁).coeff j := by
        dsimp only [ε₁]; rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h hj_ne), sub_zero]
      by_cases hd : p ∣ j
      · dsimp only
        rw [hcoeff_eq, asReduce_coeff_dvd p g₁ hj_ne hd, zero_mul]; exact Or.inl rfl
      · have hc_ge : HasValGe v (ε₁.coeff j) (-(j : ℝ) * r) := by
          rw [hcoeff_eq]; exact hcol1 j hj1 hd
        have hZ_pow : HasValGe v (Z ^ j) ((j : ℝ) * r') :=
          CoupledAS.hasValGe_pow v (hasValGt_imp_hasValGe v hZ) j
        have hmul := CoupledAS.hasValGe_mul v hc_ge hZ_pow
        have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        exact CoupledAS.hasValGe_mono v (by nlinarith) hmul
    obtain ⟨C₂, hC₂⟩ := exists_poly_val_lower_bound v g₂ r
    -- Define the truncated Row-2 polynomial `Q k K`!
    let Q : ZMod p → ℕ → Polynomial L := fun k K =>
      (Polynomial.C (z₁₀ + (zcast p k : L)) + P₁ + (henselTruncPoly p K).comp ε₁) * g₂ + g₃
    have hQ_zero (k : ZMod p) (K : ℕ) :
        (Q k K).eval 0 = (z₁₀ + (zcast p k : L)) * f₂.eval x₀ + f₃.eval x₀ := by
      have hH0 : ((henselTruncPoly p K).comp ε₁).eval 0 = 0 := by
        rw [Polynomial.eval_comp, hε₁_zero]
        dsimp only [henselTruncPoly]
        rw [Polynomial.eval_neg, neg_eq_zero]
        have hev : (∑ j ∈ Finset.range K, (Polynomial.X : Polynomial L) ^ (p ^ j)).eval 0 =
            ∑ j ∈ Finset.range K, (0 : L) ^ (p ^ j) := by
          change (Polynomial.evalRingHom (0 : L)) (∑ j ∈ Finset.range K, (Polynomial.X : Polynomial L) ^ (p ^ j)) = _
          rw [map_sum]
          simp
        rw [hev]
        apply Finset.sum_eq_zero; intro j _
        exact zero_pow (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        hP₁_zero, hH0, add_zero]
      simp [g₂, g₃, shiftPoly_eval]
    -- Key approximation lemma on any sub-ball `r' > r` with `p^K * (r' - r) + C₂ > 0`:
    have happrox (k : ZMod p) (K : ℕ) (r' : ℝ) (hr' : r < r')
        (hprec : 0 < (p : ℝ) ^ K * (r' - r) + C₂) (Z : L) (hZ : HasValGt v Z r')
        (h_Z : L) (hh_wp : wp p h_Z = ε₁.eval Z) (hh_gt : HasValGt v h_Z 0) :
        ASEq p ((z₁₀ + (zcast p k : L) + P₁.eval Z + h_Z) * g₂.eval Z + g₃.eval Z)
               ((Q k K).eval Z) := by
      have hdiff : ((z₁₀ + (zcast p k : L) + P₁.eval Z + h_Z) * g₂.eval Z + g₃.eval Z) -
          (Q k K).eval Z = (h_Z - (henselTruncPoly p K).eval (ε₁.eval Z)) * g₂.eval Z := by
        simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_comp]
        ring
      rw [ASEq, hdiff]
      apply hHensel
      rw [val_lt_one_iff_hasValGt_zero]
      have hε_ge := hε₁_val r' hr' Z hZ
      have herr := hasValGe_sub_henselTruncPoly v p (sub_pos.mpr hr') hh_wp hh_gt hε_ge K
      have hg₂_ge : HasValGe v (g₂.eval Z) C₂ :=
        hC₂ Z (CoupledAS.hasValGe_mono v hr'.le (hasValGt_imp_hasValGe v hZ))
      exact hasValGt_zero_of_hasValGe_pos v hprec (CoupledAS.hasValGe_mul v herr hg₂_ge)
    -- Split on whether SOME `(k, K, r')` with `r < r'` and `p^K * (r' - r) + C₂ > 0` fails to collapse!
    by_cases huncolQ : ∃ (k : ZMod p) (K : ℕ) (r' : ℝ),
        r < r' ∧ 0 < (p : ℝ) ^ K * (r' - r) + C₂ ∧ ¬ IsCollapsedAt v p (Q k K) r'
    · -- Case 3: Full `L / wp(L)` surjectivity!
      right; right
      obtain ⟨k, K, r', hr', hprec, hnotcol⟩ := huncolQ
      intro β
      have hbot : collapsedSubspace v p (fun _ : Fin 1 => shiftPoly (Q k K) 0) r' = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro c hc
        funext i; fin_cases i
        by_contra hc0
        have hc0' : c 0 ≠ 0 := hc0
        have h1 : IsCollapsedAt v p (Q k K) r' := by
          have hmem := (collapsedSubspace v p (fun _ : Fin 1 => shiftPoly (Q k K) 0) r').smul_mem (c 0)⁻¹ hc
          have hlin : linComb p (fun _ : Fin 1 => shiftPoly (Q k K) 0) ((c 0)⁻¹ • c) = Q k K := by
            unfold linComb
            rw [Fin.sum_univ_one]
            simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hc0', map_one, one_mul]
            unfold shiftPoly; simp
          change IsCollapsedAt v p (linComb p (fun _ : Fin 1 => shiftPoly (Q k K) 0) ((c 0)⁻¹ • c)) r' at hmem
          rwa [hlin] at hmem
        exact hnotcol h1
      obtain ⟨Z, hZ_gt, hZ_sol⟩ :=
        nonresonant_coupled_AS_surjective v p hHensel hNontriv
          (fun _ : Fin 1 => Q k K) 0 r' hbot (fun _ : Fin 1 => β)
      rw [sub_zero] at hZ_gt
      have hε_ge := hε₁_val r' hr' Z hZ_gt
      obtain ⟨h_Z, hh_wp, hh_ge⟩ := exists_wp_root_of_pos_val v p hHensel (sub_pos.mpr hr') hε_ge
      have hh_gt : HasValGt v h_Z 0 := hasValGt_zero_of_hasValGe_pos v (sub_pos.mpr hr') hh_ge
      let z₁ : L := z₁₀ + (zcast p k : L) + P₁.eval Z + h_Z
      refine ⟨x₀ + Z, z₁, by simpa using hasValGt_mono v hr'.le hZ_gt, ?_, ?_⟩
      · dsimp only [z₁]
        rw [wp_add, wp_add, wp_add, hz₁₀, (wp_eq_zero_iff_exists_zcast p _).mpr ⟨k, rfl⟩,
          add_zero, hh_wp]
        have hP₁_ev : wp p (P₁.eval Z) = g₁.eval Z - (asReduce p g₁).eval Z := by
          have h := congrArg (Polynomial.eval Z) hP₁_wp
          simpa [wp, Polynomial.eval_sub, Polynomial.eval_pow] using h
        rw [hP₁_ev]
        have hg₁_ev : g₁.eval Z = f₁.eval (x₀ + Z) := shiftPoly_eval f₁ x₀ Z
        have hg₁_0 : g₁.eval 0 = f₁.eval x₀ := by simp [g₁, shiftPoly_eval]
        simp only [ε₁, Polynomial.eval_sub, Polynomial.eval_C, hg₁_ev, hg₁_0]
        ring
      · have happ := happrox k K r' hr' hprec Z hZ_gt h_Z hh_wp hh_gt
        have hrow := hZ_sol 0
        have hev2 : g₂.eval Z = f₂.eval (x₀ + Z) := shiftPoly_eval f₂ x₀ Z
        have hev3 : g₃.eval Z = f₃.eval (x₀ + Z) := shiftPoly_eval f₃ x₀ Z
        rw [← hev2, ← hev3]
        exact asEq_trans p happ hrow
    · -- Case 2: Exact finite `𝔽_p`-coset!
      right; left
      push Not at huncolQ
      refine ⟨z₁₀, hz₁₀, fun β => ?_⟩
      constructor
      · rintro ⟨x, z₁, hx, hwp1, hrow2⟩
        let Z : L := x - x₀
        have hx_eq : x = x₀ + Z := by dsimp only [Z]; ring
        by_cases hZ0 : Z = 0
        · have hxx₀ : x = x₀ := by rw [hx_eq, hZ0, add_zero]
          subst hxx₀
          have hdiff0 : wp p (z₁ - z₁₀) = 0 := by rw [wp_sub, hwp1, hz₁₀, sub_self]
          obtain ⟨k, hk⟩ := (wp_eq_zero_iff_exists_zcast p _).mp hdiff0
          refine ⟨k, ?_⟩
          have hz₁eq : z₁ = z₁₀ + (zcast p k : L) := by
            have := eq_add_of_sub_eq hk.symm; rw [this]; ring
          rwa [← hz₁eq]
        · have hZ_pos : r < addVal v Z := hx.resolve_left hZ0
          let r' : ℝ := (r + addVal v Z) / 2
          have hr' : r < r' := by dsimp only [r']; linarith
          have hZ_gt' : HasValGt v Z r' := Or.inr (by dsimp only [r']; linarith)
          -- Pick `K : ℕ` with `p^K * (r' - r) + C₂ > 0`!
          obtain ⟨K, hK⟩ : ∃ K : ℕ, 0 < (p : ℝ) ^ K * (r' - r) + C₂ := by
            obtain ⟨N, hN⟩ := exists_nat_gt (|C₂| / (r' - r))
            refine ⟨N, ?_⟩
            have h1 : |C₂| < (N : ℝ) * (r' - r) := (div_lt_iff₀ (sub_pos.mpr hr')).mp hN
            have h2 : (N : ℝ) ≤ (p : ℝ) ^ N := by
              have hnat : N ≤ p ^ N := le_trans (Nat.lt_two_pow_self (n := N)).le
                (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le N)
              exact_mod_cast hnat
            have h3 : -|C₂| ≤ C₂ := neg_abs_le C₂
            nlinarith
          have hε_ge := hε₁_val r' hr' Z hZ_gt'
          obtain ⟨h_Z, hh_wp, hh_ge⟩ := exists_wp_root_of_pos_val v p hHensel (sub_pos.mpr hr') hε_ge
          have hh_gt : HasValGt v h_Z 0 := hasValGt_zero_of_hasValGe_pos v (sub_pos.mpr hr') hh_ge
          have hwp_base : wp p (z₁₀ + P₁.eval Z + h_Z) = f₁.eval x - α := by
            rw [wp_add, wp_add, hz₁₀, hh_wp]
            have hP₁_ev : wp p (P₁.eval Z) = g₁.eval Z - (asReduce p g₁).eval Z := by
              have h := congrArg (Polynomial.eval Z) hP₁_wp
              simpa [wp, Polynomial.eval_sub, Polynomial.eval_pow] using h
            rw [hP₁_ev]
            have hg₁_ev : g₁.eval Z = f₁.eval x := by rw [hx_eq]; exact shiftPoly_eval f₁ x₀ Z
            have hg₁_0 : g₁.eval 0 = f₁.eval x₀ := by simp [g₁, shiftPoly_eval]
            simp only [ε₁, Polynomial.eval_sub, Polynomial.eval_C, hg₁_ev, hg₁_0]
            ring
          have hker : wp p (z₁ - (z₁₀ + P₁.eval Z + h_Z)) = 0 := by
            rw [wp_sub, hwp1, hwp_base, sub_self]
          obtain ⟨k, hk⟩ := (wp_eq_zero_iff_exists_zcast p _).mp hker
          have hz₁_eq : z₁ = z₁₀ + (zcast p k : L) + P₁.eval Z + h_Z := by
            have := eq_add_of_sub_eq hk.symm; rw [this]; ring
          have hcolQ := huncolQ k K r' hr' hK
          have happ := happrox k K r' hr' hK Z hZ_gt' h_Z hh_wp hh_gt
          have heval_col := isCollapsedAt_eval_asEq v p hHensel hcolQ hZ_gt'
          rw [hQ_zero] at heval_col
          have hev2 : g₂.eval Z = f₂.eval x := by rw [hx_eq]; exact shiftPoly_eval f₂ x₀ Z
          have hev3 : g₃.eval Z = f₃.eval x := by rw [hx_eq]; exact shiftPoly_eval f₃ x₀ Z
          rw [← hz₁_eq, hev2, hev3] at happ
          exact ⟨k, asEq_trans p (asEq_symm p heval_col) (asEq_trans p (asEq_symm p happ) hrow2)⟩
      · rintro ⟨k, haseq⟩
        refine ⟨x₀, z₁₀ + (zcast p k : L), by rw [sub_self]; exact Or.inl rfl, ?_, haseq⟩
        rw [wp_add, hz₁₀, (wp_eq_zero_iff_exists_zcast p _).mpr ⟨k, rfl⟩, add_zero]
  · -- Case 1: Row 1 unsolvable on the entire open ball!
    left
    intro β
    rintro ⟨x, z₁, hx, hwp1, _⟩
    apply hα
    have hcon := isCollapsedAt_eval_asEq v p hHensel hcol1 hx
    simp only [shiftPoly_eval, add_zero] at hcon
    have hx_eq : x₀ + (x - x₀) = x := by ring
    rw [hx_eq] at hcon
    have h1 : InWP p (f₁.eval x - α) := ⟨z₁, hwp1⟩
    have hrew : f₁.eval x₀ - α = (f₁.eval x - α) - (f₁.eval x - f₁.eval x₀) := by ring
    rw [hrew]
    exact inWP_sub p h1 hcon

/-- **PART I — THEOREM 2B (Joint $(\alpha, \beta)$ Failure of Affineness & Non-Descent to $L/\wp(L)$):**
Over ANY perfect rank-1 char-$p$ valued field $(L, v)$ with $\mathfrak{m}_L \subseteq \wp(L)$
and uniformizer/element $\pi \neq 0$ with $v(\pi) < 1$ (so $r := \mathrm{addVal}\,v\,\pi > 0$):
consider the collapsed-Row-1 Heisenberg system
$$z_1^p - z_1 = x - \alpha, \qquad z_2^p - z_2 = z_1 (\pi^{-1} x) - \beta \qquad (x \in B^\circ(0, r)).$$
1. **Exact Valuation-Stratified Joint Set:**
   `Solvable α β ↔ ∃ u : L, wp p u = -α ∧ ((HasValGe v u 0 ∧ InWP p β) ∨ ¬ HasValGe v u 0)`.
2. **Failure of Affineness AND Failure of Descent to $(L/\wp(L))^2$:**
   For ANY $\beta_0 \in L$ with $\beta_0 \notin \wp(L)$, setting $\alpha_1 := -\wp(\pi^{-1})$:
   - `ASEq p α₁ 0` (so $[\alpha_1] = [0]$ in $L/\wp(L)$!),
   - `(0, 0)`, `(α₁, 0)`, and `(α₁, β₀)` ALL lie in $\mathcal{S}$,
   - YET `(α₁, β₀) - (α₁, 0) + (0, 0) = (0, β₀) ∉ S`! -/
theorem perfect_heisenberg_joint_non_affine [PerfectRing L p]
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {π : L} (hπ_ne : π ≠ 0) (hπ_lt1 : v π < 1) :
    let r : ℝ := addVal v π
    let Solvable : L → L → Prop := fun α β =>
      ∃ x z₁ : L, HasValGt v x r ∧ wp p z₁ = x - α ∧ ASEq p (z₁ * (π⁻¹ * x)) β
    (∀ α β : L, Solvable α β ↔
      ∃ u : L, wp p u = -α ∧ ((HasValGe v u 0 ∧ InWP p β) ∨ ¬ HasValGe v u 0)) ∧
    (∀ β₀ : L, ¬ InWP p β₀ →
      let α₁ : L := -wp p π⁻¹
      ASEq p α₁ 0 ∧ Solvable 0 0 ∧ Solvable α₁ 0 ∧ Solvable α₁ β₀ ∧ ¬ Solvable 0 β₀) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hNontriv : ∃ π' : L, π' ≠ 0 ∧ v π' < 1 := ⟨π, hπ_ne, hπ_lt1⟩
  have hr_pos : 0 < addVal v π := ((val_lt_one_iff_hasValGt_zero v π).mp hπ_lt1).resolve_left hπ_ne
  intro r Solvable
  have hchar : ∀ α β : L, Solvable α β ↔
      ∃ u : L, wp p u = -α ∧ ((HasValGe v u 0 ∧ InWP p β) ∨ ¬ HasValGe v u 0) := by
    intro α β
    constructor
    · rintro ⟨x, z₁, hx_gt, hwp1, hrow2⟩
      have hx_pos : HasValGt v x 0 := hasValGt_mono v hr_pos.le hx_gt
      have hx_wp : InWP p x := hHensel x ((val_lt_one_iff_hasValGt_zero v x).mpr hx_pos)
      obtain ⟨hx_r, hhx_wp, hhx_ge⟩ :=
        exists_wp_root_of_pos_val v p hHensel hr_pos (hasValGt_imp_hasValGe v hx_gt)
      let u : L := z₁ - hx_r
      have hu_wp : wp p u = -α := by
        dsimp only [u]; rw [wp_sub, hwp1, hhx_wp]; ring
      refine ⟨u, hu_wp, ?_⟩
      by_cases hu0 : HasValGe v u 0
      · left
        refine ⟨hu0, ?_⟩
        have hz₁_ge0 : HasValGe v z₁ 0 := by
          have : z₁ = u + hx_r := by dsimp only [u]; ring
          rw [this]; exact CoupledAS.hasValGe_add v hu0 (CoupledAS.hasValGe_mono v hr_pos.le hhx_ge)
        have hπx_gt0 : HasValGt v (π⁻¹ * x) 0 := by
          have hinv : HasValGe v π⁻¹ (-r) := Or.inr (le_of_eq (CoupledAS.addVal_inv v hπ_ne).symm)
          have hm := hasValGt_mul_of_ge_gt v hinv hx_gt
          simpa using hm
        have hprod_gt0 : HasValGt v (z₁ * (π⁻¹ * x)) 0 := by
          have hm := hasValGt_mul_of_ge_gt v hz₁_ge0 hπx_gt0
          simpa using hm
        have hprod_wp : InWP p (z₁ * (π⁻¹ * x)) :=
          hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr hprod_gt0)
        have hrew : β = z₁ * (π⁻¹ * x) - (z₁ * (π⁻¹ * x) - β) := by ring
        rw [hrew]
        exact inWP_sub p hprod_wp hrow2
      · exact Or.inr hu0
    · rintro ⟨u, hu_wp, hcase⟩
      rcases hcase with ⟨_, hβ⟩ | hu_neg
      · refine ⟨0, u, Or.inl rfl, by rw [hu_wp]; ring, ?_⟩
        rw [mul_zero, mul_zero, ASEq, zero_sub]
        exact inWP_neg p hβ
      · -- `¬ HasValGe v u 0` means `u ≠ 0` and `addVal v u < 0`!
        have hu_ne : u ≠ 0 := fun h0 => hu_neg (Or.inl h0)
        have hu_lt0 : addVal v u < 0 := by
          by_contra hge; push Not at hge; exact hu_neg (Or.inr hge)
        -- Linear map `x ↦ (u * π⁻¹) * x` on `{x | HasValGt v x r}` is surjective onto `L / wp(L)`!
        let a_lin : Fin 1 → L := fun _ => u * π⁻¹
        have hind : ∀ c : Fin 1 → ZMod p, c ≠ 0 →
            ¬ HasValGe v (∑ i : Fin 1, zcast p (c i) * a_lin i) (-r) := by
          intro c hc hge
          have hc0 : c 0 ≠ 0 := by intro hz; apply hc; funext i; fin_cases i; exact hz
          rw [Fin.sum_univ_one] at hge
          dsimp only [a_lin] at hge
          have hcL : (zcast p (c 0) : L) ≠ 0 := fun hz =>
            hc0 ((ZMod.castHom (dvd_refl p) L).injective (by simpa [zcast] using hz))
          have hprod_ne : (zcast p (c 0) : L) * (u * π⁻¹) ≠ 0 :=
            mul_ne_zero hcL (mul_ne_zero hu_ne (inv_ne_zero hπ_ne))
          have hval := hge.resolve_left hprod_ne
          rw [addVal_mul v hcL (mul_ne_zero hu_ne (inv_ne_zero hπ_ne)), addVal_zcast v p hc0,
            zero_add, addVal_mul v hu_ne (inv_ne_zero hπ_ne), CoupledAS.addVal_inv v hπ_ne] at hval
          linarith
        obtain ⟨x, hx_gt, hx_sol⟩ :=
          linear_open_ball_surjective v p hNontriv a_lin r hind (fun _ : Fin 1 => β)
        obtain ⟨h_x, hhx_wp, hhx_ge⟩ :=
          exists_wp_root_of_pos_val v p hHensel hr_pos (hasValGt_imp_hasValGe v hx_gt)
        refine ⟨x, u + h_x, hx_gt, ?_, ?_⟩
        · rw [wp_add, hu_wp, hhx_wp]; ring
        · have hsplit : (u + h_x) * (π⁻¹ * x) = (u * π⁻¹) * x + h_x * (π⁻¹ * x) := by ring
          rw [hsplit]
          have hπx_gt0 : HasValGt v (π⁻¹ * x) 0 := by
            have hinv : HasValGe v π⁻¹ (-r) := Or.inr (le_of_eq (CoupledAS.addVal_inv v hπ_ne).symm)
            simpa using hasValGt_mul_of_ge_gt v hinv hx_gt
          have herr_gt0 : HasValGt v (h_x * (π⁻¹ * x)) 0 := by
            have hm := hasValGt_mul_of_ge_gt v (CoupledAS.hasValGe_mono v hr_pos.le hhx_ge) hπx_gt0
            simpa using hm
          have herr_as : ASEq p (h_x * (π⁻¹ * x)) 0 := by
            rw [ASEq, sub_zero]
            exact hHensel _ ((val_lt_one_iff_hasValGt_zero v _).mpr herr_gt0)
          have hmain : ASEq p ((u * π⁻¹) * x) β := hx_sol 0
          simpa using asEq_add p hmain herr_as
  refine ⟨hchar, fun β₀ hβ₀ => ?_⟩
  let α₁ : L := -wp p π⁻¹
  have hπinv_neg : ¬ HasValGe v π⁻¹ 0 := by
    intro hge
    have hval := hge.resolve_left (inv_ne_zero hπ_ne)
    rw [CoupledAS.addVal_inv v hπ_ne] at hval
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ASEq, sub_zero]; exact inWP_neg p ⟨π⁻¹, rfl⟩
  · exact (hchar 0 0).mpr ⟨0, by rw [wp_zero, neg_zero], Or.inl ⟨Or.inl rfl, inWP_zero p⟩⟩
  · exact (hchar α₁ 0).mpr ⟨π⁻¹, by dsimp only [α₁]; ring, Or.inr hπinv_neg⟩
  · exact (hchar α₁ β₀).mpr ⟨π⁻¹, by dsimp only [α₁]; ring, Or.inr hπinv_neg⟩
  · intro h0β
    obtain ⟨u, hu_wp, hcase⟩ := (hchar 0 β₀).mp h0β
    rw [neg_zero] at hu_wp
    obtain ⟨k, rfl⟩ := (wp_eq_zero_iff_exists_zcast p u).mp hu_wp
    have hk_ge0 : HasValGe v (zcast p k : L) 0 := hasValGe_zcast v p k
    rcases hcase with ⟨_, hβ⟩ | hnot
    · exact hβ₀ hβ
    · exact hnot hk_ge0

end PerfectHeisenbergCollapsed

/-! ## Section 3: Multi-Parameter Heisenberg Phase Transition in $R_1$ (All Primes $p$) -/

section R1MultiParamHeisenberg

private theorem mem_supp {p : ℕ} {f : HSeries p} {q : ℚ} : q ∈ f.support ↔ f.coeff q ≠ 0 :=
  HahnSeries.mem_support f q

private theorem ray_step_unique (p : ℕ) [Fact p.Prime] {E δ0 : ℚ} (hδ0 : 0 < δ0) {k₁ k₂ : ℕ}
    (heq : E - δ0 / (p : ℚ) ^ k₁ = E - δ0 / (p : ℚ) ^ k₂) : k₁ = k₂ := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h1 : δ0 / (p : ℚ) ^ k₁ = δ0 / (p : ℚ) ^ k₂ := by linarith
  have h2 : (p : ℚ) ^ k₁ = (p : ℚ) ^ k₂ := by
    have hm1 := congrArg (· * (p : ℚ) ^ k₁) h1
    rw [div_mul_cancel₀ _ (pow_pos hp_pos k₁).ne'] at hm1
    have hm2 := congrArg (· * (p : ℚ) ^ k₂) hm1
    have hmul : δ0 / (p : ℚ) ^ k₂ * (p : ℚ) ^ k₁ * (p : ℚ) ^ k₂ = δ0 * (p : ℚ) ^ k₁ := by
      field_simp [(pow_pos hp_pos k₂).ne']
    rw [hmul] at hm2
    exact mul_left_cancel₀ hδ0.ne' hm2.symm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_pow_right₀ hp_gt1 hlt).ne h2
  · exact (pow_lt_pow_right₀ hp_gt1 hgt).ne' h2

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

private theorem R1_unit_inv (p : ℕ) [Fact p.Prime] {u : HSeries p} (hu : InR1 p u)
    (hu0 : u.coeff 0 = 1) :
    ∃ uinv : HSeries p, InR1 p uinv ∧ uinv.coeff 0 = 1 ∧ TruncEq (u * uinv) 1 := by
  let r : HSeries p := 1 - u
  have hr_R1 : InR1 p r := inR1_sub (inR1_one p) hu
  have hr_pos : ∀ q ∈ r.support, 0 < q := by
    intro q hq
    have hnn := (hr_R1.1 q hq).1
    by_contra hle
    have hq0 : q = 0 := le_antisymm (not_lt.mp hle) hnn
    subst hq0; rw [mem_supp] at hq
    apply hq; dsimp only [r]; rw [HahnSeries.coeff_sub, hu0]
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
  let uinv : HSeries p := ∑ k ∈ Finset.range N, r ^ k
  have huinv_0 : uinv.coeff 0 = 1 := by
    dsimp only [uinv]; rw [HahnSeries.coeff_sum]
    rw [Finset.sum_eq_single 0]
    · rw [pow_zero]; change (HahnSeries.single (0 : ℚ) (1 : ZMod p)).coeff 0 = 1; simp
    · intro k _ hk0
      by_contra hne
      have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have := hpow_ge k 0 (mem_supp.mpr hne)
      nlinarith
    · intro hnot; exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le one_pos (le_max_right N0 1))) hnot
  refine ⟨uinv, inR1_sum _ _ fun k _ => inR1_pow hr_R1 k, huinv_0, fun q hq => ?_⟩
  have hprod : u * uinv = 1 - r ^ N := by
    have hu_eq : u = 1 - r := by dsimp only [r]; ring
    rw [hu_eq]
    have hcomm : (1 - r) * uinv = -(uinv * (r - 1)) := by ring
    rw [hcomm]; dsimp only [uinv]; rw [geom_sum_mul]; ring
  rw [hprod, HahnSeries.coeff_sub]
  have hrN0 : (r ^ N).coeff q = 0 := by by_contra hne; linarith [hrN_ge q (mem_supp.mpr hne)]
  rw [hrN0, sub_zero]

private theorem isZInvP_mul_nat {p : ℕ} {q : ℚ} (hq : IsZInvP p q) (n : ℕ) :
    IsZInvP p ((n : ℚ) * q) := by
  obtain ⟨a, k, rfl⟩ := hq
  exact ⟨(n : ℤ) * a, k, by push_cast; ring⟩

private theorem isZInvP_mul_p_sub_one {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : IsZInvP p q) :
    IsZInvP p (((p : ℚ) - 1) * q) := by
  have heq : ((p : ℚ) - 1) * q = (p : ℚ) * q - q := by ring
  rw [heq]; exact isZInvP_sub (isZInvP_mul_p hq) hq

private theorem asOp_truncEq_congr (p : ℕ) [Fact p.Prime] {α : ℚ} (hα0 : 0 ≤ α)
    {f g : HSeries p} (hfg : TruncEq f g) :
    TruncEq (asOp p (tQ p α) f) (asOp p (tQ p α) g) := by
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  intro q hq
  unfold asOp
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, hahn_coeff_pow_prime, hahn_coeff_pow_prime,
    HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul, one_mul]
  have hqp : q / (p : ℚ) < 1 := by rw [div_lt_iff₀ hp_pos]; linarith
  have hqa : q - α < 1 := by linarith
  rw [hfg (q / (p : ℚ)) hqp, hfg (q - α) hqa]

/-- **PART II — THEOREM 3A (Exact General Kernel of $\mathcal{A}_{t^{(p-1)B}}$ in $R_1$ — ALL Primes $p$):**
For EVERY prime $p$, EVERY $B \in (0, 1/p]$ with `IsZInvP p B`, and EVERY $h \in R_1$:
$$h^p - t^{(p-1)B} h \equiv 0 \pmod t \iff \exists (k : \mathbb{F}_p)\,(h' \in R_1),\;
h \equiv k \cdot t^B + h' \pmod t \land \mathrm{supp}(h') \subseteq [1 - (p-1)B, \infty)!$$ -/
theorem R1_asOp_kernel_eq (p : ℕ) [Fact p.Prime] {B : ℚ} (hB0 : 0 < B)
    (hB_le : B ≤ (1 : ℚ) / (p : ℚ)) (hBp : IsZInvP p B)
    {h : HSeries p} (hh : InR1 p h) :
    TruncEq (asOp p (tQ p (((p : ℚ) - 1) * B)) h) 0 ↔
    ∃ (k : ZMod p) (h' : HSeries p), InR1 p h' ∧
      TruncEq h (HahnSeries.single B k + h') ∧
      ∀ q ∈ h'.support, 1 - ((p : ℚ) - 1) * B ≤ q := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  set α : ℚ := ((p : ℚ) - 1) * B
  have hα_pos : 0 < α := mul_pos hpm1_pos hB0
  have hpB_le1 : (p : ℚ) * B ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hB_le hp_pos.le
    rwa [mul_one_div_cancel hp_pos.ne'] at hm
  have hB_le_1mα : B ≤ 1 - α := by dsimp only [α]; linarith
  have h1mα_ge : (1 : ℚ) / (p : ℚ) ≤ 1 - α := by
    have h1 : α ≤ 1 - (1 : ℚ) / (p : ℚ) := by
      dsimp only [α]
      have h2 : ((p : ℚ) - 1) * ((1 : ℚ) / (p : ℚ)) = 1 - (1 : ℚ) / (p : ℚ) := by
        field_simp [hp_pos.ne']
      have h3 := mul_le_mul_of_nonneg_left hB_le hpm1_pos.le
      linarith
    linarith
  constructor
  · intro hker
    -- Step 1: No support of `h` lies in `[0, B)`.
    have hno_ltB : ∀ q ∈ h.support, B ≤ q := by
      by_contra hnot; push Not at hnot
      let S := hh.2.toFinset.filter (fun q => q < B)
      have hSne : S.Nonempty := by
        obtain ⟨q, hq, hlt⟩ := hnot
        exact ⟨q, Finset.mem_filter.mpr ⟨hh.2.mem_toFinset.mpr hq, hlt⟩⟩
      let qm := S.min' hSne
      have hqm_mem : qm ∈ h.support := hh.2.mem_toFinset.mp (Finset.mem_filter.mp (Finset.min'_mem S hSne)).1
      have hqm_lt : qm < B := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hqm_ne : h.coeff qm ≠ 0 := mem_supp.mp hqm_mem
      have hpqm_lt1 : (p : ℚ) * qm < 1 := by nlinarith
      have h0 := hker ((p : ℚ) * qm) hpqm_lt1
      unfold asOp at h0
      rw [HahnSeries.coeff_zero, HahnSeries.coeff_sub, hahn_coeff_pow_prime,
        mul_div_cancel_left₀ qm hp_pos.ne', HahnSeries.coeff_single_mul, one_mul] at h0
      have hprev_lt : (p : ℚ) * qm - α < qm := by dsimp only [α]; nlinarith
      have hprev0 : h.coeff ((p : ℚ) * qm - α) = 0 := by
        by_contra hne
        have hmem : (p : ℚ) * qm - α ∈ S :=
          Finset.mem_filter.mpr ⟨hh.2.mem_toFinset.mpr (mem_supp.mpr hne), lt_trans hprev_lt hqm_lt⟩
        linarith [Finset.min'_le S _ hmem]
      rw [hprev0, sub_zero] at h0
      exact hqm_ne h0
    -- Step 2: No support of `h` lies in `(B, 1 - α)`.
    have hno_mid : ∀ q ∈ h.support, B < q → 1 - α ≤ q := by
      by_contra hnot; push Not at hnot
      let S := hh.2.toFinset.filter (fun q => B < q ∧ q < 1 - α)
      have hSne : S.Nonempty := by
        obtain ⟨q, hq, hlo, hhi⟩ := hnot
        exact ⟨q, Finset.mem_filter.mpr ⟨hh.2.mem_toFinset.mpr hq, hlo, hhi⟩⟩
      let qm := S.min' hSne
      have hqm_mem : qm ∈ h.support := hh.2.mem_toFinset.mp (Finset.mem_filter.mp (Finset.min'_mem S hSne)).1
      have hqm_lo : B < qm := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2.1
      have hqm_hi : qm < 1 - α := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2.2
      have hqm_ne : h.coeff qm ≠ 0 := mem_supp.mp hqm_mem
      have h0 := hker (qm + α) (by linarith)
      unfold asOp at h0
      rw [HahnSeries.coeff_zero, HahnSeries.coeff_sub, hahn_coeff_pow_prime,
        HahnSeries.coeff_single_mul, one_mul, add_sub_cancel_right] at h0
      have hprev_lo : B < (qm + α) / (p : ℚ) := by
        rw [lt_div_iff₀ hp_pos]; dsimp only [α]; nlinarith
      have hprev_lt : (qm + α) / (p : ℚ) < qm := by
        rw [div_lt_iff₀ hp_pos]; dsimp only [α]; nlinarith
      have hprev0 : h.coeff ((qm + α) / (p : ℚ)) = 0 := by
        by_contra hne
        have hmem : (qm + α) / (p : ℚ) ∈ S :=
          Finset.mem_filter.mpr ⟨hh.2.mem_toFinset.mpr (mem_supp.mpr hne),
            hprev_lo, lt_trans hprev_lt hqm_hi⟩
        linarith [Finset.min'_le S _ hmem]
      rw [hprev0, zero_sub, neg_eq_zero] at h0
      exact hqm_ne h0
    -- Assemble `k` and `h'` cleanly (avoiding overlap when `B = 1 - α`!)
    let k : ZMod p := if B < 1 - α then h.coeff B else 0
    let h' : HSeries p := HahnSeries.mk (fun q => if 1 - α ≤ q ∧ q < 1 then h.coeff q else 0)
      (h.isPWO_support.mono fun q hq => by
        simp only [Function.mem_support] at hq
        split_ifs at hq with hc
        · exact mem_supp.mpr hq
        · exact (hq rfl).elim)
    have hh'_sub : h'.support ⊆ h.support := fun q hq => by
      rw [mem_supp] at hq; change (if 1 - α ≤ q ∧ q < 1 then h.coeff q else 0) ≠ 0 at hq
      split_ifs at hq with hc
      · exact mem_supp.mpr hq
      · exact (hq rfl).elim
    have hh'_R1 : InR1 p h' := ⟨fun q hq => hh.1 q (hh'_sub hq), hh.2.subset hh'_sub⟩
    have hh'_ge : ∀ q ∈ h'.support, 1 - α ≤ q := fun q hq => by
      rw [mem_supp] at hq; change (if 1 - α ≤ q ∧ q < 1 then h.coeff q else 0) ≠ 0 at hq
      split_ifs at hq with hc
      · exact hc.1
      · exact (hq rfl).elim
    refine ⟨k, h', hh'_R1, ?_, hh'_ge⟩
    intro q hq
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single]
    have hh'_coeff : h'.coeff q = if 1 - α ≤ q ∧ q < 1 then h.coeff q else 0 := rfl
    rw [hh'_coeff]
    rcases lt_trichotomy q B with hlt | rfl | hgt
    · have hq0 : h.coeff q = 0 := by by_contra hne; linarith [hno_ltB q (mem_supp.mpr hne)]
      rw [hq0, ite_eq_right hlt.ne, ite_eq_right (fun hc => by linarith [hc.1, hB_le_1mα]), add_zero]
    · by_cases hlt1 : q < 1 - α
      · dsimp only [k]; rw [ite_eq_left hlt1, ite_eq_left rfl, ite_eq_right (fun hc => by linarith [hc.1]), add_zero]
      · have hBeq : q = 1 - α := le_antisymm hB_le_1mα (not_lt.mp hlt1)
        dsimp only [k]; rw [ite_eq_right hlt1, ite_eq_left rfl, zero_add,
          ite_eq_left ⟨le_of_eq hBeq.symm, hq⟩]
    · rw [ite_eq_right hgt.ne', zero_add]
      by_cases hge : 1 - α ≤ q
      · rw [ite_eq_left ⟨hge, hq⟩]
      · rw [ite_eq_right (fun hc => hge hc.1)]
        by_contra hne
        exact hge (hno_mid q (mem_supp.mpr hne) hgt)
  · rintro ⟨k, h', _, htr, hh'_ge⟩
    have hcongr := asOp_truncEq_congr p hα_pos.le htr
    have hlin : asOp p (tQ p α) (HahnSeries.single B k + h') =
        asOp p (tQ p α) (HahnSeries.single B k) + asOp p (tQ p α) h' := by
      unfold asOp; rw [add_pow_char, mul_add]; ring
    have hsingle0 : asOp p (tQ p α) (HahnSeries.single B k) = 0 := by
      unfold asOp
      rw [HahnSeries.single_pow, nsmul_eq_mul, ZMod.pow_card, HahnSeries.single_mul_single, one_mul]
      have hadd : α + B = (p : ℚ) * B := by dsimp only [α]; ring
      rw [hadd, sub_self]
    intro q hq
    rw [hcongr q hq, hlin, hsingle0, zero_add, HahnSeries.coeff_zero]
    unfold asOp
    rw [HahnSeries.coeff_sub, hahn_coeff_pow_prime, HahnSeries.coeff_single_mul, one_mul]
    have h1 : h'.coeff (q / (p : ℚ)) = 0 := by
      by_contra hne
      have hge := hh'_ge _ (mem_supp.mpr hne)
      have hm := mul_le_mul_of_nonneg_left (le_trans h1mα_ge hge) hp_pos.le
      rw [mul_one_div_cancel hp_pos.ne', mul_div_cancel₀ q hp_pos.ne'] at hm
      linarith
    have h2 : h'.coeff (q - α) = 0 := by
      by_contra hne; linarith [hh'_ge _ (mem_supp.mpr hne)]
    rw [h1, h2, sub_self]

/-- **PART II — THEOREM 3B (Universal Shallow Collapse Below $\gamma_{\mathrm{crit}} = (p-1)B_1 + p B_2 - 1$ — ALL Primes $p$):**
For EVERY prime $p$, EVERY $B_1, B_2 \in (0, 1/p]$ with `IsZInvP p`, EVERY shallow
$0 \le \gamma < (p - 1) B_1 + p B_2 - 1$ (`IsZInvP p γ`), EVERY unit $u \in R_1$ ($u_0 = 1$),
and EVERY Row-1-solvable $c_1 \in R_1$:
shifting $z_1$ by a continuous kernel element $h \in \mathfrak{m}_{R_1}^{1 - (p-1)B_1}$ kills ALL
Row-2 ray invariants AND the $E_2$-digit simultaneously, so the 2-step multi-parameter Heisenberg
system is ALWAYS jointly solvable in $R_1^2$! -/
theorem R1_heisenberg_multiparam_shallow_surjective (p : ℕ) [Fact p.Prime]
    {B₁ B₂ γ : ℚ} (hB₁0 : 0 < B₁) (hB₁le : B₁ ≤ (1 : ℚ) / (p : ℚ)) (hB₁p : IsZInvP p B₁)
    (hB₂0 : 0 < B₂) (hB₂le : B₂ ≤ (1 : ℚ) / (p : ℚ)) (hB₂p : IsZInvP p B₂)
    (hγ0 : 0 ≤ γ) (hγ_lt : γ < ((p : ℚ) - 1) * B₁ + (p : ℚ) * B₂ - 1) (hγp : IsZInvP p γ)
    {u c₁ : HSeries p} (hu : InR1 p u) (hu0 : u.coeff 0 = 1)
    (hsol1 : ∃ z₁ : HSeries p, InR1 p z₁ ∧ TruncEq (asOp p (tQ p (((p : ℚ) - 1) * B₁)) z₁) c₁) :
    ∃ z₁ z₂ : HSeries p, InR1 p z₁ ∧ InR1 p z₂ ∧
      TruncEq (asOp p (tQ p (((p : ℚ) - 1) * B₁)) z₁) c₁ ∧
      TruncEq (asOp p (tQ p (((p : ℚ) - 1) * B₂)) z₂) (z₁ * (tQ p γ * u)) := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  set α₁ : ℚ := ((p : ℚ) - 1) * B₁
  set α₂ : ℚ := ((p : ℚ) - 1) * B₂
  set E₂ : ℚ := (p : ℚ) * B₂
  have hα₁_pos : 0 < α₁ := mul_pos hpm1_pos hB₁0
  have hα₂_pos : 0 < α₂ := mul_pos hpm1_pos hB₂0
  have hα₂_le : α₂ ≤ 1 - (1 : ℚ) / (p : ℚ) := by
    dsimp only [α₂]
    have h1 : ((p : ℚ) - 1) * ((1 : ℚ) / (p : ℚ)) = 1 - (1 : ℚ) / (p : ℚ) := by
      field_simp [hp_pos.ne']
    have h2 := mul_le_mul_of_nonneg_left hB₂le hpm1_pos.le
    linarith
  have hα₂p : IsZInvP p α₂ := isZInvP_mul_p_sub_one hB₂p
  have hE₂_pos : 0 < E₂ := mul_pos hp_pos hB₂0
  have hE₂_le1 : E₂ ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hB₂le hp_pos.le
    rwa [mul_one_div_cancel hp_pos.ne'] at hm
  have hE₂p : IsZInvP p E₂ := isZInvP_mul_p hB₂p
  have hB₂_eq : α₂ / ((p : ℚ) - 1) = B₂ := mul_div_cancel_left₀ B₂ hpm1_pos.ne'
  have hE₂_eq : (p : ℚ) * (α₂ / ((p : ℚ) - 1)) = E₂ := by rw [hB₂_eq]
  have h1mα₁_pos : 0 < 1 - α₁ := by
    have h1 : α₁ ≤ 1 - (1 : ℚ) / (p : ℚ) := by
      dsimp only [α₁]
      have h2 : ((p : ℚ) - 1) * ((1 : ℚ) / (p : ℚ)) = 1 - (1 : ℚ) / (p : ℚ) := by
        field_simp [hp_pos.ne']
      have h3 := mul_le_mul_of_nonneg_left hB₁le hpm1_pos.le
      linarith
    have : (0 : ℚ) < (1 : ℚ) / (p : ℚ) := div_pos one_pos hp_pos
    linarith
  obtain ⟨uinv, huinv_R1, _, hu_mul⟩ := R1_unit_inv p hu hu0
  obtain ⟨z₁₀, hz₁₀_R1, hz₁₀_sol⟩ := hsol1
  let c₂ : HSeries p := tQ p γ * u
  have hc₂_R1 : InR1 p c₂ := inR1_mul (inR1_single hγ0 hγp 1) hu
  let w : HSeries p := truncOne (z₁₀ * c₂)
  have hw_R1 : InR1 p w := inR1_truncOne (inR1_mul hz₁₀_R1 hc₂_R1)
  classical
  let S := hw_R1.2.toFinset.filter (fun q => q < E₂)
  have hray_of (q : ℚ) (hq : q ∈ S) :
      ∃ δ0 : ℚ, B₂ < δ0 ∧ δ0 ≤ E₂ ∧ ∃ k : ℕ, q = E₂ - δ0 / (p : ℚ) ^ k := by
    have hmem := Finset.mem_filter.mp hq
    have h0 := (hw_R1.1 q (hw_R1.2.mem_toFinset.mp hmem.1)).1
    obtain ⟨δ0, k, hlo, hhi, heq⟩ := exists_ray_decomp p hB₂0 h0 hmem.2
    exact ⟨δ0, hlo, hhi, k, heq⟩
  let rayOf : ℚ → ℚ := fun q => if h : q ∈ S then Classical.choose (hray_of q h) else E₂
  let stepOf : ℚ → ℕ := fun q => if h : q ∈ S then Classical.choose (Classical.choose_spec (hray_of q h)).2.2 else 0
  have hrayOf_spec (q : ℚ) (hq : q ∈ S) :
      B₂ < rayOf q ∧ rayOf q ≤ E₂ ∧ q = E₂ - rayOf q / (p : ℚ) ^ (stepOf q) := by
    dsimp only [rayOf, stepOf]; simp only [hq, ↓reduceDIte]
    have h1 := Classical.choose_spec (hray_of q hq)
    exact ⟨h1.1, h1.2.1, Classical.choose_spec h1.2.2⟩
  let rays : Finset ℚ := S.image rayOf
  have hgap_pos : 0 < E₂ - (1 - α₁ + γ) := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (E₂ / (E₂ - (1 - α₁ + γ)))
  have hpK_inv : E₂ / (p : ℚ) ^ K < E₂ - (1 - α₁ + γ) := by
    have hnat : K ≤ p ^ K := le_trans (Nat.lt_two_pow_self (n := K)).le
      (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le K)
    have h1 : E₂ / (E₂ - (1 - α₁ + γ)) < (p : ℚ) ^ K := lt_of_lt_of_le hK (by exact_mod_cast hnat)
    rw [div_lt_iff₀ (pow_pos hp_pos K)]
    have := (div_lt_iff₀ hgap_pos).mp h1; linarith
  let aRay (δ0 : ℚ) : ZMod p := -twistedRayInv p 1 E₂ δ0 w
  let h0_rays : HSeries p := ∑ δ0 ∈ rays, HahnSeries.single (E₂ - δ0 / (p : ℚ) ^ K - γ) (aRay δ0)
  let h0_dig : HSeries p := if E₂ < 1 then HahnSeries.single (E₂ - γ) (-w.coeff E₂) else 0
  let h0 : HSeries p := h0_rays + h0_dig
  have hh0_rays_ge : ∀ q ∈ h0_rays.support, 1 - α₁ ≤ q := by
    intro q hq; dsimp only [h0_rays] at hq
    rw [mem_supp, HahnSeries.coeff_sum] at hq
    obtain ⟨δ0, hδ0, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
    have ⟨_, hhi, _⟩ := hrayOf_spec q0 hq0
    rw [HahnSeries.coeff_single] at hne
    split_ifs at hne with heq
    · have hdiv : rayOf q0 / (p : ℚ) ^ K ≤ E₂ / (p : ℚ) ^ K :=
        div_le_div_of_nonneg_right hhi (pow_nonneg hp_pos.le K)
      linarith
    · exact (hne rfl).elim
  have hh0_dig_ge : ∀ q ∈ h0_dig.support, 1 - α₁ ≤ q := by
    intro q hq; dsimp only [h0_dig] at hq
    split_ifs at hq with hlt
    · rw [mem_supp, HahnSeries.coeff_single] at hq
      split_ifs at hq with heq
      · linarith
      · exact (hq rfl).elim
    · rw [mem_supp, HahnSeries.coeff_zero] at hq; exact (hq rfl).elim
  have hh0_ge : ∀ q ∈ h0.support, 1 - α₁ ≤ q := by
    intro q hq; dsimp only [h0] at hq
    rw [mem_supp, HahnSeries.coeff_add] at hq
    by_cases h1 : h0_rays.coeff q ≠ 0
    · exact hh0_rays_ge q (mem_supp.mpr h1)
    · push Not at h1; rw [h1, zero_add] at hq
      exact hh0_dig_ge q (mem_supp.mpr hq)
  have hh0_rays_R1 : InR1 p h0_rays := by
    apply inR1_sum; intro δ0 hδ0
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
    have ⟨_, hhi, heq⟩ := hrayOf_spec q0 hq0
    have hq0_zp : IsZInvP p q0 := (hw_R1.1 q0 (hw_R1.2.mem_toFinset.mp (Finset.mem_filter.mp hq0).1)).2
    have hδ0_zp : IsZInvP p (rayOf q0) := by
      have h1 : rayOf q0 = (E₂ - q0) * (p : ℚ) ^ (stepOf q0) := by
        have hpow : (p : ℚ) ^ (stepOf q0) ≠ 0 := (pow_pos hp_pos _).ne'
        exact (div_eq_iff hpow).mp (by linarith)
      rw [h1]
      exact isZInvP_mul (isZInvP_sub hE₂p hq0_zp) ⟨(p : ℤ) ^ (stepOf q0), 0, by simp⟩
    have hdiv : rayOf q0 / (p : ℚ) ^ K ≤ E₂ / (p : ℚ) ^ K :=
      div_le_div_of_nonneg_right hhi (pow_nonneg hp_pos.le K)
    exact inR1_single (by linarith)
      (isZInvP_sub (isZInvP_sub hE₂p (isZInvP_div_pow_p hδ0_zp K)) hγp) _
  have hh0_dig_R1 : InR1 p h0_dig := by
    dsimp only [h0_dig]; split_ifs with hlt
    · exact inR1_single (by linarith) (isZInvP_sub hE₂p hγp) _
    · exact inR1_zero p
  have hh0_R1 : InR1 p h0 := inR1_add hh0_rays_R1 hh0_dig_R1
  let h : HSeries p := h0 * uinv
  have hh_R1 : InR1 p h := inR1_mul hh0_R1 huinv_R1
  have hh_ge : ∀ q ∈ h.support, 1 - α₁ ≤ q := by
    intro q hq; dsimp only [h] at hq
    rw [mem_supp, HahnSeries.coeff_mul] at hq
    obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    rw [Finset.mem_antidiagonal] at hx
    linarith [hh0_ge x.1 hx.1, (huinv_R1.1 x.2 hx.2.1).1, hx.2.2]
  let z₁ : HSeries p := z₁₀ + h
  have hz₁_R1 : InR1 p z₁ := inR1_add hz₁₀_R1 hh_R1
  have hz₁_sol : TruncEq (asOp p (tQ p α₁) z₁) c₁ := by
    have hh_ker : TruncEq (asOp p (tQ p α₁) h) 0 :=
      (R1_asOp_kernel_eq p hB₁0 hB₁le hB₁p hh_R1).mpr
        ⟨0, h, hh_R1, by simp [truncEq_refl], hh_ge⟩
    intro q hq
    have hlin : asOp p (tQ p α₁) z₁ = asOp p (tQ p α₁) z₁₀ + asOp p (tQ p α₁) h := by
      unfold asOp; dsimp only [z₁]; rw [add_pow_char, mul_add]; ring
    rw [hlin, HahnSeries.coeff_add, hz₁₀_sol q hq, hh_ker q hq, HahnSeries.coeff_zero, add_zero]
  let corr_rays : HSeries p := ∑ δ0 ∈ rays, HahnSeries.single (E₂ - δ0 / (p : ℚ) ^ K) (aRay δ0)
  let corr_dig : HSeries p := if E₂ < 1 then HahnSeries.single E₂ (-w.coeff E₂) else 0
  let corr : HSeries p := corr_rays + corr_dig
  have hcorr_eq : h0 * tQ p γ = corr := by
    dsimp only [h0, corr]; rw [add_mul]
    congr 1
    · dsimp only [h0_rays, corr_rays]; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro δ0 _
      rw [HahnSeries.single_mul_single, mul_one, sub_add_cancel]
    · dsimp only [h0_dig, corr_dig]; split_ifs with hlt
      · rw [HahnSeries.single_mul_single, mul_one, sub_add_cancel]
      · rw [zero_mul]
  have hcorr_rays_lt : ∀ q ∈ corr_rays.support, q < E₂ := by
    intro q hq; dsimp only [corr_rays] at hq
    rw [mem_supp, HahnSeries.coeff_sum] at hq
    obtain ⟨δ0, hδ0, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
    have ⟨hlo, _, _⟩ := hrayOf_spec q0 hq0
    rw [HahnSeries.coeff_single] at hne
    split_ifs at hne with heq
    · have : (0 : ℚ) < rayOf q0 / (p : ℚ) ^ K := div_pos (lt_trans hB₂0 hlo) (pow_pos hp_pos K)
      linarith
    · exact (hne rfl).elim
  have hcorr_lt1 : ∀ q ∈ corr.support, q < 1 := by
    intro q hq; dsimp only [corr] at hq
    rw [mem_supp, HahnSeries.coeff_add] at hq
    by_cases h1 : corr_rays.coeff q ≠ 0
    · exact lt_of_lt_of_le (hcorr_rays_lt q (mem_supp.mpr h1)) hE₂_le1
    · push Not at h1; rw [h1, zero_add] at hq
      dsimp only [corr_dig] at hq
      split_ifs at hq with hlt
      · rw [HahnSeries.coeff_single] at hq; split_ifs at hq with heq
        · linarith
        · exact (hq rfl).elim
      · rw [HahnSeries.coeff_zero] at hq; exact (hq rfl).elim
  have htrunc_eq : truncOne (z₁ * c₂) = w + corr := by
    have h1 : TruncEq (h * c₂) corr := by
      have hassoc : h * c₂ = (h0 * tQ p γ) * (u * uinv) := by dsimp only [h, c₂]; ring
      rw [hassoc, hcorr_eq]
      have hcorr_nn : ∀ q ∈ corr.support, 0 ≤ q := by
        rw [← hcorr_eq]; exact fun q hq => ((inR1_mul hh0_R1 (inR1_single hγ0 hγp 1)).1 q hq).1
      simpa [mul_one] using truncEq_mul_nonneg hcorr_nn hcorr_nn
        (fun q hq => ((inR1_mul hu huinv_R1).1 q hq).1) (fun q hq => ((inR1_one p).1 q hq).1)
        (truncEq_refl corr) hu_mul
    ext q
    rw [truncOne_coeff, HahnSeries.coeff_add]
    split_ifs with hlt
    · dsimp only [z₁]; rw [add_mul, HahnSeries.coeff_add, h1 q hlt]
      dsimp only [w]; rw [truncOne_coeff, ite_eq_left hlt]
    · have hw0 : w.coeff q = 0 := by dsimp only [w]; rw [truncOne_coeff, ite_eq_right hlt]
      have hc0 : corr.coeff q = 0 := by by_contra hne; linarith [hcorr_lt1 q (mem_supp.mpr hne)]
      rw [hw0, hc0, add_zero]
  have hz₁c₂_R1 : InR1 p (z₁ * c₂) := inR1_mul hz₁_R1 hc₂_R1
  have hcorr_rays_fin : corr_rays.support.Finite := by
    have : corr_rays = h0_rays * tQ p γ := by
      dsimp only [h0_rays, corr_rays]; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro δ0 _
      rw [HahnSeries.single_mul_single, mul_one, sub_add_cancel]
    rw [this]; exact (inR1_mul hh0_rays_R1 (inR1_single hγ0 hγp 1)).2
  have hcorr_dig_fin : corr_dig.support.Finite := by
    dsimp only [corr_dig]; split_ifs with hlt
    · exact support_finite_single _ _
    · simp
  have hcorr_fin : corr.support.Finite := support_finite_add hcorr_rays_fin hcorr_dig_fin
  -- Verify BOTH solvability conditions of `R1_single_crit_subcrit_iff`!
  have hray_van : ∀ δ : ℚ, B₂ < δ → δ ≤ E₂ →
      twistedRayInv p 1 E₂ δ (truncOne (z₁ * c₂)) = 0 := by
    intro δ hlo hhi
    have hδ_pos : 0 < δ := lt_trans hB₂0 hlo
    rw [htrunc_eq, twistedRayInv_add p 1 hδ_pos hw_R1.2 hcorr_fin,
      twistedRayInv_add p 1 hδ_pos hcorr_rays_fin hcorr_dig_fin]
    -- `corr_dig` contributes `0` to every ray `< E₂`:
    have hdig_ray0 : twistedRayInv p 1 E₂ δ corr_dig = 0 := by
      have hK0 : ∀ k : ℕ, 0 ≤ k → corr_dig.coeff (E₂ - δ / (p : ℚ) ^ k) = 0 := fun k _ => by
        have hltE : E₂ - δ / (p : ℚ) ^ k < E₂ := by
          have : 0 < δ / (p : ℚ) ^ k := div_pos hδ_pos (pow_pos hp_pos k); linarith
        dsimp only [corr_dig]; split_ifs with hlt
        · rw [HahnSeries.coeff_single, ite_eq_right hltE.ne]
        · exact HahnSeries.coeff_zero
      rw [twistedRayInv_eq_sum_range p 1 hδ_pos hcorr_dig_fin 0 hK0]; simp
    -- `corr_rays` contributes `if δ ∈ rays then aRay δ else 0`:
    have hrays_inv : twistedRayInv p 1 E₂ δ corr_rays = if δ ∈ rays then aRay δ else 0 := by
      have hK_corr : ∀ k : ℕ, K + 1 ≤ k → corr_rays.coeff (E₂ - δ / (p : ℚ) ^ k) = 0 := by
        intro k hk
        dsimp only [corr_rays]; rw [HahnSeries.coeff_sum]
        apply Finset.sum_eq_zero; intro δ0 hδ0
        obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
        have ⟨hlo0, hhi0, _⟩ := hrayOf_spec q0 hq0
        rw [HahnSeries.coeff_single, ite_eq_right]
        intro heq
        have ⟨_, hk_eq⟩ := ray_decomp_unique p hB₂0 (k₁ := k) (k₂ := K) hlo hhi hlo0 hhi0 heq
        omega
      rw [twistedRayInv_eq_sum_range p 1 hδ_pos hcorr_rays_fin (K + 1) hK_corr]
      rw [Finset.sum_eq_single K]
      · simp only [inv_one, one_pow, one_mul]
        dsimp only [corr_rays]; rw [HahnSeries.coeff_sum]
        by_cases hmem : δ ∈ rays
        · rw [ite_eq_left hmem, Finset.sum_eq_single δ]
          · simp
          · intro δ0 hδ0 hne
            obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
            have ⟨hlo0, hhi0, _⟩ := hrayOf_spec q0 hq0
            rw [HahnSeries.coeff_single, ite_eq_right]
            intro heq
            have ⟨hdeq, _⟩ := ray_decomp_unique p hB₂0 (k₁ := K) (k₂ := K) hlo hhi hlo0 hhi0 heq
            exact hne hdeq.symm
          · intro hnot; exact absurd hmem hnot
        · rw [ite_eq_right hmem]
          apply Finset.sum_eq_zero; intro δ0 hδ0
          obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
          have ⟨hlo0, hhi0, _⟩ := hrayOf_spec q0 hq0
          rw [HahnSeries.coeff_single, ite_eq_right]
          intro heq
          have ⟨hdeq, _⟩ := ray_decomp_unique p hB₂0 (k₁ := K) (k₂ := K) hlo hhi hlo0 hhi0 heq
          exact hmem (hdeq ▸ hδ0)
      · intro k _ hkK
        simp only [inv_one, one_pow, one_mul]
        dsimp only [corr_rays]; rw [HahnSeries.coeff_sum]
        apply Finset.sum_eq_zero; intro δ0 hδ0
        obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
        have ⟨hlo0, hhi0, _⟩ := hrayOf_spec q0 hq0
        rw [HahnSeries.coeff_single, ite_eq_right]
        intro heq
        have ⟨_, hk_eq⟩ := ray_decomp_unique p hB₂0 (k₁ := k) (k₂ := K) hlo hhi hlo0 hhi0 heq
        exact hkK hk_eq
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self K)) hnot
    rw [hdig_ray0, add_zero, hrays_inv]
    by_cases hmem : δ ∈ rays
    · rw [ite_eq_left hmem]; dsimp only [aRay]; ring
    · rw [ite_eq_right hmem, add_zero]
      have hK0 : ∀ k : ℕ, 0 ≤ k → w.coeff (E₂ - δ / (p : ℚ) ^ k) = 0 := by
        intro k _
        by_contra hne
        have hltE : E₂ - δ / (p : ℚ) ^ k < E₂ := by
          have : 0 < δ / (p : ℚ) ^ k := div_pos hδ_pos (pow_pos hp_pos k); linarith
        have hqS : E₂ - δ / (p : ℚ) ^ k ∈ S :=
          Finset.mem_filter.mpr ⟨hw_R1.2.mem_toFinset.mpr (mem_supp.mpr hne), hltE⟩
        have ⟨hlo0, hhi0, heq0⟩ := hrayOf_spec _ hqS
        have ⟨hdeq, _⟩ := ray_decomp_unique p hB₂0 (k₁ := k) (k₂ := stepOf (E₂ - δ / (p : ℚ) ^ k)) hlo hhi hlo0 hhi0 heq0
        exact hmem (hdeq ▸ Finset.mem_image.mpr ⟨_, hqS, rfl⟩)
      rw [twistedRayInv_eq_sum_range p 1 hδ_pos hw_R1.2 0 hK0]; simp
  have hdig_van : E₂ < 1 → (z₁ * c₂).coeff E₂ = 0 := by
    intro hlt1
    have h1 := congrArg (fun f : HSeries p => f.coeff E₂) htrunc_eq
    rw [truncOne_coeff, ite_eq_left hlt1, HahnSeries.coeff_add, HahnSeries.coeff_add] at h1
    rw [h1]
    have hcr0 : corr_rays.coeff E₂ = 0 := by
      by_contra hne; exact (lt_irrefl E₂) (hcorr_rays_lt E₂ (mem_supp.mpr hne))
    have hcd : corr_dig.coeff E₂ = -w.coeff E₂ := by
      dsimp only [corr_dig]; rw [ite_eq_left hlt1, HahnSeries.coeff_single, ite_eq_left rfl]
    rw [hcr0, hcd]; ring
  obtain ⟨z₂, hz₂_R1, hz₂_sol⟩ :=
    (R1_single_crit_subcrit_iff p one_ne_zero hα₂_pos hα₂_le hα₂p hz₁c₂_R1).mpr
      ⟨fun δ hlo hhi => by rw [hB₂_eq] at hlo; rw [hE₂_eq] at hhi ⊢; exact hray_van δ hlo hhi,
       fun hlt1 _ => by rw [hE₂_eq] at hlt1 ⊢; exact hdig_van hlt1⟩
  exact ⟨z₁, z₂, hz₁_R1, hz₂_R1, hz₁_sol, hz₂_sol⟩

/-- **PART II — THEOREM 3C (Multi-Parameter Deep Canonical Finite-$\mathbb{F}_p$-Coset Collapse — ALL Primes $p$):**
Whenever $c_2 \in R_1$ lies in the deep regime above $\gamma_{\mathrm{crit}} = (p-1)B_1 + p B_2 - 1$
(strictly above $\gamma_{\mathrm{crit}}$, OR $\ge \gamma_{\mathrm{crit}}$ when $p B_2 = 1$),
ANY two Row-1 roots $z_1, z_1' \in R_1$ satisfy:
$$\exists (k : \mathbb{F}_p)\,(w \in R_1),\quad
\mathcal{A}_{t^{(p-1)B_2}}(w) \equiv z_1 c_2 - z_1' c_2 - k t^{B_1} c_2 \pmod t!$$
Hence continuous kernel variation collapses completely, and Row-2 solvability depends ONLY on
the finite $\mathbb{F}_p$-coset $k \cdot t^{B_1} c_2$! -/
theorem R1_heisenberg_multiparam_deep_canonical (p : ℕ) [Fact p.Prime]
    {B₁ B₂ : ℚ} (hB₁0 : 0 < B₁) (hB₁le : B₁ ≤ (1 : ℚ) / (p : ℚ)) (hB₁p : IsZInvP p B₁)
    (hB₂0 : 0 < B₂) (hB₂le : B₂ ≤ (1 : ℚ) / (p : ℚ)) (hB₂p : IsZInvP p B₂)
    {c₁ c₂ z₁ z₁' : HSeries p} (hc₂ : InR1 p c₂) (hz₁ : InR1 p z₁) (hz₁' : InR1 p z₁')
    (hdeep : (∀ q ∈ c₂.support, ((p : ℚ) - 1) * B₁ + (p : ℚ) * B₂ - 1 < q) ∨
             ((p : ℚ) * B₂ = 1 ∧ ∀ q ∈ c₂.support, ((p : ℚ) - 1) * B₁ ≤ q))
    (h1 : TruncEq (asOp p (tQ p (((p : ℚ) - 1) * B₁)) z₁) c₁)
    (h1' : TruncEq (asOp p (tQ p (((p : ℚ) - 1) * B₁)) z₁') c₁) :
    ∃ (k : ZMod p) (w : HSeries p), InR1 p w ∧
      TruncEq (asOp p (tQ p (((p : ℚ) - 1) * B₂)) w)
              (z₁ * c₂ - z₁' * c₂ - HahnSeries.single B₁ k * c₂) := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  set α₁ : ℚ := ((p : ℚ) - 1) * B₁
  set α₂ : ℚ := ((p : ℚ) - 1) * B₂
  set E₂ : ℚ := (p : ℚ) * B₂
  have hα₂_pos : 0 < α₂ := mul_pos hpm1_pos hB₂0
  have hα₂_le : α₂ ≤ 1 - (1 : ℚ) / (p : ℚ) := by
    dsimp only [α₂]
    have h1' : ((p : ℚ) - 1) * ((1 : ℚ) / (p : ℚ)) = 1 - (1 : ℚ) / (p : ℚ) := by
      field_simp [hp_pos.ne']
    have h2' := mul_le_mul_of_nonneg_left hB₂le hpm1_pos.le
    linarith
  have hα₂p : IsZInvP p α₂ := isZInvP_mul_p_sub_one hB₂p
  have hB₂_eq : α₂ / ((p : ℚ) - 1) = B₂ := mul_div_cancel_left₀ B₂ hpm1_pos.ne'
  have hE₂_eq : (p : ℚ) * (α₂ / ((p : ℚ) - 1)) = E₂ := by rw [hB₂_eq]
  let h : HSeries p := z₁ - z₁'
  have hh_R1 : InR1 p h := inR1_sub hz₁ hz₁'
  have hh_ker : TruncEq (asOp p (tQ p α₁) h) 0 := by
    intro q hq
    have hlin : asOp p (tQ p α₁) h = asOp p (tQ p α₁) z₁ - asOp p (tQ p α₁) z₁' := by
      unfold asOp; dsimp only [h]; rw [sub_pow_char, mul_sub]; ring
    rw [hlin, HahnSeries.coeff_sub, HahnSeries.coeff_zero, h1 q hq, h1' q hq, sub_self]
  obtain ⟨k, h', hh'_R1, htr, hh'_ge⟩ :=
    (R1_asOp_kernel_eq p hB₁0 hB₁le hB₁p hh_R1).mp hh_ker
  have hdiff_tr : TruncEq (z₁ * c₂ - z₁' * c₂ - HahnSeries.single B₁ k * c₂) (h' * c₂) := by
    have h1'' : z₁ * c₂ - z₁' * c₂ - HahnSeries.single B₁ k * c₂ =
        (h - HahnSeries.single B₁ k) * c₂ := by dsimp only [h]; ring
    rw [h1'']
    have htr_sub : TruncEq (h - HahnSeries.single B₁ k) h' := by
      intro q hq; rw [HahnSeries.coeff_sub, htr q hq, HahnSeries.coeff_add]; ring
    exact truncEq_mul_nonneg
      (fun q hq => ((inR1_sub hh_R1 (inR1_single hB₁0.le hB₁p k)).1 q hq).1)
      (fun q hq => (hh'_R1.1 q hq).1)
      (fun q hq => (hc₂.1 q hq).1) (fun q hq => (hc₂.1 q hq).1)
      htr_sub (truncEq_refl c₂)
  have hh'c₂_R1 : InR1 p (h' * c₂) := inR1_mul hh'_R1 hc₂
  rcases hdeep with hstrict | ⟨hE2_1, hcrit⟩
  · -- Strictly deep: `∀ q ∈ (h' * c₂).support, E₂ < q`, so `R1_single_crit_subcrit_iff` solves it!
    have hgt : ∀ q ∈ (h' * c₂).support, E₂ < q := by
      intro q hq
      rw [mem_supp, HahnSeries.coeff_mul] at hq
      obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      rw [Finset.mem_antidiagonal] at hx
      linarith [hh'_ge x.1 hx.1, hstrict x.2 hx.2.1, hx.2.2]
    obtain ⟨w, hw_R1, hw_sol⟩ :=
      (R1_single_crit_subcrit_iff p one_ne_zero hα₂_pos hα₂_le hα₂p hh'c₂_R1).mpr
        ⟨fun δ hlo _ => by
          rw [hB₂_eq] at hlo; rw [hE₂_eq]
          have hδ_pos : 0 < δ := lt_trans hB₂0 hlo
          have hK0 : ∀ j : ℕ, 0 ≤ j → (truncOne (h' * c₂)).coeff (E₂ - δ / (p : ℚ) ^ j) = 0 := by
            intro j _
            rw [truncOne_coeff]; split_ifs with hlt
            · by_contra hne
              have h1 := hgt _ (mem_supp.mpr hne)
              have h2 : 0 < δ / (p : ℚ) ^ j := div_pos hδ_pos (pow_pos hp_pos j)
              linarith
            · rfl
          rw [twistedRayInv_eq_sum_range p 1 hδ_pos (inR1_truncOne hh'c₂_R1).2 0 hK0]; simp,
         fun _ _ => by
          rw [hE₂_eq]; by_contra hne; exact (lt_irrefl E₂) (hgt E₂ (mem_supp.mpr hne))⟩
    exact ⟨k, w, hw_R1, truncEq_trans hw_sol (truncEq_symm hdiff_tr)⟩
  · -- Critical Row 2 (`E₂ = 1`) and `c₂ ≥ α₁`: `h' * c₂ ≡ 0 (mod t)`, so `w = 0` works!
    refine ⟨k, 0, inR1_zero p, ?_⟩
    have h0 : TruncEq (h' * c₂) 0 := by
      intro q hq
      rw [HahnSeries.coeff_zero]
      by_contra hne
      rw [HahnSeries.coeff_mul] at hne
      obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finset.mem_antidiagonal] at hx
      linarith [hh'_ge x.1 hx.1, hcrit x.2 hx.2.1, hx.2.2]
    have hw0 : asOp p (tQ p α₂) 0 = 0 := by
      unfold asOp; rw [zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, sub_zero]
    rw [hw0]
    exact truncEq_trans (truncEq_symm h0) (truncEq_symm hdiff_tr)

/-- **PART II — THEOREM 3D (All-Prime Subcritical-Row-1 Deep Boundary Obstruction in $R_1$ vs. $R_{\mathrm{Hahn}}$):**
For EVERY prime $p \ge 2$, taking $B_1 = 1/p^2$ (strictly subcritical Row 1, nontrivial discrete
kernel $\mathbb{F}_p \cdot t^{1/p^2}$), $B_2 = 1/p$ (critical Row 2), and EXACT critical-boundary
$\gamma = \gamma_{\mathrm{crit}} = (p - 1)/p^2$, $c_2 = t^{(p-1)/p^2}$, $z_{1,0} = t^{1/p^4}$,
$c_1 = \mathcal{A}_{t^{(p-1)/p^2}}(z_{1,0})$:
1. $c_1$ is solvable in Row 1 inside $R_1$;
2. **NO** $(z_1, z_2) \in R_1^2$ solves the 2-step system (even shifting $z_1$ by ANY
   $k \cdot t^{1/p^2}$ fails on the primitive ray $\delta_0 = 1 - (p-1)/p^2 - 1/p^4$!);
3. Yet the system **HAS** a joint solution $(z_1, z_2) \in R_{\mathrm{Hahn}}^2$! -/
theorem R1_heisenberg_multiparam_deep_obstruction (p : ℕ) [Fact p.Prime] :
    let B₁ : ℚ := 1 / (p : ℚ) ^ 2
    let B₂ : ℚ := 1 / (p : ℚ)
    let α₁ : ℚ := ((p : ℚ) - 1) * B₁
    let α₂ : ℚ := ((p : ℚ) - 1) * B₂
    let c₂ : HSeries p := tQ p α₁
    let z₁₀ : HSeries p := tQ p (1 / (p : ℚ) ^ 4)
    let c₁ : HSeries p := asOp p (tQ p α₁) z₁₀
    (∃ z₁ : HSeries p, InR1 p z₁ ∧ TruncEq (asOp p (tQ p α₁) z₁) c₁) ∧
    (¬ ∃ z₁ z₂ : HSeries p, InR1 p z₁ ∧ InR1 p z₂ ∧
      TruncEq (asOp p (tQ p α₁) z₁) c₁ ∧ TruncEq (asOp p (tQ p α₂) z₂) (z₁ * c₂)) ∧
    (∃ z₁ z₂ : HSeries p, InRHahn p z₁ ∧ InRHahn p z₂ ∧
      TruncEq (asOp p (tQ p α₁) z₁) c₁ ∧ TruncEq (asOp p (tQ p α₂) z₂) (z₁ * c₂)) := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  intro B₁ B₂ α₁ α₂ c₂ z₁₀ c₁
  have hB₁0 : 0 < B₁ := div_pos one_pos (pow_pos hp_pos 2)
  have hB₂0 : 0 < B₂ := div_pos one_pos hp_pos
  have hB₁le : B₁ ≤ (1 : ℚ) / (p : ℚ) := by
    dsimp only [B₁]; rw [div_le_div_iff₀ (pow_pos hp_pos 2) hp_pos]; nlinarith
  have hB₁p : IsZInvP p B₁ := ⟨1, 2, by simp [B₁]⟩
  have hB₂p : IsZInvP p B₂ := ⟨1, 1, by simp [B₂]⟩
  have hα₁_pos : 0 < α₁ := mul_pos hpm1_pos hB₁0
  have hα₂_pos : 0 < α₂ := mul_pos hpm1_pos hB₂0
  have hα₂_eq : α₂ = 1 - (1 : ℚ) / (p : ℚ) := by
    dsimp only [α₂, B₂]; field_simp [hp_pos.ne']
  have hα₁p : IsZInvP p α₁ := isZInvP_mul_p_sub_one hB₁p
  have hα₂p : IsZInvP p α₂ := isZInvP_mul_p_sub_one hB₂p
  have h1p4_pos : (0 : ℚ) < 1 / (p : ℚ) ^ 4 := div_pos one_pos (pow_pos hp_pos 4)
  have h1p4_p : IsZInvP p (1 / (p : ℚ) ^ 4) := ⟨1, 4, by simp⟩
  have hz₁₀_R1 : InR1 p z₁₀ := inR1_single h1p4_pos.le h1p4_p 1
  have hc₂_R1 : InR1 p c₂ := inR1_single hα₁_pos.le hα₁p 1
  refine ⟨⟨z₁₀, hz₁₀_R1, truncEq_refl c₁⟩, ?_, ?_⟩
  · rintro ⟨z₁, z₂, hz₁_R1, hz₂_R1, hrow1, hrow2⟩
    have hdeep : (p : ℚ) * B₂ = 1 ∧ ∀ q ∈ c₂.support, ((p : ℚ) - 1) * B₁ ≤ q := by
      refine ⟨mul_one_div_cancel hp_pos.ne', fun q hq => ?_⟩
      dsimp only [c₂] at hq
      rw [mem_supp, HahnSeries.coeff_single] at hq
      split_ifs at hq with heq
      · linarith
      · exact (hq rfl).elim
    obtain ⟨k, w, hw_R1, hw_sol⟩ :=
      R1_heisenberg_multiparam_deep_canonical p hB₁0 hB₁le hB₁p hB₂0 le_rfl hB₂p
        hc₂_R1 hz₁_R1 hz₁₀_R1 (Or.inr hdeep) hrow1 (truncEq_refl c₁)
    -- Hence `asOp (tQ α₂) (z₂ - w) ≡ z₁₀ * c₂ + single B₁ k * c₂ (mod t)`!
    let tgt : HSeries p := z₁₀ * c₂ + HahnSeries.single B₁ k * c₂
    have htgt_R1 : InR1 p tgt :=
      inR1_add (inR1_mul hz₁₀_R1 hc₂_R1) (inR1_mul (inR1_single hB₁0.le hB₁p k) hc₂_R1)
    have hsol_tgt : TruncEq (asOp p (tQ p α₂) (z₂ - w)) tgt := by
      intro q hq
      have hlin : asOp p (tQ p α₂) (z₂ - w) = asOp p (tQ p α₂) z₂ - asOp p (tQ p α₂) w := by
        unfold asOp; rw [sub_pow_char, mul_sub]; ring
      rw [hlin, HahnSeries.coeff_sub, hrow2 q hq, hw_sol q hq, HahnSeries.coeff_sub,
        HahnSeries.coeff_sub]
      dsimp only [tgt]; rw [HahnSeries.coeff_add]; ring
    have hcond := (R1_single_crit_subcrit_iff p one_ne_zero hα₂_pos (le_of_eq hα₂_eq) hα₂p htgt_R1).mp
      ⟨z₂ - w, inR1_sub hz₂_R1 hw_R1, hsol_tgt⟩
    -- Compute `tgt = single q₁ 1 + single (1/p) k` where `q₁ = α₁ + 1/p^4`!
    let q₁ : ℚ := α₁ + 1 / (p : ℚ) ^ 4
    have htgt_eq : tgt = HahnSeries.single q₁ 1 + HahnSeries.single (1 / (p : ℚ)) k := by
      dsimp only [tgt, z₁₀, c₂, q₁]
      rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, mul_one]
      have h1 : 1 / (p : ℚ) ^ 4 + α₁ = α₁ + 1 / (p : ℚ) ^ 4 := add_comm _ _
      have h2 : B₁ + α₁ = 1 / (p : ℚ) := by
        dsimp only [α₁, B₁]; field_simp [hp_pos.ne']; ring
      rw [h1, h2]
    let δ₀ : ℚ := 1 - q₁
    have hq₁_lt : q₁ < 1 / (p : ℚ) := by
      dsimp only [q₁, α₁, B₁]
      have h1 : ((p : ℚ) - 1) * (1 / (p : ℚ) ^ 2) + 1 / (p : ℚ) ^ 4 =
          1 / (p : ℚ) - (1 / (p : ℚ) ^ 2 - 1 / (p : ℚ) ^ 4) := by
        field_simp [hp_pos.ne']; ring
      have h2 : (1 : ℚ) / (p : ℚ) ^ 4 < 1 / (p : ℚ) ^ 2 := by
        rw [div_lt_div_iff₀ (pow_pos hp_pos 4) (pow_pos hp_pos 2)]
        have hp2_ge4 : (4 : ℚ) ≤ (p : ℚ) ^ 2 := by nlinarith
        have h4 : (p : ℚ) ^ 4 = (p : ℚ) ^ 2 * (p : ℚ) ^ 2 := by ring
        nlinarith
      linarith
    have hq₁_pos : 0 < q₁ := add_pos hα₁_pos h1p4_pos
    have hδ₀_lo : 1 / (p : ℚ) < δ₀ := by
      dsimp only [δ₀]
      have h2p : (2 : ℚ) / (p : ℚ) ≤ 1 := by rw [div_le_one hp_pos]; exact hp2
      have h2eq : (2 : ℚ) / (p : ℚ) = 1 / (p : ℚ) + 1 / (p : ℚ) := by ring
      linarith
    have hδ₀_hi : δ₀ ≤ 1 := by dsimp only [δ₀]; linarith
    have hδ₀_lt1 : δ₀ < 1 := by dsimp only [δ₀]; linarith
    have hB₂_eq : α₂ / ((p : ℚ) - 1) = 1 / (p : ℚ) := by
      dsimp only [α₂, B₂]; exact mul_div_cancel_left₀ _ hpm1_pos.ne'
    have hE₂_eq : (p : ℚ) * (α₂ / ((p : ℚ) - 1)) = 1 := by
      rw [hB₂_eq, mul_one_div_cancel hp_pos.ne']
    have hray := hcond.1 δ₀ (by rw [hB₂_eq]; exact hδ₀_lo) (by rw [hE₂_eq]; exact hδ₀_hi)
    rw [hE₂_eq] at hray
    -- Check `∀ j ≥ 1, (truncOne tgt).coeff (1 - δ₀ / p^j) = 0`!
    have hK1 : ∀ j : ℕ, 1 ≤ j → (truncOne tgt).coeff (1 - δ₀ / (p : ℚ) ^ j) = 0 := by
      intro j hj
      rw [truncOne_coeff]; split_ifs with hlt
      · rw [htgt_eq, HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
        have hne1 : 1 - δ₀ / (p : ℚ) ^ j ≠ q₁ := by
          have hpj : (1 : ℚ) < (p : ℚ) ^ j := one_lt_pow₀ (by linarith) (by omega)
          have hdiv_lt : δ₀ / (p : ℚ) ^ j < δ₀ := by
            rw [div_lt_iff₀ (pow_pos hp_pos j)]; nlinarith [lt_trans hB₂0 hδ₀_lo]
          dsimp only [δ₀] at hdiv_lt ⊢; linarith
        have hne2 : 1 - δ₀ / (p : ℚ) ^ j ≠ 1 / (p : ℚ) := by
          intro heq
          have hdiv : δ₀ / (p : ℚ) ^ j = 1 - 1 / (p : ℚ) := by linarith
          have hmul : δ₀ = (p : ℚ) ^ j * (1 - 1 / (p : ℚ)) := by
            have := (div_eq_iff (pow_pos hp_pos j).ne').mp hdiv; linarith
          have hpj_ge : (p : ℚ) ≤ (p : ℚ) ^ j := by
            obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            rw [pow_succ']
            have h1' : (1 : ℚ) ≤ (p : ℚ) ^ j' := one_le_pow₀ (by linarith)
            nlinarith
          have hprod : (1 : ℚ) ≤ (p : ℚ) ^ j * (1 - 1 / (p : ℚ)) := by
            have h1' : (p : ℚ) * (1 - 1 / (p : ℚ)) = (p : ℚ) - 1 := by field_simp [hp_pos.ne']
            have h2' : (0 : ℚ) < 1 - 1 / (p : ℚ) := by
              have : 1 / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
              linarith
            have h3' := mul_le_mul_of_nonneg_right hpj_ge h2'.le
            linarith
          linarith
        rw [ite_eq_right hne1, ite_eq_right hne2, add_zero]
      · rfl
    rw [twistedRayInv_eq_sum_range p 1 (lt_trans hB₂0 hδ₀_lo) (inR1_truncOne htgt_R1).2 1 hK1,
      Finset.sum_range_one] at hray
    simp only [inv_one, one_mul, pow_zero, div_one] at hray
    have h1mδ : 1 - δ₀ = q₁ := by dsimp only [δ₀]; ring
    rw [h1mδ, truncOne_coeff, ite_eq_left (lt_trans hq₁_lt (by rw [div_lt_one hp_pos]; linarith)),
      htgt_eq, HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single,
      ite_eq_left rfl, ite_eq_right hq₁_lt.ne, add_zero] at hray
    exact one_ne_zero hray
  · have hprod_R1 : InR1 p (z₁₀ * c₂) := inR1_mul hz₁₀_R1 hc₂_R1
    obtain ⟨z₂, hz₂_RH, hz₂_sol⟩ :=
      RHahn_single_as_solvable_of_digit p one_ne_zero hα₂_pos (le_of_eq hα₂_eq) hα₂p hprod_R1
        (fun hlt _ => by
          have hE1 : (p : ℚ) * (α₂ / ((p : ℚ) - 1)) = 1 := by
            dsimp only [α₂, B₂]; field_simp [hp_pos.ne', hpm1_pos.ne']
          linarith)
    exact ⟨z₁₀, z₂, hz₁₀_R1.1, hz₂_RH, truncEq_refl c₁, hz₂_sol⟩

end R1MultiParamHeisenberg

/-! ## Section 4: Model-Theoretic Wildness in $R_1$ — All-Prime IP Shattering & Non-Abelian $\mathrm{TP}_2$ -/

section R1HeisenbergIPandTP2

/-- **PART II — THEOREM 4A (All-Prime Independence Property (IP) Shattering in $R_1$):**
For EVERY prime $p$ and EVERY $N : \mathbb{N}$, there exist explicit Row-1 targets
$c_1 : \mathrm{Fin}\,N \to R_1$ such that for EVERY subset $S : \mathrm{Fin}\,N \to \mathrm{Bool}$,
there exists ONE deep $c_2 \in R_1$ ($\mathrm{supp}(c_2) \subseteq [1 - 1/p, \infty)$) satisfying
$$\forall i : \mathrm{Fin}\,N,\quad
\Bigl(\exists z_1\, z_2 \in R_1,\; \mathcal{A}_{t^{1 - 1/p}}(z_1) \equiv c_1(i) \land
\mathcal{A}_{t^{1 - 1/p}}(z_2) \equiv z_1 c_2 \pmod t\Bigr) \iff S(i) = \mathrm{true}!$$
Hence the pure binary Heisenberg relation $E(c_1, c_2)$ has the **Independence Property (IP)**
inside $\mathrm{Th}(R_1)$ (so $\mathrm{Th}(R_1)$ is **NOT NIP**)! -/
theorem R1_heisenberg_IP_shattering (p : ℕ) [Fact p.Prime] (N : ℕ) :
    let β : HSeries p := tQ p (1 - (1 : ℚ) / (p : ℚ))
    ∃ c₁ : Fin N → HSeries p, (∀ i : Fin N, InR1 p (c₁ i)) ∧
      ∀ S : Fin N → Bool, ∃ c₂ : HSeries p, InR1 p c₂ ∧
        (∀ q ∈ c₂.support, 1 - (1 : ℚ) / (p : ℚ) ≤ q) ∧
        ∀ i : Fin N,
          (∃ z₁ z₂ : HSeries p, InR1 p z₁ ∧ InR1 p z₂ ∧
            TruncEq (asOp p β z₁) (c₁ i) ∧ TruncEq (asOp p β z₂) (z₁ * c₂)) ↔ S i = true := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  intro β
  set α : ℚ := 1 - (1 : ℚ) / (p : ℚ)
  have hα_pos : 0 < α := by
    have : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
    linarith
  have hαp : IsZInvP p α := isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩
  have hB_eq : α / ((p : ℚ) - 1) = (1 : ℚ) / (p : ℚ) := by
    dsimp only [α]; field_simp [hp_pos.ne', hpm1_pos.ne']
  have hE_eq : (p : ℚ) * (α / ((p : ℚ) - 1)) = 1 := by
    rw [hB_eq, mul_one_div_cancel hp_pos.ne']
  have hB_pos : (0 : ℚ) < (1 : ℚ) / (p : ℚ) := div_pos one_pos hp_pos
  -- Strictly decreasing sequence `a(k) = 1 / p^(k + 2)` (`< 1 / p`)!
  let a : ℕ → ℚ := fun k => 1 / (p : ℚ) ^ (k + 2)
  have ha_pos (k : ℕ) : 0 < a k := div_pos one_pos (pow_pos hp_pos (k + 2))
  have ha_zp (k : ℕ) : IsZInvP p (a k) := ⟨1, k + 2, by simp [a]⟩
  let z₁₀ : Fin N → HSeries p := fun i => tQ p (a i.val)
  let c₁ : Fin N → HSeries p := fun i => asOp p β (z₁₀ i)
  have hz₁₀_R1 (i : Fin N) : InR1 p (z₁₀ i) := inR1_single (ha_pos i.val).le (ha_zp i.val) 1
  have hc₁_R1 (i : Fin N) : InR1 p (c₁ i) :=
    inR1_sub (inR1_pow (hz₁₀_R1 i) p) (inR1_mul (inR1_single hα_pos.le hαp 1) (hz₁₀_R1 i))
  refine ⟨c₁, hc₁_R1, fun S => ?_⟩
  -- Helper: single-step inductive builder over `m ≤ N`!
  have hind : ∀ m : ℕ, m ≤ N →
      ∃ c₂ : HSeries p, InR1 p c₂ ∧ (∀ q ∈ c₂.support, α ≤ q) ∧
        ∀ i : Fin N, i.val < m →
          ((∃ z₂ : HSeries p, InR1 p z₂ ∧ TruncEq (asOp p β z₂) (z₁₀ i * c₂)) ↔ S i = true) := by
    intro m; induction m with
    | zero =>
      intro _
      exact ⟨0, inR1_zero p, fun q hq => by rw [mem_supp, HahnSeries.coeff_zero] at hq; exact (hq rfl).elim,
        fun i hi => by omega⟩
    | succ m ih =>
      intro hmN
      obtain ⟨c₂_prev, hc₂p_R1, hc₂p_deep, ih_spec⟩ := ih (by omega)
      let j : Fin N := ⟨m, hmN⟩
      let w : HSeries p := truncOne (z₁₀ j * c₂_prev)
      have hw_R1 : InR1 p w := inR1_truncOne (inR1_mul (hz₁₀_R1 j) hc₂p_R1)
      let K : ℕ := m + 3
      -- Key strict-gap inequality: `1 / p^(m + 3) + 1 / p^(m + 2) < 1 / p^(m + 1)`!
      have hgap_pow : (1 : ℚ) / (p : ℚ) ^ K + a m < 1 / (p : ℚ) ^ (m + 1) := by
        dsimp only [K, a]
        have hpm_pos : (0 : ℚ) < (p : ℚ) ^ (m + 1) := pow_pos hp_pos (m + 1)
        have h1 : (p : ℚ) ^ (m + 2) = (p : ℚ) ^ (m + 1) * (p : ℚ) := pow_succ _ _
        have h2 : (p : ℚ) ^ (m + 3) = (p : ℚ) ^ (m + 1) * (p : ℚ) ^ 2 := by
          rw [show m + 3 = (m + 1) + 2 by omega, pow_add]
        rw [h1, h2]
        have hrew : 1 / ((p : ℚ) ^ (m + 1) * (p : ℚ) ^ 2) + 1 / ((p : ℚ) ^ (m + 1) * (p : ℚ)) =
            (1 + (p : ℚ)) / ((p : ℚ) ^ (m + 1) * (p : ℚ) ^ 2) := by
          field_simp [hpm_pos.ne', hp_pos.ne']
        have hrew2 : 1 / (p : ℚ) ^ (m + 1) = (p : ℚ) ^ 2 / ((p : ℚ) ^ (m + 1) * (p : ℚ) ^ 2) := by
          field_simp [hpm_pos.ne', hp_pos.ne']
        rw [hrew, hrew2, div_lt_div_iff_of_pos_right (mul_pos hpm_pos (pow_pos hp_pos 2))]
        nlinarith
      have hbar_ge : α ≤ 1 - 1 / (p : ℚ) ^ (m + 1) := by
        dsimp only [α]
        have h1 : (p : ℚ) ≤ (p : ℚ) ^ (m + 1) := by
          rw [pow_succ']
          have : (1 : ℚ) ≤ (p : ℚ) ^ m := one_le_pow₀ (by linarith)
          nlinarith
        have h2 : (1 : ℚ) / (p : ℚ) ^ (m + 1) ≤ 1 / (p : ℚ) :=
          one_div_le_one_div_of_le hp_pos h1
        linarith
      -- Construct `corr` supported strictly above `1 - 1 / p^(m + 1)`!
      have hex_corr : ∃ corr : HSeries p, InR1 p corr ∧
          (∀ q ∈ corr.support, 1 - 1 / (p : ℚ) ^ (m + 1) ≤ q) ∧
          ((∃ z₂ : HSeries p, InR1 p z₂ ∧ TruncEq (asOp p β z₂) (z₁₀ j * (c₂_prev + corr))) ↔ S j = true) := by
        cases hSj : S j with
        | true =>
          classical
          let S_w := hw_R1.2.toFinset
          have hray_of (q : ℚ) (hq : q ∈ S_w) :
              ∃ δ0 : ℚ, (1 : ℚ) / (p : ℚ) < δ0 ∧ δ0 ≤ 1 ∧ ∃ k : ℕ, q = 1 - δ0 / (p : ℚ) ^ k := by
            have hmem := hw_R1.2.mem_toFinset.mp hq
            have h0 := (hw_R1.1 q hmem).1
            have hlt1 : q < 1 := by
              rw [mem_supp] at hmem; dsimp only [w] at hmem; rw [truncOne_coeff] at hmem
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
          let aRay (δ0 : ℚ) : ZMod p := -twistedRayInv p 1 1 δ0 w
          let corr : HSeries p := ∑ δ0 ∈ rays, HahnSeries.single (1 - δ0 / (p : ℚ) ^ K - a m) (aRay δ0)
          have hcorr_ge : ∀ q ∈ corr.support, 1 - 1 / (p : ℚ) ^ (m + 1) ≤ q := by
            intro q hq; dsimp only [corr] at hq
            rw [mem_supp, HahnSeries.coeff_sum] at hq
            obtain ⟨δ0, hδ0, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
            obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
            have ⟨_, hhi, _⟩ := hrayOf_spec q0 hq0
            rw [HahnSeries.coeff_single] at hne
            split_ifs at hne with heq
            · have hdiv : rayOf q0 / (p : ℚ) ^ K ≤ 1 / (p : ℚ) ^ K :=
                div_le_div_of_nonneg_right hhi (pow_nonneg hp_pos.le K)
              linarith
            · exact (hne rfl).elim
          have hcorr_R1 : InR1 p corr := by
            apply inR1_sum; intro δ0 hδ0
            obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
            have ⟨_, hhi, heq⟩ := hrayOf_spec q0 hq0
            have hq0_zp : IsZInvP p q0 := (hw_R1.1 q0 (hw_R1.2.mem_toFinset.mp hq0)).2
            have hδ0_zp : IsZInvP p (rayOf q0) := by
              have h1 : rayOf q0 = (1 - q0) * (p : ℚ) ^ (stepOf q0) :=
                (div_eq_iff (pow_pos hp_pos _).ne').mp (by linarith)
              rw [h1]; exact isZInvP_mul (isZInvP_sub (isZInvP_one p) hq0_zp) ⟨(p : ℤ) ^ (stepOf q0), 0, by simp⟩
            have hdiv : rayOf q0 / (p : ℚ) ^ K ≤ 1 / (p : ℚ) ^ K :=
              div_le_div_of_nonneg_right hhi (pow_nonneg hp_pos.le K)
            exact inR1_single (by linarith)
              (isZInvP_sub (isZInvP_sub (isZInvP_one p) (isZInvP_div_pow_p hδ0_zp K)) (ha_zp m)) _
          refine ⟨corr, hcorr_R1, hcorr_ge, ⟨fun _ => rfl, fun _ => ?_⟩⟩
          let prodCorr : HSeries p := ∑ δ0 ∈ rays, HahnSeries.single (1 - δ0 / (p : ℚ) ^ K) (aRay δ0)
          have hmul_eq : z₁₀ j * corr = prodCorr := by
            dsimp only [z₁₀, j, corr, prodCorr]; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro δ0 _
            rw [HahnSeries.single_mul_single, one_mul]
            exact congrArg (fun q => HahnSeries.single q (aRay δ0)) (by ring)
          have hprod_lt1 : ∀ q ∈ prodCorr.support, q < 1 := by
            intro q hq; dsimp only [prodCorr] at hq
            rw [mem_supp, HahnSeries.coeff_sum] at hq
            obtain ⟨δ0, hδ0, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
            obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
            have ⟨hlo, _, _⟩ := hrayOf_spec q0 hq0
            rw [HahnSeries.coeff_single] at hne
            split_ifs at hne with heq
            · have : 0 < rayOf q0 / (p : ℚ) ^ K := div_pos (lt_trans hB_pos hlo) (pow_pos hp_pos K)
              linarith
            · exact (hne rfl).elim
          have htrunc_eq : truncOne (z₁₀ j * (c₂_prev + corr)) = w + prodCorr := by
            ext q
            rw [truncOne_coeff, mul_add, hmul_eq, HahnSeries.coeff_add, HahnSeries.coeff_add]
            split_ifs with hlt
            · dsimp only [w]; rw [truncOne_coeff, ite_eq_left hlt]
            · have hw0 : w.coeff q = 0 := by dsimp only [w]; rw [truncOne_coeff, ite_eq_right hlt]
              have hp0 : prodCorr.coeff q = 0 := by by_contra hne; linarith [hprod_lt1 q (mem_supp.mpr hne)]
              rw [hw0, hp0, add_zero]
          have hprod_fin : prodCorr.support.Finite := by
            rw [← hmul_eq]; exact (inR1_mul (hz₁₀_R1 j) hcorr_R1).2
          have htgt_R1 : InR1 p (z₁₀ j * (c₂_prev + corr)) := inR1_mul (hz₁₀_R1 j) (inR1_add hc₂p_R1 hcorr_R1)
          apply (R1_single_crit_subcrit_iff p one_ne_zero hα_pos le_rfl hαp htgt_R1).mpr
          refine ⟨fun δ hlo hhi => ?_, fun hlt _ => by rw [hE_eq] at hlt; exact absurd hlt (lt_irrefl 1)⟩
          rw [hB_eq] at hlo; rw [hE_eq] at hhi ⊢
          have hδ_pos : 0 < δ := lt_trans hB_pos hlo
          rw [htrunc_eq, twistedRayInv_add p 1 hδ_pos hw_R1.2 hprod_fin]
          have hprod_inv : twistedRayInv p 1 1 δ prodCorr = if δ ∈ rays then aRay δ else 0 := by
            have hK_p : ∀ k : ℕ, K + 1 ≤ k → prodCorr.coeff (1 - δ / (p : ℚ) ^ k) = 0 := by
              intro k hk; dsimp only [prodCorr]; rw [HahnSeries.coeff_sum]
              apply Finset.sum_eq_zero; intro δ0 hδ0
              obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
              have ⟨hlo0, hhi0, _⟩ := hrayOf_spec q0 hq0
              rw [HahnSeries.coeff_single, ite_eq_right]
              intro heq
              have ⟨_, hk_eq⟩ := ray_decomp_unique p hB_pos (k₁ := k) (k₂ := K)
                hlo (by rwa [mul_one_div_cancel hp_pos.ne'])
                hlo0 (by rwa [mul_one_div_cancel hp_pos.ne'])
                (by rw [mul_one_div_cancel hp_pos.ne']; exact heq)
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
                  intro heq
                  have ⟨hdeq, _⟩ := ray_decomp_unique p hB_pos (k₁ := K) (k₂ := K)
                    hlo (by rwa [mul_one_div_cancel hp_pos.ne'])
                    hlo0 (by rwa [mul_one_div_cancel hp_pos.ne'])
                    (by rw [mul_one_div_cancel hp_pos.ne']; exact heq)
                  exact hne hdeq.symm
                · intro hnot; exact absurd hmem hnot
              · rw [ite_eq_right hmem]
                apply Finset.sum_eq_zero; intro δ0 hδ0
                obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
                have ⟨hlo0, hhi0, _⟩ := hrayOf_spec q0 hq0
                rw [HahnSeries.coeff_single, ite_eq_right]
                intro heq
                have ⟨hdeq, _⟩ := ray_decomp_unique p hB_pos (k₁ := K) (k₂ := K)
                  hlo (by rwa [mul_one_div_cancel hp_pos.ne'])
                  hlo0 (by rwa [mul_one_div_cancel hp_pos.ne'])
                  (by rw [mul_one_div_cancel hp_pos.ne']; exact heq)
                exact hmem (hdeq ▸ hδ0)
            · intro k _ hkK
              simp only [inv_one, one_pow, one_mul]
              dsimp only [prodCorr]; rw [HahnSeries.coeff_sum]
              apply Finset.sum_eq_zero; intro δ0 hδ0
              obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
              have ⟨hlo0, hhi0, _⟩ := hrayOf_spec q0 hq0
              rw [HahnSeries.coeff_single, ite_eq_right]
              intro heq
              have ⟨_, hk_eq⟩ := ray_decomp_unique p hB_pos (k₁ := k) (k₂ := K)
                hlo (by rwa [mul_one_div_cancel hp_pos.ne'])
                hlo0 (by rwa [mul_one_div_cancel hp_pos.ne'])
                (by rw [mul_one_div_cancel hp_pos.ne']; exact heq)
              exact hkK hk_eq
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self K)) hnot
          rw [hprod_inv]
          by_cases hmem : δ ∈ rays
          · rw [ite_eq_left hmem]; dsimp only [aRay]; ring
          · rw [ite_eq_right hmem, add_zero]
            have hK0 : ∀ k : ℕ, 0 ≤ k → w.coeff (1 - δ / (p : ℚ) ^ k) = 0 := by
              intro k _; by_contra hne
              have hqS : 1 - δ / (p : ℚ) ^ k ∈ S_w := hw_R1.2.mem_toFinset.mpr (mem_supp.mpr hne)
              have ⟨hlo0, hhi0, heq0⟩ := hrayOf_spec _ hqS
              have ⟨hdeq, _⟩ := ray_decomp_unique p hB_pos (k₁ := k) (k₂ := stepOf (1 - δ / (p : ℚ) ^ k))
                hlo (by rwa [mul_one_div_cancel hp_pos.ne'])
                hlo0 (by rwa [mul_one_div_cancel hp_pos.ne'])
                (by rw [mul_one_div_cancel hp_pos.ne']; exact heq0)
              exact hmem (hdeq ▸ Finset.mem_image.mpr ⟨_, hqS, rfl⟩)
            rw [twistedRayInv_eq_sum_range p 1 hδ_pos hw_R1.2 0 hK0]; simp
        | false =>
          -- Force ray `δ₀ = 1` invariant to equal `1 ≠ 0`!
          let cur : ZMod p := twistedRayInv p 1 1 1 w
          let corr : HSeries p := HahnSeries.single (1 - 1 / (p : ℚ) ^ K - a m) (1 - cur)
          have hcorr_ge : ∀ q ∈ corr.support, 1 - 1 / (p : ℚ) ^ (m + 1) ≤ q := by
            intro q hq; dsimp only [corr] at hq
            rw [mem_supp, HahnSeries.coeff_single] at hq
            split_ifs at hq with heq
            · linarith
            · exact (hq rfl).elim
          have hcorr_R1 : InR1 p corr :=
            inR1_single (by linarith)
              (isZInvP_sub (isZInvP_sub (isZInvP_one p) ⟨1, K, by simp⟩) (ha_zp m)) _
          refine ⟨corr, hcorr_R1, hcorr_ge, ⟨fun hsol => ?_, fun h => by cases h⟩⟩
          exfalso
          have htgt_R1 : InR1 p (z₁₀ j * (c₂_prev + corr)) := inR1_mul (hz₁₀_R1 j) (inR1_add hc₂p_R1 hcorr_R1)
          have hcond := (R1_single_crit_subcrit_iff p one_ne_zero hα_pos le_rfl hαp htgt_R1).mp hsol
          have hray := hcond.1 1 (by rw [hB_eq]; rw [div_lt_one hp_pos]; linarith) (by rw [hE_eq])
          rw [hE_eq] at hray
          have hmul_eq : z₁₀ j * corr = HahnSeries.single (1 - 1 / (p : ℚ) ^ K) (1 - cur) := by
            dsimp only [z₁₀, j, corr]; rw [HahnSeries.single_mul_single, one_mul]
            exact congrArg (fun q => HahnSeries.single q (1 - cur)) (by ring)
          have htrunc_eq : truncOne (z₁₀ j * (c₂_prev + corr)) =
              w + HahnSeries.single (1 - 1 / (p : ℚ) ^ K) (1 - cur) := by
            ext q
            rw [truncOne_coeff, mul_add, hmul_eq, HahnSeries.coeff_add, HahnSeries.coeff_add]
            split_ifs with hlt
            · dsimp only [w]; rw [truncOne_coeff, ite_eq_left hlt]
            · have hw0 : w.coeff q = 0 := by dsimp only [w]; rw [truncOne_coeff, ite_eq_right hlt]
              have hltK : 1 - 1 / (p : ℚ) ^ K < 1 := by
                have : (0 : ℚ) < 1 / (p : ℚ) ^ K := div_pos one_pos (pow_pos hp_pos K); linarith
              rw [hw0, HahnSeries.coeff_single, ite_eq_right (by linarith), add_zero]
          rw [htrunc_eq, twistedRayInv_add p 1 one_pos hw_R1.2 (support_finite_single _ _)] at hray
          have hs_inv : twistedRayInv p 1 1 1 (HahnSeries.single (1 - 1 / (p : ℚ) ^ K) (1 - cur)) = 1 - cur := by
            have hK1 : ∀ k : ℕ, K + 1 ≤ k →
                (HahnSeries.single (1 - 1 / (p : ℚ) ^ K) (1 - cur) : HSeries p).coeff (1 - 1 / (p : ℚ) ^ k) = 0 := by
              intro k hk
              rw [HahnSeries.coeff_single, ite_eq_right]
              intro heq; have := ray_step_unique p one_pos heq; omega
            rw [twistedRayInv_eq_sum_range p 1 one_pos (support_finite_single _ _) (K + 1) hK1,
              Finset.sum_eq_single K]
            · simp
            · intro k _ hkK
              simp only [inv_one, one_pow, one_mul]
              rw [HahnSeries.coeff_single, ite_eq_right]
              intro heq; exact hkK (ray_step_unique p one_pos heq)
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self K)) hnot
          rw [hs_inv] at hray
          have h10 : (1 : ZMod p) = 0 := by
            dsimp only [cur] at hray; linear_combination hray
          exact one_ne_zero h10
      obtain ⟨corr, hcorr_R1, hcorr_ge, hcorr_j⟩ := hex_corr
      refine ⟨c₂_prev + corr, inR1_add hc₂p_R1 hcorr_R1, ?_, fun i hi => ?_⟩
      · intro q hq
        rw [mem_supp, HahnSeries.coeff_add] at hq
        by_cases h1 : c₂_prev.coeff q ≠ 0
        · exact hc₂p_deep q (mem_supp.mpr h1)
        · push Not at h1; rw [h1, zero_add] at hq
          exact le_trans hbar_ge (hcorr_ge q (mem_supp.mpr hq))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · -- `i.val < m`: `z₁₀ i * corr ≡ 0 (mod t)` because `a i ≥ 1 / p^(m + 1)`!
          have hkill : TruncEq (z₁₀ i * corr) 0 := by
            intro q hq
            rw [HahnSeries.coeff_zero]
            by_contra hne
            rw [HahnSeries.coeff_mul] at hne
            obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            rw [Finset.mem_antidiagonal] at hx
            have hx1 : x.1 = a i.val := by
              have hmem := hx.1; dsimp only [z₁₀] at hmem
              rw [mem_supp, HahnSeries.coeff_single] at hmem
              split_ifs at hmem with heq'
              · exact heq'
              · exact (hmem rfl).elim
            have hai_ge : (1 : ℚ) / (p : ℚ) ^ (m + 1) ≤ a i.val := by
              dsimp only [a]
              have hle : i.val + 2 ≤ m + 1 := by omega
              have hpow : (p : ℚ) ^ (i.val + 2) ≤ (p : ℚ) ^ (m + 1) :=
                pow_le_pow_right₀ (by linarith) hle
              exact one_div_le_one_div_of_le (pow_pos hp_pos _) hpow
            linarith [hcorr_ge x.2 hx.2.1, hx.2.2]
          have htr_i : TruncEq (z₁₀ i * (c₂_prev + corr)) (z₁₀ i * c₂_prev) := by
            intro q hq
            rw [mul_add, HahnSeries.coeff_add, hkill q hq, HahnSeries.coeff_zero, add_zero]
          rw [← ih_spec i hlt]
          constructor <;> rintro ⟨z₂, hz₂_R1, hz₂_sol⟩
          · exact ⟨z₂, hz₂_R1, truncEq_trans hz₂_sol htr_i⟩
          · exact ⟨z₂, hz₂_R1, truncEq_trans hz₂_sol (truncEq_symm htr_i)⟩
        · have hij : i = j := Fin.ext heq
          subst hij; exact hcorr_j
  obtain ⟨c₂, hc₂_R1, hc₂_deep, hspec⟩ := hind N le_rfl
  refine ⟨c₂, hc₂_R1, hc₂_deep, fun i => ?_⟩
  rw [← hspec i i.isLt]
  constructor
  · rintro ⟨z₁, z₂, hz₁_R1, hz₂_R1, hrow1, hrow2⟩
    have hcan := nested_heisenberg_deep_canonical p hc₂_R1 hz₁_R1 (hz₁₀_R1 i) hc₂_deep
      hrow1 (truncEq_refl (c₁ i))
    exact ⟨z₂, hz₂_R1, truncEq_trans hrow2 hcan⟩
  · rintro ⟨z₂, hz₂_R1, hz₂_sol⟩
    exact ⟨z₁₀ i, z₂, hz₁₀_R1 i, hz₂_R1, truncEq_refl (c₁ i), hz₂_sol⟩

/-- **PART II — THEOREM 4B (All-Prime Non-Abelian $\mathrm{TP}_2$ in $R_1$ vs. Complete Triviality in $R_{\mathrm{Hahn}}$):**
For EVERY prime $p$, consider the 3-parameter 2-step Heisenberg formula
$$\mathcal{H}_p(c_1; c_2, d) :\iff \exists z_1\, z_2 \in R_1,\;
\mathcal{A}_{t^{1-1/p}}(z_1) \equiv c_1 \land \mathcal{A}_{t^{1-1/p}}(z_2) \equiv z_1 c_2 - d \pmod t$$
and the explicit infinite $\mathbb{N} \times \mathbb{N}$ parameter array in $R_1$:
$$c_2(r) = t^{1 - 1/p + 1/p^{r+2}}, \qquad d(r, s) = t^{1 - (1/p + 1/p^{s+2})}.$$
1. **Row-Wise 2-Inconsistency in $R_1$:** For EVERY row $r \in \mathbb{N}$ and EVERY distinct columns
   $s_1 \neq s_2$, NO $c_1 \in R_1$ satisfies both $\mathcal{H}_p(c_1; c_2(r), d(r, s_1))$ and
   $\mathcal{H}_p(c_1; c_2(r), d(r, s_2))$;
2. **Arbitrary Finite Path Consistency in $R_1$ ($\mathrm{TP}_2$):** For EVERY $M \in \mathbb{N}$ and
   EVERY path $f : \mathrm{Fin}\,M \to \mathbb{N}$, there exists $c_1 \in R_1$ simultaneously
   satisfying $\mathcal{H}_p(c_1; c_2(r), d(r, f(r)))$ for ALL $r < M$;
3. **Complete Collapse / Triviality in $R_{\mathrm{Hahn}}$:** Over $R_{\mathrm{Hahn}}$, ONE single
   $c_1 = 0$ simultaneously satisfies the ENTIRE infinite array $\forall r\, s \in \mathbb{N}$! -/
theorem R1_heisenberg_TP2_array (p : ℕ) [Fact p.Prime] :
    let β : HSeries p := tQ p (1 - (1 : ℚ) / (p : ℚ))
    let c₂_arr : ℕ → HSeries p := fun r => tQ p (1 - (1 : ℚ) / (p : ℚ) + 1 / (p : ℚ) ^ (r + 2))
    let d_arr : ℕ → ℕ → HSeries p := fun _ s => tQ p (1 - ((1 : ℚ) / (p : ℚ) + 1 / (p : ℚ) ^ (s + 2)))
    (∀ r : ℕ, InR1 p (c₂_arr r)) ∧
    (∀ r s : ℕ, InR1 p (d_arr r s)) ∧
    (∀ r s₁ s₂ : ℕ, s₁ ≠ s₂ →
      ¬ ∃ c₁ : HSeries p, InR1 p c₁ ∧
        (∃ z₁ z₂ : HSeries p, InR1 p z₁ ∧ InR1 p z₂ ∧
          TruncEq (asOp p β z₁) c₁ ∧ TruncEq (asOp p β z₂) (z₁ * c₂_arr r - d_arr r s₁)) ∧
        (∃ z₁' z₂' : HSeries p, InR1 p z₁' ∧ InR1 p z₂' ∧
          TruncEq (asOp p β z₁') c₁ ∧ TruncEq (asOp p β z₂') (z₁' * c₂_arr r - d_arr r s₂))) ∧
    (∀ (M : ℕ) (f : Fin M → ℕ),
      ∃ c₁ : HSeries p, InR1 p c₁ ∧
        ∀ r : Fin M, ∃ z₁ z₂ : HSeries p, InR1 p z₁ ∧ InR1 p z₂ ∧
          TruncEq (asOp p β z₁) c₁ ∧ TruncEq (asOp p β z₂) (z₁ * c₂_arr r.val - d_arr r.val (f r))) ∧
    (∀ r s : ℕ, ∃ z₁ z₂ : HSeries p, InRHahn p z₁ ∧ InRHahn p z₂ ∧
      TruncEq (asOp p β z₁) 0 ∧ TruncEq (asOp p β z₂) (z₁ * c₂_arr r - d_arr r s)) := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  intro β c₂_arr d_arr
  set α : ℚ := 1 - (1 : ℚ) / (p : ℚ)
  have hα_pos : 0 < α := by
    have : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
    linarith
  have hαp : IsZInvP p α := isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩
  have hB_pos : (0 : ℚ) < (1 : ℚ) / (p : ℚ) := div_pos one_pos hp_pos
  have hB_eq : α / ((p : ℚ) - 1) = (1 : ℚ) / (p : ℚ) := by
    dsimp only [α]; field_simp [hp_pos.ne', hpm1_pos.ne']
  have hE_eq : (p : ℚ) * (α / ((p : ℚ) - 1)) = 1 := by
    rw [hB_eq, mul_one_div_cancel hp_pos.ne']
  let δ_col : ℕ → ℚ := fun s => (1 : ℚ) / (p : ℚ) + 1 / (p : ℚ) ^ (s + 2)
  have hδ_col_lo (s : ℕ) : (1 : ℚ) / (p : ℚ) < δ_col s := by
    dsimp only [δ_col]; have : (0 : ℚ) < 1 / (p : ℚ) ^ (s + 2) := div_pos one_pos (pow_pos hp_pos _); linarith
  have hδ_col_lt1 (s : ℕ) : δ_col s < 1 := by
    dsimp only [δ_col]
    have h1 : (1 : ℚ) / (p : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have h2 : (4 : ℚ) ≤ (p : ℚ) ^ (s + 2) := by
      have hp24 : (4 : ℚ) ≤ (p : ℚ) ^ 2 := by nlinarith
      exact le_trans hp24 (pow_le_pow_right₀ (by linarith) (by omega))
    have h3 : (1 : ℚ) / (p : ℚ) ^ (s + 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hδ_col_inj : Function.Injective δ_col := by
    intro s₁ s₂ heq
    dsimp only [δ_col] at heq
    have h1 : (1 : ℚ) / (p : ℚ) ^ (s₁ + 2) = 1 / (p : ℚ) ^ (s₂ + 2) := by linarith
    have h2 : (p : ℚ) ^ (s₁ + 2) = (p : ℚ) ^ (s₂ + 2) := by
      simpa using congrArg Inv.inv h1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_pow_right₀ (by linarith : (1 : ℚ) < (p : ℚ)) (by omega : s₁ + 2 < s₂ + 2)).ne h2
    · exact (pow_lt_pow_right₀ (by linarith : (1 : ℚ) < (p : ℚ)) (by omega : s₂ + 2 < s₁ + 2)).ne' h2
  have hc₂_R1 (r : ℕ) : InR1 p (c₂_arr r) := by
    have hpos : 0 ≤ α + 1 / (p : ℚ) ^ (r + 2) := by
      have : (0 : ℚ) < 1 / (p : ℚ) ^ (r + 2) := div_pos one_pos (pow_pos hp_pos _); linarith
    exact inR1_single hpos (isZInvP_add hαp ⟨1, r + 2, by simp⟩) 1
  have hd_R1 (r s : ℕ) : InR1 p (d_arr r s) :=
    inR1_single (by linarith [hδ_col_lt1 s]) (isZInvP_sub (isZInvP_one p) (isZInvP_add ⟨1, 1, by simp⟩ ⟨1, s + 2, by simp⟩)) 1
  have hc₂_deep (r : ℕ) : ∀ q ∈ (c₂_arr r).support, α ≤ q := by
    intro q hq; dsimp only [c₂_arr] at hq
    rw [mem_supp, HahnSeries.coeff_single] at hq
    split_ifs at hq with heq
    · have : (0 : ℚ) < 1 / (p : ℚ) ^ (r + 2) := div_pos one_pos (pow_pos hp_pos _); linarith
    · exact (hq rfl).elim
  refine ⟨hc₂_R1, hd_R1, ?_, ?_, ?_⟩
  · -- (1) Pairwise 2-inconsistency on every row `r`!
    intro r s₁ s₂ hne
    rintro ⟨c₁, _, ⟨z₁, z₂, hz₁_R1, hz₂_R1, h1, h2⟩, ⟨z₁', z₂', hz₁'_R1, hz₂'_R1, h1', h2'⟩⟩
    have hcan := nested_heisenberg_deep_canonical p (hc₂_R1 r) hz₁_R1 hz₁'_R1 (hc₂_deep r) h1 h1'
    have hdiff_sol : TruncEq (asOp p β (z₂' - z₂)) (d_arr r s₁ - d_arr r s₂) := by
      intro q hq
      have hlin : asOp p β (z₂' - z₂) = asOp p β z₂' - asOp p β z₂ := by
        unfold asOp; rw [sub_pow_char, mul_sub]; ring
      rw [hlin, HahnSeries.coeff_sub, h2' q hq, h2 q hq, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
        HahnSeries.coeff_sub, hcan q hq]
      ring
    have hd_diff_R1 : InR1 p (d_arr r s₁ - d_arr r s₂) := inR1_sub (hd_R1 r s₁) (hd_R1 r s₂)
    have hcond := (R1_single_crit_subcrit_iff p one_ne_zero hα_pos le_rfl hαp hd_diff_R1).mp
      ⟨z₂' - z₂, inR1_sub hz₂'_R1 hz₂_R1, hdiff_sol⟩
    have hray := hcond.1 (δ_col s₁) (by rw [hB_eq]; exact hδ_col_lo s₁)
      (by rw [hE_eq]; exact (hδ_col_lt1 s₁).le)
    rw [hE_eq] at hray
    have hK1 : ∀ k : ℕ, 1 ≤ k →
        (truncOne (d_arr r s₁ - d_arr r s₂)).coeff (1 - δ_col s₁ / (p : ℚ) ^ k) = 0 := by
      intro k hk
      rw [truncOne_coeff]; split_ifs with hlt
      · dsimp only [d_arr]; rw [HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.coeff_single]
        have hne1 : 1 - δ_col s₁ / (p : ℚ) ^ k ≠ 1 - δ_col s₁ := by
          intro heq
          have heq0 : 1 - δ_col s₁ / (p : ℚ) ^ k = 1 - δ_col s₁ / (p : ℚ) ^ 0 := by
            simpa [pow_zero, div_one] using heq
          have := ray_step_unique p (lt_trans hB_pos (hδ_col_lo s₁)) heq0
          omega
        have hne2 : 1 - δ_col s₁ / (p : ℚ) ^ k ≠ 1 - δ_col s₂ := by
          intro heq
          have ⟨hdeq, _⟩ := ray_decomp_unique p hB_pos (k₁ := k) (k₂ := 0)
            (hδ_col_lo s₁) (by rw [mul_one_div_cancel hp_pos.ne']; exact (hδ_col_lt1 s₁).le)
            (hδ_col_lo s₂) (by rw [mul_one_div_cancel hp_pos.ne']; exact (hδ_col_lt1 s₂).le)
            (by rw [mul_one_div_cancel hp_pos.ne', pow_zero, div_one]; exact heq)
          exact hne (hδ_col_inj hdeq)
        have hne1' : 1 - δ_col s₁ / (p : ℚ) ^ k ≠ 1 - ((1 : ℚ) / (p : ℚ) + 1 / (p : ℚ) ^ (s₁ + 2)) := hne1
        have hne2' : 1 - δ_col s₁ / (p : ℚ) ^ k ≠ 1 - ((1 : ℚ) / (p : ℚ) + 1 / (p : ℚ) ^ (s₂ + 2)) := hne2
        rw [ite_eq_right hne1', ite_eq_right hne2', sub_self]
      · rfl
    rw [twistedRayInv_eq_sum_range p 1 (lt_trans hB_pos (hδ_col_lo s₁))
      (inR1_truncOne hd_diff_R1).2 1 hK1, Finset.sum_range_one] at hray
    simp only [inv_one, one_mul, pow_zero, div_one] at hray
    have hlt_s1 : 1 - δ_col s₁ < 1 := by linarith [lt_trans hB_pos (hδ_col_lo s₁)]
    rw [truncOne_coeff, ite_eq_left hlt_s1] at hray
    dsimp only [d_arr] at hray
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.coeff_single,
      ite_eq_left rfl, ite_eq_right (fun heq => hne (hδ_col_inj (by linarith)).symm), sub_zero] at hray
    exact one_ne_zero hray
  · -- (2) Arbitrary finite path realization via forward induction on `m ≤ M`!
    intro M f
    -- Threshold sequence `b(r) = 1/p - 1/p^(r + 2)`, strictly increasing from `0` to `1/p`!
    let b : ℕ → ℚ := fun r => (1 : ℚ) / (p : ℚ) - 1 / (p : ℚ) ^ (r + 2)
    have hb_eq (r : ℕ) : (1 - (1 : ℚ) / (p : ℚ) + 1 / (p : ℚ) ^ (r + 2)) + b r = 1 := by
      dsimp only [b]; ring
    have hind : ∀ m : ℕ, m ≤ M →
        ∃ z₁ : HSeries p, InR1 p z₁ ∧
          ∀ r : Fin M, r.val < m →
            ∃ z₂ : HSeries p, InR1 p z₂ ∧ TruncEq (asOp p β z₂) (z₁ * c₂_arr r.val - d_arr r.val (f r)) := by
      intro m; induction m with
      | zero => exact fun _ => ⟨0, inR1_zero p, fun r hr => by omega⟩
      | succ m ih =>
        intro hmM
        obtain ⟨z₁_prev, hz₁p_R1, ih_spec⟩ := ih (by omega)
        let r₀ : Fin M := ⟨m, hmM⟩
        let w : HSeries p := truncOne (z₁_prev * c₂_arr m - d_arr m (f r₀))
        have hw_R1 : InR1 p w := inR1_truncOne (inR1_sub (inR1_mul hz₁p_R1 (hc₂_R1 m)) (hd_R1 m (f r₀)))
        -- Barrier `b_prev = if m = 0 then 0 else b (m - 1)`!
        let b_prev : ℚ := if m = 0 then 0 else b (m - 1)
        let K : ℕ := m + 3
        have hb_gap : b_prev < b m - 1 / (p : ℚ) ^ K := by
          dsimp only [b_prev, b, K]
          cases m with
          | zero =>
            simp only [↓reduceIte, Nat.zero_add]
            have h1 : (p : ℚ) ^ 3 = (p : ℚ) * (p : ℚ) ^ 2 := by ring
            have h2 : (1 : ℚ) / (p : ℚ) ^ 2 + 1 / (p : ℚ) ^ 3 = ((p : ℚ) + 1) / (p : ℚ) ^ 3 := by
              field_simp [hp_pos.ne']
            have h3 : (1 : ℚ) / (p : ℚ) = (p : ℚ) ^ 2 / (p : ℚ) ^ 3 := by
              field_simp [hp_pos.ne']
            have h4 : ((p : ℚ) + 1) / (p : ℚ) ^ 3 < (p : ℚ) ^ 2 / (p : ℚ) ^ 3 := by
              rw [div_lt_div_iff_of_pos_right (pow_pos hp_pos 3)]; nlinarith
            linarith
          | succ m' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            have hpm_pos : (0 : ℚ) < (p : ℚ) ^ (m' + 2) := pow_pos hp_pos (m' + 2)
            have h1 : (p : ℚ) ^ (m' + 1 + 2) = (p : ℚ) ^ (m' + 2) * (p : ℚ) := pow_succ _ _
            have h2 : (p : ℚ) ^ (m' + 1 + 3) = (p : ℚ) ^ (m' + 2) * (p : ℚ) ^ 2 := by
              rw [show m' + 1 + 3 = (m' + 2) + 2 by omega, pow_add]
            have h3 : 1 / (p : ℚ) ^ (m' + 1 + 2) + 1 / (p : ℚ) ^ (m' + 1 + 3) =
                ((p : ℚ) + 1) / ((p : ℚ) ^ (m' + 2) * (p : ℚ) ^ 2) := by
              rw [h1, h2]; field_simp [hpm_pos.ne', hp_pos.ne']
            have h4 : 1 / (p : ℚ) ^ (m' + 2) = (p : ℚ) ^ 2 / ((p : ℚ) ^ (m' + 2) * (p : ℚ) ^ 2) := by
              field_simp [hpm_pos.ne', hp_pos.ne']
            have h5 : ((p : ℚ) + 1) / ((p : ℚ) ^ (m' + 2) * (p : ℚ) ^ 2) <
                (p : ℚ) ^ 2 / ((p : ℚ) ^ (m' + 2) * (p : ℚ) ^ 2) := by
              rw [div_lt_div_iff_of_pos_right (mul_pos hpm_pos (pow_pos hp_pos 2))]; nlinarith
            linarith
        have hb_prev_nn : 0 ≤ b_prev := by
          dsimp only [b_prev]; split_ifs with hm0
          · exact le_rfl
          · dsimp only [b]
            have h1 : (p : ℚ) ≤ (p : ℚ) ^ (m - 1 + 2) := by
              have hle : 1 ≤ m - 1 + 2 := by omega
              simpa using pow_le_pow_right₀ (by linarith : (1 : ℚ) ≤ (p : ℚ)) hle
            have h2 := one_div_le_one_div_of_le hp_pos h1
            linarith
        -- Kill EVERY ray of `w` by adding `corr` supported in `(b_prev, b m)`!
        classical
        let S_w := hw_R1.2.toFinset
        have hray_of (q : ℚ) (hq : q ∈ S_w) :
            ∃ δ0 : ℚ, (1 : ℚ) / (p : ℚ) < δ0 ∧ δ0 ≤ 1 ∧ ∃ k : ℕ, q = 1 - δ0 / (p : ℚ) ^ k := by
          have hmem := hw_R1.2.mem_toFinset.mp hq
          have h0 := (hw_R1.1 q hmem).1
          have hlt1 : q < 1 := by
            rw [mem_supp] at hmem; dsimp only [w] at hmem; rw [truncOne_coeff] at hmem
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
        let aRay (δ0 : ℚ) : ZMod p := -twistedRayInv p 1 1 δ0 w
        let corr : HSeries p := ∑ δ0 ∈ rays, HahnSeries.single (b m - δ0 / (p : ℚ) ^ K) (aRay δ0)
        have hcorr_ge : ∀ q ∈ corr.support, b_prev ≤ q := by
          intro q hq; dsimp only [corr] at hq
          rw [mem_supp, HahnSeries.coeff_sum] at hq
          obtain ⟨δ0, hδ0, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
          obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
          have ⟨_, hhi, _⟩ := hrayOf_spec q0 hq0
          rw [HahnSeries.coeff_single] at hne
          split_ifs at hne with heq
          · have hdiv : rayOf q0 / (p : ℚ) ^ K ≤ 1 / (p : ℚ) ^ K :=
              div_le_div_of_nonneg_right hhi (pow_nonneg hp_pos.le K)
            linarith
          · exact (hne rfl).elim
        have hcorr_R1 : InR1 p corr := by
          apply inR1_sum; intro δ0 hδ0
          obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
          have ⟨_, hhi, heq⟩ := hrayOf_spec q0 hq0
          have hq0_zp : IsZInvP p q0 := (hw_R1.1 q0 (hw_R1.2.mem_toFinset.mp hq0)).2
          have hδ0_zp : IsZInvP p (rayOf q0) := by
            have h1 : rayOf q0 = (1 - q0) * (p : ℚ) ^ (stepOf q0) :=
              (div_eq_iff (pow_pos hp_pos _).ne').mp (by linarith)
            rw [h1]; exact isZInvP_mul (isZInvP_sub (isZInvP_one p) hq0_zp) ⟨(p : ℤ) ^ (stepOf q0), 0, by simp⟩
          have hdiv : rayOf q0 / (p : ℚ) ^ K ≤ 1 / (p : ℚ) ^ K :=
            div_le_div_of_nonneg_right hhi (pow_nonneg hp_pos.le K)
          have hbm_zp : IsZInvP p (b m) := isZInvP_sub ⟨1, 1, by simp⟩ ⟨1, m + 2, by simp⟩
          exact inR1_single (by linarith) (isZInvP_sub hbm_zp (isZInvP_div_pow_p hδ0_zp K)) _
        refine ⟨z₁_prev + corr, inR1_add hz₁p_R1 hcorr_R1, fun r hr => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · -- `r.val < m`: `corr * c₂_arr r.val ≡ 0 (mod t)` since `b r ≤ b_prev`!
          have hkill : TruncEq (corr * c₂_arr r.val) 0 := by
            intro q hq
            rw [HahnSeries.coeff_zero]; by_contra hne
            rw [HahnSeries.coeff_mul] at hne
            obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            rw [Finset.mem_antidiagonal] at hx
            have hx2 : x.2 = 1 - (1 : ℚ) / (p : ℚ) + 1 / (p : ℚ) ^ (r.val + 2) := by
              have hmem := hx.2.1; dsimp only [c₂_arr] at hmem
              rw [mem_supp, HahnSeries.coeff_single] at hmem
              split_ifs at hmem with heq'
              · exact heq'
              · exact (hmem rfl).elim
            have hbr_le : b r.val ≤ b_prev := by
              have hm_ne : m ≠ 0 := by omega
              dsimp only [b_prev]; rw [ite_eq_right hm_ne]
              dsimp only [b]
              have hpow : (p : ℚ) ^ (r.val + 2) ≤ (p : ℚ) ^ (m - 1 + 2) :=
                pow_le_pow_right₀ (by linarith) (by omega)
              have hdiv := one_div_le_one_div_of_le (pow_pos hp_pos _) hpow
              linarith
            have h1 := hcorr_ge x.1 hx.1
            have h2 := hb_eq r.val
            linarith [hx.2.2]
          obtain ⟨z₂, hz₂_R1, hz₂_sol⟩ := ih_spec r hlt
          refine ⟨z₂, hz₂_R1, fun q hq => ?_⟩
          rw [hz₂_sol q hq, add_mul, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
            HahnSeries.coeff_add, hkill q hq, HahnSeries.coeff_zero, add_zero]
        · have hr0 : r = r₀ := Fin.ext heq
          subst hr0
          let prodCorr : HSeries p := ∑ δ0 ∈ rays, HahnSeries.single (1 - δ0 / (p : ℚ) ^ K) (aRay δ0)
          have hmul_eq : corr * c₂_arr m = prodCorr := by
            dsimp only [corr, c₂_arr, prodCorr]; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro δ0 _
            rw [HahnSeries.single_mul_single, mul_one]
            exact congrArg (fun q => HahnSeries.single q (aRay δ0)) (by dsimp only [b]; ring)
          have hprod_lt1 : ∀ q ∈ prodCorr.support, q < 1 := by
            intro q hq; dsimp only [prodCorr] at hq
            rw [mem_supp, HahnSeries.coeff_sum] at hq
            obtain ⟨δ0, hδ0, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
            obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hδ0
            have ⟨hlo, _, _⟩ := hrayOf_spec q0 hq0
            rw [HahnSeries.coeff_single] at hne
            split_ifs at hne with heq'
            · have : 0 < rayOf q0 / (p : ℚ) ^ K := div_pos (lt_trans hB_pos hlo) (pow_pos hp_pos K)
              linarith
            · exact (hne rfl).elim
          have htrunc_eq : truncOne ((z₁_prev + corr) * c₂_arr m - d_arr m (f r₀)) = w + prodCorr := by
            ext q
            have hrew : (z₁_prev + corr) * c₂_arr m - d_arr m (f r₀) =
                (z₁_prev * c₂_arr m - d_arr m (f r₀)) + corr * c₂_arr m := by ring
            rw [hrew, hmul_eq, truncOne_coeff, HahnSeries.coeff_add, HahnSeries.coeff_add]
            split_ifs with hlt
            · dsimp only [w]; rw [truncOne_coeff, ite_eq_left hlt]
            · have hw0 : w.coeff q = 0 := by dsimp only [w]; rw [truncOne_coeff, ite_eq_right hlt]
              have hp0 : prodCorr.coeff q = 0 := by by_contra hne; linarith [hprod_lt1 q (mem_supp.mpr hne)]
              rw [hw0, hp0, add_zero]
          have hprod_fin : prodCorr.support.Finite := by
            rw [← hmul_eq]; exact (inR1_mul hcorr_R1 (hc₂_R1 m)).2
          have htgt_R1 : InR1 p ((z₁_prev + corr) * c₂_arr m - d_arr m (f r₀)) :=
            inR1_sub (inR1_mul (inR1_add hz₁p_R1 hcorr_R1) (hc₂_R1 m)) (hd_R1 m (f r₀))
          apply (R1_single_crit_subcrit_iff p one_ne_zero hα_pos le_rfl hαp htgt_R1).mpr
          refine ⟨fun δ hlo hhi => ?_, fun hlt _ => by rw [hE_eq] at hlt; exact absurd hlt (lt_irrefl 1)⟩
          rw [hB_eq] at hlo; rw [hE_eq] at hhi ⊢
          have hδ_pos : 0 < δ := lt_trans hB_pos hlo
          rw [htrunc_eq, twistedRayInv_add p 1 hδ_pos hw_R1.2 hprod_fin]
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
            have hK0 : ∀ k : ℕ, 0 ≤ k → w.coeff (1 - δ / (p : ℚ) ^ k) = 0 := by
              intro k _; by_contra hne
              have hqS : 1 - δ / (p : ℚ) ^ k ∈ S_w := hw_R1.2.mem_toFinset.mpr (mem_supp.mpr hne)
              have ⟨hlo0, hhi0, heq0⟩ := hrayOf_spec _ hqS
              have ⟨hdeq, _⟩ := ray_decomp_unique p hB_pos (k₁ := k) (k₂ := stepOf (1 - δ / (p : ℚ) ^ k))
                hlo (by rwa [mul_one_div_cancel hp_pos.ne'])
                hlo0 (by rwa [mul_one_div_cancel hp_pos.ne'])
                (by rw [mul_one_div_cancel hp_pos.ne']; exact heq0)
              exact hmem (hdeq ▸ Finset.mem_image.mpr ⟨_, hqS, rfl⟩)
            rw [twistedRayInv_eq_sum_range p 1 hδ_pos hw_R1.2 0 hK0]; simp
    obtain ⟨z₁, hz₁_R1, hz₁_spec⟩ := hind M le_rfl
    let c₁ : HSeries p := asOp p β z₁
    have hc₁_R1 : InR1 p c₁ :=
      inR1_sub (inR1_pow hz₁_R1 p) (inR1_mul (inR1_single hα_pos.le hαp 1) hz₁_R1)
    refine ⟨c₁, hc₁_R1, fun r => ?_⟩
    obtain ⟨z₂, hz₂_R1, hz₂_sol⟩ := hz₁_spec r r.isLt
    exact ⟨z₁, z₂, hz₁_R1, hz₂_R1, truncEq_refl c₁, hz₂_sol⟩
  · -- (3) Complete triviality over `R_Hahn`: ONE `c₁ = 0` (`z₁ = 0`) solves EVERY `(r, s)`!
    intro r s
    have hneg_R1 : InR1 p (-d_arr r s) := inR1_neg (hd_R1 r s)
    obtain ⟨z₂, hz₂_RH, hz₂_sol⟩ :=
      RHahn_single_as_solvable_of_digit p one_ne_zero hα_pos le_rfl hαp hneg_R1
        (fun hlt _ => by rw [hE_eq] at hlt; exact absurd hlt (lt_irrefl 1))
    refine ⟨0, z₂, (inR1_zero p).1, hz₂_RH, ?_, ?_⟩
    · unfold asOp; rw [zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, sub_zero]
      exact truncEq_refl 0
    · rw [zero_mul, zero_sub]; exact hz₂_sol

end R1HeisenbergIPandTP2

/-! ## Section 5: All-Prime 3-Step Massey-Product Obstruction & Valuation-Projection Dichotomy -/

section R1HeisenbergThreeStepAndVal

/-- **PART II — THEOREM 5A (All-Prime 3-Step Nested Heisenberg Massey-Product Separation):**
For EVERY prime $p \ge 2$, taking $\beta = t^{1 - 1/p}$,
$$c_1 = 1 - t^{1 - 1/p}, \qquad c_2 = c_3 = t^{1 - 1/p} - t^{1 - 1/p^2} \in R_1:$$
1. $c_1$, $c_2$, and $c_3$ are ALL individually solvable in $R_1$;
2. The 2-step system $(c_1, c_2)$ IS jointly solvable in $R_1^2$ (`z₁ = 1, z₂ = t^{1/p - 1/p^2}`);
3. The 3-step nested tower $(c_1, c_2, c_3)$ has **NO** joint solution in $R_1^3$ (its canonical
   Row-3 target is $t^{1 - 1/p^2} \pmod t$, failing the primitive ray $\delta_0 = 1$ with value $1 \neq 0$);
4. Yet the 3-step tower **HAS** a joint solution in $R_{\mathrm{Hahn}}^3$! -/
theorem R1_heisenberg_3step_separation (p : ℕ) [Fact p.Prime] :
    let β : HSeries p := tQ p (1 - (1 : ℚ) / (p : ℚ))
    let c₁ : HSeries p := 1 - tQ p (1 - (1 : ℚ) / (p : ℚ))
    let c₂ : HSeries p := tQ p (1 - (1 : ℚ) / (p : ℚ)) - tQ p (1 - (1 : ℚ) / (p : ℚ) ^ 2)
    (∃ z : HSeries p, InR1 p z ∧ TruncEq (asOp p β z) c₁) ∧
    (∃ z : HSeries p, InR1 p z ∧ TruncEq (asOp p β z) c₂) ∧
    (∃ z₁ z₂ : HSeries p, InR1 p z₁ ∧ InR1 p z₂ ∧
      TruncEq (asOp p β z₁) c₁ ∧ TruncEq (asOp p β z₂) (z₁ * c₂)) ∧
    (¬ ∃ z₁ z₂ z₃ : HSeries p, InR1 p z₁ ∧ InR1 p z₂ ∧ InR1 p z₃ ∧
      TruncEq (asOp p β z₁) c₁ ∧ TruncEq (asOp p β z₂) (z₁ * c₂) ∧
      TruncEq (asOp p β z₃) (z₂ * c₂)) ∧
    (∃ z₁ z₂ z₃ : HSeries p, InRHahn p z₁ ∧ InRHahn p z₂ ∧ InRHahn p z₃ ∧
      TruncEq (asOp p β z₁) c₁ ∧ TruncEq (asOp p β z₂) (z₁ * c₂) ∧
      TruncEq (asOp p β z₃) (z₂ * c₂)) := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  intro β c₁ c₂
  set α : ℚ := 1 - (1 : ℚ) / (p : ℚ)
  have hα_pos : 0 < α := by
    have : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
    linarith
  have hαp : IsZInvP p α := isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩
  have hB_eq : α / ((p : ℚ) - 1) = (1 : ℚ) / (p : ℚ) := by
    dsimp only [α]; field_simp [hp_pos.ne', hpm1_pos.ne']
  have hE_eq : (p : ℚ) * (α / ((p : ℚ) - 1)) = 1 := by
    rw [hB_eq, mul_one_div_cancel hp_pos.ne']
  have h1p2_lt : (1 : ℚ) / (p : ℚ) ^ 2 < (1 : ℚ) / (p : ℚ) := by
    rw [div_lt_div_iff₀ (pow_pos hp_pos 2) hp_pos]; nlinarith
  have hc₂_R1 : InR1 p c₂ :=
    inR1_sub (inR1_single hα_pos.le hαp 1)
      (inR1_single (by linarith) (isZInvP_sub (isZInvP_one p) ⟨1, 2, by simp⟩) 1)
  have hc₂_deep : ∀ q ∈ c₂.support, α ≤ q := by
    intro q hq; dsimp only [c₂] at hq
    rw [mem_supp, HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.coeff_single] at hq
    split_ifs at hq with h1 h2
    · linarith
    · linarith
    · linarith
    · exact (hq (by simp)).elim
  let z₂₀ : HSeries p := tQ p ((1 : ℚ) / (p : ℚ) - 1 / (p : ℚ) ^ 2)
  have hz₂₀_R1 : InR1 p z₂₀ :=
    inR1_single (by linarith) (isZInvP_sub ⟨1, 1, by simp⟩ ⟨1, 2, by simp⟩) 1
  have hz1_sol : asOp p β 1 = c₁ := by
    unfold asOp; rw [one_pow, mul_one]
  have hz2_sol : asOp p β z₂₀ = c₂ := by
    unfold asOp; dsimp only [β, z₂₀, c₂]
    rw [HahnSeries.single_pow, nsmul_eq_mul, one_pow, HahnSeries.single_mul_single, one_mul]
    have h1 : (p : ℚ) * ((1 : ℚ) / (p : ℚ) - 1 / (p : ℚ) ^ 2) = 1 - 1 / (p : ℚ) := by
      field_simp [hp_pos.ne']
    have h2 : (1 - (1 : ℚ) / (p : ℚ)) + ((1 : ℚ) / (p : ℚ) - 1 / (p : ℚ) ^ 2) = 1 - 1 / (p : ℚ) ^ 2 := by
      ring
    rw [h1, h2]
  have hprod3 : TruncEq (z₂₀ * c₂) (tQ p (1 - 1 / (p : ℚ) ^ 2)) := by
    have hmul : z₂₀ * c₂ =
        tQ p (1 - 1 / (p : ℚ) ^ 2) - tQ p (1 + 1 / (p : ℚ) - 2 / (p : ℚ) ^ 2) := by
      dsimp only [z₂₀, c₂]
      rw [mul_sub, HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]
      congr 1
      · exact congrArg (fun q => tQ p q) (by ring)
      · exact congrArg (fun q => tQ p q) (by ring)
    intro q hq
    rw [hmul, HahnSeries.coeff_sub]
    have hge1 : (1 : ℚ) ≤ 1 + 1 / (p : ℚ) - 2 / (p : ℚ) ^ 2 := by
      have h : (2 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / (p : ℚ) := by
        rw [div_le_div_iff₀ (pow_pos hp_pos 2) hp_pos]; nlinarith
      linarith
    have h20 : (tQ p (1 + 1 / (p : ℚ) - 2 / (p : ℚ) ^ 2)).coeff q = 0 := by
      rw [HahnSeries.coeff_single, ite_eq_right (by linarith)]
    rw [h20, sub_zero]
  refine ⟨⟨1, inR1_one p, by rw [hz1_sol]; exact truncEq_refl c₁⟩,
          ⟨z₂₀, hz₂₀_R1, by rw [hz2_sol]; exact truncEq_refl c₂⟩,
          ⟨1, z₂₀, inR1_one p, hz₂₀_R1, by rw [hz1_sol]; exact truncEq_refl c₁,
            by rw [one_mul, hz2_sol]; exact truncEq_refl c₂⟩,
          ?_, ?_⟩
  · -- NO 3-step solution in `R_1^3`!
    rintro ⟨z₁, z₂, z₃, hz₁_R1, hz₂_R1, hz₃_R1, h1, h2, h3⟩
    have hcan1 := nested_heisenberg_deep_canonical p hc₂_R1 hz₁_R1 (inR1_one p) hc₂_deep
      h1 (by rw [hz1_sol]; exact truncEq_refl c₁)
    have h2' : TruncEq (asOp p β z₂) c₂ := by
      have h1c : (1 : HSeries p) * c₂ = c₂ := one_mul c₂
      rw [← h1c]; exact truncEq_trans h2 hcan1
    have hcan2 := nested_heisenberg_deep_canonical p hc₂_R1 hz₂_R1 hz₂₀_R1 hc₂_deep
      h2' (by rw [hz2_sol]; exact truncEq_refl c₂)
    have h3' : TruncEq (asOp p β z₃) (tQ p (1 - 1 / (p : ℚ) ^ 2)) :=
      truncEq_trans (truncEq_trans h3 hcan2) hprod3
    have ht_R1 : InR1 p (tQ p (1 - 1 / (p : ℚ) ^ 2)) :=
      inR1_single (by linarith) (isZInvP_sub (isZInvP_one p) ⟨1, 2, by simp⟩) 1
    have hcond := (R1_single_crit_subcrit_iff p one_ne_zero hα_pos le_rfl hαp ht_R1).mp
      ⟨z₃, hz₃_R1, h3'⟩
    have hray := hcond.1 1 (by rw [hB_eq]; rw [div_lt_one hp_pos]; linarith) (by rw [hE_eq])
    rw [hE_eq] at hray
    have hK3 : ∀ k : ℕ, 3 ≤ k →
        (truncOne (tQ p (1 - 1 / (p : ℚ) ^ 2))).coeff (1 - 1 / (p : ℚ) ^ k) = 0 := by
      intro k hk
      rw [truncOne_coeff]; split_ifs with hlt
      · rw [HahnSeries.coeff_single, ite_eq_right]
        intro heq; have := ray_step_unique p one_pos heq; omega
      · rfl
    rw [twistedRayInv_eq_sum_range p 1 one_pos (inR1_truncOne ht_R1).2 3 hK3,
      Finset.sum_eq_single 2] at hray
    · simp only [inv_one, one_pow, one_mul] at hray
      have hlt1 : 1 - 1 / (p : ℚ) ^ 2 < 1 := by
        have : (0 : ℚ) < 1 / (p : ℚ) ^ 2 := div_pos one_pos (pow_pos hp_pos 2); linarith
      rw [truncOne_coeff, ite_eq_left hlt1, HahnSeries.coeff_single, ite_eq_left rfl] at hray
      exact one_ne_zero hray
    · intro k _ hk2
      simp only [inv_one, one_pow, one_mul]
      rw [truncOne_coeff]; split_ifs with hlt
      · rw [HahnSeries.coeff_single, ite_eq_right]
        intro heq; exact hk2 (ray_step_unique p one_pos heq)
      · rfl
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · -- HAS a 3-step solution in `R_Hahn^3`!
    have hprod_R1 : InR1 p (z₂₀ * c₂) := inR1_mul hz₂₀_R1 hc₂_R1
    obtain ⟨z₃, hz₃_RH, hz₃_sol⟩ :=
      RHahn_single_as_solvable_of_digit p one_ne_zero hα_pos le_rfl hαp hprod_R1
        (fun hlt _ => by rw [hE_eq] at hlt; exact absurd hlt (lt_irrefl 1))
    exact ⟨1, z₂₀, z₃, (inR1_one p).1, hz₂₀_R1.1, hz₃_RH,
      by rw [hz1_sol]; exact truncEq_refl c₁,
      by rw [one_mul, hz2_sol]; exact truncEq_refl c₂,
      hz₃_sol⟩

/-- **PART II — THEOREM 5B (All-Prime Existential Valuation-Projection Unit Washout in $R_1$):**
For EVERY prime $p$, EVERY valuation $a \in [0, 1/p) \cap \mathbb{Z}[1/p]$, and EVERY deep target
$c_2 = t^{1 - 1/p} \cdot u \in R_1$ ($u_0 = 1$), there exist $z_1, z_2 \in R_1$ such that
$z_1$ has **exact leading exponent $a$** (`z₁.coeff a = 1 ∧ ∀ q ∈ z₁.support, a ≤ q`) AND
$\mathcal{A}_{t^{1-1/p}}(z_2) \equiv z_1 c_2 \pmod t$!
Thus, even though ring-level $E(c_1, c_2)$ has IP, allowing unit twists washes out monomial
ray-pinning on existential valuation projections! -/
theorem R1_heisenberg_val_projection_surjective (p : ℕ) [Fact p.Prime]
    {a : ℚ} (ha0 : 0 ≤ a) (ha_lt : a < (1 : ℚ) / (p : ℚ)) (hap : IsZInvP p a)
    {u : HSeries p} (hu : InR1 p u) (hu0 : u.coeff 0 = 1) :
    let β : HSeries p := tQ p (1 - (1 : ℚ) / (p : ℚ))
    let c₂ : HSeries p := tQ p (1 - (1 : ℚ) / (p : ℚ)) * u
    ∃ z₁ z₂ : HSeries p, InR1 p z₁ ∧ InR1 p z₂ ∧
      z₁.coeff a = 1 ∧ (∀ q ∈ z₁.support, a ≤ q) ∧
      TruncEq (asOp p β z₂) (z₁ * c₂) := by
  have _ : CharP (HSeries p) p := hSeries_charP p
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  intro β c₂
  obtain ⟨uinv, huinv_R1, huinv0, hu_mul⟩ := R1_unit_inv p hu hu0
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
  let z₁ : HSeries p := base * uinv
  let z₂ : HSeries p := tQ p a'
  have hz₁_R1 : InR1 p z₁ := inR1_mul hbase_R1 huinv_R1
  have hz₂_R1 : InR1 p z₂ := inR1_single (le_trans ha0 ha_lt_a'.le) ha'_zp 1
  have hbase_ge : ∀ q ∈ base.support, a ≤ q := by
    intro q hq; dsimp only [base] at hq
    rw [mem_supp, HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.coeff_single] at hq
    split_ifs at hq with h1 h2
    · linarith
    · linarith
    · linarith
    · exact (hq (by simp)).elim
  have hz₁_ge : ∀ q ∈ z₁.support, a ≤ q := by
    intro q hq; dsimp only [z₁] at hq
    rw [mem_supp, HahnSeries.coeff_mul] at hq
    obtain ⟨x, hx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    rw [Finset.mem_antidiagonal] at hx
    linarith [hbase_ge x.1 hx.1, (huinv_R1.1 x.2 hx.2.1).1, hx.2.2]
  have hz₁_coeff : z₁.coeff a = 1 := by
    dsimp only [z₁]; rw [HahnSeries.coeff_mul]
    rw [Finset.sum_eq_single (a, (0 : ℚ))]
    · dsimp only [base]
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.coeff_single,
        ite_eq_left rfl, ite_eq_right ha_lt_a'.ne, sub_zero, huinv0, one_mul]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      exfalso; apply hne
      have h1 := hbase_ge x.1 hx.1
      have h2 := (huinv_R1.1 x.2 hx.2.1).1
      exact Prod.ext (by linarith [hx.2.2]) (by linarith [hx.2.2])
    · intro hnot
      exfalso; apply hnot
      rw [Finset.mem_antidiagonal]
      refine ⟨mem_supp.mpr ?_, mem_supp.mpr (by rw [huinv0]; exact one_ne_zero), add_zero a⟩
      dsimp only [base]
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.coeff_single,
        ite_eq_left rfl, ite_eq_right ha_lt_a'.ne, sub_zero]
      exact one_ne_zero
  have has_eq : asOp p β z₂ = base * tQ p (1 - (1 : ℚ) / (p : ℚ)) := by
    unfold asOp; dsimp only [β, z₂, base]
    rw [HahnSeries.single_pow, nsmul_eq_mul, one_pow, HahnSeries.single_mul_single, one_mul,
      sub_mul, HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]
    have h1 : (p : ℚ) * a' = a + (1 - (1 : ℚ) / (p : ℚ)) := by
      dsimp only [a']; field_simp [hp_pos.ne']; ring
    have h2 : (1 - (1 : ℚ) / (p : ℚ)) + a' = a' + (1 - (1 : ℚ) / (p : ℚ)) := add_comm _ _
    rw [h1, h2]
  refine ⟨z₁, z₂, hz₁_R1, hz₂_R1, hz₁_coeff, hz₁_ge, ?_⟩
  rw [has_eq]
  have hassoc : z₁ * c₂ = (base * tQ p (1 - (1 : ℚ) / (p : ℚ))) * (u * uinv) := by
    dsimp only [z₁, c₂]; ring
  rw [hassoc]
  have hα_pos : 0 < 1 - (1 : ℚ) / (p : ℚ) := by
    have : (1 : ℚ) / (p : ℚ) < 1 := by rw [div_lt_one hp_pos]; linarith
    linarith
  have hbt_R1 : InR1 p (base * tQ p (1 - (1 : ℚ) / (p : ℚ))) :=
    inR1_mul hbase_R1 (inR1_single hα_pos.le (isZInvP_sub (isZInvP_one p) ⟨1, 1, by simp⟩) 1)
  have htr := truncEq_mul_nonneg
    (fun q hq => (hbt_R1.1 q hq).1) (fun q hq => (hbt_R1.1 q hq).1)
    (fun q hq => ((inR1_mul hu huinv_R1).1 q hq).1) (fun q hq => ((inR1_one p).1 q hq).1)
    (truncEq_refl _) hu_mul
  rw [mul_one] at htr
  exact truncEq_symm htr

private theorem prime_two_fact : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- **PART II — THEOREM 5C (Contrast — Pure Monomial Ray Pinning at $p = 2$):**
For pure monomial witnesses $z_1 = t^a$ ($a \in [0, 1/2) \cap \mathbb{Z}[1/2]$) against
$c_2 = t^{1/2} + t^{5/8}$:
$$\bigl(\exists z_2 \in R_1,\; z_2^2 - t^{1/2} z_2 \equiv t^a (t^{1/2} + t^{5/8}) \pmod t\bigr) \iff a = \frac{1}{4}!$$
Contrasting sharply with `R1_heisenberg_val_projection_surjective` where unit-twisted $z_1$ realizes
EVERY $a \in [0, 1/2) \cap \mathbb{Z}[1/2]$! -/
theorem p2_monomial_ray_pinning {a : ℚ} (ha0 : 0 ≤ a) (ha_lt : a < (1 : ℚ) / 2)
    (hap : IsZInvP 2 a) :
    (∃ z₂ : HSeries 2, InR1 2 z₂ ∧
      TruncEq (asOp 2 (tQ 2 (1 / 2)) z₂) (tQ 2 a * (tQ 2 (1 / 2) + tQ 2 (5 / 8)))) ↔
    a = (1 : ℚ) / 4 := by
  have _ : Fact (Nat.Prime 2) := prime_two_fact
  have _ : CharP (HSeries 2) 2 := hSeries_charP 2
  have hneg2 : ∀ x : HSeries 2, -x = x := fun x => by
    have h20 : (2 : HSeries 2) = 0 := by have := CharP.cast_eq_zero (HSeries 2) 2; simpa using this
    apply eq_of_sub_eq_zero
    calc -x - x = -(2 : HSeries 2) * x := by ring
      _ = 0 := by rw [h20, neg_zero, zero_mul]
  have h12 : IsZInvP 2 (1 / 2) := ⟨1, 1, by norm_num⟩
  have h58 : IsZInvP 2 (5 / 8) := ⟨5, 3, by norm_num⟩
  have h38 : IsZInvP 2 (3 / 8) := ⟨3, 3, by norm_num⟩
  constructor
  · intro hsol
    have htgt_R1 : InR1 2 (tQ 2 a * (tQ 2 (1 / 2) + tQ 2 (5 / 8))) :=
      inR1_mul (inR1_single ha0 hap 1)
        (inR1_add (inR1_single (by norm_num) h12 1) (inR1_single (by norm_num) h58 1))
    have hmul : tQ 2 a * (tQ 2 (1 / 2) + tQ 2 (5 / 8)) =
        tQ 2 (a + 1 / 2) + tQ 2 (a + 5 / 8) := by
      rw [mul_add, HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul]
    have hcond := (R1_single_crit_subcrit_iff 2 one_ne_zero (by norm_num) (by norm_num) h12 htgt_R1).mp hsol
    have hB_eq : ((1 : ℚ) / 2) / (((2 : ℕ) : ℚ) - 1) = 1 / 2 := by norm_num
    have hE_eq : ((2 : ℕ) : ℚ) * (((1 : ℚ) / 2) / (((2 : ℕ) : ℚ) - 1)) = 1 := by norm_num
    have hq1_lt1 : a + 1 / 2 < 1 := by linarith
    obtain ⟨δ₁, k₁, h1lo, h1hi, h1eq⟩ := exists_ray_decomp 2 (by norm_num : (0 : ℚ) < 1 / 2)
      (by linarith : 0 ≤ a + 1 / 2) (by norm_num; exact hq1_lt1)
    norm_num at h1hi h1eq
    have hδ₁_pos : 0 < δ₁ := by linarith
    have hray := hcond.1 δ₁ (by rw [hB_eq]; exact h1lo) (by rw [hE_eq]; exact h1hi)
    rw [hE_eq] at hray
    by_cases hge38 : (3 : ℚ) / 8 ≤ a
    · -- `a + 5/8 ≥ 1` vanishes mod `t`, leaving a single nonzero term at `a + 1/2`!
      exfalso
      have htr1 : truncOne (tQ 2 a * (tQ 2 (1 / 2) + tQ 2 (5 / 8))) = tQ 2 (a + 1 / 2) := by
        ext q; rw [truncOne_coeff, hmul, HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
        by_cases hlt : q < 1
        · rw [ite_eq_left hlt, ite_eq_right (by linarith : q ≠ a + 5 / 8), add_zero]
        · rw [ite_eq_right hlt, ite_eq_right (by linarith : q ≠ a + 1 / 2)]
      rw [htr1] at hray
      have hKk : ∀ k : ℕ, k₁ + 1 ≤ k → (tQ 2 (a + 1 / 2)).coeff (1 - δ₁ / ((2 : ℕ) : ℚ) ^ k) = 0 := by
        intro k hk; rw [HahnSeries.coeff_single, ite_eq_right]
        intro heq; have h2 := heq.trans h1eq
        have := ray_step_unique 2 (E := 1) hδ₁_pos (by norm_num at h2 ⊢; exact h2); omega
      rw [twistedRayInv_eq_sum_range 2 1 hδ₁_pos (support_finite_single _ _) (k₁ + 1) hKk,
        Finset.sum_eq_single k₁] at hray
      · simp only [inv_one, one_pow, one_mul] at hray
        rw [HahnSeries.coeff_single, ite_eq_left (by norm_num; exact h1eq.symm)] at hray
        exact one_ne_zero hray
      · intro k _ hkk₁
        simp only [inv_one, one_pow, one_mul]
        rw [HahnSeries.coeff_single, ite_eq_right]
        intro heq; have h2 := heq.trans h1eq
        exact hkk₁ (ray_step_unique 2 (E := 1) hδ₁_pos (by norm_num at h2 ⊢; exact h2))
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k₁)) hnot
    · -- `a < 3/8`: BOTH `a + 1/2` and `a + 5/8` survive `< 1` and must lie on the SAME ray `δ₁`!
      push Not at hge38
      have hq2_lt1 : a + 5 / 8 < 1 := by linarith
      obtain ⟨δ₂, k₂, h2lo, h2hi, h2eq⟩ := exists_ray_decomp 2 (by norm_num : (0 : ℚ) < 1 / 2)
        (by linarith : 0 ≤ a + 5 / 8) (by norm_num; exact hq2_lt1)
      norm_num at h2hi h2eq
      have htr2 : truncOne (tQ 2 a * (tQ 2 (1 / 2) + tQ 2 (5 / 8))) =
          tQ 2 (a + 1 / 2) + tQ 2 (a + 5 / 8) := by
        ext q; rw [truncOne_coeff, hmul, HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_single]
        by_cases hlt : q < 1
        · rw [ite_eq_left hlt]
        · rw [ite_eq_right hlt, ite_eq_right (by linarith : q ≠ a + 1 / 2),
            ite_eq_right (by linarith : q ≠ a + 5 / 8), add_zero]
      rw [htr2, twistedRayInv_add 2 1 hδ₁_pos (support_finite_single _ _) (support_finite_single _ _)] at hray
      have hs1 : twistedRayInv 2 1 1 δ₁ (tQ 2 (a + 1 / 2)) = 1 := by
        have hKk : ∀ k : ℕ, k₁ + 1 ≤ k → (tQ 2 (a + 1 / 2)).coeff (1 - δ₁ / ((2 : ℕ) : ℚ) ^ k) = 0 := by
          intro k hk; rw [HahnSeries.coeff_single, ite_eq_right]
          intro heq; have h2 := heq.trans h1eq
          have := ray_step_unique 2 (E := 1) hδ₁_pos (by norm_num at h2 ⊢; exact h2); omega
        rw [twistedRayInv_eq_sum_range 2 1 hδ₁_pos (support_finite_single _ _) (k₁ + 1) hKk,
          Finset.sum_eq_single k₁]
        · simp only [inv_one, one_pow, one_mul]
          rw [HahnSeries.coeff_single, ite_eq_left (by norm_num; exact h1eq.symm)]
        · intro k _ hkk₁
          simp only [inv_one, one_pow, one_mul]
          rw [HahnSeries.coeff_single, ite_eq_right]
          intro heq; have h2 := heq.trans h1eq
          exact hkk₁ (ray_step_unique 2 (E := 1) hδ₁_pos (by norm_num at h2 ⊢; exact h2))
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k₁)) hnot
      rw [hs1] at hray
      -- Thus `twistedRayInv 2 1 1 δ₁ (tQ 2 (a + 5/8)) ≠ 0`, forcing `δ₂ = δ₁`!
      have hδeq : δ₁ = δ₂ := by
        by_contra hne
        have hK0 : ∀ k : ℕ, 0 ≤ k → (tQ 2 (a + 5 / 8)).coeff (1 - δ₁ / ((2 : ℕ) : ℚ) ^ k) = 0 := by
          intro k _; rw [HahnSeries.coeff_single, ite_eq_right]
          intro heq; have h2 := heq.trans h2eq
          have ⟨hdeq, _⟩ := ray_decomp_unique 2 (by norm_num : (0 : ℚ) < 1 / 2)
            (k₁ := k) (k₂ := k₂) h1lo (by norm_num; exact h1hi) h2lo (by norm_num; exact h2hi)
            (by norm_num at h2 ⊢; exact h2)
          exact hne hdeq
        rw [twistedRayInv_eq_sum_range 2 1 hδ₁_pos (support_finite_single _ _) 0 hK0] at hray
        simp at hray
      subst hδeq
      have hk_lt : k₁ < k₂ := by
        by_contra hge; push Not at hge
        have hpow : (2 : ℚ) ^ k₂ ≤ (2 : ℚ) ^ k₁ := pow_le_pow_right₀ (by norm_num) hge
        have hdiv : δ₁ / (2 : ℚ) ^ k₁ ≤ δ₁ / (2 : ℚ) ^ k₂ :=
          div_le_div_of_nonneg_left hδ₁_pos.le (by positivity) hpow
        linarith
      obtain ⟨d, hd⟩ : ∃ d : ℕ, k₂ = k₁ + d ∧ 1 ≤ d := ⟨k₂ - k₁, by omega, by omega⟩
      have hratio : (1 : ℚ) / 2 - a = (2 : ℚ) ^ d * ((3 : ℚ) / 8 - a) := by
        have h1 : (1 : ℚ) / 2 - a = δ₁ / (2 : ℚ) ^ k₁ := by linarith
        have h2 : (3 : ℚ) / 8 - a = δ₁ / (2 : ℚ) ^ k₂ := by linarith
        rw [h1, h2, hd.1, pow_add, ← div_div]
        field_simp [show (2 : ℚ) ^ d ≠ 0 by positivity, show (2 : ℚ) ^ k₁ ≠ 0 by positivity]
      rcases eq_or_lt_of_le hd.2 with rfl | hd2
      · norm_num at hratio; linarith
      · -- `d ≥ 2`: `a = (3 * 2^(d - 2) - 1) / (2 * (2^d - 1))` cannot lie in `ℤ[1/2]`!
        exfalso
        obtain ⟨n, m, rfl⟩ := hap
        have hpow2m : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
        have hmul_eq : (8 : ℚ) * (n : ℚ) * ((2 : ℚ) ^ d - 1) =
            (2 : ℚ) ^ m * (3 * (2 : ℚ) ^ d - 4) := by
          have h1 := congrArg (· * (8 * (2 : ℚ) ^ m)) hratio
          have h2 : (n : ℚ) / ((2 : ℕ) : ℚ) ^ m * (8 * (2 : ℚ) ^ m) = 8 * (n : ℚ) := by
            push_cast; field_simp [hpow2m.ne']
          push_cast at h1 ⊢
          field_simp [hpow2m.ne'] at h1
          linarith
        have hnd : 2 ≤ d := by omega
        have hn_pos : 0 < n := by
          have ha_pos : (0 : ℚ) < (n : ℚ) / ((2 : ℕ) : ℚ) ^ m := by
            have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ d := by
              have : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ d := pow_le_pow_right₀ (by norm_num) hnd
              linarith
            nlinarith
          have : (0 : ℚ) < (n : ℚ) := by
            have := (div_pos_iff_of_pos_right (by positivity : (0 : ℚ) < ((2 : ℕ) : ℚ) ^ m)).mp ha_pos
            exact this
          exact_mod_cast this
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hn_pos.le).symm⟩
        have hnat_eq : 8 * k * (2 ^ d - 1) = 2 ^ (m + 2) * (3 * 2 ^ (d - 2) - 1) := by
          have h2d_ge : 4 ≤ 2 ^ d := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hnd)
          have h2dm2 : 2 ^ d = 4 * 2 ^ (d - 2) := by
            have : d = 2 + (d - 2) := by omega
            conv_lhs => rw [this, pow_add]; norm_num
          have hcast : ((8 * k * (2 ^ d - 1) : ℕ) : ℚ) = ((2 ^ (m + 2) * (3 * 2 ^ (d - 2) - 1) : ℕ) : ℚ) := by
            have h3_ge : 1 ≤ 3 * 2 ^ (d - 2) := by
              have : 1 ≤ 2 ^ (d - 2) := Nat.one_le_pow _ _ (by omega); omega
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ d),
              Nat.cast_sub h3_ge, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
              pow_add]
            push_cast at hmul_eq ⊢
            have h2d_q : (2 : ℚ) ^ d = 4 * (2 : ℚ) ^ (d - 2) := by exact_mod_cast h2dm2
            rw [hmul_eq, h2d_q]; ring
          exact_mod_cast hcast
        have hdvd : (2 ^ d - 1) ∣ 2 ^ (m + 2) * (3 * 2 ^ (d - 2) - 1) :=
          ⟨8 * k, by rw [← hnat_eq]; ring⟩
        have hcop : Nat.Coprime (2 ^ d - 1) (2 ^ (m + 2)) := by
          apply Nat.Coprime.pow_right
          have hodd : (2 ^ d - 1) % 2 = 1 := by
            have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
            have hge2 : 2 ≤ 2 ^ d := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hnd)
            omega
          rw [Nat.coprime_two_right, Nat.odd_iff]
          exact hodd
        have hdvd' : (2 ^ d - 1) ∣ (3 * 2 ^ (d - 2) - 1) := hcop.dvd_of_dvd_mul_left hdvd
        have hpos_r : 0 < 3 * 2 ^ (d - 2) - 1 := by
          have : 1 ≤ 2 ^ (d - 2) := Nat.one_le_pow _ _ (by omega); omega
        have hle := Nat.le_of_dvd hpos_r hdvd'
        have h2dm2 : 2 ^ d = 4 * 2 ^ (d - 2) := by
          have : d = 2 + (d - 2) := by omega
          conv_lhs => rw [this, pow_add]; norm_num
        have : 1 ≤ 2 ^ (d - 2) := Nat.one_le_pow _ _ (by omega)
        omega
  · rintro rfl
    refine ⟨tQ 2 (3 / 8), inR1_single (by norm_num) h38 1, ?_⟩
    have heq : asOp 2 (tQ 2 (1 / 2)) (tQ 2 (3 / 8)) =
        tQ 2 (1 / 4) * (tQ 2 (1 / 2) + tQ 2 (5 / 8)) := by
      unfold asOp
      rw [sub_eq_add_neg, hneg2, HahnSeries.single_pow, nsmul_eq_mul, one_pow,
        HahnSeries.single_mul_single, one_mul, mul_add, HahnSeries.single_mul_single,
        HahnSeries.single_mul_single, one_mul]
      congr 1
      · congr 1; norm_num
      · congr 1; norm_num
    rw [heq]; exact truncEq_refl _

end R1HeisenbergThreeStepAndVal

end MVLean.Research.LaurentDecidability.HeisenbergPerfectR1
