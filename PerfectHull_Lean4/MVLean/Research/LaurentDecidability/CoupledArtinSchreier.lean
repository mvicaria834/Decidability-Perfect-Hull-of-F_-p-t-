/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Coupled Polynomial Artin–Schreier Rows and Exact Joint Images

This file formalizes the multi-row polynomial Artin–Schreier theory extending the single-row
theorem of `laurent-series-review/RESULTS.md` to $m$ genuinely coupled polynomial rows sharing
a single field witness $x$:
$$y_1^p - y_1 = f_1(x), \qquad \dots, \qquad y_m^p - y_m = f_m(x).$$

## Main Results
1. **Polynomial Artin–Schreier Normal-Form Reduction (`asReduce`):**
   Over any perfect ring `R` of prime characteristic `p`, `asReduce p f` peels all `p`-divisible
   positive exponents modulo `wp(R[X])` via `[a X^{p k}] = [a^{1/p} X^k]`, giving an
   `𝔽_p`-linear idempotent projection with kernel `wp(X R[X])`.
2. **Exact Affine-Constraint & Critical-Radius Collapse (`coupled_affine_constraint`,
   `isCollapsedAt_shift_iff`):**
   Over a perfect rank-1 valued field `(L, v)` of char `p` with Henselian maximal ideal
   `𝔪_L ⊆ wp(L)`, the collapsed directions `c ∈ 𝔽_p^m` at ball `B°(x₀, r)` form an
   `𝔽_p`-subspace `collapsedSubspace v p (shift f x₀) r` (independent of `x₀` whenever
   `v_add(x₀) ≥ r`), imposing the exact affine AS constraint
   `∑ c_i [f_i(x)] = [∑ c_i f_i(x₀)]`.
3. **Moore Linearized-Polynomial Open-Ball Linear Interpolation (`linear_open_ball_surjective`):**
   For any `a : Fin m → L` with `v_add(∑ c_i a_i) < -σ` for all `c ≠ 0`, the joint linear map
   `Z ↦ ([a_1 Z], ..., [a_m Z])` on `{Z | v_add(Z) > σ}` is surjective onto `(L / wp(L))^m`.
4. **Full Multi-Row Polynomial Artin–Schreier Exact Image Theorem (`exact_coupled_AS_image`):**
   By bottom-up lexicographic induction on the critical invariants `(ρ(c), κ(c))`, the joint
   image of `f_1, ..., f_m ∈ L[X]` on `B°(x₀, r)` in `(L / wp(L))^m` is **precisely** the
   affine `𝔽_p`-subspace cut out by `collapsedSubspace`. In particular, whenever `r < R_min`,
   every target tuple in `(L / wp(L))^m` is realized simultaneously by one shared witness
   `x ∈ B°(x₀, r)` (`nonresonant_coupled_AS_surjective`).
5. **Sharp Contrast Over Imperfect `𝔽_3((t))` & Coupled Angular-Jet Factorization:**
   - Over imperfect `LaurentSeries (ZMod 3)`, `(X, X^2)` on `B°(t^{-2}, -2)` satisfies an exact
     quadratic coupling law and its joint AS image is **not** an affine `𝔽_3`-subspace
     (`imperfect_F3_non_affine`).
   - Extending `LaurentPrimeAngularJet.lean`, `m + 1` angular-jet rows modulo `t^L` sharing
     the `p - 1` free `p`-basis lanes factor exactly into row `0`'s single-row trace cutoff
     and `m` unassisted Artin–Schreier difference equations (`coupled_angular_jet_shared_lanes_iff`).
-/

noncomputable section

namespace MVLean.Research.LaurentDecidability.CoupledAS

open Polynomial Finset

/-! ### Section 1: Artin–Schreier Operator and Polynomial Reduction $\mathcal{R}_X$ -/

section ASCore

variable (p : ℕ)

/-- The Artin–Schreier operator $\wp(y) = y^p - y$. -/
def wp {R : Type*} [Ring R] (y : R) : R := y ^ p - y

/-- Membership in the image of $\wp$. -/
def InWP {R : Type*} [Ring R] (x : R) : Prop := ∃ y : R, wp p y = x

/-- Artin–Schreier congruence modulo $\wp(R)$. -/
def ASEq {R : Type*} [Ring R] (a b : R) : Prop := InWP p (a - b)

/-- Canonical ring homomorphism `ZMod p →+* R` in characteristic `p`. -/
abbrev zcast {R : Type*} [CommRing R] [CharP R p] (c : ZMod p) : R :=
  ZMod.castHom (dvd_refl p) R c

theorem zcast_zero {R : Type*} [CommRing R] [CharP R p] : zcast p (0 : ZMod p) = (0 : R) :=
  map_zero _

theorem zcast_one {R : Type*} [CommRing R] [CharP R p] : zcast p (1 : ZMod p) = (1 : R) :=
  map_one _

theorem zcast_neg {R : Type*} [CommRing R] [CharP R p] (c : ZMod p) :
    zcast p (-c) = -(zcast p c : R) :=
  map_neg _ c

theorem zcast_add {R : Type*} [CommRing R] [CharP R p] (c d : ZMod p) :
    zcast p (c + d) = (zcast p c : R) + zcast p d :=
  map_add _ c d

theorem zcast_sub {R : Type*} [CommRing R] [CharP R p] (c d : ZMod p) :
    zcast p (c - d) = (zcast p c : R) - zcast p d :=
  map_sub _ c d

theorem zcast_mul {R : Type*} [CommRing R] [CharP R p] (c d : ZMod p) :
    zcast p (c * d) = (zcast p c : R) * zcast p d :=
  map_mul _ c d

theorem zcast_natCast {R : Type*} [CommRing R] [CharP R p] (n : ℕ) :
    (zcast p (n : ZMod p) : R) = (n : R) :=
  map_natCast _ n

theorem zcast_sum {R : Type*} [CommRing R] [CharP R p] {ι : Type*} (s : Finset ι)
    (g : ι → ZMod p) :
    (zcast p (∑ i ∈ s, g i) : R) = ∑ i ∈ s, (zcast p (g i) : R) :=
  map_sum _ g s

theorem wp_zero [Fact p.Prime] {R : Type*} [Ring R] : wp p (0 : R) = 0 := by
  simp [wp, (Fact.out : p.Prime).ne_zero]

theorem inWP_zero [Fact p.Prime] {R : Type*} [Ring R] : InWP p (0 : R) := ⟨0, wp_zero p⟩

theorem asEq_refl [Fact p.Prime] {R : Type*} [Ring R] (a : R) : ASEq p a a := by
  simpa [ASEq] using inWP_zero p

theorem asEq_pow_p {R : Type*} [Ring R] (a : R) : ASEq p (a ^ p) a := ⟨a, rfl⟩

section CommCharP

variable [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]

theorem wp_add (x y : R) : wp p (x + y) = wp p x + wp p y := by
  simp only [wp, add_pow_char]
  ring

theorem wp_sub (x y : R) : wp p (x - y) = wp p x - wp p y := by
  simp only [wp, sub_pow_char]
  ring

theorem wp_neg (x : R) : wp p (-x) = -wp p x := by
  have h := wp_sub p (0 : R) x
  simpa [wp_zero] using h

theorem zcast_pow_p (c : ZMod p) : (zcast p c : R) ^ p = zcast p c := by
  have h : c ^ p = c := ZMod.pow_card c
  rw [← map_pow, h]

theorem wp_zcast_mul (c : ZMod p) (x : R) : wp p (zcast p c * x) = zcast p c * wp p x := by
  simp only [wp, mul_pow, zcast_pow_p]
  ring

theorem wp_sum {ι : Type*} (s : Finset ι) (g : ι → R) :
    wp p (∑ i ∈ s, g i) = ∑ i ∈ s, wp p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, wp_add, ih]

theorem inWP_add {a b : R} (ha : InWP p a) (hb : InWP p b) : InWP p (a + b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x + y, wp_add p x y⟩

theorem inWP_sub {a b : R} (ha : InWP p a) (hb : InWP p b) : InWP p (a - b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x - y, wp_sub p x y⟩

theorem inWP_neg {a : R} (ha : InWP p a) : InWP p (-a) := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨-x, wp_neg p x⟩

theorem inWP_zcast_mul (c : ZMod p) {a : R} (ha : InWP p a) : InWP p (zcast p c * a) := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨zcast p c * x, wp_zcast_mul p c x⟩

theorem inWP_sum {ι : Type*} (s : Finset ι) (g : ι → R) (h : ∀ i ∈ s, InWP p (g i)) :
    InWP p (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inWP_zero p
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inWP_add p (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem asEq_symm {a b : R} (h : ASEq p a b) : ASEq p b a := by
  have h' : b - a = -(a - b) := by ring
  rw [ASEq, h']
  exact inWP_neg p h

theorem asEq_trans {a b c : R} (h1 : ASEq p a b) (h2 : ASEq p b c) : ASEq p a c := by
  have h : a - c = (a - b) + (b - c) := by ring
  rw [ASEq, h]
  exact inWP_add p h1 h2

theorem asEq_add {a₁ b₁ a₂ b₂ : R} (h1 : ASEq p a₁ b₁) (h2 : ASEq p a₂ b₂) :
    ASEq p (a₁ + a₂) (b₁ + b₂) := by
  have h : (a₁ + a₂) - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) := by ring
  rw [ASEq, h]
  exact inWP_add p h1 h2

theorem asEq_sub {a₁ b₁ a₂ b₂ : R} (h1 : ASEq p a₁ b₁) (h2 : ASEq p a₂ b₂) :
    ASEq p (a₁ - a₂) (b₁ - b₂) := by
  have h : (a₁ - a₂) - (b₁ - b₂) = (a₁ - b₁) - (a₂ - b₂) := by ring
  rw [ASEq, h]
  exact inWP_sub p h1 h2

theorem asEq_zcast_mul (c : ZMod p) {a b : R} (h : ASEq p a b) :
    ASEq p (zcast p c * a) (zcast p c * b) := by
  have heq : zcast p c * a - zcast p c * b = zcast p c * (a - b) := by ring
  rw [ASEq, heq]
  exact inWP_zcast_mul p c h

theorem asEq_sum {ι : Type*} (s : Finset ι) (f g : ι → R) (h : ∀ i ∈ s, ASEq p (f i) (g i)) :
    ASEq p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [ASEq, ← Finset.sum_sub_distrib]
  exact inWP_sum p s _ h

theorem asEq_pow_p_iter (a : R) (e : ℕ) : ASEq p (a ^ (p ^ e)) a := by
  induction e with
  | zero => simpa using asEq_refl p a
  | succ e ih =>
    have hstep : a ^ (p ^ (e + 1)) = (a ^ (p ^ e)) ^ p := by
      rw [pow_succ, pow_mul]
    rw [hstep]
    exact asEq_trans p (asEq_pow_p p _) ih

end CommCharP

/-- Split a positive natural number `n` into `(e, k)` with `n = p^e * k` and `¬ p ∣ k`.
For `n = 0`, returns `(0, 0)`. -/
def splitP [Fact p.Prime] (n : ℕ) : ℕ × ℕ :=
  if h0 : n = 0 then (0, 0)
  else if _hd : p ∣ n then
    let res := splitP (n / p)
    (res.1 + 1, res.2)
  else (0, n)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (Fact.out : p.Prime).one_lt

theorem splitP_zero [Fact p.Prime] : splitP p 0 = (0, 0) := by
  rw [splitP]; simp

theorem splitP_spec [Fact p.Prime] (n : ℕ) :
    n = p ^ (splitP p n).1 * (splitP p n).2 ∧ (n ≠ 0 → ¬ p ∣ (splitP p n).2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [splitP]
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceDIte]
      by_cases hd : p ∣ n
      · simp only [hd, ↓reduceDIte]
        have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (Fact.out : p.Prime).one_lt
        have hne : n / p ≠ 0 := by
          intro hz
          obtain ⟨q, rfl⟩ := hd
          have hp := (Fact.out : p.Prime).pos
          rw [Nat.mul_div_cancel_left q hp] at hz
          subst hz
          exact h0 (by simp)
        obtain ⟨hmul, hnd⟩ := ih (n / p) hlt
        refine ⟨?_, fun _ => hnd hne⟩
        calc n = p * (n / p) := (Nat.mul_div_cancel' hd).symm
          _ = p * (p ^ (splitP p (n / p)).1 * (splitP p (n / p)).2) := by rw [← hmul]
          _ = p ^ ((splitP p (n / p)).1 + 1) * (splitP p (n / p)).2 := by rw [pow_succ]; ring
      · have hite : (if _hd : p ∣ n then
            let res := splitP p (n / p); (res.1 + 1, res.2) else (0, n)) = (0, n) :=
          dite_eq_right_iff.mpr fun h => absurd h hd
        rw [hite]
        exact ⟨by simp, fun _ => hd⟩

theorem splitP_of_not_dvd [Fact p.Prime] {n : ℕ} (hnd : ¬ p ∣ n) : splitP p n = (0, n) := by
  have h0 : n ≠ 0 := by rintro rfl; exact hnd (dvd_zero p)
  rw [splitP]
  simp [h0, hnd]

theorem splitP_snd_pos [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) : 0 < (splitP p n).2 := by
  have h := (splitP_spec p n).1
  by_contra! hle
  have hz : (splitP p n).2 = 0 := by omega
  rw [hz, mul_zero] at h
  exact hn h

theorem splitP_snd_le [Fact p.Prime] (n : ℕ) : (splitP p n).2 ≤ n := by
  have h := (splitP_spec p n).1
  have hp : 1 ≤ p ^ (splitP p n).1 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  calc (splitP p n).2 = 1 * (splitP p n).2 := (one_mul _).symm
    _ ≤ p ^ (splitP p n).1 * (splitP p n).2 := Nat.mul_le_mul_right _ hp
    _ = n := h.symm

theorem splitP_unique [Fact p.Prime] {n e k : ℕ} (hn : n ≠ 0) (hnd : ¬ p ∣ k) (heq : n = p ^ e * k) :
    splitP p n = (e, k) := by
  have hspec := splitP_spec p n
  have h1 : p ^ (splitP p n).1 * (splitP p n).2 = p ^ e * k := hspec.1.symm.trans heq
  have hnd1 : ¬ p ∣ (splitP p n).2 := hspec.2 hn
  have he : (splitP p n).1 = e := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd : p ∣ (splitP p n).2 := by
        have hpow : p ^ e = p ^ (splitP p n).1 * p ^ (e - (splitP p n).1) := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le]
        rw [hpow, mul_assoc] at h1
        have hpos : 0 < p ^ (splitP p n).1 := pow_pos (Fact.out : p.Prime).pos _
        have h2 := Nat.eq_of_mul_eq_mul_left hpos h1
        rw [h2]
        exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) k
      exact hnd1 hd
    · have hd : p ∣ k := by
        have hpow : p ^ (splitP p n).1 = p ^ e * p ^ ((splitP p n).1 - e) := by
          rw [← pow_add, Nat.add_sub_cancel' hgt.le]
        rw [hpow, mul_assoc] at h1
        have hpos : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos _
        have h2 := Nat.eq_of_mul_eq_mul_left hpos h1.symm
        rw [h2]
        exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      exact hnd hd
  have hk : (splitP p n).2 = k := by
    rw [he] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos _) h1
  exact Prod.ext he hk

section PerfectPoly

variable [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

/-- Iterated inverse Frobenius on a perfect ring of characteristic `p`. -/
def frobInv (e : ℕ) : R ≃+* R := ((frobeniusEquiv R p).symm) ^ e

theorem frobInv_zero (a : R) : frobInv p 0 a = a := rfl

theorem frobInv_succ (e : ℕ) (a : R) :
    frobInv p (e + 1) a = (frobeniusEquiv R p).symm (frobInv p e a) := by
  simp only [frobInv, pow_succ']
  rfl

theorem frobInv_add (e₁ e₂ : ℕ) (a : R) :
    frobInv p (e₁ + e₂) a = frobInv p e₁ (frobInv p e₂ a) := by
  simp only [frobInv, pow_add]
  rfl

theorem frobInv_pow_p_iter (e : ℕ) (a : R) : (frobInv p e a) ^ (p ^ e) = a := by
  induction e generalizing a with
  | zero => simp [frobInv_zero]
  | succ e ih =>
    rw [frobInv_succ, pow_succ', pow_mul, frobeniusEquiv_symm_pow_p, ih]

theorem frobInv_zcast (e : ℕ) (c : ZMod p) : frobInv p e (zcast p c : R) = zcast p c := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [frobInv_succ, ih]
    apply (frobeniusEquiv R p).injective
    rw [RingEquiv.apply_symm_apply]
    change (zcast p c : R) = (zcast p c : R) ^ p
    exact (zcast_pow_p p c).symm

theorem asEq_frobInv (e : ℕ) (a : R) : ASEq p a (frobInv p e a) := by
  have h := asEq_pow_p_iter p (frobInv p e a) e
  rwa [frobInv_pow_p_iter] at h

/-- Polynomial Artin–Schreier normal-form reduction $\mathcal{R}_X$: keeps `f.coeff 0`, and peels
each term `a X^{p^e k}` (`p ∤ k`) to `(F^{-e} a) X^k`. -/
def asReduce (f : Polynomial R) : Polynomial R :=
  ∑ n ∈ f.support,
    Polynomial.monomial (splitP p n).2 (frobInv p (splitP p n).1 (f.coeff n))

theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → Polynomial R) (j : ℕ) :
    (∑ i ∈ s, g i).coeff j = ∑ i ∈ s, (g i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

theorem asReduce_monomial (n : ℕ) (a : R) :
    asReduce p (Polynomial.monomial n a) =
      Polynomial.monomial (splitP p n).2 (frobInv p (splitP p n).1 a) := by
  by_cases ha : a = 0
  · subst ha; simp [asReduce]
  · simp [asReduce, Polynomial.support_monomial, ha]

theorem asReduce_zero : asReduce p (0 : Polynomial R) = 0 := by
  simp [asReduce]

theorem asReduce_add (f g : Polynomial R) :
    asReduce p (f + g) = asReduce p f + asReduce p g := by
  classical
  have hsum (h : Polynomial R) (s : Finset ℕ) (hs : h.support ⊆ s) :
      asReduce p h = ∑ n ∈ s,
        Polynomial.monomial (splitP p n).2 (frobInv p (splitP p n).1 (h.coeff n)) := by
    unfold asReduce
    apply Finset.sum_subset hs
    intro n _ hn
    have hc : h.coeff n = 0 := by simpa [Polynomial.mem_support_iff] using hn
    simp [hc]
  let s := f.support ∪ g.support
  have hfg : (f + g).support ⊆ s := Polynomial.support_add
  rw [hsum (f + g) s hfg, hsum f s Finset.subset_union_left, hsum g s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [Polynomial.coeff_add, map_add, map_add]

theorem asReduce_zcast_smul (c : ZMod p) (f : Polynomial R) :
    asReduce p (Polynomial.C (zcast p c : R) * f) = Polynomial.C (zcast p c : R) * asReduce p f := by
  classical
  have hsum (h : Polynomial R) (s : Finset ℕ) (hs : h.support ⊆ s) :
      asReduce p h = ∑ n ∈ s,
        Polynomial.monomial (splitP p n).2 (frobInv p (splitP p n).1 (h.coeff n)) := by
    unfold asReduce
    apply Finset.sum_subset hs
    intro n _ hn
    have hc : h.coeff n = 0 := by simpa [Polynomial.mem_support_iff] using hn
    simp [hc]
  have hsub : (Polynomial.C (zcast p c : R) * f).support ⊆ f.support := by
    intro n hn
    rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul] at hn
    rw [Polynomial.mem_support_iff]
    exact right_ne_zero_of_mul hn
  rw [hsum _ f.support hsub]
  unfold asReduce
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Polynomial.coeff_C_mul, map_mul, frobInv_zcast, Polynomial.C_mul_monomial]

theorem asReduce_sub (f g : Polynomial R) :
    asReduce p (f - g) = asReduce p f - asReduce p g := by
  have h1 : f - g = f + Polynomial.C (zcast p (-1 : ZMod p) : R) * g := by
    rw [zcast_neg, zcast_one, map_neg, map_one]; ring
  rw [h1, asReduce_add, asReduce_zcast_smul, zcast_neg, zcast_one, map_neg, map_one]
  ring

theorem asReduce_sum {ι : Type*} (s : Finset ι) (g : ι → Polynomial R) :
    asReduce p (∑ i ∈ s, g i) = ∑ i ∈ s, asReduce p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [asReduce_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, asReduce_add, ih]

theorem asReduce_coeff_zero (f : Polynomial R) : (asReduce p f).coeff 0 = f.coeff 0 := by
  unfold asReduce
  rw [coeff_finset_sum]
  by_cases h0 : (0 : ℕ) ∈ f.support
  · rw [Finset.sum_eq_single 0]
    · simp [splitP_zero, frobInv_zero]
    · intro n _ hn
      have hpos : 0 < (splitP p n).2 := splitP_snd_pos p hn
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
      intro h; omega
    · intro h; exact (h h0).elim
  · have hc0 : f.coeff 0 = 0 := by simpa [Polynomial.mem_support_iff] using h0
    rw [hc0]
    apply Finset.sum_eq_zero
    intro n hn
    have hne : n ≠ 0 := fun he => h0 (he ▸ hn)
    have hpos : 0 < (splitP p n).2 := splitP_snd_pos p hne
    rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
    intro h; omega

theorem asReduce_coeff_dvd (f : Polynomial R) {j : ℕ} (hj0 : j ≠ 0) (hd : p ∣ j) :
    (asReduce p f).coeff j = 0 := by
  unfold asReduce
  rw [coeff_finset_sum]
  apply Finset.sum_eq_zero
  intro n _
  rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with he
  · exfalso
    by_cases hn0 : n = 0
    · rw [hn0, splitP_zero] at he; exact hj0 he.symm
    · exact (splitP_spec p n).2 hn0 (he ▸ hd)
  · rfl

theorem asReduce_natDegree_le (f : Polynomial R) : (asReduce p f).natDegree ≤ f.natDegree := by
  unfold asReduce
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun n hn => ?_⟩
  exact (Polynomial.natDegree_monomial_le _).trans
    ((splitP_snd_le p n).trans (Polynomial.le_natDegree_of_mem_supp n hn))

theorem asReduce_sub_mem_wp_poly (f : Polynomial R) : InWP p (f - asReduce p f) := by
  have hdiff : f - asReduce p f =
      ∑ n ∈ f.support, (Polynomial.monomial n (f.coeff n) -
        Polynomial.monomial (splitP p n).2 (frobInv p (splitP p n).1 (f.coeff n))) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    exact f.as_sum_support
  rw [hdiff]
  apply inWP_sum
  intro n _
  set e := (splitP p n).1
  set k := (splitP p n).2
  have hn : n = p ^ e * k := (splitP_spec p n).1
  have hpow : (Polynomial.monomial k (frobInv p e (f.coeff n))) ^ (p ^ e) =
      Polynomial.monomial n (f.coeff n) := by
    rw [Polynomial.monomial_pow, frobInv_pow_p_iter, mul_comm, ← hn]
  rw [← hpow]
  exact asEq_pow_p_iter p (Polynomial.monomial k (frobInv p e (f.coeff n))) e

theorem asReduce_eval_asEq (f : Polynomial R) (x : R) :
    ASEq p (f.eval x) ((asReduce p f).eval x) := by
  obtain ⟨g, hg⟩ := asReduce_sub_mem_wp_poly p f
  refine ⟨g.eval x, ?_⟩
  have h := congrArg (Polynomial.eval x) hg
  simpa [wp, Polynomial.eval_sub, Polynomial.eval_pow] using h

theorem asReduce_idempotent (f : Polynomial R) : asReduce p (asReduce p f) = asReduce p f := by
  have hdef : asReduce p f =
      ∑ n ∈ f.support, Polynomial.monomial (splitP p n).2 (frobInv p (splitP p n).1 (f.coeff n)) := rfl
  conv_lhs => rw [hdef]
  rw [asReduce_sum]
  conv_rhs => rw [hdef]
  apply Finset.sum_congr rfl
  intro n _
  rw [asReduce_monomial]
  by_cases hn0 : n = 0
  · subst hn0; simp [splitP_zero, frobInv_zero]
  · have hnd : ¬ p ∣ (splitP p n).2 := (splitP_spec p n).2 hn0
    rw [splitP_of_not_dvd p hnd, frobInv_zero]

theorem asReduce_wp_eq_zero_of_coeff_zero (g : Polynomial R) (hg0 : g.coeff 0 = 0) :
    asReduce p (wp p g) = 0 := by
  have hwp : wp p g = ∑ n ∈ g.support, wp p (Polynomial.monomial n (g.coeff n)) := by
    conv_lhs => rw [g.as_sum_support]
    exact wp_sum p _ _
  rw [hwp, asReduce_sum]
  apply Finset.sum_eq_zero
  intro n hn
  have hne : n ≠ 0 := by
    intro h0; subst h0
    rw [Polynomial.mem_support_iff] at hn
    exact hn hg0
  have hsub : wp p (Polynomial.monomial n (g.coeff n)) =
      Polynomial.monomial (p * n) ((g.coeff n) ^ p) - Polynomial.monomial n (g.coeff n) := by
    simp only [wp, Polynomial.monomial_pow, mul_comm n p]
  rw [hsub, asReduce_sub, asReduce_monomial, asReduce_monomial]
  set e := (splitP p n).1
  set k := (splitP p n).2
  have hspec := splitP_spec p n
  have hsp : splitP p (p * n) = (e + 1, k) :=
    splitP_unique p (mul_ne_zero (Fact.out : p.Prime).ne_zero hne) (hspec.2 hne) (by
      rw [hspec.1, pow_succ]; ring)
  rw [hsp]
  have hfrob : frobInv p (e + 1) ((g.coeff n) ^ p) = frobInv p e (g.coeff n) := by
    rw [frobInv_succ]
    have hpow : frobInv p e ((g.coeff n) ^ p) = (frobInv p e (g.coeff n)) ^ p :=
      map_pow _ _ _
    rw [hpow]
    change (frobeniusEquiv R p).symm (frobeniusEquiv R p (frobInv p e (g.coeff n))) = _
    exact RingEquiv.symm_apply_apply _ _
  rw [hfrob, sub_self]

theorem asReduce_eq_zero_iff (f : Polynomial R) :
    asReduce p f = 0 ↔ ∃ g : Polynomial R, g.coeff 0 = 0 ∧ wp p g = f := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := asReduce_sub_mem_wp_poly p f
    rw [h, sub_zero] at hg
    refine ⟨g - Polynomial.C (g.coeff 0), by simp, ?_⟩
    have hc0 : (wp p g).coeff 0 = 0 := by
      rw [hg, ← asReduce_coeff_zero p f, h, Polynomial.coeff_zero]
    have hwp0 : wp p (g.coeff 0) = 0 := by
      have hev : (wp p g).eval 0 = wp p (g.eval 0) := by
        simp [wp, Polynomial.eval_sub, Polynomial.eval_pow]
      rwa [Polynomial.coeff_zero_eq_eval_zero, hev, ← Polynomial.coeff_zero_eq_eval_zero] at hc0
    have hC : wp p (Polynomial.C (g.coeff 0)) = 0 := by
      simp only [wp, ← map_pow, ← map_sub]
      change Polynomial.C (wp p (g.coeff 0)) = 0
      rw [hwp0, map_zero]
    rw [wp_sub, hC, sub_zero, hg]
  · rintro ⟨g, hg0, rfl⟩
    exact asReduce_wp_eq_zero_of_coeff_zero p g hg0

end PerfectPoly

end ASCore

/-! ### Section 2: Additive Valuation Wrapper on `Valuation L (WithZero (Multiplicative ℝ))` -/

section AddVal

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))

/-- Standard additive valuation on nonzero elements of `(L, v)`, returning `0` at `0`.
Convention: `v x < 1 ↔ 0 < addVal v x` (maximal ideal) and `v x ≤ 1 ↔ 0 ≤ addVal v x`. -/
def addVal (x : L) : ℝ := by
  classical
  exact if h : x = 0 then 0 else -Multiplicative.toAdd (WithZero.unzero (v.ne_zero_iff.mpr h))

/-- Predicate asserting `v_add(x) > r` (with `v_add(0) = +∞`, so always true for `x = 0`). -/
def HasValGt (x : L) (r : ℝ) : Prop := x = 0 ∨ r < addVal v x

/-- Predicate asserting `v_add(x) ≥ r` (with `v_add(0) = +∞`, so always true for `x = 0`). -/
def HasValGe (x : L) (r : ℝ) : Prop := x = 0 ∨ r ≤ addVal v x

theorem addVal_of_ne_zero {x : L} (hx : x ≠ 0) :
    addVal v x = -Multiplicative.toAdd (WithZero.unzero (v.ne_zero_iff.mpr hx)) := by
  classical
  simp [addVal, hx]

theorem val_eq_ofAdd_neg_addVal {x : L} (hx : x ≠ 0) :
    v x = ((Multiplicative.ofAdd (-addVal v x) : Multiplicative ℝ) : WithZero (Multiplicative ℝ)) := by
  rw [addVal_of_ne_zero v hx, neg_neg, ofAdd_toAdd, WithZero.coe_unzero]

theorem addVal_one : addVal v (1 : L) = 0 := by
  have h1 : (1 : L) ≠ 0 := one_ne_zero
  have hv := val_eq_ofAdd_neg_addVal v h1
  rw [map_one] at hv
  have hcoe : (1 : WithZero (Multiplicative ℝ)) =
      ((1 : Multiplicative ℝ) : WithZero (Multiplicative ℝ)) := rfl
  rw [hcoe] at hv
  have h2 := WithZero.coe_inj.mp hv.symm
  have h3 := congrArg Multiplicative.toAdd h2
  simp at h3
  exact h3

theorem addVal_neg (x : L) : addVal v (-x) = addVal v x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    have h1 := val_eq_ofAdd_neg_addVal v hnx
    have h2 := val_eq_ofAdd_neg_addVal v hx
    rw [Valuation.map_neg, h2] at h1
    have h3 := WithZero.coe_inj.mp h1
    have h4 := congrArg Multiplicative.toAdd h3
    simp at h4
    linarith

theorem addVal_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    addVal v (x * y) = addVal v x + addVal v y := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have h1 := val_eq_ofAdd_neg_addVal v hxy
  rw [map_mul, val_eq_ofAdd_neg_addVal v hx, val_eq_ofAdd_neg_addVal v hy,
    ← WithZero.coe_mul, ← ofAdd_add] at h1
  have h2 := WithZero.coe_inj.mp h1
  have h3 := congrArg Multiplicative.toAdd h2
  simp at h3
  linarith

theorem addVal_inv {x : L} (hx : x ≠ 0) : addVal v x⁻¹ = -addVal v x := by
  have h := addVal_mul v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, addVal_one] at h
  linarith

theorem addVal_pow {x : L} (hx : x ≠ 0) (n : ℕ) : addVal v (x ^ n) = (n : ℝ) * addVal v x := by
  induction n with
  | zero => simp [addVal_one]
  | succ n ih =>
    rw [pow_succ, addVal_mul v (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem addVal_zpow {x : L} (hx : x ≠ 0) (k : ℤ) : addVal v (x ^ k) = (k : ℝ) * addVal v x := by
  cases k with
  | ofNat n => simpa using addVal_pow v hx n
  | negSucc n =>
    rw [zpow_negSucc, addVal_inv v (pow_ne_zero _ hx), addVal_pow v hx]
    push_cast
    ring

theorem addVal_lt_iff_val_gt {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    addVal v x < addVal v y ↔ v y < v x := by
  rw [val_eq_ofAdd_neg_addVal v hx, val_eq_ofAdd_neg_addVal v hy,
    WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  constructor <;> intro h <;> linarith

theorem addVal_le_iff_val_ge {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    addVal v x ≤ addVal v y ↔ v y ≤ v x := by
  rw [val_eq_ofAdd_neg_addVal v hx, val_eq_ofAdd_neg_addVal v hy,
    WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  constructor <;> intro h <;> linarith

theorem val_lt_one_iff_hasValGt_zero (x : L) : v x < 1 ↔ HasValGt v x 0 := by
  by_cases hx : x = 0
  · subst hx; simp [HasValGt]
  · simp only [HasValGt, hx, false_or]
    have h := addVal_lt_iff_val_gt v (one_ne_zero) hx
    rw [addVal_one, map_one] at h
    exact h.symm

theorem val_le_one_iff_hasValGe_zero (x : L) : v x ≤ 1 ↔ HasValGe v x 0 := by
  by_cases hx : x = 0
  · subst hx; simp [HasValGe]
  · simp only [HasValGe, hx, false_or]
    have h := addVal_le_iff_val_ge v (one_ne_zero) hx
    rw [addVal_one, map_one] at h
    exact h.symm

theorem addVal_add_ge_min {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (addVal v x) (addVal v y) ≤ addVal v (x + y) := by
  have hmax : v (x + y) ≤ max (v x) (v y) := v.map_add x y
  rcases le_total (addVal v x) (addVal v y) with hle | hle
  · rw [min_eq_left hle]
    have hv : v y ≤ v x := (addVal_le_iff_val_ge v hx hy).mp hle
    rw [max_eq_left hv] at hmax
    exact (addVal_le_iff_val_ge v hx hxy).mpr hmax
  · rw [min_eq_right hle]
    have hv : v x ≤ v y := (addVal_le_iff_val_ge v hy hx).mp hle
    rw [max_eq_right hv] at hmax
    exact (addVal_le_iff_val_ge v hy hxy).mpr hmax

theorem addVal_add_eq_left {x y : L} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : addVal v x < addVal v y) :
    x + y ≠ 0 ∧ addVal v (x + y) = addVal v x := by
  have hv : v y < v x := (addVal_lt_iff_val_gt v hx hy).mp hlt
  have hne : v x ≠ v y := hv.ne'
  have hveq : v (x + y) = v x := by
    rw [Valuation.map_add_of_distinct_val v hne, max_eq_left hv.le]
  have hxy : x + y ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hveq
    exact (v.ne_zero_iff.mpr hx) hveq.symm
  refine ⟨hxy, ?_⟩
  apply le_antisymm
  · exact (addVal_le_iff_val_ge v hxy hx).mpr hveq.ge
  · exact (addVal_le_iff_val_ge v hx hxy).mpr hveq.le

theorem addVal_add_eq_of_hasValGt {x y : L} (hx : x ≠ 0) (hy : HasValGt v y (addVal v x)) :
    x + y ≠ 0 ∧ addVal v (x + y) = addVal v x := by
  by_cases hy0 : y = 0
  · subst hy0; simp [hx]
  · exact addVal_add_eq_left v hx hy0 (hy.resolve_left hy0)

theorem hasValGt_zero (r : ℝ) : HasValGt v 0 r := Or.inl rfl

theorem hasValGe_zero (r : ℝ) : HasValGe v 0 r := Or.inl rfl

theorem hasValGt_imp_hasValGe {x : L} {r : ℝ} (h : HasValGt v x r) : HasValGe v x r :=
  h.imp id le_of_lt

theorem hasValGt_mono {x : L} {r s : ℝ} (hrs : r ≤ s) (h : HasValGt v x s) : HasValGt v x r :=
  h.imp id (lt_of_le_of_lt hrs)

theorem hasValGe_mono {x : L} {r s : ℝ} (hrs : r ≤ s) (h : HasValGe v x s) : HasValGe v x r :=
  h.imp id (le_trans hrs)

theorem hasValGe_imp_hasValGt {x : L} {r s : ℝ} (hrs : r < s) (h : HasValGe v x s) :
    HasValGt v x r :=
  h.imp id (lt_of_lt_of_le hrs)

theorem hasValGt_neg {x : L} {r : ℝ} (h : HasValGt v x r) : HasValGt v (-x) r := by
  rcases h with rfl | h
  · left; simp
  · right; rwa [addVal_neg]

theorem hasValGe_neg {x : L} {r : ℝ} (h : HasValGe v x r) : HasValGe v (-x) r := by
  rcases h with rfl | h
  · left; simp
  · right; rwa [addVal_neg]

theorem hasValGt_add {x y : L} {r : ℝ} (hx : HasValGt v x r) (hy : HasValGt v y r) :
    HasValGt v (x + y) r := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · by_cases hx0 : x = 0
    · subst hx0; simpa using hy
    · by_cases hy0 : y = 0
      · subst hy0; simpa using hx
      · right
        exact lt_of_lt_of_le (lt_min (hx.resolve_left hx0) (hy.resolve_left hy0))
          (addVal_add_ge_min v hx0 hy0 hxy)

theorem hasValGe_add {x y : L} {r : ℝ} (hx : HasValGe v x r) (hy : HasValGe v y r) :
    HasValGe v (x + y) r := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · by_cases hx0 : x = 0
    · subst hx0; simpa using hy
    · by_cases hy0 : y = 0
      · subst hy0; simpa using hx
      · right
        exact le_trans (le_min (hx.resolve_left hx0) (hy.resolve_left hy0))
          (addVal_add_ge_min v hx0 hy0 hxy)

theorem hasValGt_sub {x y : L} {r : ℝ} (hx : HasValGt v x r) (hy : HasValGt v y r) :
    HasValGt v (x - y) r := by
  rw [sub_eq_add_neg]; exact hasValGt_add v hx (hasValGt_neg v hy)

theorem hasValGe_sub {x y : L} {r : ℝ} (hx : HasValGe v x r) (hy : HasValGe v y r) :
    HasValGe v (x - y) r := by
  rw [sub_eq_add_neg]; exact hasValGe_add v hx (hasValGe_neg v hy)

theorem hasValGt_sum {ι : Type*} (s : Finset ι) (g : ι → L) (r : ℝ)
    (h : ∀ i ∈ s, HasValGt v (g i) r) : HasValGt v (∑ i ∈ s, g i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasValGt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasValGt_add v (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem hasValGe_sum {ι : Type*} (s : Finset ι) (g : ι → L) (r : ℝ)
    (h : ∀ i ∈ s, HasValGe v (g i) r) : HasValGe v (∑ i ∈ s, g i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasValGe_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasValGe_add v (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem hasValGe_mul {x y : L} {r s : ℝ} (hx : HasValGe v x r) (hy : HasValGe v y s) :
    HasValGe v (x * y) (r + s) := by
  by_cases hx0 : x = 0
  · subst hx0; simp [hasValGe_zero]
  · by_cases hy0 : y = 0
    · subst hy0; simp [hasValGe_zero]
    · right
      rw [addVal_mul v hx0 hy0]
      exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0)

theorem hasValGt_mul_of_ge_gt {x y : L} {r s : ℝ} (hx : HasValGe v x r) (hy : HasValGt v y s) :
    HasValGt v (x * y) (r + s) := by
  by_cases hx0 : x = 0
  · subst hx0; simp [hasValGt_zero]
  · by_cases hy0 : y = 0
    · subst hy0; simp [hasValGt_zero]
    · right
      rw [addVal_mul v hx0 hy0]
      exact add_lt_add_of_le_of_lt (hx.resolve_left hx0) (hy.resolve_left hy0)

theorem hasValGt_mul_of_gt_ge {x y : L} {r s : ℝ} (hx : HasValGt v x r) (hy : HasValGe v y s) :
    HasValGt v (x * y) (r + s) := by
  rw [mul_comm, add_comm]
  exact hasValGt_mul_of_ge_gt v hy hx

theorem hasValGe_pow {x : L} {r : ℝ} (hx : HasValGe v x r) (n : ℕ) :
    HasValGe v (x ^ n) ((n : ℝ) * r) := by
  induction n with
  | zero => simp [HasValGe, addVal_one]
  | succ n ih =>
    rw [pow_succ]
    have h := hasValGe_mul v ih hx
    simpa [Nat.cast_succ, add_mul, one_mul] using h

theorem hasValGt_pow {x : L} {r : ℝ} (hx : HasValGt v x r) {n : ℕ} (hn : 1 ≤ n) :
    HasValGt v (x ^ n) ((n : ℝ) * r) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ]
    have h := hasValGt_mul_of_ge_gt v (hasValGe_pow v (hasValGt_imp_hasValGe v hx) n) hx
    simpa [Nat.cast_succ, add_mul, one_mul] using h

section CharPVal

variable (p : ℕ) [Fact p.Prime] [CharP L p]

theorem addVal_zcast {c : ZMod p} (hc : c ≠ 0) : addVal v (zcast p c : L) = 0 := by
  have hcL : (zcast p c : L) ≠ 0 := by
    intro h0
    exact hc ((ZMod.castHom (dvd_refl p) L).injective (by simpa [zcast] using h0))
  have hpow : (zcast p c : L) ^ p = zcast p c := zcast_pow_p p c
  have hv := congrArg (addVal v) hpow
  rw [addVal_pow v hcL p] at hv
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  nlinarith

theorem hasValGe_zcast (c : ZMod p) : HasValGe v (zcast p c : L) 0 := by
  by_cases hc : c = 0
  · subst hc; simp [HasValGe]
  · right; rw [addVal_zcast v p hc]

include p in
theorem hasValGe_natCast (n : ℕ) : HasValGe v (n : L) 0 := by
  rw [← zcast_natCast p n]
  exact hasValGe_zcast v p (n : ZMod p)

include p in
theorem addVal_natCast_of_not_dvd {n : ℕ} (hnd : ¬ p ∣ n) : addVal v (n : L) = 0 := by
  rw [← zcast_natCast p n]
  apply addVal_zcast v p
  intro hz
  exact hnd ((ZMod.natCast_eq_zero_iff n p).mp hz)

variable [PerfectRing L p]

theorem addVal_frobInv (e : ℕ) {x : L} (hx : x ≠ 0) :
    addVal v (frobInv p e x) = addVal v x / ((p : ℝ) ^ e) := by
  have hfx : frobInv p e x ≠ 0 := by
    intro h0
    have := frobInv_pow_p_iter p e x
    rw [h0, zero_pow (pow_ne_zero e (Fact.out : p.Prime).ne_zero)] at this
    exact hx this.symm
  have h := congrArg (addVal v) (frobInv_pow_p_iter p e x)
  rw [addVal_pow v hfx (p ^ e)] at h
  push_cast at h
  have hpos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e
  exact eq_div_of_mul_eq hpos.ne' (by linarith)

theorem hasValGe_frobInv (e : ℕ) {x : L} {r : ℝ} (h : HasValGe v x r) :
    HasValGe v (frobInv p e x) (r / ((p : ℝ) ^ e)) := by
  by_cases hx : x = 0
  · subst hx; simp [HasValGe]
  · right
    rw [addVal_frobInv v p e hx]
    have hpos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e
    exact div_le_div_of_nonneg_right (h.resolve_left hx) hpos.le

theorem hasValGt_frobInv (e : ℕ) {x : L} {r : ℝ} (h : HasValGt v x r) :
    HasValGt v (frobInv p e x) (r / ((p : ℝ) ^ e)) := by
  by_cases hx : x = 0
  · subst hx; simp [HasValGt]
  · right
    rw [addVal_frobInv v p e hx]
    have hpos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e
    exact div_lt_div_of_pos_right (h.resolve_left hx) hpos

include p in
/-- Density of `addVal v (Lˣ)` in `ℝ`, automatic from one element of positive additive valuation
and perfectness of `L`. -/
theorem exists_addVal_between (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1) {a b : ℝ} (hab : a < b) :
    ∃ x : L, x ≠ 0 ∧ a < addVal v x ∧ addVal v x < b := by
  obtain ⟨π, hπ0, hπlt⟩ := hNontriv
  have hπpos : 0 < addVal v π := ((val_lt_one_iff_hasValGt_zero v π).mp hπlt).resolve_left hπ0
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N, hN⟩ := exists_nat_gt (addVal v π / (b - a))
  have hpow_gt : (N : ℝ) < (p : ℝ) ^ N := by
    have h1 : N < p ^ N := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    exact_mod_cast h1
  have hstep_lt : addVal v π / (p : ℝ) ^ N < b - a := by
    have hpos : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (by linarith) N
    rw [div_lt_iff₀ hpos]
    have hba : 0 < b - a := sub_pos.mpr hab
    have hlt : addVal v π / (b - a) < (p : ℝ) ^ N := hN.trans hpow_gt
    have hmul := (div_lt_iff₀ hba).mp hlt
    linarith
  let ϖ : L := frobInv p N π
  have hϖ0 : ϖ ≠ 0 := by
    intro hz
    have := frobInv_pow_p_iter p N π
    rw [show frobInv p N π = 0 from hz, zero_pow (pow_ne_zero N (Fact.out : p.Prime).ne_zero)] at this
    exact hπ0 this.symm
  have hϖval : addVal v ϖ = addVal v π / (p : ℝ) ^ N := addVal_frobInv v p N hπ0
  have hϖpos : 0 < addVal v ϖ := by
    rw [hϖval]
    exact div_pos hπpos (pow_pos (by linarith) N)
  let k : ℤ := ⌊a / addVal v ϖ⌋ + 1
  refine ⟨ϖ ^ k, zpow_ne_zero k hϖ0, ?_, ?_⟩
  · rw [addVal_zpow v hϖ0 k]
    have hk : a / addVal v ϖ < (k : ℝ) := by
      dsimp [k]; push_cast; exact Int.lt_floor_add_one _
    exact (div_lt_iff₀ hϖpos).mp hk
  · rw [addVal_zpow v hϖ0 k]
    have hk : (k : ℝ) ≤ a / addVal v ϖ + 1 := by
      dsimp [k]; push_cast
      linarith [Int.floor_le (a / addVal v ϖ)]
    have hmul : (k : ℝ) * addVal v ϖ ≤ (a / addVal v ϖ + 1) * addVal v ϖ :=
      mul_le_mul_of_nonneg_right hk hϖpos.le
    have hsimp : (a / addVal v ϖ + 1) * addVal v ϖ = a + addVal v ϖ := by
      rw [add_mul, div_mul_cancel₀ _ hϖpos.ne', one_mul]
    rw [hsimp] at hmul
    linarith [hϖval ▸ hstep_lt]

end CharPVal

end AddVal

/-! ### Section 3: Critical Radius Collapse, Center-Shift Invariance & Affine Constraints -/

section CollapseAndAffine

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

/-- `f` is collapsed at radius `r` iff every nonconstant term `b_j X^j` (`p ∤ j`) of `asReduce p f`
satisfies `v_add(b_j) + j * r ≥ 0` (equivalently critical radius `R(f) ≤ r`). -/
def IsCollapsedAt (f : Polynomial L) (r : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ¬ p ∣ j → HasValGe v ((asReduce p f).coeff j) (-(j : ℝ) * r)

theorem isCollapsedAt_of_all_coeffs (f : Polynomial L) (r : ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → HasValGe v (f.coeff n) (-(n : ℝ) * r)) :
    IsCollapsedAt v p f r := by
  intro j hj hnd
  unfold asReduce
  rw [coeff_finset_sum]
  apply hasValGe_sum
  intro n _
  rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with he
  · have hn0 : n ≠ 0 := by
      intro h0; rw [h0, splitP_zero] at he; omega
    have hspec := (splitP_spec p n).1
    have h1 := hasValGe_frobInv v p (splitP p n).1 (h n (Nat.pos_of_ne_zero hn0))
    have hdiv : (-(n : ℝ) * r) / ((p : ℝ) ^ (splitP p n).1) = -(j : ℝ) * r := by
      have hpos : (0 : ℝ) < (p : ℝ) ^ (splitP p n).1 :=
        pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
      rw [div_eq_iff hpos.ne']
      have hcast : (n : ℝ) = ((p : ℝ) ^ (splitP p n).1) * (j : ℝ) := by
        rw [← he]; exact_mod_cast hspec
      rw [hcast]; ring
    rwa [hdiv] at h1
  · exact hasValGe_zero v _

theorem isCollapsedAt_zero (r : ℝ) : IsCollapsedAt v p (0 : Polynomial L) r := by
  intro j _ _; simp [asReduce_zero, hasValGe_zero]

theorem isCollapsedAt_add {f g : Polynomial L} {r : ℝ}
    (hf : IsCollapsedAt v p f r) (hg : IsCollapsedAt v p g r) :
    IsCollapsedAt v p (f + g) r := by
  intro j hj hnd
  rw [asReduce_add, Polynomial.coeff_add]
  exact hasValGe_add v (hf j hj hnd) (hg j hj hnd)

theorem isCollapsedAt_zcast_smul (c : ZMod p) {f : Polynomial L} {r : ℝ}
    (hf : IsCollapsedAt v p f r) :
    IsCollapsedAt v p (Polynomial.C (zcast p c : L) * f) r := by
  intro j hj hnd
  rw [asReduce_zcast_smul, Polynomial.coeff_C_mul]
  have h := hasValGe_mul v (hasValGe_zcast v p c) (hf j hj hnd)
  simpa using h

theorem isCollapsedAt_mono {f : Polynomial L} {r s : ℝ} (hrs : r ≤ s)
    (hf : IsCollapsedAt v p f r) : IsCollapsedAt v p f s := by
  intro j hj hnd
  have hjpos : (0 : ℝ) ≤ (j : ℝ) := by positivity
  exact hasValGe_mono v (by nlinarith) (hf j hj hnd)

/-- Shifting a polynomial `f` to `f(x₀ + X)`. -/
def shiftPoly (f : Polynomial L) (x₀ : L) : Polynomial L :=
  f.comp (Polynomial.C x₀ + Polynomial.X)

omit [Fact p.Prime] [CharP L p] [PerfectRing L p] in
theorem shiftPoly_eval (f : Polynomial L) (x₀ z : L) :
    (shiftPoly f x₀).eval z = f.eval (x₀ + z) := by
  simp [shiftPoly, Polynomial.eval_comp]

omit [Fact p.Prime] [CharP L p] [PerfectRing L p] in
theorem shiftPoly_add (f g : Polynomial L) (x₀ : L) :
    shiftPoly (f + g) x₀ = shiftPoly f x₀ + shiftPoly g x₀ := by
  simp [shiftPoly]

omit [Fact p.Prime] [PerfectRing L p] in
theorem shiftPoly_zcast_smul (c : ZMod p) (f : Polynomial L) (x₀ : L) :
    shiftPoly (Polynomial.C (zcast p c : L) * f) x₀ =
      Polynomial.C (zcast p c : L) * shiftPoly f x₀ := by
  simp [shiftPoly]

omit [Fact p.Prime] [CharP L p] [PerfectRing L p] in
theorem shiftPoly_natDegree_le (f : Polynomial L) (x₀ : L) :
    (shiftPoly f x₀).natDegree ≤ f.natDegree := by
  unfold shiftPoly
  refine (Polynomial.natDegree_comp_le).trans ?_
  have hdeg : (Polynomial.C x₀ + Polynomial.X).natDegree ≤ 1 := by
    exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  have h := Nat.mul_le_mul_left f.natDegree hdeg
  simpa only [mul_one] using h

omit [Fact p.Prime] [CharP L p] [PerfectRing L p] in
theorem shiftPoly_comp_neg (f : Polynomial L) (x₀ : L) :
    shiftPoly (shiftPoly f x₀) (-x₀) = f := by
  simp only [shiftPoly, Polynomial.comp_assoc]
  have h : (Polynomial.C x₀ + Polynomial.X).comp (Polynomial.C (-x₀) + Polynomial.X) =
      Polynomial.X := by
    simp [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
  rw [h, Polynomial.comp_X]

theorem shiftPoly_asReduce_sub_wp (f : Polynomial L) (x₀ : L) :
    InWP p (shiftPoly f x₀ - shiftPoly (asReduce p f) x₀) := by
  obtain ⟨g, hg⟩ := asReduce_sub_mem_wp_poly p f
  refine ⟨shiftPoly g x₀, ?_⟩
  have h := congrArg (fun h => shiftPoly h x₀) hg
  simpa [wp, shiftPoly] using h

theorem isCollapsedAt_of_asEq_poly {f g : Polynomial L} {r : ℝ}
    (heq : InWP p (f - g)) (hg : IsCollapsedAt v p g r) :
    IsCollapsedAt v p f r := by
  obtain ⟨h, hh⟩ := heq
  have hsub : asReduce p f - asReduce p g = Polynomial.C (wp p (h.coeff 0)) := by
    have hdiff : f - g = wp p (h - Polynomial.C (h.coeff 0)) + Polynomial.C (wp p (h.coeff 0)) := by
      rw [← hh, wp_sub]
      simp only [wp, ← map_pow, ← map_sub]
      ring
    have hr := congrArg (asReduce p) hdiff
    rw [asReduce_sub, asReduce_add, asReduce_wp_eq_zero_of_coeff_zero p _ (by simp), zero_add] at hr
    have hC : asReduce p (Polynomial.C (wp p (h.coeff 0))) = Polynomial.C (wp p (h.coeff 0)) := by
      rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero]
    rwa [hC] at hr
  intro j hj hnd
  have hc : (asReduce p f).coeff j = (asReduce p g).coeff j := by
    have h0 := congrArg (fun q => q.coeff j) hsub
    simp [Polynomial.coeff_C, show j ≠ 0 by omega] at h0
    exact sub_eq_zero.mp h0
  rw [hc]
  exact hg j hj hnd

omit [Fact p.Prime] [CharP L p] [PerfectRing L p] in
/-- Explicit binomial coefficient formula for `shiftPoly f x₀`:
`coeff n (f(x₀ + X)) = ∑ k ∈ f.support, if n ≤ k then C(k, n) * f_k * x₀^(k - n) else 0`. -/
theorem coeff_shiftPoly (f : Polynomial L) (x₀ : L) (n : ℕ) :
    (shiftPoly f x₀).coeff n =
      ∑ k ∈ f.support, if n ≤ k then ((Nat.choose k n : ℕ) : L) * f.coeff k * x₀ ^ (k - n) else 0 := by
  have hcoeff_sum : ∀ (s : Finset ℕ) (g : ℕ → Polynomial L),
      (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  conv_lhs => rw [f.as_sum_support]
  unfold shiftPoly
  rw [Polynomial.sum_comp, hcoeff_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.coeff_C_mul, add_comm (Polynomial.C x₀) Polynomial.X,
    add_pow, hcoeff_sum]
  by_cases hnk : n ≤ k
  · rw [ite_eq_left_iff.mpr fun h => absurd hnk h]
    rw [Finset.sum_eq_single n]
    · rw [mul_assoc, Polynomial.coeff_X_pow_mul']
      simp [← map_pow, mul_comm, mul_assoc]
    · intro i _ hin
      rw [mul_assoc, Polynomial.coeff_X_pow_mul']
      split_ifs with hle
      · have hne : n - i ≠ 0 := by omega
        have hC : Polynomial.C x₀ ^ (k - i) * ((k.choose i : ℕ) : Polynomial L) =
            Polynomial.C (x₀ ^ (k - i) * ((k.choose i : ℕ) : L)) := by
          simp [map_mul, map_pow, map_natCast]
        rw [hC, Polynomial.coeff_C, ite_eq_right_iff]
        intro h; omega
      · rfl
    · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
  · rw [ite_eq_right_iff.mpr fun h => absurd h hnk]
    have hz : (∑ m ∈ Finset.range (k + 1),
        (Polynomial.X ^ m * Polynomial.C x₀ ^ (k - m) * ((k.choose m : ℕ) : Polynomial L)).coeff n) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hni : n - i ≠ 0 := by omega
      rw [mul_assoc, Polynomial.coeff_X_pow_mul']
      split_ifs with hle
      · have hC : Polynomial.C x₀ ^ (k - i) * ((k.choose i : ℕ) : Polynomial L) =
            Polynomial.C (x₀ ^ (k - i) * ((k.choose i : ℕ) : L)) := by
          simp [map_mul, map_pow, map_natCast]
        rw [hC, Polynomial.coeff_C, ite_eq_right_iff]
        intro h; omega
      · rfl
    rw [hz, mul_zero]

/-- **3-Line Translation Bound Lemma:** If `f` has degree `≤ D` (`D ≥ 1`), `v_add(z₀) ≥ r₀`,
`r₀ ≤ σ`, and `f(z₀ + δ)` is collapsed at `σ`, then `f` is already collapsed at
`σ + (D - 1) * (σ - r₀)`! -/
theorem isCollapsedAt_of_shift_bound {f : Polynomial L} {D : ℕ} (hD : 1 ≤ D)
    (hdeg : f.natDegree ≤ D) {z₀ : L} {r₀ σ : ℝ} (hz₀ : HasValGe v z₀ r₀) (hσ : r₀ ≤ σ)
    (hcol : IsCollapsedAt v p (shiftPoly f z₀) σ) :
    IsCollapsedAt v p f (σ + ((D : ℝ) - 1) * (σ - r₀)) := by
  let g := asReduce p (shiftPoly f z₀)
  have hgdeg : g.natDegree ≤ D :=
    (asReduce_natDegree_le p _).trans ((shiftPoly_natDegree_le f z₀).trans hdeg)
  have hwp : InWP p (f - shiftPoly g (-z₀)) := by
    obtain ⟨w, hw⟩ := asReduce_sub_mem_wp_poly p (shiftPoly f z₀)
    refine ⟨shiftPoly w (-z₀), ?_⟩
    have hcomp := congrArg (fun q => shiftPoly q (-z₀)) hw
    have h1 : shiftPoly (wp p w) (-z₀) = wp p (shiftPoly w (-z₀)) := by
      simp [wp, shiftPoly]
    have h2 : shiftPoly (shiftPoly f z₀ - g) (-z₀) = f - shiftPoly g (-z₀) := by
      simp only [shiftPoly, Polynomial.sub_comp]
      have hb := shiftPoly_comp_neg f z₀
      unfold shiftPoly at hb
      rw [hb]
    exact h1.symm.trans (hcomp.trans h2)
  apply isCollapsedAt_of_asEq_poly v p hwp
  apply isCollapsedAt_of_all_coeffs v p
  intro n hn
  rw [coeff_shiftPoly]
  apply hasValGe_sum
  intro k hk
  split_ifs with hnk
  · have hkD : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk).trans hgdeg
    have hk1 : 1 ≤ k := le_trans hn hnk
    have hgk : HasValGe v (g.coeff k) (-(k : ℝ) * σ) := by
      by_cases hd : p ∣ k
      · rw [asReduce_coeff_dvd p _ (by omega) hd]; exact hasValGe_zero v _
      · exact hcol k hk1 hd
    have hch : HasValGe v ((Nat.choose k n : ℕ) : L) 0 := hasValGe_natCast v p _
    have hpow : HasValGe v ((-z₀) ^ (k - n)) (((k - n : ℕ) : ℝ) * r₀) :=
      hasValGe_pow v (hasValGe_neg v hz₀) (k - n)
    have hprod := hasValGe_mul v (hasValGe_mul v hch hgk) hpow
    apply hasValGe_mono v _ hprod
    have hsub : ((k - n : ℕ) : ℝ) = (k : ℝ) - (n : ℝ) := Nat.cast_sub hnk
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hkn : (k : ℝ) - (n : ℝ) ≤ (D : ℝ) - 1 := by
      have hkDr : (k : ℝ) ≤ (D : ℝ) := by exact_mod_cast hkD
      linarith
    have hkn_nn : (0 : ℝ) ≤ (k : ℝ) - (n : ℝ) := by
      have : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
      linarith
    have hD1_nn : (0 : ℝ) ≤ (D : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      linarith
    have hmul_le : (k : ℝ) - (n : ℝ) ≤ (n : ℝ) * ((D : ℝ) - 1) := by nlinarith
    rw [zero_add, hsub]
    nlinarith
  · exact hasValGe_zero v _

/-- **Center-Shift Invariance:** For `v_add(x₀) ≥ r` (e.g. `RESULTS.md` shell ball
`x = t^r (λ + Z)`), collapse at radius `r` is completely invariant under shifting to `x₀`. -/
theorem isCollapsedAt_shift_iff {f : Polynomial L} {x₀ : L} {r : ℝ}
    (hx₀ : HasValGe v x₀ r) :
    IsCollapsedAt v p (shiftPoly f x₀) r ↔ IsCollapsedAt v p f r := by
  let D := max 1 f.natDegree
  have hD : 1 ≤ D := le_max_left _ _
  have hdeg : f.natDegree ≤ D := le_max_right _ _
  constructor
  · intro h
    simpa using isCollapsedAt_of_shift_bound v p hD hdeg hx₀ le_rfl h
  · intro h
    have hneg : HasValGe v (-x₀) r := hasValGe_neg v hx₀
    have hdeg' : (shiftPoly f x₀).natDegree ≤ D := (shiftPoly_natDegree_le f x₀).trans hdeg
    have hback : shiftPoly (shiftPoly f x₀) (-x₀) = f := shiftPoly_comp_neg f x₀
    simpa [hback] using isCollapsedAt_of_shift_bound v p hD hdeg' hneg le_rfl (by rwa [hback])

/-- Evaluation of a collapsed polynomial on the open ball `v_add(z) > r` is constant modulo `wp(L)`
whenever `𝔪_L ⊆ wp(L)`. -/
theorem isCollapsedAt_eval_asEq (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {f : Polynomial L} {r : ℝ} (hcol : IsCollapsedAt v p f r)
    {z : L} (hz : HasValGt v z r) :
    ASEq p (f.eval z) (f.eval 0) := by
  apply asEq_trans p (asReduce_eval_asEq p f z)
  have h0 : f.eval 0 = (asReduce p f).coeff 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, asReduce_coeff_zero]
  rw [h0, Polynomial.eval_eq_sum]
  set g := asReduce p f
  have hdiff : g.sum (fun e a => a * z ^ e) - g.coeff 0 =
      ∑ e ∈ g.support.erase 0, g.coeff e * z ^ e := by
    unfold Polynomial.sum
    by_cases hmem : (0 : ℕ) ∈ g.support
    · rw [← Finset.add_sum_erase _ _ hmem]
      dsimp only
      rw [pow_zero, mul_one]; ring
    · have hc0 : g.coeff 0 = 0 := by simpa [Polynomial.mem_support_iff] using hmem
      rw [hc0, sub_zero, Finset.erase_eq_of_notMem hmem]
  rw [ASEq, hdiff]
  apply hHensel
  rw [val_lt_one_iff_hasValGt_zero]
  apply hasValGt_sum
  intro j hj
  have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
  have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
  by_cases hd : p ∣ j
  · have hcj : g.coeff j = 0 := asReduce_coeff_dvd p f hj0 hd
    simp [hcj, hasValGt_zero]
  · have hc := hcol j hj1 hd
    have hzp := hasValGt_pow v hz hj1
    have hmul := hasValGt_mul_of_ge_gt v hc hzp
    simpa [neg_mul] using hmul

/-- `𝔽_p`-linear combination of `m` polynomials over `L`. -/
def linComb {m : ℕ} (f : Fin m → Polynomial L) (c : Fin m → ZMod p) : Polynomial L :=
  ∑ i : Fin m, Polynomial.C (zcast p (c i) : L) * f i

omit [Fact p.Prime] [PerfectRing L p] in
theorem linComb_eval {m : ℕ} (f : Fin m → Polynomial L) (c : Fin m → ZMod p) (x : L) :
    (linComb p f c).eval x = ∑ i : Fin m, (zcast p (c i) : L) * (f i).eval x := by
  unfold linComb
  change (Polynomial.evalRingHom x) (∑ i : Fin m, Polynomial.C (zcast p (c i) : L) * f i) = _
  rw [map_sum]
  simp [Polynomial.evalRingHom]

omit [PerfectRing L p] in
theorem linComb_add {m : ℕ} (f : Fin m → Polynomial L) (c d : Fin m → ZMod p) :
    linComb p f (c + d) = linComb p f c + linComb p f d := by
  simp only [linComb, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [zcast_add, map_add, add_mul]

omit [PerfectRing L p] in
theorem linComb_smul {m : ℕ} (f : Fin m → Polynomial L) (a : ZMod p) (c : Fin m → ZMod p) :
    linComb p f (a • c) = Polynomial.C (zcast p a : L) * linComb p f c := by
  simp only [linComb, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [zcast_mul, map_mul, mul_assoc]

omit [Fact p.Prime] [PerfectRing L p] in
theorem shiftPoly_linComb {m : ℕ} (f : Fin m → Polynomial L) (c : Fin m → ZMod p) (x₀ : L) :
    shiftPoly (linComb p f c) x₀ = linComb p (fun i => shiftPoly (f i) x₀) c := by
  simp only [linComb, shiftPoly, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp]

/-- The collapsed subspace $V_r(f) = \{c \in \mathbb{F}_p^m \mid R(\sum c_i f_i) \le r\}$. -/
def collapsedSubspace {m : ℕ} (f : Fin m → Polynomial L) (r : ℝ) :
    Submodule (ZMod p) (Fin m → ZMod p) where
  carrier := { c | IsCollapsedAt v p (linComb p f c) r }
  zero_mem' := by
    change IsCollapsedAt v p (linComb p f 0) r
    have h0 : linComb p f 0 = 0 := by simp [linComb]
    rw [h0]
    exact isCollapsedAt_zero v p r
  add_mem' := by
    intro a b ha hb
    change IsCollapsedAt v p (linComb p f (a + b)) r
    rw [linComb_add]
    exact isCollapsedAt_add v p ha hb
  smul_mem' := by
    intro a c hc
    change IsCollapsedAt v p (linComb p f (a • c)) r
    rw [linComb_smul]
    exact isCollapsedAt_zcast_smul v p a hc

theorem collapsedSubspace_shift_eq {m : ℕ} (f : Fin m → Polynomial L) {x₀ : L} {r : ℝ}
    (hx₀ : HasValGe v x₀ r) :
    collapsedSubspace v p (fun i => shiftPoly (f i) x₀) r = collapsedSubspace v p f r := by
  ext c
  change IsCollapsedAt v p (linComb p (fun i => shiftPoly (f i) x₀) c) r ↔
    IsCollapsedAt v p (linComb p f c) r
  rw [← shiftPoly_linComb]
  exact isCollapsedAt_shift_iff v p hx₀

/-- **Exact Affine-Constraint Theorem (Necessary Direction for All `m`):**
For every `x` in the open ball `B°(x₀, r)` and every `c ∈ V(x₀, r)`, the joint AS outputs
satisfy the exact affine `𝔽_p`-linear constraint
`∑ c_i [f_i(x)] = [∑ c_i f_i(x₀)]`. -/
theorem coupled_affine_constraint (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {m : ℕ} (f : Fin m → Polynomial L) (x₀ : L) (r : ℝ)
    {x : L} (hx : HasValGt v (x - x₀) r)
    {c : Fin m → ZMod p}
    (hc : c ∈ collapsedSubspace v p (fun i => shiftPoly (f i) x₀) r) :
    ASEq p (∑ i : Fin m, (zcast p (c i) : L) * (f i).eval x)
           (∑ i : Fin m, (zcast p (c i) : L) * (f i).eval x₀) := by
  have hcol : IsCollapsedAt v p (shiftPoly (linComb p f c) x₀) r := by
    rw [shiftPoly_linComb]; exact hc
  have hev := isCollapsedAt_eval_asEq v p hHensel hcol hx
  simpa [shiftPoly_eval, linComb_eval] using hev

end CollapseAndAffine

/-! ### Section 4: Moore Linearized Polynomials & Open-Ball Linear Interpolation -/

section LinearInterpolation

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

omit [PerfectRing L p] in
/-- Characteristic-`p` product identity `∏_{c ∈ 𝔽_p} (x - c b) = x^p - b^(p-1) x`. -/
theorem prod_sub_zcast_mul (x b : L) :
    (∏ c : ZMod p, (x - (zcast p c : L) * b)) = x ^ p - b ^ (p - 1) * x := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  by_cases hb : b = 0
  · subst hb
    have h1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).one_lt; omega
    simp [zero_pow h1, Finset.prod_const, ZMod.card]
  · have hpoly : (∏ c : ZMod p, (Polynomial.X - Polynomial.C c)) =
        (Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X := by
      have hmon : ((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X).Monic := by
        have hlt : (Polynomial.X : Polynomial (ZMod p)).degree <
            ((Polynomial.X : Polynomial (ZMod p)) ^ p).degree := by
          rw [Polynomial.degree_X_pow, Polynomial.degree_X]
          exact_mod_cast (Fact.out : p.Prime).one_lt
        exact (Polynomial.monic_X_pow p).sub_of_left hlt
      have hnd : (Finset.univ : Finset (ZMod p)).val.Nodup := Finset.univ.nodup
      have hroots : (Finset.univ : Finset (ZMod p)).val ⊆
          ((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X).roots := by
        intro c _
        rw [Polynomial.mem_roots hmon.ne_zero, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, ZMod.pow_card, sub_self]
      have hle : (Finset.univ : Finset (ZMod p)).val.card ≤
          ((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X).roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hroots)
      have hdeg : ((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X).natDegree = p := by
        have hlt : (Polynomial.X : Polynomial (ZMod p)).natDegree <
            ((Polynomial.X : Polynomial (ZMod p)) ^ p).natDegree := by
          rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
          exact (Fact.out : p.Prime).one_lt
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      have hge : ((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X).roots.card ≤ p :=
        (Polynomial.card_roots' _).trans hdeg.le
      have hcard : (Finset.univ : Finset (ZMod p)).val.card = p := by
        simp [ZMod.card]
      have heq_roots : ((Polynomial.X : Polynomial (ZMod p)) ^ p - Polynomial.X).roots =
          (Finset.univ : Finset (ZMod p)).val :=
        (Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnd).mpr hroots) (by omega)).symm
      have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by
        rw [heq_roots, hcard, hdeg])
      rw [heq_roots] at hprod
      simpa using hprod
    let φ := ZMod.castHom (dvd_refl p) L
    have hev := congrArg (Polynomial.eval₂RingHom φ (x / b)) hpoly
    rw [map_prod, map_sub, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at hev
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C] at hev
    have hbp : b ^ p = b ^ (p - 1) * b := by
      rw [← pow_succ, Nat.sub_add_cancel hp1]
    calc (∏ c : ZMod p, (x - (zcast p c : L) * b))
        = ∏ c : ZMod p, (b * (x / b - φ c)) := by
            apply Finset.prod_congr rfl
            intro c _
            have : φ c = zcast p c := rfl
            rw [this, mul_sub, mul_div_cancel₀ _ hb, mul_comm b]
      _ = b ^ p * ∏ c : ZMod p, (x / b - φ c) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card]
      _ = b ^ p * ((x / b) ^ p - x / b) := by rw [hev]
      _ = x ^ p - b ^ (p - 1) * x := by
            rw [mul_sub, div_pow, mul_div_cancel₀ _ (pow_ne_zero p hb), hbp, mul_assoc,
              mul_div_cancel₀ _ hb]

/-- Evaluate a linearized polynomial `∑_{r=0}^d β_r Y^{p^r}` represented as a list `[β_0, ..., β_d]`. -/
def evalLinFin (β : List L) (y : L) : L :=
  ∑ r : Fin β.length, β[r] * y ^ (p ^ (r : ℕ))

/-- Adjoint additive polynomial `Q(u) = ∑_{r=0}^d (β_r * u)^{p^{d - r}}` for `β` of length `d + 1`. -/
def evalAdjointQ (β : List L) (u : L) : L :=
  ∑ r : Fin β.length, (β[r] * u) ^ (p ^ (β.length - 1 - (r : ℕ)))

/-- One Moore extension step: given `L_k(Y) = ∑ β_r Y^{p^r}` and `w : L`, form
`L_{k+1}(Y) = L_k(Y)^p - L_k(w)^{p-1} L_k(Y)`. -/
def mooreStep (β : List L) (w : L) : List L :=
  let c := (evalLinFin p β w) ^ (p - 1)
  List.ofFn fun (r : Fin (β.length + 1)) =>
    (if h1 : 0 < (r : ℕ) then (β[(r : ℕ) - 1]'(by omega)) ^ p else 0) -
    (if h2 : (r : ℕ) < β.length then c * β[(r : ℕ)]'h2 else 0)

/-- Iterated Moore linearized polynomial vanishing on `span_{𝔽_p}(vs)`, starting from `L_0(Y) = Y`. -/
def buildLinPoly : List L → List L
  | [] => [1]
  | w :: ws => mooreStep p (buildLinPoly ws) w

omit [Fact p.Prime] [CharP L p] [PerfectRing L p] in
theorem buildLinPoly_length (vs : List L) : (buildLinPoly p vs).length = vs.length + 1 := by
  induction vs with
  | nil => rfl
  | cons w ws ih => simp [buildLinPoly, mooreStep, ih]

omit [Fact p.Prime] [CharP L p] [PerfectRing L p] in
theorem evalLinFin_nil (y : L) : evalLinFin p [1] y = y := by
  simp [evalLinFin]

omit [PerfectRing L p] in
theorem evalLinFin_add (β : List L) (x y : L) :
    evalLinFin p β (x + y) = evalLinFin p β x + evalLinFin p β y := by
  simp only [evalLinFin, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [add_pow_char_pow, mul_add]

omit [PerfectRing L p] in
theorem evalLinFin_zcast_mul (β : List L) (c : ZMod p) (y : L) :
    evalLinFin p β (zcast p c * y) = zcast p c * evalLinFin p β y := by
  simp only [evalLinFin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hcp : (zcast p c : L) ^ (p ^ (r : ℕ)) = zcast p c := by
    induction (r : ℕ) with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, zcast_pow_p]
  rw [mul_pow, hcp]
  ring

omit [PerfectRing L p] in
theorem evalLinFin_sub (β : List L) (x y : L) :
    evalLinFin p β (x - y) = evalLinFin p β x - evalLinFin p β y := by
  have h1 := evalLinFin_add p β (x - y) y
  rw [sub_add_cancel] at h1
  exact eq_sub_of_add_eq h1.symm

omit [Fact p.Prime] [CharP L p] [PerfectRing L p] in
theorem mooreStep_length (β : List L) (w : L) : (mooreStep p β w).length = β.length + 1 :=
  List.length_ofFn

omit [Fact p.Prime] [CharP L p] [PerfectRing L p] in
theorem mooreStep_getElem (β : List L) (w : L) (i : ℕ) (hi : i < (mooreStep p β w).length) :
    (mooreStep p β w)[i] =
      (if h1 : 0 < i then (β[i - 1]'(by have := mooreStep_length p β w; omega)) ^ p else 0) -
      (if h2 : i < β.length then (evalLinFin p β w) ^ (p - 1) * β[i]'h2 else 0) := by
  cases i with
  | zero => simp only [mooreStep, List.getElem_ofFn, lt_self_iff_false, ↓reduceDIte, zero_sub]
  | succ j => simp [mooreStep]

omit [PerfectRing L p] in
theorem evalLinFin_mooreStep (β : List L) (w y : L) :
    evalLinFin p (mooreStep p β w) y =
      (evalLinFin p β y) ^ p - (evalLinFin p β w) ^ (p - 1) * evalLinFin p β y := by
  unfold evalLinFin
  have hcongr : (∑ r : Fin (mooreStep p β w).length, (mooreStep p β w)[r] * y ^ p ^ (r : ℕ)) =
      ∑ r : Fin (β.length + 1),
        (mooreStep p β w)[(r : ℕ)]'(by rw [mooreStep_length]; exact r.isLt) * y ^ p ^ (r : ℕ) := by
    exact Fin.sum_congr' (fun r : Fin (β.length + 1) =>
      (mooreStep p β w)[(r : ℕ)]'(by rw [mooreStep_length]; exact r.isLt) *
        y ^ p ^ (r : ℕ)) (mooreStep_length p β w)
  rw [hcongr]
  simp only [mooreStep_getElem, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
    have hsum_pow : ∀ (s : Finset (Fin β.length)) (g : Fin β.length → L),
        (∑ i ∈ s, g i) ^ p = ∑ i ∈ s, (g i) ^ p := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [(Fact.out : p.Prime).ne_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]
    rw [hsum_pow Finset.univ _]
    apply Finset.sum_congr rfl
    intro r _
    simp only [Fin.val_succ, Nat.succ_pos', ↓reduceDIte, Nat.add_sub_cancel, mul_pow, ← pow_mul,
      ← pow_succ, Fin.getElem_fin]
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, mul_assoc, Fin.getElem_fin, evalLinFin]

omit [PerfectRing L p] in
theorem evalLinFin_mooreStep_prod (β : List L) (w y : L) :
    evalLinFin p (mooreStep p β w) y =
      ∏ c : ZMod p, evalLinFin p β (y - zcast p c * w) := by
  rw [evalLinFin_mooreStep, ← prod_sub_zcast_mul p]
  apply Finset.prod_congr rfl
  intro c _
  rw [evalLinFin_sub, evalLinFin_zcast_mul]

/-- Membership in the `𝔽_p`-span of a list `vs : List L`. -/
def InFpSpan : List L → L → Prop
  | [], x => x = 0
  | w :: ws, x => ∃ c : ZMod p, InFpSpan ws (x - zcast p c * w)

omit [Fact p.Prime] [PerfectRing L p] in
theorem inFpSpan_zero (vs : List L) : InFpSpan p vs 0 := by
  induction vs with
  | nil => rfl
  | cons w ws ih => exact ⟨0, by simpa using ih⟩

omit [Fact p.Prime] [PerfectRing L p] in
theorem inFpSpan_of_mem {vs : List L} {w : L} (hw : w ∈ vs) : InFpSpan p vs w := by
  induction vs with
  | nil => simp at hw
  | cons u us ih =>
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact ⟨1, by simpa using inFpSpan_zero p us⟩
    · exact ⟨0, by simpa using ih hmem⟩

omit [PerfectRing L p] in
theorem evalLinFin_buildLinPoly_eq_zero_of_inFpSpan (vs : List L) {x : L}
    (hx : InFpSpan p vs x) : evalLinFin p (buildLinPoly p vs) x = 0 := by
  induction vs generalizing x with
  | nil =>
    subst hx
    simp [buildLinPoly, evalLinFin_nil]
  | cons w ws ih =>
    obtain ⟨c, hc⟩ := hx
    rw [buildLinPoly, evalLinFin_mooreStep_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ c) (ih hc)

/-- Key adjoint AS identity: `[a * Q(u)] = [L_S(F^{-d}(a)) * u]` for ALL `a, u ∈ L`! -/
theorem adjoint_asEq (β : List L) (hβ : 0 < β.length) (a u : L) :
    ASEq p (a * evalAdjointQ p β u)
           (evalLinFin p β (frobInv p (β.length - 1) a) * u) := by
  unfold evalAdjointQ evalLinFin
  rw [Finset.mul_sum, Finset.sum_mul]
  apply asEq_sum
  intro r _
  set s := β.length - 1 - (r : ℕ)
  have hsr : (r : ℕ) + s = β.length - 1 := by omega
  have ha : a = (frobInv p s a) ^ (p ^ s) := (frobInv_pow_p_iter p s a).symm
  have hlhs : a * (β[r] * u) ^ (p ^ s) = (frobInv p s a * β[r] * u) ^ (p ^ s) := by
    calc a * (β[r] * u) ^ (p ^ s)
        = (frobInv p s a) ^ (p ^ s) * (β[r] * u) ^ (p ^ s) := by rw [← ha]
      _ = (frobInv p s a * β[r] * u) ^ (p ^ s) := by rw [← mul_pow, mul_assoc]
  have hshift : frobInv p s a = (frobInv p (β.length - 1) a) ^ (p ^ (r : ℕ)) := by
    have hcomp : frobInv p (β.length - 1) a = frobInv p (r : ℕ) (frobInv p s a) := by
      rw [← hsr, frobInv_add]
    rw [hcomp, frobInv_pow_p_iter]
  rw [hlhs, hshift]
  have hrhs : β[r] * (frobInv p (β.length - 1) a) ^ (p ^ (r : ℕ)) * u =
      (frobInv p (β.length - 1) a) ^ (p ^ (r : ℕ)) * β[r] * u := by ring
  rw [hrhs]
  exact asEq_pow_p_iter p _ s

omit [PerfectRing L p] in
/-- **10-Line Ultrametric Dominance Lemma for Moore Linearized Polynomials:**
If `a ∉ span_{𝔽_p}(vs) + 𝒪_L`, then `L_{vs}(a) ≠ 0` AND every coefficient `β_r` of `L_{vs}` has
strictly larger additive valuation than `L_{vs}(a)`! -/
theorem ultrametric_linPoly_gap (vs : List L) :
    ∀ a : L, (∀ w : L, InFpSpan p vs w → ¬ HasValGe v (a - w) 0) →
      evalLinFin p (buildLinPoly p vs) a ≠ 0 ∧
      ∀ r : Fin (buildLinPoly p vs).length,
        HasValGt v ((buildLinPoly p vs)[r]) (addVal v (evalLinFin p (buildLinPoly p vs) a)) := by
  induction vs with
  | nil =>
    intro a ha
    have ha0 : ¬ HasValGe v a 0 := by simpa using ha 0 rfl
    have hne : a ≠ 0 := fun h => ha0 (Or.inl h)
    have hlt : addVal v a < 0 := lt_of_not_ge fun h => ha0 (Or.inr h)
    refine ⟨by simpa [buildLinPoly, evalLinFin_nil] using hne, fun r => ?_⟩
    have hr : (r : ℕ) = 0 := by have := r.isLt; simp [buildLinPoly] at this; omega
    have hget : (buildLinPoly p ([] : List L))[r] = 1 := by
      have : (buildLinPoly p ([] : List L))[(r : ℕ)] = 1 := by
        simp [hr, buildLinPoly]
      exact this
    rw [hget]
    right
    simpa [buildLinPoly, evalLinFin_nil, addVal_one] using hlt
  | cons w ws ih =>
    intro a ha
    let β := buildLinPoly p ws
    have hshift (c : ZMod p) : ∀ u : L, InFpSpan p ws u →
        ¬ HasValGe v ((a - zcast p c * w) - u) 0 := by
      intro u hu
      have hmem : InFpSpan p (w :: ws) (u + zcast p c * w) := ⟨c, by simpa using hu⟩
      have heq : (a - zcast p c * w) - u = a - (u + zcast p c * w) := by ring
      rw [heq]
      exact ha _ hmem
    have hih (c : ZMod p) := ih (a - zcast p c * w) (hshift c)
    have hprod_ne : evalLinFin p (mooreStep p β w) a ≠ 0 := by
      rw [evalLinFin_mooreStep_prod]
      exact Finset.prod_ne_zero_iff.mpr fun c _ => (hih c).1
    refine ⟨hprod_ne, ?_⟩
    have hval_prod : addVal v (evalLinFin p (mooreStep p β w) a) =
        ∑ c : ZMod p, addVal v (evalLinFin p β (a - zcast p c * w)) := by
      rw [evalLinFin_mooreStep_prod]
      have hprod_sum : ∀ (s : Finset (ZMod p)) (g : ZMod p → L),
          (∀ c ∈ s, g c ≠ 0) → addVal v (∏ c ∈ s, g c) = ∑ c ∈ s, addVal v (g c) := by
        intro s g hg
        induction s using Finset.induction_on with
        | empty => simp [addVal_one]
        | insert x s hx ihs =>
          rw [Finset.prod_insert hx, Finset.sum_insert hx,
            addVal_mul v (hg x (Finset.mem_insert_self x s))
              (Finset.prod_ne_zero_iff.mpr fun y hy => hg y (Finset.mem_insert_of_mem hy)),
            ihs fun y hy => hg y (Finset.mem_insert_of_mem hy)]
      exact hprod_sum Finset.univ _ fun c _ => (hih c).1
    have hbound1 (j : Fin β.length) :
        HasValGt v ((β[j]) ^ p) (addVal v (evalLinFin p (mooreStep p β w) a)) := by
      by_cases hbj : β[j] = 0
      · rw [hbj, zero_pow (Fact.out : p.Prime).ne_zero]; exact hasValGt_zero v _
      · right
        rw [addVal_pow v hbj p, hval_prod]
        have hlt_each (c : ZMod p) :
            addVal v (evalLinFin p β (a - zcast p c * w)) < addVal v β[j] :=
          ((hih c).2 j).resolve_left hbj
        calc ∑ c : ZMod p, addVal v (evalLinFin p β (a - zcast p c * w))
            < ∑ _c : ZMod p, addVal v β[j] :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hlt_each c
          _ = (p : ℝ) * addVal v β[j] := by
              rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hbound2 (j : Fin β.length) :
        HasValGt v ((evalLinFin p β w) ^ (p - 1) * β[j])
          (addVal v (evalLinFin p (mooreStep p β w) a)) := by
      by_cases hw0 : evalLinFin p β w = 0
      · have hp1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).one_lt; omega
        rw [hw0, zero_pow hp1, zero_mul]; exact hasValGt_zero v _
      · by_cases hbj : β[j] = 0
        · rw [hbj, mul_zero]; exact hasValGt_zero v _
        · right
          rw [addVal_mul v (pow_ne_zero _ hw0) hbj, addVal_pow v hw0 (p - 1), hval_prod]
          have huniq : ∀ c₁ c₂ : ZMod p,
              addVal v (evalLinFin p β w) < addVal v (evalLinFin p β (a - zcast p c₁ * w)) →
              addVal v (evalLinFin p β w) < addVal v (evalLinFin p β (a - zcast p c₂ * w)) →
              c₁ = c₂ := by
            intro c₁ c₂ h1 h2
            by_contra hne
            have hdiff : evalLinFin p β (a - zcast p c₁ * w) - evalLinFin p β (a - zcast p c₂ * w) =
                zcast p (c₂ - c₁) * evalLinFin p β w := by
              rw [evalLinFin_sub, evalLinFin_sub, evalLinFin_zcast_mul, evalLinFin_zcast_mul,
                zcast_sub]
              ring
            have hcne : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
            have hcL : (zcast p (c₂ - c₁) : L) ≠ 0 := by
              intro hz
              exact hcne ((ZMod.castHom (dvd_refl p) L).injective (by simpa [zcast] using hz))
            have hgt : HasValGt v (zcast p (c₂ - c₁) * evalLinFin p β w)
                (addVal v (evalLinFin p β w)) := by
              rw [← hdiff]
              exact hasValGt_sub v (Or.inr h1) (Or.inr h2)
            have hval := hgt.resolve_left (mul_ne_zero hcL hw0)
            rw [addVal_mul v hcL hw0, addVal_zcast v p hcne, zero_add] at hval
            exact lt_irrefl _ hval
          classical
          let P : ZMod p → Prop := fun c =>
            addVal v (evalLinFin p β w) < addVal v (evalLinFin p β (a - zcast p c * w))
          let cStar : ZMod p := if h : ∃ c, P c then h.choose else 0
          have hother : ∀ c : ZMod p, c ≠ cStar →
              addVal v (evalLinFin p β (a - zcast p c * w)) ≤ addVal v (evalLinFin p β w) := by
            intro c hc
            by_contra! hlt
            have hex : ∃ c, P c := ⟨c, hlt⟩
            have hcs : P cStar := by
              dsimp [cStar]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec
            exact hc (huniq c cStar hlt hcs)
          have hcs_lt : addVal v (evalLinFin p β (a - zcast p cStar * w)) < addVal v β[j] :=
            ((hih cStar).2 j).resolve_left hbj
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cStar)]
          have hsum_le :
              ∑ c ∈ Finset.univ.erase cStar, addVal v (evalLinFin p β (a - zcast p c * w)) ≤
              ∑ _c ∈ Finset.univ.erase cStar, addVal v (evalLinFin p β w) :=
            Finset.sum_le_sum fun c hc => hother c (Finset.mem_erase.mp hc).1
          have hcard_er : (Finset.univ.erase cStar).card = p - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
          rw [Finset.sum_const, hcard_er, nsmul_eq_mul] at hsum_le
          linarith
    intro r
    have hrlen : (r : ℕ) < β.length + 1 := by
      have hlt : (r : ℕ) < (mooreStep p β w).length := r.isLt
      rwa [mooreStep_length] at hlt
    have hget : (buildLinPoly p (w :: ws))[r] =
        (if h1 : 0 < (r : ℕ) then (β[(r : ℕ) - 1]'(by omega)) ^ p else 0) -
        (if h2 : (r : ℕ) < β.length then (evalLinFin p β w) ^ (p - 1) * β[(r : ℕ)]'h2 else 0) :=
      mooreStep_getElem p β w (r : ℕ) r.isLt
    rw [hget]
    apply hasValGt_sub
    · split_ifs with h1
      · exact hbound1 ⟨(r : ℕ) - 1, by omega⟩
      · exact hasValGt_zero v _
    · split_ifs with h2
      · exact hbound2 ⟨(r : ℕ), h2⟩
      · exact hasValGt_zero v _

/-- **Moore Open-Ball Linear Interpolation Theorem (Unit-Ball Form):**
If `a : Fin m → L` satisfies `∀ c ≠ 0, v_add(∑ c_i a_i) < 0`, then for ANY target tuple
`α : Fin m → L`, there exists `Z ∈ 𝔪_L` such that `[a_i * Z] = [α_i]` modulo `wp(L)`! -/
theorem linear_maxIdeal_surjective
    {m : ℕ} (a : Fin m → L)
    (hind : ∀ c : Fin m → ZMod p, c ≠ 0 → ¬ HasValGe v (∑ i : Fin m, zcast p (c i) * a i) 0)
    (α : Fin m → L) :
    ∃ Z : L, HasValGt v Z 0 ∧ ∀ i : Fin m, ASEq p (a i * Z) (α i) := by
  classical
  have hcoord : ∀ i : Fin m, ∃ Z_i : L, HasValGt v Z_i 0 ∧
      ASEq p (a i * Z_i) (α i) ∧ ∀ j : Fin m, j ≠ i → InWP p (a j * Z_i) := by
    intro i
    let others : List L := ((Finset.univ.erase i).toList).map a
    let d := others.length
    let vs : List L := others.map (frobInv p d)
    let β := buildLinPoly p vs
    have hβlen : β.length = d + 1 := by
      rw [buildLinPoly_length, List.length_map]
    have hspan_form : ∀ (ls : List (Fin m)), (∀ j ∈ ls, j ≠ i) →
        ∀ w : L, InFpSpan p (ls.map (fun j => frobInv p d (a j))) w →
          ∃ c : Fin m → ZMod p, c i = 0 ∧ w = frobInv p d (∑ j : Fin m, zcast p (c j) * a j) := by
      intro ls hls
      induction ls with
      | nil =>
        intro w hw
        subst hw
        exact ⟨0, rfl, by simp⟩
      | cons k ks ihk =>
        intro w hw
        simp only [List.map_cons] at hw
        obtain ⟨c₀, hc₀⟩ := hw
        obtain ⟨c, hci, hcw⟩ := ihk (fun j hj => hls j (List.mem_cons_of_mem k hj)) _ hc₀
        let c' : Fin m → ZMod p := fun j => c j + if j = k then c₀ else 0
        have hki : k ≠ i := hls k List.mem_cons_self
        refine ⟨c', by simp [c', hci, hki.symm], ?_⟩
        have hsum : ∑ j : Fin m, zcast p (c' j) * a j =
            (∑ j : Fin m, zcast p (c j) * a j) + zcast p c₀ * a k := by
          have h1 : ∀ j : Fin m, zcast p (c' j) * a j =
              zcast p (c j) * a j + (if j = k then zcast p c₀ * a k else 0) := by
            intro j
            dsimp [c']
            by_cases hjk : j = k
            · subst hjk; simp [add_mul]
            · simp [hjk]
          simp_rw [h1]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
        rw [hsum, map_add, map_mul, frobInv_zcast]
        exact eq_add_of_sub_eq hcw
    have hout : ∀ w : L, InFpSpan p vs w → ¬ HasValGe v (frobInv p d (a i) - w) 0 := by
      intro w hw hge
      have hvs : vs = ((Finset.univ.erase i).toList).map (fun j => frobInv p d (a j)) := by
        simp [vs, others, List.map_map]
      rw [hvs] at hw
      obtain ⟨c, hci, rfl⟩ := hspan_form _ (fun j hj =>
        (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1) w hw
      let c' : Fin m → ZMod p := fun j => (if j = i then 1 else 0) - c j
      have hc'ne : c' ≠ 0 := by
        intro hz
        have hi0 := congrFun hz i
        simp [c', hci] at hi0
      have hcomb : ∑ j : Fin m, zcast p (c' j) * a j = a i - ∑ j : Fin m, zcast p (c j) * a j := by
        have h1 : ∀ j : Fin m, zcast p (c' j) * a j =
            (if j = i then a i else 0) - zcast p (c j) * a j := by
          intro j
          change zcast p ((if j = i then 1 else 0) - c j) * a j = _
          rw [zcast_sub, sub_mul]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        simp_rw [h1]; rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp
      have hsub : frobInv p d (a i) - frobInv p d (∑ j : Fin m, zcast p (c j) * a j) =
          frobInv p d (∑ j : Fin m, zcast p (c' j) * a j) := by
        rw [hcomb, map_sub]
      rw [hsub] at hge
      have hge' : HasValGe v (∑ j : Fin m, zcast p (c' j) * a j) 0 := by
        rcases hge with hz | hval
        · left
          have := frobInv_pow_p_iter p d (∑ j : Fin m, zcast p (c' j) * a j)
          rw [hz, zero_pow (pow_ne_zero d (Fact.out : p.Prime).ne_zero)] at this
          exact this.symm
        · by_cases hs0 : ∑ j : Fin m, zcast p (c' j) * a j = 0
          · exact Or.inl hs0
          · right
            rw [addVal_frobInv v p d hs0] at hval
            have hpos : (0 : ℝ) < (p : ℝ) ^ d :=
              pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) d
            exact (div_nonneg_iff.mp hval).elim (fun h => h.1)
              (fun h => absurd h.2 (not_le_of_gt hpos))
      exact hind c' hc'ne hge'
    obtain ⟨hci_ne, hgap⟩ := ultrametric_linPoly_gap v p vs (frobInv p d (a i)) hout
    let c_i := evalLinFin p β (frobInv p d (a i))
    have hex_k : ∃ k : ℕ, ∀ r : Fin β.length,
        HasValGt v (β[r] * (c_i⁻¹ * frobInv p k (α i))) 0 := by
      by_cases hα : α i = 0
      · refine ⟨0, fun r => ?_⟩
        simp [hα, hasValGt_zero]
      · have hpos_r : ∀ r : Fin β.length,
            0 < (if β[r] = 0 then (1 : ℝ) else addVal v β[r] - addVal v c_i) := by
          intro r
          split_ifs with hbr
          · norm_num
          · have hlt := (hgap r).resolve_left hbr
            linarith
        let S : Finset (Fin β.length) := Finset.univ
        have hSne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        let Δ : ℝ := S.inf' hSne (fun r => if β[r] = 0 then (1 : ℝ) else addVal v β[r] - addVal v c_i)
        have hΔpos : 0 < Δ := (Finset.lt_inf'_iff hSne).mpr fun r _ => hpos_r r
        obtain ⟨k, hk⟩ := exists_nat_gt (|addVal v (α i)| / Δ)
        have hpow_gt : (k : ℝ) < (p : ℝ) ^ k := by
          exact_mod_cast Nat.lt_pow_self (Fact.out : p.Prime).one_lt
        refine ⟨k, fun r => ?_⟩
        by_cases hbr : β[r] = 0
        · rw [hbr, zero_mul]; exact hasValGt_zero v _
        · have hfα : frobInv p k (α i) ≠ 0 := by
            intro hz
            have := frobInv_pow_p_iter p k (α i)
            rw [hz, zero_pow (pow_ne_zero k (Fact.out : p.Prime).ne_zero)] at this
            exact hα this.symm
          right
          rw [addVal_mul v hbr (mul_ne_zero (inv_ne_zero hci_ne) hfα),
            addVal_mul v (inv_ne_zero hci_ne) hfα, addVal_inv v hci_ne,
            addVal_frobInv v p k hα]
          have hΔle : Δ ≤ addVal v β[r] - addVal v c_i := by
            have hle := Finset.inf'_le (f := fun r : Fin β.length =>
              if β[r] = 0 then (1 : ℝ) else addVal v β[r] - addVal v c_i) (Finset.mem_univ r)
            change Δ ≤ (if β[r] = 0 then (1 : ℝ) else addVal v β[r] - addVal v c_i) at hle
            rwa [ite_eq_right_iff.mpr fun h => absurd h hbr] at hle
          have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k :=
            pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) k
          have habs : |addVal v (α i)| / (p : ℝ) ^ k < Δ := by
            rw [div_lt_iff₀ hpk_pos]
            have h1 : |addVal v (α i)| / Δ < (p : ℝ) ^ k := hk.trans hpow_gt
            have h2 := (div_lt_iff₀ hΔpos).mp h1
            linarith
          have hneg : -Δ < addVal v (α i) / (p : ℝ) ^ k := by
            have h1 : -|addVal v (α i)| ≤ addVal v (α i) := neg_abs_le _
            have h2 : -|addVal v (α i)| / (p : ℝ) ^ k ≤ addVal v (α i) / (p : ℝ) ^ k :=
              div_le_div_of_nonneg_right h1 hpk_pos.le
            linarith [show -|addVal v (α i)| / (p : ℝ) ^ k = -(|addVal v (α i)| / (p : ℝ) ^ k) by ring]
          linarith
    obtain ⟨k, hk⟩ := hex_k
    let u : L := c_i⁻¹ * frobInv p k (α i)
    let Z_i : L := evalAdjointQ p β u
    refine ⟨Z_i, ?_, ?_, ?_⟩
    · unfold Z_i evalAdjointQ
      apply hasValGt_sum
      intro r _
      have hpow := hasValGt_pow v (hk r)
        (Nat.one_le_pow (β.length - 1 - (r : ℕ)) p (Fact.out : p.Prime).pos)
      simpa using hpow
    · have hadj := adjoint_asEq p β (by omega) (a i) u
      have hlen : β.length - 1 = d := by omega
      rw [hlen] at hadj
      change ASEq p (a i * Z_i) (c_i * u) at hadj
      have hcu : c_i * u = frobInv p k (α i) := by
        dsimp [u]; rw [← mul_assoc, mul_inv_cancel₀ hci_ne, one_mul]
      rw [hcu] at hadj
      exact asEq_trans p hadj (asEq_symm p (asEq_frobInv p k (α i)))
    · intro j hji
      have hadj := adjoint_asEq p β (by omega) (a j) u
      have hlen : β.length - 1 = d := by omega
      rw [hlen] at hadj
      have hmem : frobInv p d (a j) ∈ vs := by
        apply List.mem_map_of_mem
        apply List.mem_map_of_mem
        exact Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      have hzero : evalLinFin p β (frobInv p d (a j)) = 0 :=
        evalLinFin_buildLinPoly_eq_zero_of_inFpSpan p vs (inFpSpan_of_mem p hmem)
      rw [hzero, zero_mul] at hadj
      simpa [ASEq] using hadj
  choose Z hZpos hZdiag hZoff using hcoord
  refine ⟨∑ i : Fin m, Z i, hasValGt_sum v Finset.univ Z 0 fun i _ => hZpos i, ?_⟩
  intro i
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hoff : ASEq p (∑ j ∈ Finset.univ.erase i, a i * Z j) 0 := by
    rw [ASEq, sub_zero]
    exact inWP_sum p _ _ fun j hj => hZoff j i (Ne.symm (Finset.mem_erase.mp hj).1)
  have hsum := asEq_add p (hZdiag i) hoff
  simpa using hsum

/-- **Moore Open-Ball Linear Interpolation Theorem (Arbitrary Real Radius `σ`):**
If `a : Fin m → L` satisfies `∀ c ≠ 0, v_add(∑ c_i a_i) < -σ`, then on `{Z | v_add(Z) > σ}`
the linear map `Z ↦ ([a_1 Z], ..., [a_m Z])` is surjective onto `(L / wp(L))^m`! -/
theorem linear_open_ball_surjective
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {m : ℕ} (a : Fin m → L) (σ : ℝ)
    (hind : ∀ c : Fin m → ZMod p, c ≠ 0 → ¬ HasValGe v (∑ i : Fin m, zcast p (c i) * a i) (-σ))
    (α : Fin m → L) :
    ∃ Z : L, HasValGt v Z σ ∧ ∀ i : Fin m, ASEq p (a i * Z) (α i) := by
  classical
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨0, hasValGt_zero v σ, fun i => i.elim0⟩
  let S : Finset (Fin m → ZMod p) := Finset.univ.erase 0
  have hSne : S.Nonempty := by
    let e0 : Fin m → ZMod p := fun i => if i = ⟨0, Nat.pos_of_ne_zero hm0⟩ then 1 else 0
    refine ⟨e0, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro hz
    have h0 := congrFun hz ⟨0, Nat.pos_of_ne_zero hm0⟩
    simp [e0] at h0
  let B : ℝ := S.inf' hSne (fun c => -addVal v (∑ i : Fin m, zcast p (c i) * a i))
  have hσB : σ < B := by
    rw [Finset.lt_inf'_iff hSne]
    intro c hc
    have hcne : c ≠ 0 := (Finset.mem_erase.mp hc).1
    have hneg := hind c hcne
    have hlt : addVal v (∑ i : Fin m, zcast p (c i) * a i) < -σ :=
      lt_of_not_ge fun h => hneg (Or.inr h)
    linarith
  obtain ⟨ϖ, hϖ0, hϖlo, hϖhi⟩ := exists_addVal_between v p hNontriv hσB
  have hind' : ∀ c : Fin m → ZMod p, c ≠ 0 →
      ¬ HasValGe v (∑ i : Fin m, zcast p (c i) * (ϖ * a i)) 0 := by
    intro c hc hge
    have hfac : ∑ i : Fin m, zcast p (c i) * (ϖ * a i) =
        ϖ * ∑ i : Fin m, zcast p (c i) * a i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hfac] at hge
    have hsne : ∑ i : Fin m, zcast p (c i) * a i ≠ 0 := fun hz => hind c hc (Or.inl hz)
    have hval := hge.resolve_left (mul_ne_zero hϖ0 hsne)
    rw [addVal_mul v hϖ0 hsne] at hval
    have hBle : B ≤ -addVal v (∑ i : Fin m, zcast p (c i) * a i) :=
      Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)
    linarith
  obtain ⟨Z', hZ'pos, hZ'eq⟩ := linear_maxIdeal_surjective v p (fun i => ϖ * a i) hind' α
  refine ⟨ϖ * Z', ?_, fun i => by rw [← mul_assoc, mul_comm (a i) ϖ]; exact hZ'eq i⟩
  have hmul := hasValGt_mul_of_ge_gt v (Or.inr hϖlo.le : HasValGe v ϖ σ) hZ'pos
  simpa using hmul

/-- Homogeneous independence predicate for a list of elements at valuation `-α`. -/
def IsHomIndep (α : ℝ) : List L → Prop
  | [] => True
  | w :: ws => IsHomIndep α ws ∧ (∀ u : L, InFpSpan p ws u → w - u ≠ 0 ∧ addVal v (w - u) = -α)

/-- **Exact-Valuation Kernel Perturbation Lemma:**
If `a : Fin d → L` is a homogeneous block where EVERY nonzero `𝔽_p`-linear combination has exact
additive valuation `-τ`, then for any `u ≠ 0` with `addVal v u < τ`, there exists `w ≠ 0` with
exact valuation `τ - p^d * (τ - addVal v u)` annihilating every `a_i` modulo `wp(L)`! -/
theorem kernel_perturbation_exact_val {d : ℕ} (a : Fin d → L) (τ : ℝ)
    (hhom : ∀ c : Fin d → ZMod p, c ≠ 0 →
      (∑ i : Fin d, zcast p (c i) * a i) ≠ 0 ∧
      addVal v (∑ i : Fin d, zcast p (c i) * a i) = -τ)
    {u : L} (hu0 : u ≠ 0) (hult : addVal v u < τ) :
    ∃ w : L, w ≠ 0 ∧
      addVal v w = τ - (p : ℝ) ^ d * (τ - addVal v u) ∧
      ∀ i : Fin d, InWP p (a i * w) := by
  classical
  let ls : List (Fin d) := List.finRange d
  let vs : List L := ls.map (fun i => frobInv p d (a i))
  let β := buildLinPoly p vs
  have hβlen : β.length = d + 1 := by
    rw [buildLinPoly_length, List.length_map, List.length_finRange]
  let α : ℝ := τ / (p : ℝ) ^ d
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpd_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos hp_pos d
  have hmoore_hom : ∀ (ks : List L), IsHomIndep v p α ks →
      (∀ x : L, (∀ u' : L, InFpSpan p ks u' → x - u' ≠ 0 ∧ addVal v (x - u') = -α) →
        evalLinFin p (buildLinPoly p ks) x ≠ 0 ∧
        addVal v (evalLinFin p (buildLinPoly p ks) x) = -(p : ℝ) ^ ks.length * α) ∧
      (∀ r : Fin (buildLinPoly p ks).length,
        HasValGe v ((buildLinPoly p ks)[r])
          (-(((p : ℝ) ^ ks.length - (p : ℝ) ^ (r : ℕ)) * α))) ∧
      (∃ h0 : 0 < (buildLinPoly p ks).length,
        (buildLinPoly p ks)[0]'h0 ≠ 0 ∧
        addVal v ((buildLinPoly p ks)[0]'h0) = -(((p : ℝ) ^ ks.length - 1) * α)) := by
    intro ks
    induction ks with
    | nil =>
      intro _
      refine ⟨fun x hx => ?_, fun r => ?_, ⟨by simp [buildLinPoly], one_ne_zero, ?_⟩⟩
      · obtain ⟨hne, hval⟩ := hx 0 rfl
        simpa [buildLinPoly, evalLinFin_nil] using And.intro hne hval
      · have hr : (r : ℕ) = 0 := by have := r.isLt; simp [buildLinPoly] at this; omega
        have hget : (buildLinPoly p ([] : List L))[r] = 1 := by
          have : (buildLinPoly p ([] : List L))[(r : ℕ)] = 1 := by simp [hr, buildLinPoly]
          exact this
        rw [hget, hr]
        simp [HasValGe, addVal_one]
      · simp [buildLinPoly, addVal_one]
    | cons w ws ih =>
      rintro ⟨hws, hw⟩
      obtain ⟨ih_eval, ih_ge, ih_h0, ih_b0ne, ih_b0val⟩ := ih hws
      let γ := buildLinPoly p ws
      have hγlen : γ.length = ws.length + 1 := buildLinPoly_length p ws
      obtain ⟨hLw_ne, hLw_val⟩ := ih_eval w hw
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        have hfac (c : ZMod p) :
            evalLinFin p γ (x - zcast p c * w) ≠ 0 ∧
            addVal v (evalLinFin p γ (x - zcast p c * w)) = -(p : ℝ) ^ ws.length * α := by
          apply ih_eval
          intro u' hu'
          have hmem : InFpSpan p (w :: ws) (u' + zcast p c * w) := ⟨c, by simpa using hu'⟩
          have heq : (x - zcast p c * w) - u' = x - (u' + zcast p c * w) := by ring
          rw [heq]
          exact hx _ hmem
        have hne : evalLinFin p (mooreStep p γ w) x ≠ 0 := by
          rw [evalLinFin_mooreStep_prod]
          exact Finset.prod_ne_zero_iff.mpr fun c _ => (hfac c).1
        refine ⟨hne, ?_⟩
        change addVal v (evalLinFin p (mooreStep p γ w) x) = _
        rw [evalLinFin_mooreStep_prod]
        have hprod_sum : ∀ (s : Finset (ZMod p)) (g : ZMod p → L),
            (∀ c ∈ s, g c ≠ 0) → addVal v (∏ c ∈ s, g c) = ∑ c ∈ s, addVal v (g c) := by
          intro s g hg
          induction s using Finset.induction_on with
          | empty => simp [addVal_one]
          | insert c s hc ihs =>
            rw [Finset.prod_insert hc, Finset.sum_insert hc,
              addVal_mul v (hg c (Finset.mem_insert_self c s))
                (Finset.prod_ne_zero_iff.mpr fun y hy => hg y (Finset.mem_insert_of_mem hy)),
              ihs fun y hy => hg y (Finset.mem_insert_of_mem hy)]
        rw [hprod_sum Finset.univ _ fun c _ => (hfac c).1]
        simp only [fun c => (hfac c).2, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
          List.length_cons, pow_succ]
        ring
      · intro r
        have hrlen : (r : ℕ) < γ.length + 1 := by
          have hlt : (r : ℕ) < (mooreStep p γ w).length := r.isLt
          rwa [mooreStep_length] at hlt
        have hget : (buildLinPoly p (w :: ws))[r] =
            (if h1 : 0 < (r : ℕ) then (γ[(r : ℕ) - 1]'(by omega)) ^ p else 0) -
            (if h2 : (r : ℕ) < γ.length then (evalLinFin p γ w) ^ (p - 1) * γ[(r : ℕ)]'h2 else 0) :=
          mooreStep_getElem p γ w (r : ℕ) r.isLt
        rw [hget]
        simp only [List.length_cons]
        apply hasValGe_sub
        · split_ifs with h1
          · have hprev := ih_ge ⟨(r : ℕ) - 1, by change (r : ℕ) - 1 < γ.length; omega⟩
            have hpow := hasValGe_pow v hprev p
            apply hasValGe_mono v _ hpow
            have hpr : (p : ℝ) * (p : ℝ) ^ ((r : ℕ) - 1) = (p : ℝ) ^ (r : ℕ) := by
              rw [← pow_succ', Nat.sub_add_cancel h1]
            rw [pow_succ']
            have heq : (p : ℝ) * -(((p : ℝ) ^ ws.length - (p : ℝ) ^ ((r : ℕ) - 1)) * α) =
                -(((p : ℝ) * (p : ℝ) ^ ws.length - (p : ℝ) ^ (r : ℕ)) * α) := by
              linear_combination hpr * α
            change -(((p : ℝ) * (p : ℝ) ^ ws.length - (p : ℝ) ^ (r : ℕ)) * α) ≤
              (p : ℝ) * -(((p : ℝ) ^ ws.length - (p : ℝ) ^ ((r : ℕ) - 1)) * α)
            linarith
          · exact hasValGe_zero v _
        · split_ifs with h2
          · have hprev := ih_ge ⟨(r : ℕ), h2⟩
            have hcw : HasValGe v ((evalLinFin p γ w) ^ (p - 1))
                (((p - 1 : ℕ) : ℝ) * (-(p : ℝ) ^ ws.length * α)) := by
              right; rw [addVal_pow v hLw_ne (p - 1), hLw_val]
            have hmul := hasValGe_mul v hcw hprev
            apply hasValGe_mono v _ hmul
            have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (Fact.out : p.Prime).one_le
            rw [hp1, pow_succ']
            linarith
          · exact hasValGe_zero v _
      · refine ⟨by simp [buildLinPoly, mooreStep], ?_, ?_⟩
        · simp only [buildLinPoly, mooreStep, List.getElem_ofFn, lt_self_iff_false, ↓reduceDIte,
            ih_h0, zero_sub, neg_ne_zero]
          exact mul_ne_zero (pow_ne_zero _ hLw_ne) ih_b0ne
        · simp only [buildLinPoly, mooreStep, List.getElem_ofFn, lt_self_iff_false, ↓reduceDIte,
            ih_h0, zero_sub, addVal_neg, List.length_cons]
          rw [addVal_mul v (pow_ne_zero _ hLw_ne) ih_b0ne, addVal_pow v hLw_ne (p - 1),
            hLw_val, ih_b0val]
          have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (Fact.out : p.Prime).one_le
          rw [hp1, pow_succ']
          ring
  have hindep_of_nodup : ∀ (ks : List (Fin d)), ks.Nodup →
      IsHomIndep v p α (ks.map (fun i => frobInv p d (a i))) := by
    intro ks
    induction ks with
    | nil => intro _; trivial
    | cons i is ih =>
      intro hnd
      obtain ⟨hi_notmem, his_nd⟩ := List.nodup_cons.mp hnd
      refine ⟨ih his_nd, fun u' hu' => ?_⟩
      have hform : ∀ (ms : List (Fin d)), i ∉ ms →
          ∀ x : L, InFpSpan p (ms.map (fun j => frobInv p d (a j))) x →
            ∃ c : Fin d → ZMod p, c i = 0 ∧ x = frobInv p d (∑ j : Fin d, zcast p (c j) * a j) := by
        intro ms
        induction ms with
        | nil =>
          intro _ x hx; subst hx; exact ⟨0, rfl, by simp⟩
        | cons k ms ihm =>
          intro hnot x hx
          simp only [List.map_cons] at hx
          obtain ⟨c₀, hc₀⟩ := hx
          have hki : k ≠ i := fun h => hnot (h ▸ List.mem_cons_self)
          have hin : i ∉ ms := fun h => hnot (List.mem_cons_of_mem k h)
          obtain ⟨c, hci, hcx⟩ := ihm hin _ hc₀
          let c' : Fin d → ZMod p := fun j => c j + if j = k then c₀ else 0
          refine ⟨c', by simp [c', hci, hki.symm], ?_⟩
          have hsum : ∑ j : Fin d, zcast p (c' j) * a j =
              (∑ j : Fin d, zcast p (c j) * a j) + zcast p c₀ * a k := by
            have h1 : ∀ j : Fin d, zcast p (c' j) * a j =
                zcast p (c j) * a j + (if j = k then zcast p c₀ * a k else 0) := by
              intro j; dsimp [c']
              by_cases hjk : j = k
              · subst hjk; simp [add_mul]
              · simp [hjk]
            simp_rw [h1]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
          rw [hsum, map_add, map_mul, frobInv_zcast]
          exact eq_add_of_sub_eq hcx
      obtain ⟨c, hci, rfl⟩ := hform is hi_notmem u' hu'
      let c' : Fin d → ZMod p := fun j => (if j = i then 1 else 0) - c j
      have hc'ne : c' ≠ 0 := by
        intro hz; have hi0 := congrFun hz i; simp [c', hci] at hi0
      have hcomb : ∑ j : Fin d, zcast p (c' j) * a j = a i - ∑ j : Fin d, zcast p (c j) * a j := by
        have h1 : ∀ j : Fin d, zcast p (c' j) * a j =
            (if j = i then a i else 0) - zcast p (c j) * a j := by
          intro j
          change zcast p ((if j = i then 1 else 0) - c j) * a j = _
          rw [zcast_sub, sub_mul]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        simp_rw [h1]; rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp
      have hsub : frobInv p d (a i) - frobInv p d (∑ j : Fin d, zcast p (c j) * a j) =
          frobInv p d (∑ j : Fin d, zcast p (c' j) * a j) := by rw [hcomb, map_sub]
      obtain ⟨hsne, hsval⟩ := hhom c' hc'ne
      have hfne : frobInv p d (∑ j : Fin d, zcast p (c' j) * a j) ≠ 0 := by
        intro hz
        have := frobInv_pow_p_iter p d (∑ j : Fin d, zcast p (c' j) * a j)
        rw [hz, zero_pow (pow_ne_zero d (Fact.out : p.Prime).ne_zero)] at this
        exact hsne this.symm
      rw [hsub]
      refine ⟨hfne, ?_⟩
      rw [addVal_frobInv v p d hsne, hsval]
      dsimp [α]; ring
  have hvs_indep : IsHomIndep v p α vs := hindep_of_nodup ls (List.nodup_finRange d)
  obtain ⟨_, hβ_ge, h0_lt, hb0_ne, hb0_val⟩ := hmoore_hom vs hvs_indep
  have hvs_len : vs.length = d := by simp [vs, ls]
  let w : L := evalAdjointQ p β u
  let r0 : Fin β.length := ⟨0, h0_lt⟩
  have hr0_val : (β[r0] * u) ^ (p ^ (β.length - 1 - 0)) ≠ 0 ∧
      addVal v ((β[r0] * u) ^ (p ^ (β.length - 1 - 0))) = τ - (p : ℝ) ^ d * (τ - addVal v u) := by
    have hmul_ne : β[r0] * u ≠ 0 := mul_ne_zero hb0_ne hu0
    refine ⟨pow_ne_zero _ hmul_ne, ?_⟩
    have hexp : β.length - 1 - 0 = d := by omega
    rw [hexp, addVal_pow v hmul_ne (p ^ d)]
    have hmul_val : addVal v (β[r0] * u) = addVal v β[0] + addVal v u :=
      addVal_mul v hb0_ne hu0
    rw [hmul_val, hb0_val, hvs_len]
    push_cast
    dsimp [α]
    rw [show (p : ℝ) ^ d * (-(((p : ℝ) ^ d - 1) * (τ / (p : ℝ) ^ d)) + addVal v u) =
        -((p : ℝ) ^ d * (τ / (p : ℝ) ^ d) * ((p : ℝ) ^ d - 1)) + (p : ℝ) ^ d * addVal v u by ring,
      mul_div_cancel₀ _ hpd_pos.ne']
    ring
  have hrest_gt : HasValGt v (∑ r ∈ Finset.univ.erase r0,
      (β[r] * u) ^ (p ^ (β.length - 1 - (r : ℕ)))) (τ - (p : ℝ) ^ d * (τ - addVal v u)) := by
    apply hasValGt_sum
    intro r hr
    have hr_ne : (r : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
    have hr_pos : 0 < (r : ℕ) := Nat.pos_of_ne_zero hr_ne
    have hge_r := hβ_ge r
    rw [hvs_len] at hge_r
    have hmul_ge := hasValGe_mul v hge_r (Or.inr le_rfl : HasValGe v u (addVal v u))
    have hpow_ge := hasValGe_pow v hmul_ge (p ^ (β.length - 1 - (r : ℕ)))
    apply hasValGe_imp_hasValGt v _ hpow_ge
    push_cast
    set s := β.length - 1 - (r : ℕ)
    have hs_lt : s < d := by omega
    have hps_lt : (p : ℝ) ^ s < (p : ℝ) ^ d := by
      exact_mod_cast Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hs_lt
    have hsr : s + (r : ℕ) = d := by omega
    have hpr_eq : (p : ℝ) ^ s * (p : ℝ) ^ (r : ℕ) = (p : ℝ) ^ d := by
      rw [← pow_add, hsr]
    have hsimp : (p : ℝ) ^ s * (-(((p : ℝ) ^ d - (p : ℝ) ^ (r : ℕ)) * α) + addVal v u) =
        τ - (p : ℝ) ^ s * (τ - addVal v u) := by
      dsimp [α]
      have h1 : (p : ℝ) ^ s * (((p : ℝ) ^ d - (p : ℝ) ^ (r : ℕ)) * (τ / (p : ℝ) ^ d)) =
          (p : ℝ) ^ s * τ - τ := by
        rw [mul_div_assoc', mul_div_assoc', div_eq_iff hpd_pos.ne']
        linear_combination -hpr_eq * τ
      linarith
    rw [hsimp]
    nlinarith [sub_pos.mpr hult]
  have hw_split : w = (β[r0] * u) ^ (p ^ (β.length - 1 - 0)) +
      ∑ r ∈ Finset.univ.erase r0, (β[r] * u) ^ (p ^ (β.length - 1 - (r : ℕ))) := by
    unfold w evalAdjointQ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
  obtain ⟨hw_ne, hw_val⟩ := addVal_add_eq_of_hasValGt v hr0_val.1 (hr0_val.2.symm ▸ hrest_gt)
  rw [← hw_split] at hw_ne hw_val
  refine ⟨w, hw_ne, hw_val.trans hr0_val.2, ?_⟩
  intro i
  have hadj := adjoint_asEq p β (by omega) (a i) u
  have hlen : β.length - 1 = d := by omega
  rw [hlen] at hadj
  have hmem : frobInv p d (a i) ∈ vs :=
    List.mem_map_of_mem (List.mem_finRange i)
  have hzero : evalLinFin p β (frobInv p d (a i)) = 0 :=
    evalLinFin_buildLinPoly_eq_zero_of_inFpSpan p vs (inFpSpan_of_mem p hmem)
  rw [hzero, zero_mul] at hadj
  simpa [ASEq, w] using hadj

end LinearInterpolation

/-! ### Section 5: Full Multi-Row Polynomial Artin–Schreier Exact Image Theorem -/

section MultiRowExactImage

variable {L : Type*} [Field L]
variable (v : Valuation L (WithZero (Multiplicative ℝ)))
variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

/-- Finite `𝔽_p`-basis splitting of `Fin m → ZMod p` along an arbitrary subspace `U`. -/
theorem submodule_finBasis_split {m : ℕ} (U : Submodule (ZMod p) (Fin m → ZMod p)) :
    ∃ (d₁ d₂ : ℕ) (b₁ : Fin d₁ → (Fin m → ZMod p)) (b₂ : Fin d₂ → (Fin m → ZMod p)),
      d₁ + d₂ = m ∧
      (∀ i : Fin d₁, b₁ i ∈ U) ∧
      (∀ c : Fin d₁ → ZMod p, (∑ i : Fin d₁, c i • b₁ i = 0) → c = 0) ∧
      (∀ c : Fin d₂ → ZMod p, c ≠ 0 → (∑ j : Fin d₂, c j • b₂ j) ∉ U) ∧
      (∀ x : Fin m → ZMod p, ∃ (c₁ : Fin d₁ → ZMod p) (c₂ : Fin d₂ → ZMod p),
        x = ∑ i : Fin d₁, c₁ i • b₁ i + ∑ j : Fin d₂, c₂ j • b₂ j) ∧
      (U ≠ ⊥ → 0 < d₁) := by
  classical
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  let B₁ := Module.Basis.ofVectorSpace (ZMod p) U
  let B₂ := Module.Basis.ofVectorSpace (ZMod p) W
  have _ : Finite (Module.Basis.ofVectorSpaceIndex (ZMod p) U) := by
    have _ : Finite U := Finite.of_injective Subtype.val Subtype.val_injective
    exact Finite.of_injective B₁ B₁.injective
  have _ : Finite (Module.Basis.ofVectorSpaceIndex (ZMod p) W) := by
    have _ : Finite W := Finite.of_injective Subtype.val Subtype.val_injective
    exact Finite.of_injective B₂ B₂.injective
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod p) U) := Fintype.ofFinite _
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod p) W) := Fintype.ofFinite _
  let _ : Fintype U := Fintype.ofFinite _
  let _ : Fintype W := Fintype.ofFinite _
  let d₁ := Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod p) U)
  let d₂ := Fintype.card (Module.Basis.ofVectorSpaceIndex (ZMod p) W)
  let e₁ := Fintype.equivFin (Module.Basis.ofVectorSpaceIndex (ZMod p) U)
  let e₂ := Fintype.equivFin (Module.Basis.ofVectorSpaceIndex (ZMod p) W)
  let b₁B : Module.Basis (Fin d₁) (ZMod p) U := B₁.reindex e₁
  let b₂B : Module.Basis (Fin d₂) (ZMod p) W := B₂.reindex e₂
  let b₁ : Fin d₁ → (Fin m → ZMod p) := fun i => (b₁B i : Fin m → ZMod p)
  let b₂ : Fin d₂ → (Fin m → ZMod p) := fun j => (b₂B j : Fin m → ZMod p)
  -- Cardinality count: p^(d₁ + d₂) = p^m hence d₁ + d₂ = m
  have hcardU : Fintype.card U = p ^ d₁ := by
    have he := Fintype.card_congr b₁B.equivFun.toEquiv
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at he
    exact he
  have hcardW : Fintype.card W = p ^ d₂ := by
    have he := Fintype.card_congr b₂B.equivFun.toEquiv
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at he
    exact he
  have hcard_prod : Fintype.card (U × W) = Fintype.card (Fin m → ZMod p) := by
    let f : U × W → (Fin m → ZMod p) := fun uw => (uw.1 : Fin m → ZMod p) + (uw.2 : Fin m → ZMod p)
    have hbij : Function.Bijective f := by
      constructor
      · intro ⟨⟨u₁, hu₁⟩, ⟨w₁, hw₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨w₂, hw₂⟩⟩ heq
        change u₁ + w₁ = u₂ + w₂ at heq
        have hsub : u₁ - u₂ = w₂ - w₁ := by
          have := congrArg (· - u₂ - w₁) heq; simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        have hmemU : u₁ - u₂ ∈ U := U.sub_mem hu₁ hu₂
        have hmemW : u₁ - u₂ ∈ W := hsub ▸ W.sub_mem hw₂ hw₁
        have h0 : u₁ - u₂ = 0 := (Submodule.mem_bot (ZMod p)).mp (hUW.disjoint.le_bot ⟨hmemU, hmemW⟩)
        have hu : u₁ = u₂ := sub_eq_zero.mp h0
        have hw : w₁ = w₂ := (sub_eq_zero.mp (hsub.symm.trans h0)).symm
        ext <;> simp [hu, hw]
      · intro x
        have hmem : x ∈ U ⊔ W := by rw [hUW.sup_eq_top]; trivial
        obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hmem
        exact ⟨(⟨u, hu⟩, ⟨w, hw⟩), rfl⟩
    exact Fintype.card_of_bijective hbij
  have hdim : d₁ + d₂ = m := by
    rw [Fintype.card_prod, hcardU, hcardW, ← pow_add, Fintype.card_fun, ZMod.card,
      Fintype.card_fin] at hcard_prod
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard_prod
  refine ⟨d₁, d₂, b₁, b₂, hdim, fun i => (b₁B i).2, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have hU0 : (∑ i : Fin d₁, c i • b₁B i) = 0 := by
      apply Subtype.ext
      simpa [b₁, Submodule.coe_sum, Submodule.coe_smul] using hc
    have hlin := b₁B.linearIndependent
    have h0 := Fintype.linearIndependent_iff.mp hlin c hU0
    exact funext h0
  · intro c hc hmemU
    have hmemW : (∑ j : Fin d₂, c j • b₂ j) ∈ W :=
      W.sum_mem fun j _ => W.smul_mem (c j) (b₂B j).2
    have h0 : (∑ j : Fin d₂, c j • b₂ j) = 0 :=
      (Submodule.mem_bot (ZMod p)).mp (hUW.disjoint.le_bot ⟨hmemU, hmemW⟩)
    have hW0 : (∑ j : Fin d₂, c j • b₂B j) = 0 := by
      apply Subtype.ext
      simpa [b₂, Submodule.coe_sum, Submodule.coe_smul] using h0
    have hlin := b₂B.linearIndependent
    exact hc (funext (Fintype.linearIndependent_iff.mp hlin c hW0))
  · intro x
    have hmem : x ∈ U ⊔ W := by rw [hUW.sup_eq_top]; trivial
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hmem
    refine ⟨fun i => (b₁B.repr ⟨u, hu⟩) i, fun j => (b₂B.repr ⟨w, hw⟩) j, ?_⟩
    have hu_eq := congrArg Subtype.val (b₁B.sum_repr ⟨u, hu⟩)
    have hw_eq := congrArg Subtype.val (b₂B.sum_repr ⟨w, hw⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hu_eq hw_eq
    rw [hu_eq, hw_eq]
  · intro hne
    by_contra! hd0
    have hz : d₁ = 0 := by omega
    apply hne
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx_eq := congrArg Subtype.val (b₁B.sum_repr ⟨x, hx⟩)
    have hsum0 : ∑ i : Fin d₁, (b₁B.repr ⟨x, hx⟩) i • b₁B i = 0 :=
      Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    rw [hsum0, ZeroMemClass.coe_zero] at hx_eq
    exact hx_eq.symm

/-- Active reduced exponents of `f`: nonzero exponents `j` with `p ∤ j` and `(asReduce p f).coeff j ≠ 0`. -/
def activeExps (f : Polynomial L) : Finset ℕ :=
  (asReduce p f).support.filter (fun j => 1 ≤ j ∧ ¬ p ∣ j)

theorem activeExps_nonempty_of_not_collapsed {f : Polynomial L} {r : ℝ}
    (hnc : ¬ IsCollapsedAt v p f r) : (activeExps p f).Nonempty := by
  classical
  unfold IsCollapsedAt at hnc
  push Not at hnc
  obtain ⟨j, hj1, hnd, hng⟩ := hnc
  refine ⟨j, Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr ?_, hj1, hnd⟩⟩
  intro hz
  exact hng (Or.inl hz)

/-- Critical radius `ρ(f) = max_{j ∈ activeExps} (-addVal(b_j) / j)` for a non-constant reduced polynomial. -/
def critRadius (f : Polynomial L) (hne : (activeExps p f).Nonempty) : ℝ :=
  (activeExps p f).sup' hne (fun j => -addVal v ((asReduce p f).coeff j) / (j : ℝ))

theorem isCollapsedAt_iff_critRadius_le {f : Polynomial L} (hne : (activeExps p f).Nonempty)
    (r : ℝ) : IsCollapsedAt v p f r ↔ critRadius v p f hne ≤ r := by
  unfold IsCollapsedAt critRadius
  rw [Finset.sup'_le_iff]
  constructor
  · intro h j hj
    have hj' := Finset.mem_filter.mp hj
    have hcoeff_ne : (asReduce p f).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj'.1
    have hge := (h j hj'.2.1 hj'.2.2).resolve_left hcoeff_ne
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj'.2.1
    rw [div_le_iff₀ hjpos]
    linarith
  · intro h j hj1 hnd
    by_cases hc : (asReduce p f).coeff j = 0
    · exact Or.inl hc
    · right
      have hmem : j ∈ activeExps p f :=
        Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hc, hj1, hnd⟩
      have hle := h j hmem
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      rw [div_le_iff₀ hjpos] at hle
      linarith

/-- Critical face: active exponents attaining `critRadius v p f hne`. -/
def critFace (f : Polynomial L) (hne : (activeExps p f).Nonempty) : Finset ℕ :=
  (activeExps p f).filter (fun j =>
    -addVal v ((asReduce p f).coeff j) / (j : ℝ) = critRadius v p f hne)

theorem critFace_nonempty (f : Polynomial L) (hne : (activeExps p f).Nonempty) :
    (critFace v p f hne).Nonempty := by
  obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup' hne
    (fun j => -addVal v ((asReduce p f).coeff j) / (j : ℝ))
  exact ⟨j, Finset.mem_filter.mpr ⟨hj, hsup.symm⟩⟩

/-- Top critical degree `κ(f) = max { j ∈ activeExps : -addVal(b_j)/j = ρ(f) }`. -/
def topCritDeg (f : Polynomial L) (hne : (activeExps p f).Nonempty) : ℕ :=
  (critFace v p f hne).max' (critFace_nonempty v p f hne)

theorem topCritDeg_spec (f : Polynomial L) (hne : (activeExps p f).Nonempty) :
    let ρ := critRadius v p f hne
    let K := topCritDeg v p f hne
    1 ≤ K ∧ ¬ p ∣ K ∧ (asReduce p f).coeff K ≠ 0 ∧
    addVal v ((asReduce p f).coeff K) = -(K : ℝ) * ρ ∧
    IsCollapsedAt v p f ρ ∧
    (∀ j : ℕ, K < j → ¬ p ∣ j → HasValGt v ((asReduce p f).coeff j) (-(j : ℝ) * ρ)) := by
  dsimp only
  set ρ := critRadius v p f hne
  set K := topCritDeg v p f hne
  have hKmem : K ∈ critFace v p f hne := Finset.max'_mem _ _
  have hKf := Finset.mem_filter.mp hKmem
  have hKa := Finset.mem_filter.mp hKf.1
  have hK1 : 1 ≤ K := hKa.2.1
  have hKnd : ¬ p ∣ K := hKa.2.2
  have hKne : (asReduce p f).coeff K ≠ 0 := Polynomial.mem_support_iff.mp hKa.1
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hKval : addVal v ((asReduce p f).coeff K) = -(K : ℝ) * ρ := by
    have heq := hKf.2
    rw [div_eq_iff hKpos.ne'] at heq
    linarith
  have hcol : IsCollapsedAt v p f ρ := (isCollapsedAt_iff_critRadius_le v p hne ρ).mpr le_rfl
  refine ⟨hK1, hKnd, hKne, hKval, hcol, ?_⟩
  intro j hjK hnd
  by_cases hcj : (asReduce p f).coeff j = 0
  · exact Or.inl hcj
  · right
    have hj1 : 1 ≤ j := by omega
    have hmem : j ∈ activeExps p f :=
      Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hcj, hj1, hnd⟩
    have hle : -addVal v ((asReduce p f).coeff j) / (j : ℝ) ≤ ρ :=
      Finset.le_sup' (f := fun j => -addVal v ((asReduce p f).coeff j) / (j : ℝ)) hmem
    have hne_eq : -addVal v ((asReduce p f).coeff j) / (j : ℝ) ≠ ρ := by
      intro heq
      have hface : j ∈ critFace v p f hne := Finset.mem_filter.mpr ⟨hmem, heq⟩
      have hjleK : j ≤ K := Finset.le_max' _ j hface
      omega
    have hlt : -addVal v ((asReduce p f).coeff j) / (j : ℝ) < ρ := lt_of_le_of_ne hle hne_eq
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    rw [div_lt_iff₀ hjpos] at hlt
    linarith

/-- **Local Linearization Lemma:** For a polynomial `h` with critical invariants `≤ (τ, K)` (`K ≥ 2`,
`p ∤ K`), high-term margin `η₀`, basepoint `v_add(z₀) = τ - ε`, and `v_add(δ) > τ + (K - 3/2) ε`,
`h(z₀ + δ)` is Artin–Schreier equivalent to `h(z₀) + (K * (asReduce p h)_K * z₀^(K-1)) * δ`! -/
theorem eval_shift_linearize_asEq (hHensel : ∀ u : L, v u < 1 → InWP p u)
    {h : Polynomial L} {D K : ℕ} {τ ε η₀ : ℝ}
    (hdeg : h.natDegree ≤ D) (hK : 2 ≤ K) (hε : 0 < ε) (hη : (D : ℝ) * ε < η₀)
    (hcol : IsCollapsedAt v p h τ)
    (hhigh : ∀ k : ℕ, K < k → ¬ p ∣ k → HasValGe v ((asReduce p h).coeff k) (-(k : ℝ) * τ + η₀))
    {z₀ δ : L} (_hz₀_ne : z₀ ≠ 0) (hz₀ : addVal v z₀ = τ - ε)
    (hδ : HasValGt v δ (τ + ((K : ℝ) - 3 / 2) * ε)) :
    ASEq p (h.eval (z₀ + δ))
      (h.eval z₀ + ((K : L) * (asReduce p h).coeff K * z₀ ^ (K - 1)) * δ) := by
  let g := asReduce p h
  have hgdeg : g.natDegree ≤ D := (asReduce_natDegree_le p h).trans hdeg
  have heq1 : ASEq p (h.eval (z₀ + δ)) (g.eval (z₀ + δ)) := asReduce_eval_asEq p h (z₀ + δ)
  have heq2 : ASEq p (h.eval z₀) (g.eval z₀) := asReduce_eval_asEq p h z₀
  apply asEq_trans p heq1
  apply asEq_trans p _ (asEq_add p (asEq_symm p heq2) (asEq_refl p _))
  -- Now prove `g(z₀ + δ) - g(z₀) - (K * g_K * z₀^(K-1)) * δ ∈ 𝔪_L ⊆ wp(L)`!
  rw [← shiftPoly_eval]
  set q := shiftPoly g z₀
  have hq0 : q.eval 0 = g.eval z₀ := by rw [shiftPoly_eval, add_zero]
  rw [← hq0]
  -- Expand q(δ) - q(0) - (K * g_K * z₀^(K-1)) * δ = (q_1 - K g_K z₀^(K-1)) * δ + ∑_{n ≥ 2} q_n δ^n
  have hdecomp : q.eval δ - q.eval 0 - ((K : L) * g.coeff K * z₀ ^ (K - 1)) * δ =
      (q.coeff 1 - (K : L) * g.coeff K * z₀ ^ (K - 1)) * δ +
      ∑ n ∈ q.support.filter (fun n => 2 ≤ n), q.coeff n * δ ^ n := by
    rw [Polynomial.eval_eq_sum, ← Polynomial.coeff_zero_eq_eval_zero]
    unfold Polynomial.sum
    have hsplit : q.support = (q.support.filter (fun n => n < 2)) ∪
        (q.support.filter (fun n => 2 ≤ n)) := by
      ext n; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · intro hn; by_cases h2 : n < 2 <;> [exact Or.inl ⟨hn, h2⟩; exact Or.inr ⟨hn, by omega⟩]
      · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
    have hdisj : Disjoint (q.support.filter (fun n => n < 2)) (q.support.filter (fun n => 2 ≤ n)) := by
      rw [Finset.disjoint_filter]; intro n _ h1 h2; omega
    conv_lhs => rw [hsplit, Finset.sum_union hdisj]
    have hsmall : ∑ n ∈ q.support.filter (fun n => n < 2), q.coeff n * δ ^ n =
        q.coeff 0 + q.coeff 1 * δ := by
      have hsub : q.support.filter (fun n => n < 2) ⊆ {0, 1} := by
        intro n hn; have := (Finset.mem_filter.mp hn).2; simp; omega
      rw [Finset.sum_subset hsub]
      · simp
      · intro n _ hnot
        have hc : q.coeff n = 0 := by
          by_contra hne
          apply hnot
          refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hne, ?_⟩
          simp at *; omega
        simp [hc]
    rw [hsmall]; ring
  rw [ASEq, show q.eval δ - (q.eval 0 + (K : L) * g.coeff K * z₀ ^ (K - 1) * δ) =
      q.eval δ - q.eval 0 - (K : L) * g.coeff K * z₀ ^ (K - 1) * δ by ring, hdecomp]
  apply hHensel
  rw [val_lt_one_iff_hasValGt_zero]
  have hterm_gt : ∀ (k n : ℕ), k ∈ g.support → 1 ≤ n → n ≤ k → ¬ (n = 1 ∧ k = K) →
      HasValGt v (((Nat.choose k n : ℕ) : L) * g.coeff k * z₀ ^ (k - n) * δ ^ n) 0 := by
    intro k n hk hn hnk hnot
    have hkD : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk).trans hgdeg
    have hk1 : 1 ≤ k := le_trans hn hnk
    by_cases hd : p ∣ k
    · have h0 : g.coeff k = 0 := asReduce_coeff_dvd p h (by omega) hd
      simp [h0, hasValGt_zero]
    · have hch := hasValGe_natCast v p (Nat.choose k n)
      have hz_pow : HasValGe v (z₀ ^ (k - n)) (((k - n : ℕ) : ℝ) * (τ - ε)) :=
        hasValGe_pow v (Or.inr hz₀.ge) (k - n)
      have hδ_pow : HasValGt v (δ ^ n) ((n : ℝ) * (τ + ((K : ℝ) - 3 / 2) * ε)) :=
        hasValGt_pow v hδ hn
      have hsub : ((k - n : ℕ) : ℝ) = (k : ℝ) - (n : ℝ) := Nat.cast_sub hnk
      by_cases hkK : K < k
      · have hgk := hhigh k hkK hd
        have hmul := hasValGt_mul_of_ge_gt v (hasValGe_mul v (hasValGe_mul v hch hgk) hz_pow) hδ_pow
        apply hasValGt_mono v _ hmul
        rw [zero_add, hsub]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hkDr : (k : ℝ) ≤ (D : ℝ) := by exact_mod_cast hkD
        have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        have h1 : (k : ℝ) * ε ≤ (D : ℝ) * ε := mul_le_mul_of_nonneg_right hkDr hε.le
        have h2 : (0 : ℝ) ≤ (n : ℝ) * ((K : ℝ) - 1 / 2) * ε :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) hε.le
        linarith
      · have hgk := hcol k hk1 hd
        have hmul := hasValGt_mul_of_ge_gt v (hasValGe_mul v (hasValGe_mul v hch hgk) hz_pow) hδ_pow
        apply hasValGt_mono v _ hmul
        rw [zero_add, hsub]
        have hk_le : k ≤ K := Nat.le_of_not_lt hkK
        rcases eq_or_lt_of_le hn with rfl | hn2
        · -- n = 1, so k < K (since ¬(n = 1 ∧ k = K))
          have hkr : (k : ℝ) ≤ (K : ℝ) - 1 := by
            have : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (show k + 1 ≤ K by omega)
            linarith
          nlinarith
        · -- n ≥ 2, k ≤ K
          have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have hkr : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_le
          have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
          have h1 : (k : ℝ) ≤ (n : ℝ) * ((K : ℝ) - 1 / 2) := by nlinarith
          have h2 : (0 : ℝ) ≤ ((n : ℝ) * ((K : ℝ) - 1 / 2) - (k : ℝ)) * ε :=
            mul_nonneg (by linarith) hε.le
          linarith
  apply hasValGt_add
  · -- Linear discrepancy term `(q_1 - K g_K z₀^(K-1)) * δ`
    have hq1 : q.coeff 1 - (K : L) * g.coeff K * z₀ ^ (K - 1) =
        ∑ k ∈ g.support.erase K, if 1 ≤ k then ((Nat.choose k 1 : ℕ) : L) * g.coeff k * z₀ ^ (k - 1) else 0 := by
      dsimp only [q]
      rw [coeff_shiftPoly]
      by_cases hKmem : K ∈ g.support
      · rw [← Finset.add_sum_erase _ _ hKmem, ite_eq_left_iff.mpr (fun h => absurd (show 1 ≤ K by omega) h),
          Nat.choose_one_right]; ring
      · have hgK0 : g.coeff K = 0 := by simpa [Polynomial.mem_support_iff] using hKmem
        rw [hgK0, mul_zero, zero_mul, sub_zero, Finset.erase_eq_of_notMem hKmem]
    rw [hq1, Finset.sum_mul]
    apply hasValGt_sum
    intro k hk
    have hk_ne : k ≠ K := (Finset.mem_erase.mp hk).1
    have hk_mem : k ∈ g.support := (Finset.mem_erase.mp hk).2
    split_ifs with h1k
    · simpa [pow_one] using hterm_gt k 1 hk_mem le_rfl h1k (fun h => hk_ne h.2)
    · simp [hasValGt_zero]
  · -- Nonlinear terms `n ≥ 2`
    apply hasValGt_sum
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_filter.mp hn).2
    dsimp only [q]
    rw [coeff_shiftPoly, Finset.sum_mul]
    apply hasValGt_sum
    intro k hk
    split_ifs with hnk
    · exact hterm_gt k n hk (by omega) hnk (fun h => by omega)
    · simp [hasValGt_zero]

/-- **Block-1 Freezing Lemma:** For a polynomial `h` with critical invariants `≤ (τ, K)` (`K ≥ 1`),
high-term margin `η₀`, basepoint `v_add(z₁) = τ - ε'` (`0 < ε'`, `2 D ε' < η₀`), and
`σ₁ = τ + (K - 3/4) ε'`, `shiftPoly h z₁` is collapsed at `σ₁`! -/
theorem block1_shift_collapsed {h : Polynomial L} {D K : ℕ} {τ ε' η₀ : ℝ}
    (hdeg : h.natDegree ≤ D) (hK : 1 ≤ K) (hε : 0 < ε') (hη : (D : ℝ) * ε' < η₀)
    (hcol : IsCollapsedAt v p h τ)
    (hhigh : ∀ k : ℕ, K < k → ¬ p ∣ k → HasValGe v ((asReduce p h).coeff k) (-(k : ℝ) * τ + η₀))
    {z₁ : L} (hz₁ : addVal v z₁ = τ - ε') :
    IsCollapsedAt v p (shiftPoly h z₁) (τ + ((K : ℝ) - 3 / 4) * ε') := by
  let g := asReduce p h
  have hgdeg : g.natDegree ≤ D := (asReduce_natDegree_le p h).trans hdeg
  apply isCollapsedAt_of_asEq_poly v p (shiftPoly_asReduce_sub_wp p h z₁)
  apply isCollapsedAt_of_all_coeffs v p
  intro n hn
  rw [coeff_shiftPoly]
  apply hasValGe_sum
  intro k hk
  split_ifs with hnk
  · have hkD : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk).trans hgdeg
    have hk1 : 1 ≤ k := le_trans hn hnk
    by_cases hd : p ∣ k
    · have h0 : g.coeff k = 0 := asReduce_coeff_dvd p h (by omega) hd
      change HasValGe v (_ * g.coeff k * _) _
      simp [h0, hasValGe_zero]
    · have hch := hasValGe_natCast v p (Nat.choose k n)
      have hz_pow : HasValGe v (z₁ ^ (k - n)) (((k - n : ℕ) : ℝ) * (τ - ε')) :=
        hasValGe_pow v (Or.inr hz₁.ge) (k - n)
      have hsub : ((k - n : ℕ) : ℝ) = (k : ℝ) - (n : ℝ) := Nat.cast_sub hnk
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      by_cases hkK : K < k
      · have hgk := hhigh k hkK hd
        have hmul := hasValGe_mul v (hasValGe_mul v hch hgk) hz_pow
        apply hasValGe_mono v _ hmul
        rw [zero_add, hsub]
        have hkDr : (k : ℝ) ≤ (D : ℝ) := by exact_mod_cast hkD
        have h1 : (k : ℝ) * ε' ≤ (D : ℝ) * ε' := mul_le_mul_of_nonneg_right hkDr hε.le
        have h2 : (0 : ℝ) ≤ (n : ℝ) * ((K : ℝ) + 1 / 4) * ε' := by positivity
        linarith
      · have hgk := hcol k hk1 hd
        have hmul := hasValGe_mul v (hasValGe_mul v hch hgk) hz_pow
        apply hasValGe_mono v _ hmul
        rw [zero_add, hsub]
        have hkr : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hkK)
        have h1 : (k : ℝ) ≤ (n : ℝ) * ((K : ℝ) + 1 / 4) := by nlinarith
        have h2 : (0 : ℝ) ≤ ((n : ℝ) * ((K : ℝ) + 1 / 4) - (k : ℝ)) * ε' :=
          mul_nonneg (by linarith) hε.le
        linarith
  · exact hasValGe_zero v _

/-- **Complement-Survival Lemma (Same Critical Radius, Strictly Higher Top Degree):**
If `h` has critical radius `τ` and top critical degree `K > K₁` (`1 ≤ K₁`), high-term margin `η₀`,
and `v_add(z₁) = τ - ε'` (`0 < ε'`, `D ε' < η₀`), then `shiftPoly h z₁` is **NOT** collapsed at
`σ₁ = τ + (K₁ - 3/4) ε'` because its reduced linear coefficient has exact valuation `-τ - (K - 1) ε' < -σ₁`! -/
theorem complement_shift_not_collapsed {h : Polynomial L} {D K₁ : ℕ} {τ ε' η₀ : ℝ}
    (hdeg : h.natDegree ≤ D) (hK₁ : 1 ≤ K₁) (hε : 0 < ε') (hη : (D : ℝ) * ε' < η₀)
    (hne : (activeExps p h).Nonempty)
    (hrho : critRadius v p h hne = τ) (hKgt : K₁ < topCritDeg v p h hne)
    (hhigh : ∀ k : ℕ, topCritDeg v p h hne < k → ¬ p ∣ k →
      HasValGe v ((asReduce p h).coeff k) (-(k : ℝ) * τ + η₀))
    {z₁ : L} (hz₁_ne : z₁ ≠ 0) (hz₁ : addVal v z₁ = τ - ε') :
    ¬ IsCollapsedAt v p (shiftPoly h z₁) (τ + ((K₁ : ℝ) - 3 / 4) * ε') := by
  let g := asReduce p h
  have hgdeg : g.natDegree ≤ D := (asReduce_natDegree_le p h).trans hdeg
  obtain ⟨hK1, hKnd, hKne, hKval, hcol, _⟩ := topCritDeg_spec v p h hne
  set K := topCritDeg v p h hne
  rw [hrho] at hKval hcol
  -- If `shiftPoly h z₁` were collapsed at σ₁, so would `shiftPoly g z₁`!
  intro hcol_h
  have hwp : InWP p (shiftPoly g z₁ - shiftPoly h z₁) := by
    have h1 := shiftPoly_asReduce_sub_wp p h z₁
    have hneg : shiftPoly g z₁ - shiftPoly h z₁ = -(shiftPoly h z₁ - shiftPoly g z₁) := by ring
    rw [hneg]; exact inWP_neg p h1
  have hcol_g : IsCollapsedAt v p (shiftPoly g z₁) (τ + ((K₁ : ℝ) - 3 / 4) * ε') :=
    isCollapsedAt_of_asEq_poly v p hwp hcol_h
  -- Inspect `j = 1` of `asReduce p (shiftPoly g z₁)`:
  have h1nd : ¬ p ∣ 1 := (Fact.out : p.Prime).not_dvd_one
  have hge1 := hcol_g 1 le_rfl h1nd
  -- Compute exact valuation of `(asReduce p (shiftPoly g z₁)).coeff 1`!
  set q := shiftPoly g z₁
  have hqdeg : q.natDegree ≤ D := (shiftPoly_natDegree_le g z₁).trans hgdeg
  -- Write `(asReduce p q).coeff 1 = q.coeff 1 + ∑_{n ∈ q.support.erase 1, splitP n = (_, 1)} frobInv e (q.coeff n)`
  -- More directly: from definition of asReduce:
  -- `(asReduce p q).coeff 1 = ∑ n ∈ q.support, if (splitP p n).2 = 1 then frobInv (splitP p n).1 (q.coeff n) else 0`
  -- Split off `n = 1` (gives `q.coeff 1`), and inside `q.coeff 1` split off `k = K` (gives `K * g_K * z₁^(K-1)`)!
  let lead : L := (K : L) * g.coeff K * z₁ ^ (K - 1)
  have hKL_ne : (K : L) ≠ 0 := by
    intro hz
    rw [← zcast_natCast p K] at hz
    have h0 : (K : ZMod p) = 0 := (ZMod.castHom (dvd_refl p) L).injective (by simpa [zcast] using hz)
    exact hKnd ((ZMod.natCast_eq_zero_iff K p).mp h0)
  have hlead_ne : lead ≠ 0 := mul_ne_zero (mul_ne_zero hKL_ne hKne) (pow_ne_zero _ hz₁_ne)
  have hlead_val : addVal v lead = -τ - ((K : ℝ) - 1) * ε' := by
    dsimp only [lead]
    rw [addVal_mul v (mul_ne_zero hKL_ne hKne) (pow_ne_zero _ hz₁_ne),
      addVal_mul v hKL_ne hKne, addVal_natCast_of_not_dvd v p hKnd, hKval,
      addVal_pow v hz₁_ne (K - 1), hz₁, Nat.cast_sub hK1]
    push_cast; ring
  -- Show `(asReduce p q).coeff 1 - lead` has `HasValGt v _ (-τ - (K - 1) * ε')`!
  have hq1_rem : HasValGt v (q.coeff 1 - lead) (-τ - ((K : ℝ) - 1) * ε') := by
    have hq1 : q.coeff 1 - lead =
        ∑ k ∈ g.support.erase K, if 1 ≤ k then ((Nat.choose k 1 : ℕ) : L) * g.coeff k * z₁ ^ (k - 1) else 0 := by
      dsimp only [q, lead]
      rw [coeff_shiftPoly]
      have hKmem : K ∈ g.support := Polynomial.mem_support_iff.mpr hKne
      rw [← Finset.add_sum_erase _ _ hKmem, ite_eq_left_iff.mpr (fun h => absurd hK1 h),
        Nat.choose_one_right]; ring
    rw [hq1]
    apply hasValGt_sum
    intro k hk
    have hk_ne : k ≠ K := (Finset.mem_erase.mp hk).1
    have hk_mem : k ∈ g.support := (Finset.mem_erase.mp hk).2
    have hkD : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk_mem).trans hgdeg
    split_ifs with h1k
    · by_cases hd : p ∣ k
      · have h0 : g.coeff k = 0 := asReduce_coeff_dvd p h (by omega) hd
        simp [h0, hasValGt_zero]
      · have hch := hasValGe_natCast v p (Nat.choose k 1)
        have hz_pow : HasValGe v (z₁ ^ (k - 1)) (((k - 1 : ℕ) : ℝ) * (τ - ε')) :=
          hasValGe_pow v (Or.inr hz₁.ge) (k - 1)
        have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub h1k
        by_cases hkK : K < k
        · have hgk := hhigh k hkK hd
          have hmul := hasValGe_mul v (hasValGe_mul v hch hgk) hz_pow
          apply hasValGe_imp_hasValGt v _ hmul
          rw [zero_add, hsub]
          have hkDr : (k : ℝ) ≤ (D : ℝ) := by exact_mod_cast hkD
          have hK1r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
          nlinarith
        · have hklt : k < K := lt_of_le_of_ne (Nat.le_of_not_lt hkK) hk_ne
          have hgk := hcol k h1k hd
          have hmul := hasValGe_mul v (hasValGe_mul v hch hgk) hz_pow
          apply hasValGe_imp_hasValGt v _ hmul
          rw [zero_add, hsub]
          have hkr : (k : ℝ) < (K : ℝ) := by exact_mod_cast hklt
          nlinarith
    · exact hasValGt_zero v _
  -- Show higher peeled terms `n = p^e` (`e ≥ 1`) also have `HasValGt v _ (-τ - (K - 1) * ε')`!
  have hpeel_gt : ∀ n ∈ q.support.erase 1,
      HasValGt v (if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (q.coeff n) else 0)
        (-τ - ((K : ℝ) - 1) * ε') := by
    intro n hn
    have hn_ne1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
    split_ifs with hsp
    · set e := (splitP p n).1
      have hspec := (splitP_spec p n).1
      have hn_eq : n = p ^ e := by rw [hspec, hsp, mul_one]
      have he1 : 1 ≤ e := by
        by_contra! h0
        have hez : e = 0 := by omega
        rw [hez, pow_zero] at hn_eq
        exact hn_ne1 hn_eq
      have hpe2 : (2 : ℝ) ≤ (p : ℝ) ^ e := by
        have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
        have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (Fact.out : p.Prime).pos he1
        have h2 : 2 ≤ p ^ e := le_trans hp2 (by simpa [pow_one] using h1)
        exact_mod_cast h2
      have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := by linarith
      -- First bound `q.coeff n` from below via `coeff_shiftPoly`:
      have hqn_ge : HasValGe v (q.coeff n)
          (min (-(n : ℝ) * τ - ((K : ℝ) - (n : ℝ)) * ε') (-(n : ℝ) * τ + (η₀ - (D : ℝ) * ε'))) := by
        dsimp only [q]
        rw [coeff_shiftPoly]
        apply hasValGe_sum
        intro k hk
        split_ifs with hnk
        · have hkD : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk).trans hgdeg
          have hn_pos : 1 ≤ n := by rw [hn_eq]; exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
          have hk1 : 1 ≤ k := le_trans hn_pos hnk
          by_cases hd : p ∣ k
          · have h0 : g.coeff k = 0 := asReduce_coeff_dvd p h (by omega) hd
            simp [h0, hasValGe_zero]
          · have hch := hasValGe_natCast v p (Nat.choose k n)
            have hz_pow : HasValGe v (z₁ ^ (k - n)) (((k - n : ℕ) : ℝ) * (τ - ε')) :=
              hasValGe_pow v (Or.inr hz₁.ge) (k - n)
            have hsub : ((k - n : ℕ) : ℝ) = (k : ℝ) - (n : ℝ) := Nat.cast_sub hnk
            by_cases hkK : K < k
            · have hgk := hhigh k hkK hd
              have hmul := hasValGe_mul v (hasValGe_mul v hch hgk) hz_pow
              apply hasValGe_mono v (min_le_right _ _) (hasValGe_mono v _ hmul)
              rw [zero_add, hsub]
              have hkDr : (k : ℝ) ≤ (D : ℝ) := by exact_mod_cast hkD
              have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
              nlinarith
            · have hgk := hcol k hk1 hd
              have hmul := hasValGe_mul v (hasValGe_mul v hch hgk) hz_pow
              apply hasValGe_mono v (min_le_left _ _) (hasValGe_mono v _ hmul)
              rw [zero_add, hsub]
              have hkr : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hkK)
              nlinarith
        · exact hasValGe_zero v _
      have hfrob := hasValGe_frobInv v p e hqn_ge
      apply hasValGe_imp_hasValGt v _ hfrob
      rw [lt_div_iff₀ hpe_pos]
      have hnr : (n : ℝ) = (p : ℝ) ^ e := by exact_mod_cast hn_eq
      rw [hnr]
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 2 ≤ K by omega)
      apply lt_min
      · -- (-τ - (K - 1) ε') * p^e < -p^e τ - (K - p^e) ε'  <=>  (K - p^e) < (K - 1) * p^e
        -- Note (K - 1)*p^e - (K - p^e) = K*(p^e - 1) > 0 since K ≥ 2, p^e ≥ 2!
        have hpos_prod : (0 : ℝ) < (K : ℝ) * ((p : ℝ) ^ e - 1) * ε' :=
          mul_pos (mul_pos (by linarith) (by linarith)) hε
        linarith
      · -- (-τ - (K - 1) ε') * p^e < -p^e τ + (η₀ - D ε')
        have hpos_prod : (0 : ℝ) < ((K : ℝ) - 1) * (p : ℝ) ^ e * ε' :=
          mul_pos (mul_pos (by linarith) hpe_pos) hε
        linarith
    · exact hasValGt_zero v _
  -- Combine `lead` + `q.coeff 1 - lead` + `peeled sum`!
  have hcoeff1_eq : (asReduce p q).coeff 1 =
      lead + ((q.coeff 1 - lead) +
        ∑ n ∈ q.support.erase 1, if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (q.coeff n) else 0) := by
    unfold asReduce
    rw [coeff_finset_sum]
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases h1mem : (1 : ℕ) ∈ q.support
    · rw [← Finset.add_sum_erase _ _ h1mem, splitP_of_not_dvd p h1nd, ite_eq_left_iff.mpr (fun h => absurd rfl h),
        frobInv_zero]
      ring
    · have hq1z : q.coeff 1 = 0 := by simpa [Polynomial.mem_support_iff] using h1mem
      rw [hq1z, Finset.erase_eq_of_notMem h1mem]
      ring
  have hrem_gt : HasValGt v ((q.coeff 1 - lead) +
      ∑ n ∈ q.support.erase 1, if (splitP p n).2 = 1 then frobInv p (splitP p n).1 (q.coeff n) else 0)
      (addVal v lead) := by
    rw [hlead_val]
    exact hasValGt_add v hq1_rem (hasValGt_sum v _ _ _ hpeel_gt)
  obtain ⟨hc1_ne, hc1_val⟩ := addVal_add_eq_of_hasValGt v hlead_ne hrem_gt
  rw [← hcoeff1_eq] at hc1_ne hc1_val
  have hle_val := hge1.resolve_left hc1_ne
  rw [hc1_val, hlead_val] at hle_val
  have hKge : (K₁ : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hKgt
  simp only [Nat.cast_one, neg_mul, one_mul] at hle_val
  nlinarith

/-- **Full Non-Resonant Simultaneous Surjectivity (Strong Induction on `m`):**
If `h : Fin m → Polynomial L` has `h_i(0) = 0` and `collapsedSubspace v p h σ = ⊥` (every nonzero
`𝔽_p`-linear combination has critical radius `> σ`), then for EVERY target `α : Fin m → L`,
there exists ONE shared witness `Z` with `v_add(Z) > σ` solving `[h_i(Z)] = [α_i]` for ALL `i`! -/
theorem nonresonant_zero_ball_surjective
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1) :
    ∀ (m : ℕ) (h : Fin m → Polynomial L) (σ : ℝ),
      (∀ i : Fin m, (h i).eval 0 = 0) →
      collapsedSubspace v p h σ = ⊥ →
      ∀ α : Fin m → L,
        ∃ Z : L, HasValGt v Z σ ∧ ∀ i : Fin m, ASEq p ((h i).eval Z) (α i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h σ h0 hbot α
    classical
    rcases eq_or_ne m 0 with rfl | hm0
    · exact ⟨0, hasValGt_zero v σ, fun i => i.elim0⟩
    -- Nonzero directions S = 𝔽_p^m \ {0}
    let S : Finset (Fin m → ZMod p) := Finset.univ.erase 0
    have hSne : S.Nonempty := by
      let e0 : Fin m → ZMod p := fun i => if i = ⟨0, Nat.pos_of_ne_zero hm0⟩ then 1 else 0
      refine ⟨e0, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      intro hz; have := congrFun hz ⟨0, Nat.pos_of_ne_zero hm0⟩; simp [e0] at this
    have hnc (c : Fin m → ZMod p) (hc : c ≠ 0) : ¬ IsCollapsedAt v p (linComb p h c) σ := by
      intro hcol
      have hmem : c ∈ collapsedSubspace v p h σ := hcol
      rw [hbot, Submodule.mem_bot] at hmem
      exact hc hmem
    have hact (c : Fin m → ZMod p) (hc : c ≠ 0) : (activeExps p (linComb p h c)).Nonempty :=
      activeExps_nonempty_of_not_collapsed v p (hnc c hc)
    -- Critical radius ρ(c) and top critical degree κ(c) for every c ≠ 0
    let ρ : (Fin m → ZMod p) → ℝ := fun c =>
      if hc : c ≠ 0 then critRadius v p (linComb p h c) (hact c hc) else σ
    let κ : (Fin m → ZMod p) → ℕ := fun c =>
      if hc : c ≠ 0 then topCritDeg v p (linComb p h c) (hact c hc) else 0
    have hρ_eq (c : Fin m → ZMod p) (hc : c ≠ 0) :
        ρ c = critRadius v p (linComb p h c) (hact c hc) := by
      dsimp only [ρ]; split_ifs; rfl
    have hκ_eq (c : Fin m → ZMod p) (hc : c ≠ 0) :
        κ c = topCritDeg v p (linComb p h c) (hact c hc) := by
      dsimp only [κ]; split_ifs; rfl
    -- Minimal critical radius τ₁ > σ
    let τ₁ : ℝ := S.inf' hSne ρ
    have hστ₁ : σ < τ₁ := by
      rw [Finset.lt_inf'_iff hSne]
      intro c hc
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
      rw [hρ_eq c hc0]
      by_contra! hle
      exact hnc c hc0 ((isCollapsedAt_iff_critRadius_le v p (hact c hc0) σ).mpr hle)
    have hτ₁_le (c : Fin m → ZMod p) (hc : c ≠ 0) : τ₁ ≤ ρ c :=
      Finset.inf'_le ρ (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)
    -- Directions attaining τ₁: S₁ = {c ∈ S | ρ c = τ₁}
    let S₁ : Finset (Fin m → ZMod p) := S.filter (fun c => ρ c = τ₁)
    have hS₁ne : S₁.Nonempty := by
      obtain ⟨c, hc, heq⟩ := Finset.exists_mem_eq_inf' hSne ρ
      exact ⟨c, Finset.mem_filter.mpr ⟨hc, heq.symm⟩⟩
    -- Minimal top critical degree K₁ on S₁
    let K₁ : ℕ := S₁.inf' hS₁ne κ
    obtain ⟨c₀, hc₀_mem, hc₀_K⟩ := Finset.exists_mem_eq_inf' hS₁ne κ
    have hc₀_ne : c₀ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hc₀_mem).1).1
    have hc₀_ρ : ρ c₀ = τ₁ := (Finset.mem_filter.mp hc₀_mem).2
    have hK₁_spec := topCritDeg_spec v p (linComb p h c₀) (hact c₀ hc₀_ne)
    have hK₁_eq : K₁ = topCritDeg v p (linComb p h c₀) (hact c₀ hc₀_ne) := by
      dsimp only [K₁]
      rw [hc₀_K, hκ_eq c₀ hc₀_ne]
    have hK₁_ge1 : 1 ≤ K₁ := hK₁_eq ▸ hK₁_spec.1
    have hK₁_nd : ¬ p ∣ K₁ := hK₁_eq ▸ hK₁_spec.2.1
    -- Bottom lexicographic subspace V₁ = { c : collapsed at τ₁ ∧ ∀ j > K₁, p ∤ j → v_add(b_j) > -j τ₁ }
    let V₁ : Submodule (ZMod p) (Fin m → ZMod p) :=
      { carrier := { c | IsCollapsedAt v p (linComb p h c) τ₁ ∧
            ∀ j : ℕ, K₁ < j → ¬ p ∣ j → HasValGt v ((asReduce p (linComb p h c)).coeff j) (-(j : ℝ) * τ₁) }
        zero_mem' := by
          have hz : linComb p h 0 = 0 := by simp [linComb]
          refine ⟨by rw [hz]; exact isCollapsedAt_zero v p τ₁, fun j _ _ => ?_⟩
          rw [hz, asReduce_zero, Polynomial.coeff_zero]; exact hasValGt_zero v _
        add_mem' := by
          rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
          refine ⟨by rw [linComb_add]; exact isCollapsedAt_add v p ha1 hb1, fun j hj hnd => ?_⟩
          rw [linComb_add, asReduce_add, Polynomial.coeff_add]
          exact hasValGt_add v (ha2 j hj hnd) (hb2 j hj hnd)
        smul_mem' := by
          rintro a c ⟨hc1, hc2⟩
          refine ⟨by rw [linComb_smul]; exact isCollapsedAt_zcast_smul v p a hc1, fun j hj hnd => ?_⟩
          rw [linComb_smul, asReduce_zcast_smul, Polynomial.coeff_C_mul]
          simpa using hasValGt_mul_of_ge_gt v (hasValGe_zcast v p a) (hc2 j hj hnd) }
    have hV₁_ne : V₁ ≠ ⊥ := by
      intro hVbot
      have hc₀_in : c₀ ∈ V₁ := by
        have hsp := topCritDeg_spec v p (linComb p h c₀) (hact c₀ hc₀_ne)
        have hρ0 : critRadius v p (linComb p h c₀) (hact c₀ hc₀_ne) = τ₁ := (hρ_eq c₀ hc₀_ne).symm.trans hc₀_ρ
        rw [hρ0, ← hK₁_eq] at hsp
        exact ⟨hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
      rw [hVbot, Submodule.mem_bot] at hc₀_in
      exact hc₀_ne hc₀_in
    -- Split 𝔽_p^m = V₁ ⊕ W₁ with finite bases b₁ : Fin d₁ → _, b₂ : Fin d₂ → _
    obtain ⟨d₁, d₂, b₁, b₂, hdim, hb₁_mem, hb₁_ind, hb₂_out, hspan, hd₁_pos⟩ :=
      submodule_finBasis_split p V₁
    have hd₁_gt0 : 0 < d₁ := hd₁_pos hV₁_ne
    have hd₂_lt : d₂ < m := by omega
    -- Uniform degree bound D ≥ 1 for all combinations linComb p h c
    let D : ℕ := max 1 (Finset.univ.sup (fun i : Fin m => (h i).natDegree))
    have hD1 : 1 ≤ D := le_max_left _ _
    have hdeg_comb (c : Fin m → ZMod p) : (linComb p h c).natDegree ≤ D := by
      unfold linComb
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i _ => ?_⟩
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((Finset.le_sup (f := fun j : Fin m => (h j).natDegree) (Finset.mem_univ i)).trans
          (le_max_right _ _))
    -- Every nonzero c ∈ V₁ has exact valuation -K₁ τ₁ at K₁
    have hV₁_hom : ∀ c : Fin m → ZMod p, c ∈ V₁ → c ≠ 0 →
        (asReduce p (linComb p h c)).coeff K₁ ≠ 0 ∧
        addVal v ((asReduce p (linComb p h c)).coeff K₁) = -(K₁ : ℝ) * τ₁ := by
      intro c hcV hc0
      have hρle : critRadius v p (linComb p h c) (hact c hc0) ≤ τ₁ :=
        (isCollapsedAt_iff_critRadius_le v p (hact c hc0) τ₁).mp hcV.1
      have hρge : τ₁ ≤ critRadius v p (linComb p h c) (hact c hc0) := by
        rw [← hρ_eq c hc0]; exact hτ₁_le c hc0
      have hρeq : critRadius v p (linComb p h c) (hact c hc0) = τ₁ := le_antisymm hρle hρge
      have hcS₁ : c ∈ S₁ := Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ c⟩, (hρ_eq c hc0).trans hρeq⟩
      have hKle : K₁ ≤ topCritDeg v p (linComb p h c) (hact c hc0) := by
        rw [← hκ_eq c hc0]; exact Finset.inf'_le κ hcS₁
      have hsp := topCritDeg_spec v p (linComb p h c) (hact c hc0)
      have hKge : topCritDeg v p (linComb p h c) (hact c hc0) ≤ K₁ := by
        by_contra! hgt
        have hgt_val := hcV.2 _ hgt hsp.2.1
        have hval := hgt_val.resolve_left hsp.2.2.1
        rw [hsp.2.2.2.1, hρeq] at hval
        exact lt_irrefl _ hval
      have hKeq : topCritDeg v p (linComb p h c) (hact c hc0) = K₁ := le_antisymm hKge hKle
      rw [hKeq, hρeq] at hsp
      exact ⟨hsp.2.2.1, hsp.2.2.2.1⟩
    -- Compute uniform high-term margin η₀ > 0 over ALL c ∈ S₁ and all k > κ(c) with coeff ≠ 0!
    have hex_η₀ : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ c ∈ S₁, ∀ k : ℕ, κ c < k → ¬ p ∣ k →
        HasValGe v ((asReduce p (linComb p h c)).coeff k) (-(k : ℝ) * τ₁ + η₀) := by
      -- For each c ∈ S₁ and each k ≤ D, define margin_ck > 0
      let pairs : Finset ((Fin m → ZMod p) × ℕ) := S₁ ×ˢ Finset.range (D + 1)
      have hpne : pairs.Nonempty := ⟨(c₀, 0), Finset.mem_product.mpr ⟨hc₀_mem, Finset.mem_range.mpr (by omega)⟩⟩
      let gap : (Fin m → ZMod p) × ℕ → ℝ := fun ck =>
        if hcond : κ ck.1 < ck.2 ∧ ¬ p ∣ ck.2 ∧ (asReduce p (linComb p h ck.1)).coeff ck.2 ≠ 0 then
          addVal v ((asReduce p (linComb p h ck.1)).coeff ck.2) + (ck.2 : ℝ) * τ₁
        else 1
      let η₀ := pairs.inf' hpne gap
      have hη_pos : 0 < η₀ := by
        rw [Finset.lt_inf'_iff hpne]
        intro ck hck
        dsimp only [gap]
        split_ifs with hcond
        · have hcS₁ : ck.1 ∈ S₁ := (Finset.mem_product.mp hck).1
          have hc0 : ck.1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hcS₁).1).1
          have hcρ : ρ ck.1 = τ₁ := (Finset.mem_filter.mp hcS₁).2
          have hsp := topCritDeg_spec v p (linComb p h ck.1) (hact ck.1 hc0)
          have hρeq : critRadius v p (linComb p h ck.1) (hact ck.1 hc0) = τ₁ :=
            (hρ_eq ck.1 hc0).symm.trans hcρ
          have hgt := hsp.2.2.2.2.2 ck.2 (by rw [← hκ_eq ck.1 hc0]; exact hcond.1) hcond.2.1
          have hv := hgt.resolve_left hcond.2.2
          rw [hρeq] at hv
          linarith
        · norm_num
      refine ⟨η₀, hη_pos, fun c hc k hk hnd => ?_⟩
      by_cases hck : (asReduce p (linComb p h c)).coeff k = 0
      · exact Or.inl hck
      · right
        have hkD : k ≤ D :=
          (Polynomial.le_natDegree_of_mem_supp k (Polynomial.mem_support_iff.mpr hck)).trans
            ((asReduce_natDegree_le p _).trans (hdeg_comb c))
        have hmem : (c, k) ∈ pairs :=
          Finset.mem_product.mpr ⟨hc, Finset.mem_range.mpr (by omega)⟩
        have hle := Finset.inf'_le gap hmem
        have hcond : κ c < k ∧ ¬ p ∣ k ∧ (asReduce p (linComb p h c)).coeff k ≠ 0 := ⟨hk, hnd, hck⟩
        have hgap_eq : gap (c, k) = addVal v ((asReduce p (linComb p h c)).coeff k) + (k : ℝ) * τ₁ := by
          dsimp only [gap]; exact dite_eq_left_iff.mpr fun h0 => absurd hcond h0
        rw [hgap_eq] at hle
        linarith
    obtain ⟨η₀, hη₀_pos, hη₀_bound⟩ := hex_η₀
    -- Compute strict gap δτ > 0 for directions c ∈ S \ S₁ (those with ρ c > τ₁)
    have hex_δτ : ∃ δτ : ℝ, 0 < δτ ∧ ∀ c : Fin m → ZMod p, c ≠ 0 → τ₁ < ρ c → τ₁ + δτ ≤ ρ c := by
      let S₂ := S.filter (fun c => τ₁ < ρ c)
      by_cases hS₂ : S₂.Nonempty
      · let τ₂ := S₂.inf' hS₂ ρ
        have hlt : τ₁ < τ₂ := (Finset.lt_inf'_iff hS₂).mpr fun c hc => (Finset.mem_filter.mp hc).2
        refine ⟨τ₂ - τ₁, sub_pos.mpr hlt, fun c hc hgt => ?_⟩
        have hmem : c ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩, hgt⟩
        linarith [Finset.inf'_le ρ hmem]
      · refine ⟨1, zero_lt_one, fun c hc hgt => ?_⟩
        exfalso
        exact hS₂ ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩, hgt⟩⟩
    obtain ⟨δτ, hδτ_pos, hδτ_bound⟩ := hex_δτ
    -- Choose ε_ub > 0 small enough for all constraints!
    let fac : ℝ := ((K₁ : ℝ) - 3 / 4) + ((D : ℝ) - 1) * ((K₁ : ℝ) + 1 / 4) + 1
    have hfac_pos : 0 < fac := by
      have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁_ge1
      have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      dsimp only [fac]; nlinarith
    let ε_ub : ℝ := min (τ₁ - σ) (min (η₀ / (2 * (D : ℝ))) (δτ / fac))
    have hε_ub_pos : 0 < ε_ub := by
      have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      have hDpos : (0 : ℝ) < 2 * (D : ℝ) := by linarith
      exact lt_min (sub_pos.mpr hστ₁) (lt_min (div_pos hη₀_pos hDpos) (div_pos hδτ_pos hfac_pos))
    -- Pick z_base ≠ 0 with τ₁ - ε_ub < addVal v z_base < τ₁
    obtain ⟨z_base, hz_base_ne, hz_base_lo, hz_base_hi⟩ :=
      exists_addVal_between v p hNontriv (show τ₁ - ε_ub < τ₁ by linarith)
    let ε : ℝ := τ₁ - addVal v z_base
    have hε_pos : 0 < ε := sub_pos.mpr hz_base_hi
    have hε_lt : ε < ε_ub := by dsimp only [ε]; linarith
    -- Define Block-1 polynomials `g₁ i = linComb p h (b₁ i)` and targets `β₁ i`
    let g₁ : Fin d₁ → Polynomial L := fun i => linComb p h (b₁ i)
    let β₁ : Fin d₁ → L := fun i => ∑ k : Fin m, zcast p (b₁ i k) * α k
    let g₂ : Fin d₂ → Polynomial L := fun j => linComb p h (b₂ j)
    let β₂ : Fin d₂ → L := fun j => ∑ k : Fin m, zcast p (b₂ j k) * α k
    have hg₁_0 (i : Fin d₁) : (g₁ i).eval 0 = 0 := by
      dsimp only [g₁]; rw [linComb_eval]; simp only [h0, mul_zero, Finset.sum_const_zero]
    have hg₂_0 (j : Fin d₂) : (g₂ j).eval 0 = 0 := by
      dsimp only [g₂]; rw [linComb_eval]; simp only [h0, mul_zero, Finset.sum_const_zero]
    -- Helper: any combination `linComb p g₁ c` equals `linComb p h (∑ i, c i • b₁ i)`
    have hlin_g₁ (c : Fin d₁ → ZMod p) :
        linComb p g₁ c = linComb p h (∑ i : Fin d₁, c i • b₁ i) := by
      dsimp only [g₁]
      unfold linComb
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      have hcoef : ∑ i : Fin d₁, Polynomial.C (zcast p (c i) : L) * (Polynomial.C (zcast p (b₁ i k) : L) * h k) =
          Polynomial.C (zcast p ((∑ i : Fin d₁, c i • b₁ i) k) : L) * h k := by
        rw [Finset.sum_apply]
        have hcast : zcast p (∑ i : Fin d₁, (c i • b₁ i) k) =
            ∑ i : Fin d₁, (zcast p (c i) : L) * zcast p (b₁ i k) := by
          rw [zcast_sum]
          apply Finset.sum_congr rfl
          intro i _; exact zcast_mul p (c i) (b₁ i k)
        rw [hcast, map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _; rw [map_mul, mul_assoc]
      exact hcoef
    have hlin_g₂ (c : Fin d₂ → ZMod p) :
        linComb p g₂ c = linComb p h (∑ j : Fin d₂, c j • b₂ j) := by
      dsimp only [g₂]
      unfold linComb
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_apply]
      have hcast : zcast p (∑ j : Fin d₂, (c j • b₂ j) k) =
          ∑ j : Fin d₂, (zcast p (c j) : L) * zcast p (b₂ j k) := by
        rw [zcast_sum]
        apply Finset.sum_congr rfl
        intro j _; exact zcast_mul p (c j) (b₂ j k)
      rw [hcast, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _; rw [map_mul, mul_assoc]
    -- Reconstruct original m-row solution from (g₁, g₂) solution!
    have hreconstruct : ∀ Z : L,
        (∀ i : Fin d₁, ASEq p ((g₁ i).eval Z) (β₁ i)) →
        (∀ j : Fin d₂, ASEq p ((g₂ j).eval Z) (β₂ j)) →
        ∀ k : Fin m, ASEq p ((h k).eval Z) (α k) := by
      intro Z hZ₁ hZ₂ k
      let ek : Fin m → ZMod p := fun r => if r = k then 1 else 0
      obtain ⟨c₁, c₂, hek⟩ := hspan ek
      have heval_ek : (linComb p h ek).eval Z = (h k).eval Z := by
        rw [linComb_eval]
        have h1 : ∀ r : Fin m, zcast p (ek r) * (h r).eval Z = if r = k then (h k).eval Z else 0 := by
          intro r; dsimp only [ek]; by_cases hr : r = k
          · subst hr; simp
          · simp [hr]
        simp_rw [h1]; simp
      have hα_ek : ∑ r : Fin m, zcast p (ek r) * α r = α k := by
        have h1 : ∀ r : Fin m, zcast p (ek r) * α r = if r = k then α k else 0 := by
          intro r; dsimp only [ek]; by_cases hr : r = k
          · subst hr; simp
          · simp [hr]
        simp_rw [h1]; simp
      rw [← heval_ek, ← hα_ek, hek, linComb_add, Polynomial.eval_add, ← hlin_g₁, ← hlin_g₂,
        linComb_eval, linComb_eval]
      have hα_split : ∑ r : Fin m, zcast p ((∑ i : Fin d₁, c₁ i • b₁ i + ∑ j : Fin d₂, c₂ j • b₂ j) r) * α r =
          (∑ i : Fin d₁, zcast p (c₁ i) * β₁ i) + (∑ j : Fin d₂, zcast p (c₂ j) * β₂ j) := by
        simp only [Pi.add_apply, zcast_add, add_mul, Finset.sum_add_distrib]
        congr 1
        · simp only [β₁, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.sum_apply, zcast_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _; rw [Pi.smul_apply, smul_eq_mul, zcast_mul, mul_assoc]
        · simp only [β₂, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.sum_apply, zcast_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _; rw [Pi.smul_apply, smul_eq_mul, zcast_mul, mul_assoc]
      rw [hα_split]
      exact asEq_add p
        (asEq_sum p Finset.univ _ _ fun i _ => asEq_zcast_mul p (c₁ i) (hZ₁ i))
        (asEq_sum p Finset.univ _ _ fun j _ => asEq_zcast_mul p (c₂ j) (hZ₂ j))
    -- Solve Block 1 with exact valuation `z₁ ≠ 0` satisfying `τ₁ - ε ≤ addVal v z₁ < τ₁`!
    have hε_η : (D : ℝ) * ε < η₀ / 2 := by
      have h1 : ε < η₀ / (2 * (D : ℝ)) := hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
      have h2 := (lt_div_iff₀ (show (0 : ℝ) < 2 * (D : ℝ) by linarith)).mp h1
      linarith
    have hsolve_block1 : ∃ z₁ : L, z₁ ≠ 0 ∧ τ₁ - ε ≤ addVal v z₁ ∧ addVal v z₁ < τ₁ ∧
        ∀ i : Fin d₁, ASEq p ((g₁ i).eval z₁) (β₁ i) := by
      -- For every i : Fin d₁, b₁ i ∈ V₁, and b₁ i ≠ 0 (since b₁ is linearly independent)
      have hb₁_ne (i : Fin d₁) : b₁ i ≠ 0 := by
        intro hz
        let ei : Fin d₁ → ZMod p := fun r => if r = i then 1 else 0
        have h0 : ∑ r : Fin d₁, ei r • b₁ r = 0 := by
          have h1 : ∀ r : Fin d₁, ei r • b₁ r = if r = i then b₁ i else 0 := by
            intro r; dsimp only [ei]; by_cases hr : r = i
            · subst hr; simp
            · simp [hr]
          simp_rw [h1]; simp [hz]
        have hei0 := hb₁_ind ei h0
        have := congrFun hei0 i; simp [ei] at this
      have hb₁_S₁ (i : Fin d₁) : b₁ i ∈ S₁ := by
        have hcV := hb₁_mem i
        have hc0 := hb₁_ne i
        have hρle : critRadius v p (linComb p h (b₁ i)) (hact (b₁ i) hc0) ≤ τ₁ :=
          (isCollapsedAt_iff_critRadius_le v p (hact (b₁ i) hc0) τ₁).mp hcV.1
        have hρge : τ₁ ≤ critRadius v p (linComb p h (b₁ i)) (hact (b₁ i) hc0) := by
          rw [← hρ_eq (b₁ i) hc0]; exact hτ₁_le (b₁ i) hc0
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ _⟩,
          (hρ_eq (b₁ i) hc0).trans (le_antisymm hρle hρge)⟩
      have hb₁_κ (i : Fin d₁) : κ (b₁ i) = K₁ := by
        have hc0 := hb₁_ne i
        have hcV := hb₁_mem i
        have hKle : K₁ ≤ κ (b₁ i) := Finset.inf'_le κ (hb₁_S₁ i)
        have hKge : κ (b₁ i) ≤ K₁ := by
          rw [hκ_eq (b₁ i) hc0]
          have hsp := topCritDeg_spec v p (linComb p h (b₁ i)) (hact (b₁ i) hc0)
          have hρeq : critRadius v p (linComb p h (b₁ i)) (hact (b₁ i) hc0) = τ₁ :=
            (hρ_eq (b₁ i) hc0).symm.trans (Finset.mem_filter.mp (hb₁_S₁ i)).2
          by_contra! hgt
          have hv := (hcV.2 _ hgt hsp.2.1).resolve_left hsp.2.2.1
          rw [hsp.2.2.2.1, hρeq] at hv
          exact lt_irrefl _ hv
        exact le_antisymm hKge hKle
      -- Homogeneous valuation for `a i := (asReduce p (g₁ i)).coeff K₁`
      let a_top : Fin d₁ → L := fun i => (asReduce p (g₁ i)).coeff K₁
      have ha_hom : ∀ c : Fin d₁ → ZMod p, c ≠ 0 →
          (∑ i : Fin d₁, zcast p (c i) * a_top i) ≠ 0 ∧
          addVal v (∑ i : Fin d₁, zcast p (c i) * a_top i) = -(K₁ : ℝ) * τ₁ := by
        intro c hc
        let w := ∑ i : Fin d₁, c i • b₁ i
        have hwV : w ∈ V₁ := V₁.sum_mem fun i _ => V₁.smul_mem (c i) (hb₁_mem i)
        have hw0 : w ≠ 0 := fun hz => hc (hb₁_ind c hz)
        have hcomb_eq : ∑ i : Fin d₁, zcast p (c i) * a_top i = (asReduce p (linComb p h w)).coeff K₁ := by
          rw [← hlin_g₁ c]
          unfold linComb
          rw [asReduce_sum, coeff_finset_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [asReduce_zcast_smul, Polynomial.coeff_C_mul]
        rw [hcomb_eq]
        exact hV₁_hom w hwV hw0
      rcases eq_or_lt_of_le hK₁_ge1 with hK1_eq | hK1_ge2
      · -- Subcase K₁ = 1!
        have hK1_r : (K₁ : ℝ) = 1 := by exact_mod_cast hK1_eq.symm
        -- Solve linear part on `HasValGt v Z₀ (τ₁ - ε / 2)`
        have hind_lin : ∀ c : Fin d₁ → ZMod p, c ≠ 0 →
            ¬ HasValGe v (∑ i : Fin d₁, zcast p (c i) * a_top i) (-(τ₁ - ε / 2)) := by
          intro c hc hge
          obtain ⟨hne_c, hval_c⟩ := ha_hom c hc
          have h := hge.resolve_left hne_c
          rw [hval_c, hK1_r] at h
          linarith
        obtain ⟨Z₀, hZ₀_gt, hZ₀_eq⟩ :=
          linear_open_ball_surjective v p hNontriv a_top (τ₁ - ε / 2) hind_lin β₁
        -- Add exact-valuation kernel perturbation w with `τ₁ - ε < addVal v w < τ₁ - ε / 2`!
        have hpd_pos : (0 : ℝ) < (p : ℝ) ^ d₁ :=
          pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) d₁
        have hu_int : τ₁ - ε / (p : ℝ) ^ d₁ < τ₁ - ε / (2 * (p : ℝ) ^ d₁) := by
          have h1 : ε / (2 * (p : ℝ) ^ d₁) < ε / (p : ℝ) ^ d₁ := by
            rw [div_lt_div_iff₀ (by linarith) hpd_pos]; nlinarith
          linarith
        obtain ⟨u, hu0, hu_lo, hu_hi⟩ := exists_addVal_between v p hNontriv hu_int
        have hult : addVal v u < τ₁ := by
          have : 0 < ε / (2 * (p : ℝ) ^ d₁) := div_pos hε_pos (by linarith)
          linarith
        have ha_hom1 : ∀ c : Fin d₁ → ZMod p, c ≠ 0 →
            (∑ i : Fin d₁, zcast p (c i) * a_top i) ≠ 0 ∧
            addVal v (∑ i : Fin d₁, zcast p (c i) * a_top i) = -τ₁ := by
          intro c hc
          obtain ⟨h1, h2⟩ := ha_hom c hc
          exact ⟨h1, by rw [h2, hK1_r]; ring⟩
        obtain ⟨w, hw0, hw_val, hw_ann⟩ := kernel_perturbation_exact_val v p a_top τ₁ ha_hom1 hu0 hult
        have hw_lo : τ₁ - ε < addVal v w := by
          rw [hw_val]
          have h1 : τ₁ - addVal v u < ε / (p : ℝ) ^ d₁ := by linarith
          have h2 := (lt_div_iff₀ hpd_pos).mp h1
          linarith
        have hw_hi : addVal v w < τ₁ - ε / 2 := by
          rw [hw_val]
          have h1 : ε / (2 * (p : ℝ) ^ d₁) < τ₁ - addVal v u := by linarith
          have h2 := (div_lt_iff₀ (show (0 : ℝ) < 2 * (p : ℝ) ^ d₁ by linarith)).mp h1
          linarith
        -- Set z₁ := w + Z₀; since addVal v w < τ₁ - ε/2 < addVal v Z₀, addVal v z₁ = addVal v w!
        obtain ⟨hz₁_ne, hz₁_val⟩ :=
          addVal_add_eq_of_hasValGt v hw0 (hasValGt_mono v hw_hi.le hZ₀_gt)
        refine ⟨w + Z₀, hz₁_ne, by linarith, by linarith, fun i => ?_⟩
        -- Show `(g₁ i).eval (w + Z₀) ≡ a_top i * (w + Z₀) ≡ a_top i * Z₀ ≡ β₁ i`!
        apply asEq_trans p (asReduce_eval_asEq p (g₁ i) (w + Z₀))
        set ri := asReduce p (g₁ i)
        have hri0 : ri.coeff 0 = 0 := by
          rw [asReduce_coeff_zero, Polynomial.coeff_zero_eq_eval_zero]; exact hg₁_0 i
        have hlin_part : ASEq p (ri.eval (w + Z₀)) (a_top i * (w + Z₀)) := by
          rw [Polynomial.eval_eq_sum]
          unfold Polynomial.sum
          have hdiff : (∑ e ∈ ri.support, ri.coeff e * (w + Z₀) ^ e) - a_top i * (w + Z₀) =
              ∑ e ∈ ri.support.filter (fun e => 2 ≤ e), ri.coeff e * (w + Z₀) ^ e := by
            have hsplit : ri.support = (ri.support.filter (fun e => e < 2)) ∪
                (ri.support.filter (fun e => 2 ≤ e)) := by
              ext n; simp only [Finset.mem_union, Finset.mem_filter]; constructor
              · intro hn; by_cases h2 : n < 2 <;> [exact Or.inl ⟨hn, h2⟩; exact Or.inr ⟨hn, by omega⟩]
              · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
            have hdisj : Disjoint (ri.support.filter (fun e => e < 2)) (ri.support.filter (fun e => 2 ≤ e)) := by
              rw [Finset.disjoint_filter]; intro n _ h1 h2; omega
            conv_lhs => rw [hsplit, Finset.sum_union hdisj]
            have hsmall : ∑ e ∈ ri.support.filter (fun e => e < 2), ri.coeff e * (w + Z₀) ^ e =
                ri.coeff 0 + ri.coeff 1 * (w + Z₀) := by
              have hsub : ri.support.filter (fun e => e < 2) ⊆ {0, 1} := by
                intro n hn; have := (Finset.mem_filter.mp hn).2; simp; omega
              rw [Finset.sum_subset hsub]
              · simp
              · intro n _ hnot
                have hc : ri.coeff n = 0 := by
                  by_contra hne; apply hnot
                  refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hne, ?_⟩
                  simp at *; omega
                simp [hc]
            rw [hsmall, hri0, zero_add]
            have ha1 : ri.coeff 1 = a_top i := by dsimp only [a_top, ri]; rw [← hK1_eq]
            rw [ha1]; ring
          rw [ASEq, hdiff]
          apply hHensel
          rw [val_lt_one_iff_hasValGt_zero]
          apply hasValGt_sum
          intro e he
          have he_mem := (Finset.mem_filter.mp he).1
          have he2 : 2 ≤ e := (Finset.mem_filter.mp he).2
          by_cases hd : p ∣ e
          · have h0 : ri.coeff e = 0 := asReduce_coeff_dvd p (g₁ i) (by omega) hd
            simp [h0, hasValGt_zero]
          · have heK : κ (b₁ i) < e := by rw [hb₁_κ i, ← hK1_eq]; omega
            have hge := hη₀_bound (b₁ i) (hb₁_S₁ i) e heK hd
            have hz_ge : HasValGe v (w + Z₀) (τ₁ - ε) := Or.inr (by linarith)
            have hpow := hasValGe_pow v hz_ge e
            have hmul := hasValGe_mul v hge hpow
            apply hasValGe_imp_hasValGt v _ hmul
            have heD : e ≤ D := (Polynomial.le_natDegree_of_mem_supp e he_mem).trans
              ((asReduce_natDegree_le p _).trans (hdeg_comb (b₁ i)))
            have heDr : (e : ℝ) ≤ (D : ℝ) := by exact_mod_cast heD
            nlinarith
        apply asEq_trans p hlin_part
        rw [mul_add]
        have hw_as : ASEq p (a_top i * w) 0 := by simpa [ASEq] using hw_ann i
        simpa using asEq_add p hw_as (hZ₀_eq i)
      · -- Subcase K₁ ≥ 2! Fix basepoint z_base (addVal = τ₁ - ε), linearize on σ_lin = τ₁ + (K₁ - 3/2) ε!
        let σ_lin : ℝ := τ₁ + ((K₁ : ℝ) - 3 / 2) * ε
        let a_lin : Fin d₁ → L := fun i => (K₁ : L) * a_top i * z_base ^ (K₁ - 1)
        have hK₁L_ne : (K₁ : L) ≠ 0 := by
          intro hz
          rw [← zcast_natCast p K₁] at hz
          have h0 : (K₁ : ZMod p) = 0 := (ZMod.castHom (dvd_refl p) L).injective (by simpa [zcast] using hz)
          exact hK₁_nd ((ZMod.natCast_eq_zero_iff K₁ p).mp h0)
        have hind_lin : ∀ c : Fin d₁ → ZMod p, c ≠ 0 →
            ¬ HasValGe v (∑ i : Fin d₁, zcast p (c i) * a_lin i) (-σ_lin) := by
          intro c hc hge
          have hfac : ∑ i : Fin d₁, zcast p (c i) * a_lin i =
              (K₁ : L) * (∑ i : Fin d₁, zcast p (c i) * a_top i) * z_base ^ (K₁ - 1) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _; dsimp only [a_lin]; ring
          rw [hfac] at hge
          obtain ⟨hne_c, hval_c⟩ := ha_hom c hc
          have hprod_ne : (K₁ : L) * (∑ i : Fin d₁, zcast p (c i) * a_top i) * z_base ^ (K₁ - 1) ≠ 0 :=
            mul_ne_zero (mul_ne_zero hK₁L_ne hne_c) (pow_ne_zero _ hz_base_ne)
          have hval := hge.resolve_left hprod_ne
          rw [addVal_mul v (mul_ne_zero hK₁L_ne hne_c) (pow_ne_zero _ hz_base_ne),
            addVal_mul v hK₁L_ne hne_c, addVal_natCast_of_not_dvd v p hK₁_nd, hval_c,
            addVal_pow v hz_base_ne (K₁ - 1), Nat.cast_sub hK₁_ge1] at hval
          have hz_eq : addVal v z_base = τ₁ - ε := by dsimp only [ε]; ring
          rw [hz_eq] at hval
          dsimp only [σ_lin] at hval
          push_cast at hval
          linarith
        let adj : Fin d₁ → L := fun i => β₁ i - (g₁ i).eval z_base
        obtain ⟨δ₁, hδ₁_gt, hδ₁_eq⟩ :=
          linear_open_ball_surjective v p hNontriv a_lin σ_lin hind_lin adj
        have hσ_gt_zb : addVal v z_base < σ_lin := by
          have hK2r : (2 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK1_ge2
          dsimp only [σ_lin, ε]; nlinarith
        obtain ⟨hz₁_ne, hz₁_val⟩ :=
          addVal_add_eq_of_hasValGt v hz_base_ne (hasValGt_mono v hσ_gt_zb.le hδ₁_gt)
        refine ⟨z_base + δ₁, hz₁_ne, by rw [hz₁_val]; dsimp only [ε]; linarith,
          by rw [hz₁_val]; exact hz_base_hi, fun i => ?_⟩
        have hlin := eval_shift_linearize_asEq v p hHensel (hdeg_comb (b₁ i)) hK1_ge2 hε_pos
          (by linarith) (hb₁_mem i).1
          (fun k hk hnd => hη₀_bound (b₁ i) (hb₁_S₁ i) k (by rwa [hb₁_κ i]) hnd)
          hz_base_ne (by dsimp only [ε]; ring) hδ₁_gt
        apply asEq_trans p hlin
        have h2 := asEq_add p (asEq_refl p ((g₁ i).eval z_base)) (hδ₁_eq i)
        simpa [adj, a_lin, a_top] using h2
    obtain ⟨z₁, hz₁_ne, hz₁_lo, hz₁_hi, hz₁_sol⟩ := hsolve_block1
    -- If d₂ = 0, Block 1 IS the whole space; we are DONE!
    rcases eq_or_ne d₂ 0 with hd₂_0 | hd₂_ne
    · refine ⟨z₁, Or.inr ?_, hreconstruct z₁ hz₁_sol fun j => (hd₂_0 ▸ j).elim0⟩
      have h1 : ε < τ₁ - σ := hε_lt.trans_le (min_le_left _ _)
      linarith
    -- Otherwise d₂ < m! Freeze Block 1 at σ₁ = τ₁ + (K₁ - 3/4) ε' and recurse on g₂ shifted by z₁!
    let ε' : ℝ := τ₁ - addVal v z₁
    have hε'_pos : 0 < ε' := sub_pos.mpr hz₁_hi
    have hε'_le : ε' ≤ ε := by dsimp only [ε']; linarith
    let σ₁ : ℝ := τ₁ + ((K₁ : ℝ) - 3 / 4) * ε'
    -- Verify every g₁ i is collapsed around z₁ at radius σ₁!
    have hg₁_frozen (i : Fin d₁) : IsCollapsedAt v p (shiftPoly (g₁ i) z₁) σ₁ := by
      have hcV := hb₁_mem i
      have hc0 : b₁ i ≠ 0 := by
        intro hz
        let ei : Fin d₁ → ZMod p := fun r => if r = i then 1 else 0
        have h0 : ∑ r : Fin d₁, ei r • b₁ r = 0 := by
          have h1 : ∀ r : Fin d₁, ei r • b₁ r = if r = i then b₁ i else 0 := by
            intro r; dsimp only [ei]; by_cases hr : r = i
            · subst hr; simp
            · simp [hr]
          simp_rw [h1]; simp [hz]
        have := congrFun (hb₁_ind ei h0) i; simp [ei] at this
      have hcS₁ : b₁ i ∈ S₁ := by
        have hρle := (isCollapsedAt_iff_critRadius_le v p (hact (b₁ i) hc0) τ₁).mp hcV.1
        have hρge : τ₁ ≤ critRadius v p (linComb p h (b₁ i)) (hact (b₁ i) hc0) := by
          rw [← hρ_eq (b₁ i) hc0]; exact hτ₁_le (b₁ i) hc0
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ _⟩,
          (hρ_eq (b₁ i) hc0).trans (le_antisymm hρle hρge)⟩
      have hcκ : κ (b₁ i) = K₁ := by
        have hKle : K₁ ≤ κ (b₁ i) := Finset.inf'_le κ hcS₁
        have hKge : κ (b₁ i) ≤ K₁ := by
          rw [hκ_eq (b₁ i) hc0]
          have hsp := topCritDeg_spec v p (linComb p h (b₁ i)) (hact (b₁ i) hc0)
          have hρeq : critRadius v p (linComb p h (b₁ i)) (hact (b₁ i) hc0) = τ₁ :=
            (hρ_eq (b₁ i) hc0).symm.trans (Finset.mem_filter.mp hcS₁).2
          by_contra! hgt
          have hv := (hcV.2 _ hgt hsp.2.1).resolve_left hsp.2.2.1
          rw [hsp.2.2.2.1, hρeq] at hv
          exact lt_irrefl _ hv
        exact le_antisymm hKge hKle
      exact block1_shift_collapsed v p (hdeg_comb (b₁ i)) hK₁_ge1 hε'_pos
        (by have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D; nlinarith)
        hcV.1 (fun k hk hnd => hη₀_bound (b₁ i) hcS₁ k (by rwa [hcκ]) hnd)
        (by dsimp only [ε']; ring)
    -- Shifted complement polynomials with constant term removed:
    let g₂_sh : Fin d₂ → Polynomial L := fun j =>
      shiftPoly (g₂ j) z₁ - Polynomial.C ((g₂ j).eval z₁)
    have hg₂_sh_0 (j : Fin d₂) : (g₂_sh j).eval 0 = 0 := by
      simp [g₂_sh, shiftPoly_eval]
    -- Show `collapsedSubspace v p g₂_sh σ₁ = ⊥`!
    have hg₂_bot : collapsedSubspace v p g₂_sh σ₁ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      by_contra hcne
      -- Notice `linComb p g₂_sh c = shiftPoly (linComb p h w) z₁ - C (...)` where w = ∑ c_j • b₂ j ∉ V₁!
      let w := ∑ j : Fin d₂, c j • b₂ j
      have hw_out : w ∉ V₁ := hb₂_out c hcne
      have hw0 : w ≠ 0 := fun hz => hw_out (hz ▸ V₁.zero_mem)
      have hcomb_sh : linComb p g₂_sh c =
          shiftPoly (linComb p h w) z₁ - Polynomial.C ((linComb p h w).eval z₁) := by
        rw [← hlin_g₂ c]
        dsimp only [g₂_sh]
        rw [shiftPoly_linComb, linComb_eval]
        unfold linComb
        simp only [mul_sub, Finset.sum_sub_distrib, ← map_mul, ← map_sum]
      -- Constant term does NOT affect `IsCollapsedAt`!
      have hcol_w : IsCollapsedAt v p (shiftPoly (linComb p h w) z₁) σ₁ := by
        have hcol_c : IsCollapsedAt v p (linComb p g₂_sh c) σ₁ := hc
        rw [hcomb_sh] at hcol_c
        intro j hj1 hnd
        have hj0 : j ≠ 0 := by omega
        have heq_coeff : (asReduce p (shiftPoly (linComb p h w) z₁ -
            Polynomial.C ((linComb p h w).eval z₁))).coeff j =
            (asReduce p (shiftPoly (linComb p h w) z₁)).coeff j := by
          rw [asReduce_sub, Polynomial.coeff_sub]
          have hC : asReduce p (Polynomial.C ((linComb p h w).eval z₁)) =
              Polynomial.C ((linComb p h w).eval z₁) := by
            rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero]
          rw [hC, Polynomial.coeff_C, ite_eq_right_iff.mpr fun h => absurd h hj0, sub_zero]
        rw [← heq_coeff]
        exact hcol_c j hj1 hnd
      -- Split on whether `ρ w > τ₁` or (`ρ w = τ₁` and `κ w > K₁`):
      rcases lt_or_eq_of_le (hτ₁_le w hw0) with hρgt | hρeq_symm
      · -- Case ρ w > τ₁: contradicts `isCollapsedAt_of_shift_bound`!
        have hσ₁_ge : addVal v z₁ ≤ σ₁ := by
          have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁_ge1
          dsimp only [σ₁, ε']; nlinarith
        have hcol_orig := isCollapsedAt_of_shift_bound v p hD1 (hdeg_comb w)
          (Or.inr le_rfl) hσ₁_ge hcol_w
        have hρle := (isCollapsedAt_iff_critRadius_le v p (hact w hw0) _).mp hcol_orig
        have hρ_ge := hδτ_bound w hw0 hρgt
        rw [hρ_eq w hw0] at hρ_ge
        have hε_δτ : ε < δτ / fac := hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hmul_lt := (lt_div_iff₀ hfac_pos).mp hε_δτ
        have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁_ge1
        have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
        have hdiff_eq : σ₁ - addVal v z₁ = ((K₁ : ℝ) + 1 / 4) * ε' := by dsimp only [σ₁, ε']; ring
        rw [hdiff_eq] at hρle
        dsimp only [σ₁, fac] at hρle hmul_lt
        nlinarith
      · -- Case ρ w = τ₁: since w ∉ V₁, must have K₁ < topCritDeg w!
        have hwS₁ : w ∈ S₁ :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw0, Finset.mem_univ w⟩, hρeq_symm.symm⟩
        have hρw : critRadius v p (linComb p h w) (hact w hw0) = τ₁ :=
          (hρ_eq w hw0).symm.trans hρeq_symm.symm
        have hKgt : K₁ < topCritDeg v p (linComb p h w) (hact w hw0) := by
          by_contra! hKle
          have hsp := topCritDeg_spec v p (linComb p h w) (hact w hw0)
          rw [hρw] at hsp
          apply hw_out
          exact ⟨hsp.2.2.2.2.1, fun j hj hnd => hsp.2.2.2.2.2 j (lt_of_le_of_lt hKle hj) hnd⟩
        exact complement_shift_not_collapsed v p (hdeg_comb w) hK₁_ge1 hε'_pos
          (by have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D; nlinarith)
          (hact w hw0) hρw hKgt
          (fun k hk hnd => hη₀_bound w hwS₁ k (by rwa [hκ_eq w hw0]) hnd)
          hz₁_ne (by dsimp only [ε']; ring) hcol_w
    -- Apply strong induction hypothesis `ih d₂ hd₂_lt`!
    let rem_targets : Fin d₂ → L := fun j => β₂ j - (g₂ j).eval z₁
    obtain ⟨δ₂, hδ₂_gt, hδ₂_sol⟩ := ih d₂ hd₂_lt g₂_sh σ₁ hg₂_sh_0 hg₂_bot rem_targets
    -- Combine Z := z₁ + δ₂!
    have hσ₁_gt_z₁ : addVal v z₁ < σ₁ := by
      have hK1r : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁_ge1
      dsimp only [σ₁, ε']; nlinarith
    obtain ⟨hZ_ne, hZ_val⟩ := addVal_add_eq_of_hasValGt v hz₁_ne (hasValGt_mono v hσ₁_gt_z₁.le hδ₂_gt)
    refine ⟨z₁ + δ₂, Or.inr ?_, hreconstruct (z₁ + δ₂) ?_ ?_⟩
    · have h1 : ε < τ₁ - σ := hε_lt.trans_le (min_le_left _ _)
      linarith
    · intro i
      have hfr := isCollapsedAt_eval_asEq v p hHensel (hg₁_frozen i) hδ₂_gt
      simp only [shiftPoly_eval, add_zero] at hfr
      exact asEq_trans p hfr (hz₁_sol i)
    · intro j
      have hj := hδ₂_sol j
      simp only [g₂_sh, rem_targets, Polynomial.eval_sub, Polynomial.eval_C, shiftPoly_eval] at hj
      have h2 := asEq_add p hj (asEq_refl p ((g₂ j).eval z₁))
      simpa using h2

/-- **MAIN THEOREM — Exact Joint Image of Coupled Polynomial Artin–Schreier Rows:**
Over any perfect rank-1 valued field `(L, v)` of characteristic `p` with `𝔪_L ⊆ wp(L)` and
nontrivial valuation (including the completed perfection `widehat{𝔽_q((t))^perf}` and Henselian
perfection `𝔽_q((t))^perf`), the joint image of `m` coupled polynomial Artin–Schreier rows
`f_1(x), ..., f_m(x)` on an open ball `B°(x₀, r)` in `(L / wp(L))^m` is **EXACTLY** the affine
`𝔽_p`-subspace defined by the collapsed subspace `V(x₀, r)`:
`∀ c ∈ V(x₀, r), ∑ c_i [f_i(x)] = [∑ c_i f_i(x₀)]`! -/
theorem exact_coupled_AS_image
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {m : ℕ} (f : Fin m → Polynomial L) (x₀ : L) (r : ℝ) (α : Fin m → L) :
    (∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m, ASEq p ((f i).eval x) (α i)) ↔
    (∀ c ∈ collapsedSubspace v p (fun i => shiftPoly (f i) x₀) r,
      ASEq p (∑ i : Fin m, zcast p (c i) * (f i).eval x₀)
             (∑ i : Fin m, zcast p (c i) * α i)) := by
  constructor
  · rintro ⟨x, hx, hsol⟩ c hc
    have hcon := coupled_affine_constraint v p hHensel f x₀ r hx hc
    have hα : ASEq p (∑ i : Fin m, zcast p (c i) * (f i).eval x)
        (∑ i : Fin m, zcast p (c i) * α i) :=
      asEq_sum p Finset.univ _ _ fun i _ => asEq_zcast_mul p (c i) (hsol i)
    exact asEq_trans p (asEq_symm p hcon) hα
  · intro haff
    -- Split 𝔽_p^m = V ⊕ W where V = collapsedSubspace (shift f x₀) r
    let f_sh : Fin m → Polynomial L := fun i => shiftPoly (f i) x₀
    let V := collapsedSubspace v p f_sh r
    obtain ⟨d₁, d₂, b₁, b₂, _, hb₁_mem, _, hb₂_out, hspan, _⟩ := submodule_finBasis_split p V
    -- Define non-collapsed complement rows `h₂ j = linComb f_sh (b₂ j) - C (eval 0)`
    let h₂ : Fin d₂ → Polynomial L := fun j =>
      linComb p f_sh (b₂ j) - Polynomial.C ((linComb p f_sh (b₂ j)).eval 0)
    have hh₂_0 (j : Fin d₂) : (h₂ j).eval 0 = 0 := by simp [h₂]
    have hh₂_bot : collapsedSubspace v p h₂ r = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      by_contra hcne
      let w := ∑ j : Fin d₂, c j • b₂ j
      have hw_out : w ∉ V := hb₂_out c hcne
      apply hw_out
      have hcomb : linComb p h₂ c = linComb p f_sh w - Polynomial.C ((linComb p f_sh w).eval 0) := by
        have hlin2 : linComb p (fun j => linComb p f_sh (b₂ j)) c = linComb p f_sh w := by
          unfold linComb
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          dsimp only [w]
          rw [Finset.sum_apply, zcast_sum, map_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _; rw [Pi.smul_apply, smul_eq_mul, zcast_mul, map_mul, mul_assoc]
        have h0eq : (linComb p f_sh w).eval 0 =
            ∑ j : Fin d₂, zcast p (c j) * (linComb p f_sh (b₂ j)).eval 0 := by
          rw [← hlin2, linComb_eval]
        rw [h0eq, ← hlin2]
        unfold h₂ linComb
        simp only [mul_sub, Finset.sum_sub_distrib, ← map_mul, ← map_sum]
      have hcol_c : IsCollapsedAt v p (linComb p h₂ c) r := hc
      rw [hcomb] at hcol_c
      intro j hj1 hnd
      have hj0 : j ≠ 0 := by omega
      have heq_coeff : (asReduce p (linComb p f_sh w -
          Polynomial.C ((linComb p f_sh w).eval 0))).coeff j =
          (asReduce p (linComb p f_sh w)).coeff j := by
        rw [asReduce_sub, Polynomial.coeff_sub]
        have hC : asReduce p (Polynomial.C ((linComb p f_sh w).eval 0)) =
            Polynomial.C ((linComb p f_sh w).eval 0) := by
          rw [← Polynomial.monomial_zero_left, asReduce_monomial, splitP_zero, frobInv_zero]
        rw [hC, Polynomial.coeff_C, ite_eq_right_iff.mpr fun h => absurd h hj0, sub_zero]
      rw [← heq_coeff]
      exact hcol_c j hj1 hnd
    -- Solve `h₂` on `HasValGt v z r` with adjusted targets!
    let targs : Fin d₂ → L := fun j =>
      (∑ k : Fin m, zcast p (b₂ j k) * α k) - (linComb p f_sh (b₂ j)).eval 0
    obtain ⟨z, hz_gt, hz_sol⟩ :=
      nonresonant_zero_ball_surjective v p hHensel hNontriv d₂ h₂ r hh₂_0 hh₂_bot targs
    refine ⟨x₀ + z, by simpa using hz_gt, fun k => ?_⟩
    -- Reconstruct `[(f k).eval (x₀ + z)] = [α k]` from `V` (via `haff` + `coupled_affine_constraint`)
    -- and `W` (via `hz_sol`)!
    let ek : Fin m → ZMod p := fun i => if i = k then 1 else 0
    obtain ⟨c₁, c₂, hek⟩ := hspan ek
    have hV_sol (i : Fin d₁) :
        ASEq p ((linComb p f_sh (b₁ i)).eval z) (∑ r' : Fin m, zcast p (b₁ i r') * α r') := by
      have hcon := coupled_affine_constraint v p hHensel f x₀ r (x := x₀ + z) (by simpa using hz_gt) (hb₁_mem i)
      have hev : (linComb p f_sh (b₁ i)).eval z =
          ∑ r' : Fin m, zcast p (b₁ i r') * (f r').eval (x₀ + z) := by
        rw [linComb_eval]; apply Finset.sum_congr rfl; intro r' _; rw [shiftPoly_eval]
      rw [hev]
      exact asEq_trans p hcon (haff (b₁ i) (hb₁_mem i))
    have hW_sol (j : Fin d₂) :
        ASEq p ((linComb p f_sh (b₂ j)).eval z) (∑ r' : Fin m, zcast p (b₂ j r') * α r') := by
      have hj := hz_sol j
      simp only [h₂, targs, Polynomial.eval_sub, Polynomial.eval_C] at hj
      have h2 := asEq_add p hj (asEq_refl p ((linComb p f_sh (b₂ j)).eval 0))
      simpa using h2
    have heval_ek : (linComb p f_sh ek).eval z = (f k).eval (x₀ + z) := by
      rw [linComb_eval]
      have h1 : ∀ r' : Fin m, zcast p (ek r') * (f_sh r').eval z =
          if r' = k then (f k).eval (x₀ + z) else 0 := by
        intro r'; dsimp only [ek, f_sh]; by_cases hr : r' = k
        · subst hr; simp [shiftPoly_eval]
        · simp [hr]
      simp_rw [h1]; simp
    have hα_ek : ∑ r' : Fin m, zcast p (ek r') * α r' = α k := by
      have h1 : ∀ r' : Fin m, zcast p (ek r') * α r' = if r' = k then α k else 0 := by
        intro r'; dsimp only [ek]; by_cases hr : r' = k
        · subst hr; simp
        · simp [hr]
      simp_rw [h1]; simp
    rw [← heval_ek, ← hα_ek, hek, linComb_add, Polynomial.eval_add]
    have hlin1 : (linComb p f_sh (∑ i : Fin d₁, c₁ i • b₁ i)).eval z =
        ∑ i : Fin d₁, zcast p (c₁ i) * (linComb p f_sh (b₁ i)).eval z := by
      rw [linComb_eval]; simp_rw [linComb_eval, Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r' _
      rw [Finset.sum_apply, zcast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; rw [Pi.smul_apply, smul_eq_mul, zcast_mul, mul_assoc]
    have hlin2 : (linComb p f_sh (∑ j : Fin d₂, c₂ j • b₂ j)).eval z =
        ∑ j : Fin d₂, zcast p (c₂ j) * (linComb p f_sh (b₂ j)).eval z := by
      rw [linComb_eval]; simp_rw [linComb_eval, Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r' _
      rw [Finset.sum_apply, zcast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; rw [Pi.smul_apply, smul_eq_mul, zcast_mul, mul_assoc]
    have hα_split : ∑ r' : Fin m, zcast p ((∑ i : Fin d₁, c₁ i • b₁ i + ∑ j : Fin d₂, c₂ j • b₂ j) r') * α r' =
        (∑ i : Fin d₁, zcast p (c₁ i) * ∑ r' : Fin m, zcast p (b₁ i r') * α r') +
        (∑ j : Fin d₂, zcast p (c₂ j) * ∑ r' : Fin m, zcast p (b₂ j r') * α r') := by
      simp only [Pi.add_apply, zcast_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r' _
        rw [Finset.sum_apply, zcast_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; rw [Pi.smul_apply, smul_eq_mul, zcast_mul, mul_assoc]
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r' _
        rw [Finset.sum_apply, zcast_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; rw [Pi.smul_apply, smul_eq_mul, zcast_mul, mul_assoc]
    rw [hlin1, hlin2, hα_split]
    exact asEq_add p
      (asEq_sum p Finset.univ _ _ fun i _ => asEq_zcast_mul p (c₁ i) (hV_sol i))
      (asEq_sum p Finset.univ _ _ fun j _ => asEq_zcast_mul p (c₂ j) (hW_sol j))

/-- **Corollary 1 (Non-Resonant Multi-Row Simultaneous Surjectivity):**
Whenever `r < R_min` (i.e. `collapsedSubspace = ⊥`), EVERY target tuple `α : Fin m → L` is
simultaneously realized modulo `wp(L)` by ONE shared witness `x ∈ B°(x₀, r)`! -/
theorem nonresonant_coupled_AS_surjective
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {m : ℕ} (f : Fin m → Polynomial L) (x₀ : L) (r : ℝ)
    (hnonres : collapsedSubspace v p (fun i => shiftPoly (f i) x₀) r = ⊥)
    (α : Fin m → L) :
    ∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m, ASEq p ((f i).eval x) (α i) := by
  rw [exact_coupled_AS_image v p hHensel hNontriv]
  intro c hc
  rw [hnonres, Submodule.mem_bot] at hc
  subst hc
  simpa using asEq_refl p (0 : L)

/-- **Corollary 2 (Shell-Ball Theorem — Direct Multi-Row Generalization of `RESULTS.md`):**
On any prescribed shell ball `x = t^r(λ + Z)` (modeled by `v_add(x₀) ≥ r`, `v_add(x - x₀) > r`),
the collapsed subspace is `collapsedSubspace v p f r` (independent of `x₀` / `λ`!), and the exact
joint image is the affine `𝔽_p`-subspace pinned by `f(x₀)`. -/
theorem shell_ball_coupled_AS_image
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    {m : ℕ} (f : Fin m → Polynomial L) {x₀ : L} {r : ℝ} (hx₀ : HasValGe v x₀ r)
    (α : Fin m → L) :
    (∃ x : L, HasValGt v (x - x₀) r ∧ ∀ i : Fin m, ASEq p ((f i).eval x) (α i)) ↔
    (∀ c ∈ collapsedSubspace v p f r,
      ASEq p (∑ i : Fin m, zcast p (c i) * (f i).eval x₀)
             (∑ i : Fin m, zcast p (c i) * α i)) := by
  rw [exact_coupled_AS_image v p hHensel hNontriv, collapsedSubspace_shift_eq v p f hx₀]

/-- **Corollary 3 (`RESULTS.md` One-Row Trichotomy Recovered at `m = 1`):**
For a single polynomial `f` on a shell ball `v_add(x₀) ≥ r`:
- If `¬ IsCollapsedAt v p f r` (`r < R`), EVERY Artin–Schreier class `α` is attained!
- If `IsCollapsedAt v p f r` (`r ≥ R`), `α` is attained iff `ASEq p (f.eval x₀) α`! -/
theorem single_row_AS_trichotomy
    (hHensel : ∀ u : L, v u < 1 → InWP p u)
    (hNontriv : ∃ π : L, π ≠ 0 ∧ v π < 1)
    (f : Polynomial L) {x₀ : L} {r : ℝ} (hx₀ : HasValGe v x₀ r) (α : L) :
    (∃ x : L, HasValGt v (x - x₀) r ∧ ASEq p (f.eval x) α) ↔
    (¬ IsCollapsedAt v p f r ∨ ASEq p (f.eval x₀) α) := by
  have h1 := shell_ball_coupled_AS_image v p hHensel hNontriv (m := 1) (fun _ => f) hx₀ (fun _ => α)
  simp only [Fin.forall_fin_one] at h1
  rw [h1]
  by_cases hcol : IsCollapsedAt v p f r
  · simp only [hcol, not_true_eq_false, false_or]
    constructor
    · intro hall
      have h1in : (fun _ : Fin 1 => (1 : ZMod p)) ∈ collapsedSubspace v p (fun _ => f) r := by
        change IsCollapsedAt v p (linComb p (fun _ : Fin 1 => f) (fun _ => 1)) r
        simpa [linComb] using hcol
      simpa using hall (fun _ => 1) h1in
    · intro heq c _
      simpa using asEq_zcast_mul p (c 0) heq
  · simp only [hcol, not_false_eq_true, true_or, iff_true]
    intro c hc
    have hc0 : c 0 = 0 := by
      by_contra hne
      have hcol_c : IsCollapsedAt v p (Polynomial.C (zcast p (c 0) : L) * f) r := by
        change IsCollapsedAt v p (linComb p (fun _ : Fin 1 => f) c) r at hc
        simpa [linComb] using hc
      have hmul := isCollapsedAt_zcast_smul v p (c 0)⁻¹ hcol_c
      have hinv : Polynomial.C (zcast p (c 0)⁻¹ : L) * (Polynomial.C (zcast p (c 0) : L) * f) = f := by
        rw [← mul_assoc, ← map_mul, ← zcast_mul, inv_mul_cancel₀ hne, zcast_one, map_one, one_mul]
      rw [hinv] at hmul
      exact hcol hmul
    simpa [hc0] using asEq_refl p (0 : L)

end MultiRowExactImage

/-! ### Section 6: Sharp Contrast Over Imperfect $\mathbb{F}_3((t))$ & Coupled Angular-Jet Factorization -/

/-! #### Part 6A: Non-Affine Quadratic Coupling Over Imperfect `LaurentSeries (ZMod 3)` -/

section ImperfectCounterexample

/-- Helper: nonzero `LaurentSeries` has nonzero coefficient at its `order`. -/
private theorem laurent_coeff_order_ne_zero {R : Type*} [Ring R] {f : LaurentSeries R} (hf : f ≠ 0) :
    f.coeff f.order ≠ 0 := by
  have h := HahnSeries.leadingCoeff_ne_zero.mpr hf
  rw [HahnSeries.leadingCoeff, HahnSeries.orderTop] at h
  rw [HahnSeries.order]
  simp only [hf, ↓reduceDIte] at h ⊢
  exact h

/-- Frobenius coefficient formula on `LaurentSeries (ZMod p)` (valid for all `n : ℤ`). -/
theorem laurent_coeff_pow_prime (p : ℕ) [Fact p.Prime] (f : LaurentSeries (ZMod p)) (n : ℤ) :
    (f ^ p).coeff n = if (p : ℤ) ∣ n then f.coeff (n / (p : ℤ)) else 0 := by
  classical
  have _ : CharP (LaurentSeries (ZMod p)) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (LaurentSeries (ZMod p))).injective p
  have hp : 0 < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let M : ℤ := max 1 (max (n + 1) (n / (p : ℤ) + 1))
  have hM : 1 ≤ M := le_max_left _ _
  have hnM : n < M := by dsimp only [M]; omega
  have hqM : n / (p : ℤ) < M := by dsimp only [M]; omega
  let S : Finset ℤ := Finset.Ico f.order M
  let g : LaurentSeries (ZMod p) := ∑ i ∈ S, HahnSeries.single i (f.coeff i)
  have hg (i : ℤ) (hi : i < M) : g.coeff i = f.coeff i := by
    simp only [g, HahnSeries.coeff_sum, HahnSeries.coeff_single]
    by_cases hlo : f.order ≤ i
    · have hmem : i ∈ S := Finset.mem_Ico.mpr ⟨hlo, hi⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro hnot; exact absurd hmem hnot
    · have hnot : i ∉ S := fun hm => hlo (Finset.mem_Ico.mp hm).1
      have hz : f.coeff i = 0 := HahnSeries.coeff_eq_zero_of_lt_order (lt_of_not_ge hlo)
      rw [hz]
      exact Finset.sum_eq_zero fun x hx => by
        split_ifs with h
        · exact absurd (h ▸ hx) hnot
        · rfl
  let t := f - g
  have htail : (t ^ p).coeff n = 0 := by
    by_cases ht : t = 0
    · simp [ht, (Fact.out : p.Prime).ne_zero]
    have ho : M ≤ t.order := by
      apply le_of_not_gt
      intro h
      apply laurent_coeff_order_ne_zero ht
      change (f - g).coeff t.order = 0
      rw [HahnSeries.coeff_sub, hg _ h, sub_self]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [HahnSeries.order_pow, nsmul_eq_mul]
    have hp1 : 1 ≤ (p : ℤ) := by omega
    exact hnM.trans_le (ho.trans (le_mul_of_one_le_left (by omega) hp1))
  have hfg : f = g + t := by dsimp only [t]; abel
  calc
    (f ^ p).coeff n = (g ^ p).coeff n := by
      conv_lhs => rw [hfg, add_pow_char, HahnSeries.coeff_add, htail, add_zero]
    _ = if (p : ℤ) ∣ n then g.coeff (n / (p : ℤ)) else 0 := by
      dsimp only [g]
      rw [sum_pow_char]
      simp only [HahnSeries.coeff_sum, HahnSeries.single_pow, nsmul_eq_mul, ZMod.pow_card,
        HahnSeries.coeff_single]
      by_cases hd : (p : ℤ) ∣ n
      · obtain ⟨k, rfl⟩ := hd
        simp only [dvd_mul_right, ↓reduceIte, Int.mul_ediv_cancel_left k hp.ne']
        apply Finset.sum_congr rfl
        intro i _
        simp only [mul_right_inj' hp.ne']
      · simp only [hd, ↓reduceIte]
        exact Finset.sum_eq_zero fun i _ => by
          split_ifs with h
          · exact absurd ⟨i, h⟩ hd
          · rfl
    _ = _ := by rw [hg _ hqM]

theorem laurent_coeff_wp (p : ℕ) [Fact p.Prime] (f : LaurentSeries (ZMod p)) (n : ℤ) :
    (wp p f).coeff n = (if (p : ℤ) ∣ n then f.coeff (n / (p : ℤ)) else 0) - f.coeff n := by
  unfold wp
  rw [HahnSeries.coeff_sub, laurent_coeff_pow_prime]

theorem laurent_coeff_zero_eq_of_asEq (p : ℕ) [Fact p.Prime]
    {f g : LaurentSeries (ZMod p)} (h : ASEq p f g) : f.coeff 0 = g.coeff 0 := by
  obtain ⟨y, hy⟩ := h
  have h0 := congrArg (fun u : LaurentSeries (ZMod p) => u.coeff 0) hy
  rw [laurent_coeff_wp, HahnSeries.coeff_sub] at h0
  simp only [dvd_zero, ↓reduceIte, Int.zero_ediv, sub_self] at h0
  exact sub_eq_zero.mp h0.symm

/-- Artin–Schreier primitive-ray invariant `ψ_k(f) = ∑_{e ≥ 0} f_{p^e k}` on `LaurentSeries (ZMod p)`
for negative primitive index `k < 0`, `p ∤ k`. -/
def asRayInv (p : ℕ) (k : ℤ) (f : LaurentSeries (ZMod p)) : ZMod p :=
  ∑ e ∈ Finset.range ((-f.order).toNat + 1), f.coeff ((p : ℤ) ^ e * k)

theorem asRayInv_eq_sum_range (p : ℕ) [Fact p.Prime] {k : ℤ} (hk : k < 0)
    (f : LaurentSeries (ZMod p)) {M : ℕ} (hM : (-f.order).toNat + 1 ≤ M) :
    asRayInv p k f = ∑ e ∈ Finset.range M, f.coeff ((p : ℤ) ^ e * k) := by
  unfold asRayInv
  apply Finset.sum_subset (Finset.range_mono hM)
  intro e _ hnot
  have he : (-f.order).toNat + 1 ≤ e := by
    simp only [Finset.mem_range, not_lt] at hnot
    exact hnot
  have hlt_pow : e < p ^ e := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le e)
  have hlt_z : ((-f.order).toNat : ℤ) < (p : ℤ) ^ e := by exact_mod_cast (show (-f.order).toNat < p ^ e by omega)
  have hneg_le : -f.order ≤ ((-f.order).toNat : ℤ) := Int.self_le_toNat (-f.order)
  have hord : (p : ℤ) ^ e * k < f.order := by
    have hk1 : k ≤ -1 := by omega
    have hpe_pos : (0 : ℤ) ≤ (p : ℤ) ^ e := by positivity
    have hmul : (p : ℤ) ^ e * k ≤ (p : ℤ) ^ e * (-1) := mul_le_mul_of_nonneg_left hk1 hpe_pos
    linarith
  exact HahnSeries.coeff_eq_zero_of_lt_order hord

theorem asRayInv_add (p : ℕ) [Fact p.Prime] {k : ℤ} (hk : k < 0)
    (f g : LaurentSeries (ZMod p)) :
    asRayInv p k (f + g) = asRayInv p k f + asRayInv p k g := by
  let M := max ((-(f + g).order).toNat + 1) (max ((-f.order).toNat + 1) ((-g.order).toNat + 1))
  rw [asRayInv_eq_sum_range p hk (f + g) (le_max_left _ _),
    asRayInv_eq_sum_range p hk f ((le_max_left _ _).trans (le_max_right _ _)),
    asRayInv_eq_sum_range p hk g ((le_max_right _ _).trans (le_max_right _ _)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  exact HahnSeries.coeff_add

theorem asRayInv_sub (p : ℕ) [Fact p.Prime] {k : ℤ} (hk : k < 0)
    (f g : LaurentSeries (ZMod p)) :
    asRayInv p k (f - g) = asRayInv p k f - asRayInv p k g := by
  let M := max ((-(f - g).order).toNat + 1) (max ((-f.order).toNat + 1) ((-g.order).toNat + 1))
  rw [asRayInv_eq_sum_range p hk (f - g) (le_max_left _ _),
    asRayInv_eq_sum_range p hk f ((le_max_left _ _).trans (le_max_right _ _)),
    asRayInv_eq_sum_range p hk g ((le_max_right _ _).trans (le_max_right _ _)),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  exact HahnSeries.coeff_sub

theorem asRayInv_wp_eq_zero (p : ℕ) [Fact p.Prime] {k : ℤ} (hk : k < 0) (hnd : ¬ (p : ℤ) ∣ k)
    (y : LaurentSeries (ZMod p)) : asRayInv p k (wp p y) = 0 := by
  have hp : 0 < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let N := max ((-(wp p y).order).toNat + 1) ((-y.order).toNat + 1)
  rw [asRayInv_eq_sum_range p hk (wp p y) (by dsimp only [N]; omega : (- (wp p y).order).toNat + 1 ≤ N + 1)]
  have htelescope : ∀ n : ℕ,
      ∑ e ∈ Finset.range (n + 1), (wp p y).coeff ((p : ℤ) ^ e * k) =
        -y.coeff ((p : ℤ) ^ n * k) := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, laurent_coeff_wp,
        hnd, ↓reduceIte, zero_sub]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, laurent_coeff_wp]
      have hdvd : (p : ℤ) ∣ (p : ℤ) ^ (n + 1) * k := by
        rw [pow_succ', mul_assoc]; exact dvd_mul_right _ _
      have hdiv : (p : ℤ) ^ (n + 1) * k / (p : ℤ) = (p : ℤ) ^ n * k := by
        rw [pow_succ', mul_assoc, Int.mul_ediv_cancel_left _ hp.ne']
      rw [ite_eq_left_iff.mpr fun h => absurd hdvd h, hdiv]
      ring
  rw [htelescope N]
  have hN : (-y.order).toNat + 1 ≤ N := le_max_right _ _
  have hlt_pow : N < p ^ N := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le N)
  have hlt_z : ((-y.order).toNat : ℤ) < (p : ℤ) ^ N := by
    exact_mod_cast (show (-y.order).toNat < p ^ N by omega)
  have hneg_le : -y.order ≤ ((-y.order).toNat : ℤ) := Int.self_le_toNat (-y.order)
  have hord : (p : ℤ) ^ N * k < y.order := by
    have hk1 : k ≤ -1 := by omega
    have hpe_pos : (0 : ℤ) ≤ (p : ℤ) ^ N := by positivity
    have hmul : (p : ℤ) ^ N * k ≤ (p : ℤ) ^ N * (-1) := mul_le_mul_of_nonneg_left hk1 hpe_pos
    linarith
  rw [HahnSeries.coeff_eq_zero_of_lt_order hord, neg_zero]

theorem asRayInv_eq_of_asEq (p : ℕ) [Fact p.Prime] {k : ℤ} (hk : k < 0) (hnd : ¬ (p : ℤ) ∣ k)
    {f g : LaurentSeries (ZMod p)} (h : ASEq p f g) : asRayInv p k f = asRayInv p k g := by
  obtain ⟨y, hy⟩ := h
  have hsub : asRayInv p k f - asRayInv p k g = 0 := by
    rw [← asRayInv_sub p hk f g, ← hy]
    exact asRayInv_wp_eq_zero p hk hnd y
  exact sub_eq_zero.mp hsub

private theorem zmod3_non_affine_ne :
    (1 : ZMod 3) ^ 2 + 2 * 0 + (1 ^ 2 + 2 * 0) - (0 ^ 2 + 2 * 0) ≠
      (1 + 1 - 0) ^ 2 + 2 * (0 + 0 - 0) := by decide

/-- The open ball `B°(t^{-2}, -2) = { x ∈ 𝔽_3((t)) | v(x - t^{-2}) > -2 }`. -/
def InBallM2 (x : LaurentSeries (ZMod 3)) : Prop :=
  x.coeff (-2) = 1 ∧ ∀ i : ℤ, i < -2 → x.coeff i = 0

/-- **Exact Quadratic Coupling Over Imperfect `𝔽_3((t))`:**
For EVERY `x ∈ B°(t^{-2}, -2)` in `𝔽_3((t))` and EVERY `α ≡ x`, `β ≡ x^2 (mod wp(𝔽_3((t))))`,
the Artin–Schreier invariants satisfy the exact quadratic hypersurface equation
`ψ_{-2}(β) = ψ_{-1}(α)^2 + 2 α_0` in `𝔽_3`. -/
theorem imperfect_F3_quadratic_coupling
    {x α β : LaurentSeries (ZMod 3)} (hx : InBallM2 x)
    (hα : ASEq 3 x α) (hβ : ASEq 3 (x ^ 2) β) :
    asRayInv 3 (-2) β = (asRayInv 3 (-1) α) ^ 2 + 2 * α.coeff 0 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hnd1 : ¬ ((3 : ℕ) : ℤ) ∣ (-1 : ℤ) := by decide
  have hnd2 : ¬ ((3 : ℕ) : ℤ) ∣ (-2 : ℤ) := by decide
  have hα_ray : asRayInv 3 (-1) α = asRayInv 3 (-1) x :=
    (asRayInv_eq_of_asEq 3 (by omega) hnd1 hα).symm
  have hα_0 : α.coeff 0 = x.coeff 0 := (laurent_coeff_zero_eq_of_asEq 3 hα).symm
  have hβ_ray : asRayInv 3 (-2) β = asRayInv 3 (-2) (x ^ 2) :=
    (asRayInv_eq_of_asEq 3 (by omega) hnd2 hβ).symm
  rw [hα_ray, hα_0, hβ_ray]
  -- Evaluate `asRayInv 3 (-1) x = x.coeff (-1)`!
  have hx_ne : x ≠ 0 := by
    intro hz; have h1 := hx.1; rw [hz, HahnSeries.coeff_zero] at h1
    exact zero_ne_one h1
  have hx_ord : (-2 : ℤ) ≤ x.order := by
    apply le_of_not_gt
    intro hlt
    exact laurent_coeff_order_ne_zero hx_ne (hx.2 x.order hlt)
  have hray_x : asRayInv 3 (-1) x = x.coeff (-1) := by
    rw [asRayInv_eq_sum_range 3 (by omega) x (M := (-x.order).toNat + 1) le_rfl]
    have hpos : 0 < (-x.order).toNat + 1 := by omega
    rw [Finset.sum_eq_single 0]
    · simp
    · intro e _ he0
      have h3e : (3 : ℤ) ≤ ((3 : ℕ) : ℤ) ^ e := by
        have h1 : 3 ^ 1 ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast (by simpa using h1 : 3 ≤ 3 ^ e)
      exact hx.2 _ (by linarith)
    · intro hnot; exact absurd (Finset.mem_range.mpr hpos) hnot
  -- Evaluate `asRayInv 3 (-2) (x^2) = (x^2).coeff (-2)`!
  have hx2_ord : (-4 : ℤ) ≤ (x ^ 2).order := by
    rw [HahnSeries.order_pow, nsmul_eq_mul]; push_cast; linarith
  have hray_x2 : asRayInv 3 (-2) (x ^ 2) = (x ^ 2).coeff (-2) := by
    rw [asRayInv_eq_sum_range 3 (by omega) (x ^ 2) (M := (-(x ^ 2).order).toNat + 1) le_rfl]
    have hpos : 0 < (-(x ^ 2).order).toNat + 1 := by omega
    rw [Finset.sum_eq_single 0]
    · simp
    · intro e _ he0
      have h3e : (3 : ℤ) ≤ ((3 : ℕ) : ℤ) ^ e := by
        have h1 : 3 ^ 1 ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast (by simpa using h1 : 3 ≤ 3 ^ e)
      exact HahnSeries.coeff_eq_zero_of_lt_order (by linarith)
    · intro hnot; exact absurd (Finset.mem_range.mpr hpos) hnot
  -- Split `x = x₀ + r` where `x₀ = t^{-2} + a t^{-1} + b` and `r` has order ≥ 1!
  let a : ZMod 3 := x.coeff (-1)
  let b : ZMod 3 := x.coeff 0
  let x₀ : LaurentSeries (ZMod 3) :=
    HahnSeries.single (-2) (1 : ZMod 3) + HahnSeries.single (-1) a + HahnSeries.single 0 b
  let r : LaurentSeries (ZMod 3) := x - x₀
  have hx_eq : x = x₀ + r := by dsimp only [r]; abel
  have hx₀_coeff : ∀ i : ℤ, i ≤ 0 → x₀.coeff i = x.coeff i := by
    intro i hi
    simp only [x₀, HahnSeries.coeff_add, HahnSeries.coeff_single]
    by_cases h2 : i = -2
    · subst h2; simp [hx.1]
    · by_cases h1 : i = -1
      · subst h1; simp [a]
      · by_cases h0 : i = 0
        · subst h0; simp [b]
        · have hlt : i < -2 := by omega
          simp [h2, h1, h0, hx.2 i hlt]
  have hx₀_ne : x₀ ≠ 0 := by
    intro hz
    have h := hx₀_coeff (-2) (by omega)
    rw [hz, HahnSeries.coeff_zero, hx.1] at h
    exact zero_ne_one h
  have hx₀_ord : (-2 : ℤ) ≤ x₀.order := by
    apply le_of_not_gt
    intro hlt
    have hne := laurent_coeff_order_ne_zero hx₀_ne
    rw [hx₀_coeff x₀.order (by omega)] at hne
    exact hne (hx.2 x₀.order hlt)
  have hr_vanish : ∀ i : ℤ, i ≤ 0 → r.coeff i = 0 := by
    intro i hi
    dsimp only [r]
    rw [HahnSeries.coeff_sub, hx₀_coeff i hi, sub_self]
  have hx₀r : (x₀ * r).coeff (-2) = 0 := by
    by_cases hr : r = 0
    · simp [hr]
    · have hr_ord : (1 : ℤ) ≤ r.order := by
        apply le_of_not_gt
        intro hlt
        exact laurent_coeff_order_ne_zero hr (hr_vanish r.order (by omega))
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [HahnSeries.order_mul hx₀_ne hr]; linarith
  have hrr : (r * r).coeff (-2) = 0 := by
    by_cases hr : r = 0
    · simp [hr]
    · have hr_ord : (1 : ℤ) ≤ r.order := by
        apply le_of_not_gt
        intro hlt
        exact laurent_coeff_order_ne_zero hr (hr_vanish r.order (by omega))
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [HahnSeries.order_mul hr hr]; linarith
  have hx2_coeff : (x ^ 2).coeff (-2) = a ^ 2 + 2 * b := by
    have hexp : x ^ 2 = x₀ * x₀ + x₀ * r + x₀ * r + r * r := by rw [hx_eq]; ring
    rw [hexp, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_add,
      hx₀r, hrr, add_zero, add_zero, add_zero]
    dsimp only [x₀]
    simp only [add_mul, mul_add, HahnSeries.single_mul_single, HahnSeries.coeff_add,
      HahnSeries.coeff_single]
    norm_num
    ring
  rw [hray_x, hray_x2, hx2_coeff]

/-- **Sharp Counterexample to Multi-Row Affineness Over Imperfect `𝔽_3((t))`:**
There exist `x₀, x₁ ∈ B°(t^{-2}, -2)` in `𝔽_3((t))` whose affine `𝔽_3`-combination
`(2 x₁ - x₀, 2 x₁^2 - x₀^2)` (weights `2 + (-1) = 1` in `𝔽_3`) is NOT realized modulo
`wp(𝔽_3((t)))` by ANY `x ∈ B°(t^{-2}, -2)`. Contrast with `exact_coupled_AS_image` over `L`! -/
theorem imperfect_F3_non_affine :
    ∃ x₀ x₁ : LaurentSeries (ZMod 3),
      InBallM2 x₀ ∧ InBallM2 x₁ ∧
      ¬ ∃ x : LaurentSeries (ZMod 3),
          InBallM2 x ∧ ASEq 3 x (2 * x₁ - x₀) ∧ ASEq 3 (x ^ 2) (2 * x₁ ^ 2 - x₀ ^ 2) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let x₀ : LaurentSeries (ZMod 3) := HahnSeries.single (-2) (1 : ZMod 3)
  let x₁ : LaurentSeries (ZMod 3) :=
    HahnSeries.single (-2) (1 : ZMod 3) + HahnSeries.single (-1) (1 : ZMod 3)
  have hx₀ : InBallM2 x₀ := by
    refine ⟨by simp [x₀], fun i hi => ?_⟩
    simp only [x₀, HahnSeries.coeff_single]
    split_ifs with h
    · omega
    · rfl
  have hx₁ : InBallM2 x₁ := by
    refine ⟨by simp [x₁], fun i hi => ?_⟩
    simp only [x₁, HahnSeries.coeff_add, HahnSeries.coeff_single]
    split_ifs <;> first | omega | rfl
  refine ⟨x₀, x₁, hx₀, hx₁, ?_⟩
  rintro ⟨x, hx, hα, hβ⟩
  have hlaw := imperfect_F3_quadratic_coupling hx hα hβ
  have hlaw0 := imperfect_F3_quadratic_coupling hx₀ (asEq_refl 3 x₀) (asEq_refl 3 (x₀ ^ 2))
  have hlaw1 := imperfect_F3_quadratic_coupling hx₁ (asEq_refl 3 x₁) (asEq_refl 3 (x₁ ^ 2))
  -- Compute `asRayInv 3 (-1)` and `coeff 0` on `x₀` and `x₁`!
  have hx₀_ord : (-2 : ℤ) ≤ x₀.order := by
    have hne : x₀ ≠ 0 := by
      intro hz; have h1 := hx₀.1; rw [hz, HahnSeries.coeff_zero] at h1
      exact zero_ne_one h1
    apply le_of_not_gt; intro hlt; exact laurent_coeff_order_ne_zero hne (hx₀.2 x₀.order hlt)
  have hx₁_ord : (-2 : ℤ) ≤ x₁.order := by
    have hne : x₁ ≠ 0 := by
      intro hz; have h1 := hx₁.1; rw [hz, HahnSeries.coeff_zero] at h1
      exact zero_ne_one h1
    apply le_of_not_gt; intro hlt; exact laurent_coeff_order_ne_zero hne (hx₁.2 x₁.order hlt)
  have hr0 : asRayInv 3 (-1) x₀ = 0 := by
    rw [asRayInv_eq_sum_range 3 (by omega) x₀ (M := (-x₀.order).toNat + 1) le_rfl]
    apply Finset.sum_eq_zero; intro e _
    by_cases he : e = 0
    · subst he; simp [x₀]
    · have h3e : (3 : ℤ) ≤ ((3 : ℕ) : ℤ) ^ e := by
        have h1 : 3 ^ 1 ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast (by simpa using h1 : 3 ≤ 3 ^ e)
      exact hx₀.2 _ (by linarith)
  have hr1 : asRayInv 3 (-1) x₁ = 1 := by
    rw [asRayInv_eq_sum_range 3 (by omega) x₁ (M := (-x₁.order).toNat + 1) le_rfl]
    rw [Finset.sum_eq_single 0]
    · simp [x₁]
    · intro e _ he0
      have h3e : (3 : ℤ) ≤ ((3 : ℕ) : ℤ) ^ e := by
        have h1 : 3 ^ 1 ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast (by simpa using h1 : 3 ≤ 3 ^ e)
      exact hx₁.2 _ (by linarith)
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hc0 : x₀.coeff 0 = 0 := by simp [x₀]
  have hc1 : x₁.coeff 0 = 0 := by simp [x₁]
  rw [hr0, hc0] at hlaw0
  rw [hr1, hc1] at hlaw1
  have h2x1 : 2 * x₁ - x₀ = x₁ + x₁ - x₀ := by ring
  have h2x1sq : 2 * x₁ ^ 2 - x₀ ^ 2 = x₁ ^ 2 + x₁ ^ 2 - x₀ ^ 2 := by ring
  rw [h2x1, h2x1sq, asRayInv_sub 3 (by omega), asRayInv_add 3 (by omega),
    asRayInv_sub 3 (by omega), asRayInv_add 3 (by omega),
    HahnSeries.coeff_sub, HahnSeries.coeff_add,
    hlaw0, hlaw1, hr0, hr1, hc0, hc1] at hlaw
  exact zmod3_non_affine_ne hlaw

end ImperfectCounterexample

/-! #### Part 6B: Coupled Multi-Row Angular-Jet Factorization Over `k[[t]] / (t^L)` -/

section CoupledAngularJet

variable {k : Type*} [Field k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Jet quotient ring `k[[t]] / (t^L)`. -/
abbrev JetRing (k : Type*) [CommRing k] (L : ℕ) :=
  PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ L}

/-- Quotient map `k[[t]] →+* k[[t]] / (t^L)`. -/
abbrev jetQuot (k : Type*) [CommRing k] (L : ℕ) : PowerSeries k →+* JetRing k L :=
  Ideal.Quotient.mk _

/-- Normalized angular-jet polynomial `y^p - S y + ∑_{1 ≤ j < p} T^j x_j^p`. -/
def angPoly {R : Type*} [CommRing R] (p : ℕ) (T S : R) (x : ℕ → R) (y : R) : R :=
  y ^ p - S * y + ∑ j ∈ Finset.Ico 1 p, T ^ j * (x j) ^ p

theorem ps_coeff_pow_prime (f : PowerSeries k) (d : ℕ) :
    PowerSeries.coeff d (f ^ p) = if p ∣ d then (PowerSeries.coeff (d / p) f) ^ p else 0 := by
  have hp := (Fact.out : p.Prime).pos
  have ht := congrArg (fun P : Polynomial k => P.coeff d) (PowerSeries.trunc_trunc_pow f (d + 1) p)
  simp only [PowerSeries.coeff_trunc, Nat.lt_succ_self, ↓reduceIte] at ht
  rw [← ht, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  let P : Polynomial k := PowerSeries.trunc (d + 1) f
  have hP : (P ^ p).coeff d = if p ∣ d then (P.coeff (d / p)) ^ p else 0 := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    rw [sum_pow_char, coeff_finset_sum]
    simp_rw [mul_pow, ← map_pow, ← pow_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases hd : p ∣ d
    · obtain ⟨q, rfl⟩ := hd
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left q hp]
      by_cases hq : q ∈ P.support
      · rw [Finset.sum_eq_single q]
        · simp [mul_comm]
        · intro i _ hi
          have hne : p * q ≠ i * p := by
            intro h; exact hi (Nat.eq_of_mul_eq_mul_left hp (by linarith))
          simp [hne]
        · intro hnot; exact absurd hq hnot
      · have hcz : P.coeff q = 0 := by simpa [Polynomial.mem_support_iff] using hq
        rw [hcz, zero_pow (Fact.out : p.Prime).ne_zero]
        exact Finset.sum_eq_zero fun i hi => by
          split_ifs with h
          · have hiq : i = q := Nat.eq_of_mul_eq_mul_left hp (by linarith)
            exact absurd (hiq ▸ hi) hq
          · rfl
    · simp only [hd, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ => by
        split_ifs with h
        · exact absurd ⟨i, by linarith⟩ hd
        · rfl
  rw [hP]
  by_cases hd : p ∣ d
  · simp only [hd, ↓reduceIte, P, PowerSeries.coeff_trunc, Nat.lt_succ_of_le (Nat.div_le_self d p)]
  · simp [hd]

theorem ps_lane_coeff (f : PowerSeries k) (d j : ℕ) (hj : j < p) :
    PowerSeries.coeff d ((PowerSeries.X : PowerSeries k) ^ j * f ^ p) =
      if d % p = j then (PowerSeries.coeff (d / p) f) ^ p else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases he : d % p = j
  · have hd := Nat.mod_add_div d p
    rw [he] at hd
    have hle : j ≤ d := by omega
    have hs : d - j = p * (d / p) := by omega
    simp only [hle, ↓reduceIte, ps_coeff_pow_prime, hs, dvd_mul_right,
      Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos, he]
  · simp only [he, ↓reduceIte]
    split_ifs with h
    · rw [ps_coeff_pow_prime]
      refine ite_eq_right_iff.mpr fun hdiv => ?_
      exfalso
      obtain ⟨q, hq⟩ := hdiv
      apply he
      have hh : d = j + p * q := by omega
      rw [hh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    · rfl

theorem ps_free_coeff (x : ℕ → PowerSeries k) (d : ℕ) :
    PowerSeries.coeff d (∑ j ∈ Finset.Ico 1 p, (PowerSeries.X : PowerSeries k) ^ j * (x j) ^ p) =
      if d % p = 0 then 0 else (PowerSeries.coeff (d / p) (x (d % p))) ^ p := by
  rw [map_sum]
  calc
    _ = ∑ j ∈ Finset.Ico 1 p,
          if d % p = j then (PowerSeries.coeff (d / p) (x j)) ^ p else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      exact ps_lane_coeff p _ _ _ (Finset.mem_Ico.mp hj).2
    _ = _ := by
      rw [Finset.sum_ite_eq]
      have hlt := Nat.mod_lt d (Fact.out : p.Prime).pos
      by_cases h : d % p = 0
      · simp [h]
      · simp [h, Finset.mem_Ico, show 1 ≤ d % p by omega, hlt]

theorem angPoly_row_pivot (H : ℕ) (x : ℕ → PowerSeries k) (y : PowerSeries k) :
    PowerSeries.coeff (p * H)
        (angPoly p PowerSeries.X ((PowerSeries.X : PowerSeries k) ^ ((p - 1) * H)) x y) =
      (PowerSeries.coeff H y) ^ p - PowerSeries.coeff H y := by
  have hp := (Fact.out : p.Prime).pos
  have he : p * H = (p - 1) * H + H := by
    rw [← Nat.succ_mul, show (p - 1).succ = p by omega]
  simp only [angPoly, map_add, map_sub, ps_coeff_pow_prime, ps_free_coeff, dvd_mul_right, ↓reduceIte,
    Nat.mul_div_cancel_left H hp, Nat.mul_mod_right, add_zero, PowerSeries.coeff_X_pow_mul']
  rw [ite_eq_left_iff.mpr (fun h => absurd (show (p - 1) * H ≤ p * H by omega) h),
    show p * H - (p - 1) * H = H by omega]

theorem eq_jetQuot_iff (L : ℕ) (a b : PowerSeries k) :
    jetQuot k L a = jetQuot k L b ↔ ∀ n < L, PowerSeries.coeff n a = PowerSeries.coeff n b := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

theorem map_angPoly {R S : Type*} [CommRing R] [CommRing S] (q : R →+* S) (p : ℕ)
    (T A : R) (x : ℕ → R) (y : R) :
    q (angPoly p T A x y) = angPoly p (q T) (q A) (fun j => q (x j)) (q y) := by
  simp only [angPoly, map_add, map_sub, map_mul, map_pow, map_sum]

theorem jetRing_add_pow_char (L : ℕ) (a b : JetRing k L) : (a + b) ^ p = a ^ p + b ^ p := by
  have _ : CharP (PowerSeries k) p := charP_of_injective_ringHom (PowerSeries.C_injective (R := k)) p
  obtain ⟨A, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨B, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_add, ← map_pow, add_pow_char, map_add, map_pow, map_pow]

theorem jetRing_sub_pow_char (L : ℕ) (a b : JetRing k L) : (a - b) ^ p = a ^ p - b ^ p := by
  have _ : CharP (PowerSeries k) p := charP_of_injective_ringHom (PowerSeries.C_injective (R := k)) p
  obtain ⟨A, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨B, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_sub, ← map_pow, sub_pow_char, map_sub, map_pow, map_pow]

theorem ang_single_row_necessary (H L : ℕ) (F : PowerSeries k)
    (h : ∃ (x : ℕ → JetRing k L) (y : JetRing k L),
      angPoly p (jetQuot k L PowerSeries.X) ((jetQuot k L PowerSeries.X) ^ ((p - 1) * H)) x y =
        jetQuot k L F) :
    L ≤ p * H ∨ ∃ a : k, a ^ p - a = PowerSeries.coeff (p * H) F := by
  classical
  obtain ⟨x, y, h⟩ := h
  choose X hX using fun j => Ideal.Quotient.mk_surjective (x j)
  obtain ⟨Y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hfun : (fun j => jetQuot k L (X j)) = x := funext hX
  have hq : jetQuot k L
      (angPoly p PowerSeries.X ((PowerSeries.X : PowerSeries k) ^ ((p - 1) * H)) X Y) =
      jetQuot k L F := by
    rw [map_angPoly, map_pow, hfun]
    exact h
  by_cases hl : L ≤ p * H
  · exact Or.inl hl
  · exact Or.inr ⟨_, (angPoly_row_pivot p H X Y).symm.trans ((eq_jetQuot_iff L _ _).mp hq _ (by omega))⟩

private theorem ang_below {n H : ℕ} (h : n < H) : p * n - (p - 1) * H < n ∨ n = 0 := by
  have hp := (Fact.out : p.Prime).one_lt
  have hmul := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < p - 1)
  have he : p * n = (p - 1) * n + n := by rw [← Nat.succ_mul, show (p - 1).succ = p by omega]
  omega

private theorem ang_above {n H : ℕ} (h : H < n) : (n + (p - 1) * H) / p < n := by
  have hp := (Fact.out : p.Prime).one_lt
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr
  have hmul := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < p - 1)
  calc
    _ < n + (p - 1) * n := Nat.add_lt_add_left hmul n
    _ = n * p := by rw [Nat.mul_comm n p, Nat.add_comm, ← Nat.succ_mul, show (p - 1).succ = p by omega]

private theorem ang_across {n H : ℕ} (h : H < n) : H < p * n - (p - 1) * H := by
  have hp := (Fact.out : p.Prime).pos
  have hmul := Nat.mul_lt_mul_of_pos_left h hp
  have he : p * H = (p - 1) * H + H := by rw [← Nat.succ_mul, show (p - 1).succ = p by omega]
  omega

section PerfectAngular

variable [PerfectRing k p]

private theorem frobInv_one_pow (a : k) : (frobInv p 1 a) ^ p = a := by
  have h := frobInv_pow_p_iter p 1 a
  simpa using h

private def ang_yd (H : ℕ) (f : ℕ → k) (a : k) (n : ℕ) : k :=
  if _h : n < H then
    frobInv p 1 (f (p * n) +
      (if _h' : (p - 1) * H ≤ p * n ∧ 0 < n then ang_yd H f a (p * n - (p - 1) * H) else 0))
  else if _h' : H < n ∧ p ∣ (n + (p - 1) * H) then
    (ang_yd H f a ((n + (p - 1) * H) / p)) ^ p - f (n + (p - 1) * H)
  else if n = H then a else 0
termination_by n
decreasing_by
  · exact (ang_below p _h).resolve_right (by omega)
  · exact ang_above p _h'.1

private theorem ang_yd_pivot (H : ℕ) (f : ℕ → k) (a : k) : ang_yd p H f a H = a := by
  rw [ang_yd.eq_def]
  simp

private theorem ang_yrec (H n : ℕ) (f : ℕ → k) (a : k) (hne : n ≠ H) :
    (ang_yd p H f a n) ^ p -
        (if (p - 1) * H ≤ p * n then ang_yd p H f a (p * n - (p - 1) * H) else 0) =
      f (p * n) := by
  have hp := (Fact.out : p.Prime).one_lt
  by_cases h : n < H
  · rw [ang_yd.eq_def p H f a n]
    simp only [h, ↓reduceDIte, frobInv_one_pow]
    by_cases hs : (p - 1) * H ≤ p * n
    · have hn : 0 < n := by
        by_contra! hz
        have he : n = 0 := by omega
        have hpos := Nat.mul_pos (by omega : 0 < p - 1) (by omega : 0 < H)
        simp [he] at hs
        omega
      simp only [hs, hn, and_self, ↓reduceDIte, ↓reduceIte]; abel
    · simp only [hs, false_and, ↓reduceDIte, ↓reduceIte]; abel
  · have hH : H < n := by omega
    have hb := ang_across p hH
    have hs : (p - 1) * H ≤ p * n := by omega
    have he := Nat.sub_add_cancel hs
    simp only [hs, ↓reduceIte]
    rw [ang_yd.eq_def p H f a (p * n - (p - 1) * H)]
    have hnot : ¬ (p * n - (p - 1) * H < H) := by omega
    simp only [hnot, ↓reduceDIte, hb, he, dvd_mul_right, and_self,
      Nat.mul_div_cancel_left n (Fact.out : p.Prime).pos]
    abel

/-- Self-contained single-row angular-jet matching off the pivot `p * H`. -/
theorem ang_match_off_pivot (H : ℕ) (F : PowerSeries k) (a : k) :
    ∃ (x : ℕ → PowerSeries k) (y : PowerSeries k),
      PowerSeries.coeff H y = a ∧
      ∀ d, d ≠ p * H →
        PowerSeries.coeff d
          (angPoly p PowerSeries.X ((PowerSeries.X : PowerSeries k) ^ ((p - 1) * H)) x y) =
        PowerSeries.coeff d F := by
  let f := fun n => PowerSeries.coeff n F
  let y : PowerSeries k := PowerSeries.mk (ang_yd p H f a)
  let x := fun (j : ℕ) => PowerSeries.mk (fun n => frobInv p 1
    (f (j + p * n) + PowerSeries.coeff (j + p * n) ((PowerSeries.X : PowerSeries k) ^ ((p - 1) * H) * y)))
  refine ⟨x, y, by simpa only [y, PowerSeries.coeff_mk] using ang_yd_pivot p H f a, ?_⟩
  intro d hd
  simp only [angPoly, map_add, map_sub, ps_free_coeff, ps_coeff_pow_prime]
  by_cases h : d % p = 0
  · obtain ⟨n, rfl⟩ := Nat.dvd_of_mod_eq_zero h
    simp only [dvd_mul_right, ↓reduceIte, h, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos,
      add_zero, PowerSeries.coeff_X_pow_mul']
    simpa only [y, PowerSeries.coeff_mk, f] using ang_yrec p H n f a (fun heq => hd (congrArg (p * ·) heq))
  · have hnd : ¬ p ∣ d := fun he => h (Nat.mod_eq_zero_of_dvd he)
    simp only [hnd, h, ↓reduceIte, zero_sub, x, PowerSeries.coeff_mk, frobInv_one_pow,
      Nat.mod_add_div, f]
    abel

/-- Self-contained single-row angular-jet exact cutoff over any perfect char-`p` field `k`. -/
theorem ang_single_row_iff (H L : ℕ) (F : PowerSeries k) :
    (∃ (x : ℕ → JetRing k L) (y : JetRing k L),
      angPoly p (jetQuot k L PowerSeries.X) ((jetQuot k L PowerSeries.X) ^ ((p - 1) * H)) x y =
        jetQuot k L F) ↔
    L ≤ p * H ∨ ∃ a : k, a ^ p - a = PowerSeries.coeff (p * H) F := by
  refine ⟨ang_single_row_necessary p H L F, ?_⟩
  intro h
  have ha : ∃ a : k, L ≤ p * H ∨ a ^ p - a = PowerSeries.coeff (p * H) F := by
    rcases h with h | ⟨a, h⟩
    · exact ⟨0, Or.inl h⟩
    · exact ⟨a, Or.inr h⟩
  obtain ⟨a, ha⟩ := ha
  obtain ⟨x, y, hy, hxy⟩ := ang_match_off_pivot p H F a
  have hq : jetQuot k L
      (angPoly p PowerSeries.X ((PowerSeries.X : PowerSeries k) ^ ((p - 1) * H)) x y) =
      jetQuot k L F := by
    apply (eq_jetQuot_iff L _ _).mpr
    intro d hd
    by_cases he : d = p * H
    · rcases ha with hl | h
      · omega
      · rw [he, angPoly_row_pivot, hy, h]
    · exact hxy d he
  rw [map_angPoly, map_pow] at hq
  exact ⟨_, _, hq⟩

/-- **Coupled Angular-Jet Factorization (Type B — Shared Free Lanes, Separate `y_i`):**
Over any perfect char-`p` field `k`, `m + 1` angular-jet rows modulo `t^L` sharing the `p - 1`
free `p`-basis lanes `x_1, ..., x_{p-1}` at common depth `H` are simultaneously solvable **iff**:
1. Row `0` satisfies the single-row cutoff `L ≤ p H ∨ ∃ a : k, a^p - a = c_{p H}(F_0)`, AND
2. For each `i`, the difference `F_i - F_0` solves the unassisted Artin–Schreier equation
   `w^p - t^{(p-1)H} w = F_i - F_0` in `k[[t]] / (t^L)`! -/
theorem coupled_angular_jet_shared_lanes_iff (H L : ℕ) {m : ℕ}
    (F : Fin (m + 1) → PowerSeries k) :
    (∃ (x : ℕ → JetRing k L) (y : Fin (m + 1) → JetRing k L),
      ∀ i : Fin (m + 1),
        angPoly p (jetQuot k L PowerSeries.X) ((jetQuot k L PowerSeries.X) ^ ((p - 1) * H))
          x (y i) = jetQuot k L (F i)) ↔
    ((L ≤ p * H ∨ ∃ a : k, a ^ p - a = PowerSeries.coeff (p * H) (F 0)) ∧
     ∀ i : Fin (m + 1), ∃ w : JetRing k L,
       w ^ p - (jetQuot k L PowerSeries.X) ^ ((p - 1) * H) * w =
         jetQuot k L (F i) - jetQuot k L (F 0)) := by
  let T := jetQuot k L (PowerSeries.X : PowerSeries k)
  let S := T ^ ((p - 1) * H)
  constructor
  · rintro ⟨x, y, hsol⟩
    refine ⟨(ang_single_row_iff p H L (F 0)).mp ⟨x, y 0, hsol 0⟩, fun i => ?_⟩
    refine ⟨y i - y 0, ?_⟩
    have hdiff := congrArg₂ (· - ·) (hsol i) (hsol 0)
    dsimp only [angPoly] at hdiff
    rw [jetRing_sub_pow_char p L]
    linear_combination hdiff
  · rintro ⟨hrow0, hdiff⟩
    obtain ⟨x, y₀, hy₀⟩ := (ang_single_row_iff p H L (F 0)).mpr hrow0
    choose w hw using hdiff
    refine ⟨x, fun i => y₀ + w i, fun i => ?_⟩
    dsimp only [angPoly] at hy₀ ⊢
    rw [jetRing_add_pow_char p L]
    linear_combination hy₀ + hw i

/-- **Coupled Angular-Jet Factorization (Type A — Shared `y`, Separate Free Lanes `x_i`):**
Over any perfect char-`p` field `k`, `m + 1` angular-jet rows modulo `t^L` sharing `y` with
separate free lanes `x_i` at common depth `H` are simultaneously solvable **iff**:
1. Row `0` satisfies the single-row cutoff `L ≤ p H ∨ ∃ a : k, a^p - a = c_{p H}(F_0)`, AND
2. All `p`-divisible coefficients `< L` agree across all rows:
   `∀ i n, p * n < L → c_{p n}(F_i) = c_{p n}(F_0)`! -/
theorem coupled_angular_jet_shared_Y_same_depth_iff (H L : ℕ) {m : ℕ}
    (F : Fin (m + 1) → PowerSeries k) :
    (∃ (x : Fin (m + 1) → ℕ → JetRing k L) (y : JetRing k L),
      ∀ i : Fin (m + 1),
        angPoly p (jetQuot k L PowerSeries.X) ((jetQuot k L PowerSeries.X) ^ ((p - 1) * H))
          (x i) y = jetQuot k L (F i)) ↔
    ((L ≤ p * H ∨ ∃ a : k, a ^ p - a = PowerSeries.coeff (p * H) (F 0)) ∧
     ∀ (i : Fin (m + 1)) (n : ℕ), p * n < L →
       PowerSeries.coeff (p * n) (F i) = PowerSeries.coeff (p * n) (F 0)) := by
  classical
  constructor
  · rintro ⟨x, y, hsol⟩
    refine ⟨(ang_single_row_iff p H L (F 0)).mp ⟨x 0, y, hsol 0⟩, fun i n hpn => ?_⟩
    choose X hX using fun (r : Fin (m + 1)) (j : ℕ) => Ideal.Quotient.mk_surjective (x r j)
    obtain ⟨Y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hrow (r : Fin (m + 1)) :
        PowerSeries.coeff (p * n)
          (angPoly p PowerSeries.X ((PowerSeries.X : PowerSeries k) ^ ((p - 1) * H)) (X r) Y) =
        PowerSeries.coeff (p * n) (F r) := by
      have hfun : (fun j => jetQuot k L (X r j)) = x r := funext (hX r)
      have hq : jetQuot k L
          (angPoly p PowerSeries.X ((PowerSeries.X : PowerSeries k) ^ ((p - 1) * H)) (X r) Y) =
          jetQuot k L (F r) := by
        rw [map_angPoly, map_pow, hfun]; exact hsol r
      exact (eq_jetQuot_iff L _ _).mp hq (p * n) hpn
    have hindep (r : Fin (m + 1)) :
        PowerSeries.coeff (p * n)
          (angPoly p PowerSeries.X ((PowerSeries.X : PowerSeries k) ^ ((p - 1) * H)) (X r) Y) =
        PowerSeries.coeff (p * n) (Y ^ p - (PowerSeries.X : PowerSeries k) ^ ((p - 1) * H) * Y) := by
      simp only [angPoly, map_add, ps_free_coeff, Nat.mul_mod_right, ↓reduceIte, add_zero]
    rw [← hrow i, hindep i, ← hindep 0, hrow 0]
  · rintro ⟨hrow0, hcompat⟩
    have ha : ∃ a : k, L ≤ p * H ∨ a ^ p - a = PowerSeries.coeff (p * H) (F 0) := by
      rcases hrow0 with h | ⟨a, h⟩
      · exact ⟨0, Or.inl h⟩
      · exact ⟨a, Or.inr h⟩
    obtain ⟨a, ha⟩ := ha
    obtain ⟨X₀, Y, hY, hX₀⟩ := ang_match_off_pivot p H (F 0) a
    let X : Fin (m + 1) → ℕ → PowerSeries k := fun i j =>
      PowerSeries.mk fun n => frobInv p 1
        (PowerSeries.coeff (j + p * n) (F i) +
          PowerSeries.coeff (j + p * n) ((PowerSeries.X : PowerSeries k) ^ ((p - 1) * H) * Y))
    refine ⟨fun i j => jetQuot k L (X i j), jetQuot k L Y, fun i => ?_⟩
    rw [← map_pow, ← map_angPoly]
    apply (eq_jetQuot_iff L _ _).mpr
    intro d hd
    by_cases hmod : d % p = 0
    · obtain ⟨n, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hsame : PowerSeries.coeff (p * n)
            (angPoly p PowerSeries.X ((PowerSeries.X : PowerSeries k) ^ ((p - 1) * H)) (X i) Y) =
          PowerSeries.coeff (p * n)
            (angPoly p PowerSeries.X ((PowerSeries.X : PowerSeries k) ^ ((p - 1) * H)) X₀ Y) := by
        simp only [angPoly, map_add, ps_free_coeff, Nat.mul_mod_right, ↓reduceIte]
      rw [hsame, hcompat i n hd]
      by_cases he : p * n = p * H
      · rcases ha with hl | h
        · omega
        · rw [he, angPoly_row_pivot, hY, h]
      · exact hX₀ (p * n) he
    · have hnd : ¬ p ∣ d := fun hdiv => hmod (Nat.mod_eq_zero_of_dvd hdiv)
      simp only [angPoly, map_add, map_sub]
      simp only [ps_coeff_pow_prime, ps_free_coeff, hnd, hmod, ↓reduceIte, zero_sub, X,
        PowerSeries.coeff_mk, frobInv_one_pow, Nat.mod_add_div]
      abel

end PerfectAngular

section FiniteFieldAngularTrace

variable [Finite k] [Algebra (ZMod p) k]

/-- Finite residue fields: Artin–Schreier image equals the kernel of the absolute trace
`Algebra.trace (ZMod p) k`. -/
theorem ang_AS_image_iff_trace (z : k) :
    (∃ a : k, a ^ p - a = z) ↔ Algebra.trace (ZMod p) k z = 0 := by
  classical
  let E := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k
  let D : k →ₗ[ZMod p] k := E.toLinearEquiv.toLinearMap - LinearMap.id
  let tr := Algebra.trace (ZMod p) k
  have hE (a : k) : E a = a ^ p := by
    change a ^ (Fintype.card (ZMod p)) = a ^ p
    rw [ZMod.card]
  have hD (a : k) : D a = a ^ p - a := by
    change E a - a = _
    rw [hE]
  have hle : LinearMap.range D ≤ LinearMap.ker tr := by
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.mem_ker, hD, map_sub, ← hE, sub_eq_zero]
    exact Algebra.trace_eq_of_algEquiv E a
  have hcast_eq (c : ZMod p) : algebraMap (ZMod p) k c = zcast p c := by
    rw [← ZMod.natCast_zmod_val c, map_natCast, zcast_natCast]
  have hk : LinearMap.ker D = Submodule.span (ZMod p) {(1 : k)} := by
    ext a
    rw [LinearMap.mem_ker, hD, Submodule.mem_span_singleton]
    have hprod := prod_sub_zcast_mul p a (1 : k)
    simp only [mul_one, one_pow, one_mul] at hprod
    rw [← hprod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨c, _, hc⟩
      refine ⟨c, ?_⟩
      rw [Algebra.smul_def, mul_one, hcast_eq]
      exact (sub_eq_zero.mp hc).symm
    · rintro ⟨c, rfl⟩
      refine ⟨c, Finset.mem_univ c, ?_⟩
      rw [Algebra.smul_def, mul_one, hcast_eq, sub_self]
  have htop : LinearMap.range tr = ⊤ := LinearMap.range_eq_top.mpr (Algebra.trace_surjective _ _)
  have h1 := D.finrank_range_add_finrank_ker
  have h2 := tr.finrank_range_add_finrank_ker
  rw [hk, finrank_span_singleton (one_ne_zero : (1 : k) ≠ 0)] at h1
  rw [htop, finrank_top, Module.finrank_self] at h2
  have heq : LinearMap.range D = LinearMap.ker tr := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  change _ ↔ z ∈ LinearMap.ker tr
  rw [← heq, LinearMap.mem_range]
  simp only [hD]

/-- **Coupled Angular-Jet Factorization over Finite Fields (Type B, Absolute Trace Form):**
Extends `LaurentPrimeAngularJet.lean` to `m + 1` rows sharing the `p - 1` free lanes. -/
theorem coupled_angular_jet_shared_lanes_trace_iff (H L : ℕ) {m : ℕ}
    (F : Fin (m + 1) → PowerSeries k) :
    (∃ (x : ℕ → JetRing k L) (y : Fin (m + 1) → JetRing k L),
      ∀ i : Fin (m + 1),
        angPoly p (jetQuot k L PowerSeries.X) ((jetQuot k L PowerSeries.X) ^ ((p - 1) * H))
          x (y i) = jetQuot k L (F i)) ↔
    ((L ≤ p * H ∨ Algebra.trace (ZMod p) k (PowerSeries.coeff (p * H) (F 0)) = 0) ∧
     ∀ i : Fin (m + 1), ∃ w : JetRing k L,
       w ^ p - (jetQuot k L PowerSeries.X) ^ ((p - 1) * H) * w =
         jetQuot k L (F i) - jetQuot k L (F 0)) := by
  rw [coupled_angular_jet_shared_lanes_iff p H L F, ang_AS_image_iff_trace p]

/-- **Coupled Angular-Jet Factorization over Finite Fields (Type A, Absolute Trace Form):**
Extends `LaurentPrimeAngularJet.lean` to `m + 1` rows sharing `y` with separate free lanes. -/
theorem coupled_angular_jet_shared_Y_trace_iff (H L : ℕ) {m : ℕ}
    (F : Fin (m + 1) → PowerSeries k) :
    (∃ (x : Fin (m + 1) → ℕ → JetRing k L) (y : JetRing k L),
      ∀ i : Fin (m + 1),
        angPoly p (jetQuot k L PowerSeries.X) ((jetQuot k L PowerSeries.X) ^ ((p - 1) * H))
          (x i) y = jetQuot k L (F i)) ↔
    ((L ≤ p * H ∨ Algebra.trace (ZMod p) k (PowerSeries.coeff (p * H) (F 0)) = 0) ∧
     ∀ (i : Fin (m + 1)) (n : ℕ), p * n < L →
       PowerSeries.coeff (p * n) (F i) = PowerSeries.coeff (p * n) (F 0)) := by
  rw [coupled_angular_jet_shared_Y_same_depth_iff p H L F, ang_AS_image_iff_trace p]

end FiniteFieldAngularTrace

end CoupledAngularJet

end MVLean.Research.LaurentDecidability.CoupledAS
