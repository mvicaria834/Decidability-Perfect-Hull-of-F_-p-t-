/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Algebra.ValuedFields.Henselian
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Section 2 (and Lemmas 7.1–7.2): Algebraic Core, Existential Definition of `𝒪_F`, and `(C1)`

This module formalizes the completely unconditional algebraic core of Section 2 (plus
Lemmas 7.1–7.2) of *"Artin–Schreier non-covering in families and the model theory of the perfect
hull of `𝔽_p((t))`"* directly in Lean 4.36.0 + Mathlib4 with **zero `sorry`** and **zero custom
axioms**.

## Main Results
* `(H1)` (`henselian_of_relAlgClosed`): A relatively algebraically closed subfield of a Henselian
  valued field of arbitrary rank is Henselian for the restricted valuation.
* **Lemma 2.3 (`lem:ASbasic`)**:
  - `as_mem_range_of_val_lt_one`: `𝔪_F ⊆ ℘(F)` in any Henselian char-`p` valued field.
  - `val_pow_eq_of_wp_eq_of_one_lt`: If `1 < v a` and `℘(y) = a`, then `v y ^ p = v a` and `1 < v y`.
  - `mem_wp_valRing_iff_res`: For `a ∈ 𝒪_F`, `a ∈ ℘(F) ↔ res(a) ∈ ℘(k_F)`.
  - `mem_wp_valRing_iff_finTrace_eq_zero`: For finite residue field `k_F = 𝔽_{p^m}`,
    `a ∈ ℘(F) ↔ Tr_{𝔽_{p^m}/𝔽_p}(res(a)) = 0`.
  - `mem_wp_valRing_iff_val_lt_one`: When `k_F = 𝔽_p`, `a ∈ 𝒪_F → (a ∈ ℘(F) ↔ v a < 1)`.
* **Lemma 2.2 (`lem:Odef`)**:
  - `mem_valRing_iff_exists_as`: Existential `ℒ_ring`-definition
    `x ∈ 𝒪_F ↔ ∃ y, (x^p - x + 1) * (y^p - y) = x^p - x` (arbitrary rank, char `p`, `k_F = 𝔽_p`).
  - `val_lt_one_iff_exists_inv`: Existential `ℒ_ring`-definition of the maximal ideal `𝔪_F`.
* **Proposition 2.5 (`prop:C1`)**:
  - `relAlgClosed_iff_sol`: Relative algebraic closure `(C1)` iff one-variable polynomial
    solvability descends from `K₂` to `K₁`.
  - `valueGroup_torsionFree_of_relAlgClosed`: Under `(C1)` and perfect `K₁`, `Γ_{K₂}/Γ_{K₁}` is
    torsion-free.
  - `galois_compositum_equiv`: Linear disjointness / Galois restriction isomorphism
    `Gal(M K₂ / K₂) ≃* Gal(M / K₁)` when `M ∩ K₂ = K₁`.
* **Lemma 2.6 (`lem:tame`)**:
  - `tame_radical_factorization`: Under `(G2)` and Henselian `k = 𝔽_p`, every `a ∈ K₂ˣ` factors
    as `a = t^i * c^e * ζ * u₁^e` with `p ∤ e`, `0 ≤ i < e`, `ζ ∈ 𝔽_pˣ`, `u₁ ∈ 1 + 𝔪`.
* **Lemma 2.10 (`lem:RMC0`)**: `rmc_zero_of_relAlgClosed`.
* **Lemma 7.1 (`lem:baseA`)**: `relAlgClosure_isPerfect`, `relAlgClosure_isHenselian`,
  `relAlgClosure_resField_eq_Fp`, `relAlgClosure_isRelAlgClosed`, `relAlgClosure_inter_algClosure_eq`,
  `compositum_inter_eq`, `valueGroup_torsionFree_of_resField_eq`.
* **Lemma 7.2 (`lem:purelyinsep`)**: `purelyInseparable_algHom_bijective` — a purely inseparable
  algebra map induces a bijection on `F'`-points for every perfect field `F'`.
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph

open Polynomial MVLean.Algebra.ValuedFields

universe u v w

/-! ### Artin–Schreier operator `℘(y) = y^p - y` -/

/-- The Artin–Schreier operator `℘(y) = y^p - y`. -/
def wp (p : ℕ) {R : Type*} [CommRing R] (y : R) : R :=
  y ^ p - y

/-- Membership in the image of `℘` inside a ring `R`. -/
def InWP (p : ℕ) {R : Type*} [CommRing R] (a : R) : Prop :=
  ∃ y : R, wp p y = a

section ArtinSchreierBasic

theorem wp_zero {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] : wp p (0 : R) = 0 := by
  simp [wp, zero_pow (Fact.out : p.Prime).ne_zero]

theorem wp_map {p : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    f (wp p x) = wp p (f x) := by
  simp [wp]

/-- The Artin–Schreier polynomial `Y^p - Y - C a` over a commutative ring `R`. -/
def asPoly (p : ℕ) {R : Type*} [CommRing R] (a : R) : R[X] :=
  X ^ p - X - C a

theorem asPoly_eval {p : ℕ} {R : Type*} [CommRing R] (a y : R) :
    (asPoly p a).eval y = wp p y - a := by
  simp [asPoly, wp]

theorem asPoly_monic {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] (a : R) :
    (asPoly p a).Monic := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have hdegX : (X : R[X]).degree < (X ^ p : R[X]).degree := by
      rw [degree_X, degree_X_pow]
      exact_mod_cast hp
    have hmon1 : (X ^ p - X : R[X]).Monic := (monic_X_pow p).sub_of_left hdegX
    have hdeg1 : (X ^ p - X : R[X]).degree = p := by
      rw [degree_sub_eq_left_of_degree_lt hdegX, degree_X_pow]
    have hdegC : (C a : R[X]).degree < (X ^ p - X : R[X]).degree := by
      rw [hdeg1]
      refine lt_of_le_of_lt degree_C_le ?_
      exact_mod_cast (Fact.out : p.Prime).pos
    exact hmon1.sub_of_left hdegC

end ArtinSchreierBasic

section ArtinSchreierRing

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]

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

omit [Fact p.Prime] in
theorem asPoly_derivative (a : R) : (asPoly p a).derivative = -1 := by
  simp only [asPoly, derivative_sub, derivative_X_pow, derivative_X, derivative_C,
    CharP.cast_eq_zero, C_0, zero_mul, zero_sub, sub_zero]

end ArtinSchreierRing

/-! ### `(H1)`: Relative algebraic closure inherits Henselianity -/

section HenselianSubfield

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)

/-- Predicate asserting that a subfield `F` is relatively algebraically closed in `K`. -/
def IsRelAlgClosed (F : Subfield K) : Prop :=
  ∀ x : K, IsAlgebraic F x → x ∈ F

/-- The restricted valuation of `v` on a subfield `F ≤ K`. -/
abbrev restrictVal (F : Subfield K) : Valuation F Γ₀ :=
  v.comap F.subtype

/-- **`(H1)`**: If `(K, v)` is Henselian and `F ≤ K` is relatively algebraically closed in `K`,
then `(F, v|_F)` is Henselian (arbitrary rank). -/
theorem henselian_of_relAlgClosed [HenselianLocalRing (ValRing v)]
    (F : Subfield K) (hF : IsRelAlgClosed F) :
    HenselianLocalRing (ValRing (restrictVal v F)) where
  is_henselian f hf a₀ hfa₀ hderiv := by
    -- Push `f` along the inclusion `𝒪_F →+* 𝒪_K`.
    let ι : ValRing (restrictVal v F) →+* ValRing v :=
      { toFun := fun x => ⟨(x : F).1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have heval_ι : ∀ (g : (ValRing (restrictVal v F))[X]) (x : ValRing (restrictVal v F)),
        (g.map ι).eval (ι x) = ι (g.eval x) := by
      intro g x
      rw [Polynomial.eval_map, ← Polynomial.eval₂_id, Polynomial.hom_eval₂]
      rfl
    have hι_eval : v (((f.map ι).eval (ι a₀) : ValRing v) : K) < 1 := by
      have h1 : v ((f.eval a₀ : ValRing (restrictVal v F)) : F).1 < 1 :=
        (mem_maxIdeal_iff (restrictVal v F) _).mp hfa₀
      rw [heval_ι]
      exact h1
    have hι_deriv : v (((f.map ι).derivative.eval (ι a₀) : ValRing v) : K) = 1 := by
      have h2 : v ((f.derivative.eval a₀ : ValRing (restrictVal v F)) : F).1 = 1 :=
        (isUnit_valRing_iff (restrictVal v F) _).mp hderiv
      rw [Polynomial.derivative_map, heval_ι]
      exact h2
    obtain ⟨a, ⟨ha_root, ha_lt⟩, _⟩ :=
      hensel_lift_simple_root v (f.map ι) (hf.map ι) (ι a₀) hι_eval hι_deriv
    -- `a : K` is a root of the monic polynomial `f` lifted to `F[X]`, hence algebraic over `F`.
    let jF : ValRing (restrictVal v F) →+* F := (ValRing (restrictVal v F)).subtype
    have ha_alg : IsAlgebraic F (a : K) := by
      refine ⟨f.map jF, (hf.map jF).ne_zero, ?_⟩
      have hmap : (f.map jF).map F.subtype = (f.map ι).map (ValRing v).subtype := by
        ext n
        simp [ι, jF]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      change ((f.map jF).map F.subtype).eval (a : K) = 0
      rw [hmap, Polynomial.eval_map]
      have hsub_eval : (f.map ι).eval₂ (ValRing v).subtype (a : K) =
          (ValRing v).subtype ((f.map ι).eval a) := by
        rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂]
        rfl
      rw [hsub_eval]
      have h0 : (f.map ι).eval a = 0 := ha_root
      rw [h0, map_zero]
    have ha_memF : (a : K) ∈ F := hF (a : K) ha_alg
    let aF : ValRing (restrictVal v F) := ⟨⟨(a : K), ha_memF⟩, a.2⟩
    refine ⟨aF, ?_, ?_⟩
    · apply Subtype.ext
      apply Subtype.ext
      have hrootK : (((f.map ι).eval a : ValRing v) : K) = 0 := congrArg Subtype.val ha_root
      have hιaF : ι aF = a := Subtype.ext rfl
      have hcomm : (((f.map ι).eval (ι aF) : ValRing v) : K) = ((f.eval aF : ValRing (restrictVal v F)) : F).1 := by
        rw [heval_ι]
        rfl
      rw [← hcomm, hιaF, hrootK]
      rfl
    · rw [mem_maxIdeal_iff]
      exact ha_lt

end HenselianSubfield

/-! ### Lemmas 2.2 and 2.3: Artin–Schreier Basics and Existential Definition of `𝒪_F`, `𝔪_F` -/

section Lemmas22And23

variable {p : ℕ} [Fact p.Prime]
variable {F : Type u} [Field F] [CharP F p]
variable {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation F Γ₀)

omit [Fact p.Prime] in
/-- `ValRing v` inherits characteristic `p` from `F`. -/
theorem charP_valRing : CharP (ValRing v) p where
  cast_eq_zero_iff n := by
    rw [← CharP.cast_eq_zero_iff F p n]
    constructor
    · intro h
      have h' := congrArg (ValRing v).subtype h
      simpa using h'
    · intro h
      apply Subtype.ext
      simpa using h

/-- `ResField v` inherits characteristic `p` from `ValRing v`. -/
theorem charP_resField : CharP (ResField v) p := by
  have hVR : CharP (ValRing v) p := charP_valRing (p := p) v
  refine ⟨fun n => ⟨fun h0 => ?_, fun hdvd => ?_⟩⟩
  · by_contra hndvd
    have hcop : Nat.Coprime n p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd).symm
    let u : (ZMod p)ˣ := ZMod.unitOfCoprime n hcop
    let k : ℕ := ((u⁻¹ : (ZMod p)ˣ) : ZMod p).val
    have hkn : ((k * n : ℕ) : ZMod p) = 1 := by
      rw [Nat.cast_mul]
      change (((u⁻¹ : (ZMod p)ˣ) : ZMod p).val : ZMod p) * (u : ZMod p) = 1
      rw [ZMod.natCast_zmod_val]
      exact_mod_cast Units.inv_mul u
    have hpos : 1 ≤ k * n := by
      by_contra hle
      have h0' : k * n = 0 := Nat.eq_zero_of_not_pos (by omega)
      rw [h0', Nat.cast_zero] at hkn
      exact zero_ne_one hkn
    have hmod : p ∣ (k * n) - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, hkn, Nat.cast_one, sub_self]
    have hcast_sub : ((k * n - 1 : ℕ) : ValRing v) = 0 :=
      (CharP.cast_eq_zero_iff (ValRing v) p _).mpr hmod
    have h1 : ((k * n : ℕ) : ValRing v) = 1 := by
      have hadd : ((k * n - 1 : ℕ) : ValRing v) + (1 : ℕ) = 0 + 1 := by
        rw [hcast_sub, Nat.cast_one]
      rw [← Nat.cast_add, Nat.sub_add_cancel hpos, zero_add] at hadd
      exact hadd
    have hres1 : (1 : ResField v) = 0 := by
      calc (1 : ResField v) = resMap v 1 := (map_one _).symm
        _ = resMap v ((k * n : ℕ) : ValRing v) := by rw [h1]
        _ = (k : ResField v) * (n : ResField v) := by rw [map_natCast, Nat.cast_mul]
        _ = 0 := by rw [h0, mul_zero]
    exact one_ne_zero hres1
  · have hVR0 : (n : ValRing v) = 0 := (CharP.cast_eq_zero_iff (ValRing v) p n).mpr hdvd
    rw [← map_natCast (resMap v), hVR0, map_zero]

omit [CharP F p] in
/-- **Lemma 2.3(3)**: If `1 < v a` (negative additive valuation) and `℘(y) = a`, then
`1 < v y` and `v y ^ p = v a`. -/
theorem val_pow_eq_of_wp_eq_of_one_lt {a y : F} (ha : 1 < v a) (hy : wp p y = a) :
    1 < v y ∧ v y ^ p = v a := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h1 : 1 < v y := by
    by_contra hle
    push Not at hle
    have hwp : v (wp p y) ≤ 1 := by
      rw [wp]
      exact (v.map_sub _ _).trans (max_le (by rw [map_pow]; exact pow_le_one' hle p) hle)
    rw [hy] at hwp
    exact not_lt_of_ge hwp ha
  have hlt : v y < v (y ^ p) := by
    rw [map_pow]
    exact lt_self_pow₀ h1 hp
  have hval : v (wp p y) = v y ^ p := by
    rw [wp, v.map_sub_eq_of_lt_left hlt, map_pow]
  exact ⟨h1, hval.symm.trans (congrArg v hy)⟩

omit [CharP F p] in
/-- Contrapositive of Lemma 2.3(3): if `a ∈ 𝒪_F` and `℘(y) = a`, then `y ∈ 𝒪_F`. -/
theorem mem_valRing_of_wp_mem_valRing {a y : F} (ha : v a ≤ 1) (hy : wp p y = a) :
    v y ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have h1 : v y < v (y ^ p) := by
    rw [map_pow]
    exact lt_self_pow₀ hlt (Fact.out : p.Prime).one_lt
  have hval : v a = v y ^ p := by
    rw [← hy, wp, v.map_sub_eq_of_lt_left h1, map_pow]
  have hgt : 1 < v a := by
    rw [hval]
    exact one_lt_pow₀ hlt (Fact.out : p.Prime).ne_zero
  exact not_lt_of_ge ha hgt

variable [HenselianLocalRing (ValRing v)]

/-- **Lemma 2.3(1)**: In any Henselian valued field of characteristic `p`, `𝔪_F ⊆ ℘(F)`;
moreover the root `y` can be chosen in `𝔪_F`. -/
theorem as_mem_range_of_val_lt_one {a : F} (ha : v a < 1) :
    ∃ y : F, v y < 1 ∧ wp p y = a := by
  have : CharP (ValRing v) p := charP_valRing (p := p) v
  let aO : ValRing v := ⟨a, ha.le⟩
  have hmon : (asPoly p aO).Monic := asPoly_monic (p := p) aO
  have heval : v (((asPoly p aO).eval 0 : ValRing v) : F) < 1 := by
    rw [asPoly_eval, wp_zero, zero_sub]
    simpa [aO, v.map_neg] using ha
  have hderiv : v (((asPoly p aO).derivative.eval 0 : ValRing v) : F) = 1 := by
    rw [asPoly_derivative (p := p) aO]
    simp
  obtain ⟨yO, ⟨hy_root, hy_lt⟩, _⟩ := hensel_lift_simple_root v (asPoly p aO) hmon 0 heval hderiv
  refine ⟨yO.1, by simpa using hy_lt, ?_⟩
  have hsub : wp p yO - aO = 0 := by
    rw [← asPoly_eval (p := p) aO yO]
    exact hy_root
  have heq : wp p yO = aO := sub_eq_zero.mp hsub
  simpa [wp, aO] using congrArg Subtype.val heq

/-- **Lemma 2.3(2)**: For `a ∈ 𝒪_F` in a Henselian valued field of characteristic `p`,
`a ∈ ℘(F) ↔ res(a) ∈ ℘(k_F)`. -/
theorem mem_wp_valRing_iff_res (a : ValRing v) :
    InWP p (a : F) ↔ InWP p (resMap v a) := by
  have : CharP (ValRing v) p := charP_valRing (p := p) v
  constructor
  · rintro ⟨y, hy⟩
    have hyO : v y ≤ 1 := mem_valRing_of_wp_mem_valRing v a.2 hy
    refine ⟨resMap v ⟨y, hyO⟩, ?_⟩
    rw [← wp_map]
    congr 1
    apply Subtype.ext
    simpa [wp] using hy
  · rintro ⟨r, hr⟩
    obtain ⟨y₀, rfl⟩ := resMap_surjective v r
    have hmon : (asPoly p a).Monic := asPoly_monic (p := p) a
    have heval : v (((asPoly p a).eval y₀ : ValRing v) : F) < 1 := by
      rw [← resMap_eq_zero_iff v]
      rw [asPoly_eval, map_sub, wp_map, hr, sub_self]
    have hderiv : v (((asPoly p a).derivative.eval y₀ : ValRing v) : F) = 1 := by
      rw [asPoly_derivative (p := p) a]
      simp
    obtain ⟨yO, ⟨hy_root, _⟩, _⟩ := hensel_lift_simple_root v (asPoly p a) hmon y₀ heval hderiv
    refine ⟨yO.1, ?_⟩
    have heq : wp p yO = a := sub_eq_zero.mp (by rw [← asPoly_eval (p := p) a yO]; exact hy_root)
    simpa [wp] using congrArg Subtype.val heq

/-- The Frobenius trace `Tr_{𝔽_{p^m}/𝔽_p}(x) = ∑_{i=0}^{m-1} x^{p^i}`. -/
def finTrace (p m : ℕ) {R : Type*} [CommRing R] (x : R) : R :=
  ∑ i ∈ Finset.range m, x ^ (p ^ i)

/-- **Additive Hilbert 90 / Artin–Schreier trace criterion over a finite field `𝔽_{p^m}`**:
in a finite field `k` of characteristic `p` with `|k| = p^m` (`m ≥ 1`), an element `a ∈ k` lies
in `℘(k)` if and only if its trace `∑_{i=0}^{m-1} a^{p^i}` vanishes. -/
theorem mem_wp_iff_finTrace_eq_zero {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    {k : Type*} [Field k] [CharP k p] [Fintype k] (hcard : Fintype.card k = p ^ m) (a : k) :
    InWP p a ↔ finTrace p m a = 0 := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hpow_id : ∀ x : k, x ^ (p ^ m) = x := by
    intro x
    by_cases hx : x = 0
    · rw [hx, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)]
    · have hcardU : Fintype.card kˣ = p ^ m - 1 := by
        rw [Fintype.card_units, hcard]
      have h1 : (Units.mk0 x hx) ^ (p ^ m - 1) = 1 := by
        rw [← hcardU]
        exact pow_card_eq_one
      have h1' : x ^ (p ^ m - 1) = 1 := congrArg Units.val h1
      have hpos : 1 ≤ p ^ m := Nat.one_le_pow m p (Fact.out : p.Prime).pos
      calc x ^ (p ^ m) = x ^ (p ^ m - 1 + 1) := by rw [Nat.sub_add_cancel hpos]
        _ = x ^ (p ^ m - 1) * x := pow_succ _ _
        _ = 1 * x := by rw [h1']
        _ = x := one_mul x
  have hfwd : ∀ b : k, InWP p b → finTrace p m b = 0 := by
    rintro b ⟨y, rfl⟩
    unfold finTrace wp
    have hterm : ∀ i : ℕ, (y ^ p - y) ^ (p ^ i) = y ^ (p ^ (i + 1)) - y ^ (p ^ i) := by
      intro i
      rw [sub_pow_char_pow, ← pow_mul, ← pow_succ']
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun i => y ^ (p ^ i)) m, pow_zero, pow_one, hpow_id y, sub_self]
  refine ⟨hfwd a, fun htr => ?_⟩
  let wpHom : k →+ k :=
    { toFun := wp p
      map_zero' := wp_zero
      map_add' := wp_add }
  let imSet : Finset k := Finset.univ.image wpHom
  let kerTr : Finset k := Finset.univ.filter (fun r : k => finTrace p m r = 0)
  have hsub : imSet ⊆ kerTr := by
    intro r hr
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfwd _ ⟨y, rfl⟩⟩
  -- Bound `|ker(wpHom)| ≤ p` using roots of `X^p - X`.
  let kerWp : Finset k := Finset.univ.filter (fun y : k => wp p y = 0)
  have hker_card : kerWp.card ≤ p := by
    have hne : (X ^ p - X : k[X]) ≠ 0 := by
      have hm := (asPoly_monic (p := p) (0 : k)).ne_zero
      simpa [asPoly] using hm
    have hker_sub : kerWp.val ⊆ (X ^ p - X : k[X]).roots := by
      intro y hy
      have hy0 : wp p y = 0 := (Finset.mem_filter.mp hy).2
      rw [Polynomial.mem_roots hne]
      simpa [wp] using hy0
    have hdeg : (X ^ p - X : k[X]).natDegree = p := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp [hp]), Polynomial.natDegree_X_pow]
    calc kerWp.card = kerWp.val.card := rfl
      _ ≤ (X ^ p - X : k[X]).roots.card :=
          Multiset.card_le_card ((Multiset.le_iff_subset kerWp.nodup).mpr hker_sub)
      _ ≤ (X ^ p - X : k[X]).natDegree := Polynomial.card_roots' _
      _ = p := hdeg
  -- Fiber counting: `|k| = |imSet| * |kerWp|`.
  have hfib : ∀ r ∈ imSet, (Finset.univ.filter (fun y : k => wpHom y = r)).card = kerWp.card := by
    intro r hr
    obtain ⟨y₀, _, rfl⟩ := Finset.mem_image.mp hr
    refine Finset.card_bij (fun y _ => y - y₀) ?_ ?_ ?_
    · intro y hy
      have hy' : wpHom y = wpHom y₀ := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change wpHom (y - y₀) = 0
      rw [map_sub, hy', sub_self]
    · intro y₁ _ y₂ _ h
      exact sub_left_inj.mp h
    · intro z hz
      have hz0 : wpHom z = 0 := (Finset.mem_filter.mp hz).2
      refine ⟨z + y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right z y₀⟩
      rw [map_add, hz0, zero_add]
  have hcard_eq : Fintype.card k = imSet.card * kerWp.card := by
    calc Fintype.card k = (Finset.univ : Finset k).card := rfl
      _ = ∑ r ∈ imSet, (Finset.univ.filter (fun y : k => wpHom y = r)).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext y
            simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
            exact ⟨wpHom y, Finset.mem_image_of_mem _ (Finset.mem_univ y), rfl⟩
          · intro r₁ _ r₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro y hy₁ hy₂
            exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
      _ = ∑ _r ∈ imSet, kerWp.card := Finset.sum_congr rfl hfib
      _ = imSet.card * kerWp.card := by rw [Finset.sum_const, smul_eq_mul]
  have him_ge : p ^ (m - 1) ≤ imSet.card := by
    have hmul : p ^ (m - 1) * p ≤ imSet.card * p := by
      calc p ^ (m - 1) * p = p ^ (m - 1 + 1) := (pow_succ p (m - 1)).symm
        _ = p ^ m := by rw [Nat.sub_add_cancel hm]
        _ = Fintype.card k := hcard.symm
        _ = imSet.card * kerWp.card := hcard_eq
        _ ≤ imSet.card * p := Nat.mul_le_mul_left _ hker_card
    exact Nat.le_of_mul_le_mul_right hmul (Fact.out : p.Prime).pos
  -- Bound `|kerTr| ≤ p ^ (m - 1)` using the trace polynomial `∑_{i=0}^{m-1} X^{p^i}`.
  let trPoly : k[X] := ∑ i ∈ Finset.range m, (X : k[X]) ^ (p ^ i)
  have htrPoly_split : trPoly = (∑ i ∈ Finset.range (m - 1), (X : k[X]) ^ (p ^ i)) +
      (X : k[X]) ^ (p ^ (m - 1)) := by
    unfold trPoly
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    exact Finset.sum_range_succ _ (m - 1)
  have hlow_deg : (∑ i ∈ Finset.range (m - 1), (X : k[X]) ^ (p ^ i)).degree <
      ((X : k[X]) ^ (p ^ (m - 1))).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    rw [Polynomial.degree_X_pow]
    exact_mod_cast Nat.pow_lt_pow_right hp (Finset.mem_range.mp hi)
  have htrPoly_monic : trPoly.Monic := by
    rw [htrPoly_split, add_comm]
    exact (monic_X_pow _).add_of_left hlow_deg
  have htrPoly_deg : trPoly.natDegree = p ^ (m - 1) := by
    have hdeg : trPoly.degree = (p ^ (m - 1) : ℕ) := by
      rw [htrPoly_split, add_comm, Polynomial.degree_add_eq_left_of_degree_lt hlow_deg,
        Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have htrPoly_eval : ∀ r : k, trPoly.eval r = finTrace p m r := by
    intro r
    change (Polynomial.evalRingHom r) (∑ i ∈ Finset.range m, (X : k[X]) ^ (p ^ i)) = finTrace p m r
    rw [map_sum]
    simp [finTrace]
  have hkerTr_card : kerTr.card ≤ p ^ (m - 1) := by
    have hkerTr_sub : kerTr.val ⊆ trPoly.roots := by
      intro r hr
      rw [Polynomial.mem_roots htrPoly_monic.ne_zero, Polynomial.IsRoot, htrPoly_eval]
      exact (Finset.mem_filter.mp hr).2
    calc kerTr.card = kerTr.val.card := rfl
      _ ≤ trPoly.roots.card :=
          Multiset.card_le_card ((Multiset.le_iff_subset kerTr.nodup).mpr hkerTr_sub)
      _ ≤ trPoly.natDegree := Polynomial.card_roots' _
      _ = p ^ (m - 1) := htrPoly_deg
  have heq : imSet = kerTr :=
    Finset.eq_of_subset_of_card_le hsub (hkerTr_card.trans him_ge)
  have ha_mem : a ∈ imSet := by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp ha_mem
  exact ⟨y, hy⟩

/-- **Lemma 2.3(2) over any finite residue field `𝔽_q` (`q = p^m`)**: For `a ∈ 𝒪_F` in a
Henselian valued field of characteristic `p` with finite residue field `k_F` of order `p^m`,
`a ∈ ℘(F) ↔ Tr_{k_F/𝔽_p}(res(a)) = 0`. -/
theorem mem_wp_valRing_iff_finTrace_eq_zero {m : ℕ} (hm : 0 < m)
    [Fintype (ResField v)] (hcard : Fintype.card (ResField v) = p ^ m) (a : ValRing v) :
    InWP p (a : F) ↔ finTrace p m (resMap v a) = 0 := by
  have : CharP (ResField v) p := charP_resField (p := p) v
  rw [mem_wp_valRing_iff_res v a, mem_wp_iff_finTrace_eq_zero hm hcard]

/-- **Lemma 2.3(2) over `𝔽_p`**: If `k_F = 𝔽_p` (i.e. `∀ r : ResField v, r^p = r`), then
for `a ∈ 𝒪_F`, `a ∈ ℘(F) ↔ v a < 1`. -/
theorem mem_wp_valRing_iff_val_lt_one (hFp : ∀ r : ResField v, r ^ p = r) (a : ValRing v) :
    InWP p (a : F) ↔ v (a : F) < 1 := by
  rw [mem_wp_valRing_iff_res v a, ← resMap_eq_zero_iff v a]
  constructor
  · rintro ⟨r, hr⟩
    rw [← hr, wp, hFp r, sub_self]
  · intro h0
    exact ⟨0, by rw [wp_zero, h0]⟩

/-- **Lemma 2.2 (`lem:Odef`, valuation ring)**: In any Henselian valued field `(F, v)` of
characteristic `p` with residue field `𝔽_p`, the valuation ring `𝒪_F` has the existential
`ℒ_ring`-definition:
`x ∈ 𝒪_F ↔ ∃ y : F, (x^p - x + 1) * (y^p - y) = x^p - x`. -/
theorem mem_valRing_iff_exists_as (hFp : ∀ r : ResField v, r ^ p = r) (x : F) :
    x ∈ ValRing v ↔ ∃ y : F, (x ^ p - x + 1) * (y ^ p - y) = x ^ p - x := by
  constructor
  · intro hx
    have hu_lt : v (x ^ p - x) < 1 := by
      let xO : ValRing v := ⟨x, hx⟩
      have hres : resMap v (xO ^ p - xO) = 0 := by
        rw [map_sub, map_pow, hFp, sub_self]
      have hlt := (resMap_eq_zero_iff v (xO ^ p - xO)).mp hres
      simpa [xO] using hlt
    have hdenom_val : v (x ^ p - x + 1) = 1 := by
      rw [v.map_add_of_distinct_val (by rw [map_one]; exact hu_lt.ne), map_one, max_eq_right hu_lt.le]
    have hdenom_ne : x ^ p - x + 1 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hdenom_val
      exact zero_ne_one hdenom_val
    have hc_lt : v ((x ^ p - x) / (x ^ p - x + 1)) < 1 := by
      rw [map_div₀, hdenom_val, div_one]
      exact hu_lt
    obtain ⟨y, _, hy⟩ := as_mem_range_of_val_lt_one (p := p) v hc_lt
    refine ⟨y, ?_⟩
    change (x ^ p - x + 1) * wp p y = x ^ p - x
    rw [hy, mul_div_cancel₀ _ hdenom_ne]
  · rintro ⟨y, hy⟩
    by_contra hx
    rw [mem_valRing_iff] at hx
    push Not at hx
    have hxp_gt : v x < v (x ^ p) := by
      rw [map_pow]
      exact lt_self_pow₀ hx (Fact.out : p.Prime).one_lt
    have hu_val : v (x ^ p - x) = v x ^ p := by
      rw [v.map_sub_eq_of_lt_left hxp_gt, map_pow]
    have hu_gt : 1 < v (x ^ p - x) := by
      rw [hu_val]
      exact one_lt_pow₀ hx (Fact.out : p.Prime).ne_zero
    have hdenom_val : v (x ^ p - x + 1) = v (x ^ p - x) := by
      rw [v.map_add_of_distinct_val (by rw [map_one]; exact hu_gt.ne'), map_one, max_eq_left hu_gt.le]
    have hdenom_ne : x ^ p - x + 1 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hdenom_val
      rw [← hdenom_val] at hu_gt
      exact not_lt_of_ge zero_le_one hu_gt
    have hc_eq : wp p y = (x ^ p - x) / (x ^ p - x + 1) := by
      rw [wp, eq_div_iff hdenom_ne, mul_comm]
      exact hy
    have hc_sub_one : (x ^ p - x) / (x ^ p - x + 1) - 1 = -(1 / (x ^ p - x + 1)) := by
      field_simp [hdenom_ne]
      ring
    have hc_sub_lt : v ((x ^ p - x) / (x ^ p - x + 1) - 1) < 1 := by
      rw [hc_sub_one, v.map_neg, map_div₀, map_one, hdenom_val]
      exact div_lt_one₀ (lt_trans zero_lt_one hu_gt) |>.mpr hu_gt
    have hc_val : v ((x ^ p - x) / (x ^ p - x + 1)) = 1 := by
      have h1 := val_eq_of_val_sub_lt v (x := (x ^ p - x) / (x ^ p - x + 1)) (y := 1)
        (by simpa [map_one] using hc_sub_lt)
      simpa [map_one] using h1
    have hmem : InWP p ((⟨(x ^ p - x) / (x ^ p - x + 1), hc_val.le⟩ : ValRing v) : F) :=
      ⟨y, hc_eq⟩
    have hlt := (mem_wp_valRing_iff_val_lt_one (p := p) v hFp
      ⟨(x ^ p - x) / (x ^ p - x + 1), hc_val.le⟩).mp hmem
    exact ne_of_lt hlt hc_val

omit [HenselianLocalRing (ValRing v)] in
/-- **Lemma 2.2 (`lem:Odef`, maximal ideal)**: In any Henselian valued field `(F, v)` of
characteristic `p` with residue field `𝔽_p`,
`v x < 1 ↔ x ∈ 𝒪_F ∧ ∀ a ∈ 𝔽_pˣ, ∃ w ∈ 𝒪_F, w * (x - a) = 1`. -/
theorem val_lt_one_iff_exists_inv (hFp : ∀ r : ResField v, r ^ p = r) (x : F) :
    v x < 1 ↔ x ∈ ValRing v ∧ ∀ a : ZMod p, a ≠ 0 → ∃ w : F, w ∈ ValRing v ∧ w * (x - (a.val : F)) = 1 := by
  have : CharP (ResField v) p := charP_resField (p := p) v
  have hcast_val : ∀ a : ZMod p, a ≠ 0 → v (a.val : F) = 1 := by
    intro a ha
    have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha (by rw [← ZMod.natCast_zmod_val a, h0]; simp))
    have hlt : a.val < p := a.val_lt
    have hndvd : ¬ (p ∣ a.val) := Nat.not_dvd_of_pos_of_lt hpos hlt
    have hres_ne : resMap v (a.val : ValRing v) ≠ 0 := by
      rw [map_natCast]
      intro h0
      have hdvd : p ∣ a.val := (CharP.cast_eq_zero_iff (ResField v) p a.val).mp h0
      exact hndvd hdvd
    have hv1 := (resMap_ne_zero_iff v (a.val : ValRing v)).mp hres_ne
    simpa only [SubringClass.coe_natCast] using hv1
  constructor
  · intro hx
    refine ⟨hx.le, fun a ha => ?_⟩
    have ha_val : v (a.val : F) = 1 := hcast_val a ha
    have hdiff_val : v (x - (a.val : F)) = 1 := by
      rw [v.map_sub_eq_of_lt_right (by rw [ha_val]; exact hx), ha_val]
    have hdiff_ne : x - (a.val : F) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hdiff_val
      exact zero_ne_one hdiff_val
    refine ⟨(x - (a.val : F))⁻¹, ?_, inv_mul_cancel₀ hdiff_ne⟩
    rw [mem_valRing_iff, map_inv₀, hdiff_val, inv_one]
  · rintro ⟨hx, hinv⟩
    classical
    by_contra hge
    have hx_val : v x = 1 := le_antisymm hx (not_lt.mp hge)
    -- Since `k_F = 𝔽_p`, `res(x)` is a nonzero root of `r^p - r = 0`, hence equals `a : 𝔽_pˣ`.
    have hres_ne : resMap v ⟨x, hx⟩ ≠ 0 :=
      (resMap_ne_zero_iff v ⟨x, hx⟩).mpr hx_val
    -- Every element of `ResField v` satisfying `r^p = r` is in the image of `ZMod p`.
    have hsurj : ∃ a : ZMod p, (a.val : ResField v) = resMap v ⟨x, hx⟩ := by
      let S : Finset (ResField v) := (Finset.univ : Finset (ZMod p)).image (fun a => (a.val : ResField v))
      have hcard : S.card = p := by
        rw [Finset.card_image_of_injective]
        · exact ZMod.card p
        · intro a b hab
          dsimp only at hab
          have hval_eq : a.val = b.val := by
            rcases le_total a.val b.val with hle | hle
            · have hsub0 : ((b.val - a.val : ℕ) : ResField v) = 0 := by
                rw [Nat.cast_sub hle, hab, sub_self]
              have hdvd : p ∣ b.val - a.val := (CharP.cast_eq_zero_iff (ResField v) p _).mp hsub0
              have hltp : b.val - a.val < p := lt_of_le_of_lt (Nat.sub_le _ _) b.val_lt
              have hdiff0 : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hltp
              omega
            · have hsub0 : ((a.val - b.val : ℕ) : ResField v) = 0 := by
                rw [Nat.cast_sub hle, hab, sub_self]
              have hdvd : p ∣ a.val - b.val := (CharP.cast_eq_zero_iff (ResField v) p _).mp hsub0
              have hltp : a.val - b.val < p := lt_of_le_of_lt (Nat.sub_le _ _) a.val_lt
              have hdiff0 : a.val - b.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hltp
              omega
          exact ZMod.val_injective p hval_eq
      have hpoly_ne : (X ^ p - X : (ResField v)[X]) ≠ 0 := by
        have hm := (asPoly_monic (p := p) (0 : ResField v)).ne_zero
        simpa [asPoly] using hm
      have hroots : ∀ r ∈ S, r ∈ (X ^ p - X : (ResField v)[X]).roots := by
        intro r hr
        rw [Polynomial.mem_roots hpoly_ne]
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr
        simp [hFp]
      have hsub : S.val ⊆ (X ^ p - X : (ResField v)[X]).roots := by
        intro r hr
        exact hroots r hr
      have hcard_le : (X ^ p - X : (ResField v)[X]).roots.card ≤ p := by
        have hdeg : (X ^ p - X : (ResField v)[X]).natDegree = p := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
            (by simp [(Fact.out : p.Prime).one_lt]), Polynomial.natDegree_X_pow]
        calc (X ^ p - X : (ResField v)[X]).roots.card
            ≤ (X ^ p - X : (ResField v)[X]).natDegree := Polynomial.card_roots' _
          _ = p := hdeg
      have heq_roots : S.val = (X ^ p - X : (ResField v)[X]).roots :=
        Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset S.nodup).mpr hsub) (by simpa [hcard] using hcard_le)
      have hmem : resMap v ⟨x, hx⟩ ∈ (X ^ p - X : (ResField v)[X]).roots := by
        rw [Polynomial.mem_roots hpoly_ne]
        simp [hFp]
      rw [← heq_roots] at hmem
      have hmemS : resMap v ⟨x, hx⟩ ∈ S := hmem
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmemS
      exact ⟨a, ha⟩
    obtain ⟨a, ha_eq⟩ := hsurj
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, ZMod.val_zero, Nat.cast_zero] at ha_eq
      exact hres_ne ha_eq.symm
    obtain ⟨w, hwO, hwmul⟩ := hinv a ha_ne
    have hdiff_lt : v (x - (a.val : F)) < 1 := by
      have hres0 : resMap v (⟨x, hx⟩ - (a.val : ValRing v)) = 0 := by
        rw [map_sub, map_natCast, ha_eq, sub_self]
      have hlt := (resMap_eq_zero_iff v (⟨x, hx⟩ - (a.val : ValRing v))).mp hres0
      have hcoe : (((⟨x, hx⟩ - (a.val : ValRing v)) : ValRing v) : F) = x - (a.val : F) := by
        change ((⟨x, hx⟩ : ValRing v) : F) - ((a.val : ValRing v) : F) = x - (a.val : F)
        rw [SubringClass.coe_natCast]
      rwa [hcoe] at hlt
    have hprod_lt : v (w * (x - (a.val : F))) < 1 := by
      rw [map_mul]
      calc v w * v (x - (a.val : F)) ≤ 1 * v (x - (a.val : F)) :=
            mul_le_mul_of_nonneg_right hwO zero_le
        _ = v (x - (a.val : F)) := one_mul _
        _ < 1 := hdiff_lt
    rw [hwmul, map_one] at hprod_lt
    exact lt_irrefl 1 hprod_lt

end Lemmas22And23

/-! ### Henselian `n`-th Roots of Principal Units (`p ∤ n`) -/

section TameHenselRoots

variable {p : ℕ} [Fact p.Prime]
variable {F : Type u} [Field F] [CharP F p]
variable {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation F Γ₀) [HenselianLocalRing (ValRing v)]

/-- For any `n ≥ 1` prime to `p` and any principal unit `u ∈ 1 + 𝔪_F` in a Henselian
valued field of characteristic `p`, `u` has a unique `n`-th root in `1 + 𝔪_F`. -/
theorem exists_unique_root_principalUnit {n : ℕ} (hn : ¬ (p ∣ n)) {u : F}
    (hu : v (u - 1) < 1) :
    ∃! y : F, v (y - 1) < 1 ∧ y ^ n = u := by
  have : CharP (ResField v) p := charP_resField (p := p) v
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 => hn (h0 ▸ dvd_zero p))
  have hu_val : v u = 1 := by
    have := val_eq_of_val_sub_lt v (x := u) (y := 1) (by simpa [map_one] using hu)
    simpa [map_one] using this
  let uO : ValRing v := ⟨u, hu_val.le⟩
  let f : (ValRing v)[X] := X ^ n - C uO
  have hf_mon : f.Monic := by
    have hlt : (C uO : (ValRing v)[X]).degree < (X ^ n : (ValRing v)[X]).degree := by
      rw [degree_X_pow]
      exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hn_pos)
    exact (monic_X_pow n).sub_of_left hlt
  have heval : v ((f.eval 1 : ValRing v) : F) < 1 := by
    have h1 : ((f.eval 1 : ValRing v) : F) = -(u - 1) := by
      simp [f, uO]
    rw [h1, v.map_neg]
    exact hu
  have hderiv : v ((f.derivative.eval 1 : ValRing v) : F) = 1 := by
    have hres_ne : resMap v (n : ValRing v) ≠ 0 := by
      rw [map_natCast]
      intro h0
      exact hn ((CharP.cast_eq_zero_iff (ResField v) p n).mp h0)
    have hn_val : v (n : F) = 1 := by
      have hv1 := (resMap_ne_zero_iff v (n : ValRing v)).mp hres_ne
      simpa only [SubringClass.coe_natCast] using hv1
    have hder : ((f.derivative.eval 1 : ValRing v) : F) = (n : F) := by
      simp [f, derivative_X_pow]
    rw [hder]
    exact hn_val
  obtain ⟨yO, ⟨hy_root, hy_lt⟩, hy_uniq⟩ := hensel_lift_simple_root v f hf_mon 1 heval hderiv
  refine ⟨yO.1, ⟨by simpa using hy_lt, ?_⟩, ?_⟩
  · have h0 : yO ^ n - uO = 0 := by simpa [f] using hy_root
    simpa [uO] using congrArg Subtype.val (sub_eq_zero.mp h0)
  · rintro z ⟨hz_lt, hz_pow⟩
    have hz_val : v z = 1 := by
      have := val_eq_of_val_sub_lt v (x := z) (y := 1) (by simpa [map_one] using hz_lt)
      simpa [map_one] using this
    let zO : ValRing v := ⟨z, hz_val.le⟩
    have hz_root : f.IsRoot zO := by
      rw [Polynomial.IsRoot, show f.eval zO = zO ^ n - uO by simp [f]]
      apply Subtype.ext
      simpa [zO, uO] using sub_eq_zero.mpr hz_pow
    have hzeq := hy_uniq zO ⟨hz_root, by simpa [zO] using hz_lt⟩
    exact congrArg Subtype.val hzeq

end TameHenselRoots

/-! ### Proposition 2.5 (`prop:C1`), Lemma 2.6 (`lem:tame`), Lemma 2.10 (`lem:RMC0`),
    Lemma 7.1 (`lem:baseA`), and Lemma 7.2 (`lem:purelyinsep`) -/

section PropC1AndBaseA

variable {p : ℕ} [Fact p.Prime]
variable {K₂ : Type u} [Field K₂] [CharP K₂ p]
variable {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v₂ : Valuation K₂ Γ₀)

omit [Fact p.Prime] in
/-- Any subfield inherits characteristic `p`. -/
theorem charP_subfield (K₁ : Subfield K₂) : CharP K₁ p where
  cast_eq_zero_iff n := by
    rw [← CharP.cast_eq_zero_iff K₂ p n]
    constructor
    · intro h; simpa using congrArg K₁.subtype h
    · intro h; apply Subtype.ext; simpa using h

/-- **Proposition 2.5 (Criterion `(C1)` vs. `Sol_d`)**: For a subfield `K₁ ≤ K₂`, `K₁` is
relatively algebraically closed in `K₂` if and only if every nonzero polynomial over `K₁`
having a root in `K₂` already has a root in `K₁`. -/
theorem relAlgClosed_iff_sol (K₁ : Subfield K₂) :
    IsRelAlgClosed K₁ ↔
      ∀ P : K₁[X], P ≠ 0 → (∃ α : K₂, P.eval₂ K₁.subtype α = 0) → ∃ a : K₁, P.eval a = 0 := by
  constructor
  · intro hC1 P hP ⟨α, hα⟩
    have hα_alg : IsAlgebraic K₁ α := ⟨P, hP, by rw [Polynomial.aeval_def]; exact hα⟩
    have hα_mem : α ∈ K₁ := hC1 α hα_alg
    refine ⟨⟨α, hα_mem⟩, ?_⟩
    apply K₁.subtype.injective
    have hev : K₁.subtype (P.eval ⟨α, hα_mem⟩) = P.eval₂ K₁.subtype α := by
      rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂]
      rfl
    rw [hev, hα, map_zero]
  · intro hSol α ⟨P, hP, hα⟩
    have hα_int : IsIntegral K₁ α := isAlgebraic_iff_isIntegral.mp ⟨P, hP, hα⟩
    let Q := minpoly K₁ α
    have hQ_ne : Q ≠ 0 := minpoly.ne_zero hα_int
    have hQ_root : Q.eval₂ K₁.subtype α = 0 := by
      have h := minpoly.aeval K₁ α
      rw [Polynomial.aeval_def] at h
      exact h
    obtain ⟨a, ha⟩ := hSol Q hQ_ne ⟨α, hQ_root⟩
    have hdvd : X - C a ∣ Q := Polynomial.dvd_iff_isRoot.mpr ha
    have hQ_irr : Irreducible Q := minpoly.irreducible hα_int
    have hlin_deg : (X - C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
    have hQ_assoc : Associated (X - C a) Q := by
      rcases hdvd with ⟨R, hR⟩
      rcases hQ_irr.isUnit_or_isUnit hR with hu | hu
      · exfalso
        have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      · exact ⟨hu.unit, hR.symm⟩
    rcases hQ_assoc with ⟨u, hu⟩
    have hlin_root : (X - C a).eval₂ K₁.subtype α = 0 := by
      have hmul : ((X - C a) * (u : K₁[X])).eval₂ K₁.subtype α = 0 := by
        rw [hu]; exact hQ_root
      rw [Polynomial.eval₂_mul] at hmul
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact h1
      · exfalso
        have hu_unit : IsUnit ((u : K₁[X]).eval₂ K₁.subtype α) :=
          u.isUnit.map (Polynomial.eval₂RingHom K₁.subtype α)
        exact hu_unit.ne_zero h2
    have hα_eq : α = (a : K₂) := sub_eq_zero.mp (by simpa using hlin_root)
    rw [hα_eq]
    exact a.2

/-- **Proposition 2.5 (Torsion-free value group quotient)**: Let `K₁ ≤ K₂` be valued fields
with `K₁` perfect and relatively algebraically closed in `K₂`, `(K₂, v₂)` Henselian with
residue field `𝔽_p`. Then `Γ_{K₂} / Γ_{K₁}` is torsion-free: if `x ∈ K₂`, `n ≥ 1`, and
`v₂(x)^n = v₂(a)` for some `a ∈ K₁`, then `v₂(x) = v₂(b)` for some `b ∈ K₁`. -/
theorem valueGroup_torsionFree_of_relAlgClosed
    [HenselianLocalRing (ValRing v₂)]
    (hFp : ∀ r : ResField v₂, r ^ p = r)
    (K₁ : Subfield K₂) [PerfectField K₁] (hC1 : IsRelAlgClosed K₁)
    {x : K₂} {n : ℕ} (hn : n ≠ 0) {a : K₁} (ha : v₂ x ^ n = v₂ (a : K₂)) :
    ∃ b : K₁, v₂ x = v₂ (b : K₂) := by
  have : CharP (ResField v₂) p := charP_resField (p := p) v₂
  have : CharP K₁ p := charP_subfield (p := p) K₁
  have : ExpChar K₁ p := .prime (Fact.out : p.Prime)
  -- Strong induction on `n`: strip factors of `p` using perfectness of `K₁`.
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases hpdvd : p ∣ n
    · rcases hpdvd with ⟨m, rfl⟩
      have hm_ne : m ≠ 0 := fun h0 => hn (by simp [h0])
      have hm_lt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm_ne) (Fact.out : p.Prime).one_lt
      -- Since `K₁` is perfect, write `a = a₁^p`.
      obtain ⟨a₁, ha₁⟩ := (surjective_frobenius K₁ p) a
      have ha₁' : a₁ ^ p = a := ha₁
      have hpow : (v₂ x ^ m) ^ p = (v₂ (a₁ : K₂)) ^ p := by
        rw [← pow_mul, mul_comm m p, ha, ← ha₁']
        have hcoe : ((a₁ ^ p : K₁) : K₂) = (a₁ : K₂) ^ p := map_pow K₁.subtype a₁ p
        rw [hcoe, map_pow]
      have hxm : v₂ x ^ m = v₂ (a₁ : K₂) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (pow_lt_pow_left₀ hlt zero_le (Fact.out : p.Prime).ne_zero).ne hpow
        · exact (pow_lt_pow_left₀ hgt zero_le (Fact.out : p.Prime).ne_zero).ne hpow.symm
      exact ih m hm_lt hm_ne hxm
    · -- Now `p ∤ n`.
      by_cases hx0 : x = 0
      · exact ⟨0, by simp [hx0]⟩
      have ha0 : (a : K₂) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at ha
        have hvx0 : v₂ x = 0 := eq_zero_of_pow_eq_zero ha
        exact hx0 ((Valuation.zero_iff v₂).mp hvx0)
      -- Write `x^n = a * u` with `v₂(u) = 1`.
      let u : K₂ := x ^ n / (a : K₂)
      have hu_val : v₂ u = 1 := by
        rw [map_div₀, map_pow, ha, div_self (by intro h0; exact ha0 ((Valuation.zero_iff v₂).mp h0))]
      -- Since `k_{K₂} = 𝔽_p`, `res(u) = c ∈ 𝔽_pˣ`, so `u / c ∈ 1 + 𝔪`.
      have hres_u : ∃ c : ZMod p, c ≠ 0 ∧ v₂ (u - (c.val : K₂)) < 1 := by
        have hnot_lt : ¬ v₂ u < 1 := by rw [hu_val]; exact lt_irrefl 1
        rw [val_lt_one_iff_exists_inv (p := p) v₂ hFp u] at hnot_lt
        push Not at hnot_lt
        obtain ⟨c, hc_ne, hc_noinv⟩ := hnot_lt hu_val.le
        refine ⟨c, hc_ne, ?_⟩
        by_contra hge
        have hpos : 0 < c.val := Nat.pos_of_ne_zero (fun h0 => hc_ne (by rw [← ZMod.natCast_zmod_val c, h0]; simp))
        have hndvd : ¬ (p ∣ c.val) := Nat.not_dvd_of_pos_of_lt hpos c.val_lt
        have hc_val : v₂ (c.val : K₂) = 1 := by
          have hres_ne : resMap v₂ (c.val : ValRing v₂) ≠ 0 := by
            rw [map_natCast]
            intro h0
            exact hndvd ((CharP.cast_eq_zero_iff (ResField v₂) p c.val).mp h0)
          have hv1 := (resMap_ne_zero_iff v₂ (c.val : ValRing v₂)).mp hres_ne
          simpa only [SubringClass.coe_natCast] using hv1
        have hdiff_le : v₂ (u - (c.val : K₂)) ≤ 1 :=
          (v₂.map_sub _ _).trans (max_le hu_val.le hc_val.le)
        have hdiff_eq : v₂ (u - (c.val : K₂)) = 1 := le_antisymm hdiff_le (not_lt.mp hge)
        have hdiff_ne : u - (c.val : K₂) ≠ 0 := by
          intro h0; rw [h0, map_zero] at hdiff_eq; exact zero_ne_one hdiff_eq
        exact hc_noinv (u - (c.val : K₂))⁻¹
          (by rw [mem_valRing_iff, map_inv₀, hdiff_eq, inv_one]) (inv_mul_cancel₀ hdiff_ne)
      obtain ⟨c, hc_ne, huc_lt⟩ := hres_u
      have hc_val : v₂ (c.val : K₂) = 1 := by
        have hpos : 0 < c.val := Nat.pos_of_ne_zero (fun h0 => hc_ne (by rw [← ZMod.natCast_zmod_val c, h0]; simp))
        have hndvd : ¬ (p ∣ c.val) := Nat.not_dvd_of_pos_of_lt hpos c.val_lt
        have hres_ne : resMap v₂ (c.val : ValRing v₂) ≠ 0 := by
          rw [map_natCast]
          intro h0
          exact hndvd ((CharP.cast_eq_zero_iff (ResField v₂) p c.val).mp h0)
        have hv1 := (resMap_ne_zero_iff v₂ (c.val : ValRing v₂)).mp hres_ne
        simpa only [SubringClass.coe_natCast] using hv1
      have hc_K2_ne : (c.val : K₂) ≠ 0 := by
        intro h0; rw [h0, map_zero] at hc_val; exact zero_ne_one hc_val
      have hu1_lt : v₂ (u / (c.val : K₂) - 1) < 1 := by
        have hrew : u / (c.val : K₂) - 1 = (u - (c.val : K₂)) / (c.val : K₂) := by
          field_simp [hc_K2_ne]
        rw [hrew, map_div₀, hc_val, div_one]
        exact huc_lt
      -- Hensel lift `u₁ ∈ 1 + 𝔪` with `u₁^n = u / c`.
      obtain ⟨u₁, ⟨hu₁_lt, hu₁_pow⟩, _⟩ := exists_unique_root_principalUnit (p := p) v₂ hpdvd hu1_lt
      have hu₁_val : v₂ u₁ = 1 := by
        have := val_eq_of_val_sub_lt v₂ (x := u₁) (y := 1) (by simpa [map_one] using hu₁_lt)
        simpa [map_one] using this
      have hu₁_ne : u₁ ≠ 0 := by
        intro h0; rw [h0, map_zero] at hu₁_val; exact zero_ne_one hu₁_val
      -- Now `(x / u₁)^n = a * c ∈ K₁`, so `x / u₁` is algebraic over `K₁`, hence in `K₁` by `(C1)`.
      let ac : K₁ := a * (c.val : K₁)
      have hpow_eq : (x / u₁) ^ n = (ac : K₂) := by
        rw [div_pow, hu₁_pow]
        change x ^ n / ((x ^ n / (a : K₂)) / (c.val : K₂)) = (a : K₂) * (c.val : K₂)
        field_simp [ha0, hc_K2_ne, hx0]
      have halg : IsAlgebraic K₁ (x / u₁) := by
        refine ⟨X ^ n - C ac, ?_, ?_⟩
        · have hlt : (C ac : K₁[X]).degree < (X ^ n : K₁[X]).degree := by
            rw [degree_X_pow]
            exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.pos_of_ne_zero hn)
          exact ((monic_X_pow n).sub_of_left hlt).ne_zero
        · simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
            Polynomial.eval₂_C, hpow_eq]
          exact sub_self _
      have hmem : x / u₁ ∈ K₁ := hC1 (x / u₁) halg
      refine ⟨⟨x / u₁, hmem⟩, ?_⟩
      change v₂ x = v₂ (x / u₁)
      rw [map_div₀, hu₁_val, div_one]

/-- **Lemma 2.6 (`lem:tame`, radical factorization)**: In a Henselian valued field `(K₂, v₂)`
of characteristic `p` with `k_{K₂} = 𝔽_p` and cyclic `Γ/eΓ` generated by `v₂(t)` (`p ∤ e`),
every `a ∈ K₂ˣ` factors as `a = t^i * c^e * ζ * u₁^e` with `0 ≤ i < e`, `c ∈ K₂ˣ`,
`ζ ∈ 𝔽_pˣ`, and `u₁ ∈ 1 + 𝔪`. Hence any `e`-th root `a^(1/e)` lies in `K₂(t^(1/e), ζ^(1/e))`. -/
theorem tame_radical_factorization
    [HenselianLocalRing (ValRing v₂)]
    (hFp : ∀ r : ResField v₂, r ^ p = r)
    {t : K₂} {e : ℕ} (he : ¬ (p ∣ e))
    (hG2 : ∀ a : K₂, a ≠ 0 → ∃ i < e, ∃ c : K₂, c ≠ 0 ∧ v₂ (a / (t ^ i * c ^ e)) = 1)
    {a : K₂} (ha : a ≠ 0) :
    ∃ i < e, ∃ c : K₂, c ≠ 0 ∧ ∃ ζ : ZMod p, ζ ≠ 0 ∧ ∃ u₁ : K₂,
      v₂ (u₁ - 1) < 1 ∧ a = t ^ i * c ^ e * (ζ.val : K₂) * u₁ ^ e := by
  have : CharP (ResField v₂) p := charP_resField (p := p) v₂
  obtain ⟨i, hi, c, hc, hu_val⟩ := hG2 a ha
  let u : K₂ := a / (t ^ i * c ^ e)
  have htce_ne : t ^ i * c ^ e ≠ 0 := by
    intro h0
    have : v₂ (a / (t ^ i * c ^ e)) = 0 := by rw [h0, div_zero, map_zero]
    rw [hu_val] at this
    exact one_ne_zero this
  -- Extract residue `ζ ∈ 𝔽_pˣ` of `u`.
  have hnot_lt : ¬ v₂ u < 1 := by rw [show v₂ u = 1 from hu_val]; exact lt_irrefl 1
  rw [val_lt_one_iff_exists_inv (p := p) v₂ hFp u] at hnot_lt
  push Not at hnot_lt
  obtain ⟨ζ, hζ_ne, hζ_noinv⟩ := hnot_lt hu_val.le
  have hζ_val : v₂ (ζ.val : K₂) = 1 := by
    have hpos : 0 < ζ.val := Nat.pos_of_ne_zero (fun h0 => hζ_ne (by rw [← ZMod.natCast_zmod_val ζ, h0]; simp))
    have hndvd : ¬ (p ∣ ζ.val) := Nat.not_dvd_of_pos_of_lt hpos ζ.val_lt
    have hres_ne : resMap v₂ (ζ.val : ValRing v₂) ≠ 0 := by
      rw [map_natCast]
      intro h0
      exact hndvd ((CharP.cast_eq_zero_iff (ResField v₂) p ζ.val).mp h0)
    have hv1 := (resMap_ne_zero_iff v₂ (ζ.val : ValRing v₂)).mp hres_ne
    simpa only [SubringClass.coe_natCast] using hv1
  have hζ_K2_ne : (ζ.val : K₂) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hζ_val; exact zero_ne_one hζ_val
  have huζ_lt : v₂ (u - (ζ.val : K₂)) < 1 := by
    by_contra hge
    have hdiff_eq : v₂ (u - (ζ.val : K₂)) = 1 :=
      le_antisymm ((v₂.map_sub _ _).trans (max_le hu_val.le hζ_val.le)) (not_lt.mp hge)
    have hdiff_ne : u - (ζ.val : K₂) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hdiff_eq; exact zero_ne_one hdiff_eq
    exact hζ_noinv (u - (ζ.val : K₂))⁻¹
      (by rw [mem_valRing_iff, map_inv₀, hdiff_eq, inv_one]) (inv_mul_cancel₀ hdiff_ne)
  have hu1_lt : v₂ (u / (ζ.val : K₂) - 1) < 1 := by
    have hrew : u / (ζ.val : K₂) - 1 = (u - (ζ.val : K₂)) / (ζ.val : K₂) := by
      field_simp [hζ_K2_ne]
    rw [hrew, map_div₀, hζ_val, div_one]
    exact huζ_lt
  obtain ⟨u₁, ⟨hu₁_lt, hu₁_pow⟩, _⟩ := exists_unique_root_principalUnit (p := p) v₂ he hu1_lt
  refine ⟨i, hi, c, hc, ζ, hζ_ne, u₁, hu₁_lt, ?_⟩
  rw [hu₁_pow]
  have hti_ne : t ^ i ≠ 0 := left_ne_zero_of_mul htce_ne
  change a = t ^ i * c ^ e * (ζ.val : K₂) * ((a / (t ^ i * c ^ e)) / (ζ.val : K₂))
  field_simp [hti_ne, hc, hζ_K2_ne]

omit [Fact p.Prime] [CharP K₂ p] in
/-- **Lemma 2.10 (`lem:RMC0`)**: In dimension `0`, if `K₁ ≤ K₂` satisfies `(C1)` and a
point `w₂ : K₂` is algebraic over `K₁`, then `w₂ ∈ K₁`; moreover any function `g` with
`g(w₂) ∈ L` (for a field `L` inside `K₁_bar * K₂`) that avoids `℘(K₁_bar * K₂)` automatically
avoids `℘(L)`. -/
theorem rmc_zero_of_relAlgClosed (K₁ : Subfield K₂) (hC1 : IsRelAlgClosed K₁)
    {w₂ : K₂} (hw₂ : IsAlgebraic K₁ w₂)
    {L M : Type*} [CommRing L] [CommRing M] (ιLM : L →+* M)
    {N : ℕ} (g : Fin N → L) (hg : ∀ j, ¬ InWP p (ιLM (g j))) :
    w₂ ∈ K₁ ∧ ∀ j, ¬ InWP p (g j) := by
  refine ⟨hC1 w₂ hw₂, fun j ⟨y, hy⟩ => hg j ⟨ιLM y, ?_⟩⟩
  rw [← wp_map ιLM y, hy]

/-- **Lemma 7.1 (`lem:baseA`)**: Given any subfield `F` with `K₁ ≤ F ≤ K₂`, its relative
algebraic closure `A` in `K₂` is a subfield containing `F`, relatively algebraically closed
in `K₂`, perfect (when `K₂` is perfect), Henselian (when `(K₂, v₂)` is Henselian), with
residue field `𝔽_p` (when `k_{K₂} = 𝔽_p`), and `A ∩ K₁_bar = K₁` (when `K₁` satisfies `(C1)`). -/
def relAlgClosure (F : Subfield K₂) : Subfield K₂ where
  carrier := {x : K₂ | IsAlgebraic F x}
  mul_mem' {a b} ha hb :=
    isAlgebraic_iff_isIntegral.mpr
      ((isAlgebraic_iff_isIntegral.mp ha).mul (isAlgebraic_iff_isIntegral.mp hb))
  one_mem' := isAlgebraic_iff_isIntegral.mpr isIntegral_one
  add_mem' {a b} ha hb :=
    isAlgebraic_iff_isIntegral.mpr
      ((isAlgebraic_iff_isIntegral.mp ha).add (isAlgebraic_iff_isIntegral.mp hb))
  zero_mem' := isAlgebraic_iff_isIntegral.mpr isIntegral_zero
  neg_mem' {a} ha :=
    isAlgebraic_iff_isIntegral.mpr (isAlgebraic_iff_isIntegral.mp ha).neg
  inv_mem' {a} ha := by
    by_cases ha0 : a = 0
    · simpa [ha0] using isAlgebraic_iff_isIntegral.mpr isIntegral_zero
    · exact isAlgebraic_iff_isIntegral.mpr
        (isAlgebraic_iff_isIntegral.mp ha).inv

theorem le_relAlgClosure (F : Subfield K₂) : F ≤ relAlgClosure F :=
  fun x hx => isAlgebraic_iff_isIntegral.mpr (isIntegral_algebraMap (x := (⟨x, hx⟩ : F)))

theorem relAlgClosure_isRelAlgClosed (F : Subfield K₂) :
    IsRelAlgClosed (relAlgClosure F) := by
  intro x hx
  let _ : Algebra F (relAlgClosure F) := (Subfield.inclusion (le_relAlgClosure F)).toAlgebra
  have : IsScalarTower F (relAlgClosure F) K₂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral (relAlgClosure F) x := isAlgebraic_iff_isIntegral.mp hx
  have : Algebra.IsIntegral F (relAlgClosure F) :=
    ⟨fun y => by
      have hy : IsIntegral F (y : K₂) := isAlgebraic_iff_isIntegral.mp y.2
      exact isIntegral_algebraMap_iff.mp hy⟩
  exact isAlgebraic_iff_isIntegral.mpr (isIntegral_trans (R := F) (A := relAlgClosure F) x h1)

theorem relAlgClosure_isPerfect [PerfectField K₂] (F : Subfield K₂) :
    PerfectField (relAlgClosure F) := by
  obtain ⟨q, hq⟩ := CharP.exists K₂
  rcases eq_or_ne q 0 with rfl | hq0
  · have : CharZero K₂ := CharP.charP_to_charZero K₂
    have : CharZero (relAlgClosure F) :=
      { cast_injective := fun m n h => by
          have h' : ((m : relAlgClosure F) : K₂) = ((n : relAlgClosure F) : K₂) :=
            congrArg (relAlgClosure F).subtype h
          rw [SubringClass.coe_natCast, SubringClass.coe_natCast] at h'
          exact Nat.cast_injective h' }
    exact PerfectField.ofCharZero
  · have : CharP K₂ q := hq
    have hqPrime : q.Prime := (CharP.char_is_prime_or_zero K₂ q).resolve_right hq0
    have : Fact q.Prime := ⟨hqPrime⟩
    have : ExpChar K₂ q := .prime hqPrime
    have : CharP (relAlgClosure F) q := charP_subfield (p := q) (relAlgClosure F)
    have : ExpChar (relAlgClosure F) q := .prime hqPrime
    have hsurj : Function.Surjective (frobenius (relAlgClosure F) q) := by
      intro x
      obtain ⟨y, hy⟩ := (surjective_frobenius K₂ q) (x : K₂)
      have hy' : y ^ q = (x : K₂) := hy
      have hy_alg : IsAlgebraic (relAlgClosure F) y := by
        refine ⟨X ^ q - C x, ?_, ?_⟩
        · have hlt : (C x : (relAlgClosure F)[X]).degree < (X ^ q : (relAlgClosure F)[X]).degree := by
            rw [degree_X_pow]
            exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hqPrime.pos)
          exact ((monic_X_pow q).sub_of_left hlt).ne_zero
        · simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
            Polynomial.eval₂_C]
          change y ^ q - (x : K₂) = 0
          exact sub_eq_zero.mpr hy'
      have hy_mem : y ∈ relAlgClosure F := relAlgClosure_isRelAlgClosed F y hy_alg
      refine ⟨⟨y, hy_mem⟩, ?_⟩
      apply Subtype.ext
      exact hy'
    have : PerfectRing (relAlgClosure F) q := PerfectRing.ofSurjective _ _ hsurj
    exact PerfectRing.toPerfectField (relAlgClosure F) q

theorem relAlgClosure_isHenselian [HenselianLocalRing (ValRing v₂)] (F : Subfield K₂) :
    HenselianLocalRing (ValRing (restrictVal v₂ (relAlgClosure F))) :=
  henselian_of_relAlgClosed v₂ (relAlgClosure F) (relAlgClosure_isRelAlgClosed F)

omit [Fact p.Prime] [CharP K₂ p] in
theorem relAlgClosure_resField_eq_Fp (hFp : ∀ r : ResField v₂, r ^ p = r) (F : Subfield K₂) :
    ∀ r : ResField (restrictVal v₂ (relAlgClosure F)), r ^ p = r := by
  let A := relAlgClosure F
  let ι : ValRing (restrictVal v₂ A) →+* ValRing v₂ :=
    { toFun := fun x => ⟨(x : A).1, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  intro r
  obtain ⟨x, rfl⟩ := resMap_surjective (restrictVal v₂ A) r
  have hres2 : resMap v₂ (ι (x ^ p - x)) = 0 := by
    rw [map_sub, map_pow, map_sub, map_pow, hFp, sub_self]
  have hlt2 : v₂ ((ι (x ^ p - x) : ValRing v₂) : K₂) < 1 :=
    (resMap_eq_zero_iff v₂ _).mp hres2
  have hlt1 : restrictVal v₂ A ((x ^ p - x : ValRing (restrictVal v₂ A)) : A) < 1 := hlt2
  have hres1 : resMap (restrictVal v₂ A) (x ^ p - x) = 0 :=
    (resMap_eq_zero_iff (restrictVal v₂ A) _).mpr hlt1
  rw [map_sub, map_pow, sub_eq_zero] at hres1
  exact hres1

theorem relAlgClosure_inter_algClosure_eq (K₁ F : Subfield K₂)
    (hC1 : IsRelAlgClosed K₁) (x : K₂) (_hxA : x ∈ relAlgClosure F) (hx1 : IsAlgebraic K₁ x) :
    x ∈ K₁ :=
  hC1 x hx1

omit [Fact p.Prime] [CharP K₂ p] in
/-- **Proposition 2.5 & Lemma 7.1(4) (Galois restriction isomorphism)**:
If `M` and `K₂` are intermediate fields of `E / K₁` with `M / K₁` finite normal, `E / K₂` finite
Galois, `M ⊔ K₂ = ⊤`, and `M ⊓ K₂ = ⊥` (linear disjointness from `(C1)`), then restriction
gives a group isomorphism `Gal(E / K₂) ≃* Gal(M / K₁)`. -/
def galois_compositum_equiv
    {K₁ E : Type*} [Field K₁] [Field E] [Algebra K₁ E]
    (M L : IntermediateField K₁ E) [Normal K₁ M]
    [FiniteDimensional K₁ M] [FiniteDimensional L E] [IsGalois L E]
    (hsup : M ⊔ L = ⊤) (hinf : M ⊓ L = ⊥) :
    (E ≃ₐ[L] E) ≃* (M ≃ₐ[K₁] M) :=
  MulEquiv.ofBijective
    (IntermediateField.restrictRestrictAlgEquivMapHom K₁ M L E)
    ⟨IntermediateField.restrictRestrictAlgEquivMapHom_injective M L hsup,
     IntermediateField.restrictRestrictAlgEquivMapHom_surjective M L hinf⟩

omit [Fact p.Prime] [CharP K₂ p] in
/-- **Lemma 7.1(1) (`A' K₂ ∩ M = A'`)**: Under the hypotheses of `galois_compositum_equiv` with
`M / K₁` Galois, for every intermediate field `A' ≤ M`, the compositum `A' K₂` intersects `M`
precisely in `A'`. -/
theorem compositum_inter_eq
    {K₁ E : Type*} [Field K₁] [Field E] [Algebra K₁ E]
    (M L : IntermediateField K₁ E) [IsGalois K₁ M]
    [FiniteDimensional K₁ M] [FiniteDimensional L E] [IsGalois L E]
    (hsup : M ⊔ L = ⊤) (hinf : M ⊓ L = ⊥)
    (A' : IntermediateField K₁ M) :
    ∀ x : M, (x : E) ∈ A'.map (IsScalarTower.toAlgHom K₁ M E) ⊔ L → x ∈ A' := by
  intro x hx
  let res := galois_compositum_equiv M L hsup hinf
  rw [← IsGalois.fixedField_fixingSubgroup A']
  rw [IntermediateField.mem_fixedField_iff]
  intro τ hτ
  let σ : E ≃ₐ[L] E := res.symm τ
  have hresσ : IntermediateField.restrictRestrictAlgEquivMapHom K₁ M L E σ = τ :=
    res.apply_symm_apply τ
  -- The fixed subfield of `σ` inside `E` contains both `A'` and `L`, hence `A' ⊔ L`.
  let fixσ : IntermediateField K₁ E :=
    { carrier := {z : E | σ z = z}
      mul_mem' := fun {a b} ha hb => by
        change σ (a * b) = a * b
        rw [map_mul, ha, hb]
      one_mem' := map_one σ
      add_mem' := fun {a b} ha hb => by
        change σ (a + b) = a + b
        rw [map_add, ha, hb]
      zero_mem' := map_zero σ
      inv_mem' := fun {a} ha => by
        change σ a⁻¹ = a⁻¹
        rw [map_inv₀, ha]
      algebraMap_mem' := fun r => by
        change σ (algebraMap K₁ E r) = algebraMap K₁ E r
        have : algebraMap K₁ E r = algebraMap L E (algebraMap K₁ L r) :=
          IsScalarTower.algebraMap_apply K₁ L E r
        rw [this, σ.commutes] }
  have hA_le : A'.map (IsScalarTower.toAlgHom K₁ M E) ≤ fixσ := by
    rintro z ⟨y, hy, rfl⟩
    change σ (y : E) = (y : E)
    have hact : (IntermediateField.restrictRestrictAlgEquivMapHom K₁ M L E σ y : E) = σ (y : E) :=
      IntermediateField.restrictRestrictAlgEquivMapHom_apply M L σ y
    rw [← hact, hresσ]
    exact congrArg Subtype.val (hτ ⟨y, hy⟩)
  have hL_le : L ≤ fixσ := fun z hz => σ.commutes ⟨z, hz⟩
  have hxfix : (x : E) ∈ fixσ := (sup_le hA_le hL_le) hx
  have hactx : (IntermediateField.restrictRestrictAlgEquivMapHom K₁ M L E σ x : E) = σ (x : E) :=
    IntermediateField.restrictRestrictAlgEquivMapHom_apply M L σ x
  apply Subtype.ext
  rw [← hresσ, hactx]
  exact hxfix

section
include p

/-- **Lemma 7.1(3) (Torsion-free value group quotient over finite extensions `A'`)**:
If `A' ≤ L₂` is a perfect relatively algebraically closed subfield of a Henselian char-`p`
valued field `(L₂, v₂)` with the same residue field (every residue in `k_{L₂}` lifts to `𝒪_{A'}`),
then `Γ_{L₂} / Γ_{A'}` is torsion-free. -/
theorem valueGroup_torsionFree_of_resField_eq
    [HenselianLocalRing (ValRing v₂)]
    (A' : Subfield K₂) [PerfectField A'] (hC1 : IsRelAlgClosed A')
    (hRes : ∀ u : ValRing v₂, v₂ (u : K₂) = 1 →
      ∃ u₀ : A', v₂ (u₀ : K₂) = 1 ∧ v₂ ((u : K₂) - (u₀ : K₂)) < 1)
    {x : K₂} {n : ℕ} (hn : n ≠ 0) {a : A'} (ha : v₂ x ^ n = v₂ (a : K₂)) :
    ∃ b : A', v₂ x = v₂ (b : K₂) := by
  have : CharP A' p := charP_subfield (p := p) A'
  have : ExpChar A' p := .prime (Fact.out : p.Prime)
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases hpdvd : p ∣ n
    · rcases hpdvd with ⟨m, rfl⟩
      have hm_ne : m ≠ 0 := fun h0 => hn (by simp [h0])
      have hm_lt : m < p * m :=
        lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm_ne) (Fact.out : p.Prime).one_lt
      obtain ⟨a₁, ha₁⟩ := (surjective_frobenius A' p) a
      have ha₁' : a₁ ^ p = a := ha₁
      have hpow : (v₂ x ^ m) ^ p = (v₂ (a₁ : K₂)) ^ p := by
        rw [← pow_mul, mul_comm m p, ha, ← ha₁']
        have hcoe : ((a₁ ^ p : A') : K₂) = (a₁ : K₂) ^ p := map_pow A'.subtype a₁ p
        rw [hcoe, map_pow]
      have hxm : v₂ x ^ m = v₂ (a₁ : K₂) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (pow_lt_pow_left₀ hlt zero_le (Fact.out : p.Prime).ne_zero).ne hpow
        · exact (pow_lt_pow_left₀ hgt zero_le (Fact.out : p.Prime).ne_zero).ne hpow.symm
      exact ih m hm_lt hm_ne hxm
    · by_cases hx0 : x = 0
      · exact ⟨0, by simp [hx0]⟩
      have ha0 : (a : K₂) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at ha
        exact hx0 ((Valuation.zero_iff v₂).mp (eq_zero_of_pow_eq_zero ha))
      let u : K₂ := x ^ n / (a : K₂)
      have hu_val : v₂ u = 1 := by
        rw [map_div₀, map_pow, ha, div_self (by intro h0; exact ha0 ((Valuation.zero_iff v₂).mp h0))]
      obtain ⟨u₀, hu₀_val, hu_sub⟩ := hRes ⟨u, hu_val.le⟩ hu_val
      have hu₀_ne : (u₀ : K₂) ≠ 0 := by
        intro h0; rw [h0, map_zero] at hu₀_val; exact zero_ne_one hu₀_val
      have hu1_lt : v₂ (u / (u₀ : K₂) - 1) < 1 := by
        have hrew : u / (u₀ : K₂) - 1 = (u - (u₀ : K₂)) / (u₀ : K₂) := by
          field_simp [hu₀_ne]
        rw [hrew, map_div₀, hu₀_val, div_one]
        exact hu_sub
      obtain ⟨u₁, ⟨hu₁_lt, hu₁_pow⟩, _⟩ := exists_unique_root_principalUnit (p := p) v₂ hpdvd hu1_lt
      have hu₁_val : v₂ u₁ = 1 := by
        have := val_eq_of_val_sub_lt v₂ (x := u₁) (y := 1) (by simpa [map_one] using hu₁_lt)
        simpa [map_one] using this
      let au₀ : A' := a * u₀
      have hpow_eq : (x / u₁) ^ n = (au₀ : K₂) := by
        rw [div_pow, hu₁_pow]
        change x ^ n / ((x ^ n / (a : K₂)) / (u₀ : K₂)) = (a : K₂) * (u₀ : K₂)
        field_simp [ha0, hu₀_ne, hx0]
      have halg : IsAlgebraic A' (x / u₁) := by
        refine ⟨X ^ n - C au₀, ?_, ?_⟩
        · have hlt : (C au₀ : A'[X]).degree < (X ^ n : A'[X]).degree := by
            rw [degree_X_pow]
            exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.pos_of_ne_zero hn)
          exact ((monic_X_pow n).sub_of_left hlt).ne_zero
        · simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
            Polynomial.eval₂_C, hpow_eq]
          exact sub_self _
      have hmem : x / u₁ ∈ A' := hC1 (x / u₁) halg
      refine ⟨⟨x / u₁, hmem⟩, ?_⟩
      change v₂ x = v₂ (x / u₁)
      rw [map_div₀, hu₁_val, div_one]

end

end PropC1AndBaseA

/-! ### Lemma 7.2 (`lem:purelyinsep`): Purely Inseparable Morphisms Induce Bijections on Perfect Points -/

section PurelyInseparable

variable {p : ℕ} [Fact p.Prime]

/-- **Lemma 7.2 (`lem:purelyinsep`)**: If `φ : A →ₐ[F] B` is a purely inseparable morphism of
`F`-algebras in characteristic `p` (i.e., `φ` is injective and every `b ∈ B` has some `p^e`-th
power in the image of `φ`), then precomposition with `φ` induces a bijection
`(B →ₐ[F] F') ≃ (A →ₐ[F] F')` for every perfect field `F'` over `F`. -/
theorem purelyInseparable_algHom_bijective
    {F : Type*} [Field F] [CharP F p]
    {A B : Type*} [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
    [CharP A p] [CharP B p]
    (φ : A →ₐ[F] B) (hφ_inj : Function.Injective φ)
    (hφ_insep : ∀ b : B, ∃ e : ℕ, b ^ p ^ e ∈ Set.range φ)
    {F' : Type*} [Field F'] [CharP F' p] [Algebra F F'] [PerfectField F'] :
    Function.Bijective (fun (ψ : B →ₐ[F] F') => ψ.comp φ) := by
  have : ExpChar F' p := .prime (Fact.out : p.Prime)
  have hfrob_bij : ∀ e : ℕ, Function.Bijective (fun x : F' => x ^ p ^ e) := by
    intro e
    induction e with
    | zero =>
      have hid : (fun x : F' => x ^ p ^ 0) = id := by ext x; simp
      rw [hid]
      exact Function.bijective_id
    | succ e ih =>
      have hstep : (fun x : F' => x ^ p ^ (e + 1)) =
          (fun x : F' => x ^ p) ∘ (fun x : F' => x ^ p ^ e) := by
        ext x; simp [pow_succ, pow_mul]
      rw [hstep]
      have h1 : Function.Bijective (fun x : F' => x ^ p) :=
        ⟨frobenius_inj F' p, surjective_frobenius F' p⟩
      exact h1.comp ih
  constructor
  · -- Injectivity: two homs `ψ₁, ψ₂ : B →ₐ[F] F'` agreeing on `A` agree on `b^{p^e}`, hence on `b`.
    intro ψ₁ ψ₂ hcomp
    dsimp only at hcomp
    ext b
    obtain ⟨e, a, ha⟩ := hφ_insep b
    have hpow : (ψ₁ b) ^ p ^ e = (ψ₂ b) ^ p ^ e := by
      calc (ψ₁ b) ^ p ^ e = ψ₁ (b ^ p ^ e) := (map_pow ψ₁ b _).symm
        _ = ψ₁ (φ a) := by rw [ha]
        _ = (ψ₁.comp φ) a := rfl
        _ = (ψ₂.comp φ) a := by rw [hcomp]
        _ = ψ₂ (φ a) := rfl
        _ = ψ₂ (b ^ p ^ e) := by rw [ha]
        _ = (ψ₂ b) ^ p ^ e := map_pow ψ₂ b _
    exact (hfrob_bij e).1 hpow
  · -- Surjectivity: given `α : A →ₐ[F] F'`, define `ψ(b)` as the unique `p^e`-th root of `α(a)`.
    intro α
    have hroot : ∀ b : B, ∃! y : F', ∃ e : ℕ, ∃ a : A, φ a = b ^ p ^ e ∧ y ^ p ^ e = α a := by
      intro b
      obtain ⟨e, a, ha⟩ := hφ_insep b
      obtain ⟨y, hy⟩ := (hfrob_bij e).2 (α a)
      dsimp only at hy
      refine ⟨y, ⟨e, a, ha, hy⟩, ?_⟩
      rintro y' ⟨e', a', ha', hy'⟩
      -- Raise to common power `p^(e + e')`.
      have hcommon : φ (a ^ p ^ e') = φ (a' ^ p ^ e) := by
        rw [map_pow, map_pow, ha, ha', ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, add_comm]
      have ha_eq : a ^ p ^ e' = a' ^ p ^ e := hφ_inj hcommon
      have hy_eq : y' ^ p ^ (e + e') = y ^ p ^ (e + e') := by
        calc y' ^ p ^ (e + e') = (y' ^ p ^ e') ^ p ^ e := by rw [← pow_mul, ← pow_add, add_comm]
          _ = (α a') ^ p ^ e := by rw [hy']
          _ = α (a' ^ p ^ e) := (map_pow α a' _).symm
          _ = α (a ^ p ^ e') := by rw [ha_eq]
          _ = (α a) ^ p ^ e' := map_pow α a _
          _ = (y ^ p ^ e) ^ p ^ e' := by rw [hy]
          _ = y ^ p ^ (e + e') := by rw [← pow_mul, ← pow_add]
      exact (hfrob_bij (e + e')).1 hy_eq
    choose ψ hψ_spec hψ_uniq using hroot
    have hψ_pow : ∀ (b : B) (e : ℕ) (a : A), φ a = b ^ p ^ e → (ψ b) ^ p ^ e = α a := by
      intro b e a ha
      obtain ⟨y, hy⟩ := (hfrob_bij e).2 (α a)
      dsimp only at hy
      have hy_eq : y = ψ b := hψ_uniq b y ⟨e, a, ha, hy⟩
      rw [← hy_eq, hy]
    have hψ_add : ∀ b₁ b₂ : B, ψ (b₁ + b₂) = ψ b₁ + ψ b₂ := by
      intro b₁ b₂
      obtain ⟨e₁, a₁, ha₁⟩ := hφ_insep b₁
      obtain ⟨e₂, a₂, ha₂⟩ := hφ_insep b₂
      let e := e₁ + e₂
      have h1 : φ (a₁ ^ p ^ e₂) = b₁ ^ p ^ e := by
        rw [map_pow, ha₁, ← pow_mul, ← pow_add]
      have h2 : φ (a₂ ^ p ^ e₁) = b₂ ^ p ^ e := by
        rw [map_pow, ha₂, ← pow_mul, ← pow_add, add_comm]
      have h12 : φ (a₁ ^ p ^ e₂ + a₂ ^ p ^ e₁) = (b₁ + b₂) ^ p ^ e := by
        rw [map_add, h1, h2, add_pow_char_pow]
      have hlhs : (ψ (b₁ + b₂)) ^ p ^ e = α (a₁ ^ p ^ e₂ + a₂ ^ p ^ e₁) :=
        hψ_pow (b₁ + b₂) e _ h12
      have hrhs : (ψ b₁ + ψ b₂) ^ p ^ e = α (a₁ ^ p ^ e₂ + a₂ ^ p ^ e₁) := by
        rw [add_pow_char_pow, hψ_pow b₁ e _ h1, hψ_pow b₂ e _ h2, map_add]
      exact (hfrob_bij e).1 (hlhs.trans hrhs.symm)
    have hψ_mul : ∀ b₁ b₂ : B, ψ (b₁ * b₂) = ψ b₁ * ψ b₂ := by
      intro b₁ b₂
      obtain ⟨e₁, a₁, ha₁⟩ := hφ_insep b₁
      obtain ⟨e₂, a₂, ha₂⟩ := hφ_insep b₂
      let e := e₁ + e₂
      have h1 : φ (a₁ ^ p ^ e₂) = b₁ ^ p ^ e := by
        rw [map_pow, ha₁, ← pow_mul, ← pow_add]
      have h2 : φ (a₂ ^ p ^ e₁) = b₂ ^ p ^ e := by
        rw [map_pow, ha₂, ← pow_mul, ← pow_add, add_comm]
      have h12 : φ (a₁ ^ p ^ e₂ * a₂ ^ p ^ e₁) = (b₁ * b₂) ^ p ^ e := by
        rw [map_mul, h1, h2, mul_pow]
      have hlhs : (ψ (b₁ * b₂)) ^ p ^ e = α (a₁ ^ p ^ e₂ * a₂ ^ p ^ e₁) :=
        hψ_pow (b₁ * b₂) e _ h12
      have hrhs : (ψ b₁ * ψ b₂) ^ p ^ e = α (a₁ ^ p ^ e₂ * a₂ ^ p ^ e₁) := by
        rw [mul_pow, hψ_pow b₁ e _ h1, hψ_pow b₂ e _ h2, map_mul]
      exact (hfrob_bij e).1 (hlhs.trans hrhs.symm)
    have hψ_comp : ∀ a : A, ψ (φ a) = α a := by
      intro a
      have := hψ_pow (φ a) 0 a (by simp)
      simpa using this
    let ψAlg : B →ₐ[F] F' :=
      { toFun := ψ
        map_one' := by rw [← map_one φ, hψ_comp, map_one]
        map_mul' := hψ_mul
        map_zero' := by rw [← map_zero φ, hψ_comp, map_zero]
        map_add' := hψ_add
        commutes' := fun r => by
          rw [← φ.commutes r, hψ_comp, α.commutes r] }
    exact ⟨ψAlg, by ext a; exact hψ_comp a⟩

end PurelyInseparable

end MVLean.Research.PerfectHullMonograph
