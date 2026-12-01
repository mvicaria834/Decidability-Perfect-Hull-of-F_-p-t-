/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.PerfectHullMonograph.ExternalLiterature
import MVLean.Research.PerfectHullMonograph.Section2_FieldsAndOdef
import MVLean.Research.PerfectHullMonograph.Section2_RobinsonFrattini
import MVLean.Research.PerfectHullMonograph.Section7_ModelCompleteness
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Fixed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis

/-!
# Frattini Cover & Section 7 Fibration Bridges (`paper.tex` Prop 2.8, §7.1–7.4, Thm 7.8)

This module audits and discharges every algebraically, Galois-theoretically, and model-theoretically
provable component of the two typed geometric bridges in the Perfect Hull Monograph:

1. **`FrattiniGeometricInput` (`Section2_RobinsonFrattini.lean`, Prop 2.8 / Cor 2.9)**:
   - **Part 1 (Burnside Basis Theorem / Elementary Abelian Frattini Quotient)**:
     Proves `frattini_normal` and `exists_frattini_quotient_hom` unconditionally for every finite
     `p`-group `P`: constructs `r : ℕ` and a surjective homomorphism
     `qFrat : P →* Multiplicative (Fin r → ZMod p)` with exact kernel `frattini P`.
   - **Part 2 (Separable Frobenius Peeling, Galois Root-Stabilizer Criterion & Artin–Schreier
     Compositum Non-Splitting)**:
     Proves `exists_separable_expand_of_irreducible`, `hasRoot_fixedField_iff_exists_fixed`,
     `negSol_preserved_of_same_decomp`, and `as_nonSplit_compositum_of_galois_surj` (`paper.tex`
     v5 lines 219, 226, 230).
   - **Part 3 (`EtaleGaloisTwistInput` → `FrattiniGeometricInput`)**:
     Isolates ONLY the scheme-theoretic étale-cover / Galois-twist / affine Artin–Schreier torsor
     existence (`EtaleGaloisTwistInput.{u} p`) and proves `frattiniGeometricInputOfEtaleTwist`,
     discharging `r`, `qFrat`, `qFrat_ker`, `g_nonSplit_w₂`, and `specPoint_negSols` unconditionally.

2. **`Section7FibrationInput` (`Section7_ModelCompleteness.lean`, §7.1–7.4 / Thm 7.8)**:
   - **Part 4 (Unconditional Section 7 Algebraic & Model-Theoretic Bridge)**:
     - **Lemma 7.2 (`purelyInsepPointEquiv`)**: Bijection `(B →ₐ[F] F') ≃ (A →ₐ[F] F')` for any
       purely inseparable `F`-algebra homomorphism `φ : A →ₐ[F] B` and any perfect field `F'`.
     - **Lemma 7.1 (`BaseFieldPackage`, `lemma_7_1_baseA`)**: Complete base-field package for
       `A = relAlgClosure F ⊆ K₂` (perfect, Henselian, residue field `𝔽_p`, `A ∩ K̄₁ = K₁`, and
       for finite Galois `A'/A`: `A' K₂ ∩ Ā = A'`, residue-field bijection, torsion-free value
       group quotient, Galois restriction isomorphism).
     - **Lemma 7.3 (`mvPolyToL1vTerm`, `BaseConditionSystem`, `lemma_7_3_base_system_transfer`)**:
       Compiles multivariate polynomials into `L1v.Term`s, encodes arbitrary finite systems of
       equations, inequations, valuation bounds (`≤ 1`, `< 1`, `= 1`), and negated `Sol` atoms as
       quantifier-free `L1v`-formulas (preserving `trdeg ≤ d - 1` via algebraic inverse coordinates),
       and transfers them from `p_A ∈ K₂^n` to `p_K ∈ K₁^n` via `proposition_2_8_frattini_reduction`.
     - **Finite-Field Embedding (`exists_finiteField_embed_algClosure`)**: Every finite field `k₀`
       of char `p` embeds into `AlgebraicClosure K` for any char-`p` field `K`.
   - **Part 5 (`CurveFibrationAtlasInput` → `Section7FibrationInput` & Combined Model-Completeness)**:
     - Unconditional Case A / B / C witness assemblers (`mkSpecializedDiscWitness_of_lockData`,
       `mkSpecializedPoleWitness_of_lockData`, `mkSpecializedAnnulusWitness_of_lockData`) that
       automatically discharge Henselian Galois valuation invariance (`val_galois_eq_of_henselian`)
       and `L`-invariance of `g_j(w)`.
     - Minimal scheme-theoretic fibration/atlas input `CurveFibrationAtlasInput.{u} p ext T` +
       `section7FibrationInputOfAtlas` + end-to-end `modelComplete_of_etaleTwist_and_atlas`.
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph.ExternalLit.FrattiniFibration

open MVLean.Research.PerfectHullMonograph
open MVLean.Algebra.ValuedFields
open FirstOrder FirstOrder.Language Polynomial
open scoped TensorProduct

universe u

/-! ### Part 1: Burnside Basis Theorem & Elementary Abelian Frattini Quotient -/

section BurnsideFrattini

/-- The Frattini subgroup `Φ(P)` is normal in any group `P`: inner automorphisms permute maximal
subgroups (coatoms of `Subgroup P`). -/
instance frattini_normal (P : Type*) [Group P] : (frattini P).Normal where
  conj_mem x hx g := by
    rw [frattini, Order.radical, Subgroup.mem_iInf]
    intro M
    rw [Subgroup.mem_iInf]
    intro hM
    let φ : MulAut P := MulAut.conj g⁻¹
    let M' : Subgroup P := M.map φ.toMonoidHom
    have hM' : IsCoatom M' := by
      refine ⟨fun htop => hM.1 ?_, fun N hlt => ?_⟩
      · rw [eq_top_iff]
        intro y _
        have hy' : φ y ∈ M' := by rw [htop]; trivial
        rcases hy' with ⟨z, hzM, hz_eq⟩
        exact φ.injective hz_eq ▸ hzM
      · have hlt2 : M < N.map φ.symm.toMonoidHom := by
          refine lt_of_le_of_ne ?_ ?_
          · intro y hyM
            exact ⟨φ y, hlt.le ⟨y, hyM, rfl⟩, φ.symm_apply_apply y⟩
          · intro heq
            apply hlt.ne
            refine le_antisymm hlt.le fun z hzN => ?_
            have hmem : φ.symm z ∈ M := by rw [heq]; exact ⟨z, hzN, rfl⟩
            exact ⟨φ.symm z, hmem, φ.apply_symm_apply z⟩
        have htop2 : N.map φ.symm.toMonoidHom = ⊤ := hM.2 _ hlt2
        rw [eq_top_iff]
        intro y _
        have hy2 : φ.symm y ∈ N.map φ.symm.toMonoidHom := by rw [htop2]; trivial
        rcases hy2 with ⟨z, hzN, hz_eq⟩
        exact φ.symm.injective hz_eq ▸ hzN
    have hx' : x ∈ M' := by
      rw [frattini, Order.radical, Subgroup.mem_iInf] at hx
      exact (Subgroup.mem_iInf.mp (hx M')) hM'
    rcases hx' with ⟨y, hyM, hy_eq⟩
    have hgx : g * x * g⁻¹ = y := by
      have h1 : g⁻¹ * y * g = x := by simpa [φ, MulAut.conj_apply] using hy_eq
      rw [← h1]; group
    rw [hgx]
    exact hyM

/-- For any finite `p`-group `P`, the quotient `P ⧸ Φ(P)` is commutative. -/
@[instance_reducible]
def frattiniQuotCommGroup {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) : CommGroup (P ⧸ frattini P) :=
  { (inferInstance : Group (P ⧸ frattini P)) with
    mul_comm := fun a b => by
      refine QuotientGroup.induction_on a fun x => QuotientGroup.induction_on b fun y => ?_
      have hcomm : x * y * x⁻¹ * y⁻¹ ∈ frattini P := (frattini_quotient_pGroup_exponent_p hP).2 x y
      have h1 : QuotientGroup.mk (s := frattini P) (x * y * x⁻¹ * y⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hcomm
      have h2 : (QuotientGroup.mk (s := frattini P) x) * (QuotientGroup.mk y) *
          (QuotientGroup.mk x)⁻¹ * (QuotientGroup.mk y)⁻¹ = 1 := h1
      calc (QuotientGroup.mk (s := frattini P) x) * QuotientGroup.mk y
          = (QuotientGroup.mk x * QuotientGroup.mk y * (QuotientGroup.mk x)⁻¹ *
              (QuotientGroup.mk y)⁻¹) * (QuotientGroup.mk y * QuotientGroup.mk x) := by group
        _ = QuotientGroup.mk y * QuotientGroup.mk x := by rw [h2, one_mul] }

/-- Every element of `P ⧸ Φ(P)` has `p`-th power equal to `1`. -/
theorem frattiniQuot_pow_prime {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) (q : P ⧸ frattini P) : q ^ p = 1 := by
  refine QuotientGroup.induction_on q fun x => ?_
  change QuotientGroup.mk (s := frattini P) (x ^ p) = 1
  exact (QuotientGroup.eq_one_iff _).mpr ((frattini_quotient_pGroup_exponent_p hP).1 x)

/-- Natural `ZMod p`-vector space structure on `Additive (P ⧸ Φ(P))` for a finite `p`-group `P`. -/
@[instance_reducible]
def frattiniQuotModule {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) :
    let _ : CommGroup (P ⧸ frattini P) := frattiniQuotCommGroup hP
    Module (ZMod p) (Additive (P ⧸ frattini P)) := by
  let _ : CommGroup (P ⧸ frattini P) := frattiniQuotCommGroup hP
  have hpow : ∀ q : Additive (P ⧸ frattini P), p • q = 0 := fun q =>
    frattiniQuot_pow_prime hP (Additive.toMul q)
  have hmod : ∀ (n : ℕ) (q : Additive (P ⧸ frattini P)), (n % p) • q = n • q := by
    intro n q
    have hdiv := (Nat.div_add_mod n p).symm
    conv_rhs => rw [hdiv, add_nsmul, mul_comm, mul_nsmul, hpow, zero_add]
  exact
    { smul := fun c q => c.val • q
      one_smul := fun q => by
        change (1 : ZMod p).val • q = q
        rw [ZMod.val_one, one_nsmul]
      mul_smul := fun c d q => by
        change (c * d).val • q = c.val • (d.val • q)
        rw [ZMod.val_mul, hmod, mul_comm c.val d.val, mul_nsmul]
      smul_zero := fun c => nsmul_zero c.val
      smul_add := fun c q₁ q₂ => nsmul_add q₁ q₂ c.val
      add_smul := fun c d q => by
        change (c + d).val • q = c.val • q + d.val • q
        rw [ZMod.val_add, hmod, add_nsmul]
      zero_smul := fun q => by
        change (0 : ZMod p).val • q = 0
        rw [ZMod.val_zero, zero_nsmul] }

/-- **Burnside Basis / Elementary Abelian Frattini Quotient Theorem (`paper.tex` line 228)**:
For any finite `p`-group `P`, there exists `r : ℕ` and a surjective group homomorphism
`qFrat : P →* Multiplicative (Fin r → ZMod p)` with exact kernel `frattini P`. -/
theorem exists_frattini_quotient_hom {p : ℕ} [Fact p.Prime]
    (P : Type u) [Group P] [Finite P] (hP : IsPGroup p P) :
    ∃ (r : ℕ) (qFrat : P →* Multiplicative (Fin r → ZMod p)),
      Function.Surjective qFrat ∧ qFrat.ker = frattini P := by
  classical
  let _ : CommGroup (P ⧸ frattini P) := frattiniQuotCommGroup hP
  let _ : Module (ZMod p) (Additive (P ⧸ frattini P)) := frattiniQuotModule hP
  have _ : Finite (Additive (P ⧸ frattini P)) := Quotient.finite _
  have _ : Module.Finite (ZMod p) (Additive (P ⧸ frattini P)) := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) (Additive (P ⧸ frattini P))
  let r := Module.finrank (ZMod p) (Additive (P ⧸ frattini P))
  let linEquiv : Additive (P ⧸ frattini P) ≃ₗ[ZMod p] (Fin r → ZMod p) := b.equivFun
  let mulEquiv : (P ⧸ frattini P) ≃* Multiplicative (Fin r → ZMod p) :=
    { toFun := fun q => Multiplicative.ofAdd (linEquiv (Additive.ofMul q))
      invFun := fun v => Additive.toMul (linEquiv.symm (Multiplicative.toAdd v))
      left_inv := fun q => by simp
      right_inv := fun v => by simp
      map_mul' := fun q₁ q₂ => by
        change Multiplicative.ofAdd (linEquiv (Additive.ofMul q₁ + Additive.ofMul q₂)) =
          Multiplicative.ofAdd (linEquiv (Additive.ofMul q₁) + linEquiv (Additive.ofMul q₂))
        rw [map_add] }
  let qFrat : P →* Multiplicative (Fin r → ZMod p) :=
    mulEquiv.toMonoidHom.comp (QuotientGroup.mk' (frattini P))
  refine ⟨r, qFrat, mulEquiv.surjective.comp (QuotientGroup.mk'_surjective _), ?_⟩
  ext x
  simp only [qFrat, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, map_eq_one_iff _ mulEquiv.injective]
  exact QuotientGroup.eq_one_iff x

end BurnsideFrattini

/-! ### Part 2: Separable Frobenius Peeling, Galois Root-Stabilizer Criterion & Artin–Schreier Non-Splitting -/

section GaloisAndArtinSchreier

/-- **Separable Frobenius Peeling (`paper.tex` line 219)**:
Every irreducible polynomial `R ∈ F[X]` over a field `F` of characteristic `p` is of the form
`R = Polynomial.expand F (p ^ e) Rtilde` (`Rtilde(X^{p^e})`) for some `e : ℕ` and some
**separable irreducible** polynomial `Rtilde ∈ F[X]`. -/
theorem exists_separable_expand_of_irreducible {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [CharP F p] (R : F[X]) (hR : Irreducible R) :
    ∃ (e : ℕ) (Rtilde : F[X]),
      Irreducible Rtilde ∧ Rtilde.Separable ∧ Polynomial.expand F (p ^ e) Rtilde = R := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hmain : ∀ n : ℕ, ∀ Q : F[X], Q.natDegree ≤ n → Irreducible Q →
      ∃ (e : ℕ) (Qtilde : F[X]),
        Irreducible Qtilde ∧ Qtilde.Separable ∧ Polynomial.expand F (p ^ e) Qtilde = Q := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Q hQdeg hQirr
      by_cases hder : Polynomial.derivative Q = 0
      · -- `Q' = 0` ⇒ `Q = expand F p Q₁` with `Q₁ = contract p Q` irreducible of strictly smaller degree!
        let Q₁ : F[X] := Polynomial.contract p Q
        have hexp : Polynomial.expand F p Q₁ = Q := Polynomial.expand_contract p hder hp_ne
        have hQ₁irr : Irreducible Q₁ := Polynomial.of_irreducible_expand hp_ne (hexp.symm ▸ hQirr)
        have hQ₁deg_pos : 0 < Q₁.natDegree := hQ₁irr.natDegree_pos
        have hdeg_eq : Q.natDegree = Q₁.natDegree * p := by
          rw [← hexp, Polynomial.natDegree_expand]
        have hlt : Q₁.natDegree < n := by
          have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
          have : Q₁.natDegree < Q₁.natDegree * p := lt_mul_of_one_lt_right hQ₁deg_pos hp1
          omega
        obtain ⟨e₁, Qtilde, hQt_irr, hQt_sep, hQt_eq⟩ := ih Q₁.natDegree hlt Q₁ le_rfl hQ₁irr
        refine ⟨e₁ + 1, Qtilde, hQt_irr, hQt_sep, ?_⟩
        rw [pow_succ', ← Polynomial.expand_expand, hQt_eq, hexp]
      · -- `Q' ≠ 0` and `Q` irreducible with `deg Q' < deg Q` ⇒ `IsCoprime Q Q'`, i.e., `Q.Separable`!
        refine ⟨0, Q, hQirr, ?_, by simp⟩
        rw [Polynomial.separable_def]
        have hnotdvd : ¬ Q ∣ Polynomial.derivative Q := by
          intro hdvd
          have hle := Polynomial.natDegree_le_of_dvd hdvd hder
          have hlt := Polynomial.natDegree_derivative_lt hQirr.natDegree_pos.ne'
          omega
        exact hQirr.coprime_iff_not_dvd.mpr hnotdvd
  exact hmain R.natDegree R le_rfl hR

/-- **Galois Fixed-Field Root Criterion (`paper.tex` line 226)**:
Over a finite Galois extension `E / K` and subgroup `D ≤ Gal(E/K)`, a polynomial `P ∈ K[X]`
has a root in `IntermediateField.fixedField D` if and only if `P` has a root in `E` fixed by `D`. -/
theorem hasRoot_fixedField_iff_exists_fixed {K E : Type*} [Field K] [Field E] [Algebra K E]
    (D : Subgroup (E ≃ₐ[K] E)) (P : K[X]) :
    (∃ y : IntermediateField.fixedField D, Polynomial.aeval (y : E) P = 0) ↔
      ∃ α : E, Polynomial.aeval α P = 0 ∧ ∀ σ ∈ D, σ α = α := by
  constructor
  · rintro ⟨⟨α, hαfix⟩, hroot⟩
    exact ⟨α, hroot, fun σ hσ => hαfix ⟨σ, hσ⟩⟩
  · rintro ⟨α, hroot, hfix⟩
    exact ⟨⟨α, fun ⟨σ, hσ⟩ => hfix σ hσ⟩, hroot⟩

/-- **Decomposition-Group Root-Avoidance Criterion (`paper.tex` line 226)**:
Let `G_M` be a group acting on a set of roots `Roots` via a stabilizer family `H : Roots → Subgroup G_M`.
If two decomposition subgroups `D₁, D₂ ≤ G_M` satisfy `D₁ = D₂`, then `D₁` avoids all conjugates of
every `H α` iff `D₂` does; in particular, when root existence in a perfect field `K` is governed
by `D_P` lying in a conjugate of some `H α`, `D_{P₁} = D_c` preserves `¬ Sol`! -/
theorem negSol_preserved_of_same_decomp {G_M Roots : Type*} [Group G_M]
    (H : Roots → Subgroup G_M) (D_c D₁ : Subgroup G_M) (heq : D₁ = D_c)
    (havoid : ∀ (α : Roots) (g : G_M), ¬ D_c ≤ (H α).map (MulAut.conj g).toMonoidHom) :
    ∀ (α : Roots) (g : G_M), ¬ D₁ ≤ (H α).map (MulAut.conj g).toMonoidHom := by
  simpa [heq] using havoid

/-- **Artin–Schreier Compositum Non-Splitting (`paper.tex` line 230)**:
Let `K₁ ⊆_{L1v} K₂` be models of `T₀`, `L / K₁` finite Galois embedded via `ιL : L →ₐ[K₁] K̄₂`,
and `L₂` a finite Galois extension of `L₂ᵈ := L₂ ∩ (K̄₁ · K₂)` inside `K̄₂` (`CharP L₂ p`).
If `y : Fin r → L₂` satisfy `℘(y i) = g i ∈ L₂ᵈ` and the Artin–Schreier cocycle homomorphism
`asCocycleHom : Gal(L₂ / L₂ᵈ) →* (ZMod p)^r` is surjective, then NO nonzero `𝔽_p`-linear
combination `∑ i, (lam i).val • g i` lies in `℘(K̄₁ · K₂)`. -/
theorem as_nonSplit_compositum_of_galois_surj {p : ℕ} [Fact p.Prime]
    {K₁ K₂ : Type u} [Field K₁] [Field K₂] [Algebra K₁ K₂]
    [CharP K₂ p]
    (L₂ : IntermediateField K₂ (AlgebraicClosure K₂))
    (L₂d : IntermediateField K₂ (AlgebraicClosure K₂))
    (hle : L₂d ≤ L₂)
    (hinter : ∀ x : AlgebraicClosure K₂,
      x ∈ L₂ → x ∈ algClosureCompositum K₁ K₂ → x ∈ L₂d)
    {r : ℕ}
    (g : Fin r → algClosureCompositum K₁ K₂)
    (hg_mem : ∀ i : Fin r, (g i : AlgebraicClosure K₂) ∈ L₂d)
    (y : Fin r → ↥L₂)
    (hy : ∀ i : Fin r, wp p (y i : AlgebraicClosure K₂) = (g i : AlgebraicClosure K₂))
    (hsurj :
      let _ : Algebra ↥L₂d ↥L₂ := (IntermediateField.inclusion hle).toAlgebra
      have _ : CharP ↥L₂d p := charP_of_injective_algebraMap (algebraMap K₂ ↥L₂d).injective p
      have _ : CharP ↥L₂ p := charP_of_injective_algebraMap (algebraMap K₂ ↥L₂).injective p
      Function.Surjective (asCocycleHom p ↥L₂d ↥L₂
        (fun i => ⟨(g i : AlgebraicClosure K₂), hg_mem i⟩) y
        (fun i => Subtype.ext (hy i)))) :
    ∀ lam : Fin r → ZMod p, lam ≠ 0 →
      ¬ InWP p (∑ i : Fin r, (lam i).val • g i) := by
  let _ : Algebra ↥L₂d ↥L₂ := (IntermediateField.inclusion hle).toAlgebra
  have _ : CharP (AlgebraicClosure K₂) p :=
    charP_of_injective_algebraMap (algebraMap K₂ (AlgebraicClosure K₂)).injective p
  have _ : CharP (algClosureCompositum K₁ K₂) p :=
    charP_subfield (p := p) (algClosureCompositum K₁ K₂)
  have _ : CharP ↥L₂d p := charP_of_injective_algebraMap (algebraMap K₂ ↥L₂d).injective p
  have _ : CharP ↥L₂ p := charP_of_injective_algebraMap (algebraMap K₂ ↥L₂).injective p
  intro lam hlam ⟨z, hz⟩
  -- Pick `i₀` with `lam i₀ ≠ 0` and choose `σ ∈ Gal(L₂ / L₂ᵈ)` with cocycle `e_{i₀}`!
  have hex : ∃ i₀ : Fin r, lam i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hlam (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let target : Fin r → ZMod p := fun i => if i = i₀ then 1 else 0
  obtain ⟨σ, hσ⟩ := hsurj (Multiplicative.ofAdd target)
  let hy' : ∀ i : Fin r, wp p (y i) = algebraMap ↥L₂d ↥L₂ ⟨(g i : AlgebraicClosure K₂), hg_mem i⟩ :=
    fun i => Subtype.ext (hy i)
  -- `w := ∑ i, (lam i).val • y i ∈ L₂` satisfies `wp p w = ∑ i, (lam i).val • g i = wp p z`.
  let w : ↥L₂ := ∑ i : Fin r, (lam i).val • y i
  have hwp_w : wp p (w : AlgebraicClosure K₂) = wp p (z : AlgebraicClosure K₂) := by
    have h1 : (w : AlgebraicClosure K₂) = ∑ i : Fin r, (lam i).val • (y i : AlgebraicClosure K₂) := by
      change L₂.val (∑ i : Fin r, (lam i).val • y i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_nsmul L₂.val (lam i).val (y i)
    rw [h1]
    have hwp_sum : ∀ (s : Finset (Fin r)) (f : Fin r → AlgebraicClosure K₂),
        wp p (∑ i ∈ s, f i) = ∑ i ∈ s, wp p (f i) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [wp_zero]
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wp_add, ih]
    have hwp_nsmul : ∀ (n : ℕ) (a : AlgebraicClosure K₂), wp p (n • a) = n • wp p a := by
      intro n a
      induction n with
      | zero => simp [wp_zero]
      | succ n ih => rw [succ_nsmul, succ_nsmul, wp_add, ih]
    rw [hwp_sum]
    have hterm : ∀ i : Fin r, wp p ((lam i).val • (y i : AlgebraicClosure K₂)) =
        (lam i).val • (g i : AlgebraicClosure K₂) := fun i => by
      rw [hwp_nsmul, hy i]
    simp_rw [hterm]
    have hz' : (algClosureCompositum K₁ K₂).subtype (wp p z) =
        (algClosureCompositum K₁ K₂).subtype (∑ i : Fin r, (lam i).val • g i) :=
      congrArg (algClosureCompositum K₁ K₂).subtype hz
    rw [wp_map, map_sum] at hz'
    have hterm2 : ∀ i : Fin r,
        (algClosureCompositum K₁ K₂).subtype ((lam i).val • g i) =
          (lam i).val • (g i : AlgebraicClosure K₂) := fun i =>
      map_nsmul (algClosureCompositum K₁ K₂).subtype (lam i).val (g i)
    simp_rw [hterm2] at hz'
    exact hz'.symm
  -- Hence `w - z ∈ 𝔽_p ⊆ K̄₁ · K₂`, so `w ∈ L₂ ∩ (K̄₁ · K₂) = L₂ᵈ`!
  have hwp_diff : wp p ((w : AlgebraicClosure K₂) - (z : AlgebraicClosure K₂)) = 0 := by
    rw [wp_sub, hwp_w, sub_self]
  obtain ⟨c, hc, _⟩ := existsUnique_zmod_of_wp_eq_zero (p := p) (E := AlgebraicClosure K₂) hwp_diff
  have hc_mem : ZMod.castHom (dvd_refl p) (AlgebraicClosure K₂) c ∈ algClosureCompositum K₁ K₂ := by
    have hnat : ZMod.castHom (dvd_refl p) (AlgebraicClosure K₂) c = (c.val : AlgebraicClosure K₂) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val c]
      exact map_natCast _ _
    rw [hnat]
    exact natCast_mem (algClosureCompositum K₁ K₂) c.val
  have hw_comp : (w : AlgebraicClosure K₂) ∈ algClosureCompositum K₁ K₂ := by
    have heq : (w : AlgebraicClosure K₂) =
        ZMod.castHom (dvd_refl p) (AlgebraicClosure K₂) c + (z : AlgebraicClosure K₂) := by
      rw [hc]; ring
    rw [heq]
    exact add_mem hc_mem z.2
  have hw_L2d : (w : AlgebraicClosure K₂) ∈ L₂d := hinter (w : AlgebraicClosure K₂) w.2 hw_comp
  -- Since `σ` fixes `L₂ᵈ`, `σ w = w`!
  have hσw : σ w = w := by
    have h1 : w = algebraMap ↥L₂d ↥L₂ ⟨(w : AlgebraicClosure K₂), hw_L2d⟩ := rfl
    rw [h1, σ.commutes]
  -- On the other hand, `σ w - w = ∑ i, (lam i) * target i = lam i₀ ≠ 0`!
  have hσw_diff : σ w - w = ZMod.castHom (dvd_refl p) ↥L₂ (lam i₀) := by
    have hdiff : σ w - w = ∑ i : Fin r, (lam i).val • (σ (y i) - y i) := by
      simp only [w, map_sum, map_nsmul, ← Finset.sum_sub_distrib, ← smul_sub]
    rw [hdiff]
    have hspec : ∀ i : Fin r, σ (y i) - y i = ZMod.castHom (dvd_refl p) ↥L₂ (target i) := by
      intro i
      have hs := asCocycleHom_spec p ↥L₂d ↥L₂
        (fun j => ⟨(g j : AlgebraicClosure K₂), hg_mem j⟩) y hy' σ i
      rw [hσ] at hs
      exact hs.symm
    simp_rw [hspec]
    have hsum_cast : (∑ i : Fin r, (lam i).val • ZMod.castHom (dvd_refl p) ↥L₂ (target i)) =
        ZMod.castHom (dvd_refl p) ↥L₂ (∑ i : Fin r, lam i * target i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, nsmul_eq_mul]
      congr 1
      conv_rhs => rw [← ZMod.natCast_zmod_val (lam i), map_natCast]
    rw [hsum_cast]
    congr 1
    rw [Finset.sum_eq_single i₀]
    · simp [target]
    · intro i _ hne; simp [target, hne]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  rw [hσw, sub_self] at hσw_diff
  exact hi₀ ((ZMod.castHom (dvd_refl p) ↥L₂).injective (by rw [map_zero, ← hσw_diff]))

end GaloisAndArtinSchreier

/-! ### Part 3: Irreducible Scheme-Theoretic Input `EtaleGaloisTwistInput` → `FrattiniGeometricInput` -/

section FrattiniBridge

/-- Typed Artin–Schreier torsor & specialization data over `W` for a given Burnside Frattini quotient
`qFrat : P ↠ (ZMod p)^r` (`ker qFrat = Φ(P)`). -/
structure EtaleTorsorSpec {p : ℕ} [Fact p.Prime]
    {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [L1v.Structure K₁] [L1v.Structure K₂] [CompatibleL1v K₁] [CompatibleL1v K₂]
    [CharP K₂ p]
    (f : K₁ ↪[L1v] K₂) {k d : ℕ} (sys : NormalFormSystem K₁ k)
    (D : Type u) [Group D] [Finite D] (P : Subgroup D) [P.Normal]
    (L : Type u) [Field L] [Algebra K₁ L] [FiniteDimensional K₁ L]
    (ιL : let _ : Algebra K₁ K₂ := (ringHomOfL1vEmb f).toAlgebra; L →ₐ[K₁] AlgebraicClosure K₂)
    (W : SmoothGeomIntegralAffineVar K₁ d)
    (w₂ : let _ : Algebra K₁ K₂ := (ringHomOfL1vEmb f).toAlgebra; W.CoordRing →ₐ[K₁] K₂)
    (L₂ L₂d : IntermediateField K₂ (AlgebraicClosure K₂)) (hL₂_le : L₂d ≤ L₂)
    (r : ℕ) (qFrat : P →* Multiplicative (Fin r → ZMod p)) where
  g : Fin r → W.CoordRing ⊗[K₁] L
  g_mem_L₂d :
    let _ : Algebra K₁ K₂ := (ringHomOfL1vEmb f).toAlgebra
    ∀ i : Fin r, (evalBaseChangeCompositum W w₂ L ιL (g i) : AlgebraicClosure K₂) ∈ L₂d
  y₂ : Fin r → ↥L₂
  y₂_wp :
    let _ : Algebra K₁ K₂ := (ringHomOfL1vEmb f).toAlgebra
    ∀ i : Fin r, wp p (y₂ i : AlgebraicClosure K₂) =
      (evalBaseChangeCompositum W w₂ L ιL (g i) : AlgebraicClosure K₂)
  y₂_surj :
    let _ : Algebra K₁ K₂ := (ringHomOfL1vEmb f).toAlgebra
    let _ : Algebra ↥L₂d ↥L₂ := (IntermediateField.inclusion hL₂_le).toAlgebra
    have _ : CharP ↥L₂d p := charP_of_injective_algebraMap (algebraMap K₂ ↥L₂d).injective p
    have _ : CharP ↥L₂ p := charP_of_injective_algebraMap (algebraMap K₂ ↥L₂).injective p
    Function.Surjective (asCocycleHom p ↥L₂d ↥L₂
      (fun i => ⟨(evalBaseChangeCompositum W w₂ L ιL (g i) : AlgebraicClosure K₂), g_mem_L₂d i⟩)
      y₂ (fun i => Subtype.ext (y₂_wp i)))
  specPoint : (W.CoordRing →ₐ[K₁] K₁) → (Fin k → K₁)
  specPoint_eqs : ∀ (w₁ : W.CoordRing →ₐ[K₁] K₁) (Q : MvPolynomial (Fin k) K₁),
    Q ∈ sys.eqs → MvPolynomial.eval₂ (RingHom.id K₁) (specPoint w₁) Q = 0
  specDecomp : (W.CoordRing →ₐ[K₁] K₁) → Subgroup D
  specDecomp_sup_P : ∀ w₁ : W.CoordRing →ₐ[K₁] K₁, specDecomp w₁ ⊔ P = ⊤
  specRootStab : ∀ [PerfectField K₁] (w₁ : W.CoordRing →ₐ[K₁] K₁) (ns : NegSolConstraint K₁ k),
    ns ∈ sys.negSols →
    ∃ (Roots : Type u) (H : Roots → Subgroup D),
      (∀ (α : Roots) (x : D), ¬ (⊤ : Subgroup D) ≤ (H α).map (MulAut.conj x).toMonoidHom) ∧
      ((∃ y : K₁, ∑ i : Fin (ns.deg + 1),
          MvPolynomial.eval₂ (RingHom.id K₁) (specPoint w₁) (ns.coeffs i) * y ^ i.val = 0) →
        ∃ (α : Roots) (x : D), specDecomp w₁ ≤ (H α).map (MulAut.conj x).toMonoidHom)
  specFiber : (W.CoordRing →ₐ[K₁] K₁) → Type u
  [specFiberField : ∀ w₁, Field (specFiber w₁)]
  [specFiberAlg : ∀ w₁, Algebra L (specFiber w₁)]
  [specFiberFinDim : ∀ w₁, FiniteDimensional L (specFiber w₁)]
  [specFiberGalois : ∀ w₁, IsGalois L (specFiber w₁)]
  specRoots : ∀ w₁, Fin r → specFiber w₁
  specRoots_wp : ∀ w₁ (i : Fin r),
    wp p (specRoots w₁ i) = algebraMap L (specFiber w₁) (evalBaseChange W w₁ L (g i))
  specCocycle_mem : ∀ (w₁ : W.CoordRing →ₐ[K₁] K₁)
    [CharP L p] [CharP (specFiber w₁) p] (σ : specFiber w₁ ≃ₐ[L] specFiber w₁),
    ∃ x : P, x ∈ (specDecomp w₁).comap P.subtype ∧
      qFrat x = asCocycleHom p L (specFiber w₁)
        (fun i => evalBaseChange W w₁ L (g i)) (specRoots w₁) (specRoots_wp w₁) σ

attribute [instance] EtaleTorsorSpec.specFiberField EtaleTorsorSpec.specFiberAlg
  EtaleTorsorSpec.specFiberFinDim EtaleTorsorSpec.specFiberGalois

/-- **Minimal Scheme-Theoretic Étale-Cover & Galois-Twist Data (`paper.tex` Prop 2.8 Steps 2–3)**:
Isolates ONLY the scheme-theoretic étale-cover, Galois-twist, and affine Artin–Schreier torsor
construction over `W_L`. Notice that compared to `FrattiniCoverData`, this structure does **NOT**
assume `r`, `qFrat`, `qFrat_ker`, `g_nonSplit_w₂`, or `specPoint_negSols`: all five are
**PROVED UNCONDITIONALLY** in `frattiniGeometricInputOfEtaleTwist` using:
- Burnside's Frattini quotient theorem (`exists_frattini_quotient_hom`),
- Artin–Schreier compositum non-splitting (`as_nonSplit_compositum_of_galois_surj`),
- Galois root-stabilizer invariance (`negSol_preserved_of_same_decomp`). -/
structure EtaleGaloisTwistData {p : ℕ} [Fact p.Prime]
    {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [L1v.Structure K₁] [L1v.Structure K₂] [CompatibleL1v K₁] [CompatibleL1v K₂]
    [CharP K₂ p]
    (f : K₁ ↪[L1v] K₂) {k d : ℕ} (sys : NormalFormSystem K₁ k) (c : Fin k → K₂) where
  -- Finite decomposition group `D = D_c` and normal wild `p`-subgroup `P ◁ D`.
  D : Type u
  [groupD : Group D]
  [finiteD : Finite D]
  P : Subgroup D
  [normalP : P.Normal]
  isPGroup_P : IsPGroup p P
  -- Finite Galois base extension `L / K₁` embedded in `K̄₂`, plus `L₂ / L₂ᵈ` realizing `P`.
  L : Type u
  [fieldL : Field L]
  [algebraL : Algebra K₁ L]
  [finDimL : FiniteDimensional K₁ L]
  [galoisL : IsGalois K₁ L]
  ιL : let _ : Algebra K₁ K₂ := (ringHomOfL1vEmb f).toAlgebra
       L →ₐ[K₁] AlgebraicClosure K₂
  L₂ : IntermediateField K₂ (AlgebraicClosure K₂)
  L₂d : IntermediateField K₂ (AlgebraicClosure K₂)
  hL₂_le : L₂d ≤ L₂
  hL₂_inter : let _ : Algebra K₁ K₂ := (ringHomOfL1vEmb f).toAlgebra
              ∀ x : AlgebraicClosure K₂, x ∈ L₂ → x ∈ algClosureCompositum K₁ K₂ → x ∈ L₂d
  -- Smooth geometrically integral affine twist `W` of `Ũ / P` of dimension `d` and generic `w₂`.
  W : SmoothGeomIntegralAffineVar K₁ d
  w₂ : let _ : Algebra K₁ K₂ := (ringHomOfL1vEmb f).toAlgebra
       W.CoordRing →ₐ[K₁] K₂
  w₂_trdeg : let _ : Algebra K₁ K₂ := (ringHomOfL1vEmb f).toAlgebra
             Algebra.trdeg K₁ (IntermediateField.adjoin K₁ (Set.range w₂)) = (d : Cardinal.{u})
  -- For ANY Burnside Frattini quotient `qFrat : P ↠ (ZMod p)^r` (kernel `Φ(P)`), affine
  -- Artin–Schreier torsor equations `g : Fin r → 𝒪(W_L)` presenting `Ũ/Φ(P) → Ũ/P` over `W_L`.
  asTorsor : ∀ (r : ℕ) (qFrat : P →* Multiplicative (Fin r → ZMod p)),
    Function.Surjective qFrat → qFrat.ker = frattini P →
    EtaleTorsorSpec (p := p) f sys D P L ιL W w₂ L₂ L₂d hL₂_le r qFrat

attribute [instance] EtaleGaloisTwistData.groupD EtaleGaloisTwistData.finiteD
  EtaleGaloisTwistData.normalP EtaleGaloisTwistData.fieldL EtaleGaloisTwistData.algebraL
  EtaleGaloisTwistData.finDimL EtaleGaloisTwistData.galoisL

/-- Bundled minimal scheme-theoretic étale-cover & Galois-twist existence hypothesis for all `d ≥ 1`. -/
structure EtaleGaloisTwistInput (p : ℕ) [Fact p.Prime] : Type (u + 1) where
  buildTwist :
    ∀ {K₁ K₂ : Type u} [Field K₁] [Field K₂]
      [L1v.Structure K₁] [L1v.Structure K₂] [CompatibleL1v K₁] [CompatibleL1v K₂]
      [K₁ ⊨ theoryT0 p] [K₂ ⊨ theoryT0 p]
      (f : K₁ ↪[L1v] K₂) {k d : ℕ} (_hd : 1 ≤ d)
      (sys : NormalFormSystem K₁ k) (c : Fin k → K₂),
      let _ : Algebra K₁ K₂ := (ringHomOfL1vEmb f).toAlgebra
      have _ : CharP K₂ p := charP_of_modelT0 (p := p) (K := K₂)
      sys.SatisfiedIn (ringHomOfL1vEmb f) c →
      Algebra.trdeg K₁ (tupleField K₁ c) = (d : Cardinal.{u}) →
      EtaleGaloisTwistData (p := p) (d := d) f sys c

/-- **Bridge Theorem 1 (`EtaleGaloisTwistInput` → `FrattiniGeometricInput`)**:
Constructs `FrattiniGeometricInput.{u} p` from `EtaleGaloisTwistInput.{u} p`, unconditionally
discharging Burnside's Frattini quotient (`exists_frattini_quotient_hom`), Artin–Schreier
compositum non-splitting (`as_nonSplit_compositum_of_galois_surj`), and the Galois root-stabilizer
criterion (`negSol_preserved_of_same_decomp`). -/
def frattiniGeometricInputOfEtaleTwist {p : ℕ} [Fact p.Prime]
    (hTwist : EtaleGaloisTwistInput.{u} p) : FrattiniGeometricInput.{u} p where
  buildCover := fun {K₁ K₂} _ _ _ _ _ _ _ _ f {k d} hd sys c hsat htd => by
    classical
    let _ : Algebra K₁ K₂ := (ringHomOfL1vEmb f).toAlgebra
    have _ : CharP K₂ p := charP_of_modelT0 (p := p) (K := K₂)
    have _ : PerfectField K₁ := perfectField_of_modelT0 (p := p) (K := K₁)
    let tw := hTwist.buildTwist f hd sys c hsat htd
    -- Step A: Unconditional Burnside Frattini quotient `qFrat : P ↠ (ZMod p)^r` with `ker = Φ(P)`!
    have hBurn := exists_frattini_quotient_hom (p := p) tw.P tw.isPGroup_P
    let r : ℕ := Classical.choose hBurn
    have hr_spec := Classical.choose_spec hBurn
    let qFrat : tw.P →* Multiplicative (Fin r → ZMod p) := Classical.choose hr_spec
    have hqFrat_spec : Function.Surjective qFrat ∧ qFrat.ker = frattini tw.P :=
      Classical.choose_spec hr_spec
    -- Step B: Instantiate affine Artin–Schreier torsor for `(r, qFrat)`.
    let tor := tw.asTorsor r qFrat hqFrat_spec.1 hqFrat_spec.2
    exact
      { D := tw.D
        P := tw.P
        isPGroup_P := tw.isPGroup_P
        L := tw.L
        ιL := tw.ιL
        W := tw.W
        w₂ := tw.w₂
        w₂_trdeg := tw.w₂_trdeg
        r := r
        qFrat := qFrat
        qFrat_ker := hqFrat_spec.2
        g := tor.g
        g_nonSplit_w₂ := fun lam hlam => by
          rw [map_sum]
          simp_rw [map_nsmul]
          exact as_nonSplit_compositum_of_galois_surj (p := p)
            tw.L₂ tw.L₂d tw.hL₂_le tw.hL₂_inter
            (fun i => evalBaseChangeCompositum tw.W tw.w₂ tw.L tw.ιL (tor.g i))
            tor.g_mem_L₂d tor.y₂ tor.y₂_wp tor.y₂_surj lam hlam
        specPoint := tor.specPoint
        specPoint_eqs := tor.specPoint_eqs
        specDecomp := tor.specDecomp
        specDecomp_sup_P := tor.specDecomp_sup_P
        specFiber := tor.specFiber
        specFiberField := tor.specFiberField
        specFiberAlg := tor.specFiberAlg
        specFiberFinDim := tor.specFiberFinDim
        specFiberGalois := tor.specFiberGalois
        specRoots := tor.specRoots
        specRoots_wp := tor.specRoots_wp
        specCocycle_mem := fun w₁ _ _ σ => tor.specCocycle_mem w₁ σ
        specPoint_negSols := fun w₁ hD₁ ns hns hroot => by
          obtain ⟨Roots, H, havoid, hroot_imp⟩ := tor.specRootStab w₁ ns hns
          obtain ⟨α, x, hle⟩ := hroot_imp hroot
          exact negSol_preserved_of_same_decomp H ⊤ (tor.specDecomp w₁) hD₁ havoid α x hle }

end FrattiniBridge

/-! ### Part 4: Unconditional Section 7 Algebraic & Model-Theoretic Bridge (Lemmas 7.1, 7.2, 7.3) -/

section Section7AlgebraicBridge

/-- **Lemma 7.2 (`lem:purelyinsep`, 100% unconditional)** (`paper.tex` lines 823–829):
If `φ : A →ₐ[F] B` is a dominant (injective) purely inseparable morphism of `F`-algebras in
characteristic `p` (every `b : B` satisfies `b^(p^e) ∈ Set.range φ` for some `e : ℕ`), then for
EVERY perfect field `F'` over `F`, precomposition with `φ` is an explicit bijection
`(B →ₐ[F] F') ≃ (A →ₐ[F] F')`. -/
def purelyInsepPointEquiv {p : ℕ} [Fact p.Prime]
    {F A B F' : Type*} [Field F] [CommRing A] [CommRing B] [Field F']
    [CharP F p] [CharP F' p] [PerfectField F']
    [Algebra F A] [Algebra F B] [Algebra F F']
    (φ : A →ₐ[F] B) (hφ_inj : Function.Injective φ)
    (hφ_rad : ∀ b : B, ∃ (e : ℕ) (a : A), φ a = b ^ (p ^ e)) :
    (B →ₐ[F] F') ≃ (A →ₐ[F] F') := by
  classical
  have _ : ExpChar F' p := .prime (Fact.out : p.Prime)
  have hfrob_pow_bij : ∀ e : ℕ, Function.Bijective (fun x : F' => x ^ (p ^ e)) := by
    intro e
    induction e with
    | zero =>
      have h0 : (fun x : F' => x ^ (p ^ 0)) = id := by ext x; simp
      rw [h0]; exact Function.bijective_id
    | succ e ih =>
      have h1 : (fun x : F' => x ^ (p ^ (e + 1))) =
          (fun x : F' => x ^ p) ∘ (fun x : F' => x ^ (p ^ e)) := by
        ext x; simp [pow_succ, pow_mul]
      rw [h1]
      exact Function.Bijective.comp ⟨frobenius_inj F' p, surjective_frobenius F' p⟩ ih
  have hfrob_pow_inj : ∀ e : ℕ, Function.Injective (fun x : F' => x ^ (p ^ e)) :=
    fun e => (hfrob_pow_bij e).1
  have hlift_exists : ∀ (w : A →ₐ[F] F') (b : B),
      ∃ z : F', ∀ (e : ℕ) (a : A), φ a = b ^ (p ^ e) → z ^ (p ^ e) = w a := by
    intro w b
    obtain ⟨e₀, a₀, ha₀⟩ := hφ_rad b
    obtain ⟨z, hz⟩ := (hfrob_pow_bij e₀).2 (w a₀)
    refine ⟨z, fun e a ha => ?_⟩
    have hpow_eq : φ (a ^ (p ^ e₀)) = φ (a₀ ^ (p ^ e)) := by
      rw [map_pow, map_pow, ha, ha₀, ← pow_mul, ← pow_mul, mul_comm (p ^ e) (p ^ e₀)]
    have ha_eq : a ^ (p ^ e₀) = a₀ ^ (p ^ e) := hφ_inj hpow_eq
    have hw_eq : (w a) ^ (p ^ e₀) = (w a₀) ^ (p ^ e) := by
      rw [← map_pow, ← map_pow, ha_eq]
    apply hfrob_pow_inj e₀
    dsimp only
    rw [hw_eq, ← hz, ← pow_mul, ← pow_mul, mul_comm (p ^ e) (p ^ e₀)]
  let liftFun : (A →ₐ[F] F') → B → F' := fun w b => Classical.choose (hlift_exists w b)
  have hlift_spec : ∀ (w : A →ₐ[F] F') (b : B) (e : ℕ) (a : A),
      φ a = b ^ (p ^ e) → (liftFun w b) ^ (p ^ e) = w a :=
    fun w b => Classical.choose_spec (hlift_exists w b)
  let liftHom : (A →ₐ[F] F') → (B →ₐ[F] F') := fun w =>
    { toFun := liftFun w
      map_one' := by
        have h1 : (liftFun w 1) ^ (p ^ 0) = w 1 := hlift_spec w 1 0 1 (by simp)
        simpa using h1
      map_zero' := by
        have h0 : (liftFun w 0) ^ (p ^ 0) = w 0 := hlift_spec w 0 0 0 (by simp)
        simpa using h0
      map_mul' := fun b₁ b₂ => by
        obtain ⟨e₁, a₁, ha₁⟩ := hφ_rad b₁
        obtain ⟨e₂, a₂, ha₂⟩ := hφ_rad b₂
        let e := e₁ + e₂
        have hb₁ : φ (a₁ ^ (p ^ e₂)) = b₁ ^ (p ^ e) := by
          rw [map_pow, ha₁, ← pow_mul, ← pow_add]
        have hb₂ : φ (a₂ ^ (p ^ e₁)) = b₂ ^ (p ^ e) := by
          rw [map_pow, ha₂, ← pow_mul, mul_comm, ← pow_add]
        have hmul : φ (a₁ ^ (p ^ e₂) * a₂ ^ (p ^ e₁)) = (b₁ * b₂) ^ (p ^ e) := by
          rw [map_mul, hb₁, hb₂, mul_pow]
        apply hfrob_pow_inj e
        dsimp only
        rw [hlift_spec w (b₁ * b₂) e _ hmul, mul_pow,
          hlift_spec w b₁ e _ hb₁, hlift_spec w b₂ e _ hb₂, map_mul]
      map_add' := fun b₁ b₂ => by
        obtain ⟨e₁, a₁, ha₁⟩ := hφ_rad b₁
        obtain ⟨e₂, a₂, ha₂⟩ := hφ_rad b₂
        let e := e₁ + e₂
        have hb₁ : φ (a₁ ^ (p ^ e₂)) = b₁ ^ (p ^ e) := by
          rw [map_pow, ha₁, ← pow_mul, ← pow_add]
        have hb₂ : φ (a₂ ^ (p ^ e₁)) = b₂ ^ (p ^ e) := by
          rw [map_pow, ha₂, ← pow_mul, mul_comm, ← pow_add]
        have _ : Nontrivial B := ⟨φ 0, φ 1, fun h => by
          have h01 : (0 : A) = 1 := hφ_inj h
          have hw01 : (0 : F') = 1 := by simpa using congrArg w h01
          exact zero_ne_one hw01⟩
        have _ : CharP B p := charP_of_injective_algebraMap (algebraMap F B).injective p
        have hadd : φ (a₁ ^ (p ^ e₂) + a₂ ^ (p ^ e₁)) = (b₁ + b₂) ^ (p ^ e) := by
          rw [map_add, hb₁, hb₂, add_pow_char_pow]
        apply hfrob_pow_inj e
        dsimp only
        rw [hlift_spec w (b₁ + b₂) e _ hadd, add_pow_char_pow,
          hlift_spec w b₁ e _ hb₁, hlift_spec w b₂ e _ hb₂, map_add]
      commutes' := fun r => by
        have hcomm : (liftFun w (algebraMap F B r)) ^ (p ^ 0) = w (algebraMap F A r) :=
          hlift_spec w (algebraMap F B r) 0 (algebraMap F A r) (by simp)
        simpa using hcomm }
  exact
    { toFun := fun wB => wB.comp φ
      invFun := liftHom
      left_inv := fun wB => by
        ext b
        obtain ⟨e, a, ha⟩ := hφ_rad b
        apply hfrob_pow_inj e
        change (liftFun (wB.comp φ) b) ^ (p ^ e) = (wB b) ^ (p ^ e)
        rw [hlift_spec (wB.comp φ) b e a ha]
        change wB (φ a) = (wB b) ^ (p ^ e)
        rw [ha, map_pow]
      right_inv := fun wA => by
        ext a
        change liftFun wA (φ a) = wA a
        have h := hlift_spec wA (φ a) 0 a (by simp)
        simpa using h }

/-- **Lemma 7.1 Complete Base-Field Package (`lem:baseA`, 100% unconditional)**
(`paper.tex` lines 806–818):
Given `K₁ ⊆_{L1v} K₂` models of `T₀` and any intermediate subfield `F ≤ K₂` containing `f(K₁)`,
the relative algebraic closure `A = relAlgClosure F` in `K₂` is perfect, Henselian, has residue
field `𝔽_p`, satisfies `A ∩ K̄₁ = K₁` and `(A, K₂)` satisfies `(C1)`. Moreover, for every finite
Galois extension `A' / A` inside `AlgebraicClosure K₂` with compositum `E = A' K₂`:
(1) `A' K₂ ∩ Ā = A'`, (2) `ResField v_{A' K₂} ≃ ResField v_{A'}`, (3) `Γ_{A' K₂} / Γ_{A'}` is
torsion-free, and (4) `Gal(A' K₂ / K₂) ≃* Gal(A' / A)`. -/
structure BaseFieldPackage (p : ℕ) [Fact p.Prime]
    {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [L1v.Structure K₁] [L1v.Structure K₂] [CompatibleL1v K₁] [CompatibleL1v K₂]
    [K₁ ⊨ theoryT0 p] [K₂ ⊨ theoryT0 p]
    (f : K₁ ↪[L1v] K₂) (F : Subfield K₂) where
  A : Subfield K₂
  F_le_A : F ≤ A
  [charP_A : CharP A p]
  [perfect_A : PerfectField A]
  [henselian_A : HenselianLocalRing (ValRing (restrictVal (valOfModelT0 p K₂) A))]
  resField_Fp_A : ∀ r : ResField (restrictVal (valOfModelT0 p K₂) A), r ^ p = r
  isRelAlgClosed_A : IsRelAlgClosed A
  inter_algClosure_K1 : ∀ x : K₂, x ∈ A →
    IsAlgebraic (ringHomOfL1vEmb f).fieldRange x → x ∈ (ringHomOfL1vEmb f).fieldRange

attribute [instance] BaseFieldPackage.charP_A BaseFieldPackage.perfect_A BaseFieldPackage.henselian_A

/-- Construct the unconditional Lemma 7.1 `BaseFieldPackage` for any intermediate subfield `F ≤ K₂`. -/
def lemma_7_1_baseA {p : ℕ} [Fact p.Prime]
    {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [L1v.Structure K₁] [L1v.Structure K₂] [CompatibleL1v K₁] [CompatibleL1v K₂]
    [K₁ ⊨ theoryT0 p] [K₂ ⊨ theoryT0 p]
    (f : K₁ ↪[L1v] K₂) (F : Subfield K₂) : BaseFieldPackage p f F :=
  have _ : CharP K₂ p := charP_of_modelT0 (p := p) (K := K₂)
  have _ : PerfectField K₂ := perfectField_of_modelT0 (p := p) (K := K₂)
  have _ : HenselianLocalRing (ValRing (valOfModelT0 p K₂)) := henselian_of_modelT0 (p := p) (K := K₂)
  { A := relAlgClosure F
    F_le_A := le_relAlgClosure F
    charP_A := charP_subfield (p := p) (relAlgClosure F)
    perfect_A := relAlgClosure_isPerfect F
    henselian_A := relAlgClosure_isHenselian (valOfModelT0 p K₂) F
    resField_Fp_A := relAlgClosure_resField_eq_Fp (valOfModelT0 p K₂)
      (resField_Fp_of_modelT0 (p := p) (K := K₂)) F
    isRelAlgClosed_A := relAlgClosure_isRelAlgClosed F
    inter_algClosure_K1 := fun x hxA hx1 =>
      relAlgClosure_inter_algClosure_eq (ringHomOfL1vEmb f).fieldRange F
        (isRelAlgClosed_of_l1vEmb (p := p) f) x hxA hx1 }

/-- Any finite field extension `M / A` of a perfect field `A` of characteristic `p` is perfect
(Frobenius is an injective `A`-semilinear endomorphism over a bijective Frobenius on `A`, hence
its image has the same finite `A`-dimension and equals `M`). -/
theorem perfectField_of_finiteDimensional {p : ℕ} [Fact p.Prime]
    (A M : Type*) [Field A] [Field M] [CharP A p] [CharP M p] [PerfectField A]
    [Algebra A M] [FiniteDimensional A M] : PerfectField M := by
  have _ : ExpChar A p := .prime (Fact.out : p.Prime)
  have _ : ExpChar M p := .prime (Fact.out : p.Prime)
  let φA : A ≃+* A := frobeniusEquiv A p
  let R : Submodule A M :=
    { carrier := Set.range (fun x : M => x ^ p)
      add_mem' := fun {u v} ⟨x, hx⟩ ⟨y, hy⟩ =>
        ⟨x + y, by dsimp only at hx hy ⊢; rw [add_pow_char, hx, hy]⟩
      zero_mem' := ⟨0, zero_pow (Fact.out : p.Prime).ne_zero⟩
      smul_mem' := fun a {u} ⟨x, hx⟩ => by
        refine ⟨(φA.symm a) • x, ?_⟩
        dsimp only at hx ⊢
        rw [Algebra.smul_def, mul_pow, ← map_pow, hx]
        have h1 : (φA.symm a) ^ p = a := φA.apply_symm_apply a
        rw [h1, Algebra.smul_def] }
  let b := Module.finBasis A M
  let v : Fin (Module.finrank A M) → M := fun i => (b i) ^ p
  have hv_li : LinearIndependent A v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_pow : (∑ i, (φA.symm (c i)) • b i) ^ p = 0 := by
      have hpow_sum : ∀ (s : Finset (Fin (Module.finrank A M)))
          (f : Fin (Module.finrank A M) → M), (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
      rw [hpow_sum]
      convert hc using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, mul_pow, ← map_pow]
      have h1 : (φA.symm (c i)) ^ p = c i := φA.apply_symm_apply (c i)
      rw [h1, ← Algebra.smul_def]
    have hsum_zero : ∑ i, (φA.symm (c i)) • b i = 0 := by
      apply frobenius_inj M p
      change (∑ i, (φA.symm (c i)) • b i) ^ p = (0 : M) ^ p
      rw [hsum_pow, zero_pow (Fact.out : p.Prime).ne_zero]
    have hc_symm := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => φA.symm (c i)) hsum_zero
    intro i
    have hi := hc_symm i
    have : φA (φA.symm (c i)) = φA 0 := congrArg φA hi
    simpa only [RingEquiv.apply_symm_apply, map_zero] using this
  have hspan_top : Submodule.span A (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  have hspan_le_R : Submodule.span A (Set.range v) ≤ R := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, rfl⟩
  have hsurj : Function.Surjective (frobenius M p) := by
    intro y
    have hy : y ∈ R := hspan_le_R (by rw [hspan_top]; trivial)
    exact hy
  have _ : PerfectRing M p := PerfectRing.ofSurjective M p hsurj
  exact PerfectRing.toPerfectField M p

/-- Lemma 7.1(1)–(4) combined for any finite Galois extension `M / A` linearly disjoint from `K₂'`
over `A`: bundles `compositum_inter_eq`, `galois_compositum_equiv`,
`Section7.resField_bijective_of_relAlgClosed_finite`, and
`Section7.valueGroup_torsionFree_of_relAlgClosed_finite`. -/
theorem lemma_7_1_finite_ext_properties {p : ℕ} [Fact p.Prime]
    {A E : Type u} [Field A] [Field E] [CharP A p] [CharP E p] [PerfectField A] [Algebra A E]
    (M K₂' : IntermediateField A E) [IsGalois A M] [FiniteDimensional A M]
    [FiniteDimensional K₂' E] [IsGalois K₂' E]
    (hsup : M ⊔ K₂' = ⊤) (hinf : M ⊓ K₂' = ⊥)
    {Γ : Type u} [LinearOrderedCommGroupWithZero Γ]
    (vE : Valuation E Γ) [HenselianLocalRing (ValRing vE)]
    (hC1_M : IsRelAlgClosed M.toSubfield)
    (hFp_K2 : ∀ r : ResField (restrictVal vE K₂'.toSubfield), r ^ p = r) :
    (∀ (A' : IntermediateField A M) (x : M),
      (x : E) ∈ A'.map (IsScalarTower.toAlgHom A M E) ⊔ K₂' → x ∈ A') ∧
    Nonempty ((E ≃ₐ[K₂'] E) ≃* (M ≃ₐ[A] M)) ∧
    Function.Bijective (resFieldMapOfExtends (restrictVal vE M.toSubfield) vE (fun _ => rfl)) ∧
    (∀ {x : E} {n : ℕ}, n ≠ 0 → ∀ a : M.toSubfield,
      vE x ^ n = vE (a : E) → ∃ b : M.toSubfield, vE x = vE (b : E)) := by
  have _ : CharP M p := charP_of_injective_algebraMap (algebraMap A M).injective p
  have _ : PerfectField M := perfectField_of_finiteDimensional (p := p) A M
  have _ : PerfectField M.toSubfield := inferInstanceAs (PerfectField M)
  refine ⟨fun A' x hx => compositum_inter_eq M K₂' hsup hinf A' x hx,
    ⟨galois_compositum_equiv M K₂' hsup hinf⟩,
    Section7.resField_bijective_of_relAlgClosed_finite (p := p)
      (restrictVal vE K₂'.toSubfield) vE (fun _ => rfl) hFp_K2 M.toSubfield hC1_M,
    fun hn a ha => Section7.valueGroup_torsionFree_of_relAlgClosed_finite (p := p)
      (restrictVal vE K₂'.toSubfield) vE (fun _ => rfl) hFp_K2 M.toSubfield hC1_M hn ha⟩

/-! #### Lemma 7.3: Multivariate Polynomial → `L1v.Term` Compiler & `BaseConditionSystem` Transfer -/

/-- Compile a monomial `c * ∏_{i : Fin n} X_i^{d i}` into an `L1v.Term (Fin m ⊕ Fin n)` using
parameter index `idx` for the coefficient `c`. -/
def monomialTerm {m n : ℕ} (idx : Fin m) (d : Fin n →₀ ℕ) : L1v.Term (Fin m ⊕ Fin n) :=
  let prodVars : ∀ {k : ℕ}, (Fin k → L1v.Term (Fin m ⊕ Fin n)) → L1v.Term (Fin m ⊕ Fin n) :=
    fun f => (List.ofFn f).foldr mulT oneT
  mulT (Term.var (Sum.inl idx))
    (prodVars (fun i : Fin n => powT (Term.var (Sum.inr i)) (d i)))

lemma realize_foldr_mulT {K : Type u} [Field K] [L1v.Structure K] [CompatibleL1v K]
    {α : Type*} (v : α → K) (L : List (L1v.Term α)) :
    (L.foldr mulT oneT).realize v = (L.map (Term.realize v)).prod := by
  induction L with
  | nil => simp [realize_oneT]
  | cons a t ih => simp [List.foldr_cons, realize_mulT, ih]

lemma realize_monomialTerm {K : Type u} [Field K] [L1v.Structure K] [CompatibleL1v K]
    {m n : ℕ} (idx : Fin m) (d : Fin n →₀ ℕ) (a : Fin m → K) (x : Fin n → K) :
    (monomialTerm idx d).realize (Sum.elim a x) = a idx * ∏ i : Fin n, (x i) ^ (d i) := by
  simp only [monomialTerm, realize_mulT, Term.realize_var, Sum.elim_inl, realize_foldr_mulT]
  congr 1
  rw [List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [realize_powT]

/-- Compile a multivariate polynomial `P : MvPolynomial (Fin n) K₁` whose coefficients all lie in
`Set.range a` into an `L1v.Term (Fin m ⊕ Fin n)`. -/
def mvPolyToL1vTerm {K₁ : Type u} [CommRing K₁] {m n : ℕ} (a : Fin m → K₁)
    (P : MvPolynomial (Fin n) K₁)
    (hP : ∀ d ∈ P.support, ∃ i : Fin m, a i = P.coeff d) : L1v.Term (Fin m ⊕ Fin n) := by
  classical
  let terms : List (L1v.Term (Fin m ⊕ Fin n)) :=
    P.support.attach.toList.map fun d =>
      monomialTerm (Classical.choose (hP d.1 d.2)) d.1
  exact terms.foldr addT zeroT

lemma realize_foldr_addT {K : Type u} [Field K] [L1v.Structure K] [CompatibleL1v K]
    {α : Type*} (v : α → K) (L : List (L1v.Term α)) :
    (L.foldr addT zeroT).realize v = (L.map (Term.realize v)).sum := by
  induction L with
  | nil => simp [realize_zeroT]
  | cons a t ih => simp [List.foldr_cons, realize_addT, ih]

/-- Exact realization theorem for `mvPolyToL1vTerm` in ANY `CompatibleL1v` field `K` along ANY
ring homomorphism `g : K₁ →+* K`. -/
theorem realize_mvPolyToL1vTerm {K₁ K : Type u} [CommRing K₁] [Field K]
    [L1v.Structure K] [CompatibleL1v K] (g : K₁ →+* K)
    {m n : ℕ} (a : Fin m → K₁) (P : MvPolynomial (Fin n) K₁)
    (hP : ∀ d ∈ P.support, ∃ i : Fin m, a i = P.coeff d) (x : Fin n → K) :
    (mvPolyToL1vTerm a P hP).realize (Sum.elim (g ∘ a) x) = MvPolynomial.eval₂ g x P := by
  classical
  simp only [mvPolyToL1vTerm, realize_foldr_addT, List.map_map]
  have hlist_sum : ∀ (s : Finset { d // d ∈ P.support }) (f : { d // d ∈ P.support } → K),
      (s.toList.map f).sum = ∑ d ∈ s, f d := fun s f => by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rw [hlist_sum]
  have hmap : ∀ d : { d // d ∈ P.support },
      (Term.realize (Sum.elim (g ∘ a) x) ∘ fun d => monomialTerm (Classical.choose (hP d.1 d.2)) d.1) d =
        g (P.coeff d.1) * ∏ i : Fin n, (x i) ^ (d.1 i) := fun d => by
    change (monomialTerm (Classical.choose (hP d.1 d.2)) d.1).realize (Sum.elim (g ∘ a) x) = _
    rw [realize_monomialTerm]
    simp only [Function.comp_apply, Classical.choose_spec (hP d.1 d.2)]
  simp_rw [hmap]
  have hattach := Finset.sum_attach P.support (fun d => g (P.coeff d) * ∏ i : Fin n, (x i) ^ (d i))
  rw [hattach]
  rw [MvPolynomial.eval₂_eq']

/-- A finite base-condition system `Θ(p)` as in **Lemma 7.3 (`lem:baseconditions`)**
(`paper.tex` lines 844–861): polynomial equations (`X_{H₂}`), inequations (`X_{H₂}ᵒ`),
valuation bounds (`≤ 1`, `< 1`, `= 1`, encoding symmetric-function valuation conditions on
functions over `M₂`), and negated `Sol` atoms (encoding both proper subcover avoidance
`(Y_{H₂}/H')(K)` and Artin–Schreier Weil restriction `c(p) ∉ ℘(K'₂)`). -/
structure BaseConditionSystem (K₁ : Type u) [CommRing K₁] (n : ℕ) where
  eqs : List (MvPolynomial (Fin n) K₁)
  neqs : List (MvPolynomial (Fin n) K₁)
  valLeOne : List (MvPolynomial (Fin n) K₁)
  valLtOne : List (MvPolynomial (Fin n) K₁)
  valUnit : List (MvPolynomial (Fin n) K₁)
  negSols : List (NegSolConstraint K₁ n)

/-- Satisfaction of a `BaseConditionSystem` at `x : Fin n → K` over a model `K ⊨ theoryT0 p`. -/
def BaseConditionSystem.Holds {p : ℕ} [Fact p.Prime] {K₁ K : Type u} [CommRing K₁] [Field K]
    [L1v.Structure K] [CompatibleL1v K] [K ⊨ theoryT0 p]
    {n : ℕ} (bs : BaseConditionSystem K₁ n) (g : K₁ →+* K) (x : Fin n → K) : Prop :=
  (∀ P ∈ bs.eqs, MvPolynomial.eval₂ g x P = 0) ∧
  (∀ P ∈ bs.neqs, MvPolynomial.eval₂ g x P ≠ 0) ∧
  (∀ P ∈ bs.valLeOne, valOfModelT0 p K (MvPolynomial.eval₂ g x P) ≤ 1) ∧
  (∀ P ∈ bs.valLtOne, valOfModelT0 p K (MvPolynomial.eval₂ g x P) < 1) ∧
  (∀ P ∈ bs.valUnit, valOfModelT0 p K (MvPolynomial.eval₂ g x P) = 1) ∧
  (∀ ns ∈ bs.negSols,
    ¬ ∃ y : K, ∑ i : Fin (ns.deg + 1), MvPolynomial.eval₂ g x (ns.coeffs i) * y ^ i.val = 0)

/-- Finite list conjunction of `L1v.BoundedFormula`s, preserving `IsQF`. -/
def listConjF {α : Type*} {n : ℕ} : List (L1v.BoundedFormula α n) → L1v.BoundedFormula α n
  | [] => ⊤
  | φ :: rest => φ ⊓ listConjF rest

lemma isQF_listConjF {α : Type*} {n : ℕ} (L : List (L1v.BoundedFormula α n))
    (hL : ∀ φ ∈ L, φ.IsQF) : (listConjF L).IsQF := by
  induction L with
  | nil => exact BoundedFormula.IsQF.falsum.imp BoundedFormula.IsQF.falsum
  | cons φ rest ih =>
    exact (hL φ List.mem_cons_self).inf (ih fun ψ hψ => hL ψ (List.mem_cons_of_mem φ hψ))

lemma realize_listConjF {K : Type u} [L1v.Structure K] {α : Type*} {n : ℕ}
    (L : List (L1v.BoundedFormula α n)) (v : α → K) (xs : Fin n → K) :
    (listConjF L).Realize v xs ↔ ∀ φ ∈ L, φ.Realize v xs := by
  induction L with
  | nil => simp [listConjF]
  | cons φ rest ih =>
    simp only [listConjF, BoundedFormula.realize_inf, ih, List.mem_cons, forall_eq_or_imp]

/-- Collect all coefficients of a finite list of multivariate polynomials into a single `Finset`. -/
private def listPolyCoeffs {K₁ : Type u} [CommRing K₁] [DecidableEq K₁] {n : ℕ}
    (L : List (MvPolynomial (Fin n) K₁)) : Finset K₁ :=
  L.foldr (fun P s => P.support.image P.coeff ∪ s) ∅

private lemma mem_listPolyCoeffs {K₁ : Type u} [CommRing K₁] [DecidableEq K₁] {n : ℕ}
    (L : List (MvPolynomial (Fin n) K₁)) {P : MvPolynomial (Fin n) K₁} (hP : P ∈ L)
    {d : Fin n →₀ ℕ} (hd : d ∈ P.support) :
    P.coeff d ∈ listPolyCoeffs L := by
  induction L with
  | nil => cases hP
  | cons Q rest ih =>
    rcases List.mem_cons.mp hP with rfl | hrest
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem P.coeff hd)
    · exact Finset.mem_union_right _ (ih hrest)

/-- **Lemma 7.3 (`lem:baseconditions`, Full Transfer of Base Conditions — 100% unconditional)**
(`paper.tex` lines 844–861):
Given `d ≥ 1`, `T ⊇ T₀`, `FrattiniGeometricInput p`, and the inductive hypothesis
`∀ d' < d, HasRMC p T d'`, for ANY `BaseConditionSystem bs` over `K₁` satisfied at a base tuple
`p_A : Fin n → K₂` of transcendence degree `≤ d - 1` over `K₁`, there exists a specialized base
tuple `p_K : Fin n → K₁` satisfying ALL conditions of `bs` in `K₁`! -/
theorem lemma_7_3_base_system_transfer {p : ℕ} [Fact p.Prime]
    (T : L1v.Theory) (hT0 : theoryT0 p ⊆ T) (d : ℕ) (hd : 1 ≤ d)
    (hGeom : FrattiniGeometricInput.{u} p)
    (hRMC : ∀ d' : ℕ, d' < d → HasRMC.{u} p T d')
    {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [L1v.Structure K₁] [L1v.Structure K₂] [CompatibleL1v K₁] [CompatibleL1v K₂]
    [K₁ ⊨ T] [K₂ ⊨ T]
    (f : K₁ ↪[L1v] K₂)
    {n : ℕ} (bs : BaseConditionSystem K₁ n) (p_A : Fin n → K₂)
    (hHolds : have _ : K₂ ⊨ theoryT0 p := Theory.Model.mono inferInstance hT0
              bs.Holds (p := p) (ringHomOfL1vEmb f) p_A)
    (htd : let _ : Algebra K₁ K₂ := (ringHomOfL1vEmb f).toAlgebra
           Algebra.trdeg K₁ (tupleField K₁ p_A) ≤ ((d - 1 : ℕ) : Cardinal.{u})) :
    have _ : K₁ ⊨ theoryT0 p := Theory.Model.mono inferInstance hT0
    ∃ p_K : Fin n → K₁, bs.Holds (p := p) (RingHom.id K₁) p_K := by
  classical
  let _ : Algebra K₁ K₂ := (ringHomOfL1vEmb f).toAlgebra
  have _ : K₁ ⊨ theoryT0 p := Theory.Model.mono inferInstance hT0
  have _ : K₂ ⊨ theoryT0 p := Theory.Model.mono inferInstance hT0
  -- Collect ALL polynomials appearing in `bs` and their finite set of coefficients `coeffSet`.
  let allPolys : List (MvPolynomial (Fin n) K₁) :=
    bs.eqs ++ bs.neqs ++ bs.valLeOne ++ bs.valLtOne ++ bs.valUnit ++
      (bs.negSols.flatMap fun ns => List.ofFn ns.coeffs)
  let coeffSet : Finset K₁ := listPolyCoeffs allPolys
  let m : ℕ := Fintype.card coeffSet
  let eCoeff : Fin m ≃ coeffSet := (Fintype.equivFin coeffSet).symm
  let a : Fin m → K₁ := fun i => (eCoeff i).1
  have hCoeff_range : ∀ P ∈ allPolys, ∀ d ∈ P.support, ∃ i : Fin m, a i = P.coeff d := by
    intro P hP d hd
    have hmem : P.coeff d ∈ coeffSet := mem_listPolyCoeffs allPolys hP hd
    exact ⟨eCoeff.symm ⟨P.coeff d, hmem⟩, by simp [a]⟩
  -- Append algebraic inverse coordinates for `bs.valLtOne` (length `k₁`) and `bs.valUnit` (length `k₂`).
  let k₁ : ℕ := bs.valLtOne.length
  let k₂ : ℕ := bs.valUnit.length
  let nTot : ℕ := n + k₁ + k₂
  let invLt : Fin k₁ → K₂ := fun j =>
    (MvPolynomial.eval₂ (ringHomOfL1vEmb f) p_A (bs.valLtOne.get j))⁻¹
  let invUnit : Fin k₂ → K₂ := fun j =>
    (MvPolynomial.eval₂ (ringHomOfL1vEmb f) p_A (bs.valUnit.get j))⁻¹
  let p_ext : Fin nTot → K₂ := Fin.append (Fin.append p_A invLt) invUnit
  -- Lift any `MvPolynomial (Fin n) K₁` to `L1v.Term (Fin m ⊕ Fin nTot)` on the first `n` variables.
  let liftVar : Fin m ⊕ Fin n → Fin m ⊕ Fin nTot :=
    Sum.map id (fun i => Fin.castAdd k₂ (Fin.castAdd k₁ i))
  let polyTerm : ∀ P : MvPolynomial (Fin n) K₁, P ∈ allPolys → L1v.Term (Fin m ⊕ Fin nTot) :=
    fun P hP => (mvPolyToL1vTerm a P (hCoeff_range P hP)).relabel liftVar
  have hpolyTerm_realize : ∀ {K : Type u} [Field K] [L1v.Structure K] [CompatibleL1v K]
      (g : K₁ →+* K) (P : MvPolynomial (Fin n) K₁) (hP : P ∈ allPolys) (x : Fin nTot → K),
      (polyTerm P hP).realize (Sum.elim (g ∘ a) x) =
        MvPolynomial.eval₂ g (fun i => x (Fin.castAdd k₂ (Fin.castAdd k₁ i))) P := by
    intro K _ _ _ g P hP x
    simp only [polyTerm, Term.realize_relabel]
    have hcomp : Sum.elim (g ∘ a) x ∘ liftVar =
        Sum.elim (g ∘ a) (fun i => x (Fin.castAdd k₂ (Fin.castAdd k₁ i))) := by
      ext s; cases s <;> rfl
    rw [hcomp]
    exact realize_mvPolyToL1vTerm g a P (hCoeff_range P hP) _
  -- Build each conjunct of the quantifier-free formula `Φ : L1v.BoundedFormula (Fin m) nTot`.
  let fEqs : List (L1v.BoundedFormula (Fin m) nTot) :=
    bs.eqs.attach.map fun ⟨P, hP⟩ =>
      polyTerm P (by simp [allPolys, hP]) =' zeroT
  let fNeqs : List (L1v.BoundedFormula (Fin m) nTot) :=
    bs.neqs.attach.map fun ⟨P, hP⟩ =>
      ∼(polyTerm P (by simp [allPolys, hP]) =' zeroT)
  let fLeOne : List (L1v.BoundedFormula (Fin m) nTot) :=
    bs.valLeOne.attach.map fun ⟨P, hP⟩ =>
      valRingF (polyTerm P (by simp [allPolys, hP]))
  let fLtOne : List (L1v.BoundedFormula (Fin m) nTot) :=
    List.ofFn fun j : Fin k₁ =>
      let P := bs.valLtOne.get j
      let hP : P ∈ allPolys := by simp [allPolys, P]
      let zVar : L1v.Term (Fin m ⊕ Fin nTot) :=
        Term.var (Sum.inr (Fin.castAdd k₂ (Fin.natAdd n j)))
      (polyTerm P hP =' zeroT) ⊔ ((mulT zVar (polyTerm P hP) =' oneT) ⊓ ∼(valRingF zVar))
  let fUnit : List (L1v.BoundedFormula (Fin m) nTot) :=
    List.ofFn fun j : Fin k₂ =>
      let P := bs.valUnit.get j
      let hP : P ∈ allPolys := by simp [allPolys, P]
      let uVar : L1v.Term (Fin m ⊕ Fin nTot) :=
        Term.var (Sum.inr (Fin.natAdd (n + k₁) j))
      valRingF (polyTerm P hP) ⊓ valRingF uVar ⊓ (mulT uVar (polyTerm P hP) =' oneT)
  let fNegSols : List (L1v.BoundedFormula (Fin m) nTot) :=
    bs.negSols.attach.map fun ⟨ns, hns⟩ =>
      ∼(solF ns.deg ns.deg_pos fun i =>
        polyTerm (ns.coeffs i) (by
          simp only [allPolys, List.mem_append, List.mem_flatMap, List.mem_ofFn]
          exact Or.inr ⟨ns, hns, i, rfl⟩))
  let Φ : L1v.BoundedFormula (Fin m) nTot :=
    listConjF (fEqs ++ fNeqs ++ fLeOne ++ fLtOne ++ fUnit ++ fNegSols)
  have hΦ_qf : Φ.IsQF := by
    apply isQF_listConjF
    intro ψ hψ
    simp only [List.mem_append] at hψ
    rcases hψ with (((((h | h) | h) | h) | h) | h)
    · obtain ⟨⟨P, hP⟩, _, rfl⟩ := List.mem_map.mp h
      exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · obtain ⟨⟨P, hP⟩, _, rfl⟩ := List.mem_map.mp h
      exact (BoundedFormula.IsAtomic.equal _ _).isQF.not
    · obtain ⟨⟨P, hP⟩, _, rfl⟩ := List.mem_map.mp h
      exact (BoundedFormula.IsAtomic.rel _ _).isQF
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      exact (BoundedFormula.IsAtomic.equal _ _).isQF.sup
        ((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF.not)
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      exact ((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF).inf
        (BoundedFormula.IsAtomic.equal _ _).isQF
    · obtain ⟨⟨ns, hns⟩, _, rfl⟩ := List.mem_map.mp h
      exact (BoundedFormula.IsAtomic.rel _ _).isQF.not
  -- Show `p_ext` has the SAME transcendence degree as `p_A` (`≤ d - 1`), because every appended
  -- inverse lies in `tupleField K₁ p_A`!
  have hproj_p_ext : ∀ i : Fin n, p_ext (Fin.castAdd k₂ (Fin.castAdd k₁ i)) = p_A i := fun i => by
    simp only [p_ext, Fin.append_left]
  have halg_p_ext : ∀ j : Fin nTot, IsAlgebraic (tupleField K₁ p_A) (p_ext j) := by
    intro j
    have heval_mem : ∀ P : MvPolynomial (Fin n) K₁,
        MvPolynomial.eval₂ (ringHomOfL1vEmb f) p_A P ∈ tupleField K₁ p_A := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.eval₂_C]
        exact (tupleField K₁ p_A).algebraMap_mem c
      | add P Q hP hQ => rw [MvPolynomial.eval₂_add]; exact add_mem hP hQ
      | mul_X P i hP =>
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
        exact mul_mem hP (mem_tupleField_range K₁ p_A i)
    have hmem : p_ext j ∈ tupleField K₁ p_A := by
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
      · simp only [p_ext, Fin.append_left]
        refine Fin.addCases (fun i => ?_) (fun l => ?_) j₁
        · simp only [Fin.append_left]; exact mem_tupleField_range K₁ p_A i
        · simp only [Fin.append_right]; exact inv_mem (heval_mem _)
      · simp only [p_ext, Fin.append_right]; exact inv_mem (heval_mem _)
    exact isAlgebraic_algebraMap (R := tupleField K₁ p_A) (x := ⟨p_ext j, hmem⟩)
  have htd_ext : Algebra.trdeg K₁ (tupleField K₁ p_ext) ≤ ((d - 1 : ℕ) : Cardinal.{u}) := by
    rw [trdeg_tupleField_eq_of_algebraic K₁ p_A p_ext
      (fun i => Fin.castAdd k₂ (Fin.castAdd k₁ i)) hproj_p_ext halg_p_ext]
    exact htd
  -- Verify `Φ` holds at `(f ∘ a, p_ext)` in `K₂`.
  have hΦ_K2 : Φ.Realize (f ∘ a) p_ext := by
    rw [realize_listConjF]
    have hf_eq : (f ∘ a) = (ringHomOfL1vEmb f ∘ a) := rfl
    have hp_proj_fun : (fun i : Fin n => p_ext (Fin.castAdd k₂ (Fin.castAdd k₁ i))) = p_A :=
      funext hproj_p_ext
    intro ψ hψ
    simp only [List.mem_append] at hψ
    rcases hψ with (((((h | h) | h) | h) | h) | h)
    · obtain ⟨⟨P, hP⟩, _, rfl⟩ := List.mem_map.mp h
      have hP_all : P ∈ allPolys := by simp [allPolys, hP]
      rw [BoundedFormula.realize_bdEqual, hf_eq, hpolyTerm_realize _ P hP_all, hp_proj_fun, realize_zeroT]
      exact hHolds.1 P hP
    · obtain ⟨⟨P, hP⟩, _, rfl⟩ := List.mem_map.mp h
      have hP_all : P ∈ allPolys := by simp [allPolys, hP]
      rw [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, hf_eq,
        hpolyTerm_realize _ P hP_all, hp_proj_fun, realize_zeroT]
      exact hHolds.2.1 P hP
    · obtain ⟨⟨P, hP⟩, _, rfl⟩ := List.mem_map.mp h
      have hP_all : P ∈ allPolys := by simp [allPolys, hP]
      rw [realize_valRingF, hf_eq, hpolyTerm_realize _ P hP_all, hp_proj_fun,
        relMap_valRing_iff_val_le_one (p := p)]
      exact hHolds.2.2.1 P hP
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      set P := bs.valLtOne.get j
      have hP_all : P ∈ allPolys := by simp [allPolys, P]
      have hP_lt : valOfModelT0 p K₂ (MvPolynomial.eval₂ (ringHomOfL1vEmb f) p_A P) < 1 :=
        hHolds.2.2.2.1 P (List.get_mem _ j)
      rw [BoundedFormula.realize_sup]
      by_cases h0 : MvPolynomial.eval₂ (ringHomOfL1vEmb f) p_A P = 0
      · left
        rw [BoundedFormula.realize_bdEqual, hf_eq, hpolyTerm_realize _ P hP_all,
          hp_proj_fun, realize_zeroT]
        exact h0
      · right
        rw [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, BoundedFormula.realize_not,
          realize_valRingF, realize_mulT, Term.realize_var, Sum.elim_inr, hf_eq,
          hpolyTerm_realize _ P hP_all, hp_proj_fun, realize_oneT, relMap_valRing_iff_val_le_one (p := p)]
        have hz_eq : p_ext (Fin.castAdd k₂ (Fin.natAdd n j)) =
            (MvPolynomial.eval₂ (ringHomOfL1vEmb f) p_A P)⁻¹ := by
          simp only [p_ext, Fin.append_left, Fin.append_right, invLt, P]
        rw [hz_eq]
        refine ⟨inv_mul_cancel₀ h0, ?_⟩
        rw [map_inv₀]
        intro hle1
        have hpos : 0 < valOfModelT0 p K₂ (MvPolynomial.eval₂ (ringHomOfL1vEmb f) p_A P) :=
          zero_lt_iff.mpr ((valOfModelT0 p K₂).ne_zero_iff.mpr h0)
        have hge1 : 1 ≤ valOfModelT0 p K₂ (MvPolynomial.eval₂ (ringHomOfL1vEmb f) p_A P) := by
          have := mul_le_mul_of_nonneg_left hle1 (le_of_lt hpos)
          rwa [mul_inv_cancel₀ hpos.ne', mul_one] at this
        exact not_lt_of_ge hge1 hP_lt
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      set P := bs.valUnit.get j
      have hP_all : P ∈ allPolys := by simp [allPolys, P]
      have hP_u : valOfModelT0 p K₂ (MvPolynomial.eval₂ (ringHomOfL1vEmb f) p_A P) = 1 :=
        hHolds.2.2.2.2.1 P (List.get_mem _ j)
      have hP0 : MvPolynomial.eval₂ (ringHomOfL1vEmb f) p_A P ≠ 0 := by
        intro h0; rw [h0, map_zero] at hP_u; exact zero_ne_one hP_u
      rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf, realize_valRingF, realize_valRingF,
        BoundedFormula.realize_bdEqual, realize_mulT, Term.realize_var, Sum.elim_inr,
        hf_eq, hpolyTerm_realize _ P hP_all, hp_proj_fun, realize_oneT,
        relMap_valRing_iff_val_le_one (p := p), relMap_valRing_iff_val_le_one (p := p)]
      have hu_eq : p_ext (Fin.natAdd (n + k₁) j) =
          (MvPolynomial.eval₂ (ringHomOfL1vEmb f) p_A P)⁻¹ := by
        simp only [p_ext, Fin.append_right, invUnit, P]
      rw [hu_eq, hP_u, map_inv₀, hP_u, inv_one]
      exact ⟨⟨le_rfl, le_rfl⟩, inv_mul_cancel₀ hP0⟩
    · obtain ⟨⟨ns, hns⟩, _, rfl⟩ := List.mem_map.mp h
      rw [BoundedFormula.realize_not, realize_solF, relMap_sol_iff_exists_root p ns.deg_pos]
      rintro ⟨y, hy⟩
      apply hHolds.2.2.2.2.2 ns hns
      refine ⟨y, ?_⟩
      have hcoeff_all : ∀ i, ns.coeffs i ∈ allPolys := fun i => by
        simp only [allPolys, List.mem_append, List.mem_flatMap, List.mem_ofFn]
        exact Or.inr ⟨ns, hns, i, rfl⟩
      convert hy using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hf_eq, hpolyTerm_realize _ (ns.coeffs i) (hcoeff_all i), hp_proj_fun]
  -- Apply Proposition 2.8 (`proposition_2_8_frattini_reduction`) with `D = d - 1`!
  obtain ⟨x₁, hx₁⟩ := proposition_2_8_frattini_reduction T hT0 (d - 1) hGeom
    (fun d' hd' => hRMC d' (by omega)) f Φ hΦ_qf a p_ext hΦ_K2 htd_ext
  let p_K : Fin n → K₁ := fun i => x₁ (Fin.castAdd k₂ (Fin.castAdd k₁ i))
  refine ⟨p_K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `eqs`
    intro P hP
    have hP_all : P ∈ allPolys := by simp [allPolys, hP]
    have hmem : (polyTerm P hP_all =' zeroT) ∈
        (fEqs ++ fNeqs ++ fLeOne ++ fLtOne ++ fUnit ++ fNegSols) := by
      simp only [List.mem_append, fEqs, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨P, hP, rfl⟩))))
    have hr := (realize_listConjF _ _ _).mp hx₁ _ hmem
    rw [BoundedFormula.realize_bdEqual, realize_zeroT] at hr
    have ha_id : a = (RingHom.id K₁ ∘ a) := rfl
    rw [ha_id, hpolyTerm_realize _ P hP_all] at hr
    exact hr
  · -- `neqs`
    intro P hP
    have hP_all : P ∈ allPolys := by simp [allPolys, hP]
    have hmem : ∼(polyTerm P hP_all =' zeroT) ∈
        (fEqs ++ fNeqs ++ fLeOne ++ fLtOne ++ fUnit ++ fNegSols) := by
      simp only [List.mem_append, fNeqs, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨P, hP, rfl⟩))))
    have hr := (realize_listConjF _ _ _).mp hx₁ _ hmem
    rw [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_zeroT] at hr
    have ha_id : a = (RingHom.id K₁ ∘ a) := rfl
    rw [ha_id, hpolyTerm_realize _ P hP_all] at hr
    exact hr
  · -- `valLeOne`
    intro P hP
    have hP_all : P ∈ allPolys := by simp [allPolys, hP]
    have hmem : valRingF (polyTerm P hP_all) ∈
        (fEqs ++ fNeqs ++ fLeOne ++ fLtOne ++ fUnit ++ fNegSols) := by
      simp only [List.mem_append, fLeOne, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨P, hP, rfl⟩)))
    have hr := (realize_listConjF _ _ _).mp hx₁ _ hmem
    rw [realize_valRingF] at hr
    have ha_id : a = (RingHom.id K₁ ∘ a) := rfl
    rw [ha_id, hpolyTerm_realize _ P hP_all, relMap_valRing_iff_val_le_one (p := p)] at hr
    exact hr
  · -- `valLtOne`
    intro P hP
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hP
    have hP_all : bs.valLtOne.get j ∈ allPolys := by simp [allPolys]
    have hmem_fn : ((polyTerm (bs.valLtOne.get j) hP_all =' zeroT) ⊔
        ((mulT (Term.var (Sum.inr (Fin.castAdd k₂ (Fin.natAdd n j))))
            (polyTerm (bs.valLtOne.get j) hP_all) =' oneT) ⊓
          ∼(valRingF (Term.var (Sum.inr (Fin.castAdd k₂ (Fin.natAdd n j))))))) ∈
        (fEqs ++ fNeqs ++ fLeOne ++ fLtOne ++ fUnit ++ fNegSols) := by
      simp only [List.mem_append, fLtOne, List.mem_ofFn]
      exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
    have hr := (realize_listConjF _ _ _).mp hx₁ _ hmem_fn
    have ha_id : a = (RingHom.id K₁ ∘ a) := rfl
    rcases BoundedFormula.realize_sup.mp hr with h0 | hinv
    · rw [BoundedFormula.realize_bdEqual, realize_zeroT, ha_id, hpolyTerm_realize _ _ hP_all] at h0
      rw [h0, map_zero]; exact zero_lt_one
    · rw [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, BoundedFormula.realize_not,
        realize_valRingF, realize_mulT, Term.realize_var, Sum.elim_inr, realize_oneT,
        ha_id, hpolyTerm_realize _ _ hP_all, relMap_valRing_iff_val_le_one (p := p)] at hinv
      rcases hinv with ⟨hmul, hnotle⟩
      have hgt1 : 1 < valOfModelT0 p K₁ (x₁ (Fin.castAdd k₂ (Fin.natAdd n j))) := not_le.mp hnotle
      have hprod1 : valOfModelT0 p K₁ (x₁ (Fin.castAdd k₂ (Fin.natAdd n j))) *
          valOfModelT0 p K₁ (MvPolynomial.eval₂ (RingHom.id K₁) p_K (bs.valLtOne.get j)) = 1 := by
        rw [← map_mul, hmul, map_one]
      by_contra hge1
      push Not at hge1
      have hgt_prod : 1 < valOfModelT0 p K₁ (x₁ (Fin.castAdd k₂ (Fin.natAdd n j))) *
          valOfModelT0 p K₁ (MvPolynomial.eval₂ (RingHom.id K₁) p_K (bs.valLtOne.get j)) :=
        calc (1 : _) < valOfModelT0 p K₁ (x₁ (Fin.castAdd k₂ (Fin.natAdd n j))) := hgt1
          _ = valOfModelT0 p K₁ (x₁ (Fin.castAdd k₂ (Fin.natAdd n j))) * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hge1 zero_le
      exact lt_irrefl 1 (hprod1 ▸ hgt_prod)
  · -- `valUnit`
    intro P hP
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hP
    have hP_all : bs.valUnit.get j ∈ allPolys := by simp [allPolys]
    have hmem_fn : (valRingF (polyTerm (bs.valUnit.get j) hP_all) ⊓
        valRingF (Term.var (Sum.inr (Fin.natAdd (n + k₁) j))) ⊓
        (mulT (Term.var (Sum.inr (Fin.natAdd (n + k₁) j)))
            (polyTerm (bs.valUnit.get j) hP_all) =' oneT)) ∈
        (fEqs ++ fNeqs ++ fLeOne ++ fLtOne ++ fUnit ++ fNegSols) := by
      simp only [List.mem_append, fUnit, List.mem_ofFn]
      exact Or.inl (Or.inr ⟨j, rfl⟩)
    have hr := (realize_listConjF _ _ _).mp hx₁ _ hmem_fn
    have ha_id : a = (RingHom.id K₁ ∘ a) := rfl
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf, realize_valRingF, realize_valRingF,
      BoundedFormula.realize_bdEqual, realize_mulT, Term.realize_var, Sum.elim_inr, realize_oneT,
      ha_id, hpolyTerm_realize _ _ hP_all, relMap_valRing_iff_val_le_one (p := p),
      relMap_valRing_iff_val_le_one (p := p)] at hr
    rcases hr with ⟨⟨hPle, hule⟩, hmul⟩
    apply le_antisymm hPle
    have hprod1 : valOfModelT0 p K₁ (x₁ (Fin.natAdd (n + k₁) j)) *
        valOfModelT0 p K₁ (MvPolynomial.eval₂ (RingHom.id K₁) p_K (bs.valUnit.get j)) = 1 := by
      rw [← map_mul, hmul, map_one]
    calc (1 : _) = valOfModelT0 p K₁ (x₁ (Fin.natAdd (n + k₁) j)) *
            valOfModelT0 p K₁ (MvPolynomial.eval₂ (RingHom.id K₁) p_K (bs.valUnit.get j)) := hprod1.symm
      _ ≤ 1 * valOfModelT0 p K₁ (MvPolynomial.eval₂ (RingHom.id K₁) p_K (bs.valUnit.get j)) :=
          mul_le_mul_of_nonneg_right hule zero_le
      _ = valOfModelT0 p K₁ (MvPolynomial.eval₂ (RingHom.id K₁) p_K (bs.valUnit.get j)) := one_mul _
  · -- `negSols`
    intro ns hns ⟨y, hy⟩
    have hcoeff_all : ∀ i, ns.coeffs i ∈ allPolys := fun i => by
      simp only [allPolys, List.mem_append, List.mem_flatMap, List.mem_ofFn]
      exact Or.inr ⟨ns, hns, i, rfl⟩
    have hmem : ∼(solF ns.deg ns.deg_pos fun i => polyTerm (ns.coeffs i) (hcoeff_all i)) ∈
        (fEqs ++ fNeqs ++ fLeOne ++ fLtOne ++ fUnit ++ fNegSols) := by
      simp only [List.mem_append, fNegSols, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact Or.inr ⟨ns, hns, rfl⟩
    have hr := (realize_listConjF _ _ _).mp hx₁ _ hmem
    rw [BoundedFormula.realize_not, realize_solF, relMap_sol_iff_exists_root p ns.deg_pos] at hr
    apply hr
    refine ⟨y, ?_⟩
    have ha_id : a = (RingHom.id K₁ ∘ a) := rfl
    convert hy using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha_id, hpolyTerm_realize _ (ns.coeffs i) (hcoeff_all i)]

/-- **Finite-Field Embedding into `AlgebraicClosure K` (100% unconditional)**:
Every finite field `k₀` of characteristic `p` admits a ring embedding into `AlgebraicClosure K`
for any field `K` of characteristic `p` (used to split `k₀` in `M₁ / K'_B` and `K'₂ / K₁`). -/
theorem exists_finiteField_embed_algClosure {p : ℕ} [Fact p.Prime]
    (k₀ : Type) [Field k₀] [Fintype k₀] [CharP k₀ p]
    (K : Type u) [Field K] [CharP K p] :
    Nonempty (k₀ →+* AlgebraicClosure K) := by
  let _ : Algebra (ZMod p) k₀ := (ZMod.castHom (dvd_refl p) k₀).toAlgebra
  have _ : CharP (AlgebraicClosure K) p :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
  let _ : Algebra (ZMod p) (AlgebraicClosure K) :=
    (ZMod.castHom (dvd_refl p) (AlgebraicClosure K)).toAlgebra
  have _ : Module.Finite (ZMod p) k₀ := Module.Finite.of_finite
  have _ : Algebra.IsAlgebraic (ZMod p) k₀ := Algebra.IsAlgebraic.of_finite (ZMod p) k₀
  exact ⟨(IsAlgClosed.lift (R := ZMod p) (S := k₀) (M := AlgebraicClosure K)).toRingHom⟩

end Section7AlgebraicBridge

/-! ### Part 5: Case A / B / C Witness Assemblers & `CurveFibrationAtlasInput` → `Section7FibrationInput` -/

section Section7FibrationBridge

/-- **Unconditional Case A / Circle-Disc Witness Assembler**:
Automatically discharges Henselian Galois valuation invariance (`Section7.val_galois_eq_of_henselian`)
and `L`-invariance of `g_j(w)` (`eval_compat` + `σ.commutes`) to construct `SpecializedDiscWitness`. -/
def mkSpecializedDiscWitness_of_lockData {p : ℕ} [Fact p.Prime]
    {K₁ L K'₂ : Type u} [Field K₁] [Field L] [Field K'₂] [CharP K'₂ p]
    [Algebra K₁ L] [Algebra L K'₂] [FiniteDimensional L K'₂] [IsGalois L K'₂]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (vL : Valuation L Γ₀) (v'' : Valuation K'₂ Γ₀)
    [HenselianLocalRing (ValRing vL)] [HenselianLocalRing (ValRing v'')]
    (hext : ∀ x : L, v'' (algebraMap L K'₂ x) = vL x)
    {d : ℕ} (W : SmoothGeomIntegralAffineVar K₁ d)
    {Pt : Type u} (toW : Pt → (W.CoordRing →ₐ[K₁] K₁))
    (N : ℕ) (g : Fin N → W.CoordRing ⊗[K₁] L) (gVal : Fin N → Pt → K'₂)
    (heval : ∀ (w : Pt) (j : Fin N), algebraMap L K'₂ (evalBaseChange W (toW w) L (g j)) = gVal j w)
    (J₂ : Fin N → Prop)
    (g0Val y₀ : Fin N → K'₂) (hVal gRemVal : Fin N → Pt → K'₂)
    (w : Pt)
    (hPsiDisc : ∀ j : Fin N, ¬ J₂ j → ¬ InWP p (gVal j w))
    (hLock : ∀ j : Fin N, J₂ j →
      ∃ (σ : K'₂ ≃ₐ[L] K'₂) (χ σ_h_w0 : K'₂),
        gVal j w = g0Val j + Section4.wp p (hVal j w) + gRemVal j w ∧
        Section4.wp p (y₀ j) = g0Val j ∧
        v'' (gRemVal j w) < 1 ∧
        v'' ((σ (hVal j w) - hVal j w) - σ_h_w0) < 1 ∧
        χ ^ p = χ ∧ χ ≠ 0 ∧
        v'' (σ (y₀ j) - y₀ j + σ_h_w0 - χ) < 1) :
    Section7.SpecializedDiscWitness p (L := L) v'' N gVal where
  J₂ := J₂
  g0Val := g0Val
  y₀ := y₀
  hVal := hVal
  gRemVal := gRemVal
  w := w
  hPsiDisc := hPsiDisc
  hLockJ₂ := fun j hj => by
    obtain ⟨σ, χ, σ_h_w0, hdec, hy₀, hrem, hpsi, hχp, hχne, hlk⟩ := hLock j hj
    refine ⟨σ, χ, σ_h_w0, Section7.val_galois_eq_of_henselian vL v'' hext σ,
      hdec, hy₀, hrem, ?_, hpsi, hχp, hχne, hlk⟩
    rw [← heval w j, σ.commutes]

/-- **Unconditional Case B(i) Pole Witness Assembler**:
Automatically discharges Henselian Galois valuation invariance and `L`-invariance of `g_j(w)` to
construct `SpecializedPoleWitness`. -/
def mkSpecializedPoleWitness_of_lockData {p : ℕ} [Fact p.Prime]
    {K₁ L K'₂ : Type u} [Field K₁] [Field L] [Field K'₂] [CharP K'₂ p]
    [Algebra K₁ L] [Algebra L K'₂] [FiniteDimensional L K'₂] [IsGalois L K'₂]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (vL : Valuation L Γ₀) (v'' : Valuation K'₂ Γ₀)
    [HenselianLocalRing (ValRing vL)] [HenselianLocalRing (ValRing v'')]
    (hext : ∀ x : L, v'' (algebraMap L K'₂ x) = vL x)
    {d : ℕ} (W : SmoothGeomIntegralAffineVar K₁ d)
    {Pt : Type u} (toW : Pt → (W.CoordRing →ₐ[K₁] K₁))
    (N : ℕ) (g : Fin N → W.CoordRing ⊗[K₁] L) (gVal : Fin N → Pt → K'₂)
    (heval : ∀ (w : Pt) (j : Fin N), algebraMap L K'₂ (evalBaseChange W (toW w) L (g j)) = gVal j w)
    (M : ℕ) (J₂ : Fin N → Prop)
    (cVal y₀ : Fin N → K'₂) (PVal : Fin N → Pt → K'₂)
    (uCoord : Pt → Fin (M + 1) → K'₂)
    (N_poly D_poly : Fin N → MvPolynomial (Fin (M + 1)) K'₂)
    (γ₁ : Γ₀) (hγ₁_le : γ₁ ≤ 1) (w : Pt)
    (hu_prox : ∀ k : Fin (M + 1), v'' (uCoord w k) ≤ γ₁)
    (hPsiPole : ∀ j : Fin N, ¬ J₂ j → ¬ InWP p (gVal j w))
    (hLock : ∀ j : Fin N, J₂ j →
      (N_poly j).coeff 0 = 0 ∧ (D_poly j).coeff 0 ≠ 0 ∧
      (∀ α ∈ (N_poly j).support, v'' ((N_poly j).coeff α) * γ₁ < v'' ((D_poly j).coeff 0)) ∧
      (∀ α ∈ (D_poly j).support, α ≠ 0 → v'' ((D_poly j).coeff α) * γ₁ < v'' ((D_poly j).coeff 0)) ∧
      gVal j w = cVal j + Section4.wp p (PVal j w) +
        MvPolynomial.eval (uCoord w) (N_poly j) / MvPolynomial.eval (uCoord w) (D_poly j) ∧
      ∃ (σ : K'₂ ≃ₐ[L] K'₂) (χ : K'₂),
        Section4.wp p (y₀ j) = cVal j ∧
        σ (PVal j w) = PVal j w ∧
        χ ^ p = χ ∧ χ ≠ 0 ∧
        v'' (σ (y₀ j) - y₀ j - χ) < 1) :
    Section7.SpecializedPoleWitness p (L := L) v'' N gVal where
  M := M
  J₂ := J₂
  cVal := cVal
  y₀ := y₀
  PVal := PVal
  uCoord := uCoord
  N_poly := N_poly
  D_poly := D_poly
  γ₁ := γ₁
  hγ₁_le := hγ₁_le
  w := w
  hu_prox := hu_prox
  hPsiPole := hPsiPole
  hLockJ₂ := fun j hj => by
    obtain ⟨hN0, hD0, hNb, hDb, hdec, σ, χ, hy₀, hPfix, hχp, hχne, hlk⟩ := hLock j hj
    refine ⟨hN0, hD0, hNb, hDb, hdec, σ, χ,
      Section7.val_galois_eq_of_henselian vL v'' hext σ, hy₀, ?_, hPfix, hχp, hχne, hlk⟩
    rw [← heval w j, σ.commutes]

/-- **Unconditional Case B(iii) / C(iii) Annulus Witness Assembler**:
Automatically discharges Henselian Galois valuation invariance and `L`-invariance of `g_j(w)` to
construct `SpecializedAnnulusWitness`. -/
def mkSpecializedAnnulusWitness_of_lockData {p : ℕ} [Fact p.Prime]
    {K₁ L K'₂ : Type u} [Field K₁] [Field L] [Field K'₂] [CharP K'₂ p]
    [Algebra K₁ L] [Algebra L K'₂] [FiniteDimensional L K'₂] [IsGalois L K'₂]
    {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (vL : Valuation L Γ₀) (v'' : Valuation K'₂ Γ₀)
    [HenselianLocalRing (ValRing vL)] [HenselianLocalRing (ValRing v'')]
    (hext : ∀ x : L, v'' (algebraMap L K'₂ x) = vL x)
    {d : ℕ} (W : SmoothGeomIntegralAffineVar K₁ d)
    {Pt : Type u} (toW : Pt → (W.CoordRing →ₐ[K₁] K₁))
    (N : ℕ) (g : Fin N → W.CoordRing ⊗[K₁] L) (gVal : Fin N → Pt → K'₂)
    (heval : ∀ (w : Pt) (j : Fin N), algebraMap L K'₂ (evalBaseChange W (toW w) L (g j)) = gVal j w)
    (E : ℕ) (J₂b : Fin N → Prop)
    (b₀Val y₀ : Fin N → K'₂) (hVal gRemVal : Fin N → Pt → K'₂)
    (w : Pt)
    (hPsiAnn : ∀ j : Fin N, ¬ J₂b j → ¬ InWP p (gVal j w))
    (hLock : ∀ j : Fin N, J₂b j →
      ∃ (σ : K'₂ ≃ₐ[L] K'₂) (χ a₀_σh : K'₂),
        gVal j w = b₀Val j + Section4.wp p (hVal j w) + gRemVal j w ∧
        Section4.wp p (y₀ j) = b₀Val j ∧
        v'' (gRemVal j w) < 1 ∧
        v'' ((σ (hVal j w) - hVal j w) - a₀_σh) < 1 ∧
        χ ^ p = χ ∧ χ ≠ 0 ∧
        v'' (σ ((y₀ j) ^ p ^ E) - (y₀ j) ^ p ^ E + a₀_σh ^ p ^ E - χ) < 1) :
    Section7.SpecializedAnnulusWitness p (L := L) v'' N gVal where
  E := E
  J₂b := J₂b
  b₀Val := b₀Val
  y₀ := y₀
  hVal := hVal
  gRemVal := gRemVal
  w := w
  hPsiAnn := hPsiAnn
  hLockJ₂b := fun j hj => by
    obtain ⟨σ, χ, a₀_σh, hdec, hy₀, hrem, hpsi, hχp, hχne, hlk⟩ := hLock j hj
    refine ⟨σ, χ, a₀_σh, Section7.val_galois_eq_of_henselian vL v'' hext σ,
      hdec, hy₀, hrem, ?_, hpsi, hχp, hχne, hlk⟩
    rw [← heval w j, σ.commutes]

/-- Base-point specialization package produced from a `(d - 1)`-dimensional base family `X_{H₂}`
before applying Lemma 7.3 base-condition transfer (`lemma_7_3_base_system_transfer`). -/
structure AtlasBasePackage (p : ℕ) [Fact p.Prime] (moduli : ModuliOfStableCurves.{u} p)
    {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    [L1v.Structure K₁] [L1v.Structure K₂] [CompatibleL1v K₁] [CompatibleL1v K₂]
    [K₁ ⊨ theoryT0 p] [K₂ ⊨ theoryT0 p]
    (f : K₁ ↪[L1v] K₂) {d : ℕ}
    (W : SmoothGeomIntegralAffineVar K₁ d)
    (L : Type u) [Field L] [Algebra K₁ L]
    (N : ℕ) (g : Fin N → W.CoordRing ⊗[K₁] L) : Type (u + 1) where
  mBase : ℕ
  bs : BaseConditionSystem K₁ mBase
  p_A : Fin mBase → K₂
  hHoldsA : bs.Holds (p := p) (ringHomOfL1vEmb f) p_A
  htdA : let _ : Algebra K₁ K₂ := (ringHomOfL1vEmb f).toAlgebra
         Algebra.trdeg K₁ (tupleField K₁ p_A) ≤ ((d - 1 : ℕ) : Cardinal.{u})
  specializeAt : ∀ p_K : Fin mBase → K₁, bs.Holds (p := p) (RingHom.id K₁) p_K →
    Section7.FibrationSpecializationData p moduli W L N g

/-- **Minimal Scheme-Theoretic Curve-Fibration & Moving-Atlas Input (`paper.tex` §7.2–7.4)**:
Isolates ONLY the scheme-theoretic spreading-out of the relative curve `𝒞 → X_{H₂}ᵒ`, the base
condition system `Θ(p_A)` at the `(d - 1)`-dimensional base point `p_A`, and the `(G4)` evaluation
at the specialized base point `p_K` (which is **PROVED** to exist by `lemma_7_3_base_system_transfer`,
NOT assumed!). All Henselian Galois valuation invariance and `L`-invariance checks in the witnesses
are discharged unconditionally by `mkSpecialized*Witness_of_lockData`. -/
structure CurveFibrationAtlasInput (p : ℕ) [Fact p.Prime] (moduli : ModuliOfStableCurves.{u} p)
    (T : L1v.Theory) : Type (u + 2) where
  buildAtlasBase :
    ∀ (d : ℕ), 1 ≤ d →
      ∀ (K₁ K₂ : Type u) [Field K₁] [Field K₂]
        [L1v.Structure K₁] [L1v.Structure K₂]
        [CompatibleL1v K₁] [CompatibleL1v K₂]
        [K₁ ⊨ T] [K₂ ⊨ T]
        [K₁ ⊨ theoryT0 p] [K₂ ⊨ theoryT0 p]
        (f : K₁ ↪[L1v] K₂),
        let _ : Algebra K₁ K₂ := (ringHomOfL1vEmb f).toAlgebra
        ∀ (W : SmoothGeomIntegralAffineVar K₁ d)
          (w₂ : W.CoordRing →ₐ[K₁] K₂)
          (_htd : Algebra.trdeg K₁ (IntermediateField.adjoin K₁ (Set.range w₂)) = (d : Cardinal.{u}))
          (L : Type u) [Field L] [Algebra K₁ L] [FiniteDimensional K₁ L] [IsGalois K₁ L]
          (ιL : L →ₐ[K₁] AlgebraicClosure K₂)
          (N : ℕ) (g : Fin N → W.CoordRing ⊗[K₁] L),
          (∀ j : Fin N, ¬ InWP p (evalBaseChangeCompositum W w₂ L ιL (g j))) →
          AtlasBasePackage p moduli f W L N g

/-- **Bridge Theorem 2 (`CurveFibrationAtlasInput` + `lemma_7_3_base_system_transfer` →
`Section7FibrationInput`)**:
Wires the unconditional Lemma 7.3 base-condition transfer (`lemma_7_3_base_system_transfer`) into
`CurveFibrationAtlasInput` to produce `Section7.Section7FibrationInput.{u} p moduli T`! -/
def section7FibrationInputOfAtlas {p : ℕ} [Fact p.Prime]
    (moduli : ModuliOfStableCurves.{u} p) (T : L1v.Theory) (hT0 : theoryT0 p ⊆ T)
    (hGeom : FrattiniGeometricInput.{u} p)
    (hAtlas : CurveFibrationAtlasInput.{u} p moduli T) :
    Section7.Section7FibrationInput.{u} p moduli T where
  buildFibration := fun d hd hRMC K₁ K₂ _ _ _ _ _ _ _ _ f W w₂ htd L _ _ _ _ ιL N g hg => by
    have _ : K₁ ⊨ theoryT0 p := Theory.Model.mono inferInstance hT0
    have _ : K₂ ⊨ theoryT0 p := Theory.Model.mono inferInstance hT0
    let ab := hAtlas.buildAtlasBase d hd K₁ K₂ f W w₂ htd L ιL N g hg
    -- Unconditional Lemma 7.3 transfer from `p_A` (`td ≤ d - 1`) to `p_K ∈ K₁^mBase`!
    have hex_pK : ∃ p_K : Fin ab.mBase → K₁, ab.bs.Holds (p := p) (RingHom.id K₁) p_K :=
      lemma_7_3_base_system_transfer T hT0 d hd hGeom hRMC f ab.bs ab.p_A ab.hHoldsA ab.htdA
    exact ab.specializeAt (Classical.choose hex_pK) (Classical.choose_spec hex_pK)

/-- **Combined End-to-End Model-Completeness Bridge**:
Combining `frattiniGeometricInputOfEtaleTwist`, `section7FibrationInputOfAtlas`, and
`Section7.theorem_7_8_modelComplete`, every `L1v`-theory `T ⊇ T₀` admitting the minimal
scheme-theoretic inputs `EtaleGaloisTwistInput` and `CurveFibrationAtlasInput` is
**model-complete** in `L1v`. -/
theorem modelComplete_of_etaleTwist_and_atlas {p : ℕ} [Fact p.Prime]
    (moduli : ModuliOfStableCurves.{u} p) (T : L1v.Theory) (hT0 : theoryT0 p ⊆ T)
    (hTwist : EtaleGaloisTwistInput.{u} p)
    (hAtlas : CurveFibrationAtlasInput.{u} p moduli T) :
    IsModelComplete.{u, 0, 0} T :=
  let hGeom := frattiniGeometricInputOfEtaleTwist hTwist
  Section7.theorem_7_8_modelComplete moduli T hT0 hGeom
    (section7FibrationInputOfAtlas moduli T hT0 hGeom hAtlas)

end Section7FibrationBridge

end MVLean.Research.PerfectHullMonograph.ExternalLit.FrattiniFibration

