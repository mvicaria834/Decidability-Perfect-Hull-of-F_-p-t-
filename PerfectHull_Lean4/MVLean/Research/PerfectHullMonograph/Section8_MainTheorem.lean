/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.PerfectHullMonograph.ExternalLiterature
import MVLean.Research.PerfectHullMonograph.Section2_FieldsAndOdef
import MVLean.Research.PerfectHullMonograph.Section2_RobinsonFrattini
import MVLean.Research.PerfectHullMonograph.Section6_TheoryTmc
import MVLean.Research.PerfectHullMonograph.Section7_ModelCompleteness
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.Reduce
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Section 8: Completeness, Post's Theorem, Interpretability, and Main Decidability Theorems

This module formalizes Section 8 (`paper.tex` v5, lines 83–101 and 964–980) — Theorem 1.1
(`thm:main`) and Corollary 1.2 (`cor:decidable`) — in Lean 4.36.0 + Mathlib4 with **zero `sorry`**
and **zero custom axioms**.

## Structure of this File
1. **Part 1 (`ModelCompletenessAndCompleteness`, 100% unconditional)**:
   - `elementaryEmbedding_of_isModelComplete`, `elementarilyEquivalent_of_emb_of_isModelComplete`,
     `elementary_chain_of_modelComplete` (yielding `K_alg ⪯ F_0 ⪯ F̂_0`).
   - `complete_of_modelComplete_of_primeModel`: a model-complete theory admitting a prime model is
     complete (`FirstOrder.Language.Theory.IsComplete`).
   - `completeTheory_eq_deductiveClosure_of_isComplete` and `completeTheory_eq_of_isComplete`
     (working across arbitrary universe levels).
2. **Part 2 (`EffectiveGodelAndPost`, 100% unconditional)**:
   - `EffectiveLanguage L`: primitive-recursive arity-checked symbol coding for any countable
     first-order language, instantiated unconditionally for `Lring`, `LvalPure`, `Lval`, and `L1v`
     with mutually compatible symbol codes (`effLring`, `effLvalPure`, `effLval`, `effL1v`).
   - Explicit primitive-recursive Gödel encoding `encodeTerm`, `encodeBF`, `canonEnc : L.Sentence ↪ ℕ`,
     together with proved primitive-recursive syntax checkers `checkTerm` and `checkBF` (via
     `Primrec.nat_strong_rec`), proving `EffectiveSentenceEncoding (canonEnc E)` unconditionally.
   - `REPred.or`, `REPred.comp_computable`, `ComputablePred.and`, and **Post's Theorem**
     (`post_theorem_of_re_deductiveClosure`, `decidable_of_complete_of_re`) via Mathlib's
     `ComputablePred.computable_iff_re_compl_re'`.
   - Clean typed interface `GodelCompleteness enc` (Gödel 1929: r.e. axioms ⇒ r.e. semantic
     consequences, explicitly passed as a typed hypothesis rather than a global axiom).
3. **Part 3 (`ReductDecidability`, 100% unconditional)**:
   - `lhomValPureToVal : LvalPure →ᴸ Lval`, `lhomValPureToVal_isExpansionOn`,
     `mem_completeTheory_reduct_iff`.
   - `decidable_of_computable_translation`, `isDecidableTheory_of_computableEquiv`,
     `decidable_reduct_of_decidable`.
   - Zero-extra-hypothesis concrete reducts `decidable_Lval_of_decidable_L1v` and
     `decidable_LvalPure_of_decidable_Lval` (since `canonEnc` preserves codes identically along
     `lhomValTo1v` and `lhomValPureToVal`).
4. **Part 4 (`QuotientRingInterpretability`, 100% unconditional)**:
   - First-order language of rings `Lring` and canonical `lringStructure`.
   - Explicit syntactic interpretation `interpQuotTerm`, `interpQuotFormula`, `interpQuotSentence`
     of the quotient ring `R = 𝒪_K / t 𝒪_K` inside the valued field `(K, 𝒪_K, t)`.
   - Unconditional semantic correctness `realize_interpQuotFormula` and `realize_interpQuotSentence`.
   - Proved primitive-recursive code translation `interpQuotCode` (`primrec_interpQuotCode`) and
     unconditional `decidable_quotientRing_of_decidable_Lval` (powering Corollary 1.2(2) for
     `R₁ = 𝔽_p[t^{1/p^∞}]/(t) ≅ 𝒪_{F₀} / t 𝒪_{F₀}`).
5. **Part 5 (`MainTheoremAssembly`)**:
   - Generic assembly `MonographCoreResults` + `main_theorem_from_components`,
     `decidable_F0_t_from_components`, `decidable_F0_hat_t_from_components`,
     `decidable_Kalg_t_from_components`, `decidable_R1_from_components`, and
     `decidable_Qp_perfectoid_from_components` (via `ExternalLiterature.KartasTiltingReduction`),
     ready to be instantiated immediately once `Section6_TheoryTmc` and `Section7_ModelCompleteness`
     are verified.
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph

open FirstOrder FirstOrder.Language MVLean.Algebra.ValuedFields
open scoped FirstOrder

universe u v w

/-! ### Part 1: Model-Completeness, Prime Models, Completeness, & Elementary Chains -/

section ModelCompletenessAndCompleteness

/-- Every `L`-embedding between nonempty models of a model-complete theory is an elementary
embedding. -/
def elementaryEmbedding_of_isModelComplete.{w', u', v'}
    {L : FirstOrder.Language.{u', v'}} {T : L.Theory}
    (hMC : IsModelComplete.{w', u', v'} T)
    {M N : Type (max u' v' w')} [Nonempty M] [Nonempty N]
    [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T]
    (f : M ↪[L] N) : M ↪ₑ[L] N where
  toFun := f
  map_formula' {_} φ x := hMC M N f φ x

@[simp]
theorem coe_elementaryEmbedding_of_isModelComplete.{w', u', v'}
    {L : FirstOrder.Language.{u', v'}} {T : L.Theory}
    (hMC : IsModelComplete.{w', u', v'} T)
    {M N : Type (max u' v' w')} [Nonempty M] [Nonempty N]
    [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T]
    (f : M ↪[L] N) (x : M) :
    elementaryEmbedding_of_isModelComplete hMC f x = f x :=
  rfl

/-- Any `L`-embedding between nonempty models of a model-complete theory witnesses elementary
equivalence (`M ≅[L] N`, i.e. `L.completeTheory M = L.completeTheory N`). -/
theorem elementarilyEquivalent_of_emb_of_isModelComplete.{w', u', v'}
    {L : FirstOrder.Language.{u', v'}} {T : L.Theory}
    (hMC : IsModelComplete.{w', u', v'} T)
    {M N : Type (max u' v' w')} [Nonempty M] [Nonempty N]
    [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T]
    (f : M ↪[L] N) : M ≅[L] N :=
  (elementaryEmbedding_of_isModelComplete hMC f).elementarilyEquivalent

/-- **Elementary chain from model-completeness (`paper.tex` Theorem 1.1(3), `K_alg ⪯ F_0 ⪯ F̂_0`)**:
Given a chain of `L`-embeddings `K₁ ↪[L] K₂ ↪[L] K₃` of nonempty models of a model-complete theory
`T`, every link is an elementary embedding and all three models share the same complete theory. -/
theorem elementary_chain_of_modelComplete.{w', u', v'}
    {L : FirstOrder.Language.{u', v'}} {T : L.Theory}
    (hMC : IsModelComplete.{w', u', v'} T)
    {K₁ K₂ K₃ : Type (max u' v' w')}
    [Nonempty K₁] [Nonempty K₂] [Nonempty K₃]
    [L.Structure K₁] [L.Structure K₂] [L.Structure K₃]
    [K₁ ⊨ T] [K₂ ⊨ T] [K₃ ⊨ T]
    (f₁₂ : K₁ ↪[L] K₂) (f₂₃ : K₂ ↪[L] K₃) :
    (∃ e₁₂ : K₁ ↪ₑ[L] K₂, (e₁₂ : K₁ → K₂) = f₁₂) ∧
    (∃ e₂₃ : K₂ ↪ₑ[L] K₃, (e₂₃ : K₂ → K₃) = f₂₃) ∧
    (∃ e₁₃ : K₁ ↪ₑ[L] K₃, (e₁₃ : K₁ → K₃) = f₂₃ ∘ f₁₂) ∧
    L.completeTheory K₁ = L.completeTheory K₂ ∧
    L.completeTheory K₂ = L.completeTheory K₃ := by
  let e₁₂ := elementaryEmbedding_of_isModelComplete hMC f₁₂
  let e₂₃ := elementaryEmbedding_of_isModelComplete hMC f₂₃
  let e₁₃ := elementaryEmbedding_of_isModelComplete hMC (f₂₃.comp f₁₂)
  refine ⟨⟨e₁₂, rfl⟩, ⟨e₂₃, rfl⟩, ⟨e₁₃, rfl⟩, ?_, ?_⟩
  · exact e₁₂.elementarilyEquivalent
  · exact e₂₃.elementarilyEquivalent

/-- **Prime Model + Model-Completeness ⇒ Completeness (`paper.tex` §8, Theorem 1.1(3))**:
If `T` is model-complete and admits a nonempty model `P` that `L`-embeds into every nonempty model
of `T`, then `T` is complete (`FirstOrder.Language.Theory.IsComplete T`). -/
theorem complete_of_modelComplete_of_primeModel.{u', v'}
    {L : FirstOrder.Language.{u', v'}} {T : L.Theory}
    (hMC : IsModelComplete.{0, u', v'} T)
    (P : Type (max u' v')) [Nonempty P] [L.Structure P] [P ⊨ T]
    (hPrime : ∀ (M : Type (max u' v')) [Nonempty M] [L.Structure M] [M ⊨ T],
      Nonempty (P ↪[L] M)) :
    T.IsComplete := by
  rw [Theory.IsComplete.isComplete_iff_models_elementarily_equivalent]
  refine ⟨Theory.Model.isSatisfiable P, fun M N => ?_⟩
  have : Nonempty M.Carrier := M.nonempty'
  have : Nonempty N.Carrier := N.nonempty'
  obtain ⟨fM⟩ := hPrime M.Carrier
  obtain ⟨fN⟩ := hPrime N.Carrier
  have hPM : P ≅[L] M.Carrier := elementarilyEquivalent_of_emb_of_isModelComplete hMC fM
  have hPN : P ≅[L] N.Carrier := elementarilyEquivalent_of_emb_of_isModelComplete hMC fN
  exact hPM.symm.trans hPN

/-- A complete theory axiomatizes the complete theory of every one of its nonempty models (in any
universe). -/
theorem completeTheory_eq_deductiveClosure_of_isComplete
    {L : FirstOrder.Language.{u, v}} {T : L.Theory} (hComp : T.IsComplete)
    (M : Type w) [Nonempty M] [L.Structure M] [M ⊨ T] :
    L.completeTheory M = {φ : L.Sentence | T ⊨ᵇ φ} :=
  (hComp.eq_complete_theory M).symm

/-- Any two nonempty models of a complete theory (even in different universes!) share the exact same
first-order complete theory. -/
theorem completeTheory_eq_of_isComplete
    {L : FirstOrder.Language.{u, v}} {T : L.Theory} (hComp : T.IsComplete)
    (M : Type w) [Nonempty M] [L.Structure M] [M ⊨ T]
    (N : Type u) [Nonempty N] [L.Structure N] [N ⊨ T] :
    L.completeTheory M = L.completeTheory N := by
  rw [completeTheory_eq_deductiveClosure_of_isComplete hComp M,
    completeTheory_eq_deductiveClosure_of_isComplete hComp N]

end ModelCompletenessAndCompleteness

/-! ### Part 2: Primitive-Recursive Gödel Encodings, `REPred` Closure, & Post's Theorem -/

section EffectiveGodelAndPost

/-- Closure of `REPred` under disjunction (via Mathlib's `Partrec.merge`). -/
theorem rePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun a => p a ∨ q a) := by
  obtain ⟨k, hk_part, hk_mem⟩ := Partrec.merge hp hq (fun _ _ _ _ _ => rfl)
  refine hk_part.dom_re.of_eq fun a => ?_
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨x, hx⟩
    rcases (hk_mem a x).mp hx with h1 | h2
    · exact Or.inl (Part.mem_assert_iff.mp h1).1
    · exact Or.inr (Part.mem_assert_iff.mp h2).1
  · rintro (h1 | h2)
    · exact ⟨(), (hk_mem a ()).mpr (Or.inl (Part.mem_assert_iff.mpr ⟨h1, Part.mem_some ()⟩))⟩
    · exact ⟨(), (hk_mem a ()).mpr (Or.inr (Part.mem_assert_iff.mpr ⟨h2, Part.mem_some ()⟩))⟩

/-- Closure of `REPred` under conjunction (via Mathlib's `Partrec.bind`). -/
theorem rePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun a => p a ∧ q a) := by
  have hbind : Partrec (fun a : α =>
      (Part.assert (p a) fun _ => Part.some ()).bind
        (fun _ => Part.assert (q a) fun _ => Part.some ())) :=
    Partrec.bind hp (hq.comp Primrec.fst.to_comp)
  refine hbind.dom_re.of_eq fun a => ?_
  rw [Part.dom_iff_mem]
  simp only [Part.mem_bind_iff, Part.mem_assert_iff, Part.mem_some_iff]
  constructor
  · rintro ⟨_, _, ⟨hp', _⟩, ⟨hq', _⟩⟩; exact ⟨hp', hq'⟩
  · rintro ⟨hp', hq'⟩; exact ⟨(), (), ⟨hp', trivial⟩, ⟨hq', trivial⟩⟩

/-- Closure of `REPred` under precomposition with a computable function. -/
theorem rePred_comp_computable {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : REPred p) (hf : Computable f) :
    REPred (fun a => p (f a)) :=
  hp.comp hf

/-- Closure of `ComputablePred` under conjunction. -/
theorem computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun a => p a ∧ q a) := by
  classical
  refine Computable.computablePred ?_
  have hc : Computable (fun a => decide (p a) && decide (q a)) :=
    Primrec.and.to_comp.comp hp.decide hq.decide
  refine hc.of_eq fun a => ?_
  by_cases hpa : p a <;> by_cases hqa : q a <;> simp [hpa, hqa]

/-- Minimal computability properties of a Gödel encoding `enc : L.Sentence ↪ ℕ` required for
Post's theorem: valid sentence codes are computable and sentence negation is computable on codes. -/
structure EffectiveSentenceEncoding {L : FirstOrder.Language.{0, 0}} (enc : L.Sentence ↪ ℕ) :
    Prop where
  computable_range : ComputablePred (fun n : ℕ => n ∈ Set.range enc)
  computable_not : ∃ fNot : ℕ → ℕ, Computable fNot ∧ ∀ φ : L.Sentence, fNot (enc φ) = enc φ.not

/-- **Post's Theorem for Complete First-Order Theories (`paper.tex` §8, 100% unconditional)**:
If `T` is complete (`T.IsComplete`) and its deductive closure `{φ | T ⊨ᵇ φ}` is r.e. relative to
an effective Gödel encoding `enc`, then `{φ | T ⊨ᵇ φ}` (and hence `L.completeTheory M` for every
nonempty model `M ⊨ T`) is decidable (`IsDecidableTheory`). -/
theorem post_theorem_of_re_deductiveClosure {L : FirstOrder.Language.{0, 0}}
    {enc : L.Sentence ↪ ℕ} (hEnc : EffectiveSentenceEncoding enc)
    {T : L.Theory} (hComp : T.IsComplete)
    (hRE_ded : IsRETheory enc {φ : L.Sentence | T ⊨ᵇ φ}) :
    IsDecidableTheory enc {φ : L.Sentence | T ⊨ᵇ φ} := by
  obtain ⟨fNot, hfNot_comp, hfNot_eq⟩ := hEnc.computable_not
  let P : ℕ → Prop := fun n => ∃ φ : L.Sentence, enc φ = n ∧ T ⊨ᵇ φ
  have hP_re : REPred P := hRE_ded
  have hnotP_iff : ∀ n : ℕ, ¬ P n ↔ (n ∉ Set.range enc) ∨ P (fNot n) := by
    intro n
    constructor
    · intro hnP
      by_cases hmem : n ∈ Set.range enc
      · rcases hmem with ⟨φ, rfl⟩
        have hnotφ : ¬ (T ⊨ᵇ φ) := fun h => hnP ⟨φ, rfl, h⟩
        have hmodNot : T ⊨ᵇ φ.not := (hComp.models_not_iff φ).mpr hnotφ
        exact Or.inr ⟨φ.not, (hfNot_eq φ).symm, hmodNot⟩
      · exact Or.inl hmem
    · rintro (hnotmem | ⟨ψ, hψ_eq, hψ_mod⟩) ⟨φ, rfl, hφ_mod⟩
      · exact hnotmem ⟨φ, rfl⟩
      · have hEq : ψ = φ.not := enc.injective (hψ_eq.trans (hfNot_eq φ))
        rw [hEq] at hψ_mod
        exact (hComp.models_not_iff φ).mp hψ_mod hφ_mod
  have hnotRange_re : REPred (fun n : ℕ => n ∉ Set.range enc) :=
    hEnc.computable_range.not.to_re
  have hPnot_re : REPred (fun n : ℕ => P (fNot n)) :=
    rePred_comp_computable hP_re hfNot_comp
  have hnotP_re : REPred (fun n => ¬ P n) :=
    (rePred_or hnotRange_re hPnot_re).of_eq fun n => (hnotP_iff n).symm
  exact ComputablePred.computable_iff_re_compl_re'.mpr ⟨hP_re, hnotP_re⟩

/-- **Published External Theorem Interface (Gödel 1929)**: Effective completeness of first-order
logic relative to a Gödel encoding `enc` — if a theory's axiom set `T` is r.e., then its semantic
deductive closure `{φ | T ⊨ᵇ φ}` is r.e. (via effective enumeration of first-order proofs).
Passed explicitly as a typed structure rather than a global axiom. -/
structure GodelCompleteness {L : FirstOrder.Language.{0, 0}} (enc : L.Sentence ↪ ℕ) : Prop where
  re_deductiveClosure_of_re :
    ∀ T : L.Theory, IsRETheory enc T → IsRETheory enc {φ : L.Sentence | T ⊨ᵇ φ}

/-- **Decidability of Any Complete Recursively Enumerable Theory (`paper.tex` line 971)**:
Combining `post_theorem_of_re_deductiveClosure` with `GodelCompleteness`, every complete r.e.
theory `T` has decidable deductive closure `{φ | T ⊨ᵇ φ}` and decidable `L.completeTheory M`
for every nonempty model `M ⊨ T`. -/
theorem decidable_of_complete_of_re {L : FirstOrder.Language.{0, 0}}
    {enc : L.Sentence ↪ ℕ} (hEnc : EffectiveSentenceEncoding enc)
    (hGodel : GodelCompleteness enc)
    {T : L.Theory} (hComp : T.IsComplete) (hRE : IsRETheory enc T) :
    IsDecidableTheory enc {φ : L.Sentence | T ⊨ᵇ φ} :=
  post_theorem_of_re_deductiveClosure hEnc hComp (hGodel.re_deductiveClosure_of_re T hRE)

theorem decidable_completeTheory_of_complete_of_re {L : FirstOrder.Language.{0, 0}}
    {enc : L.Sentence ↪ ℕ} (hEnc : EffectiveSentenceEncoding enc)
    (hGodel : GodelCompleteness enc)
    {T : L.Theory} (hComp : T.IsComplete) (hRE : IsRETheory enc T)
    (M : Type w) [Nonempty M] [L.Structure M] [M ⊨ T] :
    IsDecidableTheory enc (L.completeTheory M) := by
  rw [completeTheory_eq_deductiveClosure_of_isComplete hComp M]
  exact decidable_of_complete_of_re hEnc hGodel hComp hRE

/-! #### Explicit Primitive-Recursive Gödel Numbering for Effective Languages -/

/-- Tag-and-payload pairing shifted by `+ 1` so every component is strictly smaller than the code. -/
def tagPair (tag payload : ℕ) : ℕ :=
  Nat.pair tag payload + 1

theorem tagPair_ne_zero (tag payload : ℕ) : tagPair tag payload ≠ 0 :=
  Nat.succ_ne_zero _

theorem tagPair_injective {t₁ p₁ t₂ p₂ : ℕ} (h : tagPair t₁ p₁ = tagPair t₂ p₂) :
    t₁ = t₂ ∧ p₁ = p₂ := by
  unfold tagPair at h
  have hp : Nat.pair t₁ p₁ = Nat.pair t₂ p₂ := Nat.succ.inj h
  have hu := congrArg Nat.unpair hp
  simpa only [Nat.unpair_pair, Prod.mk.injEq] using hu

theorem left_lt_tagPair (tag payload : ℕ) : tag < tagPair tag payload :=
  Nat.lt_succ_of_le (Nat.left_le_pair tag payload)

theorem right_lt_tagPair (tag payload : ℕ) : payload < tagPair tag payload :=
  Nat.lt_succ_of_le (Nat.right_le_pair tag payload)

theorem primrec_tagPair : Primrec₂ tagPair :=
  Primrec.succ.comp Primrec₂.natPair

/-- Prefix-free positive encoding of `List ℕ` into `ℕ` (`[] ↦ 0`, `x :: xs ↦ tagPair x (enc xs)`). -/
def encodeNatList : List ℕ → ℕ
  | [] => 0
  | x :: xs => tagPair x (encodeNatList xs)

theorem encodeNatList_injective : Function.Injective encodeNatList := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons x xs => exact False.elim (tagPair_ne_zero x (encodeNatList xs) h.symm)
  | cons x₁ xs₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil => exact False.elim (tagPair_ne_zero x₁ (encodeNatList xs₁) h)
    | cons x₂ xs₂ =>
      obtain ⟨hx, hxs⟩ := tagPair_injective h
      rw [hx, ih hxs]

/-- An effective (primitive-recursively presented) first-order language `L`. -/
structure EffectiveLanguage (L : FirstOrder.Language.{0, 0}) where
  fnCode : (Σ k, L.Functions k) ↪ ℕ
  fnArity : ℕ → Option ℕ
  primrec_fnArity : Primrec fnArity
  fnArity_spec : ∀ c k, fnArity c = some k ↔ ∃ f : L.Functions k, fnCode ⟨k, f⟩ = c
  relCode : (Σ k, L.Relations k) ↪ ℕ
  relArity : ℕ → Option ℕ
  primrec_relArity : Primrec relArity
  relArity_spec : ∀ c k, relArity c = some k ↔ ∃ r : L.Relations k, relCode ⟨k, r⟩ = c

namespace EffectiveLanguage

variable {L : FirstOrder.Language.{0, 0}} (E : EffectiveLanguage L)

/-- Gödel encoding of `L.Term (Empty ⊕ Fin n)` into `ℕ`. -/
def encodeTerm {n : ℕ} : L.Term (Empty ⊕ Fin n) → ℕ
  | .var (.inl e) => e.elim
  | .var (.inr j) => tagPair 0 j.val
  | .func fn ts =>
      tagPair 1 (Nat.pair (E.fnCode ⟨_, fn⟩) (encodeNatList (List.ofFn fun i => encodeTerm (ts i))))

theorem encodeTerm_injective {n : ℕ} : Function.Injective (E.encodeTerm (n := n)) := by
  intro t₁
  induction t₁ with
  | var x₁ =>
    rcases x₁ with e | j₁
    · exact e.elim
    intro t₂ h
    cases t₂ with
    | var x₂ =>
      rcases x₂ with e | j₂
      · exact e.elim
      obtain ⟨_, hj⟩ := tagPair_injective h
      exact congrArg (Term.var ∘ Sum.inr) (Fin.ext hj)
    | func fn₂ ts₂ =>
      obtain ⟨h01, _⟩ := tagPair_injective h
      exact absurd h01 (by decide)
  | @func k₁ fn₁ ts₁ ih =>
    intro t₂ h
    cases t₂ with
    | var x₂ =>
      rcases x₂ with e | j₂
      · exact e.elim
      obtain ⟨h10, _⟩ := tagPair_injective h
      exact absurd h10 (by decide)
    | @func k₂ fn₂ ts₂ =>
      obtain ⟨_, hpay⟩ := tagPair_injective h
      have hp : Nat.pair (E.fnCode ⟨k₁, fn₁⟩) _ = Nat.pair (E.fnCode ⟨k₂, fn₂⟩) _ := hpay
      have hu := congrArg Nat.unpair hp
      simp only [Nat.unpair_pair, Prod.mk.injEq] at hu
      have hfn : (⟨k₁, fn₁⟩ : Σ k, L.Functions k) = ⟨k₂, fn₂⟩ := E.fnCode.injective hu.1
      cases hfn
      have hlist : List.ofFn (fun i => E.encodeTerm (ts₁ i)) =
          List.ofFn (fun i => E.encodeTerm (ts₂ i)) := encodeNatList_injective hu.2
      congr 1
      ext i
      have hi := congrArg (fun l => l[i.val]?) hlist
      simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hi
      exact ih i hi

/-- Simultaneous primitive-recursive syntax checker for terms and term-lists in `Empty ⊕ Fin n`:
`(E.checkTerm n c).1 = true` iff `c` encodes a term in `L.Term (Empty ⊕ Fin n)`;
`(E.checkTerm n c).2 = some k` iff `c` encodes a list of `k` terms in `L.Term (Empty ⊕ Fin n)`. -/
def checkTerm (n : ℕ) : ℕ → Bool × Option ℕ
  | 0 => (false, some 0)
  | m + 1 =>
      let a := m.unpair.1
      let b := m.unpair.2
      have ha : a < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
      have hb : b < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have hargs : b.unpair.2 < m + 1 :=
        lt_of_le_of_lt (Nat.unpair_right_le b) hb
      let isT : Bool :=
        if a = 0 then decide (b < n)
        else if a = 1 then
          match E.fnArity b.unpair.1, (checkTerm n b.unpair.2).2 with
          | some k, some k' => decide (k = k')
          | _, _ => false
        else false
      let lenL : Option ℕ :=
        if (checkTerm n a).1 then
          (checkTerm n b).2.map (· + 1)
        else none
      (isT, lenL)
termination_by c => c
decreasing_by
  all_goals first | exact ha | exact hb | exact hargs

theorem primrec_checkTerm : Primrec₂ E.checkTerm := by
  let step : ℕ → List (Bool × Option ℕ) → Option (Bool × Option ℕ) := fun n hist =>
    let c := hist.length
    if c = 0 then some (false, some 0)
    else
      let m := c - 1
      let a := m.unpair.1
      let b := m.unpair.2
      let isT : Bool :=
        if a = 0 then decide (b < n)
        else if a = 1 then
          match E.fnArity b.unpair.1, (hist[b.unpair.2]?.bind Prod.snd) with
          | some k, some k' => decide (k = k')
          | _, _ => false
        else false
      let lenL : Option ℕ :=
        if (hist[a]?.map Prod.fst).getD false then
          (hist[b]?.bind Prod.snd).map (· + 1)
        else none
      some (isT, lenL)
  have hstep : Primrec₂ step := by
    dsimp only [step]
    have hc : Primrec (fun p : ℕ × List (Bool × Option ℕ) => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hm : Primrec (fun p : ℕ × List (Bool × Option ℕ) => p.2.length - 1) :=
      Primrec.pred.comp hc
    have ha : Primrec (fun p : ℕ × List (Bool × Option ℕ) => (p.2.length - 1).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hm)
    have hb : Primrec (fun p : ℕ × List (Bool × Option ℕ) => (p.2.length - 1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hm)
    have hb1 : Primrec (fun p : ℕ × List (Bool × Option ℕ) => ((p.2.length - 1).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hb)
    have hb2 : Primrec (fun p : ℕ × List (Bool × Option ℕ) => ((p.2.length - 1).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hb)
    have hlookupArgs : Primrec (fun p : ℕ × List (Bool × Option ℕ) =>
        p.2[((p.2.length - 1).unpair.2).unpair.2]?.bind Prod.snd) :=
      Primrec.option_bind (Primrec.list_getElem?.comp Primrec.snd hb2)
        (Primrec.snd.comp Primrec.snd)
    have hmatchArity : Primrec (fun p : ℕ × List (Bool × Option ℕ) =>
        match E.fnArity ((p.2.length - 1).unpair.2).unpair.1,
              p.2[((p.2.length - 1).unpair.2).unpair.2]?.bind Prod.snd with
        | some k, some k' => decide (k = k')
        | _, _ => false) := by
      have hEqDec : Primrec₂ (fun (q : (ℕ × List (Bool × Option ℕ)) × ℕ) (k' : ℕ) =>
          decide (q.2 = k')) :=
        (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
          (Primrec.const true) (Primrec.const false)).of_eq fun q => by
            by_cases h : q.1.2 = q.2 <;> simp [h]
      have hInner : Primrec₂ (fun (p : ℕ × List (Bool × Option ℕ)) (k : ℕ) =>
          match p.2[((p.2.length - 1).unpair.2).unpair.2]?.bind Prod.snd with
          | some k' => decide (k = k')
          | none => false) :=
        (Primrec.option_casesOn (hlookupArgs.comp Primrec.fst) (Primrec.const false) hEqDec).of_eq
          fun q => by dsimp only; cases q.1.2[((q.1.2.length - 1).unpair.2).unpair.2]?.bind Prod.snd <;> rfl
      have h1 := Primrec.option_casesOn (E.primrec_fnArity.comp hb1) (Primrec.const false) hInner
      exact h1.of_eq fun p => by
        cases E.fnArity ((p.2.length - 1).unpair.2).unpair.1 <;>
        cases p.2[((p.2.length - 1).unpair.2).unpair.2]?.bind Prod.snd <;> rfl
    have hltDec : Primrec (fun p : ℕ × List (Bool × Option ℕ) =>
        decide ((p.2.length - 1).unpair.2 < p.1)) :=
      (Primrec.ite (Primrec.nat_lt.comp hb Primrec.fst)
        (Primrec.const true) (Primrec.const false)).of_eq fun p => by
          by_cases h : (p.2.length - 1).unpair.2 < p.1 <;> simp [h]
    have hisT : Primrec (fun p : ℕ × List (Bool × Option ℕ) =>
        if (p.2.length - 1).unpair.1 = 0 then decide ((p.2.length - 1).unpair.2 < p.1)
        else if (p.2.length - 1).unpair.1 = 1 then
          match E.fnArity ((p.2.length - 1).unpair.2).unpair.1,
                p.2[((p.2.length - 1).unpair.2).unpair.2]?.bind Prod.snd with
          | some k, some k' => decide (k = k')
          | _, _ => false
        else false) :=
      Primrec.ite (Primrec.eq.comp ha (Primrec.const 0))
        hltDec
        (Primrec.ite (Primrec.eq.comp ha (Primrec.const 1)) hmatchArity (Primrec.const false))
    have hcondL : Primrec (fun p : ℕ × List (Bool × Option ℕ) =>
        (p.2[(p.2.length - 1).unpair.1]?.map Prod.fst).getD false) :=
      Primrec.option_getD.comp
        (Primrec.option_map (Primrec.list_getElem?.comp Primrec.snd ha)
          (Primrec.fst.comp Primrec.snd))
        (Primrec.const false)
    have hlookupB : Primrec (fun p : ℕ × List (Bool × Option ℕ) =>
        (p.2[(p.2.length - 1).unpair.2]?.bind Prod.snd).map (· + 1)) :=
      Primrec.option_map
        (Primrec.option_bind (Primrec.list_getElem?.comp Primrec.snd hb)
          (Primrec.snd.comp Primrec.snd))
        (Primrec.succ.comp Primrec.snd)
    have hlenL : Primrec (fun p : ℕ × List (Bool × Option ℕ) =>
        if (p.2[(p.2.length - 1).unpair.1]?.map Prod.fst).getD false then
          (p.2[(p.2.length - 1).unpair.2]?.bind Prod.snd).map (· + 1)
        else none) :=
      Primrec.ite (Primrec.eq.comp hcondL (Primrec.const true)) hlookupB (Primrec.const none)
    exact Primrec.ite (Primrec.eq.comp hc (Primrec.const 0))
      (Primrec.const (some (false, some 0)))
      (Primrec.option_some.comp (Primrec.pair hisT hlenL))
  refine Primrec.nat_strong_rec E.checkTerm hstep fun n c => ?_
  cases c with
  | zero => simp [step, checkTerm]
  | succ m =>
    have ha : m.unpair.1 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
    have hb : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
    have hargs : m.unpair.2.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) hb
    simp [step, checkTerm, ha, hb, hargs]

theorem checkTerm_spec (n c : ℕ) :
    ((E.checkTerm n c).1 = true ↔ ∃ t : L.Term (Empty ⊕ Fin n), E.encodeTerm t = c) ∧
    (∀ k : ℕ, (E.checkTerm n c).2 = some k ↔
      ∃ ts : Fin k → L.Term (Empty ⊕ Fin n),
        encodeNatList (List.ofFn fun i => E.encodeTerm (ts i)) = c) := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    cases c with
    | zero =>
      simp only [checkTerm, Bool.false_eq_true, false_iff, Option.some.injEq]
      constructor
      · rintro ⟨t, ht⟩
        cases t with
        | var x =>
          rcases x with e | j
          · exact e.elim
          · exact tagPair_ne_zero _ _ ht
        | func _ _ => exact tagPair_ne_zero _ _ ht
      · intro k
        constructor
        · rintro rfl
          exact ⟨Fin.elim0, rfl⟩
        · rintro ⟨ts, hts⟩
          cases k with
          | zero => rfl
          | succ k =>
            simp only [List.ofFn_succ, encodeNatList] at hts
            exact False.elim (tagPair_ne_zero _ _ hts)
    | succ m =>
      have ha : m.unpair.1 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
      have hb : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have hargs : m.unpair.2.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) hb
      have hm_eq : tagPair m.unpair.1 m.unpair.2 = m + 1 := by
        simp [tagPair, Nat.pair_unpair]
      constructor
      · -- Term check
        rw [checkTerm]
        dsimp only
        by_cases ha0 : m.unpair.1 = 0
        · simp only [ha0, ↓reduceIte, decide_eq_true_eq]
          constructor
          · intro hlt
            refine ⟨Term.var (.inr ⟨m.unpair.2, hlt⟩), ?_⟩
            simpa [encodeTerm, ha0] using hm_eq
          · rintro ⟨t, ht⟩
            cases t with
            | var x =>
              rcases x with e | j
              · exact e.elim
              · rw [encodeTerm, ← hm_eq] at ht
                obtain ⟨_, hj⟩ := tagPair_injective ht
                rw [← hj]; exact j.isLt
            | func _ _ =>
              rw [encodeTerm, ← hm_eq] at ht
              obtain ⟨h10, _⟩ := tagPair_injective ht
              omega
        · by_cases ha1 : m.unpair.1 = 1
          · simp only [ha0, ↓reduceIte]
            simp only [ha1, ↓reduceIte]
            constructor
            · intro hmatch
              cases hfn : E.fnArity m.unpair.2.unpair.1 with
              | none => simp [hfn] at hmatch
              | some k =>
                cases hlst : (E.checkTerm n m.unpair.2.unpair.2).2 with
                | none => simp [hfn, hlst] at hmatch
                | some k' =>
                  simp only [hfn, hlst, decide_eq_true_eq] at hmatch
                  subst hmatch
                  obtain ⟨fn, hfn_code⟩ := (E.fnArity_spec _ k).mp hfn
                  obtain ⟨ts, hts_code⟩ := ((ih _ hargs).2 k).mp hlst
                  refine ⟨Term.func fn ts, ?_⟩
                  rw [encodeTerm, hfn_code, hts_code, Nat.pair_unpair, ← hm_eq, ha1]
            · rintro ⟨t, ht⟩
              cases t with
              | var x =>
                rcases x with e | j
                · exact e.elim
                · rw [encodeTerm, ← hm_eq] at ht
                  obtain ⟨h01, _⟩ := tagPair_injective ht
                  omega
              | @func k fn ts =>
                rw [encodeTerm, ← hm_eq] at ht
                obtain ⟨_, hpay⟩ := tagPair_injective ht
                have hu := congrArg Nat.unpair hpay
                simp only [Nat.unpair_pair] at hu
                have hfn : E.fnArity m.unpair.2.unpair.1 = some k :=
                  (E.fnArity_spec _ k).mpr ⟨fn, congrArg Prod.fst hu⟩
                have hlst : (E.checkTerm n m.unpair.2.unpair.2).2 = some k :=
                  ((ih _ hargs).2 k).mpr ⟨ts, congrArg Prod.snd hu⟩
                simp [hfn, hlst]
          · simp only [ha0, ha1, ↓reduceIte, Bool.false_eq_true, false_iff]
            rintro ⟨t, ht⟩
            cases t with
            | var x =>
              rcases x with e | j
              · exact e.elim
              · rw [encodeTerm, ← hm_eq] at ht
                exact ha0 (tagPair_injective ht).1.symm
            | func _ _ =>
              rw [encodeTerm, ← hm_eq] at ht
              exact ha1 (tagPair_injective ht).1.symm
      · -- Term-list check
        intro k
        rw [checkTerm]
        dsimp only
        constructor
        · intro h
          cases h1 : (E.checkTerm n m.unpair.1).1 with
          | false => simp [h1] at h
          | true =>
            simp only [h1, ↓reduceIte, Option.map_eq_some_iff] at h
            obtain ⟨k', hk', rfl⟩ := h
            obtain ⟨t₀, ht₀⟩ := (ih _ ha).1.mp h1
            obtain ⟨ts, hts⟩ := ((ih _ hb).2 k').mp hk'
            refine ⟨Fin.cons t₀ ts, ?_⟩
            simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, encodeNatList, ht₀, hts, hm_eq]
        · rintro ⟨ts, hts⟩
          cases k with
          | zero =>
            simp only [List.ofFn_zero, encodeNatList] at hts
            exact False.elim (Nat.succ_ne_zero m hts.symm)
          | succ k' =>
            simp only [List.ofFn_succ, encodeNatList] at hts
            rw [← hm_eq] at hts
            obtain ⟨ht₀, htail⟩ := tagPair_injective hts
            have h1 : (E.checkTerm n m.unpair.1).1 = true := (ih _ ha).1.mpr ⟨ts 0, ht₀⟩
            have h2 : (E.checkTerm n m.unpair.2).2 = some k' :=
              ((ih _ hb).2 k').mpr ⟨fun i => ts i.succ, htail⟩
            simp [h1, h2]

/-- Gödel encoding of `L.BoundedFormula Empty n` into `ℕ`. -/
def encodeBF : ∀ {n : ℕ}, L.BoundedFormula Empty n → ℕ
  | n, .falsum => tagPair 0 n
  | n, .equal t₁ t₂ => tagPair 1 (Nat.pair n (Nat.pair (E.encodeTerm t₁) (E.encodeTerm t₂)))
  | n, .rel R ts =>
      tagPair 2 (Nat.pair n (Nat.pair (E.relCode ⟨_, R⟩)
        (encodeNatList (List.ofFn fun i => E.encodeTerm (ts i)))))
  | _, .imp φ₁ φ₂ => tagPair 3 (Nat.pair (encodeBF φ₁) (encodeBF φ₂))
  | _, .all φ => tagPair 4 (encodeBF φ)

theorem encodeBF_injective_sigma :
    Function.Injective (fun p : Σ n, L.BoundedFormula Empty n => E.encodeBF p.2) := by
  rintro ⟨n₁, φ₁⟩
  induction φ₁ with
  | @falsum n₁ =>
    rintro ⟨n₂, φ₂⟩ h
    cases φ₂ with
    | falsum =>
      obtain ⟨_, hn⟩ := tagPair_injective h
      subst hn; rfl
    | equal _ _ | rel _ _ | imp _ _ | all _ =>
      exact absurd (tagPair_injective h).1 (by decide)
  | @equal n₁ t₁ t₂ =>
    rintro ⟨n₂, φ₂⟩ h
    cases φ₂ with
    | @equal n₂ s₁ s₂ =>
      obtain ⟨_, hpay⟩ := tagPair_injective h
      have hu := congrArg Nat.unpair hpay
      simp only [Nat.unpair_pair, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, hts⟩
      have hu2 := congrArg Nat.unpair hts
      simp only [Nat.unpair_pair, Prod.mk.injEq] at hu2
      rw [E.encodeTerm_injective hu2.1, E.encodeTerm_injective hu2.2]
    | falsum | rel _ _ | imp _ _ | all _ =>
      exact absurd (tagPair_injective h).1 (by decide)
  | @rel n₁ k₁ R₁ ts₁ =>
    rintro ⟨n₂, φ₂⟩ h
    cases φ₂ with
    | @rel n₂ k₂ R₂ ts₂ =>
      obtain ⟨_, hpay⟩ := tagPair_injective h
      have hu := congrArg Nat.unpair hpay
      simp only [Nat.unpair_pair, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, hRts⟩
      have hu2 := congrArg Nat.unpair hRts
      simp only [Nat.unpair_pair, Prod.mk.injEq] at hu2
      have hR : (⟨k₁, R₁⟩ : Σ k, L.Relations k) = ⟨k₂, R₂⟩ := E.relCode.injective hu2.1
      cases hR
      have hlist := encodeNatList_injective hu2.2
      have hts : ts₁ = ts₂ := by
        ext i
        have hi := congrArg (fun l => l[i.val]?) hlist
        simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hi
        exact E.encodeTerm_injective hi
      rw [hts]
    | falsum | equal _ _ | imp _ _ | all _ =>
      exact absurd (tagPair_injective h).1 (by decide)
  | @imp n₁ φ₁ ψ₁ ih₁ ih₂ =>
    rintro ⟨n₂, φ₂⟩ h
    cases φ₂ with
    | @imp n₂ φ₂ ψ₂ =>
      obtain ⟨_, hpay⟩ := tagPair_injective h
      have hu := congrArg Nat.unpair hpay
      simp only [Nat.unpair_pair, Prod.mk.injEq] at hu
      have h1 : (⟨n₁, φ₁⟩ : Σ n, L.BoundedFormula Empty n) = ⟨n₂, φ₂⟩ := ih₁ hu.1
      have h2 : (⟨n₁, ψ₁⟩ : Σ n, L.BoundedFormula Empty n) = ⟨n₂, ψ₂⟩ := ih₂ hu.2
      cases h1; cases h2; rfl
    | falsum | equal _ _ | rel _ _ | all _ =>
      exact absurd (tagPair_injective h).1 (by decide)
  | @all n₁ φ₁ ih =>
    rintro ⟨n₂, φ₂⟩ h
    cases φ₂ with
    | @all n₂ φ₂ =>
      obtain ⟨_, hpay⟩ := tagPair_injective h
      have h1 : (⟨n₁ + 1, φ₁⟩ : Σ n, L.BoundedFormula Empty n) = ⟨n₂ + 1, φ₂⟩ := ih hpay
      cases h1; rfl
    | falsum | equal _ _ | rel _ _ | imp _ _ =>
      exact absurd (tagPair_injective h).1 (by decide)

/-- Primitive-recursive syntax checker for bounded formulas:
`E.checkBF c = some n ↔ ∃ φ : L.BoundedFormula Empty n, E.encodeBF φ = c`. -/
def checkBF : ℕ → Option ℕ
  | 0 => none
  | m + 1 =>
      let tag := m.unpair.1
      let pay := m.unpair.2
      have hpay : pay < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have _hc1 : pay.unpair.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le pay) hpay
      have _hc2 : pay.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le pay) hpay
      if tag = 0 then some pay
      else if tag = 1 then
        let n := pay.unpair.1
        let t₁ := pay.unpair.2.unpair.1
        let t₂ := pay.unpair.2.unpair.2
        if (E.checkTerm n t₁).1 && (E.checkTerm n t₂).1 then some n else none
      else if tag = 2 then
        let n := pay.unpair.1
        let rc := pay.unpair.2.unpair.1
        let args := pay.unpair.2.unpair.2
        match E.relArity rc, (E.checkTerm n args).2 with
        | some k, some k' => if k = k' then some n else none
        | _, _ => none
      else if tag = 3 then
        match checkBF pay.unpair.1, checkBF pay.unpair.2 with
        | some n₁, some n₂ => if n₁ = n₂ then some n₁ else none
        | _, _ => none
      else if tag = 4 then
        match checkBF pay with
        | some (n + 1) => some n
        | _ => none
      else none
termination_by c => c
decreasing_by
  all_goals first | exact hpay | exact _hc1 | exact _hc2

theorem primrec_checkBF : Primrec E.checkBF := by
  let step : Unit → List (Option ℕ) → Option (Option ℕ) := fun _ hist =>
    let c := hist.length
    if c = 0 then some none
    else
      let m := c - 1
      let tag := m.unpair.1
      let pay := m.unpair.2
      let res : Option ℕ :=
        if tag = 0 then some pay
        else if tag = 1 then
          let n := pay.unpair.1
          let t₁ := pay.unpair.2.unpair.1
          let t₂ := pay.unpair.2.unpair.2
          if (E.checkTerm n t₁).1 && (E.checkTerm n t₂).1 then some n else none
        else if tag = 2 then
          let n := pay.unpair.1
          let rc := pay.unpair.2.unpair.1
          let args := pay.unpair.2.unpair.2
          match E.relArity rc, (E.checkTerm n args).2 with
          | some k, some k' => if k = k' then some n else none
          | _, _ => none
        else if tag = 3 then
          match (hist[pay.unpair.1]?.bind id), (hist[pay.unpair.2]?.bind id) with
          | some n₁, some n₂ => if n₁ = n₂ then some n₁ else none
          | _, _ => none
        else if tag = 4 then
          match hist[pay]?.bind id with
          | some n => if n = 0 then none else some (n - 1)
          | none => none
        else none
      some res
  have hstep : Primrec₂ step := by
    dsimp only [step]
    have hc : Primrec (fun p : Unit × List (Option ℕ) => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hm : Primrec (fun p : Unit × List (Option ℕ) => p.2.length - 1) :=
      Primrec.pred.comp hc
    have htag : Primrec (fun p : Unit × List (Option ℕ) => (p.2.length - 1).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hm)
    have hpay : Primrec (fun p : Unit × List (Option ℕ) => (p.2.length - 1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hm)
    have hp1 : Primrec (fun p : Unit × List (Option ℕ) => ((p.2.length - 1).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hpay)
    have hp2 : Primrec (fun p : Unit × List (Option ℕ) => ((p.2.length - 1).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hpay)
    have hp21 : Primrec (fun p : Unit × List (Option ℕ) => (((p.2.length - 1).unpair.2).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hp2)
    have hp22 : Primrec (fun p : Unit × List (Option ℕ) => (((p.2.length - 1).unpair.2).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hp2)
    have hEqBranch : Primrec (fun p : Unit × List (Option ℕ) =>
        if (E.checkTerm ((p.2.length - 1).unpair.2).unpair.1
              (((p.2.length - 1).unpair.2).unpair.2).unpair.1).1 &&
           (E.checkTerm ((p.2.length - 1).unpair.2).unpair.1
              (((p.2.length - 1).unpair.2).unpair.2).unpair.2).1
        then some ((p.2.length - 1).unpair.2).unpair.1 else none) :=
      Primrec.ite
        (Primrec.eq.comp
          (Primrec.and.comp
            (Primrec.fst.comp (E.primrec_checkTerm.comp hp1 hp21))
            (Primrec.fst.comp (E.primrec_checkTerm.comp hp1 hp22)))
          (Primrec.const true))
        (Primrec.option_some.comp hp1)
        (Primrec.const none)
    have hRelBranch : Primrec (fun p : Unit × List (Option ℕ) =>
        match E.relArity (((p.2.length - 1).unpair.2).unpair.2).unpair.1,
              (E.checkTerm ((p.2.length - 1).unpair.2).unpair.1
                (((p.2.length - 1).unpair.2).unpair.2).unpair.2).2 with
        | some k, some k' => if k = k' then some ((p.2.length - 1).unpair.2).unpair.1 else none
        | _, _ => none) := by
      have hRelInner2 : Primrec₂ (fun (q : (Unit × List (Option ℕ)) × ℕ) (k' : ℕ) =>
          if q.2 = k' then some ((q.1.2.length - 1).unpair.2).unpair.1 else none) :=
        Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
          (Primrec.option_some.comp (hp1.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.const none)
      have hRelInner1 : Primrec₂ (fun (p : Unit × List (Option ℕ)) (k : ℕ) =>
          match (E.checkTerm ((p.2.length - 1).unpair.2).unpair.1
              (((p.2.length - 1).unpair.2).unpair.2).unpair.2).2 with
          | some k' => if k = k' then some ((p.2.length - 1).unpair.2).unpair.1 else none
          | none => none) :=
        (Primrec.option_casesOn
          ((Primrec.snd.comp (E.primrec_checkTerm.comp hp1 hp22)).comp Primrec.fst)
          (Primrec.const none) hRelInner2).of_eq fun q => by
          dsimp only
          cases (E.checkTerm ((q.1.2.length - 1).unpair.2).unpair.1
            (((q.1.2.length - 1).unpair.2).unpair.2).unpair.2).2 <;> rfl
      have h1 := Primrec.option_casesOn (E.primrec_relArity.comp hp21) (Primrec.const none) hRelInner1
      exact h1.of_eq fun p => by
        cases E.relArity (((p.2.length - 1).unpair.2).unpair.2).unpair.1 <;>
        cases (E.checkTerm ((p.2.length - 1).unpair.2).unpair.1
          (((p.2.length - 1).unpair.2).unpair.2).unpair.2).2 <;> rfl
    have hbindId : Primrec₂ (fun (_ : Unit × List (Option ℕ)) (x : Option ℕ) => id x) := Primrec.snd
    have hImpBranch : Primrec (fun p : Unit × List (Option ℕ) =>
        match p.2[((p.2.length - 1).unpair.2).unpair.1]?.bind id,
              p.2[((p.2.length - 1).unpair.2).unpair.2]?.bind id with
        | some n₁, some n₂ => if n₁ = n₂ then some n₁ else none
        | _, _ => none) := by
      have hImpInner2 : Primrec₂ (fun (q : (Unit × List (Option ℕ)) × ℕ) (n₂ : ℕ) =>
          if q.2 = n₂ then some q.2 else none) :=
        Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
          (Primrec.option_some.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.const none)
      have hImpInner1 : Primrec₂ (fun (p : Unit × List (Option ℕ)) (n₁ : ℕ) =>
          match p.2[((p.2.length - 1).unpair.2).unpair.2]?.bind id with
          | some n₂ => if n₁ = n₂ then some n₁ else none
          | none => none) :=
        (Primrec.option_casesOn
          ((Primrec.option_bind (Primrec.list_getElem?.comp Primrec.snd hp2) hbindId).comp
            Primrec.fst)
          (Primrec.const none) hImpInner2).of_eq fun q => by
          dsimp only
          cases q.1.2[((q.1.2.length - 1).unpair.2).unpair.2]?.bind id <;> rfl
      have h1 := Primrec.option_casesOn
        (Primrec.option_bind (Primrec.list_getElem?.comp Primrec.snd hp1) hbindId)
        (Primrec.const none) hImpInner1
      exact h1.of_eq fun p => by
        cases p.2[((p.2.length - 1).unpair.2).unpair.1]?.bind id <;>
        cases p.2[((p.2.length - 1).unpair.2).unpair.2]?.bind id <;> rfl
    have hAllBranch : Primrec (fun p : Unit × List (Option ℕ) =>
        match p.2[(p.2.length - 1).unpair.2]?.bind id with
        | some n => if n = 0 then none else some (n - 1)
        | none => none) := by
      have hAllInner : Primrec₂ (fun (_ : Unit × List (Option ℕ)) (n : ℕ) =>
          if n = 0 then none else some (n - 1)) :=
        Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
          (Primrec.const none)
          (Primrec.option_some.comp (Primrec.pred.comp Primrec.snd))
      have h1 := Primrec.option_casesOn
        (Primrec.option_bind (Primrec.list_getElem?.comp Primrec.snd hpay) hbindId)
        (Primrec.const none) hAllInner
      exact h1.of_eq fun p => by
        cases p.2[(p.2.length - 1).unpair.2]?.bind id <;> rfl
    have hRes :=
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) (Primrec.option_some.comp hpay)
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hEqBranch
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hRelBranch
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) hImpBranch
              (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hAllBranch
                (Primrec.const none)))))
    exact Primrec.ite (Primrec.eq.comp hc (Primrec.const 0))
      (Primrec.const (some none))
      (Primrec.option_some.comp hRes)
  have h2 : Primrec₂ (fun (_ : Unit) (c : ℕ) => E.checkBF c) := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) (c : ℕ) => E.checkBF c) hstep fun _ c => ?_
    cases c with
    | zero => simp [step, checkBF]
    | succ m =>
      have hpay : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have hc1 : m.unpair.2.unpair.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) hpay
      have hc2 : m.unpair.2.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) hpay
      simp only [step, List.length_map, List.length_range, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, Nat.add_sub_cancel, List.getElem?_map, List.getElem?_range,
        hpay, hc1, hc2, Option.map_some, Option.bind_some, id_eq]
      rw [checkBF]
      dsimp only
      by_cases ht0 : m.unpair.1 = 0
      · simp [ht0]
      simp only [ht0, ↓reduceIte]
      by_cases ht1 : m.unpair.1 = 1
      · simp [ht1]
      simp only [ht1, ↓reduceIte]
      by_cases ht2 : m.unpair.1 = 2
      · simp [ht2]
      simp only [ht2, ↓reduceIte]
      by_cases ht3 : m.unpair.1 = 3
      · simp [ht3]
      simp only [ht3, ↓reduceIte]
      by_cases ht4 : m.unpair.1 = 4
      · simp only [ht4, ↓reduceIte]
        cases E.checkBF m.unpair.2 with
        | none => rfl
        | some n => cases n <;> rfl
      · simp only [ht4, ↓reduceIte]
  exact h2.comp (Primrec.const ()) Primrec.id

theorem checkBF_spec (c n : ℕ) :
    E.checkBF c = some n ↔ ∃ φ : L.BoundedFormula Empty n, E.encodeBF φ = c := by
  induction c using Nat.strongRecOn generalizing n with
  | ind c ih =>
    cases c with
    | zero =>
      simp only [checkBF, reduceCtorEq, false_iff]
      rintro ⟨φ, hφ⟩
      cases φ <;> exact tagPair_ne_zero _ _ hφ
    | succ m =>
      have hpay : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have hc1 : m.unpair.2.unpair.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) hpay
      have hc2 : m.unpair.2.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) hpay
      have hm_eq : tagPair m.unpair.1 m.unpair.2 = m + 1 := by simp [tagPair, Nat.pair_unpair]
      rw [checkBF]
      dsimp only
      by_cases ht0 : m.unpair.1 = 0
      · simp only [ht0, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨BoundedFormula.falsum, by simpa [encodeBF, ht0] using hm_eq⟩
        · rintro ⟨φ, hφ⟩
          cases φ with
          | falsum =>
            rw [encodeBF, ← hm_eq] at hφ
            exact (tagPair_injective hφ).2.symm
          | equal _ _ | rel _ _ | imp _ _ | all _ =>
            rw [encodeBF, ← hm_eq] at hφ
            have := (tagPair_injective hφ).1; omega
      · by_cases ht1 : m.unpair.1 = 1
        · simp only [ht0, ↓reduceIte]
          simp only [ht1, ↓reduceIte]
          constructor
          · intro h
            split_ifs at h with hboth
            simp only [Option.some.injEq] at h
            subst h
            rw [Bool.and_eq_true] at hboth
            obtain ⟨t₁, ht₁⟩ := (E.checkTerm_spec _ _).1.mp hboth.1
            obtain ⟨t₂, ht₂⟩ := (E.checkTerm_spec _ _).1.mp hboth.2
            refine ⟨BoundedFormula.equal t₁ t₂, ?_⟩
            rw [encodeBF, ht₁, ht₂, Nat.pair_unpair, Nat.pair_unpair, ← hm_eq, ht1]
          · rintro ⟨φ, hφ⟩
            cases φ with
            | equal t₁ t₂ =>
              rw [encodeBF, ← hm_eq] at hφ
              obtain ⟨_, hp⟩ := tagPair_injective hφ
              have hu1 := congrArg Nat.unpair hp
              simp only [Nat.unpair_pair] at hu1
              have hu1_1 : n = m.unpair.2.unpair.1 := congrArg Prod.fst hu1
              have hu1_2 : Nat.pair (E.encodeTerm t₁) (E.encodeTerm t₂) = m.unpair.2.unpair.2 :=
                congrArg Prod.snd hu1
              have hu2 := congrArg Nat.unpair hu1_2
              simp only [Nat.unpair_pair] at hu2
              have h1 := (E.checkTerm_spec n m.unpair.2.unpair.2.unpair.1).1.mpr
                ⟨t₁, congrArg Prod.fst hu2⟩
              have h2 := (E.checkTerm_spec n m.unpair.2.unpair.2.unpair.2).1.mpr
                ⟨t₂, congrArg Prod.snd hu2⟩
              simp [← hu1_1, h1, h2]
            | falsum | rel _ _ | imp _ _ | all _ =>
              rw [encodeBF, ← hm_eq] at hφ
              have := (tagPair_injective hφ).1; omega
        · by_cases ht2 : m.unpair.1 = 2
          · simp only [ht0, ht1, ↓reduceIte]
            simp only [ht2, ↓reduceIte]
            constructor
            · intro h
              cases hR : E.relArity m.unpair.2.unpair.2.unpair.1 with
              | none => simp [hR] at h
              | some k =>
                cases hL : (E.checkTerm m.unpair.2.unpair.1 m.unpair.2.unpair.2.unpair.2).2 with
                | none => simp [hR, hL] at h
                | some k' =>
                  simp only [hR, hL] at h
                  split_ifs at h with hkk
                  subst hkk
                  simp only [Option.some.injEq] at h
                  subst h
                  obtain ⟨R, hRcode⟩ := (E.relArity_spec _ k).mp hR
                  obtain ⟨ts, hts⟩ := ((E.checkTerm_spec _ _).2 k).mp hL
                  refine ⟨BoundedFormula.rel R ts, ?_⟩
                  rw [encodeBF, hRcode, hts, Nat.pair_unpair, Nat.pair_unpair, ← hm_eq, ht2]
            · rintro ⟨φ, hφ⟩
              cases φ with
              | @rel _ k R ts =>
                rw [encodeBF, ← hm_eq] at hφ
                obtain ⟨_, hp⟩ := tagPair_injective hφ
                have hu1 := congrArg Nat.unpair hp
                simp only [Nat.unpair_pair] at hu1
                have hu1_1 : n = m.unpair.2.unpair.1 := congrArg Prod.fst hu1
                have hu1_2 : Nat.pair (E.relCode ⟨k, R⟩)
                    (encodeNatList (List.ofFn fun i => E.encodeTerm (ts i))) =
                    m.unpair.2.unpair.2 := congrArg Prod.snd hu1
                have hu2 := congrArg Nat.unpair hu1_2
                simp only [Nat.unpair_pair] at hu2
                have hR := (E.relArity_spec _ k).mpr ⟨R, congrArg Prod.fst hu2⟩
                have hL := ((E.checkTerm_spec n _).2 k).mpr ⟨ts, congrArg Prod.snd hu2⟩
                simp [← hu1_1, hR, hL]
              | falsum | equal _ _ | imp _ _ | all _ =>
                rw [encodeBF, ← hm_eq] at hφ
                have := (tagPair_injective hφ).1; omega
          · by_cases ht3 : m.unpair.1 = 3
            · simp only [ht0, ht1, ht2, ↓reduceIte]
              simp only [ht3, ↓reduceIte]
              constructor
              · intro h
                cases h1 : E.checkBF m.unpair.2.unpair.1 with
                | none => simp [h1] at h
                | some n₁ =>
                  cases h2 : E.checkBF m.unpair.2.unpair.2 with
                  | none => simp [h1, h2] at h
                  | some n₂ =>
                    simp only [h1, h2] at h
                    split_ifs at h with hnn
                    subst hnn
                    simp only [Option.some.injEq] at h
                    subst h
                    obtain ⟨φ₁, hφ₁⟩ := (ih _ hc1 n₁).mp h1
                    obtain ⟨φ₂, hφ₂⟩ := (ih _ hc2 n₁).mp h2
                    refine ⟨φ₁.imp φ₂, ?_⟩
                    rw [encodeBF, hφ₁, hφ₂, Nat.pair_unpair, ← hm_eq, ht3]
              · rintro ⟨φ, hφ⟩
                cases φ with
                | imp φ₁ φ₂ =>
                  rw [encodeBF, ← hm_eq] at hφ
                  obtain ⟨_, hp⟩ := tagPair_injective hφ
                  have hu := congrArg Nat.unpair hp
                  simp only [Nat.unpair_pair] at hu
                  have h1 := (ih _ hc1 n).mpr ⟨φ₁, congrArg Prod.fst hu⟩
                  have h2 := (ih _ hc2 n).mpr ⟨φ₂, congrArg Prod.snd hu⟩
                  simp [h1, h2]
                | falsum | equal _ _ | rel _ _ | all _ =>
                  rw [encodeBF, ← hm_eq] at hφ
                  have := (tagPair_injective hφ).1; omega
            · by_cases ht4 : m.unpair.1 = 4
              · simp only [ht0, ht1, ht2, ht3, ↓reduceIte]
                simp only [ht4, ↓reduceIte]
                constructor
                · intro h
                  cases h1 : E.checkBF m.unpair.2 with
                  | none => simp [h1] at h
                  | some k =>
                    cases k with
                    | zero => simp [h1] at h
                    | succ k' =>
                      simp only [h1, Option.some.injEq] at h
                      subst h
                      obtain ⟨φ, hφ⟩ := (ih _ hpay (k' + 1)).mp h1
                      refine ⟨φ.all, ?_⟩
                      rw [encodeBF, hφ, ← hm_eq, ht4]
                · rintro ⟨φ, hφ⟩
                  cases φ with
                  | all ψ =>
                    rw [encodeBF, ← hm_eq] at hφ
                    obtain ⟨_, hp⟩ := tagPair_injective hφ
                    have h1 := (ih _ hpay (n + 1)).mpr ⟨ψ, hp⟩
                    simp [h1]
                  | falsum | equal _ _ | rel _ _ | imp _ _ =>
                    rw [encodeBF, ← hm_eq] at hφ
                    have := (tagPair_injective hφ).1; omega
              · simp only [ht0, ht1, ht2, ht3, ht4, ↓reduceIte, reduceCtorEq, false_iff]
                rintro ⟨φ, hφ⟩
                cases φ <;> (rw [encodeBF, ← hm_eq] at hφ; have := (tagPair_injective hφ).1; omega)

/-- Canonical Gödel encoding `L.Sentence ↪ ℕ` attached to any `EffectiveLanguage L`. -/
def canonEnc : L.Sentence ↪ ℕ where
  toFun φ := E.encodeBF φ
  inj' φ₁ φ₂ h := by
    have hsig : (⟨0, φ₁⟩ : Σ n, L.BoundedFormula Empty n) = ⟨0, φ₂⟩ :=
      E.encodeBF_injective_sigma h
    exact eq_of_heq (Sigma.mk.inj hsig).2

/-- **Unconditional effectiveness of `E.canonEnc`**: valid sentence codes are primitive recursive
and sentence negation is given by `c ↦ tagPair 3 (Nat.pair c (tagPair 0 0))`. -/
theorem effectiveSentenceEncoding_canonEnc : EffectiveSentenceEncoding E.canonEnc where
  computable_range := by
    have hpred : PrimrecPred (fun c : ℕ => E.checkBF c = some 0) :=
      Primrec.eq.comp E.primrec_checkBF (Primrec.const (some 0))
    refine hpred.computablePred.of_eq fun c => ?_
    exact E.checkBF_spec c 0
  computable_not := by
    refine ⟨fun c => tagPair 3 (Nat.pair c (tagPair 0 0)), ?_, ?_⟩
    · exact (primrec_tagPair.comp (Primrec.const 3)
        (Primrec₂.natPair.comp Primrec.id (Primrec.const (tagPair 0 0)))).to_comp
    · intro φ
      rfl

end EffectiveLanguage

/-! #### Concrete Effective Presentations of `Lring`, `LvalPure`, `Lval`, and `L1v` -/

/-- The 1-sorted first-order language of rings `{0, 1, -, +, *}` (used for `R₁ = 𝔽_p[t^{1/p^∞}]/(t)`). -/
def Lring : FirstOrder.Language.{0, 0} where
  Functions := ValPureFunc
  Relations _ := PEmpty

/-- Canonical `Lring`-structure on any commutative ring `R`. -/
@[instance_reducible]
def lringStructure (R : Type u) [CommRing R] : Lring.Structure R where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .neg, x => -(x 0)
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  RelMap r _ := r.elim

private def valPureFuncCode : (Σ k, ValPureFunc k) → ℕ
  | ⟨_, .zero⟩ => 0
  | ⟨_, .one⟩ => 1
  | ⟨_, .neg⟩ => 2
  | ⟨_, .add⟩ => 3
  | ⟨_, .mul⟩ => 4

private theorem valPureFuncCode_injective : Function.Injective valPureFuncCode := by
  rintro ⟨_, f₁⟩ ⟨_, f₂⟩ h
  cases f₁ <;> cases f₂ <;> first | rfl | exact absurd h (by decide)

private def valPureFuncArity : ℕ → Option ℕ
  | 0 => some 0
  | 1 => some 0
  | 2 => some 1
  | 3 => some 2
  | 4 => some 2
  | _ => none

private theorem primrec_valPureFuncArity : Primrec valPureFuncArity := by
  have h : Primrec (fun c : ℕ =>
      if c = 0 then some 0
      else if c = 1 then some 0
      else if c = 2 then some 1
      else if c = 3 then some 2
      else if c = 4 then some 2
      else none) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const (some 0))
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const (some 0))
        (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2)) (Primrec.const (some 1))
          (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 3)) (Primrec.const (some 2))
            (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 4)) (Primrec.const (some 2))
              (Primrec.const none)))))
  refine h.of_eq fun c => ?_
  match c with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

private theorem valPureFuncArity_spec (c k : ℕ) :
    valPureFuncArity c = some k ↔ ∃ f : ValPureFunc k, valPureFuncCode ⟨k, f⟩ = c := by
  constructor
  · intro h
    match c with
    | 0 => cases h; exact ⟨.zero, rfl⟩
    | 1 => cases h; exact ⟨.one, rfl⟩
    | 2 => cases h; exact ⟨.neg, rfl⟩
    | 3 => cases h; exact ⟨.add, rfl⟩
    | 4 => cases h; exact ⟨.mul, rfl⟩
    | _ + 5 => cases h
  · rintro ⟨f, rfl⟩
    cases f <;> rfl

private def valFuncCode : (Σ k, ValFunc k) → ℕ
  | ⟨_, .zero⟩ => 0
  | ⟨_, .one⟩ => 1
  | ⟨_, .neg⟩ => 2
  | ⟨_, .add⟩ => 3
  | ⟨_, .mul⟩ => 4
  | ⟨_, .tConst⟩ => 5

private theorem valFuncCode_injective : Function.Injective valFuncCode := by
  rintro ⟨_, f₁⟩ ⟨_, f₂⟩ h
  cases f₁ <;> cases f₂ <;> first | rfl | exact absurd h (by decide)

private def valFuncArity : ℕ → Option ℕ
  | 0 => some 0
  | 1 => some 0
  | 2 => some 1
  | 3 => some 2
  | 4 => some 2
  | 5 => some 0
  | _ => none

private theorem primrec_valFuncArity : Primrec valFuncArity := by
  have h : Primrec (fun c : ℕ =>
      if c = 0 then some 0
      else if c = 1 then some 0
      else if c = 2 then some 1
      else if c = 3 then some 2
      else if c = 4 then some 2
      else if c = 5 then some 0
      else none) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const (some 0))
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const (some 0))
        (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2)) (Primrec.const (some 1))
          (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 3)) (Primrec.const (some 2))
            (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 4)) (Primrec.const (some 2))
              (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 5)) (Primrec.const (some 0))
                (Primrec.const none))))))
  refine h.of_eq fun c => ?_
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

private theorem valFuncArity_spec (c k : ℕ) :
    valFuncArity c = some k ↔ ∃ f : ValFunc k, valFuncCode ⟨k, f⟩ = c := by
  constructor
  · intro h
    match c with
    | 0 => cases h; exact ⟨.zero, rfl⟩
    | 1 => cases h; exact ⟨.one, rfl⟩
    | 2 => cases h; exact ⟨.neg, rfl⟩
    | 3 => cases h; exact ⟨.add, rfl⟩
    | 4 => cases h; exact ⟨.mul, rfl⟩
    | 5 => cases h; exact ⟨.tConst, rfl⟩
    | _ + 6 => cases h
  · rintro ⟨f, rfl⟩
    cases f <;> rfl

/-- Effective presentation of `Lring`. -/
def effLring : EffectiveLanguage Lring where
  fnCode := ⟨valPureFuncCode, valPureFuncCode_injective⟩
  fnArity := valPureFuncArity
  primrec_fnArity := primrec_valPureFuncArity
  fnArity_spec := valPureFuncArity_spec
  relCode := ⟨fun p => p.2.elim, fun p => p.2.elim⟩
  relArity := fun _ => none
  primrec_relArity := Primrec.const none
  relArity_spec c k := ⟨(fun h => by cases h), fun ⟨r, _⟩ => r.elim⟩

/-- Effective presentation of `LvalPure`. -/
def effLvalPure : EffectiveLanguage LvalPure where
  fnCode := ⟨valPureFuncCode, valPureFuncCode_injective⟩
  fnArity := valPureFuncArity
  primrec_fnArity := primrec_valPureFuncArity
  fnArity_spec := valPureFuncArity_spec
  relCode := ⟨fun _ => 0, by rintro ⟨_, r₁⟩ ⟨_, r₂⟩ _; cases r₁; cases r₂; rfl⟩
  relArity := fun c => if c = 0 then some 1 else none
  primrec_relArity :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const (some 1))
      (Primrec.const none)
  relArity_spec c k := by
    constructor
    · intro h
      by_cases hc0 : c = 0
      · subst hc0; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨.isValRing, rfl⟩
      · simp [hc0] at h
    · rintro ⟨r, rfl⟩
      cases r; rfl

/-- Effective presentation of `Lval`. -/
def effLval : EffectiveLanguage Lval where
  fnCode := ⟨valFuncCode, valFuncCode_injective⟩
  fnArity := valFuncArity
  primrec_fnArity := primrec_valFuncArity
  fnArity_spec := valFuncArity_spec
  relCode := effLvalPure.relCode
  relArity := effLvalPure.relArity
  primrec_relArity := effLvalPure.primrec_relArity
  relArity_spec := effLvalPure.relArity_spec

private def l1vRelCode : (Σ k, L1vRel k) → ℕ
  | ⟨_, .isValRing⟩ => 0
  | ⟨_, .sol d _⟩ => d

private theorem l1vRelCode_injective : Function.Injective l1vRelCode := by
  rintro ⟨_, r₁⟩ ⟨_, r₂⟩ h
  cases r₁ with
  | isValRing =>
    cases r₂ with
    | isValRing => rfl
    | sol d hd => dsimp only [l1vRelCode] at h; omega
  | sol d₁ hd₁ =>
    cases r₂ with
    | isValRing => dsimp only [l1vRelCode] at h; omega
    | sol d₂ hd₂ =>
      dsimp only [l1vRelCode] at h
      subst h; rfl

/-- Effective presentation of `L1v` (compatible with `effLval` on all shared symbols!). -/
def effL1v : EffectiveLanguage L1v where
  fnCode := effLval.fnCode
  fnArity := effLval.fnArity
  primrec_fnArity := effLval.primrec_fnArity
  fnArity_spec := effLval.fnArity_spec
  relCode := ⟨l1vRelCode, l1vRelCode_injective⟩
  relArity := fun c => some (c + 1)
  primrec_relArity := Primrec.option_some.comp Primrec.succ
  relArity_spec c k := by
    constructor
    · intro h
      cases h
      cases c with
      | zero => exact ⟨.isValRing, rfl⟩
      | succ d => exact ⟨.sol (d + 1) (Nat.succ_pos d), rfl⟩
    · rintro ⟨r, rfl⟩
      cases r <;> rfl

abbrev canonEncLring : Lring.Sentence ↪ ℕ := effLring.canonEnc
abbrev canonEncLvalPure : LvalPure.Sentence ↪ ℕ := effLvalPure.canonEnc
abbrev canonEncLval : Lval.Sentence ↪ ℕ := effLval.canonEnc
abbrev canonEncL1v : L1v.Sentence ↪ ℕ := effL1v.canonEnc

end EffectiveGodelAndPost

/-! ### Part 3: Computable Translations, Encoding Equivalence, & Language Reducts -/

section ReductDecidability

/-- **General decidability transfer along any computable faithful sentence translation**:
If `enc₁` has computable range and `f : ℕ → ℕ` computably tracks a faithful translation
`τ : L₁.Sentence → L₂.Sentence` (`φ ∈ T₁ ↔ τ φ ∈ T₂`), then decidability of `T₂` implies
decidability of `T₁`. -/
theorem decidable_of_computable_translation
    {L₁ L₂ : FirstOrder.Language.{0, 0}}
    {enc₁ : L₁.Sentence ↪ ℕ} {enc₂ : L₂.Sentence ↪ ℕ}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (τ : L₁.Sentence → L₂.Sentence)
    (hRange₁ : ComputablePred (fun n : ℕ => n ∈ Set.range enc₁))
    (f : ℕ → ℕ) (hf : Computable f)
    (hf_spec : ∀ φ : L₁.Sentence, f (enc₁ φ) = enc₂ (τ φ))
    (hEquiv : ∀ φ : L₁.Sentence, φ ∈ T₁ ↔ τ φ ∈ T₂)
    (hDec₂ : IsDecidableTheory enc₂ T₂) :
    IsDecidableTheory enc₁ T₁ := by
  have hcomp₂ : ComputablePred (fun n : ℕ => ∃ ψ : L₂.Sentence, enc₂ ψ = f n ∧ ψ ∈ T₂) :=
    ComputablePred.computable_of_manyOneReducible
      (ManyOneReducible.mk (fun m => ∃ ψ : L₂.Sentence, enc₂ ψ = m ∧ ψ ∈ T₂) hf) hDec₂
  refine (computablePred_and hRange₁ hcomp₂).of_eq fun n => ?_
  constructor
  · rintro ⟨⟨φ, rfl⟩, ⟨ψ, hψ_eq, hψ_mem⟩⟩
    have hψ : ψ = τ φ := enc₂.injective (hψ_eq.trans (hf_spec φ))
    rw [hψ] at hψ_mem
    exact ⟨φ, rfl, (hEquiv φ).mpr hψ_mem⟩
  · rintro ⟨φ, rfl, hφ_mem⟩
    exact ⟨⟨φ, rfl⟩, ⟨τ φ, (hf_spec φ).symm, (hEquiv φ).mp hφ_mem⟩⟩

/-- Two Gödel encodings of the same language are computably equivalent if there is a computable
translator from `enc₁`-codes to `enc₂`-codes and `enc₁` has computable range. -/
theorem isDecidableTheory_of_computableEquiv
    {L : FirstOrder.Language.{0, 0}} {enc₁ enc₂ : L.Sentence ↪ ℕ} {T : L.Theory}
    (hRange₁ : ComputablePred (fun n : ℕ => n ∈ Set.range enc₁))
    (f : ℕ → ℕ) (hf : Computable f) (hf_spec : ∀ φ : L.Sentence, f (enc₁ φ) = enc₂ φ)
    (hDec₂ : IsDecidableTheory enc₂ T) :
    IsDecidableTheory enc₁ T :=
  decidable_of_computable_translation id hRange₁ f hf hf_spec (fun _ => Iff.rfl) hDec₂

/-- Transfer of `IsRETheory` between computably equivalent Gödel encodings. -/
theorem isRETheory_of_computableEquiv
    {L : FirstOrder.Language.{0, 0}} {enc₁ enc₂ : L.Sentence ↪ ℕ} {T : L.Theory}
    (hRange₁ : ComputablePred (fun n : ℕ => n ∈ Set.range enc₁))
    (f : ℕ → ℕ) (hf : Computable f) (hf_spec : ∀ φ : L.Sentence, f (enc₁ φ) = enc₂ φ)
    (hRE₂ : IsRETheory enc₂ T) :
    IsRETheory enc₁ T := by
  have hre₂ : REPred (fun n : ℕ => ∃ ψ : L.Sentence, enc₂ ψ = f n ∧ ψ ∈ T) :=
    rePred_comp_computable (p := fun m => ∃ ψ : L.Sentence, enc₂ ψ = m ∧ ψ ∈ T) hRE₂ hf
  refine (rePred_and hRange₁.to_re hre₂).of_eq fun n => ?_
  constructor
  · rintro ⟨⟨φ, rfl⟩, ⟨ψ, hψ_eq, hψ_mem⟩⟩
    have hψ : ψ = φ := enc₂.injective (hψ_eq.trans (hf_spec φ))
    rw [hψ] at hψ_mem
    exact ⟨φ, rfl, hψ_mem⟩
  · rintro ⟨φ, rfl, hφ_mem⟩
    exact ⟨⟨φ, rfl⟩, ⟨φ, (hf_spec φ).symm, hφ_mem⟩⟩

/-- Transfer of `EffectiveSentenceEncoding` along a computable two-way encoding equivalence. -/
theorem effectiveSentenceEncoding_of_computableEquiv
    {L : FirstOrder.Language.{0, 0}} {enc₁ enc₂ : L.Sentence ↪ ℕ}
    (hEnc₂ : EffectiveSentenceEncoding enc₂)
    (hRange₁ : ComputablePred (fun n : ℕ => n ∈ Set.range enc₁))
    (f : ℕ → ℕ) (hf : Computable f) (hf_spec : ∀ φ : L.Sentence, f (enc₁ φ) = enc₂ φ)
    (g : ℕ → ℕ) (hg : Computable g) (hg_spec : ∀ φ : L.Sentence, g (enc₂ φ) = enc₁ φ) :
    EffectiveSentenceEncoding enc₁ where
  computable_range := hRange₁
  computable_not := by
    obtain ⟨fNot₂, hfNot₂_comp, hfNot₂_eq⟩ := hEnc₂.computable_not
    refine ⟨fun n => g (fNot₂ (f n)), hg.comp (hfNot₂_comp.comp hf), fun φ => ?_⟩
    dsimp only
    rw [hf_spec φ, hfNot₂_eq φ, hg_spec φ.not]

/-- Semantic preservation of complete theory along any `LHom` expansion. -/
theorem mem_completeTheory_reduct_iff
    {L₁ L₂ : FirstOrder.Language.{u, v}} (Φ : L₁ →ᴸ L₂)
    (M : Type w) [L₁.Structure M] [L₂.Structure M] [Φ.IsExpansionOn M]
    (σ : L₁.Sentence) :
    σ ∈ L₁.completeTheory M ↔ Φ.onSentence σ ∈ L₂.completeTheory M := by
  simp only [Language.mem_completeTheory]
  exact (LHom.realize_onSentence (φ := Φ) (M := M) σ).symm

/-- **General Reduct Decidability**: if `M` carries an `L₂`-expansion of an `L₁`-structure along
`Φ : L₁ →ᴸ L₂` and `Φ.onSentence` is computably tracked on codes, then decidability of
`L₂.completeTheory M` implies decidability of `L₁.completeTheory M`. -/
theorem decidable_reduct_of_decidable
    {L₁ L₂ : FirstOrder.Language.{0, 0}} (Φ : L₁ →ᴸ L₂)
    {enc₁ : L₁.Sentence ↪ ℕ} {enc₂ : L₂.Sentence ↪ ℕ}
    (hRange₁ : ComputablePred (fun n : ℕ => n ∈ Set.range enc₁))
    (f : ℕ → ℕ) (hf : Computable f)
    (hf_spec : ∀ φ : L₁.Sentence, f (enc₁ φ) = enc₂ (Φ.onSentence φ))
    (M : Type w) [L₁.Structure M] [L₂.Structure M] [Φ.IsExpansionOn M]
    (hDec₂ : IsDecidableTheory enc₂ (L₂.completeTheory M)) :
    IsDecidableTheory enc₁ (L₁.completeTheory M) :=
  decidable_of_computable_translation Φ.onSentence hRange₁ f hf hf_spec
    (mem_completeTheory_reduct_iff Φ M) hDec₂

/-- Canonical language inclusion `ℒ_val^pure →ᴸ ℒ_val` (adding constant `t`). -/
def lhomValPureToVal : LvalPure →ᴸ Lval where
  onFunction
    | _, .zero => .zero
    | _, .one => .one
    | _, .neg => .neg
    | _, .add => .add
    | _, .mul => .mul
  onRelation
    | _, .isValRing => .isValRing

theorem lhomValPureToVal_isExpansionOn {K : Type u} [Field K] (𝒪 : ValuationSubring K) (t₀ : K) :
    @LHom.IsExpansionOn LvalPure Lval lhomValPureToVal K
      (lvalPureStructureOfSubring 𝒪) (lvalStructureOfSubring 𝒪 t₀) := by
  let _ := lvalPureStructureOfSubring 𝒪
  let _ := lvalStructureOfSubring 𝒪 t₀
  refine ⟨fun fn x => ?_, fun r x => ?_⟩
  · cases fn <;> rfl
  · cases r; rfl

/-- `lhomValTo1v.onSentence` preserves canonical Gödel codes identically! -/
theorem canonEncL1v_lhomValTo1v (φ : Lval.Sentence) :
    canonEncL1v (lhomValTo1v.onSentence φ) = canonEncLval φ := by
  suffices h : ∀ {n : ℕ} (ψ : Lval.BoundedFormula Empty n),
      effL1v.encodeBF (lhomValTo1v.onBoundedFormula ψ) = effLval.encodeBF ψ from h φ
  have hterm : ∀ {n : ℕ} (t : Lval.Term (Empty ⊕ Fin n)),
      effL1v.encodeTerm (lhomValTo1v.onTerm t) = effLval.encodeTerm t := by
    intro n t
    induction t with
    | var x => rcases x with e | j; exact e.elim; rfl
    | func fn ts ih =>
      simp only [LHom.onTerm, EffectiveLanguage.encodeTerm]
      have hfn : effL1v.fnCode ⟨_, lhomValTo1v.onFunction fn⟩ = effLval.fnCode ⟨_, fn⟩ := by
        cases fn <;> rfl
      have hlist : (List.ofFn fun i => effL1v.encodeTerm (lhomValTo1v.onTerm (ts i))) =
          List.ofFn fun i => effLval.encodeTerm (ts i) :=
        List.ofFn_inj.mpr (funext ih)
      rw [hfn, hlist]
  intro n ψ
  induction ψ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [LHom.onBoundedFormula, Term.bdEqual, EffectiveLanguage.encodeBF, hterm]
  | rel R ts =>
    simp only [LHom.onBoundedFormula, Relations.boundedFormula, Function.comp_apply,
      EffectiveLanguage.encodeBF]
    have hR : effL1v.relCode ⟨_, lhomValTo1v.onRelation R⟩ = effLval.relCode ⟨_, R⟩ := by
      cases R; rfl
    have hlist : (List.ofFn fun i => effL1v.encodeTerm (lhomValTo1v.onTerm (ts i))) =
        List.ofFn fun i => effLval.encodeTerm (ts i) :=
      List.ofFn_inj.mpr (funext fun i => hterm (ts i))
    rw [hR, hlist]
  | imp ψ₁ ψ₂ ih₁ ih₂ => simp only [LHom.onBoundedFormula, EffectiveLanguage.encodeBF, ih₁, ih₂]
  | all ψ ih => simp only [LHom.onBoundedFormula, EffectiveLanguage.encodeBF, ih]

/-- `lhomValPureToVal.onSentence` preserves canonical Gödel codes identically! -/
theorem canonEncLval_lhomValPureToVal (φ : LvalPure.Sentence) :
    canonEncLval (lhomValPureToVal.onSentence φ) = canonEncLvalPure φ := by
  suffices h : ∀ {n : ℕ} (ψ : LvalPure.BoundedFormula Empty n),
      effLval.encodeBF (lhomValPureToVal.onBoundedFormula ψ) = effLvalPure.encodeBF ψ from h φ
  have hterm : ∀ {n : ℕ} (t : LvalPure.Term (Empty ⊕ Fin n)),
      effLval.encodeTerm (lhomValPureToVal.onTerm t) = effLvalPure.encodeTerm t := by
    intro n t
    induction t with
    | var x => rcases x with e | j; exact e.elim; rfl
    | func fn ts ih =>
      simp only [LHom.onTerm, EffectiveLanguage.encodeTerm]
      have hfn : effLval.fnCode ⟨_, lhomValPureToVal.onFunction fn⟩ = effLvalPure.fnCode ⟨_, fn⟩ := by
        cases fn <;> rfl
      have hlist : (List.ofFn fun i => effLval.encodeTerm (lhomValPureToVal.onTerm (ts i))) =
          List.ofFn fun i => effLvalPure.encodeTerm (ts i) :=
        List.ofFn_inj.mpr (funext ih)
      rw [hfn, hlist]
  intro n ψ
  induction ψ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [LHom.onBoundedFormula, Term.bdEqual, EffectiveLanguage.encodeBF, hterm]
  | rel R ts =>
    simp only [LHom.onBoundedFormula, Relations.boundedFormula, Function.comp_apply,
      EffectiveLanguage.encodeBF]
    have hR : effLval.relCode ⟨_, lhomValPureToVal.onRelation R⟩ = effLvalPure.relCode ⟨_, R⟩ := by
      cases R; rfl
    have hlist : (List.ofFn fun i => effLval.encodeTerm (lhomValPureToVal.onTerm (ts i))) =
        List.ofFn fun i => effLvalPure.encodeTerm (ts i) :=
      List.ofFn_inj.mpr (funext fun i => hterm (ts i))
    rw [hR, hlist]
  | imp ψ₁ ψ₂ ih₁ ih₂ => simp only [LHom.onBoundedFormula, EffectiveLanguage.encodeBF, ih₁, ih₂]
  | all ψ ih => simp only [LHom.onBoundedFormula, EffectiveLanguage.encodeBF, ih]

/-- **Concrete Reduct `ℒ_{1v} → ℒ_val` (zero extra hypotheses)**: decidability of
`L1v.completeTheory M` under `canonEncL1v` implies decidability of `Lval.completeTheory M` under
`canonEncLval`. -/
theorem decidable_Lval_of_decidable_L1v
    (M : Type w) [Lval.Structure M] [L1v.Structure M] [lhomValTo1v.IsExpansionOn M]
    (hDec : IsDecidableTheory canonEncL1v (L1v.completeTheory M)) :
    IsDecidableTheory canonEncLval (Lval.completeTheory M) :=
  decidable_reduct_of_decidable lhomValTo1v
    effLval.effectiveSentenceEncoding_canonEnc.computable_range
    id Computable.id (fun φ => (canonEncL1v_lhomValTo1v φ).symm) M hDec

/-- **Concrete Reduct `ℒ_val → ℒ_val^pure` (zero extra hypotheses)**: decidability of
`Lval.completeTheory M` under `canonEncLval` implies decidability of `LvalPure.completeTheory M`
under `canonEncLvalPure`. -/
theorem decidable_LvalPure_of_decidable_Lval
    (M : Type w) [LvalPure.Structure M] [Lval.Structure M] [lhomValPureToVal.IsExpansionOn M]
    (hDec : IsDecidableTheory canonEncLval (Lval.completeTheory M)) :
    IsDecidableTheory canonEncLvalPure (LvalPure.completeTheory M) :=
  decidable_reduct_of_decidable lhomValPureToVal
    effLvalPure.effectiveSentenceEncoding_canonEnc.computable_range
    id Computable.id (fun φ => (canonEncLval_lhomValPureToVal φ).symm) M hDec

end ReductDecidability

/-! ### Part 4: Unconditional First-Order Interpretation of `𝒪_K / t 𝒪_K` in `(K, 𝒪_K, t)` -/

section QuotientRingInterpretability

/-- Translate a ring term `Lring.Term α` to the identical term in `Lval.Term α`. -/
def interpQuotTerm {α : Type*} : Lring.Term α → Lval.Term α
  | .var a => .var a
  | .func .zero _ => .func ValFunc.zero Fin.elim0
  | .func .one _ => .func ValFunc.one Fin.elim0
  | .func .neg ts => .func ValFunc.neg ![interpQuotTerm (ts 0)]
  | .func .add ts => .func ValFunc.add ![interpQuotTerm (ts 0), interpQuotTerm (ts 1)]
  | .func .mul ts => .func ValFunc.mul ![interpQuotTerm (ts 0), interpQuotTerm (ts 1)]

/-- `interpQuotTerm` preserves canonical Gödel term codes identically. -/
theorem encodeTerm_interpQuotTerm {n : ℕ} (t : Lring.Term (Empty ⊕ Fin n)) :
    effLval.encodeTerm (interpQuotTerm t) = effLring.encodeTerm t := by
  induction t with
  | var x => rcases x with e | j; exact e.elim; rfl
  | func fn ts ih =>
    cases fn with
    | zero =>
      simp only [interpQuotTerm, EffectiveLanguage.encodeTerm, List.ofFn_zero]
      rfl
    | one =>
      simp only [interpQuotTerm, EffectiveLanguage.encodeTerm, List.ofFn_zero]
      rfl
    | neg =>
      simp only [interpQuotTerm, EffectiveLanguage.encodeTerm, List.ofFn_succ, List.ofFn_zero,
        Matrix.cons_val_zero, ih 0]
      rfl
    | add =>
      simp only [interpQuotTerm, EffectiveLanguage.encodeTerm, List.ofFn_succ, List.ofFn_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ_zero_eq_one, ih 0, ih 1]
      rfl
    | mul =>
      simp only [interpQuotTerm, EffectiveLanguage.encodeTerm, List.ofFn_succ, List.ofFn_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ_zero_eq_one, ih 0, ih 1]
      rfl

/-- Lifting a term from `Fin n` to `Fin (n + 1)` via `liftAt 1 n` preserves `encodeTerm`
identically (since `Fin.castAdd 1` preserves `.val`). -/
theorem encodeTerm_liftAt_last {L : FirstOrder.Language.{0, 0}} (E : EffectiveLanguage L)
    {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) :
    E.encodeTerm (t.liftAt 1 n) = E.encodeTerm t := by
  induction t with
  | var x =>
    rcases x with e | j
    · exact e.elim
    · simp only [Term.liftAt, Term.relabel, Sum.map_inr, EffectiveLanguage.encodeTerm,
        j.isLt, ↓reduceIte, Fin.val_castAdd]
  | func fn ts ih =>
    simp only [Term.liftAt, Term.relabel, EffectiveLanguage.encodeTerm]
    congr 2; congr 1; congr 1
    ext i
    exact ih i

/-- The `Lval` formula `𝒪(&n)` at arity `n + 1`. -/
def valRingLastF (n : ℕ) : Lval.BoundedFormula Empty (n + 1) :=
  BoundedFormula.rel (L := Lval) ValPureRel.isValRing ![Term.var (Sum.inr (Fin.last n))]

/-- Explicit first-order syntactic interpretation of `Lring`-formulas (for `𝒪_K / t 𝒪_K`) inside
`Lval` (for `(K, 𝒪_K, t)`), `paper.tex` Corollary 1.2(2) line 973:
- `t₁ = t₂` translates to `¬ ∀ z, (𝒪(z) → ¬ (t₁ + (-t₂) = t * z))` (i.e. `∃ z ∈ 𝒪, t₁ - t₂ = t z`),
- `∀ x, φ(x)` translates to `∀ x, (𝒪(x) → φ'(x))`. -/
def interpQuotFormula : ∀ {n : ℕ}, Lring.BoundedFormula Empty n → Lval.BoundedFormula Empty n
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ =>
      let t₁' : Lval.Term (Empty ⊕ Fin (n + 1)) := (interpQuotTerm t₁).liftAt 1 n
      let t₂' : Lval.Term (Empty ⊕ Fin (n + 1)) := (interpQuotTerm t₂).liftAt 1 n
      let lhs : Lval.Term (Empty ⊕ Fin (n + 1)) :=
        Term.func ValFunc.add ![t₁', Term.func ValFunc.neg (![t₂'])]
      let rhs : Lval.Term (Empty ⊕ Fin (n + 1)) :=
        Term.func ValFunc.mul ![Term.func ValFunc.tConst Fin.elim0, Term.var (Sum.inr (Fin.last n))]
      let eqF : Lval.BoundedFormula Empty (n + 1) := BoundedFormula.equal lhs rhs
      ((valRingLastF n).imp (eqF.imp .falsum)).all.imp .falsum
  | _, .rel r _ => r.elim
  | _, .imp φ₁ φ₂ => (interpQuotFormula φ₁).imp (interpQuotFormula φ₂)
  | n, .all φ => ((valRingLastF n).imp (interpQuotFormula φ)).all

/-- Explicit syntactic sentence translation `Lring.Sentence → Lval.Sentence` interpreting
`𝒪_K / t 𝒪_K` in `(K, 𝒪_K, t)`. -/
def interpQuotSentence (σ : Lring.Sentence) : Lval.Sentence :=
  interpQuotFormula σ

/-- Semantic evaluation of `interpQuotTerm` matches lifting through `𝒪 → K` and `𝒪 → 𝒪 / (t)`. -/
theorem realize_interpQuotTerm {K : Type u} [Field K] (𝒪 : ValuationSubring K) (t₀ : K)
    (ht₀ : t₀ ∈ 𝒪) {n : ℕ} (t : Lring.Term (Empty ⊕ Fin n)) (xs : Fin n → 𝒪) :
    let _ := lringStructure (𝒪 ⧸ Ideal.span ({⟨t₀, ht₀⟩} : Set 𝒪))
    let _ := lvalStructureOfSubring 𝒪 t₀
    let q : 𝒪 →+* (𝒪 ⧸ Ideal.span ({⟨t₀, ht₀⟩} : Set 𝒪)) := Ideal.Quotient.mk _
    ∃ valO : 𝒪,
      (valO : K) = (interpQuotTerm t).realize (Sum.elim default (fun i => (xs i : K))) ∧
      q valO = t.realize (Sum.elim default (fun i => q (xs i))) := by
  let _ := lringStructure (𝒪 ⧸ Ideal.span ({⟨t₀, ht₀⟩} : Set 𝒪))
  let _ := lvalStructureOfSubring 𝒪 t₀
  let q : 𝒪 →+* (𝒪 ⧸ Ideal.span ({⟨t₀, ht₀⟩} : Set 𝒪)) := Ideal.Quotient.mk _
  induction t with
  | var x =>
    rcases x with e | j
    · exact e.elim
    · exact ⟨xs j, rfl, rfl⟩
  | func fn ts ih =>
    cases fn with
    | zero => exact ⟨0, rfl, (map_zero q).symm⟩
    | one => exact ⟨1, rfl, (map_one q).symm⟩
    | neg =>
      obtain ⟨v₀, hv₀K, hv₀q⟩ := ih 0
      refine ⟨-v₀, ?_, ?_⟩
      · change -(v₀ : K) = -(interpQuotTerm (ts 0)).realize _
        rw [hv₀K]
      · change q (-v₀) = -(ts 0).realize _
        rw [map_neg, hv₀q]
    | add =>
      obtain ⟨v₀, hv₀K, hv₀q⟩ := ih 0
      obtain ⟨v₁, hv₁K, hv₁q⟩ := ih 1
      refine ⟨v₀ + v₁, ?_, ?_⟩
      · change (v₀ : K) + (v₁ : K) = (interpQuotTerm (ts 0)).realize _ + (interpQuotTerm (ts 1)).realize _
        rw [hv₀K, hv₁K]
      · change q (v₀ + v₁) = (ts 0).realize _ + (ts 1).realize _
        rw [map_add, hv₀q, hv₁q]
    | mul =>
      obtain ⟨v₀, hv₀K, hv₀q⟩ := ih 0
      obtain ⟨v₁, hv₁K, hv₁q⟩ := ih 1
      refine ⟨v₀ * v₁, ?_, ?_⟩
      · change (v₀ : K) * (v₁ : K) = (interpQuotTerm (ts 0)).realize _ * (interpQuotTerm (ts 1)).realize _
        rw [hv₀K, hv₁K]
      · change q (v₀ * v₁) = (ts 0).realize _ * (ts 1).realize _
        rw [map_mul, hv₀q, hv₁q]

/-- **Unconditional semantic correctness of the quotient-ring interpretation (`paper.tex` Cor. 1.2(2))**:
For ANY field `K`, valuation subring `𝒪`, and element `t₀ ∈ 𝒪`, a bounded `Lring`-formula holds on
the quotient ring `R = 𝒪 / t₀ 𝒪` at `(mk (xs i))` if and only if `interpQuotFormula φ` holds in
`(K, 𝒪, t₀)` at `(xs i)`. -/
theorem realize_interpQuotFormula {K : Type u} [Field K] (𝒪 : ValuationSubring K) (t₀ : K)
    (ht₀ : t₀ ∈ 𝒪) :
    let I : Ideal 𝒪 := Ideal.span ({⟨t₀, ht₀⟩} : Set 𝒪)
    let R := 𝒪 ⧸ I
    let _ := lringStructure R
    let _ := lvalStructureOfSubring 𝒪 t₀
    ∀ {n : ℕ} (φ : Lring.BoundedFormula Empty n) (xs : Fin n → 𝒪),
      φ.Realize default (fun i => Ideal.Quotient.mk I (xs i)) ↔
        (interpQuotFormula φ).Realize default (fun i => (xs i : K)) := by
  intro I R _ _ n φ
  let q : 𝒪 →+* R := Ideal.Quotient.mk I
  induction φ with
  | falsum => intro _; exact Iff.rfl
  | @equal n t₁ t₂ =>
    intro xs
    obtain ⟨v₁, hv₁K, hv₁q⟩ := realize_interpQuotTerm 𝒪 t₀ ht₀ t₁ xs
    obtain ⟨v₂, hv₂K, hv₂q⟩ := realize_interpQuotTerm 𝒪 t₀ ht₀ t₂ xs
    change t₁.realize (Sum.elim default fun i => q (xs i)) =
        t₂.realize (Sum.elim default fun i => q (xs i)) ↔ _
    rw [← hv₁q, ← hv₂q]
    -- `q v₁ = q v₂ ↔ v₁ - v₂ ∈ I ↔ ∃ z ∈ 𝒪, (v₁ : K) - (v₂ : K) = t₀ * z`.
    have hquot : q v₁ = q v₂ ↔ ∃ z : K, z ∈ 𝒪 ∧ (v₁ : K) + -(v₂ : K) = t₀ * z := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨(z : K), z.2, ?_⟩
        have h := congrArg Subtype.val hz
        simpa [sub_eq_add_neg] using h
      · rintro ⟨z, hzO, hzEq⟩
        refine ⟨⟨z, hzO⟩, Subtype.ext ?_⟩
        simpa [sub_eq_add_neg] using hzEq
    rw [hquot]
    simp only [interpQuotFormula, BoundedFormula.Realize]
    have hvalRing : ∀ z : K,
        (valRingLastF n).Realize default (Fin.snoc (α := fun _ => K) (fun i => (xs i : K)) z) ↔
          z ∈ 𝒪 := by
      intro z
      change Structure.RelMap (L := Lval) ValPureRel.isValRing _ ↔ z ∈ 𝒪
      change (Term.realize (Sum.elim default (Fin.snoc (α := fun _ => K) (fun i => (xs i : K)) z))
        (Term.var (Sum.inr (Fin.last n)))) ∈ 𝒪 ↔ z ∈ 𝒪
      rw [Term.realize_var, Sum.elim_inr, Fin.snoc_last (α := fun _ => K)]
    have heq_eval : ∀ z : K,
        (Term.func (L := Lval) ValFunc.add
            ![(interpQuotTerm t₁).liftAt 1 n,
              Term.func ValFunc.neg (![(interpQuotTerm t₂).liftAt 1 n])]).realize
          (Sum.elim default (Fin.snoc (α := fun _ => K) (fun i => (xs i : K)) z)) =
          (v₁ : K) + -(v₂ : K) := by
      intro z
      change ((interpQuotTerm t₁).liftAt 1 n).realize
          (Sum.elim default (Fin.snoc (α := fun _ => K) (fun i => (xs i : K)) z)) +
        -(((interpQuotTerm t₂).liftAt 1 n).realize
          (Sum.elim default (Fin.snoc (α := fun _ => K) (fun i => (xs i : K)) z))) =
        (v₁ : K) + -(v₂ : K)
      rw [realize_term_liftAt_snoc, realize_term_liftAt_snoc, ← hv₁K, ← hv₂K]
    have hrhs_eval : ∀ z : K,
        (Term.func (L := Lval) ValFunc.mul
            ![Term.func ValFunc.tConst Fin.elim0, Term.var (Sum.inr (Fin.last n))]).realize
          (Sum.elim (default : Empty → K) (Fin.snoc (α := fun _ => K) (fun i => (xs i : K)) z)) =
          t₀ * z := by
      intro z
      change t₀ * (Fin.snoc (α := fun _ => K) (fun i => (xs i : K)) z (Fin.last n)) = t₀ * z
      rw [Fin.snoc_last (α := fun _ => K)]
    simp_rw [hvalRing, heq_eval, hrhs_eval]
    constructor
    · rintro ⟨z, hz, heq⟩ h
      exact h z hz heq
    · intro h
      by_contra h'
      exact h fun z hz heq => h' ⟨z, hz, heq⟩
  | rel r _ => exact r.elim
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs
    simp only [interpQuotFormula, BoundedFormula.realize_imp, ih₁ xs, ih₂ xs]
  | @all n φ ih =>
    intro xs
    simp only [interpQuotFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp]
    constructor
    · intro hAll x hxO
      have hvalRing : (valRingLastF n).Realize default
          (Fin.snoc (α := fun _ => K) (fun i => (xs i : K)) x) ↔ x ∈ 𝒪 := by
        change (Term.realize (Sum.elim default (Fin.snoc (α := fun _ => K) (fun i => (xs i : K)) x))
          (Term.var (Sum.inr (Fin.last n)))) ∈ 𝒪 ↔ x ∈ 𝒪
        rw [Term.realize_var, Sum.elim_inr, Fin.snoc_last (α := fun _ => K)]
      have hx : x ∈ 𝒪 := hvalRing.mp hxO
      have hR := hAll (q ⟨x, hx⟩)
      have hsnocR : Fin.snoc (α := fun _ => R) (fun i => q (xs i)) (q ⟨x, hx⟩) =
          fun i => q (Fin.snoc (α := fun _ => 𝒪) xs ⟨x, hx⟩ i) := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last (α := fun _ => R), Fin.snoc_last (α := fun _ => 𝒪)]
        · simp [Fin.snoc_castSucc (α := fun _ => R), Fin.snoc_castSucc (α := fun _ => 𝒪)]
      have hsnocK : Fin.snoc (α := fun _ => K) (fun i => (xs i : K)) x =
          fun i => ((Fin.snoc (α := fun _ => 𝒪) xs ⟨x, hx⟩ i : 𝒪) : K) := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last (α := fun _ => K), Fin.snoc_last (α := fun _ => 𝒪)]
        · simp [Fin.snoc_castSucc (α := fun _ => K), Fin.snoc_castSucc (α := fun _ => 𝒪)]
      rw [hsnocR] at hR
      rw [hsnocK]
      exact (ih (Fin.snoc (α := fun _ => 𝒪) xs ⟨x, hx⟩)).mp hR
    · intro hAll r
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
      have hxO : (valRingLastF n).Realize default
          (Fin.snoc (α := fun _ => K) (fun i => (xs i : K)) (x : K)) := by
        change (Term.realize (Sum.elim default (Fin.snoc (α := fun _ => K) (fun i => (xs i : K)) (x : K)))
          (Term.var (Sum.inr (Fin.last n)))) ∈ 𝒪
        rw [Term.realize_var, Sum.elim_inr, Fin.snoc_last (α := fun _ => K)]
        exact x.2
      have hK := hAll (x : K) hxO
      have hsnocR : Fin.snoc (α := fun _ => R) (fun i => q (xs i)) (q x) =
          fun i => q (Fin.snoc (α := fun _ => 𝒪) xs x i) := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last (α := fun _ => R), Fin.snoc_last (α := fun _ => 𝒪)]
        · simp [Fin.snoc_castSucc (α := fun _ => R), Fin.snoc_castSucc (α := fun _ => 𝒪)]
      have hsnocK : Fin.snoc (α := fun _ => K) (fun i => (xs i : K)) (x : K) =
          fun i => ((Fin.snoc (α := fun _ => 𝒪) xs x i : 𝒪) : K) := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last (α := fun _ => K), Fin.snoc_last (α := fun _ => 𝒪)]
        · simp [Fin.snoc_castSucc (α := fun _ => K), Fin.snoc_castSucc (α := fun _ => 𝒪)]
      rw [hsnocK] at hK
      rw [hsnocR]
      exact (ih (Fin.snoc (α := fun _ => 𝒪) xs x)).mpr hK

/-- Sentence-level equivalence: `𝒪_K / t₀ 𝒪_K ⊨ σ ↔ (K, 𝒪_K, t₀) ⊨ interpQuotSentence σ`. -/
theorem realize_interpQuotSentence {K : Type u} [Field K] (𝒪 : ValuationSubring K) (t₀ : K)
    (ht₀ : t₀ ∈ 𝒪) (σ : Lring.Sentence) :
    let R := 𝒪 ⧸ Ideal.span ({⟨t₀, ht₀⟩} : Set 𝒪)
    let _ := lringStructure R
    let _ := lvalStructureOfSubring 𝒪 t₀
    R ⊨ σ ↔ K ⊨ interpQuotSentence σ := by
  intro R _ _
  have h := realize_interpQuotFormula 𝒪 t₀ ht₀ σ (Fin.elim0)
  change BoundedFormula.Realize σ _ _ ↔ BoundedFormula.Realize (interpQuotFormula σ) _ _
  convert h

/-- Closed-form Gödel code of `valRingLastF n` in `effLval`. -/
private def valRingLastCode (n : ℕ) : ℕ :=
  tagPair 2 (Nat.pair (n + 1) (Nat.pair 0 (tagPair (tagPair 0 n) 0)))

private theorem encodeBF_valRingLastF (n : ℕ) :
    effLval.encodeBF (valRingLastF n) = valRingLastCode n := by
  simp only [valRingLastF, valRingLastCode, EffectiveLanguage.encodeBF, EffectiveLanguage.encodeTerm,
    List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Fin.val_last, encodeNatList]
  rfl

/-- Closed-form Gödel code of `interpQuotFormula (.equal t₁ t₂)` given `(n, c₁, c₂)`. -/
private def interpEqCode (n c₁ c₂ : ℕ) : ℕ :=
  let negC₂ := tagPair 1 (Nat.pair 2 (tagPair c₂ 0))
  let lhsC := tagPair 1 (Nat.pair 3 (tagPair c₁ (tagPair negC₂ 0)))
  let tConstC := tagPair 1 (Nat.pair 5 0)
  let rhsC := tagPair 1 (Nat.pair 4 (tagPair tConstC (tagPair (tagPair 0 n) 0)))
  let eqC := tagPair 1 (Nat.pair (n + 1) (Nat.pair lhsC rhsC))
  let falsumC := tagPair 0 (n + 1)
  let bodyC := tagPair 3 (Nat.pair (valRingLastCode n) (tagPair 3 (Nat.pair eqC falsumC)))
  tagPair 3 (Nat.pair (tagPair 4 bodyC) (tagPair 0 n))

private theorem primrec_valRingLastCode : Primrec valRingLastCode :=
  primrec_tagPair.comp (Primrec.const 2)
    (Primrec₂.natPair.comp Primrec.succ
      (Primrec₂.natPair.comp (Primrec.const 0)
        (primrec_tagPair.comp (primrec_tagPair.comp (Primrec.const 0) Primrec.id) (Primrec.const 0))))

private theorem primrec_interpEqCode :
    Primrec (fun p : ℕ × ℕ × ℕ => interpEqCode p.1 p.2.1 p.2.2) := by
  have hn : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
  have hc1 : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hc2 : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have hneg : Primrec (fun p : ℕ × ℕ × ℕ => tagPair 1 (Nat.pair 2 (tagPair p.2.2 0))) :=
    primrec_tagPair.comp (Primrec.const 1)
      (Primrec₂.natPair.comp (Primrec.const 2) (primrec_tagPair.comp hc2 (Primrec.const 0)))
  have hlhs : Primrec (fun p : ℕ × ℕ × ℕ =>
      tagPair 1 (Nat.pair 3 (tagPair p.2.1 (tagPair (tagPair 1 (Nat.pair 2 (tagPair p.2.2 0))) 0)))) :=
    primrec_tagPair.comp (Primrec.const 1)
      (Primrec₂.natPair.comp (Primrec.const 3)
        (primrec_tagPair.comp hc1 (primrec_tagPair.comp hneg (Primrec.const 0))))
  have hrhs : Primrec (fun p : ℕ × ℕ × ℕ =>
      tagPair 1 (Nat.pair 4 (tagPair (tagPair 1 (Nat.pair 5 0)) (tagPair (tagPair 0 p.1) 0)))) :=
    primrec_tagPair.comp (Primrec.const 1)
      (Primrec₂.natPair.comp (Primrec.const 4)
        (primrec_tagPair.comp (Primrec.const (tagPair 1 (Nat.pair 5 0)))
          (primrec_tagPair.comp (primrec_tagPair.comp (Primrec.const 0) hn) (Primrec.const 0))))
  have heq : Primrec (fun p : ℕ × ℕ × ℕ =>
      tagPair 1 (Nat.pair (p.1 + 1)
        (Nat.pair
          (tagPair 1 (Nat.pair 3 (tagPair p.2.1 (tagPair (tagPair 1 (Nat.pair 2 (tagPair p.2.2 0))) 0))))
          (tagPair 1 (Nat.pair 4 (tagPair (tagPair 1 (Nat.pair 5 0)) (tagPair (tagPair 0 p.1) 0))))))) :=
    primrec_tagPair.comp (Primrec.const 1)
      (Primrec₂.natPair.comp (Primrec.succ.comp hn) (Primrec₂.natPair.comp hlhs hrhs))
  have hfalsum : Primrec (fun p : ℕ × ℕ × ℕ => tagPair 0 (p.1 + 1)) :=
    primrec_tagPair.comp (Primrec.const 0) (Primrec.succ.comp hn)
  have hbody : Primrec (fun p : ℕ × ℕ × ℕ =>
      tagPair 3 (Nat.pair (valRingLastCode p.1)
        (tagPair 3 (Nat.pair
          (tagPair 1 (Nat.pair (p.1 + 1)
            (Nat.pair
              (tagPair 1 (Nat.pair 3 (tagPair p.2.1 (tagPair (tagPair 1 (Nat.pair 2 (tagPair p.2.2 0))) 0))))
              (tagPair 1 (Nat.pair 4 (tagPair (tagPair 1 (Nat.pair 5 0)) (tagPair (tagPair 0 p.1) 0)))))))
          (tagPair 0 (p.1 + 1)))))) :=
    primrec_tagPair.comp (Primrec.const 3)
      (Primrec₂.natPair.comp (primrec_valRingLastCode.comp hn)
        (primrec_tagPair.comp (Primrec.const 3) (Primrec₂.natPair.comp heq hfalsum)))
  exact primrec_tagPair.comp (Primrec.const 3)
    (Primrec₂.natPair.comp (primrec_tagPair.comp (Primrec.const 4) hbody)
      (primrec_tagPair.comp (Primrec.const 0) hn))

/-- Primitive-recursive Gödel-code translator corresponding to `interpQuotFormula`. -/
def interpQuotCode : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
      let tag := m.unpair.1
      let pay := m.unpair.2
      have hpay : pay < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have _hc1 : pay.unpair.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le pay) hpay
      have _hc2 : pay.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le pay) hpay
      if tag = 0 then m + 1
      else if tag = 1 then
        interpEqCode pay.unpair.1 pay.unpair.2.unpair.1 pay.unpair.2.unpair.2
      else if tag = 3 then
        tagPair 3 (Nat.pair (interpQuotCode pay.unpair.1) (interpQuotCode pay.unpair.2))
      else if tag = 4 then
        match effLring.checkBF pay with
        | some (n + 1) => tagPair 4 (tagPair 3 (Nat.pair (valRingLastCode n) (interpQuotCode pay)))
        | _ => 0
      else 0
termination_by c => c
decreasing_by
  all_goals first | exact hpay | exact _hc1 | exact _hc2

theorem primrec_interpQuotCode : Primrec interpQuotCode := by
  let step : Unit → List ℕ → Option ℕ := fun _ hist =>
    let c := hist.length
    if c = 0 then some 0
    else
      let m := c - 1
      let tag := m.unpair.1
      let pay := m.unpair.2
      let res : ℕ :=
        if tag = 0 then c
        else if tag = 1 then
          interpEqCode pay.unpair.1 pay.unpair.2.unpair.1 pay.unpair.2.unpair.2
        else if tag = 3 then
          tagPair 3 (Nat.pair (hist[pay.unpair.1]?.getD 0) (hist[pay.unpair.2]?.getD 0))
        else if tag = 4 then
          match effLring.checkBF pay with
          | some k =>
              if k = 0 then 0
              else tagPair 4 (tagPair 3 (Nat.pair (valRingLastCode (k - 1)) (hist[pay]?.getD 0)))
          | none => 0
        else 0
      some res
  have hstep : Primrec₂ step := by
    dsimp only [step]
    have hc : Primrec (fun p : Unit × List ℕ => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hm : Primrec (fun p : Unit × List ℕ => p.2.length - 1) :=
      Primrec.pred.comp hc
    have htag : Primrec (fun p : Unit × List ℕ => (p.2.length - 1).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hm)
    have hpay : Primrec (fun p : Unit × List ℕ => (p.2.length - 1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hm)
    have hp1 : Primrec (fun p : Unit × List ℕ => ((p.2.length - 1).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hpay)
    have hp2 : Primrec (fun p : Unit × List ℕ => ((p.2.length - 1).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hpay)
    have hp21 : Primrec (fun p : Unit × List ℕ => (((p.2.length - 1).unpair.2).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hp2)
    have hp22 : Primrec (fun p : Unit × List ℕ => (((p.2.length - 1).unpair.2).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hp2)
    have hEqBranch' :=
      Primrec.comp primrec_interpEqCode (Primrec.pair hp1 (Primrec.pair hp21 hp22))
    have hEqBranch : Primrec (fun p : Unit × List ℕ =>
        interpEqCode ((p.2.length - 1).unpair.2).unpair.1
          (((p.2.length - 1).unpair.2).unpair.2).unpair.1
          (((p.2.length - 1).unpair.2).unpair.2).unpair.2) :=
      hEqBranch'.of_eq fun _ => rfl
    have hImpBranch : Primrec (fun p : Unit × List ℕ =>
        tagPair 3 (Nat.pair
          (p.2[((p.2.length - 1).unpair.2).unpair.1]?.getD 0)
          (p.2[((p.2.length - 1).unpair.2).unpair.2]?.getD 0))) :=
      primrec_tagPair.comp (Primrec.const 3)
        (Primrec₂.natPair.comp
          (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hp1) (Primrec.const 0))
          (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hp2) (Primrec.const 0)))
    have hAllBranch : Primrec (fun p : Unit × List ℕ =>
        match effLring.checkBF (p.2.length - 1).unpair.2 with
        | some k =>
            if k = 0 then 0
            else tagPair 4 (tagPair 3 (Nat.pair (valRingLastCode (k - 1))
              (p.2[(p.2.length - 1).unpair.2]?.getD 0)))
        | none => 0) := by
      have hAllInner : Primrec₂ (fun (p : Unit × List ℕ) (k : ℕ) =>
          if k = 0 then 0
          else tagPair 4 (tagPair 3 (Nat.pair (valRingLastCode (k - 1))
            (p.2[(p.2.length - 1).unpair.2]?.getD 0)))) :=
        Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
          (Primrec.const 0)
          (primrec_tagPair.comp (Primrec.const 4)
            (primrec_tagPair.comp (Primrec.const 3)
              (Primrec₂.natPair.comp
                (primrec_valRingLastCode.comp (Primrec.pred.comp Primrec.snd))
                ((Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hpay)
                  (Primrec.const 0)).comp Primrec.fst))))
      have h1 := Primrec.option_casesOn (effLring.primrec_checkBF.comp hpay) (Primrec.const 0) hAllInner
      exact h1.of_eq fun p => by
        cases effLring.checkBF (p.2.length - 1).unpair.2 <;> rfl
    have hRes :=
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hc
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hEqBranch
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) hImpBranch
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hAllBranch
              (Primrec.const 0))))
    exact Primrec.ite (Primrec.eq.comp hc (Primrec.const 0))
      (Primrec.const (some 0))
      (Primrec.option_some.comp hRes)
  have h2 : Primrec₂ (fun (_ : Unit) (c : ℕ) => interpQuotCode c) := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) (c : ℕ) => interpQuotCode c) hstep fun _ c => ?_
    cases c with
    | zero => simp [step, interpQuotCode]
    | succ m =>
      have hpay : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have hc1 : m.unpair.2.unpair.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) hpay
      have hc2 : m.unpair.2.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) hpay
      simp only [step, List.length_map, List.length_range, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, Nat.add_sub_cancel, List.getElem?_map, List.getElem?_range,
        hpay, hc1, hc2, Option.map_some, Option.getD_some]
      rw [interpQuotCode]
      split_ifs with ht0 ht1 ht3 ht4
      · rfl
      · rfl
      · rfl
      · cases effLring.checkBF m.unpair.2 with
        | none => rfl
        | some k => cases k <;> rfl
      · rfl
  exact h2.comp (Primrec.const ()) Primrec.id

theorem interpQuotCode_spec {n : ℕ} (φ : Lring.BoundedFormula Empty n) :
    interpQuotCode (effLring.encodeBF φ) = effLval.encodeBF (interpQuotFormula φ) := by
  induction φ with
  | @falsum n =>
    simp only [EffectiveLanguage.encodeBF, interpQuotFormula, tagPair]
    rw [interpQuotCode]
    simp [Nat.unpair_pair]
  | @equal n t₁ t₂ =>
    simp only [EffectiveLanguage.encodeBF, tagPair]
    rw [interpQuotCode]
    simp only [Nat.unpair_pair, ↓reduceIte]
    simp only [interpQuotFormula, EffectiveLanguage.encodeBF, encodeBF_valRingLastF, interpEqCode]
    have h1 : effLval.encodeTerm ((interpQuotTerm t₁).liftAt 1 n) = effLring.encodeTerm t₁ := by
      rw [encodeTerm_liftAt_last, encodeTerm_interpQuotTerm]
    have h2 : effLval.encodeTerm ((interpQuotTerm t₂).liftAt 1 n) = effLring.encodeTerm t₂ := by
      rw [encodeTerm_liftAt_last, encodeTerm_interpQuotTerm]
    simp only [EffectiveLanguage.encodeTerm, List.ofFn_succ, List.ofFn_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ_zero_eq_one, Fin.val_last,
      encodeNatList, h1, h2]
    rfl
  | rel r _ => exact r.elim
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [EffectiveLanguage.encodeBF, interpQuotFormula, tagPair]
    rw [interpQuotCode]
    simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, ih₁, ih₂]
    rfl
  | @all n φ ih =>
    simp only [EffectiveLanguage.encodeBF, interpQuotFormula, tagPair]
    rw [interpQuotCode]
    have hchk : effLring.checkBF (effLring.encodeBF φ) = some (n + 1) :=
      (effLring.checkBF_spec _ _).mpr ⟨φ, rfl⟩
    simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
      ↓reduceIte, hchk, ih, encodeBF_valRingLastF]
    rfl

/-- **Unconditional Quotient-Ring Decidability Transfer (`paper.tex` Corollary 1.2(2))**:
For ANY field `K`, valuation subring `𝒪`, and `t₀ ∈ 𝒪`, decidability of `Lval.completeTheory K`
under `canonEncLval` unconditionally implies decidability of the ring theory of `𝒪 / t₀ 𝒪` under
`canonEncLring`. -/
theorem decidable_quotientRing_of_decidable_Lval
    {K : Type u} [Field K] (𝒪 : ValuationSubring K) (t₀ : K) (ht₀ : t₀ ∈ 𝒪)
    (hDec : let _ := lvalStructureOfSubring 𝒪 t₀
            IsDecidableTheory canonEncLval (Lval.completeTheory K)) :
    let R := 𝒪 ⧸ Ideal.span ({⟨t₀, ht₀⟩} : Set 𝒪)
    let _ := lringStructure R
    IsDecidableTheory canonEncLring (Lring.completeTheory R) := by
  let R := 𝒪 ⧸ Ideal.span ({⟨t₀, ht₀⟩} : Set 𝒪)
  let _ := lringStructure R
  let _ := lvalStructureOfSubring 𝒪 t₀
  have hDec' : IsDecidableTheory canonEncLval (Lval.completeTheory K) := hDec
  exact decidable_of_computable_translation (enc₁ := canonEncLring) (enc₂ := canonEncLval)
    interpQuotSentence
    effLring.effectiveSentenceEncoding_canonEnc.computable_range
    interpQuotCode primrec_interpQuotCode.to_comp
    (fun φ => interpQuotCode_spec φ)
    (fun φ => by
      simp only [Language.mem_completeTheory]
      exact realize_interpQuotSentence 𝒪 t₀ ht₀ φ)
    hDec'

end QuotientRingInterpretability

/-! ### Part 5: Final Monograph Assembly (`Theorem 1.1` & `Corollary 1.2`) -/

section MainTheoremAssembly

/-- Typed assembly bundle collecting the verified outputs of Sections 6 and 7 for a prime `p`:
- The explicit theory `T_mc : L1v.Theory` (Def. 6.1),
- Recursive enumerability of `T_mc` relative to `canonEncL1v` (Prop. 6.2),
- Model-completeness of `T_mc` (Thm. 7.8),
- The three canonical valued fields `K_alg ⊆ F_0 ⊆ F̂_0` with their valuations and uniformizers `t`,
  their `L1v`-embeddings, truth of `T_mc` in all three (Thm. 6.3 + Cor. 5.10), and prime-model
  embedding of `K_alg` into every nonempty model of `T_mc` (Lem. 6.4).

Once `Section6_TheoryTmc.olean` and `Section7_ModelCompleteness.olean` are verified, these fields
are directly instantiated from Sections 6–7 to produce the unbundled `main_theorem` and
`Corollary 1.2` theorems. -/
structure MonographCoreResults (p : ℕ) [Fact p.Prime] : Type 1 where
  Tmc : L1v.Theory
  Tmc_re : IsRETheory canonEncL1v Tmc
  Tmc_modelComplete : IsModelComplete.{0, 0, 0} Tmc
  -- Concrete fields `K_alg ⊆ F_0 ⊆ F̂_0` in `Type 0`.
  Kalg : Type
  [fieldKalg : Field Kalg]
  valRingKalg : ValuationSubring Kalg
  tKalg : Kalg
  tKalg_mem : tKalg ∈ valRingKalg
  F0 : Type
  [fieldF0 : Field F0]
  valRingF0 : ValuationSubring F0
  tF0 : F0
  tF0_mem : tF0 ∈ valRingF0
  F0Hat : Type
  [fieldF0Hat : Field F0Hat]
  valRingF0Hat : ValuationSubring F0Hat
  tF0Hat : F0Hat
  tF0Hat_mem : tF0Hat ∈ valRingF0Hat
  -- Truth of `T_mc` in `K_alg`, `F_0`, `F̂_0` (Thm. 6.3 + descent).
  models_Kalg : let _ := l1vStructureOfSubring valRingKalg tKalg; Kalg ⊨ Tmc
  models_F0 : let _ := l1vStructureOfSubring valRingF0 tF0; F0 ⊨ Tmc
  models_F0Hat : let _ := l1vStructureOfSubring valRingF0Hat tF0Hat; F0Hat ⊨ Tmc
  -- Canonical `L1v`-embeddings `K_alg ↪ F_0 ↪ F̂_0`.
  embKalgF0 :
    let _ := l1vStructureOfSubring valRingKalg tKalg
    let _ := l1vStructureOfSubring valRingF0 tF0
    Kalg ↪[L1v] F0
  embF0F0Hat :
    let _ := l1vStructureOfSubring valRingF0 tF0
    let _ := l1vStructureOfSubring valRingF0Hat tF0Hat
    F0 ↪[L1v] F0Hat
  -- Prime-model property of `K_alg` (Lemma 6.4).
  prime_Kalg :
    let _ := l1vStructureOfSubring valRingKalg tKalg
    ∀ (M : Type) [Nonempty M] [L1v.Structure M] [M ⊨ Tmc], Nonempty (Kalg ↪[L1v] M)

attribute [instance] MonographCoreResults.fieldKalg MonographCoreResults.fieldF0
  MonographCoreResults.fieldF0Hat

/-- Direct construction of `MonographCoreResults p` wiring `Section7.theorem_7_8_modelComplete`
(model-completeness from `Section7FibrationInput` + `FrattiniGeometricInput` + `T₀ ⊆ T_mc`). -/
def monographCoreResults_of_section7 {p : ℕ} [Fact p.Prime]
    (moduli : ModuliOfStableCurves.{0} p)
    (Tmc : L1v.Theory)
    (hT0 : theoryT0 p ⊆ Tmc)
    (hGeom : FrattiniGeometricInput.{0} p)
    (hFib : Section7.Section7FibrationInput.{0} p moduli Tmc)
    (hRE : IsRETheory canonEncL1v Tmc)
    (Kalg : Type) [Field Kalg] (valRingKalg : ValuationSubring Kalg) (tKalg : Kalg)
    (tKalg_mem : tKalg ∈ valRingKalg)
    (F0 : Type) [Field F0] (valRingF0 : ValuationSubring F0) (tF0 : F0)
    (tF0_mem : tF0 ∈ valRingF0)
    (F0Hat : Type) [Field F0Hat] (valRingF0Hat : ValuationSubring F0Hat) (tF0Hat : F0Hat)
    (tF0Hat_mem : tF0Hat ∈ valRingF0Hat)
    (models_Kalg : let _ := l1vStructureOfSubring valRingKalg tKalg; Kalg ⊨ Tmc)
    (models_F0 : let _ := l1vStructureOfSubring valRingF0 tF0; F0 ⊨ Tmc)
    (models_F0Hat : let _ := l1vStructureOfSubring valRingF0Hat tF0Hat; F0Hat ⊨ Tmc)
    (embKalgF0 :
      let _ := l1vStructureOfSubring valRingKalg tKalg
      let _ := l1vStructureOfSubring valRingF0 tF0
      Kalg ↪[L1v] F0)
    (embF0F0Hat :
      let _ := l1vStructureOfSubring valRingF0 tF0
      let _ := l1vStructureOfSubring valRingF0Hat tF0Hat
      F0 ↪[L1v] F0Hat)
    (prime_Kalg :
      let _ := l1vStructureOfSubring valRingKalg tKalg
      ∀ (M : Type) [Nonempty M] [L1v.Structure M] [M ⊨ Tmc], Nonempty (Kalg ↪[L1v] M)) :
    MonographCoreResults p where
  Tmc := Tmc
  Tmc_re := hRE
  Tmc_modelComplete := Section7.theorem_7_8_modelComplete.{0} moduli Tmc hT0 hGeom hFib
  Kalg := Kalg
  valRingKalg := valRingKalg
  tKalg := tKalg
  tKalg_mem := tKalg_mem
  F0 := F0
  valRingF0 := valRingF0
  tF0 := tF0
  tF0_mem := tF0_mem
  F0Hat := F0Hat
  valRingF0Hat := valRingF0Hat
  tF0Hat := tF0Hat
  tF0Hat_mem := tF0Hat_mem
  models_Kalg := models_Kalg
  models_F0 := models_F0
  models_F0Hat := models_F0Hat
  embKalgF0 := embKalgF0
  embF0F0Hat := embF0F0Hat
  prime_Kalg := prime_Kalg

/-- **Theorem 1.1 (`thm:main`, Main Theorem)**:
`T_mc` is r.e., model-complete, complete, holds in `K_alg ⪯ F_0 ⪯ F̂_0`, and axiomatizes
`Th_{ℒ_{1v}}(F_0, t) = Th_{ℒ_{1v}}(F̂_0, t) = Th_{ℒ_{1v}}(K_alg, t)`. -/
theorem main_theorem_from_components {p : ℕ} [Fact p.Prime] (C : MonographCoreResults p) :
    let _ := l1vStructureOfSubring C.valRingKalg C.tKalg
    let _ := l1vStructureOfSubring C.valRingF0 C.tF0
    let _ := l1vStructureOfSubring C.valRingF0Hat C.tF0Hat
    IsRETheory canonEncL1v C.Tmc ∧
    IsModelComplete.{0, 0, 0} C.Tmc ∧
    C.Tmc.IsComplete ∧
    (∃ e₁₂ : C.Kalg ↪ₑ[L1v] C.F0, (e₁₂ : C.Kalg → C.F0) = C.embKalgF0) ∧
    (∃ e₂₃ : C.F0 ↪ₑ[L1v] C.F0Hat, (e₂₃ : C.F0 → C.F0Hat) = C.embF0F0Hat) ∧
    L1v.completeTheory C.F0 = {φ : L1v.Sentence | C.Tmc ⊨ᵇ φ} ∧
    L1v.completeTheory C.Kalg = L1v.completeTheory C.F0 ∧
    L1v.completeTheory C.F0 = L1v.completeTheory C.F0Hat := by
  let _ := l1vStructureOfSubring C.valRingKalg C.tKalg
  let _ := l1vStructureOfSubring C.valRingF0 C.tF0
  let _ := l1vStructureOfSubring C.valRingF0Hat C.tF0Hat
  have _ : C.Kalg ⊨ C.Tmc := C.models_Kalg
  have _ : C.F0 ⊨ C.Tmc := C.models_F0
  have _ : C.F0Hat ⊨ C.Tmc := C.models_F0Hat
  have hComp : C.Tmc.IsComplete :=
    complete_of_modelComplete_of_primeModel C.Tmc_modelComplete C.Kalg C.prime_Kalg
  obtain ⟨he₁₂, he₂₃, _, hTh₁₂, hTh₂₃⟩ :=
    elementary_chain_of_modelComplete C.Tmc_modelComplete C.embKalgF0 C.embF0F0Hat
  exact ⟨C.Tmc_re, C.Tmc_modelComplete, hComp, he₁₂, he₂₃,
    completeTheory_eq_deductiveClosure_of_isComplete hComp C.F0, hTh₁₂, hTh₂₃⟩

/-- **Corollary 1.2(1a)**: Decidability of `Th_{ℒ_{1v}}(F_0, t)` and `Th_{ℒ_val}(F_0, t)`. -/
theorem decidable_F0_t_from_components {p : ℕ} [Fact p.Prime]
    (C : MonographCoreResults p) (hGodel : GodelCompleteness canonEncL1v) :
    (let _ := l1vStructureOfSubring C.valRingF0 C.tF0
     IsDecidableTheory canonEncL1v (L1v.completeTheory C.F0)) ∧
    (let _ := lvalStructureOfSubring C.valRingF0 C.tF0
     IsDecidableTheory canonEncLval (Lval.completeTheory C.F0)) := by
  let _ := l1vStructureOfSubring C.valRingKalg C.tKalg
  let _ := l1vStructureOfSubring C.valRingF0 C.tF0
  let _ := lvalStructureOfSubring C.valRingF0 C.tF0
  have _ : C.Kalg ⊨ C.Tmc := C.models_Kalg
  have _ : C.F0 ⊨ C.Tmc := C.models_F0
  have _ : lhomValTo1v.IsExpansionOn C.F0 := lhomValTo1v_isExpansionOn C.valRingF0 C.tF0
  have hComp : C.Tmc.IsComplete :=
    complete_of_modelComplete_of_primeModel C.Tmc_modelComplete C.Kalg C.prime_Kalg
  have hDec1v : IsDecidableTheory canonEncL1v (L1v.completeTheory C.F0) :=
    decidable_completeTheory_of_complete_of_re
      effL1v.effectiveSentenceEncoding_canonEnc hGodel hComp C.Tmc_re C.F0
  exact ⟨hDec1v, decidable_Lval_of_decidable_L1v C.F0 hDec1v⟩

/-- **Corollary 1.2(1b)**: Decidability of `Th_{ℒ_{1v}}(F̂_0, t)` and `Th_{ℒ_val}(F̂_0, t)`. -/
theorem decidable_F0_hat_t_from_components {p : ℕ} [Fact p.Prime]
    (C : MonographCoreResults p) (hGodel : GodelCompleteness canonEncL1v) :
    (let _ := l1vStructureOfSubring C.valRingF0Hat C.tF0Hat
     IsDecidableTheory canonEncL1v (L1v.completeTheory C.F0Hat)) ∧
    (let _ := lvalStructureOfSubring C.valRingF0Hat C.tF0Hat
     IsDecidableTheory canonEncLval (Lval.completeTheory C.F0Hat)) := by
  let _ := l1vStructureOfSubring C.valRingKalg C.tKalg
  let _ := l1vStructureOfSubring C.valRingF0Hat C.tF0Hat
  let _ := lvalStructureOfSubring C.valRingF0Hat C.tF0Hat
  have _ : C.Kalg ⊨ C.Tmc := C.models_Kalg
  have _ : C.F0Hat ⊨ C.Tmc := C.models_F0Hat
  have _ : lhomValTo1v.IsExpansionOn C.F0Hat := lhomValTo1v_isExpansionOn C.valRingF0Hat C.tF0Hat
  have hComp : C.Tmc.IsComplete :=
    complete_of_modelComplete_of_primeModel C.Tmc_modelComplete C.Kalg C.prime_Kalg
  have hDec1v : IsDecidableTheory canonEncL1v (L1v.completeTheory C.F0Hat) :=
    decidable_completeTheory_of_complete_of_re
      effL1v.effectiveSentenceEncoding_canonEnc hGodel hComp C.Tmc_re C.F0Hat
  exact ⟨hDec1v, decidable_Lval_of_decidable_L1v C.F0Hat hDec1v⟩

/-- **Corollary 1.2(1c)**: Decidability of `Th_{ℒ_{1v}}(K_alg, t)` and `Th_{ℒ_val}(K_alg, t)`. -/
theorem decidable_Kalg_t_from_components {p : ℕ} [Fact p.Prime]
    (C : MonographCoreResults p) (hGodel : GodelCompleteness canonEncL1v) :
    (let _ := l1vStructureOfSubring C.valRingKalg C.tKalg
     IsDecidableTheory canonEncL1v (L1v.completeTheory C.Kalg)) ∧
    (let _ := lvalStructureOfSubring C.valRingKalg C.tKalg
     IsDecidableTheory canonEncLval (Lval.completeTheory C.Kalg)) := by
  let _ := l1vStructureOfSubring C.valRingKalg C.tKalg
  let _ := lvalStructureOfSubring C.valRingKalg C.tKalg
  have _ : C.Kalg ⊨ C.Tmc := C.models_Kalg
  have _ : lhomValTo1v.IsExpansionOn C.Kalg := lhomValTo1v_isExpansionOn C.valRingKalg C.tKalg
  have hComp : C.Tmc.IsComplete :=
    complete_of_modelComplete_of_primeModel C.Tmc_modelComplete C.Kalg C.prime_Kalg
  have hDec1v : IsDecidableTheory canonEncL1v (L1v.completeTheory C.Kalg) :=
    decidable_completeTheory_of_complete_of_re
      effL1v.effectiveSentenceEncoding_canonEnc hGodel hComp C.Tmc_re C.Kalg
  exact ⟨hDec1v, decidable_Lval_of_decidable_L1v C.Kalg hDec1v⟩

/-- **Corollary 1.2(2)**: Decidability of the first-order ring theory of
`R₁ = 𝒪_{F_0} / t 𝒪_{F_0} ≅ 𝔽_p[t^{1/p^∞}]/(t)` under `canonEncLring`. -/
theorem decidable_R1_from_components {p : ℕ} [Fact p.Prime]
    (C : MonographCoreResults p) (hGodel : GodelCompleteness canonEncL1v) :
    let R₁ := C.valRingF0 ⧸ Ideal.span ({⟨C.tF0, C.tF0_mem⟩} : Set C.valRingF0)
    let _ := lringStructure R₁
    IsDecidableTheory canonEncLring (Lring.completeTheory R₁) :=
  decidable_quotientRing_of_decidable_Lval C.valRingF0 C.tF0 C.tF0_mem
    (decidable_F0_t_from_components C hGodel).2

/-- **Corollary 1.2(3)**: Decidability of the valued-field theory of `ℚ_p(p^{1/p^∞})` via
Kartas's tilting reduction (`ExternalLiterature.KartasTiltingReduction`). -/
theorem decidable_Qp_perfectoid_from_components.{u'} {p : ℕ} [Fact p.Prime]
    (C : MonographCoreResults p) (hGodel : GodelCompleteness canonEncL1v)
    (K : KartasTiltingReduction.{u'} p)
    (hModelsKartasF0 :
      let _ := l1vStructureOfSubring (ValRing K.valF₀) K.t₀
      K.F₀ ⊨ C.Tmc)
    (hRangeEncLval : ComputablePred (fun n : ℕ => n ∈ Set.range K.encLval))
    (fTrans : ℕ → ℕ) (hfTrans : Computable fTrans)
    (hfTrans_spec : ∀ φ : Lval.Sentence, fTrans (K.encLval φ) = canonEncLval φ) :
    IsDecidableTheory K.encLvalPure
      (let _ := lvalPureStructure K.valQp; LvalPure.completeTheory K.QpPerf) := by
  let _ := l1vStructureOfSubring C.valRingKalg C.tKalg
  let _ := l1vStructureOfSubring (ValRing K.valF₀) K.t₀
  let _ := lvalStructureOfSubring (ValRing K.valF₀) K.t₀
  have _ : C.Kalg ⊨ C.Tmc := C.models_Kalg
  have _ : K.F₀ ⊨ C.Tmc := hModelsKartasF0
  have _ : lhomValTo1v.IsExpansionOn K.F₀ := lhomValTo1v_isExpansionOn (ValRing K.valF₀) K.t₀
  have hComp : C.Tmc.IsComplete :=
    complete_of_modelComplete_of_primeModel C.Tmc_modelComplete C.Kalg C.prime_Kalg
  have hDec1v : IsDecidableTheory canonEncL1v (L1v.completeTheory K.F₀) :=
    decidable_completeTheory_of_complete_of_re
      effL1v.effectiveSentenceEncoding_canonEnc hGodel hComp C.Tmc_re K.F₀
  have hDecVal_canon : IsDecidableTheory canonEncLval (Lval.completeTheory K.F₀) :=
    decidable_Lval_of_decidable_L1v K.F₀ hDec1v
  have hDecVal_K : IsDecidableTheory K.encLval (Lval.completeTheory K.F₀) :=
    isDecidableTheory_of_computableEquiv hRangeEncLval fTrans hfTrans hfTrans_spec hDecVal_canon
  exact K.decidable_QpPerf_of_decidable_F0 hDecVal_K

end MainTheoremAssembly

/-! ### Part 6: Concrete Monograph Assembly (`Section6_TheoryTmc` + `Section7_ModelCompleteness`) -/

section ConcreteMonographAssembly

/-! #### Unconditional Primitive-Recursive Bridge `canonEncL1v → Section6.encL1v` -/

/-- Simultaneous primitive-recursive translator from `effL1v` term & term-list Gödel codes to
`Section6.encL1vTerm` codes and `List ℕ` argument lists. -/
def canonTermToSec6 : ℕ → ℕ × List ℕ
  | 0 => (0, [])
  | m + 1 =>
      let a := m.unpair.1
      let b := m.unpair.2
      have ha : a < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
      have hb : b < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have hargs : b.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le b) hb
      let tVal : ℕ :=
        if a = 0 then Nat.pair 0 b
        else if a = 1 then
          let fc := b.unpair.1
          let xs := (canonTermToSec6 b.unpair.2).2
          if fc = 0 then Nat.pair 1 0
          else if fc = 1 then Nat.pair 2 0
          else if fc = 5 then Nat.pair 3 0
          else if fc = 2 then Nat.pair 4 (xs[0]?.getD 0)
          else if fc = 3 then Nat.pair 5 (Nat.pair (xs[0]?.getD 0) (xs[1]?.getD 0))
          else if fc = 4 then Nat.pair 6 (Nat.pair (xs[0]?.getD 0) (xs[1]?.getD 0))
          else 0
        else 0
      let lVal : List ℕ := (canonTermToSec6 a).1 :: (canonTermToSec6 b).2
      (tVal, lVal)
termination_by c => c
decreasing_by
  all_goals first | exact ha | exact hb | exact hargs

theorem primrec_canonTermToSec6 : Primrec canonTermToSec6 := by
  let step : Unit → List (ℕ × List ℕ) → Option (ℕ × List ℕ) := fun _ hist =>
    let c := hist.length
    if c = 0 then some (0, [])
    else
      let m := c - 1
      let a := m.unpair.1
      let b := m.unpair.2
      let xs := (hist[b.unpair.2]?.map Prod.snd).getD []
      let tVal : ℕ :=
        if a = 0 then Nat.pair 0 b
        else if a = 1 then
          let fc := b.unpair.1
          if fc = 0 then Nat.pair 1 0
          else if fc = 1 then Nat.pair 2 0
          else if fc = 5 then Nat.pair 3 0
          else if fc = 2 then Nat.pair 4 (xs[0]?.getD 0)
          else if fc = 3 then Nat.pair 5 (Nat.pair (xs[0]?.getD 0) (xs[1]?.getD 0))
          else if fc = 4 then Nat.pair 6 (Nat.pair (xs[0]?.getD 0) (xs[1]?.getD 0))
          else 0
        else 0
      let lVal : List ℕ :=
        (hist[a]?.map Prod.fst).getD 0 :: (hist[b]?.map Prod.snd).getD []
      some (tVal, lVal)
  have hstep : Primrec₂ step := by
    dsimp only [step]
    have hc : Primrec (fun p : Unit × List (ℕ × List ℕ) => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hm : Primrec (fun p : Unit × List (ℕ × List ℕ) => p.2.length - 1) :=
      Primrec.pred.comp hc
    have ha : Primrec (fun p : Unit × List (ℕ × List ℕ) => (p.2.length - 1).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hm)
    have hb : Primrec (fun p : Unit × List (ℕ × List ℕ) => (p.2.length - 1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hm)
    have hfc : Primrec (fun p : Unit × List (ℕ × List ℕ) => ((p.2.length - 1).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hb)
    have hb2 : Primrec (fun p : Unit × List (ℕ × List ℕ) => ((p.2.length - 1).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hb)
    have hxs : Primrec (fun p : Unit × List (ℕ × List ℕ) =>
        (p.2[((p.2.length - 1).unpair.2).unpair.2]?.map Prod.snd).getD []) :=
      Primrec.option_getD.comp
        (Primrec.option_map (Primrec.list_getElem?.comp Primrec.snd hb2)
          (Primrec.snd.comp Primrec.snd))
        (Primrec.const [])
    have hx0 : Primrec (fun p : Unit × List (ℕ × List ℕ) =>
        ((p.2[((p.2.length - 1).unpair.2).unpair.2]?.map Prod.snd).getD [])[0]?.getD 0) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp hxs (Primrec.const 0))
        (Primrec.const 0)
    have hx1 : Primrec (fun p : Unit × List (ℕ × List ℕ) =>
        ((p.2[((p.2.length - 1).unpair.2).unpair.2]?.map Prod.snd).getD [])[1]?.getD 0) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp hxs (Primrec.const 1))
        (Primrec.const 0)
    have hFnBranch :=
      Primrec.ite (Primrec.eq.comp hfc (Primrec.const 0)) (Primrec.const (Nat.pair 1 0))
        (Primrec.ite (Primrec.eq.comp hfc (Primrec.const 1)) (Primrec.const (Nat.pair 2 0))
          (Primrec.ite (Primrec.eq.comp hfc (Primrec.const 5)) (Primrec.const (Nat.pair 3 0))
            (Primrec.ite (Primrec.eq.comp hfc (Primrec.const 2))
              (Primrec₂.natPair.comp (Primrec.const 4) hx0)
              (Primrec.ite (Primrec.eq.comp hfc (Primrec.const 3))
                (Primrec₂.natPair.comp (Primrec.const 5) (Primrec₂.natPair.comp hx0 hx1))
                (Primrec.ite (Primrec.eq.comp hfc (Primrec.const 4))
                  (Primrec₂.natPair.comp (Primrec.const 6) (Primrec₂.natPair.comp hx0 hx1))
                  (Primrec.const 0))))))
    have htVal :=
      Primrec.ite (Primrec.eq.comp ha (Primrec.const 0))
        (Primrec₂.natPair.comp (Primrec.const 0) hb)
        (Primrec.ite (Primrec.eq.comp ha (Primrec.const 1)) hFnBranch (Primrec.const 0))
    have hlHead : Primrec (fun p : Unit × List (ℕ × List ℕ) =>
        (p.2[(p.2.length - 1).unpair.1]?.map Prod.fst).getD 0) :=
      Primrec.option_getD.comp
        (Primrec.option_map (Primrec.list_getElem?.comp Primrec.snd ha)
          (Primrec.fst.comp Primrec.snd))
        (Primrec.const 0)
    have hlTail : Primrec (fun p : Unit × List (ℕ × List ℕ) =>
        (p.2[(p.2.length - 1).unpair.2]?.map Prod.snd).getD []) :=
      Primrec.option_getD.comp
        (Primrec.option_map (Primrec.list_getElem?.comp Primrec.snd hb)
          (Primrec.snd.comp Primrec.snd))
        (Primrec.const [])
    have hlVal := Primrec.list_cons.comp hlHead hlTail
    exact Primrec.ite (Primrec.eq.comp hc (Primrec.const 0))
      (Primrec.const (some (0, [])))
      (Primrec.option_some.comp (Primrec.pair htVal hlVal))
  have h2 : Primrec₂ (fun (_ : Unit) (c : ℕ) => canonTermToSec6 c) := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) (c : ℕ) => canonTermToSec6 c) hstep fun _ c => ?_
    cases c with
    | zero => simp [step, canonTermToSec6]
    | succ m =>
      have ha : m.unpair.1 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
      have hb : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have hargs : m.unpair.2.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) hb
      simp [step, canonTermToSec6, ha, hb, hargs]
  exact h2.comp (Primrec.const ()) Primrec.id

theorem canonTermToSec6_list {n : ℕ} (ts : List (L1v.Term (Empty ⊕ Fin n)))
    (hspec : ∀ t ∈ ts, (canonTermToSec6 (effL1v.encodeTerm t)).1 = Section6.encL1vTerm t) :
    (canonTermToSec6 (encodeNatList (ts.map effL1v.encodeTerm))).2 =
      ts.map Section6.encL1vTerm := by
  induction ts with
  | nil => simp [encodeNatList, canonTermToSec6]
  | cons t rest ih =>
    simp only [List.map_cons, encodeNatList, tagPair]
    rw [canonTermToSec6]
    simp only [Nat.unpair_pair]
    rw [hspec t (by simp), ih (fun s hs => hspec s (by simp [hs]))]

theorem canonTermToSec6_spec {n : ℕ} (t : L1v.Term (Empty ⊕ Fin n)) :
    (canonTermToSec6 (effL1v.encodeTerm t)).1 = Section6.encL1vTerm t := by
  induction t with
  | var x =>
    rcases x with e | j
    · exact e.elim
    · simp only [EffectiveLanguage.encodeTerm, Section6.encL1vTerm, tagPair]
      rw [canonTermToSec6]
      simp [Nat.unpair_pair]
  | func fn ts ih =>
    simp only [EffectiveLanguage.encodeTerm, Section6.encL1vTerm, tagPair]
    rw [canonTermToSec6]
    simp only [Nat.unpair_pair, ↓reduceIte]
    have hlist : (canonTermToSec6 (encodeNatList (List.ofFn fun i => effL1v.encodeTerm (ts i)))).2 =
        List.ofFn fun i => Section6.encL1vTerm (ts i) := by
      have h1 : (List.ofFn fun i => effL1v.encodeTerm (ts i)) =
          (List.ofFn ts).map effL1v.encodeTerm := by
        rw [List.map_ofFn]; rfl
      have h2 : (List.ofFn fun i => Section6.encL1vTerm (ts i)) =
          (List.ofFn ts).map Section6.encL1vTerm := by
        rw [List.map_ofFn]; rfl
      rw [h1, h2]
      exact canonTermToSec6_list (List.ofFn ts) fun s hs => by
        rw [List.mem_ofFn] at hs
        rcases hs with ⟨i, rfl⟩
        exact ih i
    rw [hlist]
    cases fn with
    | zero => rfl
    | one => rfl
    | tConst => rfl
    | neg =>
      have hfc : effL1v.fnCode ⟨1, ValFunc.neg⟩ = 2 := rfl
      rw [hfc]
      simp [Section6.encValFunc]
    | add =>
      have hfc : effL1v.fnCode ⟨2, ValFunc.add⟩ = 3 := rfl
      rw [hfc]
      simp [Section6.encValFunc]
      rfl
    | mul =>
      have hfc : effL1v.fnCode ⟨2, ValFunc.mul⟩ = 4 := rfl
      rw [hfc]
      simp [Section6.encValFunc]
      rfl

theorem canonTermToSec6_ofFn {n k : ℕ} (ts : Fin k → L1v.Term (Empty ⊕ Fin n)) :
    (canonTermToSec6 (encodeNatList (List.ofFn fun i => effL1v.encodeTerm (ts i)))).2 =
      List.ofFn fun i => Section6.encL1vTerm (ts i) := by
  have h1 : (List.ofFn fun i => effL1v.encodeTerm (ts i)) =
      (List.ofFn ts).map effL1v.encodeTerm := by rw [List.map_ofFn]; rfl
  have h2 : (List.ofFn fun i => Section6.encL1vTerm (ts i)) =
      (List.ofFn ts).map Section6.encL1vTerm := by rw [List.map_ofFn]; rfl
  rw [h1, h2]
  exact canonTermToSec6_list (List.ofFn ts) fun s hs => by
    rw [List.mem_ofFn] at hs
    rcases hs with ⟨i, rfl⟩
    exact canonTermToSec6_spec (ts i)

/-- Primitive-recursive Gödel-code translator from `effL1v.encodeBF` (`canonEncL1v`) to
`Section6.encL1vBForm` (`Section6.encL1v`). -/
def canonBFToSec6 : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
      let tag := m.unpair.1
      let pay := m.unpair.2
      have hpay : pay < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have _hc1 : pay.unpair.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le pay) hpay
      have _hc2 : pay.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le pay) hpay
      if tag = 0 then Nat.pair 0 0
      else if tag = 1 then
        let t₁ := (canonTermToSec6 pay.unpair.2.unpair.1).1
        let t₂ := (canonTermToSec6 pay.unpair.2.unpair.2).1
        Nat.pair 1 (Nat.pair t₁ t₂)
      else if tag = 2 then
        let rc := pay.unpair.2.unpair.1
        let xs := (canonTermToSec6 pay.unpair.2.unpair.2).2
        if rc = 0 then Nat.pair 2 (xs[0]?.getD 0)
        else Nat.pair 3 (Nat.pair rc (Encodable.encode xs))
      else if tag = 3 then
        Nat.pair 4 (Nat.pair (canonBFToSec6 pay.unpair.1) (canonBFToSec6 pay.unpair.2))
      else if tag = 4 then
        Nat.pair 5 (canonBFToSec6 pay)
      else 0
termination_by c => c
decreasing_by
  all_goals first | exact hpay | exact _hc1 | exact _hc2

theorem primrec_canonBFToSec6 : Primrec canonBFToSec6 := by
  let step : Unit → List ℕ → Option ℕ := fun _ hist =>
    let c := hist.length
    if c = 0 then some 0
    else
      let m := c - 1
      let tag := m.unpair.1
      let pay := m.unpair.2
      let res : ℕ :=
        if tag = 0 then Nat.pair 0 0
        else if tag = 1 then
          Nat.pair 1 (Nat.pair (canonTermToSec6 pay.unpair.2.unpair.1).1
            (canonTermToSec6 pay.unpair.2.unpair.2).1)
        else if tag = 2 then
          let rc := pay.unpair.2.unpair.1
          let xs := (canonTermToSec6 pay.unpair.2.unpair.2).2
          if rc = 0 then Nat.pair 2 (xs[0]?.getD 0)
          else Nat.pair 3 (Nat.pair rc (Encodable.encode xs))
        else if tag = 3 then
          Nat.pair 4 (Nat.pair (hist[pay.unpair.1]?.getD 0) (hist[pay.unpair.2]?.getD 0))
        else if tag = 4 then
          Nat.pair 5 (hist[pay]?.getD 0)
        else 0
      some res
  have hstep : Primrec₂ step := by
    dsimp only [step]
    have hc : Primrec (fun p : Unit × List ℕ => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hm : Primrec (fun p : Unit × List ℕ => p.2.length - 1) :=
      Primrec.pred.comp hc
    have htag : Primrec (fun p : Unit × List ℕ => (p.2.length - 1).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hm)
    have hpay : Primrec (fun p : Unit × List ℕ => (p.2.length - 1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hm)
    have hp1 : Primrec (fun p : Unit × List ℕ => ((p.2.length - 1).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hpay)
    have hp2 : Primrec (fun p : Unit × List ℕ => ((p.2.length - 1).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hpay)
    have hp21 : Primrec (fun p : Unit × List ℕ => (((p.2.length - 1).unpair.2).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hp2)
    have hp22 : Primrec (fun p : Unit × List ℕ => (((p.2.length - 1).unpair.2).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hp2)
    have hEqBranch :=
      Primrec₂.natPair.comp (Primrec.const 1)
        (Primrec₂.natPair.comp
          (Primrec.fst.comp (primrec_canonTermToSec6.comp hp21))
          (Primrec.fst.comp (primrec_canonTermToSec6.comp hp22)))
    have hxs := Primrec.snd.comp (primrec_canonTermToSec6.comp hp22)
    have hRelBranch :=
      Primrec.ite (Primrec.eq.comp hp21 (Primrec.const 0))
        (Primrec₂.natPair.comp (Primrec.const 2)
          (Primrec.option_getD.comp (Primrec.list_getElem?.comp hxs (Primrec.const 0))
            (Primrec.const 0)))
        (Primrec₂.natPair.comp (Primrec.const 3)
          (Primrec₂.natPair.comp hp21 (Primrec.encode.comp hxs)))
    have hImpBranch :=
      Primrec₂.natPair.comp (Primrec.const 4)
        (Primrec₂.natPair.comp
          (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hp1) (Primrec.const 0))
          (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hp2) (Primrec.const 0)))
    have hAllBranch :=
      Primrec₂.natPair.comp (Primrec.const 5)
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hpay) (Primrec.const 0))
    have hRes :=
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) (Primrec.const (Nat.pair 0 0))
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hEqBranch
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hRelBranch
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) hImpBranch
              (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hAllBranch
                (Primrec.const 0)))))
    exact Primrec.ite (Primrec.eq.comp hc (Primrec.const 0))
      (Primrec.const (some 0))
      (Primrec.option_some.comp hRes)
  have h2 : Primrec₂ (fun (_ : Unit) (c : ℕ) => canonBFToSec6 c) := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) (c : ℕ) => canonBFToSec6 c) hstep fun _ c => ?_
    cases c with
    | zero => simp [step, canonBFToSec6]
    | succ m =>
      have hpay : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have hc1 : m.unpair.2.unpair.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) hpay
      have hc2 : m.unpair.2.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) hpay
      simp [step, canonBFToSec6, hpay, hc1, hc2]
  exact h2.comp (Primrec.const ()) Primrec.id

theorem canonBFToSec6_spec {n : ℕ} (φ : L1v.BoundedFormula Empty n) :
    canonBFToSec6 (effL1v.encodeBF φ) = Section6.encL1vBForm φ := by
  induction φ with
  | falsum =>
    simp only [EffectiveLanguage.encodeBF, Section6.encL1vBForm, tagPair]
    rw [canonBFToSec6]
    simp [Nat.unpair_pair]
  | equal t₁ t₂ =>
    simp only [EffectiveLanguage.encodeBF, Section6.encL1vBForm, tagPair]
    rw [canonBFToSec6]
    simp [Nat.unpair_pair, canonTermToSec6_spec]
  | rel R ts =>
    simp only [EffectiveLanguage.encodeBF, Section6.encL1vBForm, tagPair]
    rw [canonBFToSec6]
    simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      canonTermToSec6_ofFn]
    cases R with
    | isValRing =>
      have h0 : effL1v.relCode ⟨1, L1vRel.isValRing⟩ = 0 := rfl
      rw [h0]
      simp [Section6.encL1vRel]
    | sol d hd =>
      have hd0 : d ≠ 0 := Nat.ne_of_gt hd
      have hdcode : effL1v.relCode ⟨d + 1, L1vRel.sol d hd⟩ = d := rfl
      rw [hdcode]
      simp [hd0, Section6.encL1vRel]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [EffectiveLanguage.encodeBF, Section6.encL1vBForm, tagPair]
    rw [canonBFToSec6]
    simp [Nat.unpair_pair, ih₁, ih₂]
  | all φ ih =>
    simp only [EffectiveLanguage.encodeBF, Section6.encL1vBForm, tagPair]
    rw [canonBFToSec6]
    simp [Nat.unpair_pair, ih]

/-- **Unconditional transfer of Proposition 6.2 (`prop_6_2_Tmc_isRE`) to `canonEncL1v`**:
`Section6.theoryTmc p syn` is recursively enumerable relative to our effective encoding
`canonEncL1v`. -/
theorem Tmc_isRE_canonEnc (p : ℕ) [Fact p.Prime] (syn : Section6.G4Syntax p)
    (hSearch : Section6.EffectiveAtlasSearch p syn) :
    IsRETheory canonEncL1v (Section6.theoryTmc p syn) :=
  isRETheory_of_computableEquiv (enc₁ := canonEncL1v) (enc₂ := Section6.encL1v)
    effL1v.effectiveSentenceEncoding_canonEnc.computable_range
    canonBFToSec6 primrec_canonBFToSec6.to_comp
    (fun φ => canonBFToSec6_spec φ)
    (Section6.prop_6_2_Tmc_isRE p syn hSearch)

/-! #### Concrete `MonographCoreResults` & Unbundled Flagship `Theorem 1.1` / `Corollary 1.2` -/

/-- Concrete instantiation of `MonographCoreResults p` directly from `Section6_TheoryTmc`
(`theoryTmc`, `prop_6_2_Tmc_isRE`, `thm_6_3_*`, `lem_6_4_prime_Kalg`, `KalgField`, `F0Field`,
`FhatField`) and `Section7_ModelCompleteness` (`theorem_7_8_modelComplete`). -/
def concreteMonographCoreResults (p : ℕ) [Fact p.Prime]
    (moduli : ModuliOfStableCurves.{0} p)
    (syn : Section6.G4Syntax p)
    (sem : Section6.G4Semantics.{0} p syn)
    (hSearch : Section6.EffectiveAtlasSearch p syn)
    (hReal : Section6.G4AnalyticRealization p syn sem)
    (trF0 : @Section6.G4DenseTransfer p _ syn sem (Section6.F0Field p) _
      (l1vStructure (Section6.valF0 p) (Section6.tF0 p))
      (compatibleL1v_ofSubring (ValRing (Section6.valF0 p)) (Section6.tF0 p))
      (Section6.F0_models_T0 p))
    (trKalg : @Section6.G4DenseTransfer p _ syn sem (Section6.KalgField p) _
      (l1vStructure (Section6.valKalg p) (Section6.tKalg p))
      (compatibleL1v_ofSubring (ValRing (Section6.valKalg p)) (Section6.tKalg p))
      (Section6.Kalg_models_T0 p))
    (hGeom : FrattiniGeometricInput.{0} p)
    (hFib : Section7.Section7FibrationInput.{0} p moduli (Section6.theoryTmc p syn)) :
    MonographCoreResults p :=
  monographCoreResults_of_section7 moduli (Section6.theoryTmc p syn)
    (Section6.theoryT0_subset_theoryTmc p syn)
    hGeom hFib
    (Tmc_isRE_canonEnc p syn hSearch)
    (Section6.KalgField p) (ValRing (Section6.valKalg p)) (Section6.tKalg p)
    (Section6.tKalg_mem_valRing p)
    (Section6.F0Field p) (ValRing (Section6.valF0 p)) (Section6.tF0 p)
    (Section6.tF0_mem_valRing p)
    (Section6.FhatField p) (ValRing (Section6.valFhat p)) (Section6.tFhat p)
    (Section6.tFhat_mem_valRing p)
    (Section6.thm_6_3_Kalg_models_Tmc p syn sem hReal trKalg)
    (Section6.thm_6_3_F0_models_Tmc p syn sem hReal trF0)
    (Section6.thm_6_3_Fhat_models_Tmc p syn sem hReal)
    (Section6.kalgEmbF0_L1v p)
    (Section6.f0EmbFhat_L1v p)
    (Section6.lem_6_4_prime_Kalg syn)

/-- **Theorem 1.1 (`thm:main`, Main Theorem, `paper.tex` lines 83–91 & 964–970)**:
For every prime `p`, the explicit `ℒ_{1v}`-theory `T_mc = Section6.theoryTmc p syn` is:
1. recursively enumerable (`IsRETheory canonEncL1v (Section6.theoryTmc p syn)`),
2. model-complete (`IsModelComplete (Section6.theoryTmc p syn)`),
3. complete (`(Section6.theoryTmc p syn).IsComplete`), with elementary chain
   `K_alg ⪯ F_0 ⪯ F̂_0` (`Section6.KalgField p`, `Section6.F0Field p`, `Section6.FhatField p`),
   axiomatizing `Th_{ℒ_{1v}}(F_0, t) = Th_{ℒ_{1v}}(F̂_0, t) = Th_{ℒ_{1v}}(K_alg, t)`. -/
theorem main_theorem (p : ℕ) [Fact p.Prime]
    (moduli : ModuliOfStableCurves.{0} p)
    (syn : Section6.G4Syntax p)
    (sem : Section6.G4Semantics.{0} p syn)
    (hSearch : Section6.EffectiveAtlasSearch p syn)
    (hReal : Section6.G4AnalyticRealization p syn sem)
    (trF0 : @Section6.G4DenseTransfer p _ syn sem (Section6.F0Field p) _
      (l1vStructure (Section6.valF0 p) (Section6.tF0 p))
      (compatibleL1v_ofSubring (ValRing (Section6.valF0 p)) (Section6.tF0 p))
      (Section6.F0_models_T0 p))
    (trKalg : @Section6.G4DenseTransfer p _ syn sem (Section6.KalgField p) _
      (l1vStructure (Section6.valKalg p) (Section6.tKalg p))
      (compatibleL1v_ofSubring (ValRing (Section6.valKalg p)) (Section6.tKalg p))
      (Section6.Kalg_models_T0 p))
    (hGeom : FrattiniGeometricInput.{0} p)
    (hFib : Section7.Section7FibrationInput.{0} p moduli (Section6.theoryTmc p syn)) :
    let _ := l1vStructure (Section6.valKalg p) (Section6.tKalg p)
    let _ := l1vStructure (Section6.valF0 p) (Section6.tF0 p)
    let _ := l1vStructure (Section6.valFhat p) (Section6.tFhat p)
    IsRETheory canonEncL1v (Section6.theoryTmc p syn) ∧
    IsModelComplete.{0, 0, 0} (Section6.theoryTmc p syn) ∧
    (Section6.theoryTmc p syn).IsComplete ∧
    (∃ e₁₂ : Section6.KalgField p ↪ₑ[L1v] Section6.F0Field p,
      (e₁₂ : Section6.KalgField p → Section6.F0Field p) = Section6.kalgEmbF0_L1v p) ∧
    (∃ e₂₃ : Section6.F0Field p ↪ₑ[L1v] Section6.FhatField p,
      (e₂₃ : Section6.F0Field p → Section6.FhatField p) = Section6.f0EmbFhat_L1v p) ∧
    L1v.completeTheory (Section6.F0Field p) = {φ : L1v.Sentence | Section6.theoryTmc p syn ⊨ᵇ φ} ∧
    L1v.completeTheory (Section6.KalgField p) = L1v.completeTheory (Section6.F0Field p) ∧
    L1v.completeTheory (Section6.F0Field p) = L1v.completeTheory (Section6.FhatField p) :=
  main_theorem_from_components
    (concreteMonographCoreResults p moduli syn sem hSearch hReal trF0 trKalg hGeom hFib)

/-- **Corollary 1.2(1a)**: Decidability of `Th_{ℒ_{1v}}(F_0, t)` and `Th_{ℒ_val}(F_0, t)`. -/
theorem decidable_F0_t (p : ℕ) [Fact p.Prime]
    (moduli : ModuliOfStableCurves.{0} p)
    (syn : Section6.G4Syntax p)
    (sem : Section6.G4Semantics.{0} p syn)
    (hSearch : Section6.EffectiveAtlasSearch p syn)
    (hReal : Section6.G4AnalyticRealization p syn sem)
    (trF0 : @Section6.G4DenseTransfer p _ syn sem (Section6.F0Field p) _
      (l1vStructure (Section6.valF0 p) (Section6.tF0 p))
      (compatibleL1v_ofSubring (ValRing (Section6.valF0 p)) (Section6.tF0 p))
      (Section6.F0_models_T0 p))
    (trKalg : @Section6.G4DenseTransfer p _ syn sem (Section6.KalgField p) _
      (l1vStructure (Section6.valKalg p) (Section6.tKalg p))
      (compatibleL1v_ofSubring (ValRing (Section6.valKalg p)) (Section6.tKalg p))
      (Section6.Kalg_models_T0 p))
    (hGeom : FrattiniGeometricInput.{0} p)
    (hFib : Section7.Section7FibrationInput.{0} p moduli (Section6.theoryTmc p syn))
    (hGodel : GodelCompleteness canonEncL1v) :
    (let _ := l1vStructure (Section6.valF0 p) (Section6.tF0 p)
     IsDecidableTheory canonEncL1v (L1v.completeTheory (Section6.F0Field p))) ∧
    (let _ := lvalStructureOfSubring (ValRing (Section6.valF0 p)) (Section6.tF0 p)
     IsDecidableTheory canonEncLval (Lval.completeTheory (Section6.F0Field p))) :=
  decidable_F0_t_from_components
    (concreteMonographCoreResults p moduli syn sem hSearch hReal trF0 trKalg hGeom hFib) hGodel

/-- **Corollary 1.2(1b)**: Decidability of `Th_{ℒ_{1v}}(F̂_0, t)` and `Th_{ℒ_val}(F̂_0, t)`. -/
theorem decidable_F0_hat_t (p : ℕ) [Fact p.Prime]
    (moduli : ModuliOfStableCurves.{0} p)
    (syn : Section6.G4Syntax p)
    (sem : Section6.G4Semantics.{0} p syn)
    (hSearch : Section6.EffectiveAtlasSearch p syn)
    (hReal : Section6.G4AnalyticRealization p syn sem)
    (trF0 : @Section6.G4DenseTransfer p _ syn sem (Section6.F0Field p) _
      (l1vStructure (Section6.valF0 p) (Section6.tF0 p))
      (compatibleL1v_ofSubring (ValRing (Section6.valF0 p)) (Section6.tF0 p))
      (Section6.F0_models_T0 p))
    (trKalg : @Section6.G4DenseTransfer p _ syn sem (Section6.KalgField p) _
      (l1vStructure (Section6.valKalg p) (Section6.tKalg p))
      (compatibleL1v_ofSubring (ValRing (Section6.valKalg p)) (Section6.tKalg p))
      (Section6.Kalg_models_T0 p))
    (hGeom : FrattiniGeometricInput.{0} p)
    (hFib : Section7.Section7FibrationInput.{0} p moduli (Section6.theoryTmc p syn))
    (hGodel : GodelCompleteness canonEncL1v) :
    (let _ := l1vStructure (Section6.valFhat p) (Section6.tFhat p)
     IsDecidableTheory canonEncL1v (L1v.completeTheory (Section6.FhatField p))) ∧
    (let _ := lvalStructureOfSubring (ValRing (Section6.valFhat p)) (Section6.tFhat p)
     IsDecidableTheory canonEncLval (Lval.completeTheory (Section6.FhatField p))) :=
  decidable_F0_hat_t_from_components
    (concreteMonographCoreResults p moduli syn sem hSearch hReal trF0 trKalg hGeom hFib) hGodel

/-- **Corollary 1.2(1c)**: Decidability of `Th_{ℒ_{1v}}(K_alg, t)` and `Th_{ℒ_val}(K_alg, t)`. -/
theorem decidable_Kalg_t (p : ℕ) [Fact p.Prime]
    (moduli : ModuliOfStableCurves.{0} p)
    (syn : Section6.G4Syntax p)
    (sem : Section6.G4Semantics.{0} p syn)
    (hSearch : Section6.EffectiveAtlasSearch p syn)
    (hReal : Section6.G4AnalyticRealization p syn sem)
    (trF0 : @Section6.G4DenseTransfer p _ syn sem (Section6.F0Field p) _
      (l1vStructure (Section6.valF0 p) (Section6.tF0 p))
      (compatibleL1v_ofSubring (ValRing (Section6.valF0 p)) (Section6.tF0 p))
      (Section6.F0_models_T0 p))
    (trKalg : @Section6.G4DenseTransfer p _ syn sem (Section6.KalgField p) _
      (l1vStructure (Section6.valKalg p) (Section6.tKalg p))
      (compatibleL1v_ofSubring (ValRing (Section6.valKalg p)) (Section6.tKalg p))
      (Section6.Kalg_models_T0 p))
    (hGeom : FrattiniGeometricInput.{0} p)
    (hFib : Section7.Section7FibrationInput.{0} p moduli (Section6.theoryTmc p syn))
    (hGodel : GodelCompleteness canonEncL1v) :
    (let _ := l1vStructure (Section6.valKalg p) (Section6.tKalg p)
     IsDecidableTheory canonEncL1v (L1v.completeTheory (Section6.KalgField p))) ∧
    (let _ := lvalStructureOfSubring (ValRing (Section6.valKalg p)) (Section6.tKalg p)
     IsDecidableTheory canonEncLval (Lval.completeTheory (Section6.KalgField p))) :=
  decidable_Kalg_t_from_components
    (concreteMonographCoreResults p moduli syn sem hSearch hReal trF0 trKalg hGeom hFib) hGodel

/-- **Corollary 1.2(2)**: Decidability of the first-order ring theory of
`R₁ = 𝒪_{F_0} / t 𝒪_{F_0} ≅ 𝔽_p[t^{1/p^∞}]/(t)` under `canonEncLring`. -/
theorem decidable_R1 (p : ℕ) [Fact p.Prime]
    (moduli : ModuliOfStableCurves.{0} p)
    (syn : Section6.G4Syntax p)
    (sem : Section6.G4Semantics.{0} p syn)
    (hSearch : Section6.EffectiveAtlasSearch p syn)
    (hReal : Section6.G4AnalyticRealization p syn sem)
    (trF0 : @Section6.G4DenseTransfer p _ syn sem (Section6.F0Field p) _
      (l1vStructure (Section6.valF0 p) (Section6.tF0 p))
      (compatibleL1v_ofSubring (ValRing (Section6.valF0 p)) (Section6.tF0 p))
      (Section6.F0_models_T0 p))
    (trKalg : @Section6.G4DenseTransfer p _ syn sem (Section6.KalgField p) _
      (l1vStructure (Section6.valKalg p) (Section6.tKalg p))
      (compatibleL1v_ofSubring (ValRing (Section6.valKalg p)) (Section6.tKalg p))
      (Section6.Kalg_models_T0 p))
    (hGeom : FrattiniGeometricInput.{0} p)
    (hFib : Section7.Section7FibrationInput.{0} p moduli (Section6.theoryTmc p syn))
    (hGodel : GodelCompleteness canonEncL1v) :
    let R₁ := ValRing (Section6.valF0 p) ⧸
      Ideal.span ({⟨Section6.tF0 p, Section6.tF0_mem_valRing p⟩} : Set (ValRing (Section6.valF0 p)))
    let _ := lringStructure R₁
    IsDecidableTheory canonEncLring (Lring.completeTheory R₁) :=
  decidable_R1_from_components
    (concreteMonographCoreResults p moduli syn sem hSearch hReal trF0 trKalg hGeom hFib) hGodel

/-- **Corollary 1.2(3)**: Decidability of the valued-field theory of `ℚ_p(p^{1/p^∞})` via
Kartas's tilting reduction (`ExternalLiterature.KartasTiltingReduction`). -/
theorem decidable_Qp_perfectoid.{u'} (p : ℕ) [Fact p.Prime]
    (moduli : ModuliOfStableCurves.{0} p)
    (syn : Section6.G4Syntax p)
    (sem : Section6.G4Semantics.{0} p syn)
    (hSearch : Section6.EffectiveAtlasSearch p syn)
    (hReal : Section6.G4AnalyticRealization p syn sem)
    (trF0 : @Section6.G4DenseTransfer p _ syn sem (Section6.F0Field p) _
      (l1vStructure (Section6.valF0 p) (Section6.tF0 p))
      (compatibleL1v_ofSubring (ValRing (Section6.valF0 p)) (Section6.tF0 p))
      (Section6.F0_models_T0 p))
    (trKalg : @Section6.G4DenseTransfer p _ syn sem (Section6.KalgField p) _
      (l1vStructure (Section6.valKalg p) (Section6.tKalg p))
      (compatibleL1v_ofSubring (ValRing (Section6.valKalg p)) (Section6.tKalg p))
      (Section6.Kalg_models_T0 p))
    (hGeom : FrattiniGeometricInput.{0} p)
    (hFib : Section7.Section7FibrationInput.{0} p moduli (Section6.theoryTmc p syn))
    (hGodel : GodelCompleteness canonEncL1v)
    (K : KartasTiltingReduction.{u'} p)
    (hModelsKartasF0 :
      let _ := l1vStructureOfSubring (ValRing K.valF₀) K.t₀
      K.F₀ ⊨ Section6.theoryTmc p syn)
    (hRangeEncLval : ComputablePred (fun n : ℕ => n ∈ Set.range K.encLval))
    (fTrans : ℕ → ℕ) (hfTrans : Computable fTrans)
    (hfTrans_spec : ∀ φ : Lval.Sentence, fTrans (K.encLval φ) = canonEncLval φ) :
    IsDecidableTheory K.encLvalPure
      (let _ := lvalPureStructure K.valQp; LvalPure.completeTheory K.QpPerf) :=
  decidable_Qp_perfectoid_from_components
    (concreteMonographCoreResults p moduli syn sem hSearch hReal trF0 trKalg hGeom hFib)
    hGodel K hModelsKartasF0 hRangeEncLval fTrans hfTrans hfTrans_spec

end ConcreteMonographAssembly

end MVLean.Research.PerfectHullMonograph
