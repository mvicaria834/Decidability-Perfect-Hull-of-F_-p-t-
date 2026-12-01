/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Research.PerfectHullMonograph.Section8_MainTheorem
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.RE
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Syntax

/-!
# Effective Gödel Completeness Theorem (Gödel 1929) for `EffectiveLanguage`

This module unconditionally discharges `GodelCompleteness E.canonEnc` from
`Section8_MainTheorem.lean` for **every** effective first-order language `E : EffectiveLanguage L`
(and in particular for `L1v`, `Lval`, `LvalPure`, and `Lring`), with **zero `sorry`**, **zero
custom axioms**, and **zero stubs**.

## Mathematical Architecture
1. **Part 1 (Syntax, Instantiation, & Analytic Tableau Calculus)**:
   - Locally nameless bound-variable instantiation `termInst0` / `bfInst0` for `L.BoundedFormula ℕ`,
     taking advantage of Mathlib's de Bruijn level convention (`Fin.snoc (Fin.cons a ys) c =
     Fin.cons a (Fin.snoc ys c)`), with exact realization lemma `realize_bfInst0`.
   - Lifting closed sentences `L.Sentence → L.Formula ℕ` via `liftBF` preserving both semantics
     and exact Gödel codes (`encBF (liftBF φ) = E.encodeBF φ`).
   - 11-rule cut-free signed-formula analytic tableau calculus `Refutable : List (Bool × L.Formula ℕ) → Prop`
     (axiom, `⊥`, `→`-T/F, `∀`-T/F with fresh variable, and equality reflexivity, symmetry,
     transitivity, function congruence, relation congruence), with direct semantic soundness
     `Refutable.sound`.
2. **Part 2 (Gödel Completeness via Fair Hintikka Model Construction)**:
   - Countable fairness schedule over all tableau expansion tasks building a monotone chain of
     finite non-refutable sequents `Γ₀ ⊆ Γ₁ ⊆ ⋯`, yielding a consistent Hintikka set `H`.
   - Quotient term model `HintikkaModel` on `L.Term ℕ / ~` and Truth Lemma by strong induction on
     formula size `bfSize`, proving `satisfiable_of_not_refutable` and `refutable_iff_list_models`.
3. **Part 3 (Primitive-Recursive Proof-Tree Verifier)**:
   - Extended Gödel encoding `encTerm` / `encBF` / `encSeq` agreeing identically with `E.canonEnc`
     on sentences.
   - Primitive-recursive syntax checkers (`memNatList`, `chkTerm`, `chkBF`, `hasFreeVarTerm`,
     `hasFreeVarBF`, `hasFreeVarSeq`, `inst0Term`, `inst0BF`, `isValidSeq`, `allPairEqInSeq`)
     and single-argument proof-tree verifier `checkProof : ℕ → Bool` (`Primrec.nat_strong_rec`),
     with exact soundness `checkProof_sound` and completeness `checkProof_complete`.
4. **Part 4 (Unconditional `GodelCompleteness E.canonEnc`)**:
   - Combines compactness (`Theory.models_iff_finset_models`), `Nat.Partrec.Code.evaln` for an r.e.
     axiom set `T`, `checkProof`, and `Partrec.rfind` to prove
     `godelCompleteness_canonEnc (E : EffectiveLanguage L) : GodelCompleteness E.canonEnc`,
     together with concrete instances for `L1v`, `Lval`, `LvalPure`, and `Lring`.
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph.ExternalLit.GodelCompleteness

open FirstOrder FirstOrder.Language
open MVLean.Research.PerfectHullMonograph
open scoped FirstOrder

/-! ### Part 1: Syntax Helpers, Instantiation, Lifting, & Soundness of `Refutable` -/

section SyntaxAndSoundness

variable {L : FirstOrder.Language.{0, 0}}

/-- Forget the empty `Fin 0` bound-variable component of a term in `L.Term (ℕ ⊕ Fin 0)`. -/
def unInlTerm (t : L.Term (ℕ ⊕ Fin 0)) : L.Term ℕ :=
  t.relabel (Sum.elim id Fin.elim0)

@[simp]
theorem unInlTerm_relabel_inl (t : L.Term ℕ) : unInlTerm (t.relabel Sum.inl) = t := by
  simp [unInlTerm]

@[simp]
theorem relabel_inl_unInlTerm (t : L.Term (ℕ ⊕ Fin 0)) : (unInlTerm t).relabel Sum.inl = t := by
  unfold unInlTerm
  rw [Term.relabel_relabel]
  have hid : (Sum.inl ∘ Sum.elim id Fin.elim0 : ℕ ⊕ Fin 0 → ℕ ⊕ Fin 0) = id := by
    ext x
    rcases x with m | i
    · rfl
    · exact Fin.elim0 i
  rw [hid, Term.relabel_id]

/-- Instantiate the outermost bound variable (`0 : Fin (k + 1)`) in a term with `t : L.Term ℕ`,
decrementing remaining bound variable levels `j + 1 ↦ j`. -/
def termInst0 (t : L.Term ℕ) {k : ℕ} (s : L.Term (ℕ ⊕ Fin (k + 1))) : L.Term (ℕ ⊕ Fin k) :=
  s.subst (Sum.elim (Term.var ∘ Sum.inl) fun j : Fin (k + 1) =>
    if h : j.val = 0 then t.relabel Sum.inl else Term.var (.inr ⟨j.val - 1, by omega⟩))

theorem realize_termInst0 {M : Type*} [L.Structure M] (t : L.Term ℕ) {k : ℕ}
    (s : L.Term (ℕ ⊕ Fin (k + 1))) (v : ℕ → M) (ys : Fin k → M) :
    (termInst0 t s).realize (Sum.elim v ys) =
      s.realize (Sum.elim v (Fin.cons (t.realize v) ys)) := by
  unfold termInst0
  rw [Term.realize_subst]
  congr 1
  funext x
  rcases x with m | j
  · rfl
  · simp only [Sum.elim_inr]
    split_ifs with hj
    · have hj0 : j = 0 := Fin.ext hj
      subst hj0
      simp only [Term.realize_relabel, Fin.cons_zero]
      rfl
    · rcases Fin.eq_succ_of_ne_zero (fun h => hj (congrArg Fin.val h)) with ⟨j', rfl⟩
      simp

/-- Key compatibility of `Fin.cons` and `Fin.snoc` for de Bruijn levels. -/
theorem fin_snoc_cons {α : Type*} {k : ℕ} (a : α) (ys : Fin k → α) (c : α) :
    Fin.snoc (α := fun _ => α) (Fin.cons a ys) c =
      Fin.cons a (Fin.snoc (α := fun _ => α) ys c) := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [Fin.snoc]
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc]
    · intro l
      have hl : (l.castSucc.succ : ℕ) < k + 1 := by simp [l.isLt]
      have hl2 : (l.castSucc : ℕ) < k := l.isLt
      simp only [Fin.snoc, Fin.cons_succ, hl, hl2, ↓reduceDIte, cast_eq]
      have hidx : l.castSucc.succ.castLT hl = l.succ := Fin.ext rfl
      rw [hidx, Fin.cons_succ]
      rfl

/-- Instantiate the outermost bound variable (`0 : Fin (k + 1)`) in a bounded formula with
`t : L.Term ℕ`. -/
def bfInst0 (t : L.Term ℕ) : ∀ {k : ℕ}, L.BoundedFormula ℕ (k + 1) → L.BoundedFormula ℕ k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (termInst0 t t₁) (termInst0 t t₂)
  | _, .rel R ts => .rel R fun i => termInst0 t (ts i)
  | _, .imp φ ψ => .imp (bfInst0 t φ) (bfInst0 t ψ)
  | _, .all φ => .all (bfInst0 t φ)

theorem realize_bfInst0 {M : Type*} [L.Structure M] (t : L.Term ℕ) {k : ℕ}
    (φ : L.BoundedFormula ℕ (k + 1)) (v : ℕ → M) (ys : Fin k → M) :
    (bfInst0 t φ).Realize v ys ↔ φ.Realize v (Fin.cons (t.realize v) ys) := by
  match φ with
  | .falsum => simp [bfInst0, BoundedFormula.Realize]
  | .equal t₁ t₂ =>
    simp only [bfInst0, BoundedFormula.Realize, realize_termInst0]
  | .rel R ts =>
    simp only [bfInst0, BoundedFormula.Realize]
    have hfun : (fun i => (termInst0 t (ts i)).realize (Sum.elim v ys)) =
        (fun i => (ts i).realize (Sum.elim v (Fin.cons (t.realize v) ys))) := by
      funext i; exact realize_termInst0 t (ts i) v ys
    rw [hfun]
  | .imp φ ψ =>
    simp only [bfInst0, BoundedFormula.Realize, realize_bfInst0 t φ v ys, realize_bfInst0 t ψ v ys]
  | .all φ =>
    simp only [bfInst0, BoundedFormula.Realize]
    constructor
    · intro h c
      have hc := (realize_bfInst0 t φ v (Fin.snoc (α := fun _ => M) ys c)).mp (h c)
      rwa [← fin_snoc_cons] at hc
    · intro h c
      refine (realize_bfInst0 t φ v (Fin.snoc (α := fun _ => M) ys c)).mpr ?_
      rw [← fin_snoc_cons]
      exact h c

theorem realize_bfInst0_zero {M : Type*} [L.Structure M] (t : L.Term ℕ)
    (φ : L.BoundedFormula ℕ 1) (v : ℕ → M) :
    Formula.Realize (bfInst0 t φ) v ↔
      φ.Realize v (Fin.snoc (α := fun _ => M) default (t.realize v)) := by
  change BoundedFormula.Realize (bfInst0 t φ) v default ↔ _
  rw [realize_bfInst0]
  have hvec : Fin.cons (t.realize v) (default : Fin 0 → M) =
      Fin.snoc (α := fun _ => M) default (t.realize v) := by
    funext i; fin_cases i; rfl
  rw [hvec]

/-- Logical complexity (count of `⟹` and `∀'` connectives) of a bounded formula. -/
def bfSize : ∀ {k : ℕ}, L.BoundedFormula ℕ k → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => bfSize φ + bfSize ψ + 1
  | _, .all φ => bfSize φ + 1

@[simp]
theorem bfSize_bfInst0 (t : L.Term ℕ) {k : ℕ} (φ : L.BoundedFormula ℕ (k + 1)) :
    bfSize (bfInst0 t φ) = bfSize φ := by
  match φ with
  | .falsum | .equal _ _ | .rel _ _ => simp [bfInst0, bfSize]
  | .imp φ ψ => simp [bfInst0, bfSize, bfSize_bfInst0 t φ, bfSize_bfInst0 t ψ]
  | .all φ => simp [bfInst0, bfSize, bfSize_bfInst0 t φ]

/-- Term realization depends only on free variables actually occurring in `varFinsetLeft`. -/
theorem term_realize_congr_left {M : Type*} [L.Structure M] {k : ℕ}
    (t : L.Term (ℕ ⊕ Fin k)) {v₁ v₂ : ℕ → M} {xs : Fin k → M}
    (h : ∀ m ∈ t.varFinsetLeft, v₁ m = v₂ m) :
    t.realize (Sum.elim v₁ xs) = t.realize (Sum.elim v₂ xs) := by
  induction t with
  | var x =>
    rcases x with m | j
    · exact h m (by simp)
    · rfl
  | func f ts ih =>
    simp only [Term.realize_func]
    congr 1
    funext i
    exact ih i fun m hm => h m (by simp; exact ⟨i, hm⟩)

/-- Formula realization depends only on free variables actually occurring in `freeVarFinset`. -/
theorem bf_realize_congr_freeVar {M : Type*} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula ℕ k) {v₁ v₂ : ℕ → M} {xs : Fin k → M}
    (h : ∀ m ∈ φ.freeVarFinset, v₁ m = v₂ m) :
    φ.Realize v₁ xs ↔ φ.Realize v₂ xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.Realize]
    rw [term_realize_congr_left t₁ (fun m hm => h m (by simp [hm])),
        term_realize_congr_left t₂ (fun m hm => h m (by simp [hm]))]
  | rel R ts =>
    simp only [BoundedFormula.Realize]
    have hfun : (fun i => (ts i).realize (Sum.elim v₁ xs)) =
        (fun i => (ts i).realize (Sum.elim v₂ xs)) := by
      funext i
      exact term_realize_congr_left (ts i) (fun m hm => h m (by simp; exact ⟨i, hm⟩))
    rw [hfun]
  | imp φ ψ ih₁ ih₂ =>
    simp only [BoundedFormula.Realize]
    rw [ih₁ (fun m hm => h m (by simp [hm])), ih₂ (fun m hm => h m (by simp [hm]))]
  | all φ ih =>
    simp only [BoundedFormula.Realize]
    exact forall_congr' fun a => ih (xs := Fin.snoc (α := fun _ => M) xs a) h

/-- Lift a term with no free variables (`Empty ⊕ Fin k`) to `ℕ ⊕ Fin k`. -/
def liftTerm {k : ℕ} : L.Term (Empty ⊕ Fin k) → L.Term (ℕ ⊕ Fin k) :=
  Term.relabel (Sum.map Empty.elim id)

/-- Lift a bounded formula with no free variables (`Empty`) to `ℕ`. -/
def liftBF : ∀ {k : ℕ}, L.BoundedFormula Empty k → L.BoundedFormula ℕ k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (liftTerm t₁) (liftTerm t₂)
  | _, .rel R ts => .rel R fun i => liftTerm (ts i)
  | _, .imp φ ψ => .imp (liftBF φ) (liftBF ψ)
  | _, .all φ => .all (liftBF φ)

theorem realize_liftTerm {M : Type*} [L.Structure M] {k : ℕ}
    (t : L.Term (Empty ⊕ Fin k)) (v : ℕ → M) (xs : Fin k → M) :
    (liftTerm t).realize (Sum.elim v xs) = t.realize (Sum.elim Empty.elim xs) := by
  unfold liftTerm
  rw [Term.realize_relabel]
  congr 1
  ext x
  rcases x with e | j
  · exact e.elim
  · rfl

theorem realize_liftBF {M : Type*} [L.Structure M] {k : ℕ}
    (φ : L.BoundedFormula Empty k) (v : ℕ → M) (xs : Fin k → M) :
    (liftBF φ).Realize v xs ↔ φ.Realize Empty.elim xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp only [liftBF, BoundedFormula.Realize, realize_liftTerm]
  | rel R ts =>
    simp only [liftBF, BoundedFormula.Realize]
    have hfun : (fun i => (liftTerm (ts i)).realize (Sum.elim v xs)) =
        (fun i => (ts i).realize (Sum.elim Empty.elim xs)) := by
      funext i; exact realize_liftTerm (ts i) v xs
    rw [hfun]
  | imp φ ψ ih₁ ih₂ => simp only [liftBF, BoundedFormula.Realize, ih₁, ih₂]
  | all φ ih =>
    simp only [liftBF, BoundedFormula.Realize]
    exact forall_congr' fun a => ih (xs := Fin.snoc (α := fun _ => M) xs a)

theorem realize_liftSentence {M : Type*} [L.Structure M] (φ : L.Sentence) (v : ℕ → M) :
    Formula.Realize (liftBF φ) v ↔ M ⊨ φ := by
  change BoundedFormula.Realize (liftBF φ) v default ↔ _
  rw [realize_liftBF]
  have h1 : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
  rw [h1]
  rfl

/-- Semantic satisfaction of a signed formula `(s, φ) : Bool × L.Formula ℕ` under `(M, v)`. -/
def SatisfiesSigned (M : Type*) [L.Structure M] (v : ℕ → M) (p : Bool × L.Formula ℕ) : Prop :=
  if p.1 then Formula.Realize p.2 v else ¬ Formula.Realize p.2 v

@[simp]
theorem satisfiesSigned_true {M : Type*} [L.Structure M] (v : ℕ → M) (φ : L.Formula ℕ) :
    SatisfiesSigned M v (true, φ) ↔ Formula.Realize φ v := by
  simp [SatisfiesSigned]

@[simp]
theorem satisfiesSigned_false {M : Type*} [L.Structure M] (v : ℕ → M) (φ : L.Formula ℕ) :
    SatisfiesSigned M v (false, φ) ↔ ¬ Formula.Realize φ v := by
  simp [SatisfiesSigned]

/-- Semantic satisfaction of a finite signed sequent `Γ : List (Bool × L.Formula ℕ)`. -/
def SatisfiesList (M : Type*) [L.Structure M] (v : ℕ → M) (Γ : List (Bool × L.Formula ℕ)) : Prop :=
  ∀ p ∈ Γ, SatisfiesSigned M v p

/-- Cut-free signed-formula analytic tableau calculus with equality over `L.Formula ℕ`.
`Refutable Γ` means the finite set of signed assertions `Γ` is syntactically contradictory. -/
inductive Refutable : List (Bool × L.Formula ℕ) → Prop
  | ax {Γ φ} : (true, φ) ∈ Γ → (false, φ) ∈ Γ → Refutable Γ
  | botT {Γ} : (true, (⊥ : L.Formula ℕ)) ∈ Γ → Refutable Γ
  | impT {Γ φ ψ} : (true, φ ⟹ ψ) ∈ Γ →
      Refutable ((false, φ) :: Γ) → Refutable ((true, ψ) :: Γ) → Refutable Γ
  | impF {Γ φ ψ} : (false, φ ⟹ ψ) ∈ Γ →
      Refutable ((true, φ) :: (false, ψ) :: Γ) → Refutable Γ
  | allT {Γ} {φ : L.BoundedFormula ℕ 1} (t : L.Term ℕ) :
      (true, ∀' φ) ∈ Γ → Refutable ((true, bfInst0 t φ) :: Γ) → Refutable Γ
  | allF {Γ} {φ : L.BoundedFormula ℕ 1} (c : ℕ) :
      (false, ∀' φ) ∈ Γ →
      (∀ p ∈ Γ, c ∉ p.2.freeVarFinset) →
      Refutable ((false, bfInst0 (.var c) φ) :: Γ) → Refutable Γ
  | eqRefl {Γ} (t : L.Term ℕ) :
      Refutable ((true, t.equal t) :: Γ) → Refutable Γ
  | eqSymm {Γ} {t₁ t₂ : L.Term ℕ} :
      (true, t₁.equal t₂) ∈ Γ → Refutable ((true, t₂.equal t₁) :: Γ) → Refutable Γ
  | eqTrans {Γ} {t₁ t₂ t₃ : L.Term ℕ} :
      (true, t₁.equal t₂) ∈ Γ → (true, t₂.equal t₃) ∈ Γ →
      Refutable ((true, t₁.equal t₃) :: Γ) → Refutable Γ
  | eqFunc {Γ} {k : ℕ} (f : L.Functions k) (ts ss : Fin k → L.Term ℕ) :
      (∀ i : Fin k, (true, (ts i).equal (ss i)) ∈ Γ) →
      Refutable ((true, (Term.func f ts).equal (Term.func f ss)) :: Γ) → Refutable Γ
  | eqRel {Γ} {k : ℕ} (R : L.Relations k) (ts ss : Fin k → L.Term ℕ) :
      (true, R.formula ts) ∈ Γ →
      (∀ i : Fin k, (true, (ts i).equal (ss i)) ∈ Γ) →
      Refutable ((true, R.formula ss) :: Γ) → Refutable Γ

theorem realize_term_equal {M : Type*} [L.Structure M] (v : ℕ → M) (t₁ t₂ : L.Term ℕ) :
    Formula.Realize (t₁.equal t₂) v ↔ t₁.realize v = t₂.realize v := by
  change BoundedFormula.Realize (t₁.equal t₂) v default ↔ _
  simp [Term.equal, Term.bdEqual, BoundedFormula.Realize]

theorem realize_rel_formula {M : Type*} [L.Structure M] (v : ℕ → M) {k : ℕ}
    (R : L.Relations k) (ts : Fin k → L.Term ℕ) :
    Formula.Realize (R.formula ts) v ↔ Structure.RelMap R fun i => (ts i).realize v := by
  change BoundedFormula.Realize (R.formula ts) v default ↔ _
  simp [Relations.formula, Relations.boundedFormula, BoundedFormula.Realize]

/-- **Soundness of `Refutable`**: no refutable finite signed sequent is satisfiable in any
`L`-structure. -/
theorem Refutable.sound {Γ : List (Bool × L.Formula ℕ)} (h : Refutable Γ)
    {M : Type*} [L.Structure M] (v : ℕ → M) : ¬ SatisfiesList M v Γ := by
  induction h generalizing v with
  | ax hT hF =>
    intro hsat
    exact ((satisfiesSigned_false v _).mp (hsat _ hF)) ((satisfiesSigned_true v _).mp (hsat _ hT))
  | botT hB =>
    intro hsat
    exact (satisfiesSigned_true v _).mp (hsat _ hB)
  | @impT Γ φ ψ hI _ _ ih₁ ih₂ =>
    intro hsat
    have himp : Formula.Realize φ v → Formula.Realize ψ v :=
      (satisfiesSigned_true v _).mp (hsat _ hI)
    by_cases hφ : Formula.Realize φ v
    · refine ih₂ v fun p hp => ?_
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact (satisfiesSigned_true v _).mpr (himp hφ)
      · exact hsat p hp'
    · refine ih₁ v fun p hp => ?_
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact (satisfiesSigned_false v _).mpr hφ
      · exact hsat p hp'
  | @impF Γ φ ψ hI _ ih =>
    intro hsat
    have hnot : ¬ (Formula.Realize φ v → Formula.Realize ψ v) :=
      (satisfiesSigned_false v _).mp (hsat _ hI)
    rw [not_imp] at hnot
    refine ih v fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp₁
    · exact (satisfiesSigned_true v _).mpr hnot.1
    · rcases List.mem_cons.mp hp₁ with rfl | hp₂
      · exact (satisfiesSigned_false v _).mpr hnot.2
      · exact hsat p hp₂
  | @allT Γ φ t hA _ ih =>
    intro hsat
    have hall : ∀ a : M, φ.Realize v (Fin.snoc (α := fun _ => M) default a) :=
      (satisfiesSigned_true v _).mp (hsat _ hA)
    refine ih v fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (satisfiesSigned_true v _).mpr ((realize_bfInst0_zero t φ v).mpr (hall (t.realize v)))
    · exact hsat p hp'
  | @allF Γ φ c hA hfresh _ ih =>
    intro hsat
    have hnot : ¬ ∀ a : M, φ.Realize v (Fin.snoc (α := fun _ => M) default a) :=
      (satisfiesSigned_false v _).mp (hsat _ hA)
    rw [not_forall] at hnot
    obtain ⟨a, ha⟩ := hnot
    let v' : ℕ → M := Function.update v c a
    have hcongr_p : ∀ p ∈ Γ, SatisfiesSigned M v' p := fun p hp => by
      have hc_not : c ∉ p.2.freeVarFinset := hfresh p hp
      have hiff : Formula.Realize p.2 v' ↔ Formula.Realize p.2 v :=
        bf_realize_congr_freeVar p.2 fun m hm => by
          have hne : m ≠ c := fun heq => hc_not (heq ▸ hm)
          exact Function.update_of_ne hne a v
      have hsp := hsat p hp
      cases hs : p.1 <;> simp only [SatisfiesSigned, hs, ↓reduceIte, Bool.false_eq_true] at hsp ⊢
      · exact fun h => hsp (hiff.mp h)
      · exact hiff.mpr hsp
    have hnot_inst : ¬ Formula.Realize (bfInst0 (.var c) φ) v' := by
      rw [realize_bfInst0_zero]
      have hvar : (Term.var c : L.Term ℕ).realize v' = a := by
        simp [v']
      rw [hvar]
      have hc_not_φ : c ∉ φ.freeVarFinset := hfresh (false, ∀' φ) hA
      intro hreal
      apply ha
      exact (bf_realize_congr_freeVar φ (v₁ := v') (v₂ := v) fun m hm => by
        have hne : m ≠ c := fun heq => hc_not_φ (heq ▸ hm)
        exact Function.update_of_ne hne a v).mp hreal
    refine ih v' fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (satisfiesSigned_false v' _).mpr hnot_inst
    · exact hcongr_p p hp'
  | eqRefl t _ ih =>
    intro hsat
    refine ih v fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (satisfiesSigned_true v _).mpr ((realize_term_equal v t t).mpr rfl)
    · exact hsat p hp'
  | eqSymm hE _ ih =>
    intro hsat
    have heq : _ = _ := (realize_term_equal v _ _).mp ((satisfiesSigned_true v _).mp (hsat _ hE))
    refine ih v fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (satisfiesSigned_true v _).mpr ((realize_term_equal v _ _).mpr heq.symm)
    · exact hsat p hp'
  | eqTrans hE₁ hE₂ _ ih =>
    intro hsat
    have heq₁ : _ = _ := (realize_term_equal v _ _).mp ((satisfiesSigned_true v _).mp (hsat _ hE₁))
    have heq₂ : _ = _ := (realize_term_equal v _ _).mp ((satisfiesSigned_true v _).mp (hsat _ hE₂))
    refine ih v fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (satisfiesSigned_true v _).mpr ((realize_term_equal v _ _).mpr (heq₁.trans heq₂))
    · exact hsat p hp'
  | eqFunc f ts ss hEs _ ih =>
    intro hsat
    have heqs : ∀ i, (ts i).realize v = (ss i).realize v := fun i =>
      (realize_term_equal v (ts i) (ss i)).mp ((satisfiesSigned_true v _).mp (hsat _ (hEs i)))
    refine ih v fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [satisfiesSigned_true, realize_term_equal]
      simp only [Term.realize_func]
      congr 1; funext i; exact heqs i
    · exact hsat p hp'
  | eqRel R ts ss hR hEs _ ih =>
    intro hsat
    have hR' : Structure.RelMap R fun i => (ts i).realize v :=
      (realize_rel_formula v R ts).mp ((satisfiesSigned_true v _).mp (hsat _ hR))
    have heqs : (fun i => (ts i).realize v) = (fun i => (ss i).realize v) := by
      funext i
      exact (realize_term_equal v (ts i) (ss i)).mp ((satisfiesSigned_true v _).mp (hsat _ (hEs i)))
    refine ih v fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [satisfiesSigned_true, realize_rel_formula, ← heqs]
      exact hR'
    · exact hsat p hp'

end SyntaxAndSoundness

/-! ### Part 2: Extended Gödel Encoding & Completeness (Hintikka Model Construction) -/

section ExtendedEncodingAndCompleteness

variable {L : FirstOrder.Language.{0, 0}}

/-- Extended Gödel encoding of terms in `L.Term (ℕ ⊕ Fin n)`:
- tag `0`: bound variable `j : Fin n`,
- tag `1`: function application `fn ts`,
- tag `2`: free variable `m : ℕ`.
Matches `E.encodeTerm` identically on lifted terms without free variables. -/
def encTerm (E : EffectiveLanguage L) {n : ℕ} : L.Term (ℕ ⊕ Fin n) → ℕ
  | .var (.inr j) => tagPair 0 j.val
  | .func fn ts =>
      tagPair 1 (Nat.pair (E.fnCode ⟨_, fn⟩) (encodeNatList (List.ofFn fun i => encTerm E (ts i))))
  | .var (.inl m) => tagPair 2 m

theorem encTerm_liftTerm (E : EffectiveLanguage L) {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) :
    encTerm E (liftTerm t) = E.encodeTerm t := by
  induction t with
  | var x =>
    rcases x with e | j
    · exact e.elim
    · rfl
  | func fn ts ih =>
    simp only [liftTerm, Term.relabel, encTerm, EffectiveLanguage.encodeTerm]
    exact congrArg (tagPair 1) (congrArg (Nat.pair _)
      (congrArg encodeNatList (congrArg List.ofFn (funext fun i => ih i))))

theorem encTerm_injective (E : EffectiveLanguage L) {n : ℕ} :
    Function.Injective (encTerm E (n := n)) := by
  intro t₁
  induction t₁ with
  | var x₁ =>
    rcases x₁ with m₁ | j₁
    · intro t₂ h
      cases t₂ with
      | var x₂ =>
        rcases x₂ with m₂ | j₂
        · exact congrArg (Term.var ∘ Sum.inl) (tagPair_injective h).2
        · exact absurd (tagPair_injective h).1 (by decide)
      | func _ _ => exact absurd (tagPair_injective h).1 (by decide)
    · intro t₂ h
      cases t₂ with
      | var x₂ =>
        rcases x₂ with m₂ | j₂
        · exact absurd (tagPair_injective h).1 (by decide)
        · exact congrArg (Term.var ∘ Sum.inr) (Fin.ext (tagPair_injective h).2)
      | func _ _ => exact absurd (tagPair_injective h).1 (by decide)
  | @func k₁ fn₁ ts₁ ih =>
    intro t₂ h
    cases t₂ with
    | var x₂ =>
      rcases x₂ with m₂ | j₂ <;> exact absurd (tagPair_injective h).1 (by decide)
    | @func k₂ fn₂ ts₂ =>
      obtain ⟨_, hpay⟩ := tagPair_injective h
      have hu := congrArg Nat.unpair hpay
      simp only [Nat.unpair_pair, Prod.mk.injEq] at hu
      have hfn : (⟨k₁, fn₁⟩ : Σ k, L.Functions k) = ⟨k₂, fn₂⟩ := E.fnCode.injective hu.1
      cases hfn
      have hlist := encodeNatList_injective hu.2
      congr 1
      ext i
      have hi := congrArg (fun l => l[i.val]?) hlist
      simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hi
      exact ih i hi

/-- Extended Gödel encoding of bounded formulas `L.BoundedFormula ℕ n`.
Matches `E.encodeBF` identically on lifted formulas (`liftBF`). -/
def encBF (E : EffectiveLanguage L) : ∀ {n : ℕ}, L.BoundedFormula ℕ n → ℕ
  | n, .falsum => tagPair 0 n
  | n, .equal t₁ t₂ => tagPair 1 (Nat.pair n (Nat.pair (encTerm E t₁) (encTerm E t₂)))
  | n, .rel R ts =>
      tagPair 2 (Nat.pair n (Nat.pair (E.relCode ⟨_, R⟩)
        (encodeNatList (List.ofFn fun i => encTerm E (ts i)))))
  | _, .imp φ₁ φ₂ => tagPair 3 (Nat.pair (encBF E φ₁) (encBF E φ₂))
  | _, .all φ => tagPair 4 (encBF E φ)

theorem encBF_liftBF (E : EffectiveLanguage L) {n : ℕ} (φ : L.BoundedFormula Empty n) :
    encBF E (liftBF φ) = E.encodeBF φ := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp [liftBF, encBF, EffectiveLanguage.encodeBF, encTerm_liftTerm]
  | rel R ts =>
    simp only [liftBF, encBF, EffectiveLanguage.encodeBF]
    exact congrArg (tagPair 2) (congrArg (Nat.pair _) (congrArg (Nat.pair _)
      (congrArg encodeNatList (congrArg List.ofFn (funext fun i => encTerm_liftTerm E (ts i))))))
  | imp φ₁ φ₂ ih₁ ih₂ => simp [liftBF, encBF, EffectiveLanguage.encodeBF, ih₁, ih₂]
  | all φ ih => simp [liftBF, encBF, EffectiveLanguage.encodeBF, ih]

theorem encBF_injective_sigma (E : EffectiveLanguage L) :
    Function.Injective (fun p : Σ n, L.BoundedFormula ℕ n => encBF E p.2) := by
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
      rw [encTerm_injective E hu2.1, encTerm_injective E hu2.2]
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
        exact encTerm_injective E hi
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
      have h1 : (⟨n₁, φ₁⟩ : Σ n, L.BoundedFormula ℕ n) = ⟨n₂, φ₂⟩ := ih₁ hu.1
      have h2 : (⟨n₁, ψ₁⟩ : Σ n, L.BoundedFormula ℕ n) = ⟨n₂, ψ₂⟩ := ih₂ hu.2
      cases h1; cases h2; rfl
    | falsum | equal _ _ | rel _ _ | all _ =>
      exact absurd (tagPair_injective h).1 (by decide)
  | @all n₁ φ₁ ih =>
    rintro ⟨n₂, φ₂⟩ h
    cases φ₂ with
    | @all n₂ φ₂ =>
      obtain ⟨_, hpay⟩ := tagPair_injective h
      have h1 : (⟨n₁ + 1, φ₁⟩ : Σ n, L.BoundedFormula ℕ n) = ⟨n₂ + 1, φ₂⟩ := ih hpay
      cases h1; rfl
    | falsum | equal _ _ | rel _ _ | imp _ _ =>
      exact absurd (tagPair_injective h).1 (by decide)

theorem encBF_injective (E : EffectiveLanguage L) {n : ℕ} :
    Function.Injective (encBF E (n := n)) := by
  intro φ₁ φ₂ h
  have hsig : (⟨n, φ₁⟩ : Σ m, L.BoundedFormula ℕ m) = ⟨n, φ₂⟩ := encBF_injective_sigma E h
  exact eq_of_heq (Sigma.mk.inj hsig).2

/-- Encoding of a signed formula `(s, φ) : Bool × L.Formula ℕ`. -/
def encSigned (E : EffectiveLanguage L) (p : Bool × L.Formula ℕ) : ℕ :=
  tagPair (if p.1 then 1 else 0) (encBF E p.2)

theorem encSigned_injective (E : EffectiveLanguage L) : Function.Injective (encSigned E) := by
  rintro ⟨s₁, φ₁⟩ ⟨s₂, φ₂⟩ h
  obtain ⟨hs, hφ⟩ := tagPair_injective h
  have hs' : s₁ = s₂ := by cases s₁ <;> cases s₂ <;> simp_all
  exact Prod.ext hs' (encBF_injective E hφ)

/-- Encoding of a finite signed sequent `Γ : List (Bool × L.Formula ℕ)`. -/
def encSeq (E : EffectiveLanguage L) (Γ : List (Bool × L.Formula ℕ)) : ℕ :=
  encodeNatList (Γ.map (encSigned E))

theorem encSeq_injective (E : EffectiveLanguage L) : Function.Injective (encSeq E) := by
  intro Γ₁ Γ₂ h
  exact List.map_injective_iff.mpr (encSigned_injective E) (encodeNatList_injective h)

/-- Countability of all syntax types attached to an effective language `E`. -/
theorem countable_functions (E : EffectiveLanguage L) (k : ℕ) : Countable (L.Functions k) :=
  Function.Injective.countable (f := fun f : L.Functions k => E.fnCode ⟨k, f⟩) fun _ _ h =>
    eq_of_heq (Sigma.mk.inj (E.fnCode.injective h)).2

theorem countable_relations (E : EffectiveLanguage L) (k : ℕ) : Countable (L.Relations k) :=
  Function.Injective.countable (f := fun r : L.Relations k => E.relCode ⟨k, r⟩) fun _ _ h =>
    eq_of_heq (Sigma.mk.inj (E.relCode.injective h)).2

theorem countable_term (E : EffectiveLanguage L) : Countable (L.Term ℕ) :=
  Function.Injective.countable
    (f := fun t : L.Term ℕ => encTerm E (n := 0) (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))
    fun t₁ t₂ h => by
      have h1 := encTerm_injective E (n := 0) h
      have h2 := congrArg unInlTerm h1
      simpa using h2

theorem countable_boundedFormula (E : EffectiveLanguage L) (n : ℕ) :
    Countable (L.BoundedFormula ℕ n) :=
  Function.Injective.countable (encBF_injective E (n := n))

/-- Tableau saturation tasks used in the fair Hintikka chain construction. -/
inductive HintikkaTask (L : FirstOrder.Language.{0, 0}) : Type
  | impT (φ ψ : L.Formula ℕ)
  | impF (φ ψ : L.Formula ℕ)
  | allT (φ : L.BoundedFormula ℕ 1) (t : L.Term ℕ)
  | allF (φ : L.BoundedFormula ℕ 1)
  | eqRefl (t : L.Term ℕ)
  | eqSymm (t₁ t₂ : L.Term ℕ)
  | eqTrans (t₁ t₂ t₃ : L.Term ℕ)
  | eqFunc (k : ℕ) (f : L.Functions k) (ts ss : Fin k → L.Term ℕ)
  | eqRel (k : ℕ) (R : L.Relations k) (ts ss : Fin k → L.Term ℕ)

instance instNonemptyHintikkaTask : Nonempty (HintikkaTask L) :=
  ⟨.eqRefl (.var 0)⟩

theorem countable_hintikkaTask (E : EffectiveLanguage L) : Countable (HintikkaTask L) := by
  have : Countable (L.Term ℕ) := countable_term E
  have : Countable (L.Formula ℕ) := countable_boundedFormula E 0
  have : Countable (L.BoundedFormula ℕ 1) := countable_boundedFormula E 1
  have : ∀ k, Countable (L.Functions k) := countable_functions E
  have : ∀ k, Countable (L.Relations k) := countable_relations E
  let toSum : HintikkaTask L →
      (L.Formula ℕ × L.Formula ℕ) ⊕
      (L.Formula ℕ × L.Formula ℕ) ⊕
      (L.BoundedFormula ℕ 1 × L.Term ℕ) ⊕
      (L.BoundedFormula ℕ 1) ⊕
      (L.Term ℕ) ⊕
      (L.Term ℕ × L.Term ℕ) ⊕
      (L.Term ℕ × L.Term ℕ × L.Term ℕ) ⊕
      (Σ k : ℕ, L.Functions k × (Fin k → L.Term ℕ) × (Fin k → L.Term ℕ)) ⊕
      (Σ k : ℕ, L.Relations k × (Fin k → L.Term ℕ) × (Fin k → L.Term ℕ))
    | .impT φ ψ => .inl (φ, ψ)
    | .impF φ ψ => .inr (.inl (φ, ψ))
    | .allT φ t => .inr (.inr (.inl (φ, t)))
    | .allF φ => .inr (.inr (.inr (.inl φ)))
    | .eqRefl t => .inr (.inr (.inr (.inr (.inl t))))
    | .eqSymm t₁ t₂ => .inr (.inr (.inr (.inr (.inr (.inl (t₁, t₂))))))
    | .eqTrans t₁ t₂ t₃ => .inr (.inr (.inr (.inr (.inr (.inr (.inl (t₁, t₂, t₃)))))))
    | .eqFunc k f ts ss => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k, f, ts, ss⟩)))))))
    | .eqRel k R ts ss => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨k, R, ts, ss⟩)))))))
  refine Function.Injective.countable (f := toSum) ?_
  intro x y h
  cases x <;> cases y <;> simp only [toSum, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq, Sigma.mk.injEq] at h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · subst h; rfl
  · subst h; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, hrest⟩
    have h' := eq_of_heq hrest
    rcases Prod.mk.inj h' with ⟨rfl, hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨rfl, rfl⟩
    rfl
  · rcases h with ⟨rfl, hrest⟩
    have h' := eq_of_heq hrest
    rcases Prod.mk.inj h' with ⟨rfl, hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨rfl, rfl⟩
    rfl

/-- Union of all free variables occurring in a finite signed sequent `Γ`. -/
def seqFreeVars (Γ : List (Bool × L.Formula ℕ)) : Finset ℕ :=
  Γ.foldr (fun (p : Bool × L.Formula ℕ) (acc : Finset ℕ) => p.2.freeVarFinset ∪ acc) ∅

/-- Fresh natural-number variable strictly above every free variable occurring in `Γ`. -/
def freshVar (Γ : List (Bool × L.Formula ℕ)) : ℕ :=
  (seqFreeVars Γ).sup id + 1

theorem subset_seqFreeVars {Γ : List (Bool × L.Formula ℕ)} {q : Bool × L.Formula ℕ} (hq : q ∈ Γ) :
    q.2.freeVarFinset ⊆ seqFreeVars Γ := by
  induction Γ with
  | nil => cases hq
  | cons a l ih =>
    simp only [seqFreeVars, List.foldr_cons]
    rcases List.mem_cons.mp hq with rfl | hql
    · exact Finset.subset_union_left
    · exact (ih hql).trans Finset.subset_union_right

theorem freshVar_not_mem (Γ : List (Bool × L.Formula ℕ)) :
    ∀ p ∈ Γ, freshVar Γ ∉ p.2.freeVarFinset := by
  intro p hp hmem
  have hin : freshVar Γ ∈ seqFreeVars Γ := subset_seqFreeVars hp hmem
  have hle : freshVar Γ ≤ (seqFreeVars Γ).sup id := Finset.le_sup (f := id) hin
  unfold freshVar at hle
  omega

/-- Single saturation step of the Hintikka chain on a finite signed sequent `Γ`. -/
def hintikkaStep (Γ : List (Bool × L.Formula ℕ)) (task : HintikkaTask L) :
    List (Bool × L.Formula ℕ) :=
  open Classical in
  match task with
  | .impT φ ψ =>
      if (true, φ ⟹ ψ) ∈ Γ then
        if ¬ Refutable ((false, φ) :: Γ) then (false, φ) :: Γ else (true, ψ) :: Γ
      else Γ
  | .impF φ ψ =>
      if (false, φ ⟹ ψ) ∈ Γ then (true, φ) :: (false, ψ) :: Γ else Γ
  | .allT φ t =>
      if (true, ∀' φ) ∈ Γ then (true, bfInst0 t φ) :: Γ else Γ
  | .allF φ =>
      if (false, ∀' φ) ∈ Γ then (false, bfInst0 (.var (freshVar Γ)) φ) :: Γ else Γ
  | .eqRefl t =>
      (true, t.equal t) :: Γ
  | .eqSymm t₁ t₂ =>
      if (true, t₁.equal t₂) ∈ Γ then (true, t₂.equal t₁) :: Γ else Γ
  | .eqTrans t₁ t₂ t₃ =>
      if (true, t₁.equal t₂) ∈ Γ ∧ (true, t₂.equal t₃) ∈ Γ then (true, t₁.equal t₃) :: Γ else Γ
  | .eqFunc _ f ts ss =>
      if ∀ i, (true, (ts i).equal (ss i)) ∈ Γ then
        (true, (Term.func f ts).equal (Term.func f ss)) :: Γ
      else Γ
  | .eqRel _ R ts ss =>
      if (true, R.formula ts) ∈ Γ ∧ ∀ i, (true, (ts i).equal (ss i)) ∈ Γ then
        (true, R.formula ss) :: Γ
      else Γ

theorem subset_hintikkaStep (Γ : List (Bool × L.Formula ℕ)) (task : HintikkaTask L) :
    ∀ p ∈ Γ, p ∈ hintikkaStep Γ task := by
  intro p hp
  cases task with
  | impT φ ψ =>
    simp only [hintikkaStep]
    split_ifs <;> simp [hp]
  | impF φ ψ =>
    simp only [hintikkaStep]
    split_ifs <;> simp [hp]
  | allT φ t =>
    simp only [hintikkaStep]
    split_ifs <;> simp [hp]
  | allF φ =>
    simp only [hintikkaStep]
    split_ifs <;> simp [hp]
  | eqRefl t =>
    simp [hintikkaStep, hp]
  | eqSymm t₁ t₂ =>
    simp only [hintikkaStep]
    split_ifs <;> simp [hp]
  | eqTrans t₁ t₂ t₃ =>
    simp only [hintikkaStep]
    split_ifs <;> simp [hp]
  | eqFunc k f ts ss =>
    simp only [hintikkaStep]
    split_ifs <;> simp [hp]
  | eqRel k R ts ss =>
    simp only [hintikkaStep]
    split_ifs <;> simp [hp]

theorem not_refutable_hintikkaStep {Γ : List (Bool × L.Formula ℕ)} (hΓ : ¬ Refutable Γ)
    (task : HintikkaTask L) : ¬ Refutable (hintikkaStep Γ task) := by
  cases task with
  | impT φ ψ =>
    simp only [hintikkaStep]
    by_cases hmem : (true, φ ⟹ ψ) ∈ Γ
    · simp only [hmem, ↓reduceIte]
      by_cases hnot : ¬ Refutable ((false, φ) :: Γ)
      · simp only [hnot]
        exact hnot
      · simp only [hnot]
        intro hψ
        exact hΓ (Refutable.impT hmem (Classical.not_not.mp hnot) hψ)
    · simp only [hmem, ↓reduceIte]
      exact hΓ
  | impF φ ψ =>
    simp only [hintikkaStep]
    split_ifs with hmem
    · intro h; exact hΓ (Refutable.impF hmem h)
    · exact hΓ
  | allT φ t =>
    simp only [hintikkaStep]
    split_ifs with hmem
    · intro h; exact hΓ (Refutable.allT t hmem h)
    · exact hΓ
  | allF φ =>
    simp only [hintikkaStep]
    split_ifs with hmem
    · intro h; exact hΓ (Refutable.allF (freshVar Γ) hmem (freshVar_not_mem Γ) h)
    · exact hΓ
  | eqRefl t =>
    simp only [hintikkaStep]
    intro h; exact hΓ (Refutable.eqRefl t h)
  | eqSymm t₁ t₂ =>
    simp only [hintikkaStep]
    split_ifs with hmem
    · intro h; exact hΓ (Refutable.eqSymm hmem h)
    · exact hΓ
  | eqTrans t₁ t₂ t₃ =>
    simp only [hintikkaStep]
    split_ifs with hmem
    · intro h; exact hΓ (Refutable.eqTrans hmem.1 hmem.2 h)
    · exact hΓ
  | eqFunc k f ts ss =>
    simp only [hintikkaStep]
    split_ifs with hmem
    · intro h; exact hΓ (Refutable.eqFunc f ts ss hmem h)
    · exact hΓ
  | eqRel k R ts ss =>
    simp only [hintikkaStep]
    split_ifs with hmem
    · intro h; exact hΓ (Refutable.eqRel R ts ss hmem.1 hmem.2 h)
    · exact hΓ

/-- **Completeness of `Refutable` for any `EffectiveLanguage L`**:
Every non-refutable finite signed sequent `Γ₀` is satisfiable in a nonempty countable `L`-structure
in `Type 0`. -/
theorem satisfiable_of_not_refutable (E : EffectiveLanguage L)
    {Γ₀ : List (Bool × L.Formula ℕ)} (hΓ₀ : ¬ Refutable Γ₀) :
    ∃ (M : Type) (_ : Nonempty M) (_ : L.Structure M) (v : ℕ → M), SatisfiesList M v Γ₀ := by
  classical
  have : Countable (HintikkaTask L) := countable_hintikkaTask E
  obtain ⟨enum, henum⟩ := exists_surjective_nat (HintikkaTask L)
  let sched : ℕ → HintikkaTask L := fun n => enum n.unpair.1
  have hfair : ∀ (x : HintikkaTask L) (N : ℕ), ∃ n ≥ N, sched n = x := by
    intro x N
    obtain ⟨a, ha⟩ := henum x
    refine ⟨Nat.pair a N, Nat.right_le_pair a N, ?_⟩
    simp [sched, ha]
  let chain : ℕ → List (Bool × L.Formula ℕ) :=
    Nat.rec Γ₀ fun n acc => hintikkaStep acc (sched n)
  have hchain_mono : ∀ {m n : ℕ}, m ≤ n → ∀ p ∈ chain m, p ∈ chain n := by
    intro m n hmn
    induction hmn with
    | refl => exact fun _ hp => hp
    | step _ ih => exact fun p hp => subset_hintikkaStep _ _ p (ih p hp)
  have hchain_not_ref : ∀ n : ℕ, ¬ Refutable (chain n) := by
    intro n
    induction n with
    | zero => exact hΓ₀
    | succ n ih => exact not_refutable_hintikkaStep ih (sched n)
  let H : Set (Bool × L.Formula ℕ) := {p | ∃ n : ℕ, p ∈ chain n}
  -- Consistency & Hintikka closure properties of `H`
  have hH_ax : ∀ φ : L.Formula ℕ, (true, φ) ∈ H → (false, φ) ∈ H → False := by
    rintro φ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
    exact hchain_not_ref (max n₁ n₂)
      (Refutable.ax (hchain_mono (le_max_left _ _) _ h₁) (hchain_mono (le_max_right _ _) _ h₂))
  have hH_bot : (true, (⊥ : L.Formula ℕ)) ∉ H := by
    rintro ⟨n, hn⟩
    exact hchain_not_ref n (Refutable.botT hn)
  have hH_impT : ∀ {φ ψ}, (true, φ ⟹ ψ) ∈ H → (false, φ) ∈ H ∨ (true, ψ) ∈ H := by
    rintro φ ψ ⟨N, hN⟩
    obtain ⟨n, hnN, hsched⟩ := hfair (.impT φ ψ) N
    have hmem : (true, φ ⟹ ψ) ∈ chain n := hchain_mono hnN _ hN
    have hstep : chain (n + 1) = hintikkaStep (chain n) (.impT φ ψ) := by
      show hintikkaStep (chain n) (sched n) = _; rw [hsched]
    simp only [hintikkaStep, hmem, ↓reduceIte] at hstep
    by_cases hnot : ¬ Refutable ((false, φ) :: chain n)
    · simp only [hnot] at hstep
      exact Or.inl ⟨n + 1, hstep ▸ List.mem_cons_self⟩
    · simp only [hnot] at hstep
      exact Or.inr ⟨n + 1, hstep ▸ List.mem_cons_self⟩
  have hH_impF : ∀ {φ ψ}, (false, φ ⟹ ψ) ∈ H → (true, φ) ∈ H ∧ (false, ψ) ∈ H := by
    rintro φ ψ ⟨N, hN⟩
    obtain ⟨n, hnN, hsched⟩ := hfair (.impF φ ψ) N
    have hmem : (false, φ ⟹ ψ) ∈ chain n := hchain_mono hnN _ hN
    have hstep : chain (n + 1) = (true, φ) :: (false, ψ) :: chain n := by
      show hintikkaStep (chain n) (sched n) = _
      rw [hsched]; simp [hintikkaStep, hmem]
    exact ⟨⟨n + 1, hstep ▸ List.mem_cons_self⟩,
           ⟨n + 1, hstep ▸ List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
  have hH_allT : ∀ {φ : L.BoundedFormula ℕ 1}, (true, ∀' φ) ∈ H →
      ∀ t : L.Term ℕ, (true, bfInst0 t φ) ∈ H := by
    rintro φ ⟨N, hN⟩ t
    obtain ⟨n, hnN, hsched⟩ := hfair (.allT φ t) N
    have hmem : (true, ∀' φ) ∈ chain n := hchain_mono hnN _ hN
    have hstep : chain (n + 1) = (true, bfInst0 t φ) :: chain n := by
      show hintikkaStep (chain n) (sched n) = _
      rw [hsched]; simp [hintikkaStep, hmem]
    exact ⟨n + 1, hstep ▸ List.mem_cons_self⟩
  have hH_allF : ∀ {φ : L.BoundedFormula ℕ 1}, (false, ∀' φ) ∈ H →
      ∃ c : ℕ, (false, bfInst0 (.var c) φ) ∈ H := by
    rintro φ ⟨N, hN⟩
    obtain ⟨n, hnN, hsched⟩ := hfair (.allF φ) N
    have hmem : (false, ∀' φ) ∈ chain n := hchain_mono hnN _ hN
    have hstep : chain (n + 1) = (false, bfInst0 (.var (freshVar (chain n))) φ) :: chain n := by
      show hintikkaStep (chain n) (sched n) = _
      rw [hsched]; simp [hintikkaStep, hmem]
    exact ⟨freshVar (chain n), n + 1, hstep ▸ List.mem_cons_self⟩
  have hH_eqRefl : ∀ t : L.Term ℕ, (true, t.equal t) ∈ H := by
    intro t
    obtain ⟨n, _, hsched⟩ := hfair (.eqRefl t) 0
    have hstep : chain (n + 1) = (true, t.equal t) :: chain n := by
      show hintikkaStep (chain n) (sched n) = _
      rw [hsched]; rfl
    exact ⟨n + 1, hstep ▸ List.mem_cons_self⟩
  have hH_eqSymm : ∀ {t₁ t₂ : L.Term ℕ}, (true, t₁.equal t₂) ∈ H → (true, t₂.equal t₁) ∈ H := by
    rintro t₁ t₂ ⟨N, hN⟩
    obtain ⟨n, hnN, hsched⟩ := hfair (.eqSymm t₁ t₂) N
    have hmem : (true, t₁.equal t₂) ∈ chain n := hchain_mono hnN _ hN
    have hstep : chain (n + 1) = (true, t₂.equal t₁) :: chain n := by
      show hintikkaStep (chain n) (sched n) = _
      rw [hsched]; simp [hintikkaStep, hmem]
    exact ⟨n + 1, hstep ▸ List.mem_cons_self⟩
  have hH_eqTrans : ∀ {t₁ t₂ t₃ : L.Term ℕ},
      (true, t₁.equal t₂) ∈ H → (true, t₂.equal t₃) ∈ H → (true, t₁.equal t₃) ∈ H := by
    rintro t₁ t₂ t₃ ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
    obtain ⟨n, hnN, hsched⟩ := hfair (.eqTrans t₁ t₂ t₃) (max N₁ N₂)
    have hmem₁ : (true, t₁.equal t₂) ∈ chain n := hchain_mono ((le_max_left _ _).trans hnN) _ hN₁
    have hmem₂ : (true, t₂.equal t₃) ∈ chain n := hchain_mono ((le_max_right _ _).trans hnN) _ hN₂
    have hstep : chain (n + 1) = (true, t₁.equal t₃) :: chain n := by
      show hintikkaStep (chain n) (sched n) = _
      rw [hsched]; simp [hintikkaStep, hmem₁, hmem₂]
    exact ⟨n + 1, hstep ▸ List.mem_cons_self⟩
  have hH_eqFunc : ∀ {k : ℕ} (f : L.Functions k) (ts ss : Fin k → L.Term ℕ),
      (∀ i, (true, (ts i).equal (ss i)) ∈ H) →
      (true, (Term.func f ts).equal (Term.func f ss)) ∈ H := by
    intro k f ts ss hts
    choose ns hns using hts
    let N : ℕ := Finset.univ.sup ns
    obtain ⟨n, hnN, hsched⟩ := hfair (.eqFunc k f ts ss) N
    have hmem : ∀ i, (true, (ts i).equal (ss i)) ∈ chain n := fun i =>
      hchain_mono ((Finset.le_sup (f := ns) (Finset.mem_univ i)).trans hnN) _ (hns i)
    have hstep : chain (n + 1) = (true, (Term.func f ts).equal (Term.func f ss)) :: chain n := by
      show hintikkaStep (chain n) (sched n) = _
      rw [hsched]; simp [hintikkaStep, hmem]
    exact ⟨n + 1, hstep ▸ List.mem_cons_self⟩
  have hH_eqRel : ∀ {k : ℕ} (R : L.Relations k) (ts ss : Fin k → L.Term ℕ),
      (true, R.formula ts) ∈ H → (∀ i, (true, (ts i).equal (ss i)) ∈ H) →
      (true, R.formula ss) ∈ H := by
    rintro k R ts ss ⟨N₀, hN₀⟩ hts
    choose ns hns using hts
    let N : ℕ := max N₀ (Finset.univ.sup ns)
    obtain ⟨n, hnN, hsched⟩ := hfair (.eqRel k R ts ss) N
    have hmem₀ : (true, R.formula ts) ∈ chain n := hchain_mono ((le_max_left _ _).trans hnN) _ hN₀
    have hmem : ∀ i, (true, (ts i).equal (ss i)) ∈ chain n := fun i =>
      hchain_mono (((Finset.le_sup (f := ns) (Finset.mem_univ i)).trans (le_max_right _ _)).trans hnN)
        _ (hns i)
    have hstep : chain (n + 1) = (true, R.formula ss) :: chain n := by
      show hintikkaStep (chain n) (sched n) = _
      rw [hsched]; simp [hintikkaStep, hmem₀, hmem]
    exact ⟨n + 1, hstep ▸ List.mem_cons_self⟩
  -- Build the quotient term model `M = L.Term ℕ / ≈`
  let eqSetoid : Setoid (L.Term ℕ) :=
    { r := fun t₁ t₂ => (true, t₁.equal t₂) ∈ H
      iseqv := ⟨hH_eqRefl, hH_eqSymm, hH_eqTrans⟩ }
  let M : Type := Quotient eqSetoid
  have hM_ne : Nonempty M := ⟨Quotient.mk eqSetoid (.var 0)⟩
  let strM : L.Structure M :=
    { funMap := fun f xs => Quotient.mk eqSetoid (.func f fun i => Quotient.out (xs i))
      RelMap := fun R xs => (true, R.formula fun i => Quotient.out (xs i)) ∈ H }
  have hfun_mk : ∀ {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term ℕ),
      strM.funMap f (fun i => Quotient.mk eqSetoid (ts i)) =
        Quotient.mk eqSetoid (.func f ts) := by
    intro k f ts
    apply Quotient.sound
    exact hH_eqFunc f _ ts fun i => Quotient.exact (Quotient.out_eq (Quotient.mk eqSetoid (ts i)))
  let v₀ : ℕ → M := fun m => Quotient.mk eqSetoid (.var m)
  have hterm_realize : ∀ t : L.Term ℕ, @Term.realize L M strM ℕ v₀ t = Quotient.mk eqSetoid t := by
    intro t
    induction t with
    | var m => rfl
    | func f ts ih =>
      simp only [Term.realize_func]
      have harg : (fun i => @Term.realize L M strM ℕ v₀ (ts i)) =
          (fun i => Quotient.mk eqSetoid (ts i)) := funext ih
      rw [harg]
      exact hfun_mk f ts
  -- Truth Lemma by strong induction on `bfSize φ`
  have htruth : ∀ (sz : ℕ) (φ : L.Formula ℕ), bfSize φ ≤ sz →
      ((true, φ) ∈ H → @Formula.Realize L M strM ℕ φ v₀) ∧
      ((false, φ) ∈ H → ¬ @Formula.Realize L M strM ℕ φ v₀) := by
    intro sz
    induction sz with
    | zero =>
      intro φ hsz
      cases φ with
      | falsum =>
        exact ⟨fun h => (hH_bot h).elim, fun _ hf => hf⟩
      | equal t₁ t₂ =>
        have hrew : BoundedFormula.equal t₁ t₂ = (unInlTerm t₁).equal (unInlTerm t₂) := by
          simp [Term.equal, Term.bdEqual]
        rw [hrew, @realize_term_equal L M strM, hterm_realize, hterm_realize]
        constructor
        · intro h; exact Quotient.sound h
        · intro hF heq
          exact hH_ax _ (Quotient.exact heq) hF
      | rel R ts =>
        have hrew : BoundedFormula.rel R ts = R.formula (fun i => unInlTerm (ts i)) := by
          simp only [Relations.formula, Relations.boundedFormula]
          congr 1; funext i; exact (relabel_inl_unInlTerm (ts i)).symm
        rw [hrew, @realize_rel_formula L M strM]
        have harg : (fun i => @Term.realize L M strM ℕ v₀ (unInlTerm (ts i))) =
            (fun i => Quotient.mk eqSetoid (unInlTerm (ts i))) := funext fun i => hterm_realize _
        rw [harg]
        constructor
        · intro hT
          exact hH_eqRel R (fun i => unInlTerm (ts i))
            (fun i => Quotient.out (Quotient.mk eqSetoid (unInlTerm (ts i)))) hT fun i =>
              hH_eqSymm (Quotient.exact (Quotient.out_eq (Quotient.mk eqSetoid (unInlTerm (ts i)))))
        · intro hF hrel
          have hT : (true, R.formula (fun i => unInlTerm (ts i))) ∈ H :=
            hH_eqRel R (fun i => Quotient.out (Quotient.mk eqSetoid (unInlTerm (ts i))))
              (fun i => unInlTerm (ts i)) hrel fun i =>
                Quotient.exact (Quotient.out_eq (Quotient.mk eqSetoid (unInlTerm (ts i))))
          exact hH_ax _ hT hF
      | imp _ _ => simp [bfSize] at hsz
      | all _ => simp [bfSize] at hsz
    | succ sz ih =>
      intro φ hsz
      cases φ with
      | falsum => exact (ih .falsum (by simp [bfSize]))
      | equal t₁ t₂ => exact (ih (.equal t₁ t₂) (by simp [bfSize]))
      | rel R ts => exact (ih (.rel R ts) (by simp [bfSize]))
      | imp φ₁ φ₂ =>
        have hsz₁ : bfSize φ₁ ≤ sz := by simp [bfSize] at hsz; omega
        have hsz₂ : bfSize φ₂ ≤ sz := by simp [bfSize] at hsz; omega
        constructor
        · intro hT hφ₁
          rcases hH_impT hT with hF₁ | hT₂
          · exact ((ih φ₁ hsz₁).2 hF₁ hφ₁).elim
          · exact (ih φ₂ hsz₂).1 hT₂
        · intro hF himp
          obtain ⟨hT₁, hF₂⟩ := hH_impF hF
          exact (ih φ₂ hsz₂).2 hF₂ (himp ((ih φ₁ hsz₁).1 hT₁))
      | all φ₁ =>
        have hsz₁ : bfSize φ₁ ≤ sz := by simp [bfSize] at hsz; omega
        constructor
        · intro hT a
          let t : L.Term ℕ := Quotient.out a
          have hinst : (true, bfInst0 t φ₁) ∈ H := hH_allT hT t
          have hreal := (ih (bfInst0 t φ₁) (by rw [bfSize_bfInst0]; exact hsz₁)).1 hinst
          rw [@realize_bfInst0_zero L M strM, hterm_realize, Quotient.out_eq] at hreal
          exact hreal
        · intro hF hall
          obtain ⟨c, hc⟩ := hH_allF hF
          have hnot := (ih (bfInst0 (.var c) φ₁) (by rw [bfSize_bfInst0]; exact hsz₁)).2 hc
          apply hnot
          rw [@realize_bfInst0_zero L M strM]
          exact hall (@Term.realize L M strM ℕ v₀ (.var c))
  refine ⟨M, hM_ne, strM, v₀, fun p hp => ?_⟩
  have hpH : p ∈ H := ⟨0, hp⟩
  rcases p with ⟨s, φ⟩
  cases s
  · exact (@satisfiesSigned_false L M strM v₀ φ).mpr ((htruth (bfSize φ) φ le_rfl).2 hpH)
  · exact (@satisfiesSigned_true L M strM v₀ φ).mpr ((htruth (bfSize φ) φ le_rfl).1 hpH)

/-- **Syntactic Completeness of `Refutable`**: a finite list of sentences `ψs` semantically entails
a sentence `φ` iff `((false, liftBF φ) :: ψs.map (fun ψ => (true, liftBF ψ)))` is `Refutable`. -/
theorem refutable_iff_list_models (E : EffectiveLanguage L) (ψs : List L.Sentence)
    (φ : L.Sentence) :
    Refutable ((false, liftBF φ) :: ψs.map fun ψ => (true, liftBF ψ)) ↔
      ({ψ : L.Sentence | ψ ∈ ψs} : L.Theory) ⊨ᵇ φ := by
  constructor
  · intro href
    rw [Theory.models_sentence_iff]
    intro M
    have : Nonempty M := M.nonempty'
    obtain ⟨m₀⟩ := this
    by_contra hnot
    refine href.sound (M := M) (fun _ => m₀) fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [satisfiesSigned_false, realize_liftSentence]
      exact hnot
    · rcases List.mem_map.mp hp' with ⟨ψ, hψ, rfl⟩
      rw [satisfiesSigned_true, realize_liftSentence]
      exact Theory.realize_sentence_of_mem ({ψ : L.Sentence | ψ ∈ ψs} : L.Theory) hψ
  · intro hmod
    by_contra hnot
    obtain ⟨M, hM_ne, strM, v, hsat⟩ := satisfiable_of_not_refutable E hnot
    have hM_mod : @Theory.Model L M strM {ψ : L.Sentence | ψ ∈ ψs} := by
      rw [Theory.model_iff]
      intro ψ hψ
      have hmem : (true, liftBF ψ) ∈ (false, liftBF φ) :: ψs.map fun ψ => (true, liftBF ψ) :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
      exact (@realize_liftSentence L M strM ψ v).mp ((@satisfiesSigned_true L M strM v _).mp (hsat _ hmem))
    have hφ : @Sentence.Realize L M strM φ := @Theory.ModelsBoundedFormula.realize_sentence
      L {ψ : L.Sentence | ψ ∈ ψs} φ hmod M strM hM_mod hM_ne
    have hnotφ : ¬ @Sentence.Realize L M strM φ := by
      rw [← @realize_liftSentence L M strM φ v]
      exact (@satisfiesSigned_false L M strM v _).mp (hsat _ List.mem_cons_self)
    exact hnotφ hφ

end ExtendedEncodingAndCompleteness

/-! ### Part 3A: Primitive-Recursive Syntax Checkers & Instantiation on Gödel Codes -/

section PrimrecSyntax

variable {L : FirstOrder.Language.{0, 0}}

private theorem primrec_bool_or : Primrec₂ (fun a b : Bool => a || b) :=
  (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    (Primrec.const true) Primrec.snd).of_eq fun p => by
      cases p.1 <;> cases p.2 <;> rfl

private theorem primrec_decide_eq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a = g a)) :=
  (Primrec.ite (Primrec.eq.comp hf hg) (Primrec.const true) (Primrec.const false)).of_eq fun a => by
    by_cases h : f a = g a <;> simp [h]

private theorem primrec_decide_ne {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a ≠ g a)) :=
  (Primrec.not.comp (primrec_decide_eq hf hg)).of_eq fun a => by
    by_cases h : f a = g a <;> simp [h]

private theorem primrec_decide_lt {α : Type*} [Primcodable α]
    {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a < g a)) :=
  (Primrec.ite (Primrec.nat_lt.comp hf hg) (Primrec.const true) (Primrec.const false)).of_eq
    fun a => by by_cases h : f a < g a <;> simp [h]

private theorem primrec_decide_le {α : Type*} [Primcodable α]
    {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a ≤ g a)) :=
  (Primrec.ite (Primrec.nat_le.comp hf hg) (Primrec.const true) (Primrec.const false)).of_eq
    fun a => by by_cases h : f a ≤ g a <;> simp [h]

theorem pair_lt_pair_of_lt {a b c d : ℕ} (hac : a < c) (hbd : b < d) :
    Nat.pair a b < Nat.pair c d := by
  have h1 : Nat.pair a b < (max a b + 1) * (max a b + 1) := by
    rw [Nat.pair]
    split_ifs with h
    · rw [max_eq_right h.le]; nlinarith
    · rw [max_eq_left (Nat.le_of_not_lt h)]; nlinarith
  have h2 : max c d * max c d ≤ Nat.pair c d := by
    rw [Nat.pair]
    split_ifs with h
    · rw [max_eq_right h.le]; omega
    · rw [max_eq_left (Nat.le_of_not_lt h)]; omega
  have hmax : max a b + 1 ≤ max c d := by omega
  have hsq : (max a b + 1) * (max a b + 1) ≤ max c d * max c d := Nat.mul_le_mul hmax hmax
  omega

/-- Primitive-recursive membership test in an `encodeNatList`-encoded list. -/
def memNatList (x : ℕ) : ℕ → Bool
  | 0 => false
  | m + 1 => decide (m.unpair.1 = x) || memNatList x m.unpair.2
termination_by l => l
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le m)

theorem primrec_memNatList : Primrec₂ memNatList := by
  let step : ℕ → List Bool → Option Bool := fun x hist =>
    let c := hist.length
    if c = 0 then some false
    else
      let m := c - 1
      some (decide (m.unpair.1 = x) || hist[m.unpair.2]?.getD false)
  have hstep : Primrec₂ step := by
    dsimp only [step]
    have hc : Primrec (fun p : ℕ × List Bool => p.2.length) := Primrec.list_length.comp Primrec.snd
    have hm : Primrec (fun p : ℕ × List Bool => p.2.length - 1) := Primrec.pred.comp hc
    have ha : Primrec (fun p : ℕ × List Bool => (p.2.length - 1).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hm)
    have hb : Primrec (fun p : ℕ × List Bool => (p.2.length - 1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hm)
    have hrec : Primrec (fun p : ℕ × List Bool => p.2[(p.2.length - 1).unpair.2]?.getD false) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hb) (Primrec.const false)
    exact Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const (some false))
      (Primrec.option_some.comp (primrec_bool_or.comp (primrec_decide_eq ha Primrec.fst) hrec))
  refine Primrec.nat_strong_rec memNatList hstep fun x c => ?_
  cases c with
  | zero => simp [step, memNatList]
  | succ m =>
    have hb : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
    simp only [step, List.length_map, List.length_range, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel, List.getElem?_map, List.getElem?_range, hb,
      Option.map_some, Option.getD_some]
    rw [memNatList]

theorem memNatList_encodeNatList (x : ℕ) (l : List ℕ) :
    memNatList x (encodeNatList l) = true ↔ x ∈ l := by
  induction l with
  | nil => simp [encodeNatList, memNatList]
  | cons a xs ih =>
    simp only [encodeNatList, tagPair]
    rw [memNatList]
    simp only [Nat.unpair_pair, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    tauto

/-- Simultaneous primitive-recursive syntax checker for extended terms `L.Term (ℕ ⊕ Fin n)`
and term-lists. -/
def chkTerm (E : EffectiveLanguage L) (n : ℕ) : ℕ → Bool × Option ℕ
  | 0 => (false, some 0)
  | m + 1 =>
      let a := m.unpair.1
      let b := m.unpair.2
      have ha : a < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
      have hb : b < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have hargs : b.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le b) hb
      let isT : Bool :=
        if a = 0 then decide (b < n)
        else if a = 1 then
          match E.fnArity b.unpair.1, (chkTerm E n b.unpair.2).2 with
          | some k, some k' => decide (k = k')
          | _, _ => false
        else if a = 2 then true
        else false
      let lenL : Option ℕ :=
        if (chkTerm E n a).1 then (chkTerm E n b).2.map (· + 1) else none
      (isT, lenL)
termination_by c => c
decreasing_by all_goals first | exact ha | exact hb | exact hargs

theorem primrec_chkTerm (E : EffectiveLanguage L) : Primrec₂ (chkTerm E) := by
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
        else if a = 2 then true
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
      Primrec.option_bind (Primrec.list_getElem?.comp Primrec.snd hb2) (Primrec.snd.comp Primrec.snd)
    have hmatchArity : Primrec (fun p : ℕ × List (Bool × Option ℕ) =>
        match E.fnArity ((p.2.length - 1).unpair.2).unpair.1,
              p.2[((p.2.length - 1).unpair.2).unpair.2]?.bind Prod.snd with
        | some k, some k' => decide (k = k')
        | _, _ => false) := by
      have hEqDec : Primrec₂ (fun (q : (ℕ × List (Bool × Option ℕ)) × ℕ) (k' : ℕ) =>
          decide (q.2 = k')) :=
        primrec_decide_eq (Primrec.snd.comp Primrec.fst) Primrec.snd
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
    have hisT : Primrec (fun p : ℕ × List (Bool × Option ℕ) =>
        if (p.2.length - 1).unpair.1 = 0 then decide ((p.2.length - 1).unpair.2 < p.1)
        else if (p.2.length - 1).unpair.1 = 1 then
          match E.fnArity ((p.2.length - 1).unpair.2).unpair.1,
                p.2[((p.2.length - 1).unpair.2).unpair.2]?.bind Prod.snd with
          | some k, some k' => decide (k = k')
          | _, _ => false
        else if (p.2.length - 1).unpair.1 = 2 then true
        else false) :=
      Primrec.ite (Primrec.eq.comp ha (Primrec.const 0)) (primrec_decide_lt hb Primrec.fst)
        (Primrec.ite (Primrec.eq.comp ha (Primrec.const 1)) hmatchArity
          (Primrec.ite (Primrec.eq.comp ha (Primrec.const 2)) (Primrec.const true) (Primrec.const false)))
    have hcondL : Primrec (fun p : ℕ × List (Bool × Option ℕ) =>
        (p.2[(p.2.length - 1).unpair.1]?.map Prod.fst).getD false) :=
      Primrec.option_getD.comp
        (Primrec.option_map (Primrec.list_getElem?.comp Primrec.snd ha) (Primrec.fst.comp Primrec.snd))
        (Primrec.const false)
    have hlookupB : Primrec (fun p : ℕ × List (Bool × Option ℕ) =>
        (p.2[(p.2.length - 1).unpair.2]?.bind Prod.snd).map (· + 1)) :=
      Primrec.option_map
        (Primrec.option_bind (Primrec.list_getElem?.comp Primrec.snd hb) (Primrec.snd.comp Primrec.snd))
        (Primrec.succ.comp Primrec.snd)
    have hlenL : Primrec (fun p : ℕ × List (Bool × Option ℕ) =>
        if (p.2[(p.2.length - 1).unpair.1]?.map Prod.fst).getD false then
          (p.2[(p.2.length - 1).unpair.2]?.bind Prod.snd).map (· + 1)
        else none) :=
      Primrec.ite (Primrec.eq.comp hcondL (Primrec.const true)) hlookupB (Primrec.const none)
    exact Primrec.ite (Primrec.eq.comp hc (Primrec.const 0))
      (Primrec.const (some (false, some 0)))
      (Primrec.option_some.comp (Primrec.pair hisT hlenL))
  refine Primrec.nat_strong_rec (chkTerm E) hstep fun n c => ?_
  cases c with
  | zero => simp [step, chkTerm]
  | succ m =>
    have ha : m.unpair.1 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
    have hb : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
    have hargs : m.unpair.2.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) hb
    simp [step, chkTerm, ha, hb, hargs]

theorem chkTerm_spec (E : EffectiveLanguage L) (n c : ℕ) :
    ((chkTerm E n c).1 = true ↔ ∃ t : L.Term (ℕ ⊕ Fin n), encTerm E t = c) ∧
    (∀ k : ℕ, (chkTerm E n c).2 = some k ↔
      ∃ ts : Fin k → L.Term (ℕ ⊕ Fin n),
        encodeNatList (List.ofFn fun i => encTerm E (ts i)) = c) := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    cases c with
    | zero =>
      simp only [chkTerm, Bool.false_eq_true, false_iff, Option.some.injEq]
      constructor
      · rintro ⟨t, ht⟩
        cases t with
        | var x => rcases x with m | j <;> exact tagPair_ne_zero _ _ ht
        | func _ _ => exact tagPair_ne_zero _ _ ht
      · intro k
        constructor
        · rintro rfl; exact ⟨Fin.elim0, rfl⟩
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
      have hm_eq : tagPair m.unpair.1 m.unpair.2 = m + 1 := by simp [tagPair, Nat.pair_unpair]
      constructor
      · rw [chkTerm]; dsimp only
        by_cases ha0 : m.unpair.1 = 0
        · simp only [ha0, ↓reduceIte, decide_eq_true_eq]
          constructor
          · intro hlt
            refine ⟨Term.var (.inr ⟨m.unpair.2, hlt⟩), ?_⟩
            simpa [encTerm, ha0] using hm_eq
          · rintro ⟨t, ht⟩
            cases t with
            | var x =>
              rcases x with u | j
              · rw [encTerm, ← hm_eq] at ht; have := (tagPair_injective ht).1; omega
              · rw [encTerm, ← hm_eq] at ht
                obtain ⟨_, hj⟩ := tagPair_injective ht
                rw [← hj]; exact j.isLt
            | func _ _ =>
              rw [encTerm, ← hm_eq] at ht; have := (tagPair_injective ht).1; omega
        · by_cases ha1 : m.unpair.1 = 1
          · simp only [ha0, ↓reduceIte]
            simp only [ha1, ↓reduceIte]
            constructor
            · intro hmatch
              cases hfn : E.fnArity m.unpair.2.unpair.1 with
              | none => simp [hfn] at hmatch
              | some k =>
                cases hlst : (chkTerm E n m.unpair.2.unpair.2).2 with
                | none => simp [hfn, hlst] at hmatch
                | some k' =>
                  simp only [hfn, hlst, decide_eq_true_eq] at hmatch
                  subst hmatch
                  obtain ⟨fn, hfn_code⟩ := (E.fnArity_spec _ k).mp hfn
                  obtain ⟨ts, hts_code⟩ := ((ih _ hargs).2 k).mp hlst
                  refine ⟨Term.func fn ts, ?_⟩
                  rw [encTerm, hfn_code, hts_code, Nat.pair_unpair, ← hm_eq, ha1]
            · rintro ⟨t, ht⟩
              cases t with
              | var x =>
                rcases x with u | j <;> (rw [encTerm, ← hm_eq] at ht; have := (tagPair_injective ht).1; omega)
              | @func k fn ts =>
                rw [encTerm, ← hm_eq] at ht
                obtain ⟨_, hpay⟩ := tagPair_injective ht
                have hu := congrArg Nat.unpair hpay
                simp only [Nat.unpair_pair] at hu
                have hfn : E.fnArity m.unpair.2.unpair.1 = some k :=
                  (E.fnArity_spec _ k).mpr ⟨fn, congrArg Prod.fst hu⟩
                have hlst : (chkTerm E n m.unpair.2.unpair.2).2 = some k :=
                  ((ih _ hargs).2 k).mpr ⟨ts, congrArg Prod.snd hu⟩
                simp [hfn, hlst]
          · by_cases ha2 : m.unpair.1 = 2
            · simp only [ha0, ha1, ↓reduceIte]
              simp only [ha2, ↓reduceIte, true_iff]
              refine ⟨Term.var (.inl m.unpair.2), ?_⟩
              simpa [encTerm, ha2] using hm_eq
            · simp only [ha0, ha1, ha2, ↓reduceIte, Bool.false_eq_true, false_iff]
              rintro ⟨t, ht⟩
              cases t with
              | var x =>
                rcases x with u | j
                · rw [encTerm, ← hm_eq] at ht; exact ha2 (tagPair_injective ht).1.symm
                · rw [encTerm, ← hm_eq] at ht; exact ha0 (tagPair_injective ht).1.symm
              | func _ _ =>
                rw [encTerm, ← hm_eq] at ht; exact ha1 (tagPair_injective ht).1.symm
      · intro k
        rw [chkTerm]; dsimp only
        constructor
        · intro h
          cases h1 : (chkTerm E n m.unpair.1).1 with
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
            have h1 : (chkTerm E n m.unpair.1).1 = true := (ih _ ha).1.mpr ⟨ts 0, ht₀⟩
            have h2 : (chkTerm E n m.unpair.2).2 = some k' :=
              ((ih _ hb).2 k').mpr ⟨fun i => ts i.succ, htail⟩
            simp [h1, h2]

/-- Primitive-recursive syntax checker for extended bounded formulas `L.BoundedFormula ℕ n`. -/
def chkBF (E : EffectiveLanguage L) : ℕ → Option ℕ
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
        if (chkTerm E n t₁).1 && (chkTerm E n t₂).1 then some n else none
      else if tag = 2 then
        let n := pay.unpair.1
        let rc := pay.unpair.2.unpair.1
        let args := pay.unpair.2.unpair.2
        match E.relArity rc, (chkTerm E n args).2 with
        | some k, some k' => if k = k' then some n else none
        | _, _ => none
      else if tag = 3 then
        match chkBF E pay.unpair.1, chkBF E pay.unpair.2 with
        | some n₁, some n₂ => if n₁ = n₂ then some n₁ else none
        | _, _ => none
      else if tag = 4 then
        match chkBF E pay with
        | some (n + 1) => some n
        | _ => none
      else none
termination_by c => c
decreasing_by all_goals first | exact hpay | exact _hc1 | exact _hc2

theorem primrec_chkBF (E : EffectiveLanguage L) : Primrec (chkBF E) := by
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
          if (chkTerm E n t₁).1 && (chkTerm E n t₂).1 then some n else none
        else if tag = 2 then
          let n := pay.unpair.1
          let rc := pay.unpair.2.unpair.1
          let args := pay.unpair.2.unpair.2
          match E.relArity rc, (chkTerm E n args).2 with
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
        if (chkTerm E ((p.2.length - 1).unpair.2).unpair.1
              (((p.2.length - 1).unpair.2).unpair.2).unpair.1).1 &&
           (chkTerm E ((p.2.length - 1).unpair.2).unpair.1
              (((p.2.length - 1).unpair.2).unpair.2).unpair.2).1
        then some ((p.2.length - 1).unpair.2).unpair.1 else none) :=
      Primrec.ite
        (Primrec.eq.comp
          (Primrec.and.comp
            (Primrec.fst.comp ((primrec_chkTerm E).comp hp1 hp21))
            (Primrec.fst.comp ((primrec_chkTerm E).comp hp1 hp22)))
          (Primrec.const true))
        (Primrec.option_some.comp hp1)
        (Primrec.const none)
    have hRelBranch : Primrec (fun p : Unit × List (Option ℕ) =>
        match E.relArity (((p.2.length - 1).unpair.2).unpair.2).unpair.1,
              (chkTerm E ((p.2.length - 1).unpair.2).unpair.1
                (((p.2.length - 1).unpair.2).unpair.2).unpair.2).2 with
        | some k, some k' => if k = k' then some ((p.2.length - 1).unpair.2).unpair.1 else none
        | _, _ => none) := by
      have hRelInner2 : Primrec₂ (fun (q : (Unit × List (Option ℕ)) × ℕ) (k' : ℕ) =>
          if q.2 = k' then some ((q.1.2.length - 1).unpair.2).unpair.1 else none) :=
        Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
          (Primrec.option_some.comp (hp1.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.const none)
      have hRelInner1 : Primrec₂ (fun (p : Unit × List (Option ℕ)) (k : ℕ) =>
          match (chkTerm E ((p.2.length - 1).unpair.2).unpair.1
              (((p.2.length - 1).unpair.2).unpair.2).unpair.2).2 with
          | some k' => if k = k' then some ((p.2.length - 1).unpair.2).unpair.1 else none
          | none => none) :=
        (Primrec.option_casesOn
          ((Primrec.snd.comp ((primrec_chkTerm E).comp hp1 hp22)).comp Primrec.fst)
          (Primrec.const none) hRelInner2).of_eq fun q => by
          dsimp only
          cases (chkTerm E ((q.1.2.length - 1).unpair.2).unpair.1
            (((q.1.2.length - 1).unpair.2).unpair.2).unpair.2).2 <;> rfl
      have h1 := Primrec.option_casesOn (E.primrec_relArity.comp hp21) (Primrec.const none) hRelInner1
      exact h1.of_eq fun p => by
        cases E.relArity (((p.2.length - 1).unpair.2).unpair.2).unpair.1 <;>
        cases (chkTerm E ((p.2.length - 1).unpair.2).unpair.1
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
      (Primrec.const (some none)) (Primrec.option_some.comp hRes)
  have h2 : Primrec₂ (fun (_ : Unit) (c : ℕ) => chkBF E c) := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) (c : ℕ) => chkBF E c) hstep fun _ c => ?_
    cases c with
    | zero => simp [step, chkBF]
    | succ m =>
      have hpay : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have hc1 : m.unpair.2.unpair.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) hpay
      have hc2 : m.unpair.2.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) hpay
      simp only [step, List.length_map, List.length_range, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, Nat.add_sub_cancel, List.getElem?_map, List.getElem?_range,
        hpay, hc1, hc2, Option.map_some, Option.bind_some, id_eq]
      rw [chkBF]; dsimp only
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
        cases chkBF E m.unpair.2 with
        | none => rfl
        | some n => cases n <;> rfl
      · simp only [ht4, ↓reduceIte]
  exact h2.comp (Primrec.const ()) Primrec.id

theorem chkBF_spec (E : EffectiveLanguage L) (c n : ℕ) :
    chkBF E c = some n ↔ ∃ φ : L.BoundedFormula ℕ n, encBF E φ = c := by
  induction c using Nat.strongRecOn generalizing n with
  | ind c ih =>
    cases c with
    | zero =>
      simp only [chkBF, reduceCtorEq, false_iff]
      rintro ⟨φ, hφ⟩
      cases φ <;> exact tagPair_ne_zero _ _ hφ
    | succ m =>
      have hpay : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have hc1 : m.unpair.2.unpair.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) hpay
      have hc2 : m.unpair.2.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) hpay
      have hm_eq : tagPair m.unpair.1 m.unpair.2 = m + 1 := by simp [tagPair, Nat.pair_unpair]
      rw [chkBF]; dsimp only
      by_cases ht0 : m.unpair.1 = 0
      · simp only [ht0, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨BoundedFormula.falsum, by simpa [encBF, ht0] using hm_eq⟩
        · rintro ⟨φ, hφ⟩
          cases φ with
          | falsum => rw [encBF, ← hm_eq] at hφ; exact (tagPair_injective hφ).2.symm
          | equal _ _ | rel _ _ | imp _ _ | all _ =>
            rw [encBF, ← hm_eq] at hφ; have := (tagPair_injective hφ).1; omega
      · by_cases ht1 : m.unpair.1 = 1
        · simp only [ht0, ↓reduceIte]
          simp only [ht1, ↓reduceIte]
          constructor
          · intro h
            split_ifs at h with hboth
            simp only [Option.some.injEq] at h; subst h
            rw [Bool.and_eq_true] at hboth
            obtain ⟨t₁, ht₁⟩ := (chkTerm_spec E _ _).1.mp hboth.1
            obtain ⟨t₂, ht₂⟩ := (chkTerm_spec E _ _).1.mp hboth.2
            refine ⟨BoundedFormula.equal t₁ t₂, ?_⟩
            rw [encBF, ht₁, ht₂, Nat.pair_unpair, Nat.pair_unpair, ← hm_eq, ht1]
          · rintro ⟨φ, hφ⟩
            cases φ with
            | equal t₁ t₂ =>
              rw [encBF, ← hm_eq] at hφ
              obtain ⟨_, hp⟩ := tagPair_injective hφ
              have hu1 := congrArg Nat.unpair hp; simp only [Nat.unpair_pair] at hu1
              have hu1_1 : n = m.unpair.2.unpair.1 := congrArg Prod.fst hu1
              have hu2 := congrArg Nat.unpair (congrArg Prod.snd hu1); simp only [Nat.unpair_pair] at hu2
              have h1 := (chkTerm_spec E n _).1.mpr ⟨t₁, congrArg Prod.fst hu2⟩
              have h2 := (chkTerm_spec E n _).1.mpr ⟨t₂, congrArg Prod.snd hu2⟩
              simp [← hu1_1, h1, h2]
            | falsum | rel _ _ | imp _ _ | all _ =>
              rw [encBF, ← hm_eq] at hφ; have := (tagPair_injective hφ).1; omega
        · by_cases ht2 : m.unpair.1 = 2
          · simp only [ht0, ht1, ↓reduceIte]
            simp only [ht2, ↓reduceIte]
            constructor
            · intro h
              cases hR : E.relArity m.unpair.2.unpair.2.unpair.1 with
              | none => simp [hR] at h
              | some k =>
                cases hL : (chkTerm E m.unpair.2.unpair.1 m.unpair.2.unpair.2.unpair.2).2 with
                | none => simp [hR, hL] at h
                | some k' =>
                  simp only [hR, hL] at h
                  split_ifs at h with hkk; subst hkk
                  simp only [Option.some.injEq] at h; subst h
                  obtain ⟨R, hRcode⟩ := (E.relArity_spec _ k).mp hR
                  obtain ⟨ts, hts⟩ := ((chkTerm_spec E _ _).2 k).mp hL
                  refine ⟨BoundedFormula.rel R ts, ?_⟩
                  rw [encBF, hRcode, hts, Nat.pair_unpair, Nat.pair_unpair, ← hm_eq, ht2]
            · rintro ⟨φ, hφ⟩
              cases φ with
              | @rel _ k R ts =>
                rw [encBF, ← hm_eq] at hφ
                obtain ⟨_, hp⟩ := tagPair_injective hφ
                have hu1 := congrArg Nat.unpair hp; simp only [Nat.unpair_pair] at hu1
                have hu1_1 : n = m.unpair.2.unpair.1 := congrArg Prod.fst hu1
                have hu2 := congrArg Nat.unpair (congrArg Prod.snd hu1); simp only [Nat.unpair_pair] at hu2
                have hR := (E.relArity_spec _ k).mpr ⟨R, congrArg Prod.fst hu2⟩
                have hL := ((chkTerm_spec E n _).2 k).mpr ⟨ts, congrArg Prod.snd hu2⟩
                simp [← hu1_1, hR, hL]
              | falsum | equal _ _ | imp _ _ | all _ =>
                rw [encBF, ← hm_eq] at hφ; have := (tagPair_injective hφ).1; omega
          · by_cases ht3 : m.unpair.1 = 3
            · simp only [ht0, ht1, ht2, ↓reduceIte]
              simp only [ht3, ↓reduceIte]
              constructor
              · intro h
                cases h1 : chkBF E m.unpair.2.unpair.1 with
                | none => simp [h1] at h
                | some n₁ =>
                  cases h2 : chkBF E m.unpair.2.unpair.2 with
                  | none => simp [h1, h2] at h
                  | some n₂ =>
                    simp only [h1, h2] at h
                    split_ifs at h with hnn; subst hnn
                    simp only [Option.some.injEq] at h; subst h
                    obtain ⟨φ₁, hφ₁⟩ := (ih _ hc1 n₁).mp h1
                    obtain ⟨φ₂, hφ₂⟩ := (ih _ hc2 n₁).mp h2
                    refine ⟨φ₁.imp φ₂, ?_⟩
                    rw [encBF, hφ₁, hφ₂, Nat.pair_unpair, ← hm_eq, ht3]
              · rintro ⟨φ, hφ⟩
                cases φ with
                | imp φ₁ φ₂ =>
                  rw [encBF, ← hm_eq] at hφ
                  obtain ⟨_, hp⟩ := tagPair_injective hφ
                  have hu := congrArg Nat.unpair hp; simp only [Nat.unpair_pair] at hu
                  have h1 := (ih _ hc1 n).mpr ⟨φ₁, congrArg Prod.fst hu⟩
                  have h2 := (ih _ hc2 n).mpr ⟨φ₂, congrArg Prod.snd hu⟩
                  simp [h1, h2]
                | falsum | equal _ _ | rel _ _ | all _ =>
                  rw [encBF, ← hm_eq] at hφ; have := (tagPair_injective hφ).1; omega
            · by_cases ht4 : m.unpair.1 = 4
              · simp only [ht0, ht1, ht2, ht3, ↓reduceIte]
                simp only [ht4, ↓reduceIte]
                constructor
                · intro h
                  cases h1 : chkBF E m.unpair.2 with
                  | none => simp [h1] at h
                  | some k =>
                    cases k with
                    | zero => simp [h1] at h
                    | succ k' =>
                      simp only [h1, Option.some.injEq] at h; subst h
                      obtain ⟨φ, hφ⟩ := (ih _ hpay (k' + 1)).mp h1
                      refine ⟨φ.all, ?_⟩
                      rw [encBF, hφ, ← hm_eq, ht4]
                · rintro ⟨φ, hφ⟩
                  cases φ with
                  | all ψ =>
                    rw [encBF, ← hm_eq] at hφ
                    obtain ⟨_, hp⟩ := tagPair_injective hφ
                    have h1 := (ih _ hpay (n + 1)).mpr ⟨ψ, hp⟩
                    simp [h1]
                  | falsum | equal _ _ | rel _ _ | imp _ _ =>
                    rw [encBF, ← hm_eq] at hφ; have := (tagPair_injective hφ).1; omega
              · simp only [ht0, ht1, ht2, ht3, ht4, ↓reduceIte, reduceCtorEq, false_iff]
                rintro ⟨φ, hφ⟩
                cases φ <;> (rw [encBF, ← hm_eq] at hφ; have := (tagPair_injective hφ).1; omega)

/-- Primitive-recursive free-variable occurrence checker on encoded terms and term-lists. -/
def hasFreeVarTerm (v : ℕ) : ℕ → Bool × Bool
  | 0 => (false, false)
  | m + 1 =>
      let a := m.unpair.1
      let b := m.unpair.2
      have _ha : a < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
      have hb : b < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have _hargs : b.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le b) hb
      let inT : Bool :=
        if a = 2 then decide (b = v)
        else if a = 1 then (hasFreeVarTerm v b.unpair.2).2
        else false
      let inL : Bool := (hasFreeVarTerm v a).1 || (hasFreeVarTerm v b).2
      (inT, inL)
termination_by c => c
decreasing_by all_goals first | exact _ha | exact hb | exact _hargs

theorem primrec_hasFreeVarTerm : Primrec₂ hasFreeVarTerm := by
  let step : ℕ → List (Bool × Bool) → Option (Bool × Bool) := fun v hist =>
    let c := hist.length
    if c = 0 then some (false, false)
    else
      let m := c - 1
      let a := m.unpair.1
      let b := m.unpair.2
      let inT : Bool :=
        if a = 2 then decide (b = v)
        else if a = 1 then (hist[b.unpair.2]?.map Prod.snd).getD false
        else false
      let inL : Bool :=
        (hist[a]?.map Prod.fst).getD false || (hist[b]?.map Prod.snd).getD false
      some (inT, inL)
  have hstep : Primrec₂ step := by
    dsimp only [step]
    have hc : Primrec (fun p : ℕ × List (Bool × Bool) => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hm : Primrec (fun p : ℕ × List (Bool × Bool) => p.2.length - 1) := Primrec.pred.comp hc
    have ha : Primrec (fun p : ℕ × List (Bool × Bool) => (p.2.length - 1).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hm)
    have hb : Primrec (fun p : ℕ × List (Bool × Bool) => (p.2.length - 1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hm)
    have hb2 : Primrec (fun p : ℕ × List (Bool × Bool) => ((p.2.length - 1).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hb)
    have h1 := Primrec.option_getD.comp
      (Primrec.option_map (Primrec.list_getElem?.comp Primrec.snd hb2) (Primrec.snd.comp Primrec.snd).to₂)
      (Primrec.const false)
    have hA := Primrec.option_getD.comp
      (Primrec.option_map (Primrec.list_getElem?.comp Primrec.snd ha) (Primrec.fst.comp Primrec.snd).to₂)
      (Primrec.const false)
    have hB := Primrec.option_getD.comp
      (Primrec.option_map (Primrec.list_getElem?.comp Primrec.snd hb) (Primrec.snd.comp Primrec.snd).to₂)
      (Primrec.const false)
    have hinT := Primrec.ite (Primrec.eq.comp ha (Primrec.const 2)) (primrec_decide_eq hb Primrec.fst)
      (Primrec.ite (Primrec.eq.comp ha (Primrec.const 1)) h1 (Primrec.const false))
    have hinL := primrec_bool_or.comp hA hB
    exact Primrec.ite (Primrec.eq.comp hc (Primrec.const 0))
      (Primrec.const (some (false, false)))
      (Primrec.option_some.comp (Primrec.pair hinT hinL))
  refine Primrec.nat_strong_rec hasFreeVarTerm hstep fun v c => ?_
  cases c with
  | zero => simp [step, hasFreeVarTerm]
  | succ m =>
    have ha : m.unpair.1 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
    have hb : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
    have hargs : m.unpair.2.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) hb
    simp [step, hasFreeVarTerm, ha, hb, hargs]

theorem hasFreeVarTerm_encTerm (E : EffectiveLanguage L) (v : ℕ) {n : ℕ}
    (t : L.Term (ℕ ⊕ Fin n)) :
    (hasFreeVarTerm v (encTerm E t)).1 = true ↔ v ∈ t.varFinsetLeft := by
  induction t with
  | var x =>
    rcases x with m | j
    · simp only [encTerm, tagPair]
      rw [hasFreeVarTerm]
      simp [Nat.unpair_pair, eq_comm]
    · simp only [encTerm, tagPair]
      rw [hasFreeVarTerm]
      simp [Nat.unpair_pair]
  | @func k fn ts ih =>
    have hlist : ∀ (l : List (L.Term (ℕ ⊕ Fin n))),
        (∀ s ∈ l, (hasFreeVarTerm v (encTerm E s)).1 = true ↔ v ∈ s.varFinsetLeft) →
        ((hasFreeVarTerm v (encodeNatList (l.map (encTerm E)))).2 = true ↔
          ∃ s ∈ l, v ∈ s.varFinsetLeft) := by
      intro l hl
      induction l with
      | nil => simp [encodeNatList, hasFreeVarTerm]
      | cons s ss ihs =>
        simp only [List.map_cons, encodeNatList, tagPair]
        rw [hasFreeVarTerm]
        simp only [Nat.unpair_pair, Bool.or_eq_true]
        rw [hl s List.mem_cons_self, ihs (fun u hu => hl u (List.mem_cons_of_mem _ hu))]
        simp
    simp only [encTerm, tagPair]
    rw [hasFreeVarTerm]
    simp only [Nat.unpair_pair, OfNat.one_ne_ofNat, ↓reduceIte]
    have hmap : (List.ofFn fun i => encTerm E (ts i)) = (List.ofFn ts).map (encTerm E) := by
      simp [List.map_ofFn]; rfl
    rw [hmap, hlist (List.ofFn ts) (fun s hs => by
      rcases List.mem_ofFn.mp hs with ⟨i, rfl⟩; exact ih i)]
    simp only [Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, hv⟩
      rcases List.mem_ofFn.mp hs with ⟨i, rfl⟩
      exact ⟨i, hv⟩
    · rintro ⟨i, hv⟩
      exact ⟨ts i, List.mem_ofFn.mpr ⟨i, rfl⟩, hv⟩

theorem hasFreeVarTerm_encTermList (E : EffectiveLanguage L) (v : ℕ) {n k : ℕ}
    (ts : Fin k → L.Term (ℕ ⊕ Fin n)) :
    (hasFreeVarTerm v (encodeNatList (List.ofFn fun i => encTerm E (ts i)))).2 = true ↔
      ∃ i : Fin k, v ∈ (ts i).varFinsetLeft := by
  have hlist : ∀ (l : List (L.Term (ℕ ⊕ Fin n))),
      (hasFreeVarTerm v (encodeNatList (l.map (encTerm E)))).2 = true ↔
        ∃ s ∈ l, v ∈ s.varFinsetLeft := by
    intro l
    induction l with
    | nil => simp [encodeNatList, hasFreeVarTerm]
    | cons s ss ihs =>
      simp only [List.map_cons, encodeNatList, tagPair]
      rw [hasFreeVarTerm]
      simp only [Nat.unpair_pair, Bool.or_eq_true, hasFreeVarTerm_encTerm, ihs]
      simp
  have hmap : (List.ofFn fun i => encTerm E (ts i)) = (List.ofFn ts).map (encTerm E) := by
    simp [List.map_ofFn]; rfl
  rw [hmap, hlist]
  constructor
  · rintro ⟨s, hs, hv⟩; rcases List.mem_ofFn.mp hs with ⟨i, rfl⟩; exact ⟨i, hv⟩
  · rintro ⟨i, hv⟩; exact ⟨ts i, List.mem_ofFn.mpr ⟨i, rfl⟩, hv⟩

/-- Primitive-recursive free-variable occurrence checker on encoded bounded formulas. -/
def hasFreeVarBF (v : ℕ) : ℕ → Bool
  | 0 => false
  | m + 1 =>
      let tag := m.unpair.1
      let pay := m.unpair.2
      have hpay : pay < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have _hc1 : pay.unpair.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le pay) hpay
      have _hc2 : pay.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le pay) hpay
      if tag = 1 then
        (hasFreeVarTerm v pay.unpair.2.unpair.1).1 || (hasFreeVarTerm v pay.unpair.2.unpair.2).1
      else if tag = 2 then
        (hasFreeVarTerm v pay.unpair.2.unpair.2).2
      else if tag = 3 then
        hasFreeVarBF v pay.unpair.1 || hasFreeVarBF v pay.unpair.2
      else if tag = 4 then
        hasFreeVarBF v pay
      else false
termination_by c => c
decreasing_by all_goals first | exact hpay | exact _hc1 | exact _hc2

theorem primrec_hasFreeVarBF : Primrec₂ hasFreeVarBF := by
  let step : ℕ → List Bool → Option Bool := fun v hist =>
    let c := hist.length
    if c = 0 then some false
    else
      let m := c - 1
      let tag := m.unpair.1
      let pay := m.unpair.2
      let res : Bool :=
        if tag = 1 then
          (hasFreeVarTerm v pay.unpair.2.unpair.1).1 || (hasFreeVarTerm v pay.unpair.2.unpair.2).1
        else if tag = 2 then
          (hasFreeVarTerm v pay.unpair.2.unpair.2).2
        else if tag = 3 then
          hist[pay.unpair.1]?.getD false || hist[pay.unpair.2]?.getD false
        else if tag = 4 then
          hist[pay]?.getD false
        else false
      some res
  have hstep : Primrec₂ step := by
    dsimp only [step]
    have hc : Primrec (fun p : ℕ × List Bool => p.2.length) := Primrec.list_length.comp Primrec.snd
    have hm : Primrec (fun p : ℕ × List Bool => p.2.length - 1) := Primrec.pred.comp hc
    have htag : Primrec (fun p : ℕ × List Bool => (p.2.length - 1).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hm)
    have hpay : Primrec (fun p : ℕ × List Bool => (p.2.length - 1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hm)
    have hp1 : Primrec (fun p : ℕ × List Bool => ((p.2.length - 1).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hpay)
    have hp2 : Primrec (fun p : ℕ × List Bool => ((p.2.length - 1).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hpay)
    have hp21 : Primrec (fun p : ℕ × List Bool => (((p.2.length - 1).unpair.2).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hp2)
    have hp22 : Primrec (fun p : ℕ × List Bool => (((p.2.length - 1).unpair.2).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hp2)
    have hb1 := primrec_bool_or.comp
      (Primrec.fst.comp (primrec_hasFreeVarTerm.comp Primrec.fst hp21))
      (Primrec.fst.comp (primrec_hasFreeVarTerm.comp Primrec.fst hp22))
    have hb2 := Primrec.snd.comp (primrec_hasFreeVarTerm.comp Primrec.fst hp22)
    have hb3 := primrec_bool_or.comp
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hp1) (Primrec.const false))
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hp2) (Primrec.const false))
    have hb4 := Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hpay) (Primrec.const false)
    have hres :=
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hb1
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hb2
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) hb3
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hb4 (Primrec.const false))))
    exact Primrec.ite (Primrec.eq.comp hc (Primrec.const 0))
      (Primrec.const (some false)) (Primrec.option_some.comp hres)
  refine Primrec.nat_strong_rec hasFreeVarBF hstep fun v c => ?_
  cases c with
  | zero => simp [step, hasFreeVarBF]
  | succ m =>
    have hpay : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
    have hc1 : m.unpair.2.unpair.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) hpay
    have hc2 : m.unpair.2.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) hpay
    simp [step, hasFreeVarBF, hpay, hc1, hc2]

theorem hasFreeVarBF_encBF (E : EffectiveLanguage L) (v : ℕ) {n : ℕ}
    (φ : L.BoundedFormula ℕ n) :
    hasFreeVarBF v (encBF E φ) = true ↔ v ∈ φ.freeVarFinset := by
  induction φ with
  | falsum =>
    simp only [encBF, tagPair]; rw [hasFreeVarBF]; simp [Nat.unpair_pair]
  | equal t₁ t₂ =>
    simp only [encBF, tagPair]; rw [hasFreeVarBF]
    simp [Nat.unpair_pair, hasFreeVarTerm_encTerm]
  | rel R ts =>
    simp only [encBF, tagPair]; rw [hasFreeVarBF]
    simp [Nat.unpair_pair, hasFreeVarTerm_encTermList]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [encBF, tagPair]; rw [hasFreeVarBF]
    simp [Nat.unpair_pair, ih₁, ih₂]
  | all φ ih =>
    simp only [encBF, tagPair]; rw [hasFreeVarBF]
    simp [Nat.unpair_pair, ih]

/-- Primitive-recursive free-variable occurrence checker on encoded sequents. -/
def hasFreeVarSeq (v : ℕ) : ℕ → Bool
  | 0 => false
  | m + 1 => hasFreeVarBF v (m.unpair.1 - 1).unpair.2 || hasFreeVarSeq v m.unpair.2
termination_by g => g
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le m)

theorem primrec_hasFreeVarSeq : Primrec₂ hasFreeVarSeq := by
  let step : ℕ → List Bool → Option Bool := fun v hist =>
    let c := hist.length
    if c = 0 then some false
    else
      let m := c - 1
      some (hasFreeVarBF v (m.unpair.1 - 1).unpair.2 || hist[m.unpair.2]?.getD false)
  have hstep : Primrec₂ step := by
    dsimp only [step]
    have hc : Primrec (fun p : ℕ × List Bool => p.2.length) := Primrec.list_length.comp Primrec.snd
    have hm : Primrec (fun p : ℕ × List Bool => p.2.length - 1) := Primrec.pred.comp hc
    have ha : Primrec (fun p : ℕ × List Bool => (p.2.length - 1).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hm)
    have ha2 : Primrec (fun p : ℕ × List Bool => ((p.2.length - 1).unpair.1 - 1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp (Primrec.pred.comp ha))
    have hb : Primrec (fun p : ℕ × List Bool => (p.2.length - 1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hm)
    have hrec := Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hb) (Primrec.const false)
    exact Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const (some false))
      (Primrec.option_some.comp (primrec_bool_or.comp (primrec_hasFreeVarBF.comp Primrec.fst ha2) hrec))
  refine Primrec.nat_strong_rec hasFreeVarSeq hstep fun v g => ?_
  cases g with
  | zero => simp [step, hasFreeVarSeq]
  | succ m =>
    have hb : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
    simp [step, hasFreeVarSeq, hb]

theorem hasFreeVarSeq_encSeq (E : EffectiveLanguage L) (v : ℕ)
    (Γ : List (Bool × L.Formula ℕ)) :
    hasFreeVarSeq v (encSeq E Γ) = false ↔ ∀ p ∈ Γ, v ∉ p.2.freeVarFinset := by
  induction Γ with
  | nil => simp [encSeq, encodeNatList, hasFreeVarSeq]
  | cons a l ih =>
    have hcons : encSeq E (a :: l) = tagPair (encSigned E a) (encSeq E l) := rfl
    rw [hcons, tagPair, hasFreeVarSeq]
    simp only [Nat.unpair_pair, Bool.or_eq_false_iff, encSigned, tagPair, Nat.add_sub_cancel]
    have ha_iff : hasFreeVarBF v (encBF E a.2) = false ↔ v ∉ a.2.freeVarFinset := by
      rw [← Bool.not_eq_true, hasFreeVarBF_encBF]
    rw [ha_iff, ih]
    simp

/-- Primitive-recursive bound-variable-0 instantiation on encoded terms and term-lists. -/
def inst0Term (tCode : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | m + 1 =>
      let a := m.unpair.1
      let b := m.unpair.2
      have ha : a < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
      have hb : b < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have hargs : b.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le b) hb
      let outT : ℕ :=
        if a = 0 then (if b = 0 then tCode else tagPair 0 (b - 1))
        else if a = 1 then tagPair 1 (Nat.pair b.unpair.1 (inst0Term tCode b.unpair.2).2)
        else if a = 2 then tagPair 2 b
        else 0
      let outL : ℕ := tagPair (inst0Term tCode a).1 (inst0Term tCode b).2
      (outT, outL)
termination_by c => c
decreasing_by all_goals first | exact ha | exact hb | exact hargs

theorem primrec_inst0Term : Primrec₂ inst0Term := by
  let step : ℕ → List (ℕ × ℕ) → Option (ℕ × ℕ) := fun tCode hist =>
    let c := hist.length
    if c = 0 then some (0, 0)
    else
      let m := c - 1
      let a := m.unpair.1
      let b := m.unpair.2
      let outT : ℕ :=
        if a = 0 then (if b = 0 then tCode else tagPair 0 (b - 1))
        else if a = 1 then tagPair 1 (Nat.pair b.unpair.1 ((hist[b.unpair.2]?.map Prod.snd).getD 0))
        else if a = 2 then tagPair 2 b
        else 0
      let outL : ℕ :=
        tagPair ((hist[a]?.map Prod.fst).getD 0) ((hist[b]?.map Prod.snd).getD 0)
      some (outT, outL)
  have hstep : Primrec₂ step := by
    dsimp only [step]
    have hc : Primrec (fun p : ℕ × List (ℕ × ℕ) => p.2.length) := Primrec.list_length.comp Primrec.snd
    have hm : Primrec (fun p : ℕ × List (ℕ × ℕ) => p.2.length - 1) := Primrec.pred.comp hc
    have ha : Primrec (fun p : ℕ × List (ℕ × ℕ) => (p.2.length - 1).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hm)
    have hb : Primrec (fun p : ℕ × List (ℕ × ℕ) => (p.2.length - 1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hm)
    have hb1 : Primrec (fun p : ℕ × List (ℕ × ℕ) => ((p.2.length - 1).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hb)
    have hb2 : Primrec (fun p : ℕ × List (ℕ × ℕ) => ((p.2.length - 1).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hb)
    have hB2 := Primrec.option_getD.comp
      (Primrec.option_map (Primrec.list_getElem?.comp Primrec.snd hb2) (Primrec.snd.comp Primrec.snd).to₂)
      (Primrec.const 0)
    have hA1 := Primrec.option_getD.comp
      (Primrec.option_map (Primrec.list_getElem?.comp Primrec.snd ha) (Primrec.fst.comp Primrec.snd).to₂)
      (Primrec.const 0)
    have hB := Primrec.option_getD.comp
      (Primrec.option_map (Primrec.list_getElem?.comp Primrec.snd hb) (Primrec.snd.comp Primrec.snd).to₂)
      (Primrec.const 0)
    have houtT :=
      Primrec.ite (Primrec.eq.comp ha (Primrec.const 0))
        (Primrec.ite (Primrec.eq.comp hb (Primrec.const 0)) Primrec.fst
          (primrec_tagPair.comp (Primrec.const 0) (Primrec.pred.comp hb)))
        (Primrec.ite (Primrec.eq.comp ha (Primrec.const 1))
          (primrec_tagPair.comp (Primrec.const 1) (Primrec₂.natPair.comp hb1 hB2))
          (Primrec.ite (Primrec.eq.comp ha (Primrec.const 2))
            (primrec_tagPair.comp (Primrec.const 2) hb)
            (Primrec.const 0)))
    have houtL := primrec_tagPair.comp hA1 hB
    exact Primrec.ite (Primrec.eq.comp hc (Primrec.const 0))
      (Primrec.const (some (0, 0)))
      (Primrec.option_some.comp (Primrec.pair houtT houtL))
  refine Primrec.nat_strong_rec inst0Term hstep fun tCode c => ?_
  cases c with
  | zero => simp [step, inst0Term]
  | succ m =>
    have ha : m.unpair.1 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
    have hb : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
    have hargs : m.unpair.2.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) hb
    simp [step, inst0Term, ha, hb, hargs]

theorem encTerm_relabel_inl_eq (E : EffectiveLanguage L) {k : ℕ} (t : L.Term ℕ) :
    encTerm E (n := k) (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin k)) =
      encTerm E (n := 0) (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)) := by
  induction t with
  | var m => rfl
  | func fn ts ih =>
    simp only [Term.relabel, encTerm]
    exact congrArg (tagPair 1) (congrArg (Nat.pair _)
      (congrArg encodeNatList (congrArg List.ofFn (funext fun i => ih i))))

theorem inst0Term_encTerm (E : EffectiveLanguage L) (t : L.Term ℕ) {k : ℕ}
    (s : L.Term (ℕ ⊕ Fin (k + 1))) :
    (inst0Term (encTerm E (n := 0) (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))) (encTerm E s)).1 =
      encTerm E (termInst0 t s) := by
  induction s with
  | var x =>
    rcases x with m | j
    · simp only [encTerm, tagPair]
      rw [inst0Term]
      simp [Nat.unpair_pair, termInst0, encTerm, tagPair]
    · simp only [encTerm, tagPair]
      rw [inst0Term]
      simp only [Nat.unpair_pair, ↓reduceIte, termInst0, Term.subst, Sum.elim_inr]
      split_ifs with hj
      · exact (encTerm_relabel_inl_eq E t).symm
      · rfl
  | func fn ts ih =>
    have hlist : ∀ (l : List (L.Term (ℕ ⊕ Fin (k + 1)))),
        (∀ u ∈ l, (inst0Term (encTerm E (n := 0) (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))
            (encTerm E u)).1 = encTerm E (termInst0 t u)) →
        (inst0Term (encTerm E (n := 0) (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))
            (encodeNatList (l.map (encTerm E)))).2 =
          encodeNatList (l.map (fun u => encTerm E (termInst0 t u))) := by
      intro l hl
      induction l with
      | nil => simp [encodeNatList, inst0Term]
      | cons u us ihs =>
        simp only [List.map_cons, encodeNatList, tagPair]
        rw [inst0Term]
        simp only [Nat.unpair_pair, hl u List.mem_cons_self,
          ihs (fun w hw => hl w (List.mem_cons_of_mem _ hw)), tagPair]
    simp only [encTerm, tagPair]
    rw [inst0Term]
    simp only [Nat.unpair_pair, one_ne_zero, ↓reduceIte]
    have hmap1 : (List.ofFn fun i => encTerm E (ts i)) = (List.ofFn ts).map (encTerm E) := by
      simp [List.map_ofFn]; rfl
    have hmap2 : (List.ofFn fun i => encTerm E (termInst0 t (ts i))) =
        (List.ofFn ts).map (fun u => encTerm E (termInst0 t u)) := by
      simp [List.map_ofFn]; rfl
    rw [hmap1, hlist (List.ofFn ts) (fun u hu => by
      rcases List.mem_ofFn.mp hu with ⟨i, rfl⟩; exact ih i), ← hmap2]
    rfl

theorem inst0Term_encTermList (E : EffectiveLanguage L) (t : L.Term ℕ) {k l : ℕ}
    (ts : Fin l → L.Term (ℕ ⊕ Fin (k + 1))) :
    (inst0Term (encTerm E (n := 0) (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))
        (encodeNatList (List.ofFn fun i => encTerm E (ts i)))).2 =
      encodeNatList (List.ofFn fun i => encTerm E (termInst0 t (ts i))) := by
  have hlist : ∀ (xs : List (L.Term (ℕ ⊕ Fin (k + 1)))),
      (inst0Term (encTerm E (n := 0) (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))
          (encodeNatList (xs.map (encTerm E)))).2 =
        encodeNatList (xs.map (fun u => encTerm E (termInst0 t u))) := by
    intro xs
    induction xs with
    | nil => simp [encodeNatList, inst0Term]
    | cons u us ihs =>
      simp only [List.map_cons, encodeNatList, tagPair]
      rw [inst0Term]
      simp only [Nat.unpair_pair, inst0Term_encTerm, ihs, tagPair]
  have h1 : (List.ofFn fun i => encTerm E (ts i)) = (List.ofFn ts).map (encTerm E) := by
    simp [List.map_ofFn]; rfl
  have h2 : (List.ofFn fun i => encTerm E (termInst0 t (ts i))) =
      (List.ofFn ts).map (fun u => encTerm E (termInst0 t u)) := by
    simp [List.map_ofFn]; rfl
  rw [h1, hlist, ← h2]

/-- Primitive-recursive bound-variable-0 instantiation on encoded bounded formulas. -/
def inst0BF (tCode : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
      let tag := m.unpair.1
      let pay := m.unpair.2
      have hpay : pay < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have hc1 : pay.unpair.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le pay) hpay
      have hc2 : pay.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le pay) hpay
      if tag = 0 then tagPair 0 (pay - 1)
      else if tag = 1 then
        tagPair 1 (Nat.pair (pay.unpair.1 - 1)
          (Nat.pair (inst0Term tCode pay.unpair.2.unpair.1).1
            (inst0Term tCode pay.unpair.2.unpair.2).1))
      else if tag = 2 then
        tagPair 2 (Nat.pair (pay.unpair.1 - 1)
          (Nat.pair pay.unpair.2.unpair.1 (inst0Term tCode pay.unpair.2.unpair.2).2))
      else if tag = 3 then
        tagPair 3 (Nat.pair (inst0BF tCode pay.unpair.1) (inst0BF tCode pay.unpair.2))
      else if tag = 4 then
        tagPair 4 (inst0BF tCode pay)
      else 0
termination_by c => c
decreasing_by all_goals first | exact hpay | exact hc1 | exact hc2

theorem primrec_inst0BF : Primrec₂ inst0BF := by
  let step : ℕ → List ℕ → Option ℕ := fun tCode hist =>
    let c := hist.length
    if c = 0 then some 0
    else
      let m := c - 1
      let tag := m.unpair.1
      let pay := m.unpair.2
      let res : ℕ :=
        if tag = 0 then tagPair 0 (pay - 1)
        else if tag = 1 then
          tagPair 1 (Nat.pair (pay.unpair.1 - 1)
            (Nat.pair (inst0Term tCode pay.unpair.2.unpair.1).1
              (inst0Term tCode pay.unpair.2.unpair.2).1))
        else if tag = 2 then
          tagPair 2 (Nat.pair (pay.unpair.1 - 1)
            (Nat.pair pay.unpair.2.unpair.1 (inst0Term tCode pay.unpair.2.unpair.2).2))
        else if tag = 3 then
          tagPair 3 (Nat.pair (hist[pay.unpair.1]?.getD 0) (hist[pay.unpair.2]?.getD 0))
        else if tag = 4 then
          tagPair 4 (hist[pay]?.getD 0)
        else 0
      some res
  have hstep : Primrec₂ step := by
    dsimp only [step]
    have hc : Primrec (fun p : ℕ × List ℕ => p.2.length) := Primrec.list_length.comp Primrec.snd
    have hm : Primrec (fun p : ℕ × List ℕ => p.2.length - 1) := Primrec.pred.comp hc
    have htag : Primrec (fun p : ℕ × List ℕ => (p.2.length - 1).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hm)
    have hpay : Primrec (fun p : ℕ × List ℕ => (p.2.length - 1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hm)
    have hp1 : Primrec (fun p : ℕ × List ℕ => ((p.2.length - 1).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hpay)
    have hp2 : Primrec (fun p : ℕ × List ℕ => ((p.2.length - 1).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hpay)
    have hp21 : Primrec (fun p : ℕ × List ℕ => (((p.2.length - 1).unpair.2).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hp2)
    have hp22 : Primrec (fun p : ℕ × List ℕ => (((p.2.length - 1).unpair.2).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hp2)
    have hb0 := primrec_tagPair.comp (Primrec.const 0) (Primrec.pred.comp hpay)
    have hb1 := primrec_tagPair.comp (Primrec.const 1)
      (Primrec₂.natPair.comp (Primrec.pred.comp hp1)
        (Primrec₂.natPair.comp
          (Primrec.fst.comp (primrec_inst0Term.comp Primrec.fst hp21))
          (Primrec.fst.comp (primrec_inst0Term.comp Primrec.fst hp22))))
    have hb2 := primrec_tagPair.comp (Primrec.const 2)
      (Primrec₂.natPair.comp (Primrec.pred.comp hp1)
        (Primrec₂.natPair.comp hp21 (Primrec.snd.comp (primrec_inst0Term.comp Primrec.fst hp22))))
    have hb3 := primrec_tagPair.comp (Primrec.const 3)
      (Primrec₂.natPair.comp
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hp1) (Primrec.const 0))
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hp2) (Primrec.const 0)))
    have hb4 := primrec_tagPair.comp (Primrec.const 4)
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hpay) (Primrec.const 0))
    have hres :=
      Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hb0
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hb1
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hb2
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) hb3
              (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hb4 (Primrec.const 0)))))
    exact Primrec.ite (Primrec.eq.comp hc (Primrec.const 0))
      (Primrec.const (some 0)) (Primrec.option_some.comp hres)
  refine Primrec.nat_strong_rec inst0BF hstep fun tCode c => ?_
  cases c with
  | zero => simp [step, inst0BF]
  | succ m =>
    have hpay : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
    have hc1 : m.unpair.2.unpair.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) hpay
    have hc2 : m.unpair.2.unpair.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) hpay
    simp [step, inst0BF, hpay, hc1, hc2]

theorem inst0BF_encBF (E : EffectiveLanguage L) (t : L.Term ℕ) {k : ℕ}
    (φ : L.BoundedFormula ℕ (k + 1)) :
    inst0BF (encTerm E (n := 0) (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))) (encBF E φ) =
      encBF E (bfInst0 t φ) := by
  match φ with
  | .falsum =>
    simp only [encBF, tagPair]; rw [inst0BF]; simp [Nat.unpair_pair, bfInst0, encBF, tagPair]
  | .equal t₁ t₂ =>
    simp only [encBF, tagPair]; rw [inst0BF]
    simp [Nat.unpair_pair, bfInst0, encBF, tagPair, inst0Term_encTerm]
  | .rel R ts =>
    simp only [encBF, tagPair]; rw [inst0BF]
    simp [Nat.unpair_pair, bfInst0, encBF, tagPair, inst0Term_encTermList]
  | .imp φ₁ φ₂ =>
    simp only [encBF, tagPair]; rw [inst0BF]
    simp [Nat.unpair_pair, bfInst0, encBF, tagPair, inst0BF_encBF E t φ₁, inst0BF_encBF E t φ₂]
  | .all φ₁ =>
    simp only [encBF, tagPair]; rw [inst0BF]
    simp [Nat.unpair_pair, bfInst0, encBF, tagPair, inst0BF_encBF E t φ₁]

/-- Primitive-recursive validity checker for encoded signed sequents `Γ : List (Bool × L.Formula ℕ)`. -/
def isValidSeq (E : EffectiveLanguage L) : ℕ → Bool
  | 0 => true
  | m + 1 =>
      let h := m.unpair.1
      let tail := m.unpair.2
      decide (h ≠ 0) &&
      decide ((h - 1).unpair.1 ≤ 1) &&
      decide (chkBF E (h - 1).unpair.2 = some 0) &&
      isValidSeq E tail
termination_by g => g
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le m)

theorem primrec_isValidSeq (E : EffectiveLanguage L) : Primrec (isValidSeq E) := by
  let step : Unit → List Bool → Option Bool := fun _ hist =>
    let c := hist.length
    if c = 0 then some true
    else
      let m := c - 1
      let h := m.unpair.1
      let tail := m.unpair.2
      some (decide (h ≠ 0) && decide ((h - 1).unpair.1 ≤ 1) &&
        decide (chkBF E (h - 1).unpair.2 = some 0) && hist[tail]?.getD false)
  have hstep : Primrec₂ step := by
    dsimp only [step]
    have hc : Primrec (fun p : Unit × List Bool => p.2.length) := Primrec.list_length.comp Primrec.snd
    have hm : Primrec (fun p : Unit × List Bool => p.2.length - 1) := Primrec.pred.comp hc
    have hh : Primrec (fun p : Unit × List Bool => (p.2.length - 1).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hm)
    have htail : Primrec (fun p : Unit × List Bool => (p.2.length - 1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hm)
    have hh1 : Primrec (fun p : Unit × List Bool => ((p.2.length - 1).unpair.1 - 1).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.pred.comp hh))
    have hh2 : Primrec (fun p : Unit × List Bool => ((p.2.length - 1).unpair.1 - 1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp (Primrec.pred.comp hh))
    have hrec := Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd htail) (Primrec.const false)
    have hcond := Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (primrec_decide_ne hh (Primrec.const 0))
          (primrec_decide_le hh1 (Primrec.const 1)))
        (primrec_decide_eq ((primrec_chkBF E).comp hh2) (Primrec.const (some 0))))
      hrec
    exact Primrec.ite (Primrec.eq.comp hc (Primrec.const 0))
      (Primrec.const (some true)) (Primrec.option_some.comp hcond)
  have h2 : Primrec₂ (fun (_ : Unit) (g : ℕ) => isValidSeq E g) := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) (g : ℕ) => isValidSeq E g) hstep fun _ g => ?_
    cases g with
    | zero => simp [step, isValidSeq]
    | succ m =>
      have hb : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      simp [step, isValidSeq, hb]
  exact h2.comp (Primrec.const ()) Primrec.id

theorem isValidSeq_spec (E : EffectiveLanguage L) (g : ℕ) :
    isValidSeq E g = true ↔ ∃ Γ : List (Bool × L.Formula ℕ), encSeq E Γ = g := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    cases g with
    | zero =>
      simp only [isValidSeq, true_iff]
      exact ⟨[], rfl⟩
    | succ m =>
      have hb : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have hm_eq : tagPair m.unpair.1 m.unpair.2 = m + 1 := by simp [tagPair, Nat.pair_unpair]
      rw [isValidSeq]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨hne, hle1⟩, hbf⟩, htail⟩
        obtain ⟨φ, hφ⟩ := (chkBF_spec E _ 0).mp hbf
        obtain ⟨Γ, hΓ⟩ := (ih _ hb).mp htail
        let s : Bool := decide ((m.unpair.1 - 1).unpair.1 = 1)
        have hs_eq : (if s then 1 else 0) = (m.unpair.1 - 1).unpair.1 := by
          dsimp only [s]
          by_cases h1 : (m.unpair.1 - 1).unpair.1 = 1
          · simp [h1]
          · simp [h1]; omega
        have hh_eq : encSigned E (s, φ) = m.unpair.1 := by
          simp only [encSigned, hs_eq, hφ, tagPair, Nat.pair_unpair]
          omega
        refine ⟨(s, φ) :: Γ, ?_⟩
        change tagPair (encSigned E (s, φ)) (encSeq E Γ) = m + 1
        rw [hh_eq, hΓ, hm_eq]
      · rintro ⟨Γ, hΓ⟩
        cases Γ with
        | nil => exact False.elim (Nat.succ_ne_zero m hΓ.symm)
        | cons p tail =>
          simp only [encSeq, List.map_cons, encodeNatList] at hΓ
          rw [← hm_eq] at hΓ
          obtain ⟨hp, htl⟩ := tagPair_injective hΓ
          have hne : m.unpair.1 ≠ 0 := by rw [← hp]; exact tagPair_ne_zero _ _
          have hle1 : (m.unpair.1 - 1).unpair.1 ≤ 1 := by
            rw [← hp]; simp only [encSigned, tagPair, Nat.add_sub_cancel, Nat.unpair_pair]
            cases p.1 <;> decide
          have hbf : chkBF E (m.unpair.1 - 1).unpair.2 = some 0 := by
            rw [← hp]; simp only [encSigned, tagPair, Nat.add_sub_cancel, Nat.unpair_pair]
            exact (chkBF_spec E _ 0).mpr ⟨p.2, rfl⟩
          have htail : isValidSeq E m.unpair.2 = true := (ih _ hb).mpr ⟨tail, htl⟩
          exact ⟨⟨⟨hne, hle1⟩, hbf⟩, htail⟩

/-- Primitive-recursive pairwise equality checker: given sequent code `g` and `p = Nat.pair l₁ l₂`,
checks that `l₁` and `l₂` have the same length and `(true, t_i = s_i) ∈ g` for all `i`. -/
def allPairEqInSeq (g : ℕ) (p : ℕ) : Bool :=
  let l₁ := p.unpair.1
  let l₂ := p.unpair.2
  if h1 : l₁ = 0 then decide (l₂ = 0)
  else if h2 : l₂ = 0 then false
  else
    let m₁ := l₁ - 1
    let m₂ := l₂ - 1
    have _hlt : Nat.pair m₁.unpair.2 m₂.unpair.2 < p := by
      have ha : m₁.unpair.2 < l₁ := lt_of_le_of_lt (Nat.unpair_right_le m₁) (Nat.sub_lt (Nat.pos_of_ne_zero h1) Nat.one_pos)
      have hb : m₂.unpair.2 < l₂ := lt_of_le_of_lt (Nat.unpair_right_le m₂) (Nat.sub_lt (Nat.pos_of_ne_zero h2) Nat.one_pos)
      have hp : Nat.pair l₁ l₂ = p := Nat.pair_unpair p
      exact hp ▸ pair_lt_pair_of_lt ha hb
    memNatList (tagPair 1 (tagPair 1 (Nat.pair 0 (Nat.pair m₁.unpair.1 m₂.unpair.1)))) g &&
    allPairEqInSeq g (Nat.pair m₁.unpair.2 m₂.unpair.2)
termination_by p

theorem primrec_allPairEqInSeq : Primrec₂ allPairEqInSeq := by
  let step : ℕ → List Bool → Option Bool := fun g hist =>
    let p := hist.length
    let l₁ := p.unpair.1
    let l₂ := p.unpair.2
    let res : Bool :=
      if l₁ = 0 then decide (l₂ = 0)
      else if l₂ = 0 then false
      else
        let m₁ := l₁ - 1
        let m₂ := l₂ - 1
        memNatList (tagPair 1 (tagPair 1 (Nat.pair 0 (Nat.pair m₁.unpair.1 m₂.unpair.1)))) g &&
        hist[Nat.pair m₁.unpair.2 m₂.unpair.2]?.getD false
    some res
  have hstep : Primrec₂ step := by
    dsimp only [step]
    have hp : Primrec (fun q : ℕ × List Bool => q.2.length) := Primrec.list_length.comp Primrec.snd
    have hl₁ : Primrec (fun q : ℕ × List Bool => q.2.length.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hp)
    have hl₂ : Primrec (fun q : ℕ × List Bool => q.2.length.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hp)
    have hm₁ : Primrec (fun q : ℕ × List Bool => q.2.length.unpair.1 - 1) := Primrec.pred.comp hl₁
    have hm₂ : Primrec (fun q : ℕ × List Bool => q.2.length.unpair.2 - 1) := Primrec.pred.comp hl₂
    have hm₁1 := Primrec.fst.comp (Primrec.unpair.comp hm₁)
    have hm₁2 := Primrec.snd.comp (Primrec.unpair.comp hm₁)
    have hm₂1 := Primrec.fst.comp (Primrec.unpair.comp hm₂)
    have hm₂2 := Primrec.snd.comp (Primrec.unpair.comp hm₂)
    have heqCode := primrec_tagPair.comp (Primrec.const 1)
      (primrec_tagPair.comp (Primrec.const 1)
        (Primrec₂.natPair.comp (Primrec.const 0) (Primrec₂.natPair.comp hm₁1 hm₂1)))
    have hmem := primrec_memNatList.comp heqCode Primrec.fst
    have hrec := Primrec.option_getD.comp
      (Primrec.list_getElem?.comp Primrec.snd (Primrec₂.natPair.comp hm₁2 hm₂2))
      (Primrec.const false)
    have hres :=
      Primrec.ite (Primrec.eq.comp hl₁ (Primrec.const 0))
        (primrec_decide_eq hl₂ (Primrec.const 0))
        (Primrec.ite (Primrec.eq.comp hl₂ (Primrec.const 0))
          (Primrec.const false)
          (Primrec.and.comp hmem hrec))
    exact Primrec.option_some.comp hres
  refine Primrec.nat_strong_rec allPairEqInSeq hstep fun g p => ?_
  dsimp only [step]
  simp only [List.length_map, List.length_range]
  rw [allPairEqInSeq]
  by_cases h1 : p.unpair.1 = 0
  · simp [h1]
  · simp only [h1, ↓reduceDIte, ↓reduceIte]
    by_cases h2 : p.unpair.2 = 0
    · simp [h2]
    · have ha : (p.unpair.1 - 1).unpair.2 < p.unpair.1 :=
        lt_of_le_of_lt (Nat.unpair_right_le _) (Nat.sub_lt (Nat.pos_of_ne_zero h1) Nat.one_pos)
      have hb : (p.unpair.2 - 1).unpair.2 < p.unpair.2 :=
        lt_of_le_of_lt (Nat.unpair_right_le _) (Nat.sub_lt (Nat.pos_of_ne_zero h2) Nat.one_pos)
      have hlt : Nat.pair (p.unpair.1 - 1).unpair.2 (p.unpair.2 - 1).unpair.2 < p :=
        calc Nat.pair (p.unpair.1 - 1).unpair.2 (p.unpair.2 - 1).unpair.2
            < Nat.pair p.unpair.1 p.unpair.2 := pair_lt_pair_of_lt ha hb
          _ = p := Nat.pair_unpair p
      simp [h2, hlt]

theorem allPairEqInSeq_spec (E : EffectiveLanguage L) (Γ : List (Bool × L.Formula ℕ)) {k : ℕ}
    (ts ss : Fin k → L.Term ℕ) :
    allPairEqInSeq (encSeq E Γ)
      (Nat.pair
        (encodeNatList (List.ofFn fun i => encTerm E (n := 0) ((ts i).relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))))
        (encodeNatList (List.ofFn fun i => encTerm E (n := 0) ((ss i).relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))))) = true ↔
      ∀ i : Fin k, (true, (ts i).equal (ss i)) ∈ Γ := by
  induction k with
  | zero =>
    rw [allPairEqInSeq]
    simp [encodeNatList, Nat.unpair_pair]
  | succ k ih =>
    rw [allPairEqInSeq]
    simp only [List.ofFn_succ, encodeNatList, tagPair, Nat.unpair_pair, Nat.succ_ne_zero,
      ↓reduceDIte, Nat.add_sub_cancel, Bool.and_eq_true]
    have hhead :
        memNatList (tagPair 1 (tagPair 1 (Nat.pair 0
          (Nat.pair (encTerm E (n := 0) ((ts 0).relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))
            (encTerm E (n := 0) ((ss 0).relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))))))) (encSeq E Γ) = true ↔
        (true, (ts 0).equal (ss 0)) ∈ Γ := by
      unfold encSeq
      rw [memNatList_encodeNatList]
      have hcode : tagPair 1 (tagPair 1 (Nat.pair 0
          (Nat.pair (encTerm E (n := 0) ((ts 0).relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))
            (encTerm E (n := 0) ((ss 0).relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))))) =
          encSigned E (true, (ts 0).equal (ss 0)) := rfl
      rw [hcode, List.mem_map]
      constructor
      · rintro ⟨p, hp, heq⟩
        rw [encSigned_injective E heq] at hp
        exact hp
      · intro h; exact ⟨_, h, rfl⟩
    change memNatList (tagPair 1 (tagPair 1 (Nat.pair 0
          (Nat.pair (encTerm E (n := 0) ((ts 0).relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))
            (encTerm E (n := 0) ((ss 0).relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))))))) (encSeq E Γ) = true ∧ _ ↔ _
    rw [hhead, ih (fun i => ts i.succ) (fun i => ss i.succ)]
    exact ⟨fun ⟨h0, hs⟩ i => Fin.cases h0 hs i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

end PrimrecSyntax

/-! ### Part 3B: Single-Argument Primitive-Recursive Proof-Tree Verifier `checkProof` -/

section ProofChecker

variable {L : FirstOrder.Language.{0, 0}}

/-- Code constructors for signed formulas, connectives, terms, sequent cons, and proof nodes. -/
def trueCode (φc : ℕ) : ℕ := tagPair 1 φc
def falseCode (φc : ℕ) : ℕ := tagPair 0 φc
def botCode0 : ℕ := tagPair 0 0
def eqCode (t₁c t₂c : ℕ) : ℕ := tagPair 1 (Nat.pair 0 (Nat.pair t₁c t₂c))
def relCode0 (rc argsC : ℕ) : ℕ := tagPair 2 (Nat.pair 0 (Nat.pair rc argsC))
def impCode (φc ψc : ℕ) : ℕ := tagPair 3 (Nat.pair φc ψc)
def allCode (φc : ℕ) : ℕ := tagPair 4 φc
def funcTermCode (fc argsC : ℕ) : ℕ := tagPair 1 (Nat.pair fc argsC)
def freeVarTermCode (v : ℕ) : ℕ := tagPair 2 v
def consSeq (sCode g : ℕ) : ℕ := tagPair sCode g
def nodeSeq (d : ℕ) : ℕ := (d - 1).unpair.2.unpair.1
def mkNode (rule g pay : ℕ) : ℕ := tagPair rule (Nat.pair g pay)

@[simp]
theorem nodeSeq_mkNode (rule g pay : ℕ) : nodeSeq (mkNode rule g pay) = g := by
  simp [nodeSeq, mkNode, tagPair, Nat.unpair_pair]

private theorem primrec_trueCode : Primrec trueCode :=
  primrec_tagPair.comp (Primrec.const 1) Primrec.id

private theorem primrec_falseCode : Primrec falseCode :=
  primrec_tagPair.comp (Primrec.const 0) Primrec.id

private theorem primrec_eqCode : Primrec₂ eqCode :=
  primrec_tagPair.comp (Primrec.const 1)
    (Primrec₂.natPair.comp (Primrec.const 0) (Primrec₂.natPair.comp Primrec.fst Primrec.snd))

private theorem primrec_relCode0 : Primrec₂ relCode0 :=
  primrec_tagPair.comp (Primrec.const 2)
    (Primrec₂.natPair.comp (Primrec.const 0) (Primrec₂.natPair.comp Primrec.fst Primrec.snd))

private theorem primrec_impCode : Primrec₂ impCode :=
  primrec_tagPair.comp (Primrec.const 3) (Primrec₂.natPair.comp Primrec.fst Primrec.snd)

private theorem primrec_allCode : Primrec allCode :=
  primrec_tagPair.comp (Primrec.const 4) Primrec.id

private theorem primrec_funcTermCode : Primrec₂ funcTermCode :=
  primrec_tagPair.comp (Primrec.const 1) (Primrec₂.natPair.comp Primrec.fst Primrec.snd)

private theorem primrec_freeVarTermCode : Primrec freeVarTermCode :=
  primrec_tagPair.comp (Primrec.const 2) Primrec.id

private theorem primrec_consSeq : Primrec₂ consSeq := primrec_tagPair

private theorem primrec_nodeSeq : Primrec nodeSeq :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.pred)))

/-- Inversion helpers decoding verified Gödel-code memberships back to `FirstOrder.Language` ASTs. -/
theorem mem_true_of_memNatList (E : EffectiveLanguage L) {Γ : List (Bool × L.Formula ℕ)} {φc : ℕ}
    (h : memNatList (trueCode φc) (encSeq E Γ) = true) :
    ∃ φ : L.Formula ℕ, encBF E φ = φc ∧ (true, φ) ∈ Γ := by
  unfold encSeq at h
  rw [memNatList_encodeNatList, List.mem_map] at h
  rcases h with ⟨⟨s, φ⟩, hmem, heq⟩
  obtain ⟨hs, hφ⟩ := tagPair_injective heq
  have hs' : s = true := by cases s <;> simp_all
  subst hs'
  exact ⟨φ, hφ, hmem⟩

theorem mem_false_of_memNatList (E : EffectiveLanguage L) {Γ : List (Bool × L.Formula ℕ)} {φc : ℕ}
    (h : memNatList (falseCode φc) (encSeq E Γ) = true) :
    ∃ φ : L.Formula ℕ, encBF E φ = φc ∧ (false, φ) ∈ Γ := by
  unfold encSeq at h
  rw [memNatList_encodeNatList, List.mem_map] at h
  rcases h with ⟨⟨s, φ⟩, hmem, heq⟩
  obtain ⟨hs, hφ⟩ := tagPair_injective heq
  have hs' : s = false := by cases s <;> simp_all
  subst hs'
  exact ⟨φ, hφ, hmem⟩

theorem memNatList_true_of_mem (E : EffectiveLanguage L) {Γ : List (Bool × L.Formula ℕ)}
    {φ : L.Formula ℕ} (h : (true, φ) ∈ Γ) :
    memNatList (trueCode (encBF E φ)) (encSeq E Γ) = true := by
  unfold encSeq
  rw [memNatList_encodeNatList, List.mem_map]
  exact ⟨(true, φ), h, rfl⟩

theorem memNatList_false_of_mem (E : EffectiveLanguage L) {Γ : List (Bool × L.Formula ℕ)}
    {φ : L.Formula ℕ} (h : (false, φ) ∈ Γ) :
    memNatList (falseCode (encBF E φ)) (encSeq E Γ) = true := by
  unfold encSeq
  rw [memNatList_encodeNatList, List.mem_map]
  exact ⟨(false, φ), h, rfl⟩

theorem eq_of_encBF_eq_botCode0 (E : EffectiveLanguage L) {φ : L.Formula ℕ}
    (h : encBF E φ = botCode0) : φ = ⊥ := by
  cases φ with
  | falsum => rfl
  | equal _ _ | rel _ _ | imp _ _ | all _ =>
    exact absurd (tagPair_injective h).1 (by decide)

theorem eq_of_encBF_eq_impCode (E : EffectiveLanguage L) {φ : L.Formula ℕ} {φc ψc : ℕ}
    (h : encBF E φ = impCode φc ψc) :
    ∃ φ₁ φ₂ : L.Formula ℕ, φ = (φ₁ ⟹ φ₂) ∧ encBF E φ₁ = φc ∧ encBF E φ₂ = ψc := by
  cases φ with
  | imp φ₁ φ₂ =>
    obtain ⟨_, hpay⟩ := tagPair_injective h
    have hu := congrArg Nat.unpair hpay
    simp only [Nat.unpair_pair, Prod.mk.injEq] at hu
    exact ⟨φ₁, φ₂, rfl, hu.1, hu.2⟩
  | falsum | equal _ _ | rel _ _ | all _ =>
    exact absurd (tagPair_injective h).1 (by decide)

theorem eq_of_encBF_eq_allCode (E : EffectiveLanguage L) {φ : L.Formula ℕ} {φc : ℕ}
    (h : encBF E φ = allCode φc) :
    ∃ φ₁ : L.BoundedFormula ℕ 1, φ = (∀' φ₁) ∧ encBF E φ₁ = φc := by
  cases φ with
  | all φ₁ =>
    obtain ⟨_, hpay⟩ := tagPair_injective h
    exact ⟨φ₁, rfl, hpay⟩
  | falsum | equal _ _ | rel _ _ | imp _ _ =>
    exact absurd (tagPair_injective h).1 (by decide)

theorem eq_of_encBF_eq_eqCode (E : EffectiveLanguage L) {φ : L.Formula ℕ} {t₁c t₂c : ℕ}
    (h : encBF E φ = eqCode t₁c t₂c) :
    ∃ t₁ t₂ : L.Term ℕ, φ = t₁.equal t₂ ∧
      encTerm E (n := 0) (t₁.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)) = t₁c ∧
      encTerm E (n := 0) (t₂.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)) = t₂c := by
  cases φ with
  | equal s₁ s₂ =>
    obtain ⟨_, hpay⟩ := tagPair_injective h
    have hu1 := congrArg Nat.unpair hpay
    simp only [Nat.unpair_pair, Prod.mk.injEq] at hu1
    have hu2 := congrArg Nat.unpair hu1.2
    simp only [Nat.unpair_pair, Prod.mk.injEq] at hu2
    refine ⟨unInlTerm s₁, unInlTerm s₂, ?_, ?_, ?_⟩
    · simp [Term.equal, Term.bdEqual]
    · simpa only [relabel_inl_unInlTerm] using hu2.1
    · simpa only [relabel_inl_unInlTerm] using hu2.2
  | falsum | rel _ _ | imp _ _ | all _ =>
    exact absurd (tagPair_injective h).1 (by decide)

theorem term0_of_chkTerm (E : EffectiveLanguage L) {tc : ℕ} (h : (chkTerm E 0 tc).1 = true) :
    ∃ t : L.Term ℕ, encTerm E (n := 0) (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)) = tc := by
  obtain ⟨s, hs⟩ := (chkTerm_spec E 0 tc).1.mp h
  refine ⟨unInlTerm s, ?_⟩
  simpa only [relabel_inl_unInlTerm] using hs

theorem termList0_of_chkTerm (E : EffectiveLanguage L) {k argsC : ℕ}
    (h : (chkTerm E 0 argsC).2 = some k) :
    ∃ ts : Fin k → L.Term ℕ,
      encodeNatList (List.ofFn fun i => encTerm E (n := 0) ((ts i).relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))) =
        argsC := by
  obtain ⟨ss, hss⟩ := ((chkTerm_spec E 0 argsC).2 k).mp h
  refine ⟨fun i => unInlTerm (ss i), ?_⟩
  simpa only [relabel_inl_unInlTerm] using hss

/-- Single-step dispatcher for the tableau proof-tree verifier `checkProof`, factored out from
recursion so the well-founded equation compiler elaborates in constant time. -/
def checkProofStep (E : EffectiveLanguage L) (rec : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | m + 1 =>
      let rule := m.unpair.1
      let g := m.unpair.2.unpair.1
      let pay := m.unpair.2.unpair.2
      if !isValidSeq E g then false
      else match rule with
      | 0 =>
        memNatList (trueCode pay) g && memNatList (falseCode pay) g
      | 1 =>
        memNatList (trueCode botCode0) g
      | 2 =>
        let φc := pay.unpair.1.unpair.1
        let ψc := pay.unpair.1.unpair.2
        let d₁ := pay.unpair.2.unpair.1
        let d₂ := pay.unpair.2.unpair.2
        memNatList (trueCode (impCode φc ψc)) g &&
        rec d₁ && decide (nodeSeq d₁ = consSeq (falseCode φc) g) &&
        rec d₂ && decide (nodeSeq d₂ = consSeq (trueCode ψc) g)
      | 3 =>
        let φc := pay.unpair.1.unpair.1
        let ψc := pay.unpair.1.unpair.2
        let d₁ := pay.unpair.2
        memNatList (falseCode (impCode φc ψc)) g &&
        rec d₁ && decide (nodeSeq d₁ = consSeq (trueCode φc) (consSeq (falseCode ψc) g))
      | 4 =>
        let φc := pay.unpair.1.unpair.1
        let tc := pay.unpair.1.unpair.2
        let d₁ := pay.unpair.2
        memNatList (trueCode (allCode φc)) g &&
        (chkTerm E 0 tc).1 &&
        rec d₁ && decide (nodeSeq d₁ = consSeq (trueCode (inst0BF tc φc)) g)
      | 5 =>
        let φc := pay.unpair.1.unpair.1
        let c := pay.unpair.1.unpair.2
        let d₁ := pay.unpair.2
        memNatList (falseCode (allCode φc)) g &&
        !hasFreeVarSeq c g &&
        rec d₁ &&
        decide (nodeSeq d₁ = consSeq (falseCode (inst0BF (freeVarTermCode c) φc)) g)
      | 6 =>
        let tc := pay.unpair.1
        let d₁ := pay.unpair.2
        (chkTerm E 0 tc).1 &&
        rec d₁ && decide (nodeSeq d₁ = consSeq (trueCode (eqCode tc tc)) g)
      | 7 =>
        let t₁c := pay.unpair.1.unpair.1
        let t₂c := pay.unpair.1.unpair.2
        let d₁ := pay.unpair.2
        memNatList (trueCode (eqCode t₁c t₂c)) g &&
        rec d₁ && decide (nodeSeq d₁ = consSeq (trueCode (eqCode t₂c t₁c)) g)
      | 8 =>
        let t₁c := pay.unpair.1.unpair.1
        let t₂c := pay.unpair.1.unpair.2.unpair.1
        let t₃c := pay.unpair.1.unpair.2.unpair.2
        let d₁ := pay.unpair.2
        memNatList (trueCode (eqCode t₁c t₂c)) g &&
        memNatList (trueCode (eqCode t₂c t₃c)) g &&
        rec d₁ && decide (nodeSeq d₁ = consSeq (trueCode (eqCode t₁c t₃c)) g)
      | 9 =>
        let fc := pay.unpair.1.unpair.1
        let tsC := pay.unpair.1.unpair.2.unpair.1
        let ssC := pay.unpair.1.unpair.2.unpair.2
        let d₁ := pay.unpair.2
        decide (E.fnArity fc ≠ none) &&
        decide (E.fnArity fc = (chkTerm E 0 tsC).2) &&
        decide (E.fnArity fc = (chkTerm E 0 ssC).2) &&
        allPairEqInSeq g (Nat.pair tsC ssC) &&
        rec d₁ &&
        decide (nodeSeq d₁ = consSeq (trueCode (eqCode (funcTermCode fc tsC) (funcTermCode fc ssC))) g)
      | 10 =>
        let rc := pay.unpair.1.unpair.1
        let tsC := pay.unpair.1.unpair.2.unpair.1
        let ssC := pay.unpair.1.unpair.2.unpair.2
        let d₁ := pay.unpair.2
        decide (E.relArity rc ≠ none) &&
        decide (E.relArity rc = (chkTerm E 0 tsC).2) &&
        decide (E.relArity rc = (chkTerm E 0 ssC).2) &&
        memNatList (trueCode (relCode0 rc tsC)) g &&
        allPairEqInSeq g (Nat.pair tsC ssC) &&
        rec d₁ &&
        decide (nodeSeq d₁ = consSeq (trueCode (relCode0 rc ssC)) g)
      | _ => false

/-- Single-argument primitive-recursive verifier for encoded tableau refutation trees `d : ℕ`.
Each node encodes `d = mkNode rule g pay = tagPair rule (Nat.pair g pay)` where `g` is the
concluded sequent and every subproof `d₁, d₂` stored inside `pay` is strictly `< d`. -/
def checkProof (E : EffectiveLanguage L) (d : ℕ) : Bool :=
  checkProofStep E (fun d' => if _h : d' < d then checkProof E d' else false) d
termination_by d

theorem checkProofStep_congr (E : EffectiveLanguage L) {r₁ r₂ : ℕ → Bool} {d : ℕ}
    (h : ∀ d' < d, r₁ d' = r₂ d') :
    checkProofStep E r₁ d = checkProofStep E r₂ d := by
  cases d with
  | zero => rfl
  | succ m =>
    have hpay : m.unpair.2.unpair.2 < m + 1 :=
      lt_of_le_of_lt (Nat.unpair_right_le _) (Nat.lt_succ_of_le (Nat.unpair_right_le m))
    have hd1_bin : m.unpair.2.unpair.2.unpair.2.unpair.1 < m + 1 :=
      lt_of_le_of_lt (Nat.unpair_left_le _) (lt_of_le_of_lt (Nat.unpair_right_le _) hpay)
    have hd2_bin : m.unpair.2.unpair.2.unpair.2.unpair.2 < m + 1 :=
      lt_of_le_of_lt (Nat.unpair_right_le _) (lt_of_le_of_lt (Nat.unpair_right_le _) hpay)
    have hd1_un : m.unpair.2.unpair.2.unpair.2 < m + 1 :=
      lt_of_le_of_lt (Nat.unpair_right_le _) hpay
    simp only [checkProofStep, h _ hd1_bin, h _ hd2_bin, h _ hd1_un]

theorem checkProof_eq_step (E : EffectiveLanguage L) (d : ℕ) :
    checkProof E d = checkProofStep E (checkProof E) d := by
  conv_lhs => rw [checkProof]
  exact checkProofStep_congr E fun d' hd' => by simp [hd']

theorem primrec_checkProof (E : EffectiveLanguage L) : Primrec (checkProof E) := by
  let step : Unit → List Bool → Option Bool := fun _ hist =>
    let d := hist.length
    if d = 0 then some false
    else
      let m := d - 1
      let rule := m.unpair.1
      let g := m.unpair.2.unpair.1
      let pay := m.unpair.2.unpair.2
      let res : Bool :=
        if !isValidSeq E g then false
        else if rule = 0 then
          memNatList (trueCode pay) g && memNatList (falseCode pay) g
        else if rule = 1 then
          memNatList (trueCode botCode0) g
        else if rule = 2 then
          let φc := pay.unpair.1.unpair.1
          let ψc := pay.unpair.1.unpair.2
          let d₁ := pay.unpair.2.unpair.1
          let d₂ := pay.unpair.2.unpair.2
          memNatList (trueCode (impCode φc ψc)) g &&
          hist[d₁]?.getD false && decide (nodeSeq d₁ = consSeq (falseCode φc) g) &&
          hist[d₂]?.getD false && decide (nodeSeq d₂ = consSeq (trueCode ψc) g)
        else if rule = 3 then
          let φc := pay.unpair.1.unpair.1
          let ψc := pay.unpair.1.unpair.2
          let d₁ := pay.unpair.2
          memNatList (falseCode (impCode φc ψc)) g &&
          hist[d₁]?.getD false &&
          decide (nodeSeq d₁ = consSeq (trueCode φc) (consSeq (falseCode ψc) g))
        else if rule = 4 then
          let φc := pay.unpair.1.unpair.1
          let tc := pay.unpair.1.unpair.2
          let d₁ := pay.unpair.2
          memNatList (trueCode (allCode φc)) g &&
          (chkTerm E 0 tc).1 &&
          hist[d₁]?.getD false && decide (nodeSeq d₁ = consSeq (trueCode (inst0BF tc φc)) g)
        else if rule = 5 then
          let φc := pay.unpair.1.unpair.1
          let c := pay.unpair.1.unpair.2
          let d₁ := pay.unpair.2
          memNatList (falseCode (allCode φc)) g &&
          !hasFreeVarSeq c g &&
          hist[d₁]?.getD false &&
          decide (nodeSeq d₁ = consSeq (falseCode (inst0BF (freeVarTermCode c) φc)) g)
        else if rule = 6 then
          let tc := pay.unpair.1
          let d₁ := pay.unpair.2
          (chkTerm E 0 tc).1 &&
          hist[d₁]?.getD false && decide (nodeSeq d₁ = consSeq (trueCode (eqCode tc tc)) g)
        else if rule = 7 then
          let t₁c := pay.unpair.1.unpair.1
          let t₂c := pay.unpair.1.unpair.2
          let d₁ := pay.unpair.2
          memNatList (trueCode (eqCode t₁c t₂c)) g &&
          hist[d₁]?.getD false && decide (nodeSeq d₁ = consSeq (trueCode (eqCode t₂c t₁c)) g)
        else if rule = 8 then
          let t₁c := pay.unpair.1.unpair.1
          let t₂c := pay.unpair.1.unpair.2.unpair.1
          let t₃c := pay.unpair.1.unpair.2.unpair.2
          let d₁ := pay.unpair.2
          memNatList (trueCode (eqCode t₁c t₂c)) g &&
          memNatList (trueCode (eqCode t₂c t₃c)) g &&
          hist[d₁]?.getD false && decide (nodeSeq d₁ = consSeq (trueCode (eqCode t₁c t₃c)) g)
        else if rule = 9 then
          let fc := pay.unpair.1.unpair.1
          let tsC := pay.unpair.1.unpair.2.unpair.1
          let ssC := pay.unpair.1.unpair.2.unpair.2
          let d₁ := pay.unpair.2
          decide (E.fnArity fc ≠ none) &&
          decide (E.fnArity fc = (chkTerm E 0 tsC).2) &&
          decide (E.fnArity fc = (chkTerm E 0 ssC).2) &&
          allPairEqInSeq g (Nat.pair tsC ssC) &&
          hist[d₁]?.getD false &&
          decide (nodeSeq d₁ = consSeq (trueCode (eqCode (funcTermCode fc tsC) (funcTermCode fc ssC))) g)
        else if rule = 10 then
          let rc := pay.unpair.1.unpair.1
          let tsC := pay.unpair.1.unpair.2.unpair.1
          let ssC := pay.unpair.1.unpair.2.unpair.2
          let d₁ := pay.unpair.2
          decide (E.relArity rc ≠ none) &&
          decide (E.relArity rc = (chkTerm E 0 tsC).2) &&
          decide (E.relArity rc = (chkTerm E 0 ssC).2) &&
          memNatList (trueCode (relCode0 rc tsC)) g &&
          allPairEqInSeq g (Nat.pair tsC ssC) &&
          hist[d₁]?.getD false &&
          decide (nodeSeq d₁ = consSeq (trueCode (relCode0 rc ssC)) g)
        else false
      some res
  have hstep : Primrec₂ step := by
    dsimp only [step]
    let Q := Unit × List Bool
    have hd : Primrec (fun q : Q => q.2.length) := Primrec.list_length.comp Primrec.snd
    have hm : Primrec (fun q : Q => q.2.length - 1) := Primrec.pred.comp hd
    have hrule : Primrec (fun q : Q => (q.2.length - 1).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hm)
    have hm2 : Primrec (fun q : Q => (q.2.length - 1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hm)
    have hg : Primrec (fun q : Q => ((q.2.length - 1).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hm2)
    have hpay : Primrec (fun q : Q => ((q.2.length - 1).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hm2)
    have hp1 : Primrec (fun q : Q => (((q.2.length - 1).unpair.2).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hpay)
    have hp2 : Primrec (fun q : Q => (((q.2.length - 1).unpair.2).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hpay)
    have hp11 : Primrec (fun q : Q => ((((q.2.length - 1).unpair.2).unpair.2).unpair.1).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hp1)
    have hp12 : Primrec (fun q : Q => ((((q.2.length - 1).unpair.2).unpair.2).unpair.1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hp1)
    have hp121 : Primrec (fun q : Q => (((((q.2.length - 1).unpair.2).unpair.2).unpair.1).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hp12)
    have hp122 : Primrec (fun q : Q => (((((q.2.length - 1).unpair.2).unpair.2).unpair.1).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hp12)
    have hp21 : Primrec (fun q : Q => ((((q.2.length - 1).unpair.2).unpair.2).unpair.2).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hp2)
    have hp22 : Primrec (fun q : Q => ((((q.2.length - 1).unpair.2).unpair.2).unpair.2).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hp2)
    have hok_un := Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hp2) (Primrec.const false)
    have hok_d1 := Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hp21) (Primrec.const false)
    have hok_d2 := Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hp22) (Primrec.const false)
    have hr0 := Primrec.and.comp
      (primrec_memNatList.comp (primrec_trueCode.comp hpay) hg)
      (primrec_memNatList.comp (primrec_falseCode.comp hpay) hg)
    have hr1 := primrec_memNatList.comp (Primrec.const (trueCode botCode0)) hg
    have hr2 := Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (primrec_memNatList.comp (primrec_trueCode.comp (primrec_impCode.comp hp11 hp12)) hg)
            hok_d1)
          (primrec_decide_eq (primrec_nodeSeq.comp hp21)
            (primrec_consSeq.comp (primrec_falseCode.comp hp11) hg)))
        hok_d2)
      (primrec_decide_eq (primrec_nodeSeq.comp hp22)
        (primrec_consSeq.comp (primrec_trueCode.comp hp12) hg))
    have hr3 := Primrec.and.comp
      (Primrec.and.comp
        (primrec_memNatList.comp (primrec_falseCode.comp (primrec_impCode.comp hp11 hp12)) hg)
        hok_un)
      (primrec_decide_eq (primrec_nodeSeq.comp hp2)
        (primrec_consSeq.comp (primrec_trueCode.comp hp11)
          (primrec_consSeq.comp (primrec_falseCode.comp hp12) hg)))
    have hr4 := Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (primrec_memNatList.comp (primrec_trueCode.comp (primrec_allCode.comp hp11)) hg)
          (Primrec.fst.comp ((primrec_chkTerm E).comp (Primrec.const 0) hp12)))
        hok_un)
      (primrec_decide_eq (primrec_nodeSeq.comp hp2)
        (primrec_consSeq.comp (primrec_trueCode.comp (primrec_inst0BF.comp hp12 hp11)) hg))
    have hr5 := Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (primrec_memNatList.comp (primrec_falseCode.comp (primrec_allCode.comp hp11)) hg)
          (Primrec.not.comp (primrec_hasFreeVarSeq.comp hp12 hg)))
        hok_un)
      (primrec_decide_eq (primrec_nodeSeq.comp hp2)
        (primrec_consSeq.comp
          (primrec_falseCode.comp (primrec_inst0BF.comp (primrec_freeVarTermCode.comp hp12) hp11)) hg))
    have hr6 := Primrec.and.comp
      (Primrec.and.comp
        (Primrec.fst.comp ((primrec_chkTerm E).comp (Primrec.const 0) hp1))
        hok_un)
      (primrec_decide_eq (primrec_nodeSeq.comp hp2)
        (primrec_consSeq.comp (primrec_trueCode.comp (primrec_eqCode.comp hp1 hp1)) hg))
    have hr7 := Primrec.and.comp
      (Primrec.and.comp
        (primrec_memNatList.comp (primrec_trueCode.comp (primrec_eqCode.comp hp11 hp12)) hg)
        hok_un)
      (primrec_decide_eq (primrec_nodeSeq.comp hp2)
        (primrec_consSeq.comp (primrec_trueCode.comp (primrec_eqCode.comp hp12 hp11)) hg))
    have hr8 := Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (primrec_memNatList.comp (primrec_trueCode.comp (primrec_eqCode.comp hp11 hp121)) hg)
          (primrec_memNatList.comp (primrec_trueCode.comp (primrec_eqCode.comp hp121 hp122)) hg))
        hok_un)
      (primrec_decide_eq (primrec_nodeSeq.comp hp2)
        (primrec_consSeq.comp (primrec_trueCode.comp (primrec_eqCode.comp hp11 hp122)) hg))
    have hr9 := Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (Primrec.and.comp
              (primrec_decide_ne (E.primrec_fnArity.comp hp11) (Primrec.const none))
              (primrec_decide_eq (E.primrec_fnArity.comp hp11)
                (Primrec.snd.comp ((primrec_chkTerm E).comp (Primrec.const 0) hp121))))
            (primrec_decide_eq (E.primrec_fnArity.comp hp11)
              (Primrec.snd.comp ((primrec_chkTerm E).comp (Primrec.const 0) hp122))))
          (primrec_allPairEqInSeq.comp hg (Primrec₂.natPair.comp hp121 hp122)))
        hok_un)
      (primrec_decide_eq (primrec_nodeSeq.comp hp2)
        (primrec_consSeq.comp
          (primrec_trueCode.comp (primrec_eqCode.comp
            (primrec_funcTermCode.comp hp11 hp121) (primrec_funcTermCode.comp hp11 hp122))) hg))
    have hr10 := Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (Primrec.and.comp
              (Primrec.and.comp
                (primrec_decide_ne (E.primrec_relArity.comp hp11) (Primrec.const none))
                (primrec_decide_eq (E.primrec_relArity.comp hp11)
                  (Primrec.snd.comp ((primrec_chkTerm E).comp (Primrec.const 0) hp121))))
              (primrec_decide_eq (E.primrec_relArity.comp hp11)
                (Primrec.snd.comp ((primrec_chkTerm E).comp (Primrec.const 0) hp122))))
            (primrec_memNatList.comp (primrec_trueCode.comp (primrec_relCode0.comp hp11 hp121)) hg))
          (primrec_allPairEqInSeq.comp hg (Primrec₂.natPair.comp hp121 hp122)))
        hok_un)
      (primrec_decide_eq (primrec_nodeSeq.comp hp2)
        (primrec_consSeq.comp (primrec_trueCode.comp (primrec_relCode0.comp hp11 hp122)) hg))
    have hrules :=
      Primrec.ite (Primrec.eq.comp (Primrec.not.comp ((primrec_isValidSeq E).comp hg)) (Primrec.const true))
        (Primrec.const false)
        (Primrec.ite (Primrec.eq.comp hrule (Primrec.const 0)) hr0
          (Primrec.ite (Primrec.eq.comp hrule (Primrec.const 1)) hr1
            (Primrec.ite (Primrec.eq.comp hrule (Primrec.const 2)) hr2
              (Primrec.ite (Primrec.eq.comp hrule (Primrec.const 3)) hr3
                (Primrec.ite (Primrec.eq.comp hrule (Primrec.const 4)) hr4
                  (Primrec.ite (Primrec.eq.comp hrule (Primrec.const 5)) hr5
                    (Primrec.ite (Primrec.eq.comp hrule (Primrec.const 6)) hr6
                      (Primrec.ite (Primrec.eq.comp hrule (Primrec.const 7)) hr7
                        (Primrec.ite (Primrec.eq.comp hrule (Primrec.const 8)) hr8
                          (Primrec.ite (Primrec.eq.comp hrule (Primrec.const 9)) hr9
                            (Primrec.ite (Primrec.eq.comp hrule (Primrec.const 10)) hr10
                              (Primrec.const false))))))))))))
    exact Primrec.ite (Primrec.eq.comp hd (Primrec.const 0))
      (Primrec.const (some false)) (Primrec.option_some.comp hrules)
  have h2 : Primrec₂ (fun (_ : Unit) (d : ℕ) => checkProof E d) := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) (d : ℕ) => checkProof E d) hstep fun _ d => ?_
    cases d with
    | zero => rw [checkProof_eq_step]; simp [step, checkProofStep]
    | succ m =>
      have hpay : m.unpair.2.unpair.2 < m + 1 :=
        lt_of_le_of_lt (Nat.unpair_right_le _) (Nat.lt_succ_of_le (Nat.unpair_right_le m))
      have hd1_bin : m.unpair.2.unpair.2.unpair.2.unpair.1 < m + 1 :=
        lt_of_le_of_lt (Nat.unpair_left_le _) (lt_of_le_of_lt (Nat.unpair_right_le _) hpay)
      have hd2_bin : m.unpair.2.unpair.2.unpair.2.unpair.2 < m + 1 :=
        lt_of_le_of_lt (Nat.unpair_right_le _) (lt_of_le_of_lt (Nat.unpair_right_le _) hpay)
      have hd1_un : m.unpair.2.unpair.2.unpair.2 < m + 1 :=
        lt_of_le_of_lt (Nat.unpair_right_le _) hpay
      simp only [step, List.length_map, List.length_range, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, Nat.add_sub_cancel, List.getElem?_map, List.getElem?_range,
        hd1_bin, hd2_bin, hd1_un, Option.map_some, Option.getD_some]
      conv_rhs => rw [checkProof_eq_step]
      dsimp only [checkProofStep]
      congr 1
      generalize m.unpair.1 = r
      match r with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
        simp only [Nat.reduceEqDiff, ↓reduceIte]
      | k + 11 =>
        have hne : ∀ j ≤ 10, k + 11 ≠ j := fun j hj => by omega
        simp only [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide),
          hne 3 (by decide), hne 4 (by decide), hne 5 (by decide),
          hne 6 (by decide), hne 7 (by decide), hne 8 (by decide),
          hne 9 (by decide), hne 10 (by decide), ↓reduceIte]
  exact h2.comp (Primrec.const ()) Primrec.id

/-- **Soundness of `checkProof`**: every code `d` accepted by `checkProof E` decodes to a genuine
`Refutable Γ` with `encSeq E Γ = nodeSeq d`. -/
theorem checkProof_sound (E : EffectiveLanguage L) (d : ℕ) (hd : checkProof E d = true) :
    ∃ Γ : List (Bool × L.Formula ℕ), encSeq E Γ = nodeSeq d ∧ Refutable Γ := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero => rw [checkProof_eq_step] at hd; simp [checkProofStep] at hd
    | succ m =>
      have hpay : m.unpair.2.unpair.2 < m + 1 :=
        lt_of_le_of_lt (Nat.unpair_right_le _) (Nat.lt_succ_of_le (Nat.unpair_right_le m))
      have hd1_bin : m.unpair.2.unpair.2.unpair.2.unpair.1 < m + 1 :=
        lt_of_le_of_lt (Nat.unpair_left_le _) (lt_of_le_of_lt (Nat.unpair_right_le _) hpay)
      have hd2_bin : m.unpair.2.unpair.2.unpair.2.unpair.2 < m + 1 :=
        lt_of_le_of_lt (Nat.unpair_right_le _) (lt_of_le_of_lt (Nat.unpair_right_le _) hpay)
      have hd1_un : m.unpair.2.unpair.2.unpair.2 < m + 1 :=
        lt_of_le_of_lt (Nat.unpair_right_le _) hpay
      rw [checkProof_eq_step] at hd
      dsimp only [checkProofStep] at hd
      have hvalid : isValidSeq E m.unpair.2.unpair.1 = true := by
        cases hv : isValidSeq E m.unpair.2.unpair.1
        · simp [hv] at hd
        · rfl
      simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd
      obtain ⟨Γ, hΓ⟩ := (isValidSeq_spec E m.unpair.2.unpair.1).mp hvalid
      have hnode : nodeSeq (m + 1) = encSeq E Γ := by
        simp only [nodeSeq, Nat.add_sub_cancel, hΓ]
      refine ⟨Γ, hnode.symm, ?_⟩
      set pay := m.unpair.2.unpair.2
      rw [← hΓ] at hd
      match hr : m.unpair.1 with
      | 0 =>
        simp only [hr, Bool.and_eq_true] at hd
        obtain ⟨φ₁, hφ₁, hmemT⟩ := mem_true_of_memNatList E hd.1
        obtain ⟨φ₂, hφ₂, hmemF⟩ := mem_false_of_memNatList E hd.2
        have heq : φ₁ = φ₂ := encBF_injective E (hφ₁.trans hφ₂.symm)
        subst heq
        exact Refutable.ax hmemT hmemF
      | 1 =>
        simp only [hr] at hd
        obtain ⟨φ, hφ, hmem⟩ := mem_true_of_memNatList E hd
        rw [eq_of_encBF_eq_botCode0 E hφ] at hmem
        exact Refutable.botT hmem
      | 2 =>
        simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hd
        rcases hd with ⟨⟨⟨⟨hmem, hd1⟩, hseq1⟩, hd2⟩, hseq2⟩
        obtain ⟨φ, hφ, hmemI⟩ := mem_true_of_memNatList E hmem
        obtain ⟨φ₁, φ₂, rfl, hφ₁, hφ₂⟩ := eq_of_encBF_eq_impCode E hφ
        obtain ⟨Γ₁, hΓ₁, href₁⟩ := ih _ hd1_bin hd1
        obtain ⟨Γ₂, hΓ₂, href₂⟩ := ih _ hd2_bin hd2
        have h1 : Γ₁ = (false, φ₁) :: Γ := encSeq_injective E (by
          rw [hΓ₁, hseq1, ← hφ₁]; rfl)
        have h2 : Γ₂ = (true, φ₂) :: Γ := encSeq_injective E (by
          rw [hΓ₂, hseq2, ← hφ₂]; rfl)
        rw [h1] at href₁; rw [h2] at href₂
        exact Refutable.impT hmemI href₁ href₂
      | 3 =>
        simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hd
        rcases hd with ⟨⟨hmem, hd1⟩, hseq1⟩
        obtain ⟨φ, hφ, hmemI⟩ := mem_false_of_memNatList E hmem
        obtain ⟨φ₁, φ₂, rfl, hφ₁, hφ₂⟩ := eq_of_encBF_eq_impCode E hφ
        obtain ⟨Γ₁, hΓ₁, href₁⟩ := ih _ hd1_un hd1
        have h1 : Γ₁ = (true, φ₁) :: (false, φ₂) :: Γ := encSeq_injective E (by
          rw [hΓ₁, hseq1, ← hφ₁, ← hφ₂]; rfl)
        rw [h1] at href₁
        exact Refutable.impF hmemI href₁
      | 4 =>
        simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hd
        rcases hd with ⟨⟨⟨hmem, htc⟩, hd1⟩, hseq1⟩
        obtain ⟨φ, hφ, hmemA⟩ := mem_true_of_memNatList E hmem
        obtain ⟨φ₁, rfl, hφ₁⟩ := eq_of_encBF_eq_allCode E hφ
        obtain ⟨t, ht⟩ := term0_of_chkTerm E htc
        obtain ⟨Γ₁, hΓ₁, href₁⟩ := ih _ hd1_un hd1
        have h1 : Γ₁ = (true, bfInst0 t φ₁) :: Γ := encSeq_injective E (by
          rw [hΓ₁, hseq1, ← ht, ← hφ₁, inst0BF_encBF E t φ₁]; rfl)
        rw [h1] at href₁
        exact Refutable.allT t hmemA href₁
      | 5 =>
        simp only [hr, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hd
        rcases hd with ⟨⟨⟨hmem, hfresh⟩, hd1⟩, hseq1⟩
        obtain ⟨φ, hφ, hmemA⟩ := mem_false_of_memNatList E hmem
        obtain ⟨φ₁, rfl, hφ₁⟩ := eq_of_encBF_eq_allCode E hφ
        obtain ⟨Γ₁, hΓ₁, href₁⟩ := ih _ hd1_un hd1
        have hfresh' : ∀ p ∈ Γ, pay.unpair.1.unpair.2 ∉ p.2.freeVarFinset :=
          (hasFreeVarSeq_encSeq E _ Γ).mp hfresh
        have hvc : freeVarTermCode pay.unpair.1.unpair.2 =
            encTerm E (n := 0) ((Term.var pay.unpair.1.unpair.2).relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)) := rfl
        have h1 : Γ₁ = (false, bfInst0 (.var pay.unpair.1.unpair.2) φ₁) :: Γ := encSeq_injective E (by
          rw [hΓ₁, hseq1, hvc, ← hφ₁, inst0BF_encBF E (.var pay.unpair.1.unpair.2) φ₁]; rfl)
        rw [h1] at href₁
        exact Refutable.allF pay.unpair.1.unpair.2 hmemA hfresh' href₁
      | 6 =>
        simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hd
        rcases hd with ⟨⟨htc, hd1⟩, hseq1⟩
        obtain ⟨t, ht⟩ := term0_of_chkTerm E htc
        obtain ⟨Γ₁, hΓ₁, href₁⟩ := ih _ hd1_un hd1
        have h1 : Γ₁ = (true, t.equal t) :: Γ := encSeq_injective E (by
          rw [hΓ₁, hseq1, ← ht]; rfl)
        rw [h1] at href₁
        exact Refutable.eqRefl t href₁
      | 7 =>
        simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hd
        rcases hd with ⟨⟨hmem, hd1⟩, hseq1⟩
        obtain ⟨φ, hφ, hmemE⟩ := mem_true_of_memNatList E hmem
        obtain ⟨t₁, t₂, rfl, ht₁, ht₂⟩ := eq_of_encBF_eq_eqCode E hφ
        obtain ⟨Γ₁, hΓ₁, href₁⟩ := ih _ hd1_un hd1
        have h1 : Γ₁ = (true, t₂.equal t₁) :: Γ := encSeq_injective E (by
          rw [hΓ₁, hseq1, ← ht₁, ← ht₂]; rfl)
        rw [h1] at href₁
        exact Refutable.eqSymm hmemE href₁
      | 8 =>
        simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hd
        rcases hd with ⟨⟨⟨hmem1, hmem2⟩, hd1⟩, hseq1⟩
        obtain ⟨φ₁, hφ₁, hmemE₁⟩ := mem_true_of_memNatList E hmem1
        obtain ⟨t₁, t₂, rfl, ht₁, ht₂⟩ := eq_of_encBF_eq_eqCode E hφ₁
        obtain ⟨φ₂, hφ₂, hmemE₂⟩ := mem_true_of_memNatList E hmem2
        obtain ⟨t₂', t₃, rfl, ht₂', ht₃⟩ := eq_of_encBF_eq_eqCode E hφ₂
        have ht₂_eq : t₂ = t₂' := by
          have h := encTerm_injective E (n := 0) (ht₂.trans ht₂'.symm)
          have h' := congrArg unInlTerm h
          simpa using h'
        subst ht₂_eq
        obtain ⟨Γ₁, hΓ₁, href₁⟩ := ih _ hd1_un hd1
        have h1 : Γ₁ = (true, t₁.equal t₃) :: Γ := encSeq_injective E (by
          rw [hΓ₁, hseq1, ← ht₁, ← ht₃]; rfl)
        rw [h1] at href₁
        exact Refutable.eqTrans hmemE₁ hmemE₂ href₁
      | 9 =>
        simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hd
        rcases hd with ⟨⟨⟨⟨⟨hfn_ne, hfn_ts⟩, hfn_ss⟩, hpair⟩, hd1⟩, hseq1⟩
        obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hfn_ne
        obtain ⟨f, hf⟩ := (E.fnArity_spec _ k).mp hk
        obtain ⟨ts, hts⟩ := termList0_of_chkTerm E (hfn_ts.symm.trans hk)
        obtain ⟨ss, hss⟩ := termList0_of_chkTerm E (hfn_ss.symm.trans hk)
        have hEs : ∀ i : Fin k, (true, (ts i).equal (ss i)) ∈ Γ :=
          (allPairEqInSeq_spec E Γ ts ss).mp (by rwa [hts, hss])
        obtain ⟨Γ₁, hΓ₁, href₁⟩ := ih _ hd1_un hd1
        have h1 : Γ₁ = (true, (Term.func f ts).equal (Term.func f ss)) :: Γ :=
          encSeq_injective E (by
            rw [hΓ₁, hseq1, ← hf, ← hts, ← hss]; rfl)
        rw [h1] at href₁
        exact Refutable.eqFunc f ts ss hEs href₁
      | 10 =>
        simp only [hr, Bool.and_eq_true, decide_eq_true_eq] at hd
        rcases hd with ⟨⟨⟨⟨⟨⟨hrel_ne, hrel_ts⟩, hrel_ss⟩, hmemR⟩, hpair⟩, hd1⟩, hseq1⟩
        obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hrel_ne
        obtain ⟨R, hR⟩ := (E.relArity_spec _ k).mp hk
        obtain ⟨ts, hts⟩ := termList0_of_chkTerm E (hrel_ts.symm.trans hk)
        obtain ⟨ss, hss⟩ := termList0_of_chkTerm E (hrel_ss.symm.trans hk)
        have hEs : ∀ i : Fin k, (true, (ts i).equal (ss i)) ∈ Γ :=
          (allPairEqInSeq_spec E Γ ts ss).mp (by rwa [hts, hss])
        have hRmem : (true, R.formula ts) ∈ Γ := by
          obtain ⟨φ, hφ, hmem⟩ := mem_true_of_memNatList E hmemR
          have hφ_eq : φ = R.formula ts := encBF_injective E (by
            rw [hφ, ← hR, ← hts]; rfl)
          rwa [← hφ_eq]
        obtain ⟨Γ₁, hΓ₁, href₁⟩ := ih _ hd1_un hd1
        have h1 : Γ₁ = (true, R.formula ss) :: Γ := encSeq_injective E (by
          rw [hΓ₁, hseq1, ← hR, ← hss]; rfl)
        rw [h1] at href₁
        exact Refutable.eqRel R ts ss hRmem hEs href₁
      | _ + 11 =>
        simp only [hr] at hd
        cases hd

/-- **Completeness of `checkProof`**: every derivation `Refutable Γ` encodes to a natural number
`d` accepted by `checkProof E` with `nodeSeq d = encSeq E Γ`. -/
theorem checkProof_complete (E : EffectiveLanguage L) {Γ : List (Bool × L.Formula ℕ)}
    (h : Refutable Γ) :
    ∃ d : ℕ, checkProof E d = true ∧ nodeSeq d = encSeq E Γ := by
  induction h with
  | @ax Γ φ hT hF =>
    refine ⟨mkNode 0 (encSeq E Γ) (encBF E φ), ?_, nodeSeq_mkNode _ _ _⟩
    rw [checkProof_eq_step, mkNode, tagPair, checkProofStep]
    have hv : isValidSeq E (encSeq E Γ) = true := (isValidSeq_spec E _).mpr ⟨Γ, rfl⟩
    simp [Nat.unpair_pair, hv, memNatList_true_of_mem E hT, memNatList_false_of_mem E hF]
  | @botT Γ hB =>
    refine ⟨mkNode 1 (encSeq E Γ) 0, ?_, nodeSeq_mkNode _ _ _⟩
    rw [checkProof_eq_step, mkNode, tagPair, checkProofStep]
    have hv : isValidSeq E (encSeq E Γ) = true := (isValidSeq_spec E _).mpr ⟨Γ, rfl⟩
    have hm : memNatList (trueCode botCode0) (encSeq E Γ) = true := memNatList_true_of_mem E hB
    simp [Nat.unpair_pair, hv, hm]
  | @impT Γ φ ψ hI _ _ ih₁ ih₂ =>
    obtain ⟨d₁, hd₁, hs₁⟩ := ih₁
    obtain ⟨d₂, hd₂, hs₂⟩ := ih₂
    refine ⟨mkNode 2 (encSeq E Γ) (Nat.pair (Nat.pair (encBF E φ) (encBF E ψ)) (Nat.pair d₁ d₂)),
      ?_, nodeSeq_mkNode _ _ _⟩
    rw [checkProof_eq_step, mkNode, tagPair, checkProofStep]
    have hv : isValidSeq E (encSeq E Γ) = true := (isValidSeq_spec E _).mpr ⟨Γ, rfl⟩
    have hm : memNatList (trueCode (impCode (encBF E φ) (encBF E ψ))) (encSeq E Γ) = true :=
      memNatList_true_of_mem E hI
    have hseq1 : consSeq (falseCode (encBF E φ)) (encSeq E Γ) = encSeq E ((false, φ) :: Γ) := rfl
    have hseq2 : consSeq (trueCode (encBF E ψ)) (encSeq E Γ) = encSeq E ((true, ψ) :: Γ) := rfl
    simp [Nat.unpair_pair, hv, hm, hd₁, hd₂, hs₁, hs₂, hseq1, hseq2]
  | @impF Γ φ ψ hI _ ih =>
    obtain ⟨d₁, hd₁, hs₁⟩ := ih
    refine ⟨mkNode 3 (encSeq E Γ) (Nat.pair (Nat.pair (encBF E φ) (encBF E ψ)) d₁),
      ?_, nodeSeq_mkNode _ _ _⟩
    rw [checkProof_eq_step, mkNode, tagPair, checkProofStep]
    have hv : isValidSeq E (encSeq E Γ) = true := (isValidSeq_spec E _).mpr ⟨Γ, rfl⟩
    have hm : memNatList (falseCode (impCode (encBF E φ) (encBF E ψ))) (encSeq E Γ) = true :=
      memNatList_false_of_mem E hI
    have hseq : consSeq (trueCode (encBF E φ)) (consSeq (falseCode (encBF E ψ)) (encSeq E Γ)) =
        encSeq E ((true, φ) :: (false, ψ) :: Γ) := rfl
    simp [Nat.unpair_pair, hv, hm, hd₁, hs₁, hseq]
  | @allT Γ φ t hA _ ih =>
    obtain ⟨d₁, hd₁, hs₁⟩ := ih
    let tc := encTerm E (n := 0) (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))
    refine ⟨mkNode 4 (encSeq E Γ) (Nat.pair (Nat.pair (encBF E φ) tc) d₁),
      ?_, nodeSeq_mkNode _ _ _⟩
    rw [checkProof_eq_step, mkNode, tagPair, checkProofStep]
    have hv : isValidSeq E (encSeq E Γ) = true := (isValidSeq_spec E _).mpr ⟨Γ, rfl⟩
    have hm : memNatList (trueCode (allCode (encBF E φ))) (encSeq E Γ) = true :=
      memNatList_true_of_mem E hA
    have htc : (chkTerm E 0 tc).1 = true := (chkTerm_spec E 0 tc).1.mpr ⟨_, rfl⟩
    have hinst : inst0BF tc (encBF E φ) = encBF E (bfInst0 t φ) := inst0BF_encBF E t φ
    have hseq : consSeq (trueCode (encBF E (bfInst0 t φ))) (encSeq E Γ) =
        encSeq E ((true, bfInst0 t φ) :: Γ) := rfl
    simp [Nat.unpair_pair, hv, hm, htc, hd₁, hs₁, hinst, hseq]
  | @allF Γ φ c hA hfresh _ ih =>
    obtain ⟨d₁, hd₁, hs₁⟩ := ih
    refine ⟨mkNode 5 (encSeq E Γ) (Nat.pair (Nat.pair (encBF E φ) c) d₁),
      ?_, nodeSeq_mkNode _ _ _⟩
    rw [checkProof_eq_step, mkNode, tagPair, checkProofStep]
    have hv : isValidSeq E (encSeq E Γ) = true := (isValidSeq_spec E _).mpr ⟨Γ, rfl⟩
    have hm : memNatList (falseCode (allCode (encBF E φ))) (encSeq E Γ) = true :=
      memNatList_false_of_mem E hA
    have hf : hasFreeVarSeq c (encSeq E Γ) = false := (hasFreeVarSeq_encSeq E c Γ).mpr hfresh
    have hinst : inst0BF (freeVarTermCode c) (encBF E φ) = encBF E (bfInst0 (.var c) φ) :=
      inst0BF_encBF E (.var c) φ
    have hseq : consSeq (falseCode (encBF E (bfInst0 (.var c) φ))) (encSeq E Γ) =
        encSeq E ((false, bfInst0 (.var c) φ) :: Γ) := rfl
    simp [Nat.unpair_pair, hv, hm, hf, hd₁, hs₁, hinst, hseq]
  | @eqRefl Γ t _ ih =>
    obtain ⟨d₁, hd₁, hs₁⟩ := ih
    let tc := encTerm E (n := 0) (t.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))
    refine ⟨mkNode 6 (encSeq E Γ) (Nat.pair tc d₁), ?_, nodeSeq_mkNode _ _ _⟩
    rw [checkProof_eq_step, mkNode, tagPair, checkProofStep]
    have hv : isValidSeq E (encSeq E Γ) = true := (isValidSeq_spec E _).mpr ⟨Γ, rfl⟩
    have htc : (chkTerm E 0 tc).1 = true := (chkTerm_spec E 0 tc).1.mpr ⟨_, rfl⟩
    have hseq : consSeq (trueCode (eqCode tc tc)) (encSeq E Γ) = encSeq E ((true, t.equal t) :: Γ) := rfl
    simp [Nat.unpair_pair, hv, htc, hd₁, hs₁, hseq]
  | @eqSymm Γ t₁ t₂ hE _ ih =>
    obtain ⟨d₁, hd₁, hs₁⟩ := ih
    let t₁c := encTerm E (n := 0) (t₁.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))
    let t₂c := encTerm E (n := 0) (t₂.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))
    refine ⟨mkNode 7 (encSeq E Γ) (Nat.pair (Nat.pair t₁c t₂c) d₁), ?_, nodeSeq_mkNode _ _ _⟩
    rw [checkProof_eq_step, mkNode, tagPair, checkProofStep]
    have hv : isValidSeq E (encSeq E Γ) = true := (isValidSeq_spec E _).mpr ⟨Γ, rfl⟩
    have hm : memNatList (trueCode (eqCode t₁c t₂c)) (encSeq E Γ) = true :=
      memNatList_true_of_mem E hE
    have hseq : consSeq (trueCode (eqCode t₂c t₁c)) (encSeq E Γ) = encSeq E ((true, t₂.equal t₁) :: Γ) := rfl
    simp [Nat.unpair_pair, hv, hm, hd₁, hs₁, hseq]
  | @eqTrans Γ t₁ t₂ t₃ hE₁ hE₂ _ ih =>
    obtain ⟨d₁, hd₁, hs₁⟩ := ih
    let t₁c := encTerm E (n := 0) (t₁.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))
    let t₂c := encTerm E (n := 0) (t₂.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))
    let t₃c := encTerm E (n := 0) (t₃.relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0))
    refine ⟨mkNode 8 (encSeq E Γ) (Nat.pair (Nat.pair t₁c (Nat.pair t₂c t₃c)) d₁),
      ?_, nodeSeq_mkNode _ _ _⟩
    rw [checkProof_eq_step, mkNode, tagPair, checkProofStep]
    have hv : isValidSeq E (encSeq E Γ) = true := (isValidSeq_spec E _).mpr ⟨Γ, rfl⟩
    have hm1 : memNatList (trueCode (eqCode t₁c t₂c)) (encSeq E Γ) = true :=
      memNatList_true_of_mem E hE₁
    have hm2 : memNatList (trueCode (eqCode t₂c t₃c)) (encSeq E Γ) = true :=
      memNatList_true_of_mem E hE₂
    have hseq : consSeq (trueCode (eqCode t₁c t₃c)) (encSeq E Γ) = encSeq E ((true, t₁.equal t₃) :: Γ) := rfl
    simp [Nat.unpair_pair, hv, hm1, hm2, hd₁, hs₁, hseq]
  | @eqFunc Γ k f ts ss hEs _ ih =>
    obtain ⟨d₁, hd₁, hs₁⟩ := ih
    let fc := E.fnCode ⟨k, f⟩
    let tsC := encodeNatList (List.ofFn fun i => encTerm E (n := 0) ((ts i).relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))
    let ssC := encodeNatList (List.ofFn fun i => encTerm E (n := 0) ((ss i).relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))
    refine ⟨mkNode 9 (encSeq E Γ) (Nat.pair (Nat.pair fc (Nat.pair tsC ssC)) d₁),
      ?_, nodeSeq_mkNode _ _ _⟩
    rw [checkProof_eq_step, mkNode, tagPair, checkProofStep]
    have hv : isValidSeq E (encSeq E Γ) = true := (isValidSeq_spec E _).mpr ⟨Γ, rfl⟩
    have har : E.fnArity fc = some k := (E.fnArity_spec fc k).mpr ⟨f, rfl⟩
    have hts : (chkTerm E 0 tsC).2 = some k := ((chkTerm_spec E 0 tsC).2 k).mpr ⟨_, rfl⟩
    have hss : (chkTerm E 0 ssC).2 = some k := ((chkTerm_spec E 0 ssC).2 k).mpr ⟨_, rfl⟩
    have hpair : allPairEqInSeq (encSeq E Γ) (Nat.pair tsC ssC) = true :=
      (allPairEqInSeq_spec E Γ ts ss).mpr hEs
    have hseq : consSeq (trueCode (eqCode (funcTermCode fc tsC) (funcTermCode fc ssC))) (encSeq E Γ) =
        encSeq E ((true, (Term.func f ts).equal (Term.func f ss)) :: Γ) := rfl
    simp [Nat.unpair_pair, hv, har, hts, hss, hpair, hd₁, hs₁, hseq]
  | @eqRel Γ k R ts ss hR hEs _ ih =>
    obtain ⟨d₁, hd₁, hs₁⟩ := ih
    let rc := E.relCode ⟨k, R⟩
    let tsC := encodeNatList (List.ofFn fun i => encTerm E (n := 0) ((ts i).relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))
    let ssC := encodeNatList (List.ofFn fun i => encTerm E (n := 0) ((ss i).relabel (Sum.inl : ℕ → ℕ ⊕ Fin 0)))
    refine ⟨mkNode 10 (encSeq E Γ) (Nat.pair (Nat.pair rc (Nat.pair tsC ssC)) d₁),
      ?_, nodeSeq_mkNode _ _ _⟩
    rw [checkProof_eq_step, mkNode, tagPair, checkProofStep]
    have hv : isValidSeq E (encSeq E Γ) = true := (isValidSeq_spec E _).mpr ⟨Γ, rfl⟩
    have har : E.relArity rc = some k := (E.relArity_spec rc k).mpr ⟨R, rfl⟩
    have hts : (chkTerm E 0 tsC).2 = some k := ((chkTerm_spec E 0 tsC).2 k).mpr ⟨_, rfl⟩
    have hss : (chkTerm E 0 ssC).2 = some k := ((chkTerm_spec E 0 ssC).2 k).mpr ⟨_, rfl⟩
    have hmR : memNatList (trueCode (relCode0 rc tsC)) (encSeq E Γ) = true :=
      memNatList_true_of_mem E hR
    have hpair : allPairEqInSeq (encSeq E Γ) (Nat.pair tsC ssC) = true :=
      (allPairEqInSeq_spec E Γ ts ss).mpr hEs
    have hseq : consSeq (trueCode (relCode0 rc ssC)) (encSeq E Γ) =
        encSeq E ((true, R.formula ss) :: Γ) := rfl
    simp [Nat.unpair_pair, hv, har, hts, hss, hmR, hpair, hd₁, hs₁, hseq]

end ProofChecker

/-! ### Part 4: Unconditional Effective Gödel Completeness (`GodelCompleteness E.canonEnc`) -/

section MainGodelCompleteness

variable {L : FirstOrder.Language.{0, 0}}

/-- Existential projection of a primitive-recursive binary predicate is r.e. (`REPred`). -/
theorem rePred_of_exists_primrec {P : ℕ → ℕ → Bool} (hP : Primrec₂ P) :
    REPred (fun n : ℕ => ∃ w : ℕ, P n w = true) := by
  let f : ℕ → ℕ →. Bool := fun n w => Part.some (P n w)
  have hf : Partrec₂ f := hP.to_comp.partrec
  have hpart : Partrec (fun n : ℕ => Nat.rfind (f n)) := Partrec.rfind hf
  refine hpart.dom_re.of_eq fun n => ?_
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨w, hw, _⟩
    exact ⟨w, (Part.mem_some_iff.mp hw).symm⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, Part.mem_some_iff.mpr hw.symm, fun _ => trivial⟩

/-- Characterization of any `REPred` on `ℕ` via bounded evaluation `Nat.Partrec.Code.evaln`. -/
theorem rePred_iff_exists_evaln {P : ℕ → Prop} (hP : REPred P) :
    ∃ cf : Nat.Partrec.Code, ∀ n : ℕ, P n ↔ ∃ k : ℕ, cf.evaln k n = some 0 := by
  have hP0 : Partrec (fun n : ℕ => (Part.assert (P n) fun _ => Part.some ()).map fun _ => (0 : ℕ)) :=
    hP.map (Computable.const 0).to₂
  obtain ⟨cf, hcf⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hP0)
  refine ⟨cf, fun n => ?_⟩
  constructor
  · intro hn
    have hmem : (0 : ℕ) ∈ cf.eval n := by
      rw [hcf]
      simp [hn]
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    have hmem : (0 : ℕ) ∈ cf.eval n := Nat.Partrec.Code.evaln_sound hk
    rw [hcf] at hmem
    simpa using hmem

/-- Primitive-recursive verifier checking that every `(code, steps)` pair in an `encodeNatList`
is accepted by `cf.evaln steps code = some 0`. -/
def allAxiomsInT (cf : Nat.Partrec.Code) : ℕ → Bool
  | 0 => true
  | m + 1 =>
      decide (cf.evaln m.unpair.1.unpair.2 m.unpair.1.unpair.1 = some 0) &&
      allAxiomsInT cf m.unpair.2
termination_by l => l
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le m)

theorem primrec_allAxiomsInT (cf : Nat.Partrec.Code) : Primrec (allAxiomsInT cf) := by
  let step : Unit → List Bool → Option Bool := fun _ hist =>
    let c := hist.length
    if c = 0 then some true
    else
      let m := c - 1
      some (decide (cf.evaln m.unpair.1.unpair.2 m.unpair.1.unpair.1 = some 0) &&
        hist[m.unpair.2]?.getD false)
  have hstep : Primrec₂ step := by
    dsimp only [step]
    have hc : Primrec (fun p : Unit × List Bool => p.2.length) := Primrec.list_length.comp Primrec.snd
    have hm : Primrec (fun p : Unit × List Bool => p.2.length - 1) := Primrec.pred.comp hc
    have ha : Primrec (fun p : Unit × List Bool => (p.2.length - 1).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hm)
    have hb : Primrec (fun p : Unit × List Bool => (p.2.length - 1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hm)
    have ha1 := Primrec.fst.comp (Primrec.unpair.comp ha)
    have ha2 := Primrec.snd.comp (Primrec.unpair.comp ha)
    have heval : Primrec (fun p : Unit × List Bool => cf.evaln ((p.2.length - 1).unpair.1).unpair.2
        ((p.2.length - 1).unpair.1).unpair.1) :=
      Nat.Partrec.Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair ha2 (Primrec.const cf)) ha1)
    have hrec := Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hb) (Primrec.const false)
    exact Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const (some true))
      (Primrec.option_some.comp (Primrec.and.comp (primrec_decide_eq heval (Primrec.const (some 0))) hrec))
  have h2 : Primrec₂ (fun (_ : Unit) (l : ℕ) => allAxiomsInT cf l) := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) (l : ℕ) => allAxiomsInT cf l) hstep fun _ l => ?_
    cases l with
    | zero => simp [step, allAxiomsInT]
    | succ m =>
      have hb : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      simp only [step, List.length_map, List.length_range, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, Nat.add_sub_cancel, List.getElem?_map, List.getElem?_range, hb,
        Option.map_some, Option.getD_some]
      rw [allAxiomsInT]
  exact h2.comp (Primrec.const ()) Primrec.id

/-- Primitive-recursive extractor turning an `encodeNatList` of `(axiomCode, steps)` pairs into
the encoded positive sequent `[(true, ψ₁), ..., (true, ψ_m)]`. -/
def trueSeqFromPairs : ℕ → ℕ
  | 0 => 0
  | m + 1 => consSeq (trueCode m.unpair.1.unpair.1) (trueSeqFromPairs m.unpair.2)
termination_by l => l
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le m)

theorem primrec_trueSeqFromPairs : Primrec trueSeqFromPairs := by
  let step : Unit → List ℕ → Option ℕ := fun _ hist =>
    let c := hist.length
    if c = 0 then some 0
    else
      let m := c - 1
      some (consSeq (trueCode m.unpair.1.unpair.1) (hist[m.unpair.2]?.getD 0))
  have hstep : Primrec₂ step := by
    dsimp only [step]
    have hc : Primrec (fun p : Unit × List ℕ => p.2.length) := Primrec.list_length.comp Primrec.snd
    have hm : Primrec (fun p : Unit × List ℕ => p.2.length - 1) := Primrec.pred.comp hc
    have ha1 := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hm)))
    have hb := Primrec.snd.comp (Primrec.unpair.comp hm)
    have hrec := Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hb) (Primrec.const 0)
    exact Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const (some 0))
      (Primrec.option_some.comp (primrec_consSeq.comp (primrec_trueCode.comp ha1) hrec))
  have h2 : Primrec₂ (fun (_ : Unit) (l : ℕ) => trueSeqFromPairs l) := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) (l : ℕ) => trueSeqFromPairs l) hstep fun _ l => ?_
    cases l with
    | zero => simp [step, trueSeqFromPairs]
    | succ m =>
      have hb : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      simp only [step, List.length_map, List.length_range, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, Nat.add_sub_cancel, List.getElem?_map, List.getElem?_range, hb,
        Option.map_some, Option.getD_some]
      rw [trueSeqFromPairs]
  exact h2.comp (Primrec.const ()) Primrec.id

/-- Primitive-recursive joint witness checker for `T ⊨ᵇ φ`: given sentence code `c` and
witness `w = Nat.pair d lCode`, verifies that `c` is a sentence, all axioms in `lCode` belong
to `T` (via `cf.evaln`), and `d` is a valid tableau refutation of `¬φ` from those axioms. -/
def okWitness (E : EffectiveLanguage L) (cf : Nat.Partrec.Code) (c w : ℕ) : Bool :=
  let d := w.unpair.1
  let lCode := w.unpair.2
  decide (E.checkBF c = some 0) &&
  allAxiomsInT cf lCode &&
  checkProof E d &&
  decide (nodeSeq d = consSeq (falseCode c) (trueSeqFromPairs lCode))

theorem primrec_okWitness (E : EffectiveLanguage L) (cf : Nat.Partrec.Code) :
    Primrec₂ (okWitness E cf) := by
  change Primrec (fun p : ℕ × ℕ => okWitness E cf p.1 p.2)
  dsimp only [okWitness]
  have hd : Primrec (fun p : ℕ × ℕ => p.2.unpair.1) := Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hl : Primrec (fun p : ℕ × ℕ => p.2.unpair.2) := Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  exact Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp
        (primrec_decide_eq (E.primrec_checkBF.comp Primrec.fst) (Primrec.const (some 0)))
        ((primrec_allAxiomsInT cf).comp hl))
      ((primrec_checkProof E).comp hd))
    (primrec_decide_eq (primrec_nodeSeq.comp hd)
      (primrec_consSeq.comp (primrec_falseCode.comp Primrec.fst) (primrec_trueSeqFromPairs.comp hl)))

/-- **Unconditional Effective Gödel Completeness Theorem (Gödel 1929)**:
For EVERY effective first-order language `E : EffectiveLanguage L`, `GodelCompleteness E.canonEnc`
holds unconditionally — the semantic deductive closure `{φ | T ⊨ᵇ φ}` of any r.e. theory `T` is r.e. -/
theorem godelCompleteness_canonEnc (E : EffectiveLanguage L) :
    GodelCompleteness E.canonEnc where
  re_deductiveClosure_of_re := by
    intro T hT
    obtain ⟨cf, hcf⟩ := rePred_iff_exists_evaln hT
    refine (rePred_of_exists_primrec (primrec_okWitness E cf)).of_eq fun c => ?_
    constructor
    · rintro ⟨w, hw⟩
      simp only [okWitness, Bool.and_eq_true, decide_eq_true_eq] at hw
      rcases hw with ⟨⟨⟨hbf, hax⟩, hproof⟩, hseq⟩
      obtain ⟨φ, hφ⟩ := (E.checkBF_spec c 0).mp hbf
      -- Decode `lCode` into a finite list of sentences `ψs` all in `T`.
      have hdecode : ∀ l : ℕ, allAxiomsInT cf l = true →
          ∃ ψs : List L.Sentence,
            (∀ ψ ∈ ψs, ψ ∈ T) ∧
            trueSeqFromPairs l = encSeq E (ψs.map fun ψ => (true, liftBF ψ)) := by
        intro l
        induction l using Nat.strongRecOn with
        | ind l ih =>
          intro hl
          cases l with
          | zero => exact ⟨[], (fun _ h => by cases h), by simp [trueSeqFromPairs, encSeq, encodeNatList]⟩
          | succ m =>
            have hb : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
            rw [allAxiomsInT] at hl
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
            obtain ⟨ψ₀, hψ₀_code, hψ₀_mem⟩ := (hcf m.unpair.1.unpair.1).mpr ⟨_, hl.1⟩
            obtain ⟨ψs, hψs_mem, hψs_seq⟩ := ih _ hb hl.2
            refine ⟨ψ₀ :: ψs, ?_, ?_⟩
            · intro ψ hψ
              rcases List.mem_cons.mp hψ with rfl | hψ'
              · exact hψ₀_mem
              · exact hψs_mem ψ hψ'
            · rw [trueSeqFromPairs, hψs_seq]
              have hcode : m.unpair.1.unpair.1 = encBF E (liftBF ψ₀) := by
                rw [encBF_liftBF]; exact hψ₀_code.symm
              rw [hcode]
              rfl
      obtain ⟨ψs, hψs_T, hψs_seq⟩ := hdecode w.unpair.2 hax
      obtain ⟨Γ, hΓ_seq, href⟩ := checkProof_sound E w.unpair.1 hproof
      have hφ_code : c = encBF E (liftBF φ) := by rw [encBF_liftBF]; exact hφ.symm
      have hΓ_eq : Γ = (false, liftBF φ) :: ψs.map (fun ψ => (true, liftBF ψ)) :=
        encSeq_injective E (by rw [hΓ_seq, hseq, hψs_seq, hφ_code]; rfl)
      rw [hΓ_eq] at href
      have hmod_list : ({ψ : L.Sentence | ψ ∈ ψs} : L.Theory) ⊨ᵇ φ :=
        (refutable_iff_list_models E ψs φ).mp href
      have hmod_T : T ⊨ᵇ φ := by
        rw [Theory.models_sentence_iff]
        intro M
        have : Nonempty M := M.nonempty'
        have hM_list : M ⊨ ({ψ : L.Sentence | ψ ∈ ψs} : L.Theory) := by
          rw [Theory.model_iff]
          intro ψ hψ
          exact Theory.realize_sentence_of_mem T (hψs_T ψ hψ)
        exact hmod_list.realize_sentence M
      exact ⟨φ, hφ, hmod_T⟩
    · rintro ⟨φ, rfl, hmod⟩
      obtain ⟨T₀, hT₀_sub, hT₀_mod⟩ := Theory.models_iff_finset_models.mp hmod
      let ψs : List L.Sentence := T₀.toList
      have hset_eq : ({ψ : L.Sentence | ψ ∈ ψs} : L.Theory) = (T₀ : L.Theory) := by
        ext ψ; simp [ψs]
      have hmod_list : ({ψ : L.Sentence | ψ ∈ ψs} : L.Theory) ⊨ᵇ φ := hset_eq.symm ▸ hT₀_mod
      have href : Refutable ((false, liftBF φ) :: ψs.map fun ψ => (true, liftBF ψ)) :=
        (refutable_iff_list_models E ψs φ).mpr hmod_list
      obtain ⟨d, hd, hseq⟩ := checkProof_complete E href
      -- Encode the finite axiom list `ψs` with step witnesses from `cf.evaln`.
      have hex_lCode : ∀ l : List L.Sentence, (∀ ψ ∈ l, ψ ∈ T) →
          ∃ lCode : ℕ, allAxiomsInT cf lCode = true ∧
            trueSeqFromPairs lCode = encSeq E (l.map fun ψ => (true, liftBF ψ)) := by
        intro l
        induction l with
        | nil => intro _; exact ⟨0, by simp [allAxiomsInT], by simp [trueSeqFromPairs, encSeq, encodeNatList]⟩
        | cons ψ₀ rest ih =>
          intro hmem
          obtain ⟨k₀, hk₀⟩ := (hcf (E.canonEnc ψ₀)).mp ⟨ψ₀, rfl, hmem ψ₀ List.mem_cons_self⟩
          obtain ⟨restCode, hrest_ax, hrest_seq⟩ := ih fun ψ hψ => hmem ψ (List.mem_cons_of_mem _ hψ)
          refine ⟨tagPair (Nat.pair (E.canonEnc ψ₀) k₀) restCode, ?_, ?_⟩
          · rw [tagPair, allAxiomsInT]
            simp [Nat.unpair_pair, hk₀, hrest_ax]
          · rw [tagPair, trueSeqFromPairs]
            simp only [Nat.unpair_pair, hrest_seq]
            have hcode : E.canonEnc ψ₀ = encBF E (liftBF ψ₀) := (encBF_liftBF E ψ₀).symm
            rw [hcode]
            rfl
      obtain ⟨lCode, hl_ax, hl_seq⟩ := hex_lCode ψs fun ψ hψ => hT₀_sub (by simpa [ψs] using hψ)
      refine ⟨Nat.pair d lCode, ?_⟩
      simp only [okWitness, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq]
      have hbf : E.checkBF (E.canonEnc φ) = some 0 := (E.checkBF_spec _ 0).mpr ⟨φ, rfl⟩
      have hnode_eq : nodeSeq d = consSeq (falseCode (E.canonEnc φ)) (trueSeqFromPairs lCode) := by
        rw [hseq, hl_seq]
        have hcode : E.canonEnc φ = encBF E (liftBF φ) := (encBF_liftBF E φ).symm
        rw [hcode]
        rfl
      exact ⟨⟨⟨hbf, hl_ax⟩, hd⟩, hnode_eq⟩

/-- Concrete unconditional Gödel Completeness for `L1v` (`canonEncL1v`). -/
theorem godelCompleteness_L1v : GodelCompleteness canonEncL1v :=
  godelCompleteness_canonEnc effL1v

/-- Concrete unconditional Gödel Completeness for `Lval` (`canonEncLval`). -/
theorem godelCompleteness_Lval : GodelCompleteness canonEncLval :=
  godelCompleteness_canonEnc effLval

/-- Concrete unconditional Gödel Completeness for `LvalPure` (`canonEncLvalPure`). -/
theorem godelCompleteness_LvalPure : GodelCompleteness canonEncLvalPure :=
  godelCompleteness_canonEnc effLvalPure

/-- Concrete unconditional Gödel Completeness for `Lring` (`canonEncLring`). -/
theorem godelCompleteness_Lring : GodelCompleteness canonEncLring :=
  godelCompleteness_canonEnc effLring

end MainGodelCompleteness

end MVLean.Research.PerfectHullMonograph.ExternalLit.GodelCompleteness
