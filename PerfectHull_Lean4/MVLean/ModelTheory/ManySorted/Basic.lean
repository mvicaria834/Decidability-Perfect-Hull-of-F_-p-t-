/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Definability

/-!
# Many-Sorted First-Order Logic

This file establishes the foundational framework for many-sorted first-order logic used throughout
`MVLean`, supporting:
* Many-sorted languages (`MSLanguage`) and structures (`MSStructure`).
* Well-typed de Bruijn bound variables (`BVar`) and heterogeneous tuples (`Tuple`).
* Many-sorted terms (`MSTerm`), bounded formulas (`MSBoundedFormula`), formulas (`MSFormula`),
  and sentences (`MSSentence`), with their semantics (`Realize`).
* Many-sorted isomorphisms (`MSEquiv`) and automorphisms (`MSAut`), with invariance of semantics.
* Definable sets (`MSDefinable`), definable relations (`MSDefinableRel`), and definable functions
  (`MSDefinableFun`) over sorted parameter sets, including Boolean closure, quantifier projection,
  and invariance under parameter-fixing automorphisms.
* A canonical embedding of Mathlib's single-sorted `FirstOrder.Language` into `MSLanguage PUnit`.
-/

namespace MVLean.ModelTheory

universe uS uF uR uM uN uV uW

section Tuples

variable {S : Type uS}

/-- Well-typed de Bruijn index into a list of sorts `Γ`. -/
inductive BVar : List S → S → Type uS
  | head {s : S} {bs : List S} : BVar (s :: bs) s
  | tail {s t : S} {bs : List S} : BVar bs s → BVar (t :: bs) s

namespace BVar

/-- Cast a `BVar` from the left part of an appended list of sorts. -/
def inl : ∀ {Γ Δ : List S} {s : S}, BVar Γ s → BVar (Γ ++ Δ) s
  | _ :: _, _, _, .head => .head
  | _ :: _, _, _, .tail i => .tail (inl i)

/-- Cast a `BVar` from the right part of an appended list of sorts. -/
def inr : ∀ {Γ Δ : List S} {s : S}, BVar Δ s → BVar (Γ ++ Δ) s
  | [], _, _, i => i
  | _ :: _, _, _, i => .tail (inr i)

/-- Split a `BVar (Γ ++ Δ) s` into either `BVar Γ s` or `BVar Δ s`. -/
def split : ∀ {Γ Δ : List S} {s : S}, BVar (Γ ++ Δ) s → BVar Γ s ⊕ BVar Δ s
  | [], _, _, i => Sum.inr i
  | _ :: _, _, _, .head => Sum.inl .head
  | _ :: _, _, _, .tail i =>
    match split i with
    | Sum.inl j => Sum.inl (.tail j)
    | Sum.inr j => Sum.inr j

@[simp]
theorem split_inl : ∀ {Γ Δ : List S} {s : S} (i : BVar Γ s),
    split (Γ := Γ) (Δ := Δ) (inl i) = Sum.inl i
  | _ :: _, _, _, .head => rfl
  | _ :: _, _, _, .tail i => by simp [inl, split, split_inl i]

@[simp]
theorem split_inr : ∀ {Γ Δ : List S} {s : S} (i : BVar Δ s),
    split (Γ := Γ) (Δ := Δ) (inr i) = Sum.inr i
  | [], _, _, _ => rfl
  | _ :: _, _, _, i => by simp [inr, split, split_inr i]

theorem elim_split : ∀ {Γ Δ : List S} {s : S} (i : BVar (Γ ++ Δ) s),
    Sum.elim inl inr (split (Γ := Γ) (Δ := Δ) i) = i
  | [], _, _, _ => rfl
  | _ :: _, _, _, .head => rfl
  | t :: bs, Δ, _, .tail i => by
    have ih := elim_split (Γ := bs) (Δ := Δ) i
    simp only [split]
    cases h : split (Γ := bs) (Δ := Δ) i with
    | inl j =>
      rw [h] at ih
      simpa [inl] using congrArg (BVar.tail (t := t)) ih
    | inr j =>
      rw [h] at ih
      simpa [inr] using congrArg (BVar.tail (t := t)) ih

/-- Equivalence between `BVar (Γ ++ Δ) s` and `BVar Γ s ⊕ BVar Δ s`. -/
def appendEquiv (Γ Δ : List S) (s : S) : BVar (Γ ++ Δ) s ≃ BVar Γ s ⊕ BVar Δ s where
  toFun := split
  invFun := Sum.elim inl inr
  left_inv := elim_split
  right_inv := by rintro (i | j) <;> simp

end BVar

/-- A heterogeneous tuple of elements of `M` indexed by a list of sorts `Γ`. -/
def Tuple (M : S → Type uM) (Γ : List S) : Type (max uS uM) :=
  ∀ ⦃s : S⦄, BVar Γ s → M s

namespace Tuple

variable {M : S → Type uM} {N : S → Type uN}

/-- The empty tuple. -/
def nil : Tuple M [] := fun _ i => nomatch i

/-- Prepend an element of sort `s` to a tuple. -/
def cons {s : S} {Γ : List S} (a : M s) (xs : Tuple M Γ) : Tuple M (s :: Γ)
  | _, .head => a
  | _, .tail i => xs i

/-- Head of a nonempty tuple. -/
def head {s : S} {Γ : List S} (xs : Tuple M (s :: Γ)) : M s := xs .head

/-- Tail of a nonempty tuple. -/
def tail {s : S} {Γ : List S} (xs : Tuple M (s :: Γ)) : Tuple M Γ :=
  fun _ i => xs (.tail i)

@[simp] theorem cons_head {s : S} {Γ : List S} (a : M s) (xs : Tuple M Γ) :
    (cons a xs) .head = a := rfl

@[simp] theorem cons_tail {s t : S} {Γ : List S} (a : M s) (xs : Tuple M Γ) (i : BVar Γ t) :
    (cons a xs) (.tail i) = xs i := rfl

@[simp] theorem head_cons {s : S} {Γ : List S} (a : M s) (xs : Tuple M Γ) :
    head (cons a xs) = a := rfl

@[simp] theorem tail_cons {s : S} {Γ : List S} (a : M s) (xs : Tuple M Γ) :
    tail (cons a xs) = xs := rfl

@[simp] theorem cons_head_tail {s : S} {Γ : List S} (xs : Tuple M (s :: Γ)) :
    cons xs.head xs.tail = xs := by
  funext t i
  cases i <;> rfl

/-- Map a sorted family of functions across a tuple. -/
def map (f : ∀ s, M s → N s) {Γ : List S} (xs : Tuple M Γ) : Tuple N Γ :=
  fun {s} i => f s (xs i)

@[simp] theorem map_apply (f : ∀ s, M s → N s) {Γ : List S} (xs : Tuple M Γ)
    {s : S} (i : BVar Γ s) :
    xs.map f i = f s (xs i) := rfl

@[simp] theorem map_nil (f : ∀ s, M s → N s) : (nil (M := M)).map f = nil := by
  funext s i; nomatch i

@[simp] theorem map_cons (f : ∀ s, M s → N s) {s : S} {Γ : List S} (a : M s) (xs : Tuple M Γ) :
    (cons a xs).map f = cons (f s a) (xs.map f) := by
  funext t i; cases i <;> rfl

@[simp] theorem map_id {Γ : List S} (xs : Tuple M Γ) :
    xs.map (fun _ x => x) = xs := rfl

@[simp] theorem map_map {P : S → Type*} (f : ∀ s, M s → N s) (g : ∀ s, N s → P s)
    {Γ : List S} (xs : Tuple M Γ) :
    (xs.map f).map g = xs.map (fun s x => g s (f s x)) := rfl

/-- Append two tuples. -/
def append {Γ Δ : List S} (xs : Tuple M Γ) (ys : Tuple M Δ) : Tuple M (Γ ++ Δ) :=
  fun _ i => Sum.elim (fun j => xs j) (fun j => ys j) (BVar.split i)

/-- Left projection of an appended tuple. -/
def fst {Γ Δ : List S} (zs : Tuple M (Γ ++ Δ)) : Tuple M Γ :=
  fun _ i => zs (BVar.inl i)

/-- Right projection of an appended tuple. -/
def snd {Γ Δ : List S} (zs : Tuple M (Γ ++ Δ)) : Tuple M Δ :=
  fun _ i => zs (BVar.inr i)

@[simp] theorem fst_append {Γ Δ : List S} (xs : Tuple M Γ) (ys : Tuple M Δ) :
    fst (append xs ys) = xs := by
  funext s i; simp [fst, append]

@[simp] theorem snd_append {Γ Δ : List S} (xs : Tuple M Γ) (ys : Tuple M Δ) :
    snd (append xs ys) = ys := by
  funext s i; simp [snd, append]

@[simp] theorem append_fst_snd {Γ Δ : List S} (zs : Tuple M (Γ ++ Δ)) :
    append zs.fst zs.snd = zs := by
  funext s i
  simp only [append, fst, snd]
  have h := BVar.elim_split (Γ := Γ) (Δ := Δ) i
  cases hs : BVar.split (Γ := Γ) (Δ := Δ) i with
  | inl j =>
    rw [hs] at h
    exact congrArg (fun k => zs k) h
  | inr j =>
    rw [hs] at h
    exact congrArg (fun k => zs k) h

@[simp] theorem map_append (f : ∀ s, M s → N s) {Γ Δ : List S}
    (xs : Tuple M Γ) (ys : Tuple M Δ) :
    (append xs ys).map f = append (xs.map f) (ys.map f) := by
  funext s i
  simp only [map, append]
  cases BVar.split (Γ := Γ) (Δ := Δ) i <;> rfl

/-- Equivalence between `Tuple M (Γ ++ Δ)` and `Tuple M Γ × Tuple M Δ`. -/
def equivAppend (Γ Δ : List S) : Tuple M (Γ ++ Δ) ≃ Tuple M Γ × Tuple M Δ where
  toFun zs := (zs.fst, zs.snd)
  invFun p := append p.1 p.2
  left_inv zs := append_fst_snd zs
  right_inv p := by ext <;> simp

/-- Equivalence between a singleton tuple `Tuple M [s]` and `M s`. -/
def equivSingle (s : S) : Tuple M [s] ≃ M s where
  toFun xs := xs.head
  invFun a := cons a nil
  left_inv xs := by
    funext t i
    cases i with
    | head => rfl
    | tail j => nomatch j
  right_inv _ := rfl

/-- Reindex a tuple along a `BVar` map `ρ : BVar Γ → BVar Δ`. -/
def relabel {Γ Δ : List S} (ρ : ∀ {s : S}, BVar Γ s → BVar Δ s) (y : Tuple M Δ) : Tuple M Γ :=
  fun _ i => y (ρ i)

@[simp]
theorem relabel_apply {Γ Δ : List S} (ρ : ∀ {s : S}, BVar Γ s → BVar Δ s) (y : Tuple M Δ)
    {s : S} (i : BVar Γ s) :
    relabel ρ y i = y (ρ i) := rfl

end Tuple

end Tuples

section Syntax

variable {S : Type uS}

/-- A many-sorted first-order language over a type of sorts `S`. -/
structure MSLanguage (S : Type uS) where
  /-- Function symbols taking arguments of sorts `args` to a result of sort `res`. -/
  Functions : List S → S → Type uF
  /-- Relation symbols on tuples of sorts `args`. -/
  Relations : List S → Type uR

/-- A many-sorted `L`-structure on a sort-indexed family of carrier types `M : S → Type uM`. -/
class MSStructure (L : MSLanguage.{uS, uF, uR} S) (M : S → Type uM) where
  /-- Interpretation of function symbols. -/
  funMap : ∀ {args : List S} {res : S}, L.Functions args res → Tuple M args → M res
  /-- Interpretation of relation symbols. -/
  relMap : ∀ {args : List S}, L.Relations args → Tuple M args → Prop

/-- A many-sorted `L`-term of sort `s` with variables in `V`. -/
inductive MSTerm (L : MSLanguage.{uS, uF, uR} S) (V : S → Type uV) :
    S → Type (max uS uF uV)
  | var {s : S} : V s → MSTerm L V s
  | func {args : List S} {res : S} (f : L.Functions args res)
      (ts : ∀ ⦃s : S⦄, BVar args s → MSTerm L V s) : MSTerm L V res

namespace MSTerm

variable {L : MSLanguage.{uS, uF, uR} S} {V : S → Type uV} {W : S → Type uW}
variable {M : S → Type uM} [MSStructure L M]

/-- Relabel variables in a many-sorted term. -/
def relabel (g : ∀ s, V s → W s) : ∀ {s : S}, MSTerm L V s → MSTerm L W s
  | _, .var x => .var (g _ x)
  | _, .func f ts => .func f (fun _ i => relabel g (ts i))

/-- Realize a many-sorted term in a structure `M` under a variable assignment `v`. -/
def realize (v : ∀ s, V s → M s) : ∀ {s : S}, MSTerm L V s → M s
  | _, .var x => v _ x
  | _, .func f ts => MSStructure.funMap f (fun _ i => realize v (ts i))

@[simp]
theorem realize_var (v : ∀ s, V s → M s) {s : S} (x : V s) :
    (MSTerm.var (L := L) x).realize v = v s x := rfl

@[simp]
theorem realize_func (v : ∀ s, V s → M s) {args : List S} {res : S}
    (f : L.Functions args res) (ts : ∀ ⦃s : S⦄, BVar args s → MSTerm L V s) :
    (MSTerm.func f ts).realize v = MSStructure.funMap f (fun _ i => (ts i).realize v) := rfl

theorem realize_relabel (g : ∀ s, V s → W s) (v : ∀ s, W s → M s) :
    ∀ {s : S} (t : MSTerm L V s),
      (t.relabel g).realize v = t.realize (fun s x => v s (g s x))
  | _, .var _ => rfl
  | _, .func f ts => by
    simp only [relabel, realize]
    congr 1
    funext s i
    exact realize_relabel g v (ts i)

end MSTerm

/-- A many-sorted bounded formula with free variables in `V` and bound variables in `bs`. -/
inductive MSBoundedFormula (L : MSLanguage.{uS, uF, uR} S) (V : S → Type uV) :
    List S → Type (max uS uF uR uV)
  | falsum {bs : List S} : MSBoundedFormula L V bs
  | equal {bs : List S} {s : S}
      (t₁ t₂ : MSTerm L (fun t => V t ⊕ BVar bs t) s) : MSBoundedFormula L V bs
  | rel {bs : List S} {args : List S} (R : L.Relations args)
      (ts : ∀ ⦃s : S⦄, BVar args s → MSTerm L (fun t => V t ⊕ BVar bs t) s) :
      MSBoundedFormula L V bs
  | imp {bs : List S} (φ ψ : MSBoundedFormula L V bs) : MSBoundedFormula L V bs
  | all {bs : List S} (s : S) (φ : MSBoundedFormula L V (s :: bs)) : MSBoundedFormula L V bs

/-- A many-sorted formula (with no bound variables). -/
abbrev MSFormula (L : MSLanguage.{uS, uF, uR} S) (V : S → Type uV) :=
  MSBoundedFormula L V []

/-- A many-sorted sentence (no free or bound variables). -/
abbrev MSSentence (L : MSLanguage.{uS, uF, uR} S) :=
  MSFormula L (fun _ => PEmpty.{1})

namespace MSBoundedFormula

variable {L : MSLanguage.{uS, uF, uR} S} {V : S → Type uV} {W : S → Type uW}
variable {M : S → Type uM} [MSStructure L M]

/-- Negation of a bounded formula. -/
def not {bs : List S} (φ : MSBoundedFormula L V bs) : MSBoundedFormula L V bs :=
  φ.imp .falsum

/-- Truth (`⊤`). -/
def verum {bs : List S} : MSBoundedFormula L V bs :=
  MSBoundedFormula.falsum.not

/-- Disjunction (`∨`). -/
def or {bs : List S} (φ ψ : MSBoundedFormula L V bs) : MSBoundedFormula L V bs :=
  φ.not.imp ψ

/-- Conjunction (`∧`). -/
def and {bs : List S} (φ ψ : MSBoundedFormula L V bs) : MSBoundedFormula L V bs :=
  (φ.imp ψ.not).not

/-- Bi-implication (`↔`). -/
def iff {bs : List S} (φ ψ : MSBoundedFormula L V bs) : MSBoundedFormula L V bs :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Existential quantification (`∃`) over sort `s`. -/
def ex {bs : List S} (s : S) (φ : MSBoundedFormula L V (s :: bs)) : MSBoundedFormula L V bs :=
  (MSBoundedFormula.all s φ.not).not

/-- Semantics of a many-sorted bounded formula in `M`. -/
def Realize : ∀ {bs : List S}, MSBoundedFormula L V bs →
    (∀ s, V s → M s) → Tuple M bs → Prop
  | _, .falsum, _, _ => False
  | _, .equal t₁ t₂, v, xs =>
      t₁.realize (fun s => Sum.elim (v s) (fun i => xs i)) =
      t₂.realize (fun s => Sum.elim (v s) (fun i => xs i))
  | _, .rel R ts, v, xs =>
      MSStructure.relMap R (fun _ i => (ts i).realize (fun s => Sum.elim (v s) (fun j => xs j)))
  | _, .imp φ ψ, v, xs => φ.Realize v xs → ψ.Realize v xs
  | _, .all s φ, v, xs => ∀ a : M s, φ.Realize v (xs.cons a)

@[simp] theorem realize_falsum {bs : List S} (v : ∀ s, V s → M s) (xs : Tuple M bs) :
    (MSBoundedFormula.falsum (L := L) (V := V)).Realize v xs ↔ False := Iff.rfl

@[simp] theorem realize_imp {bs : List S} (φ ψ : MSBoundedFormula L V bs)
    (v : ∀ s, V s → M s) (xs : Tuple M bs) :
    (φ.imp ψ).Realize v xs ↔ (φ.Realize v xs → ψ.Realize v xs) := Iff.rfl

@[simp] theorem realize_not {bs : List S} (φ : MSBoundedFormula L V bs)
    (v : ∀ s, V s → M s) (xs : Tuple M bs) :
    φ.not.Realize v xs ↔ ¬ φ.Realize v xs := Iff.rfl

@[simp] theorem realize_verum {bs : List S} (v : ∀ s, V s → M s) (xs : Tuple M bs) :
    (MSBoundedFormula.verum (L := L) (V := V)).Realize v xs ↔ True := by
  simp [verum]

@[simp] theorem realize_or {bs : List S} (φ ψ : MSBoundedFormula L V bs)
    (v : ∀ s, V s → M s) (xs : Tuple M bs) :
    (φ.or ψ).Realize v xs ↔ φ.Realize v xs ∨ ψ.Realize v xs := by
  simp only [or, realize_imp, realize_not]
  tauto

@[simp] theorem realize_and {bs : List S} (φ ψ : MSBoundedFormula L V bs)
    (v : ∀ s, V s → M s) (xs : Tuple M bs) :
    (φ.and ψ).Realize v xs ↔ φ.Realize v xs ∧ ψ.Realize v xs := by
  simp only [and, realize_not, realize_imp]
  tauto

@[simp] theorem realize_iff {bs : List S} (φ ψ : MSBoundedFormula L V bs)
    (v : ∀ s, V s → M s) (xs : Tuple M bs) :
    (φ.iff ψ).Realize v xs ↔ (φ.Realize v xs ↔ ψ.Realize v xs) := by
  simp only [MSBoundedFormula.iff, realize_and, realize_imp]
  tauto

@[simp] theorem realize_all {bs : List S} (s : S) (φ : MSBoundedFormula L V (s :: bs))
    (v : ∀ s, V s → M s) (xs : Tuple M bs) :
    (MSBoundedFormula.all s φ).Realize v xs ↔ ∀ a : M s, φ.Realize v (xs.cons a) := Iff.rfl

@[simp] theorem realize_ex {bs : List S} (s : S) (φ : MSBoundedFormula L V (s :: bs))
    (v : ∀ s, V s → M s) (xs : Tuple M bs) :
    (MSBoundedFormula.ex s φ).Realize v xs ↔ ∃ a : M s, φ.Realize v (xs.cons a) := by
  simp [ex]

/-- Relabel free variables of a bounded formula. -/
def relabel (g : ∀ s, V s → W s) :
    ∀ {bs : List S}, MSBoundedFormula L V bs → MSBoundedFormula L W bs
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
      .equal (t₁.relabel (fun s => Sum.map (g s) id))
             (t₂.relabel (fun s => Sum.map (g s) id))
  | _, .rel R ts =>
      .rel R (fun _ i => (ts i).relabel (fun s => Sum.map (g s) id))
  | _, .imp φ ψ => .imp (φ.relabel g) (ψ.relabel g)
  | _, .all s φ => .all s (φ.relabel g)

theorem realize_relabel (g : ∀ s, V s → W s) (v : ∀ s, W s → M s) :
    ∀ {bs : List S} (φ : MSBoundedFormula L V bs) (xs : Tuple M bs),
      (φ.relabel g).Realize v xs ↔ φ.Realize (fun s x => v s (g s x)) xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
    simp only [relabel, Realize, MSTerm.realize_relabel]
    have hsum : (fun s (x : V s ⊕ BVar _ s) =>
        Sum.elim (v s) (fun i => xs i) (Sum.map (g s) id x)) =
        (fun s => Sum.elim (fun y => v s (g s y)) (fun i => xs i)) := by
      funext s x; cases x <;> rfl
    rw [hsum]
  | _, .rel R ts, xs => by
    simp only [relabel, Realize, MSTerm.realize_relabel]
    have hsum : (fun s (x : V s ⊕ BVar _ s) =>
        Sum.elim (v s) (fun i => xs i) (Sum.map (g s) id x)) =
        (fun s => Sum.elim (fun y => v s (g s y)) (fun i => xs i)) := by
      funext s x; cases x <;> rfl
    simp_rw [hsum]
  | _, .imp φ ψ, xs => by
    simp only [relabel, Realize, realize_relabel g v φ xs, realize_relabel g v ψ xs]
  | _, .all s φ, xs => by
    simp only [relabel, Realize, realize_relabel g v φ]

/-- Map free-and-bound variables together into a new free-variable and bound-variable context. -/
def mapVars {bs bs' : List S}
    (g : ∀ s, V s ⊕ BVar bs s → W s ⊕ BVar bs' s) :
    MSBoundedFormula L V bs → MSBoundedFormula L W bs'
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (t₁.relabel g) (t₂.relabel g)
  | .rel R ts => .rel R (fun _ i => (ts i).relabel g)
  | .imp φ ψ => .imp (φ.mapVars g) (ψ.mapVars g)
  | .all s φ =>
      .all s (φ.mapVars (fun t => fun
        | Sum.inl x =>
            match g t (Sum.inl x) with
            | Sum.inl w => Sum.inl w
            | Sum.inr j => Sum.inr (.tail j)
        | Sum.inr .head => Sum.inr .head
        | Sum.inr (.tail i) =>
            match g t (Sum.inr i) with
            | Sum.inl w => Sum.inl w
            | Sum.inr j => Sum.inr (.tail j)))

theorem realize_mapVars {bs bs' : List S}
    (g : ∀ s, V s ⊕ BVar bs s → W s ⊕ BVar bs' s)
    (v : ∀ s, V s → M s) (xs : Tuple M bs)
    (w : ∀ s, W s → M s) (ys : Tuple M bs')
    (h : ∀ s x, Sum.elim (w s) (fun j => ys j) (g s x) = Sum.elim (v s) (fun i => xs i) x) :
    ∀ (φ : MSBoundedFormula L V bs), (φ.mapVars g).Realize w ys ↔ φ.Realize v xs
  | .falsum => Iff.rfl
  | .equal t₁ t₂ => by
    simp only [mapVars, Realize, MSTerm.realize_relabel]
    have hfun : (fun s x => Sum.elim (w s) (fun j => ys j) (g s x)) =
        (fun s => Sum.elim (v s) (fun i => xs i)) := by
      funext s x; exact h s x
    rw [hfun]
  | .rel R ts => by
    simp only [mapVars, Realize, MSTerm.realize_relabel]
    have hfun : (fun s x => Sum.elim (w s) (fun j => ys j) (g s x)) =
        (fun s => Sum.elim (v s) (fun i => xs i)) := by
      funext s x; exact h s x
    simp_rw [hfun]
  | .imp φ ψ => by
    simp only [mapVars, Realize, realize_mapVars g v xs w ys h φ, realize_mapVars g v xs w ys h ψ]
  | .all s φ => by
    simp only [mapVars, Realize]
    refine forall_congr' fun a => ?_
    refine realize_mapVars _ v (xs.cons a) w (ys.cons a) ?_ φ
    intro t x
    rcases x with x | i
    · have ht := h t (Sum.inl x)
      cases hg : g t (Sum.inl x) with
      | inl u => simpa [hg] using ht
      | inr j => simpa [hg] using ht
    · cases i with
      | head => rfl
      | tail i' =>
        have ht := h t (Sum.inr i')
        cases hg : g t (Sum.inr i') with
        | inl u => simpa [hg] using ht
        | inr j => simpa [hg] using ht

end MSBoundedFormula

namespace MSFormula

variable {L : MSLanguage.{uS, uF, uR} S} {V : S → Type uV} {M : S → Type uM} [MSStructure L M]

/-- Semantics of a formula (with no bound variables). -/
def Realize (φ : MSFormula L V) (v : ∀ s, V s → M s) : Prop :=
  MSBoundedFormula.Realize φ v Tuple.nil

@[simp]
theorem realize_relabel {W : S → Type uW} (g : ∀ s, V s → W s) (v : ∀ s, W s → M s)
    (φ : MSFormula L V) :
    MSFormula.Realize (φ.relabel g) v ↔ MSFormula.Realize φ (fun s x => v s (g s x)) :=
  MSBoundedFormula.realize_relabel g v φ Tuple.nil

/-- Bind the head variable of a `BVar (s :: Γ)` free-variable formula into a single bound variable
`[s]`. -/
def bindHead {A : S → Type*} {s : S} {Γ : List S}
    (φ : MSFormula L (fun t => A t ⊕ BVar (s :: Γ) t)) :
    MSBoundedFormula L (fun t => A t ⊕ BVar Γ t) [s] :=
  φ.mapVars (fun t (x : (A t ⊕ BVar (s :: Γ) t) ⊕ BVar [] t) =>
    match x with
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr .head) => Sum.inr .head
    | Sum.inl (Sum.inr (.tail i)) => Sum.inl (Sum.inr i)
    | Sum.inr i => nomatch i)

theorem realize_bindHead {A : S → Type*} {s : S} {Γ : List S}
    (φ : MSFormula L (fun t => A t ⊕ BVar (s :: Γ) t))
    (p : ∀ t, A t → M t) (a : M s) (xs : Tuple M Γ) :
    (φ.bindHead).Realize (fun t => Sum.elim (p t) (fun i => xs i)) (Tuple.cons a Tuple.nil) ↔
      φ.Realize (fun t => Sum.elim (p t) (fun i => (xs.cons a) i)) := by
  refine MSBoundedFormula.realize_mapVars (M := M) _ _ _ _ _ ?_ φ
  intro t x
  rcases x with (a' | i) | j
  · rfl
  · cases i <;> rfl
  · nomatch j

end MSFormula

end Syntax

section Morphisms

variable {S : Type uS} (L : MSLanguage.{uS, uF, uR} S)
variable (M : S → Type uM) (N : S → Type uN) [MSStructure L M] [MSStructure L N]

/-- A many-sorted `L`-isomorphism between structures `M` and `N`. -/
structure MSEquiv where
  /-- Sort-wise equivalences of carrier types. -/
  toEquiv : ∀ s, M s ≃ N s
  map_fun' : ∀ {args : List S} {res : S} (f : L.Functions args res) (xs : Tuple M args),
    toEquiv res (MSStructure.funMap f xs) =
      MSStructure.funMap f (xs.map (fun s => toEquiv s))
  map_rel' : ∀ {args : List S} (R : L.Relations args) (xs : Tuple M args),
    MSStructure.relMap R (xs.map (fun s => toEquiv s)) ↔ MSStructure.relMap R xs

/-- The type of many-sorted `L`-automorphisms of `M`. -/
abbrev MSAut := MSEquiv L M M

namespace MSEquiv

variable {L M N}

/-- Underlying sort-wise function of a many-sorted isomorphism. -/
def toFun (σ : MSEquiv L M N) (s : S) : M s → N s := σ.toEquiv s

/-- Identity isomorphism. -/
def refl : MSAut L M where
  toEquiv _ := Equiv.refl _
  map_fun' _ _ := rfl
  map_rel' _ _ := Iff.rfl

/-- Inverse isomorphism. -/
def symm (σ : MSEquiv L M N) : MSEquiv L N M where
  toEquiv s := (σ.toEquiv s).symm
  map_fun' f xs := by
    apply (σ.toEquiv _).injective
    rw [Equiv.apply_symm_apply, σ.map_fun']
    congr 1
    funext s i
    simp
  map_rel' R xs := by
    have h := σ.map_rel' R (xs.map (fun s => (σ.toEquiv s).symm))
    have h' : (xs.map (fun s => (σ.toEquiv s).symm)).map (fun s => σ.toEquiv s) = xs := by
      funext s i; simp
    rw [h'] at h
    exact h.symm

/-- Composition of many-sorted isomorphisms. -/
def trans {P : S → Type*} [MSStructure L P] (σ : MSEquiv L M N) (τ : MSEquiv L N P) :
    MSEquiv L M P where
  toEquiv s := (σ.toEquiv s).trans (τ.toEquiv s)
  map_fun' f xs := by
    rw [Equiv.trans_apply, σ.map_fun', τ.map_fun', Tuple.map_map]
    rfl
  map_rel' R xs := by
    have h1 := τ.map_rel' R (xs.map (fun s => σ.toEquiv s))
    have h2 := σ.map_rel' R xs
    simpa [Tuple.map_map, Function.comp_def] using h1.trans h2

/-- Isomorphisms commute with term realization. -/
theorem realize_term {V : S → Type uV} (σ : MSEquiv L M N) (v : ∀ s, V s → M s) :
    ∀ {s : S} (t : MSTerm L V s),
      t.realize (fun s x => σ.toEquiv s (v s x)) = σ.toEquiv s (t.realize v)
  | _, .var _ => rfl
  | _, .func f ts => by
    simp only [MSTerm.realize]
    rw [σ.map_fun' f (fun _ i => (ts i).realize v)]
    congr 1
    funext s i
    exact realize_term σ v (ts i)

/-- Isomorphisms preserve bounded formula realization. -/
theorem realize_boundedFormula {V : S → Type uV} (σ : MSEquiv L M N) (v : ∀ s, V s → M s) :
    ∀ {bs : List S} (φ : MSBoundedFormula L V bs) (xs : Tuple M bs),
      φ.Realize (fun s x => σ.toEquiv s (v s x)) (xs.map (fun s => σ.toEquiv s)) ↔
        φ.Realize v xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
    simp only [MSBoundedFormula.Realize]
    have hfun : (fun s => Sum.elim (fun x => σ.toEquiv s (v s x))
        (fun i => (xs.map (fun t => σ.toEquiv t)) i)) =
        (fun s x => σ.toEquiv s (Sum.elim (v s) (fun i => xs i) x)) := by
      funext s x; cases x <;> rfl
    rw [hfun, realize_term σ, realize_term σ]
    exact (σ.toEquiv _).injective.eq_iff
  | _, .rel R ts, xs => by
    simp only [MSBoundedFormula.Realize]
    have hfun : (fun s => Sum.elim (fun x => σ.toEquiv s (v s x))
        (fun i => (xs.map (fun t => σ.toEquiv t)) i)) =
        (fun s x => σ.toEquiv s (Sum.elim (v s) (fun i => xs i) x)) := by
      funext s x; cases x <;> rfl
    simp_rw [hfun, realize_term σ]
    exact σ.map_rel' R (fun _ i => (ts i).realize (fun s => Sum.elim (v s) (fun j => xs j)))
  | _, .imp φ ψ, xs => by
    simp only [MSBoundedFormula.Realize, realize_boundedFormula σ v φ xs,
      realize_boundedFormula σ v ψ xs]
  | _, .all s φ, xs => by
    simp only [MSBoundedFormula.Realize]
    constructor
    · intro h a
      have ha := h (σ.toEquiv s a)
      rw [← Tuple.map_cons (fun s => σ.toEquiv s)] at ha
      exact (realize_boundedFormula σ v φ (xs.cons a)).mp ha
    · intro h b
      have ha := (realize_boundedFormula σ v φ (xs.cons ((σ.toEquiv s).symm b))).mpr
        (h ((σ.toEquiv s).symm b))
      simpa [Tuple.map_cons (fun s => σ.toEquiv s)] using ha

/-- Isomorphisms preserve formula realization. -/
theorem realize_formula {V : S → Type uV} (σ : MSEquiv L M N) (v : ∀ s, V s → M s)
    (φ : MSFormula L V) :
    φ.Realize (fun s x => σ.toEquiv s (v s x)) ↔ φ.Realize v := by
  simpa [MSFormula.Realize] using realize_boundedFormula σ v φ Tuple.nil

end MSEquiv

end Morphisms

section Definability

variable {S : Type uS} (L : MSLanguage.{uS, uF, uR} S)
variable {M : S → Type uM} [MSStructure L M]

/-- A sorted parameter set inside a many-sorted structure `M`. -/
abbrev SortedSet (M : S → Type uM) := ∀ s, Set (M s)

namespace SortedSet

/-- The empty sorted parameter set. -/
def empty : SortedSet M := fun _ => ∅

/-- Inclusion of sorted parameter sets. -/
def Subset (A B : SortedSet M) : Prop := ∀ s, A s ⊆ B s

/-- Every automorphism fixes a sorted parameter set pointwise. -/
def FixedBy (A : SortedSet M) (σ : MSAut L M) : Prop :=
  ∀ s a, a ∈ A s → σ.toEquiv s a = a

end SortedSet

/-- A subset `X ⊆ Tuple M Γ` is `A`-definable in `(M, L)` if it is cut out by a many-sorted
`L`-formula with parameters from `A`. -/
def MSDefinable (A : SortedSet M) (Γ : List S) (X : Set (Tuple M Γ)) : Prop :=
  ∃ φ : MSFormula L (fun s => A s ⊕ BVar Γ s),
    ∀ x : Tuple M Γ, x ∈ X ↔ φ.Realize (fun s => Sum.elim Subtype.val (fun i => x i))

/-- A binary relation on `Tuple M Γ × Tuple M Δ` is `A`-definable if its uncurried subset of
`Tuple M (Γ ++ Δ)` is `A`-definable. -/
def MSDefinableRel (A : SortedSet M) (Γ Δ : List S) (R : Tuple M Γ → Tuple M Δ → Prop) : Prop :=
  MSDefinable L A (Γ ++ Δ) { z | R z.fst z.snd }

/-- A function `f : Tuple M Γ → Tuple M Δ` is `A`-definable if its graph is `A`-definable. -/
def MSDefinableFun (A : SortedSet M) (Γ Δ : List S) (f : Tuple M Γ → Tuple M Δ) : Prop :=
  MSDefinableRel L A Γ Δ (fun x y => f x = y)

namespace MSDefinable

variable {L} {A B : SortedSet M} {Γ Δ : List S}

theorem empty : MSDefinable L A Γ (∅ : Set (Tuple M Γ)) :=
  ⟨.falsum, fun _ => by simp [MSFormula.Realize]⟩

theorem univ : MSDefinable L A Γ (Set.univ : Set (Tuple M Γ)) :=
  ⟨.verum, fun _ => by simp [MSFormula.Realize]⟩

theorem compl {X : Set (Tuple M Γ)} (hX : MSDefinable L A Γ X) :
    MSDefinable L A Γ Xᶜ := by
  obtain ⟨φ, hφ⟩ := hX
  exact ⟨φ.not, fun x => by simp [MSFormula.Realize, hφ x]⟩

theorem inter {X Y : Set (Tuple M Γ)}
    (hX : MSDefinable L A Γ X) (hY : MSDefinable L A Γ Y) :
    MSDefinable L A Γ (X ∩ Y) := by
  obtain ⟨φ, hφ⟩ := hX
  obtain ⟨ψ, hψ⟩ := hY
  exact ⟨φ.and ψ, fun x => by simp [MSFormula.Realize, hφ x, hψ x]⟩

theorem union {X Y : Set (Tuple M Γ)}
    (hX : MSDefinable L A Γ X) (hY : MSDefinable L A Γ Y) :
    MSDefinable L A Γ (X ∪ Y) := by
  obtain ⟨φ, hφ⟩ := hX
  obtain ⟨ψ, hψ⟩ := hY
  exact ⟨φ.or ψ, fun x => by simp [MSFormula.Realize, hφ x, hψ x]⟩

theorem sdiff {X Y : Set (Tuple M Γ)}
    (hX : MSDefinable L A Γ X) (hY : MSDefinable L A Γ Y) :
    MSDefinable L A Γ (X \ Y) :=
  hX.inter hY.compl

theorem mono {X : Set (Tuple M Γ)} (hX : MSDefinable L A Γ X) (hAB : SortedSet.Subset A B) :
    MSDefinable L B Γ X := by
  obtain ⟨φ, hφ⟩ := hX
  refine ⟨φ.relabel (fun s => Sum.map (fun a => ⟨a.1, hAB s a.2⟩) id), fun x => ?_⟩
  rw [hφ x, MSFormula.realize_relabel]
  have hfun : (fun s y => Sum.elim Subtype.val (fun i => x i)
      (Sum.map (fun a : A s => (⟨a.1, hAB s a.2⟩ : B s)) id y)) =
      (fun s => Sum.elim Subtype.val (fun i => x i)) := by
    funext s y; cases y <;> rfl
  rw [hfun]

/-- Preimage of a definable set along a variable reindexing map `ρ : BVar Γ → BVar Δ`. -/
theorem preimage_relabel (ρ : ∀ {s : S}, BVar Γ s → BVar Δ s)
    {X : Set (Tuple M Γ)} (hX : MSDefinable L A Γ X) :
    MSDefinable L A Δ { y : Tuple M Δ | Tuple.relabel ρ y ∈ X } := by
  obtain ⟨φ, hφ⟩ := hX
  refine ⟨φ.relabel (fun s => Sum.map id (fun i => ρ i)), fun y => ?_⟩
  change Tuple.relabel ρ y ∈ X ↔ _
  rw [hφ (Tuple.relabel ρ y), MSFormula.realize_relabel]
  have hfun : (fun (s : S) (z : A s ⊕ BVar Γ s) =>
      Sum.elim Subtype.val (fun i => y i) (Sum.map id (fun i => ρ i) z)) =
      (fun (s : S) => Sum.elim Subtype.val (fun (i : BVar Γ s) => Tuple.relabel ρ y i)) := by
    funext s z; cases z <;> rfl
  rw [hfun]

/-- Existential projection of a definable set along the head sort. -/
theorem exists_head {s : S} {X : Set (Tuple M (s :: Γ))}
    (hX : MSDefinable L A (s :: Γ) X) :
    MSDefinable L A Γ { x : Tuple M Γ | ∃ a : M s, x.cons a ∈ X } := by
  obtain ⟨φ, hφ⟩ := hX
  refine ⟨MSBoundedFormula.ex s φ.bindHead, fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, MSFormula.Realize, MSBoundedFormula.realize_ex]
  refine exists_congr fun a => ?_
  rw [hφ (x.cons a), MSFormula.realize_bindHead]

/-- Universal projection of a definable set along the head sort. -/
theorem forall_head {s : S} {X : Set (Tuple M (s :: Γ))}
    (hX : MSDefinable L A (s :: Γ) X) :
    MSDefinable L A Γ { x : Tuple M Γ | ∀ a : M s, x.cons a ∈ X } := by
  obtain ⟨φ, hφ⟩ := hX
  refine ⟨MSBoundedFormula.all s φ.bindHead, fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, MSFormula.Realize, MSBoundedFormula.realize_all]
  refine forall_congr' fun a => ?_
  rw [hφ (x.cons a), MSFormula.realize_bindHead]

/-- Existential projection over an entire block of sorts `Δ`. -/
theorem exists_append_left : ∀ {Δ : List S} {X : Set (Tuple M (Δ ++ Γ))},
    MSDefinable L A (Δ ++ Γ) X →
    MSDefinable L A Γ { x : Tuple M Γ | ∃ y : Tuple M Δ, Tuple.append y x ∈ X }
  | [], X, hX => by
    refine ⟨(hX.choose), fun x => ?_⟩
    have hφ := hX.choose_spec
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy⟩
      have hnil : Tuple.append y x = x := by
        funext s i; rfl
      rw [hnil] at hy
      exact (hφ x).mp hy
    · intro hx
      refine ⟨Tuple.nil, ?_⟩
      have hnil : Tuple.append (Tuple.nil (M := M)) x = x := by
        funext s i; rfl
      rw [hnil]
      exact (hφ x).mpr hx
  | s :: Δ', X, hX => by
    have h1 := exists_head (s := s) (Γ := Δ' ++ Γ) hX
    have h2 := exists_append_left (Δ := Δ') h1
    convert h2 using 1
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y.tail, y.head, ?_⟩
      have heq : (Tuple.append y.tail x).cons y.head = Tuple.append y x := by
        funext t i
        cases i with
        | head => rfl
        | tail j =>
          simp only [Tuple.cons, Tuple.append, BVar.split]
          cases BVar.split (Γ := Δ') (Δ := Γ) j <;> rfl
      rwa [heq]
    · rintro ⟨y', a, hy⟩
      refine ⟨y'.cons a, ?_⟩
      have heq : Tuple.append (y'.cons a) x = (Tuple.append y' x).cons a := by
        funext t i
        cases i with
        | head => rfl
        | tail j =>
          simp only [Tuple.cons, Tuple.append, BVar.split]
          cases BVar.split (Γ := Δ') (Δ := Γ) j <;> rfl
      rwa [heq]

/-- Universal projection over an entire block of sorts `Δ`. -/
theorem forall_append_left {Δ : List S} {X : Set (Tuple M (Δ ++ Γ))}
    (hX : MSDefinable L A (Δ ++ Γ) X) :
    MSDefinable L A Γ { x : Tuple M Γ | ∀ y : Tuple M Δ, Tuple.append y x ∈ X } := by
  have h := (exists_append_left hX.compl).compl
  convert h using 1
  ext x
  simp

/-- Equality of two variables of the same sort is `A`-definable. -/
theorem eq_vars {s : S} (i j : BVar Γ s) :
    MSDefinable L A Γ { x : Tuple M Γ | x i = x j } := by
  refine ⟨.equal (.var (Sum.inl (Sum.inr i))) (.var (Sum.inl (Sum.inr j))), fun x => ?_⟩
  simp [MSFormula.Realize, MSBoundedFormula.Realize]

/-- Equality of tuples on `Γ ++ Γ` is `A`-definable. -/
theorem eq_tuple : ∀ (Γ : List S),
    MSDefinableRel L A Γ Γ (fun x y : Tuple M Γ => x = y)
  | [] => by
    have : { z : Tuple M ([] ++ []) | z.fst = z.snd } = Set.univ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      funext s i; nomatch i
    rw [MSDefinableRel, this]
    exact univ
  | s :: Γ' => by
    have hhead : MSDefinable L A ((s :: Γ') ++ (s :: Γ'))
        { z | z (BVar.inl .head) = z (BVar.inr .head) } :=
      eq_vars (BVar.inl .head) (BVar.inr .head)
    have htail : MSDefinable L A ((s :: Γ') ++ (s :: Γ'))
        { z | (fun {t : S} (i : BVar Γ' t) => z (BVar.inl (.tail i)) : Tuple M Γ') =
              (fun {t : S} (i : BVar Γ' t) => z (BVar.inr (.tail i)) : Tuple M Γ') } := by
      have ih := eq_tuple Γ'
      let ρ : ∀ {t : S}, BVar (Γ' ++ Γ') t → BVar ((s :: Γ') ++ (s :: Γ')) t :=
        fun {t} k => Sum.elim (fun i => BVar.inl (.tail i)) (fun j => BVar.inr (.tail j))
          (BVar.split (Γ := Γ') (Δ := Γ') k)
      have hp := ih.preimage_relabel ρ
      convert hp using 1
      ext z
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro h <;> funext t i
      · have hi := congrFun (congrFun h t) i
        simpa [Tuple.fst, Tuple.snd, Tuple.relabel, ρ] using hi
      · have hi := congrFun (congrFun h t) i
        simpa [Tuple.fst, Tuple.snd, Tuple.relabel, ρ] using hi
    unfold MSDefinableRel
    convert hhead.inter htail using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · exact congrFun (congrFun h s) .head
      · funext t i
        exact congrFun (congrFun h t) (.tail i)
    · rintro ⟨h1, h2⟩
      funext t i
      cases i with
      | head => exact h1
      | tail j => exact congrFun (congrFun h2 t) j

/-- Every automorphism fixing `A` pointwise preserves every `A`-definable set. -/
theorem aut_invariant {X : Set (Tuple M Γ)} (hX : MSDefinable L A Γ X)
    (σ : MSAut L M) (hσ : SortedSet.FixedBy L A σ) (x : Tuple M Γ) :
    x.map (fun s => σ.toEquiv s) ∈ X ↔ x ∈ X := by
  obtain ⟨φ, hφ⟩ := hX
  rw [hφ, hφ]
  have hfun : (fun (s : S) => Sum.elim (Subtype.val : A s → M s)
      (fun (i : BVar Γ s) => x.map (fun t => σ.toEquiv t) i)) =
      (fun (s : S) (y : A s ⊕ BVar Γ s) =>
        σ.toEquiv s (Sum.elim (Subtype.val : A s → M s) (fun i => x i) y)) := by
    funext s y
    rcases y with ⟨a, ha⟩ | i
    · simp [hσ s a ha]
    · rfl
  rw [hfun]
  exact σ.realize_formula _ φ

/-- Every automorphism preserves every `∅`-definable set. -/
theorem empty_aut_invariant {X : Set (Tuple M Γ)} (hX : MSDefinable L SortedSet.empty Γ X)
    (σ : MSAut L M) (x : Tuple M Γ) :
    x.map (fun s => σ.toEquiv s) ∈ X ↔ x ∈ X :=
  hX.aut_invariant σ (fun _ _ ha => False.elim ha) x

end MSDefinable

end Definability

section SingleSortedBridge

/-- Embed a Mathlib single-sorted `FirstOrder.Language` into a many-sorted language on `PUnit`. -/
def MSLanguage.ofSingleSorted (L : FirstOrder.Language.{uF, uR}) :
    MSLanguage.{0, uF, uR} PUnit where
  Functions args _ := L.Functions args.length
  Relations args := L.Relations args.length

/-- Convert a heterogeneous tuple over `PUnit` to a `Fin`-indexed tuple. -/
def Tuple.toFin {M : Type uM} : ∀ {args : List PUnit},
    Tuple (fun _ : PUnit => M) args → Fin args.length → M
  | [], _, i => Fin.elim0 i
  | _ :: _, xs, ⟨0, _⟩ => xs.head
  | _ :: _, xs, ⟨k + 1, hk⟩ => xs.tail.toFin ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Every single-sorted `L.Structure M` induces a many-sorted structure for `ofSingleSorted L`. -/
instance MSStructure.ofSingleSorted (L : FirstOrder.Language.{uF, uR})
    (M : Type uM) [L.Structure M] :
    MSStructure (MSLanguage.ofSingleSorted L) (fun _ : PUnit => M) where
  funMap f xs := FirstOrder.Language.Structure.funMap f xs.toFin
  relMap R xs := FirstOrder.Language.Structure.RelMap R xs.toFin

end SingleSortedBridge

end MVLean.ModelTheory
