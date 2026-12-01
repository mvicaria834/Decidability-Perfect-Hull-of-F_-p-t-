/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.ModelTheory.ManySorted.Basic

/-!
# Imaginaries and Elimination of Imaginaries

This file builds the general many-sorted theory of imaginaries and elimination of imaginaries
used throughout Mariana Vicaría's papers:
* *Elimination of imaginaries in ordered abelian groups with bounded regular rank* (JSL 2023)
* *Elimination of imaginaries in $\mathbb{C}((\Gamma))$* (JLMS 2023)
* *Imaginaries in equicharacteristic zero henselian fields* (Forum Math. Sigma 2026)

## Main Definitions

* `DefEquivRel L M Γ`: A `∅`-definable equivalence relation on `Tuple M Γ`.
* `DefEquivRel.Imaginary E`: The imaginary sort `Quotient E.setoid`.
* `DefEquivRel.mapAut E σ`: The canonical bijection on `E.Imaginary` induced by `σ : MSAut L M`.
* `DefEquivRel.Eliminates E`: Uniform (definable) elimination of the imaginary sort `E` via a
  `∅`-definable function `f : Tuple M Γ → Tuple M Δ` with `E.r x y ↔ f x = f y`.
* `DefEquivRel.WeakEliminates E`: Uniform weak elimination of `E` via a `∅`-definable finite
  coding relation `R(x, c)` of bounded size `≤ k + 1`.
* `CodesFiniteSets L M Δ n`: `M` codes nonempty finite subsets of `Tuple M Δ` of size `≤ n`.
* `AddQuotientSorts`: Adding a family of quotient sorts `{E_i}` to a many-sorted language and
  structure, yielding an expanded structure `M^E` with canonical projections `π_i`.

## Main Results

* `DefEquivRel.eliminates_of_weak_and_codesFiniteSets`: **Weak EI + Coding Finite Sets ⇒ Full EI**.
* `DefEquivRel.aut_fix_iff_code_fix`: Automorphism invariance of canonical codes:
  `E.mapAut σ ⟦x⟧ = ⟦x⟧ ↔ (f x).map σ = f x`.
* `AddQuotientSorts.eliminates_added`: Every added quotient sort is eliminated in the expansion.
* `AddQuotientSorts.liftAut`: Every automorphism of `M` lifts uniquely to an automorphism of the
  quotient-sort expansion.
-/

namespace MVLean.ModelTheory

universe uS uF uR uM

section DefEquivRel

variable {S : Type uS} (L : MSLanguage.{uS, uF, uR} S)
variable (M : S → Type uM) [MSStructure L M]

/-- A `∅`-definable equivalence relation on `Tuple M Γ`. -/
structure DefEquivRel (Γ : List S) where
  /-- The underlying equivalence relation (`Setoid`). -/
  setoid : Setoid (Tuple M Γ)
  /-- The relation is `∅`-definable in `(M, L)`. -/
  definable : MSDefinableRel L SortedSet.empty Γ Γ setoid.r

namespace DefEquivRel

variable {L M} {Γ : List S}

/-- The underlying binary relation of a definable equivalence relation. -/
abbrev rel (E : DefEquivRel L M Γ) : Tuple M Γ → Tuple M Γ → Prop := E.setoid.r

/-- The imaginary sort associated to a `∅`-definable equivalence relation `E`. -/
abbrev Imaginary (E : DefEquivRel L M Γ) : Type (max uS uM) := Quotient E.setoid

/-- The canonical projection `Tuple M Γ → E.Imaginary`. -/
def proj (E : DefEquivRel L M Γ) (x : Tuple M Γ) : E.Imaginary :=
  Quotient.mk E.setoid x

theorem proj_eq_iff (E : DefEquivRel L M Γ) (x y : Tuple M Γ) :
    E.proj x = E.proj y ↔ E.rel x y :=
  Quotient.eq (r := E.setoid)

/-- Every automorphism of `M` preserves a `∅`-definable equivalence relation. -/
theorem rel_map_aut (E : DefEquivRel L M Γ) (σ : MSAut L M) (x y : Tuple M Γ) :
    E.rel (x.map (fun s => σ.toEquiv s)) (y.map (fun s => σ.toEquiv s)) ↔ E.rel x y := by
  have h := E.definable.empty_aut_invariant σ (Tuple.append x y)
  simpa [Tuple.map_append] using h

/-- Canonical action of an `L`-automorphism `σ : MSAut L M` on the imaginary sort `E.Imaginary`. -/
def mapAut (E : DefEquivRel L M Γ) (σ : MSAut L M) : E.Imaginary ≃ E.Imaginary where
  toFun := Quotient.lift (fun x => E.proj (x.map (fun s => σ.toEquiv s))) fun x y hxy => by
    rw [proj_eq_iff]
    exact (E.rel_map_aut σ x y).mpr hxy
  invFun := Quotient.lift (fun x => E.proj (x.map (fun s => (σ.toEquiv s).symm))) fun x y hxy => by
    rw [proj_eq_iff]
    exact (E.rel_map_aut σ.symm x y).mpr hxy
  left_inv q := by
    refine Quotient.inductionOn q fun x => ?_
    change E.proj ((x.map (fun s => σ.toEquiv s)).map (fun s => (σ.toEquiv s).symm)) = E.proj x
    simp
  right_inv q := by
    refine Quotient.inductionOn q fun x => ?_
    change E.proj ((x.map (fun s => (σ.toEquiv s).symm)).map (fun s => σ.toEquiv s)) = E.proj x
    simp

@[simp]
theorem mapAut_proj (E : DefEquivRel L M Γ) (σ : MSAut L M) (x : Tuple M Γ) :
    E.mapAut σ (E.proj x) = E.proj (x.map (fun s => σ.toEquiv s)) := rfl

/-- `E` is eliminated (uniformly) in `(M, L)` if there exists a real sort-tuple `Δ` and a
`∅`-definable function `f : Tuple M Γ → Tuple M Δ` whose fibers are exactly the `E`-classes. -/
def Eliminates (E : DefEquivRel L M Γ) : Prop :=
  ∃ (Δ : List S) (f : Tuple M Γ → Tuple M Δ),
    MSDefinableFun L SortedSet.empty Γ Δ f ∧
    ∀ x y : Tuple M Γ, E.rel x y ↔ f x = f y

/-- If `f` is a `∅`-definable code eliminating `E`, then an automorphism `σ` fixes the imaginary
element `⟦x⟧_E` if and only if `σ` fixes its canonical parameter `f x`. -/
theorem aut_fix_iff_code_fix (E : DefEquivRel L M Γ) {Δ : List S}
    (f : Tuple M Γ → Tuple M Δ)
    (hf : MSDefinableFun L SortedSet.empty Γ Δ f)
    (hcode : ∀ x y, E.rel x y ↔ f x = f y)
    (σ : MSAut L M) (x : Tuple M Γ) :
    E.mapAut σ (E.proj x) = E.proj x ↔ (f x).map (fun s => σ.toEquiv s) = f x := by
  have haut : f (x.map (fun s => σ.toEquiv s)) = (f x).map (fun s => σ.toEquiv s) := by
    have h := hf.empty_aut_invariant σ (Tuple.append x (f x))
    have hmem : Tuple.append x (f x) ∈ { z : Tuple M (Γ ++ Δ) | f z.fst = z.snd } := by
      simp
    have h' := h.mpr hmem
    simpa [Tuple.map_append] using h'
  rw [mapAut_proj, proj_eq_iff, hcode, haut]

end DefEquivRel

end DefEquivRel

section WeakAndFullEI

variable {S : Type uS} (L : MSLanguage.{uS, uF, uR} S)
variable (M : S → Type uM) [MSStructure L M]

/-- Repeat-append a list of sorts `n` times: `repeatSorts Δ n = Δ ++ Δ ++ ... ++ Δ`. -/
def repeatSorts (Δ : List S) : ℕ → List S
  | 0 => []
  | n + 1 => Δ ++ repeatSorts Δ n

/-- Pack a `Fin n`-indexed family of `Δ`-tuples into a single `Tuple M (repeatSorts Δ n)`. -/
def packTuples {Δ : List S} : ∀ {n : ℕ}, (Fin n → Tuple M Δ) → Tuple M (repeatSorts Δ n)
  | 0, _ => Tuple.nil
  | _ + 1, cs => Tuple.append (cs 0) (packTuples (fun i => cs i.succ))

/-- Project the `i`-th `Δ`-tuple out of a `Tuple M (repeatSorts Δ n)`. -/
def unpackTuple {Δ : List S} : ∀ {n : ℕ}, Fin n → Tuple M (repeatSorts Δ n) → Tuple M Δ
  | 0, i, _ => Fin.elim0 i
  | _ + 1, ⟨0, _⟩, zs => zs.fst
  | _ + 1, ⟨k + 1, hk⟩, zs => unpackTuple ⟨k, Nat.lt_of_succ_lt_succ hk⟩ zs.snd

/-- Variable-index embedding of the `i`-th copy of `Δ` into `repeatSorts Δ n`. -/
def bvarInRepeat {Δ : List S} : ∀ {n : ℕ}, Fin n → ∀ {s : S}, BVar Δ s → BVar (repeatSorts Δ n) s
  | 0, i, _, _ => Fin.elim0 i
  | _ + 1, ⟨0, _⟩, _, j => BVar.inl j
  | _ + 1, ⟨k + 1, hk⟩, _, j => BVar.inr (bvarInRepeat ⟨k, Nat.lt_of_succ_lt_succ hk⟩ j)

theorem unpackTuple_eq_relabel {Δ : List S} :
    ∀ {n : ℕ} (i : Fin n) (zs : Tuple M (repeatSorts Δ n)),
      unpackTuple M i zs = Tuple.relabel (bvarInRepeat i) zs
  | 0, i, _ => Fin.elim0 i
  | _ + 1, ⟨0, _⟩, _ => rfl
  | _ + 1, ⟨k + 1, hk⟩, zs => by
    funext s j
    have ih := unpackTuple_eq_relabel (Δ := Δ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ zs.snd
    simpa [unpackTuple, bvarInRepeat, Tuple.snd, Tuple.relabel] using congrFun (congrFun ih s) j

@[simp]
theorem unpackTuple_packTuples {Δ : List S} :
    ∀ {n : ℕ} (cs : Fin n → Tuple M Δ) (i : Fin n),
      unpackTuple M i (packTuples M cs) = cs i
  | 0, _, i => Fin.elim0 i
  | _ + 1, cs, ⟨0, _⟩ => by simp [unpackTuple, packTuples]
  | _ + 1, cs, ⟨k + 1, hk⟩ => by
    simp [unpackTuple, packTuples, unpackTuple_packTuples (fun j => cs j.succ)
      ⟨k, Nat.lt_of_succ_lt_succ hk⟩]

/-- `E` is weakly eliminated (uniformly) if there exists a real sort-tuple `Δ`, a uniform finite
bound `k + 1`, and a `∅`-definable relation `R(x, c)` such that each `x` has a nonempty finite
set of codes of size `≤ k + 1`, and `E(x, y)` holds iff `x` and `y` have the exact same set of
codes. -/
def DefEquivRel.WeakEliminates {L : MSLanguage.{uS, uF, uR} S} {M : S → Type uM}
    [MSStructure L M] {Γ : List S} (E : DefEquivRel L M Γ) : Prop :=
  ∃ (Δ : List S) (k : ℕ) (R : Tuple M Γ → Tuple M Δ → Prop),
    MSDefinableRel L SortedSet.empty Γ Δ R ∧
    (∀ x : Tuple M Γ, ∃ cs : Fin (k + 1) → Tuple M Δ, ∀ c : Tuple M Δ, R x c ↔ ∃ i, cs i = c) ∧
    (∀ x y : Tuple M Γ, E.rel x y ↔ ∀ c : Tuple M Δ, R x c ↔ R y c)

/-- `(M, L)` codes nonempty finite subsets of `Tuple M Δ` of size `≤ n` if there is a `∅`-definable
function on `n`-tuples of `Δ`-tuples that depends only on the underlying finite set of elements. -/
def CodesFiniteSets (Δ : List S) (n : ℕ) : Prop :=
  ∃ (Θ : List S) (code : Tuple M (repeatSorts Δ n) → Tuple M Θ),
    MSDefinableFun L SortedSet.empty (repeatSorts Δ n) Θ code ∧
    ∀ zs ws : Tuple M (repeatSorts Δ n),
      code zs = code ws ↔
        Set.range (fun i : Fin n => unpackTuple M i zs) =
          Set.range (fun i : Fin n => unpackTuple M i ws)

/-- Membership `c ∈ { unpackTuple i zs | i : Fin n }` is `∅`-definable on
`Δ ++ repeatSorts Δ n`. -/
theorem definable_mem_range_unpack (Δ : List S) :
    ∀ (n : ℕ), MSDefinable L SortedSet.empty (Δ ++ repeatSorts Δ n)
      { p | ∃ i : Fin n, unpackTuple M i p.snd = p.fst }
  | 0 => by
    have : { p : Tuple M (Δ ++ repeatSorts Δ 0) |
        ∃ i : Fin 0, unpackTuple M i p.snd = p.fst } = ∅ := by
      ext p; simp
    rw [this]
    exact MSDefinable.empty
  | n + 1 => by
    have h0 : MSDefinable L SortedSet.empty (Δ ++ repeatSorts Δ (n + 1))
        { p | unpackTuple M (0 : Fin (n + 1)) p.snd = p.fst } := by
      let ρ : ∀ {s : S}, BVar (Δ ++ Δ) s → BVar (Δ ++ repeatSorts Δ (n + 1)) s :=
        fun {s} k => Sum.elim
          (fun j => BVar.inr (bvarInRepeat (0 : Fin (n + 1)) j))
          (fun j => BVar.inl j)
          (BVar.split (Γ := Δ) (Δ := Δ) k)
      have heq := (MSDefinable.eq_tuple (L := L) (A := SortedSet.empty) (M := M) Δ).preimage_relabel ρ
      convert heq using 1
      ext p
      simp only [Set.mem_ofPred_eq, unpackTuple_eq_relabel]
      constructor <;> intro h <;> funext s j
      · have hj := congrFun (congrFun h s) j
        simpa [Tuple.fst, Tuple.snd, Tuple.relabel, ρ] using hj
      · have hj := congrFun (congrFun h s) j
        simpa [Tuple.fst, Tuple.snd, Tuple.relabel, ρ] using hj
    have htail : MSDefinable L SortedSet.empty (Δ ++ repeatSorts Δ (n + 1))
        { p | ∃ i : Fin n, unpackTuple M i.succ p.snd = p.fst } := by
      have ih := definable_mem_range_unpack Δ n
      let ρ : ∀ {s : S}, BVar (Δ ++ repeatSorts Δ n) s → BVar (Δ ++ repeatSorts Δ (n + 1)) s :=
        fun {s} k => Sum.elim
          (fun j => BVar.inl j)
          (fun j => BVar.inr (BVar.inr j))
          (BVar.split (Γ := Δ) (Δ := repeatSorts Δ n) k)
      have hp := ih.preimage_relabel ρ
      convert hp using 1
      ext p
      simp only [Set.mem_ofPred_eq]
      refine exists_congr fun i => ?_
      have hu : unpackTuple M i.succ p.snd =
          unpackTuple M i (Tuple.relabel ρ p).snd := by
        rw [unpackTuple_eq_relabel, unpackTuple_eq_relabel]
        funext s j
        cases i
        simp [Tuple.snd, Tuple.relabel, bvarInRepeat, ρ]
      have hf : (Tuple.relabel ρ p).fst = p.fst := by
        funext s j; simp [Tuple.fst, Tuple.relabel, ρ]
      rw [hu, hf]
    convert h0.union htail using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      refine Fin.cases (motive := fun i => unpackTuple M i p.snd = p.fst → _)
        (fun h => Or.inl h) (fun j h => Or.inr ⟨j, h⟩) i hi
    · rintro (h | ⟨j, hj⟩)
      · exact ⟨0, h⟩
      · exact ⟨j.succ, hj⟩

/-- **Fundamental Theorem of Elimination of Imaginaries:**
If a `∅`-definable equivalence relation `E` is weakly eliminated via `Δ` with finite code sets of
size `≤ k + 1`, and `M` codes finite subsets of `Tuple M Δ` of size `≤ k + 1`, then `E` is
eliminated in `M`. -/
theorem DefEquivRel.eliminates_of_weak_and_codesFiniteSets
    {L : MSLanguage.{uS, uF, uR} S} {M : S → Type uM} [MSStructure L M] {Γ : List S}
    (E : DefEquivRel L M Γ)
    (hweak : E.WeakEliminates)
    (hcode : ∀ (Δ : List S) (n : ℕ), CodesFiniteSets L M Δ n) :
    E.Eliminates := by
  classical
  obtain ⟨Δ, k, R, hRdef, hRfin, hRiff⟩ := hweak
  obtain ⟨Θ, code, hcodedef, hcode_iff⟩ := hcode Δ (k + 1)
  let witness : Tuple M Γ → Tuple M (repeatSorts Δ (k + 1)) :=
    fun x => packTuples M (hRfin x).choose
  have hwitness : ∀ x c, R x c ↔ c ∈ Set.range (fun i => unpackTuple M i (witness x)) := by
    intro x c
    rw [(hRfin x).choose_spec c]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, by simp [witness, hi]⟩
    · rintro ⟨i, hi⟩; exact ⟨i, by simpa [witness] using hi⟩
  let f : Tuple M Γ → Tuple M Θ := fun x => code (witness x)
  refine ⟨Θ, f, ?_, ?_⟩
  · -- Prove `f` is `∅`-definable: `f x = d ↔ ∃ zs, (∀ c, R x c ↔ ∃ i, unpack i zs = c) ∧ code zs = d`.
    let U := repeatSorts Δ (k + 1)
    -- Step 1: `R x c` on `Δ ++ (U ++ (Γ ++ Θ))`
    have hR_lifted : MSDefinable L SortedSet.empty (Δ ++ (U ++ (Γ ++ Θ)))
        { q | R q.snd.snd.fst q.fst } := by
      let ρ : ∀ {s : S}, BVar (Γ ++ Δ) s → BVar (Δ ++ (U ++ (Γ ++ Θ))) s :=
        fun {s} j => Sum.elim
          (fun j₁ => BVar.inr (BVar.inr (BVar.inl j₁)))
          (fun j₂ => BVar.inl j₂)
          (BVar.split (Γ := Γ) (Δ := Δ) j)
      have hp := hRdef.preimage_relabel ρ
      convert hp using 1
      ext q
      simp only [Set.mem_ofPred_eq]
      have h1 : (Tuple.relabel ρ q).fst = q.snd.snd.fst := by
        funext s j; simp [ρ, Tuple.fst, Tuple.snd, Tuple.relabel]
      have h2 : (Tuple.relabel ρ q).snd = q.fst := by
        funext s j; simp [ρ, Tuple.fst, Tuple.snd, Tuple.relabel]
      rw [h1, h2]
    -- Step 2: `∃ i, unpack i zs = c` on `Δ ++ (U ++ (Γ ++ Θ))`
    have hM_lifted : MSDefinable L SortedSet.empty (Δ ++ (U ++ (Γ ++ Θ)))
        { q | ∃ i : Fin (k + 1), unpackTuple M i q.snd.fst = q.fst } := by
      let ρ : ∀ {s : S}, BVar (Δ ++ U) s → BVar (Δ ++ (U ++ (Γ ++ Θ))) s :=
        fun {s} j => Sum.elim
          (fun j₁ => BVar.inl j₁)
          (fun j₂ => BVar.inr (BVar.inl j₂))
          (BVar.split (Γ := Δ) (Δ := U) j)
      have hp := (definable_mem_range_unpack L M Δ (k + 1)).preimage_relabel ρ
      convert hp using 1
      ext q
      simp only [Set.mem_ofPred_eq]
      have h1 : (Tuple.relabel ρ q).fst = q.fst := by
        funext s j; simp [ρ, Tuple.fst, Tuple.relabel]
      have h2 : (Tuple.relabel ρ q).snd = q.snd.fst := by
        funext s j; simp [ρ, Tuple.fst, Tuple.snd, Tuple.relabel]
      change (∃ i : Fin (k + 1), unpackTuple M i q.snd.fst = q.fst) ↔
        ∃ i : Fin (k + 1), unpackTuple M i (Tuple.relabel ρ q).snd = (Tuple.relabel ρ q).fst
      rw [h1, h2]
    -- Step 3: Bi-implication `R x c ↔ ∃ i, unpack i zs = c`
    have hiff_lifted : MSDefinable L SortedSet.empty (Δ ++ (U ++ (Γ ++ Θ)))
        { q | R q.snd.snd.fst q.fst ↔ ∃ i : Fin (k + 1), unpackTuple M i q.snd.fst = q.fst } := by
      have h := (hR_lifted.inter hM_lifted).union (hR_lifted.compl.inter hM_lifted.compl)
      convert h using 1
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    -- Step 4: Quantify universally over `c : Tuple M Δ`
    have hall : MSDefinable L SortedSet.empty (U ++ (Γ ++ Θ))
        { p | ∀ c : Tuple M Δ, R p.snd.fst c ↔ ∃ i : Fin (k + 1), unpackTuple M i p.fst = c } := by
      have h := hiff_lifted.forall_append_left
      convert h using 1
      ext p
      simp only [Set.mem_ofPred_eq, Tuple.fst_append, Tuple.snd_append]
    -- Step 5: `code zs = d` on `U ++ (Γ ++ Θ)`
    have hC_lifted : MSDefinable L SortedSet.empty (U ++ (Γ ++ Θ))
        { p | code p.fst = p.snd.snd } := by
      let ρ : ∀ {s : S}, BVar (U ++ Θ) s → BVar (U ++ (Γ ++ Θ)) s :=
        fun {s} j => Sum.elim
          (fun j₁ => BVar.inl j₁)
          (fun j₂ => BVar.inr (BVar.inr j₂))
          (BVar.split (Γ := U) (Δ := Θ) j)
      have hp := hcodedef.preimage_relabel ρ
      convert hp using 1
      ext p
      simp only [Set.mem_ofPred_eq]
      have h1 : (Tuple.relabel ρ p).fst = p.fst := by
        funext s j; simp [ρ, Tuple.fst, Tuple.relabel]
      have h2 : (Tuple.relabel ρ p).snd = p.snd.snd := by
        funext s j; simp [ρ, Tuple.snd, Tuple.relabel]
      change code p.fst = p.snd.snd ↔ code (Tuple.relabel ρ p).fst = (Tuple.relabel ρ p).snd
      rw [h1, h2]
    -- Step 6: Existentially quantify over `zs : Tuple M U`
    have hex := (hall.inter hC_lifted).exists_append_left
    unfold MSDefinableFun MSDefinableRel
    convert hex using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Tuple.fst_append, Tuple.snd_append]
    constructor
    · intro hfz
      refine ⟨witness z.fst, ?_, hfz⟩
      intro c
      rw [hwitness z.fst c]
      rfl
    · rintro ⟨zs, hzs, hcz⟩
      have hrange : Set.range (fun i : Fin (k + 1) => unpackTuple M i zs) =
          Set.range (fun i : Fin (k + 1) => unpackTuple M i (witness z.fst)) := by
        ext c
        rw [← hwitness z.fst c, hzs c]
        rfl
      have hceq : code zs = code (witness z.fst) := (hcode_iff zs (witness z.fst)).mpr hrange
      exact hceq.symm.trans hcz
  · -- Prove `E.rel x y ↔ f x = f y`.
    intro x y
    rw [hRiff x y]
    change (∀ c, R x c ↔ R y c) ↔ code (witness x) = code (witness y)
    rw [hcode_iff]
    constructor
    · intro h
      ext c
      rw [← hwitness x c, ← hwitness y c]
      exact h c
    · intro h c
      rw [hwitness x c, hwitness y c, h]

end WeakAndFullEI

section AddQuotientSorts

variable {S : Type uS} (L : MSLanguage.{uS, uF, uR} S)
variable (M : S → Type uM) [MSStructure L M]

/-- Sorts obtained by adjoining a family of quotient sorts indexed by `I` to `S`. -/
abbrev WithQuotientSorts (S : Type uS) (I : Type uS) := S ⊕ I

/-- Function symbols of `L` extended by canonical projection maps `π_i : Γ_i → Sum.inr i`. -/
inductive WithQuotFunc {I : Type uS} (Γ : I → List S) :
    List (S ⊕ I) → (S ⊕ I) → Type (max uS uF)
  | base {args : List S} {res : S} (f : L.Functions args res) :
      WithQuotFunc Γ (args.map Sum.inl) (Sum.inl res)
  | proj (i : I) : WithQuotFunc Γ ((Γ i).map Sum.inl) (Sum.inr i)

/-- Relation symbols of `L` lifted to `S ⊕ I`. -/
inductive WithQuotRel {I : Type uS} : List (S ⊕ I) → Type (max uS uR)
  | base {args : List S} (R : L.Relations args) : WithQuotRel (args.map Sum.inl)

/-- The language `L` expanded with quotient sorts `I` and canonical projections `π_i`. -/
def MSLanguage.addQuotientSorts {I : Type uS} (Γ : I → List S) :
    MSLanguage.{uS, max uS uF, max uS uR} (S ⊕ I) where
  Functions := WithQuotFunc L Γ
  Relations := WithQuotRel L

/-- Carrier family of `M` expanded with the imaginary sorts `E_i.Imaginary`. -/
def addQuotientCarrier {I : Type uS} {Γ : I → List S}
    (E : ∀ i : I, DefEquivRel L M (Γ i)) : S ⊕ I → Type (max uS uM)
  | Sum.inl s => ULift.{uS} (M s)
  | Sum.inr i => (E i).Imaginary

/-- Lift a `BVar Γ s` into `BVar (Γ.map Sum.inl) (Sum.inl s)`. -/
def BVar.mapInl {I : Type uS} : ∀ {Γ : List S} {s : S},
    BVar Γ s → BVar (Γ.map (Sum.inl : S → S ⊕ I)) (Sum.inl s)
  | _ :: _, _, .head => .head
  | _ :: _, _, .tail i => .tail (BVar.mapInl i)

/-- Restrict a tuple on `Γ.map Sum.inl` in `addQuotientCarrier` back to `Tuple M Γ`. -/
def unliftTuple {I : Type uS} {Γ : I → List S} (E : ∀ i : I, DefEquivRel L M (Γ i))
    {Δ : List S} (xs : Tuple (addQuotientCarrier L M E) (Δ.map Sum.inl)) : Tuple M Δ :=
  fun _ i => (xs (BVar.mapInl i)).down

/-- The expanded structure `M^E` interpreting base symbols on `Sum.inl` and projections `π_i` on
`Sum.inr i`. -/
instance instMSStructureAddQuotient {I : Type uS} {Γ : I → List S}
    (E : ∀ i : I, DefEquivRel L M (Γ i)) :
    MSStructure (L.addQuotientSorts Γ) (addQuotientCarrier L M E) where
  funMap f xs :=
    match f with
    | .base f₀ => ULift.up (MSStructure.funMap f₀ (unliftTuple L M E xs))
    | .proj i => (E i).proj (unliftTuple L M E xs)
  relMap R xs :=
    match R with
    | .base R₀ => MSStructure.relMap R₀ (unliftTuple L M E xs)

/-- Every `L`-automorphism of `M` lifts to an `L^E`-automorphism of the quotient-sort expansion. -/
def liftAutToQuotientSorts {I : Type uS} {Γ : I → List S}
    (E : ∀ i : I, DefEquivRel L M (Γ i)) (σ : MSAut L M) :
    MSAut (L.addQuotientSorts Γ) (addQuotientCarrier L M E) where
  toEquiv
    | Sum.inl s =>
      { toFun := fun x => ULift.up (σ.toEquiv s x.down)
        invFun := fun x => ULift.up ((σ.toEquiv s).symm x.down)
        left_inv := fun ⟨x⟩ => congrArg ULift.up ((σ.toEquiv s).left_inv x)
        right_inv := fun ⟨x⟩ => congrArg ULift.up ((σ.toEquiv s).right_inv x) }
    | Sum.inr i => (E i).mapAut σ
  map_fun' f xs := by
    cases f with
    | base f₀ =>
      change ULift.up (σ.toEquiv _ (MSStructure.funMap f₀ (unliftTuple L M E xs))) =
        ULift.up (MSStructure.funMap f₀ (unliftTuple L M E (xs.map _)))
      congr 1
      rw [σ.map_fun']
      congr 1
    | proj i =>
      change (E i).mapAut σ ((E i).proj (unliftTuple L M E xs)) =
        (E i).proj (unliftTuple L M E (xs.map _))
      rw [DefEquivRel.mapAut_proj]
      rfl
  map_rel' R xs := by
    cases R with
    | base R₀ =>
      exact σ.map_rel' R₀ (unliftTuple L M E xs)

/-- Every quotient sort `E i` added in `L.addQuotientSorts Γ` is canonically eliminated in the
expanded structure via the projection function symbol `π_i`. -/
theorem eliminates_added_quotient {I : Type uS} {Γ : I → List S}
    (E : ∀ i : I, DefEquivRel L M (Γ i)) (i : I) :
    ∃ f : Tuple (addQuotientCarrier L M E) ((Γ i).map Sum.inl) →
          Tuple (addQuotientCarrier L M E) [Sum.inr i],
      MSDefinableFun (L.addQuotientSorts Γ) SortedSet.empty ((Γ i).map Sum.inl) [Sum.inr i] f ∧
      ∀ x y, (E i).rel (unliftTuple L M E x) (unliftTuple L M E y) ↔ f x = f y := by
  let f : Tuple (addQuotientCarrier L M E) ((Γ i).map Sum.inl) →
      Tuple (addQuotientCarrier L M E) [Sum.inr i] :=
    fun x => Tuple.cons ((E i).proj (unliftTuple L M E x)) Tuple.nil
  refine ⟨f, ?_, ?_⟩
  · let A0 : SortedSet (addQuotientCarrier L M E) := SortedSet.empty
    let tProj : MSTerm (L.addQuotientSorts Γ)
        (fun s => (A0 s ⊕ BVar (((Γ i).map Sum.inl) ++ [Sum.inr i]) s) ⊕ BVar [] s)
        (Sum.inr i) :=
      .func (.proj i) (fun _ j => .var (Sum.inl (Sum.inr (BVar.inl j))))
    let tRes : MSTerm (L.addQuotientSorts Γ)
        (fun s => (A0 s ⊕ BVar (((Γ i).map Sum.inl) ++ [Sum.inr i]) s) ⊕ BVar [] s)
        (Sum.inr i) :=
      .var (Sum.inl (Sum.inr (BVar.inr .head)))
    refine ⟨MSBoundedFormula.equal tProj tRes, fun z => ?_⟩
    change f z.fst = z.snd ↔ (E i).proj (unliftTuple L M E z.fst) = z (BVar.inr .head)
    constructor
    · intro h
      have hhead := congrFun (congrFun h (Sum.inr i)) .head
      exact hhead
    · intro h
      funext s j
      cases j with
      | head => exact h
      | tail j' => nomatch j'
  · intro x y
    rw [← (E i).proj_eq_iff]
    constructor
    · intro h
      funext s j
      cases j with
      | head => exact h
      | tail j' => nomatch j'
    · intro h
      exact congrFun (congrFun h (Sum.inr i)) .head

end AddQuotientSorts

end MVLean.ModelTheory
