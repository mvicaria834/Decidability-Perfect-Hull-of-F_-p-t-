/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.ModelTheory.ManySorted.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Valued Fields: Algebraic Core, Valuative Balls, and 3-Sorted Language

This file establishes the foundational bridge between Mathlib's `Valuation K Γ₀` and the
many-sorted model theory of valued fields used in Mariana Vicaría's work:
* *Elimination of imaginaries in $\mathbb{C}((\Gamma))$* (JLMS 2023, `arXiv:2109.08140`)
* *Imaginaries in equicharacteristic zero henselian fields* (Forum Math. Sigma 2026,
  `arXiv:2311.00657`)
* *Residue field domination in henselian valued fields* (`arXiv:2202.07060`, `arXiv:2402.07891`)

## Main Definitions

* `ValRing v`, `MaxIdeal v`, `ResField v`, `resMap v`, `ValGroup Γ₀`: Canonical abbreviations
  connecting `v : Valuation K Γ₀` to its valuation ring $\mathcal{O} = v.\mathrm{valuationSubring}$
  (whose underlying subring is `v.integer`), maximal ideal $\mathfrak{m}$, residue field $k$,
  residue homomorphism $\mathrm{res} : \mathcal{O} \to k$, and value group $\Gamma = \Gamma_0^\times$.
* `totalRes v : K → ResField v`: The totalized residue map equal to `resMap v` on $\mathcal{O}$
  and `0` outside $\mathcal{O}$.
* `ClosedBall v a γ`, `OpenBall v a γ`: Closed valuative balls $\{x \mid v(x - a) \le \gamma\}$
  and open valuative balls $\{x \mid v(x - a) < \gamma\}$ (in Mathlib's multiplicative convention;
  under the additive valuation convention these correspond to $B_{\ge \gamma}(a)$ and
  $B_{> \gamma}(a)$).
* `VFSort`, `vfLanguage`, `vfCarrier v`, `instMSStructureVF`: The 3-sorted language of valued
  fields with home sort `K`, residue field sort `k`, and value group with zero `Γ₀`, equipped with
  ring operations on `K` and `k`, multiplicative monoid and order `≤` on `Γ₀`, and the connecting
  maps `val : K → Γ₀` and `res : K → k`.

## Main Results

* Ultrametric ball properties: `closedBall_eq_of_mem`, `openBall_eq_of_mem`,
  `closedBall_disjoint_or_subset`, `openBall_disjoint_or_subset`,
  `closedBall_openBall_disjoint_or_subset`, and coset characterizations `closedBall_eq_coset`,
  `openBall_eq_coset`.
* Definability in `vfLanguage`: `vf_definable_valFun`, `vf_definable_totalRes`,
  `vf_definable_valRing`, `vf_definable_maxIdeal`, `vf_definable_unitGroup`,
  `vf_definable_closedBall_rel`, `vf_definable_openBall_rel`, `vf_definable_closedBall`,
  `vf_definable_openBall`.
* Automorphism equivariance: `MSAut.vf_map_val`, `MSAut.vf_map_totalRes`,
  `MSAut.vf_image_closedBall`, `MSAut.vf_image_openBall`.
-/

namespace MVLean.Algebra.ValuedFields

open MVLean.ModelTheory

universe u v

section ValuationCore

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]

/-- The valuation ring $\mathcal{O} = \{x \in K \mid v(x) \le 1\}$ of a valuation `v`, packaged as
a `ValuationSubring K` so it automatically carries `IsLocalRing`, `ValuationRing`, and
`IsFractionRing` instances. Its underlying subring is `v.integer`. -/
abbrev ValRing (v : Valuation K Γ₀) : ValuationSubring K :=
  v.valuationSubring

/-- The maximal ideal $\mathfrak{m} = \{x \in \mathcal{O} \mid v(x) < 1\}$ of `ValRing v`. -/
abbrev MaxIdeal (v : Valuation K Γ₀) : Ideal (ValRing v) :=
  IsLocalRing.maximalIdeal (ValRing v)

/-- The residue field $k = \mathcal{O} / \mathfrak{m}$ of a valued field `(K, v)`. -/
abbrev ResField (v : Valuation K Γ₀) : Type u :=
  IsLocalRing.ResidueField (ValRing v)

/-- The canonical residue homomorphism $\mathrm{res} : \mathcal{O} \to k$. -/
abbrev resMap (v : Valuation K Γ₀) : ValRing v →+* ResField v :=
  IsLocalRing.residue (ValRing v)

/-- The multiplicative value group $\Gamma = \Gamma_0^\times$ of a `LinearOrderedCommGroupWithZero`. -/
abbrev ValGroup (Γ₀ : Type v) [LinearOrderedCommGroupWithZero Γ₀] :=
  Γ₀ˣ

variable (v : Valuation K Γ₀)

theorem valRing_toSubring : (ValRing v).toSubring = v.integer := rfl

@[simp]
theorem mem_valRing_iff (x : K) : x ∈ ValRing v ↔ v x ≤ 1 := Iff.rfl

@[simp]
theorem mem_maxIdeal_iff (a : ValRing v) : a ∈ MaxIdeal v ↔ v (a : K) < 1 :=
  v.mem_maximalIdeal_iff

theorem mem_unitGroup_iff (x : Kˣ) : x ∈ (ValRing v).unitGroup ↔ v (x : K) = 1 :=
  Valuation.mem_unitGroup_iff K v x

theorem isUnit_valRing_iff (a : ValRing v) : IsUnit a ↔ v (a : K) = 1 :=
  (Valuation.valuationSubring.integers v).isUnit_iff_valuation_eq_one

theorem resMap_eq_zero_iff (a : ValRing v) : resMap v a = 0 ↔ v (a : K) < 1 := by
  rw [← RingHom.mem_ker, IsLocalRing.ker_residue, mem_maxIdeal_iff]

theorem resMap_ne_zero_iff (a : ValRing v) : resMap v a ≠ 0 ↔ v (a : K) = 1 := by
  rw [ne_eq, resMap_eq_zero_iff]
  have hle : v (a : K) ≤ 1 := a.2
  constructor
  · intro hlt
    exact le_antisymm hle (not_lt.mp hlt)
  · intro heq
    rw [heq]
    exact lt_irrefl 1

theorem resMap_surjective : Function.Surjective (resMap v) :=
  Ideal.Quotient.mk_surjective

theorem val_eq_of_val_sub_lt {x y : K} (h : v (x - y) < v y) : v x = v y := by
  have hxy : x = (x - y) + y := (sub_add_cancel x y).symm
  rw [hxy, v.map_add_of_distinct_val h.ne, max_eq_right h.le]

theorem val_eq_of_val_sub_lt_left {x y : K} (h : v (x - y) < v x) : v x = v y := by
  have h' : v (y - x) < v x := by rwa [← neg_sub, v.map_neg] at h
  exact (val_eq_of_val_sub_lt v h').symm

/-- Totalized residue map `K → k`, agreeing with `resMap v` on `ValRing v` and sending elements
outside `ValRing v` to `0`. -/
noncomputable def totalRes (x : K) : ResField v :=
  open Classical in
  if h : v x ≤ 1 then resMap v ⟨x, h⟩ else 0

theorem totalRes_of_le_one {x : K} (hx : v x ≤ 1) :
    totalRes v x = resMap v ⟨x, hx⟩ := by
  unfold totalRes
  simp [hx]

theorem totalRes_of_one_lt {x : K} (hx : 1 < v x) :
    totalRes v x = 0 := by
  unfold totalRes
  simp [not_le_of_gt hx]

@[simp]
theorem totalRes_coe (a : ValRing v) : totalRes v (a : K) = resMap v a :=
  totalRes_of_le_one v a.2

@[simp]
theorem totalRes_zero : totalRes v 0 = 0 := by
  rw [totalRes_of_le_one v (by simp)]
  exact (resMap v).map_zero

@[simp]
theorem totalRes_one : totalRes v 1 = 1 := by
  rw [totalRes_of_le_one v (by simp)]
  exact (resMap v).map_one

theorem totalRes_eq_zero_of_lt_one {x : K} (hx : v x < 1) : totalRes v x = 0 := by
  rw [totalRes_of_le_one v hx.le, resMap_eq_zero_iff]
  exact hx

theorem totalRes_add_of_le_one {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) :
    totalRes v (x + y) = totalRes v x + totalRes v y := by
  have hxy : v (x + y) ≤ 1 := (v.map_add x y).trans (max_le hx hy)
  rw [totalRes_of_le_one v hxy, totalRes_of_le_one v hx, totalRes_of_le_one v hy]
  exact (resMap v).map_add ⟨x, hx⟩ ⟨y, hy⟩

theorem totalRes_mul_of_le_one {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) :
    totalRes v (x * y) = totalRes v x * totalRes v y := by
  have hxy : v (x * y) ≤ 1 := by rw [v.map_mul]; exact mul_le_one' hx hy
  rw [totalRes_of_le_one v hxy, totalRes_of_le_one v hx, totalRes_of_le_one v hy]
  exact (resMap v).map_mul ⟨x, hx⟩ ⟨y, hy⟩

theorem totalRes_surjective : Function.Surjective (totalRes v) := by
  intro c
  obtain ⟨a, rfl⟩ := resMap_surjective v c
  exact ⟨(a : K), totalRes_coe v a⟩

end ValuationCore

section ValuativeBalls

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)

/-- The closed valuative ball of radius `γ` centered at `a`: `{x : K | v (x - a) ≤ γ}`.
Under the additive valuation convention `val = -log v`, this is $B_{\ge \gamma}(a)$. -/
def ClosedBall (a : K) (γ : Γ₀) : Set K :=
  { x : K | v (x - a) ≤ γ }

/-- The open valuative ball of radius `γ` centered at `a`: `{x : K | v (x - a) < γ}`.
Under the additive valuation convention `val = -log v`, this is $B_{> \gamma}(a)$. -/
def OpenBall (a : K) (γ : Γ₀) : Set K :=
  { x : K | v (x - a) < γ }

@[simp]
theorem mem_closedBall_iff {a x : K} {γ : Γ₀} :
    x ∈ ClosedBall v a γ ↔ v (x - a) ≤ γ := Iff.rfl

@[simp]
theorem mem_openBall_iff {a x : K} {γ : Γ₀} :
    x ∈ OpenBall v a γ ↔ v (x - a) < γ := Iff.rfl

theorem mem_closedBall_self (a : K) (γ : Γ₀) : a ∈ ClosedBall v a γ := by
  simp

theorem mem_openBall_self (a : K) {γ : Γ₀} (hγ : 0 < γ) : a ∈ OpenBall v a γ := by
  simpa using hγ

theorem openBall_subset_closedBall (a : K) (γ : Γ₀) :
    OpenBall v a γ ⊆ ClosedBall v a γ :=
  fun _ hx => le_of_lt hx

theorem closedBall_mono {a : K} {γ δ : Γ₀} (h : γ ≤ δ) :
    ClosedBall v a γ ⊆ ClosedBall v a δ :=
  fun _ hx => hx.trans h

theorem openBall_mono {a : K} {γ δ : Γ₀} (h : γ ≤ δ) :
    OpenBall v a γ ⊆ OpenBall v a δ :=
  fun _ hx => lt_of_lt_of_le hx h

theorem closedBall_subset_openBall_of_lt {a : K} {γ δ : Γ₀} (h : γ < δ) :
    ClosedBall v a γ ⊆ OpenBall v a δ :=
  fun _ hx => lt_of_le_of_lt hx h

theorem closedBall_zero_one : ClosedBall v 0 1 = (ValRing v : Set K) := by
  ext x; simp

theorem openBall_zero_one : OpenBall v 0 1 = { x : K | v x < 1 } := by
  ext x; simp

/-- Every element of a closed valuative ball is a center of that ball. -/
theorem closedBall_eq_of_mem {a b : K} {γ : Γ₀} (hb : b ∈ ClosedBall v a γ) :
    ClosedBall v b γ = ClosedBall v a γ := by
  ext x
  simp only [mem_closedBall_iff]
  constructor
  · intro hxb
    have hsplit : x - a = (x - b) + (b - a) := by ring
    rw [hsplit]
    exact (v.map_add _ _).trans (max_le hxb hb)
  · intro hxa
    have hsplit : x - b = (x - a) + -(b - a) := by ring
    rw [hsplit]
    exact (v.map_add _ _).trans (max_le hxa (by rw [v.map_neg]; exact hb))

/-- Every element of an open valuative ball is a center of that ball. -/
theorem openBall_eq_of_mem {a b : K} {γ : Γ₀} (hb : b ∈ OpenBall v a γ) :
    OpenBall v b γ = OpenBall v a γ := by
  ext x
  simp only [mem_openBall_iff]
  constructor
  · intro hxb
    have hsplit : x - a = (x - b) + (b - a) := by ring
    rw [hsplit]
    exact (v.map_add _ _).trans_lt (max_lt hxb hb)
  · intro hxa
    have hsplit : x - b = (x - a) + -(b - a) := by ring
    rw [hsplit]
    exact (v.map_add _ _).trans_lt (max_lt hxa (by rw [v.map_neg]; exact hb))

/-- **Ultrametric dichotomy for closed balls:** any two closed valuative balls are either disjoint
or one is contained in the other. -/
theorem closedBall_disjoint_or_subset (a b : K) (γ δ : Γ₀) :
    Disjoint (ClosedBall v a γ) (ClosedBall v b δ) ∨
      ClosedBall v a γ ⊆ ClosedBall v b δ ∨
      ClosedBall v b δ ⊆ ClosedBall v a γ := by
  by_cases h : (ClosedBall v a γ ∩ ClosedBall v b δ).Nonempty
  · obtain ⟨c, hca, hcb⟩ := h
    rw [← closedBall_eq_of_mem v hca, ← closedBall_eq_of_mem v hcb]
    rcases le_total γ δ with hle | hle
    · exact Or.inr (Or.inl (closedBall_mono v hle))
    · exact Or.inr (Or.inr (closedBall_mono v hle))
  · exact Or.inl (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

/-- **Ultrametric dichotomy for open balls:** any two open valuative balls are either disjoint
or one is contained in the other. -/
theorem openBall_disjoint_or_subset (a b : K) (γ δ : Γ₀) :
    Disjoint (OpenBall v a γ) (OpenBall v b δ) ∨
      OpenBall v a γ ⊆ OpenBall v b δ ∨
      OpenBall v b δ ⊆ OpenBall v a γ := by
  by_cases h : (OpenBall v a γ ∩ OpenBall v b δ).Nonempty
  · obtain ⟨c, hca, hcb⟩ := h
    rw [← openBall_eq_of_mem v hca, ← openBall_eq_of_mem v hcb]
    rcases le_total γ δ with hle | hle
    · exact Or.inr (Or.inl (openBall_mono v hle))
    · exact Or.inr (Or.inr (openBall_mono v hle))
  · exact Or.inl (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

/-- **Ultrametric dichotomy between closed and open balls:** a closed ball and an open ball are
either disjoint or one contains the other. -/
theorem closedBall_openBall_disjoint_or_subset (a b : K) (γ δ : Γ₀) :
    Disjoint (ClosedBall v a γ) (OpenBall v b δ) ∨
      ClosedBall v a γ ⊆ OpenBall v b δ ∨
      OpenBall v b δ ⊆ ClosedBall v a γ := by
  by_cases h : (ClosedBall v a γ ∩ OpenBall v b δ).Nonempty
  · obtain ⟨c, hca, hcb⟩ := h
    rw [← closedBall_eq_of_mem v hca, ← openBall_eq_of_mem v hcb]
    rcases lt_or_ge γ δ with hlt | hge
    · exact Or.inr (Or.inl (closedBall_subset_openBall_of_lt v hlt))
    · exact Or.inr (Or.inr ((openBall_mono v hge).trans (openBall_subset_closedBall v c γ)))
  · exact Or.inl (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

/-- **Coset characterization of closed balls:** if `v c = γ`, then `ClosedBall v a γ` is the
`𝒪`-coset `a + c • 𝒪`. -/
theorem closedBall_eq_coset (a c : K) {γ : Γ₀} (hc : v c = γ) :
    ClosedBall v a γ = { x : K | ∃ r : ValRing v, x = a + c * (r : K) } := by
  ext x
  simp only [mem_closedBall_iff, Set.mem_ofPred_eq]
  rcases eq_or_ne c 0 with rfl | hc0
  · simp only [map_zero] at hc
    subst hc
    constructor
    · intro h
      have hxa : x = a := sub_eq_zero.mp (v.zero_iff.mp (le_zero_iff.mp h))
      exact ⟨0, by simp [hxa]⟩
    · rintro ⟨_, rfl⟩
      simp
  · constructor
    · intro hx
      have hvc : 0 < v c := zero_lt_iff.mpr (v.ne_zero_iff.mpr hc0)
      have hr : v ((x - a) / c) ≤ 1 := by
        rw [map_div₀, div_le_one₀ hvc, hc]
        exact hx
      refine ⟨⟨(x - a) / c, hr⟩, ?_⟩
      change x = a + c * ((x - a) / c)
      rw [mul_div_cancel₀ _ hc0, add_sub_cancel]
    · rintro ⟨r, rfl⟩
      rw [add_sub_cancel_left, v.map_mul, hc]
      exact mul_le_of_le_one_right zero_le r.2

/-- **Coset characterization of open balls:** if `c ≠ 0` and `v c = γ`, then `OpenBall v a γ` is
the `𝔪`-coset `a + c • 𝔪`. -/
theorem openBall_eq_coset (a c : K) (hc0 : c ≠ 0) {γ : Γ₀} (hc : v c = γ) :
    OpenBall v a γ = { x : K | ∃ m : MaxIdeal v, x = a + c * ((m : ValRing v) : K) } := by
  ext x
  simp only [mem_openBall_iff, Set.mem_ofPred_eq]
  have hvc : 0 < v c := zero_lt_iff.mpr (v.ne_zero_iff.mpr hc0)
  constructor
  · intro hx
    have hlt : v ((x - a) / c) < 1 := by
      rw [map_div₀, div_lt_one₀ hvc, hc]
      exact hx
    refine ⟨⟨⟨(x - a) / c, hlt.le⟩, (mem_maxIdeal_iff v _).mpr hlt⟩, ?_⟩
    change x = a + c * ((x - a) / c)
    rw [mul_div_cancel₀ _ hc0, add_sub_cancel]
  · rintro ⟨m, rfl⟩
    rw [add_sub_cancel_left, v.map_mul, hc]
    have hm : v ((m : ValRing v) : K) < 1 := (mem_maxIdeal_iff v m.1).mp m.2
    have hγ : 0 < γ := hc ▸ hvc
    simpa [mul_one] using mul_lt_mul_of_pos_left hm hγ

end ValuativeBalls

section VFLanguage

/-- The three sorts of the valued field language $\mathcal{L}_{\mathrm{vf}}$:
* `vf`: the valued field home sort $K$,
* `res`: the residue field sort $k$,
* `val`: the value group with zero sort $\Gamma_0$ (often written $\Gamma_\infty$). -/
inductive VFSort : Type
  | vf
  | res
  | val
  deriving DecidableEq, Repr

/-- Function symbols of the 3-sorted valued field language `vfLanguage`. -/
inductive VFFunc : List VFSort → VFSort → Type
  | vfZero : VFFunc [] .vf
  | vfOne : VFFunc [] .vf
  | vfAdd : VFFunc [.vf, .vf] .vf
  | vfNeg : VFFunc [.vf] .vf
  | vfMul : VFFunc [.vf, .vf] .vf
  | resZero : VFFunc [] .res
  | resOne : VFFunc [] .res
  | resAdd : VFFunc [.res, .res] .res
  | resNeg : VFFunc [.res] .res
  | resMul : VFFunc [.res, .res] .res
  | valZero : VFFunc [] .val
  | valOne : VFFunc [] .val
  | valMul : VFFunc [.val, .val] .val
  | val : VFFunc [.vf] .val
  | res : VFFunc [.vf] .res

/-- Relation symbols of the 3-sorted valued field language `vfLanguage`. -/
inductive VFRel : List VFSort → Type
  | valLe : VFRel [.val, .val]

/-- The 3-sorted first-order language of valued fields $\mathcal{L}_{\mathrm{vf}}$. -/
def vfLanguage : MSLanguage.{0, 0, 0} VFSort where
  Functions := VFFunc
  Relations := VFRel

/-- The 3-sorted carrier family `(K, k, Γ₀)` associated to a valuation `v : Valuation K Γ₀`. -/
abbrev vfCarrier {K : Type u} [Field K] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) : VFSort → Type u
  | .vf => K
  | .res => ResField v
  | .val => Γ₀

/-- The canonical 3-sorted `vfLanguage`-structure on `(K, k, Γ₀)` induced by `v`. -/
noncomputable instance instMSStructureVF
    {K : Type u} [Field K] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) :
    MSStructure vfLanguage (vfCarrier v) where
  funMap
    | .vfZero, _ => (0 : K)
    | .vfOne, _ => (1 : K)
    | .vfAdd, xs => xs .head + xs (.tail .head)
    | .vfNeg, xs => -xs .head
    | .vfMul, xs => xs .head * xs (.tail .head)
    | .resZero, _ => (0 : ResField v)
    | .resOne, _ => (1 : ResField v)
    | .resAdd, xs => xs .head + xs (.tail .head)
    | .resNeg, xs => -xs .head
    | .resMul, xs => xs .head * xs (.tail .head)
    | .valZero, _ => (0 : Γ₀)
    | .valOne, _ => (1 : Γ₀)
    | .valMul, xs => xs .head * xs (.tail .head)
    | .val, xs => v (xs .head)
    | .res, xs => totalRes v (xs .head)
  relMap
    | .valLe, xs => xs .head ≤ xs (.tail .head)

section VFTerms

variable {V : VFSort → Type*}

def vfZeroTerm : MSTerm vfLanguage V .vf := .func .vfZero (fun _ i => nomatch i)
def vfOneTerm : MSTerm vfLanguage V .vf := .func .vfOne (fun _ i => nomatch i)

def vfAddTerm (t₁ t₂ : MSTerm vfLanguage V .vf) : MSTerm vfLanguage V .vf :=
  .func .vfAdd (fun _ i => match i with | .head => t₁ | .tail .head => t₂)

def vfNegTerm (t : MSTerm vfLanguage V .vf) : MSTerm vfLanguage V .vf :=
  .func .vfNeg (fun _ i => match i with | .head => t)

def vfSubTerm (t₁ t₂ : MSTerm vfLanguage V .vf) : MSTerm vfLanguage V .vf :=
  vfAddTerm t₁ (vfNegTerm t₂)

def vfMulTerm (t₁ t₂ : MSTerm vfLanguage V .vf) : MSTerm vfLanguage V .vf :=
  .func .vfMul (fun _ i => match i with | .head => t₁ | .tail .head => t₂)

def valZeroTerm : MSTerm vfLanguage V .val := .func .valZero (fun _ i => nomatch i)
def valOneTerm : MSTerm vfLanguage V .val := .func .valOne (fun _ i => nomatch i)

def valMulTerm (t₁ t₂ : MSTerm vfLanguage V .val) : MSTerm vfLanguage V .val :=
  .func .valMul (fun _ i => match i with | .head => t₁ | .tail .head => t₂)

def vfValTerm (t : MSTerm vfLanguage V .vf) : MSTerm vfLanguage V .val :=
  .func .val (fun _ i => match i with | .head => t)

def vfResTerm (t : MSTerm vfLanguage V .vf) : MSTerm vfLanguage V .res :=
  .func .res (fun _ i => match i with | .head => t)

/-- Atomic formula `t₁ ≤ t₂` in the value sort `Γ₀`. -/
def valLeFormula {bs : List VFSort}
    (t₁ t₂ : MSTerm vfLanguage (fun s => V s ⊕ BVar bs s) .val) :
    MSBoundedFormula vfLanguage V bs :=
  .rel .valLe (fun _ i => match i with | .head => t₁ | .tail .head => t₂)

/-- Formula `t₁ < t₂` in the value sort `Γ₀`, defined as `t₁ ≤ t₂ ∧ ¬(t₁ = t₂)`. -/
def valLtFormula {bs : List VFSort}
    (t₁ t₂ : MSTerm vfLanguage (fun s => V s ⊕ BVar bs s) .val) :
    MSBoundedFormula vfLanguage V bs :=
  (valLeFormula t₁ t₂).and (MSBoundedFormula.equal t₁ t₂).not

variable {K : Type u} [Field K] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
variable {v : Valuation K Γ₀}

@[simp] theorem realize_vfZeroTerm (ρ : ∀ s, V s → vfCarrier v s) :
    (vfZeroTerm (V := V)).realize ρ = (0 : K) := rfl

@[simp] theorem realize_vfOneTerm (ρ : ∀ s, V s → vfCarrier v s) :
    (vfOneTerm (V := V)).realize ρ = (1 : K) := rfl

@[simp] theorem realize_vfAddTerm (ρ : ∀ s, V s → vfCarrier v s)
    (t₁ t₂ : MSTerm vfLanguage V .vf) :
    (vfAddTerm t₁ t₂).realize ρ = t₁.realize ρ + t₂.realize ρ := rfl

@[simp] theorem realize_vfNegTerm (ρ : ∀ s, V s → vfCarrier v s)
    (t : MSTerm vfLanguage V .vf) :
    (vfNegTerm t).realize ρ = -(t.realize ρ) := rfl

@[simp] theorem realize_vfSubTerm (ρ : ∀ s, V s → vfCarrier v s)
    (t₁ t₂ : MSTerm vfLanguage V .vf) :
    (vfSubTerm t₁ t₂).realize ρ = t₁.realize ρ - t₂.realize ρ := by
  change t₁.realize ρ + -(t₂.realize ρ) = t₁.realize ρ - t₂.realize ρ
  rw [sub_eq_add_neg]

@[simp] theorem realize_vfMulTerm (ρ : ∀ s, V s → vfCarrier v s)
    (t₁ t₂ : MSTerm vfLanguage V .vf) :
    (vfMulTerm t₁ t₂).realize ρ = t₁.realize ρ * t₂.realize ρ := rfl

@[simp] theorem realize_valZeroTerm (ρ : ∀ s, V s → vfCarrier v s) :
    (valZeroTerm (V := V)).realize ρ = (0 : Γ₀) := rfl

@[simp] theorem realize_valOneTerm (ρ : ∀ s, V s → vfCarrier v s) :
    (valOneTerm (V := V)).realize ρ = (1 : Γ₀) := rfl

@[simp] theorem realize_valMulTerm (ρ : ∀ s, V s → vfCarrier v s)
    (t₁ t₂ : MSTerm vfLanguage V .val) :
    (valMulTerm t₁ t₂).realize ρ = t₁.realize ρ * t₂.realize ρ := rfl

@[simp] theorem realize_vfValTerm (ρ : ∀ s, V s → vfCarrier v s)
    (t : MSTerm vfLanguage V .vf) :
    (vfValTerm t).realize ρ = v (t.realize ρ) := rfl

@[simp] theorem realize_vfResTerm (ρ : ∀ s, V s → vfCarrier v s)
    (t : MSTerm vfLanguage V .vf) :
    (vfResTerm t).realize ρ = totalRes v (t.realize ρ) := rfl

@[simp] theorem realize_valLeFormula {bs : List VFSort}
    (t₁ t₂ : MSTerm vfLanguage (fun s => V s ⊕ BVar bs s) .val)
    (ρ : ∀ s, V s → vfCarrier v s) (xs : Tuple (vfCarrier v) bs) :
    (valLeFormula t₁ t₂).Realize ρ xs ↔
      t₁.realize (fun s => Sum.elim (ρ s) (fun i => xs i)) ≤
        t₂.realize (fun s => Sum.elim (ρ s) (fun i => xs i)) := Iff.rfl

@[simp] theorem realize_valLtFormula {bs : List VFSort}
    (t₁ t₂ : MSTerm vfLanguage (fun s => V s ⊕ BVar bs s) .val)
    (ρ : ∀ s, V s → vfCarrier v s) (xs : Tuple (vfCarrier v) bs) :
    (valLtFormula t₁ t₂).Realize ρ xs ↔
      t₁.realize (fun s => Sum.elim (ρ s) (fun i => xs i)) <
        t₂.realize (fun s => Sum.elim (ρ s) (fun i => xs i)) := by
  simp only [valLtFormula, MSBoundedFormula.realize_and, MSBoundedFormula.realize_not,
    realize_valLeFormula, MSBoundedFormula.Realize]
  exact lt_iff_le_and_ne.symm

end VFTerms

section VFDefinability

variable {K : Type u} [Field K] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)

/-- The valuation map `v : K → Γ₀` is `∅`-definable in `vfLanguage`. -/
theorem vf_definable_valFun :
    MSDefinableFun vfLanguage (M := vfCarrier v) SortedSet.empty [.vf] [.val]
      (fun x => Tuple.cons (v x.head) Tuple.nil) := by
  let A0 : SortedSet (vfCarrier v) := SortedSet.empty
  let φ : MSFormula vfLanguage (fun s => A0 s ⊕ BVar ([.vf] ++ [.val]) s) :=
    .equal
      (vfValTerm (.var (Sum.inl (Sum.inr (BVar.inl .head)))))
      (.var (Sum.inl (Sum.inr (BVar.inr .head))))
  refine ⟨φ, fun z => ?_⟩
  change Tuple.cons (v z.fst.head) Tuple.nil = z.snd ↔
    v (z (BVar.inl .head)) = z (BVar.inr .head)
  constructor
  · intro h
    exact congrFun (congrFun h .val) .head
  · intro h
    funext s i
    cases i with
    | head => exact h
    | tail j => nomatch j

/-- The totalized residue map `totalRes v : K → k` is `∅`-definable in `vfLanguage`. -/
theorem vf_definable_totalRes :
    MSDefinableFun vfLanguage (M := vfCarrier v) SortedSet.empty [.vf] [.res]
      (fun x => Tuple.cons (totalRes v x.head) Tuple.nil) := by
  let A0 : SortedSet (vfCarrier v) := SortedSet.empty
  let φ : MSFormula vfLanguage (fun s => A0 s ⊕ BVar ([.vf] ++ [.res]) s) :=
    .equal
      (vfResTerm (.var (Sum.inl (Sum.inr (BVar.inl .head)))))
      (.var (Sum.inl (Sum.inr (BVar.inr .head))))
  refine ⟨φ, fun z => ?_⟩
  change Tuple.cons (M := vfCarrier v) (s := .res) (totalRes v z.fst.head) Tuple.nil = z.snd ↔
    totalRes v (z (BVar.inl .head)) = z (BVar.inr .head)
  constructor
  · intro h
    exact congrFun (congrFun h .res) .head
  · intro h
    funext s i
    cases i with
    | head => exact h
    | tail j => nomatch j

/-- The valuation ring `𝒪 = { x : K | v x ≤ 1 }` is `∅`-definable in `vfLanguage`. -/
theorem vf_definable_valRing :
    MSDefinable vfLanguage (M := vfCarrier v) SortedSet.empty [.vf]
      { x | x.head ∈ ValRing v } := by
  let A0 : SortedSet (vfCarrier v) := SortedSet.empty
  let φ : MSFormula vfLanguage (fun s => A0 s ⊕ BVar [.vf] s) :=
    valLeFormula (vfValTerm (.var (Sum.inl (Sum.inr .head)))) valOneTerm
  refine ⟨φ, fun x => ?_⟩
  rfl

/-- The maximal ideal `𝔪 = { x : K | v x < 1 }` is `∅`-definable in `vfLanguage`. -/
theorem vf_definable_maxIdeal :
    MSDefinable vfLanguage (M := vfCarrier v) SortedSet.empty [.vf]
      { x | v x.head < 1 } := by
  let A0 : SortedSet (vfCarrier v) := SortedSet.empty
  let φ : MSFormula vfLanguage (fun s => A0 s ⊕ BVar [.vf] s) :=
    valLtFormula (vfValTerm (.var (Sum.inl (Sum.inr .head)))) valOneTerm
  refine ⟨φ, fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, MSFormula.Realize, φ, realize_valLtFormula,
    realize_vfValTerm, realize_valOneTerm, MSTerm.realize_var]
  rfl

/-- The valuation unit group `𝒪ˣ = { x : K | v x = 1 }` is `∅`-definable in `vfLanguage`. -/
theorem vf_definable_unitGroup :
    MSDefinable vfLanguage (M := vfCarrier v) SortedSet.empty [.vf]
      { x | v x.head = 1 } := by
  let A0 : SortedSet (vfCarrier v) := SortedSet.empty
  let φ : MSFormula vfLanguage (fun s => A0 s ⊕ BVar [.vf] s) :=
    .equal (vfValTerm (.var (Sum.inl (Sum.inr .head)))) valOneTerm
  refine ⟨φ, fun x => ?_⟩
  rfl

/-- The principal unit group `1 + 𝔪 = { x : K | v (x - 1) < 1 }` is `∅`-definable in
`vfLanguage`. -/
theorem vf_definable_principalUnits :
    MSDefinable vfLanguage (M := vfCarrier v) SortedSet.empty [.vf]
      { x | v (x.head - 1) < 1 } := by
  let A0 : SortedSet (vfCarrier v) := SortedSet.empty
  let φ : MSFormula vfLanguage (fun s => A0 s ⊕ BVar [.vf] s) :=
    valLtFormula
      (vfValTerm (vfSubTerm (.var (Sum.inl (Sum.inr .head))) vfOneTerm))
      valOneTerm
  refine ⟨φ, fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, MSFormula.Realize, φ, realize_valLtFormula,
    realize_vfValTerm, realize_vfSubTerm, realize_vfOneTerm, realize_valOneTerm,
    MSTerm.realize_var]
  rfl

/-- The uniform closed ball membership relation `x ∈ ClosedBall v a γ` is `∅`-definable on
`[.vf, .vf, .val]`. -/
theorem vf_definable_closedBall_rel :
    MSDefinable vfLanguage (M := vfCarrier v) SortedSet.empty [.vf, .vf, .val]
      { p | p .head ∈ ClosedBall v (p (.tail .head)) (p (.tail (.tail .head))) } := by
  let A0 : SortedSet (vfCarrier v) := SortedSet.empty
  let φ : MSFormula vfLanguage (fun s => A0 s ⊕ BVar [.vf, .vf, .val] s) :=
    valLeFormula
      (vfValTerm (vfSubTerm
        (.var (Sum.inl (Sum.inr .head)))
        (.var (Sum.inl (Sum.inr (.tail .head))))))
      (.var (Sum.inl (Sum.inr (.tail (.tail .head)))))
  refine ⟨φ, fun p => ?_⟩
  simp only [Set.mem_ofPred_eq, mem_closedBall_iff, MSFormula.Realize, φ, realize_valLeFormula,
    realize_vfValTerm, realize_vfSubTerm, MSTerm.realize_var]
  rfl

/-- The uniform open ball membership relation `x ∈ OpenBall v a γ` is `∅`-definable on
`[.vf, .vf, .val]`. -/
theorem vf_definable_openBall_rel :
    MSDefinable vfLanguage (M := vfCarrier v) SortedSet.empty [.vf, .vf, .val]
      { p | p .head ∈ OpenBall v (p (.tail .head)) (p (.tail (.tail .head))) } := by
  let A0 : SortedSet (vfCarrier v) := SortedSet.empty
  let φ : MSFormula vfLanguage (fun s => A0 s ⊕ BVar [.vf, .vf, .val] s) :=
    valLtFormula
      (vfValTerm (vfSubTerm
        (.var (Sum.inl (Sum.inr .head)))
        (.var (Sum.inl (Sum.inr (.tail .head))))))
      (.var (Sum.inl (Sum.inr (.tail (.tail .head)))))
  refine ⟨φ, fun p => ?_⟩
  simp only [Set.mem_ofPred_eq, mem_openBall_iff, MSFormula.Realize, φ, realize_valLtFormula,
    realize_vfValTerm, realize_vfSubTerm, MSTerm.realize_var]
  rfl

/-- Every closed ball `ClosedBall v a γ` with center `a ∈ A .vf` and radius `γ ∈ A .val` is
`A`-definable in `vfLanguage`. -/
theorem vf_definable_closedBall {A : SortedSet (vfCarrier v)}
    {a : K} (ha : a ∈ A .vf) {γ : Γ₀} (hγ : γ ∈ A .val) :
    MSDefinable vfLanguage (M := vfCarrier v) A [.vf]
      { x | x.head ∈ ClosedBall v a γ } := by
  let φ : MSFormula vfLanguage (fun s => A s ⊕ BVar [.vf] s) :=
    valLeFormula
      (vfValTerm (vfSubTerm
        (.var (Sum.inl (Sum.inr .head)))
        (.var (Sum.inl (Sum.inl ⟨a, ha⟩)))))
      (.var (Sum.inl (Sum.inl ⟨γ, hγ⟩)))
  refine ⟨φ, fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, mem_closedBall_iff, MSFormula.Realize, φ, realize_valLeFormula,
    realize_vfValTerm, realize_vfSubTerm, MSTerm.realize_var]
  rfl

/-- Every open ball `OpenBall v a γ` with center `a ∈ A .vf` and radius `γ ∈ A .val` is
`A`-definable in `vfLanguage`. -/
theorem vf_definable_openBall {A : SortedSet (vfCarrier v)}
    {a : K} (ha : a ∈ A .vf) {γ : Γ₀} (hγ : γ ∈ A .val) :
    MSDefinable vfLanguage (M := vfCarrier v) A [.vf]
      { x | x.head ∈ OpenBall v a γ } := by
  let φ : MSFormula vfLanguage (fun s => A s ⊕ BVar [.vf] s) :=
    valLtFormula
      (vfValTerm (vfSubTerm
        (.var (Sum.inl (Sum.inr .head)))
        (.var (Sum.inl (Sum.inl ⟨a, ha⟩)))))
      (.var (Sum.inl (Sum.inl ⟨γ, hγ⟩)))
  refine ⟨φ, fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, mem_openBall_iff, MSFormula.Realize, φ, realize_valLtFormula,
    realize_vfValTerm, realize_vfSubTerm, MSTerm.realize_var]
  rfl

end VFDefinability

section VFAutomorphisms

variable {K : Type u} [Field K] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
variable {v : Valuation K Γ₀}

theorem vfAut_map_zero (σ : MSAut vfLanguage (vfCarrier v)) :
    σ.toEquiv .vf 0 = 0 := by
  have h := σ.map_fun' .vfZero Tuple.nil
  simp only [Tuple.map_nil] at h
  exact h

theorem vfAut_map_one (σ : MSAut vfLanguage (vfCarrier v)) :
    σ.toEquiv .vf 1 = 1 := by
  have h := σ.map_fun' .vfOne Tuple.nil
  simp only [Tuple.map_nil] at h
  exact h

theorem vfAut_map_add (σ : MSAut vfLanguage (vfCarrier v)) (x y : K) :
    σ.toEquiv .vf (x + y) = σ.toEquiv .vf x + σ.toEquiv .vf y := by
  have h := σ.map_fun' .vfAdd (Tuple.cons x (Tuple.cons y Tuple.nil))
  simp only [Tuple.map_cons, Tuple.map_nil] at h
  exact h

theorem vfAut_map_neg (σ : MSAut vfLanguage (vfCarrier v)) (x : K) :
    σ.toEquiv .vf (-x) = -(σ.toEquiv .vf x) := by
  have h := σ.map_fun' .vfNeg (Tuple.cons x Tuple.nil)
  simp only [Tuple.map_cons, Tuple.map_nil] at h
  exact h

theorem vfAut_map_sub (σ : MSAut vfLanguage (vfCarrier v)) (x y : K) :
    σ.toEquiv .vf (x - y) = σ.toEquiv .vf x - σ.toEquiv .vf y := by
  rw [sub_eq_add_neg, vfAut_map_add, vfAut_map_neg, ← sub_eq_add_neg]

theorem vfAut_map_mul (σ : MSAut vfLanguage (vfCarrier v)) (x y : K) :
    σ.toEquiv .vf (x * y) = σ.toEquiv .vf x * σ.toEquiv .vf y := by
  have h := σ.map_fun' .vfMul (Tuple.cons x (Tuple.cons y Tuple.nil))
  simp only [Tuple.map_cons, Tuple.map_nil] at h
  exact h

theorem vfAut_map_val (σ : MSAut vfLanguage (vfCarrier v)) (x : K) :
    σ.toEquiv .val (v x) = v (σ.toEquiv .vf x) := by
  have h := σ.map_fun' .val (Tuple.cons x Tuple.nil)
  simp only [Tuple.map_cons, Tuple.map_nil] at h
  exact h

theorem vfAut_map_valOne (σ : MSAut vfLanguage (vfCarrier v)) :
    σ.toEquiv .val 1 = 1 := by
  have h := σ.map_fun' .valOne Tuple.nil
  simp only [Tuple.map_nil] at h
  exact h

theorem vfAut_map_totalRes (σ : MSAut vfLanguage (vfCarrier v)) (x : K) :
    σ.toEquiv .res (totalRes v x) = totalRes v (σ.toEquiv .vf x) := by
  have h := σ.map_fun' .res (Tuple.cons x Tuple.nil)
  simp only [Tuple.map_cons, Tuple.map_nil] at h
  exact h

theorem vfAut_map_valLe_iff (σ : MSAut vfLanguage (vfCarrier v)) (γ δ : Γ₀) :
    σ.toEquiv .val γ ≤ σ.toEquiv .val δ ↔ γ ≤ δ := by
  have h := σ.map_rel' .valLe (Tuple.cons γ (Tuple.cons δ Tuple.nil))
  simp only [Tuple.map_cons, Tuple.map_nil] at h
  exact h

theorem vfAut_map_valLt_iff (σ : MSAut vfLanguage (vfCarrier v)) (γ δ : Γ₀) :
    σ.toEquiv .val γ < σ.toEquiv .val δ ↔ γ < δ := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, vfAut_map_valLe_iff, (σ.toEquiv .val).injective.ne_iff]

theorem vfAut_mem_valRing_iff (σ : MSAut vfLanguage (vfCarrier v)) (x : K) :
    σ.toEquiv .vf x ∈ ValRing v ↔ x ∈ ValRing v := by
  rw [mem_valRing_iff, mem_valRing_iff, ← vfAut_map_val]
  conv_lhs => rw [← vfAut_map_valOne σ]
  exact vfAut_map_valLe_iff σ (v x) 1

theorem vfAut_mem_maxIdeal_iff (σ : MSAut vfLanguage (vfCarrier v)) (x : K) :
    v (σ.toEquiv .vf x) < 1 ↔ v x < 1 := by
  rw [← vfAut_map_val]
  conv_lhs => rw [← vfAut_map_valOne σ]
  exact vfAut_map_valLt_iff σ (v x) 1

/-- Automorphism equivariance of closed valuative balls. -/
theorem vfAut_mem_closedBall_iff (σ : MSAut vfLanguage (vfCarrier v)) (x a : K) (γ : Γ₀) :
    σ.toEquiv .vf x ∈ ClosedBall v (σ.toEquiv .vf a) (σ.toEquiv .val γ) ↔
      x ∈ ClosedBall v a γ := by
  simp only [mem_closedBall_iff]
  rw [← vfAut_map_sub, ← vfAut_map_val, vfAut_map_valLe_iff]

/-- Automorphism equivariance of open valuative balls. -/
theorem vfAut_mem_openBall_iff (σ : MSAut vfLanguage (vfCarrier v)) (x a : K) (γ : Γ₀) :
    σ.toEquiv .vf x ∈ OpenBall v (σ.toEquiv .vf a) (σ.toEquiv .val γ) ↔
      x ∈ OpenBall v a γ := by
  simp only [mem_openBall_iff]
  rw [← vfAut_map_sub, ← vfAut_map_val, vfAut_map_valLt_iff]

theorem vfAut_image_closedBall (σ : MSAut vfLanguage (vfCarrier v)) (a : K) (γ : Γ₀) :
    σ.toEquiv .vf '' ClosedBall v a γ = ClosedBall v (σ.toEquiv .vf a) (σ.toEquiv .val γ) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (vfAut_mem_closedBall_iff σ x a γ).mpr hx
  · intro hy
    refine ⟨(σ.toEquiv .vf).symm y, ?_, (σ.toEquiv .vf).apply_symm_apply y⟩
    rw [← vfAut_mem_closedBall_iff σ, (σ.toEquiv .vf).apply_symm_apply]
    exact hy

theorem vfAut_image_openBall (σ : MSAut vfLanguage (vfCarrier v)) (a : K) (γ : Γ₀) :
    σ.toEquiv .vf '' OpenBall v a γ = OpenBall v (σ.toEquiv .vf a) (σ.toEquiv .val γ) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (vfAut_mem_openBall_iff σ x a γ).mpr hx
  · intro hy
    refine ⟨(σ.toEquiv .vf).symm y, ?_, (σ.toEquiv .vf).apply_symm_apply y⟩
    rw [← vfAut_mem_openBall_iff σ, (σ.toEquiv .vf).apply_symm_apply]
    exact hy

end VFAutomorphisms

end VFLanguage

end MVLean.Algebra.ValuedFields
