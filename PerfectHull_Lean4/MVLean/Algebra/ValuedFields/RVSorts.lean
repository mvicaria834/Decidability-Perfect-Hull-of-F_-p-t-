/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import MVLean.Algebra.ValuedFields.Basic
import MVLean.ModelTheory.Imaginaries.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Leading-Term Structure $\mathrm{RV}$ and the Fundamental Exact Sequence

This file formalizes the leading-term group $\mathrm{RV} = K^\times / (1 + \mathfrak{m})$ and
$\mathrm{RV}_0 = \mathrm{RV} \cup \{0\}$ of a valued field $(K, v)$, together with its fundamental
short exact sequence and its model-theoretic sort expansion `vfRVLanguage` via
`MSLanguage.addQuotientSorts`.

These structures are central to Mariana Vicaría's work on:
* Residue field domination (`arXiv:2202.07060`, `arXiv:2402.07891`),
* Elimination of imaginaries in equicharacteristic-zero Henselian valued fields
  (`arXiv:2311.00657`).

## Main Definitions

* `principalUnits v`: The principal unit subgroup $1 + \mathfrak{m} \le K^\times$.
* `RV v`: The leading-term abelian group $K^\times / (1 + \mathfrak{m})$.
* `RV0 v`: The leading-term monoid with zero $\mathrm{RV}_0 = \mathrm{WithZero}(\mathrm{RV}\,v)$.
* `rvMk v : Kˣ →* RV v` and `rv0Map v : K →*₀ RV0 v`: Canonical projections.
* `rvOfResUnits v : (ResField v)ˣ →* RV v`: The canonical embedding $\iota : k^\times \hookrightarrow \mathrm{RV}$.
* `valOfRV v : RV v →* ValGroup Γ₀`: The valuation homomorphism $v_{\mathrm{rv}} : \mathrm{RV} \to \Gamma$.
* `rv0DefEquivRel v`: The $\emptyset$-definable equivalence relation on $K$ whose quotient is $\mathrm{RV}_0$.
* `vfRVLanguage`, `vfRVCarrier v`: The expansion of `vfLanguage` by the $\mathrm{RV}_0$ sort.

## Main Results

* `principalUnits_normal`: $1 + \mathfrak{m}$ is a normal subgroup of $K^\times$.
* `rvOfResUnits_injective`: $\iota : k^\times \to \mathrm{RV}$ is injective.
* `valOfRV_surjective`: $v_{\mathrm{rv}} : \mathrm{RV} \to \Gamma$ is surjective (whenever $v$ is surjective).
* `range_rvOfResUnits_eq_ker_valOfRV`: Exactness at $\mathrm{RV}$:
  $\mathrm{range}(\iota) = \ker(v_{\mathrm{rv}})$, establishing the short exact sequence
  $1 \to k^\times \xrightarrow{\iota} \mathrm{RV} \xrightarrow{v_{\mathrm{rv}}} \Gamma \to 1$.
* `rv0ImaginaryEquiv`: Canonical bijection between the imaginary sort `(rv0DefEquivRel v).Imaginary`
  and `RV0 v`.
* `eliminates_rv0_in_vfRVLanguage`: $\mathrm{RV}_0$ is eliminated in `vfRVLanguage`.
-/

namespace MVLean.Algebra.ValuedFields

open MVLean.ModelTheory

universe u v

section RVAlgebra

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)

/-- The principal unit group $1 + \mathfrak{m} = \{x \in K^\times \mid v(x - 1) < 1\}$ as a
subgroup of $K^\times$. -/
abbrev principalUnits : Subgroup Kˣ :=
  (ValRing v).principalUnitGroup

theorem mem_principalUnits_iff (x : Kˣ) :
    x ∈ principalUnits v ↔ v ((x : K) - 1) < 1 := by
  change (ValRing v).valuation ((x : K) - 1) < 1 ↔ v ((x : K) - 1) < 1
  have heq := (Valuation.isEquiv_valuation_valuationSubring v).symm
  simpa using heq.lt_iff_lt (x := (x : K) - 1) (y := 1)

/-- `1 + 𝔪` is a normal subgroup of `Kˣ`. -/
theorem principalUnits_normal : (principalUnits v).Normal :=
  inferInstance

theorem principalUnits_le_unitGroup : principalUnits v ≤ (ValRing v).unitGroup :=
  (ValRing v).principal_units_le_units

theorem val_eq_one_of_mem_principalUnits {x : Kˣ} (hx : x ∈ principalUnits v) :
    v (x : K) = 1 :=
  (mem_unitGroup_iff v x).mp (principalUnits_le_unitGroup v hx)

/-- The leading-term abelian group $\mathrm{RV} = K^\times / (1 + \mathfrak{m})$. -/
abbrev RV := Kˣ ⧸ principalUnits v

/-- The leading-term monoid with zero $\mathrm{RV}_0 = \mathrm{RV} \cup \{0\}$. -/
abbrev RV0 := WithZero (RV v)

/-- The canonical projection $\mathrm{rv} : K^\times \to \mathrm{RV}$. -/
def rvMk : Kˣ →* RV v :=
  QuotientGroup.mk' (principalUnits v)

theorem rvMk_surjective : Function.Surjective (rvMk v) :=
  QuotientGroup.mk'_surjective (principalUnits v)

/-- Characterization of equality in `RV`: `rv(x) = rv(y) ↔ v(x - y) < v(y)`. -/
theorem rvMk_eq_iff (x y : Kˣ) :
    rvMk v x = rvMk v y ↔ v ((x : K) - (y : K)) < v (y : K) := by
  change (QuotientGroup.mk x : RV v) = QuotientGroup.mk y ↔ _
  rw [QuotientGroup.eq, mem_principalUnits_iff]
  have hy0 : (y : K) ≠ 0 := y.ne_zero
  have hvy : 0 < v (y : K) := zero_lt_iff.mpr (v.ne_zero_iff.mpr hy0)
  have hcalc' : ((x * y⁻¹ : Kˣ) : K) - 1 = ((x : K) - (y : K)) / (y : K) := by
    push_cast
    field_simp [hy0]
  constructor
  · intro h
    have hinv : (x⁻¹ * y)⁻¹ ∈ principalUnits v :=
      (principalUnits v).inv_mem ((mem_principalUnits_iff v _).mpr h)
    have hxy : y⁻¹ * x ∈ principalUnits v := by simpa [mul_inv_rev] using hinv
    have hxy' : x * y⁻¹ ∈ principalUnits v := by rwa [mul_comm] at hxy
    have hlt := (mem_principalUnits_iff v _).mp hxy'
    rw [hcalc', map_div₀, div_lt_one₀ hvy] at hlt
    exact hlt
  · intro hlt
    have hlt' : v (((x * y⁻¹ : Kˣ) : K) - 1) < 1 := by
      rw [hcalc', map_div₀, div_lt_one₀ hvy]
      exact hlt
    have hxy : x * y⁻¹ ∈ principalUnits v := (mem_principalUnits_iff v _).mpr hlt'
    have hinv : (x * y⁻¹)⁻¹ ∈ principalUnits v := (principalUnits v).inv_mem hxy
    have hyx : x⁻¹ * y ∈ principalUnits v := by
      simpa [mul_inv_rev, mul_comm] using hinv
    exact (mem_principalUnits_iff v _).mp hyx

theorem rvMk_eq_iff_lt_left (x y : Kˣ) :
    rvMk v x = rvMk v y ↔ v ((x : K) - (y : K)) < v (x : K) := by
  rw [eq_comm, rvMk_eq_iff, ← neg_sub, v.map_neg]

/-- The canonical projection $\mathrm{rv}_0 : K \to \mathrm{RV}_0$ as a `MonoidWithZeroHom`. -/
noncomputable def rv0Map : K →*₀ RV0 v where
  toFun x := open Classical in if h : x = 0 then 0 else (rvMk v (Units.mk0 x h) : RV0 v)
  map_zero' := by simp
  map_one' := by
    classical
    simp only [one_ne_zero, ↓reduceDIte]
    have h1 : Units.mk0 (1 : K) one_ne_zero = 1 := by ext; rfl
    rw [h1, map_one]
    rfl
  map_mul' x y := by
    classical
    by_cases hx : x = 0
    · simp only [hx, zero_mul, ↓reduceDIte]
      by_cases hy : y = 0 <;> simp [hy] <;> rfl
    · by_cases hy : y = 0
      · simp only [hx, hy, mul_zero, ↓reduceDIte]
        rfl
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [hx, hy, hxy, ↓reduceDIte]
        have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := by
          ext; rfl
        rw [hu, map_mul]
        rfl

theorem rv0Map_of_ne_zero {x : K} (hx : x ≠ 0) :
    rv0Map v x = (rvMk v (Units.mk0 x hx) : RV0 v) := by
  classical
  simp [rv0Map, hx]

theorem rv0Map_eq_zero_iff (x : K) : rv0Map v x = 0 ↔ x = 0 := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  · simp [rv0Map_of_ne_zero v hx, hx]

theorem rv0Map_surjective : Function.Surjective (rv0Map v) := by
  intro r
  cases r with
  | none => exact ⟨0, map_zero _⟩
  | some q =>
    obtain ⟨u, rfl⟩ := rvMk_surjective v q
    refine ⟨(u : K), ?_⟩
    rw [rv0Map_of_ne_zero v u.ne_zero]
    have hu : Units.mk0 (u : K) u.ne_zero = u := by ext; rfl
    rw [hu]
    rfl

/-- Characterization of the kernel equivalence relation of `rv0Map v` on `K`:
`rv₀(x) = rv₀(y) ↔ (x = 0 ∧ y = 0) ∨ v(x - y) < v(x)`. -/
theorem rv0Map_eq_iff (x y : K) :
    rv0Map v x = rv0Map v y ↔ (x = 0 ∧ y = 0) ∨ v (x - y) < v x := by
  by_cases hx : x = 0
  · subst hx
    constructor
    · intro h
      rw [map_zero, eq_comm, rv0Map_eq_zero_iff] at h
      exact Or.inl ⟨rfl, h⟩
    · rintro (⟨_, rfl⟩ | hlt)
      · rfl
      · simp only [map_zero] at hlt
        exact absurd hlt (not_lt_of_ge zero_le)
  · by_cases hy : y = 0
    · subst hy
      constructor
      · intro h
        rw [map_zero, rv0Map_eq_zero_iff] at h
        exact absurd h hx
      · rintro (⟨h, _⟩ | hlt)
        · exact absurd h hx
        · simp only [sub_zero] at hlt
          exact absurd hlt (lt_irrefl _)
    · rw [rv0Map_of_ne_zero v hx, rv0Map_of_ne_zero v hy]
      have hcoe : ((rvMk v (Units.mk0 x hx) : RV v) : RV0 v) =
          ((rvMk v (Units.mk0 y hy) : RV v) : RV0 v) ↔
          rvMk v (Units.mk0 x hx) = rvMk v (Units.mk0 y hy) :=
        WithZero.coe_inj
      rw [hcoe, rvMk_eq_iff_lt_left]
      simp [hx]

section ShortExactSequence

/-- The valuation map on units `Kˣ →* Γ₀ˣ`. -/
def valUnitsHom : Kˣ →* ValGroup Γ₀ :=
  Units.map v.toMonoidWithZeroHom.toMonoidHom

@[simp]
theorem coe_valUnitsHom (x : Kˣ) : (valUnitsHom v x : Γ₀) = v (x : K) := rfl

/-- The valuation homomorphism $v_{\mathrm{rv}} : \mathrm{RV} \to \Gamma = \Gamma_0^\times$. -/
def valOfRV : RV v →* ValGroup Γ₀ :=
  QuotientGroup.lift (principalUnits v) (valUnitsHom v) fun x hx => by
    ext
    exact val_eq_one_of_mem_principalUnits v hx

@[simp]
theorem valOfRV_mk (x : Kˣ) : valOfRV v (rvMk v x) = valUnitsHom v x := rfl

@[simp]
theorem coe_valOfRV_mk (x : Kˣ) : (valOfRV v (rvMk v x) : Γ₀) = v (x : K) := rfl

/-- `v_rv : RV →* Γ` is surjective whenever every unit of `Γ₀` is in the image of `v`. -/
theorem valOfRV_surjective_of_units (hv : ∀ γ : ValGroup Γ₀, ∃ x : K, v x = γ) :
    Function.Surjective (valOfRV v) := by
  intro γ
  obtain ⟨x, hx⟩ := hv γ
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, v.map_zero] at hx
    exact γ.ne_zero hx.symm
  refine ⟨rvMk v (Units.mk0 x hx0), ?_⟩
  ext
  simpa using hx

/-- `v_rv : RV →* Γ` is surjective whenever `v : K → Γ₀` is surjective. -/
theorem valOfRV_surjective (hv : Function.Surjective v) :
    Function.Surjective (valOfRV v) :=
  valOfRV_surjective_of_units v fun γ => hv (γ : Γ₀)

/-- Helper homomorphism from `(ValRing v).unitGroup / (1 + 𝔪)` into `RV v`. -/
private noncomputable def unitQuotToRV :
    (ValRing v).unitGroup ⧸ (principalUnits v).comap (ValRing v).unitGroup.subtype →* RV v :=
  QuotientGroup.lift _ ((rvMk v).comp (ValRing v).unitGroup.subtype) fun x hx => by
    change rvMk v (x : Kˣ) = 1
    exact (QuotientGroup.eq_one_iff (x : Kˣ)).mpr hx

private theorem unitQuotToRV_injective : Function.Injective (unitQuotToRV v) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  refine QuotientGroup.induction_on q (fun x hx => ?_) hq
  change rvMk v (x : Kˣ) = 1 at hx
  rw [rvMk, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
  exact (QuotientGroup.eq_one_iff x).mpr hx

/-- The canonical embedding $\iota : k^\times \hookrightarrow \mathrm{RV}$ of the residue field
unit group into $\mathrm{RV}$. -/
noncomputable def rvOfResUnits : (ResField v)ˣ →* RV v :=
  (unitQuotToRV v).comp (ValRing v).unitsModPrincipalUnitsEquivResidueFieldUnits.symm.toMonoidHom

/-- **Injectivity of $\iota : k^\times \hookrightarrow \mathrm{RV}$.** -/
theorem rvOfResUnits_injective : Function.Injective (rvOfResUnits v) :=
  (unitQuotToRV_injective v).comp
    (ValRing v).unitsModPrincipalUnitsEquivResidueFieldUnits.symm.injective

/-- Explicit formula for `rvOfResUnits` on the residue of a valuation ring unit. -/
theorem rvOfResUnits_apply_residue (a : (ValRing v).unitGroup) :
    rvOfResUnits v ((ValRing v).unitGroupToResidueFieldUnits a) = rvMk v (a : Kˣ) := by
  unfold rvOfResUnits
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply]
  have h1 : (ValRing v).unitGroupToResidueFieldUnits a =
      (ValRing v).unitsModPrincipalUnitsEquivResidueFieldUnits (QuotientGroup.mk a) := rfl
  rw [h1, MulEquiv.symm_apply_apply]
  rfl

/-- Explicit formula for `rvOfResUnits` on a unit `u : (ValRing v)ˣ`. -/
theorem rvOfResUnits_map_res (u : (ValRing v)ˣ) :
    rvOfResUnits v (Units.map (resMap v).toMonoidHom u) =
      rvMk v (Units.map (ValRing v).subtype.toMonoidHom u) := by
  let a : (ValRing v).unitGroup := (ValRing v).unitGroupMulEquiv.symm u
  have ha : (ValRing v).unitGroupToResidueFieldUnits a = Units.map (resMap v).toMonoidHom u := by
    apply Units.ext
    simp [a, ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, resMap, IsLocalRing.residue]
    rfl
  rw [← ha, rvOfResUnits_apply_residue]
  rfl

/-- Composition `v_rv ∘ ι = 1`. -/
theorem valOfRV_comp_rvOfResUnits :
    (valOfRV v).comp (rvOfResUnits v) = 1 := by
  ext c
  obtain ⟨a, rfl⟩ := (ValRing v).surjective_unitGroupToResidueFieldUnits c
  simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.one_apply,
    rvOfResUnits_apply_residue, coe_valOfRV_mk, Units.val_one]
  exact (mem_unitGroup_iff v (a : Kˣ)).mp a.2

@[simp]
theorem valOfRV_rvOfResUnits (c : (ResField v)ˣ) :
    valOfRV v (rvOfResUnits v c) = 1 :=
  DFunLike.congr_fun (valOfRV_comp_rvOfResUnits v) c

/-- **Exactness of the fundamental short exact sequence at $\mathrm{RV}$:**
$\mathrm{range}(\iota : k^\times \hookrightarrow \mathrm{RV}) = \ker(v_{\mathrm{rv}} : \mathrm{RV} \to \Gamma)$. -/
theorem range_rvOfResUnits_eq_ker_valOfRV :
    (rvOfResUnits v).range = (valOfRV v).ker := by
  ext q
  simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨c, rfl⟩
    exact valOfRV_rvOfResUnits v c
  · intro hq
    obtain ⟨x, rfl⟩ := rvMk_surjective v q
    have hvx : v (x : K) = 1 := by
      have h := congrArg (fun u : ValGroup Γ₀ => (u : Γ₀)) hq
      simpa using h
    have hxmem : x ∈ (ValRing v).unitGroup := (mem_unitGroup_iff v x).mpr hvx
    refine ⟨(ValRing v).unitGroupToResidueFieldUnits ⟨x, hxmem⟩, ?_⟩
    exact rvOfResUnits_apply_residue v ⟨x, hxmem⟩

/-- **The Fundamental Short Exact Sequence of $\mathrm{RV}$:**
$1 \longrightarrow k^\times \xrightarrow{\iota} \mathrm{RV} \xrightarrow{v_{\mathrm{rv}}} \Gamma \longrightarrow 1$
(assuming $v$ is surjective onto $\Gamma_0$). -/
theorem rv_short_exact (hv : Function.Surjective v) :
    Function.Injective (rvOfResUnits v) ∧
      Function.Surjective (valOfRV v) ∧
      (rvOfResUnits v).range = (valOfRV v).ker :=
  ⟨rvOfResUnits_injective v, valOfRV_surjective v hv, range_rvOfResUnits_eq_ker_valOfRV v⟩

/-- Valuation extended to $\mathrm{RV}_0 = \mathrm{WithZero}(\mathrm{RV})$ as a `MonoidWithZeroHom`
into $\Gamma_0$. -/
def valOfRV0 : RV0 v →*₀ Γ₀ where
  toFun := WithZero.recZeroCoe 0 (fun q => (valOfRV v q : Γ₀))
  map_zero' := rfl
  map_one' := by
    change (valOfRV v 1 : Γ₀) = 1
    simp
  map_mul' a b := by
    induction a using WithZero.recZeroCoe with
    | zero =>
      change (0 : Γ₀) = 0 * _
      exact (zero_mul _).symm
    | coe p =>
      induction b using WithZero.recZeroCoe with
      | zero =>
        change (0 : Γ₀) = _ * 0
        exact (mul_zero _).symm
      | coe q =>
        change (valOfRV v (p * q) : Γ₀) = (valOfRV v p : Γ₀) * (valOfRV v q : Γ₀)
        simp

@[simp]
theorem valOfRV0_rv0Map (x : K) : valOfRV0 v (rv0Map v x) = v x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [rv0Map_of_ne_zero v hx]
    exact coe_valOfRV_mk v (Units.mk0 x hx)

end ShortExactSequence

end RVAlgebra

section RVSortExpansion

variable {K : Type u} [Field K] {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation K Γ₀)

/-- The `∅`-definable equivalence relation on the home sort `VFSort.vf` cutting out `RV₀`:
`x ∼ y ↔ (x = 0 ∧ y = 0) ∨ v(x - y) < v(x)`. -/
def rv0Rel (x y : Tuple (vfCarrier v) [.vf]) : Prop :=
  (x.head = 0 ∧ y.head = 0) ∨ v (x.head - y.head) < v x.head

theorem rv0Rel_iff_rv0Map_eq (x y : Tuple (vfCarrier v) [.vf]) :
    rv0Rel v x y ↔ rv0Map v x.head = rv0Map v y.head :=
  (rv0Map_eq_iff v x.head y.head).symm

/-- `rv0Rel` is `∅`-definable in `vfLanguage`. -/
theorem vf_definable_rv0Rel :
    MSDefinableRel vfLanguage (M := vfCarrier v) SortedSet.empty [.vf] [.vf] (rv0Rel v) := by
  let A0 : SortedSet (vfCarrier v) := SortedSet.empty
  let xTerm : MSTerm vfLanguage (fun s => (A0 s ⊕ BVar ([.vf] ++ [.vf]) s) ⊕ BVar [] s) .vf :=
    .var (Sum.inl (Sum.inr (BVar.inl .head)))
  let yTerm : MSTerm vfLanguage (fun s => (A0 s ⊕ BVar ([.vf] ++ [.vf]) s) ⊕ BVar [] s) .vf :=
    .var (Sum.inl (Sum.inr (BVar.inr .head)))
  let φZero : MSFormula vfLanguage (fun s => A0 s ⊕ BVar ([.vf] ++ [.vf]) s) :=
    (MSBoundedFormula.equal xTerm vfZeroTerm).and (MSBoundedFormula.equal yTerm vfZeroTerm)
  let φLt : MSFormula vfLanguage (fun s => A0 s ⊕ BVar ([.vf] ++ [.vf]) s) :=
    valLtFormula (vfValTerm (vfSubTerm xTerm yTerm)) (vfValTerm xTerm)
  refine ⟨φZero.or φLt, fun z => ?_⟩
  simp only [Set.mem_ofPred_eq, rv0Rel, MSFormula.Realize, MSBoundedFormula.realize_or,
    φZero, φLt, MSBoundedFormula.realize_and, MSBoundedFormula.Realize, realize_valLtFormula,
    realize_vfValTerm, realize_vfSubTerm, realize_vfZeroTerm, MSTerm.realize_var, xTerm, yTerm]
  rfl

/-- `rv0Rel` packaged as a `DefEquivRel` in `vfLanguage`. -/
def rv0DefEquivRel : DefEquivRel vfLanguage (vfCarrier v) [.vf] where
  setoid :=
    { r := rv0Rel v
      iseqv :=
        { refl := fun x => (rv0Rel_iff_rv0Map_eq v x x).mpr rfl
          symm := fun {x y} h =>
            (rv0Rel_iff_rv0Map_eq v y x).mpr ((rv0Rel_iff_rv0Map_eq v x y).mp h).symm
          trans := fun {x y z} hxy hyz =>
            (rv0Rel_iff_rv0Map_eq v x z).mpr
              (((rv0Rel_iff_rv0Map_eq v x y).mp hxy).trans
                ((rv0Rel_iff_rv0Map_eq v y z).mp hyz)) } }
  definable := vf_definable_rv0Rel v

/-- Canonical bijection between the imaginary sort `(rv0DefEquivRel v).Imaginary` and `RV0 v`. -/
noncomputable def rv0ImaginaryEquiv : (rv0DefEquivRel v).Imaginary ≃ RV0 v :=
  Equiv.ofBijective
    (Quotient.lift (fun x : Tuple (vfCarrier v) [.vf] => rv0Map v x.head) fun x y hxy =>
      (rv0Rel_iff_rv0Map_eq v x y).mp hxy)
    ⟨by
        intro q₁ q₂ hq
        refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy => ?_) hq
        exact Quotient.sound ((rv0Rel_iff_rv0Map_eq v x y).mpr hxy),
      by
        intro r
        obtain ⟨a, rfl⟩ := rv0Map_surjective v r
        exact ⟨(rv0DefEquivRel v).proj (Tuple.cons a Tuple.nil), rfl⟩⟩

/-- The `RV`-sort expansion language $\mathcal{L}_{\mathrm{vf},\mathrm{RV}}$ constructed via
`MSLanguage.addQuotientSorts`. -/
abbrev vfRVLanguage : MSLanguage.{0, 0, 0} (VFSort ⊕ PUnit) :=
  vfLanguage.addQuotientSorts (I := PUnit) (fun _ => [VFSort.vf])

/-- The carrier family of `(K, k, Γ₀, RV₀)` in `vfRVLanguage`. -/
abbrev vfRVCarrier : VFSort ⊕ PUnit → Type u :=
  addQuotientCarrier vfLanguage (vfCarrier v) (fun _ : PUnit => rv0DefEquivRel v)

/-- Canonical equivalence between the added `RV` sort of `vfRVCarrier v` and `RV0 v`. -/
noncomputable def vfRVCarrier_rvEquiv :
    vfRVCarrier v (Sum.inr PUnit.unit) ≃ RV0 v :=
  rv0ImaginaryEquiv v

/-- Every `vfLanguage`-automorphism of `(K, k, Γ₀)` lifts uniquely to a `vfRVLanguage`-automorphism
acting canonically on `RV₀`. -/
noncomputable def liftAutToVFRV (σ : MSAut vfLanguage (vfCarrier v)) :
    MSAut vfRVLanguage (vfRVCarrier v) :=
  liftAutToQuotientSorts vfLanguage (vfCarrier v) (fun _ : PUnit => rv0DefEquivRel v) σ

/-- **Elimination of `RV₀` in `vfRVLanguage`:** the leading-term sort `RV₀` is canonically
eliminated in the quotient-sort expansion `vfRVLanguage`. -/
theorem eliminates_rv0_in_vfRVLanguage :
    ∃ f : Tuple (vfRVCarrier v) [Sum.inl VFSort.vf] →
          Tuple (vfRVCarrier v) [Sum.inr PUnit.unit],
      MSDefinableFun vfRVLanguage SortedSet.empty
        [Sum.inl VFSort.vf] [Sum.inr PUnit.unit] f ∧
      ∀ x y, rv0Map v x.head.down = rv0Map v y.head.down ↔ f x = f y := by
  obtain ⟨f, hf, hiff⟩ :=
    eliminates_added_quotient vfLanguage (vfCarrier v)
      (fun _ : PUnit => rv0DefEquivRel v) PUnit.unit
  refine ⟨f, hf, fun x y => ?_⟩
  rw [← hiff x y]
  exact (rv0Rel_iff_rv0Map_eq v
    (unliftTuple vfLanguage (vfCarrier v) (fun _ => rv0DefEquivRel v) x)
    (unliftTuple vfLanguage (vfCarrier v) (fun _ => rv0DefEquivRel v) y)).symm

end RVSortExpansion

end MVLean.Algebra.ValuedFields
