/-
Copyright (c) 2026 Mariana Vicaría. All rights reserved.
Author: Mariana Vicaría
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Nakayama
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import MVLean.Research.PerfectHullMonograph.ExternalLiterature
import MVLean.Research.PerfectHullMonograph.Section5_NonCovering

/-!
# Tate's Algebraic Residue-Trace Formula (R6) and Schmid–Witt Orthogonality

This module gives a 100% self-contained, zero-`sorry`, zero-custom-axiom formalization in
Lean 4.36.0 + Mathlib4 of:

1. **Tate's Commutator Trace & Lattice Invariance (Tate 1968, *Residues of differentials on curves*,
   Ann. Sci. ÉNS 1, §1)**:
   For commuting endomorphisms `A, B` of a `k`-vector space `V` and commensurable `B`-invariant
   lattices `L₁, L₂ ⊆ V` with projections `π₁, π₂`, the finite-rank commutator trace
   `Tr([A, πᵢ] ∘ B)` on a finite-dimensional window `W / U` is independent of the window `(U, W)`,
   the projection `πᵢ`, and the lattice `Lᵢ`.
2. **Laurent Series Residue = Tate Commutator Trace**:
   For `g, f ∈ k⸨X⸩` with `f ∈ k⟦X⟧`, the Tate commutator trace of `(M_g, M_f)` with respect to the
   power-series lattice `k⟦X⟧` equals `Res_X(g df) = (g * f').coeff (-1)`.
3. **Tate's Trace Formula for Residues `(R6)`**:
   For any finite extension `E = kL⸨s⸩` of `F = k⸨X⸩` (with `t₀ = algebraMap X ∈ s kL⟦s⟧ \ {0}` and
   commensurable `F`-basis lattice),
   `Tr_{kL/k}(Res_s(g · dt₀)) = Res_X(Tr_{E/F}(g))` for every `g ∈ E`.
4. **Cartier Fixed-Point Identity & Schmid–Witt Orthogonality (Serre *Local Fields* Ch. XIV §5)**:
   In characteristic `p`, every logarithmic derivative `ω = h⁻¹ h'` (`h ∈ k⸨X⸩ˣ`) satisfies the
   exact Cartier identity `ω.coeff (p * n + (p - 1)) = (ω.coeff n) ^ p`, whence
   `Res(z^p · h⁻¹ h') = Res(z · h⁻¹ h')^p`, and over any finite field `kL / 𝔽_p`,
   `Tr_{kL/𝔽_p}(Res((z^p - z) · h⁻¹ h')) = 0`.
-/

noncomputable section

namespace MVLean.Research.PerfectHullMonograph.ExternalLit.TateResidue

open HahnSeries
open scoped LaurentSeries PowerSeries BigOperators

universe u v w

/-! ### Part 1: Finite-Dimensional Trace Helpers and Tate's Commutator Trace Invariance -/

section TateLinearAlgebra

variable {k : Type u} [Field k]

/-- If `f : M →ₗ[k] M` vanishes on a submodule `N ≤ M`, then its trace equals the trace of the
induced endomorphism on `M ⧸ N`. -/
theorem trace_eq_trace_quot_of_ker {M : Type v} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] (N : Submodule k M) (f : M →ₗ[k] M)
    (hker : ∀ x ∈ N, f x = 0) :
    LinearMap.trace k M f =
      LinearMap.trace k (M ⧸ N)
        (N.liftQ (N.mkQ ∘ₗ f) (fun x hx => by simp [hker x hx])) := by
  obtain ⟨s, hs⟩ := N.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ N)
  have hf_eq : f = (f ∘ₗ s) ∘ₗ N.mkQ := by
    ext x
    have hx : x - s (N.mkQ x) ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
      have h1 : N.mkQ (s (N.mkQ x)) = N.mkQ x := LinearMap.congr_fun hs (N.mkQ x)
      simpa using sub_eq_zero.mpr h1.symm
    have h0 := hker _ hx
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  have hq_eq : N.liftQ (N.mkQ ∘ₗ f) (fun x hx => by simp [hker x hx]) =
      N.mkQ ∘ₗ (f ∘ₗ s) := by
    apply Submodule.linearMap_qext N
    ext x
    simp only [LinearMap.comp_apply]
    have h1 := LinearMap.congr_fun hf_eq x
    simp only [LinearMap.comp_apply] at h1
    exact congrArg N.mkQ h1
  rw [hq_eq]
  conv_lhs => rw [hf_eq]
  exact LinearMap.trace_comp_comm' N.mkQ (f ∘ₗ s)

/-- If `f : M →ₗ[k] M` maps all of `M` into a submodule `N ≤ M`, then its trace equals the trace
of its restriction to `N`. -/
theorem trace_eq_trace_restrict_of_range {M : Type v} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] (N : Submodule k M) (f : M →ₗ[k] M)
    (hrange : ∀ x : M, f x ∈ N) :
    LinearMap.trace k M f =
      LinearMap.trace k N (f.restrict fun x _ => hrange x) := by
  have hf_eq : f = N.subtype ∘ₗ f.codRestrict N hrange := by
    ext x; rfl
  have hr_eq : f.restrict (fun x _ => hrange x) = f.codRestrict N hrange ∘ₗ N.subtype := by
    ext x; rfl
  rw [hr_eq]
  conv_lhs => rw [hf_eq]
  exact LinearMap.trace_comp_comm' (f.codRestrict N hrange) N.subtype

/-- Tower law for `LinearMap.trace`: for a finite field extension `L / k` and a finite-dimensional
`L`-vector space `M`, the `k`-trace of `f : M →ₗ[L] M` equals `Tr_{L/k}(Tr_L(f))`. -/
theorem trace_restrictScalars_eq_algTrace_trace
    {L : Type w} [Field L] [Algebra k L] [Module.Finite k L]
    {M : Type v} [AddCommGroup M] [Module k M] [Module L M] [IsScalarTower k L M]
    [FiniteDimensional L M] (f : M →ₗ[L] M) :
    LinearMap.trace k M (f.restrictScalars k) =
      Algebra.trace k L (LinearMap.trace L M f) := by
  classical
  let bL := Module.Free.chooseBasis k L
  let bM := Module.Free.chooseBasis L M
  let b := bL.smulTower bM
  rw [LinearMap.trace_eq_matrix_trace k b, LinearMap.trace_eq_matrix_trace L bM]
  simp only [Matrix.trace, map_sum, Matrix.diag_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.trace_eq_matrix_trace bL, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.coe_restrictScalars,
    Algebra.leftMulMatrix_apply]
  rw [Module.Basis.smulTower_apply, map_smul, Module.Basis.smulTower_repr_mk, map_smul,
    Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- Given submodules `U ≤ W ≤ V` and `T : V →ₗ[k] V` satisfying `T(U) = 0` and `T(W) ⊆ W`,
constructs the induced endomorphism on `W ⧸ (U.comap W.subtype)`. -/
def tateWindowMap {V : Type v} [AddCommGroup V] [Module k V]
    (U W : Submodule k V) (T : V →ₗ[k] V)
    (hU : ∀ u ∈ U, T u = 0) (hW : ∀ w ∈ W, T w ∈ W) :
    (W ⧸ U.comap W.subtype) →ₗ[k] (W ⧸ U.comap W.subtype) :=
  (U.comap W.subtype).liftQ
    ((U.comap W.subtype).mkQ ∘ₗ T.restrict hW)
    (fun x hx => by
      change (U.comap W.subtype).mkQ ⟨T x.1, hW x.1 x.2⟩ = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change T x.1 ∈ U
      rw [hU x.1 hx]
      exact U.zero_mem)

@[simp]
theorem tateWindowMap_mk {V : Type v} [AddCommGroup V] [Module k V]
    (U W : Submodule k V) (T : V →ₗ[k] V)
    (hU : ∀ u ∈ U, T u = 0) (hW : ∀ w ∈ W, T w ∈ W) (w : W) :
    tateWindowMap U W T hU hW ((U.comap W.subtype).mkQ w) =
      (U.comap W.subtype).mkQ ⟨T w.1, hW w.1 w.2⟩ := rfl

/-- The Tate trace of `T` on the finite-dimensional window `W ⧸ U`. -/
def tateWindowTrace (k : Type u) [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    (U W : Submodule k V) (T : V →ₗ[k] V)
    (hU : ∀ u ∈ U, T u = 0) (hW : ∀ w ∈ W, T w ∈ W) : k :=
  LinearMap.trace k (W ⧸ U.comap W.subtype) (tateWindowMap U W T hU hW)

theorem tateWindowTrace_congr {V : Type v} [AddCommGroup V] [Module k V]
    (U W : Submodule k V) {T₁ T₂ : V →ₗ[k] V} (hEq : T₁ = T₂)
    (hU₁ : ∀ u ∈ U, T₁ u = 0) (hW₁ : ∀ w ∈ W, T₁ w ∈ W)
    (hU₂ : ∀ u ∈ U, T₂ u = 0) (hW₂ : ∀ w ∈ W, T₂ w ∈ W) :
    tateWindowTrace k U W T₁ hU₁ hW₁ = tateWindowTrace k U W T₂ hU₂ hW₂ := by
  subst hEq; rfl

theorem tateWindowTrace_add {V : Type v} [AddCommGroup V] [Module k V]
    (U W : Submodule k V) (T₁ T₂ : V →ₗ[k] V)
    (hU₁ : ∀ u ∈ U, T₁ u = 0) (hW₁ : ∀ w ∈ W, T₁ w ∈ W)
    (hU₂ : ∀ u ∈ U, T₂ u = 0) (hW₂ : ∀ w ∈ W, T₂ w ∈ W) :
    tateWindowTrace k U W (T₁ + T₂)
      (fun u hu => by simp [hU₁ u hu, hU₂ u hu])
      (fun w hw => W.add_mem (hW₁ w hw) (hW₂ w hw)) =
      tateWindowTrace k U W T₁ hU₁ hW₁ + tateWindowTrace k U W T₂ hU₂ hW₂ := by
  unfold tateWindowTrace
  rw [← map_add]
  congr 1
  apply Submodule.linearMap_qext
  ext w
  have h : (⟨(T₁ + T₂) w.1, W.add_mem (hW₁ w.1 w.2) (hW₂ w.1 w.2)⟩ : W) =
      ⟨T₁ w.1, hW₁ w.1 w.2⟩ + ⟨T₂ w.1, hW₂ w.1 w.2⟩ := rfl
  change (U.comap W.subtype).mkQ ⟨(T₁ + T₂) w.1, _⟩ =
    (U.comap W.subtype).mkQ ⟨T₁ w.1, _⟩ + (U.comap W.subtype).mkQ ⟨T₂ w.1, _⟩
  rw [h, map_add]

theorem tateWindowTrace_sub {V : Type v} [AddCommGroup V] [Module k V]
    (U W : Submodule k V) (T₁ T₂ : V →ₗ[k] V)
    (hU₁ : ∀ u ∈ U, T₁ u = 0) (hW₁ : ∀ w ∈ W, T₁ w ∈ W)
    (hU₂ : ∀ u ∈ U, T₂ u = 0) (hW₂ : ∀ w ∈ W, T₂ w ∈ W) :
    tateWindowTrace k U W (T₁ - T₂)
      (fun u hu => by simp [hU₁ u hu, hU₂ u hu])
      (fun w hw => W.sub_mem (hW₁ w hw) (hW₂ w hw)) =
      tateWindowTrace k U W T₁ hU₁ hW₁ - tateWindowTrace k U W T₂ hU₂ hW₂ := by
  unfold tateWindowTrace
  rw [← map_sub]
  congr 1
  apply Submodule.linearMap_qext
  ext w
  have h : (⟨(T₁ - T₂) w.1, W.sub_mem (hW₁ w.1 w.2) (hW₂ w.1 w.2)⟩ : W) =
      ⟨T₁ w.1, hW₁ w.1 w.2⟩ - ⟨T₂ w.1, hW₂ w.1 w.2⟩ := rfl
  change (U.comap W.subtype).mkQ ⟨(T₁ - T₂) w.1, _⟩ =
    (U.comap W.subtype).mkQ ⟨T₁ w.1, _⟩ - (U.comap W.subtype).mkQ ⟨T₂ w.1, _⟩
  rw [h, map_sub]

theorem tateWindowTrace_smul {V : Type v} [AddCommGroup V] [Module k V]
    (U W : Submodule k V) (c : k) (T : V →ₗ[k] V)
    (hU : ∀ u ∈ U, T u = 0) (hW : ∀ w ∈ W, T w ∈ W) :
    tateWindowTrace k U W (c • T)
      (fun u hu => by simp [hU u hu])
      (fun w hw => W.smul_mem c (hW w hw)) =
      c * tateWindowTrace k U W T hU hW := by
  unfold tateWindowTrace
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  apply Submodule.linearMap_qext
  ext w
  have h : (⟨(c • T) w.1, W.smul_mem c (hW w.1 w.2)⟩ : W) =
      c • ⟨T w.1, hW w.1 w.2⟩ := rfl
  change (U.comap W.subtype).mkQ ⟨(c • T) w.1, _⟩ = c • (U.comap W.subtype).mkQ ⟨T w.1, _⟩
  rw [h, map_smul]

theorem tateWindowTrace_zero {V : Type v} [AddCommGroup V] [Module k V]
    (U W : Submodule k V) :
    tateWindowTrace k U W (0 : V →ₗ[k] V) (fun _ _ => rfl) (fun _ _ => W.zero_mem) = 0 := by
  unfold tateWindowTrace
  have h : tateWindowMap U W (0 : V →ₗ[k] V) (fun _ _ => rfl) (fun _ _ => W.zero_mem) = 0 := by
    apply Submodule.linearMap_qext; ext w; simp [tateWindowMap]
  rw [h, map_zero]

/-- **Window independence**: shrinking `U' ≤ U` and enlarging `W ≤ W'` does not change the Tate
trace whenever `T(U) = 0` and `T(W') ⊆ W`. -/
theorem tateWindowTrace_mono {V : Type v} [AddCommGroup V] [Module k V]
    {U' U W W' : Submodule k V} (hU'U : U' ≤ U) (hWW' : W ≤ W')
    [FiniteDimensional k (W' ⧸ U'.comap W'.subtype)]
    (T : V →ₗ[k] V) (hU : ∀ u ∈ U, T u = 0) (hW' : ∀ w ∈ W', T w ∈ W) :
    tateWindowTrace k U' W' T (fun u hu => hU u (hU'U hu)) (fun w hw => hWW' (hW' w hw)) =
      tateWindowTrace k U W T hU (fun w hw => hW' w (hWW' hw)) := by
  set U'W' : Submodule k W' := U'.comap W'.subtype
  set U'W : Submodule k W := U'.comap W.subtype
  set UW : Submodule k W := U.comap W.subtype
  let ιW : (W ⧸ U'W) →ₗ[k] (W' ⧸ U'W') :=
    U'W.liftQ (U'W'.mkQ ∘ₗ Submodule.inclusion hWW') (fun w hw => by
      change U'W'.mkQ ⟨w.1, hWW' w.2⟩ = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hw)
  have hιW_inj : Function.Injective ιW := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨w, rfl⟩ := U'W.mkQ_surjective y
    change U'W'.mkQ ⟨w.1, hWW' w.2⟩ = 0 at hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hy
  have : FiniteDimensional k (W ⧸ U'W) := Module.Finite.of_injective ιW hιW_inj
  let qU : (W ⧸ U'W) →ₗ[k] (W ⧸ UW) :=
    U'W.liftQ UW.mkQ (fun w hw => by
      change UW.mkQ w = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hU'U hw)
  have hqU_surj : Function.Surjective qU := fun y => by
    obtain ⟨w, rfl⟩ := UW.mkQ_surjective y
    exact ⟨U'W.mkQ w, rfl⟩
  have : FiniteDimensional k (W ⧸ UW) := Module.Finite.of_surjective qU hqU_surj
  let Tdown : (W' ⧸ U'W') →ₗ[k] (W ⧸ U'W) :=
    U'W'.liftQ
      (U'W.mkQ ∘ₗ
        { toFun := fun w' => ⟨T w'.1, hW' w'.1 w'.2⟩
          map_add' := fun _ _ => by ext; simp
          map_smul' := fun _ _ => by ext; simp })
      (fun w' hw' => by
        change U'W.mkQ ⟨T w'.1, hW' w'.1 w'.2⟩ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change T w'.1 ∈ U'
        rw [hU w'.1 (hU'U hw')]
        exact U'.zero_mem)
  let Tup : (W ⧸ UW) →ₗ[k] (W ⧸ U'W) :=
    UW.liftQ
      (U'W.mkQ ∘ₗ
        { toFun := fun w => ⟨T w.1, hW' w.1 (hWW' w.2)⟩
          map_add' := fun _ _ => by ext; simp
          map_smul' := fun _ _ => by ext; simp })
      (fun w hw => by
        change U'W.mkQ ⟨T w.1, hW' w.1 (hWW' w.2)⟩ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change T w.1 ∈ U'
        rw [hU w.1 hw]
        exact U'.zero_mem)
  have hfac1 : tateWindowMap U' W' T (fun u hu => hU u (hU'U hu)) (fun w hw => hWW' (hW' w hw)) =
      ιW ∘ₗ Tdown := by
    apply Submodule.linearMap_qext; ext w'; rfl
  have hfac2 : Tdown ∘ₗ ιW = Tup ∘ₗ qU := by
    apply Submodule.linearMap_qext; ext w; rfl
  have hfac3 : qU ∘ₗ Tup = tateWindowMap U W T hU (fun w hw => hW' w (hWW' hw)) := by
    apply Submodule.linearMap_qext; ext w; rfl
  unfold tateWindowTrace
  calc LinearMap.trace k (W' ⧸ U'W')
        (tateWindowMap U' W' T (fun u hu => hU u (hU'U hu)) (fun w hw => hWW' (hW' w hw)))
      = LinearMap.trace k (W' ⧸ U'W') (ιW ∘ₗ Tdown) := by rw [hfac1]
    _ = LinearMap.trace k (W ⧸ U'W) (Tdown ∘ₗ ιW) := LinearMap.trace_comp_comm' Tdown ιW
    _ = LinearMap.trace k (W ⧸ U'W) (Tup ∘ₗ qU) := by rw [hfac2]
    _ = LinearMap.trace k (W ⧸ UW) (qU ∘ₗ Tup) := LinearMap.trace_comp_comm' qU Tup
    _ = LinearMap.trace k (W ⧸ UW) (tateWindowMap U W T hU (fun w hw => hW' w (hWW' hw))) := by
        rw [hfac3]

/-- **Tate's Trace Invariance Theorem (Tate 1968, §1)**:
Given submodules `U ≤ L₂ ≤ L₁ ≤ W ≤ V` with `W ⧸ U` finite-dimensional, commuting endomorphisms
`A, B : V →ₗ[k] V` with `B(L₁) ≤ L₁`, `B(L₂) ≤ L₂`, `A(U) ≤ L₂`, `A(L₁) ≤ W`, and ANY two
projections `π₁, π₂` onto `L₁, L₂`, the commutator traces of `[A, π₁] ∘ B` and `[A, π₂] ∘ B`
on `W ⧸ U` are equal. -/
theorem tateCommutatorTrace_eq_of_sublattice {V : Type v} [AddCommGroup V] [Module k V]
    {U L₂ L₁ W : Submodule k V}
    (hUL₂ : U ≤ L₂) (hL₂L₁ : L₂ ≤ L₁) (hL₁W : L₁ ≤ W)
    [FiniteDimensional k (W ⧸ U.comap W.subtype)]
    (A B : V →ₗ[k] V) (hcomm : A ∘ₗ B = B ∘ₗ A)
    (hBL₁ : ∀ x ∈ L₁, B x ∈ L₁) (hBL₂ : ∀ x ∈ L₂, B x ∈ L₂)
    (hAU : ∀ u ∈ U, A u ∈ L₂) (hAL₁ : ∀ x ∈ L₁, A x ∈ W)
    (π₁ π₂ : V →ₗ[k] V)
    (hπ₁_id : ∀ x ∈ L₁, π₁ x = x) (hπ₁_mem : ∀ x, π₁ x ∈ L₁)
    (hπ₂_id : ∀ x ∈ L₂, π₂ x = x) (hπ₂_mem : ∀ x, π₂ x ∈ L₂) :
    let T₁ := A ∘ₗ π₁ ∘ₗ B - π₁ ∘ₗ A ∘ₗ B
    let T₂ := A ∘ₗ π₂ ∘ₗ B - π₂ ∘ₗ A ∘ₗ B
    tateWindowTrace k U W T₁
      (fun u hu => by
        have hBu : B u ∈ L₁ := hBL₁ u (hL₂L₁ (hUL₂ hu))
        have hABu : A (B u) ∈ L₁ := by
          have hAB : A (B u) = B (A u) := LinearMap.congr_fun hcomm u
          rw [hAB]; exact hBL₁ _ (hL₂L₁ (hAU u hu))
        simp [T₁, hπ₁_id _ hBu, hπ₁_id _ hABu])
      (fun w _ => W.sub_mem (hAL₁ _ (hπ₁_mem _)) (hL₁W (hπ₁_mem _))) =
    tateWindowTrace k U W T₂
      (fun u hu => by
        have hBu : B u ∈ L₂ := hBL₂ u (hUL₂ hu)
        have hABu : A (B u) ∈ L₂ := by
          have hAB : A (B u) = B (A u) := LinearMap.congr_fun hcomm u
          rw [hAB]; exact hBL₂ _ (hAU u hu)
        simp [T₂, hπ₂_id _ hBu, hπ₂_id _ hABu])
      (fun w _ => W.sub_mem (hAL₁ _ (hL₂L₁ (hπ₂_mem _))) (hL₁W (hL₂L₁ (hπ₂_mem _)))) := by
  intro T₁ T₂
  set δ : V →ₗ[k] V := π₁ - π₂
  have hδ_zero : ∀ x ∈ L₂, δ x = 0 := fun x hx => by
    simp [δ, hπ₁_id x (hL₂L₁ hx), hπ₂_id x hx]
  have hδ_mem : ∀ x, δ x ∈ L₁ := fun x => L₁.sub_mem (hπ₁_mem x) (hL₂L₁ (hπ₂_mem x))
  set P : V →ₗ[k] V := A ∘ₗ δ ∘ₗ B
  set Q : V →ₗ[k] V := δ ∘ₗ B ∘ₗ A
  have hdiff : T₁ - T₂ = P - Q := by
    ext x
    have hABx : A (B x) = B (A x) := LinearMap.congr_fun hcomm x
    simp only [T₁, T₂, P, Q, δ, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hABx]
    abel
  have hPU : ∀ u ∈ U, P u = 0 := fun u hu => by
    simp only [P, LinearMap.comp_apply, hδ_zero _ (hBL₂ u (hUL₂ hu)), map_zero]
  have hPW : ∀ w ∈ W, P w ∈ W := fun w _ => hAL₁ _ (hδ_mem _)
  have hQU : ∀ u ∈ U, Q u = 0 := fun u hu => by
    simp only [Q, LinearMap.comp_apply, hδ_zero _ (hBL₂ _ (hAU u hu))]
  have hQW : ∀ w ∈ W, Q w ∈ W := fun w _ => hL₁W (hδ_mem _)
  have hT₁U : ∀ u ∈ U, T₁ u = 0 := fun u hu => by
    have hBu := hBL₁ u (hL₂L₁ (hUL₂ hu))
    have hABu : A (B u) ∈ L₁ := by
      have hAB : A (B u) = B (A u) := LinearMap.congr_fun hcomm u
      rw [hAB]; exact hBL₁ _ (hL₂L₁ (hAU u hu))
    simp [T₁, hπ₁_id _ hBu, hπ₁_id _ hABu]
  have hT₁W : ∀ w ∈ W, T₁ w ∈ W := fun _ _ => W.sub_mem (hAL₁ _ (hπ₁_mem _)) (hL₁W (hπ₁_mem _))
  have hT₂U : ∀ u ∈ U, T₂ u = 0 := fun u hu => by
    have hBu := hBL₂ u (hUL₂ hu)
    have hABu : A (B u) ∈ L₂ := by
      have hAB : A (B u) = B (A u) := LinearMap.congr_fun hcomm u
      rw [hAB]; exact hBL₂ _ (hAU u hu)
    simp [T₂, hπ₂_id _ hBu, hπ₂_id _ hABu]
  have hT₂W : ∀ w ∈ W, T₂ w ∈ W := fun _ _ =>
    W.sub_mem (hAL₁ _ (hL₂L₁ (hπ₂_mem _))) (hL₁W (hL₂L₁ (hπ₂_mem _)))
  suffices hPQ : tateWindowTrace k U W P hPU hPW = tateWindowTrace k U W Q hQU hQW by
    apply sub_eq_zero.mp
    rw [← tateWindowTrace_sub U W T₁ T₂ hT₁U hT₁W hT₂U hT₂W]
    rw [tateWindowTrace_congr U W hdiff _ _
      (fun u hu => by simp [hPU u hu, hQU u hu])
      (fun w hw => W.sub_mem (hPW w hw) (hQW w hw))]
    rw [tateWindowTrace_sub U W P Q hPU hPW hQU hQW, hPQ, sub_self]
  set UW : Submodule k W := U.comap W.subtype
  set L₂W : Submodule k W := L₂.comap W.subtype
  set UL₁ : Submodule k L₁ := U.comap L₁.subtype
  set M := W ⧸ UW
  let q₂ : M →ₗ[k] (W ⧸ L₂W) :=
    UW.liftQ L₂W.mkQ (fun w hw => by
      change L₂W.mkQ w = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hUL₂ hw)
  have hq₂_surj : Function.Surjective q₂ := by
    intro y
    obtain ⟨w, rfl⟩ := L₂W.mkQ_surjective y
    exact ⟨UW.mkQ w, rfl⟩
  have : FiniteDimensional k (W ⧸ L₂W) := Module.Finite.of_surjective q₂ hq₂_surj
  let j₁ : (L₁ ⧸ UL₁) →ₗ[k] M :=
    UL₁.liftQ (UW.mkQ ∘ₗ Submodule.inclusion hL₁W) (fun x hx => by
      change UW.mkQ ⟨x.1, hL₁W x.2⟩ = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hx)
  have hj₁_inj : Function.Injective j₁ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := UL₁.mkQ_surjective y
    change UW.mkQ ⟨x.1, hL₁W x.2⟩ = 0 at hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hy
  have : FiniteDimensional k (L₁ ⧸ UL₁) := Module.Finite.of_injective j₁ hj₁_inj
  let α : (L₁ ⧸ UL₁) →ₗ[k] (W ⧸ L₂W) :=
    UL₁.liftQ
      (L₂W.mkQ ∘ₗ
        { toFun := fun x => ⟨A x.1, hAL₁ x.1 x.2⟩
          map_add' := fun _ _ => by ext; simp
          map_smul' := fun _ _ => by ext; simp })
      (fun x hx => by
        change L₂W.mkQ ⟨A x.1, hAL₁ x.1 x.2⟩ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hAU x.1 hx)
  let β : (W ⧸ L₂W) →ₗ[k] (L₁ ⧸ UL₁) :=
    L₂W.liftQ
      (UL₁.mkQ ∘ₗ
        { toFun := fun w => ⟨δ (B w.1), hδ_mem _⟩
          map_add' := fun _ _ => by ext; simp
          map_smul' := fun _ _ => by ext; simp })
      (fun w hw => by
        change UL₁.mkQ ⟨δ (B w.1), hδ_mem _⟩ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change δ (B w.1) ∈ U
        rw [hδ_zero _ (hBL₂ w.1 hw)]
        exact U.zero_mem)
  let P_bar : (W ⧸ L₂W) →ₗ[k] M :=
    L₂W.liftQ
      (UW.mkQ ∘ₗ
        { toFun := fun w => ⟨P w.1, hPW w.1 w.2⟩
          map_add' := fun _ _ => by ext; simp
          map_smul' := fun _ _ => by ext; simp })
      (fun w hw => by
        change UW.mkQ ⟨P w.1, hPW w.1 w.2⟩ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change P w.1 ∈ U
        have h0 : P w.1 = 0 := by simp [P, hδ_zero _ (hBL₂ w.1 hw)]
        rw [h0]
        exact U.zero_mem)
  let Q_bar : M →ₗ[k] (L₁ ⧸ UL₁) :=
    UW.liftQ
      (UL₁.mkQ ∘ₗ
        { toFun := fun w => ⟨Q w.1, hδ_mem _⟩
          map_add' := fun _ _ => by ext; simp
          map_smul' := fun _ _ => by ext; simp })
      (fun w hw => by
        change UL₁.mkQ ⟨Q w.1, hδ_mem _⟩ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change Q w.1 ∈ U
        rw [hQU w.1 hw]
        exact U.zero_mem)
  have hP_fac : tateWindowMap U W P hPU hPW = P_bar ∘ₗ q₂ := by
    apply Submodule.linearMap_qext; ext w; rfl
  have hq₂P : q₂ ∘ₗ P_bar = α ∘ₗ β := by
    apply Submodule.linearMap_qext; ext w; rfl
  have hQ_fac : tateWindowMap U W Q hQU hQW = j₁ ∘ₗ Q_bar := by
    apply Submodule.linearMap_qext; ext w; rfl
  have hQ_j₁ : Q_bar ∘ₗ j₁ = β ∘ₗ α := by
    apply Submodule.linearMap_qext; ext x; rfl
  unfold tateWindowTrace
  calc LinearMap.trace k M (tateWindowMap U W P hPU hPW)
      = LinearMap.trace k M (P_bar ∘ₗ q₂) := by rw [hP_fac]
    _ = LinearMap.trace k (W ⧸ L₂W) (q₂ ∘ₗ P_bar) := LinearMap.trace_comp_comm' q₂ P_bar
    _ = LinearMap.trace k (W ⧸ L₂W) (α ∘ₗ β) := by rw [hq₂P]
    _ = LinearMap.trace k (L₁ ⧸ UL₁) (β ∘ₗ α) := LinearMap.trace_comp_comm' β α
    _ = LinearMap.trace k (L₁ ⧸ UL₁) (Q_bar ∘ₗ j₁) := by rw [hQ_j₁]
    _ = LinearMap.trace k M (j₁ ∘ₗ Q_bar) := (LinearMap.trace_comp_comm' Q_bar j₁).symm
    _ = LinearMap.trace k M (tateWindowMap U W Q hQU hQW) := by rw [hQ_fac]

end TateLinearAlgebra

/-! ### Part 2: Formal Laurent Series Calculus & `laurentResidue` = Tate Commutator Trace -/

section LaurentResidueCalc

variable {R : Type u} [CommRing R]

/-- Left multiplication by `g` as a `k`-linear map on `k⸨X⸩` (avoiding `SMulCommClass` diamond). -/
def laurentMulLeft (k : Type u) [Field k] (g : LaurentSeries k) :
    LaurentSeries k →ₗ[k] LaurentSeries k where
  toFun x := g * x
  map_add' x y := mul_add g x y
  map_smul' c x := by
    ext n
    have hsupp : (c • x).support ⊆ x.support := fun j hj => by
      intro h0; exact hj (by simp [h0])
    rw [HahnSeries.coeff_mul_right' x.isPWO_support hsupp]
    simp only [HahnSeries.coeff_smul, RingHom.id_apply, smul_eq_mul, HahnSeries.coeff_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => by ring

@[simp]
theorem laurentMulLeft_apply {k : Type u} [Field k] (g x : LaurentSeries k) :
    laurentMulLeft k g x = g * x := rfl

/-- Coefficientwise scalar multiplication on `k⸨X⸩` agrees with multiplying by `single 0 c`. -/
theorem laurent_smul_eq_single_zero_mul {k : Type u} [Field k] (c : k) (f : LaurentSeries k) :
    c • f = single 0 c * f := by
  ext n; simp

/-- Coefficient formula for `LaurentSeries.derivative`: `(f').coeff n = (n + 1) • f.coeff (n + 1)`. -/
@[simp]
theorem laurent_coeff_derivative (f : LaurentSeries R) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = (n + 1) • f.coeff (n + 1) := by
  have h := LaurentSeries.derivative_iterate_coeff (R := R) 1 f n
  simp only [Function.iterate_one, Nat.cast_one] at h
  rw [h]
  simp [descPochhammer_one]

/-- Exact differentials have residue zero on `R⸨X⸩`: `(f').coeff (-1) = 0`. -/
@[simp]
theorem laurent_coeff_neg_one_derivative (f : LaurentSeries R) :
    (LaurentSeries.derivative R f).coeff (-1) = 0 := by
  rw [laurent_coeff_derivative]
  simp

/-- Derivative of a Laurent monomial `single m a`. -/
@[simp]
theorem laurent_derivative_single (m : ℤ) (a : R) :
    LaurentSeries.derivative R (single m a : LaurentSeries R) = single (m - 1) (m • a) := by
  ext n
  rw [laurent_coeff_derivative]
  by_cases h : n = m - 1
  · subst h
    simp [HahnSeries.coeff_single_same]
  · have h' : n + 1 ≠ m := by omega
    rw [HahnSeries.coeff_single_of_ne h', HahnSeries.coeff_single_of_ne h, smul_zero]

/-- Derivative of `1 : R⸨X⸩` is `0`. -/
@[simp]
theorem laurent_derivative_one :
    LaurentSeries.derivative R (1 : LaurentSeries R) = 0 := by
  ext n
  rw [laurent_coeff_derivative, HahnSeries.coeff_zero]
  by_cases h : n + 1 = 0
  · simp [h]
  · simp [HahnSeries.coeff_one, h]

/-- **Leibniz rule** on `R⸨X⸩`: `(f * g)' = f' * g + f * g'`. -/
theorem laurent_derivative_mul (f g : LaurentSeries R) :
    LaurentSeries.derivative R (f * g) =
      LaurentSeries.derivative R f * g + f * LaurentSeries.derivative R g := by
  ext n
  rw [laurent_coeff_derivative, HahnSeries.coeff_add, HahnSeries.coeff_mul]
  have hT_f : ((· - 1) '' f.support).IsPWO :=
    f.isPWO_support.image_of_monotone fun _ _ h => by omega
  have hT_g : ((· - 1) '' g.support).IsPWO :=
    g.isPWO_support.image_of_monotone fun _ _ h => by omega
  have hsupp_f : (LaurentSeries.derivative R f).support ⊆ (· - 1) '' f.support := by
    intro i hi
    refine ⟨i + 1, ?_, by ring⟩
    intro h0
    apply hi
    rw [laurent_coeff_derivative, h0, smul_zero]
  have hsupp_g : (LaurentSeries.derivative R g).support ⊆ (· - 1) '' g.support := by
    intro j hj
    refine ⟨j + 1, ?_, by ring⟩
    intro h0
    apply hj
    rw [laurent_coeff_derivative, h0, smul_zero]
  rw [HahnSeries.coeff_mul_left' hT_f hsupp_f, HahnSeries.coeff_mul_right' hT_g hsupp_g]
  rw [Finset.smul_sum]
  trans ∑ ij ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support (n + 1),
      ((ij.1 • f.coeff ij.1) * g.coeff ij.2 + f.coeff ij.1 * (ij.2 • g.coeff ij.2))
  · refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    have hadd : ij.1 + ij.2 = n + 1 := hij.2.2
    rw [← hadd, add_smul, smul_mul_assoc, mul_smul_comm]
  · rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_bij (fun ij _ => (ij.1 - 1, ij.2)) ?_ ?_ ?_ ?_
      · intro ij hij
        rw [Finset.mem_antidiagonal] at hij ⊢
        exact ⟨⟨ij.1, hij.1, rfl⟩, hij.2.1, by omega⟩
      · intro ij₁ _ ij₂ _ h
        simp only [Prod.mk.injEq] at h
        ext <;> omega
      · intro ij hij
        rw [Finset.mem_antidiagonal] at hij
        rcases hij.1 with ⟨a, ha, ha_eq⟩
        dsimp only at ha_eq
        refine ⟨(a, ij.2), ?_, Prod.ext ha_eq rfl⟩
        rw [Finset.mem_antidiagonal]
        exact ⟨ha, hij.2.1, by omega⟩
      · intro ij _
        simp only [laurent_coeff_derivative, sub_add_cancel]
    · refine Finset.sum_bij (fun ij _ => (ij.1, ij.2 - 1)) ?_ ?_ ?_ ?_
      · intro ij hij
        rw [Finset.mem_antidiagonal] at hij ⊢
        exact ⟨hij.1, ⟨ij.2, hij.2.1, rfl⟩, by omega⟩
      · intro ij₁ _ ij₂ _ h
        simp only [Prod.mk.injEq] at h
        ext <;> omega
      · intro ij hij
        rw [Finset.mem_antidiagonal] at hij
        rcases hij.2.1 with ⟨b, hb, hb_eq⟩
        dsimp only at hb_eq
        refine ⟨(ij.1, b), ?_, Prod.ext rfl hb_eq⟩
        rw [Finset.mem_antidiagonal]
        exact ⟨hij.1, hb, by omega⟩
      · intro ij _
        simp only [laurent_coeff_derivative, sub_add_cancel]

/-- Power rule on `R⸨X⸩`: `(f ^ m)' = m • (f ^ (m - 1) * f')`. -/
theorem laurent_derivative_pow (f : LaurentSeries R) :
    ∀ m : ℕ, LaurentSeries.derivative R (f ^ m) =
      m • (f ^ (m - 1) * LaurentSeries.derivative R f)
  | 0 => by rw [pow_zero, zero_smul]; exact laurent_derivative_one
  | 1 => by simp
  | m + 2 => by
      rw [pow_succ, laurent_derivative_mul, laurent_derivative_pow f (m + 1)]
      have hsub1 : m + 1 - 1 = m := by omega
      have hsub2 : m + 2 - 1 = m + 1 := by omega
      rw [hsub1, hsub2, pow_succ]
      simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

/-- The residue functional `Res_X : k⸨X⸩ →ₗ[k] k`, sending `f` to `f.coeff (-1)`. -/
def laurentResidue (k : Type u) [Field k] : LaurentSeries k →ₗ[k] k :=
  HahnSeries.coeff.linearMap (-1)

@[simp]
theorem laurentResidue_apply {k : Type u} [Field k] (f : LaurentSeries k) :
    laurentResidue k f = f.coeff (-1) := rfl

/-- Integration by parts for residues on `k⸨X⸩`: `Res(f * g') = -Res(g * f')`. -/
theorem laurentResidue_mul_derivative_swap {k : Type u} [Field k] (f g : LaurentSeries k) :
    laurentResidue k (f * LaurentSeries.derivative k g) =
      -laurentResidue k (g * LaurentSeries.derivative k f) := by
  have h := congrArg (laurentResidue k) (laurent_derivative_mul f g)
  simp only [laurentResidue_apply, laurent_coeff_neg_one_derivative, HahnSeries.coeff_add] at h
  rw [mul_comm (LaurentSeries.derivative k f) g] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Submodule `s^m k⟦s⟧ = { f : k⸨X⸩ | m ≤ f.orderTop }` of Laurent series of order `≥ m`. -/
def shiftSubmodule (k : Type u) [Field k] (m : ℤ) : Submodule k (LaurentSeries k) where
  carrier := { f | (m : WithTop ℤ) ≤ f.orderTop }
  add_mem' {f g} hf hg := by
    change (m : WithTop ℤ) ≤ (f + g).orderTop
    exact le_trans (le_min hf hg) HahnSeries.min_orderTop_le_orderTop_add
  zero_mem' := by simp
  smul_mem' c {f} hf := by
    change (m : WithTop ℤ) ≤ (c • f).orderTop
    by_cases hc : c = 0
    · simp [hc]
    · have hEq : (c • f).orderTop = f.orderTop := by
        rw [laurent_smul_eq_single_zero_mul, HahnSeries.orderTop_mul, HahnSeries.orderTop_single hc]
        exact zero_add f.orderTop
      rw [hEq]
      exact hf

/-- The power-series lattice `k⟦X⟧ = shiftSubmodule k 0` inside `k⸨X⸩`. -/
abbrev powSubmodule (k : Type u) [Field k] : Submodule k (LaurentSeries k) :=
  shiftSubmodule k 0

theorem mem_shiftSubmodule_def {k : Type u} [Field k] {m : ℤ} {f : LaurentSeries k} :
    f ∈ shiftSubmodule k m ↔ (m : WithTop ℤ) ≤ f.orderTop := Iff.rfl

theorem orderTop_eq_order_of_ne_zero {k : Type u} [Field k] {f : LaurentSeries k} (hf : f ≠ 0) :
    f.orderTop = (f.order : WithTop ℤ) :=
  (HahnSeries.order_eq_orderTop_of_ne_zero hf).symm

theorem mem_shiftSubmodule_iff {k : Type u} [Field k] {m : ℤ} {f : LaurentSeries k} :
    f ∈ shiftSubmodule k m ↔ ∀ n : ℤ, n < m → f.coeff n = 0 := by
  rw [mem_shiftSubmodule_def]
  constructor
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hn) h)
  · intro h
    by_cases hf : f = 0
    · simp [hf]
    · rw [orderTop_eq_order_of_ne_zero hf, WithTop.coe_le_coe]
      by_contra hlt
      have hlt' : f.order < m := lt_of_not_ge hlt
      exact HahnSeries.leadingCoeff_ne_zero.mpr hf (by
        rw [HahnSeries.leadingCoeff_eq]
        exact h f.order hlt')

theorem shiftSubmodule_anti {k : Type u} [Field k] {m n : ℤ} (h : m ≤ n) :
    shiftSubmodule k n ≤ shiftSubmodule k m := fun _ hf =>
  mem_shiftSubmodule_def.mpr (le_trans (WithTop.coe_le_coe.mpr h) (mem_shiftSubmodule_def.mp hf))

theorem mul_mem_shiftSubmodule {k : Type u} [Field k] {m n : ℤ} {f g : LaurentSeries k}
    (hf : f ∈ shiftSubmodule k m) (hg : g ∈ shiftSubmodule k n) :
    f * g ∈ shiftSubmodule k (m + n) := by
  rw [mem_shiftSubmodule_def, WithTop.coe_add, HahnSeries.orderTop_mul]
  exact add_le_add (mem_shiftSubmodule_def.mp hf) (mem_shiftSubmodule_def.mp hg)

/-- Canonical projection `π_pow : k⸨X⸩ →ₗ[k] k⸨X⸩` onto `k⟦X⟧`, zeroing negative-order terms. -/
def powProj (k : Type u) [Field k] : LaurentSeries k →ₗ[k] LaurentSeries k where
  toFun f :=
    { coeff := fun n => if 0 ≤ n then f.coeff n else 0
      isPWO_support' := by
        refine f.isPWO_support.mono fun n hn => ?_
        simp only [Function.mem_support] at hn ⊢
        split_ifs at hn with h0
        · exact hn
        · exact (hn rfl).elim }
  map_add' f g := by
    ext n; simp only [HahnSeries.coeff_add]; split_ifs <;> simp
  map_smul' c f := by
    ext n; simp only [HahnSeries.coeff_smul, RingHom.id_apply]; split_ifs <;> simp

@[simp]
theorem coeff_powProj {k : Type u} [Field k] (f : LaurentSeries k) (n : ℤ) :
    (powProj k f).coeff n = if 0 ≤ n then f.coeff n else 0 := rfl

theorem powProj_mem {k : Type u} [Field k] (f : LaurentSeries k) :
    powProj k f ∈ powSubmodule k := by
  rw [mem_shiftSubmodule_iff]
  intro n hn
  simp [not_le.mpr hn]

theorem powProj_eq_self {k : Type u} [Field k] {f : LaurentSeries k}
    (hf : f ∈ powSubmodule k) : powProj k f = f := by
  ext n
  rw [coeff_powProj]
  split_ifs with h0
  · rfl
  · exact ((mem_shiftSubmodule_iff.mp hf) n (not_le.mp h0)).symm

private lemma single_mem_shiftSubmodule {k : Type u} [Field k] {a b : ℤ}
    (i : Finset.Ico a b) : (single i.1 (1 : k) : LaurentSeries k) ∈ shiftSubmodule k a := by
  rw [mem_shiftSubmodule_iff]
  intro n hn
  have hi : a ≤ i.1 := (Finset.mem_Ico.mp i.2).1
  rw [HahnSeries.coeff_single_of_ne (by omega)]

/-- Explicit finite basis of `shiftSubmodule k a ⧸ shiftSubmodule k b` indexed by
`Finset.Ico a b`, sending `n` to `single n 1 + shiftSubmodule k b`. -/
def shiftQuotBasis (k : Type u) [Field k] (a b : ℤ) :
    Module.Basis (Finset.Ico a b) k
      (shiftSubmodule k a ⧸ (shiftSubmodule k b).comap (shiftSubmodule k a).subtype) := by
  set U := (shiftSubmodule k b).comap (shiftSubmodule k a).subtype
  refine Module.Basis.mk
    (v := fun i => U.mkQ ⟨single i.1 1, single_mem_shiftSubmodule i⟩) ?_ ?_
  · rw [linearIndependent_iff']
    intro s c hc i hi
    have hmem : (∑ j ∈ s, c j • (⟨single j.1 (1 : k), single_mem_shiftSubmodule j⟩ :
        shiftSubmodule k a)) ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simp_rw [map_smul]
      exact hc
    have h1 : (∑ j ∈ s, c j • (single j.1 (1 : k) : LaurentSeries k)) ∈ shiftSubmodule k b := by
      simpa [U, Submodule.coe_sum] using hmem
    have hcoeff := (mem_shiftSubmodule_iff.mp h1) i.1 (Finset.mem_Ico.mp i.2).2
    rw [HahnSeries.coeff_sum] at hcoeff
    have hsum : (∑ j ∈ s, (c j • (single j.1 (1 : k) : LaurentSeries k)).coeff i.1) = c i := by
      rw [Finset.sum_eq_single i]
      · simp [HahnSeries.coeff_single_same]
      · intro j _ hji
        have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
        simp [HahnSeries.coeff_single_of_ne hne]
      · intro hni; exact (hni hi).elim
    rwa [hsum] at hcoeff
  · intro x _
    obtain ⟨w, rfl⟩ := U.mkQ_surjective x
    have hdiff :
        w.1 - ∑ i ∈ (Finset.Ico a b).attach, w.1.coeff i.1 • (single i.1 1 : LaurentSeries k) ∈
          shiftSubmodule k b := by
      rw [mem_shiftSubmodule_iff]
      intro n hn
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
      by_cases hna : n < a
      · rw [mem_shiftSubmodule_iff.mp w.2 n hna, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi : a ≤ i.1 := (Finset.mem_Ico.mp i.2).1
        simp [HahnSeries.coeff_single_of_ne (by omega : n ≠ i.1)]
      · have hna' : a ≤ n := le_of_not_gt hna
        have hmem : n ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨hna', hn⟩
        rw [Finset.sum_eq_single ⟨n, hmem⟩]
        · simp [HahnSeries.coeff_single_same]
        · intro i _ hne
          have hne' : n ≠ i.1 := fun h => hne (Subtype.ext h.symm)
          simp [HahnSeries.coeff_single_of_ne hne']
        · intro hni; exact (hni (Finset.mem_attach _ _)).elim
    have hsub : U.mkQ w - ∑ i ∈ (Finset.Ico a b).attach,
        w.1.coeff i.1 • U.mkQ ⟨single i.1 1, single_mem_shiftSubmodule i⟩ = 0 := by
      have hsum_mk : ∑ i ∈ (Finset.Ico a b).attach,
          w.1.coeff i.1 • U.mkQ ⟨single i.1 1, single_mem_shiftSubmodule i⟩ =
          U.mkQ (∑ i ∈ (Finset.Ico a b).attach,
            w.1.coeff i.1 • (⟨single i.1 1, single_mem_shiftSubmodule i⟩ : shiftSubmodule k a)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
      rw [hsum_mk, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      simpa [U, Submodule.coe_sum] using hdiff
    rw [sub_eq_zero.mp hsub]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem shiftQuotBasis_apply (k : Type u) [Field k] (a b : ℤ) (i : Finset.Ico a b) :
    shiftQuotBasis k a b i =
      ((shiftSubmodule k b).comap (shiftSubmodule k a).subtype).mkQ
        ⟨single i.1 1, single_mem_shiftSubmodule i⟩ := by
  simp [shiftQuotBasis]

theorem finiteDimensional_shiftQuot (k : Type u) [Field k] (a b : ℤ) :
    FiniteDimensional k
      (shiftSubmodule k a ⧸ (shiftSubmodule k b).comap (shiftSubmodule k a).subtype) :=
  Module.Finite.of_basis (shiftQuotBasis k a b)

theorem shiftQuotBasis_repr_mk {k : Type u} [Field k] {a b : ℤ}
    (w : shiftSubmodule k a) (i : Finset.Ico a b) :
    (shiftQuotBasis k a b).repr
      (((shiftSubmodule k b).comap (shiftSubmodule k a).subtype).mkQ w) i =
      w.1.coeff i.1 := by
  set U := (shiftSubmodule k b).comap (shiftSubmodule k a).subtype
  have hsum := (shiftQuotBasis k a b).sum_repr (U.mkQ w)
  have hsub :
      w.1 - ∑ j : Finset.Ico a b,
          ((shiftQuotBasis k a b).repr (U.mkQ w) j) • (single j.1 1 : LaurentSeries k) ∈
        shiftSubmodule k b := by
    have h0 : U.mkQ (w - ∑ j : Finset.Ico a b,
        ((shiftQuotBasis k a b).repr (U.mkQ w) j) •
          (⟨single j.1 1, single_mem_shiftSubmodule j⟩ : shiftSubmodule k a)) = 0 := by
      rw [map_sub, map_sum]
      simp_rw [map_smul]
      have h1 : ∀ j : Finset.Ico a b,
          U.mkQ ⟨single j.1 1, single_mem_shiftSubmodule j⟩ = shiftQuotBasis k a b j :=
        fun j => by simp [shiftQuotBasis]
      simp_rw [h1, hsum, sub_self]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    simpa [U, Submodule.coe_sum] using h0
  have hc := (mem_shiftSubmodule_iff.mp hsub) i.1 (Finset.mem_Ico.mp i.2).2
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum] at hc
  have hterm :
      (∑ j : Finset.Ico a b,
        (((shiftQuotBasis k a b).repr (U.mkQ w) j) • (single j.1 (1 : k) : LaurentSeries k)).coeff i.1) =
        (shiftQuotBasis k a b).repr (U.mkQ w) i := by
    rw [Finset.sum_eq_single i]
    · simp [HahnSeries.coeff_single_same]
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
      simp [HahnSeries.coeff_single_of_ne hne]
    · intro hni; exact (hni (Finset.mem_univ i)).elim
  rw [hterm] at hc
  exact (sub_eq_zero.mp hc).symm

/-- **Laurent Residue = Tate Commutator Trace (Tate 1968)**:
For any `g ∈ k⸨X⸩` of order `≥ -M` (`M : ℕ`) and `f ∈ k⟦X⟧` (order `≥ 0`), the Tate commutator
trace of `(M_g, M_f)` with respect to `powProj k` on the window `X^{-M} k⟦X⟧ / X^M k⟦X⟧` equals
`Res_X(g df) = (g * f').coeff (-1)`. -/
theorem tateWindowTrace_laurentSeries_eq_residue {k : Type u} [Field k]
    (g f : LaurentSeries k) (M : ℕ)
    (hg : g ∈ shiftSubmodule k (-(M : ℤ))) (hf : f ∈ powSubmodule k) :
    let A : LaurentSeries k →ₗ[k] LaurentSeries k := laurentMulLeft k g
    let B : LaurentSeries k →ₗ[k] LaurentSeries k := laurentMulLeft k f
    let T := A ∘ₗ powProj k ∘ₗ B - powProj k ∘ₗ A ∘ₗ B
    tateWindowTrace k (shiftSubmodule k (M : ℤ)) (shiftSubmodule k (-(M : ℤ))) T
      (fun u hu => by
        have hBu : f * u ∈ powSubmodule k := by
          have := mul_mem_shiftSubmodule hf (shiftSubmodule_anti (by omega : (0 : ℤ) ≤ M) hu)
          simpa using this
        have hgBu : g * (f * u) ∈ powSubmodule k := by
          have hgu : g * u ∈ powSubmodule k := by
            have := mul_mem_shiftSubmodule hg hu
            simpa using this
          have := mul_mem_shiftSubmodule hf hgu
          simpa [mul_left_comm] using this
        simp [T, A, B, powProj_eq_self hBu, powProj_eq_self hgBu])
      (fun w _ =>
        (shiftSubmodule k (-(M : ℤ))).sub_mem
          (by simpa [A, B] using mul_mem_shiftSubmodule hg (powProj_mem (f * w)))
          (shiftSubmodule_anti (by omega : -(M : ℤ) ≤ 0) (powProj_mem _))) =
      laurentResidue k (g * LaurentSeries.derivative k f) := by
  intro A B T
  have hTU : ∀ u ∈ shiftSubmodule k (M : ℤ), T u = 0 := fun u hu => by
    have hBu : f * u ∈ powSubmodule k := by
      simpa using mul_mem_shiftSubmodule hf (shiftSubmodule_anti (by omega : (0 : ℤ) ≤ M) hu)
    have hgBu : g * (f * u) ∈ powSubmodule k := by
      have hgu : g * u ∈ powSubmodule k := by simpa using mul_mem_shiftSubmodule hg hu
      simpa [mul_left_comm] using mul_mem_shiftSubmodule hf hgu
    simp [T, A, B, powProj_eq_self hBu, powProj_eq_self hgBu]
  have hTW : ∀ w ∈ shiftSubmodule k (-(M : ℤ)), T w ∈ shiftSubmodule k (-(M : ℤ)) := fun w _ =>
    (shiftSubmodule k (-(M : ℤ))).sub_mem
      (by simpa [A, B] using mul_mem_shiftSubmodule hg (powProj_mem (f * w)))
      (shiftSubmodule_anti (by omega : -(M : ℤ) ≤ 0) (powProj_mem _))
  set b := shiftQuotBasis k (-(M : ℤ)) (M : ℤ)
  unfold tateWindowTrace
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  have hdiag : ∀ i : Finset.Ico (-(M : ℤ)) (M : ℤ),
      (LinearMap.toMatrix b b (tateWindowMap _ _ T hTU hTW)).diag i =
        if i.1 < 0 then
          ∑ j ∈ Finset.Icc (-i.1) (M : ℤ), g.coeff (-j) * f.coeff j
        else 0 := by
    intro i
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hbi : b i = ((shiftSubmodule k (M : ℤ)).comap _).mkQ
        ⟨single i.1 1, single_mem_shiftSubmodule i⟩ := by simp [b, shiftQuotBasis]
    rw [hbi, tateWindowMap_mk, shiftQuotBasis_repr_mk]
    have hT_eval : T (single i.1 1) =
        g * powProj k (f * single i.1 1) - powProj k (g * (f * single i.1 1)) := by
      simp only [T, A, B, LinearMap.sub_apply, LinearMap.comp_apply, laurentMulLeft_apply]
    change (T (single i.1 1)).coeff i.1 = _
    rw [hT_eval, HahnSeries.coeff_sub, coeff_powProj]
    have hterm1 : (g * powProj k (f * single i.1 1)).coeff i.1 =
        ∑ j ∈ Finset.Icc (max (0 : ℤ) (-i.1)) (M : ℤ), g.coeff (-j) * f.coeff j := by
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_bij_ne_zero (fun pq _ _ => pq.2 - i.1) ?_ ?_ ?_ ?_
      · rintro ⟨p, q⟩ hpq hne
        rw [Finset.mem_antidiagonal] at hpq
        have hq0 : 0 ≤ q := by
          by_contra hlt
          apply hne
          simp [coeff_powProj, hlt]
        have hf0 : 0 ≤ q - i.1 := by
          by_contra hlt
          apply hne
          rw [coeff_powProj, ite_eq_left hq0, HahnSeries.coeff_mul_single, mul_one,
            mem_shiftSubmodule_iff.mp hf (q - i.1) (not_le.mp hlt), mul_zero]
        have hg0 : -(M : ℤ) ≤ p := by
          by_contra hlt
          apply hne
          rw [mem_shiftSubmodule_iff.mp hg p (not_le.mp hlt), zero_mul]
        rw [Finset.mem_Icc]
        exact ⟨max_le hf0 (by omega), by omega⟩
      · rintro ⟨p₁, q₁⟩ h₁ _ ⟨p₂, q₂⟩ h₂ _ heq
        rw [Finset.mem_antidiagonal] at h₁ h₂
        ext <;> dsimp only at heq ⊢ <;> omega
      · intro j hj hne
        rw [Finset.mem_Icc] at hj
        have hji : 0 ≤ j + i.1 := by
          have := le_trans (le_max_right _ _) hj.1; omega
        refine ⟨(-j, j + i.1), ?_, ?_, by ring⟩
        · rw [Finset.mem_antidiagonal]
          refine ⟨fun h0 => hne (by simp [h0]), fun h0 => hne ?_, by ring⟩
          rw [coeff_powProj, ite_eq_left hji, HahnSeries.coeff_mul_single, add_sub_cancel_right,
            mul_one] at h0
          simp [h0]
        · rw [coeff_powProj, ite_eq_left hji, HahnSeries.coeff_mul_single, add_sub_cancel_right,
            mul_one]
          exact hne
      · rintro ⟨p, q⟩ hpq _
        rw [Finset.mem_antidiagonal] at hpq
        have hp : p = -(q - i.1) := by omega
        have hq0 : 0 ≤ q := by
          by_contra hlt
          exact hpq.2.1 (by simp [coeff_powProj, hlt])
        rw [coeff_powProj, ite_eq_left hq0, HahnSeries.coeff_mul_single, mul_one, hp]
    have hterm2 : (g * (f * single i.1 1)).coeff i.1 =
        ∑ j ∈ Finset.Icc (0 : ℤ) (M : ℤ), g.coeff (-j) * f.coeff j := by
      rw [← mul_assoc, HahnSeries.coeff_mul_single, sub_self, mul_one, HahnSeries.coeff_mul]
      refine Finset.sum_bij_ne_zero (fun pq _ _ => pq.2) ?_ ?_ ?_ ?_
      · rintro ⟨p, q⟩ hpq hne
        rw [Finset.mem_antidiagonal] at hpq
        have hq0 : 0 ≤ q := by
          by_contra hlt
          exact hne (by rw [mem_shiftSubmodule_iff.mp hf q (not_le.mp hlt), mul_zero])
        have hp0 : -(M : ℤ) ≤ p := by
          by_contra hlt
          exact hne (by rw [mem_shiftSubmodule_iff.mp hg p (not_le.mp hlt), zero_mul])
        exact Finset.mem_Icc.mpr ⟨hq0, by omega⟩
      · rintro ⟨p₁, q₁⟩ h₁ _ ⟨p₂, q₂⟩ h₂ _ heq
        rw [Finset.mem_antidiagonal] at h₁ h₂
        ext <;> dsimp only at heq ⊢ <;> omega
      · intro j hj hne
        refine ⟨(-j, j), ?_, hne, rfl⟩
        rw [Finset.mem_antidiagonal]
        exact ⟨fun h => hne (by simp [h]), fun h => hne (by simp [h]), by ring⟩
      · rintro ⟨p, q⟩ hpq _
        rw [Finset.mem_antidiagonal] at hpq
        have hp : p = -q := by omega
        rw [hp]
    rw [hterm1, hterm2]
    split_ifs with h0 hneg hneg
    · omega
    · have hmax : max (0 : ℤ) (-i.1) = 0 := max_eq_left (by omega)
      rw [hmax, sub_self]
    · have hmax : max (0 : ℤ) (-i.1) = -i.1 := max_eq_right (by omega)
      rw [hmax, sub_zero]
    · omega
  simp_rw [hdiag]
  have hsum_neg :
      (∑ i : Finset.Ico (-(M : ℤ)) (M : ℤ),
        if i.1 < 0 then ∑ j ∈ Finset.Icc (-i.1) (M : ℤ), g.coeff (-j) * f.coeff j else 0) =
      ∑ r ∈ Finset.Icc (1 : ℤ) (M : ℤ),
        ∑ j ∈ Finset.Icc r (M : ℤ), g.coeff (-j) * f.coeff j := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => -i.1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      have h1 := (Finset.mem_Ico.mp i.2).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ h
      exact Subtype.ext (by omega)
    · intro r hr
      rw [Finset.mem_Icc] at hr
      refine ⟨⟨-r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, ?_, by ring⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, show -r < 0 by omega⟩
    · intro i _; rfl
  rw [hsum_neg]
  have hswap :
      (∑ r ∈ Finset.Icc (1 : ℤ) (M : ℤ),
        ∑ j ∈ Finset.Icc r (M : ℤ), g.coeff (-j) * f.coeff j) =
      ∑ j ∈ Finset.Icc (1 : ℤ) (M : ℤ), j • (g.coeff (-j) * f.coeff j) := by
    calc ∑ r ∈ Finset.Icc (1 : ℤ) (M : ℤ),
          ∑ j ∈ Finset.Icc r (M : ℤ), g.coeff (-j) * f.coeff j
        = ∑ r ∈ Finset.Icc (1 : ℤ) (M : ℤ),
            ∑ j ∈ Finset.Icc (1 : ℤ) (M : ℤ),
              if r ≤ j then g.coeff (-j) * f.coeff j else 0 := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j
          simp only [Finset.mem_Icc, Finset.mem_filter]
          have hr1 := (Finset.mem_Icc.mp hr).1
          omega
      _ = ∑ j ∈ Finset.Icc (1 : ℤ) (M : ℤ),
            ∑ r ∈ Finset.Icc (1 : ℤ) (M : ℤ),
              if r ≤ j then g.coeff (-j) * f.coeff j else 0 := Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc (1 : ℤ) (M : ℤ), j • (g.coeff (-j) * f.coeff j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [← Finset.sum_filter, Finset.sum_const]
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjM : j ≤ M := (Finset.mem_Icc.mp hj).2
          have hfilt : (Finset.Icc (1 : ℤ) (M : ℤ)).filter (· ≤ j) = Finset.Icc 1 j := by
            ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hfilt, Int.card_Icc]
          have hnat : ((j + 1 - 1).toNat : ℤ) = j := by omega
          rw [← natCast_zsmul, hnat]
  rw [hswap]
  rw [laurentResidue_apply, HahnSeries.coeff_mul]
  symm
  refine Finset.sum_bij_ne_zero (fun pq _ _ => pq.2 + 1) ?_ ?_ ?_ ?_
  · rintro ⟨p, q⟩ hpq hne
    rw [Finset.mem_antidiagonal] at hpq
    have hq1 : 1 ≤ q + 1 := by
      by_contra hlt
      by_cases hq0 : q + 1 = 0
      · exact hne (by simp [hq0])
      · have hneg : q + 1 < 0 := by omega
        exact hne (by rw [laurent_coeff_derivative, mem_shiftSubmodule_iff.mp hf _ hneg,
          smul_zero, mul_zero])
    have hp0 : -(M : ℤ) ≤ p := by
      by_contra hlt
      exact hne (by rw [mem_shiftSubmodule_iff.mp hg p (not_le.mp hlt), zero_mul])
    exact Finset.mem_Icc.mpr ⟨hq1, by omega⟩
  · rintro ⟨p₁, q₁⟩ h₁ _ ⟨p₂, q₂⟩ h₂ _ heq
    rw [Finset.mem_antidiagonal] at h₁ h₂
    ext <;> dsimp only at heq ⊢ <;> omega
  · intro j hj hne
    refine ⟨(-j, j - 1), ?_, ?_, by ring⟩
    · rw [Finset.mem_antidiagonal]
      refine ⟨fun h0 => hne (by simp [h0]), fun h0 => hne ?_, by ring⟩
      rw [laurent_coeff_derivative, sub_add_cancel] at h0
      rw [← mul_smul_comm, h0, mul_zero]
    · dsimp only
      rw [laurent_coeff_derivative, sub_add_cancel, mul_smul_comm]
      exact hne
  · rintro ⟨p, q⟩ hpq _
    rw [Finset.mem_antidiagonal] at hpq
    have hp : p = -(q + 1) := by omega
    rw [laurent_coeff_derivative, hp, mul_smul_comm]

/-- Specialization of `tateWindowTrace_laurentSeries_eq_residue` to `f = X = single 1 1`:
the Tate commutator trace of `(M_g, M_X)` equals `Res_X(g)`. -/
theorem tateWindowTrace_laurentSeries_single_one {k : Type u} [Field k]
    (g : LaurentSeries k) (M : ℕ) (hg : g ∈ shiftSubmodule k (-(M : ℤ))) :
    let X : LaurentSeries k := single 1 1
    let A : LaurentSeries k →ₗ[k] LaurentSeries k := laurentMulLeft k g
    let B : LaurentSeries k →ₗ[k] LaurentSeries k := laurentMulLeft k X
    let T := A ∘ₗ powProj k ∘ₗ B - powProj k ∘ₗ A ∘ₗ B
    tateWindowTrace k (shiftSubmodule k (M : ℤ)) (shiftSubmodule k (-(M : ℤ))) T
      (fun u hu => by
        have hX : X ∈ powSubmodule k := by
          rw [mem_shiftSubmodule_iff]; intro n hn; rw [HahnSeries.coeff_single_of_ne (by omega)]
        have hBu : X * u ∈ powSubmodule k := by
          simpa using mul_mem_shiftSubmodule hX (shiftSubmodule_anti (by omega : (0 : ℤ) ≤ M) hu)
        have hgBu : g * (X * u) ∈ powSubmodule k := by
          have hgu : g * u ∈ powSubmodule k := by simpa using mul_mem_shiftSubmodule hg hu
          simpa [mul_left_comm] using mul_mem_shiftSubmodule hX hgu
        simp [T, A, B, powProj_eq_self hBu, powProj_eq_self hgBu])
      (fun w _ =>
        (shiftSubmodule k (-(M : ℤ))).sub_mem
          (by simpa [A, B] using mul_mem_shiftSubmodule hg (powProj_mem (X * w)))
          (shiftSubmodule_anti (by omega : -(M : ℤ) ≤ 0) (powProj_mem _))) =
      laurentResidue k g := by
  have hX : (single 1 (1 : k) : LaurentSeries k) ∈ powSubmodule k := by
    rw [mem_shiftSubmodule_iff]; intro n hn; rw [HahnSeries.coeff_single_of_ne (by omega)]
  have h := tateWindowTrace_laurentSeries_eq_residue g (single 1 1) M hg hX
  have hderiv : LaurentSeries.derivative k (single 1 (1 : k) : LaurentSeries k) = 1 := by
    rw [laurent_derivative_single]
    simp [HahnSeries.single_zero_one]
  simpa [hderiv] using h

end LaurentResidueCalc

/-! ### Part 3: Tate's Trace Formula `(R6)` for Finite Extensions of Laurent Series Fields -/

section TateTraceFormula

/-- Helper: `Finsupp` finite sum evaluation at an index. -/
private theorem finsupp_sum_apply {α β : Type*} [AddCommMonoid β] {γ : Type*}
    (s : Finset γ) (f : γ → α →₀ β) (a : α) :
    (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx]

/-- Helper: `(b.repr (g * b j)) i = Algebra.leftMulMatrix b g i j`. -/
private lemma leftMulMatrix_eq {R E : Type*} [CommRing R] [CommRing E] [Algebra R E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R E) (g : E) (i j : ι) :
    b.repr (g * b j) i = Algebra.leftMulMatrix b g i j := by
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rfl

/-- Left multiplication on `E` as a `k`-linear map via `hsmul : c • x = (single 0 c) • x`. -/
def extMulLeft {k : Type u} [Field k] {E : Type v} [CommRing E]
    [Algebra (LaurentSeries k) E] [Module k E]
    (hsmul : ∀ (c : k) (x : E), c • x = (single 0 c : LaurentSeries k) • x)
    (g : E) : E →ₗ[k] E where
  toFun x := g * x
  map_add' x y := mul_add g x y
  map_smul' c x := by
    simp only [RingHom.id_apply, hsmul c x, hsmul c (g * x), Algebra.smul_def]
    ring

@[simp]
theorem extMulLeft_apply {k : Type u} [Field k] {E : Type v} [CommRing E]
    [Algebra (LaurentSeries k) E] [Module k E]
    (hsmul : ∀ (c : k) (x : E), c • x = (single 0 c : LaurentSeries k) • x)
    (g x : E) : extMulLeft hsmul g x = g * x := rfl

/-- Coordinatewise `powProj` on a finite-dimensional `k⸨X⸩`-algebra `E` equipped with a basis `b`. -/
def basisPowProj {k : Type u} [Field k] {E : Type v} [CommRing E]
    [Algebra (LaurentSeries k) E] [Module k E]
    (hsmul : ∀ (c : k) (x : E), c • x = (single 0 c : LaurentSeries k) • x)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι (LaurentSeries k) E) :
    E →ₗ[k] E where
  toFun x := ∑ i : ι, (powProj k (b.repr x i)) • b i
  map_add' x y := by
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    have hrepr : ∀ i, b.repr (c • x) i = c • b.repr x i := fun i => by
      rw [hsmul c x, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        laurent_smul_eq_single_zero_mul]
    simp only [hrepr, map_smul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [laurent_smul_eq_single_zero_mul, mul_smul, ← hsmul]

/-- The `k⟦X⟧`-lattice spanned by a basis `b : Basis ι k⸨X⸩ E` inside `E`, shifted by `m : ℤ`. -/
def basisShiftSubmodule {k : Type u} [Field k] {E : Type v} [CommRing E]
    [Algebra (LaurentSeries k) E] [Module k E]
    (hsmul : ∀ (c : k) (x : E), c • x = (single 0 c : LaurentSeries k) • x)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι (LaurentSeries k) E) (m : ℤ) :
    Submodule k E where
  carrier := { x | ∀ i : ι, b.repr x i ∈ shiftSubmodule k m }
  add_mem' {x y} hx hy i := by
    rw [map_add, Finsupp.coe_add, Pi.add_apply]
    exact (shiftSubmodule k m).add_mem (hx i) (hy i)
  zero_mem' i := by simp
  smul_mem' c {x} hx i := by
    have hrepr : b.repr (c • x) i = c • b.repr x i := by
      rw [hsmul c x, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        laurent_smul_eq_single_zero_mul]
    rw [hrepr]
    exact (shiftSubmodule k m).smul_mem c (hx i)

/-- Linear equivalence identifying the quotient of basis-shift lattices with `ι` copies of the
scalar Laurent shift quotient. -/
def basisShiftQuotEquiv
    {k : Type u} [Field k] {E : Type v} [CommRing E]
    [Algebra (LaurentSeries k) E] [Module k E]
    (hsmul : ∀ (c : k) (x : E), c • x = (single 0 c : LaurentSeries k) • x)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (LaurentSeries k) E) (a c : ℤ) :
    (basisShiftSubmodule hsmul b a ⧸
      (basisShiftSubmodule hsmul b c).comap (basisShiftSubmodule hsmul b a).subtype) ≃ₗ[k]
    (ι → shiftSubmodule k a ⧸
      (shiftSubmodule k c).comap (shiftSubmodule k a).subtype) := by
  let Q := shiftSubmodule k a ⧸ (shiftSubmodule k c).comap (shiftSubmodule k a).subtype
  let W := basisShiftSubmodule hsmul b a
  let U : Submodule k W := (basisShiftSubmodule hsmul b c).comap W.subtype
  let fwd : (W ⧸ U) →ₗ[k] (ι → Q) :=
    U.liftQ
      { toFun := fun w i =>
          ((shiftSubmodule k c).comap (shiftSubmodule k a).subtype).mkQ ⟨b.repr w.1 i, w.2 i⟩
        map_add' := fun w₁ w₂ => by
          ext i; simp only [Pi.add_apply]; rw [← map_add]; congr 1; ext; simp
        map_smul' := fun r w => by
          ext i; simp only [Pi.smul_apply, RingHom.id_apply]; rw [← map_smul]; congr 1
          apply Subtype.ext
          change b.repr (r • w.1) i = r • b.repr w.1 i
          rw [hsmul r w.1, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            laurent_smul_eq_single_zero_mul] }
      (fun w hw => by
        ext i
        change ((shiftSubmodule k c).comap (shiftSubmodule k a).subtype).mkQ
          ⟨b.repr w.1 i, w.2 i⟩ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hw i)
  have hbij : Function.Bijective fwd := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      obtain ⟨w, rfl⟩ := U.mkQ_surjective y
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change ∀ i : ι, b.repr w.1 i ∈ shiftSubmodule k c
      intro i
      have hi := congrFun hy i
      change ((shiftSubmodule k c).comap (shiftSubmodule k a).subtype).mkQ
        ⟨b.repr w.1 i, w.2 i⟩ = 0 at hi
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hi
      exact hi
    · intro q
      have hlift : ∀ i, ∃ v : shiftSubmodule k a,
          ((shiftSubmodule k c).comap (shiftSubmodule k a).subtype).mkQ v = q i :=
        fun i => ((shiftSubmodule k c).comap (shiftSubmodule k a).subtype).mkQ_surjective (q i)
      choose v hv using hlift
      let w : W := ⟨∑ i : ι, (v i).1 • b i, fun j => by
        rw [map_sum, finsupp_sum_apply]
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
          Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact (v j).2⟩
      refine ⟨U.mkQ w, ?_⟩
      ext i
      change ((shiftSubmodule k c).comap (shiftSubmodule k a).subtype).mkQ
        ⟨b.repr w.1 i, w.2 i⟩ = q i
      have hw_repr : (⟨b.repr w.1 i, w.2 i⟩ : shiftSubmodule k a) = v i := by
        ext : 1
        change b.repr (∑ j : ι, (v j).1 • b j) i = (v i).1
        rw [map_sum, finsupp_sum_apply]
        simp [Finsupp.single_apply]
      rw [hw_repr, hv i]
  exact LinearEquiv.ofBijective fwd hbij

theorem basisShiftQuotEquiv_mk
    {k : Type u} [Field k] {E : Type v} [CommRing E]
    [Algebra (LaurentSeries k) E] [Module k E]
    (hsmul : ∀ (c : k) (x : E), c • x = (single 0 c : LaurentSeries k) • x)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (LaurentSeries k) E) (a c : ℤ)
    (w : basisShiftSubmodule hsmul b a) (i : ι) :
    basisShiftQuotEquiv hsmul b a c
      (((basisShiftSubmodule hsmul b c).comap (basisShiftSubmodule hsmul b a).subtype).mkQ w) i =
      ((shiftSubmodule k c).comap (shiftSubmodule k a).subtype).mkQ ⟨b.repr w.1 i, w.2 i⟩ :=
  rfl

private theorem basisLattice_hTU
    {k : Type u} [Field k] {E : Type v} [CommRing E]
    [Algebra (LaurentSeries k) E] [Module k E]
    (hsmul : ∀ (c : k) (x : E), c • x = (single 0 c : LaurentSeries k) • x)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (LaurentSeries k) E)
    (g : E) (M : ℕ)
    (hg : ∀ i j : ι, Algebra.leftMulMatrix b g i j ∈ shiftSubmodule k (-(M : ℤ)))
    (u : E) (hu : u ∈ basisShiftSubmodule hsmul b (M : ℤ)) :
    (extMulLeft hsmul g ∘ₗ basisPowProj hsmul b ∘ₗ
        extMulLeft hsmul (algebraMap (LaurentSeries k) E (single 1 1)) -
      basisPowProj hsmul b ∘ₗ extMulLeft hsmul g ∘ₗ
        extMulLeft hsmul (algebraMap (LaurentSeries k) E (single 1 1))) u = 0 := by
  let X_E : E := algebraMap (LaurentSeries k) E (single 1 1)
  let A : E →ₗ[k] E := extMulLeft hsmul g
  let B : E →ₗ[k] E := extMulLeft hsmul X_E
  let π₂ : E →ₗ[k] E := basisPowProj hsmul b
  have hX : (single 1 (1 : k) : LaurentSeries k) ∈ powSubmodule k := by
    rw [mem_shiftSubmodule_iff]; intro n hn; rw [HahnSeries.coeff_single_of_ne (by omega)]
  have hBu_repr : ∀ i, b.repr (B u) i = (single 1 (1 : k)) * b.repr u i := fun i => by
    change b.repr (algebraMap (LaurentSeries k) E (single 1 1) * u) i = _
    rw [← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hBu_mem : ∀ i, b.repr (B u) i ∈ powSubmodule k := fun i => by
    rw [hBu_repr i]
    simpa using mul_mem_shiftSubmodule hX (shiftSubmodule_anti (by omega : (0 : ℤ) ≤ M) (hu i))
  have hπBu : π₂ (B u) = B u := by
    change ∑ i : ι, powProj k (b.repr (B u) i) • b i = B u
    simp_rw [fun i => powProj_eq_self (hBu_mem i)]
    exact b.sum_repr (B u)
  have hABu_repr : ∀ i, b.repr (A (B u)) i =
      ∑ j : ι, Algebra.leftMulMatrix b g i j * b.repr (B u) j := fun i => by
    change b.repr (g * B u) i = _
    conv_lhs => rw [← b.sum_repr (B u)]
    rw [Finset.mul_sum, map_sum, finsupp_sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
      leftMulMatrix_eq]
  have hABu_mem : ∀ i, b.repr (A (B u)) i ∈ powSubmodule k := fun i => by
    rw [hABu_repr i]
    refine (powSubmodule k).sum_mem fun j _ => ?_
    rw [hBu_repr j]
    have hgj : Algebra.leftMulMatrix b g i j * b.repr u j ∈ powSubmodule k := by
      simpa using mul_mem_shiftSubmodule (hg i j) (hu j)
    simpa [mul_left_comm] using mul_mem_shiftSubmodule hX hgj
  have hπABu : π₂ (A (B u)) = A (B u) := by
    change ∑ i : ι, powProj k (b.repr (A (B u)) i) • b i = A (B u)
    simp_rw [fun i => powProj_eq_self (hABu_mem i)]
    exact b.sum_repr (A (B u))
  change A (π₂ (B u)) - π₂ (A (B u)) = 0
  rw [hπBu, hπABu, sub_self]

private theorem basisLattice_hTW
    {k : Type u} [Field k] {E : Type v} [CommRing E]
    [Algebra (LaurentSeries k) E] [Module k E]
    (hsmul : ∀ (c : k) (x : E), c • x = (single 0 c : LaurentSeries k) • x)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (LaurentSeries k) E)
    (g : E) (M : ℕ)
    (hg : ∀ i j : ι, Algebra.leftMulMatrix b g i j ∈ shiftSubmodule k (-(M : ℤ)))
    (w : E) (_hw : w ∈ basisShiftSubmodule hsmul b (-(M : ℤ))) :
    (extMulLeft hsmul g ∘ₗ basisPowProj hsmul b ∘ₗ
        extMulLeft hsmul (algebraMap (LaurentSeries k) E (single 1 1)) -
      basisPowProj hsmul b ∘ₗ extMulLeft hsmul g ∘ₗ
        extMulLeft hsmul (algebraMap (LaurentSeries k) E (single 1 1))) w ∈
      basisShiftSubmodule hsmul b (-(M : ℤ)) := by
  let X_E : E := algebraMap (LaurentSeries k) E (single 1 1)
  let A : E →ₗ[k] E := extMulLeft hsmul g
  let B : E →ₗ[k] E := extMulLeft hsmul X_E
  let π₂ : E →ₗ[k] E := basisPowProj hsmul b
  intro i
  have hAπ : b.repr (A (π₂ (B w))) i ∈ shiftSubmodule k (-(M : ℤ)) := by
    change b.repr (g * ∑ j : ι, powProj k (b.repr (B w) j) • b j) i ∈ _
    rw [Finset.mul_sum, map_sum, finsupp_sum_apply]
    refine (shiftSubmodule k (-(M : ℤ))).sum_mem fun j _ => ?_
    rw [mul_smul_comm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
      leftMulMatrix_eq]
    simpa using mul_mem_shiftSubmodule (hg i j) (powProj_mem _)
  have hπA : b.repr (π₂ (A (B w))) i ∈ shiftSubmodule k (-(M : ℤ)) := by
    change b.repr (∑ j : ι, powProj k (b.repr (A (B w)) j) • b j) i ∈ _
    rw [map_sum, finsupp_sum_apply]
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact shiftSubmodule_anti (by omega : -(M : ℤ) ≤ 0) (powProj_mem _)
  change b.repr (A (π₂ (B w)) - π₂ (A (B w))) i ∈ _
  rw [map_sub, Finsupp.coe_sub, Pi.sub_apply]
  exact (shiftSubmodule k (-(M : ℤ))).sub_mem hAπ hπA

/-- **Diagonal block trace computation on the basis lattice**:
For any `g : E` with matrix `(a_{ij})` over `k⸨X⸩` in the basis `b`, the Tate commutator trace of
`([M_g, basisPowProj b] ∘ M_X)` on `basisShiftSubmodule b (-M) ⧸ basisShiftSubmodule b M`
equals `Res_X(Tr_{E / k⸨X⸩}(g))`. -/
theorem tateWindowTrace_basisLattice_eq_residue_trace
    {k : Type u} [Field k] {E : Type v} [CommRing E]
    [Algebra (LaurentSeries k) E] [Module k E]
    (hsmul : ∀ (c : k) (x : E), c • x = (single 0 c : LaurentSeries k) • x)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (LaurentSeries k) E)
    (g : E) (M : ℕ)
    (hg : ∀ i j : ι, Algebra.leftMulMatrix b g i j ∈ shiftSubmodule k (-(M : ℤ))) :
    let X_E : E := algebraMap (LaurentSeries k) E (single 1 1)
    let A : E →ₗ[k] E := extMulLeft hsmul g
    let B : E →ₗ[k] E := extMulLeft hsmul X_E
    let π₂ : E →ₗ[k] E := basisPowProj hsmul b
    let T := A ∘ₗ π₂ ∘ₗ B - π₂ ∘ₗ A ∘ₗ B
    tateWindowTrace k (basisShiftSubmodule hsmul b (M : ℤ))
      (basisShiftSubmodule hsmul b (-(M : ℤ))) T
      (basisLattice_hTU hsmul b g M hg)
      (basisLattice_hTW hsmul b g M hg) =
      laurentResidue k (Algebra.trace (LaurentSeries k) E g) := by
  intro X_E A B π₂ T
  set Q := shiftSubmodule k (-(M : ℤ)) ⧸
    (shiftSubmodule k (M : ℤ)).comap (shiftSubmodule k (-(M : ℤ))).subtype
  set W := basisShiftSubmodule hsmul b (-(M : ℤ))
  set U : Submodule k W := (basisShiftSubmodule hsmul b (M : ℤ)).comap W.subtype
  have hcoord : ∀ (i : ι) (x : E),
      b.repr (T x) i =
        ∑ j : ι,
          (Algebra.leftMulMatrix b g i j * powProj k (single 1 1 * b.repr x j) -
            powProj k (Algebra.leftMulMatrix b g i j * (single 1 1 * b.repr x j))) := by
    intro i x
    have hBx : ∀ j, b.repr (B x) j = single 1 1 * b.repr x j := fun j => by
      change b.repr (algebraMap (LaurentSeries k) E (single 1 1) * x) j = _
      rw [← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    have h1 : b.repr (A (π₂ (B x))) i =
        ∑ j : ι, Algebra.leftMulMatrix b g i j * powProj k (single 1 1 * b.repr x j) := by
      change b.repr (g * ∑ j : ι, powProj k (b.repr (B x) j) • b j) i = _
      rw [Finset.mul_sum, map_sum, finsupp_sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hBx j, mul_comm,
        leftMulMatrix_eq]
    have h2 : b.repr (π₂ (A (B x))) i =
        ∑ j : ι, powProj k (Algebra.leftMulMatrix b g i j * (single 1 1 * b.repr x j)) := by
      change b.repr (∑ j : ι, powProj k (b.repr (A (B x)) j) • b j) i = _
      rw [map_sum, finsupp_sum_apply]
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hABx : b.repr (A (B x)) i =
          ∑ j : ι, Algebra.leftMulMatrix b g i j * (single 1 1 * b.repr x j) := by
        change b.repr (g * B x) i = _
        conv_lhs => rw [← b.sum_repr (B x)]
        rw [Finset.mul_sum, map_sum, finsupp_sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hBx j, mul_comm,
          leftMulMatrix_eq]
      rw [hABx, map_sum]
    change b.repr (A (π₂ (B x)) - π₂ (A (B x))) i = _
    rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, h1, h2, ← Finset.sum_sub_distrib]
  let e : (W ⧸ U) ≃ₗ[k] (ι → Q) := basisShiftQuotEquiv hsmul b (-(M : ℤ)) (M : ℤ)
  unfold tateWindowTrace
  rw [← LinearMap.trace_conj' _ e]
  let bQ := shiftQuotBasis k (-(M : ℤ)) (M : ℤ)
  let bPi : Module.Basis (ι × Finset.Ico (-(M : ℤ)) (M : ℤ)) k (ι → Q) :=
    Module.Basis.ofRepr
      (((LinearEquiv.piCongrRight fun _ : ι => bQ.repr).trans
        (Finsupp.linearEquivFunOnFinite k _ ι).symm).trans
        (Finsupp.curryLinearEquiv k).symm)
  rw [LinearMap.trace_eq_matrix_trace k bPi, Matrix.trace, Fintype.sum_prod_type]
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,
    ← tateWindowTrace_laurentSeries_single_one (Algebra.leftMulMatrix b g i i) M (hg i i)]
  unfold tateWindowTrace
  rw [LinearMap.trace_eq_matrix_trace k bQ, Matrix.trace]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearEquiv.conj_apply,
    LinearMap.comp_apply]
  have hbPi_repr : ∀ (f : ι → Q) (j : ι) (m : Finset.Ico (-(M : ℤ)) (M : ℤ)),
      bPi.repr f (j, m) = bQ.repr (f j) m := fun _ _ _ => rfl
  have hbPi_apply : bPi (i, n) = Pi.single i (bQ n) := by
    apply bPi.repr.injective
    ext ⟨j, m⟩
    rw [Module.Basis.repr_self, hbPi_repr]
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same, Module.Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq,
        true_and]
    · simp [hij]
  rw [hbPi_apply, hbPi_repr]
  let w_in : W := ⟨(single n.1 (1 : k) : LaurentSeries k) • b i, fun j => by
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs
    · exact single_mem_shiftSubmodule n
    · exact (shiftSubmodule k (-(M : ℤ))).zero_mem⟩
  have he_symm : e.symm (Pi.single i (bQ n)) = U.mkQ w_in := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    symm
    rw [show e (U.mkQ w_in) j =
      ((shiftSubmodule k (M : ℤ)).comap (shiftSubmodule k (-(M : ℤ))).subtype).mkQ
        ⟨b.repr w_in.1 j, w_in.2 j⟩ from basisShiftQuotEquiv_mk hsmul b (-(M : ℤ)) (M : ℤ) w_in j]
    by_cases hji : j = i
    · subst hji
      rw [Pi.single_eq_same, shiftQuotBasis_apply]
      congr 1; apply Subtype.ext
      change b.repr ((single n.1 (1 : k) : LaurentSeries k) • b j) j = single n.1 1
      simp
    · rw [Pi.single_eq_of_ne hji, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change b.repr ((single n.1 (1 : k) : LaurentSeries k) • b i) j ∈ shiftSubmodule k (M : ℤ)
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hji, smul_zero]
      exact (shiftSubmodule k (M : ℤ)).zero_mem
  simp only [LinearEquiv.coe_coe]
  rw [he_symm,
    show U.mkQ w_in = ((basisShiftSubmodule hsmul b (M : ℤ)).comap
      (basisShiftSubmodule hsmul b (-(M : ℤ))).subtype).mkQ w_in from rfl,
    tateWindowMap_mk]
  congr 2
  rw [show e (((basisShiftSubmodule hsmul b (M : ℤ)).comap
        (basisShiftSubmodule hsmul b (-(M : ℤ))).subtype).mkQ
        ⟨T w_in.1, basisLattice_hTW hsmul b g M hg w_in.1 w_in.2⟩) i =
      ((shiftSubmodule k (M : ℤ)).comap (shiftSubmodule k (-(M : ℤ))).subtype).mkQ
        ⟨b.repr (T w_in.1) i, basisLattice_hTW hsmul b g M hg w_in.1 w_in.2 i⟩ from
        basisShiftQuotEquiv_mk hsmul b (-(M : ℤ)) (M : ℤ)
          ⟨T w_in.1, basisLattice_hTW hsmul b g M hg w_in.1 w_in.2⟩ i]
  rw [shiftQuotBasis_apply, tateWindowMap_mk]
  congr 1; apply Subtype.ext
  change b.repr (T w_in.1) i = _
  rw [hcoord i w_in.1]
  rw [Finset.sum_eq_single i]
  · have hrepr : b.repr w_in.1 i = single n.1 1 := by
      change b.repr ((single n.1 (1 : k) : LaurentSeries k) • b i) i = _; simp
    rw [hrepr]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, laurentMulLeft_apply]
  · intro j _ hji
    have hrepr : b.repr w_in.1 j = 0 := by
      change b.repr ((single n.1 (1 : k) : LaurentSeries k) • b i) j = _
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hji, smul_zero]
    rw [hrepr, mul_zero, map_zero, mul_zero, map_zero, sub_self]
  · intro hni; exact (hni (Finset.mem_univ i)).elim

/-- **Tate's Trace Formula for Residues `(R6)` (Tate 1968)** on finite extensions of Laurent series
fields `kL⸨s⸩ / k⸨X⸩` with commensurable `k⸨X⸩`-basis lattice `L₂`. -/
theorem tate_trace_formula_laurent
    {k : Type u} {kL : Type v} [Field k] [Field kL] [Algebra k kL] [Module.Finite k kL]
    [Algebra (LaurentSeries k) (LaurentSeries kL)]
    (hsmul : ∀ (c : k) (x : LaurentSeries kL),
      c • x = (single 0 c : LaurentSeries k) • x)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (LaurentSeries k) (LaurentSeries kL))
    (ht₀_pos : (0 : WithTop ℤ) < (algebraMap (LaurentSeries k) (LaurentSeries kL) (single 1 1)).orderTop)
    (hcomm_upper : ∃ K : ℕ, basisShiftSubmodule hsmul b 0 ≤ (shiftSubmodule kL (-(K : ℤ))).restrictScalars k)
    (hcomm_lower : ∃ K : ℕ, (shiftSubmodule kL (K : ℤ)).restrictScalars k ≤ basisShiftSubmodule hsmul b 0)
    (g : LaurentSeries kL) :
    let t₀ := algebraMap (LaurentSeries k) (LaurentSeries kL) (single 1 1)
    Algebra.trace k kL (laurentResidue kL (g * LaurentSeries.derivative kL t₀)) =
      laurentResidue k (Algebra.trace (LaurentSeries k) (LaurentSeries kL) g) := by
  intro t₀
  have ht₀_mem : t₀ ∈ powSubmodule kL := mem_shiftSubmodule_def.mpr (le_of_lt ht₀_pos)
  have ht₀_ne : t₀ ≠ 0 := by
    have hXne : (single 1 (1 : k) : LaurentSeries k) ≠ 0 :=
      HahnSeries.single_ne_zero one_ne_zero
    exact map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective _)
      (mem_nonZeroDivisors_of_ne_zero hXne)
  set e : ℤ := t₀.order
  have he_top : t₀.orderTop = (e : WithTop ℤ) := orderTop_eq_order_of_ne_zero ht₀_ne
  have he_pos : 1 ≤ e := by
    have h0 : (0 : WithTop ℤ) < (e : WithTop ℤ) := he_top ▸ ht₀_pos
    exact WithTop.coe_lt_coe.mp h0
  obtain ⟨K₁, hK₁⟩ := hcomm_upper
  obtain ⟨K₂, hK₂⟩ := hcomm_lower
  have hsingle_zpow : ∀ m : ℤ,
      algebraMap (LaurentSeries k) (LaurentSeries kL) (single m 1) = t₀ ^ m := by
    intro m
    have h1 : (single m (1 : k) : LaurentSeries k) = (single 1 1) ^ m := by
      cases m with
      | ofNat n =>
        simp [HahnSeries.single_pow]
      | negSucc n =>
        rw [zpow_negSucc, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
        symm
        apply inv_eq_of_mul_eq_one_right
        rw [HahnSeries.single_mul_single, one_mul]
        have : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
        rw [this, HahnSeries.single_zero_one]
    rw [h1, map_zpow₀]
  have ht₀_pow_order : ∀ n : ℕ, (t₀ ^ n).orderTop = (((n : ℤ) * e : ℤ) : WithTop ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, HahnSeries.orderTop_mul, ih, he_top, ← WithTop.coe_add]
      exact congrArg WithTop.some (by push_cast; ring)
  have ht₀_zpow_order : ∀ m : ℤ, (t₀ ^ m).orderTop = ((m * e : ℤ) : WithTop ℤ) := by
    intro m
    cases m with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact ht₀_pow_order n
    | negSucc n =>
      rw [zpow_negSucc]
      have hne : t₀ ^ (n + 1) ≠ 0 := pow_ne_zero _ ht₀_ne
      have hinv_ne : (t₀ ^ (n + 1))⁻¹ ≠ 0 := inv_ne_zero hne
      have hmul := HahnSeries.orderTop_mul (t₀ ^ (n + 1)) (t₀ ^ (n + 1))⁻¹
      rw [mul_inv_cancel₀ hne, HahnSeries.orderTop_one, ht₀_pow_order (n + 1),
        orderTop_eq_order_of_ne_zero hinv_ne, ← WithTop.coe_add] at hmul
      have hsum : ((n + 1 : ℕ) : ℤ) * e + (t₀ ^ (n + 1))⁻¹.order = 0 :=
        WithTop.coe_injective (by simpa using hmul.symm)
      rw [orderTop_eq_order_of_ne_zero hinv_ne]
      apply congrArg WithTop.some
      have hns : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
      rw [hns]; linarith
  have hbasis_upper : ∀ m : ℤ,
      basisShiftSubmodule hsmul b m ≤ (shiftSubmodule kL (m * e - K₁)).restrictScalars k := by
    intro m x hx
    have hx0 : t₀ ^ (-m) * x ∈ basisShiftSubmodule hsmul b 0 := by
      intro i
      rw [← hsingle_zpow (-m), ← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      have hsm : (single (-m) (1 : k) : LaurentSeries k) ∈ shiftSubmodule k (-m) := by
        rw [mem_shiftSubmodule_iff]; intro n hn; rw [HahnSeries.coeff_single_of_ne (by omega)]
      simpa using mul_mem_shiftSubmodule hsm (hx i)
    have h1 : t₀ ^ (-m) * x ∈ shiftSubmodule kL (-(K₁ : ℤ)) := hK₁ hx0
    have h2 : t₀ ^ m * (t₀ ^ (-m) * x) = x := by
      rw [← mul_assoc, ← zpow_add₀ ht₀_ne, add_neg_cancel, zpow_zero, one_mul]
    rw [← h2]
    have hm_mem : t₀ ^ m ∈ shiftSubmodule kL (m * e) :=
      mem_shiftSubmodule_def.mpr (ht₀_zpow_order m).ge
    simpa [sub_eq_add_neg] using mul_mem_shiftSubmodule hm_mem h1
  have hbasis_lower : ∀ m : ℤ,
      (shiftSubmodule kL (m * e + K₂)).restrictScalars k ≤ basisShiftSubmodule hsmul b m := by
    intro m y hy
    have hy0 : t₀ ^ (-m) * y ∈ shiftSubmodule kL (K₂ : ℤ) := by
      have hm_mem : t₀ ^ (-m) ∈ shiftSubmodule kL ((-m) * e) :=
        mem_shiftSubmodule_def.mpr (ht₀_zpow_order (-m)).ge
      have hmul := mul_mem_shiftSubmodule hm_mem hy
      have heq : (-m) * e + (m * e + (K₂ : ℤ)) = (K₂ : ℤ) := by ring
      rwa [heq] at hmul
    have hyb : t₀ ^ (-m) * y ∈ basisShiftSubmodule hsmul b 0 := hK₂ hy0
    have h2 : t₀ ^ m * (t₀ ^ (-m) * y) = y := by
      rw [← mul_assoc, ← zpow_add₀ ht₀_ne, add_neg_cancel, zpow_zero, one_mul]
    rw [← h2]
    intro i
    rw [← hsingle_zpow m, ← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    have hsm : (single m (1 : k) : LaurentSeries k) ∈ shiftSubmodule k m := by
      rw [mem_shiftSubmodule_iff]; intro n hn; rw [HahnSeries.coeff_single_of_ne (by omega)]
    simpa using mul_mem_shiftSubmodule hsm (hyb i)
  have hM_g : ∃ Mg : ℕ, g ∈ shiftSubmodule kL (-(Mg : ℤ)) := by
    by_cases hg0 : g = 0
    · exact ⟨0, by simp [hg0]⟩
    · refine ⟨(-g.order).toNat, ?_⟩
      rw [mem_shiftSubmodule_def, orderTop_eq_order_of_ne_zero hg0, WithTop.coe_le_coe]
      omega
  obtain ⟨Mg, hMg⟩ := hM_g
  have hM_mat : ∃ Mmat : ℕ, ∀ i j : ι,
      Algebra.leftMulMatrix b g i j ∈ shiftSubmodule k (-(Mmat : ℤ)) := by
    classical
    refine ⟨Finset.univ.sup fun p : ι × ι =>
      if Algebra.leftMulMatrix b g p.1 p.2 = 0 then 0
      else (-(Algebra.leftMulMatrix b g p.1 p.2).order).toNat, fun i j => ?_⟩
    by_cases h0 : Algebra.leftMulMatrix b g i j = 0
    · simp [h0]
    · have hle : (-(Algebra.leftMulMatrix b g i j).order).toNat ≤
          Finset.univ.sup (fun p : ι × ι =>
            if Algebra.leftMulMatrix b g p.1 p.2 = 0 then 0
            else (-(Algebra.leftMulMatrix b g p.1 p.2).order).toNat) := by
        have := Finset.le_sup (f := fun p : ι × ι =>
          if Algebra.leftMulMatrix b g p.1 p.2 = 0 then 0
          else (-(Algebra.leftMulMatrix b g p.1 p.2).order).toNat)
          (Finset.mem_univ (i, j))
        simpa [h0] using this
      rw [mem_shiftSubmodule_def, orderTop_eq_order_of_ne_zero h0, WithTop.coe_le_coe]
      omega
  obtain ⟨Mmat, hMmat⟩ := hM_mat
  set M : ℕ := max Mg Mmat
  have hg_M : g ∈ shiftSubmodule kL (-(M : ℤ)) :=
    shiftSubmodule_anti (by omega) hMg
  have hmat_M : ∀ i j : ι, Algebra.leftMulMatrix b g i j ∈ shiftSubmodule k (-(M : ℤ)) :=
    fun i j => shiftSubmodule_anti (by omega) (hMmat i j)
  set A : LaurentSeries kL →ₗ[k] LaurentSeries kL := extMulLeft hsmul g
  set B : LaurentSeries kL →ₗ[k] LaurentSeries kL := extMulLeft hsmul t₀
  have hcommAB : A ∘ₗ B = B ∘ₗ A := by
    apply LinearMap.ext; intro x; change g * (t₀ * x) = t₀ * (g * x); ring
  set L₁ : Submodule k (LaurentSeries kL) := (powSubmodule kL).restrictScalars k
  set L₂ : Submodule k (LaurentSeries kL) := basisShiftSubmodule hsmul b 0
  set L₃ : Submodule k (LaurentSeries kL) := L₁ ⊓ L₂
  set π₁ : LaurentSeries kL →ₗ[k] LaurentSeries kL := (powProj kL).restrictScalars k
  set π₂ : LaurentSeries kL →ₗ[k] LaurentSeries kL := basisPowProj hsmul b
  obtain ⟨C₃, hC₃⟩ := Submodule.exists_isCompl L₃
  let π₃ : LaurentSeries kL →ₗ[k] LaurentSeries kL := L₃.subtype ∘ₗ L₃.projectionOnto C₃ hC₃
  have hπ₁_id : ∀ x ∈ L₁, π₁ x = x := fun x hx => powProj_eq_self hx
  have hπ₁_mem : ∀ x, π₁ x ∈ L₁ := fun x => powProj_mem x
  have hπ₂_id : ∀ x ∈ L₂, π₂ x = x := fun x hx => by
    change ∑ i : ι, powProj k (b.repr x i) • b i = x
    simp_rw [fun i => powProj_eq_self (hx i)]
    exact b.sum_repr x
  have hπ₂_mem : ∀ x, π₂ x ∈ L₂ := fun x i => by
    change b.repr (∑ j : ι, powProj k (b.repr x j) • b j) i ∈ powSubmodule k
    rw [map_sum, finsupp_sum_apply]
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact powProj_mem _
  have hπ₃_id : ∀ x ∈ L₃, π₃ x = x := fun x hx => by
    change (L₃.projectionOnto C₃ hC₃ x : LaurentSeries kL) = x
    have h := Submodule.projectionOnto_apply_left hC₃ ⟨x, hx⟩
    exact congrArg Subtype.val h
  have hπ₃_mem : ∀ x, π₃ x ∈ L₃ := fun x => (L₃.projectionOnto C₃ hC₃ x).2
  have hBL₁ : ∀ x ∈ L₁, B x ∈ L₁ := fun x hx => by
    simpa [B, L₁] using mul_mem_shiftSubmodule ht₀_mem hx
  have hBL₂ : ∀ x ∈ L₂, B x ∈ L₂ := fun x hx i => by
    have hX : (single 1 (1 : k) : LaurentSeries k) ∈ powSubmodule k := by
      rw [mem_shiftSubmodule_iff]; intro n hn; rw [HahnSeries.coeff_single_of_ne (by omega)]
    have hBx : b.repr (B x) i = single 1 1 * b.repr x i := by
      change b.repr (algebraMap (LaurentSeries k) (LaurentSeries kL) (single 1 1) * x) i = _
      rw [← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hBx]
    simpa using mul_mem_shiftSubmodule hX (hx i)
  have hBL₃ : ∀ x ∈ L₃, B x ∈ L₃ := fun x hx => ⟨hBL₁ x hx.1, hBL₂ x hx.2⟩
  set N_all : ℤ := (M : ℤ) * e + (K₁ : ℤ) + (K₂ : ℤ) + (M : ℤ)
  have hMe_ge : (M : ℤ) ≤ (M : ℤ) * e := by nlinarith
  have hN_nonneg : 0 ≤ N_all := by
    have : 0 ≤ (M : ℤ) := Nat.cast_nonneg M
    have : 0 ≤ (K₁ : ℤ) := Nat.cast_nonneg K₁
    have : 0 ≤ (K₂ : ℤ) := Nat.cast_nonneg K₂
    linarith
  set U_all : Submodule k (LaurentSeries kL) := (shiftSubmodule kL N_all).restrictScalars k
  set W_all : Submodule k (LaurentSeries kL) := (shiftSubmodule kL (-N_all)).restrictScalars k
  have hfin_kL : FiniteDimensional kL
      (shiftSubmodule kL (-N_all) ⧸
        (shiftSubmodule kL N_all).comap (shiftSubmodule kL (-N_all)).subtype) :=
    finiteDimensional_shiftQuot kL (-N_all) N_all
  have : FiniteDimensional k (W_all ⧸ U_all.comap W_all.subtype) := by
    let eQ : (W_all ⧸ U_all.comap W_all.subtype) ≃ₗ[k]
        (shiftSubmodule kL (-N_all) ⧸
          (shiftSubmodule kL N_all).comap (shiftSubmodule kL (-N_all)).subtype) :=
      LinearEquiv.refl k _
    have : Module.Finite k
        (shiftSubmodule kL (-N_all) ⧸
          (shiftSubmodule kL N_all).comap (shiftSubmodule kL (-N_all)).subtype) :=
      Module.Finite.trans kL _
    exact Module.Finite.equiv eQ.symm
  have hU_le_sM : U_all ≤ (shiftSubmodule kL (M : ℤ)).restrictScalars k :=
    fun _ hx => shiftSubmodule_anti (by linarith [Nat.cast_nonneg (α := ℤ) K₁, Nat.cast_nonneg (α := ℤ) K₂, hMe_ge]) hx
  have hsM_le_W : (shiftSubmodule kL (-(M : ℤ))).restrictScalars k ≤ W_all :=
    fun _ hx => shiftSubmodule_anti (by linarith [Nat.cast_nonneg (α := ℤ) K₁, Nat.cast_nonneg (α := ℤ) K₂, hMe_ge]) hx
  have hU_le_bM : U_all ≤ basisShiftSubmodule hsmul b (M : ℤ) :=
    le_trans (fun _ hx => shiftSubmodule_anti
      (by linarith [Nat.cast_nonneg (α := ℤ) K₁, Nat.cast_nonneg (α := ℤ) M]) hx)
      (hbasis_lower (M : ℤ))
  have hbM_le_W : basisShiftSubmodule hsmul b (-(M : ℤ)) ≤ W_all :=
    le_trans (hbasis_upper (-(M : ℤ))) (fun _ hx => shiftSubmodule_anti
      (by linarith [Nat.cast_nonneg (α := ℤ) K₂, Nat.cast_nonneg (α := ℤ) M]) hx)
  have hU_le_L₃ : U_all ≤ L₃ :=
    le_inf (fun _ hx => shiftSubmodule_anti (by linarith) hx)
      (le_trans (fun _ hx => shiftSubmodule_anti
        (by linarith [Nat.cast_nonneg (α := ℤ) K₁, Nat.cast_nonneg (α := ℤ) M, hMe_ge]) hx) hK₂)
  have hL₁_le_W : L₁ ≤ W_all := fun _ hx => shiftSubmodule_anti (by linarith) hx
  have hL₂_le_W : L₂ ≤ W_all :=
    le_trans hK₁ (fun _ hx => shiftSubmodule_anti
      (by linarith [Nat.cast_nonneg (α := ℤ) K₂, Nat.cast_nonneg (α := ℤ) M, hMe_ge]) hx)
  have hAU_L₃ : ∀ u ∈ U_all, A u ∈ L₃ := fun u hu => by
    have hAu_ord : A u ∈ shiftSubmodule kL (K₂ : ℤ) := by
      have hmul := mul_mem_shiftSubmodule hg_M hu
      exact shiftSubmodule_anti
        (by linarith [Nat.cast_nonneg (α := ℤ) K₁, Nat.cast_nonneg (α := ℤ) M, hMe_ge]) hmul
    exact ⟨shiftSubmodule_anti (by omega) hAu_ord, hK₂ hAu_ord⟩
  have hAL₁_W : ∀ x ∈ L₁, A x ∈ W_all := fun x hx =>
    hsM_le_W (by simpa [A] using mul_mem_shiftSubmodule hg_M hx)
  have hAL₂_W : ∀ x ∈ L₂, A x ∈ W_all := fun x hx => by
    have hx1 : x ∈ shiftSubmodule kL (-(K₁ : ℤ)) := hK₁ hx
    have hmul := mul_mem_shiftSubmodule hg_M hx1
    exact shiftSubmodule_anti
      (by linarith [Nat.cast_nonneg (α := ℤ) K₂, Nat.cast_nonneg (α := ℤ) M, hMe_ge]) hmul
  set T₁ : LaurentSeries kL →ₗ[k] LaurentSeries kL := A ∘ₗ π₁ ∘ₗ B - π₁ ∘ₗ A ∘ₗ B
  set T₂ : LaurentSeries kL →ₗ[k] LaurentSeries kL := A ∘ₗ π₂ ∘ₗ B - π₂ ∘ₗ A ∘ₗ B
  set T₃ : LaurentSeries kL →ₗ[k] LaurentSeries kL := A ∘ₗ π₃ ∘ₗ B - π₃ ∘ₗ A ∘ₗ B
  have hT₁_sU : ∀ u ∈ (shiftSubmodule kL (M : ℤ)).restrictScalars k, T₁ u = 0 := fun u hu => by
    have hBu : t₀ * u ∈ powSubmodule kL := by
      simpa using mul_mem_shiftSubmodule ht₀_mem (shiftSubmodule_anti (by omega : (0 : ℤ) ≤ M) hu)
    have hgBu : g * (t₀ * u) ∈ powSubmodule kL := by
      have hgu : g * u ∈ powSubmodule kL := by simpa using mul_mem_shiftSubmodule hg_M hu
      simpa [mul_left_comm] using mul_mem_shiftSubmodule ht₀_mem hgu
    simp [T₁, A, B, π₁, powProj_eq_self hBu, powProj_eq_self hgBu]
  have hT₁_sW : ∀ w ∈ W_all, T₁ w ∈ (shiftSubmodule kL (-(M : ℤ))).restrictScalars k := fun w _ =>
    (shiftSubmodule kL (-(M : ℤ))).sub_mem
      (by simpa [A, B, π₁] using mul_mem_shiftSubmodule hg_M (powProj_mem (t₀ * w)))
      (shiftSubmodule_anti (by omega : -(M : ℤ) ≤ 0) (powProj_mem _))
  have hstep1 :
      Algebra.trace k kL (laurentResidue kL (g * LaurentSeries.derivative kL t₀)) =
        tateWindowTrace k
          ((shiftSubmodule kL (M : ℤ)).restrictScalars k)
          ((shiftSubmodule kL (-(M : ℤ))).restrictScalars k) T₁
          hT₁_sU (fun w hw => hT₁_sW w (hsM_le_W hw)) := by
    have hfinM : FiniteDimensional kL
        (shiftSubmodule kL (-(M : ℤ)) ⧸
          (shiftSubmodule kL (M : ℤ)).comap (shiftSubmodule kL (-(M : ℤ))).subtype) :=
      finiteDimensional_shiftQuot kL (-(M : ℤ)) (M : ℤ)
    rw [← tateWindowTrace_laurentSeries_eq_residue g t₀ M hg_M ht₀_mem]
    unfold tateWindowTrace
    rw [← trace_restrictScalars_eq_algTrace_trace]
    rfl
  have hstep2 := tateWindowTrace_mono hU_le_sM hsM_le_W T₁ hT₁_sU hT₁_sW
  have hstep3 :=
    tateCommutatorTrace_eq_of_sublattice hU_le_L₃ inf_le_left hL₁_le_W
      A B hcommAB hBL₁ hBL₃ hAU_L₃ hAL₁_W π₁ π₃ hπ₁_id hπ₁_mem hπ₃_id hπ₃_mem
  have hstep4 :=
    tateCommutatorTrace_eq_of_sublattice hU_le_L₃ inf_le_right hL₂_le_W
      A B hcommAB hBL₂ hBL₃ hAU_L₃ hAL₂_W π₂ π₃ hπ₂_id hπ₂_mem hπ₃_id hπ₃_mem
  have hT₂_bU : ∀ u ∈ basisShiftSubmodule hsmul b (M : ℤ), T₂ u = 0 := fun u hu => by
    have hX : (single 1 (1 : k) : LaurentSeries k) ∈ powSubmodule k := by
      rw [mem_shiftSubmodule_iff]; intro n hn; rw [HahnSeries.coeff_single_of_ne (by omega)]
    have hBu_repr : ∀ i, b.repr (B u) i = single 1 1 * b.repr u i := fun i => by
      change b.repr (algebraMap (LaurentSeries k) (LaurentSeries kL) (single 1 1) * u) i = _
      rw [← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hBu_mem : B u ∈ L₂ := fun i => by
      rw [hBu_repr i]
      simpa using mul_mem_shiftSubmodule hX (shiftSubmodule_anti (by omega : (0 : ℤ) ≤ M) (hu i))
    have hABu_mem : A (B u) ∈ L₂ := fun i => by
      have hABu_eq : b.repr (A (B u)) i =
          ∑ j : ι, Algebra.leftMulMatrix b g i j * b.repr (B u) j := by
        change b.repr (g * B u) i = _
        conv_lhs => rw [← b.sum_repr (B u)]
        rw [Finset.mul_sum, map_sum, finsupp_sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
          leftMulMatrix_eq]
      rw [hABu_eq]
      refine (powSubmodule k).sum_mem fun j _ => ?_
      rw [hBu_repr j]
      have hgj : Algebra.leftMulMatrix b g i j * b.repr u j ∈ powSubmodule k := by
        simpa using mul_mem_shiftSubmodule (hmat_M i j) (hu j)
      simpa [mul_left_comm] using mul_mem_shiftSubmodule hX hgj
    simp [T₂, hπ₂_id _ hBu_mem, hπ₂_id _ hABu_mem]
  have hT₂_bW : ∀ w ∈ W_all, T₂ w ∈ basisShiftSubmodule hsmul b (-(M : ℤ)) := fun w _ i => by
    have hAπ : b.repr (A (π₂ (B w))) i ∈ shiftSubmodule k (-(M : ℤ)) := by
      change b.repr (g * ∑ j : ι, powProj k (b.repr (B w) j) • b j) i ∈ _
      rw [Finset.mul_sum, map_sum, finsupp_sum_apply]
      refine (shiftSubmodule k (-(M : ℤ))).sum_mem fun j _ => ?_
      rw [mul_smul_comm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
        leftMulMatrix_eq]
      simpa using mul_mem_shiftSubmodule (hmat_M i j) (powProj_mem _)
    have hπA : b.repr (π₂ (A (B w))) i ∈ shiftSubmodule k (-(M : ℤ)) :=
      shiftSubmodule_anti (by omega : -(M : ℤ) ≤ 0) (hπ₂_mem _ i)
    change b.repr (A (π₂ (B w)) - π₂ (A (B w))) i ∈ _
    rw [map_sub, Finsupp.coe_sub, Pi.sub_apply]
    exact (shiftSubmodule k (-(M : ℤ))).sub_mem hAπ hπA
  have hstep5 := tateWindowTrace_mono hU_le_bM hbM_le_W T₂ hT₂_bU hT₂_bW
  have hstep6 :
      tateWindowTrace k (basisShiftSubmodule hsmul b (M : ℤ))
        (basisShiftSubmodule hsmul b (-(M : ℤ))) T₂
        hT₂_bU (fun w hw => hT₂_bW w (hbM_le_W hw)) =
      laurentResidue k (Algebra.trace (LaurentSeries k) (LaurentSeries kL) g) :=
    tateWindowTrace_basisLattice_eq_residue_trace hsmul b g M hmat_M
  exact hstep1.trans (hstep2.symm.trans (hstep3.trans (hstep4.symm.trans (hstep5.trans hstep6))))

end TateTraceFormula

/-! ### Part 4: Cartier Fixed-Point Identity & Schmid–Witt Orthogonality in Char `p` -/

section SchmidWitt

variable {p : ℕ} [hp : Fact p.Prime]

/-- Characteristic `p` of `k⸨X⸩` inherited from `CharP k p`. -/
instance laurentCharP (k : Type u) [Field k] [CharP k p] : CharP (LaurentSeries k) p where
  cast_eq_zero_iff n := by
    have hcast : ∀ (r : ℕ) (m : ℤ),
        ((r : LaurentSeries k).coeff m) = if m = 0 then (r : k) else 0 := by
      intro r m
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.cast_succ, HahnSeries.coeff_add, ih, HahnSeries.coeff_one]
        split_ifs <;> simp
    constructor
    · intro h
      have hc0 := congrArg (fun f : LaurentSeries k => f.coeff 0) h
      rw [hcast n 0, ite_eq_left rfl, HahnSeries.coeff_zero] at hc0
      exact (CharP.cast_eq_zero_iff k p n).mp hc0
    · intro hdvd
      ext m
      rw [hcast n m, HahnSeries.coeff_zero, (CharP.cast_eq_zero_iff k p n).mpr hdvd]
      simp

private lemma embDomain_finset_sum {R : Type*} [AddCommMonoid R] {γ : Type*}
    (emb : ℤ ↪o ℤ) (s : Finset γ) (f : γ → LaurentSeries R) :
    HahnSeries.embDomain emb (∑ x ∈ s, f x) = ∑ x ∈ s, HahnSeries.embDomain emb (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HahnSeries.embDomain_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, HahnSeries.embDomain_add, ih, Finset.sum_insert hx]

private lemma sum_pow_prime {R : Type*} [CommRing R] [CharP R p] {γ : Type*}
    (s : Finset γ) (f : γ → R) :
    (∑ x ∈ s, f x) ^ p = ∑ x ∈ s, (f x) ^ p :=
  map_sum (frobenius R p) f s

/-- Coefficientwise Frobenius endomorphism `FrobCoeff(∑ a_n X^n) = ∑ a_n^p X^n` on `k⸨X⸩`. -/
def laurentFrobCoeff (k : Type u) [Field k] [CharP k p] :
    LaurentSeries k →+* LaurentSeries k where
  toFun f :=
    { coeff := fun n => (f.coeff n) ^ p
      isPWO_support' := f.isPWO_support.mono fun n hn => by
        intro h0; exact hn (by simp [h0, zero_pow (Fact.out : p.Prime).ne_zero]) }
  map_one' := by
    ext n
    change (1 : LaurentSeries k).coeff n ^ p = (1 : LaurentSeries k).coeff n
    rw [HahnSeries.coeff_one]
    split_ifs <;> simp [zero_pow (Fact.out : p.Prime).ne_zero]
  map_mul' f g := by
    ext n
    change (f * g).coeff n ^ p = _
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, sum_pow_prime (p := p)]
    refine Finset.sum_congr ?_ fun ij _ => mul_pow _ _ p
    ext ⟨i, j⟩
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq,
      pow_eq_zero_iff (Fact.out : p.Prime).ne_zero]
  map_zero' := by
    ext n
    change (0 : LaurentSeries k).coeff n ^ p = 0
    simp [zero_pow (Fact.out : p.Prime).ne_zero]
  map_add' f g := by
    ext n
    change (f + g).coeff n ^ p = f.coeff n ^ p + g.coeff n ^ p
    rw [HahnSeries.coeff_add, add_pow_char]

@[simp]
theorem coeff_laurentFrobCoeff {k : Type u} [Field k] [CharP k p]
    (f : LaurentSeries k) (n : ℤ) :
    (laurentFrobCoeff (p := p) k f).coeff n = (f.coeff n) ^ p := rfl

theorem laurentFrobCoeff_injective {k : Type u} [Field k] [CharP k p] :
    Function.Injective (laurentFrobCoeff (p := p) k) := by
  intro f g h
  ext n
  have hn : (f.coeff n) ^ p = (g.coeff n) ^ p :=
    congrArg (fun s : LaurentSeries k => s.coeff n) h
  exact frobenius_inj k p hn

/-- The Cartier component operator `Λ_{p-1}(∑ a_n X^n) = ∑ a_{p n + p - 1} X^n` on `k⸨X⸩`. -/
def laurentCartierLambda (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] :
    LaurentSeries k →+ LaurentSeries k where
  toFun f :=
    { coeff := fun n => f.coeff ((p : ℤ) * n + (p - 1 : ℤ))
      isPWO_support' := by
        have hp_pos : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
        intro g
        let g' : ℕ → { x : ℤ // x ∈ f.support } :=
          fun n => ⟨(p : ℤ) * (g n).1 + (p - 1 : ℤ), (g n).2⟩
        obtain ⟨m, n, hmn, hle⟩ := f.isPWO_support g'
        refine ⟨m, n, hmn, ?_⟩
        change (g m).1 ≤ (g n).1
        have hle' : (p : ℤ) * (g m).1 + (p - 1 : ℤ) ≤ (p : ℤ) * (g n).1 + (p - 1 : ℤ) := hle
        nlinarith }
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

@[simp]
theorem coeff_laurentCartierLambda {k : Type u} [Field k]
    (f : LaurentSeries k) (n : ℤ) :
    (laurentCartierLambda k p f).coeff n = f.coeff ((p : ℤ) * n + (p - 1 : ℤ)) := rfl

/-- `Λ_{p-1}` kills every exact differential `f'` in characteristic `p`. -/
@[simp]
theorem laurentCartierLambda_derivative {k : Type u} [Field k] [CharP k p]
    (f : LaurentSeries k) :
    laurentCartierLambda k p (LaurentSeries.derivative k f) = 0 := by
  ext n
  rw [coeff_laurentCartierLambda, laurent_coeff_derivative, HahnSeries.coeff_zero]
  have h1 : (p : ℤ) * n + (p - 1 : ℤ) + 1 = (p : ℤ) * (n + 1) := by ring
  rw [h1, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero k p, zero_mul, zero_mul]

/-- Coefficient formula for `u ^ p` in `k⸨X⸩` in characteristic `p`:
`(u ^ p).coeff m` is `(u.coeff (m / p)) ^ p` if `p ∣ m`, and `0` otherwise. -/
theorem coeff_pow_prime_laurent {k : Type u} [Field k] [CharP k p]
    (u : LaurentSeries k) (m : ℤ) :
    (u ^ p).coeff m = if (p : ℤ) ∣ m then (u.coeff (m / p)) ^ p else 0 := by
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_ge2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  let emb : ℤ ↪o ℤ :=
    OrderEmbedding.ofStrictMono (fun n : ℤ => (p : ℤ) * n) fun a b h => by nlinarith
  have hpow : u ^ p = HahnSeries.embDomain emb (laurentFrobCoeff (p := p) k u) := by
    ext n
    by_cases hu0 : u = 0
    · subst hu0
      rw [zero_pow (Fact.out : p.Prime).ne_zero, map_zero, HahnSeries.embDomain_zero]
    set a := min u.order 0
    set B : ℤ := max (max (n + 1) (a + 1)) 1
    let u_fin : LaurentSeries k :=
      ∑ j ∈ Finset.Ico a B, single j (u.coeff j)
    let u_tail : LaurentSeries k := u - u_fin
    have htail_mem : u_tail ∈ shiftSubmodule k B := by
      rw [mem_shiftSubmodule_iff]
      intro j hj
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
      by_cases hja : j < a
      · have hju : j < u.order := lt_of_lt_of_le hja (min_le_left _ _)
        rw [HahnSeries.coeff_eq_zero_of_lt_order hju, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hra := (Finset.mem_Ico.mp hr).1
        rw [HahnSeries.coeff_single_of_ne (by omega)]
      · have hja' : a ≤ j := le_of_not_gt hja
        rw [Finset.sum_eq_single j]
        · rw [HahnSeries.coeff_single_same, sub_self]
        · intro r _ hrj; rw [HahnSeries.coeff_single_of_ne (Ne.symm hrj)]
        · intro hnj; exact (hnj (Finset.mem_Ico.mpr ⟨hja', hj⟩)).elim
    have hu_eq : u = u_fin + u_tail := (add_sub_cancel u_fin u).symm
    have hfin_pow : u_fin ^ p = HahnSeries.embDomain emb (laurentFrobCoeff (p := p) k u_fin) := by
      rw [show u_fin = ∑ j ∈ Finset.Ico a B, single j (u.coeff j) from rfl,
        sum_pow_prime (p := p), map_sum, embDomain_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [HahnSeries.single_pow, nsmul_eq_mul]
      have hfrob_s : laurentFrobCoeff (p := p) k (single j (u.coeff j)) =
          single j ((u.coeff j) ^ p) := by
        ext t
        rw [coeff_laurentFrobCoeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
        split_ifs <;> simp [zero_pow (Fact.out : p.Prime).ne_zero]
      rw [hfrob_s, HahnSeries.embDomain_single]
      rfl
    have hB1 : 1 ≤ B := le_max_right _ _
    have hBn : n + 1 ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
    have htail_pow_coeff : (u_tail ^ p).coeff n = 0 := by
      have hord : u_tail ^ p ∈ shiftSubmodule k ((p : ℤ) * B) := by
        have hp_mem : ∀ r : ℕ, u_tail ^ r ∈ shiftSubmodule k ((r : ℤ) * B) := by
          intro r
          induction r with
          | zero =>
            simp only [pow_zero, Nat.cast_zero, zero_mul]
            rw [mem_shiftSubmodule_iff]; intro j hj; simp [HahnSeries.coeff_one, ne_of_lt hj]
          | succ r ih =>
            rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
            exact mul_mem_shiftSubmodule ih htail_mem
        exact hp_mem p
      exact mem_shiftSubmodule_iff.mp hord n (by nlinarith)
    have htail_emb_coeff :
        (HahnSeries.embDomain emb (laurentFrobCoeff (p := p) k u_tail)).coeff n = 0 := by
      by_cases hmem : ∃ q, emb q = n
      · rcases hmem with ⟨q, hqn⟩
        rw [← hqn, HahnSeries.embDomain_coeff, coeff_laurentFrobCoeff]
        have hqB : q < B := by
          have hpq : (p : ℤ) * q = n := hqn
          nlinarith
        rw [mem_shiftSubmodule_iff.mp htail_mem q hqB, zero_pow (Fact.out : p.Prime).ne_zero]
      · exact HahnSeries.embDomain_of_notMem_range hmem
    conv_lhs => rw [hu_eq]
    conv_rhs => rw [hu_eq]
    rw [add_pow_char, HahnSeries.coeff_add, hfin_pow, htail_pow_coeff, add_zero,
      map_add, HahnSeries.embDomain_add, HahnSeries.coeff_add, htail_emb_coeff, add_zero]
  rw [hpow]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hdiv : (p : ℤ) * q / (p : ℤ) = q := Int.mul_ediv_cancel_left q (ne_of_gt hp_pos)
    rw [hdiv]
    change (HahnSeries.embDomain emb (laurentFrobCoeff (p := p) k u)).coeff (emb q) =
      (laurentFrobCoeff (p := p) k u).coeff q
    exact HahnSeries.embDomain_coeff
  · refine HahnSeries.embDomain_of_notMem_range ?_
    rintro ⟨q, rfl⟩
    exact hdvd ⟨q, rfl⟩

/-- `p`-th power semilinearity of `Λ_{p-1}`:
`Λ_{p-1}(u^p * f) = FrobCoeff(u) * Λ_{p-1}(f)`. -/
theorem laurentCartierLambda_pow_mul {k : Type u} [Field k] [CharP k p]
    (u f : LaurentSeries k) :
    laurentCartierLambda k p (u ^ p * f) =
      laurentFrobCoeff (p := p) k u * laurentCartierLambda k p f := by
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  ext n
  rw [coeff_laurentCartierLambda, HahnSeries.coeff_mul, HahnSeries.coeff_mul]
  refine Finset.sum_bij_ne_zero (fun ij _ _ => (ij.1 / (p : ℤ), n - ij.1 / (p : ℤ))) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij ⊢
    have hdvd : (p : ℤ) ∣ i := by
      by_contra hnd
      apply hne
      rw [coeff_pow_prime_laurent, ite_eq_right hnd, zero_mul]
    obtain ⟨q, rfl⟩ := hdvd
    have hdiv : (p : ℤ) * q / (p : ℤ) = q := Int.mul_ediv_cancel_left q (ne_of_gt hp_pos)
    have hsum_ij : (p : ℤ) * q + j = (p : ℤ) * n + (p - 1 : ℤ) := hij.2.2
    have hj_eq : j = (p : ℤ) * (n - q) + (p - 1 : ℤ) := by linarith
    refine ⟨?_, ?_, by ring⟩
    · simp only [HahnSeries.mem_support, coeff_laurentFrobCoeff, hdiv]
      intro h0
      apply hne
      change (u ^ p).coeff ((p : ℤ) * q) * f.coeff j = 0
      rw [coeff_pow_prime_laurent, ite_eq_left ⟨q, rfl⟩, hdiv, h0, zero_mul]
    · simp only [HahnSeries.mem_support, coeff_laurentCartierLambda, hdiv, ← hj_eq]
      intro h0
      exact hne (by simp [h0])
  · rintro ⟨i₁, j₁⟩ h₁ hne₁ ⟨i₂, j₂⟩ h₂ hne₂ heq
    rw [Finset.mem_antidiagonal] at h₁ h₂
    have hd₁ : (p : ℤ) ∣ i₁ := by
      by_contra hnd; exact hne₁ (by rw [coeff_pow_prime_laurent, ite_eq_right hnd, zero_mul])
    have hd₂ : (p : ℤ) ∣ i₂ := by
      by_contra hnd; exact hne₂ (by rw [coeff_pow_prime_laurent, ite_eq_right hnd, zero_mul])
    obtain ⟨q₁, rfl⟩ := hd₁
    obtain ⟨q₂, rfl⟩ := hd₂
    simp only [Prod.mk.injEq, Int.mul_ediv_cancel_left _ (ne_of_gt hp_pos)] at heq
    have h1' : (p : ℤ) * q₁ + j₁ = (p : ℤ) * n + (p - 1 : ℤ) := h₁.2.2
    have h2' : (p : ℤ) * q₂ + j₂ = (p : ℤ) * n + (p - 1 : ℤ) := h₂.2.2
    have hq : q₁ = q₂ := heq.1
    subst hq
    ext
    · rfl
    · dsimp only; linarith
  · rintro ⟨q, r⟩ hqr hne
    rw [Finset.mem_antidiagonal] at hqr
    have hqr_sum : q + r = n := hqr.2.2
    refine ⟨((p : ℤ) * q, (p : ℤ) * r + (p - 1 : ℤ)), ?_, ?_, ?_⟩
    · rw [Finset.mem_antidiagonal]
      refine ⟨?_, ?_, ?_⟩
      · rw [HahnSeries.mem_support, coeff_pow_prime_laurent, ite_eq_left ⟨q, rfl⟩,
          Int.mul_ediv_cancel_left q (ne_of_gt hp_pos)]
        intro h0
        exact hne (by simp [coeff_laurentFrobCoeff, h0])
      · rw [HahnSeries.mem_support]
        intro h0
        exact hne (by simp [coeff_laurentCartierLambda, h0])
      · dsimp only; rw [← hqr_sum]; ring
    · rw [coeff_pow_prime_laurent, ite_eq_left ⟨q, rfl⟩,
        Int.mul_ediv_cancel_left q (ne_of_gt hp_pos)]
      simpa [coeff_laurentFrobCoeff, coeff_laurentCartierLambda] using hne
    · simp only [Prod.mk.injEq, Int.mul_ediv_cancel_left q (ne_of_gt hp_pos), true_and]
      linarith
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hdvd : (p : ℤ) ∣ i := by
      by_contra hnd; exact hne (by rw [coeff_pow_prime_laurent, ite_eq_right hnd, zero_mul])
    obtain ⟨q, rfl⟩ := hdvd
    have hdiv : (p : ℤ) * q / (p : ℤ) = q := Int.mul_ediv_cancel_left q (ne_of_gt hp_pos)
    have hsum_ij : (p : ℤ) * q + j = (p : ℤ) * n + (p - 1 : ℤ) := hij.2.2
    have hj_eq : j = (p : ℤ) * (n - q) + (p - 1 : ℤ) := by linarith
    change (u ^ p).coeff ((p : ℤ) * q) * f.coeff j =
      ((laurentFrobCoeff k u).coeff ((p : ℤ) * q / p)) *
      ((laurentCartierLambda k p f).coeff (n - (p : ℤ) * q / p))
    rw [coeff_pow_prime_laurent, ite_eq_left ⟨q, rfl⟩, hdiv, coeff_laurentFrobCoeff,
      coeff_laurentCartierLambda, ← hj_eq]

/-- Universal binomial-derivative identity for `(h₁ + h₂)^{p-1} (h₁ + h₂)'`:
`(h₁ + h₂)^{p-1} (h₁ + h₂)' - h₁^{p-1} h₁' - h₂^{p-1} h₂'` is the exact derivative of
`∑_{0 < j < p} (p.choose j / p) • h₁^j * h₂^{p - j}`. -/
theorem pow_pred_mul_deriv_add_sub {k : Type u} [Field k] (h₁ h₂ : LaurentSeries k) :
    (h₁ + h₂) ^ (p - 1) * LaurentSeries.derivative k (h₁ + h₂) -
      h₁ ^ (p - 1) * LaurentSeries.derivative k h₁ -
      h₂ ^ (p - 1) * LaurentSeries.derivative k h₂ =
    LaurentSeries.derivative k
      (∑ j ∈ Finset.Ioo 0 p, (p.choose j / p) • (h₁ ^ j * h₂ ^ (p - j))) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hc1 : ∀ j ∈ Finset.Ioo 0 p, (p.choose j / p) * j = (p - 1).choose (j - 1) := by
    intro j hj
    rw [Finset.mem_Ioo] at hj
    have hdvd : p ∣ p.choose j := (Fact.out : p.Prime).dvd_choose_self (by omega) hj.2
    apply Nat.eq_of_mul_eq_mul_left hp_pos
    calc p * ((p.choose j / p) * j)
        = (p * (p.choose j / p)) * j := by ring
      _ = p.choose j * j := by rw [Nat.mul_div_cancel' hdvd]
      _ = p * (p - 1).choose (j - 1) := by
          obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_ne
          obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          rw [Nat.succ_sub_one, Nat.succ_sub_one]
          exact (Nat.add_one_mul_choose_eq p' j').symm
  have hc2 : ∀ j ∈ Finset.Ioo 0 p, (p.choose j / p) * (p - j) = (p - 1).choose j := by
    intro j hj
    rw [Finset.mem_Ioo] at hj
    have hdvd : p ∣ p.choose j := (Fact.out : p.Prime).dvd_choose_self (by omega) hj.2
    apply Nat.eq_of_mul_eq_mul_left hp_pos
    calc p * ((p.choose j / p) * (p - j))
        = (p * (p.choose j / p)) * (p - j) := by ring
      _ = p.choose j * (p - j) := by rw [Nat.mul_div_cancel' hdvd]
      _ = p * (p - 1).choose j := by
          obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_ne
          rw [Nat.succ_sub_one, mul_comm (p' + 1)]
          exact (Nat.choose_mul_succ_eq p' j).symm
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.Ioo 0 p,
      LaurentSeries.derivative k ((p.choose j / p) • (h₁ ^ j * h₂ ^ (p - j))) =
        ((p - 1).choose (j - 1) • (h₁ ^ (j - 1) * h₂ ^ (p - j))) * LaurentSeries.derivative k h₁ +
        ((p - 1).choose j • (h₁ ^ j * h₂ ^ (p - 1 - j))) * LaurentSeries.derivative k h₂ := by
    intro j hj
    have hj' := Finset.mem_Ioo.mp hj
    rw [map_nsmul, laurent_derivative_mul, laurent_derivative_pow h₁ j,
      laurent_derivative_pow h₂ (p - j), smul_add]
    have hsub : p - j - 1 = p - 1 - j := by omega
    rw [hsub]
    congr 1
    · rw [← hc1 j hj, mul_smul]
      simp only [nsmul_eq_mul]; ring
    · rw [← hc2 j hj, mul_smul]
      simp only [nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hbinom : (h₁ + h₂) ^ (p - 1) =
      ∑ i ∈ Finset.range p, (p - 1).choose i • (h₁ ^ i * h₂ ^ (p - 1 - i)) := by
    have h1 := add_pow h₁ h₂ (p - 1)
    rw [show p - 1 + 1 = p by omega] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [nsmul_eq_mul, mul_comm]
  have hsum1 :
      ∑ j ∈ Finset.Ioo 0 p, (p - 1).choose (j - 1) • (h₁ ^ (j - 1) * h₂ ^ (p - j)) =
        (h₁ + h₂) ^ (p - 1) - h₁ ^ (p - 1) := by
    have hshift :
        ∑ j ∈ Finset.Ioo 0 p, (p - 1).choose (j - 1) • (h₁ ^ (j - 1) * h₂ ^ (p - j)) =
          ∑ i ∈ Finset.range (p - 1), (p - 1).choose i • (h₁ ^ i * h₂ ^ (p - 1 - i)) := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ioo] at hj; exact Finset.mem_range.mpr (by omega)
      · intro j₁ h₁' j₂ h₂' h
        rw [Finset.mem_Ioo] at h₁' h₂'; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨i + 1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Ioo] at hj
        have hsub : p - j = p - 1 - (j - 1) := by omega
        rw [hsub]
    rw [hshift, hbinom]
    conv_rhs => rw [show p = (p - 1) + 1 by omega, Finset.sum_range_succ]
    simp
  have hsum2 :
      ∑ j ∈ Finset.Ioo 0 p, (p - 1).choose j • (h₁ ^ j * h₂ ^ (p - 1 - j)) =
        (h₁ + h₂) ^ (p - 1) - h₂ ^ (p - 1) := by
    rw [hbinom]
    have hrange : Finset.range p = insert 0 (Finset.Ioo 0 p) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp
  rw [hsum1, hsum2, map_add]
  ring

/-- **Serre's Cartier monomial identity for `h^{p-1} h'`**:
For every `h ∈ k⸨X⸩` in characteristic `p`, `Λ_{p-1}(h^{p-1} * h') = FrobCoeff(h')`. -/
theorem laurentCartierLambda_pow_pred_mul_deriv {k : Type u} [Field k] [CharP k p]
    (h : LaurentSeries k) :
    laurentCartierLambda k p (h ^ (p - 1) * LaurentSeries.derivative k h) =
      laurentFrobCoeff (p := p) k (LaurentSeries.derivative k h) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hadd : ∀ h₁ h₂ : LaurentSeries k,
      laurentCartierLambda k p ((h₁ + h₂) ^ (p - 1) * LaurentSeries.derivative k (h₁ + h₂)) =
        laurentCartierLambda k p (h₁ ^ (p - 1) * LaurentSeries.derivative k h₁) +
        laurentCartierLambda k p (h₂ ^ (p - 1) * LaurentSeries.derivative k h₂) := by
    intro h₁ h₂
    have h0 := congrArg (laurentCartierLambda k p) (pow_pred_mul_deriv_add_sub (p := p) h₁ h₂)
    rw [laurentCartierLambda_derivative, map_sub, map_sub] at h0
    have h1 := sub_eq_zero.mp h0
    exact sub_eq_iff_eq_add'.mp h1
  have hsingle : ∀ (m : ℤ) (c : k),
      laurentCartierLambda k p ((single m c) ^ (p - 1) * LaurentSeries.derivative k (single m c)) =
        laurentFrobCoeff (p := p) k (LaurentSeries.derivative k (single m c)) := by
    intro m c
    rw [HahnSeries.single_pow, laurent_derivative_single, HahnSeries.single_mul_single]
    ext n
    rw [coeff_laurentCartierLambda, coeff_laurentFrobCoeff, HahnSeries.coeff_single,
      HahnSeries.coeff_single]
    have hidx : ((p - 1 : ℕ) • m + (m - 1)) = (p : ℤ) * m - 1 := by
      rw [nsmul_eq_mul, Nat.cast_sub hp_pos, Nat.cast_one]; ring
    rw [hidx]
    by_cases hnm : n = m - 1
    · have heq : (p : ℤ) * n + (p - 1 : ℤ) = (p : ℤ) * m - 1 := by rw [hnm]; ring
      rw [ite_eq_left heq, ite_eq_left hnm]
      simp only [zsmul_eq_mul]
      rw [mul_pow, ← mul_assoc, mul_comm (c ^ (p - 1)), mul_assoc,
        ← pow_succ, show p - 1 + 1 = p by omega]
      have hfermat : (m : k) ^ p = (m : k) := by
        have hnat : ∀ a : ℕ, (a : k) ^ p = (a : k) := fun a => by
          induction a with
          | zero => simp [zero_pow (Fact.out : p.Prime).ne_zero]
          | succ a ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]
        cases m with
        | ofNat a => simpa using hnat a
        | negSucc a =>
          rw [Int.cast_negSucc]
          have h1 : (-((a + 1 : ℕ) : k)) ^ p = -(((a + 1 : ℕ) : k) ^ p) := by
            by_cases hp2 : p = 2
            · subst hp2
              have hneg : (-1 : k) = 1 := by
                have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
                linear_combination -h2
              rw [neg_pow_two,
                show -(((a + 1 : ℕ) : k) ^ 2) = (-1 : k) * ((a + 1 : ℕ) : k) ^ 2 by ring,
                hneg, one_mul]
            · have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
              exact hodd.neg_pow _
          rw [h1, hnat (a + 1)]
      rw [hfermat]
    · have hne : (p : ℤ) * n + (p - 1 : ℤ) ≠ (p : ℤ) * m - 1 := by
        intro heq
        have hp_pos' : (0 : ℤ) < p := by exact_mod_cast hp_pos
        have : (p : ℤ) * (n - (m - 1)) = 0 := by linarith
        have : n - (m - 1) = 0 := (mul_eq_zero.mp this).resolve_left (ne_of_gt hp_pos')
        exact hnm (sub_eq_zero.mp this)
      rw [ite_eq_right hne, ite_eq_right hnm, zero_pow (Fact.out : p.Prime).ne_zero]
  ext n
  by_cases hh0 : h = 0
  · subst hh0
    rw [zero_pow (by omega : p - 1 ≠ 0), zero_mul, map_zero, map_zero, map_zero]
  set a := min h.order 0
  set B : ℤ := max (max (n + 2) (a + 1)) 2
  let h_fin : LaurentSeries k := ∑ j ∈ Finset.Ico a B, single j (h.coeff j)
  let h_tail : LaurentSeries k := h - h_fin
  have htail_mem : h_tail ∈ shiftSubmodule k B := by
    rw [mem_shiftSubmodule_iff]
    intro j hj
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
    by_cases hja : j < a
    · have hju : j < h.order := lt_of_lt_of_le hja (min_le_left _ _)
      rw [HahnSeries.coeff_eq_zero_of_lt_order hju, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hra := (Finset.mem_Ico.mp hr).1
      rw [HahnSeries.coeff_single_of_ne (by omega)]
    · have hja' : a ≤ j := le_of_not_gt hja
      rw [Finset.sum_eq_single j]
      · rw [HahnSeries.coeff_single_same, sub_self]
      · intro r _ hrj; rw [HahnSeries.coeff_single_of_ne (Ne.symm hrj)]
      · intro hnj; exact (hnj (Finset.mem_Ico.mpr ⟨hja', hj⟩)).elim
  have hfin_eq :
      laurentCartierLambda k p (h_fin ^ (p - 1) * LaurentSeries.derivative k h_fin) =
        laurentFrobCoeff (p := p) k (LaurentSeries.derivative k h_fin) := by
    have hsum : ∀ s : Finset ℤ,
        laurentCartierLambda k p
          ((∑ j ∈ s, (single j (h.coeff j) : LaurentSeries k)) ^ (p - 1) *
            LaurentSeries.derivative k (∑ j ∈ s, single j (h.coeff j))) =
        laurentFrobCoeff (p := p) k
          (LaurentSeries.derivative k (∑ j ∈ s, single j (h.coeff j))) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp [zero_pow (by omega : p - 1 ≠ 0)]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, hadd, map_add, map_add, hsingle, ih]
    exact hsum (Finset.Ico a B)
  have htail_deriv : LaurentSeries.derivative k h_tail ∈ shiftSubmodule k (B - 1) := by
    rw [mem_shiftSubmodule_iff]
    intro j hj
    rw [laurent_coeff_derivative, mem_shiftSubmodule_iff.mp htail_mem (j + 1) (by omega), smul_zero]
  have htail_pow : h_tail ^ (p - 1) ∈ shiftSubmodule k (((p - 1 : ℕ) : ℤ) * B) := by
    have hp_mem : ∀ r : ℕ, h_tail ^ r ∈ shiftSubmodule k ((r : ℤ) * B) := by
      intro r
      induction r with
      | zero =>
        simp only [pow_zero, Nat.cast_zero, zero_mul]
        rw [mem_shiftSubmodule_iff]; intro j hj; simp [HahnSeries.coeff_one, ne_of_lt hj]
      | succ r ih =>
        rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
        exact mul_mem_shiftSubmodule ih htail_mem
    exact hp_mem (p - 1)
  have htail_prod :
      h_tail ^ (p - 1) * LaurentSeries.derivative k h_tail ∈
        shiftSubmodule k ((p : ℤ) * B - 1) := by
    have hmul := mul_mem_shiftSubmodule htail_pow htail_deriv
    have heq : ((p - 1 : ℕ) : ℤ) * B + (B - 1) = (p : ℤ) * B - 1 := by
      rw [Nat.cast_sub hp_pos, Nat.cast_one]; ring
    rwa [heq] at hmul
  have hBn : n + 2 ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB2 : 2 ≤ B := le_max_right _ _
  have htail_lhs :
      (laurentCartierLambda k p (h_tail ^ (p - 1) * LaurentSeries.derivative k h_tail)).coeff n = 0 := by
    rw [coeff_laurentCartierLambda]
    exact mem_shiftSubmodule_iff.mp htail_prod _ (by nlinarith)
  have htail_rhs :
      (laurentFrobCoeff (p := p) k (LaurentSeries.derivative k h_tail)).coeff n = 0 := by
    rw [coeff_laurentFrobCoeff, mem_shiftSubmodule_iff.mp htail_deriv n (by omega),
      zero_pow (Fact.out : p.Prime).ne_zero]
  have hh_eq : h = h_fin + h_tail := (add_sub_cancel h_fin h).symm
  conv_lhs => rw [hh_eq]
  conv_rhs => rw [hh_eq]
  rw [hadd, map_add, map_add, HahnSeries.coeff_add, HahnSeries.coeff_add, hfin_eq, htail_lhs,
    htail_rhs]

/-- **Cartier fixed-point identity for logarithmic derivatives**:
For every nonzero `h ∈ k⸨X⸩` in char `p`, `Λ_{p-1}(h⁻¹ * h') = FrobCoeff(h⁻¹ * h')`. -/
theorem laurentCartierLambda_logDeriv {k : Type u} [Field k] [CharP k p]
    {h : LaurentSeries k} (hh : h ≠ 0) :
    laurentCartierLambda k p (h⁻¹ * LaurentSeries.derivative k h) =
      laurentFrobCoeff (p := p) k (h⁻¹ * LaurentSeries.derivative k h) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hfrob_ne : laurentFrobCoeff (p := p) k h ≠ 0 := by
    intro h0
    exact hh (laurentFrobCoeff_injective (p := p) (by simpa using h0))
  apply mul_left_cancel₀ hfrob_ne
  rw [← laurentCartierLambda_pow_mul, ← map_mul, ← mul_assoc,
    show h ^ p * h⁻¹ = h ^ (p - 1) by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      rw [mul_assoc, mul_inv_cancel₀ hh, mul_one],
    laurentCartierLambda_pow_pred_mul_deriv, ← mul_assoc, mul_inv_cancel₀ hh, one_mul]

/-- **Monomial residue identity for logarithmic differentials**:
For every `z ∈ k⸨X⸩` and nonzero `h ∈ k⸨X⸩` in char `p`,
`Res(z^p * h⁻¹ h') = (Res(z * h⁻¹ h'))^p`. -/
theorem laurentResidue_pow_mul_logDeriv {k : Type u} [Field k] [CharP k p]
    (z : LaurentSeries k) {h : LaurentSeries k} (hh : h ≠ 0) :
    laurentResidue k (z ^ p * (h⁻¹ * LaurentSeries.derivative k h)) =
      (laurentResidue k (z * (h⁻¹ * LaurentSeries.derivative k h))) ^ p := by
  have h1 : (p : ℤ) * (-1) + (p - 1 : ℤ) = -1 := by ring
  calc laurentResidue k (z ^ p * (h⁻¹ * LaurentSeries.derivative k h))
      = (laurentCartierLambda k p (z ^ p * (h⁻¹ * LaurentSeries.derivative k h))).coeff (-1) := by
        rw [coeff_laurentCartierLambda, h1, laurentResidue_apply]
    _ = (laurentFrobCoeff (p := p) k z *
          laurentCartierLambda k p (h⁻¹ * LaurentSeries.derivative k h)).coeff (-1) := by
        rw [laurentCartierLambda_pow_mul]
    _ = (laurentFrobCoeff (p := p) k z *
          laurentFrobCoeff (p := p) k (h⁻¹ * LaurentSeries.derivative k h)).coeff (-1) := by
        rw [laurentCartierLambda_logDeriv hh]
    _ = (laurentFrobCoeff (p := p) k (z * (h⁻¹ * LaurentSeries.derivative k h))).coeff (-1) := by
        rw [← map_mul]
    _ = (laurentResidue k (z * (h⁻¹ * LaurentSeries.derivative k h))) ^ p := by
        rw [coeff_laurentFrobCoeff, laurentResidue_apply]

/-- Over any finite field `kL` of characteristic `p`, `Tr_{kL/𝔽_p}(c^p - c) = 0`. -/
theorem trace_frob_sub_self_eq_zero {kL : Type u} [Field kL] [Fintype kL] [CharP kL p]
    [Algebra (ZMod p) kL] (c : kL) :
    Algebra.trace (ZMod p) kL (c ^ p - c) = 0 := by
  let φ : kL ≃ₐ[ZMod p] kL :=
    AlgEquiv.ofBijective
      ({ toRingHom := frobenius kL p
         commutes' := fun a => by
           change (algebraMap (ZMod p) kL a) ^ p = algebraMap (ZMod p) kL a
           rw [← map_pow, ZMod.pow_card] } : kL →ₐ[ZMod p] kL)
      (Finite.injective_iff_bijective.mp (frobenius_inj kL p))
  have htr : Algebra.trace (ZMod p) kL (φ c) = Algebra.trace (ZMod p) kL c :=
    (Algebra.trace_eq_of_algEquiv φ.symm (φ c)).symm.trans (by simp)
  rw [map_sub]
  exact sub_eq_zero.mpr htr

/-- **Schmid–Witt Orthogonality (Serre *Local Fields* Ch. XIV §5)**:
For any finite field `kL` of characteristic `p`, any `z ∈ kL⸨X⸩`, and any nonzero `h ∈ kL⸨X⸩`,
`Tr_{kL/𝔽_p}(Res_X((z^p - z) * h⁻¹ * h')) = 0`. -/
theorem schmid_witt_laurent_orthogonality {kL : Type u} [Field kL] [Fintype kL] [CharP kL p]
    [Algebra (ZMod p) kL] (z : LaurentSeries kL) {h : LaurentSeries kL} (hh : h ≠ 0) :
    Algebra.trace (ZMod p) kL
      (laurentResidue kL ((z ^ p - z) * (h⁻¹ * LaurentSeries.derivative kL h))) = 0 := by
  rw [sub_mul, map_sub, laurentResidue_pow_mul_logDeriv z hh]
  exact trace_frob_sub_self_eq_zero (p := p) _

/-- **Explicit Schmid–Witt specialization for `h = 1 + a^p * t₀^r`** (used in Lemma 5.3):
For `a ∈ kL⟦X⟧`, `t₀ ∈ X kL⟦X⟧`, `1 ≤ r`, and any `z ∈ kL⸨X⸩`,
`Tr_{kL/𝔽_p}(Res_X((z^p - z) * (r * a^p * t₀^{r-1} * (1 + a^p * t₀^r)⁻¹) * t₀')) = 0`. -/
theorem schmid_witt_log_one_add_pow_mul_t {kL : Type u} [Field kL] [Fintype kL] [CharP kL p]
    [Algebra (ZMod p) kL] {a t₀ : LaurentSeries kL}
    (ha : a ∈ powSubmodule kL) (ht₀ : (0 : WithTop ℤ) < t₀.orderTop)
    {r : ℕ} (hr : 1 ≤ r) (z : LaurentSeries kL) :
    Algebra.trace (ZMod p) kL
      (laurentResidue kL
        ((z ^ p - z) *
          ((r : LaurentSeries kL) * a ^ p * t₀ ^ (r - 1) * (1 + a ^ p * t₀ ^ r)⁻¹) *
          LaurentSeries.derivative kL t₀)) = 0 := by
  set h : LaurentSeries kL := 1 + a ^ p * t₀ ^ r
  have ht₀_mem1 : t₀ ∈ shiftSubmodule kL 1 := by
    rw [mem_shiftSubmodule_def]
    cases ho : t₀.orderTop with
    | top => exact le_top
    | coe m =>
      rw [ho] at ht₀
      exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp ht₀)
  have hh_ne : h ≠ 0 := by
    intro h0
    have hc0 := congrArg (fun f : LaurentSeries kL => f.coeff 0) h0
    have hap : a ^ p ∈ powSubmodule kL := by
      have : ∀ m : ℕ, a ^ m ∈ powSubmodule kL := fun m => by
        induction m with
        | zero => rw [pow_zero, mem_shiftSubmodule_iff]; intro j hj; simp [HahnSeries.coeff_one, ne_of_lt hj]
        | succ m ih => rw [pow_succ]; simpa using mul_mem_shiftSubmodule ih ha
      exact this p
    have htr : t₀ ^ r ∈ shiftSubmodule kL 1 := by
      have : ∀ m : ℕ, t₀ ^ m ∈ shiftSubmodule kL (m : ℤ) := fun m => by
        induction m with
        | zero => rw [pow_zero, Nat.cast_zero, mem_shiftSubmodule_iff]; intro j hj; simp [HahnSeries.coeff_one, ne_of_lt hj]
        | succ m ih =>
          rw [pow_succ, Nat.cast_succ]
          exact mul_mem_shiftSubmodule ih ht₀_mem1
      exact shiftSubmodule_anti (by omega : (1 : ℤ) ≤ r) (this r)
    have hprod_mem1 : a ^ p * t₀ ^ r ∈ shiftSubmodule kL 1 := by
      simpa using mul_mem_shiftSubmodule hap htr
    have hprod_c0 : (a ^ p * t₀ ^ r).coeff 0 = 0 :=
      mem_shiftSubmodule_iff.mp hprod_mem1 0 (by omega)
    simp only [h, HahnSeries.coeff_add, HahnSeries.coeff_one, ↓reduceIte, hprod_c0, add_zero,
      HahnSeries.coeff_zero, one_ne_zero] at hc0
  have hd_ap : LaurentSeries.derivative kL (a ^ p) = 0 := by
    rw [laurent_derivative_pow a p, nsmul_eq_mul, CharP.cast_eq_zero (LaurentSeries kL) p, zero_mul]
  have hd_h : LaurentSeries.derivative kL h =
      (r : LaurentSeries kL) * a ^ p * t₀ ^ (r - 1) * LaurentSeries.derivative kL t₀ := by
    simp only [h, map_add, laurent_derivative_one, zero_add, laurent_derivative_mul, hd_ap,
      zero_mul, laurent_derivative_pow t₀ r, nsmul_eq_mul]
    ring
  have hrewrite :
      (z ^ p - z) *
        ((r : LaurentSeries kL) * a ^ p * t₀ ^ (r - 1) * h⁻¹) *
        LaurentSeries.derivative kL t₀ =
      (z ^ p - z) * (h⁻¹ * LaurentSeries.derivative kL h) := by
    rw [hd_h]; ring
  rw [hrewrite]
  exact schmid_witt_laurent_orthogonality (p := p) z hh_ne

end SchmidWitt

/-! ### Part 5A: Henselian DVRs, Integral Closures, Uniformizers, and Teichmüller Lifting -/

section HenselianDVRStructure

open MVLean.Algebra.ValuedFields
open scoped IntermediateField

private lemma val_zpow_strictAnti {K : Type u} [Field K]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {t : K} (ht_pos : 0 < v t) (ht_lt : v t < 1) :
    StrictAnti (fun n : ℤ => v (t ^ n)) := by
  have ht_ne : t ≠ 0 := by intro h; rw [h, v.map_zero] at ht_pos; exact lt_irrefl _ ht_pos
  have hvt_ne : v t ≠ 0 := ne_of_gt ht_pos
  have hpow_lt : ∀ m : ℕ, 0 < m → v t ^ m < 1 := fun m hm => by
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simpa using ht_lt
      | succ m =>
        rw [pow_succ]
        calc v t ^ (m + 1) * v t
            < 1 * v t := mul_lt_mul_of_pos_right (ih (Nat.succ_pos m)) ht_pos
          _ = v t := one_mul _
          _ < 1 := ht_lt
  intro a b hab
  dsimp only
  have hdiff_pos : 0 < (b - a).toNat := by omega
  have hdiff_eq : ((b - a).toNat : ℤ) = b - a := by omega
  have hba : t ^ b = t ^ a * t ^ (b - a) := by
    rw [← zpow_add₀ ht_ne, add_sub_cancel]
  have hpow_diff : v (t ^ (b - a)) = v t ^ (b - a).toNat := by
    conv_lhs => rw [← hdiff_eq]
    rw [zpow_natCast, map_pow]
  rw [hba, map_mul, hpow_diff]
  have hva_pos : 0 < v (t ^ a) := by
    rw [map_zpow₀]
    exact lt_of_le_of_ne zero_le (Ne.symm (zpow_ne_zero a hvt_ne))
  calc v (t ^ a) * v t ^ (b - a).toNat
      < v (t ^ a) * 1 := mul_lt_mul_of_pos_left (hpow_lt _ hdiff_pos) hva_pos
    _ = v (t ^ a) := mul_one _

/-- A valuation ring with a uniformizer `t₀` (`0 < v t₀ < 1`, value group generated by `v t₀`) is
a discrete valuation ring (PID + local + not a field). -/
theorem isDiscreteValuationRing_of_uniformizer {K : Type u} [Field K]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {t₀ : K} (ht₀_pos : 0 < v t₀) (ht₀_lt : v t₀ < 1)
    (hdisc : ∀ x : K, x ≠ 0 → ∃ n : ℤ, v x = v (t₀ ^ n)) :
    IsDiscreteValuationRing (ValRing v) := by
  have ht₀_ne : t₀ ≠ 0 := by intro h; rw [h, v.map_zero] at ht₀_pos; exact lt_irrefl _ ht₀_pos
  have hanti := val_zpow_strictAnti v ht₀_pos ht₀_lt
  let π : ValRing v := ⟨t₀, ht₀_lt.le⟩
  have hπ_ne : π ≠ 0 := fun h => ht₀_ne (congrArg Subtype.val h)
  have hπ_max : π ∈ MaxIdeal v := (mem_maxIdeal_iff v π).mpr ht₀_lt
  have hval_decomp : ∀ x : ValRing v, x ≠ 0 → ∃ (m : ℕ) (u : (ValRing v)ˣ), x = π ^ m * u := by
    intro x hx
    have hx_ne : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨n, hn⟩ := hdisc (x : K) hx_ne
    have hn_nonneg : 0 ≤ n := by
      by_contra hlt
      have hneg : n < 0 := not_le.mp hlt
      have hgt : (1 : Γ₀) < v (t₀ ^ n) := by
        simpa [zpow_zero, map_one] using hanti hneg
      exact not_lt_of_ge x.2 (hn ▸ hgt)
    refine ⟨n.toNat, ?_⟩
    have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn_nonneg
    have hpow : v (t₀ ^ n.toNat) = v (x : K) := by
      rw [hn, ← zpow_natCast, hn_eq]
    have ht_pow_ne : t₀ ^ n.toNat ≠ 0 := pow_ne_zero _ ht₀_ne
    let uval : K := (x : K) * (t₀ ^ n.toNat)⁻¹
    have hu_val : v uval = 1 := by
      rw [map_mul, map_inv₀, ← hpow, mul_inv_cancel₀ (ne_of_gt (by
        rw [map_pow]; exact pow_pos ht₀_pos _))]
    have hu_mem : uval ∈ ValRing v := hu_val.le
    have hu_unit : IsUnit (⟨uval, hu_mem⟩ : ValRing v) := (isUnit_valRing_iff v _).mpr hu_val
    refine ⟨hu_unit.unit, ?_⟩
    apply Subtype.ext
    change (x : K) = t₀ ^ n.toNat * ((x : K) * (t₀ ^ n.toNat)⁻¹)
    field_simp [ht_pow_ne]
  have hPIR : IsPrincipalIdealRing (ValRing v) := ⟨fun I => by
    classical
    by_cases hI : I = ⊥
    · subst hI; exact bot_isPrincipal
    · have hex : ∃ m : ℕ, (π ^ m : ValRing v) ∈ I := by
        obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
          by_contra h
          push Not at h
          exact hI (Submodule.eq_bot_iff I |>.mpr h)
        obtain ⟨m, u, rfl⟩ := hval_decomp x hx0
        refine ⟨m, ?_⟩
        have := I.mul_mem_right (↑u⁻¹ : ValRing v) hxI
        simpa [mul_assoc] using this
      set m₀ := Nat.find hex
      have hm₀_mem : π ^ m₀ ∈ I := Nat.find_spec hex
      refine ⟨⟨π ^ m₀, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hm₀_mem)⟩⟩
      intro x hxI
      by_cases hx0 : x = 0
      · subst hx0; exact Ideal.zero_mem _
      · obtain ⟨m, u, rfl⟩ := hval_decomp x hx0
        have hm_mem : π ^ m ∈ I := by
          have := I.mul_mem_right (↑u⁻¹ : ValRing v) hxI
          simpa [mul_assoc] using this
        have hle : m₀ ≤ m := Nat.find_min' hex hm_mem
        rw [Ideal.mem_span_singleton]
        refine ⟨π ^ (m - m₀) * (u : ValRing v), ?_⟩
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]⟩
  exact
    { toIsPrincipalIdealRing := hPIR
      toIsLocalRing := inferInstance
      not_a_field' := fun hbot => hπ_ne (by
        have : π ∈ (⊥ : Ideal (ValRing v)) := hbot ▸ hπ_max
        simpa using this) }

/-- Helper: restrict a `K₀`-automorphism `σ : N ≃ₐ[K₀] N` to a ring automorphism of
`integralClosure (ValRing vK) N`. -/
private def restrictGalToIntegralClosure {K₀ : Type u} [Field K₀]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] (vK : Valuation K₀ Γ₀)
    {N : Type u} [Field N] [Algebra K₀ N]
    [Algebra (ValRing vK) N] [IsScalarTower (ValRing vK) K₀ N]
    (σ : N ≃ₐ[K₀] N) :
    integralClosure (ValRing vK) N ≃+* integralClosure (ValRing vK) N := by
  let σ' : N ≃ₐ[ValRing vK] N :=
    { σ with
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply (ValRing vK) K₀ N]
        exact σ.commutes (r : K₀) }
  have hmem : ∀ (e : N ≃ₐ[ValRing vK] N) (x : integralClosure (ValRing vK) N),
      e x.1 ∈ integralClosure (ValRing vK) N := fun e x =>
    x.2.map e.toAlgHom
  exact
    { toFun := fun x => ⟨σ' x.1, hmem σ' x⟩
      invFun := fun x => ⟨σ'.symm x.1, hmem σ'.symm x⟩
      left_inv := fun x => Subtype.ext (σ'.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (σ'.apply_symm_apply x.1)
      map_mul' := fun x y => Subtype.ext (map_mul σ' x.1 y.1)
      map_add' := fun x y => Subtype.ext (map_add σ' x.1 y.1) }

/-- **Unique maximal ideal over `𝔪_K` in `integralClosure (ValRing vK) N`** for any finite Galois
extension `N / K₀` of a Henselian discretely valued field `(K₀, vK)`. -/
theorem unique_prime_over_maxIdeal_of_henselian {K₀ : Type u} [Field K₀]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (vK : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing vK)]
    [IsDiscreteValuationRing (ValRing vK)]
    {N : Type u} [Field N] [Algebra K₀ N] [FiniteDimensional K₀ N] [IsGalois K₀ N]
    [Algebra (ValRing vK) N] [IsScalarTower (ValRing vK) K₀ N] :
    ∀ P₁ P₂ : Ideal (integralClosure (ValRing vK) N),
      P₁.IsMaximal → P₂.IsMaximal → P₁ = P₂ := by
  classical
  set A := integralClosure (ValRing vK) N
  intro P₁ P₂ hP₁ hP₂
  have _ : IsDedekindDomain A := IsIntegralClosure.isDedekindDomain (ValRing vK) K₀ N A
  have _ : Module.Finite (ValRing vK) A := IsIntegralClosure.finite (ValRing vK) K₀ N A
  have _ : Algebra.IsIntegral (ValRing vK) A := Algebra.IsIntegral.of_finite (ValRing vK) A
  let 𝔪K : Ideal (ValRing vK) := IsLocalRing.maximalIdeal (ValRing vK)
  have h𝔪K_ne : 𝔪K ≠ ⊥ := IsDiscreteValuationRing.not_a_field (ValRing vK)
  have hcomap_eq : ∀ P : Ideal A, P.IsMaximal → Ideal.comap (algebraMap (ValRing vK) A) P = 𝔪K :=
    fun P hP => by
      have hmax : (Ideal.comap (algebraMap (ValRing vK) A) P).IsMaximal :=
        Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap (ValRing vK) A)
          (Algebra.IsIntegral.isIntegral (R := ValRing vK) (A := A)) P
      exact IsLocalRing.eq_maximalIdeal hmax
  have hmem_primes : ∀ P : Ideal A, P.IsMaximal → P ∈ 𝔪K.primesOver A := fun P hP => by
    refine ⟨hP.isPrime, ⟨?_⟩⟩
    exact (hcomap_eq P hP).symm
  have hinjRA : Function.Injective (algebraMap (ValRing vK) A) := by
    intro x y hxy
    have hN : algebraMap (ValRing vK) N x = algebraMap (ValRing vK) N y :=
      congrArg Subtype.val hxy
    have hK : algebraMap K₀ N (x : K₀) = algebraMap K₀ N (y : K₀) := by
      simpa [IsScalarTower.algebraMap_apply (ValRing vK) K₀ N] using hN
    exact Subtype.ext ((algebraMap K₀ N).injective hK)
  have _ : FaithfulSMul (ValRing vK) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinjRA
  have _ : Module.IsTorsionFree (ValRing vK) A := inferInstance
  have hS_fin : (𝔪K.primesOver A).Finite := IsDedekindDomain.primesOver_finite 𝔪K A
  let S := 𝔪K.primesOver A
  let _ : Fintype S := hS_fin.fintype
  have hS_max : ∀ P : S, P.1.IsMaximal := fun P => by
    have hne : P.1 ≠ ⊥ := by
      intro hbot
      have hle : 𝔪K ≤ Ideal.comap (algebraMap (ValRing vK) A) P.1 := P.2.2.over.le
      rw [hbot] at hle
      apply h𝔪K_ne
      rw [eq_bot_iff]
      intro r hr
      have h0 : algebraMap (ValRing vK) A r = 0 := Ideal.mem_bot.mp (hle hr)
      exact hinjRA (h0.trans (map_zero _).symm)
    exact P.2.1.isMaximal hne
  by_contra hne
  have hcoprime : Pairwise (Function.onFun IsCoprime (fun P : S => P.1)) := by
    intro Q₁ Q₂ hQ
    change IsCoprime Q₁.1 Q₂.1
    rw [Ideal.isCoprime_iff_sup_eq]
    exact (hS_max Q₁).coprime_of_ne (hS_max Q₂) (fun h => hQ (Subtype.ext h))
  let P₁S : S := ⟨P₁, hmem_primes P₁ hP₁⟩
  let P₂S : S := ⟨P₂, hmem_primes P₂ hP₂⟩
  obtain ⟨z₀, hz₀⟩ := Ideal.pi_quotient_surjective hcoprime
    (fun Q : S => if Q = P₁S then (1 : A ⧸ Q.1) else (0 : A ⧸ Q.1))
  have hz₀_P₁ : z₀ - 1 ∈ P₁ := by
    have h1 := hz₀ P₁S
    simp only [↓reduceIte] at h1
    exact Ideal.Quotient.eq.mp h1
  have hz₀_other : ∀ Q : S, Q ≠ P₁S → z₀ ∈ Q.1 := fun Q hQ => by
    have h0 := hz₀ Q
    simp only [hQ, ↓reduceIte] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  let φ : (N ≃ₐ[K₀] N) → (A ≃+* A) := fun σ => restrictGalToIntegralClosure vK σ
  have hφ_one : φ 1 = RingEquiv.refl A := by ext x; rfl
  have hφ_mul : ∀ σ τ : N ≃ₐ[K₀] N, ∀ x : A, φ (σ * τ) x = φ σ (φ τ x) := fun _ _ _ => rfl
  have hmap_S : ∀ (σ : N ≃ₐ[K₀] N) (Q : S), Ideal.map (φ σ : A →+* A) Q.1 ∈ S := fun σ Q => by
    have _ : Q.1.IsMaximal := hS_max Q
    have hmax : (Ideal.map (φ σ : A →+* A) Q.1).IsMaximal :=
      Ideal.map_isMaximal_of_equiv (φ σ)
    exact hmem_primes _ hmax
  let H : Finset (N ≃ₐ[K₀] N) := Finset.univ.filter (fun σ => Ideal.map (φ σ : A →+* A) P₁ = P₁)
  have h1H : (1 : N ≃ₐ[K₀] N) ∈ H := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hφ_one]
    exact Ideal.map_id P₁
  have hH_mul : ∀ τ ∈ H, ∀ η ∈ H, τ * η ∈ H := fun τ hτ η hη => by
    rw [Finset.mem_filter] at hτ hη ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcomp : (φ (τ * η) : A →+* A) = (φ τ : A →+* A).comp (φ η : A →+* A) := by
      ext x; rfl
    rw [hcomp, ← Ideal.map_map, hη.2, hτ.2]
  have hH_inv : ∀ τ ∈ H, τ⁻¹ ∈ H := fun τ hτ => by
    rw [Finset.mem_filter] at hτ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : Ideal.map (φ τ⁻¹ : A →+* A) (Ideal.map (φ τ : A →+* A) P₁) = P₁ := by
      rw [Ideal.map_map]
      have hcomp : (φ τ⁻¹ : A →+* A).comp (φ τ : A →+* A) = RingHom.id A := by
        ext x; exact congrArg Subtype.val (Subtype.ext (τ.symm_apply_apply x.1))
      rw [hcomp, Ideal.map_id]
    rwa [hτ.2] at h1
  let z : A := ∏ τ ∈ H, φ τ z₀
  have hz_P₁ : z - 1 ∈ P₁ := by
    rw [← Ideal.Quotient.eq]
    change Ideal.Quotient.mk P₁ (∏ τ ∈ H, φ τ z₀) = 1
    rw [map_prod]
    refine Finset.prod_eq_one fun τ hτ => ?_
    rw [Finset.mem_filter] at hτ
    have hmem : φ τ (z₀ - 1) ∈ P₁ := by
      rw [← hτ.2]
      exact Ideal.mem_map_of_mem _ hz₀_P₁
    rw [map_sub, map_one] at hmem
    exact Ideal.Quotient.eq.mpr hmem
  have hz_P₂ : z ∈ P₂ := by
    have hfactor : z = φ 1 z₀ * ∏ τ ∈ H.erase 1, φ τ z₀ :=
      (Finset.mul_prod_erase H (fun τ => φ τ z₀) h1H).symm
    rw [hfactor, hφ_one, RingEquiv.refl_apply]
    exact P₂.mul_mem_right _ (hz₀_other P₂S (fun h => hne (congrArg Subtype.val h).symm))
  have hz_fixed_H : ∀ τ ∈ H, φ τ z = z := fun τ hτ => by
    change φ τ (∏ η ∈ H, φ η z₀) = ∏ η ∈ H, φ η z₀
    rw [map_prod]
    refine Finset.prod_bij (fun η _ => τ * η) ?_ ?_ ?_ ?_
    · intro η hη; exact hH_mul τ hτ η hη
    · intro η₁ _ η₂ _ heq; exact mul_left_cancel heq
    · intro η hη
      exact ⟨τ⁻¹ * η, hH_mul τ⁻¹ (hH_inv τ hτ) η hη, by simp⟩
    · intro η _; exact (hφ_mul τ η z₀).symm
  have hz_not_H : ∀ σ : N ≃ₐ[K₀] N, σ ∉ H → φ σ z ∈ P₁ := fun σ hσ => by
    have hinv_ne : (⟨Ideal.map (φ σ⁻¹ : A →+* A) P₁, hmap_S σ⁻¹ P₁S⟩ : S) ≠ P₁S := by
      intro heq
      have h1 : Ideal.map (φ σ⁻¹ : A →+* A) P₁ = P₁ := congrArg Subtype.val heq
      have hσinv : σ⁻¹ ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      have hσin : (σ⁻¹)⁻¹ ∈ H := hH_inv σ⁻¹ hσinv
      rw [inv_inv] at hσin
      exact hσ hσin
    have hz₀_in : z₀ ∈ Ideal.map (φ σ⁻¹ : A →+* A) P₁ := hz₀_other _ hinv_ne
    have hσz₀ : φ σ z₀ ∈ P₁ := by
      have hmem := Ideal.mem_map_of_mem (φ σ : A →+* A) hz₀_in
      rw [Ideal.map_map] at hmem
      have hcomp : (φ σ : A →+* A).comp (φ σ⁻¹ : A →+* A) = RingHom.id A := by
        ext x; exact σ.apply_symm_apply x.1
      rw [hcomp, Ideal.map_id] at hmem
      exact hmem
    have hfactor : z = φ 1 z₀ * ∏ τ ∈ H.erase 1, φ τ z₀ :=
      (Finset.mul_prod_erase H (fun τ => φ τ z₀) h1H).symm
    rw [hfactor, map_mul, hφ_one, RingEquiv.refl_apply]
    exact P₁.mul_mem_right _ hσz₀
  -- Now study `g = minpoly (ValRing vK) z`
  have hz_int : IsIntegral (ValRing vK) z := Algebra.IsIntegral.isIntegral z
  let g : Polynomial (ValRing vK) := minpoly (ValRing vK) z
  have hg_monic : g.Monic := minpoly.monic hz_int
  have hg_map_K : g.map (algebraMap (ValRing vK) K₀) = minpoly K₀ (z : N) := by
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions (R := ValRing vK) (K := K₀) (L := N)
      (s := (z : N)) z.2
    have h2 : minpoly (ValRing vK) (z : N) = minpoly (ValRing vK) z :=
      minpoly.algHom_eq (IsScalarTower.toAlgHom (ValRing vK) A N) Subtype.val_injective z
    rw [h2] at h1
    exact h1.symm
  have hg_sep : (minpoly K₀ (z : N)).Separable := Algebra.IsSeparable.isSeparable K₀ (z : N)
  have hg_splits : ((minpoly K₀ (z : N)).map (algebraMap K₀ N)).Splits :=
    Normal.splits (F := K₀) (K := N) inferInstance (z : N)
  have hroot_orbit : ∀ y : N, Polynomial.aeval y (minpoly K₀ (z : N)) = 0 →
      ∃ σ : N ≃ₐ[K₀] N, σ (z : N) = y := by
    intro y hy
    let pb := IntermediateField.adjoin.powerBasis (IsIntegral.of_finite K₀ (z : N))
    have hmp : minpoly K₀ pb.gen = minpoly K₀ (z : N) := by
      have h1 := minpoly.algHom_eq (IntermediateField.val K₀⟮(z : N)⟯) Subtype.val_injective pb.gen
      simpa [pb] using h1.symm
    let lift_hom : K₀⟮(z : N)⟯ →ₐ[K₀] N := pb.lift y (hmp.symm ▸ hy)
    let ψ : N →ₐ[K₀] N := lift_hom.liftNormal N
    let σ : N ≃ₐ[K₀] N := AlgEquiv.ofBijective ψ (AlgHom.normal_bijective K₀ N N ψ)
    refine ⟨σ, ?_⟩
    change lift_hom.liftNormal N (algebraMap K₀⟮(z : N)⟯ N pb.gen) = y
    rw [AlgHom.liftNormal_commutes, pb.lift_gen]
    simp
  have hroots_nodup : ((minpoly K₀ (z : N)).map (algebraMap K₀ N)).roots.Nodup :=
    Polynomial.nodup_roots (hg_sep.map)
  have hroot_mem_A : ∀ y ∈ ((minpoly K₀ (z : N)).map (algebraMap K₀ N)).roots, y ∈ A := by
    intro y hy
    have heval : Polynomial.aeval y (minpoly K₀ (z : N)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact (Polynomial.mem_roots (Polynomial.map_monic_ne_zero (minpoly.monic
        (IsIntegral.of_finite K₀ (z : N))))).mp hy
    obtain ⟨σ, rfl⟩ := hroot_orbit y heval
    exact (φ σ z).2
  let Rfin : Finset A :=
    (((minpoly K₀ (z : N)).map (algebraMap K₀ N)).roots.toFinset).attach.image
      (fun y => ⟨y.1, hroot_mem_A y.1 (Multiset.mem_toFinset.mp y.2)⟩)
  have hRfin_prod : g.map (algebraMap (ValRing vK) A) =
      ∏ r ∈ Rfin, (Polynomial.X - Polynomial.C r) := by
    apply Polynomial.map_injective (algebraMap A N) Subtype.val_injective
    have hcomp_KN : (algebraMap A N).comp (algebraMap (ValRing vK) A) =
        (algebraMap K₀ N).comp (algebraMap (ValRing vK) K₀) := by
      ext r
      exact IsScalarTower.algebraMap_apply (ValRing vK) K₀ N r
    rw [Polynomial.map_map, hcomp_KN, ← Polynomial.map_map, hg_map_K]
    rw [Polynomial.map_prod]
    have hmon : ((minpoly K₀ (z : N)).map (algebraMap K₀ N)).Monic :=
      (minpoly.monic (IsIntegral.of_finite K₀ (z : N))).map _
    have hsplit_eq : (minpoly K₀ (z : N)).map (algebraMap K₀ N) =
        (((minpoly K₀ (z : N)).map (algebraMap K₀ N)).roots.map
          (fun y => Polynomial.X - Polynomial.C y)).prod :=
      hg_splits.eq_prod_roots_of_monic hmon
    rw [hsplit_eq]
    rw [show (((minpoly K₀ (z : N)).map (algebraMap K₀ N)).roots.map
        (fun y => Polynomial.X - Polynomial.C y)).prod =
        ∏ y ∈ ((minpoly K₀ (z : N)).map (algebraMap K₀ N)).roots.toFinset,
          (Polynomial.X - Polynomial.C y) by
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hroots_nodup]]
    rw [Finset.prod_image (by
      intro a _ b _ hab
      exact Subtype.ext (congrArg (fun x : A => x.1) hab))]
    rw [← Finset.prod_attach (s := ((minpoly K₀ (z : N)).map (algebraMap K₀ N)).roots.toFinset)
      (f := fun y : N => Polynomial.X - Polynomial.C y)]
    refine Finset.prod_congr rfl fun y _ => by simp
  have hz_mem_Rfin : z ∈ Rfin := by
    have hz_root : (z : N) ∈ ((minpoly K₀ (z : N)).map (algebraMap K₀ N)).roots := by
      rw [Polynomial.mem_roots (Polynomial.map_monic_ne_zero
        (minpoly.monic (IsIntegral.of_finite K₀ (z : N)))), Polynomial.IsRoot.def,
        ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
      exact minpoly.aeval K₀ (z : N)
    exact Finset.mem_image.mpr ⟨⟨(z : N), Multiset.mem_toFinset.mpr hz_root⟩,
      Finset.mem_attach _ _, rfl⟩
  have hRfin_other_P₁ : ∀ r ∈ Rfin, r ≠ z → r ∈ P₁ := by
    intro r hr hrz
    rcases Finset.mem_image.mp hr with ⟨⟨y, hy⟩, _, rfl⟩
    have hy' : y ∈ ((minpoly K₀ (z : N)).map (algebraMap K₀ N)).roots :=
      Multiset.mem_toFinset.mp hy
    have heval : Polynomial.aeval y (minpoly K₀ (z : N)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact (Polynomial.mem_roots (Polynomial.map_monic_ne_zero
        (minpoly.monic (IsIntegral.of_finite K₀ (z : N))))).mp hy'
    obtain ⟨σ, hσy⟩ := hroot_orbit y heval
    have hr_eq : (⟨y, hroot_mem_A y hy'⟩ : A) = φ σ z := Subtype.ext hσy.symm
    have hσ_not_H : σ ∉ H := fun hσH => hrz (hr_eq.trans (hz_fixed_H σ hσH))
    rw [hr_eq]
    exact hz_not_H σ hσ_not_H
  -- Reduce `g` modulo `P₁`
  let Q₁ := A ⧸ P₁
  let _ : CommRing Q₁ := Ideal.Quotient.commRing P₁
  let q₁ : A →+* Q₁ := Ideal.Quotient.mk P₁
  have hmap_finset_prod : ∀ (s : Finset A) (f : A → Polynomial A),
      (∏ r ∈ s, f r).map q₁ = ∏ r ∈ s, (f r).map q₁ := fun s f => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Polynomial.map_mul, ih, Finset.prod_insert ha]
  have hg_mod : g.map (q₁.comp (algebraMap (ValRing vK) A)) =
      (Polynomial.X - 1) * Polynomial.X ^ (Rfin.erase z).card := by
    rw [← Polynomial.map_map, hRfin_prod, hmap_finset_prod,
      ← Finset.mul_prod_erase Rfin _ hz_mem_Rfin]
    congr 1
    · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      have hqz : q₁ z = 1 := Ideal.Quotient.eq.mpr hz_P₁
      rw [hqz, map_one]
    · calc ∏ r ∈ Rfin.erase z, (Polynomial.X - Polynomial.C r).map q₁
          = ∏ _r ∈ Rfin.erase z, (Polynomial.X : Polynomial Q₁) := by
            refine Finset.prod_congr rfl fun r hr => ?_
            have hr_mem : r ∈ P₁ :=
              hRfin_other_P₁ r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr)
            have hqr : q₁ r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr_mem
            simp [hqr]
        _ = Polynomial.X ^ (Rfin.erase z).card := Finset.prod_const _
  have hg_eval1 : g.eval 1 ∈ 𝔪K := by
    rw [← hcomap_eq P₁ hP₁, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    change q₁ (algebraMap (ValRing vK) A (g.eval 1)) = 0
    have h1 : q₁ (algebraMap (ValRing vK) A (g.eval 1)) =
        (g.map (q₁.comp (algebraMap (ValRing vK) A))).eval 1 := by
      rw [Polynomial.eval_map, ← RingHom.comp_apply,
        ← Polynomial.eval₂_at_apply (q₁.comp (algebraMap (ValRing vK) A)) 1, map_one]
    rw [h1, hg_mod]
    simp
  have hg_deriv1 : IsUnit (g.derivative.eval 1) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    change g.derivative.eval 1 ∈ 𝔪K at hmem
    rw [← hcomap_eq P₁ hP₁, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem] at hmem
    have h1 : q₁ (algebraMap (ValRing vK) A (g.derivative.eval 1)) =
        ((g.map (q₁.comp (algebraMap (ValRing vK) A))).derivative).eval 1 := by
      rw [Polynomial.derivative_map, Polynomial.eval_map, ← RingHom.comp_apply,
        ← Polynomial.eval₂_at_apply (q₁.comp (algebraMap (ValRing vK) A)) 1, map_one]
    have h2 : ((g.map (q₁.comp (algebraMap (ValRing vK) A))).derivative).eval 1 = 1 := by
      rw [hg_mod, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_one, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul, add_zero,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow]
    have _ : Nontrivial (A ⧸ P₁) := Ideal.Quotient.nontrivial_iff.mpr hP₁.ne_top
    exact one_ne_zero (h2.symm.trans (h1.symm.trans hmem))
  -- Apply Hensel's Lemma on `ValRing vK`
  obtain ⟨a, ha_root, _⟩ := HenselianLocalRing.is_henselian g hg_monic 1 hg_eval1 hg_deriv1
  have ha_root_K : (minpoly K₀ (z : N)).eval (a : K₀) = 0 := by
    rw [← hg_map_K, Polynomial.eval_map]
    change g.eval₂ (algebraMap (ValRing vK) K₀) (algebraMap (ValRing vK) K₀ a) = 0
    rw [Polynomial.eval₂_at_apply, show g.eval a = 0 from ha_root, map_zero]
  have hdvd : Polynomial.X - Polynomial.C (a : K₀) ∣ minpoly K₀ (z : N) :=
    Polynomial.dvd_iff_isRoot.mpr ha_root_K
  have hirr : Irreducible (minpoly K₀ (z : N)) := minpoly.irreducible (IsIntegral.of_finite K₀ (z : N))
  have hlin_deg : (Polynomial.X - Polynomial.C (a : K₀)).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C _
  have hmp_eq : minpoly K₀ (z : N) = Polynomial.X - Polynomial.C (a : K₀) := by
    rcases hdvd with ⟨q, hq⟩
    have hq_unit : IsUnit q := (hirr.isUnit_or_isUnit hq).resolve_left
      (Polynomial.not_isUnit_of_natDegree_pos _ (by omega))
    have hq_eq1 : q = 1 := by
      have hlead := congrArg Polynomial.leadingCoeff hq
      rw [(minpoly.monic (IsIntegral.of_finite K₀ (z : N))).leadingCoeff,
        Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C (a : K₀)).leadingCoeff, one_mul] at hlead
      have hq0 : q = Polynomial.C (q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hq_unit)
      rw [hq0, Polynomial.leadingCoeff_C] at hlead
      rw [hq0, ← hlead, map_one]
    rw [hq, hq_eq1, mul_one]
  have hz_eq_a : z = algebraMap (ValRing vK) A a := by
    have hev := minpoly.aeval K₀ (z : N)
    rw [hmp_eq, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hev
    exact Subtype.ext (hev.trans (IsScalarTower.algebraMap_apply (ValRing vK) K₀ N a).symm)
  have ha_in_𝔪K : a ∈ 𝔪K := by
    rw [← hcomap_eq P₂ hP₂, Ideal.mem_comap, ← hz_eq_a]
    exact hz_P₂
  have hz_in_P₁ : z ∈ P₁ := by
    rw [hz_eq_a]
    have : a ∈ Ideal.comap (algebraMap (ValRing vK) A) P₁ := (hcomap_eq P₁ hP₁).symm ▸ ha_in_𝔪K
    exact this
  have h1_in_P₁ : (1 : A) ∈ P₁ := by
    have := P₁.sub_mem hz_in_P₁ hz_P₁
    simpa using this
  exact hP₁.ne_top (Ideal.eq_top_of_isUnit_mem P₁ h1_in_P₁ isUnit_one)

/-- Helper: given a finite separable extension `L₀ / K₀` and a separable polynomial `h ∈ K₀[X]`,
construct a finite Galois extension `N / K₀` (in the same universe `u`) admitting an `L₀`-algebra
structure (`IsScalarTower K₀ L₀ N`) in which `h` splits. -/
private theorem exists_galois_tower_splitting {K₀ L₀ : Type u} [Field K₀] [Field L₀]
    [Algebra K₀ L₀] [Module.Finite K₀ L₀] [Algebra.IsSeparable K₀ L₀]
    (h : Polynomial K₀) (hh_sep : h.Separable) :
    ∃ (N : Type u) (_ : Field N) (_ : Algebra K₀ N) (_ : FiniteDimensional K₀ N)
      (_ : IsGalois K₀ N) (_ : Algebra L₀ N) (_ : IsScalarTower K₀ L₀ N),
      (h.map (algebraMap K₀ N)).Splits := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K₀ L₀
  let pα : Polynomial K₀ := minpoly K₀ α
  have hpα_irr : Irreducible pα := minpoly.irreducible (IsIntegral.of_finite K₀ α)
  have hpα_sep : pα.Separable := Algebra.IsSeparable.isSeparable K₀ α
  have hF_exists : ∃ F : Polynomial K₀, F.Separable ∧ pα ∣ F ∧ h ∣ F := by
    by_cases hdvd : pα ∣ h
    · exact ⟨h, hh_sep, hdvd, dvd_refl h⟩
    · refine ⟨pα * h, ?_, dvd_mul_right pα h, dvd_mul_left h pα⟩
      have hcop : IsCoprime pα h := by
        have hmax : (Ideal.span {pα}).IsMaximal :=
          PrincipalIdealRing.isMaximal_of_irreducible hpα_irr
        have htop : Ideal.span {pα} ⊔ Ideal.span {h} = ⊤ := by
          by_contra hne_top
          have heq : Ideal.span {pα} = Ideal.span {pα} ⊔ Ideal.span {h} :=
            hmax.eq_of_le hne_top le_sup_left
          have hh_mem : h ∈ Ideal.span {pα} := by
            rw [heq]
            exact (le_sup_right : Ideal.span {h} ≤ _) (Ideal.subset_span rfl)
          exact hdvd (Ideal.mem_span_singleton.mp hh_mem)
        have h1 : (1 : Polynomial K₀) ∈ Ideal.span {pα} ⊔ Ideal.span {h} := htop ▸ Submodule.mem_top
        rw [Submodule.mem_sup] at h1
        rcases h1 with ⟨u, hu, v, hv, huv⟩
        rcases Ideal.mem_span_singleton.mp hu with ⟨a, rfl⟩
        rcases Ideal.mem_span_singleton.mp hv with ⟨b, rfl⟩
        exact ⟨a, b, by linear_combination huv⟩
      exact hpα_sep.mul hh_sep hcop
  obtain ⟨F, hF_sep, hpα_dvd, hh_dvd⟩ := hF_exists
  let N : Type u := F.SplittingField
  have _ : IsGalois K₀ N := IsGalois.of_separable_splitting_field hF_sep
  have hF_splits : (F.map (algebraMap K₀ N)).Splits := Polynomial.SplittingField.splits F
  have hF_map_ne : F.map (algebraMap K₀ N) ≠ 0 :=
    Polynomial.map_ne_zero hF_sep.ne_zero
  have hpα_splits : (pα.map (algebraMap K₀ N)).Splits :=
    hF_splits.of_dvd hF_map_ne (Polynomial.map_dvd (algebraMap K₀ N) hpα_dvd)
  have hh_splits : (h.map (algebraMap K₀ N)).Splits :=
    hF_splits.of_dvd hF_map_ne (Polynomial.map_dvd (algebraMap K₀ N) hh_dvd)
  have hpα_deg : (pα.map (algebraMap K₀ N)).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K₀ N).injective]
    exact ne_of_gt (minpoly.natDegree_pos (IsIntegral.of_finite K₀ α))
  obtain ⟨β, hβ_mem⟩ := Multiset.exists_mem_of_ne_zero (hpα_splits.roots_ne_zero hpα_deg)
  have hβ_root : Polynomial.aeval β pα = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact (Polynomial.mem_roots (Polynomial.map_ne_zero hpα_sep.ne_zero)).mp hβ_mem
  let pb := IntermediateField.adjoin.powerBasis (IsIntegral.of_finite K₀ α)
  have hmp : minpoly K₀ pb.gen = pα := by
    have h1 := minpoly.algHom_eq (IntermediateField.val K₀⟮α⟯) Subtype.val_injective pb.gen
    simpa [pb, pα] using h1.symm
  have hβ_aeval : Polynomial.aeval β (minpoly K₀ pb.gen) = 0 := by
    rw [hmp]; exact hβ_root
  let eTop : L₀ ≃ₐ[K₀] K₀⟮α⟯ :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hα.symm)
  let emb : L₀ →ₐ[K₀] N := (pb.lift β hβ_aeval).comp eTop.toAlgHom
  let _ : Algebra L₀ N := emb.toRingHom.toAlgebra
  have _ : IsScalarTower K₀ L₀ N := IsScalarTower.of_algebraMap_eq fun x => (emb.commutes x).symm
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hh_splits⟩

/-- **Valuation Ring = Integral Closure & DVR & Finiteness** for any finite separable extension
`L₀ / K₀` of a Henselian discretely valued field `(K₀, vK)`. -/
theorem valRing_eq_integralClosure_and_dvr {K₀ L₀ : Type u} [Field K₀] [Field L₀]
    [Algebra K₀ L₀] [Module.Finite K₀ L₀] [Algebra.IsSeparable K₀ L₀]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (vK : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing vK)]
    (vL : Valuation L₀ Γ₀) {t₀ : K₀}
    (ht₀_pos : 0 < vK t₀) (ht₀_lt : vK t₀ < 1)
    (hdisc : ∀ x : K₀, x ≠ 0 → ∃ n : ℤ, vK x = vK (t₀ ^ n))
    (hext : ∀ x : K₀, vL (algebraMap K₀ L₀ x) = vK x) :
    letI : Algebra (ValRing vK) L₀ := ((algebraMap K₀ L₀).comp (ValRing vK).subtype).toAlgebra
    (∀ y : L₀, y ∈ ValRing vL ↔ y ∈ integralClosure (ValRing vK) L₀) ∧
      IsDiscreteValuationRing (ValRing vL) ∧
      letI : Algebra (ValRing vK) (ValRing vL) :=
        (RingHom.codRestrict ((algebraMap K₀ L₀).comp (ValRing vK).subtype)
          (ValRing vL).toSubring (fun x => by
            change vL (algebraMap K₀ L₀ x.1) ≤ 1; rw [hext]; exact x.2)).toAlgebra
      Module.Finite (ValRing vK) (ValRing vL) := by
  classical
  have _ : IsDiscreteValuationRing (ValRing vK) :=
    isDiscreteValuationRing_of_uniformizer vK ht₀_pos ht₀_lt hdisc
  let _ : Algebra (ValRing vK) L₀ := ((algebraMap K₀ L₀).comp (ValRing vK).subtype).toAlgebra
  have _ : IsScalarTower (ValRing vK) K₀ L₀ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := integralClosure (ValRing vK) L₀
  have _ : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain (ValRing vK) K₀ L₀ B
  have _ : Module.Finite (ValRing vK) B := IsIntegralClosure.finite (ValRing vK) K₀ L₀ B
  -- Step 1: Every element integral over `ValRing vK` lies in `ValRing vL`.
  have hB_le : ∀ y : L₀, y ∈ B → y ∈ ValRing vL := by
    intro y hy
    change vL y ≤ 1
    by_contra hgt
    have hvy_gt : 1 < vL y := not_le.mp hgt
    rcases hy with ⟨p, hp_monic, hp_eval⟩
    set n := p.natDegree
    have hn_pos : 0 < n := by
      by_contra h0
      have hdeg0 : p.natDegree = 0 := by omega
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_monic hdeg0
      rw [hp1, Polynomial.eval₂_one] at hp_eval
      exact one_ne_zero hp_eval
    have hsplit : y ^ n + ∑ i ∈ Finset.range n,
        algebraMap (ValRing vK) L₀ (p.coeff i) * y ^ i = 0 := by
      have hev := Polynomial.eval₂_eq_sum_range (f := algebraMap (ValRing vK) L₀) (x := y) (p := p)
      rw [Finset.sum_range_succ, hp_monic.coeff_natDegree, map_one, one_mul, add_comm] at hev
      exact hev.symm.trans hp_eval
    have hsum_lt : vL (∑ i ∈ Finset.range n,
        algebraMap (ValRing vK) L₀ (p.coeff i) * y ^ i) < vL (y ^ n) := by
      have hterm_lt : ∀ i ∈ Finset.range n,
          vL (algebraMap (ValRing vK) L₀ (p.coeff i) * y ^ i) < vL (y ^ n) := by
        intro i hi
        have hi_lt : i < n := Finset.mem_range.mp hi
        rw [map_mul, map_pow, map_pow]
        have hc_le : vL (algebraMap (ValRing vK) L₀ (p.coeff i)) ≤ 1 := by
          change vL (algebraMap K₀ L₀ (p.coeff i : K₀)) ≤ 1
          rw [hext]; exact (p.coeff i).2
        have hpow_lt : vL y ^ i < vL y ^ n := by
          have hdiff : vL y ^ n = vL y ^ i * vL y ^ (n - i) := by
            rw [← pow_add, Nat.add_sub_of_le hi_lt.le]
          rw [hdiff]
          have h1 : 1 < vL y ^ (n - i) := one_lt_pow₀ hvy_gt (by omega)
          calc vL y ^ i = vL y ^ i * 1 := (mul_one _).symm
            _ < vL y ^ i * vL y ^ (n - i) :=
                mul_lt_mul_of_pos_left h1 (pow_pos (lt_trans zero_lt_one hvy_gt) i)
        calc vL (algebraMap (ValRing vK) L₀ (p.coeff i)) * vL y ^ i
            ≤ 1 * vL y ^ i := mul_le_mul_of_nonneg_right hc_le zero_le
          _ = vL y ^ i := one_mul _
          _ < vL y ^ n := hpow_lt
      exact Valuation.map_sum_lt vL
        (by rw [map_pow]; exact ne_of_gt (pow_pos (lt_trans zero_lt_one hvy_gt) n))
        hterm_lt
    have hneg : y ^ n = -(∑ i ∈ Finset.range n,
        algebraMap (ValRing vK) L₀ (p.coeff i) * y ^ i) :=
      eq_neg_of_add_eq_zero_left hsplit
    have hveq : vL (y ^ n) = vL (∑ i ∈ Finset.range n,
        algebraMap (ValRing vK) L₀ (p.coeff i) * y ^ i) := by
      rw [hneg, Valuation.map_neg]
    exact lt_irrefl _ (hveq ▸ hsum_lt)
  -- Step 2: `B` has a unique maximal ideal (embed `L₀` into a finite Galois `N / K₀`).
  obtain ⟨N, _, _, _, _, _, _, _⟩ :=
    exists_galois_tower_splitting (K₀ := K₀) (L₀ := L₀) Polynomial.X Polynomial.separable_X
  let _ : Algebra (ValRing vK) N := ((algebraMap K₀ N).comp (ValRing vK).subtype).toAlgebra
  have _ : IsScalarTower (ValRing vK) K₀ N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : IsScalarTower (ValRing vK) L₀ N := IsScalarTower.of_algebraMap_eq fun r =>
    (IsScalarTower.algebraMap_apply K₀ L₀ N r.1)
  let A := integralClosure (ValRing vK) N
  have hA_uniq := unique_prime_over_maxIdeal_of_henselian vK (N := N)
  let embBA : B →+* A :=
    { toFun := fun b => ⟨algebraMap L₀ N b.1, b.2.map (IsScalarTower.toAlgHom (ValRing vK) L₀ N)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x.1 y.1)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) }
  have hemb_int : embBA.IsIntegral := fun a => by
    have haA : IsIntegral (ValRing vK) a := by
      rcases a.2 with ⟨p, hpm, hpe⟩
      refine ⟨p, hpm, Subtype.ext ?_⟩
      change (Subalgebra.val A).toRingHom (p.eval₂ (algebraMap (ValRing vK) A) a) = 0
      rw [Polynomial.hom_eval₂]
      exact hpe
    have hcomp : algebraMap (ValRing vK) A = embBA.comp (algebraMap (ValRing vK) B) := by
      ext r
      change algebraMap K₀ N r.1 = algebraMap L₀ N (algebraMap K₀ L₀ r.1)
      exact IsScalarTower.algebraMap_apply K₀ L₀ N r.1
    rcases haA with ⟨p, hpm, hpe⟩
    refine ⟨p.map (algebraMap (ValRing vK) B), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← hcomp]
    exact hpe
  have hB_uniq_max : ∀ Q₁ Q₂ : Ideal B, Q₁.IsMaximal → Q₂.IsMaximal → Q₁ = Q₂ := by
    intro Q₁ Q₂ hQ₁ hQ₂
    let _ : Algebra B A := embBA.toAlgebra
    have _ : Algebra.IsIntegral B A := ⟨hemb_int⟩
    have hinjBA : Function.Injective embBA := fun x y hxy =>
      Subtype.ext ((algebraMap L₀ N).injective (congrArg Subtype.val hxy))
    have hker : RingHom.ker (algebraMap B A) = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot (algebraMap B A)).mp hinjBA
    obtain ⟨P₁, hP₁_max, hP₁_over⟩ :=
      Ideal.exists_ideal_over_maximal_of_isIntegral (R := B) (S := A) Q₁ (hker ▸ bot_le)
    obtain ⟨P₂, hP₂_max, hP₂_over⟩ :=
      Ideal.exists_ideal_over_maximal_of_isIntegral (R := B) (S := A) Q₂ (hker ▸ bot_le)
    have hPeq : P₁ = P₂ := hA_uniq P₁ P₂ hP₁_max hP₂_max
    rw [← hP₁_over, ← hP₂_over, hPeq]
  have _ : IsLocalRing B := by
    obtain ⟨Q₀, hQ₀⟩ := Ideal.exists_maximal B
    exact IsLocalRing.of_unique_max_ideal ⟨Q₀, hQ₀, fun Q hQ => hB_uniq_max Q Q₀ hQ hQ₀⟩
  have _ : IsPrincipalIdealRing B :=
    IsPrincipalIdealRing.of_finite_maximals
      ((Set.finite_singleton (IsLocalRing.maximalIdeal B)).subset fun I hI =>
        IsLocalRing.eq_maximalIdeal hI)
  let πK_B : B := algebraMap (ValRing vK) B ⟨t₀, ht₀_lt.le⟩
  have hπK_B_ne : πK_B ≠ 0 := by
    intro h0
    have h1 : algebraMap K₀ L₀ t₀ = 0 := congrArg Subtype.val h0
    have ht₀_ne : t₀ ≠ 0 := by intro h; rw [h, vK.map_zero] at ht₀_pos; exact lt_irrefl _ ht₀_pos
    exact ht₀_ne ((algebraMap K₀ L₀).injective (h1.trans (map_zero _).symm))
  have hπK_B_not_unit : ¬ IsUnit πK_B := by
    intro hu
    rcases hu with ⟨u, hu⟩
    have hv1 : vL (πK_B : L₀) * vL ((↑u⁻¹ : B) : L₀) = 1 := by
      rw [← map_mul]
      have hmul : (πK_B : L₀) * ((↑u⁻¹ : B) : L₀) = 1 := by
        have := congrArg Subtype.val (show πK_B * (↑u⁻¹ : B) = 1 by rw [← hu]; exact u.mul_inv)
        simpa using this
      rw [hmul, map_one]
    have hv_lt : vL (πK_B : L₀) < 1 := by
      change vL (algebraMap K₀ L₀ t₀) < 1
      rw [hext]; exact ht₀_lt
    have hv_le : vL ((↑u⁻¹ : B) : L₀) ≤ 1 := hB_le _ (↑u⁻¹ : B).2
    have hlt1 : vL (πK_B : L₀) * vL ((↑u⁻¹ : B) : L₀) < 1 := by
      calc vL (πK_B : L₀) * vL ((↑u⁻¹ : B) : L₀)
          ≤ vL (πK_B : L₀) * 1 := mul_le_mul_of_nonneg_left hv_le zero_le
        _ = vL (πK_B : L₀) := mul_one _
        _ < 1 := hv_lt
    exact ne_of_lt hlt1 hv1
  have _ : IsDiscreteValuationRing B :=
    { toIsPrincipalIdealRing := inferInstance
      toIsLocalRing := inferInstance
      not_a_field' := fun hbot => hπK_B_ne (by
        have hmem : πK_B ∈ IsLocalRing.maximalIdeal B :=
          (IsLocalRing.mem_maximalIdeal πK_B).mpr hπK_B_not_unit
        rw [hbot] at hmem
        exact Ideal.mem_bot.mp hmem) }
  -- Step 3: `B` is a DVR (hence a `ValuationRing`) with fraction field `L₀`, hence `ValRing vL = B`.
  have _ : IsFractionRing B L₀ := integralClosure.isFractionRing_of_finite_extension K₀ L₀
  have _ : ValuationRing B := inferInstance
  have hval_iff : ∀ y : L₀, y ∈ ValRing vL ↔ y ∈ B := by
    intro y
    refine ⟨fun hy => ?_, hB_le y⟩
    by_contra hyB
    have hy0 : y ≠ 0 := fun h => hyB (h ▸ B.zero_mem)
    have hvalB : ∀ x : L₀, x ∈ B ∨ x⁻¹ ∈ B := fun x => by
      obtain ⟨p, q, hq_nzd, hq_eq⟩ := IsFractionRing.div_surjective (A := B) x
      have hq0 : (q : L₀) ≠ 0 := by
        have := nonZeroDivisors.ne_zero hq_nzd
        intro h0; exact this (Subtype.ext h0)
      rcases ValuationRing.cond p q with ⟨c, hc | hc⟩
      · right
        by_cases hp0 : (p : L₀) = 0
        · rw [← hq_eq]
          change (p : L₀) / (q : L₀) = _ at *
          simp [hp0]
        · have hx_inv : x⁻¹ = (c : L₀) := by
            have hq_mul : (q : L₀) = (p : L₀) * (c : L₀) := (congrArg Subtype.val hc).symm
            rw [← hq_eq]
            change ((p : L₀) / (q : L₀))⁻¹ = (c : L₀)
            rw [inv_div, hq_mul, mul_div_cancel_left₀ _ hp0]
          rw [hx_inv]; exact c.2
      · left
        have hx : x = (c : L₀) := by
          have hp_mul : (p : L₀) = (q : L₀) * (c : L₀) := (congrArg Subtype.val hc).symm
          rw [← hq_eq]
          change (p : L₀) / (q : L₀) = (c : L₀)
          rw [hp_mul, mul_div_cancel_left₀ _ hq0]
        rw [hx]; exact c.2
    have hyinvB : y⁻¹ ∈ B := (hvalB y).resolve_left hyB
    let yinv : B := ⟨y⁻¹, hyinvB⟩
    have hyinv_not_unit : ¬ IsUnit yinv := by
      intro hu
      rcases hu with ⟨u, hu⟩
      have hy_eq : y = ((↑u⁻¹ : B) : L₀) := by
        have h1 : y⁻¹ * ((↑u⁻¹ : B) : L₀) = 1 := by
          have := congrArg Subtype.val (show yinv * (↑u⁻¹ : B) = 1 by rw [← hu]; exact u.mul_inv)
          simpa [yinv] using this
        have := congrArg (y * ·) h1
        simp only [← mul_assoc, mul_inv_cancel₀ hy0, one_mul, mul_one] at this
        exact this.symm
      exact hyB (hy_eq ▸ (↑u⁻¹ : B).2)
    let incl : B →+* ValRing vL :=
      { toFun := fun b => ⟨b.1, hB_le b.1 b.2⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hP_prime : (Ideal.comap incl (MaxIdeal vL)).IsPrime := inferInstance
    have hP_ne_bot : Ideal.comap incl (MaxIdeal vL) ≠ ⊥ := by
      intro hbot
      have hmem : πK_B ∈ Ideal.comap incl (MaxIdeal vL) := by
        rw [Ideal.mem_comap, mem_maxIdeal_iff]
        change vL (algebraMap K₀ L₀ t₀) < 1
        rw [hext]; exact ht₀_lt
      rw [hbot] at hmem
      exact hπK_B_ne (Ideal.mem_bot.mp hmem)
    have hP_eq_max : Ideal.comap incl (MaxIdeal vL) = IsLocalRing.maximalIdeal B :=
      IsLocalRing.eq_maximalIdeal (hP_prime.isMaximal hP_ne_bot)
    have hyinv_max : yinv ∈ Ideal.comap incl (MaxIdeal vL) := by
      rw [hP_eq_max]; exact (IsLocalRing.mem_maximalIdeal yinv).mpr hyinv_not_unit
    have hlt : vL y⁻¹ < 1 := (mem_maxIdeal_iff vL (incl yinv)).mp hyinv_max
    rw [map_inv₀] at hlt
    have hvy_pos : 0 < vL y := lt_of_le_of_ne zero_le (Ne.symm (vL.ne_zero_iff.mpr hy0))
    have h1_lt : 1 < vL y := by
      have := mul_lt_mul_of_pos_right hlt hvy_pos
      rwa [inv_mul_cancel₀ (ne_of_gt hvy_pos), one_mul] at this
    exact not_lt_of_ge hy h1_lt
  -- Step 4: Transport `IsDiscreteValuationRing` and `Module.Finite` along `B ≃ₐ ValRing vL`.
  let _ : Algebra (ValRing vK) (ValRing vL) :=
    (RingHom.codRestrict ((algebraMap K₀ L₀).comp (ValRing vK).subtype)
      (ValRing vL).toSubring (fun x => by
        change vL (algebraMap K₀ L₀ x.1) ≤ 1; rw [hext]; exact x.2)).toAlgebra
  let eRing : B ≃ₐ[ValRing vK] ValRing vL :=
    { toFun := fun b => ⟨b.1, (hval_iff b.1).mpr b.2⟩
      invFun := fun b => ⟨b.1, (hval_iff b.1).mp b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hDVR_L : IsDiscreteValuationRing (ValRing vL) := by
    have hPIR_L : IsPrincipalIdealRing (ValRing vL) :=
      IsPrincipalIdealRing.of_surjective eRing.toRingEquiv.toRingHom eRing.surjective
    exact
      { toIsPrincipalIdealRing := hPIR_L
        toIsLocalRing := inferInstance
        not_a_field' := fun hbot => by
          have hmem : (⟨algebraMap K₀ L₀ t₀, by change vL _ ≤ 1; rw [hext]; exact ht₀_lt.le⟩ :
              ValRing vL) ∈ IsLocalRing.maximalIdeal (ValRing vL) := by
            change _ ∈ MaxIdeal vL
            rw [mem_maxIdeal_iff]; change vL (algebraMap K₀ L₀ t₀) < 1; rw [hext]; exact ht₀_lt
          rw [hbot] at hmem
          have h0 : algebraMap K₀ L₀ t₀ = 0 := congrArg Subtype.val (Ideal.mem_bot.mp hmem)
          have ht₀_ne : t₀ ≠ 0 := by intro h; rw [h, vK.map_zero] at ht₀_pos; exact lt_irrefl _ ht₀_pos
          exact ht₀_ne ((algebraMap K₀ L₀).injective (h0.trans (map_zero _).symm)) }
  have hFin_L : Module.Finite (ValRing vK) (ValRing vL) :=
    Module.Finite.equiv eRing.toLinearEquiv
  exact ⟨hval_iff, hDVR_L, hFin_L⟩

/-- **Teichmüller Ring Homomorphism** `teich : kL →+* ValRing vL` splitting `ResField vL ≃+* kL`
for any finite separable extension `L₀ / K₀` of a Henselian discretely valued field of char `p`
with finite residue field `kL`. -/
theorem exists_teichmuller_section {p : ℕ} [Fact p.Prime]
    {K₀ L₀ : Type u} [Field K₀] [CharP K₀ p] [Field L₀] [CharP L₀ p]
    [Algebra K₀ L₀] [Module.Finite K₀ L₀] [Algebra.IsSeparable K₀ L₀]
    {kL : Type u} [Field kL] [Fintype kL] [CharP kL p]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (vK : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing vK)]
    (vL : Valuation L₀ Γ₀) {t₀ : K₀}
    (ht₀_pos : 0 < vK t₀) (ht₀_lt : vK t₀ < 1)
    (hdisc : ∀ x : K₀, x ≠ 0 → ∃ n : ℤ, vK x = vK (t₀ ^ n))
    (hext : ∀ x : K₀, vL (algebraMap K₀ L₀ x) = vK x)
    (eL : ResField vL ≃+* kL) :
    ∃ teich : kL →+* ValRing vL,
      (∀ c : kL, eL (resMap vL (teich c)) = c) ∧
      (∀ c : kL, teich c ^ Fintype.card kL = teich c) := by
  classical
  set q := Fintype.card kL
  have hq_gt1 : 1 < q := Fintype.one_lt_card
  have hcard_pow : ∃ r : ℕ, 1 ≤ r ∧ q = p ^ r := by
    obtain ⟨r, hcard⟩ := FiniteField.card kL p
    refine ⟨r.1, r.2, ?_⟩
    convert hcard.2
    rfl
  obtain ⟨r, hr_pos, hq_eq⟩ := hcard_pow
  have _ : IsDiscreteValuationRing (ValRing vK) :=
    isDiscreteValuationRing_of_uniformizer vK ht₀_pos ht₀_lt hdisc
  have hval_res := valRing_eq_integralClosure_and_dvr vK vL ht₀_pos ht₀_lt hdisc hext
  have hq_cast_K : (q : K₀) = 0 := by
    rw [hq_eq, Nat.cast_pow, CharP.cast_eq_zero K₀ p, zero_pow (by omega)]
  have hsep_Xq : (Polynomial.X ^ q - Polynomial.X : Polynomial K₀).Separable := by
    rw [Polynomial.Separable]
    have hderiv : Polynomial.derivative (Polynomial.X ^ q - Polynomial.X : Polynomial K₀) = -1 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
        hq_cast_K, map_zero, zero_mul, zero_sub]
    rw [hderiv]
    exact ⟨0, -1, by ring⟩
  obtain ⟨N, _, _, _, _, _, _, hXq_splits⟩ :=
    exists_galois_tower_splitting (K₀ := K₀) (L₀ := L₀) (Polynomial.X ^ q - Polynomial.X) hsep_Xq
  let _ : Algebra (ValRing vK) L₀ := ((algebraMap K₀ L₀).comp (ValRing vK).subtype).toAlgebra
  have _ : IsScalarTower (ValRing vK) K₀ L₀ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _ : Algebra (ValRing vK) N := ((algebraMap K₀ N).comp (ValRing vK).subtype).toAlgebra
  have _ : IsScalarTower (ValRing vK) K₀ N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : IsScalarTower (ValRing vK) L₀ N := IsScalarTower.of_algebraMap_eq fun r =>
    IsScalarTower.algebraMap_apply K₀ L₀ N r.1
  have _ : IsGalois L₀ N := IsGalois.tower_top_of_isGalois K₀ L₀ N
  have _ : FiniteDimensional L₀ N := Module.Finite.of_restrictScalars_finite K₀ L₀ N
  let A := integralClosure (ValRing vK) N
  have _ : CharP N p := charP_of_injective_algebraMap (algebraMap K₀ N).injective p
  have _ : CharP A p := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff N p n, ← Subtype.coe_inj]
    simp⟩
  have _ : CharP (ValRing vL) p := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff L₀ p n, ← Subtype.coe_inj]
    simp⟩
  have hA_uniq := unique_prime_over_maxIdeal_of_henselian vK (N := N)
  have _ : IsLocalRing A := by
    obtain ⟨M₀, hM₀⟩ := Ideal.exists_maximal A
    exact IsLocalRing.of_unique_max_ideal ⟨M₀, hM₀, fun M hM => hA_uniq M M₀ hM hM₀⟩
  let 𝔪A := IsLocalRing.maximalIdeal A
  -- Embed `ValRing vL` into `A` (since `ValRing vL = integralClosure (ValRing vK) L₀`).
  have hmemA : ∀ x : ValRing vL, algebraMap L₀ N x.1 ∈ A := fun x =>
    ((hval_res.1 x.1).mp x.2).map (IsScalarTower.toAlgHom (ValRing vK) L₀ N)
  let incl : ValRing vL →+* A :=
    { toFun := fun x => ⟨algebraMap L₀ N x.1, hmemA x⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x.1 y.1)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) }
  have hincl_max : ∀ x : ValRing vL, x ∈ MaxIdeal vL → incl x ∈ 𝔪A := fun x hx => by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    rcases hu with ⟨u, hu⟩
    have hnot : ¬ IsUnit x := (IsLocalRing.mem_maximalIdeal x).mp hx
    have hx0 : x ≠ 0 := by
      intro h0
      have h1 : (incl 0 : A) * (↑u⁻¹ : A) = 1 := by rw [← h0, ← hu]; exact u.mul_inv
      simp at h1
    have hinv_mem : (x.1)⁻¹ ∈ ValRing vL := by
      have hu_eq : ((↑u⁻¹ : A) : N) = algebraMap L₀ N (x.1)⁻¹ := by
        have hmul : algebraMap L₀ N x.1 * ((↑u⁻¹ : A) : N) = 1 :=
          congrArg Subtype.val (show incl x * (↑u⁻¹ : A) = 1 by rw [← hu]; exact u.mul_inv)
        rw [map_inv₀]
        exact eq_inv_of_mul_eq_one_right hmul
      have hint : IsIntegral (ValRing vK) (algebraMap L₀ N (x.1)⁻¹) := hu_eq ▸ (↑u⁻¹ : A).2
      have hintL : IsIntegral (ValRing vK) (x.1)⁻¹ := by
        rcases hint with ⟨g, hg_mon, hg_ev⟩
        refine ⟨g, hg_mon, (algebraMap L₀ N).injective ?_⟩
        rw [map_zero, ← hg_ev]
        have hcomp : algebraMap (ValRing vK) N =
            (algebraMap L₀ N).comp (algebraMap (ValRing vK) L₀) := by
          ext r; exact IsScalarTower.algebraMap_apply K₀ L₀ N r.1
        rw [hcomp, ← Polynomial.hom_eval₂]
      exact (hval_res.1 _).mpr hintL
    exact hnot (isUnit_iff_exists_inv.mpr ⟨⟨x.1⁻¹, hinv_mem⟩,
      Subtype.ext (mul_inv_cancel₀ (fun h => hx0 (Subtype.ext h)))⟩)
  have hcomap_max : ∀ x : ValRing vL, incl x ∈ 𝔪A → x ∈ MaxIdeal vL := fun x hx => by
    by_contra hnot
    have hu : IsUnit x := IsLocalRing.notMem_maximalIdeal.mp hnot
    exact (IsLocalRing.mem_maximalIdeal (incl x)).mp hx (hu.map incl)
  have hpow_q_add : ∀ {S : Type u} [CommRing S] [CharP S p] (a b : S),
      (a + b) ^ q = a ^ q + b ^ q := by
    intro S _ _ a b
    rw [hq_eq]
    exact add_pow_char_pow (R := S) a b p r
  have hpow_q_sub : ∀ {S : Type u} [CommRing S] [CharP S p] (a b : S),
      (a - b) ^ q = a ^ q - b ^ q := by
    intro S _ _ a b
    have h1 := hpow_q_add (a - b) b
    rw [sub_add_cancel] at h1
    exact eq_sub_of_add_eq h1.symm
  have huniq_local : ∀ {S : Type u} [CommRing S] [IsLocalRing S] [CharP S p] (a b : S),
      a ^ q = a → b ^ q = b → a - b ∈ IsLocalRing.maximalIdeal S → a = b := by
    intro S _ _ _ a b ha hb hsub
    set d := a - b
    have hd_pow : d ^ q = d := by rw [show d = a - b from rfl, hpow_q_sub, ha, hb]
    have hprod : d * (d ^ (q - 1) - 1) = 0 := by
      rw [mul_sub, mul_one, ← pow_succ', show q - 1 + 1 = q by omega, hd_pow, sub_self]
    have hd_pow_max : d ^ (q - 1) ∈ IsLocalRing.maximalIdeal S :=
      Ideal.pow_mem_of_mem _ hsub (q - 1) (by omega)
    have hunit : IsUnit (d ^ (q - 1) - 1) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have h1 : (1 : S) ∈ IsLocalRing.maximalIdeal S := by
        have hsub' := (IsLocalRing.maximalIdeal S).sub_mem hd_pow_max hmem
        rwa [sub_sub_cancel] at hsub'
      exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hd0 : d = 0 := by
      rcases hunit with ⟨u, hu⟩
      have h1 := congrArg (· * (↑u⁻¹ : S)) hprod
      rw [zero_mul, mul_assoc, ← hu, Units.mul_inv, mul_one] at h1
      exact h1
    exact sub_eq_zero.mp hd0
  have hex_lift : ∀ c : kL, ∃! z : ValRing vL, z ^ q = z ∧ eL (resMap vL z) = c := by
    intro c
    obtain ⟨a₀, ha₀⟩ := resMap_surjective vL (eL.symm c)
    have ha₀_res : eL (resMap vL a₀) = c := by rw [ha₀, eL.apply_symm_apply]
    have ha₀_root_mod : a₀ ^ q - a₀ ∈ MaxIdeal vL := by
      change a₀ ^ q - a₀ ∈ IsLocalRing.maximalIdeal (ValRing vL)
      rw [← IsLocalRing.ker_residue, RingHom.mem_ker]
      apply eL.injective
      change eL (resMap vL (a₀ ^ q - a₀)) = eL 0
      rw [map_zero, map_sub, map_pow, map_sub, map_pow, ha₀_res, FiniteField.pow_card, sub_self]
    set fN : Polynomial N := (Polynomial.X ^ q - Polynomial.X : Polynomial K₀).map (algebraMap K₀ N)
    have hfN_eq : fN = Polynomial.X ^ q - Polynomial.X := by simp [fN]
    have hfN_mon : fN.Monic := by
      rw [hfN_eq]
      exact Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast hq_gt1)
    have hfN_prod : fN = (fN.roots.map (fun y => Polynomial.X - Polynomial.C y)).prod :=
      hXq_splits.eq_prod_roots_of_monic hfN_mon
    have hroot_A : ∀ y ∈ fN.roots, y ∈ A := by
      intro y hy
      have hy_root : y ^ q - y = 0 := by
        have := (Polynomial.mem_roots hfN_mon.ne_zero).mp hy
        simpa [hfN_eq, Polynomial.IsRoot.def] using this
      refine ⟨Polynomial.X ^ q - Polynomial.X,
        Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast hq_gt1), ?_⟩
      simpa using hy_root
    have hprod_eval : (fN.roots.map (fun y => (incl a₀ : N) - y)).prod =
        ((incl a₀ ^ q - incl a₀ : A) : N) := by
      have hev := congrArg (Polynomial.eval (incl a₀ : N)) hfN_prod
      have hev_lhs : fN.eval (incl a₀ : N) = ((incl a₀ ^ q - incl a₀ : A) : N) := by
        rw [hfN_eq]; simp
      rw [hev_lhs] at hev
      simpa [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def] using hev.symm
    have hex_root : ∃ θ : A, θ ^ q = θ ∧ incl a₀ - θ ∈ 𝔪A := by
      have hmem_prod : (fN.roots.attach.map (fun y => incl a₀ - ⟨y.1, hroot_A y.1 y.2⟩)).prod ∈ 𝔪A := by
        have hval : (fN.roots.attach.map (fun y => incl a₀ - ⟨y.1, hroot_A y.1 y.2⟩)).prod =
            incl (a₀ ^ q - a₀) := by
          apply Subtype.ext
          change (Subalgebra.val A).toRingHom
            (fN.roots.attach.map (fun y => incl a₀ - ⟨y.1, hroot_A y.1 y.2⟩)).prod = _
          rw [map_multiset_prod]
          have hmap_eq :
              (fN.roots.attach.map (fun y => incl a₀ - (⟨y.1, hroot_A y.1 y.2⟩ : A))).map
                (Subalgebra.val A).toRingHom =
              fN.roots.map (fun y => (incl a₀ : N) - y) := by
            rw [Multiset.map_map]
            have hcomp : ((Subalgebra.val A).toRingHom ∘
                fun y : {x // x ∈ fN.roots} => incl a₀ - (⟨y.1, hroot_A y.1 y.2⟩ : A)) =
                (fun y : N => (incl a₀ : N) - y) ∘ Subtype.val := by
              funext y; rfl
            rw [hcomp, ← Multiset.map_map, Multiset.attach_map_val]
          rw [hmap_eq, hprod_eval]
          simp [map_sub, map_pow]
        rw [hval]
        exact hincl_max _ ha₀_root_mod
      have hprime : 𝔪A.IsPrime := (IsLocalRing.maximalIdeal.isMaximal A).isPrime
      obtain ⟨u, hu_mem, hu_in⟩ :=
        (hprime.multiset_prod_mem_iff_exists_mem _).mp hmem_prod
      rcases Multiset.mem_map.mp hu_mem with ⟨⟨y, hy⟩, _, rfl⟩
      refine ⟨⟨y, hroot_A y hy⟩, ?_, hu_in⟩
      apply Subtype.ext
      have := (Polynomial.mem_roots hfN_mon.ne_zero).mp hy
      rw [hfN_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, sub_eq_zero] at this
      exact this
    obtain ⟨θ, hθ_pow, hθ_mod⟩ := hex_root
    have hθ_fixed : ∀ σ : N ≃ₐ[L₀] N, σ (θ : N) = (θ : N) := by
      intro σ
      let σK : N ≃ₐ[K₀] N :=
        { σ with
          commutes' := fun x => by
            have := σ.commutes (algebraMap K₀ L₀ x)
            simp [IsScalarTower.algebraMap_apply K₀ L₀ N] }
      let σA : A ≃+* A := restrictGalToIntegralClosure vK σK
      have _ : 𝔪A.IsMaximal := IsLocalRing.maximalIdeal.isMaximal A
      have hσA_max : Ideal.map (σA : A →+* A) 𝔪A = 𝔪A :=
        IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv σA)
      have hσA_a₀ : σA (incl a₀) = incl a₀ := Subtype.ext (σ.commutes a₀.1)
      have hσ_diff : incl a₀ - σA θ ∈ 𝔪A := by
        have h1 : σA (incl a₀ - θ) ∈ 𝔪A := by
          rw [← hσA_max]; exact Ideal.mem_map_of_mem _ hθ_mod
        rwa [map_sub, hσA_a₀] at h1
      have hsub_in : σA θ - θ ∈ 𝔪A := by
        have := 𝔪A.sub_mem hθ_mod hσ_diff
        simpa [sub_sub_sub_cancel_left] using this
      have hσθ_pow : (σA θ) ^ q = σA θ := by rw [← map_pow, hθ_pow]
      have heq : σA θ = θ := huniq_local (σA θ) θ hσθ_pow hθ_pow hsub_in
      exact congrArg Subtype.val heq
    obtain ⟨zL, hzL⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L₀) (E := N) (θ : N)).mpr
      hθ_fixed
    have hzL_mem : zL ∈ ValRing vL := by
      rw [hval_res.1]
      rcases θ.2 with ⟨g, hg_mon, hg_ev⟩
      refine ⟨g, hg_mon, (algebraMap L₀ N).injective ?_⟩
      rw [map_zero, ← hg_ev, ← hzL]
      have hcomp : algebraMap (ValRing vK) N =
          (algebraMap L₀ N).comp (algebraMap (ValRing vK) L₀) := by
        ext r; exact IsScalarTower.algebraMap_apply K₀ L₀ N r.1
      rw [hcomp, ← Polynomial.hom_eval₂]
    let z : ValRing vL := ⟨zL, hzL_mem⟩
    have hz_incl : incl z = θ := Subtype.ext hzL
    have hz_pow : z ^ q = z := by
      apply Subtype.ext; apply (algebraMap L₀ N).injective
      change ((incl (z ^ q) : A) : N) = ((incl z : A) : N)
      rw [map_pow, hz_incl, hθ_pow]
    have hz_res : eL (resMap vL z) = c := by
      have hdiff_max : a₀ - z ∈ MaxIdeal vL := hcomap_max (a₀ - z) (by
        rw [map_sub, hz_incl]; exact hθ_mod)
      have hres_eq : resMap vL a₀ = resMap vL z := by
        rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, IsLocalRing.ker_residue]
        exact hdiff_max
      rw [← hres_eq, ha₀_res]
    refine ⟨z, ⟨hz_pow, hz_res⟩, ?_⟩
    rintro w ⟨hw_pow, hw_res⟩
    have hdiff_max : w - z ∈ MaxIdeal vL := by
      change w - z ∈ IsLocalRing.maximalIdeal (ValRing vL)
      rw [← IsLocalRing.ker_residue, RingHom.mem_ker]
      change resMap vL (w - z) = 0
      rw [map_sub, sub_eq_zero]
      exact eL.injective (hw_res.trans hz_res.symm)
    exact huniq_local w z hw_pow hz_pow hdiff_max
  choose f hf_spec hf_uniq using hex_lift
  refine ⟨{ toFun := f
            map_one' := (hf_uniq 1 1 ⟨one_pow q, by simp⟩).symm
            map_mul' := fun a b => (hf_uniq (a * b) (f a * f b)
              ⟨by rw [mul_pow, (hf_spec a).1, (hf_spec b).1],
               by rw [map_mul, map_mul, (hf_spec a).2, (hf_spec b).2]⟩).symm
            map_zero' := (hf_uniq 0 0 ⟨zero_pow (by omega), by simp⟩).symm
            map_add' := fun a b => (hf_uniq (a + b) (f a + f b)
              ⟨by rw [hpow_q_add, (hf_spec a).1, (hf_spec b).1],
               by rw [map_add, map_add, (hf_spec a).2, (hf_spec b).2]⟩).symm },
    fun c => (hf_spec c).2, fun c => (hf_spec c).1⟩

end HenselianDVRStructure

/-! ### Part 5B: Explicit DVR-to-Laurent Embeddings, Continuous Substitution, Simultaneous Basis, and Instantiations -/

section DVRToLaurentAndInstances

open MVLean.Algebra.ValuedFields

private lemma int_Ici_isPWO (a : ℤ) : (Set.Ici a).IsPWO := by
  have hwf : (Set.univ : Set ℕ).IsWF := by
    change WellFounded fun x y : (Set.univ : Set ℕ) => (x : ℕ) < (y : ℕ)
    exact InvImage.wf Subtype.val wellFounded_lt
  have himg : Set.Ici a = (fun n : ℕ => a + (n : ℤ)) '' Set.univ := by
    ext z; simp only [Set.mem_Ici, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun hz => ⟨(z - a).toNat, by omega⟩, fun ⟨n, hn⟩ => by omega⟩
  rw [himg]
  exact hwf.isPWO.image_of_monotone (fun _ _ h => by omega)

private lemma val_le_uniformizer_of_lt_one {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {x : F} (hx : v x < 1) : v x ≤ v s := by
  by_cases hx0 : x = 0
  · subst hx0; rw [v.map_zero]; exact zero_le
  · obtain ⟨n, hn⟩ := hdisc x hx0
    have hanti := val_zpow_strictAnti v hs_pos hs_lt
    have hn_ge1 : 1 ≤ n := by
      by_contra hlt
      have hle0 : n ≤ 0 := by omega
      have hge1 : (1 : Γ₀) ≤ v (s ^ n) := by
        rcases eq_or_lt_of_le hle0 with rfl | hneg
        · simp
        · exact (by simpa [zpow_zero, map_one] using hanti hneg : (1 : Γ₀) < v (s ^ n)).le
      exact not_lt_of_ge hge1 (hn ▸ hx)
    rw [hn]
    rcases eq_or_lt_of_le hn_ge1 with rfl | hgt
    · simp
    · exact (by simpa [zpow_one] using hanti hgt : v (s ^ n) < v s).le

/-- Divide an element of `MaxIdeal v` by the uniformizer `s`, returning `0` outside `MaxIdeal v`. -/
private def dvrDivS {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    (y : ValRing v) : ValRing v :=
  open Classical in
  if h : v (y : F) < 1 then
    ⟨(y : F) * s⁻¹, by
      have hle : v (y : F) ≤ v s := val_le_uniformizer_of_lt_one v hs_pos hs_lt hdisc h
      change v ((y : F) * s⁻¹) ≤ 1
      rw [map_mul, map_inv₀]
      calc v (y : F) * (v s)⁻¹
          ≤ v s * (v s)⁻¹ := mul_le_mul_of_nonneg_right hle zero_le
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hs_pos)⟩
  else 0

private lemma dvrDivS_mul_s {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {y : ValRing v} (hy : v (y : F) < 1) :
    ((dvrDivS v hs_pos hs_lt hdisc y : ValRing v) : F) * s = (y : F) := by
  have hs_ne : s ≠ 0 := by intro h; rw [h, v.map_zero] at hs_pos; exact lt_irrefl _ hs_pos
  unfold dvrDivS
  split_ifs
  change (y : F) * s⁻¹ * s = (y : F)
  exact inv_mul_cancel_right₀ hs_ne (y : F)

/-- Recursive `s`-adic remainder sequence on `ValRing v`. -/
private def dvrRem {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {k : Type w} [Field k] (eRes : ResField v ≃+* k) (sec : k →+* ValRing v)
    (x : ValRing v) : ℕ → ValRing v
  | 0 => x
  | n + 1 =>
    let r := dvrRem v hs_pos hs_lt hdisc eRes sec x n
    dvrDivS v hs_pos hs_lt hdisc (r - sec (eRes (resMap v r)))

/-- The `n`-th `s`-adic digit of `x : ValRing v`. -/
private def dvrDigit {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {k : Type w} [Field k] (eRes : ResField v ≃+* k) (sec : k →+* ValRing v)
    (x : ValRing v) (n : ℕ) : k :=
  eRes (resMap v (dvrRem v hs_pos hs_lt hdisc eRes sec x n))

private lemma dvrRem_approx {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {k : Type w} [Field k] (eRes : ResField v ≃+* k) (sec : k →+* ValRing v)
    (hsec : ∀ c : k, eRes (resMap v (sec c)) = c)
    (x : ValRing v) (N : ℕ) :
    (x : F) = (∑ j ∈ Finset.range N,
        ((sec (dvrDigit v hs_pos hs_lt hdisc eRes sec x j) : ValRing v) : F) * s ^ j) +
      (dvrRem v hs_pos hs_lt hdisc eRes sec x N : F) * s ^ N := by
  induction N with
  | zero => simp [dvrRem]
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc]
    set r := dvrRem v hs_pos hs_lt hdisc eRes sec x N
    set d := dvrDigit v hs_pos hs_lt hdisc eRes sec x N
    have hlt : v ((r - sec d : ValRing v) : F) < 1 := by
      rw [← resMap_eq_zero_iff]
      apply eRes.injective
      rw [map_zero, map_sub, map_sub, hsec d]
      exact sub_self _
    have hstep : (dvrRem v hs_pos hs_lt hdisc eRes sec x (N + 1) : F) * s =
        (r : F) - ((sec d : ValRing v) : F) := by
      simpa [dvrRem, dvrDigit, r, d] using dvrDivS_mul_s v hs_pos hs_lt hdisc hlt
    calc (x : F)
        = (∑ j ∈ Finset.range N,
            ((sec (dvrDigit v hs_pos hs_lt hdisc eRes sec x j) : ValRing v) : F) * s ^ j) +
          (r : F) * s ^ N := ih
      _ = (∑ j ∈ Finset.range N,
            ((sec (dvrDigit v hs_pos hs_lt hdisc eRes sec x j) : ValRing v) : F) * s ^ j) +
          (((sec d : ValRing v) : F) * s ^ N +
            (dvrRem v hs_pos hs_lt hdisc eRes sec x (N + 1) : F) * s ^ (N + 1)) := by
          congr 1
          rw [pow_succ', ← mul_assoc, hstep]
          ring

private lemma dvrRem_val_le {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {k : Type w} [Field k] (eRes : ResField v ≃+* k) (sec : k →+* ValRing v)
    (hsec : ∀ c : k, eRes (resMap v (sec c)) = c)
    (x : ValRing v) (N : ℕ) :
    v ((x : F) - ∑ j ∈ Finset.range N,
        ((sec (dvrDigit v hs_pos hs_lt hdisc eRes sec x j) : ValRing v) : F) * s ^ j) ≤
      v (s ^ N) := by
  have h := dvrRem_approx v hs_pos hs_lt hdisc eRes sec hsec x N
  have hsub : (x : F) - ∑ j ∈ Finset.range N,
      ((sec (dvrDigit v hs_pos hs_lt hdisc eRes sec x j) : ValRing v) : F) * s ^ j =
      (dvrRem v hs_pos hs_lt hdisc eRes sec x N : F) * s ^ N := (eq_sub_of_add_eq' h.symm).symm
  rw [hsub, map_mul]
  calc v (dvrRem v hs_pos hs_lt hdisc eRes sec x N : F) * v (s ^ N)
      ≤ 1 * v (s ^ N) := mul_le_mul_of_nonneg_right
        (dvrRem v hs_pos hs_lt hdisc eRes sec x N).2 zero_le
    _ = v (s ^ N) := one_mul _

private lemma dvrDigit_unique {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {k : Type w} [Field k] (eRes : ResField v ≃+* k) (sec : k →+* ValRing v)
    (hsec : ∀ c : k, eRes (resMap v (sec c)) = c)
    (x : ValRing v) (a : ℕ → k) (N : ℕ)
    (happrox : v ((x : F) - ∑ j ∈ Finset.range N, ((sec (a j) : ValRing v) : F) * s ^ j) ≤
      v (s ^ N)) :
    ∀ j < N, a j = dvrDigit v hs_pos hs_lt hdisc eRes sec x j := by
  have hs_ne : s ≠ 0 := by intro h; rw [h, v.map_zero] at hs_pos; exact lt_irrefl _ hs_pos
  have hanti := val_zpow_strictAnti v hs_pos hs_lt
  have hdiff_all :
      v (∑ j ∈ Finset.range N,
          ((sec (a j - dvrDigit v hs_pos hs_lt hdisc eRes sec x j) : ValRing v) : F) * s ^ j) ≤
        v (s ^ N) := by
    have hsum_eq :
        (∑ j ∈ Finset.range N,
          ((sec (a j - dvrDigit v hs_pos hs_lt hdisc eRes sec x j) : ValRing v) : F) * s ^ j) =
        ((x : F) - ∑ j ∈ Finset.range N,
          ((sec (dvrDigit v hs_pos hs_lt hdisc eRes sec x j) : ValRing v) : F) * s ^ j) -
        ((x : F) - ∑ j ∈ Finset.range N, ((sec (a j) : ValRing v) : F) * s ^ j) := by
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sub, ← sub_mul]; rfl
    rw [hsum_eq, sub_eq_add_neg]
    exact (v.map_add _ _).trans
      (by rw [v.map_neg]; exact max_le (dvrRem_val_le v hs_pos hs_lt hdisc eRes sec hsec x N) happrox)
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjN
    set d := fun i => a i - dvrDigit v hs_pos hs_lt hdisc eRes sec x i
    have hlt_zero : ∀ i < j, d i = 0 := fun i hi => sub_eq_zero.mpr (ih i hi (lt_trans hi hjN))
    have hsplit :
        (∑ i ∈ Finset.range N, ((sec (d i) : ValRing v) : F) * s ^ i) =
        ((sec (d j) : ValRing v) : F) * s ^ j +
          ∑ i ∈ Finset.Ico (j + 1) N, ((sec (d i) : ValRing v) : F) * s ^ i := by
      have h1 : Finset.range N = Finset.range (j + 1) ∪ Finset.Ico (j + 1) N := by
        ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) N) :=
        Finset.disjoint_left.mpr fun i hi1 hi2 => by
          rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
      rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
      have h0 : ∑ i ∈ Finset.range j, ((sec (d i) : ValRing v) : F) * s ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [hlt_zero i (Finset.mem_range.mp hi), map_zero]; simp
      rw [h0, zero_add]
    have htail_lt : v (∑ i ∈ Finset.Ico (j + 1) N,
        ((sec (d i) : ValRing v) : F) * s ^ i) < v (s ^ j) := by
      refine Valuation.map_sum_lt v
        (by rw [map_pow]; exact ne_of_gt (pow_pos hs_pos j)) fun i hi => ?_
      have hij : j < i := by have := (Finset.mem_Ico.mp hi).1; omega
      rw [map_mul]
      have hsi_lt : v (s ^ i) < v (s ^ j) := by
        simpa [zpow_natCast] using hanti (by exact_mod_cast hij : (j : ℤ) < (i : ℤ))
      calc v ((sec (d i) : ValRing v) : F) * v (s ^ i)
          ≤ 1 * v (s ^ i) := mul_le_mul_of_nonneg_right (sec (d i)).2 zero_le
        _ = v (s ^ i) := one_mul _
        _ < v (s ^ j) := hsi_lt
    have hN_lt : v (s ^ N) < v (s ^ j) := by
      simpa [zpow_natCast] using hanti (by exact_mod_cast hjN : (j : ℤ) < (N : ℤ))
    have hterm_lt : v (((sec (d j) : ValRing v) : F) * s ^ j) < v (s ^ j) := by
      have heq : ((sec (d j) : ValRing v) : F) * s ^ j =
          (∑ i ∈ Finset.range N, ((sec (d i) : ValRing v) : F) * s ^ i) -
          (∑ i ∈ Finset.Ico (j + 1) N, ((sec (d i) : ValRing v) : F) * s ^ i) :=
        eq_sub_of_add_eq hsplit.symm
      rw [heq, sub_eq_add_neg]
      exact (v.map_add _ _).trans_lt
        (by rw [v.map_neg]; exact max_lt (hdiff_all.trans_lt hN_lt) htail_lt)
    rw [map_mul] at hterm_lt
    have hsec_lt : v ((sec (d j) : ValRing v) : F) < 1 := by
      by_contra hge
      have h1 : 1 ≤ v ((sec (d j) : ValRing v) : F) := not_lt.mp hge
      have := mul_le_mul_of_nonneg_right h1 (zero_le : (0 : Γ₀) ≤ v (s ^ j))
      rw [one_mul] at this
      exact not_lt_of_ge this hterm_lt
    have hdj0 : d j = 0 := by
      have hres0 : resMap v (sec (d j)) = 0 := (resMap_eq_zero_iff v _).mpr hsec_lt
      have := congrArg eRes hres0
      rw [hsec, map_zero] at this
      exact this
    exact sub_eq_zero.mp hdj0

/-- Power-series embedding `dvrPowEmbed : ValRing v →+* k⸨X⸩` on a discretely valued ring with
residue section `sec : k →+* ValRing v`. -/
def dvrPowEmbed {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {k : Type w} [Field k] (eRes : ResField v ≃+* k) (sec : k →+* ValRing v)
    (hsec : ∀ c : k, eRes (resMap v (sec c)) = c) :
    ValRing v →+* LaurentSeries k where
  toFun x :=
    { coeff := fun n => if 0 ≤ n then dvrDigit v hs_pos hs_lt hdisc eRes sec x n.toNat else 0
      isPWO_support' := (int_Ici_isPWO (0 : ℤ)).mono fun n hn => by
        by_contra hlt
        rw [Set.mem_Ici] at hlt
        exact hn (by simp [not_le.mp hlt]) }
  map_zero' := by
    ext n
    change (if 0 ≤ n then dvrDigit v hs_pos hs_lt hdisc eRes sec 0 n.toNat else 0) = 0
    split_ifs with hn
    · symm
      refine dvrDigit_unique v hs_pos hs_lt hdisc eRes sec hsec 0 (fun _ => 0) (n.toNat + 1) ?_
        n.toNat (Nat.lt_succ_self _)
      simp [zero_le]
    · rfl
  map_one' := by
    ext n
    change (if 0 ≤ n then dvrDigit v hs_pos hs_lt hdisc eRes sec 1 n.toNat else 0) =
      (1 : LaurentSeries k).coeff n
    rw [HahnSeries.coeff_one]
    split_ifs with hn1 hn2
    · subst hn2
      symm
      refine dvrDigit_unique v hs_pos hs_lt hdisc eRes sec hsec 1
        (fun j => if j = 0 then 1 else 0) 1 ?_ 0 Nat.zero_lt_one
      simp [zero_le]
    · symm
      have hpos : n.toNat ≠ 0 := by omega
      have hdig := dvrDigit_unique v hs_pos hs_lt hdisc eRes sec hsec 1
        (fun j => if j = 0 then 1 else 0) (n.toNat + 1) (by
          have hsum : (∑ j ∈ Finset.range (n.toNat + 1),
              ((sec (if j = 0 then 1 else 0) : ValRing v) : F) * s ^ j) = 1 := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro j _ hj0; simp [hj0]
            · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim
          change v ((1 : F) - _) ≤ _
          rw [hsum, sub_self, v.map_zero]
          exact zero_le) n.toNat (Nat.lt_succ_self _)
      simpa [hpos] using hdig
    · exfalso; omega
    · rfl
  map_add' x y := by
    ext n
    change (if 0 ≤ n then dvrDigit v hs_pos hs_lt hdisc eRes sec (x + y) n.toNat else 0) =
      (if 0 ≤ n then dvrDigit v hs_pos hs_lt hdisc eRes sec x n.toNat else 0) +
      (if 0 ≤ n then dvrDigit v hs_pos hs_lt hdisc eRes sec y n.toNat else 0)
    split_ifs with hn
    · symm
      set N := n.toNat + 1
      refine dvrDigit_unique v hs_pos hs_lt hdisc eRes sec hsec (x + y)
        (fun j => dvrDigit v hs_pos hs_lt hdisc eRes sec x j +
          dvrDigit v hs_pos hs_lt hdisc eRes sec y j) N ?_ n.toNat (Nat.lt_succ_self _)
      have hsum :
          ((x + y : ValRing v) : F) - ∑ j ∈ Finset.range N,
            ((sec (dvrDigit v hs_pos hs_lt hdisc eRes sec x j +
              dvrDigit v hs_pos hs_lt hdisc eRes sec y j) : ValRing v) : F) * s ^ j =
          ((x : F) - ∑ j ∈ Finset.range N,
            ((sec (dvrDigit v hs_pos hs_lt hdisc eRes sec x j) : ValRing v) : F) * s ^ j) +
          ((y : F) - ∑ j ∈ Finset.range N,
            ((sec (dvrDigit v hs_pos hs_lt hdisc eRes sec y j) : ValRing v) : F) * s ^ j) := by
        have hdist : (∑ j ∈ Finset.range N,
            ((sec (dvrDigit v hs_pos hs_lt hdisc eRes sec x j +
              dvrDigit v hs_pos hs_lt hdisc eRes sec y j) : ValRing v) : F) * s ^ j) =
            (∑ j ∈ Finset.range N,
              ((sec (dvrDigit v hs_pos hs_lt hdisc eRes sec x j) : ValRing v) : F) * s ^ j) +
            (∑ j ∈ Finset.range N,
              ((sec (dvrDigit v hs_pos hs_lt hdisc eRes sec y j) : ValRing v) : F) * s ^ j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_add, ← add_mul]; rfl
        rw [hdist]; change (x : F) + (y : F) - _ = _; ring
      rw [hsum]
      exact (Valuation.map_add_le_max' v _ _).trans
        (max_le (dvrRem_val_le v hs_pos hs_lt hdisc eRes sec hsec x N)
          (dvrRem_val_le v hs_pos hs_lt hdisc eRes sec hsec y N))
    · simp
  map_mul' x y := by
    ext n
    set dx := dvrDigit v hs_pos hs_lt hdisc eRes sec x
    set dy := dvrDigit v hs_pos hs_lt hdisc eRes sec y
    have hcoeff_mul :
        (({ coeff := fun m => if 0 ≤ m then dx m.toNat else 0
            isPWO_support' := (int_Ici_isPWO (0 : ℤ)).mono fun m hm => by
              by_contra hlt; rw [Set.mem_Ici] at hlt; exact hm (by simp [not_le.mp hlt]) } : LaurentSeries k) *
         { coeff := fun m => if 0 ≤ m then dy m.toNat else 0
           isPWO_support' := (int_Ici_isPWO (0 : ℤ)).mono fun m hm => by
             by_contra hlt; rw [Set.mem_Ici] at hlt; exact hm (by simp [not_le.mp hlt]) }).coeff n =
        if 0 ≤ n then
          ∑ i ∈ Finset.range (n.toNat + 1), dx i * dy (n.toNat - i)
        else 0 := by
      rw [HahnSeries.coeff_mul]
      split_ifs with hn
      · refine Finset.sum_bij_ne_zero (fun pq _ _ => pq.1.toNat) ?_ ?_ ?_ ?_
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.mem_antidiagonal] at hab
          have ha0 : 0 ≤ a := by by_contra h; exact hne (by simp [not_le.mp h])
          have hb0 : 0 ≤ b := by by_contra h; exact hne (by simp [not_le.mp h])
          rw [Finset.mem_range]; omega
        · rintro ⟨a₁, b₁⟩ h₁ hne₁ ⟨a₂, b₂⟩ h₂ hne₂ heq
          rw [Finset.mem_antidiagonal] at h₁ h₂
          have ha₁ : 0 ≤ a₁ := by by_contra h; exact hne₁ (by simp [not_le.mp h])
          have hb₁ : 0 ≤ b₁ := by by_contra h; exact hne₁ (by simp [not_le.mp h])
          have ha₂ : 0 ≤ a₂ := by by_contra h; exact hne₂ (by simp [not_le.mp h])
          have hb₂ : 0 ≤ b₂ := by by_contra h; exact hne₂ (by simp [not_le.mp h])
          ext <;> dsimp only <;> omega
        · intro i hi hne
          rw [Finset.mem_range] at hi
          refine ⟨((i : ℤ), ((n.toNat - i : ℕ) : ℤ)), ?_, ?_, by simp⟩
          · rw [Finset.mem_antidiagonal]
            refine ⟨?_, ?_, by omega⟩
            · intro h0; apply hne; simp at h0; simp [h0]
            · intro h0; apply hne; simp at h0; simp [h0]
          · simpa using hne
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.mem_antidiagonal] at hab
          have ha0 : 0 ≤ a := by by_contra h; exact hne (by simp [not_le.mp h])
          have hb0 : 0 ≤ b := by by_contra h; exact hne (by simp [not_le.mp h])
          have hbe : b.toNat = n.toNat - a.toNat := by omega
          simp [ha0, hb0, hbe]
      · refine Finset.sum_eq_zero fun pq hpq => ?_
        rw [Finset.mem_antidiagonal] at hpq
        by_cases ha : 0 ≤ pq.1
        · have hb : ¬ (0 ≤ pq.2) := by omega
          simp [hb]
        · simp [ha]
    change (if 0 ≤ n then dvrDigit v hs_pos hs_lt hdisc eRes sec (x * y) n.toNat else 0) = _
    rw [hcoeff_mul]
    split_ifs with hn
    · symm
      set N := n.toNat + 1
      set fx : F := ∑ i ∈ Finset.range N, ((sec (dx i) : ValRing v) : F) * s ^ i
      set fy : F := ∑ j ∈ Finset.range N, ((sec (dy j) : ValRing v) : F) * s ^ j
      set rx : F := (dvrRem v hs_pos hs_lt hdisc eRes sec x N : F)
      set ry : F := (dvrRem v hs_pos hs_lt hdisc eRes sec y N : F)
      refine dvrDigit_unique v hs_pos hs_lt hdisc eRes sec hsec (x * y)
        (fun m => ∑ i ∈ Finset.range (m + 1), dx i * dy (m - i)) N ?_ n.toNat (Nat.lt_succ_self _)
      have hx_eq : (x : F) = fx + rx * s ^ N := dvrRem_approx v hs_pos hs_lt hdisc eRes sec hsec x N
      have hy_eq : (y : F) = fy + ry * s ^ N := dvrRem_approx v hs_pos hs_lt hdisc eRes sec hsec y N
      have hfx_le : v fx ≤ 1 := by
        refine Valuation.map_sum_le v fun i _ => ?_
        rw [map_mul, map_pow]
        have hs_le : v s ^ i ≤ 1 := pow_le_one₀ zero_le hs_lt.le
        calc v ((sec (dx i) : ValRing v) : F) * v s ^ i
            ≤ 1 * 1 := mul_le_mul (sec (dx i)).2 hs_le zero_le zero_le_one
          _ = 1 := one_mul _
      have hxy_sub :
          ((x * y : ValRing v) : F) - fx * fy =
            (fx * ry + rx * (y : F)) * s ^ N := by
        change (x : F) * (y : F) - fx * fy = _
        conv_lhs => rw [hx_eq]
        conv_lhs => rw [show fy = (y : F) - ry * s ^ N from eq_sub_of_add_eq hy_eq.symm]
        ring
      have h1_le : v (((x * y : ValRing v) : F) - fx * fy) ≤ v (s ^ N) := by
        rw [hxy_sub, map_mul]
        have hcoef_le : v (fx * ry + rx * (y : F)) ≤ 1 := by
          refine (v.map_add _ _).trans (max_le ?_ ?_)
          · rw [map_mul]
            exact (mul_le_mul hfx_le (dvrRem v hs_pos hs_lt hdisc eRes sec y N).2
              zero_le zero_le_one).trans_eq (one_mul _)
          · rw [map_mul]
            exact (mul_le_mul (dvrRem v hs_pos hs_lt hdisc eRes sec x N).2 y.2
              zero_le zero_le_one).trans_eq (one_mul _)
        exact (mul_le_mul_of_nonneg_right hcoef_le zero_le).trans_eq (one_mul _)
      have hprod_split :
          fx * fy - ∑ m ∈ Finset.range N,
              ((sec (∑ i ∈ Finset.range (m + 1), dx i * dy (m - i)) : ValRing v) : F) * s ^ m =
          ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => N ≤ p.1 + p.2),
            ((sec (dx p.1) : ValRing v) : F) * ((sec (dy p.2) : ValRing v) : F) * s ^ (p.1 + p.2) := by
        have hprod_all : fx * fy = ∑ p ∈ Finset.range N ×ˢ Finset.range N,
            ((sec (dx p.1) : ValRing v) : F) * ((sec (dy p.2) : ValRing v) : F) * s ^ (p.1 + p.2) := by
          dsimp only [fx, fy]
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [pow_add]; ring
        have hlow : ∑ m ∈ Finset.range N,
            ((sec (∑ i ∈ Finset.range (m + 1), dx i * dy (m - i)) : ValRing v) : F) * s ^ m =
          ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
            ((sec (dx p.1) : ValRing v) : F) * ((sec (dy p.2) : ValRing v) : F) * s ^ (p.1 + p.2) := by
          have h1 : ∀ m ∈ Finset.range N,
              ((sec (∑ i ∈ Finset.range (m + 1), dx i * dy (m - i)) : ValRing v) : F) * s ^ m =
              ∑ i ∈ Finset.range (m + 1),
                ((sec (dx i) : ValRing v) : F) * ((sec (dy (m - i)) : ValRing v) : F) *
                  s ^ (i + (m - i)) := by
            intro m _
            have hcoe_sum :
                ((sec (∑ i ∈ Finset.range (m + 1), dx i * dy (m - i)) : ValRing v) : F) =
                ∑ i ∈ Finset.range (m + 1), ((sec (dx i * dy (m - i)) : ValRing v) : F) := by
              change (ValRing v).subtype (sec (∑ i ∈ Finset.range (m + 1), dx i * dy (m - i))) = _
              rw [map_sum, map_sum]; rfl
            rw [hcoe_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i hi => ?_
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [Nat.add_sub_of_le him, map_mul]; rfl
          rw [Finset.sum_congr rfl h1, Finset.sum_sigma']
          refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
          · rintro ⟨m, i⟩ hx
            simp only [Finset.mem_sigma, Finset.mem_range] at hx
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            exact ⟨⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨m₁, i₁⟩ h₁ ⟨m₂, i₂⟩ h₂ hp
            simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
            simp only [Prod.mk.injEq] at hp
            have hi : i₁ = i₂ := hp.1
            have hm : m₁ = m₂ := by omega
            subst hi hm; rfl
          · rintro ⟨i, j⟩ hij
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
            refine ⟨⟨i + j, i⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, ?_⟩
            exact Prod.ext rfl (Nat.add_sub_cancel_left i j)
          · intro _ _; rfl
        rw [hprod_all, hlow]
        have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range N ×ˢ Finset.range N)
          (fun p : ℕ × ℕ => p.1 + p.2 < N)
          (fun p => ((sec (dx p.1) : ValRing v) : F) * ((sec (dy p.2) : ValRing v) : F) * s ^ (p.1 + p.2))).symm
        have hnot : (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ p.1 + p.2 < N) =
            (Finset.range N ×ˢ Finset.range N).filter (fun p => N ≤ p.1 + p.2) := by
          ext p; simp [not_lt]
        rw [hnot] at hpart
        exact sub_eq_of_eq_add' hpart
      have h2_le : v (fx * fy - ∑ m ∈ Finset.range N,
          ((sec (∑ i ∈ Finset.range (m + 1), dx i * dy (m - i)) : ValRing v) : F) * s ^ m) ≤
          v (s ^ N) := by
        rw [hprod_split]
        refine Valuation.map_sum_le v fun p hp => ?_
        have hpN : N ≤ p.1 + p.2 := (Finset.mem_filter.mp hp).2
        rw [map_mul, map_mul]
        have hs_le : v (s ^ (p.1 + p.2)) ≤ v (s ^ N) := by
          rw [show p.1 + p.2 = N + (p.1 + p.2 - N) by omega, pow_add, map_mul, map_pow, map_pow]
          exact (mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le hs_lt.le) zero_le).trans_eq
            (mul_one _)
        have hc_le : v ((sec (dx p.1) : ValRing v) : F) * v ((sec (dy p.2) : ValRing v) : F) ≤ 1 :=
          (mul_le_mul (sec (dx p.1)).2 (sec (dy p.2)).2 zero_le zero_le_one).trans_eq (one_mul _)
        exact (mul_le_mul hc_le hs_le zero_le zero_le_one).trans_eq (one_mul _)
      have htri :
          ((x * y : ValRing v) : F) - ∑ m ∈ Finset.range N,
              ((sec (∑ i ∈ Finset.range (m + 1), dx i * dy (m - i)) : ValRing v) : F) * s ^ m =
          (((x * y : ValRing v) : F) - fx * fy) +
          (fx * fy - ∑ m ∈ Finset.range N,
              ((sec (∑ i ∈ Finset.range (m + 1), dx i * dy (m - i)) : ValRing v) : F) * s ^ m) := by
        ring
      rw [htri]
      exact (v.map_add _ _).trans (max_le h1_le h2_le)
    · rfl

private lemma dvrPowEmbed_mem_powSubmodule {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {k : Type w} [Field k] (eRes : ResField v ≃+* k) (sec : k →+* ValRing v)
    (hsec : ∀ c : k, eRes (resMap v (sec c)) = c) (x : ValRing v) :
    dvrPowEmbed v hs_pos hs_lt hdisc eRes sec hsec x ∈ powSubmodule k := by
  rw [mem_shiftSubmodule_iff]
  intro n hn
  change (if 0 ≤ n then dvrDigit v hs_pos hs_lt hdisc eRes sec x n.toNat else 0) = 0
  rw [ite_eq_right (not_le.mpr hn)]

private lemma dvrPowEmbed_s {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {k : Type w} [Field k] (eRes : ResField v ≃+* k) (sec : k →+* ValRing v)
    (hsec : ∀ c : k, eRes (resMap v (sec c)) = c) :
    dvrPowEmbed v hs_pos hs_lt hdisc eRes sec hsec ⟨s, hs_lt.le⟩ = single 1 1 := by
  ext n
  change (if 0 ≤ n then dvrDigit v hs_pos hs_lt hdisc eRes sec ⟨s, hs_lt.le⟩ n.toNat else 0) =
    (single 1 (1 : k) : LaurentSeries k).coeff n
  rw [HahnSeries.coeff_single]
  split_ifs with hn1 hn2
  · subst hn2
    symm
    refine dvrDigit_unique v hs_pos hs_lt hdisc eRes sec hsec ⟨s, hs_lt.le⟩
      (fun j => if j = 1 then 1 else 0) 2 ?_ 1 (by omega)
    simp [Finset.sum_range_succ, zero_le]
  · symm
    have hne1 : n.toNat ≠ 1 := by omega
    have hdig := dvrDigit_unique v hs_pos hs_lt hdisc eRes sec hsec ⟨s, hs_lt.le⟩
      (fun j => if j = 1 then 1 else 0) (max (n.toNat + 1) 2) (by
        have hsum : (∑ j ∈ Finset.range (max (n.toNat + 1) 2),
            ((sec (if j = 1 then 1 else 0) : ValRing v) : F) * s ^ j) = s := by
          rw [Finset.sum_eq_single 1]
          · simp
          · intro j _ hj1; simp [hj1]
          · intro h1; exact (h1 (Finset.mem_range.mpr (by omega))).elim
        change v (s - _) ≤ _
        rw [hsum, sub_self, v.map_zero]
        exact zero_le) n.toNat (by omega)
    simpa [hne1] using hdig
  · exfalso; omega
  · rfl

private lemma dvrPowEmbed_sec {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {k : Type w} [Field k] (eRes : ResField v ≃+* k) (sec : k →+* ValRing v)
    (hsec : ∀ c : k, eRes (resMap v (sec c)) = c) (c : k) :
    dvrPowEmbed v hs_pos hs_lt hdisc eRes sec hsec (sec c) = single 0 c := by
  ext n
  change (if 0 ≤ n then dvrDigit v hs_pos hs_lt hdisc eRes sec (sec c) n.toNat else 0) =
    (single 0 c : LaurentSeries k).coeff n
  rw [HahnSeries.coeff_single]
  split_ifs with hn1 hn2
  · subst hn2
    symm
    refine dvrDigit_unique v hs_pos hs_lt hdisc eRes sec hsec (sec c)
      (fun j => if j = 0 then c else 0) 1 ?_ 0 Nat.zero_lt_one
    simp [zero_le]
  · symm
    have hne0 : n.toNat ≠ 0 := by omega
    have hdig := dvrDigit_unique v hs_pos hs_lt hdisc eRes sec hsec (sec c)
      (fun j => if j = 0 then c else 0) (n.toNat + 1) (by
        have hsum : (∑ j ∈ Finset.range (n.toNat + 1),
            ((sec (if j = 0 then c else 0) : ValRing v) : F) * s ^ j) = (sec c : F) := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj0; simp [hj0]
          · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim
        change v ((sec c : F) - _) ≤ _
        rw [hsum, sub_self, v.map_zero]
        exact zero_le) n.toNat (Nat.lt_succ_self _)
    simpa [hne0] using hdig
  · exfalso; omega
  · rfl

private lemma dvrPowEmbed_injective {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {k : Type w} [Field k] (eRes : ResField v ≃+* k) (sec : k →+* ValRing v)
    (hsec : ∀ c : k, eRes (resMap v (sec c)) = c) :
    Function.Injective (dvrPowEmbed v hs_pos hs_lt hdisc eRes sec hsec) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hx_ne : (x : F) ≠ 0 := fun h => hx0 (Subtype.ext h)
  obtain ⟨m, hm⟩ := hdisc (x : F) hx_ne
  have hanti := val_zpow_strictAnti v hs_pos hs_lt
  have hm_nonneg : 0 ≤ m := by
    by_contra hlt
    have hgt : (1 : Γ₀) < v (s ^ m) := by simpa [zpow_zero, map_one] using hanti (not_le.mp hlt)
    exact not_lt_of_ge x.2 (hm ▸ hgt)
  set N := m.toNat + 1
  have hdig0 : ∀ j : ℕ, dvrDigit v hs_pos hs_lt hdisc eRes sec x j = 0 := fun j => by
    have := congrArg (fun f : LaurentSeries k => f.coeff (j : ℤ)) hx
    simpa [dvrPowEmbed] using this
  have hle := dvrRem_val_le v hs_pos hs_lt hdisc eRes sec hsec x N
  have hsum0 : ∑ j ∈ Finset.range N,
      ((sec (dvrDigit v hs_pos hs_lt hdisc eRes sec x j) : ValRing v) : F) * s ^ j = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hdig0 j, map_zero]; simp
  rw [hsum0, sub_zero, hm] at hle
  have hlt_strict : v (s ^ (N : ℤ)) < v (s ^ m) := hanti (by omega)
  rw [zpow_natCast] at hlt_strict
  exact not_lt_of_ge hle hlt_strict

/-- Canonical `s`-adic Laurent series embedding `dvrLaurentEmbed : F →+* k⸨X⸩` of a discretely
valued field `(F, v)` with uniformizer `s` and residue section `sec : k →+* ValRing v`. -/
def dvrLaurentEmbed {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {k : Type w} [Field k] (eRes : ResField v ≃+* k) (sec : k →+* ValRing v)
    (hsec : ∀ c : k, eRes (resMap v (sec c)) = c) :
    F →+* LaurentSeries k :=
  IsFractionRing.lift (A := ValRing v)
    (dvrPowEmbed_injective v hs_pos hs_lt hdisc eRes sec hsec)

private lemma dvrLaurentEmbed_coe {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {k : Type w} [Field k] (eRes : ResField v ≃+* k) (sec : k →+* ValRing v)
    (hsec : ∀ c : k, eRes (resMap v (sec c)) = c) (x : ValRing v) :
    dvrLaurentEmbed v hs_pos hs_lt hdisc eRes sec hsec (x : F) =
      dvrPowEmbed v hs_pos hs_lt hdisc eRes sec hsec x :=
  IsLocalization.lift_eq _ x

private lemma dvrLaurentEmbed_s {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {k : Type w} [Field k] (eRes : ResField v ≃+* k) (sec : k →+* ValRing v)
    (hsec : ∀ c : k, eRes (resMap v (sec c)) = c) :
    dvrLaurentEmbed v hs_pos hs_lt hdisc eRes sec hsec s = single 1 1 :=
  (dvrLaurentEmbed_coe v hs_pos hs_lt hdisc eRes sec hsec ⟨s, hs_lt.le⟩).trans
    (dvrPowEmbed_s v hs_pos hs_lt hdisc eRes sec hsec)

private lemma dvrLaurentEmbed_sec {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {k : Type w} [Field k] (eRes : ResField v ≃+* k) (sec : k →+* ValRing v)
    (hsec : ∀ c : k, eRes (resMap v (sec c)) = c) (c : k) :
    dvrLaurentEmbed v hs_pos hs_lt hdisc eRes sec hsec ((sec c : ValRing v) : F) = single 0 c :=
  (dvrLaurentEmbed_coe v hs_pos hs_lt hdisc eRes sec hsec (sec c)).trans
    (dvrPowEmbed_sec v hs_pos hs_lt hdisc eRes sec hsec c)

private lemma dvrLaurentEmbed_orderTop {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {k : Type w} [Field k] (eRes : ResField v ≃+* k) (sec : k →+* ValRing v)
    (hsec : ∀ c : k, eRes (resMap v (sec c)) = c)
    {x : F} {n : ℤ} (_hx : x ≠ 0) (hv : v x = v (s ^ n)) :
    (dvrLaurentEmbed v hs_pos hs_lt hdisc eRes sec hsec x).orderTop = ↑n := by
  have hs_ne : s ≠ 0 := by intro h; rw [h, v.map_zero] at hs_pos; exact lt_irrefl _ hs_pos
  let u : F := x * (s ^ n)⁻¹
  have hu_val : v u = 1 := by
    rw [map_mul, map_inv₀, hv, mul_inv_cancel₀ (ne_of_gt (by
      rw [map_zpow₀]; exact lt_of_le_of_ne zero_le (Ne.symm (zpow_ne_zero n (ne_of_gt hs_pos)))))]
  let uR : ValRing v := ⟨u, hu_val.le⟩
  have hu_c0 : (dvrPowEmbed v hs_pos hs_lt hdisc eRes sec hsec uR).coeff 0 ≠ 0 := by
    change dvrDigit v hs_pos hs_lt hdisc eRes sec uR 0 ≠ 0
    change eRes (resMap v uR) ≠ 0
    intro h0
    have hres0 : resMap v uR = 0 := eRes.injective (h0.trans (map_zero _).symm)
    exact ne_of_lt ((resMap_eq_zero_iff v uR).mp hres0) hu_val
  have hu_ord : (dvrPowEmbed v hs_pos hs_lt hdisc eRes sec hsec uR).orderTop = 0 := by
    apply le_antisymm
    · exact HahnSeries.orderTop_le_of_coeff_ne_zero hu_c0
    · exact mem_shiftSubmodule_def.mp
        (dvrPowEmbed_mem_powSubmodule v hs_pos hs_lt hdisc eRes sec hsec uR)
  have hx_eq : x = s ^ n * (uR : F) := by
    change x = s ^ n * (x * (s ^ n)⁻¹)
    rw [mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero n hs_ne), mul_one]
  rw [hx_eq, map_mul, map_zpow₀, dvrLaurentEmbed_s,
    show (single 1 (1 : k) : LaurentSeries k) ^ n = single n 1 from by
      cases n with
      | ofNat m => simp [HahnSeries.single_pow]
      | negSucc m =>
        rw [zpow_negSucc, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
        apply inv_eq_of_mul_eq_one_left
        rw [HahnSeries.single_mul_single, one_mul,
          show Int.negSucc m + ((m + 1 : ℕ) : ℤ) = 0 by omega]
        rfl,
    dvrLaurentEmbed_coe, HahnSeries.orderTop_mul,
    HahnSeries.orderTop_single (one_ne_zero : (1 : k) ≠ 0), hu_ord, add_zero]

private lemma dvrLaurentEmbed_mem_shiftSubmodule {F : Type u} [Field F]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {s : F} (hs_pos : 0 < v s) (hs_lt : v s < 1)
    (hdisc : ∀ x : F, x ≠ 0 → ∃ n : ℤ, v x = v (s ^ n))
    {k : Type w} [Field k] (eRes : ResField v ≃+* k) (sec : k →+* ValRing v)
    (hsec : ∀ c : k, eRes (resMap v (sec c)) = c)
    (x : F) (m : ℤ) :
    v x ≤ v (s ^ m) ↔
      dvrLaurentEmbed v hs_pos hs_lt hdisc eRes sec hsec x ∈ shiftSubmodule k m := by
  by_cases hx : x = 0
  · subst hx; simp [zero_le]
  · obtain ⟨n, hn⟩ := hdisc x hx
    have hord := dvrLaurentEmbed_orderTop v hs_pos hs_lt hdisc eRes sec hsec hx hn
    rw [mem_shiftSubmodule_def, hord, WithTop.coe_le_coe, hn]
    have hanti := val_zpow_strictAnti v hs_pos hs_lt
    exact hanti.le_iff_ge

/-! #### Continuous Substitution `k⸨X⸩ →+* kL⸨X⸩` -/

private lemma zpow_orderTop_of_orderTop {kL : Type u} [Field kL]
    {t : LaurentSeries kL} {e : ℕ} (_he : 1 ≤ e) (ht : t.orderTop = ↑(e : ℤ)) (m : ℤ) :
    (t ^ m).orderTop = ↑(m * (e : ℤ)) := by
  have ht_ne : t ≠ 0 := by intro h; rw [h, HahnSeries.orderTop_zero] at ht; exact absurd ht (by simp)
  have hnat : ∀ n : ℕ, (t ^ n).orderTop = ↑((n : ℤ) * (e : ℤ)) := fun n => by
    induction n with
    | zero => simp [HahnSeries.orderTop_one]
    | succ n ih =>
      rw [pow_succ, HahnSeries.orderTop_mul, ih, ht, ← WithTop.coe_add]
      congr 1; push_cast; ring
  cases m with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc]
    have h1 : ((t ^ (n + 1))⁻¹).orderTop + (t ^ (n + 1)).orderTop = 0 := by
      rw [← HahnSeries.orderTop_mul, inv_mul_cancel₀ (pow_ne_zero _ ht_ne), HahnSeries.orderTop_one]
    rw [hnat (n + 1)] at h1
    cases ho : ((t ^ (n + 1))⁻¹).orderTop with
    | top => rw [ho] at h1; exact absurd h1 (by simp)
    | coe a =>
      rw [ho, ← WithTop.coe_add] at h1
      have ha : a + ((n + 1 : ℕ) : ℤ) * (e : ℤ) = 0 := WithTop.coe_eq_coe.mp h1
      rw [WithTop.coe_eq_coe]
      have : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
      rw [this]; linarith

/-- Continuous substitution `f(X) ↦ f(t)` sending `k⸨X⸩ →+* kL⸨X⸩` for `t ∈ kL⸨X⸩` of order
`e ≥ 1`. -/
def laurentSubst {k : Type w} {kL : Type u} [Field k] [Field kL] [Algebra k kL]
    (t : LaurentSeries kL) {e : ℕ} (he : 1 ≤ e) (ht : t.orderTop = ↑(e : ℤ)) :
    LaurentSeries k →+* LaurentSeries kL := by
  have he_pos : (0 : ℤ) < (e : ℤ) := by omega
  have hord_zpow := fun m => zpow_orderTop_of_orderTop he ht m
  have hcoeff_zero_of_lt : ∀ (m n : ℤ), n < m * (e : ℤ) → (t ^ m).coeff n = 0 := fun m n hlt =>
    HahnSeries.coeff_eq_zero_of_lt_orderTop (by rw [hord_zpow m]; exact WithTop.coe_lt_coe.mpr hlt)
  let evalCoeff (f : LaurentSeries k) (n : ℤ) : kL :=
    ∑ m ∈ Finset.Icc (min f.order 0) (max (n / (e : ℤ) + 1) 0),
      algebraMap k kL (f.coeff m) * (t ^ m).coeff n
  have heval_window : ∀ (f : LaurentSeries k) (n A B : ℤ),
      A ≤ min f.order 0 → max (n / (e : ℤ) + 1) 0 ≤ B →
      ∑ m ∈ Finset.Icc A B, algebraMap k kL (f.coeff m) * (t ^ m).coeff n = evalCoeff f n := by
    intro f n A B hA hB
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc hA hB) fun m _ hnot => ?_
    rw [Finset.mem_Icc] at hnot
    by_cases hml : m < min f.order 0
    · have hm_ord : m < f.order := lt_of_lt_of_le hml (min_le_left _ _)
      rw [HahnSeries.coeff_eq_zero_of_lt_order hm_ord, map_zero, zero_mul]
    · have hmr : max (n / (e : ℤ) + 1) 0 < m := by omega
      have hgt : n / (e : ℤ) + 1 < m := lt_of_le_of_lt (le_max_left _ _) hmr
      have hlt : n < m * (e : ℤ) := by
        have hdiv := Int.mul_ediv_add_emod n (e : ℤ)
        have hmod := Int.emod_lt_of_pos n he_pos
        nlinarith
      rw [hcoeff_zero_of_lt m n hlt, mul_zero]
  let toFun (f : LaurentSeries k) : LaurentSeries kL :=
    { coeff := evalCoeff f
      isPWO_support' := (int_Ici_isPWO (min f.order 0 * (e : ℤ))).mono fun n hn => by
        by_contra hlt
        apply hn
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm1 : min f.order 0 ≤ m := (Finset.mem_Icc.mp hm).1
        have hlt_me : n < m * (e : ℤ) := by
          have : n < min f.order 0 * (e : ℤ) := not_le.mp hlt
          nlinarith
        rw [hcoeff_zero_of_lt m n hlt_me, mul_zero] }
  have hsingle : ∀ (m : ℤ) (c : k),
      toFun (single m c) = single 0 (algebraMap k kL c) * t ^ m := by
    intro m c
    ext n
    change evalCoeff (single m c) n = _
    rw [← heval_window (single m c) n (min (min (single m c).order 0) m)
      (max (max (n / (e : ℤ) + 1) 0) m) (min_le_left _ _) (le_max_left _ _)]
    rw [Finset.sum_eq_single m]
    · rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_mul, sub_zero]
    · intro r _ hrm
      rw [HahnSeries.coeff_single_of_ne hrm, map_zero, zero_mul]
    · intro hnm
      exact (hnm (Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)).elim
  have hmap_add : ∀ f g : LaurentSeries k, toFun (f + g) = toFun f + toFun g := by
    intro f g
    ext n
    change evalCoeff (f + g) n = evalCoeff f n + evalCoeff g n
    set A := min (min (f + g).order 0) (min (min f.order 0) (min g.order 0))
    set B := max (n / (e : ℤ) + 1) 0
    rw [← heval_window (f + g) n A B (min_le_left _ _) le_rfl,
        ← heval_window f n A B (le_trans (min_le_right _ _) (min_le_left _ _)) le_rfl,
        ← heval_window g n A B (le_trans (min_le_right _ _) (min_le_right _ _)) le_rfl,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [HahnSeries.coeff_add, map_add, add_mul]
  have hmap_zero : toFun 0 = 0 := by
    ext n
    change evalCoeff 0 n = 0
    refine Finset.sum_eq_zero fun m _ => by simp
  have hmap_sum : ∀ (s : Finset ℤ) (F : ℤ → LaurentSeries k),
      toFun (∑ x ∈ s, F x) = ∑ x ∈ s, toFun (F x) := fun s F => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [hmap_zero]
    | insert x s hx ih => rw [Finset.sum_insert hx, hmap_add, ih, Finset.sum_insert hx]
  have hshift : ∀ (M : ℤ) (f : LaurentSeries k),
      f ∈ shiftSubmodule k M → toFun f ∈ shiftSubmodule kL (M * (e : ℤ)) := by
    intro M f hf
    rw [mem_shiftSubmodule_iff]
    intro n hn
    change evalCoeff f n = 0
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hmM : m < M
    · rw [mem_shiftSubmodule_iff.mp hf m hmM, map_zero, zero_mul]
    · have hlt : n < m * (e : ℤ) := by nlinarith
      rw [hcoeff_zero_of_lt m n hlt, mul_zero]
  have hmap_one : toFun 1 = 1 := by
    rw [show (1 : LaurentSeries k) = single 0 1 from rfl, hsingle, zpow_zero, mul_one, map_one]
    rfl
  have hmap_mul : ∀ f g : LaurentSeries k, toFun (f * g) = toFun f * toFun g := by
    intro f g
    ext n
    set af := min f.order 0
    set ag := min g.order 0
    set B : ℤ := max (max (n / (e : ℤ) + 2 - af - ag) (max (af + 1) (ag + 1))) 1
    let f_fin : LaurentSeries k := ∑ m ∈ Finset.Ico af B, single m (f.coeff m)
    let g_fin : LaurentSeries k := ∑ m ∈ Finset.Ico ag B, single m (g.coeff m)
    let f_tail : LaurentSeries k := f - f_fin
    let g_tail : LaurentSeries k := g - g_fin
    have hsplit_tail : ∀ (u : LaurentSeries k) (au : ℤ), au ≤ min u.order 0 →
        u - ∑ m ∈ Finset.Ico au B, single m (u.coeff m) ∈ shiftSubmodule k B := by
      intro u au hau
      rw [mem_shiftSubmodule_iff]
      intro j hj
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
      by_cases hja : j < au
      · have hj_ord : j < u.order := lt_of_lt_of_le hja (le_trans hau (min_le_left _ _))
        rw [HahnSeries.coeff_eq_zero_of_lt_order hj_ord, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun r hr =>
          HahnSeries.coeff_single_of_ne (by have := (Finset.mem_Ico.mp hr).1; omega)
      · rw [Finset.sum_eq_single j]
        · rw [HahnSeries.coeff_single_same, sub_self]
        · intro r _ hrj; exact HahnSeries.coeff_single_of_ne (Ne.symm hrj)
        · intro hnj; exact (hnj (Finset.mem_Ico.mpr ⟨le_of_not_gt hja, hj⟩)).elim
    have hf_tail : f_tail ∈ shiftSubmodule k B := hsplit_tail f af le_rfl
    have hg_tail : g_tail ∈ shiftSubmodule k B := hsplit_tail g ag le_rfl
    have hf_mem : f ∈ shiftSubmodule k af := by
      rw [mem_shiftSubmodule_iff]; intro j hj
      exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hj (min_le_left _ _))
    have hg_mem : g ∈ shiftSubmodule k ag := by
      rw [mem_shiftSubmodule_iff]; intro j hj
      exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hj (min_le_left _ _))
    have hg_fin_mem : g_fin ∈ shiftSubmodule k ag := by
      rw [mem_shiftSubmodule_iff]; intro j hj
      rw [HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero fun r hr =>
        HahnSeries.coeff_single_of_ne (by have := (Finset.mem_Ico.mp hr).1; omega)
    have hfin_mul : toFun (f_fin * g_fin) = toFun f_fin * toFun g_fin := by
      have hlhs : toFun (f_fin * g_fin) =
          ∑ i ∈ Finset.Ico af B, ∑ j ∈ Finset.Ico ag B,
            toFun (single i (f.coeff i) * single j (g.coeff j)) := by
        dsimp only [f_fin, g_fin]
        rw [Finset.sum_mul, hmap_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, hmap_sum]
      have hrhs : toFun f_fin * toFun g_fin =
          ∑ i ∈ Finset.Ico af B, ∑ j ∈ Finset.Ico ag B,
            toFun (single i (f.coeff i)) * toFun (single j (g.coeff j)) := by
        dsimp only [f_fin, g_fin]
        rw [hmap_sum, hmap_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      rw [hlhs, hrhs]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [HahnSeries.single_mul_single, hsingle, hsingle, hsingle, map_mul,
        zpow_add₀ (by intro h; rw [h, HahnSeries.orderTop_zero] at ht; exact absurd ht (by simp))]
      have hmul0 :
          (single 0 (algebraMap k kL (f.coeff i) * algebraMap k kL (g.coeff j)) : LaurentSeries kL) =
          single 0 (algebraMap k kL (f.coeff i)) * single 0 (algebraMap k kL (g.coeff j)) := by
        rw [HahnSeries.single_mul_single, add_zero]
      rw [hmul0]
      ring
    have hB_gt : n < (B + min af ag) * (e : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod n (e : ℤ)
      have hmod := Int.emod_lt_of_pos n he_pos
      have h1 : n / (e : ℤ) + 2 - af - ag ≤ B :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have haf0 : af ≤ 0 := min_le_right _ _
      have hag0 : ag ≤ 0 := min_le_right _ _
      have hmin_ge : af + ag ≤ min af ag := by omega
      nlinarith
    have hfg_eq : f * g = f_fin * g_fin + (f_tail * g_fin + f * g_tail) := by
      simp only [f_tail, g_tail]; ring
    have htfg_eq : toFun f * toFun g =
        toFun f_fin * toFun g_fin + (toFun f_tail * toFun g_fin + toFun f * toFun g_tail) := by
      have hf1 : toFun f = toFun f_fin + toFun f_tail := by
        rw [← hmap_add, add_sub_cancel]
      have hg1 : toFun g = toFun g_fin + toFun g_tail := by
        rw [← hmap_add, add_sub_cancel]
      calc toFun f * toFun g
          = toFun f * (toFun g_fin + toFun g_tail) := by rw [hg1]
        _ = toFun f * toFun g_fin + toFun f * toFun g_tail := mul_add _ _ _
        _ = (toFun f_fin + toFun f_tail) * toFun g_fin + toFun f * toFun g_tail := by
            conv_lhs => arg 1; rw [hf1]
        _ = toFun f_fin * toFun g_fin + (toFun f_tail * toFun g_fin + toFun f * toFun g_tail) := by
            ring
    have hzero1 : (toFun (f_tail * g_fin + f * g_tail)).coeff n = 0 := by
      have hm1 : f_tail * g_fin ∈ shiftSubmodule k (B + min af ag) :=
        shiftSubmodule_anti (by omega) (mul_mem_shiftSubmodule hf_tail hg_fin_mem)
      have hm2 : f * g_tail ∈ shiftSubmodule k (B + min af ag) :=
        shiftSubmodule_anti (by omega) (mul_mem_shiftSubmodule hf_mem hg_tail)
      exact mem_shiftSubmodule_iff.mp
        (hshift _ _ ((shiftSubmodule k _).add_mem hm1 hm2)) n hB_gt
    have hzero2 : (toFun f_tail * toFun g_fin + toFun f * toFun g_tail).coeff n = 0 := by
      have hm1 : toFun f_tail * toFun g_fin ∈ shiftSubmodule kL ((B + min af ag) * (e : ℤ)) :=
        shiftSubmodule_anti (by nlinarith [min_le_right af ag])
          (mul_mem_shiftSubmodule (hshift _ _ hf_tail) (hshift _ _ hg_fin_mem))
      have hm2 : toFun f * toFun g_tail ∈ shiftSubmodule kL ((B + min af ag) * (e : ℤ)) :=
        shiftSubmodule_anti (by nlinarith [min_le_left af ag])
          (mul_mem_shiftSubmodule (hshift _ _ hf_mem) (hshift _ _ hg_tail))
      exact mem_shiftSubmodule_iff.mp ((shiftSubmodule kL _).add_mem hm1 hm2) n hB_gt
    rw [hfg_eq, hmap_add, HahnSeries.coeff_add, hfin_mul, hzero1, add_zero,
      htfg_eq, HahnSeries.coeff_add, hzero2, add_zero]
  exact
    { toFun := toFun
      map_one' := hmap_one
      map_mul' := hmap_mul
      map_zero' := hmap_zero
      map_add' := hmap_add }

private lemma laurentSubst_single {k : Type w} {kL : Type u} [Field k] [Field kL] [Algebra k kL]
    (t : LaurentSeries kL) {e : ℕ} (he : 1 ≤ e) (ht : t.orderTop = ↑(e : ℤ))
    (m : ℤ) (c : k) :
    laurentSubst t he ht (single m c) = single 0 (algebraMap k kL c) * t ^ m := by
  have he_pos : (0 : ℤ) < (e : ℤ) := by omega
  have hord_zpow := fun r => zpow_orderTop_of_orderTop he ht r
  ext n
  change (∑ r ∈ Finset.Icc (min (single m c).order 0) (max (n / (e : ℤ) + 1) 0),
      algebraMap k kL ((single m c).coeff r) * (t ^ r).coeff n) =
    (single 0 (algebraMap k kL c) * t ^ m).coeff n
  rw [HahnSeries.coeff_single_mul, sub_zero]
  by_cases hm_mem : m ∈ Finset.Icc (min (single m c).order 0) (max (n / (e : ℤ) + 1) 0)
  · rw [Finset.sum_eq_single m]
    · rw [HahnSeries.coeff_single_same]
    · intro r _ hrm; rw [HahnSeries.coeff_single_of_ne hrm, map_zero, zero_mul]
    · intro hnm; exact (hnm hm_mem).elim
  · rw [Finset.sum_eq_zero]
    · symm
      rw [Finset.mem_Icc] at hm_mem
      by_cases hc : c = 0
      · simp [hc]
      · have hord_s : (single m c).order = m := by
          have htop : (single m c).orderTop = ↑m := HahnSeries.orderTop_single hc
          have hne : single m c ≠ 0 := by
            intro h0; rw [h0, HahnSeries.orderTop_zero] at htop; exact absurd htop (by simp)
          exact WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero hne).trans htop)
        have h1 : min (single m c).order 0 ≤ m := by rw [hord_s]; exact min_le_left _ _
        have hmr : max (n / (e : ℤ) + 1) 0 < m := by omega
        have hgt : n / (e : ℤ) + 1 < m := lt_of_le_of_lt (le_max_left _ _) hmr
        have hlt : n < m * (e : ℤ) := by
          have hdiv := Int.mul_ediv_add_emod n (e : ℤ)
          have hmod := Int.emod_lt_of_pos n he_pos
          nlinarith
        have hcz : (t ^ m).coeff n = 0 :=
          HahnSeries.coeff_eq_zero_of_lt_orderTop
            (by rw [hord_zpow m]; exact WithTop.coe_lt_coe.mpr hlt)
        rw [hcz, mul_zero]
    · intro r hr
      have hrm : r ≠ m := fun h => hm_mem (h ▸ hr)
      rw [HahnSeries.coeff_single_of_ne hrm, map_zero, zero_mul]

private lemma laurentSubst_mem_shiftSubmodule {k : Type w} {kL : Type u} [Field k] [Field kL]
    [Algebra k kL]
    (t : LaurentSeries kL) {e : ℕ} (he : 1 ≤ e) (ht : t.orderTop = ↑(e : ℤ))
    (M : ℤ) {f : LaurentSeries k} (hf : f ∈ shiftSubmodule k M) :
    laurentSubst t he ht f ∈ shiftSubmodule kL (M * (e : ℤ)) := by
  have he_pos : (0 : ℤ) < (e : ℤ) := by omega
  rw [mem_shiftSubmodule_iff]
  intro n hn
  change (∑ m ∈ Finset.Icc (min f.order 0) (max (n / (e : ℤ) + 1) 0),
      algebraMap k kL (f.coeff m) * (t ^ m).coeff n) = 0
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hmM : m < M
  · rw [mem_shiftSubmodule_iff.mp hf m hmM, map_zero, zero_mul]
  · have hlt : n < m * (e : ℤ) := by nlinarith
    have hcz : (t ^ m).coeff n = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop
        (by rw [zpow_orderTop_of_orderTop he ht m]; exact WithTop.coe_lt_coe.mpr hlt)
    rw [hcz, mul_zero]

/-! #### Simultaneous `k⸨X⸩`-Basis of `kL⸨X⸩` for `t` of Order `e ≥ 1` -/

/-- Given a finite field extension `kL / k`, a `k`-basis `u : ι_k → kL`, and `t ∈ kL⸨X⸩` of
order `e ≥ 1`, the family `{(single 0 (u α)) * (single j 1) | α ∈ ι_k, j : Fin e}` is a
`k⸨X⸩`-basis of `kL⸨X⸩` (under `laurentSubst t`) whose basis power-series lattice coincides
EXACTLY with `powSubmodule kL`. -/
private theorem exists_laurent_subst_basis {k : Type w} {kL : Type u} [Field k] [Field kL]
    [Algebra k kL]
    {ι_k : Type*} [Fintype ι_k] [DecidableEq ι_k] (u : Module.Basis ι_k k kL)
    (t : LaurentSeries kL) {e : ℕ} (he : 1 ≤ e) (ht : t.orderTop = ↑(e : ℤ)) :
    letI : Algebra (LaurentSeries k) (LaurentSeries kL) := (laurentSubst t he ht).toAlgebra
    ∃ b : Module.Basis (ι_k × Fin e) (LaurentSeries k) (LaurentSeries kL),
      (∀ p : ι_k × Fin e, b p = single (p.2.1 : ℤ) (u p.1)) ∧
      (∀ (x : LaurentSeries kL),
        x ∈ powSubmodule kL ↔ ∀ p : ι_k × Fin e, b.repr x p ∈ powSubmodule k) := by
  classical
  let _ : Algebra (LaurentSeries k) (LaurentSeries kL) := (laurentSubst t he ht).toAlgebra
  let v : ι_k × Fin e → LaurentSeries kL := fun p => single (p.2.1 : ℤ) (u p.1)
  have ht_ne : t ≠ 0 := by intro h; rw [h, HahnSeries.orderTop_zero] at ht; exact absurd ht (by simp)
  have ht_ord : t.order = (e : ℤ) :=
    WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero ht_ne).trans ht)
  have ht_lead_ne : t.coeff (e : ℤ) ≠ 0 := by
    rw [← ht_ord, ← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr ht_ne
  have he_pos : (0 : ℤ) < (e : ℤ) := by omega
  have hord_term : ∀ (f : LaurentSeries k) (p : ι_k × Fin e), f ≠ 0 →
      (laurentSubst t he ht f * v p).orderTop = ↑(f.order * (e : ℤ) + (p.2.1 : ℤ)) ∧
      (laurentSubst t he ht f * v p).coeff (f.order * (e : ℤ) + (p.2.1 : ℤ)) =
        algebraMap k kL (f.coeff f.order) * (t.coeff (e : ℤ)) ^ f.order * u p.1 := by
    intro f p hf
    -- Compute leading coefficient of `t ^ m` for any `m : ℤ`:
    have ht_zpow_lead : ∀ m : ℤ, (t ^ m).coeff (m * (e : ℤ)) = (t.coeff (e : ℤ)) ^ m := by
      have hnat : ∀ n : ℕ, (t ^ n).coeff ((n : ℤ) * (e : ℤ)) = (t.coeff (e : ℤ)) ^ n := fun n => by
        induction n with
        | zero => simp [HahnSeries.coeff_one]
        | succ n ih =>
          rw [pow_succ, HahnSeries.coeff_mul, Nat.cast_succ, add_mul, one_mul, pow_succ]
          rw [Finset.sum_eq_single ((n : ℤ) * (e : ℤ), (e : ℤ))]
          · rw [ih]
          · rintro ⟨a, b⟩ hab hne
            rw [Finset.mem_antidiagonal] at hab
            by_cases ha : a < (n : ℤ) * (e : ℤ)
            · have ha0 : (t ^ n).coeff a = 0 :=
                HahnSeries.coeff_eq_zero_of_lt_orderTop
                  (by rw [← zpow_natCast, zpow_orderTop_of_orderTop he ht (n : ℤ)]
                      exact WithTop.coe_lt_coe.mpr ha)
              rw [ha0, zero_mul]
            · have hb : b < (e : ℤ) := by
                by_contra hge
                apply hne; ext <;> dsimp only <;> omega
              have hb0 : t.coeff b = 0 :=
                HahnSeries.coeff_eq_zero_of_lt_orderTop (by rw [ht]; exact WithTop.coe_lt_coe.mpr hb)
              rw [hb0, mul_zero]
          · intro hnm
            exfalso; apply hnm; rw [Finset.mem_antidiagonal]
            refine ⟨?_, ?_, rfl⟩
            · rw [HahnSeries.mem_support, ih]; exact pow_ne_zero n ht_lead_ne
            · rw [HahnSeries.mem_support]; exact ht_lead_ne
      intro m
      cases m with
      | ofNat n => simpa using hnat n
      | negSucc n =>
        have hmul : ((t ^ Int.negSucc n) * (t ^ (n + 1 : ℕ))).coeff 0 = 1 := by
          rw [zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero _ ht_ne), HahnSeries.coeff_one]
          simp
        rw [HahnSeries.coeff_mul] at hmul
        rw [Finset.sum_eq_single (Int.negSucc n * (e : ℤ), ((n + 1 : ℕ) : ℤ) * (e : ℤ))] at hmul
        · dsimp only at hmul
          rw [hnat (n + 1)] at hmul
          exact (eq_inv_of_mul_eq_one_left hmul).trans (zpow_negSucc _ _).symm
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.mem_antidiagonal] at hab
          have hsum0 : Int.negSucc n * (e : ℤ) + ((n + 1 : ℕ) : ℤ) * (e : ℤ) = 0 := by
            have : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl; rw [this]; ring
          by_cases ha : a < Int.negSucc n * (e : ℤ)
          · have ha0 : (t ^ Int.negSucc n).coeff a = 0 :=
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                (by rw [zpow_orderTop_of_orderTop he ht]; exact WithTop.coe_lt_coe.mpr ha)
            rw [ha0, zero_mul]
          · have hb : b < ((n + 1 : ℕ) : ℤ) * (e : ℤ) := by
              by_contra hge
              apply hne; ext <;> dsimp only <;> omega
            have hb0 : (t ^ (n + 1 : ℕ)).coeff b = 0 :=
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                (by rw [← zpow_natCast, zpow_orderTop_of_orderTop he ht ((n + 1 : ℕ) : ℤ)]
                    exact WithTop.coe_lt_coe.mpr hb)
            rw [hb0, mul_zero]
        · intro hnm
          have h0 : (0 : kL) = 1 := by
            rw [← hmul]
            symm
            refine Finset.sum_eq_zero fun ab hab => ?_
            have hne : ab ≠ (Int.negSucc n * (e : ℤ), ((n + 1 : ℕ) : ℤ) * (e : ℤ)) :=
              fun h => hnm (h ▸ hab)
            rw [Finset.mem_antidiagonal] at hab
            have hsum0 : Int.negSucc n * (e : ℤ) + ((n + 1 : ℕ) : ℤ) * (e : ℤ) = 0 := by
              have : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl; rw [this]; ring
            by_cases ha : ab.1 < Int.negSucc n * (e : ℤ)
            · have ha0 : (t ^ Int.negSucc n).coeff ab.1 = 0 :=
                HahnSeries.coeff_eq_zero_of_lt_orderTop
                  (by rw [zpow_orderTop_of_orderTop he ht]; exact WithTop.coe_lt_coe.mpr ha)
              rw [ha0, zero_mul]
            · have hb : ab.2 < ((n + 1 : ℕ) : ℤ) * (e : ℤ) := by
                by_contra hge; apply hne; ext <;> dsimp only <;> omega
              have hb0 : (t ^ (n + 1 : ℕ)).coeff ab.2 = 0 :=
                HahnSeries.coeff_eq_zero_of_lt_orderTop
                  (by rw [← zpow_natCast, zpow_orderTop_of_orderTop he ht ((n + 1 : ℕ) : ℤ)]
                      exact WithTop.coe_lt_coe.mpr hb)
              rw [hb0, mul_zero]
          exact absurd h0 zero_ne_one
    have hf_sub_mem : laurentSubst t he ht f ∈ shiftSubmodule kL (f.order * (e : ℤ)) :=
      laurentSubst_mem_shiftSubmodule t he ht f.order (by
        rw [mem_shiftSubmodule_iff]; intro n hn; exact HahnSeries.coeff_eq_zero_of_lt_order hn)
    have hf_lead : (laurentSubst t he ht f).coeff (f.order * (e : ℤ)) =
        algebraMap k kL (f.coeff f.order) * (t.coeff (e : ℤ)) ^ f.order := by
      change (∑ m ∈ Finset.Icc (min f.order 0) (max (f.order * (e : ℤ) / (e : ℤ) + 1) 0),
          algebraMap k kL (f.coeff m) * (t ^ m).coeff (f.order * (e : ℤ))) = _
      have hdiv_eq : f.order * (e : ℤ) / (e : ℤ) = f.order := Int.mul_ediv_cancel _ (ne_of_gt he_pos)
      rw [hdiv_eq]
      rw [Finset.sum_eq_single f.order]
      · rw [ht_zpow_lead]
      · intro m _ hm
        by_cases hlt : m < f.order
        · rw [HahnSeries.coeff_eq_zero_of_lt_order hlt, map_zero, zero_mul]
        · have hgt : f.order < m := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hm)
          have hlt' : f.order * (e : ℤ) < m * (e : ℤ) := mul_lt_mul_of_pos_right hgt he_pos
          have ht_zero : (t ^ m).coeff (f.order * (e : ℤ)) = 0 :=
            HahnSeries.coeff_eq_zero_of_lt_orderTop
              (by rw [zpow_orderTop_of_orderTop he ht m]; exact WithTop.coe_lt_coe.mpr hlt')
          rw [ht_zero, mul_zero]
      · intro hnm
        exact (hnm (Finset.mem_Icc.mpr ⟨min_le_left _ _, le_trans (by omega) (le_max_left _ _)⟩)).elim
    have hcoeff_eq : (laurentSubst t he ht f * v p).coeff (f.order * (e : ℤ) + (p.2.1 : ℤ)) =
        algebraMap k kL (f.coeff f.order) * (t.coeff (e : ℤ)) ^ f.order * u p.1 := by
      change (laurentSubst t he ht f * single (p.2.1 : ℤ) (u p.1)).coeff _ = _
      rw [HahnSeries.coeff_mul_single, add_sub_cancel_right, hf_lead]
    have hcoeff_ne : (laurentSubst t he ht f * v p).coeff (f.order * (e : ℤ) + (p.2.1 : ℤ)) ≠ 0 := by
      rw [hcoeff_eq]
      refine mul_ne_zero (mul_ne_zero ?_ (zpow_ne_zero _ ht_lead_ne)) (u.ne_zero p.1)
      have hf_lead_ne : f.coeff f.order ≠ 0 := by
        rw [← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr hf
      exact (map_ne_zero (algebraMap k kL)).mpr hf_lead_ne
    have hmem_ge : laurentSubst t he ht f * v p ∈ shiftSubmodule kL (f.order * (e : ℤ) + (p.2.1 : ℤ)) :=
      mul_mem_shiftSubmodule hf_sub_mem (by
        rw [mem_shiftSubmodule_iff]; intro n hn; exact HahnSeries.coeff_single_of_ne (by omega))
    refine ⟨le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hcoeff_ne)
      (mem_shiftSubmodule_def.mp hmem_ge), hcoeff_eq⟩
  -- 1. Linear independence over `k⸨X⸩`
  have hli : LinearIndependent (LaurentSeries k) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hnot
    push Not at hnot
    obtain ⟨p₀, hp₀⟩ := hnot
    let S := Finset.univ.filter (fun p : ι_k × Fin e => g p ≠ 0)
    have hS_ne : S.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀⟩⟩
    obtain ⟨p_min, hp_min_mem, hp_min_le⟩ :=
      Finset.exists_min_image S (fun p => (g p).order * (e : ℤ) + (p.2.1 : ℤ)) hS_ne
    set m₀ : ℤ := (g p_min).order * (e : ℤ) + (p_min.2.1 : ℤ)
    have hcoeff0 := congrArg (fun x : LaurentSeries kL => x.coeff m₀) hg
    rw [HahnSeries.coeff_zero, HahnSeries.coeff_sum] at hcoeff0
    -- Only terms with `p.2 = p_min.2` and `(g p).order = (g p_min).order` contribute!
    have hsum_j :
        (∑ p : ι_k × Fin e, (g p • v p).coeff m₀) =
        ∑ α : ι_k, (algebraMap k kL ((g (α, p_min.2)).coeff (g p_min).order) *
            (t.coeff (e : ℤ)) ^ (g p_min).order) * u α := by
      rw [Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single p_min.2]
      · refine Finset.sum_congr rfl fun α _ => ?_
        by_cases hg0 : g (α, p_min.2) = 0
        · simp [hg0]
        · have hge : m₀ ≤ (g (α, p_min.2)).order * (e : ℤ) + (p_min.2.1 : ℤ) :=
            hp_min_le (α, p_min.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg0⟩)
          have hord_ge : (g p_min).order ≤ (g (α, p_min.2)).order := by nlinarith
          rcases eq_or_lt_of_le hord_ge with heq | hgt
          · have h1 := (hord_term (g (α, p_min.2)) (α, p_min.2) hg0).2
            change (laurentSubst t he ht (g (α, p_min.2)) * v (α, p_min.2)).coeff m₀ = _
            rw [show m₀ = (g (α, p_min.2)).order * (e : ℤ) + (p_min.2.1 : ℤ) by rw [← heq]]
            rw [h1, ← heq]
          · have hlt_m0 : m₀ < (g (α, p_min.2)).order * (e : ℤ) + (p_min.2.1 : ℤ) := by nlinarith
            have hcz_l : (g (α, p_min.2) • v (α, p_min.2)).coeff m₀ = 0 :=
              HahnSeries.coeff_eq_zero_of_lt_orderTop
                (by rw [Algebra.smul_def]; change (laurentSubst t he ht (g (α, p_min.2)) * v _).orderTop > _
                    rw [(hord_term _ _ hg0).1]; exact WithTop.coe_lt_coe.mpr hlt_m0)
            have hcz_r : (g (α, p_min.2)).coeff (g p_min).order = 0 :=
              HahnSeries.coeff_eq_zero_of_lt_order hgt
            rw [hcz_l, hcz_r, map_zero, zero_mul, zero_mul]
      · intro j _ hjne
        refine Finset.sum_eq_zero fun α _ => ?_
        by_cases hg0 : g (α, j) = 0
        · simp [hg0]
        · have hge : m₀ ≤ (g (α, j)).order * (e : ℤ) + (j.1 : ℤ) :=
            hp_min_le (α, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg0⟩)
          have hne_val : m₀ ≠ (g (α, j)).order * (e : ℤ) + (j.1 : ℤ) := by
            intro heq
            have hmod : ((p_min.2.1 : ℤ) % (e : ℤ)) = ((j.1 : ℤ) % (e : ℤ)) := by
              have h1 := congrArg (· % (e : ℤ)) heq
              simpa [m₀, Int.mul_emod_left, Int.add_emod] using h1
            have h1 : (p_min.2.1 : ℤ) % (e : ℤ) = (p_min.2.1 : ℤ) :=
              Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast p_min.2.2)
            have h2 : (j.1 : ℤ) % (e : ℤ) = (j.1 : ℤ) :=
              Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast j.2)
            rw [h1, h2] at hmod
            exact hjne (Fin.ext (by omega)).symm
          have hlt_m0 : m₀ < (g (α, j)).order * (e : ℤ) + (j.1 : ℤ) := lt_of_le_of_ne hge hne_val
          exact HahnSeries.coeff_eq_zero_of_lt_orderTop
            (by rw [Algebra.smul_def]; change (laurentSubst t he ht (g (α, j)) * v (α, j)).orderTop > _
                rw [(hord_term _ _ hg0).1]; exact WithTop.coe_lt_coe.mpr hlt_m0)
      · intro hnm; exact (hnm (Finset.mem_univ _)).elim
    rw [hsum_j] at hcoeff0
    have hfactor : (t.coeff (e : ℤ)) ^ (g p_min).order *
        (∑ α : ι_k, (g (α, p_min.2)).coeff (g p_min).order • u α) = 0 := by
      rw [Finset.mul_sum]
      rw [← hcoeff0]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Algebra.smul_def]; ring
    have hlin0 : ∑ α : ι_k, (g (α, p_min.2)).coeff (g p_min).order • u α = 0 :=
      (mul_eq_zero.mp hfactor).resolve_left (zpow_ne_zero _ ht_lead_ne)
    have hcoeff_min0 : (g p_min).coeff (g p_min).order = 0 := by
      have := Fintype.linearIndependent_iff.mp u.linearIndependent
        (fun α => (g (α, p_min.2)).coeff (g p_min).order) hlin0 p_min.1
      simpa using this
    rw [← HahnSeries.leadingCoeff_eq] at hcoeff_min0
    exact HahnSeries.leadingCoeff_ne_zero.mpr (Finset.mem_filter.mp hp_min_mem).2 hcoeff_min0
  -- 2. Power-series spanning: every `y ∈ powSubmodule kL` has coefficients in `powSubmodule k`.
  let u_t : LaurentSeries kL := single (-(e : ℤ)) 1 * t
  have hu_t_ord : u_t.orderTop = 0 := by
    rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single (one_ne_zero : (1 : kL) ≠ 0), ht,
      ← WithTop.coe_add, neg_add_cancel]; rfl
  have hu_t_ne : u_t ≠ 0 := by
    intro h; rw [h, HahnSeries.orderTop_zero] at hu_t_ord; exact absurd hu_t_ord (by simp)
  have hu_t_inv_ord : (u_t⁻¹).orderTop = 0 := by
    have h1 : (u_t⁻¹).orderTop + u_t.orderTop = 0 := by
      rw [← HahnSeries.orderTop_mul, inv_mul_cancel₀ hu_t_ne, HahnSeries.orderTop_one]
    rwa [hu_t_ord, add_zero] at h1
  have hu_t_inv_mem : u_t⁻¹ ∈ powSubmodule kL :=
    mem_shiftSubmodule_def.mpr (by rw [hu_t_inv_ord]; rfl)
  have ht_eq_mul : t = single (e : ℤ) 1 * u_t := by
    simp only [u_t, ← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    rw [show single (0 : ℤ) (1 : kL) = 1 from rfl, one_mul]
  let stepRem (y : LaurentSeries kL) : LaurentSeries kL :=
    u_t⁻¹ * (single (-(e : ℤ)) 1 * (y - ∑ p : ι_k × Fin e,
      single (p.2.1 : ℤ) (algebraMap k kL (u.repr (y.coeff (p.2.1 : ℤ)) p.1) * u p.1)))
  have hstep_mem : ∀ y : LaurentSeries kL, y ∈ powSubmodule kL → stepRem y ∈ powSubmodule kL := by
    intro y hy
    have hsub_mem : y - ∑ p : ι_k × Fin e,
        single (p.2.1 : ℤ) (algebraMap k kL (u.repr (y.coeff (p.2.1 : ℤ)) p.1) * u p.1) ∈
        shiftSubmodule kL (e : ℤ) := by
      rw [mem_shiftSubmodule_iff]
      intro n hn
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
      by_cases hn0 : n < 0
      · rw [mem_shiftSubmodule_iff.mp hy n hn0, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun p _ => HahnSeries.coeff_single_of_ne (by omega)
      · have hn_lt_e : n.toNat < e := by omega
        let j0 : Fin e := ⟨n.toNat, hn_lt_e⟩
        have hj0_eq : (j0.1 : ℤ) = n := by dsimp [j0]; omega
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single j0]
        · have hsum_u : ∑ α : ι_k, (single (j0.1 : ℤ)
              (algebraMap k kL (u.repr (y.coeff (j0.1 : ℤ)) α) * u α)).coeff n = y.coeff n := by
            have h1 : ∀ α : ι_k, (single (j0.1 : ℤ)
                (algebraMap k kL (u.repr (y.coeff (j0.1 : ℤ)) α) * u α)).coeff n =
                u.repr (y.coeff n) α • u α := fun α => by
              rw [hj0_eq, HahnSeries.coeff_single_same, Algebra.smul_def]
            simp_rw [h1]
            exact u.sum_repr (y.coeff n)
          rw [hsum_u, sub_self]
        · intro j _ hjne
          refine Finset.sum_eq_zero fun α _ => ?_
          have hne_z : (j.1 : ℤ) ≠ n := fun h => hjne (Fin.ext (by omega))
          exact HahnSeries.coeff_single_of_ne hne_z.symm
        · intro hnm; exact (hnm (Finset.mem_univ j0)).elim
    have hshift0 : single (-(e : ℤ)) (1 : kL) * (y - ∑ p : ι_k × Fin e,
        single (p.2.1 : ℤ) (algebraMap k kL (u.repr (y.coeff (p.2.1 : ℤ)) p.1) * u p.1)) ∈
        powSubmodule kL := by
      have hs : single (-(e : ℤ)) (1 : kL) ∈ shiftSubmodule kL (-(e : ℤ)) := by
        rw [mem_shiftSubmodule_iff]; intro n hn; exact HahnSeries.coeff_single_of_ne (by omega)
      simpa using mul_mem_shiftSubmodule hs hsub_mem
    simpa using mul_mem_shiftSubmodule hu_t_inv_mem hshift0
  have hstep_eq : ∀ y : LaurentSeries kL,
      y = (∑ p : ι_k × Fin e, single 0 (algebraMap k kL (u.repr (y.coeff (p.2.1 : ℤ)) p.1)) * v p) +
        t * stepRem y := by
    intro y
    set rem0 : LaurentSeries kL := y - ∑ p : ι_k × Fin e,
        single (p.2.1 : ℤ) (algebraMap k kL (u.repr (y.coeff (p.2.1 : ℤ)) p.1) * u p.1)
    have hts : t * stepRem y = rem0 := by
      change t * (u_t⁻¹ * (single (-(e : ℤ)) 1 * rem0)) = rem0
      rw [ht_eq_mul]
      calc (single (e : ℤ) 1 * u_t) * (u_t⁻¹ * (single (-(e : ℤ)) 1 * rem0))
          = single (e : ℤ) 1 * ((u_t * u_t⁻¹) * (single (-(e : ℤ)) 1 * rem0)) := by ring
        _ = (single (e : ℤ) 1 * single (-(e : ℤ)) 1) * rem0 := by
            rw [mul_inv_cancel₀ hu_t_ne, one_mul, mul_assoc]
        _ = rem0 := by
            rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one,
              show single (0 : ℤ) (1 : kL) = 1 from rfl, one_mul]
    rw [hts]
    have hsum_eq : (∑ p : ι_k × Fin e,
        single 0 (algebraMap k kL (u.repr (y.coeff (p.2.1 : ℤ)) p.1)) * v p) =
        ∑ p : ι_k × Fin e,
          single (p.2.1 : ℤ) (algebraMap k kL (u.repr (y.coeff (p.2.1 : ℤ)) p.1) * u p.1) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      change single 0 _ * single (p.2.1 : ℤ) (u p.1) = _
      rw [HahnSeries.single_mul_single, zero_add]
    rw [hsum_eq, add_sub_cancel]
  have hpow_span : ∀ y : LaurentSeries kL, y ∈ powSubmodule kL →
      ∃ c : ι_k × Fin e → LaurentSeries k,
        (∀ p, c p ∈ powSubmodule k) ∧
        y = ∑ p : ι_k × Fin e, c p • v p := by
    intro y hy
    let rem : ℕ → LaurentSeries kL := fun m => stepRem^[m] y
    have hrem_mem : ∀ m : ℕ, rem m ∈ powSubmodule kL := fun m => by
      induction m with
      | zero => exact hy
      | succ m ih =>
        rw [show rem (m + 1) = stepRem (rem m) from Function.iterate_succ_apply' stepRem m y]
        exact hstep_mem _ ih
    let c : ι_k × Fin e → LaurentSeries k := fun p =>
      { coeff := fun n => if 0 ≤ n then u.repr ((rem n.toNat).coeff (p.2.1 : ℤ)) p.1 else 0
        isPWO_support' := (int_Ici_isPWO (0 : ℤ)).mono fun n hn => by
          by_contra hlt; rw [Set.mem_Ici] at hlt; exact hn (by simp [not_le.mp hlt]) }
    have hc_mem : ∀ p, c p ∈ powSubmodule k := fun p => by
      rw [mem_shiftSubmodule_iff]; intro n hn; exact ite_eq_right (not_le.mpr hn)
    have happrox : ∀ N : ℕ,
        y = (∑ p : ι_k × Fin e,
              (∑ m ∈ Finset.range N,
                single 0 (algebraMap k kL (u.repr ((rem m).coeff (p.2.1 : ℤ)) p.1)) * t ^ (m : ℤ)) * v p) +
            t ^ N * rem N := by
      intro N
      induction N with
      | zero => simp [rem]
      | succ N ih =>
        have hstepN : rem N =
            (∑ p : ι_k × Fin e,
              single 0 (algebraMap k kL (u.repr ((rem N).coeff (p.2.1 : ℤ)) p.1)) * v p) +
            t * rem (N + 1) := by
          have := hstep_eq (rem N)
          simpa [rem, Function.iterate_succ_apply'] using this
        rw [ih]
        conv_lhs => rw [hstepN]
        rw [mul_add, ← add_assoc, ← mul_assoc, ← pow_succ]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_range_succ, add_mul, zpow_natCast]
        congr 1; ring
    refine ⟨c, hc_mem, ?_⟩
    ext n
    by_cases hn0 : n < 0
    · rw [mem_shiftSubmodule_iff.mp hy n hn0, HahnSeries.coeff_sum]
      symm
      refine Finset.sum_eq_zero fun p _ => ?_
      have hterm_mem : c p • v p ∈ powSubmodule kL := by
        rw [Algebra.smul_def]
        have h1 : laurentSubst t he ht (c p) ∈ powSubmodule kL := by
          simpa using laurentSubst_mem_shiftSubmodule t he ht 0 (hc_mem p)
        have h2 : v p ∈ powSubmodule kL := by
          rw [mem_shiftSubmodule_iff]; intro r hr; exact HahnSeries.coeff_single_of_ne (by omega)
        change laurentSubst t he ht (c p) * v p ∈ shiftSubmodule kL 0
        simpa using mul_mem_shiftSubmodule h1 h2
      exact mem_shiftSubmodule_iff.mp hterm_mem n hn0
    · set N : ℕ := n.toNat + 1
      have hN_gt : n < (N : ℤ) * (e : ℤ) := by
        have hN1 : n < (N : ℤ) := by omega
        have h1e : (1 : ℤ) ≤ (e : ℤ) := by omega
        nlinarith
      have hrem_zero : (t ^ N * rem N).coeff n = 0 := by
        have htN : t ^ N ∈ shiftSubmodule kL ((N : ℤ) * (e : ℤ)) :=
          mem_shiftSubmodule_def.mpr (by simpa using (zpow_orderTop_of_orderTop he ht (N : ℤ)).ge)
        have hmul : t ^ N * rem N ∈ shiftSubmodule kL ((N : ℤ) * (e : ℤ)) := by
          simpa using mul_mem_shiftSubmodule htN (hrem_mem N)
        exact mem_shiftSubmodule_iff.mp hmul n hN_gt
      have htail_zero : ∀ p : ι_k × Fin e,
          (laurentSubst t he ht (c p - ∑ m ∈ Finset.range N,
            single (m : ℤ) (u.repr ((rem m).coeff (p.2.1 : ℤ)) p.1)) * v p).coeff n = 0 := by
        intro p
        have hdiff : c p - ∑ m ∈ Finset.range N,
            single (m : ℤ) (u.repr ((rem m).coeff (p.2.1 : ℤ)) p.1) ∈ shiftSubmodule k (N : ℤ) := by
          rw [mem_shiftSubmodule_iff]; intro j hj
          rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
          by_cases hj0 : j < 0
          · rw [mem_shiftSubmodule_iff.mp (hc_mem p) j hj0, zero_sub, neg_eq_zero]
            exact Finset.sum_eq_zero fun m _ => HahnSeries.coeff_single_of_ne (by omega)
          · have hjN : j.toNat < N := by omega
            rw [Finset.sum_eq_single j.toNat]
            · change (if 0 ≤ j then u.repr ((rem j.toNat).coeff (p.2.1 : ℤ)) p.1 else 0) - _ = 0
              rw [ite_eq_left (not_lt.mp hj0), show (j.toNat : ℤ) = j by omega,
                HahnSeries.coeff_single_same, sub_self]
            · intro m _ hm
              exact HahnSeries.coeff_single_of_ne (by omega)
            · intro hnj; exact (hnj (Finset.mem_range.mpr hjN)).elim
        have hs1 := laurentSubst_mem_shiftSubmodule t he ht (N : ℤ) hdiff
        have hvp : v p ∈ powSubmodule kL := by
          rw [mem_shiftSubmodule_iff]; intro r hr; exact HahnSeries.coeff_single_of_ne (by omega)
        have hmul : laurentSubst (k := k) t he ht
              (c p - ∑ m ∈ Finset.range N,
                single (m : ℤ) (u.repr ((rem m).coeff (p.2.1 : ℤ)) p.1)) * v p ∈
            shiftSubmodule kL ((N : ℤ) * (e : ℤ)) := by
          simpa using mul_mem_shiftSubmodule hs1 hvp
        exact mem_shiftSubmodule_iff.mp hmul n hN_gt
      have hfin_eq : ∀ p : ι_k × Fin e,
          laurentSubst t he ht (∑ m ∈ Finset.range N,
            single (m : ℤ) (u.repr ((rem m).coeff (p.2.1 : ℤ)) p.1)) =
          ∑ m ∈ Finset.range N,
            single 0 (algebraMap k kL (u.repr ((rem m).coeff (p.2.1 : ℤ)) p.1)) * t ^ (m : ℤ) := by
        intro p
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => laurentSubst_single t he ht (m : ℤ) _
      rw [happrox N, HahnSeries.coeff_add, hrem_zero, add_zero, HahnSeries.coeff_sum,
        HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← hfin_eq p]
      have hsplit_c : c p = (∑ m ∈ Finset.range N,
          single (m : ℤ) (u.repr ((rem m).coeff (p.2.1 : ℤ)) p.1)) +
          (c p - ∑ m ∈ Finset.range N,
            single (m : ℤ) (u.repr ((rem m).coeff (p.2.1 : ℤ)) p.1)) := (add_sub_cancel _ _).symm
      rw [Algebra.smul_def]
      change _ = (laurentSubst t he ht (c p) * v p).coeff n
      conv_rhs => rw [hsplit_c, map_add, add_mul, HahnSeries.coeff_add, htail_zero p, add_zero]
  -- 3. Spanning all of `kL⸨X⸩`
  have hspan : ⊤ ≤ Submodule.span (LaurentSeries k) (Set.range v) := by
    intro x _
    by_cases hx0 : x = 0
    · subst hx0; exact Submodule.zero_mem _
    · set m : ℕ := (-min x.order 0).toNat
      have hxm : t ^ m * x ∈ powSubmodule kL := by
        have ht_m : t ^ m ∈ shiftSubmodule kL ((m : ℤ) * (e : ℤ)) :=
          mem_shiftSubmodule_def.mpr (by simpa using (zpow_orderTop_of_orderTop he ht (m : ℤ)).ge)
        have hx_mem : x ∈ shiftSubmodule kL (min x.order 0) := by
          rw [mem_shiftSubmodule_iff]; intro n hn
          exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn (min_le_left _ _))
        have hm_eq : (m : ℤ) = -min x.order 0 := by omega
        exact shiftSubmodule_anti (by nlinarith [min_le_right x.order 0])
          (mul_mem_shiftSubmodule ht_m hx_mem)
      obtain ⟨c, _, hc_eq⟩ := hpow_span (t ^ m * x) hxm
      have hx_eq : x = ∑ p : ι_k × Fin e,
          ((single (-(m : ℤ)) (1 : k) : LaurentSeries k) * c p) • v p := by
        have h1 : laurentSubst t he ht (single (-(m : ℤ)) (1 : k)) = (t ^ m)⁻¹ := by
          rw [laurentSubst_single, map_one, show single (0 : ℤ) (1 : kL) = 1 from rfl, one_mul,
            zpow_neg, zpow_natCast]
        have h2 : ∑ p : ι_k × Fin e,
            ((single (-(m : ℤ)) (1 : k) : LaurentSeries k) * c p) • v p =
            (t ^ m)⁻¹ * (∑ p : ι_k × Fin e, c p • v p) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          change laurentSubst t he ht (single (-(m : ℤ)) (1 : k) * c p) * v p =
            (t ^ m)⁻¹ * (laurentSubst t he ht (c p) * v p)
          rw [map_mul, h1, mul_assoc]
        rw [h2, ← hc_eq, inv_mul_cancel_left₀ (pow_ne_zero m ht_ne)]
      rw [hx_eq]
      exact Submodule.sum_mem _ fun p _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  let b : Module.Basis (ι_k × Fin e) (LaurentSeries k) (LaurentSeries kL) :=
    Module.Basis.mk hli hspan
  have hb_apply : ∀ p, b p = v p := fun p => Module.Basis.mk_apply hli hspan p
  refine ⟨b, hb_apply, fun x => ⟨fun hx => ?_, fun hrepr => ?_⟩⟩
  · obtain ⟨c, hc_mem, hc_eq⟩ := hpow_span x hx
    have hc_eq' : x = ∑ p : ι_k × Fin e, c p • b p := by simp_rw [hb_apply]; exact hc_eq
    have hrepr_eq : ∀ p, b.repr x p = c p := fun p => by
      rw [hc_eq', map_sum, finsupp_sum_apply]
      simp [Finsupp.single_apply]
    intro p; rw [hrepr_eq p]; exact hc_mem p
  · rw [← b.sum_repr x]
    refine (powSubmodule kL).sum_mem fun p _ => ?_
    rw [hb_apply p, Algebra.smul_def]
    have h1 : laurentSubst t he ht (b.repr x p) ∈ powSubmodule kL := by
      simpa using laurentSubst_mem_shiftSubmodule t he ht 0 (hrepr p)
    have h2 : v p ∈ powSubmodule kL := by
      rw [mem_shiftSubmodule_iff]; intro n hn; exact HahnSeries.coeff_single_of_ne (by omega)
    change laurentSubst t he ht (b.repr x p) * v p ∈ shiftSubmodule kL 0
    simpa using mul_mem_shiftSubmodule h1 h2

/-! #### Universe-Polymorphic Local Field Residue Data & `ExternalLiterature.TateResidueTrace` -/

/-- Full Tate residue-trace package (plus the explicit `ιK : K₀ →+* (ZMod p)⸨X⸩` embedding) for
any finite separable extension `L₀ / K₀` of equal-characteristic-`p` Henselian discretely valued
fields with uniformizer `t₀`, value group `Γ₀ : Type v` (universe-polymorphic!), and finite
residue field `kL`. -/
theorem exists_localFieldResidueData_with_embed (p : ℕ) [Fact p.Prime]
    (K₀ : Type u) [Field K₀] [CharP K₀ p]
    (L₀ : Type u) [Field L₀] [CharP L₀ p] [Algebra K₀ L₀]
    [Module.Finite K₀ L₀] [Algebra.IsSeparable K₀ L₀]
    (kL : Type u) [Field kL] [Fintype kL] [CharP kL p] [Algebra (ZMod p) kL]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
    (vK : Valuation K₀ Γ₀) [HenselianLocalRing (ValRing vK)]
    (vL : Valuation L₀ Γ₀)
    (t₀ : K₀)
    (ht₀_pos : 0 < vK t₀) (ht₀_lt : vK t₀ < 1)
    (hdisc : ∀ x : K₀, x ≠ 0 → ∃ n : ℤ, vK x = vK (t₀ ^ n))
    (hext : ∀ x : K₀, vL (algebraMap K₀ L₀ x) = vK x)
    (hkK : Nonempty (ResField vK ≃+* ZMod p))
    (hkL : Nonempty (ResField vL ≃+* kL)) :
    ∃ (ιK : K₀ →+* LaurentSeries (ZMod p))
      (ιL : L₀ →+* LaurentSeries kL)
      (resExt : L₀ →+ kL),
      ιK t₀ = single 1 1 ∧
      (∀ c : ZMod p, ιK (ZMod.castHom (dvd_refl p) K₀ c) = single 0 c) ∧
      (∀ (x : K₀) (m : ℤ), vK x ≤ vK (t₀ ^ m) ↔ ιK x ∈ shiftSubmodule (ZMod p) m) ∧
      (∀ (x : K₀) (m : ℤ), x ≠ 0 → vK x = vK (t₀ ^ m) → (ιK x).orderTop = ↑m) ∧
      (∀ y : L₀, vL y ≤ 1 → resExt y = 0) ∧
      (∀ g : L₀, Algebra.trace (ZMod p) kL (resExt g) =
        laurentResidue (ZMod p) (ιK (Algebra.trace K₀ L₀ g))) ∧
      (∀ (a : L₀) (r : ℕ), vL a ≤ 1 → 1 ≤ r → ¬ (p ∣ r) → ∀ z : L₀,
        Algebra.trace (ZMod p) kL
          (resExt ((z ^ p - z) *
            ((r : L₀) * a ^ p * (algebraMap K₀ L₀ t₀) ^ (r - 1) *
              (1 + a ^ p * (algebraMap K₀ L₀ t₀) ^ r)⁻¹))) = 0) ∧
      (∀ y : L₀, resExt y =
        laurentResidue kL (ιL y * LaurentSeries.derivative kL (ιL (algebraMap K₀ L₀ t₀)))) := by
  classical
  obtain ⟨eK⟩ := hkK
  obtain ⟨eL⟩ := hkL
  have _ : IsDiscreteValuationRing (ValRing vK) :=
    isDiscreteValuationRing_of_uniformizer vK ht₀_pos ht₀_lt hdisc
  have hval_res := valRing_eq_integralClosure_and_dvr vK vL ht₀_pos ht₀_lt hdisc hext
  have _ : IsDiscreteValuationRing (ValRing vL) := hval_res.2.1
  let _ : Algebra (ValRing vK) (ValRing vL) :=
    (RingHom.codRestrict ((algebraMap K₀ L₀).comp (ValRing vK).subtype)
      (ValRing vL).toSubring (fun x => by
        change vL (algebraMap K₀ L₀ x.1) ≤ 1; rw [hext]; exact x.2)).toAlgebra
  have _ : Module.Finite (ValRing vK) (ValRing vL) := hval_res.2.2
  -- Extract uniformizer `πL` of `ValRing vL` and ramification index `e ≥ 1`.
  obtain ⟨πL, hπL_irr⟩ := IsDiscreteValuationRing.exists_irreducible (ValRing vL)
  let s : L₀ := πL.1
  have hs_ne : s ≠ 0 := fun h => hπL_irr.ne_zero (Subtype.ext h)
  have hs_pos : 0 < vL s := lt_of_le_of_ne zero_le (Ne.symm (vL.ne_zero_iff.mpr hs_ne))
  have hs_lt : vL s < 1 := by
    have hnotu : ¬ IsUnit πL := hπL_irr.not_isUnit
    rw [isUnit_valRing_iff] at hnotu
    exact lt_of_le_of_ne πL.2 hnotu
  have hdiscL : ∀ y : L₀, y ≠ 0 → ∃ n : ℤ, vL y = vL (s ^ n) := by
    intro y hy
    by_cases hy1 : vL y ≤ 1
    · let yR : ValRing vL := ⟨y, hy1⟩
      have hyR_ne : yR ≠ 0 := fun h => hy (congrArg Subtype.val h)
      obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hyR_ne hπL_irr
      refine ⟨(m : ℤ), ?_⟩
      have hy_eq : y = (u : ValRing vL).1 * s ^ m := by
        simpa [yR, s] using congrArg Subtype.val hu
      rw [hy_eq, map_mul, (isUnit_valRing_iff vL (u : ValRing vL)).mp u.isUnit, one_mul,
        zpow_natCast]
    · have hyinv_le : vL y⁻¹ ≤ 1 := by
        have hgt : 1 < vL y := not_le.mp hy1
        rw [map_inv₀]
        have hpos : 0 < vL y := lt_trans zero_lt_one hgt
        calc (vL y)⁻¹ ≤ 1⁻¹ := inv_anti₀ zero_lt_one hgt.le
          _ = 1 := inv_one
      let yR : ValRing vL := ⟨y⁻¹, hyinv_le⟩
      have hyR_ne : yR ≠ 0 := fun h => inv_ne_zero hy (congrArg Subtype.val h)
      obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hyR_ne hπL_irr
      refine ⟨-(m : ℤ), ?_⟩
      have hy_inv_eq : y⁻¹ = (u : ValRing vL).1 * s ^ m := by
        simpa [yR, s] using congrArg Subtype.val hu
      have hvyinv : vL y⁻¹ = vL (s ^ m) := by
        rw [hy_inv_eq, map_mul, (isUnit_valRing_iff vL (u : ValRing vL)).mp u.isUnit, one_mul]
      rw [map_inv₀] at hvyinv
      rw [zpow_neg, zpow_natCast, map_inv₀, ← inv_inv (vL y), hvyinv]
  -- Write `algebraMap K₀ L₀ t₀ = u_t * s ^ e` with `1 ≤ e` and `u_t ∈ (ValRing vL)ˣ`.
  let t₀_R : ValRing vL :=
    ⟨algebraMap K₀ L₀ t₀, by change vL _ ≤ 1; rw [hext]; exact ht₀_lt.le⟩
  have ht₀_R_ne : t₀_R ≠ 0 := by
    intro h0
    have h1 : algebraMap K₀ L₀ t₀ = 0 := congrArg Subtype.val h0
    have ht₀_ne : t₀ ≠ 0 := by intro h; rw [h, vK.map_zero] at ht₀_pos; exact lt_irrefl _ ht₀_pos
    exact ht₀_ne ((algebraMap K₀ L₀).injective (h1.trans (map_zero _).symm))
  obtain ⟨e, u_t, hu_t⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht₀_R_ne hπL_irr
  have he_ge1 : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero, mul_one] at hu_t
    have hv1 : vL (t₀_R : L₀) = 1 := by
      rw [hu_t]; exact (isUnit_valRing_iff vL (u_t : ValRing vL)).mp u_t.isUnit
    have hvlt : vL (t₀_R : L₀) < 1 := by change vL (algebraMap K₀ L₀ t₀) < 1; rw [hext]; exact ht₀_lt
    exact ne_of_lt hvlt hv1
  -- Residue sections `secK : ZMod p →+* ValRing vK` and `teich : kL →+* ValRing vL`.
  have _ : CharP (ValRing vK) p := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff K₀ p n, ← Subtype.coe_inj]; simp⟩
  let secK : ZMod p →+* ValRing vK := ZMod.castHom (dvd_refl p) (ValRing vK)
  have hsecK : ∀ c : ZMod p, eK (resMap vK (secK c)) = c := fun c => by
    have hcomp : (eK.toRingHom.comp (resMap vK)).comp secK = RingHom.id (ZMod p) :=
      Subsingleton.elim _ _
    exact RingHom.congr_fun hcomp c
  obtain ⟨teich, hteich_res, _⟩ :=
    exists_teichmuller_section (p := p) vK vL ht₀_pos ht₀_lt hdisc hext eL
  -- Laurent embeddings `ιK : K₀ →+* (ZMod p)⸨X⸩` and `ιL : L₀ →+* kL⸨X⸩`.
  let ιK : K₀ →+* LaurentSeries (ZMod p) :=
    dvrLaurentEmbed vK ht₀_pos ht₀_lt hdisc eK secK hsecK
  let ιL : L₀ →+* LaurentSeries kL :=
    dvrLaurentEmbed vL hs_pos hs_lt hdiscL eL teich hteich_res
  let t_in_L : LaurentSeries kL := ιL (algebraMap K₀ L₀ t₀)
  have ht_in_L_ord : t_in_L.orderTop = ↑(e : ℤ) := by
    have hv_t : vL (algebraMap K₀ L₀ t₀) = vL (s ^ (e : ℤ)) := by
      have h1 : algebraMap K₀ L₀ t₀ = (u_t : ValRing vL).1 * s ^ e := by
        simpa [t₀_R, s] using congrArg Subtype.val hu_t
      rw [h1, map_mul, (isUnit_valRing_iff vL (u_t : ValRing vL)).mp u_t.isUnit, one_mul,
        zpow_natCast]
    have hne_t : algebraMap K₀ L₀ t₀ ≠ 0 := fun h => ht₀_R_ne (Subtype.ext h)
    exact dvrLaurentEmbed_orderTop vL hs_pos hs_lt hdiscL eL teich hteich_res hne_t hv_t
  -- Continuous substitution `subst : (ZMod p)⸨X⸩ →+* kL⸨X⸩`
  let subst : LaurentSeries (ZMod p) →+* LaurentSeries kL :=
    laurentSubst t_in_L he_ge1 ht_in_L_ord
  have hsubst_ιK : ∀ x : K₀, subst (ιK x) = ιL (algebraMap K₀ L₀ x) := by
    have hval : ∀ x : ValRing vK, subst (ιK (x : K₀)) = ιL (algebraMap K₀ L₀ (x : K₀)) := by
      intro x
      ext n
      set N : ℕ := max (n.toNat + 1) 1
      have hN_gt : n < (N : ℤ) * (e : ℤ) := by
        have hN1 : n < (N : ℤ) := by omega
        have h1e : (1 : ℤ) ≤ (e : ℤ) := by omega
        nlinarith
      set d := dvrDigit vK ht₀_pos ht₀_lt hdisc eK secK x
      have hx_approx := dvrRem_approx vK ht₀_pos ht₀_lt hdisc eK secK hsecK x N
      set rN := dvrRem vK ht₀_pos ht₀_lt hdisc eK secK x N
      have hιK_x : ιK (x : K₀) = (∑ j ∈ Finset.range N, single (j : ℤ) (d j)) +
          ιK (rN : K₀) * single (N : ℤ) 1 := by
        conv_lhs => rw [hx_approx]
        rw [map_add, map_sum, map_mul, map_pow, dvrLaurentEmbed_s]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_pow, dvrLaurentEmbed_sec, dvrLaurentEmbed_s, HahnSeries.single_pow,
            nsmul_eq_mul, mul_one, one_pow, HahnSeries.single_mul_single, zero_add, mul_one]
        · rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
      have hιL_x : ιL (algebraMap K₀ L₀ (x : K₀)) =
          (∑ j ∈ Finset.range N, single 0 (algebraMap (ZMod p) kL (d j)) * t_in_L ^ (j : ℤ)) +
          ιL (algebraMap K₀ L₀ (rN : K₀)) * t_in_L ^ N := by
        conv_lhs => rw [hx_approx]
        rw [map_add, map_add, map_sum, map_sum, map_mul, map_mul, map_pow, map_pow]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_mul, map_pow, map_pow, zpow_natCast]
        congr 1
        -- `ιL (algebraMap K₀ L₀ (secK (d j) : K₀)) = single 0 (algebraMap (ZMod p) kL (d j))`
        have hcast_eq : algebraMap K₀ L₀ ((secK (d j) : ValRing vK) : K₀) =
            ((teich (algebraMap (ZMod p) kL (d j)) : ValRing vL) : L₀) := by
          have hhom : ((algebraMap K₀ L₀).comp (ValRing vK).subtype).comp secK =
              ((ValRing vL).subtype.comp teich).comp (algebraMap (ZMod p) kL) :=
            Subsingleton.elim _ _
          exact RingHom.congr_fun hhom (d j)
        rw [hcast_eq, dvrLaurentEmbed_sec]
      have hsubst_sum :
          subst (∑ j ∈ Finset.range N, single (j : ℤ) (d j)) =
          ∑ j ∈ Finset.range N, single 0 (algebraMap (ZMod p) kL (d j)) * t_in_L ^ (j : ℤ) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => laurentSubst_single t_in_L he_ge1 ht_in_L_ord _ _
      have htail1 : (subst (ιK (rN : K₀) * single (N : ℤ) 1)).coeff n = 0 := by
        have hmem_N : ιK (rN : K₀) * single (N : ℤ) 1 ∈ shiftSubmodule (ZMod p) (N : ℤ) := by
          have hr : ιK (rN : K₀) ∈ powSubmodule (ZMod p) := by
            rw [dvrLaurentEmbed_coe]
            exact dvrPowEmbed_mem_powSubmodule vK ht₀_pos ht₀_lt hdisc eK secK hsecK rN
          have hs : single (N : ℤ) (1 : ZMod p) ∈ shiftSubmodule (ZMod p) (N : ℤ) := by
            rw [mem_shiftSubmodule_iff]; intro j hj; exact HahnSeries.coeff_single_of_ne (by omega)
          simpa using mul_mem_shiftSubmodule hr hs
        exact mem_shiftSubmodule_iff.mp
          (laurentSubst_mem_shiftSubmodule t_in_L he_ge1 ht_in_L_ord (N : ℤ) hmem_N) n hN_gt
      have htail2 : (ιL (algebraMap K₀ L₀ (rN : K₀)) * t_in_L ^ N).coeff n = 0 := by
        have hrL : ιL (algebraMap K₀ L₀ (rN : K₀)) ∈ powSubmodule kL := by
          have hle : vL (algebraMap K₀ L₀ (rN : K₀)) ≤ 1 := by rw [hext]; exact rN.2
          rw [show (1 : Γ₀) = vL (s ^ (0 : ℤ)) by simp] at hle
          exact (dvrLaurentEmbed_mem_shiftSubmodule vL hs_pos hs_lt hdiscL eL teich hteich_res _ 0).mp hle
        have htN : t_in_L ^ N ∈ shiftSubmodule kL ((N : ℤ) * (e : ℤ)) :=
          mem_shiftSubmodule_def.mpr
            (by simpa using (zpow_orderTop_of_orderTop he_ge1 ht_in_L_ord (N : ℤ)).ge)
        have hmul : ιL (algebraMap K₀ L₀ (rN : K₀)) * t_in_L ^ N ∈
            shiftSubmodule kL ((N : ℤ) * (e : ℤ)) := by
          simpa using mul_mem_shiftSubmodule hrL htN
        exact mem_shiftSubmodule_iff.mp hmul n hN_gt
      rw [hιK_x, map_add, hsubst_sum, HahnSeries.coeff_add, htail1, add_zero,
        hιL_x, HahnSeries.coeff_add, htail2, add_zero]
    have hcomp_eq : subst.comp ιK = ιL.comp (algebraMap K₀ L₀) :=
      IsFractionRing.ringHom_ext (A := ValRing vK) (fun x => hval x)
    exact fun x => RingHom.congr_fun hcomp_eq x
  -- Simultaneous basis `b₀` of `L₀ / K₀` and `b_laurent` of `kL⸨X⸩ / (ZMod p)⸨X⸩`
  let _ : Algebra (LaurentSeries (ZMod p)) (LaurentSeries kL) := subst.toAlgebra
  have hsmul : ∀ (c : ZMod p) (x : LaurentSeries kL),
      c • x = (single 0 c : LaurentSeries (ZMod p)) • x := fun c x => by
    rw [Algebra.smul_def]
    change c • x = subst (single 0 c) * x
    rw [laurentSubst_single, zpow_zero, mul_one]
    ext n
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_single_mul, sub_zero, Algebra.smul_def]
  let u := Module.Free.chooseBasis (ZMod p) kL
  obtain ⟨b_laurent, hb_laurent_apply, hb_laurent_pow⟩ :=
    exists_laurent_subst_basis u t_in_L he_ge1 ht_in_L_ord
  let wR : Module.Free.ChooseBasisIndex (ZMod p) kL × Fin e → ValRing vL :=
    fun p => teich (u p.1) * πL ^ p.2.1
  let wL : Module.Free.ChooseBasisIndex (ZMod p) kL × Fin e → L₀ := fun p => (wR p).1
  have hιL_wL : ∀ p, ιL (wL p) = b_laurent p := fun p => by
    rw [hb_laurent_apply]
    change ιL ((teich (u p.1) : ValRing vL).1 * s ^ p.2.1) = _
    rw [map_mul, map_pow, dvrLaurentEmbed_sec, dvrLaurentEmbed_s, HahnSeries.single_pow,
      nsmul_eq_mul, mul_one, one_pow, HahnSeries.single_mul_single, zero_add, mul_one]
  -- Linear independence of `wL` over `K₀` (inherited via `ιL` from `b_laurent`)
  have hwL_li : LinearIndependent K₀ wL := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hι : ∑ p, ιK (c p) • b_laurent p = 0 := by
      have h0 := congrArg ιL hc
      rw [map_zero, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hsubst_ιK, hιL_wL p]; rfl
    intro p
    have h0 := Fintype.linearIndependent_iff.mp b_laurent.linearIndependent
      (fun q => ιK (c q)) hι p
    exact ιK.injective (h0.trans (map_zero _).symm)
  -- Spanning of `ValRing vL` by `wR` over `ValRing vK` via Nakayama's Lemma!
  have hwR_span : Submodule.span (ValRing vK) (Set.range wR) = ⊤ := by
    set M := Submodule.span (ValRing vK) (Set.range wR)
    let πK : ValRing vK := ⟨t₀, ht₀_lt.le⟩
    have hπK_max : πK ∈ IsLocalRing.maximalIdeal (ValRing vK) :=
      (mem_maxIdeal_iff vK πK).mpr ht₀_lt
    have htop_le : (⊤ : Submodule (ValRing vK) (ValRing vL)) ≤
        M ⊔ IsLocalRing.maximalIdeal (ValRing vK) • (⊤ : Submodule (ValRing vK) (ValRing vL)) := by
      intro y _
      -- Expand `y` in powers of `πL` up to order `e`:
      have hy_approx := dvrRem_approx vL hs_pos hs_lt hdiscL eL teich hteich_res y e
      set rem_e := dvrRem vL hs_pos hs_lt hdiscL eL teich y e
      set dig := dvrDigit vL hs_pos hs_lt hdiscL eL teich y
      have hy_eq : y = (∑ j : Fin e, teich (dig j.1) * πL ^ j.1) +
          πK • ((↑u_t⁻¹ : ValRing vL) * rem_e) := by
        apply Subtype.ext
        rw [hy_approx, Fin.sum_univ_eq_sum_range (fun j => teich (dig j) * πL ^ j)]
        have hsum_coe : ((∑ j ∈ Finset.range e, teich (dig j) * πL ^ j : ValRing vL) : L₀) =
            ∑ j ∈ Finset.range e, ((teich (dig j) : ValRing vL) : L₀) * s ^ j := by
          change (ValRing vL).subtype (∑ j ∈ Finset.range e, teich (dig j) * πL ^ j) = _
          rw [map_sum]; rfl
        have hrem_coe : ((πK • ((↑u_t⁻¹ : ValRing vL) * rem_e) : ValRing vL) : L₀) =
            (rem_e : L₀) * s ^ e := by
          change algebraMap K₀ L₀ t₀ * (((↑u_t⁻¹ : ValRing vL) : L₀) * (rem_e : L₀)) = _
          have ht_eq : algebraMap K₀ L₀ t₀ = (u_t : ValRing vL).1 * s ^ e := by
            simpa [t₀_R, s] using congrArg Subtype.val hu_t
          have hu_inv : (u_t : ValRing vL).1 * ((↑u_t⁻¹ : ValRing vL) : L₀) = 1 :=
            congrArg Subtype.val (show (u_t : ValRing vL) * (↑u_t⁻¹ : ValRing vL) = 1 from u_t.mul_inv)
          rw [ht_eq]
          calc ((u_t : ValRing vL).1 * s ^ e) * (((↑u_t⁻¹ : ValRing vL) : L₀) * (rem_e : L₀))
              = ((u_t : ValRing vL).1 * ((↑u_t⁻¹ : ValRing vL) : L₀)) * ((rem_e : L₀) * s ^ e) := by ring
            _ = (rem_e : L₀) * s ^ e := by rw [hu_inv, one_mul]
        rw [Subring.coe_add, hsum_coe, hrem_coe]
      rw [hy_eq]
      refine Submodule.add_mem_sup ?_ ?_
      · refine Submodule.sum_mem M fun j _ => ?_
        have hdig_sum := (u.sum_repr (dig j.1)).symm
        rw [hdig_sum, map_sum, Finset.sum_mul]
        refine Submodule.sum_mem M fun α _ => ?_
        have hcoef : teich (u.repr (dig j.1) α • u α) * πL ^ j.1 =
            secK (u.repr (dig j.1) α) • wR (α, j) := by
          rw [Algebra.smul_def, map_mul, mul_assoc]
          have hsec_eq : teich (algebraMap (ZMod p) kL (u.repr (dig j.1) α)) =
              algebraMap (ValRing vK) (ValRing vL) (secK (u.repr (dig j.1) α)) := by
            have hhom : teich.comp (algebraMap (ZMod p) kL) =
                (algebraMap (ValRing vK) (ValRing vL)).comp secK := Subsingleton.elim _ _
            exact RingHom.congr_fun hhom _
          rw [hsec_eq, Algebra.smul_def]
        rw [hcoef]
        exact Submodule.smul_mem M _ (Submodule.subset_span ⟨(α, j), rfl⟩)
      · exact Submodule.smul_mem_smul hπK_max Submodule.mem_top
    have hle_M : (⊤ : Submodule (ValRing vK) (ValRing vL)) ≤ M :=
      Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
        (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]) htop_le
    exact top_unique hle_M
  -- Span all of `L₀` over `K₀`
  have hwL_span : ⊤ ≤ Submodule.span K₀ (Set.range wL) := by
    intro y _
    by_cases hy0 : y = 0
    · subst hy0; exact Submodule.zero_mem _
    · -- Scale `y` by a power of `t₀` so it lands in `ValRing vL`
      obtain ⟨m, hm⟩ := hdiscL y hy0
      set k : ℕ := (-min m 0).toNat
      have htky : algebraMap K₀ L₀ (t₀ ^ k) * y ∈ ValRing vL := by
        change vL (algebraMap K₀ L₀ (t₀ ^ k) * y) ≤ 1
        rw [map_mul, hext, map_pow, hm]
        have hvt : vK t₀ = vL (s ^ (e : ℤ)) := by
          rw [← hext]
          have h1 : algebraMap K₀ L₀ t₀ = (u_t : ValRing vL).1 * s ^ e := by
            simpa [t₀_R, s] using congrArg Subtype.val hu_t
          rw [h1, map_mul, (isUnit_valRing_iff vL (u_t : ValRing vL)).mp u_t.isUnit, one_mul,
            zpow_natCast]
        rw [hvt, ← map_pow, ← map_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hs_ne]
        have hexp : 0 ≤ (e : ℤ) * (k : ℤ) + m := by
          have hk_ge : -m ≤ (k : ℤ) := by omega
          have he_ge : (1 : ℤ) ≤ (e : ℤ) := by omega
          nlinarith [min_le_right m 0]
        rw [show (e : ℤ) * (k : ℤ) + m = (((e : ℤ) * (k : ℤ) + m).toNat : ℤ) by omega,
          zpow_natCast, map_pow]
        exact pow_le_one₀ zero_le hs_lt.le
      let yR : ValRing vL := ⟨algebraMap K₀ L₀ (t₀ ^ k) * y, htky⟩
      have hyR_mem : yR ∈ Submodule.span (ValRing vK) (Set.range wR) := by
        rw [hwR_span]; trivial
      -- Express `yR = ∑ c_p • wR p` over `ValRing vK`
      have hspan_img : yR.1 ∈ Submodule.span K₀ (Set.range wL) := by
        have hgen : ∀ z : ValRing vL, z ∈ Submodule.span (ValRing vK) (Set.range wR) →
            z.1 ∈ Submodule.span K₀ (Set.range wL) := by
          intro z hz
          induction hz using Submodule.span_induction with
          | mem x hx =>
            rcases hx with ⟨p, rfl⟩
            exact Submodule.subset_span ⟨p, rfl⟩
          | zero => exact Submodule.zero_mem _
          | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
          | smul r a _ ha =>
            change algebraMap K₀ L₀ r.1 * a.1 ∈ _
            rw [← Algebra.smul_def]
            exact Submodule.smul_mem _ r.1 ha
        exact hgen yR hyR_mem
      have ht₀_ne : t₀ ≠ 0 := by intro h; rw [h, vK.map_zero] at ht₀_pos; exact lt_irrefl _ ht₀_pos
      have hy_eq : y = (t₀ ^ k)⁻¹ • yR.1 := by
        rw [Algebra.smul_def, map_inv₀]
        change y = (algebraMap K₀ L₀ (t₀ ^ k))⁻¹ * (algebraMap K₀ L₀ (t₀ ^ k) * y)
        rw [inv_mul_cancel_left₀ (map_ne_zero_iff _ (algebraMap K₀ L₀).injective |>.mpr
          (pow_ne_zero k ht₀_ne))]
      rw [hy_eq]
      exact Submodule.smul_mem _ _ hspan_img
  let b₀ : Module.Basis (Module.Free.ChooseBasisIndex (ZMod p) kL × Fin e) K₀ L₀ :=
    Module.Basis.mk hwL_li hwL_span
  have hb₀_apply : ∀ p, b₀ p = wL p := fun p => Module.Basis.mk_apply hwL_li hwL_span p
  -- Trace compatibility: `Algebra.trace ((ZMod p)⸨X⸩) (kL⸨X⸩) (ιL g) = ιK (Algebra.trace K₀ L₀ g)`!
  have htrace_compat : ∀ g : L₀,
      Algebra.trace (LaurentSeries (ZMod p)) (LaurentSeries kL) (ιL g) =
        ιK (Algebra.trace K₀ L₀ g) := by
    intro g
    rw [Algebra.trace_eq_matrix_trace b_laurent, Algebra.trace_eq_matrix_trace b₀,
      Matrix.trace, Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag_apply]
    have hmul_b₀ : g * b₀ j = ∑ i, Algebra.leftMulMatrix b₀ g i j • b₀ i := by
      conv_lhs => rw [← b₀.sum_repr (g * b₀ j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [leftMulMatrix_eq]
    have hmul_ιL : ιL g * b_laurent j =
        ∑ i, ιK (Algebra.leftMulMatrix b₀ g i j) • b_laurent i := by
      have h1 := congrArg ιL hmul_b₀
      rw [map_mul, map_sum, hb₀_apply j, hιL_wL j] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hsubst_ιK, hb₀_apply i, hιL_wL i]; rfl
    rw [← leftMulMatrix_eq, hmul_ιL, map_sum, finsupp_sum_apply]
    simp [Finsupp.single_apply]
  -- Define `resExt : L₀ →+ kL` via `g ↦ Res_s(ιL g * t_in_L')`
  let resExt : L₀ →+ kL :=
    { toFun := fun g => laurentResidue kL (ιL g * LaurentSeries.derivative kL t_in_L)
      map_zero' := by simp
      map_add' := fun x y => by rw [map_add, add_mul, map_add] }
  have ht_in_L_pos : (0 : WithTop ℤ) < t_in_L.orderTop := by
    rw [ht_in_L_ord]; exact WithTop.coe_lt_coe.mpr (by omega)
  have ht_in_L_mem_pow : t_in_L ∈ powSubmodule kL :=
    mem_shiftSubmodule_def.mpr ht_in_L_pos.le
  have hdt_mem_pow : LaurentSeries.derivative kL t_in_L ∈ powSubmodule kL := by
    rw [mem_shiftSubmodule_iff]
    intro n hn
    rw [laurent_coeff_derivative]
    by_cases hn1 : n + 1 = 0
    · rw [hn1, zero_smul]
    · have hlt : n + 1 < 0 := by omega
      rw [mem_shiftSubmodule_iff.mp ht_in_L_mem_pow (n + 1) hlt, smul_zero]
  refine ⟨ιK, ιL, resExt,
    dvrLaurentEmbed_s vK ht₀_pos ht₀_lt hdisc eK secK hsecK,
    fun c => by
      have hhom : ZMod.castHom (dvd_refl p) K₀ = (ValRing vK).subtype.comp secK :=
        Subsingleton.elim _ _
      rw [RingHom.congr_fun hhom c]
      exact dvrLaurentEmbed_sec vK ht₀_pos ht₀_lt hdisc eK secK hsecK c,
    fun x m => dvrLaurentEmbed_mem_shiftSubmodule vK ht₀_pos ht₀_lt hdisc eK secK hsecK x m,
    fun x m hx hv => dvrLaurentEmbed_orderTop vK ht₀_pos ht₀_lt hdisc eK secK hsecK hx hv,
    ?_, ?_, ?_, fun _ => rfl⟩
  · -- `vL y ≤ 1 → resExt y = 0`
    intro y hy
    change laurentResidue kL (ιL y * LaurentSeries.derivative kL t_in_L) = 0
    have hy_pow : ιL y ∈ powSubmodule kL := by
      have h0 : vL y ≤ vL (s ^ (0 : ℤ)) := by simpa using hy
      exact (dvrLaurentEmbed_mem_shiftSubmodule vL hs_pos hs_lt hdiscL eL teich hteich_res y 0).mp h0
    have hprod_pow : ιL y * LaurentSeries.derivative kL t_in_L ∈ powSubmodule kL := by
      simpa using mul_mem_shiftSubmodule hy_pow hdt_mem_pow
    exact mem_shiftSubmodule_iff.mp hprod_pow (-1) (by omega)
  · -- Tate trace formula `(R6)`!
    intro g
    change Algebra.trace (ZMod p) kL
      (laurentResidue kL (ιL g * LaurentSeries.derivative kL t_in_L)) = _
    have hsubst_X : algebraMap (LaurentSeries (ZMod p)) (LaurentSeries kL) (single 1 1) = t_in_L := by
      change subst (single 1 1) = t_in_L
      rw [laurentSubst_single, map_one, show single (0 : ℤ) (1 : kL) = 1 from rfl, one_mul, zpow_one]
    have hcomm_upper : ∃ K : ℕ,
        basisShiftSubmodule hsmul b_laurent 0 ≤ (shiftSubmodule kL (-(K : ℤ))).restrictScalars (ZMod p) :=
      ⟨0, fun x hx => by simpa using (hb_laurent_pow x).mpr hx⟩
    have hcomm_lower : ∃ K : ℕ,
        (shiftSubmodule kL (K : ℤ)).restrictScalars (ZMod p) ≤ basisShiftSubmodule hsmul b_laurent 0 :=
      ⟨0, fun x hx => (hb_laurent_pow x).mp (by simpa using hx)⟩
    have htate := tate_trace_formula_laurent (k := ZMod p) (kL := kL) hsmul b_laurent
      (by rw [hsubst_X]; exact ht_in_L_pos) hcomm_upper hcomm_lower (ιL g)
    rw [hsubst_X, htrace_compat g] at htate
    exact htate
  · -- Schmid–Witt vanishing!
    intro a r ha hr _ z
    change Algebra.trace (ZMod p) kL
      (laurentResidue kL (ιL ((z ^ p - z) *
        ((r : L₀) * a ^ p * (algebraMap K₀ L₀ t₀) ^ (r - 1) *
          (1 + a ^ p * (algebraMap K₀ L₀ t₀) ^ r)⁻¹)) *
        LaurentSeries.derivative kL t_in_L)) = 0
    have ha_pow : ιL a ∈ powSubmodule kL := by
      have h0 : vL a ≤ vL (s ^ (0 : ℤ)) := by simpa using ha
      exact (dvrLaurentEmbed_mem_shiftSubmodule vL hs_pos hs_lt hdiscL eL teich hteich_res a 0).mp h0
    have hmap : ιL ((z ^ p - z) *
        ((r : L₀) * a ^ p * (algebraMap K₀ L₀ t₀) ^ (r - 1) *
          (1 + a ^ p * (algebraMap K₀ L₀ t₀) ^ r)⁻¹)) =
        ((ιL z) ^ p - ιL z) *
        ((r : LaurentSeries kL) * (ιL a) ^ p * t_in_L ^ (r - 1) *
          (1 + (ιL a) ^ p * t_in_L ^ r)⁻¹) := by
      simp [t_in_L, map_mul, map_sub, map_add, map_pow, map_inv₀, map_natCast, map_one]
    rw [hmap]
    exact schmid_witt_log_one_add_pow_mul_t (p := p) ha_pow ht_in_L_pos hr (ιL z)

/-- **Instantiation of `ExternalLiterature.TateResidueTrace.{u} p`**:
100%-proved, zero-sorry, zero-custom-axiom discharge of External Literature Interface 6! -/
def tateResidueTraceInstance (p : ℕ) [Fact p.Prime] :
    MVLean.Research.PerfectHullMonograph.TateResidueTrace.{u} p where
  residueData := fun K₀ _ _ L₀ _ _ _ _ _ kL _ _ _ _ Γ₀ _ vK _ vL t₀
      ht₀_pos ht₀_lt hdisc hext hkK hkL =>
    let hex := exists_localFieldResidueData_with_embed p K₀ L₀ kL vK vL t₀
      ht₀_pos ht₀_lt hdisc hext hkK hkL
    let ιK := hex.choose
    let ιL := hex.choose_spec.choose
    let resExt := hex.choose_spec.choose_spec.choose
    let hspec := hex.choose_spec.choose_spec.choose_spec
    { resBase := (laurentResidue (ZMod p)).toAddMonoidHom.comp ιK.toAddMonoidHom
      resBase_eq_zero_of_val_le_one := fun x hx => by
        change (ιK x).coeff (-1) = 0
        have hmem : ιK x ∈ powSubmodule (ZMod p) :=
          (hspec.2.2.1 x 0).mp (by simpa using hx)
        exact mem_shiftSubmodule_iff.mp hmem (-1) (by omega)
      resBase_inv_uniformizer := fun c => by
        change (ιK (ZMod.castHom (dvd_refl p) K₀ c * t₀⁻¹)).coeff (-1) = c
        rw [map_mul, map_inv₀, hspec.2.1 c, hspec.1]
        have hinv : (single 1 (1 : ZMod p) : LaurentSeries (ZMod p))⁻¹ = single (-1) 1 := by
          apply inv_eq_of_mul_eq_one_left
          rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl
        rw [hinv, HahnSeries.single_mul_single, zero_add, mul_one, HahnSeries.coeff_single_same]
      resExt := resExt
      tate_trace_formula := fun g => hspec.2.2.2.2.2.1 g
      schmid_witt_vanishing := fun a r ha hr hpr z => hspec.2.2.2.2.2.2.1 a r ha hr hpr z }

/-! #### Bridge to `Section5_NonCovering.TateResidueTrace` -/

/-- **Unconditional construction of `Section5.TateResidueTrace p K K'' t`** from any local-field
tower `K₀ ⊆ L₀ ⊆ K''` where `K₀` has Henselian discrete `t₀`-adic norm, `L₀ / K₀` is finite
separable with finite residue field `kL`, and `Tr_{K''/K}` restricts to `Tr_{L₀/K₀}` on `L₀`.
Discharges ALL residue-trace and Schmid–Witt fields (`coeffK₀`, `pair`, `pair_wp`, `pair_tate_R6`)
directly from our proved `exists_localFieldResidueData_with_embed`. -/
def section5TateResidueTraceOfTower {p : ℕ} [Fact p.Prime] {K K'' : Type u}
    [NormedField K] [CharP K p] [PerfectField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedField K''] [CharP K'' p] [Algebra K K''] [FiniteDimensional K K'']
    [CompleteSpace K''] [IsUltrametricDist K''] {t : K}
    (norm_t : ‖t‖ = Real.exp (-1))
    (isom_algebraMap : ∀ x : K, ‖algebraMap K K'' x‖ = ‖x‖)
    (norm_trace_le : ∀ z : K'', ‖Algebra.trace K K'' z‖ ≤ ‖z‖)
    (m₀ : ℕ) (K₀ : Subfield K) (L₀ : Subfield K'') (t₀ : K₀)
    (t₀_pow : (t₀ : K) ^ (p ^ m₀) = t)
    (map_K₀_le_L₀ : ∀ x : K₀, algebraMap K K'' x.1 ∈ L₀)
    (trace_mem_K₀ : ∀ x : L₀, Algebra.trace K K'' x.1 ∈ K₀)
    (K₀_val_discrete : ∀ y : K₀, y.1 ≠ 0 → ∃ d : ℤ, ‖y.1‖ = Real.exp (-(d : ℝ) / (p : ℝ) ^ m₀))
    (approx_L₀_root : ∀ (z : K'') {ε : ℝ}, 0 < ε →
      ∃ (z_fin : K'') (k : ℕ), z_fin ^ (p ^ k) ∈ L₀ ∧ ‖z - z_fin‖ < ε)
    (wp_inter_L₀ : ∀ x : L₀, Section5.InWP p x.1 → ∃ z : L₀, Section5.wp p z.1 = x.1)
    -- Local-field hypotheses on the tower `K₀ ⊆ L₀`:
    (hAlgKL : Algebra K₀ L₀ :=
      (RingHom.codRestrict ((algebraMap K K'').comp K₀.subtype) L₀.toSubring map_K₀_le_L₀).toAlgebra)
    [Module.Finite K₀ L₀] [Algebra.IsSeparable K₀ L₀]
    (kL : Type u) [Field kL] [Fintype kL] [CharP kL p] [Algebra (ZMod p) kL]
    (vK_hensel :
      let vK : Valuation K₀ NNReal :=
        { toFun := fun y => ‖y.1‖₊
          map_zero' := by simp
          map_one' := by simp
          map_mul' := fun x y => by simp
          map_add_le_max' := fun x y => by
            exact_mod_cast IsUltrametricDist.norm_add_le_max x.1 y.1 }
      HenselianLocalRing (ValRing vK))
    (hkK :
      let vK : Valuation K₀ NNReal :=
        { toFun := fun y => ‖y.1‖₊
          map_zero' := by simp
          map_one' := by simp
          map_mul' := fun x y => by simp
          map_add_le_max' := fun x y => by
            exact_mod_cast IsUltrametricDist.norm_add_le_max x.1 y.1 }
      Nonempty (ResField vK ≃+* ZMod p))
    (hkL :
      let vL : Valuation L₀ NNReal :=
        { toFun := fun y => ‖y.1‖₊
          map_zero' := by simp
          map_one' := by simp
          map_mul' := fun x y => by simp
          map_add_le_max' := fun x y => by
            exact_mod_cast IsUltrametricDist.norm_add_le_max x.1 y.1 }
      Nonempty (ResField vL ≃+* kL))
    (hAlg_compat : ∀ x : K₀, (algebraMap K₀ L₀ x : K'') = algebraMap K K'' x.1)
    (htrace_eq : ∀ x : L₀, Algebra.trace K K'' x.1 = (Algebra.trace K₀ L₀ x : K)) :
    Section5.TateResidueTrace p K K'' t := by
  classical
  let vK : Valuation K₀ NNReal :=
    { toFun := fun y => ‖y.1‖₊
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun x y => by simp
      map_add_le_max' := fun x y => by
        exact_mod_cast IsUltrametricDist.norm_add_le_max x.1 y.1 }
  let vL : Valuation L₀ NNReal :=
    { toFun := fun y => ‖y.1‖₊
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun x y => by simp
      map_add_le_max' := fun x y => by
        exact_mod_cast IsUltrametricDist.norm_add_le_max x.1 y.1 }
  have hp_pos_R : (0 : ℝ) < (p : ℝ) ^ m₀ :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m₀
  have ht₀_norm : ‖(t₀ : K)‖ = Real.exp (-(1 : ℝ) / (p : ℝ) ^ m₀) := by
    have hpow_eq : ‖(t₀ : K)‖ ^ (p ^ m₀) = Real.exp (-1) := by
      rw [← norm_pow, t₀_pow, norm_t]
    have htarget_pow : (Real.exp (-(1 : ℝ) / (p : ℝ) ^ m₀)) ^ (p ^ m₀) = Real.exp (-1) := by
      rw [← Real.exp_nat_mul, Nat.cast_pow]
      congr 1; field_simp
    have hnonneg1 : 0 ≤ ‖(t₀ : K)‖ := norm_nonneg _
    have hnonneg2 : 0 ≤ Real.exp (-(1 : ℝ) / (p : ℝ) ^ m₀) := (Real.exp_pos _).le
    have hpow_ne : p ^ m₀ ≠ 0 := pow_ne_zero m₀ (Fact.out : p.Prime).ne_zero
    exact (pow_left_inj₀ hnonneg1 hnonneg2 hpow_ne).mp (hpow_eq.trans htarget_pow.symm)
  have ht₀_zpow_norm : ∀ d : ℤ, ‖((t₀ ^ d : K₀) : K)‖ = Real.exp (-(d : ℝ) / (p : ℝ) ^ m₀) := by
    intro d
    change ‖(t₀ : K) ^ d‖ = _
    rw [norm_zpow, ht₀_norm]
    cases d with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    | negSucc n =>
      rw [zpow_negSucc, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; push_cast; ring
  have ht₀_pos : 0 < vK t₀ := by
    change (0 : ℝ) < ‖(t₀ : K)‖
    rw [ht₀_norm]; exact Real.exp_pos _
  have ht₀_lt : vK t₀ < 1 := by
    change ‖(t₀ : K)‖ < (1 : ℝ)
    rw [ht₀_norm, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hp_pos_R
  have hdisc : ∀ x : K₀, x ≠ 0 → ∃ n : ℤ, vK x = vK (t₀ ^ n) := by
    intro x hx
    obtain ⟨d, hd⟩ := K₀_val_discrete x (fun h => hx (Subtype.ext h))
    refine ⟨d, ?_⟩
    apply NNReal.coe_injective
    change ‖x.1‖ = ‖((t₀ ^ d : K₀) : K)‖
    rw [hd, ht₀_zpow_norm d]
  have hext : ∀ x : K₀, vL (algebraMap K₀ L₀ x) = vK x := by
    intro x
    apply NNReal.coe_injective
    change ‖(algebraMap K₀ L₀ x : K'')‖ = ‖x.1‖
    rw [hAlg_compat x, isom_algebraMap]
  haveI : CharP K₀ p := ⟨fun n => by rw [← CharP.cast_eq_zero_iff K p n, ← Subtype.coe_inj]; simp⟩
  haveI : CharP L₀ p := ⟨fun n => by rw [← CharP.cast_eq_zero_iff K'' p n, ← Subtype.coe_inj]; simp⟩
  haveI : HenselianLocalRing (ValRing vK) := vK_hensel
  let hex := exists_localFieldResidueData_with_embed p K₀ L₀ kL vK vL t₀
    ht₀_pos ht₀_lt hdisc hext hkK hkL
  let ιK := hex.choose
  let ιL := hex.choose_spec.choose
  let resExt := hex.choose_spec.choose_spec.choose
  let hspec := hex.choose_spec.choose_spec.choose_spec
  let pairFn : (a : L₀) → ‖(a : K'')‖ ≤ 1 → (r : ℕ) → 1 ≤ r → ¬ p ∣ r → (L₀ →+ ZMod p) :=
    fun a _ r _ _ =>
      { toFun := fun x =>
          Algebra.trace (ZMod p) kL
            (resExt (x * ((r : L₀) * a ^ p * (algebraMap K₀ L₀ t₀) ^ (r - 1) *
              (1 + a ^ p * (algebraMap K₀ L₀ t₀) ^ r)⁻¹)))
        map_zero' := by simp
        map_add' := fun x y => by rw [add_mul, map_add, map_add] }
  exact
    { norm_t := norm_t
      isom_algebraMap := isom_algebraMap
      norm_trace_le := norm_trace_le
      m₀ := m₀
      K₀ := K₀
      L₀ := L₀
      t₀ := t₀
      t₀_pow := t₀_pow
      map_K₀_le_L₀ := map_K₀_le_L₀
      trace_mem_K₀ := trace_mem_K₀
      K₀_val_discrete := K₀_val_discrete
      approx_L₀_root := approx_L₀_root
      wp_inter_L₀ := wp_inter_L₀
      coeffK₀ := fun y d => (ιK y).coeff d
      coeffK₀_eq_zero_of_lt := fun y B hle d hd => by
        have hv : vK y ≤ vK (t₀ ^ B) := by
          change ‖y.1‖ ≤ ‖((t₀ ^ B : K₀) : K)‖
          rw [ht₀_zpow_norm B]; exact hle
        exact mem_shiftSubmodule_iff.mp ((hspec.2.2.1 y B).mp hv) d hd
      coeffK₀_leading_ne_zero := fun y d heq => by
        have hy_ne : y ≠ 0 := by
          intro h0; rw [h0] at heq; simp at heq
          exact (Real.exp_pos _).ne heq
        have hv : vK y = vK (t₀ ^ d) := by
          apply NNReal.coe_injective
          change ‖y.1‖ = ‖((t₀ ^ d : K₀) : K)‖
          rw [heq, ht₀_zpow_norm d]
        have hord := hspec.2.2.2.1 y d hy_ne hv
        have hι_ne : ιK y ≠ 0 := (map_ne_zero ιK).mpr hy_ne
        have hord' : (ιK y).order = d :=
          WithTop.coe_injective ((HahnSeries.order_eq_orderTop_of_ne_zero hι_ne).trans hord)
        rw [← hord', ← HahnSeries.leadingCoeff_eq]
        exact HahnSeries.leadingCoeff_ne_zero.mpr hι_ne
      coeffK₀_mul_t₀_zpow := fun y s d => by
        rw [map_mul, map_zpow₀, hspec.1]
        have hs_eq : (single 1 (1 : ZMod p) : LaurentSeries (ZMod p)) ^ s = single s 1 := by
          cases s with
          | ofNat n => simp [HahnSeries.single_pow]
          | negSucc n =>
            rw [zpow_negSucc, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
            apply inv_eq_of_mul_eq_one_left
            rw [HahnSeries.single_mul_single, one_mul,
              show Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 by omega]; rfl
        rw [hs_eq, HahnSeries.coeff_single_mul, one_mul]
      pair := pairFn
      pair_wp := fun a ha r hr hnd z => by
        have hva : vL a ≤ 1 := by change ‖a.1‖ ≤ (1 : ℝ); exact ha
        exact hspec.2.2.2.2.2.2.1 a r hva hr hnd z
      pair_tate_R6 := fun a ha r hr _ x B N hB hN => by
        -- Purely algebraic finite geometric-series expansion of `(1 + a^p * t₀^r)⁻¹`!
        set tL : L₀ := algebraMap K₀ L₀ t₀
        set u : L₀ := a ^ p * tL ^ r
        have hv_tL : ‖(tL : K'')‖ = Real.exp (-(1 : ℝ) / (p : ℝ) ^ m₀) := by
          rw [hAlg_compat t₀, isom_algebraMap, ht₀_norm]
        have hv_u_le : ‖(u : K'')‖ ≤ Real.exp (-(1 : ℝ) / (p : ℝ) ^ m₀) := by
          change ‖a.1 ^ p * (tL : K'') ^ r‖ ≤ _
          rw [norm_mul, norm_pow, norm_pow, hv_tL, ← Real.exp_nat_mul]
          have ha_pow : ‖a.1‖ ^ p ≤ 1 := pow_le_one₀ (norm_nonneg _) ha
          have hr_exp : Real.exp ((r : ℝ) * (-(1 : ℝ) / (p : ℝ) ^ m₀)) ≤
              Real.exp (-(1 : ℝ) / (p : ℝ) ^ m₀) := by
            apply Real.exp_le_exp.mpr
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            have hneg : -(1 : ℝ) / (p : ℝ) ^ m₀ ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by norm_num) hp_pos_R.le
            nlinarith
          calc ‖a.1‖ ^ p * Real.exp ((r : ℝ) * (-(1 : ℝ) / (p : ℝ) ^ m₀))
              ≤ 1 * Real.exp (-(1 : ℝ) / (p : ℝ) ^ m₀) :=
                mul_le_mul ha_pow hr_exp (Real.exp_pos _).le zero_le_one
            _ = Real.exp (-(1 : ℝ) / (p : ℝ) ^ m₀) := one_mul _
        have hv_u_lt1 : ‖(u : K'')‖ < 1 :=
          hv_u_le.trans_lt (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hp_pos_R))
        have h1pu_norm : ‖((1 + u : L₀) : K'')‖ = 1 := by
          change ‖(1 : K'') + (u : K'')‖ = 1
          have hlt : ‖(u : K'')‖ < ‖(1 : K'')‖ := by simpa using hv_u_lt1
          rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt), norm_one,
            max_eq_left hv_u_lt1.le]
        have h1pu_ne : (1 + u : L₀) ≠ 0 := by
          intro h0; have := congrArg (fun z : L₀ => ‖z.1‖) h0
          rw [h1pu_norm] at this; simp at this
        -- Choose `M ≥ N` large enough so the remainder term lies in `ValRing vL`.
        have hex_M : ∃ M : ℕ, N ≤ M ∧
            vL (x * ((r : L₀) * a ^ p * tL ^ (r - 1)) * (-u) ^ M * (1 + u)⁻¹) ≤ 1 := by
          set C : ℝ := ‖(x * ((r : L₀) * a ^ p * tL ^ (r - 1)) * (1 + u)⁻¹ : L₀).1‖
          obtain ⟨K_nat, hK_nat⟩ := exists_nat_gt (Real.log (max C 1) * (p : ℝ) ^ m₀)
          refine ⟨max N K_nat, le_max_left _ _, ?_⟩
          change ‖(x * ((r : L₀) * a ^ p * tL ^ (r - 1)) * (-u) ^ max N K_nat * (1 + u)⁻¹ : L₀).1‖ ≤ 1
          have hrearr :
              ((x * ((r : L₀) * a ^ p * tL ^ (r - 1)) * (-u) ^ max N K_nat * (1 + u)⁻¹ : L₀).1) =
              ((x * ((r : L₀) * a ^ p * tL ^ (r - 1)) * (1 + u)⁻¹ : L₀).1) * (-(u : K'')) ^ max N K_nat := by
            push_cast; ring
          rw [hrearr, norm_mul, norm_pow, norm_neg]
          have hC_le : C ≤ max C 1 := le_max_left _ _
          have huM_le : ‖(u : K'')‖ ^ max N K_nat ≤
              Real.exp (-((max N K_nat : ℕ) : ℝ) / (p : ℝ) ^ m₀) := by
            calc ‖(u : K'')‖ ^ max N K_nat
                ≤ (Real.exp (-(1 : ℝ) / (p : ℝ) ^ m₀)) ^ max N K_nat :=
                  pow_le_pow_left₀ (norm_nonneg _) hv_u_le _
              _ = Real.exp (-((max N K_nat : ℕ) : ℝ) / (p : ℝ) ^ m₀) := by
                  rw [← Real.exp_nat_mul]; congr 1; ring
          have hexp_le : max C 1 * Real.exp (-((max N K_nat : ℕ) : ℝ) / (p : ℝ) ^ m₀) ≤ 1 := by
            have hpos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
            rw [← Real.exp_log hpos, ← Real.exp_add, Real.exp_le_one_iff]
            have hMK : (K_nat : ℝ) ≤ (max N K_nat : ℕ) := by exact_mod_cast le_max_right N K_nat
            have h1 : Real.log (max C 1) * (p : ℝ) ^ m₀ < ((max N K_nat : ℕ) : ℝ) :=
              lt_of_lt_of_le hK_nat hMK
            have h2 : Real.log (max C 1) < ((max N K_nat : ℕ) : ℝ) / (p : ℝ) ^ m₀ :=
              (lt_div_iff₀ hp_pos_R).mpr h1
            rw [neg_div]; linarith
          exact (mul_le_mul hC_le huM_le (pow_nonneg (norm_nonneg _) _)
            (le_trans zero_le_one (le_max_right _ _))).trans hexp_le
        obtain ⟨M, hNM, hrem_val⟩ := hex_M
        have hgeom : (1 + u)⁻¹ = (∑ j ∈ Finset.range M, (-u) ^ j) + (-u) ^ M * (1 + u)⁻¹ := by
          apply mul_left_cancel₀ h1pu_ne
          rw [mul_inv_cancel₀ h1pu_ne, mul_add, ← mul_assoc, mul_comm (1 + u) ((-u) ^ M),
            mul_assoc, mul_inv_cancel₀ h1pu_ne, mul_one]
          have h1 : (1 + u) * ∑ j ∈ Finset.range M, (-u) ^ j = 1 - (-u) ^ M := by
            rw [mul_comm]
            have := geom_sum_mul_neg (-u) M
            simpa [sub_neg_eq_add, add_comm] using this
          rw [h1, sub_add_cancel]
        change Algebra.trace (ZMod p) kL (resExt (x * ((r : L₀) * a ^ p * tL ^ (r - 1) * (1 + u)⁻¹))) = _
        have hdecomp :
            x * ((r : L₀) * a ^ p * tL ^ (r - 1) * (1 + u)⁻¹) =
            (∑ m ∈ Finset.Icc 1 M,
              ((r : L₀) * (-1 : L₀) ^ (m - 1)) * (x * a ^ (p * m)) * tL ^ (m * r - 1)) +
            x * ((r : L₀) * a ^ p * tL ^ (r - 1)) * (-u) ^ M * (1 + u)⁻¹ := by
          conv_lhs => rw [hgeom, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · intro j₁ _ j₂ _ h; omega
            · intro m hm; rw [Finset.mem_Icc] at hm
              exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro j _
              have hsub1 : j + 1 - 1 = j := by omega
              have hpm : p * (j + 1) = p + p * j := by ring
              have hmr : (j + 1) * r - 1 = (r - 1) + r * j := by
                have : (j + 1) * r = r + r * j := by ring
                omega
              apply Subtype.ext
              rw [hsub1, hpm, hmr]
              push_cast [u]
              rw [pow_add, pow_add, neg_eq_neg_one_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
              ring
          · ring
        rw [hdecomp, map_add, map_add, hspec.2.2.2.2.1 _ hrem_val, map_zero, add_zero,
          map_sum, map_sum]
        have hterm_eq : ∀ m ∈ Finset.Icc 1 M,
            Algebra.trace (ZMod p) kL
              (resExt (((r : L₀) * (-1 : L₀) ^ (m - 1)) * (x * a ^ (p * m)) * tL ^ (m * r - 1))) =
            (r : ZMod p) * (-1 : ZMod p) ^ (m - 1) *
              (ιK ⟨Algebra.trace K K'' (x.1 * a.1 ^ (p * m)),
                trace_mem_K₀ ⟨x.1 * a.1 ^ (p * m), L₀.mul_mem x.2 (L₀.pow_mem a.2 _)⟩⟩).coeff
                (-((m : ℤ) * (r : ℤ))) := by
          intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          rw [hspec.2.2.2.2.2.1]
          have hscalar :
              ((r : L₀) * (-1 : L₀) ^ (m - 1)) * (x * a ^ (p * m)) * tL ^ (m * r - 1) =
              algebraMap K₀ L₀ (((r : K₀) * (-1 : K₀) ^ (m - 1)) * t₀ ^ (m * r - 1)) *
                (x * a ^ (p * m)) := by
            simp only [tL, map_mul, map_pow, map_neg, map_one, map_natCast]; ring
          have htr_sub : Algebra.trace K₀ L₀ (x * a ^ (p * m)) =
              ⟨Algebra.trace K K'' (x.1 * a.1 ^ (p * m)),
                trace_mem_K₀ ⟨x.1 * a.1 ^ (p * m), L₀.mul_mem x.2 (L₀.pow_mem a.2 _)⟩⟩ := by
            apply Subtype.ext
            exact (htrace_eq (x * a ^ (p * m))).symm
          have htr_pull : Algebra.trace K₀ L₀
                (((r : L₀) * (-1 : L₀) ^ (m - 1)) * (x * a ^ (p * m)) * tL ^ (m * r - 1)) =
              (((r : K₀) * (-1 : K₀) ^ (m - 1)) * t₀ ^ (m * r - 1)) *
                Algebra.trace K₀ L₀ (x * a ^ (p * m)) := by
            rw [hscalar, ← Algebra.smul_def, map_smul, smul_eq_mul]
          rw [htr_pull, htr_sub]
          have hιK_arg :
              ιK ((((r : K₀) * (-1 : K₀) ^ (m - 1)) * t₀ ^ (m * r - 1)) *
                ⟨Algebra.trace K K'' (x.1 * a.1 ^ (p * m)),
                  trace_mem_K₀ ⟨x.1 * a.1 ^ (p * m), L₀.mul_mem x.2 (L₀.pow_mem a.2 _)⟩⟩) =
              ((r : LaurentSeries (ZMod p)) * (-1 : LaurentSeries (ZMod p)) ^ (m - 1) *
                (single 1 (1 : ZMod p)) ^ (m * r - 1)) *
              ιK ⟨Algebra.trace K K'' (x.1 * a.1 ^ (p * m)),
                trace_mem_K₀ ⟨x.1 * a.1 ^ (p * m), L₀.mul_mem x.2 (L₀.pow_mem a.2 _)⟩⟩ := by
            rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_pow, hspec.1]
          rw [hιK_arg, laurentResidue_apply, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
          have hcast_zmod : (r : LaurentSeries (ZMod p)) * (-1 : LaurentSeries (ZMod p)) ^ (m - 1) =
              single 0 ((r : ZMod p) * (-1 : ZMod p) ^ (m - 1)) := by
            have hnat_single : ∀ k : ℕ, (k : LaurentSeries (ZMod p)) = single 0 (k : ZMod p) := by
              intro k
              induction k with
              | zero => simp
              | succ k ih =>
                rw [Nat.cast_succ, Nat.cast_succ, ih,
                  show (1 : LaurentSeries (ZMod p)) = single 0 1 from rfl,
                  ← HahnSeries.single_add]
            have hneg_single : (-1 : LaurentSeries (ZMod p)) = single 0 (-1 : ZMod p) := by
              ext j; simp [HahnSeries.coeff_one]
            rw [hnat_single r, hneg_single,
              HahnSeries.single_pow, nsmul_eq_mul, mul_zero, HahnSeries.single_mul_single, zero_add]
          rw [hcast_zmod, mul_assoc, ← mul_assoc (single 0 _), HahnSeries.single_mul_single,
            zero_add, mul_one, HahnSeries.coeff_single_mul]
          have hidx : (-1 : ℤ) - ((m * r - 1 : ℕ) : ℤ) = -((m : ℤ) * (r : ℤ)) := by
            have hmr1 : 1 ≤ m * r := Nat.mul_pos hm1 hr
            omega
          rw [hidx]
        rw [Finset.sum_congr rfl hterm_eq, Finset.mul_sum]
        simp_rw [← mul_assoc]
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hNM) fun m hm hnot => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_gt : N < m := by
          rw [Finset.mem_Icc] at hnot; omega
        have hBm : B < (m : ℤ) * (r : ℤ) := hN m hm_gt
        have htr_le : ‖Algebra.trace K K'' (x.1 * a.1 ^ (p * m))‖ ≤
            Real.exp (-((-B : ℤ) : ℝ) / (p : ℝ) ^ m₀) := by
          simpa using hB m hm1
        have hv_le : vK ⟨Algebra.trace K K'' (x.1 * a.1 ^ (p * m)),
            trace_mem_K₀ ⟨x.1 * a.1 ^ (p * m), L₀.mul_mem x.2 (L₀.pow_mem a.2 _)⟩⟩ ≤
            vK (t₀ ^ (-B)) := by
          change ‖Algebra.trace K K'' (x.1 * a.1 ^ (p * m))‖ ≤ ‖((t₀ ^ (-B) : K₀) : K)‖
          rw [ht₀_zpow_norm (-B)]; exact htr_le
        have hcz : (ιK ⟨Algebra.trace K K'' (x.1 * a.1 ^ (p * m)),
            trace_mem_K₀ ⟨x.1 * a.1 ^ (p * m), L₀.mul_mem x.2 (L₀.pow_mem a.2 _)⟩⟩).coeff
            (-((m : ℤ) * (r : ℤ))) = 0 :=
          mem_shiftSubmodule_iff.mp ((hspec.2.2.1 _ (-B)).mp hv_le) _ (by omega)
        rw [hcz, mul_zero] }

end DVRToLaurentAndInstances

end MVLean.Research.PerfectHullMonograph.ExternalLit.TateResidue
