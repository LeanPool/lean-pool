/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeCoordinateRectangle
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.List.OfFn

/-! # True operator-norm native Taylor jets from actual coordinate words -/
@[expose] public section
noncomputable section

open Filter Set

namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Ordered finite table of the consecutive mixed native coordinate words. -/
def nativeGraphCoordinateWordSeries (Q : List NativeGraphParams → NativeGraphParams → F)
    (θ : NativeGraphParams) : FormalMultilinearSeries ℝ NativeGraphParams F :=
  fun n ↦ nativeGraphAssemble n (fun a ↦ Q (List.ofFn (fun j ↦ nativeGraphBasis (a j))) θ)

/-- The native Taylor series has the original empty-word representative
as its zeroth coefficient. -/
theorem nativeGraphCoordinateWordSeries_zero (Q : List NativeGraphParams → NativeGraphParams → F)
    (θ : NativeGraphParams) : (nativeGraphCoordinateWordSeries Q θ 0).curry0 = Q [] θ := by
  let a : Fin 0 → Fin 3 := fun i ↦ Fin.elim0 i
  rw [ContinuousMultilinearMap.curry0_apply]
  have h0 : (0 : Fin 0 → NativeGraphParams) = fun j ↦ nativeGraphBasis (a j) := by
    funext j
    exact Fin.elim0 j
  rw [h0]
  unfold nativeGraphCoordinateWordSeries
  rw [nativeGraphAssemble_basis,List.ofFn_zero]

/-- The checked coordinate mean-value estimate promotes jointly continuous
word coefficients with exact coordinate line derivatives to a genuine
joint Fréchet Taylor family on the physical rectangle. -/
theorem hasFTaylorSeriesUpToOn_nativeGraphCoordinateWords {lo hi : NativeGraphParams}
    (Q : List NativeGraphParams → NativeGraphParams → F) (N : ℕ)
    (hQ : ∀ w, ContinuousOn (Q w) (nativeGraphRectangle lo hi))
    (haxis : ∀ (w : List NativeGraphParams) (i : Fin 3) (z : NativeGraphParams) (q : Set ℝ),
      Convex ℝ q → (∀ t ∈ q, z + t • nativeGraphBasis i ∈ nativeGraphRectangle lo hi) →
      ∀ t ∈ q, HasDerivWithinAt (fun u : ℝ ↦ Q w (z+u • nativeGraphBasis i))
        (Q (nativeGraphBasis i::w) (z+t • nativeGraphBasis i)) q t) :
    HasFTaylorSeriesUpToOn (N : ℕ) (Q []) (nativeGraphCoordinateWordSeries Q)
      (nativeGraphRectangle lo hi) := by
  let s := nativeGraphRectangle lo hi
  let p := nativeGraphCoordinateWordSeries Q
  have hp (n : ℕ) : ContinuousOn (fun θ ↦ p θ n) s :=
    continuousOn_nativeGraphAssemble _ (fun a ↦ hQ (List.ofFn (fun j ↦ nativeGraphBasis (a j))))
  refine ⟨fun θ _ ↦ nativeGraphCoordinateWordSeries_zero Q θ,?_,fun n _ ↦ hp n⟩
  intro n _ x hx
  apply hasFDerivWithinAt_nativeGraphRectangle hx
  · exact ((continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n+1) ↦ NativeGraphParams) F).continuous.comp_continuousOn (hp (n+1))) x hx
  · intro i z q hq hLine t ht
    let X (v : ℝ) := z+v • nativeGraphBasis i
    let A (θ : NativeGraphParams) (a : Fin n → Fin 3) :=
      Q (List.ofFn (fun j ↦ nativeGraphBasis (a j))) θ
    let B (θ : NativeGraphParams) (a : Fin n → Fin 3) :=
      Q (nativeGraphBasis i::List.ofFn (fun j ↦ nativeGraphBasis (a j))) θ
    have hTab : HasDerivWithinAt (fun v : ℝ ↦ A (X v)) (B (X t)) q t :=
      hasDerivWithinAt_pi.2 (fun a ↦ haxis _ i z q hq hLine t ht)
    have hL := (nativeGraphAssemble n).hasFDerivAt.comp_hasDerivWithinAt t hTab
    change HasDerivWithinAt (fun v : ℝ ↦ nativeGraphAssemble n (A (X v)))
      ((p (X t) (n+1)).curryLeft (nativeGraphBasis i)) q t
    change HasDerivWithinAt (fun v : ℝ ↦ nativeGraphAssemble n (A (X v)))
      (nativeGraphAssemble n (B (X t))) q t at hL
    rw [show p (X t) (n+1) = nativeGraphAssemble (n+1)
      (fun a ↦ Q (List.ofFn (fun j ↦ nativeGraphBasis (a j))) (X t)) by rfl,
      nativeGraphAssemble_curry_basis]
    simpa only [B,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ] using hL

end C173.Call47
