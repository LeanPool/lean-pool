/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part4OmitToIndep
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5ForcedRetained

/-!
Choose a maximal independent subset S of a finite F. Every y ∈ F \ S fails to independently extend
S, so Lemma 10.4 says that every model containing S in the actual configuration must contain all of
F. If x independently extends S, the avoiding dominated model from Lemma 10.4 can be adjoined while
retaining F, x.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- If `F` forces `x` and `S` is a nonempty maximal independent subset of `F`,
then `x` does not independently extend `S`. The omitting model of `S` supplied
by Lemma 10.4 retains every point of `F` and still omits `x`. -/
theorem infra_10_5_maximal_extend (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0)
    (F : Set M.carrier) (hFin : F.Finite) (hFP : F ⊆ {x | InPointSet D M incl x})
    (x : M.carrier) (hx : InPointSet D M incl x) (hFor : Forces D M incl F x)
    (S : Set M.carrier) (hmax : MaximallyIndependent (pointIndep D M incl) F S)
    (hxF : x ∉ F) (_hS : S ≠ ∅) :
    ¬ IndependentlyExtends (pointIndep D M incl) x S := by
  intro hext
  obtain ⟨ys, hI, hys⟩ := hmax.2.1
  have hSeq : S = {y | y ∈ ys} := by
    ext z
    change z ∈ S ↔ z ∈ ys
    exact hys z
  have hfor : ∀ y ∈ F, Forces D M incl {z | z ∈ ys} y := by
    intro y hy
    have hyP : InPointSet D M incl y := hFP hy
    have hnot : ¬ IndependentlyExtends (pointIndep D M incl) y {z | z ∈ ys} := by
      simpa [hSeq] using hmax.2.2 y hy
    exact Classical.not_not.mp
      ((infra_10_4_omit_to_indep K D hD M incl hM hstrong hcard ys y hI hyP).mt hnot)
  have hindep : IndependentlyExtends (pointIndep D M incl) x {y | y ∈ ys} := by
    simpa [hSeq] using hext
  exact infra_10_5_forced_retained K D hD M incl hM hstrong hcard hls0 ys x hI hx
    hindep F hFin hFP hxF hfor hFor

end
end AEC
