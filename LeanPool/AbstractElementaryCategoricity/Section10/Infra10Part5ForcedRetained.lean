/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5OmitUnion

/-!
If `x` independently extends a finite independent list `xs` and every point of a finite
`G ⊆ P(M)` is forced by `xs`, the avoiding model of `xs` can be chosen to retain `G` and
still omit `x`. Thus `G` does not force `x`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private theorem forces_mono {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    {F G : Set M.carrier} {x : M.carrier} (hFG : F ⊆ G)
    (h : Forces D M incl F x) : Forces D M incl G x := by
  intro N g f0 b hN hg hf0 hcardN hcomp hb hcov W f Dmod d0 dW hW hDm hf hdW hcardW hcardD
    hface hhit
  exact h N g f0 b hN hg hf0 hcardN hcomp hb (fun a ha => hcov a (hFG ha))
    W f Dmod d0 dW hW hDm hf hdW hcardW hcardD hface
    (fun a ha c hc => hhit a (hFG ha) c hc)

theorem infra_10_5_forced_retained (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0)
    (xs : List M.carrier) (x : M.carrier) (hI : FiniteIndependent D M incl xs)
    (hx : InPointSet D M incl x)
    (hindep : IndependentlyExtends (pointIndep D M incl) x {y | y ∈ xs})
    (G : Set M.carrier) (hG : G.Finite) (hGP : G ⊆ {z | InPointSet D M incl z})
    (hxG : x ∉ G) (hfor : ∀ y ∈ G, Forces D M incl {y | y ∈ xs} y) :
    ¬ Forces D M incl G x := by
  intro hFor
  exact infra_10_5_omit_union K D hD M incl hM hstrong hcard hls0 xs x hI hx hindep G hG hGP hxG
    hfor
    (forces_mono D M incl Set.subset_union_left hFor)

end
end AEC
