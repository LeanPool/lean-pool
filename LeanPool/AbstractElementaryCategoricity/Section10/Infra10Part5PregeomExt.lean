/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
Extensivity for `cl_M`: every `F ⊆ P(M)` satisfies `F ⊆ cl_M(F)`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private theorem finiteIndependent_singleton {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (hM : K.Mem M)
    {x : M.carrier} (hx : InPointSet D M incl x) : FiniteIndependent D M incl [x] := by
  refine ⟨List.nodup_singleton x, fun a ha => by simp at ha; simpa [ha] using hx, ?_⟩
  intro N f g ys hN hf hg _ hcomp hys
  have hlen : ys.length = 1 := by simpa using congrArg List.length hys
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hb : g b = x := by simpa using hys
  obtain ⟨N0, f0, g0, b0, hN0, hf0, hg0, _, hcomp0, hb0, hr0⟩ := hx
  have hreal : D.realizes M incl x := by
    have hiff := hD.map_strong N0 M f0 g0 [b0] hN0 hM hf0 hg0
    have hleft : D.productCopies N0 f0 [b0] := (D.singleton N0 f0 b0).mpr hr0
    have hright : D.productCopies M (g0.comp f0) [g0 b0] := hiff.mp hleft
    simpa [hcomp0, hb0, D.singleton] using hright
  have hiff := hD.map_strong N M f g [b] hN hM hf hg
  have hright : D.productCopies M (g.comp f) [g b] := by
    simpa [hcomp, hb, D.singleton] using hreal
  exact hiff.mpr hright

theorem infra_10_5_pregeom_ext (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (_hstrong : K.Strong incl) (_hcard : D.lam0 ≤ Model.card M) :
    ∀ F : Set M.carrier, F ⊆ {x | InPointSet D M incl x} → F ⊆ pointClosure D M incl F := by
  intro F hFP x hxF
  have hxP : InPointSet D M incl x := hFP hxF
  have hI : FiniteIndependent D M incl [x] :=
    finiteIndependent_singleton D hD M incl hM hxP
  have hS : pointIndep D M incl ({x} : Set M.carrier) :=
    ⟨[x], hI, fun z => by simp [Set.mem_singleton_iff]⟩
  have hnot : ¬ IndependentlyExtends (pointIndep D M incl) x ({x} : Set M.carrier) := by
    intro hext
    exact hext.1 (Set.mem_singleton x)
  have hmax : MaximallyIndependent (pointIndep D M incl) ({x} : Set M.carrier) {x} := by
    refine ⟨subset_rfl, hS, ?_⟩
    intro y hy hext
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    exact hext.1 (hyx ▸ Set.mem_singleton x)
  have hcl : InClosure (pointIndep D M incl) F x :=
    ⟨{x}, Set.singleton_subset_iff.mpr hxF, Set.finite_singleton x, ⟨{x}, hmax, hnot⟩⟩
  simpa [pointClosure] using And.intro hxP hcl

end
end AEC
