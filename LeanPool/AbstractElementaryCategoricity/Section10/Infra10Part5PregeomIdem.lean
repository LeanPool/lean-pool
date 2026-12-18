/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Forces
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part4OmitToIndep
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5OmitUnion
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5PregeomExt

/-!
Idempotence for `cl_M`: `cl_M(cl_M(F)) ⊆ cl_M(F)` whenever `F ⊆ P(M)`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private theorem closure_mono {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    {A B : Set M.carrier} (hAB : A ⊆ B) :
    pointClosure D M incl A ⊆ pointClosure D M incl B := by
  intro x hx
  have hx' : InPointSet D M incl x ∧ InClosure (pointIndep D M incl) A x := by
    simpa [pointClosure] using hx
  simpa [pointClosure] using And.intro hx'.1 (InClosure.mono hAB hx'.2)

private theorem forces_mono {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    {F G : Set M.carrier} {x : M.carrier} (hFG : F ⊆ G)
    (h : Forces D M incl F x) : Forces D M incl G x := by
  intro N g f0 b hN hg hf0 hcardN hcomp hb hcov W f Dmod d0 dW hW hDm hf hdW hcardW hcardD
    hface hhit
  exact h N g f0 b hN hg hf0 hcardN hcomp hb (fun a ha => hcov a (hFG ha))
    W f Dmod d0 dW hW hDm hf hdW hcardW hcardD hface
    (fun a ha c hc => hhit a (hFG ha) c hc)

private theorem closure_iff_forces (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    ∀ F : Set M.carrier, F.Finite → F ⊆ {x | InPointSet D M incl x} →
      ∀ x, x ∈ {x | InPointSet D M incl x} →
        (x ∈ pointClosure D M incl F ↔ Forces D M incl F x) := by
  simpa using infra_10_5_forces K D hD M incl hM hstrong hcard hls0

private theorem point_extends_empty {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (hM : K.Mem M)
    {x : M.carrier} (hx : InPointSet D M incl x) :
    IndependentlyExtends (pointIndep D M incl) x (∅ : Set M.carrier) := by
  refine ⟨by simp, ?_⟩
  refine ⟨[x], finiteIndependent_singleton D hD M incl hM hx, ?_⟩
  intro z
  simp [Set.mem_singleton_iff]

private theorem point_not_closure_empty {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (hM : K.Mem M)
    {x : M.carrier} (hx : InPointSet D M incl x) :
    x ∉ pointClosure D M incl (∅ : Set M.carrier) := by
  intro hxcl
  have hx' : InPointSet D M incl x ∧ InClosure (pointIndep D M incl) (∅ : Set M.carrier) x := by
    simpa [pointClosure] using hxcl
  obtain ⟨F, hFsub, _, hInf⟩ := hx'.2
  have hF0 : F = ∅ := Set.subset_empty_iff.mp hFsub
  obtain ⟨S, hmax, hnot⟩ := hInf
  have hS0 : S = ∅ := Set.subset_empty_iff.mp (hF0 ▸ hmax.1)
  exact hnot (by simpa [hS0] using point_extends_empty D hD M incl hM hx)

theorem infra_10_5_pregeom_idem (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    ∀ F : Set M.carrier, F ⊆ {x | InPointSet D M incl x} →
      pointClosure D M incl (pointClosure D M incl F) ⊆ pointClosure D M incl F := by
  intro F hFP x hx
  have hxpair : InPointSet D M incl x ∧
      InClosure (pointIndep D M incl) (pointClosure D M incl F) x := by
    simpa [pointClosure] using hx
  obtain ⟨H, hHF, hHfin, hHinf⟩ := hxpair.2
  by_cases hxH : x ∈ H
  · exact hHF hxH
  by_cases hH0 : H = ∅
  · have hx0 : x ∈ pointClosure D M incl (∅ : Set M.carrier) := by simpa [hH0] using
      (by simpa [pointClosure] using And.intro hxpair.1 ⟨H, subset_rfl, hHfin, hHinf⟩ :
        x ∈ pointClosure D M incl H)
    exact absurd hx0 (point_not_closure_empty D hD M incl hM hxpair.1)
  classical
  let s := hHfin.toFinset
  have hs : (s : Set M.carrier) = H := hHfin.coe_toFinset
  have hwit : ∀ y ∈ s, ∃ Fy : Set M.carrier, Fy ⊆ F ∧ Fy.Finite ∧
      y ∈ pointClosure D M incl Fy := by
    intro y hy
    have hyF : y ∈ pointClosure D M incl F := hHF (hs ▸ Finset.mem_coe.mpr hy)
    have hypair : InPointSet D M incl y ∧ InClosure (pointIndep D M incl) F y := by
      simpa [pointClosure] using hyF
    obtain ⟨Fy, hsub, hfin, hinf⟩ := hypair.2
    refine ⟨Fy, hsub, hfin, ?_⟩
    simpa [pointClosure] using And.intro hypair.1 ⟨Fy, subset_rfl, hfin, hinf⟩
  have hch : ∀ y : s, ∃ Fy : Set M.carrier, Fy ⊆ F ∧ Fy.Finite ∧
      (y : M.carrier) ∈ pointClosure D M incl Fy := fun y => hwit y y.2
  choose Fy hsub hfin hmem using hch
  let U : Set M.carrier := ⋃ y : s, Fy y
  have hUF : U ⊆ F := by
    intro z hz
    simp only [U, Set.mem_iUnion] at hz
    obtain ⟨y, hz⟩ := hz
    exact hsub y hz
  have hUfin : U.Finite := Set.finite_iUnion (fun y => hfin y)
  have hUP : U ⊆ {z | InPointSet D M incl z} := hUF.trans hFP
  have hHP : H ⊆ {z | InPointSet D M incl z} := by
    intro y hy
    have : InPointSet D M incl y ∧ InClosure (pointIndep D M incl) F y := by
      simpa [pointClosure] using hHF hy
    exact this.1
  have hHu : ∀ y ∈ H, y ∈ pointClosure D M incl U := by
    intro y hy
    have hy' : y ∈ (s : Set M.carrier) := by simpa [hs] using hy
    let yt : s := ⟨y, Finset.mem_coe.mp hy'⟩
    have hFy : Fy yt ⊆ U := by
      intro z hz
      simp only [U, Set.mem_iUnion]
      exact ⟨yt, hz⟩
    exact closure_mono D M incl hFy (hmem yt)
  have hxclH : x ∈ pointClosure D M incl H := by
    simpa [pointClosure] using And.intro hxpair.1 ⟨H, subset_rfl, hHfin, hHinf⟩
  have hForH : Forces D M incl H x :=
    (closure_iff_forces K D hD M incl hM hstrong hcard hls0 H hHfin hHP x hxpair.1).mp hxclH
  obtain ⟨S, hmax⟩ := exists_maximal_independent D M incl U hUfin
  have hSne : S ≠ ∅ := by
    intro hS0
    have hU0 : U = ∅ := by
      ext z
      constructor
      · intro hz
        exact False.elim ((hmax.2.2 z hz)
          (by simpa [hS0] using point_extends_empty D hD M incl hM (hUP hz)))
      · intro hz
        simp at hz
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hH0
    have hy0 : y ∈ pointClosure D M incl (∅ : Set M.carrier) := by
      simpa [hU0] using hHu y hy
    have hyP : InPointSet D M incl y := hHP hy
    exact point_not_closure_empty D hD M incl hM hyP hy0
  obtain ⟨ys, hI, hys⟩ := hmax.2.1
  have hSeq : S = {y | y ∈ ys} := by
    ext z
    change z ∈ S ↔ z ∈ ys
    exact hys z
  have hfor : ∀ y ∈ H, Forces D M incl {z | z ∈ ys} y := by
    intro y hy
    have hyP : InPointSet D M incl y := hHP hy
    have hyU : y ∈ pointClosure D M incl U := hHu y hy
    have hForU : Forces D M incl U y :=
      (closure_iff_forces K D hD M incl hM hstrong hcard hls0 U hUfin hUP y hyP).mp hyU
    have hnot : ¬ IndependentlyExtends (pointIndep D M incl) y S := by
      by_cases hyUm : y ∈ U
      · exact hmax.2.2 y hyUm
      · exact infra_10_5_maximal_extend K D hD M incl hM hstrong hcard hls0 U hUfin hUP y hyP
          hForU S hmax hyUm hSne
    have hnot' : ¬ IndependentlyExtends (pointIndep D M incl) y {z | z ∈ ys} := by
      simpa [hSeq] using hnot
    exact Classical.not_not.mp
      ((infra_10_4_omit_to_indep K D hD M incl hM hstrong hcard ys y hI hyP).mt hnot')
  have hnotx : ¬ IndependentlyExtends (pointIndep D M incl) x S := by
    intro hext
    have hindep : IndependentlyExtends (pointIndep D M incl) x {y | y ∈ ys} := by
      simpa [hSeq] using hext
    have hnotFor : ¬ Forces D M incl (H ∪ {y | y ∈ ys}) x :=
      infra_10_5_omit_union K D hD M incl hM hstrong hcard hls0 ys x hI hxpair.1 hindep H hHfin hHP
        hxH hfor
    exact hnotFor (forces_mono D M incl Set.subset_union_left hForH)
  have hxU : x ∈ pointClosure D M incl U := by
    simpa [pointClosure] using And.intro hxpair.1
      ⟨U, subset_rfl, hUfin, ⟨S, hmax, hnotx⟩⟩
  exact closure_mono D M incl hUF hxU

end
end AEC
