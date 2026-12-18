/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5PregeomExt
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5ExchFinite

/-!
Exchange for `cl_M`: if `x ∈ cl_M(F ∪ {y})` and `x ∉ cl_M(F)`, then `y ∈ cl_M(F ∪ {x})`.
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
  intro z hz
  have hz' : InPointSet D M incl z ∧ InClosure (pointIndep D M incl) A z := by
    simpa [pointClosure] using hz
  simpa [pointClosure] using And.intro hz'.1 (InClosure.mono hAB hz'.2)

private theorem mem_closure {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    {A : Set M.carrier} {z : M.carrier} (hz : z ∈ pointClosure D M incl A) :
    InPointSet D M incl z ∧ InClosure (pointIndep D M incl) A z := by
  simpa [pointClosure] using hz

private theorem in_closure_of_finite {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    {A : Set M.carrier} {z : M.carrier} (hz : InPointSet D M incl z)
    {H : Set M.carrier} (hH : H ⊆ A) (hfin : H.Finite)
    (hInf : InFiniteClosure (pointIndep D M incl) H z) :
    z ∈ pointClosure D M incl A := by
  simpa [pointClosure] using And.intro hz ⟨H, hH, hfin, hInf⟩

theorem infra_10_5_pregeom_exch (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    ∀ (F : Set M.carrier) (x y : M.carrier), F ⊆ {z | InPointSet D M incl z} →
      x ∈ pointClosure D M incl (insert y F) → x ∉ pointClosure D M incl F →
      y ∈ pointClosure D M incl (insert x F) := by
  intro F x y hFP hx hnot
  have hxP : InPointSet D M incl x := (mem_closure D M incl hx).1
  by_cases hxy : x = y
  · subst hxy
    have hins : insert x F ⊆ {z | InPointSet D M incl z} := by
      intro z hz
      simp only [Set.mem_insert_iff] at hz
      rcases hz with rfl | hz
      · exact hxP
      · exact hFP hz
    exact infra_10_5_pregeom_ext K D hD M incl hM hstrong hcard (insert x F) hins
      (Set.mem_insert x F)
  by_cases hyF : y ∈ F
  · have heq : insert y F = F := by
      ext z
      constructor
      · intro hz
        simp only [Set.mem_insert_iff] at hz
        rcases hz with rfl | hz
        · exact hyF
        · exact hz
      · intro hz
        exact Set.mem_insert_of_mem y hz
    exact absurd (by simpa [heq] using hx) hnot
  have hcl : InClosure (pointIndep D M incl) (insert y F) x := (mem_closure D M incl hx).2
  obtain ⟨H, hHsub, hHfin, hInf⟩ := hcl
  by_cases hyH : y ∈ H
  · have hyP : InPointSet D M incl y := by
      by_contra hny
      let G : Set M.carrier := H \ {y}
      have hGF : G ⊆ F := by
        intro z hz
        have hzH : z ∈ insert y F := hHsub hz.1
        simp only [Set.mem_insert_iff] at hzH
        rcases hzH with rfl | hzF
        · exact absurd (Set.mem_singleton_iff.mpr rfl) hz.2
        · exact hzF
      have hGfin : G.Finite := hHfin.subset Set.sdiff_subset
      obtain ⟨S, hmax, hnotS⟩ := hInf
      have hSG : S ⊆ G := by
        intro z hzS
        refine ⟨hmax.1 hzS, ?_⟩
        intro hzy
        have hzy' : z = y := Set.mem_singleton_iff.mp hzy
        obtain ⟨ys, hIy, hys⟩ := hmax.2.1
        exact hny (hzy' ▸ hIy.inP z ((hys z).mp hzS))
      have hmaxG : MaximallyIndependent (pointIndep D M incl) G S :=
        ⟨hSG, hmax.2.1, fun z hz hext => hmax.2.2 z hz.1 hext⟩
      exact hnot (in_closure_of_finite D M incl hxP hGF hGfin ⟨S, hmaxG, hnotS⟩)
    let F0 : Set M.carrier := H \ {y}
    have hF0F : F0 ⊆ F := by
      intro z hz
      have hzH : z ∈ insert y F := hHsub hz.1
      simp only [Set.mem_insert_iff] at hzH
      rcases hzH with rfl | hzF
      · exact absurd (Set.mem_singleton_iff.mpr rfl) hz.2
      · exact hzF
    have hF0fin : F0.Finite := hHfin.subset Set.sdiff_subset
    have hF0P : F0 ⊆ {z | InPointSet D M incl z} := fun z hz => hFP (hF0F hz)
    have hHins : H ⊆ insert y F0 := by
      intro z hz
      by_cases hzy : z = y
      · simp [hzy]
      · exact Set.mem_insert_of_mem _ ⟨hz, hzy⟩
    have hx0 : x ∈ pointClosure D M incl (insert y F0) :=
      closure_mono D M incl hHins
        (in_closure_of_finite D M incl hxP subset_rfl hHfin hInf)
    have hnot0 : x ∉ pointClosure D M incl F0 := fun hxF0 =>
      hnot (closure_mono D M incl hF0F hxF0)
    have hy0 : y ∉ F0 := by intro hy; exact hy.2 rfl
    exact closure_mono D M incl (Set.insert_subset_insert hF0F)
      (infra_10_5_exch_finite K D hD M incl hM hstrong hcard hls0 F0 hF0fin hF0P x y hxP hyP hy0
        hx0 hnot0)
  · have hHF : H ⊆ F := by
      intro z hz
      have hzH : z ∈ insert y F := hHsub hz
      simp only [Set.mem_insert_iff] at hzH
      rcases hzH with rfl | hzF
      · exact absurd hz hyH
      · exact hzF
    exact absurd (closure_mono D M incl hHF
      (in_closure_of_finite D M incl hxP subset_rfl hHfin hInf)) hnot

end
end AEC
