/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Forces
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5PregeomExt
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5PregeomIdem
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5IndepSubset

/-!
Exchange for a finite set of points: if `x` lies in the closure of `F ∪ {y}` but not of `F`,
then `y` lies in the closure of `F ∪ {x}`.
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

private theorem in_closure_of_finite {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    {A : Set M.carrier} {z : M.carrier} (hz : InPointSet D M incl z)
    {H : Set M.carrier} (hH : H ⊆ A) (hfin : H.Finite)
    (hInf : InFiniteClosure (pointIndep D M incl) H z) :
    z ∈ pointClosure D M incl A := by
  simpa [pointClosure] using And.intro hz ⟨H, hH, hfin, hInf⟩

private theorem closure_iff_forces (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    ∀ G : Set M.carrier, G.Finite → G ⊆ {z | InPointSet D M incl z} →
      ∀ z, InPointSet D M incl z →
        (z ∈ pointClosure D M incl G ↔ Forces D M incl G z) := by
  simpa using infra_10_5_forces K D hD M incl hM hstrong hcard hls0

theorem infra_10_5_exch_finite (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0)
    (F : Set M.carrier) (hFin : F.Finite) (hFP : F ⊆ {z | InPointSet D M incl z})
    (x y : M.carrier) (hx : InPointSet D M incl x) (hy : InPointSet D M incl y)
    (hyF : y ∉ F) (hxcl : x ∈ pointClosure D M incl (insert y F))
    (hnot : x ∉ pointClosure D M incl F) :
    y ∈ pointClosure D M incl (insert x F) := by
  by_cases hxy : x = y
  · subst hxy
    have hins : insert x F ⊆ {z | InPointSet D M incl z} := by
      intro z hz
      simp only [Set.mem_insert_iff] at hz
      rcases hz with rfl | hz
      · exact hx
      · exact hFP hz
    exact infra_10_5_pregeom_ext K D hD M incl hM hstrong hcard (insert x F) hins
      (Set.mem_insert x F)
  have hxF : x ∉ F := fun h =>
    hnot (infra_10_5_pregeom_ext K D hD M incl hM hstrong hcard F hFP h)
  have hyCl : y ∉ pointClosure D M incl F := by
    intro hycl
    have hsub : insert y F ⊆ pointClosure D M incl F := by
      intro z hz
      simp only [Set.mem_insert_iff] at hz
      rcases hz with rfl | hz
      · exact hycl
      · exact infra_10_5_pregeom_ext K D hD M incl hM hstrong hcard F hFP hz
    exact hnot ((infra_10_5_pregeom_idem K D hD M incl hM hstrong hcard hls0 F hFP)
      (closure_mono D M incl hsub hxcl))
  obtain ⟨S, hmax⟩ := exists_maximal_independent D M incl F hFin
  have hySmem : y ∉ S := fun h => hyF (hmax.1 h)
  have hxSmem : x ∉ S := fun h => hxF (hmax.1 h)
  have hSx : pointIndep D M incl (insert x S) := by
    by_contra hnd
    exact hnot (in_closure_of_finite D M incl hx subset_rfl hFin
      ⟨S, hmax, fun hext => hnd hext.2⟩)
  have hSy : pointIndep D M incl (insert y S) := by
    by_contra hnd
    exact hyCl (in_closure_of_finite D M incl hy subset_rfl hFin
      ⟨S, hmax, fun hext => hnd hext.2⟩)
  have hmaxx : MaximallyIndependent (pointIndep D M incl) (insert x F) (insert x S) := by
    refine ⟨Set.insert_subset_insert hmax.1, hSx, ?_⟩
    intro z hz hext
    simp only [Set.mem_insert_iff] at hz
    rcases hz with hzx | hzF
    · apply hext.1
      simp [hzx]
    · have hzS : z ∉ S := fun h => hext.1 (Set.mem_insert_of_mem x h)
      exact hmax.2.2 z hzF ⟨hzS,
        infra_10_5_indep_subset K D hD M incl hM hstrong hcard hls0
          (Set.insert_subset_insert (Set.subset_insert x S)) hext.2⟩
  have hmaxy : MaximallyIndependent (pointIndep D M incl) (insert y F) (insert y S) := by
    refine ⟨Set.insert_subset_insert hmax.1, hSy, ?_⟩
    intro z hz hext
    simp only [Set.mem_insert_iff] at hz
    rcases hz with hzy | hzF
    · apply hext.1
      simp [hzy]
    · have hzS : z ∉ S := fun h => hext.1 (Set.mem_insert_of_mem y h)
      exact hmax.2.2 z hzF ⟨hzS,
        infra_10_5_indep_subset K D hD M incl hM hstrong hcard hls0
          (Set.insert_subset_insert (Set.subset_insert y S)) hext.2⟩
  have hinsP : insert y F ⊆ {z | InPointSet D M incl z} := by
    intro z hz
    simp only [Set.mem_insert_iff] at hz
    rcases hz with rfl | hz
    · exact hy
    · exact hFP hz
  have hFor : Forces D M incl (insert y F) x :=
    (closure_iff_forces K D hD M incl hM hstrong hcard hls0 (insert y F)
      (hFin.insert y) hinsP x hx).mp
      hxcl
  have hxIns : x ∉ insert y F := by
    intro hxmem
    simp only [Set.mem_insert_iff] at hxmem
    rcases hxmem with rfl | hxF'
    · exact hxy rfl
    · exact hxF hxF'
  have hSne : insert y S ≠ ∅ := by
    intro h
    have : y ∈ (∅ : Set M.carrier) := by simpa [h] using (Set.mem_insert y S)
    simp at this
  have hnotx : ¬ IndependentlyExtends (pointIndep D M incl) x (insert y S) :=
    infra_10_5_maximal_extend K D hD M incl hM hstrong hcard hls0 (insert y F) (hFin.insert y) hinsP
      x hx hFor (insert y S) hmaxy hxIns hSne
  have hdep : ¬ pointIndep D M incl (insert x (insert y S)) := by
    intro hI
    apply hnotx
    refine ⟨?_, hI⟩
    intro hxmem
    simp only [Set.mem_insert_iff] at hxmem
    rcases hxmem with rfl | hxS
    · exact hxy rfl
    · exact hxSmem hxS
  have hnoty : ¬ IndependentlyExtends (pointIndep D M incl) y (insert x S) := by
    intro hext
    apply hdep
    have hset : insert y (insert x S) = insert x (insert y S) := by
      ext w
      simp only [Set.mem_insert_iff]
      tauto
    simpa [hset] using hext.2
  exact in_closure_of_finite D M incl hy (Set.insert_subset_insert (Set.Subset.refl F))
    (hFin.insert x) ⟨insert x S, hmaxx, hnoty⟩

end
end AEC
