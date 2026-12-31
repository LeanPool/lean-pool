/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Tactic

/-! # Right regular representation on Haar L2 space -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierHaarRegularRepresentation
open MeasureTheory TopologicalSpace
open scoped ENNReal

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The whole compact group as a compact set with nonempty interior. -/
def compactUniv : PositiveCompacts G := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
/-- The Haar measure normalized on the whole compact group. -/
def compactHaar : Measure G := Measure.haarMeasure compactUniv

instance : IsProbabilityMeasure (compactHaar : Measure G) := ⟨Measure.haarMeasure_self⟩
instance : Measure.IsHaarMeasure (compactHaar : Measure G) := by unfold compactHaar;infer_instance
instance : (compactHaar : Measure G).Regular := by unfold compactHaar;infer_instance

/-- The complex `L^2` space of normalized Haar measure. -/
abbrev E := Lp ℂ 2 (compactHaar : Measure G)

/-- Right multiplication by `g` as a continuous self-map of `G`. -/
def rightShift (g : G) : C(G,G) := ⟨fun x=>x*g,continuous_id.mul continuous_const⟩

omit [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem rightShift_continuous : Continuous (rightShift : G→C(G,G)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun x : G×G=>x.2*x.1)
  exact continuous_snd.mul continuous_fst

omit [T2Space G] in
theorem rightShift_preserving (g : G) : MeasurePreserving (rightShift g) compactHaar compactHaar :=
  measurePreserving_mul_right compactHaar g

/-- The linear isometry of `L^2` given by composition with right multiplication by `g`. -/
def U (g : G) : E (G:=G)→ₗᵢ[ℂ] E (G:=G) :=
  Lp.compMeasurePreservingₗᵢ ℂ (rightShift g) (rightShift_preserving g)

omit [T2Space G] in
theorem U_one (v : E (G := G)) : U (1:G) v=v := by
  unfold U
  change Lp.compMeasurePreserving (rightShift (1:G)) _ v=v
  have he : (rightShift (1:G):G→G)=id := funext (fun x=>mul_one x)
  simpa only [he] using (Lp.compMeasurePreserving_id_apply (μb:=compactHaar) v)

omit [T2Space G] in
theorem U_mul (g h : G) (v : E (G := G)) : U (g*h) v=U g (U h v) := by
  unfold U
  change Lp.compMeasurePreserving (rightShift (g*h)) _ v=
    Lp.compMeasurePreserving (rightShift g) _ (Lp.compMeasurePreserving (rightShift h) _ v)
  rw [←Lp.compMeasurePreserving_comp_apply]
  congr 2
  funext x
  change x*(g*h)=(x*g)*h
  rw [mul_assoc]

omit [T2Space G] in
theorem U_orbit_continuous (v : E (G := G)) : Continuous (fun g:G=>U g v) := by
  exact continuous_const.compMeasurePreservingLp rightShift_continuous rightShift_preserving
      (by simp)

/-- The right translate `x ↦ f (x * g)` of a continuous function. -/
def shiftedTest (g : G) (f : C(G, ℂ)) : C(G,ℂ) := f.comp (rightShift g)

omit [T2Space G] in
theorem U_toLp (g : G) (f : C(G, ℂ)) :
    U g (f.toLp 2 compactHaar ℂ)=(shiftedTest g f).toLp 2 compactHaar ℂ := by
  apply Lp.ext
  have H := Lp.coeFn_compMeasurePreserving (f.toLp 2 compactHaar ℂ) (rightShift_preserving g)
  have Hf := f.coeFn_toLp (p:=2) (𝕜:=ℂ) compactHaar
  have Hf' := (rightShift_preserving g).quasiMeasurePreserving.ae_eq_comp Hf
  have Hg := (shiftedTest g f).coeFn_toLp (p:=2) (𝕜:=ℂ) compactHaar
  exact H.trans (Hf'.trans Hg.symm)

theorem moved_test (g : G) (hg : g ≠ 1) : ∃ v : E (G:=G), U g v≠v := by
  obtain ⟨f,hf0,hf1,_⟩:=exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x:=(1:G))) (isClosed_singleton (x:=g)) (Set.disjoint_singleton.mpr hg.symm)
  let z : C(G,ℂ) := ⟨fun x=>f x,Complex.continuous_ofReal.comp f.continuous⟩
  refine ⟨z.toLp 2 compactHaar ℂ,?_⟩
  intro he
  rw [U_toLp] at he
  have H := (ContinuousMap.toLp_injective (p:=2) (𝕜:=ℂ) compactHaar) he
  have hh:=congrArg (fun F:C(G,ℂ)=>F 1) H
  change ((f (1*g):ℝ):ℂ)=((f 1:ℝ):ℂ) at hh
  rw [one_mul,hf1 (Set.mem_singleton g),hf0 (Set.mem_singleton (1:G))] at hh
  norm_num at hh

omit [T2Space G] in
theorem U_surjective (g : G) : Function.Surjective (U g : E (G:=G)→E (G:=G)) := by
  intro v
  refine ⟨U g⁻¹ v,?_⟩
  rw [←U_mul,mul_inv_cancel,U_one]

omit [T2Space G] in
theorem orbit_covariance (v : E (G := G)) (g x : G) : U (g*x) v=U g (U x v) := U_mul g x v

end FourierHaarRegularRepresentation

end
end FourierBank
