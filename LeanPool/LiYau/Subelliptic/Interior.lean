/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Rapid
public import LeanPool.LiYau.Vector.Bump
public import LeanPool.LiYau.SobolevGlue

/-! # Interior regularity for a general real sum of squares with a drift -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {a b : ℝ → (E × E) → ℝ} {n : ℕ} {r : ℝ} {z : E × E}
namespace Localizer
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] (e : H ≃L[ℝ] E)
local notation "λ₀" => Measure.map e (volume : Measure H)
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
open FourierTransform

variable {w ψ φ χ : E → ℝ} {δ : ℝ}
  [Fintype ι] {T : VF E} {X : ι → VF E} {q : ι → Coeff E}
variable {ν : Measure E} [ν.IsAddHaarMeasure]

include e in
theorem smooth_haar (i : IntegrableOn w K ν) (p : Weak K ν w T X q) (b : Rank T X K)
    (c : ContDiff ℝ ∞ ψ) (d : ContDiff ℝ ∞ φ) (f : ContDiff ℝ ∞ χ)
    (k : Function.support ψ ⊆ closedBall 0 1) (l : Function.support φ ⊆ K)
    (m : Function.support χ ⊆ K) (j : ∀ x ∈ cthickening δ (tsupport φ), χ x = 1)
    (t : 0 < δ) (o : ∀ x, 0 ≤ ψ x) (y : ψ 0 ≠ 0) :
    ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ w * φ =ᵐ[ν] v := by
  have := e.isAddHaarMeasure_map (volume : Measure H)
  have a : IntegrableOn w K λ₀ := by
    rw [Measure.isAddLeftInvariant_eq_smul λ₀ ν,IntegrableOn,Measure.restrict_smul]
    exact i.smul_measure_nnreal
  have u : Weak K λ₀ w T X q := by
    intro g
    rw [Measure.isAddLeftInvariant_eq_smul λ₀ ν,Measure.restrict_smul,
      integral_smul_nnreal_measure,p g,smul_zero]
  obtain ⟨v,h,r⟩ := smooth e a u b c d f k l m j t o y
  have s : ν ≪ λ₀ := by
    rw [Measure.isAddLeftInvariant_eq_smul ν λ₀]
    intro S hS
    simp [hS]
  exact ⟨v,h,s.ae_eq r⟩


open scoped Manifold

include e in
theorem cutoff {O : Set E} (u : IsOpen O)
    (a : ∀ L : TopologicalSpace.Compacts E, (L : Set E) ⊆ O →
      IntegrableOn w L ν ∧ Weak L ν w T X q ∧ Rank T X L)
    (c : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (s : tsupport φ ⊆ O) :
    ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ w * φ =ᵐ[ν] v := by
  obtain ⟨ψ,d,_,j,p,y⟩ := VectorForm.bump 𝓘(ℝ,E) (isCompact_singleton (x := (0 : E)))
    (isOpen_ball (x := (0 : E)) (ε := 1)) (singleton_subset_iff.mpr (mem_ball_self one_pos))
  have g : IsCompact (tsupport φ) := k
  obtain ⟨χ,f,b,l,_,r⟩ := VectorForm.bump 𝓘(ℝ,E) g u s
  have t : tsupport φ ⊆ interior {x | χ x = 1} :=
    fun x i => mem_interior_iff_mem_nhds.mpr (r x i)
  obtain ⟨δ,v,h⟩ := g.exists_cthickening_subset_open isOpen_interior t
  let L : TopologicalSpace.Compacts E := ⟨tsupport φ ∪ tsupport χ,g.union b⟩
  obtain ⟨i,P,R⟩ := a L (union_subset s l)
  exact smooth_haar e i P R d.contDiff c f.contDiff
    ((subset_tsupport _).trans (j.trans ball_subset_closedBall))
    ((subset_tsupport _).trans subset_union_left) ((subset_tsupport _).trans subset_union_right)
    (fun _ z => interior_subset (h z)) v (fun x => (p x).1)
    (by rw [show ψ 0 = 1 from (y 0 rfl).self_of_nhds]; exact one_ne_zero)


/-- Interior smoothness for the homogeneous distributional equation. Only local
integrability of the solution and pointwise bracket rank on the open set are used. -/
theorem regularity {O : Set E} (u : IsOpen O)
    (a : ∀ L : TopologicalSpace.Compacts E, (L : Set E) ⊆ O →
      IntegrableOn w L ν ∧ Weak L ν w T X q ∧ Rank T X L) :
    ∃ g : E → ℝ, w =ᵐ[ν.restrict O] g ∧ ∀ x ∈ O, ContDiffAt ℝ ∞ g x := by
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E :=
    (EuclideanSpace.equiv _ ℝ).trans (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.symm
  apply Regularity.glue u
  intro z i
  obtain ⟨φ,c,k,j,_,m⟩ := VectorForm.bump 𝓘(ℝ,E) (isCompact_singleton (x := z)) u
    (singleton_subset_iff.mpr i)
  obtain ⟨g,d,b⟩ := cutoff e u a c.contDiff k j
  obtain ⟨V,o,p,t⟩ := _root_.mem_nhds_iff.mp (m z rfl)
  refine ⟨V,p,t,g,d,?_⟩
  filter_upwards [ae_restrict_mem p.measurableSet,ae_restrict_of_ae b] with y j' r
  simpa [show φ y = 1 from o j'] using r

end Localizer
end
end LiYau.Subelliptic
