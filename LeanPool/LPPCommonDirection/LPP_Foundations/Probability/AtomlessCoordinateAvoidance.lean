/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.EnvironmentLaw
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.EnvironmentLaw
import Mathlib.Probability.Independence.InfinitePi

/-!
# Avoiding an atomless environment coordinate

A function measurable from all weights except one almost surely differs from that omitted weight
when its law is atomless. This is the probability input to Lemma 7.2 of the common-direction
paper.
-/

public section

open MeasureTheory ProbabilityTheory

namespace LPPDifferentiability

/-- If `F` is measurable using only the weights at sites other than `e`, then
`F ω` almost surely differs from the weight at `e` under an iid law with null
singletons. This is the probability input to Lemma 7.2 (`lem:notie`). -/
theorem ae_ne_coordinate_of_measurable_off_site_of_no_atoms
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (e : Lattice) (F : Environment → ℝ)
    (hF : @Measurable Environment ℝ
      (⨆ (z : Lattice) (_ : z ≠ e),
        MeasurableSpace.comap (fun ω : Environment => ω z) inferInstance)
      inferInstance F) :
    ∀ᵐ ω ∂environmentLaw μ, ω e ≠ F ω := by
  let m : Lattice → MeasurableSpace Environment :=
    fun z => MeasurableSpace.comap (fun ω : Environment => ω z) inferInstance
  have hLe : ∀ z, m z ≤ (inferInstance : MeasurableSpace Environment) :=
    fun z => (measurable_pi_apply z).comap_le
  -- The product law makes all site coordinates independent.
  have hCoordinates : iIndepFun (fun z (ω : Environment) => ω z) (environmentLaw μ) := by
    unfold environmentLaw
    exact iIndepFun_infinitePi (X := fun (_ : Lattice) (t : ℝ) => t)
      (fun _ => measurable_id)
  -- The off-site coordinates and the omitted site generate independent spaces.
  have hDisjoint : Disjoint {z : Lattice | z ≠ e} ({e} : Set Lattice) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz he
    exact hz (Set.mem_singleton_iff.mp he)
  have hSpaces := indep_iSup_of_disjoint hLe hCoordinates.iIndep hDisjoint
  have hSite : Measurable (fun ω : Environment => ω e) := measurable_pi_apply e
  have hAmbient : Measurable F := hF.mono
    (iSup_le fun z => iSup_le fun _ => hLe z) le_rfl
  have hIndep : IndepFun F (fun ω : Environment => ω e) (environmentLaw μ) := by
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro s t hs ht
    have hSiteInSingleton : @Measurable Environment ℝ
        (⨆ (z : Lattice) (_ : z ∈ ({e} : Set Lattice)), m z) inferInstance
        (fun ω : Environment => ω e) :=
      measurable_iff_comap_le.mpr (le_iSup_of_le e
        (le_iSup_of_le (Set.mem_singleton e) le_rfl))
    exact (Indep_iff _ _ _).mp hSpaces _ _ (hF hs) (hSiteInSingleton ht)
  -- Independence turns the joint law into a product whose diagonal sections are singletons.
  have hMarginal : (environmentLaw μ).map (fun ω : Environment => ω e) = μ := by
    unfold environmentLaw
    exact Measure.infinitePi_map_eval (fun _ : Lattice => μ) e
  let diagonal : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hDiagonal : MeasurableSet diagonal :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hNull : (((environmentLaw μ).map F).prod μ) diagonal = 0 := by
    apply Measure.measure_prod_null_of_ae_null hDiagonal
    refine Filter.Eventually.of_forall fun t => ?_
    have hSection : Prod.mk t ⁻¹' diagonal = ({t} : Set ℝ) := by
      ext s
      change (t = s) ↔ s = t
      exact eq_comm
    change μ (Prod.mk t ⁻¹' diagonal) = 0
    rw [hSection]
    exact measure_singleton t
  -- The diagonal null set is exactly the event that the coordinate equals `F`.
  rw [ae_iff]
  change (environmentLaw μ) {ω | ¬ω e ≠ F ω} = 0
  have hEvent : {ω : Environment | ¬ω e ≠ F ω} =
      (fun ω : Environment => (F ω, ω e)) ⁻¹' diagonal := by
    ext ω
    change (¬ω e ≠ F ω) ↔ F ω = ω e
    rw [not_ne_iff, eq_comm]
  rw [hEvent, ← Measure.map_apply (hAmbient.prodMk hSite) hDiagonal,
    hIndep.map_prod_eq_prod_map_map hAmbient.aemeasurable hSite.aemeasurable, hMarginal]
  exact hNull

end LPPDifferentiability

end
