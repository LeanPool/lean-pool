/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187SectorTiling
public import LeanPool.C187.C187KatoLift

/-! The exact two-dimensional anisotropic oscillator and all-pair form in Pass B. -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

/-- Scalar Euclidean coordinates grouped into their labeled positions in the trap plane. -/
def labeledPositions (x : Configuration N M) : KatoConfiguration (N + M) :=
  fun a ↦ (x (a, 0), x (a, 1))

theorem continuous_labeledPositions : Continuous (labeledPositions (N := N) (M := M)) := by
  unfold labeledPositions
  exact continuous_pi fun a ↦
    (PiLp.continuous_apply 2 _ (a, 0)).prodMk (PiLp.continuous_apply 2 _ (a, 1))

/-- The potential of the common anisotropic oscillator in the manuscript's trap axes. -/
noncomputable def oscillatorWeight (ωx ωy : ℝ) (x : Configuration N M) : ℝ :=
  ∑ a : Fin (N + M), (ωx ^ 2 * (x (a, 0)) ^ 2 + ωy ^ 2 * (x (a, 1)) ^ 2) / 2

theorem oscillatorWeight_nonneg (ωx ωy : ℝ) (x : Configuration N M) :
    0 ≤ oscillatorWeight ωx ωy x := by
  unfold oscillatorWeight
  apply Finset.sum_nonneg
  intro a _
  positivity

theorem continuous_oscillatorWeight (ωx ωy : ℝ) :
    Continuous (oscillatorWeight (N := N) (M := M) ωx ωy) := by
  unfold oscillatorWeight
  apply continuous_finsetSum
  intro a _
  exact ((continuous_const.mul ((PiLp.continuous_apply 2 _ (a, 0)).pow 2)).add
    (continuous_const.mul ((PiLp.continuous_apply 2 _ (a, 1)).pow 2))).div_const _

/-- The physical pair weight uses every unordered pair from the heat-lift model. -/
noncomputable def configurationPairWeight (w : KatoPlane → ℝ) (x : Configuration N M) : ℝ :=
  pairPotential w (labeledPositions x)

theorem measurable_configurationPairWeight {w : KatoPlane → ℝ} (hw : Measurable w) :
    Measurable (configurationPairWeight (N := N) (M := M) w) :=
  (measurable_pairPotential hw).comp continuous_labeledPositions.measurable

/-- The physical real antisymmetric form domain described by its three finite energies. -/
noncomputable def physicalFormDomain (ωx ωy : ℝ) (w : KatoPlane → ℝ) : Set (ConfigurationL2 N M) :=
  antisymmetricFormDomain (oscillatorWeight ωx ωy) (configurationPairWeight w)

/-- Kinetic, oscillator, and all-pair interaction pairing in oscillator units. -/
noncomputable def physicalForm (ωx ωy g : ℝ) (w : KatoPlane → ℝ)
    (u v : ConfigurationL2 N M) : ℝ :=
  weightedSchrodingerForm (oscillatorWeight ωx ωy) (configurationPairWeight w) g u v

/-- Each integral used by the physical form is absolutely finite on its form domain. -/
theorem physicalForm_integrable {ωx ωy : ℝ} {w : KatoPlane → ℝ} (hw : Measurable w)
    {u v : ConfigurationL2 N M} (hu : u ∈ physicalFormDomain ωx ωy w)
    (hv : v ∈ physicalFormDomain ωx ωy w) :
    (∀ i : Fin (N + M) × Fin 2, Integrable (fun x ↦ formPartials u i x * formPartials v i x)) ∧
    Integrable (fun x ↦ oscillatorWeight ωx ωy x * u x * v x) ∧
    Integrable (fun x ↦ configurationPairWeight w x * u x * v x) := by
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · have hu' : MemLp (formPartials u i) 2 volume := formPartials_memLp hu.1 i
    have hv' : MemLp (formPartials v i) 2 volume := formPartials_memLp hv.1 i
    exact hu'.integrable_mul hv'
  · exact hu.2.1.integrable_mul hv.2.1 (continuous_oscillatorWeight ωx ωy).aemeasurable
      (Lp.memLp u) (Lp.memLp v)
  · exact hu.2.2.1.integrable_mul hv.2.2.1 (measurable_configurationPairWeight hw).aemeasurable
      (Lp.memLp u) (Lp.memLp v)

/-- Lemma 7 for the actual oscillator/all-pair form, conditional on weak ground-state
data and the Sobolev indicator-weak-partial theorem for nodal restrictions. -/
theorem physical_permutationNodalOrbit_eq_univ {ωx ωy g E : ℝ} {w : KatoPlane → ℝ}
    {f : Configuration N M → ℝ} (hf : Continuous f) (hL2 : MemLp f 2 volume)
    (hform : hL2.toLp f ∈ physicalFormDomain ωx ωy w)
    (hcut : ∀ (S : Set (NodalDomains f)) (D : (Fin (N + M) × Fin 2) → Configuration N M → ℝ),
      HasWeakPartials f D → (∀ i, MemLp (D i) 2 volume) →
        HasWeakPartials ((nodalUnion f S).indicator f) (fun i ↦ (nodalUnion f S).indicator (D i)))
    (hweak : ∀ v ∈ physicalFormDomain ωx ωy w,
      physicalForm ωx ωy g w (hL2.toLp f) v = E * ⟪hL2.toLp f, v⟫_ℝ)
    (hsimple : ∀ v ∈ physicalFormDomain ωx ωy w,
      physicalForm ωx ωy g w v v = E * ‖v‖ ^ 2 → ∃ c : ℝ, v = c • hL2.toLp f)
    (base : {x : Configuration N M // f x ≠ 0}) :
    permutationNodalOrbit (separatelyAntisymmetric_of_mem_formDomain hf hL2 hform) base = univ := by
  let ha := separatelyAntisymmetric_of_mem_formDomain hf hL2 hform
  obtain ⟨D, hDu, hDL2⟩ := hform.1
  have hD := hDu.congr hL2.coeFn_toLp.symm
  exact permutationNodalOrbit_eq_univ hf hL2 ha base (hform.2.1.congr hL2.coeFn_toLp.symm)
    (hform.2.2.1.congr hL2.coeFn_toLp.symm) hD hDL2 (hcut _ D hD hDL2) hweak hsimple

end C187.PassB

end
