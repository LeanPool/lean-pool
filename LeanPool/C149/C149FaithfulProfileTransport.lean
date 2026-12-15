/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149FaithfulAllocationComplete
public import LeanPool.C149.C149NoisyProfileIndexTransport

/-! Faithful full-coherent coordinate transport and the literal Fin2 public
four-variant qubit theorem. This transports the existing physical pair, input
cost and noisy output together; it does not replace the domain by block inputs. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology
namespace C149.FaithfulProfileTransport
open C149.DRE41.FixedOutputUmegaki
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain
open C149.DRE44.NoisyProfileIndexTransport C149.FaithfulAllocationComplete
open C149.DRE44.QubitPhysicalProfileLower C149.TwoEigenvalueGeometricWrapper

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

theorem pairReindex_faithful_admissible (e : a ≃ b) (tau : Matrix a a ℂ)
    (mode : InputMode) (x : ℝ) (P : PSDPair a)
    (hP : P ∈ faithfulAdmissiblePairs tau mode x) :
    pairReindex e P ∈ faithfulAdmissiblePairs (Matrix.reindex e e tau) mode x := by
  refine ⟨pairReindex_admissible e tau mode x P hP.1,?_,?_⟩
  · exact hP.2.1.submatrix (jointEquiv e).symm.injective
  · exact hP.2.2.submatrix (jointEquiv e).symm.injective

theorem faithfulValues_reindex_forward (e : a ≃ b)
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (hsigma0 : sigma0.PosSemidef) (hsigma1 : sigma1.PosSemidef)
    (tau : Matrix a a ℂ) (mode : InputMode) (x : ℝ) :
    faithfulNoisyOutputValues sigma0 sigma1 tau mode x ⊆
      faithfulNoisyOutputValues sigma0 sigma1 (Matrix.reindex e e tau) mode x := by
  rintro y ⟨P,hP,hy⟩
  exact ⟨pairReindex e P,pairReindex_faithful_admissible e tau mode x P hP,
    (noisyOutputValue_pairReindex e sigma0 sigma1 hsigma0 hsigma1 P).trans hy⟩

theorem faithfulValues_reindex (e : a ≃ b)
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (hsigma0 : sigma0.PosSemidef) (hsigma1 : sigma1.PosSemidef)
    (tau : Matrix a a ℂ) (mode : InputMode) (x : ℝ) :
    faithfulNoisyOutputValues sigma0 sigma1 (Matrix.reindex e e tau) mode x =
      faithfulNoisyOutputValues sigma0 sigma1 tau mode x := by
  apply Set.Subset.antisymm
  · have h := faithfulValues_reindex_forward e.symm sigma0 sigma1 hsigma0 hsigma1
      (Matrix.reindex e e tau) mode x
    simpa only [reindex_back] using h
  · exact faithfulValues_reindex_forward e sigma0 sigma1 hsigma0 hsigma1 tau mode x

theorem physicalProfile_reindex (domain : StateDomain) (e : a ≃ b)
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (hsigma0 : sigma0.PosSemidef) (hsigma1 : sigma1.PosSemidef)
    (tau : Matrix a a ℂ) (mode : InputMode) (x : ℝ) :
    physicalProfile domain sigma0 sigma1 (Matrix.reindex e e tau) mode x =
      physicalProfile domain sigma0 sigma1 tau mode x := by
  cases domain with
  | supported => exact noisyProfile_reindex e sigma0 sigma1 hsigma0 hsigma1 tau mode x
  | faithful => exact congrArg sSup (faithfulValues_reindex e sigma0 sigma1 hsigma0 hsigma1
    tau mode x)

/-- All four variants on the paper's literal Fin2 qubit helper, at every finite
input ratio, including zero with an eventually nonnegative input path. -/
theorem four_variant_qubit_tendsto
    (domain : StateDomain) (mode : InputMode) (xi : ℝ) (hxi : 0 ≤ xi)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0 < kappa) (hK : 0 < K)
    (hnoise : SourceNoise (1 / 2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx0 : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Tendsto (fun T => physicalProfile domain (sigma0 T) (sigma1 T)
      (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T) atTop
      (𝓝 (C149.DRE44.FixedAnchorSupport.H xi)) := by
  have he : (fun T => physicalProfile domain (sigma0 T) (sigma1 T)
      (repeatedHelper 1 (4/5) (1/5)) mode (x T)/T) =ᶠ[atTop]
      (fun T => physicalProfile domain (sigma0 T) (sigma1 T)
      (C149.DRE44OnePlane.tau (4/5) (1/5)) mode (x T)/T) := by
    filter_upwards [hnoise] with T hT
    rw [←tau_reindex_repeatedHelper]
    rw [physicalProfile_reindex domain qubitHelperEquiv (sigma0 T) (sigma1 T)
      hT.1 hT.2.1]
  exact (four_variant_oneplane_tendsto domain mode xi hxi sigma0 sigma1
    hkappa hK hnoise x hx0 hx).congr' he

end C149.FaithfulProfileTransport
