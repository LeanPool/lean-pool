/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity.ForceOrbit

/-! C19 Ward identity: ChiForceWard results. -/

@[expose] public section

namespace C19Ward

open BigOperators LeanDirac C19Core.CoarseGraining Complex

noncomputable section

variable {Site : Type}

/-- Rotate only the native chi vector by one global unit complex phase. -/
def rotateChi (z : ℂ) (p : SiteVector) : SiteVector := (p.1, z • p.2)

/-- Rotate both transported action channels by the same complex phase. -/
def scaleChannels (z : ℂ) (p : SiteVector) : SiteVector := (z • p.1, z • p.2)

/-- Common complex channel scaling as a real linear map. -/
def scaleChannelsLinear (z : ℂ) : SiteVector →ₗ[ℝ] SiteVector where
  toFun := scaleChannels z
  map_add' x y := by simp [scaleChannels, smul_add]
  map_smul' r x := by
    apply Prod.ext <;> exact SMulCommClass.smul_comm z r _

theorem channels_rotateChi (z : ℂ) (p : SiteVector) :
    channels (rotateChi z p) = scaleChannels z (channels p) := by
  apply Prod.ext
  · funext j
    fin_cases j <;> simp [channels, rotateChi, scaleChannels, wedge, smul_eq_mul] <;> ring
  · rfl

theorem localForce_rotateChi (z : ℂ) (hz : normSq z = 1) (p : SiteVector) :
    localForce (rotateChi z p) = rotateChi z (localForce p) := by
  have hd : density (z • p.2) = density p.2 := by
    simp [density, smul_eq_mul, normSq_mul, hz]
  apply Prod.ext
  · simp [localForce, onsiteGradient, stateOfLayer, rotateChi, hd]
  · funext j
    simp [localForce, onsiteGradient, stateOfLayer, rotateChi, hd,
      c3ScaleReal, smul_eq_mul]
    ring

theorem response_rotateChi (z : ℂ) (hz : normSq z = 1)
    (p d : SiteVector) :
    transportResponse (rotateChi z p) (scaleChannels z d) =
      rotateChi z (transportResponse p d) := by
  have hzz : star z * z = 1 := by
    simpa [mul_comm, hz] using Complex.mul_conj z
  have pairwise (j k : Fin 3) :
      star (z * p.2 j) * (z * d.1 k) = star (p.2 j) * d.1 k := by
    rw [star_mul]
    calc
      _ = (star z * z) * star (p.2 j) * d.1 k := by ring
      _ = _ := by rw [hzz, one_mul]
  apply Prod.ext
  · funext j
    fin_cases j <;>
      simp only [transportResponse, rotateChi, scaleChannels,
        c3ScaleReal, wedgeAdjoint, Pi.smul_apply, smul_eq_mul,
        neg_mul, pairwise]
  · funext j
    fin_cases j <;>
      simp [transportResponse, rotateChi, scaleChannels,
        c3ScaleReal, wedgeAdjoint, smul_eq_mul] <;> ring

/-- The full exact native force is equivariant under an independent global
chi rotation. The proof retains both area-product and chi-spring responses. -/
theorem vectorForce_rotateChi (g : C19Lattice Site) (z : ℂ)
    (hz : normSq z = 1) (q : VectorLayer Site) :
    vectorForce g (rotateChi z ∘ q) = rotateChi z ∘ vectorForce g q := by
  funext i
  have hs : vectorStencil g (channels ∘ (rotateChi z ∘ q)) i =
      scaleChannelsLinear z (vectorStencil g (channels ∘ q) i) := by
    simp only [vectorStencil, Function.comp_apply, channels_rotateChi,
      map_sum, map_smul, map_sub]
    rfl
  change localForce (rotateChi z (q i)) +
    transportResponse (rotateChi z (q i)) _ =
    rotateChi z (localForce (q i) + transportResponse (q i) _)
  rw [localForce_rotateChi z hz, hs]
  change _ + transportResponse (rotateChi z (q i)) (scaleChannels z _) =
    rotateChi z (localForce (q i) + transportResponse (q i) _)
  rw [response_rotateChi z hz]
  apply Prod.ext <;> simp [rotateChi]

end
end C19Ward
