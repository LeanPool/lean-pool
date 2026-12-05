/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ToricCorner.FormsFrame
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.CalibrationData

/-!
Raw signed calibration tensor over momentum-angle coordinates.

Frame `e`,`f` chosen by lower-triangular Cholesky (matching shear collars).
We express torsion via special unnormalized coframe
ζ = U dp + i dθ = Lᵀ[e;f], so q · β = exp(v) ζ₀ ⋏ ζ₁.
Then `defectVec` absorbs the connection into the scalar,
and non-closedness of ζ is measured just by `curlVec`.
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section
open scoped Matrix
namespace Yamabe.Surgery.ToricCorner

open Manifolds

/-- Pform defined by `p 0 • dp₀ + p 1 • dp₁`. -/
def pform (p : Vec) : Alternating CornerTangent ℝ 1 := p 0 • dp₀ + p 1 • dp₁

/-- The value of `complexPair (pform (d.1 0)) dt₀`. -/
def MetricCoefficients.z0 (d : MetricCoefficients) : Alternating CornerTangent ℂ 1 :=
    complexPair (pform (d.1 0)) dt₀
/-- The value of `complexPair (pform (d.1 1)) dt₁`. -/
def MetricCoefficients.z1 (d : MetricCoefficients) : Alternating CornerTangent ℂ 1 :=
    complexPair (pform (d.1 1)) dt₁

/--
Curl piece defined by
`(Real.sqrt d.matrix.det)⁻¹ • ((dp₀ ⋏ᵣ dp₁) ⋏ᵣ (b 0 • d.z1 - b 1 • d.z0))`.
-/
def MetricCoefficients.curlPiece (d : MetricCoefficients) (b : Vec)
  : Alternating CornerTangent ℂ 3 :=
  (Real.sqrt d.matrix.det)⁻¹ • ((dp₀ ⋏ᵣ dp₁) ⋏ᵣ (b 0 • d.z1 - b 1 • d.z0))

/-- N piece defined by `(pform a ⋏ᵣ (d.firstForm ⋏ᵢ d.secondForm)) + d.curlPiece b`. -/
def MetricCoefficients.nPiece (d : MetricCoefficients) (a b : Vec)
  : Alternating CornerTangent ℂ 3 :=
  (pform a ⋏ᵣ (d.firstForm ⋏ᵢ d.secondForm)) + d.curlPiece b

/-- Slope vec defined by `grad2 (fun p => (f p).logWeight)`. -/
def slopeVec (f : Vec → MetricCoefficients) : Vec → Vec :=
  grad2 (fun p => (f p).logWeight)

/-- The signed calibration determined by the corner frame, weight, and defect terms. -/
def signedCalibration (f : Vec → MetricCoefficients) (p : Vec) : SignedCalibration CornerTangent :=
  let d := f p
  SignedCalibration.ofFrame d.firstForm d.secondForm d.weight (pform (slopeVec f p))
    (d.nPiece (defectVec f p) (curlVec f p))

theorem signedCalibration_q (f : Vec → MetricCoefficients) (p : Vec) :
    (signedCalibration f p).weight = (f p).weight := rfl

open Filter Topology

theorem signedCalibration_congr {f g : Vec → MetricCoefficients} {p : Vec} (h : f =ᶠ[𝓝 p] g) :
    signedCalibration f p = signedCalibration g p := by
  have hs : slopeVec f p = slopeVec g p :=
    grad2_congr (h.mono (fun _ hy => congrArg MetricCoefficients.logWeight hy))
  unfold signedCalibration
  rw [hs, h.eq_of_nhds, defectVec_congr h, curlVec_congr h]

end Yamabe.Surgery.ToricCorner

end

end

end ExoticFourSphere
