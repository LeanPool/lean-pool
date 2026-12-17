/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedFaceDecoder
public import LeanPool.NoisyCubicShell.U1.ChiKernel

/-! # Cubic Detector Readback -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Reparameterize detector noise by the observed Boolean word for fixed signal bits. -/
abbrev detectorResponseEquiv {I : Type*} (x : I → Bit) : (I → Bool) ≃ (I → Bool) :=
  detectorFlipEquiv x

theorem detectorBit_response {I : Type*} (x : I → Bit) (e : I → Bool) (i : I) :
    detectorBit (detectorResponseEquiv x e i) = x i + detectorBit (e i) :=
  detectorBit_flip x e i

theorem sign_bool_xor (a b : Bool) : sign (Bool.xor a b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign]

/-- The physical noise weight reparameterizes to exactly the original
conditional Bernoulli Fourier kernel, without adding a factor or flipping sign. -/
theorem detectorResponse_kernel {I : Type*} [Fintype I] (δ : ℝ) (x : I → Bit) (y : I → Bool) :
    physicalDetectorMass δ (detectorResponseEquiv x y) =
      kernel δ (fun i => bitSign (x i)) y :=
  by
  unfold physicalDetectorMass kernel
  apply prod_congr rfl
  intro i _
  change bsc δ (Bool.xor (decide (x i ≠ 0)) (y i)) = _
  unfold bsc
  rw [sign_bool_xor, ← bitSign_bad]
  ring

theorem detector_response_expect {I : Type*} [Fintype I] [DecidableEq I] (δ : ℝ) (x : I → Bit)
    (f : (I → Bit) → ℝ) :
    (∑ e : I → Bool, physicalDetectorMass δ e * f (fun i => x i + detectorBit (e i))) =
      ∑ y : I → Bool, kernel δ (fun i => bitSign (x i)) y * f (fun i => detectorBit (y i)) :=
  by
  let E := detectorResponseEquiv x
  have he :=
    Fintype.sum_equiv E
      (fun y => kernel δ (fun i => bitSign (x i)) y * f (fun i => detectorBit (y i)))
      (fun e => physicalDetectorMass δ e * f (fun i => x i + detectorBit (e i)))
      (fun y => by
        rw [detectorResponse_kernel]
        congr 1
        apply congrArg f
        funext i
        rw [← detectorBit_response x (E y) i]
        exact
          (congrArg (fun v : I → Bool => detectorBit (v i))
              (show E (E y) = y from (E.symm_apply_apply y))).symm)
  exact he.symm

end
end U1.Chi
