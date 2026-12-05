/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187FreeMixedGreenKernel
public import LeanPool.C187.C187FreeWeakResolvent
public import LeanPool.C187.C187FreeInverseWeakGradient

/-! The real labeled free resolvent in the native weak-gradient coordinates. -/

@[expose] public section

open Filter MeasureTheory

namespace C187.PassB

variable {L : ℕ}

local notation "X" => KatoConfiguration L
local notation "Y" => KatoEuclideanConfiguration L

private theorem Euclidean_complexification_eq_complexify {f : X → ℝ}
    (hf : MemLp f 2 volume) :
    let e := katoEuclideanEquiv L
    let hfe := hf.comp_measurePreserving (volume_preserving_katoEuclideanEquiv L).symm
    configEuclideanL2 L (Complex.ofRealCLM.compLp (hf.toLp f)) =
      complexifyL2 (f := f ∘ e.symm) hfe := by
  intro e hfe
  let g := hf.toLp f
  let fg := Complex.ofRealCLM.compLp g
  have hfg : (fg : X → ℂ) =ᵐ[volume] fun x => (f x : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp g, hf.coeFn_toLp] with x hx hg
    change fg x = (g x : ℂ) at hx
    rw [hx, hg]
  have he := (volume_preserving_katoEuclideanEquiv L).symm
  apply Lp.ext
  filter_upwards [coeFn_configEuclideanL2 fg, he.quasiMeasurePreserving.ae hfg,
    ae_complexifyL2 hfe] with y h₁ h₂ h₃
  change configEuclideanL2 L fg y = fg (e.symm y) at h₁
  change fg (e.symm y) = (f (e.symm y) : ℂ) at h₂
  change complexifyL2 hfe y = (f (e.symm y) : ℂ) at h₃
  rw [h₁, h₂, h₃]

/-- Transporting the configuration real resolvent gives the real part of the
exact squared inverse Fourier multiplier on Euclidean weak-gradient data. -/
theorem ae_configFreeRealResolvent_euclidean {q : ℝ} (hq : 0 < q) {f : X → ℝ}
    (hf : MemLp f 2 volume) :
    let e := katoEuclideanEquiv L
    let hfe := hf.comp_measurePreserving (volume_preserving_katoEuclideanEquiv L).symm
    let S := freeKineticInvSqrt (E := Y) hq
    (fun y : Y => configFreeRealResolvent L hq (hf.toLp f) (e.symm y))
      =ᵐ[volume] fun y => (S (S (complexifyL2 (f := f ∘ e.symm) hfe)) y).re := by
  intro e hfe S
  let U := configEuclideanL2 L
  let A := configKineticInvSqrt L hq
  let F := Complex.ofRealCLM.compLp (hf.toLp f)
  have hF : U F = complexifyL2 hfe := Euclidean_complexification_eq_complexify hf
  have hU (g : Lp ℂ 2 (volume : Measure X)) : U (A g) = S (U g) := by
    change U (U.symm (S (U g))) = S (U g)
    exact U.apply_symm_apply _
  have hOut : U (A (A F)) = S (S (complexifyL2 hfe)) := by rw [hU, hU, hF]
  have he := (volume_preserving_katoEuclideanEquiv L).symm
  filter_upwards [coeFn_configEuclideanL2 (A (A F)),
    he.quasiMeasurePreserving.ae (Complex.reCLM.coeFn_compLp (A (A F)))]
    with y hy hyR
  change U (A (A F)) y = A (A F) (e.symm y) at hy
  change Complex.reCLM.compLp (A (A F)) (e.symm y) = (A (A F) (e.symm y)).re at hyR
  change Complex.reCLM.compLp (A (A F)) (e.symm y) = _
  rw [hyR, ← hy, hOut]

end C187.PassB
