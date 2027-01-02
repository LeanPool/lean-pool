/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.HeckeWeil.Prism.Kernel
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.Prism.KernelAPI
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.Prism.Pupil.Kernel

/-! # Consequences of `KernelAPI` -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open MeasureTheory Filter Topology Real T OAI.NumberTheory.Transcendence.Tensor ProbabilityTheory
open scoped RealInnerProductSpace

lemma PL.integrable_bose (f : PL Site) (hz : ∀ᶠ p in 𝓝 0, f p = 0) (t : ℕ) :
    Integrable f (bose t) := KernelAPI.bose_PL0 t hz

lemma PL.integrable_excess {f g : PL Site} (h : f 0 < g 0) (t : ℕ) :
    Integrable (fun p => (f p - g p)⁺) (bose t) :=
  ((f - g) ⊔ 0).integrable_bose ((persist h).mono fun _ hp =>
    posPart_eq_zero.mpr (sub_nonpos.mpr hp.le)) t

lemma Trial.spectrum_le (q s τ) : spectrum q s τ ≤ spectrum 0 0 τ := by
  apply Measure.map_mono
  · apply withDensity_mono
    refine .of_forall fun z => ENNReal.ofReal_le_ofReal ?_
    unfold slice kernel
    exact (KernelAPI.scaled_le_starBeta ..).trans_eq (by simp [scaled])
  · fun_prop

end OAI.NumberTheory.HeckeWeil.Prism
