/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.CompactQuantization
public import LeanPool.AtiyahSinger.Analysis.LocalComposition

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact raw quantization with a fixed input cutoff

Public module ID: M2304.

Sources: SG III.3.10–3.11 and the original Fourier convention of LocalAdjoint.
SG means H. Blaine Lawson, Jr. and Marie-Louise Michelsohn, *Spin Geometry*
(Princeton University Press, 1989). These are supplementary exact interfaces for
that calculus, using the original quantize, adjointAmplitude and compositionSymbol.

A raw symbol with compact spatial support has compact output support. The
adjoint amplitude with the specified χ corresponds to that same raw operator
with multiplication by χ on its input. Its full pairing and exact composition
are retained below. An internally chosen scalar plateau proves an auxiliary
integrability fact; the supplied χ has no normalization at the coordinate origin.

The statements cover arbitrary real orders, independent rectangular fiber ranks,
zero dimension and empty supports. Their exact input cutoff must be accounted
for before applying an operator estimate to a raw composition.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open MeasureTheory
open scoped ContDiff SchwartzMap

variable {n r q s t : ℕ}

-- Use the original two integrable Fourier pairings at the same real-order symbol.
/-- The actual adjoint amplitude is the formal adjoint of the raw operator with input χ. -/
theorem isSchwartzFormalAdjoint_quantize_mulCutoff (m : ℝ) (p : SymbolFunction n r q)
    (hp : IsSymbol Set.univ m p) (hpSupp : HasCompactSupport p)
    (χ : EuclideanSpace ℝ (Fin n) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) :
    IsSchwartzFormalAdjoint
      ((quantizeSchwartz m p hp hpSupp).comp
        (SchwartzMap.smulLeftCLM (EuclideanSpace ℂ (Fin r)) (fun x ↦ (χ x : ℂ))))
      (amplitudeOperator m (adjointAmplitude χ p)
        (isAmplitude_adjointAmplitude m p hp χ hχ)
        (hasCompactSupport_adjointAmplitude p hpSupp χ hcχ)) := by
  intro u v
  simp only [ContinuousLinearMap.comp_apply, quantizeSchwartz_apply, amplitudeOperator_apply]
  exact integral_adjointAmplitude_pairing m p hp hpSupp χ hχ hcχ u v

/-- The original reduced composition is the raw composition with its specified input cutoff. -/
theorem quantize_compositionSymbol_mulCutoff (l m : ℝ)
    (p : SymbolFunction n s t) (q : SymbolFunction n r s)
    (hp : IsSymbol Set.univ l p) (hq : IsSymbol Set.univ m q)
    (hpSupp : HasCompactSupport p) (hqSupp : HasCompactSupport q)
    (χ : EuclideanSpace ℝ (Fin n) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ)
    (u : 𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin r)))
    (x : EuclideanSpace ℝ (Fin n)) :
    quantize (compositionSymbol χ p q) u x =
      quantize p ((quantizeSchwartz m q hq hqSupp)
        (SchwartzMap.smulLeftCLM (EuclideanSpace ℂ (Fin r)) (fun y ↦ (χ y : ℂ)) u)) x := by
  /- The actual cutoff right operator Q has the actual adjoint amplitude A. Its full
  pairing identifies FourierSG(Q u) with the original right-symbol Fourier expression.
  The same two ordered integrals then give the exact left-right amplitude reduction.
  No compact input support is inferred for either raw symbol operator. -/
  let Q := (quantizeSchwartz m q hq hqSupp).comp
    (SchwartzMap.smulLeftCLM (EuclideanSpace ℂ (Fin r)) (fun y ↦ (χ y : ℂ)))
  let a := adjointSymbol χ q
  let A := amplitudeOperator m (adjointAmplitude χ q)
    (isAmplitude_adjointAmplitude m q hq χ hχ)
    (hasCompactSupport_adjointAmplitude q hqSupp χ hcχ)
  have ha : IsSymbol Set.univ m a := isSymbol_adjointSymbol m q hq hqSupp χ hχ hcχ
  have haSupp : HasCompactSupport a :=
    hcχ.of_isClosed_subset (isClosed_tsupport _) (tsupport_adjointSymbol_subset χ q)
  have hb : IsSymbol Set.univ m (symbolAdjoint a) := ha.symbolAdjoint isOpen_univ
  have hbSupp : HasCompactSupport (symbolAdjoint a) := by
    simpa only [HasCompactSupport, tsupport_symbolAdjoint] using haSupp
  have hA (v : 𝓢(EuclideanSpace ℝ (Fin n), EuclideanSpace ℂ (Fin s)))
      (z : EuclideanSpace ℝ (Fin n)) : A v z = quantize a v z := by
    rw [amplitudeOperator_apply]
    exact (congrFun (quantize_amplitudeSymbol m (adjointAmplitude χ q)
      (isAmplitude_adjointAmplitude m q hq χ hχ)
      (hasCompactSupport_adjointAmplitude q hqSupp χ hcχ) v) z).symm
  have hQA : IsSchwartzFormalAdjoint Q A :=
    isSchwartzFormalAdjoint_quantize_mulCutoff m q hq hqSupp χ hχ hcχ
  -- Identify the Fourier transform of this same Q u through the full actual adjoint pairing.
  have hfourier (ξ : EuclideanSpace ℝ (Fin n)) :
      fourierSG (Q u) ξ = rightSymbolFourierApply (symbolAdjoint a) u ξ :=
    fourierSG_eq_rightSymbolFourierApply m a ha haSupp Q A hA hQA u ξ
  have hreduce := quantize_amplitudeSymbol (l + m) (leftRightAmplitude p (symbolAdjoint a))
    (isAmplitude_leftRightAmplitude l m p _ hp hb)
    (hasCompactSupport_leftRightAmplitude p _ hpSupp hbSupp) u
  calc
    _ = amplitudeApply (leftRightAmplitude p (symbolAdjoint a)) u x := congrFun hreduce x
    _ = quantize p (Q u) x := by
      unfold amplitudeApply quantize
      congr 1
      apply integral_congr_ae
      filter_upwards with ξ
      rw [hfourier]
      unfold rightSymbolFourierApply
      -- The actual right-symbol integrand is integrable at every fixed frequency.
      rw [← (p x ξ).integral_comp_comm
        (integrable_rightSymbolFourierApply m _ hb hbSupp u ξ), ← integral_smul]
      apply integral_congr_ae
      filter_upwards with y
      have hphase : Complex.exp (Complex.I * (inner ℝ (x - y) ξ : ℂ)) =
          Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
            Complex.exp (-Complex.I * (inner ℝ y ξ : ℂ)) := by
        rw [← Complex.exp_add, inner_sub_left]
        congr 1
        push_cast
        ring
      simp only [leftRightAmplitude, ContinuousLinearMap.comp_apply, hphase, mul_smul, map_smul]

end AtiyahSinger
