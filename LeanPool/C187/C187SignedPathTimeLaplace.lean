/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PathLaplaceReal
public import LeanPool.C187.C187SignedPathGraph
public import LeanPool.C187.C187PhysicalCutoffWeakBridge
public import LeanPool.C187.C187BrownianSignedTerminal

/-! The exact signed path Laplace transform at a bounded cutoff. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace C187.PassB

variable {L : ℕ}
local notation "X" => KatoConfiguration L

/-- At a discount above the potential bound, the literal path evolution and
the real signed weak path transform have the same scalar time integral. -/
theorem configRealSignedPathLaplace_eq_integral {W F : X → ℝ}
    (hW : Measurable W) {B d : ℝ} (hWbound : ∀ a, |W a| ≤ B) (hd : B < d)
    (hF : Measurable F) {A : ℝ} (hFbound : ∀ a, |F a| ≤ A) (hFi : Integrable F)
    (a : X) :
    configRealSignedPathLaplace W F d a =
      ∫ t in Ioi (0 : ℝ), Real.exp (-d * t) * continuousConfigBrownianFeynmanKacValue a t W F := by
  let P (x : X) := ENNReal.ofReal (F x)
  let M (x : X) := ENNReal.ofReal (-F x)
  have hp (x : X) : P x ≤ ENNReal.ofReal A :=
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hFbound x))
  have hm (x : X) : M x ≤ ENNReal.ofReal A :=
    ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hFbound x))
  have hP : Measurable P := hF.ennreal_ofReal
  have hM : Measurable M := hF.neg.ennreal_ofReal
  have hpf := configSignedPathLaplace_ne_top hW hWbound hd hP ENNReal.ofReal_ne_top hp
    (lintegral_ofReal_terminal_ne_top hFi) a
  have hmf := configSignedPathLaplace_ne_top hW hWbound hd hM ENNReal.ofReal_ne_top hm
    (lintegral_ofReal_terminal_ne_top hFi.neg) a
  have hPtime := configSignedPathLaplace_real a hW hP (fun _ => ENNReal.ofReal_ne_top) d hpf
  have hMtime := configSignedPathLaplace_real a hW hM (fun _ => ENNReal.ofReal_ne_top) d hmf
  unfold configRealSignedPathLaplace
  change (configSignedPathLaplace W P d a).toReal - (configSignedPathLaplace W M d a).toReal = _
  rw [hPtime.2, hMtime.2, ← integral_sub hPtime.1 hMtime.1]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change Real.exp (-d * t) * continuousConfigBrownianFeynmanKacValue a t W (ENNReal.toReal ∘ P) -
    Real.exp (-d * t) * continuousConfigBrownianFeynmanKacValue a t W (ENNReal.toReal ∘ M) = _
  have hPeq : (ENNReal.toReal ∘ P) = fun x => max (F x) 0 := by
    funext x
    exact ENNReal.toReal_ofReal'
  have hMeq : (ENNReal.toReal ∘ M) = fun x => max (-F x) 0 := by
    funext x
    exact ENNReal.toReal_ofReal'
  rw [hPeq, hMeq, ← mul_sub,
    ← continuousConfigBrownianFeynmanKacValue_signedParts hW hWbound hF hFbound a ht.le]

end C187.PassB
