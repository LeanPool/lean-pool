/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.HigherHarmonics

/-!
# Derivatives of the higher-dimensional examples
-/

@[expose] public section

noncomputable section
namespace Extremal
open ComplexConjugate ForgetDB.Harmonics.Signed.Gichev.Higher
variable {f g : ℝ → ℂ} {a b : ℂ} {d : ℕ}

lemma realPart (h : HasDerivAt f a 0) : HasDerivAt (fun t => (f t).re) a.re 0 :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h

lemma imagPart (h : HasDerivAt f a 0) : HasDerivAt (fun t => (f t).im) a.im 0 :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h

lemma barDeriv (h : HasDerivAt f a 0) : HasDerivAt (fun t => conj (f t)) (conj a) 0 :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

lemma mkDeriv {s x : ℝ → ℝ} {a b : ℝ} (hs : HasDerivAt s a 0) (hx : HasDerivAt x b 0) :
    HasDerivAt (fun t => (⟨s t, x t⟩ : ℂ)) (⟨a, b⟩ : ℂ) 0 := by
  simp only [Complex.mk_eq_add_mul_I]
  exact hs.ofReal_comp.add (hx.ofReal_comp.mul_const Complex.I)

lemma auxDeriv {s v x : ℝ → ℝ} {a b c : ℝ} (hd : 0 < d)
    (hs : HasDerivAt s a 0) (hv : HasDerivAt v b 0) (hx : HasDerivAt x c 0)
    (es : s 0 = 0) (ex : x 0 = 0) (ev : v 0 ^ 2 = 1) :
    HasDerivAt (fun t => aux (2 * d + 1) (s t) (v t) (x t)) a 0 := by
  have H := (realPart ((mkDeriv hs hx).pow (2 * d + 1))).add
    (hs.mul (realPart ((mkDeriv hv hx).pow (2 * d))))
  have he (r : ℝ) : (⟨r, 0⟩ : ℂ) = r := rfl
  change HasDerivAt _ _ _ at H
  have ht : (v 0 : ℂ) ^ (2 * d) = 1 := by
    rw [←Complex.ofReal_pow, pow_mul, ev, one_pow, Complex.ofReal_one]
  simp only [es, ex, he, Complex.ofReal_zero, Nat.add_sub_cancel,
    zero_pow (show 2 * d ≠ 0 by omega), ht, Pi.pow_apply, Complex.one_re,
    zero_mul, mul_zero, mul_one, Complex.zero_re, zero_add, add_zero] at H
  exact H

lemma splitJet (hd : 0 < d) (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (ef : f 0 = 0) (eg : g 0 ≠ 0)
    (hu : HasDerivAt (fun t => (pair d 1 (f t) (g t)).re) 0 0)
    (hv : HasDerivAt (fun t => (pair d 1 (f t) (g t)).im) 0 0) :
    a = 0 := by
  have H := (hf.pow (2 * d + 1)).add ((barDeriv hf).mul (hg.pow (2 * d)))
  simp only [ef, Nat.add_sub_cancel, zero_pow (show 2 * d ≠ 0 by omega), map_zero,
    mul_zero, zero_mul, zero_add, add_zero] at H
  simp only [pair, pow_one] at hu hv
  have hz : conj a * g 0 ^ (2 * d) = 0 :=
    Complex.ext ((realPart H).unique hu) ((imagPart H).unique hv)
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp
    ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ eg))

lemma poleJet (hd : 0 < d) (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (ef : f 0 = 0) (eu : (g 0).re = 0) (ev : (g 0).im ^ 2 = 1)
    (hu : HasDerivAt (fun t => third d 1 (f t) (g t)) 0 0) : b.re = 0 := by
  have ph := imagPart ((hf.pow (d + 1)).mul ((barDeriv hg).pow d))
  simp only [Pi.pow_apply, ef, Nat.add_sub_cancel, zero_pow hd.ne', zero_pow (Nat.succ_ne_zero d),
    zero_mul, mul_zero, zero_add, Complex.zero_im] at ph
  have hh := ph.add ((auxDeriv hd (realPart hg) (imagPart hg)
    (realPart hf) eu (by simp [ef]) ev).div_const ((2 : ℝ) ^ (2 * d + 1 + 2)))
  have he := hh.unique hu
  rw [zero_add, div_eq_zero_iff] at he
  exact he.resolve_right (by positivity)
end Extremal
