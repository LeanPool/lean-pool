/-
Copyright (c) 2026 The Erdos36LowerBound Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.Erdos36LowerBound.Embedding
public import LeanPool.Erdos36LowerBound.TrigBounds
public import LeanPool.Erdos36LowerBound.Regime2Bin0Cert
public import LeanPool.Erdos36LowerBound.Regime2Bin1Cert
public import LeanPool.Erdos36LowerBound.Regime2Bin2Cert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Regime II Lower Bound (`81/25000 ≤ μ_f ≤ 11/50`)

Bridges the pure-kernel fixed-point trigonometric certificates (`Regime2Bin0Cert`,
`Regime2Bin1Cert`, `Regime2Bin2Cert`) with `TrigBounds` and `Embedding` to prove
`38058 / 100000 ≤ MaxOverlap A B / N` on `[81/25000, 11/50]`.
-/

@[expose] public section

open MeasureTheory Set
open Erdos36.TrigBounds Erdos36.Regime2Eval

namespace Erdos36.Regime2

/-! ### 1. Real Witness Function `W`, Antiderivative `F`, and Derivatives `W'`, `W''` -/

/-- Decode the constant coefficient of the Regime II weight. -/
noncomputable def c0R (bin : BinData) : ℝ := (bin.c0Num : ℝ) / (CDEN : ℝ)
/-- Decode the linear coefficient of the Regime II weight. -/
noncomputable def c1R (bin : BinData) : ℝ := (bin.c1Num : ℝ) / (CDEN : ℝ)
/-- Decode the quadratic coefficient of the Regime II weight. -/
noncomputable def c2R (bin : BinData) : ℝ := (bin.c2Num : ℝ) / (CDEN : ℝ)

/-- Interpret a stored frequency as a rational or an integer multiple of π. -/
noncomputable def xiR (it : FreqItem) : ℝ :=
  if it.isPiMult then (it.xiNum : ℝ) * Real.pi else (it.xiNum : ℝ) / (XIDEN : ℝ)

/-- Decode the amplitude of a frequency term. -/
noncomputable def lamR (it : FreqItem) : ℝ := (it.lamNum : ℝ) / (CDEN : ℝ)
/-- Decode the sine multiplier of a frequency term. -/
noncomputable def alphaR (it : FreqItem) : ℝ := (it.alphaNum : ℝ) / (CDEN : ℝ)

/-- The sine series at the integer multiples of π. -/
noncomputable def gamW : List (Nat × Int) → ℝ → ℝ
  | [], _ => 0
  | (m, g) :: rest, t => ((g : ℝ) / (CDEN : ℝ)) * Real.sin ((m : ℝ) * Real.pi * t) + gamW rest t

/-- An antiderivative of the sine series at positive frequencies. -/
noncomputable def gamF : List (Nat × Int) → ℝ → ℝ
  | [], _ => 0
  | (m, g) :: rest, t =>
      -((g : ℝ) / ((CDEN : ℝ) * (m : ℝ) * Real.pi)) * Real.cos ((m : ℝ) * Real.pi * t) + gamF rest t

/-- The first derivative of the sine series. -/
noncomputable def gamW' : List (Nat × Int) → ℝ → ℝ
  | [], _ => 0
  | (m, g) :: rest, t =>
      ((g : ℝ) / (CDEN : ℝ)) * ((m : ℝ) * Real.pi) * Real.cos ((m : ℝ) * Real.pi * t) + gamW' rest t

/-- The second derivative of the sine series. -/
noncomputable def gamW'' : List (Nat × Int) → ℝ → ℝ
  | [], _ => 0
  | (m, g) :: rest, t =>
      -((g : ℝ) / (CDEN : ℝ)) * ((m : ℝ) * Real.pi) ^ 2 * Real.sin ((m : ℝ) * Real.pi * t) + gamW''
        rest t

/-- The weighted sine-and-cosine terms from the frequency list. -/
noncomputable def freqW : List FreqItem → ℝ → ℝ
  | [], _ => 0
  | it :: rest, t =>
      -lamR it * (Real.cos (xiR it * t) - alphaR it * Real.sin (xiR it * t)) + freqW rest t

/-- An antiderivative of the terms at positive frequencies. -/
noncomputable def freqF : List FreqItem → ℝ → ℝ
  | [], _ => 0
  | it :: rest, t =>
      -(lamR it / xiR it) * (Real.sin (xiR it * t) + alphaR it * Real.cos (xiR it * t)) + freqF
        rest t

/-- The first derivative of the terms from the frequency list. -/
noncomputable def freqW' : List FreqItem → ℝ → ℝ
  | [], _ => 0
  | it :: rest, t =>
      lamR it * xiR it * (Real.sin (xiR it * t) + alphaR it * Real.cos (xiR it * t)) + freqW' rest t

/-- The second derivative of the terms from the frequency list. -/
noncomputable def freqW'' : List FreqItem → ℝ → ℝ
  | [], _ => 0
  | it :: rest, t =>
      lamR it * (xiR it) ^ 2 * (Real.cos (xiR it * t) - alphaR it * Real.sin (xiR it * t)) +
        freqW'' rest t

/-- The real certificate weight for a Regime II moment range. -/
noncomputable def WFun (bin : BinData) (t : ℝ) : ℝ :=
  c0R bin + c1R bin * t + c2R bin * t ^ 2 + gamW bin.gamSin t + freqW bin.freqs t

/-- An antiderivative of the real certificate weight. -/
noncomputable def FFun (bin : BinData) (t : ℝ) : ℝ :=
  c0R bin * t + c1R bin * t ^ 2 / 2 + c2R bin * t ^ 3 / 3 + gamF bin.gamSin t + freqF bin.freqs t

/-- The first derivative of the real certificate weight. -/
noncomputable def WFun' (bin : BinData) (t : ℝ) : ℝ :=
  c1R bin + 2 * c2R bin * t + gamW' bin.gamSin t + freqW' bin.freqs t

/-- The second derivative of the real certificate weight. -/
noncomputable def WFun'' (bin : BinData) (t : ℝ) : ℝ :=
  2 * c2R bin + gamW'' bin.gamSin t + freqW'' bin.freqs t

private lemma TS_pos : (0 : ℝ) < (TS : ℝ) := by unfold TS; norm_num
private lemma D2_pos : (0 : ℝ) < (D2 : ℝ) := by unfold D2; norm_num
private lemma CDEN_pos : (0 : ℝ) < (CDEN : ℝ) := by unfold CDEN; norm_num
private lemma XIDEN_pos : (0 : ℝ) < (XIDEN : ℝ) := by unfold XIDEN; norm_num

private lemma xiR_pos {it : FreqItem} (hxi : 0 < it.xiNum) : 0 < xiR it := by
  unfold xiR
  have h1 : (0 : ℝ) < (it.xiNum : ℝ) := by exact_mod_cast hxi
  split_ifs
  · exact mul_pos h1 Real.pi_pos
  · exact div_pos h1 XIDEN_pos

private lemma hasDerivAt_sin_mul (a t : ℝ) :
    HasDerivAt (fun x => Real.sin (a * x)) (a * Real.cos (a * t)) t := by
  have h1 : HasDerivAt (fun x => a * x) a t := by simpa using (hasDerivAt_id' t).const_mul a
  have h2 := (Real.hasDerivAt_sin (a * t)).comp t h1
  rwa [mul_comm] at h2

private lemma hasDerivAt_cos_mul (a t : ℝ) :
    HasDerivAt (fun x => Real.cos (a * x)) (-a * Real.sin (a * t)) t := by
  have h1 : HasDerivAt (fun x => a * x) a t := by simpa using (hasDerivAt_id' t).const_mul a
  have h2 := (Real.hasDerivAt_cos (a * t)).comp t h1
  have hval : -Real.sin (a * t) * a = -a * Real.sin (a * t) := by ring
  rwa [hval] at h2

private lemma hasDerivAt_gamF (gs : List (Nat × Int)) (hpos : ∀ p ∈ gs, 0 < p.1) (t : ℝ) :
    HasDerivAt (gamF gs) (gamW gs t) t := by
  induction gs with
  | nil => simpa [gamF, gamW] using hasDerivAt_const t (0 : ℝ)
  | cons hd tl ih =>
    rcases hd with ⟨m, g⟩
    have hm : 0 < m := hpos (m, g) (List.mem_cons_self ..)
    have htl := ih fun p hp => hpos p (List.mem_cons_of_mem _ hp)
    have hhead : HasDerivAt (fun x => -((g : ℝ) / ((CDEN : ℝ) * (m : ℝ) * Real.pi)) * Real.cos ((m
      : ℝ) * Real.pi * x))
        (((g : ℝ) / (CDEN : ℝ)) * Real.sin ((m : ℝ) * Real.pi * t)) t := by
      have hd := (hasDerivAt_cos_mul ((m : ℝ) * Real.pi) t).const_mul
        (-((g : ℝ) / ((CDEN : ℝ) * (m : ℝ) * Real.pi)))
      have hmne : (m : ℝ) ≠ 0 := by positivity
      have hne1 : (CDEN : ℝ) ≠ 0 := CDEN_pos.ne'
      have hne2 : Real.pi ≠ 0 := Real.pi_ne_zero
      have hval : -((g : ℝ) / ((CDEN : ℝ) * (m : ℝ) * Real.pi)) *
          (-((m : ℝ) * Real.pi) * Real.sin ((m : ℝ) * Real.pi * t)) =
          ((g : ℝ) / (CDEN : ℝ)) * Real.sin ((m : ℝ) * Real.pi * t) := by
        field_simp
      rwa [hval] at hd
    exact hhead.fun_add htl

private lemma hasDerivAt_gamW (gs : List (Nat × Int)) (t : ℝ) :
    HasDerivAt (gamW gs) (gamW' gs t) t := by
  induction gs with
  | nil => simpa [gamW, gamW'] using hasDerivAt_const t (0 : ℝ)
  | cons hd tl ih =>
    rcases hd with ⟨m, g⟩
    have hhead : HasDerivAt (fun x => ((g : ℝ) / (CDEN : ℝ)) * Real.sin ((m : ℝ) * Real.pi * x))
        (((g : ℝ) / (CDEN : ℝ)) * ((m : ℝ) * Real.pi) * Real.cos ((m : ℝ) * Real.pi * t)) t := by
      have hd := (hasDerivAt_sin_mul ((m : ℝ) * Real.pi) t).const_mul ((g : ℝ) / (CDEN : ℝ))
      have hval : (g : ℝ) / (CDEN : ℝ) * ((m : ℝ) * Real.pi * Real.cos ((m : ℝ) * Real.pi * t)) =
          (g : ℝ) / (CDEN : ℝ) * ((m : ℝ) * Real.pi) * Real.cos ((m : ℝ) * Real.pi * t) := by ring
      rwa [hval] at hd
    exact hhead.fun_add ih

private lemma hasDerivAt_gamW' (gs : List (Nat × Int)) (t : ℝ) :
    HasDerivAt (gamW' gs) (gamW'' gs t) t := by
  induction gs with
  | nil => simpa [gamW', gamW''] using hasDerivAt_const t (0 : ℝ)
  | cons hd tl ih =>
    rcases hd with ⟨m, g⟩
    have hhead : HasDerivAt (fun x => ((g : ℝ) / (CDEN : ℝ)) * ((m : ℝ) * Real.pi) * Real.cos ((m :
      ℝ) * Real.pi * x))
        (-((g : ℝ) / (CDEN : ℝ)) * ((m : ℝ) * Real.pi) ^ 2 * Real.sin ((m : ℝ) * Real.pi * t)) t :=
          by
      have hd := (hasDerivAt_cos_mul ((m : ℝ) * Real.pi) t).const_mul
        (((g : ℝ) / (CDEN : ℝ)) * ((m : ℝ) * Real.pi))
      have hval : (g : ℝ) / (CDEN : ℝ) * ((m : ℝ) * Real.pi) *
          (-((m : ℝ) * Real.pi) * Real.sin ((m : ℝ) * Real.pi * t)) =
          -((g : ℝ) / (CDEN : ℝ)) * ((m : ℝ) * Real.pi) ^ 2 * Real.sin ((m : ℝ) * Real.pi * t) :=
            by ring
      rwa [hval] at hd
    exact hhead.fun_add ih

private lemma hasDerivAt_freqF (fs : List FreqItem) (hpos : ∀ f ∈ fs, 0 < f.xiNum) (t : ℝ) :
    HasDerivAt (freqF fs) (freqW fs t) t := by
  induction fs with
  | nil => simpa [freqF, freqW] using hasDerivAt_const t (0 : ℝ)
  | cons it tl ih =>
    have hxi : 0 < xiR it := xiR_pos (hpos it (List.mem_cons_self ..))
    have htl := ih fun f hf => hpos f (List.mem_cons_of_mem _ hf)
    have hhead : HasDerivAt
        (fun x => -(lamR it / xiR it) * (Real.sin (xiR it * x) + alphaR it * Real.cos (xiR it * x)))
        (-lamR it * (Real.cos (xiR it * t) - alphaR it * Real.sin (xiR it * t))) t := by
      have hd := ((hasDerivAt_sin_mul (xiR it) t).fun_add
        ((hasDerivAt_cos_mul (xiR it) t).const_mul (alphaR it))).const_mul (-(lamR it / xiR it))
      have hne : xiR it ≠ 0 := hxi.ne'
      have hval : -(lamR it / xiR it) *
          (xiR it * Real.cos (xiR it * t) + alphaR it * (-xiR it * Real.sin (xiR it * t))) =
          -lamR it * (Real.cos (xiR it * t) - alphaR it * Real.sin (xiR it * t)) := by
        field_simp; ring
      rwa [hval] at hd
    exact hhead.fun_add htl

private lemma hasDerivAt_freqW (fs : List FreqItem) (t : ℝ) :
    HasDerivAt (freqW fs) (freqW' fs t) t := by
  induction fs with
  | nil => simpa [freqW, freqW'] using hasDerivAt_const t (0 : ℝ)
  | cons it tl ih =>
    have hhead : HasDerivAt
        (fun x => -lamR it * (Real.cos (xiR it * x) - alphaR it * Real.sin (xiR it * x)))
        (lamR it * xiR it * (Real.sin (xiR it * t) + alphaR it * Real.cos (xiR it * t))) t := by
      have hd := ((hasDerivAt_cos_mul (xiR it) t).fun_sub
        ((hasDerivAt_sin_mul (xiR it) t).const_mul (alphaR it))).const_mul (-lamR it)
      have hval : -lamR it *
          (-xiR it * Real.sin (xiR it * t) - alphaR it * (xiR it * Real.cos (xiR it * t))) =
          lamR it * xiR it * (Real.sin (xiR it * t) + alphaR it * Real.cos (xiR it * t)) := by ring
      rwa [hval] at hd
    exact hhead.fun_add ih

private lemma hasDerivAt_freqW' (fs : List FreqItem) (t : ℝ) :
    HasDerivAt (freqW' fs) (freqW'' fs t) t := by
  induction fs with
  | nil => simpa [freqW', freqW''] using hasDerivAt_const t (0 : ℝ)
  | cons it tl ih =>
    have hhead : HasDerivAt
        (fun x => lamR it * xiR it * (Real.sin (xiR it * x) + alphaR it * Real.cos (xiR it * x)))
        (lamR it * (xiR it) ^ 2 * (Real.cos (xiR it * t) - alphaR it * Real.sin (xiR it * t))) t :=
          by
      have hd := ((hasDerivAt_sin_mul (xiR it) t).fun_add
        ((hasDerivAt_cos_mul (xiR it) t).const_mul (alphaR it))).const_mul (lamR it * xiR it)
      have hval : lamR it * xiR it *
          (xiR it * Real.cos (xiR it * t) + alphaR it * (-xiR it * Real.sin (xiR it * t))) =
          lamR it * (xiR it) ^ 2 * (Real.cos (xiR it * t) - alphaR it * Real.sin (xiR it * t)) :=
            by ring
      rwa [hval] at hd
    exact hhead.fun_add ih

private lemma hasDerivAt_FFun (bin : BinData)
    (hgam : ∀ p ∈ bin.gamSin, 0 < p.1) (hfreq : ∀ f ∈ bin.freqs, 0 < f.xiNum) (t : ℝ) :
    HasDerivAt (FFun bin) (WFun bin t) t := by
  have hp1 : HasDerivAt (fun x => c0R bin * x) (c0R bin) t := by
    simpa using (hasDerivAt_id' t).const_mul (c0R bin)
  have hp2 : HasDerivAt (fun x => c1R bin * x ^ 2 / 2) (c1R bin * t) t := by
    have hd := ((HasDerivAt.pow (hasDerivAt_id' t) 2).const_mul (c1R bin)).div_const 2
    have hval : c1R bin * (((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1) / 2 = c1R bin * t := by push_cast; ring
    rwa [hval] at hd
  have hp3 : HasDerivAt (fun x => c2R bin * x ^ 3 / 3) (c2R bin * t ^ 2) t := by
    have hd := ((HasDerivAt.pow (hasDerivAt_id' t) 3).const_mul (c2R bin)).div_const 3
    have hval : c2R bin * (((3 : ℕ) : ℝ) * t ^ (3 - 1) * 1) / 3 = c2R bin * t ^ 2 := by
      push_cast
      ring
    rwa [hval] at hd
  exact (((hp1.fun_add hp2).fun_add hp3).fun_add (hasDerivAt_gamF bin.gamSin hgam t)).fun_add
    (hasDerivAt_freqF bin.freqs hfreq t)

private lemma hasDerivAt_WFun (bin : BinData) (t : ℝ) :
    HasDerivAt (WFun bin) (WFun' bin t) t := by
  have hp : HasDerivAt (fun x => c0R bin + c1R bin * x + c2R bin * x ^ 2) (c1R bin + 2 * c2R bin *
    t) t := by
    have h1 := (hasDerivAt_const t (c0R bin)).fun_add ((hasDerivAt_id' t).const_mul (c1R bin))
    have h2 := (HasDerivAt.pow (hasDerivAt_id' t) 2).const_mul (c2R bin)
    have hd := h1.fun_add h2
    have hval : 0 + c1R bin * 1 + c2R bin * (((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1) =
        c1R bin + 2 * c2R bin * t := by push_cast; ring
    rwa [hval] at hd
  exact (hp.fun_add (hasDerivAt_gamW bin.gamSin t)).fun_add (hasDerivAt_freqW bin.freqs t)

private lemma hasDerivAt_WFun' (bin : BinData) (t : ℝ) :
    HasDerivAt (WFun' bin) (WFun'' bin t) t := by
  have hp : HasDerivAt (fun x => c1R bin + 2 * c2R bin * x) (2 * c2R bin) t := by
    have hd := (hasDerivAt_const t (c1R bin)).fun_add ((hasDerivAt_id' t).const_mul (2 * c2R bin))
    have hval : 0 + 2 * c2R bin * 1 = 2 * c2R bin := by ring
    rwa [hval] at hd
  exact (hp.fun_add (hasDerivAt_gamW' bin.gamSin t)).fun_add (hasDerivAt_freqW' bin.freqs t)

private lemma continuous_WFun (bin : BinData) : Continuous (WFun bin) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_WFun bin t).continuousAt

/-! ### 2. Pure-Integer Floor/Ceil & Interval Soundness Lemmas -/

private lemma ediv_floor_le (a b : Int) (hb : 0 < b) :
    ((a / b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  (ediv_bounds_real a b hb).1

private lemma div_le_ediv_ceil (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : Int) : ℝ) := by
  have hmod : (a + b - 1) % b < b := Int.emod_lt_of_pos (a + b - 1) hb
  have hdiv : b * ((a + b - 1) / b) + (a + b - 1) % b = a + b - 1 := by
    linarith [Int.emod_add_mul_ediv (a + b - 1) b]
  have hint : a ≤ b * ((a + b - 1) / b) := by omega
  have hreal : (a : ℝ) ≤ (b : ℝ) * (((a + b - 1) / b : Int) : ℝ) := by exact_mod_cast hint
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hb_pos]; linarith

private lemma scaleIntInterval_sound (num den lo hi : Int) (hden : 0 < den) {x : ℝ}
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    ((scaleIntInterval num den lo hi).1 : ℝ) ≤ ((num : ℝ) / (den : ℝ)) * x ∧
    ((num : ℝ) / (den : ℝ)) * x ≤ ((scaleIntInterval num den lo hi).2 : ℝ) := by
  unfold scaleIntInterval
  dsimp only
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hprod : ((min (num * lo) (num * hi) : Int) : ℝ) ≤ (num : ℝ) * x ∧
      (num : ℝ) * x ≤ ((max (num * lo) (num * hi) : Int) : ℝ) := by
    push_cast
    rcases le_or_gt (0 : ℝ) (num : ℝ) with hnn | hneg
    · exact ⟨(min_le_left _ _).trans (by nlinarith), (by nlinarith : (num : ℝ) * x ≤ (num : ℝ) *
        (hi : ℝ)).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (by nlinarith), (by nlinarith : (num : ℝ) * x ≤ (num : ℝ) *
        (lo : ℝ)).trans (le_max_left _ _)⟩
  have hrew : ((num : ℝ) / (den : ℝ)) * x = ((num : ℝ) * x) / (den : ℝ) := by ring
  rw [hrew]
  constructor
  · exact (ediv_floor_le _ _ hden).trans ((div_le_div_iff_of_pos_right hden_pos).mpr hprod.1)
  · exact ((div_le_div_iff_of_pos_right hden_pos).mpr hprod.2).trans (div_le_ediv_ceil _ _ hden)

private lemma divPosInterval_sound (lo hi denLo denHi : Int)
    (hd1 : 0 < denLo) (hd2 : denLo ≤ denHi) {x d : ℝ}
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ))
    (hdlo : (denLo : ℝ) ≤ d) (hdhi : d ≤ (denHi : ℝ)) :
    ((divPosInterval lo hi denLo denHi).1 : ℝ) ≤ x / d ∧
    x / d ≤ ((divPosInterval lo hi denLo denHi).2 : ℝ) := by
  unfold divPosInterval
  dsimp only
  have hdLo_pos : (0 : ℝ) < (denLo : ℝ) := by exact_mod_cast hd1
  have hdHi_pos : (0 : ℝ) < (denHi : ℝ) := by exact_mod_cast lt_of_lt_of_le hd1 hd2
  have hd_pos : 0 < d := lt_of_lt_of_le hdLo_pos hdlo
  have hdenHi_gt : 0 < denHi := lt_of_lt_of_le hd1 hd2
  constructor
  · push_cast
    have h1 : ((lo / denLo : Int) : ℝ) ≤ (lo : ℝ) / (denLo : ℝ) := ediv_floor_le lo denLo hd1
    have h2 : ((lo / denHi : Int) : ℝ) ≤ (lo : ℝ) / (denHi : ℝ) := ediv_floor_le lo denHi hdenHi_gt
    have h3 : (lo : ℝ) / d ≤ x / d := (div_le_div_iff_of_pos_right hd_pos).mpr hlo
    rcases le_or_gt (0 : ℝ) (lo : ℝ) with hnn | hneg
    · have h4 : (lo : ℝ) / (denHi : ℝ) ≤ (lo : ℝ) / d := by
        rw [div_le_div_iff₀ hdHi_pos hd_pos]; nlinarith
      exact (min_le_right _ _).trans (h2.trans (h4.trans h3))
    · have h4 : (lo : ℝ) / (denLo : ℝ) ≤ (lo : ℝ) / d := by
        rw [div_le_div_iff₀ hdLo_pos hd_pos]; nlinarith
      exact (min_le_left _ _).trans (h1.trans (h4.trans h3))
  · push_cast
    have h1 : (hi : ℝ) / (denLo : ℝ) ≤ (((hi + denLo - 1) / denLo : Int) : ℝ) := div_le_ediv_ceil
      hi denLo hd1
    have h2 : (hi : ℝ) / (denHi : ℝ) ≤ (((hi + denHi - 1) / denHi : Int) : ℝ) := div_le_ediv_ceil
      hi denHi hdenHi_gt
    have h3 : x / d ≤ (hi : ℝ) / d := (div_le_div_iff_of_pos_right hd_pos).mpr hhi
    rcases le_or_gt (0 : ℝ) (hi : ℝ) with hnn | hneg
    · have h4 : (hi : ℝ) / d ≤ (hi : ℝ) / (denLo : ℝ) := by
        rw [div_le_div_iff₀ hd_pos hdLo_pos]; nlinarith
      exact (h3.trans (h4.trans h1)).trans (le_max_left _ _)
    · have h4 : (hi : ℝ) / d ≤ (hi : ℝ) / (denHi : ℝ) := by
        rw [div_le_div_iff₀ hd_pos hdHi_pos]; nlinarith
      exact (h3.trans (h4.trans h2)).trans (le_max_right _ _)

private lemma pi_mul_bounds (k : Int) :
    ((min (k * piLo36) (k * piHi36) / D2 : Int) : ℝ) / (TS : ℝ) ≤
      (k : ℝ) * Real.pi / (D2 : ℝ) ∧
    (k : ℝ) * Real.pi / (D2 : ℝ) ≤
      (((max (k * piLo36) (k * piHi36) + D2 - 1) / D2 : Int) : ℝ) / (TS : ℝ) := by
  obtain ⟨hpl, hph⟩ := pi_bounds_36
  have hTS := TS_pos
  have hD2 := D2_pos
  have h1 : (piLo36 : ℝ) ≤ Real.pi * (TS : ℝ) := by rw [← div_le_iff₀ hTS]; exact hpl.le
  have h2 : Real.pi * (TS : ℝ) ≤ (piHi36 : ℝ) := by rw [← le_div_iff₀ hTS]; exact hph.le
  have hs := scaleIntInterval_sound k D2 piLo36 piHi36 (by decide : (0 : Int) < D2) h1 h2
  unfold scaleIntInterval at hs; dsimp only at hs
  have hrew : ((k : ℝ) / (D2 : ℝ)) * (Real.pi * (TS : ℝ)) = ((k : ℝ) * Real.pi / (D2 : ℝ)) * (TS :
    ℝ) := by ring
  rw [hrew] at hs
  constructor
  · rw [div_le_iff₀ hTS]; exact hs.1
  · rw [le_div_iff₀ hTS]; exact hs.2

/-! ### 3. Soundness of `evalNode`, `checkB2`, `checkChunk`, `checkGroupChain`, `checkNumLo` -/

private lemma addGamTerms_sound (tNum : Int) (gs : List (Nat × Int)) (hpos : ∀ p ∈ gs, 0 < p.1)
    (wLo0 wHi0 fLo0 fHi0 : Int) {w0 f0 : ℝ}
    (hwLo : (wLo0 : ℝ) / (TS : ℝ) ≤ w0) (hwHi : w0 ≤ (wHi0 : ℝ) / (TS : ℝ))
    (hfLo : (fLo0 : ℝ) / (TS : ℝ) ≤ f0) (hfHi : f0 ≤ (fHi0 : ℝ) / (TS : ℝ)) :
    let res := addGamTerms tNum gs (wLo0, wHi0, fLo0, fHi0)
    (res.1 : ℝ) / (TS : ℝ) ≤ w0 + gamW gs ((tNum : ℝ) / (D2 : ℝ)) ∧
    w0 + gamW gs ((tNum : ℝ) / (D2 : ℝ)) ≤ (res.2.1 : ℝ) / (TS : ℝ) ∧
    (res.2.2.1 : ℝ) / (TS : ℝ) ≤ f0 + gamF gs ((tNum : ℝ) / (D2 : ℝ)) ∧
    f0 + gamF gs ((tNum : ℝ) / (D2 : ℝ)) ≤ (res.2.2.2 : ℝ) / (TS : ℝ) := by
  induction gs generalizing wLo0 wHi0 fLo0 fHi0 w0 f0 with
  | nil =>
    simp only [addGamTerms, gamW, gamF, add_zero]
    exact ⟨hwLo, hwHi, hfLo, hfHi⟩
  | cons hd tl ih =>
    rcases hd with ⟨m, gnum⟩
    have hm : 0 < m := hpos (m, gnum) (List.mem_cons_self ..)
    have hTS := TS_pos
    have hCDEN := CDEN_pos
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have harg_eq : ((m : ℝ) * Real.pi * ((tNum : ℝ) / (D2 : ℝ))) = (((m : Int) * tNum : Int) : ℝ) *
      Real.pi / (D2 : ℝ) := by
      push_cast; ring
    have hpi := pi_mul_bounds ((m : Int) * tNum)
    rw [← harg_eq] at hpi
    set xLo := min ((m : Int) * tNum * piLo36) ((m : Int) * tNum * piHi36) / D2
    set xHi := (max ((m : Int) * tNum * piLo36) ((m : Int) * tNum * piHi36) + D2 - 1) / D2
    have hsc := sinCosInt_sound hpi.1 hpi.2
    set sc := sinCosInt xLo xHi
    have hs_lo : ((sc.1 - sc.2.2 : Int) : ℝ) ≤ Real.sin ((m : ℝ) * Real.pi * ((tNum : ℝ) / (D2 :
      ℝ))) * (TS : ℝ) := by
      have h1 : (sc.1 : ℝ) / (TS : ℝ) - (sc.2.2 : ℝ) / (TS : ℝ) ≤ Real.sin ((m : ℝ) * Real.pi *
        ((tNum : ℝ) / (D2 : ℝ))) := by
        linarith [(abs_le.mp hsc.1).1]
      push_cast; rw [← sub_div, div_le_iff₀ hTS] at h1; linarith
    have hs_hi : Real.sin ((m : ℝ) * Real.pi * ((tNum : ℝ) / (D2 : ℝ))) * (TS : ℝ) ≤ ((sc.1 +
      sc.2.2 : Int) : ℝ) := by
      have h1 : Real.sin ((m : ℝ) * Real.pi * ((tNum : ℝ) / (D2 : ℝ))) ≤ (sc.1 : ℝ) / (TS : ℝ) +
        (sc.2.2 : ℝ) / (TS : ℝ) := by
        linarith [(abs_le.mp hsc.1).2]
      push_cast; rw [← add_div, le_div_iff₀ hTS] at h1; linarith
    have hc_lo : ((sc.2.1 - sc.2.2 : Int) : ℝ) ≤ Real.cos ((m : ℝ) * Real.pi * ((tNum : ℝ) / (D2 :
      ℝ))) * (TS : ℝ) := by
      have h1 : (sc.2.1 : ℝ) / (TS : ℝ) - (sc.2.2 : ℝ) / (TS : ℝ) ≤ Real.cos ((m : ℝ) * Real.pi *
        ((tNum : ℝ) / (D2 : ℝ))) := by
        linarith [(abs_le.mp hsc.2).1]
      push_cast; rw [← sub_div, div_le_iff₀ hTS] at h1; linarith
    have hc_hi : Real.cos ((m : ℝ) * Real.pi * ((tNum : ℝ) / (D2 : ℝ))) * (TS : ℝ) ≤ ((sc.2.1 +
      sc.2.2 : Int) : ℝ) := by
      have h1 : Real.cos ((m : ℝ) * Real.pi * ((tNum : ℝ) / (D2 : ℝ))) ≤ (sc.2.1 : ℝ) / (TS : ℝ) +
        (sc.2.2 : ℝ) / (TS : ℝ) := by
        linarith [(abs_le.mp hsc.2).2]
      push_cast; rw [← add_div, le_div_iff₀ hTS] at h1; linarith
    have hWterm := scaleIntInterval_sound gnum CDEN (sc.1 - sc.2.2) (sc.1 + sc.2.2) (by decide : (0
      : Int) < CDEN) hs_lo hs_hi
    set tI := scaleIntInterval gnum CDEN (sc.1 - sc.2.2) (sc.1 + sc.2.2)
    have hWlo' : (tI.1 : ℝ) / (TS : ℝ) ≤ ((gnum : ℝ) / (CDEN : ℝ)) * Real.sin ((m : ℝ) * Real.pi *
      ((tNum : ℝ) / (D2 : ℝ))) := by
      rw [div_le_iff₀ hTS]; linarith [hWterm.1]
    have hWhi' : ((gnum : ℝ) / (CDEN : ℝ)) * Real.sin ((m : ℝ) * Real.pi * ((tNum : ℝ) / (D2 : ℝ)))
      ≤ (tI.2 : ℝ) / (TS : ℝ) := by
      rw [le_div_iff₀ hTS]; linarith [hWterm.2]
    -- F term: -gnum / (CDEN * m * pi) * cos = ((-gnum * TS) * (cos * TS)) / (CDEN * m * (pi * TS))
    -- / TS
    obtain ⟨hpl, hph⟩ := pi_bounds_36
    have hdLo_pos : (0 : Int) < CDEN * (m : Int) * piLo36 := by
      have hmI : (0 : Int) < (m : Int) := by exact_mod_cast hm
      have h1 : (0 : Int) < CDEN := by decide
      have h2 : (0 : Int) < piLo36 := by decide
      positivity
    have hd_le : CDEN * (m : Int) * piLo36 ≤ CDEN * (m : Int) * piHi36 := by
      have hmI : (0 : Int) ≤ (m : Int) := by exact_mod_cast hm.le
      have h1 : (0 : Int) ≤ CDEN := by decide
      have h2 : piLo36 ≤ piHi36 := by decide
      exact mul_le_mul_of_nonneg_left h2 (mul_nonneg h1 hmI)
    have hden_lo : ((CDEN * (m : Int) * piLo36 : Int) : ℝ) ≤ (CDEN : ℝ) * (m : ℝ) * (Real.pi * (TS
      : ℝ)) := by
      push_cast
      have : (piLo36 : ℝ) ≤ Real.pi * (TS : ℝ) := by rw [← div_le_iff₀ hTS]; exact hpl.le
      nlinarith [mul_pos hCDEN hmR]
    have hden_hi : (CDEN : ℝ) * (m : ℝ) * (Real.pi * (TS : ℝ)) ≤ ((CDEN * (m : Int) * piHi36 : Int)
      : ℝ) := by
      push_cast
      have : Real.pi * (TS : ℝ) ≤ (piHi36 : ℝ) := by rw [← le_div_iff₀ hTS]; exact hph.le
      nlinarith [mul_pos hCDEN hmR]
    set a1 := (-gnum) * TS * (sc.2.1 - sc.2.2)
    set a2 := (-gnum) * TS * (sc.2.1 + sc.2.2)
    have hnum_b : ((min a1 a2 : Int) : ℝ) ≤ (-(gnum : ℝ) * (TS : ℝ)) * (Real.cos ((m : ℝ) * Real.pi
      * ((tNum : ℝ) / (D2 : ℝ))) * (TS : ℝ)) ∧
        (-(gnum : ℝ) * (TS : ℝ)) * (Real.cos ((m : ℝ) * Real.pi * ((tNum : ℝ) / (D2 : ℝ))) * (TS :
          ℝ)) ≤ ((max a1 a2 : Int) : ℝ) := by
      dsimp only [a1, a2]; push_cast
      rcases le_or_gt (0 : ℝ) (-(gnum : ℝ) * (TS : ℝ)) with hnn | hneg
      · have h1 : -(gnum : ℝ) * (TS : ℝ) * ((sc.2.1 : ℝ) - (sc.2.2 : ℝ)) ≤
            -(gnum : ℝ) * (TS : ℝ) * (Real.cos ((m : ℝ) * Real.pi * ((tNum : ℝ) / (D2 : ℝ))) * (TS
              : ℝ)) :=
          mul_le_mul_of_nonneg_left (by push_cast at hc_lo; linarith) hnn
        have h2 : -(gnum : ℝ) * (TS : ℝ) * (Real.cos ((m : ℝ) * Real.pi * ((tNum : ℝ) / (D2 : ℝ)))
          * (TS : ℝ)) ≤
            -(gnum : ℝ) * (TS : ℝ) * ((sc.2.1 : ℝ) + (sc.2.2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by push_cast at hc_hi; linarith) hnn
        exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
      · have h1 : -(gnum : ℝ) * (TS : ℝ) * ((sc.2.1 : ℝ) + (sc.2.2 : ℝ)) ≤
            -(gnum : ℝ) * (TS : ℝ) * (Real.cos ((m : ℝ) * Real.pi * ((tNum : ℝ) / (D2 : ℝ))) * (TS
              : ℝ)) :=
          mul_le_mul_of_nonpos_left (by push_cast at hc_hi; linarith) hneg.le
        have h2 : -(gnum : ℝ) * (TS : ℝ) * (Real.cos ((m : ℝ) * Real.pi * ((tNum : ℝ) / (D2 : ℝ)))
          * (TS : ℝ)) ≤
            -(gnum : ℝ) * (TS : ℝ) * ((sc.2.1 : ℝ) - (sc.2.2 : ℝ)) :=
          mul_le_mul_of_nonpos_left (by push_cast at hc_lo; linarith) hneg.le
        exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩
    have hFterm := divPosInterval_sound (min a1 a2) (max a1 a2) (CDEN * (m : Int) * piLo36) (CDEN *
      (m : Int) * piHi36)
      hdLo_pos hd_le hnum_b.1 hnum_b.2 hden_lo hden_hi
    set uI := divPosInterval (min a1 a2) (max a1 a2) (CDEN * (m : Int) * piLo36) (CDEN * (m : Int)
      * piHi36)
    have hFrew : (-(gnum : ℝ) * (TS : ℝ)) * (Real.cos ((m : ℝ) * Real.pi * ((tNum : ℝ) / (D2 : ℝ)))
      * (TS : ℝ)) /
        ((CDEN : ℝ) * (m : ℝ) * (Real.pi * (TS : ℝ))) =
        (-((gnum : ℝ) / ((CDEN : ℝ) * (m : ℝ) * Real.pi)) * Real.cos ((m : ℝ) * Real.pi * ((tNum :
          ℝ) / (D2 : ℝ)))) * (TS : ℝ) := by
      have h1 := hCDEN.ne'; have h2 := hmR.ne'; have h3 := Real.pi_ne_zero; have h4 := hTS.ne'
      field_simp
    rw [hFrew] at hFterm
    have hFlo' : (uI.1 : ℝ) / (TS : ℝ) ≤ -((gnum : ℝ) / ((CDEN : ℝ) * (m : ℝ) * Real.pi)) *
      Real.cos ((m : ℝ) * Real.pi * ((tNum : ℝ) / (D2 : ℝ))) := by
      rw [div_le_iff₀ hTS]; exact hFterm.1
    have hFhi' : -((gnum : ℝ) / ((CDEN : ℝ) * (m : ℝ) * Real.pi)) * Real.cos ((m : ℝ) * Real.pi *
      ((tNum : ℝ) / (D2 : ℝ))) ≤ (uI.2 : ℝ) / (TS : ℝ) := by
      rw [le_div_iff₀ hTS]; exact hFterm.2
    have hstep := ih (fun p hp => hpos p (List.mem_cons_of_mem _ hp))
      (wLo0 + tI.1) (wHi0 + tI.2) (fLo0 + uI.1) (fHi0 + uI.2)
      (w0 := w0 + ((gnum : ℝ) / (CDEN : ℝ)) * Real.sin ((m : ℝ) * Real.pi * ((tNum : ℝ) / (D2 :
        ℝ))))
      (f0 := f0 + -((gnum : ℝ) / ((CDEN : ℝ) * (m : ℝ) * Real.pi)) * Real.cos ((m : ℝ) * Real.pi *
        ((tNum : ℝ) / (D2 : ℝ))))
      (by push_cast; rw [add_div]; exact add_le_add hwLo hWlo')
      (by push_cast; rw [add_div]; exact add_le_add hwHi hWhi')
      (by push_cast; rw [add_div]; exact add_le_add hfLo hFlo')
      (by push_cast; rw [add_div]; exact add_le_add hfHi hFhi')
    have hgoal_eq : addGamTerms tNum ((m, gnum) :: tl) (wLo0, wHi0, fLo0, fHi0) =
        addGamTerms tNum tl (wLo0 + tI.1, wHi0 + tI.2, fLo0 + uI.1, fHi0 + uI.2) := by
      simp only [addGamTerms, tI, uI, a1, a2, sc, xLo, xHi]
    rw [hgoal_eq]
    simpa only [gamW, gamF, add_assoc] using hstep

private def freqStep (tNum : Int) (it : FreqItem) : Int × Int × Int × Int :=
  let (xLo, xHi) :=
    if it.isPiMult then
      let k := it.xiNum * tNum
      let a := k * piLo36
      let b := k * piHi36
      (min a b / D2, (max a b + D2 - 1) / D2)
    else
      let v := it.xiNum * tNum * TS
      let den := XIDEN * D2
      (v / den, (v + den - 1) / den)
  let (s, c, e) := sinCosInt xLo xHi
  let (asLo, asHi) := scaleIntInterval it.alphaNum CDEN (s - e) (s + e)
  let (tLo, tHi) := scaleIntInterval (-it.lamNum) CDEN ((c - e) - asHi) ((c + e) - asLo)
  let (acLo, acHi) := scaleIntInterval it.alphaNum CDEN (c - e) (c + e)
  let sumLo := (s - e) + acLo
  let sumHi := (s + e) + acHi
  let (uLo, uHi) :=
    if it.isPiMult then
      let a1 := (-it.lamNum) * TS * sumLo
      let a2 := (-it.lamNum) * TS * sumHi
      divPosInterval (min a1 a2) (max a1 a2) (CDEN * it.xiNum * piLo36) (CDEN * it.xiNum * piHi36)
    else
      scaleIntInterval (-it.lamNum * XIDEN) (CDEN * it.xiNum) sumLo sumHi
  (tLo, tHi, uLo, uHi)

private lemma addFreqTerm_step_sound (tNum : Int) (it : FreqItem) (hxi_int : 0 < it.xiNum) :
    let res := freqStep tNum it
    (res.1 : ℝ) / (TS : ℝ) ≤ -lamR it * (Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ))) - alphaR it *
      Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ)))) ∧
    -lamR it * (Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ))) - alphaR it * Real.sin (xiR it * ((tNum
      : ℝ) / (D2 : ℝ)))) ≤ (res.2.1 : ℝ) / (TS : ℝ) ∧
    (res.2.2.1 : ℝ) / (TS : ℝ) ≤ -(lamR it / xiR it) * (Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ)))
      + alphaR it * Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ)))) ∧
    -(lamR it / xiR it) * (Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ))) + alphaR it * Real.cos (xiR
      it * ((tNum : ℝ) / (D2 : ℝ)))) ≤ (res.2.2.2 : ℝ) / (TS : ℝ) := by
  dsimp only
  unfold freqStep
  dsimp only
  have hTS := TS_pos
  have hD2 := D2_pos
  have hCDEN := CDEN_pos
  have hXIDEN := XIDEN_pos
  have hxiR_pos' : (0 : ℝ) < (it.xiNum : ℝ) := by exact_mod_cast hxi_int
  generalize hxPair :
    (if it.isPiMult then
        let k := it.xiNum * tNum
        let a := k * piLo36
        let b := k * piHi36
        (min a b / D2, (max a b + D2 - 1) / D2)
      else
        let v := it.xiNum * tNum * TS
        let den := XIDEN * D2
        (v / den, (v + den - 1) / den)) = xPair
  rcases xPair with ⟨xLo, xHi⟩
  dsimp only
  have hx_bounds : (xLo : ℝ) / (TS : ℝ) ≤ xiR it * ((tNum : ℝ) / (D2 : ℝ)) ∧
      xiR it * ((tNum : ℝ) / (D2 : ℝ)) ≤ (xHi : ℝ) / (TS : ℝ) := by
    unfold xiR
    cases hb : it.isPiMult
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hxPair ⊢
      rcases hxPair with ⟨rfl, rfl⟩
      have hden : (0 : Int) < XIDEN * D2 := by decide
      have hfl := ediv_floor_le (it.xiNum * tNum * TS) (XIDEN * D2) hden
      have hcl := div_le_ediv_ceil (it.xiNum * tNum * TS) (XIDEN * D2) hden
      have hrew : ((it.xiNum * tNum * TS : Int) : ℝ) / ((XIDEN * D2 : Int) : ℝ) =
          ((it.xiNum : ℝ) / (XIDEN : ℝ) * ((tNum : ℝ) / (D2 : ℝ))) * (TS : ℝ) := by
        push_cast; ring
      rw [hrew] at hfl hcl
      exact ⟨(div_le_iff₀ hTS).mpr hfl, (le_div_iff₀ hTS).mpr hcl⟩
    · simp only [hb, ↓reduceIte, Prod.mk.injEq] at hxPair ⊢
      rcases hxPair with ⟨rfl, rfl⟩
      have hpi := pi_mul_bounds (it.xiNum * tNum)
      have hrew : ((it.xiNum * tNum : Int) : ℝ) * Real.pi / (D2 : ℝ) =
          (it.xiNum : ℝ) * Real.pi * ((tNum : ℝ) / (D2 : ℝ)) := by push_cast; ring
      rwa [hrew] at hpi
  have hsc := sinCosInt_sound hx_bounds.1 hx_bounds.2
  generalize hsc_eq : sinCosInt xLo xHi = sc at hsc ⊢
  rcases sc with ⟨s, c, e⟩
  dsimp only at hsc ⊢
  have hs_lo : ((s - e : Int) : ℝ) ≤ Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ))) * (TS : ℝ) := by
    have h1 : (s : ℝ) / (TS : ℝ) - (e : ℝ) / (TS : ℝ) ≤ Real.sin (xiR it * ((tNum : ℝ) / (D2 :
      ℝ))) := by
      linarith [(abs_le.mp hsc.1).1]
    push_cast; rw [← sub_div, div_le_iff₀ hTS] at h1; linarith
  have hs_hi : Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ))) * (TS : ℝ) ≤ ((s + e : Int) : ℝ) := by
    have h1 : Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ))) ≤ (s : ℝ) / (TS : ℝ) + (e : ℝ) / (TS :
      ℝ) := by
      linarith [(abs_le.mp hsc.1).2]
    push_cast; rw [← add_div, le_div_iff₀ hTS] at h1; linarith
  have hc_lo : ((c - e : Int) : ℝ) ≤ Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ))) * (TS : ℝ) := by
    have h1 : (c : ℝ) / (TS : ℝ) - (e : ℝ) / (TS : ℝ) ≤ Real.cos (xiR it * ((tNum : ℝ) / (D2 :
      ℝ))) := by
      linarith [(abs_le.mp hsc.2).1]
    push_cast; rw [← sub_div, div_le_iff₀ hTS] at h1; linarith
  have hc_hi : Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ))) * (TS : ℝ) ≤ ((c + e : Int) : ℝ) := by
    have h1 : Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ))) ≤ (c : ℝ) / (TS : ℝ) + (e : ℝ) / (TS :
      ℝ) := by
      linarith [(abs_le.mp hsc.2).2]
    push_cast; rw [← add_div, le_div_iff₀ hTS] at h1; linarith
  -- W term
  have has := scaleIntInterval_sound it.alphaNum CDEN (s - e) (s + e) (by decide : (0 : Int) <
    CDEN) hs_lo hs_hi
  generalize has_eq : scaleIntInterval it.alphaNum CDEN (s - e) (s + e) = asI at has ⊢
  rcases asI with ⟨asLo, asHi⟩
  dsimp only at has ⊢
  have hdistW : (Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ))) - alphaR it * Real.sin (xiR it *
    ((tNum : ℝ) / (D2 : ℝ)))) * (TS : ℝ) =
      Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ))) * (TS : ℝ) -
      (it.alphaNum : ℝ) / (CDEN : ℝ) * (Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ))) * (TS : ℝ)) :=
        by
    unfold alphaR; ring
  have hdiff_lo : (((c - e) - asHi : Int) : ℝ) ≤
      (Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ))) - alphaR it * Real.sin (xiR it * ((tNum : ℝ) /
        (D2 : ℝ)))) * (TS : ℝ) := by
    rw [hdistW]; push_cast at hc_lo ⊢; linarith [hc_lo, has.2]
  have hdiff_hi : (Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ))) - alphaR it * Real.sin (xiR it *
    ((tNum : ℝ) / (D2 : ℝ)))) * (TS : ℝ) ≤
      (((c + e) - asLo : Int) : ℝ) := by
    rw [hdistW]; push_cast at hc_hi ⊢; linarith [hc_hi, has.1]
  have hWterm := scaleIntInterval_sound (-it.lamNum) CDEN ((c - e) - asHi) ((c + e) - asLo)
    (by decide : (0 : Int) < CDEN) hdiff_lo hdiff_hi
  generalize hW_eq :
    scaleIntInterval (-it.lamNum) CDEN ((c - e) - asHi) ((c + e) - asLo) = tI at hWterm ⊢
  rcases tI with ⟨twLo, twHi⟩
  dsimp only at hWterm ⊢
  have hWrew : ((-it.lamNum : Int) : ℝ) / (CDEN : ℝ) *
      ((Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ))) - alphaR it * Real.sin (xiR it * ((tNum : ℝ) /
        (D2 : ℝ)))) * (TS : ℝ)) =
      (-lamR it * (Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ))) - alphaR it * Real.sin (xiR it *
        ((tNum : ℝ) / (D2 : ℝ))))) * (TS : ℝ) := by
    unfold lamR; push_cast; ring
  rw [hWrew] at hWterm
  have hWlo' : (twLo : ℝ) / (TS : ℝ) ≤ -lamR it * (Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ))) -
    alphaR it * Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ)))) :=
    (div_le_iff₀ hTS).mpr hWterm.1
  have hWhi' : -lamR it * (Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ))) - alphaR it * Real.sin (xiR
    it * ((tNum : ℝ) / (D2 : ℝ)))) ≤ (twHi : ℝ) / (TS : ℝ) :=
    (le_div_iff₀ hTS).mpr hWterm.2
  -- F term
  have hac := scaleIntInterval_sound it.alphaNum CDEN (c - e) (c + e) (by decide : (0 : Int) <
    CDEN) hc_lo hc_hi
  generalize hac_eq : scaleIntInterval it.alphaNum CDEN (c - e) (c + e) = acI at hac ⊢
  rcases acI with ⟨acLo, acHi⟩
  dsimp only at hac ⊢
  have hdistF : (Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ))) + alphaR it * Real.cos (xiR it *
    ((tNum : ℝ) / (D2 : ℝ)))) * (TS : ℝ) =
      Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ))) * (TS : ℝ) +
      (it.alphaNum : ℝ) / (CDEN : ℝ) * (Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ))) * (TS : ℝ)) :=
        by
    unfold alphaR; ring
  have hsum_lo : (((s - e) + acLo : Int) : ℝ) ≤
      (Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ))) + alphaR it * Real.cos (xiR it * ((tNum : ℝ) /
        (D2 : ℝ)))) * (TS : ℝ) := by
    rw [hdistF]; push_cast at hs_lo ⊢; linarith [hs_lo, hac.1]
  have hsum_hi : (Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ))) + alphaR it * Real.cos (xiR it *
    ((tNum : ℝ) / (D2 : ℝ)))) * (TS : ℝ) ≤
      (((s + e) + acHi : Int) : ℝ) := by
    rw [hdistF]; push_cast at hs_hi ⊢; linarith [hs_hi, hac.2]
  refine ⟨hWlo', hWhi', ?_⟩
  cases hb : it.isPiMult
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hden : (0 : Int) < CDEN * it.xiNum := mul_pos (by decide) hxi_int
    have hscF := scaleIntInterval_sound (-it.lamNum * XIDEN) (CDEN * it.xiNum) ((s - e) + acLo) ((s
      + e) + acHi) hden hsum_lo hsum_hi
    have hrew : ((-it.lamNum * XIDEN : Int) : ℝ) / ((CDEN * it.xiNum : Int) : ℝ) *
        ((Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ))) + alphaR it * Real.cos (xiR it * ((tNum : ℝ)
          / (D2 : ℝ)))) * (TS : ℝ)) =
        (-(lamR it / xiR it) * (Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ))) + alphaR it * Real.cos
          (xiR it * ((tNum : ℝ) / (D2 : ℝ))))) * (TS : ℝ) := by
      unfold lamR xiR; simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have h1 := hCDEN.ne'; have h2 := hxiR_pos'.ne'; have h3 := hXIDEN.ne'
      push_cast; field_simp
    rw [hrew] at hscF
    exact ⟨(div_le_iff₀ hTS).mpr hscF.1, (le_div_iff₀ hTS).mpr hscF.2⟩
  · simp only [↓reduceIte]
    obtain ⟨hpl, hph⟩ := pi_bounds_36
    have hdLo_pos : (0 : Int) < CDEN * it.xiNum * piLo36 := by
      have h1 : (0 : Int) < CDEN := by decide
      have h2 : (0 : Int) < piLo36 := by decide
      positivity
    have hd_le : CDEN * it.xiNum * piLo36 ≤ CDEN * it.xiNum * piHi36 := by
      have h1 : (0 : Int) ≤ CDEN := by decide
      have h2 : piLo36 ≤ piHi36 := by decide
      exact mul_le_mul_of_nonneg_left h2 (mul_nonneg h1 hxi_int.le)
    have hden_lo : ((CDEN * it.xiNum * piLo36 : Int) : ℝ) ≤ (CDEN : ℝ) * (it.xiNum : ℝ) * (Real.pi
      * (TS : ℝ)) := by
      push_cast
      have hpi_le : (piLo36 : ℝ) ≤ Real.pi * (TS : ℝ) := (div_le_iff₀ hTS).mp hpl.le
      exact mul_le_mul_of_nonneg_left hpi_le (mul_nonneg hCDEN.le hxiR_pos'.le)
    have hden_hi : (CDEN : ℝ) * (it.xiNum : ℝ) * (Real.pi * (TS : ℝ)) ≤ ((CDEN * it.xiNum * piHi36
      : Int) : ℝ) := by
      push_cast
      have hpi_le : Real.pi * (TS : ℝ) ≤ (piHi36 : ℝ) := (le_div_iff₀ hTS).mp hph.le
      exact mul_le_mul_of_nonneg_left hpi_le (mul_nonneg hCDEN.le hxiR_pos'.le)
    have hnum_b : ((min ((-it.lamNum) * TS * ((s - e) + acLo)) ((-it.lamNum) * TS * ((s + e) +
      acHi)) : Int) : ℝ) ≤
        (-(it.lamNum : ℝ) * (TS : ℝ)) * ((Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ))) + alphaR it *
          Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ)))) * (TS : ℝ)) ∧
        (-(it.lamNum : ℝ) * (TS : ℝ)) * ((Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ))) + alphaR it *
          Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ)))) * (TS : ℝ)) ≤
        ((max ((-it.lamNum) * TS * ((s - e) + acLo)) ((-it.lamNum) * TS * ((s + e) + acHi)) : Int)
          : ℝ) := by
      push_cast
      rcases le_or_gt (0 : ℝ) (-(it.lamNum : ℝ) * (TS : ℝ)) with hnn | hneg
      · have h1 := mul_le_mul_of_nonneg_left (by push_cast at hsum_lo; exact hsum_lo) hnn
        have h2 := mul_le_mul_of_nonneg_left (by push_cast at hsum_hi; exact hsum_hi) hnn
        exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
      · have h1 := mul_le_mul_of_nonpos_left (by push_cast at hsum_hi; exact hsum_hi) hneg.le
        have h2 := mul_le_mul_of_nonpos_left (by push_cast at hsum_lo; exact hsum_lo) hneg.le
        exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩
    have hdiv := divPosInterval_sound
      (min ((-it.lamNum) * TS * ((s - e) + acLo)) ((-it.lamNum) * TS * ((s + e) + acHi)))
      (max ((-it.lamNum) * TS * ((s - e) + acLo)) ((-it.lamNum) * TS * ((s + e) + acHi)))
      (CDEN * it.xiNum * piLo36) (CDEN * it.xiNum * piHi36)
      hdLo_pos hd_le hnum_b.1 hnum_b.2 hden_lo hden_hi
    have hrew : (-(it.lamNum : ℝ) * (TS : ℝ)) * ((Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ))) +
      alphaR it * Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ)))) * (TS : ℝ)) /
        ((CDEN : ℝ) * (it.xiNum : ℝ) * (Real.pi * (TS : ℝ))) =
        (-(lamR it / xiR it) * (Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ))) + alphaR it * Real.cos
          (xiR it * ((tNum : ℝ) / (D2 : ℝ))))) * (TS : ℝ) := by
      unfold lamR xiR; simp only [hb, ↓reduceIte]
      have h1 := hCDEN.ne'; have h2 := hxiR_pos'.ne'; have h3 := Real.pi_ne_zero; have h4 := hTS.ne'
      field_simp
    rw [hrew] at hdiv
    exact ⟨(div_le_iff₀ hTS).mpr hdiv.1, (le_div_iff₀ hTS).mpr hdiv.2⟩

private lemma addFreqTerms_sound (tNum : Int) (fs : List FreqItem) (hpos : ∀ f ∈ fs, 0 < f.xiNum)
    (wLo0 wHi0 fLo0 fHi0 : Int) {w0 f0 : ℝ}
    (hwLo : (wLo0 : ℝ) / (TS : ℝ) ≤ w0) (hwHi : w0 ≤ (wHi0 : ℝ) / (TS : ℝ))
    (hfLo : (fLo0 : ℝ) / (TS : ℝ) ≤ f0) (hfHi : f0 ≤ (fHi0 : ℝ) / (TS : ℝ)) :
    let res := addFreqTerms tNum fs (wLo0, wHi0, fLo0, fHi0)
    (res.1 : ℝ) / (TS : ℝ) ≤ w0 + freqW fs ((tNum : ℝ) / (D2 : ℝ)) ∧
    w0 + freqW fs ((tNum : ℝ) / (D2 : ℝ)) ≤ (res.2.1 : ℝ) / (TS : ℝ) ∧
    (res.2.2.1 : ℝ) / (TS : ℝ) ≤ f0 + freqF fs ((tNum : ℝ) / (D2 : ℝ)) ∧
    f0 + freqF fs ((tNum : ℝ) / (D2 : ℝ)) ≤ (res.2.2.2 : ℝ) / (TS : ℝ) := by
  induction fs generalizing wLo0 wHi0 fLo0 fHi0 w0 f0 with
  | nil =>
    have hnil : addFreqTerms tNum [] (wLo0, wHi0, fLo0, fHi0) = (wLo0, wHi0, fLo0, fHi0) := rfl
    dsimp only; rw [hnil]
    simp only [freqW, freqF, add_zero]
    exact ⟨hwLo, hwHi, hfLo, hfHi⟩
  | cons it tl ih =>
    have hxi_int : 0 < it.xiNum := hpos it (List.mem_cons_self ..)
    have h1 := addFreqTerm_step_sound tNum it hxi_int
    set st := freqStep tNum it
    have hcons : addFreqTerms tNum (it :: tl) (wLo0, wHi0, fLo0, fHi0) =
        addFreqTerms tNum tl (wLo0 + st.1, wHi0 + st.2.1, fLo0 + st.2.2.1, fHi0 + st.2.2.2) := rfl
    dsimp only at h1 ⊢
    rw [hcons]
    have hstep := ih (fun f hf => hpos f (List.mem_cons_of_mem _ hf))
      (wLo0 + st.1) (wHi0 + st.2.1) (fLo0 + st.2.2.1) (fHi0 + st.2.2.2)
      (w0 := w0 + -lamR it * (Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ))) - alphaR it * Real.sin
        (xiR it * ((tNum : ℝ) / (D2 : ℝ)))))
      (f0 := f0 + -(lamR it / xiR it) * (Real.sin (xiR it * ((tNum : ℝ) / (D2 : ℝ))) + alphaR it *
        Real.cos (xiR it * ((tNum : ℝ) / (D2 : ℝ)))))
      (by simp only [Int.cast_add, add_div]; linarith [h1.1])
      (by simp only [Int.cast_add, add_div]; linarith [h1.2.1])
      (by simp only [Int.cast_add, add_div]; linarith [h1.2.2.1])
      (by simp only [Int.cast_add, add_div]; linarith [h1.2.2.2])
    simpa only [freqW, freqF, add_assoc] using hstep

private lemma evalNode_sound (bin : BinData)
    (hgam : ∀ p ∈ bin.gamSin, 0 < p.1) (hfreq : ∀ f ∈ bin.freqs, 0 < f.xiNum) (tNum : Int) :
    let res := evalNode bin tNum
    let t := (tNum : ℝ) / (D2 : ℝ)
    (res.1 : ℝ) / (TS : ℝ) ≤ WFun bin t ∧ WFun bin t ≤ (res.2.1 : ℝ) / (TS : ℝ) ∧
    (res.2.2.1 : ℝ) / (TS : ℝ) ≤ FFun bin t ∧ FFun bin t ≤ (res.2.2.2 : ℝ) / (TS : ℝ) := by
  have hTS := TS_pos
  have hD2 := D2_pos
  have hCDEN := CDEN_pos
  set t := (tNum : ℝ) / (D2 : ℝ)
  set pW := (bin.c0Num * D2 * D2 + bin.c1Num * tNum * D2 + bin.c2Num * tNum * tNum) * TS
  set dW := CDEN * D2 * D2
  set pF := (6 * bin.c0Num * tNum * D2 * D2 + 3 * bin.c1Num * tNum * tNum * D2 +
    2 * bin.c2Num * tNum * tNum * tNum) * TS
  set dF := 6 * CDEN * D2 * D2 * D2
  have hdW : (0 : Int) < dW := by dsimp only [dW]; decide
  have hdF : (0 : Int) < dF := by dsimp only [dF]; decide
  have hW0_eq : (pW : ℝ) / (dW : ℝ) = (c0R bin + c1R bin * t + c2R bin * t ^ 2) * (TS : ℝ) := by
    dsimp only [pW, dW, t]; unfold c0R c1R c2R
    have h1 := hCDEN.ne'; have h2 := hD2.ne'
    push_cast; field_simp
  have hF0_eq : (pF : ℝ) / (dF : ℝ) = (c0R bin * t + c1R bin * t ^ 2 / 2 + c2R bin * t ^ 3 / 3) *
    (TS : ℝ) := by
    dsimp only [pF, dF, t]; unfold c0R c1R c2R
    have h1 := hCDEN.ne'; have h2 := hD2.ne'
    push_cast; field_simp; ring
  have hw0_lo : ((pW / dW : Int) : ℝ) / (TS : ℝ) ≤ c0R bin + c1R bin * t + c2R bin * t ^ 2 := by
    rw [div_le_iff₀ hTS, ← hW0_eq]; exact ediv_floor_le pW dW hdW
  have hw0_hi : c0R bin + c1R bin * t + c2R bin * t ^ 2 ≤ (((pW + dW - 1) / dW : Int) : ℝ) / (TS :
    ℝ) := by
    rw [le_div_iff₀ hTS, ← hW0_eq]; exact div_le_ediv_ceil pW dW hdW
  have hf0_lo : ((pF / dF : Int) : ℝ) / (TS : ℝ) ≤ c0R bin * t + c1R bin * t ^ 2 / 2 + c2R bin * t
    ^ 3 / 3 := by
    rw [div_le_iff₀ hTS, ← hF0_eq]; exact ediv_floor_le pF dF hdF
  have hf0_hi : c0R bin * t + c1R bin * t ^ 2 / 2 + c2R bin * t ^ 3 / 3 ≤ (((pF + dF - 1) / dF :
    Int) : ℝ) / (TS : ℝ) := by
    rw [le_div_iff₀ hTS, ← hF0_eq]; exact div_le_ediv_ceil pF dF hdF
  have h1 := addGamTerms_sound tNum bin.gamSin hgam (pW / dW) ((pW + dW - 1) / dW) (pF / dF) ((pF +
    dF - 1) / dF)
    hw0_lo hw0_hi hf0_lo hf0_hi
  set gRes := addGamTerms tNum bin.gamSin (pW / dW, (pW + dW - 1) / dW, pF / dF, (pF + dF - 1) / dF)
  have h2 := addFreqTerms_sound tNum bin.freqs hfreq gRes.1 gRes.2.1 gRes.2.2.1 gRes.2.2.2
    h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
  exact h2

private lemma sumGamB2_bound (gs : List (Nat × Int)) (t : ℝ) :
    |gamW'' gs t| ≤ (sumGamB2 gs : ℝ) / (TS : ℝ) := by
  have hTS := TS_pos
  have hCDEN := CDEN_pos
  obtain ⟨_, hph⟩ := pi_bounds_36
  induction gs with
  | nil => simp [gamW'', sumGamB2]
  | cons hd tl ih =>
    rcases hd with ⟨m, g⟩
    unfold gamW'' sumGamB2
    have htri := abs_add_le
      (-((g : ℝ) / (CDEN : ℝ)) * ((m : ℝ) * Real.pi) ^ 2 * Real.sin ((m : ℝ) * Real.pi * t))
      (gamW'' tl t)
    have hhead : |-((g : ℝ) / (CDEN : ℝ)) * ((m : ℝ) * Real.pi) ^ 2 * Real.sin ((m : ℝ) * Real.pi *
      t)| ≤
        ((((Int.natAbs g : Int) * (m : Int) * (m : Int) * piHi36 * piHi36 + CDEN * TS - 1) / (CDEN
          * TS) : Int) : ℝ) / (TS : ℝ) := by
      have habs : |-((g : ℝ) / (CDEN : ℝ)) * ((m : ℝ) * Real.pi) ^ 2 * Real.sin ((m : ℝ) * Real.pi
        * t)| ≤
          |(g : ℝ)| / (CDEN : ℝ) * ((m : ℝ) * Real.pi) ^ 2 := by
        rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hCDEN, abs_of_nonneg (sq_nonneg ((m : ℝ)
          * Real.pi))]
        calc |(g : ℝ)| / (CDEN : ℝ) * ((m : ℝ) * Real.pi) ^ 2 * |Real.sin ((m : ℝ) * Real.pi * t)|
            ≤ |(g : ℝ)| / (CDEN : ℝ) * ((m : ℝ) * Real.pi) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
          _ = _ := mul_one _
      have hpi_sq : ((m : ℝ) * Real.pi) ^ 2 ≤ ((m : ℝ) * ((piHi36 : ℝ) / (TS : ℝ))) ^ 2 := by
        have h1 : (m : ℝ) * Real.pi ≤ (m : ℝ) * ((piHi36 : ℝ) / (TS : ℝ)) :=
          mul_le_mul_of_nonneg_left hph.le (Nat.cast_nonneg m)
        exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg m) Real.pi_pos.le) h1 2
      have hceil := div_le_ediv_ceil ((Int.natAbs g : Int) * (m : Int) * (m : Int) * piHi36 *
        piHi36)
        (CDEN * TS) (by decide : (0 : Int) < CDEN * TS)
      have hrew : (((Int.natAbs g : Int) * (m : Int) * (m : Int) * piHi36 * piHi36 : Int) : ℝ) /
        ((CDEN * TS : Int) : ℝ) / (TS : ℝ) =
          |(g : ℝ)| / (CDEN : ℝ) * ((m : ℝ) * ((piHi36 : ℝ) / (TS : ℝ))) ^ 2 := by
        push_cast; ring
      have hceil' : |(g : ℝ)| / (CDEN : ℝ) * ((m : ℝ) * ((piHi36 : ℝ) / (TS : ℝ))) ^ 2 ≤
          ((((Int.natAbs g : Int) * (m : Int) * (m : Int) * piHi36 * piHi36 + CDEN * TS - 1) /
            (CDEN * TS) : Int) : ℝ) / (TS : ℝ) := by
        rw [← hrew]; exact (div_le_div_iff_of_pos_right hTS).mpr hceil
      have hstep : |(g : ℝ)| / (CDEN : ℝ) * ((m : ℝ) * Real.pi) ^ 2 ≤
          |(g : ℝ)| / (CDEN : ℝ) * ((m : ℝ) * ((piHi36 : ℝ) / (TS : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left hpi_sq (by positivity)
      linarith
    simp only [Int.cast_add, add_div]; linarith

private lemma sumFreqB2_bound (fs : List FreqItem)
    (hlam : ∀ f ∈ fs, 0 ≤ f.lamNum ∧ 0 < f.xiNum) (t : ℝ) :
    |freqW'' fs t| ≤ (sumFreqB2 fs : ℝ) / (TS : ℝ) := by
  have hTS := TS_pos
  have hCDEN := CDEN_pos
  have hXIDEN := XIDEN_pos
  obtain ⟨_, hph⟩ := pi_bounds_36
  induction fs with
  | nil => simp [freqW'', sumFreqB2]
  | cons it tl ih =>
    obtain ⟨hlam0, hxi0⟩ := hlam it (List.mem_cons_self ..)
    have ihtl := ih fun f hf => hlam f (List.mem_cons_of_mem _ hf)
    unfold freqW'' sumFreqB2
    have htri := abs_add_le
      (lamR it * (xiR it) ^ 2 * (Real.cos (xiR it * t) - alphaR it * Real.sin (xiR it * t)))
      (freqW'' tl t)
    have hlam_nn : 0 ≤ lamR it := div_nonneg (by exact_mod_cast hlam0) hCDEN.le
    have htrig : |Real.cos (xiR it * t) - alphaR it * Real.sin (xiR it * t)| ≤ 1 + |alphaR it| := by
      have h1 := abs_sub (Real.cos (xiR it * t)) (alphaR it * Real.sin (xiR it * t))
      rw [abs_mul] at h1
      have h2 : |alphaR it| * |Real.sin (xiR it * t)| ≤ |alphaR it| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      linarith [Real.abs_cos_le_one (xiR it * t)]
    have habs : |lamR it * (xiR it) ^ 2 * (Real.cos (xiR it * t) - alphaR it * Real.sin (xiR it *
      t))| ≤
        lamR it * (1 + |alphaR it|) * (xiR it) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hlam_nn, abs_of_nonneg (sq_nonneg (xiR it))]
      have := mul_le_mul_of_nonneg_left htrig (mul_nonneg hlam_nn (sq_nonneg (xiR it)))
      linarith
    have halpha : 1 + |alphaR it| = ((CDEN : ℝ) + ((Int.natAbs it.alphaNum : Int) : ℝ)) / (CDEN :
      ℝ) := by
      unfold alphaR
      rw [abs_div, abs_of_pos hCDEN, Int.natCast_natAbs, Int.cast_abs]
      have := hCDEN.ne'; field_simp
    have hxiR_pos' : (0 : ℝ) < (it.xiNum : ℝ) := by exact_mod_cast hxi0
    have hhead : lamR it * (1 + |alphaR it|) * (xiR it) ^ 2 ≤
        ((if it.isPiMult then
            (it.lamNum * (CDEN + (Int.natAbs it.alphaNum : Int)) * it.xiNum * it.xiNum * piHi36 *
              piHi36 +
              CDEN * CDEN * TS - 1) / (CDEN * CDEN * TS)
          else
            (it.lamNum * (CDEN + (Int.natAbs it.alphaNum : Int)) * it.xiNum * it.xiNum * TS +
              CDEN * CDEN * XIDEN * XIDEN - 1) / (CDEN * CDEN * XIDEN * XIDEN) : Int) : ℝ) / (TS :
                ℝ) := by
      cases hb : it.isPiMult
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hceil := div_le_ediv_ceil
          (it.lamNum * (CDEN + (Int.natAbs it.alphaNum : Int)) * it.xiNum * it.xiNum * TS)
          (CDEN * CDEN * XIDEN * XIDEN) (by decide : (0 : Int) < CDEN * CDEN * XIDEN * XIDEN)
        have hrew : (((it.lamNum * (CDEN + (Int.natAbs it.alphaNum : Int)) * it.xiNum * it.xiNum *
          TS : Int) : ℝ) /
            ((CDEN * CDEN * XIDEN * XIDEN : Int) : ℝ)) / (TS : ℝ) =
            lamR it * (1 + |alphaR it|) * (xiR it) ^ 2 := by
          rw [halpha]; unfold lamR xiR; simp only [hb, Bool.false_eq_true, ↓reduceIte]
          have h1 := hCDEN.ne'; have h2 := hXIDEN.ne'; have h3 := hTS.ne'
          push_cast; field_simp
        rw [← hrew]; exact (div_le_div_iff_of_pos_right hTS).mpr hceil
      · simp only [↓reduceIte]
        have hceil := div_le_ediv_ceil
          (it.lamNum * (CDEN + (Int.natAbs it.alphaNum : Int)) * it.xiNum * it.xiNum * piHi36 *
            piHi36)
          (CDEN * CDEN * TS) (by decide : (0 : Int) < CDEN * CDEN * TS)
        have hxi_le : (xiR it) ^ 2 ≤ ((it.xiNum : ℝ) * ((piHi36 : ℝ) / (TS : ℝ))) ^ 2 := by
          unfold xiR; simp only [hb, ↓reduceIte]
          exact pow_le_pow_left₀ (mul_nonneg hxiR_pos'.le Real.pi_pos.le)
            (mul_le_mul_of_nonneg_left hph.le hxiR_pos'.le) 2
        have hstep : lamR it * (1 + |alphaR it|) * (xiR it) ^ 2 ≤
            lamR it * (1 + |alphaR it|) * ((it.xiNum : ℝ) * ((piHi36 : ℝ) / (TS : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left hxi_le (mul_nonneg hlam_nn (by positivity))
        have hrew : (((it.lamNum * (CDEN + (Int.natAbs it.alphaNum : Int)) * it.xiNum * it.xiNum *
          piHi36 * piHi36 : Int) : ℝ) /
            ((CDEN * CDEN * TS : Int) : ℝ)) / (TS : ℝ) =
            lamR it * (1 + |alphaR it|) * ((it.xiNum : ℝ) * ((piHi36 : ℝ) / (TS : ℝ))) ^ 2 := by
          rw [halpha]; unfold lamR
          have h1 := hCDEN.ne'; have h2 := hTS.ne'
          push_cast; field_simp
        have hceil' := (div_le_div_iff_of_pos_right hTS).mpr hceil
        rw [hrew] at hceil'
        linarith
    simp only [Int.cast_add, add_div]; linarith

private lemma checkB2_sound (bin : BinData) (hchk : checkB2 bin = true) :
    bin.c2Num ≤ 0 ∧
    0 < bin.muLoDen ∧ 0 < bin.muHiDen ∧
    (bin.muLoNum : ℝ) / (bin.muLoDen : ℝ) ≤ (bin.muHiNum : ℝ) / (bin.muHiDen : ℝ) ∧
    (∀ p ∈ bin.gamSin, 0 < p.1) ∧
    (∀ f ∈ bin.freqs, 0 ≤ f.lamNum ∧ 0 < f.xiNum ∧ (f.isPiMult = true → f.alphaNum = 0)) ∧
    (∀ t : ℝ, |WFun'' bin t| ≤ (bin.b2Int : ℝ)) := by
  unfold checkB2 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hc2, hml⟩, hmh⟩, hmuord⟩, hgam⟩, hfreq⟩, hb2⟩
  have hfreq' : ∀ f ∈ bin.freqs, 0 ≤ f.lamNum ∧ 0 < f.xiNum ∧ (f.isPiMult = true → f.alphaNum =
    0) := by
    intro f hf
    obtain ⟨⟨h1, h2⟩, h3⟩ := hfreq f hf
    refine ⟨h1, h2, fun hpi => ?_⟩
    rcases h3 with hf' | ha0
    · rw [hpi] at hf'; contradiction
    · exact ha0
  refine ⟨hc2, hml, hmh, ?_, hgam, hfreq', ?_⟩
  · have h1 : (0 : ℝ) < (bin.muLoDen : ℝ) := by exact_mod_cast hml
    have h2 : (0 : ℝ) < (bin.muHiDen : ℝ) := by exact_mod_cast hmh
    have h3 : (bin.muLoNum : ℝ) * (bin.muHiDen : ℝ) ≤ (bin.muHiNum : ℝ) * (bin.muLoDen : ℝ) := by
      exact_mod_cast hmuord
    rw [div_le_div_iff₀ h1 h2]; linarith
  · intro t
    have hTS := TS_pos
    have hCDEN := CDEN_pos
    have hpoly : |2 * c2R bin| ≤
        (((2 * (Int.natAbs bin.c2Num : Int) * TS + CDEN - 1) / CDEN : Int) : ℝ) / (TS : ℝ) := by
      unfold c2R
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div, abs_of_pos hCDEN]
      have hceil := div_le_ediv_ceil (2 * (Int.natAbs bin.c2Num : Int) * TS) CDEN (by decide : (0 :
        Int) < CDEN)
      have hrew : ((2 * (Int.natAbs bin.c2Num : Int) * TS : Int) : ℝ) / (CDEN : ℝ) / (TS : ℝ) =
          2 * (|(bin.c2Num : ℝ)| / (CDEN : ℝ)) := by
        push_cast
        have h1 := hCDEN.ne'; have h2 := hTS.ne'; field_simp
      rw [← hrew]; exact (div_le_div_iff_of_pos_right hTS).mpr hceil
    have hgamB := sumGamB2_bound bin.gamSin t
    have hfreqB := sumFreqB2_bound bin.freqs (fun f hf => ⟨(hfreq' f hf).1, (hfreq' f hf).2.1⟩) t
    unfold WFun''
    have htri1 := abs_add_le (2 * c2R bin + gamW'' bin.gamSin t) (freqW'' bin.freqs t)
    have htri2 := abs_add_le (2 * c2R bin) (gamW'' bin.gamSin t)
    have hb2r : ((((2 * (Int.natAbs bin.c2Num : Int) * TS + CDEN - 1) / CDEN : Int) : ℝ) +
        (sumGamB2 bin.gamSin : ℝ) + (sumFreqB2 bin.freqs : ℝ)) / (TS : ℝ) ≤ (bin.b2Int : ℝ) := by
      rw [div_le_iff₀ hTS]
      exact_mod_cast hb2
    rw [add_div, add_div] at hb2r
    linarith

private lemma segBound_sound (bin : BinData)
    (hgam : ∀ p ∈ bin.gamSin, 0 < p.1) (hfreq : ∀ f ∈ bin.freqs, 0 < f.xiNum)
    (hB2 : ∀ t : ℝ, |WFun'' bin t| ≤ (bin.b2Int : ℝ))
    {a b waLo waHi faLo wbLo wbHi fbHi : Int} (hab : a < b)
    (hwa : (waLo : ℝ) / (TS : ℝ) ≤ WFun bin ((a : ℝ) / (D2 : ℝ)) ∧
           WFun bin ((a : ℝ) / (D2 : ℝ)) ≤ (waHi : ℝ) / (TS : ℝ))
    (hfa : (faLo : ℝ) / (TS : ℝ) ≤ FFun bin ((a : ℝ) / (D2 : ℝ)))
    (hwb : (wbLo : ℝ) / (TS : ℝ) ≤ WFun bin ((b : ℝ) / (D2 : ℝ)) ∧
           WFun bin ((b : ℝ) / (D2 : ℝ)) ≤ (wbHi : ℝ) / (TS : ℝ))
    (hfb : FFun bin ((b : ℝ) / (D2 : ℝ)) ≤ (fbHi : ℝ) / (TS : ℝ)) :
    ∫ t in ((a : ℝ) / (D2 : ℝ))..((b : ℝ) / (D2 : ℝ)), max (WFun bin t) 0 ≤
      (segBound bin.b2Int a waLo waHi faLo b wbLo wbHi fbHi : ℝ) / (TS : ℝ) := by
  have hTS := TS_pos
  have hD2 := D2_pos
  have habR : (a : ℝ) / (D2 : ℝ) < (b : ℝ) / (D2 : ℝ) :=
    (div_lt_div_iff_of_pos_right hD2).mpr (by exact_mod_cast hab)
  obtain ⟨hneg_case, hpos_case, hmix_case⟩ := integral_max_zero_le_of_envelope habR
    (continuous_WFun bin) (hasDerivAt_FFun bin hgam hfreq)
    (fun t _ => hasDerivAt_WFun bin t) (fun t _ => hasDerivAt_WFun' bin t)
    (fun t _ => hB2 t) hwa hwb
  set h := b - a
  set epsI := (bin.b2Int * h * h * TS + 8 * D2 * D2 - 1) / (8 * D2 * D2)
  have heps_le : (bin.b2Int : ℝ) * ((b : ℝ) / (D2 : ℝ) - (a : ℝ) / (D2 : ℝ)) ^ 2 / 8 ≤ (epsI : ℝ) /
    (TS : ℝ) := by
    have hceil := div_le_ediv_ceil (bin.b2Int * h * h * TS) (8 * D2 * D2) (by decide : (0 : Int) <
      8 * D2 * D2)
    have hrew : ((bin.b2Int * h * h * TS : Int) : ℝ) / ((8 * D2 * D2 : Int) : ℝ) / (TS : ℝ) =
        (bin.b2Int : ℝ) * ((b : ℝ) / (D2 : ℝ) - (a : ℝ) / (D2 : ℝ)) ^ 2 / 8 := by
      dsimp only [h]; push_cast
      have h1 := hD2.ne'; have h2 := hTS.ne'; field_simp
    rw [← hrew]; exact (div_le_div_iff_of_pos_right hTS).mpr hceil
  unfold segBound
  dsimp only
  split_ifs with h1 h2
  · have h1r : max ((waHi : ℝ) / (TS : ℝ)) ((wbHi : ℝ) / (TS : ℝ)) + (epsI : ℝ) / (TS : ℝ) ≤ 0 := by
      have hc : (max waHi wbHi : ℝ) + (epsI : ℝ) ≤ 0 := by exact_mod_cast h1
      have hmax : max ((waHi : ℝ) / (TS : ℝ)) ((wbHi : ℝ) / (TS : ℝ)) = (max waHi wbHi : ℝ) / (TS :
        ℝ) :=
        max_div_div_right hTS.le (waHi : ℝ) (wbHi : ℝ)
      rw [hmax, ← add_div, div_le_iff₀ hTS]; linarith
    have hle : (waHi : ℝ) / (TS : ℝ) + (bin.b2Int : ℝ) * ((b : ℝ) / (D2 : ℝ) - (a : ℝ) / (D2 : ℝ))
      ^ 2 / 8 ≤ 0 ∧
        (wbHi : ℝ) / (TS : ℝ) + (bin.b2Int : ℝ) * ((b : ℝ) / (D2 : ℝ) - (a : ℝ) / (D2 : ℝ)) ^ 2 / 8
          ≤ 0 :=
      ⟨by linarith [le_max_left ((waHi : ℝ) / (TS : ℝ)) ((wbHi : ℝ) / (TS : ℝ))],
       by linarith [le_max_right ((waHi : ℝ) / (TS : ℝ)) ((wbHi : ℝ) / (TS : ℝ))]⟩
    rw [hneg_case hle]; simp
  · have h2r : 0 ≤ min ((waLo : ℝ) / (TS : ℝ)) ((wbLo : ℝ) / (TS : ℝ)) - (epsI : ℝ) / (TS : ℝ) := by
      have hc : (0 : ℝ) ≤ (min waLo wbLo : ℝ) - (epsI : ℝ) := by exact_mod_cast h2
      have hmin : min ((waLo : ℝ) / (TS : ℝ)) ((wbLo : ℝ) / (TS : ℝ)) = (min waLo wbLo : ℝ) / (TS :
        ℝ) :=
        min_div_div_right hTS.le (waLo : ℝ) (wbLo : ℝ)
      rw [hmin, ← sub_div, le_div_iff₀ hTS]; linarith
    have hge : 0 ≤ (waLo : ℝ) / (TS : ℝ) - (bin.b2Int : ℝ) * ((b : ℝ) / (D2 : ℝ) - (a : ℝ) / (D2 :
      ℝ)) ^ 2 / 8 ∧
        0 ≤ (wbLo : ℝ) / (TS : ℝ) - (bin.b2Int : ℝ) * ((b : ℝ) / (D2 : ℝ) - (a : ℝ) / (D2 : ℝ)) ^ 2
          / 8 :=
      ⟨by linarith [min_le_left ((waLo : ℝ) / (TS : ℝ)) ((wbLo : ℝ) / (TS : ℝ))],
       by linarith [min_le_right ((waLo : ℝ) / (TS : ℝ)) ((wbLo : ℝ) / (TS : ℝ))]⟩
    rw [hpos_case hge]; push_cast; rw [sub_div]; linarith
  · set uaI := max (waHi + epsI) 0
    set ubI := max (wbHi + epsI) 0
    have hua : max ((waHi : ℝ) / (TS : ℝ) + (bin.b2Int : ℝ) * ((b : ℝ) / (D2 : ℝ) - (a : ℝ) / (D2 :
      ℝ)) ^ 2 / 8) 0 ≤
        (uaI : ℝ) / (TS : ℝ) := by
      apply max_le
      · have hle : ((waHi + epsI : Int) : ℝ) / (TS : ℝ) ≤ (uaI : ℝ) / (TS : ℝ) :=
          (div_le_div_iff_of_pos_right hTS).mpr (by exact_mod_cast le_max_left (waHi + epsI) 0)
        push_cast at hle; rw [add_div] at hle; linarith
      · exact div_nonneg (by exact_mod_cast le_max_right (waHi + epsI) 0) hTS.le
    have hub : max ((wbHi : ℝ) / (TS : ℝ) + (bin.b2Int : ℝ) * ((b : ℝ) / (D2 : ℝ) - (a : ℝ) / (D2 :
      ℝ)) ^ 2 / 8) 0 ≤
        (ubI : ℝ) / (TS : ℝ) := by
      apply max_le
      · have hle : ((wbHi + epsI : Int) : ℝ) / (TS : ℝ) ≤ (ubI : ℝ) / (TS : ℝ) :=
          (div_le_div_iff_of_pos_right hTS).mpr (by exact_mod_cast le_max_left (wbHi + epsI) 0)
        push_cast at hle; rw [add_div] at hle; linarith
      · exact div_nonneg (by exact_mod_cast le_max_right (wbHi + epsI) 0) hTS.le
    have hba_pos : 0 < (b : ℝ) / (D2 : ℝ) - (a : ℝ) / (D2 : ℝ) := sub_pos.mpr habR
    have htrap : ((b : ℝ) / (D2 : ℝ) - (a : ℝ) / (D2 : ℝ)) *
        (max ((waHi : ℝ) / (TS : ℝ) + (bin.b2Int : ℝ) * ((b : ℝ) / (D2 : ℝ) - (a : ℝ) / (D2 : ℝ)) ^
          2 / 8) 0 +
         max ((wbHi : ℝ) / (TS : ℝ) + (bin.b2Int : ℝ) * ((b : ℝ) / (D2 : ℝ) - (a : ℝ) / (D2 : ℝ)) ^
           2 / 8) 0) / 2 ≤
        ((h : ℝ) * ((uaI : ℝ) + (ubI : ℝ)) / (2 * (D2 : ℝ))) / (TS : ℝ) := by
      have hrew : ((h : ℝ) * ((uaI : ℝ) + (ubI : ℝ)) / (2 * (D2 : ℝ))) / (TS : ℝ) =
          ((b : ℝ) / (D2 : ℝ) - (a : ℝ) / (D2 : ℝ)) * ((uaI : ℝ) / (TS : ℝ) + (ubI : ℝ) / (TS : ℝ))
            / 2 := by
        dsimp only [h]; push_cast; ring
      rw [hrew]
      nlinarith
    have hceil := div_le_ediv_ceil (h * (uaI + ubI)) (2 * D2) (by decide : (0 : Int) < 2 * D2)
    have hceil' : ((h : ℝ) * ((uaI : ℝ) + (ubI : ℝ)) / (2 * (D2 : ℝ))) / (TS : ℝ) ≤
        (((h * (uaI + ubI) + 2 * D2 - 1) / (2 * D2) : Int) : ℝ) / (TS : ℝ) := by
      have hcast : ((h * (uaI + ubI) : Int) : ℝ) / ((2 * D2 : Int) : ℝ) =
          (h : ℝ) * ((uaI : ℝ) + (ubI : ℝ)) / (2 * (D2 : ℝ)) := by push_cast; ring
      rw [← hcast]
      exact (div_le_div_iff_of_pos_right hTS).mpr hceil
    linarith

private lemma sumSegBounds_sound (bin : BinData)
    (hgam : ∀ p ∈ bin.gamSin, 0 < p.1) (hfreq : ∀ f ∈ bin.freqs, 0 < f.xiNum)
    (hB2 : ∀ t : ℝ, |WFun'' bin t| ≤ (bin.b2Int : ℝ)) :
    ∀ (nodes : List Int) (a b : Int),
      nodes.head? = some a → nodes.getLast? = some b → isStrictInc nodes = true →
      ∫ t in ((a : ℝ) / (D2 : ℝ))..((b : ℝ) / (D2 : ℝ)), max (WFun bin t) 0 ≤
        (sumSegBounds bin.b2Int (evalNodes bin nodes) : ℝ) / (TS : ℝ) := by
  intro nodes
  induction nodes with
  | nil => intro a _ h; simp at h
  | cons x xs ih =>
    intro a b hhd hlst hinc
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlst
      subst hlst
      simp [evalNodes, sumSegBounds]
    | cons y rest =>
      simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at hinc
      have hlst' : (y :: rest).getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hlst
      have htail := ih y b rfl hlst' hinc.2
      have hcont : Continuous (fun t => max (WFun bin t) 0) :=
        (continuous_WFun bin).max continuous_const
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := (y : ℝ) / (D2 : ℝ))
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
      have h1 := evalNode_sound bin hgam hfreq x
      have h2 := evalNode_sound bin hgam hfreq y
      have hseg := segBound_sound bin hgam hfreq hB2 hinc.1 ⟨h1.1, h1.2.1⟩ h1.2.2.1 ⟨h2.1, h2.2.1⟩
        h2.2.2.2
      have hsum_step : sumSegBounds bin.b2Int (evalNodes bin (x :: y :: rest)) =
          segBound bin.b2Int x (evalNode bin x).1 (evalNode bin x).2.1 (evalNode bin x).2.2.1
            y (evalNode bin y).1 (evalNode bin y).2.1 (evalNode bin y).2.2.2 +
          sumSegBounds bin.b2Int (evalNodes bin (y :: rest)) := rfl
      rw [hsum_step]; simp only [Int.cast_add, add_div]
      linarith

private lemma checkGroupChain_sound (bin : BinData)
    (hgam : ∀ p ∈ bin.gamSin, 0 < p.1) (hfreq : ∀ f ∈ bin.freqs, 0 < f.xiNum)
    (hB2 : ∀ t : ℝ, |WFun'' bin t| ≤ (bin.b2Int : ℝ)) :
    ∀ (chunks : List (Int × Int × List Int × Int)) (a b : Int),
      checkGroupChain a b chunks = true →
      (∀ c ∈ chunks, checkChunk bin c.1 c.2.1 c.2.2.1 c.2.2.2 = true) →
      ∫ t in ((a : ℝ) / (D2 : ℝ))..((b : ℝ) / (D2 : ℝ)), max (WFun bin t) 0 ≤
        (sumGroupBounds chunks : ℝ) / (TS : ℝ) := by
  intro chunks
  induction chunks with
  | nil =>
    intro a b hch _
    simp only [checkGroupChain, beq_iff_eq] at hch
    subst hch
    simp [sumGroupBounds]
  | cons hd tl ih =>
    rcases hd with ⟨x, y, nodes, bnd⟩
    intro a b hch hok
    simp only [checkGroupChain, Bool.and_eq_true, beq_iff_eq] at hch
    rcases hch with ⟨rfl, hch2⟩
    have hhd_ok := hok (a, y, nodes, bnd) (List.mem_cons_self ..)
    unfold checkChunk at hhd_ok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhd_ok
    rcases hhd_ok with ⟨⟨⟨hhead, hlast⟩, hinc⟩, hbnd⟩
    have hseg := sumSegBounds_sound bin hgam hfreq hB2 nodes a y hhead hlast hinc
    have hbndR : (sumSegBounds bin.b2Int (evalNodes bin nodes) : ℝ) / (TS : ℝ) ≤ (bnd : ℝ) / (TS :
      ℝ) :=
      (div_le_div_iff_of_pos_right TS_pos).mpr (by exact_mod_cast hbnd)
    have htail := ih y b hch2 fun c hc => hok c (List.mem_cons_of_mem _ hc)
    have hcont : Continuous (fun t => max (WFun bin t) 0) :=
      (continuous_WFun bin).max continuous_const
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (y : ℝ) / (D2 : ℝ))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    simp only [sumGroupBounds, Int.cast_add, add_div]
    linarith

private lemma integral_gamW_mul_Lambda {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (gs : List (Nat × Int)) (hpos : ∀ p ∈ gs, 0 < p.1) :
    ∫ t in (-2 : ℝ)..2, gamW gs t * Lambda N A B t = 0 := by
  induction gs with
  | nil => simp [gamW]
  | cons hd tl ih =>
    rcases hd with ⟨m, g⟩
    have hm : 1 ≤ m := hpos (m, g) (List.mem_cons_self ..)
    have htl := ih fun p hp => hpos p (List.mem_cons_of_mem _ hp)
    have hL := continuous_Lambda N A B
    have hc1 : Continuous (fun t => ((g : ℝ) / (CDEN : ℝ)) * (Real.sin ((m : ℝ) * Real.pi * t) *
      Lambda N A B t)) := by
      fun_prop
    have hc2 : Continuous (fun t => gamW tl t * Lambda N A B t) := by
      have hg : Continuous (gamW tl) := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gamW
        tl t).continuousAt
      exact hg.mul hL
    have heq : (fun t => gamW ((m, g) :: tl) t * Lambda N A B t) =
        fun t => ((g : ℝ) / (CDEN : ℝ)) * (Real.sin ((m : ℝ) * Real.pi * t) * Lambda N A B t) +
                 gamW tl t * Lambda N A B t := by
      ext t; change (((g : ℝ) / (CDEN : ℝ)) * Real.sin ((m : ℝ) * Real.pi * t) + gamW tl t) *
        Lambda N A B t = _; ring
    rw [heq, intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _
      _),
      intervalIntegral.integral_const_mul, integral_sin_pi_mul_Lambda_eq_zero hN hdisj hunion m hm,
      htl]
    ring

private lemma integral_freqW_mul_Lambda_ge {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (fs : List FreqItem)
    (hfs : ∀ f ∈ fs, 0 ≤ f.lamNum ∧ 0 < f.xiNum ∧ (f.isPiMult = true → f.alphaNum = 0)) :
    -((sumFreqPen fs : ℝ) / (TS : ℝ)) ≤ ∫ t in (-2 : ℝ)..2, freqW fs t * Lambda N A B t := by
  have hTS := TS_pos
  have hCDEN := CDEN_pos
  have hXIDEN := XIDEN_pos
  induction fs with
  | nil => simp [freqW, sumFreqPen]
  | cons it tl ih =>
    obtain ⟨hlam0, hxi0, hpi0⟩ := hfs it (List.mem_cons_self ..)
    have htl := ih fun f hf => hfs f (List.mem_cons_of_mem _ hf)
    have hL := continuous_Lambda N A B
    have hc1 : Continuous (fun t => (-lamR it) * ((Real.cos (xiR it * t) - alphaR it * Real.sin
      (xiR it * t)) * Lambda N A B t)) := by
      fun_prop
    have hc2 : Continuous (fun t => freqW tl t * Lambda N A B t) := by
      have hf : Continuous (freqW tl) := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_freqW
        tl t).continuousAt
      exact hf.mul hL
    have heq : (fun t => freqW (it :: tl) t * Lambda N A B t) =
        fun t => (-lamR it) * ((Real.cos (xiR it * t) - alphaR it * Real.sin (xiR it * t)) * Lambda
          N A B t) +
                 freqW tl t * Lambda N A B t := by
      ext t
      change (-lamR it * (Real.cos (xiR it * t) - alphaR it * Real.sin (xiR it * t)) + freqW tl t)
        * Lambda N A B t = _
      ring
    rw [heq, intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _
      _),
      intervalIntegral.integral_const_mul]
    have hxi_pos := xiR_pos hxi0
    have hbound := integral_cos_sub_alpha_sin_mul_Lambda_le hN hdisj hunion hxi_pos.ne' (alphaR it)
    have hlam_nn : 0 ≤ lamR it := div_nonneg (by exact_mod_cast hlam0) hCDEN.le
    have hterm_ge : -(lamR it * ((1 + (alphaR it) ^ 2) * (Real.sin (xiR it) / xiR it) ^ 2)) ≤
        (-lamR it) * ∫ t in (-2 : ℝ)..2, (Real.cos (xiR it * t) - alphaR it * Real.sin (xiR it *
          t)) * Lambda N A B t := by
      nlinarith
    have hpen_ge : lamR it * ((1 + (alphaR it) ^ 2) * (Real.sin (xiR it) / xiR it) ^ 2) ≤
        ((if it.isPiMult then 0
          else
            let v := it.xiNum * TS
            let (s, _, e) := sinCosInt (v / XIDEN) ((v + XIDEN - 1) / XIDEN)
            let sAbs := (Int.natAbs s : Int) + e
            let nT := it.lamNum * (CDEN * CDEN + it.alphaNum * it.alphaNum) * sAbs * sAbs * XIDEN *
              XIDEN
            let dT := CDEN * CDEN * CDEN * TS * it.xiNum * it.xiNum
            (nT + dT - 1) / dT : Int) : ℝ) / (TS : ℝ) := by
      cases hb : it.isPiMult
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfl := ediv_floor_le (it.xiNum * TS) XIDEN (by decide : (0 : Int) < XIDEN)
        have hcl := div_le_ediv_ceil (it.xiNum * TS) XIDEN (by decide : (0 : Int) < XIDEN)
        have hrew : ((it.xiNum * TS : Int) : ℝ) / (XIDEN : ℝ) = xiR it * (TS : ℝ) := by
          unfold xiR; simp only [hb, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
        rw [hrew] at hfl hcl
        have hsc := sinCosInt_sound ((div_le_iff₀ hTS).mpr hfl) ((le_div_iff₀ hTS).mpr hcl)
        generalize hsc_eq : sinCosInt (it.xiNum * TS / XIDEN) ((it.xiNum * TS + XIDEN - 1) / XIDEN)
          = sc at hsc ⊢
        rcases sc with ⟨s, c, e⟩
        dsimp only at hsc ⊢
        set sAbs : Int := (Int.natAbs s : Int) + e
        have hs_abs : |Real.sin (xiR it)| ≤ (sAbs : ℝ) / (TS : ℝ) := by
          have htri := abs_add_le (Real.sin (xiR it) - (s : ℝ) / (TS : ℝ)) ((s : ℝ) / (TS : ℝ))
          rw [sub_add_cancel, abs_div, abs_of_pos hTS] at htri
          dsimp only [sAbs]; push_cast; rw [add_div]
          linarith [hsc.1]
        have hsq : (Real.sin (xiR it) / xiR it) ^ 2 ≤ ((sAbs : ℝ) / (TS : ℝ) / xiR it) ^ 2 := by
          rw [← sq_abs (Real.sin (xiR it) / xiR it), abs_div, abs_of_pos hxi_pos]
          exact pow_le_pow_left₀ (by positivity) ((div_le_div_iff_of_pos_right hxi_pos).mpr hs_abs)
            2
        have hxiR_pos' : (0 : ℝ) < (it.xiNum : ℝ) := by exact_mod_cast hxi0
        have hdT : (0 : Int) < CDEN * CDEN * CDEN * TS * it.xiNum * it.xiNum := by
          have h1 : (0 : Int) < CDEN := by decide
          have h2 : (0 : Int) < TS := by decide
          positivity
        have hceil := div_le_ediv_ceil
          (it.lamNum * (CDEN * CDEN + it.alphaNum * it.alphaNum) * sAbs * sAbs * XIDEN * XIDEN)
          (CDEN * CDEN * CDEN * TS * it.xiNum * it.xiNum) hdT
        have hrew2 : (((it.lamNum * (CDEN * CDEN + it.alphaNum * it.alphaNum) * sAbs * sAbs * XIDEN
          * XIDEN : Int) : ℝ) /
            ((CDEN * CDEN * CDEN * TS * it.xiNum * it.xiNum : Int) : ℝ)) / (TS : ℝ) =
            lamR it * ((1 + (alphaR it) ^ 2) * ((sAbs : ℝ) / (TS : ℝ) / xiR it) ^ 2) := by
          unfold lamR alphaR xiR; simp only [hb, Bool.false_eq_true, ↓reduceIte]
          have h1 := hCDEN.ne'; have h2 := hTS.ne'; have h3 := hxiR_pos'.ne'; have h4 := hXIDEN.ne'
          push_cast; field_simp
        have hceil' := (div_le_div_iff_of_pos_right hTS).mpr hceil
        rw [hrew2] at hceil'
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 1 + (alphaR it) ^ 2 by positivity)) hlam_nn
        simpa using hmul.trans hceil'
      · simp only [↓reduceIte, Int.cast_zero, zero_div]
        have hsin0 : Real.sin (xiR it) = 0 := by
          unfold xiR; simp only [hb, ↓reduceIte]
          have hnat : (it.xiNum : ℝ) = ((it.xiNum.toNat : ℕ) : ℝ) := by
            have : (it.xiNum.toNat : Int) = it.xiNum := Int.toNat_of_nonneg hxi0.le
            exact_mod_cast this.symm
          rw [hnat, Real.sin_nat_mul_pi]
        rw [hsin0]; simp
    unfold sumFreqPen
    simp only [Int.cast_add, add_div]
    linarith

private lemma regime2_bin_lower_bound {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card)
    (bin : BinData) (chunks : List (Int × Int × List Int × Int)) (numLo denHi : Int)
    (hb2 : checkB2 bin = true)
    (hnum : checkNumLo bin numLo = true)
    (hchunks : ∀ c ∈ chunks, checkChunk bin c.1 c.2.1 c.2.2.1 c.2.2.2 = true)
    (hchain : checkGroupChain (-2 * D2) (2 * D2) chunks = true)
    (hsum : sumGroupBounds chunks = denHi)
    (hratio : 0 < denHi ∧ 38058 * denHi ≤ 100000 * numLo)
    (hmu_lo : (bin.muLoNum : ℝ) / (bin.muLoDen : ℝ) ≤ muF N A)
    (hmu_hi : muF N A ≤ (bin.muHiNum : ℝ) / (bin.muHiDen : ℝ)) :
    (38058 : ℝ) / 100000 ≤ (MaxOverlap A B : ℝ) / N := by
  obtain ⟨hc2, hml, hmh, hmuord, hgam, hfreq, hB2⟩ := checkB2_sound bin hb2
  have hTS := TS_pos
  have hD2 := D2_pos
  have hCDEN := CDEN_pos
  -- Upper bound on ∫_{-2}^2 max(WFun bin t, 0) dt
  have hden_int : ∫ t in (-2 : ℝ)..2, max (WFun bin t) 0 ≤ (denHi : ℝ) / (TS : ℝ) := by
    have hch := checkGroupChain_sound bin hgam (fun f hf => (hfreq f hf).2.1) hB2 chunks (-2 * D2)
      (2 * D2) hchain hchunks
    have ha : ((-2 * D2 : Int) : ℝ) / (D2 : ℝ) = -2 := by push_cast; field_simp [hD2.ne']
    have hb : ((2 * D2 : Int) : ℝ) / (D2 : ℝ) = 2 := by push_cast; field_simp [hD2.ne']
    rw [ha, hb, hsum] at hch
    exact hch
  -- Upper bound on ∫_{-2}^2 WFun bin t * Lambda N A B t dt
  have hupper : ∫ t in (-2 : ℝ)..2, WFun bin t * Lambda N A B t ≤
      ((MaxOverlap A B : ℝ) / N) * ((denHi : ℝ) / (TS : ℝ)) := by
    have hL := continuous_Lambda N A B
    have hW := continuous_WFun bin
    have hmax : Continuous (fun t => ((MaxOverlap A B : ℝ) / N) * max (WFun bin t) 0) :=
      continuous_const.mul (hW.max continuous_const)
    have hpt : ∀ t ∈ Set.Icc (-2 : ℝ) 2,
        WFun bin t * Lambda N A B t ≤ ((MaxOverlap A B : ℝ) / N) * max (WFun bin t) 0 := by
      intro t _
      have h1 : WFun bin t * Lambda N A B t ≤ max (WFun bin t) 0 * Lambda N A B t :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Lambda_nonneg N A B t)
      have h2 : max (WFun bin t) 0 * Lambda N A B t ≤ max (WFun bin t) 0 * ((MaxOverlap A B : ℝ) /
        N) :=
        mul_le_mul_of_nonneg_left (Lambda_le_maxOverlap_div hN A B t) (le_max_right _ _)
      linarith
    have hiWL : IntervalIntegrable (fun t => WFun bin t * Lambda N A B t) volume (-2) 2 :=
      (hW.mul hL).intervalIntegrable _ _
    have hiMax : IntervalIntegrable (fun t => ((MaxOverlap A B : ℝ) / N) * max (WFun bin t) 0)
      volume (-2) 2 :=
      hmax.intervalIntegrable _ _
    have hint := intervalIntegral.integral_mono_on (by norm_num : (-2 : ℝ) ≤ 2) hiWL hiMax hpt
    rw [intervalIntegral.integral_const_mul] at hint
    have hMN : 0 ≤ (MaxOverlap A B : ℝ) / N := by positivity
    exact hint.trans (mul_le_mul_of_nonneg_left hden_int hMN)
  -- Lower bound on ∫_{-2}^2 WFun bin t * Lambda N A B t dt
  have hlower : (numLo : ℝ) / (TS : ℝ) ≤ ∫ t in (-2 : ℝ)..2, WFun bin t * Lambda N A B t := by
    have hL := continuous_Lambda N A B
    have hgamC : Continuous (gamW bin.gamSin) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gamW bin.gamSin t).continuousAt
    have hfreqC : Continuous (freqW bin.freqs) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_freqW bin.freqs t).continuousAt
    have hsplit : (fun t => WFun bin t * Lambda N A B t) =
        fun t => (c0R bin * Lambda N A B t + c1R bin * (t * Lambda N A B t) + c2R bin * (t ^ 2 *
          Lambda N A B t)) +
                 gamW bin.gamSin t * Lambda N A B t + freqW bin.freqs t * Lambda N A B t := by
      ext t; unfold WFun; ring
    have hi0 : IntervalIntegrable (fun t => c0R bin * Lambda N A B t) volume (-2) 2 :=
      (continuous_const.mul hL).intervalIntegrable _ _
    have hi1 : IntervalIntegrable (fun t => c1R bin * (t * Lambda N A B t)) volume (-2) 2 :=
      (continuous_const.mul (continuous_id.mul hL)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => c2R bin * (t ^ 2 * Lambda N A B t)) volume (-2) 2 :=
      (continuous_const.mul ((continuous_pow 2).mul hL)).intervalIntegrable _ _
    have hiG : IntervalIntegrable (fun t => gamW bin.gamSin t * Lambda N A B t) volume (-2) 2 :=
      (hgamC.mul hL).intervalIntegrable _ _
    have hiF : IntervalIntegrable (fun t => freqW bin.freqs t * Lambda N A B t) volume (-2) 2 :=
      (hfreqC.mul hL).intervalIntegrable _ _
    rw [hsplit,
      intervalIntegral.integral_add ((hi0.add hi1).add hi2 |>.add hiG) hiF,
      intervalIntegral.integral_add ((hi0.add hi1).add hi2) hiG,
      intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
      integral_Lambda_eq_one hN hdisj hunion hcard,
      integral_t_mul_Lambda hN hdisj hunion hcard,
      integral_t_sq_mul_Lambda hN hdisj hunion hcard,
      integral_gamW_mul_Lambda hN hdisj hunion bin.gamSin hgam]
    have hFge := integral_freqW_mul_Lambda_ge hN hdisj hunion bin.freqs hfreq
    -- Concavity of quadratic poly(mu) since c2R ≤ 0
    let poly : ℝ → ℝ := fun μ => c0R bin + 2 * c1R bin * μ + c2R bin * (2 / 3 + 2 * μ ^ 2)
    have hpoly_ge : min (poly ((bin.muLoNum : ℝ) / (bin.muLoDen : ℝ)))
        (poly ((bin.muHiNum : ℝ) / (bin.muHiDen : ℝ))) ≤ poly (muF N A) := by
      set a := (bin.muLoNum : ℝ) / (bin.muLoDen : ℝ)
      set b := (bin.muHiNum : ℝ) / (bin.muHiDen : ℝ)
      set μ := muF N A
      have hc2R : c2R bin ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc2) hCDEN.le
      rcases eq_or_lt_of_le hmuord with heq | hlt
      · have hμ : μ = a := le_antisymm (heq ▸ hmu_hi) hmu_lo
        rw [hμ]; exact min_le_left _ _
      · have hba : 0 < b - a := sub_pos.mpr hlt
        have hid : (b - a) * poly μ - ((b - μ) * poly a + (μ - a) * poly b) =
            -2 * c2R bin * (b - a) * (μ - a) * (b - μ) := by dsimp only [poly]; ring
        have hnn : 0 ≤ -2 * c2R bin * (b - a) * (μ - a) * (b - μ) := by
          have h1 : 0 ≤ -2 * c2R bin := by linarith
          have h2 : 0 ≤ μ - a := by linarith
          have h3 : 0 ≤ b - μ := by linarith
          positivity
        have hconv : (b - μ) * min (poly a) (poly b) + (μ - a) * min (poly a) (poly b) ≤
            (b - μ) * poly a + (μ - a) * poly b :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith))
        nlinarith
    have hpolyLo_bound : ∀ p q : Int, 0 < q →
        (polyMuLo bin p q : ℝ) / (TS : ℝ) ≤ poly ((p : ℝ) / (q : ℝ)) := by
      intro p q hq
      have hden : (0 : Int) < 3 * CDEN * q * q := by
        have h1 : (0 : Int) < CDEN := by decide
        positivity
      have hfl := ediv_floor_le
        ((3 * bin.c0Num * q * q + 6 * bin.c1Num * p * q + bin.c2Num * (2 * q * q + 6 * p * p)) * TS)
        (3 * CDEN * q * q) hden
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hrew : (((3 * bin.c0Num * q * q + 6 * bin.c1Num * p * q + bin.c2Num * (2 * q * q + 6 * p
        * p)) * TS : Int) : ℝ) /
          ((3 * CDEN * q * q : Int) : ℝ) = poly ((p : ℝ) / (q : ℝ)) * (TS : ℝ) := by
        dsimp only [poly]; unfold c0R c1R c2R
        have h1 := hCDEN.ne'; have h2 := hqR.ne'
        push_cast; field_simp; ring
      rw [hrew] at hfl
      exact (div_le_iff₀ hTS).mpr hfl
    have hnum_r : (numLo : ℝ) / (TS : ℝ) ≤
        min (poly ((bin.muLoNum : ℝ) / (bin.muLoDen : ℝ))) (poly ((bin.muHiNum : ℝ) / (bin.muHiDen
          : ℝ))) -
        (sumFreqPen bin.freqs : ℝ) / (TS : ℝ) := by
      unfold checkNumLo at hnum
      simp only [decide_eq_true_eq] at hnum
      have hc : (numLo : ℝ) ≤ (min (polyMuLo bin bin.muLoNum bin.muLoDen) (polyMuLo bin bin.muHiNum
        bin.muHiDen) : ℝ) -
          (sumFreqPen bin.freqs : ℝ) := by exact_mod_cast hnum
      have hmin_div : (min (polyMuLo bin bin.muLoNum bin.muLoDen) (polyMuLo bin bin.muHiNum
        bin.muHiDen) : ℝ) / (TS : ℝ) =
          min ((polyMuLo bin bin.muLoNum bin.muLoDen : ℝ) / (TS : ℝ)) ((polyMuLo bin bin.muHiNum
            bin.muHiDen : ℝ) / (TS : ℝ)) :=
        (min_div_div_right hTS.le _ _).symm
      have h1 := hpolyLo_bound bin.muLoNum bin.muLoDen hml
      have h2 := hpolyLo_bound bin.muHiNum bin.muHiDen hmh
      have hmin_le : min ((polyMuLo bin bin.muLoNum bin.muLoDen : ℝ) / (TS : ℝ))
          ((polyMuLo bin bin.muHiNum bin.muHiDen : ℝ) / (TS : ℝ)) ≤
          min (poly ((bin.muLoNum : ℝ) / (bin.muLoDen : ℝ))) (poly ((bin.muHiNum : ℝ) /
            (bin.muHiDen : ℝ))) :=
        le_min ((min_le_left _ _).trans h1) ((min_le_right _ _).trans h2)
      have hdiv : (numLo : ℝ) / (TS : ℝ) ≤
          (min (polyMuLo bin bin.muLoNum bin.muLoDen) (polyMuLo bin bin.muHiNum bin.muHiDen) : ℝ) /
            (TS : ℝ) -
          (sumFreqPen bin.freqs : ℝ) / (TS : ℝ) := by
        rw [← sub_div]; exact (div_le_div_iff_of_pos_right hTS).mpr hc
      linarith
    have hpoly_eq : c0R bin * 1 + c1R bin * (2 * muF N A) + c2R bin * (2 / 3 + 2 * muF N A ^ 2) =
      poly (muF N A) := by
      dsimp only [poly]; ring
    linarith
  -- Combine lower and upper bounds via hratio
  have hden_pos : (0 : ℝ) < (denHi : ℝ) / (TS : ℝ) := div_pos (by exact_mod_cast hratio.1) hTS
  have hrat_r : (38058 : ℝ) / 100000 * ((denHi : ℝ) / (TS : ℝ)) ≤ (numLo : ℝ) / (TS : ℝ) := by
    have hc : (38058 : ℝ) * (denHi : ℝ) ≤ 100000 * (numLo : ℝ) := by exact_mod_cast hratio.2
    have h1 : (38058 : ℝ) / 100000 * (denHi : ℝ) ≤ (numLo : ℝ) := by linarith
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hTS).mpr h1
  have hfinal : (38058 : ℝ) / 100000 * ((denHi : ℝ) / (TS : ℝ)) ≤
      ((MaxOverlap A B : ℝ) / N) * ((denHi : ℝ) / (TS : ℝ)) := by linarith
  exact le_of_mul_le_mul_right hfinal hden_pos

/-! ### 4. Main Regime II Theorem -/

/-- **Regime II Lower Bound**: For any balanced partition $A \sqcup B = \{1, \dots, 2N\}$ with
$81/25000 \le \mu_f \le 11/50$, we have $\mathrm{MaxOverlap}(A, B) / N \ge 38058 / 100000$. -/
theorem regime2_lower_bound {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card)
    (hmu_lo : 81 / 25000 ≤ muF N A) (hmu_hi : muF N A ≤ 11 / 50) :
    (38058 : ℝ) / 100000 ≤ (MaxOverlap A B : ℝ) / N := by
  by_cases h1 : muF N A ≤ 149 / 20000
  · exact regime2_bin_lower_bound hN hdisj hunion hcard
      Regime2Bin0Cert.bin0Data Regime2Bin0Cert.bin0Chunks
      Regime2Bin0Cert.bin0NumLo Regime2Bin0Cert.bin0DenHi
      Regime2Bin0Cert.h_bin0_b2 Regime2Bin0Cert.h_bin0_numLo
      Regime2Bin0Cert.h_bin0_chunks_ok Regime2Bin0Cert.h_bin0_chain
      Regime2Bin0Cert.h_bin0_sum Regime2Bin0Cert.h_bin0_ratio
      (by unfold Regime2Bin0Cert.bin0Data; norm_num; exact hmu_lo)
      (by unfold Regime2Bin0Cert.bin0Data; norm_num; exact h1)
  · by_cases h2 : muF N A ≤ 121 / 3125
    · exact regime2_bin_lower_bound hN hdisj hunion hcard
        Regime2Bin1Cert.bin1Data Regime2Bin1Cert.bin1Chunks
        Regime2Bin1Cert.bin1NumLo Regime2Bin1Cert.bin1DenHi
        Regime2Bin1Cert.h_bin1_b2 Regime2Bin1Cert.h_bin1_numLo
        Regime2Bin1Cert.h_bin1_chunks_ok Regime2Bin1Cert.h_bin1_chain
        Regime2Bin1Cert.h_bin1_sum Regime2Bin1Cert.h_bin1_ratio
        (by unfold Regime2Bin1Cert.bin1Data; norm_num; linarith)
        (by unfold Regime2Bin1Cert.bin1Data; norm_num; exact h2)
    · exact regime2_bin_lower_bound hN hdisj hunion hcard
        Regime2Bin2Cert.bin2Data Regime2Bin2Cert.bin2Chunks
        Regime2Bin2Cert.bin2NumLo Regime2Bin2Cert.bin2DenHi
        Regime2Bin2Cert.h_bin2_b2 Regime2Bin2Cert.h_bin2_numLo
        Regime2Bin2Cert.h_bin2_chunks_ok Regime2Bin2Cert.h_bin2_chain
        Regime2Bin2Cert.h_bin2_sum Regime2Bin2Cert.h_bin2_ratio
        (by unfold Regime2Bin2Cert.bin2Data; norm_num; linarith)
        (by unfold Regime2Bin2Cert.bin2Data; norm_num; exact hmu_hi)

end Erdos36.Regime2
