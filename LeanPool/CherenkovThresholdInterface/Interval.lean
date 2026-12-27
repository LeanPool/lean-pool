/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.CherenkovThresholdInterface.Basic
import Mathlib.Algebra.Order.Field.Rat
import TauCeti.Algebra.Field.LinearFractional

/-! # Cherenkov threshold interface: intervals

A readout interval with lower endpoint at least the sharp threshold and upper
endpoint below one gives attained width bounds and an exact span. A width interval
with positive lower endpoint gives bounds on its readouts. Two systems that
share a width have overlapping recovered intervals when both upper threshold
endpoints are below one. The span specializes Tau Ceti's linear-fractional
difference identity.
-/

namespace LeanPool.CherenkovThresholdInterface

public section
theorem recWidth_span {H e t1 t2 : Rat}
    (ht1 : t1 < 1) (ht2 : t2 < 1) :
    recWidth H e t2 - recWidth H e t1
      = H * e * (t2 - t1) / ((1 - t1) * (1 - t2)) := by
  have first_nonzero : (-1 : Rat) * t1 + 1 ≠ 0 := by grind
  have second_nonzero : (-1 : Rat) * t2 + 1 ≠ 0 := by grind
  have span := TauCeti.moebius_sub_moebius
    (a := e) (b := 0) first_nonzero second_nonzero
  unfold recWidth
  have simplified : e * t2 / (1 - t2) - e * t1 / (1 - t1) =
      e * (t2 - t1) / ((1 - t1) * (1 - t2)) := by grind
  calc
    H * (e * t2 / (1 - t2) - 1) - H * (e * t1 / (1 - t1) - 1) =
      H * (e * t2 / (1 - t2) - e * t1 / (1 - t1)) := by grind
    _ = H * e * (t2 - t1) / ((1 - t1) * (1 - t2)) := by rw [simplified]; grind

theorem recWidth_le_of_le_thresh {H sigma e t : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (he : 0 < e)
    (h : t ≤ thresh H sigma e) :
    recWidth H e t ≤ sigma := by
  have ht : thresh H sigma e < 1 :=
    thresh_lt_one hH (by grind) he
  have e1 := recWidth_le_of_le_t hH he h ht
  rw [recWidth_thresh hH hs he] at e1
  exact e1

theorem le_recWidth_of_thresh_le {H sigma e t : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (he : 0 < e)
    (h : thresh H sigma e ≤ t) (ht : t < 1) :
    sigma ≤ recWidth H e t := by
  have e1 := recWidth_le_of_le_t hH he h ht
  rw [recWidth_thresh hH hs he] at e1
  exact e1

theorem recWidth_nonneg_of_sharp_le {H e t : Rat}
    (hH : 0 < H) (he : 0 < e)
    (h : sharpThresh e ≤ t) (ht : t < 1) :
    0 ≤ recWidth H e t := by
  have e1 : recWidth H e (sharpThresh e)
      ≤ recWidth H e t :=
    recWidth_le_of_le_t hH he h ht
  have e2 : recWidth H e (sharpThresh e) = 0 := by
    unfold recWidth sharpThresh sharpIndex
    have h1 : (1 : Rat) + e ≠ 0 := by grind
    have h2 : (1 : Rat) - 1 / (1 + e) ≠ 0 := by
      have hlt := sharpThresh_lt_one he
      unfold sharpThresh at hlt
      grind
    grind
  grind

theorem thresh_le_of_le {H s1 s2 e : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (he : 0 < e)
    (h : s1 ≤ s2) :
    thresh H s1 e ≤ thresh H s2 e := by
  by_cases heq : s1 = s2
  · rw [heq]
  · have hlt := thresh_mono_sigma hH hs1 he
      (show s1 < s2 by grind)
    grind

theorem load_le_of_le {H s1 s2 e beta : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (he : 0 < e)
    (hb : 0 < beta) (h : s1 ≤ s2) :
    load H s2 e beta ≤ load H s1 e beta := by
  by_cases heq : s1 = s2
  · rw [heq]
  · have hlt := load_antitone_sigma hH hs1 he hb
      (show s1 < s2 by grind)
    grind

theorem coneSq_le_of_le {H s1 s2 e beta : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (he : 0 < e)
    (hb : 0 < beta) (h : s1 ≤ s2) :
    coneSq H s1 e beta ≤ coneSq H s2 e beta := by
  by_cases heq : s1 = s2
  · rw [heq]
  · have hlt := coneSq_mono_sigma hH hs1 he hb
      (show s1 < s2 by grind)
    grind

theorem yieldF_le_of_le {H s1 s2 e beta : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (he : 0 < e)
    (hb : 0 < beta) (h : s1 ≤ s2) :
    yieldF H s2 e beta ≤ yieldF H s1 e beta := by
  by_cases heq : s1 = s2
  · rw [heq]
  · have hlt := yieldF_antitone_sigma hH hs1 he hb
      (show s1 < s2 by grind)
    grind

theorem margin_le_of_le {H s1 s2 e beta : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (he : 0 < e)
    (hb : 0 < beta) (h : s1 ≤ s2) :
    margin H s2 e beta ≤ margin H s1 e beta := by
  by_cases heq : s1 = s2
  · rw [heq]
  · have hlt := margin_antitone_sigma hH hs1 he hb
      (show s1 < s2 by grind)
    grind

theorem refIndex_le_of_le {H s1 s2 e : Rat}
    (hH : 0 < H) (hs1 : 0 < s1) (he : 0 < e)
    (h : s1 ≤ s2) :
    refIndex H s2 e ≤ refIndex H s1 e := by
  by_cases heq : s1 = s2
  · rw [heq]
  · have hlt := refIndex_antitone_sigma hH hs1 he
      (show s1 < s2 by grind)
    grind

theorem interval_load_readout {H sigma e beta L1 L2 : Rat}
    (hH : 0 < H) (hs : 0 < sigma) (he : 0 < e)
    (hb : 0 < beta) (h1 : L1 ≤ load H sigma e beta)
    (h2 : load H sigma e beta ≤ L2) (hL1 : beta < L1) :
    recWidthLoad H e beta L2 ≤ sigma
      ∧ sigma ≤ recWidthLoad H e beta L1 := by
  constructor
  · by_cases heq : load H sigma e beta = L2
    · rw [← heq, recWidthLoad_load hH hs he hb]
    · have hbeta : beta < load H sigma e beta :=
        beta_lt_load hH (by grind) he hb
      have hlt := recWidthLoad_antitone_L hH he hb
        (show load H sigma e beta < L2 by grind) hbeta
      rw [recWidthLoad_load hH hs he hb] at hlt
      grind
  · by_cases heq : L1 = load H sigma e beta
    · rw [heq, recWidthLoad_load hH hs he hb]
    · have hlt := recWidthLoad_antitone_L hH he hb
        (show L1 < load H sigma e beta by grind) hL1
      rw [recWidthLoad_load hH hs he hb] at hlt
      grind


/-! ## Main results -/

theorem interval_readout_bounds {H sigma e t1 t2 : Rat}
    (hH : 0 < H) (hs : 0 < sigma)
    (he : 0 < e) (hsharp : sharpThresh e ≤ t1)
    (h1 : t1 ≤ thresh H sigma e) (h2 : thresh H sigma e ≤ t2)
    (ht2 : t2 < 1) :
    recWidth H e t1 ≤ sigma
    ∧ sigma ≤ recWidth H e t2
    ∧ recWidth H e t2 - recWidth H e t1 = H * e * (t2 - t1) / ((1 - t1)
      * (1 - t2))
    ∧ (∃ s : Rat, 0 ≤ s
    ∧ thresh H s e = t1
    ∧ recWidth H e t1 = s)
    ∧ (∃ s : Rat, 0 ≤ s
    ∧ thresh H s e = t2
    ∧ recWidth H e t2 = s) := by
  have ht1 : t1 < 1 := by
    have hp : thresh H sigma e < 1 :=
      thresh_lt_one hH (by grind) he
    grind
  refine ⟨recWidth_le_of_le_thresh hH hs he h1,
    le_recWidth_of_thresh_le hH hs he h2 ht2,
    recWidth_span ht1 ht2, ?_, ?_⟩
  · refine ⟨recWidth H e t1,
      recWidth_nonneg_of_sharp_le hH he hsharp ht1,
      ?_, rfl⟩
    have hp0 : t1 ≠ 0 := by
      have hp : 0 < sharpThresh e := sharpThresh_pos he
      grind
    have hp1 : t1 ≠ 1 := by
      have hp : thresh H sigma e < 1 :=
        thresh_lt_one hH (by grind) he
      grind
    exact thresh_recWidth hH he hp0 hp1
  · refine ⟨recWidth H e t2, ?_, ?_, rfl⟩
    · have e1 := le_recWidth_of_thresh_le hH hs he h2 ht2
      grind
    · have hp0 : t2 ≠ 0 := by
        have hp : 0 < thresh H sigma e :=
          thresh_pos hH (by grind) he
        grind
      exact thresh_recWidth hH he hp0 (by grind)

theorem interval_width_bounds {H s1 s2 e beta : Rat}
    (hH : 0 < H) (hs1 : 0 < s1)
    (he : 0 < e) (hb : 0 < beta) :
    (∀ sigma : Rat, s1 ≤ sigma → sigma ≤ s2 → thresh H s1 e ≤ thresh H
      sigma e
    ∧ thresh H sigma e ≤ thresh H s2 e
    ∧ load H s2 e beta ≤ load H sigma e beta
    ∧ load H sigma e beta ≤ load H s1 e beta
    ∧ coneSq H s1 e beta ≤ coneSq H sigma e beta
    ∧ coneSq H sigma e beta ≤ coneSq H s2 e beta
    ∧ yieldF H s2 e beta ≤ yieldF H sigma e beta
    ∧ yieldF H sigma e beta ≤ yieldF H s1 e beta
    ∧ margin H s2 e beta ≤ margin H sigma e beta
    ∧ margin H sigma e beta ≤ margin H s1 e beta
    ∧ refIndex H s2 e ≤ refIndex H sigma e
    ∧ refIndex H sigma e ≤ refIndex H s1 e) := by
  intro sigma h1 h2
  have hsig : 0 < sigma := by grind
  exact ⟨thresh_le_of_le hH hs1 he h1,
    thresh_le_of_le hH hsig he h2,
    load_le_of_le hH hsig he hb h2,
    load_le_of_le hH hs1 he hb h1,
    coneSq_le_of_le hH hs1 he hb h1,
    coneSq_le_of_le hH hsig he hb h2,
    yieldF_le_of_le hH hsig he hb h2,
    yieldF_le_of_le hH hs1 he hb h1,
    margin_le_of_le hH hsig he hb h2,
    margin_le_of_le hH hs1 he hb h1,
    refIndex_le_of_le hH hsig he h2,
    refIndex_le_of_le hH hs1 he h1⟩

theorem interval_common_width {H1 H2 sigma e1 e2 t1 t2 u1 u2 : Rat}
    (hH1 : 0 < H1) (hH2 : 0 < H2)
    (hs : 0 < sigma) (he1 : 0 < e1)
    (he2 : 0 < e2) (h1 : t1 ≤ thresh H1 sigma e1)
    (h2 : thresh H1 sigma e1 ≤ t2) (ht2 : t2 < 1)
    (h3 : u1 ≤ thresh H2 sigma e2) (h4 : thresh H2 sigma e2 ≤ u2)
    (hu2 : u2 < 1) :
    recWidth H1 e1 t1 ≤ sigma
    ∧ sigma ≤ recWidth H1 e1 t2
    ∧ recWidth H2 e2 u1 ≤ sigma
    ∧ sigma ≤ recWidth H2 e2 u2
    ∧ ¬ (recWidth H1 e1 t2 < recWidth H2 e2 u1)
    ∧ ¬ (recWidth H2 e2 u2 < recWidth H1 e1 t1) := by
  have e1 := recWidth_le_of_le_thresh hH1 hs he1 h1
  have e2 := le_recWidth_of_thresh_le hH1 hs he1 h2 ht2
  have e3 := recWidth_le_of_le_thresh hH2 hs he2 h3
  have e4 := le_recWidth_of_thresh_le hH2 hs he2 h4 hu2
  exact ⟨e1, e2, e3, e4, by grind, by grind⟩

end

end CherenkovThresholdInterface

end LeanPool
