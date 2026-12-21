/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.QueueMaps
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The tandem-queue identity (SS23b Lemma 7.6)

Seppäläinen–Sorensen (Prob. Math. Phys. 4 (2023), arXiv:2112.10729v5, Lemma 7.6): if
`B¹, Z¹, Z²` have slopes `a < b₁ < b₂` and `B² = R(Z¹, B¹)`, then
`D(D(Z², B²), D(Z¹, B¹)) = D(D(Z², Z¹), B¹)`.

After cancelling the explicit terms, the proof reduces (SS23b (7.8) = (7.9)) to the identity
`G(t) + sup_{s ≥ t} [g(s) - 2 G(s) + sup_{u ≥ s} (h(u) + G(u))] = sup_{t ≤ s ≤ u} [g(s) + h(u)]`,
with `g = B¹ - Z¹`, `h = Z¹ - Z²`, `G = sup_{· ≤ s} g`. We prove it by the case analysis of SS23b:
the upper bound uses that the drop of `G` on `[t, s]` is attained, the lower bound uses the last
point `w ∈ [s, u]` where `g` reaches `G(u)` (the point `w*` of SS23b, Figure 7.1). -/

public section

open Set Filter
open scoped Topology

namespace KPZIdentification.StationaryHorizon

section Star

variable {g h : C(ℝ, ℝ)}

theorem futureDecay_add (hg : FutureDecay g) (hh : FutureDecay h) : FutureDecay (g + h) := by
  unfold FutureDecay at *
  rw [ContinuousMap.coe_add]
  exact hg.atBot_add_atBot hh

/-- The inner path `g - 2 G + sup_{· ≤ u} (h + G)` of SS23b (7.8). -/
@[expose] noncomputable def tandemInner (g h : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  g - (2 : ℝ) • fsup g + fsup (h + fsup g)

theorem tandemInner_apply (g h : C(ℝ, ℝ)) (s : ℝ) :
    tandemInner g h s = g s - 2 * fsup g s + fsup (h + fsup g) s := by
  simp [tandemInner]

private theorem fsup_add_le (hg : FutureDecay g) (hh : FutureDecay h) (s : ℝ) :
    fsup (h + fsup g) s ≤ fsup h s + fsup g s := by
  refine fsup_le (futureDecay_add hh (fsup_futureDecay hg)) fun x hx => ?_
  simp only [ContinuousMap.add_apply]
  linarith [le_fsup hh hx, fsup_antitone hg hx]

theorem futureDecay_tandemInner (hg : FutureDecay g) (hh : FutureDecay h) :
    FutureDecay (tandemInner g h) := by
  have hH := fsup_futureDecay hh
  unfold FutureDecay at *
  refine tendsto_atBot_mono (fun s => ?_) hH
  rw [tandemInner_apply]
  linarith [self_le_fsup hg s, fsup_add_le hg hh s]

/-- Upper bound in SS23b (7.8) ≤ (7.9). -/
private theorem star_le (hg : FutureDecay g) (hh : FutureDecay h) (t : ℝ) :
    fsup g t + fsup (tandemInner g h) t ≤ fsup (g + fsup h) t := by
  have hG := fsup_futureDecay hg
  have hM := futureDecay_add hg (fsup_futureDecay hh)
  have hgh := futureDecay_add hh hG
  suffices fsup (tandemInner g h) t ≤ fsup (g + fsup h) t - fsup g t by linarith
  refine fsup_le (futureDecay_tandemInner hg hh) fun s hs => ?_
  rw [tandemInner_apply]
  obtain ⟨u, hsu, hu⟩ := exists_fsup_eq hgh s
  simp only [ContinuousMap.add_apply] at hu
  rw [← hu]
  have hhu : h u ≤ fsup h s := le_fsup hh hsu
  have hGu : fsup g u ≤ fsup g s := fsup_antitone hg hsu
  have hgs : g s ≤ fsup g s := self_le_fsup hg s
  by_cases hGt : fsup g t ≤ fsup g s
  · have hMs : g s + fsup h s ≤ fsup (g + fsup h) t := by
      have := le_fsup hM hs
      simpa only [ContinuousMap.add_apply] using this
    linarith
  · obtain ⟨r, ⟨htr, hrs⟩, hr⟩ := exists_mem_Icc_eq_fsup hg (lt_of_not_ge hGt)
    have hMr : g r + fsup h r ≤ fsup (g + fsup h) t := by
      have := le_fsup hM htr
      simpa only [ContinuousMap.add_apply] using this
    have hhr : fsup h s ≤ fsup h r := fsup_antitone hh hrs
    linarith

/-- The last point `w ∈ [s, u]` with `g w ≥ G u` (SS23b, the point `w*`). -/
private theorem exists_last_point (hg : FutureDecay g) {s u : ℝ}
    (hex : ∃ x ∈ Icc s u, fsup g u ≤ g x) :
    ∃ w ∈ Icc s u, g w = fsup g u ∧ fsup g w = fsup g u := by
  set A := {x | x ∈ Icc s u ∧ fsup g u ≤ g x}
  have hAc : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_le continuous_const g.continuous)
  have hAne : A.Nonempty := by
    obtain ⟨x, hx, hgx⟩ := hex
    exact ⟨x, hx, hgx⟩
  set w := sSup A
  have hwA : w ∈ A := hAc.sSup_mem hAne
  have hbdd : BddAbove A := hAc.bddAbove
  have hafter : ∀ x ∈ Icc s u, w < x → g x < fsup g u := fun x hx hwx => by
    by_contra hcon
    exact absurd (le_csSup hbdd ⟨hx, le_of_not_gt hcon⟩) (not_le.2 hwx)
  have hgw : g w ≤ fsup g u := by
    rcases eq_or_lt_of_le hwA.1.2 with hwu | hwu
    · rw [hwu]; exact self_le_fsup hg u
    · by_contra hcon
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
        (g.continuous.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hcon)))
      set x := min (w + δ / 2) u
      have hwx : w < x := lt_min (by linarith) hwu
      have hxu : x ≤ u := min_le_right _ _
      have hdist : dist x w < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have : x ≤ w + δ / 2 := min_le_left _ _
        linarith
      exact absurd (hafter x ⟨hwA.1.1.trans hwx.le, hxu⟩ hwx) (not_lt.2 (hball hdist).le)
  have hgw' : g w = fsup g u := le_antisymm hgw hwA.2
  refine ⟨w, hwA.1, hgw', le_antisymm (fsup_le hg fun x hx => ?_) (fsup_antitone hg hwA.1.2)⟩
  rcases le_or_gt x u with hxu | hxu
  · rcases eq_or_lt_of_le hx with hxw | hxw
    · rw [← hxw]; exact hgw
    · exact (hafter x ⟨hwA.1.1.trans hxw.le, hxu⟩ hxw).le
  · exact le_fsup hg hxu.le

/-- Lower bound in SS23b (7.9) ≤ (7.8). -/
private theorem le_star (hg : FutureDecay g) (hh : FutureDecay h) (t : ℝ) :
    fsup (g + fsup h) t ≤ fsup g t + fsup (tandemInner g h) t := by
  have hG := fsup_futureDecay hg
  have hgh := futureDecay_add hh hG
  have hK := futureDecay_tandemInner hg hh
  refine fsup_le (futureDecay_add hg (fsup_futureDecay hh)) fun s hs => ?_
  simp only [ContinuousMap.add_apply]
  obtain ⟨u, hsu, hu⟩ := exists_fsup_eq hh s
  rw [← hu]
  have hgs : g s ≤ fsup g t := le_fsup hg hs
  by_cases hex : ∃ x ∈ Icc s u, fsup g u ≤ g x
  · obtain ⟨w, ⟨hsw, hwu⟩, hgw, hGw⟩ := exists_last_point hg hex
    have hKw : tandemInner g h w ≤ fsup (tandemInner g h) t := le_fsup hK (hs.trans hsw)
    have hHw : h u + fsup g u ≤ fsup (h + fsup g) w := by
      have := le_fsup hgh hwu
      simpa only [ContinuousMap.add_apply] using this
    rw [tandemInner_apply, hgw, hGw] at hKw
    linarith
  · push Not at hex
    have hGs : fsup g s = fsup g u := by
      refine le_antisymm (fsup_le hg fun x hx => ?_) (fsup_antitone hg hsu)
      rcases le_or_gt x u with hxu | hxu
      · exact (hex x ⟨hx, hxu⟩).le
      · exact le_fsup hg hxu.le
    have hKs : tandemInner g h s ≤ fsup (tandemInner g h) t := le_fsup hK hs
    have hHs : h u + fsup g u ≤ fsup (h + fsup g) s := by
      have := le_fsup hgh hsu
      simpa only [ContinuousMap.add_apply] using this
    have hGt : fsup g s ≤ fsup g t := fsup_antitone hg hs
    rw [tandemInner_apply] at hKs
    linarith

/-- SS23b (7.8) = (7.9). -/
theorem fsup_add_fsup_tandemInner (hg : FutureDecay g) (hh : FutureDecay h) (t : ℝ) :
    fsup g t + fsup (tandemInner g h) t = fsup (g + fsup h) t :=
  le_antisymm (star_le hg hh t) (le_star hg hh t)

end Star

/-- **SS23b Lemma 7.6.** With `B² = R(Z¹, B¹)`,
`D(D(Z², B²), D(Z¹, B¹)) = D(D(Z², Z¹), B¹)`, provided `B¹ - Z¹` and `Z¹ - Z²` tend to `-∞`. -/
theorem queueD_tandem {Z₁ Z₂ B₁ : C(ℝ, ℝ)} (hg : FutureDecay (B₁ - Z₁))
    (hh : FutureDecay (Z₁ - Z₂)) :
    queueD (queueD Z₂ (queueR Z₁ B₁)) (queueD Z₁ B₁) = queueD (queueD Z₂ Z₁) B₁ := by
  set g := B₁ - Z₁
  set h := Z₁ - Z₂
  have hG := fsup_futureDecay hg
  have hgh := futureDecay_add hh hG
  have hgh' := futureDecay_add hg (fsup_futureDecay hh)
  have hK := futureDecay_tandemInner hg hh
  -- Right side: `B¹ - D(Z², Z¹) = g + sup h - const`.
  have hR : B₁ - queueD Z₂ Z₁ = (g + fsup h) + ContinuousMap.const ℝ (-fsup h 0) := by
    ext t
    simp only [g, h, queueD_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
      ContinuousMap.const_apply]
    ring
  -- Left side: `B² - Z² = (h + G) - const` and `D(Z¹,B¹) - D(Z²,B²) = inner + const`.
  have h2 : queueR Z₁ B₁ - Z₂ = (h + fsup g) + ContinuousMap.const ℝ (-fsup g 0) := by
    ext t
    simp only [g, h, queueR_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
      ContinuousMap.const_apply]
    ring
  have hL : queueD Z₁ B₁ - queueD Z₂ (queueR Z₁ B₁) =
      tandemInner g h + ContinuousMap.const ℝ (2 * fsup g 0 - fsup (h + fsup g) 0) := by
    ext t
    simp only [queueD_apply, h2, fsup_add_const hgh, ContinuousMap.sub_apply,
      ContinuousMap.add_apply, ContinuousMap.const_apply, tandemInner_apply, queueR_apply]
    simp only [g, h, ContinuousMap.sub_apply]
    ring
  ext t
  have h0 := fsup_add_fsup_tandemInner hg hh 0
  have ht := fsup_add_fsup_tandemInner hg hh t
  simp only [queueD_apply (queueD Z₂ (queueR Z₁ B₁)), queueD_apply (queueD Z₂ Z₁), hL, hR,
    fsup_add_const hK, fsup_add_const hgh', ContinuousMap.add_apply, ContinuousMap.const_apply]
  rw [queueD_apply Z₁ B₁]
  linarith

end KPZIdentification.StationaryHorizon
