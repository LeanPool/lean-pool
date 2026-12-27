/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Final

/-! # [Jas26b, Proposition 3.1(b)], the continuation of the multiplier along a satellite copy

`exists_copyMult`: `CopyMult` from [Mil00b, Corollary 9.2] (`CopyWake`, ACCEPTED): the cycle
continues over the wake of the attached component, which contains the copy except its root.
At the root the multiplier is `e(t) ≠ 1`, and the continuation is the inverse of the chart. -/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC
open MLC.SatFam MLC.AMap MLC.SatAll

/--
**[Mil00b, Corollary 9.2]** for the satellites of the components of satellite words. PROVED where
used (`RecordWire.Param.copyWake`): the attracting cycle of `T.main w` continues holomorphically
over the wake `W` of
`T.main (w ++ [i])`, and is repelling there; `W` contains the copy `w ++ [i]` except its root (the
parameters of the copy are in the limb
`M ∩ closure W`, and the limb meets the boundary of the wake only at the root [Mil00b, Theorem
1.2]; that the copy lies in the limb is part of the Douady-Hubbard theory of tuning, which
[Mil00b, Section 8] outlines without proof and without this statement). -/
def CopyWake (T : TuningData) : Prop :=
  ∀ w i,
    (∀ j ∈ w, T.satellite j) →
      T.satellite i →
        ∀ {κ εF : ℝ} {ψp ψ : ℂ → ℂ} {ξ : ℂ} {V : ℂ → ℂ},
          κ ∈ Ioo (0 : ℝ) (1 / 2) →
            SatCore κ εF ψp ψ (T.wordPeriod w) (T.period i) ξ V →
              ψp '' ball 0 1 = T.main w →
                ψ '' ball 0 1 = T.main (w ++ [i]) →
                  ∃ mm W,
                    Wake ψp ψ mm W ∧
                      DifferentiableOn ℂ mm W ∧
                        Subtype.val '' T.copy (w ++ [i]) ⊆ insert (T.root (w ++ [i])) W

/-- at the root the continued multiplier is `ξ` -/
lemma wake_root {κ : ℝ} (hκ : 0 < κ) {ψp ψ : ℂ → ℂ} {ξ : ℂ} (hp : Chart.IsChart' κ ψp)
    (hξ : ‖ξ‖ = 1) (hr : ψ 1 = ψp ξ) {mm : ℂ → ℂ} {W : Set ℂ} (hW : Wake ψp ψ mm W) :
    mm (ψ 1) = ξ :=
  by
  have hc : Tendsto (fun η => mm (ψp η)) (𝓝[ball 0 1] ξ) (𝓝 (mm (ψp ξ))) :=
    by
    have h1 : ContinuousAt ψp ξ :=
      (hp.diff.differentiableAt
          (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, hξ]; linarith))).continuousAt
    have h2 : ContinuousAt mm (ψp ξ) := by have := hW.an.continuousAt; rwa [hr] at this
    exact (ContinuousAt.comp (g := mm) h2 h1).tendsto.mono_left nhdsWithin_le_nhds
  have : (𝓝[ball (0 : ℂ) 1] ξ).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero,
      mem_closedBall_zero_iff, hξ]
  rw [hr]
  refine tendsto_nhds_unique (hc.congr' ?_) (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with η hη
  obtain ⟨h3, h4⟩ := hW.par _ ⟨η, hη, rfl⟩
  exact injOn_of_chart' hp (mem_ball_zero_iff.2 h3) hη h4

theorem exists_copyMult {T : TuningData} {rot : T.P → ℝ} (h : CopyWake T) {κ εF : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) {ψ : List T.P → ℂ → ℂ}
    (hW : ∀ w, (∀ i ∈ w, T.satellite i) → WordChart T κ w (ψ w))
    (hR :
      ∀ w i,
        (∀ j ∈ w, T.satellite j) →
          T.satellite i → T.root (w ++ [i]) = ψ w (Chart.e (rot i)))
    (hX :
      ∀ w i,
        (∀ j ∈ w, T.satellite j) →
          T.satellite i → ∃ X : SatComp κ εF, IsSatComp T rot ψ w i X) :
    ∃ μ U, CopyMult T rot μ U :=
  by
  have key :
    ∀ w i,
      ∃ (mm : ℂ → ℂ) (U : Set ℂ),
        (∀ j ∈ w, T.satellite j) →
          T.satellite i →
            IsOpen U ∧
              Subtype.val '' T.copy (w ++ [i]) ⊆ U ∧
                DifferentiableOn ℂ mm U ∧
                  mm (T.root (w ++ [i])) = Chart.e (rot i) ∧
                    ∀ c ∈ T.main w,
                      ‖mm c‖ < 1 ∧ ∃ z, FinOrb.IsCycle c (T.wordPeriod w) z (mm c) :=
    fun w i => by
    by_cases hh : (∀ j ∈ w, T.satellite j) ∧ T.satellite i
    swap
    · exact ⟨0, ∅, fun h1 h2 => absurd ⟨h1, h2⟩ hh⟩
    obtain ⟨hw, hi⟩ := hh
    have hwi : ∀ j ∈ w ++ [i], T.satellite j := fun j hj =>
      by
      rcases List.mem_append.1 hj with h | h
      · exact hw j h
      · rw [List.mem_singleton.1 h]; exact hi
    obtain ⟨X, e1, e2, e3, e4, e5⟩ := hX w i hw hi
    have C := X.core
    rw [e1, e2, e3, e4, e5] at C
    obtain ⟨mm, W, h1, h2, h3⟩ := h w i hw hi hκ C (hW w hw).image (hW _ hwi).image
    have hroot : ψ (w ++ [i]) 1 = T.root (w ++ [i]) := by rw [hR w i hw hi]; exact C.root
    obtain ⟨r, hr, hd⟩ := Metric.eventually_nhds_iff_ball.1 h1.an.eventually_analyticAt
    rw [hroot] at hd
    refine
      ⟨mm, W ∪ ball (T.root (w ++ [i])) r, fun _ _ =>
        ⟨h1.isOpen.union isOpen_ball, fun c hc => ?_, fun c hc => ?_, ?_, fun c hc => ?_⟩⟩
    · rcases h3 hc with rfl | h4
      · exact .inr (mem_ball_self hr)
      · exact .inl h4
    · rcases hc with hc | hc
      · exact (h2.differentiableAt (h1.isOpen.mem_nhds hc)).differentiableWithinAt
      · exact (hd c hc).differentiableAt.differentiableWithinAt
    · rw [← hroot]; exact wake_root hκ.1 C.parent (Chart.norm_e _) C.root h1
    · rw [← (hW w hw).image] at hc
      obtain ⟨h4, h5⟩ := h1.par c hc
      obtain ⟨z, hz⟩ := (hW w hw).comp.att _ h4
      rw [h5] at hz
      exact ⟨h4, z, hz⟩
  choose μ U H using key
  exact
    ⟨μ, U, fun w i hw hi => (H w i hw hi).1, fun w i hw hi => (H w i hw hi).2.1,
      fun w i hw hi => (H w i hw hi).2.2.1, fun w i hw hi => (H w i hw hi).2.2.2.1,
      fun w i hw hi => Eventually.of_forall fun c hc => (H w i hw hi).2.2.2.2 c hc⟩

end MLC
