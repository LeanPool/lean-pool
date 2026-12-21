/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHLeftCutCappedSmallGaps
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMeasurableStripReversal
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStripMajorantReversal

/-! # CH strip small gaps theta -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open PathLaws.BrownianBridgeGibbs

namespace PathLaws.DL
open CHResidual

/-- Corwin–Hammond Lemma 5.10, equation (44), at both physical cuts. The
`ch_strip_left_cut_small_gaps_theta` uses the printed Θ, A₁ and A₂ argument;
`ch_measurable_strip_reversal` transfers the literal wall-conditioned law. -/
theorem ch_strip_two_cut_small_gaps (n : ℕ) (K : NNReal) (M U ε : ℝ)
    (hM : 0 ≤ M) (hU : 3 ≤ U) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (T : ℝ≥0) (hT : 3 ≤ (T : ℝ)) (_hTU : (T : ℝ) ≤ U)
      (f : ℝ → ℝ)
      (_hCM : ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) (T : ℝ)) g ∧
        (∀ t ∈ Icc (0 : ℝ) (T : ℝ), f t ≤ g t) ∧
        (∀ v : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) (T : ℝ)) v →
          (∀ t ∈ Icc (0 : ℝ) (T : ℝ), f t ≤ v t) → ∀ t ∈ Icc (0 : ℝ) (T : ℝ), g t ≤ v t) ∧
        LipschitzWith K (fun t : Icc (0 : ℝ) T => g t))
      (x y : Fin (n+1) → ℝ) (_hx : StrictMono x) (_hy : StrictMono y)
      (_hxm : ∀ i, |x i| ≤ M) (_hym : ∀ i, |y i| ≤ M)
      (_hfx : f 0 < x 0) (_hfy : f T < y 0)
      (t : Icc (0 : ℝ) T), (_ht : t.val = 1 ∨ t.val = (T : ℝ) - 1) →
      let h₀ : (0 : ℝ) < T := by linarith
      let μ := Measure.pi fun i : Fin (n+1) => (brownianBridgeLaw h₀ (x i) (y i)
        standardWienerPathLaw : Measure C(Interval T, ℝ))
      let A := {p : Fin (n+1) → C(Interval T, ℝ) |
        (∀ s ∈ stripTimes T, StrictMono (fun i => p i s)) ∧ ∀ s ∈ stripTimes T, f s < p 0 s}
      ENNReal.ofReal (1 - ε) < cond μ A {p | ∀ j : Fin n,
        δ < p j.castSucc.rev t - p j.succ.rev t} := by
  classical
  -- The left-cut construction chooses a single threshold before all data.
  obtain ⟨δ, hδ, hleft⟩ := ch_strip_left_cut_small_gaps_theta n K M U ε hM hU hε
  refine ⟨δ, hδ, ?_⟩
  intro T hT hTU f hCM x y hx hy hxm hym hfx hfy t ht h₀ μ A
  rcases ht with ht | ht
  · exact hleft T hT hTU f hCM x y hx hy hxm hym hfx hfy t ht
  · -- Reflect the least majorant and retain its Lipschitz constant.
    obtain ⟨g, hg, hfg, hleast, hK⟩ := hCM
    let fR : ℝ → ℝ := fun s => f ((T : ℝ) - s)
    have hCMR : ∃ gR : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) (T : ℝ)) gR ∧
        (∀ s ∈ Icc (0 : ℝ) (T : ℝ), fR s ≤ gR s) ∧
        (∀ v : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) (T : ℝ)) v →
          (∀ s ∈ Icc (0 : ℝ) (T : ℝ), fR s ≤ v s) →
          ∀ s ∈ Icc (0 : ℝ) (T : ℝ), gR s ≤ v s) ∧
        LipschitzWith K (fun s : Icc (0 : ℝ) T => gR s) := by
      exact ⟨fun s => g ((T : ℝ) - s),
        ch_strip_leastConcaveMajorant_reverse T K f g hg hfg hleast hK⟩
    have hT2 : (2 : ℝ) < T := by linarith
    have hTpos : (0 : ℝ) < T := by linarith
    obtain ⟨hg0, hgT⟩ := ch_leastConcaveMajorant_endpoints hTpos f g hg hfg hleast
    let G : C(Interval T, ℝ) := ⟨fun s => g s, hK.continuous⟩
    have hfg' : ∀ s : Interval T, f s ≤ G s := fun s => hfg s s.property
    have hxg : G ⟨0, le_rfl, T.coe_nonneg⟩ < x 0 := by simpa [G, hg0] using hfx
    have hyg : G ⟨T, T.coe_nonneg, le_rfl⟩ < y 0 := by simpa [G, hgT] using hfy
    let R := fun p : Fin (n+1) → C(Interval T, ℝ) =>
      fun i => reverseIntervalPath 0 (T : ℝ) (p i)
    have hR : Measurable R := Measurable.of_eval fun i => by
      have hm : Measurable (reverseIntervalPath 0 (T : ℝ)) := by
        apply ContinuousMap.measurable_iff_eval.mpr
        intro u
        exact ContinuousMap.measurable_eval _
      exact hm.comp (measurable_pi_apply i)
    let s : Interval T := ⟨1, by linarith, by linarith⟩
    let E : Set (Fin (n+1) → C(Interval T, ℝ)) := {p | ∀ j : Fin n,
      δ < p j.castSucc.rev s - p j.succ.rev s}
    have hE : MeasurableSet E := by
      have heq : E = ⋂ j : Fin n, {p : Fin (n+1) → C(Interval T, ℝ) |
        δ < p j.castSucc.rev s - p j.succ.rev s} := by
        ext p; simp [E]
      rw [heq]
      exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const
        (((ContinuousMap.measurable_eval s).comp (measurable_pi_apply j.castSucc.rev)).sub
          ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply j.succ.rev)))
    -- Evaluation preserves every row and hence every adjacent gap.
    have ht' : t = ⟨(T : ℝ) - 1, by linarith, by linarith⟩ := Subtype.ext ht
    have hpre : R ⁻¹' E = {p | ∀ j : Fin n,
        δ < p j.castSucc.rev t - p j.succ.rev t} := by
      ext p
      simp only [mem_preimage, E, mem_ofPred_eq, R]
      have heval := (ch_strip_reversal_inner_cuts T hT2 n p).1
      simp only [s, heval, ← ht']
    -- The accepted reversal transports the literal wall event, with no rank reversal.
    have hrev := ch_measurable_strip_reversal T hT2 n x y hx hy (fun s => f s) G
      hfg' hxg hyg
    have hb := hleft T hT hTU fR hCMR y x hy hx hym hxm
      (by simpa [fR] using hfy) (by simpa [fR] using hfx) s rfl
    change (cond μ A).map R = _ at hrev
    rw [← hpre, ← Measure.map_apply hR hE, hrev]
    simpa [E, s, stripTimes, fR] using hb

end PathLaws.DL
