/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Swap.Permutation
public import Mathlib.Data.EReal.Basic

/-! Matching arrays and the joint success test (pl:4646, pl:4976–4997). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance

/-- Two arrays agree up to an additive real constant on a set of heights (pl:4646; "for both
lexicographic coordinates separately": applied to the primary and to the secondary arrays). -/
def ArraysMatchOn (Wh : Set ℤ) (a b : ℤ → EReal) : Prop :=
  ∃ c : ℝ, ∀ y ∈ Wh, b y = a y + (c : EReal)

/-- The success test `J_r` (pl:4979–4983), generic in the views of the two problems (`e = false`:
the problem's, `e = true`: the reference problem's; class index type `ι`): `conf e ω` (all walks of
i:short of problem `e` in the sample `ω` are confined), `arr e J ω`, `sarr e J ω` (primary and
secondary arrivals on the left window, heights in the coordinates of sample `false`), `cont e ω`,
`scont e ω` (continuations on the right window), `gap e ω` (`Δ`). (1) all four assignments
confined; (2) for each `f` the arrays of the assignments `(false, f)`, `(true, f)` match,
  primary and
secondary separately; (3) for each `e` the two `Δ` differ by at most `4 Q_r`. -/
def matchJoint {ι : Type*} (Cr : Set RCoord) (a : Vertex 1) (conf : Bool → RSample → Prop)
    (arr sarr : Bool → ι → RSample → ℤ → EReal) (cont scont : Bool → RSample → ℤ → EReal)
    (gap : Bool → RSample → ℝ) (Wmh Wph : Set ℤ) (Qr : ℝ) : Set PairSample :=
  {z | (∀ e f : Bool, conf e (assignment Cr a e f z)) ∧
    (∀ (f : Bool) (J : ι), ArraysMatchOn Wmh (arr false J (assignment Cr a false f z))
        (arr true J (assignment Cr a true f z)) ∧
      ArraysMatchOn Wmh (sarr false J (assignment Cr a false f z))
        (sarr true J (assignment Cr a true f z))) ∧
    (∀ f : Bool, ArraysMatchOn Wph (cont false (assignment Cr a false f z))
        (cont true (assignment Cr a true f z)) ∧
      ArraysMatchOn Wph (scont false (assignment Cr a false f z))
        (scont true (assignment Cr a true f z))) ∧
    (∀ e : Bool, |gap e (assignment Cr a e false z) - gap e (assignment Cr a e true z)| ≤ 4 * Qr)}

/-- `σ_r` permutes the second indices, so it preserves `J_r` (pl:4992). -/
theorem regionSwap_mem_matchJoint_iff {ι : Type*} (Cr : Set RCoord) (a : Vertex 1)
    (conf : Bool → RSample → Prop) (arr sarr : Bool → ι → RSample → ℤ → EReal)
    (cont scont : Bool → RSample → ℤ → EReal) (gap : Bool → RSample → ℝ) (Wmh Wph : Set ℤ)
    (Qr : ℝ) (z : PairSample) :
    regionSwap Cr a z ∈ matchJoint Cr a conf arr sarr cont scont gap Wmh Wph Qr ↔
      z ∈ matchJoint Cr a conf arr sarr cont scont gap Wmh Wph Qr := by
  have hPreserve (x : PairSample) (hx : x ∈ matchJoint Cr a conf arr sarr cont scont gap Wmh Wph Qr)
  :
      regionSwap Cr a x ∈ matchJoint Cr a conf arr sarr cont scont gap Wmh Wph Qr := by
    rcases hx with ⟨hConf, hArr, hCont, hGap⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e f
      simpa only [assignment_regionSwap] using hConf e (!f)
    · intro f J
      simpa only [assignment_regionSwap] using hArr (!f) J
    · intro f
      simpa only [assignment_regionSwap] using hCont (!f)
    · intro e
      simpa only [assignment_regionSwap, Bool.not_false, Bool.not_true, abs_sub_comm] using hGap e
  constructor
  · intro hz
    simpa only [regionSwap_regionSwap] using hPreserve _ hz
  · exact hPreserve z

end FPPCurvature
