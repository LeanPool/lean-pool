/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.TwinGaussian

/-! # Flatness of anchored twins -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP

open Crystal.Deck

namespace Anchor

open Zoom

variable {D} {S : V.Pt} {P : Sync.Play V} {f : Ramp.Profile}
variable {a : Bay} (q : D.Anchor S a) (l : D.Listener S P f)
variable {h : Hist} {r : Row} (z : a.HasRow h r)
variable {d : Duet} (w : a.Has h d)

open HighSeas

variable {t : ℝˢ} (bt : |t| ≤ 10 * W ^ 3)
variable {c c' : Clocks} (bc : Temperate c) (bc' : Temperate c')

include bt bc

private theorem close_slide :
    Center (slide c t) ∧
    |ifst (slide c t)| ≤ 11*W^3 ∧ |isnd (slide c t)| ≤ 11*W^3 := by
  simp only [Center, slide, ifst_ipair, isnd_ipair]; unfold Temperate at bc; trop

include bc'
omit bt in
private theorem ranges :
    ifst (slide c' t) - ifst (slide c t) ≼ 1 ∧
    isnd (slide c' t) - isnd (slide c t) ≼ 1 := by
  simp only [slide, ifst_ipair, add_sub_add_left_eq_sub, isnd_ipair]; unfold Temperate at bc bc';
      trop

include q l w

private theorem slip :
    (D.twin S h d (slide c t)).UITail (D.twin S h d (slide c' t)) :=
  q.gaussian_ui l w (ranges (t:=t) bc bc').1 (ranges (t:=t) bc bc').2
    (close_slide bt bc).2.1 (close_slide bt bc).2.2

omit bc bc'

theorem flat : Flat (fun c => D.twin S h d (slide c t)) where
  ui bc bc' := ⟨q.slip l w bt bc bc',q.slip l w bt bc' bc⟩
  distance {c c'} bc bc' := by
    rw [show separation c c' = separation (slide c t) (slide c' t) from by
      simp [separation,slide]]
    exact q.twin_standard l w (ranges (t:=t) bc bc').1 (ranges (t:=t) bc bc').2
      (close_slide bt bc).1 (close_slide bt bc').1
  defect {c c'} bc bc' := by
    have m : Temperate (halfway c c') := by
      simp only [Temperate, halfway, ifst_ipair, isnd_ipair]
      unfold Temperate at bc bc'; trop
    have g := q.twin_defect l w (ranges (t:=t) bc bc').1 (ranges (t:=t) bc bc').2
      (close_slide bt bc).1 (close_slide bt bc').1 (close_slide bt m).1
      (by simp [slide,halfway]; ring)
      (by simp [slide,halfway]; ring)
    dsimp only
    unfold Polygon.defect uR at g
    xrtrop only [g]
  anti z := by
    have bc : Temperate (ipair 0 0) := by
        simp only [Temperate, ifst_ipair, isnd_ipair, and_self]
        trop
    have bc' : Temperate (ipair (-1) 1) := by
        simp only [Temperate, ifst_ipair, isnd_ipair]
        trop
    have g := q.gaussian l w (ranges (t:=t) bc bc').1 (ranges (t:=t) bc bc').2
      (close_slide bt bc).2.1 (close_slide bt bc).2.2 (z:=topS.ofReal z)
      (by unfold uR; rtrop)
    rw [show separation (slide (ipair 0 0) t) (slide (ipair (-1) 1) t) = 2 from by
      simp [separation,slide]; ring] at g
    convert g using 1
    rw [← Scale.res_std,← Scale.res_std, ← Normal.res_tail (by trop) (by trop)]
    congr 1
    standardize
    norm_num
end Anchor
end OAI.NumberTheory.RankCircuits.Harp.Instrument
