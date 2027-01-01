/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.ZoomTerm
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Run

/-! # Histories, solos and duos -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

/-- Normal range for clocks including picker grids and moves. -/
@[trop_unfold] def horizon : ℝˢ := 20 * W^3

/-- The time `t` clipped to the interval `[-horizon, horizon]`. -/
@[internal] def clipTime (t : ℝˢ) := min horizon (max (-horizon) t)

theorem clipTime_eq {t} (h : |t| ≤ horizon) : clipTime t = t := by unfold clipTime; trop
theorem clipTime_le (t) : |clipTime t| ≤ horizon := by unfold clipTime; trop

/-- The condition type of being within `horizon`, `Band horizon`. -/
@[internal] def Centered := Band horizon

theorem Centered.warm {f} (c : Centered f) : Warm f := Band.mono c (by trop)

@[simp] theorem centered_one (r t) : Centered (.one r t) ↔ |t| ≤ horizon := band_one _ _ _ (by trop)
@[simp] theorem centered_pair (r t s u) :
    Centered (.pair r t s u) ↔ r ≠ s ∧ |t| ≤ horizon ∧ |u| ≤ horizon :=
  band_pair _ _ _ _ _ (by trop)

namespace Spec

/-- A solo: a real time and a site. -/
structure Solo where
  /-- The real time of the solo. -/
  t : ℝ
  /-- The site of the solo. -/
  v : Site

/-- A duo: two solos and a real fraction. -/
structure Duo where
  /-- The first solo of the duo. -/
  a : Solo
  /-- The second solo of the duo. -/
  b : Solo
  /-- The real fraction of the duo. -/
  frac : ℝ

/-- A command for a rack: a row, a duo and a boolean pulse flag. -/
structure Cmd (k : Rack) where
  /-- The row of the rack addressed by the command. -/
  row : k.Row
  /-- The duo of the command. -/
  duo : Duo
  /-- The boolean flag marking the command as a pulse. -/
  pulse : Bool

end Spec

/-- Primary label (clock, site). -/
abbrev Solo := Hy Spec.Solo

/-- Secondary label: chord between primaries. -/
abbrev Duo := Hy Spec.Duo

/-- The object of commands for the rack `rack`. -/
@[internal] def CmdObj : NSA.Obj := ★[k:=rack](Spec.Cmd k)

/-- Command: row plus secondary label. May also be a pulse command
(using first clock only). -/
abbrev Cmd := CmdObj.El

/-- The object of lists of commands, the histories. -/
@[internal] def HistObj : NSA.Obj := ★[c:=CmdObj](List c)

/-- History of activation moves. Empty and snoc extend chronologically. -/
abbrev Hist := HistObj.El

namespace Solo
/-- The solo with time `t` and site `v`. -/
@[internal] def mk (t : ℝˢ) (v : Site) : Solo := ★(⟨t,v⟩)
/-- The solo at time `t` and the terminal site of the final zoom. -/
@[internal] def last (t : ℝˢ) := mk t Zoom.final.terminal
/-- The time of a solo, clipped to the horizon. -/
@[internal] def time (x : Solo) := clipTime (★(x.t))
/-- The site of a solo. -/
@[internal] def site (x : Solo) : Site := ★(x.v)

@[simp] theorem time_mk (t v) : (mk t v).time = clipTime t := by standardize; rfl
@[simp] theorem site_mk (t v) : (mk t v).site = v := by standardize; rfl
@[simp] theorem time_last (t) : (last t).time = clipTime t := time_mk ..
@[simp] theorem site_last (t) : (last t).site = Zoom.final.terminal := site_mk ..
theorem time_le (x : Solo) : |x.time| ≤ horizon := clipTime_le _
end Solo

namespace Duo
/-- The duo of solos `a` and `b` with fraction `t`. -/
@[internal] def mk (a b : Solo) (t : ℝˢ) : Duo := ★(⟨a,b,t⟩)
/-- The first solo of a duo. -/
@[internal] def a (y : Duo) : Solo := ★(y.a)
/-- The second solo of a duo. -/
@[internal] def b (y : Duo) : Solo := ★(y.b)
/-- The fraction of a duo clamped to the interval `[0, 1]`. -/
@[internal] def ratio (y : Duo) : ℝˢ := min 1 (max 0 (★(y.frac)))

@[simp] theorem a_mk (x y t) : (mk x y t).a = x := by standardize; rfl
@[simp] theorem b_mk (x y t) : (mk x y t).b = y := by standardize; rfl

theorem ratio_mk (x y) {t} (h : 0 ≤ t) (g : t ≤ 1) : (mk x y t).ratio = t := by
  rw [show (mk x y t).ratio = min 1 (max 0 t) by standardize; rfl]
  trop

@[trop_trigger ratio] theorem ratio_bounds (y : Duo) : 0 ≤ y.ratio ∧ y.ratio ≤ 1 := by
  unfold ratio; trop
end Duo

/-- The duo with both solos equal to `x` and fraction `0`. -/
@[internal] def Solo.duo (x : Solo) : Duo := .mk x x 0

namespace Cmd
variable (r : Row) (y : Duo) (t : ℝˢ)
/-- The command at row `r` with duo `y` and pulse flag `false`. -/
@[internal] def chord : Cmd := ★(⟨r,y,false⟩)
/-- The command at row `r` given by the duo of the solo `x`. -/
@[internal] def single (x : Solo) : Cmd := chord r x.duo
/-- The command at row `r` given by the single solo `.last u`. -/
@[internal] def tap (u : ℝˢ) : Cmd := single r (.last u)
/-- The command at the ambient row with the duo of the last solo at `t` and pulse flag `true`. -/
@[internal] def pulse : Cmd := ★[x:=(Solo.last t).duo](⟨r,x,true⟩)

variable (c : Cmd)
/-- The row of the command `c`, as an internal term. -/
@[internal] def row : Row := ★(c.row)
/-- The duo of the command `c`, as an internal term. -/
@[internal] def duo : Duo := ★(c.duo)
/-- The proposition that the command `c` has its pulse flag set. -/
@[internal] def Pulse : Prop := ★(c.pulse = true)
/-- The time of the first solo of the command's duo. -/
@[internal] def time := c.duo.a.time

@[simp] theorem row_chord : (chord r y).row = r := by standardize; rfl
@[simp] theorem is_chord : ¬ (chord r y).Pulse := by standardize; simp
@[simp] theorem row_pulse : (pulse r t).row = r := by standardize; rfl
@[simp] theorem is_pulse : (pulse r t).Pulse := by standardize; simp

@[simp] theorem duo_chord : (chord r y).duo = y := by standardize; rfl
@[simp] theorem time_pulse : (pulse r t).time = clipTime t := by standardize; rfl

@[simp] theorem row_single (x) : (single r x).row = r := row_chord ..
@[simp] theorem is_single (x) : ¬ (single r x).Pulse := is_chord _ _
@[simp] theorem row_tap : (tap r t).row = r := row_single ..
@[simp] theorem is_tap : ¬ (tap r t).Pulse := is_single _ _
theorem time_le : |c.time| ≤ horizon := c.duo.a.time_le

end Cmd

/-- The capacity bound `400` on the length of a history. -/
abbrev histCap := QN 400

namespace Hist
/-- The history with no commands. -/
@[internal] def empty : Hist := ★([])

variable (h : Hist)
/-- The history `h` extended by the command `c` at the end. -/
@[internal] def snoc (c : Cmd) : Hist := ★(h ++ [c])
/-- The history consisting of the first `n` commands of `h`. -/
@[internal] def take (n : ℕˢ) : Hist := ★(h.take n)
/-- The proposition that the history `h` is a prefix of `g`. -/
@[internal] def Prefix (g : Hist) : Prop := ★(h <+: g)
/-- The number of commands in the history `h`. -/
@[internal] def len : ℕˢ := ★(h.length)
/-- The condition that the length of `h` is at most `histCap`. -/
@[internal] def OK := h.len ≤ histCap
/-- The proposition that some command of `h` uses the row `r`. -/
@[internal] def uses (r : Row) : Prop := ★(r ∈ h.map Spec.Cmd.row)
/-- The proposition that the history `h` does not use the row `r`. -/
@[internal] def Fresh (r : Row) := ¬ h.uses r
/-- The number of pulse commands in the history `h`. -/
@[internal] def retire : ℕˢ := ★(h.countP Spec.Cmd.pulse)
/-- The predicate on rows that holds for those used by commands of `h`. -/
@[internal] def rows : IPred Row := ★(fun r => r ∈ h.map Spec.Cmd.row)
/-- The permit built from the used rows and the pulse count of `h`. -/
@[internal] def permit : Permit := .mk h.rows h.retire

end Hist
end OAI.NumberTheory.RankCircuits.Dynamo
