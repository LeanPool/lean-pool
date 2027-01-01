/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Path
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Check

/-! Building stencil patterns publicly by circuits. -/

@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

open scoped Classical in
/-- Cable width totals, per base and signed direction. -/
@[oom_inline] abbrev Totals (f : Format c) := f.B → Report c (Port f.D)

open scoped Classical in
/-- Public level from reported totals (clipped). -/
def level (w : Totals f) : Fin (rad c + 1) :=
  let sums := fun b => ∑ d, (w b d).val
  let count := ∑ b, if 0 < sums b then 1 else 0
  let q := (∑ b, sums b) / (count * Fintype.card t.Z) + 1
  ⟨min q (rad c), Nat.lt_succ_of_le (min_le_right ..)⟩

open scoped Classical in
@[wire_rule] lemma level_gates : Gates t.level (toll c ⌜200000⌝) := by
  unfold level
  wire; oom

open scoped Classical in
/-- Stencil locations per base. -/
@[oom_inline] abbrev Loc := f.B → t.stencil.H → f.B × t.Y

open scoped Classical in
/-- Finite window data. -/
@[oom_inline] abbrev Data := Fin (rad c + 1) ×
  (t.stencil.H → Report c (Port f.D) × (Port f.D → Vec t.k))

open scoped Classical in
/-- Pattern data before plugging in addresses. -/
@[oom_inline] abbrev Local := f.B → Press.Local t.g t.k f.D t.D t.stencil.H

open scoped Classical in
/-- Short data per base determining stencil rule input: global level plus totals and pack
shifts from a neighborhood. No addresses. -/
def data (g : t.PackedGraph) (w : Totals f) (loc : t.Loc) : f.B → t.Data :=
  let sources := fun b => (w b, fun d => (g.dart b d).2.2)
  let found := batch sources (fun p : f.B × t.stencil.H => (loc p.1 p.2).1)
  let q := t.level w
  fun b => (q, fun h => found (b, h))

open scoped Classical in
/-- Window from finite data. -/
def window (x : t.Data) : Window t.k f.D t.stencil.H where
  μ h d := ((x.2 h).1 d).val / (Fintype.card t.Z : ℝ)
  shift h := (x.2 h).2
  level := x.1.val

open scoped Classical in
/-- Therefore arbitrary stencil rule by tabulation. -/
def rules (x : f.B → t.Data) : t.Local :=
  tabulate c (fun d => t.stencil.rule (t.window d)) x

open scoped Classical in
/-- Plug in locations. -/
def assemble (loc : t.Loc) (rules : t.Local) : t.Pat :=
  t.stencil.assemble loc rules

open scoped Classical in
/-- Public design: pattern from graph and totals. -/
def design (g : t.PackedGraph) (w : Totals f) : t.Pat :=
  let loc := t.locations g
  t.assemble loc (t.rules (t.data g w loc))

open scoped Classical in
@[wire_rule] lemma data_gates :
    Gates (fun p : t.PackedGraph × Totals f × t.Loc => t.data p.1 p.2.1 p.2.2)
      (toll c ⌜210000⌝) := by
  unfold data; wire; oom

open scoped Classical in
@[wire_rule] lemma rules_gates : Gates t.rules (toll c ⌜200000⌝) := by
  unfold rules; wire; oom

open scoped Classical in
@[wire_rule] lemma assemble_gates :
    Gates (fun p : t.Loc × t.Local => t.assemble p.1 p.2) (toll c ⌜200000⌝) := by
  unfold assemble Stencil.assemble; wire; oom

open scoped Classical in
@[wire_rule] lemma design_gates :
    Gates (fun p : t.PackedGraph × Totals f => t.design p.1 p.2)
      (toll c ⌜220000⌝) := by
  unfold design; wire; oom

variable (r : Fabric f.D f.B t.Z)

open scoped Classical in
/-- Correct if totals correct and load bound (level clipping inert). -/
lemma design_eq (w : Totals f) (hw : ∀ b d, (w b d).val = r.total b d)
    (cap : ∀ z, r.load z ≤ f.loadCap) :
    t.design r.graph w = t.stencil.pattern r := by
  have hl : (t.level w).val = r.level := by
    have eq : (∑ b, if 0 < ∑ d, r.total b d then 1 else 0) = #{b | r.live b} := by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun b _ => ite_congr rfl (fun _ => rfl) fun _ => rfl
    dsimp only [level]
    simp_rw [hw, eq]
    exact min_eq_left ((r.level_le _ cap).trans (by oom))
  unfold design Stencil.pattern
  refine congrArg (t.stencil.assemble _) (funext fun b => ?_)
  refine congrArg t.stencil.rule ?_
  simp [window, data, batch, Stencil.window, locations, hw, hl, funext_iff, Fabric.mean]

end OAI.NumberTheory.HeckeWeil.Flats.Press.Turn
