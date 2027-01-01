/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Barrier
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Subterm
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Symmetry
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Igneous.Numbers

/-! # Templates, sites and gates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth ScaleSeq Igneous

/-- Microstep (duration per edge of ZOOM arc). -/
@[trop_unfold] def tick : ℝˢ := 1 / W ^ 20

/-- Initial ZOOM half-window. -/
abbrev spanN := powerN 0 21402

theorem span_tick : (spanN : ℝˢ) * tick = T := by
  have u : (spanN : ℝˢ) = U ^ 21402 := powerN_cast ..
  rw [u]
  unfold T tick W
  rw [show 21402 = 922 + 1024 * 20 from rfl, pow_add, pow_mul,
    ← mul_div_assoc, mul_one, mul_div_cancel_right₀ _ (by trop)]

/-- The constant `tick^2 / (2 * T)`. -/
@[trop_unfold] def spring : ℝˢ := tick ^ 2 / (2 * T)

/-- The maximal span `2 * spanN`. -/
def spanMax : ℕˢ := 2 * spanN
/-- The maximal depth `Qbits 1`. -/
abbrev depthMax := Qbits 1
/-- The maximal offset `W^2`. -/
@[trop_unfold] def offsetMax : ℝˢ := W^2
/-- The minimal wire weight `1/W`. -/
@[trop_unfold] def wireMin : ℝˢ := 1/W

@[trop_trigger hnatCast]
theorem spanMax_cast : (spanMax : ℝˢ) = 2 * (spanN : ℝˢ) := by
  unfold spanMax; standardize; norm_cast
theorem spanMax_lb : 2 ≤ spanMax := by
  exact_mod_cast (show (2 : ℝˢ) ≤ spanMax by trop)
theorem wireMin_pos : 0 < wireMin := by trop

/-- The type of sites in the ambient model. -/
abbrev Site := Hy Spec.Site
/-- The type of gate modes in the ambient model. -/
abbrev Mode := Hy Spec.Mode
/-- The type of gates in the ambient model. -/
abbrev Gate := Hy Spec.Gate
/-- The type of templates in the ambient model. -/
abbrev Template := Hy Spec.Term

namespace Mode
/-- The ignite mode, lifted to the ambient model. -/
@[internal] def ignite : Mode := ★(.ignite)
/-- The arc mode, lifted to the ambient model. -/
@[internal] def arc : Mode := ★(.arc)
/-- The mix mode, lifted to the ambient model. -/
@[internal] def mix : Mode := ★(.mix)
end Mode

/-- The inlet site, lifted to the ambient model. -/
@[internal] def inlet : Site := ★(Spec.Term.inlet)

namespace Gate

variable (g : Gate)
/-- The mode of the gate `g`. -/
@[internal] def mode : Mode := ★(g.mode)
/-- The parameter `k` of the gate `g`. -/
@[internal] def k : ℕˢ := ★(g.k)
/-- The parameter `mid` of the gate `g`. -/
@[internal] def mid : ℕˢ := ★(g.mid)
/-- The edge conductance of the gate `g` across `j` to `j+1`. -/
@[internal] def edge (j : ℕˢ) : ℝˢ := ★(g.edge j)
/-- The offset of the gate `g` at the index `j`. -/
@[internal] def offset (j : ℕˢ) : ℝˢ := ★(g.offset j)
/-- The condition that the gate satisfies `OK` with bounds `spanMax`, `wireMin` and `C`. -/
@[internal] def OK (C : ℝˢ) : Prop :=
  ★[B := spanMax, w := wireMin](g.OK B w C)

end Gate

/-- The site `v` pushed under the bit `b`. -/
@[internal] def pushIn (b : Hy Bool) (v : Site) : Site :=
  ★(Spec.Term.push b v)

namespace Template

/-- The leaf template. -/
@[internal] def leaf : Template := ★(Spec.Term.leaf)
/-- The template with root gate `g` and subtemplates `x` and `y`. -/
@[internal] def fork (g : Gate) (x y : Template) : Template := ★(Spec.Term.fork g x y)

variable (e : Template)
/-- The template `e` with its offsets shifted by `s`. -/
@[internal] def shift (s : ℝˢ) : Template := ★(e.shift s)
/-- The condition that the template satisfies `OK` with bounds `spanMax`, `wireMin`, depth `D` and
offset `C`. -/
@[internal] def OK (D : ℕˢ) (C : ℝˢ) : Prop :=
  ★[B := spanMax, w := wireMin](e.OK B w D C)
/-- The condition that a template is `OK` with depth `depthMax` and offset `offsetMax`. -/
abbrev Good := e.OK depthMax offsetMax

/-- The condition that the site `v` is on the template `e`. -/
@[internal] def On (v : Site) : Prop := ★(e.On v)
/-- The terminal site of the template `e`. -/
@[internal] def terminal : Site := ★(e.terminal)
/-- The root gate of the template `e`. -/
@[internal] def root : Gate := ★(e.gate [])
/-- The site of the template `e` along its root arc at index `j`. -/
@[internal] def along (j : ℕˢ) : Site := ★(e.along j)

/-- The mode of the template `e` at the site `v`. -/
@[internal] def mode (v : Site) : Mode := ★(e.mode v)
/-- The offset of the template `e` at the site `v`. -/
@[internal] def offset (v : Site) : ℝˢ := ★(e.offset v)
/-- The previous site of `v` in the template `e`. -/
@[internal] def prev (v : Site) : Site := ★(e.prev v)
/-- The next site of `v` in the template `e`. -/
@[internal] def next (v : Site) : Site := ★(e.next v)
/-- The back site of `v` in the template `e`. -/
@[internal] def back (v : Site) : Site := ★(e.back v)
/-- The distribution of weights of the template `e` at the site `v` for the parameter `r`. -/
@[internal] def dist (r : ℝˢ) (v : Site) : Weights := ★(e.dist r v)
/-- The weight of the template `e` at `v` for the parameter `r` and depth `depthMax`. -/
@[internal] def weight (r : ℝˢ) (v : Site) : ℝˢ := ★[D := depthMax](e.weight r D v)
/-- The barrier of the template `e` at `v` with bounds `spanMax` and `depthMax`. -/
@[internal] def barrier (v : Site) : ℝˢ :=
  ★[B := spanMax, D := depthMax](e.barrier B D v)

/-- The wiring of `v`: the triple of its previous, next and back sites. -/
def wire (v : Site) : Pin → Site :=
  triple (e.prev v) (e.next v) (e.back v)

@[legal] theorem legal_wire : Legal wire := by unfold wire; legal

theorem inlet_off : ¬ e.On inlet := by standardize; exact e.inlet_off

variable {e} {D D' : ℕˢ} {C C' : ℝˢ}

theorem OK.mono (h : e.OK D C) (d : D ≤ D') (c : C ≤ C') : e.OK D' C' := by
  standardize with h d c
  exact h.mono d c

theorem OK.shift (h : e.OK D C) {s} (c : |s| + C ≤ C') : (e.shift s).OK D C' := by
  standardize with h c
  exact h.shift c

theorem leaf_ok (hc : 0 ≤ C) : leaf.OK D C := by
  have b := spanMax_lb
  have w : wireMin ≤ 1 := by trop
  standardize with b w hc
  exact Spec.Term.leaf_ok b w hc

theorem fork_ok {g : Gate} {x y : Template} (hg : g.OK C) (ng : g.mode ≠ .ignite)
    (hx : x.OK D C) (hy : y.OK D C) :
    (fork g x y).OK (D+1) C := by
  standardize with hg ng hx hy
  exact Spec.Term.fork_ok hg ng hx hy

namespace Good
variable (h : e.Good) {v : Site}
include h

theorem terminal_on : e.On e.terminal := by standardize with h; exact h.terminal_on

theorem offset (t : e.On v) : |e.offset v| ≤ offsetMax := by
  standardize with h t
  exact (h.bounds t).2.2.2

theorem ignite (t : e.On v) (m : e.mode v = .ignite) :
    e.prev v = inlet ∧ e.next v = inlet := by
  standardize with h t m
  exact h.ignite t m

theorem arcs (t : e.On v) (m : e.mode v ≠ .ignite) :
    e.On (e.prev v) ∧ e.On (e.next v) := by
  standardize with h t m
  exact h.arcs t m

theorem back (t : e.On v) : e.On (e.back v) := by
  have w := wireMin_pos
  standardize with h t w
  exact (h.feedback t w).1

end Good
end Template
end OAI.NumberTheory.RankCircuits.Dynamo
