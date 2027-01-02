/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.Still
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.SplitFacet

/-! # Double charts and lit band pairs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

open OAI.NumberTheory.RankCircuits.Square
open Obj Cable

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)

/-- The band over `a.b` obtained by baking the high band at `x` with label `p`. -/
abbrev double (x : ℝˢ) (p : HPrime) := a.b.bake p (a.high x)

/-- The low band at `x` and `p` with numerator the second reduced sheet zone and denominator `⊥`. -/
abbrev doubleLow (x : ℝˢ) (p : HPrime) : Band a.b.H a.tinwire :=
  ⟨a.sheets.red₂ p (a.sheets.v x), ⊥, bot_le⟩

theorem ruby (x p) : (a.b.ruby p).Lit (a.double x p) (a.doubleLow x p) :=
  ⟨a.b.hit_red p (a.hit_v x), by
    have e := a.b.hit_red p a.hit_den
    have k : a.b.red p (⊥ : a.b.C.Zone a.tinwire) = ⊥ := a.sheets.Q.red_bot p
    rw [k] at e
    exact e⟩

/-- The type of facets of the object `X` at label `p` over the thin wire. -/
abbrev Chart (p) (X : z.H.Obj) := a.b.Facet p a.tinwire X

/-- The chart over `z.V₂ x p` given by the identity facet of the lit pair at `x`, `p`. -/
abbrev glaze (x : ℝˢ) (p : HPrime) : a.Chart p (z.V₂ x p) :=
  Booth.Facet.blank (a.ruby x p)

/-- The portal from `z.V₂ x p` to the corresponding sheet object, extracted from the glaze chart. -/
abbrev gateD (x p) : Portal a.b.tune (z.V₂ x p) (a.sheets.V₂ x p) :=
  (a.glaze x p).gate

theorem film_lit (x p) :
    (a.ruby x p).gate.Matches (z.film x p) (a.sheets.film x p) :=
  a.b.gate_roll _ (Portal.top _) a.fix_B.half

theorem gateD_eq (x p) : a.gateD x p = (a.ruby x p).gate :=
  Booth.Facet.gate_blank _

theorem film (x p) :
    (a.gateD x p).Matches (z.film x p) (a.sheets.film x p) := by
  rw [gateD_eq]; exact a.film_lit x p

/-- The chart over `z.Vy x p` given by a quotient of the sub-object of the lit pair at `x`, `p`. -/
abbrev middle (x p) : a.Chart p (z.Vy x p) :=
  let i := (a.ruby x p).sub (a.film_lit x p)
  Booth.Facet.blank (i.quo (a.b.gate_roll i (Portal.top _) a.fix_B))

theorem slice (x p) :
    (a.film x p).obj.Maps (a.middle x p).gate (z.slice x p) (a.sheets.slice x p) := by
  have eq : (a.film x p).obj = (a.film_lit x p).obj := by
    congr 2
    exact Booth.Facet.gate_blank _
  let i := (a.ruby x p).sub (a.film_lit x p)
  rw [eq,← (a.ruby x p).gate_sub]
  have e := a.b.gate_roll i (Portal.top _) a.fix_B
  change i.gate.Maps (Booth.Facet.blank (i.quo e)).gate _ _
  rw [Booth.Facet.gate_blank,i.gate_quo]
  exact e.proj

@[legal] theorem legal_glaze : Legal a.glaze := by
  unfold glaze double high Booth.bake doubleLow; legal

@[legal] theorem legal_middle : Legal a.middle := by
  legal_intro P x hx p hp
  have h : Plot (fun i => z.Vy (x i) (p i)) := by legal
  have k : Plot (fun i => a.sheets.Vy (x i) (p i)) := by legal
  exact ⟨⟨h.2,k.2⟩, (show Plot (fun i => Iso.refl (z.Vy (x i) (p i))) from by legal)⟩

end Ask

end OAI.NumberTheory.EllipticRank.Low
