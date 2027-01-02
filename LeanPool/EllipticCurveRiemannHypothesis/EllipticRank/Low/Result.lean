/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.Render
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.Compiler
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Rebase.Result

/-! # Asks, outcomes and the resulting factory -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

open OAI.NumberTheory.RankCircuits.Square

/-- The input package for a descent step: grid action, pages, total bound, modulus, top zone,
pairing and scale side conditions. -/
structure Ask (z : Plates false) (r : Scope z.toParams) where
  /-- The grid action on the sheets of the plates `z`. -/
  grid : GridAction z.toSheets
  pages : Pages z
  total : Total z
  /-- The hypernatural modulus `W`, valid at the lower scale `r.L`. -/
  W : ℕˢ
  mod : r.L.Mod W
  /-- The top zone of `z.C` at wire `z.w`, which bounds all menu entries. -/
  top : z.C.Zone z.w
  bounded : Bounded z grid W top
  pos : 0 < z.unit
  discount : z.rate.val ≺ₐ[z.h.v] 1
  strict : r.L < z.G
  thin : Oracle.Thin z.G.v
  low : Oracle.Low r.L
  /-- The pairing compiler between `z.C` and `z.H` for the reduction `z.Q.red` and height `z.Q.ht`.
  -/
  compiler : Pairing z.C z.H z.Q.red z.Q.ht
  room : 1 ≺ₐ[r.L.v] compiler.cold.A

  /-- The index type of the menu. -/
  S : Obj.{0}
  /-- The legal family of zones indexed by `S`, each between `z.den` and `top`. -/
  menu : S → z.C.Zone z.w
  legal_menu : Legal menu
  range (i) : z.den ≤ menu i ∧ menu i ≤ top

variable {z : Plates false} {r : Scope z.toParams}

/-- The result of answering an ask: a kit at the lower scale with pages, render, grid action and a
matching menu. -/
structure Outcome (a : Ask z r) where
  /-- The resulting kit parts at the lower scale. -/
  b : KitParts r.drop
  pages : Pages b.out
  /-- The rendering relating the plates `z` to the plates built by `b`. -/
  render : Render z r b
  discount : b.out.rate.val ≺ₐ[b.out.h.v] 1

  /-- The grid action on the sheets of the output plates `b.out`. -/
  grid : GridAction b.out.toSheets
  /-- The output menu of zones in `b.out.C`, matching the menu of the ask. -/
  menu : a.S → b.out.C.Zone b.out.w
  legal_menu : Legal menu
  menu_matches (i x) : (render.V x).Matches
    (z.restrict (a.menu i) x) (b.out.restrict (menu i) x)
  good (i) : GoodCut z a.grid (a.menu i) → GoodCut b.out grid (menu i)

  /-- The top zone of `b.out.C`, which contains every zone at wire `b.out.w`. -/
  top : b.out.C.Zone b.out.w
  top_all (u) : u ≤ top
  bounded : Bounded b.out grid a.W top
  total : Total b.out

  strut (x y M) (h : Descends (z.V x) (z.V y) (a.grid.strut M)) :
    ∃ h' : Descends (b.out.V x) (b.out.V y) (grid.strut M),
      (render.V x).Maps (render.V y) h.hom h'.hom

  ht_MM (s x y A) :
    (b.out.height (b.out.MM s x y A)).val ≤ₐ[r.L.v] (z.height (z.MM s x y A) / z.unit).val

namespace Outcome

variable {a : Ask z r} (o : Outcome a)

/-- The trial formed by the output plates and pages of the outcome. -/
abbrev trial : Trial true := ⟨o.b.out,o.pages⟩

/-- The factory built from the outcome's trial, render, discount and a price page. -/
abbrev factory (p : PricePage o.b.out) : Factory :=
  ⟨o.trial,o.render.one,o.discount,p⟩

open ScaleSeq

theorem meshSale (q : QuoteSheet) (h : MeshSale z q) (e : r.L = SlackS 600000000) :
    MeshSale o.b.out q := by
  intro j c hx hy A hA
  rw [o.render.one,div_one]
  change _ ≤ₐ[Slack 600000000] z.limit c
  have H := h j hx hy A hA
  have K := o.ht_MM c.s c.x c.y A
  rw [e] at K
  subst c
  trop only [K,H,SlackS_cmp 600000000]

end Outcome

end OAI.NumberTheory.EllipticRank.Low
