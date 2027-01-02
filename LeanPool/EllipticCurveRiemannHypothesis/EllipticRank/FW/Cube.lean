/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FW.Board
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Tuning
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Image

/-! # Scenes, colors and skeletons of cubes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FW
open OAI.NumberTheory.RankCircuits Growth NSA HX HX.Obj Geo Hue

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

/-- Scenes (boards) of the stage `p`, as a type. -/
abbrev Scene (p : ★(Stage)) : Type := ★(Board p)
/-- The hues as a type. -/
abbrev Color := ★(Hue)

variable {p : ★(Stage)}

/-- The internal form of the scene `s` with the color `i` increased by `k`. -/
@[internal] def Scene.push (s : Scene p) (i : Color) (k : ℕˢ) : Scene p := ★(s.push i k)

/-- The color `i` of the scene `s` is pending: its count is below the full count `p.full i`. -/
@[internal] def Scene.Pending (s : Scene p) (i : Color) : Prop := ★(s.n i < p.full i)

/-- The residue in the scale `G` of the stage's total count `p.N`. -/
def pop (p : ★(Stage)) (G : Scale) : G.R := G.res ★(p.N)

/-- A skeleton of the stage `p` in `V`: a subobject for each scene, a color-indexed endomorphism
edge for each scene, and two scale constants. -/
structure Skeleton (p : ★(Stage)) (V : C.Obj) where
  /-- The subobject of `V` attached to each scene. -/
  store : Scene p → V.Sub
  /-- The endomorphism of `V` attached to each scene and color. -/
  edge : Scene p → Color → V ⟶ₕ V
  /-- The first scale constant of the skeleton, in `G.R`. -/
  unit : G.R
  /-- The second scale constant of the skeleton, in `G.R`, bounding dimensions in leakage packs. -/
  signal : G.R

/-- red-blue leakage pack at s; toss i k is at scene s.push blue k. -/
structure Pack (a : Skeleton p V) (s : Scene p) where
  /-- The endomorphisms of `V` indexed by a copy `i` and a depth `k`. -/
  toss : HFin ★(p.n^130) → ℕˢ → (V ⟶ₕ V)
  /-- The endomorphism of `V` used to recover from the toss of each index. -/
  read : HFin ★(p.n^130) → (V ⟶ₕ V)
  /-- The common endomorphism `clip` equal to each read composed with its initial toss. -/
  clip : V ⟶ₕ V
  legal_toss : Legal toss
  keeps (i) : (toss i 0).image (a.store s) ≤ a.store s
  recover (i) : (read i).comp (toss i 0) = clip
  separates (i j) : i ≠ j → (read i).comp (toss j 0) = 0
  miss : (a.store s ⊓ (a.edge s ★(red)).ker ⊓ clip.ker).dim ≤ a.signal / pop p G ^ 200
  natural (i k) : k < ★(p.full blue) →
    let f := a.edge (s.push ★(blue) k) ★(blue)
    f.comp (toss i k) = (toss i (k+1)).comp f

/-- Obstruction contract. Hyperfinite compatible cube diagram at growing
moderate `N` in an HX with 2 injective here. State spaces `store s`
carried to each other by commuting edges with small cokernel.
Their dimensions are near a common `unit` when fog empty;
when fog full there is a deficiency proportional to `count` at scale
`signal`. Packing available on certain red steps; we don't require
global kernel bounds. -/
structure Cube (p : ★(Stage)) (V : C.Obj) extends Skeleton p V where
  mod_n : G.Mod ★(p.N)
  big : 1 ≺ ★(p.N)
  sep : (Hom.id V + Hom.id V).ker = ⊥
  signal_pos : 0 < signal
  legal_store : Legal store
  legal_edge : Legal edge
  fixed (s i) : ¬s.Pending i → edge s i = Hom.id V
  sends (s i) : s.Pending i → (edge s i).image (store s) ≤ store (s.push i 1)
  square (s i j) : i ≠ j → s.Pending i → s.Pending j →
    (edge (s.push i 1) j).comp (edge s i) = (edge (s.push j 1) i).comp (edge s j)
  short (s i) : s.Pending i →
    (store (s.push i 1)).dim - ((edge s i).image (store s)).dim ≤ signal / pop p G ^ 200
  rough (s) : |(store s).dim - unit| ≤ signal * pop p G ^ 2
  clear (s : Scene p) : ★(s.n fog = 0) →
    |(store s).dim - unit| ≤ signal / pop p G
  mist (s : Scene p) : ★(s.n fog = p.spec) →
    |(store s).dim - (unit - signal * G.res ★(s.count))| ≤ signal / pop p G
  pack (s : Scene p) : s.Pending ★(red) → ★(s.n blue = 0) → ★(s.n fog = p.spec) →
    Nonempty (Pack toSkeleton s)

end OAI.NumberTheory.EllipticRank.FW
