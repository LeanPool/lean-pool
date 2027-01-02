/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Paired.Play
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Lit.Focus
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Fan.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Cut.PlaceDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.ProdDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Extra
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-!
# The crossing contradiction

Abstract categorical core of the paired crossing estimate.

Two sides have:
* a vertical bundle pencil and a horizontal bundle;
* pairs of fans with selected rectangles (one per site) at final vertical width;
* a lexicographic cut (`LexCut`) in their reduced product,
  contained in each rectangle at final width.

We allow a crossing from the second to the first: epimorphic natural
transformation of reduced vertical pens respecting the selected
vertical rectangles up to relabeling, through a zone at the current
evaluation. Then it is impossible for the first cut to have very
low codimension *and* the second cut to have very low codimension
*growth*.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired
open Sheet

/-- Pair of fans, with chosen site matches. -/
structure Gaze (C : Sheet) (J : Type) where
  /-- The first family of cuts, indexed by site and a real parameter. -/
  x : J → ℝ → C.Cut
  /-- The second family of cuts, indexed by site and a real parameter. -/
  y : J → ℝ → C.Cut
  /-- The chosen match of each site. -/
  mate : J → J
  /-- The real scale of the pair of fans. -/
  scale : ℝ

namespace Gaze
variable {C : Sheet} {J : Type}

/-- The join of the `x` fan at `j` and the `y` fan at the mate of `j`, each at width `G.scale / 4`.
-/
def rect (G : Gaze C J) (j : J) : C.Cut :=
  G.x j (G.scale / 4) ⊔ G.y (G.mate j) (G.scale / 4)

/-- A gaze with positive scale whose two fans are compatible on `A` at width `G.scale * w`. -/
structure Valid (G : Gaze C J) (A : C.Ob) (w : ℝ) : Prop where
  pos : 0 < G.scale
  fans : CompatibleFans ⊥ A.full (G.scale * w) (G.scale * w) G.x G.y

end Gaze

/-- The numerical data of a crossing: a prime `p`, a duration `d`, an event `ω`, and middle and
final matrices. -/
structure Matchup (T : Tower) (W : Coh) [W.Zonal] (J : Type) where
  /-- The prime at which the crossing takes place. -/
  p : Nat.Primes
  /-- The duration parameter `d`. -/
  d : ℝ
  /-- The chosen event at the place of `p`. -/
  ω : (W.place p).Ev
  /-- The middle width matrix. -/
  mid : HMat ℕ
  /-- The final width matrix. -/
  finish : HMat ℕ

variable {T : Tower} {W : Coh} [W.Zonal] {J : Type}

/-- The data of one side of a crossing: a vertical pen, a horizontal bundle, two gazes and a family
of cuts. -/
structure Player (m : Matchup T W J) where
  /-- The vertical pen. -/
  vert : Pen T W.C
  /-- The horizontal bundle. -/
  horiz : W.C.Ob
  /-- The gaze on the vertical side. -/
  up : Gaze W.C J
  /-- The gaze on the horizontal side. -/
  across : Gaze W.C J
  /-- The family of cuts indexed by width matrices. -/
  cut : HMat ℕ → W.C.Cut

namespace Player
variable {m : Matchup T W J} (L H : Player m)

/-- The vertical pen reduced at the place of `m.p` with duration `m.d`. -/
def y : Pen T W.C := L.vert.red (W.place m.p) m.d

/-- The object of the reduced vertical pen at the final width. -/
def endY : W.C.Ob := L.y.obj m.finish

/-- The horizontal bundle reduced at the place of `m.p` with duration `m.d`. -/
def z : W.C.Ob := (W.place m.p).red m.d L.horiz

/-- The reduced vertical pen tensored on the right with the reduced horizontal bundle. -/
def arena : Pen T W.C := L.y.tensR L.z

/-- The length gap, for the length of `ω`, between the full object of the arena at `u` and the cut
at `u`. -/
def cost (u : HMat ℕ) : ℝ :=
  m.ω.len.gap (L.arena.obj u).full (L.cut u)

/-- The hypotheses making a player admissible: bundle conditions, valid gazes, a lexicographic cut
and the rectangle containments. -/
structure Plays : Prop where
  end_bundle : W.Bundle (L.vert.obj m.finish)
  horiz_bundle : W.Bundle L.horiz
  horiz_pos : 0 < W.r L.horiz
  up : L.up.Valid L.endY wide
  across : L.across.Valid L.z 100
  lex : L.arena.Lex
  mid : m.mid ∈ L.arena.dom
  finish : m.finish ∈ L.arena.dom
  cut : L.arena.LexCut L.cut
  seen (j) : L.cut m.finish ≤ L.endY.cross L.z (L.up.rect j) (L.across.rect j)

/-- A crossing from player `H` to player `L`: epimorphic maps `f` on the vertical pens matching each
rectangle of `H` into one of `L`. -/
structure Link (f : HMat ℕ → W.C.Arr) : Prop where
  sub : H.y.dom ⊆ L.y.dom
  hom : H.y.HomOn L.y f H.y.dom
  epi {u} : u ∈ H.y.dom → (f u).Epi
  matchRect (j) : ∃ (i : J) (S : Zone m.p), m.ω.focus ∈ S ∧
    (f m.finish ⊚ W.project S H.endY).map (H.up.rect i) ≤ L.up.rect j

/-- Two cheap plays linked. We show this is impossible. -/
structure Clash (f : HMat ℕ → W.C.Arr) (s : ℝ) : Prop where
  duration : 0 < m.d
  gain : m.mid ≤ m.finish
  lo : L.Plays
  hi : H.Plays
  link : L.Link H f
  pos : 0 < s
  final : W.r (L.vert.obj m.finish) = s * (wide : ℝ)^2
  middle : L.cost m.mid ≤ 100000 * m.d * s * W.r L.horiz
  growth : H.cost m.finish - H.cost m.mid ≤ 100000 * m.d * s * W.r H.horiz

end Player
end OAI.NumberTheory.BSD.RADCOM.Paired
