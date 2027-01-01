/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Speed.Common
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Goal

/-! # Specification of boxes: layout, inputs and views -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

variable {c : Scale}
variable (l : Layout c) (f : Focus c)

/-- The point `M • pole t` for tip `t`. -/
def Layout.contact (t : Tip c.k) : Point c.k := (l.M : ℝ) • pole t

lemma Layout.contact_norm (t : Tip c.k) : ‖l.contact t‖ = l.M := by
  cases t with | mk a i =>
  cases a <;> simp [contact, pole, norm_smul]

/-- The view placing the value at each tip at its contact point. -/
def Layout.portView (A : Type) : View (Point c.k) (Tip c.k → A) :=
  View.pi fun t => View.atom (l.contact t) A

/-- A bit string of length `capacity f` at every tip. -/
@[oom_inline] abbrev Catalyst := Tip c.k → Bits (l.capacity f)

/-- The input of a box: a call together with the catalyst bits. -/
@[oom_inline] abbrev BoxInput := Call f.b f.v × Catalyst l f

/-- The box view: the call at the origin and the catalysts at the contact points. -/
def boxView : View (Point c.k) (BoxInput l f) :=
  (View.atom 0 _).prod (l.portView _)

/-- A score coefficient in a dyadic decomposition of (Tag times catalysts)
has both a price bound at a particular placement and a gated representation.
The latter has quite constrained reliance on Tag calls; there's in particular
an upper bound of room on actually used calls, in a trade-off with price.
We can later truncate using the meters while controlling small and divisible errors. -/
structure Box where
  /-- The rational coefficient for each box score and box input. -/
  coeff : BoxScore f → BoxInput l f → ℚ
  total (x) : ∑ s, 2 ^ s.exp.val * coeff s x = x.1.eval * returnRail x.2
  balance (x) : Twin c (boxGuess f) Score.meter (fun s => 2 ^ s.exp.val * coeff s x)
  price (s) : Paid (boxView l f) (coeff s)
    (2 * (l.M : ℝ) * c.k * l.capacity f + 128 * f.hop + toll c * (ticks s.meter : ℝ) -
      s.room.val * (f.hop : ℝ))

  /-- The bank of guesses, of width at most `boxGuess f`. -/
  bank : Bank
  small : width bank.α ≤ boxGuess f
  /-- The program computing, for each score, input and guess, a finishing configuration. -/
  run : BoxScore f × BoxInput l f × bank.α → Finish f.b f.w (Fin (slots c))
  gates : Gates run (boxCost f)
  spec (s x) : coeff s x = ∑ u, weight (run (s, x, u))
  visited (s x u) : weight (run (s, x, u)) ≠ 0 → visits (run (s, x, u)) ≤ s.room.val

/-- Some layout admits a `Box` for every focus. -/
def Boxed (c : Scale) : Prop :=
  ∃ l : Layout c, ∀ f : Focus c, Nonempty (Box l f)

/-- The box statement: for `k ≥ 2`, if flats fail at `k + 1` then `Boxed` holds at all large scales.
-/
class BoxAPI : Prop where
  boxes (k : ℕ) : 2 ≤ k → ¬Euc.Flat (k + 1) → Scale.Large k Boxed

end OAI.NumberTheory.HeckeWeil.Flats.Speed
