/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Transfer.State
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Transfer.Natural
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Transfer.Grading

/-!
# Movie propagation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

/-- Exact padding functors, indexed by widths. -/
structure Deck (C : Sheet) (W : Coh) [W.Coords] (P : GoodSet) [W.RRegular P] where
  /-- The exact padding functor at each width. -/
  pad : HMat ℕ → C.Map (W.R P)
  [total : ∀ A, (pad A).Total]
  [pp : ∀ A, (pad A).PP]

attribute [instance] Deck.total Deck.pp

variable {C : Sheet}

/-- The slot functor at box `B` and weight `w` composed with the padding of the deck at `A`. -/
abbrev Deck.slot (d : Deck C W P) (A : HMat ℕ) (B : Box) (w : ℝ) : C.Map W.G :=
  (W.gv P (.slot B w)).comp (d.pad A)

/-- Evaluating states at spectators (objects of the synthetic category). -/
structure Movie (d : Deck C W P) (E : Curve) where
  /-- The arrow of `W.R P` for an atom, width and spectator object. -/
  step : Atom → HMat ℕ → C.Ob → (W.R P).Arr
  /-- The arrow of `W.G` giving the view of a state at a spectator. -/
  view : HMat ℕ → Box → ℝ → QRow ℕ → E.dyadic → ℝ → C.Ob → W.G.Arr
  step_nat {u : Atom} : u.Valid → ∀ ⦃A⦄, Width A →
    Natural (d.pad A) (d.pad (u.go A)) (step u A)
  view_nat {A v} : Width A → Row v → ∀ B w g b,
    Natural (d.slot A B w) (d.slot A B w) (view A B w v g b)

namespace Movie
variable {d : Deck C W P} (x : Movie d E)

/-- The state obtained from a movie at the object `S`, with images of the movie views as cuts. -/
def frame (S : C.Ob) : State W P E where
  ob A := (d.pad A).ob S
  arrow u A := x.step u A S
  cut A B w v g b := (x.view A B w v g b S).im

/-- The projections of the movie at `S`, with widths offset by `-HMat.diagId s`. -/
def projections (S : C.Ob) (s : Finset ℕ) : Projections W E :=
  fun A B w v g b => x.view (-HMat.diagId s + A) B w v g b S

/-- The qualitative and price target. -/
structure Star [C.Length] (M : Meter W) (cash : Cash E M.Q) (S : C.Ob) : Prop where
  valid : (x.frame S).Valid S.rk
  correct (s) : (x.projections S s).Correct ((x.frame S).window s) s
  cost : (x.frame S).cash M = S.rk • cash
  equiv (σ : FPerm) {A v} : Width A → Row v → ∀ B w g b,
    let k := (W.gv P (.slot B w)).arr ((x.frame S).perm σ A)
    k ⊚ x.view A B w v g b S =
      x.view (A.ren σ) B w (v.renR σ) g b S ⊚ k

end Movie

/-- The rank of the padded object at width offset `s` is the rank of `S` times `(A.restr s).detP`.
-/
def Deck.Ranks [C.Length] (d : Deck C W P) : Prop :=
  ∀ S s, ∀ ⦃A⦄, (WallDom.rat s).Valid A →
    ((d.pad (-HMat.diagId s + A)).ob S).rk = S.rk * (A.restr s).detP

/-- The property that identities propagate along movies on decks under an extremal cash condition.
-/
class Propagation : Prop where
  all
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed]
    {P : GoodSet} [W.RRegular P] {E : Curve}
    {C : Sheet} [C.Ab] [C.Length] [C.Ranked]
    {d : Deck C W P} {x : Movie d E}
    {M : Meter W} {cash : Cash E M.Q} {base : C.Ob → Prop} :
    (∀ p : Nat.Primes, p ∈ P → E.Good p) →
    Optimization.Extreme (attainable W P E M) cash →
    d.Ranks → Generates base →
    (∀ S, base S → x.Star M cash S) → ∀ S, x.Star M cash S

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
