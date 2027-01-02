/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Lots, menus and sales for the market construction -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
open Filter

/-- Real vectors in the plane, used as probing axes. -/
abbrev Axis := Fin 2 → ℝ
/-- The index type of the three test directions. -/
abbrev Dir := Fin 3

/-- The three test vectors `(1,0)`, `(0,1)` and `(1,1)`. -/
def test : Dir → Axis :=
  Fin.cases (Pi.single 0 1) (Fin.cases (Pi.single 1 1) (fun _ => 1))

/-- Coordinate functions for a binary quadratic form,
in the basis x², y², (x+y)². -/
def coord (f : Axis → ℝ) : Dir → ℝ :=
  let u := f (test 0)
  let v := f (test 1)
  let z := (f (test 2) - u - v) / 2
  Fin.cases (u-z) (Fin.cases (v-z) (fun _ => z))

/-- A mode: either `none` or one of the three directions. -/
abbrev Mode := Option Dir
/-- A mode together with a boolean flag. -/
abbrev Spot := Mode × Bool
/-- A real time or amount assigned to each spot. -/
abbrev Time := Spot → ℝ

/-- A spot is live if its flag is true or its mode is `none`. -/
def Live (s : Spot) : Prop := s.2 = true ∨ s.1 = none

/-- Exposure aggregation. -/
def bill (t : Time) (f : Spot → ℝ) : ℝ := ∑ s, t s * f s

/-- A finite weighted sample space carrying two families, indexed by a boolean, of real variables
depending linearly on an axis. -/
structure Lot where
  /-- The finite sample space of the lot. -/
  ι : Type
  [finite : Fintype ι]
  /-- The weight of each sample. -/
  w : ι → ℝ
  /-- The variables of the two families, depending on an axis. -/
  g : Bool → Axis → ι → ℝ

attribute [instance] Lot.finite

/-- An assignment of a lot to every spot. -/
abbrev Menu := Spot → Lot

namespace Lot

variable (l : Lot)

/-- The weighted average of `f` over the outcomes of the lot. -/
def avg (f : l.ι → ℝ) : ℝ := ∑ a, l.w a * f a

/-- The second mixed moment of the variables `g i x` and `g j y`. -/
def gram (i j) (x y) := l.avg (fun a => l.g i x a * l.g j y a)

/-- The fourth moment of the variable `g false x`. -/
def fourth (x) := l.avg (fun a => l.g false x a ^ 4)

/-- The `r`-th coordinate of the variable `g true` at outcome `a`, viewed as a function of the axis.
-/
def c (r : Dir) (a : l.ι) : ℝ := coord (fun x => l.g true x a) r

/-- The lot has nonnegative weights summing to one and all its variables have mean zero. -/
structure Valid : Prop where
  nonneg (a) : 0 ≤ l.w a
  sum : ∑ a, l.w a = 1
  mean (i x) : l.avg (l.g i x) = 0

/-- Exposures after taking one step. -/
def pay (t : Time) (b : l.ι → Spot) (q : ℝ) : Time :=
  fun s => t s + q^4 * l.avg (fun a => if b a = s then 1 else 0)

/-- `l'` is obtained from `l` by independently adding, on outcome `a`, `q^2` times the variables of
the menu lot at `b a`. -/
def Adds (m : Menu) (b : l.ι → Spot) (q : ℝ) (l' : Lot) : Prop :=
  ∃ e : (Σ a, (m (b a)).ι) ≃ l'.ι,
    (∀ a h, l'.w (e ⟨a,h⟩) = l.w a * (m (b a)).w h) ∧
    (∀ i x a h, l'.g i x (e ⟨a,h⟩) = l.g i x a + q^2 * (m (b a)).g i x h)

end Lot

namespace Menu

variable (m : Menu)

/-- A menu is valid: every lot is valid and the prescribed variables vanish for each mode and flag.
-/
structure Valid : Prop where
  lot (s) : (m s).Valid
  safe (p x a) : (m (p,false)).g true x a = 0
  quiet (r b x a) : (m (some r,b)).g false x a = 0
  dir (r r' a) : r ≠ r' → (m (some r,true)).c r' a = 0

/-- Upper bound `C` on the variances of the `none` lots and lower bound `δ` on a variance of each
directional lot. -/
structure Bounds (C δ : ℝ) : Prop where
  upper (b i k) : (m (none,b)).gram i i (test k) (test k) ≤ C
  lower (r) : δ ≤ (m (some r,true)).gram true true (test 2) (test 2)

/-- The predicate `P` contains a zero lot at time zero and is closed under appending small rational
steps from the menu. -/
structure Open (P : Lot → Time → Prop) : Prop where
  start : ∃ l, P l 0 ∧ l.Valid ∧ ∀ i x a, l.g i x a = 0
  append {l t} : P l t →
    ∀ (p) (b : l.ι → Bool) (q : ℚ), 0 < q →
    ∃ l', P l' (l.pay t (fun a => (p,b a)) q) ∧ l.Adds m (fun a => (p,b a)) q l'

end Menu

namespace Market
open scoped Topology

/-- A sequence of menus that is valid and eventually satisfies uniform variance bounds along the
filter. -/
structure Input (f : Filter ℕ) (m : ℕ → Menu) : Prop where
  valid (n) : (m n).Valid
  bounds : ∃ C, ∃ δ > 0, ∀ᶠ n in f, (m n).Bounds C δ

/-- Lots and times realizing the menu Gram matrices additively, with target time `a` and uniform
moment and cube bounds. -/
structure Sale (f : Filter ℕ) (m : ℕ → Menu) (a : ℝ) (K : ℕ) (l : ℕ → Lot)
    (t : ℕ → Time) : Prop where
  valid (n) : (l n).Valid
  gram (n i j x y) : (l n).gram i j x y = bill (t n) (fun s => (m n s).gram i j x y)
  nonneg (n s) : 0 ≤ t n s
  time : Tendsto (fun n => t n (none,true)) f (𝓝 a)
  bounded (s) : Live s → ∃ C, ∀ᶠ n in f, t n s ≤ C
  fourth (r) : ∃ C, ∀ᶠ n in f, (l n).fourth (test r) ≤ C
  cube (n r i) : |(l n).c r i| ≤ K
  corners (r) : Tendsto (fun n => (l n).avg fun i => (K - |(l n).c r i|)^2) f (𝓝 0)

/-- Task class asserting that open lot predicates over an input sequence of menus admit a sale at
any positive level. -/
class Closing : Prop where
  sell {f : Filter ℕ} {m : ℕ → Menu} {P : ℕ → Lot → Time → Prop} {a : ℝ} :
    f ≤ atTop → Input f m → (∀ n, (m n).Open (P n)) → 0 < a →
    ∃ K l t, (∀ n, P n (l n) (t n)) ∧ Sale f m a K l t

end Market
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
