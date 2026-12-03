/-
Copyright (c) 2026 Yi Taifeng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Taifeng
-/

-- Modified for Lean Pool.

module

public import Mathlib.InformationTheory.Hamming

/-!
# Moufang loops and distances between translations
-/

@[expose] public section

namespace MoufangDistance

/-- A loop has an identity and bijective left and right translations.
The last field is the middle Moufang identity (xy)(zx) = (x(yz))x. -/
structure IsMoufang {A : Type} (f : A → A → A) : Prop where
  identity : ∃ e, ∀ a, f e a = a ∧ f a e = a
  left_bij : ∀ a, Function.Bijective (f a)
  right_bij : ∀ a, Function.Bijective (fun x => f x a)
  moufang : ∀ x y z, f (f x y) (f z x) = f (f x (f y z)) x

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The Hamming distance between the left translations at the two given labels. -/
def errL (f g : A → A → A) (a b : A) : ℕ := hammingDist (f a) (g b)
/-- The Hamming distance between the right translations at the two given labels. -/
def errR (f g : A → A → A) (a b : A) : ℕ := hammingDist (fun x => f x a) (fun x => g x b)
/-- The total translation error for matching a source label with a target label. -/
def cost (f g : A → A → A) (a b : A) : ℕ := errL f g a b + errR f g a b

/-- The number of ordered pairs on the shared labeled carrier on which the products disagree. -/
def tableDistance (f g : A → A → A) : ℕ :=
  ∑ x, (Finset.univ.filter (fun y => f x y ≠ g x y)).card

end MoufangDistance
