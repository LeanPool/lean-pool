/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Reflection.Mirror.Pages
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Basic

/-!
# The twist price laws

Interface between the algebraic analysis of the twist (§ "The price of a
permutation") and the geometric unfolding argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

variable {K : Type} [Field K]

open scoped Classical in
/-- Twist price laws not involving the wire witness.

`p` is the starting price and `t` the twist price on the two pages. As for
`p`, prices are in bits and set to zero at zero. `t` is monotone and
subadditive; a nonzero one-page factor contributes exactly its `p` price
when the other factor is nonzero. -/
structure CoreLaws (p : Price K Plane) {S : Finset Plane} (t : Obj K (Pages S) → ℝ) : Prop where
  zero : t 0 = 0
  one : t 1 = 0
  res {x y} : Obj.Res x y → t y ≤ t x
  mul_le (x y) : t (x * y) ≤ t x + t y
  mul_page1 {x y} : x ≠ 0 → y ≠ 0 → t (x * Obj.map (page1 S) y) = t x + p y
  mul_page2 {x y} : x ≠ 0 → y ≠ 0 → t (x * Obj.map (page2 S) y) = t x + p y

open scoped Classical in
/-- Additionally, the wire between the two copies of (0,1) achieves the
price of the length-two path via the origin. -/
structure Laws (p : Price K Plane) {S : Finset Plane} (t : Obj K (Pages S) → ℝ)
    : Prop extends CoreLaws p t where
  wire (D : Type) [Finite D] [Nonempty D] :
    t (Raw.edge K (page1 S tip) (page2 S tip) D).obj = 2 * bits D

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate Filter Topology

variable {A : Type}

open scoped Classical in
/-- Diagonal sites: old label at `a` (on page 1), also at `b` (on page 2). -/
def double (a : A → Plane) (b : Plane) (S : Finset Plane) : Option A → Pages S :=
  (Option.elim · (page2 S b) (page1 S ∘ a))

open scoped Classical in
/-- Mirror tensor: copies of the original word at `a`, of its permutation at `b`,
and of the permutation itself at `S`. -/
abbrev mirrorRaw (K : Type) [Field K] [Finite A]
    (a : A → Plane) (b : Plane) (S : Finset Plane) (D : Type) [Finite D] (n : ℕ) :
    Raw K Plane :=
  stamp (Layout.shared (Option.elim · b a) (Fin n → D))
    (fun (π : Equiv.Perm (Fin n)) x =>
      if ∀ i, x none ∘ π = x (some i) then (1 : K) else 0)
    (Subtype.val : S → Plane)

open scoped Classical in
/-- Output of the twist construction needed for the mirror bound: existence of a
twist price satisfying the laws, and the diagonal special case of its limit formula. -/
def Statement : Prop :=
  ∀ {K : Type} [Field K] [Finite K] {S : Finset Plane}, Controls S →
    ∀ (p : Price K Plane), p.d = dist →
      ∃ t : Obj K (Pages S) → ℝ, Laws p t ∧
        ∀ {A : Type} [Finite A] [Nonempty A] (a : A → Plane) (b : Plane), b ∉ S →
          ∀ (D : Type) [Finite D] [Nonempty D],
            Tendsto (fun n => (p (mirrorRaw K a b S D n).obj -
              wid p S * bits (Equiv.Perm (Fin n))) / n) atTop
              (𝓝 (t (Raw.label K (double a b S) D).obj))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
