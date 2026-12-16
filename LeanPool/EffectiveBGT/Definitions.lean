/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card

/-! BGT, The structure of approximate groups (2012).
The topology is discrete. Every subset is open. Products are graphs of
partial functions. No associativity or cancellation outside their domains. -/

@[expose] public section
namespace BGT

/-- A carrier with an identity, inversion, and a partial multiplication specified by its graph. -/
structure Local (G : Type) where
  /-- The identity of the local group operations. -/
  e : G
  /-- The inversion operation on the carrier. -/
  inv : G → G
  /-- The graph of the partially defined multiplication. -/
  mul : G → G → G → Prop
  unique : ∀ {a b x y}, mul a b x → mul a b y → x = y
  assoc : ∀ {a b c ab bc x y}, mul a b ab → mul b c bc →
    mul ab c x → mul a bc y → x = y
  left : ∀ a, mul e a a
  right : ∀ a, mul a e a
  leftInv : ∀ a, mul (inv a) a e
  rightInv : ∀ a, mul a (inv a) e

namespace Local
variable {G : Type} (L : Local G)

/-- B.4. Assign a value to every contiguous subword. Repeated identical
subwords have the same value by uniqueness of binary products. -/
def Product (w : List G) (z : G) : Prop :=
  ∃ v : List G → G, v [] = L.e ∧ (∀ x, v [x] = x) ∧ v w = z ∧
    ∀ a b c d : List G, a ++ b ++ c ++ d = w → L.mul (v b) (v c) (v (b ++ c))

/-- The condition that a list has length `n` and all its letters lie in `A`. -/
def Words (A : Set G) (n : ℕ) (w : List G) : Prop :=
  w.length = n ∧ ∀ x ∈ w, x ∈ A

/-- The condition that every word of length `n` over `A` has a locally defined product. -/
def Domain (A : Set G) (n : ℕ) : Prop :=
  ∀ w, Words A n w → ∃ z, L.Product w z

/-- The set of defined products of words of length `n` over `A`. -/
def power (A : Set G) (n : ℕ) : Set G :=
  {z | ∃ w, Words A n w ∧ L.Product w z}

/-- The set of defined products with left factor in `A` and right factor in `B`. -/
def pair (A B : Set G) : Set G :=
  {z | ∃ a ∈ A, ∃ b ∈ B, L.mul a b z}

/-- A set containing the identity and closed under inversion. -/
def Symmetric (A : Set G) : Prop := L.e ∈ A ∧ ∀ a ∈ A, L.inv a ∈ A

/-- Gupta's local covering convention in §1.1 of
[arXiv:2612.19666v1](https://arxiv.org/html/2612.19666v1). Both `A` and the
covering set `X` contain the identity and are closed under inversion. Every
word of length 200 over `A` has a product, and at most `K` translates with
centers in the cube cover the square. -/
def Approximate (K : ℝ) (A : Finset G) : Prop :=
  L.Symmetric A ∧ L.Domain A 200 ∧
  ∃ X : Finset G, L.Symmetric X ∧ (X : Set G) ⊆ L.power A 3 ∧
    (X.card : ℝ) ≤ K ∧ L.pair A A ⊆ L.pair X A

/-- B.7 in the restriction to V. -/
def Cancellative (V : Set G) : Prop :=
  (∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ z ∈ V, L.mul a b z → L.mul a c z → b = c) ∧
  (∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ z ∈ V, L.mul b a z → L.mul c a z → b = c) ∧
  (∀ a ∈ V, ∀ b ∈ V, ∀ x ∈ V, ∀ y ∈ V, L.mul a b x →
    L.mul (L.inv b) (L.inv a) y → L.inv x = y)

/-- A symmetric set closed under multiplication, with multiplication defined on every pair in it.
-/
def Subgroup (H : Set G) : Prop :=
  L.Symmetric H ∧ ∀ a ∈ H, ∀ b ∈ H, ∃ z ∈ H, L.mul a b z

/-- 2.9, B.11–12. W is saturated on both sides. The product graph
below specifies exactly when representatives can multiply inside W. -/
structure QuotientData (Q : Type) where
  /-- The finite subgroup used as the kernel of the local quotient. -/
  H : Finset G
  /-- The inner domain where the local quotient is specified. -/
  V : Set G
  /-- The larger domain on which the quotient data control local products. -/
  W : Set G
  groupH : L.Subgroup H
  inW : (H : Set G) ⊆ W
  inV : W ⊆ V
  symV : L.Symmetric V
  symW : L.Symmetric W
  cancel : L.Cancellative V
  normal : ∀ a ∈ V, ∀ h ∈ H, ∀ z ∈ V,
    L.Product [a, h, L.inv a] z → z ∈ H
  six : L.Domain W 6 ∧ L.power W 6 ⊆ V
  saturated : L.pair W H = W ∧ L.pair H W = W
  /-- The local operations on the quotient carrier. -/
  quotient : Local Q
  qcancel : quotient.Cancellative Set.univ
  /-- The projection from the original carrier to the local quotient. -/
  π : G → Q
  onto : ∀ q, ∃ x ∈ W, π x = q
  identity : π L.e = quotient.e
  inverse : ∀ x ∈ W, π (L.inv x) = quotient.inv (π x)
  fibers : ∀ x ∈ W, ∀ y ∈ W, π x = π y ↔ ∃ z ∈ H, L.mul x (L.inv y) z
  graph : ∀ a b c, quotient.mul a b c ↔
    ∃ x ∈ W, ∃ y ∈ W, ∃ z ∈ W, π x = a ∧ π y = b ∧ π z = c ∧ L.mul x y z

/-- The index and sign of a generator in a word. -/
abbrev Letter (r : ℕ) := Fin r × Bool
/-- A finite list of signed generator indices. -/
abbrev Word (r : ℕ) := List (Letter r)
variable {r : ℕ}

/-- The local element corresponding to a generator index with its indicated sign. -/
def readLetter (u : Fin r → G) (a : Letter r) : G :=
  if a.2 then u a.1 else L.inv (u a.1)

/-- 2.3 counts occurrences of both signs together, by formal index. -/
def Fits (N : Fin r → ℝ) (w : Word r) : Prop :=
  ∀ i, ((w.filter (fun a => a.1 == i)).length : ℝ) ≤ N i

/-- A word box with prescribed generator bounds, whose allowed words all have defined products. -/
def Box (u : Fin r → G) (N : Fin r → ℝ) (P : Set G) : Prop :=
  (∀ w, Fits N w → ∃ z, L.Product (w.map (L.readLetter u)) z) ∧
  ∀ z, z ∈ P ↔ ∃ w, Fits N w ∧ L.Product (w.map (L.readLetter u)) z

/-- Reverse the word and invert the sign of each letter. -/
def reverseSigns (w : Word r) : Word r := w.reverse.map fun a => (a.1,!a.2)
/-- The word for the commutator of the two input words. -/
def bracket (v w : Word r) : Word r := reverseSigns v ++ reverseSigns w ++ v ++ w

/-- A commutator tree indexed by its leaf count and the word it represents. -/
inductive Tree : ℕ → Word r → Prop
  | leaf (a : Letter r) : Tree 1 [a]
  | node {i j v w} : Tree i v → Tree j w → Tree (i + j) (bracket v w)

/-- The word realizing the exponent vector by visiting generators in index order. -/
def ordered (n : Fin r → ℤ) : Word r :=
  (List.finRange r).flatMap fun i => List.replicate (n i).natAbs (i, decide (0 ≤ n i))

/-- The product of the coordinate box lengths used to estimate cardinality. -/
noncomputable def volume (N : Fin r → ℝ) : ℕ :=
  ((List.finRange r).map fun i => 2 * ⌊N i⌋₊ + 1).prod

/-- Outside the tail the admissible count is zero. Inside it the
auxiliary box uses precisely C Nₖ / (Nᵢ Nⱼ), including fractions. -/
def Triangular (u : Fin r → G) (N : Fin r → ℝ) (C : ℝ) : Prop :=
  ∀ i j : Fin r, i < j → ∀ a b : Bool,
    ∃ T : Set G, L.Box u (fun k => if j < k then C * N k / (N i * N j) else 0) T ∧
      ∃ z ∈ T, L.Product ((bracket [(i, a)] [(j, b)]).map (L.readLetter u)) z

/-- Distinct exponent vectors in the normalized box give distinct ordered products. -/
def Proper (u : Fin r → G) (N : Fin r → ℝ) (C : ℝ) : Prop :=
  ∀ n : Fin r → ℤ, (∀ i, |(n i : ℝ)| ≤ N i / C) →
    ∃ z, L.Product ((ordered n).map (L.readLetter u)) z ∧
      ∀ m : Fin r → ℤ, (∀ i, |(m i : ℝ)| ≤ N i / C) →
        L.Product ((ordered m).map (L.readLetter u)) z → m = n

/-- Definitions 2.5 and 2.6 in the quotient, including volume there. -/
def Normal (P : Finset G) (r s : ℕ) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∃ (u : Fin r → G) (N : Fin r → ℝ), (∀ i, 0 < N i) ∧
    L.Box u N P ∧
    (∀ w, Tree (s + 1) w → L.Product (w.map (L.readLetter u)) L.e) ∧
    L.Triangular u N C ∧ L.Proper u N C ∧
    (volume N : ℝ) ≤ C * P.card ∧ (P.card : ℝ) ≤ C * volume N
end Local
end BGT
