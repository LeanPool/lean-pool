/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Peer32All
public import LeanPool.ShortBinaryCodes.Peer32Reverse
public import LeanPool.ShortBinaryCodes.Peer32Profile
public import LeanPool.ShortBinaryCodes.Peer32Near
public import LeanPool.ShortBinaryCodes.Peer32SecondSplit

/-! Intrinsic geometry of optimal binary [32,11,12] codes.
All positions are labelled. Equivalence means coordinate permutation.
No graph, list of representatives, or external classification is supplied.
A graph action on one component is extended by identity outside it. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.Geometry
open Finset Relation
noncomputable section

/-- Binary words with 32 labelled positions. -/
abbrev W := Fin 32 → ZMod 2
/-- Binary linear subspaces of the word space. -/
abbrev Code := Submodule (ZMod 2) W
/-- Permutations of the coordinate positions. -/
abbrev Perm := Equiv.Perm (Fin 32)

open scoped Classical in
/-- Number of nonzero positions of a word. -/
def wt (w : W) := (univ.filter fun i => w i ≠ 0).card

open scoped Classical in
/-- Dimension eleven and minimum distance at least twelve. -/
def Optimal (D : Code) : Prop :=
  (∀ x : D, x ≠ 0 → 12 ≤ wt x.val) ∧ Module.finrank (ZMod 2) D = 11

open scoped Classical in
/-- The indicated coordinate permutation takes the first code onto the second. -/
def Carries (D E : Code) (p : Perm) : Prop :=
  ∀ w : W, w ∈ D ↔ (fun i => w (p i)) ∈ E

/-- Equivalence under permutation of coordinates. -/
def Equivalent (D E : Code) : Prop := ∃ p, Carries D E p

open scoped Classical in
/-- Distinct optimal codes meeting in dimension ten. -/
def Adj (D E : Code) : Prop :=
  Optimal D ∧ Optimal E ∧ E ≠ D ∧ Module.finrank (ZMod 2) (D ⊓ E : Code) = 10

/-- An edge joining two codes of the same permutation type. -/
def Within (D E : Code) : Prop := Adj D E ∧ Equivalent D E
/-- An edge joining codes of different permutation types. -/
def Across (D E : Code) : Prop := Adj D E ∧ ¬ Equivalent D E
/-- Reachability using only edges between different types, including the empty walk. -/
def Part (D E : Code) := ReflTransGen Across D E

/-- The word with every coordinate equal to one. -/
def ones : W := fun _ => 1
/-- All coordinate permutations preserving the given code. -/
def groupOf (D : Code) := {p : Perm | Carries D D p}

open scoped Classical in
/-- Codewords fixed up to complementation by every involutory coordinate symmetry. -/
def Core (D : Code) : Set W :=
  {w | w ∈ D ∧ ∀ p ∈ groupOf D, p*p = 1 →
    (fun i => w (p i)) = w ∨ (fun i => w (p i)) = w + ones}

/-- Affine functions in the chart identifying positions with five binary digits. -/
def flat : Set W := {w | ∀ x y : Fin 32, w (x ^^^ y) = w x + w y + w 0}

/-- A sequence of the prescribed number of steps between different types. -/
def Walk (n : ℕ) (D E : Code) : Prop :=
  ∃ f : ℕ → Code, f 0 = D ∧ f n = E ∧ ∀ i < n, Across (f i) (f (i+1))

/-- A shortest such walk has the given length. -/
def Shell (n : ℕ) (D E : Code) : Prop :=
  Walk n D E ∧ ∀ k, Walk k D E → n ≤ k

/-- Number of vertices at the specified distance in the graph of edges between types. -/
def level (n : ℕ) (D : Code) := Nat.card {E : Code // Shell n D E}

/-- Number of common neighbours in that graph. -/
def overlap (D E : Code) := Nat.card {K : Code // Across D K ∧ Across E K}

/-- A permutation preserving and reflecting adjacency between different types. -/
def Symmetry (f : Equiv.Perm Code) := ∀ D E, Across D E ↔ Across (f D) (f E)
/-- A symmetry fixing every code outside the component of the given vertex. -/
def Supported (D : Code) (f : Equiv.Perm Code) :=
  Symmetry f ∧ ∀ C, ¬ Part D C → f C = C

theorem inhabited_graph :
    ∃ D E : Code, Across D E :=
  ⟨_,_,LeanPool.ShortBinaryCodes.General.Peer32.across_start⟩

open scoped Classical in
theorem swap_criterion (D E : Code) (d : Optimal D) :
    Within D E ↔
      ∃ i j : Fin 32, i ≠ j ∧ Carries D E (Equiv.swap i j) :=
  @LeanPool.ShortBinaryCodes.General.Peer32.swap_criterion D E d

theorem within_components (D E : Code) (d : Optimal D) :
    ReflTransGen Within D E ↔ Equivalent D E :=
  @LeanPool.ShortBinaryCodes.General.Peer32.within_iff D E d

theorem connected (D E : Code) (d : Optimal D) (e : Optimal E) :
    ReflTransGen Adj D E :=
  @LeanPool.ShortBinaryCodes.General.Peer32.connected D E d e

open scoped Classical in
theorem bipartite :
    ∃ f : Code → Bool, ∀ D E, Adj D E → f D ≠ f E :=
  @LeanPool.ShortBinaryCodes.General.Peer32.bipartite

open scoped Classical in
theorem core_chart (D : Code) (d : Optimal D) :
    ∃ p : Perm, ∀ w : W, w ∈ Core D ↔ (fun i => w (p i)) ∈ flat :=
  @LeanPool.ShortBinaryCodes.General.Peer32.core_chart D d

theorem core_size (D : Code) (d : Optimal D) :
    Nat.card (Core D) = 64 :=
  @LeanPool.ShortBinaryCodes.General.Peer32.core_size D d

open scoped Classical in
theorem core_weight (D : Code) (d : Optimal D) (w : W) (h : w ∈ Core D)
    (z : w ≠ 0) (o : w ≠ ones) :
    wt w = 16 :=
  @LeanPool.ShortBinaryCodes.General.Peer32.core_weight D d w h z o

theorem component_core (D E : Code) (d : Optimal D) (e : Optimal E) :
    Part D E ↔ Core D = Core E :=
  @LeanPool.ShortBinaryCodes.General.Peer32.component_core D E d e

theorem core_within (D E : Code) (h : Within D E) :
    Nat.card (Core D ∩ Core E : Set W) = 32 :=
  @LeanPool.ShortBinaryCodes.General.Peer32.core_within D E h

theorem part_count (D : Code) (d : Optimal D) :
    Nat.card {E : Code // Part D E} = 129024 :=
  @LeanPool.ShortBinaryCodes.General.Peer32.part_count D d

theorem arcs (D E U V : Code) (a : Across D E) (b : Across U V) :
    ∃ f : Equiv.Perm Code, f D = U ∧ f E = V ∧ Symmetry f :=
  @LeanPool.ShortBinaryCodes.General.Peer32.arcs D E U V a b

theorem diameter_bound (D E : Code) (d : Optimal D) (g : Part D E) :
    ∃ n ≤ 7, Walk n D E :=
  @LeanPool.ShortBinaryCodes.General.Peer32.diameter_bound D E d g

theorem opposite_vertex (D : Code) (d : Optimal D) :
    ∃! E, Shell 7 D E :=
  @LeanPool.ShortBinaryCodes.General.Peer32.opposite_vertex D d

open scoped Classical in
theorem opposite_iff (D E : Code) (d : Optimal D) (e : Optimal E) :
    Shell 7 D E ↔ E ≠ D ∧ groupOf D = groupOf E :=
  by
    have m : groupOf D = groupOf E ↔ LeanPool.ShortBinaryCodes.General.Sep32.isometries D =
        LeanPool.ShortBinaryCodes.General.Sep32.isometries E := by
      refine ⟨fun g => SetLike.coe_injective g,fun g => ?_⟩
      exact congrArg (fun t : Subgroup Perm => (t : Set Perm)) g
    rw [m]
    exact LeanPool.ShortBinaryCodes.General.Peer32.opposite_iff D E d e

theorem opposite_across (D E : Code) (d : Optimal D) (h : Shell 7 D E) :
    Optimal E ∧ ¬ Equivalent D E :=
  @LeanPool.ShortBinaryCodes.General.Peer32.opposite_across D E d h

theorem meet_far (D E : Code) (d : Optimal D) (h : Shell 7 D E) :
    ((D ⊓ E : Code) : Set W) = Core D :=
  @LeanPool.ShortBinaryCodes.General.Peer32.meet_far D E d h

theorem reverse_edge (D E U V : Code) (a : Across D E)
    (u : Shell 7 D U) (v : Shell 7 E V) :
    Module.finrank (ZMod 2) (U ⊓ V : Code) = 7 ∧ Shell 5 U V :=
  @LeanPool.ShortBinaryCodes.General.Peer32.reverse_edge D E U V a u v

theorem symmetry_count (D : Code) (d : Optimal D) :
    Nat.card {f : Equiv.Perm Code // Supported D f} = 19998720 :=
  LeanPool.ShortBinaryCodes.General.Peer32.Squares.symmetry_count D d

theorem coordinate_iff (D : Code) (d : Optimal D) (f : Equiv.Perm Code) (s : Symmetry f) :
    Equivalent D (f D) ↔ ∃ p : Perm, ∀ C, Part D C → Carries C (f C) p :=
  by
    have a := LeanPool.ShortBinaryCodes.General.Peer32.Squares.coordinate_iff D d s
    constructor
    · intro h
      obtain ⟨p,e⟩ := a.mp h
      refine ⟨p,fun C c => ?_⟩
      rw [e C c]
      exact LeanPool.ShortBinaryCodes.General.Peer32.act C p
    · rintro ⟨p,e⟩
      exact ⟨p,e D .refl⟩

theorem distance_profile (D : Code) (d : Optimal D) :
    level 0 D = 1 ∧ level 1 D = 31 ∧ level 2 D = 620 ∧ level 3 D = 8215 ∧
      level 4 D = 46221 ∧ level 5 D = 56265 ∧ level 6 D = 17670 ∧ level 7 D = 1 :=
  by
    obtain ⟨a,b,c,e⟩ := LeanPool.ShortBinaryCodes.General.Peer32.walk_counts_D3
    exact LeanPool.ShortBinaryCodes.General.Peer32.profile_of_visits a b c e d

theorem second_split (D : Code) (d : Optimal D) :
    Nat.card {E : Code // Shell 2 D E ∧ overlap D E = 1} = 310 ∧
    Nat.card {E : Code // Shell 2 D E ∧ overlap D E = 2} = 310 ∧
    ∀ E, Shell 2 D E → overlap D E = 1 ∨ overlap D E = 2 :=
  @LeanPool.ShortBinaryCodes.General.Peer32.second_split D d

theorem unequal_intersections (D : Code) (d : Optimal D) :
    ¬ ∃ m : ℕ, ∀ E, Shell 2 D E → overlap D E = m :=
  @LeanPool.ShortBinaryCodes.General.Peer32.unequal_intersections D d

end
end LeanPool.ShortBinaryCodes.Geometry
