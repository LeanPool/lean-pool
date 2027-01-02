/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Grid
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Price

/-! # Single-pair frames and their cone, strip and discount operations -/

@[expose] public section
noncomputable section
open Set
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single

/-- A grid together with two packet families `y` and `z` indexed by label and depth. -/
@[ext] structure Frame (Λ L : Type*) extends Grid L where
  /-- The vertical packet family. -/
  y : Λ → ℝ → L
  /-- The horizontal packet family. -/
  z : Λ → ℝ → L

/-- Price paid for one rectangle (on an entire subbox). -/
structure Paid (P : Price) (y z : ℝ) (A : Box) : Prop where
  y_nonneg : 0 ≤ y
  z_nonneg : 0 ≤ z
  le : ∀ t ∈ A.cc, Real.exp t * y + z ≤ P.surplus (t,A.h)

/-- Small rectangles condition for directness. `d` is a shortening depth at another label. -/
structure Pack {Λ : Type*} (I : Band) (a c d : ℝ) (s : Finset Λ) (y z : Λ → ℝ) : Prop where
  d_nonneg : 0 ≤ d
  d_le : d ≤ a / 2
  y_nonneg : ∀ g ∈ s, 0 ≤ y g
  y_le : ∀ g ∈ s, y g ≤ a / 2
  z_nonneg : ∀ g ∈ s, 0 ≤ z g
  small : ∀ t ∈ I.cc, ∀ g ∈ s, Real.exp t * y g + z g ≤ cap (a-d) c t
  total : ∀ t ∈ I.cc, Real.exp t * (∑ g ∈ s, y g) ≤ Real.exp t * (a-d) + c

/-- The two sides of a single pair: vertical and horizontal. -/
inductive Side | vert | horiz

/-- The scale factor of a side: `exp t` vertically and `1` horizontally. -/
def Side.scale : Side → ℝ → ℝ
  | .vert => Real.exp
  | .horiz => fun _ => 1

/-- The coordinate of a pair of depths selected by the side. -/
def Side.coord : Side → ℝ → ℝ → ℝ
  | .vert => fun y _ => y
  | .horiz => fun _ z => z

/-- The price with its level raised by the side scale times `d`. -/
def bump (P : Price) (s : Side) (d : ℝ) : Price :=
  { P with level := fun t => P.level t + s.scale t * d }

/-- On the closed cell, the price plus the scaled depth stays at most half the cap. -/
def TangentSmall (P : Price) (s : Side) (d : ℝ) (D : Cell) (a c : ℝ) : Prop :=
  ∀ x ∈ D.closed, P.q x + s.scale x.1 * d ≤ cap a c x.1 / 2

/-- Weaker vertical range; enough if harmonic-half after enlarging c. -/
def VerticalSmall (P : Price) (d : ℝ) (D : Cell) (a : ℝ) : Prop :=
  ∀ x ∈ D.closed, P.q x + Real.exp x.1 * d < Real.exp x.1 * a / 2

namespace Frame

variable {Λ L : Type*} [Lattice L] [InfSet L] (F : Frame Λ L)

/-- The packet family of the frame on the given side. -/
def packet : Side → Λ → ℝ → L
  | .vert => F.y
  | .horiz => F.z

/-- The join of the box `A` with the packet on side `s` at label `g` and depth `d`. -/
def slab (s : Side) (g : Λ) (d : ℝ) (A : Box) :=
  F.box A ⊔ F.packet s g d

/-- The join of the box `A` with both packets at label `g`. -/
def rect (g : Λ) (y z : ℝ) (A : Box) :=
  F.box A ⊔ F.y g y ⊔ F.z g z

/-- Kernel for a finite set of rectangle tests through the box. -/
def pack (s : Finset Λ) (y z : Λ → ℝ) (B : Box) : L :=
  sInf (insert F.hi ((fun g => F.rect g (y g) (z g) B) '' (s : Set Λ)))

/-- Kernel span over passing rectangles. -/
def span (P : Price) (test : Λ → ℝ → ℝ → Prop) (B : Box) : L :=
  sInf (insert F.hi {x | ∃ g y z, test g y z ∧
    ∃ A ≤ B, Paid P y z A ∧ x = F.rect g y z A})

/-- The span of all rectangles allowed by the price `P`. -/
def cone (P : Price) : Box → L :=
  F.span P (fun _ _ _ => True)

/-- The span of the rectangles allowed by `P` using only the label `g`. -/
def triangle (P : Price) (g : Λ) : Box → L :=
  F.span P (fun h _ _ => h = g)

/-- The span of the rectangles allowed by `P` with label `g` and depth on side `s` at most `d`. -/
def strip (P : Price) (s : Side) (g : Λ) (d : ℝ) : Box → L :=
  F.span P (fun h y z => h = g ∧ s.coord y z ≤ d)

/-- The join of the cone and the packet slab, both restricted to the cell `D`. -/
def touch (P : Price) (s : Side) (g : Λ) (d : ℝ) (D : Cell) : L :=
  F.onCell (F.cone P) D ⊔ F.onCell (F.slab s g d) D

/-- The amount of every admissible vertical test equals `m * D.area * (d / a + ∑ (y i / a) * (z i /
c))`. -/
def Direct (B : Box) (r : L → ℝ) (m a c : ℝ) : Prop :=
  ∀ ⦃D : Cell⦄, D.box ≤ B →
    ∀ ⦃d : ℝ⦄ ⦃s : Finset Λ⦄ ⦃y z : Λ → ℝ⦄, Pack D.band a c d s y z →
    ∀ ⦃g : Λ⦄, g ∉ s →
      F.amount r (fun A => F.slab .vert g d A ⊓ F.pack s y z A) D =
        m * D.area * (d / a + ∑ i ∈ s, y i / a * (z i / c))

/-- The rank drop from the floor box to the touch cut equals `m` times the integral of the touch
density. -/
def TouchRank (r : L → ℝ) (m a c : ℝ) (D : Cell) (P : Price) (s : Side)
    (g : Λ) (d : ℝ) : Prop :=
  r (F.box D.floor) - r (F.touch P s g d D) =
    m * D.integral (fun x => P.q x * (s.scale x.1 * d) / (Real.exp x.1 * a * c))

/-- The meet of the cone and a packet slab lies in the triangle of the bumped price on the cell. -/
def Discount (D : Cell) (P : Price) (s : Side) (g : Λ) (d : ℝ) : Prop :=
  F.onCell (F.cone P) D ⊓ F.onCell (F.slab s g d) D ≤
    F.onCell (F.triangle (bump P s d) g) D

/-- Single-pair conclusions. Widths a,c; m is **total** density (grid mass
m times area). -/
structure Law (B : Box) (r : L → ℝ) (m a c : ℝ) : Prop where
  direct : F.Direct B r m a c
  rank ⦃D : Cell⦄ : D.box ≤ B → ∀ ⦃P : Price⦄, P.Valid D.band →
    F.amount r (F.cone P) D = m * D.integral (P.frac a c)
  generation ⦃A : Box⦄ : A ≤ B → ∀ ⦃P : Price⦄, P.Valid A.band →
    ∀ ⦃U : Set Λ⦄, U.Infinite →
      F.span P (fun g _ _ => g ∈ U) A = F.cone P A
  tangent ⦃D : Cell⦄ : D.box ≤ B → ∀ ⦃P : Price⦄, P.Valid D.band →
    ∀ ⦃s : Side⦄ (g : Λ) ⦃d : ℝ⦄, 0 ≤ d → TangentSmall P s d D a c →
      F.TouchRank r m a c D P s g d ∧
      F.onCell (F.strip (bump P s d) s g d) D ≤ F.touch P s g d D ∧
      F.Discount D P s g d
  vertical ⦃D : Cell⦄ : D.box ≤ B → ∀ ⦃P : Price⦄, P.Valid D.band →
    ∀ (g : Λ) ⦃d : ℝ⦄, 0 ≤ d → VerticalSmall P d D a →
      F.Discount D P .vert g d ∧
      ((∀ x ∈ D.closed, P.q x ≤ cap a c x.1 / 2) →
        F.TouchRank r m a c D P .vert g d)

end Frame
end OAI.NumberTheory.BSD.RADCOM.Cones.Single
