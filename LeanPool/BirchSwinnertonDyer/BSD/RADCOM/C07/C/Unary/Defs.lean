/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Euler.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Selector.SheetDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Cut.Defs

/-! # Voters on a single axis -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Filter Topology
open scoped Quaternion

/-- The axis x to be rotated, and angles (for partitions then limit).
a and b spare. -/
structure Recipe where
  /-- The axis to be rotated, of color `.E`. -/
  x : ℕ
  /-- The first spare axis. -/
  a : ℕ
  /-- The second spare axis. -/
  b : ℕ
  /-- The number of angles in the partition at level `j`. -/
  size : ℕ → ℕ
  /-- The unit quaternion angles of the partition at level `j`. -/
  q (j : ℕ) : Fin (size j) → ℍ
  norm_q (j i) : ‖q j i‖ = 1
  hx : color x = .E
  ha : color a = .E
  hb : color b = .E
  xa : x ≠ a
  xb : x ≠ b
  ab : a ≠ b

/-- Neutral unary voter equipped with partitions. -/
structure Voter (T : Tower) (N : Sheet) (r : Recipe) where
  /-- The underlying pen of the voter. -/
  pen : Pen T N
  /-- The projector arrows of the level `j` partition, one for each angle. -/
  proj (j : ℕ) : Fin (r.size j) → HMat ℕ → N.Arr

variable {T : Tower} {N G : Sheet} {r : Recipe}

/-- The positive rational multiples of the diagonal identity on the axis `x`. -/
def widths (x : ℕ) : Set (HMat ℕ) :=
  {d | ∃ c : ℚ, 0 < c ∧ d = c • HMat.diagId {x}}

/-- Validity of a voter: a fine pen on the recipe axis whose projector arrows are homomorphisms
forming selector partitions. -/
structure Voter.Valid [N.Linear KB] (v : Voter T N r) : Prop extends v.pen.Fine where
  supp : v.pen.supp = {r.x}
  dom : v.pen.dom = widths r.x
  hom (j i) : v.pen.Hom v.pen (v.proj j i)
  part (j) {d} : d ∈ v.pen.dom →
    ∃ p : Selector (v.pen.obj d).End (Fin (r.size j)), ∀ i, v.proj j i d = (p {i}).arr

/-- `f` is a homomorphism of the pushed voter pens which commutes with all projector arrows. -/
structure Voter.Hom (v w : Voter T N r) (η : N.Map G) (f : HMat ℕ → G.Arr) : Prop where
  hom : (v.pen.push η).Hom (w.pen.push η) f
  commute (j i) {d} : d ∈ v.pen.dom →
    η.arr (w.proj j i d) ⊚ f d = f d ⊚ η.arr (v.proj j i d)

/-- Coupon: a flat cut in the presence of an auxiliary axis or none. -/
structure Coupon (T : Tower) (G : Sheet) where
  /-- Auxiliary passive pen. -/
  Z : Pen T G
  /-- Joint domain. -/
  D : Set (HMat ℕ)
  /-- The flat cut of the coupon at each matrix. -/
  cut : HMat ℕ → G.Cut

variable [G.Tensor] (η : N.Map G)

namespace Coupon

/-- Pen product on grid. -/
def pair (c : Coupon T G) (F : Pen T G) : Pen T G :=
  (c.Z.prod F).over c.D

/-- The coupon cut is flat on the pairing of the coupon pen with `F`. -/
def Flat (c : Coupon T G) (F : Pen T G) : Prop :=
  (c.pair F).FlatCut c.cut

/-- Charge readout. -/
def gram [G.Ab] [G.Length] (c : Coupon T G) (Y : Tests T G) (F : Pen T G) (d : HMat ℕ) :
    HMat ℕ :=
  ((c.pair F).quot c.cut).up.gram Y Ob.rk d

/-- Action of partition projector on pair. -/
def pieceMap (c : Coupon T G) (v : Voter T N r) (j : ℕ) (i : Fin (r.size j)) :
    HMat ℕ → G.Arr :=
  Pen.uncurryBox c.Z.dom v.pen.dom fun d₁ d₂ =>
    (c.Z.obj d₁).id * η.arr (v.proj j i d₂)

/-- Coupon for one piece only. -/
def piece (c : Coupon T G) (v : Voter T N r) (j : ℕ) (i : Fin (r.size j)) :
    Coupon T G :=
  { c with cut := fun d => (c.pieceMap η v j i d).comap (c.cut d) }

/-- Spectator coupon. -/
def spect [G.Rectangle] (c : Coupon T G) (U : G.Ob) : Coupon T G :=
  { c with cut := fun d => c.cut d * U.full }

/-- Valid coupon for voter. -/
structure Valid [G.Linear KB] (c : Coupon T G) (v : Voter T N r) : Prop where
  fine : c.Z.Fine
  card : c.Z.supp.card ≤ 1
  axes {z} : z ∈ c.Z.supp → color z = .E ∧ z ≠ r.x ∧ z ≠ r.a ∧ z ≠ r.b
  grid : Pen.Grid (c.Z.supp ∪ v.pen.supp) c.D
  nonempty : c.D.Nonempty
  subset : c.D ⊆ Pen.boxDom c.Z.dom v.pen.dom
  flat : c.Flat (v.pen.push η)
  stable (j i) {d} : d ∈ c.D →
    (c.pieceMap η v j i d).map (c.cut d) ≤ c.cut d

/-- Numerical patched charge expected from rotation step j. -/
def patch [G.Ab] [G.Length] (c : Coupon T G) (Y : Tests T G) (v : Voter T N r)
    (d : HMat ℕ) (z : ℕ) (j : ℕ) : ℍ :=
  ∑ i, r.q j i * (c.piece η v j i).gram Y (v.pen.push η) d r.x z

end Coupon

/-- Rebase candidates given a neutral spectator. -/
structure Reset (T : Tower) {N : Sheet} [N.Tensor] (r : Recipe) (U : N.Ob) where
  /-- The candidate pen obtained by rebasing the voter `v`. -/
  apply (v : Voter T N r) : Pen T N
  supp (v) : (apply v).supp = v.pen.supp
  dom (v) : (apply v).dom = v.pen.dom
  obj (v d) : (apply v).obj d = v.pen.obj d * U

variable [N.Tensor] [N.Linear KB]
  [G.Ab] [G.Linear KB] [G.Length] [G.Rectangle]

/-- Laws of rebasing, required only eventually each instance,
but simultaneous for small families. -/
structure Rebase (Y : Tests T G) (r : Recipe) (U : N.Ob) (l : Filter (Reset T r U)) : Prop where
  rank : (η.ob U).rk = 1
  neBot : l.NeBot
  simultaneous {I : Type} {P : Reset T r U → I → Prop} :
    (∀ i, ∀ᶠ R in l, P R i) → ∀ᶠ R in l, ∀ i, P R i
  fine {v : Voter T N r} : v.Valid → ∀ᶠ R in l, (R.apply v).Fine
  natural {v w : Voter T N r} {f} :
    v.Valid → w.Valid → v.Hom w η f →
    ∀ᶠ R in l, ((R.apply v).push η).Hom ((R.apply w).push η)
      (fun d => f d * (η.ob U).id)
  coupon {v : Voter T N r} {c : Coupon T G} : v.Valid → c.Valid η v →
    ∀ᶠ R in l,
      (c.spect (η.ob U)).Flat ((R.apply v).push η) ∧
      ∀ d ∈ c.D, ∀ z ∈ c.Z.supp, ∀ s : ℍ,
        Tendsto (c.patch η Y v d z) atTop (𝓝 s) →
        (c.spect (η.ob U)).gram Y ((R.apply v).push η) d r.x z = s

/-- Availability of rebasing for each recipe. -/
def Universal (Y : Tests T G) : Prop :=
  ∀ r : Recipe, ∃ (U : N.Ob) (l : Filter (Reset T r U)), Rebase η Y r U l

end OAI.NumberTheory.BSD.RADCOM.Rot
