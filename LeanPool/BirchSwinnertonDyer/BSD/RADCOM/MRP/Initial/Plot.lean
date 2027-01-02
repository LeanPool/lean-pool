/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Initial.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Initial.Backdrop

/-! # Plot data for the initial construction -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

open C05 Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR

open scoped Classical in
/-- Left positions (and also right positions). -/
abbrev Pos (R : ℕ) := Bool × Fin R

open scoped Classical in
/-- Site count. -/
def count (R : ℕ) : ℕ := 4 * R

open scoped Classical in
/-- The scale `1 / √R`. -/
def scale (R : ℕ) : ℝ := (Real.sqrt R)⁻¹

variable {R : ℕ}

open scoped Classical in
/-- The permutation of positions applying `σ` to the second factor. -/
def matchOf (σ : Equiv.Perm (Fin R)) : Equiv.Perm (Pos R) :=
  Equiv.prodCongr (.refl _) σ

open scoped Classical in
/-- A record is kept by `σ` if it fits the matching and has no zero left entry. -/
def keeps (r : Record (Pos R)) (σ : Equiv.Perm (Fin R)) : Prop :=
  r.Fits (matchOf σ) ∧ ∀ i, r.l i ≠ 0

open scoped Classical in
/-- Record `r` is kept by the permutation assigned to lane `s`. -/
def lanes {Λ : Type} (π : Λ → Equiv.Perm (Fin R)) (r : Record (Pos R)) (s : Λ) : Prop :=
  keeps r (π s)

open scoped Classical in
/-- The sign `-1` if `i = 1` and `1` otherwise. -/
def sign (i : Fin 3) : ℝ := if i = 1 then -1 else 1

open scoped Classical in
/-- Half the scale times the total of the signs of the left and right entries of the record. -/
def correction (r : Record (Pos R)) : ℝ :=
  scale R / 2 * ((∑ i, sign (r.l i)) + (∑ j, sign (r.r j)))

open scoped Classical in
/-- The lane with object `A`, empty face and zero offset. -/
def plain {C : Sheet} (A : C.Ob) : Lane C := ⟨A, ∅, 0⟩

open scoped Classical in
/-- Plot data, independent of input permutation flag. -/
structure Plot (C : Sheet) (R : ℕ) where
  /-- The set of working axes. -/
  work : Set ℕ
  /-- The probe coordinates of dimensions `launchDims R`. -/
  coords : ProbeCoords (launchDims R)
  /-- The test associated with each real parameter. -/
  test : ℝ → Test C (Pos R)
  /-- The mid lane for a record, permutation and object. -/
  midst : Record (Pos R) → Equiv.Perm (Fin R) → C.Ob → Lane C
  /-- The lane for a record, permutation and object. -/
  lane : Record (Pos R) → Equiv.Perm (Fin R) → C.Ob → Lane C
  /-- The quaternion matrix crossing attached to each record. -/
  cross : Record (Pos R) → QMat ℕ ℕ
  /-- The width matrix of the corner attached to each record. -/
  corner : Record (Pos R) → HMat ℕ

variable {C : Sheet} {T : Tower}

namespace Plot

variable (M : Plot C R)

open scoped Classical in
/-- The finite set of axes used by the probe coordinates of `M`. -/
abbrev axes : Finset ℕ := M.coords.axes

open scoped Classical in
/-- The form `w` times the identity on the axes of `M`. -/
def center (w : ℝ) : HMat ℕ := w • HMat.diagId M.axes

open scoped Classical in
/-- The border with blocks `M.center 4`, the cross matrix, the corner form and parameter `μ`. -/
def border (r : Record (Pos R)) (μ : ℝ) : Border where
  A := M.center 4
  C := M.cross r
  D := M.corner r
  μ := μ

open scoped Classical in
/-- Evaluation of `f` at the axes of `M`, empty face and central width `w`. -/
def sample {α : Type*} (w : ℝ) (f : Ev α) : α :=
  f M.axes ∅ (M.center w)

open scoped Classical in
/-- The family of midst objects over the lanes that keep the record `r`. -/
def intermediate {Λ : Type} [Fintype Λ] (X : C.Stack Λ)
    (π : Λ → Equiv.Perm (Fin R)) (r : Record (Pos R)) : Carrier C :=
  .family (fun s : {s // lanes π r s} => M.midst r (π s) (X.part s))

open scoped Classical in
/-- The family of lane objects over the lanes that keep the record `r`. -/
def carrier {Λ : Type} [Fintype Λ] (X : C.Stack Λ)
    (π : Λ → Equiv.Perm (Fin R)) (r : Record (Pos R)) : Carrier C :=
  .family (fun s : {s // lanes π r s} => M.lane r (π s) (X.part s))

variable (W : World T C)

open scoped Classical in
/-- Conditions on a plot: `2 ≤ R`, working axes in the pool with infinitely many of each kind, and
fitting coordinates. -/
structure Space : Prop where
  lower : 2 ≤ R
  sub : M.work ⊆ W.pool
  infinite (b : Bool) : {i ∈ M.work | W.k i = b}.Infinite
  fits : M.coords.Fits W.k
  within : ↑M.axes ⊆ M.work

open scoped Classical in
/-- Properties of the plot's tests: host object, rank `w ^ count R`, liveness at width `4` and site
weights. -/
structure Testing [C.Tensor] [C.Length] : Prop where
  host {w} (hw : 2 < w) :
    (M.test w).Z = M.sample w W.X
  size {w} (hw : 2 < w) :
    (M.test w).Z.rk = w ^ count R
  live : (M.test 4).Live
  weight (σ : Equiv.Perm (Fin R)) (i : Pos R) (b : Fin 3) :
    (M.test 4).weight i (matchOf σ i) b = if b = 0 then 0 else 8

open scoped Classical in
/-- Numerical requirements on the borders: validity, strict positivity of corners, slope formula,
and push and trace identities. -/
structure Design : Prop where
  valid (r μ) : (M.border r μ).Valid W.k M.axes M.axes
  strict (r) : (HMat.diagId M.axes).Strict (M.corner r)
  slope (r σ) (h : keeps r σ) (A μ i x y) :
    (Form.sq (launchDims R) i (Sum.elim x y)).dot
      ((M.border r μ).slopeForm M.coords M.axes (M.lane r σ A)) =
        PermCharge.slope σ x y
  push (r) :
    (M.coords.lift 1).push (M.cross r) = M.center (4 * scale R)
  trace (r) :
    ((M.coords.lift 1).mat * (M.corner r).mat).tr =
      scale R * count R - correction r

end Plot

variable {Λ : Type} [Fintype Λ]

open scoped Classical in
/-- Families of candidate matrix arrows (with phantom parameters indicating context). -/
structure Tape (M : Plot C R) (W : World T C)
    (X : C.Stack Λ) (π : Λ → Equiv.Perm (Fin R)) where
  /-- The first family of candidate matrix arrows, indexed by records. -/
  u : Record (Pos R) → Ev C.Arr
  /-- The second family of candidate matrix arrows, indexed by records. -/
  v : Record (Pos R) → Ev C.Arr

namespace Tape

variable [C.Tensor] {M : Plot C R} {W : World T C}
  {X : C.Stack Λ} {π : Λ → Equiv.Perm (Fin R)}
  (a : Tape M W X π)

open scoped Classical in
/-- The backdrop of width `w` built by sampling the intermediate and carrier stacks and the tape
arrows `u`, `v`. -/
def backdrop (w : ℝ) : Backdrop C (lanes π) where
  mid r := M.sample w ((M.intermediate X π r).stack W)
  stack r := M.sample w ((M.carrier X π r).stack W)
  u r := M.sample w (a.u r)
  v r := M.sample w (a.v r)

open scoped Classical in
/-- The display of the width-`w` test over `X` obtained from the backdrop. -/
def display (w : ℝ) : Display (M.test w) X (stretch Bool π) :=
  (a.backdrop w).display _ _ _

open scoped Classical in
/-- The tape arrows are valid matrices between carriers and the resulting backdrops are valid for `w
> 2`. -/
structure Valid [C.Rectangle] : Prop where
  u (r) : Mat W M.axes (M.intermediate X π r) (plain X.total).single (a.u r)
  v (r) : Mat W M.axes (M.intermediate X π r) (M.carrier X π r) (a.v r)
  backdrop {w} (hw : 2 < w) : (a.backdrop w).Valid (M.test w) X (stretch Bool π)

open scoped Classical in
/-- Lift a coefficient cut to a term. Uses the backdrop formula; final
intersection to clamp into the carrier also away from valid evaluations. -/
def lift [C.Rectangle] (r : Record (Pos R)) (U : C.Cut) : Ev C.Cut :=
  fun s F A =>
    (a.v r s F A).map ((a.u r s F A).comap
      (((Finset.univ.filter fun q => q < r).sup fun q => (a.u q s F A).im) ⊔
        U * (W.X s F A).full)) ⊓ (M.carrier X π r).full W s F A

open scoped Classical in
theorem lift_le [C.Rectangle] (r : Record (Pos R)) (U : C.Cut) :
    a.lift r U ≤ (M.carrier X π r).full W :=
  fun _ _ _ => inf_le_right

end Tape

open scoped Classical in
/-- A plot satisfying the space, testing and design conditions, with a valid tape for every stack
and lane permutation. -/
structure Plot.Valid [C.Tensor] [C.Rectangle] [C.Length]
    (M : Plot C R) (W : World T C) : Prop
    extends M.Space W, M.Testing W, M.Design W where
  taped {Λ : Type} [Fintype Λ] (X : C.Stack Λ) (π : Λ → Equiv.Perm (Fin R)) :
    ∃ a : Tape M W X π, a.Valid

open scoped Classical in
/-- Construction of the plot. Site count (thus permutation size) is allowed to be
specified only after choosing a uniform rectangle count. -/
class Plotting : Prop where
  create {T : Tower} [T.Laws] {C : Sheet} [C.Ab] [C.Length] [C.Complete]
    [C.Tensor] [C.Rectangle] [C.Biexact] [C.ProductLength]
    [C.Linear KB] [C.Compatible KB] {W : World T C} [W.Good]
    (hbase : W.base.IsTwo W.k W.pool true)
    (htri : TensorTriangles W.empty W.k W.pool)
    {work : Set ℕ} (hwork : work ⊆ W.pool)
    (hinf : ∀ b : Bool, {i ∈ work | W.k i = b}.Infinite)
    {η : ℝ} (hη : 0 < η) :
    ∃ m : ℕ, ∀ R ≥ 2, ∃ M : Plot C R,
      M.work = work ∧ M.Valid W ∧ (M.test 4).Approx m η

open scoped Classical in
/-- The lift formula gives PP terms. -/
class TapeTerms : Prop where
  fresh {T : Tower} [T.Laws] {C : Sheet} [C.Ab] [C.Length] [C.Complete]
    [C.Tensor] [C.Rectangle] [C.Biexact] [C.ProductLength]
    [C.Linear KB] [C.Compatible KB] {W : World T C} [W.Good]
    {Λ : Type} [Fintype Λ] {R : ℕ} {M : Plot C R}
    {X : C.Stack Λ} {π : Λ → Equiv.Perm (Fin R)}
    {a : Tape M W X π} (h : a.Valid) (r) {U} (hu : U ≤ X.total.full) :
    Term W M.axes (M.carrier X π r) (a.lift r U)

end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
