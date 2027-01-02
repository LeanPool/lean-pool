/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Initial.Plot
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Initial.Cell
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Probe.Support
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Support
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.WorldBasic

/-!
# Layout of the axes

Cells on a single axis, pairs of axes, and their tests.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

open C05 Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} {C : Sheet} {R : ℕ}

open scoped Classical in
/-- The identity form on the single axis `e`. -/
def atom (e : ℕ) : HMat ℕ := HMat.diagId {e}

open scoped Classical in
/-- The cell on the single axis `e` with empty face and width `w` times the identity. -/
def axisCell (w : ℝ) (e : ℕ) : Cell := ⟨{e}, ∅, w • atom e⟩

open scoped Classical in
/-- A pair of axes `x`, `y`. -/
structure AxisPair where
  /-- The first axis of the pair. -/
  x : ℕ
  /-- The second axis of the pair. -/
  y : ℕ

namespace AxisPair

variable (a : AxisPair)

open scoped Classical in
/-- The two-element set of axes of the pair. -/
def axes : Finset ℕ := {a.x, a.y}

open scoped Classical in
/-- The wall with row vector `e_x + e_y`, offset `0` and weight `1`. -/
def wall : Wall ℤ := ⟨QMat.unitRow a.x + QMat.unitRow a.y, 0, 1⟩

open scoped Classical in
/-- The identity form on the axes of the pair. -/
def I : HMat ℕ := HMat.diagId a.axes

open scoped Classical in
/-- The width shift: zero for `false`, minus the wall weight for `true`. -/
def offset : Bool → HMat ℕ
  | false => 0
  | true => -a.wall.wt

open scoped Classical in
/-- The face: empty for `false`, the diagonal wall of the pair for `true`. -/
def face : Bool → Face
  | false => ∅
  | true => {a.wall}

open scoped Classical in
/-- The width `w • I`, reduced by the wall weight when the flag is `true`. -/
def width (w : ℝ) : Bool → HMat ℕ
  | false => w • a.I
  | true => w • a.I - a.wall.wt

open scoped Classical in
theorem width_eq (w : ℝ) (minus) :
    a.width w minus = a.offset minus + w • a.I := by
  cases minus
  · exact (zero_add _).symm
  · exact (sub_eq_neg_add ..)

open scoped Classical in
/-- The cell of an axis pair with face chosen by `plus` and width chosen by `minus`. -/
def cell (w : ℝ) (minus plus : Bool) : Cell :=
  ⟨a.axes, a.face plus, a.width w minus⟩

open scoped Classical in
/-- Unshifted pair product. -/
abbrev base (w : ℝ) : Cell := a.cell w false false

variable (W : World T C)

open scoped Classical in
/-- Diagonal-wall image. -/
def cut (w : ℝ) : C.Cut :=
  ((W.grid a.axes).wall ∅).im a.wall (w • a.I)

open scoped Classical in
/-- As a cut on a binary product. -/
def back (w : ℝ) : C.Cut :=
  (Cell.mul W (axisCell w a.x) (axisCell w a.y)).comap (a.cut W w)

open scoped Classical in
/-- The left arrow of a slice on this pair. -/
def includeArr (w : ℝ) : Bool → C.Arr
  | false => (Cell.obj W (a.base w)).id
  | true => Cell.wall W (a.cell w true false) a.wall

open scoped Classical in
/-- Slice for one of the pair choices (use with exactly one of minus, plus true). -/
def slice (w : ℝ) (minus plus : Bool) : C.Slice where
  host := Cell.obj W (a.base w)
  mid := Cell.obj W (a.cell w minus false)
  obj := Cell.obj W (a.cell w minus plus)
  i := a.includeArr W w minus
  p := Cell.res W (a.cell w minus false) (a.cell w minus plus)

open scoped Classical in
/-- The two axes are distinct, of the same kind, and available in the world. -/
structure Good : Prop where
  ne : a.x ≠ a.y
  kind : W.k a.x = W.k a.y
  has : W.Has a.axes

end AxisPair

open scoped Classical in
/-- A site: a position together with a Boolean side. -/
abbrev Site (R : ℕ) := Pos R × Bool

open scoped Classical in
/-- The left entry of the record at position `i` equals `1`. -/
def minus (r : Record (Pos R)) (i : Pos R) : Bool :=
  r.l i == 1

open scoped Classical in
/-- The negation of `minus` at position `i`. -/
def plus (r : Record (Pos R)) (i : Pos R) : Bool :=
  !(minus r i)

open scoped Classical in
/-- The sign of the record entry at a site, left or right according to the side. -/
def epsSite (r : Record (Pos R)) : Site R → ℝ
  | (i, false) => sign (r.l i)
  | (i, true) => sign (r.r i)

open scoped Classical in
/-- The sign of the left entry on left sites, and `1` on right sites. -/
def flipSite (r : Record (Pos R)) : Site R → ℝ
  | (i, false) => sign (r.l i)
  | (_, true) => 1

open scoped Classical in
/-- Choice of working axes and probe coordinates of dimensions `launchDims R`. -/
structure Layout (R : ℕ) where
  /-- The set of working axes. -/
  work : Set ℕ
  /-- The probe coordinates of dimensions `launchDims R`. -/
  coords : ProbeCoords (launchDims R)

namespace Layout

variable (L : Layout R)

open scoped Classical in
/-- The finite set of axes used by the probe coordinates. -/
abbrev axes : Finset ℕ := L.coords.axes

open scoped Classical in
/-- The axis assigned to a site by the probe coordinates. -/
def axis : Site R → ℕ
  | ((b, i), false) => L.coords.axis b (.inl i)
  | ((b, i), true) => L.coords.axis b (.inr i)

open scoped Classical in
/-- The axis pair formed by the left axis of `i` and the right axis of `j`. -/
def pair (i j : Pos R) : AxisPair := ⟨L.axis (i, false), L.axis (j, true)⟩

open scoped Classical in
/-- The single-axis cell of width `w` at the axis of site `e`. -/
def sites (w : ℝ) (e : Site R) : Cell := axisCell w (L.axis e)

section
variable (σ : Equiv.Perm (Fin R))

open scoped Classical in
/-- The axis pair joining position `i` with its match under `σ`. -/
def matched (i : Pos R) : AxisPair := L.pair i (matchOf σ i)

open scoped Classical in
/-- Cells for intermediate evaluations: offset on at most some pairs; face on others. -/
def cells (w : ℝ) (m p : Pos R → Bool) (i : Pos R) : Cell :=
  (L.matched σ i).cell w (m i) (p i)

open scoped Classical in
/-- The sum over positions of the width offsets of the matched pairs, selected by `m`. -/
def offset (m : Pos R → Bool) : HMat ℕ :=
  ∑ i, (L.matched σ i).offset (m i)

open scoped Classical in
/-- The union over positions of the faces of the matched pairs, selected by `p`. -/
def face (p : Pos R → Bool) : Face :=
  Finset.univ.biUnion fun i => (L.matched σ i).face (p i)

open scoped Classical in
/-- The lane with object `A`, face `L.face σ p` and offset `L.offset σ m`. -/
def lane (m p : Pos R → Bool) (A : C.Ob) : Lane C :=
  ⟨A, L.face σ p, L.offset σ m⟩

end

open scoped Classical in
/-- Diagonal by site coefficients. -/
def diag (d : Site R → ℝ) : HMat ℕ :=
  ∑ e, d e • atom (L.axis e)

open scoped Classical in
/-- The matrix `2 * √(scale R)` times the diagonal of the flip signs. -/
def cross (r : Record (Pos R)) : QMat ℕ ℕ :=
  (2 * Real.sqrt (scale R)) • (L.diag (flipSite r)).mat

open scoped Classical in
/-- The diagonal form with entries `scale R - scale R / 2 * epsSite r e` on each site. -/
def corner (r : Record (Pos R)) : HMat ℕ :=
  L.diag (fun e => scale R - scale R / 2 * epsSite r e)

open scoped Classical in
/-- Conditions on a layout: `2 ≤ R`, working axes in the pool with infinitely many of each kind, and
fitting coordinates. -/
structure Ready (W : World T C) : Prop where
  lower : 2 ≤ R
  sub : L.work ⊆ W.pool
  infinite (b : Bool) : {i ∈ L.work | W.k i = b}.Infinite
  fits : L.coords.Fits W.k
  within : ↑L.axes ⊆ L.work

section
variable [C.Tensor] (W : World T C)

open scoped Classical in
/-- The test of width `w` on the site cells, matching left and right sites of equal first index by
the pair back cut. -/
def test (w : ℝ) : Test C (Pos R) where
  V := Cell.weave W (L.sites w)
  K _ _ := ⊥
  T i j := if i.1 = j.1 then (L.pair i j).back W w
    else (Cell.weave W (L.sites w)).pack.full i j

open scoped Classical in
/-- The concrete plot associated to a layout. -/
def plot : Plot C R where
  work := L.work
  coords := L.coords
  test := L.test W
  midst r σ := L.lane σ (minus r) (fun _ => false)
  lane r σ := L.lane σ (minus r) (plus r)
  cross := L.cross
  corner := L.corner

end

/-! ## Axes -/

open scoped Classical in
theorem exists_ready (W : World T C) (hR : 2 ≤ R)
    {work} (hsub : work ⊆ W.pool) (hinf : ∀ b, {i ∈ work | W.k i = b}.Infinite) :
    ∃ L : Layout R, L.work = work ∧ L.Ready W := by
  obtain ⟨coords, fits, within⟩ := ProbeCoords.exists_fits (launchDims R) work hinf
  exact ⟨⟨work, coords⟩, rfl, hR, hsub, hinf, fits, within⟩

open scoped Classical in
/-- The equivalence between sites and the coordinates of the two kind blocks of `launchDims R`. -/
def equivSite : Site R ≃ Σ b : kindBlocks, (launchDims R).dim b where
  toFun
    | ((b, i), false) => ⟨b, .inl i⟩
    | ((b, i), true) => ⟨b, .inr i⟩
  invFun
    | ⟨b, .inl i⟩ => ((b, i), false)
    | ⟨b, .inr i⟩ => ((b, i), true)
  left_inv := by rintro ⟨⟨b, i⟩, _ | _⟩ <;> rfl
  right_inv := by rintro ⟨b, i | i⟩ <;> rfl

open scoped Classical in
theorem axis_eq (e) : L.axis e = L.coords.axis (equivSite e).1 (equivSite e).2 := by
  rcases e with ⟨⟨b, i⟩, _ | _⟩ <;> rfl

open scoped Classical in
theorem inj : Function.Injective L.axis := by
  intro x y h
  rw [axis_eq, axis_eq] at h
  exact equivSite.injective (L.coords.inj h)

open Finset

open scoped Classical in
theorem axis_mem (e) : L.axis e ∈ L.axes := by
  rw [axis_eq]
  exact L.coords.axis_mem_axes ..

open scoped Classical in
theorem axes_eq : L.axes = univ.image L.axis := by
  ext a
  simp only [mem_image, mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨b, i, rfl⟩ := (L.coords.mem_axes a).mp h
    exact ⟨equivSite.symm ⟨b, i⟩, by rw [axis_eq, Equiv.apply_symm_apply]⟩
  · rintro ⟨e, rfl⟩
    exact L.axis_mem e

open scoped Classical in
theorem axes_card : L.axes.card = count R := by
  rw [axes_eq, card_image_of_injective _ L.inj]
  simp [Site, Pos, count]
  omega

open scoped Classical in
theorem pair_ne (i j) : (L.pair i j).x ≠ (L.pair i j).y :=
  L.inj.ne (show (i, false) ≠ (j, true) by simp)

open scoped Classical in
theorem pair_sub (i j) : (L.pair i j).axes ⊆ L.axes := by
  simp [pair, AxisPair.axes, insert_subset_iff, axis_mem]

variable {L} {W : World T C}

open scoped Classical in
theorem Ready.space [C.Tensor] (h : L.Ready W) : (L.plot W).Space W :=
  ⟨h.lower, h.sub, h.infinite, h.fits, h.within⟩

open scoped Classical in
theorem Ready.has (h : L.Ready W) : W.Has L.axes := h.within.trans h.sub

open scoped Classical in
theorem Ready.mem (h : L.Ready W) (e) : L.axis e ∈ W.pool := h.has (L.axis_mem e)

open scoped Classical in
theorem Ready.kind (h : L.Ready W) (e) : W.k (L.axis e) = e.1.1 := by
  rcases e with ⟨⟨b, i⟩, _ | _⟩ <;> simp [axis, h.fits _ _]

open scoped Classical in
theorem Ready.pair (h : L.Ready W) {i j : Pos R} (hk : i.1 = j.1) :
    (L.pair i j).Good W :=
  ⟨L.pair_ne i j, by simpa only [Layout.pair, h.kind] using hk,
    h.has.subset (L.pair_sub ..)⟩

open scoped Classical in
theorem Ready.matched (h : L.Ready W) (σ i) : (L.matched σ i).Good W :=
  h.pair (i := i) (j := matchOf σ i) rfl

end Layout

open scoped Classical in
theorem atom_cov (e : ℕ) : atom e = (QMat.unitCol e).cov := by
  simp [atom, HMat.diagId_eq_sum]

open scoped Classical in
theorem AxisPair.I_eq_add {a : AxisPair} (h : a.x ≠ a.y) :
    a.I = atom a.x + atom a.y := by
  simp [I, axes, atom, HMat.diagId_eq_sum, h]

open scoped Classical in
theorem AxisPair.base_eq_add {a : AxisPair} (h : a.x ≠ a.y) (w) :
    a.base w = axisCell w a.x + axisCell w a.y := by
  apply Cell.ext <;> simp [base, cell, axisCell, axes, face, width, I_eq_add h, smul_add]

namespace Layout

open Finset

variable (L : Layout R)

open scoped Classical in
theorem sum_atom : ∑ e, atom (L.axis e) = HMat.diagId L.axes := by
  simp_rw [atom_cov]
  rw [L.axes_eq, HMat.diagId_eq_sum, sum_image L.inj.injOn]

open scoped Classical in
theorem total_sites (w) :
    ∑ e, L.sites w e = (⟨L.axes, ∅, w • HMat.diagId L.axes⟩ : Cell) := by
  apply Cell.ext
  · rw [Cell.sum_axes]
    ext i
    simp [sites, axisCell, axes_eq, eq_comm]
  · ext; simp [Cell.sum_face, sites, axisCell]
  · simp [Cell.sum_width, sites, axisCell, ← smul_sum, sum_atom]

open scoped Classical in
theorem base_pair (i j w) :
    (L.pair i j).base w = L.sites w (i, false) + L.sites w (j, true) :=
  AxisPair.base_eq_add (L.pair_ne i j) w

open scoped Classical in
theorem sum_pairSites (i j w) :
    ∑ e ∈ Weave.pairSites i j, L.sites w e = (L.pair i j).base w := by
  rw [base_pair]
  simp [Weave.pairSites]

variable (σ : Equiv.Perm (Fin R))

open scoped Classical in
private theorem disjoint_pairSites :
    Pairwise (fun i j => Disjoint
      (Weave.pairSites i (matchOf σ i)) (Weave.pairSites j (matchOf σ j))) := by
  intro i j h
  simp [Weave.pairSites, Ne.symm h]

open scoped Classical in
theorem sum_match {M : Type*} [AddCommMonoid M] (f : Site R → M) :
    ∑ i : Pos R, (f (i, false) + f (matchOf σ i, true)) = ∑ e, f e := by
  rw [sum_add_distrib, Equiv.sum_comp (matchOf σ) (fun i => f (i, true))]
  conv => rhs; rw [Fintype.sum_prod_type]
  simp [sum_add_distrib, add_comm]

open scoped Classical in
theorem total_base (w) :
    ∑ i, (L.matched σ i).base w = ∑ e, L.sites w e := by
  simp only [matched, base_pair]
  exact sum_match σ (L.sites w)

open scoped Classical in
theorem axes_matched :
    univ.biUnion (fun i => (L.matched σ i).axes) = L.axes := by
  have h := congrArg Cell.axes ((L.total_base σ 0).trans (L.total_sites 0))
  rw [Cell.sum_axes] at h
  exact h

open scoped Classical in
theorem sum_I :
    ∑ i, (L.matched σ i).I = HMat.diagId L.axes := by
  have h := congrArg Cell.width ((L.total_base σ 1).trans (L.total_sites 1))
  simpa only [Cell.sum_width, AxisPair.base, AxisPair.cell, AxisPair.width, one_smul] using h

open scoped Classical in
theorem matched_sep {i j} (h : i ≠ j) :
    Disjoint (L.matched σ i).axes (L.matched σ j).axes := by
  simp [matched, pair, AxisPair.axes, L.inj.eq_iff, Ne.symm h]

open scoped Classical in
theorem total_cells (w m p) :
    ∑ i, L.cells σ w m p i =
      ⟨L.axes, L.face σ p, L.offset σ m + w • HMat.diagId L.axes⟩ := by
  apply Cell.ext
  · rw [Cell.sum_axes]
    exact L.axes_matched σ
  · rw [Cell.sum_face]; rfl
  · simp only [Cell.sum_width, cells, AxisPair.cell, AxisPair.width_eq, sum_add_distrib,
      ← smul_sum, sum_I, offset]

open scoped Classical in
theorem offset_zero : L.offset σ (fun _ => false) = 0 := by
  simp [offset, AxisPair.offset]

open scoped Classical in
theorem face_empty : L.face σ (fun _ => false) = ∅ := by
  ext; simp [face, AxisPair.face]

open scoped Classical in
theorem lane_plain (A : C.Ob) :
    L.lane σ (fun _ => false) (fun _ => false) A = plain A := by
  simp [lane, offset_zero, face_empty, plain]

open scoped Classical in
/-- Grouping gives the same raw weave, not just an isomorphic one. -/
theorem paired [C.Tensor] (W : World T C) (w) :
    (L.test W w).V.paired (matchOf σ) =
      Cell.weave W (fun i => (L.matched σ i).base w) := by
  unfold test Weave.paired
  refine (Cell.weave_group W _ _ (disjoint_pairSites σ)).trans ?_
  exact congrArg _ (funext fun i => L.sum_pairSites i _ _)

open scoped Classical in
theorem host [C.Tensor] (W : World T C) (w) :
    (L.test W w).Z = (L.plot W).sample w W.X := by
  change Cell.obj W (∑ e, L.sites w e) = _
  rw [total_sites]
  rfl

variable [C.Tensor] (W : World T C)

open scoped Classical in
theorem site_obj (w e) :
    (L.test W w).V.obj {e} = Cell.obj W (L.sites w e) := by
  change Cell.obj W (∑ d ∈ ({e} : Finset _), L.sites w d) = _
  rw [sum_singleton]

open scoped Classical in
theorem pair_obj (w i j) :
    (L.test W w).V.obj (Weave.pairSites i j) = Cell.obj W ((L.pair i j).base w) :=
  congrArg (Cell.obj W) (L.sum_pairSites i j w)

open scoped Classical in
theorem sample_lane (w m p) (A : C.Ob) :
    (L.plot W).sample w ((L.lane σ m p A).X W) =
      A * Cell.obj W (∑ i, L.cells σ w m p i) := by
  rw [total_cells, Plot.sample, Lane.X_eq, union_empty]
  rfl

end Layout

open scoped Classical in
theorem axisCell_ok {W : World T C} {e} (h : e ∈ W.pool) (w) : Cell.OK W (axisCell w e) :=
  World.On.empty (show W.Has {e} by simpa [World.Has])
    (Kinds.Valid.diagId.real_smul _)

namespace Layout.Ready

variable {L : Layout R} {W : World T C} (h : L.Ready W)
include h

open scoped Classical in
theorem sites (w) : Cell.Frame W (L.sites w) where
  ok e := axisCell_ok (h.mem e) w
  apart := by
    intro e d hd
    simp [Cell.Apart, Layout.sites, axisCell, L.inj.eq_iff, hd]

open scoped Classical in
theorem pairMul [C.Tensor] (w i j) :
    (L.test W w).V.pairMul i j =
      Cell.mul W (axisCell w (L.pair i j).x) (axisCell w (L.pair i j).y) := by
  have hm := (h.sites w).weave_mul
    (show Disjoint ({(i, false)} : Finset (Site R)) {(j, true)} by simp)
  rw [Finset.sum_singleton, Finset.sum_singleton] at hm
  exact hm

open scoped Classical in
theorem test [C.Tensor] [C.Length] [C.Linear KB] [W.Good] (w) :
    (L.test W w).Valid where
  good := (h.sites w).good
  K_le _ _ := bot_le
  T_le i j := by
    change (if i.1 = j.1 then _ else _) ≤
      ((L.test W w).V.obj {(i, false)} * (L.test W w).V.obj {(j, true)}).full
    split
    · unfold AxisPair.back
      rw [← h.pairMul]
      exact (Arr.comap_le_full _ _).trans
        (le_of_eq (congrArg Ob.full (((h.sites w).good.mul_on _ _).src)))
    · exact le_rfl

end Layout.Ready
end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
