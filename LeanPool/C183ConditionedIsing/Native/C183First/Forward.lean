/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183LogLaw.Remainder
public import LeanPool.C183ConditionedIsing.Native.C183Cold.Classified

/-! Identify the support of the actual canonical cut, rather than the
minority of a possibly unrelated representative. -/

@[expose] public section

namespace C183First
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
/-- The support of the true spins in a pocket grid. -/
def physicalPocketSites (u : Grid L) : Finset (Point L) := colorSites (gridSpin u) true

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
/-- The pocket grid with true spins on the selected sites and false spins elsewhere. -/
def pocketGridOf (P : Finset (Point L)) : Grid L := bits (thermalSupport false P)

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
theorem actual_physical_pocket_sites_roundtrip (P : Finset (Point L)) :
    physicalPocketSites (pocketGridOf P)=P := by
  have h : gridSpin (pocketGridOf P)=thermalSupport false P := by
    funext x y
    change decode (bval (thermalSupport false P x y)) = _
    cases thermalSupport false P x y <;> decide
  unfold physicalPocketSites
  rw [h]
  exact recover_support false P

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
theorem actual_physical_pocket_grid_roundtrip (u : Grid L) :
    pocketGridOf (physicalPocketSites u)=u := by
  unfold pocketGridOf physicalPocketSites
  rw [show true=(!false) by decide,recover_thermal,grid_spin_bits]

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
theorem actual_physical_pocket_gridspin_support (u : Grid L) :
    gridSpin u=thermalSupport false (physicalPocketSites u) :=
  (recover_thermal false _).symm

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
theorem actual_physical_pocket_perimeter_from_internal (u : Grid L) :
    ((gridCuts u).card:ℝ)=4*((physicalPocketSites u).card:ℝ)-
      2*(insideBonds (physicalPocketSites u) C183Cold.east+
        insideBonds (physicalPocketSites u) C183Cold.north) := by
  rw [gridCuts,actual_perimeter,actual_physical_pocket_gridspin_support u]
  rw [totalCut,support_cut_x,support_cut_y]
  ring

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
theorem native_pocket_has_empty_axes {R : ℕ} {r : R ≤ L} {u : Grid L} (h : canonicalShort r u) :
    (∃ x,∀ y,gridSpin u x y=false) ∧ (∃ y,∀ x,gridSpin u x y=false) := by
  obtain ⟨_,_,small,vanish⟩ := (canonical_iff_intrinsic_compact_contour r u).mp h
  have omitAxis (f : Bond L→ZMod L) : ∃ q,q∉(gridCuts u).image f := by
    by_contra! bad
    have b : (univ : Finset (ZMod L))⊆(gridCuts u).image f := fun x _=>bad x
    have c := card_le_card b
    rw [card_univ,ZMod.card] at c
    exact (not_le_of_gt (small.trans_le r)) (c.trans card_image_le)
  obtain ⟨x,hx⟩ := omitAxis (fun e=>e.2.1)
  obtain ⟨y,hy⟩ := omitAxis (fun e=>e.2.2)
  constructor
  · refine ⟨x,fun z=>?_⟩
    change decode (u x z)=false
    rw [vanish _ _ (Or.inl hx)]
    rfl
  · refine ⟨y,fun z=>?_⟩
    change decode (u z y)=false
    rw [vanish _ _ (Or.inr hy)]
    rfl

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
theorem actual_native_small_pocket_at_most_two {R : ℕ} {r : R ≤ L} {u : Grid L}
    (h : canonicalShort r u) (small : (gridCuts u).card ≤ 7) :
    (physicalPocketSites u).card≤2 := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := native_pocket_has_empty_axes h
  let s := gridSpin u
  have Bx := partial_rows_count_cut s (colorRows s true) (fun j hj=>by
    obtain ⟨i,hi⟩ := (color_row_iff s true j).mp hj
    exact ⟨i,x,by rw [hi,show s x j=false from hx j]; decide⟩)
  have By := partial_cols_count_cut s (colorCols s true) (fun i hi=>by
    obtain ⟨j,hj⟩ := (color_col_iff s true i).mp hi
    exact ⟨j,y,by rw [hj,show s i y=false from hy i]; decide⟩)
  have eq : ((gridCuts u).card:ℝ)=cutX s+cutY s := actual_perimeter s
  have sr : ((gridCuts u).card:ℝ)≤7 := by exact_mod_cast small
  by_contra! high
  have rect := color_card_rectangle s true
  have b := multiply_three_requires_four ((show 3≤(physicalPocketSites u).card by omega).trans rect)
  have bb : (4:ℝ)≤((colorCols s true).card:ℝ)+((colorRows s true).card:ℝ) := by exact_mod_cast b
  linarith only [eq,sr,Bx,By,bb]

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
theorem actual_pocket_grid_has_physical_support {R : ℕ} {r : R ≤ L} {u : Grid L}
    (h : canonicalShort r u) : (physicalPocketSites u).Nonempty := by
  by_contra! no
  have e : physicalPocketSites u=∅ := no
  have sz : gridSpin u=(fun _ _=>false) := by
    rw [actual_physical_pocket_gridspin_support u,e]
    funext i j
    simp [thermalSupport]
  have nz := ((canonical_iff_intrinsic_compact_contour r u).mp h).1
  unfold gridCuts at nz
  rw [sz,C183Screened.homogeneous_native_cut_set_empty] at nz
  exact not_nonempty_empty nz

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
theorem actual_single_pocket_perimeter (L3 : 3 ≤ L) (p : Point L) :
    (gridCuts (pocketGridOf {p})).card=4 := by
  have axis := axis_steps_distinct (L:=L) L3
  have q := actual_physical_pocket_perimeter_from_internal (pocketGridOf {p})
  rw [actual_physical_pocket_sites_roundtrip,inside_singleton _ _ axis.1,
    inside_singleton _ _ axis.2.1,card_singleton] at q
  norm_num at q
  exact_mod_cast q

open Classical Finset C183Cold C183Walls C183Skeleton C183Compat C183Color C183Dipole C183X in
theorem actual_pocket_classification_below_eight {R : ℕ} {r : R ≤ L} {u : Grid L}
    (L3 : 3 ≤ L) (h : canonicalShort r u) (small : (gridCuts u).card ≤ 7) :
    physicalPocketSites u∈elementaryShapes L := by
  let P := physicalPocketSites u
  have ct : P.card≤2 := actual_native_small_pocket_at_most_two h small
  have ps : 0<P.card := card_pos.mpr (actual_pocket_grid_has_physical_support h)
  by_cases p1 : P.card=1
  · obtain ⟨x,xp⟩ := card_eq_one.mp p1
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
      (mem_image.mpr ⟨x, mem_univ _, xp.symm⟩))))
  · by_contra no
    have p2 : P.card=2 := by omega
    obtain ⟨x,y⟩ := unlisted_pair_no_bond p2 L3 no
    have e := actual_physical_pocket_perimeter_from_internal u
    change ((gridCuts u).card:ℝ)=
      4*(P.card:ℝ)-2*(insideBonds P C183Cold.east+insideBonds P C183Cold.north) at e
    rw [p2,x,y] at e
    have sr : ((gridCuts u).card:ℝ)≤7 := by exact_mod_cast small
    norm_num at e
    linarith only [e,sr]

end
end C183First
