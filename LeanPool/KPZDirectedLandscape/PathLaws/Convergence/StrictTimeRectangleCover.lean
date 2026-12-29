/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.StrictTimeCompactExhaustion
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridSequence

/-! # Strict time rectangle cover -/

@[expose] public section

open Set

namespace PathLaws

/-- The finite rectangle data supplied by `IsCompact.exists_finite_strictTime_rectangles`. -/
structure StrictTimeFiniteCover (m : ℕ) where
  /-- Points indexing rectangles in the chosen finite cover. -/
  indices : Finset (strictTimeCompact m)
  /-- The shared radius for both spatial coordinates. -/
  R : strictTimeCompact m → ℝ
  /-- Lower endpoint of the start-time interval. -/
  a : strictTimeCompact m → ℝ
  /-- Upper endpoint of the start-time interval. -/
  b : strictTimeCompact m → ℝ
  /-- Lower endpoint of the end-time interval. -/
  c : strictTimeCompact m → ℝ
  /-- Upper endpoint of the end-time interval. -/
  d : strictTimeCompact m → ℝ
  bounds : ∀ j ∈ indices, 0 ≤ R j ∧ a j ≤ b j ∧ b j < c j ∧ c j ≤ d j
  cover : ∀ z ∈ strictTimeCompact m, ∃ j ∈ indices,
    -R j < z 0 ∧ z 0 < R j ∧ -R j < z 1 ∧ z 1 < R j ∧
    a j < z 2 ∧ z 2 < b j ∧ c j < z 3 ∧ z 3 < d j

/-- Choose the finite cover of each compact window from
`IsCompact.exists_finite_strictTime_rectangles`. -/
noncomputable def strictTimeFiniteCover (m : ℕ) : StrictTimeFiniteCover m := by
  classical
  -- Choose the finite family supplied for this compact window.
  apply Classical.choice
  have h : Nonempty (StrictTimeFiniteCover m) := by
    obtain ⟨F, R, a, b, c, d, hbounds, hcover⟩ :=
      PathLaws.IsCompact.exists_finite_strictTime_rectangles
        (isCompact_strictTimeCompact m) (strictTimeCompact_subset_domain m)
    exact ⟨⟨F, R, a, b, c, d, hbounds, hcover⟩⟩
  exact h

/-- The countable dependent sum of the finite covers of the DOV §11 windows. -/
def StrictTimeRectangleIndex := Σ m : ℕ, {j // j ∈ (strictTimeFiniteCover m).indices}

instance : Countable StrictTimeRectangleIndex := by
  unfold StrictTimeRectangleIndex
  infer_instance

/-- The physical rectangle selected by a finite-cover index. -/
noncomputable def strictTimeRectangle (i : StrictTimeRectangleIndex) : Set (Fin 4 → ℝ) :=
  let f := strictTimeFiniteCover i.1
  DL.brownianPhysicalRectangle (f.R i.2.val) (f.a i.2.val) (f.b i.2.val)
    (f.c i.2.val) (f.d i.2.val)

/-- The endpoint certificates come from `IsCompact.exists_finite_strictTime_rectangles`.
The selected finite cover retains those accepted endpoint certificates. -/
theorem strictTimeRectangle_bounds (i : StrictTimeRectangleIndex) :
    let f := strictTimeFiniteCover i.1
    0 ≤ f.R i.2.val ∧ f.a i.2.val ≤ f.b i.2.val ∧
      f.b i.2.val < f.c i.2.val ∧ f.c i.2.val ≤ f.d i.2.val := by
  exact (strictTimeFiniteCover i.1).bounds i.2.val i.2.property

/-- Every selected `DL.brownianPhysicalRectangle` lies in the strict-time domain,
using the endpoint certificates from `IsCompact.exists_finite_strictTime_rectangles`. -/
theorem strictTimeRectangle_subset_domain (i : StrictTimeRectangleIndex) :
    strictTimeRectangle i ⊆ {z | z 2 < z 3} := by
  intro z hz
  -- The upper first-time endpoint lies strictly before the lower second-time endpoint.
  have hb := strictTimeRectangle_bounds i
  change (∀ k, ![-_, -_, _, _] k ≤ z k) ∧ (∀ k, z k ≤ ![_, _, _, _] k) at hz
  have h2 := hz.2 2
  have h3 := hz.1 3
  exact lt_of_le_of_lt h2 (lt_of_lt_of_le hb.2.2.1 h3)

/-- The lifted rectangle in the strict-time domain. -/
noncomputable def strictTimeLiftedRectangle (i : StrictTimeRectangleIndex) :
    Set {z : Fin 4 → ℝ // z 2 < z 3} :=
  Subtype.val ⁻¹' strictTimeRectangle i

/-- The lifted rectangle is canonically homeomorphic to the physical rectangle;
coordinates are unchanged. -/
def strictTimeRectangleHomeomorph (i : StrictTimeRectangleIndex) :
    strictTimeLiftedRectangle i ≃ₜ strictTimeRectangle i where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, strictTimeRectangle_subset_domain i x.property⟩, x.property⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

/-- Lifted rectangles are compact by `DL.isCompact_brownianPhysicalRectangle`. -/
theorem isCompact_strictTimeLiftedRectangle (i : StrictTimeRectangleIndex) :
    IsCompact (strictTimeLiftedRectangle i) := by
  -- Transport compactness along the coordinate-preserving homeomorphism.
  have h : IsCompact (strictTimeRectangle i) := DL.isCompact_brownianPhysicalRectangle _ _ _ _ _
  let : CompactSpace (strictTimeRectangle i) := isCompact_iff_compactSpace.mp h
  let : CompactSpace (strictTimeLiftedRectangle i) :=
    (strictTimeRectangleHomeomorph i).symm.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

/-- The interiors of the lifted rectangles cover the strict-time domain, by
`StrictTimeFiniteCover.cover` and `exists_mem_strictTimeCompact`. -/
theorem strictTimeLiftedRectangle_interior_cover :
    ⋃ i, interior (strictTimeLiftedRectangle i) = univ := by
  apply eq_univ_iff_forall.mpr
  intro z
  -- Locate the point in a window and select a rectangle with strict bounds.
  obtain ⟨m, hm⟩ := exists_mem_strictTimeCompact z.property
  let f := strictTimeFiniteCover m
  obtain ⟨j, hj, h0, h0', h1, h1', h2, h2', h3, h3'⟩ := f.cover z.val hm
  let i : StrictTimeRectangleIndex := ⟨m, j, hj⟩
  let U : Set (Fin 4 → ℝ) := {w | -f.R j < w 0 ∧ w 0 < f.R j ∧
    -f.R j < w 1 ∧ w 1 < f.R j ∧ f.a j < w 2 ∧ w 2 < f.b j ∧
    f.c j < w 3 ∧ w 3 < f.d j}
  -- The strict coordinate inequalities define an open neighborhood.
  have ho : IsOpen U := by
    exact (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 0) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
      ((isOpen_lt (continuous_apply 1) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_apply 2)).inter
      ((isOpen_lt (continuous_apply 2) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_apply 3)).inter
        (isOpen_lt (continuous_apply 3) continuous_const)))))))
  apply mem_iUnion.mpr
  refine ⟨i, mem_interior_iff_mem_nhds.mpr ?_⟩
  apply Filter.mem_of_superset ((ho.preimage continuous_subtypeVal).mem_nhds
    (show z.val ∈ U from ⟨h0, h0', h1, h1', h2, h2', h3, h3'⟩))
  intro w hw
  change (∀ k, ![-f.R j, -f.R j, f.a j, f.c j] k ≤ w.val k) ∧
    (∀ k, w.val k ≤ ![f.R j, f.R j, f.b j, f.d j] k)
  -- Relax each strict bound to the corresponding closed rectangle bound.
  rcases hw with ⟨w0, w0u, w1, w1u, w2, w2u, w3, w3u⟩
  constructor <;> intro k <;> fin_cases k <;> simp <;> linarith

end PathLaws
