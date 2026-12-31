/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Gauge
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWindowLocalAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.R415.P1.Coding.Translation
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.ListSeparation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Helpers for `copyWindow_local`: locality of a prepared copy on a window of levels

Source: Part V, (4.5) and Sections 4.2 and 4.3. Let `I` be the radius-`11` tube (scaled coordinates,
oblique norm) of the
nominal segment of a copy over the levels `[lo - 1, hi + 1]`, and `x' = mergeWorld I x y`.

* `roadRecord_eq_of_inputs`: the record of an admissible road over a window depends only on its
inputs in the
  radius-ten tube (`AdmissibleRoad.locality`, through the fibres of the restriction map).
* `edgeMidpoint_edgeShift_mem`: for `n ≥ K_lat`, the translated edges meeting the radius-ten tube
have their midpoints
  in `I` (the half-length of an edge is at most `K_lat / (2n) ≤ 1 / 2`).
* `copyWalk_record_eq`: the rule inputs of the copy in `x` and `x'` agree on the radius-ten tube, so
the records of
  the two copy walks over the window agree.
* `walk_midpoint_mem`: tracking puts every edge of the walk over the window with its midpoint in
`I`; so the physical
  weights of `x` and `x'` agree on those edges (`copyWalk_windowAgree`).
* `copyWindow_local_of_tracking`: the conclusion of `copyWindow_local` for a world `x` whose copy
walk tracks its
  nominal line, from `WindowAgree` of `CopyWindowLocalAuxBasic`.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1

namespace AhlbergHoffman.Strict.Improvement.CopyWindowLocal

/-- The radius-ten tube of the nominal window `[a, b]` of the line `{t d}` (the set `tube` of
`AdmissibleRoad.locality`). -/
def nomTube (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d : Plane) (a b : ℝ) : Set Plane :=
  {x | ∃ t ∈ Icc a b, ‖frame (x - t • d)‖ ≤ 10}

/-- The edges meeting the tube of the nominal window (the set `E` of `AdmissibleRoad.locality`). -/
def nomEdges (n : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d : Plane) (a b : ℝ) : Set Edge :=
  {e | ∃ x y : ℤ × ℤ, e.val = s(x, y) ∧ ∃ t : unitInterval,
    (1 / (n : ℝ)) • ((1 - (t : ℝ)) • toPlane x + (t : ℝ) • toPlane y) ∈ nomTube frame d a b}

/-- A function measurable for the pullback sigma-algebra of `c` is constant on the fibres of `c`. -/
theorem eq_of_measurable_comap {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {c : α → β} {f : α → γ}
    (hf : Measurable[MeasurableSpace.comap c inferInstance] f)
    {x y : α} (hxy : c x = c y) : f x = f y := by
  have hs := hf (measurableSet_singleton (f x))
  obtain ⟨S, _, hS⟩ := MeasurableSpace.measurableSet_comap.1 hs
  have hx : x ∈ c ⁻¹' S := by rw [hS]; exact mem_singleton _
  have hy : y ∈ c ⁻¹' S := by change c y ∈ S; rw [← hxy]; exact hx
  rw [hS] at hy
  exact (mem_singleton_iff.mp hy).symm

/-- The record of an admissible road over a nominal window depends only on its inputs in the tube.
-/
theorem roadRecord_eq_of_inputs {P : Measure Config} [IsProbabilityMeasure P] {n : ℕ+}
    {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}
    (R : AdmissibleRoad P n frame d r U) {a b : ℝ} (hab : a ≤ b)
    (q q' : Config × (U.Index → U.Sample))
    (hω : ∀ e ∈ nomEdges n frame d a b, q.1 e = q'.1 e)
    (hu : ∀ i : U.Index, (1 / (n : ℝ)) • U.location i ∈ nomTube frame d a b → q.2 i = q'.2 i) :
    roadRecord (R.rule q) a b hab = roadRecord (R.rule q') a b hab := by
  let := U.sampleMeasurable
  let E := nomEdges n frame d a b
  let J : Set U.Index := {i | (1 / (n : ℝ)) • U.location i ∈ nomTube frame d a b}
  let c (q : Config × (U.Index → U.Sample)) :=
    ((fun e : E => q.1 e.val), fun i : J => q.2 i.val)
  let Result := (Plane × Plane) × List (((ℤ × ℤ) × (ℤ × ℤ)) × (ℝ × ℝ) × C(unitInterval, ℝ))
  let : T1Space (List (((ℤ × ℤ) × (ℤ × ℤ)) × (ℝ × ℝ) × C(unitInterval, ℝ))) := Roads.list_t1Space
  let : MeasurableSpace Result := borel Result
  let : BorelSpace Result := ⟨rfl⟩
  have hf : Measurable[MeasurableSpace.comap c inferInstance, borel _]
      (fun q => roadRecord (R.rule q) a b hab) := R.locality a b hab
  have hsingle : MeasurableSingletonClass Result := ⟨fun _ => isClosed_singleton.measurableSet⟩
  have hc : c q = c q' := by
    apply Prod.ext
    · funext e
      exact hω e.val e.property
    · funext i
      exact hu i.val i.property
  exact @eq_of_measurable_comap _ _ Result _ (borel Result) hsingle _ _ hf _ _ hc


variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The tube of radius `11` (scaled coordinates, oblique norm) around the nominal segment of a copy
over the levels
`[A, B]`. -/
def copyTube (g : RoadGeometry f) (n : ℕ+) {Λ : Type} (c : RoadCopy Λ) (A B : ℝ) : Set Plane :=
  {y | ∃ t ∈ Icc A B, ‖g.frame ((1 / (n : ℝ)) • y - copyNominal g n c t)‖ ≤ 11}

/-- `toPlane` is additive. -/
theorem toPlane_add' (a b : ℤ × ℤ) : toPlane (a + b) = toPlane a + toPlane b := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- The oblique length of a lattice edge is at most the lattice constant. -/
theorem edge_norm_le' (g : RoadGeometry f) {a b : ℤ × ℤ} (h : grid.Adj a b) :
    ‖g.frame (toPlane b - toPlane a)‖ ≤ latticeConstant g := by
  have h0 : ‖g.frame (toPlane (1, 0))‖ ≤ latticeConstant g := le_max_left _ _
  have h1 : ‖g.frame (toPlane (0, 1))‖ ≤ latticeConstant g := le_max_right _ _
  simp only [grid, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h⟩ := h
  rcases h with (rfl | rfl) | (rfl | rfl)
  · simpa [toPlane_add'] using h0
  · simpa [toPlane_add'] using h1
  · simpa [toPlane_add'] using h0
  · simpa [toPlane_add'] using h1

/-- The midpoint of a lattice edge is within half the lattice constant of any of its points, in
scaled coordinates
at scale `n ≥ K_lat`: at most `1 / 2`. -/
theorem midpoint_sub_le (g : RoadGeometry f) {a b : ℤ × ℤ} (h : grid.Adj a b) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) (n : ℕ+) (hn : latticeConstant g ≤ n) :
    ‖g.frame ((1 / (n : ℝ)) • (midpoint ℝ (toPlane a) (toPlane b) -
      ((1 - θ) • toPlane a + θ • toPlane b)))‖ ≤ 1 / 2 := by
  have hvec : midpoint ℝ (toPlane a) (toPlane b) - ((1 - θ) • toPlane a + θ • toPlane b) =
      (1 / 2 - θ) • (toPlane b - toPlane a) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  rw [hvec, map_smul, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hK := edge_norm_le' g h
  have hθ : ‖(1 / 2 - θ : ℝ)‖ ≤ 1 / 2 := by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  calc 1 / (n : ℝ) * (‖(1 / 2 - θ : ℝ)‖ * ‖g.frame (toPlane b - toPlane a)‖)
      ≤ 1 / (n : ℝ) * (1 / 2 * (n : ℝ)) := by
        gcongr
        exact hK.trans hn
    _ = 1 / 2 := by field_simp

/-- The midpoint of an edge written as `s(a, b)`. -/
theorem edgeMidpoint_eq {e : Edge} {a b : ℤ × ℤ} (h : e.val = s(a, b)) :
    edgeMidpoint e = midpoint ℝ (toPlane a) (toPlane b) := by
  unfold edgeMidpoint
  rw [h, Sym2.lift_mk]

/-- At scale `n ≥ K_lat` the midpoint of a (translated) edge meeting the radius-ten tube lies in the
radius-eleven
tube of the copy. -/
theorem edgeMidpoint_edgeShift_mem (g : RoadGeometry f) (n : ℕ+) (hn : latticeConstant g ≤ n) {Λ :
Type}
    (c : RoadCopy Λ) (A B : ℝ) {e : Edge} (he : e ∈ nomEdges n g.frame (copyDirection g c) A B) :
    edgeMidpoint (Bridge.edgeShift c.shift e) ∈ copyTube g n c A B := by
  obtain ⟨a, b, hab, t, t', ht', hnorm⟩ := he
  have hadj : grid.Adj a b := by
    have := e.property
    rw [hab] at this
    simpa using this
  have hshift : (Bridge.edgeShift c.shift e).val = s(a + c.shift, b + c.shift) := by
    rw [Bridge.coe_edgeShift, hab]
    rfl
  rw [edgeMidpoint_eq hshift]
  refine ⟨t', ht', ?_⟩
  have hvec : (1 / (n : ℝ)) • midpoint ℝ (toPlane (a + c.shift)) (toPlane (b + c.shift)) -
      copyNominal g n c t' =
      (1 / (n : ℝ)) • (midpoint ℝ (toPlane a) (toPlane b) -
        ((1 - (t : ℝ)) • toPlane a + (t : ℝ) • toPlane b)) +
      ((1 / (n : ℝ)) • ((1 - (t : ℝ)) • toPlane a + (t : ℝ) • toPlane b) -
        t' • copyDirection g c) := by
    simp only [copyNominal, toPlane_add', midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [hvec, map_add]
  have h1 := midpoint_sub_le g hadj t.property.1 t.property.2 n hn
  linarith [norm_add_le (g.frame ((1 / (n : ℝ)) • (midpoint ℝ (toPlane a) (toPlane b) -
        ((1 - (t : ℝ)) • toPlane a + (t : ℝ) • toPlane b))))
    (g.frame ((1 / (n : ℝ)) • ((1 - (t : ℝ)) • toPlane a + (t : ℝ) • toPlane b) - t' • copyDirection
    g c))]

/-- A walk tracking the nominal line of a copy has the midpoints of its edges over a level window in
the
radius-eleven tube of the copy over that window. -/
theorem walk_midpoint_mem (g : RoadGeometry f) (n : ℕ+) (hn : latticeConstant g ≤ n) {Λ : Type}
    (c : RoadCopy Λ) (w : ParametrizedWalk) {A B : ℝ} (hAB : A ≤ B)
    (htrack : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint w u - (1 / (n : ℝ)) • toPlane c.shift -
      w.val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) / 1000)
    {j : ℤ} (hj : j ∈ Finset.Ico ⌊cutParameter w A⌋ ⌈lastParameter w B⌉) :
    midpoint ℝ (toPlane (w.val.1 j)) (toPlane (w.val.1 (j + 1))) ∈ copyTube g n c A B := by
  rw [Finset.mem_Ico] at hj
  obtain ⟨hj1, hj2⟩ := hj
  have hl : cutParameter w A ≤ lastParameter w B := cutParameter_le_lastParameter w hAB
  set u := max (cutParameter w A) (j : ℝ) with hu
  have hju : (j : ℝ) ≤ u := le_max_right _ _
  have hlu : cutParameter w A ≤ u := le_max_left _ _
  have hjr : (j : ℝ) < lastParameter w B := by
    have h1 : (j : ℝ) + 1 ≤ ⌈lastParameter w B⌉ := by exact_mod_cast hj2
    linarith [Int.ceil_lt_add_one (lastParameter w B)]
  have hur : u ≤ lastParameter w B := max_le hl hjr.le
  have hu1 : u < (j : ℝ) + 1 := by
    refine max_lt ?_ (by linarith)
    have h1 : (⌊cutParameter w A⌋ : ℝ) ≤ j := by exact_mod_cast hj1
    linarith [Int.lt_floor_add_one (cutParameter w A)]
  have hfl : ⌊u⌋ = j := Int.floor_eq_iff.mpr ⟨hju, hu1⟩
  have hA : A ≤ w.val.2 u := by
    have := clock_monotone w hlu
    rwa [clock_cutParameter] at this
  have hB : w.val.2 u ≤ B := by
    have := clock_monotone w hur
    rwa [clock_lastParameter] at this
  refine ⟨w.val.2 u, ⟨hA, hB⟩, ?_⟩
  have hadj : grid.Adj (w.val.1 j) (w.val.1 (j + 1)) := w.property.1 j
  have hθ0 : 0 ≤ u - j := sub_nonneg.mpr hju
  have hθ1 : u - j ≤ 1 := by linarith
  have hwp : walkPoint w u =
      (1 - (u - j)) • toPlane (w.val.1 j) + (u - j) • toPlane (w.val.1 (j + 1)) := by
    simp only [walkPoint, hfl]
  have hvec : (1 / (n : ℝ)) • midpoint ℝ (toPlane (w.val.1 j)) (toPlane (w.val.1 (j + 1))) -
      copyNominal g n c (w.val.2 u) =
      (1 / (n : ℝ)) • (midpoint ℝ (toPlane (w.val.1 j)) (toPlane (w.val.1 (j + 1))) - walkPoint w u)
          +
      ((1 / (n : ℝ)) • walkPoint w u - (1 / (n : ℝ)) • toPlane c.shift -
        w.val.2 u • copyDirection g c) := by
    simp only [copyNominal]
    module
  rw [hvec, map_add]
  have h1 := midpoint_sub_le g hadj hθ0 hθ1 n hn
  rw [← hwp] at h1
  have h2 := htrack u
  have hs : (g.s : ℝ) < 1 / 4 := by
    have := (Rat.cast_lt (K := ℝ)).mpr g.s_lt
    simpa using this
  have hs0 : 0 < (g.s : ℝ) := Rat.cast_pos.mpr g.s_pos
  linarith [norm_add_le (g.frame ((1 / (n : ℝ)) • (midpoint ℝ (toPlane (w.val.1 j)) (toPlane
      (w.val.1 (j
  + 1))) -
      walkPoint w u)))
    (g.frame ((1 / (n : ℝ)) • walkPoint w u - (1 / (n : ℝ)) • toPlane c.shift - w.val.2 u •
    copyDirection g c))]

variable {P : Measure Config} [IsProbabilityMeasure P]

/-- The record of a copy walk over a level window is unchanged by merging the world outside the
radius-eleven tube
of the copy over that window. -/
theorem copyWalk_record_eq {g : RoadGeometry f} {n : ℕ+} (hn : latticeConstant g ≤ n)
    (π : RoadPair P g n) {Λ : Type} (c : RoadCopy Λ) {A B : ℝ} (hAB : A ≤ B) (x y : World π.U Λ) :
    roadRecord (copyWalk π c x) A B hAB =
      roadRecord (copyWalk π c (mergeWorld (copyTube g n c A B) x y)) A B hAB := by
  have hω : ∀ e ∈ nomEdges n g.frame (copyDirection g c) A B,
      (mixConfig (stripEdges g n (copyDirection g c) c.shift) x.1 (x.2 c.label).2 ∘
          Bridge.edgeShift c.shift) e =
        (mixConfig (stripEdges g n (copyDirection g c) c.shift)
          (mergeWorld (copyTube g n c A B) x y).1
          ((mergeWorld (copyTube g n c A B) x y).2 c.label).2 ∘ Bridge.edgeShift c.shift) e := by
    intro e he
    have hmid := edgeMidpoint_edgeShift_mem g n hn c A B he
    simp [Function.comp_apply, mixConfig, mergeWorld, hmid]
  have hu : ∀ i : π.U.Index,
      (1 / (n : ℝ)) • π.U.location i ∈ nomTube g.frame (copyDirection g c) A B →
      ((x.2 c.label).1 ∘ π.U.shift c.shift) i =
        (((mergeWorld (copyTube g n c A B) x y).2 c.label).1 ∘ π.U.shift c.shift) i := by
    intro i hi
    obtain ⟨t, ht, hnorm⟩ := hi
    have hmem : π.U.location (π.U.shift c.shift i) ∈ copyTube g n c A B := by
      refine ⟨t, ht, ?_⟩
      have hvec : (1 / (n : ℝ)) • π.U.location (π.U.shift c.shift i) - copyNominal g n c t =
          (1 / (n : ℝ)) • π.U.location i - t • copyDirection g c := by
        rw [π.U.location_shift]
        simp only [copyNominal, smul_add]
        abel
      rw [hvec]
      linarith
    simp [Function.comp_apply, mergeWorld, hmem]
  have hex : ∃ R : AdmissibleRoad P n g.frame (copyDirection g c) ((g.s : ℝ) / 1000) π.U,
      R.rule = cond c.isB π.roadB.rule π.roadA.rule := by
    rcases c with ⟨isB, shift, label⟩
    cases isB
    · exact ⟨π.roadA, rfl⟩
    · exact ⟨π.roadB, rfl⟩
  obtain ⟨R, hR⟩ := hex
  have hρ := roadRecord_eq_of_inputs R hAB
    (mixConfig (stripEdges g n (copyDirection g c) c.shift) x.1 (x.2 c.label).2 ∘
        Bridge.edgeShift c.shift, (x.2 c.label).1 ∘ π.U.shift c.shift)
    (mixConfig (stripEdges g n (copyDirection g c) c.shift)
        (mergeWorld (copyTube g n c A B) x y).1
        ((mergeWorld (copyTube g n c A B) x y).2 c.label).2 ∘ Bridge.edgeShift c.shift,
      ((mergeWorld (copyTube g n c A B) x y).2 c.label).1 ∘ π.U.shift c.shift) hω hu
  simp only [copyWalk, ← hR]
  change roadRecord (translateRoad _ c.shift) A B hAB =
    roadRecord (translateRoad _ c.shift) A B hAB
  rw [roadRecord_translate, roadRecord_translate, hρ]

/-- The copy walks of a world and of its merge with another world along the tube are reindexings of
each other on the
window, and their window edges carry equal physical weights (given tracking of the first walk). -/
theorem copyWalk_windowAgree {g : RoadGeometry f} {n : ℕ+} (hn : latticeConstant g ≤ n)
    (π : RoadPair P g n) {Λ : Type} (c : RoadCopy Λ) {A B : ℝ} (hAB : A < B) (x y : World π.U Λ)
    (htrack : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c x) u -
      (1 / (n : ℝ)) • toPlane c.shift - (copyWalk π c x).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) /
      1000) :
    ∃ κ : ℤ, WindowAgree (copyWalk π c x) (copyWalk π c (mergeWorld (copyTube g n c A B) x y)) x.1
      (mergeWorld (copyTube g n c A B) x y).1 A B κ := by
  refine windowAgree_of_record_eq hAB (copyWalk_record_eq hn π c hAB.le x y) ?_
  intro j hj
  have hmid := walk_midpoint_mem g n hn c (copyWalk π c x) hAB.le htrack hj
  have hem : edgeMidpoint (⟨s((copyWalk π c x).val.1 j, (copyWalk π c x).val.1 (j + 1)),
      (copyWalk π c x).property.1 j⟩ : Edge) ∈ copyTube g n c A B := by
    rw [edgeMidpoint_eq (rfl : (⟨s((copyWalk π c x).val.1 j, (copyWalk π c x).val.1 (j + 1)),
      (copyWalk π c x).property.1 j⟩ : Edge).val = _)]
    exact hmid
  simp [mergeWorld, hem]

/-- The window locality of a copy, given tracking of its walk in the first world (Part V, Sections
4.2 and 4.3).
-/
theorem copyWindow_local_of_tracking {g : RoadGeometry f} {n : ℕ+} (hn : latticeConstant g ≤ n)
    (π : RoadPair P g n) {Λ : Type} (c : RoadCopy Λ) (lo hi : ℝ) (x y : World π.U Λ)
    (htrack : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c x) u -
      (1 / (n : ℝ)) • toPlane c.shift - (copyWalk π c x).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) /
      1000) :
    (∀ (i : ℤ) (j : ℕ), lo ≤ (i : ℝ) → (i : ℝ) + j ≤ hi →
      copyForward π c (mergeWorld (copyTube g n c (lo - 1) (hi + 1)) x y) i j = copyForward π c x i
      j) ∧
    triplesOf f.h n (mergeWorld (copyTube g n c (lo - 1) (hi + 1)) x y).1
        (copyWalk π c (mergeWorld (copyTube g n c (lo - 1) (hi + 1)) x y)) lo hi =
      triplesOf f.h n x.1 (copyWalk π c x) lo hi := by
  by_cases hlh : lo ≤ hi
  · obtain ⟨κ, hκ⟩ :=
      copyWalk_windowAgree hn π c (A := lo - 1) (B := hi + 1) (by linarith) x y htrack
    refine ⟨fun i j hi1 hi2 => ?_, hκ.triples_eq f.h n⟩
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact hκ.forward_cuts f.h n hi1 (by linarith) hi2
  · refine ⟨fun i j hi1 hi2 => ?_, ?_⟩
    · have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      exact absurd (by linarith) hlh
    · have hempty : ∀ (ω : Config) (p : ParametrizedWalk), triplesOf f.h n ω p lo hi = ∅ := by
        intro ω p
        refine Set.eq_empty_of_forall_notMem ?_
        rintro _ ⟨u, hu1, hu2, -⟩
        exact hlh (hu1.trans hu2)
      rw [hempty, hempty]

end AhlbergHoffman.Strict.Improvement.CopyWindowLocal
