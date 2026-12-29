/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqCube

/-!
# A quotient presentation of the boundary of the sup-norm disk

In unit-square coordinates the arcs run from (0,0) to (1,1) along opposite
sides of the diagonal. Their only identifications occur at the endpoints.
-/

@[expose] public section

open Set Metric Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Period
open TwoSphere

/-- The boundary sphere of the two-dimensional coordinate disk. -/
abbrev S := Metric.sphere (0 : Fin 2 → ℝ) 1

theorem high_mem (t : I) : min 1 (2 * (t : ℝ)) ∈ I :=
  ⟨le_min zero_le_one (by linarith [t.property.1]),min_le_left _ _⟩

theorem low_mem (t : I) : max 0 (2 * (t : ℝ) - 1) ∈ I :=
  ⟨le_max_left _ _,max_le zero_le_one (by linarith [t.property.2])⟩

/-- Advance from zero to one on the first half of the interval and hold at one thereafter. -/
def high (t : I) : I := ⟨min 1 (2 * (t : ℝ)),high_mem t⟩

/-- Hold at zero on the first half of the interval and advance to one thereafter. -/
def low (t : I) : I := ⟨max 0 (2 * (t : ℝ) - 1),low_mem t⟩

theorem continuous_high : Continuous high :=
  (continuous_const.min (continuous_const.mul continuous_subtypeVal)).subtype_mk _

theorem continuous_low : Continuous low :=
  (continuous_const.max ((continuous_const.mul continuous_subtypeVal).sub
    continuous_const)).subtype_mk _

theorem extreme (t : I) : high t = 1 ∨ low t = 0 := by
  rcases le_total 1 (2 * (t : ℝ)) with h | h
  · exact Or.inl (Subtype.ext (min_eq_left h))
  · exact Or.inr (Subtype.ext (max_eq_left (sub_nonpos.mpr h)))

theorem sum_coords (t : I) : (high t : ℝ) + (low t : ℝ) = 2 * t := by
  change min 1 (2 * (t : ℝ)) + max 0 (2 * (t : ℝ) - 1) = _
  rcases le_total 1 (2 * (t : ℝ)) with h | h
  · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h)]
    ring

theorem param (u v : I) (h : u = 1 ∨ v = 0) : ∃ t : I, high t = u ∧ low t = v := by
  let t : I := ⟨((u : ℝ) + v) / 2, by
    exact ⟨by linarith [u.property.1,v.property.1], by linarith [u.property.2,v.property.2]⟩⟩
  have he : 2 * (t : ℝ) = (u : ℝ) + v := by dsimp [t]; ring
  refine ⟨t,Subtype.ext ?_,Subtype.ext ?_⟩
  · change min 1 (2 * (t : ℝ)) = _
    rw [he]
    rcases h with rfl | rfl
    · exact min_eq_left (by simp [v.property.1])
    · simpa only [Set.Icc.coe_zero,add_zero] using min_eq_right u.property.2
  · change max 0 (2 * (t : ℝ) - 1) = _
    rw [he]
    rcases h with rfl | rfl
    · rw [Set.Icc.coe_one,add_sub_cancel_left,max_eq_right v.property.1]
    · rw [Set.Icc.coe_zero,add_zero,max_eq_left (sub_nonpos.mpr u.property.2)]

/-- Package two unit-interval coordinates as a square point. -/
def pair (u v : I) : Square 2 := fun i => if i = 0 then u else v

theorem pair_surj (z : Square 2) : pair (z 0) (z 1) = z := by
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl

theorem pair_continuous {Z : Type*} [TopologicalSpace Z] {f g : Z → I}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun z => pair (f z) (g z)) := by
  apply continuous_pi
  intro i
  by_cases h : i = 0
  · simpa only [pair,h,ite_true] using hf
  · simpa only [pair,h,ite_false] using hg

/-- Traverse the first two sides of the boundary square. -/
def first : C(I,S) where
  toFun t := ⟨(pack (pair (high t) (low t))).val, by
    apply pack_rim
    rcases extreme t with h|h
    · exact ⟨0,Or.inr h⟩
    · exact ⟨1,Or.inl h⟩⟩
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    have h := continuous_subtypeVal.comp
      (pack.continuous.comp (pair_continuous continuous_high continuous_low))
    exact h

/-- Traverse the other two sides of the boundary square. -/
def second : C(I,S) where
  toFun t := ⟨(pack (pair (low t) (high t))).val, by
    apply pack_rim
    rcases extreme t with h|h
    · exact ⟨1,Or.inr h⟩
    · exact ⟨0,Or.inl h⟩⟩
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    have h := continuous_subtypeVal.comp
      (pack.continuous.comp (pair_continuous continuous_low continuous_high))
    exact h

theorem first_zero : first 0 = second 0 := by
  have he : high 0 = low 0 := Subtype.ext (by norm_num [high,low])
  apply Subtype.ext
  change (pack (pair (high 0) (low 0))).val = (pack (pair (low 0) (high 0))).val
  rw [he]

theorem first_one : first 1 = second 1 := by
  have he : high 1 = low 1 := Subtype.ext (by norm_num [high,low])
  apply Subtype.ext
  change (pack (pair (high 1) (low 1))).val = (pack (pair (low 1) (high 1))).val
  rw [he]

/-- Read the common interval parameter of the two boundary arcs. -/
def time (z : S) : ℝ :=
  (unpack (rimMap z) 0 : ℝ) + (unpack (rimMap z) 1 : ℝ)

theorem read_first (t : I) : unpack (rimMap (first t)) = pair (high t) (low t) :=
  unpack_pack _

theorem read_second (t : I) : unpack (rimMap (second t)) = pair (low t) (high t) :=
  unpack_pack _

theorem time_first (t : I) : time (first t) = 2 * t := by
  rw [time,read_first]
  exact sum_coords t

theorem time_second (t : I) : time (second t) = 2 * t := by
  rw [time,read_second,add_comm]
  exact sum_coords t

theorem overlap (t : I) (he : first t = second t) : t = 0 ∨ t = 1 := by
  have h : high t = low t :=
    congrFun ((read_first t).symm.trans ((congrArg (fun z => unpack (rimMap z)) he).trans
      (read_second t))) 0
  have ht := sum_coords t
  rcases extreme t with he | he
  · right
    rw [← h,he,Set.Icc.coe_one] at ht
    apply Subtype.ext
    rw [Set.Icc.coe_one]
    linarith
  · left
    rw [h,he,Set.Icc.coe_zero] at ht
    apply Subtype.ext
    rw [Set.Icc.coe_zero]
    linarith

/-- Map the disjoint union of the two parametrized arcs to the full boundary. -/
def arcs : C(I ⊕ I,S) :=
  ⟨Sum.elim first second, continuous_sum_dom.mpr ⟨first.continuous,second.continuous⟩⟩

theorem arcs_quotient : IsQuotientMap arcs := by
  apply IsQuotientMap.of_surjective_continuous _ arcs.continuous
  intro z
  let q := unpack (rimMap z)
  have he : pack (pair (q 0) (q 1)) = rimMap z := by
    rw [pair_surj]
    exact pack_unpack _
  have hx : (q 0 = 1 ∨ q 1 = 0) ∨ (q 1 = 1 ∨ q 0 = 0) := by
    obtain ⟨i,hi⟩ := unpack_rim (x := rimMap z) z.property
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact hi.elim (fun h => .inr (.inr h)) (fun h => .inl (.inl h))
    · exact hi.elim (fun h => .inl (.inr h)) (fun h => .inr (.inl h))
  rcases hx with h|h
  · obtain ⟨t,hu,hv⟩ := param _ _ h
    refine ⟨Sum.inl t,Subtype.ext ?_⟩
    change (pack (pair (high t) (low t))).val = _
    rw [hu,hv,he]
    rfl
  · obtain ⟨t,hu,hv⟩ := param _ _ h
    refine ⟨Sum.inr t,Subtype.ext ?_⟩
    change (pack (pair (low t) (high t))).val = _
    rw [hu,hv,he]
    rfl

theorem glue {Y : Type*} [TopologicalSpace Y] (u v : C(I, Y))
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    ∃ g : C(S,Y), (∀ t, g (first t) = u t) ∧ (∀ t, g (second t) = v t) := by
  let data : C(I ⊕ I,Y) :=
    ⟨Sum.elim u v,continuous_sum_dom.mpr ⟨u.continuous,v.continuous⟩⟩
  have cross (s t : I) (h : first s = second t) : u s = v t := by
    have hh := congrArg time h
    rw [time_first,time_second] at hh
    have he : s = t := Subtype.ext (by linarith)
    subst t
    rcases overlap s h with rfl|rfl
    · exact h0
    · exact h1
  have fact : Function.FactorsThrough data arcs := by
    rintro (s | s) (t | t) h
    · have hh := congrArg time (show first s = first t from h)
      rw [time_first,time_first] at hh
      exact congrArg u (Subtype.ext (by linarith))
    · exact cross s t h
    · exact (cross t s h.symm).symm
    · have hh := congrArg time (show second s = second t from h)
      rw [time_second,time_second] at hh
      exact congrArg v (Subtype.ext (by linarith))
  exact ⟨arcs_quotient.lift data fact,
    fun t => DFunLike.congr_fun (arcs_quotient.lift_comp data fact) (.inl t),
    fun t => DFunLike.congr_fun (arcs_quotient.lift_comp data fact) (.inr t)⟩

end WhiteheadDirect.Period
