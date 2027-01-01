/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Topology

/-! # Momenta, slopes, faces and sectors -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Wind

open Set
open scoped Topology

open scoped Classical in
/-- The type of momenta, functions `Option ι → ℝ`. -/
abbrev Mom (ι : Type) := Option ι → ℝ
open scoped Classical in
/-- The type of slopes, functions `ι → ℝ`. -/
abbrev Slope (ι : Type) := ι → ℝ
open scoped Classical in
/-- The type of faces, continuous linear functionals `Mom ι →L[ℝ] ℝ`. -/
abbrev Face (ι : Type) := Mom ι →L[ℝ] ℝ

variable {ι : Type}

open scoped Classical in
/-- Unit-vertical momentum at a slope. -/
def dir (x : Slope ι) : Mom ι
| none => 1
| some i => x i

open scoped Classical in
@[simp] theorem dir_none (x : Slope ι) : dir x none = 1 := rfl
open scoped Classical in
@[simp] theorem dir_some (x : Slope ι) (i : ι) : dir x (some i) = x i := rfl

open scoped Classical in
/-- The slope `fun i => p (some i) / p none` of the momentum `p`. -/
def slope (p : Mom ι) : Slope ι := fun i => p (some i) / p none

open scoped Classical in
@[simp] theorem slope_dir (x : Slope ι) : slope (dir x) = x := by ext; simp [slope]

open scoped Classical in
theorem smul_dir_slope {p : Mom ι} (h : p none ≠ 0) :
    p none • dir (slope p) = p := by
  ext (_|i) <;> simp [slope, mul_div_cancel₀ _ h]

open scoped Classical in
theorem slope_smul (p : Mom ι) {a : ℝ} (ha : a ≠ 0) :
    slope (a • p) = slope p := by ext; simp [slope, mul_div_mul_left _ _ ha]

open scoped Classical in
theorem dir_mix {a b : ℝ} (h : a + b = 1) (x y : Slope ι) :
    dir (a • x + b • y) = a • dir x + b • dir y := by ext (_|i) <;> simp [h]

open scoped Classical in
@[fun_prop] theorem continuous_dir : Continuous (dir (ι := ι)) :=
  continuous_pi fun
    | none => continuous_const
    | some i => continuous_apply i

open scoped Classical in
theorem continuousAt_slope {p : Mom ι} (hp : p none ≠ 0) :
    ContinuousAt slope p :=
  continuousAt_pi.mpr fun _ => (continuous_apply _).continuousAt.div
    (continuous_apply _).continuousAt hp

variable [Fintype ι]

open scoped Classical in
/-- The coordinate functional on momenta at the index `i`. -/
def coord (i : Option ι) : Face ι := ContinuousLinearMap.proj i

omit [Fintype ι] in
open scoped Classical in
@[simp] theorem coord_apply (i) (p : Mom ι) : coord i p = p i := rfl

open scoped Classical in
/-- The set of slopes `x` with `a (dir x) ≤ 0`. -/
def side (a : Face ι) : Set (Slope ι) := {x | a (dir x) ≤ 0}

open scoped Classical in
/-- Polyhedral region in slope space. -/
def Poly (s : Set (Slope ι)) : Prop :=
  ∃ cuts : Finset (Face ι), ∀ x, x ∈ s ↔ ∀ a ∈ cuts, a (dir x) ≤ 0

namespace Poly

variable {s t : Set (Slope ι)}

omit [Fintype ι] in
open scoped Classical in
theorem univ : Poly (Set.univ : Set (Slope ι)) := ⟨∅, by simp⟩

omit [Fintype ι] in
open scoped Classical in
theorem side (a : Face ι) : Poly (Wind.side a) := ⟨{a}, by simp [Wind.side]⟩

omit [Fintype ι] in
open scoped Classical in
theorem inter (hs : Poly s) (ht : Poly t) : Poly (s ∩ t) := by
  obtain ⟨A,hA⟩ := hs
  obtain ⟨B,hB⟩ := ht
  exact ⟨A∪B, by simp [hA, hB, or_imp, forall_and]⟩

omit [Fintype ι] in
open scoped Classical in
theorem empty : Poly (∅ : Set (Slope ι)) := ⟨{coord none}, by simp⟩

omit [Fintype ι] in
open scoped Classical in
theorem convex (h : Poly s) : Convex ℝ s := by
  obtain ⟨A,hA⟩ := h
  intro x hx y hy a b ha hb hab
  rw [hA] at hx hy ⊢
  intro f hf
  rw [dir_mix hab, map_add, map_smul, map_smul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx _ hf))
    (mul_nonpos_of_nonneg_of_nonpos hb (hy _ hf))

omit [Fintype ι] in
open scoped Classical in
theorem isClosed (h : Poly s) : IsClosed s := by
  obtain ⟨A,hA⟩ := h
  rw [show s = ⋂ a ∈ A, {x | a (dir x) ≤ 0} by ext; simp [hA]]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop)
    continuous_const

omit [Fintype ι] in
open scoped Classical in
theorem iInter {I : Sort*} [Finite I] {s : I → Set (Slope ι)} (h : ∀ i, Poly (s i)) :
    Poly (⋂ i, s i) := by
  let := Fintype.ofFinite (PLift I)
  choose A hA using h
  refine ⟨Finset.univ.biUnion fun i : PLift I => A i.down, ?_⟩
  simp only [mem_iInter, hA, Finset.mem_biUnion, Finset.mem_univ, true_and, PLift.exists,
      forall_exists_index]
  exact fun _ => forall_comm

open scoped Classical in
omit [Fintype ι] in
theorem Icc [Finite ι] (x y : Slope ι) : Poly (Set.Icc x y) := by
  have h : Set.Icc x y = ⋂ i : ι,
      Wind.side (x i • coord none - coord (some i)) ∩
      Wind.side (coord (some i) - y i • coord none) := by
    ext
    simp [Pi.le_def, Wind.side, forall_and]
  rw [h]
  exact iInter fun _ => inter (side _) (side _)

end Poly

open scoped Classical in
/-- Sector of slopes: polytope with nonempty interior. -/
@[ext]
structure Sector (ι : Type) [Fintype ι] where
  /-- The set of slopes forming the sector, a compact polytope with nonempty interior. -/
  carrier : Set (Slope ι)
  poly : Poly carrier
  compact : IsCompact carrier
  solid : (interior carrier).Nonempty

namespace Sector

open scoped Classical in
instance : SetLike (Sector ι) (Slope ι) where
  coe := carrier
  coe_injective _ _ h := Sector.ext h

open scoped Classical in
instance : PartialOrder (Sector ι) := .ofSetLike (Sector ι)

open scoped Classical in
theorem nonempty (K : Sector ι) : (K : Set (Slope ι)).Nonempty :=
  K.solid.mono interior_subset

open scoped Classical in
theorem convex (K : Sector ι) : Convex ℝ (K : Set (Slope ι)) := K.poly.convex

open scoped Classical in
/-- Closed cone extending a sector. -/
def cone (K : Sector ι) : Set (Mom ι) :=
  {p | ∃ r : ℝ, 0 ≤ r ∧ ∃ s ∈ K, p = r • dir s}

variable {K : Sector ι} {p : Mom ι}

open scoped Classical in
theorem nonneg (h : p ∈ K.cone) : 0 ≤ p none := by
  obtain ⟨r,hr,s,_,rfl⟩ := h
  simpa

open scoped Classical in
theorem eq_zero (h : p ∈ K.cone) (e : p none = 0) : p = 0 := by
  obtain ⟨r,hr,s,_,rfl⟩ := h
  simp at e
  simp [e]

open scoped Classical in
theorem cone_iff (h : 0 < p none) : p ∈ K.cone ↔ slope p ∈ K := by
  constructor
  · rintro ⟨r,hr,s,hs,rfl⟩
    simp at h
    rwa [slope_smul _ h.ne', slope_dir]
  · exact fun hs => ⟨_, h.le, _, hs, (smul_dir_slope h.ne').symm⟩

open scoped Classical in
@[simp] theorem zero_mem_cone (K : Sector ι) : 0 ∈ K.cone := by
  obtain ⟨s,hs⟩ := K.nonempty
  exact ⟨0, le_rfl, _, hs, by simp⟩

open scoped Classical in
@[simp] theorem dir_mem_cone (s) : dir s ∈ K.cone ↔ s ∈ K := by
  rw [cone_iff (by simp), slope_dir]

open scoped Classical in
theorem smul {r : ℝ} (hr : 0 ≤ r) (hp : p ∈ K.cone) : r • p ∈ K.cone := by
  obtain ⟨t,ht,s,hs,rfl⟩ := hp
  exact ⟨_, mul_nonneg hr ht, _, hs, (mul_smul ..).symm⟩

open scoped Classical in
theorem cone_mono {L : Sector ι} (h : K ≤ L) : K.cone ⊆ L.cone := by
  rintro _ ⟨r,hr,s,hs,rfl⟩
  exact ⟨r,hr,s,IsMemLE.le_iff_mem_imp_mem.mp h hs,rfl⟩

open scoped Classical in
/-- The sector whose carrier is the closed box `Icc x y` for strictly ordered corners `x < y`. -/
def box (x y : Slope ι) (h : ∀ i, x i < y i) : Sector ι where
  carrier := Icc x y
  poly := .Icc _ _
  compact := isCompact_Icc
  solid := by
    rw [← pi_univ_Icc, interior_pi_set (by simp)]
    refine ⟨fun i => (x i + y i)/2, ?_⟩
    intro i _
    simp only [interior_Icc]
    exact ⟨by linarith only [h i], by linarith only [h i]⟩

open scoped Classical in
@[simp] theorem coe_box (x y : Slope ι) (h) :
    (box x y h : Set (Slope ι)) = Icc x y := rfl

open scoped Classical in
instance : Nonempty (Sector ι) := ⟨box 0 1 (fun _ => zero_lt_one)⟩

end Sector
end OAI.NumberTheory.EllipticRank.Wind
