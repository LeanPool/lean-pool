/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Directions Determined by Functions over Finite Fields: Definitions and Basic API

Let `F` be a field and `f : F → F` a function. The graph `{(x, f x) | x : F}` in the affine plane
`F × F` determines a set of affine directions `FiniteField.directionSet f` consisting of all slopes
`(f x - f y) / (x - y)` for distinct `x, y : F`. For each slope `d : F` and intercept `c : F`,
`FiniteField.lineIntersectionCount f d c` counts the points `(x, f x)` on the line `y = d * x + c`.

When `F` is finite of characteristic `p = ringChar F`, `FiniteField.HasLineMultiplicityDvd s f`
asserts that every line with slope in `directionSet f` intersects the graph of `f` in a multiple
of `s` points, and `FiniteField.IsMaxDirectionPrimePow e f` characterizes the unique maximal
exponent `e` with `HasLineMultiplicityDvd (p ^ e) f`. Finally,
`FiniteField.IsSubfieldLinearGraph K f` expresses that `f` is `K`-linear for a subfield `K ≤ F`,
equivalently that the graph `{(x, f x) | x : F}` is a `K`-vector subspace of `F × F`.

## Main declarations

* `FiniteField.directionSet`: the set of slopes `(f x - f y) / (x - y)` for `x ≠ y`.
* `FiniteField.lineIntersectionCount`: the number of `x : F` with `f x - d * x = c`.
* `FiniteField.HasLineMultiplicityDvd`: divisibility of all line intersection counts along
  determined directions by a natural number `s`.
* `FiniteField.IsMaxDirectionPrimePow`: maximality of the exponent `e` with
  `HasLineMultiplicityDvd (ringChar F ^ e) f`.
* `FiniteField.existsUnique_isMaxDirectionPrimePow`: existence and uniqueness of the maximal
  prime-power exponent `e` over a finite field, together with the upper bound
  `e ≤ Module.finrank (ZMod (ringChar F)) F`.
* `FiniteField.IsSubfieldLinearGraph`: `K`-linearity of `f` for a subfield `K : Subfield F`,
  characterized equivalently by the graph being a `K`-submodule of `F × F`.
-/

@[expose] public section

namespace FiniteField

section General

variable {F : Type*} [Field F]

/-- The set of affine directions (slopes) determined by the graph of a function `f : F → F`:
`d ∈ directionSet f` iff there exist distinct `x, y : F` with `(f x - f y) / (x - y) = d`. -/
def directionSet (f : F → F) : Set F :=
  {d : F | ∃ x y : F, x ≠ y ∧ (f x - f y) / (x - y) = d}

/-- Definitional unfolding of `FiniteField.directionSet`. -/
theorem directionSet_def (f : F → F) :
    directionSet f = {d : F | ∃ x y : F, x ≠ y ∧ (f x - f y) / (x - y) = d} := rfl

/-- Membership in `FiniteField.directionSet f`. -/
@[simp, grind =]
theorem mem_directionSet {f : F → F} {d : F} :
    d ∈ directionSet f ↔ ∃ x y : F, x ≠ y ∧ (f x - f y) / (x - y) = d := Iff.rfl

/-- A slope `d` belongs to `directionSet f` iff the function `x ↦ f x - d * x` takes the same value
at two distinct points. -/
theorem mem_directionSet_iff_exists_eq {f : F → F} {d : F} :
    d ∈ directionSet f ↔ ∃ x y : F, x ≠ y ∧ f x - d * x = f y - d * y := by
  simp only [mem_directionSet]
  refine exists₂_congr fun x y ↦ and_congr_right fun hxy ↦ ?_
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  rw [div_eq_iff hsub]
  constructor <;> intro h <;> linear_combination h

/-- A slope `d` is not determined by `f` iff `x ↦ f x - d * x` is injective. -/
theorem notMem_directionSet_iff_injective {f : F → F} {d : F} :
    d ∉ directionSet f ↔ Function.Injective (fun x : F ↦ f x - d * x) := by
  rw [mem_directionSet_iff_exists_eq]
  push Not
  constructor
  · intro h x y hxy
    by_contra hne
    exact h x y hne hxy
  · intro h x y hne hxy
    exact hne (h hxy)

/-- Every function on a field determines at least one direction (since `0 ≠ 1`). -/
theorem directionSet_nonempty (f : F → F) : (directionSet f).Nonempty :=
  ⟨(f 1 - f 0) / (1 - 0), 1, 0, one_ne_zero, rfl⟩

/-- An affine linear function `x ↦ m * x + b` determines the unique direction `{m}`. -/
@[simp]
theorem directionSet_affine_linear (m b : F) :
    directionSet (fun x : F ↦ m * x + b) = {m} := by
  ext d
  simp only [mem_directionSet, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    rw [div_eq_iff hsub]
    ring
  · rintro rfl
    refine ⟨1, 0, one_ne_zero, ?_⟩
    simp

/-- A constant function determines only the direction `0`. -/
@[simp]
theorem directionSet_const (b : F) : directionSet (fun _ : F ↦ b) = {0} := by
  simpa using directionSet_affine_linear (0 : F) b

/-- The number of points `(x, f x)` on the graph of `f` lying on the affine line `y = d * x + c`,
defined as the `Set.ncard` of `{x : F | f x - d * x = c}`. -/
noncomputable def lineIntersectionCount (f : F → F) (d c : F) : ℕ :=
  {x : F | f x - d * x = c}.ncard

/-- Definitional unfolding of `FiniteField.lineIntersectionCount`. -/
theorem lineIntersectionCount_def (f : F → F) (d c : F) :
    lineIntersectionCount f d c = {x : F | f x - d * x = c}.ncard := rfl

/-- `HasLineMultiplicityDvd s f` holds when every line with slope in `directionSet f` meets the
graph of `f` in a number of points divisible by `s`. -/
def HasLineMultiplicityDvd (s : ℕ) (f : F → F) : Prop :=
  ∀ d ∈ directionSet f, ∀ c : F, s ∣ lineIntersectionCount f d c

/-- Definitional unfolding of `FiniteField.HasLineMultiplicityDvd`. -/
theorem hasLineMultiplicityDvd_def (s : ℕ) (f : F → F) :
    HasLineMultiplicityDvd s f =
      ∀ d ∈ directionSet f, ∀ c : F, s ∣ lineIntersectionCount f d c := rfl

/-- Equivalence characterization of `FiniteField.HasLineMultiplicityDvd`. -/
@[simp, grind =]
theorem hasLineMultiplicityDvd_iff {s : ℕ} {f : F → F} :
    HasLineMultiplicityDvd s f ↔
      ∀ d ∈ directionSet f, ∀ c : F, s ∣ lineIntersectionCount f d c := Iff.rfl

/-- Every function trivially satisfies `HasLineMultiplicityDvd 1 f`. -/
theorem hasLineMultiplicityDvd_one (f : F → F) : HasLineMultiplicityDvd 1 f :=
  fun _ _ _ ↦ one_dvd _

/-- `HasLineMultiplicityDvd` is downward closed under divisibility. -/
theorem hasLineMultiplicityDvd_of_dvd {s s' : ℕ} {f : F → F}
    (hdvd : s' ∣ s) (h : HasLineMultiplicityDvd s f) : HasLineMultiplicityDvd s' f :=
  fun d hd c ↦ dvd_trans hdvd (h d hd c)

/-- `IsMaxDirectionPrimePow e f` states that `e` is the largest natural number such that
`ringChar F ^ e` divides every line intersection count along every direction determined by `f`. -/
def IsMaxDirectionPrimePow (e : ℕ) (f : F → F) : Prop :=
  HasLineMultiplicityDvd (ringChar F ^ e) f ∧
    ∀ e' : ℕ, HasLineMultiplicityDvd (ringChar F ^ e') f → e' ≤ e

/-- Definitional unfolding of `FiniteField.IsMaxDirectionPrimePow`. -/
theorem isMaxDirectionPrimePow_def (e : ℕ) (f : F → F) :
    IsMaxDirectionPrimePow e f =
      (HasLineMultiplicityDvd (ringChar F ^ e) f ∧
        ∀ e' : ℕ, HasLineMultiplicityDvd (ringChar F ^ e') f → e' ≤ e) := rfl

/-- Equivalence characterization of `FiniteField.IsMaxDirectionPrimePow`. -/
@[simp, grind =]
theorem isMaxDirectionPrimePow_iff {e : ℕ} {f : F → F} :
    IsMaxDirectionPrimePow e f ↔
      HasLineMultiplicityDvd (ringChar F ^ e) f ∧
        ∀ e' : ℕ, HasLineMultiplicityDvd (ringChar F ^ e') f → e' ≤ e := Iff.rfl

/-- Uniqueness of the maximal prime-power exponent in `IsMaxDirectionPrimePow`. -/
theorem IsMaxDirectionPrimePow.unique {e₁ e₂ : ℕ} {f : F → F}
    (h₁ : IsMaxDirectionPrimePow e₁ f) (h₂ : IsMaxDirectionPrimePow e₂ f) : e₁ = e₂ :=
  le_antisymm (h₂.2 e₁ h₁.1) (h₁.2 e₂ h₂.1)

/-- Affine transformation `f ↦ a * f + b * id + c` transforms `directionSet f` by
`d ↦ a * d + b`. -/
theorem directionSet_affine (a b c : F) (f : F → F) :
    directionSet (fun x ↦ a * f x + b * x + c) = (fun d ↦ a * d + b) '' directionSet f := by
  ext d
  simp only [mem_directionSet, Set.mem_image]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    refine ⟨(f x - f y) / (x - y), ⟨x, y, hxy, rfl⟩, ?_⟩
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    field_simp [hsub]
    ring
  · rintro ⟨d₀, ⟨x, y, hxy, rfl⟩, rfl⟩
    refine ⟨x, y, hxy, ?_⟩
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    field_simp [hsub]
    ring

/-- The number of directions is invariant under affine shear/scaling `f ↦ a * f + b * id + c` with
`a ≠ 0`. -/
theorem ncard_directionSet_affine {a : F} (ha : a ≠ 0) (b c : F) (f : F → F) :
    (directionSet (fun x ↦ a * f x + b * x + c)).ncard = (directionSet f).ncard := by
  rw [directionSet_affine a b c f]
  refine Set.ncard_image_of_injective _ ?_
  intro d₁ d₂ h
  exact mul_left_cancel₀ ha (add_right_cancel h)

/-- Line intersection counts transform equivariantly under `f ↦ a * f + b * id + c` for `a ≠ 0`. -/
theorem lineIntersectionCount_affine {a : F} (ha : a ≠ 0) (b c d t : F) (f : F → F) :
    lineIntersectionCount (fun x ↦ a * f x + b * x + c) (a * d + b) (a * t + c) =
      lineIntersectionCount f d t := by
  simp only [lineIntersectionCount]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    have h' : a * (f x - d * x) = a * t := by linear_combination h
    exact mul_left_cancel₀ ha h'
  · intro h
    linear_combination a * h

/-- `HasLineMultiplicityDvd s` is invariant under affine transformations `f ↦ a * f + b * id + c`
with `a ≠ 0`. -/
theorem hasLineMultiplicityDvd_affine {a : F} (ha : a ≠ 0) (b c : F) {s : ℕ} {f : F → F} :
    HasLineMultiplicityDvd s (fun x ↦ a * f x + b * x + c) ↔ HasLineMultiplicityDvd s f := by
  simp only [hasLineMultiplicityDvd_iff, directionSet_affine a b c f, Set.forall_mem_image]
  constructor
  · intro h d hd t
    simpa [lineIntersectionCount_affine ha b c d t f] using h hd (a * t + c)
  · intro h d hd u
    have hu : a * ((u - c) / a) + c = u := by field_simp [ha]; ring
    rw [← hu, lineIntersectionCount_affine ha b c d ((u - c) / a) f]
    exact h d hd ((u - c) / a)

/-- `IsMaxDirectionPrimePow e` is invariant under affine transformations `f ↦ a * f + b * id + c`
with `a ≠ 0`. -/
theorem isMaxDirectionPrimePow_affine {a : F} (ha : a ≠ 0) (b c : F) {e : ℕ} {f : F → F} :
    IsMaxDirectionPrimePow e (fun x ↦ a * f x + b * x + c) ↔ IsMaxDirectionPrimePow e f := by
  simp only [isMaxDirectionPrimePow_iff, hasLineMultiplicityDvd_affine ha b c]

/-- Precomposition by an invertible affine map `x ↦ a * x + b` (`a ≠ 0`) scales `directionSet`
by `a`. -/
theorem directionSet_comp_affine {a : F} (ha : a ≠ 0) (b : F) (f : F → F) :
    directionSet (fun x ↦ f (a * x + b)) = (fun d ↦ a * d) '' directionSet f := by
  ext d
  simp only [mem_directionSet, Set.mem_image]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    have hxy' : a * x + b ≠ a * y + b := fun h ↦ hxy (mul_left_cancel₀ ha (add_right_cancel h))
    refine ⟨(f (a * x + b) - f (a * y + b)) / ((a * x + b) - (a * y + b)),
      ⟨a * x + b, a * y + b, hxy', rfl⟩, ?_⟩
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hsub' : a * x + b - (a * y + b) = a * (x - y) := by ring
    rw [hsub']
    field_simp [ha, hsub]
  · rintro ⟨d₀, ⟨u, v, huv, rfl⟩, rfl⟩
    let x := (u - b) / a
    let y := (v - b) / a
    have hx : a * x + b = u := by dsimp [x]; field_simp [ha]; ring
    have hy : a * y + b = v := by dsimp [y]; field_simp [ha]; ring
    have hxy : x ≠ y := by
      intro h
      exact huv (by rw [← hx, ← hy, h])
    refine ⟨x, y, hxy, ?_⟩
    rw [hx, hy]
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hsub' : u - v = a * (x - y) := by rw [← hx, ← hy]; ring
    rw [hsub']
    field_simp [ha, hsub]

/-- `IsSubfieldLinearGraph K f` asserts that `f : F → F` is additive and `K`-homogeneous for a
subfield `K : Subfield F` (so its graph `{(x, f x) | x : F}` is a `K`-subspace of `F × F`). -/
def IsSubfieldLinearGraph (K : Subfield F) (f : F → F) : Prop :=
  (∀ x y : F, f (x + y) = f x + f y) ∧ (∀ c ∈ K, ∀ x : F, f (c * x) = c * f x)

/-- Definitional unfolding of `FiniteField.IsSubfieldLinearGraph`. -/
theorem isSubfieldLinearGraph_def (K : Subfield F) (f : F → F) :
    IsSubfieldLinearGraph K f =
      ((∀ x y : F, f (x + y) = f x + f y) ∧ (∀ c ∈ K, ∀ x : F, f (c * x) = c * f x)) := rfl

/-- Equivalence characterization of `FiniteField.IsSubfieldLinearGraph`. -/
@[simp, grind =]
theorem isSubfieldLinearGraph_iff {K : Subfield F} {f : F → F} :
    IsSubfieldLinearGraph K f ↔
      (∀ x y : F, f (x + y) = f x + f y) ∧ (∀ c ∈ K, ∀ x : F, f (c * x) = c * f x) := Iff.rfl

/-- Any `K`-linear function maps `0` to `0`. -/
theorem IsSubfieldLinearGraph.map_zero {K : Subfield F} {f : F → F}
    (hf : IsSubfieldLinearGraph K f) : f 0 = 0 := by
  have h := hf.2 0 K.zero_mem 0
  simpa using h

/-- Package a function satisfying `IsSubfieldLinearGraph K f` as a `K`-linear map `F →ₗ[K] F`. -/
def IsSubfieldLinearGraph.toLinearMap {K : Subfield F} {f : F → F}
    (hf : IsSubfieldLinearGraph K f) : F →ₗ[K] F where
  toFun := f
  map_add' := hf.1
  map_smul' c x := hf.2 c.val c.property x

/-- Evaluation of `IsSubfieldLinearGraph.toLinearMap`. -/
@[simp, grind =]
theorem IsSubfieldLinearGraph.toLinearMap_apply {K : Subfield F} {f : F → F}
    (hf : IsSubfieldLinearGraph K f) (x : F) : hf.toLinearMap x = f x := rfl

/-- `IsSubfieldLinearGraph K f` holds if and only if the graph `{(x, f x) | x : F}` is the
underlying set of a `K`-submodule of `F × F`. -/
theorem isSubfieldLinearGraph_iff_exists_submodule (K : Subfield F) (f : F → F) :
    IsSubfieldLinearGraph K f ↔
      ∃ U : Submodule K (F × F), (U : Set (F × F)) = {p : F × F | p.2 = f p.1} := by
  constructor
  · intro hf
    refine ⟨{
      carrier := {p : F × F | p.2 = f p.1}
      add_mem' := by
        rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h₁ h₂
        change y₁ + y₂ = f (x₁ + x₂)
        change y₁ = f x₁ at h₁
        change y₂ = f x₂ at h₂
        rw [h₁, h₂, hf.1]
      zero_mem' := by
        change (0 : F) = f 0
        exact hf.map_zero.symm
      smul_mem' := by
        rintro ⟨c, hc⟩ ⟨x, y⟩ h
        change c * y = f (c * x)
        change y = f x at h
        rw [h, hf.2 c hc x]
    }, rfl⟩
  · rintro ⟨U, hU⟩
    have hmem : ∀ x : F, (x, f x) ∈ U := fun x ↦ by
      rw [← SetLike.mem_coe, hU]
      rfl
    constructor
    · intro x y
      have hadd : (x + y, f x + f y) ∈ U := U.add_mem (hmem x) (hmem y)
      rw [← SetLike.mem_coe, hU] at hadd
      exact hadd.symm
    · intro c hc x
      have hsmul : (c * x, c * f x) ∈ U := U.smul_mem ⟨c, hc⟩ (hmem x)
      rw [← SetLike.mem_coe, hU] at hsmul
      exact hsmul.symm

end General

section Finite

variable {F : Type*} [Field F] [Finite F]

omit [Finite F] in
/-- Over a finite field, the line intersection counts along any fixed slope `d` sum to `Nat.card F`.
-/
theorem sum_lineIntersectionCount [Fintype F] (f : F → F) (d : F) :
    ∑ c : F, lineIntersectionCount f d c = Nat.card F := by
  classical
  have hterm : ∀ c : F, lineIntersectionCount f d c =
      (Finset.univ.filter fun x : F ↦ f x - d * x = c).card := by
    intro c
    rw [lineIntersectionCount, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  simp_rw [hterm]
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion (fun c : F ↦ Finset.univ.filter fun x : F ↦ f x - d * x = c) =
        Finset.univ := by
      ext x
      simp
    rw [huniv, Finset.card_univ, Nat.card_eq_fintype_card]
  · intro c₁ _ c₂ _ hne
    change Disjoint (Finset.univ.filter fun x : F ↦ f x - d * x = c₁)
      (Finset.univ.filter fun x : F ↦ f x - d * x = c₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)

/-- Over a finite field, if `d ∉ directionSet f`, then every line of slope `d` meets the graph of
`f` in exactly `1` point. -/
theorem lineIntersectionCount_eq_one_of_notMem_directionSet {f : F → F} {d : F}
    (hd : d ∉ directionSet f) (c : F) : lineIntersectionCount f d c = 1 := by
  have hinj : Function.Injective (fun x : F ↦ f x - d * x) :=
    notMem_directionSet_iff_injective.mp hd
  have hbij : Function.Bijective (fun x : F ↦ f x - d * x) :=
    Finite.injective_iff_bijective.mp hinj
  obtain ⟨x₀, hx₀⟩ := hbij.2 c
  have hset : {x : F | f x - d * x = c} = {x₀} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ hinj (h.trans hx₀.symm), fun h ↦ h ▸ hx₀⟩
  rw [lineIntersectionCount, hset, Set.ncard_singleton]

/-- Over a finite field, `d ∈ directionSet f` iff some line of slope `d` meets the graph of `f` in
at least `2` points. -/
theorem mem_directionSet_iff_exists_two_le_lineIntersectionCount {f : F → F} {d : F} :
    d ∈ directionSet f ↔ ∃ c : F, 2 ≤ lineIntersectionCount f d c := by
  constructor
  · intro hd
    obtain ⟨x, y, hxy, heq⟩ := mem_directionSet_iff_exists_eq.mp hd
    refine ⟨f x - d * x, ?_⟩
    have hsub : ({x, y} : Set F) ⊆ {z : F | f z - d * z = f x - d * x} := by
      intro z hz
      rcases hz with rfl | rfl
      · rfl
      · exact heq.symm
    have hpair : ({x, y} : Set F).ncard = 2 := Set.ncard_pair hxy
    rw [lineIntersectionCount, ← hpair]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  · rintro ⟨c, hc⟩
    by_contra hnot
    rw [lineIntersectionCount_eq_one_of_notMem_directionSet hnot c] at hc
    omega

/-- Over a finite field, if `HasLineMultiplicityDvd s f`, then `s ∣ Nat.card F`. -/
theorem hasLineMultiplicityDvd_dvd_natCard {s : ℕ} {f : F → F}
    (h : HasLineMultiplicityDvd s f) : s ∣ Nat.card F := by
  let _ := Fintype.ofFinite F
  obtain ⟨d, hd⟩ := directionSet_nonempty f
  rw [← sum_lineIntersectionCount f d]
  exact Finset.dvd_sum fun c _ ↦ h d hd c

/-- Over a finite field, any `s` with `HasLineMultiplicityDvd s f` satisfies `s ≤ Nat.card F`. -/
theorem hasLineMultiplicityDvd_le_natCard {s : ℕ} {f : F → F}
    (h : HasLineMultiplicityDvd s f) : s ≤ Nat.card F :=
  Nat.le_of_dvd Nat.card_pos (hasLineMultiplicityDvd_dvd_natCard h)

/-- Over a finite field `F` of characteristic `p` with `Nat.card F = p ^ h`, any exponent `e` with
`HasLineMultiplicityDvd (p ^ e) f` satisfies `e ≤ h`. -/
theorem le_of_hasLineMultiplicityDvd_pow {e h : ℕ} {f : F → F}
    (hcard : Nat.card F = ringChar F ^ h) (he : HasLineMultiplicityDvd (ringChar F ^ e) f) :
    e ≤ h := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hdvd : ringChar F ^ e ∣ ringChar F ^ h := by
    rw [← hcard]
    exact hasLineMultiplicityDvd_dvd_natCard he
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd

/-- Over a finite field `F` equipped with its prime-field algebra `[Algebra (ZMod (ringChar F)) F]`,
any exponent `e` with `HasLineMultiplicityDvd (ringChar F ^ e) f` satisfies
`e ≤ Module.finrank (ZMod (ringChar F)) F`. -/
theorem le_finrank_of_hasLineMultiplicityDvd_pow [Algebra (ZMod (ringChar F)) F]
    {e : ℕ} {f : F → F} (he : HasLineMultiplicityDvd (ringChar F ^ e) f) :
    e ≤ Module.finrank (ZMod (ringChar F)) F := by
  have hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have hcard : Nat.card F = ringChar F ^ Module.finrank (ZMod (ringChar F)) F := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod (ringChar F)) (V := F), Nat.card_zmod]
  exact le_of_hasLineMultiplicityDvd_pow hcard he

/-- In particular, the maximal prime-power exponent `e` satisfies
`e ≤ Module.finrank (ZMod (ringChar F)) F`. -/
theorem isMaxDirectionPrimePow_le_finrank [Algebra (ZMod (ringChar F)) F]
    {e : ℕ} {f : F → F} (h : IsMaxDirectionPrimePow e f) :
    e ≤ Module.finrank (ZMod (ringChar F)) F :=
  le_finrank_of_hasLineMultiplicityDvd_pow h.1

/-- Over a finite field, every function `f : F → F` admits a unique maximal exponent `e : ℕ`
satisfying `IsMaxDirectionPrimePow e f`. -/
theorem existsUnique_isMaxDirectionPrimePow (f : F → F) :
    ∃! e : ℕ, IsMaxDirectionPrimePow e f := by
  classical
  let _ := Fintype.ofFinite F
  obtain ⟨h, _, hcard⟩ := FiniteField.card F (ringChar F)
  have hcard' : Nat.card F = ringChar F ^ (h : ℕ) := by
    rw [Nat.card_eq_fintype_card]
    exact hcard
  let S : Finset ℕ :=
    (Finset.range ((h : ℕ) + 1)).filter fun e ↦ HasLineMultiplicityDvd (ringChar F ^ e) f
  have h0 : 0 ∈ S := by
    simp [S]
  obtain ⟨e, heS, hmax⟩ := S.exists_max_image id ⟨0, h0⟩
  have he : HasLineMultiplicityDvd (ringChar F ^ e) f := (Finset.mem_filter.mp heS).2
  refine ⟨e, ⟨he, fun e' he' ↦ ?_⟩, fun e' he' ↦ he'.unique ⟨he, fun e'' he'' ↦ ?_⟩⟩
  · have hle : e' ≤ h := le_of_hasLineMultiplicityDvd_pow hcard' he'
    exact hmax e' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), he'⟩)
  · have hle : e'' ≤ h := le_of_hasLineMultiplicityDvd_pow hcard' he''
    exact hmax e'' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), he''⟩)

/-- Over a finite field, `HasLineMultiplicityDvd (Nat.card F) f` holds iff `f` is an affine linear
function `x ↦ d * x + c`. -/
theorem hasLineMultiplicityDvd_natCard_iff_exists_affine (f : F → F) :
    HasLineMultiplicityDvd (Nat.card F) f ↔ ∃ d c : F, ∀ x : F, f x = d * x + c := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := directionSet_nonempty f
    obtain ⟨c, hc⟩ := mem_directionSet_iff_exists_two_le_lineIntersectionCount.mp hd
    have hpos : 0 < lineIntersectionCount f d c := by omega
    have hle : Nat.card F ≤ ({x : F | f x - d * x = c}).ncard :=
      Nat.le_of_dvd hpos (h d hd c)
    have heq : ({x : F | f x - d * x = c}).ncard = (Set.univ : Set F).ncard :=
      le_antisymm (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _))
        (by simpa [Set.ncard_univ] using hle)
    have hfull : {x : F | f x - d * x = c} = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _) heq.ge (Set.toFinite _)
    refine ⟨d, c, fun x ↦ ?_⟩
    have hx : x ∈ {y : F | f y - d * y = c} := by rw [hfull]; trivial
    exact eq_add_of_sub_eq' hx
  · rintro ⟨d₀, c₀, hf⟩
    have hfun : f = fun x ↦ d₀ * x + c₀ := funext hf
    rw [hfun]
    intro d' hd' c'
    rw [directionSet_affine_linear, Set.mem_singleton_iff] at hd'
    subst hd'
    by_cases hcc' : c₀ = c'
    · subst hcc'
      have hset : {x : F | d' * x + c₀ - d' * x = c₀} = Set.univ := by ext x; simp
      rw [lineIntersectionCount, hset, Set.ncard_univ]
    · have hset : {x : F | d' * x + c₀ - d' * x = c'} = ∅ := by
        ext x
        simp [hcc']
      rw [lineIntersectionCount, hset, Set.ncard_empty]
      exact dvd_zero _

/-- Over a finite field, `HasLineMultiplicityDvd (Nat.card F) f` holds iff
`(directionSet f).ncard = 1`. -/
theorem hasLineMultiplicityDvd_natCard_iff_ncard_eq_one (f : F → F) :
    HasLineMultiplicityDvd (Nat.card F) f ↔ (directionSet f).ncard = 1 := by
  rw [hasLineMultiplicityDvd_natCard_iff_exists_affine]
  constructor
  · rintro ⟨d, c, hf⟩
    have hfun : f = fun x ↦ d * x + c := funext hf
    rw [hfun, directionSet_affine_linear, Set.ncard_singleton]
  · intro h1
    obtain ⟨d, hd⟩ := Set.ncard_eq_one.mp h1
    refine ⟨d, f 0, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hmem : (f x - f 0) / (x - 0) ∈ directionSet f := ⟨x, 0, hx, rfl⟩
      rw [hd, Set.mem_singleton_iff, sub_zero, div_eq_iff hx] at hmem
      linear_combination hmem

end Finite

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness on `ZMod 3`: the linear map `x ↦ 2 * x` determines only `{2}`, so
`HasLineMultiplicityDvd 3` and `IsMaxDirectionPrimePow 1` hold, and it has a `⊤`-linear graph. -/
theorem witness_linear_zmod_three :
    directionSet (fun x : ZMod 3 ↦ 2 * x) = {2} ∧
      IsMaxDirectionPrimePow 1 (fun x : ZMod 3 ↦ 2 * x) ∧
      IsSubfieldLinearGraph (⊤ : Subfield (ZMod 3)) (fun x : ZMod 3 ↦ 2 * x) := by
  have hdir : directionSet (fun x : ZMod 3 ↦ 2 * x) = {2} := by
    simpa using directionSet_affine_linear (2 : ZMod 3) 0
  have h3 : HasLineMultiplicityDvd (Nat.card (ZMod 3)) (fun x : ZMod 3 ↦ 2 * x) := by
    rw [hasLineMultiplicityDvd_natCard_iff_ncard_eq_one, hdir, Set.ncard_singleton]
  have hchar : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
  have hcard : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  have h3' : HasLineMultiplicityDvd (ringChar (ZMod 3) ^ 1) (fun x : ZMod 3 ↦ 2 * x) := by
    have heq : ringChar (ZMod 3) ^ 1 = Nat.card (ZMod 3) := by rw [hchar, pow_one, hcard]
    simpa only [heq] using h3
  have hmax : IsMaxDirectionPrimePow 1 (fun x : ZMod 3 ↦ 2 * x) := by
    refine ⟨h3', fun e' he' ↦ ?_⟩
    have hcard' : Nat.card (ZMod 3) = ringChar (ZMod 3) ^ 1 := by rw [hchar, pow_one, hcard]
    exact le_of_hasLineMultiplicityDvd_pow hcard' he'
  exact ⟨hdir, hmax, ⟨fun x y ↦ by ring, fun c _ x ↦ by ring⟩⟩

/-- Negative witness on `ZMod 3`: the squaring map `x ↦ x ^ 2` determines every direction in
`ZMod 3`, fails `HasLineMultiplicityDvd 3`, has `IsMaxDirectionPrimePow 0`, and is not linear over
any subfield of `ZMod 3`. -/
theorem witness_sq_zmod_three :
    directionSet (fun x : ZMod 3 ↦ x ^ 2) = Set.univ ∧
      ¬ HasLineMultiplicityDvd 3 (fun x : ZMod 3 ↦ x ^ 2) ∧
      IsMaxDirectionPrimePow 0 (fun x : ZMod 3 ↦ x ^ 2) ∧
      ¬ IsSubfieldLinearGraph (⊥ : Subfield (ZMod 3)) (fun x : ZMod 3 ↦ x ^ 2) := by
  have hdir : directionSet (fun x : ZMod 3 ↦ x ^ 2) = Set.univ := by
    ext d
    simp only [mem_directionSet, Set.mem_univ, iff_true]
    by_cases hd : d = 0
    · subst hd
      refine ⟨1, -1, by decide, ?_⟩
      simp
    · refine ⟨d, 0, hd, ?_⟩
      rw [zero_pow two_ne_zero, sub_zero, sub_zero, sq, mul_div_cancel_right₀ d hd]
  have hnot3 : ¬ HasLineMultiplicityDvd 3 (fun x : ZMod 3 ↦ x ^ 2) := by
    intro h
    have hcard : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
    have h' : HasLineMultiplicityDvd (Nat.card (ZMod 3)) (fun x : ZMod 3 ↦ x ^ 2) := by
      simpa only [hcard] using h
    rw [hasLineMultiplicityDvd_natCard_iff_ncard_eq_one, hdir, Set.ncard_univ, hcard] at h'
    omega
  have hchar : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
  have hmax : IsMaxDirectionPrimePow 0 (fun x : ZMod 3 ↦ x ^ 2) := by
    refine ⟨by simp, fun e' he' ↦ ?_⟩
    by_contra hgt
    have hdvd : 3 ∣ ringChar (ZMod 3) ^ e' := by
      rw [hchar]
      exact dvd_pow_self 3 (by omega)
    exact hnot3 (hasLineMultiplicityDvd_of_dvd hdvd he')
  have hnotlin : ¬ IsSubfieldLinearGraph (⊥ : Subfield (ZMod 3)) (fun x : ZMod 3 ↦ x ^ 2) := by
    intro h
    have h1 := h.1 1 1
    revert h1
    decide
  exact ⟨hdir, hnot3, hmax, hnotlin⟩

end Witnesses

end FiniteField
