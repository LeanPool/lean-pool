/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/Geometry/Euclidean/TwoDistance/Basic.lean`.
Modified for Lean Pool: module paths. -/
module

public import LeanPool.SteffenPolyhedron.PaperLib.RootLatticeDecomp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Similarity

import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Two-Distance Sets, Johnson Configurations, and Classical Absolute Bounds

Foundational predicates, symmetry invariants, canonical Johnson configurations, classical
polynomial-method absolute upper bounds (Bannai–Stanton / Blokhuis, Delsarte–Goethals–Seidel,
Musin), and extremal size functions for Euclidean two-distance sets.

## Main declarations

* `Set.HasSquaredDistancesIn`, `Set.IsTwoDistanceSet`, `Set.IsTwoDistanceSetWithSqRatio`,
  `Set.AreCongruent`, `Set.AreSimilar`, `Set.IsSphericalOn`, `Set.IsSpherical`,
  `Set.IsSphericalInAffineSpan`.
* `EuclideanSpace.johnsonConfig`, `EuclideanSpace.johnsonEmbedMap`,
  `EuclideanSpace.johnsonConfigEmbedded`.
* `Set.HasSquaredDistancesIn.finite`, `Set.HasSquaredDistancesIn.ncard_le_choose_add_two`,
  `Set.HasSquaredDistancesIn.ncard_le_choose_vectorSpan_add_two`.
* `Set.ncard_le_dgs_of_isSphericalOn`, `Set.ncard_le_dgs_of_isSphericalInAffineSpan`,
  `Set.ncard_le_musin_of_inner_mem`, `Set.ncard_le_musin_of_isSphericalOn`,
  `Set.ncard_le_musin_of_isSphericalInAffineSpan`.
* `EuclideanSpace.twoDistanceMax`, `EuclideanSpace.twoDistanceRatioMax`.
-/

@[expose] public section

open scoped InnerProductSpace

/-! ## Section 1: Distance, Congruence, Similarity, and Sphericity Predicates -/

namespace Set

section CongruenceSimilarity

variable {E F G : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]

/-- Two subsets `X ⊆ E` and `Y ⊆ F` are **congruent** if a bijection `X ≃ Y` preserves distances. -/
def AreCongruent (X : Set E) (Y : Set F) : Prop :=
  ∃ e : X ≃ Y, Congruent (fun x : X ↦ (x : E)) (fun x : X ↦ (e x : F))

theorem areCongruent_def (X : Set E) (Y : Set F) :
    X.AreCongruent Y ↔
      ∃ e : X ≃ Y, Congruent (fun x : X ↦ (x : E)) (fun x : X ↦ (e x : F)) := Iff.rfl

@[simp] theorem AreCongruent.refl (X : Set E) : X.AreCongruent X := ⟨Equiv.refl X, Congruent.refl _⟩

theorem AreCongruent.symm {X : Set E} {Y : Set F} (h : X.AreCongruent Y) : Y.AreCongruent X :=
  let ⟨e, he⟩ := h; ⟨e.symm, fun y₁ y₂ ↦ by simpa using (he (e.symm y₁) (e.symm y₂)).symm⟩

theorem AreCongruent.trans {X : Set E} {Y : Set F} {Z : Set G}
    (h₁ : X.AreCongruent Y) (h₂ : Y.AreCongruent Z) : X.AreCongruent Z :=
  let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := h₂
  ⟨e₁.trans e₂, fun x₁ x₂ ↦ (he₁ x₁ x₂).trans (he₂ (e₁ x₁) (e₁ x₂))⟩

/-- Two subsets `X ⊆ E` and `Y ⊆ F` are **similar** if a bijection `X ≃ Y` scales distances. -/
def AreSimilar (X : Set E) (Y : Set F) : Prop :=
  ∃ e : X ≃ Y, Similar (fun x : X ↦ (x : E)) (fun x : X ↦ (e x : F))

theorem areSimilar_def (X : Set E) (Y : Set F) :
    X.AreSimilar Y ↔
      ∃ e : X ≃ Y, Similar (fun x : X ↦ (x : E)) (fun x : X ↦ (e x : F)) := Iff.rfl

theorem AreCongruent.similar {X : Set E} {Y : Set F} (h : X.AreCongruent Y) : X.AreSimilar Y :=
  let ⟨e, he⟩ := h; ⟨e, he.similar⟩

theorem AreCongruent.of_isometry {X : Set E} {f : E → F}
    (hf : Isometry f) (hinj : Function.Injective f) : X.AreCongruent (f '' X) :=
  ⟨Equiv.Set.image f X hinj, fun x₁ x₂ ↦ (hf x₁.1 x₂.1).symm⟩

theorem AreCongruent.ncard_eq {X : Set E} {Y : Set F} (h : X.AreCongruent Y) :
    X.ncard = Y.ncard := let ⟨e, _⟩ := h; Nat.card_congr e

@[simp] theorem AreSimilar.refl (X : Set E) : X.AreSimilar X := ⟨Equiv.refl X, Similar.refl _⟩

theorem AreSimilar.symm {X : Set E} {Y : Set F} (h : X.AreSimilar Y) : Y.AreSimilar X := by
  obtain ⟨e, he⟩ := h; rcases he.symm with ⟨r, hr, hdist⟩
  exact ⟨e.symm, r, hr, fun y₁ y₂ ↦ by simpa using hdist (e.symm y₁) (e.symm y₂)⟩

theorem AreSimilar.trans {X : Set E} {Y : Set F} {Z : Set G}
    (h₁ : X.AreSimilar Y) (h₂ : Y.AreSimilar Z) : X.AreSimilar Z :=
  let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := h₂; ⟨e₁.trans e₂, he₁.trans (he₂.index_map e₁)⟩

theorem AreSimilar.ncard_eq {X : Set E} {Y : Set F} (h : X.AreSimilar Y) : X.ncard = Y.ncard :=
  let ⟨e, _⟩ := h; Nat.card_congr e

theorem AreSimilar.of_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X : Set V) {s : ℝ} (hs : s ≠ 0) : X.AreSimilar ((s • ·) '' X) := by
  let r : NNReal := ⟨|s|⁻¹, inv_nonneg.mpr (abs_nonneg s)⟩
  refine ⟨Equiv.Set.image (s • ·) X (smul_right_injective V hs), r,
    Subtype.coe_ne_coe.mp (by simp [r, hs]), fun x₁ x₂ ↦ ?_⟩
  change edist x₁.1 x₂.1 = (r : ENNReal) * edist (s • x₁.1) (s • x₂.1)
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    ENNReal.ofReal_mul (abs_nonneg s), ← mul_assoc, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg r),
    show (r : ℝ) * |s| = 1 from inv_mul_cancel₀ (abs_ne_zero.mpr hs), ENNReal.ofReal_one, one_mul]

end CongruenceSimilarity

section NormedPredicates

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Every pair of distinct points of `X` has squared Euclidean distance equal to `a` or `b`. -/
def HasSquaredDistancesIn (X : Set E) (a b : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ‖x - y‖ ^ 2 = a ∨ ‖x - y‖ ^ 2 = b

theorem hasSquaredDistancesIn_def (X : Set E) (a b : ℝ) :
    X.HasSquaredDistancesIn a b ↔
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ‖x - y‖ ^ 2 = a ∨ ‖x - y‖ ^ 2 = b := Iff.rfl

@[simp] theorem hasSquaredDistancesIn_empty (a b : ℝ) :
    (∅ : Set E).HasSquaredDistancesIn a b := fun _ hx ↦ hx.elim

theorem HasSquaredDistancesIn.symm {X : Set E} {a b : ℝ} (h : X.HasSquaredDistancesIn a b) :
    X.HasSquaredDistancesIn b a := fun x hx y hy hne ↦ (h x hx y hy hne).symm

theorem HasSquaredDistancesIn.mono {X Y : Set E} {a b : ℝ} (hsub : X ⊆ Y)
    (h : Y.HasSquaredDistancesIn a b) : X.HasSquaredDistancesIn a b :=
  fun x hx y hy hne ↦ h x (hsub hx) y (hsub hy) hne

theorem HasSquaredDistancesIn.of_areCongruent {X : Set E} {Y : Set F} {a b : ℝ}
    (hc : X.AreCongruent Y) (h : X.HasSquaredDistancesIn a b) : Y.HasSquaredDistancesIn a b := by
  obtain ⟨e, he⟩ := hc; intro u hu v hv huv
  have hd := he.dist_eq (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩)
  rw [dist_eq_norm, dist_eq_norm, e.apply_symm_apply, e.apply_symm_apply] at hd
  exact hd ▸ h _ (e.symm ⟨u, hu⟩).2 _ (e.symm ⟨v, hv⟩).2
    (fun h' ↦ huv (congrArg Subtype.val (e.symm.injective (Subtype.ext h'))))

theorem HasSquaredDistancesIn.image_isometry {X : Set E} {a b : ℝ} {f : E → F} (hf : Isometry f)
    (h : X.HasSquaredDistancesIn a b) : (f '' X).HasSquaredDistancesIn a b :=
  h.of_areCongruent (AreCongruent.of_isometry hf hf.injective)

theorem HasSquaredDistancesIn.image_smul [NormedSpace ℝ E] {X : Set E} {a b c : ℝ}
    (h : X.HasSquaredDistancesIn a b) :
    ((c • ·) '' X).HasSquaredDistancesIn (c ^ 2 * a) (c ^ 2 * b) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact (h x hx y hy fun heq ↦ hne (congrArg (c • ·) heq)).imp
    (by rintro rfl; rfl) (by rintro rfl; rfl)

theorem HasSquaredDistancesIn.image_vadd {X : Set E} {a b : ℝ} (v : E)
    (h : X.HasSquaredDistancesIn a b) : ((v +ᵥ ·) '' X).HasSquaredDistancesIn a b :=
  h.image_isometry (Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm])

/-- `X` is a **two-distance set** if there exist `0 < a < b` such that all pairwise squared
distances of distinct points in `X` lie in `{a, b}` and both values are realized. -/
def IsTwoDistanceSet (X : Set E) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ X.HasSquaredDistancesIn a b ∧
    (∃ x ∈ X, ∃ y ∈ X, ‖x - y‖ ^ 2 = a) ∧ (∃ x ∈ X, ∃ y ∈ X, ‖x - y‖ ^ 2 = b)

theorem isTwoDistanceSet_def (X : Set E) :
    X.IsTwoDistanceSet ↔
      ∃ a b : ℝ, 0 < a ∧ a < b ∧ X.HasSquaredDistancesIn a b ∧
        (∃ x ∈ X, ∃ y ∈ X, ‖x - y‖ ^ 2 = a) ∧ (∃ x ∈ X, ∃ y ∈ X, ‖x - y‖ ^ 2 = b) := Iff.rfl

/-- `X` is a two-distance set with squared distance ratio `a : b` (`0 < a < b`). -/
def IsTwoDistanceSetWithSqRatio (X : Set E) (a b : ℝ) : Prop :=
  0 < a ∧ a < b ∧ ∃ c : ℝ, 0 < c ∧ X.HasSquaredDistancesIn (c * a) (c * b) ∧
    (∃ x ∈ X, ∃ y ∈ X, ‖x - y‖ ^ 2 = c * a) ∧ (∃ x ∈ X, ∃ y ∈ X, ‖x - y‖ ^ 2 = c * b)

theorem isTwoDistanceSetWithSqRatio_def (X : Set E) (a b : ℝ) :
    X.IsTwoDistanceSetWithSqRatio a b ↔
      0 < a ∧ a < b ∧ ∃ c : ℝ, 0 < c ∧ X.HasSquaredDistancesIn (c * a) (c * b) ∧
        (∃ x ∈ X, ∃ y ∈ X, ‖x - y‖ ^ 2 = c * a) ∧
        (∃ x ∈ X, ∃ y ∈ X, ‖x - y‖ ^ 2 = c * b) := Iff.rfl

theorem IsTwoDistanceSetWithSqRatio.isTwoDistanceSet {X : Set E} {a b : ℝ}
    (h : X.IsTwoDistanceSetWithSqRatio a b) : X.IsTwoDistanceSet :=
  let ⟨ha, hab, c, hc, hdist, h1, h2⟩ := h
  ⟨c * a, c * b, mul_pos hc ha, mul_lt_mul_of_pos_left hab hc, hdist, h1, h2⟩

theorem IsTwoDistanceSetWithSqRatio.of_areCongruent {X : Set E} {Y : Set F} {a b : ℝ}
    (hc : X.AreCongruent Y) (h : X.IsTwoDistanceSetWithSqRatio a b) :
    Y.IsTwoDistanceSetWithSqRatio a b := by
  obtain ⟨e, he⟩ := hc
  rcases h with ⟨ha, hab, c, hcpos, hdist, ⟨x₁, hx₁, y₁, hy₁, h₁⟩, ⟨x₂, hx₂, y₂, hy₂, h₂⟩⟩
  refine ⟨ha, hab, c, hcpos, hdist.of_areCongruent ⟨e, he⟩,
    ⟨(e ⟨x₁, hx₁⟩ : F), (e ⟨x₁, hx₁⟩).2, (e ⟨y₁, hy₁⟩ : F), (e ⟨y₁, hy₁⟩).2, ?_⟩,
    ⟨(e ⟨x₂, hx₂⟩ : F), (e ⟨x₂, hx₂⟩).2, (e ⟨y₂, hy₂⟩ : F), (e ⟨y₂, hy₂⟩).2, ?_⟩⟩
  · have hd := he.dist_eq ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩; rw [dist_eq_norm, dist_eq_norm] at hd; rw [← hd, h₁]
  · have hd := he.dist_eq ⟨x₂, hx₂⟩ ⟨y₂, hy₂⟩; rw [dist_eq_norm, dist_eq_norm] at hd; rw [← hd, h₂]

theorem IsTwoDistanceSetWithSqRatio.image_isometry {X : Set E} {a b : ℝ} {f : E → F}
    (hf : Isometry f) (h : X.IsTwoDistanceSetWithSqRatio a b) :
    (f '' X).IsTwoDistanceSetWithSqRatio a b :=
  h.of_areCongruent (AreCongruent.of_isometry hf hf.injective)

theorem IsTwoDistanceSetWithSqRatio.image_smul [NormedSpace ℝ E] {X : Set E} {a b s : ℝ}
    (hs : s ≠ 0) (h : X.IsTwoDistanceSetWithSqRatio a b) :
    ((s • ·) '' X).IsTwoDistanceSetWithSqRatio a b := by
  rcases h with ⟨ha, hab, c, hc, hdist, ⟨x₁, hx₁, y₁, hy₁, h₁⟩, ⟨x₂, hx₂, y₂, hy₂, h₂⟩⟩
  refine ⟨ha, hab, s ^ 2 * c, mul_pos (sq_pos_of_ne_zero hs) hc,
    by simpa [mul_assoc] using hdist.image_smul (c := s),
    ⟨s • x₁, ⟨x₁, hx₁, rfl⟩, s • y₁, ⟨y₁, hy₁, rfl⟩, ?_⟩,
    ⟨s • x₂, ⟨x₂, hx₂, rfl⟩, s • y₂, ⟨y₂, hy₂, rfl⟩, ?_⟩⟩
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, h₁, mul_assoc]
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, h₂, mul_assoc]

/-- `X` lies on the sphere centered at `c` of squared radius `t`. -/
def IsSphericalOn (X : Set E) (c : E) (t : ℝ) : Prop := ∀ x ∈ X, ‖x - c‖ ^ 2 = t

theorem isSphericalOn_def (X : Set E) (c : E) (t : ℝ) :
    X.IsSphericalOn c t ↔ ∀ x ∈ X, ‖x - c‖ ^ 2 = t := Iff.rfl

@[simp] theorem isSphericalOn_empty (c : E) (t : ℝ) :
    (∅ : Set E).IsSphericalOn c t := fun _ hx ↦ hx.elim

/-- `X` lies on some Euclidean sphere in `E`. -/
def IsSpherical (X : Set E) : Prop := ∃ c : E, ∃ t : ℝ, X.IsSphericalOn c t

theorem isSpherical_def (X : Set E) :
    X.IsSpherical ↔ ∃ c : E, ∃ t : ℝ, X.IsSphericalOn c t := Iff.rfl

end NormedPredicates

section InnerProductSpherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `X` lies on the sphere of squared radius `t` centered at `c` inside `affineSpan ℝ X`. -/
def IsSphericalInAffineSpan (X : Set E) (c : E) (t : ℝ) : Prop :=
  c ∈ affineSpan ℝ X ∧ X.IsSphericalOn c t

theorem isSphericalInAffineSpan_def (X : Set E) (c : E) (t : ℝ) :
    X.IsSphericalInAffineSpan c t ↔ c ∈ affineSpan ℝ X ∧ X.IsSphericalOn c t := Iff.rfl

/-- A spherical set has at most one circumcenter in its affine hull. -/
theorem IsSphericalInAffineSpan.unique_center {X : Set E} {c₁ c₂ : E} {t₁ t₂ : ℝ}
    (h₁ : X.IsSphericalInAffineSpan c₁ t₁) (h₂ : X.IsSphericalInAffineSpan c₂ t₂) : c₁ = c₂ := by
  have hv : c₁ - c₂ ∈ vectorSpan ℝ X := by
    rw [← vsub_eq_sub, ← direction_affineSpan ℝ X]
    exact AffineSubspace.vsub_mem_direction h₁.1 h₂.1
  have horth : ∀ v ∈ vectorSpan ℝ X, ⟪v, c₁ - c₂⟫_ℝ = 0 := fun v hvm ↦ by
    rw [vectorSpan_def] at hvm
    refine Submodule.span_induction ?_ (by simp)
      (fun u w _ _ hu hw ↦ by rw [inner_add_left, hu, hw, add_zero])
      (fun r u _ hu ↦ by rw [inner_smul_left, conj_trivial, hu, mul_zero]) hvm
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have he : ‖x - c₁‖ ^ 2 - ‖x - c₂‖ ^ 2 = ‖y - c₁‖ ^ 2 - ‖y - c₂‖ ^ 2 := by
      rw [h₁.2 x hx, h₂.2 x hx, h₁.2 y hy, h₂.2 y hy]
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real] at he
    change ⟪x - y, c₁ - c₂⟫_ℝ = 0; rw [inner_sub_left, inner_sub_right, inner_sub_right]; linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth _ hv))

/-- In a finite-dimensional real inner product space, a nonempty set is spherical iff it is
spherical with center in its affine hull. -/
theorem isSpherical_iff_exists_inAffineSpan [FiniteDimensional ℝ E] {X : Set E} (hne : X.Nonempty) :
    X.IsSpherical ↔ ∃ c : E, ∃ t : ℝ, X.IsSphericalInAffineSpan c t := by
  refine ⟨?_, fun ⟨c, t, h⟩ ↦ ⟨c, t, h.2⟩⟩
  rintro ⟨c, t, hsph⟩; obtain ⟨x₀, hx₀⟩ := hne
  let V : Submodule ℝ E := vectorSpan ℝ X; let p : E := x₀ + V.starProjection (c - x₀)
  have hp_mem : p ∈ affineSpan ℝ X := by
    have hv : V.starProjection (c - x₀) ∈ (affineSpan ℝ X).direction := by
      rw [direction_affineSpan]; exact Submodule.starProjection_apply_mem V (c - x₀)
    simpa [p, vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ X hx₀)
  refine ⟨p, t - ‖c - p‖ ^ 2, hp_mem, fun x hx ↦ ?_⟩
  have hxp : x - p ∈ V := by
    change x -ᵥ p ∈ vectorSpan ℝ X; rw [← direction_affineSpan ℝ X]
    exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ X hx) hp_mem
  have horth : ⟪x - p, c - p⟫_ℝ = 0 := by
    rw [show c - p = (c - x₀) - V.starProjection (c - x₀) by simp [p, sub_add_eq_sub_sub],
      real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero (c - x₀) (x - p) hxp
  have hsq := norm_sub_sq_real (x - p) (c - p)
  rw [show (x - p) - (c - p) = x - c by abel, hsph x hx, horth] at hsq; linarith

end InnerProductSpherical

end Set

/-! ## Section 2: Johnson Configurations `J(n, 2)` and Their Full-Dimensional Embeddings -/

namespace EuclideanSpace

/-- The Johnson configuration `J(n, 2)` in `EuclideanSpace ℝ (Fin n)`: all `{0, 1}`-vectors of
Hamming weight `2`, i.e., `eᵢ + eⱼ` for `i < j`. -/
noncomputable def johnsonConfig (n : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).image
    fun p ↦ EuclideanSpace.single p.1 (1 : ℝ) + EuclideanSpace.single p.2 (1 : ℝ)

theorem johnsonConfig_def (n : ℕ) :
    johnsonConfig n = ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).image
      fun p ↦ EuclideanSpace.single p.1 (1 : ℝ) + EuclideanSpace.single p.2 (1 : ℝ) := rfl

private lemma johnsonPair_apply {n : ℕ} (i j k : Fin n) :
    (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)) k =
      (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
  simp [PiLp.add_apply, PiLp.single_apply]

private lemma johnsonPair_sum {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ johnsonConfig n) :
    ∑ k : Fin n, x k = 2 := by
  rw [johnsonConfig, Finset.mem_image] at hx; obtain ⟨⟨i, j⟩, _, rfl⟩ := hx
  simp_rw [johnsonPair_apply, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num

private lemma johnsonPair_injOn (n : ℕ) :
    Set.InjOn (fun p : Fin n × Fin n ↦
        EuclideanSpace.single p.1 (1 : ℝ) + EuclideanSpace.single p.2 (1 : ℝ))
      (((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2) :
        Set (Fin n × Fin n)) := by
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
  have hlt₁ : i₁ < j₁ := (Finset.mem_filter.mp h₁).2
  have hlt₂ : i₂ < j₂ := (Finset.mem_filter.mp h₂).2
  have hat : ∀ k : Fin n, (if k = i₁ then (1 : ℝ) else 0) + (if k = j₁ then 1 else 0) =
      (if k = i₂ then 1 else 0) + (if k = j₂ then 1 else 0) := fun k ↦ by
    simpa [johnsonPair_apply] using congrFun (congrArg WithLp.ofLp heq) k
  have hmem : ∀ k ∈ ({i₁, j₁} : Finset (Fin n)), k = i₂ ∨ k = j₂ := fun k hk ↦ by
    have h := hat k; by_contra! hne; simp only [hne.1, hne.2, ↓reduceIte] at h
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · simp only [↓reduceIte, hlt₁.ne] at h; norm_num at h
    · rw [Finset.mem_singleton.mp hk'] at h; simp only [↓reduceIte, hlt₁.ne'] at h; norm_num at h
  have hi₁ := hmem i₁ (Finset.mem_insert_self _ _)
  have hj₁ := hmem j₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact Prod.ext
    (by rcases hi₁ with rfl | rfl <;> rcases hj₁ with h | h <;> first | rfl | omega)
    (by rcases hi₁ with rfl | rfl <;> rcases hj₁ with h | h <;> first | exact h | omega)

/-- The Johnson configuration `J(n, 2)` has cardinality `n.choose 2`. -/
@[simp] theorem card_johnsonConfig (n : ℕ) : (johnsonConfig n).card = n.choose 2 := by
  rw [johnsonConfig, Finset.card_image_of_injOn (johnsonPair_injOn n)]
  have hbij : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).card =
      ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n)))
      (fun p hp ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp hp).2.ne⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun s hs ↦ ?_)
    · have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      exact Prod.ext (by omega) (by omega)
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      exact (lt_or_gt_of_ne hab).elim
        (fun h ↦ ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
        (fun h ↦ ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Finset.pair_comm b a⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma inner_single_single {n : ℕ} (a b : Fin n) :
    ⟪EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)⟫_ℝ =
      if a = b then 1 else 0 := by rw [EuclideanSpace.inner_single_left, PiLp.single_apply]; simp

private lemma norm_sq_johnsonPair {n : ℕ} {a b : Fin n} (hab : a < b) :
    ‖EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b (1 : ℝ)‖ ^ 2 = 2 := by
  rw [norm_add_sq_real, PiLp.norm_single, PiLp.norm_single, inner_single_single]
  simp [hab.ne]; norm_num

/-- Every pair of distinct points in `johnsonConfig n` has squared distance `2` or `4`. -/
theorem hasSquaredDistancesIn_johnsonConfig (n : ℕ) :
    (johnsonConfig n : Set (EuclideanSpace ℝ (Fin n))).HasSquaredDistancesIn 2 4 := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, johnsonConfig, Finset.mem_image] at hx hy
  obtain ⟨⟨i₁, j₁⟩, h₁, rfl⟩ := hx; obtain ⟨⟨i₂, j₂⟩, h₂, rfl⟩ := hy
  have hlt₁ : i₁ < j₁ := (Finset.mem_filter.mp h₁).2
  have hlt₂ : i₂ < j₂ := (Finset.mem_filter.mp h₂).2
  have hne : i₁.1 ≠ i₂.1 ∨ j₁.1 ≠ j₂.1 := by
    by_contra! h; exact hxy (by rw [Fin.ext h.1, Fin.ext h.2])
  have h1 : i₁.1 < j₁.1 := hlt₁; have h2 : i₂.1 < j₂.1 := hlt₂
  rw [norm_sub_sq_real, norm_sq_johnsonPair hlt₁, norm_sq_johnsonPair hlt₂,
    inner_add_left, inner_add_right, inner_add_right,
    inner_single_single, inner_single_single, inner_single_single, inner_single_single]
  simp only [Fin.ext_iff]
  split_ifs <;> first | (left; norm_num; done) | (right; norm_num; done) | omega

private lemma mem_johnsonConfig_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ) ∈ johnsonConfig n :=
  Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩

/-- For `n ≥ 4`, `johnsonConfig n` is a two-distance set with squared distance ratio `1 : 2`. -/
theorem isTwoDistanceSetWithSqRatio_johnsonConfig {n : ℕ} (hn : 4 ≤ n) :
    (johnsonConfig n : Set (EuclideanSpace ℝ (Fin n))).IsTwoDistanceSetWithSqRatio 1 2 := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩; let i3 : Fin n := ⟨3, by omega⟩
  have h01 : i0 < i1 := by simp [i0, i1]
  have h02 : i0 < i2 := by simp [i0, i2]
  have h23 : i2 < i3 := by simp [i2, i3]
  refine ⟨by norm_num, by norm_num, 2, by norm_num,
    by rw [mul_one, show (2 : ℝ) * 2 = 4 by norm_num]; exact hasSquaredDistancesIn_johnsonConfig n,
    ⟨_, mem_johnsonConfig_of_lt h01, _, mem_johnsonConfig_of_lt h02, ?_⟩,
    ⟨_, mem_johnsonConfig_of_lt h01, _, mem_johnsonConfig_of_lt h23, ?_⟩⟩
  · rw [show (EuclideanSpace.single i0 (1 : ℝ) + EuclideanSpace.single i1 1) -
        (EuclideanSpace.single i0 1 + EuclideanSpace.single i2 1) =
        EuclideanSpace.single i1 1 - EuclideanSpace.single i2 1 by abel,
      norm_sub_sq_real, PiLp.norm_single, PiLp.norm_single, inner_single_single]
    simp [i1, i2]; norm_num
  · rw [norm_sub_sq_real, norm_sq_johnsonPair h01, norm_sq_johnsonPair h23, inner_add_left,
      inner_add_right, inner_add_right, inner_single_single, inner_single_single,
      inner_single_single, inner_single_single]
    simp [i0, i1, i2, i3]; norm_num

/-- For `n ≥ 4`, `johnsonConfig n` is a two-distance set. -/
theorem isTwoDistanceSet_johnsonConfig {n : ℕ} (hn : 4 ≤ n) :
    (johnsonConfig n : Set (EuclideanSpace ℝ (Fin n))).IsTwoDistanceSet :=
  (isTwoDistanceSetWithSqRatio_johnsonConfig hn).isTwoDistanceSet

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_sub_cancel]
    cases m with | zero => rfl | succ k => simp only [Nat.add_sub_cancel] at ih; linarith

/-- For `n ≥ 3`, `johnsonConfig n` lies on the sphere of squared radius `2 - 4 / n` centered at
`(2 / n, ..., 2 / n)` inside its affine hull. -/
theorem isSphericalInAffineSpan_johnsonConfig {n : ℕ} (hn : 3 ≤ n) :
    (johnsonConfig n : Set (EuclideanSpace ℝ (Fin n))).IsSphericalInAffineSpan
      (WithLp.toLp 2 (fun _ : Fin n ↦ (2 : ℝ) / n)) (2 - 4 / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne : (johnsonConfig n).Nonempty :=
    ⟨_, mem_johnsonConfig_of_lt (show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ by simp)⟩
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ) / n)
  have hsum_x : ∀ k : Fin n, ∑ x ∈ johnsonConfig n, x k = (n : ℝ) - 1 := fun k ↦ by
    rw [johnsonConfig, Finset.sum_image (johnsonPair_injOn n)]
    simp_rw [johnsonPair_apply, Finset.sum_filter, Fintype.sum_prod_type]
    have hsplit : ∀ i j : Fin n,
        (if i < j then (if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0) else 0) =
          (if k = i then if k < j then 1 else 0 else 0) +
          (if k = j then if i < k then 1 else 0 else 0) := fun i j ↦ by
      simp only [Fin.lt_def, Fin.ext_iff]; split_ifs <;> first | (norm_num; done) | omega
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j : Fin n ↦ if k = i then if k < j then (1 : ℝ) else 0 else 0)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_add_distrib]
    have hcomb : ∀ m : Fin n,
        (if k < m then (1 : ℝ) else 0) + (if m < k then 1 else 0) = if m = k then 0 else 1 :=
      fun m ↦ by simp only [Fin.lt_def, Fin.ext_iff]; split_ifs <;> first | (norm_num; done) | omega
    simp_rw [hcomb, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      mul_one, show Finset.univ.filter (fun m : Fin n ↦ ¬ m = k) = Finset.univ.erase k by ext; simp,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h2choose : 2 * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hc : (2 : ℝ) * (n.choose 2 : ℕ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_two n
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hc
  have hcenter : c = (johnsonConfig n).affineCombination ℝ id
      (Finset.centroidWeights ℝ (johnsonConfig n)) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hne)]
    ext k; simp only [Finset.centroidWeights_apply, id_eq, card_johnsonConfig]
    change (2 : ℝ) / n = (∑ x ∈ johnsonConfig n, (((n.choose 2 : ℕ) : ℝ)⁻¹ • x)) k
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum_x k]
    have hcn : ((n.choose 2 : ℕ) : ℝ) ≠ 0 := by
      have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    field_simp; linarith
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [show (WithLp.toLp 2 fun _ : Fin n ↦ (2 : ℝ) / n) = c from rfl, hcenter]
    simpa [Set.image_id] using affineCombination_mem_affineSpan_image
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ (johnsonConfig n) hne)
      (s' := (johnsonConfig n : Set _)) (fun i hi hni ↦ absurd hi hni) id
  · rw [Finset.mem_coe, johnsonConfig, Finset.mem_image] at hx; obtain ⟨⟨i, j⟩, hij, rfl⟩ := hx
    have hcnorm : ‖c‖ ^ 2 = 4 / (n : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [c, Real.norm_eq_abs, sq_abs, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring
    have hinner : ⟪EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ), c⟫_ℝ =
        4 / (n : ℝ) := by
      rw [inner_add_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
      simp only [c, conj_trivial, one_mul]; ring
    rw [norm_sub_sq_real, norm_sq_johnsonPair (Finset.mem_filter.mp hij).2, hcnorm, hinner]; ring

private lemma vectorSpan_johnsonConfig_le (n : ℕ) :
    vectorSpan ℝ (johnsonConfig n : Set (EuclideanSpace ℝ (Fin n))) ≤ zeroSumHyperplane n := by
  rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [SetLike.mem_coe, mem_zeroSumHyperplane_iff]
  simp only [vsub_eq_sub, PiLp.sub_apply, Finset.sum_sub_distrib, johnsonPair_sum hx,
    johnsonPair_sum hy, sub_self]

private lemma finrank_zeroSumHyperplane {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (zeroSumHyperplane n) = n - 1 := by
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ ∑ i : Fin n, z i
      map_add' := fun x y ↦ by simp [PiLp.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [PiLp.smul_apply, ← Finset.mul_sum] }
  have hker : LinearMap.ker f = zeroSumHyperplane n := by ext z; simp [f, mem_zeroSumHyperplane_iff]
  have hsurj : LinearMap.range f = ⊤ := eq_top_iff.mpr fun r _ ↦
    ⟨EuclideanSpace.single ⟨0, by omega⟩ r, by simp [f, PiLp.single_apply]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  rw [hker, hsurj, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrank; omega

/-- The affine hull of `johnsonConfig n` (`n ≥ 3`) has direction `zeroSumHyperplane n`, hence
dimension `n - 1`. -/
theorem finrank_vectorSpan_johnsonConfig {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℝ (vectorSpan ℝ (johnsonConfig n : Set (EuclideanSpace ℝ (Fin n)))) = n - 1 := by
  have hge : zeroSumHyperplane n ≤
      vectorSpan ℝ (johnsonConfig n : Set (EuclideanSpace ℝ (Fin n))) := fun z hz ↦ by
    rw [mem_zeroSumHyperplane_iff] at hz
    have hpair : ∀ a b : Fin n, a ≠ b →
        EuclideanSpace.single a (1 : ℝ) + EuclideanSpace.single b (1 : ℝ) ∈ johnsonConfig n :=
      fun a b hab ↦ (lt_or_gt_of_ne hab).elim mem_johnsonConfig_of_lt
        (fun h ↦ by rw [add_comm]; exact mem_johnsonConfig_of_lt h)
    have hdiff : ∀ i j : Fin n, i ≠ j →
        EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) ∈
          vectorSpan ℝ (johnsonConfig n : Set (EuclideanSpace ℝ (Fin n))) := fun i j hij ↦ by
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card by
          rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]; omega)
      rw [show EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ) =
        (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single k (1 : ℝ)) -ᵥ
          (EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single k (1 : ℝ)) by
        rw [vsub_eq_sub]; abel]
      exact vsub_mem_vectorSpan ℝ
        (hpair i k fun h ↦ hk (h ▸ Finset.mem_insert_self _ _))
        (hpair j k fun h ↦ hk (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    let i0 : Fin n := ⟨0, by omega⟩
    have hdecomp : z = ∑ i : Fin n, z i •
        (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single i0 (1 : ℝ)) := by
      ext k; rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.single_apply, mul_sub,
        Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      by_cases hk : k = i0
      · subst hk; simp [hz]
      · simp [hk]
    rw [hdecomp]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i = i0
    · subst hi; simp
    · exact Submodule.smul_mem _ _ (hdiff i i0 hi)
  rw [le_antisymm (vectorSpan_johnsonConfig_le n) hge, finrank_zeroSumHyperplane (by omega)]

/-- Linear map projecting `ℝ^{d+1}` orthogonally onto `zeroSumHyperplane (d + 1)` and identifying
it isometrically with `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def johnsonEmbedMap (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  let e : zeroSumHyperplane (d + 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (stdOrthonormalBasis ℝ (zeroSumHyperplane (d + 1))).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finCongr (by simpa using finrank_zeroSumHyperplane (n := d + 1) (Nat.succ_pos d))))
  e.toLinearMap.comp (Submodule.orthogonalProjectionOnto (zeroSumHyperplane (d + 1))).toLinearMap

/-- Definitional unfolding of `johnsonEmbedMap`. -/
theorem johnsonEmbedMap_def (d : ℕ) :
    johnsonEmbedMap d =
      ((stdOrthonormalBasis ℝ (zeroSumHyperplane (d + 1))).repr.trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (finCongr (by
            simpa using finrank_zeroSumHyperplane (n := d + 1) (Nat.succ_pos d))))).toLinearMap.comp
        (Submodule.orthogonalProjectionOnto (zeroSumHyperplane (d + 1))).toLinearMap :=
  rfl

private lemma johnsonEmbedMap_norm_sub {d : ℕ} {x y : EuclideanSpace ℝ (Fin (d + 1))}
    (hsub : x - y ∈ zeroSumHyperplane (d + 1)) :
    ‖johnsonEmbedMap d x - johnsonEmbedMap d y‖ = ‖x - y‖ := by
  rw [← map_sub]
  let e : zeroSumHyperplane (d + 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (stdOrthonormalBasis ℝ (zeroSumHyperplane (d + 1))).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finCongr (by simpa using finrank_zeroSumHyperplane (n := d + 1) (Nat.succ_pos d))))
  change ‖e (Submodule.orthogonalProjectionOnto (zeroSumHyperplane (d + 1)) (x - y))‖ = ‖x - y‖
  rw [e.norm_map]
  change ‖((Submodule.orthogonalProjectionOnto (zeroSumHyperplane (d + 1)) (x - y) :
    zeroSumHyperplane (d + 1)) : EuclideanSpace ℝ (Fin (d + 1)))‖ = ‖x - y‖
  rw [← Submodule.starProjection_apply, Submodule.starProjection_eq_self_iff.mpr hsub]

private lemma johnsonEmbedMap_dist_eq {d : ℕ} {x y : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ johnsonConfig (d + 1)) (hy : y ∈ johnsonConfig (d + 1)) :
    dist (johnsonEmbedMap d x) (johnsonEmbedMap d y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  refine johnsonEmbedMap_norm_sub ?_
  rw [mem_zeroSumHyperplane_iff]
  simp only [PiLp.sub_apply, Finset.sum_sub_distrib, johnsonPair_sum hx, johnsonPair_sum hy,
    sub_self]

/-- The Johnson configuration `J(d + 1, 2)` isometrically embedded into
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def johnsonConfigEmbedded (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (johnsonConfig (d + 1)).image (johnsonEmbedMap d)

/-- Definitional unfolding of `johnsonConfigEmbedded`: the image of `johnsonConfig (d + 1)` under
`johnsonEmbedMap d`. -/
theorem johnsonConfigEmbedded_def (d : ℕ) :
    johnsonConfigEmbedded d = (johnsonConfig (d + 1)).image (johnsonEmbedMap d) :=
  rfl

private lemma johnsonEmbedMap_injOn (d : ℕ) :
    Set.InjOn (johnsonEmbedMap d)
      (johnsonConfig (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
  fun _ hx _ hy heq ↦ dist_eq_zero.mp (by rw [← johnsonEmbedMap_dist_eq hx hy, heq, dist_self])

/-- The embedded Johnson configuration `J(d + 1, 2)` in `ℝ^d` has `(d + 1).choose 2` points. -/
@[simp] theorem card_johnsonConfigEmbedded (d : ℕ) :
    (johnsonConfigEmbedded d).card = (d + 1).choose 2 := by
  rw [johnsonConfigEmbedded, Finset.card_image_of_injOn (johnsonEmbedMap_injOn d),
    card_johnsonConfig]

/-- `johnsonConfigEmbedded d` is congruent to `johnsonConfig (d + 1)`. -/
theorem areCongruent_johnsonConfigEmbedded (d : ℕ) :
    (johnsonConfig (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1)))).AreCongruent
      (johnsonConfigEmbedded d : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [show (johnsonConfigEmbedded d : Set (EuclideanSpace ℝ (Fin d))) =
      johnsonEmbedMap d '' (johnsonConfig (d + 1) : Set _) by simp [johnsonConfigEmbedded]]
  exact ⟨Equiv.Set.imageOfInjOn (johnsonEmbedMap d) _ (johnsonEmbedMap_injOn d), fun x₁ x₂ ↦ by
    simp only [edist_dist]; exact congrArg ENNReal.ofReal (johnsonEmbedMap_dist_eq x₁.2 x₂.2).symm⟩

/-- Every pair of distinct points in `johnsonConfigEmbedded d` has squared distance `2` or `4`. -/
theorem hasSquaredDistancesIn_johnsonConfigEmbedded (d : ℕ) :
    (johnsonConfigEmbedded d : Set (EuclideanSpace ℝ (Fin d))).HasSquaredDistancesIn 2 4 :=
  (hasSquaredDistancesIn_johnsonConfig (d + 1)).of_areCongruent
    (areCongruent_johnsonConfigEmbedded d)

/-- For `d ≥ 3`, `johnsonConfigEmbedded d` has squared distance ratio `1 : 2`. -/
theorem isTwoDistanceSetWithSqRatio_johnsonConfigEmbedded {d : ℕ} (hd : 3 ≤ d) :
    (johnsonConfigEmbedded d : Set (EuclideanSpace ℝ (Fin d))).IsTwoDistanceSetWithSqRatio 1 2 :=
  (isTwoDistanceSetWithSqRatio_johnsonConfig (n := d + 1) (by omega)).of_areCongruent
    (areCongruent_johnsonConfigEmbedded d)

/-- For `d ≥ 3`, `johnsonConfigEmbedded d` is a two-distance set. -/
theorem isTwoDistanceSet_johnsonConfigEmbedded {d : ℕ} (hd : 3 ≤ d) :
    (johnsonConfigEmbedded d : Set (EuclideanSpace ℝ (Fin d))).IsTwoDistanceSet :=
  (isTwoDistanceSetWithSqRatio_johnsonConfigEmbedded hd).isTwoDistanceSet

/-- For `d ≥ 2`, `johnsonConfigEmbedded d` spans `EuclideanSpace ℝ (Fin d)` affinely. -/
theorem finrank_vectorSpan_johnsonConfigEmbedded {d : ℕ} (hd : 2 ≤ d) :
    Module.finrank ℝ (vectorSpan ℝ (johnsonConfigEmbedded d : Set (EuclideanSpace ℝ (Fin d)))) =
      d := by
  set S : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    (johnsonConfig (d + 1) : Set (EuclideanSpace ℝ (Fin (d + 1))))
  have hvec : vectorSpan ℝ (johnsonConfigEmbedded d : Set (EuclideanSpace ℝ (Fin d))) =
      LinearMap.range ((johnsonEmbedMap d).domRestrict (vectorSpan ℝ S)) := by
    rw [show (johnsonConfigEmbedded d : Set (EuclideanSpace ℝ (Fin d))) = johnsonEmbedMap d '' S by
        simp [johnsonConfigEmbedded, S],
      show LinearMap.range ((johnsonEmbedMap d).domRestrict (vectorSpan ℝ S)) =
        Submodule.map (johnsonEmbedMap d) (vectorSpan ℝ S) by ext v; simp [Submodule.mem_map],
      vectorSpan_def, vectorSpan_def, Submodule.map_span]
    congr 1; ext v; simp only [Set.mem_image, Set.mem_vsub, vsub_eq_sub]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦
        ⟨x - y, ⟨x, hx, y, hy, rfl⟩, by rw [map_sub, h]⟩,
      fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦
        ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by rw [← map_sub, h]⟩⟩
  have hinj : Function.Injective ((johnsonEmbedMap d).domRestrict (vectorSpan ℝ S)) := by
    intro u v h
    have hnorm := johnsonEmbedMap_norm_sub
      (Submodule.sub_mem _ (vectorSpan_johnsonConfig_le (d + 1) u.2)
        (vectorSpan_johnsonConfig_le (d + 1) v.2))
    rw [show johnsonEmbedMap d u.1 = johnsonEmbedMap d v.1 from h, sub_self, norm_zero] at hnorm
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hnorm.symm))
  rw [hvec, LinearMap.finrank_range_of_inj hinj,
    show Module.finrank ℝ (vectorSpan ℝ S) = d + 1 - 1 from
      finrank_vectorSpan_johnsonConfig (by omega)]
  omega

/-- For `d ≥ 2`, `johnsonConfigEmbedded d` is spherical. -/
theorem isSpherical_johnsonConfigEmbedded {d : ℕ} (hd : 2 ≤ d) :
    (johnsonConfigEmbedded d : Set (EuclideanSpace ℝ (Fin d))).IsSpherical := by
  obtain ⟨_, hsph⟩ := isSphericalInAffineSpan_johnsonConfig (n := d + 1) (by omega)
  let c₀ : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ) / ((d + 1 : ℕ) : ℝ))
  refine ⟨johnsonEmbedMap d c₀, 2 - 4 / ((d + 1 : ℕ) : ℝ), fun u hu ↦ ?_⟩
  rw [Finset.mem_coe, johnsonConfigEmbedded, Finset.mem_image] at hu; obtain ⟨x, hx, rfl⟩ := hu
  have hsum_c : ∑ k : Fin (d + 1), c₀ k = 2 := by
    simp only [c₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rw [johnsonEmbedMap_norm_sub (by
    rw [mem_zeroSumHyperplane_iff]
    simp only [PiLp.sub_apply, Finset.sum_sub_distrib, johnsonPair_sum hx, hsum_c, sub_self])]
  exact hsph x hx

end EuclideanSpace

/-! ## Section 3: Classical Absolute Bounds (Bannai–Stanton, DGS, and Musin) -/

namespace Set

section AbsoluteBounds

private lemma sum_sq_eq_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, (x i) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-! ### 3.1 Bannai–Stanton / Blokhuis Euclidean Bound -/

private noncomputable def blokhuisR (d : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, (MvPolynomial.X i) ^ 2

private noncomputable def blokhuisPoly {d : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial (Fin d) ℝ :=
  (∑ i : Fin d, (MvPolynomial.X i - MvPolynomial.C (x i)) ^ 2 - MvPolynomial.C a) *
  (∑ i : Fin d, (MvPolynomial.X i - MvPolynomial.C (x i)) ^ 2 - MvPolynomial.C b)

private lemma blokhuisPoly_decomp {d : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let Lx : MvPolynomial (Fin d) ℝ := ∑ i : Fin d, MvPolynomial.C (x i) * MvPolynomial.X i
    blokhuisPoly a b x =
      (blokhuisR d) ^ 2 - MvPolynomial.C 4 * (blokhuisR d * Lx) +
      MvPolynomial.C (2 * ‖x‖ ^ 2 - a - b) * blokhuisR d + MvPolynomial.C 4 * Lx ^ 2 -
      MvPolynomial.C (2 * (2 * ‖x‖ ^ 2 - a - b)) * Lx +
      MvPolynomial.C ((‖x‖ ^ 2 - a) * (‖x‖ ^ 2 - b)) := by
  intro Lx
  have hnorm : ∑ i : Fin d, (MvPolynomial.C (x i ^ 2) : MvPolynomial (Fin d) ℝ) =
      MvPolynomial.C (‖x‖ ^ 2) := by rw [← map_sum, sum_sq_eq_norm_sq]
  have hq : ∑ i : Fin d, (MvPolynomial.X i - MvPolynomial.C (x i)) ^ 2 =
      blokhuisR d - MvPolynomial.C 2 * Lx + MvPolynomial.C (‖x‖ ^ 2) := by
    have hexp : ∀ i : Fin d, (MvPolynomial.X i - MvPolynomial.C (x i)) ^ 2 =
        (MvPolynomial.X i) ^ 2 - MvPolynomial.C 2 * (MvPolynomial.C (x i) * MvPolynomial.X i) +
        MvPolynomial.C (x i ^ 2) := fun i ↦ by rw [map_pow, map_ofNat]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hnorm]; rfl
  rw [blokhuisPoly, hq]; simp only [map_mul, map_sub, map_ofNat]; ring

private lemma blokhuisPoly_homog {d : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    (hk : k = 3 ∨ k = 4) :
    MvPolynomial.homogeneousComponent k (blokhuisPoly a b x) =
      if k = 4 then (blokhuisR d) ^ 2
      else -(MvPolynomial.C 4 * (blokhuisR d *
        ∑ i : Fin d, MvPolynomial.C (x i) * MvPolynomial.X i)) := by
  set Lx : MvPolynomial (Fin d) ℝ := ∑ i : Fin d, MvPolynomial.C (x i) * MvPolynomial.X i
  have hC : ∀ (r : ℝ) {p : MvPolynomial (Fin d) ℝ} {m}, p.IsHomogeneous m →
      (MvPolynomial.C r * p).IsHomogeneous m := fun r _ _ hp ↦ by
    simpa using (MvPolynomial.isHomogeneous_C (Fin d) r).mul hp
  have hR : (blokhuisR d).IsHomogeneous 2 := MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
    simpa [sq] using (MvPolynomial.isHomogeneous_X ℝ i).mul (MvPolynomial.isHomogeneous_X ℝ i)
  have hL : Lx.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦
    hC (x i) (MvPolynomial.isHomogeneous_X ℝ i)
  have hR2 : ((blokhuisR d) ^ 2).IsHomogeneous 4 := by simpa [sq] using hR.mul hR
  have hL2 : (Lx ^ 2).IsHomogeneous 2 := by simpa [sq] using hL.mul hL
  rw [blokhuisPoly_decomp, map_add, map_sub, map_add, map_add, map_sub,
    MvPolynomial.homogeneousComponent_of_mem hR2,
    MvPolynomial.homogeneousComponent_of_mem (hC 4 (hR.mul hL)),
    MvPolynomial.homogeneousComponent_of_mem (hC _ hR),
    MvPolynomial.homogeneousComponent_of_mem (hC 4 hL2),
    MvPolynomial.homogeneousComponent_of_mem (hC _ hL),
    MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin d) _)]
  rcases hk with rfl | rfl <;> simp

private noncomputable def blokhuisGen (d : ℕ) :
    (Unit ⊕ Fin d ⊕ Sym2 (Fin d) ⊕ Fin d ⊕ Unit) → MvPolynomial (Fin d) ℝ
  | Sum.inl () => (blokhuisR d) ^ 2
  | Sum.inr (Sum.inl i) => blokhuisR d * MvPolynomial.X i
  | Sum.inr (Sum.inr (Sum.inl p)) =>
      Sym2.lift ⟨fun i j ↦ MvPolynomial.X i * MvPolynomial.X j, fun _ _ ↦ mul_comm _ _⟩ p
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => MvPolynomial.X i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => 1

private noncomputable def blokhuisSpace (d : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  Submodule.span ℝ (Set.range (blokhuisGen d))

private lemma blokhuisPoly_mem_space {d : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    blokhuisPoly a b x ∈ blokhuisSpace d := by
  have h1 : (1 : MvPolynomial (Fin d) ℝ) ∈ blokhuisSpace d :=
    Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), rfl⟩
  have hX : ∀ i, MvPolynomial.X i ∈ blokhuisSpace d :=
    fun i ↦ Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl i))), rfl⟩
  have hXX : ∀ i j, MvPolynomial.X i * MvPolynomial.X j ∈ blokhuisSpace d :=
    fun i j ↦ Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl s(i, j))), rfl⟩
  have hCm : ∀ (r : ℝ) {p}, p ∈ blokhuisSpace d → MvPolynomial.C r * p ∈ blokhuisSpace d :=
    fun r p hp ↦ by
      rw [show MvPolynomial.C r * p = r • p by simp [Algebra.smul_def]]
      exact Submodule.smul_mem _ _ hp
  set Lx : MvPolynomial (Fin d) ℝ := ∑ i : Fin d, MvPolynomial.C (x i) * MvPolynomial.X i
  have hRL : blokhuisR d * Lx ∈ blokhuisSpace d := by
    rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [show blokhuisR d * (MvPolynomial.C (x i) * MvPolynomial.X i) =
      MvPolynomial.C (x i) * (blokhuisR d * MvPolynomial.X i) by ring]
    exact hCm _ (Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩)
  have hL2 : Lx ^ 2 ∈ blokhuisSpace d := by
    rw [sq, Finset.sum_mul]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [show MvPolynomial.C (x i) * MvPolynomial.X i * (MvPolynomial.C (x j) * MvPolynomial.X j) =
      MvPolynomial.C (x i * x j) * (MvPolynomial.X i * MvPolynomial.X j) by rw [map_mul]; ring]
    exact hCm _ (hXX i j)
  rw [blokhuisPoly_decomp]
  exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.sub_mem _ (Submodule.subset_span ⟨Sum.inl (), rfl⟩) (hCm _ hRL))
    (hCm _ (Submodule.sum_mem _ fun i _ ↦ by simpa [sq] using hXX i i)))
    (hCm _ hL2)) (hCm _ (Submodule.sum_mem _ fun i _ ↦ hCm _ (hX i))))
    (by have := hCm ((‖x‖ ^ 2 - a) * (‖x‖ ^ 2 - b)) h1; rwa [mul_one] at this)

private lemma blokhuis_card_le_euclidean {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hS : (S : Set (EuclideanSpace ℝ (Fin d))).HasSquaredDistancesIn a b) :
    S.card ≤ (d + 2).choose 2 := by
  classical
  let v : S ⊕ Option (Fin d) → blokhuisSpace d :=
    Sum.elim (fun x ↦ ⟨blokhuisPoly a b x.1, blokhuisPoly_mem_space a b x.1⟩)
      (Option.elim' ⟨1, Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), rfl⟩⟩
        fun i ↦ ⟨MvPolynomial.X i,
          Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl i))), rfl⟩⟩)
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hpoly : ∑ x : S, g (Sum.inl x) • blokhuisPoly a b x.1 +
        g (Sum.inr none) • (1 : MvPolynomial (Fin d) ℝ) +
        ∑ i : Fin d, g (Sum.inr (some i)) • MvPolynomial.X i = 0 := by
      have h0 := congrArg Subtype.val hg; rw [Fintype.sum_sum_type, Fintype.sum_option] at h0
      simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero,
        v, Sum.elim_inl, Sum.elim_inr, Option.elim'_none, Option.elim'_some] at h0
      rwa [add_assoc]
    have hR_ne : (blokhuisR d) ≠ 0 := fun h0 ↦ by
      have hev := congrArg (MvPolynomial.aeval (fun _ : Fin d ↦ (1 : ℝ))) h0
      simp only [blokhuisR, map_sum, map_pow, MvPolynomial.aeval_X, one_pow, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, map_zero] at hev
      exact (Nat.cast_ne_zero.mpr (by omega) : (d : ℝ) ≠ 0) hev
    have hsum_c : ∑ x : S, g (Sum.inl x) = 0 := by
      have h4 := congrArg (MvPolynomial.homogeneousComponent 4) hpoly
      simp only [map_add, map_sum, map_smul, map_zero, blokhuisPoly_homog _ _ _ (Or.inr rfl),
        ↓reduceIte, MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_one _ _),
        MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X ℝ _)] at h4
      norm_num at h4; rw [← Finset.sum_smul] at h4
      exact (smul_eq_zero.mp h4).resolve_right (pow_ne_zero 2 hR_ne)
    have hsum_cx : ∀ i : Fin d, ∑ x : S, g (Sum.inl x) * x.1 i = 0 := by
      have h3 := congrArg (MvPolynomial.homogeneousComponent 3) hpoly
      simp only [map_add, map_sum, map_smul, map_zero, blokhuisPoly_homog _ _ _ (Or.inl rfl),
        MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_one _ _),
        MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X ℝ _)] at h3
      norm_num at h3
      have hfac : MvPolynomial.C 4 * blokhuisR d *
          ∑ i : Fin d, MvPolynomial.C (∑ x : S, g (Sum.inl x) * x.1 i) * MvPolynomial.X i = 0 := by
        rw [← h3, Finset.mul_sum]
        trans ∑ i : Fin d, ∑ x : S, g (Sum.inl x) • (MvPolynomial.C 4 *
            (blokhuisR d * (MvPolynomial.C (x.1 i) * MvPolynomial.X i)))
        · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by
            simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ ↦ by
            rw [← Finset.smul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have hlin0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by simp) hR_ne)
      intro i; simpa [Finset.sum_ite_eq'] using
        congrArg (MvPolynomial.aeval (fun j : Fin d ↦ if j = i then (1 : ℝ) else 0)) hlin0
    have hgx : ∀ x : S, g (Sum.inl x) = 0 := by
      have heval : ∀ y : S, g (Sum.inl y) * (a * b) + g (Sum.inr none) +
          ∑ i : Fin d, g (Sum.inr (some i)) * y.1 i = 0 := fun y ↦ by
        have hy := congrArg (MvPolynomial.aeval (fun i ↦ y.1 i)) hpoly
        have haev : ∀ x : S, MvPolynomial.aeval (fun i ↦ y.1 i) (blokhuisPoly a b x.1) =
            (‖y.1 - x.1‖ ^ 2 - a) * (‖y.1 - x.1‖ ^ 2 - b) := fun x ↦ by
          have hs : ∑ i : Fin d, (y.1 i - x.1 i) ^ 2 = ‖y.1 - x.1‖ ^ 2 := by
            simpa [PiLp.sub_apply] using sum_sq_eq_norm_sq (y.1 - x.1)
          simp only [blokhuisPoly, map_mul, map_sub, map_sum, map_pow, MvPolynomial.aeval_X,
            MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hs]
        simp only [map_add, map_sum, map_smul, map_one, map_zero, smul_eq_mul, haev,
          MvPolynomial.aeval_X, mul_one] at hy
        rw [Finset.sum_eq_single y (fun x _ hxy ↦ by
            rcases hS y.1 y.2 x.1 x.2 (fun h ↦ hxy (Subtype.ext h.symm)) with h | h <;> simp [h])
          (fun hy' ↦ absurd (Finset.mem_univ y) hy')] at hy
        simpa [sub_self, norm_zero, mul_assoc] using hy
      have hsq_sum : a * b * ∑ y : S, (g (Sum.inl y)) ^ 2 = 0 := by
        have hcomb : ∑ y : S, g (Sum.inl y) * (g (Sum.inl y) * (a * b) + g (Sum.inr none) +
            ∑ i : Fin d, g (Sum.inr (some i)) * y.1 i) = 0 :=
          Finset.sum_eq_zero fun y _ ↦ by rw [heval y, mul_zero]
        have hexp : ∑ y : S, g (Sum.inl y) * (g (Sum.inl y) * (a * b) + g (Sum.inr none) +
            ∑ i : Fin d, g (Sum.inr (some i)) * y.1 i) =
            a * b * ∑ y : S, (g (Sum.inl y)) ^ 2 + g (Sum.inr none) * ∑ y : S, g (Sum.inl y) +
            ∑ i : Fin d, g (Sum.inr (some i)) * ∑ y : S, g (Sum.inl y) * y.1 i := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
          · congr 1 <;> exact Finset.sum_congr rfl fun y _ ↦ by ring
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
        rw [hexp, hsum_c, mul_zero, add_zero] at hcomb
        simp_rw [hsum_cx, mul_zero, Finset.sum_const_zero, add_zero] at hcomb; exact hcomb
      have hsum0 := (mul_eq_zero.mp hsq_sum).resolve_left (mul_pos ha hb).ne'
      exact fun x ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sq_nonneg _).mp hsum0 x (Finset.mem_univ x))
    have hlin : g (Sum.inr none) • (1 : MvPolynomial (Fin d) ℝ) +
        ∑ i : Fin d, g (Sum.inr (some i)) • MvPolynomial.X i = 0 := by simpa [hgx] using hpoly
    have hconst : g (Sum.inr none) = 0 := by
      simpa using congrArg (MvPolynomial.aeval (fun _ : Fin d ↦ (0 : ℝ))) hlin
    rintro (x | (_ | i))
    · exact hgx x
    · exact hconst
    · simpa [hconst, Finset.sum_ite_eq'] using
        congrArg (MvPolynomial.aeval (fun j : Fin d ↦ if j = i then (1 : ℝ) else 0)) hlin
  have : Module.Finite ℝ (blokhuisSpace d) := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hle : Fintype.card (S ⊕ Option (Fin d)) ≤
      Fintype.card (Unit ⊕ Fin d ⊕ Sym2 (Fin d) ⊕ Fin d ⊕ Unit) :=
    hli.fintype_card_le_finrank.trans ((finrank_span_le_card _).trans
      (by convert Fintype.card_range_le (blokhuisGen d); rw [Set.toFinset_card]))
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_option, Fintype.card_fin,
    Fintype.card_unique, Sym2.card] at hle
  have hchoose : (d + 2).choose 2 = (d + 1).choose 2 + (d + 1) := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  omega

private lemma card_le_choose_add_two_of_finset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S : Finset E} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hS : (S : Set E).HasSquaredDistancesIn a b) :
    S.card ≤ (Module.finrank ℝ E + 2).choose 2 := by
  classical
  set d := Module.finrank ℝ E
  by_cases hd0 : d = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd0
    rw [hd0]; exact (Finset.card_le_one.mpr fun x _ y _ ↦ Subsingleton.elim x y).trans (by decide)
  · let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
    rw [← Finset.card_image_of_injective S e.injective]
    exact blokhuis_card_le_euclidean (Nat.pos_of_ne_zero hd0) ha hb
      (by rw [Finset.coe_image]; exact hS.image_isometry e.isometry)

/-- **Bannai–Stanton / Blokhuis finiteness**: any subset of a finite-dimensional real inner
product space with pairwise squared distances in `{a, b}` (`a, b > 0`) is finite. -/
theorem HasSquaredDistancesIn.finite {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hX : X.HasSquaredDistancesIn a b) : X.Finite := by
  by_contra hinf
  obtain ⟨S, hSX, hScard⟩ :=
    Set.Infinite.exists_subset_card_eq hinf ((Module.finrank ℝ E + 2).choose 2 + 1)
  have hle := card_le_choose_add_two_of_finset ha hb (hX.mono hSX); omega

/-- **Bannai–Stanton / Blokhuis absolute bound**: `X.ncard ≤ (Module.finrank ℝ E + 2).choose 2`. -/
theorem HasSquaredDistancesIn.ncard_le_choose_add_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hX : X.HasSquaredDistancesIn a b) :
    X.ncard ≤ (Module.finrank ℝ E + 2).choose 2 := by
  rw [Set.ncard_eq_toFinset_card X (hX.finite ha hb)]
  exact card_le_choose_add_two_of_finset ha hb (by simpa [Set.Finite.coe_toFinset] using hX)

private lemma pullback_vectorSpan {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} {c : E} {a b : ℝ} (hc : c ∈ affineSpan ℝ X)
    (ha : 0 < a) (hb : 0 < b) (hX : X.HasSquaredDistancesIn a b) :
    ∃ XV : Set (vectorSpan ℝ X), XV.HasSquaredDistancesIn a b ∧ X.ncard ≤ XV.ncard ∧
      ∀ t, X.IsSphericalOn c t → XV.IsSphericalOn 0 t := by
  let V := vectorSpan ℝ X; let XV : Set V := (fun v : V ↦ (v : E) + c) ⁻¹' X
  have hinj : Function.Injective (fun v : V ↦ (v : E) + c) :=
    fun _ _ h ↦ Subtype.ext (add_right_cancel h)
  have hsub : X ⊆ (fun v : V ↦ (v : E) + c) '' XV := fun x hx ↦
    ⟨⟨x - c, by
      change x -ᵥ c ∈ vectorSpan ℝ X; rw [← direction_affineSpan ℝ X]
      exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ X hx) hc⟩,
      by simpa [XV] using hx, by simp⟩
  have hXV : XV.HasSquaredDistancesIn a b := fun u hu v hv huv ↦ by
    simpa [add_sub_add_right_eq_sub] using hX _ hu _ hv (fun h ↦ huv (hinj h))
  exact ⟨XV, hXV, (Set.ncard_le_ncard hsub ((hXV.finite ha hb).image _)).trans_eq
    (Set.ncard_image_of_injective XV hinj), fun t ht v hv ↦ by simpa [XV, sub_zero] using ht _ hv⟩

/-- **Affine-hull Bannai–Stanton / Blokhuis bound**: `X.ncard ≤ (dim aff(X) + 2).choose 2`. -/
theorem HasSquaredDistancesIn.ncard_le_choose_vectorSpan_add_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hX : X.HasSquaredDistancesIn a b) :
    X.ncard ≤ (Module.finrank ℝ (vectorSpan ℝ X) + 2).choose 2 := by
  by_cases hne : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨XV, hXV, hle, _⟩ := pullback_vectorSpan (subset_affineSpan ℝ X hx₀) ha hb hX
    exact hle.trans (hXV.ncard_le_choose_add_two ha hb)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; exact Nat.zero_le _

/-! ### 3.2 Delsarte–Goethals–Seidel and Musin Spherical Bounds -/

private lemma inner_eq_of_spherical {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {t : ℝ} (hx : ‖x‖ ^ 2 = t) (hy : ‖y‖ ^ 2 = t) : ⟪x, y⟫_ℝ = t - ‖x - y‖ ^ 2 / 2 := by
  have h := norm_sub_sq_real x y; rw [hx, hy] at h; linarith

private lemma two_mul_choose_add_self (d : ℕ) : 2 * ((d + 1).choose 2 + d) = d * (d + 3) := by
  induction d with
  | zero => rfl
  | succ m ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; linarith

private lemma dgs_bound_euclidean {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {t α β : ℝ}
    (ht : 0 < t) (hsph : ∀ z ∈ Z, ‖z‖ ^ 2 = t) (hα : α ≠ t) (hβ : β ≠ t)
    (hinner : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → ⟪x, y⟫_ℝ = α ∨ ⟪x, y⟫_ℝ = β) :
    Z.Finite ∧ Z.ncard ≤ d * (d + 3) / 2 := by
  classical
  let S := {x : EuclideanSpace ℝ (Fin d) // ‖x‖ ^ 2 = t}
  let basis : Sym2 (Fin d) ⊕ Fin d → (S → ℝ)
    | Sum.inl p => fun x ↦ Sym2.lift ⟨fun i j ↦ x.1 i * x.1 j, fun _ _ ↦ mul_comm _ _⟩ p
    | Sum.inr i => fun x ↦ x.1 i
  let W := Submodule.span ℝ (Set.range basis)
  have hconst : ∀ c : ℝ, (fun _ : S ↦ c) ∈ W := fun c ↦ by
    rw [show (fun _ : S ↦ c) = (c / t) • ∑ i : Fin d, basis (Sum.inl s(i, i)) by
      ext x; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, basis, Sym2.lift_mk, ← sq,
        sum_sq_eq_norm_sq, x.2, div_mul_cancel₀ _ ht.ne']]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.subset_span ⟨Sum.inl s(i, i), rfl⟩)
  have hlin : ∀ z : EuclideanSpace ℝ (Fin d), (fun x : S ↦ ⟪x.1, z⟫_ℝ) ∈ W := fun z ↦ by
    rw [show (fun x : S ↦ ⟪x.1, z⟫_ℝ) = ∑ i : Fin d, z i • basis (Sum.inr i) by
      ext x; simp [PiLp.inner_apply, basis]]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩)
  have hquad : ∀ z : EuclideanSpace ℝ (Fin d), (fun x : S ↦ ⟪x.1, z⟫_ℝ ^ 2) ∈ W := fun z ↦ by
    rw [show (fun x : S ↦ ⟪x.1, z⟫_ℝ ^ 2) =
        ∑ i : Fin d, ∑ j : Fin d, (z i * z j) • basis (Sum.inl s(i, j)) by
      ext x; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul,
        Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basis, Sym2.lift_mk]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl s(i, j), rfl⟩)
  let p : Z → W := fun z ↦ ⟨fun x ↦ (⟪x.1, z.1⟫_ℝ - α) * (⟪x.1, z.1⟫_ℝ - β), by
    rw [show (fun x : S ↦ (⟪x.1, z.1⟫_ℝ - α) * (⟪x.1, z.1⟫_ℝ - β)) =
        (fun x ↦ ⟪x.1, z.1⟫_ℝ ^ 2) + (-(α + β)) • (fun x ↦ ⟪x.1, z.1⟫_ℝ) +
        (fun _ ↦ α * β) by ext x; simp; ring]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hquad z.1)
      (Submodule.smul_mem _ _ (hlin z.1))) (hconst _)⟩
  have hli : LinearIndependent ℝ p := by
    rw [linearIndependent_iff']; intro s g hg z hz
    have hev := congrArg (fun f : W ↦ f.1 ⟨z.1, hsph z.1 z.2⟩) hg
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ZeroMemClass.coe_zero, Pi.zero_apply, p] at hev
    rw [← Finset.add_sum_erase s _ hz, real_inner_self_eq_norm_sq, hsph z.1 z.2,
      Finset.sum_eq_zero fun y hy ↦ by
        rcases hinner z.1 z.2 y.1 y.2
          (fun h ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h.symm)) with h | h <;> simp [h],
      add_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_right
      (mul_ne_zero (sub_ne_zero.mpr hα.symm) (sub_ne_zero.mpr hβ.symm))
  have : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hfin : Z.Finite := Set.finite_coe_iff.mp hli.finite
  have : Fintype Z := hfin.fintype
  have hcard : Fintype.card Z ≤ Fintype.card (Sym2 (Fin d) ⊕ Fin d) :=
    hli.fintype_card_le_finrank.trans ((finrank_span_le_card _).trans
      (by convert Fintype.card_range_le basis; rw [Set.toFinset_card]))
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card Z hfin, Set.Finite.toFinset_eq_toFinset]
  simp only [Set.toFinset_card]
  have hdim : Fintype.card (Sym2 (Fin d) ⊕ Fin d) = d * (d + 3) / 2 := by
    rw [Fintype.card_sum, Sym2.card, Fintype.card_fin]; have := two_mul_choose_add_self d; omega
  exact hcard.trans_eq hdim

/-- **Delsarte–Goethals–Seidel spherical bound**: `X.ncard ≤ d * (d + 3) / 2` for `X` on a sphere
of squared radius `t > 0` with squared distances in `{a, b}` (`a, b > 0`). -/
theorem ncard_le_dgs_of_isSphericalOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} {c : E} {t a b : ℝ}
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hsph : X.IsSphericalOn c t) (hdist : X.HasSquaredDistancesIn a b) :
    X.ncard ≤ Module.finrank ℝ E * (Module.finrank ℝ E + 3) / 2 := by
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  let f : E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun x ↦ e (x - c)
  have hZsph : ∀ z ∈ f '' X, ‖z‖ ^ 2 = t := by
    rintro _ ⟨x, hx, rfl⟩; rw [show f x = e (x - c) from rfl, e.norm_map]; exact hsph x hx
  have hZin : ∀ u ∈ f '' X, ∀ v ∈ f '' X, u ≠ v →
      ⟪u, v⟫_ℝ = t - a / 2 ∨ ⟪u, v⟫_ℝ = t - b / 2 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ huv
    rw [inner_eq_of_spherical (hZsph _ ⟨x, hx, rfl⟩) (hZsph _ ⟨y, hy, rfl⟩),
      show f x - f y = e (x - y) by simp [f, ← map_sub], e.norm_map]
    rcases hdist x hx y hy (fun h ↦ huv (congrArg f h)) with h | h <;> simp [h]
  have hbound := (dgs_bound_euclidean ht hZsph (by linarith) (by linarith) hZin).2
  rwa [Set.ncard_image_of_injective X (fun _ _ h ↦ sub_left_inj.mp (e.injective h))] at hbound

/-- **Affine-hull DGS spherical bound**: `X.ncard ≤ r * (r + 3) / 2` where `r = dim aff(X)`. -/
theorem ncard_le_dgs_of_isSphericalInAffineSpan {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} {c : E} {t a b : ℝ}
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hsph : X.IsSphericalInAffineSpan c t) (hdist : X.HasSquaredDistancesIn a b) :
    X.ncard ≤ Module.finrank ℝ (vectorSpan ℝ X) * (Module.finrank ℝ (vectorSpan ℝ X) + 3) / 2 := by
  obtain ⟨XV, hXV, hle, hVsph⟩ := pullback_vectorSpan hsph.1 ha hb hdist
  exact hle.trans (ncard_le_dgs_of_isSphericalOn ht ha hb (hVsph t hsph.2) hXV)

/-- **Musin's spherical bound (inner-product form)**: for `Z` on the sphere `‖z‖² = t > 0` with
distinct inner products in `{α, β}` (`α, β < t`, `0 ≤ α + β`), `Z.ncard ≤ (d + 1).choose 2`. -/
theorem ncard_le_musin_of_inner_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Z : Set E} {t α β : ℝ}
    (ht : 0 < t) (hα : α < t) (hβ : β < t) (hsum : 0 ≤ α + β)
    (hsph : ∀ z ∈ Z, ‖z‖ ^ 2 = t)
    (hinner : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → ⟪x, y⟫_ℝ = α ∨ ⟪x, y⟫_ℝ = β) :
    Z.ncard ≤ (Module.finrank ℝ E + 1).choose 2 := by
  classical
  set d := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  let W : Set (EuclideanSpace ℝ (Fin d)) := e '' Z
  have hWsph : ∀ w ∈ W, ‖w‖ ^ 2 = t := by rintro _ ⟨z, hz, rfl⟩; rw [e.norm_map]; exact hsph z hz
  have hWin : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → ⟪u, v⟫_ℝ = α ∨ ⟪u, v⟫_ℝ = β := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ huv
    rw [e.inner_map_map]; exact hinner x hx y hy fun h ↦ huv (congrArg e h)
  have hfinW : W.Finite := (dgs_bound_euclidean ht hWsph hα.ne hβ.ne hWin).1
  rw [← Set.ncard_image_of_injective Z e.injective]; change W.ncard ≤ (d + 1).choose 2
  have : Fintype W := hfinW.fintype; by_contra! hgt
  rw [Set.ncard_eq_toFinset_card W hfinW, Set.Finite.toFinset_eq_toFinset] at hgt
  simp only [Set.toFinset_card] at hgt
  let Q : W → (Sym2 (Fin d) → ℝ) := fun w p ↦
    Sym2.lift ⟨fun i j ↦ w.1 i * w.1 j, fun _ _ ↦ mul_comm _ _⟩ p
  have hnot_li : ¬ LinearIndependent ℝ Q := fun hli ↦ by
    have hcard := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin] at hcard; omega
  rw [Fintype.linearIndependent_iff] at hnot_li; push Not at hnot_li
  obtain ⟨c, hc_rel, w₀, hw₀⟩ := hnot_li
  have hQ0 : ∀ i j : Fin d, ∑ w : W, c w * (w.1 i * w.1 j) = 0 := fun i j ↦ by
    simpa [Q, Finset.sum_apply, smul_eq_mul] using congrFun hc_rel s(i, j)
  have hsum_c : ∑ w : W, c w = 0 := by
    have htr : t * ∑ w : W, c w = 0 := by
      calc t * ∑ w : W, c w = ∑ w : W, c w * ‖w.1‖ ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ ↦ by rw [hWsph w.1 w.2, mul_comm]
        _ = ∑ i : Fin d, ∑ w : W, c w * (w.1 i * w.1 i) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [← sum_sq_eq_norm_sq, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := Finset.sum_eq_zero fun i _ ↦ hQ0 i i
    exact (mul_eq_zero.mp htr).resolve_left ht.ne'
  have hway1 : ∑ u : W, ∑ v : W, c u * c v * ((⟪u.1, v.1⟫_ℝ - α) * (⟪u.1, v.1⟫_ℝ - β)) =
      (t - α) * (t - β) * ∑ w : W, (c w) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single u (fun v _ hvu ↦ by
        rcases hWin u.1 u.2 v.1 v.2 (fun h ↦ hvu (Subtype.ext h.symm)) with h | h <;> simp [h])
      (fun hu ↦ absurd (Finset.mem_univ u) hu), real_inner_self_eq_norm_sq, hWsph u.1 u.2]; ring
  have hsq0 : ∑ u : W, ∑ v : W, c u * c v * ⟪u.1, v.1⟫_ℝ ^ 2 = 0 := by
    have hterm : ∀ u v : W, c u * c v * ⟪u.1, v.1⟫_ℝ ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, (c u * (u.1 i * u.1 j)) * (c v * (v.1 i * v.1 j)) := fun u v ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm]
    trans ∑ u : W, ∑ i : Fin d, ∑ j : Fin d,
        (c u * (u.1 i * u.1 j)) * ∑ v : W, c v * (v.1 i * v.1 j)
    · refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum ..).symm
    · simp [hQ0]
  have hlin_sq : ∑ u : W, ∑ v : W, c u * c v * ⟪u.1, v.1⟫_ℝ = ‖∑ w : W, c w • w.1‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [inner_sum]; exact Finset.sum_congr rfl fun v _ ↦ by
      rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
  have hway2 : ∑ u : W, ∑ v : W, c u * c v * ((⟪u.1, v.1⟫_ℝ - α) * (⟪u.1, v.1⟫_ℝ - β)) =
      -(α + β) * ‖∑ w : W, c w • w.1‖ ^ 2 := by
    have hexp : ∀ u v : W, c u * c v * ((⟪u.1, v.1⟫_ℝ - α) * (⟪u.1, v.1⟫_ℝ - β)) =
        c u * c v * ⟪u.1, v.1⟫_ℝ ^ 2 - (α + β) * (c u * c v * ⟪u.1, v.1⟫_ℝ) +
        α * β * (c u * c v) := fun u v ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsq0, hlin_sq, hsum_c]; simp only [mul_zero, Finset.sum_const_zero]; ring
  have hpos : 0 < (t - α) * (t - β) * ∑ w : W, (c w) ^ 2 :=
    mul_pos (mul_pos (sub_pos.mpr hα) (sub_pos.mpr hβ))
      (lt_of_lt_of_le (sq_pos_of_ne_zero hw₀)
        (Finset.single_le_sum (fun w _ ↦ sq_nonneg (c w)) (Finset.mem_univ w₀)))
  have := sq_nonneg ‖∑ w : W, c w • w.1‖; nlinarith

/-- **Musin's spherical bound**: for `X` on a sphere of squared radius `t` with squared distances in
`{a, b}` (`a, b > 0`) and `a + b ≤ 4 * t`, `X.ncard ≤ (d + 1).choose 2`. -/
theorem ncard_le_musin_of_isSphericalOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} {c : E} {t a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (htab : a + b ≤ 4 * t)
    (hsph : X.IsSphericalOn c t) (hdist : X.HasSquaredDistancesIn a b) :
    X.ncard ≤ (Module.finrank ℝ E + 1).choose 2 := by
  let f : E → E := fun x ↦ x - c
  have hZin : ∀ u ∈ f '' X, ∀ v ∈ f '' X, u ≠ v →
      ⟪u, v⟫_ℝ = t - a / 2 ∨ ⟪u, v⟫_ℝ = t - b / 2 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ huv
    rw [inner_eq_of_spherical (hsph x hx) (hsph y hy), show f x - f y = x - y by simp [f]]
    rcases hdist x hx y hy (fun h ↦ huv (congrArg f h)) with h | h <;> simp [h]
  have hbound := ncard_le_musin_of_inner_mem (by linarith) (by linarith) (by linarith) (by linarith)
    (by rintro _ ⟨x, hx, rfl⟩; exact hsph x hx) hZin
  rwa [Set.ncard_image_of_injective X (fun _ _ h ↦ sub_left_inj.mp h)] at hbound

/-- **Affine-hull Musin spherical bound**: for `X` spherical in `affineSpan ℝ X` with
`a + b ≤ 4 * t`, `X.ncard ≤ (Module.finrank ℝ (vectorSpan ℝ X) + 1).choose 2`. -/
theorem ncard_le_musin_of_isSphericalInAffineSpan {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} {c : E} {t a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (htab : a + b ≤ 4 * t)
    (hsph : X.IsSphericalInAffineSpan c t) (hdist : X.HasSquaredDistancesIn a b) :
    X.ncard ≤ (Module.finrank ℝ (vectorSpan ℝ X) + 1).choose 2 := by
  obtain ⟨XV, hXV, hle, hVsph⟩ := pullback_vectorSpan hsph.1 ha hb hdist
  exact hle.trans (ncard_le_musin_of_isSphericalOn ha hb htab (hVsph t hsph.2) hXV)

end AbsoluteBounds

end Set

/-! ## Section 4: Extremal Functions and Nontrivial Witnesses -/

namespace EuclideanSpace

/-- The maximum cardinality of a two-distance set in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def twoDistanceMax (d : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ X : Set (EuclideanSpace ℝ (Fin d)), X.IsTwoDistanceSet ∧ X.ncard = n}

theorem twoDistanceMax_def (d : ℕ) :
    twoDistanceMax d =
      sSup {n : ℕ | ∃ X : Set (EuclideanSpace ℝ (Fin d)), X.IsTwoDistanceSet ∧ X.ncard = n} := rfl

/-- The maximum cardinality of a two-distance set in `EuclideanSpace ℝ (Fin d)` with squared
distance ratio `(κ - 1) : κ`. -/
noncomputable def twoDistanceRatioMax (κ d : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ X : Set (EuclideanSpace ℝ (Fin d)),
    X.IsTwoDistanceSetWithSqRatio ((κ : ℝ) - 1) κ ∧ X.ncard = n}

theorem twoDistanceRatioMax_def (κ d : ℕ) :
    twoDistanceRatioMax κ d =
      sSup {n : ℕ | ∃ X : Set (EuclideanSpace ℝ (Fin d)),
        X.IsTwoDistanceSetWithSqRatio ((κ : ℝ) - 1) κ ∧ X.ncard = n} := rfl

/-- Cardinalities of two-distance sets in `ℝ^d` are bounded above by `(d + 2).choose 2`. -/
theorem bddAbove_twoDistanceCards (d : ℕ) :
    BddAbove {n : ℕ | ∃ X : Set (EuclideanSpace ℝ (Fin d)), X.IsTwoDistanceSet ∧ X.ncard = n} :=
  ⟨(d + 2).choose 2, by
    rintro n ⟨X, ⟨a, b, ha, hab, hdist, _, _⟩, rfl⟩
    simpa [finrank_euclideanSpace_fin] using hdist.ncard_le_choose_add_two ha (ha.trans hab)⟩

/-- Cardinalities of ratio-`(κ - 1) : κ` two-distance sets in `ℝ^d` are bounded above. -/
theorem bddAbove_twoDistanceRatioCards (κ d : ℕ) :
    BddAbove {n : ℕ | ∃ X : Set (EuclideanSpace ℝ (Fin d)),
      X.IsTwoDistanceSetWithSqRatio ((κ : ℝ) - 1) κ ∧ X.ncard = n} :=
  ⟨(d + 2).choose 2, by
    rintro n ⟨X, hX, rfl⟩; obtain ⟨a, b, ha, hab, hdist, _, _⟩ := hX.isTwoDistanceSet
    simpa [finrank_euclideanSpace_fin] using hdist.ncard_le_choose_add_two ha (ha.trans hab)⟩

theorem _root_.Set.IsTwoDistanceSet.ncard_le_twoDistanceMax {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (h : X.IsTwoDistanceSet) :
    X.ncard ≤ twoDistanceMax d := le_csSup (bddAbove_twoDistanceCards d) ⟨X, h, rfl⟩

/-- `twoDistanceMax d ≤ (d + 2).choose 2`. -/
theorem twoDistanceMax_le_choose (d : ℕ) : twoDistanceMax d ≤ (d + 2).choose 2 := by
  by_cases hne :
      {n : ℕ | ∃ X : Set (EuclideanSpace ℝ (Fin d)), X.IsTwoDistanceSet ∧ X.ncard = n}.Nonempty
  · refine csSup_le hne ?_; rintro n ⟨X, ⟨a, b, ha, hab, hdist, _, _⟩, rfl⟩
    simpa [finrank_euclideanSpace_fin] using hdist.ncard_le_choose_add_two ha (ha.trans hab)
  · rw [twoDistanceMax, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

theorem _root_.Set.IsTwoDistanceSetWithSqRatio.ncard_le_twoDistanceRatioMax {κ d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (h : X.IsTwoDistanceSetWithSqRatio ((κ : ℝ) - 1) κ) :
    X.ncard ≤ twoDistanceRatioMax κ d := le_csSup (bddAbove_twoDistanceRatioCards κ d) ⟨X, h, rfl⟩

/-- `twoDistanceRatioMax κ d ≤ twoDistanceMax d`. -/
theorem twoDistanceRatioMax_le_twoDistanceMax (κ d : ℕ) :
    twoDistanceRatioMax κ d ≤ twoDistanceMax d := by
  by_cases hne : {n : ℕ | ∃ X : Set (EuclideanSpace ℝ (Fin d)),
      X.IsTwoDistanceSetWithSqRatio ((κ : ℝ) - 1) κ ∧ X.ncard = n}.Nonempty
  · refine csSup_le hne ?_; rintro n ⟨X, hX, rfl⟩; exact hX.isTwoDistanceSet.ncard_le_twoDistanceMax
  · rw [twoDistanceRatioMax, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

/-- For `d ≥ 3`, `(d + 1).choose 2 ≤ twoDistanceRatioMax 2 d`. -/
theorem choose_le_twoDistanceRatioMax_two {d : ℕ} (hd : 3 ≤ d) :
    (d + 1).choose 2 ≤ twoDistanceRatioMax 2 d := by
  have h : (johnsonConfigEmbedded d : Set (EuclideanSpace ℝ (Fin d))).IsTwoDistanceSetWithSqRatio
      ((2 : ℕ) - 1 : ℝ) (2 : ℕ) := by
    norm_num; exact isTwoDistanceSetWithSqRatio_johnsonConfigEmbedded hd
  simpa [Set.ncard_coe_finset, card_johnsonConfigEmbedded] using h.ncard_le_twoDistanceRatioMax

/-- For `d ≥ 3`, `(d + 1).choose 2 ≤ twoDistanceMax d`. -/
theorem choose_le_twoDistanceMax {d : ℕ} (hd : 3 ≤ d) :
    (d + 1).choose 2 ≤ twoDistanceMax d :=
  (choose_le_twoDistanceRatioMax_two hd).trans (twoDistanceRatioMax_le_twoDistanceMax 2 d)

/-! ### Nontrivial Positive and Negative Witnesses -/

/-- Positive `[Nontrivial]` witness: `johnsonConfig 4` in `ℝ^4` is a 6-point two-distance set with
squared distance ratio `1 : 2`. -/
theorem johnsonConfig_four_witness :
    (johnsonConfig 4 : Set (EuclideanSpace ℝ (Fin 4))).IsTwoDistanceSetWithSqRatio 1 2 ∧
      (johnsonConfig 4 : Set (EuclideanSpace ℝ (Fin 4))).IsTwoDistanceSet ∧
      (johnsonConfig 4).card = 6 :=
  ⟨isTwoDistanceSetWithSqRatio_johnsonConfig (le_refl 4),
    isTwoDistanceSet_johnsonConfig (le_refl 4), by rw [card_johnsonConfig]; decide⟩

/-- Negative witness: the empty set is not a two-distance set. -/
@[simp] theorem empty_not_isTwoDistanceSet {E : Type*} [NormedAddCommGroup E] :
    ¬ (∅ : Set E).IsTwoDistanceSet := by rintro ⟨_, _, _, _, _, ⟨x, hx, _⟩, _⟩; exact hx

/-- Negative witness: a singleton set is not a two-distance set. -/
@[simp] theorem singleton_not_isTwoDistanceSet {E : Type*} [NormedAddCommGroup E]
    (x : E) : ¬ ({x} : Set E).IsTwoDistanceSet := by
  rintro ⟨a, _, ha, _, _, ⟨u, hu, v, hv, h⟩, _⟩
  rw [Set.mem_singleton_iff] at hu hv; subst hu; subst hv; simp at h; linarith

/-- Non-degenerate negative witness in `ℝ²`: four equally spaced collinear points
`{0, e₀, 2 • e₀, 3 • e₀}` realize three distinct squared distances (`1`, `4`, `9`), so they do not
form a two-distance set. -/
theorem collinear_four_not_isTwoDistanceSet :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let X : Set (EuclideanSpace ℝ (Fin 2)) := {0, e₀, (2 : ℝ) • e₀, (3 : ℝ) • e₀}
    X.ncard = 4 ∧ ¬ X.IsTwoDistanceSet := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm_smul : ∀ s t : ℝ, ‖s • e₀ - t • e₀‖ ^ 2 = (s - t) ^ 2 := by
    intro s t
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, he₀, mul_one, sq_abs]
  have hne : ∀ s t : ℝ, s ≠ t → s • e₀ ≠ t • e₀ := fun s t hst h ↦ by
    have := hnorm_smul s t
    rw [h, sub_self, norm_zero, zero_pow (by decide)] at this
    exact hst (sub_eq_zero.mp (sq_eq_zero_iff.mp this.symm))
  have h01 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₀ := by simpa using hne 0 1 (by norm_num)
  have h02 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ (2 : ℝ) • e₀ := by simpa using hne 0 2 (by norm_num)
  have h03 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ (3 : ℝ) • e₀ := by simpa using hne 0 3 (by norm_num)
  have h12 : e₀ ≠ (2 : ℝ) • e₀ := by simpa using hne 1 2 (by norm_num)
  have h13 : e₀ ≠ (3 : ℝ) • e₀ := by simpa using hne 1 3 (by norm_num)
  have h23 : (2 : ℝ) • e₀ ≠ (3 : ℝ) • e₀ := hne 2 3 (by norm_num)
  refine ⟨?_, ?_⟩
  · have hfs : ({0, e₀, (2 : ℝ) • e₀, (3 : ℝ) • e₀} : Set (EuclideanSpace ℝ (Fin 2))) =
        (({0, e₀, (2 : ℝ) • e₀, (3 : ℝ) • e₀} : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) := by simp
    rw [hfs, Set.ncard_coe_finset]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  · rintro ⟨a, b, _, hab, hdist, _, _⟩
    have h1 := hdist 0 (by simp) e₀ (by simp [e₀]) h01
    have h4 := hdist 0 (by simp) ((2 : ℝ) • e₀) (by simp [e₀]) h02
    have h9 := hdist 0 (by simp) ((3 : ℝ) • e₀) (by simp [e₀]) h03
    have hd1 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - e₀‖ ^ 2 = 1 := by
      simpa using hnorm_smul 0 1
    have hd4 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - (2 : ℝ) • e₀‖ ^ 2 = 4 := by
      have := hnorm_smul 0 2; simpa using this.trans (by norm_num)
    have hd9 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - (3 : ℝ) • e₀‖ ^ 2 = 9 := by
      have := hnorm_smul 0 3; simpa using this.trans (by norm_num)
    rw [hd1] at h1; rw [hd4] at h4; rw [hd9] at h9
    rcases h1 with rfl | rfl <;> rcases h4 with h4 | h4 <;> rcases h9 with h9 | h9 <;> linarith

end EuclideanSpace
