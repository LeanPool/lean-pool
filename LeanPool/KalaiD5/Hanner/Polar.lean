/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FreeSum
public import LeanPool.KalaiD5.Hanner.Standard
public import LeanPool.KalaiD5.Hanner.Structure

/-!
# The polar of a Hanner polytope is Hanner

* `hanner_prod`, `hanner_freeSum`: the product `A ×ˢ B` and the free sum
  `conv ((A ×ˢ {0}) ∪ ({0} ×ˢ B))` of Hanner polytopes are Hanner in `V × W`;
* `polar_prod`: for polytopes with core point `0`, `(A × B)° = conv (A° × {0} ∪ {0} × B°)`, up to
  `Module.dualProdDualEquivDual`. The inclusion `⊆` is the bipolar theorem for the free sum
  (`polar_freeSum` and `PolytopeSet.polar_polar`);
* `StdHanner.hanner_polar`: the polar of a standard Hanner polytope is Hanner, by induction on
  `StdHanner`: the polar of a free sum is the product of the polars (`polar_freeSum`), the polar of
  a product is the free sum of the polars (`polar_prod`);
* `Hanner.polar` (`KalaiD5.Hanner.polar`): the polar of a Hanner polytope is Hanner, with no
  finite-dimensionality hypothesis (a Hanner polytope forces finite dimension through
  `hanner_iff_exists_stdHanner`);
* `hanner_polar_iff`: for a polytope `P ∋ 0`, `polar P` is Hanner iff `P` is (bipolar theorem).

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

section ProdFreeSum

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {A : Set V} {B : Set W}

/-- The product of Hanner polytopes is a Hanner polytope in `V × W`. -/
theorem hanner_prod (hA : Hanner A) (hB : Hanner B) : Hanner (A ×ˢ B) := by
  have hP := HannerIn.prod (hannerIn_range_inl hA) (hannerIn_range_inr hB)
    (LinearMap.disjoint_inl_inr (R := ℝ) (M := V) (M₂ := W))
  rw [LinearMap.sup_range_inl_inr, ← image_coprod_prod, LinearMap.coprod_inl_inr,
    LinearMap.id_coe, Set.image_id] at hP
  exact hP

/-- The free sum of Hanner polytopes is a Hanner polytope in `V × W`. -/
theorem hanner_freeSum (hA : Hanner A) (hB : Hanner B) :
    Hanner (convexHull ℝ ((A ×ˢ {0}) ∪ ({0} ×ˢ B))) := by
  have hP := HannerIn.freeSum (hannerIn_range_inl hA) (hannerIn_range_inr hB)
    (LinearMap.disjoint_inl_inr (R := ℝ) (M := V) (M₂ := W))
  rw [LinearMap.sup_range_inl_inr, ← image_coprod_prod_zero_union, LinearMap.coprod_inl_inr,
    LinearMap.id_coe, Set.image_id] at hP
  exact hP

end ProdFreeSum

section PolarProd

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {A : Set V} {B : Set W}

/-- The polar of a product of polytopes with core point `0` is the free sum of the polars, up to
the canonical linear equivalence `Dual V × Dual W ≃ₗ Dual (V × W)`. For `⊆`, the free sum
`F = conv (A° × {0} ∪ {0} × B°)` is a polytope containing `0`, so by the bipolar theorem a point
lies in `F` iff every functional of `F°` is at most `1` on it; and `F° = A°° × B°°` consists of the
evaluations at points of `A` and `B`. -/
theorem polar_prod (hA : PolytopeSet A) (hB : PolytopeSet B)
    (hA0 : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ A) (hB0 : ∀ y : W, ∃ t : ℝ, 0 < t ∧ t • y ∈ B) :
    polar (A ×ˢ B) = Module.dualProdDualEquivDual ℝ V W ''
      convexHull ℝ ((polar A ×ˢ {0}) ∪ ({0} ×ˢ polar B)) := by
  have hA' := hA.polytopeSet_polar hA0
  have hB' := hB.polytopeSet_polar hB0
  have hF := hA'.freeSum hB'
  have hF0 : (0 : Module.Dual ℝ V × Module.Dual ℝ W) ∈
      convexHull ℝ ((polar A ×ˢ {0}) ∪ ({0} ×ˢ polar B)) :=
    subset_convexHull ℝ _ (Or.inl ⟨zero_mem_polar A, rfl⟩)
  have hA0' : (0 : V) ∈ A := zero_mem_of_core hA0
  have hB0' : (0 : W) ∈ B := zero_mem_of_core hB0
  ext ℓ
  constructor
  · intro hℓ
    refine ⟨(Module.dualProdDualEquivDual ℝ V W).symm ℓ, ?_, by simp⟩
    rw [hF.mem_iff_forall_mem_polar hF0]
    intro ℓ' hℓ'
    rw [polar_freeSum, hA.polar_polar hA0', hB.polar_polar hB0'] at hℓ'
    obtain ⟨⟨α, β⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩ := hℓ'
    have := hℓ (a, b) ⟨ha, hb⟩
    have e : ℓ (a, b) = ℓ (a, 0) + ℓ (0, b) := by rw [← map_add]; simp
    simp only [Module.dualProdDualEquivDual_apply]
    simpa [e] using this
  · rintro ⟨φ, hφ, rfl⟩
    have hsub : (polar A ×ˢ {0}) ∪ ({0} ×ˢ polar B) ⊆
        (Module.dualProdDualEquivDual ℝ V W) ⁻¹' polar (A ×ˢ B) := by
      rintro ⟨f, g⟩ (⟨hf, hg⟩ | ⟨hf, hg⟩)
      · rw [mem_singleton_iff] at hg
        subst hg
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        simpa [Module.dualProdDualEquivDual_apply] using hf a ha
      · rw [mem_singleton_iff] at hf
        subst hf
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        simpa [Module.dualProdDualEquivDual_apply] using hg b hb
    have hconv : Convex ℝ ((Module.dualProdDualEquivDual ℝ V W) ⁻¹' polar (A ×ˢ B)) :=
      (convex_polar _).linear_preimage (Module.dualProdDualEquivDual ℝ V W).toLinearMap
    exact convexHull_min hsub hconv hφ

end PolarProd

section StdPolar

/-- Polar of the standard interval: `[-1, 1]°` is the segment between `±π` in `Dual (Fin 1 → ℝ)`,
where `π` is the coordinate functional. -/
private theorem polar_Icc_eq_segment :
    polar (Set.Icc (-1 : Fin 1 → ℝ) 1) =
      segment ℝ (-LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) := by
  set π : Module.Dual ℝ (Fin 1 → ℝ) := LinearMap.proj 0 with hπ
  have himg : (LinearMap.toSpanSingleton ℝ (Module.Dual ℝ (Fin 1 → ℝ)) π) '' segment ℝ (-1 : ℝ) 1 =
      segment ℝ (-π) π := by
    simpa using image_segment ℝ (LinearMap.toSpanSingleton ℝ (Module.Dual ℝ (Fin 1
      → ℝ)) π).toAffineMap
      (-1 : ℝ) 1
  rw [← himg, segment_eq_Icc (by norm_num)]
  ext ℓ
  have hℓ : ℓ = (ℓ 1) • π := by
    refine LinearMap.ext fun x => ?_
    have hx : x = x 0 • (1 : Fin 1 → ℝ) := by
      funext i
      simp [Subsingleton.elim i 0]
    conv_lhs => rw [hx]
    simp [hπ, mul_comm]
  constructor
  · intro h
    have h1 : ℓ 1 ≤ 1 := h 1 ⟨fun i => by norm_num, le_rfl⟩
    have h2 : -ℓ 1 ≤ 1 := by
      have := h (-1) ⟨le_rfl, fun i => by norm_num⟩
      simpa using this
    exact ⟨ℓ 1, ⟨by linarith, h1⟩, by simpa using hℓ.symm⟩
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩ x ⟨hx1, hx2⟩
    have h0 : x 0 ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx1 0, hx2 0⟩
    simp only [LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, hπ, LinearMap.coe_proj,
      Function.eval, smul_eq_mul]
    nlinarith [h0.1, h0.2]

variable {n : ℕ}

/-- **The polar of a standard Hanner polytope is Hanner** (in `Dual (Fin n → ℝ)`), by induction on
`StdHanner`: the polar of a free sum is the product of the polars (`polar_freeSum`) and the polar of
a product is the free sum of the polars (`polar_prod`). -/
theorem StdHanner.hanner_polar {H : Set (Fin n → ℝ)} (h : StdHanner n H) : Hanner (polar H) := by
  induction h with
  | point =>
    have h0 : polar ({0} : Set (Fin 0 → ℝ)) = {0} := by
      ext ℓ
      simp only [mem_singleton_iff]
      exact ⟨fun _ => Subsingleton.elim _ _, fun h x hx => by simp [h]⟩
    rw [h0, Hanner, show (⊤ : Submodule ℝ (Module.Dual ℝ (Fin 0 → ℝ))) = ⊥ from
      Subsingleton.elim _ _]
    exact .zero
  | interval =>
    rw [Hanner, polar_Icc_eq_segment]
    have hπ : (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) ≠ 0 := by
      intro h
      have := congrArg (fun f => f (1 : Fin 1 → ℝ)) h
      simp at this
    have hspan : (ℝ ∙ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)) = ⊤ := by
      refine eq_top_iff.mpr fun ℓ _ => Submodule.mem_span_singleton.mpr ⟨ℓ 1, ?_⟩
      refine LinearMap.ext fun x => ?_
      have hx : x = x 0 • (1 : Fin 1 → ℝ) := by
        funext i
        simp [Subsingleton.elim i 0]
      conv_rhs => rw [hx]
      simp [mul_comm]
    rw [← hspan]
    exact .interval hπ
  | @prod n m A B hA hB ihA ihB =>
    have hAh : Hanner A := hA.hannerIn
    have hBh : Hanner B := hB.hannerIn
    have hA0 := CentralAt.core_zero hAh.polytopeSet hAh.fullDim hAh.centralAt
    have hB0 := CentralAt.core_zero hBh.polytopeSet hBh.fullDim hBh.centralAt
    rw [polar_image_linearEquiv, polar_prod hAh.polytopeSet hBh.polytopeSet hA0 hB0,
      ← LinearEquiv.image_symm_eq_preimage, hanner_image_linearEquiv_iff,
      hanner_image_linearEquiv_iff]
    exact hanner_freeSum ihA ihB
  | @freeSum n m A B hA hB ihA ihB =>
    rw [polar_image_linearEquiv, polar_freeSum, ← LinearEquiv.image_symm_eq_preimage,
      hanner_image_linearEquiv_iff, hanner_image_linearEquiv_iff]
    exact hanner_prod ihA ihB

end StdPolar

section Main

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Polar of a Hanner polytope**: the polar of a Hanner polytope is a Hanner polytope, in the dual
space.
No finite-dimensionality hypothesis is needed: a Hanner polytope forces `E` to be finite-dimensional
(`hanner_iff_exists_stdHanner`). The proof writes `P = e '' H` with `H` standard, transports the
polar along `e` (`polar_image_linearEquiv`) and applies `StdHanner.hanner_polar`. -/
theorem Hanner.polar {P : Set E} (h : Hanner P) : Hanner (KalaiD5.polar P) := by
  obtain ⟨n, e, H, hH, rfl⟩ := hanner_iff_exists_stdHanner.1 h
  rw [polar_image_linearEquiv, ← LinearEquiv.image_symm_eq_preimage,
    hanner_image_linearEquiv_iff]
  exact hH.hanner_polar

/-- **Polar of a Hanner polytope, iff form**: for a polytope `P` containing `0`, the polar is Hanner
iff `P`
is. The forward direction applies `Hanner.polar` in `Dual E` and the bipolar theorem
`PolytopeSet.polar_polar`, which identifies `polar (polar P)` with the image of `P` under
`Module.evalEquiv`. -/
theorem hanner_polar_iff [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P) (h0 : (0 :
    E) ∈ P) :
    Hanner (polar P) ↔ Hanner P := by
  refine ⟨fun h => ?_, Hanner.polar⟩
  have h' := Hanner.polar h
  rwa [hP.polar_polar h0, hanner_image_linearEquiv_iff] at h'

end Main

end KalaiD5
