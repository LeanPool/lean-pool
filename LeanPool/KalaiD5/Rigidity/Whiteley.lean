/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Rigidity.DehnAlexandrov
public import LeanPool.KalaiD5.Rigidity.Transport
public import LeanPool.KalaiD5.Rigidity.WhiteleyStep

/-!
# Whiteley's rigidity theorem at actual coordinates

`whiteley_rigidity`: for a polytope `R` of dimension `d ≥ 3` and any apex choice,
`Row(B_R) = Eq(V(R))`.

Proof: induction on `d ≥ 3`, simultaneously over all real vector spaces `E` of one universe, all
polytopes of dimension `d` in `E` and all apex choices.
* `d = 3` is `PolytopeSet.rowspace_twoSkeleton_of_finrank_eq_three`.
* Step (0), the reduction to `aff R = E`: for `v₀ ∈ R`, put `E' = vectorSpan ℝ R`, which has
  dimension `d + 1`, and `φ : E' →ᵃ[ℝ] E`, `z ↦ z + v₀`, injective with linear part the
  inclusion. Then `R' = φ ⁻¹' R` is a polytope (`PolytopeSet.preimage_of_injective`) spanning
  `E'`, and `φ '' R' = R`. Apex choices, rowspaces and equilibrium loads transport along `φ`
  (`rowspace_twoSkeleton_image`).
* Steps (1)-(4) are `PolytopeSet.rowspace_twoSkeleton_of_vectorSpan_eq_top` in `E'`, with the
  induction hypothesis at the type `E'`.

No finite-dimensionality of `E` is assumed: `E'` is finite-dimensional because `R` is a polytope.
-/

@[expose] public section

open Module Set

universe u

namespace KalaiD5

section Transport

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- The preimage of a polytope `P` under an injective affine map `φ` whose range contains `P` is a
polytope: it is the convex hull of the preimage of a finite set spanning `P`. -/
theorem PolytopeSet.preimage_of_injective {P : Set E} (hP : PolytopeSet P) (φ : E' →ᵃ[ℝ] E)
    (hφ : Function.Injective φ) (hPφ : P ⊆ range φ) : PolytopeSet (φ ⁻¹' P) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  have hfin : (φ ⁻¹' (S : Set E)).Finite := S.finite_toSet.preimage hφ.injOn
  refine ⟨hfin.toFinset, ?_⟩
  rw [hfin.coe_toFinset]
  have h : φ '' convexHull ℝ (φ ⁻¹' (S : Set E)) = convexHull ℝ (S : Set E) := by
    rw [AffineMap.image_convexHull,
      image_preimage_eq_of_subset ((subset_convexHull ℝ _).trans hPφ)]
  rw [← h, preimage_image_eq _ hφ]

/-- Step (0) of Whiteley's rigidity theorem, transport: if `Row(B_{R'}) = Eq(V(R'))` for every apex
choice on the polytope `R'`, and `φ` is an injective affine map, then the same holds for
`R = φ '' R'` and every apex choice on `R`. -/
theorem rowspace_twoSkeleton_image (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ) {R' : Set E'}
    (hR' : PolytopeSet R')
    (h : ∀ a' : ApexChoice R', rowspace (twoSkeleton R' a') = eqLoads (Set.extremePoints ℝ R'))
    {R : Set E} (hR : φ '' R' = R) (a : ApexChoice R) :
    rowspace (twoSkeleton R a) = eqLoads (Set.extremePoints ℝ R) := by
  subst hR
  obtain ⟨a', ha'⟩ := hR'.exists_apexChoice_twoSkeleton_image φ hφ a
  rw [ha', rowspace_image_map, h a', extremePoints_image_of_injective φ hφ, eqLoads_image φ hφ]

end Transport

/-- The induction of Whiteley's rigidity theorem, quantified over every real vector space in the
universe `u`, so that the induction hypothesis applies to `E' = vectorSpan ℝ R`. -/
private theorem whiteley_rigidity_aux {d : ℕ} (hd : 3 ≤ d) :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {R : Set E}, PolytopeSet R →
      finrank ℝ (vectorSpan ℝ R) = d → ∀ a : ApexChoice R,
        rowspace (twoSkeleton R a) = eqLoads (Set.extremePoints ℝ R) := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro E _ _ R hR hdim a
    exact hR.rowspace_twoSkeleton_of_finrank_eq_three hdim a
  | succ d hd ih =>
    intro E _ _ R hR hdim a
    -- Step (0): the reduction to `aff R = E`.
    obtain ⟨v₀, hv₀⟩ : R.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => by
      rw [h, vectorSpan_empty, finrank_bot] at hdim
      omega
    set E' := vectorSpan ℝ R
    have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
    let φ : E' →ᵃ[ℝ] E :=
      ⟨fun z => (z : E) + v₀, E'.subtype, fun p v => by simp [vadd_eq_add, add_assoc]⟩
    have hφ : Function.Injective φ := fun z w h => Subtype.ext (add_right_cancel h)
    have hrange : R ⊆ range φ := fun x hx =>
      ⟨⟨x - v₀, vsub_mem_vectorSpan ℝ hx hv₀⟩, sub_add_cancel x v₀⟩
    have himage : φ '' (φ ⁻¹' R) = R := image_preimage_eq_of_subset hrange
    have hR' : PolytopeSet (φ ⁻¹' R) := hR.preimage_of_injective φ hφ hrange
    -- `vectorSpan ℝ R' = ⊤`: its image under the inclusion is `vectorSpan ℝ R = E'`.
    have htop : vectorSpan ℝ (φ ⁻¹' R) = ⊤ := by
      apply Submodule.map_injective_of_injective E'.injective_subtype
      have h := AffineMap.map_vectorSpan φ (s := φ ⁻¹' R)
      rw [himage] at h
      rw [Submodule.map_subtype_top]
      exact h
    exact rowspace_twoSkeleton_image φ hφ hR'
      (PolytopeSet.rowspace_twoSkeleton_of_vectorSpan_eq_top hR' hd htop hdim
        fun Q hQ hQd a' => ih hQ hQd a') himage a

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Actual-coordinate rigidity of the triangulated two-skeleton.** For
a polytope `R` of dimension `d ≥ 3` and any apex choice `a`, the rowspace of the triangulated
two-skeleton `B_R` is the space of equilibrium loads on the vertices of `R`:
`Row(B_R) = Eq(V(R))`. -/
theorem whiteley_rigidity {R : Set E} (hR : PolytopeSet R) {d : ℕ} (hd : 3 ≤ d)
    (hdim : finrank ℝ (vectorSpan ℝ R) = d) (a : ApexChoice R) :
    rowspace (twoSkeleton R a) = eqLoads (Set.extremePoints ℝ R) :=
  whiteley_rigidity_aux hd hR hdim a

end KalaiD5
