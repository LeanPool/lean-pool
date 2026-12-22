/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Rigidity.AntipodalSkeleton
public import LeanPool.KalaiD5.Rigidity.StressDimension

/-!
# The negative stress sector

* `finrank_eqLoads_inf_evenLoads_vectorSpan`: for `X` finite with `-X = X` and `0 ∉ X`,
  `2 dim (Eq(X) ∩ L^ev(E)) + 2 k = k |X|` with `k = dim W_X`, with no hypothesis `W_X = E`. Proof:
  transport along the inclusion `W_X → E` (`eqLoads_image`) to `finrank_eqLoads_inf_evenLoads`;
  the pushforward of loads along the inclusion preserves and reflects evenness.
* `PolytopeSet.toricG2_eq_two_mul_finrank_negStressSpace`: for `P` centred
  at `0` of dimension `d ≥ 3` and an antipodal apex choice,
  `g₂^tor(P) = 2 dim S^-(B_P) + C(d, 2) - d`, that is `g₂^tor(P) - d(d-3)/2 = 2 dim S^-(B_P)`.
  Proof: `Row(B_P) = Eq(V(P))` (`whiteley_rigidity`), the sector count
  (`IsAntipodal.finrank_negStressSpace`), even equilibrium loads on `V(P)`, and
  `|B_P| = f₁ + Δ₂` (`PolytopeSet.ncard_twoSkeleton`), combined in `ℤ`.
* `PolytopeSet.toricTau_eq_two_mul_finrank_negStressSpace`: for `d = 5`, `τ(P) = 2 dim S^-(B_P)`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Even equilibrium loads, span form -/

/-- A set `X` with `-X = X` lies in its vector span: `x = (x - (-x)) / 2`. -/
private theorem subset_vectorSpan_of_neg_mem {X : Set E} (hneg : ∀ x ∈ X, -x ∈ X) :
    X ⊆ vectorSpan ℝ X := fun x hx ↦ by
  have h2 : x - -x ∈ vectorSpan ℝ X := vsub_mem_vectorSpan ℝ hx (hneg x hx)
  have hx2 : x = (1 / 2 : ℝ) • (x - -x) := by
    rw [sub_neg_eq_add, ← two_smul ℝ x, smul_smul]
    norm_num
  rw [hx2]
  exact Submodule.smul_mem _ _ h2

/-- Pushing loads forward along the inclusion of a subspace `W` preserves and reflects evenness. -/
private theorem pushforward_subtype_mem_evenLoads_iff (W : Submodule ℝ E) (f : W →₀ W) :
    (Finsupp.lmapDomain E ℝ W.subtype.toAffineMap ∘ₗ
      Finsupp.mapRange.linearMap W.subtype.toAffineMap.linear) f ∈ evenLoads ↔
      f ∈ evenLoads := by
  set L := Finsupp.lmapDomain E ℝ W.subtype.toAffineMap ∘ₗ
    Finsupp.mapRange.linearMap W.subtype.toAffineMap.linear
  have happly : ∀ w : W, L f w = (f w : E) := fun w ↦ by
    change Finsupp.mapDomain W.subtype (Finsupp.mapRange W.subtype (map_zero _) f) (W.subtype w) = _
    rw [Finsupp.mapDomain_apply_of_injective W.injective_subtype, Finsupp.mapRange_apply]
    rfl
  have hzero : ∀ x : E, x ∉ range W.subtype → L f x = 0 := fun x hx ↦
    Finsupp.mapDomain_of_notMem_range _ _ hx
  rw [mem_evenLoads_iff, mem_evenLoads_iff]
  constructor
  · intro h w
    refine Subtype.ext ?_
    rw [← happly, ← happly, Submodule.coe_neg]
    exact h _
  · intro h x
    by_cases hx : x ∈ range W.subtype
    · obtain ⟨w, rfl⟩ := hx
      rw [Submodule.subtype_apply, ← Submodule.coe_neg, happly, happly, h w]
    · have hx' : -x ∉ range W.subtype := fun ⟨w, hw⟩ ↦ hx ⟨-w, by
        rw [map_neg, hw, neg_neg]⟩
      rw [hzero x hx, hzero _ hx']

/-- **Even equilibrium loads, span form**: for a finite `X ⊆ E`
with `-X = X` and `0 ∉ X`, and `k = dim W_X`, `2 dim (Eq(X) ∩ L^ev(E)) + 2 k = k |X|`. No
hypothesis `W_X = E` is needed, since `Eq(X)` takes values in `W_X`: the statement is transported
to `W_X` along the inclusion (`eqLoads_image`), where it is `finrank_eqLoads_inf_evenLoads`. -/
theorem finrank_eqLoads_inf_evenLoads_vectorSpan {X : Set E} (hX : X.Finite)
    (hneg : ∀ x ∈ X, -x ∈ X) (h0 : (0 : E) ∉ X) :
    2 * finrank ℝ ↥(eqLoads X ⊓ evenLoads) + 2 * finrank ℝ ↥(vectorSpan ℝ X) =
      finrank ℝ ↥(vectorSpan ℝ X) * X.ncard := by
  set W := vectorSpan ℝ X
  let φ : W →ᵃ[ℝ] E := W.subtype.toAffineMap
  have hφ : Function.Injective φ := W.injective_subtype
  set Y : Set W := φ ⁻¹' X
  have himage : φ '' Y = X := image_preimage_eq_of_subset fun x hx ↦
    ⟨⟨x, subset_vectorSpan_of_neg_mem hneg hx⟩, rfl⟩
  have hYneg : ∀ y ∈ Y, -y ∈ Y := fun y hy ↦ by
    change ((-y : W) : E) ∈ X
    rw [Submodule.coe_neg]
    exact hneg _ hy
  have hY0 : (0 : W) ∉ Y := h0
  -- `vectorSpan ℝ Y = ⊤`: its image under the inclusion is `vectorSpan ℝ X = W`
  have htop : vectorSpan ℝ Y = ⊤ := by
    apply Submodule.map_injective_of_injective W.injective_subtype
    have h := AffineMap.map_vectorSpan φ (s := Y)
    rw [himage] at h
    rw [Submodule.map_subtype_top]
    exact h
  have hcard : Y.ncard = X.ncard := by
    rw [← himage, Set.ncard_image_of_injective _ hφ]
  have key := finrank_eqLoads_inf_evenLoads (hX.preimage hφ.injOn) hYneg hY0 htop
  -- transport of `Eq ∩ L^ev` along the inclusion
  set L := Finsupp.lmapDomain E ℝ φ ∘ₗ Finsupp.mapRange.linearMap φ.linear
  have hLinj : Function.Injective L := fun f g hfg ↦ by
    ext w
    have hf := Finsupp.mapDomain_apply_of_injective hφ (Finsupp.mapRange φ.linear (map_zero _) f) w
    have hg := Finsupp.mapDomain_apply_of_injective hφ (Finsupp.mapRange φ.linear (map_zero _) g) w
    rw [Finsupp.mapRange_apply] at hf hg
    have h := congrArg (fun F : E →₀ E ↦ F (φ w)) hfg
    simp only [L, LinearMap.coe_comp, Function.comp_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapRange.linearMap_apply] at h
    rw [hf, hg] at h
    exact congrArg Subtype.val (W.injective_subtype h)
  have hXL : eqLoads X = (eqLoads Y).map L := by
    rw [← eqLoads_image φ hφ, himage]
  have hL : eqLoads X ⊓ evenLoads = (eqLoads Y ⊓ evenLoads).map L := by
    ext g
    rw [Submodule.mem_inf, hXL]
    constructor
    · rintro ⟨⟨f, hf, rfl⟩, hgev⟩
      exact ⟨f, ⟨hf, (pushforward_subtype_mem_evenLoads_iff W f).1 hgev⟩, rfl⟩
    · rintro ⟨f, ⟨hf, hfev⟩, rfl⟩
      exact ⟨⟨f, hf, rfl⟩, (pushforward_subtype_mem_evenLoads_iff W f).2 hfev⟩
  have hfin : finrank ℝ ↥(eqLoads X ⊓ evenLoads) = finrank ℝ ↥(eqLoads Y ⊓ evenLoads) := by
    rw [hL]
    exact (Submodule.equivMapOfInjective L hLinj _).finrank_eq.symm
  rw [hfin, ← hcard]
  exact key

/-! ### The negative stress sector -/

namespace PolytopeSet

/-- For a polytope `P` centred at `0` of dimension `d ≥ 3` and an
antipodal apex choice, `g₂^tor(P) = 2 dim S^-(B_P) + C(d, 2) - d` in `ℤ`. Since
`C(d, 2) - d = d(d-3)/2`, this is `g₂^tor(P) - d(d-3)/2 = 2 dim S^-(B_P)`. -/
theorem toricG2_eq_two_mul_finrank_negStressSpace {P : Set E} (hP : PolytopeSet P)
    (hc : CentralAt 0 P) (hd : 3 ≤ finrank ℝ (vectorSpan ℝ P)) {a : ApexChoice P}
    (ha : a.IsAntipodal) :
    toricG2 P = 2 * (finrank ℝ ↥(negStressSpace (twoSkeleton P a)) : ℤ) +
      ((finrank ℝ (vectorSpan ℝ P)).choose 2 : ℤ) - (finrank ℝ (vectorSpan ℝ P) : ℤ) := by
  -- sector count, with `Row(B_P) = Eq(V(P))`
  have hsec := (ha.isAntipodal_twoSkeleton hc hd).finrank_negStressSpace
    (hP.finite_twoSkeleton a)
  rw [whiteley_rigidity hP hd rfl a] at hsec
  -- even equilibrium loads on `V(P)`
  have hP0 : P ≠ {0} := by
    rintro rfl
    rw [vectorSpan_singleton, finrank_bot] at hd
    omega
  have hev := finrank_eqLoads_inf_evenLoads_vectorSpan hP.extremePoints_finite
    (fun x hx ↦ by
      rw [← hc.neg_extremePoints]
      exact Set.neg_mem_neg.2 hx)
    (hc.zero_notMem_extremePoints hP0)
  rw [hP.vectorSpan_extremePoints] at hev
  -- `|B_P| = f₁ + Δ₂` and `C(d+1, 2) = C(d, 2) + d`
  have hcount := hP.ncard_twoSkeleton a
  have hchoose : (finrank ℝ (vectorSpan ℝ P) + 1).choose 2 =
      (finrank ℝ (vectorSpan ℝ P)).choose 2 + finrank ℝ (vectorSpan ℝ P) := by
    rw [Nat.choose_succ_succ' _ 1, Nat.choose_one_right, add_comm]
  have hsec' : 2 * (finrank ℝ ↥(negStressSpace (twoSkeleton P a)) : ℤ) +
      2 * (finrank ℝ ↥(eqLoads (Set.extremePoints ℝ P) ⊓ evenLoads) : ℤ) =
      ((twoSkeleton P a).ncard : ℤ) := by
    exact_mod_cast hsec
  have hev' : 2 * (finrank ℝ ↥(eqLoads (Set.extremePoints ℝ P) ⊓ evenLoads) : ℤ) +
      2 * (finrank ℝ (vectorSpan ℝ P) : ℤ) =
      (finrank ℝ (vectorSpan ℝ P) : ℤ) * ((Set.extremePoints ℝ P).ncard : ℤ) := by
    exact_mod_cast hev
  have hchoose' : ((finrank ℝ (vectorSpan ℝ P) + 1).choose 2 : ℤ) =
      ((finrank ℝ (vectorSpan ℝ P)).choose 2 : ℤ) + (finrank ℝ (vectorSpan ℝ P) : ℤ) := by
    exact_mod_cast hchoose
  rw [toricG2]
  linarith

/-- **The case `d = 5`**: for a polytope `P` centred at `0` of dimension `5`
and an antipodal apex choice, `τ(P) = 2 dim S^-(B_P)`, since `C(5, 2) - 5 = 5`. -/
theorem toricTau_eq_two_mul_finrank_negStressSpace {P : Set E} (hP : PolytopeSet P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ (vectorSpan ℝ P) = 5) {a : ApexChoice P}
    (ha : a.IsAntipodal) :
    toricTau P = 2 * (finrank ℝ ↥(negStressSpace (twoSkeleton P a)) : ℤ) := by
  rw [toricTau, hP.toricG2_eq_two_mul_finrank_negStressSpace hc (by omega) ha, h5]
  norm_num [Nat.choose]
  ring

end PolytopeSet

end KalaiD5
