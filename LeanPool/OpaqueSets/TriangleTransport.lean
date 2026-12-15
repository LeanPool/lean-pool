/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.DualDiskTransport
public import LeanPool.OpaqueSets.PlanarSeed

/-! Affine transport of the perimeter excess of a finite opaque segment family. -/

@[expose] public section

namespace OpaqueSets

open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal

private theorem interval_cost (p q : ℝ) : volume.real (uIcc p q) = |p - q| := by
  cases le_total p q with
  | inl h => rw [uIcc_of_le h, Real.volume_real_Icc_of_le h, abs_of_nonpos (sub_nonpos.mpr h),
    neg_sub]
  | inr h => rw [uIcc_of_ge h, Real.volume_real_Icc_of_le h, abs_of_nonneg (sub_nonneg.mpr h)]

/-- The projected intervals of a finite opaque segment family cover the full
projection of every chord of its convex target. -/
theorem opaque_projected_chord {ι : Type*} [Fintype ι] {K : Set (Space 2)} (hc : Convex ℝ K)
    (a b : ι → Space 2) (hop : BlocksLines K (⋃ i, segment ℝ (a i) (b i)))
    (u p q : Space 2) (hp : p ∈ K) (hq : q ∈ K) :
    |⟪u, p - q⟫_ℝ| ≤ ∑ i, |⟪u, a i - b i⟫_ℝ| := by
  classical
  by_cases hu : u = 0
  · subst u; simp
  let L := innerSL ℝ u
  let v : Space 2 := WithLp.toLp 2 ![-u 1, u 0]
  have hv : v ≠ 0 := by
    intro he
    apply hu
    have h0 := congrArg (fun x : Space 2 => x 0) he
    have h1 := congrArg (fun x : Space 2 => x 1) he
    ext i
    fin_cases i
    · simpa [v, PiLp.toLp_apply] using h1
    · simpa [v, PiLp.toLp_apply] using h0
  have hperp : L v = 0 := by
    change ⟪u, v⟫_ℝ = 0
    simp [PiLp.inner_apply, Fin.sum_univ_two, v, mul_comm]
  let I (i : ι) := uIcc (L (a i)) (L (b i))
  have hs (x y : Space 2) : L '' segment ℝ x y = uIcc (L x) (L y) := by
    rw [← segment_eq_uIcc]
    exact image_segment ℝ L.toLinearMap.toAffineMap x y
  have hcover : uIcc (L p) (L q) ⊆ ⋃ i, I i := by
    rw [← hs p q]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, ht⟩ := hop z (hc.segment_subset hp hq hz) v hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    refine mem_iUnion.mpr ⟨i,?_⟩
    change L z ∈ uIcc (L (a i)) (L (b i))
    rw [← hs]
    exact ⟨z + t • v, hi, by simp [hperp]⟩
  have hfin : volume (⋃ i, I i)≠⊤ :=
    (isCompact_iUnion (fun i => (isCompact_uIcc : IsCompact (I i)))).measure_ne_top
  have h := (measureReal_mono (μ := volume) hcover hfin).trans
    (measureReal_iUnion_fintype_le (μ := volume) I)
  simp only [I, interval_cost] at h
  simpa only [L, innerSL_apply_apply, inner_sub_right] using h

private theorem triangle_projection_variation {p q r M : ℝ}
    (h0 : |p - q| ≤ M) (h1 : |q - r| ≤ M) (h2 : |r - p| ≤ M) :
    (|p - q| + |q - r| + |r - p|) / 2 ≤ M := by
  rcases le_total p q with hpq | hpq <;> rcases le_total q r with hqr | hqr <;>
    rcases le_total r p with hrp | hrp <;>
    simp_all only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos] <;>
    grind [abs_eq_max_neg]

/-- Transfer for the signed sum of actual edge lengths, with an arbitrary affine
linear part and its centered displacement vectors. -/
theorem triangle_segment_excess_transport {ι : Type*} [Fintype ι] {K : Set (Space 2)}
    (hc : Convex ℝ K) (a b : ι → Space 2)
    (hop : BlocksLines K (⋃ i, segment ℝ (a i) (b i)))
    (p q r : Space 2) (hp : p ∈ K) (hq : q ∈ K) (hr : r ∈ K)
    (A : Space 2 ≃ₗ[ℝ] Space 2) {s : ℝ} (hs : 0 < s)
    (hmin : ∀ x : Space 2, ‖(planarAdjoint A).symm x‖ ≤ s⁻¹ * ‖x‖) :
    s ^ 3 / |A.toLinearMap.det| *
      ((∑ i,‖a i - b i‖) - (‖p - q‖ + ‖q - r‖ + ‖r - p‖) / 2) ≤
      (∑ i,‖A (a i - b i)‖) - (‖A (p - q)‖ + ‖A (q - r)‖ + ‖A (r - p)‖) / 2 := by
  let v : ι ⊕ Fin 3 → Space 2 := Sum.elim (fun i => a i - b i) ![p - q, q - r, r - p]
  let c : ι ⊕ Fin 3 → ℝ := Sum.elim (fun _ => 1) (fun _ => -(1 / 2))
  have hall (u : Space 2) : 0 ≤ ∑ i, c i * |⟪u, v i⟫_ℝ| := by
    have h0 := opaque_projected_chord hc a b hop u p q hp hq
    have h1 := opaque_projected_chord hc a b hop u q r hq hr
    have h2 := opaque_projected_chord hc a b hop u r p hr hp
    have hv := triangle_projection_variation (by simpa only [inner_sub_right] using h0)
      (by simpa only [inner_sub_right] using h1) (by simpa only [inner_sub_right] using h2)
    simp only [c, v, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_three, one_mul]
    change 0 ≤ (∑ i,|⟪u, a i - b i⟫_ℝ|)+
      (-(1 / 2) * |⟪u, p - q⟫_ℝ| + -(1 / 2) * |⟪u, q - r⟫_ℝ| + -(1 / 2) * |⟪u, r - p⟫_ℝ|)
    simp only [inner_sub_right] at *
    linarith
  have h := dualDisk_signed_length_transport c v A hs hmin hall
  simp only [c, v, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_three,
    one_mul] at h
  change s ^ 3 / |A.toLinearMap.det| * ((∑ i,‖a i - b i‖)+
    (-(1 / 2) * ‖p - q‖ + -(1 / 2) * ‖q - r‖ + -(1 / 2) * ‖r - p‖)) ≤
    (∑ i,‖A (a i - b i)‖)+
    (-(1 / 2) * ‖A (p - q)‖ + -(1 / 2) * ‖A (q - r)‖ + -(1 / 2) * ‖A (r - p)‖) at h
  linarith only [h]

end OpaqueSets
