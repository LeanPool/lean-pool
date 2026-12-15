/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.PlanarSupport

/-! Obtaining barrier mass inside a localized supporting disk. A half-plane
cut isolates the part of the barrier that can cover its test strip. If too
little is in the disk, the rest lies quantitatively far from the body. -/

@[expose] public section

namespace OpaqueSets

open PlanarOpaqueSets MeasureTheory Set
open scoped ENNReal BigOperators InnerProductSpace

theorem closed_outside_segment (s : Seg) (c : Space 2) (r : ℝ)
    (h : ∀ u ∈ Ioo (0 : ℝ) 1, r < dist (s.pt u) c) :
    ∀ p ∈ s.toSet, r ≤ dist p c := by
  have hc : IsClosed {u : ℝ | r ≤ dist (s.pt u) c} := by
    apply isClosed_le continuous_const
    unfold Seg.pt
    fun_prop
  have hs : Icc (0 : ℝ) 1 ⊆ {u : ℝ | r ≤ dist (s.pt u) c} := by
    rw [← closure_Ioo zero_ne_one]
    exact closure_minimal (fun u hu => (h u hu).le) hc
  intro p hp
  obtain ⟨u, hu, rfl⟩ := (segment_eq_image ℝ s.a s.b).le hp
  exact hs hu

/-- One small cap forces at least half the strip width as barrier length
inside its contact disk, unless the entire barrier already has a quantified
positive excess above the angular width integral. The complementary pieces are
outside the disk; the decomposition may come from any common refinement. -/
theorem contact_partition_mass_or_gap {K : Set (Space 2)} (hK : IsCompact K) (hn : K.Nonempty)
    (hc : Convex ℝ K) (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 4)
    {ζ β r : ℝ} (hz : 0 < ζ) (hz1 : ζ ≤ 1) (hβ : 0 < β)
    (α : ℝ) (p : Space 2)
    (hstrip : Icc (proj α p - β) (proj α p) ⊆ proj α '' K)
    (hcap : ∀ q ∈ K, proj α p - proj α q ≤ β + 4 * ζ → dist q p + 4 * ζ < r)
    (F D E : List Seg) {a : ℝ} (ha : 0 ≤ a) (hop : AlmostOpaque K F a)
    (hDL : totalLen D + totalLen E = totalLen F)
    (hDE : ∀ θ, unionProj D θ ∪ unionProj E θ = unionProj F θ)
    (hE : ∀ s ∈ E, ∀ x ∈ s.toSet, r ≤ dist x p) :
    β / 2 ≤ totalLen D ∨
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)).toReal / 2 +
       (1 - Real.cos (ζ / 2)) * (β / 2) ≤ totalLen F + (Real.pi / 2 + 2) * a := by
  rcases hh : splitListHalfPlane (dirVec α) (proj α p - β) E with ⟨L, H⟩
  have hhalf := splitListHalfPlane_spec (dirVec α) (proj α p - β) E
  rw [hh] at hhalf
  have hHL : totalLen L + totalLen H = totalLen E := by
    simpa only [sumWeight_one] using hhalf.1 (fun _ => 1)
  have hproj (θ : ℝ) : unionProj F θ = unionProj D θ ∪ (unionProj L θ ∪ unionProj H θ) := by
    rw [← hDE θ, hhalf.2.1 θ]
  have hlow (s : Seg) (hs : s ∈ L) : Disjoint (s.projInterval α) (Ioo (proj α p - β)
    (proj α p)) := by
    apply Set.disjoint_left.mpr
    intro v hv hv'
    rw [← s.proj_image_toSet α] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have hle := (hhalf.2.2.1 s hs).2 x hx
    rw [← proj_eq_inner] at hle
    exact hv'.1.not_ge hle
  have hcover := strip_cover_of_almostOpaque (F_reg := D) (F_out := H) (F_rest := L)
    hop ha (by linarith : proj α p - β ≤ proj α p) hstrip (by
      rw [hproj]
      intro v hv
      rcases hv with hD | hL | hH
      · exact Or.inl (Or.inl hD)
      · exact Or.inr hL
      · exact Or.inl (Or.inr hH)) hlow
  have hprojlen (A : List Seg) : (A.map fun s => s.projLen α).sum ≤ totalLen A := by
    induction A with
    | nil => simp [totalLen]
    | cons s tl ih =>
      simpa only [List.map_cons, List.sum_cons, totalLen] using add_le_add (s.projLen_le_len α) ih
  by_cases hlocal : β / 2 ≤ totalLen D
  · exact Or.inl hlocal
  right
  have hH : β / 2 - a ≤ totalLen H := by linarith [hprojlen D]
  have hfar : ∀ s ∈ H, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ q ∈ K, 4 * ζ ≤ dist (s.pt u) q := by
    intro s hs u hu q hq
    obtain ⟨⟨s₀, hs₀, hsub⟩, hside, _⟩ := hhalf.2.2.2 s hs
    have hx := s.pt_mem_toSet hu.1.le hu.2.le
    have hdist := hE s₀ hs₀ (s.pt u) (hsub hx)
    by_contra! hnear
    have hy := hside (s.pt u) hx
    rw [← proj_eq_inner] at hy
    have hj := (abs_le.mp (abs_proj_le_norm α (s.pt u - q))).2
    rw [proj_sub, ← dist_eq_norm] at hj
    have hclose := hcap q hq (by linarith)
    linarith [dist_triangle (s.pt u) q p]
  have hpk := ENNReal.ofReal_toReal_le (a := ∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K))
  have hw := crofton_disjoint_intervals_waste (F_in := D ++ L) (F_out := H) hop ha
    (Real.cos_nonneg_of_mem_Icc (x := ζ / 2) ⟨by linarith [Real.pi_pos], by linarith
      [Real.pi_gt_three]⟩)
    (fun θ => by rw [hproj, unionProj_append, Set.union_assoc])
    (by rw [totalLen_append]; linarith)
    hpk (exterior_projection_loss hK hn hc hdiam hz hz1 H hfar)
    [] (by simp) (by simp) (by simp) (by simp) (by simp)
  simp only [List.map_nil, List.sum_nil, add_zero] at hw
  have hcoef := sub_nonneg.mpr (Real.cos_le_one (ζ / 2))
  have hsmall := mul_le_mul_of_nonneg_right (show 1 - Real.cos (ζ / 2) ≤ 2 by
    linarith [Real.neg_one_le_cos (ζ / 2)]) ha
  nlinarith [mul_le_mul_of_nonneg_left hH hcoef]

/-- One small cap forces at least half the strip width as barrier length
inside its contact disk, unless the entire barrier already has a quantified
positive excess above the angular width integral. The local list is the
actual result of cutting the original segments at the disk boundary. -/
theorem contact_disk_mass_or_gap {K : Set (Space 2)} (hK : IsCompact K) (hn : K.Nonempty)
    (hc : Convex ℝ K) (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 4)
    {ζ β r : ℝ} (hz : 0 < ζ) (hz1 : ζ ≤ 1) (hβ : 0 < β) (hr : 0 ≤ r)
    (α : ℝ) (p : Space 2)
    (hstrip : Icc (proj α p - β) (proj α p) ⊆ proj α '' K)
    (hcap : ∀ q ∈ K, proj α p - proj α q ≤ β + 4 * ζ → dist q p + 4 * ζ < r)
    (F : List Seg) (hop : AlmostOpaque K F 0) :
    β / 2 ≤ totalLen (splitListDisk p r F).1 ∨
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)).toReal / 2 +
       (1 - Real.cos (ζ / 2)) * (β / 2) ≤ totalLen F := by
  rcases hd : splitListDisk p r F with ⟨D, E⟩
  have hs := splitListDisk_spec p hr F
  rw [hd] at hs
  have hD : totalLen D + totalLen E = totalLen F := by
    simpa only [sumWeight_one] using hs.1 (fun _ => 1)
  have h := contact_partition_mass_or_gap hK hn hc hdiam hz hz1 hβ α p hstrip hcap F D E le_rfl
    hop
    hD hs.2.1 (fun s hs' => closed_outside_segment s p r (hs.2.2.2 s hs').2)
  simpa only [mul_zero, add_zero] using h

/-- Explicit exterior-angle loss, uniform up to one radian. -/
theorem one_sub_cos_half_lower {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    z ^ 2 / 16 ≤ 1 - Real.cos (z / 2) := by
  let x := z / 4
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  have h3 : x ^ 3 ≤ x := by
    have h2 := mul_le_mul_of_nonneg_left hx1 hx
    nlinarith [mul_le_mul_of_nonneg_left h2 hx]
  have hs : (5 / 6 : ℝ) * x ≤ Real.sin x := by linarith [sin_ge_sub_cube hx]
  have hs2 := mul_self_le_mul_self (mul_nonneg (by norm_num) hx) hs
  have hhalf : z / 2 = 2 * x := by dsimp [x]; ring
  rw [hhalf, Real.cos_two_mul]
  dsimp [x] at hs2 ⊢
  nlinarith [Real.sin_sq_add_cos_sq (z / 4)]

end OpaqueSets
