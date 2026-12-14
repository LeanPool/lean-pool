/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.PlanarNontriangle
public import LeanPool.OpaqueSets.QuantitativeSupport

/-! Explicit normalized gap in the branch with four quantitative contacts.
The signed determinants give both the distance and the angular bounds;
no condition on the direction of a side is imposed. -/

@[expose] public section

namespace OpaqueSets

open PlanarOpaqueSets MeasureTheory Set
open scoped ENNReal BigOperators

private theorem pair_geometry {x : Fin 4 → Space 2} {t : ℝ}
    (hdiam : ∀ i j, dist (x i) (x j) ≤ 4)
    (harea : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → t / 2 ≤
      |(x j 0 - x i 0) * (x k 1 - x i 1) - (x j 1 - x i 1) * (x k 0 - x i 0)|) :
    ∃ φ : Fin 4 → Fin 4 → ℝ, (∀ i j, φ i j = φ j i) ∧
      (∀ i j, i < j → x j = x i + dist (x i) (x j) • dirVec (φ i j)) ∧
      (∀ i j, i ≠ j → t / 8 ≤ dist (x i) (x j)) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → t / 32 ≤ |Real.sin (φ i j - φ i k)| := by
  classical
  let φ (i j : Fin 4) := if i ≤ j then (Seg.mk (x i) (x j)).angle else (Seg.mk (x j) (x i)).angle
  have hsym (i j : Fin 4) : φ i j = φ j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [φ, h.le, h.not_ge]
    · rfl
    · simp [φ, h.le, h.not_ge]
  have hdir (i j : Fin 4) (h : i < j) : x j = x i + dist (x i) (x j) • dirVec (φ i j) := by
    rw [show φ i j = (Seg.mk (x i) (x j)).angle by simp [φ, h.le], ← segment_diff_dir]
    abel
  have hsigned (i j : Fin 4) :
      ∃ a : ℝ, |a| = dist (x i) (x j) ∧ x j - x i = a • dirVec (φ i j) := by
    by_cases h : i ≤ j
    · refine ⟨dist (x i) (x j), abs_of_nonneg dist_nonneg, ?_⟩
      simpa [φ, h] using segment_diff_dir (x i) (x j)
    · refine ⟨-dist (x j) (x i), by rw [abs_neg, abs_of_nonneg dist_nonneg, dist_comm],?_⟩
      rw [hsym i j, neg_smul, show φ j i = (Seg.mk (x j) (x i)).angle by simp [φ,
        (lt_of_not_ge h).le],
        ← segment_diff_dir, neg_sub]
  have hdet (i j k : Fin 4) :
      |(x j 0 - x i 0) * (x k 1 - x i 1) - (x j 1 - x i 1) * (x k 0 - x i 0)| =
        dist (x i) (x j) * dist (x i) (x k) * |Real.sin (φ i j - φ i k)| := by
    obtain ⟨a, ha, he⟩ := hsigned i j
    obtain ⟨b, hb, hf⟩ := hsigned i k
    have hx0 : x j 0 - x i 0 = a * Real.cos (φ i j) := congrArg (fun z : Space 2 => z 0) he
    have hx1 : x j 1 - x i 1 = a * Real.sin (φ i j) := congrArg (fun z : Space 2 => z 1) he
    have hy0 : x k 0 - x i 0 = b * Real.cos (φ i k) := congrArg (fun z : Space 2 => z 0) hf
    have hy1 : x k 1 - x i 1 = b * Real.sin (φ i k) := congrArg (fun z : Space 2 => z 1) hf
    rw [hx0, hx1, hy0, hy1]
    have h : a * Real.cos (φ i j) * (b * Real.sin (φ i k)) - a * Real.sin (φ i j) * (b * Real.cos
      (φ i k)) =
        -(a * b * Real.sin (φ i j - φ i k)) := by rw [Real.sin_sub]; ring
    rw [h, abs_neg, abs_mul, abs_mul, ha, hb]
  have hsin (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      t / 2 ≤ dist (x i) (x j) * dist (x i) (x k) * |Real.sin (φ i j - φ i k)| := by
    simpa only [← hdet] using harea i j k hij hik hjk
  refine ⟨φ, hsym, hdir,?_,?_⟩
  · intro i j hij
    obtain ⟨k, hik, hjk⟩ : ∃ k : Fin 4, i ≠ k ∧ j ≠ k := by
      fin_cases i <;> fin_cases j
      all_goals first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
    have ha := hsin i j k hij hik hjk
    have hb : dist (x i) (x j) * dist (x i) (x k) * |Real.sin (φ i j - φ i k)| ≤
        dist (x i) (x j) * dist (x i) (x k) :=
      mul_le_of_le_one_right (mul_nonneg dist_nonneg dist_nonneg) (Real.abs_sin_le_one _)
    have hc := mul_le_mul_of_nonneg_left (hdiam i k) (dist_nonneg (x := x i) (y := x j))
    nlinarith
  · intro i j k hij hik hjk
    have ha := hsin i j k hij hik hjk
    have hm : dist (x i) (x j) * dist (x i) (x k) ≤ 4 * 4 := mul_le_mul (hdiam i j)
      (hdiam i k) dist_nonneg (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hm (abs_nonneg (Real.sin (φ i j - φ i k)))]

/-- The four-contact alternative gives excess at least 10⁻⁷⁰⁰ above half
the integral of all angular widths for unrestricted Hausdorff barriers. -/
theorem four_localized_contacts_explicit_gap {K : Set (Space 2)} (hK : IsCompact K)
  (hc : Convex ℝ K)
    (hin : Metric.closedBall (0 : Space 2) 1 ⊆ K)
    (hout : K ⊆ Metric.closedBall (0 : Space 2) 2) (x : Fin 4 → Space 2)
    (hcontact : ∀ i, LocalizedContact K (contactScale ^ 10) (contactScale ^ 3) (x i))
    (harea : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → contactScale / 2 ≤
      |(x j 0 - x i 0) * (x k 1 - x i 1) - (x j 1 - x i 1) * (x k 0 - x i 0)|) :
    ENNReal.ofReal ((∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)).toReal / 2 + contactScale ^
      35) ≤
      barrierInf K := by
  let t := contactScale
  let β := t ^ 10
  let ζ := t ^ 12
  let r := 2 * t ^ 3
  let η := β / 8
  let σ := t / 64
  let δ := t / 128
  have ht : 0 < t := by norm_num [t, contactScale]
  have hb : 0 < β := by dsimp [β]; positivity
  have hz : 0 < ζ := by dsimp [ζ]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hzero : (0 : Space 2) ∈ K := hin (Metric.mem_closedBall_self zero_le_one)
  have hdiam (p : Space 2) (hp : p ∈ K) (q : Space 2) (hq : q ∈ K) : dist p q ≤ 4 := by
    have hh := dist_triangle p 0 q
    rw [dist_comm (0 : Space 2) q] at hh
    linarith [Metric.mem_closedBall.mp (hout hp), Metric.mem_closedBall.mp (hout hq)]
  have hdij (i j : Fin 4) := hdiam _ (hcontact i).1 _ (hcontact j).1
  obtain ⟨φ, hsym, hdir, hsep, hang⟩ := pair_geometry hdij harea
  have hsin : δ / 2 ≤ Real.sin δ := (show δ / 2 ≤ δ - δ ^ 3 / 6 by norm_num [δ, t,
    contactScale]).trans
    (sin_ge_sub_cube hδ.le)
  have hgeo (i j : Fin 4) (hij : i < j) : 2 * r < dist (x i) (x j) ∧ dist (x i) (x j) ≤ 4 ∧
      δ * η ≤ dist (x i) (x j) * Real.sin δ - 2 * r := by
    have hdist := hsep i j hij.ne
    have hh := mul_le_mul hdist hsin (half_pos hδ).le dist_nonneg
    refine ⟨(show 2 * r < t / 8 by norm_num [r, t, contactScale]).trans_le hdist, hdij i j,?_⟩
    linarith [show δ * η + 2 * r ≤ (t / 8) * (δ / 2) by norm_num [δ, η, β, r, t, contactScale]]
  have hlocal (i : Fin 4) (F D E : List Seg) (hop : AlmostOpaque K F 0)
      (hlen : totalLen D + totalLen E = totalLen F)
      (hproj : ∀ θ, unionProj D θ ∪ unionProj E θ = unionProj F θ)
      (hext : ∀ s ∈ E, ∀ q ∈ s.toSet, r ≤ dist q (x i)) :
      2 * η < totalLen D ∨
      (∫⁻ θ in Icc (0 : ℝ) Real.pi, volume (proj θ '' K)).toReal / 2 + t ^ 35 ≤ totalLen F := by
    obtain ⟨α, hstrip, hcap⟩ := LocalizedContact.test_strip hc hin (hcontact i)
    have hh := contact_partition_mass_or_gap (β := β) hK ⟨0, hzero⟩ hc hdiam hz
      (by norm_num [ζ, t, contactScale]) hb α (x i) hstrip hcap F D E le_rfl hop hlen hproj
        hext
    simp only [mul_zero, add_zero] at hh
    rcases hh with hm | he
    · exact Or.inl ((show 2 * η < β / 2 by dsimp [η]; linarith).trans_le hm)
    · right
      have hsmall := mul_le_mul_of_nonneg_right (one_sub_cos_half_lower hz.le
        (by norm_num [ζ, t, contactScale])) (half_pos hb).le
      linarith [show t ^ 35 ≤ ζ ^ 2 / 16 * (β / 2) by norm_num [ζ, β, t, contactScale]]
  apply planar_list_lower_to_barrierInf hK
  intro F hop
  have h := four_contact_angular_finite_bound (σ := σ) (e₀ := t ^ 35) x φ hsym hdir hr hδ
    (by linarith [show 2 * δ ≤ 1 by norm_num [δ, t, contactScale], Real.pi_gt_three]) hη
    (by dsimp [δ, σ]; linarith)
    (fun i j k hij hik hjk => by
      rw [show 2 * σ = t / 32 by dsimp [σ]; ring]
      exact hang i j k hij hik hjk)
    hgeo hlocal F hop
  have hn : t ^ 35 ≤ ((δ * η) ^ 2 / (4 + 2 * r)) / 2 := by norm_num [t, δ, η, β, r, contactScale]
  rwa [min_eq_left hn] at h

end OpaqueSets
