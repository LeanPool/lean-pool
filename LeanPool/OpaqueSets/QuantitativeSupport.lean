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
public import LeanPool.OpaqueSets.PlanarExtreme

/-! Finite support contacts with explicit cap depth and localization radius.
A finite net of contact points approximates every supporting half-plane. -/

@[expose] public section

namespace OpaqueSets

open PlanarOpaqueSets Set
open scoped InnerProductSpace

/-- The resolution used to separate planar contact points in the quantitative proof. -/
noncomputable def contactScale : ℝ := 1 / 10 ^ 20

/-- A support point for a unit normal whose shallow cap has small diameter
as measured from the support point. -/
def LocalizedContact (K : Set (Space 2)) (β ρ : ℝ) (p : Space 2) : Prop :=
  p ∈ K ∧ ∃ α : ℝ, (∀ q ∈ K, proj α q ≤ proj α p) ∧
    ∀ q ∈ K, proj α p - proj α q ≤ 2 * β → dist q p ≤ ρ

private theorem tilted_proj (α m : ℝ) (p : Space 2) :
    proj (α + Real.arctan m) p = Real.cos (Real.arctan m) *
      (proj α p + m * proj (α + Real.pi / 2) p) := by
  simp only [proj, Real.cos_add, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two,
    Real.sin_arctan, Real.cos_arctan]
  ring

/-- A localized contact can be chosen within a prescribed support error
in each test direction. -/
theorem localized_contact_in_direction {K : Set (Space 2)} (hK : IsCompact K)
    (hn : K.Nonempty) (hout : K ⊆ Metric.closedBall (0 : Space 2) 2) (α : ℝ) :
    ∃ p, LocalizedContact K (contactScale ^ 10) (contactScale ^ 3) p ∧
      ∀ q ∈ K, proj α q ≤ proj α p + 4 * contactScale ^ 2 := by
  let τ := contactScale ^ 2
  let β := contactScale ^ 10
  let N : ℕ := 10 ^ 62
  obtain ⟨m, hm, p, hp, hs, hcap⟩ := exists_localized_support hK hn hout α
    (show 0 < τ by norm_num [τ, contactScale]) (show τ ≤ 1 by norm_num [τ, contactScale])
    (show 0 ≤ 4 * β by norm_num [β, contactScale]) N (by norm_num [N])
  have hm1 : m ≤ 1 := hm.2.trans (by norm_num [τ, contactScale])
  have hm2 : m ^ 2 ≤ 1 := by nlinarith [mul_nonneg hm.1 (sub_nonneg.mpr hm1)]
  have hcos : 1 / 2 ≤ Real.cos (Real.arctan m) := by
    rw [Real.cos_arctan, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + m ^ 2 by positivity), Real.sqrt_nonneg (1 + m ^ 2)]
  refine ⟨p, ⟨hp, α + Real.arctan m,?_,?_⟩,?_⟩
  · intro q hq
    rw [tilted_proj, tilted_proj]
    exact mul_le_mul_of_nonneg_left (hs q hq) (Real.cos_arctan_pos _).le
  · intro q hq hdepth
    rw [tilted_proj, tilted_proj, ← mul_sub] at hdepth
    let d := (proj α p + m * proj (α + Real.pi / 2) p) -
      (proj α q + m * proj (α + Real.pi / 2) q)
    have hd : 0 ≤ d := sub_nonneg.mpr (hs q hq)
    change Real.cos (Real.arctan m) * d ≤ 2 * β at hdepth
    have hd' : d ≤ 4 * β := by linarith [mul_le_mul_of_nonneg_right hcos hd]
    have hh := hcap q hq hd'
    rw [dist_comm]
    apply hh.trans
    norm_num [β, τ, N, contactScale]
  · intro q hq
    have hb {x : Space 2} (hx : x ∈ K) : |proj (α + Real.pi / 2) x| ≤ 2 :=
      (abs_proj_le_norm _ _).trans (by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hout hx)
    have hdiff : proj (α + Real.pi / 2) p - proj (α + Real.pi / 2) q ≤ 4 := by
      linarith [(abs_le.mp (hb hp)).2, (abs_le.mp (hb hq)).1]
    have h := hs q hq
    change proj α q + m * proj (α + Real.pi / 2) q ≤ proj α p + m * proj (α + Real.pi / 2) p at h
    change _ ≤ _ + 4 * τ
    nlinarith [mul_le_mul_of_nonneg_left hdiff hm.1, hm.2]

/-- The direction from a nearest point of a closed convex set to an
exterior point separates them by precisely their distance. -/
private theorem nearest_separating_direction {C : Set (Space 2)} (hc : Convex ℝ C)
    (hC : IsCompact C) (hn : C.Nonempty) {x : Space 2} (hx : x ∉ C) :
    ∃ y ∈ C, ∃ α, proj α x = proj α y + dist x y ∧
      0 < dist x y ∧ ∀ z ∈ C, proj α z ≤ proj α y := by
  obtain ⟨y, hy, hymin⟩ := exists_norm_eq_iInf_of_complete_convex hn hC.isComplete hc x
  let s : Seg := ⟨y, x⟩
  have hd : 0 < dist x y := dist_pos.mpr (fun h => hx (h.symm ▸ hy))
  have hl : s.len = dist x y := dist_comm _ _
  have hv : x - y = dist x y • dirVec s.angle := by
    have h0 := s.diff_zero_eq_len_mul_cos
    have h1 := s.diff_one_eq_len_mul_sin
    rw [hl] at h0 h1
    ext i; fin_cases i
    · exact h0
    · exact h1
  refine ⟨y, hy, s.angle,?_, hd,?_⟩
  · have hh : proj s.angle x - proj s.angle y = dist x y := by
      rw [← proj_sub, hv, proj_smul, proj_eq_inner, real_inner_self_eq_norm_sq, norm_dirVec]
      ring
    linarith
  · intro z hz
    have h := ((norm_eq_iInf_iff_real_inner_le_zero hc hy).mp hymin) z hz
    rw [hv, real_inner_smul_left, real_inner_comm (z - y) (dirVec s.angle), ← proj_eq_inner,
      proj_sub]
      at h
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h hd)

/-- A finite family of localized contacts approximates a normalized body
in distance and its convex hull contains the concentric disk of radius 0.99. -/
theorem finite_localized_contacts {K : Set (Space 2)} (hK : IsCompact K)
    (hin : Metric.closedBall (0 : Space 2) 1 ⊆ K)
    (hout : K ⊆ Metric.closedBall (0 : Space 2) 2) :
    ∃ S : Finset (Space 2), S.Nonempty ∧
      (∀ p ∈ S, LocalizedContact K (contactScale ^ 10) (contactScale ^ 3) p) ∧
      (∀ x ∈ K, ∃ y ∈ convexHull ℝ (S : Set (Space 2)), dist x y ≤ 5 * contactScale ^ 2) ∧
      Metric.closedBall (0 : Space 2) (99 / 100) ⊆ convexHull ℝ (S : Set (Space 2)) := by
  classical
  have hn : K.Nonempty := ⟨0, hin (Metric.mem_closedBall_self zero_le_one)⟩
  choose p hp happrox using localized_contact_in_direction hK hn hout
  have hsub : range p ⊆ K := by rintro _ ⟨α, rfl⟩; exact (hp α).1
  obtain ⟨T, hT, hf, hcover⟩ := Metric.finite_approx_of_totallyBounded
    (hK.totallyBounded.subset hsub) (contactScale ^ 2) (by norm_num [contactScale])
  let S := hf.toFinset
  let C := convexHull ℝ (S : Set (Space 2))
  have hap (α : ℝ) : ∃ z ∈ S, ∀ x ∈ K, proj α x ≤ proj α z + 5 * contactScale ^ 2 := by
    obtain ⟨z, hz, hd⟩ := mem_iUnion₂.mp (hcover (mem_range_self α))
    have hj := (abs_le.mp (abs_proj_le_norm α (p α - z))).2
    rw [proj_sub, ← dist_eq_norm] at hj
    refine ⟨z, hf.mem_toFinset.mpr hz,?_⟩
    intro x hx
    linarith [happrox α x hx, Metric.mem_ball.mp hd]
  obtain ⟨z, hz, _⟩ := hap 0
  have hcn : C.Nonempty := ⟨z, subset_convexHull ℝ _ hz⟩
  have hcc : Convex ℝ C := convex_convexHull ℝ _
  have hck : IsCompact C := S.finite_toSet.isCompact_convexHull ℝ
  refine ⟨S, ⟨z, hz⟩,?_,?_,?_⟩
  · intro q hq
    obtain ⟨α, rfl⟩ := hT (hf.mem_toFinset.mp hq)
    exact hp α
  · intro x hx
    by_cases mem : x ∈ C
    · exact ⟨x, mem, by rw [dist_self]; norm_num [contactScale]⟩
    obtain ⟨y, hy, α, he, _, hh⟩ := nearest_separating_direction hcc hck hcn mem
    obtain ⟨q, hq, hqa⟩ := hap α
    exact ⟨y, hy, by linarith [hh q (subset_convexHull ℝ _ hq), hqa x hx]⟩
  · intro x hx
    by_contra hnot
    obtain ⟨y, hy, α, he, hd, hh⟩ := nearest_separating_direction hcc hck hcn hnot
    obtain ⟨q, hq, hqa⟩ := hap α
    have hv : dirVec α ∈ K := hin (by simp [Metric.mem_closedBall, norm_dirVec])
    have hp1 : proj α (dirVec α) = 1 := by
      rw [proj_eq_inner, real_inner_self_eq_norm_sq, norm_dirVec]; norm_num
    have hpx := (le_abs_self (proj α x)).trans (abs_proj_le_norm α x)
    have hnx : ‖x‖ ≤ 99 / 100 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hsmall : 5 * contactScale ^ 2 < 1 / 100 := by norm_num [contactScale]
    linarith [hqa _ hv, hh q (subset_convexHull ℝ _ hq)]

/-- Each localized contact supplies exactly the test strip and disk
condition needed to force barrier length at that contact. -/
theorem LocalizedContact.test_strip {K : Set (Space 2)} (hc : Convex ℝ K)
    (hin : Metric.closedBall (0 : Space 2) 1 ⊆ K) {p : Space 2}
    (hp : LocalizedContact K (contactScale ^ 10) (contactScale ^ 3) p) :
    ∃ α, Icc (proj α p - contactScale ^ 10) (proj α p) ⊆ proj α '' K ∧
      ∀ q ∈ K, proj α p - proj α q ≤ contactScale ^ 10 + 4 * contactScale ^ 12 →
        dist q p + 4 * contactScale ^ 12 < 2 * contactScale ^ 3 := by
  obtain ⟨hp, α, hmax, hloc⟩ := hp
  have hpos : dirVec α ∈ K := hin (by simp [Metric.mem_closedBall, norm_dirVec])
  have hneg : (-1 : ℝ) • dirVec α ∈ K := hin (by
    simp [Metric.mem_closedBall, norm_dirVec])
  have h1 : proj α (dirVec α) = 1 := by
    rw [proj_eq_inner, real_inner_self_eq_norm_sq, norm_dirVec]; norm_num
  have hm := hmax _ hpos
  rw [h1] at hm
  refine ⟨α,?_,?_⟩
  · let s : Seg := ⟨(-1 : ℝ) • dirVec α, p⟩
    have hproj : proj α '' s.toSet ⊆ proj α '' K := image_mono (hc.segment_subset hneg hp)
    rw [s.proj_image_toSet] at hproj
    apply Subset.trans _ hproj
    intro v hv
    have hβ : contactScale ^ 10 ≤ 1 := by norm_num [contactScale]
    change min (proj α ((-1 : ℝ) • dirVec α)) (proj α p) ≤ v ∧
      v ≤ max (proj α ((-1 : ℝ) • dirVec α)) (proj α p)
    rw [proj_smul, h1]
    exact ⟨(min_le_left _ _).trans (by linarith [hv.1]), hv.2.trans (le_max_right _ _)⟩
  · intro q hq hd
    have hs : 4 * contactScale ^ 12 < contactScale ^ 10 ∧
        4 * contactScale ^ 12 < contactScale ^ 3 := by norm_num [contactScale]
    linarith [hloc q hq (by linarith [hs.1]), hs.2]

end OpaqueSets
