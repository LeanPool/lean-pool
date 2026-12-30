/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Coords
import LeanPool.FPPFluctuations.Planar.Parity
import Mathlib.Analysis.Convex.PathConnected

/-! # The gate crossing contradiction for paths in a strip -/

@[expose] public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

/-- Segment of a gate side with fixed longitudinal coordinate and transverse interval. -/
noncomputable def gateSideSegment (p : Pt 1) (θ u a b : ℝ) : Set (Pt 1) :=
  {z | xi p θ z = u ∧ eta p θ z ∈ Icc a b}

theorem gateSideSegment_apply {p : Pt 1} {θ u a b : ℝ} {z : Pt 1} :
    z ∈ gateSideSegment p θ u a b ↔ xi p θ z = u ∧ eta p θ z ∈ Icc a b := Iff.rfl

private noncomputable def rotate (p : Pt 1) (θ : ℝ) (x : Pt 1) : Pt 1 :=
  pt (xi p θ x) (eta p θ x)

private theorem rotate_isometry (p : Pt 1) (θ : ℝ) : Isometry (rotate p θ) := by
  apply Isometry.of_dist_eq
  intro x y
  apply (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp
  rw [gate_dist_sq_lon_trv, dist_sq_eq_xi_eta p θ x y]
  simp only [rotate, gate_lon_pt, gate_trv_pt]

theorem gate_side_crossing {p x₀ x₁ x₂ y₁ y₂ : Pt 1} {θ u n : ℝ}
    (before : Path x₀ x₁) (tail : Path x₁ x₂) (β : Path y₁ y₂) (t : unitInterval)
    (hx₀ : Pt.lon x₀ = 0) (hx₂ : Pt.lon x₂ = n)
    (hβS : range β ⊆ strip n)
    (hy₁ : xi p θ y₁ = u) (hy₂ : xi p θ y₂ = u)
    (hy : eta p θ y₁ < eta p θ y₂)
    (hdis : Disjoint (range before ∪ range tail) (range β))
    (hleft : xi p θ x₁ < u) (hright : u < xi p θ (tail t))
    (hmid : ∀ s ≤ t, xi p θ (tail s) = u →
      eta p θ y₁ < eta p θ (tail s) ∧ eta p θ (tail s) < eta p θ y₂)
    (hsegS : gateSideSegment p θ u (eta p θ y₁) (eta p θ y₂) ⊆ strip n)
    (hbefore : Disjoint (range before) (gateSideSegment p θ u (eta p θ y₁) (eta p θ y₂)))
    (hafter : ∀ s ≥ t, tail s ∉ gateSideSegment p θ u (eta p θ y₁) (eta p θ y₂)) :
    False := by
  let R := rotate p θ
  have hR := rotate_isometry p θ
  let B := β.map hR.continuous
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Pt 1)).mp
    (isCompact_range B.continuous).isBounded
  let L := max r 0 + dist (R x₀) 0 + dist (R x₂) 0 + 1
  have hL : 0 < L := by
    dsimp [L]
    positivity
  let l := pt (-L) (trv x₀)
  let q := pt (n + L) (trv x₂)
  let left := Path.segment l x₀
  let right := Path.segment x₂ q
  have hleftS (s : unitInterval) : left s ∈ strip n → left s = x₀ := by
    intro hs
    have he : Pt.lon (left s) = (1 - (s : ℝ)) * (-L) := by
      change Pt.lon (AffineMap.lineMap l x₀ (s : ℝ)) = _
      rw [AffineMap.lineMap_apply]
      change (s : ℝ) * (Pt.lon x₀ - -L) + -L = _
      rw [hx₀]
      ring
    have hs' : (s : ℝ) = 1 := by
      have hh := hs.1
      rw [he] at hh
      nlinarith only [hh, hL, mul_nonneg (sub_nonneg.mpr s.property.2) hL.le]
    have he' : s = 1 := Subtype.ext hs'
    rw [he', Path.target]
  have hrightS (s : unitInterval) : right s ∈ strip n → right s = x₂ := by
    intro hs
    have he : Pt.lon (right s) = n + (s : ℝ) * L := by
      change Pt.lon (AffineMap.lineMap x₂ q (s : ℝ)) = _
      rw [AffineMap.lineMap_apply]
      change (s : ℝ) * (n + L - Pt.lon x₂) + Pt.lon x₂ = _
      rw [hx₂]
      ring
    have hs' : (s : ℝ) = 0 := by
      have hh := hs.2
      rw [he] at hh
      exact (mul_eq_zero.mp (le_antisymm (by linarith only [hh])
        (mul_nonneg s.property.1 hL.le))).resolve_right hL.ne'
    have he' : s = 0 := Subtype.ext hs'
    rw [he', Path.source]
  let α := (left.trans before).trans (tail.trans right)
  let A := α.map hR.continuous
  have hα : Disjoint (range α) (range β) := by
    dsimp only [α]
    rw [Path.trans_range, Path.trans_range, Path.trans_range]
    refine disjoint_left.mpr ?_
    intro z hz hb
    rcases hz with (hl | hp) | (ht | hq)
    · obtain ⟨s, rfl⟩ := hl
      rw [hleftS s (hβS hb)] at hb
      exact disjoint_left.mp hdis (Or.inl ⟨0, before.source⟩) hb
    · exact disjoint_left.mp hdis (Or.inl hp) hb
    · exact disjoint_left.mp hdis (Or.inr ht) hb
    · obtain ⟨s, rfl⟩ := hq
      rw [hrightS s (hβS hb)] at hb
      exact disjoint_left.mp hdis (Or.inr ⟨1, tail.target⟩) hb
  have hAB : Disjoint (range A.toContinuousMap) (range B.toContinuousMap) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨s, rfl⟩ ⟨v, hv⟩
    change R (β v) = R (α s) at hv
    exact disjoint_left.mp hα (mem_range_self s) ⟨v, hR.injective hv⟩
  let i : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let j : unitInterval := ⟨1 / 2 + (t : ℝ) / 4,
    by linarith only [t.property.1], by linarith only [t.property.2]⟩
  have hij : i ≤ j := by change 1 / 2 ≤ 1 / 2 + (t : ℝ) / 4; linarith only [t.property.1]
  have hj : (j : ℝ) ≤ 3 / 4 := by dsimp [j]; linarith only [t.property.2]
  have middle (s : unitInterval) (hs : i ≤ s) (hs' : (s : ℝ) ≤ 3 / 4) :
      ∃ v : unitInterval, (v : ℝ) = 4 * (s : ℝ) - 2 ∧ α s = tail v := by
    change (1 : ℝ) / 2 ≤ (s : ℝ) at hs
    let v : unitInterval := ⟨4 * (s : ℝ) - 2, by constructor <;> linarith only [hs, hs']⟩
    refine ⟨v, rfl, ?_⟩
    dsimp only [α]
    rw [← Path.extend_apply, Path.extend_trans_of_half_le _ _ hs,
      Path.extend_trans_of_le_half _ _ (by linarith only [hs'])]
    rw [show 2 * (2 * (s : ℝ) - 1) = (v : ℝ) by dsimp [v]; ring, Path.extend_apply tail v.property]
  obtain ⟨v₀, hv₀, hi⟩ := middle i le_rfl (by norm_num [i])
  obtain ⟨v₁, hv₁, hj'⟩ := middle j hij hj
  have hv₀' : v₀ = 0 := Subtype.ext (by norm_num [i] at hv₀ ⊢; exact hv₀)
  have hv₁' : v₁ = t := Subtype.ext (by dsimp [j] at hv₁; linarith only [hv₁])
  rw [hv₀', Path.source] at hi
  rw [hv₁'] at hj'
  have before_middle (s : unitInterval) (hs : s < i) : α s ∈ range left ∪ range before := by
    change (s : ℝ) < 1 / 2 at hs
    dsimp only [α]
    rw [Path.trans_apply, dite_eq_left hs.le, ← Path.trans_range]
    exact mem_range_self _
  have suffix (s : unitInterval) (hs : 3 / 4 < (s : ℝ)) : α s ∈ range right := by
    dsimp only [α]
    rw [Path.trans_apply, dite_eq_right (by linarith only [hs]), Path.trans_apply,
      dite_eq_right (by dsimp; linarith only [hs])]
    exact mem_range_self _
  refine Planar.planar_side_crossing_false (ξ := u) hy A.toContinuousMap B.toContinuousMap
    ?_ ?_ hAB hij ?_ ?_ ?_ ?_ ?_
  · change pt (xi p θ (β 0)) _ = _
    rw [Path.source, hy₁]
  · change pt (xi p θ (β 1)) _ = _
    rw [Path.target, hy₂]
  · change xi p θ (α i) < u
    rwa [hi]
  · change u < xi p θ (α j)
    rwa [hj']
  · intro s hs hs' hg
    obtain ⟨v, hv, he⟩ := middle s hs ((show (s : ℝ) ≤ (j : ℝ) from hs').trans hj)
    change xi p θ (α s) = u at hg
    rw [he] at hg
    change eta p θ y₁ < eta p θ (α s) ∧ eta p θ (α s) < eta p θ y₂
    rw [he]
    apply hmid v _ hg
    change (s : ℝ) ≤ 1 / 2 + (t : ℝ) / 4 at hs'
    change (v : ℝ) ≤ (t : ℝ)
    linarith only [hs', hv]
  · intro s hs hg
    change xi p θ (α s) = u at hg
    change eta p θ (α s) < eta p θ y₁ ∨ eta p θ y₂ < eta p θ (α s)
    by_contra! h
    have hm : α s ∈ gateSideSegment p θ u (eta p θ y₁) (eta p θ y₂) := ⟨hg, h⟩
    rcases hs with hs | hs
    · rcases before_middle s hs with ⟨v, hv⟩ | hb
      · rw [← hv, hleftS v (hsegS (hv ▸ hm))] at hm
        exact disjoint_left.mp hbefore ⟨0, before.source⟩ hm
      · exact disjoint_left.mp hbefore hb hm
    · by_cases hs' : (s : ℝ) ≤ 3 / 4
      · obtain ⟨v, hv, he⟩ := middle s (hij.trans hs.le) hs'
        change 1 / 2 + (t : ℝ) / 4 < (s : ℝ) at hs
        exact hafter v (show (t : ℝ) ≤ (v : ℝ) by linarith only [hs, hv]) (he ▸ hm)
      · obtain ⟨v, hv⟩ := suffix s (lt_of_not_ge hs')
        rw [← hv, hrightS v (hsegS (hv ▸ hm))] at hm
        apply hafter 1 t.property.2
        rwa [Path.target]
  · refine ⟨r, hr, ?_, ?_⟩
    · change R (α 0) ∉ closedBall 0 r
      rw [Path.source, mem_closedBall]
      have hd : L ≤ dist (R l) (R x₀) := by
        rw [hR.dist_eq]
        rw [dist_comm l x₀, ← show Pt.lon x₀ - Pt.lon l = L by simp [l, hx₀]]
        exact (abs_le.mp (gate_abs_lon_sub_le_dist x₀ l)).2
      have ht := dist_triangle (R l) 0 (R x₀)
      rw [dist_comm 0] at ht
      dsimp [L] at hd
      linarith only [ht, hd, le_max_left r 0, dist_nonneg (x := R x₂) (y := 0)]
    · change R (α 1) ∉ closedBall 0 r
      rw [Path.target, mem_closedBall]
      have hd : L ≤ dist (R q) (R x₂) := by
        rw [hR.dist_eq]
        have he : Pt.lon q - Pt.lon x₂ = L := by simp [q, hx₂]
        rw [← he]
        exact (abs_le.mp (gate_abs_lon_sub_le_dist q x₂)).2
      have ht := dist_triangle (R q) 0 (R x₂)
      rw [dist_comm 0] at ht
      dsimp [L] at hd
      linarith only [ht, hd, le_max_left r 0, dist_nonneg (x := R x₀) (y := 0)]

end FPPFluctuations.Gate
