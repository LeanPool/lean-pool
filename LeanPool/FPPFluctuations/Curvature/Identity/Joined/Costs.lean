/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Partition
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Analysis.Convex.Jensen

/-! Variational cut costs and the convex profile under concatenation. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set Filter
open scoped ENNReal

/-- A lower bound for each admissible walk is a lower bound for the cut infimum. -/
theorem joined_le_cutReduced (μ : PtNorm 1) (t : ℝ) (L : ℕ) (ω : Config 1)
    (i j y w : ℤ) (A : ℝ)
    (h : ∀ π : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w), IsLayeredWalk L i j π →
      A ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π) :
    (A : EReal) ≤ cutReduced μ t L ω i j y w := by
  let τ := tangentLine μ t (deriv (slopeCost μ) t) (cutSite L j w - cutSite L i y)
  change _ ≤ (layeredTime L i j ω y w : EReal) - (τ : EReal)
  rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
  rw [← EReal.coe_add]
  -- A negative shifted lower bound is automatic since passage times are nonnegative.
  by_cases hA : 0 ≤ A + τ
  · rw [← show (ENNReal.ofReal (A + τ) : EReal) = ((A + τ : ℝ) : EReal) by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hA]]
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    refine le_iInf fun π => le_iInf fun hπ => ?_
    have hh := h π hπ
    change A ≤ (walkCost ω π : ℝ) - τ at hh
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (le_sub_iff_add_le.mp hh)
  · exact (EReal.coe_nonpos.mpr (le_of_not_ge hA)).trans (EReal.coe_ennreal_nonneg _)

/-- Upper bounds for two pieces combine after prescribing the intermediate cut height. -/
theorem joined_cutReduced_le_add (μ : PtNorm 1) (t : ℝ) (L : ℕ) (hL : 1 ≤ L)
    (ω : Config 1) {i j k : ℤ} (hij : i < j) (hjk : j < k) {y v w : ℤ} {A B : ℝ}
    (hA : cutReduced μ t L ω i j y v ≤ (A : EReal))
    (hB : cutReduced μ t L ω j k v w ≤ (B : EReal)) :
    cutReduced μ t L ω i k y w ≤ ((A + B : ℝ) : EReal) := by
  let τ (a b : Vertex 1) := tangentLine μ t (deriv (slopeCost μ) t) (b - a)
  have he : τ (cutSite L i y) (cutSite L j v) + τ (cutSite L j v) (cutSite L k w) =
      τ (cutSite L i y) (cutSite L k w) := by
    simp only [τ, tangentLine, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
    ring
  change (layeredTime L i j ω y v : EReal) - (τ _ _ : ℝ) ≤ _ at hA
  change (layeredTime L j k ω v w : EReal) - (τ _ _ : ℝ) ≤ _ at hB
  change (layeredTime L i k ω y w : EReal) - (τ _ _ : ℝ) ≤ _
  rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
    ← EReal.coe_add] at hA hB ⊢
  rw [layeredTime_eq_iInf_add hL hij hjk]
  apply (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf_le _ v)).trans
  rw [EReal.coe_ennreal_add]
  have hh := add_le_add hA hB
  rw [← EReal.coe_add] at hh
  convert hh using 1
  congr 1
  linarith only [he]

/-- Bounds for a prescribed sequence of cut heights are additive over the shell pieces. -/
theorem joined_cutReduced_le_sum {K L : ℕ} (hL : 1 ≤ L) (i₀ a b : ℤ)
    (hab : a < b) (ha : -(2 : ℤ) ^ K ≤ a) (hb : b ≤ (2 : ℤ) ^ K)
    (μ : PtNorm 1) (t : ℝ) (ω : Config 1) (z : ℤ → ℤ) (A : (ℤ × ℤ) → ℝ)
    (hlocal : ∀ I ∈ joinedShellPieces K a b,
      cutReduced μ t L ω (i₀ + max a I.1) (i₀ + min b I.2)
        (z (max a I.1)) (z (min b I.2)) ≤ (A I : EReal)) :
    cutReduced μ t L ω (i₀ + a) (i₀ + b) (z a) (z b) ≤
      ((∑ I ∈ joinedShellPieces K a b, A I : ℝ) : EReal) := by
  let n := (b - a).toNat
  have hn : (n : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab.le)
  clear_value n
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    obtain ⟨I, hI, hlo, hhi⟩ := joined_shell_cover ha (hab.trans_le hb)
    obtain ⟨hnot, heq, hnext⟩ := joinedShellPieces_eq_insert hab hI hlo hhi
    let j := min b I.2
    have haj : a < j := lt_min hab hhi
    have hjb : j ≤ b := min_le_left ..
    have hI' : I ∈ joinedShellPieces K a b := by rw [heq]; exact Finset.mem_insert_self _ _
    have h₁ := hlocal I hI'
    rw [max_eq_left hlo] at h₁
    rw [heq, Finset.sum_insert hnot]
    rcases hjb.lt_or_eq with hjb | hjb
    · have htail (J : ℤ × ℤ) (hJ : J ∈ joinedShellPieces K j b) :
          cutReduced μ t L ω (i₀ + max j J.1) (i₀ + min b J.2)
            (z (max j J.1)) (z (min b J.2)) ≤ (A J : EReal) := by
        obtain ⟨hj, ha⟩ := hnext J hJ
        change j ≤ J.1 at hj
        have hJ' : J ∈ joinedShellPieces K a b := by rw [heq]; exact Finset.mem_insert_of_mem hJ
        simpa only [ha, max_eq_right hj] using hlocal J hJ'
      have hn' : (b - j).toNat < n := by omega
      have h₂ := ih _ hn' j hjb (ha.trans haj.le) htail (Int.toNat_of_nonneg (sub_nonneg.mpr
        hjb.le))
      exact joined_cutReduced_le_add μ t L hL ω (add_lt_add_right haj i₀)
        (add_lt_add_right hjb i₀) h₁ h₂
    · change cutReduced μ t L ω (i₀ + a) (i₀ + j) (z a) (z j) ≤ (A I : EReal) at h₁
      change _ ≤ ((A I + ∑ J ∈ joinedShellPieces K j b, A J : ℝ) : EReal)
      rw [hjb] at h₁ ⊢
      have hh : joinedShellPieces K b b = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun I hI => (not_lt_of_ge ((min_le_left ..).trans (le_max_left ..)))
          (joinedShellPieces_mem.mp hI).2
      simpa only [hh, Finset.sum_empty, add_zero] using h₁

/-- Lower cut costs are bounded above by the cost of each admissible path. -/
theorem joined_cutReduced_le_walk (μ : PtNorm 1) (t : ℝ) (L : ℕ) (ω : Config 1)
    {i j y w : ℤ} (π : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w))
    (hπ : IsLayeredWalk L i j π) :
    cutReduced μ t L ω i j y w ≤ (reducedCost μ t (deriv (slopeCost μ) t) ω π : EReal) := by
  rw [reducedCost, EReal.coe_sub, ← EReal.coe_nnreal_eq_coe_real, cutReduced]
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (layeredTime_le_walkCost ω hπ)) le_rfl

/-- A vertex at the given cut is the cut site of its height. -/
theorem joined_eq_cutSite {L : ℕ} {i : ℤ} {x : Vertex 1} (hx : x.1 = i * (L : ℤ)) :
    x = cutSite L i (x.2 0) := by
  apply Prod.ext hx
  funext j
  rw [Subsingleton.elim j (0 : Fin 1)]
  rfl

/-- The perspective of the convex slope cost is subadditive under concatenation. -/
theorem joined_profileK_sum_le {ι : Type*} (S : Finset ι) (μ : PtNorm 1) (t : ℝ)
    (B w : ι → ℝ) (l : ℝ) (hl : 0 < l) (hB : ∀ i ∈ S, 0 < B i)
    (hs : ∑ i ∈ S, B i = l) :
    profileK μ t l (∑ i ∈ S, w i) ≤ ∑ i ∈ S, profileK μ t (B i) (w i) := by
  have hw : ∑ i ∈ S, B i / l = 1 := by rw [← Finset.sum_div, hs, div_self hl.ne']
  have hj := (slopeCost_convexOn μ).map_sum_le
    (fun i hi => div_nonneg (hB i hi).le hl.le) hw
    (fun i _ => mem_univ (t + w i / B i))
  have h₁ : ∑ i ∈ S, (B i / l) • (t + w i / B i) = t + (∑ i ∈ S, w i) / l := by
    calc
      _ = ∑ i ∈ S, ((B i / l) * t + w i / l) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [smul_eq_mul]
        field_simp [(hB i hi).ne']
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, ← Finset.sum_div]
  rw [h₁] at hj
  have h₂ : l * (∑ i ∈ S, (B i / l) • slopeCost μ (t + w i / B i)) =
      ∑ i ∈ S, B i * slopeCost μ (t + w i / B i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_eq_mul]
    field_simp
  have h₃ := mul_le_mul_of_nonneg_left hj hl.le
  rw [h₂] at h₃
  have he : (∑ i ∈ S, profileK μ t (B i) (w i)) =
      (∑ i ∈ S, B i * slopeCost μ (t + w i / B i)) -
        l * slopeCost μ t - deriv (slopeCost μ) t * (∑ i ∈ S, w i) := by
    calc
      _ = ∑ i ∈ S, (B i * slopeCost μ (t + w i / B i) -
          B i * slopeCost μ t - deriv (slopeCost μ) t * w i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [profileK_eq μ t (hB i hi).ne', mul_sub]
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hs,
        ← Finset.mul_sum]
  rw [he, profileK_eq μ t hl.ne']
  linarith only [h₃]

/-- Changing the transverse displacement costs at most a fixed multiple of its change. -/
theorem joined_profileK_round (μ : PtNorm 1) (t : ℝ) {l : ℝ} (hl : 0 < l) (w d : ℝ) :
    |profileK μ t l (w + d) - profileK μ t l w| ≤ 2 * μ.val (pt2 0 1) * |d| := by
  let V := μ.val (pt2 0 1)
  have hV : 0 ≤ V := apply_nonneg _ _
  have ht : |deriv (slopeCost μ) t| ≤ V := by
    rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lip' hV (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using abs_slopeCost_sub_le μ x t)
  rw [profileK_eq μ t hl.ne', profileK_eq μ t hl.ne']
  let Δ := slopeCost μ (t + (w + d) / l) - slopeCost μ (t + w / l)
  have he : l * (slopeCost μ (t + (w + d) / l) - slopeCost μ t) -
      deriv (slopeCost μ) t * (w + d) -
      (l * (slopeCost μ (t + w / l) - slopeCost μ t) - deriv (slopeCost μ) t * w) =
        l * Δ + -(deriv (slopeCost μ) t * d) := by dsimp [Δ]; ring
  have hΔ : |Δ| ≤ V * (|d| / l) := by
    have hh := abs_slopeCost_sub_le μ (t + (w + d) / l) (t + w / l)
    rwa [show t + (w + d) / l - (t + w / l) = d / l by ring, abs_div, abs_of_pos hl] at hh
  rw [he]
  calc
    _ ≤ l * |Δ| + |deriv (slopeCost μ) t| * |d| := by
      simpa only [abs_neg, abs_mul, abs_of_pos hl] using abs_add_le (l * Δ)
        (-(deriv (slopeCost μ) t * d))
    _ ≤ l * (V * (|d| / l)) + V * |d| :=
      add_le_add (mul_le_mul_of_nonneg_left hΔ hl.le) (mul_le_mul_of_nonneg_right ht (abs_nonneg d))
    _ = _ := by change _ = 2 * V * |d|; field_simp; ring

end FPPCurvature
