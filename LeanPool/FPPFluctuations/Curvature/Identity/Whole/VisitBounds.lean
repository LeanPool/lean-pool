/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Portions
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutVisits
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! Indexed cut portions and visits in a closed layer strip. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Cut bounds at length at least the slack scale imply the two local conclusions of l:whole. -/
theorem whole_visit_bounds_of_cut_upper
    {μ : PtNorm 1} {t h c u ε T z S B E s₀ : ℝ} {ω : Config 1}
    {L : ℕ} {a b x y : ℤ} (hL : 2 ≤ L) (hab : a < b) (hs₀ : (L : ℝ) ≤ s₀)
    (hc : 0 < c) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (htest : IntervalTests μ t h L a b c u ε T z ω)
    (π : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b y))
    (hπ : IsLayeredWalk L a b π)
    (hslack : ∀ (w : ℤ) (p : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b w)),
      IsLayeredWalk L a b p → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω p + S)
    (herr : ∀ l : ℝ, (L : ℝ) ≤ l → l ≤ (b - a) * L → ∀ p ∈ π.support, ∀ q ∈ π.support,
      testError μ t h T z ((b - a) * L) l p q ≤ E * scaleR μ l t)
    (hcut : ∀ i j : ℤ, a ≤ i → i < j → j ≤ b → s₀ ≤ (j - i) * L →
      cutReduced μ t L ω i j (walkCutHeight L i π) (walkCutHeight L j π) + (S : EReal) ≤
        ((B * scaleR μ ((j - i) * L) t : ℝ) : EReal)) :
    (∀ m n : ℕ, m ≤ n → n ≤ π.length →
      (π.getVert m).1 ∈ Set.range (fun i : ℤ => i * (L : ℤ)) →
      (π.getVert n).1 ∈ Set.range (fun i : ℤ => i * (L : ℤ)) →
      s₀ ≤ ((π.getVert n).1 - (π.getVert m).1 : ℤ) →
      let l : ℝ := ((π.getVert n).1 - (π.getVert m).1 : ℤ)
      |lineOffset t 0 (π.getVert n - π.getVert m)| ≤ (3 * ((B + 3 * E) / c)) * scaleW μ l t ∧
      |segmentReduced μ t ω π m n| ≤ (3 * (B + 2 * E)) * scaleR μ l t) ∧
    (s₀ = L → ∀ i : ℤ, a ≤ i → i < b → ∀ v ∈ π.support,
      i * (L : ℤ) ≤ v.1 → v.1 ≤ (i + 1) * (L : ℤ) →
      |lineOffset t 0 (v - cutSite L i (walkCutHeight L i π))| ≤
        (3 * ((B + 3 * E) / c)) * scaleW μ L t) := by
  have hL₁ : 1 ≤ L := by omega
  have hLZ : 0 < (L : ℤ) := by omega
  have hL₀ : (0 : ℝ) < L := by positivity
  have hp₀ : ¬π.Nil := by
    intro hn
    have hlen := Walk.length_eq_zero_iff.mpr hn
    have he := π.getVert_length
    rw [hlen, Walk.getVert_zero] at he
    have hh : (a * (L : ℤ)) = b * L := congrArg Prod.fst he
    exact (mul_lt_mul_of_pos_right hab hLZ).ne hh
  have hcols := compact_walk_columns hL₁ π hπ hp₀
  constructor
  · intro m n hmn hn hmcut hncut hs
    obtain ⟨i, hi⟩ := hmcut
    obtain ⟨j, hj⟩ := hncut
    have he : (((π.getVert n).1 - (π.getVert m).1 : ℤ) : ℝ) = ((j : ℝ) - i) * L := by
      exact_mod_cast (show (π.getVert n).1 - (π.getVert m).1 = (j - i) * (L : ℤ) by
        rw [← hi, ← hj, sub_mul])
    have hij : i < j := by
      have hh := hL₀.trans_le (hs₀.trans (he ▸ hs))
      have h := (mul_pos_iff_of_pos_right hL₀).mp hh
      exact_mod_cast sub_pos.mp h
    have hai := le_of_mul_le_mul_right ((hcols _ (π.getVert_mem_support m)).1.trans_eq hi.symm) hLZ
    have hjb := le_of_mul_le_mul_right (hj.trans_le (hcols _ (π.getVert_mem_support n)).2) hLZ
    dsimp only
    rw [he]
    have hijL := mul_le_mul_of_nonneg_right hij.le hLZ.le
    exact whole_between_faces hL hab hc hB hE htest π hπ hslack herr hcut hai hij hjb
      (he ▸ hs) hmn hn hi.le (hi.symm.trans_le hijL) (hijL.trans_eq hj) hj.ge
  · intro hs i hai hib v hv hlow hhigh
    let x := cutSite L i (walkCutHeight L i π)
    have hx : x ∈ π.support := compact_walkCutHeight_mem_support hL₁ hai hib.le π hπ
    obtain ⟨m, hm, hm'⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    obtain ⟨n, hn, hn'⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hLen : ((i + 1 : ℤ) - (i : ℝ)) * L = L := by push_cast; ring
    have hlow' : i * (L : ℤ) ≤ (π.getVert m).1 := by rw [hm]; exact le_rfl
    have hhigh' : (π.getVert m).1 ≤ (i + 1) * (L : ℤ) := by
      rw [hm]
      exact mul_le_mul_of_nonneg_right (by omega) hLZ.le
    have hs' : s₀ ≤ ((i + 1 : ℤ) - (i : ℝ)) * L := by rw [hs, hLen]
    rcases le_total m n with hmn | hnm
    · have h := (whole_between_faces hL hab hc hB hE htest π hπ hslack herr hcut
        hai (by omega : i < i + 1) (by omega) hs' hmn hn' hlow' hhigh' (hn ▸ hlow) (hn ▸ hhigh)).1
      rwa [hm, hn, hLen] at h
    · have h := (whole_between_faces hL hab hc hB hE htest π hπ hslack herr hcut
        hai (by omega : i < i + 1) (by omega) hs' hnm hm' (hn ▸ hlow) (hn ▸ hhigh) hlow' hhigh').1
      rw [hm, hn, hLen, ← lineOffset_sub t 0 v x, abs_sub_comm] at h
      simpa only [lineOffset_sub] using h

end FPPCurvature
