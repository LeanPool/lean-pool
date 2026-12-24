/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositeLowerQuadrant

/-! # Cubic Opposite Lower Key Fiber -/

@[expose] public section

namespace U1.N5
open Finset Submodule U1.Chi U1.OpenFace
noncomputable section

/-- The binary linear dual of the punctured lower-panel span. -/
abbrev OppositePuncturedLowerDual (R : ℕ) :=
  Module.Dual F₂ ↥(puncturedLowerPanelSpan R)

theorem oppositePuncturedLower_le (R : ℕ) : puncturedLowerPanelSpan R ≤ lowerPanelSpan R :=
  by
  apply span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i.val, rfl⟩

/-- Restrict a lower-panel linear form to the punctured span by composing with its inclusion. -/
def oppositeLowerDualRestrict (R : ℕ) (f : LowerPanelDual R) : OppositePuncturedLowerDual R :=
  f.comp (inclusion (oppositePuncturedLower_le R))

theorem oppositeLowerDualRestrict_apply (R : ℕ) (f : LowerPanelDual R)
    (x : puncturedLowerPanelSpan R) :
    oppositeLowerDualRestrict R f x = f (inclusion (oppositePuncturedLower_le R) x) :=
  rfl

/-- Every positive diagonal submask lies physically in the lower punctured quadrant. -/
theorem oppositeLower_ratioPow_add_one_mem (R n : ℕ) (hn : n ≤ 2 * R) :
    oppositePanelRatio ^ n + 1 ∈ puncturedLowerPanelSpan R :=
  by
  rw [oppositePanelRatio_pow_add_one_eq_truncatedDiagonal n (2 * R + 1) (by omega), ←
    oppositePuncturedLowerQuadrantSpan]
  apply Submodule.sum_mem
  intro l hl
  obtain ⟨hlt, hne, _⟩ := mem_filter.mp hl
  have hb : l ≤ 2 * R := by have hh := mem_range.mp hlt; omega
  exact
    subset_span
      ⟨⟨diagonalSite l, diagonalSite_mem_quadrantSites (Nat.pos_of_ne_zero hne) hb⟩, rfl⟩

theorem oppositeLower_x_mem (R : ℕ) :
    oppositePanelRatio ^ R + 1 ∈ puncturedLowerPanelSpan R :=
  oppositeLower_ratioPow_add_one_mem R R (by omega)

theorem oppositeLower_y_mem (R : ℕ) :
    oppositePanelRatio ^ (2 * R) + 1 ∈ puncturedLowerPanelSpan R :=
  oppositeLower_ratioPow_add_one_mem R (2 * R) le_rfl

theorem oppositeLower_cornerLabel (R : ℕ) :
    oppositePanelNormalizedLabel R (lowerPanelSite R 0 0) = 1 :=
  by
  rw [lowerPanelNormalizedLabel]
  simp

theorem oppositeLower_one_mem (R : ℕ) : (1 : RF) ∈ lowerPanelSpan R :=
  by
  rw [← oppositeLower_cornerLabel R]
  exact subset_span (Set.mem_range_self (0, 0))

/-- The punctured span and the key generate the full lower span, including the corner. -/
theorem oppositeLower_span_generated (R : ℕ) :
    lowerPanelSpan R = puncturedLowerPanelSpan R ⊔ span F₂ {oppositePanelRatio ^ (2 * R)} :=
  by
  let K := span F₂ ({oppositePanelRatio ^ (2 * R)} : Set RF)
  have hk : oppositePanelRatio ^ (2 * R) ∈ K := subset_span (Set.mem_singleton _)
  have hkey : oppositePanelRatio ^ (2 * R) ∈ lowerPanelSpan R := (lowerPanelKey R).property
  have hP : puncturedLowerPanelSpan R ≤ puncturedLowerPanelSpan R ⊔ K := le_sup_left
  have hK : K ≤ puncturedLowerPanelSpan R ⊔ K := le_sup_right
  have hKL : K ≤ lowerPanelSpan R := by
    apply span_le.mpr
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact hkey
  apply le_antisymm _ (sup_le (oppositePuncturedLower_le R) hKL)
  apply span_le.mpr
  rintro _ ⟨i, rfl⟩
  change
    oppositePanelNormalizedLabel R (lowerPanelSite R i.1 i.2) ∈ puncturedLowerPanelSpan R ⊔ K
  by_cases hi : 0 < i.1.val + i.2.val
  · exact hP (subset_span (Set.mem_range_self (⟨i, hi⟩ : PuncturedLowerPanelIndex R)))
  · have h0 : i = (0, 0) := by
      apply Prod.ext
      · apply Fin.ext
        change i.1.val = 0
        omega
      · apply Fin.ext
        change i.2.val = 0
        omega
    subst i
    change
      oppositePanelNormalizedLabel R (lowerPanelSite R 0 0) ∈ puncturedLowerPanelSpan R ⊔ K
    rw [oppositeLower_cornerLabel]
    have h := (puncturedLowerPanelSpan R ⊔ K).sub_mem (hP (oppositeLower_y_mem R)) (hK hk)
    rwa [add_sub_cancel_left] at h

/-- A concrete lower-panel character vanishes on the punctured span and is one on the key. -/
theorem exists_oppositeLowerKeyFlip (R : ℕ) (hR : 0 < R) :
    ∃ f : LowerPanelDual R, f (lowerPanelKey R) = 1 ∧ oppositeLowerDualRestrict R f = 0 :=
  by
  obtain ⟨g, hg, hzero⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem
      (oppositePanel_key_notMem_puncturedLowerPanelSpan R hR) inferInstance
  refine ⟨g.comp (lowerPanelSpan R).subtype, ?_, ?_⟩
  · change g (oppositePanelRatio ^ (2 * R)) = 1
    exact (bit_cases _).resolve_left hg
  · ext x
    change g x.val = 0
    have hx : g x.val ∈ (puncturedLowerPanelSpan R).map g := mem_map_of_mem x.property
    rwa [hzero, mem_bot] at hx

/-- A chosen lower-panel character taking value one on the key and vanishing on the punctured
span. -/
def oppositeLowerKeyFlip (R : ℕ) (hR : 0 < R) : LowerPanelDual R :=
  (exists_oppositeLowerKeyFlip R hR).choose

@[simp]
theorem oppositeLowerKeyFlip_key (R : ℕ) (hR : 0 < R) :
    oppositeLowerKeyFlip R hR (lowerPanelKey R) = 1 :=
  (exists_oppositeLowerKeyFlip R hR).choose_spec.1

theorem oppositeLowerKeyFlip_punctured (R : ℕ) (hR : 0 < R) (q : RF)
    (hq : q ∈ puncturedLowerPanelSpan R) :
    oppositeLowerKeyFlip R hR ⟨q, oppositePuncturedLower_le R hq⟩ = 0 := by
  exact LinearMap.congr_fun (exists_oppositeLowerKeyFlip R hR).choose_spec.2 ⟨q, hq⟩

@[simp]
theorem oppositeLowerKeyFlip_corner (R : ℕ) (hR : 0 < R) :
    oppositeLowerKeyFlip R hR ⟨1, oppositeLower_one_mem R⟩ = 1 :=
  by
  let f := oppositeLowerKeyFlip R hR
  let a : lowerPanelSpan R := lowerPanelKey R
  let b : lowerPanelSpan R := ⟨1, oppositeLower_one_mem R⟩
  have hsum : f (a + b) = 0 := oppositeLowerKeyFlip_punctured R hR _ (oppositeLower_y_mem R)
  rw [map_add, oppositeLowerKeyFlip_key] at hsum
  have hh : (1 : F₂) + 1 = 0 := by decide
  change f b = 1
  exact add_left_cancel (hsum.trans hh.symm)

/-- A fixed-key lower character is equivalent to its unrestricted punctured character. -/
def oppositeLowerKeyFiberEquiv (R : ℕ) (hR : 0 < R) (b : F₂) :
    { f : LowerPanelDual R // f (lowerPanelKey R) = b } ≃ OppositePuncturedLowerDual R :=
  Equiv.ofBijective (fun f => oppositeLowerDualRestrict R f.val)
    (by
      constructor
      · intro f g h
        apply Subtype.ext
        ext q
        have hq :
          q.val ∈ puncturedLowerPanelSpan R ⊔ span F₂ {oppositePanelRatio ^ (2 * R)} :=
          (oppositeLower_span_generated R).le q.property
        obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp hq
        obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hc
        have he : inclusion (oppositePuncturedLower_le R) ⟨a, ha⟩ + d • lowerPanelKey R = q :=
          Subtype.ext hac
        rw [← he, map_add, map_add, map_smul, map_smul, f.property, g.property]
        exact congrArg (fun v => v + d • b) (LinearMap.congr_fun h ⟨a, ha⟩)
      · intro f
        let j := inclusion (oppositePuncturedLower_le R)
        have hj : Function.Injective j := fun _ _ h =>
          Subtype.ext (congrArg (fun v : lowerPanelSpan R => v.val) h)
        obtain ⟨r, hr⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
        let g := f.comp r
        let c := b - g (lowerPanelKey R)
        let l := oppositeLowerKeyFlip R hR
        have hkey : (g + c • l) (lowerPanelKey R) = b :=
          by
          change g (lowerPanelKey R) + c * l (lowerPanelKey R) = b
          simp [l, c]
        refine ⟨⟨g + c • l, hkey⟩, ?_⟩
        ext x
        have hx : r (j x) = x := LinearMap.congr_fun hr x
        change f (r (j x)) + c * l (j x) = f x
        have hzero : l (j x) = 0 := oppositeLowerKeyFlip_punctured R hR _ x.property
        rw [hx, hzero, mul_zero, add_zero])

theorem oppositeLowerKeyFiberEquiv_apply (R : ℕ) (hR : 0 < R) (b : F₂)
    (f : { f : LowerPanelDual R // f (lowerPanelKey R) = b })
    (x : puncturedLowerPanelSpan R) :
    oppositeLowerKeyFiberEquiv R hR b f x =
      f.val (inclusion (oppositePuncturedLower_le R) x) :=
  rfl

theorem oppositeLowerKeyFiberEquiv_symm_apply_punctured (R : ℕ) (hR : 0 < R) (b : F₂)
    (f : OppositePuncturedLowerDual R) (x : puncturedLowerPanelSpan R) :
    ((oppositeLowerKeyFiberEquiv R hR b).symm f).val
        (inclusion (oppositePuncturedLower_le R) x) =
      f x :=
  LinearMap.congr_fun ((oppositeLowerKeyFiberEquiv R hR b).apply_symm_apply f) x

end
end U1.N5
