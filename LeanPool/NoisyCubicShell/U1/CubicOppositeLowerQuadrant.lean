/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelNativeHaar
public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelSubmasks

/-! # Cubic Opposite Lower Quadrant -/

@[expose] public section

namespace U1.N5
open Finset Submodule U1.Chi U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The relative coordinate of a lower-panel index, before translating to the physical corner.
-/
def oppositeLowerRelativeSite (R : ℕ) (i : OppositePanelIndex R) : Site :=
  (-(i.1.val : ℤ), -(i.2.val : ℤ), 0)

theorem oppositeLowerRelativeSite_translate (R : ℕ) (i : OppositePanelIndex R) :
    oppositeLowerRelativeSite R i + lowerPanelCorner R = lowerPanelSite R i.1 i.2 :=
  by
  rcases i with ⟨i, j⟩
  apply Prod.ext
  · change -(i.val : ℤ) + R = (R : ℤ) - i.val
    omega
  · apply Prod.ext
    · change -(j.val : ℤ) + R = (R : ℤ) - j.val
      omega
    · simp [oppositeLowerRelativeSite, lowerPanelCorner, lowerPanelSite]

theorem oppositeLowerRelativeSite_normalized (R : ℕ) (i : OppositePanelIndex R) :
    oppositePanelNormalizedLabel R (lowerPanelSite R i.1 i.2) =
      siteM (oppositeLowerRelativeSite R i) :=
  by
  rw [oppositePanelNormalizedLabel_eq, ← oppositeLowerRelativeSite_translate,
    add_sub_cancel_right]

theorem oppositeLowerRelativeSite_injective (R : ℕ) :
    Function.Injective (oppositeLowerRelativeSite R) :=
  by
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (Prod.fst ∘ Prod.snd) h
  change -(i.val : ℤ) = -(k.val : ℤ) at h₁
  change -(j.val : ℤ) = -(l.val : ℤ) at h₂
  exact
    Prod.ext (Fin.ext (by change i.val = k.val; omega))
      (Fin.ext (by change j.val = l.val; omega))

theorem oppositeLowerRelativeSite_ne_zero_iff (R : ℕ) (i : OppositePanelIndex R) :
    oppositeLowerRelativeSite R i ≠ 0 ↔ 0 < i.1.val + i.2.val :=
  by
  rcases i with ⟨i, j⟩
  change (-(i.val : ℤ), -(j.val : ℤ), (0 : ℤ)) ≠ (0, 0, 0) ↔ 0 < i.val + j.val
  simp only [ne_eq, Prod.mk.injEq, and_true]
  omega

theorem mem_quadrantPacket {n : ℕ} {p : Site} :
    p ∈ puncturePacket (quadrantSites n) ↔
      -(n : ℤ) ≤ p.1 ∧ p.1 ≤ 0 ∧ -(n : ℤ) ≤ p.2.1 ∧ p.2.1 ≤ 0 ∧ p.2.2 = 0 :=
  by
  simp only [puncturePacket, mem_insert, quadrantSites, mem_erase, mem_product, mem_Icc,
    mem_singleton]
  by_cases h : p = 0
  · subst p
    change
      (0 : Site) = 0 ∨ _ ↔
        -(n : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 0 ∧ -(n : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 0 ∧ (0 : ℤ) = 0
    simp
  · simp only [h, false_or, ne_eq, not_false_eq_true, true_and]
    tauto

/-- All lower-panel coordinates correspond to the literal punctured quadrant plus its origin.
-/
def oppositeLowerQuadrantEquiv (R : ℕ) :
    OppositePanelIndex R ≃ ↥(puncturePacket (quadrantSites (2 * R))) :=
  Equiv.ofBijective
    (fun i =>
      ⟨oppositeLowerRelativeSite R i,
        mem_quadrantPacket.mpr
          (by
            have hi : i.1.val ≤ 2 * R := Nat.le_of_lt_succ i.1.isLt
            have hj : i.2.val ≤ 2 * R := Nat.le_of_lt_succ i.2.isLt
            have hi' : (i.1.val : ℤ) ≤ ((2 * R : ℕ) : ℤ) := by exact_mod_cast hi
            have hj' : (i.2.val : ℤ) ≤ ((2 * R : ℕ) : ℤ) := by exact_mod_cast hj
            change
              -((2 * R : ℕ) : ℤ) ≤ -(i.1.val : ℤ) ∧
                -(i.1.val : ℤ) ≤ 0 ∧
                  -((2 * R : ℕ) : ℤ) ≤ -(i.2.val : ℤ) ∧ -(i.2.val : ℤ) ≤ 0 ∧ (0 : ℤ) = 0
            exact ⟨neg_le_neg hi', by omega, neg_le_neg hj', by omega, rfl⟩)⟩)
    ⟨fun _ _ h => oppositeLowerRelativeSite_injective R (congrArg Subtype.val h), fun p =>
      by
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := mem_quadrantPacket.mp p.property
      let i : Fin (2 * R + 1) := ⟨(-p.val.1).toNat, by omega⟩
      let j : Fin (2 * R + 1) := ⟨(-p.val.2.1).toNat, by omega⟩
      refine ⟨(i, j), Subtype.ext (Prod.ext ?_ (Prod.ext ?_ h₅.symm))⟩
      · change -(((-p.val.1).toNat : ℕ) : ℤ) = p.val.1
        omega
      · change -(((-p.val.2.1).toNat : ℕ) : ℤ) = p.val.2.1
        omega⟩

theorem oppositeLowerQuadrantEquiv_val (R : ℕ) (i : OppositePanelIndex R) :
    (oppositeLowerQuadrantEquiv R i).val = oppositeLowerRelativeSite R i :=
  rfl

@[simp]
theorem oppositeLowerQuadrantEquiv_corner (R : ℕ) :
    oppositeLowerQuadrantEquiv R (0, 0) = punctureOrigin (quadrantSites (2 * R)) :=
  Subtype.ext
    (by simp [oppositeLowerQuadrantEquiv_val, oppositeLowerRelativeSite, punctureOrigin])

theorem oppositeLowerQuadrant_nonzero (R : ℕ)
    (p : ↥(puncturePacket (quadrantSites (2 * R)))) :
    p.val ∈ quadrantSites (2 * R) ↔ p.val ≠ 0 :=
  ⟨fun h hz => origin_not_mem_quadrantSites _ (hz ▸ h), fun h =>
    (mem_insert.mp p.property).resolve_left h⟩

/-- The observed, noncorner readings have exactly the literal punctured quadrant index set. -/
def oppositePuncturedLowerQuadrantEquiv (R : ℕ) :
    PuncturedLowerPanelIndex R ≃ ↥(quadrantSites (2 * R)) :=
  Equiv.ofBijective
    (fun i =>
      ⟨oppositeLowerRelativeSite R i.val,
        (oppositeLowerQuadrant_nonzero R (oppositeLowerQuadrantEquiv R i.val)).mpr
          ((oppositeLowerRelativeSite_ne_zero_iff R i.val).mpr i.property)⟩)
    ⟨fun _ _ h =>
      Subtype.ext
        (oppositeLowerRelativeSite_injective R
          (congrArg (fun p : ↥(quadrantSites (2 * R)) => p.val) h)),
      fun p =>
      by
      obtain ⟨i, hi⟩ := (oppositeLowerQuadrantEquiv R).surjective (inPuncturePacket p)
      have hv : oppositeLowerRelativeSite R i = p.val :=
        congrArg (fun q : ↥(puncturePacket (quadrantSites (2 * R))) => q.val) hi
      have hn : oppositeLowerRelativeSite R i ≠ 0 :=
        by
        rw [hv]
        exact (oppositeLowerQuadrant_nonzero R (inPuncturePacket p)).mp p.property
      exact ⟨⟨i, (oppositeLowerRelativeSite_ne_zero_iff R i).mp hn⟩, Subtype.ext hv⟩⟩

theorem oppositePuncturedLowerQuadrantEquiv_val (R : ℕ) (i : PuncturedLowerPanelIndex R) :
    (oppositePuncturedLowerQuadrantEquiv R i).val = oppositeLowerRelativeSite R i.val :=
  rfl

theorem oppositeLowerQuadrantEquiv_inPuncturePacket (R : ℕ) (i : PuncturedLowerPanelIndex R) :
    oppositeLowerQuadrantEquiv R i.val =
      inPuncturePacket (oppositePuncturedLowerQuadrantEquiv R i) :=
  Subtype.ext rfl

/-- Normalization gives the native ground span of the relative quadrant packet. -/
theorem oppositeLowerQuadrantSpan (R : ℕ) :
    GroundSpan (puncturePacket (quadrantSites (2 * R))) = lowerPanelSpan R :=
  by
  change
    span F₂
        (insert 1
          (Set.range (fun p : ↥(puncturePacket (quadrantSites (2 * R))) => siteM p.val))) =
      lowerPanelSpan R
  have hcorner :
    (1 : RF) ∈ Set.range (fun p : ↥(puncturePacket (quadrantSites (2 * R))) => siteM p.val) :=
    ⟨punctureOrigin _, by simp [punctureOrigin, siteM]⟩
  rw [Set.insert_eq_of_mem hcorner, lowerPanelSpan]
  congr 1
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨i, rfl⟩ := (oppositeLowerQuadrantEquiv R).surjective p
    exact ⟨i, oppositeLowerRelativeSite_normalized R i⟩
  · rintro ⟨i, rfl⟩
    exact ⟨oppositeLowerQuadrantEquiv R i, (oppositeLowerRelativeSite_normalized R i).symm⟩

theorem oppositePuncturedLowerQuadrantSpan (R : ℕ) :
    span F₂ (Set.range (fun p : ↥(quadrantSites (2 * R)) => siteM p.val)) =
      puncturedLowerPanelSpan R :=
  by
  unfold puncturedLowerPanelSpan
  congr 1
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨i, rfl⟩ := (oppositePuncturedLowerQuadrantEquiv R).surjective p
    exact ⟨i, oppositeLowerRelativeSite_normalized R i.val⟩
  · rintro ⟨i, rfl⟩
    exact
      ⟨oppositePuncturedLowerQuadrantEquiv R i,
        (oppositeLowerRelativeSite_normalized R i.val).symm⟩

end
end U1.N5
