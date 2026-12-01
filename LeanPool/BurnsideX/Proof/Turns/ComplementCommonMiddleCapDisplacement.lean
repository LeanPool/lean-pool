/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementCommonMiddleUniqueness

/-! # Local cap displacement in the same actual normalized middle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The actual raw31 guard and the actual observer cap cut determine the
same cap-minus-removed displacement in a common middle. The two external
prefixes and whole canonical words may differ. -/
theorem rank_complement_middle_left_cap_displacement_eq (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (before V common : List (Fin m × Bool))
    (K : ℕ) (hV : V <+: (List.replicate K c.toWord).flatten)
    (hVlong : 46 * c.toWord.length ≤ V.length)
    (B : Bool → FreeGroup (Fin m)) (hCan : B false ∈ canonicalWords n (r - 1))
    (H R : Bool → List (Fin m × Bool))
    (hOutput : ∀ t, (B t).toWord = H t ++ common ++ R t)
    (p d₁ d₂ d₃ e root : Bool → FreeGroup (Fin m))
    (middle tail : Bool → List (Fin m × Bool))
    (observer : Bool → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hDiagram : ∀ t, RankComplementDiagramHypotheses m n r (H t ++ before) V
      (B t) (p t) (d₁ t) (d₂ t) (d₃ t) (e t) (root t) (middle t) (tail t)
      (observer t) c.toWord.length)
    (hInsideLeft : ∀ t, (H t).length < (observer t).1.length)
    (hInsideRight : ∀ t, (observer t).1.length + (observer t).2.1.length <
      (H t).length + common.length)
    (cap : Bool → List (Fin m × Bool))
    (hCap : ∀ t, (observer t).1 ++ cap t = (p t).toWord ++ (d₃ t).toWord) :
    (cap false).length + (d₂ true).toWord.length =
      (cap true).length + (d₂ false).toWord.length := by
  obtain ⟨P, _Q, _hMiddle, hObserver⟩ := rank_complement_witness_middle_data_eq
    m n hm hn hbound r hr hprev c hc before V common K hV hVlong
    B hCan H R hOutput p d₁ d₂ d₃ e root middle tail observer hDiagram hInsideLeft hInsideRight
  have hGuard (t : Bool) := rank_complement_diagram_prefix_at_thirtyone
    m n hm hn hbound r hr hprev c hc (H t ++ before) V K hV hVlong
    (B t) (p t) (d₁ t) (d₂ t) (d₃ t) (e t) (root t) (middle t) (tail t) (observer t) (hDiagram t)
  choose x hx hTake _hxLong hPrefix hClass using hGuard
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators (m := m) n i))
  let G := fun t => P ++ cap t ++ x t
  have hObserverLeft (t : Bool) : (observer t).1 = H t ++ P :=
    congrArg (fun w => w.1) (hObserver t).1
  have hCut (t : Bool) : (p t).toWord ++ (d₃ t).toWord ++ x t = H t ++ G t := by
    have hcap := congrArg (fun w => w ++ x t) (hCap t).symm
    simpa only [hObserverLeft t, G, List.append_assoc] using hcap
  have hGprefix (t : Bool) : G t <+: common := by
    have hprefix := hPrefix t
    rw [hCut t] at hprefix
    have hbound : (H t ++ G t).length ≤ (H t ++ common).length := by
      have hxlen := (hx t).length_le
      have hstop := (hDiagram t).contains_end
      have hinside := hInsideRight t
      have hcutlen := congrArg List.length (hCut t)
      simp only [List.length_append] at hcutlen ⊢
      omega
    exact (List.prefix_append_right_inj (H t)).mp (List.prefix_of_prefix_length_le hprefix
      (show H t ++ common <+: (B t).toWord from ⟨R t, by
        simpa only [List.append_assoc] using (hOutput t).symm⟩) hbound)
  have hGclass (t : Bool) : f (FreeGroup.mk (G t)) =
      f (FreeGroup.mk before * FreeGroup.mk (V.take (31 * c.toWord.length))) := by
    have hclass := hClass t
    rw [hCut t] at hclass
    apply mul_left_cancel (a := f (FreeGroup.mk (H t)))
    simpa only [← FreeGroup.mul_mk, map_mul, mul_assoc] using hclass
  have hFactor : common <:+: (B false).toWord :=
    ⟨H false, R false, by simpa only [List.append_assoc] using (hOutput false).symm⟩
  have hG : G false = G true := (hprev (r - 1) le_rfl).eq_of_prefixes_of_factor_of_coset_eq
    (B false) hCan common (G false) (G true) hFactor (hGprefix false) (hGprefix true)
    ((hGclass false).trans (hGclass true).symm)
  have hGlen := congrArg List.length hG
  have hRaw₀ := congrArg List.length (hTake false)
  have hRaw₁ := congrArg List.length (hTake true)
  simp only [G, List.length_append] at hGlen hRaw₀ hRaw₁
  omega

/-- Actual matching complementary bodies already supply the common canonical
factor. The two raw31 cuts then determine the same cap-minus-removed value
from their relative source-prefix classes; no external window bound is needed. -/
theorem rank_complement_diagram_cap_displacement_eq_of_matching_body_and_prefix_classes
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (L₁ L₂ V : List (Fin m × Bool)) (K : ℕ)
    (hV : V <+: (List.replicate K c.toWord).flatten) (hVlong : 46 * c.toWord.length ≤ V.length)
    (B C : FreeGroup (Fin m)) (hB : B ∈ canonicalWords n (r - 1))
    (p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ : FreeGroup (Fin m))
    (middle₁ tail₁ middle₂ tail₂ : List (Fin m × Bool))
    (o₁ o₂ : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (h₁ : RankComplementDiagramHypotheses m n r L₁ V B p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ middle₁ tail₁ o₁
        c.toWord.length)
    (h₂ : RankComplementDiagramHypotheses m n r L₂ V C p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ middle₂ tail₂ o₂
        c.toWord.length)
    (hBody : o₁.2.1 = o₂.2.1)
    (hRelative :
      let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators (m := m) n i))
      (f (FreeGroup.mk o₁.1))⁻¹ * f (FreeGroup.mk L₁) =
        (f (FreeGroup.mk o₂.1))⁻¹ * f (FreeGroup.mk L₂))
    (cap₁ cap₂ : List (Fin m × Bool))
    (hcap₁ : o₁.1 ++ cap₁ = p₁.toWord ++ d₁₃.toWord)
    (hcap₂ : o₂.1 ++ cap₂ = p₂.toWord ++ d₂₃.toWord) :
    cap₁.length + d₂₂.toWord.length = cap₂.length + d₁₂.toWord.length := by
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators (m := m) n i))
  change (f (FreeGroup.mk o₁.1))⁻¹ * f (FreeGroup.mk L₁) =
    (f (FreeGroup.mk o₂.1))⁻¹ * f (FreeGroup.mk L₂) at hRelative
  obtain ⟨x₁, hx₁, hraw₁, _hlong₁, hp₁, hclass₁⟩ :=
    rank_complement_diagram_prefix_at_thirtyone m n hm hn hbound r hr hprev
      c hc L₁ V K hV hVlong B p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ middle₁ tail₁ o₁ h₁
  obtain ⟨x₂, hx₂, hraw₂, _hlong₂, hp₂, hclass₂⟩ :=
    rank_complement_diagram_prefix_at_thirtyone m n hm hn hbound r hr hprev
      c hc L₂ V K hV hVlong C p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ middle₂ tail₂ o₂ h₂
  have hcut₁ : p₁.toWord ++ d₁₃.toWord ++ x₁ = o₁.1 ++ (cap₁ ++ x₁) := by
    rw [← hcap₁]
    simp only [List.append_assoc]
  have hcut₂ : p₂.toWord ++ d₂₃.toWord ++ x₂ = o₂.1 ++ (cap₂ ++ x₂) := by
    rw [← hcap₂]
    simp only [List.append_assoc]
  have hclass₁' : f (FreeGroup.mk (cap₁ ++ x₁)) =
      (f (FreeGroup.mk o₁.1))⁻¹ * f (FreeGroup.mk L₁) * f (FreeGroup.mk (V.take (31 *
          c.toWord.length))) := by
    rw [hcut₁] at hclass₁
    apply mul_left_cancel (a := f (FreeGroup.mk o₁.1))
    simpa only [← FreeGroup.mul_mk, map_mul, mul_assoc, mul_inv_cancel_left] using hclass₁
  have hclass₂' : f (FreeGroup.mk (cap₂ ++ x₂)) =
      (f (FreeGroup.mk o₂.1))⁻¹ * f (FreeGroup.mk L₂) * f (FreeGroup.mk (V.take (31 *
          c.toWord.length))) := by
    rw [hcut₂] at hclass₂
    apply mul_left_cancel (a := f (FreeGroup.mk o₂.1))
    simpa only [← FreeGroup.mul_mk, map_mul, mul_assoc, mul_inv_cancel_left] using hclass₂
  have hclasses : f (FreeGroup.mk (cap₁ ++ x₁)) = f (FreeGroup.mk (cap₂ ++ x₂)) := by
    rw [hclass₁', hclass₂', hRelative]
  have hprefix₁ : cap₁ ++ x₁ <+: o₁.2.1 := by
    apply (List.prefix_append_right_inj o₁.1).mp
    apply List.prefix_of_prefix_length_le
      (show o₁.1 ++ (cap₁ ++ x₁) <+: B.toWord from hcut₁ ▸ hp₁)
      (show o₁.1 ++ o₁.2.1 <+: B.toWord from
        ⟨o₁.2.2, ((isMaximalRankOccurrence_iff n r B _ _ _).mp h₁.maximal).2.1.symm⟩)
    have hxlen := hx₁.length_le
    have hEnd := h₁.contains_end
    have hCapLength := congrArg List.length hcap₁
    simp only [List.length_append] at hCapLength ⊢
    omega
  have hprefix₂ : cap₂ ++ x₂ <+: o₁.2.1 := by
    rw [hBody]
    apply (List.prefix_append_right_inj o₂.1).mp
    apply List.prefix_of_prefix_length_le
      (show o₂.1 ++ (cap₂ ++ x₂) <+: C.toWord from hcut₂ ▸ hp₂)
      (show o₂.1 ++ o₂.2.1 <+: C.toWord from
        ⟨o₂.2.2, ((isMaximalRankOccurrence_iff n r C _ _ _).mp h₂.maximal).2.1.symm⟩)
    have hxlen := hx₂.length_le
    have hEnd := h₂.contains_end
    have hCapLength := congrArg List.length hcap₂
    simp only [List.length_append] at hCapLength ⊢
    omega
  have hFactor : o₁.2.1 <:+: B.toWord :=
    ⟨o₁.1, o₁.2.2, ((isMaximalRankOccurrence_iff n r B _ _ _).mp h₁.maximal).2.1.symm⟩
  have hCuts := (hprev (r - 1) le_rfl).eq_of_prefixes_of_factor_of_coset_eq B hB
    o₁.2.1 (cap₁ ++ x₁) (cap₂ ++ x₂) hFactor hprefix₁ hprefix₂ hclasses
  have hCutLength := congrArg List.length hCuts
  have hRawLength := congrArg List.length (hraw₁.symm.trans hraw₂)
  simp only [List.length_append] at hCutLength hRawLength
  omega

end BurnsideX.Proof
