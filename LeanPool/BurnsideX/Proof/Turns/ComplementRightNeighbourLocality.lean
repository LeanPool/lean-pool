/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementOffsetGuard
public import LeanPool.BurnsideX.Proof.Turns.PreservedMarkerContexts
public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder

/-! # Actual left-turn influence between a complement guard and a source guard -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two actual diagrams with the same raw complement and the same literal
tail through a protected right-neighbour core induce the SAME right-neighbour
body. The first output guard comes from raw position 46; its prefix class and
the preserved right suffix isolate the central class. IH11 makes that middle
literal, after which maximality at the actual ending cut identifies the mark.
No equality of selected correcting triangles or protected run cores is assumed. -/
theorem right_neighbour_guarded_body_and_left_letter_eq_of_common_raw_turn_and_tail
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (c b : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (V bridge reserve : List (Fin m × Bool)) (K : ℕ)
    (hV : V <+: (List.replicate K c.toWord).flatten)
    (hVlong : 123 * c.toWord.length ≤ V.length)
    (B p d₁ d₂ d₃ e root targetRoot : Bool → FreeGroup (Fin m))
    (L R middle tail targetLeft : Bool → List (Fin m × Bool))
    (observer target : Bool →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hDiagram : ∀ t, RankComplementDiagramHypotheses m n r (L t) V (B t)
      (p t) (d₁ t) (d₂ t) (d₃ t) (e t) (root t) (middle t) (tail t) (observer t) c.toWord.length)
    (hCan : ∀ t, B t ∈ canonicalWords n (r - 1))
    (hNormal : ∀ t, B t = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (L t) * FreeGroup.mk V * FreeGroup.mk
        (bridge ++ (List.replicate 16 b.toWord).flatten ++ reserve ++ R t)))
    (hTarget : ∀ t, IsMaximalRankOccurrence n r (B t)
      (target t).1 (target t).2.1 (target t).2.2)
    (hTargetRel : ∀ t, targetRoot t ^ n ∈ relators n r)
    (hTargetFractional : ∀ t, ∃ J : ℕ,
      (target t).2.1 <+: (List.replicate J (targetRoot t).toWord).flatten)
    (hTargetBody : ∀ t, (target t).2.1 = targetLeft t ++
      (List.replicate 16 b.toWord).flatten ++ reserve)
    (hTargetTail : ∀ t, (target t).2.2 = R t)
    (hOrder : ∀ t, (observer t).1.length < (target t).1.length)
    (hRightNonempty : ∀ t, R t ≠ [])
    (hRightLetter : (R false).head? = (R true).head?) :
    ((target false).2.1 = (target true).2.1 ∧
      ((target false).1).getLast? = ((target true).1).getLast?) ∧
    ∃ guardLeft guardRight : Bool → List (Fin m × Bool), ∃ common commonTargetLeft : List
        (Fin m × Bool), ∀ t,
      (target t).2.1 = commonTargetLeft ++ (List.replicate 16 b.toWord).flatten ++ reserve ∧
      (observer t).2.1 = guardLeft t ++ (List.replicate 16 c.toWord).flatten ++ guardRight t ∧
      31 * c.toWord.length < (guardLeft t).length ∧
      46 * c.toWord.length < (guardRight t).length ∧
      (B t).toWord = ((observer t).1 ++ guardLeft t) ++ (List.replicate 15 c.toWord).flatten ++
        common ++ (List.replicate 16 b.toWord).flatten ++ reserve ++ R t ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators n k))
        (FreeGroup.mk ((observer t).1 ++ guardLeft t)) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators n k))
        (FreeGroup.mk (L t) * c ^ 46) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators n k))
        (FreeGroup.mk (((observer t).1 ++ guardLeft t) ++ (List.replicate 16 c.toWord).flatten)) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators n k))
        (FreeGroup.mk (L t) * c ^ 62) := by
  have hcore := hprev (r - 1) le_rfl
  have hguard (t : Bool) := rank_complement_diagram_left_processed_guard
    m n hm hn hbound r hr hprev c hc (L t) V K hV hVlong
      (B t) (p t) (d₁ t) (d₂ t) (d₃ t) (e t) (root t) (middle t) (tail t)
      (observer t) (hDiagram t)
  choose guardLeft guardRight hGuardBody hGuardLeft hGuardRight hGuardClass hGuardEnd using hguard
  let startGuard := fun t => (observer t).1 ++ guardLeft t
  let c₁₅ := (List.replicate 15 c.toWord).flatten
  let c₁₆ := (List.replicate 16 c.toWord).flatten
  let b₁₅ := (List.replicate 15 b.toWord).flatten
  let b₁₆ := (List.replicate 16 b.toWord).flatten
  have hcSplit : c₁₆ = c₁₅ ++ c.toWord := by
    simp only [c₁₆, c₁₅, show 16 = 15 + 1 from rfl, List.replicate_add,
      List.flatten_append, List.replicate_one, List.flatten_singleton]
  have hbSplit : b₁₆ = b₁₅ ++ b.toWord := by
    simp only [b₁₆, b₁₅, show 16 = 15 + 1 from rfl, List.replicate_add,
      List.flatten_append, List.replicate_one, List.flatten_singleton]
  have hGuardWord (t : Bool) : (B t).toWord = startGuard t ++ c₁₆ ++
      (guardRight t ++ (observer t).2.2) := by
    have hw := ((isMaximalRankOccurrence_iff n r (B t) (observer t).1
      (observer t).2.1 (observer t).2.2).mp (hDiagram t).maximal).2.1
    simpa only [hGuardBody t, startGuard, c₁₆, List.append_assoc] using hw
  have hTargetWord (t : Bool) : (B t).toWord = ((target t).1 ++ targetLeft t) ++
      b₁₆ ++ (reserve ++ R t) := by
    have hw := ((isMaximalRankOccurrence_iff n r (B t) (target t).1
      (target t).2.1 (target t).2.2).mp (hTarget t)).2.1
    simpa only [hTargetBody t, hTargetTail t, b₁₆, List.append_assoc] using hw
  have hBefore (t : Bool) : (startGuard t ++ c₁₅).length < (target t).1.length := by
    obtain ⟨I, hI⟩ := (hDiagram t).fractional
    obtain ⟨J, hJ⟩ := hTargetFractional t
    have hbound := ((show IsMaximalRankOccurrence _ _ _ _ _ _ from (hDiagram
        t).maximal).end_le_start_add_sixteen m n hm hn hbound r hr hprev
      (B t) (observer t).1 (observer t).2.1 (observer t).2.2
      (target t).1 (target t).2.1 (target t).2.2 (hTarget t)
      (root t) (targetRoot t) (hDiagram t).relator (hTargetRel t) I J hI hJ (hOrder t)).1
    rw [(hDiagram t).period_length] at hbound
    have hbody := congrArg List.length (hGuardBody t)
    have hreserve := hGuardRight t
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hbody
    simp only [startGuard, c₁₅, List.length_append, PowerRemainder.length_flatten_replicate]
    have hcpos : 0 < c.toWord.length := List.length_pos_iff.mpr (fun hz =>
      (root_properties_of_pow_mem_relators n r (by omega) hr c hc).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp hz))
    omega
  have hcuts (t : Bool) : ∃ central : List (Fin m × Bool),
      (startGuard t ++ c₁₅) ++ central = (target t).1 ++ targetLeft t ∧
      (B t).toWord = startGuard t ++ c₁₅ ++ central ++ b₁₅ ++
        (b.toWord ++ reserve ++ R t) := by
    have hprefix : startGuard t ++ c₁₅ <+: (B t).toWord := by
      refine ⟨c.toWord ++ guardRight t ++ (observer t).2.2, ?_⟩
      simpa only [hcSplit, List.append_assoc] using (hGuardWord t).symm
    have htargetPrefix : (target t).1 ++ targetLeft t <+: (B t).toWord :=
      ⟨b₁₆ ++ (reserve ++ R t), by simpa only [List.append_assoc] using (hTargetWord t).symm⟩
    obtain ⟨central, hcentral⟩ := List.prefix_of_prefix_length_le hprefix htargetPrefix
      (by have := hBefore t; simp only [List.length_append] at this ⊢; omega)
    refine ⟨central, hcentral, ?_⟩
    rw [hTargetWord t, ← hcentral, hbSplit]
    simp only [List.append_assoc]
  choose central hCut hOutput using hcuts
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators (m := m) n i))
  have hLeftClass (t : Bool) : f (FreeGroup.mk (startGuard t ++ c₁₅)) =
      f (FreeGroup.mk (L t) * c ^ 61) := by
    rw [← FreeGroup.mul_mk]
    simp only [c₁₅, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]
    rw [map_mul, hGuardClass t, ← map_mul, mul_assoc, ← pow_add]
  have hRightClass (t : Bool) : f (FreeGroup.mk ((target t).1 ++ targetLeft t)) =
      f (FreeGroup.mk ((L t) ++ V ++ bridge)) := by
    apply normalized_prefix_class_of_preserved_suffix hcore (B t)
      ((L t) ++ V ++ bridge)
      ((target t).1 ++ targetLeft t) (b₁₆ ++ reserve ++ R t)
    · simpa only [b₁₆, ← FreeGroup.mul_mk, List.append_assoc, mul_assoc] using hNormal t
    · simpa only [List.append_assoc] using hTargetWord t
  have hCentralClass (t : Bool) : f (FreeGroup.mk (central t)) =
      f ((c ^ 61)⁻¹ * FreeGroup.mk V * FreeGroup.mk bridge) := by
    have hprefix := hRightClass t
    rw [← hCut t, ← FreeGroup.mul_mk, map_mul, hLeftClass t] at hprefix
    have hcancel : f (c ^ 61) * f (FreeGroup.mk (central t)) =
        f (FreeGroup.mk V) * f (FreeGroup.mk bridge) := by
      apply mul_left_cancel (a := f (FreeGroup.mk (L t)))
      simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord,
        map_mul, mul_assoc] using hprefix
    apply mul_left_cancel (a := f (c ^ 61))
    simpa only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left] using hcancel
  have hcPrimitive := (root_properties_of_pow_mem_relators n r (by omega) hr c hc).1
  have hbPrimitive := (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1
  have hcNot := relator_not_mem_earlier_of_definition n r (by omega) hr (c ^ n) hc
  have hbNot := relator_not_mem_earlier_of_definition n r (by omega) hr (b ^ n) hb
  have hCentral : central false = central true :=
    literal_middle_eq_of_two_canonical_guards_and_class_eq hcore c b hcPrimitive hbPrimitive hcNot
        hbNot
      (B false) (B true) (hCan false) (hCan true)
      (startGuard false) (central false) (b.toWord ++ reserve ++ R false)
      (startGuard true) (central true) (b.toWord ++ reserve ++ R true)
      (hOutput false) (hOutput true) ((hCentralClass false).trans (hCentralClass true).symm)
  cases hR₀ : R false with
  | nil => exact False.elim (hRightNonempty false hR₀)
  | cons letter rest₀ =>
    cases hR₁ : R true with
    | nil => exact False.elim (hRightNonempty true hR₁)
    | cons letter' rest₁ =>
      have hletter : letter = letter' := by simpa only [hR₀, hR₁, List.head?_cons,
        Option.some.injEq] using hRightLetter
      subst letter'
      let common := c₁₅ ++ central false ++ b₁₆ ++ reserve ++ [letter]
      have hword₀ : (B false).toWord = startGuard false ++ common ++ rest₀ := by
        simpa only [common, hR₀, hbSplit, List.append_assoc, List.singleton_append,
          List.cons_append, List.nil_append] using hOutput false
      have hword₁ : (B true).toWord = startGuard true ++ common ++ rest₁ := by
        simpa only [common, hR₁, ← hCentral, hbSplit, List.append_assoc, List.singleton_append,
          List.cons_append, List.nil_append] using hOutput true
      have hmax₀ : IsMaximalRankOccurrence n r (B false) (target false).1
          (target false).2.1 (letter :: rest₀) := by
        simpa only [hTargetTail false, hR₀] using hTarget false
      have hinside : (target false).1.length + (target false).2.1.length <
          (startGuard false).length + common.length := by
        have hcut := congrArg List.length (hCut false)
        have hbody := congrArg List.length (hTargetBody false)
        simp only [List.length_append, c₁₅, PowerRemainder.length_flatten_replicate] at hcut hbody
        simp only [common, List.length_append, List.length_singleton, c₁₅, b₁₆,
          PowerRemainder.length_flatten_replicate]
        omega
      obtain ⟨P, Q, _hcommon, hP, _hQ, hL, hR, hnew⟩ :=
        hmax₀.in_common_middle m n hm hn hbound r hprev (B false) (B true)
          (target false).1 (target false).2.1 (letter :: rest₀)
          (startGuard false) rest₀ (startGuard true) rest₁ common
          hword₀ hword₁ (by have := hBefore false; simp only [List.length_append] at this; omega)
              hinside
      have hQeq : Q = [letter] := List.append_cancel_right (bs := rest₀)
        (by simpa only [List.singleton_append] using hR.symm)
      have hEnd : (Q ++ rest₁).length = (target true).2.2.length := by
        rw [hQeq, hTargetTail true, hR₁, List.singleton_append]
      have heq := hnew.eq_of_same_end (B true) (startGuard true ++ P) (target false).2.1
        (Q ++ rest₁) (target true).1 (target true).2.1 (target true).2.2
          (hTarget true) hEnd
      refine ⟨⟨heq.2.1, ?_⟩, ?_⟩
      · rw [hL, ← heq.1]
        simp only [List.getLast?_append_of_ne_nil (startGuard false) hP,
          List.getLast?_append_of_ne_nil (startGuard true) hP]
      · refine ⟨guardLeft, guardRight, central false, targetLeft false, ?_⟩
        intro t
        refine ⟨?_, hGuardBody t, hGuardLeft t, hGuardRight t, ?_, hGuardClass t, hGuardEnd t⟩
        · cases t
          · exact hTargetBody false
          · exact heq.2.1.symm.trans (hTargetBody false)
        · cases t
          · simpa only [startGuard, c₁₅, b₁₆, hCentral, hbSplit, List.append_assoc] using hOutput
              false
          · simpa only [startGuard, c₁₅, b₁₆, hCentral, hbSplit, List.append_assoc] using hOutput
              true

end BurnsideX.Proof
