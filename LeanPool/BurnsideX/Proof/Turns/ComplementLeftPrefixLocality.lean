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

/-! # Left-neighbour locality under common-prefix turns with differing endpoints -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem target_caps_eq_of_common_guarded_window
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (B : Bool → FreeGroup (Fin m))
    (L targetRight central tail : Bool → List (Fin m × Bool))
    (target : Bool → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (reserve b₁₅ b₁₆ c₁₅ : List (Fin m × Bool))
    (hTarget : ∀ t, IsMaximalRankOccurrence n r (B t) (target t).1 (target t).2.1 (target t).2.2)
    (hTargetBody : ∀ t, (target t).2.1 = reserve ++ b₁₆ ++ targetRight t)
    (hTargetHead : ∀ t, (target t).1 = L t)
    (hLeftNonempty : ∀ t, L t ≠ [])
    (hLeftLetter : (L false).getLast? = (L true).getLast?)
    (hOutput : ∀ t, (B t).toWord = (L t ++ reserve) ++ b₁₅ ++ central t ++ c₁₅ ++ tail t)
    (hCentral : central false = central true)
    (hAfterPrefix : (target false).1.length + (target false).2.1.length <
      (L false ++ reserve ++ b₁₅ ++ central false).length) :
    targetRight false = targetRight true ∧ (target false).2.2.head? = (target true).2.2.head? := by
  have hlast (w : List (Fin m × Bool)) (hw : w ≠ []) :
      ∃ H : List (Fin m × Bool), ∃ letter, w = H ++ [letter] := by
    induction w using List.reverseRecOn with
    | nil => exact False.elim (hw rfl)
    | append_singleton H letter _ => exact ⟨H, letter, rfl⟩
  obtain ⟨H₀, letter, hL₀⟩ := hlast (L false) (hLeftNonempty false)
  obtain ⟨H₁, letter', hL₁⟩ := hlast (L true) (hLeftNonempty true)
  have hletter : letter = letter' := by
    simpa only [hL₀, hL₁, List.getLast?_concat, Option.some.injEq] using hLeftLetter
  subst letter'
  let common := [letter] ++ reserve ++ b₁₅ ++ central false ++ c₁₅
  let oldTail := tail false
  let newTail := tail true
  have hword₀ : (B false).toWord = H₀ ++ common ++ oldTail := by
    simpa only [common, oldTail, hL₀, List.append_assoc] using hOutput false
  have hword₁ : (B true).toWord = H₁ ++ common ++ newTail := by
    simpa only [common, newTail, hL₁, ← hCentral, List.append_assoc] using hOutput true
  have hinside : (target false).1.length + (target false).2.1.length < H₀.length +
      common.length := by
    simp only [hL₀, List.length_append, List.length_singleton] at hAfterPrefix
    simp only [common, List.length_append, List.length_singleton]
    omega
  obtain ⟨P, Q, _hcommon, hPne, hQne, hP, hQ, hnew⟩ :=
    (hTarget false).in_common_middle m n hm hn hbound r hprev (B false) (B true)
      (target false).1 (target false).2.1 (target false).2.2 H₀ oldTail H₁ newTail common
      hword₀ hword₁ (by
        rw [hTargetHead false, hL₀, List.length_append, List.length_singleton]
        omega) hinside
  have hPeq : P = [letter] := List.append_cancel_left (as := H₀)
    (hP.symm.trans ((hTargetHead false).trans hL₀))
  have hstart : (H₁ ++ P).length = (target true).1.length := by
    rw [hPeq, hTargetHead true, hL₁]
  have heq := hnew.eq_of_same_start (B true) (H₁ ++ P) (target false).2.1 (Q ++ newTail)
    (target true).1 (target true).2.1 (target true).2.2 (hTarget true) hstart
  have hresidual : targetRight false = targetRight true := List.append_cancel_left
    (as := reserve ++ b₁₆)
    ((hTargetBody false).symm.trans (heq.2.1.trans (hTargetBody true)))
  refine ⟨hresidual, ?_⟩
  rw [hQ, ← heq.2.2, List.head?_append_of_ne_nil Q hQne,
    List.head?_append_of_ne_nil Q hQne]

/-- A right-hand turn may have a different length in the two source words.
Only its raw prefix ray and the actual bridge from the target's fixed source
guard to the turn's start must match. The inserted guard at raw position62
has a common prefix class independent of the later raw endpoint. IH11 then
fixes the literal central output, including the target's updated right letter. -/
theorem left_neighbour_guarded_window_of_common_prefix_turn_and_head
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (c b : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (V : Bool → List (Fin m × Bool)) (bridge reserve : List (Fin m × Bool)) (K : Bool → ℕ)
    (hV : ∀ t, V t <+: (List.replicate (K t) c.toWord).flatten)
    (hVlong : ∀ t, 123 * c.toWord.length ≤ (V t).length)
    (B p d₁ d₂ d₃ e root targetRoot : Bool → FreeGroup (Fin m))
    (L middle tail targetRight : Bool → List (Fin m × Bool))
    (observer target : Bool →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hDiagram : ∀ t, RankComplementDiagramHypotheses m n r
      (L t ++ reserve ++ (List.replicate 16 b.toWord).flatten ++ bridge) (V t) (B t)
      (p t) (d₁ t) (d₂ t) (d₃ t) (e t) (root t) (middle t) (tail t) (observer t) c.toWord.length)
    (hCan : ∀ t, B t ∈ canonicalWords n (r - 1))
    (hTarget : ∀ t, IsMaximalRankOccurrence n r (B t)
      (target t).1 (target t).2.1 (target t).2.2)
    (hTargetRel : ∀ t, targetRoot t ^ n ∈ relators n r)
    (hTargetFractional : ∀ t, ∃ J : ℕ,
      (target t).2.1 <+: (List.replicate J (targetRoot t).toWord).flatten)
    (hTargetBody : ∀ t, (target t).2.1 = reserve ++
      (List.replicate 16 b.toWord).flatten ++ targetRight t)
    (hTargetHead : ∀ t, (target t).1 = L t)
    (hOrder : ∀ t, (target t).1.length < (observer t).1.length)
    (hLeftNonempty : ∀ t, L t ≠ [])
    (hLeftLetter : (L false).getLast? = (L true).getLast?) :
    ∃ residualRight windowMiddle : List (Fin m × Bool),
    ∃ guardLeft guardRight : Bool → List (Fin m × Bool),
      (∀ t, (target t).2.1 = reserve ++ (List.replicate 16 b.toWord).flatten ++ residualRight) ∧
      (target false).2.2.head? = (target true).2.2.head? ∧
      (∀ t, (observer t).2.1 = guardLeft t ++
        (List.replicate 16 c.toWord).flatten ++ guardRight t) ∧
      (∀ t, 47 * c.toWord.length < (guardLeft t).length ∧
        30 * c.toWord.length < (guardRight t).length) ∧
      (∀ t, (B t).toWord = (L t ++ reserve) ++ (List.replicate 16 b.toWord).flatten ++
        windowMiddle ++ (List.replicate 15 c.toWord).flatten ++
          (c.toWord ++ guardRight t ++ (observer t).2.2)) ∧
      (∀ t, L t ++ reserve ++ (List.replicate 16 b.toWord).flatten ++ windowMiddle =
        (observer t).1 ++ guardLeft t) ∧
      (∀ t, QuotientGroup.mk' (Subgroup.normalClosure (⋃ q ≤ r - 1, relators n q))
          (FreeGroup.mk ((observer t).1 ++ guardLeft t)) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ q ≤ r - 1, relators n q))
          (FreeGroup.mk (L t ++ reserve ++ (List.replicate 16 b.toWord).flatten ++ bridge) * c ^
              62)) ∧
      (∀ t, QuotientGroup.mk' (Subgroup.normalClosure (⋃ q ≤ r - 1, relators n q))
          (FreeGroup.mk (((observer t).1 ++ guardLeft t) ++ (List.replicate 16 c.toWord).flatten)) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ q ≤ r - 1, relators n q))
          (FreeGroup.mk (L t ++ reserve ++ (List.replicate 16 b.toWord).flatten ++ bridge) * c ^
              78)) := by
  have hcore := hprev (r - 1) le_rfl
  have hguard (t : Bool) := rank_complement_diagram_right_processed_guard
    m n hm hn hbound r hr hprev c hc
      (L t ++ reserve ++ (List.replicate 16 b.toWord).flatten ++ bridge) (V t) (K t)
      (hV t) (hVlong t) (B t) (p t) (d₁ t) (d₂ t) (d₃ t) (e t) (root t)
      (middle t) (tail t) (observer t) (hDiagram t)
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
  have hTargetWord (t : Bool) : (B t).toWord = L t ++ reserve ++ b₁₆ ++
      (targetRight t ++ (target t).2.2) := by
    have hw := ((isMaximalRankOccurrence_iff n r (B t) (target t).1
      (target t).2.1 (target t).2.2).mp (hTarget t)).2.1
    simpa only [hTargetHead t, hTargetBody t, b₁₆, List.append_assoc] using hw
  have hAfter (t : Bool) : (target t).1.length + (target t).2.1.length < (startGuard t).length := by
    obtain ⟨I, hI⟩ := hTargetFractional t
    obtain ⟨J, hJ⟩ := (hDiagram t).fractional
    have hbound := ((hTarget t).end_le_start_add_sixteen m n hm hn hbound r hr hprev
      (B t) (target t).1 (target t).2.1 (target t).2.2
      (observer t).1 (observer t).2.1 (observer t).2.2 (hDiagram t).maximal
      (targetRoot t) (root t) (hTargetRel t) (hDiagram t).relator I J hI hJ (hOrder t)).2
    rw [(hDiagram t).period_length] at hbound
    have hreserve := hGuardLeft t
    simp only [startGuard, List.length_append]
    have hcpos : 0 < c.toWord.length := List.length_pos_iff.mpr (fun hz =>
      (root_properties_of_pow_mem_relators n r (by omega) hr c hc).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp hz))
    omega
  have hcuts (t : Bool) : ∃ central : List (Fin m × Bool),
      (L t ++ reserve ++ b₁₅) ++ central = startGuard t ∧
      (B t).toWord = (L t ++ reserve) ++ b₁₅ ++ central ++ c₁₅ ++
        (c.toWord ++ guardRight t ++ (observer t).2.2) := by
    have hp : L t ++ reserve ++ b₁₅ <+: (B t).toWord :=
      ⟨b.toWord ++ targetRight t ++ (target t).2.2, by
        simpa only [hbSplit, List.append_assoc] using (hTargetWord t).symm⟩
    have hq : startGuard t <+: (B t).toWord :=
      ⟨c₁₆ ++ (guardRight t ++ (observer t).2.2), by
        simpa only [List.append_assoc] using (hGuardWord t).symm⟩
    have hlen : (L t ++ reserve ++ b₁₅).length ≤ (startGuard t).length := by
      have hafter := hAfter t
      have hbody := congrArg List.length (hTargetBody t)
      have hhead := congrArg List.length (hTargetHead t)
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hbody
      simp only [b₁₅, List.length_append, PowerRemainder.length_flatten_replicate]
      omega
    obtain ⟨central, hcentral⟩ := List.prefix_of_prefix_length_le hp hq hlen
    refine ⟨central, hcentral, ?_⟩
    rw [hGuardWord t, ← hcentral, hcSplit]
    simp only [List.append_assoc]
  choose central hCut hOutput using hcuts
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators (m := m) n i))
  have hSourceGroup (t : Bool) : FreeGroup.mk
      (L t ++ reserve ++ (List.replicate 16 b.toWord).flatten ++ bridge) =
      FreeGroup.mk (L t ++ reserve ++ b₁₅) * b * FreeGroup.mk bridge := by
    change FreeGroup.mk (L t ++ reserve ++ b₁₆ ++ bridge) =
      FreeGroup.mk (L t ++ reserve ++ b₁₅) * b * FreeGroup.mk bridge
    rw [hbSplit]
    simp only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, mul_assoc]
  have hCentralClass (t : Bool) : f (FreeGroup.mk (central t)) = f (b * FreeGroup.mk bridge * c ^
      62) := by
    have hprefix := hGuardClass t
    change f (FreeGroup.mk (startGuard t)) =
      f (FreeGroup.mk (L t ++ reserve ++ (List.replicate 16 b.toWord).flatten ++ bridge) * c ^
          62) at hprefix
    rw [← hCut t, ← FreeGroup.mul_mk, map_mul, hSourceGroup t] at hprefix
    apply mul_left_cancel (a := f (FreeGroup.mk (L t ++ reserve ++ b₁₅)))
    simpa only [map_mul, mul_assoc] using hprefix
  have hbPrimitive := (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1
  have hcPrimitive := (root_properties_of_pow_mem_relators n r (by omega) hr c hc).1
  have hbNot := relator_not_mem_earlier_of_definition n r (by omega) hr (b ^ n) hb
  have hcNot := relator_not_mem_earlier_of_definition n r (by omega) hr (c ^ n) hc
  have hCentral : central false = central true :=
    literal_middle_eq_of_two_canonical_guards_and_class_eq hcore b c hbPrimitive hcPrimitive hbNot
        hcNot
      (B false) (B true) (hCan false) (hCan true)
      (L false ++ reserve) (central false) (c.toWord ++ guardRight false ++ (observer false).2.2)
      (L true ++ reserve) (central true) (c.toWord ++ guardRight true ++ (observer true).2.2)
      (hOutput false) (hOutput true) ((hCentralClass false).trans (hCentralClass true).symm)
  have hBprefix : b₁₆ <+: b₁₅ ++ central false := by
    have hp : L false ++ reserve ++ b₁₆ <+: (B false).toWord :=
      ⟨targetRight false ++ (target false).2.2,
        by simpa only [List.append_assoc] using (hTargetWord false).symm⟩
    have hq : startGuard false <+: (B false).toWord :=
      ⟨c₁₆ ++ (guardRight false ++ (observer false).2.2),
        by simpa only [List.append_assoc] using (hGuardWord false).symm⟩
    have hlen : (L false ++ reserve ++ b₁₆).length ≤ (startGuard false).length := by
      have hafter := hAfter false
      have hbody := congrArg List.length (hTargetBody false)
      have hhead := congrArg List.length (hTargetHead false)
      simp only [List.length_append, b₁₆, PowerRemainder.length_flatten_replicate] at hbody ⊢
      omega
    have hprefix := List.prefix_of_prefix_length_le hp hq hlen
    rw [← hCut false] at hprefix
    exact (List.prefix_append_right_inj (L false ++ reserve)).mp
      (by simpa only [List.append_assoc] using hprefix)
  have hbPrefix : b.toWord <+: central false := by
    rw [hbSplit] at hBprefix
    exact (List.prefix_append_right_inj b₁₅).mp hBprefix
  obtain ⟨windowMiddle, hWindowMiddle⟩ := hbPrefix
  have hCentralForm (t : Bool) : central t = b.toWord ++ windowMiddle := by
    cases t with
    | false => exact hWindowMiddle.symm
    | true => exact hCentral.symm.trans hWindowMiddle.symm
  obtain ⟨hresidual, hHead⟩ := target_caps_eq_of_common_guarded_window m n hm hn hbound r hprev
    B L targetRight central (fun t => c.toWord ++ guardRight t ++ (observer t).2.2) target
    reserve b₁₅ b₁₆ c₁₅ hTarget hTargetBody hTargetHead hLeftNonempty hLeftLetter hOutput hCentral
    (by rw [hCut false]; exact hAfter false)
  refine ⟨targetRight false, windowMiddle, guardLeft, guardRight, ?_, hHead, hGuardBody,
    (fun t => ⟨hGuardLeft t, hGuardRight t⟩), ?_, ?_, hGuardClass, hGuardEnd⟩
  · intro t
    cases t with
    | false => exact hTargetBody false
    | true => simpa only [← hresidual] using hTargetBody true
  · intro t
    change (B t).toWord = (L t ++ reserve) ++ b₁₆ ++ windowMiddle ++ c₁₅ ++
      (c.toWord ++ guardRight t ++ (observer t).2.2)
    simpa only [hCentralForm t, hbSplit, List.append_assoc] using hOutput t
  · intro t
    change L t ++ reserve ++ b₁₆ ++ windowMiddle = startGuard t
    simpa only [hCentralForm t, hbSplit, List.append_assoc] using hCut t

end BurnsideX.Proof
