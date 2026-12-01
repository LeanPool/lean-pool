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

/-! # Actual own-complement locality between preserved neighbour guards -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Separate reserves in actual ordered neighbour marks bracket the entire
central maximal occurrence. This derives the needed guard exclusion from
maximal overlap, rather than assuming a geometric boundary exclusion. -/
theorem reserved_neighbour_guards_bracket_maximal_occurrence (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (B a b c : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hb : b ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (L u R M v S N w T left guardLeft reserveLeft reserveRight guardRight right : List
        (Fin m × Bool))
    (hLeft : IsMaximalRankOccurrence n r B L u R)
    (hCenter : IsMaximalRankOccurrence n r B M v S)
    (hRight : IsMaximalRankOccurrence n r B N w T)
    (K J H : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hw : w <+: (List.replicate H c.toWord).flatten)
    (hLeftBody : u = left ++ guardLeft ++ reserveLeft)
    (_hRightBody : w = reserveRight ++ guardRight ++ right)
    (hLeftReserve : 16 * a.toWord.length < reserveLeft.length)
    (hRightReserve : 16 * c.toWord.length < reserveRight.length)
    (hOrderLeft : L.length < M.length) (hOrderRight : M.length < N.length) :
    (L ++ left ++ guardLeft).length < M.length ∧
      M.length + v.length < (N ++ reserveRight).length := by
  have hleft := (hLeft.end_le_start_add_sixteen m n hm hn hbound r hr hprev
    B L u R M v S hCenter a b ha hb K J hu hv hOrderLeft).1
  have hright := (hCenter.end_le_start_add_sixteen m n hm hn hbound r hr hprev
    B M v S N w T hRight b c hb hc J H hv hw hOrderRight).2
  have hleftlen := congrArg List.length hLeftBody
  simp only [List.length_append] at hleftlen ⊢
  exact ⟨by omega, by omega⟩

/-- The actual own complement is local between two preserved neighbour
guards. Whole-word normalization first fixes the old quotient class of the
central output; IH11 makes that middle literal. The fixed raw guard's prefix
class then fixes its actual position in that same middle, so the supplied
maximal observers agree. No equality of correcting triangles is used. -/
theorem own_complement_body_eq_between_preserved_guards (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (c b d : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (hb : b ^ n ∈ relators n r) (hd : d ^ n ∈ relators n r)
    (V before after : List (Fin m × Bool)) (K : ℕ)
    (hV : V <+: (List.replicate K c.toWord).flatten)
    (hVlong : 46 * c.toWord.length ≤ V.length)
    (B p d₁ d₂ d₃ e root : Bool → FreeGroup (Fin m))
    (L R central middle tail : Bool → List (Fin m × Bool))
    (observer : Bool → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hDiagram : ∀ t, RankComplementDiagramHypotheses m n r
      (L t ++ (List.replicate 15 b.toWord).flatten ++ before) V (B t)
      (p t) (d₁ t) (d₂ t) (d₃ t) (e t) (root t) (middle t) (tail t)
      (observer t) c.toWord.length)
    (hNormal : ∀ t, B t = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (L t) * b ^ 15 * FreeGroup.mk before * FreeGroup.mk V *
        FreeGroup.mk after * d ^ 15 * FreeGroup.mk (R t)))
    (hOutput : ∀ t, (B t).toWord = L t ++ (List.replicate 15 b.toWord).flatten ++
      central t ++ (List.replicate 15 d.toWord).flatten ++ R t)
    (hInsideLeft : ∀ t, (L t ++ (List.replicate 15 b.toWord).flatten).length <
      (observer t).1.length)
    (hInsideRight : ∀ t, (observer t).1.length + (observer t).2.1.length <
      (L t ++ (List.replicate 15 b.toWord).flatten).length + (central t).length) :
    (observer false).2.1 = (observer true).2.1 := by
  have hcore := hprev (r - 1) le_rfl
  have hCan (t : Bool) : B t ∈ canonicalWords n (r - 1) := by
    rw [hNormal t]
    exact rankCanonicalForm_mem hcore _
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators (m := m) n i))
  have hCentralClass (t : Bool) : f (FreeGroup.mk (central t)) =
      f (FreeGroup.mk before * FreeGroup.mk V * FreeGroup.mk after) := by
    have hcoset : f (B t) = f (FreeGroup.mk (L t) * b ^ 15 * FreeGroup.mk before *
        FreeGroup.mk V * FreeGroup.mk after * d ^ 15 * FreeGroup.mk (R t)) := by
      rw [hNormal t]
      exact rankCanonicalForm_preserves_coset hcore _
    have hgroup : B t = FreeGroup.mk (L t) * b ^ 15 * FreeGroup.mk (central t) *
        d ^ 15 * FreeGroup.mk (R t) := by
      simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
        congrArg FreeGroup.mk (hOutput t)
    rw [hgroup] at hcoset
    apply mul_left_cancel (a := f (FreeGroup.mk (L t) * b ^ 15))
    apply mul_right_cancel (b := f (d ^ 15 * FreeGroup.mk (R t)))
    simpa only [map_mul, mul_assoc] using hcoset
  have hbPrimitive := (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1
  have hdPrimitive := (root_properties_of_pow_mem_relators n r (by omega) hr d hd).1
  have hbNot := relator_not_mem_earlier_of_definition n r (by omega) hr (b ^ n) hb
  have hdNot := relator_not_mem_earlier_of_definition n r (by omega) hr (d ^ n) hd
  have hCentral : central false = central true :=
    literal_middle_eq_of_two_canonical_guards_and_class_eq hcore b d hbPrimitive hdPrimitive hbNot
        hdNot
      (B false) (B true) (hCan false) (hCan true) (L false) (central false) (R false)
      (L true) (central true) (R true) (hOutput false) (hOutput true)
      ((hCentralClass false).trans (hCentralClass true).symm)
  have hcuts (t : Bool) : ∃ P Q : List (Fin m × Bool),
      (observer t).1 = (L t ++ (List.replicate 15 b.toWord).flatten) ++ P ∧
      (observer t).2.2 = Q ++ ((List.replicate 15 d.toWord).flatten ++ R t) ∧
      central t = P ++ (observer t).2.1 ++ Q ∧ P ≠ [] ∧ Q ≠ [] := by
    have hw := ((isMaximalRankOccurrence_iff n r (B t) (observer t).1
      (observer t).2.1 (observer t).2.2).mp (hDiagram t).maximal).2.1
    obtain ⟨P, Q, hP, hQ, hmid⟩ := exists_pieces_of_literal_interval_containment
      (B t).toWord (observer t).1 (observer t).2.1 (observer t).2.2
      (L t ++ (List.replicate 15 b.toWord).flatten) (central t)
      ((List.replicate 15 d.toWord).flatten ++ R t) hw
      (by simpa only [List.append_assoc] using hOutput t)
      (hInsideLeft t).le (hInsideRight t).le
    have hPlen := congrArg List.length hP
    have hmidlen := congrArg List.length hmid
    simp only [List.length_append] at hPlen hmidlen
    refine ⟨P, Q, hP, hQ, hmid, ?_, ?_⟩
    · intro hz
      have hleft := hInsideLeft t
      simp only [List.length_append] at hleft
      simp only [hz, List.length_nil] at hPlen
      omega
    · intro hz
      have hright := hInsideRight t
      simp only [List.length_append] at hright
      simp only [hz, List.length_nil] at hmidlen
      omega
  choose P Q hP hQ hMiddle hPne hQne using hcuts
  have hGuard (t : Bool) := rank_complement_diagram_offset_guard m n hm hn hbound r hr hprev
    c hc (L t ++ (List.replicate 15 b.toWord).flatten ++ before) V K 15 16 0 0 hV
    (by simpa only [Nat.add_zero] using hVlong) (by omega)
    (B t) (p t) (d₁ t) (d₂ t) (d₃ t) (e t) (root t) (middle t) (tail t) (observer t) (hDiagram t)
  choose x y rawTail guardLeft guardRight _hRaw _hRetained _hX _hY _hWord hGuardBody
    hGuardStart _hGuardTail _hLeftReserve _hRightReserve hGuardClass _hGuardEnd using hGuard
  let G := fun t => P t ++ guardLeft t
  have hGprefix (t : Bool) : G t <+: central t := by
    refine ⟨(List.replicate 16 c.toWord).flatten ++ guardRight t ++ Q t, ?_⟩
    simp only [hMiddle t, hGuardBody t, G, List.append_assoc]
  have hGclass (t : Bool) : f (FreeGroup.mk (G t)) = f (FreeGroup.mk before * c ^ 15) := by
    have hprefix := hGuardClass t
    rw [hGuardStart t] at hprefix
    apply mul_left_cancel (a := f (FreeGroup.mk (L t ++ (List.replicate 15 b.toWord).flatten)))
    simpa only [hP t, G, List.append_assoc, ← FreeGroup.mul_mk, map_mul, mul_assoc] using hprefix
  have hCentralFactor : central false <:+: (B false).toWord :=
    ⟨L false ++ (List.replicate 15 b.toWord).flatten,
      (List.replicate 15 d.toWord).flatten ++ R false,
      by simpa only [List.append_assoc] using (hOutput false).symm⟩
  have hG : G false = G true := hcore.eq_of_prefixes_of_factor_of_coset_eq
    (B false) (hCan false) (central false) (G false) (G true) hCentralFactor
      (hGprefix false) (by simpa only [hCentral] using hGprefix true)
      ((hGclass false).trans (hGclass true).symm)
  have hnewword : (B true).toWord =
      ((L true ++ (List.replicate 15 b.toWord).flatten) ++ P false) ++
        (observer false).2.1 ++ (Q false ++ ((List.replicate 15 d.toWord).flatten ++ R true)) := by
    rw [hOutput true, ← hCentral, hMiddle false]
    simp only [List.append_assoc]
  have hnew := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hDiagram
      false).maximal).of_same_neighbors m n hm hn hbound r hprev
    (B false) (B true) (observer false).1 (observer false).2.1 (observer false).2.2
    ((L true ++ (List.replicate 15 b.toWord).flatten) ++ P false)
    (Q false ++ ((List.replicate 15 d.toWord).flatten ++ R true)) hnewword (by
      rw [hP false, List.getLast?_append_of_ne_nil _ (hPne false),
        List.getLast?_append_of_ne_nil _ (hPne false)]) (by
      rw [hQ false, List.head?_append_of_ne_nil _ (hQne false),
        List.head?_append_of_ne_nil _ (hQne false)])
  by_contra hne
  have hnot : ¬(((L true ++ (List.replicate 15 b.toWord).flatten) ++ P false) = (observer true).1 ∧
      (observer false).2.1 = (observer true).2.1 ∧
      Q false ++ ((List.replicate 15 d.toWord).flatten ++ R true) = (observer true).2.2) :=
    fun heq => hne heq.2.1
  obtain ⟨I, hI⟩ := (hDiagram false).fractional
  obtain ⟨J, hJ⟩ := (hDiagram true).fractional
  have hsmall := (maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound r hr hprev
    (B true) ((L true ++ (List.replicate 15 b.toWord).flatten) ++ P false)
    (observer false).2.1 (Q false ++ ((List.replicate 15 d.toWord).flatten ++ R true))
    (observer true).1 (observer true).2.1 (observer true).2.2 hnew (hDiagram true).maximal hnot
    (root false) (root true) (hDiagram false).relator (hDiagram true).relator I J hI hJ).1
  rw [(hDiagram false).period_length] at hsmall
  have hGlen := congrArg List.length hG
  have hBody₀ := congrArg List.length (hGuardBody false)
  have hBody₁ := congrArg List.length (hGuardBody true)
  have hStart₁ := congrArg List.length (hP true)
  simp only [G, List.length_append, PowerRemainder.length_flatten_replicate]
    at hGlen hBody₀ hBody₁ hStart₁ hsmall
  omega

end BurnsideX.Proof
