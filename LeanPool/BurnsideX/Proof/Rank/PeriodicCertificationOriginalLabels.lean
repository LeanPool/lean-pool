/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.PeriodicPositionedMarks
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationLabelIndex
public import LeanPool.BurnsideX.ART.Word.OrderedPhysicalTranslation

/-! # The actual complete-family label of a positioned periodic translate -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Translate an eligible original mark at an explicit periodic cut and
identify its actual label in the SAME complete family. Both the original
body and aligned root are preserved; its new label is determined by its
physical start, not by an assumed label period. -/
theorem exists_certification_original_label_at_periodic_position
    {m n s J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    (hFamily : RankCertificationFamilyHypotheses m n s J A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (a : FreeGroup (Fin m)) (P Q : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (i : Fin J)
    (hleft : P.length < (familyOcc ∅ i).1.length)
    (hright : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
      P.length + N * a.toWord.length)
    (t : ℕ) (ht : 0 < t)
    (hfit : t + (familyOcc ∅ i).2.1.length < N * a.toWord.length)
    (hphase : ((familyOcc ∅ i).1.length - P.length) % a.toWord.length =
      t % a.toWord.length) :
    ∃ j : Fin J,
      (familyOcc ∅ j).2.1 = (familyOcc ∅ i).2.1 ∧
      familyRoots ∅ j = familyRoots ∅ i ∧ lengths j = lengths i ∧
      (familyOcc ∅ j).1.length = P.length + t := by
  have hactive : i ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
  have hmax : IsMaximalRankOccurrence n s A (familyOcc ∅ i).1
      (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 := by
    simpa only [hFamily.source] using (hFamily.stage ∅).maximal i hactive
  have hmarkword := ((isMaximalRankOccurrence_iff n s A (familyOcc ∅ i).1
    (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2).mp hmax).2.1
  obtain ⟨P₀, Q₀, hL, hR, hlocal⟩ := exists_pieces_of_literal_interval_containment
    A.toWord (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2
      P (List.replicate N a.toWord).flatten Q hmarkword hword hleft.le
      (by simpa only [PowerRemainder.length_flatten_replicate] using hright.le)
  have hLlen := congrArg List.length hL
  have hlocallen := congrArg List.length hlocal
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hLlen hlocallen
  have hP₀ : P₀ ≠ [] := by intro hz; simp only [hz, List.length_nil] at hLlen; omega
  have hQ₀ : Q₀ ≠ [] := by intro hz; simp only [hz, List.length_nil] at hlocallen; omega
  have hphase' : P₀.length % a.toWord.length = t % a.toWord.length := by
    have hcut : (familyOcc ∅ i).1.length - P.length = P₀.length := by omega
    simpa only [hcut] using hphase
  have hmax' : IsMaximalRankOccurrence n s A (P ++ P₀) (familyOcc ∅ i).2.1
      (Q₀ ++ Q) := by simpa only [hL, hR] using hmax
  obtain ⟨P', Q', _hnew, _hPlen, _hPne, _hQne, _hLast, _hHead, htranslated, hstart⟩ :=
    hmax'.at_periodic_position m n hm hn hbound s hprev A
      (List.replicate N a.toWord).flatten P Q P₀ (familyOcc ∅ i).2.1 Q₀
      a.toWord.length t (hasPeriod_flatten_replicate _ _) hlocal hP₀ hQ₀ hphase' ht
      (by simpa only [PowerRemainder.length_flatten_replicate] using hfit)
  obtain ⟨K, hperiod⟩ := (hFamily.stage ∅).fractional i hactive
  have hlong : 78 * (familyRoots ∅ i).toWord.length ≤ (familyOcc ∅ i).2.1.length := by
    simpa only [(hFamily.stage ∅).period_length i hactive] using (hFamily.original_bounds i).1
  obtain ⟨j, hj, _hunique⟩ := exists_unique_rank_certification_label_index
    (by omega : 16 ≤ n) hFamily ((P ++ P', (familyOcc ∅ i).2.1, Q' ++ Q))
    (familyRoots ∅ i) K htranslated ((hFamily.stage ∅).relator i hactive) hperiod hlong
  refine ⟨j, congrArg (fun z => z.2.1) hj.1, hj.2, ?_, ?_⟩
  · have hjActive : j ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
    rw [← (hFamily.stage ∅).period_length j hjActive, hj.2]
    exact (hFamily.stage ∅).period_length i hactive
  · simpa only [hj.1] using hstart

/-- Four actual consecutive physical translates determine one positive
period in the COMPLETE original label list. All intervening eligible marks
are translated, not just the four displayed equal bodies. -/
theorem certification_original_label_period_of_four_positioned_marks
    {m n s J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    (hFamily : RankCertificationFamilyHypotheses m n s J A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (a : FreeGroup (Fin m)) (P Q : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (ha : 0 < a.toWord.length) (i₀ i₁ i₂ i₃ : Fin J)
    (hstep₁ : (familyOcc ∅ i₁).1.length = (familyOcc ∅ i₀).1.length + a.toWord.length)
    (hstep₂ : (familyOcc ∅ i₂).1.length = (familyOcc ∅ i₁).1.length + a.toWord.length)
    (hstep₃ : (familyOcc ∅ i₃).1.length = (familyOcc ∅ i₂).1.length + a.toWord.length)
    (hbody₁ : (familyOcc ∅ i₁).2.1 = (familyOcc ∅ i₀).2.1)
    (hbody₂ : (familyOcc ∅ i₂).2.1 = (familyOcc ∅ i₀).2.1)
    (hbody₃ : (familyOcc ∅ i₃).2.1 = (familyOcc ∅ i₀).2.1)
    (hleft : P.length < (familyOcc ∅ i₀).1.length)
    (hright : (familyOcc ∅ i₃).1.length + (familyOcc ∅ i₃).2.1.length <
      P.length + N * a.toWord.length) :
    ∃ period : ℕ, 0 < period ∧ i₁.val = i₀.val + period ∧
      i₂.val = i₀.val + 2 * period ∧ i₃.val = i₀.val + 3 * period ∧
      ∀ i : Fin J, i₀ ≤ i → i ≤ i₂ → ∃ j : Fin J,
        j.val = i.val + period ∧
        (familyOcc ∅ j).2.1 = (familyOcc ∅ i).2.1 ∧
        familyRoots ∅ j = familyRoots ∅ i ∧ lengths j = lengths i ∧
        (familyOcc ∅ j).1.length = (familyOcc ∅ i).1.length + a.toWord.length := by
  have hactive (i : Fin J) : i ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
  have hmax (i : Fin J) : IsMaximalRankOccurrence n s A (familyOcc ∅ i).1
      (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 := by
    simpa only [hFamily.source] using (hFamily.stage ∅).maximal i (hactive i)
  have hends (i j : Fin J) (hij : i ≤ j) :
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤
        (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length := by
    by_cases heq : i = j
    · subst j; exact le_rfl
    · have hstart := hFamily.ordered (lt_of_le_of_ne hij heq)
      change (familyOcc ∅ i).1.length < (familyOcc ∅ j).1.length at hstart
      by_contra hnot
      obtain ⟨hL, _, _⟩ := (hmax i).eq_of_interval_containment A
        (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2
        (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2 (hmax j)
        hstart.le (by omega)
      have hlen := congrArg List.length hL
      omega
  have hi₀₁ : i₀ < i₁ := hFamily.ordered.lt_iff_lt.mp (by omega)
  have hi₁₂ : i₁ < i₂ := hFamily.ordered.lt_iff_lt.mp (by omega)
  have hi₂₃ : i₂ < i₃ := hFamily.ordered.lt_iff_lt.mp (by omega)
  have hbody₁len := congrArg List.length hbody₁
  have hbody₂len := congrArg List.length hbody₂
  have hbody₃len := congrArg List.length hbody₃
  have hforward (i : Fin J) (hi₀ : i₀ ≤ i) (hi₂ : i ≤ i₂) :
      ∃ j : Fin J, (familyOcc ∅ j).2.1 = (familyOcc ∅ i).2.1 ∧
        familyRoots ∅ j = familyRoots ∅ i ∧ lengths j = lengths i ∧
        (familyOcc ∅ j).1.length = (familyOcc ∅ i).1.length + a.toWord.length := by
    have hlo := hFamily.ordered.monotone hi₀
    have hhi := hends i i₂ hi₂
    have hsourceEnd : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
        P.length + N * a.toWord.length := by omega
    have hphase : ((familyOcc ∅ i).1.length - P.length) % a.toWord.length =
        ((familyOcc ∅ i).1.length - P.length + a.toWord.length) % a.toWord.length := by
      simp only [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
    obtain ⟨j, hbody, hroot, hlength, hposition⟩ :=
      exists_certification_original_label_at_periodic_position hm hn hbound hprev hFamily
        a P Q N hword i (by omega) hsourceEnd
        ((familyOcc ∅ i).1.length - P.length + a.toWord.length) (by omega)
        (by omega) hphase
    exact ⟨j, hbody, hroot, hlength, by omega⟩
  have hback (j : Fin J) (hj₁ : i₁ ≤ j) (hj₃ : j ≤ i₃) :
      ∃ i : Fin J, (familyOcc ∅ j).1.length = (familyOcc ∅ i).1.length + a.toWord.length := by
    have hlo := hFamily.ordered.monotone hj₁
    have hhi := hends j i₃ hj₃
    have hsourceEnd : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
        P.length + N * a.toWord.length := by omega
    have hcut : a.toWord.length < (familyOcc ∅ j).1.length - P.length := by omega
    have hphase : ((familyOcc ∅ j).1.length - P.length) % a.toWord.length =
        ((familyOcc ∅ j).1.length - P.length - a.toWord.length) % a.toWord.length := by
      conv_lhs => rw [← Nat.sub_add_cancel hcut.le]
      simp only [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
    obtain ⟨i, _hbody, _hroot, _hlength, hposition⟩ :=
      exists_certification_original_label_at_periodic_position hm hn hbound hprev hFamily
        a P Q N hword j (by omega) hsourceEnd
        ((familyOcc ∅ j).1.length - P.length - a.toWord.length) (by omega)
        (by omega) hphase
    exact ⟨i, by omega⟩
  let period := i₁.val - i₀.val
  have hperiod : 0 < period := by dsimp only [period]; exact Nat.sub_pos_of_lt hi₀₁
  have htranslated (i : Fin J) (hi₀ : i₀ ≤ i) (hi₂ : i ≤ i₂) :
      ∃ j : Fin J, j.val = i.val + period ∧
        (familyOcc ∅ j).2.1 = (familyOcc ∅ i).2.1 ∧
        familyRoots ∅ j = familyRoots ∅ i ∧ lengths j = lengths i ∧
        (familyOcc ∅ j).1.length = (familyOcc ∅ i).1.length + a.toWord.length := by
    obtain ⟨j, hbody, hroot, hlength, hposition⟩ := hforward i hi₀ hi₂
    have hj₁ : i₁ ≤ j := hFamily.ordered.le_iff_le.mp (by
      have hlo := hFamily.ordered.monotone hi₀
      omega)
    have hj₃ : j ≤ i₃ := hFamily.ordered.le_iff_le.mp (by
      have hhi := hFamily.ordered.monotone hi₂
      omega)
    have hgap := ordered_label_gap_eq_of_bidirectional_physical_translation
      (fun k : Fin J => (familyOcc ∅ k).1.length) hFamily.ordered
      i₀ i i₁ j a.toWord.length hstep₁ hposition
      (fun k hk₀ hki => by
        obtain ⟨l, _, _, _, hl⟩ := hforward k hk₀ (hki.le.trans hi₂)
        exact ⟨l, hl⟩)
      (fun l hl₁ hlj => hback l hl₁ (hlj.le.trans hj₃))
    refine ⟨j, ?_, hbody, hroot, hlength, hposition⟩
    dsimp only [period]
    change i₀.val ≤ i.val at hi₀
    change i₁.val ≤ j.val at hj₁
    change i₀.val < i₁.val at hi₀₁
    omega
  have hposition₁ : i₁.val = i₀.val + period := by
    dsimp only [period]
    change i₀.val < i₁.val at hi₀₁
    omega
  obtain ⟨j₂, hj₂, _hbody, _hroot, _hlength, hstart₂⟩ :=
    htranslated i₁ hi₀₁.le hi₁₂.le
  have hj₂eq : j₂ = i₂ := hFamily.ordered.injective (hstart₂.trans hstep₂.symm)
  obtain ⟨j₃, hj₃, _hbody, _hroot, _hlength, hstart₃⟩ :=
    htranslated i₂ (hi₀₁.le.trans hi₁₂.le) le_rfl
  have hj₃eq : j₃ = i₃ := hFamily.ordered.injective (hstart₃.trans hstep₃.symm)
  rw [hj₂eq] at hj₂
  rw [hj₃eq] at hj₃
  exact ⟨period, hperiod, hposition₁, by omega, by omega, htranslated⟩

end BurnsideX.Proof
