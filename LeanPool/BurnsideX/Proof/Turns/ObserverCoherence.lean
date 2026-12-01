/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ObserverStep
public import LeanPool.BurnsideX.Proof.Turns.PassiveOccurrenceDiamond
public import LeanPool.BurnsideX.ART.Turns.FiniteAction

/-! # Coherent passive observers over an existing active family -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A passive marked observer extends over every subset of an already
coherent active family. Every face is actual occurrence transport. The
two-step marked-cut theorem proves coherence before any witnesses are
chosen into a subset family. -/
theorem exists_coherent_rank_turn_observer {ι : Type*} [LinearOrder ι]
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
    {E : ι → ι → Prop} [DecidableRel E] (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    {S : Finset ι} {lengths : ι → ℕ} {cores : ι → List (Fin m × Bool)}
    {coreRoots : ι → FreeGroup (Fin m)}
    (words : Finset ι → FreeGroup (Fin m))
    (familyOcc : Finset ι → ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset ι → ι → FreeGroup (Fin m))
    (familyLeft familyRight : Finset ι → ι → List (Fin m × Bool))
    (hstage : ∀ T ⊆ S, RankTurnFamilyHypotheses m n r E (S \ T) lengths cores coreRoots
      (words T) (familyOcc T) (familyRoots T) (familyLeft T) (familyRight T))
    (hZero : ∀ T ⊆ S, ∀ i ∈ S \ T, ((S \ T).filter (E i)).card = 0 →
      (familyOcc T i).2.1.length ≤ (n - 61) * lengths i)
    (hface : ∀ T ⊆ S, ∀ i ∈ S \ T, IsRankTurn n r (words T) (words (insert i T)) ∧
      words (insert i T) = rankCanonicalForm n (r - 1)
        (FreeGroup.mk (familyOcc T i).1 * (familyRoots T i ^ n)⁻¹ *
          FreeGroup.mk (familyOcc T i).2.1 * FreeGroup.mk (familyOcc T i).2.2) ∧
      ∀ k ∈ (S \ T).erase i, RankTurnOccurrenceTransportHypotheses m n r E i k (lengths k)
        (words (insert i T)) (familyOcc T k) (familyRoots T k) (cores k)
        (familyLeft T k) (familyRight T k) (familyOcc (insert i T) k)
        (familyRoots (insert i T) k) (familyLeft (insert i T) k) (familyRight (insert i T) k))
    {d : ℕ} {core : List (Fin m × Bool)} {coreRoot : FreeGroup (Fin m)} {j : ι}
    {observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {root : FreeGroup (Fin m)} {left right : List (Fin m × Bool)}
    (hO : RankTurnObserverHypotheses m n r E S d core coreRoot (words ∅) (familyOcc ∅)
      j observer root left right) :
    ∃ observerOcc : Finset ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ observerRoots : Finset ι → FreeGroup (Fin m),
    ∃ observerLeft observerRight : Finset ι → List (Fin m × Bool),
      observerOcc ∅ = observer ∧ observerRoots ∅ = root ∧
      observerLeft ∅ = left ∧ observerRight ∅ = right ∧
      (∀ T ⊆ S, RankTurnObserverHypotheses m n r E (S \ T) d core coreRoot
        (words T) (familyOcc T) j (observerOcc T) (observerRoots T) (observerLeft T)
            (observerRight T)) ∧
      (∀ T ⊆ S, ∀ i ∈ S \ T, RankTurnOccurrenceTransportHypotheses m n r E i j d
        (words (insert i T)) (observerOcc T) (observerRoots T) core (observerLeft T)
            (observerRight T)
        (observerOcc (insert i T)) (observerRoots (insert i T))
        (observerLeft (insert i T)) (observerRight (insert i T))) := by
  classical
  let Data := Finset ι ×
    (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
    FreeGroup (Fin m) × List (Fin m × Bool) × List (Fin m × Bool)
  let State := {v : Data // v.1 ⊆ S ∧
    RankTurnObserverHypotheses m n r E v.1 d core coreRoot (words (S \ v.1))
      (familyOcc (S \ v.1)) j v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2}
  let active := fun s : State => s.val.1
  let index := fun s : State => S \ active s
  let getOcc := fun s : State => s.val.2.1
  let getRoot := fun s : State => s.val.2.2.1
  let getLeft := fun s : State => s.val.2.2.2.1
  let getRight := fun s : State => s.val.2.2.2.2
  have active_subset (s : State) : active s ⊆ S := s.property.1
  have index_subset (s : State) : index s ⊆ S := Finset.sdiff_subset
  have remaining (s : State) : S \ index s = active s :=
    Finset.sdiff_sdiff_eq_self (active_subset s)
  have valid (s : State) : RankTurnObserverHypotheses m n r E (active s) d core coreRoot
      (words (index s)) (familyOcc (index s)) j (getOcc s) (getRoot s) (getLeft s) (getRight s) :=
    s.property.2
  have family_valid (s : State) : RankTurnFamilyHypotheses m n r E (active s) lengths cores
      coreRoots
      (words (index s)) (familyOcc (index s)) (familyRoots (index s))
      (familyLeft (index s)) (familyRight (index s)) := by
    simpa only [remaining s] using hstage (index s) (index_subset s)
  let Next := fun (i : ι) (s t : State) => active t = (active s).erase i ∧
    RankTurnOccurrenceTransportHypotheses m n r E i j d (words (insert i (index s)))
      (getOcc s) (getRoot s) core (getLeft s) (getRight s)
      (getOcc t) (getRoot t) (getLeft t) (getRight t)
  have hchoose : ∀ i (s : State), ∃ t : State, i ∈ active s → Next i s t := by
    intro i s
    by_cases hi : i ∈ active s
    · have hi' : i ∈ S \ index s := by rwa [remaining s]
      have hf := hface (index s) (index_subset s) i hi'
      obtain ⟨newObserver, newRoot, newLeft, newRight, hnew, ht⟩ :=
        exists_observer_after_family_face m n hm hn hbound r hr hprev hE (family_valid s)
          (by
            intro k hk hk0
            exact hZero (index s) (index_subset s) k (by rw [remaining s]; exact hk)
              (by simpa only [remaining s] using hk0))
          (valid s) hi hf.2.1 (familyOcc (insert i (index s)))
          (familyRoots (insert i (index s))) (familyLeft (insert i (index s)))
          (familyRight (insert i (index s))) (by simpa only [remaining s] using hf.2.2)
      have hidx : S \ (active s).erase i = insert i (index s) :=
        Finset.sdiff_erase (active_subset s hi)
      let t : State := ⟨((active s).erase i, newObserver, newRoot, newLeft, newRight),
        ⟨(Finset.erase_subset i (active s)).trans (active_subset s), by
          simpa only [hidx] using hnew⟩⟩
      exact ⟨t, fun _ => ⟨rfl, ht⟩⟩
    · exact ⟨s, fun hyes => False.elim (hi hyes)⟩
  choose step hstep using hchoose
  have step_index (s : State) (i : ι) (hi : i ∈ active s) :
      index (step i s) = insert i (index s) := by
    change S \ active (step i s) = insert i (S \ active s)
    rw [(hstep i s hi).1, Finset.sdiff_erase (active_subset s hi)]
  have orderedDiamond : ∀ (s : State) i k, i ∈ active s → k ∈ active s → i < k →
      step k (step i s) = step i (step k s) := by
    intro s i k hi hk hik
    have hs₁ := hstep i s hi
    have hs₂ := hstep k s hk
    have hk₁ : k ∈ active (step i s) := by
      rw [hs₁.1]
      exact Finset.mem_erase.mpr ⟨(ne_of_lt hik).symm, hk⟩
    have hi₂ : i ∈ active (step k s) := by
      rw [hs₂.1]
      exact Finset.mem_erase.mpr ⟨ne_of_lt hik, hi⟩
    have hs₁₂ := hstep k (step i s) hk₁
    have hs₂₁ := hstep i (step k s) hi₂
    have hidx₁ := step_index s i hi
    have hidx₂ := step_index s k hk
    have hi' : i ∈ S \ index s := by rwa [remaining s]
    have hk' : k ∈ S \ index s := by rwa [remaining s]
    have hiAfter : i ∈ (S \ index s).erase k :=
      Finset.mem_erase.mpr ⟨ne_of_lt hik, hi'⟩
    have htransportI := (hface (index s) (index_subset s) k hk').2.2 i hiAfter
    have hsubK : insert k (index s) ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨active_subset s hk, index_subset s⟩
    have hiAfter' : i ∈ S \ insert k (index s) := by
      simpa only [Finset.sdiff_insert] using hiAfter
    have hnormI := (hface (index s) (index_subset s) i hi').2.1
    have hnormAfter := (hface (insert k (index s)) hsubK i hiAfter').2.1
    have hdata := passive_two_turn_occurrence_data_eq m n hm hn hbound r hr hprev
      (family_valid s) i k j hi hik
      (fun heq => (valid s).inactive (heq.symm ▸ hi))
      (fun heq => (valid s).inactive (heq.symm ▸ hk))
      (getOcc s) (getRoot s) coreRoot core (getLeft s) (getRight s) d
      (valid s).maximal (valid s).core_decomposition (valid s).core_relator
      (valid s).core_period_length (valid s).core_fractional (valid s).core_long
      (words (insert i (index s))) (words (insert k (index s)))
      (words (insert k (insert i (index s))))
      (getOcc (step i s)) (getOcc (step k s)) (familyOcc (insert k (index s)) i)
      (getOcc (step k (step i s))) (getOcc (step i (step k s)))
      (getRoot (step i s)) (getRoot (step k s)) (familyRoots (insert k (index s)) i)
      (getRoot (step k (step i s))) (getRoot (step i (step k s)))
      (getLeft (step i s)) (getRight (step i s)) (getLeft (step k s)) (getRight (step k s))
      (familyLeft (insert k (index s)) i) (familyRight (insert k (index s)) i)
      (getLeft (step k (step i s))) (getRight (step k (step i s)))
      (getLeft (step i (step k s))) (getRight (step i (step k s)))
      hs₁.2 hs₂.2 htransportI
      (by simpa only [hidx₁] using hs₁₂.2)
      (by simpa only [hidx₂, Finset.insert_comm] using hs₂₁.2)
      hnormI (by simpa only [Finset.insert_comm] using hnormAfter)
    have hactive : active (step k (step i s)) = active (step i (step k s)) := by
      rw [hs₁₂.1, hs₂₁.1, hs₁.1, hs₂.1, Finset.erase_right_comm]
    apply Subtype.ext
    exact Prod.ext hactive (Prod.ext hdata.1
      (Prod.ext hdata.2.1 (Prod.ext hdata.2.2.1 hdata.2.2.2)))
  have diamond : ∀ (s : State) i k, i ∈ active s → k ∈ active s → i ≠ k →
      step k (step i s) = step i (step k s) := by
    intro s i k hi hk hne
    rcases lt_trichotomy i k with hik | hik | hki
    · exact orderedDiamond s i k hi hk hik
    · exact False.elim (hne hik)
    · exact (orderedDiamond s k i hk hi hki).symm
  let start : State := ⟨(S, observer, root, left, right),
    ⟨Finset.Subset.refl S, by simpa only [Finset.sdiff_self] using hO⟩⟩
  obtain ⟨F, hF₀, hremaining, hfaces⟩ := exists_finite_active_action_family step active
    (fun s i hi => (hstep i s hi).1) diamond start
  have family_index (T : Finset ι) (hT : T ⊆ S) : index (F T) = T := by
    change S \ active (F T) = T
    rw [hremaining T hT]
    exact Finset.sdiff_sdiff_eq_self hT
  refine ⟨fun T => getOcc (F T), fun T => getRoot (F T),
    fun T => getLeft (F T), fun T => getRight (F T), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg getOcc hF₀
  · exact congrArg getRoot hF₀
  · exact congrArg getLeft hF₀
  · exact congrArg getRight hF₀
  · intro T hT
    have hv := valid (F T)
    simpa only [hremaining T hT, family_index T hT] using hv
  · intro T hT i hi
    have hi' : i ∈ active (F T) := by rw [hremaining T hT]; exact hi
    have hs := (hstep i (F T) hi').2
    have hf : F (insert i T) = step i (F T) := hfaces T hT i hi
    simpa only [family_index T hT, hf] using hs

end BurnsideX.Proof
