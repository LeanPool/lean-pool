/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilyStep
public import LeanPool.BurnsideX.Proof.Turns.FamilyDiamond
public import LeanPool.BurnsideX.ART.Turns.FiniteAction

/-! # Constructing the coherent family of all finite subsets of turns -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every valid marked family admits coherent words and occurrence data for
all processed subsets. Every one-label face is the actual designated turn.
The proof chooses witnesses only after establishing step existence and the
complete two-step diamond; no coherence law is postulated. -/
theorem exists_coherent_rank_turn_family {ι : Type*} [LinearOrder ι]
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ s, s ≤ r - 1 → RankCoreHypotheses m n s triangles)
    {E : ι → ι → Prop} [DecidableRel E] {S : Finset ι} {lengths : ι → ℕ}
    {cores : ι → List (Fin m × Bool)} {coreRoots : ι → FreeGroup (Fin m)}
    {A : FreeGroup (Fin m)}
    {occ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : ι → FreeGroup (Fin m)} {leftCaps rightCaps : ι → List (Fin m × Bool)}
    (h : RankTurnFamilyHypotheses m n r E S lengths cores coreRoots A occ roots leftCaps
        rightCaps) :
    ∃ words : Finset ι → FreeGroup (Fin m),
    ∃ familyOcc : Finset ι → ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ familyRoots : Finset ι → ι → FreeGroup (Fin m),
    ∃ familyLeft familyRight : Finset ι → ι → List (Fin m × Bool),
      words ∅ = A ∧ familyOcc ∅ = occ ∧ familyRoots ∅ = roots ∧
      familyLeft ∅ = leftCaps ∧ familyRight ∅ = rightCaps ∧
      (∀ T ⊆ S, RankTurnFamilyHypotheses m n r E (S \ T) lengths cores coreRoots
        (words T) (familyOcc T) (familyRoots T) (familyLeft T) (familyRight T)) ∧
      (∀ T ⊆ S, ∀ i ∈ S \ T, IsRankTurn n r (words T) (words (insert i T)) ∧
        words (insert i T) = rankCanonicalForm n (r - 1)
          (FreeGroup.mk (familyOcc T i).1 * (familyRoots T i ^ n)⁻¹ *
            FreeGroup.mk (familyOcc T i).2.1 * FreeGroup.mk (familyOcc T i).2.2) ∧
        ∀ j ∈ (S \ T).erase i, RankTurnOccurrenceTransportHypotheses m n r E i j (lengths j)
          (words (insert i T)) (familyOcc T j) (familyRoots T j) (cores j) (familyLeft T j)
              (familyRight T j)
          (familyOcc (insert i T) j) (familyRoots (insert i T) j) (familyLeft (insert i T) j)
              (familyRight (insert i T) j)) := by
  classical
  let Data := Finset ι × FreeGroup (Fin m) ×
    (ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
    (ι → FreeGroup (Fin m)) × (ι → List (Fin m × Bool)) × (ι → List (Fin m × Bool))
  let State := {v : Data // RankTurnFamilyHypotheses m n r E v.1 lengths cores coreRoots
    v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2}
  let active : State → Finset ι := fun s => s.val.1
  let word : State → FreeGroup (Fin m) := fun s => s.val.2.1
  let getOcc := fun s : State => s.val.2.2.1
  let getRoots := fun s : State => s.val.2.2.2.1
  let getLeft := fun s : State => s.val.2.2.2.2.1
  let getRight := fun s : State => s.val.2.2.2.2.2
  have valid (s : State) : RankTurnFamilyHypotheses m n r E (active s) lengths cores coreRoots
      (word s) (getOcc s) (getRoots s) (getLeft s) (getRight s) := s.property
  let Next := fun (i : ι) (s t : State) => active t = (active s).erase i ∧
    IsRankTurn n r (word s) (word t) ∧
    word t = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (getOcc s i).1 * (getRoots s i ^ n)⁻¹ * FreeGroup.mk (getOcc s i).2.1 *
          FreeGroup.mk (getOcc s i).2.2) ∧
    ∀ j ∈ (active s).erase i, RankTurnOccurrenceTransportHypotheses m n r E i j (lengths j) (word t)
      (getOcc s j) (getRoots s j) (cores j) (getLeft s j) (getRight s j)
      (getOcc t j) (getRoots t j) (getLeft t j) (getRight t j)
  have hchoose : ∀ i (s : State), ∃ t : State, i ∈ active s → Next i s t := by
    intro i s
    by_cases hi : i ∈ active s
    · obtain ⟨B, newOcc, newRoots, newLeft, newRight, hturn, hnorm, hnew, ht⟩ :=
        exists_rank_turn_family_step m n hm hn hbound r hr hprev (valid s) i hi
      let t : State := ⟨((active s).erase i, B, newOcc, newRoots, newLeft, newRight), hnew⟩
      exact ⟨t, fun _ => ⟨rfl, hturn, hnorm, ht⟩⟩
    · exact ⟨s, fun hyes => False.elim (hi hyes)⟩
  choose step hstep using hchoose
  have orderedDiamond : ∀ (s : State) i j, i ∈ active s → j ∈ active s → i < j →
      step j (step i s) = step i (step j s) := by
    intro s i j hi hj hij
    have hs₁ := hstep i s hi
    have hs₂ := hstep j s hj
    have hj₁ : j ∈ active (step i s) := by
      rw [hs₁.1]
      exact Finset.mem_erase.mpr ⟨(ne_of_lt hij).symm, hj⟩
    have hi₂ : i ∈ active (step j s) := by
      rw [hs₂.1]
      exact Finset.mem_erase.mpr ⟨ne_of_lt hij, hi⟩
    have hs₁₂ := hstep j (step i s) hj₁
    have hs₂₁ := hstep i (step j s) hi₂
    have ha₁₂ : active (step j (step i s)) = ((active s).erase i).erase j :=
      hs₁₂.1.trans (congrArg (fun T => T.erase j) hs₁.1)
    have ha₂₁ : active (step i (step j s)) = ((active s).erase j).erase i :=
      hs₂₁.1.trans (congrArg (fun T => T.erase i) hs₂.1)
    have hv₁₂ := valid (step j (step i s))
    have hv₂₁ := valid (step i (step j s))
    rw [ha₁₂] at hv₁₂
    rw [ha₂₁] at hv₂₁
    have hdata := rank_turn_family_two_step_diamond m n hm hn hbound r hr hprev (valid s) i j hi
        hj hij
      (word (step i s)) (word (step j s)) (word (step j (step i s))) (word (step i (step j s)))
          hv₁₂ hv₂₁
      hs₁.2.2.2 hs₂.2.2.2
      (by simpa only [hs₁.1] using hs₁₂.2.2.2) (by simpa only [hs₂.1] using hs₂₁.2.2.2)
      hs₁.2.2.1 hs₂.2.2.1 hs₁₂.2.2.1 hs₂₁.2.2.1
    have hactive : active (step j (step i s)) = active (step i (step j s)) :=
      ha₁₂.trans (Finset.erase_right_comm.trans ha₂₁.symm)
    apply Subtype.ext
    exact Prod.ext hactive (Prod.ext hdata.1 (Prod.ext hdata.2.1
      (Prod.ext hdata.2.2.1 (Prod.ext hdata.2.2.2.1 hdata.2.2.2.2))))
  have diamond : ∀ (s : State) i j, i ∈ active s → j ∈ active s → i ≠ j →
      step j (step i s) = step i (step j s) := by
    intro s i j hi hj hne
    rcases lt_trichotomy i j with hij | hij | hji
    · exact orderedDiamond s i j hi hj hij
    · exact False.elim (hne hij)
    · exact (orderedDiamond s j i hj hi hji).symm
  let start : State := ⟨(S, A, occ, roots, leftCaps, rightCaps), h⟩
  obtain ⟨F, hF₀, hremaining, hface⟩ := exists_finite_active_action_family step active
    (fun s i hi => (hstep i s hi).1) diamond start
  refine ⟨fun T => word (F T), fun T => getOcc (F T), fun T => getRoots (F T),
    fun T => getLeft (F T), fun T => getRight (F T), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg word hF₀
  · exact congrArg getOcc hF₀
  · exact congrArg getRoots hF₀
  · exact congrArg getLeft hF₀
  · exact congrArg getRight hF₀
  · intro T hT
    have hrem : active (F T) = S \ T := hremaining T hT
    have hv := valid (F T)
    rwa [hrem] at hv
  · intro T hT i hi
    have hrem : active (F T) = S \ T := hremaining T hT
    have hi' : i ∈ active (F T) := by rwa [hrem]
    have hs := hstep i (F T) hi'
    have hf : F (insert i T) = step i (F T) := hface T hT i hi
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hf] using hs.2.1
    · simpa only [hf] using hs.2.2.1
    · simpa only [hf, hrem] using hs.2.2.2

end BurnsideX.Proof
