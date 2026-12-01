/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryConstructionIngredients
public import LeanPool.BurnsideX.Proof.Semicanonical.RelatorHalfComparison
import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # The auxiliary group and its evaluation on bounded words

The carrier, group and class map in the existence theorem must be constructed
from the paper's bounded-turn classes. In particular, its group laws are Higher
proof obligations. No sorried Group instance is registered or used to supply
those laws. The model is a proof interface whose mathematical data are parameters.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A group realization of the auxiliary classes that respects their word representatives. -/
structure RankAuxiliaryGroupModelHypotheses (m n s : ℕ) (G : Type) [Group G]
    (classOf : {A : FreeGroup (Fin m) // A ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A} → G)
    (generators : Fin m → G) : Prop where
  class_eq_iff : ∀ A B, classOf A = classOf B ↔
    IsSemicanonicalTurnEquivalent n s A.val B.val
  collects : ∀ A, ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A.val →
    FreeGroup.lift generators A.val = classOf A
  collects_prefixes : ∀ (C : FreeGroup (Fin m))
    (hC : rankCanonicalForm n (s - 1) C ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (rankCanonicalForm n (s - 1) C)),
    (∀ j, j ≤ C.toWord.length → ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46)
      (rankCanonicalForm n (s - 1) (FreeGroup.mk (C.toWord.take j)))) →
    FreeGroup.lift generators C = classOf ⟨rankCanonicalForm n (s - 1) C, hC⟩
  classes_surjective : Function.Surjective classOf

/-- Higher: construct the paper's class multiplication, prove its independent
unit, inverse, well-definedness and associativity laws, then its collection
map on the λ band. Larger carrier inputs must first be refined to that band;
collection on all κ inputs is not assumed before the relator kernel proof.
Group existence here is substantive, not a deferred instance law. -/
theorem exists_rank_auxiliary_group_model_succ (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles) :
    ∃ G : Type, ∃ inst : Group G, letI := inst;
      ∃ classOf : {A : FreeGroup (Fin m) // A ∈ canonicalWords n ((r + 1) - 1) ∧
        ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) A} → G,
      ∃ generators : Fin m → G,
        RankAuxiliaryGroupModelHypotheses m n (r + 1) G classOf generators := by
  have hprevCore : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i (by omega)).toRankCoreHypotheses
  have hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n ((r + 1) - 1) ∧
      ¬HasLargeRankPower (m := m) n (r + 1) ((n : ℚ) / 2 + 46) 1 :=
    ⟨one_mem_canonicalWords_of_core (hprevCore r (by omega)),
      not_hasLargeRankPower_one n (r + 1) _
        (auxiliary_half_add_nonneg n 46)⟩
  have laws := rank_auxiliary_operation_laws_succ m n hm hn hbound (r + 1) (by omega)
    triangles (fun i hi => hprev i (by omega)) hOne
  let : Group (RankAuxiliaryClass m n (r + 1)) := rankAuxiliaryGroup n (r + 1) hOne laws
  obtain ⟨generators, hcollect, hprefix⟩ := exists_rank_auxiliary_collection_succ
    m n hm hn hbound (r + 1) (by omega) triangles (fun i hi => hprev i (by omega)) hOne laws
  have heq := equivalence_semicanonical_turns_on_subtype m n hm hn hbound
    (r + 1) (Nat.succ_pos r) hprevCore ((n : ℚ) / 2 + 46) (auxiliary_half_add_le (Nat.le_add_right
        46 31))
  refine ⟨RankAuxiliaryClass m n (r + 1), rankAuxiliaryGroup n (r + 1) hOne laws,
    rankAuxiliaryClassOf n (r + 1), generators, ?_⟩
  exact ⟨rankAuxiliaryClassOf_eq_iff n (r + 1) heq, hcollect, hprefix,
    rankAuxiliaryClassOf_surjective n (r + 1)⟩

/-- Higher: the relator-half computation in the actual auxiliary model.
Earlier relators and current relators have separate half-word arguments;
the raw halves are evaluated by `collects_prefixes` with their proved prefix
bounds, not by assuming a homomorphism preserves old normalization on every
word. No current-rank quotient classification is assumed. -/
theorem rank_auxiliary_model_relators_vanish_succ (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (G : Type) [Group G]
    (classOf : {A : FreeGroup (Fin m) // A ∈ canonicalWords n ((r + 1) - 1) ∧
      ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) A} → G)
    (generators : Fin m → G)
    (hmodel : RankAuxiliaryGroupModelHypotheses m n (r + 1) G classOf generators) :
    ∀ i, i ≤ r + 1 → ∀ R ∈ relators n i, FreeGroup.lift generators R = 1 := by
  intro i hi R hR
  by_cases hne : R = 1
  · rw [hne, map_one]
  have hprevCore : ∀ j, j ≤ (r + 1) - 1 → RankCoreHypotheses m n j triangles :=
    fun j hj => (hprev j (by omega)).toRankCoreHypotheses
  obtain ⟨U, V, hUV, hP, hQ, hprefixU, hprefixV, hclass⟩ :=
    exists_rank_relator_half_comparison m n hm hn hbound (r + 1) (by omega)
      triangles (fun j hj => hprev j (by omega)) i hi R hR hne
  let P : {X : FreeGroup (Fin m) // X ∈ canonicalWords n ((r + 1) - 1) ∧
      ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) X} :=
    ⟨rankCanonicalForm n r U, hP.1, fun h => hP.2 (h.mono_threshold (auxiliary_half_add_le le_rfl))⟩
  let Q : {X : FreeGroup (Fin m) // X ∈ canonicalWords n ((r + 1) - 1) ∧
      ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) X} :=
    ⟨rankCanonicalForm n r V, hQ.1, fun h => hQ.2 (h.mono_threshold (auxiliary_half_add_le le_rfl))⟩
  have hQinv : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) Q.val⁻¹ := by
    intro h
    have hback := h.inv_of_core n (r + 1) (by omega) (by omega) hprevCore
    exact hQ.2 (by simpa only [inv_inv, Q, Nat.add_sub_cancel] using hback)
  let Qinv : {X : FreeGroup (Fin m) // X ∈ canonicalWords n ((r + 1) - 1) ∧
      ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) X} :=
    ⟨Q.val⁻¹, canonicalWords_inv (hprevCore r (by omega)) Q.val hQ.1,
      fun h => hQinv (h.mono_threshold (auxiliary_half_add_le le_rfl))⟩
  have hPQ : classOf P = classOf Qinv := (hmodel.class_eq_iff P Qinv).mpr hclass
  have hU := hmodel.collects_prefixes U P.property hprefixU
  have hV := hmodel.collects_prefixes V Q.property hprefixV
  calc
    FreeGroup.lift generators R = FreeGroup.lift generators U * FreeGroup.lift generators V :=
      by rw [hUV, map_mul]
    _ = classOf P * classOf Q := congrArg₂ (· * ·) hU hV
    _ = classOf Qinv * classOf Q := congrArg (fun x => x * classOf Q) hPQ
    _ = (FreeGroup.lift generators Q.val)⁻¹ * FreeGroup.lift generators Q.val := by
      rw [← hmodel.collects Qinv hQinv, ← hmodel.collects Q hQ.2, map_inv]
    _ = 1 := inv_mul_cancel _

end BurnsideX.Proof
