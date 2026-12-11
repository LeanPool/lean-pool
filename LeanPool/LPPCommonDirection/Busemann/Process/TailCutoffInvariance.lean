/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.PassageDifferenceOnTail
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Data.EReal.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Map

/-!
# Independence of the reachable cutoff

Changing the first index of a reachable tail leaves both passage-difference limits unchanged.
This justifies the tail restrictions in Theorem 3.4 of arXiv:1510.00860v2.
-/

@[expose] public section

open Filter LPPDifferentiability
open scoped Topology

namespace LPP.Busemann

/-- Two reachable cutoffs give the same lower and upper limits of the actual
passage difference (an omitted cutoff detail in arXiv:1510.00860v2, Theorem 3.4). -/
theorem passageDifferenceOnTail_liminf_limsup_eq
    (ω : Environment) (x : Lattice) (i : Fin 2) (v : ℕ → ℕ × ℕ)
    (N M : ℕ)
    (hreachN : ∀ n : ℕ, N ≤ n →
      x ≤ latticeEndpoint (v n) ∧
        x + finiteEdgeStep i ≤ latticeEndpoint (v n))
    (hreachM : ∀ n : ℕ, M ≤ n →
      x ≤ latticeEndpoint (v n) ∧
        x + finiteEdgeStep i ≤ latticeEndpoint (v n)) :
    liminf (fun n : {k : ℕ // N ≤ k} =>
        (passageDifferenceOnTail ω x i v N hreachN n : EReal)) atTop =
      liminf (fun n : {k : ℕ // M ≤ k} =>
        (passageDifferenceOnTail ω x i v M hreachM n : EReal)) atTop ∧
    limsup (fun n : {k : ℕ // N ≤ k} =>
        (passageDifferenceOnTail ω x i v N hreachN n : EReal)) atTop =
      limsup (fun n : {k : ℕ // M ≤ k} =>
        (passageDifferenceOnTail ω x i v M hreachM n : EReal)) atTop := by
  let K : ℕ := max N M
  have hreachK : ∀ n : ℕ, K ≤ n →
      x ≤ latticeEndpoint (v n) ∧
        x + finiteEdgeStep i ≤ latticeEndpoint (v n) := by
    intro n hn
    exact hreachN n ((le_max_left N M).trans hn)
  let cN : {k : ℕ // K ≤ k} → {k : ℕ // N ≤ k} :=
    fun k => ⟨k.val, (le_max_left N M).trans k.property⟩
  let cM : {k : ℕ // K ≤ k} → {k : ℕ // M ≤ k} :=
    fun k => ⟨k.val, (le_max_right N M).trans k.property⟩
  -- Both restrictions are cofinal: their absolute index image is atTop.
  have hcN : map cN (atTop : Filter {k : ℕ // K ≤ k}) = atTop := by
    apply (Filter.map_injective (m := (Subtype.val : {k : ℕ // N ≤ k} → ℕ))
      Subtype.val_injective)
    calc
      map (Subtype.val : {k : ℕ // N ≤ k} → ℕ)
          (map cN (atTop : Filter {k : ℕ // K ≤ k})) =
          map (Subtype.val : {k : ℕ // K ≤ k} → ℕ) atTop := by
            rw [Filter.map_map]
            rfl
      _ = atTop := map_val_Ici_atTop K
      _ = map (Subtype.val : {k : ℕ // N ≤ k} → ℕ) atTop :=
        (map_val_Ici_atTop N).symm
  have hcM : map cM (atTop : Filter {k : ℕ // K ≤ k}) = atTop := by
    apply (Filter.map_injective (m := (Subtype.val : {k : ℕ // M ≤ k} → ℕ))
      Subtype.val_injective)
    calc
      map (Subtype.val : {k : ℕ // M ≤ k} → ℕ)
          (map cM (atTop : Filter {k : ℕ // K ≤ k})) =
          map (Subtype.val : {k : ℕ // K ≤ k} → ℕ) atTop := by
            rw [Filter.map_map]
            rfl
      _ = atTop := map_val_Ici_atTop K
      _ = map (Subtype.val : {k : ℕ // M ≤ k} → ℕ) atTop :=
        (map_val_Ici_atTop M).symm
  let fN : {k : ℕ // N ≤ k} → EReal := fun k =>
    (passageDifferenceOnTail ω x i v N hreachN k : EReal)
  let fM : {k : ℕ // M ≤ k} → EReal := fun k =>
    (passageDifferenceOnTail ω x i v M hreachM k : EReal)
  let fK : {k : ℕ // K ≤ k} → EReal := fun k =>
    (passageDifferenceOnTail ω x i v K hreachK k : EReal)
  -- Ordered passages use the same endpoints; only irrelevant reach proofs differ.
  have hpointN (k : {j : ℕ // K ≤ j}) : fN (cN k) = fK k := by
    rfl
  have hpointM (k : {j : ℕ // K ≤ j}) : fM (cM k) = fK k := by
    rfl
  have hmapN : map fN atTop = map fK atTop := by
    calc
      map fN atTop = map fN (map cN atTop) := by rw [hcN]
      _ = map (fN ∘ cN) atTop := Filter.map_map
      _ = map fK atTop := congrArg (fun f => map f atTop) (funext hpointN)
  have hmapM : map fM atTop = map fK atTop := by
    calc
      map fM atTop = map fM (map cM atTop) := by rw [hcM]
      _ = map (fM ∘ cM) atTop := Filter.map_map
      _ = map fK atTop := congrArg (fun f => map f atTop) (funext hpointM)
  change limsInf (map fN atTop) = limsInf (map fM atTop) ∧
    limsSup (map fN atTop) = limsSup (map fM atTop)
  constructor <;> rw [hmapN, hmapM]

end LPP.Busemann
