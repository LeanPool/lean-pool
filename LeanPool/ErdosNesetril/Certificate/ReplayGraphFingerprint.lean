/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogue
public import LeanPool.ErdosNesetril.Certificate.ReplaySparse
public import Mathlib.Data.List.Chain

/-! A relabelling invariant used to distinguish the proposed graph masks.
The invariant uses degrees and counts of common neighbours. Its ability to
distinguish masks is checked on each concrete list of representatives. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- A sum over finite positions, using lists for kernel reduction. -/
def replayFinSum (a : ℕ) (f : Fin a → ℕ) : ℕ := ((List.finRange a).map f).sum

theorem replayFinSum_eq {a : ℕ} (f : Fin a → ℕ) : replayFinSum a f = ∑ i, f i := by
  simp [replayFinSum, List.finRange, List.map_ofFn, List.sum_ofFn]

theorem replayFinSum_perm {a : ℕ} (p : Equiv.Perm (Fin a)) (f : Fin a → ℕ) :
    replayFinSum a (fun i => f (p i)) = replayFinSum a f := by
  rw [replayFinSum_eq, replayFinSum_eq]
  exact Equiv.sum_comp p f

/-- The number of active neighbours of a position in the mask graph. -/
def maskDegree {n : Fin 6} (m : ActiveMask n) (i : Fin (n.val + 2)) : ℕ :=
  replayFinSum _ fun k => (maskAdj m i k).toNat

/-- The number of active neighbours common to two mask positions. -/
def maskCommonDegree {n : Fin 6} (m : ActiveMask n) (i j : Fin (n.val + 2)) : ℕ :=
  replayFinSum _ fun k => (maskAdj m i k && maskAdj m j k).toNat

/-- The adjacency, degree and common-neighbour data of an active vertex pair. -/
def pairProfile {n : Fin 6} (m : ActiveMask n) (i j : Fin (n.val + 2)) : ℕ :=
  let adjacentCode := if i = j then 0 else 1 + (maskAdj m i j).toNat
  ((adjacentCode * 8 + maskDegree m i) * 8 + maskDegree m j) * 8 + maskCommonDegree m i j

/-- Encode the pair-profile data as an integer contribution to the graph fingerprint. -/
def pairProfileWeight (code : ℕ) : ℕ :=
  ((code + 25213)^3 * (code + 65379)^5) % 2305843009213693951

/-- Sum the weights of the ordered pair profiles. -/
def maskFingerprint {n : Fin 6} (m : ActiveMask n) : ℕ :=
  replayFinSum _ fun i => replayFinSum _ fun j => pairProfileWeight (pairProfile m i j)

theorem maskFingerprint_perm {n : Fin 6} (m : ActiveMask n)
    (p : Equiv.Perm (Fin (n.val + 2))) : maskFingerprint (permuteMask m p) = maskFingerprint m := by
  have hd (i) : maskDegree (permuteMask m p) i = maskDegree m (p.symm i) := by
    simp only [maskDegree, permuteMask_adj]
    exact replayFinSum_perm p.symm (fun k => (maskAdj m (p.symm i) k).toNat)
  have hcd (i j) : maskCommonDegree (permuteMask m p) i j =
      maskCommonDegree m (p.symm i) (p.symm j) := by
    simp only [maskCommonDegree, permuteMask_adj]
    exact replayFinSum_perm p.symm (fun k => (maskAdj m (p.symm i) k && maskAdj m (p.symm j)
      k).toNat)
  have hc (i j) : pairProfile (permuteMask m p) i j = pairProfile m (p.symm i) (p.symm j) := by
    simp [pairProfile, permuteMask_adj, hd, hcd, p.symm.injective.eq_iff]
  unfold maskFingerprint
  simp_rw [hc]
  have hinner (i : Fin (n.val + 2)) :
      replayFinSum _ (fun j => pairProfileWeight (pairProfile m i (p.symm j))) =
        replayFinSum _ (fun j => pairProfileWeight (pairProfile m i j)) :=
    replayFinSum_perm p.symm (fun j => pairProfileWeight (pairProfile m i j))
  simp_rw [hinner]
  exact replayFinSum_perm p.symm (fun i => replayFinSum _ fun j => pairProfileWeight
    (pairProfile m i j))

/-- Check that a list of proposed fingerprint values has no repetitions. -/
def fingerprintDistinct (values : List ℕ) : Bool :=
  decide ((replaySort (fun a b => decide (a ≤ b)) (Nat.log2 values.length + 1) values).IsChain
    (· < ·))

theorem fingerprintDistinct_sound {n : Fin 6} (masks : List (ActiveMask n)) (values : List ℕ)
    (hm : masks.map maskFingerprint = values) (h : fingerprintDistinct values = true) :
    Set.InjOn maskFingerprint {m | m ∈ masks} := by
  unfold fingerprintDistinct at h
  have hn : (replaySort (fun a b => decide (a ≤ b)) (Nat.log2 values.length + 1) values).Nodup :=
    (List.isChain_iff_pairwise.mp (of_decide_eq_true h)).imp ne_of_lt
  have hp := (replaySort_perm _ _ values).nodup_iff.mp hn
  rw [← hm] at hp
  exact List.inj_on_of_nodup_map hp

end EN.Certificate
