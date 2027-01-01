/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayDegreePattern
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness

/-! Check the graph relabelings and weight data used by the degree transfer identities. -/

@[expose] public section
namespace EN.Certificate.DegreeReuse

/-- The two increasing pairs are recovered from their indices.
All remaining fields are read directly from the serialized key. -/
theorem valid_of_verified {n : Fin 6} (T : LabelledPattern (n.val + 2)) (v : VerifiedReplayKey)
    (h : T.firstMark.1 < T.firstMark.2 ∧ T.secondMark.1 < T.secondMark.2 ∧
      replayLabelFields T = v.key) : T.valid := by
  obtain ⟨⟨⟨m, U⟩, hu⟩, eq⟩ := v.canonical
  have fields := h.2.2.trans eq.symm
  have hn : n = m := Fin.ext (Nat.add_right_cancel (congrArg PatternKey.activeSize fields))
  subst m
  have pair (a b : Stability.IndexedPair (n.val + 2))
      (e : replayMarkNumber a.val = replayMarkNumber b.val) : a.val = b.val :=
    congrArg Subtype.val ((Stability.pairIndex_spec_small n).2 e)
  have hm : T.mask = U.mask := Fin.ext (congrArg PatternKey.mask fields)
  have hp : T.firstMark = U.firstMark :=
    pair ⟨_, h.1⟩ ⟨_, hu.2.2.1⟩ (congrArg PatternKey.firstMark fields)
  have hq : T.secondMark = U.secondMark :=
    pair ⟨_, h.2.1⟩ ⟨_, hu.2.2.2.2.1⟩ (congrArg PatternKey.secondMark fields)
  have hl : T.leaves = U.leaves := by
    have e := congrArg (fun k : PatternKey => k.leaves.toList) fields
    simp only [replayLabelFields, serialize, Pattern.data, Array.toList_ofFn] at e
    exact funext fun i => Fin.ext (congrFun (List.ofFn_injective e) i)
  have he : T = U := by
    cases T
    cases U
    simpa only [LabelledPattern.mk.injEq] using And.intro hm (And.intro hp (And.intro hq hl))
  exact he.symm ▸ hu

/-- Keep the original labelled pattern and obtain its validity from an existing key. -/
def fromVerified (n : Fin 6) (raw : ReplayLabel) (hv : (raw.toLabel n).valid) : Pattern :=
  ⟨⟨n, raw.toLabel n⟩, hv⟩

theorem fromVerified_eq (n : Fin 6) (raw : ReplayLabel) (h : (raw.toLabel n).valid)
    (hmin : ∀ p, (raw.toLabel n).mask ≤ permuteMask (raw.toLabel n).mask p)
    (hv : replayValidAt (raw.toLabel n) = true) :
    fromVerified n raw h = replayPatternAt n raw hmin hv := rfl
end EN.Certificate.DegreeReuse
