/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Combine
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Compact

/-!
# Repairs on a fixed grain

Previous compactness method unavailable with sparse probes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Legal families of subobjects of `V` indexed by real thresholds. -/
abbrev Arrays (V : C.Obj) := {u : ℝˢ → V.Sub // Legal u}

/-- The flag spanned on the grain `s` by the subobjects `u` at its points, with the lowest point
forced to `⊤`. -/
def repair (s : Grain G) (u : Arrays V) : V.Flag :=
  span s.weight (fun i => if s.weight i = s.lo then ⊤ else u.val (s.weight i))
    Grain.weight_mod (by
      rw [← top_le_iff]
      obtain ⟨i,e⟩ := Grain.exists_weight_eq s.lo_mem
      exact le_trans (by rw [ite_eq_left e]) (Sub.le_join _ i))

@[legal] theorem legal_repair : Legal (@repair G κ C) := by unfold repair; legal

theorem repair_on (s : Grain G) (u : Arrays V) : (repair s u).On s := by
  unfold repair
  exact span_on Grain.weight_mem

theorem On.repair {s : Grain G} {X : V.Flag} (hx : X.On s) :
    repair s ⟨X.cut,X.legal⟩ = X := by
  unfold Flag.repair
  apply le_antisymm
  · rw [span_le]; intro i
    split
    · rw [hx.low (le_of_eq ‹_›)]
    · exact le_rfl
  · apply hx.le_of
    intro t e
    apply (show ∀ {a b : V.Sub}, (∀ p, b ≤ p → a ≤ p) → a ≤ b from fun h => h _ le_rfl)
    intro p h
    rw [cut_span_le] at h
    obtain ⟨i,rfl⟩ := Grain.exists_weight_eq e
    refine le_trans ?_ (h i le_rfl)
    split
    · exact le_top
    · exact le_rfl

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
