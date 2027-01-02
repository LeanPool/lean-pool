/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.T.Score.Joint

/-!
# Ends of scale ray
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open Filter Topology

namespace Cool

open scoped Classical in
/-- End of scale ray. -/
inductive Side
  | near | far

namespace Side

open scoped Classical in
/-- Corresponding filter. -/
def filter : Side → Filter ℝ
  | near => 𝓝[>] 0
  | far => atTop

open scoped Classical in
instance (s : Side) : s.filter.NeBot := by cases s <;> unfold filter <;> infer_instance
open scoped Classical in
instance (s : Side) : s.filter.IsCountablyGenerated := by
  cases s <;> unfold filter <;> infer_instance

open scoped Classical in
lemma pos (s : Side) : ∀ᶠ r in s.filter, 0 < r := by
  cases s
  · exact self_mem_nhdsWithin
  · exact eventually_gt_atTop 0

open scoped Classical in
lemma mul (s : Side) {a : ℝ} (ha : 0 < a) : Tendsto (· * a) s.filter s.filter := by
  cases s
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, near.pos.mono (fun r h => mul_pos h ha)⟩
    simpa using! ((continuous_id.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi _))).mul_const a
  · exact tendsto_id.atTop_mul_const ha

open scoped Classical in
/-- Endpoint value for monotone function. -/
def bound (s : Side) (f : ℝ → ℝ) : ℝ :=
  match s with
  | near => sInf (f '' Set.Ioi 0)
  | far => sSup (f '' Set.Ioi 0)

open scoped Classical in
lemma limit (s : Side) {f : ℝ → ℝ} (hm : MonotoneOn f (Set.Ioi 0))
    (hl : BddBelow (f '' Set.Ioi 0)) (hu : BddAbove (f '' Set.Ioi 0)) :
    Tendsto f s.filter (𝓝 (s.bound f)) := by
  cases s
  · exact hm.tendsto_nhdsGT hl
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨_, ⟨r, hr, rfl⟩, h⟩ := (lt_csSup_iff hu (Set.nonempty_Ioi.image _)).mp ha
    exact (eventually_ge_atTop r).mono (fun t ht => h.trans_le (hm hr (lt_of_lt_of_le hr ht) ht))
  · exact far.pos.mono (fun r hr => (le_csSup hu ⟨r, hr, rfl⟩).trans_lt ha)

end Side
end Cool

end OAI.NumberTheory.HeckeWeil.T
