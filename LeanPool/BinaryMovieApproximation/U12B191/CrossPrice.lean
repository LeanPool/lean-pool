/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B191.PhysicalCross

/-! The original intervening physical cross-edge price on the
actual indexed central Palm sample, not a conditional visit model. -/

@[expose] public section
namespace U12B191
open A62U12.Ideal A62U12.Path U12B172 U12B176 U12B179 U12B182 U12B164 U12B167 MeasureTheory
  Set Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Sum the affinity-weighted sampled edge marks at the two crossings of an intervening phase
pair. -/
def interveningPair (C : Rival X) (P : Measure (RegularPath X)) (d : X → Bool) (central i : ℕ) :
    ℝ :=
  (∑ x : Inside d,∑ e : Inside (opp d),
    (sampledMark P d central (rerootEvent (toCentral d i)
      (edgeAtZero x e))).toReal*affinityQ C x e)+
  (∑ x : Inside (opp d),∑ e : Inside d,
    (sampledMark P d central (rerootEvent (walk d true (i+1))
      (edgeAtZero x e))).toReal*affinityQ C x e)

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
theorem actual_cross_pair (seed : X) (d : X → Bool) (central i : ℕ) :
    interveningPair C P d central i=U12B161.crossingEntropy C d := by
  unfold interveningPair
  have fluxR (x e : X) : (ENNReal.ofReal (flux C x e)).toReal=flux C x e :=
    ENNReal.toReal_ofReal (mul_nonneg (C.positive _).le (C.nonneg ..))
  simp_rw [sampled_odd_edge C P law seed d central i,sampled_even_edge C P law seed d central
    (i+1),fluxR]
  change (∑ x : Inside d,∑ e : Inside (opp d),term C x e)+
    (∑ x : Inside (opp d),∑ e : Inside d,term C x e)=_
  rw [cross_entropy_paired,Finset.sum_comm (f:=fun (x : Inside (opp d)) (e : Inside d)=>term C x e)]
  simp only [Finset.sum_add_distrib]
  ring

include law in
theorem actual_B167_cross_price (seed : X) (d : X → Bool) (central i : ℕ) :
    interveningPair C P d central i=stageCross C d (2*i)+stageCross C d (2*i+1) := by
  rw [actual_cross_pair C P law seed d central i,counted_cross_pair]

include law in
/-- Exact original paired cross entropy on the indexed physical
intervening A→B and B→A crossings, leaving the terminal A→B exit
for the separate boundary correction. -/
theorem actual_intervening_subtotal (seed : X) (d : X → Bool) (k : ℕ) :
    (∑ i∈Finset.range (2*k-1),interveningPair C P d (k-1) i)=
      ((2*k-1:ℕ):ℝ)*U12B161.crossingEntropy C d := by
  simp_rw [actual_cross_pair C P law seed d (k-1)]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end
end U12B191
