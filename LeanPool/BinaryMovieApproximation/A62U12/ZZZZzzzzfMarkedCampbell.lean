/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzeSuspensionShifts

/-! For the actual suspension, the probability of even one crossing in
a time set I whose next complete dwell belongs to E is at most |I|Exp(E).
No independence, renewal hypothesis or cap on crossing counts. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Mixed ordinary-origin law, with Lebesgue offset restricted to interval zero. -/
def mixedOrd (k c hc) := ((mixedRoot k c hc).prod (volume : Measure ℝ)).restrict inside
/-- Origins where boundary `j` lies in the time window and its following duration lies in `E`. -/
def strike (I : Set ℝ) (E : Set ℝ≥0) (j : ℤ) : Set OriginSpace :=
  {p | edge p.1 j-p.2∈I ∧ p.1 j∈E}
theorem strike_meas {I : Set ℝ} {E : Set ℝ≥0} (mI : MeasurableSet I) (mE : MeasurableSet E) (j :
    ℤ) :
    MeasurableSet (strike I E j) :=
  (mI.preimage (((edge_meas j).comp measurable_fst).sub measurable_snd)).inter
    (mE.preimage ((measurable_pi_apply j).comp measurable_fst))
/-- Time points whose reflections lie in the indicated shifted length interval. -/
def tile (I : Set ℝ) (j : ℤ) (s : Lengths) := {t : ℝ | t∈I ∧ edge s (-j)< -t ∧ -t<edge s (-j+1)}
open Classical in
/-- Lebesgue mass of a tile when the interval length at index zero belongs to the mark test, and
zero otherwise. -/
def piece (I : Set ℝ) (E : Set ℝ≥0) (j : ℤ) (s : Lengths) : ℝ≥0∞ :=
  if s 0∈E then volume (tile I j s) else 0
theorem tile_meas {I : Set ℝ} (mI : MeasurableSet I) (j : ℤ) (s : Lengths) : MeasurableSet
    (tile I j s) :=
  mI.inter ((measurableSet_lt measurable_const measurable_id.neg).inter
    (measurableSet_lt measurable_id.neg measurable_const))
theorem piece_meas {I : Set ℝ} {E : Set ℝ≥0} (mI : MeasurableSet I) (mE : MeasurableSet E) (j : ℤ) :
    Measurable (piece I E j) := by
  classical
  unfold piece
  apply Measurable.ite (mE.preimage (show Measurable (fun s :
    Lengths => s 0) from measurable_pi_apply 0)) _ measurable_const
  let D : Set OriginSpace := {p | p.2∈I ∧ edge p.1 (-j)< -p.2 ∧ -p.2<edge p.1 (-j+1)}
  have mD : MeasurableSet D := (mI.preimage measurable_snd).inter
    ((measurableSet_lt ((edge_meas _).comp measurable_fst) measurable_snd.neg).inter
      (measurableSet_lt measurable_snd.neg ((edge_meas _).comp measurable_fst)))
  exact measurable_measure_prodMk_left mD
theorem strike_mass (k c hc) {I : Set ℝ} {E : Set ℝ≥0} (mI : MeasurableSet I) (mE : MeasurableSet E)
    (j : ℤ) :
    mixedOrd k c hc (strike I E j)=∫⁻ s,piece I E j s ∂mixedRoot k c hc := by
  classical
  rw [mixedOrd,Measure.restrict_apply (strike_meas mI mE _),Measure.prod_apply
    ((strike_meas mI mE _).inter inside_meas)]
  conv_rhs => rw [←(tape_invariant k c hc j).map_eq,lintegral_map (piece_meas mI mE _)
    (rootAt_meas _)]
  -- Only the RHS is transported to the Palm origin.
  apply lintegral_congr;intro s
  have e0 : rootAt j s 0=s j := by simp [rootAt]
  by_cases hit : s j∈E
  · rw [piece,ite_eq_left (e0 ▸ hit)]
    let T := tile I j (rootAt j s)
    have mT := tile_meas mI j (rootAt j s)
    have eq : Prod.mk s ⁻¹' (strike I E j ∩ inside)=(fun a => edge s j-a) ⁻¹' T := by
      ext a
      change ((edge s j-a∈I ∧ s j∈E) ∧ 0<a ∧ a<(s 0:ℝ)) ↔ edge s j-a∈I ∧ _ ∧ _
      dsimp only [T,tile];rw [edge_rootAt,edge_rootAt]
      rw [show -j+j=0 by ring,show -j+1+j=1 by ring,edge_zero]
      have one : edge s 1=(s 0:ℝ) := by simpa [edge_zero] using edge_next s 0
      rw [one];
      simp only [hit,and_true];
      constructor <;> rintro ⟨hh,l,r⟩ <;> exact ⟨hh,by linarith,by linarith⟩
    rw [eq];exact (Measure.measurePreserving_sub_left volume
        (edge s j)).measure_preimage mT.nullMeasurableSet
  · rw [piece,ite_eq_right (by rwa [e0])]
    have eq : Prod.mk s ⁻¹' (strike I E j ∩ inside)=∅ := by
      ext a;change ((_ ∧ s j∈E) ∧ _) ↔ False;simp [hit]
    simp [eq]
theorem tile_sum (I : Set ℝ) (mI : MeasurableSet I) (s : Lengths) :
    (∑' j : ℤ,volume (tile I j s))≤volume I := by
  have mono : Monotone (edge s) := monotone_int_of_le_succ (fun n
    => by rw [edge_next];exact le_add_of_nonneg_right (s n).val_nonneg)
  have dis : Pairwise (fun i j => Disjoint (tile I i s) (tile I j s)) := by
    intro i j ne;apply disjoint_left.mpr;intro t hi hj
    obtain l|r := lt_or_gt_of_ne ne
    · have e := mono (show -j+1≤ -i by omega);linarith [hi.2.1,hj.2.2]
    · have e := mono (show -i+1≤ -j by omega);linarith [hj.2.1,hi.2.2]
  rw [←measure_iUnion dis (fun j => tile_meas mI j s)]
  exact measure_mono (iUnion_subset (fun _ _ h => h.1))
theorem marked_crossing_bound (k c hc) {I : Set ℝ} {E : Set ℝ≥0} (mI : MeasurableSet I) (mE :
    MeasurableSet E) :
    mixedOrd k c hc (⋃ j : ℤ,strike I E j)≤volume I*expLaw E := by
  classical
  apply (measure_iUnion_le _).trans
  simp_rw [strike_mass k c hc mI mE]
  rw [←lintegral_tsum (fun j => (piece_meas mI mE j).aemeasurable)]
  have low (s : Lengths) : (∑' j,piece I E j s)≤({v :
    Lengths | v 0∈E}).indicator (fun _ => volume I) s := by
    by_cases h : s 0∈E
    · simpa [piece,h] using tile_sum I mI s
    · simp [piece,h]
  refine (lintegral_mono low).trans_eq ?_
  have ms : MeasurableSet {s : Lengths | s 0∈E} := mE.preimage (measurable_pi_apply 0)
  rw [lintegral_indicator ms,setLIntegral_const,root_marginal _ _ _ mE]
end A62U12.Ideal
