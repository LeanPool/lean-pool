/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B220.SelectedChart

/-! The original separate Palm-null side selectors and selected
bin boundary imply the precise joint frontier null premise of CP53. -/

@[expose] public section
namespace U12B220
open Set Filter MeasureTheory U12B206 U12B209 U12B216
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
theorem gate_frontier_cover {k : ℕ} (hk : 0 < k) (G : Set (Fin (2 * k - 1) → ℝ)) (D : Set ℝ) :
    frontier (symmetricBinGate hk G D) ⊆
      (leftRead k ⁻¹' frontier G) ∪ (rightRead k ⁻¹' frontier G) ∪ symmetricBinGate hk G (frontier
        D) := by
  let L := leftRead k
  let R := rightRead k
  let T := centerRead hk
  have l : Continuous L := continuous_pi (fun _=>continuous_apply _)
  have r : Continuous R := continuous_pi (fun _=>continuous_apply _)
  have t : Continuous T := continuous_apply _
  let A := L ⁻¹' G
  let B := R ⁻¹' G
  let C := T ⁻¹' D
  have E : symmetricBinGate hk G D=(A∩B)∩C := by
    ext v
    simp [symmetricBinGate,A,B,C,L,R,T,and_assoc]
  rw [E]
  change frontier ((A∩B)∩C)⊆(L ⁻¹' frontier G)∪(R ⁻¹' frontier G)∪_
  intro v hv
  have hvT := frontier_inter_subset (A∩B) C hv
  rcases hvT with ⟨hs,_⟩|⟨hs,ht⟩
  · have hs' := frontier_inter_subset A B hs
    rcases hs' with ⟨ha,_⟩|⟨_,hb⟩
    · exact Or.inl (Or.inl (l.frontier_preimage_subset G ha))
    · exact Or.inl (Or.inr (r.frontier_preimage_subset G hb))
  · have ac := l.closure_preimage_subset G (closure_mono inter_subset_left hs)
    have bc := r.closure_preimage_subset G (closure_mono inter_subset_right hs)
    by_cases x : L v∈frontier G
    · exact Or.inl (Or.inl x)
    by_cases y : R v∈frontier G
    · exact Or.inl (Or.inr y)
    have ac' : L v∈G := interior_subset (by
      change L v∉closure G\interior G at x
      exact of_not_not (fun no=>x ⟨ac,no⟩))
    have bc' : R v∈G := interior_subset (by
      change R v∉closure G\interior G at y
      exact of_not_not (fun no=>y ⟨bc,no⟩))
    exact Or.inr ⟨ac',bc',t.frontier_preimage_subset D ht⟩

open scoped Classical in
theorem whole_mark_cover (f : Film) (l r : ℕ) {H A B C : Set (Fin (l + r) → ℝ)}
    (cover : H ⊆ A ∪ B ∪ C) :
    fullNativeMarks l r H f≤fullNativeMarks l r A f+fullNativeMarks l r B f+fullNativeMarks
        l r C f := by
  apply le_of_tendsto_of_tendsto (physical_exhaustion l r H f)
    (((physical_exhaustion l r A f).add (physical_exhaustion l r B f)).add
      (physical_exhaustion l r C f))
  refine Eventually.of_forall (fun m=>?_ )
  simp only [nativeMarks,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let v := blockDurations (physicalBlock (boxLo m) (boxHi m) l r i f)
  change (if v∈H then (1:ℝ) else 0)≤
    ((if v∈A then 1 else 0)+(if v∈B then 1 else 0)+(if v∈C then 1 else 0))
  have W : v∈H→v∈A∨v∈B∨v∈C := fun h=>by
    rcases cover h with (a|b)|c
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr c)
  by_cases q : v∈H <;> by_cases a : v∈A <;> by_cases b : v∈B <;> by_cases c : v∈C <;>
    simp_all
  norm_num

open scoped Classical in
theorem original_boundary_gives_joint (V : Measure Film) (fin : Integrable trueCount V)
    {k : ℕ} (hk : 0 < k) {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) {D : Set ℝ}
    (left : wholeMean V (2 * k - 1) (2 * k) (leftRead k ⁻¹' frontier G) = 0)
    (right : wholeMean V (2 * k - 1) (2 * k) (rightRead k ⁻¹' frontier G) = 0)
    (bin : wholeMean V (2 * k - 1) (2 * k) (symmetricBinGate hk G (frontier D)) = 0) :
    wholeMean V (2*k-1) (2*k) (frontier (symmetricBinGate hk G D))=0 := by
  let A := leftRead k ⁻¹' frontier G
  let B := rightRead k ⁻¹' frontier G
  let C := symmetricBinGate hk G (frontier D)
  let H := frontier (symmetricBinGate hk G D)
  have mA : MeasurableSet A := (Measurable.of_eval (fun _=>measurable_pi_apply _)
    : Measurable (leftRead k)) isClosed_frontier.measurableSet
  have mB : MeasurableSet B := (Measurable.of_eval (fun _=>measurable_pi_apply _)
    : Measurable (rightRead k)) isClosed_frontier.measurableSet
  have mC : MeasurableSet C := symmetricBinGate_measurable hk mG isClosed_frontier.measurableSet
  have mH : MeasurableSet H := isClosed_frontier.measurableSet
  let l := 2*k-1
  let r := 2*k
  have IA := whole_integrable V fin l r mA
  have IB := whole_integrable V fin l r mB
  have IC := whole_integrable V fin l r mC
  have IH := whole_integrable V fin l r mH
  have le := integral_mono IH ((IA.add IB).add IC)
    (fun f=>whole_mark_cover f l r (gate_frontier_cover hk G D))
  change (∫ f,fullNativeMarks l r H f ∂V)≤
    (∫ f,(fullNativeMarks l r A f+fullNativeMarks l r B f)+fullNativeMarks l r C f ∂V) at le
  have AB : Integrable (fun f=>fullNativeMarks l r A f+fullNativeMarks l r B f) V := IA.add IB
  rw [integral_add AB IC,integral_add IA IB] at le
  change wholeMean V l r H≤wholeMean V l r A+wholeMean V l r B+wholeMean V l r C at le
  rw [left,right,bin,zero_add,zero_add] at le
  exact le_antisymm le (measured_whole_bounded V fin l r mH).1

end
end U12B220
