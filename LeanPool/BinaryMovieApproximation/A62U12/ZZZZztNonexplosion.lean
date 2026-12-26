/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzsIdealReversal

/-! The intervals really tile the line almost surely. Marginal exponentiality
alone would not imply this; the indexed product theorem supplies independent
A durations at arbitrary sites. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open MeasureTheory A62U12.Mark A62U12.Accuracy A62U12.Bridge Set Filter
open scoped ENNReal NNReal Topology
theorem short_half : expLaw (Iio (1/2:ℝ≥0)) ≤ (2:ℝ≥0∞)⁻¹ := by
  rw [expLaw,withDensity_apply _ measurableSet_Iio]
  calc
    _ ≤ ∫⁻ _ in Iio (1/2:ℝ≥0),(1:ℝ≥0∞) ∂clockVol := by
      apply lintegral_mono;intro t;unfold lift age
      exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.val_nonneg))
    _ = _ := by
      simp only [lintegral_const,Measure.restrict_apply_univ,one_mul]
      have h := time_interval (1/2) (by norm_num)
      have eq : Iio (1/2:ℝ≥0)={t : ℝ≥0 | (t:ℝ)<1/2} := by ext t;change t<1/2 ↔ (t:ℝ)<1/2;norm_cast
      rw [eq,h,one_div,ENNReal.ofReal_inv_of_pos (by norm_num)];norm_num
theorem positive_holds (k c hc) : ∀ᵐ v ∂indexed k c hc, ∀ i : Ix, 0 < v i := by
  apply ae_all_iff.mpr; intro i
  have null : expLaw {0} = 0 := by
    apply (withDensity_absolutelyContinuous _ _)
    rw [clockVol, Measure.map_apply (by fun_prop) (measurableSet_singleton _), posVol,
      Measure.restrict_apply (by measurability)]
    have e : Real.toNNReal ⁻¹' {(0 : ℝ≥0)} ∩ Ioi 0 = ∅ := by ext x; simp
    rw [e, measure_empty]
  rw [← indexed_marginal k c hc i,
    Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _)] at null
  rw [ae_iff]; convert null using 2; ext v; simp
theorem infinitely_long (k c hc) :
    ∀ᵐ v ∂indexed k c hc,∀ N : ℕ,∃ n : ℕ,N≤n ∧ (1/2:ℝ≥0)≤v (false,n) := by
  classical
  apply ae_all_iff.mpr;intro N;rw [ae_iff]
  let Bad := {v : Holds | ¬∃ n : ℕ,N≤n ∧ (1/2:ℝ≥0)≤v (false,n)}
  change indexed k c hc Bad=0
  apply le_antisymm _ bot_le
  have ub (m : ℕ) : indexed k c hc Bad ≤ ((2:ℝ≥0∞)⁻¹)^m := by
    let off : ℕ ↪ ℤ := ⟨fun j => (N+j:ℕ),fun i j e => by change ((N+i:ℕ):ℤ)=((N+j:ℕ):ℤ) at e;omega⟩
    let A := (Finset.range m).map off
    let E := fun _ : Ix => Iio (1/2:ℝ≥0)
    have h := camouflage k c hc A ∅ (Or.inl rfl) E (fun _ => measurableSet_Iio)
    have sub : Bad ⊆ ((selected A ∅):Set Ix).pi E := by
      intro v hv i hi
      have fi : i∈A.map (indexEmb false) := by simpa [selected] using hi
      obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp fi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hs
      exact lt_of_not_ge (fun big => hv ⟨N+j,Nat.le_add_right _ _,big⟩)
    refine (measure_mono sub).trans (h.le.trans ?_)
    simp only [E,Finset.prod_const,selected,Finset.map_empty,Finset.union_empty,
      Finset.card_map,A,Finset.card_range];gcongr;exact short_half
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (2:ℝ≥0∞)⁻¹<1)) ub
theorem cofinal_of_long (b : Bool) (v : Holds)
    (long : ∀ N : ℕ,∃ n : ℕ,N≤n ∧ (1/2:ℝ≥0)≤v (false,n)) :
    ∀ B : ℝ,∃ n : ℕ,B<edge (center b v) n := by
  intro B;by_contra! bounded
  have summ := summable_of_sum_range_le (f:=fun n : ℕ => (center b v n:ℝ))
    (fun n => (center b v n).val_nonneg) (fun n => (bounded n : edge (center b v) n≤B))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (summ.tendsto_atTop_zero.eventually_lt_const
    (by norm_num : (0:ℝ)<1/2))
  obtain ⟨n,hn,big⟩ := long (N+1)
  let j := 2*n-(if b then 1 else 0)
  have hj : N≤j := by cases b <;> simp [j] <;> omega
  have si : slot b (j:ℤ)=(false,(n:ℤ)) := by cases b <;> apply Prod.ext <;> simp [slot,j] <;> omega
  have small := hN j hj;change (v (slot b (j:ℤ)):ℝ)<1/2 at small
  rw [si] at small;exact (not_lt_of_ge (by exact_mod_cast big : (1:ℝ)/2≤v (false,n))) small
/-- All intervals have positive length and their boundaries extend without bound in both time
directions. -/
def good (v : Lengths) : Prop := (∀ n,0<v n) ∧ (∀ B:ℝ,∃ n:ℕ,B<edge v n) ∧ ∀ B:ℝ,∃ n:ℤ,edge v n<B
theorem crossing_good (k c hc b) : ∀ᵐ v ∂atCross k c hc b, good v := by
  have positive : ∀ᵐ v ∂atCross k c hc b, ∀ n, 0 < v n := by
    apply ae_all_iff.mpr; intro n
    exact
      (ae_map_iff (center_meas b).aemeasurable
            (measurableSet_lt measurable_const (measurable_pi_apply n) :
              MeasurableSet {v : Lengths | 0 < v n})).mpr
        ((positive_holds k c hc).mono (fun v h => h _))
  have cf' : ∀ᵐ v ∂atCross k c hc b, ∀ N : ℕ, ∃ n : ℕ, (N : ℝ) < edge v n := by
    apply ae_all_iff.mpr; intro N
    apply (ae_map_iff (center_meas b).aemeasurable ?_).mpr
    rotate_left
    · rw [Set.ofPred_exists];
      exact MeasurableSet.iUnion (fun n => measurableSet_lt measurable_const (edge_meas _))
    · exact (infinitely_long k c hc).mono (fun v h => cofinal_of_long b v h N)
  have rev := (crossing_reversal k c hc b).quasiMeasurePreserving.ae cf'
  filter_upwards [positive, cf', rev] with v hp hup hdown
  refine ⟨hp, fun B => ?_, fun B => ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt B; obtain ⟨n, hn⟩ := hup N; exact ⟨n, hN.trans hn⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt ((v 0 : ℝ) - B); obtain ⟨n, hn⟩ := hdown N
    rw [edge_turn] at hn; exact ⟨1 - (n : ℤ), by linarith⟩
theorem physical_good (k c hc b) : ∀ᵐ p ∂ordinary k c hc b,good p.1 :=
  ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (crossing_good k c hc b))
end A62U12.Ideal
