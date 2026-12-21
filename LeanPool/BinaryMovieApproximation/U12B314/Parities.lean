/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B314.Quantile
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzsSignalRows

/-! Both original half-parities, read at the actual A sites. The gate
does not require all A words to be zero or any intervening B filter. -/

@[expose] public section
namespace U12B314
open Set Filter MeasureTheory A62U12.Ideal A62U12.Family
open A62U12 (leftSite rightSite)
noncomputable section



open scoped Classical ENNReal NNReal Topology in
/-- Outward A site for the distance-specific binary digit in the
original stencil of the B_0 hold. -/
def halfSite {n : ℕ} (right : Bool) (j : Fin n) : ℤ :=
  if right then rightSite 0 j else leftSite 0 j

open scoped Classical ENNReal NNReal Topology in
/-- Parity obtained by summing the selected latent bit from each site on the specified flank. -/
def latentHalf (k : ℕ) (right : Bool) (w : Env k) : F₂ :=
  ∑ j : Fin (k+1),w (halfSite right j) j

open scoped Classical ENNReal NNReal Topology in
/-- Native two-half additive projection, with distinct pivots. -/
def halfPair (k : ℕ) : Env k→+ F₂×F₂ where
  toFun w := (latentHalf k false w,latentHalf k true w)
  map_zero' := by ext <;> simp [latentHalf]
  map_add' w v := by
    apply Prod.ext <;> simp [latentHalf,Finset.sum_add_distrib]

open scoped Classical ENNReal NNReal Topology in
theorem half_pair_matched (k : ℕ) (w : Env k) :
    digit k w 0=(halfPair k w).1+(halfPair k w).2 := by
  rw [digit_stencil,Finset.sum_add_distrib]
  rfl

open scoped Classical ENNReal NNReal Topology in
private theorem half_pair_meas (k : ℕ) : Measurable (halfPair k) := by
  have h (right : Bool) : Measurable (latentHalf k right) :=
    Finset.measurable_fun_sum _ fun j _=>(measurable_pi_apply j).comp (measurable_pi_apply _)
  exact (h false).prodMk (h true)

open scoped Classical ENNReal NNReal Topology in
private theorem half_pair_surjective (k : ℕ) : Function.Surjective (halfPair k) := by
  intro pair
  let w : Env k := fun s j=>if j=0 then (if s=0 then pair.1 else if s=1 then pair.2 else 0) else 0
  have a (r : Bool) : latentHalf k r w=w (halfSite r (0:Fin (k+1))) 0 := by
    unfold latentHalf
    apply Finset.sum_eq_single 0
    · intro j _ ne
      simp [w,ne]
    · simp
  refine ⟨w,Prod.ext ?_ ?_⟩
  · change latentHalf k false w=pair.1
    rw [a]
    simp [w,halfSite,leftSite]
  · change latentHalf k true w=pair.2
    rw [a]
    simp [w,halfSite,rightSite]

open scoped Classical ENNReal NNReal Topology in
/-- The two literal half-parities are jointly fair, by translation
invariance of the actual word tape and two explicitly independent pivots. -/
theorem native_uniform_half_parities (k : ℕ) :
    (iid k).map (halfPair k)=fair (F₂×F₂) :=
  uniform_push _ _ (half_pair_surjective k) (half_pair_meas k) (iid_add k)

open scoped Classical ENNReal NNReal Topology in
theorem native_even_halves_probability (k : ℕ) :
    iid k (halfPair k ⁻¹' ({(0,0)}:Set (F₂×F₂)))=(1:ℝ≥0∞)/4 := by
  rw [←Measure.map_apply (half_pair_meas k) (measurableSet_singleton _),
    native_uniform_half_parities,fair_atom]
  norm_num [Fintype.card_prod,ZMod.card]

open scoped Classical ENNReal NNReal Topology in
/-- Actual duration-reading half on the complete, unaltered indexed
holding array; the B positions do not enter this selector. -/
def observedHalf (k : ℕ) (right : Bool) (v : Holds) : F₂ :=
  ∑ j : Fin (k+1),readWord k (v (false,halfSite right j):ℝ) j

open scoped Classical ENNReal NNReal Topology in
/-- Pair the decoded parity of the left flank with that of the right flank. -/
def observedPair (k : ℕ) (v : Holds) : F₂×F₂ :=
  (observedHalf k false v,observedHalf k true v)

open scoped Classical ENNReal NNReal Topology in
theorem observed_half_meas (k : ℕ) (r : Bool) : Measurable (observedHalf k r) := by
  apply Finset.measurable_fun_sum
  intro j _
  exact (measurable_pi_apply j).comp ((read_word_meas k).comp
    (measurable_coe_nnreal_real.comp (measurable_pi_apply (false,halfSite r j))))

open scoped Classical ENNReal NNReal Topology in
theorem observed_pair_meas (k : ℕ) : Measurable (observedPair k) :=
  (observed_half_meas k false).prodMk (observed_half_meas k true)

open scoped Classical ENNReal NNReal Topology in
private theorem a_coordinate_native (k c hc) (w : Env k) (i : ℤ) :
    ∀ᵐ v ∂conditional k c hc w,readWord k (v (false,i):ℝ)=w i := by
  have m : Measurable (fun v : Holds=>v (false,i)) := measurable_pi_apply _
  have e : (conditional k c hc w).map (fun v=>v (false,i))=dwell k c hc false (w i) := by
    rw [conditional,Measure.infinitePi_map_eval,siteLaw,mark]
    change dwell k c hc false (centerWord k (buffer k w i))=_
    rw [buffer_center]
  exact ae_of_ae_map m.aemeasurable (e.symm ▸ a_read_word_ae k c hc (w i))

open scoped Classical ENNReal NNReal Topology in
/-- Conditional equality of latent and actual observed parity labels
holds almost surely under the exact native holding product. -/
theorem observed_pair_eq_conditional (k c hc) (w : Env k) :
    ∀ᵐ v ∂conditional k c hc w,observedPair k v=halfPair k w := by
  filter_upwards [ae_all_iff.mpr (a_coordinate_native k c hc w)] with v h
  have e (r : Bool) : observedHalf k r v=latentHalf k r w := by
    unfold observedHalf latentHalf
    apply Finset.sum_congr rfl
    intro j _
    rw [h (halfSite r j)]
  exact Prod.ext (e false) (e true)

open scoped Classical ENNReal NNReal Topology in
/-- The resulting *observed* two-parity law is the uniform pair law,
not just the distribution of the two latent bits. -/
theorem observed_uniform_half_parities (k c hc) :
    (indexed k c hc).map (observedPair k)=fair (F₂×F₂) := by
  apply Measure.ext
  intro S mS
  rw [Measure.map_apply (observed_pair_meas k) mS,indexed,
    Measure.bind_apply ((observed_pair_meas k) mS) (conditional_meas ..).aemeasurable,
    ←native_uniform_half_parities k,Measure.map_apply (half_pair_meas k) mS]
  let E := halfPair k ⁻¹' S
  have mE : MeasurableSet E := (half_pair_meas k) mS
  have r (w : Env k) : conditional k c hc w (observedPair k ⁻¹' S)=
      E.indicator (fun _=>1) w := by
    have eq : (observedPair k ⁻¹' S)=ᵐ[conditional k c hc w] {v : Holds | w∈E} := by
      filter_upwards [observed_pair_eq_conditional k c hc w] with v h
      change observedPair k v∈S ↔ halfPair k w∈S
      rw [h]
    rw [measure_congr eq]
    by_cases q : w∈E <;> simp [Set.indicator,q]
  simp_rw [r]
  rw [lintegral_indicator mE,setLIntegral_const,one_mul]

open scoped Classical ENNReal NNReal Topology in
/-- Select holds with even parity on both flanks and a central true duration in the test set. -/
def parityBin (k : ℕ) (J : Set ℝ≥0) : Set Holds :=
  {v | observedPair k v=(0,0) ∧ v (true,0)∈J}

open scoped Classical ENNReal NNReal Topology in
theorem parity_bin_meas (k : ℕ) {J : Set ℝ≥0} (mJ : MeasurableSet J) :
    MeasurableSet (parityBin k J) :=
  (measurableSet_eq_fun (observed_pair_meas k) measurable_const).inter
    (mJ.preimage (measurable_pi_apply (true,0)))

open scoped Classical ENNReal NNReal Topology in
private theorem conditional_parity_bin (k c hc) (w : Env k) {J : Set ℝ≥0}
    (mJ : MeasurableSet J) :
    conditional k c hc w (parityBin k J)=
      if halfPair k w=(0,0) then dwell k c hc true (0:ZMod 2) J else 0 := by
  let P := conditional k c hc w
  have e : P (parityBin k J)=P {v | halfPair k w=(0,0) ∧ v (true,0)∈J} := by
    apply measure_congr
    filter_upwards [observed_pair_eq_conditional k c hc w] with v same
    change (observedPair k v=(0,0) ∧ v (true,0)∈J) ↔ _
    rw [same]
  rw [e]
  by_cases g : halfPair k w=(0,0)
  · have d : digit k w 0=0 := by rw [half_pair_matched,g];simp
    simp only [g,true_and,ite_true]
    have eq : P.map (fun v : Holds=>v (true,0))=dwell k c hc true (0:ZMod 2) := by
      unfold P conditional
      rw [Measure.infinitePi_map_eval,siteLaw,mark]
      change dwell k c hc true (digit k w 0)=_
      rw [d]
    exact (Measure.map_apply (measurable_pi_apply (true,0)) mJ).symm.trans (congrArg
      (fun m=>m J) eq)
  · simp [g]

open scoped Classical ENNReal NNReal Topology in
/-- Exact genuine marked B-center law under both actual observed
even halves, for every depth and every measurable central duration set. -/
theorem indexed_observed_half_bin (k c hc) {J : Set ℝ≥0} (mJ : MeasurableSet J) :
    indexed k c hc (parityBin k J)=((1:ℝ≥0∞)/4)*dwell k c hc true (0:ZMod 2) J := by
  rw [indexed,Measure.bind_apply (parity_bin_meas k mJ) (conditional_meas ..).aemeasurable]
  simp_rw [conditional_parity_bin k c hc _ mJ]
  let E := halfPair k ⁻¹' ({(0,0)}:Set (F₂×F₂))
  have mE : MeasurableSet E := (half_pair_meas k) (measurableSet_singleton _)
  have z (w : Env k) :
      (if halfPair k w=(0,0) then dwell k c hc true (0:ZMod 2) J else 0)=
        E.indicator (fun _=>dwell k c hc true (0:ZMod 2) J) w := by simp [E,Set.indicator]
  simp_rw [z]
  rw [lintegral_indicator mE,setLIntegral_const,native_even_halves_probability,mul_comm]

end
end U12B314
