/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceMarginal
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBulkContinuity

/-! # Brownian slice max event -/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace PathLaws.DL

/-- The adjacent slice sum is continuous in the cut parameter, including zero
 duration; see `runs/DL-PUBLIC-SLICE-447/spec.md`, `lastPassage_prefix_readout`,
 `lastPassage_suffix_readout`, and `continuous_shortExitBulkValue`. -/
theorem continuous_slice_sum {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (p q : ℕ+) (ℓ j : ℤ) (A C : ℝ) (D : ℝ≥0) (ω : Ω) :
    Continuous (fun v : ℝ =>
      prefixSliceValue B p ℓ A (D * v.toNNReal) ω +
      suffixSliceValue B q j C (D * (1 - v).toNNReal) ω) := by
  -- Both physical slices equal the corresponding anchored bulk readouts.
  let gp : Fin (p.val + 1) → C(ℝ≥0, ℝ) := fun i =>
    forwardIncrementHalfPath A (B (@Fin.cons p.val (fun _ => ℤ) 0
      (fun i : Fin p.val => ℓ - (i.val : ℤ)) i) ω)
  let gq : Fin (q.val + 1) → C(ℝ≥0, ℝ) := fun i =>
    reversedIncrementHalfPath C (B (@Fin.cons q.val (fun _ => ℤ) 0
      (fun i : Fin q.val => j + (i.val : ℤ)) i) ω)
  have hp (t : ℝ≥0) : prefixSliceValue B p ℓ A t ω =
      shortExitBulkValue p 0 t zero_le gp := by
    have h := lastPassage_prefix_readout p (fun i => B i ω) ℓ 0 A (A + t)
      (le_add_of_nonneg_right t.coe_nonneg)
    have he : (⟨A + (t : ℝ) - A, sub_nonneg.mpr (le_add_of_nonneg_right t.coe_nonneg)⟩ : ℝ≥0) = t :=
      NNReal.eq (add_sub_cancel_left A (t : ℝ))
    rw [he] at h
    exact h
  have hq (t : ℝ≥0) : suffixSliceValue B q j C t ω =
      shortExitBulkValue q 0 t zero_le gq := by
    have h := lastPassage_suffix_readout q (fun i => B i ω) j 0 C (C - t)
      (sub_le_self C t.coe_nonneg)
    have he : (⟨C - (C - (t : ℝ)), sub_nonneg.mpr (sub_le_self C t.coe_nonneg)⟩ : ℝ≥0) = t :=
      NNReal.eq (sub_sub_cancel C (t : ℝ))
    rw [he] at h
    exact h
  -- Compose continuous bulk endpoints with the two continuous durations.
  simp_rw [hp, hq]
  exact ((continuous_shortExitBulkValue p gp).comp
    (continuous_const.mul continuous_real_toNNReal)).add
    ((continuous_shortExitBulkValue q gq).comp
      (continuous_const.mul (continuous_real_toNNReal.comp (continuous_const.sub continuous_id))))

/-- Each fixed cut has a measurable adjacent slice value, by
`measurable_lastPassage_profiles`; see `runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem measurable_slice_sum {Ω : Type*} [MeasurableSpace Ω]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ i, Measurable (B i))
    (p q : ℕ+) (ℓ j : ℤ) (A C : ℝ) (D : ℝ≥0) (v : ℝ) :
    Measurable (fun ω =>
      prefixSliceValue B p ℓ A (D * v.toNNReal) ω +
      suffixSliceValue B q j C (D * (1 - v).toNNReal) ω) := by
  -- Each finite profile is a measurable tuple of the input rows.
  have hp : Measurable (fun ω => prefixSliceValue B p ℓ A (D * v.toNNReal) ω) :=
    (measurable_lastPassage_profiles _).comp (Measurable.of_eval fun i => hB _)
  have hq : Measurable (fun ω => suffixSliceValue B q j C (D * (1 - v).toNNReal) ω) :=
    (measurable_lastPassage_profiles _).comp (Measurable.of_eval fun i => hB _)
  -- Addition preserves measurability.
  exact hp.add hq


-- A compact-set maximum is measurable using a countable dense subset.
private theorem measurable_compact_max {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω → ℝ → ℝ) (hF : ∀ ω, Continuous (F ω))
    (hm : ∀ v, Measurable (fun ω => F ω v))
    (K : Set ℝ) (hK : IsCompact K) (hne : K.Nonempty) :
    Measurable (fun ω => sSup (F ω '' K)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨Q, hQc, hQK, hQdense⟩ := TopologicalSpace.exists_countable_dense_subset K
  let S := insert x₀ Q
  have hSc : S.Countable := hQc.insert x₀
  have hSK : S ⊆ K := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hx₀
    · exact hQK hx
  have hSdense : K ⊆ closure S := hQdense.trans (closure_mono (Set.subset_insert _ _))
  have hSnon : S.Nonempty := ⟨x₀, Set.mem_insert _ _⟩
  -- The dense subset has the same supremum as the compact set.
  have heq (ω : Ω) : sSup (F ω '' K) = sSup (F ω '' S) := by
    obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn ⟨x₀, hx₀⟩ (hF ω).continuousOn
    have hbK : BddAbove (F ω '' K) := by
      refine ⟨F ω x, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hmax hy
    have hbS : BddAbove (F ω '' S) := hbK.mono (Set.image_mono hSK)
    apply le_antisymm
    · apply csSup_le (Set.Nonempty.image _ ⟨x₀, hx₀⟩)
      rintro _ ⟨y, hy, rfl⟩
      have hmap : Set.MapsTo (F ω) S (Set.Iic (sSup (F ω '' S))) := by
        intro z hz
        exact le_csSup hbS ⟨z, hz, rfl⟩
      have hclosed := hmap.closure (hF ω)
      rw [isClosed_Iic.closure_eq] at hclosed
      exact hclosed (hSdense hy)
    · exact csSup_le_csSup hbK (hSnon.image _) (Set.image_mono hSK)
  -- Countability makes the supremum of the evaluations measurable.
  simpa only [heq] using (Measurable.sSup hSc (fun v _ => hm v))


/-- The event that at least one maximizing cut is strictly farther than `r`
is measurable. This is the all-maximizers construction in
`runs/DL-PUBLIC-SLICE-447/spec.md`, using `continuous_slice_sum` and
`measurable_slice_sum`. -/
theorem measurableSet_slice_max_far {Ω : Type*} [MeasurableSpace Ω]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ i, Measurable (B i))
    (p q : ℕ+) (ℓ j : ℤ) (A C θ r : ℝ) (D : ℝ≥0) :
    MeasurableSet {ω | ∃ v ∈ Set.Icc (0 : ℝ) 1, r < |v - θ| ∧
      ∀ w ∈ Set.Icc (0 : ℝ) 1,
        prefixSliceValue B p ℓ A (D * w.toNNReal) ω +
          suffixSliceValue B q j C (D * (1 - w).toNNReal) ω ≤
        prefixSliceValue B p ℓ A (D * v.toNNReal) ω +
          suffixSliceValue B q j C (D * (1 - v).toNNReal) ω} := by
  classical
  let F : Ω → ℝ → ℝ := fun ω v =>
    prefixSliceValue B p ℓ A (D * v.toNNReal) ω +
      suffixSliceValue B q j C (D * (1 - v).toNNReal) ω
  let I : Set ℝ := Set.Icc 0 1
  let K : ℕ → Set ℝ := fun n => I ∩ {v | r + 1 / (n + 1 : ℝ) ≤ |v - θ|}
  have hI : IsCompact I := isCompact_Icc
  have hIne : I.Nonempty := ⟨0, by simp [I]⟩
  have hK (n : ℕ) : IsCompact (K n) := by
    apply hI.inter_right
    exact isClosed_le continuous_const ((continuous_id.sub continuous_const).abs)
  have hc (ω : Ω) : Continuous (F ω) := continuous_slice_sum B p q ℓ j A C D ω
  have hm (v : ℝ) : Measurable (fun ω => F ω v) :=
    measurable_slice_sum B hB p q ℓ j A C D v
  have hmaxI : Measurable (fun ω => sSup (F ω '' I)) :=
    measurable_compact_max F hc hm I hI hIne
  -- A positive margin places every strictly exterior maximizer in some closed cut.
  have hevent : {ω | ∃ v ∈ I, r < |v - θ| ∧ ∀ w ∈ I, F ω w ≤ F ω v} =
      ⋃ n : ℕ, {ω | (K n).Nonempty ∧ sSup (F ω '' K n) = sSup (F ω '' I)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨v, hv, hd, hvmax⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hd)
      have hvK : v ∈ K n := ⟨hv, by change r + 1 / (n + 1 : ℝ) ≤ |v - θ|; linarith only [hn]⟩
      have hboundI : BddAbove (F ω '' I) := by
        refine ⟨F ω v, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        exact hvmax w hw
      have hboundK : BddAbove (F ω '' K n) := hboundI.mono (Set.image_mono Set.inter_subset_left)
      refine ⟨n, ⟨v, hvK⟩, ?_⟩
      apply le_antisymm
      · exact csSup_le_csSup hboundI (Set.Nonempty.image _ ⟨v, hvK⟩) (Set.image_mono
        Set.inter_subset_left)
      · exact (csSup_le (Set.Nonempty.image _ hIne) (by
          rintro _ ⟨w, hw, rfl⟩
          exact hvmax w hw)).trans (le_csSup hboundK ⟨v, hvK, rfl⟩)
    · rintro ⟨n, hne, heq⟩
      obtain ⟨v, hv, hvmax⟩ := (hK n).exists_isMaxOn hne (hc ω).continuousOn
      have hboundK : BddAbove (F ω '' K n) := by
        refine ⟨F ω v, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        exact hvmax hw
      have hsup : sSup (F ω '' K n) = F ω v := by
        apply le_antisymm
        · exact csSup_le (Set.Nonempty.image _ hne) (by
            rintro _ ⟨w, hw, rfl⟩
            exact hvmax hw)
        · exact le_csSup hboundK ⟨v, hv, rfl⟩
      have hboundI : BddAbove (F ω '' I) := by
        obtain ⟨u, hu, humax⟩ := hI.exists_isMaxOn hIne (hc ω).continuousOn
        refine ⟨F ω u, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        exact humax hw
      refine ⟨v, hv.1, ?_, ?_⟩
      · have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        dsimp [K] at hv
        have hvdist : r + 1 / (n + 1 : ℝ) ≤ |v - θ| := hv.2
        linarith only [hvdist, hpos]
      · intro w hw
        calc
          F ω w ≤ sSup (F ω '' I) := le_csSup hboundI ⟨w, hw, rfl⟩
          _ = F ω v := heq.symm.trans hsup
  -- Empty exterior cuts contribute nothing; nonempty cuts have measurable maxima.
  change MeasurableSet {ω | ∃ v ∈ I, r < |v - θ| ∧ ∀ w ∈ I, F ω w ≤ F ω v}
  rw [hevent]
  apply MeasurableSet.iUnion
  intro n
  by_cases hne : (K n).Nonempty
  · simpa only [hne, true_and] using
      (measurableSet_eq_fun (measurable_compact_max F hc hm (K n) (hK n) hne) hmaxI)
  · simp only [hne, false_and, Set.ofPred_false]
    exact MeasurableSet.empty


/-- The same all-maximizers event is null measurable for almost everywhere
measurable rows; see `runs/DL-PUBLIC-SLICE-447/spec.md` and
`measurableSet_slice_max_far`. -/
theorem nullMeasurableSet_slice_max_far {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ i, AEMeasurable (B i) μ)
    (p q : ℕ+) (ℓ j : ℤ) (A C θ r : ℝ) (D : ℝ≥0) :
    NullMeasurableSet {ω | ∃ v ∈ Set.Icc (0 : ℝ) 1, r < |v - θ| ∧
      ∀ w ∈ Set.Icc (0 : ℝ) 1,
        prefixSliceValue B p ℓ A (D * w.toNNReal) ω +
          suffixSliceValue B q j C (D * (1 - w).toNNReal) ω ≤
        prefixSliceValue B p ℓ A (D * v.toNNReal) ω +
          suffixSliceValue B q j C (D * (1 - v).toNNReal) ω} μ := by
  classical
  -- Choose a measurable version of each row, simultaneously on a conull set.
  let B' : ℤ → Ω → C(ℝ, ℝ) := fun i => (hB i).mk (B i)
  have hm : ∀ i, Measurable (B' i) := fun i => (hB i).measurable_mk
  have hae : ∀ᵐ ω ∂μ, ∀ i, B' i ω = B i ω :=
    ae_all_iff.mpr (fun i => (hB i).ae_eq_mk.symm)
  have hs := (measurableSet_slice_max_far B' hm p q ℓ j A C θ r D).nullMeasurableSet (μ := μ)
  apply hs.congr
  -- Equal row paths give equal prefix and suffix values at every duration.
  filter_upwards [hae] with ω hω
  have hp (t : ℝ≥0) : prefixSliceValue B' p ℓ A t ω = prefixSliceValue B p ℓ A t ω := by
    unfold prefixSliceValue
    simp only [hω]
  have hq (t : ℝ≥0) : suffixSliceValue B' q j C t ω = suffixSliceValue B q j C t ω := by
    unfold suffixSliceValue
    simp only [hω]
  simp only [hp, hq]

end PathLaws.DL
end
