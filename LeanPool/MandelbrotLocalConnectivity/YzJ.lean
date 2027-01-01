/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzE
public import LeanPool.MandelbrotLocalConnectivity.RayLB

/-! # Divergent sums of capacities

Paper proof: `notes-review/Yoccoz-proof.md`, section 8.
* `area_le`: change of variables for a map with at most `N` points in each fiber;
* `cap_sum`: **if a continuum that is not on a vertical line is inside disjoint "rings" with
  functions `u_k` of energy at most `C N_k`, then `∑ 1 / N_k` converges**.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

noncomputable section
namespace MLC.Yoc

/-- **change of variables with multiplicity** -/
theorem area_le {A : Set ℂ} (hA : MeasurableSet A) {F : ℂ → ℂ} {F' : ℂ → ℂ →L[ℝ] ℂ} (hd : ∀ z ∈ A,
    HasFDerivAt F (F' z) z) (hl : ∀ z ∈ A, ∃ U ∈ 𝓝 z, InjOn F U) {N : ℕ}
    (hN : ∀ y, {z ∈ A | F z = y}.encard ≤ N) {g : ℂ → ℝ≥0∞} (hg : Measurable g) : ∫⁻ z in A,
        ENNReal.ofReal |(F' z).det| * g (F z) ≤ N * ∫⁻ z, g z := by
  classical
  have hl' : ∀ z ∈ A, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ InjOn F U := fun z hz => by
    obtain ⟨U, hU, hi⟩ := hl z hz
    obtain ⟨V, hV, ho, hz⟩ := _root_.mem_nhds_iff.1 hU
    exact ⟨V, ho, hz, hi.mono hV⟩
  choose! U hUo hUz hUi using hl'
  obtain ⟨t, htA, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := A) (f := U)
      fun z hz => mem_nhdsWithin_of_mem_nhds ((hUo z hz).mem_nhds (hUz z hz))
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  have htne : t.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h] at ht
    obtain ⟨z, hz⟩ := hAne; simpa using ht hz
  obtain ⟨e, he⟩ := htc.exists_eq_range htne
  have heA : ∀ i, e i ∈ A := fun i => htA (he ▸ mem_range_self i)
  set B : ℕ → Set ℂ := fun i => A ∩ disjointed (fun i => U (e i)) i with hB
  have hBm : ∀ i, MeasurableSet (B i) := fun i => hA.inter (MeasurableSet.disjointed (fun i =>
      (hUo _ (heA i)).measurableSet) i)
  have hBi : ∀ i, InjOn F (B i) := fun i => (hUi _ (heA i)).mono (inter_subset_right.trans
      (disjointed_subset _ i))
  have hBd : Pairwise (Function.onFun Disjoint B) := fun i j hij => (disjoint_disjointed _
      hij).mono inter_subset_right inter_subset_right
  have hBA : A = ⋃ i, B i := by
    rw [hB, ← inter_iUnion, iUnion_disjointed]
    refine (inter_eq_left.2 fun z hz => ?_).symm
    obtain ⟨x, hx, hz'⟩ := mem_iUnion₂.1 (ht hz)
    rw [he] at hx; obtain ⟨i, rfl⟩ := hx
    exact mem_iUnion.2 ⟨i, hz'⟩
  have hBs : ∀ i, B i ⊆ A := fun i => inter_subset_left
  have hdi : ∀ i, ∀ z ∈ B i, HasFDerivWithinAt F (F' z) (B i) z := fun i z hz => (hd z (hBs i
      hz)).hasFDerivWithinAt
  have hIm : ∀ i, MeasurableSet (F '' B i) := fun i => measurable_image_of_fderivWithin (hBm i)
      (hdi i) (hBi i)
  calc ∫⁻ z in A, ENNReal.ofReal |(F' z).det| * g (F z) = ∑' i, ∫⁻ z in B i, ENNReal.ofReal |(F'
      z).det| * g (F z) := by
        conv_lhs => rw [hBA]
        exact lintegral_iUnion hBm hBd _
    _ = ∑' i, ∫⁻ y, (F '' B i).indicator g y := tsum_congr fun i => by
        rw [lintegral_indicator (hIm i), lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
            (hBm i) (hdi i) (hBi i)]
    _ = ∫⁻ y, ∑' i, (F '' B i).indicator g y := (lintegral_tsum fun i => (hg.indicator (hIm
        i)).aemeasurable).symm
    _ ≤ ∫⁻ y, N * g y := lintegral_mono fun y => by
        refine ENNReal.tsum_le_of_sum_range_le fun m => ?_
        have h1 : ∑ i ∈ Finset.range m, (F '' B i).indicator g y = ((Finset.range m).filter fun i
            => y ∈ F '' B i).card * g y := by
          rw [Finset.card_filter]; push_cast; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : y ∈ F '' B i
          · rw [indicator_of_mem h, ite_eq_left h, one_mul]
          · rw [indicator_of_notMem h, ite_eq_right h, zero_mul]
        rw [h1]
        refine mul_le_mul_left ?_ (g y)
        have h2 : ∀ i, y ∈ F '' B i → ∃ z ∈ B i, F z = y := fun i h => h
        choose! p hp1 hp2 using h2
        have h3 : (((Finset.range m).filter fun i => y ∈ F '' B i) : Set ℕ).encard ≤ N := by
          have h4 : InjOn p ((Finset.range m).filter fun i => y ∈ F '' B i : Finset ℕ) :=
              fun i hi j hj hij => by
            by_contra hne
            have hi' := hp1 i (Finset.mem_filter.1 hi).2; have hj' := hp1 j (Finset.mem_filter.1
                hj).2
            exact disjoint_left.1 (hBd hne) hi' (hij ▸ hj')
          rw [← h4.encard_image]
          refine (encard_le_encard ?_).trans (hN y)
          rintro _ ⟨i, hi, rfl⟩
          have hi' := (Finset.mem_filter.1 hi).2
          exact ⟨hBs i (hp1 i hi'), hp2 i hi'⟩
        rw [encard_coe_eq_coe_finsetCard] at h3
        exact_mod_cast h3
    _ = N * ∫⁻ z, g z := lintegral_const_mul _ hg

lemma ac_sum {ι : Type*} (T : Finset ι) {w : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ T, AbsolutelyContinuousOnInterval (w i) a b) :
    AbsolutelyContinuousOnInterval (fun y => ∑ i ∈ T, w i y) a b := by
  classical
    induction T using Finset.induction_on with
  | empty =>
    simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | insert i T hi
    ih =>
    have h1 :=
      (h i (Finset.mem_insert_self _ _)).add
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine h1.congr fun y _ => ?_
    simp [Finset.sum_insert hi]

/-- **the capacity of a nested sequence of rings** -/
theorem cap_sum {F : Set ℂ} {a b : ℂ} {R : ℝ} (hF : IsPreconnected F) (ha : a ∈ F)
    (hb : b ∈ F) (hab : a.re < b.re) (hR : 0 < R) {S : Set ℕ} {N : ℕ → ℕ} {C : ℝ}
    (hC : 0 ≤ C) {u v : ℕ → ℂ → ℝ} (hu : ∀ k ∈ S, Continuous (u k))
    (hu1 : ∀ k ∈ S, ∀ z ∈ F, 1 ≤ u k z) (hu0 : ∀ k ∈ S, ∀ z, R ≤ ‖z‖ → u k z = 0)
    (hac :
      ∀ k ∈ S,
        ∀ᵐ x : ℝ, AbsolutelyContinuousOnInterval (fun y : ℝ => u k (x + y * I)) (-R) R)
    (hv : ∀ k ∈ S, Measurable (v k))
    (hd :
      ∀ k ∈ S,
        ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, |deriv (fun y : ℝ => u k (x + y * I)) y| ≤ v k (x + y * I))
    (hdis : ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → ∀ z, v k z = 0 ∨ v k' z = 0)
    (hen : ∀ k ∈ S, ∫⁻ z, ENNReal.ofReal (v k z ^ 2) ≤ ENNReal.ofReal (C * N k)) :
    Summable fun k : S => (1 : ℝ) / N k := by
  classical
  refine
    summable_of_sum_le (c := 2 * R * C / (b.re - a.re)) (fun k => by positivity) fun T => ?_
  have hba : 0 < b.re - a.re := sub_pos.2 hab
  set σ := ∑ k ∈ T, (1 : ℝ) / N k with hσ
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun k _ => by positivity
  rcases hσ0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  set A : S → ℝ := fun k => (1 : ℝ) / N k / σ with hA
  have hA0 : ∀ k, 0 ≤ A k := fun k => by positivity
  have hA1 : ∑ k ∈ T, A k = 1 := by rw [← Finset.sum_div]; exact div_self h0.ne'
  have hae : ∀ {p : S → ℝ → Prop}, (∀ k, ∀ᵐ x, p k x) → ∀ᵐ x, ∀ k ∈ T, p k x := fun h =>
    (Finset.eventually_all T).2 fun k _ => h k
  have h1 :=
    cap (F := F) (R := R) hF ha hb hab hR (fun z => ∑ k ∈ T, A k * u k z)
      (continuous_finsetSum _ fun k _ => continuous_const.mul (hu k k.property))
      (fun z hz => by
        rw [← hA1]
        exact Finset.sum_le_sum fun k _ => le_mul_of_one_le_right (hA0 k) (hu1 k k.property z hz))
      (fun z hz => Finset.sum_eq_zero fun k _ => by rw [hu0 k k.property z hz, mul_zero])
      (by
        filter_upwards [hae fun k : S => hac k k.property] with x hx
        exact ac_sum T fun k hk => (hx k hk).const_mul (A k))
      (fun z => ∑ k ∈ T, A k * v k z)
      (Finset.measurable_sum _ fun k _ => (hv k k.property).const_mul _)
      (by
        filter_upwards [hae fun k : S => hac k k.property,
            hae fun k : S => hd k k.property] with x hx hx'
        have h2 : ∀ᵐ y : ℝ, ∀ k ∈ T, DifferentiableAt ℝ (fun y : ℝ => u k (x + y * I)) y :=
          by
          refine (Finset.eventually_all T).2 fun k hk => ?_
          have h3 : ∀ᵐ y : ℝ, y ≠ R ∧ y ≠ -R :=
            by
            have := ((finite_singleton (-R)).insert R).measure_zero volume
            filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with y hy
            exact ⟨fun h => hy (Or.inl h), fun h => hy (Or.inr h)⟩
          filter_upwards [(hx k hk).ae_differentiableAt, h3] with y hy hy'
          by_cases hyR : |y| < R
          · refine hy ?_
            rw [uIcc_of_le (by linarith)]; exact ⟨(abs_lt.1 hyR).1.le, (abs_lt.1 hyR).2.le⟩
          · have h4 : R < |y| :=
              lt_of_le_of_ne (not_lt.1 hyR) fun h =>
                by
                rcases abs_cases y with ⟨h5, -⟩ | ⟨h5, -⟩
                · exact hy'.1 (by linarith)
                · exact hy'.2 (by linarith)
            have h5 : (fun y : ℝ => u k (x + y * I)) =ᶠ[𝓝 y] fun _ => 0 :=
              by
              filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h4] with
                s hs
              refine hu0 k k.property _ (le_trans (le_of_lt hs) ?_)
              have := abs_im_le_norm ((x : ℂ) + s * I); simpa using this
            exact (differentiableAt_const 0).congr_of_eventuallyEq h5
        have h3 :
          ∀ᵐ y : ℝ, ∀ k ∈ T, |deriv (fun y : ℝ => u k (x + y * I)) y| ≤ v k (x + y * I) :=
          (Finset.eventually_all T).2 fun k hk => hx' k hk
        filter_upwards [h2, h3] with y hy hy'
        have h4 :
          HasDerivAt (fun y : ℝ => ∑ k ∈ T, A k * u k (x + y * I))
            (∑ k ∈ T, A k * deriv (fun y : ℝ => u k (x + y * I)) y) y :=
          by
          have := HasDerivAt.sum (u := T) fun k hk => ((hy k hk).hasDerivAt).const_mul (A k)
          refine
            this.congr_of_eventuallyEq
              (Eventually.of_forall fun s => by simp [Finset.sum_apply])
        rw [h4.deriv]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        rw [abs_mul, abs_of_nonneg (hA0 k)];
        exact mul_le_mul_of_nonneg_left (hy' k hk) (hA0 k))
        -- the energy
  have h2 :
    ∀ z,
      ENNReal.ofReal ((∑ k ∈ T, A k * v k z) ^ 2) =
        ∑ k ∈ T, ENNReal.ofReal (A k ^ 2) * ENNReal.ofReal (v k z ^ 2) :=
    fun z =>
    by
    have h3 : (∑ k ∈ T, A k * v k z) ^ 2 = ∑ k ∈ T, A k ^ 2 * v k z ^ 2 :=
      by
      rw [pow_two, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_eq_single_of_mem k hk fun j _ hj => ?_]
      · ring
      · rcases hdis k k.property j j.property (fun h => hj (Subtype.ext h.symm)) z with h | h <;>
            simp [h]
    rw [h3, ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (by positivity)
  have h4 : ∫⁻ z, ENNReal.ofReal ((∑ k ∈ T, A k * v k z) ^ 2) ≤ ENNReal.ofReal (C / σ) :=
    by
    simp only [h2]
    rw [lintegral_finsetSum' T fun (k : S) _ =>
        (((hv k.val k.property).pow_const 2).ennreal_ofReal.const_mul
            (ENNReal.ofReal (A k ^ 2))).aemeasurable]
    calc
      ∑ k ∈ T, ∫⁻ z, ENNReal.ofReal (A k ^ 2) * ENNReal.ofReal (v k z ^ 2) ≤
          ∑ k ∈ T, ENNReal.ofReal (C / σ * A k) :=
        Finset.sum_le_sum fun k _ =>
          by
          rw [lintegral_const_mul _ ((hv k.val k.property).pow_const 2).ennreal_ofReal]
          refine (mul_le_mul_right (hen k k.property) _).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          simp only [hA]
          rcases Nat.eq_zero_or_pos (N k) with h | h
          · simp [h]
          · have : (0 : ℝ) < N k := by exact_mod_cast h
            field_simp
      _ = ENNReal.ofReal (C / σ) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (by positivity) (hA0 k), ←
          Finset.mul_sum, hA1, mul_one]
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans h4)
  rw [div_le_div_iff₀ (by positivity) h0] at h5
  rw [le_div_iff₀ hba]; linarith

end MLC.Yoc
