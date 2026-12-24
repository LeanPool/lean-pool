/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryActualFactorialCorrelation
public import Mathlib.Data.Fin.Tuple.Sort

/-! # DV airy actual mixed factorial correlation -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal

namespace PathLaws.DL

/-- The common-test identity `detrended_ordered_clock_upper_step_injective`
also holds when the thresholds are supplied in arbitrary order. The same
permutation sorts the thresholds and their nonnegative coefficients, including
when thresholds coincide. -/
theorem detrended_ordered_clock_upper_step_injective_unsorted (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (a : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) - s ^ 2))))
    {r : ℕ} (u b : Fin (1 * r) → ℝ) (hb : ∀ j, 0 ≤ b j)
    (a : ℝ) (ha : ∀ j, a ≤ u j) (m : ℕ) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod (volume.restrict (Ioi a))
    let w (x : ℝ) := ∑ j, if u j < x then b j else 0
    let A (v : ℕ → ℝ) :=
      ∑ e : Fin m ↪ Finset.range {i | a < v i}.ncard, ∏ i, w (v (e i))
    let D (v : Fin m → X) :=
      (∏ j, w (v j).2) *
        (Matrix.of fun i j => physicalAirySpectralKernel 0 (v i).2 (v j).2).det
    Integrable A (P : Measure _) ∧ Integrable D (Measure.pi fun _ => μ) ∧
      (∫ v, A v ∂(P : Measure _)) = ∫ v, D v ∂(Measure.pi fun _ => μ) := by
  classical
  -- Sort the indices, carrying each coefficient with its threshold.
  let σ := Tuple.sort u
  have hw (x : ℝ) : (∑ j, if u (σ j) < x then b (σ j) else 0) =
      ∑ j, if u j < x then b j else 0 := by
    exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
  have h := detrended_ordered_clock_upper_step_injective s P hP (u ∘ σ) (b ∘ σ)
    (Tuple.monotone_sort u) (fun j => hb (σ j)) a (fun j => ha (σ j)) m
  simpa only [Function.comp_apply, hw] using h

private theorem alternating_supersets {m : ℕ} (f : Fin m → Fin m) :
    (∑ S : Finset (Fin m), if ∀ i, f i ∈ S then (-1 : ℝ) ^ (m - S.card) else 0) =
      if Function.Surjective f then 1 else 0 := by
  classical
  by_cases hf : Function.Surjective f
  · rw [ite_eq_left hf, Finset.sum_eq_single Finset.univ]
    · simp
    · intro S _ hS
      rw [ite_eq_right]
      intro h
      apply hS
      exact Finset.eq_univ_of_forall fun j => by
        obtain ⟨i, rfl⟩ := hf j
        exact h i
    · simp
  · rw [ite_eq_right hf]
    simp only [Function.Surjective, not_forall, not_exists] at hf
    obtain ⟨j, hj⟩ := hf
    -- Toggle a label absent from the image of the assignment.
    let toggle (S : Finset (Fin m)) := if j ∈ S then S.erase j else insert j S
    have ht (S : Finset (Fin m)) : toggle (toggle S) = S := by
      by_cases h : j ∈ S <;> simp [toggle, h]
    apply Finset.sum_ninvolution toggle
    · intro S
      have hm : (∀ i, f i ∈ toggle S) ↔ ∀ i, f i ∈ S := by
        by_cases h : j ∈ S <;> simp [toggle, h, hj]
      by_cases h : ∀ i, f i ∈ S
      · rw [ite_eq_left h, ite_eq_left (hm.mpr h)]
        by_cases hjS : j ∈ S
        · have hc := Finset.card_erase_add_one hjS
          have hle : S.card ≤ m := by simpa using Finset.card_le_univ S
          rw [show toggle S = S.erase j from ite_eq_left hjS,
            show m - (S.erase j).card = (m - S.card) + 1 by omega, pow_succ]
          ring
        · have hc := Finset.card_insert_of_notMem hjS
          have hle : (insert j S).card ≤ m := by simpa using Finset.card_le_univ (insert j S)
          rw [show toggle S = insert j S from ite_eq_right hjS,
            show m - S.card = (m - (insert j S).card) + 1 by omega, pow_succ]
          ring
      · rw [ite_eq_right h, ite_eq_right (mt hm.mp h), add_zero]
    · intro S _
      by_cases h : j ∈ S
      · intro he
        have hm : j ∈ toggle S := he.symm ▸ h
        simp [toggle, h] at hm
      · intro he
        apply h
        rw [← he]
        simp [toggle, h]
    · exact fun _ => Finset.mem_univ _
    · exact ht

/-- Finite polarization of the common test in
detrended_ordered_clock_upper_step_injective_unsorted. Alternating over subsets
retains exactly the terms assigning each label once. -/
theorem alternating_subset_product_eq_sum_perm {α : Type*} {m : ℕ}
    (X : Fin m → α → ℝ) (Y : Fin m → α) :
    (∑ S : Finset (Fin m), (-1 : ℝ) ^ (m - S.card) * ∏ i, ∑ j ∈ S, X j (Y i)) =
      ∑ σ : Equiv.Perm (Fin m), ∏ i, X (σ i) (Y i) := by
  classical
  let term (f : Fin m → Fin m) := ∏ i, X (f i) (Y i)
  -- Expand into assignments and collect each assignment's coefficient.
  calc
    _ = ∑ S : Finset (Fin m), ∑ f : Fin m → Fin m,
        (if ∀ i, f i ∈ S then (-1 : ℝ) ^ (m - S.card) else 0) * term f := by
      apply Finset.sum_congr rfl
      intro S _
      rw [← Finset.sum_prod_piFinset, Finset.mul_sum]
      simp only [ite_mul, zero_mul, ← Finset.sum_filter]
      congr 1
      ext f
      simp [Fintype.mem_piFinset]
    _ = ∑ f : Fin m → Fin m,
        (if Function.Surjective f then 1 else 0) * term f := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, alternating_supersets]
    _ = _ := by
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      symm
      apply Finset.sum_bij (fun (σ : Equiv.Perm (Fin m)) _ => (σ : Fin m → Fin m))
      · intro σ _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩
      · intro σ _ τ _ h
        exact Equiv.ext (congrFun h)
      · intro f hf
        have hs := (Finset.mem_filter.mp hf).2
        exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs, hs⟩,
          Finset.mem_univ _, rfl⟩
      · intro σ _
        rfl

private theorem sum_embedding_permute {m : ℕ} {β : Type*} [Fintype β]
    (σ : Equiv.Perm (Fin m)) (F : (Fin m ↪ β) → ℝ) :
    (∑ e : Fin m ↪ β, F (σ.toEmbedding.trans e)) = ∑ e : Fin m ↪ β, F e := by
  classical
  let E : (Fin m ↪ β) ≃ (Fin m ↪ β) :=
    ⟨fun e => σ.toEmbedding.trans e, fun e => σ.symm.toEmbedding.trans e,
      fun e => by ext i; simp, fun e => by ext i; simp⟩
  exact Fintype.sum_equiv E _ _ (fun _ => rfl)

/-- Polarizing detrended_ordered_clock_upper_step_injective_unsorted gives the
mixed strict upper-ray factorial integral for the same ranked clock law. -/
theorem detrended_ordered_clock_mixed_upper_rays (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (k : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) - s ^ 2))))
    (a : ℝ) {m : ℕ} (q : Fin m → ℝ) (hq : ∀ i, a ≤ q i) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod (volume.restrict (Ioi a))
    let A (v : ℕ → ℝ) :=
      ∑ e : Fin m ↪ Finset.range {i | a < v i}.ncard,
        ∏ i, if q i < v (e i) then (1 : ℝ) else 0
    let D (v : Fin m → X) :=
      (∏ i, if q i < (v i).2 then (1 : ℝ) else 0) *
        (Matrix.of fun i j => physicalAirySpectralKernel 0 (v i).2 (v j).2).det
    Integrable A (P : Measure _) ∧ Integrable D (Measure.pi fun _ => μ) ∧
      (∫ v, A v ∂(P : Measure _)) = ∫ v, D v ∂(Measure.pi fun _ => μ) := by
  classical
  intro X μ A D
  let ν := Measure.pi fun _ : Fin m => μ
  let g (i : Fin m) (x : ℝ) : ℝ := if q i < x then 1 else 0
  let w (S : Finset (Fin m)) (x : ℝ) := ∑ j ∈ S, g j x
  let c (S : Finset (Fin m)) := (-1 : ℝ) ^ (m - S.card)
  let K (v : Fin m → X) :=
    (Matrix.of fun i j => physicalAirySpectralKernel 0 (v i).2 (v j).2).det
  let B (S : Finset (Fin m)) (v : ℕ → ℝ) :=
    ∑ e : Fin m ↪ Finset.range {i | a < v i}.ncard, ∏ i, w S (v (e i))
  let C (S : Finset (Fin m)) (v : Fin m → X) := (∏ i, w S (v i).2) * K v
  let H (σ : Equiv.Perm (Fin m)) (v : Fin m → X) :=
    (∏ i, g (σ i) (v i).2) * K v
  -- Evaluate each subset's common test under the original law.
  have hS (S : Finset (Fin m)) : Integrable (B S) (P : Measure _) ∧
      Integrable (C S) ν ∧ (∫ v, B S v ∂(P : Measure _)) = ∫ v, C S v ∂ν := by
    let E : Fin (1 * m) ≃ Fin m := finCongr (one_mul m)
    let b (i : Fin (1 * m)) : ℝ := if E i ∈ S then 1 else 0
    have hw (x : ℝ) : (∑ j, if (q ∘ E) j < x then b j else 0) = w S x := by
      calc
        _ = ∑ j : Fin m, if j ∈ S then g j x else 0 := by
          apply Fintype.sum_equiv E
          intro j
          by_cases hj : E j ∈ S <;> simp [b, g, hj]
        _ = _ := by simp [w]
    simpa only [hw] using detrended_ordered_clock_upper_step_injective_unsorted s P hP
      (q ∘ E) b (fun i => by dsimp [b]; split <;> norm_num) a (fun i => hq (E i)) m
  -- Every permutation gives the same point sum after precomposing embeddings.
  have hB (v : ℕ → ℝ) : (∑ S, c S * B S v) = (m.factorial : ℝ) * A v := by
    simp only [B, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [show ∀ S e, c S * (∏ i, w S (v
        ((e : Fin m ↪ Finset.range {j | a < v j}.ncard) i))) =
        c S * ∏ i, ∑ j ∈ S, g j (v (e i)) from fun _ _ => rfl]
    simp_rw [c, alternating_subset_product_eq_sum_perm]
    rw [Finset.sum_comm]
    have hperm (σ : Equiv.Perm (Fin m)) :
        (∑ e : Fin m ↪ Finset.range {j | a < v j}.ncard, ∏ i, g (σ i) (v (e i))) =
          A v := by
      rw [← sum_embedding_permute σ (fun (e : Fin m ↪ Finset.range {j | a < v j}.ncard) => ∏ i,
        g (σ i) (v (e i)))]
      apply Finset.sum_congr rfl
      intro e _
      exact Fintype.prod_equiv σ _ _ (fun i => by simp [g])
    simp [hperm, Fintype.card_perm, A]
  -- The determinant remains fixed under simultaneous row and column permutation.
  have hC (v : Fin m → X) : (∑ S, c S * C S v) = ∑ σ, H σ v := by
    simp only [C, H, ← Finset.sum_mul, ← mul_assoc]
    exact congrArg (fun x : ℝ => x * K v) (alternating_subset_product_eq_sum_perm g
      (fun i => (v i).2))
  have hH (σ : Equiv.Perm (Fin m)) :
      H σ = D ∘ MeasurableEquiv.piCongrLeft (fun _ : Fin m => X) σ := by
    funext v
    let E := MeasurableEquiv.piCongrLeft (fun _ : Fin m => X) σ
    change (∏ i, g (σ i) (v i).2) * K v = (∏ i, g i ((E v) i).2) * K (E v)
    have hE (i : Fin m) : (E v) (σ i) = v i :=
      MeasurableEquiv.piCongrLeft_apply_apply σ (β := fun _ => X) v i
    have hK : K v = K (E v) := by
      symm
      calc
        K (E v) = ((Matrix.of fun i j =>
            physicalAirySpectralKernel 0 (v i).2 (v j).2).submatrix σ.symm σ.symm).det := by
          congr 1
          funext i
          have he (k : Fin m) : (E v) k = v (σ.symm k) := by
            simpa only [Equiv.apply_symm_apply] using hE (σ.symm k)
          exact he i
        _ = K v := Matrix.det_submatrix_equiv_self σ.symm _
    rw [hK]
    exact congrArg (fun x : ℝ => x * K (E v))
      (Fintype.prod_equiv σ (fun i => g (σ i) (v i).2) (fun i => g i (E v i).2)
        (fun i => by rw [hE]))
  -- Integrability follows from the alternating sum and the determinant envelope.
  have hbi : Integrable (fun v => ∑ S, c S * B S v) (P : Measure _) :=
    integrable_finsetSum _ fun S _ => (hS S).1.const_mul _
  have hn : (m.factorial : ℝ) ≠ 0 := by positivity
  have hai : Integrable A (P : Measure _) := by
    convert hbi.const_mul (m.factorial : ℝ)⁻¹ using 1
    funext v
    rw [hB, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hdi : Integrable D ν := by
    have hg (i : Fin m) : Measurable (fun v : Fin m → X => g i (v i).2) :=
      measurable_const.ite (measurableSet_lt measurable_const
        ((measurable_pi_apply (X := fun _ : Fin m => X) i).snd)) measurable_const
    apply (actual_clock_upper_ray_determinant_integrable a m).bdd_mul (c := 1)
      (Finset.measurable_prod _ fun i _ => hg i).aestronglyMeasurable
    filter_upwards with v
    change ‖∏ i, g i (v i).2‖ ≤ 1
    by_cases hv : ∀ i, q i < (v i).2
    · simp [g, hv]
    · obtain ⟨i, hi⟩ := not_forall.mp hv
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi : g i (v i).2 = 0)]
      simp
  have hp (σ : Equiv.Perm (Fin m)) :
      MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin m => X) σ) ν ν :=
    measurePreserving_piCongrLeft (fun _ => μ) σ
  have hHi (σ : Equiv.Perm (Fin m)) : Integrable (H σ) ν := by
    rw [hH]
    exact ((hp σ).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hdi
  -- Integrate the finite sums and cancel the number of permutations.
  refine ⟨hai, hdi, mul_left_cancel₀ hn ?_⟩
  calc
    _ = ∫ v, ∑ S, c S * B S v ∂(P : Measure _) := by
      simp_rw [hB, integral_const_mul]
    _ = ∑ S, c S * (∫ v, B S v ∂(P : Measure _)) := by
      rw [integral_finsetSum _ fun S _ => (hS S).1.const_mul _]
      simp_rw [integral_const_mul]
    _ = ∫ v, ∑ S, c S * C S v ∂ν := by
      rw [integral_finsetSum _ fun S _ => (hS S).2.1.const_mul _]
      simp_rw [integral_const_mul, fun S => (hS S).2.2]
    _ = ∑ σ, ∫ v, H σ v ∂ν := by
      simp_rw [hC]
      exact integral_finsetSum _ fun σ _ => hHi σ
    _ = _ := by
      simp_rw [hH, Function.comp_def, fun σ => (hp σ).integral_comp' D]
      simp [Fintype.card_perm, ν]

private theorem interval_product_eq_ray_sum {m : ℕ} (l u x : Fin m → ℝ)
    (hlu : ∀ i, l i ≤ u i) :
    (∏ i, if x i ∈ Ioc (l i) (u i) then (1 : ℝ) else 0) =
      ∑ b : Fin m → Bool, (∏ i, if b i then (-1 : ℝ) else 1) *
        ∏ i, if (if b i then u i else l i) < x i then (1 : ℝ) else 0 := by
  classical
  let F (i : Fin m) (b : Bool) :=
    (if b then (-1 : ℝ) else 1) * (if (if b then u i else l i) < x i then 1 else 0)
  have h (i : Fin m) : (if x i ∈ Ioc (l i) (u i) then (1 : ℝ) else 0) =
      ∑ b, F i b := by
    rw [Fintype.sum_bool]
    by_cases h₁ : l i < x i <;> by_cases h₂ : u i < x i
    · simp [F, h₁, h₂, not_le.mpr h₂]
    · simp [F, h₁, h₂, le_of_not_gt h₂]
    · exact (h₁ ((hlu i).trans_lt h₂)).elim
    · simp [F, h₁, h₂]
  simp_rw [h]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

/-- Differences of the strict rays in detrended_ordered_clock_mixed_upper_rays
give the mixed factorial integral on products of bounded half-open intervals. -/
theorem detrended_ordered_clock_mixed_Ioc (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (k : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) - s ^ 2))))
    (a : ℝ) {m : ℕ} (l u : Fin m → ℝ) (hal : ∀ i, a ≤ l i) (hlu : ∀ i, l i ≤ u i) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod (volume.restrict (Ioi a))
    let A (v : ℕ → ℝ) :=
      ∑ e : Fin m ↪ Finset.range {i | a < v i}.ncard,
        ∏ i, if v (e i) ∈ Ioc (l i) (u i) then (1 : ℝ) else 0
    let D (v : Fin m → X) :=
      (∏ i, if (v i).2 ∈ Ioc (l i) (u i) then (1 : ℝ) else 0) *
        (Matrix.of fun i j => physicalAirySpectralKernel 0 (v i).2 (v j).2).det
    Integrable A (P : Measure _) ∧ Integrable D (Measure.pi fun _ => μ) ∧
      (∫ v, A v ∂(P : Measure _)) = ∫ v, D v ∂(Measure.pi fun _ => μ) := by
  classical
  intro X μ A D
  let ν := Measure.pi fun _ : Fin m => μ
  let q (b : Fin m → Bool) (i : Fin m) := if b i then u i else l i
  let c (b : Fin m → Bool) := ∏ i, if b i then (-1 : ℝ) else 1
  let B (b : Fin m → Bool) (v : ℕ → ℝ) :=
    ∑ e : Fin m ↪ Finset.range {i | a < v i}.ncard,
      ∏ i, if q b i < v (e i) then (1 : ℝ) else 0
  let C (b : Fin m → Bool) (v : Fin m → X) :=
    (∏ i, if q b i < (v i).2 then (1 : ℝ) else 0) *
      (Matrix.of fun i j => physicalAirySpectralKernel 0 (v i).2 (v j).2).det
  have hq (b : Fin m → Bool) (i : Fin m) : a ≤ q b i := by
    dsimp [q]
    split
    · exact (hal i).trans (hlu i)
    · exact hal i
  have h (b : Fin m → Bool) : Integrable (B b) (P : Measure _) ∧ Integrable (C b) ν ∧
      (∫ v, B b v ∂(P : Measure _)) = ∫ v, C b v ∂ν :=
    detrended_ordered_clock_mixed_upper_rays s P hP a (q b) (hq b)
  -- Choose the lower or upper endpoint independently in each difference.
  have hA : A = fun v => ∑ b, c b * B b v := by
    funext v
    dsimp only [A, B]
    simp_rw [Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (Fin m → Bool)))]
    exact Finset.sum_congr rfl fun e _ => interval_product_eq_ray_sum l u (fun i => v (e i)) hlu
  have hD : D = fun v => ∑ b, c b * C b v := by
    funext v
    dsimp only [C, D]
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    rw [interval_product_eq_ray_sum l u (fun i => (v i).2) hlu]
  rw [hA, hD]
  have hB b : Integrable (fun v => c b * B b v) (P : Measure _) := (h b).1.const_mul _
  have hC b : Integrable (fun v => c b * C b v) ν := (h b).2.1.const_mul _
  refine ⟨integrable_finsetSum _ fun b _ => hB b, integrable_finsetSum _ fun b _ => hC b, ?_⟩
  change (∫ v, ∑ b, c b * B b v ∂(P : Measure _)) = ∫ v, ∑ b, c b * C b v ∂ν
  rw [integral_finsetSum _ fun b _ => hB b, integral_finsetSum _ fun b _ => hC b]
  simp_rw [integral_const_mul, fun b => (h b).2.2]

private noncomputable def rankedRayTupleMeasure (P : Measure (ℕ → ℝ)) (a : ℝ) (m : ℕ) :
    Measure (Fin m → ℝ) :=
  Measure.sum fun k : ℕ =>
    Measure.sum fun e : Fin m ↪ Finset.range k =>
      (P.restrict {v | {i | a < v i}.ncard = k}).map (fun v i => v (e i))

private theorem lintegral_rankedRayTupleMeasure (P : Measure (ℕ → ℝ)) (a : ℝ) (m : ℕ)
    (f : (Fin m → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂rankedRayTupleMeasure P a m) =
      ∫⁻ v, ∑ e : Fin m ↪ Finset.range {i | a < v i}.ncard, f (fun i => v (e i)) ∂P := by
  classical
  let N (v : ℕ → ℝ) := {i | a < v i}.ncard
  have hN : Measurable N :=
    measurable_ncard.comp (measurable_set_iff.mpr fun i =>
      measurableSet_setOfPred.mp (measurableSet_lt measurable_const (measurable_pi_apply i)))
  let S (k : ℕ) := {v | N v = k}
  have hS (k : ℕ) : MeasurableSet (S k) := hN (measurableSet_singleton k)
  let F (k : ℕ) (v : ℕ → ℝ) := ∑ e : Fin m ↪ Finset.range k, f (fun i => v (e i))
  have hF (k : ℕ) : Measurable (F k) := Finset.measurable_sum _ fun e _ =>
    hf.comp (Measurable.of_eval fun i => measurable_pi_apply (e i : ℕ))
  -- Integrate first on each count stratum, then sum the strata.
  calc
    _ = ∑' k, ∫⁻ v, (S k).indicator (F k) v ∂P := by
      rw [rankedRayTupleMeasure, lintegral_sum_measure]
      apply tsum_congr
      intro k
      rw [lintegral_sum_measure, lintegral_indicator (hS k)]
      dsimp only [F]
      refine Eq.trans ?_ (lintegral_finsetSum Finset.univ
        (f := fun (e : Fin m ↪ Finset.range k) (v : ℕ → ℝ) => f (fun i => v (e i)))
        (fun e _ => hf.comp (Measurable.of_eval fun i => measurable_pi_apply (e i : ℕ)))).symm
      simp only [tsum_fintype]
      apply Finset.sum_congr rfl
      intro e _
      exact lintegral_map hf (Measurable.of_eval fun i => measurable_pi_apply (e i : ℕ))
    _ = _ := by
      rw [← lintegral_tsum (fun k => ((hF k).indicator (hS k)).aemeasurable)]
      apply lintegral_congr
      intro v
      rw [tsum_eq_single (N v)]
      · exact indicator_of_mem (show v ∈ S (N v) from rfl) _
      · intro k hk
        exact indicator_of_notMem (show v ∉ S k from hk.symm) _

private theorem measure_eq_of_Ioc_boxes {m : ℕ} (μ ν : Measure (Fin m → ℝ))
    [IsFiniteMeasure μ]
    (h : ∀ (l u : Fin m → ℝ), (∀ i, l i ≤ u i) →
      μ (univ.pi fun i => Ioc (l i) (u i)) = ν (univ.pi fun i => Ioc (l i) (u i))) :
    μ = ν := by
  let C : Set (Set ℝ) := {s | ∃ l u, l ≤ u ∧ s = Ioc l u}
  let B (n : ℕ) : Set ℝ := Ioc (-(n : ℝ)) n
  have hB (n : ℕ) : B n ∈ C := ⟨-(n : ℝ), n, by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], rfl⟩
  have hspan : ⋃ n, B n = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact ⟨n, (abs_lt.mp hn).1, (abs_lt.mp hn).2.le⟩
  have hC : IsPiSystem C := by
    rintro _ ⟨a, b, _, rfl⟩ _ ⟨c, d, _, rfl⟩ hs
    rw [Ioc_inter_Ioc] at hs ⊢
    exact ⟨_, _, (nonempty_Ioc.mp hs).le, rfl⟩
  have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom C := by
    rw [(BorelSpace.measurable_eq (α := ℝ)), borel_eq_generateFrom_Ioc_le]
    apply congrArg MeasurableSpace.generateFrom
    apply Set.ext
    intro s
    change (∃ l u : ℝ, l ≤ u ∧ Ioc l u = s) ↔ (∃ l u : ℝ, l ≤ u ∧ s = Ioc l u)
    exact ⟨fun ⟨l, u, h, e⟩ => ⟨l, u, h, e.symm⟩,
      fun ⟨l, u, h, e⟩ => ⟨l, u, h, e.symm⟩⟩
  let G : Set (Set (Fin m → ℝ)) := (univ.pi ·) '' (univ.pi fun _ => C)
  have hg : (inferInstance : MeasurableSpace (Fin m → ℝ)) = MeasurableSpace.generateFrom G := by
    change MeasurableSpace.pi = _
    rw [show MeasurableSpace.pi (m := fun _ : Fin m => (inferInstance : MeasurableSpace ℝ)) =
      MeasurableSpace.pi (m := fun _ : Fin m => MeasurableSpace.generateFrom C) from
        congrArg (fun t : MeasurableSpace ℝ => MeasurableSpace.pi (m := fun _ : Fin m => t)) hgen]
    exact generateFrom_pi_eq (fun _ => ⟨B, hB, hspan⟩)
  -- Expanding bounded cubes cover the product space.
  apply Measure.ext_of_generateFrom_of_iUnion G (fun n => univ.pi fun _ => B n) hg
    (IsPiSystem.pi fun _ => hC)
  · ext x
    simp only [mem_iUnion, mem_univ_pi, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (∑ i, |x i|)
    refine ⟨n, fun i => ?_⟩
    have hi : |x i| < n := (Finset.single_le_sum (fun j _ => abs_nonneg (x j))
      (Finset.mem_univ i)).trans_lt hn
    exact ⟨(abs_lt.mp hi).1, (abs_lt.mp hi).2.le⟩
  · intro n
    exact ⟨_, fun _ _ => hB n, rfl⟩
  · exact fun n => measure_ne_top μ _
  · rintro _ ⟨S, hS, rfl⟩
    choose l u hlu he using fun i => hS i (mem_univ i)
    simpa only [← he] using h l u hlu

private theorem prod_indicator_one {ι : Type*} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] [Decidable (∀ i, p i)] :
    (∏ i, if p i then (1 : ℝ) else 0) = if ∀ i, p i then 1 else 0 := by
  by_cases h : ∀ i, p i
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]

/-- The rectangle formula detrended_ordered_clock_mixed_Ioc extends to every
nonnegative measurable test supported on a bounded half-open cube. -/
theorem detrended_ordered_clock_mixed_measurable_cube (s : ℝ)
    (P : ProbabilityMeasure (ℕ → ℝ))
    (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
        (𝓝 (P.map (fun z (k : Fin (1 * r)) =>
          z (rank (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) - s ^ 2))))
    (a b : ℝ) (hab : a ≤ b) (m : ℕ)
    (f : (Fin m → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (hsupp : ∀ x, (¬ ∀ i, x i ∈ Ioc a b) → f x = 0) :
    let X := Fin 1 × ℝ
    let μ : Measure X := Measure.count.prod (volume.restrict (Ioi a))
    (∫⁻ v : ℕ → ℝ, (∑ e : Fin m ↪ Finset.range {i | a < v i}.ncard,
        f (fun i => v (e i))) ∂(P : Measure _)) =
      ∫⁻ v : Fin m → X, f (fun i => (v i).2) * ENNReal.ofReal
        (Matrix.of fun i j => physicalAirySpectralKernel 0 (v i).2 (v j).2).det
        ∂(Measure.pi fun _ => μ) := by
  classical
  intro X μ
  let ν := Measure.pi fun _ : Fin m => μ
  let y (v : Fin m → X) (i : Fin m) := (v i).2
  let K (v : Fin m → X) :=
    (Matrix.of fun i j => physicalAirySpectralKernel 0 (v i).2 (v j).2).det
  let L := rankedRayTupleMeasure (P : Measure _) a m
  let R := (ν.withDensity (ENNReal.ofReal ∘ K)).map y
  let box (l u : Fin m → ℝ) := univ.pi fun i => Ioc (l i) (u i)
  let Q := box (fun _ => a) (fun _ => b)
  have hm (l u) : MeasurableSet (box l u) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hy : Measurable y := Measurable.of_eval fun i => (measurable_pi_apply i).snd
  have hK : Measurable K := by
    simp only [K, Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    exact Finset.measurable_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_prod _ fun i _ =>
        measurable_physicalAiry_entry measurable_const
          ((measurable_pi_apply (X := fun _ : Fin m => X) (σ i)).snd)
          ((measurable_pi_apply (X := fun _ : Fin m => X) i).snd))
  have hKn (v) : 0 ≤ K v := by
    simpa only [K, y, physicalAirySpectralKernel, physicalAiryProfile, lt_self_iff_false,
      ite_false, zero_mul, Real.exp_zero, one_mul] using
      (physical_airy_one_time_gram (y v)).2.2.2
  -- Convert the real rectangle identity to equality of measure values.
  have hbox (l u) (hal : ∀ i, a ≤ l i) (hlu : ∀ i, l i ≤ u i) :
      L (box l u) = R (box l u) := by
    obtain ⟨hA, hD, hAD⟩ := detrended_ordered_clock_mixed_Ioc s P hP a l u hal hlu
    simp only [prod_indicator_one] at hA hD hAD
    dsimp only [L]
    rw [← lintegral_indicator_one (hm l u), lintegral_rankedRayTupleMeasure _ _ _ ((box l
      u).indicator 1)
      (Measurable.indicator measurable_one (hm l u))]
    rw [show R (box l u) = ∫⁻ v, (y ⁻¹' box l u).indicator (ENNReal.ofReal ∘ K) v ∂ν by
      rw [Measure.map_apply hy (hm l u), withDensity_apply _ ((hm l u).preimage hy),
        lintegral_indicator ((hm l u).preimage hy)]]
    have hA' := ofReal_integral_eq_lintegral_ofReal hA
      (ae_of_all _ fun v => Finset.sum_nonneg fun e _ => by split <;> norm_num)
    have hD' := ofReal_integral_eq_lintegral_ofReal hD
      (ae_of_all _ fun v => by
        change 0 ≤ (if ∀ i, (v i).2 ∈ Ioc (l i) (u i) then 1 else 0) * K v
        split <;> simp [hKn])
    refine Eq.trans ?_ (Eq.trans (hA'.symm.trans (congrArg ENNReal.ofReal hAD)) (hD'.trans ?_))
    · apply lintegral_congr
      intro v
      rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => by split <;> norm_num)]
      apply Finset.sum_congr rfl
      intro e _
      simp only [box, mem_univ_pi, indicator_apply]
      split <;> simp_all
    · apply lintegral_congr
      intro v
      simp only [indicator_apply, mem_preimage, box, mem_univ_pi, y, Function.comp_apply]
      split <;> simp_all [K]
  have hRt : R univ ≠ ∞ := by
    rw [Measure.map_apply hy MeasurableSet.univ, preimage_univ, withDensity_apply _
      MeasurableSet.univ,
      Measure.restrict_univ]
    change (∫⁻ v, ENNReal.ofReal (K v) ∂ν) ≠ ∞
    have hi : Integrable K ν := actual_clock_upper_ray_determinant_integrable a m
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hKn)]
    exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (L.restrict Q) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hbox _ _ (fun _ => le_rfl) (fun _
      => hab)]
    exact lt_of_le_of_lt (measure_mono (subset_univ _)) hRt.lt_top⟩
  -- The two restricted measures agree on the generating rectangles.
  have hQR : L.restrict Q = R.restrict Q := by
    apply measure_eq_of_Ioc_boxes
    intro l u _
    rw [Measure.restrict_apply (hm l u), Measure.restrict_apply (hm l u)]
    change L (box l u ∩ Q) = R (box l u ∩ Q)
    let l' i := max (l i) a
    let u' i := min (u i) b
    have he : box l u ∩ Q = box l' u' := by
      simp only [box, Q, ← pi_inter_distrib, Ioc_inter_Ioc, l', u']
    rw [he]
    by_cases h' : ∀ i, l' i ≤ u' i
    · exact hbox _ _ (fun _ => le_max_right _ _) h'
    · obtain ⟨i, hi⟩ := not_forall.mp h'
      have hempty : box l' u' = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hx' := (mem_univ_pi.mp hx) i
        exact hi (hx'.1.le.trans hx'.2)
      rw [hempty, measure_empty, measure_empty]
  -- A supported test has the same integral before and after restriction.
  have hcut : Q.indicator f = f := by
    funext x
    by_cases hx : x ∈ Q
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hsupp x (fun h => hx (mem_univ_pi.mpr h))]
  rw [← lintegral_rankedRayTupleMeasure _ _ _ f hf]
  change (∫⁻ x, f x ∂L) = _
  conv_lhs => rw [← hcut, lintegral_indicator (hm _ _), hQR,
    ← lintegral_indicator (hm _ _), hcut]
  dsimp only [R]
  rw [lintegral_map hf hy]
  change (∫⁻ v, (f ∘ y) v ∂ν.withDensity (ENNReal.ofReal ∘ K)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _
    (ENNReal.measurable_ofReal.comp hK) (hf.comp hy)]
  exact lintegral_congr fun v => mul_comm _ _

end PathLaws.DL
