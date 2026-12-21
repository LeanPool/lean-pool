/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryFredholmClockConcat

/-! # Airy fredholm gap mixing -/

@[expose] public section

namespace PathLaws
open Filter MeasureTheory Set
open scoped Topology

/-- The two-endpoint thinning of the physical Airy spectral kernel, using the
clock convention of `tendsto_physicalAiry_fredholm_time_separation`. -/
noncomputable def physicalAiryGapKernel {k : ℕ} (t h : Fin k → ℝ)
    (x y : Fin k × ℝ) : ℝ :=
  if h x.1 < x.2 ∧ h y.1 < y.2 then
    physicalAirySpectralKernel (t y.1 - t x.1) x.2 y.2 else 0

 /-- The thinned kernel is jointly measurable, by the contour-integral
measurability argument in `tendsto_physicalAiry_fredholm_time_separation`. -/
theorem measurable_physicalAiryGapKernel {k : ℕ} (t h : Fin k → ℝ) :
    Measurable (fun p : (Fin k × ℝ) × (Fin k × ℝ) =>
      physicalAiryGapKernel t h p.1 p.2) := by
  -- The two branches are integrals of jointly measurable contour profiles.
  let d := fun p : (Fin k × ℝ) × (Fin k × ℝ) => t p.2.1 - t p.1.1
  have hd : Measurable d := ((measurable_of_finite t).comp
    (measurable_fst.comp measurable_snd)).sub ((measurable_of_finite t).comp
    (measurable_fst.comp measurable_fst))
  have hu : Measurable (fun p : (Fin k × ℝ) × (Fin k × ℝ) => p.1.2) :=
    measurable_snd.comp measurable_fst
  have hv : Measurable (fun p : (Fin k × ℝ) × (Fin k × ℝ) => p.2.2) :=
    measurable_snd.comp measurable_snd
  have hm := measurable_physicalAiry_entry hd hu hv
  -- Thinning retains an entry exactly when both endpoints exceed their thresholds.
  have hmask : MeasurableSet {p : (Fin k × ℝ) × (Fin k × ℝ) |
      h p.1.1 < p.1.2 ∧ h p.2.1 < p.2.2} :=
    (measurableSet_lt ((measurable_of_finite h).comp
      (measurable_fst.comp measurable_fst)) hu).inter
    (measurableSet_lt ((measurable_of_finite h).comp
      (measurable_fst.comp measurable_snd)) hv)
  exact hm.ite hmask measurable_const

/-- On every real baseline, the literal masked determinant coefficients are
integrable and absolutely summable, by `physicalAirySpectralKernel_shared_bound`
and `summable_abs_fredholm_coefficients`. -/
theorem physicalAiryGap_coefficients_integrable_summable {k : ℕ}
    (t h : Fin k → ℝ) (a : ℝ) :
    (∀ m, Integrable (fun x : Fin m → Fin k × ℝ =>
      (Matrix.of fun i j => physicalAiryGapKernel t h (x i) (x j)).det)
      (Measure.pi fun _ => (Measure.count : Measure (Fin k)).prod (volume.restrict (Ioi a)))) ∧
    Summable (fun m : ℕ => |(-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → Fin k × ℝ,
        (Matrix.of fun i j => physicalAiryGapKernel t h (x i) (x j)).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin k)).prod (volume.restrict (Ioi a)))|)
          := by
  classical
  -- Use the within-block clock-gap bound with no clocks in the second block.
  obtain ⟨δ, hδ, _, hgap, _⟩ := exists_airy_clock_gap t (fun _ : Fin 0 => 0)
  -- The shared contour bound supplies a separable envelope on the whole baseline.
  let c := δ / 4
  have hc : 0 < c := by dsimp [c]; linarith
  obtain ⟨B, hB, hentry⟩ := physicalAirySpectralKernel_shared_bound hc
    (show 2*c < δ by dsimp [c]; linarith)
  let μ : Measure (Fin k × ℝ) := (Measure.count : Measure (Fin k)).prod (volume.restrict (Ioi a))
  let w := fun x : Fin k × ℝ => Real.exp (-c*x.2)
  have hwpos (x) : 0 < w x := Real.exp_pos _
  have hhalf : IntegrableOn (fun x : ℝ => Real.exp (-c*x)^2) (Ioi a) := by
    convert integrableOn_exp_mul_Ioi (show -2*c < 0 by linarith) a using 1
    ext x
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hw : Integrable (fun x => w x ^ 2) μ := by
    simpa only [μ, w, one_mul] using
      (integrable_const (μ := (Measure.count : Measure (Fin k))) (1 : ℝ)).mul_prod hhalf
  have hbound (x y : Fin k × ℝ) : |physicalAiryGapKernel t h x y| ≤ B * w x * w y := by
    -- The thinning mask either keeps the bounded entry or makes it zero.
    by_cases hm : h x.1 < x.2 ∧ h y.1 < y.2
    · simpa only [physicalAiryGapKernel, ite_eq_left hm, w] using hentry _ _ _ (hgap x.1 y.1)
    · simp only [physicalAiryGapKernel, ite_eq_right hm, abs_zero]
      exact mul_nonneg (mul_nonneg hB (hwpos x).le) (hwpos y).le
  -- Integrate the determinant and sum its Hadamard majorant.
  exact summable_abs_fredholm_coefficients μ _ (measurable_physicalAiryGapKernel t h)
    w hwpos hw B hB hbound

/-- The literal masked Fredholm expansion on the labeled half-line, as in
`tendsto_physicalAiry_fredholm_time_separation`. -/
noncomputable def physicalAiryGapSeries {k : ℕ} (t h : Fin k → ℝ) (a : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
    ∫ x : Fin m → Fin k × ℝ,
      (Matrix.of fun i j => physicalAiryGapKernel t h (x i) (x j)).det
      ∂(Measure.pi fun _ => (Measure.count : Measure (Fin k)).prod
        (volume.restrict (Ioi a)))

/-- A common shift cancels from every clock difference in the masked kernel,
by the convention in `tendsto_physicalAiry_fredholm_time_separation`. -/
theorem physicalAiryGapKernel_shift {k : ℕ} (t h : Fin k → ℝ) (r : ℝ) :
    physicalAiryGapKernel (fun i => t i + r) h = physicalAiryGapKernel t h := by
  funext x y
  unfold physicalAiryGapKernel
  -- The common offset cancels: (t y.1 + r) - (t x.1 + r) = t y.1 - t x.1.
  congr 2; ring

/-- A common clock shift leaves the masked Fredholm series unchanged, by
`physicalAiryGapKernel_shift` and the clock convention in
`tendsto_physicalAiry_fredholm_time_separation`. -/
theorem physicalAiryGapSeries_shift {k : ℕ} (t h : Fin k → ℝ) (a r : ℝ) :
    physicalAiryGapSeries (fun i => t i + r) h a = physicalAiryGapSeries t h a := by
  unfold physicalAiryGapSeries
  rw [physicalAiryGapKernel_shift]

/-- The concatenated gap expansion factors as the second block recedes. The
coordinate change is `integral_fredholmClockConcat_coefficient`, and the limit
is `tendsto_physicalAiry_fredholm_time_separation`. -/
theorem tendsto_physicalAiryGapSeries_concat {k l : ℕ}
    (t : Fin k → ℝ) (s : Fin l → ℝ) (h : Fin k → ℝ) (g : Fin l → ℝ)
    (a : ℝ) (ha : ∀ i, a ≤ h i) (hg : ∀ j, a ≤ g j) :
    (∀ m, Integrable (fun x : Fin m → Fin k × ℝ =>
      (Matrix.of fun i j => physicalAiryGapKernel t h (x i) (x j)).det)
      (Measure.pi fun _ => (Measure.count : Measure (Fin k)).prod (volume.restrict (Ioi a)))) ∧
    (∀ m, Integrable (fun x : Fin m → Fin l × ℝ =>
      (Matrix.of fun i j => physicalAiryGapKernel s g (x i) (x j)).det)
      (Measure.pi fun _ => (Measure.count : Measure (Fin l)).prod (volume.restrict (Ioi a)))) ∧
    (∀ᶠ n : ℕ in atTop, ∀ m, Integrable (fun x : Fin m → Fin (k+l) × ℝ =>
      (Matrix.of fun i j => physicalAiryGapKernel
        (Fin.append t (fun j => s j + n)) (Fin.append h g) (x i) (x j)).det)
      (Measure.pi fun _ => (Measure.count : Measure (Fin (k+l))).prod (volume.restrict (Ioi a)))) ∧
    Tendsto (fun n : ℕ => physicalAiryGapSeries
      (Fin.append t (fun j => s j + n)) (Fin.append h g) a)
      atTop (𝓝 (physicalAiryGapSeries t h a * physicalAiryGapSeries s g a)) := by
  classical
  let X := Fin k × ℝ
  let Y := Fin l × ℝ
  let K (r : ℝ) (x y : X ⊕ Y) :=
    @ite ℝ ((Sum.elim (fun x : X => h x.1 < x.2) (fun y : Y => g y.1 < y.2) x) ∧
       (Sum.elim (fun x : X => h x.1 < x.2) (fun y : Y => g y.1 < y.2) y)) (Classical.propDecidable
         _)
      (physicalAirySpectralKernel
        (Sum.elim (fun x : X => t x.1) (fun y : Y => s y.1 + r) y -
         Sum.elim (fun x : X => t x.1) (fun y : Y => s y.1 + r) x)
        (Sum.elim Prod.snd Prod.snd x) (Sum.elim Prod.snd Prod.snd y)) 0
  have hel (i : Fin k) (u : ℝ) : fredholmClockConcat k l (.inl (i, u)) = (finSumFinEquiv (.inl i),
    u) := rfl
  have her (i : Fin l) (u : ℝ) : fredholmClockConcat k l (.inr (i, u)) = (finSumFinEquiv (.inr i),
    u) := rfl
  have hk (r : ℝ) (x y : X ⊕ Y) :
      physicalAiryGapKernel (Fin.append t (fun j => s j + r))
        (Fin.append h g) (fredholmClockConcat k l x) (fredholmClockConcat k l y) = K r x y := by
    -- The tag equivalence preserves height; append's named equations select each block.
    rcases x with ⟨i, u⟩ | ⟨i, u⟩ <;> rcases y with ⟨j, v⟩ | ⟨j, v⟩
    · simp only [hel, physicalAiryGapKernel, Fin.append_left,
        finSumFinEquiv_apply_left, K, Sum.elim_inl]
      split <;> rename_i hh <;> simp [hh]
    · simp only [hel, her, physicalAiryGapKernel, Fin.append_left,
        Fin.append_right, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        K, Sum.elim_inl, Sum.elim_inr]
      split <;> rename_i hh <;> simp [hh]
    · simp only [her, hel, physicalAiryGapKernel, Fin.append_right,
        Fin.append_left, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
        K, Sum.elim_inl, Sum.elim_inr]
      split <;> rename_i hh <;> simp [hh]
    · simp only [her, physicalAiryGapKernel, Fin.append_right,
        finSumFinEquiv_apply_right, K, Sum.elim_inr]
      split <;> rename_i hh <;> simp [hh]
  have hsep := tendsto_physicalAiry_fredholm_time_separation t s a a h g ha hg
    (fun n : ℕ => (n : ℝ)) tendsto_natCast_atTop_atTop
  have hleft : (fun x y : X => K 0 (.inl x) (.inl y)) = physicalAiryGapKernel t h := by
    funext x y
    simp [K, physicalAiryGapKernel]
  have hright : (fun x y : Y => K 0 (.inr x) (.inr y)) = physicalAiryGapKernel s g := by
    funext x y
    simp [K, physicalAiryGapKernel]
  -- The left and right diagonal block expansions are the original gap series.
  have hleftSeries : (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X, (Matrix.of fun i j => K 0 (.inl (x i)) (.inl (x j))).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin k)).prod (volume.restrict (Ioi a)))) =
      physicalAiryGapSeries t h a := by
    simp only [physicalAiryGapSeries, ← hleft]
    rfl
  have hrightSeries : (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → Y, (Matrix.of fun i j => K 0 (.inr (x i)) (.inr (x j))).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin l)).prod (volume.restrict (Ioi a)))) =
      physicalAiryGapSeries s g a := by
    simp only [physicalAiryGapSeries, ← hright]
    rfl
  -- Every concatenated determinant is integrable, including at time zero.
  have hint (n m : ℕ) := (physicalAiryGap_coefficients_integrable_summable
    (Fin.append t (fun j => s j + n)) (Fin.append h g) a).1 m
  -- The coordinate equivalence transports integrability and identifies each tagged coefficient.
  have hcoefficient (n m : ℕ) :
      (∫ x : Fin m → Fin (k+l) × ℝ,
        (Matrix.of fun i j => physicalAiryGapKernel
          (Fin.append t (fun j => s j + n)) (Fin.append h g)
          (x i) (x j)).det ∂(Measure.pi fun _ =>
            (Measure.count : Measure (Fin (k+l))).prod (volume.restrict (Ioi a)))) =
      ∫ z : Fin m → X ⊕ Y, (Matrix.of fun i j => K n (z i) (z j)).det
        ∂(Measure.pi fun _ => ((Measure.count : Measure (Fin k)).prod
          (volume.restrict (Ioi a))).map Sum.inl +
          ((Measure.count : Measure (Fin l)).prod (volume.restrict (Ioi a))).map Sum.inr) := by
    have hcoordinate := integral_fredholmClockConcat_coefficient (m := m) (volume.restrict (Ioi a))
      (physicalAiryGapKernel (Fin.append t (fun j => s j + n))
        (Fin.append h g))
    -- The global coefficient lemma supplies integrability on the concatenated domain.
    have htransport := hcoordinate.2 (hint n m)
    -- Change coordinates through `fredholmClockConcat`, then identify each tagged entry.
    rw [← htransport]
    simp only [hk]
    rfl
  -- Summing the coefficient identities gives the tagged series at every index.
  have htaggedSeries (n : ℕ) : physicalAiryGapSeries
      (Fin.append t (fun j => s j + n)) (Fin.append h g) a =
      ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
        ∫ z : Fin m → X ⊕ Y, (Matrix.of fun i j => K n (z i) (z j)).det
          ∂(Measure.pi fun _ => ((Measure.count : Measure (Fin k)).prod (volume.restrict (Ioi
            a))).map Sum.inl +
            ((Measure.count : Measure (Fin l)).prod (volume.restrict (Ioi a))).map Sum.inr) := by
    unfold physicalAiryGapSeries
    apply tsum_congr
    intro m
    rw [hcoefficient n m]
  refine ⟨(physicalAiryGap_coefficients_integrable_summable t h a).1,
    (physicalAiryGap_coefficients_integrable_summable s g a).1, ?_, ?_⟩
  · -- Transport eventual tagged integrability through the same coordinate equivalence.
    apply Filter.Eventually.mono hsep.2.2.1
    intro n hn m
    have hcoordinate := integral_fredholmClockConcat_coefficient (m := m) (volume.restrict (Ioi a))
      (physicalAiryGapKernel (Fin.append t (fun j => s j + n))
        (Fin.append h g))
    have hfun : (fun z : Fin m → X ⊕ Y =>
        (Matrix.of fun i j => K n (z i) (z j)).det) =
      (fun z : Fin m → X ⊕ Y =>
        (Matrix.of fun i j => physicalAiryGapKernel
          (Fin.append t (fun j => s j + n)) (Fin.append h g)
          (fredholmClockConcat k l (z i)) (fredholmClockConcat k l (z j))).det) := by
      funext z
      congr 1
      funext i j
      exact (hk n (z i) (z j)).symm
    exact hcoordinate.1.mp (hfun ▸ hn m)
  · -- Apply time separation after identifying its tagged and diagonal block series.
    have hlim : Tendsto (fun n : ℕ => ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ z : Fin m → X ⊕ Y, (Matrix.of fun i j => K n (z i) (z j)).det
        ∂(Measure.pi fun _ => ((Measure.count : Measure (Fin k)).prod (volume.restrict (Ioi a))).map
          Sum.inl +
          ((Measure.count : Measure (Fin l)).prod (volume.restrict (Ioi a))).map Sum.inr)) atTop
      (𝓝 (physicalAiryGapSeries t h a * physicalAiryGapSeries s g a)) := by
      rw [← hleftSeries, ← hrightSeries]
      convert hsep.2.2.2 using 1
    exact hlim.congr' (Filter.Eventually.of_forall fun n => (htaggedSeries n).symm)

end PathLaws
