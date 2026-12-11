/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module

public import LeanPool.FermiWindowDepletion
meta import LeanPoolLinters.Challenge

/-! # Fixed - body Fermi - window holes and depletion -/

challenge_pair

open C181Broader Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

public theorem problem_fixed_body_hard_hole_and_strict_shape :
    ∀ {d : ℕ} (_hd : 0 < d)
    (A : Set (PhysicalSpace d)) (_ac : IsCompact A) (_av : Convex ℝ A) (_ai : (interior
      A).Nonempty)
    (F : Fin 3 → Set (PhysicalSpace d)) (_fc : ∀ i, IsCompact (F i)) (_fv : ∀ i, Convex ℝ (F i))
    (_fi : ∀ i, (interior (F i)).Nonempty) (_sumF : F 2 = F 0 + F 1),
    let r := ((d : ℝ) + 1)⁻¹
    let J := physicalHardRate (d:=d)
    let hom := ∃ (b : ℝ) (v : PhysicalSpace d), 0 < b ∧ F 1 = physicalTranslate v (b • F 0)
    (∀ i, 0 < J A (F i) ∧ J A (F i) = J (F i) A) ∧
    (∀ (i : Fin 3) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → Set (PhysicalSpace d)) (finite : ∀ R : ℝ, ∀ ω, ((X ω) ∩ R • A).Finite),
      (∀ R : ℝ, 1 ≤ R → AEMeasurable (fun ω ↦ (finite R ω).toFinset.card) P) →
      (∀ R : ℝ, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal P
        (fun ω ↦ (finite R ω).toFinset) (volume.restrict (R • A)) (eq10AngularCountKernel (F
          i))) →
      (∀ R : ℝ, 1 ≤ R → 0 < P.real {ω | X ω ∩ R • A = ∅}) ∧
      Tendsto (fun R : ℝ ↦ -Real.log (P.real {ω | X ω ∩ R • A = ∅}) / R ^ (d + 1)) atTop (𝓝 (J A (F
        i)))) ∧
    (∀ i (u v : PhysicalSpace d) (b : ℝ), 0 < b →
      J (physicalTranslate u A) (physicalTranslate v (F i)) = J A (F i) ∧
      J A (b • F i) = b ^ (d + 1) * J A (F i) ∧ J (b • A) (F i) = b ^ (d + 1) * J A (F i)) ∧
    (∀ i (B : Set (PhysicalSpace d)), IsCompact B → Convex ℝ B → (interior B).Nonempty → A ⊆ B →
      J A (F i) ≤ J B (F i) ∧ J (F i) A ≤ J (F i) B) ∧
    (∀ i (M : PhysicalSpace d ≃L[ℝ] PhysicalSpace d),
      J (M '' A) ((physicalInverseTranspose M) '' F i) = J A (F i)) ∧
    ((J A (F 0)) ^ r + (J A (F 1)) ^ r ≤ (J A (F 2)) ^ r ∧
      (J (F 0) A) ^ r + (J (F 1) A) ^ r ≤ (J (F 2) A) ^ r) ∧
    (((J A (F 0)) ^ r + (J A (F 1)) ^ r = (J A (F 2)) ^ r ↔ hom) ∧
      ((J (F 0) A) ^ r + (J (F 1) A) ^ r = (J (F 2) A) ^ r ↔ hom)) :=
  _root_.C181Broader.fixed_body_hard_hole_and_strict_shape

public theorem problem_eq16_actual_original_theorem2_with_limits :
    ∀ {d : ℕ} (_hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (ha : IsCompact A) (hf : IsCompact F)
    (_ca : Convex ℝ A) (_cf : Convex ℝ F)
    (_ia : (interior A).Nonempty) (_ifreq : (interior F).Nonempty)
    (Ω : ℝ → Type*) [∀ R, MeasurableSpace (Ω R)]
    (P : ∀ R, Measure (Ω R)) (S : ∀ R, Ω R → Finset (PhysicalSpace d))
    (_hS : ∀ R, 1 ≤ R → AEMeasurable (fun ω => (S R ω).card) (P R))
    (_law : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (P R) (S R)
      (volume.restrict (R • A)) (eq10AngularCountKernel F)),
    let ν := volume.real A * volume.real F / (2 * Real.pi) ^ d
    let ρ (R : ℝ) := Measure.map (fun ω => (S R ω).card) (P R)
    ∃ (g : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (C : ℝ),
      0 < C ∧ (∀ R : ℝ, 1 ≤ R → IsEq14NativeFiniteProfileAt A F ha hf R (g R)) ∧
      Antitone h ∧ (∀ t, h t ∈ Icc (0 : ℝ) (2 * ν)) ∧ (∀ t, C ≤ t → h t = 0) ∧
      (∀ t, ContinuousWithinAt h (Ici t) t) ∧ h 0 = ν ∧
      (∀ n : ℕ,
        let hard (R : ℝ) :=
          -Real.log (eq10AngularSeries (eq14NativePowerBody F n) (R • eq14NativePowerBody A n) 0) /
            R ^ (eq14NativePowerDim d n + 1)
        let moment := ∫ t in Ioi (0 : ℝ), (h t) ^ (n + 1)
        moment = limUnder atTop hard ∧ Tendsto hard atTop (𝓝 moment)) ∧
      (∀ t : ℝ, 0 < t → ContinuousAt h t → Tendsto (fun R : ℝ => g R t) atTop (𝓝 (h t))) ∧
      (∀ p : ℝ, 0 < p → Tendsto (fun R : ℝ => ∫ t in Ioi (0 : ℝ), |g R t - h t|^p) atTop (𝓝 0)) ∧
      (∀ (k : ℝ → ℕ) {x : ℝ}, 0 ≤ x → x < ν →
        Tendsto (fun R : ℝ => (k R : ℝ) / R ^ d) atTop (𝓝 x) →
        Tendsto (fun R : ℝ => -Real.log ((ρ R).real {k R}) / R ^ (d + 1)) atTop
          (𝓝 (eq15NativeDepletionRate h x)) ∧
        Tendsto (fun R : ℝ => -Real.log ((ρ R).real (Iic (k R))) / R ^ (d + 1)) atTop
          (𝓝 (eq15NativeDepletionRate h x))) ∧
      (∀ u ≥ 0,
        Tendsto (fun R : ℝ => -Real.log (∫ n : ℕ, Real.exp (-u * R * (n : ℝ)) ∂ρ R) /
          R ^ (d + 1)) atTop (𝓝 (eq16NativeNegativePressure h u)) ∧
        cor3ActualPressure A F u = eq16NativeNegativePressure h u) ∧
      (∀ x ≥ 0, IsLUB ((fun u : ℝ => eq16NativeNegativePressure h u - u * x) '' Ici 0)
        (eq15NativeDepletionRate h x)) ∧
      ContinuousOn (eq15NativeDepletionRate h) (Ici 0) ∧
      ConvexOn ℝ (Ici 0) (eq15NativeDepletionRate h) ∧
      AntitoneOn (eq15NativeDepletionRate h) (Ici 0) ∧
      (∀ x ∈ Ico (0 : ℝ) ν, 0 < eq15NativeDepletionRate h x) ∧
      eq15NativeDepletionRate h 0 = limUnder atTop (fun R : ℝ =>
        -Real.log (eq10AngularSeries F (R • A) 0) / R ^ (d + 1)) ∧
      eq15NativeDepletionRate h ν = 0 :=
  _root_.C181Broader.eq16_actual_original_theorem2_with_limits

public theorem problem_eq14_canonical_profile_unique_for_any_caps :
    ∀ (B C D : ℝ) (f g : ℝ → ℝ)
    (_hf : Antitone f) (_hg : Antitone g)
    (_hfB : ∀ t, f t ∈ Icc (0 : ℝ) B) (_hgB : ∀ t, g t ∈ Icc (0 : ℝ) B)
    (_rf : ∀ t, ContinuousWithinAt f (Ici t) t)
    (_rg : ∀ t, ContinuousWithinAt g (Ici t) t)
    (_hsf : ∀ t, C ≤ t → f t = 0) (_hsg : ∀ t, D ≤ t → g t = 0)
    (_hMom : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ), (f t) ^ (n + 1)) = ∫ t in Ioi (0 : ℝ), (g t) ^ (n + 1)),
    ∀ t : ℝ, 0 ≤ t → f t = g t :=
  _root_.C181Broader.eq14_canonical_profile_unique_for_any_caps

public theorem problem_cor3_actual_pressure_and_depletion_dual :
    ∀ {d : ℕ} (_hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (_cA : Convex ℝ A) (_cF : Convex ℝ F)
    (_iA : (interior A).Nonempty) (_iF : (interior F).Nonempty),
    let ν := volume.real A * volume.real F / (2 * Real.pi) ^ d
    ∃ (g : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (C : ℝ),
      0 < C ∧
      (∀ R, 1 ≤ R → IsEq14NativeFiniteProfileAt A F hA hF R (g R)) ∧
      Antitone h ∧ (∀ t, 0 ≤ h t ∧ h t ≤ 2 * ν) ∧ (∀ t, C ≤ t → h t = 0) ∧
      (∀ t, ContinuousWithinAt h (Ici t) t) ∧ h 0 = ν ∧
      Tendsto (fun R : ℝ ↦ ∫ t in Ioi (0 : ℝ), |g R t - h t|) atTop (𝓝 0) ∧
      (∀ u ≥ 0, Tendsto (fun R : ℝ ↦ -Real.log
        (eq10AngularSeries F (R • A) (Real.exp (-u * R))) / R ^ (d + 1))
          atTop (𝓝 (cor3ActualPressure A F u)) ∧
        cor3ActualPressure A F u = eq16NativeNegativePressure h u) ∧
      (∀ u > 0, 0 < cor3ActualPressure A F u) ∧
      (∀ x ≥ 0, IsLUB ((fun u ↦ cor3ActualPressure A F u - u * x) '' Ici 0)
        (eq15NativeDepletionRate h x)) ∧
      (∀ x ≥ 0, ∃ u ∈ Icc 0 C,
        eq15NativeDepletionRate h x = cor3ActualPressure A F u - u * x) :=
  _root_.C181Broader.cor3_actual_pressure_and_depletion_dual

public theorem problem_eq21_actual_native_pressure_bm :
    ∀ {d : ℕ} (_hd : 0 < d)
    (A F G : Set (PhysicalSpace d)) (_hA : IsCompact A) (_cA : Convex ℝ A)
    (_iA : (interior A).Nonempty) (_hF : IsCompact F) (_cF : Convex ℝ F)
    (_iF : (interior F).Nonempty) (_hG : IsCompact G) (_cG : Convex ℝ G)
    (_iG : (interior G).Nonempty) {u v : ℝ} (_hu : 0 < u) (_hv : 0 < v),
    let e := ((d : ℝ) + 1)⁻¹
    ((cor3ActualPressure A F u) ^ e + (cor3ActualPressure A G v) ^ e ≤ (cor3ActualPressure A (F +
      G)
      (u + v)) ^ e) ∧
    ((¬ ∃ (t : PhysicalSpace d) (b : ℝ), 0 < b ∧ G = (fun x ↦ b • x + t) '' F) →
      (cor3ActualPressure A F u) ^ e + (cor3ActualPressure A G v) ^ e < (cor3ActualPressure A (F
        + G)
        (u + v)) ^ e) :=
  _root_.C181Broader.eq21_actual_native_pressure_bm

public theorem problem_eq21_actual_native_spatial_pressure_bm :
    ∀ {d : ℕ} (_hd : 0 < d)
    (A B F : Set (PhysicalSpace d)) (_hA : IsCompact A) (_cA : Convex ℝ A)
    (_iA : (interior A).Nonempty) (_hB : IsCompact B) (_cB : Convex ℝ B)
    (_iB : (interior B).Nonempty) (_hF : IsCompact F) (_cF : Convex ℝ F)
    (_iF : (interior F).Nonempty) {u v : ℝ} (_hu : 0 < u) (_hv : 0 < v),
    let e := ((d : ℝ) + 1)⁻¹
    ((cor3ActualPressure A F u) ^ e + (cor3ActualPressure B F v) ^ e ≤
      (cor3ActualPressure (A + B) F (u + v)) ^ e) ∧
    ((¬ ∃ (t : PhysicalSpace d) (b : ℝ), 0 < b ∧ B = (fun x ↦ b • x + t) '' A) →
      (cor3ActualPressure A F u) ^ e + (cor3ActualPressure B F v) ^ e <
        (cor3ActualPressure (A + B) F (u + v)) ^ e) :=
  _root_.C181Broader.eq21_actual_native_spatial_pressure_bm

public theorem problem_eq22_actual_canonical_pressure_scale :
    ∀ {d : ℕ} (_hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (_hA : IsCompact A) (_cA : Convex ℝ A)
    (_iA : (interior A).Nonempty) (_hF : IsCompact F) (_cF : Convex ℝ F)
    (_iF : (interior F).Nonempty) {b u : ℝ} (_hb : 0 < b) (_hu : 0 ≤ u),
    cor3ActualPressure A (b • F) (b * u) = b ^ (d + 1) * cor3ActualPressure A F u ∧
    cor3ActualPressure (b • A) F (b * u) = b ^ (d + 1) * cor3ActualPressure A F u :=
  _root_.C181Broader.eq22_actual_canonical_pressure_scale

public theorem problem_cor3_actual_observed_symmetral_strict :
    ∀ {d : ℕ} (_hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (_hA : IsCompact A) (_cA : Convex ℝ A)
    (_iA : (interior A).Nonempty) (_hF : IsCompact F) (_cF : Convex ℝ F)
    (_iF : (interior F).Nonempty)
    (_hn : ¬ ∃ t : PhysicalSpace d, -F = (fun x ↦ x + t) '' F)
    (Ω₁ Ω₂ : ℝ → Type*) [∀ R, MeasurableSpace (Ω₁ R)] [∀ R, MeasurableSpace (Ω₂ R)]
    (P₁ : ∀ R, Measure (Ω₁ R)) (S₁ : ∀ R, Ω₁ R → Finset (PhysicalSpace d))
    (P₂ : ∀ R, Measure (Ω₂ R)) (S₂ : ∀ R, Ω₂ R → Finset (PhysicalSpace d))
    (_m₁ : ∀ R, 1 ≤ R → AEMeasurable (fun ω ↦ (S₁ R ω).card) (P₁ R))
    (_m₂ : ∀ R, 1 ≤ R → AEMeasurable (fun ω ↦ (S₂ R ω).card) (P₂ R))
    (_D₁ : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (P₁ R) (S₁ R)
      (volume.restrict (R • A)) (eq10AngularCountKernel F))
    (_D₂ : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (P₂ R) (S₂ R)
      (volume.restrict (R • A)) (eq10AngularCountKernel (cor3NativeSymmetral F)))
    (k₁ k₂ : ℝ → ℕ) {x : ℝ} (_hx : 0 ≤ x) (_hxν : x < volume.real A * volume.real F / (2 *
      Real.pi) ^ d)
    (_t₁ : Tendsto (fun R : ℝ ↦ (k₁ R : ℝ) / R ^ d) atTop (𝓝 x))
    (_t₂ : Tendsto (fun R : ℝ ↦ (k₂ R : ℝ) / R ^ d) atTop (𝓝 x)),
    let ρ₁ (R : ℝ) := Measure.map (fun ω ↦ (S₁ R ω).card) (P₁ R)
    let ρ₂ (R : ℝ) := Measure.map (fun ω ↦ (S₂ R ω).card) (P₂ R)
    let I := cor3ActualDepletionRate A F x
    let J := cor3ActualDepletionRate A (cor3NativeSymmetral F) x
    I < J ∧
      Tendsto (fun R : ℝ ↦ -Real.log ((ρ₁ R).real {k₁ R}) / R ^ (d + 1)) atTop (𝓝 I) ∧
      Tendsto (fun R : ℝ ↦ -Real.log ((ρ₁ R).real (Iic (k₁ R))) / R ^ (d + 1)) atTop (𝓝 I) ∧
      Tendsto (fun R : ℝ ↦ -Real.log ((ρ₂ R).real {k₂ R}) / R ^ (d + 1)) atTop (𝓝 J) ∧
      Tendsto (fun R : ℝ ↦ -Real.log ((ρ₂ R).real (Iic (k₂ R))) / R ^ (d + 1)) atTop (𝓝 J) :=
  _root_.C181Broader.cor3_actual_observed_symmetral_strict

public theorem problem_cor3_actual_spherical_sea_width_ball_observed :
    ∀ {d : ℕ} (_hd : 0 < d)
    (A : Set (PhysicalSpace d)) (_hA : IsCompact A) (_cA : Convex ℝ A)
    (_iA : (interior A).Nonempty) (b : PhysicalSpace d) {r x : ℝ} (_hr : 0 < r) (_hx : 0 ≤ x)
    (_hxν : x < volume.real A * volume.real (Metric.closedBall b r) / (2 * Real.pi) ^ d)
    (Ω Ξ : ℝ → Type*) [∀ R, MeasurableSpace (Ω R)] [∀ R, MeasurableSpace (Ξ R)]
    (P : ∀ R, Measure (Ω R)) (Q : ∀ R, Measure (Ξ R))
    (S : ∀ R, Ω R → Finset (PhysicalSpace d)) (T : ∀ R, Ξ R → Finset (PhysicalSpace d))
    (_hS : ∀ R, 1 ≤ R → AEMeasurable (fun ω ↦ (S R ω).card) (P R))
    (_hT : ∀ R, 1 ≤ R → AEMeasurable (fun ω ↦ (T R ω).card) (Q R))
    (_lawS : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (P R) (S R)
      (volume.restrict (R • A)) (eq10AngularCountKernel (Metric.closedBall b r)))
    (_lawT : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (Q R) (T R)
      (volume.restrict (R • cor3NativeWidthBall A)) (eq10AngularCountKernel (Metric.closedBall b
        r)))
    (k : ℝ → ℕ) (_hk : Tendsto (fun R : ℝ ↦ (k R : ℝ) / R ^ d) atTop (𝓝 x)),
    let F := Metric.closedBall b r
    let B := cor3NativeWidthBall A
    let IA := cor3ActualDepletionRate A F x
    let IB := cor3ActualDepletionRate B F x
    let ρA (R : ℝ) := Measure.map (fun ω ↦ (S R ω).card) (P R)
    let ρB (R : ℝ) := Measure.map (fun ω ↦ (T R ω).card) (Q R)
    x < volume.real B * volume.real F / (2 * Real.pi) ^ d ∧ IA ≤ IB ∧
    ((¬ ∃ (a : PhysicalSpace d) (s : ℝ), 0 < s ∧ A = Metric.closedBall a s) → IA < IB) ∧
    Tendsto (fun R : ℝ ↦ -Real.log ((ρA R).real {k R}) / R ^ (d + 1)) atTop (𝓝 IA) ∧
    Tendsto (fun R : ℝ ↦ -Real.log ((ρA R).real (Iic (k R))) / R ^ (d + 1)) atTop (𝓝 IA) ∧
    Tendsto (fun R : ℝ ↦ -Real.log ((ρB R).real {k R}) / R ^ (d + 1)) atTop (𝓝 IB) ∧
    Tendsto (fun R : ℝ ↦ -Real.log ((ρB R).real (Iic (k R))) / R ^ (d + 1)) atTop (𝓝 IB) :=
  _root_.C181Broader.cor3_actual_spherical_sea_width_ball_observed
