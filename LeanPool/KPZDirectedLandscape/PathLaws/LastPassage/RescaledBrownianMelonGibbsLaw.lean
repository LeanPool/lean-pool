/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelonGibbs

/-! # Normalization of the rescaled Brownian melon block law -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- The DOV affine window map preserves the acceptance mass of the descending
bridge restriction, by `rescaledMelonRestrictedBridges`. -/
theorem rescaledMelonOrderMass (N : ℕ) (I : Finset (Fin (N + 1)))
    (n : ℕ+) {L R : ℝ} (hLR : L < R) (u v : ℝ) :
    let q : ℝ≥0 := ⟨2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (R - L), by positivity⟩
    let hq : 0 < q := by exact_mod_cast (show 0 < (q : ℝ) by change 0 < 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
      * (R - L); positivity)
    ∀ o : Polymer.OCY.InteriorBlockObservation I q 0 q,
    let e := rescaledMelonWindowObservationEquiv N I n hLR u v
    let F := Measure.pi fun i =>
      (brownianBridgeLaw (show (0 : ℝ) < q from hq)
        (Polymer.OCY.interiorBlockEndpoints hq (le_refl q) o i).1
        (Polymer.OCY.interiorBlockEndpoints hq (le_refl q) o i).2 standardWienerPathLaw :
        Measure C(Set.Icc (0 : ℝ) (q : ℝ), ℝ))
    let G := Measure.pi fun i =>
      (brownianBridgeLaw hLR ((e o).1 i ⟨L, Or.inl le_rfl, le_rfl, hLR.le⟩)
        ((e o).1 i ⟨R, Or.inr le_rfl, hLR.le, le_rfl⟩) standardWienerPathLaw :
        Measure C(Set.Icc L R, ℝ))
    F {z | melonBlockInteriorOrder (le_refl q) o z} =
      G {z | rescaledMelonSpatialOrder (e o) z} := by
  intro q hq o e F G
  -- Evaluate the transported restricted measures on the whole window space.
  have h := congrArg (fun μ : Measure ({i // i ∈ I} → C(Set.Icc L R, ℝ)) => μ Set.univ)
    (rescaledMelonRestrictedBridges N I n hLR u v o)
  rw [Measure.map_apply (rescaledMelonWindowSelectedEquiv N I n L R u v hLR).measurable
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Set.univ_inter] at h
  exact h

/-- The normalized descending bridge restriction is carried to the normalized
spatial restriction, using `rescaledMelonRestrictedBridges` and
`rescaledMelonOrderMass`. -/
theorem rescaledMelonNormalizedRestrictedBridges (N : ℕ) (I : Finset (Fin (N + 1)))
    (n : ℕ+) {L R : ℝ} (hLR : L < R) (u v : ℝ) :
    let q : ℝ≥0 := ⟨2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (R - L), by positivity⟩
    let hq : 0 < q := by exact_mod_cast (show 0 < (q : ℝ) by change 0 < 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
      * (R - L); positivity)
    ∀ o : Polymer.OCY.InteriorBlockObservation I q 0 q,
    let e := rescaledMelonWindowObservationEquiv N I n hLR u v
    let f := rescaledMelonWindowSelectedEquiv N I n L R u v hLR
    let F := Measure.pi fun i =>
      (brownianBridgeLaw (show (0 : ℝ) < q from hq)
        (Polymer.OCY.interiorBlockEndpoints hq (le_refl q) o i).1
        (Polymer.OCY.interiorBlockEndpoints hq (le_refl q) o i).2 standardWienerPathLaw :
        Measure C(Set.Icc (0 : ℝ) (q : ℝ), ℝ))
    let G := Measure.pi fun i =>
      (brownianBridgeLaw hLR ((e o).1 i ⟨L, Or.inl le_rfl, le_rfl, hLR.le⟩)
        ((e o).1 i ⟨R, Or.inr le_rfl, hLR.le, le_rfl⟩) standardWienerPathLaw :
        Measure C(Set.Icc L R, ℝ))
    ((F {z | melonBlockInteriorOrder (le_refl q) o z})⁻¹ •
      F.restrict {z | melonBlockInteriorOrder (le_refl q) o z}).map f =
      (G {z | rescaledMelonSpatialOrder (e o) z})⁻¹ •
        G.restrict {z | rescaledMelonSpatialOrder (e o) z} := by
  intro q hq o e f F G
  -- Map the scalar multiple and substitute both the mass and restriction identities.
  rw [Measure.map_smul _ f.measurable.aemeasurable,
    rescaledMelonOrderMass N I n hLR u v o,
    rescaledMelonRestrictedBridges N I n hLR u v o]

private theorem compProd_map_equivs {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (e : A ≃ᵐ B) (f : C ≃ᵐ D) (μ : Measure A) [IsProbabilityMeasure μ]
    (κ : Kernel A C) [IsMarkovKernel κ] :
    ((μ ⊗ₘ κ).map (fun p => (e p.1, f p.2))) =
      (μ.map e) ⊗ₘ ((κ.comap e.symm e.symm.measurable).map f) := by
  let L := (κ.comap e.symm e.symm.measurable).map f
  let : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ f.measurable
  -- The inverse observation bijection recovers the original conditional fiber.
  have hκ : κ.map f = L.comap e e.measurable := by
    ext x s hs
    rw [Kernel.comap_apply, show L = (κ.comap e.symm e.symm.measurable).map f from rfl,
      Kernel.map_apply _ f.measurable, Kernel.map_apply _ f.measurable,
      Kernel.comap_apply, e.symm_apply_apply]
  -- Apply the composition-product transport identity.
  exact map_compProd_of_map_kernel_eq μ κ L e.measurable f.measurable hκ

/-- On a compact window with positive starting clock, the actual normalized DOV
melon satisfies the descending block Gibbs law, by `brownianMelon_block_gibbs`
and `rescaledMelonNormalizedWindow_law`. -/
theorem rescaledBrownianMelon_block_gibbs (N : ℕ) (I : Finset (Fin (N + 1)))
    {L R : ℝ} (hLR : L < R)
    (hL : 0 < rescaledMelonTime ⟨N + 1, by omega⟩ L) :
    let P : Measure (Fin (N + 1) → C(Set.Icc L R, ℝ)) := by
      exact (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).toMeasure.map
        (rescaledMelonNormalizedWindow L R)
    letI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
      (measurable_rescaledMelonNormalizedWindow L R).aemeasurable).2
        (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).prop
    let O := rescaledMelonSpatialObserve I L R
    let U := fun X : Fin (N + 1) → C(Set.Icc L R, ℝ) => fun i : {i // i ∈ I} => X i.1
    let G := fun o : RescaledMelonSpatialObservation I L R => Measure.pi fun i =>
      (brownianBridgeLaw hLR (o.1 i ⟨L, Or.inl le_rfl, le_rfl, hLR.le⟩)
        (o.1 i ⟨R, Or.inr le_rfl, hLR.le, le_rfl⟩) standardWienerPathLaw :
        Measure C(Set.Icc L R, ℝ))
    let E := fun o => {z | rescaledMelonSpatialOrder o z}
    ∃ K : Kernel (RescaledMelonSpatialObservation I L R) ({i // i ∈ I} → C(Set.Icc L R, ℝ)),
      IsMarkovKernel K ∧
      (∀ᵐ o ∂P.map O, 0 < G o (E o) ∧ K o = (G o (E o))⁻¹ • (G o).restrict (E o)) ∧
      P.map (fun X => (O X, U X)) = (P.map O) ⊗ₘ K ∧
      condDistrib U O P =ᵐ[P.map O] K := by
  classical
  intro P O U G E
  let n : ℕ+ := ⟨N + 1, by omega⟩
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (measurable_rescaledMelonNormalizedWindow L R).aemeasurable).2
        (rescaledBrownianMelonLaw ⟨N + 1, by omega⟩).prop
  let q : ℝ≥0 := ⟨2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (R - L), by positivity⟩
  let hq : 0 < q := by exact_mod_cast (show 0 < (q : ℝ) by change 0 < 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) *
    (R - L); positivity)
  let s : ℝ≥0 := ⟨rescaledMelonTime n L, hL.le⟩
  let hs : 0 < s := by exact_mod_cast hL
  let u := -(rescaledMelonScale n * (2 * Real.sqrt (n : ℝ))) / Real.sqrt 2
  let v := -(rescaledMelonScale n * (2 * rescaledMelonScale n)) / Real.sqrt 2
  let Q := (brownianMelonLaw (N + 1) : Measure (Fin (N + 1) → NonnegativePath)).map
    (fun w => brownianChamberEntranceGlobalRestrict s q hs
      (brownianChamberEntrancePositiveRestrict w))
  let O₀ := chamberBlockObserve I q 0 q
  let U₀ := chamberBlockSegment (a := 0) I (le_refl q)
  let F := fun o : Polymer.OCY.InteriorBlockObservation I q 0 q => Measure.pi fun i =>
    (brownianBridgeLaw (show (0 : ℝ) < q from hq)
      (Polymer.OCY.interiorBlockEndpoints hq (le_refl q) o i).1
      (Polymer.OCY.interiorBlockEndpoints hq (le_refl q) o i).2 standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (q : ℝ), ℝ))
  let E₀ := fun o : Polymer.OCY.InteriorBlockObservation I q 0 q =>
    {z | melonBlockInteriorOrder (le_refl q) o z}
  let e : Polymer.OCY.InteriorBlockObservation I q 0 q ≃ᵐ RescaledMelonSpatialObservation I L R :=
    rescaledMelonWindowObservationEquiv N I n hLR u v
  let f : ({i // i ∈ I} → Polymer.OCY.InteriorBlockWindow 0 q) ≃ᵐ
      ({i // i ∈ I} → C(Set.Icc L R, ℝ)) :=
    rescaledMelonWindowSelectedEquiv N I n L R u v hLR
  let H := fun X : Fin (N + 1) → C(Set.Icc (0 : ℝ) (q : ℝ), ℝ) =>
    fun i => rescaledMelonWindowEquiv n L R u v (X i)
  have hH : Measurable H := Measurable.of_eval fun i =>
    (rescaledMelonWindowEquiv n L R u v).measurable.comp (measurable_pi_apply i)
  have hO : Measurable O := measurable_rescaledMelonSpatialObserve I L R
  have hU : Measurable U := Measurable.of_eval fun i => measurable_pi_apply i.1
  have hO₀ : Measurable O₀ := measurable_chamberBlockObserve I q 0 q
  have hU₀ : Measurable U₀ := measurable_chamberBlockSegment I (le_refl q)
  -- Identify the actual normalized DOV law with the affine image of the melon.
  have hP : P = Q.map H := rescaledMelonNormalizedWindow_law n hLR hL
  have hObs (X) : O (H X) = e (O₀ X) :=
    (rescaledMelonWindowObservationEquiv_observe N I n hLR u v X).symm
  have hSeg (X) : U (H X) = f (U₀ X) :=
    (rescaledMelonWindowSelectedEquiv_segment N I n hLR u v X).symm
  have hmarg : P.map O = (Q.map O₀).map e := by
    rw [hP, Measure.map_map hO hH, Measure.map_map e.measurable hO₀]
    exact congrArg (fun g => Q.map g) (funext hObs)
  have hjmap : P.map (fun X => (O X, U X)) =
      (Q.map (fun X => (O₀ X, U₀ X))).map (fun p => (e p.1, f p.2)) := by
    rw [hP, Measure.map_map (hO.prodMk hU) hH,
      Measure.map_map (show Measurable (fun p => (e p.1, f p.2)) from
        (e.measurable.comp measurable_fst).prodMk (f.measurable.comp measurable_snd)) (hO₀.prodMk
          hU₀)]
    exact congrArg (fun g => Q.map g) (funext fun X => Prod.ext (hObs X) (hSeg X))
  -- Transport the original block kernel and its joint law.
  obtain ⟨K₀, hK₀, hpos₀, hj₀, _⟩ := brownianMelon_block_gibbs N I hq (le_refl q) hs
  let : IsMarkovKernel K₀ := hK₀
  let K := (K₀.comap e.symm e.symm.measurable).map f
  let : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ f.measurable
  have hQprob : IsProbabilityMeasure Q := by
    dsimp [Q]
    exact (Measure.isProbabilityMeasure_map_iff
      ((measurable_brownianChamberEntranceGlobalRestrict s q hs).comp
        (measurable_brownianChamberEntrancePositiveRestrict (N + 1))).aemeasurable).2 inferInstance
  let : IsProbabilityMeasure Q := hQprob
  let : IsProbabilityMeasure (Q.map O₀) :=
    (Measure.isProbabilityMeasure_map_iff hO₀.aemeasurable).2 inferInstance
  have hjoint : P.map (fun X => (O X, U X)) = (P.map O) ⊗ₘ K := by
    rw [hjmap, hj₀, compProd_map_equivs e f (Q.map O₀) K₀, ← hmarg]
  -- Pull the positive mass certificate through the observation bijection.
  have hpos : ∀ᵐ o ∂P.map O, 0 < F (e.symm o) (E₀ (e.symm o)) ∧
      K₀ (e.symm o) = (F (e.symm o) (E₀ (e.symm o)))⁻¹ •
        (F (e.symm o)).restrict (E₀ (e.symm o)) := by
    have hh : ∀ᵐ x ∂(P.map O).map e.symm, 0 < F x (E₀ x) ∧
        K₀ x = (F x (E₀ x))⁻¹ • (F x).restrict (E₀ x) := by
      rw [hmarg, Measure.map_map e.symm.measurable e.measurable]
      have hid : e.symm ∘ e = id := funext e.symm_apply_apply
      rw [hid, Measure.map_id]
      exact hpos₀
    exact ae_of_ae_map e.symm.measurable.aemeasurable hh
  refine ⟨K, inferInstance, ?_, hjoint, ?_⟩
  · -- Preserve acceptance mass and map the normalized bridge restriction.
    filter_upwards [hpos] with o ho
    have hmass : F (e.symm o) (E₀ (e.symm o)) = G o (E o) := by
      have hh := rescaledMelonOrderMass N I n hLR u v (e.symm o)
      change F (e.symm o) (E₀ (e.symm o)) = G (e (e.symm o)) (E (e (e.symm o))) at hh
      simpa only [e.apply_symm_apply] using hh
    refine ⟨by rw [← hmass]; exact ho.1, ?_⟩
    change ((K₀.comap e.symm e.symm.measurable).map f) o = _
    rw [Kernel.map_apply _ f.measurable, Kernel.comap_apply, ho.2]
    have hh := rescaledMelonNormalizedRestrictedBridges N I n hLR u v (e.symm o)
    change ((F (e.symm o) (E₀ (e.symm o)))⁻¹ • (F (e.symm o)).restrict (E₀ (e.symm o))).map f =
      (G (e (e.symm o)) (E (e (e.symm o))))⁻¹ • (G (e (e.symm o))).restrict (E (e (e.symm o))) at hh
    rw [e.apply_symm_apply] at hh
    exact hh
  · -- Uniqueness identifies the actual conditional distribution.
    exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hO hU hjoint

end PathLaws.DL
