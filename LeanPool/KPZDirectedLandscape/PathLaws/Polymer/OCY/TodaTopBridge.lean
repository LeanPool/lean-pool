/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaBridgeNormalization
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.UpdateAux
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOneLevel.BasicAux
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.ContinuousMap

/-! The top-coordinate specialization of Corwin–Hammond, `RNFKeqnSpec`,
inside the explicitly tilted product of supplied bridge-law measures. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PathLaws.Polymer.OCY


private abbrev Segment (a b : ℝ) := C(Set.Icc a b, ℝ)

private noncomputable def potential {a b : ℝ} {N : ℕ}
    (p : Fin (N + 1) → Segment a b) (u : Set.Icc a b) : ℝ :=
  ∑ i : Fin N, Real.exp (p i.succ u - p i.castSucc u)

private noncomputable def topPotential {a b : ℝ} {N : ℕ}
    (ℓ : Fin N → Segment a b) (z : Segment a b) (u : Set.Icc a b) : ℝ :=
  ∑ i : Fin N, if i.val = 0 then
    Real.exp ((Fin.cons (α := fun _ => Segment a b) z ℓ) i.succ u - z u) else 0

private noncomputable def remainderPotential {a b : ℝ} {N : ℕ}
    (ℓ : Fin N → Segment a b) (u : Set.Icc a b) : ℝ :=
  ∑ i : Fin N, if i.val = 0 then 0 else
    Real.exp ((Fin.cons (α := fun _ => Segment a b) (0 : Segment a b) ℓ) i.succ u -
      (Fin.cons (α := fun _ => Segment a b) (0 : Segment a b) ℓ) i.castSucc u)

private theorem continuous_cons {a b : ℝ} {N : ℕ} :
    Continuous (fun q : (Fin N → Segment a b) × Segment a b =>
      Fin.cons (α := fun _ => Segment a b) q.2 q.1) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using
      (continuous_snd : Continuous (fun q : (Fin N → Segment a b) × Segment a b => q.2))
  · simpa only [Fin.cons_succ, Function.comp_def] using! (continuous_apply j).comp
      (continuous_fst : Continuous (fun q : (Fin N → Segment a b) × Segment a b => q.1))

private theorem continuous_potential {a b : ℝ} {N : ℕ} :
    Continuous (fun q : (Fin (N + 1) → Segment a b) × Set.Icc a b =>
      potential q.1 q.2) := by
  apply continuous_finsetSum
  intro i _
  have he (j : Fin (N + 1)) : Continuous (fun q :
      (Fin (N + 1) → Segment a b) × Set.Icc a b => q.1 j q.2) :=
    continuous_eval.comp (((continuous_apply j).comp continuous_fst).prodMk continuous_snd)
  exact ((he i.succ).sub (he i.castSucc)).rexp

private theorem continuous_topPotential {a b : ℝ} {N : ℕ} :
    Continuous (fun q : ((Fin N → Segment a b) × Segment a b) × Set.Icc a b =>
      topPotential q.1.1 q.1.2 q.2) := by
  apply continuous_finsetSum
  intro i _
  by_cases hi : i.val = 0
  · simp only [ite_eq_left hi]
    exact (continuous_eval.comp
      (((continuous_apply i.succ).comp (continuous_cons.comp continuous_fst)).prodMk
        continuous_snd) |>.sub (continuous_eval.comp
          (continuous_fst.snd.prodMk continuous_snd))).rexp
  · simp only [ite_eq_right hi]
    exact continuous_const

private theorem potential_split {a b : ℝ} {N : ℕ}
    (ℓ : Fin N → Segment a b) (z : Segment a b) (u : Set.Icc a b) :
    potential (Fin.cons (α := fun _ => Segment a b) z ℓ) u =
      remainderPotential ℓ u + topPotential ℓ z u := by
  cases N with
  | zero => simp [potential, remainderPotential, topPotential]
  | succ n =>
    simp [potential, remainderPotential, topPotential, Fin.sum_univ_succ,
      Fin.castSucc_succ, add_comm]

/-- Corwin–Hammond, `RNFKeqnSpec`: under the literal Toda tilt of independent supplied
`brownianBridgeLaw`
measures, the conditional top path has only the top-bond tilt. For zero-start
Brownian input, the coordinate bridges have the specified endpoints.
All time integrals and real normalizers are integrable, and the normalizers
are strictly positive. No Brownian assumption on the input law is needed. -/
theorem exists_top_bridge_disintegration (N : ℕ) {a b : ℝ} (hab : a < b)
    (x y : Fin (N + 1) → ℝ) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    let E := C(Set.Icc a b, ℝ)
    let τ := (volume : Measure ℝ).comap (Subtype.val : Set.Icc a b → ℝ)
    let F_i := fun i => (brownianBridgeLaw hab (x i) (y i) W : Measure E)
    let F := Measure.pi F_i
    let V := fun (p : Fin (N + 1) → E) (u : Set.Icc a b) =>
      ∑ i : Fin N, Real.exp (p i.succ u - p i.castSucc u)
    let ρ := fun p => Real.exp (-(∫ u, V p u ∂τ))
    let lower := fun p : Fin (N + 1) → E => fun i : Fin N => p i.succ
    let top := fun p : Fin (N + 1) → E => p 0
    let V₀ := fun (ℓ : Fin N → E) (z : E) (u : Set.Icc a b) =>
      ∑ i : Fin N, if i.val = 0 then
        Real.exp ((Fin.cons (α := fun _ => E) z ℓ) i.succ u - z u) else 0
    let ρ₀ := fun ℓ z => Real.exp (-(∫ u, V₀ ℓ z u ∂τ))
    let Z₀ := fun ℓ => ∫ z, ρ₀ ℓ z ∂F_i 0
    let Q := (ENNReal.ofReal (∫ p, ρ p ∂F))⁻¹ •
      F.withDensity (fun p => ENNReal.ofReal (ρ p))
    (∀ p, Integrable (V p) τ) ∧ Measurable ρ ∧ Integrable ρ F ∧
      (∀ p, 0 < ρ p ∧ ρ p ≤ 1) ∧ 0 < ∫ p, ρ p ∂F ∧
      (∀ ℓ z, Integrable (V₀ ℓ z) τ) ∧ Measurable (Function.uncurry ρ₀) ∧
      (∀ ℓ z, 0 < ρ₀ ℓ z ∧ ρ₀ ℓ z ≤ 1) ∧
      (∀ ℓ, Integrable (ρ₀ ℓ) (F_i 0) ∧ 0 < Z₀ ℓ) ∧
      ∃ P : ProbabilityMeasure (Fin (N + 1) → E), (P : Measure _) = Q ∧
        ∃ B : Kernel (Fin N → E) E, IsMarkovKernel B ∧
          (∀ ℓ, B ℓ = (ENNReal.ofReal (Z₀ ℓ))⁻¹ •
            (F_i 0).withDensity (fun z => ENNReal.ofReal (ρ₀ ℓ z))) ∧
          Q.map (fun p => (lower p, top p)) = (Q.map lower) ⊗ₘ B ∧
          condDistrib top lower (P : Measure _) =ᵐ[(P : Measure _).map lower] B := by
  intro E τ F_i F V ρ lower top V₀ ρ₀ Z₀ Q
  -- Compact time intervals give the measurable, positive, bounded weights.
  obtain ⟨hVi, hVm, hVb⟩ := TodaBridgeNormalization.weight_data (fun p u => @potential a b N p u)
    continuous_potential (fun p u => Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
  obtain ⟨h0i, h0m, h0b⟩ := TodaBridgeNormalization.weight_data
    (fun (q : (Fin N → E) × E) u => @topPotential a b N q.1 q.2 u)
    continuous_topPotential (by
      intro q u
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)
  have hr : Integrable ρ F ∧ 0 < ∫ p, ρ p ∂F ∧ IsProbabilityMeasure Q :=
    TodaBridgeNormalization.bounded_weight F ρ hVm (fun p => (hVb p).1) (fun p => (hVb p).2)
  have h0 (ℓ) : Integrable (ρ₀ ℓ) (F_i 0) ∧ 0 < Z₀ ℓ :=
    (TodaBridgeNormalization.bounded_weight (F_i 0) (ρ₀ ℓ) h0m.of_uncurry_left
      (fun z => (h0b (ℓ, z)).1) (fun z => (h0b (ℓ, z)).2)).imp_right And.left
  refine ⟨hVi, hVm, hr.1, hVb, hr.2.1, fun ℓ z => h0i (ℓ, z), h0m,
    fun ℓ z => h0b (ℓ, z), h0, ?_⟩
  have : IsProbabilityMeasure Q := hr.2.2
  let P : ProbabilityMeasure (Fin (N + 1) → E) := ⟨Q, inferInstance⟩
  refine ⟨P, rfl, ?_⟩
  -- Split off coordinate zero, then swap: the free joint law is lower × top.
  let e : (Fin (N + 1) → E) ≃ᵐ (Fin N → E) × E :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => E) 0).trans MeasurableEquiv.prodComm
  have he (p) : e p = (lower p, top p) := by
    simp [e, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm, Fin.tail_def,
      lower, top]
  have hefun : (e : (Fin (N + 1) → E) → (Fin N → E) × E) =
      fun p => (lower p, top p) := funext he
  have hei (q : (Fin N → E) × E) :
      e.symm q = Fin.cons (α := fun _ => E) q.2 q.1 := by
    apply e.injective
    rw [e.apply_symm_apply, he]
    simp only [lower, top, Fin.cons_succ, Fin.cons_zero]
  have hmap : F.map e = (Measure.pi (fun i : Fin N => F_i i.succ)).prod (F_i 0) := by
    have hsplit := measurePreserving_piFinSuccAbove F_i 0
    have hswap := Measure.measurePreserving_swap
      (μ := F_i 0) (ν := Measure.pi (fun i : Fin N => F_i i.succ))
    have hh := hswap.comp (by simpa only [Fin.succAbove_zero] using hsplit)
    exact hh.map_eq
  -- All other bonds depend only on the lower vector and factor out of each fiber.
  have hrem : Continuous (fun q : (Fin N → E) × Set.Icc a b =>
      remainderPotential q.1 q.2) := by
    have heq : (fun q : (Fin N → E) × Set.Icc a b => remainderPotential q.1 q.2) =
        (fun q => potential (Fin.cons (α := fun _ => E) 0 q.1) q.2 -
          topPotential q.1 0 q.2) := by
      funext q
      rw [potential_split, add_sub_cancel_right]
    rw [heq]
    exact (continuous_potential.comp
      ((continuous_cons.comp (continuous_id.prodMk continuous_const)).comp
        continuous_fst |>.prodMk continuous_snd)).sub
      (continuous_topPotential.comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
  obtain ⟨hci, hcm, hcb⟩ := TodaBridgeNormalization.weight_data
    (fun ℓ u => @remainderPotential a b N ℓ u) hrem (by
      intro ℓ u
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)
  let c := fun ℓ : Fin N → E => Real.exp (-(∫ u, remainderPotential ℓ u ∂τ))
  have hfactor (ℓ : Fin N → E) (z : E) :
      ρ (Fin.cons (α := fun _ => E) z ℓ) = c ℓ * ρ₀ ℓ z := by
    change Real.exp (-(∫ u, potential (Fin.cons (α := fun _ => E) z ℓ) u ∂τ)) = _
    simp_rw [potential_split]
    rw [integral_add (hci ℓ) (h0i (ℓ, z)), neg_add, Real.exp_add]
    rfl
  obtain ⟨_, B, hB, hBapply, hJ⟩ := TodaBridgeNormalization.normalized_product
    (Measure.pi (fun i : Fin N => F_i i.succ)) (F_i 0) c hcm
    (fun ℓ => (hcb ℓ).1) ρ₀ h0m (fun ℓ z => (h0b (ℓ, z)).1)
    (fun ℓ z => (h0b (ℓ, z)).2) (ENNReal.ofReal (∫ p, ρ p ∂F))⁻¹
  have : IsMarkovKernel B := hB
  -- The fiber normalizer cancels in the product density; take the first marginal.
  have hQ : Q.map e =
      ((Measure.pi (fun i : Fin N => F_i i.succ)).prod (F_i 0)).withDensity
        (fun q => (ENNReal.ofReal (∫ p, ρ p ∂F))⁻¹ *
          ENNReal.ofReal (c q.1 * ρ₀ q.1 q.2)) := by
    have hmρ : Measurable ρ := hVm
    have hs : Measurable (fun q => ENNReal.ofReal (ρ (e.symm q))) :=
      (hmρ.comp e.symm.measurable).ennreal_ofReal
    rw [Measure.map_smul,
      PathLaws.map_withDensity_equiv F e (fun p => ENNReal.ofReal (ρ p)) hmρ.ennreal_ofReal,
      hmap, ← withDensity_smul _ hs]
    · congr 1
      funext q
      dsimp only [Pi.smul_apply, smul_eq_mul]
      rw [hei, hfactor]
    · exact e.measurable.aemeasurable
  have hme : Measurable (fun p => (lower p, top p)) := by
    rw [← hefun]
    exact e.measurable
  have hml : Measurable lower := measurable_fst.comp hme
  have hmt : Measurable top := measurable_snd.comp hme
  have hjoint : Q.map (fun p => (lower p, top p)) = (Q.map lower) ⊗ₘ B := by
    have h := hJ
    dsimp only at h
    rw [← hQ, hefun, Measure.fst_map_prodMk hml hmt] at h
    exact h
  refine ⟨B, hB, hBapply, hjoint, ?_⟩
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hml hmt hjoint

/-- Corwin–Hammond, `RNFKeqnSpec`, with a single coordinate: the empty bond
set has weight one, and the conditional top law is the original free bridge. -/
theorem top_bridge_one_coordinate {a b : ℝ} (hab : a < b)
    (x y : Fin 1 → ℝ) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    let E := C(Set.Icc a b, ℝ)
    let τ := (volume : Measure ℝ).comap (Subtype.val : Set.Icc a b → ℝ)
    let F_i := fun i => (brownianBridgeLaw hab (x i) (y i) W : Measure E)
    let F := Measure.pi F_i
    let V := fun (p : Fin 1 → E) (u : Set.Icc a b) =>
      ∑ i : Fin 0, Real.exp (p i.succ u - p i.castSucc u)
    let lower := fun p : Fin 1 → E => fun i : Fin 0 => p i.succ
    let top := fun p : Fin 1 → E => p 0
    (∀ p, Integrable (V p) τ ∧ Real.exp (-(∫ u, V p u ∂τ)) = 1) ∧
      ∃ P : ProbabilityMeasure (Fin 1 → E), (P : Measure _) = F ∧
        ∃ B : Kernel (Fin 0 → E) E, IsMarkovKernel B ∧
          (∀ ℓ, B ℓ = F_i 0) ∧
          F.map (fun p => (lower p, top p)) = (F.map lower) ⊗ₘ B ∧
          condDistrib top lower (P : Measure _) =ᵐ[(P : Measure _).map lower] B := by
  intro E τ F_i F V lower top
  obtain ⟨hi, _, _, _, _, _, _, _, _, P, hP, B, hB, hBa, hJ, hC⟩ :=
    exists_top_bridge_disintegration 0 hab x y W
  have hw (p : Fin 1 → E) : Real.exp (-(∫ u, V p u ∂τ)) = 1 := by
    simp [V]
  have hQ : (ENNReal.ofReal (∫ p, Real.exp (-(∫ u, V p u ∂τ)) ∂F))⁻¹ •
      F.withDensity (fun p => ENNReal.ofReal (Real.exp (-(∫ u, V p u ∂τ)))) = F := by
    simp only [hw, integral_const, probReal_univ, smul_eq_mul, one_mul,
      ENNReal.ofReal_one, inv_one, one_smul]
    exact withDensity_one
  refine ⟨fun p => ⟨hi p, hw p⟩, P, hP.trans hQ, B, hB, ?_, ?_, hC⟩
  · intro ℓ
    simpa using hBa ℓ
  · rw [hQ] at hJ
    exact hJ

end PathLaws.Polymer.OCY
