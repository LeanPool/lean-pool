/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaDoobBridge
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaTopBridge
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # The conditional top path of the finite-horizon Toda Doob law

Corwin–Hammond, `RNFKeqnSpec`, on the whole finite window, with the
interval of integration corrected as in `RNFKeqn`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology NNReal ENNReal

namespace PathLaws.Polymer.OCY

private theorem continuous_top_segments (N : ℕ) (t : ℝ≥0) (x : TodaState N) :
    Continuous (fun w : InputPaths N => fun i => brownianSegment t (x i) (w i)) := by
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : InputPaths N × Icc (0 : ℝ) (t : ℝ) =>
    x i + p.1 i ⟨p.2.val, p.2.property.1⟩)
  fun_prop

/-- Corwin–Hammond, `RNFKeqnSpec`: on the whole finite horizon, conditioning
the actual fixed-start Toda Doob law on its terminal row and lower paths gives
the free top bridge tilted by the single top bond. The smooth Whittaker
witness precedes the Brownian law; the same density and conservative semigroup
are retained. The invariant bond formula also covers the empty bond set. -/
theorem exists_smooth_whittaker_doob_top_bridge (N : ℕ) :
    ∃ ψ : TodaState N → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, whittakerValue N x (ψ x)) ∧
      ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
        IsBrownianReal (fun u w => w u) W.toMeasure →
        let R := fun (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
          Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
            ψ (fun i => x i + w i t) / ψ x
        (∀ (x : TodaState N) (t : ℝ≥0),
          (∀ w : InputPaths N,
            Integrable (fun u : Iic t => ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ u.val) -
                (x i.castSucc + w i.castSucc u.val))) (occupationTimeMeasure t) ∧
            IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ s.toNNReal) -
                (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
          (∀ w, 0 < R t x w) ∧ Integrable (R t x) (brownianInputLaw N W) ∧
          (∫ w, R t x w ∂brownianInputLaw N W) = 1) ∧
        ∃ K : ℝ≥0 → Kernel (TodaState N) (TodaState N),
          isConservativeTransitionSemigroup N K ∧
          (∀ t x, K t x = Measure.map (fun w : InputPaths N => fun i => x i + w i t)
            ((brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R t x w)))) ∧
          ∀ (x : TodaState N) (t : ℝ≥0) (ht : (0 : ℝ) < t),
            let E := C(Icc (0 : ℝ) (t : ℝ), ℝ)
            let τ := volume.comap (Subtype.val : Icc (0 : ℝ) (t : ℝ) → ℝ)
            let Q := (brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R t x w))
            let Y := fun w : InputPaths N => fun i => x i + w i t
            let S := fun w : InputPaths N => fun i => brownianSegment t (x i) (w i)
            let lower := fun p : Fin (N + 1) → E => fun i : Fin N => p i.succ
            let top := fun p : Fin (N + 1) → E => p 0
            let O := fun w => (Y w, lower (S w))
            let U := fun w => top (S w)
            let V₀ := fun (l : Fin N → E) (z : E) (u : Icc (0 : ℝ) (t : ℝ)) =>
              ∑ i : Fin N, if i.val = 0 then
                Real.exp ((Fin.cons (α := fun _ => E) z l) i.succ u - z u) else 0
            let ρ₀ := fun l z => Real.exp (-(∫ u, V₀ l z u ∂τ))
            let Z₀ := fun y l => ∫ z, ρ₀ l z ∂(brownianBridgeLaw ht (x 0) (y 0) W : Measure E)
            (∀ l z, Integrable (V₀ l z) τ) ∧ Measurable (Function.uncurry ρ₀) ∧
              (∀ l z, 0 < ρ₀ l z ∧ ρ₀ l z ≤ 1) ∧
              ∃ hQ : IsProbabilityMeasure Q, letI := hQ
                ∃ C : Kernel (TodaState N × (Fin N → E)) E,
                  IsMarkovKernel C ∧
                  (∀ y l, Integrable (ρ₀ l)
                      (brownianBridgeLaw ht (x 0) (y 0) W : Measure E) ∧
                    0 < Z₀ y l ∧
                    C (y, l) = (ENNReal.ofReal (Z₀ y l))⁻¹ •
                      (brownianBridgeLaw ht (x 0) (y 0) W : Measure E).withDensity
                        (fun z => ENNReal.ofReal (ρ₀ l z))) ∧
                  Q.map Y = K t x ∧
                  Q.map (fun w => (O w, U w)) = (Q.map O) ⊗ₘ C ∧
                  condDistrib U O Q =ᵐ[Q.map O] C := by
  classical
  -- Keep the accepted witness, density certificates, and endpoint semigroup.
  obtain ⟨ψ, hs, hψ, haccepted⟩ := exists_smooth_whittaker_doob_bridge N
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW
  obtain ⟨hcert, K, hsem, hK, hbridge⟩ := haccepted W hW
  refine ⟨hcert, K, hsem, hK, ?_⟩
  intro x t ht E τ Q Y S lower top O U V₀ ρ₀ Z₀
  obtain ⟨_, hQ, B, hB, hBa, hYlaw, hYS, _⟩ := hbridge x t ht
  have := hQ
  have := hB
  -- Time integrability, measurability and bounds do not depend on the endpoint.
  obtain ⟨_, _, _, _, _, h0i, h0m, h0b, _, _⟩ :=
    exists_top_bridge_disintegration N ht x x W
  have hsections (y : TodaState N) := exists_top_bridge_disintegration N ht x y W
  -- Sample the scalar bridge jointly in the terminal row and the lower arcs.
  let fbridge := fun (q : TodaState N × (Fin N → E)) (w : C(ℝ≥0, ℝ)) =>
    brownianBridgePath ht (x 0) (q.1 0) w
  have hfb : Measurable (Function.uncurry fbridge) := by
    have hc : Continuous (fun p : (TodaState N × (Fin N → E)) × C(ℝ≥0, ℝ) =>
        ((x 0, p.1.1 0), p.2)) := by fun_prop
    exact ((continuous_brownianBridgePath_joint_provider ht).comp hc).measurable
  let κ := BrownianBridgeGibbs.sampleKernel W fbridge hfb
  have hκ (q : TodaState N × (Fin N → E)) :
      κ q = (brownianBridgeLaw ht (x 0) (q.1 0) W : Measure E) := rfl
  let f : (TodaState N × (Fin N → E)) → E → ℝ≥0 :=
    fun q z => ⟨ρ₀ q.2 z, (h0b q.2 z).1.le⟩
  have hf : Measurable (Function.uncurry f) :=
    (h0m.comp (measurable_fst.snd.prodMk measurable_snd)).nnreal_mk
  have hpos : ∀ q z, 0 < f q z := fun q z => (h0b q.2 z).1
  have hbound : ∀ q z, f q z ≤ 1 := fun q z => (h0b q.2 z).2
  let C := BrownianBridgeGibbs.tiltedKernel κ f hf hpos 1 hbound
  have hC : IsMarkovKernel C :=
    BrownianBridgeGibbs.isMarkovKernel_tiltedKernel κ f hf hpos 1 hbound
  have := hC
  -- Each actual endpoint supplies integrability and its real normalizer.
  have hCa (y : TodaState N) (l : Fin N → E) :
      Integrable (ρ₀ l) (brownianBridgeLaw ht (x 0) (y 0) W : Measure E) ∧
        0 < Z₀ y l ∧ C (y, l) = (ENNReal.ofReal (Z₀ y l))⁻¹ •
          (brownianBridgeLaw ht (x 0) (y 0) W : Measure E).withDensity
            (fun z => ENNReal.ofReal (ρ₀ l z)) := by
    obtain ⟨_, _, _, _, _, _, _, _, h0, _⟩ := hsections y
    obtain ⟨hi, hz⟩ := h0 l
    have he : (BrownianBridgeGibbs.tiltMass κ f hf hpos 1 hbound (y, l)).val =
        ENNReal.ofReal (Z₀ y l) := by
      change (∫⁻ z, (f (y, l) z : ℝ≥0∞) ∂κ (y, l)) = _
      rw [hκ]
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => (h0b l z).1.le)]
      apply lintegral_congr
      intro z
      exact ENNReal.ofReal_coe_nnreal.symm
    refine ⟨hi, hz, ?_⟩
    change BrownianBridgeGibbs.tiltedKernel κ f hf hpos 1 hbound (y, l) = _
    rw [BrownianBridgeGibbs.tiltedKernel_apply, he, hκ,
      ← withDensity_smul _ h0m.of_uncurry_left.ennreal_ofReal]
    congr 1
    funext z
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal]
    rfl
  refine ⟨h0i, h0m, h0b, hQ, C, hC, hCa, hYlaw, ?_⟩
  have hml : Measurable lower := .of_eval fun i => measurable_pi_apply i.succ
  have hmt : Measurable top := measurable_pi_apply 0
  have hme : Measurable (fun p => (lower p, top p)) := hml.prodMk hmt
  let L := B.map lower
  -- Identify each section with the accepted fixed-endpoint disintegration.
  have hsplit : B.map (fun p => (lower p, top p)) = L ⊗ₖ C := by
    apply Kernel.ext
    intro y
    rw [Kernel.map_apply _ hme, Kernel.compProd_apply_eq_compProd_sectR]
    obtain ⟨_, _, _, _, _, _, _, _, _, P, _, D, _, hDa, hJ, _⟩ := hsections y
    have hCD : Kernel.sectR C y = D := by
      apply Kernel.ext
      intro l
      exact (hCa y l).2.2.trans (hDa l).symm
    rw [hCD]
    dsimp only [L]
    rw [Kernel.map_apply _ hml]
    rw [(hBa y).2.2]
    exact hJ
  -- Map the full endpoint/segment law and associate to (endpoint,lower),top.
  have hmY : Measurable Y := by fun_prop
  have hmS : Measurable S := (continuous_top_segments N t x).measurable
  have hmO : Measurable O := hmY.prodMk (hml.comp hmS)
  have hmU : Measurable U := hmt.comp hmS
  have : IsProbabilityMeasure (K t x) := by
    have : IsMarkovKernel (K t) := hsem.1 t
    infer_instance
  have htriple : Q.map (fun w => (O w, U w)) = ((K t x) ⊗ₘ L) ⊗ₘ C := by
    rw [← Measure.compProd_assoc, ← hsplit, Measure.compProd_map hme, ← hYS,
      Measure.map_map (by fun_prop) (hmY.prodMk hmS),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  -- The first marginal is precisely the observation on the original input space.
  have hObs : Q.map O = (K t x) ⊗ₘ L := by
    have hh := congrArg Measure.fst htriple
    rw [Measure.fst_map_prodMk hmO hmU, Measure.fst_compProd] at hh
    exact hh
  have hJoint : Q.map (fun w => (O w, U w)) = (Q.map O) ⊗ₘ C := by
    rw [hObs]
    exact htriple
  exact ⟨hJoint,
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hmO hmU hJoint⟩

end PathLaws.Polymer.OCY
