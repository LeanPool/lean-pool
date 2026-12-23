/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.Mollification
public import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
public import LeanPool.SolaUnique.Library.Common.WeakGradient
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals

/-!
# Value and gradient pairings in the Sobolev graph
-/

public section

open MeasureTheory Filter Topology Metric
open scoped ContDiff Convolution ENNReal NNReal

namespace PLaplace

/-- Integration against an Lᵠ function defines a continuous linear functional on the conjugate Lᵖ
space. -/
theorem exists_pairing {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : ENNReal}
    [Fact (1 ≤ p)] [ENNReal.HolderTriple p q 1] {g : α → ℝ} (hg : MemLp g q μ) :
    ∃ ℓ : StrongDual ℝ (Lp ℝ p μ), ∀ f : Lp ℝ p μ, ℓ f = ∫ x, f x * g x ∂μ := by
  have hint : ∀ f : Lp ℝ p μ, Integrable (fun x => f x * g x) μ := fun f =>
    memLp_one_iff_integrable.1 (MemLp.of_bilin (fun a c : ℝ => a * c) 1 (Lp.memLp f) hg
      continuous_mul (Eventually.of_forall fun x => by rw [nnNorm_mul, one_mul]))
  let ℓ0 : Lp ℝ p μ →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f x * g x ∂μ
      map_add' := fun f1 f2 => by
        rw [← integral_add (hint f1) (hint f2)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f1 f2] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  refine ⟨ℓ0.mkContinuous (eLpNorm g q μ).toReal fun f => ?_, fun f => rfl⟩
  have h1 : ‖ℓ0 f‖ ≤ (eLpNorm (fun x => f x * g x) 1 μ).toReal := by
    refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
    rw [eLpNorm_one_eq_lintegral_eNorm (hint f).aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun x => ofReal_norm _
  have h2 : eLpNorm (fun x => f x * g x) 1 μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
    have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun a c : ℝ => a * c) 1 continuous_mul
      (Lp.memLp f).aestronglyMeasurable hg.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [norm_mul, NNReal.coe_one, one_mul])
      (p := p) (q := q) (r := 1)
    simpa using this
  calc ‖ℓ0 f‖ ≤ (eLpNorm (fun x => f x * g x) 1 μ).toReal := h1
    _ ≤ (eLpNorm f p μ * eLpNorm g q μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hg.eLpNorm_ne_top) h2
    _ = (eLpNorm g q μ).toReal * ‖f‖ := by rw [ENNReal.toReal_mul, Lp.norm_def, mul_comm]

/-- Each coordinate of a Sobolev gradient belongs to Lᵖ. -/
theorem memLp_gradCoord {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (w : SobolevSpace B p) (i : Fin n) :
    MemLp (fun x => (EuclideanSpace.equiv (Fin n) ℝ) (w.grad x) i) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ))) :=
  (Lp.memLp w.grad).norm.mono' ((continuous_apply i).comp_aestronglyMeasurable
    ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable w.grad))) (Eventually.of_forall fun x => by
    calc ‖(EuclideanSpace.equiv (Fin n) ℝ) (w.grad x) i‖
        ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ) (w.grad x)‖ := norm_le_pi_norm _ i
      _ ≤ len ((EuclideanSpace.equiv (Fin n) ℝ) (w.grad x)) := PLaplace.norm_le_len _
      _ = ‖w.grad x‖ := (PLaplace.norm_symm_eq_len _).symm)

/-- The coordinate gradient of a Sobolev linear combination agrees almost everywhere with the
corresponding linear combination. -/
theorem gradField_add_smul {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (u v : zeroTraceSubspace B p) (t : ℝ) :
    ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))),
      (EuclideanSpace.equiv (Fin n) ℝ)
          (((u + t • v : zeroTraceSubspace B p) : SobolevSpace B p).grad x) =
        (EuclideanSpace.equiv (Fin n) ℝ) ((u : SobolevSpace B p).grad x) +
          t • (EuclideanSpace.equiv (Fin n) ℝ) ((v : SobolevSpace B p).grad x) := by
  have e : ((u + t • v : zeroTraceSubspace B p) : SobolevSpace B p).grad =
      (u : SobolevSpace B p).grad + t • (v : SobolevSpace B p).grad := rfl
  filter_upwards [Lp.coeFn_add (u : SobolevSpace B p).grad (t • (v : SobolevSpace B p).grad),
    Lp.coeFn_smul t (v : SobolevSpace B p).grad] with x hx hx'
  rw [e, hx, Pi.add_apply, hx', Pi.smul_apply, map_add, map_smul]

/-- The coordinate gradient of a Sobolev difference agrees almost everywhere with the difference of
the gradients. -/
theorem gradField_sub {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (u v : zeroTraceSubspace B p) :
    ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))),
      (EuclideanSpace.equiv (Fin n) ℝ) (((u - v : zeroTraceSubspace B p) : SobolevSpace B
          p).grad x) =
        (EuclideanSpace.equiv (Fin n) ℝ) ((u : SobolevSpace B p).grad x) -
          (EuclideanSpace.equiv (Fin n) ℝ) ((v : SobolevSpace B p).grad x) := by
  have e : ((u - v : zeroTraceSubspace B p) : SobolevSpace B p).grad =
      (u : SobolevSpace B p).grad - (v : SobolevSpace B p).grad := rfl
  filter_upwards [Lp.coeFn_sub (u : SobolevSpace B p).grad (v : SobolevSpace B p).grad]
    with x hx
  rw [e, hx, Pi.sub_apply, map_sub]

/-- Sobolev values of a linear combination agree almost everywhere with the linear combination of
values. -/
theorem value_add_smul {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (u v : zeroTraceSubspace B p) (t : ℝ) :
    ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))),
      ((u + t • v : zeroTraceSubspace B p) : SobolevSpace B p).value x =
        (u : SobolevSpace B p).value x + t * (v : SobolevSpace B p).value x := by
  have e : ((u + t • v : zeroTraceSubspace B p) : SobolevSpace B p).value =
      (u : SobolevSpace B p).value + t • (v : SobolevSpace B p).value := rfl
  filter_upwards [Lp.coeFn_add (u : SobolevSpace B p).value (t • (v : SobolevSpace B p).value),
    Lp.coeFn_smul t (v : SobolevSpace B p).value] with x hx hx'
  rw [e, hx, Pi.add_apply, hx', Pi.smul_apply, smul_eq_mul]

/-- The value of a Sobolev difference agrees almost everywhere with the difference of the values. -/
theorem value_sub {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (u v : zeroTraceSubspace B p) :
    ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))),
      ((u - v : zeroTraceSubspace B p) : SobolevSpace B p).value x =
        (u : SobolevSpace B p).value x - (v : SobolevSpace B p).value x := by
  have e : ((u - v : zeroTraceSubspace B p) : SobolevSpace B p).value =
      (u : SobolevSpace B p).value - (v : SobolevSpace B p).value := rfl
  filter_upwards [Lp.coeFn_sub (u : SobolevSpace B p).value (v : SobolevSpace B p).value]
    with x hx
  rw [e, hx, Pi.sub_apply]

/-- The coordinate Sobolev gradient field belongs to Lᵖ. -/
theorem memLp_gradField {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (w : SobolevSpace B p) :
    MemLp (fun x => (EuclideanSpace.equiv (Fin n) ℝ) (w.grad x)) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ))) :=
  (Lp.memLp w.grad).norm.mono'
    ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable w.grad)) (Eventually.of_forall fun _ =>
    (PLaplace.norm_le_len _).trans (PLaplace.norm_symm_eq_len _).symm.le)

/-- An interior compactly supported Sobolev jet with zero gradient has zero value almost everywhere.
-/
theorem ae_eq_zero_of_grad_ae_eq_zero {n : ℕ} (hn : 0 < n)
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (Fin n → ℝ))) {ψ : (Fin n → ℝ) → ℝ} {Ψ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hψK : ∀ x, x ∉ K → ψ x = 0) (hΨK : ∀ x, x ∉ K → Ψ x = 0)
    (hψ : LocallyIntegrable ψ volume) (hΨ : LocallyIntegrable Ψ volume)
    (hΨ0 : Ψ =ᵐ[volume] 0) (hw : HasWeakGradient Ω ψ Ψ) : ψ =ᵐ[volume] 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_thickening_subset_open Ω.isOpen hKΩ
  obtain ⟨ρ, hρ, hρδ, hρ2⟩ := PLaplace.exists_bumps (n := n) (half_pos hδ)
  have hψΩ : ∀ s, s ∉ (Ω : Set (Fin n → ℝ)) → ψ s = 0 := fun s hs => hψK s fun h => hs (hKΩ h)
  have hΨΩ : ∀ s, s ∉ (Ω : Set (Fin n → ℝ)) → Ψ s = 0 := fun s hs => hΨK s fun h => hs (hKΩ h)
  have hconvΨ : ∀ j, (ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Ψ = 0 := by
    intro j
    rw [convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.refl _ _) hΨ0]
    exact convolution_zero
  have hzero : ∀ j x, ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x = 0 := by
    intro j
    have hfs : ContDiff ℝ ∞ ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) :=
      (ρ j).hasCompactSupport_normed.contDiff_convolution_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) ((ρ j).contDiff_normed (n := ⊤)) hψ
    have hts : tsupport ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) ⊆
        thickening (δ / 2) K :=
      (tsupport_mollify_subset (ρ j) hψK).trans
        (cthickening_subset_thickening' (half_pos hδ) (hρδ j) K)
    have hder : ∀ x,
        fderiv ℝ ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) x = 0 := by
      intro x
      by_cases hx : x ∈ thickening (δ / 2) K
      · have hball : closedBall x (ρ j).rOut ⊆ (Ω : Set (Fin n → ℝ)) := by
          intro y hy
          obtain ⟨z, hzK, hxz⟩ := mem_thickening_iff.1 hx
          apply hδΩ
          refine mem_thickening_iff.2 ⟨z, hzK, ?_⟩
          have hy' : dist y x ≤ (ρ j).rOut := mem_closedBall.1 hy
          have := hρδ j
          calc dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
            _ < δ := by linarith
        apply ContinuousLinearMap.coe_injective
        refine LinearMap.pi_ext fun i t => ?_
        have hsingle : (Pi.single i t : Fin n → ℝ) = t • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
          ext j'
          by_cases hj : j' = i
          · subst hj
            simp
          · simp [hj]
        rw [hsingle]
        simp only [ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul]
        rw [fderiv_mollify hw hψΩ hΨΩ hψ hΨ (ρ j) x hball i, hconvΨ j]
        simp
      · exact image_eq_zero_of_notMem_tsupport fun h => hx (hts (tsupport_fderiv_subset ℝ h))
    have hconst := is_const_of_fderiv_eq_zero (hfs.differentiable (by simp)) hder
    obtain ⟨y, hy⟩ : ∃ y, y ∉ cthickening (δ / 2) K := by
      by_contra hall
      push Not at hall
      exact hK.cthickening.ne_univ (Set.eq_univ_of_forall hall)
    have hy0 : ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h =>
        hy (thickening_subset_cthickening _ _ (hts h))
    intro x
    rw [hconst x y, hy0]
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume) hρ
    (K := 2) (Eventually.of_forall hρ2) hψ
  filter_upwards [hae] with x hx
  simp only [hzero] at hx
  exact tendsto_nhds_unique hx tendsto_const_nhds

/-- Pairing a Sobolev value with an Lᵖ-dual test defines a continuous linear functional. -/
theorem exists_value_functional {n : ℕ} {W : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp : 1 < p) {g : (Fin n → ℝ) → ℝ}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (W : Set (Fin n → ℝ)))) :
    ∃ ℓ : StrongDual ℝ (SobolevSpace W p), ∀ w : SobolevSpace W p,
      ℓ w = ∫ x in (W : Set (Fin n → ℝ)), w.value x * g x := by
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1))) 1 :=
    (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  obtain ⟨ℓ, hℓ⟩ := exists_pairing (p := ENNReal.ofReal p) hg
  refine ⟨ℓ.comp ((ContinuousLinearMap.fst ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv (ENNReal.ofReal p) ℝ _ _).toContinuousLinearMap.comp
      (sobolevSubmodule W p).subtypeL)), fun w => ?_⟩
  exact hℓ w.value

/-- Pairing a coordinate gradient component with an Lᵖ-dual test gives a continuous linear
functional. -/
theorem exists_grad_functional {n : ℕ} {W : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp : 1 < p) (i : Fin n) {g : (Fin n → ℝ) → ℝ}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (W : Set (Fin n → ℝ)))) :
    ∃ ℓ : StrongDual ℝ (SobolevSpace W p), ∀ w : SobolevSpace W p,
      ℓ w = ∫ x in (W : Set (Fin n → ℝ)), w.grad x i * g x := by
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1))) 1 :=
    (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  obtain ⟨ℓ, hℓ⟩ := exists_pairing (p := ENNReal.ofReal p) hg
  set P : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i with hP
  refine ⟨ℓ.comp ((ContinuousLinearMap.compLpL (p := ENNReal.ofReal p)
    (μ := volume.restrict (W : Set (Fin n → ℝ))) P).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((WithLp.prodContinuousLinearEquiv (ENNReal.ofReal p) ℝ _ _).toContinuousLinearMap.comp
        (sobolevSubmodule W p).subtypeL))), fun w => ?_⟩
  change ℓ (P.compLp w.grad) = _
  rw [hℓ]
  refine integral_congr_ae ?_
  filter_upwards [P.coeFn_compLp w.grad] with x hx
  rw [hx]
  rfl

/-- An Lᵖ value and Lᵖ weak gradient give a Sobolev element realizing that value and gradient. -/
theorem exists_sobolev_of_weakGradient_memLp {n : ℕ} {W : TopologicalSpace.Opens (Fin n → ℝ)} {p
    : ℝ}
    [Fact (1 ≤ p)] {u : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))))
    (hH : MemLp H (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))))
    (hw : HasWeakGradient W u H) :
    ∃ z : SobolevSpace W p, (⇑z.value : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (W : Set _)] u ∧
      (∀ᵐ x ∂(volume.restrict (W : Set (Fin n → ℝ))), ∀ i, z.grad x i = H x i) ∧
      ‖z‖ ≤ (eLpNorm u (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ)))).toReal +
        (eLpNorm (fun x => len (H x)) (ENNReal.ofReal p)
          (volume.restrict (W : Set (Fin n → ℝ)))).toReal := by
  set H' : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun x => (EuclideanSpace.equiv (Fin n) ℝ).symm (H x) with hH'
  have hH'm : MemLp H' (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))) := by
    refine (hH.norm.const_mul (Real.sqrt n)).mono'
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_aestronglyMeasurable
        hH.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [hH', PLaplace.norm_symm_eq_len]
    exact PLaplace.len_le_sqrt_mul_norm _
  have hcoord : ∀ x i, H' x i = H x i := fun x i => rfl
  have hmem : WithLp.toLp (ENNReal.ofReal p) (hu.toLp u, hH'm.toLp H') ∈ sobolevSubmodule W p := by
    change HasWeakGradient W (⇑(hu.toLp u)) (fun x i => (hH'm.toLp H') x i)
    refine PLaplace.hasWeakGradient_congr_ae_coord hw hu.coeFn_toLp.symm ?_
    filter_upwards [hH'm.coeFn_toLp] with x hx i
    rw [hx, hcoord]
  refine ⟨⟨_, hmem⟩, hu.coeFn_toLp, ?_, ?_⟩
  · filter_upwards [hH'm.coeFn_toLp] with x hx i
    change (hH'm.toLp H') x i = H x i
    rw [hx, hcoord]
  · have hn : eLpNorm H' (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))) =
        eLpNorm (fun x => len (H x)) (ENNReal.ofReal p) (volume.restrict (W : Set _)) :=
      eLpNorm_congr_norm_ae hH'm.aestronglyMeasurable (PLaplace.memLp_len hH).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [hH', PLaplace.norm_symm_eq_len, Real.norm_of_nonneg (PLaplace.len_nonneg _)])
    calc ‖(⟨_, hmem⟩ : SobolevSpace W p)‖
        = ‖WithLp.toLp (ENNReal.ofReal p) (hu.toLp u, hH'm.toLp H')‖ := rfl
      _ ≤ ‖hu.toLp u‖ + ‖hH'm.toLp H'‖ := norm_withLp_prod_le _ _
      _ = _ := by rw [Lp.norm_toLp, Lp.norm_toLp, hn]

/-- The Sobolev norm is bounded by the sum of the value norm and gradient norm. -/
theorem norm_le_value_add_grad {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (w : SobolevSpace B p) : ‖w‖ ≤ ‖w.value‖ + ‖w.grad‖ :=
  norm_withLp_prod_le (p := ENNReal.ofReal p) w.value w.grad

/-- A weak Sobolev limit has the value given by strong Lᵖ convergence of values. -/
theorem weakLimit_value_of_Lp {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {z : ℕ → zeroTraceSubspace B p} {zl : zeroTraceSubspace B p} {k : ℕ → ℕ}
    (hconv : ∀ ℓ : StrongDual ℝ (zeroTraceSubspace B p),
      Tendsto (fun j => ℓ (z (k j))) atTop (𝓝 (ℓ zl)))
    {v : (Fin n → ℝ) → ℝ}
    (hvm : MemLp v (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))))
    (hF : Tendsto (fun j => ((z (k j) : zeroTraceSubspace B p) : SobolevSpace B p).value) atTop
      (𝓝 (hvm.toLp v))) :
    ⇑(zl : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] v := by
  have hp1' : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp1.le
  have hBm : MeasurableSet (B : Set (Fin n → ℝ)) := B.isOpen.measurableSet
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1))) 1 :=
    (Real.HolderConjugate.conjExponent hp1).ennrealOfReal
  have hloc : LocallyIntegrableOn (fun x => (zl : SobolevSpace B p).value x - v x)
      (B : Set (Fin n → ℝ)) volume :=
    IntegrableOn.locallyIntegrableOn (((Lp.memLp _).sub hvm).integrable hp1')
  have key := B.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    (fun χ hχ hχc hχB => ?_)
  · rw [EventuallyEq, ae_restrict_iff' hBm]
    filter_upwards [key] with x hx hxB
    exact sub_eq_zero.1 (hx hxB)
  have hχm : MemLp χ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (B : Set (Fin n → ℝ))) :=
    hχ.continuous.memLp_of_hasCompactSupport hχc
  obtain ⟨ℓ, hℓ⟩ := exists_value_functional (W := B) hp1 hχm
  obtain ⟨P, hP⟩ := exists_pairing (p := ENNReal.ofReal p) hχm
  have h1 := hconv (ℓ.comp (zeroTraceSubspace B p).subtypeL)
  have h2 := (P.continuous.tendsto _).comp hF
  have e3 : ∀ j, (ℓ.comp (zeroTraceSubspace B p).subtypeL) (z (k j)) =
      P (((z (k j) : zeroTraceSubspace B p) : SobolevSpace B p).value) := fun j => by
    rw [ContinuousLinearMap.comp_apply, hP]
    exact hℓ _
  have heq : ∫ x in (B : Set (Fin n → ℝ)), (zl : SobolevSpace B p).value x * χ x =
      ∫ x in (B : Set (Fin n → ℝ)), v x * χ x := by
    have h3 := tendsto_nhds_unique (h1.congr e3) h2
    rw [ContinuousLinearMap.comp_apply, hP] at h3
    rw [← hℓ]
    refine h3.trans (integral_congr_ae ?_)
    filter_upwards [hvm.coeFn_toLp] with x hx
    rw [hx]
  obtain ⟨Cχ, hCχ⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  have i1 : Integrable (fun x => (zl : SobolevSpace B p).value x * χ x)
      (volume.restrict (B : Set (Fin n → ℝ))) :=
    (((Lp.memLp _).integrable hp1').norm.mul_const Cχ).mono'
      ((Lp.aestronglyMeasurable _).mul hχ.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hCχ x) (norm_nonneg _))
  have i2 : Integrable (fun x => v x * χ x) (volume.restrict (B : Set (Fin n → ℝ))) :=
    ((hvm.integrable hp1').norm.mul_const Cχ).mono'
      (hvm.aestronglyMeasurable.mul hχ.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hCχ x) (norm_nonneg _))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (B : Set (Fin n → ℝ)))
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hχB h')), zero_smul])]
  calc ∫ x in (B : Set (Fin n → ℝ)), χ x • ((zl : SobolevSpace B p).value x - v x)
      = ∫ x in (B : Set (Fin n → ℝ)), ((zl : SobolevSpace B p).value x * χ x - v x * χ x) := by
        congr 1
        funext x
        rw [smul_eq_mul]
        ring
    _ = 0 := by rw [integral_sub i1 i2, heq, sub_self]

/-- Integrating the dot product of a flux with a Sobolev gradient defines a continuous linear
functional. -/
theorem exists_flux_functional {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : MemLp F (ENNReal.ofReal (p / (p - 1))) (volume.restrict (B : Set (Fin n → ℝ))))
    {g : (Fin n → ℝ) → ℝ}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (B : Set (Fin n → ℝ)))) :
    ∃ ℓ : StrongDual ℝ (zeroTraceSubspace B p), ∀ z : zeroTraceSubspace B p,
      ℓ z = (∫ x in (B : Set (Fin n → ℝ)),
          dot (F x) ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x))) +
        ∫ x in (B : Set (Fin n → ℝ)), g x * (z : SobolevSpace B p).value x := by
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1))) 1 :=
    (Real.HolderConjugate.conjExponent hp1).ennrealOfReal
  have hFi : ∀ i : Fin n, MemLp (fun x => F x i) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (B : Set (Fin n → ℝ))) := fun i =>
    hF.norm.mono' ((continuous_apply i).comp_aestronglyMeasurable hF.aestronglyMeasurable)
      (ae_of_all _ fun x => norm_le_pi_norm (F x) i)
  choose ℓ hℓ using fun i => exists_grad_functional (W := B) hp1 i (hFi i)
  obtain ⟨ℓv, hℓv⟩ := exists_value_functional (W := B) hp1 hg
  refine ⟨((∑ i, ℓ i) + ℓv).comp (zeroTraceSubspace B p).subtypeL, fun z => ?_⟩
  have hint : ∀ i, Integrable (fun x => (z : SobolevSpace B p).grad x i * F x i)
      (volume.restrict (B : Set (Fin n → ℝ))) := fun i =>
    memLp_one_iff_integrable.1 (MemLp.of_bilin (fun a c : ℝ => a * c) 1
      (memLp_gradCoord (z : SobolevSpace B p) i) (hFi i) continuous_mul
      (ae_of_all _ fun x => by rw [nnNorm_mul, one_mul]))
  have e1 : (((∑ i, ℓ i) + ℓv).comp (zeroTraceSubspace B p).subtypeL) z =
      (∑ i, ∫ x in (B : Set (Fin n → ℝ)), (z : SobolevSpace B p).grad x i * F x i) +
        ∫ x in (B : Set (Fin n → ℝ)), (z : SobolevSpace B p).value x * g x := by
    rw [ContinuousLinearMap.comp_apply, add_apply, sum_apply]
    simp only [Submodule.subtypeL_apply, hℓ, hℓv]
  rw [e1, ← integral_finsetSum _ fun i _ => hint i]
  congr 1
  · congr 1
    funext x
    simp only [dot]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · congr 1
    funext x
    ring

/-- A zero-trace Sobolev element on a bounded open set has norm controlled by its gradient. -/
theorem norm_le_grad {n : ℕ} (hn : 1 ≤ n) {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hB : Bornology.IsBounded (B : Set (Fin n → ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ w : zeroTraceSubspace B p, ‖w‖ ≤ K * ‖(w : SobolevSpace B p).grad‖ := by
  obtain ⟨C, hC⟩ := norm_le_grad_of_memW10_boundedOpen hn p B hB
  refine ⟨(C : ℝ) + 1, by positivity, fun w => ?_⟩
  have h1 : ‖(w : SobolevSpace B p).value‖ ≤ C * ‖(w : SobolevSpace B p).grad‖ :=
    calc ‖(w : SobolevSpace B p).value‖
        = (eLpNorm (⇑(w : SobolevSpace B p).value) (ENNReal.ofReal p)
            (volume.restrict (B : Set (Fin n → ℝ)))).toReal := Lp.norm_def _
      _ ≤ ((C : ENNReal) * eLpNorm (⇑(w : SobolevSpace B p).grad) (ENNReal.ofReal p)
            (volume.restrict (B : Set (Fin n → ℝ)))).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _)) (hC w)
      _ = C * ‖(w : SobolevSpace B p).grad‖ := by
          rw [ENNReal.toReal_mul, ENNReal.coe_toReal, Lp.norm_def]
  calc ‖w‖ = ‖(w : SobolevSpace B p)‖ := rfl
    _ ≤ ‖(w : SobolevSpace B p).value‖ + ‖(w : SobolevSpace B p).grad‖ :=
        norm_le_value_add_grad _
    _ ≤ ((C : ℝ) + 1) * ‖(w : SobolevSpace B p).grad‖ := by linarith

/-- If a zero-trace Sobolev element has zero gradient, its value vanishes almost everywhere. -/
theorem value_eq_zero_of_grad {n : ℕ} (hn : 1 ≤ n) {B : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    {d : zeroTraceSubspace B p}
    (hG : ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))),
      (EuclideanSpace.equiv (Fin n) ℝ) ((d : SobolevSpace B p).grad x) = 0) :
    ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))), (d : SobolevSpace B p).value x = 0 := by
  have hgz : (d : SobolevSpace B p).grad = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [hG] with x hx
    exact (EuclideanSpace.equiv (Fin n) ℝ).injective (hx.trans (map_zero _).symm)
  obtain ⟨Kp, -, hKn⟩ := norm_le_grad hn (p := p) hB
  have hd0 : d = 0 := by
    have h := hKn d
    rw [hgz, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  rw [hd0]
  exact Lp.coeFn_zero _ _ _

end PLaplace
