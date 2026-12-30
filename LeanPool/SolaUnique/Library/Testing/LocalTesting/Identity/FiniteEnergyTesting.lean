/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Identity.CapReduction
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.Action

/-!
# Testing finite-energy fluxes

The flux functional on Sobolev jets allows testing with quasicontinuous
representatives of zero-trace functions.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace PLaplace.Testing

open Metric

/-! ### The flux functional and classes of jets -/

/-- `|ξ · η| ≤ |ξ| |η|` for the frozen dot product and length. -/
theorem KT3_abs_dot_le_len {n : ℕ} (ξ η : Fin n → ℝ) : |dot ξ η| ≤ len ξ * len η := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 η)
  rw [PLaplace.norm_ofLp_eq_len, PLaplace.norm_ofLp_eq_len, PiLp.inner_apply] at h
  simpa [dot, mul_comm] using h

/-- `∫ ‖f‖^p = ‖f‖^p` for `f ∈ Lᵖ`. -/
theorem KT3_integral_norm_rpow {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ} [Fact (1 ≤ p)] (f : Lp E (ENNReal.ofReal p) μ) :
    ∫ x, ‖f x‖ ^ p ∂μ = ‖f‖ ^ p := by
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  have h := (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hp).ne'
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) p
  rw [Lp.norm_def, h, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), ← Real.rpow_mul hI,
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- An `L^{p'}` vector field `A` defines a continuous linear functional `z ↦ ∫ A·Dz` on
`W^{1,p}_0(Ω)` (Hölder). -/
theorem KT3_exists_dual {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) (A : (Fin n → ℝ) → (Fin n → ℝ))
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hA : MemLp (fun x => len (A x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ ℓ : StrongDual ℝ (zeroTraceSubspace Ω p), ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (A x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        ℓ z := by
  have hp0 : 0 < p := by linarith
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  have hint : ∀ y : SobolevSpace Ω p,
      Integrable (fun x => dot (A x) (WithLp.ofLp (y.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      |∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp (y.grad x))| ≤
        (∫ x in (Ω : Set (Fin n → ℝ)), len (A x) ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) *
          ‖y.grad‖ := by
    intro y
    have hm : AEStronglyMeasurable (fun x => dot (A x) (WithLp.ofLp (y.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      PLaplace.continuous_dot.comp_aestronglyMeasurable
        (hAm.prodMk ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable y.grad)))
    have hg : MemLp (fun x => ‖y.grad x‖) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) := (Lp.memLp y.grad).norm
    have hbound : ∀ x, ‖dot (A x) (WithLp.ofLp (y.grad x))‖ ≤ len (A x) * ‖y.grad x‖ := by
      intro x
      rw [Real.norm_eq_abs, PLaplace.norm_ofLp_eq_len]
      exact KT3_abs_dot_le_len _ _
    have hprod : Integrable (fun x => len (A x) * ‖y.grad x‖)
        (volume.restrict (Ω : Set (Fin n → ℝ))) := hA.integrable_mul hg
    have hI : Integrable (fun x => dot (A x) (WithLp.ofLp (y.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      hprod.mono' hm (Eventually.of_forall hbound)
    refine ⟨hI, ?_⟩
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (Eventually.of_forall fun x => PLaplace.len_nonneg (A x))
      (Eventually.of_forall fun x => norm_nonneg (y.grad x)) hA (by simpa using hg)
    have hgnorm : (∫ x in (Ω : Set (Fin n → ℝ)), ‖y.grad x‖ ^ p) ^ (1 / p) = ‖y.grad‖ := by
      rw [KT3_integral_norm_rpow, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne',
        Real.rpow_one]
    rw [hgnorm] at hH
    calc |∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp (y.grad x))|
        = ‖∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp (y.grad x))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in (Ω : Set (Fin n → ℝ)), len (A x) * ‖y.grad x‖ :=
          norm_integral_le_of_norm_le hprod (Eventually.of_forall hbound)
      _ ≤ _ := hH
  set C : ℝ := (∫ x in (Ω : Set (Fin n → ℝ)), len (A x) ^ (p / (p - 1))) ^ (1 / (p / (p - 1)))
  let iN : NormedAddCommGroup (zeroTraceSubspace Ω p) := inferInstance
  let iS : NormedSpace ℝ (zeroTraceSubspace Ω p) := inferInstance
  let L : zeroTraceSubspace Ω p →ₗ[ℝ] ℝ :=
    { toFun := fun z => ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (A x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x))
      map_add' := fun z₁ z₂ => by
        have e : ((z₁ + z₂ : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad =
            (z₁ : SobolevSpace Ω p).grad + (z₂ : SobolevSpace Ω p).grad := rfl
        rw [← integral_add (hint _).1 (hint _).1]
        refine integral_congr_ae ?_
        rw [e]
        filter_upwards [Lp.coeFn_add (z₁ : SobolevSpace Ω p).grad
          (z₂ : SobolevSpace Ω p).grad] with x hx
        rw [hx, Pi.add_apply, WithLp.ofLp_add, PLaplace.dot_add_right]
      map_smul' := fun c z => by
        have e : ((c • z : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad =
            c • (z : SobolevSpace Ω p).grad := rfl
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        rw [e]
        filter_upwards [Lp.coeFn_smul c (z : SobolevSpace Ω p).grad] with x hx
        rw [hx, Pi.smul_apply, WithLp.ofLp_smul, PLaplace.dot_smul] }
  have hLb : ∀ z : zeroTraceSubspace Ω p, ‖L z‖ ≤ C * ‖z‖ := by
    intro z
    rw [Real.norm_eq_abs]
    refine (hint _).2.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg
      (integral_nonneg fun x => Real.rpow_nonneg (PLaplace.len_nonneg _) _) _))
    exact WithLp.norm_snd_le _ ((z : SobolevSpace Ω p) : WithLp (ENNReal.ofReal p)
      (Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))))
  exact ⟨L.mkContinuous C hLb, fun z => ⟨(hint _).1, rfl⟩⟩

/-- A `W^{1,r}(Ω)` jet `(f, H)` is the value and gradient of an element of `W^{1,r}(Ω)`. -/
theorem KT3_exists_elem {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    {f : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)} (hfH : MemSobolev Ω r Fact.out f H) :
    ∃ w : SobolevSpace Ω r, w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] H := by
  have hv : MemLp f (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) := hfH.1
  have hg : MemLp (fun x => (EuclideanSpace.equiv (Fin n) ℝ).symm (H x)) (ENNReal.ofReal r)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hfH.2.1
  have hmem : HasWeakGradient Ω (⇑(hv.toLp _)) (fun x i => (hg.toLp _) x i) := by
    refine PLaplace.hasWeakGradient_congr_ae hfH.2.2 hv.coeFn_toLp.symm ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    funext i
    rw [hx]
    rfl
  refine ⟨⟨WithLp.toLp _ (hv.toLp _, hg.toLp _), hmem⟩, hv.coeFn_toLp, ?_⟩
  filter_upwards [hg.coeFn_toLp] with x hx
  change WithLp.ofLp ((hg.toLp (fun x => (EuclideanSpace.equiv (Fin n) ℝ).symm (H x))) x) = _
  rw [hx]
  rfl

/-! ### Finite-energy testing: supporting lemmas -/

/-- A weak gradient on `Q` is a weak gradient on every open `D ⊆ Q`. -/
theorem KT3_hasWeakGradient_mono {n : ℕ} {Q D : TopologicalSpace.Opens (Fin n → ℝ)}
    (hDQ : (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ))) {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (h : HasWeakGradient Q u G) : HasWeakGradient D u G := by
  intro i ψ hψ hc hs
  obtain ⟨h1, h2, h3⟩ := h i ψ hψ hc (hs.trans hDQ)
  refine ⟨h1.mono_measure (Measure.restrict_mono hDQ le_rfl),
    h2.mono_measure (Measure.restrict_mono hDQ le_rfl), ?_⟩
  have hs' : tsupport (fun x => fderiv ℝ ψ x (Pi.single i 1)) ⊆ (D : Set (Fin n → ℝ)) :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs
  rw [PLaplace.setIntegral_mul_eq_of_tsupport_subset (g := u) hs',
      PLaplace.setIntegral_mul_eq_of_tsupport_subset (g := fun x => G x i) hs]
  rw [PLaplace.setIntegral_mul_eq_of_tsupport_subset (g := u) (hs'.trans hDQ),
    PLaplace.setIntegral_mul_eq_of_tsupport_subset (g := fun x => G x i) (hs.trans hDQ)] at h3
  exact h3

/-- A compact subset of `Q` has a preimage of finite mass in `↥Q` for a locally finite measure. -/
theorem KT3_measure_preimage_lt_top {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (m : Measure Q) [IsLocallyFiniteMeasure m] {L : Set (Fin n → ℝ)} (hL : IsCompact L)
    (hLQ : L ⊆ (Q : Set (Fin n → ℝ))) : m (Subtype.val ⁻¹' L : Set Q) < ⊤ := by
  have hK : IsCompact (Subtype.val ⁻¹' L : Set Q) := by
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, hLQ hx⟩, rfl⟩]
    exact hL
  exact hK.measure_lt_top

/-- Integrals against a measure on `↥Q` of functions vanishing off an open `D ⊆ Q` are integrals
against its transfer to `↥D`. -/
theorem KT3_integral_transfer {n : ℕ} {Q D : TopologicalSpace.Opens (Fin n → ℝ)}
    (σ : Measure Q) (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, x ∉ (D : Set (Fin n → ℝ)) → f x = 0) :
    ∫ y : D, f y ∂(Measure.comap (Subtype.val : D → Fin n → ℝ)
        (σ.map (Subtype.val : Q → Fin n → ℝ))) = ∫ y : Q, f y ∂σ := by
  have h1 : ∫ y : D, f y ∂(Measure.comap (Subtype.val : D → Fin n → ℝ)
      (σ.map (Subtype.val : Q → Fin n → ℝ))) =
      ∫ x in (D : Set (Fin n → ℝ)), f x ∂(σ.map (Subtype.val : Q → Fin n → ℝ)) :=
    integral_subtype_comap D.isOpen.measurableSet f
  have hemb : MeasurableEmbedding (Subtype.val : Q → Fin n → ℝ) :=
    MeasurableEmbedding.subtypeVal Q.isOpen.measurableSet
  rw [h1, ← integral_indicator D.isOpen.measurableSet, hemb.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : (y : Fin n → ℝ) ∈ (D : Set (Fin n → ℝ))
  · exact Set.indicator_of_mem hy f
  · change (D : Set (Fin n → ℝ)).indicator f y = f y
    rw [Set.indicator_of_notMem hy, hf _ hy]

/-- The transfer of a locally finite measure on `↥Q` to an open `D ⋐ Q` is finite. -/
theorem KT3_isFiniteMeasure_transfer {n : ℕ} {Q D : TopologicalSpace.Opens (Fin n → ℝ)}
    (σ : Measure Q) [IsLocallyFiniteMeasure σ] (hDc : IsCompact (closure (D : Set (Fin n → ℝ))))
    (hDQ : closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ))) :
    IsFiniteMeasure (Measure.comap (Subtype.val : D → Fin n → ℝ)
      (σ.map (Subtype.val : Q → Fin n → ℝ))) := by
  constructor
  have hemb : MeasurableEmbedding (Subtype.val : D → Fin n → ℝ) :=
    MeasurableEmbedding.subtypeVal D.isOpen.measurableSet
  rw [hemb.comap_apply, Set.image_univ,
    Subtype.range_coe, Measure.map_apply measurable_subtypeVal D.isOpen.measurableSet]
  exact (measure_mono (Set.preimage_mono subset_closure)).trans_lt
    (KT3_measure_preimage_lt_top σ hDc hDQ)

/-- `g(z) φ` is quasi continuous on `ℝⁿ` when `z` is quasi continuous on an open `D` containing
the support of the continuous `φ`. -/
theorem KT3_isQuasiContinuousOn_mul {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    {D : TopologicalSpace.Opens (Fin n → ℝ)} {z φ : (Fin n → ℝ) → ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) (hφ : Continuous φ) (hφD : tsupport φ ⊆ (D : Set (Fin n → ℝ)))
    (hz : IsQuasiContinuousOn p (D : Set (Fin n → ℝ)) z) :
    IsQuasiContinuousOn p Set.univ (fun x => g (z x) * φ x) := by
  intro ε hε
  obtain ⟨G, hGo, hGc, hcont⟩ := hz ε hε
  refine ⟨G, hGo, hGc, fun x hx => ?_⟩
  by_cases hxD : x ∈ (D : Set (Fin n → ℝ))
  · have h1 : ContinuousWithinAt (fun x => g (z x) * φ x) ((D : Set (Fin n → ℝ)) \ G) x :=
      ((hg.comp_continuousOn hcont).mul hφ.continuousOn) x ⟨hxD, hx.2⟩
    exact h1.mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨D, D.isOpen, hxD, fun y hy => ⟨hy.1, hy.2.2⟩⟩)
  · have hxs : x ∉ tsupport φ := fun h => hxD (hφD h)
    have e : (fun x => g (z x) * φ x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxs] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    exact (continuousAt_const.congr e.symm).continuousWithinAt

/-- The flux `b(x, G)` of `G ∈ Lᵖ(D)` has length in `L^{p'}(D)`. -/
theorem KT3_flux_memLp {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hp : 1 < p)
    (hb : Positive.StructureOn D p ν Λ b) (hΛ : 0 ≤ Λ) {Gv : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : MemLp Gv (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ)))) :
    MemLp (fun x => len (b x (Gv x))) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (D : Set (Fin n → ℝ))) := by
  have hp1 : 0 < p - 1 := by linarith
  have hAm := PLaplace.aestronglyMeasurable_flux hb.2.1 hG.aestronglyMeasurable
  have hlenm : AEStronglyMeasurable (fun x => len (b x (Gv x)))
      (volume.restrict (D : Set (Fin n → ℝ))) :=
    PLaplace.continuous_len.comp_aestronglyMeasurable hAm
  have hpow : MemLp (fun x => ‖len (Gv x)‖ ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (D : Set (Fin n → ℝ))) := by
    have h := (PLaplace.memLp_len hG).norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp1.le, ← ENNReal.ofReal_div_of_pos hp1] at h
    exact h
  refine (hpow.const_mul Λ).of_le hlenm ?_
  filter_upwards [hb.2.2] with x hx
  have h1 : ‖len (b x (Gv x))‖ = len (b x (Gv x)) := Real.norm_of_nonneg (PLaplace.len_nonneg _)
  have h2 : ‖Λ * ‖len (Gv x)‖ ^ (p - 1)‖ = Λ * len (Gv x) ^ (p - 1) := by
    rw [Real.norm_of_nonneg (PLaplace.len_nonneg (Gv x)),
      Real.norm_of_nonneg (mul_nonneg hΛ (Real.rpow_nonneg (PLaplace.len_nonneg _) _))]
  rw [h1, h2]
  exact (hx (Gv x)).2

/-! ### Finite-energy testing -/

/-- Finite-energy testing, general form. Let `v ∈ W^{1,p}_loc(Q)` have gradient `Gv` and let `σ` be
a locally finite measure on `↥Q` with `∫_Q b(x, Gv) · Dψ = ∫ ψ dσ` for every smooth `ψ` with compact
support in `Q`. Then for every bounded `F ∈ W^{1,p}_loc(Q)` with gradient `HF` and a version `zF`
quasi continuous on every `D ⋐ Q`, every smooth test `φ`, and any `w` equal to `zF` q.e. on `Q`,
`∫ φ b(x, Gv) · HF + ∫ F b(x, Gv) · Dφ = ∫ w φ dσ`: on a patch `D ⋐ Q` the product `F φ` lies in
`W^{1,p}_0(D)` by the product rule and compact support; the flux functional is continuous on
`W^{1,p}_0(D)` (Hölder); the transfer
of `σ` to `D` represents it on tests and is diffuse (diffuseness from a smooth-test bound); the
dual action formula for bounded Sobolev tests evaluates it at `F φ` through the
quasi continuous representative `zF φ`. -/
theorem KT3_flux_test {n : ℕ} (hn : 0 < n) {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : Positive.StructureOn Q p ν Λ b) (hΛ : 0 ≤ Λ) {v : (Fin n → ℝ) → ℝ}
    {Gv : (Fin n → ℝ) → (Fin n → ℝ)} (hv : MemSobolevLoc Q p hp.le v Gv)
    (σ : Measure Q) [IsLocallyFiniteMeasure σ]
    (hσ : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Q : Set (Fin n → ℝ)) →
      ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (Gv x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)) =
        ∫ y : Q, ψ y ∂σ)
    {F zF : (Fin n → ℝ) → ℝ} {HF : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : MemSobolevLoc Q p hp.le F HF) {B : ℝ} (hFB : ∀ x, |F x| ≤ B)
    (hzF : zF =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] F)
    (hzqc : ∀ D : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (D : Set (Fin n → ℝ))) →
      closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      IsQuasiContinuousOn p (D : Set (Fin n → ℝ)) zF)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ))) {w : (Fin n → ℝ) → ℝ}
    (hzw : QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => zF x = w x)) :
    (∫ x in (Q : Set (Fin n → ℝ)), φ x * dot (b x (Gv x)) (HF x)) +
      (∫ x in (Q : Set (Fin n → ℝ)), F x *
        dot (b x (Gv x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) =
      ∫ y : Q, w y * φ y ∂σ := by
  -- The patch `D ⋐ Q` around the support of `φ`.
  obtain ⟨D, hLD, hDc, hDQc⟩ := PLaplace.exists_open_between_compact_and_open (Q := Q) hφc hφQ
  have hDQ : (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := subset_closure.trans hDQc
  have hDb : Bornology.IsBounded (D : Set (Fin n → ℝ)) := hDc.isBounded.subset subset_closure
  have : IsFiniteMeasure (volume.restrict (D : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hDb.measure_lt_top.ne
  -- Bounds for the test and its gradient.
  have hDφc : Continuous (fun x i => fderiv ℝ φ x (Pi.single i 1) : (Fin n → ℝ) → Fin n → ℝ) :=
    continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφs : HasCompactSupport
      (fun x i => fderiv ℝ φ x (Pi.single i 1) : (Fin n → ℝ) → Fin n → ℝ) :=
    (hφc.fderiv ℝ).comp_left (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ => fun i => L (Pi.single i 1))
      (by funext i; simp)
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  have hφB : ∀ x, |φ x| ≤ Cφ := fun x => by simpa [Real.norm_eq_abs] using hCφ x
  obtain ⟨CL, hCL⟩ := (PLaplace.continuous_len.comp hDφc).bounded_above_of_compact_support
    (hDφs.comp_left (g := len) (by simp [len, dot]))
  have hCLB : ∀ x, len (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ CL := fun x =>
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCL x)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hFB 0)
  -- The jets on `D`.
  have hvD : MemSobolev D p hp.le v Gv :=
    ⟨hv.1 D hDc hDQc, hv.2.1 D hDc hDQc, KT3_hasWeakGradient_mono hDQ hv.2.2⟩
  have hFD : MemSobolev D p hp.le F HF :=
    ⟨hF.1 D hDc hDQc, hF.2.1 D hDc hDQc, KT3_hasWeakGradient_mono hDQ hF.2.2⟩
  have hFTop : MemLp F ⊤ (volume.restrict (D : Set (Fin n → ℝ))) :=
    memLp_top_of_bound hFD.1.aestronglyMeasurable B (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hFB x)
  have hφJ : MemSobolev D p hp.le φ (fun x i => fderiv ℝ φ x (Pi.single i 1)) :=
    ⟨(hφ.continuous.memLp_of_hasCompactSupport (μ := volume) hφc).restrict _,
      (hDφc.memLp_of_hasCompactSupport (μ := volume) hDφs).restrict _,
      PLaplace.hasWeakGradient_of_contDiff hφ⟩
  have hφTop : MemLp φ ⊤ (volume.restrict (D : Set (Fin n → ℝ))) :=
    (hφ.continuous.memLp_of_hasCompactSupport (μ := volume) hφc).restrict _
  obtain ⟨hprodJ, -⟩ := bounded_mul_jet hp.le hFD hφJ hFTop hφTop
  obtain ⟨w₀, hw₀v, hw₀g⟩ := KT3_exists_elem hprodJ
  have hw₀mem : w₀ ∈ zeroTraceSubspace D p := by
    refine mem_zeroTraceSubspace_of_isCompact w₀ hφc hLD ?_
    filter_upwards [hw₀v] with x hx hxK
    rw [hx]
    rw [image_eq_zero_of_notMem_tsupport hxK, mul_zero]
  let W : zeroTraceSubspace D p := ⟨w₀, hw₀mem⟩
  -- The flux functional on `W^{1,p}_0(D)`.
  have hbD : Positive.StructureOn D p ν Λ b :=
    ⟨hb.1, ⟨fun ξ => (hb.2.1.1 ξ).mono_measure (Measure.restrict_mono hDQ le_rfl),
      ae_restrict_of_ae_restrict_of_subset hDQ hb.2.1.2⟩,
      ae_restrict_of_ae_restrict_of_subset hDQ hb.2.2⟩
  have hAm := PLaplace.aestronglyMeasurable_flux hbD.2.1 hvD.2.1.aestronglyMeasurable
  have hAp := KT3_flux_memLp hp hbD hΛ hvD.2.1
  obtain ⟨ℓ, hℓ⟩ := KT3_exists_dual hp (fun x => b x (Gv x)) hAm hAp
  -- The measure on `D`.
  let σD : Measure D :=
    Measure.comap (Subtype.val : D → Fin n → ℝ) (σ.map (Subtype.val : Q → Fin n → ℝ))
  have : IsFiniteMeasure σD := KT3_isFiniteMeasure_transfer σ hDc hDQc
  have hrep : RepresentsOnTests D p σD ℓ := by
    intro ψ w' hψ hψc hψD _ hw'g
    rw [← (hℓ w').2]
    have e1 : ∫ x in (D : Set (Fin n → ℝ)),
        dot (b x (Gv x)) (WithLp.ofLp ((w' : SobolevSpace D p).grad x)) =
        ∫ x in (D : Set (Fin n → ℝ)),
          dot (b x (Gv x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)) := by
      refine integral_congr_ae ?_
      filter_upwards [hw'g] with x hx
      rw [hx]
    have e2 : ∫ x in (Q : Set (Fin n → ℝ)),
        dot (b x (Gv x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)) =
        ∫ x in (D : Set (Fin n → ℝ)),
          dot (b x (Gv x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hDQ
        fun x hx => ?_
      have hx' : x ∉ tsupport (fderiv ℝ ψ) := fun h => hx.2 (hψD (tsupport_fderiv_subset ℝ h))
      rw [image_eq_zero_of_notMem_tsupport hx']
      simp [dot]
    rw [e1, ← e2, hσ ψ hψ hψc (hψD.trans hDQ)]
    exact (KT3_integral_transfer σ ψ fun x hx => image_eq_zero_of_notMem_tsupport
      fun h => hx (hψD h)).symm
  -- `σ` is diffuse on `D` (diffuseness from a smooth-test bound).
  have hdiff := Capacity.diffuse_of_testBound hn hp D hDb σD ‖ℓ‖₊
    fun ψ w' hψ hψc hψD hw'v hw'g => by
      rw [← hrep ψ w' hψ hψc hψD hw'v hw'g, coe_nnNorm, ← Real.norm_eq_abs]
      exact @ContinuousLinearMap.le_opNorm ℝ ℝ _ ℝ _ _ _ _ (zeroTraceSubspace D p).normedSpace _
        (RingHom.id ℝ) _ ℓ w'
  -- The dual action on `W` with the representative `zF φ`.
  obtain ⟨Z, hZ⟩ := exists_zeroExtension D p
  have hrepF : IsQuasiContinuousRep p (Z W) (fun x => id (zF x) * φ x) := by
    refine ⟨KT3_isQuasiContinuousOn_mul continuous_id hφ.continuous hLD (hzqc D hDc hDQc), ?_⟩
    refine EventuallyEq.trans ?_ (hZ W).1.symm
    refine ae_of_ae_restrict_of_ae_restrict_compl (D : Set (Fin n → ℝ)) ?_ ?_
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet, hw₀v,
        ae_restrict_of_ae_restrict_of_subset hDQ hzF] with x hxD hxw hxz
      rw [Set.indicator_of_mem hxD]
      change zF x * φ x = w₀.value x
      rw [hxw, hxz]
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet.compl] with x hx
      rw [Set.indicator_of_notMem hx]
      change zF x * φ x = 0
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hLD h)), mul_zero]
  have hWb : ∃ M : ℝ≥0, ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))),
      |(W : SobolevSpace D p).value x| ≤ M := by
    refine ⟨Real.toNNReal (B * Cφ), ?_⟩
    filter_upwards [hw₀v] with x hx
    change |w₀.value x| ≤ _
    rw [hx]
    refine le_trans ?_ (Real.le_coe_toNNReal _)
    change |F x * φ x| ≤ B * Cφ
    rw [abs_mul]
    exact mul_le_mul (hFB x) (hφB x) (abs_nonneg _) hB0
  obtain ⟨-, hEP5⟩ := Capacity.energyExtension_apply hn hp D hDb σD ℓ hrep W hWb (Z W) (hZ W).1
    _ hrepF
  -- The right-hand side: `zF = w` `σ`-a.e. on `D`.
  have hq : IsPolar p (Subtype.val '' {x : D | ¬ zF x = w x}) := by
    have hle : capacity p (Subtype.val '' {x : D | ¬ zF x = w x}) ≤
        capacity p {x | x ∈ (Q : Set (Fin n → ℝ)) ∧ ¬ zF x = w x} :=
      Capacity.wholeCap_mono hp (by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨hDQ x.property, hx⟩)
    have h0 : capacity p {x | x ∈ (Q : Set (Fin n → ℝ)) ∧ ¬ zF x = w x} = 0 := hzw
    exact le_antisymm (hle.trans h0.le) bot_le
  have hae := Capacity.ae_of_qe_of_diffuse hp (D : Set (Fin n → ℝ)) D.isOpen.measurableSet
    hdiff hq
  have hR : ∫ x : D, id (zF x) * φ x ∂σD = ∫ y : Q, w y * φ y ∂σ := by
    rw [← KT3_integral_transfer (D := D) σ (fun x => w x * φ x) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hLD h)), mul_zero]]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    change zF x * φ x = w x * φ x
    rw [hx]
  -- The left-hand side: the flux functional at `W`.
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  have hLL : Integrable (fun x => len (b x (Gv x)) * len (HF x))
      (volume.restrict (D : Set (Fin n → ℝ))) := hAp.integrable_mul (PLaplace.memLp_len hFD.2.1)
  have hL1 : Integrable (fun x => len (b x (Gv x))) (volume.restrict (D : Set (Fin n → ℝ))) :=
    hAp.integrable (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((one_le_div (by linarith)).2 (by linarith)))
  have hT1 : IntegrableOn (fun x => φ x * dot (b x (Gv x)) (HF x)) (D : Set (Fin n → ℝ)) := by
    refine (hLL.const_mul Cφ).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact hφ.continuous.aestronglyMeasurable.mul
        (KT3_aesm_dot hAm hFD.2.1.aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hφB x) (KT3_abs_dot_le_len _ _) (abs_nonneg _) hCφ0
  have hT2 : IntegrableOn (fun x => F x *
      dot (b x (Gv x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) (D : Set (Fin n → ℝ)) := by
    refine (hL1.const_mul (B * CL)).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact hFD.1.aestronglyMeasurable.mul (KT3_aesm_dot hAm hDφc.aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_mul]
      calc |F x| * |dot (b x (Gv x)) (fun i => fderiv ℝ φ x (Pi.single i 1))|
          ≤ B * (len (b x (Gv x)) * CL) :=
            mul_le_mul (hFB x) ((KT3_abs_dot_le_len _ _).trans
              (mul_le_mul_of_nonneg_left (hCLB x) (PLaplace.len_nonneg _))) (abs_nonneg _) hB0
        _ = B * CL * len (b x (Gv x)) := by ring
  have hLHS : ℓ W = (∫ x in (D : Set (Fin n → ℝ)), φ x * dot (b x (Gv x)) (HF x)) +
      ∫ x in (D : Set (Fin n → ℝ)), F x *
        dot (b x (Gv x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    rw [← (hℓ W).2, ← integral_add hT1 hT2]
    refine integral_congr_ae ?_
    filter_upwards [hw₀g] with x hx
    change dot (b x (Gv x)) (WithLp.ofLp (w₀.grad x)) = _
    rw [hx]
    simp only [PLaplace.dot_add_right, PLaplace.dot_smul]
    ring
  have e1 : (∫ x in (Q : Set (Fin n → ℝ)), φ x * dot (b x (Gv x)) (HF x)) =
      ∫ x in (D : Set (Fin n → ℝ)), φ x * dot (b x (Gv x)) (HF x) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hDQ fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hLD h)), zero_mul]
  have e2 : (∫ x in (Q : Set (Fin n → ℝ)), F x *
      dot (b x (Gv x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) =
      ∫ x in (D : Set (Fin n → ℝ)), F x *
        dot (b x (Gv x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet hDQ fun x hx => by
      have hx' : x ∉ tsupport (fderiv ℝ φ) :=
        fun h => hx.2 (hLD (tsupport_fderiv_subset ℝ h))
      rw [image_eq_zero_of_notMem_tsupport hx']
      simp [dot]
  rw [e1, e2, ← hLHS, hEP5, hR]

/-- Finite-energy testing. Let `v ∈ W^{1,p}_loc(Q)` have gradient `Gv`, let `z` be a version of
`v` quasi continuous on every `D ⋐ Q`, and let `σ` be a locally finite measure on `↥Q` with
`∫_Q b(x, Gv) · Dψ = ∫ ψ dσ` for every smooth `ψ` with compact support in `Q`. Then for a bounded
Lipschitz `g`, a smooth test `φ` and any `w` equal to `z` quasi everywhere on `Q`,
`∫ g'(v) φ b(x, Gv) · Gv + ∫ g(v) b(x, Gv) · Dφ = ∫ g(w) φ dσ`: `KT3_flux_test` with
`F = g(v)`, gradient `g'(v) Gv` (the Lipschitz chain rule) and quasi continuous version `g(z)`. -/
theorem KT3_finite_energy_test {n : ℕ} (hn : 0 < n) {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : Positive.StructureOn Q p ν Λ b) (hΛ : 0 ≤ Λ) {v z : (Fin n → ℝ) → ℝ}
    {Gv : (Fin n → ℝ) → (Fin n → ℝ)} (hv : MemSobolevLoc Q p hp.le v Gv)
    (hzv : z =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] v)
    (hzqc : ∀ D : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (D : Set (Fin n → ℝ))) →
      closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      IsQuasiContinuousOn p (D : Set (Fin n → ℝ)) z)
    (σ : Measure Q) [IsLocallyFiniteMeasure σ]
    (hσ : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Q : Set (Fin n → ℝ)) →
      ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (Gv x)) (fun i => fderiv ℝ ψ x (Pi.single i 1)) =
        ∫ y : Q, ψ y ∂σ)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ))) {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {B : ℝ} (hgB : ∀ t, |g t| ≤ B) {w : (Fin n → ℝ) → ℝ}
    (hzw : QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => z x = w x)) :
    (∫ x in (Q : Set (Fin n → ℝ)), deriv g (v x) * φ x * dot (b x (Gv x)) (Gv x)) +
      (∫ x in (Q : Set (Fin n → ℝ)), g (v x) *
        dot (b x (Gv x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) =
      ∫ y : Q, g (w y) * φ y ∂σ := by
  -- `F = g(v)` with gradient `g'(v) Gv` (the Lipschitz chain rule), and its version `g(z)`.
  have hF := lipschitz_comp_locJet hp.le hv hg
  have hzF : (fun x => g (z x)) =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (g ∘ v) := by
    filter_upwards [hzv] with x hx
    rw [Function.comp_apply, hx]
  have hzFqc : ∀ D : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (D : Set (Fin n → ℝ))) →
      closure (D : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) →
      IsQuasiContinuousOn p (D : Set (Fin n → ℝ)) (fun x => g (z x)) := by
    intro D hDc hDQ ε hε
    obtain ⟨G, hGo, hGc, hcont⟩ := hzqc D hDc hDQ ε hε
    exact ⟨G, hGo, hGc, hg.continuous.comp_continuousOn hcont⟩
  have hzw' : QuasiEverywhereOn p (Q : Set (Fin n → ℝ)) (fun x => g (z x) = g (w x)) := by
    have hle : capacity p {x | x ∈ (Q : Set (Fin n → ℝ)) ∧ ¬ g (z x) = g (w x)} ≤
        capacity p {x | x ∈ (Q : Set (Fin n → ℝ)) ∧ ¬ z x = w x} :=
      Capacity.wholeCap_mono hp (by
        rintro x ⟨hxQ, hx⟩
        exact ⟨hxQ, fun he => hx (by rw [he])⟩)
    have h0 : capacity p {x | x ∈ (Q : Set (Fin n → ℝ)) ∧ ¬ z x = w x} = 0 := hzw
    exact le_antisymm (hle.trans h0.le) bot_le
  have key := KT3_flux_test hn hp hb hΛ hv σ hσ hF (B := B) (fun x => hgB (v x)) hzF hzFqc hφ
    hφc hφQ hzw'
  rw [← key]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change deriv g (v x) * φ x * dot (b x (Gv x)) (Gv x) =
    φ x * dot (b x (Gv x)) (deriv g (v x) • Gv x)
  rw [PLaplace.dot_smul]
  ring

end PLaplace.Testing
