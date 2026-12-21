/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.PackedLimit.HeatFactors
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.CompactContinuum
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.GaussianHit

/-! Compact hit coupling, cemetery extensions, and the two signed tails. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.TASEP

open KPZFixedPoint

/-- A hitting point or a cemetery state representing no hit. -/
abbrev PackedLimitCemetery := Unit ⊕ HitPoint

/-- Extend a hitting factor to the cemetery state by zero. -/
noncomputable def packedLimitCemeteryFactor {m : ℕ} (f : HitPoint → PackedLimitSite m → ℝ)
    (p : PackedLimitCemetery) : PackedLimitSite m → ℝ := Sum.elim (fun _ => 0) f p

private theorem cemetery_measurable {m : ℕ} {f : HitPoint → PackedLimitSite m → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (packedLimitCemeteryFactor f)) := by
  let e := MeasurableEquiv.sumProdDistrib Unit HitPoint (PackedLimitSite m)
  have hm : Measurable ((Sum.elim (fun _ : Unit × PackedLimitSite m => (0 : ℝ))
      (Function.uncurry f)) ∘ e) := (measurable_const.sumElim hf).comp e.measurable
  convert hm using 1
  funext p
  rcases p with ⟨p | p, u⟩ <;> rfl

private theorem cemetery_ae {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    {μ : Measure HitPoint} {f : Θ → PackedLimitCemetery} (hf : Measurable f)
    (hm : (ν.map f).restrict (range (Sum.inr : HitPoint → PackedLimitCemetery)) = μ.map Sum.inr)
    {P : HitPoint → Prop} (hp : ∀ᵐ p ∂μ, P p) :
    ∀ᵐ p ∂ν, Sum.elim (fun _ => True) P (f p) := by
  let S := range (Sum.inr : HitPoint → PackedLimitCemetery)
  have hS : MeasurableSet S := measurableSet_range_inr
  have he : MeasurableEmbedding (Sum.inr : HitPoint → PackedLimitCemetery) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ hs => hs.inr_image⟩
  have hh : ∀ᵐ p ∂(ν.map f).restrict S, Sum.elim (fun _ => True) P p := by
    rw [hm, he.ae_map_iff]
    exact hp
  apply ae_of_ae_map hf.aemeasurable
  filter_upwards [(ae_restrict_iff' hS).mp hh] with p hp
  cases p with
  | inl p => trivial
  | inr p => exact hp (mem_range_self p)

private theorem cemetery_integral {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    {μ : Measure HitPoint} {f : Θ → PackedLimitCemetery} (hf : Measurable f)
    (hm : (ν.map f).restrict (range (Sum.inr : HitPoint → PackedLimitCemetery)) = μ.map Sum.inr)
    {g : HitPoint → ℝ} (hg : Measurable g) :
    (∫ p, Sum.elim (fun _ => 0) g (f p) ∂ν) = ∫ p, g p ∂μ := by
  let G := Sum.elim (fun _ : Unit => (0 : ℝ)) g
  let S := range (Sum.inr : HitPoint → PackedLimitCemetery)
  have hS : MeasurableSet S := measurableSet_range_inr
  have hG : Measurable G := measurable_const.sumElim hg
  have he : S.indicator G = G := by
    funext p
    cases p with
    | inl p => rw [indicator_of_notMem (show Sum.inl p ∉ S from by simp [S])]; rfl
    | inr p => exact indicator_of_mem (mem_range_self p) _
  change (∫ p, G (f p) ∂ν) = _
  rw [← integral_map hf.aemeasurable hG.aestronglyMeasurable, ← he,
    integral_indicator hS, hm, integral_map measurable_inr.aemeasurable hG.aestronglyMeasurable]
  rfl

private theorem cemetery_product {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    {μ : Measure HitPoint} {f : Θ → PackedLimitCemetery} (hf : Measurable f)
    (hm : (ν.map f).restrict (range (Sum.inr : HitPoint → PackedLimitCemetery)) = μ.map Sum.inr)
    {m : ℕ} {A B : HitPoint → PackedLimitSite m → ℝ}
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (u v : PackedLimitSite m) :
    (∫ p, packedLimitCemeteryFactor A (f p) u *
      packedLimitCemeteryFactor B (f p) v ∂ν) = ∫ p, A p u * B p v ∂μ := by
  have hg : Measurable (fun p => A p u * B p v) :=
    (hA.comp (measurable_id.prodMk measurable_const)).mul
      (hB.comp (measurable_id.prodMk measurable_const))
  rw [← cemetery_integral ν hf hm hg]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    cases hfp : f p <;> simp [packedLimitCemeteryFactor, hfp]

private theorem cemetery_square {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    {μ : Measure HitPoint} {f : Θ → PackedLimitCemetery} (hf : Measurable f)
    (hm : (ν.map f).restrict (range (Sum.inr : HitPoint → PackedLimitCemetery)) = μ.map Sum.inr)
    {m : ℕ} (b : Fin m → ℝ) {A : HitPoint → PackedLimitSite m → ℝ}
    (hA : ∀ᵐ p ∂μ, Integrable (fun u => A p u ^ 2) (fredholmMeasure b)) :
    ∀ᵐ p ∂ν, Integrable (fun u => packedLimitCemeteryFactor A (f p) u ^ 2) (fredholmMeasure b) := by
  filter_upwards [cemetery_ae ν hf hm hA] with p hp
  revert hp
  cases f p with
  | inl p =>
    intro _
    simp only [packedLimitCemeteryFactor, Sum.elim_inl, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0)]
    exact integrable_zero _ _ _
  | inr p => exact id

private theorem cemetery_bound {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ)
    {μ : Measure HitPoint} {f : Θ → PackedLimitCemetery} (hf : Measurable f)
    (hm : (ν.map f).restrict (range (Sum.inr : HitPoint → PackedLimitCemetery)) = μ.map Sum.inr)
    {m : ℕ} {A : HitPoint → PackedLimitSite m → ℝ} (u : PackedLimitSite m)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ᵐ p ∂μ, ‖A p u‖ ≤ C) :
    ∀ᵐ p ∂ν, ‖packedLimitCemeteryFactor A (f p) u‖ ≤ C := by
  filter_upwards [cemetery_ae ν hf hm hA] with p hp
  revert hp
  cases f p with
  | inl p => simpa only [packedLimitCemeteryFactor, Sum.elim_inl, Pi.zero_apply, norm_zero] using
      (fun _ : True => hC)
  | inr p => exact id

private theorem core_product_integrable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ}
    [IsFiniteMeasure ν] {f g : Θ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {U V : ℝ} (hU : 0 ≤ U) (_hV : 0 ≤ V)
    (h₁ : ∀ᵐ p ∂ν, ‖f p‖ ≤ U) (h₂ : ∀ᵐ p ∂ν, ‖g p‖ ≤ V) :
    Integrable (fun p => f p * g p) ν :=
  (integrable_const (U * V)).mono' (hf.mul hg).aestronglyMeasurable <| by
    filter_upwards [h₁, h₂] with p hp hq
    simpa only [norm_mul] using mul_le_mul hp hq (norm_nonneg _) hU

private theorem core_rep {m : ℕ} (b : Fin m → ℝ)
    (ν : Measure (PackedLimitCemetery × PackedLimitCemetery)) [IsFiniteMeasure ν]
    (μd μc : Measure HitPoint)
    (h₁ : (ν.map Prod.fst).restrict (range (Sum.inr : HitPoint → PackedLimitCemetery)) = μd.map
      Sum.inr)
    (h₂ : (ν.map Prod.snd).restrict (range (Sum.inr : HitPoint → PackedLimitCemetery)) = μc.map
      Sum.inr)
    (A B a c : HitPoint → PackedLimitSite m → ℝ)
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (ha : Measurable (Function.uncurry a)) (hc : Measurable (Function.uncurry c))
    (hSd : ∀ᵐ p ∂μd, Integrable (fun u => A p u ^ 2) (fredholmMeasure b) ∧
      Integrable (fun u => B p u ^ 2) (fredholmMeasure b))
    (hSc : ∀ᵐ p ∂μc, Integrable (fun u => a p u ^ 2) (fredholmMeasure b) ∧
      Integrable (fun u => c p u ^ 2) (fredholmMeasure b))
    (hBd : ∀ u ∈ Fredholm.thresholdSet b, ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧
      ∀ᵐ p ∂μd, ‖A p u‖ ≤ U ∧ ‖B p u‖ ≤ V)
    (hBc : ∀ u ∈ Fredholm.thresholdSet b, ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧
      ∀ᵐ p ∂μc, ‖a p u‖ ≤ U ∧ ‖c p u‖ ≤ V) :
    let A' := fun p : PackedLimitCemetery × PackedLimitCemetery => packedLimitCemeteryFactor A p.1
    let B' := fun p : PackedLimitCemetery × PackedLimitCemetery => packedLimitCemeteryFactor B p.1
    let a' := fun p : PackedLimitCemetery × PackedLimitCemetery => packedLimitCemeteryFactor a p.2
    let c' := fun p : PackedLimitCemetery × PackedLimitCemetery => packedLimitCemeteryFactor c p.2
    let μ := fredholmMeasure b
    let mass := fun p => factorL2 μ (A' p - a' p) * factorL2 μ (B' p) +
      factorL2 μ (a' p) * factorL2 μ (B' p - c' p)
    Integrable mass ν →
      PackedLimitRep b (fun u v =>
        (∫ p, A p u * B p v ∂μd) - ∫ p, a p u * c p v ∂μc) (∫ p, mass p ∂ν) := by
  intro A' B' a' c' μ mass hm
  have hA' : Measurable (Function.uncurry A') :=
    (cemetery_measurable hA).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hB' : Measurable (Function.uncurry B') :=
    (cemetery_measurable hB).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have ha' : Measurable (Function.uncurry a') :=
    (cemetery_measurable ha).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hc' : Measurable (Function.uncurry c') :=
    (cemetery_measurable hc).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hsq : ∀ᵐ p ∂ν, Integrable (fun u => A' p u ^ 2) μ ∧ Integrable (fun u => B' p u ^ 2) μ ∧
      Integrable (fun u => a' p u ^ 2) μ ∧ Integrable (fun u => c' p u ^ 2) μ := by
    filter_upwards [cemetery_square ν measurable_fst h₁ b (hSd.mono fun _ => And.left),
      cemetery_square ν measurable_fst h₁ b (hSd.mono fun _ => And.right),
      cemetery_square ν measurable_snd h₂ b (hSc.mono fun _ => And.left),
      cemetery_square ν measurable_snd h₂ b (hSc.mono fun _ => And.right)] with p hA hB ha hc
    exact ⟨hA, hB, ha, hc⟩
  have hev (u) (hu : u ∈ Fredholm.thresholdSet b) (v) (hv : v ∈ Fredholm.thresholdSet b) :
      Integrable (fun p => A' p u * B' p v) ν ∧
        Integrable (fun p => a' p u * B' p v) ν ∧ Integrable (fun p => a' p u * c' p v) ν := by
    obtain ⟨U, _, hU, _, hUd⟩ := hBd u hu
    obtain ⟨_, V, _, hV, hVd⟩ := hBd v hv
    obtain ⟨W, _, hW, _, hUc⟩ := hBc u hu
    obtain ⟨_, Z, _, hZ, hVc⟩ := hBc v hv
    have hAu := cemetery_bound ν measurable_fst h₁ u hU (hUd.mono fun _ => And.left)
    have hBv := cemetery_bound ν measurable_fst h₁ v hV (hVd.mono fun _ => And.right)
    have hau := cemetery_bound ν measurable_snd h₂ u hW (hUc.mono fun _ => And.left)
    have hcv := cemetery_bound ν measurable_snd h₂ v hZ (hVc.mono fun _ => And.right)
    have hAU := hA'.comp (measurable_id.prodMk (measurable_const (a := u)))
    have hBV := hB'.comp (measurable_id.prodMk (measurable_const (a := v)))
    have haU := ha'.comp (measurable_id.prodMk (measurable_const (a := u)))
    have hcV := hc'.comp (measurable_id.prodMk (measurable_const (a := v)))
    exact ⟨core_product_integrable hAU hBV hU hV hAu hBv,
      core_product_integrable haU hBV hW hV hau hBv,
      core_product_integrable haU hcV hW hZ hau hcv⟩
  refine packedLimitRep_congr
    (packedLimitRep_telescope b ν A' B' a' c' 1 (by norm_num) hA' hB' ha' hc' hsq hev hm) ?_
  intro u _ v _
  rw [one_mul, cemetery_product ν measurable_fst h₁ hA hB u v,
    cemetery_product ν measurable_snd h₂ ha hc u v]

/-- The coupling property for packed and continuum hitting measures restricted to a common box. -/
abbrev PackedLimitCoreCoupling : Prop :=
  ∀ {k m : ℕ} (h : PackedWedge k)
    (r : Positive) (ξ b : Fin m → ℝ) (R η : ℝ) (_hR : 0 < R) (_hη : 0 < η)
    (_hnull : continuumHitMeasure h (frontier (hitCore R)) = 0),
    let μ := fredholmMeasure b
    ∀ᶠ ε in positiveAtZero, ∃ ν : Measure ((Unit ⊕ HitPoint) × (Unit ⊕ HitPoint)),
      IsFiniteMeasure ν ∧
      ((ν.map Prod.fst).restrict (range (Sum.inr : HitPoint → Unit ⊕ HitPoint))) =
        ((packedHitMeasure h ε).restrict (hitCore R)).map Sum.inr ∧
      ((ν.map Prod.snd).restrict (range (Sum.inr : HitPoint → Unit ⊕ HitPoint))) =
        ((continuumHitMeasure h).restrict (hitCore R)).map Sum.inr ∧
      let A := fun p : (Unit ⊕ HitPoint) =>
        Sum.elim (fun _ => 0) (packedHittingFactor h ε r ξ b) p
      let B := fun p : (Unit ⊕ HitPoint) =>
        Sum.elim (fun _ => 0) (fun q => packedFreeFactor h ε r ξ b q.1) p
      let a := fun p : (Unit ⊕ HitPoint) =>
        Sum.elim (fun _ => 0) (continuumHittingFactor h r ξ) p
      let c := fun p : (Unit ⊕ HitPoint) =>
        Sum.elim (fun _ => 0) (fun q => continuumFreeFactor h r ξ q.1) p
      let mass := fun p : (Unit ⊕ HitPoint) × (Unit ⊕ HitPoint) =>
        factorL2 μ (A p.1 - a p.2) * factorL2 μ (B p.1) +
          factorL2 μ (a p.2) * factorL2 μ (B p.1 - c p.2)
      Integrable mass ν ∧ (∫ p, mass p ∂ν) ≤ η

/-- The hitting part of the packed kernel, integrated against the discrete hitting-point measure.
The hitting part of the packed kernel, integrated against the discrete hitting-point measure. -/
noncomputable def packedLimitDiscreteHit {k m : ℕ} (h : PackedWedge k)
    (ε r : Positive) (ξ b : Fin m → ℝ) (u v : PackedLimitSite m) : ℝ :=
  ∫ p, packedHittingFactor h ε r ξ b p u * packedFreeFactor h ε r ξ b p.1 v ∂packedHitMeasure h ε

/-- The hitting part of the continuum kernel, integrated against the Gaussian hitting-point measure.
The hitting part of the continuum kernel, integrated against the Gaussian hitting-point measure. -/
noncomputable def packedLimitContinuumHit {k m : ℕ} (h : PackedWedge k)
    (r : Positive) (ξ : Fin m → ℝ) (u v : PackedLimitSite m) : ℝ :=
  ∫ p, continuumHittingFactor h r ξ p u * continuumFreeFactor h r ξ p.1 v ∂continuumHitMeasure h

private theorem measurable_anchor_factor {m : ℕ} (f : ℝ → PackedLimitSite m → ℝ)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (fun p : HitPoint => f p.1)) := by
  let g : HitPoint × PackedLimitSite m → ℝ × PackedLimitSite m := fun p => (p.1.1, p.2)
  have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  exact hf.comp hg

theorem packedLimit_continuumHit_rep {k m : ℕ} (h : PackedWedge k)
    (r : Positive) (ξ b : Fin m → ℝ) :
    PackedLimitRep b (packedLimitContinuumHit h r ξ)
      (∫ p, continuumHitNorm h r ξ b p ∂continuumHitMeasure h) := by
  let g := packedReflectionWedge h (h.time 0)
  let : SigmaFinite (continuumHitMeasure h) := packedLimit_hitMeasure_sigmaFinite (gridGaussian
    g.sites)
    (rootLeftFirstHit g) (measurable_rootLeftFirstHit_output g)
  obtain ⟨_, _, he, _⟩ := packedHitEval_exponential_moment h r ξ b
  exact packedLimitRep_factors b (continuumHitMeasure h)
    (continuumHittingFactor h r ξ) (fun p => continuumFreeFactor h r ξ p.1)
    (packedHitTail_continuum_hit_joint h r ξ)
    (measurable_anchor_factor (continuumFreeFactor h r ξ) (packedHitTail_continuum_free_joint h r
      ξ))
    (Eventually.of_forall fun p => (packedLimit_continuumHit_square h r ξ b p).1)
    (Eventually.of_forall fun p => (packedLimit_continuumHit_square h r ξ b p).2)
    (fun u hu v hv => (he u hu v hv).1) (packedHitNorm_tail h r ξ b 1 one_pos).1

theorem packedLimit_hit_difference (h_packedHit_core_coupling : PackedLimitCoreCoupling)
    {k m : ℕ} (h : PackedWedge k) (r : Positive) (ξ b : Fin m → ℝ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in positiveAtZero, ∃ M ≤ η,
      PackedLimitRep b (packedLimitDiscreteHit h ε r ξ b - packedLimitContinuumHit h r ξ) M := by
  let σ := η / 3
  have hσ : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨hci, R₀, hr⟩ := packedHitNorm_tail h r ξ b σ hσ
  obtain ⟨R, hR₀, hR, hnull⟩ := packedLimit_core_radius h R₀
  obtain ⟨hct, hp⟩ := hr R hR₀
  obtain ⟨_, _, hEvalC, hEvalD⟩ := packedHitEval_exponential_moment h r ξ b
  obtain ⟨C, hC, hD⟩ := packedLimit_discreteHit_bounds h r ξ b R
  obtain ⟨D, hD₀, hCbound⟩ := packedFactors_continuum_bounds h r ξ b R 1 hR.le one_pos
  filter_upwards [hp, hEvalD, hD, h_packedHit_core_coupling h r ξ b R σ hR hσ hnull]
    with ε hp hEvalD hD hCouple
  obtain ⟨ν, hν, hνd, hνc, hiv, hmv⟩ := hCouple
  let : IsFiniteMeasure ν := hν
  let g := packedReflectionWedge h (h.time 0)
  let μd := packedHitMeasure h ε
  let μc := continuumHitMeasure h
  let : SigmaFinite μd := packedLimit_hitMeasure_sigmaFinite
    (geometricSteps (packedSites h ε).card) (packedFirstHit h ε) (measurable_packedFirstHit_output h
      ε)
  let : SigmaFinite μc := packedLimit_hitMeasure_sigmaFinite
    (gridGaussian g.sites) (rootLeftFirstHit g) (measurable_rootLeftFirstHit_output g)
  let S := hitCore R
  have hS : MeasurableSet S := packedLimit_hitCore_measurable R
  let A := packedHittingFactor h ε r ξ b
  let B := fun p : HitPoint => packedFreeFactor h ε r ξ b p.1
  let a := continuumHittingFactor h r ξ
  let c := fun p : HitPoint => continuumFreeFactor h r ξ p.1
  have hA := packedHitTail_hit_joint h ε r ξ b
  have hB : Measurable (Function.uncurry B) :=
    measurable_anchor_factor (packedFreeFactor h ε r ξ b) (packedHitTail_free_joint h ε r ξ b)
  have ha := packedHitTail_continuum_hit_joint h r ξ
  have hc : Measurable (Function.uncurry c) :=
    measurable_anchor_factor (continuumFreeFactor h r ξ) (packedHitTail_continuum_free_joint h r ξ)
  have hSd : ∀ᵐ p ∂μd, Integrable (fun u => A p u ^ 2) (fredholmMeasure b) ∧
      Integrable (fun u => B p u ^ 2) (fredholmMeasure b) := hD.1
  have hSc : ∀ᵐ p ∂μc, Integrable (fun u => a p u ^ 2) (fredholmMeasure b) ∧
      Integrable (fun u => c p u ^ 2) (fredholmMeasure b) :=
    Eventually.of_forall (packedLimit_continuumHit_square h r ξ b)
  have hBd (u) (hu : u ∈ Fredholm.thresholdSet b) : ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧
      ∀ᵐ p ∂μd.restrict S, ‖A p u‖ ≤ U ∧ ‖B p u‖ ≤ V := by
    refine ⟨C * packedConjugatingWeight ξ u, C,
      mul_nonneg hC (packedConjugatingWeight_pos ξ u).le, hC, ?_⟩
    exact (ae_restrict_mem hS).mono fun p hp => hD.2 p hp u hu
  have hBc (u) (hu : u ∈ Fredholm.thresholdSet b) : ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧
      ∀ᵐ p ∂μc.restrict S, ‖a p u‖ ≤ U ∧ ‖c p u‖ ≤ V := by
    have hpos : 0 ≤ D * packedFactorsEnvelope b 1 u :=
      mul_nonneg hD₀ (packedFactors_envelope_nonneg b 1 u)
    refine ⟨D * packedFactorsEnvelope b 1 u, D * packedFactorsEnvelope b 1 u, hpos, hpos, ?_⟩
    filter_upwards [ae_restrict_mem hS] with p hp
    obtain ⟨hz, ht, hy⟩ := hp
    obtain ⟨hfree, hhit⟩ := hCbound p hz.le ht.le hy.le u hu
    exact ⟨hhit, hfree⟩
  have hcore := core_rep b ν (μd.restrict S) (μc.restrict S) hνd hνc A B a c hA hB ha hc
    (ae_restrict_of_ae hSd) (ae_restrict_of_ae hSc) hBd hBc hiv
  have htaild := packedLimitRep_factors b (μd.restrict Sᶜ) A B hA hB
    (ae_restrict_of_ae (hSd.mono fun _ => And.left)) (ae_restrict_of_ae (hSd.mono fun _
      => And.right))
    (fun u hu v hv => (hEvalD u hu v hv).1.integrableOn) hp.1.integrableOn
  have htailc := packedLimitRep_signed b (μc.restrict Sᶜ) a c ha hc
    (ae_restrict_of_ae (hSc.mono fun _ => And.left)) (ae_restrict_of_ae (hSc.mono fun _
      => And.right))
    (fun u hu v hv => (hEvalC u hu v hv).1.integrableOn) hci.integrableOn
  refine ⟨_, (add_le_add (add_le_add hmv hp.2) hct).trans (by dsimp [σ]; linarith),
    packedLimitRep_congr (packedLimitRep_add (packedLimitRep_add hcore htaild) htailc) ?_⟩
  intro u hu v hv
  have hd := integral_add_compl hS (hEvalD u hu v hv).1
  have hc' := integral_add_compl hS (hEvalC u hu v hv).1
  change _ = packedLimitDiscreteHit h ε r ξ b u v - packedLimitContinuumHit h r ξ u v
  simp only [packedLimitDiscreteHit, packedLimitContinuumHit, Pi.add_apply]
  rw [← hd, ← hc']
  ring

end KPZDirectedLandscape.TASEP
