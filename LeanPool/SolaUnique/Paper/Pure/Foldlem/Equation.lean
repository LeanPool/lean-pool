/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Foldlem.Pairing
public import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure
public import LeanPool.SolaUnique.Paper.Prelim.Qc.ClosureRepresentative
public import LeanPool.SolaUnique.Frozen.Solution.SatisfiesEnergyEquation
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension

/-! # Foldlem: Equation -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace PLaplace.Paper

private noncomputable def testPull {n : ℕ}
    (Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)) (Φ : (Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → ℝ :=
  Ψ.target.indicator (Φ ∘ Ψ.symm)

private theorem chart_support {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O) :
    foldedPatch Ω Ψ O hO ⊆ Ψ.source ∧
      (⇑Ψ '' foldedPatch Ω Ψ O hO) ∩ closure (Ω : Set (Fin (k + 1) → ℝ)) ⊆ O := by
  have hR {y : Fin (k + 1) → ℝ} (hy : y ∈ Ψ.source) : reflectLast y ∈ Ψ.source := by
    rw [hO.1.1] at hy ⊢
    change y ∈ reflectLast ⁻¹' (↑(openBox (n := k + 1) (fun _ => -1) (fun _ => 1))
      : Set (Fin (k + 1) → ℝ))
    rwa [X8_reflect_box]
  have hnonneg {x : Fin (k + 1) → ℝ} (hx : x ∈ O) : 0 ≤ Ψ.symm x (Fin.last k) := by
    by_contra! h
    have hm := Ψ.map_target (hO.2.1 hx).1
    rw [hO.1.1] at hm
    have hbad : x ∈ Ψ.target \ closure (Ω : Set (Fin (k + 1) → ℝ)) := by
      rw [← hO.1.2.2.2.2]
      exact ⟨Ψ.symm x, ⟨hm, h⟩, Ψ.right_inv (hO.2.1 hx).1⟩
    exact hbad.2 (hO.2.1 hx).2
  constructor
  · rintro _ (⟨x, hx, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
    · exact Ψ.map_target (hO.2.1 hx).1
    · exact hR (Ψ.map_target (hO.2.1 hx).1)
  · rintro _ ⟨⟨_, (⟨x, hx, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩), rfl⟩, hcl⟩
    · rwa [Ψ.right_inv (hO.2.1 hx).1]
    · rcases (hnonneg hx).eq_or_lt with he | hp
      · rwa [X4_reflectLast_of_last_eq_zero he.symm, Ψ.right_inv (hO.2.1 hx).1]
      · have hy := hR (Ψ.map_target (hO.2.1 hx).1)
        rw [hO.1.1] at hy
        have hbad : Ψ (reflectLast (Ψ.symm x)) ∈ Ψ.target \ closure (Ω : Set (Fin (k + 1) → ℝ))
            := by
          rw [← hO.1.2.2.2.2]
          exact ⟨_, ⟨hy, by simpa only [Set.mem_ofPred_eq, X4_reflectLast_last] using
              neg_neg_of_pos hp⟩, rfl⟩
        exact (hbad.2 hcl).elim

private theorem gradient_unique {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : HasWeakGradient D u G) (hH : HasWeakGradient D u H) :
    G =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] H := by
  have loc {V : (Fin n → ℝ) → (Fin n → ℝ)} (hV : HasWeakGradient D u V) (i : Fin n) :
      LocallyIntegrableOn (fun x => V x i) (D : Set (Fin n → ℝ)) volume := by
    refine (locallyIntegrableOn_iff D.isOpen.isLocallyClosed).mpr fun K hKD hK => ?_
    obtain ⟨χ, hχ, hχc, hχD, _, W, _, hKW, _, hχ1⟩ :=
      exists_smooth_cutoff_eq_one D.isOpen hK hKD
    have hi : IntegrableOn (fun x => V x i * χ x) (D : Set (Fin n → ℝ)) volume :=
      (hV i χ hχ hχc hχD).2.1
    refine (hi.mono_set hKD).congr_fun
      (fun x hx => by simp only [hχ1 x (hKW hx), mul_one]) hK.isClosed.measurableSet
  exact weakGradient_ae_eq (loc hG) (loc hH) fun i φ hφ hc hs =>
    neg_injective (((hG i φ hφ hc hs).2.2).symm.trans (hH i φ hφ hc hs).2.2)

private theorem compact_weakGradient {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hf : ∀ x ∉ K, f x = 0) (hG : ∀ x ∉ K, G x = 0) (h : HasWeakGradient D f G) :
    HasWeakGradient (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) f G := by
  obtain ⟨θ, hθ, hθc, hθD, _, W, hW, hKW, _, hθW⟩ :=
    exists_smooth_cutoff_eq_one D.isOpen hK hKD
  intro i φ hφ _ _
  let ψ := θ * φ
  have hψ : ContDiff ℝ ∞ ψ := hθ.mul hφ
  have hψc : HasCompactSupport ψ := hθc.mul_right
  have hψD : tsupport ψ ⊆ (D : Set (Fin n → ℝ)) := tsupport_mul_subset_left.trans hθD
  have he x (hx : x ∈ K) : ψ =ᶠ[𝓝 x] φ := by
    filter_upwards [hW.mem_nhds (hKW hx)] with z hz
    simp only [ψ, Pi.mul_apply, hθW z hz, one_mul]
  have h1 : (fun x => f x * fderiv ℝ ψ x (Pi.single i 1)) =
      (fun x => f x * fderiv ℝ φ x (Pi.single i 1)) := by
    funext x
    by_cases hx : x ∈ K
    · rw [(he x hx).fderiv_eq]
    · simp [hf x hx]
  have h2 : (fun x => G x i * ψ x) = (fun x => G x i * φ x) := by
    funext x
    by_cases hx : x ∈ K
    · simp [ψ, hθW x (hKW hx)]
    · simp [hG x hx]
  have hh := h i ψ hψ hψc hψD
  have hi : IntegrableOn (fun x => f x * fderiv ℝ ψ x (Pi.single i 1)) (D : Set (Fin n → ℝ))
      volume := hh.1
  have hj : IntegrableOn (fun x => G x i * ψ x) (D : Set (Fin n → ℝ)) volume := hh.2.1
  have heq := hh.2.2
  rw [h1] at hi heq
  rw [h2] at hj heq
  have hz1 : ∀ x ∉ (D : Set (Fin n → ℝ)), f x * fderiv ℝ φ x (Pi.single i 1) = 0 :=
    fun x hx => by simp [hf x (fun hk => hx (hKD hk))]
  have hz2 : ∀ x ∉ (D : Set (Fin n → ℝ)), G x i * φ x = 0 :=
    fun x hx => by simp [hG x (fun hk => hx (hKD hk))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2] at heq
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
    And.intro (hi.integrable_of_forall_notMem_eq_zero hz1)
      (And.intro (hj.integrable_of_forall_notMem_eq_zero hz2) heq)

private theorem norm_le_of_components {n : ℕ} {D E : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {u : SobolevSpace D p} {v : SobolevSpace E p}
    (h1 : eLpNorm u.value (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ))) ≤
      eLpNorm v.value (ENNReal.ofReal p) (volume.restrict (E : Set (Fin n → ℝ))))
    (h2 : eLpNorm u.grad (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ))) ≤
      eLpNorm v.grad (ENNReal.ofReal p) (volume.restrict (E : Set (Fin n → ℝ)))) :
    ‖u‖ ≤ ‖v‖ := by
  rw [X4_norm_eq, X4_norm_eq]
  have hr : 1 ≤ p := Fact.out
  rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm] at h1 h2
  have hv := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg v.value)).mp h1
  have hg := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg v.grad)).mp h2
  gcongr

private theorem restrict_memLp_of_support {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {D : Set (Fin n → ℝ)} (hD : MeasurableSet D)
    {u : (Fin n → ℝ) → F} {q : ℝ≥0∞}
    (hu : MemLp u q (volume.restrict D)) (hs : Function.support u ⊆ D) :
    MemLp u q volume := by
  have h := (memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr hu
  rwa [Set.indicator_eq_self.mpr hs] at h

private theorem transported_test {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    {L₁ L₂ : NNReal} (hL : LipPair Ψ L₁ L₂)
    {p : ℝ} [Fact (1 ≤ p)] {χ : (Fin (k + 1) → ℝ) → ℝ}
    (hc : HasCompactSupport χ) (hcont : Continuous χ)
    (hs : tsupport χ ⊆ foldedPatch Ω Ψ O hO)
    (v : SobolevSpace ⟨Ψ.source, Ψ.open_source⟩ p)
    (hv : v.value =ᵐ[volume.restrict Ψ.source] χ)
    (hvg : (fun y => WithLp.ofLp (v.grad y)) =ᵐ[volume.restrict Ψ.source]
      fun y i => fderiv ℝ χ y (Pi.single i 1)) :
    let ψ := testPull Ψ χ
    ∃ (u : SobolevSpace Ω p), Continuous ψ ∧ HasCompactSupport ψ ∧
      u.value =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))] ψ ∧
      (∀ x ∈ closure (Ω : Set (Fin (k + 1) → ℝ)), x ∉ O → ψ x = 0) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin (k + 1) → ℝ)),
        x ∉ O → WithLp.ofLp (u.grad x) = 0) ∧
      ‖u‖ ≤ ((1 + (L₂ : ℝ)) * ((k + 1).factorial * (L₁ : ℝ) ^ (k + 1)) ^ (1 / p)) * ‖v‖ := by
  classical
  intro ψ
  let K := ⇑Ψ '' tsupport χ
  have hKs : tsupport χ ⊆ Ψ.source := hs.trans (chart_support hO).1
  have hKt : K ⊆ Ψ.target := (Set.image_mono hKs).trans Ψ.image_source_subset
  have hK : IsCompact K := hc.image_of_continuousOn (Ψ.continuousOn.mono hKs)
  have hKcl : K ∩ closure (Ω : Set (Fin (k + 1) → ℝ)) ⊆ O :=
    (Set.inter_subset_inter_left _ (Set.image_mono hs)).trans (chart_support hO).2
  have hψ0 x (hx : x ∉ K) : ψ x = 0 := by
    by_cases ht : x ∈ Ψ.target
    · change Ψ.target.indicator (χ ∘ Ψ.symm) x = 0
      rw [Set.indicator_of_mem ht]
      change χ (Ψ.symm x) = 0
      exact image_eq_zero_of_notMem_tsupport (fun hm => hx ⟨Ψ.symm x, hm, Ψ.right_inv ht⟩)
    · exact Set.indicator_of_notMem ht _
  have hψc : tsupport ψ ⊆ K := closure_minimal (fun x hx => by
    by_contra! h
    exact hx (hψ0 x h)) hK.isClosed
  have hψ : Continuous ψ := continuous_of_tsupport fun x hx => by
    have ht : ∀ᶠ z in 𝓝 x, z ∈ Ψ.target := Ψ.open_target.mem_nhds (hKt (hψc hx))
    refine (hcont.continuousAt.comp (Ψ.continuousOn_symm.continuousAt ht)).congr ?_
    exact ht.mono fun y hy => (Set.indicator_of_mem hy _).symm
  let g : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := Ψ.target.indicator
    (fun x => (chartJacobian Ψ.symm x).transpose.mulVec
      (fun i => fderiv ℝ χ (Ψ.symm x) (Pi.single i 1)))
  have hg0 x (hx : x ∉ K) : g x = 0 := by
    by_cases ht : x ∈ Ψ.target
    · have hnot : Ψ.symm x ∉ tsupport χ := fun hm => hx ⟨Ψ.symm x, hm, Ψ.right_inv ht⟩
      simp only [g, Set.indicator_of_mem ht, fderiv_eq_zero_of_notMem subset_rfl hnot,
        zero_apply]
      exact Matrix.mulVec_zero _
    · exact Set.indicator_of_notMem ht _
  let T : TopologicalSpace.Opens (Fin (k + 1) → ℝ) := ⟨Ψ.target, Ψ.open_target⟩
  let q := X3_pull (X3_lipPair_symm hL) p v
  have hqt : (⇑q.value : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[volume.restrict Ψ.target] ψ := by
    have he := X3_pv_ae (X3_lipPair_symm hL) p v.value
    refine he.trans ?_
    filter_upwards [X3_ae_comp (X3_lipPair_symm hL) hv,
      ae_restrict_mem Ψ.open_target.measurableSet] with x hx hxt
    have hh : testPull Ψ χ x = χ (Ψ.symm x) := Set.indicator_of_mem hxt _
    exact hx.trans hh.symm
  have hqg : (fun x => WithLp.ofLp (q.grad x)) =ᵐ[volume.restrict Ψ.target] g := by
    have he := X3_pg_ae (X3_lipPair_symm hL) p v.grad
    refine he.trans ?_
    filter_upwards [X3_ae_comp (X3_lipPair_symm hL) hvg,
      ae_restrict_mem Ψ.open_target.measurableSet] with x hx hxt
    have hh : g x = (chartJacobian Ψ.symm x).transpose.mulVec
        (fun i => fderiv ℝ χ (Ψ.symm x) (Pi.single i 1)) := Set.indicator_of_mem hxt _
    exact (congrArg ((chartJacobian Ψ.symm x).transpose.mulVec) hx).trans hh.symm
  have hq := memSobolev_of_sobolevSpace q
  have hvp : MemLp ψ (ENNReal.ofReal p) volume :=
    restrict_memLp_of_support Ψ.open_target.measurableSet (hq.1.ae_eq hqt)
      ((subset_tsupport _).trans (hψc.trans hKt))
  have hgp : MemLp g (ENNReal.ofReal p) volume :=
    restrict_memLp_of_support Ψ.open_target.measurableSet (hq.2.1.ae_eq hqg)
      (fun x hx => hKt (by by_contra! hn; exact hx (hg0 x hn)))
  have hwt : HasWeakGradient T ψ g := hasWeakGradient_congr_ae hq.2.2 hqt hqg
  have hw := compact_weakGradient hK hKt hψ0 hg0 hwt
  have hjet : MemSobolev Ω p Fact.out ψ g :=
    ⟨hvp.restrict _, hgp.restrict _, hasWeakGradient_mono hw (fun _ _ => Set.mem_univ _)⟩
  obtain ⟨u, hu, hug⟩ := exists_sobolev_of_memSobolev_fact hjet
  refine ⟨u, hψ, hK.of_isClosed_subset (isClosed_tsupport ψ) hψc, hu,
    fun x hx hxo => hψ0 x (fun hk => hxo (hKcl ⟨hk, hx⟩)), ?_, ?_⟩
  · filter_upwards [hug, ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2 hxo
    exact hx1.trans (hg0 x (fun hk => hxo (hKcl ⟨hk, subset_closure hx2⟩)))
  · have hs' (x : Fin (k + 1) → ℝ) :
        (WithLp.toLp 2 (g x) : EuclideanSpace ℝ _) ≠ 0 → x ∈ Ψ.target := by
      intro hx
      by_contra! hn
      exact hx (by simp [hg0 x (fun hk => hn (hKt hk))])
    have hGΩ : (⇑u.grad : (Fin (k + 1) → ℝ) → EuclideanSpace ℝ _) =ᵐ[volume.restrict
        (Ω : Set (Fin (k + 1) → ℝ))] (fun x => WithLp.toLp 2 (g x)) :=
      hug.mono fun _ hx => WithLp.ofLp_injective 2 (by simpa only [WithLp.toLp_ofLp,
          WithLp.ofLp_toLp] using hx)
    have hGQ : (⇑q.grad : (Fin (k + 1) → ℝ) → EuclideanSpace ℝ _) =ᵐ[volume.restrict Ψ.target]
        (fun x => WithLp.toLp 2 (g x)) :=
      hqg.mono fun _ hx => WithLp.ofLp_injective 2 (by simpa only [WithLp.ofLp_toLp] using hx)
    have hn (F : Type) [NormedAddCommGroup F] (f : (Fin (k + 1) → ℝ) → F)
        (hf : AEStronglyMeasurable f volume)
        (hsupp : Function.support f ⊆ Ψ.target) :
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin (k + 1) → ℝ))) ≤
          eLpNorm f (ENNReal.ofReal p) (volume.restrict Ψ.target) := by
      rw [eLpNorm_restrict_eq_of_support_subset hf hsupp]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    have hn1 := hn ℝ ψ hvp.aestronglyMeasurable ((subset_tsupport _).trans (hψc.trans hKt))
    have hn2 := hn (EuclideanSpace ℝ (Fin (k + 1))) (fun x => WithLp.toLp 2 (g x))
      ((EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.toContinuousLinearMap.comp_memLp'
        hgp).aestronglyMeasurable hs'
    apply le_trans (b := ‖q‖)
    · refine norm_le_of_components ?_ ?_
      · change eLpNorm u.value _ (volume.restrict (Ω : Set (Fin (k + 1) → ℝ))) ≤
          eLpNorm q.value _ (volume.restrict Ψ.target)
        rw [eLpNorm_congr_ae hu, eLpNorm_congr_ae hqt]
        exact hn1
      · change eLpNorm u.grad _ (volume.restrict (Ω : Set (Fin (k + 1) → ℝ))) ≤
          eLpNorm q.grad _ (volume.restrict Ψ.target)
        rw [eLpNorm_congr_ae hGΩ, eLpNorm_congr_ae hGQ]
        exact hn2
    · exact X3_pull_norm (X3_lipPair_symm hL) p v

private theorem derivative_reflected {k : ℕ} {Φ : (Fin (k + 1) → ℝ) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (y : Fin (k + 1) → ℝ) :
    (fun i => fderiv ℝ (fun z => Φ (reflectLast z)) y (Pi.single i 1)) =
      reflectLast (fun i => fderiv ℝ Φ (reflectLast y) (Pi.single i 1)) := by
  have he : fderiv ℝ (fun z => Φ (reflectLast z)) y =
      (fderiv ℝ Φ (reflectLast y)).comp (X4_reflL k) := by
    have hR : HasFDerivAt reflectLast (X4_reflL k) y := by
      rw [← X4_coe_reflL]
      exact (X4_reflL k).hasFDerivAt
    exact (((hΦ.differentiable (by simp) (reflectLast y)).hasFDerivAt).comp y hR).fderiv
  funext i
  rw [he, ContinuousLinearMap.comp_apply, X4_reflL_apply, X4_reflectLast_single,
    map_smul, X4_reflectLast_apply]
  split_ifs <;> simp

private theorem paired_reflection {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    (hΨ : IsBoundaryChart Ω Ψ) (B : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (y a z : Fin (k + 1) → ℝ) :
    dot (foldField Ω Ψ hΨ B (reflectLast y) (reflectLast a)) z =
      dot (foldField Ω Ψ hΨ B y a) (reflectLast z) := by
  have hB : foldField Ω Ψ hΨ B (reflectLast y) (reflectLast a) =
      reflectLast (foldField Ω Ψ hΨ B y a) := by
    rcases lt_trichotomy (y (Fin.last k)) 0 with h | h | h
    · simp [foldField, h, h.not_gt, X4_reflectLast_last, X4_reflectLast_reflectLast]
    · have h0 : reflectLast (0 : Fin (k + 1) → ℝ) = 0 := X4_reflectLast_of_last_eq_zero rfl
      simp [foldField, h, X4_reflectLast_last, h0]
    · simp [foldField, h, h.not_gt, X4_reflectLast_last, X4_reflectLast_reflectLast]
  rw [hB]
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  simp only [X4_reflectLast_apply]
  split_ifs <;> ring

private theorem test_graph_norm {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    {D : TopologicalSpace.Opens (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ (D : Set (Fin n → ℝ)))
    (v : SobolevSpace D p)
    (hv : v.value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ)
    (hg : (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
      fun x i => fderiv ℝ φ x (Pi.single i 1)) :
    ‖v‖ = ((eLpNorm φ (ENNReal.ofReal p) volume).toReal ^ p +
      (eLpNorm (smoothGradient φ) (ENNReal.ofReal p) volume).toReal ^ p) ^ (1 / p) := by
  have hG : (⇑v.grad : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict
      (D : Set (Fin n → ℝ))] smoothGradient φ :=
    hg.mono fun x hx => WithLp.ofLp_injective 2 (hx.trans (ofLp_smoothGradient φ x).symm)
  have hsG : Function.support (smoothGradient φ) ⊆ tsupport φ := by
    intro x hx
    by_contra! h
    apply hx
    apply WithLp.ofLp_injective 2
    funext i
    rw [ofLp_smoothGradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) h]
    rfl
  rw [X4_norm_eq, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hv, eLpNorm_congr_ae hG,
    eLpNorm_restrict_eq_of_support_subset hφ.continuous.aestronglyMeasurable ((subset_tsupport
        _).trans hs),
    eLpNorm_restrict_eq_of_support_subset (continuous_smoothGradient hφ).aestronglyMeasurable
        (hsG.trans hs)]

private theorem test_graph_norm_reflected {k : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    {D E : TopologicalSpace.Opens (Fin (k + 1) → ℝ)} {φ : (Fin (k + 1) → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ (D : Set (Fin (k + 1) → ℝ)))
    (hs' : tsupport (fun y => φ (reflectLast y)) ⊆ (E : Set (Fin (k + 1) → ℝ)))
    (u : SobolevSpace D p) (v : SobolevSpace E p)
    (hu : u.value =ᵐ[volume.restrict (D : Set (Fin (k + 1) → ℝ))] φ)
    (hug : (fun y => WithLp.ofLp (u.grad y)) =ᵐ[volume.restrict (D : Set (Fin (k + 1) → ℝ))]
      fun y i => fderiv ℝ φ y (Pi.single i 1))
    (hv : v.value =ᵐ[volume.restrict (E : Set (Fin (k + 1) → ℝ))] (fun y => φ (reflectLast y)))
    (hvg : (fun y => WithLp.ofLp (v.grad y)) =ᵐ[volume.restrict (E : Set (Fin (k + 1) → ℝ))]
      fun y i => fderiv ℝ (fun z => φ (reflectLast z)) y (Pi.single i 1)) :
    ‖v‖ = ‖u‖ := by
  have hR : ContDiff ℝ ∞ (reflectLast : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) := by
    rw [← X4_coe_reflL]
    exact (X4_reflL k).contDiff
  have hφR := hφ.comp hR
  rw [test_graph_norm hφ hs u hu hug, test_graph_norm hφR hs' v hv hvg]
  have hval := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p)
    hφ.continuous.aestronglyMeasurable X4_measurePreserving
  have hgrad := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p)
    (continuous_smoothGradient hφ).aestronglyMeasurable X4_measurePreserving
  have he : eLpNorm (smoothGradient (φ ∘ reflectLast)) (ENNReal.ofReal p) volume =
      eLpNorm (smoothGradient φ ∘ reflectLast) (ENNReal.ofReal p) volume := by
    apply eLpNorm_congr_norm_ae (continuous_smoothGradient hφR).aestronglyMeasurable
      ((continuous_smoothGradient hφ).comp X4_continuous_reflectLast).aestronglyMeasurable
    filter_upwards with y
    have hsmooth : smoothGradient (φ ∘ reflectLast) y =
        X4_reflE k (smoothGradient φ (reflectLast y)) := by
      apply WithLp.ofLp_injective 2
      rw [ofLp_smoothGradient]
      change (fun i => fderiv ℝ (fun z => φ (reflectLast z)) y (Pi.single i 1)) = _
      rw [derivative_reflected hφ]
      funext i
      change reflectLast (fun j => fderiv ℝ φ (reflectLast y) (Pi.single j 1)) i =
        X4_reflE k (smoothGradient φ (reflectLast y)) i
      rw [X4_reflE_apply, X4_reflectLast_apply]
      rfl
    rw [hsmooth, X4_norm_reflE]
    rfl
  rw [he, hgrad]
  exact congrArg (fun N : ENNReal => (N.toReal ^ p +
    (eLpNorm (smoothGradient φ) (ENNReal.ofReal p) volume).toReal ^ p) ^ (1 / p)) hval

private theorem folded_measure_test {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    (α : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    {φ : (Fin (k + 1) → ℝ) → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ foldedPatch Ω Ψ O hO)
    (h0 : ∀ x ∈ closure (Ω : Set (Fin (k + 1) → ℝ)), x ∉ O → testPull Ψ φ x = 0)
    (h0' : ∀ x ∈ closure (Ω : Set (Fin (k + 1) → ℝ)), x ∉ O →
      testPull Ψ (fun y => φ (reflectLast y)) x = 0)
    (hi : α.Integrable (fun x => testPull Ψ φ (x : Fin (k + 1) → ℝ)))
    (hi' : α.Integrable (fun x => testPull Ψ (fun y => φ (reflectLast y)) (x : Fin (k + 1) → ℝ))) :
    (foldMeasure Ω Ψ O hO α).Integrable φ ∧
      (∫ᵛ y, φ y ∂<•(foldMeasure Ω Ψ O hO α)) =
        (∫ᵛ x, testPull Ψ φ (x : Fin (k + 1) → ℝ) ∂<•α) +
        (∫ᵛ x, testPull Ψ (fun y => φ (reflectLast y)) (x : Fin (k + 1) → ℝ) ∂<•α) := by
  let S := foldedPatch Ω Ψ O hO
  let D := closure (Ω : Set (Fin (k + 1) → ℝ))
  have hSm := (foldedPatch_isOpen Ω Ψ O hO).measurableSet
  have hA : MeasurableSet (Subtype.val ⁻¹' O : Set D) := by
    obtain ⟨W, hW, rfl⟩ := hO.2.2
    exact measurable_subtype_coe (hW.measurableSet.inter isClosed_closure.measurableSet)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ
  obtain ⟨hI, _, hE⟩ := foldMeasure_integral Ω Ψ O hO α φ (hφ.comp
      continuous_subtype_val).measurable
    ⟨C, fun y _ => hC y⟩
  have hz : ∀ y ∉ S, φ y = 0 :=
    fun y hy => image_eq_zero_of_notMem_tsupport (fun hx => hy (hs hx))
  refine ⟨?_, ?_⟩
  · have hiS := (VectorMeasure.integrable_indicator_iff hSm).2 hI
    rw [Set.indicator_eq_self.mpr ((subset_tsupport _).trans hs)] at hiS
    exact hiS
  · rw [← VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero hSm hz, hE]
    calc
      _ = ∫ᵛ x in Subtype.val ⁻¹' O,
          testPull Ψ φ x + testPull Ψ (fun y => φ (reflectLast y)) x ∂<•α := by
        apply VectorMeasure.setIntegral_congr_fun
        intro x hx
        have hxt := (hO.2.1 hx).1
        simp only [testPull, Set.indicator_of_mem hxt, Function.comp_apply]
      _ = ∫ᵛ x, testPull Ψ φ x + testPull Ψ (fun y => φ (reflectLast y)) x ∂<•α := by
        apply VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero hA
        intro x hx
        rw [h0 x x.2 hx, h0' x x.2 hx, add_zero]
      _ = _ := VectorMeasure.integral_fun_add hi hi'

private theorem test_energy_pairing {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < (n : ℝ))
    {α : SignedMeasure ↥(Problem.neumann.carrier Ω)} (hα : IsEnergyMeasure Problem.neumann Ω hΩb
        p α)
    {L : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ}
    (hL : IsEnergyPairing Problem.neumann Ω hΩb hΩL p α L)
    (v : ↥(Problem.neumann.testSubmodule Ω p)) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hv : (v : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] ψ) :
    α.Integrable (fun x => ψ (x : Fin n → ℝ)) ∧ L v = ∫ᵛ x, ψ (x : Fin n → ℝ) ∂<•α := by
  have hBounded : MemLp (v : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hψ.memLp_of_hasCompactSupport hc).ae_eq hv.symm
  obtain ⟨hE, hC⟩ := (lem_qc.closure_representative p hp hpn).1 Ω hΩb hΩc hΩL
  obtain ⟨f, hf, _⟩ := hE v
  have hq := hC v ψ hψ.continuousOn hv.symm f hf
  obtain ⟨hDiff, _, hPair⟩ := (energylem_measure Ω hΩb hΩc hΩL p hp hpn).1 Problem.neumann α hα
  obtain ⟨hi, hI⟩ := hPair L hL v hBounded f hf
  have ha : (fun x : ↥(Problem.neumann.carrier Ω) => f x) =ᵐ[α.variation] (fun x => ψ x) := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    apply ae_of_isPolar_exception hDiff
    exact isPolar_mono (fun x ⟨z, hz, he⟩ => he ▸ ⟨z.2, hz⟩) hq
  exact ⟨hi.congr ha, hI.trans (VectorMeasure.integral_congr_ae ha)⟩

private noncomputable def chartTestBound (n : ℕ) (p : ℝ) (L₁ L₂ : NNReal) : ℝ :=
  (1 + (L₂ : ℝ)) * (n.factorial * (L₁ : ℝ) ^ n) ^ (1 / p)

private noncomputable def testDerivative {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    Fin n → ℝ := fun i => fderiv ℝ Φ y (Pi.single i 1)

private theorem prepare_energy_test {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ))}
    (hΩc : IsConnected (Ω : Set (Fin (k + 1) → ℝ)))
    {hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ))}
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    {OΨ : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    (hOΨ : (OΨ : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ O hO)
    {L₁ L₂ : NNReal} (hLΨ : LipPair Ψ L₁ L₂)
    {α : SignedMeasure ↥(Problem.neumann.carrier Ω)} (hα : IsEnergyMeasure Problem.neumann Ω hΩb
        p α)
    {L : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ}
    (hL : IsEnergyPairing Problem.neumann Ω hΩb hΩL p α L)
    (Φ : (Fin (k + 1) → ℝ) → ℝ)
      (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
      (hs : tsupport Φ ⊆ (OΨ : Set (Fin (k + 1) → ℝ))) :
      ∃ (v : SobolevSpace ⟨Ψ.source, Ψ.open_source⟩ p),
        v.value =ᵐ[volume.restrict Ψ.source] Φ ∧
        (fun y => WithLp.ofLp (v.grad y)) =ᵐ[volume.restrict Ψ.source] testDerivative Φ ∧
        ∃ (t : ↥(Problem.neumann.testSubmodule Ω p)),
          (t : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))] testPull
              Ψ Φ ∧
          (∀ x ∈ closure (Ω : Set (Fin (k + 1) → ℝ)), x ∉ O → testPull Ψ Φ x = 0) ∧
          (∀ᵐ x ∂volume.restrict (Ω : Set (Fin (k + 1) → ℝ)),
            x ∉ O → WithLp.ofLp ((t : SobolevSpace Ω p).grad x) = 0) ∧
          ‖t‖ ≤ chartTestBound (k + 1) p L₁ L₂ * ‖v‖ ∧
          α.Integrable (fun x => testPull Ψ Φ (x : Fin (k + 1) → ℝ)) ∧
          L t = ∫ᵛ x, testPull Ψ Φ (x : Fin (k + 1) → ℝ) ∂<•α := by
  obtain ⟨v, hv, hvg⟩ := exists_sobolev_of_smooth_compactSupport (Ω := ⟨Ψ.source,
      Ψ.open_source⟩) (r := p) hΦ hc
  obtain ⟨u, hψ, hψc, hu, h0, h0g, hnu⟩ := transported_test hO hLΨ hc hΦ.continuous
      (hOΨ ▸ hs) v hv hvg
  let t : ↥(Problem.neumann.testSubmodule Ω p) := ⟨u, Submodule.mem_top⟩
  exact ⟨v, hv, hvg, t, hu, h0, h0g, hnu, test_energy_pairing hΩc hp hpn hα hL t hψ hψc hu⟩

private theorem patch_symmetry {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    {OΨ : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    (hOΨ : (OΨ : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ O hO) :
    reflectLast ⁻¹' (OΨ : Set (Fin (k + 1) → ℝ)) = OΨ := by
  ext y
  change reflectLast y ∈ (OΨ : Set (Fin (k + 1) → ℝ)) ↔ y ∈ (OΨ : Set (Fin (k + 1) → ℝ))
  rw [hOΨ]
  have hR : ∀ {z}, z ∈ foldedPatch Ω Ψ O hO → reflectLast z ∈ foldedPatch Ω Ψ O hO :=
    fun {z} hz => foldedPatch_reflect Ω Ψ O hO ▸ Set.mem_image_of_mem reflectLast hz
  exact ⟨fun hy => X4_reflectLast_reflectLast y ▸ hR hy, hR⟩

private theorem energy_fun_bound {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)]
    (L : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (t : ↥(Problem.neumann.testSubmodule Ω p)) : |L t| ≤ ‖L‖ * ‖t‖ := by
  let iN : NormedAddCommGroup ↥(Problem.neumann.testSubmodule Ω p) := inferInstance
  let iS : NormedSpace ℝ ↥(Problem.neumann.testSubmodule Ω p) := inferInstance
  exact @ContinuousLinearMap.le_opNorm ℝ ℝ ↥(Problem.neumann.testSubmodule Ω p) ℝ
    iN.toSeminormedAddCommGroup _ _ _ iS _ (RingHom.id ℝ) _ L t

private theorem energy_pair_bound {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)]
    (L : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (s t : ↥(Problem.neumann.testSubmodule Ω p)) {C a : ℝ}
    (hs : ‖s‖ ≤ C * a) (ht : ‖t‖ ≤ C * a) :
    |L s + L t| ≤ 2 * ‖L‖ * C * a := by
  calc
    _ ≤ |L s| + |L t| := abs_add_le _ _
    _ ≤ ‖L‖ * ‖s‖ + ‖L‖ * ‖t‖ := add_le_add (energy_fun_bound L s) (energy_fun_bound L t)
    _ ≤ ‖L‖ * (C * a) + ‖L‖ * (C * a) :=
      add_le_add (mul_le_mul_of_nonneg_left hs (norm_nonneg L))
        (mul_le_mul_of_nonneg_left ht (norm_nonneg L))
    _ = _ := by ring

private theorem folded_ball_dual {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ))}
    (hΩc : IsConnected (Ω : Set (Fin (k + 1) → ℝ)))
    {hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ))}
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    {OΨ : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    (hOΨ : (OΨ : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ O hO)
    {α : SignedMeasure ↥(Problem.neumann.carrier Ω)} (hα : IsEnergyMeasure Problem.neumann Ω hΩb
        p α)
    {L : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ}
    (hL : IsEnergyPairing Problem.neumann Ω hΩb hΩL p α L) :
    ∃ c : ℝ, ∀ (x₀ : Fin (k + 1) → ℝ) (ρ : ℝ),
      closure (euclidBall x₀ ρ : Set (Fin (k + 1) → ℝ)) ⊆ OΨ →
      ∀ Φ : (Fin (k + 1) → ℝ) → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
        tsupport Φ ⊆ (euclidBall x₀ ρ : Set (Fin (k + 1) → ℝ)) →
        ∃ v : SobolevSpace (euclidBall x₀ ρ) p,
          v.value =ᵐ[volume.restrict (euclidBall x₀ ρ : Set (Fin (k + 1) → ℝ))] Φ ∧
          (foldMeasure Ω Ψ O hO α).Integrable Φ ∧
          |∫ᵛ y, Φ y ∂<•(foldMeasure Ω Ψ O hO α)| ≤ c * ‖v‖ := by
  obtain ⟨L₁, L₂, hLΨ⟩ := hO.1.2.1
  let C := chartTestBound (k + 1) p L₁ L₂
  let hmake := prepare_energy_test hΩc hp hpn hO hOΨ hLΨ hα hL
  let R : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := reflectLast
  have hRdiff : ContDiff ℝ ∞ R := by
    change ContDiff ℝ ∞ (reflectLast : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    rw [← X4_coe_reflL]
    exact (X4_reflL k).contDiff
  have hQS : (OΨ : Set (Fin (k + 1) → ℝ)) ⊆ Ψ.source := hOΨ.symm ▸ (chart_support hO).1
  have htsR {Φ : (Fin (k + 1) → ℝ) → ℝ} (hs : tsupport Φ ⊆ (OΨ : Set (Fin (k + 1) → ℝ))) :
      tsupport (Φ ∘ R) ⊆ (OΨ : Set (Fin (k + 1) → ℝ)) :=
    X4_tsupport_comp_subset OΨ (patch_symmetry hO hOΨ) hs
  refine ⟨2 * ‖L‖ * C, ?_⟩
  intro x₀ ρ hρ Φ hΦ hc hs
  have hsO := hs.trans (subset_closure.trans hρ)
  obtain ⟨v, hv, hvg, t, _, h0, _, hn, hi, he⟩ := hmake Φ hΦ hc hsO
  obtain ⟨vR, hvR, hvgR, tR, _, h0R, _, hnR, hiR, heR⟩ :=
    hmake (Φ ∘ R) (hΦ.comp hRdiff) (X4_hasCompactSupport_comp hc) (htsR hsO)
  obtain ⟨w, hw, hwg⟩ := exists_sobolev_of_smooth_compactSupport
    (Ω := euclidBall x₀ ρ) (r := p) hΦ hc
  have hvn : ‖v‖ = ‖w‖ :=
    (test_graph_norm hΦ (hsO.trans hQS) v hv hvg).trans (test_graph_norm hΦ hs w hw hwg).symm
  have hvRn : ‖vR‖ = ‖w‖ := test_graph_norm_reflected hΦ hs ((htsR hsO).trans hQS) w vR hw hwg
      hvR hvgR
  have hμ := folded_measure_test hO α hΦ.continuous hc (hOΨ ▸ hsO) h0 h0R hi hiR
  have hμL : (∫ᵛ y, Φ y ∂<•(foldMeasure Ω Ψ O hO α)) = L t + L tR :=
    hμ.2.trans (congrArg₂ (· + ·) he.symm heR.symm)
  have hn' : ‖t‖ ≤ C * ‖w‖ := hn.trans_eq (congrArg (C * ·) hvn)
  have hnR' : ‖tR‖ ≤ C * ‖w‖ := hnR.trans_eq (congrArg (C * ·) hvRn)
  exact ⟨w, hw, hμ.1, (congrArg abs hμL).le.trans (energy_pair_bound L t tR hn' hnR')⟩

private theorem pairing_on_upper {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)]
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    {D OΨ : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    (hDdef : (D : Set (Fin (k + 1) → ℝ)) = O ∩ (Ω : Set (Fin (k + 1) → ℝ)))
    (hOΨ : (OΨ : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ O hO)
    (B : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (U : SobolevSpace Ω p) {DUΨ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)}
    (hDUΨ : HasWeakGradient OΨ (foldFunction Ω Ψ O hO (fun x => U.value x)) DUΨ)
    (χ : (Fin (k + 1) → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (tχ : SobolevSpace Ω p)
    (hχv : tχ.value =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))] testPull Ψ χ)
    (hχ0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin (k + 1) → ℝ)),
      x ∉ O → WithLp.ofLp (tχ.grad x) = 0)
    (hI : IntegrableOn (fun x => dot (B x (WithLp.ofLp (U.grad x))) (WithLp.ofLp (tχ.grad x)))
      (Ω : Set (Fin (k + 1) → ℝ)) volume) :
    let P := OΨ ⊓ upperHalfSpace k
    let F y := dot (foldField Ω Ψ hO.1 B y (DUΨ y)) (testDerivative χ y)
    IntegrableOn F (P : Set (Fin (k + 1) → ℝ)) volume ∧
      (∫ y in (P : Set (Fin (k + 1) → ℝ)), F y) =
        ∫ x in (Ω : Set (Fin (k + 1) → ℝ)), dot (B x (WithLp.ofLp (U.grad x))) (WithLp.ofLp
            (tχ.grad x)) := by
  intro P F
  classical
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Fin (k + 1) → ℝ))) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let dU := fun x => WithLp.ofLp (U.grad x)
  let w : (Fin (k + 1) → ℝ) → ℝ := fun x => U.value x
  have hsym := patch_symmetry hO hOΨ
  have hD : (D : Set (Fin (k + 1) → ℝ)) ⊆ Ω := hDdef.symm ▸ Set.inter_subset_right
  have hDS : volume.restrict (D : Set (Fin (k + 1) → ℝ)) ≤ volume.restrict (Ω : Set (Fin (k + 1)
      → ℝ)) :=
    Measure.restrict_mono hD le_rfl
  have hQS : (OΨ : Set (Fin (k + 1) → ℝ)) ⊆ Ψ.source := hOΨ.symm ▸ (chart_support hO).1
  have hwp := memSobolev_of_sobolevSpace U
  have hp₁ : ENNReal.ofReal 1 ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal Fact.out
  have hw : MemSobolev D 1 le_rfl w dU :=
    ⟨(hwp.1.mono_exponent hp₁).mono_measure hDS, (hwp.2.1.mono_exponent hp₁).mono_measure hDS,
      hasWeakGradient_mono hwp.2.2 hD⟩
  obtain ⟨L₁, L₂, hLΨ⟩ := hO.1.2.1
  obtain ⟨_, _, hfold⟩ := (foldlem.sobolev Ω Ψ O hO).1 1 le_rfl L₁ L₂
  let g := fun x => WithLp.ofLp (tχ.grad x)
  let ψ := testPull Ψ χ
  have htχ := memSobolev_of_sobolevSpace tχ
  have hTest : MemSobolev D 1 le_rfl ψ g :=
    ⟨((htχ.1.ae_eq hχv).mono_exponent hp₁).mono_measure hDS,
      (htχ.2.1.mono_exponent hp₁).mono_measure hDS,
      hasWeakGradient_mono (hasWeakGradient_congr_ae htχ.2.2 hχv EventuallyEq.rfl) hD⟩
  obtain ⟨J, hJ, _⟩ := hfold Ω Ψ O hO hLΨ D OΨ hDdef hOΨ ψ g hTest
  have hJp := hasWeakGradient_mono hJ.2.2 (X4_Hp_subset OΨ)
  have hJP : HasWeakGradient P χ J := by
    refine hasWeakGradient_congrOn hJp (fun y hy => ?_) (fun _ _ => rfl)
    obtain ⟨hyO, hpos⟩ := X4_mem_Hp.mp hy
    have hys := hQS hyO
    rw [hOΨ] at hyO
    rw [foldFunction, ite_eq_left hyO, ite_eq_left hpos.le]
    change Ψ.target.indicator (χ ∘ Ψ.symm) (Ψ y) = χ y
    rw [Set.indicator_of_mem (Ψ.map_source hys), Function.comp_apply, Ψ.left_inv hys]
  have hJae := gradient_unique hJP (hasWeakGradient_of_contDiff hχ)
  let orig := fun x => dot (B x (dU x)) (g x)
  let pair := fun y => dot (foldField Ω Ψ hO.1 B y (DUΨ y)) (J y)
  have hEq : pair =ᵐ[volume.restrict (P : Set (Fin (k + 1) → ℝ))] F :=
    hJae.mono fun x hy => congrArg (dot (foldField Ω Ψ hO.1 B x (DUΨ x))) hy
  have hiD : Integrable orig (volume.restrict (D : Set (Fin (k + 1) → ℝ))) :=
    Integrable.mono_measure hI hDS
  have hInt : (∫ x in (D : Set (Fin (k + 1) → ℝ)), orig x) =
      ∫ x in (Ω : Set (Fin (k + 1) → ℝ)), orig x := by
    have hzero : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin (k + 1) → ℝ)),
        x ∉ (D : Set (Fin (k + 1) → ℝ)) → orig x = 0 := by
      filter_upwards [hχ0, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ hxD
      have hxO : x ∉ O := fun hxO => hxD (hDdef.symm ▸ ⟨hxO, hxΩ⟩)
      change dot (B x (dU x)) (WithLp.ofLp (tχ.grad x)) = 0
      rw [hx hxO, dot_zero]
    have h := setIntegral_eq_integral_of_ae_compl_eq_zero hzero
    rw [Measure.restrict_restrict D.isOpen.measurableSet, Set.inter_eq_left.mpr hD] at h
    exact h
  have hpairs := foldlem.pairing Ω Ψ O hO D OΨ hDdef hOΨ B w ψ dU g hw hTest
    DUΨ J hDUΨ hJ.2.2
  have hpair := hpairs.2.2 (fun _ => 1) aemeasurable_const (Or.inr (by simpa only [one_mul]
      using hiD))
  have hconst : (fun y => foldFunction Ω Ψ O hO (fun _ => 1) y * pair y) =ᵐ[
      volume.restrict (OΨ : Set (Fin (k + 1) → ℝ))] pair := by
    filter_upwards [ae_restrict_mem OΨ.isOpen.measurableSet] with y hy
    rw [hOΨ] at hy
    simp only [foldFunction, ite_eq_left hy, ite_self, one_mul]
  have hpairI := hpair.1.congr hconst
  have hpairR := (X4_ae_split OΨ hsym).mp hpairs.2.1 |>.1
  refine ⟨(hpairI.mono_measure (Measure.restrict_mono (X4_Hp_subset OΨ) le_rfl)).congr hEq, ?_⟩
  have hpairE := hpair.2.2
  simp only [one_mul] at hpairE
  rw [integral_congr_ae hconst, X4_integral_split OΨ hsym hpairI, integral_congr_ae hpairR,
    integral_congr_ae hEq, hInt] at hpairE
  linarith

/-- `foldlem#equation`: a Neumann energy equation pulls back
and reflects to a distributional equation, with the folded measure in the energy dual on
each relatively compact ball. -/
theorem foldlem.equation {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O)
    (OΨ : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hOΨ : (OΨ : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ O hO) :
    ∀ (B : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) (ΛB : ℝ),
      IsCaratheodory Ω B →
      (∀ᵐ x ∂volume.restrict (Ω : Set (Fin (k + 1) → ℝ)), ∀ z : Fin (k + 1) → ℝ,
        len (B x z) ≤ ΛB * (1 + len z ^ (p - 1))) →
      ∀ α : SignedMeasure ↥(Problem.neumann.carrier Ω),
        IsEnergyMeasure Problem.neumann Ω hΩb p α →
      ∀ U : SobolevSpace Ω p, SatisfiesEnergyEquation Problem.neumann Ω hΩb hΩL p B α 0 U →
        (∃ c : ℝ, ∀ (x₀ : Fin (k + 1) → ℝ) (ρ : ℝ), 0 < ρ →
          closure (euclidBall x₀ ρ : Set (Fin (k + 1) → ℝ)) ⊆ OΨ →
          ∀ Φ : (Fin (k + 1) → ℝ) → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
            tsupport Φ ⊆ (euclidBall x₀ ρ : Set (Fin (k + 1) → ℝ)) →
            ∃ v : SobolevSpace (euclidBall x₀ ρ) p,
              v.value =ᵐ[volume.restrict (euclidBall x₀ ρ : Set (Fin (k + 1) → ℝ))] Φ ∧
              (foldMeasure Ω Ψ O hO α).Integrable Φ ∧
              |∫ᵛ y, Φ y ∂<•(foldMeasure Ω Ψ O hO α)| ≤ c * ‖v‖) ∧
        ∀ DUΨ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ),
          HasWeakGradient OΨ (foldFunction Ω Ψ O hO (fun x => U.value x)) DUΨ →
          ∀ Φ : (Fin (k + 1) → ℝ) → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
            tsupport Φ ⊆ (OΨ : Set (Fin (k + 1) → ℝ)) →
            Integrable (fun y => dot (foldField Ω Ψ hO.1 B y (DUΨ y))
                (fun i => fderiv ℝ Φ y (Pi.single i 1)))
              (volume.restrict (OΨ : Set (Fin (k + 1) → ℝ))) ∧
            ∫ y in (OΨ : Set (Fin (k + 1) → ℝ)),
                dot (foldField Ω Ψ hO.1 B y (DUΨ y)) (fun i => fderiv ℝ Φ y (Pi.single i 1)) =
              ∫ᵛ y, Φ y ∂<•(foldMeasure Ω Ψ O hO α) := by
  intro B _ _ _ α hα U hU
  obtain ⟨L, hL, hU⟩ := hU
  classical
  let : IsFiniteMeasure (volume.restrict (Ω : Set (Fin (k + 1) → ℝ))) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let P := OΨ ⊓ upperHalfSpace k
  let μ := foldMeasure Ω Ψ O hO α
  let R : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := reflectLast
  have hsym := patch_symmetry hO hOΨ
  have hRdiff : ContDiff ℝ ∞ R := by
    change ContDiff ℝ ∞ (reflectLast : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    rw [← X4_coe_reflL]
    exact (X4_reflL k).contDiff
  have hDopen : IsOpen (O ∩ (Ω : Set (Fin (k + 1) → ℝ))) := by
    obtain ⟨W, hW, hOW⟩ := hO.2.2
    rw [hOW, Set.inter_assoc, Set.inter_eq_right.mpr subset_closure]
    exact hW.inter Ω.isOpen
  let D : TopologicalSpace.Opens (Fin (k + 1) → ℝ) := ⟨_, hDopen⟩
  obtain ⟨L₁, L₂, hLΨ⟩ := hO.1.2.1
  let hmake := prepare_energy_test hΩc hp hpn hO hOΨ hLΨ hα hL
  have htsR {Φ : (Fin (k + 1) → ℝ) → ℝ} (hs : tsupport Φ ⊆ (OΨ : Set (Fin (k + 1) → ℝ))) :
      tsupport (Φ ∘ R) ⊆ (OΨ : Set (Fin (k + 1) → ℝ)) := X4_tsupport_comp_subset OΨ hsym hs
  obtain ⟨c, hc⟩ := folded_ball_dual hΩc hp hpn hO hOΨ hα hL
  refine ⟨⟨c, fun x ρ _ hρ => hc x ρ hρ⟩, ?_⟩
  intro DUΨ hDUΨ Φ hΦ hc hs
  let w : (Fin (k + 1) → ℝ) → ℝ := fun x => U.value x
  have hsO : tsupport Φ ⊆ (OΨ : Set (Fin (k + 1) → ℝ)) := hs
  obtain ⟨_, _, _, t, ht, h0, hg0, _, hi, he⟩ := hmake Φ hΦ hc hsO
  obtain ⟨_, _, _, tR, htR, h0R, hg0R, _, hiR, heR⟩ :=
    hmake (Φ ∘ R) (hΦ.comp hRdiff) (X4_hasCompactSupport_comp hc) (htsR hsO)
  have hμ := folded_measure_test hO α hΦ.continuous hc (hOΨ ▸ hsO) h0 h0R hi hiR
  let dU := fun x => WithLp.ofLp (U.grad x)
  have hD : (D : Set (Fin (k + 1) → ℝ)) ⊆ Ω := Set.inter_subset_right
  have hDS := Measure.restrict_mono (μ := volume) hD le_rfl
  have hwp := memSobolev_of_sobolevSpace U
  have hp₁ : ENNReal.ofReal 1 ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal Fact.out
  have hw : MemSobolev D 1 le_rfl w dU :=
    ⟨(hwp.1.mono_exponent hp₁).mono_measure hDS, (hwp.2.1.mono_exponent hp₁).mono_measure hDS,
      hasWeakGradient_mono hwp.2.2 hD⟩
  obtain ⟨_, _, hfold⟩ := (foldlem.sobolev Ω Ψ O hO).1 1 le_rfl L₁ L₂
  obtain ⟨G, hG, _, _, hGR⟩ := hfold Ω Ψ O hO hLΨ D OΨ rfl hOΨ w dU hw
  have hGe := (X4_ae_split OΨ hsym).mp (gradient_unique hDUΨ hG.2.2)
  have hUR : ∀ᵐ y ∂volume.restrict (P : Set (Fin (k + 1) → ℝ)),
      DUΨ (R y) = R (DUΨ y) := by
    filter_upwards [hGe.1, hGe.2, (X4_ae_split OΨ hsym).mp hGR |>.1] with y h1 h2 h3
    rw [h1, h2, h3]
  let F (χ : (Fin (k + 1) → ℝ) → ℝ) (y : Fin (k + 1) → ℝ) :=
    dot (foldField Ω Ψ hO.1 B y (DUΨ y)) (testDerivative χ y)
  have hF := pairing_on_upper hΩb hO (D := D) rfl hOΨ B U hDUΨ Φ hΦ t ht hg0 (hU t).1
  have hFR := pairing_on_upper hΩb hO (D := D) rfl hOΨ B U hDUΨ (Φ ∘ R)
    (hΦ.comp hRdiff) tR htR hg0R (hU tR).1
  have hFv : (∫ y in (P : Set (Fin (k + 1) → ℝ)), F Φ y) = L t :=
    hF.2.trans (by simpa only [zero_apply, add_zero] using (hU t).2)
  have hFRv : (∫ y in (P : Set (Fin (k + 1) → ℝ)), F (Φ ∘ R) y) = L tR :=
    hFR.2.trans (by simpa only [zero_apply, add_zero] using (hU tR).2)
  have hreflect : (F Φ ∘ R) =ᵐ[volume.restrict (P : Set (Fin (k + 1) → ℝ))] F (Φ ∘ R) := by
    filter_upwards [hUR] with y hy
    change dot (foldField Ω Ψ hO.1 B (R y) (DUΨ (R y))) (testDerivative Φ (R y)) =
      dot (foldField Ω Ψ hO.1 B y (DUΨ y)) (testDerivative (Φ ∘ R) y)
    rw [hy, paired_reflection hO.1]
    exact congrArg _ (derivative_reflected hΦ y).symm
  have hFI : Integrable (F Φ) (volume.restrict (OΨ : Set (Fin (k + 1) → ℝ))) := by
    rw [X4_restrict_eq OΨ hsym, integrable_add_measure]
    exact ⟨hF.1, ((X4_mp_upper OΨ).integrable_comp_emb X4_measurableEmbedding).mp
      (hFR.1.congr hreflect.symm)⟩
  refine ⟨hFI, ?_⟩
  change (∫ y in (OΨ : Set (Fin (k + 1) → ℝ)), F Φ y) = ∫ᵛ y, Φ y ∂<•μ
  have hμL : (∫ᵛ y, Φ y ∂<•μ) = L t + L tR :=
    hμ.2.trans (congrArg₂ (· + ·) he.symm heR.symm)
  have heq : (∫ y in (P : Set (Fin (k + 1) → ℝ)), F Φ (reflectLast y)) =
      ∫ y in (P : Set (Fin (k + 1) → ℝ)), F (Φ ∘ R) y := integral_congr_ae hreflect
  exact (X4_integral_split OΨ hsym hFI).trans
    ((congrArg₂ (· + ·) hFv (heq.trans hFRv)).trans hμL.symm)

end PLaplace.Paper

end
