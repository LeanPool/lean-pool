/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.Trunc
public import LeanPool.SolaUnique.Paper.Excess.TEq
public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Positive
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Dual
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Vague
public import LeanPool.SolaUnique.Library.Measure.VagueCompactness.Subsequence
public import LeanPool.SolaUnique.Library.Common.Sobolev.MeasureBasics

/-! # No Excessp: Step1 -/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported ZeroAtInfty BoundedContinuousFunction

namespace PLaplace.Paper.no_excessp

section Abstract

variable {X : Type*} [MeasurableSpace X]

private theorem positive_tv (s : SignedMeasure X)
    (hs : ∀ E, MeasurableSet E → 0 ≤ s E) : s.totalVariation.toSignedMeasure = s := by
  have hn : 0 ≤ s := fun E h => hs E h
  obtain ⟨μ, hμ, he⟩ : ∃ μ : Measure X, ∃ _ : IsFiniteMeasure μ, μ.toSignedMeasure = s :=
    ⟨_, inferInstance, s.toMeasureOfZeroLE_toSignedMeasure
      ((VectorMeasure.le_restrict_univ_iff_le _ _).mpr hn)⟩
  subst s
  apply Measure.toSignedMeasure_congr
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]

private theorem mid_tv (s : SignedMeasure X) (v : X → ℝ) (hv : Measurable v) :
    Tendsto (fun k : ℝ => (SignedMeasure.totalVariation (s.restrict {x | |v x| < k} - s)) Set.univ)
      atTop (𝓝 0) := by
  let A (k : ℝ) := {x | |v x| < k}
  have hm (k) : MeasurableSet (A k) := measurableSet_lt (show Measurable (fun x => |v x|) from
      continuous_abs.measurable.comp hv) measurable_const
  have ha : Antitone fun k => (A k)ᶜ := fun i j h => Set.compl_subset_compl.mpr
    (fun x hx => lt_of_lt_of_le (show |v x| < i from hx) h)
  have he : (⋂ k, (A k)ᶜ) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    exact Set.mem_iInter.mp hx (|v x| + 1) (lt_add_one (|v x|))
  have ht := tendsto_measure_iInter_atTop (μ := s.totalVariation)
    (fun k => (hm k).compl.nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at ht
  refine ht.congr fun k => ?_
  have h : s.restrict (A k) - s = -s.restrict (A k)ᶜ := by
    have heq := s.restrict_add_restrict_compl (hm k)
    calc
      _ = s.restrict (A k) - (s.restrict (A k) + s.restrict (A k)ᶜ) := by rw [heq]
      _ = _ := by abel
  change s.totalVariation (A k)ᶜ = SignedMeasure.totalVariation (s.restrict (A k) - s) Set.univ
  rw [h, SignedMeasure.totalVariation_neg, SignedMeasure.totalVariation_eq_variation,
    SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_restrict (hm k).compl,
    Measure.restrict_apply_univ]

private theorem unique_middle (s t : SignedMeasure X) (v : X → ℝ) (hv : Measurable v)
    (h : ∀ k : ℝ, 0 < k → s.restrict {x | |v x| < k} = t.restrict {x | |v x| < k}) :
    s = t := by
  apply VectorMeasure.ext
  intro E hE
  let B (j : ℕ) := E ∩ {x | |v x| < (j : ℝ) + 1}
  have hB (j) : MeasurableSet (B j) := hE.inter (measurableSet_lt (show Measurable (fun x => |v
      x|) from continuous_abs.measurable.comp hv) measurable_const)
  have hm : Monotone B := by
    intro i j hij x hx
    exact ⟨hx.1, lt_of_lt_of_le (show |v x| < (i : ℝ) + 1 from hx.2) (add_le_add_left
        (Nat.cast_le.mpr hij) _)⟩
  have hu : (⋃ j, B j) = E := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun _ => Set.inter_subset_left) ?_
    intro x hx
    obtain ⟨j, hj⟩ := exists_nat_gt |v x|
    exact Set.mem_iUnion.mpr ⟨j, hx, lt_trans hj (lt_add_one (j : ℝ))⟩
  have he : ∀ j, s (B j) = t (B j) := by
    intro j
    have H := congrArg (fun z : SignedMeasure X => z E) (h (↑j + 1) (by positivity))
    have hmj : MeasurableSet {x | |v x| < (j : ℝ) + 1} :=
      measurableSet_lt (continuous_abs.measurable.comp hv) measurable_const
    simpa only [s.restrict_apply hmj hE, t.restrict_apply hmj hE] using H
  rw [← hu]
  exact tendsto_nhds_unique ((s.tendsto_vectorMeasure_iUnion_atTop_nat hm hB).congr he)
    (t.tendsto_vectorMeasure_iUnion_atTop_nat hm hB)

variable [MetricSpace X] [SecondCountableTopology X] [BorelSpace X]

private theorem extract [CompactSpace X] (s : ℕ → FiniteMeasure X) (M : ℝ)
    (hb : ∀ᶠ i in atTop, (s i : Measure X) Set.univ ≤ ENNReal.ofReal M) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ b : FiniteMeasure X, Tendsto (s ∘ k) atTop (𝓝 b) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  obtain ⟨k, hk, b, hr, ht⟩ := Radon.K2_exists_subseq_pos
    (fun j => (s (j + N) : Measure X)) (fun K _ => ⟨M.toNNReal, fun j =>
      (measure_mono (Set.subset_univ K)).trans (hN _ (Nat.le_add_left N j))⟩)
  let : IsFiniteMeasure b := ⟨isCompact_univ.measure_lt_top⟩
  refine ⟨fun i => k i + N, fun _ _ h => Nat.add_lt_add_right (hk h) _,
    ⟨b, inferInstance⟩, FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_⟩
  exact fun φ => ht ⟨φ.toContinuousMap, HasCompactSupport.of_compactSpace _⟩

private theorem signed_ext [LocallyCompactSpace X] (s t : SignedMeasure X)
    (h : ∀ f : C_c(X, ℝ), ∫ᵛ x, f x ∂<•s = ∫ᵛ x, f x ∂<•t) : s = t := by
  obtain ⟨L, hL⟩ := Radon.c0Action_bijective.1 s
  obtain ⟨K, hK⟩ := Radon.c0Action_bijective.1 t
  have he : ⇑L = ⇑K := Radon.R3_denseRange_incl.equalizer L.continuous K.continuous
    (funext fun f => by rw [Function.comp_apply, Function.comp_apply, hL, hK]; exact h f)
  exact Radon.R3_ext fun f => by rw [← hL, he, hK]

omit [SecondCountableTopology X] in
private theorem int_of_tv [LocallyCompactSpace X] (s : ℝ → SignedMeasure X) (t : SignedMeasure X)
    (h : Tendsto (fun k => (s k - t).totalVariation Set.univ) atTop (𝓝 0))
    (φ : C_c(X, ℝ)) :
    Tendsto (fun k => ∫ᵛ x, φ x ∂<•(s k)) atTop (𝓝 (∫ᵛ x, φ x ∂<•t)) := by
  let f := Radon.R3_incl φ
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at ht
  have hl := ht.const_mul ‖f‖
  rw [mul_zero] at hl
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ hl)
  intro k
  rw [Real.norm_eq_abs]
  exact (show |(∫ᵛ x, f x ∂<•(s k)) - ∫ᵛ x, f x ∂<•t| ≤
      ‖f‖ * (s k - t).totalVariation.real Set.univ by
    rw [← Radon.R4_vint_sub]
    exact Radon.R2_abs_integral_le _ (norm_nonneg _) (Radon.R3_abs_le_norm f))

end Abstract

private theorem smooth_ext {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (s t : SignedMeasure ↥(P.carrier Ω))
    (h : ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
      ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•s = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•t) : s = t := by
  have := locallyCompactSpace_problemCarrier P Ω
  obtain ⟨L, hL⟩ := Radon.c0Action_bijective.1 s
  obtain ⟨K, hK⟩ := Radon.c0Action_bijective.1 t
  have hd : DenseRange (smoothTestSubmodule P Ω hΩb).subtype :=
    (dense_smooth_testSpace P Ω hΩb).denseRange_val
  have he : ⇑L = ⇑K := by
    refine hd.equalizer L.continuous K.continuous (funext fun f => ?_)
    obtain ⟨φ, hφ, hf⟩ := M4_exists_of_mem P Ω hΩb f.property
    rw [Function.comp_apply, Function.comp_apply, hL, hK]
    change (∫ᵛ x, f.val x ∂<•s) = ∫ᵛ x, f.val x ∂<•t
    simp_rw [hf]
    exact h φ hφ
  exact Radon.R3_ext fun f => by rw [← hL, he, hK]



private theorem on_carrier {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (i : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)))
    (s : ℕ → FiniteMeasure ↥(P.carrier Ω)) (b : FiniteMeasure ↥(closure (Ω : Set (Fin n → ℝ))))
    (h : Tendsto (fun j => (s j).map (Set.inclusion i)) atTop (𝓝 b)) :
    (∀ φ : C_c(↥(P.carrier Ω), ℝ),
      Tendsto (fun j => ∫ x, φ x ∂(s j : Measure ↥(P.carrier Ω))) atTop
        (𝓝 (∫ x, φ x ∂((b.comap (Set.inclusion i)) : Measure ↥(P.carrier Ω))))) ∧
    Tendsto (fun j => (s j : Measure ↥(P.carrier Ω)) Set.univ) atTop
      (𝓝 ((b : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) Set.univ)) := by
  let V := closure (Ω : Set (Fin n → ℝ))
  have : CompactSpace ↥V := isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  have ho : IsOpenEmbedding (Set.inclusion i) := by
    apply IsOpenEmbedding.inclusion
    cases P with
    | dirichlet => exact Ω.isOpen.preimage continuous_subtype_val
    | neumann =>
      have he : (Subtype.val ⁻¹' Problem.neumann.carrier Ω : Set ↥V) = Set.univ :=
        Set.eq_univ_of_forall fun x => x.property
      rw [he]
      exact isOpen_univ
  have em := ho.measurableEmbedding
  constructor
  · intro φ
    obtain ⟨ψ, hc, he, hz⟩ : ∃ ψ : ↥V → ℝ, Continuous ψ ∧
        (∀ x, ψ (Set.inclusion i x) = φ x) ∧ (∀ y, y ∉ Set.range (Set.inclusion i) → ψ y = 0) := by
      cases P with
      | neumann =>
        refine ⟨φ, φ.continuous, fun _ => rfl, fun y hy => (hy ⟨y, rfl⟩).elim⟩
      | dirichlet =>
        let f := Function.extend Subtype.val (⇑φ) 0
        have hf : Continuous f :=
          HasCompactSupport.continuous_extend_zero Ω.isOpen φ.continuous φ.hasCompactSupport
        refine ⟨fun y => f y, hf.comp continuous_subtype_val,
          fun x => Subtype.val_injective.extend_apply _ _ x, fun y hy => ?_⟩
        exact Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => hy ⟨x, Subtype.ext hx⟩)
    let g : ↥V →ᵇ ℝ := (Radon.R3_incl (⟨⟨ψ, hc⟩, HasCompactSupport.of_compactSpace _⟩ : C_c(↥V,
        ℝ))).toBCF
    have H := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h g
    have He : ∀ x, g (Set.inclusion i x) = φ x := he
    have Ht : (∫ x, φ x ∂((b.comap (Set.inclusion i)) : Measure ↥(P.carrier Ω))) =
        ∫ y, g y ∂(b : Measure ↥V) := by
      have hz' : ∀ y, y ∉ Set.range (Set.inclusion i) → g y = 0 := hz
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz', ← em.map_comap, em.integral_map]
      simp_rw [He]
      rfl
    rw [Ht]
    simpa only [FiniteMeasure.toMeasure_map, em.integral_map, He] using H
  · have H := (ENNReal.continuous_coe.tendsto _).comp h.mass
    simpa only [Function.comp_def, FiniteMeasure.ennreal_mass, FiniteMeasure.toMeasure_map,
      em.map_apply, Set.preimage_univ] using H



private theorem integral_split {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] (s : SignedMeasure X) (b c : FiniteMeasure X) (f : C_c(X, ℝ)) :
    (∫ᵛ x, f x ∂<•(s + (b : Measure X).toSignedMeasure - (c : Measure X).toSignedMeasure)) =
      (∫ᵛ x, f x ∂<•s) + (∫ x, f x ∂(b : Measure X)) - ∫ x, f x ∂(c : Measure X) := by
  have hi (t : SignedMeasure X) : t.Integrable f := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact (Radon.R3_incl f).toBCF.integrable _
  rw [VectorMeasure.integral_sub_vectorMeasure (hi _) (hi _),
    VectorMeasure.integral_add_vectorMeasure (hi _) (hi _),
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]

private theorem common_limits {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (i : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)))
    (m : ℝ → SignedMeasure ↥(P.carrier Ω)) (μ s : SignedMeasure ↥(P.carrier Ω))
    (v : ↥(P.carrier Ω) → ℝ) (hv : Measurable v)
    (b c : ℝ → FiniteMeasure ↥(P.carrier Ω)) (M : ℝ)
    (hm : ∀ k : ℝ, 0 < k → (m k).totalVariation Set.univ ≤ ENNReal.ofReal M)
    (hd : ∀ k : ℝ, 0 < k →
      m k = s.restrict {x | |v x| < k} + (b k : Measure ↥(P.carrier Ω)).toSignedMeasure -
        (c k : Measure ↥(P.carrier Ω)).toSignedMeasure ∧
      (m k).totalVariation Set.univ = s.totalVariation {x | |v x| < k} +
        (b k : Measure ↥(P.carrier Ω)) Set.univ + (c k : Measure ↥(P.carrier Ω)) Set.univ)
    (hμ : ∀ f : C_c(↥(P.carrier Ω), ℝ),
      Tendsto (fun k => ∫ᵛ x, f x ∂<•(m k)) atTop (𝓝 (∫ᵛ x, f x ∂<•μ)))
    (ks : ℕ → ℝ) (hks : Tendsto ks atTop atTop) :
    ∃ (σ : ℕ → ℕ) (B C : FiniteMeasure ↥(closure (Ω : Set (Fin n → ℝ)))), StrictMono σ ∧
      Tendsto (fun j => (b (ks (σ j))).map (Set.inclusion i)) atTop (𝓝 B) ∧
      Tendsto (fun j => (c (ks (σ j))).map (Set.inclusion i)) atTop (𝓝 C) ∧
      (∀ f : C_c(↥(P.carrier Ω), ℝ),
        Tendsto (fun j => ∫ x, f x ∂(b (ks (σ j)) : Measure ↥(P.carrier Ω))) atTop
          (𝓝 (∫ x, f x ∂((B.comap (Set.inclusion i)) : Measure ↥(P.carrier Ω))))) ∧
      (∀ f : C_c(↥(P.carrier Ω), ℝ),
        Tendsto (fun j => ∫ x, f x ∂(c (ks (σ j)) : Measure ↥(P.carrier Ω))) atTop
          (𝓝 (∫ x, f x ∂((C.comap (Set.inclusion i)) : Measure ↥(P.carrier Ω))))) ∧
      Tendsto (fun j => (b (ks (σ j)) : Measure ↥(P.carrier Ω)) Set.univ) atTop
        (𝓝 ((B : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) Set.univ)) ∧
      Tendsto (fun j => (c (ks (σ j)) : Measure ↥(P.carrier Ω)) Set.univ) atTop
        (𝓝 ((C : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) Set.univ)) ∧
      μ = s + ((B.comap (Set.inclusion i)) : Measure ↥(P.carrier Ω)).toSignedMeasure -
        ((C.comap (Set.inclusion i)) : Measure ↥(P.carrier Ω)).toSignedMeasure ∧
      Tendsto (fun j => (m (ks (σ j))).totalVariation Set.univ) atTop
        (𝓝 (s.totalVariation Set.univ + (B : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) Set.univ +
          (C : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) Set.univ)) := by
  have := locallyCompactSpace_problemCarrier P Ω
  have : CompactSpace ↥(closure (Ω : Set (Fin n → ℝ))) :=
    isCompact_iff_compactSpace.mp hΩb.isCompact_closure
  have hbound (k) (hk : 0 < k) :
      ((b k).map (Set.inclusion i) : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) Set.univ ≤
        ENNReal.ofReal M ∧
      ((c k).map (Set.inclusion i) : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) Set.univ ≤
        ENNReal.ofReal M := by
    simp only [FiniteMeasure.toMeasure_map, Measure.map_apply (measurable_inclusion i)
      MeasurableSet.univ, Set.preimage_univ]
    have H := hm k hk
    rw [(hd k hk).2] at H
    exact ⟨le_trans ((le_add_self).trans le_self_add) H, le_trans le_add_self H⟩
  obtain ⟨τ, hτ, B, hB⟩ := extract (fun j => (b (ks j)).map (Set.inclusion i)) M
    ((hks.eventually (eventually_gt_atTop 0)).mono fun j hj => (hbound _ hj).1)
  obtain ⟨ρ, hρ, C, hC⟩ := extract (fun j => (c (ks (τ j))).map (Set.inclusion i)) M
    (((hks.comp hτ.tendsto_atTop).eventually (eventually_gt_atTop 0)).mono
      fun j hj => (hbound _ hj).2)
  let σ := τ ∘ ρ
  have hσ : StrictMono σ := hτ.comp hρ
  have hk := hks.comp hσ.tendsto_atTop
  have HB := hB.comp hρ.tendsto_atTop
  obtain ⟨hb, hb'⟩ := on_carrier P Ω hΩb i (fun j => b (ks (σ j))) B HB
  obtain ⟨hc, hc'⟩ := on_carrier P Ω hΩb i (fun j => c (ks (σ j))) C hC
  refine ⟨σ, B, C, hσ, HB, hC, hb, hc, hb', hc', ?_, ?_⟩
  · apply signed_ext
    intro f
    rw [integral_split]
    apply tendsto_nhds_unique ((hμ f).comp hk)
    have hmid := int_of_tv (fun k => s.restrict {x | |v x| < k}) s (mid_tv s v hv) f
    refine (((hmid.comp hk).add (hb f)).sub (hc f)).congr' ?_
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with j hj
    dsimp only [Function.comp_apply] at hj ⊢
    rw [(hd _ hj).1, integral_split]
  · have hmono : Monotone fun k : ℝ => {x | |v x| < k} :=
      fun _ _ h _ hx => lt_of_lt_of_le hx h
    have hlim := tendsto_measure_iUnion_atTop (μ := s.totalVariation) hmono
    have hun : (⋃ k : ℝ, {x | |v x| < k}) = Set.univ :=
      Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨|v x| + 1, lt_add_one |v x|⟩
    rw [hun] at hlim
    refine (((hlim.comp hk).add hb').add hc').congr' ?_
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with j hj
    exact (hd _ hj).2.symm

/-- `no-excessp#step1`. Reduction to two positive weak limits on the
closure. We record the diffuse measure, the signed and positive forms of the level measures,
the convergence of the middle restrictions in total variation, and both identities (ne-0).
The two vague limits on the carrier are recorded before possible boundary loss is excluded. -/
theorem step1 {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    -- Assumption (T), with its constant `M₀`
    (u : (Fin n → ℝ) → ℝ) (_hu : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (M₀ : ℝ)
    (_hT : ∀ (k : ℝ) (hk : 0 < k), ∃ w : ↥(P.testSubmodule Ω p),
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (u x)) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
        Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
          M₀ * (⨆ x : ↥(Ω : Set (Fin n → ℝ)), |φ x|))
    -- the measures `m_k`
    (m : ℝ → SignedMeasure ↥(P.carrier Ω))
    (_hm : ∀ (k : ℝ) (hk : 0 < k) (φ : (Fin n → ℝ) → ℝ), P.IsSmoothTest Ω φ →
      (m k).Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∀ w : SobolevSpace Ω p,
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
        ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x)))
            (fun i => fderiv ℝ φ x (Pi.single i 1)) =
          ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•(m k))
    -- `ū̃`
    (ut : (Fin n → ℝ) → ℝ) (_hutm : Measurable ut)
    (_hut : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      IsQuasiRepOn p P Ω hΩb hΩL w (fun x => trunc k hk (ut x)))
    -- `Dū` (lem:trunc, (ts1))
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (_hG : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => if |u x| < k then G x else 0)
    -- `m_*` (lem:trunc, (ts2))
    (mstar : SignedMeasure ↥(P.carrier Ω))
    (_hmstar : ∀ k : ℝ, 0 < k →
      (m k).restrict {x | |ut (x : Fin n → ℝ)| < k} =
        mstar.restrict {x | |ut (x : Fin n → ℝ)| < k})
    -- `μ`, the measure of (eq:T-mu)
    (μ : SignedMeasure ↥(P.carrier Ω))
    (_hμ : ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
      μ.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
        ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ)
    (ks : ℕ → ℝ) (hks : Tendsto ks atTop atTop) :
    let i : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := by
      cases P
      exacts [subset_closure, Set.Subset.rfl]
    let b : ℝ → FiniteMeasure ↥(P.carrier Ω) := fun k =>
      ⟨SignedMeasure.totalVariation ((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)}), inferInstance⟩
    let c : ℝ → FiniteMeasure ↥(P.carrier Ω) := fun k =>
      ⟨SignedMeasure.totalVariation (-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k}), inferInstance⟩
    (∀ E : Set ↥(P.carrier Ω), MeasurableSet E → IsPolar p (Subtype.val '' E) →
      mstar.totalVariation E = 0) ∧
    (∀ f : C_c(↥(P.carrier Ω), ℝ),
      Tendsto (fun k => ∫ᵛ x, f x ∂<•(m k)) atTop (𝓝 (∫ᵛ x, f x ∂<•μ))) ∧
    (∀ k : ℝ, 0 < k →
      (b k : Measure ↥(P.carrier Ω)).toSignedMeasure =
        (m k).restrict {x | k ≤ ut (x : Fin n → ℝ)} ∧
      (c k : Measure ↥(P.carrier Ω)).toSignedMeasure =
        -(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k} ∧
      m k = mstar.restrict {x | |ut (x : Fin n → ℝ)| < k} +
        (b k : Measure ↥(P.carrier Ω)).toSignedMeasure -
        (c k : Measure ↥(P.carrier Ω)).toSignedMeasure) ∧
    Tendsto (fun k : ℝ => SignedMeasure.totalVariation
      (mstar.restrict {x | |ut (x : Fin n → ℝ)| < k} - mstar) Set.univ) atTop (𝓝 0) ∧
    ∃ (σ : ℕ → ℕ) (B C : FiniteMeasure ↥(closure (Ω : Set (Fin n → ℝ)))), StrictMono σ ∧
      Tendsto (fun j => (b (ks (σ j))).map (Set.inclusion i)) atTop (𝓝 B) ∧
      Tendsto (fun j => (c (ks (σ j))).map (Set.inclusion i)) atTop (𝓝 C) ∧
      (∀ f : C_c(↥(P.carrier Ω), ℝ),
        Tendsto (fun j => ∫ x, f x ∂(b (ks (σ j)) : Measure ↥(P.carrier Ω))) atTop
          (𝓝 (∫ x, f x ∂((B.comap (Set.inclusion i)) : Measure ↥(P.carrier Ω))))) ∧
      (∀ f : C_c(↥(P.carrier Ω), ℝ),
        Tendsto (fun j => ∫ x, f x ∂(c (ks (σ j)) : Measure ↥(P.carrier Ω))) atTop
          (𝓝 (∫ x, f x ∂((C.comap (Set.inclusion i)) : Measure ↥(P.carrier Ω))))) ∧
      Tendsto (fun j => (b (ks (σ j)) : Measure ↥(P.carrier Ω)) Set.univ) atTop
        (𝓝 ((B : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) Set.univ)) ∧
      Tendsto (fun j => (c (ks (σ j)) : Measure ↥(P.carrier Ω)) Set.univ) atTop
        (𝓝 ((C : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) Set.univ)) ∧
      μ = mstar + ((B.comap (Set.inclusion i)) : Measure ↥(P.carrier Ω)).toSignedMeasure -
        ((C.comap (Set.inclusion i)) : Measure ↥(P.carrier Ω)).toSignedMeasure ∧
      Tendsto (fun j => (m (ks (σ j))).totalVariation Set.univ) atTop
        (𝓝 (mstar.totalVariation Set.univ + (B : Measure ↥(closure (Ω : Set (Fin n → ℝ))))
            Set.univ +
          (C : Measure ↥(closure (Ω : Set (Fin n → ℝ)))) Set.univ)) := by
  intro i b c
  obtain ⟨-, G', -, -, hG', -, -, t, -, ht, hts, μ', -, hμ', hconv, -⟩ :=
    lem_trunc P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0 u _hu M₀ _hT m _hm
  obtain ⟨htm, hsign⟩ := hts ut _hutm _hut
  have huv : Measurable (fun x : ↥(P.carrier Ω) => ut (x : Fin n → ℝ)) :=
    _hutm.comp measurable_subtype_coe
  have he := unique_middle t mstar _ huv (fun k hk => (htm k hk).symm.trans (_hmstar k hk))
  subst t
  have hg : G =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] G' := by
    have H (j : ℕ) : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
        |u x| < (j : ℝ) + 1 → G x = G' x := by
      have hj : 0 < (j : ℝ) + 1 := by positivity
      obtain ⟨w, hw, -⟩ := _hT _ hj
      filter_upwards [(_hG _ hj w hw).symm.trans (hG' _ hj w hw)] with x hx h
      simpa only [ite_eq_left h] using hx
    filter_upwards [ae_all_iff.mpr H] with x hx
    obtain ⟨j, hj⟩ := exists_nat_gt |u x|
    exact hx j (lt_trans hj (lt_add_one (j : ℝ)))
  have heμ : μ = μ' := by
    apply smooth_ext P Ω hΩb
    intro φ hφ
    rw [← (_hμ φ hφ).2, ← (hμ' φ hφ).2.2]
    exact integral_congr_ae (hg.mono fun x hx => by simp only [hx])
  subst μ'
  have hd (k : ℝ) (hk : 0 < k) :
      (b k : Measure ↥(P.carrier Ω)).toSignedMeasure =
        (m k).restrict {x | k ≤ ut (x : Fin n → ℝ)} ∧
      (c k : Measure ↥(P.carrier Ω)).toSignedMeasure =
        -(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k} ∧
      m k = mstar.restrict {x | |ut (x : Fin n → ℝ)| < k} +
        (b k : Measure ↥(P.carrier Ω)).toSignedMeasure -
        (c k : Measure ↥(P.carrier Ω)).toSignedMeasure := by
    obtain ⟨hn, -, -, -, heq, -⟩ := hsign k hk
    have hb := positive_tv ((m k).restrict {x | k ≤ ut (x : Fin n → ℝ)})
      (fun E hE => (hn E hE).1)
    have hc := positive_tv (-(m k).restrict {x | ut (x : Fin n → ℝ) ≤ -k})
      (fun E hE => (hn E hE).2)
    refine ⟨hb, hc, ?_⟩
    rw [← hb, ← hc] at heq
    exact heq
  have hm := (eq_T_eq P Ω hΩb _hΩc hΩL p hp hpn ν Λ hν hνΛ a _ha _hgrowth _ha0 u _hu
    M₀ _hT).2.1 m _hm
  refine ⟨ht, hconv, hd, mid_tv mstar _ huv, common_limits P Ω hΩb i m μ mstar _ huv b c M₀
    (fun k hk => (hm k hk).1) ?_ hconv ks hks⟩
  exact fun k hk => ⟨(hd k hk).2.2, (hsign k hk).2.2.2.2.2⟩

end PLaplace.Paper.no_excessp

end
