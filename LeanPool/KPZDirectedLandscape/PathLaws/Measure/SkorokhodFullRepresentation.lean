/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.SkorokhodCommonContinuityCode
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.SkorokhodBinaryCodeSampling
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.SkorokhodPrefixStability
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.SkorokhodPrefixLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.SkorokhodMeasurableDecoder
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.SkorokhodUniformCodeLaw

/-! # Skorokhod full representation -/

@[expose] public section
open Filter MeasureTheory Set
open scoped Topology
namespace PathLaws

/-- The common continuity code and its measurable decoder have convergent prefix
masses along the full weakly convergent sequence. This combines
`exists_common_binary_continuity_code` and `exists_measurable_code_decoder` with
the portmanteau theorem. -/
theorem exists_full_sequence_continuity_code
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : ProbabilityMeasure S} {Q : ℕ → ProbabilityMeasure S}
    (hQ : Tendsto Q atTop (𝓝 P)) :
    ∃ (encode : S → ℕ → Bool) (A : Set S) (decode : (ℕ → Bool) → S),
      Measurable encode ∧ MeasurableSet A ∧ Measurable decode ∧
      (∀ᵐ x ∂(P : Measure S), x ∈ A) ∧
      (∀ n, ∀ᵐ x ∂(Q n : Measure S), x ∈ A) ∧
      (∀ x ∈ A, decode (encode x) = x) ∧
      (∀ x ∈ A, ∀ U ∈ 𝓝 x, ∃ k : ℕ, ∀ y : S,
        (∀ i < k, encode y i = encode x i) → y ∈ U) ∧
      (∀ (μ : Measure S), (∀ᵐ x ∂μ, x ∈ A) →
        ∀ {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω) (sample : Ω → ℕ → Bool),
          Measurable sample → ρ.map sample = μ.map encode →
          ρ.map (decode ∘ sample) = μ ∧
            ∀ᵐ u ∂ρ, decode (sample u) ∈ A ∧ encode (decode (sample u)) = sample u) ∧
      (∀ p : List Bool, Tendsto (fun n => (Q n : Measure S)
        {x | List.ofFn (fun i : Fin p.length => encode x i.val) = p}) atTop
        (𝓝 ((P : Measure S)
          {x | List.ofFn (fun i : Fin p.length => encode x i.val) = p}))) := by
  classical
  let := TopologicalSpace.upgradeIsCompletelyMetrizable S
  obtain ⟨encode, A, he, hA, hAn, hP, hQmem, hfront, hshrink, hinj⟩ :=
    exists_common_binary_continuity_code P Q
  obtain ⟨decode, hd, hleft, htransfer⟩ :=
    exists_measurable_code_decoder.{_, _, 0} hA hAn he hinj
  refine ⟨encode, A, decode, he, hA, hd, hP, hQmem, hleft, ?_, ?_, ?_⟩
  · intro x hx U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨k, hk⟩ := hshrink x hx ε hε
    exact ⟨k, fun y hy => hball (by simpa [Metric.mem_ball, dist_comm] using hk y hy)⟩
  · exact fun μ hμ _ _ ρ sample hs hlaw => htransfer μ hμ ρ sample hs hlaw
  · intro p
    exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hQ (hfront p)


-- Assemble the representation from the uniform binary-code law sampler.
private theorem full_representation_of_uniform_sampler
    (hsampler : ∀ (ν : Measure (ℕ → Bool)) [IsProbabilityMeasure ν],
      let w (p : List Bool) := (ν {v | List.ofFn
        (fun i : Fin p.length => v i.val) = p}).toReal
      let ρ := (volume : Measure ℝ).restrict (Ico 0 1)
      ∃ (lo : List Bool → ℝ) (sample : ℝ → ℕ → Bool),
        lo [] = 0 ∧ Measurable sample ∧ ρ.map sample = ν ∧
        (∀ p b, lo (p ++ [b]) =
          lo p + if b then w (p ++ [false]) else 0) ∧
        ∀ (p : List Bool) u, u ∈ Ico (0 : ℝ) 1 →
          (List.ofFn (fun i : Fin p.length => sample u i.val) = p ↔
            u ∈ Ico (lo p) (lo p + w p)))
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : ProbabilityMeasure S} {Q : ℕ → ProbabilityMeasure S}
    (hQ : Tendsto Q atTop (𝓝 P)) :
    ∃ μ : Measure (ℕ → S), IsProbabilityMeasure μ ∧
      μ.map (fun x => x 0) = (P : Measure S) ∧
      (∀ n, μ.map (fun x => x (n + 1)) = (Q n : Measure S)) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => x (n + 1)) atTop (𝓝 (x 0)) := by
  classical
  -- The common code has a decoder and continuity-set masses for the full sequence.
  obtain ⟨encode, A, decode, he, hA, hd, hP, hQA, _, hshrink, htransfer, hmass⟩ :=
    exists_full_sequence_continuity_code hQ
  let ρ : Measure ℝ := volume.restrict (Ico 0 1)
  let ν : ℕ → Measure (ℕ → Bool) := fun n => (Q n : Measure S).map encode
  let νlim : Measure (ℕ → Bool) := (P : Measure S).map encode
  let : ∀ n, IsProbabilityMeasure (ν n) := fun _ => inferInstance
  let : IsProbabilityMeasure νlim := inferInstance
  let w (n : ℕ) (p : List Bool) := (ν n {v | List.ofFn
    (fun i : Fin p.length => v i.val) = p}).toReal
  let wlim (p : List Bool) := (νlim {v | List.ofFn
    (fun i : Fin p.length => v i.val) = p}).toReal
  -- Portmanteau and finiteness give convergence of real prefix weights.
  have hw (p : List Bool) : Tendsto (fun n => w n p) atTop (𝓝 (wlim p)) := by
    have hm : MeasurableSet {v : ℕ → Bool | List.ofFn
        (fun i : Fin p.length => v i.val) = p} := by
      have hfun : Measurable (fun v : ℕ → Bool => fun i : Fin p.length => v i.val) :=
        Measurable.of_eval fun i => measurable_pi_apply i.val
      have heq : {v : ℕ → Bool | List.ofFn (fun i : Fin p.length => v i.val) = p} =
          (fun v : ℕ → Bool => fun i : Fin p.length => v i.val) ⁻¹' {p.get} := by
        ext v
        change List.ofFn (fun i : Fin p.length => v i.val) = p ↔
          (fun i : Fin p.length => v i.val) = p.get
        simpa only [List.ofFn_get] using
          (List.ofFn_inj (f := fun i : Fin p.length => v i.val) (g := p.get))
      rw [heq]
      exact hfun (MeasurableSet.singleton _)
    have h := hmass p
    have hmapped : Tendsto (fun n => ν n {v | List.ofFn
        (fun i : Fin p.length => v i.val) = p}) atTop
        (𝓝 (νlim {v | List.ofFn (fun i : Fin p.length => v i.val) = p})) := by
      simpa only [ν, νlim, Measure.map_apply he hm, Set.preimage_ofPred_eq] using h
    exact (ENNReal.continuousAt_toReal (measure_ne_top νlim _)).tendsto.comp hmapped
  -- Sample all code laws on one uniform variable.
  choose lo s hroot hsmeas hslaw hnext hs using fun n => hsampler (ν n)
  obtain ⟨lolim, slim, hrootlim, hslimmeas, hslimlaw, hnextlim, hslim⟩ := hsampler νlim
  have hstable := ae_eventually_eq_binary_prefix_of_tendsto_weights w wlim lo lolim s slim
    hw hroot hrootlim hnext hnextlim hs hslim
  -- Decode each law; retain every right inverse simultaneously.
  have hdecoded (n : ℕ) := htransfer (Q n : Measure S) (hQA n) ρ (s n) (hsmeas n) (hslaw n)
  have hdecodedlim := htransfer (P : Measure S) hP ρ slim hslimmeas hslimlaw
  have hgood : ∀ᵐ u ∂ρ, ∀ n, decode (s n u) ∈ A ∧ encode (decode (s n u)) = s n u := by
    exact ae_all_iff.mpr (fun n => (hdecoded n).2)
  have hconv : ∀ᵐ u ∂ρ, Tendsto (fun n => decode (s n u)) atTop (𝓝 (decode (slim u))) := by
    filter_upwards [hstable, hgood, hdecodedlim.2] with u hu hg hglim
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨k, hk⟩ := hshrink (decode (slim u)) hglim.1 U hU
    filter_upwards [hu k] with n hn
    apply hk
    intro i hi
    have hbit := congrArg (fun p : List Bool => p[i]?) hn
    simpa [List.getElem?_ofFn, hi, (hg n).2, hglim.2] using hbit
  -- Push the common uniform measure forward to the trajectory space.
  let G : ℝ → ℕ → S := fun u i => match i with
    | 0 => decode (slim u)
    | n + 1 => decode (s n u)
  have hG : Measurable G := by
    apply Measurable.of_eval
    intro i
    cases i with
    | zero => exact hd.comp hslimmeas
    | succ n => exact hd.comp (hsmeas n)
  have : IsProbabilityMeasure ρ := ⟨by simp [ρ, Measure.restrict_apply, Real.volume_Ico]⟩
  refine ⟨ρ.map G, inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map (measurable_pi_apply 0) hG]
    exact hdecodedlim.1
  · intro n
    rw [Measure.map_map (measurable_pi_apply (n + 1)) hG]
    exact (hdecoded n).1
  · have hset : MeasurableSet {x : ℕ → S |
        Tendsto (fun n => x (n + 1)) atTop (𝓝 (x 0))} :=
      measurableSet_tendsto_fun (fun n => measurable_pi_apply (n + 1)) (measurable_pi_apply 0)
    exact (ae_map_iff hG.aemeasurable hset).2 hconv

/-- The full-sequence Skorokhod representation cited in DOV Lemma L:Sn-tight:
weakly convergent probability laws on a Polish space admit a common trajectory law
with the prescribed marginals and almost sure convergence. -/
theorem exists_full_almostSure_representation
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : ProbabilityMeasure S} {Q : ℕ → ProbabilityMeasure S}
    (hQ : Tendsto Q atTop (𝓝 P)) :
    ∃ μ : Measure (ℕ → S), IsProbabilityMeasure μ ∧
      μ.map (fun x => x 0) = (P : Measure S) ∧
      (∀ n, μ.map (fun x => x (n + 1)) = (Q n : Measure S)) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => x (n + 1)) atTop (𝓝 (x 0)) := by
  exact full_representation_of_uniform_sampler exists_uniform_binary_code_law_sampler hQ

end PathLaws
