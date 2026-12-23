/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.ZeroLimits.Step1
public import LeanPool.SolaUnique.Paper.Prelim.Weak
public import LeanPool.SolaUnique.Paper.Prelim.Poincare
public import LeanPool.SolaUnique.Paper.Prelim.Sobolev
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.GradientMoments
public import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.Rellich
public import LeanPool.SolaUnique.Library.Common.Potential.SobolevPairing
public import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
public import LeanPool.SolaUnique.Library.Sobolev.Trace.Exponents

/-! # Zero Limits: Step2 -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}

private theorem exists_median {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {u : X → ℝ} (hu : Measurable u) :
    ∃ c : ℝ, μ {x | c < u x} ≤ μ Set.univ / 2 ∧ μ {x | u x < c} ≤ μ Set.univ / 2 := by
  let m := μ Set.univ / 2
  by_cases hμ : μ Set.univ = 0
  · exact ⟨0, (measure_mono (Set.subset_univ _)).trans (by simp [hμ]),
      (measure_mono (Set.subset_univ _)).trans (by simp [hμ])⟩
  have hm : 0 < m := ENNReal.half_pos hμ
  have hmf : m ≠ ⊤ := by
    exact ENNReal.div_ne_top (measure_ne_top μ _) (by norm_num)
  have hmlt : m < μ Set.univ := by
    rw [← ENNReal.add_halves (μ Set.univ)]
    exact ENNReal.lt_add_right hmf hm.ne'
  let S : Set ℝ := {c | m ≤ μ {x | u x ≤ c}}
  have hSup : (⋃ j : ℕ, {x | u x ≤ (j : ℝ)}) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨j, hj⟩ := exists_nat_gt (u x)
    exact ⟨j, hj.le⟩
  have hInc : Monotone (fun j : ℕ => {x | u x ≤ (j : ℝ)}) :=
    fun i j h x hx => by
      change u x ≤ (j : ℝ)
      exact (show u x ≤ (i : ℝ) from hx).trans (Nat.cast_le.2 h)
  have hnonempty : S.Nonempty := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) hInc
    rw [hSup] at h
    obtain ⟨j, hj⟩ := (h.eventually (lt_mem_nhds hmlt)).exists
    exact ⟨(j : ℝ), hj.le⟩
  let s := fun j : ℕ => {x | u x ≤ -(j : ℝ)}
  have hInf : (⋂ j, s j) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro x hx
    obtain ⟨j, hj⟩ := exists_nat_gt (-u x)
    have h := Set.mem_iInter.1 hx j
    change u x ≤ -(j : ℝ) at h
    linarith
  have hDec : Antitone s := fun i j hij x hx => by
    change u x ≤ -(i : ℝ)
    exact hx.trans (neg_le_neg (Nat.cast_le.2 hij))
  have hBdd : BddBelow S := by
    have h := tendsto_measure_iInter_atTop (μ := μ)
      (fun j => (measurableSet_le hu measurable_const).nullMeasurableSet : ∀ j,
          NullMeasurableSet (s j) μ)
      hDec ⟨0, measure_ne_top μ _⟩
    rw [hInf, measure_empty] at h
    obtain ⟨j, hj⟩ := (h.eventually (gt_mem_nhds hm)).exists
    refine ⟨-(j : ℝ), fun t ht => le_of_not_gt fun htj => ?_⟩
    exact hj.not_ge (ht.trans (measure_mono
      (show {x | u x ≤ t} ⊆ s j from fun _ hx => hx.trans htj.le)))
  let c := sInf S
  have hleft (t : ℝ) (ht : t < c) : μ {x | u x ≤ t} ≤ m :=
    (not_le.1 fun h => ht.not_ge (csInf_le hBdd (show t ∈ S from h))).le
  have hright (t : ℝ) (ht : c < t) : μ {x | t < u x} ≤ m := by
    obtain ⟨r, hr, hrt⟩ := exists_lt_of_csInf_lt hnonempty ht
    have htS : m ≤ μ {x | u x ≤ t} := hr.trans (measure_mono
      (show {x | u x ≤ r} ⊆ {x | u x ≤ t} from fun _ hx => hx.trans hrt.le))
    have hcomp : {x | t < u x} = {x | u x ≤ t}ᶜ := by ext x; simp
    rw [hcomp, measure_compl (measurableSet_le hu measurable_const) (measure_ne_top μ _)]
    refine (tsub_le_tsub_left htS _).trans ?_
    change μ Set.univ - m ≤ m
    rw [show m = μ Set.univ / 2 from rfl, ENNReal.sub_half (measure_ne_top μ _)]
  let ε := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have hε (i : ℕ) : 0 < ε i := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hεm : Antitone ε := fun i j hij => one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.2 hij) 1)
  have hLeftUnion : (⋃ i : ℕ, {x | u x ≤ c - ε i}) = {x | u x < c} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi⟩
      linarith [hε i]
    · intro hx
      obtain ⟨i, hi⟩ := (hε₀.eventually (gt_mem_nhds (sub_pos.2 hx))).exists
      exact ⟨i, by linarith⟩
  have hRightUnion : (⋃ i : ℕ, {x | c + ε i < u x}) = {x | c < u x} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi⟩
      linarith [hε i]
    · intro hx
      obtain ⟨i, hi⟩ := (hε₀.eventually (gt_mem_nhds (sub_pos.2 hx))).exists
      exact ⟨i, by linarith⟩
  refine ⟨c, ?_, ?_⟩
  · have hInc : Monotone (fun i : ℕ => {x | c + ε i < u x}) :=
      fun i j hij x hx => by
        change c + ε j < u x
        exact (add_le_add_right (hεm hij) c).trans_lt (show c + ε i < u x from hx)
    rw [← hRightUnion, hInc.measure_iUnion]
    exact iSup_le fun i => hright _ (by linarith [hε i])
  · have hInc : Monotone (fun i : ℕ => {x | u x ≤ c - ε i}) :=
      fun i j hij x hx => by
        change u x ≤ c - ε j
        exact (show u x ≤ c - ε i from hx).trans (sub_le_sub_left (hεm hij) c)
    rw [← hLeftUnion, hInc.measure_iUnion]
    exact iSup_le fun i => hleft _ (by linarith [hε i])

private theorem weak_value_of_L1 {r : ℝ} [Fact (1 ≤ r)] (hr : 1 < r)
    [IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ)))]
    (v : ℕ → SobolevSpace Ω r) (V : SobolevSpace Ω r)
    (hv : ∀ ℓ : StrongDual ℝ (SobolevSpace Ω r),
      Tendsto (fun j => ℓ (v j)) atTop (𝓝 (ℓ V)))
    {u : (Fin n → ℝ) → ℝ} (hu : Integrable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hval : Tendsto (fun j => eLpNorm (fun x => (v j).value x - u x) 1
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0)) :
    V.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hi (w : SobolevSpace Ω r) : Integrable w.value μ :=
    (Lp.memLp w.value).integrable (ENNReal.one_le_ofReal.2 hr.le)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ => (hi V).integrableOn) (fun s _ _ => hu.integrableOn) ?_
  intro s hs _
  let f := s.indicator (fun _ : Fin n → ℝ => (1 : ℝ))
  have hfm : AEStronglyMeasurable f μ := (measurable_const.indicator hs).aestronglyMeasurable
  have hf (x : Fin n → ℝ) : ‖f x‖ ≤ 1 := by by_cases hx : x ∈ s <;> simp [f, hx]
  obtain ⟨ℓ, hℓ⟩ := exists_value_functional (W := Ω) hr (MemLp.of_bound hfm 1 (ae_of_all _ hf))
  have hweak : Tendsto (fun j => ∫ x, (v j).value x * f x ∂μ) atTop
      (𝓝 (∫ x, V.value x * f x ∂μ)) := by
    simpa only [hℓ] using hv ℓ
  have hstrong := DC3_tendsto_integral_mul (fun j => hi (v j)) hu hval hfm hf
  have heq (g : (Fin n → ℝ) → ℝ) : (∫ x, g x * f x ∂μ) = ∫ x in s, g x ∂μ := by
    rw [← integral_indicator hs]
    exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ s <;> simp [f, hx])
  rw [← heq, ← heq]
  exact tendsto_nhds_unique hweak hstrong

private theorem sobolev_norm_bound {p : ℝ} [Fact (1 ≤ p)]
    (C : ℝ) (w : SobolevSpace Ω p)
    (hval : eLpNorm w.value (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal C)
    (hgrad : eLpNorm w.grad (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal C) :
    ‖w‖ ≤ 2 * max C 0 := by
  refine (norm_le_value_add_grad w).trans ?_
  rw [Lp.norm_def, Lp.norm_def]
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hval
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgrad
  rw [ENNReal.toReal_ofReal'] at h1 h2
  linarith

private theorem weak_fixed_truncations (P : Problem) {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) (ν : ℝ) (hν : 0 < ν) (M₀ : NNReal)
    [IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ)))]
    (U : ℕ → SobolevSpace Ω p) {W : (Fin n → ℝ) → ℝ}
    (hW : Integrable W (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hW₁ : Tendsto (fun j => eLpNorm (fun x => (U j).value x - W x) 1
      (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0))
    (k : ℝ) (hk : 0 < k)
    (v : ℕ → ↥(P.testSubmodule Ω p)) (hv : ∀ j, IsTruncationOf k hk (U j) (v j))
    (hE : ∀ j, ν * (∫ x in (Ω : Set (Fin n → ℝ)), ‖(v j : SobolevSpace Ω p).grad x‖ ^ p) ≤ k * M₀) :
    ∃ V : ↥(P.testSubmodule Ω p),
      (V : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk (W x)) ∧
      ∀ ℓ : StrongDual ℝ (SobolevSpace Ω p),
        Tendsto (fun j => ℓ (v j : SobolevSpace Ω p)) atTop (𝓝 (ℓ (V : SobolevSpace Ω p))) := by
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have hp0 : 0 < p := by linarith
  let w := fun j => (v j : SobolevSpace Ω p)
  let T := fun x => trunc k hk (W x)
  have hTi : Integrable T μ :=
    Integrable.of_bound ((continuous_trunc k hk).comp_aestronglyMeasurable hW.aestronglyMeasurable)
      k (ae_of_all _ fun x => by simpa [T, Real.norm_eq_abs] using abs_trunc_le_height k hk (W x))
  have hval : Tendsto (fun j => eLpNorm (fun x => (w j).value x - T x) 1 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW₁
      (fun _ => zero_le) fun j => ?_
    refine eLpNorm_mono_ae ((Lp.aestronglyMeasurable (w j).value).sub hTi.aestronglyMeasurable) ?_
    filter_upwards [(hv j).1] with x hx
    change (w j).value x = _ at hx
    rw [hx, ← dist_eq_norm, ← dist_eq_norm]
    simpa [T] using (T4_lipschitzWith_trunc k hk).dist_le_mul ((U j).value x) (W x)
  have hgrad (j : ℕ) : ‖(w j).grad‖ ≤ (k * (M₀ : ℝ) / ν) ^ p⁻¹ := by
    have h := hE j
    rw [integral_Lp_norm_rpow] at h
    have h' : ‖(w j).grad‖ ^ p ≤ k * (M₀ : ℝ) / ν :=
      (le_div_iff₀ hν).2 (by simpa only [mul_comm] using h)
    exact (Real.rpow_le_rpow (by positivity) h' (inv_nonneg.2 hp0.le)).trans_eq' (by
      rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hp0.ne', Real.rpow_one])
  have hvalue (j : ℕ) : ‖(w j).value‖ ≤ (k ^ p * μ.real Set.univ) ^ p⁻¹ := by
    have h : ‖(w j).value‖ ^ p ≤ k ^ p * μ.real Set.univ := by
      rw [← integral_Lp_norm_rpow]
      refine (integral_mono_ae (integrable_norm_rpow (w j).value) (integrable_const (k ^ p))
          ?_).trans_eq ?_
      · filter_upwards [(hv j).1] with x hx
        change (w j).value x = _ at hx
        rw [Real.norm_eq_abs, hx]
        exact Real.rpow_le_rpow (abs_nonneg _) (abs_trunc_le_height k hk _) hp0.le
      · change (∫ _, k ^ p ∂μ) = _
        simp [mul_comm]
    exact (Real.rpow_le_rpow (by positivity) h (inv_nonneg.2 hp0.le)).trans_eq' (by
      rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hp0.ne', Real.rpow_one])
  have hnorm (j : ℕ) : ‖v j‖ ≤ (k ^ p * μ.real Set.univ) ^ p⁻¹ +
      (k * (M₀ : ℝ) / ν) ^ p⁻¹ :=
    (norm_le_value_add_grad (w j)).trans (add_le_add (hvalue j) (hgrad j))
  let S := P.testSubmodule Ω p
  have hclosed : IsClosed (S : Set (SobolevSpace Ω p)) := by
    cases P
    · exact zeroTraceSubspace_isClosed Ω p
    · exact isClosed_univ
  have : CompleteSpace S := hclosed.completeSpace_coe
  have hR := reflexive_of_isClosed_submodule (reflexive_w1p Ω p hp) S hclosed
  have hsub (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
      ∃ V : S, ∃ ks : ℕ → ℕ, StrictMono ks ∧
        (V : SobolevSpace Ω p).value =ᵐ[μ] T ∧
        ∀ ℓ : StrongDual ℝ (SobolevSpace Ω p),
          Tendsto (fun j => ℓ (w (ns (ks j)))) atTop (𝓝 (ℓ (V : SobolevSpace Ω p))) := by
    obtain ⟨V, ks, hks, hlim⟩ := @exists_weakly_convergent_subseq (↥S) inferInstance
        (Submodule.normedSpace S)
      (hclosed.completeSpace_coe) hR
      (fun j => v (ns j)) ⟨_, fun j => hnorm (ns j)⟩
    have hlim' (ℓ : StrongDual ℝ (SobolevSpace Ω p)) :=
      hlim (ℓ.comp S.subtypeL)
    refine ⟨V, ks, hks, ?_, hlim'⟩
    exact weak_value_of_L1 hp (fun j => w (ns (ks j))) V hlim' hTi
      (hval.comp (hns.comp hks.tendsto_atTop))
  obtain ⟨V, _, _, hV, -⟩ := hsub id tendsto_id
  refine ⟨V, hV, fun ℓ => tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨V', ks, _, hV', hlim⟩ := hsub ns hns
  have heq : (V' : SobolevSpace Ω p) = (V : SobolevSpace Ω p) := by
    have e := hV'.trans hV.symm
    exact T4_ext (Lp.ext e) (Lp.ext (sobolev_grad_ae_eq e))
  exact ⟨ks, heq ▸ hlim ℓ⟩

private theorem centered_truncation_bounds (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (as : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (has : ∀ j, IsCaratheodory Ω (as j))
    (hsg : ∀ j, SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ (as j))
    (hs0 : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), as j x 0 = 0)
    (σs : ℕ → SignedMeasure ↥(P.carrier Ω))
    (hσs : ∀ j, IsEnergyMeasure P Ω hΩb p (σs j))
    (M₀ : NNReal) (hM₀ : ⨆ j, (σs j).totalVariation Set.univ = (M₀ : ENNReal))
    (Ws : ℕ → SobolevSpace Ω p)
    (hWs : ∀ j, Ws j ∈ P.testSubmodule Ω p ∧
      SatisfiesEnergyEquation P Ω hΩb hΩL p (as j) (σs j) 0 (Ws j))
    (hTrunc : ∀ j (k : ℝ) (hk : 0 < k),
      ∃ w : ↥(P.testSubmodule Ω p), IsTruncationOf k hk (Ws j) w ∧
        ν * (∫ x in (Ω : Set (Fin n → ℝ)), ‖(w : SobolevSpace Ω p).grad x‖ ^ p) ≤ k * M₀) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let q := ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))
    ∃ C : ℝ, ∃ c : ℕ → ℝ, ∀ j (t : ℝ) (ht : 0 < t),
      ∃ H : (Fin n → ℝ) → Fin n → ℝ,
        MemSobolev Ω p Fact.out (fun x => trunc t ht ((Ws j).value x - c j)) H ∧
        (∫ x, len (H x) ^ p ∂μ) ≤ t * ((M₀ : ℝ) / ν) ∧
        eLpNorm (fun x => trunc t ht ((Ws j).value x - c j)) q μ ≤
          ENNReal.ofReal (max C 1) * eLpNorm (fun x => len (H x)) (ENNReal.ofReal p) μ := by
  dsimp only
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  obtain ⟨C, _, hSD, hSN⟩ := eq_sobolev Ω hΩb hΩc hΩL p hp hpn
  let D := fun j x => WithLp.ofLp ((Ws j).grad x)
  let q := ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))
  refine ⟨C, ?_⟩
  have hnorm (w : SobolevSpace Ω p) : eLpNorm (fun x => len (WithLp.ofLp (w.grad x)))
      (ENNReal.ofReal p) μ = eLpNorm w.grad (ENNReal.ofReal p) μ := by
    simp only [← norm_ofLp_eq_len]
    exact eLpNorm_norm (⇑w.grad) (Lp.aestronglyMeasurable w.grad)
  have hgrad (w : SobolevSpace Ω p) (t : ℝ)
      (hw : ν * (∫ x, ‖w.grad x‖ ^ p ∂μ) ≤ t * M₀) :
      (∫ x, len (WithLp.ofLp (w.grad x)) ^ p ∂μ) ≤ t * ((M₀ : ℝ) / ν) := by
    rw [← mul_div_assoc, le_div_iff₀ hν]
    simpa only [← norm_ofLp_eq_len, mul_comm] using hw
  have hjet (w : SobolevSpace Ω p) {f : (Fin n → ℝ) → ℝ} (hf : w.value =ᵐ[μ] f) :
      MemSobolev Ω p Fact.out f (fun x => WithLp.ofLp (w.grad x)) := by
    have hw := memSobolev_of_sobolevSpace w
    exact ⟨hw.1.ae_eq hf, hw.2.1, hasWeakGradient_congr_ae hw.2.2 hf (EventuallyEq.refl _ _)⟩
  cases P with
  | dirichlet =>
    refine ⟨fun _ => 0, fun j t ht => ?_⟩
    obtain ⟨w, hw, hwE⟩ := hTrunc j t ht
    let z : SobolevSpace Ω p := w
    have hv : z.value =ᵐ[μ] (fun x => trunc t ht ((Ws j).value x - 0)) := by
      simpa only [sub_zero] using hw.1
    refine ⟨_, hjet z hv, hgrad z t hwE, ?_⟩
    rw [hnorm]
    exact (hSD z w.property _ hv.symm).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  | neumann =>
    choose c hc using fun j => exists_median μ (Lp.stronglyMeasurable (Ws j).value).measurable
    choose Z hZv hZg using fun j => exists_sobolev_of_memSobolev_fact
      (memSobolev_const Ω hΩb (r := p) Fact.out (c j))
    let U := fun j => Ws j - Z j
    have hUv (j : ℕ) : (U j).value =ᵐ[μ] (fun x => (Ws j).value x - c j) := by
      change ⇑((Ws j).value - (Z j).value) =ᵐ[μ] _
      filter_upwards [Lp.coeFn_sub (Ws j).value (Z j).value, hZv j] with x hx hzx
      rw [hx, Pi.sub_apply, hzx]
    have hUg (j : ℕ) : (fun x => WithLp.ofLp ((U j).grad x)) =ᵐ[μ] D j := by
      change (fun x => WithLp.ofLp (((Ws j).grad - (Z j).grad) x)) =ᵐ[μ] _
      filter_upwards [Lp.coeFn_sub (Ws j).grad (Z j).grad, hZg j] with x hx hzx
      change WithLp.ofLp (((Ws j).grad - (Z j).grad) x) = _
      rw [hx, Pi.sub_apply, WithLp.ofLp_sub, hzx, sub_zero]
    have hUs (j : ℕ) : U j ∈ Problem.neumann.testSubmodule Ω p ∧
        SatisfiesEnergyEquation Problem.neumann Ω hΩb hΩL p (as j) (σs j) 0 (U j) := by
      obtain ⟨L, hL, hLs⟩ := (hWs j).2
      refine ⟨Submodule.mem_top, L, hL, fun v => ?_⟩
      have hAE : (fun x => dot (as j x (WithLp.ofLp ((U j).grad x)))
          (WithLp.ofLp ((v : SobolevSpace Ω p).grad x))) =ᵐ[μ]
          (fun x => dot (as j x (D j x)) (WithLp.ofLp ((v : SobolevSpace Ω p).grad x))) :=
        (hUg j).mono (fun x hx => congrArg
          (fun z => dot (as j x z) (WithLp.ofLp ((v : SobolevSpace Ω p).grad x))) hx)
      exact ⟨(hLs v).1.congr hAE.symm, (integral_congr_ae hAE).trans (hLs v).2⟩
    have hStep := lem_zero_limits.step1 Problem.neumann Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ
      as has hsg hs0 σs hσs M₀ hM₀ U hUs
    refine ⟨c, fun j t ht => ?_⟩
    obtain ⟨z, hzt, -, hE, -⟩ := hStep j t ht
    let w : SobolevSpace Ω p := z
    let f := fun x => trunc t ht ((Ws j).value x - c j)
    have hf : w.value =ᵐ[μ] f :=
      hzt.1.trans ((hUv j).fun_comp (trunc t ht))
    have hfp : μ {x | 0 < f x} ≤ volume (Ω : Set (Fin n → ℝ)) / 2 := by
      refine (measure_mono (t := {x | c j < (Ws j).value x}) fun x hx => ?_).trans (by
        simpa [μ] using (hc j).1)
      simp only [Set.mem_ofPred_eq, f, trunc] at hx
      have ht' : 0 < (Ws j).value x - c j := by
        have := lt_max_iff.1 hx
        rcases this with h | h
        · linarith
        · exact h.trans_le (min_le_left _ _)
      exact sub_pos.1 ht'
    have hfm : μ {x | f x < 0} ≤ volume (Ω : Set (Fin n → ℝ)) / 2 := by
      refine (measure_mono (t := {x | (Ws j).value x < c j}) fun x hx => ?_).trans (by
        simpa [μ] using (hc j).2)
      simp only [Set.mem_ofPred_eq, f, trunc] at hx
      rcases min_lt_iff.1 (lt_of_le_of_lt (le_max_right _ _) hx) with h | h
      · exact sub_neg.1 h
      · linarith
    refine ⟨_, hjet w hf, hgrad w t hE, ?_⟩
    rw [hnorm]
    exact (hSN w _ hf.symm hfp hfm).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)

/-- `lem:zero-limits#step2`.
The solutions are bounded at every subcritical exponent. One subsequence converges in
`L¹` and almost everywhere, and all its fixed-height truncations converge weakly. -/
theorem lem_zero_limits.step2 (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (as : ℕ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (has : ∀ j, IsCaratheodory Ω (as j))
    (hsg : ∀ j, SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ (as j))
    (hs0 : ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), as j x 0 = 0)
    (σs : ℕ → SignedMeasure ↥(P.carrier Ω))
    (hσs : ∀ j, IsEnergyMeasure P Ω hΩb p (σs j))
    (M₀ : NNReal) (hM₀ : ⨆ j, (σs j).totalVariation Set.univ = (M₀ : ENNReal))
    (Ws : ℕ → SobolevSpace Ω p)
    (hWs : ∀ j, Ws j ∈ P.testSubmodule Ω p ∧
      SatisfiesEnergyEquation P Ω hΩb hΩL p (as j) (σs j) 0 (Ws j))
    (hWmean : match P with
      | .dirichlet => True
      | .neumann => ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (Ws j).value x = 0)
    (hTrunc : ∀ j (k : ℝ) (hk : 0 < k),
      ∃ w : ↥(P.testSubmodule Ω p), IsTruncationOf k hk (Ws j) w ∧
        ν * (∫ x in (Ω : Set (Fin n → ℝ)), ‖(w : SobolevSpace Ω p).grad x‖ ^ p) ≤ k * M₀) :
    let μ := volume.restrict (Ω : Set (Fin n → ℝ))
    let S := (n : ℝ) * (p - 1) / ((n : ℝ) - 1)
    (∀ (s : ℝ) (hs : 1 ≤ s), s < S →
      ∃ C : NNReal, ∀ j,
        MemSobolev Ω s hs (Ws j).value (fun x => WithLp.ofLp ((Ws j).grad x)) ∧
        eLpNorm (Ws j).value (ENNReal.ofReal s) μ +
          eLpNorm (fun x => WithLp.ofLp ((Ws j).grad x)) (ENNReal.ofReal s) μ ≤ (C : ENNReal)) ∧
    ∃ φs : ℕ → ℕ, StrictMono φs ∧
      ∃ (W : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → Fin n → ℝ),
        (∀ (s : ℝ) (hs : 1 ≤ s), s < S → MemSobolev Ω s hs W G) ∧
        Tendsto (fun j => eLpNorm (fun x => (Ws (φs j)).value x - W x) 1 μ) atTop (𝓝 0) ∧
        (∀ᵐ x ∂μ, Tendsto (fun j => (Ws (φs j)).value x) atTop (𝓝 (W x))) ∧
        ∀ (k : ℝ) (hk : 0 < k) (v : ℕ → ↥(P.testSubmodule Ω p)),
          (∀ j, IsTruncationOf k hk (Ws (φs j)) (v j)) →
          ∃ w : ↥(P.testSubmodule Ω p),
            (w : SobolevSpace Ω p).value =ᵐ[μ] (fun x => trunc k hk (W x)) ∧
            ∀ ℓ : StrongDual ℝ (SobolevSpace Ω p),
              Tendsto (fun j => ℓ (v j : SobolevSpace Ω p)) atTop (𝓝 (ℓ (w : SobolevSpace Ω p)))
                  := by
  dsimp only
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let S := sStar n p hp hpn
  have hS₁ : 1 < S := by
    have := (sStar_spec n p hp hpn).1
    linarith
  have hSp : S < p := (sStar_spec n p hp hpn).2
  have h1p : 1 < p := by linarith
  have hn : 2 ≤ n := by exact_mod_cast (hp.trans hpn).le
  let D := fun j x => WithLp.ofLp ((Ws j).grad x)
  obtain ⟨C, c, hct⟩ := centered_truncation_bounds P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ
    as has hsg hs0 σs hσs M₀ hM₀ Ws hWs hTrunc
  obtain ⟨_, _, K, _, hweak⟩ := lem_weak n p hp hpn (max C 1) (le_max_right _ _)
  have hmom (j : ℕ) := (hweak Ω hΩb (Ws j).value (D j)
    (by
      have h := memSobolev_of_sobolevSpace (Ws j)
      have hle : ENNReal.ofReal 1 ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal h1p.le
      exact ⟨h.1.mono_exponent hle, h.2.1.mono_exponent hle, h.2.2⟩)
    (c j) ((M₀ : ℝ) / ν) (by positivity) (hct j)).2
  let V := (volume (Ω : Set (Fin n → ℝ))).toReal
  have hV : 0 < V := ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩc.nonempty).ne'
    hΩb.measure_lt_top.ne
  have hb (s : ℝ) (hs : 1 ≤ s) (hsS : s < S) :
      ∃ B : ℝ, ∀ j, eLpNorm (Ws j).grad (ENNReal.ofReal s) μ ≤ ENNReal.ofReal B := by
    have hs0 : 0 < s := by linarith
    refine ⟨V ^ (1 / s) * (K s * V ^ (-(1 / S)) * ((M₀ : ℝ) / ν) ^ (1 / (p - 1))), ?_⟩
    intro j
    have hg : MemLp (Ws j).grad (ENNReal.ofReal s) μ :=
      (Lp.memLp _).mono_exponent (ENNReal.ofReal_le_ofReal (hsS.trans hSp).le)
    have hmoment := (hmom j s hs hsS).2
    have hprim (x : Fin n → ℝ) : ‖(Ws j).grad x‖ = len (D j x) := norm_ofLp_eq_len _
    have hI : (∫ x, ‖(Ws j).grad x‖ ^ s ∂μ) = V * ⨍ x in (Ω : Set (Fin n → ℝ)), len (D j x) ^ s
        := by
      simpa only [hprim, smul_eq_mul, measureReal_def, V, μ] using
        (measure_smul_setAverage (fun x => len (D j x) ^ s) hΩb.measure_lt_top.ne).symm
    rw [← ofReal_lpNorm hg, lpNorm_eq_integral_norm_rpow_toReal
      (ENNReal.ofReal_pos.2 hs0).ne' ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal hs0.le, hI, Real.mul_rpow hV.le]
    · apply ENNReal.ofReal_le_ofReal
      simpa only [one_div] using
        mul_le_mul_of_nonneg_left hmoment (show 0 ≤ V ^ s⁻¹ from by positivity)
    · exact average_nonneg (fun _ => Real.rpow_nonneg (len_nonneg _) _)
  have hclasses (s : ℝ) (hs : 1 ≤ s) (hsS : s < S) :
      let : Fact (1 ≤ s) := ⟨hs⟩
      ∃ z : ℕ → SobolevSpace Ω s, ∃ B : ℝ,
        (∀ j, (z j).value =ᵐ[μ] (Ws j).value ∧ (z j).grad =ᵐ[μ] (Ws j).grad) ∧
        (∀ j, ‖z j‖ ≤ B) ∧
        (∀ j, eLpNorm (Ws j).value (ENNReal.ofReal s) μ +
          eLpNorm (D j) (ENNReal.ofReal s) μ ≤ ENNReal.ofReal B) := by
    let : Fact (1 ≤ s) := ⟨hs⟩
    obtain ⟨B, hB⟩ := hb s hs hsS
    obtain ⟨A, hA, hP⟩ := eq_poincare Ω hΩb hΩc hΩL s
    have hsle := (hsS.trans hSp).le
    have hgraph : ∀ j, ∃ z : SobolevSpace Ω s, z.value =ᵐ[μ] (Ws j).value ∧
        z.grad =ᵐ[μ] (Ws j).grad ∧
        eLpNorm z.value (ENNReal.ofReal s) μ ≤
          ENNReal.ofReal A * eLpNorm z.grad (ENNReal.ofReal s) μ := by
      intro j
      cases P with
      | dirichlet =>
        obtain ⟨z, hz, hzv, hzg⟩ := DMOP.DE1_zeroTrace_lower hΩb hsle (Ws j) (hWs j).1
        exact ⟨z, hzv, hzg, (hP p hp hpn hsle).1 z hz⟩
      | neumann =>
        obtain ⟨z, hzv, hzg⟩ := DT3_lower hΩb hsle (Ws j)
        refine ⟨z, hzv, hzg, (hP p hp hpn hsle).2 z ?_⟩
        exact (integral_congr_ae hzv).trans (hWmean j)
    choose z hzv hzg hzP using hgraph
    let B' := max (A * max B 0) (max B 0)
    have hB' : 0 ≤ B' := le_max_right B 0 |>.trans (le_max_right _ _)
    have hzm (j : ℕ) : eLpNorm (z j).grad (ENNReal.ofReal s) μ ≤ ENNReal.ofReal (max B 0) :=
      (eLpNorm_congr_ae (hzg j)).trans_le ((hB j).trans (ENNReal.ofReal_le_ofReal (le_max_left _
          _)))
    have hzVm (j : ℕ) : eLpNorm (z j).value (ENNReal.ofReal s) μ ≤ ENNReal.ofReal (A * max B 0)
        := by
      rw [ENNReal.ofReal_mul (by linarith : 0 ≤ A)]
      exact (hzP j).trans (mul_le_mul' le_rfl (hzm j))
    refine ⟨z, 2 * B', fun j => ⟨hzv j, hzg j⟩, fun j => ?_, fun j => ?_⟩
    · have h := sobolev_norm_bound B' (z j)
        ((hzVm j).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
        ((hzm j).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
      rwa [max_eq_left hB'] at h
    · rw [← eLpNorm_congr_ae (hzv j), two_mul, ENNReal.ofReal_add hB' hB']
      refine add_le_add ((hzVm j).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) ?_
      calc eLpNorm (D j) (ENNReal.ofReal s) μ ≤ eLpNorm (Ws j).grad (ENNReal.ofReal s) μ := by
            refine eLpNorm_mono ((memSobolev_of_sobolevSpace (Ws j)).2.1.aestronglyMeasurable)
                fun x => ?_
            exact (norm_le_len (D j x)).trans_eq (norm_ofLp_eq_len _).symm
        _ ≤ ENNReal.ofReal B' :=
          (hB j).trans (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _)))
  refine ⟨fun s hs hsS => ?_, ?_⟩
  · obtain ⟨_, B, _, _, hB⟩ := hclasses s hs hsS
    refine ⟨⟨max B 0, le_max_right _ _⟩, fun j => ⟨?_, ?_⟩⟩
    · have h := memSobolev_of_sobolevSpace (Ws j)
      have hle := ENNReal.ofReal_le_ofReal (show s ≤ p from (hsS.trans hSp).le)
      exact ⟨h.1.mono_exponent hle, h.2.1.mono_exponent hle, h.2.2⟩
    · exact (hB j).trans ((ENNReal.ofReal_le_ofReal (le_max_left B 0)).trans
        (ENNReal.ofReal_coe_nnreal (p := (⟨max B 0, le_max_right _ _⟩ : NNReal))).le)
  let : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  obtain ⟨z, B, hz, hB, -⟩ := hclasses 1 le_rfl hS₁
  obtain ⟨φs, W, hφs, _, hWae', hW'⟩ := exists_subseq_ae_all_subcritical hn Ω hΩb hΩL 1
    (by linarith) z ⟨B, hB⟩
  have hq : 1 < (n : ℝ) * 1 / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨_, hWi, hWlim⟩ := hW' 1 le_rfl (by simpa using hq)
  have hWi : Integrable W μ := memLp_one_iff_integrable.1 (by simpa using hWi)
  have hWae : ∀ᵐ x ∂μ, Tendsto (fun j => (Ws (φs j)).value x) atTop (𝓝 (W x)) := by
    filter_upwards [hWae', ae_all_iff.2 fun j => (hz (φs j)).1] with x hx hz
    exact hx.congr fun j => hz j
  have hW₁ : Tendsto (fun j => eLpNorm (fun x => (Ws (φs j)).value x - W x) 1 μ) atTop (𝓝 0) := by
    refine (by simpa only [ENNReal.ofReal_one] using hWlim :
      Tendsto (fun j => eLpNorm (⇑(z (φs j)).value - W) 1 μ) atTop (𝓝 0)).congr fun j => ?_
    exact eLpNorm_congr_ae (((hz (φs j)).1).sub (EventuallyEq.refl _ _))
  have hjet (s : ℝ) (hs : 1 < s) (hsS : s < S) :
      ∃ G : (Fin n → ℝ) → Fin n → ℝ, MemSobolev Ω s hs.le W G := by
    let : Fact (1 ≤ s) := ⟨hs.le⟩
    obtain ⟨zs, D₁, hzs, hzD, -⟩ := hclasses s hs.le hsS
    obtain ⟨w, ks, hks, hweak⟩ :=
      exists_weakly_convergent_subseq (reflexive_w1p Ω s hs) (fun j => zs (φs j)) ⟨D₁, fun j =>
          hzD _⟩
    have hlim : Tendsto (fun j => eLpNorm (fun x => (zs (φs (ks j))).value x - W x) 1 μ)
        atTop (𝓝 0) := by
      refine (hW₁.comp hks.tendsto_atTop).congr fun j => ?_
      exact (eLpNorm_congr_ae (((hzs (φs (ks j))).1).sub (EventuallyEq.refl _ _))).symm
    have hval := weak_value_of_L1 hs _ w hweak hWi hlim
    have hw := memSobolev_of_sobolevSpace w
    exact ⟨_, hw.1.ae_eq hval, hw.2.1, hasWeakGradient_congr_ae hw.2.2 hval (EventuallyEq.refl _ _)⟩
  obtain ⟨s₀, hs₀, hs₀S⟩ := exists_between hS₁
  obtain ⟨G, hG⟩ := hjet s₀ hs₀ hs₀S
  have hG₁ : MemSobolev Ω 1 le_rfl W G := by
    have hle := ENNReal.ofReal_le_ofReal hs₀.le
    exact ⟨hG.1.mono_exponent hle, hG.2.1.mono_exponent hle, hG.2.2⟩
  refine ⟨φs, hφs, W, G, fun s hs hsS => ?_, hW₁, hWae, fun k hk v hv => ?_⟩
  · rcases hs.eq_or_lt with rfl | hs
    · exact hG₁
    · obtain ⟨H, hH⟩ := hjet s hs hsS
      have hEq : H =ᵐ[μ] G := by
        refine weakGradient_ae_eq_of_memLpLoc (f := W) (r := s) (r' := s₀)
          (hr := hs.le) (hr' := hs₀.le) ?_ ?_
        · exact ⟨fun _ _ hV => hH.1.mono_measure (Measure.restrict_mono (subset_closure.trans
            hV) le_rfl),
            fun _ _ hV => hH.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV)
                le_rfl), hH.2.2⟩
        · exact ⟨fun _ _ hV => hG.1.mono_measure (Measure.restrict_mono (subset_closure.trans
            hV) le_rfl),
            fun _ _ hV => hG.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV)
                le_rfl), hG.2.2⟩
      exact ⟨hH.1, hH.2.1.ae_eq hEq, hG.2.2⟩
  · refine weak_fixed_truncations P h1p ν hν M₀ (fun j => Ws (φs j)) hWi hW₁ k hk v hv fun j => ?_
    obtain ⟨zj, hzj, hEj⟩ := hTrunc (φs j) k hk
    have e := (exists_truncation k hk (Ws (φs j))).unique (hv j) hzj
    rw [e]
    exact hEj

end PLaplace.Paper

end
