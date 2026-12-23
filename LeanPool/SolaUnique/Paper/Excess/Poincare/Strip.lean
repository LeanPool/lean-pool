/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.A0.BoundaryStrip
public import LeanPool.SolaUnique.Paper.Excess.Poincare.ZeroSet
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls
public import LeanPool.SolaUnique.Library.Common.Sobolev.DomainRestriction
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Order.Preorder.PairwiseChain

/-! # Poincare: Strip -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace PLaplace.Paper

private theorem mem_boundaryStrip_iff {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    {s : ℝ} (hs : 0 < s) {x : Fin n → ℝ} :
    x ∈ boundaryStrip Ω s hs ↔ x ∈ (Ω : Set (Fin n → ℝ)) ∧
      ∃ z ∈ frontier (Ω : Set (Fin n → ℝ)), x ∈ (euclidBall z s : Set (Fin n → ℝ)) := by
  simp only [boundaryStrip, Set.mem_ofPred_eq, boundaryDist, iInf_lt_iff,
    ENNReal.ofReal_lt_ofReal_iff hs, mem_euclidBall_iff, exists_prop]

private theorem isOpen_boundaryStrip {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    {s : ℝ} (hs : 0 < s) : IsOpen (boundaryStrip Ω s hs) := by
  have h : boundaryStrip Ω s hs =
      (Ω : Set (Fin n → ℝ)) ∩ ⋃ z ∈ frontier (Ω : Set (Fin n → ℝ)),
        (euclidBall z s : Set (Fin n → ℝ)) := by
    ext x
    simp [mem_boundaryStrip_iff Ω hs]
  rw [h]
  exact Ω.isOpen.inter (isOpen_iUnion fun z => isOpen_iUnion fun _ => (euclidBall z s).isOpen)

private theorem ball_inter_subset_strip {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    {s : ℝ} (hs : 0 < s) {x : Fin n → ℝ} (hx : x ∈ boundaryStrip Ω s hs) :
    (euclidBall x (2 * s) : Set (Fin n → ℝ)) ∩ Ω ⊆ boundaryStrip Ω (3 * s) (by positivity) := by
  obtain ⟨_, z, hz, hxz⟩ := (mem_boundaryStrip_iff Ω hs).1 hx
  intro y hy
  exact (mem_boundaryStrip_iff Ω (by positivity)).2
    ⟨hy.2, z, hz, euclidBall_sub hxz (by linarith) hy.1⟩

private theorem finite_separated_cover {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : Bornology.IsBounded S) {s : ℝ} (hs : 0 < s) :
    ∃ F : Finset (Fin n → ℝ), (↑F : Set (Fin n → ℝ)) ⊆ S ∧
      (↑F : Set (Fin n → ℝ)).Pairwise (fun a b => s ≤ len (a - b)) ∧
      S ⊆ ⋃ x ∈ F, (euclidBall x s : Set (Fin n → ℝ)) := by
  classical
  let 𝒮 := {T : Set (Fin n → ℝ) | T ⊆ S ∧ T.Pairwise (fun a b => s ≤ len (a - b))}
  obtain ⟨T, hT⟩ := zorn_subset 𝒮 (fun c hc hchain =>
    ⟨⋃₀ c, ⟨Set.sUnion_subset fun t ht => (hc ht).1,
      hchain.pairwise_sUnion.2 fun t ht => (hc ht).2⟩, fun t ht => Set.subset_sUnion_of_mem ht⟩)
  have hSub : T ⊆ S := hT.prop.1
  have hSep : T.Pairwise (fun a b => s ≤ len (a - b)) := hT.prop.2
  -- A ball of this radius can contain at most one separated center.
  obtain ⟨D, _, hDf, hD⟩ := exists_finite_cover_balls_of_isCompact_closure hS.isCompact_closure
    (show 0 < s / (2 * (n + 1)) by positivity)
  have hPick (x : T) : ∃ c : D, x.val ∈ Metric.ball c.val (s / (2 * (n + 1))) := by
    obtain ⟨z, hz⟩ := Set.mem_iUnion.1 (hD (hSub x.property))
    obtain ⟨hzD, hxz⟩ := Set.mem_iUnion.1 hz
    exact ⟨⟨z, hzD⟩, hxz⟩
  choose c hc using hPick
  have hcInj : Function.Injective c := by
    intro x y heq
    apply Subtype.ext
    by_contra hne
    have hxy := hSep x.property y.property hne
    have hx := Metric.mem_ball.1 (hc x)
    have hy := Metric.mem_ball.1 (hc y)
    rw [← heq] at hy
    have hdist : dist x.val y.val < s / (n + 1) := by
      have ht := dist_triangle x.val (c x).val y.val
      rw [dist_comm (c x).val y.val] at ht
      have hd : s / (2 * ((n : ℝ) + 1)) = (s / ((n : ℝ) + 1)) / 2 := by
        rw [div_div, mul_comm 2]
      rw [hd] at hx hy
      linarith
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hle : len (x.val - y.val) ≤ ((n : ℝ) + 1) * dist x.val y.val := by
      rw [dist_eq_norm]
      exact (len_le _).trans (by gcongr; linarith)
    have hlt : len (x.val - y.val) < s :=
      hle.trans_lt ((mul_lt_mul_of_pos_left hdist hn).trans_eq (mul_div_cancel₀ _ hn.ne'))
    exact (not_lt_of_ge hxy) hlt
  let : Finite D := hDf
  let : Finite T := Finite.of_injective c hcInj
  let F := T.toFinite.toFinset
  have hFT : (↑F : Set (Fin n → ℝ)) = T := Set.Finite.coe_toFinset _
  refine ⟨F, hFT.symm ▸ hSub, hFT.symm ▸ hSep, fun x hx => ?_⟩
  by_contra hmiss
  have hfar (y : Fin n → ℝ) (hy : y ∈ T) : s ≤ len (x - y) := by
    by_contra! hnear
    exact hmiss (Set.mem_iUnion.2 ⟨y, Set.mem_iUnion.2 ⟨by simpa [← hFT] using hy, hnear⟩⟩)
  have hxT : x ∉ T := by
    intro h
    simpa [sub_self, len_zero, not_le.mpr hs] using hfar x h
  have hInsert : insert x T ∈ 𝒮 := by
    refine ⟨Set.insert_subset hx hSub, ?_⟩
    exact hSep.insert fun y hy _ => ⟨hfar y hy, by rw [len_sub_comm]; exact hfar y hy⟩
  exact hxT (hT.le_of_ge hInsert (Set.subset_insert _ _) (Set.mem_insert _ _))

private theorem overlap_card {n : ℕ} (F : Finset (Fin n → ℝ)) {s : ℝ} (hs : 0 < s)
    (hsep : (↑F : Set (Fin n → ℝ)).Pairwise (fun a b => s ≤ len (a - b)))
    (y : Fin n → ℝ) :
    (by classical exact
      (F.filter fun x => y ∈ (euclidBall x (2 * s) : Set (Fin n → ℝ))).card ≤ 5 ^ n : Prop) := by
  classical
  let e : (Fin n → ℝ) ↪ EuclideanSpace ℝ (Fin n) :=
    ⟨fun x => s⁻¹ • (WithLp.toLp 2 x - WithLp.toLp 2 y), fun a b h => by
      apply WithLp.toLp_injective 2
      exact sub_left_inj.mp ((smul_right_injective _ (inv_ne_zero hs.ne')) h)⟩
  let F' := F.filter fun x => y ∈ (euclidBall x (2 * s) : Set (Fin n → ℝ))
  have hnorm (x : Fin n → ℝ) : ‖e x‖ = len (x - y) / s := by
    change ‖s⁻¹ • (WithLp.toLp 2 x - WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← WithLp.toLp_sub, norm_toLp_eq_len,
      div_eq_inv_mul]
  have hdiff (a b : Fin n → ℝ) : ‖e a - e b‖ = len (a - b) / s := by
    change ‖s⁻¹ • (WithLp.toLp 2 a - WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) -
      s⁻¹ • (WithLp.toLp 2 b - WithLp.toLp 2 y)‖ = _
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity),
      ← WithLp.toLp_sub, norm_toLp_eq_len, div_eq_inv_mul]
  -- Translate by the observation point and rescale to apply the packing bound.
  have hcard := Besicovitch.card_le_of_separated (F'.map e)
    (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hz
      have hyx := mem_euclidBall_iff.1 (Finset.mem_filter.1 hx).2
      rw [hnorm, div_le_iff₀ hs, len_sub_comm]
      exact hyx.le)
    (fun z hz w hw hzw => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hw
      rw [hdiff, one_le_div hs]
      exact hsep (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 (fun eab => hzw (congrArg
          e eab)))
  simpa only [Finset.card_map, finrank_euclideanSpace_fin] using hcard

private theorem restrict_whole_sobolev {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    (v : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
    (B : TopologicalSpace.Opens (Fin n → ℝ)) :
    ∃ w : SobolevSpace B p,
      ⇑w.value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑v.value ∧
      ⇑w.grad =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑v.grad := by
  have hv := memSobolev_of_sobolevSpace v
  have hμ : volume.restrict (B : Set (Fin n → ℝ)) ≤
      volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
    Measure.restrict_mono (by simp) le_rfl
  obtain ⟨w, hw, hg⟩ := exists_sobolev_of_memSobolev_fact (D := B)
    ⟨hv.1.mono_measure hμ, hv.2.1.mono_measure hμ,
      hasWeakGradient_restrict (by simp) hv.2.2 EventuallyEq.rfl
        (Eventually.of_forall fun _ _ => rfl)⟩
  exact ⟨w, hw, hg.mono fun _ hx => WithLp.ofLp_injective _ hx⟩

private theorem setIntegral_norm_rpow_zeroExtension {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {S T : Set α} (hS : MeasurableSet S)
    (hT : MeasurableSet T) {f g : α → E} (hfg : f =ᵐ[μ] S.indicator g)
    {p : ℝ} (hp : 0 < p) :
    (∫ x in T, ‖f x‖ ^ p ∂μ) = ∫ x in T, ‖g x‖ ^ p ∂(μ.restrict S) := by
  have he : (fun x => ‖f x‖ ^ p) =ᵐ[μ.restrict T] S.indicator (fun x => ‖g x‖ ^ p) := by
    filter_upwards [ae_mono Measure.restrict_le_self hfg] with x hx
    by_cases h : x ∈ S
    · simp [hx, h]
    · simp [hx, h, Real.zero_rpow hp.ne']
  rw [integral_congr_ae he, setIntegral_indicator hS, Measure.restrict_restrict hT]

private theorem zeroExtension_ball_estimate {n : ℕ} {p c C s : ℝ} [Fact (1 ≤ p)]
    (hp : 0 < p) (hc : 0 < c) (hC : 0 < C) (hs : 0 < s)
    (hPC : ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
      ∀ (w : SobolevSpace (euclidBall x r) p) (Z : Set (Fin n → ℝ)), MeasurableSet Z →
        Z ⊆ (euclidBall x r : Set (Fin n → ℝ)) → 0 < volume Z →
        (∀ᵐ y ∂volume.restrict Z, w.value y = 0) →
        ∫ y in (euclidBall x r : Set (Fin n → ℝ)), |w.value y| ^ p ≤
          c * (volume.real (euclidBall x r : Set (Fin n → ℝ)) / volume.real Z) * r ^ p *
            ∫ y in (euclidBall x r : Set (Fin n → ℝ)), ‖w.grad y‖ ^ p)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hDensity : ∀ z ∈ frontier (Ω : Set (Fin n → ℝ)), ENNReal.ofReal (C⁻¹ * s ^ n) ≤
      volume ((euclidBall z s : Set (Fin n → ℝ)) \ closure (Ω : Set (Fin n → ℝ))))
    (v : SobolevSpace Ω p)
    (V : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
    (hV : ⇑V.value =ᵐ[volume] (Ω : Set (Fin n → ℝ)).indicator ⇑v.value)
    (hG : ⇑V.grad =ᵐ[volume] (Ω : Set (Fin n → ℝ)).indicator ⇑v.grad)
    {x : Fin n → ℝ} (hx : x ∈ boundaryStrip Ω s hs) :
    (∫ y in (euclidBall x (2 * s) : Set (Fin n → ℝ)), |v.value y| ^ p
      ∂(volume.restrict (Ω : Set (Fin n → ℝ)))) ≤
      (c * (C * 4 ^ n) * 2 ^ p) * s ^ p *
        ∫ y in (euclidBall x (2 * s) : Set (Fin n → ℝ)), ‖v.grad y‖ ^ p
          ∂(volume.restrict (Ω : Set (Fin n → ℝ))) := by
  let B := euclidBall x (2 * s)
  let Z := (B : Set (Fin n → ℝ)) \ closure (Ω : Set (Fin n → ℝ))
  have hB : MeasurableSet (B : Set (Fin n → ℝ)) := B.isOpen.measurableSet
  have hZ : MeasurableSet Z := hB.diff isClosed_closure.measurableSet
  have hZB : Z ⊆ B := Set.sdiff_subset
  have hfin : volume Z ≠ ⊤ := (lt_of_le_of_lt (measure_mono hZB)
    (volume_euclidBall_lt_top x (by positivity))).ne
  obtain ⟨_, z, hz, hxz⟩ := (mem_boundaryStrip_iff Ω hs).1 hx
  have hsub : (euclidBall z s : Set (Fin n → ℝ)) \ closure (Ω : Set (Fin n → ℝ)) ⊆ Z := by
    apply Set.sdiff_subset_sdiff_left
    apply euclidBall_sub (z := z) (a := s)
    · rwa [mem_euclidBall_iff, len_sub_comm, ← mem_euclidBall_iff]
    · ring_nf
      exact le_rfl
  have hlo := (hDensity z hz).trans (measure_mono hsub)
  have hzlo : C⁻¹ * s ^ n ≤ volume.real Z := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hlo
  have hzpos : 0 < volume.real Z := lt_of_lt_of_le (by positivity) hzlo
  have hzvol : 0 < volume Z := by
    exact pos_of_ne_zero (fun e => by simp [measureReal_def, e] at hzpos)
  have hratio : volume.real (B : Set (Fin n → ℝ)) / volume.real Z ≤ C * 4 ^ n := by
    rw [div_le_iff₀ hzpos]
    calc volume.real (B : Set (Fin n → ℝ)) ≤ (2 * (2 * s)) ^ n :=
          real_volume_euclidBall_le x (by positivity)
      _ = (C * 4 ^ n) * (C⁻¹ * s ^ n) := by
        rw [show 2 * (2 * s) = 4 * s by ring, mul_pow]
        field_simp
      _ ≤ (C * 4 ^ n) * volume.real Z := mul_le_mul_of_nonneg_left hzlo (by positivity)
  obtain ⟨w, hw, hgw⟩ := restrict_whole_sobolev V B
  have hwzero : ∀ᵐ y ∂volume.restrict Z, w.value y = 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono hZB le_rfl) hw,
      ae_mono Measure.restrict_le_self hV, ae_restrict_mem hZ] with y hyW hyV hy
    rw [hyW, hyV, Set.indicator_of_notMem (fun hyΩ => hy.2 (subset_closure hyΩ))]
  have hvEq : (∫ y in (B : Set (Fin n → ℝ)), |w.value y| ^ p) =
      ∫ y in (B : Set (Fin n → ℝ)), |v.value y| ^ p ∂(volume.restrict (Ω : Set (Fin n → ℝ))) := by
    calc
      (∫ y in (B : Set (Fin n → ℝ)), |w.value y| ^ p) =
          ∫ y in (B : Set (Fin n → ℝ)), |V.value y| ^ p := by
          apply integral_congr_ae
          filter_upwards [hw] with y hy
          rw [hy]
      _ = _ := by
        simpa only [Real.norm_eq_abs] using
          setIntegral_norm_rpow_zeroExtension Ω.isOpen.measurableSet hB hV hp
  have hgEq : (∫ y in (B : Set (Fin n → ℝ)), ‖w.grad y‖ ^ p) =
      ∫ y in (B : Set (Fin n → ℝ)), ‖v.grad y‖ ^ p ∂(volume.restrict (Ω : Set (Fin n → ℝ))) := by
    calc
      (∫ y in (B : Set (Fin n → ℝ)), ‖w.grad y‖ ^ p) =
          ∫ y in (B : Set (Fin n → ℝ)), ‖V.grad y‖ ^ p := by
          apply integral_congr_ae
          filter_upwards [hgw] with y hy
          rw [hy]
      _ = _ := setIntegral_norm_rpow_zeroExtension Ω.isOpen.measurableSet hB hG hp
  have hlocal := hPC x (2 * s) (by positivity) w Z hZ hZB hzvol hwzero
  change (∫ y in (B : Set (Fin n → ℝ)), |w.value y| ^ p) ≤
    c * (volume.real (B : Set (Fin n → ℝ)) / volume.real Z) * (2 * s) ^ p *
      ∫ y in (B : Set (Fin n → ℝ)), ‖w.grad y‖ ^ p at hlocal
  rw [hvEq, hgEq, Real.mul_rpow (by norm_num) hs.le, ← mul_assoc] at hlocal
  exact hlocal.trans (by gcongr)

private theorem sum_setIntegral_eq_integral_sum_indicators {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (F : Finset ι) (B : ι → Set α) (hB : ∀ i ∈ F, MeasurableSet (B i))
    {f : α → ℝ} (hf : Integrable f μ) :
    (∑ i ∈ F, ∫ x in B i, f x ∂μ) = ∫ x, ∑ i ∈ F, (B i).indicator f x ∂μ := by
  rw [integral_finsetSum _ (fun i hi => hf.indicator (hB i hi))]
  exact Finset.sum_congr rfl fun i hi => (integral_indicator (hB i hi)).symm

private theorem sum_indicators_eq_card_mul {α ι : Type*} (F : Finset ι) (B : ι → Set α)
    (f : α → ℝ) (x : α) :
    (by classical exact
      (∑ i ∈ F, (B i).indicator f x) = ((F.filter fun i => x ∈ B i).card : ℝ) * f x : Prop) := by
  classical
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => Set.indicator_apply _ _ _

/-- `lem:poincare#strip`. The radius from the uniform exterior density
estimate works for the strip inequality, with a possibly larger constant. -/
theorem lem_poincare.strip {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {C sΓ : ℝ} (hC : 1 ≤ C) (_hsΓ : 0 < sΓ) (_hsΓ₁ : sΓ ≤ 1)
    (hDensity : ∀ s : ℝ, 0 < s → s ≤ sΓ → ∀ x ∈ frontier (Ω : Set (Fin n → ℝ)),
      ENNReal.ofReal (C⁻¹ * s ^ n) ≤
        volume ((euclidBall x s : Set (Fin n → ℝ)) \ closure (Ω : Set (Fin n → ℝ)))) :
    ∃ CΓ : ℝ, 1 ≤ CΓ ∧ ∀ (s : ℝ) (hs : 0 < s), s ≤ sΓ →
      ∀ v ∈ zeroTraceSubspace Ω p,
        ∫ x in boundaryStrip Ω s hs, |v.value x| ^ p ≤
          CΓ * s ^ p * ∫ x in boundaryStrip Ω (3 * s) (by positivity), ‖v.grad x‖ ^ p := by
  classical
  obtain ⟨c, hc, hPC⟩ := lem_poincare.zero_set p hp hpn
  let K : ℝ := c * (C * 4 ^ n) * 2 ^ p
  have hCpos : 0 < C := by linarith
  have hK : 0 ≤ K := by positivity
  have hp0 : 0 < p := by linarith
  refine ⟨max 1 (K * 5 ^ n), le_max_left .., fun s hs hss v hv => ?_⟩
  let Γ := boundaryStrip Ω s hs
  let Γ' := boundaryStrip Ω (3 * s) (by positivity)
  let Ωs : Set (Fin n → ℝ) := Ω
  let μ := volume.restrict Ωs
  let f (x : Fin n → ℝ) := |v.value x| ^ p
  let g (x : Fin n → ℝ) := ‖v.grad x‖ ^ p
  have hΓ : MeasurableSet Γ := (isOpen_boundaryStrip Ω hs).measurableSet
  have hΓ' : MeasurableSet Γ' := (isOpen_boundaryStrip Ω (by positivity)).measurableSet
  have hΓsub : Γ ⊆ Ωs := fun _ hx => hx.1
  have hΓ'sub : Γ' ⊆ Ωs := fun _ hx => hx.1
  have hfp : Integrable f μ := by
    simpa only [f, Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      (Lp.memLp v.value).integrable_norm_rpow
        (ne_of_gt (ENNReal.ofReal_pos.2 hp0)) ENNReal.ofReal_ne_top
  have hgp : Integrable g μ := by
    simpa only [g, ENNReal.toReal_ofReal hp0.le] using
      (Lp.memLp v.grad).integrable_norm_rpow
        (ne_of_gt (ENNReal.ofReal_pos.2 hp0)) ENNReal.ofReal_ne_top
  obtain ⟨F, hFΓ, hSep, hCover⟩ := finite_separated_cover (hΩb.subset hΓsub) hs
  let B (i : Fin n → ℝ) := (euclidBall i s : Set (Fin n → ℝ))
  let B' (i : Fin n → ℝ) := (euclidBall i (2 * s) : Set (Fin n → ℝ))
  have hB (i : Fin n → ℝ) : MeasurableSet (B i) := (euclidBall _ _).isOpen.measurableSet
  have hB' (i : Fin n → ℝ) : MeasurableSet (B' i) := (euclidBall _ _).isOpen.measurableSet
  -- The small balls cover the strip and the doubled balls have bounded multiplicity.
  have hsumF : (∫ x in Γ, f x ∂μ) ≤ ∑ i ∈ F, ∫ x in B i, f x ∂μ := by
    rw [← integral_indicator hΓ, sum_setIntegral_eq_integral_sum_indicators F B
      (fun i _ => hB i) hfp]
    apply integral_mono (hfp.indicator hΓ) (integrable_finsetSum _ fun i _ => hfp.indicator (hB i))
    intro x
    by_cases hx : x ∈ Γ
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hCover hx)
      obtain ⟨hiF, hxi⟩ := Set.mem_iUnion.1 hi
      rw [Set.indicator_of_mem hx, ← Set.indicator_of_mem hxi (f := f)]
      exact Finset.single_le_sum (f := fun j => (B j).indicator f x)
        (fun _ _ => Set.indicator_nonneg (fun _ _ => by positivity) _) hiF
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _
  have hsumG : (∑ i ∈ F, ∫ x in B' i, g x ∂μ) ≤ (5 : ℝ) ^ n * ∫ x in Γ', g x ∂μ := by
    rw [sum_setIntegral_eq_integral_sum_indicators F B' (fun i _ => hB' i) hgp,
      ← integral_indicator hΓ', ← integral_const_mul]
    apply integral_mono_ae (integrable_finsetSum _ fun i _ => hgp.indicator (hB' i))
      ((hgp.indicator hΓ').const_mul _)
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
    change (∑ i ∈ F, (B' i).indicator g x) ≤ (5 : ℝ) ^ n * Γ'.indicator g x
    rw [sum_indicators_eq_card_mul]
    by_cases hx : x ∈ Γ'
    · rw [Set.indicator_of_mem hx]
      have hCard : ((F.filter fun i => x ∈ B' i).card : ℝ) ≤ (5 : ℝ) ^ n := by
        exact_mod_cast overlap_card F hs hSep x
      exact mul_le_mul_of_nonneg_right hCard (by positivity)
    · have hEmpty : F.filter (fun i => x ∈ B' i) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.2
        intro i hi
        obtain ⟨hiF, hxi⟩ := Finset.mem_filter.1 hi
        exact hx (ball_inter_subset_strip Ω hs (hFΓ hiF) ⟨hxi, hxΩ⟩)
      simp [hEmpty, hx]
  obtain ⟨Z, hZ⟩ := exists_zeroExtension Ω p
  let v₀ : zeroTraceSubspace Ω p := ⟨v, hv⟩
  have hlocal (i : Fin n → ℝ) (hi : i ∈ F) :
      (∫ x in B i, f x ∂μ) ≤ K * s ^ p * ∫ x in B' i, g x ∂μ := by
    have hsub : B i ⊆ B' i := euclidBall_mono _ (by linarith)
    exact (setIntegral_mono_set hfp.integrableOn (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall hsub)).trans
      (zeroExtension_ball_estimate hp0 hc hCpos hs hPC Ω (hDensity s hs hss)
        v (Z v₀) (hZ v₀).1 (hZ v₀).2 (hFΓ hi))
  have hres : (∫ x in Γ, f x ∂μ) ≤ max 1 (K * 5 ^ n) * s ^ p * ∫ x in Γ', g x ∂μ := by
    calc (∫ x in Γ, f x ∂μ) ≤ ∑ i ∈ F, ∫ x in B i, f x ∂μ := hsumF
      _ ≤ ∑ i ∈ F, K * s ^ p * ∫ x in B' i, g x ∂μ := Finset.sum_le_sum hlocal
      _ ≤ K * s ^ p * ((5 : ℝ) ^ n * ∫ x in Γ', g x ∂μ) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsumG (by positivity)
      _ = (K * 5 ^ n) * s ^ p * ∫ x in Γ', g x ∂μ := by ring
      _ ≤ max 1 (K * 5 ^ n) * s ^ p * ∫ x in Γ', g x ∂μ := by
        have hn : 0 ≤ ∫ x in Γ', g x ∂μ := integral_nonneg fun _ => by positivity
        gcongr
        exact le_max_right ..
  rwa [Measure.restrict_restrict hΓ, Set.inter_eq_left.2 hΓsub,
    Measure.restrict_restrict hΓ', Set.inter_eq_left.2 hΓ'sub] at hres

end PLaplace.Paper

end
