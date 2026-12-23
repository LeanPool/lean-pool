/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.EnergylemPieces.BorelRepresentative
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousRep
public import LeanPool.SolaUnique.Library.Classical.ConvexMinimum
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

import LeanPool.SolaUnique.Paper.Prelim.Qc.WholePrecise
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Potential.SobolevPairing
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Energylem Pieces: Functional -/

public section

open Filter MeasureTheory Set TopologicalSpace Topology

namespace PLaplace.Paper.energylemPieces

variable {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]

local notation "W[" n "," p "]" => SobolevSpace (⊤ : Opens (Fin n → ℝ)) p

/-- The nonnegative cone in the whole-space Sobolev space. -/
@[expose] def positiveCone (n : ℕ) (p : ℝ) :
    Set (SobolevSpace (⊤ : Opens (Fin n → ℝ)) p) :=
  {v | ∀ᵐ x ∂volume, 0 ≤ v.value x}

private theorem repExists (hp : 2 < p) (hpn : p < n) (v : W[n,p]) :
    ∃ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousRep p v f := by
  obtain ⟨f, hf, _⟩ := (lem_qc.whole_precise hp hpn v).1
  exact ⟨f, hf⟩

private noncomputable def rep (hp : 2 < p) (hpn : p < n) (v : W[n,p]) : (Fin n → ℝ) → ℝ :=
  (repExists hp hpn v).choose

private theorem rep_spec (hp : 2 < p) (hpn : p < n) (v : W[n,p]) :
    IsQuasiContinuousRep p v (rep hp hpn v) :=
  (repExists hp hpn v).choose_spec

/-- The penalized energy from the proof of Lemma `energylem-pieces`. Its value on the cone is
independent of the choice of quasi continuous representative. -/
noncomputable def penalizedEnergy (hp : 2 < p) (hpn : p < n)
    (ϖ : Measure (Fin n → ℝ)) (s : ℝ) (v : W[n,p]) : ℝ :=
  ‖v‖ ^ p / p + s * ∫ x, max (1 - rep hp hpn v x) 0 ∂ϖ

private theorem ae_of_qe (hp : 1 < p) {ϖ : Measure (Fin n → ℝ)}
    (hϖ : ∀ E : Set (Fin n → ℝ), MeasurableSet E → IsPolar p E → ϖ E = 0)
    {P : (Fin n → ℝ) → Prop} (hq : QuasiEverywhereOn p univ P) : ∀ᵐ x ∂ϖ, P x := by
  obtain ⟨E, hsub, hEm, hEp⟩ := Capacity.exists_polar_borel_superset hp hq
  exact ae_iff.2 (measure_mono_null (fun x hx => hsub ⟨mem_univ x, hx⟩) (hϖ E hEm hEp))

private theorem ae_eq_reps (hp : 2 < p) (hpn : p < n) {ϖ : Measure (Fin n → ℝ)}
    (hϖ : ∀ E : Set (Fin n → ℝ), MeasurableSet E → IsPolar p E → ϖ E = 0)
    {v : W[n,p]} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsQuasiContinuousRep p v f) (hg : IsQuasiContinuousRep p v g) : f =ᵐ[ϖ] g := by
  have h := (A1.{0} hp hpn).2.2.1 ⊤ f g hf.1 hg.1
    (by simpa using hf.2.trans hg.2.symm)
  exact ae_of_qe (by linarith) hϖ h

private theorem ae_nonneg_rep (hp : 2 < p) (hpn : p < n) {ϖ : Measure (Fin n → ℝ)}
    (hϖ : ∀ E : Set (Fin n → ℝ), MeasurableSet E → IsPolar p E → ϖ E = 0)
    {v : W[n,p]} (hv : v ∈ positiveCone n p) {f : (Fin n → ℝ) → ℝ}
    (hf : IsQuasiContinuousRep p v f) : ∀ᵐ x ∂ϖ, 0 ≤ f x := by
  have hmax : IsQuasiContinuousRep p v (fun x => max (f x) 0) := by
    constructor
    · intro ε hε
      obtain ⟨G, hG, hc, hcont⟩ := hf.1 ε hε
      exact ⟨G, hG, hc, ContinuousOn.sup hcont continuousOn_const⟩
    · filter_upwards [hf.2, hv] with x hx hx₀
      rw [hx, max_eq_left hx₀]
  filter_upwards [ae_eq_reps hp hpn hϖ hf hmax] with x hx
  exact hx.symm ▸ le_max_right (f x) (0 : ℝ)

private theorem penalty_integrable (hp : 2 < p) (hpn : p < n)
    {ϖ : Measure (Fin n → ℝ)} [IsFiniteMeasure ϖ]
    (hϖ : ∀ E : Set (Fin n → ℝ), MeasurableSet E → IsPolar p E → ϖ E = 0)
    {v : W[n,p]} (hv : v ∈ positiveCone n p) {f : (Fin n → ℝ) → ℝ}
    (hf : IsQuasiContinuousRep p v f) :
    Integrable (fun x => max (1 - f x) 0) ϖ ∧
      ∀ᵐ x ∂ϖ, ‖max (1 - f x) 0‖ ≤ (1 : ℝ) := by
  obtain ⟨_, _, _, g, hg, _, heq⟩ := borel_representative p hp hpn univ MeasurableSet.univ f hf.1
  have hfϖ : AEMeasurable f ϖ :=
    ⟨g, hg, by simpa only [Measure.restrict_univ] using heq ϖ hϖ⟩
  have hbound : ∀ᵐ x ∂ϖ, ‖max (1 - f x) 0‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_nonneg_rep hp hpn hϖ hv hf] with x hx
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) zero_le_one
  exact ⟨(integrable_const (1 : ℝ)).mono'
    ((aemeasurable_const.sub hfϖ).max aemeasurable_const).aestronglyMeasurable hbound, hbound⟩

private theorem energy_eq_rep (hp : 2 < p) (hpn : p < n)
    {ϖ : Measure (Fin n → ℝ)}
    (hϖ : ∀ E : Set (Fin n → ℝ), MeasurableSet E → IsPolar p E → ϖ E = 0)
    (s : ℝ) {v : W[n,p]} {f : (Fin n → ℝ) → ℝ} (hf : IsQuasiContinuousRep p v f) :
    penalizedEnergy hp hpn ϖ s v = ‖v‖ ^ p / p + s * ∫ x, max (1 - f x) 0 ∂ϖ := by
  unfold penalizedEnergy
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_eq_reps hp hpn hϖ (rep_spec hp hpn v) hf] with x hx
  rw [hx]

private theorem cone_closed : IsClosed (positiveCone n p : Set W[n,p]) := by
  have hc : Continuous (fun v : W[n,p] => v.value) :=
    show Continuous (WithLp.fst ∘ (Subtype.val : W[n,p] → _)) from
      Continuous.comp (WithLp.continuous_fst ..) continuous_subtype_val
  have hK : positiveCone n p = (fun v : W[n,p] => v.value) ⁻¹' Ici 0 := by
    ext v
    change (∀ᵐ x ∂volume, 0 ≤ v.value x) ↔ 0 ≤ v.value
    have h : (∀ᵐ x ∂volume.restrict (⊤ : Opens (Fin n → ℝ)), 0 ≤ v.value x) ↔
        0 ≤ v.value := Lp.coeFn_nonneg v.value
    simpa only [Opens.coe_top, Measure.restrict_univ] using h
  rw [hK]
  exact isClosed_Ici.preimage hc

private theorem rep_combination (hp : 1 < p) {u v : W[n,p]}
    {f g : (Fin n → ℝ) → ℝ} (hf : IsQuasiContinuousRep p u f)
    (hg : IsQuasiContinuousRep p v g) (a b : ℝ) :
    IsQuasiContinuousRep p (a • u + b • v) (fun x => a * f x + b * g x) := by
  constructor
  · intro ε hε
    obtain ⟨F, hF, hFc, hFf⟩ := hf.1 (ε / 2) (by positivity)
    obtain ⟨G, hG, hGc, hGg⟩ := hg.1 (ε / 2) (by positivity)
    refine ⟨F ∪ G, hF.union hG, ?_, ?_⟩
    · calc
        capacity p (F ∪ G) ≤ capacity p F + capacity p G := capacity_union_le hp F G
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add hFc hGc
        _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    · have hF' : univ \ (F ∪ G) ⊆ univ \ F := sdiff_subset_sdiff_right subset_union_left
      have hG' : univ \ (F ∪ G) ⊆ univ \ G := sdiff_subset_sdiff_right subset_union_right
      exact (continuousOn_const.mul (hFf.mono hF')).add
        (continuousOn_const.mul (hGg.mono hG'))
  · have h : (a • u + b • v).value =ᵐ[volume]
        fun x => a * u.value x + b * v.value x := by
      rw [sobolev_value_add, sobolev_value_smul, sobolev_value_smul]
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (show ⇑(a • u.value + b • v.value) =ᵐ[volume.restrict (⊤ : Opens (Fin n → ℝ))]
            fun x => a * u.value x + b * v.value x from by
          filter_upwards [Lp.coeFn_add (a • u.value) (b • v.value),
            Lp.coeFn_smul a u.value, Lp.coeFn_smul b v.value] with x hadd hs ht
          rw [hadd, Pi.add_apply, hs, ht]
          rfl)
    filter_upwards [h, hf.2, hg.2] with x hx hfx hgx
    rw [hx, hfx, hgx]

omit [Fact (1 ≤ p)] in
private theorem zero_value : ⇑(0 : W[n,p]).value =ᵐ[volume] fun _ => (0 : ℝ) := by
  have h : ⇑(0 : W[n,p]).value =ᵐ[volume.restrict (⊤ : Opens (Fin n → ℝ))]
      fun _ => (0 : ℝ) := by
    rw [sobolev_value_zero]
    exact Lp.coeFn_zero ℝ (ENNReal.ofReal p) _
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

omit [Fact (1 ≤ p)] in
private theorem zero_mem_cone : (0 : W[n,p]) ∈ positiveCone n p := by
  change ∀ᵐ x ∂volume, 0 ≤ (0 : W[n,p]).value x
  filter_upwards [zero_value (n := n) (p := p)] with x hx
  rw [hx]

private theorem cone_convex (hp : 2 < p) (hpn : p < n) : Convex ℝ (positiveCone n p : Set W[n,
    p]) := by
  intro u hu v hv a b ha hb _
  change ∀ᵐ x ∂volume, 0 ≤ (a • u + b • v).value x
  have h := (rep_combination (by linarith) (rep_spec hp hpn u)
    (rep_spec hp hpn v) a b).2
  filter_upwards [h, (rep_spec hp hpn u).2,
    (rep_spec hp hpn v).2, hu, hv] with x hx hux hvx hu₀ hv₀
  rw [← hx, hux, hvx]
  exact add_nonneg (mul_nonneg ha hu₀) (mul_nonneg hb hv₀)

/-- `energylem-pieces#functional`: the cone is nonempty, norm closed
and convex, and the penalized energy is finite, independent of the representative, convex and
lower semicontinuous in both the norm and weak topologies. -/
theorem functional (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ϖ : Measure (Fin n → ℝ)) [IsFiniteMeasure ϖ]
    (hϖ : ∀ E : Set (Fin n → ℝ), MeasurableSet E → IsPolar p E → ϖ E = 0)
    (s : ℝ) (hs : 0 < s) :
    let K := positiveCone n p
    let J := penalizedEnergy hp hpn ϖ s
    K.Nonempty ∧ IsClosed K ∧ Convex ℝ K ∧
      (∀ v ∈ K, ∀ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousRep p v f →
        Integrable (fun x => max (1 - f x) 0) ϖ ∧
        J v = ‖v‖ ^ p / p + s * (∫ x, max (1 - f x) 0 ∂ϖ) ∧
        s * (∫ x, max (1 - f x) 0 ∂ϖ) ≤ s * ϖ.real univ) ∧
      ConvexOn ℝ K J ∧ LowerSemicontinuousOn J K ∧
      LowerSemicontinuousOn (J ∘ (toWeakSpace ℝ W[n,p]).symm)
        ((toWeakSpace ℝ W[n,p]).symm ⁻¹' K) ∧
      (∀ v ∈ K, ‖v‖ ^ p / p ≤ J v) ∧
      0 ∈ K ∧ J 0 = s * ϖ.real univ := by
  dsimp only
  let K := positiveCone n p
  let J := penalizedEnergy hp hpn ϖ s
  have hp₁ : 1 < p := by linarith
  have hp₀ : 0 < p := by linarith
  have hn : 0 < n := Nat.cast_pos.mp (hp₀.trans hpn)
  have hcK : Convex ℝ K := cone_convex hp hpn
  have hK : IsClosed K := cone_closed
  have hzero : (0 : W[n,p]) ∈ K := zero_mem_cone
  have hJ0 : J 0 = s * ϖ.real univ := by
    have hrep : IsQuasiContinuousRep p (0 : W[n,p]) (fun _ => 0) := by
      apply Capacity.PR5_rep_of_continuous continuous_const
      exact (zero_value (n := n) (p := p)).symm
    change penalizedEnergy hp hpn ϖ s 0 = _
    rw [energy_eq_rep hp hpn hϖ s hrep, norm_zero, Real.zero_rpow hp₀.ne']
    simp [measureReal_def]
  have hdata (v : W[n,p]) (hv : v ∈ K) (f : (Fin n → ℝ) → ℝ)
      (hf : IsQuasiContinuousRep p v f) :
      Integrable (fun x => max (1 - f x) 0) ϖ ∧
      J v = ‖v‖ ^ p / p + s * (∫ x, max (1 - f x) 0 ∂ϖ) ∧
      s * (∫ x, max (1 - f x) 0 ∂ϖ) ≤ s * ϖ.real univ := by
    obtain ⟨hi, hb⟩ := penalty_integrable hp hpn hϖ hv hf
    refine ⟨hi, energy_eq_rep hp hpn hϖ s hf, mul_le_mul_of_nonneg_left ?_ hs.le⟩
    calc
      (∫ x, max (1 - f x) 0 ∂ϖ) ≤ ∫ _ : Fin n → ℝ, (1 : ℝ) ∂ϖ := by
        apply integral_mono_ae hi (integrable_const _)
        filter_upwards [hb] with x hx
        exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hx)
      _ = ϖ.real univ := by simp
  have hJconv : ConvexOn ℝ K J := by
    refine ⟨hcK, fun u hu v hv a b ha hb hab => ?_⟩
    let f := rep hp hpn u
    let g := rep hp hpn v
    let z := a • u + b • v
    let r : (Fin n → ℝ) → ℝ := fun x => a * f x + b * g x
    have hrf : IsQuasiContinuousRep p z r :=
      rep_combination hp₁ (rep_spec hp hpn u) (rep_spec hp hpn v) a b
    obtain ⟨hif, hef, _⟩ := hdata u hu f (rep_spec hp hpn u)
    obtain ⟨hig, heg, _⟩ := hdata v hv g (rep_spec hp hpn v)
    obtain ⟨hir, her, _⟩ := hdata z (hcK hu hv ha hb hab) r hrf
    have hpen :
        (∫ x, max (1 - r x) 0 ∂ϖ) ≤
          a * (∫ x, max (1 - f x) 0 ∂ϖ) + b * (∫ x, max (1 - g x) 0 ∂ϖ) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hif.const_mul a)
        (hig.const_mul b)]
      apply integral_mono hir ((hif.const_mul a).add (hig.const_mul b))
      intro x
      apply max_le
      · have h₁ := mul_le_mul_of_nonneg_left (le_max_left (1 - f x) 0) ha
        have h₂ := mul_le_mul_of_nonneg_left (le_max_left (1 - g x) 0) hb
        dsimp [r]
        linarith
      · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
    have hnorm : ‖z‖ ≤ a * ‖u‖ + b * ‖v‖ := by
      dsimp [z]
      calc
        ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
        _ = _ := by simp [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hpow : ‖z‖ ^ p ≤ a * (‖u‖ ^ p) + b * (‖v‖ ^ p) :=
      (Real.rpow_le_rpow (norm_nonneg _) hnorm hp₀.le).trans
        ((convexOn_rpow hp₁.le).2 (show ‖u‖ ∈ Ici (0 : ℝ) from norm_nonneg _)
          (show ‖v‖ ∈ Ici (0 : ℝ) from norm_nonneg _) ha hb hab)
    change J z ≤ a * J u + b * J v
    rw [her, hef, heg]
    have hpow' := div_le_div_of_nonneg_right hpow hp₀.le
    have hpen' := mul_le_mul_of_nonneg_left hpen hs.le
    rw [add_div, mul_div_assoc, mul_div_assoc] at hpow'
    nlinarith only [hpow', hpen']
  have hclosed (c : ℝ) : IsClosed (K ∩ J ⁻¹' Iic c) := by
    apply IsSeqClosed.isClosed
    intro u v hu ht
    have hv : v ∈ K := hK.mem_of_tendsto ht (Eventually.of_forall fun i => (hu i).1)
    let f := rep hp hpn v
    let g : ℕ → (Fin n → ℝ) → ℝ := fun i => rep hp hpn (u i)
    obtain ⟨k, hk, hq⟩ := Capacity.exists_subseq_qe_tendsto hn hp₁ ht
      (rep_spec hp hpn v) (fun i => rep_spec hp hpn (u i))
    have hae := ae_of_qe hp₁ hϖ hq
    have hgi (i : ℕ) := penalty_integrable hp hpn hϖ (hu (k i)).1 (rep_spec hp hpn (u (k i)))
    have hpen :
        Tendsto (fun i => ∫ x, max (1 - g (k i) x) 0 ∂ϖ) atTop
          (𝓝 (∫ x, max (1 - f x) 0 ∂ϖ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun i => (hgi i).1.aestronglyMeasurable) (integrable_const _) (fun i => (hgi i).2) ?_
      filter_upwards [hae] with x hx
      exact (tendsto_const_nhds.sub hx).max tendsto_const_nhds
    have hnorm : Tendsto (fun i => ‖u (k i)‖ ^ p / p) atTop (𝓝 (‖v‖ ^ p / p)) :=
      (((ht.comp hk.tendsto_atTop).norm).rpow_const (Or.inr hp₀.le)).div_const p
    have hj : Tendsto (fun i => J (u (k i))) atTop (𝓝 (J v)) :=
      hnorm.add (hpen.const_mul s)
    exact ⟨hv, le_of_tendsto' hj fun i => (hu (k i)).2⟩
  have hweak : LowerSemicontinuousOn (J ∘ (toWeakSpace ℝ W[n,p]).symm)
      ((toWeakSpace ℝ W[n,p]).symm ⁻¹' K) := by
    rw [lowerSemicontinuousOn_iff_preimage_Iic]
    intro c
    let T := (toWeakSpace ℝ W[n,p]).symm ⁻¹' (K ∩ J ⁻¹' Iic c)
    exact ⟨T, C1_isClosed_weak_preimage (hJconv.convex_le c) (hclosed c), by
      ext w
      simp [T]⟩
  refine ⟨⟨0, hzero⟩, hK, hcK, hdata, hJconv, ?_, hweak, ?_, hzero, hJ0⟩
  · rw [lowerSemicontinuousOn_iff_preimage_Iic]
    intro c
    refine ⟨_, hclosed c, ?_⟩
    change K ∩ J ⁻¹' Iic c = K ∩ (K ∩ J ⁻¹' Iic c)
    rw [← inter_assoc, inter_self]
  · intro v _
    unfold penalizedEnergy
    exact le_add_of_nonneg_right (mul_nonneg hs.le (integral_nonneg fun _ => le_max_right _ _))

end PLaplace.Paper.energylemPieces

end
