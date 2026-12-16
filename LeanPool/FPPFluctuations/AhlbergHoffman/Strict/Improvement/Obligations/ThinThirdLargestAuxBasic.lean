/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Ring.Abs
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawIndepDisjointAuxBasic

/-!
# Helpers for `thin_third_largest`: third largest values

The third largest value `third Y g` of a field `Y` on a finite group `g` of sites (counting distinct
sites, `0` if the group has
fewer than three sites) is finite, measurable, a function of the inputs of the group, and so
independent across
pairwise disjoint groups. For a field of independent nonnegative variables of mean at most `A₀` and
a group of at most `m`
sites, `P (third > t) ≤ (m A₀)³ / t³` for `t ≥ 1` (Markov, independence and a union bound over the
triples of sites).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ThinThirdLargestAux

universe v

/-- The third largest value of `Y` on the group `g`, counting distinct sites. -/
noncomputable def third {Ω : Type v} (Y : ℤ × ℤ → Ω → ℝ≥0) (g : Set (ℤ × ℤ)) (ω : Ω) : ℝ≥0∞ :=
  ⨆ (s : Finset (ℤ × ℤ)) (_ : (↑s : Set (ℤ × ℤ)) ⊆ g ∧ s.card = 3), ⨅ k ∈ s, (Y k ω : ℝ≥0∞)

/-- The third largest value as a nonnegative real number (it is finite for a finite group). -/
noncomputable def thirdNN {Ω : Type v} (Y : ℤ × ℤ → Ω → ℝ≥0) (g : Set (ℤ × ℤ)) (ω : Ω) : ℝ≥0 :=
  (third Y g ω).toNNReal

/-- The third largest value on a finite group is at most the sum of the values. -/
theorem third_le_sum {Ω : Type v} (Y : ℤ × ℤ → Ω → ℝ≥0) {g : Set (ℤ × ℤ)} (hg : g.Finite) (ω : Ω) :
    third Y g ω ≤ ∑ k ∈ hg.toFinset, (Y k ω : ℝ≥0∞) := by
  refine iSup₂_le fun s hs => ?_
  obtain ⟨k, hk⟩ : s.Nonempty := Finset.card_pos.1 (by rw [hs.2]; norm_num)
  calc ⨅ k ∈ s, (Y k ω : ℝ≥0∞) ≤ (Y k ω : ℝ≥0∞) := iInf₂_le k hk
    _ ≤ _ := Finset.single_le_sum (f := fun k => (Y k ω : ℝ≥0∞)) (fun _ _ => zero_le)
      (hg.mem_toFinset.2 (hs.1 hk))

/-- The third largest value on a finite group is finite. -/
theorem third_lt_top {Ω : Type v} (Y : ℤ × ℤ → Ω → ℝ≥0) {g : Set (ℤ × ℤ)} (hg : g.Finite) (ω : Ω) :
    third Y g ω < ∞ :=
  lt_of_le_of_lt (third_le_sum Y hg ω) (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.coe_lt_top)

/-- The third largest value is the extended number attached to `thirdNN`. -/
theorem coe_thirdNN {Ω : Type v} (Y : ℤ × ℤ → Ω → ℝ≥0) {g : Set (ℤ × ℤ)} (hg : g.Finite) (ω : Ω) :
    (thirdNN Y g ω : ℝ≥0∞) = third Y g ω :=
  ENNReal.coe_toNNReal (third_lt_top Y hg ω).ne

/-- A finite infimum of measurable functions is measurable. -/
theorem measurable_biInf {Ω : Type v} [MeasurableSpace Ω] (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → Ω →
  ℝ≥0∞)
    (hf : ∀ k ∈ s, Measurable (f k)) : Measurable fun ω => ⨅ k ∈ s, f k ω := by
  refine Measurable.iInf fun k => ?_
  by_cases hk : k ∈ s
  · exact (hf k hk).iInf_Prop _
  · simp [hk]

/-- The third largest value is measurable when the field is measurable on the group. -/
theorem measurable_third {Ω : Type v} [MeasurableSpace Ω] {Y : ℤ × ℤ → Ω → ℝ≥0} {g : Set (ℤ × ℤ)}
    (hY : ∀ k ∈ g, Measurable (Y k)) : Measurable (third Y g) := by
  refine Measurable.iSup fun s => ?_
  by_cases h : (↑s : Set (ℤ × ℤ)) ⊆ g ∧ s.card = 3
  · simp only [h, and_self, iSup_pos]
    exact measurable_biInf s _ fun k hk => (hY k (h.1 hk)).coe_nnreal_ennreal
  · simp [h]

/-- The third largest value, as a real number, is measurable when the field is measurable on the
group.
-/
theorem measurable_thirdNN {Ω : Type v} [MeasurableSpace Ω] {Y : ℤ × ℤ → Ω → ℝ≥0} {g : Set (ℤ × ℤ)}
    (hY : ∀ k ∈ g, Measurable (Y k)) : Measurable (thirdNN Y g) :=
  (measurable_third hY).ennreal_toNNReal

/-- The third largest values on pairwise disjoint groups of an independent field are independent. -/
theorem iIndepFun_thirdNN {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℤ × ℤ → Ω → ℝ≥0}
    (hYm : ∀ k, Measurable (Y k)) (hind : iIndepFun Y P) (G : ℤ × ℤ → Set (ℤ × ℤ))
    (hG : Pairwise fun idx idx' => Disjoint (G idx) (G idx')) :
    iIndepFun (fun idx => thirdNN Y (G idx)) P := by
  have h1 : iIndep (fun k => MeasurableSpace.comap (Y k) inferInstance) P := hind
  have h2 := WorldLawIndep.iIndep_iSup_of_pairwise_disjoint (fun k => (hYm k).comap_le) h1 G hG
  have hmono : ∀ idx, MeasurableSpace.comap (thirdNN Y (G idx)) inferInstance ≤
      ⨆ k ∈ G idx, MeasurableSpace.comap (Y k) inferInstance := by
    intro idx
    let _ : MeasurableSpace Ω := ⨆ k ∈ G idx, MeasurableSpace.comap (Y k) inferInstance
    refine Measurable.comap_le (measurable_thirdNN fun k hk => ?_)
    exact (comap_measurable (Y k)).mono (le_iSup₂ (f := fun k (_ : k ∈ G idx) =>
      MeasurableSpace.comap (Y k) (inferInstance : MeasurableSpace ℝ≥0)) k hk) le_rfl
  rw [iIndepFun_iff_iIndep, iIndep_iff]
  intro s f hf
  exact (iIndep_iff _ _).1 h2 s fun i hi => hmono i _ (hf i hi)

/-- Markov's inequality for one site at a level `t > 0`. -/
theorem measure_lt_le_div {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℤ × ℤ → Ω → ℝ≥0}
    (hYm : ∀ k, Measurable (Y k)) {A₀ : ℝ} (hmean : ∀ k, ∫⁻ ω, (Y k ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal
      A₀)
    {t : ℝ} (ht : 0 < t) (k : ℤ × ℤ) :
    P {ω | t < (Y k ω : ℝ)} ≤ ENNReal.ofReal (A₀ / t) := by
  calc P {ω | t < (Y k ω : ℝ)} ≤ P {ω | ENNReal.ofReal t ≤ (Y k ω : ℝ≥0∞)} := by
        refine measure_mono fun ω hω => ?_
        have h : ENNReal.ofReal t ≤ ENNReal.ofReal (Y k ω : ℝ) := ENNReal.ofReal_le_ofReal
          (le_of_lt hω)
        simpa using h
    _ ≤ (∫⁻ ω, (Y k ω : ℝ≥0∞) ∂P) / ENNReal.ofReal t :=
        meas_ge_le_lintegral_div (hYm k).coe_nnreal_ennreal.aemeasurable
          (by simpa using ht) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal A₀ / ENNReal.ofReal t := by gcongr; exact hmean k
    _ = ENNReal.ofReal (A₀ / t) := (ENNReal.ofReal_div_of_pos ht).symm

/-- On three distinct sites of independent variables the product of the level probabilities bounds
the probability that
all three exceed the level. -/
theorem measure_forall_lt_le {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℤ × ℤ → Ω → ℝ≥0}
    (hYm : ∀ k, Measurable (Y k)) (hind : iIndepFun Y P) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hmean : ∀ k, ∫⁻ ω, (Y k ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal A₀) {t : ℝ} (ht : 0 < t)
    (s : Finset (ℤ × ℤ)) (hs : s.card = 3) :
    P (⋂ k ∈ s, {ω | t < (Y k ω : ℝ)}) ≤ ENNReal.ofReal ((A₀ / t) ^ 3) := by
  have hset : MeasurableSet {x : ℝ≥0 | t < (x : ℝ)} :=
    measurable_coe_nnreal_real measurableSet_Ioi
  have h := hind.measure_inter_preimage_eq_mul s (sets := fun _ => {x : ℝ≥0 | t < (x : ℝ)})
    (fun _ _ => hset)
  have h' : (⋂ k ∈ s, {ω | t < (Y k ω : ℝ)}) = ⋂ k ∈ s, Y k ⁻¹' {x : ℝ≥0 | t < (x : ℝ)} := rfl
  rw [h', h]
  calc ∏ k ∈ s, P (Y k ⁻¹' {x : ℝ≥0 | t < (x : ℝ)}) ≤ ∏ _k ∈ s, ENNReal.ofReal (A₀ / t) :=
        Finset.prod_le_prod fun k _ => measure_lt_le_div hYm hmean ht k
    _ = ENNReal.ofReal (A₀ / t) ^ 3 := by rw [Finset.prod_const, hs]
    _ = ENNReal.ofReal ((A₀ / t) ^ 3) := by
        rw [ENNReal.ofReal_pow (div_nonneg hA₀ ht.le)]

/-- If the third largest value on a group exceeds `t`, then three distinct sites of the group exceed
`t`.
-/
theorem lt_thirdNN_subset {Ω : Type v} (Y : ℤ × ℤ → Ω → ℝ≥0) {g : Set (ℤ × ℤ)} (hg : g.Finite) {t :
ℝ}
    (ht : 0 < t) :
    {ω | t < (thirdNN Y g ω : ℝ)} ⊆
      ⋃ s ∈ hg.toFinset.powersetCard 3, ⋂ k ∈ s, {ω | t < (Y k ω : ℝ)} := by
  intro ω hω
  have h1 : ENNReal.ofReal t < third Y g ω := by
    rw [← coe_thirdNN Y hg ω, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans ht hω)).2 hω
  obtain ⟨s, h2⟩ := lt_iSup_iff.1 h1
  obtain ⟨hs', h3⟩ := lt_iSup_iff.1 h2
  simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
  refine ⟨s, Finset.mem_powersetCard.2 ⟨fun k hk => hg.mem_toFinset.2 (hs'.1 hk), hs'.2⟩, fun k hk
  => ?_⟩
  have h4 : ENNReal.ofReal t < (Y k ω : ℝ≥0∞) := lt_of_lt_of_le h3 (iInf₂_le k hk)
  rw [← ENNReal.ofReal_coe_nnreal] at h4
  exact ((ENNReal.ofReal_lt_ofReal_iff' ).1 h4).1

/-- The tail of the third largest value of a group of at most `m` sites (Markov, independence and a
union bound).
-/
theorem measure_lt_thirdNN_le {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℤ × ℤ → Ω → ℝ≥0}
    (hYm : ∀ k, Measurable (Y k)) (hind : iIndepFun Y P) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hmean : ∀ k, ∫⁻ ω, (Y k ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal A₀) {g : Set (ℤ × ℤ)} (hg : g.Finite)
    {m : ℕ} (hgm : g.ncard ≤ m) {t : ℝ} (ht : 1 ≤ t) :
    P {ω | t < (thirdNN Y g ω : ℝ)} ≤ ENNReal.ofReal ((m * A₀) ^ 3 / t ^ 3) := by
  have ht0 : 0 < t := by linarith
  classical
  have hcard : (hg.toFinset.powersetCard 3).card ≤ m ^ 3 := by
    rw [Finset.card_powersetCard, ← Set.ncard_eq_toFinset_card g hg]
    exact (Nat.choose_le_choose 3 hgm).trans (Nat.choose_le_pow m 3)
  calc P {ω | t < (thirdNN Y g ω : ℝ)}
      ≤ P (⋃ s ∈ hg.toFinset.powersetCard 3, ⋂ k ∈ s, {ω | t < (Y k ω : ℝ)}) :=
        measure_mono (lt_thirdNN_subset Y hg ht0)
    _ ≤ ∑ s ∈ hg.toFinset.powersetCard 3, P (⋂ k ∈ s, {ω | t < (Y k ω : ℝ)}) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ hg.toFinset.powersetCard 3, ENNReal.ofReal ((A₀ / t) ^ 3) :=
        Finset.sum_le_sum fun s hs =>
          measure_forall_lt_le hYm hind hA₀ hmean ht0 s (Finset.mem_powersetCard.1 hs).2
    _ = ((hg.toFinset.powersetCard 3).card : ℝ≥0∞) * ENNReal.ofReal ((A₀ / t) ^ 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((A₀ / t) ^ 3) := by
        gcongr
    _ = ENNReal.ofReal ((m * A₀) ^ 3 / t ^ 3) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        rw [div_pow, mul_pow]
        ring

end AhlbergHoffman.Strict.Improvement.ThinThirdLargestAux
