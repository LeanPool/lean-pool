/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.StochasticAnalysisToolkit.MeasureIsomorphismGluing
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.WithDensity
public import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Diffuse measures of the same mass are isomorphic, with a parameter

On an uncountable standard Borel space, two σ-finite diffuse measures of the same total mass, finite
or not, are carried one to the other by a bimeasurable bijection. For kernels on an arbitrary
measurable parameter space, the bijection can be chosen jointly measurable when each family
has a diffuse s-finite dominating measure and a jointly measurable finite-mass exhaustion.

The proof is the classical one by cumulative functions. A family of measures `m_a` on `ℝ≥0` without
atoms and finite on bounded intervals is carried by `G_a(t) = m_a[0, t]` to the Lebesgue measure of
`[0, m_a(ℝ≥0))`, and the quantile `y ↦ inf {t | y ≤ G_a(t)}` is a left inverse of `G_a` almost
everywhere. Both are explicit, so they are jointly measurable, with no selection.

## Main results

* `map_measure_Iic`, `ae_cumQuantile`: the two facts on `ℝ≥0`.
* `exists_coding`: the coding of a kernel of diffuse measures by the Lebesgue measure.
* `exists_measurableEquiv_map_kernel`: two kernels of diffuse measures with the same masses.
* `exists_measurableEquiv_map_withDensity`: the family `J(a, ·) ν`, for `J : A × X → ℝ≥0` with
  `∫ J(a, x) ν(dx) = ν(X)` for every `a`, is carried to `ν` by a jointly measurable family of
  bijections of `X`.
* `exists_measurableEquiv_map_eq`: the isomorphism theorem for two measures.

`ProbabilityTheory.MarkedPointProcess.map_withDensity_markTransport` in this project transports a
density by a jointly measurable map for a finite reference measure, and inverts it when the density
is positive and the cumulative function strictly increasing. Here the measures are σ-finite, the
density may vanish, and the map is a bijection of the whole space. Tau Ceti’s
`MeasureTheory.Measure.exists_mpModNull_equiv_unitInterval` and
`MeasureTheory.Measure.nonempty_mod0MeasureIso_of_measure_univ_eq` cover finite diffuse
measures modulo null sets. The construction here also handles infinite mass and jointly
measurable families.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer
  (1995), doi:10.1007/978-1-4612-4190-4, Section 17 (the isomorphism theorem for continuous
  probability measures). The infinite masses and the parameter are additions of the Lean statements.
-/

@[expose] public section

open Set Filter ProbabilityTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### One measure on `ℝ≥0` -/

section Cumulative

variable {m : Measure ℝ≥0}

/-- The generalised inverse of `t ↦ m[0, t]`. If no `t` reaches the level `y`, the set is
empty and the value is `0`. -/
noncomputable def cumQuantile (m : Measure ℝ≥0) (y : ℝ≥0) : ℝ≥0 := sInf {t | (y : ℝ≥0∞) ≤ m (Iic t)}

/-- `t ↦ m[0, t]` is right-continuous. -/
theorem le_measure_Iic_of_forall_lt (hfin : ∀ t, m (Iic t) ≠ ∞) {u : ℝ≥0∞} {t : ℝ≥0}
    (h : ∀ s, t < s → u ≤ m (Iic s)) : u ≤ m (Iic t) := by
  have hlim0 : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have e : Iic t = ⋂ n : ℕ, Iic (t + 1 / ((n : ℝ≥0) + 1)) := by
    ext x
    simp only [mem_Iic, mem_iInter]
    exact ⟨fun hx n => hx.trans le_self_add, fun hx => ge_of_tendsto' hlim0 hx⟩
  have hlim := tendsto_measure_iInter_atTop (μ := m)
    (s := fun n : ℕ => Iic (t + 1 / ((n : ℝ≥0) + 1)))
    (fun n => measurableSet_Iic.nullMeasurableSet)
    (fun a b hab => Iic_subset_Iic.2 (by gcongr)) ⟨0, hfin _⟩
  rw [e]
  exact ge_of_tendsto' hlim fun n => h _ (lt_add_of_pos_right _ (by positivity))

theorem cumQuantile_le_iff (hfin : ∀ t, m (Iic t) ≠ ∞) {y t : ℝ≥0}
    (hy : ∃ s, (y : ℝ≥0∞) ≤ m (Iic s)) : cumQuantile m y ≤ t ↔ (y : ℝ≥0∞) ≤ m (Iic t) := by
  have hbdd : BddBelow {t | (y : ℝ≥0∞) ≤ m (Iic t)} := OrderBot.bddBelow _
  refine ⟨fun h => ?_, fun h => csInf_le hbdd h⟩
  refine (le_measure_Iic_of_forall_lt hfin fun s hs => ?_).trans
    (measure_mono (Iic_subset_Iic.2 h))
  obtain ⟨r, hr, hrs⟩ := (csInf_lt_iff hbdd hy).1 hs
  exact (show (y : ℝ≥0∞) ≤ m (Iic r) from hr).trans (measure_mono (Iic_subset_Iic.2 hrs.le))

variable [NullSingletonClass m]

/-- `t ↦ m[0, t]` takes every value below the total mass, and its sublevel sets are intervals. -/
theorem exists_measure_Iic_eq (hfin : ∀ t, m (Iic t) ≠ ∞) {u : ℝ≥0∞} (hu : u < m univ) :
    ∃ b, m (Iic b) = u ∧ {t | m (Iic t) ≤ u} = Iic b := by
  have hmono : Monotone fun t => m (Iic t) := fun a b hab => measure_mono (Iic_subset_Iic.2 hab)
  have h0 : m (Iic 0) = 0 := by
    have : Iic (0 : ℝ≥0) = {0} := by
      ext x
      simp
    rw [this, measure_singleton]
  obtain ⟨T, hT⟩ : ∃ T, u < m (Iic T) := by
    by_contra hcon
    push Not at hcon
    have hU : (⋃ n : ℕ, Iic (n : ℝ≥0)) = univ :=
      eq_univ_of_forall fun t => mem_iUnion.2 (exists_nat_ge t)
    have hlim := tendsto_measure_iUnion_atTop (μ := m)
      (s := fun n : ℕ => Iic (n : ℝ≥0)) fun a b hab => Iic_subset_Iic.2 (by exact_mod_cast hab)
    rw [hU] at hlim
    exact absurd (le_of_tendsto' hlim fun n => hcon _) (not_le.2 hu)
  set B : Set ℝ≥0 := {t | m (Iic t) ≤ u} with hB
  have hne : B.Nonempty := ⟨0, by simp [hB, h0]⟩
  have hbdd : BddAbove B := ⟨T, fun t ht => le_of_not_gt fun hlt =>
    absurd ((hmono hlt.le).trans ht) (not_le.2 hT)⟩
  have h1 : m (Iic (sSup B)) ≤ u := by
    have e : Iic (sSup B) = Iio (sSup B) ∪ {sSup B} := (Iio_union_right (a := sSup B)).symm
    obtain ⟨v, hv, hvlim, hvB⟩ := exists_seq_tendsto_sSup hne hbdd
    have hsub : Iio (sSup B) ⊆ ⋃ n, Iic (v n) := fun x hx => by
      obtain ⟨n, hn⟩ := (hvlim.eventually (lt_mem_nhds hx)).exists
      exact mem_iUnion.2 ⟨n, le_of_lt hn⟩
    have hlim := tendsto_measure_iUnion_atTop (μ := m) (s := fun n => Iic (v n))
      fun a b hab => Iic_subset_Iic.2 (hv hab)
    calc m (Iic (sSup B)) ≤ m (Iio (sSup B)) + m {sSup B} := e ▸ measure_union_le _ _
      _ = m (Iio (sSup B)) := by rw [measure_singleton, add_zero]
      _ ≤ m (⋃ n, Iic (v n)) := measure_mono hsub
      _ ≤ u := le_of_tendsto' hlim fun n => hvB n
  have e : B = Iic (sSup B) := Subset.antisymm (fun t ht => le_csSup hbdd ht)
    fun t ht => (hmono ht).trans h1
  refine ⟨sSup B, le_antisymm h1 (le_measure_Iic_of_forall_lt hfin fun s hs => ?_), e⟩
  exact le_of_not_ge fun hcon => absurd (le_csSup hbdd hcon) (not_le.2 hs)

/-- `m {t | m[0, t] ≤ u} = u`, below the total mass. -/
theorem measure_setOf_measure_Iic_le (hfin : ∀ t, m (Iic t) ≠ ∞) {u : ℝ≥0∞} (hu : u < m univ) :
    m {t | m (Iic t) ≤ u} = u := by
  obtain ⟨b, hb, e⟩ := exists_measure_Iic_eq hfin hu
  rw [e, hb]

omit [NullSingletonClass m] in
/-- Two measures on `ℝ≥0` that agree on the intervals `[0, t]`, with finite values, are equal. -/
theorem Measure.ext_of_Iic_nnreal {m' : Measure ℝ≥0} (hfin : ∀ t, m (Iic t) ≠ ∞)
    (h : ∀ t, m (Iic t) = m' (Iic t)) : m = m' := by
  refine Measure.ext_of_generateFrom_of_iUnion (range Iic) (fun n : ℕ => Iic (n : ℝ≥0))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ≥0)) isPiSystem_Iic
    (eq_univ_of_forall fun t => mem_iUnion.2 (exists_nat_ge t)) (fun n => ⟨_, rfl⟩)
    (fun n => hfin _) ?_
  rintro - ⟨u, rfl⟩
  exact h u

/-- **The cumulative function of a measure**: if `m` has no atom, is finite on `[0, t]`, charges
every interval and has an infinite mass, `t ↦ m[0, t]` is an increasing bijection of `ℝ≥0`. Its
inverse carries the Lebesgue measure to `m`, which may be singular. -/
theorem exists_orderIso_measure_Iic (hfin : ∀ t, m (Iic t) ≠ ∞)
    (hpos : ∀ a b, a < b → 0 < m (Ioc a b))
    (hinf : m univ = ∞) :
    ∃ G : ℝ≥0 ≃o ℝ≥0, (∀ t, (G t : ℝ≥0∞) = m (Iic t)) ∧ nnvolume.map G.symm = m := by
  have hstrict : StrictMono fun t => (m (Iic t)).toNNReal := fun a b hab => by
    refine (ENNReal.toNNReal_lt_toNNReal (hfin a) (hfin b)).2 ?_
    rw [← Iic_union_Ioc_eq_Iic hab.le, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
    exact ENNReal.lt_add_right (hfin a) (hpos a b hab).ne'
  have hsurj : Function.Surjective fun t => (m (Iic t)).toNNReal := fun u => by
    obtain ⟨b, hb, -⟩ := exists_measure_Iic_eq hfin (u := u) (hinf ▸ ENNReal.coe_lt_top)
    exact ⟨b, by simp only [hb, ENNReal.toNNReal_coe]⟩
  let G : ℝ≥0 ≃o ℝ≥0 := hstrict.orderIsoOfSurjective _ hsurj
  have hG : ∀ t, (G t : ℝ≥0∞) = m (Iic t) := fun t => ENNReal.coe_toNNReal (hfin t)
  refine ⟨G, hG, (Measure.ext_of_Iic_nnreal hfin fun t => ?_).symm⟩
  have e : G.symm ⁻¹' Iic t = Iic (G t) := by
    ext s
    simp
  rw [Measure.map_apply G.symm.monotone.measurable measurableSet_Iic, e, nnvolume_Iic, hG]

/-- **The cumulative function carries a diffuse measure to the Lebesgue measure**, on `[0, M)`
where `M` is the total mass. -/
theorem map_measure_Iic (hfin : ∀ t, m (Iic t) ≠ ∞) :
    m.map (fun t => (m (Iic t)).toNNReal) =
      nnvolume.restrict {y : ℝ≥0 | (y : ℝ≥0∞) < m univ} := by
  have hmono : Monotone fun t => (m (Iic t)).toNNReal := fun a b hab =>
    ENNReal.toNNReal_mono (hfin b) (measure_mono (Iic_subset_Iic.2 hab))
  have hS : MeasurableSet {y : ℝ≥0 | (y : ℝ≥0∞) < m univ} :=
    measurableSet_lt measurable_coe_nnreal_ennreal measurable_const
  have key : ∀ u : ℝ≥0, m.map (fun t => (m (Iic t)).toNNReal) (Iic u) =
      nnvolume.restrict {y : ℝ≥0 | (y : ℝ≥0∞) < m univ} (Iic u) := fun u => by
    have e : (fun t => (m (Iic t)).toNNReal) ⁻¹' Iic u = {t | m (Iic t) ≤ u} := by
      ext t
      rw [mem_preimage, mem_Iic, mem_ofPred_eq, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (hfin t)]
    rw [Measure.map_apply hmono.measurable measurableSet_Iic, e,
      Measure.restrict_apply measurableSet_Iic]
    rcases lt_or_ge (u : ℝ≥0∞) (m univ) with hu | hu
    · rw [measure_setOf_measure_Iic_le hfin hu, inter_eq_left.2, nnvolume_Iic]
      exact fun y hy => (ENNReal.coe_le_coe.2 hy).trans_lt hu
    · have e1 : {t | m (Iic t) ≤ u} = univ :=
        eq_univ_of_forall fun t => (measure_mono (subset_univ _)).trans hu
      lift m univ to ℝ≥0 using (hu.trans_lt ENNReal.coe_lt_top).ne with M hM
      have e2 : Iic u ∩ {y : ℝ≥0 | (y : ℝ≥0∞) < M} = Iio M := by
        ext y
        simp only [mem_inter_iff, mem_Iic, mem_ofPred_eq, ENNReal.coe_lt_coe, mem_Iio,
          and_iff_right_iff_imp]
        exact fun hy => hy.le.trans (ENNReal.coe_le_coe.1 hu)
      rw [e1, ← hM, e2, measure_congr Iio_ae_eq_Iic, nnvolume_Iic]
  refine Measure.ext_of_Iic_nnreal (fun u => ?_) key
  rw [key]
  refine ((Measure.restrict_apply_le _ _).trans_lt ?_).ne
  rw [nnvolume_Iic]
  exact ENNReal.coe_lt_top

/-- **The quantile is a left inverse of the cumulative function, almost everywhere.** -/
theorem ae_cumQuantile (hfin : ∀ t, m (Iic t) ≠ ∞) :
    ∀ᵐ t ∂m, cumQuantile m (m (Iic t)).toNNReal = t := by
  set d := denseSeq ℝ≥0 with hd
  -- the flat piece to the right of `d n`
  let I : ℕ → Set ℝ≥0 := fun n => {t | d n < t ∧ m (Ioc (d n) t) = 0}
  have hI : ∀ n, m (I n) = 0 := fun n => by
    have hsub : I n ⊆ (⋃ k, ⋃ _ : d k ∈ I n, Ioc (d n) (d k)) ∪ {t ∈ I n | ∀ t' ∈ I n, t' ≤ t} := by
      intro t ht
      by_cases hmax : ∀ t' ∈ I n, t' ≤ t
      · exact Or.inr ⟨ht, hmax⟩
      · push Not at hmax
        obtain ⟨t', ht', htt'⟩ := hmax
        obtain ⟨k, hk, hk'⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
          (nonempty_Ioo.2 htt')
        refine Or.inl (mem_iUnion₂.2 ⟨k, ⟨ht.1.trans hk, ?_⟩, ht.1, hk.le⟩)
        exact measure_mono_null (Ioc_subset_Ioc_right hk'.le) ht'.2
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · exact measure_iUnion_null fun k => measure_iUnion_null fun hk => hk.2
    · refine Set.Subsingleton.measure_zero (fun a ha b hb => ?_) m
      exact le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)
  have hall : ∀ᵐ t ∂m, ∀ n, t ∉ I n :=
    ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (hI n)
  filter_upwards [hall] with t ht
  have hy : ((m (Iic t)).toNNReal : ℝ≥0∞) = m (Iic t) := ENNReal.coe_toNNReal (hfin t)
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) hy.le) ?_
  refine le_csInf ⟨t, hy.le⟩ fun s hs => le_of_not_gt fun hst => ?_
  obtain ⟨n, hn, hn'⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hst)
  refine ht n ⟨hn', ?_⟩
  have h1 : m (Iic t) ≤ m (Iic (d n)) := by
    rw [← hy]
    exact (show _ ≤ m (Iic s) from hs).trans (measure_mono (Iic_subset_Iic.2 hn.le))
  rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.2 hn'.le) nullMeasurableSet_Iic (hfin _)]
  exact tsub_eq_zero_of_le h1

end Cumulative

/-! ### A kernel of diffuse measures -/

section Coding

variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]

/-- **Coding by the Lebesgue measure.** Let `κ_a` be diffuse measures on an uncountable standard
Borel space, σ-finite in a way that is measurable in `a`: `κ_a {x | s(a, x) ≤ n} < ∞`. Then
there are jointly measurable maps `u`, `v`, inverse to each other almost everywhere, that carry
`κ_a` to the Lebesgue measure of `[0, κ_a(X))` and back. -/
theorem exists_coding (hX : ¬ Countable X) (κ : Kernel A X) [IsSFiniteKernel κ]
    (hκ : ∀ a, NullSingletonClass (κ a)) {s : A × X → ℕ} (hs : Measurable s)
    (hsκ : ∀ a n, κ a {x | s (a, x) ≤ n} ≠ ∞) :
    ∃ (u : A × X → ℝ≥0) (v : A × ℝ≥0 → X), Measurable u ∧ Measurable v ∧
      (∀ a, (κ a).map (fun x => u (a, x)) =
        nnvolume.restrict {y : ℝ≥0 | (y : ℝ≥0∞) < κ a univ}) ∧
      ∀ a, ∀ᵐ x ∂κ a, v (a, u (a, x)) = x := by
  classical
  -- `X` is a copy of `[0, 1)`
  have hIm : MeasurableSet (Iio (1 : ℝ≥0)) := measurableSet_Iio
  have := hIm.standardBorel
  have hIc : ¬ Countable (Iio (1 : ℝ≥0)) := fun h => by
    have h0 : nnvolume (Iio (1 : ℝ≥0)) = 0 := (countable_coe_iff.1 h).measure_zero _
    rw [measure_congr Iio_ae_eq_Iic, nnvolume_Iic] at h0
    simp at h0
  let e : X ≃ᵐ Iio (1 : ℝ≥0) := PolishSpace.measurableEquivOfNotCountable hX hIc
  have : Nonempty X := ⟨e.symm ⟨0, one_pos⟩⟩
  let r : ℝ≥0 → X := fun t => if h : t ∈ Iio (1 : ℝ≥0) then e.symm ⟨t, h⟩ else Classical.arbitrary X
  have hr : Measurable r := Measurable.dite e.symm.measurable measurable_const hIm
  -- the locally finite copy of `κ` on `ℝ≥0`
  let g : A × X → ℝ≥0 := fun p => s p + e p.2
  have hg : Measurable g := (measurable_from_nat.comp hs).add
    (measurable_subtypeVal.comp (e.measurable.comp measurable_snd))
  have hfl : ∀ p, ⌊g p⌋₊ = s p := fun p =>
    (Nat.floor_eq_iff (zero_le (a := g p))).2 ⟨le_self_add, by
      exact add_lt_add_right (show (e p.2 : ℝ≥0) < 1 from (e p.2).property) _⟩
  let w : ℝ≥0 → X := fun t => r (t - ⌊t⌋₊)
  have hw : Measurable w :=
    hr.comp (measurable_id.sub (measurable_from_nat.comp Nat.measurable_floor))
  have hwg : ∀ p, w (g p) = p.2 := fun p => by
    have h1 : g p - ⌊g p⌋₊ = e p.2 := by
      rw [hfl]
      exact add_tsub_cancel_left _ _
    change r (g p - ⌊g p⌋₊) = p.2
    rw [h1]
    simp only [r, Subtype.coe_prop, dite_true, Subtype.coe_eta, MeasurableEquiv.symm_apply_apply]
  have hga : ∀ a, Measurable fun x => g (a, x) := fun a => hg.comp measurable_prodMk_left
  let m : A → Measure ℝ≥0 := fun a => (κ a).map fun x => g (a, x)
  have hmG : ∀ a t, m a (Iic t) = κ a {x | g (a, x) ≤ t} := fun a t =>
    Measure.map_apply (hga a) measurableSet_Iic
  have hfin : ∀ a t, m a (Iic t) ≠ ∞ := fun a t => by
    rw [hmG]
    refine measure_ne_top_of_subset (fun x hx => ?_) (hsκ a ⌊t⌋₊)
    have : ⌊g (a, x)⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hx
    rwa [hfl] at this
  have hna : ∀ a, NullSingletonClass (m a) := fun a => ⟨fun t => by
    rw [Measure.map_apply (hga a) (measurableSet_singleton t)]
    refine Set.Subsingleton.measure_zero (fun x hx y hy => ?_) (κ a)
    have h1 : g (a, x) = g (a, y) := (show g (a, x) = t from hx).trans hy.symm
    exact (hwg (a, x)).symm.trans ((congrArg w h1).trans (hwg (a, y)))⟩
  have hmu : ∀ a, m a univ = κ a univ := fun a => by
    rw [Measure.map_apply (hga a) MeasurableSet.univ, preimage_univ]
  have hG : Measurable fun q : A × ℝ≥0 => m q.1 (Iic q.2) := by
    simp only [hmG]
    have hS : MeasurableSet {z : (A × ℝ≥0) × X | g (z.1.1, z.2) ≤ z.1.2} :=
      measurableSet_le (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        (measurable_snd.comp measurable_fst)
    exact Kernel.measurable_kernel_prodMk_left
      (κ := κ.comap Prod.fst (measurable_fst (β := ℝ≥0))) hS
  have hGc : ∀ c, Measurable fun a => m a (Iic c) := fun c =>
    hG.comp (measurable_id.prodMk measurable_const)
  have hq : Measurable fun q : A × ℝ≥0 => cumQuantile (m q.1) q.2 := by
    refine measurable_of_Iic fun c => ?_
    have eq : (fun q : A × ℝ≥0 => cumQuantile (m q.1) q.2) ⁻¹' Iic c =
        {q | (q.2 : ℝ≥0∞) ≤ m q.1 (Iic c)} ∪ (⋃ n : ℕ, {q | (q.2 : ℝ≥0∞) ≤ m q.1 (Iic n)})ᶜ := by
      ext q
      simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq, mem_compl_iff, mem_iUnion]
      by_cases h : ∃ t, (q.2 : ℝ≥0∞) ≤ m q.1 (Iic t)
      · rw [cumQuantile_le_iff (hfin q.1) h]
        obtain ⟨t, ht⟩ := h
        obtain ⟨n, hn⟩ := exists_nat_ge t
        exact ⟨Or.inl, fun h' => h'.resolve_right fun h'' =>
          h'' ⟨n, ht.trans (measure_mono (Iic_subset_Iic.2 hn))⟩⟩
      · have h0 : {t | (q.2 : ℝ≥0∞) ≤ m q.1 (Iic t)} = ∅ :=
          eq_empty_of_forall_notMem fun t ht => h ⟨t, ht⟩
        refine ⟨fun _ => Or.inr fun ⟨n, hn⟩ => h ⟨n, hn⟩, fun _ => ?_⟩
        rw [cumQuantile, h0, NNReal.sInf_empty]
        exact zero_le
    rw [eq]
    have h1 : ∀ c, MeasurableSet {q : A × ℝ≥0 | (q.2 : ℝ≥0∞) ≤ m q.1 (Iic c)} := fun c =>
      measurableSet_le measurable_snd.coe_nnreal_ennreal ((hGc c).comp measurable_fst)
    exact (h1 c).union (MeasurableSet.iUnion fun n : ℕ => h1 n).compl
  refine ⟨fun p => (m p.1 (Iic (g p))).toNNReal, fun q => w (cumQuantile (m q.1) q.2),
    (hG.comp (measurable_fst.prodMk hg)).ennreal_toNNReal, hw.comp hq, fun a => ?_, fun a => ?_⟩
  · have hGa : Measurable fun t => (m a (Iic t)).toNNReal :=
      (hG.comp measurable_prodMk_left).ennreal_toNNReal
    have := hna a
    rw [← hmu a, ← map_measure_Iic (hfin a)]
    exact (Measure.map_map hGa (hga a)).symm
  · have := hna a
    have h1 : ∀ᵐ x ∂κ a, cumQuantile (m a) (m a (Iic (g (a, x)))).toNNReal = g (a, x) :=
      ae_of_ae_map (hga a).aemeasurable (ae_cumQuantile (hfin a))
    filter_upwards [h1] with x hx
    rw [hx, hwg]

omit [StandardBorelSpace X] in
theorem measure_spanningSetsIndex_le_ne_top (μ : Measure X) [SigmaFinite μ] (n : ℕ) :
    μ {x | spanningSetsIndex μ x ≤ n} ≠ ∞ :=
  measure_ne_top_of_subset (fun x hx => mem_spanningSets_of_index_le μ x hx)
    (measure_spanningSets_lt_top μ n).ne

/-- **Two kernels of diffuse measures with the same total masses are isomorphic**, by a jointly
measurable family of bijections. -/
theorem exists_measurableEquiv_map_kernel (hX : ¬ Countable X) (hY : ¬ Countable Y)
    {κ : Kernel A X} [IsSFiniteKernel κ] {ρ : Kernel A Y} [IsSFiniteKernel ρ]
    {μ : Measure X} [SFinite μ] [NullSingletonClass μ] {μ' : Measure Y} [SFinite μ']
    [NullSingletonClass μ'] (hκ : ∀ a, κ a ≪ μ) (hρ : ∀ a, ρ a ≪ μ')
    {s : A × X → ℕ} (hs : Measurable s) (hsκ : ∀ a n, κ a {x | s (a, x) ≤ n} ≠ ∞)
    {s' : A × Y → ℕ} (hs' : Measurable s') (hsρ : ∀ a n, ρ a {y | s' (a, y) ≤ n} ≠ ∞)
    (h : ∀ a, κ a univ = ρ a univ) :
    ∃ T : A × X ≃ᵐ A × Y, (∀ p, (T p).1 = p.1) ∧
      ∀ a, (κ a).map (fun x => (T (a, x)).2) = ρ a := by
  obtain ⟨u, v, hu, hv, huκ, hvu⟩ := exists_coding hX κ
    (fun a => ⟨fun x => hκ a (measure_singleton x)⟩) hs hsκ
  obtain ⟨u', v', hu', hv', huρ, hvu'⟩ := exists_coding hY ρ
    (fun a => ⟨fun x => hρ a (measure_singleton x)⟩) hs' hsρ
  have hua : ∀ a, Measurable fun x => u (a, x) := fun a => hu.comp measurable_prodMk_left
  have hua' : ∀ a, Measurable fun y => u' (a, y) := fun a => hu'.comp measurable_prodMk_left
  have hva' : ∀ a, Measurable fun y => v' (a, y) := fun a => hv'.comp measurable_prodMk_left
  have hlam : ∀ a, (ρ a).map (fun y => u' (a, y)) = (κ a).map (fun x => u (a, x)) := fun a => by
    rw [huκ, huρ, h]
  have huv' : ∀ a, ∀ᵐ x ∂κ a, u' (a, v' (a, u (a, x))) = u (a, x) := fun a => by
    refine ae_of_ae_map (p := fun z => u' (a, v' (a, z)) = z) (hua a).aemeasurable ?_
    rw [← hlam]
    refine (ae_map_iff (hua' a).aemeasurable
      (measurableSet_eq_fun ((hua' a).comp (hva' a)) measurable_id)).2 ?_
    filter_upwards [hvu' a] with y hy
    simp only [Function.comp_apply, hy, id]
  have k1 : ∀ a, (κ a).map (fun x => v' (a, u (a, x))) = ρ a := fun a => by
    have e : (fun x => v' (a, u (a, x))) = (fun z => v' (a, z)) ∘ fun x => u (a, x) := rfl
    rw [e, ← Measure.map_map (hva' a) (hua a), ← hlam, Measure.map_map (hva' a) (hua' a)]
    exact (Measure.map_congr (hvu' a)).trans Measure.map_id
  have k2 : ∀ a, ∀ᵐ x ∂κ a, v (a, u' (a, v' (a, u (a, x)))) = x := fun a => by
    filter_upwards [huv' a, hvu a] with x hx hx'
    rw [hx, hx']
  obtain ⟨T, h1, -, h3⟩ := exists_measurableEquiv_of_ae_leftInverse hX hY
    (κ := fun a => κ a) (ρ := fun a => ρ a) hκ hρ
    (u := fun p => v' (p.1, u p)) (v := fun q => v (q.1, u' q))
    (hv'.comp (measurable_fst.prodMk hu)) (hv.comp (measurable_fst.prodMk hu')) k1 k2
  exact ⟨T, h1, h3⟩

/-- **A family of densities of the right mass is realised by a family of bijections.** `ν` is a
σ-finite diffuse measure on a standard Borel space, `J : A × X → ℝ≥0` is measurable and
`∫ J(a, x) ν(dx) = ν(X)` for every `a`, finite or not. There is a bijection of `A × X`, measurable
both ways, that keeps `a` and carries `J(a, ·) ν` to `ν`. -/
theorem exists_measurableEquiv_map_withDensity {ν : Measure X} [SigmaFinite ν]
    [NullSingletonClass ν] {J : A × X → ℝ≥0} (hJ : Measurable J)
    (h : ∀ a, ∫⁻ x, J (a, x) ∂ν = ν univ) :
    ∃ T : A × X ≃ᵐ A × X, (∀ p, (T p).1 = p.1) ∧
      ∀ a, (ν.withDensity fun x => (J (a, x) : ℝ≥0∞)).map (fun x => (T (a, x)).2) = ν := by
  by_cases hX : Countable X
  · have h0 : ν = 0 := Measure.measure_univ_eq_zero.1 ((countable_univ (α := X)).measure_zero ν)
    subst h0
    exact ⟨MeasurableEquiv.refl _, fun _ => rfl, fun a => by simp⟩
  have hJ' : Measurable (Function.uncurry fun (a : A) (x : X) => (J (a, x) : ℝ≥0∞)) :=
    hJ.coe_nnreal_ennreal
  set κ : Kernel A X := (Kernel.const A ν).withDensity fun a x => (J (a, x) : ℝ≥0∞) with hκ
  have : IsSFiniteKernel κ := Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.coe_ne_top
  have hκa : ∀ a, κ a = ν.withDensity fun x => (J (a, x) : ℝ≥0∞) := fun a => by
    rw [hκ, Kernel.withDensity_apply _ hJ', Kernel.const_apply]
  have hspan := measure_spanningSetsIndex_le_ne_top ν
  have hidx : Measurable (spanningSetsIndex ν) := measurableSet_spanningSetsIndex ν
  have hfin : ∀ a n, κ a {x | max (spanningSetsIndex ν x) ⌈J (a, x)⌉₊ ≤ n} ≠ ∞ := fun a n => by
    have hS : MeasurableSet {x | max (spanningSetsIndex ν x) ⌈J (a, x)⌉₊ ≤ n} :=
      measurableSet_le (hidx.max (Nat.measurable_ceil.comp (hJ.comp measurable_prodMk_left)))
        measurable_const
    rw [hκa, withDensity_apply _ hS]
    refine ((setLIntegral_mono (g := fun _ => (n : ℝ≥0∞)) measurable_const fun x hx => ?_).trans_lt
      ?_).ne
    · have : J (a, x) ≤ n := Nat.ceil_le.1 ((le_max_right _ _).trans hx)
      exact_mod_cast this
    · rw [setLIntegral_const]
      refine ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (lt_top_iff_ne_top.2 ?_)
      exact measure_ne_top_of_subset (fun x hx =>
        (le_max_left (spanningSetsIndex ν x) ⌈J (a, x)⌉₊).trans hx) (hspan n)
  obtain ⟨T, h1, h2⟩ := exists_measurableEquiv_map_kernel hX hX (κ := κ) (ρ := Kernel.const A ν)
    (μ := ν) (μ' := ν) (fun a => hκa a ▸ withDensity_absolutelyContinuous _ _)
    (fun a => by rw [Kernel.const_apply]) (s := fun p => max (spanningSetsIndex ν p.2) ⌈J p⌉₊)
    ((hidx.comp measurable_snd).max (Nat.measurable_ceil.comp hJ)) hfin
    (s' := fun p => spanningSetsIndex ν p.2) (hidx.comp measurable_snd)
    (fun a n => by simpa using hspan n)
    (fun a => by rw [hκa, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h a,
      Kernel.const_apply])
  exact ⟨T, h1, fun a => by rw [← hκa]; exact h2 a⟩

/-- **The isomorphism theorem**: two σ-finite diffuse measures with the same total mass, on
uncountable standard Borel spaces, are carried one to the other by a bimeasurable bijection. For an
infinite mass, this is the isomorphism with `(ℝ≥0, ds)`. -/
theorem exists_measurableEquiv_map_eq (hX : ¬ Countable X) (hY : ¬ Countable Y) {μ : Measure X}
    [SigmaFinite μ] [NullSingletonClass μ] {ν : Measure Y} [SigmaFinite ν] [NullSingletonClass ν]
    (h : μ univ = ν univ) : ∃ e : X ≃ᵐ Y, μ.map e = ν := by
  obtain ⟨T, h1, h2⟩ := exists_measurableEquiv_map_kernel (A := Unit) hX hY
    (κ := Kernel.const Unit μ) (ρ := Kernel.const Unit ν) (μ := μ) (μ' := ν)
    (fun a => by rw [Kernel.const_apply]) (fun a => by rw [Kernel.const_apply])
    (s := fun p => spanningSetsIndex μ p.2)
    ((measurableSet_spanningSetsIndex μ).comp measurable_snd)
    (fun a n => by simpa using measure_spanningSetsIndex_le_ne_top μ n)
    (s' := fun p => spanningSetsIndex ν p.2)
    ((measurableSet_spanningSetsIndex ν).comp measurable_snd)
    (fun a n => by simpa using measure_spanningSetsIndex_le_ne_top ν n)
    (fun a => by simpa using h)
  refine ⟨MeasurableEquiv.punitProd.symm.trans (T.trans MeasurableEquiv.punitProd), ?_⟩
  exact (Kernel.const_apply μ () ▸ h2 ()).trans (Kernel.const_apply ν ())

end Coding

end MeasureTheory
