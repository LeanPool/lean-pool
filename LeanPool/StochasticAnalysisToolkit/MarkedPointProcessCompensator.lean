/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
public import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Compensators of marked point processes (Jacod 1975)

A finite measure `G` on `[0, ∞] × E` (the law of the next point `(T, Z)`, with `T = ∞` when there
is no next point) has the *hazard measure*

`L_G(dt, dz) = 1{t < ∞} G(dt, dz) / G([t, ∞] × E)` (`markedHazard`).

This file proves the two deterministic facts behind Jacod's explicit compensator of a marked
point process, and their probabilistic versions with Mathlib's `condDistrib`.

* `lintegral_lintegral_markedHazard`: for every measurable `f ≥ 0` and every `c`,
  `∫ G(dp) ∫_{(c, p₁] × E} f dL_G = ∫_{(c, ∞) × E} f dG`. This is the compensator identity of a
  single point: under `G`, the random measure `1{c < t ≤ T} L_G(dt, dz)` is the compensator of
  `δ_{(T, Z)} 1{T < ∞}`.
* `restrict_eq_of_markedHazard_eq`: the hazard measure determines `G` on `[0, ∞) × E`, given
  the total mass. The proof is a Gronwall argument on the survival functions
  `t ↦ G([t, ∞] × E)`, which solve the same Volterra equation `S(t) = m - ∫_{[0, t)} S dL`.
* `lintegral_dirac_eq_lintegral_markedHazard`: for a history `Y`, a next point `W` with
  `τ(Y) < W₁` or `W₁ = ∞` almost surely, and `G = condDistrib W Y P`, every measurable
  `h ≥ 0` satisfies `E[h(Y, W) 1{W₁ < ∞}] = E ∫_{(τ(Y), W₁] × E} h(Y, ·) dL_{G(Y)}`.
* `lintegral_mppCounting_eq_lintegral_mppCompensator`: for a marked point process
  `0 = T₀ ≤ T₁ ≤ ⋯` (strictly increasing while finite) with marks `Zₙ` and histories
  `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}`, the compensator
  `ν(dt, dz) = ∑ₙ 1{Tₙ < t ≤ Tₙ₊₁} Gₙ(Yₙ; dt, dz) / Gₙ(Yₙ; [t, ∞] × E)`, `Gₙ` the conditional
  law of `(Tₙ₊₁, Zₙ₊₁)` given `Yₙ`, satisfies `E ∫ H dξ = E ∫ H dν` for
  `H(ω, t, z) = ∑ₙ 1{Tₙ < t ≤ Tₙ₊₁} hₙ(Yₙ(ω), t, z)`, where `ξ = ∑ₙ δ_{(Tₙ₊₁, Zₙ₊₁)} 1{Tₙ₊₁ < ∞}`
  is the counting measure. These integrands generate the predictable σ-algebra of the
  process (Jacod 1975, Lemma 3.3, proved in `MarkedPointProcessPredictable`).
* `map_mppHist_eq_of_markedHazard_eq`: uniqueness: two laws of the same
  marked point process with the same initial law, marks `Zₙ₊₁ = z₀` when `Tₙ₊₁ = ∞`, and the same
  hazard kernels (the compensator written as a functional of the history) have the same
  finite-dimensional laws `(Tᵢ, Zᵢ)_{i ≤ n}` for every `n`.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (Proposition 3.1 for the explicit compensator, Theorem 3.4 for
  uniqueness).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace ProbabilityTheory.MarkedPointProcess

variable {E : Type*} [MeasurableSpace E]

/-! ### Hazard measure of a law on `[0, ∞] × E` -/

/-- The density `1{t < ∞} / G([t, ∞] × E)` of the hazard measure with respect to `G`. -/
noncomputable def markedHazardDensity (G : Measure (ℝ≥0∞ × E)) (q : ℝ≥0∞ × E) : ℝ≥0∞ :=
  (Iio ⊤ ×ˢ univ : Set (ℝ≥0∞ × E)).indicator (fun q => (G (Ici q.1 ×ˢ univ))⁻¹) q

/-- The hazard measure `L_G(dt, dz) = 1{t < ∞} G(dt, dz) / G([t, ∞] × E)`. -/
noncomputable def markedHazard (G : Measure (ℝ≥0∞ × E)) : Measure (ℝ≥0∞ × E) :=
  G.withDensity (markedHazardDensity G)

/-- The survival function `t ↦ G([t, ∞] × E)` is antitone. -/
theorem antitone_markedSurvival (G : Measure (ℝ≥0∞ × E)) :
    Antitone fun t : ℝ≥0∞ => G (Ici t ×ˢ univ) :=
  fun _ _ hst => measure_mono (prod_mono (Ici_subset_Ici.2 hst) subset_rfl)

theorem measurable_markedSurvival (G : Measure (ℝ≥0∞ × E)) :
    Measurable fun q : ℝ≥0∞ × E => G (Ici q.1 ×ˢ univ) :=
  (antitone_markedSurvival G).measurable.comp measurable_fst

theorem measurable_markedHazardDensity (G : Measure (ℝ≥0∞ × E)) :
    Measurable (markedHazardDensity G) :=
  (measurable_markedSurvival G).inv.indicator (measurableSet_Iio.prod MeasurableSet.univ)

/-- `G`-almost every point `q` has `G([q₁, ∞] × E) > 0`. -/
theorem ae_markedSurvival_ne_zero (G : Measure (ℝ≥0∞ × E)) :
    ∀ᵐ q ∂G, G (Ici q.1 ×ˢ univ) ≠ 0 := by
  set U := {t : ℝ≥0∞ | G (Ici t ×ˢ (univ : Set E)) = 0} with hUdef
  have hU : ∀ s t, s ≤ t → s ∈ U → t ∈ U := fun s t hst hs =>
    le_antisymm (le_of_le_of_eq (antitone_markedSurvival G hst) hs) zero_le
  suffices h : G (U ×ˢ univ) = 0 by
    rw [ae_iff]
    exact measure_mono_null (fun q hq => mem_prod.2 ⟨not_not.1 hq, mem_univ _⟩) h
  rcases U.eq_empty_or_nonempty with hU0 | ⟨u, hu⟩
  · simp [hU0]
  by_cases ht0 : sInf U ∈ U
  · exact measure_mono_null (prod_mono (fun t ht => sInf_le ht) subset_rfl) ht0
  · have hlt : sInf U < ⊤ := by
      refine lt_top_iff_ne_top.2 fun htop => ht0 ?_
      have : u = ⊤ := top_le_iff.1 (htop ▸ sInf_le hu)
      rw [htop, ← this]
      exact hu
    obtain ⟨v, -, hv, hvlim⟩ := exists_seq_strictAnti_tendsto' hlt
    have hvU : ∀ n, v n ∈ U := fun n => by
      obtain ⟨w, hw, hwlt⟩ := sInf_lt_iff.1 (hv n).1
      exact hU w (v n) hwlt.le hw
    have hsub : U ×ˢ (univ : Set E) ⊆ ⋃ n, Ici (v n) ×ˢ univ := by
      rintro ⟨t, z⟩ ⟨ht, -⟩
      have h0t : sInf U < t := lt_of_le_of_ne (sInf_le ht) fun h => ht0 (h ▸ ht)
      obtain ⟨n, hn⟩ := (hvlim.eventually (gt_mem_nhds h0t)).exists
      exact mem_iUnion.2 ⟨n, ⟨le_of_lt hn, mem_univ _⟩⟩
    exact measure_mono_null hsub (measure_iUnion_null hvU)

/-- `G` on `[0, ∞) × E` is the survival function times the hazard measure. -/
theorem withDensity_markedSurvival_markedHazard (G : Measure (ℝ≥0∞ × E)) [IsFiniteMeasure G] :
    (markedHazard G).withDensity (fun q => G (Ici q.1 ×ˢ univ)) =
      G.restrict (Iio ⊤ ×ˢ univ) := by
  rw [markedHazard, ← withDensity_mul _ (measurable_markedHazardDensity G)
    (measurable_markedSurvival G), ← withDensity_indicator_one
    (measurableSet_Iio.prod MeasurableSet.univ)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_markedSurvival_ne_zero G] with q hq
  simp only [Pi.mul_apply, markedHazardDensity, indicator_apply]
  split_ifs
  · exact ENNReal.inv_mul_cancel hq (measure_ne_top _ _)
  · simp

/-- **Compensator identity for one point.** For a finite measure `G` on `[0, ∞] × E`, every
`c` and every measurable `f ≥ 0`, `∫ G(dp) ∫_{(c, p₁] × E} f dL_G = ∫_{(c, ∞) × E} f dG`. -/
theorem lintegral_lintegral_markedHazard (G : Measure (ℝ≥0∞ × E)) [IsFiniteMeasure G]
    (c : ℝ≥0∞) {f : ℝ≥0∞ × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, ∫⁻ q, (Ioc c p.1 ×ˢ univ).indicator f q ∂(markedHazard G) ∂G =
      ∫⁻ q, (Ioo c ⊤ ×ˢ univ).indicator f q ∂G := by
  have hd := measurable_markedHazardDensity G
  set a : ℝ≥0∞ × E → ℝ≥0∞ :=
    (Ioo c ⊤ ×ˢ univ).indicator (fun q => markedHazardDensity G q * f q) with ha_def
  have ha : Measurable a := (hd.mul hf).indicator (measurableSet_Ioo.prod MeasurableSet.univ)
  have h1 : ∀ p : ℝ≥0∞ × E, ∫⁻ q, (Ioc c p.1 ×ˢ univ).indicator f q ∂(markedHazard G) =
      ∫⁻ q, {x : (ℝ≥0∞ × E) × (ℝ≥0∞ × E) | x.2.1 ≤ x.1.1}.indicator (fun x => a x.2)
        (p, q) ∂G := by
    intro p
    rw [markedHazard, lintegral_withDensity_eq_lintegral_mul _ hd
      (hf.indicator (measurableSet_Ioc.prod MeasurableSet.univ))]
    refine lintegral_congr fun q => ?_
    simp only [Pi.mul_apply, indicator_apply, mem_prod, mem_Ioc, mem_Ioo, mem_univ, and_true,
      mem_ofPred_eq, ha_def, markedHazardDensity, mem_Iio]
    by_cases h1 : c < q.1 <;> by_cases h2 : q.1 ≤ p.1 <;> by_cases h3 : q.1 < ⊤ <;>
      simp [h1, h2, h3]
  have hmeas : Measurable fun x : (ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
      {x : (ℝ≥0∞ × E) × (ℝ≥0∞ × E) | x.2.1 ≤ x.1.1}.indicator (fun x => a x.2) x :=
    (ha.comp measurable_snd).indicator (measurableSet_le (by fun_prop) (by fun_prop))
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun p q => {x : (ℝ≥0∞ × E) × (ℝ≥0∞ × E) |
      x.2.1 ≤ x.1.1}.indicator (fun x => a x.2) (p, q)) hmeas.aemeasurable]
  have h2 : ∀ q : ℝ≥0∞ × E, ∫⁻ p, {x : (ℝ≥0∞ × E) × (ℝ≥0∞ × E) | x.2.1 ≤ x.1.1}.indicator
      (fun x => a x.2) (p, q) ∂G = a q * G (Ici q.1 ×ˢ univ) := by
    intro q
    rw [← lintegral_indicator_const (measurableSet_Ici.prod MeasurableSet.univ)]
    refine lintegral_congr fun p => ?_
    simp only [indicator_apply, mem_ofPred_eq, mem_prod, mem_Ici, mem_univ, and_true]
  simp_rw [h2]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_markedSurvival_ne_zero G] with q hq
  simp only [ha_def, markedHazardDensity, indicator_apply, mem_prod, mem_Ioo, mem_univ, and_true,
    mem_Iio]
  by_cases h1 : c < q.1 ∧ q.1 < ⊤
  · simp only [h1, and_self, ite_true]
    rw [mul_right_comm, ENNReal.inv_mul_cancel hq (measure_ne_top _ _), one_mul]
  · simp only [h1, ite_false, zero_mul]

/-- `G([a, b) × E) = ∫_{[a, b) × E} G([t, ∞] × E) L_G(dt, dz)`. -/
theorem measure_Ico_prod_eq_lintegral_markedHazard (G : Measure (ℝ≥0∞ × E))
    [IsFiniteMeasure G] (a b : ℝ≥0∞) :
    G (Ico a b ×ˢ univ) =
      ∫⁻ q in Ico a b ×ˢ univ, G (Ici q.1 ×ˢ univ) ∂(markedHazard G) := by
  have hm : MeasurableSet (Ico a b ×ˢ (univ : Set E)) := measurableSet_Ico.prod MeasurableSet.univ
  rw [← withDensity_apply _ hm, withDensity_markedSurvival_markedHazard,
    Measure.restrict_apply hm, inter_eq_left.2]
  exact prod_mono (fun t ht => lt_of_lt_of_le ht.2 le_top) subset_rfl

/-- `G([a, ∞] × E) = G([a, b) × E) + G([b, ∞] × E)` for `a ≤ b`. -/
theorem markedSurvival_eq_add (G : Measure (ℝ≥0∞ × E)) {a b : ℝ≥0∞} (hab : a ≤ b) :
    G (Ici a ×ˢ univ) = G (Ico a b ×ˢ univ) + G (Ici b ×ˢ univ) := by
  rw [← measure_union ((disjoint_left.2 fun t (ht : t ∈ Ico a b) (ht' : t ∈ Ici b) =>
    not_le.2 ht.2 ht').set_prod_left _ _)
    (measurableSet_Ici.prod MeasurableSet.univ), ← union_prod, Ico_union_Ici_eq_Ici hab]

/-- **Uniqueness of the law on finite times.** Two finite measures on `[0, ∞] × E` with the
same total mass and the same hazard measure agree on `[0, ∞) × E`. -/
theorem restrict_eq_of_markedHazard_eq {G G' : Measure (ℝ≥0∞ × E)} [IsFiniteMeasure G]
    [IsFiniteMeasure G'] (hmass : G univ = G' univ) (hL : markedHazard G = markedHazard G') :
    G.restrict (Iio ⊤ ×ˢ univ) = G'.restrict (Iio ⊤ ×ˢ univ) := by
  set F : ℝ≥0∞ → ℝ≥0∞ := fun t => G (Ici t ×ˢ univ) with hFdef
  set F' : ℝ≥0∞ → ℝ≥0∞ := fun t => G' (Ici t ×ˢ univ) with hF'def
  set L := markedHazard G with hLdef
  suffices hFF : F = F' by
    rw [← withDensity_markedSurvival_markedHazard G, ← withDensity_markedSurvival_markedHazard G',
      ← hL]
    exact congrArg _ (funext fun q => congrFun hFF q.1)
  have hFm : Measurable F := (antitone_markedSurvival G).measurable
  have hF'm : Measurable F' := (antitone_markedSurvival G').measurable
  set δ : ℝ≥0∞ → ℝ≥0∞ := fun t => (F t - F' t) + (F' t - F t) with hδdef
  have hδ0 : ∀ t, δ t = 0 → F t = F' t := fun t ht => by
    simp only [δ, add_eq_zero, tsub_eq_zero_iff_le] at ht
    exact le_antisymm ht.1 ht.2
  have hδeq : ∀ t, F t = F' t → δ t = 0 := fun t ht => by simp [δ, ht]
  have hδm : Measurable δ := (hFm.sub hF'm).add (hF'm.sub hFm)
  have hδle : ∀ t, δ t ≤ G univ + G' univ := fun t =>
    add_le_add (tsub_le_self.trans (measure_mono (subset_univ _)))
      (tsub_le_self.trans (measure_mono (subset_univ _)))
  -- the Volterra equation for both survival functions
  have hX : ∀ s t, s ≤ t → F s = F' s →
      δ t ≤ 2 * ∫⁻ q in Ico s t ×ˢ univ, δ q.1 ∂L := by
    intro s t hst hs
    set X := G (Ico s t ×ˢ univ)
    set X' := G' (Ico s t ×ˢ univ)
    have hFt : F t = F s - X :=
      ENNReal.eq_sub_of_add_eq (measure_ne_top _ _)
        (by rw [add_comm]; exact (markedSurvival_eq_add G hst).symm)
    have hF't : F' t = F s - X' :=
      ENNReal.eq_sub_of_add_eq (measure_ne_top _ _)
        (by rw [add_comm, hs]; exact (markedSurvival_eq_add G' hst).symm)
    have hXL : X = ∫⁻ q in Ico s t ×ˢ univ, F q.1 ∂L :=
      measure_Ico_prod_eq_lintegral_markedHazard G s t
    have hX'L : X' = ∫⁻ q in Ico s t ×ˢ univ, F' q.1 ∂L := by
      rw [hL]
      exact measure_Ico_prod_eq_lintegral_markedHazard G' s t
    have h1 : F t - F' t ≤ ∫⁻ q in Ico s t ×ˢ univ, δ q.1 ∂L := by
      rw [hFt, hF't, tsub_le_iff_left]
      refine (tsub_le_tsub_add_tsub (b := X')).trans (add_le_add le_rfl ?_)
      rw [hXL, hX'L]
      refine (lintegral_sub_le _ _ (hFm.comp measurable_fst)).trans (lintegral_mono fun q => ?_)
      exact le_add_self
    have h2 : F' t - F t ≤ ∫⁻ q in Ico s t ×ˢ univ, δ q.1 ∂L := by
      rw [hFt, hF't, tsub_le_iff_left]
      refine (tsub_le_tsub_add_tsub (b := X)).trans (add_le_add le_rfl ?_)
      rw [hXL, hX'L]
      refine (lintegral_sub_le _ _ (hF'm.comp measurable_fst)).trans (lintegral_mono fun q => ?_)
      exact le_self_add
    calc δ t ≤ ∫⁻ q in Ico s t ×ˢ univ, δ q.1 ∂L + ∫⁻ q in Ico s t ×ˢ univ, δ q.1 ∂L :=
          add_le_add h1 h2
      _ = 2 * ∫⁻ q in Ico s t ×ˢ univ, δ q.1 ∂L := (two_mul _).symm
  -- first time where the survival functions differ
  by_contra hne
  set S := {t | δ t ≠ 0} with hSdef
  have hS : S.Nonempty := by
    by_contra h
    refine hne (funext fun t => hδ0 t ?_)
    by_contra ht
    exact h ⟨t, ht⟩
  set t₀ := sInf S with ht₀def
  have hbelow : ∀ t, t < t₀ → F t = F' t := fun t ht =>
    hδ0 t (by by_contra h; exact (sInf_le (show t ∈ S from h)).not_gt ht)
  have hstar : F t₀ = F' t₀ := by
    rcases eq_or_ne t₀ 0 with h0 | h0
    · simp only [F, F', h0, ← bot_eq_zero, Ici_bot, univ_prod_univ, hmass]
    obtain ⟨u, hu_mono, hu, hulim⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 h0)
    have hinter : ∀ (M : Measure (ℝ≥0∞ × E)),
        ⋂ n, Ici (u n) ×ˢ (univ : Set E) = Ici t₀ ×ˢ univ := by
      intro M
      ext ⟨t, z⟩
      simp only [mem_iInter, mem_prod, mem_Ici, mem_univ, and_true]
      exact ⟨fun h => le_of_tendsto' hulim h, fun h n => (hu n).2.le.trans h⟩
    have hanti : Antitone fun n => Ici (u n) ×ˢ (univ : Set E) :=
      fun m n hmn => prod_mono (Ici_subset_Ici.2 (hu_mono.monotone hmn)) subset_rfl
    have hm : ∀ n, NullMeasurableSet (Ici (u n) ×ˢ (univ : Set E)) G :=
      fun n => (measurableSet_Ici.prod MeasurableSet.univ).nullMeasurableSet
    have hm' : ∀ n, NullMeasurableSet (Ici (u n) ×ˢ (univ : Set E)) G' :=
      fun n => (measurableSet_Ici.prod MeasurableSet.univ).nullMeasurableSet
    have h1 := tendsto_measure_iInter_atTop hm hanti ⟨0, measure_ne_top _ _⟩
    have h2 := tendsto_measure_iInter_atTop hm' hanti ⟨0, measure_ne_top _ _⟩
    rw [hinter G] at h1 h2
    have hcomp : (G ∘ fun n => Ici (u n) ×ˢ (univ : Set E)) =
        (G' ∘ fun n => Ici (u n) ×ˢ (univ : Set E)) :=
      funext fun n => hbelow (u n) (hu n).2
    rw [hcomp] at h1
    exact tendsto_nhds_unique h1 h2
  have ht₀S : t₀ ∉ S := fun h => h (hδeq t₀ hstar)
  have ht₀top : t₀ < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    obtain ⟨s, hs⟩ := hS
    have : s = ⊤ := top_le_iff.1 (htop ▸ sInf_le hs)
    exact ht₀S (htop ▸ this ▸ hs)
  -- a right neighbourhood of `t₀` of finite hazard
  have hfin : ∃ s₀, t₀ < s₀ ∧ L (Ioo t₀ s₀ ×ˢ univ) ≠ ⊤ := by
    by_cases hpos : ∃ s₀, t₀ < s₀ ∧ F s₀ ≠ 0
    · obtain ⟨s₀, hs₀, hFs₀⟩ := hpos
      refine ⟨s₀, hs₀, ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hFs₀)
        (measure_ne_top G (Ioo t₀ s₀ ×ˢ univ))) ?_⟩
      rw [hLdef, markedHazard, withDensity_apply _ (measurableSet_Ioo.prod MeasurableSet.univ),
        ← setLIntegral_const]
      refine setLIntegral_mono measurable_const fun q hq => ?_
      simp only [markedHazardDensity, indicator_apply]
      split_ifs
      · exact ENNReal.inv_le_inv.2 (antitone_markedSurvival G (le_of_lt hq.1.2))
      · exact zero_le
    · simp only [not_exists, not_and, not_not] at hpos
      refine ⟨⊤, ht₀top, ne_top_of_le_ne_top ENNReal.zero_ne_top (le_of_eq ?_)⟩
      refine withDensity_absolutelyContinuous _ _ ?_
      obtain ⟨v, -, hv, hvlim⟩ := exists_seq_strictAnti_tendsto' ht₀top
      refine measure_mono_null (t := ⋃ n, Ici (v n) ×ˢ univ) ?_
        (measure_iUnion_null fun n => hpos (v n) (hv n).1)
      rintro ⟨t, z⟩ ⟨ht, -⟩
      obtain ⟨n, hn⟩ := (hvlim.eventually (gt_mem_nhds ht.1)).exists
      exact mem_iUnion.2 ⟨n, ⟨le_of_lt hn, mem_univ _⟩⟩
  obtain ⟨s₀, hs₀, hLs₀⟩ := hfin
  obtain ⟨v, hv_anti, hv, hvlim⟩ := exists_seq_strictAnti_tendsto' hs₀
  have hLv : Tendsto (fun n => L (Ioo t₀ (v n) ×ˢ univ)) atTop (𝓝 0) := by
    have hanti : Antitone fun n => Ioo t₀ (v n) ×ˢ (univ : Set E) :=
      fun m n hmn => prod_mono (Ioo_subset_Ioo_right (hv_anti.antitone hmn)) subset_rfl
    have h := tendsto_measure_iInter_atTop (μ := L)
      (fun n => (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet) hanti
      ⟨0, ne_top_of_le_ne_top hLs₀ (measure_mono (prod_mono
        (Ioo_subset_Ioo_right (hv 0).2.le) subset_rfl))⟩
    have hempty : ⋂ n, Ioo t₀ (v n) ×ˢ (univ : Set E) = ∅ := by
      ext ⟨t, z⟩
      simp only [mem_iInter, mem_prod, mem_Ioo, mem_univ, and_true, mem_empty_iff_false,
        iff_false, not_forall]
      by_contra hc
      simp only [not_exists, not_not] at hc
      have h := hc
      exact absurd (ge_of_tendsto' hvlim fun n => (h n).2.le) (not_le.2 (h 0).1)
    rw [hempty, measure_empty] at h
    exact h
  obtain ⟨n, hn⟩ := (hLv.eventually (gt_mem_nhds
    (ENNReal.inv_pos.2 (ENNReal.ofNat_ne_top (n := 2))))).exists
  set t₁ := v n
  have ht₁ : t₀ < t₁ := (hv n).1
  obtain ⟨s, hsS, hst₁⟩ := sInf_lt_iff.1 ht₁
  have ht₀s : t₀ < s := lt_of_le_of_ne (sInf_le hsS) fun h => ht₀S (h ▸ hsS)
  set M := ⨆ t ∈ Ioo t₀ t₁, δ t with hMdef
  have hMtop : M ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (iSup₂_le fun t _ => hδle t)
  have hbound : ∀ t ∈ Ioo t₀ t₁, δ t ≤ 2 * (M * L (Ioo t₀ t₁ ×ˢ univ)) := by
    intro t ht
    refine (hX t₀ t ht.1.le hstar).trans (mul_le_mul_right ?_ _)
    calc ∫⁻ q in Ico t₀ t ×ˢ univ, δ q.1 ∂L
        ≤ ∫⁻ q in Ico t₀ t ×ˢ univ, (Ioo t₀ t₁ ×ˢ univ).indicator (fun _ => M) q ∂L := by
          refine setLIntegral_mono (measurable_const.indicator
            (measurableSet_Ioo.prod MeasurableSet.univ)) fun q hq => ?_
          rcases eq_or_ne q.1 t₀ with hq0 | hq0
          · rw [hq0, hδeq t₀ hstar]
            exact zero_le
          · have hq' : q.1 ∈ Ioo t₀ t₁ :=
              ⟨lt_of_le_of_ne hq.1.1 (Ne.symm hq0), hq.1.2.trans ht.2⟩
            rw [indicator_of_mem (mem_prod.2 ⟨hq', mem_univ _⟩)]
            exact le_iSup₂ (f := fun t (_ : t ∈ Ioo t₀ t₁) => δ t) q.1 hq'
      _ ≤ ∫⁻ q, (Ioo t₀ t₁ ×ˢ univ).indicator (fun _ => M) q ∂L := setLIntegral_le_lintegral _ _
      _ = M * L (Ioo t₀ t₁ ×ˢ univ) :=
          lintegral_indicator_const (measurableSet_Ioo.prod MeasurableSet.univ) M
  have hM0 : M = 0 := by
    by_contra hM
    have hlt : 2 * L (Ioo t₀ t₁ ×ˢ univ) < 1 := by
      calc 2 * L (Ioo t₀ t₁ ×ˢ univ) < 2 * 2⁻¹ :=
            ENNReal.mul_lt_mul_right two_ne_zero ENNReal.ofNat_ne_top hn
        _ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
    have hMM : M ≤ 2 * L (Ioo t₀ t₁ ×ˢ univ) * M := by
      refine iSup₂_le fun t ht => (hbound t ht).trans (le_of_eq ?_)
      ring
    exact absurd (hMM.trans_lt ((ENNReal.mul_lt_mul_left hM hMtop hlt).trans_le
      (one_mul M).le)) (lt_irrefl M)
  exact hsS (le_antisymm ((le_iSup₂ (f := fun t (_ : t ∈ Ioo t₀ t₁) => δ t) s
    ⟨ht₀s, hst₁⟩).trans hM0.le) zero_le)

/-- A finite measure on `[0, ∞] × E` whose points at `t = ∞` carry the mark `z₀` is determined
by its restriction to `[0, ∞) × E` and its total mass. -/
theorem eq_of_restrict_eq_of_ae_top {G G' : Measure (ℝ≥0∞ × E)} [IsFiniteMeasure G]
    [IsFiniteMeasure G'] (z₀ : E) (hmass : G univ = G' univ)
    (hfin : G.restrict (Iio ⊤ ×ˢ univ) = G'.restrict (Iio ⊤ ×ˢ univ))
    (hG : ∀ᵐ p ∂G, p.1 = ⊤ → p.2 = z₀) (hG' : ∀ᵐ p ∂G', p.1 = ⊤ → p.2 = z₀) :
    G = G' := by
  set U : Set (ℝ≥0∞ × E) := Iio ⊤ ×ˢ univ with hUdef
  have hU : MeasurableSet U := measurableSet_Iio.prod MeasurableSet.univ
  have hUc : ∀ p : ℝ≥0∞ × E, p ∉ U ↔ p.1 = ⊤ := fun p => by
    simp [U, mem_prod, lt_top_iff_ne_top]
  have hnull : ∀ M : Measure (ℝ≥0∞ × E), (∀ᵐ p ∂M, p.1 = ⊤ → p.2 = z₀) →
      ∀ s : Set (ℝ≥0∞ × E), (⊤, z₀) ∉ s → M (s \ U) = 0 := by
    intro M hM s hs
    rw [ae_iff] at hM
    refine measure_mono_null (fun p hp => ?_) hM
    simp only [mem_ofPred_eq, not_imp]
    have h1 : p.1 = ⊤ := (hUc p).1 hp.2
    refine ⟨h1, fun h2 => hs ?_⟩
    have : p = (⊤, z₀) := Prod.ext h1 h2
    exact this ▸ hp.1
  have hUG : G U = G' U := by
    rw [← Measure.restrict_apply_univ, hfin, Measure.restrict_apply_univ]
  ext s hs
  rw [← measure_inter_add_sdiff s hU, ← measure_inter_add_sdiff (μ := G') s hU,
    ← Measure.restrict_apply hs, ← Measure.restrict_apply (μ := G') hs, hfin]
  congr 1
  by_cases hz : (⊤, z₀) ∈ s
  · have hdiff : ∀ M : Measure (ℝ≥0∞ × E), [IsFiniteMeasure M] →
        (∀ᵐ p ∂M, p.1 = ⊤ → p.2 = z₀) → M (s \ U) = M univ - M U := by
      intro M _ hM
      have h0 : M (sᶜ \ U) = 0 := hnull M hM sᶜ (fun h => h hz)
      have hsplit : M (univ \ U) = M (s \ U) + M (sᶜ \ U) := by
        rw [← measure_union (disjoint_compl_right.mono sdiff_le sdiff_le)
          (hs.compl.diff hU), ← union_sdiff_distrib, union_compl_self]
      rw [h0, add_zero] at hsplit
      rw [← hsplit, measure_sdiff (subset_univ _) hU.nullMeasurableSet (measure_ne_top _ _)]
    rw [hdiff G hG, hdiff G' hG', hmass, hUG]
  · rw [hnull G hG s hz, hnull G' hG' s hz]

/-! ### Measurability of compensator integrals -/

section Kernel

variable {H : Type*} [MeasurableSpace H]

/-- The survival function `(y, t) ↦ κ(y)([t, ∞] × E)` of an s-finite kernel is measurable. -/
theorem measurable_kernel_markedSurvival
    (κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ] :
    Measurable fun x : H × ℝ≥0∞ => κ x.1 (Ici x.2 ×ˢ univ) := by
  have hm := Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst)
    (t := {w : (H × ℝ≥0∞) × (ℝ≥0∞ × E) | w.1.2 ≤ w.2.1})
    (measurableSet_le (by fun_prop) (by fun_prop))
  convert hm using 1
  funext x
  simp only [Kernel.comap_apply]
  congr 1
  ext p
  simp [mem_prod]

/-- A jointly measurable integrand gives a measurable integral against the hazard of the
history-indexed kernel. The parameter includes the time used to truncate interval integrands. -/
theorem measurable_lintegral_markedHazard_prod (κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ]
    {f : (H × ℝ≥0∞) × (ℝ≥0∞ × E) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun x : H × ℝ≥0∞ => ∫⁻ q, f (x, q) ∂markedHazard (κ x.1) := by
  have htime : Measurable fun z : (H × ℝ≥0∞) × (ℝ≥0∞ × E) => z.2.1 :=
    measurable_fst.comp measurable_snd
  have hsurvival := (measurable_kernel_markedSurvival κ).comp
    ((measurable_fst.comp measurable_fst).prodMk htime)
  have hdensity : Measurable fun z : (H × ℝ≥0∞) × (ℝ≥0∞ × E) =>
      markedHazardDensity (κ z.1.1) z.2 := by
    have hfinite := measurableSet_lt htime (measurable_const (a := (⊤ : ℝ≥0∞)))
    convert hsurvival.inv.indicator hfinite using 1
    funext z
    simp only [markedHazardDensity, indicator_apply, mem_prod, mem_Iio, mem_univ,
      and_true, mem_ofPred_eq, Function.comp_apply, Pi.inv_apply]
  convert (hdensity.mul hf).lintegral_kernel_prod_right'
    (κ := κ.comap Prod.fst measurable_fst) using 1
  funext x
  rw [Kernel.comap_apply, markedHazard]
  have hsection : Measurable (fun q => f (x, q)) := hf.comp measurable_prodMk_left
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_markedHazardDensity _) hsection

/-- For an s-finite kernel `κ`, the compensator integral
`(y, t) ↦ ∫_{(τ(y), t] × E} h(y, ·) dL_{κ(y)}` is measurable. -/
theorem measurable_lintegral_markedHazard (κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ]
    {τ : H → ℝ≥0∞} (hτ : Measurable τ) {h : H × (ℝ≥0∞ × E) → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun x : H × ℝ≥0∞ => ∫⁻ q, (Ioc (τ x.1) x.2 ×ˢ univ).indicator
      (fun q => h (x.1, q)) q ∂(markedHazard (κ x.1)) := by
  have htime : Measurable fun z : (H × ℝ≥0∞) × (ℝ≥0∞ × E) => z.2.1 :=
    measurable_fst.comp measurable_snd
  have hhistory : Measurable fun z : (H × ℝ≥0∞) × (ℝ≥0∞ × E) => z.1.1 :=
    measurable_fst.comp measurable_fst
  have hinterval := (measurableSet_lt (hτ.comp hhistory) htime).inter
    (measurableSet_le htime (measurable_snd.comp measurable_fst))
  have hf := (hh.comp (hhistory.prodMk measurable_snd)).indicator hinterval
  convert measurable_lintegral_markedHazard_prod κ hf using 1
  funext x
  refine lintegral_congr fun q => ?_
  simp only [indicator_apply, mem_prod, mem_Ioc, mem_univ, and_true, mem_inter_iff,
    mem_ofPred_eq, Function.comp_apply]

private theorem measurable_lintegral_markedHazard_nextPoint
    (κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ]
    {τ : H → ℝ≥0∞} (hτ : Measurable τ) {h : H × (ℝ≥0∞ × E) → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun x : H × (ℝ≥0∞ × E) => ∫⁻ q, (Ioc (τ x.1) x.2.1 ×ˢ univ).indicator
      (fun q => h (x.1, q)) q ∂(markedHazard (κ x.1)) := by
  have htime : Measurable fun x : H × (ℝ≥0∞ × E) => (x.1, x.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hmeasurable := (measurable_lintegral_markedHazard κ hτ hh).comp htime
  convert hmeasurable using 1
  rfl

end Kernel

/-! ### Compensator of the next point -/

section NextPoint

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace H] {P : Measure Ω}
  [StandardBorelSpace E] [Nonempty E]

/-- **Compensator of the next point.** Let `Y` be the history, `W = (S, Z)` the next point with
`τ(Y) < S` or `S = ∞` almost surely, and `G = condDistrib W Y P` its conditional law. Then for
every measurable `h ≥ 0`,
`E[h(Y, W) 1{S < ∞}] = E ∫_{(τ(Y), S] × E} h(Y, t, z) G(Y; dt, dz) / G(Y; [t, ∞] × E)`. -/
theorem lintegral_dirac_eq_lintegral_markedHazard [IsFiniteMeasure P] {Y : Ω → H}
    {W : Ω → ℝ≥0∞ × E} (hY : Measurable Y) (hW : Measurable W) {τ : H → ℝ≥0∞}
    (hτ : Measurable τ) (hsupp : ∀ᵐ ω ∂P, τ (Y ω) < (W ω).1 ∨ (W ω).1 = ⊤)
    {h : H × (ℝ≥0∞ × E) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, (Iio ⊤ ×ˢ univ).indicator (fun q => h (Y ω, q)) (W ω) ∂P =
      ∫⁻ ω, ∫⁻ q, (Ioc (τ (Y ω)) (W ω).1 ×ˢ univ).indicator (fun q => h (Y ω, q)) q
        ∂(markedHazard (condDistrib W Y P (Y ω))) ∂P := by
  set G := condDistrib W Y P
  have hcomp : P.map Y ⊗ₘ G = P.map (fun ω => (Y ω, W ω)) :=
    compProd_map_condDistrib hY.aemeasurable hW.aemeasurable
  have hYW : Measurable fun ω => (Y ω, W ω) := hY.prodMk hW
  set f : H × (ℝ≥0∞ × E) → ℝ≥0∞ := fun x => (Iio ⊤ ×ˢ univ).indicator (fun q => h (x.1, q)) x.2
  have hf : Measurable f := by
    have : f = {x : H × (ℝ≥0∞ × E) | x.2.1 < ⊤}.indicator h := by
      funext x
      simp [f, indicator_apply, mem_prod]
    rw [this]
    exact hh.indicator (measurableSet_lt (by fun_prop) measurable_const)
  set g : H × (ℝ≥0∞ × E) → ℝ≥0∞ := fun x => ∫⁻ q, (Ioc (τ x.1) x.2.1 ×ˢ univ).indicator
      (fun q => h (x.1, q)) q ∂(markedHazard (G x.1))
  have hg : Measurable g := measurable_lintegral_markedHazard_nextPoint G hτ hh
  have hL : ∫⁻ ω, f (Y ω, W ω) ∂P = ∫⁻ y, ∫⁻ p, f (y, p) ∂G y ∂(P.map Y) := by
    rw [← lintegral_map hf hYW, ← hcomp, Measure.lintegral_compProd hf]
  have hR : ∫⁻ ω, g (Y ω, W ω) ∂P = ∫⁻ y, ∫⁻ p, g (y, p) ∂G y ∂(P.map Y) := by
    rw [← lintegral_map hg hYW, ← hcomp, Measure.lintegral_compProd hg]
  change ∫⁻ ω, f (Y ω, W ω) ∂P = ∫⁻ ω, g (Y ω, W ω) ∂P
  rw [hL, hR]
  have hsupp' : ∀ᵐ x ∂(P.map Y ⊗ₘ G), τ x.1 < x.2.1 ∨ x.2.1 = ⊤ := by
    rw [hcomp]
    exact (ae_map_iff hYW.aemeasurable (p := fun x : H × (ℝ≥0∞ × E) => τ x.1 < x.2.1 ∨
      x.2.1 = ⊤) ((measurableSet_lt (hτ.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).union (measurableSet_eq_fun
      (measurable_fst.comp measurable_snd) measurable_const))).2 hsupp
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_compProd hsupp'] with y hy
  have hk := lintegral_lintegral_markedHazard (G y) (τ y)
    (hh.comp (measurable_prodMk_left (x := y)))
  simp only [Function.comp_def] at hk
  change ∫⁻ p, f (y, p) ∂G y = ∫⁻ p, ∫⁻ q, (Ioc (τ y) p.1 ×ˢ univ).indicator
    (fun q => h (y, q)) q ∂(markedHazard (G y)) ∂G y
  rw [hk]
  refine lintegral_congr_ae ?_
  filter_upwards [hy] with q hq
  simp only [f, indicator_apply, mem_prod, mem_Ioo, mem_Iio, mem_univ, and_true]
  by_cases h1 : q.1 < ⊤
  · have h2 : τ y < q.1 := hq.resolve_right h1.ne
    simp [h1, h2]
  · simp [h1]

end NextPoint

/-! ### Marked point processes -/

section MPP

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (T : ℕ → Ω → ℝ≥0∞) (Z : ℕ → Ω → E)

/-- The history `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}` of a marked point process. -/
def mppHist (n : ℕ) (ω : Ω) : Fin (n + 1) → ℝ≥0∞ × E := fun i => (T i ω, Z i ω)

/-- The next point `(Tₙ₊₁, Zₙ₊₁)`. -/
def mppNext (n : ℕ) (ω : Ω) : ℝ≥0∞ × E := (T (n + 1) ω, Z (n + 1) ω)

/-- The counting measure `ξ = ∑ₙ δ_{(Tₙ₊₁, Zₙ₊₁)} 1{Tₙ₊₁ < ∞}`. -/
noncomputable def mppCounting (ω : Ω) : Measure (ℝ≥0∞ × E) :=
  Measure.sum fun n => (Measure.dirac (mppNext T Z n ω)).restrict (Iio ⊤ ×ˢ univ)

/-- Jacod's compensator
`ν(dt, dz) = ∑ₙ 1{Tₙ < t ≤ Tₙ₊₁} Gₙ(Yₙ; dt, dz) / Gₙ(Yₙ; [t, ∞] × E)`,
where `Gₙ = condDistrib (Tₙ₊₁, Zₙ₊₁) Yₙ P` is the conditional law of the next point. -/
noncomputable def mppCompensator [StandardBorelSpace E] [Nonempty E] (P : Measure Ω)
    [IsFiniteMeasure P] (ω : Ω) :
    Measure (ℝ≥0∞ × E) :=
  Measure.sum fun n => (markedHazard (condDistrib (mppNext T Z n) (mppHist T Z n) P
    (mppHist T Z n ω))).restrict (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ)

variable {T Z}

theorem measurable_mppHist (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    (n : ℕ) : Measurable (mppHist T Z n) :=
  Measurable.of_eval fun i => (hT i).prodMk (hZ i)

theorem measurable_mppNext (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    (n : ℕ) : Measurable (mppNext T Z n) :=
  (hT (n + 1)).prodMk (hZ (n + 1))

/-- The intervals `(aₙ, aₙ₊₁]` of a monotone sequence are pairwise disjoint. -/
theorem eq_of_mem_Ioc_of_mem_Ioc {a : ℕ → ℝ≥0∞} (ha : Monotone a) {m n : ℕ} {t : ℝ≥0∞}
    (hm : t ∈ Ioc (a m) (a (m + 1))) (hn : t ∈ Ioc (a n) (a (n + 1))) : n = m := by
  rcases lt_trichotomy n m with h | h | h
  · exact absurd (hm.1.trans_le (hn.2.trans (ha (Nat.succ_le_of_lt h)))) (lt_irrefl _)
  · exact h
  · exact absurd (hn.1.trans_le (hm.2.trans (ha (Nat.succ_le_of_lt h)))) (lt_irrefl _)

/-- **Compensator of a marked point process** (Jacod 1975, Proposition 3.1). Let
`0 ≤ T₀ ≤ T₁ ≤ ⋯` with `Tₙ < Tₙ₊₁` unless `Tₙ₊₁ = ∞`, marks `Zₙ` in a standard Borel space,
`ξ = ∑ₙ δ_{(Tₙ₊₁, Zₙ₊₁)} 1{Tₙ₊₁ < ∞}` and `ν` Jacod's compensator. For every family of
measurable `hₙ ≥ 0` of the history and of `(t, z)`, the predictable integrand
`H(ω, t, z) = ∑ₙ 1{Tₙ < t ≤ Tₙ₊₁} hₙ(Yₙ(ω), t, z)` satisfies `E ∫ H dξ = E ∫ H dν`. -/
theorem lintegral_mppCounting_eq_lintegral_mppCompensator [StandardBorelSpace E] [Nonempty E]
    {P : Measure Ω} [IsFiniteMeasure P] (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hmono : ∀ᵐ ω ∂P, ∀ n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    {h : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} (hh : ∀ n, Measurable (h n)) :
    ∫⁻ ω, ∫⁻ q, ∑' n, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator
        (fun q => h n (mppHist T Z n ω, q)) q ∂(mppCounting T Z ω) ∂P =
      ∫⁻ ω, ∫⁻ q, ∑' n, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator
        (fun q => h n (mppHist T Z n ω, q)) q ∂(mppCompensator T Z P ω) ∂P := by
  have hY := measurable_mppHist hT hZ
  have hW := measurable_mppNext hT hZ
  have hk : ∀ n ω, Measurable fun q => (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator
      (fun q => h n (mppHist T Z n ω, q)) q := fun n ω =>
    (show Measurable fun q => h n (mppHist T Z n ω, q) from
      (hh n).comp measurable_prodMk_left).indicator (measurableSet_Ioc.prod MeasurableSet.univ)
  have hL : ∀ᵐ ω ∂P, ∫⁻ q, ∑' n, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator
      (fun q => h n (mppHist T Z n ω, q)) q ∂(mppCounting T Z ω) =
      ∑' n, (Iio ⊤ ×ˢ univ).indicator (fun q => h n (mppHist T Z n ω, q))
        (mppNext T Z n ω) := by
    filter_upwards [hmono] with ω hω
    have hmon : Monotone fun n => T n ω :=
      monotone_nat_of_le_succ fun n => (hω n).elim le_of_lt fun h => h ▸ le_top
    rw [mppCounting, lintegral_sum_measure]
    refine tsum_congr fun m => ?_
    rw [← lintegral_indicator (measurableSet_Iio.prod MeasurableSet.univ),
      lintegral_dirac' _ ((Measurable.tsum fun n => hk n ω).indicator
        (measurableSet_Iio.prod MeasurableSet.univ))]
    simp only [indicator_apply, mem_prod, mem_Iio, mem_univ, and_true]
    by_cases hfin : (mppNext T Z m ω).1 < ⊤
    · simp only [hfin, ite_true]
      have hmem : (mppNext T Z m ω).1 ∈ Ioc (T m ω) (T (m + 1) ω) :=
        ⟨(hω m).resolve_right hfin.ne, le_rfl⟩
      rw [tsum_eq_single m]
      · simp only [hmem, ite_true]
      · intro n hn
        have hnm : (mppNext T Z m ω).1 ∉ Ioc (T n ω) (T (n + 1) ω) :=
          fun h' => hn (eq_of_mem_Ioc_of_mem_Ioc hmon hmem h')
        simp only [hnm, ite_false]
    · simp only [hfin, ite_false]
  have hR : ∀ᵐ ω ∂P, ∫⁻ q, ∑' n, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator
      (fun q => h n (mppHist T Z n ω, q)) q ∂(mppCompensator T Z P ω) =
      ∑' n, ∫⁻ q, (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator
        (fun q => h n (mppHist T Z n ω, q)) q ∂(markedHazard (condDistrib (mppNext T Z n)
          (mppHist T Z n) P (mppHist T Z n ω))) := by
    filter_upwards [hmono] with ω hω
    have hmon : Monotone fun n => T n ω :=
      monotone_nat_of_le_succ fun n => (hω n).elim le_of_lt fun h => h ▸ le_top
    rw [mppCompensator, lintegral_sum_measure]
    refine tsum_congr fun m => ?_
    rw [← lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
    refine lintegral_congr fun q => ?_
    simp only [indicator_apply, mem_prod, mem_univ, and_true]
    by_cases hq : q.1 ∈ Ioc (T m ω) (T (m + 1) ω)
    · simp only [hq, ite_true]
      rw [tsum_eq_single m]
      · simp only [hq, ite_true]
      · intro n hn
        have hnm : q.1 ∉ Ioc (T n ω) (T (n + 1) ω) :=
          fun h' => hn (eq_of_mem_Ioc_of_mem_Ioc hmon hq h')
        simp only [hnm, ite_false]
    · simp only [hq, ite_false]
  rw [lintegral_congr_ae hL, lintegral_congr_ae hR, lintegral_tsum, lintegral_tsum]
  · refine tsum_congr fun n => ?_
    have hsupp : ∀ᵐ ω ∂P, (mppHist T Z n ω (Fin.last n)).1 < (mppNext T Z n ω).1 ∨
        (mppNext T Z n ω).1 = ⊤ := by
      filter_upwards [hmono] with ω hω
      exact hω n
    exact lintegral_dirac_eq_lintegral_markedHazard (hY n) (hW n)
      (τ := fun y => (y (Fin.last n)).1) (measurable_fst.comp (measurable_pi_apply _))
      hsupp (hh n)
  · intro n
    exact ((measurable_lintegral_markedHazard (condDistrib (mppNext T Z n) (mppHist T Z n) P)
      (τ := fun y => (y (Fin.last n)).1)
      (measurable_fst.comp (measurable_pi_apply _)) (hh n)).comp
      ((hY n).prodMk (measurable_fst.comp (hW n)))).aemeasurable
  · intro n
    have hf : Measurable fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
        (Iio ⊤ ×ˢ univ).indicator (fun q => h n (x.1, q)) x.2 := by
      have : (fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
          (Iio ⊤ ×ˢ univ).indicator (fun q => h n (x.1, q)) x.2) =
          {x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) | x.2.1 < ⊤}.indicator (h n) := by
        funext x
        simp [indicator_apply, mem_prod]
      rw [this]
      exact (hh n).indicator (measurableSet_lt (measurable_fst.comp measurable_snd)
        measurable_const)
    exact (hf.comp ((hY n).prodMk (hW n))).aemeasurable

omit [MeasurableSpace E] in
/-- The history at step `n + 1` is the history at step `n` followed by the next point. -/
theorem mppHist_succ (n : ℕ) (ω : Ω) :
    mppHist T Z (n + 1) ω =
      Fin.snoc (α := fun _ => ℝ≥0∞ × E) (mppHist T Z n ω) (mppNext T Z n ω) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [mppHist, mppNext]
  | cast j => simp [mppHist]

theorem measurable_snoc_prod (n : ℕ) :
    Measurable fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
      Fin.snoc (α := fun _ => ℝ≥0∞ × E) x.1 x.2 := by
  refine Measurable.of_eval fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa using measurable_snd
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- The law of the next history is the pushforward of the joint law of the current history
and the next point under concatenation. -/
theorem map_mppHist_succ {P : Measure Ω} {n : ℕ}
    (h : Measurable fun ω => (mppHist T Z n ω, mppNext T Z n ω)) :
    P.map (mppHist T Z (n + 1)) =
      (P.map fun ω => (mppHist T Z n ω, mppNext T Z n ω)).map
        fun x => Fin.snoc (α := fun _ => ℝ≥0∞ × E) x.1 x.2 := by
  rw [Measure.map_map (measurable_snoc_prod n) h]
  congr 1
  funext ω
  exact mppHist_succ n ω

/-- **Next-point hazards determine the finite-dimensional laws** (cf. Jacod 1975, Theorem 3.4).
Suppose `P` and `P'` give `(T₀, Z₀)` the same law, and under both measures `Zₙ₊₁ = z₀` whenever
`Tₙ₊₁ = ∞` almost surely. If the conditional laws of the next point have the same hazard measures
for almost every history under `P`, then each finite history has the same law under `P` and `P'`. -/
theorem map_mppHist_eq_of_markedHazard_eq [StandardBorelSpace E] [Nonempty E]
    {P P' : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n)) (z₀ : E)
    (h0 : P.map (mppHist T Z 0) = P'.map (mppHist T Z 0))
    (hz : ∀ n, ∀ᵐ ω ∂P, T (n + 1) ω = ⊤ → Z (n + 1) ω = z₀)
    (hz' : ∀ n, ∀ᵐ ω ∂P', T (n + 1) ω = ⊤ → Z (n + 1) ω = z₀)
    (hL : ∀ n, ∀ᵐ y ∂(P.map (mppHist T Z n)),
      markedHazard (condDistrib (mppNext T Z n) (mppHist T Z n) P y) =
        markedHazard (condDistrib (mppNext T Z n) (mppHist T Z n) P' y)) (n : ℕ) :
    P.map (mppHist T Z n) = P'.map (mppHist T Z n) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hY := measurable_mppHist hT hZ n
    have hW := measurable_mppNext hT hZ n
    have hYW : Measurable fun ω => (mppHist T Z n ω, mppNext T Z n ω) := hY.prodMk hW
    have hcomp : ∀ (M : Measure Ω) [IsProbabilityMeasure M],
        M.map (mppHist T Z n) ⊗ₘ condDistrib (mppNext T Z n) (mppHist T Z n) M =
          M.map fun ω => (mppHist T Z n ω, mppNext T Z n ω) := fun M _ =>
      compProd_map_condDistrib hY.aemeasurable hW.aemeasurable
    have hmeas : MeasurableSet {x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) |
        x.2.1 = ⊤ → x.2.2 = z₀} := by
      have : {x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) | x.2.1 = ⊤ → x.2.2 = z₀} =
          {x | x.2.1 = ⊤}ᶜ ∪ (fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => x.2.2) ⁻¹'
            {z₀} := by
        ext x
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, mem_singleton_iff]
        tauto
      rw [this]
      exact (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).compl.union
        ((measurable_snd.comp measurable_snd) (measurableSet_singleton z₀))
    have hzG : ∀ (M : Measure Ω) [IsProbabilityMeasure M],
        (∀ᵐ ω ∂M, T (n + 1) ω = ⊤ → Z (n + 1) ω = z₀) →
        ∀ᵐ y ∂(M.map (mppHist T Z n)), ∀ᵐ p ∂(condDistrib (mppNext T Z n) (mppHist T Z n) M y),
          p.1 = ⊤ → p.2 = z₀ := by
      intro M _ hM
      refine Measure.ae_ae_of_ae_compProd
        (p := fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => x.2.1 = ⊤ → x.2.2 = z₀) ?_
      rw [hcomp M]
      exact (ae_map_iff hYW.aemeasurable hmeas).2 hM
    have hGG : condDistrib (mppNext T Z n) (mppHist T Z n) P =ᵐ[P.map (mppHist T Z n)]
        condDistrib (mppNext T Z n) (mppHist T Z n) P' := by
      have h2 := hzG P' (hz' n)
      rw [← ih] at h2
      filter_upwards [hL n, hzG P (hz n), h2] with y hy hzy hzy'
      exact eq_of_restrict_eq_of_ae_top z₀ (by simp) (restrict_eq_of_markedHazard_eq (by simp) hy)
        hzy hzy'
    rw [map_mppHist_succ (P := P) hYW, map_mppHist_succ (P := P') hYW,
      ← hcomp P, ← hcomp P', Measure.compProd_congr hGG, ih]

/-- **Next-point hazards determine the law of the whole process.** Under the hypotheses of
`map_mppHist_eq_of_markedHazard_eq`, the sequence `(Tₙ, Zₙ)ₙ` has the same law under `P` and
`P'`. -/
theorem map_mpp_eq_of_markedHazard_eq [StandardBorelSpace E] [Nonempty E]
    {P P' : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n)) (z₀ : E)
    (h0 : P.map (mppHist T Z 0) = P'.map (mppHist T Z 0))
    (hz : ∀ n, ∀ᵐ ω ∂P, T (n + 1) ω = ⊤ → Z (n + 1) ω = z₀)
    (hz' : ∀ n, ∀ᵐ ω ∂P', T (n + 1) ω = ⊤ → Z (n + 1) ω = z₀)
    (hL : ∀ n, ∀ᵐ y ∂(P.map (mppHist T Z n)),
      markedHazard (condDistrib (mppNext T Z n) (mppHist T Z n) P y) =
        markedHazard (condDistrib (mppNext T Z n) (mppHist T Z n) P' y)) :
    P.map (fun ω n => (T n ω, Z n ω)) = P'.map (fun ω n => (T n ω, Z n ω)) := by
  have hX : Measurable fun ω n => (T n ω, Z n ω) :=
    Measurable.of_eval fun n => (hT n).prodMk (hZ n)
  refine IsProjectiveLimit.unique
    (P := fun I : Finset ℕ => (P.map fun ω n => (T n ω, Z n ω)).map I.restrict)
    (fun I => rfl) fun I => ?_
  set N := I.sup id
  have hI : ∀ i : I, (i : ℕ) < N + 1 := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)
  set g : (Fin (N + 1) → ℝ≥0∞ × E) → (I → ℝ≥0∞ × E) := fun y i => y ⟨i, hI i⟩
  have hg : Measurable g := Measurable.of_eval fun i => measurable_pi_apply _
  have key : ∀ M : Measure Ω, (M.map fun ω n => (T n ω, Z n ω)).map I.restrict =
      (M.map (mppHist T Z N)).map g := by
    intro M
    rw [Measure.map_map (Finset.measurable_restrict I) hX,
      Measure.map_map hg (measurable_mppHist hT hZ N)]
    rfl
  change _ = (P.map fun ω n => (T n ω, Z n ω)).map I.restrict
  rw [key, key, map_mppHist_eq_of_markedHazard_eq hT hZ z₀ h0 hz hz' hL N]

end MPP

end ProbabilityTheory.MarkedPointProcess
