/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Marginals.SupProfiles
public import LeanPool.KPZDirectedLandscape.Identification.Transport.Slab

/-!
# Good events of a middle slab, read through one profile

For a profile `h` and a sheet `S` (a middle slab `M_{s,t}` or `L_{s,t}`):
* `SheetNear`: for rational `z` in the window `[-W, W]`, `h ◇ S(z) ≥ h(z) - η`, and starts `x` away
  from the grid cell of `z` satisfy `h(x) + S(x, z) ≤ h(z) - 2η`;
* `SheetFar`: `h(x) + S(x, z) ≤ h(z) + B(z)` for all rational `x, z`.

DZ (arXiv:2412.13032, proof of Proposition 3.9) use the shape theorem for the slab of the
pre-landscape `M`. Only these events are needed, and for fixed `h` each is a finite union or
intersection of events of `h ◇ S` or of sum-separable events, so two `IsDLLaw` laws give it
comparable probability (`measure_not_sheetNear_le`, `measure_not_sheetFar_eq`).
-/

public section

open MeasureTheory Set

namespace KPZIdentification.DZ.Coupling

open KPZDirectedLandscape KPZIdentification.Transport

/-- `h ◇ S(z)` as an extended-real supremum over rational starts. -/
@[expose] noncomputable def supE (h : C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ)) (z : ℝ) : EReal :=
  ⨆ x : ℚ, ((h x + S ((x : ℝ), z) : ℝ) : EReal)

theorem supE_le_coe_iff {h : C(ℝ, ℝ)} {S : C(ℝ × ℝ, ℝ)} {z c : ℝ} :
    supE h S z ≤ c ↔ ∀ x : ℚ, h x + S ((x : ℝ), z) ≤ c := by
  simp only [supE, iSup_le_iff, EReal.coe_le_coe_iff]

theorem measurable_supE (z : ℝ) :
    Measurable fun p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ) => supE p.1 p.2 z :=
  Measurable.iSup fun x => measurable_coe_real_ereal.comp
    (((continuous_eval_const (x : ℝ)).measurable.comp measurable_fst).add
      ((continuous_eval_const ((x : ℝ), z)).measurable.comp measurable_snd))

theorem supE_fieldSlab (h : C(ℝ, ℝ)) {s t : ℝ} (hst : s < t) (K : Field) (z : ℝ) :
    supE h (fieldSlab s t hst K) z = fwdSup (range ((↑) : ℚ → ℝ)) h s t hst K z := by
  simp only [supE, fwdSup, iSup_range, fieldSlab_apply]

/-- **DZ (25) for a continuous profile**: `h ◇ K_{s,t}` on the rationals has the same law. -/
theorem map_supE_eq {μ ν : FieldLaw} (hμ : IsDLLaw μ) (hν : IsDLLaw ν) {s t : ℝ} (hst : s < t)
    (h : C(ℝ, ℝ)) :
    (μ : Measure Field).map (fun K (q : ℚ) => supE h (fieldSlab s t hst K) q) =
      (ν : Measure Field).map (fun K (q : ℚ) => supE h (fieldSlab s t hst K) q) := by
  simp only [supE_fieldSlab]
  exact map_fwdSup_eq hμ hν hst (countable_range _) h fun q : ℚ => (q : ℝ)

/-- `h ◇ S ≥ h - η` on the rationals of the window. -/
@[expose] def SheetLow (W η : ℝ) (h : C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ)) : Prop :=
  ∀ q : ℚ, |(q : ℝ)| ≤ W → ((h q - η : ℝ) : EReal) ≤ supE h S q

/-- Starts at distance at least `2 g` from the left end of the cell `m` lose `2 η` for
endpoints in the cell. -/
@[expose] def SheetLoc (a g W η : ℝ) (h : C(ℝ, ℝ)) (m : ℕ) (S : C(ℝ × ℝ, ℝ)) : Prop :=
  ∀ q : ℚ, |(q : ℝ)| ≤ W → (q : ℝ) ∈ Icc (a + m * g) (a + (m + 1) * g) →
    ∀ x : ℚ, 2 * g ≤ |(x : ℝ) - (a + m * g)| → h x + S ((x : ℝ), (q : ℝ)) ≤ h q - 2 * η

/-- The near event: the lower bound and localization in every cell. -/
@[expose] def SheetNear (a g : ℝ) (n : ℕ) (W η : ℝ) (h : C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ)) : Prop :=
  SheetLow W η h S ∧ ∀ m < n, SheetLoc a g W η h m S

/-- The global upper bound with gain at most `B`. -/
@[expose] def SheetFar (B : ℝ → ℝ) (h : C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ)) : Prop :=
  ∀ q x : ℚ, h x + S ((x : ℝ), (q : ℝ)) ≤ h q + B q

private theorem measurable_term (x z : ℝ) :
    Measurable fun p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ) => p.1 x + p.2 (x, z) :=
  ((continuous_eval_const x).measurable.comp measurable_fst).add
    ((continuous_eval_const (x, z)).measurable.comp measurable_snd)

private theorem measurable_prof (x : ℝ) :
    Measurable fun p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ) => p.1 x :=
  (continuous_eval_const x).measurable.comp measurable_fst

theorem measurableSet_sheetLow (W η : ℝ) :
    MeasurableSet {p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ) | SheetLow W η p.1 p.2} := by
  simp only [SheetLow, ofPred_forall]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_coe_real_ereal.comp ((measurable_prof _).sub_const η))
      (measurable_supE _)

theorem measurableSet_sheetLoc (a g W η : ℝ) (m : ℕ) :
    MeasurableSet {p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ) | SheetLoc a g W η p.1 m p.2} := by
  simp only [SheetLoc, ofPred_forall]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_term _ _) ((measurable_prof _).sub_const _)

theorem measurableSet_sheetNear (a g : ℝ) (n : ℕ) (W η : ℝ) :
    MeasurableSet {p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ) | SheetNear a g n W η p.1 p.2} := by
  simp only [SheetNear, ofPred_and, ofPred_forall]
  exact (measurableSet_sheetLow W η).inter (MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ => measurableSet_sheetLoc a g W η m)

theorem measurableSet_sheetFar (B : ℝ → ℝ) :
    MeasurableSet {p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ) | SheetFar B p.1 p.2} := by
  simp only [SheetFar, ofPred_forall]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun x =>
    measurableSet_le (measurable_term _ _) ((measurable_prof _).add_const _)

variable {μ ν : FieldLaw} {s t : ℝ}

private theorem measure_sepEvent_compl (hμ : IsDLLaw μ) (hν : IsDLLaw ν) (hst : s < t)
    {D E : Set ℝ} (hD : D.Countable) (hE : E.Countable) (h β : ℝ → ℝ) :
    (μ : Measure Field) (sepEvent s t hst D E h β)ᶜ =
      (ν : Measure Field) (sepEvent s t hst D E h β)ᶜ := by
  have hm := measurableSet_sepEvent s t hst D E h β
  rw [prob_compl_eq_one_sub hm, prob_compl_eq_one_sub hm,
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (measureReal_sepEvent_eq hμ hν hst hD hE h β)]

theorem measure_not_sheetLow_eq (hμ : IsDLLaw μ) (hν : IsDLLaw ν) (hst : s < t) (W η : ℝ)
    (h : C(ℝ, ℝ)) :
    (μ : Measure Field) {K | ¬SheetLow W η h (fieldSlab s t hst K)} =
      (ν : Measure Field) {K | ¬SheetLow W η h (fieldSlab s t hst K)} := by
  set T : Set (ℚ → EReal) := {G | ¬∀ q : ℚ, |(q : ℝ)| ≤ W → ((h q - η : ℝ) : EReal) ≤ G q}
  have hT : MeasurableSet T := by
    have e : T = {G | ∀ q : ℚ, |(q : ℝ)| ≤ W → ((h q - η : ℝ) : EReal) ≤ G q}ᶜ := rfl
    rw [e]
    simp only [ofPred_forall]
    exact (MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (measurable_pi_apply q)).compl
  have hm : Measurable fun K (q : ℚ) => supE h (fieldSlab s t hst K) q :=
    Measurable.of_eval fun q => (measurable_supE (q : ℝ)).comp
      (measurable_const.prodMk (measurable_fieldSlab s t hst))
  have key := congrArg (fun ρ : Measure (ℚ → EReal) => ρ T) (map_supE_eq hμ hν hst h)
  simp only [Measure.map_apply hm hT] at key
  exact key

theorem measure_not_sheetLoc_eq (hμ : IsDLLaw μ) (hν : IsDLLaw ν) (hst : s < t) (a g W η : ℝ)
    (h : C(ℝ, ℝ)) (m : ℕ) :
    (μ : Measure Field) {K | ¬SheetLoc a g W η h m (fieldSlab s t hst K)} =
      (ν : Measure Field) {K | ¬SheetLoc a g W η h m (fieldSlab s t hst K)} := by
  have e : {K : Field | ¬SheetLoc a g W η h m (fieldSlab s t hst K)} =
      (sepEvent s t hst ({x | 2 * g ≤ |x - (a + m * g)|} ∩ range ((↑) : ℚ → ℝ))
        ({z | |z| ≤ W ∧ z ∈ Icc (a + m * g) (a + (m + 1) * g)} ∩ range ((↑) : ℚ → ℝ)) h
        fun z => h z - 2 * η)ᶜ := by
    ext K
    simp only [SheetLoc, sepEvent, mem_compl_iff, mem_ofPred_eq, fieldSlab_apply, not_iff_not]
    constructor
    · rintro H _ ⟨hx, x, rfl⟩ _ ⟨⟨hq, hqm⟩, q, rfl⟩
      exact H q hq hqm x hx
    · intro H q hq hqm x hx
      exact H x ⟨hx, x, rfl⟩ q ⟨⟨hq, hqm⟩, q, rfl⟩
  rw [e]
  exact measure_sepEvent_compl hμ hν hst (countable_inter_range_ratCast _)
    (countable_inter_range_ratCast _) _ _

/-- **Far events have the same probability.** -/
theorem measure_not_sheetFar_eq (hμ : IsDLLaw μ) (hν : IsDLLaw ν) (hst : s < t) (B : ℝ → ℝ)
    (h : C(ℝ, ℝ)) :
    (μ : Measure Field) {K | ¬SheetFar B h (fieldSlab s t hst K)} =
      (ν : Measure Field) {K | ¬SheetFar B h (fieldSlab s t hst K)} := by
  have e : {K : Field | ¬SheetFar B h (fieldSlab s t hst K)} =
      (sepEvent s t hst (range ((↑) : ℚ → ℝ)) (range ((↑) : ℚ → ℝ)) h fun z => h z + B z)ᶜ := by
    ext K
    simp only [SheetFar, sepEvent, mem_compl_iff, mem_ofPred_eq, fieldSlab_apply, not_iff_not,
      forall_mem_range]
    exact forall_comm
  rw [e]
  exact measure_sepEvent_compl hμ hν hst (countable_range _) (countable_range _) _ _

/-- **Near events have comparable probability.** -/
theorem measure_not_sheetNear_le (hμ : IsDLLaw μ) (hν : IsDLLaw ν) (hst : s < t) (a g : ℝ) (n : ℕ)
    (W η : ℝ) (h : C(ℝ, ℝ)) :
    (μ : Measure Field) {K | ¬SheetNear a g n W η h (fieldSlab s t hst K)} ≤
      (n + 1) * (ν : Measure Field) {K | ¬SheetNear a g n W η h (fieldSlab s t hst K)} := by
  set p := (ν : Measure Field) {K | ¬SheetNear a g n W η h (fieldSlab s t hst K)}
  have hsub : {K : Field | ¬SheetNear a g n W η h (fieldSlab s t hst K)} ⊆
      {K | ¬SheetLow W η h (fieldSlab s t hst K)} ∪
        ⋃ m ∈ Finset.range n, {K | ¬SheetLoc a g W η h m (fieldSlab s t hst K)} := by
    intro K hK
    by_contra hc
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_not,
      Finset.mem_range] at hc
    exact hK ⟨hc.1, hc.2⟩
  have h1 : (μ : Measure Field) {K | ¬SheetLow W η h (fieldSlab s t hst K)} ≤ p := by
    rw [measure_not_sheetLow_eq hμ hν hst]
    exact measure_mono fun K hK hc => hK hc.1
  have h2 : ∀ m ∈ Finset.range n,
      (μ : Measure Field) {K | ¬SheetLoc a g W η h m (fieldSlab s t hst K)} ≤ p := by
    intro m hm
    rw [measure_not_sheetLoc_eq hμ hν hst]
    exact measure_mono fun K hK hc => hK (hc.2 m (Finset.mem_range.mp hm))
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ p + ∑ _m ∈ Finset.range n, p :=
        add_le_add h1 ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum h2))
    _ = (n + 1) * p := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end KPZIdentification.DZ.Coupling

end
