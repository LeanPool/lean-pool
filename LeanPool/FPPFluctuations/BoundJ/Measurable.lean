/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Measurability.SlabVersion
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.IsLUB

/-!
# Measurability of contact events and the restricted contact mass

The two strict witness clauses use a countable dense subset of the intersection of the strip
with the closed ball. The resulting measurable contact event agrees with the original event
for all shifts on a single full-measure set of environments. This supports the end-window
probabilities and integration in the recursion in `paper/growth.tex` l.754–782.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Metric
open scoped ENNReal

namespace FPPFluctuations.BoundJ

universe u

open Strip Shift

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem contact_exists_lt_iff_dense {α : Type*} [TopologicalSpace α]
    {s : Set α} (hs : Dense s) {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∃ x, f x < g x) ↔ ∃ x : s, f x < g x := by
  constructor
  · intro h
    obtain ⟨x, hxs, hx⟩ := hs.exists_mem_open (isOpen_lt hf hg) h
    exact ⟨⟨x, hxs⟩, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, hx⟩

private theorem exists_measurable_contact_version {m M : ℝ} (X : Setting.{u} 1)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (h : ℝ) (p : ℤ × ℤ) :
    ∃ E : Set (ℝ × X.Ω), MeasurableSet E ∧
      ∀ᵐ ω ∂X.P, ∀ c : ℝ, (c, ω) ∈ E ↔ (frameOf X hm hX n a b hn hab ω).IsContact h c p := by
  classical
  by_cases hp : label p ∈ strip n
  · obtain ⟨V, hVm, hVc, -, hVae⟩ :=
      Infra.Slab.exists_slabTime_version X (fun ω x => (hX ω x).2) (e1Slab 0 n)
    let W := strip n ∩ closedBall (label p) h
    obtain ⟨s, hs_count, hs⟩ := TopologicalSpace.exists_countable_dense W
    obtain ⟨t, ht_count, ht⟩ := TopologicalSpace.exists_countable_dense (terminal n)
    let : Countable s := hs_count.to_subtype
    let : Countable t := ht_count.to_subtype
    let A (q : ℝ × X.Ω) (x : Pt 1) := V q.2 (pt 0 a, x)
    let B (q : ℝ × X.Ω) (x : Pt 1) := V q.2 (pt 0 b, x) + q.1
    let v (q : ℝ × X.Ω) (x : Pt 1) := ⨅ y : t, V q.2 (x, y.val.val)
    have h_eval (x y : Pt 1) : Measurable (fun q : ℝ × X.Ω => V q.2 (x, y)) :=
      hVm.comp (measurable_snd.prodMk measurable_const)
    have hA (x : Pt 1) : Measurable (fun q => A q x) := h_eval _ _
    have hB (x : Pt 1) : Measurable (fun q => B q x) :=
      (h_eval _ _).add measurable_fst
    have hv (x : Pt 1) : Measurable (fun q => v q x) :=
      Measurable.iInf fun y => h_eval _ y.val.val
    let E : Set (ℝ × X.Ω) :=
      {q | min (A q (label p)) (B q (label p)) + v q (label p) ≤
          min (v q (pt 0 a)) (v q (pt 0 b) + q.1) + h ∧
        (∃ x : s, A q x.val.val < B q x.val.val) ∧
        (∃ x : s, B q x.val.val < A q x.val.val)}
    refine ⟨E, ?_, ?_⟩
    · have hnear := measurableSet_le
        (((hA (label p)).min (hB (label p))).add (hv (label p)))
        (((hv (pt 0 a)).min ((hv (pt 0 b)).add measurable_fst)).add_const h)
      have htypeA : MeasurableSet {q | ∃ x : s, A q x.val.val < B q x.val.val} := by
        rw [ofPred_exists]
        exact MeasurableSet.iUnion fun x => measurableSet_lt (hA x.val.val) (hB x.val.val)
      have htypeB : MeasurableSet {q | ∃ x : s, B q x.val.val < A q x.val.val} := by
        rw [ofPred_exists]
        exact MeasurableSet.iUnion fun x => measurableSet_lt (hB x.val.val) (hA x.val.val)
      exact hnear.inter (htypeA.inter htypeB)
    · filter_upwards [hVae] with ω hω
      intro c
      let Fr := frameOf X hm hX n a b hn hab ω
      have h₀ : 0 ≤ n := zero_le_one.trans hn
      have ha := pt_zero_mem_strip h₀ a
      have hb := pt_zero_mem_strip h₀ b
      have hd {x y : Pt 1} (hx : x ∈ strip n) (hy : y ∈ strip n) :
          V ω (x, y) = Fr.d x y := by
        rw [strip_eq_set] at hx hy
        exact hω x hx y hy
      have hv_eq {x : Pt 1} (hx : x ∈ strip n) : v (c, ω) x = Fr.V x := by
        change (⨅ y : t, V ω (x, y.val.val)) = ⨅ y : terminal n, Fr.d x y
        rw [ht.ciInf' (f := fun y : terminal n => V ω (x, y.val))
          ((hVc ω).comp (continuous_const.prodMk continuous_subtype_val))]
        refine iInf_congr fun y => hd hx ?_
        have hy : Pt.lon y.val = n := y.property
        exact ⟨by rw [hy]; exact h₀, hy.le⟩
      have hA_eq {x : Pt 1} (hx : x ∈ strip n) : A (c, ω) x = Fr.A x :=
        hd ha hx
      have hB_eq {x : Pt 1} (hx : x ∈ strip n) : B (c, ω) x = Fr.B x + c :=
        congrArg (· + c) (hd hb hx)
      have hAc : Continuous (fun x : W => A (c, ω) x.val) :=
        (hVc ω).comp (continuous_const.prodMk continuous_subtype_val)
      have hBc : Continuous (fun x : W => B (c, ω) x.val) :=
        ((hVc ω).comp (continuous_const.prodMk continuous_subtype_val)).add continuous_const
      have htypeA : (∃ x : s, A (c, ω) x.val.val < B (c, ω) x.val.val) ↔
          ∃ x ∈ strip n, dist x (label p) ≤ h ∧ Fr.IsTypeA c x := by
        rw [← contact_exists_lt_iff_dense hs hAc hBc]
        constructor
        · rintro ⟨x, hx⟩
          exact ⟨x.val, x.property.1, x.property.2,
            by rwa [hA_eq x.property.1, hB_eq x.property.1] at hx⟩
        · rintro ⟨x, hx, hdist, htype⟩
          exact ⟨⟨x, hx, hdist⟩, by rwa [hA_eq hx, hB_eq hx]⟩
      have htypeB : (∃ x : s, B (c, ω) x.val.val < A (c, ω) x.val.val) ↔
          ∃ x ∈ strip n, dist x (label p) ≤ h ∧ Fr.IsTypeB c x := by
        rw [← contact_exists_lt_iff_dense hs hBc hAc]
        constructor
        · rintro ⟨x, hx⟩
          exact ⟨x.val, x.property.1, x.property.2,
            by rwa [hA_eq x.property.1, hB_eq x.property.1] at hx⟩
        · rintro ⟨x, hx, hdist, htype⟩
          exact ⟨⟨x, hx, hdist⟩, by rwa [hA_eq hx, hB_eq hx]⟩
      change (_ ∧ _ ∧ _) ↔ label p ∈ strip n ∧ _ ∧ _ ∧ _
      simp only [hp, true_and, htypeA, htypeB, hA_eq hp, hB_eq hp, hv_eq hp,
        hv_eq ha, hv_eq hb]
      rfl
  · refine ⟨∅, MeasurableSet.empty, Filter.Eventually.of_forall fun ω c => ?_⟩
    exact iff_of_false (notMem_empty _) (fun hc => hp hc.1)

/-- **BOUNDJ-M.** The contact event at `(h, c, p)` is null-measurable. Proof: the slab-time version
of `Infra.Slab.exists_slabTime_version` (jointly measurable, continuous in the endpoints, a.s.
equal at all endpoints) for `A, B, V, F(a), F(b)`; the witness clauses `∃ x` with strict type
inequalities reduce to a countable dense subset of `strip ∩ closedBall (label p) h`. -/
theorem nullMeasurableSet_isContact (m M : ℝ) (X : Setting.{u} 1) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b)
    (h c : ℝ) (p : ℤ × ℤ) :
    NullMeasurableSet {ω | (frameOf X hm hX n a b hn hab ω).IsContact h c p} X.P := by
  obtain ⟨E, hE, hEq⟩ := exists_measurable_contact_version X hm hX n a b hn hab h p
  have hsection : MeasurableSet (Prod.mk c ⁻¹' E) :=
    hE.preimage (measurable_const.prodMk measurable_id)
  apply hsection.nullMeasurableSet.congr
  filter_upwards [hEq] with ω hω
  exact hω c

/-- **BOUNDJ-M.** Joint null-measurability in `(c, ω)` (the same version; `c` enters
continuously). Makes `c ↦ ∑' p, P(contact ∩ S p)` a.e.-measurable, so `contactMassOn` splits. -/
theorem nullMeasurableSet_isContact_prod (m M : ℝ) (X : Setting.{u} 1) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b)
    (h : ℝ) (p : ℤ × ℤ) :
    NullMeasurableSet {q : ℝ × X.Ω | (frameOf X hm hX n a b hn hab q.2).IsContact h q.1 p}
      (volume.prod X.P) := by
  obtain ⟨E, hE, hEq⟩ := exists_measurable_contact_version X hm hX n a b hn hab h p
  apply hE.nullMeasurableSet.congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hEq] with q hq
  exact hq q.1

/-- **BOUNDJ-M.** The end-window event is null-measurable (countable intersection over `q`). -/
theorem nullMeasurableSet_isEndWindow (m M : ℝ) (X : Setting.{u} 1) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b)
    (h c L : ℝ) (p : ℤ × ℤ) :
    NullMeasurableSet {ω | IsEndWindow (frameOf X hm hX n a b hn hab ω) h c L p} X.P := by
  let Fr := frameOf X hm hX n a b hn hab
  have hD (q : ℤ × ℤ) : AEMeasurable (fun ω => (Fr ω).D c (label q)) X.P :=
    (Infra.Slab.aemeasurable_slabTime X (fun ω x => (hX ω x).2) (e1Slab 0 n)
      (pt 0 a) (label q)).min
      ((Infra.Slab.aemeasurable_slabTime X (fun ω x => (hX ω x).2) (e1Slab 0 n)
        (pt 0 b) (label q)).add_const c)
  have heq : {ω | IsEndWindow (Fr ω) h c L p} =
      {ω | (Fr ω).IsContact h c p} ∩ ⋂ q : ℤ × ℤ,
        ({ω | (Fr ω).IsContact h c q}ᶜ ∪
          {ω | (Fr ω).D c (label q) ≤ (Fr ω).D c (label p) + L}) := by
    classical
    ext ω
    simp only [mem_ofPred_eq, IsEndWindow, mem_inter_iff, mem_iInter, mem_union,
      mem_compl_iff, imp_iff_not_or]
  rw [heq]
  exact (nullMeasurableSet_isContact m M X hm hX n a b hn hab h c p).inter
    (NullMeasurableSet.iInter fun q =>
      (nullMeasurableSet_isContact m M X hm hX n a b hn hab h c q).compl.union
        (nullMeasurableSet_le (hD q) ((hD p).add_const L)))

/-- **BOUNDJ-M.** `J(h)` is the restricted mass on the sure event. -/
theorem contactMass_eq_contactMassOn (m M : ℝ) (X : Setting.{u} 1) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (h : ℝ) :
    contactMass X hm hX n a b hn hab h =
      contactMassOn X hm hX n a b hn hab h (fun _ => univ) := by
  simp only [contactMass, contactMassOn, mem_univ, and_true, Frame.contacts]

/-- **BOUNDJ-M.** The restricted mass as an integral of a sum of probabilities. -/
theorem contactMassOn_eq_lintegral_tsum (m M : ℝ) (X : Setting.{u} 1) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (h : ℝ)
    (S : ℤ × ℤ → Set X.Ω) (hS : ∀ p, NullMeasurableSet (S p) X.P) :
    contactMassOn X hm hX n a b hn hab h S =
      ∫⁻ c, ∑' p : ℤ × ℤ, X.P ({ω | (frameOf X hm hX n a b hn hab ω).IsContact h c p} ∩ S p) := by
  unfold contactMassOn
  refine lintegral_congr fun c => ?_
  let E (p : ℤ × ℤ) := {ω | (frameOf X hm hX n a b hn hab ω).IsContact h c p} ∩ S p
  have hE (p : ℤ × ℤ) : NullMeasurableSet (E p) X.P :=
    (nullMeasurableSet_isContact m M X hm hX n a b hn hab h c p).inter (hS p)
  have heq (ω : X.Ω) (p : ℤ × ℤ) :
      {q | (frameOf X hm hX n a b hn hab ω).IsContact h c q ∧ ω ∈ S q}.indicator
        (fun _ => (1 : ℝ≥0∞)) p = (E p).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    have hp : p ∈ {q | (frameOf X hm hX n a b hn hab ω).IsContact h c q ∧ ω ∈ S q} ↔
        ω ∈ E p := Iff.rfl
    by_cases hmem : ω ∈ E p
    · rw [indicator_of_mem (hp.mpr hmem), indicator_of_mem hmem]
    · rw [indicator_of_notMem (fun h => hmem (hp.mp h)), indicator_of_notMem hmem]
  simp_rw [heq]
  rw [lintegral_tsum (fun p => (aemeasurable_indicator_iff₀ (hE p)).2 aemeasurable_const)]
  refine tsum_congr fun p => ?_
  rw [lintegral_indicator_const₀ (hE p), one_mul]

private theorem aemeasurable_measure_contact_inter {m M : ℝ} (X : Setting.{u} 1)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (h : ℝ) (p : ℤ × ℤ)
    (S : Set X.Ω) (hS : NullMeasurableSet S X.P) :
    AEMeasurable (fun c : ℝ =>
      X.P ({ω | (frameOf X hm hX n a b hn hab ω).IsContact h c p} ∩ S)) volume := by
  let E : Set (ℝ × X.Ω) :=
    {q | (frameOf X hm hX n a b hn hab q.2).IsContact h q.1 p} ∩ Prod.snd ⁻¹' S
  have hE : NullMeasurableSet E ((volume : Measure ℝ).prod X.P) :=
    (nullMeasurableSet_isContact_prod m M X hm hX n a b hn hab h p).inter
      (hS.preimage Measure.quasiMeasurePreserving_snd)
  obtain ⟨T, hT, hEq⟩ := hE
  change AEMeasurable (fun c : ℝ => X.P (Prod.mk c ⁻¹' E)) volume
  refine (measurable_measure_prodMk_left_finite (ν := X.P) hT).aemeasurable.congr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hEq] with c hc
  have hsection : Prod.mk c ⁻¹' E =ᵐ[X.P] Prod.mk c ⁻¹' T := hc
  exact (measure_congr hsection).symm

/-- **BOUNDJ-M.** Splitting the restricted mass along a null-measurable cover. -/
theorem contactMassOn_le_add (m M : ℝ) (X : Setting.{u} 1) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (h : ℝ)
    (S S₁ S₂ : ℤ × ℤ → Set X.Ω) (hS₁ : ∀ p, NullMeasurableSet (S₁ p) X.P)
    (hS₂ : ∀ p, NullMeasurableSet (S₂ p) X.P) (hsub : ∀ p, S p ⊆ S₁ p ∪ S₂ p) :
    contactMassOn X hm hX n a b hn hab h S ≤
      contactMassOn X hm hX n a b hn hab h S₁ + contactMassOn X hm hX n a b hn hab h S₂ := by
  let T (p : ℤ × ℤ) := S₁ p ∪ S₂ p
  have hle : contactMassOn X hm hX n a b hn hab h S ≤
      contactMassOn X hm hX n a b hn hab h T := by
    apply lintegral_mono
    intro c
    apply lintegral_mono
    intro ω
    apply tsum_le_tsum
    intro p
    have hincl : {q | (frameOf X hm hX n a b hn hab ω).IsContact h c q ∧ ω ∈ S q} ⊆
        {q | (frameOf X hm hX n a b hn hab ω).IsContact h c q ∧ ω ∈ T q} :=
      fun q hq => ⟨hq.1, hsub q hq.2⟩
    exact indicator_le_indicator_of_subset hincl (fun _ => zero_le) p
  refine hle.trans ?_
  rw [contactMassOn_eq_lintegral_tsum m M X hm hX n a b hn hab h T
      (fun p => (hS₁ p).union (hS₂ p)),
    contactMassOn_eq_lintegral_tsum m M X hm hX n a b hn hab h S₁ hS₁,
    contactMassOn_eq_lintegral_tsum m M X hm hX n a b hn hab h S₂ hS₂,
    ← lintegral_add_left' (AEMeasurable.tsum fun p =>
      aemeasurable_measure_contact_inter X hm hX n a b hn hab h p (S₁ p) (hS₁ p))]
  apply lintegral_mono
  intro c
  dsimp only
  rw [← tsum_add]
  apply tsum_le_tsum
  intro p
  dsimp only [T]
  rw [inter_union_distrib_left]
  exact measure_union_le _ _

end FPPFluctuations.BoundJ
