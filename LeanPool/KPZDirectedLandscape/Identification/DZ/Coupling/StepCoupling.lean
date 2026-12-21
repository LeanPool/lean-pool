/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.StepData

import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.Glue
import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.GlueTriples
import LeanPool.KPZDirectedLandscape.Identification.DZ.Coupling.HVersion
import LeanPool.KPZDirectedLandscape.Identification.Existence.IsDLLaw
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The coupling of one exchange step

Dauvergne–Zhang (arXiv:2412.13032, §3.3). Take two copies `(R, L, M)`, `(R', L', M')` of the
independent triple. The data `(X, F(X) ◇ M_{s,t})` of the first and `(X', F(X') ◇ L'_{s,t})` of
the second have the same law, where `X = ((R, L_{0,s}), M_{t,1})` and `F` is the patched
function. Glue the copies along it and keep `(R, L', M)`: then `M_s` is that of the first copy
and `M_t` that of the second, and they agree on the good event (`exists_step_coupling`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZIdentification.DZ.Coupling

open KPZDirectedLandscape KPZDirectedLandscape.Brownian KPZIdentification.Transport
  KPZIdentification.Existence PathLaws.DL.Draft

variable {k : ℕ}

theorem standardBorelSpace_field : StandardBorelSpace Field := by
  have : IsOpen {z : ℝ × ℝ × ℝ × ℝ | z.2.1 < z.2.2.2} := isOpen_lt (by fun_prop) (by fun_prop)
  have : LocallyCompactSpace R4up := this.locallyCompactSpace
  exact standardBorelSpace_continuousMap_real R4up

/-- The outer data together with the patched function composed with the middle slab `S`. -/
@[expose] noncomputable def gluingReadout (ℓ c : ℝ) (y : Fin k → ℝ)
    (Hc : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ) → Fin k → C(ℝ, ℝ))
    (p : (((Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) :
    (((Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) × (ℚ → EReal) :=
  (p.1, fun q : ℚ => supE (profileF ℓ c (Hc p.1.1) (colProfiles y p.1.2)) p.2 q)

theorem measurable_outerProfileF (ℓ c : ℝ) (y : Fin k → ℝ)
    {Hc : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ) → Fin k → C(ℝ, ℝ)} (hHm : Measurable Hc) :
    Measurable fun x : ((Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) × C(ℝ × ℝ, ℝ) =>
      profileF ℓ c (Hc x.1) (colProfiles y x.2) := by
  have h1 : Measurable fun x : ((Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) × C(ℝ × ℝ, ℝ) => Hc x.1 :=
    hHm.comp measurable_fst
  have h2 : Measurable fun x : ((Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) × C(ℝ × ℝ, ℝ) =>
      colProfiles y x.2 := (measurable_colProfiles y).comp measurable_snd
  exact measurable_profileF ℓ c h1 h2

/-- The readout `(x, F(x) ◇ S)` is measurable, for an abstract space of outer data. -/
theorem measurable_readout_gen {X : Type*} [MeasurableSpace X] {F : X → C(ℝ, ℝ)}
    (hF : Measurable F) : Measurable fun p : X × C(ℝ × ℝ, ℝ) =>
      (p.1, fun q : ℚ => supE (F p.1) p.2 q) :=
  measurable_fst.prodMk (Measurable.of_eval fun q => (measurable_supE (q : ℝ)).comp
    ((hF.comp measurable_fst).prodMk measurable_snd))

theorem measurable_gluingReadout (ℓ c : ℝ) (y : Fin k → ℝ)
    {Hc : (Fin k → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ) → Fin k → C(ℝ, ℝ)} (hHm : Measurable Hc) :
    Measurable (gluingReadout ℓ c y Hc) :=
  measurable_readout_gen (measurable_outerProfileF ℓ c y hHm)

/-- **One exchange step of DZ Proposition 3.9**, with an explicit bound on `P[M_s ≠ M_t]`. -/
theorem exists_step_coupling {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) (hM : MarginalFact P)
    (hSH : StationaryHorizonInvarianceStatement P) {μ : FieldLaw} (hμ : IsDLLaw μ)
    {a : Fin k → ℝ} (ha : StrictMono a) {y : Fin k → ℝ} {ℓ c A θ s t q : ℝ}
    (hs : ScaleOK ℓ c A θ y) (hAa : ∀ i, |a i| + 1 ≤ A) (hθ : 0 < θ) (h0 : 0 < s) (hst : s < t)
    (ht : t < 1) (hθt : θ ≤ 1 - t) (hr : t - s = c ^ 3) (hlog : Real.log (c ^ 3) = -ℓ)
    (hbr : ∀ i j, i ≠ j → 1 - q < (tripleLaw a P μ).real {ω |
      branchA (compFromZero (ω.1 i) ω.2.1 h0) ω.2.2 ht (y i) (c ^ 3) ∩
        branchA (compFromZero (ω.1 j) ω.2.1 h0) ω.2.2 ht (y j) (c ^ 3) ∩
        branchD (compFromZero (ω.1 i) ω.2.1 h0) (compFromZero (ω.1 j) ω.2.1 h0) (c ^ 3) = ∅}) :
    ∃ γ : Measure ((Fin k → C(ℝ, ℝ)) × Field × Field), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = horizonLaw a ∧
      γ.map (fun ω => ω.2.1) = (dovFieldLaw P : Measure Field) ∧
      γ.map (fun ω => ω.2.2) = (μ : Measure Field) ∧
      γ.map (fun ω => (ω.1, interpVec y s ω)) =
        (tripleLaw a P μ).map (fun ω => (ω.1, interpVec y s ω)) ∧
      γ.map (fun ω => (ω.1, interpVec y t ω)) =
        (tripleLaw a P μ).map (fun ω => (ω.1, interpVec y t ω)) ∧
      γ {ω | interpVec y s ω ≠ interpVec y t ω} ≤
        3 * (k * ((gridN ℓ c + 1) * ENNReal.ofReal (4 * Real.exp (-ℓ ^ 2)) +
          (dovFieldLaw P : Measure Field) {K | ¬FieldShape ℓ K}) +
            k * (k * ENNReal.ofReal q)) +
          2 * ((k + 1) * ((gridN ℓ c + 2) *
            (dovFieldLaw P : Measure Field) {K | ¬FieldShape ℓ K})) := by
  have hν := isDLLaw_dovFieldLaw_of_marginalFact P hP hM
  have hs1 : s < 1 := hst.trans ht
  have ht0 : 0 < t := h0.trans hst
  obtain ⟨Hc, hHm, hHc, hlaw⟩ := exists_profile_version hP hSH ha h0 hs1.le
  have hprof := ae_isProfile (μ := μ) hμ h0 hst ht hHc
  have hbG : outerLaw a P μ h0 ht
      {x | ¬ProfileGood ℓ c A (1 - t) y (Hc x.1) (colProfiles y x.2)} ≤
        k * ((gridN ℓ c + 1) * ENNReal.ofReal (4 * Real.exp (-ℓ ^ 2)) +
          (dovFieldLaw P : Measure Field) {K | ¬FieldShape ℓ K}) +
            k * (k * ENNReal.ofReal q) := by
    refine profileGood_fail_le hs hAa hHm hlaw
      (fun i => column_fail_le hμ hP hM ht0.le ht (y i) hs.hℓ0.le) fun i j => ?_
    have h1 := cellAgree_fail_le (q := q) hs hlog h0 ht hHm
      (hprof.mono fun ω hω i z => (hω i z).1) (hbr i j)
    rwa [map_outer hμ h0 hst ht] at h1
  have hb1 := (Measure.le_map_apply (μ := tripleLaw a P μ) (measurable_outerData h0 ht).aemeasurable
    {x | ¬ProfileGood ℓ c A (1 - t) y (Hc x.1) (colProfiles y x.2)}).trans
      ((congrArg (fun m : Measure _ => m _) (map_outer hμ h0 hst ht)).le.trans hbG)
  have hb2 := sheet_fail_triple_le hμ hP hM hs hlog h0 hst ht hr hHm
    ((measurable_fieldSlab s t hst).comp (measurable_snd.comp measurable_snd))
    (map_outer_midM hμ h0 hst ht) hbG
  have hb3 := sheet_fail_triple_le hν hP hM hs hlog h0 hst ht hr hHm
    ((measurable_fieldSlab s t hst).comp (measurable_fst.comp measurable_snd))
    (map_outer_midL hν h0 hst ht) hbG
  have hstart := ae_interpVec_start (y := y) hμ h0 hst ht hprof
  have hend := ae_interpVec_end (y := y) hν h0 hst ht hprof
  have hΦ := measurable_gluingReadout ℓ c y hHm
  have hmM := measurable_outer_midM (k := k) h0 hst ht
  have hmL := measurable_outer_midL (k := k) h0 hst ht
  have hlawΦ : (tripleLaw a P μ).map (gluingReadout ℓ c y Hc ∘ fun ω =>
      (outerData h0 ht ω, fieldSlab s t hst ω.2.2)) =
        (tripleLaw a P μ).map (gluingReadout ℓ c y Hc ∘ fun ω =>
          (outerData h0 ht ω, fieldSlab s t hst ω.2.1)) := by
    rw [← Measure.map_map hΦ hmM, ← Measure.map_map hΦ hmL, map_outer_midM hμ h0 hst ht,
      map_outer_midL hν h0 hst ht]
    exact map_supE_prod_eq hμ hν hst (measurable_outerProfileF ℓ c y hHm)
  have i1 : StandardBorelSpace Field := standardBorelSpace_field
  have i2 : StandardBorelSpace C(ℝ, ℝ) := standardBorelSpace_continuousMap_real ℝ
  have i3 : StandardBorelSpace C(ℝ × ℝ, ℝ) := standardBorelSpace_continuousMap_real (ℝ × ℝ)
  obtain ⟨γ, hγ, e1, e2, e3, e4, e5, hle⟩ := exists_glue_triples (hΦ.comp hmM) (hΦ.comp hmL) hlawΦ
    (measurable_interpVec y s) (measurable_interpVec y t)
    (fun ω ω' h => congrArg (fun x => x.1.1.1) h)
    (fun ω ω' h => interpVec_congr_start h0 hs1 (congrArg (fun x => x.1.1.2) h).symm)
    (fun ω ω' h => by
      have h1 : ω.1 = ω'.1 := congrArg (fun x => x.1.1.1) h
      rw [h1]
      exact interpVec_congr_end ht0 ht (congrArg (fun x => x.1.2) h))
    (G := {ω | (∀ i, interpVec y s ω i = midSup (Hc (outerData h0 ht ω).1 i)
        (colProfiles y (outerData h0 ht ω).2 i) (fieldSlab s t hst ω.2.2)) ∧
      ProfileGood ℓ c A (1 - t) y (Hc (outerData h0 ht ω).1) (colProfiles y (outerData h0 ht ω).2) ∧
      SheetAll ℓ c (Hc (outerData h0 ht ω).1) (colProfiles y (outerData h0 ht ω).2)
        (fieldSlab s t hst ω.2.2)})
    (G' := {ω | (∀ i, interpVec y t ω i = midSup (Hc (outerData h0 ht ω).1 i)
        (colProfiles y (outerData h0 ht ω).2 i) (fieldSlab s t hst ω.2.1)) ∧
      SheetAll ℓ c (Hc (outerData h0 ht ω).1) (colProfiles y (outerData h0 ht ω).2)
        (fieldSlab s t hst ω.2.1)})
    (fun ω hω ω' hω' h => by
      have hX : outerData h0 ht ω = outerData h0 ht ω' := congrArg Prod.fst h
      have hF := congrArg Prod.snd h
      obtain ⟨w1, w2, w3⟩ := hω
      obtain ⟨w4, w5⟩ := hω'
      simp only [gluingReadout, Function.comp_apply] at hF
      rw [← hX] at w4 w5 hF
      funext i
      rw [w1 i, w4 i]
      exact midSup_eq_of_profileGood hs w2 hθ hθt (by linarith) w3 w5 (fun q => congrFun hF q) i)
  refine ⟨γ, hγ, e1.trans tripleLaw_map_fst, e2.trans tripleLaw_map_snd_fst,
    e3.trans tripleLaw_map_snd_snd, e4, e5, hle.trans ?_⟩
  have hG : ∀ {p q r : (Fin k → C(ℝ, ℝ)) × Field × Field → Prop} {u v : ℝ≥0∞},
      (∀ᵐ ω ∂(tripleLaw a P μ), p ω) → tripleLaw a P μ {ω | ¬q ω} ≤ u →
      tripleLaw a P μ {ω | ¬r ω} ≤ v → tripleLaw a P μ {ω | p ω ∧ q ω ∧ r ω}ᶜ ≤ u + v := by
    intro p q r u v hp hq hr
    refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add hq hr))
    filter_upwards [hp] with ω h1 h2
    by_contra hc
    exact h2 ⟨h1, by_contra fun h => hc (Or.inl h), by_contra fun h => hc (Or.inr h)⟩
  have hG' : ∀ {p q : (Fin k → C(ℝ, ℝ)) × Field × Field → Prop} {u : ℝ≥0∞},
      (∀ᵐ ω ∂(tripleLaw a P μ), p ω) → tripleLaw a P μ {ω | ¬q ω} ≤ u →
      tripleLaw a P μ {ω | p ω ∧ q ω}ᶜ ≤ u := by
    intro p q u hp hq
    refine (measure_mono_ae ?_).trans hq
    filter_upwards [hp] with ω h1 h2 h3
    exact h2 ⟨h1, h3⟩
  refine (add_le_add (hG hstart hb1 hb2) (hG' hend hb3)).trans (le_of_eq ?_)
  ring

end KPZIdentification.DZ.Coupling

end
