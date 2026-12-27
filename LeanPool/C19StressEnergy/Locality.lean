/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
/-
Downstream port of gpartin/LeanStressEnergyDerivation at fafdcd9bffcc3a0e0457168619d78bc5fb8c193c.
The MIT source notice is retained in LeanPool/C19StressEnergy.lean.
-/
module

public import LeanPool.C19StressEnergy.CenteredBalance

/-! # Action-derived local forces and one-step field locality -/

@[expose] public section

namespace StressEnergy

open LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site Edge : Type} [Fintype Site] [Fintype Edge]

/-- Two complete native states agree on a specified set of sites. Both complex
three-component fields are compared; no continuum readout is involved. -/
def agreesOn (region : Site → Prop) (q r : State Site) : Prop :=
  ∀ i, region i → atSite q i = atSite r i

/-- The one-bond halo of a region in the exact native bond graph. -/
def bondHalo (bond : Edge → Bond Site) (region : Site → Prop) (j : Site) : Prop :=
  region j ∨ ∃ e, (region (bond e).source ∧ (bond e).target = j) ∨
    (region (bond e).target ∧ (bond e).source = j)

omit [Fintype Site] [Fintype Edge] in
theorem region_in_bondHalo (bond : Edge → Bond Site)
    (region : Site → Prop) (i : Site) (hi : region i) :
    bondHalo bond region i := Or.inl hi

omit [Fintype Site] in
theorem agreesOn_mono {small large : Site → Prop} {q r : State Site}
    (hsub : ∀ i, small i → large i) (h : agreesOn large q r) :
    agreesOn small q r := by
  intro i hi
  exact h i (hsub i hi)

omit [Fintype Site] in
private theorem psi_eq_of_atSite {q r : State Site} {i : Site}
    (h : atSite q i = atSite r i) : q.psi i = r.psi i :=
  congrArg Prod.fst h

omit [Fintype Site] in
private theorem chi_eq_of_atSite {q r : State Site} {i : Site}
    (h : atSite q i = atSite r i) : q.chi i = r.chi i :=
  congrArg Prod.snd h

omit [Fintype Site] in
/-- The onsite force reads only the two field values at its own site. -/
theorem onsiteGradient_congr {q r : State Site} {i : Site}
    (hi : atSite q i = atSite r i) :
    onsiteGradient q i = onsiteGradient r i := by
  have hp := psi_eq_of_atSite hi
  have hc := chi_eq_of_atSite hi
  simp [onsiteGradient, hp, hc]

omit [Fintype Site] in
/-- A bond force reads only its two endpoint states, including reciprocal χ
feedback and the χ spring. -/
theorem endpointGradient_congr {q r : State Site} (e : Bond Site) (i : Site)
    (hs : atSite q e.source = atSite r e.source)
    (ht : atSite q e.target = atSite r e.target)
    (hi : atSite q i = atSite r i) :
    endpointGradient q e i = endpointGradient r e i := by
  have hps := psi_eq_of_atSite hs
  have hcs := chi_eq_of_atSite hs
  have hpt := psi_eq_of_atSite ht
  have hct := chi_eq_of_atSite ht
  have hpi := psi_eq_of_atSite hi
  have hci := chi_eq_of_atSite hi
  simp [endpointGradient, areaGradient, springGradient, bondAreaDifference,
    chiBondDifference, hps, hcs, hpt, hct, hpi, hci]

omit [Fintype Site] in
/-- Exact locality of the complete action gradient: agreement on a region and
its one-bond halo determines every acceleration in the region. -/
theorem siteGradient_congr (bond : Edge → Bond Site)
    (region : Site → Prop) {q r : State Site}
    (h : agreesOn (bondHalo bond region) q r) (i : Site) (hi : region i) :
    siteGradient q bond i = siteGradient r bond i := by
  classical
  have hsite : atSite q i = atSite r i := h i (Or.inl hi)
  unfold siteGradient
  congr 1
  · exact onsiteGradient_congr hsite
  · apply Finset.sum_congr rfl
    intro e _
    let b := bond e
    by_cases hs : b.source = i
    · have hsource : atSite q b.source = atSite r b.source := by simpa [hs] using hsite
      have htarget : atSite q b.target = atSite r b.target :=
        h b.target (Or.inr ⟨e, Or.inl ⟨hs ▸ hi, rfl⟩⟩)
      have he := endpointGradient_congr b i hsource htarget hsite
      simp only [b, hs, ↓reduceIte, he]
    · by_cases ht : b.target = i
      · have htarget : atSite q b.target = atSite r b.target := by simpa [ht] using hsite
        have hsource : atSite q b.source = atSite r b.source :=
          h b.source (Or.inr ⟨e, Or.inr ⟨ht ▸ hi, rfl⟩⟩)
        have he := endpointGradient_congr b i hsource htarget hsite
        simp only [b, hs, ht, ↓reduceIte, he]
      · simp [b, hs, ht]

/-- The full reciprocal Ψ–χ acceleration inherits the same one-bond
domain of dependence from the action gradient. -/
theorem acceleration_congr (bond : Edge → Bond Site)
    (region : Site → Prop) {q r : State Site}
    (h : agreesOn (bondHalo bond region) q r) (i : Site) (hi : region i) :
    atSite (LeanGauge.acceleration q bond) i =
      atSite (LeanGauge.acceleration r bond) i := by
  rw [acceleration_eq_neg_gradient, acceleration_eq_neg_gradient]
  exact congrArg Neg.neg (siteGradient_congr bond region h i hi)

/-- One synchronous native update cannot distinguish two launches inside a
region until information from the one-bond halo reaches it. -/
theorem advance_agreesOn (hstep : ℝ) (bond : Edge → Bond Site)
    (region : Site → Prop) {old now old' now' : State Site}
    (hold : agreesOn region old old')
    (hnow : agreesOn (bondHalo bond region) now now') :
    agreesOn region (LeanGauge.advance hstep bond old now)
      (LeanGauge.advance hstep bond old' now') := by
  intro i hi
  have hpold := psi_eq_of_atSite (hold i hi)
  have hcold := chi_eq_of_atSite (hold i hi)
  have hpnow := psi_eq_of_atSite (hnow i (Or.inl hi))
  have hcnow := chi_eq_of_atSite (hnow i (Or.inl hi))
  have ha := acceleration_congr bond region hnow i hi
  have hpa := psi_eq_of_atSite ha
  have hca := chi_eq_of_atSite ha
  apply Prod.ext
  · funext a
    simp [atSite, LeanGauge.advance, hpold, hpnow, hpa]
  · funext a
    simp [atSite, LeanGauge.advance, hcold, hcnow, hca]

end
end StressEnergy
