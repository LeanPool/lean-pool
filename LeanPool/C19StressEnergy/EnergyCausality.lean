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

public import LeanPool.C19StressEnergy.CausalCone

/-! # Regional energy agreement under finite native updates -/

@[expose] public section

namespace StressEnergy

open BigOperators LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site Edge : Type} [Fintype Site] [Fintype Edge]

/-- The native potential of one directed bond. The energy partition counts
both directed copies with the share fixed by the original action. -/
def nativeBondEnergy (q : State Site) (b : Bond Site) : ℝ :=
  exteriorAreaBond 19 q b + substrateChiSpringBond q b

omit [Fintype Site] in
theorem nativeBondEnergy_congr {q q' : State Site} (b : Bond Site)
    (hs : atSite q b.source = atSite q' b.source)
    (ht : atSite q b.target = atSite q' b.target) :
    nativeBondEnergy q b = nativeBondEnergy q' b := by
  have hps : q.psi b.source = q'.psi b.source := congrArg Prod.fst hs
  have hcs : q.chi b.source = q'.chi b.source := congrArg Prod.snd hs
  have hpt : q.psi b.target = q'.psi b.target := congrArg Prod.fst ht
  have hct : q.chi b.target = q'.chi b.target := congrArg Prod.snd ht
  simp [nativeBondEnergy, exteriorAreaBond, substrateChiSpringBond,
    hps, hcs, hpt, hct]

omit [Fintype Site] in
theorem onsiteEnergy_congr {q q' : State Site} (i : Site)
    (h : atSite q i = atSite q' i) :
    substrateSitePotential 19 q i = substrateSitePotential 19 q' i := by
  have hp : q.psi i = q'.psi i := congrArg Prod.fst h
  have hc : q.chi i = q'.chi i := congrArg Prod.snd h
  simp [substrateSitePotential, hp, hc]

omit [Fintype Site] in
theorem siteKinetic_congr {v v' : State Site} (i : Site)
    (h : atSite v i = atSite v' i) :
    siteKinetic (atSite v i) = siteKinetic (atSite v' i) :=
  congrArg siteKinetic h

omit [Fintype Site] in
theorem bondShare_zero_of_outside
    (region : Finset Site) (b : Bond Site)
    (hs : b.source ∉ region) (ht : b.target ∉ region) :
    bondShare region b = 0 := by
  classical
  simp [bondShare, indicator, hs, ht]

omit [Fintype Site] [Fintype Edge] in
/-- Every bond with nonzero regional share has both endpoint values in the
one-bond halo. The halo is taken from the actual bond list, not a continuum
distance or a user-chosen propagation speed. -/
theorem bond_endpoints_in_halo (bond : Edge → Bond Site)
    (region : Finset Site) (e : Edge)
    (hboundary : (bond e).source ∈ region ∨ (bond e).target ∈ region) :
    bondHalo bond (· ∈ region) (bond e).source ∧
      bondHalo bond (· ∈ region) (bond e).target := by
  rcases hboundary with hs | ht
  · exact ⟨Or.inl hs, Or.inr ⟨e, Or.inl ⟨hs, rfl⟩⟩⟩
  · exact ⟨Or.inr ⟨e, Or.inr ⟨ht, rfl⟩⟩, Or.inl ht⟩

omit [Fintype Site] in
/-- A regional native energy measurement needs only the state and velocity in
the region and its one-bond halo. This includes the nonlinear χ well, Ψ–χ
coupling, area energy, and χ spring; no term is dropped. -/
theorem regionEnergy_congr
    (bond : Edge → Bond Site) (region : Finset Site)
    {q q' v v' : State Site}
    (hq : agreesOn (bondHalo bond (· ∈ region)) q q')
    (hv : agreesOn (bondHalo bond (· ∈ region)) v v') :
    regionEnergy region q v bond = regionEnergy region q' v' bond := by
  classical
  have hkin : regionKinetic region v = regionKinetic region v' := by
    unfold regionKinetic
    apply Finset.sum_congr rfl
    intro i hi
    exact siteKinetic_congr i (hv i (Or.inl hi))
  have hsite : (∑ i ∈ region, substrateSitePotential 19 q i) =
      ∑ i ∈ region, substrateSitePotential 19 q' i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact onsiteEnergy_congr i (hq i (Or.inl hi))
  have hbond : (∑ e, bondShare region (bond e) * nativeBondEnergy q (bond e)) =
      ∑ e, bondShare region (bond e) * nativeBondEnergy q' (bond e) := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases hs : (bond e).source ∈ region
    · obtain ⟨hsrc, htgt⟩ := bond_endpoints_in_halo bond region e (Or.inl hs)
      rw [nativeBondEnergy_congr (bond e) (hq _ hsrc) (hq _ htgt)]
    · by_cases ht : (bond e).target ∈ region
      · obtain ⟨hsrc, htgt⟩ := bond_endpoints_in_halo bond region e (Or.inr ht)
        rw [nativeBondEnergy_congr (bond e) (hq _ hsrc) (hq _ htgt)]
      · rw [bondShare_zero_of_outside region (bond e) hs ht]
        simp
  unfold regionEnergy regionPotential
  rw [hkin, hsite]
  simp only [nativeBondEnergy] at hbond
  rw [hbond]

omit [Fintype Site] in
/-- The finite-step velocity readout is local in the same two committed
layers. It is not assumed to be a fundamental first-order velocity field. -/
theorem stepVelocity_agreesOn (h : ℝ) (region : Site → Prop)
    {old now old' now' : State Site}
    (hold : agreesOn region old old')
    (hnow : agreesOn region now now') :
    agreesOn region (stepVelocity h old now) (stepVelocity h old' now') := by
  intro i hi
  have hpo : old.psi i = old'.psi i := congrArg Prod.fst (hold i hi)
  have hco : old.chi i = old'.chi i := congrArg Prod.snd (hold i hi)
  have hpn : now.psi i = now'.psi i := congrArg Prod.fst (hnow i hi)
  have hcn : now.chi i = now'.chi i := congrArg Prod.snd (hnow i hi)
  apply Prod.ext
  · funext a
    simp [atSite, stepVelocity, hpo, hpn]
  · funext a
    simp [atSite, stepVelocity, hco, hcn]

/-- Regional energy measured from the current layer and its actual centered
two-layer velocity. -/
def measuredRegionEnergy (h : ℝ) (bond : Edge → Bond Site)
    (region : Finset Site) (layers : State Site × State Site) : ℝ :=
  regionEnergy region layers.2 (stepVelocity h layers.1 layers.2) bond

/-- A perturbation beyond the `(n+1)`-bond cone cannot change the regional
energy after `n` native updates. The extra bond is necessary because the
regional potential shares bonds that cross the region boundary. -/
theorem measured_energy_finite_domain
    (h : ℝ) (bond : Edge → Bond Site) (region : Finset Site)
    (n : ℕ) {old now old' now' : State Site}
    (hold : agreesOn (iteratedBondHalo bond n (bondHalo bond (· ∈ region))) old old')
    (hnow : agreesOn (iteratedBondHalo bond n (bondHalo bond (· ∈ region))) now now') :
    measuredRegionEnergy h bond region (nativeRunPair h bond old now n) =
      measuredRegionEnergy h bond region (nativeRunPair h bond old' now' n) := by
  obtain ⟨hpre, hcur⟩ := pair_finite_domain h bond n
    (bondHalo bond (· ∈ region)) hold hnow
  unfold measuredRegionEnergy
  exact regionEnergy_congr bond region hcur
    (stepVelocity_agreesOn h (bondHalo bond (· ∈ region)) hpre hcur)

end
end StressEnergy
