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

public import LeanPool.C19StressEnergy.Locality

/-! # Finite domains of dependence for the native two-layer update -/

@[expose] public section

namespace StressEnergy

open LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site Edge : Type} [Fintype Site] [Fintype Edge]

/-- The set of sites whose initial data can influence a requested region after
`n` synchronous updates. This is built solely from native bonds. -/
def iteratedBondHalo (bond : Edge → Bond Site) :
    ℕ → (Site → Prop) → Site → Prop
  | 0, region => region
  | n + 1, region => iteratedBondHalo bond n (bondHalo bond region)

/-- A pair of committed layers is the complete state of the Verlet substrate.
The update reads both layers and advances both native fields simultaneously. -/
def nativePairStep (h : ℝ) (bond : Edge → Bond Site)
    (layers : State Site × State Site) : State Site × State Site :=
  (layers.2, LeanGauge.advance h bond layers.1 layers.2)

/-- Repeated native two-layer updates from the two committed initial layers. -/
def nativeRunPair (h : ℝ) (bond : Edge → Bond Site)
    (old now : State Site) : ℕ → State Site × State Site
  | 0 => (old, now)
  | n + 1 => nativePairStep h bond (nativeRunPair h bond old now n)

theorem nativeRunPair_zero (h : ℝ) (bond : Edge → Bond Site)
    (old now : State Site) :
    nativeRunPair h bond old now 0 = (old, now) := rfl

theorem nativeRunPair_succ (h : ℝ) (bond : Edge → Bond Site)
    (old now : State Site) (n : ℕ) :
    nativeRunPair h bond old now (n + 1) =
      nativePairStep h bond (nativeRunPair h bond old now n) := rfl

/-- A perturbation outside the `n`-bond causal cone cannot alter either field
on either committed layer in the target region after `n` updates. This uses the
full reciprocal action force rather than an imposed wave equation. -/
theorem pair_finite_domain (h : ℝ) (bond : Edge → Bond Site)
    (n : ℕ) (region : Site → Prop)
    {old now old' now' : State Site}
    (hold : agreesOn (iteratedBondHalo bond n region) old old')
    (hnow : agreesOn (iteratedBondHalo bond n region) now now') :
    agreesOn region (nativeRunPair h bond old now n).1
      (nativeRunPair h bond old' now' n).1 ∧
    agreesOn region (nativeRunPair h bond old now n).2
      (nativeRunPair h bond old' now' n).2 := by
  induction n generalizing region with
  | zero =>
      exact ⟨hold, hnow⟩
  | succ n ih =>
      have hpre : agreesOn (bondHalo bond region)
          (nativeRunPair h bond old now n).1
          (nativeRunPair h bond old' now' n).1 :=
        (ih (bondHalo bond region) hold hnow).1
      have hcur : agreesOn (bondHalo bond region)
          (nativeRunPair h bond old now n).2
          (nativeRunPair h bond old' now' n).2 :=
        (ih (bondHalo bond region) hold hnow).2
      constructor
      · exact agreesOn_mono (fun i hi => Or.inl hi) hcur
      · exact advance_agreesOn h bond region
          (agreesOn_mono (fun i hi => Or.inl hi) hpre) hcur

/-- The preceding result applies to any chosen scalar or vector readout that
only examines the native state at sites in the target region. -/
theorem local_readout_finite_domain (h : ℝ) (bond : Edge → Bond Site)
    (n : ℕ) (region : Site → Prop)
    (readout : (Site → SiteVector) → ℝ)
    (hread : ∀ f g, (∀ i, region i → f i = g i) → readout f = readout g)
    {old now old' now' : State Site}
    (hold : agreesOn (iteratedBondHalo bond n region) old old')
    (hnow : agreesOn (iteratedBondHalo bond n region) now now') :
    readout (atSite (nativeRunPair h bond old now n).2) =
      readout (atSite (nativeRunPair h bond old' now' n).2) := by
  exact hread _ _ (pair_finite_domain h bond n region hold hnow).2

/-- The causal result includes all six field components, not only Ψ or a
linearized carrier: agreement of the complete pair is proved componentwise. -/
theorem psi_chi_finite_domain (h : ℝ) (bond : Edge → Bond Site)
    (n : ℕ) (region : Site → Prop)
    {old now old' now' : State Site}
    (hold : agreesOn (iteratedBondHalo bond n region) old old')
    (hnow : agreesOn (iteratedBondHalo bond n region) now now')
    (i : Site) (hi : region i) :
    (nativeRunPair h bond old now n).2.psi i =
        (nativeRunPair h bond old' now' n).2.psi i ∧
      (nativeRunPair h bond old now n).2.chi i =
        (nativeRunPair h bond old' now' n).2.chi i := by
  have he := (pair_finite_domain h bond n region hold hnow).2 i hi
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

end
end StressEnergy
