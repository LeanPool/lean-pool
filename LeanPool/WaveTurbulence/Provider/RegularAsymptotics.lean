/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
/- Imports adapted for Lean Pool from WaveTurbulence-dev at 139ea3aa8612. -/

module

public import LeanPool.WaveTurbulence.Foundations.RegularAsymptotics.B21Snap9.Bridge
public import LeanPool.WaveTurbulence.Foundations.RegularAsymptotics.RA1Trees.Main
public import LeanPool.WaveTurbulence.Foundations.RegularAsymptotics.RegAsympDraft.RegularCoupleAsymptotics
public import LeanPool.WaveTurbulence.Foundations.RegularAsymptotics.RegrefDraft.Full
public import LeanPool.WaveTurbulence.Frozen.Defs.GNode
public import LeanPool.WaveTurbulence.Frozen.Defs.Garden
public import LeanPool.WaveTurbulence.Frozen.Defs.InputRemainder
public import LeanPool.WaveTurbulence.Frozen.Defs.KQstar
public import LeanPool.WaveTurbulence.Frozen.Defs.KTstar
public import LeanPool.WaveTurbulence.Frozen.Defs.LayeredGarden
public import LeanPool.WaveTurbulence.Frozen.Defs.Mom
public import LeanPool.WaveTurbulence.Frozen.Defs.RegBound
public import LeanPool.WaveTurbulence.Frozen.Defs.RegChainApp
public import LeanPool.WaveTurbulence.Frozen.Defs.RegChainDecodesTree
public import LeanPool.WaveTurbulence.Frozen.Defs.RegChainJBtree
public import LeanPool.WaveTurbulence.Frozen.Defs.RegChainLonePath
public import LeanPool.WaveTurbulence.Frozen.Defs.RegChainTreeLinks
public import LeanPool.WaveTurbulence.Frozen.Defs.RegCplApp
public import LeanPool.WaveTurbulence.Frozen.Defs.RegCplDecodes
public import LeanPool.WaveTurbulence.Frozen.Defs.RegCplDominantRegChainDominant
public import LeanPool.WaveTurbulence.Frozen.Defs.RegCplJBRegChainJBchain
public import LeanPool.WaveTurbulence.Frozen.Defs.RegCplLinks
public import LeanPool.WaveTurbulence.Frozen.Defs.RegCplMstarRegChainNstar
public import LeanPool.WaveTurbulence.Frozen.Defs.RegCplRegChain
public import LeanPool.WaveTurbulence.Frozen.Defs.RegCplSizeRegChainSize
public import LeanPool.WaveTurbulence.Frozen.Defs.RegCplWfRegChainWf
public import LeanPool.WaveTurbulence.Frozen.Defs.SNormR
public import LeanPool.WaveTurbulence.Frozen.Defs.SpecialSets
public import LeanPool.WaveTurbulence.Frozen.Defs.TTree
public import LeanPool.WaveTurbulence.Frozen.Defs.TTreeNodes
public import LeanPool.WaveTurbulence.Frozen.Defs.TTreePath
public import LeanPool.WaveTurbulence.Frozen.Defs.TimeBox
public import LeanPool.WaveTurbulence.Frozen.Defs.TimeBoxGt
public import LeanPool.WaveTurbulence.Frozen.Defs.WTParams
public import LeanPool.WaveTurbulence.Frozen.Defs.WTParamsN
public import LeanPool.WaveTurbulence.Frozen.Defs.WTPrefix
public import LeanPool.WaveTurbulence.Frozen.Defs.WkeTaylorTerm
public import LeanPool.WaveTurbulence.Frozen.Defs.XNorm00Restr
public import LeanPool.WaveTurbulence.Frozen.Defs.XNormRestr

/-!
# Provider for the single-layer asymptotics

This combines the regular-couple estimate in `RegAsymp.regular_couple_asymptotics` and the
regular-tree estimate in `RegAsymp.ra1Tree` via `Regref.regularAsymptotics_of_obligations`.
-/

public section

open MeasureTheory Finset Set
open scoped ENNReal

namespace WaveTurbulence.Provider

open TTree

theorem regularAsymptotics : WTPrefix fun P =>
    ∀ p : ℕ, p < P.D → ∀ r : ℕ, r ≤ p → ∀ R : Mom P.d → ℝ, InputRemainder P R r →
    ∀ n : ℕ, n ≤ P.N (p + 1) ^ 4 →
      let F : Mom P.d → ℝ := fun k => P.φ (P.δ * r) k + R k
      -- (1) regular couples
      (∀ Q : RegCpl, Q.wf = true → Q.size = 2 * n → ∀ LG : LayeredGarden 2, Q.Decodes LG.garden →
        (∀ a, LG.layer a = r) →
        XNormRestr P.η (30 * P.d) (30 * P.d) (timeBox r r) Set.univ
          (fun ts k => KQstar P.L P.γ P.δ (fun _ => F) LG (ts 0) (ts 1) k -
            Q.app P.δ r F (ts 0) (ts 1) k) ≤ regBound P n 1) ∧
      -- (2) regular trees
      (∀ X : RegChain, X.wf = true → X.size = 2 * n → ∀ LG : LayeredGarden 1,
        X.DecodesTree LG.garden → ∀ q' : ℕ, q' ≤ r →
        (∀ a : GNode LG.garden.tree, LG.layer a = if a.val.2 = X.lonePath then q' else r) →
        XNormRestr P.η (30 * P.d) 0 (timeBoxGt r q') Set.univ
          (fun ts k => KTstar P.L P.γ P.δ (fun _ => F) LG (ts 0) (ts 1) k -
            X.app P.δ r F (LG.garden.sig 0) (ts 0) (ts 1) k) ≤ regBound P n 1) ∧
      -- (3) the factors
      (∀ Q : RegCpl, Q.wf = true → Q.dominant = true → Q.size = 2 * n →
        XNorm00Restr (V := Unit) (1 - P.η) (timeBox r r) Set.univ
            (fun ts _ => (Q.JB r (ts 0) (ts 1) : ℂ)) ≤ ENNReal.ofReal (P.C₁ * P.C₁ ^ n) ∧
          ∀ Z ∈ specialSets Q.links,
            SNormR (30 * P.d) (30 * P.d) (Q.Mstar F Z (0, []) (1, [])) ≤
              ENNReal.ofReal (P.C₁ * P.C₁ ^ n)) ∧
      (∀ X : RegChain, X.wf = true → X.dominant = true → X.size = 2 * n → ∀ ζ : ℤˣ,
        ∀ q' : ℕ, q' ≤ r →
        XNorm00Restr (V := Unit) (1 - P.η) (timeBoxGt r q') Set.univ
            (fun ts _ => (X.JBtree r (ts 0) (ts 1) : ℂ)) ≤ ENNReal.ofReal (P.C₁ * P.C₁ ^ n) ∧
          ∀ Z ∈ specialSets (X.treeLinks ζ),
            SNormR (30 * P.d) 0 (X.Nstar F Z ζ (0, [])) ≤ ENNReal.ofReal (P.C₁ * P.C₁ ^ n)) ∧
      -- (4) the WKE identity (corrected regref1-5)
      (r = p → (∀ k, R k = 0) → ∀ t ∈ Icc (p : ℝ) (p + 1), ∀ k : Mom P.d,
        ∑ᶠ (Q : RegCpl) (_ : Q.wf = true ∧ Q.dominant = true ∧ Q.size = 2 * n),
            Q.app P.δ p F t t k =
          (wkeTaylorTerm (P.φ (P.δ * p)) P.δ p n t k : ℂ)) :=
  WaveTurbulence.Regref.regularAsymptotics_of_obligations
    (WaveTurbulence.B21Snap9.RA1Couple_of_F80 WaveTurbulence.RegAsymp.regular_couple_asymptotics)
    WaveTurbulence.RegAsymp.ra1Tree

end WaveTurbulence.Provider
