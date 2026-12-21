/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9FirstZero
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9FirstStep
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9Second

/-!
# Theorem 11.9

aec.tex 4549 "We prove the two assertions in order, by the number of axes": induction along the
recursive definition of admissible families (Definition 11.1); at each shape the first assertion
comes from the lower shape's two assertions (or from the root at no axes), and the second from the
first, on a refined eligible subclass of the levels.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_9_assemble`. -/
theorem infra_11_9_remaining (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, ClassifyExtend D n L μ ∧ ClassifyAmalgam D n L μ := by
  induction hL with
  | nil =>
    obtain ⟨T, hT, h1⟩ := infra_11_9_first_zero K D hD hls0
    obtain ⟨T', hT', h2⟩ := infra_11_9_second K D hD hD0 hls0 Admissible.nil T hT h1
    exact ⟨T', EligibleSubclass.trans hT' hT, fun μ hμ => ⟨h1 μ (hT'.1 hμ), h2 μ hμ⟩⟩
  | step hL hQ hup ih =>
    obtain ⟨T, hT, h12⟩ := ih
    obtain ⟨T1, hT1, h1⟩ := infra_11_9_first_step K D hD hls0 hL hQ hup T hT h12
    have hT1' : EligibleSubclass Set.univ T1 := EligibleSubclass.trans hT1 hT
    obtain ⟨T2, hT2, h2⟩ :=
      infra_11_9_second K D hD hD0 hls0 (Admissible.step hL hQ hup) T1 hT1' h1
    exact ⟨T2, EligibleSubclass.trans hT2 hT1', fun μ hμ => ⟨h1 μ (hT2.1 hμ), h2 μ hμ⟩⟩

end
end AEC
