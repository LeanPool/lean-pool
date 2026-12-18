/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FiniteHull
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FiniteBound

/-!
- result: Claim 11.12, first assertion, in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:751-753
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Claim 11.12, first assertion. -/
theorem infra_11_12_finite (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T)
    (hfresh : FreeLiftFresh K S W Gd T hT) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FiniteRankCost K S W Gd T' hT' := by
  obtain ⟨T2, hE2, hT2, hhull⟩ := infra_11_12_finite_hull K S W hpack Gd hD hls0 T hTe hT
  obtain ⟨T3, hE3, hT3, hbd⟩ := infra_11_12_finite_bound K S W hpack Gd hD hls0 T2
    (EligibleSubclass.trans hE2 hTe) hT2 (hfresh.mono hE2.1)
  refine ⟨T3, EligibleSubclass.trans hE3 hE2, hT3, ?_⟩
  intro μ hμ X Y sf hsf f hfa ι d hd
  obtain ⟨U, sg, hsg, sh, hsh, g, h, extra, hsub, dU, hdU, hdom⟩ :=
    hhull μ (hE3.1 hμ) X Y sf hsf f hfa d hd
  have : Finite ι := Cardinal.lt_aleph0_iff_finite.mp hd
  exact ⟨U, sg, hsg, sh, hsh, g, h, extra, hsub, fun i => ⟨dU i, hdU i⟩,
    hbd μ hμ X U Y sf hsf sg hsg sh hsh f g h extra hfa hsub
      (fun i => (Gd.F U).occOf (d i).1 (dU i)) hdom⟩

end
end AEC
