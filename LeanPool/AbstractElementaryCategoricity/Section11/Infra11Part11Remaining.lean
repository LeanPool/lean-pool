/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11FreeLift
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11Product
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11Dominated

/-!
# Hole tip `infra_11_11_remaining`

Claim 11.11. One tail carries the free-lift clause; it is refined (REPAIR OF STUB DECOMPOSITION,
Dec 14) to levels where Theorem 6.10 free lifts exist (`infra_11_11_pp_levels`, aec.tex 2773 "We
use the refinements of the eligible levels required in Section 6."); the product clause uses that
freshness;
the bounded clause uses the product,
on the sufficiently closed levels of Theorem 7.13 (aec.tex 3270), a subclass of the tail.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Remaining hole extracted from `infra_11_11_assemble`. -/
theorem infra_11_11_remaining (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
      (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (hT5 : ∃ T5 : Set Cardinal.{u}, EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass W.eligible T ∧ ∃ hT : Tail W.eligible T,
      FreeLiftFresh K S W Gd T hT ∧
      FiniteFreshProduct K S W Gd T hT ∧
      BoundedFreshHull K S W Gd T hT := by
  obtain ⟨T0, hTe0, hT0, hfree0⟩ := infra_11_11_free_lift K S W hpack Gd hD hls0 hT5
  obtain ⟨T, hsub0, hlift⟩ := infra_11_11_pp_levels W hpack T0 hTe0
  have hTe : EligibleSubclass W.eligible T := EligibleSubclass.trans hsub0 hTe0
  have hT : Tail W.eligible T := ⟨hTe.1, hTe.2.1⟩
  have hfree : FreeLiftFresh K S W Gd T hT := hfree0.mono hsub0.1
  have hprod := infra_11_11_product K S W hpack Gd hD hls0 T hT hfree hlift
  obtain ⟨T', hsub, hT', hdom⟩ :=
    infra_11_11_dominated K S W hpack Gd T hTe hT hprod
  exact ⟨T', EligibleSubclass.trans hsub hTe, hT', hfree.mono hsub.1, hprod.mono hsub.1,
    hdom⟩

end
end AEC
