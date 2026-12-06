/-
Copyright (c) 2026 Vasily Ilin, Brian Nugent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, Brian Nugent
-/
module

public import LeanPool.GrothendieckVanishing.ClosedImmersionPushforward

/-!
# Closed-immersion cohomology

Cohomological consequences of closed inclusions used in the Grothendieck vanishing proof.

## Main results

* `PushforwardHIso` — pushforward along a closed inclusion preserves sheaf cohomology, as
  an isomorphism in every degree.
* `subsingleton_sheafH_of_closedImmersion_middle` — vanishing of `Hⁿ` of the middle term in
  the closed-immersion short exact sequence, given vanishing for the kernel and the pullback.

The closed-inclusion stalk, exactness, and adjunction-unit short exact sequence API live
in `ClosedImmersion.lean`. LES-facing `Sheaf.H` wrappers come from `CohomologyAPI.lean`,
and the flasque infrastructure from `FlasqueVanishing.lean`.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Abelian Limits Opposite

/-- A stalk of the kernel of restriction to a closed subset vanishes if the
corresponding stalk of the ambient sheaf vanishes off that subset. -/
theorem closedImmersionSES_stalk_kernel_eq_zero
    {X : TopCat.{u}} {Z : Set X} (hZ : IsClosed Z)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (x : X)
    (outsideZero : x ∉ Z →
      ∀ a : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj F.obj, a = 0)
    (a : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
      (closedImmersionSES (Z := Z) (hZ := hZ) F).X₁.obj) : a = 0 := by
  let S := closedImmersionSES (Z := Z) (hZ := hZ) F
  have hSE := closedImmersionSES_shortExact (Z := Z) (hZ := hZ) F
  by_cases hx : x ∈ Z
  · exact stalk_zero_of_ses_g_iso S hSE x
      (TopCat.closedIncl_unit_stalk_isIso (C := AddCommGrpCat.{u}) (hs := hZ) F ⟨x, hx⟩) a
  · exact stalk_zero_of_shortExact_kernel S hSE x (outsideZero hx) a

/-- Closed-immersion step: if the kernel term of the closed-immersion
short exact sequence and the pullback to the closed subset have subsingleton
cohomology in degree `n`, then so does the ambient sheaf. -/
theorem subsingleton_sheafH_of_closedImmersion_middle
    {X : TopCat.{u}} (Z : Set X) (hZ : IsClosed Z)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (n : ℕ)
    (h₁ : Subsingleton
      (Sheaf.H ((closedImmersionSES (Z := Z) (hZ := hZ) F).X₁) n))
    (h₃ : Subsingleton
      (Sheaf.H
        ((TopCat.Sheaf.pullback AddCommGrpCat.{u} (TopCat.closedIncl hZ)).obj
          F) n)) :
    Subsingleton (Sheaf.H F n) := by
  let closedIncl := TopCat.closedIncl hZ
  let FZ := ((TopCat.Sheaf.pullback AddCommGrpCat.{u} closedIncl).obj F)
  let S := closedImmersionSES (Z := Z) (hZ := hZ) F
  have hSE := closedImmersionSES_shortExact (Z := Z) (hZ := hZ) F
  have h₁' : Subsingleton (Sheaf.H S.X₁ n) := by simpa [S] using h₁
  have hPush : Subsingleton (Sheaf.H S.X₃ n) := by
    let : Subsingleton (Sheaf.H FZ n) := by simpa [closedIncl, FZ] using h₃
    simpa [S, closedImmersionSES, closedIncl, FZ] using
      (ConcreteCategory.bijective_of_isIso
        (PushforwardHIso Z hZ FZ n).hom).surjective.subsingleton
  have : Mono S.f := hSE.mono_f
  have hCok : Subsingleton (Sheaf.H (cokernel S.f) n) := by
    let hSgCok : IsColimit (CokernelCofork.ofπ S.g S.zero) := hSE.gIsCokernel
    let e :=
      (sheafCohomologyFunctor X n).mapIso
        ((cokernelIsCokernel S.f).coconePointUniqueUpToIso hSgCok)
    let : Subsingleton ↑((sheafCohomologyFunctor X n).obj
        (CokernelCofork.ofπ S.g S.zero).pt) := hPush
    exact (ConcreteCategory.bijective_of_isIso e.hom).injective.subsingleton
  change Subsingleton (Sheaf.H S.X₂ n)
  exact subsingleton_sheafH_of_shortExact_middle S.f n h₁' hCok
