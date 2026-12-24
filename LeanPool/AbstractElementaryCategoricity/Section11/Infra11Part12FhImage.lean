/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FhPresent
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FhDominated
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FhOcc
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part12FhFaces

/-!
- result: Claim 11.12 (Bounded rank cost and chosen coordinates), in `G_L`
- source: source/openai-tex/build/sections/11-geometric-systems.tex:765-766
- step: "Call its image U." (aec.tex 4528)
- The embedded hull, re-pieced to extend the pieces of `X`, is an object of `G_L` (4332) and a
  subextension `X → U → Y`; domination over `X + d` transfers along the identification.
- note: assembly (Dec 15) of fh_present, fh_dominated, fh_occ, fh_faces. REPAIR OF STUB
  DECOMPOSITION. The earlier obstruction note (the realized object need not share the vertex
  bijection of X) is answered by GLSchemeBase.arrow_exists: its SchemeFacesAgreeP includes equality
  of the face vertex maps, so the realized object comes with an agreeing scheme arrow.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Geometric half of the hull step ("Call its image U") of Claim 11.12. -/
theorem infra_11_12_fh_image (K : AbstractElementaryClass.{u}) (S : SystemShape.{u})
    (W : WorkingScheme K S) (_hpack : IsWorkingPackage W) [CategoricalUnbounded K] {n : ℕ}
    {L : Set (Finset (Fin n))} {D : MinimalData K} (Gd : GLSchemeData W D n L)
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (T : Set Cardinal.{u}) (hTe : EligibleSubclass W.eligible T) (hT : Tail W.eligible T) :
    ∃ T', EligibleSubclass T T' ∧ ∃ hT' : Tail W.eligible T',
      FiniteHullImage K S W Gd T' hT' := by
  classical
  have hTT : EligibleSubclass T T := ⟨subset_rfl, hTe.2.1, hTe.2.2⟩
  refine ⟨T, hTT, hT, ?_⟩
  intro μ hμ X Z Y sf hsf sz hsz sk hsk f hf hcomp ι d b hι hb hbd
  obtain ⟨U, k, hk, kinv, hkinv, geo, hl, hr, hgeoP, hgeoF⟩ :=
    infra_11_12_fh_present K S W Gd hD hls0 μ (Tail.mem hT hμ) X Z sz hsz
  have hsh := W.comp kinv sk hkinv hsk
  obtain ⟨h, hh⟩ := (Gd.permitted_iff μ μ _ _ U Y (SystemArrow.comp kinv sk)).1 hsh
  have hsg := W.comp sz k hsz hk
  have hc : SystemArrow.comp (SystemArrow.comp sz k) (SystemArrow.comp kinv sk) = sf := by
    rw [← hcomp]
    apply SystemArrow.ext
    intro v
    ext x
    simp [SystemArrow.comp, hl]
  have hocc : ∀ i, (SystemArrow.comp kinv sk).mapOcc (k.mapOcc (b i)) =
      (Gd.F Y).occOf (d i).1 (d i).2 := by
    intro i
    rw [← hbd i]
    change (⟨(b i).1, sk.onVertex (b i).1 (kinv.onVertex (b i).1 (k.onVertex (b i).1 (b i).2))⟩ :
      Occurrence K S _) = ⟨(b i).1, sk.onVertex (b i).1 (b i).2⟩
    rw [hl]
  choose dU hdU1 hdU2 using fun i =>
    infra_11_12_fh_occ h (SystemArrow.comp kinv sk) (Gd.F U) (Gd.F Y) hh (k.mapOcc (b i))
      (d i).1 (d i).2 (hocc i)
  refine ⟨U, SystemArrow.comp sz k, hsg, SystemArrow.comp kinv sk, hsh, geo, h,
    fun s hs => (Gd.G U).piece s hs \ geo.onVertex s '' (Gd.G X).piece s hs,
    ⟨hc, hgeoF, hh, hgeoP, ?_, fun s hs => ⟨Set.disjoint_sdiff_right,
      Set.union_sdiff_cancel (geo.extends_piece s hs)⟩⟩, dU, hdU2, ?_⟩
  · exact infra_11_12_fh_faces geo h f _ _ (Gd.F X) (Gd.F U) (Gd.F Y) hgeoF hh (hc ▸ hf)
  · have heq : (fun i => (Gd.F U).occOf (d i).1 (dU i)) = fun i => k.mapOcc (b i) :=
      funext hdU1
    rw [heq]
    exact infra_11_12_fh_dominated sz hsz k hk kinv hkinv hl hr b
      (hι.trans_le (W.eligible_infinite μ (Tail.mem hT hμ))) hb

end
end AEC
