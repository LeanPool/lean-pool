/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1112

/-!
- result: Claim 11.12, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:765-766
- step: an occurrence of U whose image in Y is the face occurrence of y is the face occurrence of a
  preimage of y under the agreeing G_L arrow.
- excerpt: aec.tex 4528 "Call its image U."; 4332 "The basis partition witnesses the definition; it
  is not named in the system structure."
- note: proved (Dec 15). Split (Dec 15), REPAIR OF STUB DECOMPOSITION: split of
  `infra_11_12_fh_image` ("Call its image U", aec.tex 4528). Route: SchemeFacesAgreeP at the vertex
  of the occurrence; faces are equivalences.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The face occurrence of a carried element is the original occurrence. -/
theorem SchemeFace.occOf_castCarrier {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {U : W.Object μ hμ}
    {n : ℕ} {L : Set (Finset (Fin n))} {G : GeometricSystem K n L} (F : SchemeFace W hμ U G)
    (w : S.Vertex) (t : Finset (Fin n)) (e : F.vertex w = t)
    (z : ((W.asSystem hμ U).obj w).carrier) :
    F.occOf t (castCarrier e (F.carrier w z)) = ⟨w, z⟩ := by
  subst e
  have key : ∀ w' (hw : w' = w) (h : F.vertex w = F.vertex w'),
      (⟨w', (F.carrier w').symm (castCarrier h (F.carrier w z))⟩ :
        Occurrence K S (W.asSystem hμ U)) = ⟨w, z⟩ := by
    rintro w' rfl h
    simp [castCarrier]
  exact key _ (F.vertex.symm_apply_apply w) _

/-- Copied from `PointedSystemMap.onVertex_castCarrier` (infra_11_12_bd_limit), to keep this file
independent of that node. -/
theorem PointedSystemMap.onVertex_castCarrier_occ {K : AbstractElementaryClass.{u}}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D} (g : PointedSystemMap PX PY)
    {s t : Finset (Fin n)} (e : s = t) (w : (X.vertex s).carrier) :
    g.onVertex t (castCarrier e w) = castCarrier e (g.onVertex s w) := by
  subst e; rfl

/-- Reading an occurrence through agreeing faces (aec.tex 4528). -/
theorem infra_11_12_fh_occ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {U : W.Object μ hμ} {Y : W.Object ν hν} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {Gu Gy : GeometricSystem K n L} {PU : Gu.IsPointed D}
    {PY : Gy.IsPointed D} (h : PointedSystemMap PU PY)
    (sh : SystemArrow K S (W.asSystem hμ U) (W.asSystem hν Y))
    (Fu : SchemeFace W hμ U Gu) (Fy : SchemeFace W hν Y Gy)
    (hag : SchemeFacesAgreeP h sh Fu Fy) (o : Occurrence K S (W.asSystem hμ U))
    (t : Finset (Fin n)) (y : (Gy.vertex t).carrier) (ho : sh.mapOcc o = Fy.occOf t y) :
    ∃ x : (Gu.vertex t).carrier, Fu.occOf t x = o ∧ h.onVertex t x = y := by
  obtain ⟨w, ov⟩ := o
  have h1 : w = Fy.vertex.symm t := congrArg Sigma.fst ho
  have et : Fy.vertex w = t := by rw [h1]; simp
  subst et
  have hB := SchemeFace.occOf_castCarrier Fy w (Fy.vertex w) rfl ((Fy.carrier w).symm y)
  simp only [Equiv.apply_symm_apply] at hB
  have hB' : Fy.occOf (Fy.vertex w) y = ⟨w, (Fy.carrier w).symm y⟩ := hB
  rw [hB'] at ho
  have h2 : sh.onVertex w ov = (Fy.carrier w).symm y := eq_of_heq (Sigma.mk.inj_iff.1 ho).2
  obtain ⟨hv, hagx⟩ := hag w
  refine ⟨castCarrier hv (Fu.carrier w ov), SchemeFace.occOf_castCarrier Fu w _ hv ov, ?_⟩
  rw [PointedSystemMap.onVertex_castCarrier_occ, ← hagx, h2]
  simp

end
end AEC
