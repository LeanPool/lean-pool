/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.MarkedPair
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralIsolation
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82PointedGeneralSupport

/-!
- result: Lemma 8.2 (The pair isomorphism test), reflection step, mark marginal
- source: source/openai-tex/build/sections/08-marked-increments.tex:22-24
- step: Definition 8.1 "The assignment commutes with isomorphisms"
- excerpt: "A stationary finite prescription for C assigns to every object X a type p_X of a finite
  tuple, with specified component sorts. The assignment commutes with isomorphisms, ..."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Reindex both matchings of a Galois equality by one further equivalence. -/
theorem infra_82_sgt_reindex_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {t1 t2 : TupleOver K S W hμ A} {ι κ : Type u} {e1 : t1.idx ≃ ι} {e2 : t2.idx ≃ ι}
    (h : SameGaloisType t1 t2 e1 e2) (Y : ι ≃ κ) :
    SameGaloisType t1 t2 (e1.trans Y) (e2.trans Y) := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  exact ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun i => hv (Y.symm i)⟩

/-- Move the second matching of a Galois equality onto the first. -/
theorem infra_82_sgt_uncommon_iso_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {q q' : TupleOver K S W hμ A} {ι : Type u} {e : q.idx ≃ ι} {e' : q'.idx ≃ ι}
    (h : SameGaloisType q q' e e') :
    SameGaloisType q q' (e.trans e'.symm) (Equiv.refl q'.idx) := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun k => ?_⟩
  have h := hv (e' k)
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- **Structural isomorphisms of bases carry the mark's type (any scheme).** General-`W` port of
`infra_82_mark_type_iso_single`: if the prescription commutes with isomorphisms (Definition 8.1,
3303 "The assignment commutes with isomorphisms"), a structural isomorphism `e : N₁.X ≅ N₂.X` of
the bases of two marked pairs at one level carries `tp(b₁/N₁.X)` to `tp(b₂/N₂.X)`, the marks matched
by list position through the realizations and `arity`. Interpretation (Dec 8, not a repair): the
Galois-type compositions are made at a level with amalgamation (`hap`; Theorem 6.6, 2643 "At
sufficiently closed levels, C has amalgamation"), as in `infra_82_mark_type_auto`. -/
theorem infra_82_mark_type_iso_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hpack : IsWorkingPackage W) (P : StationaryPrescription K S W)
    (hiso : P.CommutesWithIso) (N₁ N₂ : MarkedPair K S W P) (hN : N₁.μ = N₂.μ)
    (hap : General.AmalgamationAt W N₁.hμ)
    (e : SystemArrow K S (W.asSystem N₁.hμ N₁.X) (W.asSystem N₂.hμ N₂.X))
    (he : W.permitted (X := N₁.X) (Y := N₂.X) e)
    (hbij : ∀ v, Function.Bijective (e.onVertex v)) :
    SameGaloisType (asTuple N₁.incl N₁.incl_arrow N₁.b)
      ((asTuple N₂.incl N₂.incl_arrow N₂.b).restrict e he)
      (N₁.realEq.trans (((P.arity N₁.hμ N₁.X).trans (P.arity N₂.hμ N₂.X).symm).trans
        N₂.realEq.symm)) (Equiv.refl _) := by
  obtain ⟨μ₁, hμ₁, X₁, Y₁, i₁, hi₁, bI₁, b₁, er₁, r₁, d₁⟩ := N₁
  obtain ⟨μ₂, hμ₂, X₂, Y₂, i₂, hi₂, bI₂, b₂, er₂, r₂, d₂⟩ := N₂
  change μ₁ = μ₂ at hN
  subst hN
  -- "The assignment commutes with isomorphisms" (3303)
  have hk := hiso X₁ X₂ e he hbij
  have hR₂e := infra_82_sameGalois_restrict_general e he r₂
  -- Galois transitivity at the amalgamation level (Theorem 6.6)
  have A := General.isolation_trans (p := P.assign hμ₁ X₁)
    (q := (P.assign hμ₂ X₂).restrict e he) (r := (asTuple i₂ hi₂ b₂).restrict e he) hpack hap
    (by exact P.assign_level hμ₁ X₁) (by exact P.assign_level hμ₂ X₂) rfl hk (SameGaloisType.symm
      hR₂e)
  have A' := infra_82_sgt_uncommon_iso_general A
  have R1' := infra_82_sgt_reindex_general r₁
    (((P.arity hμ₁ X₁).trans (P.arity hμ₁ X₂).symm).trans er₂.symm)
  exact General.isolation_trans (p := asTuple i₁ hi₁ b₁) (q := P.assign hμ₁ X₁)
    (r := (asTuple i₂ hi₂ b₂).restrict e he) hpack hap rfl (by exact P.assign_level hμ₁ X₁) rfl
      R1' A'


end
end AEC
