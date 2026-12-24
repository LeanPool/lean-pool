/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82PointedGeneralSupport
public import LeanPool.AbstractElementaryCategoricity.Section7.RelativeIsolation
public import LeanPool.AbstractElementaryCategoricity.Section7.MixedLevel
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MarkPositionalGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MarkTypeIsoGeneral
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
public import LeanPool.AbstractElementaryCategoricity.Section8.MarkedPair
public import LeanPool.AbstractElementaryCategoricity.Section7.RetractionPair
public import LeanPool.AbstractElementaryCategoricity.Section7.Results
public import LeanPool.AbstractElementaryCategoricity.Section7.Lemma72Mixed

/-! # Reflect general -/

@[expose] public section

namespace AEC
section

universe u

open Cardinal FirstOrder Function


open Classical in
/-- Composition of marked arrows (general `W`). -/
noncomputable def infra82MarkedCompGeneral {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N L : MarkedPair K S W P} (f : MarkedArrow K S W P M N)
    (g : MarkedArrow K S W P N L) : MarkedArrow K S W P M L where
  onX := SystemArrow.comp f.onX g.onX
  onY := SystemArrow.comp f.onY g.onY
  onX_arrow := W.comp f.onX g.onX f.onX_arrow g.onX_arrow
  onY_arrow := W.comp f.onY g.onY f.onY_arrow g.onY_arrow
  comm := by
    rw [← SystemArrow.comp_assoc, f.comm, SystemArrow.comp_assoc, g.comm, ← SystemArrow.comp_assoc]
  markMap := f.markMap.trans g.markMap
  preserves_mark := fun i => by
    have h1' : f.onY.mapOcc (M.b i) = N.b (f.markMap i) := f.preserves_mark i
    have h2' : g.onY.mapOcc (N.b (f.markMap i)) = L.b (g.markMap (f.markMap i)) :=
      g.preserves_mark (f.markMap i)
    exact (congrArg g.onY.mapOcc h1').trans h2'

open Classical in
/-- The small mark read through `σ`, as a tuple over `M₂.X`. -/
def infra82MarkViaGeneral {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M₁ M₂ : MarkedPair K S W P} (σ : M₁.bIdx ≃ M₂.bIdx) :
    TupleOver K S W M₂.hμ M₂.X :=
  ⟨M₂.μ, M₂.hμ, M₂.Y, M₂.incl, M₂.incl_arrow, M₁.bIdx, fun k => M₂.b (σ k)⟩


open Classical in
/-- Reindex a Galois equality to the common index `q.idx` (`infra_73_sgt_uncommon`, general `W`). -/
theorem infra_82_sgt_uncommon_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {q q' : TupleOver K S W hμ A} {ι : Type u} {e : q.idx ≃ ι} {e' : q'.idx ≃ ι}
    (h : SameGaloisType q q' e e') :
    SameGaloisType q q' (e.trans e'.symm) (Equiv.refl q'.idx) := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
  intro k
  have hv := hval (e' k)
  rw [Equiv.symm_apply_apply] at hv
  exact hv


open Classical in
/-- Galois transitivity at one base level when every host sits at the amalgamation level `μ`. -/
theorem infra_82_sgt_trans_amalg_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (hpack : IsWorkingPackage W) (hap : General.AmalgamationAt W hμ) {A : W.Object μ hμ}
    {t1 t2 t3 : TupleOver K S W hμ A} {e12 : t1.idx ≃ t2.idx} {e32 : t3.idx ≃ t2.idx}
    (hν1 : t1.ν = μ) (hν2 : t2.ν = μ) (hν3 : t3.ν = μ)
    (h12 : SameGaloisType t1 t2 e12 (Equiv.refl t2.idx))
    (h32 : SameGaloisType t2 t3 (Equiv.refl t2.idx) e32) :
    SameGaloisType t1 t3 e12 e32 :=
  General.isolation_trans hpack hap hν1 hν2 hν3 h12 h32

open Classical in
/-- Pull a Galois equality of a carried mark back along a marked arrow: the carried mark of `N`
read over `M.X` along `f.onX` and the mark of `M` have the same type over `M.X` (the witness is
`f.onY` followed by the old witness). -/
theorem infra_82_sgt_pull_mark_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {M N : MarkedPair K S W P} (f : MarkedArrow K S W P M N) {ι κ : Type u} (τ : ι → M.bIdx)
    {t : TupleOver K S W M.hμ M.X} {a : ι ≃ κ} {c : t.idx ≃ κ}
    (h : SameGaloisType ((asTuple N.incl N.incl_arrow (fun k => N.b (f.markMap (τ k)))).restrict
      f.onX f.onX_arrow) t a c) :
    SameGaloisType (asTuple M.incl M.incl_arrow (fun k => M.b (τ k))) t a c := by
  rcases h with ⟨ρ, hρ, top, g1, g2, hg1, hg2, hc, hv⟩
  refine ⟨ρ, hρ, top, SystemArrow.comp f.onY g1, g2, W.comp _ _ f.onY_arrow hg1, hg2,
    fun v => ?_, fun i => ?_⟩
  · have h : (f.onY.onVertex v).comp (M.incl.onVertex v) =
        (N.incl.onVertex v).comp (f.onX.onVertex v) :=
      congrArg (fun φ => SystemArrow.onVertex φ v) f.comm
    rw [← hc v]
    ext x
    exact congrArg (fun y => g1.onVertex v y) (DFunLike.congr_fun h x)
  · have h' : f.onY.mapOcc (M.b (τ (a.symm i))) = N.b (f.markMap (τ (a.symm i))) :=
      f.preserves_mark (τ (a.symm i))
    exact (congrArg g1.mapOcc h').trans (hv i)

open Classical in
/-- Collapse the two matchings of a Galois equality into one matching `φ`. -/
theorem infra_82_sgt_collapse_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A : W.Object μ hμ}
    {κ : Type u} {t1 t2 : TupleOver K S W hμ A} {e1 : t1.idx ≃ κ} {e2 : t2.idx ≃ κ}
    (h : SameGaloisType t1 t2 e1 e2) (φ : t1.idx ≃ t2.idx)
    (heq : ∀ j, e2.symm (e1 j) = φ j) :
    SameGaloisType t1 t2 φ (Equiv.refl _) := by
  rcases h with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
  refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, fun i => ?_⟩
  have h := hv (e1 (φ.symm i))
  have ht : e2.symm (e1 (φ.symm i)) = i := by rw [heq, Equiv.apply_symm_apply]
  rw [Equiv.symm_apply_apply, ht] at h
  exact h

open Classical in
/-- Bookkeeping of positional matchings for `infra_82_mark_reflect_general`. -/
theorem infra_82_reflect_pointwise_general {B1 A1 A2 B2 BN AN : Type u} {F : Type*}
    (r1 : B1 ≃ A1) (a1 : A1 ≃ F) (a2 : A2 ≃ F) (r2 : B2 ≃ A2) (rN : BN ≃ AN) (aN : AN ≃ F)
    (j : B1) :
    r1.symm (a1.symm (aN (rN (rN.symm (aN.symm (a2 (r2 (r2.symm (a2.symm (a1 (r1 j))))))))))) =
      j := by
  simp

open Classical in
/-- **Marks reflect from a larger level (general `W`; mark marginal of mixed reflection).**
Lemma 8.2 (aec.tex 3323): "Moreover, comparisons of bounded pair tuples are preserved and
reflected when two pairs at one common small level are mapped to two pairs at a common larger
eligible level. All tuple lengths and the bounds needed for the comparison are strictly below the
smaller level." Marked arrows `f₁ : M₁ → N₁`, `f₂ : M₂ → N₂` and a marked arrow `β : N₁ → N₂`
matching the marks along `f₁⁻¹ ∘ σ ∘ f₂`: every structural isomorphism `e : M₁.X ≅ M₂.X` carries
`tp(b₁/M₁.X)` to the type of `M₂`'s mark read through `σ`.
REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): the stub had the threshold shape (`∃ θ`,
levels in `R` above `θ`), which cannot absorb the closure refinements the proof uses: uniqueness of
free lifts (Theorem 6.10 "at a sufficiently closed level", 2710, `infra_610s_unique`) and
amalgamation (Theorem 6.6 "At sufficiently closed levels, C has amalgamation", 2643,
`infra_79s_amalgam_subclass`). It now returns an eligible subclass `T` of `R` (as
`infra_82_mixed_preserve_lift_list`, 96ab7a5) and takes `[CategoricalUnbounded K]` (as
`lemma_8_2`). Nothing in Lean called the old form. Proof: port of `infra_82_mark_reflect_single`;
its positional step is `infra_82_mark_positional_general` (uniqueness plus
`infra_82_mark_tied_general`), its Galois transitivities are `General.isolation_trans` at the
amalgamation levels `N₂.μ` and `M₁.μ`, and the iso step is `infra_82_mark_type_iso_general`. -/
theorem infra_82_mark_reflect_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K]
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} (hpack : IsWorkingPackage W)
    (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T, ∀ {M₁ M₂ N₁ N₂ : MarkedPair K S W P}
    (f₁ : MarkedArrow K S W P M₁ N₁) (f₂ : MarkedArrow K S W P M₂ N₂)
    (β : MarkedArrow K S W P N₁ N₂) (σ : M₁.bIdx ≃ M₂.bIdx)
    (_hβσ : β.markMap = f₁.markMap.symm.trans (σ.trans f₂.markMap))
    (_hM : M₁.μ = M₂.μ) (_hN : N₁.μ = N₂.μ) (_hlev : M₁.μ ≤ N₁.μ)
    (_hMT : M₁.μ ∈ T) (_hNT : N₁.μ ∈ T)
    (e : SystemArrow K S (W.asSystem M₁.hμ M₁.X) (W.asSystem M₂.hμ M₂.X))
    (he : W.permitted (X := M₁.X) (Y := M₂.X) e)
    (_hbij : ∀ v, Function.Bijective (e.onVertex v)),
    SameGaloisType (asTuple M₁.incl M₁.incl_arrow M₁.b)
      ((infra82MarkViaGeneral σ).restrict e he) (Equiv.refl _) (Equiv.refl _) := by
  classical
  obtain ⟨T1, hT1, Hpos⟩ := infra_82_mark_positional_general W P hpack hTA R hR
  have hT1W : EligibleSubclass W.eligible T1 := ⟨fun _ h => hR.1 (hT1.1 h), hT1.2⟩
  obtain ⟨T, hT, Ham⟩ := infra_79s_amalgam_subclass W hpack T1 hT1W
  refine ⟨T, ⟨fun _ h => hT1.1 (hT.1 h), hT.2⟩, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ β σ hβσ hM hN hlev hMT hNT e he hbij
  have hM2T : M₂.μ ∈ T := hM ▸ hMT
  have hN2T : N₂.μ ∈ T := hN ▸ hNT
  have hlevg : M₁.μ ≤ N₂.μ := hN ▸ hlev
  have hlev₂ : M₂.μ ≤ N₂.μ := hM ▸ hN ▸ hlev
  let g := infra82MarkedCompGeneral f₁ β
  -- positional step at `N₂` for `β ∘ f₁` and for `f₂`
  have PQ := Hpos M₁ N₂ g (hT.1 hMT) (hT.1 hN2T) hlevg
  have Pf := Hpos M₂ N₂ f₂ (hT.1 hM2T) (hT.1 hN2T) hlev₂
  -- Galois transitivity at the amalgamation level `N₂.μ`
  have PQ' := infra_82_sgt_uncommon_general PQ
  have Pf' := SameGaloisType.symm (infra_82_sgt_uncommon_general Pf)
  have H := General.isolation_trans hpack (Ham _ hN2T N₂.hμ) rfl rfl rfl PQ' Pf'
  -- `β ∘ f₁` carries the small mark to `N₂`'s mark through `σ` and `f₂`
  have hg : (fun k => N₂.b (g.markMap k)) = fun k => N₂.b (f₂.markMap (σ k)) := by
    funext k
    change N₂.b (β.markMap (f₁.markMap k)) = _
    rw [hβσ]
    simp
  rw [hg] at H
  -- restrict along `f₂.onX` and pull both sides back along `f₂.onY`
  have Hr := infra_82_sameGalois_restrict_general f₂.onX f₂.onX_arrow H
  have H1 := infra_82_sgt_pull_mark_general f₂ σ Hr
  have H2 := infra_82_sgt_pull_mark_general f₂ (fun k => k) (SameGaloisType.symm H1)
  have D := infra_82_sameGalois_restrict_general e he (SameGaloisType.symm H2)
  -- the iso step at the amalgamation level `M₁.μ`
  have I := infra_82_mark_type_iso_general hpack P hiso M₁ M₂ hM (Ham _ hMT M₁.hμ) e he hbij
  have D' := SameGaloisType.swap_refl (infra_82_sgt_uncommon_general (SameGaloisType.symm D))
  have F := General.isolation_trans hpack (Ham _ hMT M₁.hμ) rfl hM.symm hM.symm I D'
  refine infra_82_sgt_collapse_general F (Equiv.refl _) (fun j => ?_)
  exact infra_82_reflect_pointwise_general M₁.realEq (P.arity M₁.hμ M₁.X) (P.arity M₂.hμ M₂.X)
    M₂.realEq N₂.realEq (P.arity N₂.hμ N₂.X) j


end
end AEC
