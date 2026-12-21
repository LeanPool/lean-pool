/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Layout
public import LeanPool.AbstractElementaryCategoricity.Section8.DDFixed
public import LeanPool.AbstractElementaryCategoricity.Section8.TiedAlongGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84ReadySubclass
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83ValuesGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83ValueIso
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83OrderArrows

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:391-399
- step: Chain the Lemma 8.3 tail through Lemma 7.2, the strip, and Corollary 6.7.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The 8.3 data together with the concrete evaluation that generated it. Keeping this source
construction preserves the base chart `JH` and its natural presentation for the 8.4 strip step. -/
structure Infra84TailData {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (DD : DistinguishedData W) where
  /-- The eligible tail on which the strip layout and its comparison are available. -/
  E : Set Cardinal.{u}
  hE : EligibleSubclass W.eligible E
  /-- The eligible levels used by the sample and template construction. -/
  R : Set Cardinal.{u}
  hRE : R ⊆ E
  /-- The construction supplying the marked-pair template and its source data. -/
  source : Template83Construction W P R DD
  chart : Template83ChartProvenance source.data
  presentIso : ∀ M N : MarkedPair K S W P, M.μ ∈ source.data.T → M.μ = N.μ →
    ∃ arr : MarkedArrow K S W P M N,
      (∀ v, Function.Bijective (arr.onX.onVertex v)) ∧
      ∀ v, Function.Bijective (arr.onY.onVertex v)
  ready : Infra84Ready W W.eligible source.data.T

/-- Forget the construction details only after the presentation source is retained separately. -/
noncomputable def Infra84TailData.toLemma83Data {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} {P : StationaryPrescription K S W}
    {DD : DistinguishedData W} (B : Infra84TailData W P DD) (hpack : IsWorkingPackage W)
    (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso) : Lemma83Data W P := by
  let C := B.source
  let val := fun (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] hI =>
    C.data.val C.vertexLS C.boundedArity C.allDominated I hI
  let eX := fun (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] hI =>
    C.data.eX I hI
  let eY := fun (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] hI =>
    C.data.eY I hI
  let hV := C.data.values C.vertexLS C.boundedArity C.allDominated
  refine {
    template := C.data.F
    T := C.data.T
    hT := C.data.hT
    val := val
    eX := eX
    eY := eY
    values := hV.1
    arrows := infra_83_order_arrows W P hpack harr hiso C.data.F C.data.T val eX eY hV
    present := fun M hM => ?_
  }
  have hinf : ℵ₀ ≤ M.μ := W.eligible_infinite M.μ M.hμ
  have hcard : #(M.μ.ord.ToType) = M.μ := Cardinal.mk_ord_toType M.μ
  have : Nonempty (M.μ.ord.ToType) := by
    rw [← Cardinal.mk_ne_zero_iff, hcard]
    exact (Cardinal.aleph0_pos.trans_le hinf).ne'
  have hI : #(M.μ.ord.ToType) ∈ C.data.T := by
    rw [hcard]
    exact hM
  refine ⟨M.μ.ord.ToType, inferInstance, inferInstance, inferInstance, hI, hcard, ?_⟩
  have hlev : M.μ = (val _ hI).μ := ((hV.1 _ hI).1.trans hcard).symm
  exact B.presentIso M (val _ hI) hM hlev

/-- REPAIR OF STUB DECOMPOSITION (not of the paper). aec.tex 3399: "Let ν < µ be sufficiently
closed levels where Lemma 8.3 holds." aec.tex 3417: "Close ν under the testing and placement
costs for this fixed layout." `infra_84_ready_subclass` supplies an eligible subclass `E`
on which `Infra84Ready` holds at every level. `D` is the Lemma 8.3 data of
`infra_83_values_general` with that class as `R`, so `D.T ⊆ E`, and readiness restricts
to `D.T`. Frame-level statements still take whatever `D` they are given. -/
theorem infra_84_tail {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {DD : DistinguishedData W} (harr : Section8Arrows W DD) (hfix : DDFixedPres W DD)
    {P : StationaryPrescription K S W} (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible) :
    Nonempty (Infra84TailData W P DD) := by
  classical
  obtain ⟨E, hE, hreadyE⟩ := infra_84_ready_subclass W hW hElig
  obtain ⟨Tiso, hTiso, hIso⟩ :=
    infra_83_value_iso W P hW harr hiso hcompIso hElig E hE
  have hTisoW : EligibleSubclass W.eligible Tiso := EligibleSubclass.trans hTiso hE
  obtain ⟨R, hRTiso, source, hchart⟩ :=
    infra_83_construction_general W P hW harr hfix hiso hTA hcompIso hElig Tiso hTisoW
  have hsourceE : R ⊆ E := fun μ hμ => hTiso.1 (hRTiso hμ)
  have hready : Infra84Ready W W.eligible source.data.T := {
    same := fun μ hμ σ hσ hσμ =>
      hreadyE.same μ (hsourceE (source.data.hTR hμ)) σ hσ hσμ
    mixed := fun ν μ hν hμ hνμ σ hσ =>
      hreadyE.mixed ν μ (hsourceE (source.data.hTR hν))
        (hsourceE (source.data.hTR hμ)) hνμ σ hσ
    hembed := by
      obtain ⟨TT, hsub⟩ := hreadyE.hembed
      exact ⟨TT, fun μ hμ => hsub (hsourceE (source.data.hTR hμ))⟩
    h67 := fun hνT hμT hν hμ hνμ A B N f i hf hi =>
      hreadyE.h67 (hsourceE (source.data.hTR hνT))
        (hsourceE (source.data.hTR hμT)) hν hμ hνμ A B N f i hf hi
    unique := fun ν μ hνT hμT hν hμ hle A B f hf p qB qB' eB eB' hp hidx hq hq' hTF hTF' =>
      hreadyE.unique ν μ (hsourceE (source.data.hTR hνT))
        (hsourceE (source.data.hTR hμT)) hν hμ hle f hf p qB qB' eB eB' hp hidx hq hq' hTF hTF'
  }
  exact ⟨{
    E := E
    hE := hE
    R := R
    hRE := hsourceE
    source := source
    chart := hchart.chart
    presentIso := fun M N hM hMN => hIso M N (hRTiso (source.data.hTR hM)) hMN
    ready := hready
  }⟩

end
end AEC
