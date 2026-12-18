/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Layout
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84Tail
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84SmallWitnessGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84ThinSchemeGeneral
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma84Route

/-!
- result: Lemma 8.4 (Testing beside an isolated small upper object)
- source: source/openai-tex/build/sections/08-marked-increments.tex:401-419
- step: Agreement on tests of size at most k(σ) determines every joint test of size < ν.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.4, aec.tex 3399–3405): for each `σ < ν` there is a bound `k(σ) < ν`,
uniform in the objects, such that comparisons of `v, v'` on joint tests from `U` and `C`
of size at most `k(σ)` determine their comparisons on all such tests of size `< ν`.

Assembly of aec.tex 3415–3416. `k` is the bound of `infra_84_small_witness_general`, chosen on a
tail before the frame and not depending on `H`, `H'`, or `V`. For one questioned test, the
contrapositive of `infra_84_small_witness_general` supplies a disagreeing test of size at most
`k(σ)`; `infra_84_thin_scheme_general` records that this witness still has size `< ν`. -/
theorem infra_84_determine_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hfix : DDFixedPres W DD) (_hiso : P.CommutesWithIso) (_hTA : P.TiedAlongGeneral)
    (_hcompIso : ComponentwiseIso W) (_hElig : EligibleSubclass W.eligible W.eligible)
    (hsub : Infra84Subobject W) (hstrip : Infra84Strip)
    (hembed : Infra84Embed W) (h67 : Infra84Cor67 W) (_hbound : Infra84Bound W) :
    ∃ T, ∃ hE : EligibleSubclass W.eligible T, Lemma84TestingOn W P ⟨hE.1, hE.2.1⟩ := by
  obtain ⟨tail⟩ :=
    infra_84_tail W _hpack _harr _hfix _hiso _hTA _hcompIso _hElig
  obtain ⟨layout⟩ :=
    infra_84_layout_type_general W P _hpack _harr _hfix _hiso _hTA _hcompIso _hElig
      tail hsub hstrip hembed h67
  have hready := tail.ready
  obtain ⟨T, hE, hTsub, k, hk⟩ := infra_84_small_witness_general W P _hpack _hTA tail layout
  have hT : Tail W.eligible T := ⟨hE.1, hE.2.1⟩
  have hTsource : T ⊆ tail.source.data.T := fun _ hμ => layout.source_subset (hTsub hμ)
  have hreadyT := hready.restrict hTsource
  refine ⟨T, hE, k, ?_⟩
  intro ν hν σ hσ
  obtain ⟨hlt, hwitness⟩ := hk ν hν σ hσ
  refine ⟨hlt, ?_⟩
  intro μ hμ hνμ M M' hM hM' iso isoX isoY C Tt Tt' aC aC' cT cT' uT uT'
    haC haC' hcT hcT' huT huT' hfix hsq hsq' hb hb' htypes α v v' hα hAgree
    ιU ιC ZU ZC hbig
  by_contra hdis
  let F : Infra84Frame W P := {
    ν := ν, μ := μ, hν := Tail.mem hT hν, hμ := Tail.mem hT hμ, hνμ := hνμ
    M := M, M' := M', hM := hM, hM' := hM'
    iso := iso, isoX := isoX, isoY := isoY
    C := C, Tt := Tt, Tt' := Tt'
    aC := aC, aC' := aC', cT := cT, cT' := cT', uT := uT, uT' := uT'
    haC := haC, haC' := haC', hcT := hcT, hcT' := hcT', huT := huT, huT' := huT'
    hfix := hfix, hsq := hsq, hsq' := hsq'
    hb := hb, hb' := hb', htypes := htypes
    questU := ιU, questC := ιC, ZU := ZU, ZC := ZC, hquest := hbig
    T := T, hνT := hν, hμT := hμ, ready := hreadyT
  }
  obtain ⟨-, ιU', ιC', ZU', ZC', hle, -, hdis'⟩ :=
    hwitness F rfl hμ v v' hα hdis
  have hclose : #ιU' + #ιC' ≤ k ν σ ∧ #ιU' + #ιC' < ν :=
    ⟨hle, infra_84_thin_scheme_general hle hlt⟩
  exact hdis' (hAgree ZU' ZC' hclose.1)

end
end AEC
