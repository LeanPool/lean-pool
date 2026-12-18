/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra83Remaining
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra84Remaining
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra85Remaining
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra86Remaining

/-!
# Parent module (assemble + paper goals)

Hole tips are in separate `infra_*.lean` modules. Shared defs/setup live in
`ResultsSupport.lean`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Lemma 8.2** (The pair isomorphism test; restated cycle 95 to the English). English:
"After a further closure refinement, marked pairs exist over every object X. An isomorphism
e : X ≅ X′ extends to an isomorphism (X, Y, b) ≅ (X′, Y′, b′). More precisely, for bounded tuples
t and t′ in the respective pair structures, such an extension can take t to t′ if and only if e
takes the indicated base entries to their counterparts and transports tp(t, b/X) to
tp(t′, b′/X′)." Hypotheses are the Section 8 conventions: the working package (Definition 5.2,
`IsWorkingPackage`) and arrows = componentwise strong embeddings (`Section8Arrows`); an
isomorphism is a vertexwise bijective arrow (`IsOrdinaryScheme`). The prescription is assumed to
commute with isomorphisms (`StationaryPrescription.CommutesWithIso`, Definition 8.1). Prop 7.5(2)
for the pointed clause is the paper leaf `infra_75_iso_arbitrary` (package + ordinary; Section 8
packaging stays on this lemma). In clause (3) the marks are matched by list position along `σ`
(a `MarkedArrow` carries `markMap`). Further English clauses, also stated: "Same-level arrows
preserve bounded pair orbits. Moreover, comparisons of bounded pair tuples are preserved and
reflected when two pairs at one common small level are mapped to two pairs at a common larger
eligible level. All tuple lengths and the bounds needed for the comparison are strictly below the
smaller level." (clauses 4 and 5, via `PairOrbitEq`). -/
theorem lemma_8_2 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral) (_hcompIso : ComponentwiseIso W)
    (_hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ hT : Tail W.eligible T,
      -- marked pairs exist over every object
      (∀ μ (hμ : μ ∈ T) (X : W.Object μ (Tail.mem hT hμ)),
        ∃ M : MarkedPair K S W P, M.μ = μ ∧
          ∃ e : SystemArrow K S (W.asSystem _ X) (W.asSystem _ M.X),
            W.permitted (X := X) (Y := M.X) e ∧ ∀ v, Function.Bijective (e.onVertex v)) ∧
      -- an isomorphism of bases extends to an isomorphism of the pairs
      (∀ (M N : MarkedPair K S W P)
        (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        M.μ ∈ T → N.μ ∈ T →
        (∀ v, Function.Bijective (e.onVertex v)) →
        W.permitted (X := M.X) (Y := N.X) e →
        ∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧
          ∀ v, Function.Bijective (arr.onY.onVertex v)) ∧
      -- pointed form: an extension matching the marks along `σ` (list positions) can take `t`
      -- to `t′` iff `e` matches the base entries and transports `tp(t, b/X)` to `tp(t′, b′/X′)`
      (∀ (M N : MarkedPair K S W P)
        (e : SystemArrow K S (W.asSystem M.hμ M.X) (W.asSystem N.hμ N.X)),
        M.μ ∈ T → N.μ ∈ T →
        (∀ v, Function.Bijective (e.onVertex v)) →
        ∀ (he : W.permitted (X := M.X) (Y := N.X) e) (σ : M.bIdx ≃ N.bIdx)
          {ι : Type u} (t : ι → Occurrence K S (W.asSystem M.hμ M.Y))
          (t' : ι → Occurrence K S (W.asSystem N.hμ N.Y)), #ι < M.μ →
          ((∃ arr : MarkedArrow K S W P M N, arr.onX = e ∧ arr.markMap = σ ∧
              (∀ v, Function.Bijective (arr.onY.onVertex v)) ∧
              ∀ i, arr.onY.mapOcc (t i) = t' i) ↔
            ((∀ i (x : Occurrence K S (W.asSystem M.hμ M.X)), t i = M.incl.mapOcc x →
                t' i = N.incl.mapOcc (e.mapOcc x)) ∧
              SameGaloisType (asTuple M.incl M.incl_arrow (Sum.elim t M.b))
                (markedJointOver M N e he σ t') (Equiv.refl _) (Equiv.refl _)))) ∧
      -- same-level arrows preserve bounded pair orbits
      (∀ (M N : MarkedPair K S W P) (f : MarkedArrow K S W P M N), M.μ ∈ T → M.μ = N.μ →
        ∀ {ι : Type u} (t₁ t₂ : ι → Occurrence K S (W.asSystem M.hμ M.Y)), #ι < M.μ →
          (PairOrbitEq M M (Equiv.refl _) t₁ t₂ →
            PairOrbitEq N N (Equiv.refl _) (fun i => f.onY.mapOcc (t₁ i)) (fun i =>
              f.onY.mapOcc (t₂ i)))) ∧
      -- comparisons preserved and reflected from a common small level to a common larger level
      (∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          (PairOrbitEq M₁ M₂ σ t₁ t₂ ↔
            PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap)) (fun i =>
              f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)))) :=
  infra_82_assemble W P _hpack _harr _hiso hTA _hcompIso _hElig
/-- English (Lemma 8.3): assemble the marked-pair template conclusion from the
English proof-step tips. Calls each leaf; remaining hole is packaging into
`Lemma83Conclusion`. Path A `infra_83_lemma_8_3_full_single` is a board predecessor. -/
theorem infra_83_assemble {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hfix : DDFixedPres W DD)
    (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    Lemma83Conclusion W P := by
  have := infra_83_preclosure_general W P hpack harr hiso
  exact infra_83_remaining W P hpack harr hfix hiso hTA hcompIso hElig
/-- **Lemma 8.3** (The marked-pair template; restated cycle 101 to the English, see
`Lemma83Conclusion`). English: "There is a fixed set-sized finitary term template F^b such that,
on a further class of sufficiently closed eligible levels, its values on well-orders are objects of
C^b. Order embeddings give the componentwise arrows of Definition 8.1, also between such levels.
Every marked pair at a level is isomorphic to a value of this template of that size."
Hypotheses: the Section 8 conventions, with Lemma 8.2's standing hypotheses (`[CategoricalUnbounded
K]`, `hTA`, `hcompIso`, `hElig`; REPAIR OF STUB DECOMPOSITION Dec 8 night, as for `lemma_8_2`:
aec.tex 3301, 3303). Glue over `infra_83_assemble` (no sorry on the paper goal). -/
theorem lemma_8_3 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hfix : DDFixedPres W DD)
    (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral) (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    Lemma83Conclusion W P :=
  infra_83_assemble W P hpack harr hfix hiso hTA hcompIso hElig

/-- English (Lemma 8.4): assemble testing-beside-isolated-pair from English-step tips. -/
theorem infra_84_assemble {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible) :
    Lemma84Conclusion W P := by
  exact infra_84_remaining W P hpack harr hfix hiso hTA hcompIso hElig
/-- **Lemma 8.4** (Testing beside an isolated small upper object; restated cycle 95 to the
English). English: "Let ν < µ be sufficiently closed levels where Lemma 8.3 holds. Suppose
A ≤ U, A ≤ C, C ≤ T, T′ are underlying arrows, A, U are at level ν, and C, T, T′ are at level µ.
Suppose (A, U, b) is a small marked pair inside T, its specified image (A, U′, b′) is inside T′,
and the map U ≅ U′ fixes A. Suppose further that b/C and b′/C are the prescribed free extensions
and corresponding bounded tuples of U, U′, jointly with the marks, have equal types over C. For
each σ < ν there is a bound k(σ) < ν, uniform in these objects, with the following property. If
v ∈ T and v′ ∈ T′ have length at most σ, their comparisons on joint tests from U and C of total
size at most k(σ) determine their comparisons on all such tests of total size < ν. Tests in U′
are read by the specified map."
Encoding: the small pair is `M` (`A = M.X`, `U = M.Y`, level `ν = M.μ`); its image is `M'` with
a vertexwise bijective marked arrow `iso : M → M'` that fixes `A` over `C` (`iso.onX ≫ aC' = aC`);
`b/C` is the prescribed type (`P.assign C`) read in `T` and in `T′`; tests are pairs `(ZU, ZC)`
read in `T` by `uT`, `cT` and in `T′` by `iso.onY ≫ uT'`, `cT'`. `k` is chosen before the
objects (uniformity). Hypotheses: the Section 8 conventions. Glue over `infra_84_assemble`.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): Lemma 8.3's standing hypotheses
(aec.tex 3301, 3303), because the proof presents the pair by Lemma 8.3 (aec.tex 3407). -/
theorem lemma_8_4 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    [CategoricalUnbounded K] (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible) :
    Lemma84Conclusion W P :=
  infra_84_assemble W P hpack harr hfix hiso hTA hcompIso hElig
/-- Lemma 8.5: chain closure for marked pairs. -/
theorem infra_85_assemble {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible) :
    Lemma85Conclusion W P :=
  infra_85_remaining W P hpack harr hfix hiso hTA hcompIso hElig
theorem lemma_8_5 {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible) :
    Lemma85Conclusion W P :=
  infra_85_assemble W P hpack harr hfix hiso hTA hcompIso hElig
/-- English (Theorem 8.6): assemble the marked-increment working package. -/
theorem infra_86_assemble {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K]
    {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (_hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (P : StationaryPrescription K S W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible) :
    Theorem86Conclusion W DD P R := by
  have := infra_86_eligible_subclass_retained W hW R hR
  exact infra_86_remaining W hW harr _hne P R hR hfix hiso hTA hcompIso hElig
/-- **Theorem 8.6** (The marked-increment working package). Glue over `infra_86_assemble`.
`hcompIso` expresses the English convention that a structural isomorphism is a permitted,
componentwise bijection; the Section 8 arrow convention makes permitted arrows preserve the
distinguished data. The back-and-forth identifies the actual map over the common base, and the
strip argument retains its permitted realization rather than selecting an arbitrary carrier
bijection. -/
theorem theorem_8_6 {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {DD : DistinguishedData W} (harr : Section8Arrows W DD)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (P : StationaryPrescription K S W)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (hfix : DDFixedPres W DD) (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W) (hElig : EligibleSubclass W.eligible W.eligible) :
    Theorem86Conclusion W DD P R :=
  infra_86_assemble W hW harr hne P R hR hfix hiso hTA hcompIso hElig

end
end AEC
