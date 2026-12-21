/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.AverageDescent
public import LeanPool.AbstractElementaryCategoricity.Section6.LocalCharacter
public import LeanPool.AbstractElementaryCategoricity.Section6.LargerLevelRealization
public import LeanPool.AbstractElementaryCategoricity.Section6.FreshStrip
public import LeanPool.AbstractElementaryCategoricity.Section6.TestCardinal
public import LeanPool.AbstractElementaryCategoricity.Section7.AllDominated
public import LeanPool.AbstractElementaryCategoricity.Section2.FiniteHull
public import LeanPool.AbstractElementaryCategoricity.Section4.ClosedLevels

/-!
# Lemma 6.17: descent through approximate retractions

Given a commuting square `A' ≤ A`, `U' ≤ U` at levels `ν ≤ μ` and a `ν`-indexed family of
arrows `rᵢ : U → A` that almost-fix `A` and send `U'` into `A'`, every short tuple of `U'`
has actual type over `A` equal to the free lift of its type over `A'`.

The restriction of each `rᵢ` through `toA` is `factorEmbedding`. A short subsequence of those
restrictions is an `ApproximationSequence` for `tp(d/A'; U')`. Same Galois type with the large
tuple is the commuting square (`toU` and `id`). Majority on queries in `A` uses a mixed-level
saturation move (generalizing `infra_610_move_query`) plus the almost-identity exceptions.
When `ν = μ` this is the same-level Lemma 6.11 path; when `ν < μ` the move uses
`IsSaturated` across levels (Cor 6.7 / `exists_saturation`).
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal FirstOrder Function

attribute [local instance] Classical.propDecidable

noncomputable section

variable {K : AbstractElementaryClass.{u}}

/-! ## Restricting approximate retractions -/

open Classical in
/-- Image of `U'` under `r ∘ toU` lands in `A'`, so `factorEmbedding` supplies `restr : U' → A'`
with `toA ∘ restr = r ∘ toU`. -/
noncomputable def infra617RestrEmb
    {P : SingleModelData K}
    {ν μ : Cardinal.{u}} {hν : ν ∈ P.eligible} {hμ : μ ∈ P.eligible}
    (A : P.scheme.Object μ hμ) (U : P.scheme.Object μ hμ)
    (A' : P.scheme.Object ν hν) (U' : P.scheme.Object ν hν)
    (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hν A') (P.scheme.asSystem hμ A))
    (toU : SystemArrow K oneVertexShape (P.scheme.asSystem hν U') (P.scheme.asSystem hμ U))
    (r : SystemArrow K oneVertexShape (P.scheme.asSystem hμ U) (P.scheme.asSystem hμ A))
    (himg : ∀ x : U'.model.carrier,
      ∃ y : A'.model.carrier,
        toA.onVertex PUnit.unit y = r.onVertex PUnit.unit (toU.onVertex PUnit.unit x)) :
    Language.Embedding K.τ U'.model.carrier A'.model.carrier :=
  factorEmbedding
    ((r.onVertex PUnit.unit).comp (toU.onVertex PUnit.unit))
    (toA.onVertex PUnit.unit) himg

open Classical in
theorem infra_617_restrEmb_strong
    {P : SingleModelData K}
    {ν μ : Cardinal.{u}} {hν : ν ∈ P.eligible} {hμ : μ ∈ P.eligible}
    (A : P.scheme.Object μ hμ) (U : P.scheme.Object μ hμ)
    (A' : P.scheme.Object ν hν) (U' : P.scheme.Object ν hν)
    (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hν A') (P.scheme.asSystem hμ A))
    (toU : SystemArrow K oneVertexShape (P.scheme.asSystem hν U') (P.scheme.asSystem hμ U))
    (r : SystemArrow K oneVertexShape (P.scheme.asSystem hμ U) (P.scheme.asSystem hμ A))
    (himg : ∀ x : U'.model.carrier,
      ∃ y : A'.model.carrier,
        toA.onVertex PUnit.unit y = r.onVertex PUnit.unit (toU.onVertex PUnit.unit x)) :
    K.Strong (infra617RestrEmb A U A' U' toA toU r himg) :=
  strong_factorEmbedding
    ((r.onVertex PUnit.unit).comp (toU.onVertex PUnit.unit))
    (toA.onVertex PUnit.unit)
    (K.strong_trans _ _ (toU.onVertex_strong PUnit.unit) (r.onVertex_strong PUnit.unit))
    (toA.onVertex_strong PUnit.unit) himg

open Classical in
/-- The factored system arrow `U' → A'`. -/
noncomputable def infra617Restr
    {P : SingleModelData K}
    {ν μ : Cardinal.{u}} {hν : ν ∈ P.eligible} {hμ : μ ∈ P.eligible}
    (A : P.scheme.Object μ hμ) (U : P.scheme.Object μ hμ)
    (A' : P.scheme.Object ν hν) (U' : P.scheme.Object ν hν)
    (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hν A') (P.scheme.asSystem hμ A))
    (toU : SystemArrow K oneVertexShape (P.scheme.asSystem hν U') (P.scheme.asSystem hμ U))
    (r : SystemArrow K oneVertexShape (P.scheme.asSystem hμ U) (P.scheme.asSystem hμ A))
    (himg : ∀ x : U'.model.carrier,
      ∃ y : A'.model.carrier,
        toA.onVertex PUnit.unit y = r.onVertex PUnit.unit (toU.onVertex PUnit.unit x)) :
    SystemArrow K oneVertexShape (P.scheme.asSystem hν U') (P.scheme.asSystem hν A') :=
  oneVertexArrow (infra617RestrEmb A U A' U' toA toU r himg)
    (infra_617_restrEmb_strong A U A' U' toA toU r himg)

open Classical in
theorem infra_617_restr_comp
    {P : SingleModelData K}
    {ν μ : Cardinal.{u}} {hν : ν ∈ P.eligible} {hμ : μ ∈ P.eligible}
    (A : P.scheme.Object μ hμ) (U : P.scheme.Object μ hμ)
    (A' : P.scheme.Object ν hν) (U' : P.scheme.Object ν hν)
    (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hν A') (P.scheme.asSystem hμ A))
    (toU : SystemArrow K oneVertexShape (P.scheme.asSystem hν U') (P.scheme.asSystem hμ U))
    (r : SystemArrow K oneVertexShape (P.scheme.asSystem hμ U) (P.scheme.asSystem hμ A))
    (himg : ∀ x : U'.model.carrier,
      ∃ y : A'.model.carrier,
        toA.onVertex PUnit.unit y = r.onVertex PUnit.unit (toU.onVertex PUnit.unit x))
    (x : U'.model.carrier) :
    toA.onVertex PUnit.unit
        ((infra617Restr A U A' U' toA toU r himg).onVertex PUnit.unit x) =
      r.onVertex PUnit.unit (toU.onVertex PUnit.unit x) :=
  factorEmbedding_apply
    ((r.onVertex PUnit.unit).comp (toU.onVertex PUnit.unit))
    (toA.onVertex PUnit.unit) himg x

/-! ## Same Galois type from the square -/

open Classical in
/-- `tp(d/A'; U')` and `(tp(toU∘d/A)) ↾ toA` are identified by `toU` and `id` on `U`. -/
theorem infra_617_same_galois
    {P : SingleModelData K}
    {ν μ : Cardinal.{u}} {hν : ν ∈ P.eligible} {hμ : μ ∈ P.eligible}
    (A : P.scheme.Object μ hμ) (U : P.scheme.Object μ hμ)
    (A' : P.scheme.Object ν hν) (U' : P.scheme.Object ν hν)
    (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hν A') (P.scheme.asSystem hμ A))
    (toU : SystemArrow K oneVertexShape (P.scheme.asSystem hν U') (P.scheme.asSystem hμ U))
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ A) (P.scheme.asSystem hμ U))
    (incl' : SystemArrow K oneVertexShape (P.scheme.asSystem hν A') (P.scheme.asSystem hν U'))
    (htoA : P.scheme.permitted (X := A') (Y := A) toA)
    (htoU : P.scheme.permitted (X := U') (Y := U) toU)
    (hincl : P.scheme.permitted (X := A) (Y := U) incl)
    (hincl' : P.scheme.permitted (X := A') (Y := U') incl')
    (hsq : ∀ v, (incl.onVertex v).comp (toA.onVertex v) =
      (toU.onVertex v).comp (incl'.onVertex v))
    {dIdx : Type u} (d : dIdx → Occurrence K oneVertexShape (P.scheme.asSystem hν U')) :
    let p := asTuple incl' hincl' d
    let q := asTuple incl hincl
      (fun i => ⟨(d i).1, toU.onVertex (d i).1 (d i).2⟩)
    SameGaloisType p (q.restrict toA htoA) (Equiv.refl dIdx) (Equiv.refl dIdx) := by
  intro p q
  refine ⟨μ, hμ, U, toU, SystemArrow.refl (P.scheme.asSystem hμ U), htoU, trivial, ?_, ?_⟩
  · intro v
    simp only [SystemArrow.refl, TupleOver.restrict, SystemArrow.comp]
    exact (hsq v).symm
  · intro i
    rfl

/-! ## Mixed move-query -/

open Classical in
/-- Saturation moves a query `Z` from `A` at `μ` into `A'` at `ν` over the concatenated
sequence copies, generalizing `infra_610_move_query` to `ν ≤ μ`. -/
theorem infra_617_move_query
    {P : SingleModelData K}
    {ν μ : Cardinal.{u}} {hν : ν ∈ P.eligible} {hμ : μ ∈ P.eligible}
    (hνμ : ν ≤ μ)
    {A' : P.scheme.Object ν hν} {A : P.scheme.Object μ hμ}
    (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hν A') (P.scheme.asSystem hμ A))
    (htoA : P.scheme.permitted (X := A') (Y := A) toA)
    {p : TupleOver K oneVertexShape P.scheme hν A'}
    (seq : ApproximationSequence p)
    {ι : Type u}
    (Z : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ A))
    (_hι : #ι ≤ seq.τ) (hιμ : #ι < ν) :
    ∃ Z0 : ι → Occurrence K oneVertexShape (P.scheme.asSystem hν A'),
      ∀ i : seq.κIndex,
        P.scheme.DiagramEq (X := A') (Y := A)
          (seqJoint (seq.family i) Z0)
          (seqJoint
            (fun j =>
              ⟨(seq.family i j).1,
                toA.onVertex (seq.family i j).1 (seq.family i j).2⟩)
            Z) := by
  classical
  let α : Type u := seq.κIndex × p.idx
  let xs : α → Occurrence K oneVertexShape (P.scheme.asSystem hν A') :=
    fun ij => seq.family ij.1 ij.2
  let base : α → Occurrence K oneVertexShape (P.scheme.asSystem hμ A) :=
    fun ij => ⟨(xs ij).1, toA.onVertex (xs ij).1 (xs ij).2⟩
  let ext : α ⊕ ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ A) :=
    Sum.elim base Z
  have hα : #α < ν := seq.concat_bounded
  have hαμ : #α < μ := hα.trans_le hνμ
  have hEqPush : P.scheme.DiagramEq (X := A') (Y := A) xs base :=
    P.scheme.diagram_preserved A' A toA htoA xs hα hαμ
  obtain ⟨Z', g, zs, -, hzs, hzsEq⟩ :=
    (SingleModelData.isSaturated (P := P)).saturated
      A' A xs base ext hα hιμ (fun i => rfl) hEqPush
  have hPushG : P.scheme.DiagramEq (X := A') (Y := Z') xs
      (fun ij => ⟨(xs ij).1, g.onVertex (xs ij).1 (xs ij).2⟩) :=
    P.scheme.diagram_preserved A' Z' g trivial xs hα hα
  have hxsZs : (fun ij => ⟨(xs ij).1, g.onVertex (xs ij).1 (xs ij).2⟩) =
      fun ij => zs (Sum.inl ij) := by
    funext ij
    exact (hzs ij).symm
  have hEqZsInl : P.scheme.DiagramEq (X := A') (Y := Z') xs (fun ij => zs (Sum.inl ij)) := by
    rw [← hxsZs]
    exact hPushG
  obtain ⟨φ, hφiso, hφ⟩ :=
    (P.scheme.diagram_iso A' Z' xs (fun ij => zs (Sum.inl ij)) hα).mp hEqZsInl
  have hφbij : Function.Bijective (φ.onVertex PUnit.unit) := hφiso PUnit.unit
  let eφ : A'.model.carrier ≃ Z'.model.carrier := Equiv.ofBijective _ hφbij
  let Z0 : ι → Occurrence K oneVertexShape (P.scheme.asSystem hν A') :=
    fun j => A'.occ (eφ.symm (Z'.val (zs (Sum.inr j))))
  let jointA : α ⊕ ι → Occurrence K oneVertexShape (P.scheme.asSystem hν A') :=
    Sum.elim xs Z0
  have hφjoint : ∀ t, zs t =
      ⟨(jointA t).1, φ.onVertex (jointA t).1 (jointA t).2⟩ := by
    intro t
    cases t with
    | inl ij =>
      change zs (Sum.inl ij) = ⟨(xs ij).1, φ.onVertex (xs ij).1 (xs ij).2⟩
      exact hφ ij
    | inr j =>
      have happly : φ.onVertex PUnit.unit (eφ.symm (Z'.val (zs (Sum.inr j)))) =
          Z'.val (zs (Sum.inr j)) := eφ.apply_symm_apply _
      change zs (Sum.inr j) = ⟨(Z0 j).1, φ.onVertex (Z0 j).1 (Z0 j).2⟩
      refine Eq.trans (SMObject.occ_val Z' (zs (Sum.inr j))).symm ?_
      refine Eq.trans (congrArg Z'.occ happly.symm) ?_
      simp only [Z0, SMObject.occ, oneVertexOcc, SMObject.val, oneVertexVal]
      rfl
  have hPushφ : P.scheme.DiagramEq (X := A') (Y := Z') jointA zs := by
    have hcard : #(α ⊕ ι) < ν := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact add_lt_of_lt (P.aleph0_le hν) hα hιμ
    have h := P.scheme.diagram_preserved A' Z' φ trivial jointA hcard hcard
    have heq : (fun t => ⟨(jointA t).1, φ.onVertex (jointA t).1 (jointA t).2⟩) = zs :=
      funext fun t => (hφjoint t).symm
    rwa [heq] at h
  have hJointExt : P.scheme.DiagramEq (X := A') (Y := A) jointA ext :=
    P.scheme.diagram_trans A' Z' A jointA zs ext hPushφ hzsEq
  refine ⟨Z0, fun i => ?_⟩
  let ρ : p.idx ⊕ ι → α ⊕ ι := fun t =>
    match t with
    | Sum.inl j => Sum.inl (i, j)
    | Sum.inr b => Sum.inr b
  have hρ : Function.Injective ρ := by
    intro x y hxy
    cases x with
    | inl j =>
      cases y with
      | inl j' =>
        simp only [ρ] at hxy
        exact congrArg Sum.inl (Prod.ext_iff.mp (Sum.inl.inj hxy)).2
      | inr k => simp [ρ] at hxy
    | inr k =>
      cases y with
      | inl j => simp [ρ] at hxy
      | inr k' =>
        simp only [ρ] at hxy
        exact congrArg Sum.inr (Sum.inr.inj hxy)
  have hL : (fun t => jointA (ρ t)) = seqJoint (seq.family i) Z0 := by
    funext t; cases t <;> rfl
  have hR : (fun t => ext (ρ t)) =
      seqJoint
        (fun j =>
          ⟨(seq.family i j).1, toA.onVertex (seq.family i j).1 (seq.family i j).2⟩) Z := by
    funext t; cases t <;> rfl
  have hpre :=
    WorkingScheme.diagramEq_precomp (W := P.scheme) A' A jointA ext ρ hρ hJointExt
  exact hL.symm ▸ hR.symm ▸ hpre

/-! ## Exception bounds from almost-identity -/

open Classical in
/-- Exception bound: indices that move some point of a short list in `A` have size at most
`|Z| + ℵ₀`. -/
theorem infra_617_almost_id_bound'
    {P : SingleModelData K}
    {μ : Cardinal.{u}} {hμ : μ ∈ P.eligible}
    {A U : P.scheme.Object μ hμ}
    {ι : Type u}
    (r : ι → SystemArrow K oneVertexShape (P.scheme.asSystem hμ U) (P.scheme.asSystem hμ A))
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ A) (P.scheme.asSystem hμ U))
    (halmost : ∀ a : Occurrence K oneVertexShape (P.scheme.asSystem hμ A),
      Finite {i : ι // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2})
    {β : Type u}
    (Z : β → Occurrence K oneVertexShape (P.scheme.asSystem hμ A)) :
    #{i : ι // ∃ b : β, (r i).onVertex (Z b).1 (incl.onVertex (Z b).1 (Z b).2) ≠ (Z b).2} ≤
      #β + aleph0 := by
  classical
  let hitSet : β → Set ι := fun z =>
    {i | (r i).onVertex (Z z).1 (incl.onVertex (Z z).1 (Z z).2) ≠ (Z z).2}
  have hpt : ∀ z, #(hitSet z) ≤ aleph0 :=
    fun z => by
      classical
      let := Fintype.ofFinite {i : ι //
          (r i).onVertex (Z z).1 (incl.onVertex (Z z).1 (Z z).2) ≠ (Z z).2}
      simp [hitSet, mk_fintype]
  have hunion : #(⋃ z, hitSet z) ≤ #β * aleph0 := by
    calc #(⋃ z, hitSet z) ≤ sum fun z => #(hitSet z) := mk_iUnion_le_sum_mk
      _ ≤ #β * ⨆ z, #(hitSet z) := sum_le_mk_mul_iSup _
      _ ≤ #β * aleph0 := mul_le_mul' le_rfl (ciSup_le' hpt)
  have hsub :
      #{i : ι // ∃ b : β, (r i).onVertex (Z b).1 (incl.onVertex (Z b).1 (Z b).2) ≠ (Z b).2} ≤
        #(⋃ z, hitSet z) := by
    refine mk_le_of_injective (f := fun i =>
      (⟨i.1, ?_⟩ : ↥(⋃ z, hitSet z))) ?_
    · rcases i.2 with ⟨b, hp⟩
      exact Set.mem_iUnion.mpr ⟨b, hp⟩
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ h
      exact Subtype.ext (congrArg Subtype.val (by simpa using h))
  have hmul : #β * aleph0 ≤ #β + aleph0 := by
    rcases eq_or_ne #β 0 with h0 | hne
    · simp [h0]
    · rcases le_or_gt #β aleph0 with hle | hgt
      · calc #β * aleph0 ≤ aleph0 * aleph0 :=
            mul_le_mul' hle le_rfl
        _ = aleph0 := aleph0_mul_aleph0
        _ ≤ #β + aleph0 := le_add_self
      · have hinf : aleph0 ≤ #β := le_of_lt hgt
        calc #β * aleph0 = #β := Cardinal.mul_eq_left hinf hinf aleph0_ne_zero
          _ ≤ #β + aleph0 := self_le_add_right _ aleph0
  exact hsub.trans (hunion.trans hmul)

/-! ## Approximation sequence scaffolding -/

open Classical in
theorem infra_617_pick_subindex {ι : Type u} {ν κ : Cardinal.{u}}
    (hι : #ι = ν) (hκ : κ ≤ ν) :
    ∃ (κIndex : Type u), ∃ (_h : #κIndex = κ), ∃ (_e : κIndex ↪ ι), True := by
  have hle : κ ≤ #ι := hι.symm ▸ hκ
  have hn : Nonempty (κ.ord.ToType ↪ ι) := by
    rwa [← Cardinal.le_def, Cardinal.mk_ord_toType]
  obtain ⟨e⟩ := hn
  exact ⟨κ.ord.ToType, Cardinal.mk_ord_toType κ, e, trivial⟩

open Classical in
theorem infra_615_recursionClosed
    (P : SingleModelData K) {μ : Cardinal.{u}} (hμ : μ ∈ infra615Closed P)
    {σ : Cardinal.{u}} (hσ : aleph0 ≤ σ) (hσμ : σ < μ) :
    μ ∈ recursionClosedLevels P σ :=
  ⟨hμ.1, fun β₀ hβ₀ => hμ.2 σ hσ hσμ β₀ hβ₀⟩


/-! ## Pull and large-sequence bounds -/


/-! ## Approximation sequence from restricted copies -/


/-! ## Majority bridges (Lemma 6.11 style, mixed levels) -/


/-! ## IsFreeLift -/

open Classical in
theorem infra_617_isFreeLift
    (P : SingleModelData K) (σ : Cardinal.{u}) (_hσ : aleph0 ≤ σ)
    {ν μ : Cardinal.{u}} {hν : ν ∈ P.eligible} {hμ : μ ∈ P.eligible} (_hνμ : ν ≤ μ)
    (_hrecν : ν ∈ recursionClosedLevels P σ) (_hσSuccν : Order.succ σ ≤ ν)
    {A' : P.scheme.Object ν hν} {U' : P.scheme.Object ν hν}
    {A : P.scheme.Object μ hμ} {U : P.scheme.Object μ hμ}
    (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hν A') (P.scheme.asSystem hμ A))
    (htoA : P.scheme.permitted (X := A') (Y := A) toA)
    (toU : SystemArrow K oneVertexShape (P.scheme.asSystem hν U') (P.scheme.asSystem hμ U))
    (htoU : P.scheme.permitted (X := U') (Y := U) toU)
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμ A) (P.scheme.asSystem hμ U))
    (hincl : P.scheme.permitted (X := A) (Y := U) incl)
    (incl' : SystemArrow K oneVertexShape (P.scheme.asSystem hν A') (P.scheme.asSystem hν U'))
    (hincl' : P.scheme.permitted (X := A') (Y := U') incl')
    (hsq : ∀ v, (incl.onVertex v).comp (toA.onVertex v) =
      (toU.onVertex v).comp (incl'.onVertex v))
    {dIdx : Type u}
    (d : dIdx → Occurrence K oneVertexShape (P.scheme.asSystem hν U'))
    (seq : ApproximationSequence (asTuple incl' hincl' d))
    (_hidx : #dIdx ≤ σ) (_hidxν : #dIdx < ν)
    (_hτν : seq.τ < ν) (_hκ : seq.τ + aleph0 < #seq.κIndex)
    (hmaj : ∀ {ι : Type u}
      (Z : ι → Occurrence K oneVertexShape (P.scheme.asSystem hμ A)),
      #ι ≤ seq.τ →
      ∃ Z0 : ι → Occurrence K oneVertexShape (P.scheme.asSystem hν A'),
        IsMajorityValue seq Z0
          (asTuple incl hincl (fun j => ⟨(d j).1, toU.onVertex (d j).1 (d j).2⟩)).hν
          (asTuple incl hincl (fun j => ⟨(d j).1, toU.onVertex (d j).1 (d j).2⟩)).host
          (typeJoint
            (p := asTuple incl hincl (fun j => ⟨(d j).1, toU.onVertex (d j).1 (d j).2⟩)) Z)) :
    IsFreeLift
      (asTuple incl' hincl' d)
      (asTuple incl hincl (fun j => ⟨(d j).1, toU.onVertex (d j).1 (d j).2⟩))
      toA htoA (Equiv.refl dIdx) := by
  let p := asTuple incl' hincl' d
  let q := asTuple incl hincl (fun j => ⟨(d j).1, toU.onVertex (d j).1 (d j).2⟩)
  refine ⟨infra_617_same_galois A U A' U' toA toU incl incl' htoA htoU hincl hincl' hsq d,
    seq, ?_⟩
  intro ι Z hι
  obtain ⟨Z0, hm⟩ := hmaj Z hι
  exact ⟨Z0, typeJoint (p := q) Z, hm⟩

/-! ## Retraction family → free lift -/

private theorem product_card_lt_of_infinite {ι α : Type u} {κ σ ν : Cardinal.{u}}
    (hι : #ι = κ) (hα : #α ≤ σ) (hκ : aleph0 ≤ κ)
    (hσ : aleph0 ≤ σ) (hσκ : σ ≤ κ) (hκν : κ < ν) : #(ι × α) < ν := by
  rw [mk_prod, lift_id, lift_id, hι]
  have hmul : κ * #α ≤ κ * σ := mul_le_mul' le_rfl hα
  rw [Cardinal.mul_eq_left hκ hσκ (aleph0_pos.trans_le hσ).ne'] at hmul
  exact hmul.trans_lt hκν

open Classical in
/-- Build the free lift from a `ν`-indexed almost-identity family with image in `A'`. -/
theorem infra_617_from_retractions
    (P : SingleModelData K)
    {ν μ : Cardinal.{u}} (hνC : ν ∈ infra615Closed P) (hμC : μ ∈ infra615Closed P)
    (hνμ : ν ≤ μ)
    (A : P.scheme.Object μ hμC.1) (U : P.scheme.Object μ hμC.1)
    (A' : P.scheme.Object ν hνC.1) (U' : P.scheme.Object ν hνC.1)
    (toA : SystemArrow K oneVertexShape (P.scheme.asSystem hνC.1 A') (P.scheme.asSystem hμC.1 A))
    (toU : SystemArrow K oneVertexShape (P.scheme.asSystem hνC.1 U') (P.scheme.asSystem hμC.1 U))
    (incl : SystemArrow K oneVertexShape (P.scheme.asSystem hμC.1 A) (P.scheme.asSystem hμC.1 U))
    (incl' : SystemArrow K oneVertexShape (P.scheme.asSystem hνC.1 A') (P.scheme.asSystem hνC.1 U'))
    (htoA : P.scheme.permitted (X := A') (Y := A) toA)
    (htoU : P.scheme.permitted (X := U') (Y := U) toU)
    (hincl : P.scheme.permitted (X := A) (Y := U) incl)
    (hincl' : P.scheme.permitted (X := A') (Y := U') incl')
    (hsq : ∀ v, (incl.onVertex v).comp (toA.onVertex v) =
      (toU.onVertex v).comp (incl'.onVertex v))
    {ι : Type u}
    (r : ι → SystemArrow K oneVertexShape (P.scheme.asSystem hμC.1 U) (P.scheme.asSystem hμC.1 A))
    (hιcard : #ι = ν)
    (_hr : ∀ i, P.scheme.permitted (X := U) (Y := A) (r i))
    (halmost : ∀ a : Occurrence K oneVertexShape (P.scheme.asSystem hμC.1 A),
      Finite {i : ι // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2})
    (himg : ∀ i (x : U'.model.carrier),
      ∃ y : A'.model.carrier,
        toA.onVertex PUnit.unit y = (r i).onVertex PUnit.unit (toU.onVertex PUnit.unit x))
    {dIdx : Type u}
    (d : dIdx → Occurrence K oneVertexShape (P.scheme.asSystem hνC.1 U'))
    (hd : #dIdx < ν) :
    IsFreeLift
      (asTuple incl' hincl' d)
      (asTuple incl hincl (fun j => ⟨(d j).1, toU.onVertex (d j).1 (d j).2⟩))
      toA htoA (Equiv.refl dIdx) := by
  classical
  let hν : ν ∈ P.eligible := hνC.1
  let hμ : μ ∈ P.eligible := hμC.1
  let p := asTuple incl' hincl' d
  let q := asTuple incl hincl (fun j => ⟨(d j).1, toU.onVertex (d j).1 (d j).2⟩)
  let σ : Cardinal.{u} := max #dIdx aleph0
  have hσ : aleph0 ≤ σ := le_max_right _ _
  have hσν : σ < ν := max_lt hd (P.aleph0_lt hν)
  have hidx : #dIdx ≤ σ := le_max_left _ _
  have hrecν : ν ∈ recursionClosedLevels P σ :=
    infra_615_recursionClosed P hνC hσ hσν
  have hκ0 : Order.succ σ < ν :=
    (Order.succ_le_of_lt (cantor σ)).trans_lt
      (hν.1.working.strongLimit.isStrongPrelimit hσν)
  have hσSuccν : Order.succ σ ≤ ν := le_of_lt hκ0
  let τ : Cardinal.{u} := σ
  let κ : Cardinal.{u} := Order.succ τ
  have hτ : aleph0 ≤ τ := hσ
  have hτν : τ < ν := hσν
  have hκ : aleph0 ≤ κ := hτ.trans (Order.le_succ _)
  have hκν : κ < ν := hκ0
  have hlen : τ + aleph0 < κ := by
    have : τ + aleph0 = τ := add_eq_left hτ hτ
    exact this.symm ▸ Order.lt_succ τ
  obtain ⟨κIndex, hκcard, e, _⟩ := infra_617_pick_subindex (ι := ι) hιcard (le_of_lt hκν)
  have himg' : ∀ i, ∀ x : U'.model.carrier,
      ∃ y : A'.model.carrier,
        toA.onVertex PUnit.unit y =
          (r i).onVertex PUnit.unit (toU.onVertex PUnit.unit x) := himg
  let restr : κIndex →
      SystemArrow K oneVertexShape (P.scheme.asSystem hν U') (P.scheme.asSystem hν A') :=
    fun k => infra617Restr A U A' U' toA toU (r (e k)) (himg' (e k))
  let familyS : κIndex → dIdx → Occurrence K oneVertexShape (P.scheme.asSystem hν A') :=
    fun k j => ⟨(d j).1, (restr k).onVertex (d j).1 (d j).2⟩
  have hconcat : #(κIndex × dIdx) < ν :=
    product_card_lt_of_infinite hκcard hidx hκ hσ (Order.le_succ σ) hκν
  -- few_exceptions
  have hfew : ∀ {β : Type u}
      (Z : β → Occurrence K oneVertexShape (P.scheme.asSystem hν A')),
      #β ≤ τ →
      # {k : κIndex //
          ¬ P.scheme.DiagramEq (X := p.host) (Y := A')
            (typeJoint (p := p) Z) (seqJoint (familyS k) Z)} ≤ #β + aleph0 := by
    intro β Z hβ
    let Zp : β → Occurrence K oneVertexShape (P.scheme.asSystem hμ A) :=
      fun b => pushOcc toA (Z b)
    have hExc := infra_617_almost_id_bound' (P := P) r incl halmost Zp
    let Bad := {k : κIndex //
        ¬ P.scheme.DiagramEq (X := p.host) (Y := A')
          (typeJoint (p := p) Z) (seqJoint (familyS k) Z)}
    let Exc := {i : ι // ∃ b : β,
        (r i).onVertex (Zp b).1 (incl.onVertex (Zp b).1 (Zp b).2) ≠ (Zp b).2}
    have hgood : ∀ k : κIndex,
        (∀ b : β, (r (e k)).onVertex (Zp b).1 (incl.onVertex (Zp b).1 (Zp b).2) = (Zp b).2) →
        P.scheme.DiagramEq (X := p.host) (Y := A')
          (typeJoint (p := p) Z) (seqJoint (familyS k) Z) := by
      intro k hfix
      have hjointν : #(dIdx ⊕ β) < ν := by
        rw [mk_sum, lift_id, lift_id]
        exact add_lt_of_lt (P.aleph0_le hν) hd (hβ.trans_lt hτν)
      have hjointμ : #(dIdx ⊕ β) < μ := hjointν.trans_le hνμ
      -- typeJoint p Z  --toU→  typeJoint q Zp
      have hToU : P.scheme.DiagramEq (X := p.host) (Y := q.host)
          (typeJoint (p := p) Z) (typeJoint (p := q) Zp) := by
        have hpush :=
          P.scheme.diagram_preserved p.host q.host toU htoU
            (typeJoint (p := p) Z) hjointν hjointμ
        have heq : (fun i => toU.mapOcc (typeJoint (p := p) Z i)) = typeJoint (p := q) Zp := by
          funext i
          cases i with
          | inl j => rfl
          | inr b =>
            dsimp only [SystemArrow.mapOcc, typeJoint, Zp]
            congr 1
            exact (congrFun (congrArg DFunLike.coe (hsq (Z b).1)) (Z b).2).symm
        exact heq ▸ hpush
      -- typeJoint q Zp  --r→  (toA∘restr d) ++ Zp, using fix
      have hR : P.scheme.DiagramEq (X := q.host) (Y := A)
          (typeJoint (p := q) Zp)
          (seqJoint (fun j => pushOcc toA (familyS k j)) Zp) := by
        have hpush :=
          P.scheme.diagram_preserved q.host A (r (e k)) trivial
            (typeJoint (p := q) Zp) hjointμ hjointμ
        have heq : (fun i => (r (e k)).mapOcc (typeJoint (p := q) Zp i)) =
            seqJoint (fun j => pushOcc toA (familyS k j)) Zp := by
          funext i
          cases i with
          | inl j =>
            dsimp [SystemArrow.mapOcc, pushOcc, typeJoint, seqJoint, q, familyS]
            congr 1
            exact (infra_617_restr_comp A U A' U' toA toU (r (e k)) (himg' (e k))
              (d j).2).symm
          | inr b =>
            dsimp [SystemArrow.mapOcc, pushOcc, typeJoint, seqJoint, Zp]
            congr 1
            exact hfix b
        exact heq ▸ hpush
      -- seqJoint familyS Z  --toA→  push family ++ Zp
      have hToA : P.scheme.DiagramEq (X := A') (Y := A)
          (seqJoint (familyS k) Z)
          (seqJoint (fun j => pushOcc toA (familyS k j)) Zp) := by
        have hraw :=
          P.scheme.diagram_preserved A' A toA htoA
            (seqJoint (familyS k) Z) hjointν hjointμ
        simpa [seqJoint_pushOcc] using hraw
      -- chain
      exact P.scheme.diagram_trans p.host q.host A'
        (typeJoint (p := p) Z) (typeJoint (p := q) Zp) (seqJoint (familyS k) Z)
        hToU
        (P.scheme.diagram_trans q.host A A'
          (typeJoint (p := q) Zp)
          (seqJoint (fun j => pushOcc toA (familyS k j)) Zp)
          (seqJoint (familyS k) Z)
          hR (P.scheme.diagram_symm A' A _ _ hToA))
    let φ : Bad → Exc := fun ⟨k, hk⟩ =>
      ⟨e k, by
        by_contra hnone
        have hfix : ∀ b, (r (e k)).onVertex (Zp b).1
            (incl.onVertex (Zp b).1 (Zp b).2) = (Zp b).2 := fun b => by
          by_contra hne
          exact hnone ⟨b, hne⟩
        exact hk (hgood k hfix)⟩
    have hφ : Injective φ := by
      intro ⟨k, hk⟩ ⟨k', hk'⟩ h
      exact Subtype.ext (e.injective (congrArg Subtype.val h))
    exact (mk_le_of_injective hφ).trans hExc
  let seq : ApproximationSequence p :=
    { τ := τ
      κIndex := κIndex
      family := familyS
      concat_bounded := hconcat
      few_exceptions := hfew }
  have hκbound : seq.τ + aleph0 < #seq.κIndex := by
    change τ + aleph0 < #κIndex
    rw [hκcard]
    exact hlen
  -- majority on queries in A
  have hmaj : ∀ {β : Type u}
      (Z : β → Occurrence K oneVertexShape (P.scheme.asSystem hμ A)),
      #β ≤ seq.τ →
      ∃ Z0 : β → Occurrence K oneVertexShape (P.scheme.asSystem hν A'),
        IsMajorityValue seq Z0 q.hν q.host (typeJoint (p := q) Z) := by
    intro β Z hβ
    have hβν : #β < ν := hβ.trans_lt hτν
    obtain ⟨Z0, hmove⟩ :=
      infra_617_move_query (P := P) hνμ toA htoA seq Z hβ hβν
    refine ⟨Z0, ?_⟩
    change # {k : κIndex //
        ¬ P.scheme.DiagramEq (X := A') (Y := q.host)
          (seqJoint (familyS k) Z0) (typeJoint (p := q) Z)} ≤ #β + aleph0
    let Exc := {i : ι // ∃ b : β,
        (r i).onVertex (Z b).1 (incl.onVertex (Z b).1 (Z b).2) ≠ (Z b).2}
    have hExc := infra_617_almost_id_bound' (P := P) r incl halmost Z
    let Bad := {k : κIndex //
        ¬ P.scheme.DiagramEq (X := A') (Y := q.host)
          (seqJoint (familyS k) Z0) (typeJoint (p := q) Z)}
    have hgood : ∀ k : κIndex,
        (∀ b : β, (r (e k)).onVertex (Z b).1 (incl.onVertex (Z b).1 (Z b).2) = (Z b).2) →
        P.scheme.DiagramEq (X := A') (Y := q.host)
          (seqJoint (familyS k) Z0) (typeJoint (p := q) Z) := by
      intro k hfix
      have hjointν : #(dIdx ⊕ β) < ν := by
        rw [mk_sum, lift_id, lift_id]
        exact add_lt_of_lt (P.aleph0_le hν) hd hβν
      have hjointμ : #(dIdx ⊕ β) < μ := hjointν.trans_le hνμ
      have hMove := hmove k
      have hR : P.scheme.DiagramEq (X := q.host) (Y := A)
          (typeJoint (p := q) Z)
          (seqJoint (fun j => pushOcc toA (familyS k j)) Z) := by
        have hpush :=
          P.scheme.diagram_preserved q.host A (r (e k)) trivial
            (typeJoint (p := q) Z) hjointμ hjointμ
        have heq : (fun i => (r (e k)).mapOcc (typeJoint (p := q) Z i)) =
            seqJoint (fun j => pushOcc toA (familyS k j)) Z := by
          funext i
          cases i with
          | inl j =>
            dsimp [SystemArrow.mapOcc, pushOcc, typeJoint, seqJoint, q, familyS]
            congr 1
            exact (infra_617_restr_comp A U A' U' toA toU (r (e k)) (himg' (e k))
              (d j).2).symm
          | inr b =>
            dsimp [SystemArrow.mapOcc, pushOcc, typeJoint, seqJoint]
            congr 1
            exact hfix b
        exact heq ▸ hpush
      exact P.scheme.diagram_trans A' A q.host
        (seqJoint (familyS k) Z0)
        (seqJoint (fun j => pushOcc toA (familyS k j)) Z)
        (typeJoint (p := q) Z)
        hMove (P.scheme.diagram_symm q.host A _ _ hR)
    let φ : Bad → Exc := fun ⟨k, hk⟩ =>
      ⟨e k, by
        by_contra hnone
        have hfix : ∀ b, (r (e k)).onVertex (Z b).1
            (incl.onVertex (Z b).1 (Z b).2) = (Z b).2 := fun b => by
          by_contra hne
          exact hnone ⟨b, hne⟩
        exact hk (hgood k hfix)⟩
    have hφ : Injective φ := by
      intro ⟨k, _⟩ ⟨k', _⟩ h
      exact Subtype.ext (e.injective (congrArg Subtype.val h))
    exact (mk_le_of_injective hφ).trans hExc
  exact infra_617_isFreeLift P σ hσ hνμ hrecν hσSuccν toA htoA toU htoU incl hincl
    incl' hincl' hsq d seq hidx hd hτν hκbound hmaj

end
end
end AEC
