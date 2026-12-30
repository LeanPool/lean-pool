/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section6.LocalCharacter

/-!
- result: Proposition 6.13 (local character and continuity), arbitrary working scheme
- step: a long approximation sequence over the union of a chain has a long subsequence trapped in
  one stage
- excerpt: aec.tex 2746 "Let (A_i : i < δ) be an increasing chain of objects at one eligible level
  µ, whose union A has size µ, and let δ be a nonzero limit ordinal. If p = tp(v/A) and either v is
  finite or |v| < cf(δ), then p is free from some A_i."
- note: any-scheme port of `infra_613_trap_in_stage` (`AEC/Section6/LocalCharacter.lean`): if the
  length is below `cf δ` the whole concatenation lies in one stage; otherwise pigeonhole the copies
  along a cofinal spine (regular length above `cf δ`). Piece of `infra_613s_bounded`. The helpers
  `infra_613s_bounded_in_stage`, `infra_613s_pull_exceptions` are ports of
  `infra_613_bounded_in_stage`, `infra_613_pull_exceptions`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal Ordinal Function Set

theorem infra_613s_toUnion_le_apply {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (C : General.SameLevelChain W hμ)
    {i j : Ordinal.{u}} (hi : i < C.δ) (hj : j < C.δ) (hij : i ≤ j)
    (y : Occurrence K S (W.asSystem hμ (C.obj i hi))) :
    (C.toUnion j hj).mapOcc ((C.le hi hj hij).mapOcc y) = (C.toUnion i hi).mapOcc y := by
  rw [← C.toUnion_comp hi hj hij]
  rfl

/-- Fewer than `cf(δ)` union elements lie in a single stage (any scheme). -/
theorem infra_613s_bounded_in_stage {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (C : General.SameLevelChain W hμ) {ι : Type u}
    (t : ι → Occurrence K S (W.asSystem hμ C.unionObj))
    (hι : #ι < C.δ.cof) :
    ∃ i : Ordinal.{u}, ∃ hi : i < C.δ,
      ∃ t0 : ι → Occurrence K S (W.asSystem hμ (C.obj i hi)),
        ∀ j, (C.toUnion i hi).mapOcc (t0 j) = t j := by
  classical
  have hpp : ∀ j, ∃ i : Ordinal.{u}, ∃ hi : i < C.δ,
      ∃ y : Occurrence K S (W.asSystem hμ (C.obj i hi)), (C.toUnion i hi).mapOcc y = t j :=
    fun j => C.joint (t j)
  choose iF hiF yF hyF using hpp
  have hs : iSup iF < C.δ := Ordinal.iSup_lt_of_lt_cof hι hiF
  refine ⟨iSup iF, hs, fun j => (C.le (hiF j) hs (Ordinal.le_iSup iF j)).mapOcc (yF j),
    fun j => ?_⟩
  rw [infra_613s_toUnion_le_apply C (hiF j) hs (Ordinal.le_iSup iF j) (yF j)]
  exact hyF j

/-- Exceptions of a sequence pulled back into a stage (any scheme). -/
theorem infra_613s_pull_exceptions {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    {A B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (p : TupleOver K S W hμ B)
    (seq : ApproximationSequence p)
    {T : Set seq.κIndex}
    (family' : ↥T → p.idx → Occurrence K S (W.asSystem hμ A))
    (hpush : ∀ s j, f.mapOcc (family' s j) = seq.family s.val j)
    (hidxμ : #p.idx < μ) (hτμ : seq.τ < μ)
    {β : Type u}
    (Z0 : β → Occurrence K S (W.asSystem hμ A))
    (hβ : #β ≤ seq.τ) :
    # {s : ↥T //
        ¬ W.DiagramEq (X := (p.restrict f hf).host) (Y := A)
          (typeJoint (p := p.restrict f hf) Z0) (seqJoint (family' s) Z0)} ≤
      #β + aleph0 := by
  classical
  let pR := p.restrict f hf
  let Zb : β → Occurrence K S (W.asSystem hμ B) := fun b => f.mapOcc (Z0 b)
  have hjoint : #(p.idx ⊕ β) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ hμ) hidxμ (hβ.trans_lt hτμ)
  have htype : typeJoint (p := pR) Z0 = typeJoint (p := p) Zb := by
    funext t
    cases t <;> rfl
  have hpres : ∀ s : ↥T,
      W.DiagramEq (X := A) (Y := B)
        (seqJoint (family' s) Z0) (seqJoint (seq.family s.val) Zb) := by
    intro s
    have hraw := W.diagram_preserved A B f hf (seqJoint (family' s) Z0) hjoint hjoint
    have hform : (fun i => f.mapOcc (seqJoint (family' s) Z0 i)) =
        seqJoint (seq.family s.val) Zb := by
      funext t
      cases t with
      | inl j => exact hpush s j
      | inr b => rfl
    have hraw' : W.DiagramEq (X := A) (Y := B) (seqJoint (family' s) Z0)
        (fun i => f.mapOcc (seqJoint (family' s) Z0 i)) := hraw
    rw [hform] at hraw'
    exact hraw'
  let φ :
      {s : ↥T // ¬ W.DiagramEq (X := pR.host) (Y := A)
          (typeJoint (p := pR) Z0) (seqJoint (family' s) Z0)} →
      {k : seq.κIndex // ¬ W.DiagramEq (X := p.host) (Y := B)
          (typeJoint (p := p) Zb) (seqJoint (seq.family k) Zb)} :=
    fun ⟨s, hs⟩ => ⟨s.val, by
      intro hgood
      apply hs
      have hback : W.DiagramEq (X := p.host) (Y := A)
          (typeJoint (p := p) Zb) (seqJoint (family' s) Z0) :=
        W.diagram_trans p.host B A
          (typeJoint (p := p) Zb) (seqJoint (seq.family s.val) Zb)
          (seqJoint (family' s) Z0) hgood
          (W.diagram_symm A B _ _ (hpres s))
      rw [← htype] at hback
      exact hback⟩
  have hφ : Injective φ := by
    rintro ⟨s, hs⟩ ⟨s', hs'⟩ h
    have hv : (φ ⟨s, hs⟩).val = (φ ⟨s', hs'⟩).val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext hv)
  exact (Cardinal.mk_le_of_injective hφ).trans (seq.few_exceptions Zb hβ)

/-- **Trap in a stage (any scheme).** -/
theorem infra_613s_trap {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (C : General.SameLevelChain W hμ)
    (p : TupleOver K S W hμ C.unionObj)
    (seq : ApproximationSequence p)
    (hidxCof : #p.idx < C.δ.cof) (hidxμ : #p.idx < μ) (hτμ : seq.τ < μ)
    (hprod : #seq.κIndex * #p.idx < μ) (hlen : seq.τ + aleph0 < #seq.κIndex)
    (hκμ : #seq.κIndex < μ) (hreg : (#seq.κIndex).IsRegular)
    (hside : #seq.κIndex < C.δ.cof ∨ C.δ.cof < #seq.κIndex) :
    ∃ i : Ordinal.{u}, ∃ hi : i < C.δ,
      ∃ seq' : ApproximationSequence
        (p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)),
        ∃ emb : seq'.κIndex ↪ seq.κIndex,
          seq'.τ = seq.τ ∧
          seq.τ + aleph0 < #seq'.κIndex ∧
          #seq'.κIndex < μ ∧
          ∀ s j, (C.toUnion i hi).mapOcc (seq'.family s j) = seq.family (emb s) j := by
  classical
  have hcofω : aleph0 ≤ C.δ.cof := Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr
    C.hlim.2)
  -- a stage and preimages for each row
  have hrow : ∀ k : seq.κIndex, ∃ i : Ordinal.{u}, ∃ hi : i < C.δ,
      ∃ t0 : p.idx → Occurrence K S (W.asSystem hμ (C.obj i hi)),
        ∀ j, (C.toUnion i hi).mapOcc (t0 j) = seq.family k j :=
    fun k => infra_613s_bounded_in_stage C (seq.family k) hidxCof
  choose rI rHi rPre rPush using hrow
  -- a set `T` of rows, of full size, and a stage `i` above all their stages
  have hsel : ∃ (T : Set seq.κIndex) (i : Ordinal.{u}) (hi : i < C.δ),
      #↥T = #seq.κIndex ∧ ∀ s : ↥T, rI s.val ≤ i := by
    rcases hside with hsmall | hbig
    · have hs : iSup rI < C.δ := Ordinal.iSup_lt_of_lt_cof hsmall rHi
      exact ⟨univ, iSup rI, hs, Cardinal.mk_univ, fun s => Ordinal.le_iSup rI s.val⟩
    · obtain ⟨spineSet, hcofSet, hcardSet⟩ := Order.exists_cof_eq C.δ.ToType
      have hcardCof : #spineSet = C.δ.cof := by
        rw [hcardSet, cof_toType]
      have hreach : ∀ x : C.δ.ToType, ∃ y : ↥spineSet, x ≤ y.val := fun x => by
        obtain ⟨y, hy, hle⟩ := hcofSet x
        exact ⟨⟨y, hy⟩, hle⟩
      choose spine hge using fun k => hreach (ToType.mk ⟨rI k, rHi k⟩)
      have hspineCard : #↥spineSet < (#seq.κIndex).ord.cof := by
        rw [hcardCof, hreg.cof_ord]
        exact hbig
      obtain ⟨a, ha⟩ := infinite_pigeonhole spine hreg.aleph0_le hspineCard
      refine ⟨spine ⁻¹' {a}, (a.val : Ordinal), infra_613_toType_lt a.val, ha, fun s => ?_⟩
      have hsp : spine s.val = a := s.property
      have hord : ((spine s.val).val : Ordinal) = (a.val : Ordinal) := by
        have hv : (spine s.val).val = a.val := congrArg Subtype.val hsp
        exact congrArg (fun z : C.δ.ToType => (z : Ordinal)) hv
      have hcoe := infra_613_toType_le (hge s.val)
      have hmk := infra_613_mk_coe ⟨rI s.val, rHi s.val⟩
      calc rI s.val
          = ((ToType.mk ⟨rI s.val, rHi s.val⟩ : C.δ.ToType) : Ordinal) := hmk.symm
        _ ≤ ((spine s.val).val : Ordinal) := hcoe
        _ = (a.val : Ordinal) := hord
  obtain ⟨T, i, hi, hTmk, hle⟩ := hsel
  let family' : ↥T → p.idx → Occurrence K S (W.asSystem hμ (C.obj i hi)) :=
    fun s j => (C.le (rHi s.val) hi (hle s)).mapOcc (rPre s.val j)
  have hpush : ∀ s j, (C.toUnion i hi).mapOcc (family' s j) = seq.family s.val j := by
    intro s j
    change (C.toUnion i hi).mapOcc ((C.le (rHi s.val) hi (hle s)).mapOcc (rPre s.val j)) = _
    rw [infra_613s_toUnion_le_apply C (rHi s.val) hi (hle s)]
    exact rPush s.val j
  let seq' : ApproximationSequence (p.restrict (C.toUnion i hi) (C.toUnion_arrow i hi)) :=
    { τ := seq.τ
      κIndex := ↥T
      family := family'
      concat_bounded := by
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hTmk]
        exact hprod
      few_exceptions := fun {β} Z0 hβ =>
        infra_613s_pull_exceptions (C.toUnion i hi) (C.toUnion_arrow i hi) p seq
          family' hpush hidxμ hτμ Z0 hβ }
  let emb : seq'.κIndex ↪ seq.κIndex := Embedding.subtype (· ∈ T)
  refine ⟨i, hi, seq', emb, rfl, ?_, ?_, ?_⟩
  · change seq.τ + aleph0 < #↥T
    rw [hTmk]; exact hlen
  · change #↥T < μ
    rw [hTmk]; exact hκμ
  · intro s j
    exact hpush s j

end
end AEC
