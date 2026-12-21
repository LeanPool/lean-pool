/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72MarginalSequenceLong

/-!
Two tuples over one base, at a testing-tail level, have the same Galois type once their joints
agree on every parameter list up to the testing bound. The bound is Theorem 6.6 applied to a
presentation of the base: the empty diagram supplies a structural isomorphism from that
presentation, and a same-level amalgam is a Galois type.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

theorem infra_72_differing_test {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hT : μ ∈ tail.T)
    {base : W.Object μ hμ} (q q' : TupleOver K S W hμ base)
    {ι : Type u} (e : q.idx ≃ ι) (e' : q'.idx ≃ ι)
    (hq : q.ν = μ) (hq' : q'.ν = μ) (hι : #ι < μ)
    (hne : ¬ SameGaloisType q q' e e') :
    ∃ (β : Type u) (Z : β → Occurrence K S (W.asSystem hμ base)),
      #β ≤ tail.g (max (#ι) ℵ₀) ∧
      ¬ W.DiagramEq (X := q.host) (Y := q'.host)
        (alignJoint e (typeJoint (p := q) Z))
        (alignJoint e' (typeJoint (p := q') Z)) := by
  classical
  obtain ⟨ν, hlevel, host, incl, hincl, idx, val⟩ := q
  obtain ⟨ν', hlevel', host', incl', hincl', idx', val'⟩ := q'
  dsimp at hq hq' e e' hne ⊢
  subst ν
  subst ν'
  have hsame : hlevel = hlevel' := proof_irrel hlevel hlevel'
  subst hsame
  by_contra hagree
  push Not at hagree
  let ρ : Cardinal.{u} := max (#ι) ℵ₀
  have hρ : ℵ₀ ≤ ρ := le_max_right _ _
  have hρμ : ρ < μ := max_lt hι (tail.mem hT).2.1
  have hμC : μ ∈ tail.C.tail := (tail.mem hT).1
  have hμ0 : ℵ₀ < μ := (tail.mem hT).2.1
  have hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → tail.g σ < μ := (tail.mem hT).2.2
  have hμinf := W.eligible_infinite μ hlevel
  have := S.vertexFinite
  have hlabμ := tail.lab hT
  have hlab (v : S.Vertex) : #(tail.fs.Lab v) < μ :=
    (le_ciSup (f := fun v => #(tail.fs.Lab v)) (Set.finite_range _).bddAbove v).trans_lt hlabμ
  have hI := retWell_card hμinf
  have : Fact (IsPadded (RetWell μ)) := ⟨ret_padded _⟩
  have : Nonempty (RetWell μ) :=
    mk_ne_zero_iff.mp (by rw [hI]; exact (aleph0_pos.trans_le hμinf).ne')
  let G := tail.N.pres hlevel (RetWell μ) hI
  have hempty : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  obtain ⟨φ, hφ, -⟩ :=
    (W.diagram_iso G base (fun i : PEmpty.{u + 1} => i.elim) (fun i => i.elim) hempty).1
      (W.diagram_empty G base)
  have hφp : W.permitted (X := G) (Y := base) φ := W.structural_iso G base φ hφ
  let f0 := SystemArrow.comp φ incl
  let f1 := SystemArrow.comp φ incl'
  have hf0 := W.comp φ incl hφp hincl
  have hf1 := W.comp φ incl' hφp hincl'
  let d0 : ι → Occurrence K S (W.asSystem hlevel host) := fun i => val (e.symm i)
  let d1 : ι → Occurrence K S (W.asSystem hlevel host') := fun i => val' (e'.symm i)
  have htests : ∀ {β : Type u} (c : β → Occurrence K S (W.asSystem hlevel G)), #β ≤ tail.g ρ →
      W.DiagramEq (X := host) (Y := host')
        (Sum.elim (fun i => General.occMap f0 (c i)) d0)
        (Sum.elim (fun i => General.occMap f1 (c i)) d1) := by
    intro β c hc
    let Z : β → Occurrence K S (W.asSystem hlevel base) := fun j => General.occMap φ (c j)
    have hDE := hagree β Z hc
    let p : TupleOver K S W hlevel base := ⟨μ, hlevel, host, incl, hincl, idx, val⟩
    let p' : TupleOver K S W hlevel base := ⟨μ, hlevel, host', incl', hincl', idx', val'⟩
    have hL : alignJoint e (typeJoint (p := p) Z) =
        Sum.elim d0 (fun j => General.occMap f0 (c j)) := by
      funext t
      cases t with
      | inl i => rfl
      | inr j => rfl
    have hR : alignJoint e' (typeJoint (p := p') Z) =
        Sum.elim d1 (fun j => General.occMap f1 (c j)) := by
      funext t
      cases t with
      | inl i => rfl
      | inr j => rfl
    rw [hL, hR] at hDE
    exact (General.diagEq_sumComm d0 (fun j => General.occMap f0 (c j))
      d1 (fun j => General.occMap f1 (c j))).mp hDE
  obtain ⟨top, g0, g1, hg0, hg1, hbase, hd⟩ :=
    General.general_66_sufficiency hW tail.C hμC hμ0 hlab tail.N (tail.bound hlevel) hclosed hI
      f0 f1 hf0 hf1 hρ hρμ (le_max_left _ _) d0 d1 htests
  apply hne
  refine ⟨μ, hlevel, top, g0, g1, hg0, hg1, ?_, ?_⟩
  · intro v
    ext y
    obtain ⟨x, hx⟩ := (W.isStructIso_bijective G base φ hφ v).surjective y
    have hcomm := hbase v x
    change (g0.onVertex v) ((incl.onVertex v) ((φ.onVertex v) x)) =
      (g1.onVertex v) ((incl'.onVertex v) ((φ.onVertex v) x)) at hcomm
    rw [hx] at hcomm
    exact hcomm
  · intro i
    exact hd i

end
end AEC
