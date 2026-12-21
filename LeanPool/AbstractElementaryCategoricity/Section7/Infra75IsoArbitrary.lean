/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75IsoCore
public import LeanPool.AbstractElementaryCategoricity.Section7.PrescribedMatch
public import LeanPool.AbstractElementaryCategoricity.Section6.ApproximationSequence

/-!
# Hole tip `infra_75_iso_arbitrary`

Proposition 7.5(2) for an arbitrary working scheme. Section 8 packaging
(`StationaryPrescription`, `Section8Arrows`) is not part of this statement.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Proposition 7.5(2)** for an arbitrary working scheme.

Let `Y` be all-dominated over `X + b` at a sufficiently closed eligible level `μ`.
Two all-dominated objects over the same data are isomorphic over those data, and the
isomorphism may retain a prescribed bounded tuple match.

The isomorphism test is needed only for a bijection over the common base.
The first conjunct retains the mark; the second retains the extra match (`seqJoint`). -/
theorem infra_75_iso_arbitrary {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (_hW : IsWorkingPackage W) (hiso : RecognizesIsoOverBase W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ hT : EligibleSubclass W.eligible T,
      ∀ μ (hμT : μ ∈ T) {X Y : W.Object μ (EligibleSubclass.mem_source hT hμT)}
        (incl : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y))
        (hincl : W.permitted (X := X) (Y := Y) incl) {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem _ Y)),
        #bIdx < μ → AllDominated incl hincl bIdx b →
        (∀ (Y₂ : W.Object μ (EligibleSubclass.mem_source hT hμT))
          (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
          (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
          (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂)),
          AllDominated incl₂ hincl₂ bIdx b₂ →
          SameGaloisType (asTuple incl hincl b) (asTuple incl₂ hincl₂ b₂)
            (Equiv.refl bIdx) (Equiv.refl bIdx) →
          ∃ φ : SystemArrow K S (W.asSystem _ Y) (W.asSystem _ Y₂),
            W.IsStructIso (X := Y) (Y := Y₂) φ ∧
            SystemArrow.comp incl φ = incl₂ ∧
            ∀ i, φ.mapOcc (b i) = b₂ i) ∧
        (∀ {xIdx : Type u} (x : xIdx → Occurrence K S (W.asSystem _ Y)),
          #xIdx < μ →
          ∀ (Y₂ : W.Object μ (EligibleSubclass.mem_source hT hμT))
            (incl₂ : SystemArrow K S (W.asSystem _ X) (W.asSystem _ Y₂))
            (hincl₂ : W.permitted (X := X) (Y := Y₂) incl₂)
            (b₂ : bIdx → Occurrence K S (W.asSystem _ Y₂))
            (x₂ : xIdx → Occurrence K S (W.asSystem _ Y₂)),
            AllDominated incl₂ hincl₂ bIdx b₂ →
            SameGaloisType (asTuple incl hincl (seqJoint b x))
              (asTuple incl₂ hincl₂ (seqJoint b₂ x₂))
              (Equiv.refl _) (Equiv.refl _) →
            ∃ φ : SystemArrow K S (W.asSystem _ Y) (W.asSystem _ Y₂),
              W.IsStructIso (X := Y) (Y := Y₂) φ ∧
              SystemArrow.comp incl φ = incl₂ ∧
              (∀ i, φ.mapOcc (b i) = b₂ i) ∧
              ∀ j, φ.mapOcc (x j) = x₂ j) := by
  obtain ⟨T, hT, hcore⟩ := infra_75_iso_core W _hW hiso hElig
  refine ⟨T, hT, fun μ hμT X Y incl hincl bIdx b hb hAll => ?_⟩
  refine ⟨hcore μ hμT incl hincl b hb hAll, ?_⟩
  intro xIdx x hx Y₂ incl₂ hincl₂ b₂ x₂ hAll₂ hGal
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ (EligibleSubclass.mem_source hT hμT)
  have hbx : #(bIdx ⊕ xIdx) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hμ0 hb hx
  obtain ⟨φ, hiso, hcomp, hmap⟩ :=
    hcore μ hμT incl hincl (seqJoint b x) hbx (hAll.append hμ0 x hx)
      Y₂ incl₂ hincl₂ (seqJoint b₂ x₂) (hAll₂.append hμ0 x₂ hx) hGal
  refine ⟨φ, hiso, hcomp, ?_, ?_⟩
  · intro i
    simpa [seqJoint] using hmap (Sum.inl i)
  · intro j
    simpa [seqJoint] using hmap (Sum.inr j)

end
end AEC
