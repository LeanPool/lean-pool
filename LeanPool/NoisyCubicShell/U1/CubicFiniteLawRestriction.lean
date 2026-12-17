/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedHaarRisk
public import LeanPool.NoisyCubicShell.U1.CubicGroundHaarLaw
public import LeanPool.NoisyCubicShell.U1.CubicSelectedFaceDecoder

/-! # Cubic Finite Law Restriction -/

@[expose] public section

namespace U1.N5

open Finset U1.Chi U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Native label subspace of a finite packet, with the selected ground convention. -/
abbrev GroundSpan (O : Finset Site) : Submodule F₂ RF :=
  labSpan (fun p : ↥O => siteM p.val) 1

/-- Map a site in the smaller packet to the same site in the larger packet. -/
def packetInclusion {S T : Finset Site} (h : S ⊆ T) (p : ↥S) : ↥T :=
  ⟨p.val, h p.property⟩

theorem siteM_mem_groundSpan {O : Finset Site} {p : Site} (hp : p ∈ O) :
    siteM p ∈ GroundSpan O :=
  (labelV (fun p : ↥O => siteM p.val) 1 ⟨p, hp⟩).property

theorem groundSpan_mono {S T : Finset Site} (h : S ⊆ T) : GroundSpan S ≤ GroundSpan T :=
  by
  apply Submodule.span_mono
  intro z hz
  rcases Set.mem_insert_iff.mp hz with he | ⟨p, rfl⟩
  · exact Set.mem_insert_iff.mpr (Or.inl he)
  · exact Set.mem_insert_iff.mpr (Or.inr ⟨packetInclusion h p, rfl⟩)

/-- Restrict the actual character to the smaller finite subspace. -/
def cubicDualRestrict {S T : Finset Site} (h : S ⊆ T) :
    CubicGroundDual T →ₗ[F₂] CubicGroundDual S
    where
  toFun g := g.comp (Submodule.inclusion (groundSpan_mono h))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cubicDualRestrict_surjective {S T : Finset Site} (h : S ⊆ T) :
    Function.Surjective (cubicDualRestrict h) :=
  by
  intro g
  let i : GroundSpan S →ₗ[F₂] GroundSpan T := Submodule.inclusion (groundSpan_mono h)
  have hi : Function.Injective i := by
    intro a b hab
    exact Subtype.ext (congrArg (fun x : GroundSpan T => x.val) hab)
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨g.comp r, ?_⟩
  ext x
  change g (r (i x)) = g x
  exact congrArg g (LinearMap.ext_iff.mp hr x)

/-- Choice of a character extension agrees on old labels because they lie in the old span. -/
theorem cubicHaarExtend_restrict {S T : Finset Site} (h : S ⊆ T) (g : CubicGroundDual T)
    {x : RF} (hx : x ∈ GroundSpan S) :
    cubicHaarExtend S (cubicDualRestrict h g) x = cubicHaarExtend T g x :=
  by
  rw [cubicHaarExtend_subtype S (cubicDualRestrict h g) ⟨x, hx⟩,
    cubicHaarExtend_subtype T g ⟨x, groundSpan_mono h hx⟩]
  rfl

theorem cubicHaarMass_restrict_fiber {S T : Finset Site} (h : S ⊆ T) (g : CubicGroundDual S) :
    (∑ k with cubicDualRestrict h k = g, cubicHaarMass T k) = cubicHaarMass S g := by
  classical
  let r := cubicDualRestrict h
  have hr : LinearMap.range r = ⊤ :=
    LinearMap.range_eq_top.mpr (cubicDualRestrict_surjective h)
  have hp := projectedUniform_linear r g
  rw [hr, ite_eq_left (Submodule.mem_top (R := F₂)),
    Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_eq_fintype_card] at hp
  rw [show cubicHaarMass S g = 1 / (Fintype.card (CubicGroundDual S) : ℝ) from rfl, ← hp]
  unfold cubicHaarMass projectedUniform
  rw [sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  ring

theorem cubicHaarMass_pullback {S T : Finset Site} (h : S ⊆ T) (f : CubicGroundDual S → ℝ) :
    (∑ g, cubicHaarMass S g * f g) = ∑ k, cubicHaarMass T k * f (cubicDualRestrict h k) := by
  classical
  rw [←
    sum_fiberwise univ (⇑(cubicDualRestrict h))
      (fun k => cubicHaarMass T k * f (cubicDualRestrict h k))]
  apply sum_congr rfl
  intro g _
  rw [← cubicHaarMass_restrict_fiber h g, sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [(mem_filter.mp hk).2]

/-- Restriction of the genuine detector product to a subset of its physical sites. -/
theorem physicalDetectorMass_pullback {S T : Finset Site} (h : S ⊆ T) (δ : ℝ)
    (f : (↥S → Bool) → ℝ) :
    (∑ e, physicalDetectorMass δ e * f e) =
      ∑ e : ↥T → Bool, physicalDetectorMass δ e * f (e ∘ packetInclusion h) :=
  by
  classical
  let U := T \ S
  have hDisj : Disjoint S U := disjoint_sdiff_self_right
  have hUnion : S ∪ U = T := union_sdiff_of_subset h
  let j : ↥(S ∪ U) ≃ ↥T := Equiv.subtypeEquiv (Equiv.refl Site) (fun p => by rw [hUnion]; rfl)
  let E : ((↥S → Bool) × (↥U → Bool)) ≃ (↥T → Bool) :=
    (Equiv.piFinsetUnion (fun _ => Bool) hDisj).trans (Equiv.piCongrLeft (fun _ => Bool) j)
  have hS (a : (↥S → Bool) × (↥U → Bool)) (x : ↥S) : E a (packetInclusion h x) = a.1 x :=
    by
    have hEq : packetInclusion h x = j ⟨x.val, mem_union_left U x.property⟩ :=
      by
      apply Subtype.ext
      rfl
    rw [hEq]
    change
      Equiv.piFinsetUnion (fun _ => Bool) hDisj a
          (j.symm (j ⟨x.val, mem_union_left U x.property⟩)) =
        _
    rw [j.symm_apply_apply]
    exact Equiv.piFinsetUnion_left _ hDisj x.property _
  have hU (a : (↥S → Bool) × (↥U → Bool)) (x : ↥U) :
    E a ⟨x.val, sdiff_subset x.property⟩ = a.2 x :=
    by
    have hEq :
      (⟨x.val, sdiff_subset x.property⟩ : ↥T) = j ⟨x.val, mem_union_right S x.property⟩ :=
      by
      apply Subtype.ext
      rfl
    rw [hEq]
    change
      Equiv.piFinsetUnion (fun _ => Bool) hDisj a
          (j.symm (j ⟨x.val, mem_union_right S x.property⟩)) =
        _
    rw [j.symm_apply_apply]
    exact Equiv.piFinsetUnion_right _ hDisj x.property _
  have hprod (a : (↥S → Bool) × (↥U → Bool)) :
    physicalDetectorMass δ (E a) = physicalDetectorMass δ a.1 * physicalDetectorMass δ a.2 :=
    by
    unfold physicalDetectorMass
    let z (x : ↥T) := bsc δ (E a x)
    let F (x : Site) := if hx : x ∈ T then z ⟨x, hx⟩ else 1
    have hPart (W : Finset Site) (g : ↥W → ℝ) (hg : ∀ x : ↥W, F x.val = g x) :
      (∏ x ∈ W, F x) = ∏ x : ↥W, g x :=
      by
      rw [prod_subtype W (fun _ => Iff.rfl) F]
      exact prod_congr rfl fun x _ => hg x
    have hT := hPart T z (fun x => dite_eq_left x.property)
    have hs :=
      hPart S (fun x => bsc δ (a.1 x))
        (fun x =>
          by
          rw [show F x.val = z (packetInclusion h x) from dite_eq_left (h x.property)]
          exact congrArg (bsc δ) (hS a x))
    have hu :=
      hPart U (fun x => bsc δ (a.2 x))
        (fun x =>
          by
          rw [show F x.val = z ⟨x.val, sdiff_subset x.property⟩ from
              dite_eq_left (sdiff_subset x.property)]
          exact congrArg (bsc δ) (hU a x))
    change (∏ x : ↥T, z x) = _
    rw [← hT, ← hs, ← hu, ← prod_union hDisj, hUnion]
  have he :=
    Fintype.sum_equiv E
      (fun a => physicalDetectorMass δ a.1 * physicalDetectorMass δ a.2 * f a.1)
      (fun e => physicalDetectorMass δ e * f (e ∘ packetInclusion h))
      (fun a => by rw [hprod, show E a ∘ packetInclusion h = a.1 from funext (hS a)])
  rw [← he, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  symm
  calc
    _ = ∑ b : ↥U → Bool, physicalDetectorMass δ b * (physicalDetectorMass δ a * f a) :=
      by
      apply sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [← sum_mul, physicalDetectorMass_total, one_mul]

end
end U1.N5
