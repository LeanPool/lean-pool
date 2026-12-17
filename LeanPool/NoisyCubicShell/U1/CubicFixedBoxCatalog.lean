/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSignedBoxSpecies

/-! # Cubic Fixed Box Catalog -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Connectivity of the original finite signed support in its own typed equation graph. -/
def cubicSignedConnected (S : Finset TypedCheckSite) : Prop :=
  S.Nonempty ∧
    ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ cubicRuleEdge x y) a b

/-- Actual stable species in one fixed signed cubic box. -/
abbrev CubicFixedSpec (R : ℕ) :=
  { S : Finset TypedCheckSite //
    S ⊆ cubicTypedBox R ∧
      cubicSignedConnected S ∧
        cubicLaurentG * typedBitmap S false = cubicLaurentF * typedBitmap S true }

noncomputable instance (R : ℕ) : Fintype (CubicFixedSpec R) :=
  Fintype.ofInjective
    (fun S => (⟨S.val, mem_powerset.mpr S.property.1⟩ : ↥((cubicTypedBox R).powerset)))
    (fun _ _ h => Subtype.ext (congrArg (fun a : ↥((cubicTypedBox R).powerset) => a.val) h))

/-- Image of a fixed-box subset under the true period reduction. -/
abbrev cubicProjectedTypedBox (N R : ℕ) :=
  (cubicTypedBox R).image (projectTypedCheck N)

theorem cubicBox_image_injOn (N R : ℕ) (hN : 2 * R < N) {A B : Finset TypedCheckSite}
    (ha : A ⊆ cubicTypedBox R) (hb : B ⊆ cubicTypedBox R)
    (h : A.image (projectTypedCheck N) = B.image (projectTypedCheck N)) : A = B :=
  by
  ext a
  constructor <;> intro hh
  · have hp := mem_image_of_mem (projectTypedCheck N) hh
    rw [h] at hp
    obtain ⟨b, hb', he⟩ := mem_image.mp hp
    exact (projectTypedCheck_injOn_box N R hN (hb hb') (ha hh) he) ▸ hb'
  · have hp := mem_image_of_mem (projectTypedCheck N) hh
    rw [← h] at hp
    obtain ⟨b, hb', he⟩ := mem_image.mp hp
    exact (projectTypedCheck_injOn_box N R hN (ha hb') (hb hh) he) ▸ hb'

theorem cubicBox_image_preimage (N R : ℕ) (T : Finset (TypedTorusCheck N))
    (ht : T ⊆ cubicProjectedTypedBox N R) :
    ((cubicTypedBox R).filter (fun a => projectTypedCheck N a ∈ T)).image
        (projectTypedCheck N) =
      T :=
  by
  ext x
  constructor
  · rintro hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp ha).2
  · intro hx
    obtain ⟨a, ha, he⟩ := mem_image.mp (ht hx)
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, he.symm ▸ hx⟩, he⟩

theorem cubicBox_project_connected_iff (N R : ℕ) (hN : 2 * R + 1 < N)
    (S : Finset TypedCheckSite) (hS : S ⊆ cubicTypedBox R) :
    torusConnectedSupport N (S.image (projectTypedCheck N)) ↔ cubicSignedConnected S :=
  by
  let P := projectTypedCheck N
  let T := S.image P
  let Es (x y : TypedCheckSite) := x ∈ S ∧ y ∈ S ∧ cubicRuleEdge x y
  let Et (x y : TypedTorusCheck N) := x ∈ T ∧ y ∈ T ∧ torusRuleEdge N x y
  have hShort (x : TypedCheckSite) (hx : x ∈ S) : cubicShort R x.2 :=
    (mem_cubicTypedBox R x).mp (hS hx)
  have hI {x y : TypedCheckSite} (hx : x ∈ S) (hy : y ∈ S) (he : P x = P y) : x = y :=
    projectTypedCheck_injOn_box N R (by omega) (hS hx) (hS hy) he
  constructor
  · rintro ⟨hn, hconn⟩
    refine ⟨hn.of_image, ?_⟩
    intro a ha b hb
    have hp : Relation.ReflTransGen Et (P a) (P b) :=
      hconn _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)
    have hl (c : TypedTorusCheck N) (hv : Relation.ReflTransGen Et (P a) c) :
      ∃ z ∈ S, P z = c ∧ Relation.ReflTransGen Es a z := by
      induction hv with
      | refl => exact ⟨a, ha, rfl, .refl⟩
      | @tail x y hxy hStep ih =>
        obtain ⟨z, hz, he, haz⟩ := ih
        obtain ⟨v, hv, hev⟩ := mem_image.mp hStep.2.1
        have hEdge : torusRuleEdge N (P z) (P v) := by rw [he, hev]; exact hStep.2.2
        exact
          ⟨v, hv, hev,
            haz.tail
              ⟨hz, hv,
                (cubicRuleEdge_project_iff N R hN z v (hShort z hz) (hShort v hv)).mp hEdge⟩⟩
    obtain ⟨z, hz, hzB, haz⟩ := hl _ hp
    exact (hI hz hb hzB) ▸ haz
  · rintro ⟨hn, hconn⟩
    refine ⟨hn.image _, ?_⟩
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    have hp : Relation.ReflTransGen Es a b := hconn _ ha _ hb
    induction hp with
    | refl => exact .refl
    | @tail a b hp he ih =>
      exact
        (ih he.1 (mem_image_of_mem _ he.1)).tail
          ⟨mem_image_of_mem _ he.1, mem_image_of_mem _ he.2.1,
            (cubicRuleEdge_project_iff N R hN a b (hShort a he.1) (hShort b he.2.1)).mpr
              he.2.2⟩

/-- A small torus species supported in the projected typed box. -/
abbrev TorusFixedSpec (N : ℕ) (ell R : ℕ) :=
  { S : TorusSmallSpec N ell // S.val ⊆ cubicProjectedTypedBox N R }

/-- A fixed-box species has exactly its signed degrees of freedom, independently of
torus period once there is room for the box and the small cutoff exceeds its size. -/
def cubicFixedSpecProject (N : ℕ) (ell R : ℕ) (hN : 2 * (R + 2) < N)
    (hCut : (cubicTypedBox R).card < ell) (U : CubicFixedSpec R) : TorusFixedSpec N ell R :=
  by
  let T := U.val.image (projectTypedCheck N)
  have hSize : T.card < ell := (card_image_le.trans (card_le_card U.property.1)).trans_lt hCut
  have hc :=
    (cubicBox_project_connected_iff N R (by omega) U.val U.property.1).mpr U.property.2.1
  have hr := (cubicTypedBox_compatible_iff N R hN U.val U.property.1).mpr U.property.2.2
  refine ⟨⟨T, hSize, hc, hr⟩, ?_⟩
  intro t ht
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
  exact mem_image_of_mem _ (U.property.1 hx)

theorem cubicFixedSpec_project_bijective (N : ℕ) (ell R : ℕ) (hN : 2 * (R + 2) < N)
    (hCut : (cubicTypedBox R).card < ell) :
    Function.Bijective (cubicFixedSpecProject N ell R hN hCut) :=
  by
  constructor
  · intro A B h
    apply Subtype.ext
    exact
      cubicBox_image_injOn N R (by omega) A.property.1 B.property.1
        (congrArg (fun a : TorusFixedSpec N ell R => a.val.val) h)
  · intro T
    let S := (cubicTypedBox R).filter (fun a => projectTypedCheck N a ∈ T.val.val)
    have hs : S ⊆ cubicTypedBox R := filter_subset _ _
    have he : S.image (projectTypedCheck N) = T.val.val :=
      cubicBox_image_preimage N R T.val.val T.property
    have hc : cubicSignedConnected S :=
      (cubicBox_project_connected_iff N R (by omega) S hs).mp (he.symm ▸ T.val.property.2.1)
    have hr := (cubicTypedBox_compatible_iff N R hN S hs).mp (he.symm ▸ T.val.property.2.2)
    exact ⟨⟨S, hs, hc, hr⟩, Subtype.ext (Subtype.ext he)⟩

/-- Exact period-independent enumeration of supported finite native species. -/
def cubicFixedSpecEquiv (N : ℕ) (ell R : ℕ) (hN : 2 * (R + 2) < N)
    (hCut : (cubicTypedBox R).card < ell) : CubicFixedSpec R ≃ TorusFixedSpec N ell R :=
  Equiv.ofBijective _ (cubicFixedSpec_project_bijective N ell R hN hCut)

theorem cubicFixedSpec_project_mass (N : ℕ) (ell R : ℕ) (hN : 2 * (R + 2) < N)
    (hCut : (cubicTypedBox R).card < ell) (U : CubicFixedSpec R) :
    (cubicFixedSpecProject N ell R hN hCut U).val.val.card = U.val.card :=
  card_image_of_injOn
    (fun _ ha _ hb he =>
      projectTypedCheck_injOn_box N R (by omega) (U.property.1 ha) (U.property.1 hb) he)

theorem cubicFixedSpec_project_conflict (N : ℕ) (ell R : ℕ) (hN : 2 * (R + 2) < N)
    (hCut : (cubicTypedBox R).card < ell) (U V : CubicFixedSpec R) :
    torusContourConflict N (cubicFixedSpecProject N ell R hN hCut U).val.val
        (cubicFixedSpecProject N ell R hN hCut V).val.val ↔
      ∃ a ∈ U.val, ∃ b ∈ V.val, cubicRuleEdge a b :=
  by
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    exact
      ⟨x, hx, y, hy,
        (cubicRuleEdge_project_iff N R (by omega) x y
              ((mem_cubicTypedBox R x).mp (U.property.1 hx))
              ((mem_cubicTypedBox R y).mp (V.property.1 hy))).mp
          h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact
      ⟨_, mem_image_of_mem _ ha, _, mem_image_of_mem _ hb,
        (cubicRuleEdge_project_iff N R (by omega) a b
              ((mem_cubicTypedBox R a).mp (U.property.1 ha))
              ((mem_cubicTypedBox R b).mp (V.property.1 hb))).mpr
          h⟩

end
end U1.Chi
