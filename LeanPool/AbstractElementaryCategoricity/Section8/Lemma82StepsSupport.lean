/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.ComponentwiseIso
public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82PointedGeneral
public import LeanPool.AbstractElementaryCategoricity.Section5.Results
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section8.MarkedPair
public import LeanPool.AbstractElementaryCategoricity.Section7.RetractionPair
public import LeanPool.AbstractElementaryCategoricity.Section7.Results
public import LeanPool.AbstractElementaryCategoricity.Section7.Lemma72Mixed
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralIsolation
public import LeanPool.AbstractElementaryCategoricity.Section6.Results

/-!
# Lemma 8.2 English proof-step stubs

Sentence-level infra tips matching the English proof in `AEC/Section8/text.md`
(Existence via Thm 7.9 → pointed via Prop 7.5 → iso extend → same-level orbits →
mixed preservation → mixed reflection → closure bounds → assemble). Path A
`infra_82_*_single` tips are hard predecessors of the corresponding general-port
tips; proofs stay `sorry` until scaffolding for this tip is complete and work
begins in dependency order.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.2 proof): "The pointed existence and uniqueness assertions
follow from Proposition 7.5: its back-and-forth form retains prescribed bounded
tuples with the same type together with the mark. Necessity of the displayed type
condition follows from invariance." General-`W` port of `infra_82_pointed_single`.
Necessity (`→`) is `infra_82_pointed_necessity` (proved, scheme-general). Sufficiency
(`←`) is `infra_82_pointed_sufficiency_general`; Prop 7.5(2) on arbitrary `W` is the
paper leaf `infra_75_iso_arbitrary` (the sorry; `infra_82_prop75_baf_arbitrary` only projects the
tail).
Section 8 hyps (`Section8Arrows`, prescription iso) stay on this tip; ordinary +
package hyps on the leaf. Path A remains `infra_82_prop75_iso_general`. -/
theorem infra_82_pointed_eligible {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ _hE : EligibleSubclass W.eligible T,
      ∀ (M N : MarkedPair K S W P)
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
                (markedJointOver M N e he σ t') (Equiv.refl _) (Equiv.refl _))) := by
  obtain ⟨T, hTElig, h75leaf⟩ := infra_75_iso_arbitrary W hpack (hcompIso.overBase harr) hElig
  refine ⟨T, hTElig, fun M N e hM _hN hbij he σ _ t t' hι => ?_⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨arr, hX, hσ, -, hmap⟩
    exact infra_82_pointed_necessity M N e he σ t t' arr hX hσ hmap
  · intro h
    exact infra_82_pointed_sufficiency_general harr M N e hbij he σ t t' hι h
      (fun {X Y Y₂} incl hincl incl₂ hincl₂ {bIdx} b b₂ hb hAll hAll₂ hGal =>
        (h75leaf M.μ hM (X := X) (Y := Y) incl hincl b hb hAll).1
          Y₂ incl₂ hincl₂ b₂ hAll₂ hGal)

theorem infra_82_pointed_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hiso : P.CommutesWithIso)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible) :
    ∃ T, ∃ _hT : Tail W.eligible T,
      ∀ (M N : MarkedPair K S W P)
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
                (markedJointOver M N e he σ t') (Equiv.refl _) (Equiv.refl _))) := by
  obtain ⟨T, hE, h⟩ := infra_82_pointed_eligible W P hpack harr hiso hcompIso hElig
  exact ⟨T, ⟨hE.1, hE.2.1⟩, h⟩

/-- English (Lemma 8.2 proof): "All lists used have bounds in the input arities;
closure puts them below the small level." Given a uniform bound and the input
subclass `R` from Convention 5.3, refine `R` so each bounded arity and its bound
fit in a smaller level of `R`. The smaller level cannot be required to lie in
the output subclass `T`: its least member would have no such witness.
The working-package clauses alone do not supply a countably closed `R`. -/
theorem infra_82_closure_bounds {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R)
    (bound : Cardinal.{u} → Cardinal.{u}) :
    ∃ T, EligibleSubclass R T ∧
      ∀ μ ∈ T, ∀ κ < μ, ∃ ν ∈ R, κ ⊔ bound κ ≤ ν ∧ ν < μ := by
  let T : Set Cardinal.{u} :=
    {μ ∈ R | ∀ κ < μ, ∃ ν ∈ R, κ ⊔ bound κ ≤ ν ∧ ν < μ}
  refine ⟨T, ⟨fun _ hμ => hμ.1, ?_, ⟨?_⟩⟩, fun _ hμ => hμ.2⟩
  · intro θ
    -- Choose each next level past all bounds below the preceding level.
    let b (x : Cardinal.{u}) := x ⊔ ⨆ κ : Set.Iio x, bound κ.val
    let next (x : Cardinal.{u}) := Classical.choose (hR.2.1 (Order.succ (b x)))
    have hnext (x : Cardinal.{u}) : b x < next x ∧ next x ∈ R := by
      obtain ⟨hle, hmem⟩ := Classical.choose_spec (hR.2.1 (Order.succ (b x)))
      exact ⟨(Order.lt_succ _).trans_le hle, hmem⟩
    let f : ℕ → Cardinal.{u} :=
      fun n => Nat.rec (Classical.choose (hR.2.1 θ)) (fun _ x => next x) n
    have hstrict : StrictMono f :=
      strictMono_nat_of_lt_succ fun n => le_sup_left.trans_lt (hnext (f n)).1
    have hf (n : ℕ) : f n ∈ R := by
      cases n with
      | zero => exact (Classical.choose_spec (hR.2.1 θ)).2
      | succ n => exact (hnext (f n)).2
    have hle (n : ℕ) : f n ≤ ⨆ n, f n := le_ciSup bddAbove_of_small n
    refine ⟨⨆ n, f n, (Classical.choose_spec (hR.2.1 θ)).1.trans (hle 0),
      hR.2.2.sup f hf hstrict, ?_⟩
    intro κ hκ
    obtain ⟨n, hn⟩ := (lt_ciSup_iff' (f := f) bddAbove_of_small).mp hκ
    let costs : Set.Iio (f n) → Cardinal.{u} := fun x => bound x.val
    have hsmall : Small.{u} ↥(Set.Iio (f n)) := small_Iio (f n)
    have hbound : bound κ ≤ ⨆ x, costs x :=
      le_ciSup (f := costs) (bddAbove_of_small (h := @small_range _ _ costs hsmall)) ⟨κ, hn⟩
    have hb : κ ⊔ bound κ ≤ b (f n) := sup_le_sup hn.le hbound
    exact ⟨f (n + 1), hf (n + 1), hb.trans (hnext (f n)).1.le,
      (hstrict (Nat.lt_succ_self (n + 1))).trans_le (hle (n + 2))⟩
  · intro f hf hstrict
    refine ⟨hR.2.2.sup f (fun n => (hf n).1) hstrict, ?_⟩
    intro κ hκ
    obtain ⟨n, hn⟩ := (lt_ciSup_iff' (f := f) bddAbove_of_small).mp hκ
    obtain ⟨ν, hν, hbound, hνn⟩ := (hf n).2 κ hn
    exact ⟨ν, hν, hbound, hνn.trans_le (le_ciSup bddAbove_of_small n)⟩

end
end AEC
