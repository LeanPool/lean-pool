/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83GeneralStages
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sMixed76
public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sTrans

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: Bounded horizontal arity: isolation from a matched actual sample tuple (any scheme).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Isolation from a matched sample tuple, at levels of `T`** (proof of Lemma 8.3, "Bounded
horizontal arity", aec.tex 3381-3385): for `A' ≤ Y'` at `ν` and an actual pair `A ≤ U` at
`l ≥ ν` with `toA : A' → A` ("The host-order embedding identifies u with u_* and embeds X_H into
X"), `ν` retractions `r_i : U → A` almost fixing `A`, a tuple `u_* = dU` of `U` identified with
`u = d'` over `A'` whose retraction images lie in `toA[A']` ("The images of u_* under the λ selected
actual retractions belong to the embedded X_H") and whose type over `A` is isolated relative to its
first part ("The actual sample pair is all-dominated"): then `tp(u/A')` is isolated relative to its
first part ("Apply Lemma 7.6 to (7) ... It follows that tp(b, c/X_H) is isolated relative to b").
The any-scheme form of the conclusion of `infra_83_isolation_of_matched_tuple`. -/
def MatchedIsolation83 {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (T : Set Cardinal.{u}) : Prop :=
  ∀ ν l (hν : ν ∈ W.eligible) (hl : l ∈ W.eligible), ν ∈ T → l ∈ T → ν ≤ l →
  ∀ (A U : W.Object l hl) (A' Y' : W.Object ν hν)
    (toA : SystemArrow K S (W.asSystem hν A') (W.asSystem hl A))
    (htoA : W.permitted (X := A') (Y := A) toA)
    (incl : SystemArrow K S (W.asSystem hl A) (W.asSystem hl U))
    (hincl : W.permitted (X := A) (Y := U) incl)
    (incl' : SystemArrow K S (W.asSystem hν A') (W.asSystem hν Y'))
    (hincl' : W.permitted (X := A') (Y := Y') incl')
    {ι : Type u} (r : ι → SystemArrow K S (W.asSystem hl U) (W.asSystem hl A)),
    (∀ i, W.permitted (X := U) (Y := A) (r i)) → #ι = ν →
    (∀ a : Occurrence K S (W.asSystem hl A),
      Finite {i : ι // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2}) →
    ∀ {uIdx cIdx : Type u} (d' : uIdx ⊕ cIdx → Occurrence K S (W.asSystem hν Y'))
      (dU : uIdx ⊕ cIdx → Occurrence K S (W.asSystem hl U)),
    #(uIdx ⊕ cIdx) < ν →
    (∀ i s, ∃ y, toA.onVertex (dU s).1 y = (r i).onVertex (dU s).1 (dU s).2) →
    SameGaloisType (asTuple incl' hincl' d') ((asTuple incl hincl dU).restrict toA htoA)
      (Equiv.refl _) (Equiv.refl _) →
    IsRelativelyIsolated (uIdx := uIdx) (cIdx := cIdx) (asTuple incl hincl dU) (Equiv.refl _) →
    IsRelativelyIsolated (uIdx := uIdx) (cIdx := cIdx) (asTuple incl' hincl' d') (Equiv.refl _)

theorem MatchedIsolation83.mono {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {T R : Set Cardinal.{u}} (h : MatchedIsolation83 W T) (hRT : R ⊆ T) :
    MatchedIsolation83 W R :=
  fun ν l hν hl hνR hlR => h ν l hν hl (hRT hνR) (hRT hlR)

/-- **Lemma 6.17 for a short tuple, any scheme** (aec.tex 3383: "Choose a test bound χ < λ above
the costs for the arity of u, and retain a set of κ selected retractions with χ + ℵ₀ < κ < λ. Their
images of u_* form a bounded list in X_H. For each Z ⊆ X with |Z| ≤ χ, all but at most |Z| + ℵ₀ of
these retractions fix Z pointwise. At every other index, diagram preservation identifies the
diagram of its image of u_* with Z with the diagram of u_* with Z. ... That Lemma gives (7). Only
images of the tested tuple have been placed in X_H"): only the images of `d` lie in `toA[A']`, and
the lower type is the restriction of `tp(d/A)` (no arrow of a whole upper object `U'`). The proof
of `general_lemma_6_17_at` with `U' := U`, `toU := id`; the any-scheme port of
`infra_83_tied_from_retractions_tuple`. -/
theorem general_tied_from_retractions_tuple83 {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} {W : WorkingScheme K S} (hW : IsWorkingPackage W)
    {T5 : Set Cardinal.{u}} (C : General.LevelClosure W T5) {μ ν : Cardinal.{u}}
    {hμe : μ ∈ W.eligible} {hνe : ν ∈ W.eligible} (hνC : ν ∈ testingClosed C Order.succ)
    (A U : W.Object μ hμe) (A' : W.Object ν hνe)
    (toA : SystemArrow K S (W.asSystem _ A') (W.asSystem _ A))
    (incl : SystemArrow K S (W.asSystem _ A) (W.asSystem _ U)) (hνμ : ν ≤ μ)
    (htoA : W.permitted (X := A') (Y := A) toA) (hincl : W.permitted (X := A) (Y := U) incl)
    {ι : Type u} (r : ι → SystemArrow K S (W.asSystem _ U) (W.asSystem _ A))
    (hι : #ι = ν) (hr : ∀ i, W.permitted (X := U) (Y := A) (r i))
    (halmost : ∀ a : Occurrence K S (W.asSystem _ A),
      Finite {i : ι // (r i).onVertex a.1 (incl.onVertex a.1 a.2) ≠ a.2})
    {dIdx : Type u} (d : dIdx → Occurrence K S (W.asSystem _ U)) (hd : #dIdx < ν)
    (himg : ∀ i j, ∃ y, toA.onVertex (d j).1 y = (r i).onVertex (d j).1 (d j).2) :
    General.IsTiedFreeMixed toA ((asTuple incl hincl d).restrict toA htoA)
      (asTuple incl hincl d) (Equiv.refl dIdx) := by
  classical
  intro seq β Z Z0 hlong hβτ hβν hmove
  have hν0 := hνC.2.1
  let χ := #β + ℵ₀
  have hχ0 : ℵ₀ ≤ χ := le_add_self
  have hχν : χ < ν := add_lt_of_lt hν0.le hβν hν0
  have hκν := hνC.2.2 χ hχ0 hχν
  obtain ⟨κ, hκ, e, -⟩ := infra_617_pick_subindex hι hκν.le
  let I (k : κ) (j : dIdx) : Occurrence K S (W.asSystem _ A') :=
    ⟨(d j).1, (himg (e k) j).choose⟩
  have hI (k : κ) (j : dIdx) : toA.mapOcc (I k j) = (r (e k)).mapOcc (d j) :=
    congrArg (Sigma.mk (d j).1) (himg (e k) j).choose_spec
  let xs : (seq.κIndex × dIdx) ⊕ (κ × dIdx) → Occurrence K S (W.asSystem _ A') :=
    Sum.elim (fun p => seq.family p.1 p.2) (fun p => I p.1 p.2)
  have hxs : #((seq.κIndex × dIdx) ⊕ (κ × dIdx)) < ν := by
    rw [mk_sum, lift_id, lift_id]
    apply add_lt_of_lt hν0.le seq.concat_bounded
    rw [mk_prod, lift_id, lift_id, hκ]
    exact mul_lt_of_lt hν0.le hκν hd
  obtain ⟨Z1, hrows⟩ := retMoveRows (δ := dIdx) hW C hνC.1 hν0 hνμ toA htoA xs Z hxs hβν
  let p := (asTuple incl hincl d).restrict toA htoA
  let exc (Y : β → Occurrence K S (W.asSystem _ A')) : Set seq.κIndex :=
    {i | ¬ W.DiagramEq (X := U) (Y := A') (typeJoint (p := p) Y) (seqJoint (seq.family i) Y)}
  obtain ⟨i, hi0, hi1⟩ := infra_78_exists_outside_two (exc Z0) (exc Z1) hχ0
    (seq.few_exceptions Z0 hβτ) (seq.few_exceptions Z1 hβτ) ((add_le_add hβτ le_rfl).trans_lt hlong)
  simp only [exc, Set.mem_ofPred_eq, not_not] at hi0 hi1
  have M := hrows ⟨fun j => .inl (i, j), by intro _ _ h; simpa using h⟩
  have lower := W.diagram_trans _ _ _ _ _ _ hi0 (hmove i)
  have lower := W.diagram_trans _ _ _ _ _ _ lower (W.diagram_symm _ _ _ _ M)
  have lower := W.diagram_trans _ _ _ _ _ _ lower (W.diagram_symm _ _ _ _ hi1)
  let bad (Y : β → Occurrence K S (W.asSystem _ A)) : Set κ :=
    ⋃ b, {k | (r (e k)).onVertex (Y b).1 (incl.onVertex (Y b).1 (Y b).2) ≠ (Y b).2}
  have hbad (Y : β → Occurrence K S (W.asSystem _ A)) : #(bad Y) ≤ χ := by
    apply (mk_iUnion_le _).trans
    refine (mul_le_mul' (self_le_add_right _ _) (ciSup_le' fun b => ?_)).trans (mul_eq_self hχ0).le
    apply le_trans _ hχ0
    let F := {k : κ // (r (e k)).onVertex (Y b).1 (incl.onVertex (Y b).1 (Y b).2) ≠ (Y b).2}
    have := halmost (Y b)
    have : Finite F := Finite.of_injective
      (fun k : F => (⟨e k.val, k.property⟩ : {j : ι // (r j).onVertex (Y b).1
        (incl.onVertex (Y b).1 (Y b).2) ≠ (Y b).2}))
      (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))
    exact (mk_lt_aleph0 F).le
  obtain ⟨k, hk, hk1⟩ := infra_78_exists_outside_two (bad Z) (bad (toA.mapOcc ∘ Z1))
    hχ0 (hbad _) (hbad _) (hκ ▸ Order.lt_succ χ)
  have fix {Y : β → Occurrence K S (W.asSystem _ A)} (hy : k ∉ bad Y) (b : β) :
      (r (e k)).mapOcc (incl.mapOcc (Y b)) = Y b := by
    apply congrArg (Sigma.mk (Y b).1)
    exact not_not.mp fun h => hy (Set.mem_iUnion.mpr ⟨b, h⟩)
  have hlen : #(dIdx ⊕ β) < ν := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hν0.le hd hβν
  have hlenμ := hlen.trans_le hνμ
  have L := W.diagram_preserved U A (r (e k)) (hr _) (typeJoint (p := p) Z1) hlenμ hlenμ
  have P := W.diagram_preserved A' A toA htoA (seqJoint (I k) Z1) hlen hlenμ
  have E : W.DiagramEq (X := U) (Y := A') (typeJoint (p := p) Z1) (seqJoint (I k) Z1) := by
    have eqPush : (fun j : dIdx ⊕ β => (r (e k)).mapOcc (typeJoint (p := p) Z1 j)) =
        (fun j => toA.mapOcc (seqJoint (I k) Z1 j)) := by
      funext j; cases j with
      | inl j => exact (hI k j).symm
      | inr b => exact fix hk1 b
    exact W.diagram_trans _ _ _ _ _ _ L (W.diagram_symm _ _ _ _ (eqPush.symm ▸ P))
  let q := asTuple incl hincl d
  have R : W.DiagramEq (X := U) (Y := A) (typeJoint (p := q) Z)
      (seqJoint (toA.mapOcc ∘ I k) Z) := by
    have H := W.diagram_preserved U A (r (e k)) (hr _) (typeJoint (p := q) Z) hlenμ hlenμ
    convert H using 1
    funext j; cases j with
    | inl j => exact hI k j
    | inr b => exact (fix hk b).symm
  have N := hrows ⟨fun j => .inr (k, j), by intro _ _ h; simpa using h⟩
  have hanch : typeJoint (p := q) Z = General.infra612Anchored (Equiv.refl dIdx) q.incl q.val Z :=
    funext fun j => by cases j <;> rfl
  exact W.diagram_trans _ _ _ _ _ _ lower (W.diagram_trans _ _ _ _ _ _ E
    (W.diagram_trans _ _ _ _ _ _ N (W.diagram_symm _ _ _ _ (hanch ▸ R))))

/-- **Isolation from a matched sample tuple, any scheme** (aec.tex 3381-3385; the any-scheme port
of `infra_83_isolation_of_matched_tuple`): at sufficiently closed levels ("Choose a test bound
χ < λ above the costs for the arity of u, and retain a set of κ selected retractions with
χ + ℵ₀ < κ < λ ... That Lemma gives (7)", Lemma 6.11; "Apply Lemma 7.6 to (7); its fragment bound
is below λ by closure"). REPAIR OF STUB DECOMPOSITION (Dec 8 night; not of the paper): third piece
of `infra_83_bounded_arity_isolation_general`; its closed levels are intersected into `R` in
`infra_83_values_general` (3363 "Let H be a well-order of a sufficiently closed input size λ"). -/
theorem infra_83_isolation_matched_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (hpack : IsWorkingPackage W) (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧ MatchedIsolation83 W T := by
  classical
  obtain ⟨C⟩ := general_levelClosure W hpack T5 hT5
  obtain ⟨T6, h6, h76⟩ := infra_79s_mixed_76 W hpack T5 hT5
  have hS : EligibleSubclass T5 (testingClosed C Order.succ) := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed C hT5.2.2 _⟩
    obtain ⟨μ, hκ, hcl, h0, hgμ⟩ := general_closedTail_under C.P T5 hT5.2.1 hT5.2.2 Order.succ κ
    exact ⟨μ, hκ, hcl, h0, hgμ⟩
  refine ⟨_, hS.inter h6, ?_⟩
  intro ν l hν hl hνT hlT hνl A U A' Y' toA htoA incl hincl incl' hincl' ι r hr hι halm uIdx cIdx
    d' dU hd himg hExt hIso
  have hν0 : ℵ₀ ≤ ν := W.eligible_infinite ν hν
  -- (7): Lemma 6.17 for the tested tuple only (aec.tex 3383)
  have hT0 := general_tied_from_retractions_tuple83 hpack C hνT.1 A U A' toA incl hνl htoA hincl
    r hι hr halm dU hd himg
  -- transport the lower type along tp(u/X_H) = tp(u_*/X) ↾ toA
  have hT := infra_79s_tiedFreeMixed_left_congr toA (q := (asTuple incl hincl dU).restrict toA htoA)
    (q' := asTuple incl' hincl' d') (Equiv.refl _) (Equiv.refl _) hT0 (fun {β} Z hβ => by
      have hsz : #((uIdx ⊕ cIdx) ⊕ β) < ν := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt hν0 hd hβ
      have D := infra_79s_diagramEq_of_sameGalois hExt Z hsz (hsz.trans_le hνl)
      exact infra_613s_diagramEq_of_eq D (by rintro (k | x) <;> rfl) (by rintro (k | x) <;> rfl))
  -- Lemma 7.6, mixed levels (aec.tex 3385)
  exact h76 ν l hνT.2 hlT.2 hν hl hνl toA htoA (asTuple incl' hincl' d')
    (asTuple incl hincl dU) (Equiv.refl _) (Equiv.refl _) rfl rfl hd hExt hT hIso

end
end AEC
