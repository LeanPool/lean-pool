/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sMoveMixed
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sTrans

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the majority characterization of free extension, mixed level (tp(b, c/X_i) = tp(b,
  c/A)^fr_{X_i})
- excerpt: aec.tex 2995-2997 "These copies are inside A and compute the actual large-base type. The
  majority characterization of free extension now says that tp(b, c/X_i) = tp(b, c/A)^fr_{X_i}.
  Explicitly, move a large-base query into A over the selected copies and over canonical
  approximations for the small type. Choose an index outside the exception sets for the query and
  its moved copy. The actual answer therefore equals the small free evaluation. The testing theorem
  identifies the whole type. The bounds needed for this argument are below λ, since |b, c| ≤ θ."
- note: piece of `infra_78s_shrink`; general-scheme counterpart of `infra_78_isolation_over_A`'s
  freeness step (IsolationTransfer.lean). Stub (Dec 8).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Mixed common move.** One query `Z` from `X_i` moves into `A` over two bounded families of
lists in `A` at once. -/
theorem infra_78s_common_move_two {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} (hμκ : μ ≤ κ)
    {A : W.Object μ hμ} {Xi : W.Object κ hκ}
    (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ Xi))
    (hfa : W.permitted (X := A) (Y := Xi) fa) {N I1 I2 ι : Type u}
    (F1 : I1 → N → Occurrence K S (W.asSystem hμ A))
    (F2 : I2 → N → Occurrence K S (W.asSystem hμ A))
    (h1 : #(I1 × N) < μ) (h2 : #(I2 × N) < μ)
    (Z : ι → Occurrence K S (W.asSystem hκ Xi)) (hι : #ι < μ) :
    ∃ Z1 : ι → Occurrence K S (W.asSystem hμ A),
      (∀ k, W.DiagramEq (X := A) (Y := Xi) (seqJoint (F1 k) Z1)
        (seqJoint (fun t => ⟨(F1 k t).1, fa.onVertex (F1 k t).1 (F1 k t).2⟩) Z)) ∧
      (∀ k, W.DiagramEq (X := A) (Y := Xi) (seqJoint (F2 k) Z1)
        (seqJoint (fun t => ⟨(F2 k t).1, fa.onVertex (F2 k t).1 (F2 k t).2⟩) Z)) := by
  classical
  let xs : (I1 × N) ⊕ (I2 × N) → Occurrence K S (W.asSystem hμ A) :=
    Sum.elim (fun ij => F1 ij.1 ij.2) (fun ij => F2 ij.1 ij.2)
  have hxs : #((I1 × N) ⊕ (I2 × N)) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite μ hμ) h1 h2
  obtain ⟨Z1, hZ1⟩ := infra_610s_move_mixed hW fa hfa hμκ xs Z hxs hι
  refine ⟨Z1, fun k => ?_, fun k => ?_⟩
  · let ρ : N ⊕ ι → ((I1 × N) ⊕ (I2 × N)) ⊕ ι := fun t =>
      match t with
      | Sum.inl j => Sum.inl (Sum.inl (k, j))
      | Sum.inr x => Sum.inr x
    have hρ : Function.Injective ρ := by
      intro x y hxy
      cases x <;> cases y <;> simp_all [ρ]
    have hpre := WorkingScheme.diagramEq_precomp (W := W) A Xi _ _ ρ hρ hZ1
    convert hpre using 1 <;> funext t <;> cases t <;> rfl
  · let ρ : N ⊕ ι → ((I1 × N) ⊕ (I2 × N)) ⊕ ι := fun t =>
      match t with
      | Sum.inl j => Sum.inl (Sum.inr (k, j))
      | Sum.inr x => Sum.inr x
    have hρ : Function.Injective ρ := by
      intro x y hxy
      cases x <;> cases y <;> simp_all [ρ]
    have hpre := WorkingScheme.diagramEq_precomp (W := W) A Xi _ _ ρ hρ hZ1
    convert hpre using 1 <;> funext t <;> cases t <;> rfl

/-- **Majority characterization (mixed level).** A tuple over `X_i` (level `κ`) whose type is
computed, on every test of each size `τ < λ`, by a bounded family of copies inside a level-`λ`
`A → X_i` (with `|Z| + ℵ₀` exceptions) is the tied free lift of its type over `A`. -/
theorem infra_78s_sh_majority {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} (hμκ : μ ≤ κ)
    {A U : W.Object μ hμ} {Xi Yi : W.Object κ hκ}
    (incl : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ U))
    (hincl : W.permitted (X := A) (Y := U) incl)
    (fa : SystemArrow K S (W.asSystem hμ A) (W.asSystem hκ Xi))
    (hfa : W.permitted (X := A) (Y := Xi) fa)
    (fu : SystemArrow K S (W.asSystem hμ U) (W.asSystem hκ Yi))
    (hfu : W.permitted (X := U) (Y := Yi) fu)
    (j : SystemArrow K S (W.asSystem hκ Xi) (W.asSystem hκ Yi))
    (hj : W.permitted (X := Xi) (Y := Yi) j)
    (hsq : SystemArrow.comp incl fu = SystemArrow.comp fa j) {N : Type u}
    (v : N → Occurrence K S (W.asSystem hμ U)) (hN : #N < μ)
    (hcop : ∀ τ, τ < μ → ∃ (κI : Type u) (fam : κI → N → Occurrence K S (W.asSystem hμ A)),
      τ + ℵ₀ < #κI ∧ #(κI × N) < μ ∧
      ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hκ Xi)), #ι ≤ τ →
        #{k : κI // ¬ W.DiagramEq (X := Yi) (Y := Xi)
          (typeJoint (p := asTuple j hj (fu.mapOcc ∘ v)) Z)
          (seqJoint (fa.mapOcc ∘ fam k) Z)} ≤ #ι + ℵ₀) :
    General.IsTiedFreeMixed fa (asTuple incl hincl v) (asTuple j hj (fu.mapOcc ∘ v))
      (Equiv.refl _) := by
  classical
  intro seq ι Z Z0 hlen hιτ hιμ hmove
  have hcι : ℵ₀ ≤ #ι + ℵ₀ := le_add_self
  obtain ⟨κI, fam, hlenF, hbnd, hexc⟩ := hcop #ι hιμ
  -- "move a large-base query into A over the selected copies and over canonical approximations"
  obtain ⟨Z1, hZ1a, hZ1b⟩ := infra_78s_common_move_two hW hμκ fa hfa seq.family fam
    seq.concat_bounded hbnd Z hιμ
  have hsqv : ∀ v (x : ((W.asSystem hμ A).obj v).carrier),
      fu.onVertex v (incl.onVertex v x) = j.onVertex v (fa.onVertex v x) := fun v x =>
    DFunLike.congr_fun (congrArg (fun e => e.onVertex v) hsq) x
  have hNι : #(N ⊕ ι) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite μ hμ) hN hιμ
  -- compare the small type on `Z₀` and on `Z₁` through the canonical approximations
  obtain ⟨i, hi1, hi2⟩ := infra_78_exists_outside_two
    {i | ¬ W.DiagramEq (X := U) (Y := A)
      (typeJoint (p := asTuple incl hincl v) Z0) (seqJoint (seq.family i) Z0)}
    {i | ¬ W.DiagramEq (X := U) (Y := A)
      (typeJoint (p := asTuple incl hincl v) Z1) (seqJoint (seq.family i) Z1)}
    hcι (seq.few_exceptions Z0 hιτ) (seq.few_exceptions Z1 hιτ)
    ((add_le_add hιτ le_rfl).trans_lt hlen)
  simp only [Set.mem_ofPred_eq, not_not] at hi1 hi2
  have E1 : W.DiagramEq (X := U) (Y := U)
      (typeJoint (p := asTuple incl hincl v) Z0) (typeJoint (p := asTuple incl hincl v) Z1) := by
    have a1 := W.diagram_trans _ _ _ _ _ _ hi1 (hmove i)
    have a2 := W.diagram_trans _ _ _ _ _ _ a1 (W.diagram_symm _ _ _ _ (hZ1a i))
    exact W.diagram_trans _ _ _ _ _ _ a2 (W.diagram_symm _ _ _ _ hi2)
  -- "Choose an index outside the exception sets for the query and its moved copy."
  let Z1' : ι → Occurrence K S (W.asSystem hκ Xi) := fun b => fa.mapOcc (Z1 b)
  obtain ⟨k, hk1, hk2⟩ := infra_78_exists_outside_two
    {k : κI | ¬ W.DiagramEq (X := Yi) (Y := Xi)
      (typeJoint (p := asTuple j hj (fu.mapOcc ∘ v)) Z1') (seqJoint (fa.mapOcc ∘ fam k) Z1')}
    {k : κI | ¬ W.DiagramEq (X := Yi) (Y := Xi)
      (typeJoint (p := asTuple j hj (fu.mapOcc ∘ v)) Z) (seqJoint (fa.mapOcc ∘ fam k) Z)}
    hcι (hexc Z1' le_rfl) (hexc Z le_rfl) hlenF
  simp only [Set.mem_ofPred_eq, not_not] at hk1 hk2
  -- the small type on `Z₁`, pushed to `Y_i`, is the large type on `fa(Z₁)`
  have b1 : W.DiagramEq (X := U) (Y := Yi) (typeJoint (p := asTuple incl hincl v) Z1)
      (typeJoint (p := asTuple j hj (fu.mapOcc ∘ v)) Z1') := by
    have D := W.diagram_preserved U Yi fu hfu (typeJoint (p := asTuple incl hincl v) Z1) hNι
      (hNι.trans_le hμκ)
    refine infra_613s_diagramEq_of_eq D (fun t => rfl) ?_
    rintro (t | b)
    · rfl
    · change (⟨(Z1 b).1, fu.onVertex (Z1 b).1 (incl.onVertex (Z1 b).1 (Z1 b).2)⟩ :
        Occurrence K S (W.asSystem hκ Yi)) =
        ⟨(Z1 b).1, j.onVertex (Z1 b).1 (fa.onVertex (Z1 b).1 (Z1 b).2)⟩
      rw [hsqv]
  -- the copy `k` in `A` against its image in `X_i`
  have b2 : W.DiagramEq (X := A) (Y := Xi) (seqJoint (fam k) Z1)
      (seqJoint (fa.mapOcc ∘ fam k) Z1') := by
    have D := W.diagram_preserved A Xi fa hfa (seqJoint (fam k) Z1) hNι (hNι.trans_le hμκ)
    exact infra_613s_diagramEq_of_eq D (fun t => rfl) (fun t => by cases t <;> rfl)
  have c1 := W.diagram_trans _ _ _ _ _ _ b1 hk1
  have c2 := W.diagram_trans _ _ _ _ _ _ c1 (W.diagram_symm _ _ _ _ b2)
  have c3 := W.diagram_trans _ _ _ _ _ _ c2 (hZ1b k)
  have c4 : W.DiagramEq (X := U) (Y := Yi) (typeJoint (p := asTuple incl hincl v) Z1)
      (typeJoint (p := asTuple j hj (fu.mapOcc ∘ v)) Z) := by
    refine W.diagram_trans _ _ _ _ _ _ c3 (W.diagram_symm _ _ _ _ ?_)
    exact infra_613s_diagramEq_of_eq hk2 (fun t => rfl) (fun t => by cases t <;> rfl)
  -- "The actual answer therefore equals the small free evaluation."
  have c5 := W.diagram_trans _ _ _ _ _ _ E1 c4
  exact infra_613s_diagramEq_of_eq c5 (fun t => rfl) (fun t => by cases t <;> rfl)

end
end AEC
