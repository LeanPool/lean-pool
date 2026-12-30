/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sTiedRestrict
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sTrans
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sBounded

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: base monotonicity of tied freeness ("Its restrictions at every later successor are then
  free from their preceding base")
- excerpt: aec.tex 2983 "Local character makes its type free from some X_j. Its restrictions at
  every later successor are then free from their preceding base"
- note: piece of `infra_78s_st_free`; general-scheme port of `infra_78_tiedFree_base_mono`
  (TiedLocalCharacter.lean), with Lemma 6.9 at the level as the hypothesis `Hseq` (the shape of
  `infra_612s_exists_seq_ge`). Proved (Dec 8): the image `g(x)` of a Lemma 6.9 sequence `x` for `q
  ↾ X` is an approximation sequence for `q ↾ A` (`infra_78s_tied_restrict`); a common move
  (`infra_613s_common_move`) compares both majorities. Not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Base monotonicity of tied freeness (any scheme).** With Lemma 6.9 at the level, if `q` over
`B` is tied free along `X → A → B` from its restriction to `X`, then it is tied free along `A → B`
from its restriction to `A`. -/
theorem infra_78s_tied_base_mono {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (Hseq : ∀ {A : W.Object μ hμ} (q : TupleOver K S W hμ A),
        q.ν = μ → #q.idx < μ → ∀ lam, lam < μ →
        ∃ seq : ApproximationSequence q,
          lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < μ ∧ seq.τ = max lam ℵ₀)
    {X A B : W.Object μ hμ}
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ A))
    (hg : W.permitted (X := X) (Y := A) g)
    (f : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (q : TupleOver K S W hμ B) (hνμ : q.ν = μ) (hidx : #q.idx < μ)
    (h : General.IsTiedFree (SystemArrow.comp g f)
      (q.restrict (SystemArrow.comp g f) (W.comp g f hg hf)) q (Equiv.refl _)) :
    General.IsTiedFree f (q.restrict f hf) q (Equiv.refl _) := by
  classical
  have hc := infra_78s_tied_restrict g hg f hf q h
  intro seq ι Z Z0 hκ hι hιμ hmove
  obtain ⟨sX, hτlo, hκX, hτμ, -⟩ :=
    Hseq ((q.restrict f hf).restrict g hg) hνμ hidx #ι hιμ
  -- `g(x)` is an approximation sequence for `q ↾ A`.
  let b : ApproximationSequence (q.restrict f hf) :=
    { τ := sX.τ
      κIndex := sX.κIndex
      family := fun j k => g.mapOcc (sX.family j k)
      concat_bounded := sX.concat_bounded
      few_exceptions := fun {β} Y hY => by
        obtain ⟨Y0, hY0⟩ := infra_610s_ta_move hW g hg le_rfl sX Y (hY.trans_lt hτμ)
        have ht := hc sX Y Y0 hκX hY (hY.trans_lt hτμ) hY0
        refine le_trans ?_ (sX.few_exceptions Y0 hY)
        refine Cardinal.mk_le_of_injective (f := fun j => ⟨j.val, fun hgood => j.property ?_⟩)
          (by
            intro j₁ j₂ hj
            apply Subtype.ext
            have := congrArg Subtype.val hj
            exact this)
        have e1 := W.diagram_symm _ _ _ _ ht
        have e2 := W.diagram_trans _ _ _ _ _ _ e1 hgood
        have e3 := W.diagram_trans _ _ _ _ _ _ e2 (hY0 j.val)
        exact infra_613s_diagramEq_of_eq e3 (fun t => by cases t <;> rfl) (fun t => rfl) }
  have hιX : #ι ≤ sX.τ := hτlo
  obtain ⟨Z1, hZ1a, hZ1b⟩ := infra_613s_common_move hW f hf seq b Z hιμ
  obtain ⟨Z0', hZ0'⟩ :=
    infra_610s_ta_move hW (SystemArrow.comp g f) (W.comp g f hg hf) le_rfl sX Z hιμ
  have hq := h sX Z Z0' hκX hιX hιμ hZ0'
  have hcι : ℵ₀ ≤ #ι + ℵ₀ := le_add_self
  -- Compare `q ↾ A` on `Z₀` and on `Z₁` through `seq`.
  obtain ⟨i, hi1, hi2⟩ := infra_78_exists_outside_two
    {i | ¬ W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q.restrict f hf) Z0) (seqJoint (seq.family i) Z0)}
    {i | ¬ W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q.restrict f hf) Z1) (seqJoint (seq.family i) Z1)}
    hcι (seq.few_exceptions Z0 hι) (seq.few_exceptions Z1 hι)
    ((add_le_add hι le_rfl).trans_lt hκ)
  simp only [Set.mem_ofPred_eq, not_not] at hi1 hi2
  have E1 : W.DiagramEq (X := q.host) (Y := q.host)
      (typeJoint (p := q.restrict f hf) Z0) (typeJoint (p := q.restrict f hf) Z1) := by
    have a1 := W.diagram_trans _ _ _ _ _ _ hi1 (hmove i)
    have a2 := W.diagram_trans _ _ _ _ _ _ a1 (W.diagram_symm _ _ _ _ (hZ1a i))
    exact W.diagram_trans _ _ _ _ _ _ a2 (W.diagram_symm _ _ _ _ hi2)
  -- Compare `q ↾ A` on `Z₁` with `q` on `Z` through `g(x)` and `x`.
  obtain ⟨j, hj1, hj2⟩ := infra_78_exists_outside_two
    {j | ¬ W.DiagramEq (X := q.host) (Y := A)
      (typeJoint (p := q.restrict f hf) Z1) (seqJoint (b.family j) Z1)}
    {j | ¬ W.DiagramEq (X := q.host) (Y := X)
      (typeJoint (p := (q.restrict f hf).restrict g hg) Z0') (seqJoint (sX.family j) Z0')}
    hcι (b.few_exceptions Z1 hιX) (sX.few_exceptions Z0' hιX)
    ((add_le_add hιX le_rfl).trans_lt hκX)
  simp only [Set.mem_ofPred_eq, not_not] at hj1 hj2
  have b1 := W.diagram_trans _ _ _ _ _ _ hj1 (hZ1b j)
  have b2 := W.diagram_trans _ _ _ _ _ _ b1 (W.diagram_symm _ _ _ _ (hZ0' j))
  have b3 := W.diagram_trans _ _ _ _ _ _ b2 (W.diagram_symm _ _ _ _ hj2)
  have E2 := W.diagram_trans _ _ _ _ _ _ b3 hq
  exact W.diagram_trans _ _ _ _ _ _ E1 E2

end
end AEC
