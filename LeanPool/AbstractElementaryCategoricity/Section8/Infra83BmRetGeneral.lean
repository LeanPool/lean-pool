/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.BAMatch83

/-!
- result: Lemma 8.3 (The marked-pair template)
- source: source/openai-tex/build/sections/08-marked-increments.tex:132-139
- step: the distinguished retraction indices of the matched sample.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- English (Lemma 8.3 proof, aec.tex 3376-3378): "The positions representing r_i(u) in J_H, for the
λ distinguished retraction indices, require only the additional index i. ... The specified positions
match those representing an actual tuple u_* ∈ Y and its images under the corresponding actual
retractions." The retraction slot of the sample sequence at `φ(i)` is a retraction index `jdx i`
of the sample's Corollary 6.16 family (the slot formulas `slotθ` are in the colours, `Hulls83G.hθ`),
injectively (3348 "Distinct indices are retained as distinct indices").
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): piece of `infra_83_ba_match_general`. -/
theorem infra_83_bm_ret_general {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {P : StationaryPrescription K S W} {R : Set Cardinal.{u}}
    {DD : DistinguishedData W} {SL : SampleLang83G W P R} {Hc : Hulls83G SL} (A : EvalCol83G SL Hc)
    (I : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I] (hI : #I ∈ A.T) (N : ℕ)
      (κ : Cardinal.{u}) (B : BMSample83 A I hI N κ)
    (E : ExpWit83 SL.toSampleLangData83G DD B.M) (hN : 1 ≤ N) :
    ∃ jdx : I → E.AR.index, Function.Injective jdx ∧ ∀ i,
      E.ix (jdx i) = B.base (B.φ i) SL.retSlot := by
  classical
  have hret : ∀ i, Language.Structure.RelMap SL.isRet ![B.base (B.φ i) SL.retSlot] := by
    intro i
    have h1 : ({i} : Finset I).card = 1 := Finset.card_singleton i
    have hev := A.evaluates I hI 1 one_pos {i} h1
    have hθ := Hc.hθ 1 one_pos 0 SL.retSlot
    rw [← hev] at hθ
    have hE : @Language.Formula.Realize SL.L _ (A.lstr I hI) _ (SL.slotθ SL.retSlot)
        (fun _ => A.seq I hI i SL.retSlot) := by
      have := (@Language.Formula.realize_relabel SL.L _ (A.lstr I hI) _ _ _ _ _).1 hθ
      convert this using 2
      simp [Hull83.bundleOf, Finset.orderEmbOfFin_singleton]
    let ψ : SL.L.Formula ({a // a ∈ ({i} : Finset I)} × Fin SL.r) :=
      (SL.slotθ SL.retSlot).relabel (fun _ => (⟨i, Finset.mem_singleton_self i⟩, SL.retSlot))
    have hψ := (B.transfer {i} (Finset.singleton_nonempty i) (by rw [h1]; exact hN) ψ).1 (by
      change @Language.Formula.Realize SL.L _ (A.lstr I hI) _ ((SL.slotθ SL.retSlot).relabel _) _
      rw [@Language.Formula.realize_relabel SL.L _ (A.lstr I hI)]
      exact hE)
    have hM : (SL.slotθ SL.retSlot).Realize (fun _ => B.base (B.φ i) SL.retSlot) := by
      have := Language.Formula.realize_relabel.1 hψ
      exact this
    exact ((SL.toSampleLangData83G.realize_slotθ SL.retSlot _).1 hM).2.2.2 rfl
  choose jdx hjdx using fun i => (E.isRet _).1 (hret i)
  refine ⟨jdx, fun i j h => ?_, hjdx⟩
  have : B.base (B.φ i) SL.retSlot = B.base (B.φ j) SL.retSlot := by
    rw [← hjdx i, ← hjdx j, h]
  exact B.φ.injective (B.hinj SL.retSlot this)

end
end AEC
