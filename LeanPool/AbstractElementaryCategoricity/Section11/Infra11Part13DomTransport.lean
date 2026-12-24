/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.AllDominated
public import LeanPool.AbstractElementaryCategoricity.Section5.NamedWorkingScheme
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sRename

/-!
- result: Claim 11.13 (Primeness over bounded complementary pieces), first clause
- step: all-domination passes along an onto arrow over `X` matching the tuples.
- excerpt: aec.tex 4546 "Thus V = U, proving the domination assertion."
- reading: Definition 7.4 is a condition on the types `tp(b, c/X)` of bounded tuples; an arrow
  `Z → U` over `X`, onto at every vertex and carrying `c` to `b`, is an isomorphism of hosts
  (its inverse is permitted by coherence), so every bounded tuple of `U` is the image of one of
  `Z` with the same type and the same isolating parameters.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A permitted arrow of hosts over the base, carrying the coordinates of `t0` to those of `t1`,
lets `t0` inherit every Galois-type identification of `t1`. -/
theorem infra_11_13_sgt_host_pre {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ}
    {t0 t1 t2 : TupleOver K S W hμ X} {idx : Type u} {e0 : t0.idx ≃ idx} {e1 : t1.idx ≃ idx}
    {e2 : t2.idx ≃ idx}
    (h : SystemArrow K S (W.asSystem t0.hν t0.host) (W.asSystem t1.hν t1.host))
    (hh : W.permitted (X := t0.host) (Y := t1.host) h)
    (hinc : ∀ v, (h.onVertex v).comp (t0.incl.onVertex v) = t1.incl.onVertex v)
    (hval : ∀ i, h.mapOcc (t0.val (e0.symm i)) = t1.val (e1.symm i))
    (H : SameGaloisType t1 t2 e1 e2) : SameGaloisType t0 t2 e0 e2 := by
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩ := H
  refine ⟨ρ, hρ, top, SystemArrow.comp h f1, f2, W.comp h f1 hh hf1, hf2, fun v => ?_,
    fun i => ?_⟩
  · rw [← hc v, ← hinc v]
    rfl
  · have := hv i
    rw [← hval i] at this
    exact this

theorem infra_11_13_dom_transport {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X Z U : W.Object μ hμ}
    (incl : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Z))
    (hincl : W.permitted (X := X) (Y := Z) incl)
    (sf : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ U))
    (hsf : W.permitted (X := X) (Y := U) sf)
    (emb : SystemArrow K S (W.asSystem hμ Z) (W.asSystem hμ U))
    (hemb : W.permitted (X := Z) (Y := U) emb) (hcomp : SystemArrow.comp incl emb = sf)
    (hsurj : ∀ v, Function.Surjective (emb.onVertex v)) {ι : Type u} (hι : #ι < μ)
    (c : ι → Occurrence K S (W.asSystem hμ Z)) (b : ι → Occurrence K S (W.asSystem hμ U))
    (hcb : ∀ i, emb.mapOcc (c i) = b i) (hdom : AllDominated incl hincl ι c) :
    AllDominated sf hsf ι b := by
  classical
  intro cIdx c' hc
  let d : cIdx → Occurrence K S (W.asSystem hμ Z) :=
    fun j => ⟨(c' j).1, Function.surjInv (hsurj (c' j).1) (c' j).2⟩
  have hd : ∀ j, emb.mapOcc (d j) = c' j := fun j => by
    change (⟨(c' j).1, emb.onVertex (c' j).1 (Function.surjInv (hsurj (c' j).1) (c' j).2)⟩ :
      Occurrence K S (W.asSystem hμ U)) = c' j
    rw [Function.surjInv_eq (hsurj (c' j).1)]
  have hb : ∀ v, Function.Bijective (emb.onVertex v) :=
    fun v => ⟨(emb.onVertex v).injective, hsurj v⟩
  let ψ := infra79sInvArrow emb hb
  have hψ : W.permitted (X := U) (Y := Z) ψ := by
    refine W.coherent ψ (SystemArrow.refl _) emb
      (W.structural_iso U U _ (W.isStructIso_refl U)) hemb (fun v => ?_)
    ext y
    exact infra_79s_invArrow_right emb hb v y
  have hsfv : ∀ v x, emb.onVertex v (incl.onVertex v x) = sf.onVertex v x := fun v x => by
    rw [← hcomp]; rfl
  obtain ⟨κ, Zp, hκ, H⟩ := hdom cIdx d hc
  refine ⟨κ, Zp, hκ, fun q' e' hν hmarg hdiag => ?_⟩
  have hα : #((ι ⊕ cIdx) ⊕ κ) < μ := by
    simp only [Cardinal.mk_sum, Cardinal.lift_id]
    have h0 := W.eligible_infinite μ hμ
    exact Cardinal.add_lt_of_lt h0 (Cardinal.add_lt_of_lt h0 hι hc) hκ
  -- the competitor's marginal hypothesis, read over `Z`
  have hm0 : SameGaloisType ((asTuple incl hincl (seqJoint c d)).marginal (Equiv.refl _))
      (q'.marginal e') (Equiv.refl ι) (Equiv.refl ι) :=
    infra_11_13_sgt_host_pre (t1 := (asTuple sf hsf (seqJoint b c')).marginal (Equiv.refl _))
      (e1 := Equiv.refl ι) emb hemb (fun v => by ext x; exact hsfv v x) (fun i => hcb i) hmarg
  -- the competitor's diagram hypothesis, read over `Z`
  have hd0 : W.DiagramEq (X := Z) (Y := q'.host)
      (alignJoint (Equiv.refl _) (typeJoint (p := asTuple incl hincl (seqJoint c d)) Zp))
      (alignJoint e' (typeJoint (p := q') Zp)) := by
    have hp := W.diagram_preserved Z U emb hemb
      (alignJoint (Equiv.refl _) (typeJoint (p := asTuple incl hincl (seqJoint c d)) Zp)) hα hα
    refine W.diagram_trans _ _ _ _ _ _ hp ?_
    convert hdiag using 1
    all_goals try rfl
    apply heq_of_eq
    funext s
    rcases s with (i | j) | j
    · exact hcb i
    · exact hd j
    · change (⟨(Zp j).1, emb.onVertex _ (incl.onVertex _ (Zp j).2)⟩ :
        Occurrence K S (W.asSystem hμ U)) = ⟨(Zp j).1, sf.onVertex _ (Zp j).2⟩
      rw [hsfv]
  have S0 := H q' e' hν hm0 hd0
  refine infra_11_13_sgt_host_pre (t1 := asTuple incl hincl (seqJoint c d)) ψ hψ
    (fun v => ?_) (fun s => ?_) S0
  · ext x
    change ψ.onVertex v (sf.onVertex v x) = incl.onVertex v x
    rw [← hsfv]
    exact infra_79s_invArrow_left emb hb v _
  · rcases s with i | j
    · change ψ.mapOcc (b i) = c i
      rw [← hcb i]
      change (⟨(c i).1, ψ.onVertex _ (emb.onVertex _ (c i).2)⟩ :
        Occurrence K S (W.asSystem hμ Z)) = c i
      rw [infra_79s_invArrow_left]
    · change ψ.mapOcc (c' j) = d j
      rw [← hd j]
      change (⟨(d j).1, ψ.onVertex _ (emb.onVertex _ (d j).2)⟩ :
        Occurrence K S (W.asSystem hμ Z)) = d j
      rw [infra_79s_invArrow_left]

end
end AEC
