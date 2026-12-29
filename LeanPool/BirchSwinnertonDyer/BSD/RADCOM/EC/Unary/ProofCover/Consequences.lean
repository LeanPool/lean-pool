/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Factor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Sections
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Natural
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Linear
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Rational
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.Extend
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofCover
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Cube
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Bridge
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Sections.Consequences

/-! # Consequences of `UnaryDivide` -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG CategoryTheory Function

variable {E : Curve} {F : Type} [Field F] [E.Smooth F] {n : ℤ}

variable [IsAlgClosed F]

private lemma pullZ_factor (hn : (n:F) ≠ 0) (a : E.Point F)
    {ι : Type} [Fintype ι] (x : ι → E.Point F) (hi : Injective x)
    (hx : ∀ y, y ∈ Set.range x ↔ n • y = a) :
    ∃ u ∈ ((E.thetaAt a.toProj).pull (n • 𝟙 _) - ∑ i, E.thetaAt (x i).toProj).sects,
      IsUnit u ∧ pullZ n a = u * ∏ i, E.zAt (x i).toProj := by
  obtain ⟨u,hu,e⟩ := UnaryDivide.divide (pullZ_mem (n := n) a) x hi
    (fun i => (pullZ_zero ..).mpr ((hx _).mp ⟨i,rfl⟩))
  refine ⟨u,hu,unit_of hu ?_, e.trans (mul_comm ..)⟩
  intro y hz
  have hy : n • y = a := by
    rw [← pullZ_zero, e, Space.Fn.mul_apply, hz, mul_zero]
  have v : E.Van y.toProj 1 (∏ i, E.zAt (x i).toProj) := by
    rw [Curve.van_one_iff_eval _ (Line.prod_mem _ _ (fun i _ => E.zAt_mem (x i).toProj)),
      Curve.prod_zAt_eq_zero_point]
    obtain ⟨i,hi⟩ := (hx y).mpr hy
    exact ⟨i,Finset.mem_univ _,hi.symm⟩
  apply hn
  rw [← pullZ_jet hy, e, v.jet_mul_right,
    (Curve.associated_jet_zero y.toProj hu).eq_zero_iff.mpr hz, mul_zero]

private lemma point_finite (hn : n ≠ 0) (a : E.Point F) :
    Finite {x : E.Point F // n • x = a} := by
  by_contra h
  have := not_finite_iff_infinite.mp h
  let m := (n^2).toNat + 1
  let emb : Fin m ↪ {x : E.Point F // n • x = a} :=
    (Fin.valEmbedding).trans (Infinite.natEmbedding _)
  let x : Fin m → E.Point F := Subtype.val ∘ emb
  obtain ⟨u,hu,e⟩ := UnaryDivide.divide (pullZ_mem (n := n) a) x
    (Subtype.val_injective.comp emb.injective)
    (fun i => (pullZ_zero ..).mpr (emb i).property)
  have hs := (((Line.HasDiv.thetaAt a).pull_int n).sub
    (Line.HasDiv.sum_thetaAt Finset.univ x)).subsingleton_neg (by
      rw [one_mul, Finset.card_univ, Fintype.card_fin]; omega)
  have uz : u = 0 := congrArg Subtype.val (hs.allEq ⟨u,hu⟩ 0)
  have := point_infinite E F
  obtain ⟨b,hb⟩ := exists_ne a
  obtain ⟨y,rfl⟩ := point_surj hn b
  apply hb
  rw [← pullZ_zero, e, uz, mul_zero]
  rfl

private lemma point_card (hn : (n:F) ≠ 0) (a : E.Point F) :
    (Nat.card {x : E.Point F // n • x = a} : ℤ) = n^2 := by
  have := point_finite (n := n) (by rintro rfl; simp at hn) a
  let := Fintype.ofFinite {x : E.Point F // n • x = a}
  let x : {x : E.Point F // n • x = a} → E.Point F := Subtype.val
  obtain ⟨u,hu,v,-⟩ := UnaryFactor.factor hn a x Subtype.val_injective
    (by simp [x])
  have e := ((Line.HasDiv.sum_thetaAt Finset.univ x).pic_eq_iff
    ((Line.HasDiv.thetaAt a).pull_int n)).mp (Line.pic_eq.mpr ⟨_,hu,v⟩)
  simpa [Nat.card_eq_fintype_card] using e.1

end OAI.NumberTheory.BSD.RADCOM

namespace OAI.NumberTheory.BSD.RADCOM

public instance unaryFactor : UnaryFactor where
  factor := pullZ_factor

public instance unaryCover :
    UnaryCover where
  surjective _ _ _ _ _ := point_surj
  finite _ _ _ _ _ := point_finite
  card _ _ _ _ _ := point_card
  infinite := point_infinite

end OAI.NumberTheory.BSD.RADCOM
