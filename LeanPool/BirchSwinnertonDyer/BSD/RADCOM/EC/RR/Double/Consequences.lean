/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.RR.Axis
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.RR
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.AG.Frame
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.RR.Double
import all LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.RR.Double
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Cube
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.RR.Inputs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.RR.Axis.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.RR.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Sections.Consequences

/-! # Consequences of `Coh`, `EllInput` -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.RRAux
open CategoryTheory AG AG.Space

variable {ι : Type} [Fintype ι]
variable {E : Curve} {F : Type} [Field F] {c : ι → Color}

variable [E.Smooth F]

variable {L : Line (E.powX F c)} {d : ι → ℤ}
variable {t : ∀ j, pt F ⟶ (coord E c j).X F}

variable [IsAlgClosed F]

private lemma good_twist (a : pt F ⟶ E.X F) :
    ∃ b, a - (2:ℕ) • b ≠ 0 := by
  by_cases h : a = 0
  · obtain ⟨b,hb⟩ := EllInput.nonzero_double E F
    exact ⟨b, by rw [h, zero_sub, neg_ne_zero]; exact hb⟩
  · exact ⟨0, by rw [smul_zero, sub_zero]; exact h⟩

attribute [local instance] EllInput.projective

omit [Fintype ι] in
private lemma descend [Finite ι] {q : ℕ} {M : Line (E.powX F c)}
    (h : (L.pull (2 • 𝟙 _)).pic = M.pic) (hM : Subsingleton (M.H q)) :
    Subsingleton (L.H q) := by
  cases nonempty_fintype ι
  have := power_projective E F c
  exact subsingleton_double _ (Coh.of_pic h hM)

public lemma DoubleModel.concentrated (h : DoubleModel L d) (hd : ∀ j, d j ≠ 0) :
    L.Concentrated (index d) := by
  obtain ⟨t,ht⟩ := h
  have hp : (L.pull (2 • 𝟙 _)).pic = (extLine d t).pic := ht.trans extLine_pic.symm
  have hm : (extLine d t).Concentrated (index d) := by
    refine Coh.external_concentrated (fun j => factor (d j) (t j)) (fun j => if d j <
      0 then 1 else 0) ?_
    intro j
    split
    · exact (hasDiv ..).concentrated_one ‹_›
    · exact (hasDiv ..).acyclic (lt_of_le_of_ne (le_of_not_gt ‹_›) (hd j).symm)
  intro i hi
  exact descend hp (hm i hi)

public lemma DoubleModel.twist (h : DoubleModel L d)
    (j : ι) (h0 : d j = 0) :
    ∃ b, (L - wall E c j 0 + wall E c j b).Vanishes := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨b,hb⟩ := good_twist (t j)
  obtain ⟨t',hj,hp⟩ := twist_model ht j b
  have hm : (extLine d t').Vanishes := by
    refine Coh.external_vanishes (fun i => factor (d i) (t' i)) j
      ((hasDiv ..).vanishes h0 ?_)
    simpa only [Ne, AddEquiv.map_eq_zero_iff, neg_eq_zero, hj] using hb
  exact ⟨b, fun i => descend hp (hm i)⟩

end OAI.NumberTheory.BSD.RADCOM.RRAux
