/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.RR.Consequences
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Serre
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.RR
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Cube
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Positive
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Exact
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.H.Pull
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Basis
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Cartier
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Points
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Cube
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.PositiveProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Positive.Consequences

/-! # Consequences of `ProofRR` -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open AG AG.Space Function Module
variable {F : Type} [Field F]
variable {E : Curve} [E.Smooth F]

open Line.HasDiv

private lemma unique_zero {d : ℤ} {a : E.Point F}
    (h : (0 : Line (E.X F)).HasDiv d a) : d = 0 ∧ a = 0 := by
  have eq q := (h.finrank_H q).symm.trans (zero.finrank_H q)
  by_contra hn
  have i := eq 0
  have j := eq 1
  simp [hq,h0,hn] at i j
  omega

public instance unary : Unary where
  sections {_ _} _ _ {L _ _} h :=
    have := h.finite_H 0
    ⟨Module.Finite.equiv L.equivH0.symm, L.equivH0.finrank_eq.trans (h.finrank_H 0)⟩
  unique h h' := by
    have hh := h.sub h'
    rw [sub_self] at hh
    obtain ⟨i,j⟩ := unique_zero hh
    exact ⟨sub_eq_zero.mp i,sub_eq_zero.mp j⟩

end OAI.NumberTheory.BSD.RADCOM
