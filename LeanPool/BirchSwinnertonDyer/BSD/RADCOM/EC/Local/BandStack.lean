/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Local.BandJets
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Division
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Sections
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Poincare
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Rank
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Cube
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.DivisionProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.BandBasis
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Division.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Poincare.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Sections.Consequences

/-!
# Stacked jet surjectivity

Via residue field Riemann-Roch and elementary lifting.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Matrix IsLocalRing

lemma stackLift {A : Type} [CommRing A] [IsLocalRing A]
    {m n : Type} [Finite m] [Fintype n] (T : Matrix m n A)
    (h : Function.Surjective (T.map (residue A)).mulVec) :
    Function.Surjective T.mulVec := by
  cases nonempty_fintype m
  classical
  choose x hx using fun j => h (Pi.single j 1)
  choose r hr using residue_surjective (R := A)
  let B : Matrix n m A := of fun i j => r (x j i)
  have h1 : (T * B).map (residue A) = 1 := by
    ext i j
    simp only [map_apply, Matrix.mul_apply, map_sum, map_mul, B, of_apply, hr]
    rw [Matrix.one_apply, ←Pi.single_apply]
    exact congrFun (hx j) i
  have hu : IsUnit (T * B).det := by
    rw [←residue_ne_zero_iff_isUnit, RingHom.map_det]
    change ((T * B).map (residue A)).det ≠ 0
    simp [h1]
  exact fun y => ⟨B *ᵥ ((T * B)⁻¹ *ᵥ y),
    by rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]⟩

public instance bandStack :
    BandStack where
  surj := by
    intro ι _ E A _ _ _ P hP n k hk y
    let T : Matrix ((i : ι) × Fin (k i)) (Fin n) A := of fun p =>
      E.bandJets (P p.1) n (k p.1) p.2
    suffices h : Function.Surjective (T.map (residue A)).mulVec by
      obtain ⟨x,hx⟩ := stackLift T h (fun p => y p.1 p.2)
      exact ⟨x, fun i => funext fun j => congrFun hx ⟨i,j⟩⟩
    let Q (i) := (P i).map (residue A)
    have := E.smooth_map (residue A)
    have hr := (AG.Line.HasDiv.nsmul_theta n).jetSeqs_surjective Q hP k (by exact_mod_cast hk)
    intro z
    obtain ⟨s,hs⟩ := hr (fun i j => z ⟨i,j⟩)
    obtain ⟨x,hx⟩ := BandBasis.surj E _ (by omega : 0 < n) s.property
    refine ⟨x, ?_⟩
    funext p
    obtain ⟨i,j⟩ := p
    change ((E.bandJets (P i) n (k i)).map (residue A) *ᵥ x) j = _
    rw [E.map_bandJets, E.bandJets_mulVec, hx]
    exact congrFun (congrFun hs i) j

end OAI.NumberTheory.BSD.RADCOM
