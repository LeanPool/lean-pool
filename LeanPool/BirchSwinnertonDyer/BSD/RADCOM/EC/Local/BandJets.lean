/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Natural
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.Band
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.Band.Consequences

/-!
# Jet matrices over smooth local models

Rows are actual jet functionals in the model's normalized local frames.
Proper-length prefixes are split-surjective; also stacked prefixes for
distinct reductions and proper total length. See service `BandStack`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Matrix

variable (E : Curve) {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
  (P : E.Proj A) (n k : ℕ)

namespace Curve

/-- The `k × n` matrix of the first `k` jets at `P` of the band sections. -/
@[expose]
def bandJets : Matrix (Fin k) (Fin n) A :=
  Matrix.of fun i j => E.jet P i (E.band A n j)

theorem bandJets_mulVec (x) (i) :
    (E.bandJets P n k *ᵥ x) i = E.jet P i (E.bandSec A n x) := by
  rw [Matrix.mulVec, dotProduct, bandSec_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

theorem bandJets_van (x) :
    E.bandJets P n k *ᵥ x = 0 ↔ E.Van P k (E.bandSec A n x) := by
  rw [van_iff_seq, show E.bandJets P n k *ᵥ x = E.jetSeq P k (E.bandSec A n x)
    from funext (bandJets_mulVec _ _ _ _ x)]

variable {B : Type} [CommRing B] [IsLocalRing B] [E.Smooth B]

theorem map_bandJets (f : A →+* B) [IsLocalHom f] :
    (E.bandJets P n k).map f = E.bandJets (P.map f) n k := by
  ext i j
  rw [Matrix.map_apply, bandJets, Matrix.of_apply,
    ←jet_extend P (E.band_mem ..), extend_band]
  rfl

theorem bandJets_van_map {f : A →+* B} (hf : Function.Injective f) (x) :
    E.bandJets P n k *ᵥ x = 0 ↔ E.Van (P.map f) k (E.bandSec B n (f ∘ x)) := by
  rw [bandJets_van, ←van_extend_iff_of_injective P (E.bandSec_mem ..) hf, extend_bandSec]

end Curve

/-- Stacked rank theorem for unary jets over local models. -/
class BandStack : Prop where
  surj {ι : Type} [Fintype ι]
      (E : Curve) {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
      (P : ι → E.Proj A)
      (hP : Function.Injective fun i => (P i).map (IsLocalRing.residue A))
      {n : ℕ} (k : ι → ℕ) (hk : ∑ i, k i < n)
      (y : ∀ i, Fin (k i) → A) :
      ∃ x, ∀ i, E.bandJets (P i) n (k i) *ᵥ x = y i

end OAI.NumberTheory.BSD.RADCOM
