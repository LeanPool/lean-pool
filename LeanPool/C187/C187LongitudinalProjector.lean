/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187LongitudinalRelabel
public import LeanPool.C187.C187AmbientFormBilinear

/-! # Longitudinal projector -/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

noncomputable section

variable {N M : ℕ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "G" => SpeciesPermutations N M

theorem longitudinalSign_mul (p q : G) :
    permutationSign (p * q) = permutationSign p * permutationSign q := by
  unfold permutationSign
  change (((Equiv.Perm.sign (p.1 * q.1) * Equiv.Perm.sign (p.2 * q.2) : ℤˣ) : ℤ) : ℝ) = _
  rw [map_mul, map_mul]
  push_cast
  ring

theorem longitudinalSign_sq (p : G) : permutationSign p ^ 2 = 1 := by
  unfold permutationSign
  rcases Int.units_eq_one_or (Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2) with h | h <;>
    rw [h] <;> norm_num

theorem longitudinalSign_inv (p : G) : permutationSign p⁻¹ = permutationSign p := by
  have h : permutationSign (1 : G) = 1 := by simp [permutationSign]
  have h1 := longitudinalSign_mul p p⁻¹
  rw [mul_inv_cancel, h] at h1
  have h2 := longitudinalSign_sq p
  nlinarith [congrArg (permutationSign p * ·) h1, congrArg (· * permutationSign p⁻¹) h2]

/-- The action of a species permutation on the longitudinal coordinates of a state. -/
def longitudinalAction (p : G) : State →ₗᵢ[ℝ] State :=
  reindexState (longitudinalIndex p⁻¹)

theorem longitudinalAction_ae (p : G) (u : State) :
    ⇑(longitudinalAction p u) =ᵐ[volume] ⇑u ∘ relabelLongitudinal p := by
  have h := reindexState_ae (longitudinalIndex p⁻¹) u
  change ⇑(longitudinalAction p u) =ᵐ[volume] ⇑u ∘ (relabelLongitudinal p⁻¹).symm at h
  rwa [relabelLongitudinal_inv, LinearIsometryEquiv.symm_symm] at h

theorem longitudinalAction_inv (p : G) (u : State) :
    longitudinalAction p (longitudinalAction p⁻¹ u) = u := by
  apply Lp.ext
  have h := (relabelLongitudinal p).measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (longitudinalAction_ae p⁻¹ u)
  filter_upwards [longitudinalAction_ae p (longitudinalAction p⁻¹ u), h] with x h1 h2
  have hre : relabelLongitudinal p⁻¹ (relabelLongitudinal p x) = x := by
    rw [relabelLongitudinal_inv, LinearIsometryEquiv.symm_apply_apply]
  rw [h1]
  exact h2.trans (congrArg u hre)

/-- The inverse cardinality of the species permutation group. -/
def longitudinalScale (N M : ℕ) : ℝ := (Fintype.card (SpeciesPermutations N M) : ℝ)⁻¹

/-- The signed permutation average onto the longitudinal antisymmetric space. -/
def longitudinalProjector : State →ₗ[ℝ] State :=
  longitudinalScale N M • ∑ p : G, permutationSign p • (longitudinalAction p).toLinearMap

/-- The signed permutation average applied to a pointwise representative. -/
def longitudinalProjectorRep (f : X → ℝ) (x : X) : ℝ :=
  longitudinalScale N M * ∑ p : G, permutationSign p * f (relabelLongitudinal p x)

theorem longitudinalProjector_apply (u : State) :
    longitudinalProjector u = longitudinalScale N M • ∑ p : G, permutationSign p •
        longitudinalAction p u := by
  simp [longitudinalProjector, LinearMap.sum_apply]

theorem longitudinalProjector_ae {u : State} {f : X → ℝ} (hu : ⇑u =ᵐ[volume] f) :
    ⇑(longitudinalProjector u) =ᵐ[volume] longitudinalProjectorRep f := by
  let A (p : G) := longitudinalAction p u
  let B (p : G) := permutationSign p • A p
  have hA (p : G) : ⇑(A p) =ᵐ[volume] fun x ↦ f (relabelLongitudinal p x) :=
    (longitudinalAction_ae p u).trans
      ((relabelLongitudinal p).measurePreserving.quasiMeasurePreserving.ae_eq_comp hu)
  have hB (p : G) : ⇑(B p) =ᵐ[volume] fun x ↦ permutationSign p * f (relabelLongitudinal p x) := by
    filter_upwards [Lp.coeFn_smul (permutationSign p) (A p), hA p] with x hx ha
    change B p x = permutationSign p * A p x at hx
    rw [hx, ha]
  rw [longitudinalProjector_apply]
  filter_upwards [Lp.coeFn_smul (longitudinalScale N M) (∑ p, B p), Lp.coeFn_finsetSum
      Finset.univ B,
    ae_all_iff.2 hB] with x hx hs hb
  change (longitudinalScale N M • ∑ p, B p) x = longitudinalScale N M * (∑ p, B p) x at hx
  rw [Finset.sum_apply] at hs
  rw [hx, hs, longitudinalProjectorRep]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ hb p

theorem longitudinalProjectorRep_sign (f : X → ℝ) (q : G) (x : X) :
    longitudinalProjectorRep f (relabelLongitudinal q x) =
      permutationSign q * longitudinalProjectorRep f x := by
  have hsign (p : G) : permutationSign p = permutationSign q * permutationSign (p * q) := by
    rw [longitudinalSign_mul, ← mul_assoc, mul_comm (permutationSign q) (permutationSign p),
      mul_assoc, ← pow_two, longitudinalSign_sq, mul_one]
  have hsum : (∑ p : G, permutationSign p * f (relabelLongitudinal p (relabelLongitudinal q x))) =
      permutationSign q * ∑ p : G, permutationSign p * f (relabelLongitudinal p x) := by
    calc
      _ = ∑ p : G, permutationSign q * (permutationSign (p * q) * f (relabelLongitudinal
          (p * q) x)) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← relabelLongitudinal_mul, ← mul_assoc, ← hsign]
      _ = ∑ p : G, permutationSign q * (permutationSign p * f (relabelLongitudinal p x)) :=
        Fintype.sum_equiv (Equiv.mulRight q) _ _ fun _ ↦ rfl
      _ = _ := (Finset.mul_sum ..).symm
  simp only [longitudinalProjectorRep, hsum]
  ring

theorem longitudinalProjector_fixes_ae {u : State}
    (hu : ∀ p : G, (⇑u ∘ relabelLongitudinal p) =ᵐ[volume] fun x ↦ permutationSign p * u x) :
    longitudinalProjector u = u := by
  apply Lp.ext
  filter_upwards [longitudinalProjector_ae (ae_eq_refl (⇑u)), ae_all_iff.2 hu] with x havg hsign
  rw [havg, longitudinalProjectorRep]
  have hsum : (∑ p : G, permutationSign p * u (relabelLongitudinal p x)) = ∑ _p : G, u x := by
    apply Finset.sum_congr rfl
    intro p _
    have hp := hsign p
    change u (relabelLongitudinal p x) = permutationSign p * u x at hp
    rw [hp, ← mul_assoc, ← pow_two, longitudinalSign_sq, one_mul]
  rw [hsum]
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
  rw [longitudinalScale, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hcard, one_mul]

theorem longitudinalProjector_idempotent (u : State) :
    longitudinalProjector (longitudinalProjector u) = longitudinalProjector u := by
  apply longitudinalProjector_fixes_ae
  intro p
  have ha := longitudinalProjector_ae (ae_eq_refl (⇑u))
  have hp := (relabelLongitudinal p).measurePreserving.quasiMeasurePreserving.ae_eq_comp ha
  filter_upwards [ha, hp] with x hx hpx
  change longitudinalProjector u (relabelLongitudinal p x) = _ at hpx
  change longitudinalProjector u (relabelLongitudinal p x) = permutationSign p *
      longitudinalProjector u x
  rw [hpx, Function.comp_apply, longitudinalProjectorRep_sign, hx]

theorem longitudinalProjector_adjoint (u v : State) :
    ⟪longitudinalProjector u, v⟫_ℝ = ⟪u, longitudinalProjector v⟫_ℝ := by
  have hi (p : G) : ⟪longitudinalAction p u, v⟫_ℝ = ⟪u, longitudinalAction p⁻¹ v⟫_ℝ := by
    conv_lhs => rw [← longitudinalAction_inv p v]
    exact (longitudinalAction p).inner_map_map _ _
  simp only [longitudinalProjector_apply, real_inner_smul_left, real_inner_smul_right,
    sum_inner, inner_sum, hi]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun p ↦ ?_
  change permutationSign p * ⟪u, longitudinalAction p⁻¹ v⟫_ℝ =
    permutationSign p⁻¹ * ⟪u, longitudinalAction p⁻¹ v⟫_ℝ
  rw [longitudinalSign_inv]

end
end C187.PassB
