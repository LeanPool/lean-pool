/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.LabeledSurvivors

/-! # U3 Erasure Information -/

@[expose] public section
namespace U3
open Finset
noncomputable section

theorem entropy_tagged {S : Type*} [Fintype S] {B : S → Type*} [∀ s, Fintype (B s)]
    (w : S → ℝ) (f : ∀ s, B s → ℝ) (hn : ∀ s, ∑ v, f s v = 1) :
    Hfin (fun t : Sigma B => w t.1 * f t.1 t.2) = Hfin w + ∑ s, w s * Hfin (f s) := by
  unfold Hfin; rw [Fintype.sum_sigma]
  simp_rw [show ∀ s, (∑ v, bitTerm (w s * f s v)) = bitTerm (w s) + w s * Hfin (f s) from
    fun s => entropy_scale _ _ (hn s)]
  rw [sum_add_distrib]; rfl

variable {d : ℕ} {S : Type*} [Fintype S]
/-- Joint mass of the fair write and tagged surviving reports, weighted by the tag mass and using
the tag's survivor count. -/
def taggedWrite (p : G d → ℝ) (w : S → ℝ) (m : S → List Bool)
    (g : G d) (t : Σ s : S, Fin (kept (m s)) → G d) : ℝ :=
  w t.1 * writtenMass p g t.2

theorem tagged_joint_entropy (p : G d → ℝ) (hn : ∑ z, p z = 1) (w : S → ℝ) (m : S → List Bool) :
    pairH (taggedWrite p w m) = Hfin w + ∑ s, w s * writeH p (kept (m s)) := by
  have h (s : S) : (∑ u : G d × (Fin (kept (m s)) → G d), writtenMass p u.1 u.2) = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [written_marginal p hn]; exact haar_normalized d
  unfold pairH taggedWrite
  simp_rw [Fintype.sum_sigma]; rw [sum_comm]
  have h' (s : S) : (∑ g, ∑ y : Fin (kept (m s)) → G d, bitTerm (w s * writtenMass p g y)) =
      bitTerm (w s) + w s * writeH p (kept (m s)) := by
    have t := entropy_scale (w s) (fun u : G d × (Fin (kept (m s)) → G d) =>
      writtenMass p u.1 u.2) (h s)
    simpa only [Hfin, Fintype.sum_prod_type, writeH] using t
  simp only [h', sum_add_distrib, Hfin]

theorem tagged_information (p : G d → ℝ) (hn : ∑ z, p z = 1) (w : S → ℝ)
    (hw : ∑ s, w s = 1) (m : S → List Bool) :
    finiteMI (taggedWrite p w m) = ∑ s, w s * payloadI p (kept (m s)) := by
  have hg (g : G d) : (∑ t, taggedWrite p w m g t) = haarMass d := by
    simp only [taggedWrite, Fintype.sum_sigma, ← mul_sum, written_marginal p hn, ← sum_mul, hw,
      one_mul]
  have hy (t : Σ s : S, Fin (kept (m s)) → G d) :
      (∑ g, taggedWrite p w m g t) = w t.1 * reports p t.2 := by
    simp only [taggedWrite, ← mul_sum, written_joint_exchangeable, prefix_marginal p hn]
  unfold finiteMI
  simp only [hg, hy, haar_bits, tagged_joint_entropy p hn]
  rw [entropy_tagged _ (fun s (v : Fin (kept (m s)) → G d) => reports p v)
    (fun s => reports_normalized p hn _)]
  simp only [payload_entropy_identity p hn, entropy_written_reports, mul_sub, mul_add,
    sum_sub_distrib,
    sum_add_distrib, ← sum_mul, hw, one_mul, blockH]; ring

end
end U3
