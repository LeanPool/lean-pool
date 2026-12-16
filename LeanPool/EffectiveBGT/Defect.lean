/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Telescope

/-! # Defect in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} [Fintype (Window L A)]

open Classical in
/-- The squared error coefficient for the spectral model at budget `K`. -/
def defect (K : Budget) := (slope K * scale K) ^ 2

namespace Model
variable (h : L.Covered K A) (M : Model L A K)
variable {g y z : G}

open Classical in
theorem mixed_identity (hg : g ∈ L.power A 4) (hy : y ∈ L.power A 4) (m : L.mul g y z)
    (i : M.Index) :
    let v := M.P *ᵥ i.2
    let a := shift (action h i.1.val) *ᵥ delta (action h y) v
    let b := shift (action h (conjugate L i.1.val g)).symm *ᵥ v - v
    M.coeff h z i - M.coeff h g i - M.coeff h y i = (b ⬝ᵥ a) / normSq i.2 := by
  let v := M.P *ᵥ i.2
  have gx := pad h hg (n := 12) (by decide) (by decide)
  have yx := pad h hy (n := 12) (by decide) (by decide)
  have zx := pad h (joined h hg hy (by decide) m) (n := 12) (by decide) (by decide)
  have eq : delta (action h z) v - delta (action h g) v =
      shift (action h g) *ᵥ delta (action h y) v := by
    simp only [← delta_apply, sub_mulVec, one_mulVec, mulVec_sub, v,
      action_mul h gx yx zx m (M.support i.2), sub_sub_sub_cancel_left]
  have mov := move_probe h hg i.1.property.1 (wide_delta h hy (M.support i.2))
  dsimp only [coeff]
  rw [← sub_div, ← dotProduct_sub, ← mulVec_sub, eq, mov, adjoint_shift
    (action h (conjugate L i.1.val g)), ← sub_div, sub_dotProduct]

open Classical in
theorem coeff_defect (hg : g ∈ M.toTests.ball 4) (hy : y ∈ M.toTests.ball 4) (m : L.mul g y z)
    (i : M.Index) :
    |M.coeff h z i - M.coeff h g i - M.coeff h y i| ≤
      defect K * M.length h g * M.length h y := by
  let v := M.P *ᵥ i.2
  let a := shift (action h i.1.val) *ᵥ delta (action h y) v
  let w := conjugate L i.1.val g
  let b := shift (action h w).symm *ᵥ v - v
  have hw := M.toTests.ball_mono (by norm_num : (1 : ℝ) ≤ 4) i.1.property
  have p := M.toTests.conj_bound h hw hg
  have hp := (scale_pos K).le
  have ca := mul_nonneg (M.nonneg y) hp
  have cb := mul_nonneg (M.nonneg w) hp
  have bd : normSq b ≤ (M.q w * scale K) ^ 2 * normSq i.2 := by
    rw [show b = shift (action h w).symm *ᵥ v - v by rfl, normSq_comm, delta_adjoint_norm]
    exact M.delta_bound h (pad h p.1 (by decide) (by decide)) _
  have ad : normSq a ≤ (M.q y * scale K) ^ 2 * normSq i.2 :=
    (shift_norm _ _).le.trans (M.delta_bound h (pad h hy.1 (by decide) (by decide)) _)
  have t := normalized_dot cb ca (normSq_nonneg i.2) (normSq_nonneg i.2) bd ad
  rw [show (normSq i.2 + normSq i.2) / 2 = normSq i.2 by ring] at t
  rw [M.mixed_identity h hg.1 hy.1 m i]
  refine t.trans ?_
  have e := mul_le_mul_of_nonneg_right (M.conjugate_bound h hg hw) hp
  have f := mul_le_mul_of_nonneg_right (M.linear_bound h hy) hp
  exact (mul_le_mul e f ca (cb.trans e)).trans_eq (by unfold defect; ring)

open Classical in
/-- Both signs of the coefficient vector have quadratic additive error.
The negative sign uses the reversed binary product inside A⁸. -/
theorem vector_defect (hg : g ∈ M.toTests.ball 4) (hy : y ∈ M.toTests.ball 4) (m : L.mul g y z)
    (i : Bool × M.Index) :
    |M.vector h z i - M.vector h g i - M.vector h y i| ≤
      defect K * M.length h g * M.length h y := by
  unfold vector
  cases i.1 with
  | true => exact M.coeff_defect h hg hy m i.2
  | false =>
    have e := M.coeff_defect h (M.toTests.inverse h hy) (M.toTests.inverse h hg)
      (inv_mul_four h hg.1 hy.1 m) i.2
    rw [M.length_inv h (pad h hy.1 (by decide) (by decide)),
      M.length_inv h (pad h hg.1 (by decide) (by decide)), mul_right_comm, sub_right_comm] at e
    exact e

open Classical in
theorem length_mul (hg : g ∈ M.toTests.ball 4) (hy : y ∈ M.toTests.ball 4) (m : L.mul g y z) :
    M.length h z ≤ M.length h g + M.length h y + defect K * M.length h g * M.length h y := by
  have a := pad h hg.1 (n := 12) (by decide) (by decide)
  have b := pad h hy.1 (n := 12) (by decide) (by decide)
  have ng := M.length_nn h a
  have ny := M.length_nn h b
  have nd : 0 ≤ defect K := sq_nonneg _
  apply M.length_le h (by positivity)
  intro i
  obtain ⟨p, q⟩ := abs_le.mp (M.vector_defect h hg hy m i)
  obtain ⟨e, f⟩ := abs_le.mp (M.coord_le h a i)
  obtain ⟨u, v⟩ := abs_le.mp (M.coord_le h b i)
  exact abs_le.mpr ⟨by linarith only [p, e, u], by linarith only [q, f, v]⟩

end Model
end BGT.Local.Paths
