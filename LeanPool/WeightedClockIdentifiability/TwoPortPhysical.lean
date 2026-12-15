/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PartialLocalFactors
public import LeanPool.WeightedClockIdentifiability.PartialGreenPositive
public import LeanPool.WeightedClockIdentifiability.TwoPortForests

/-! DRE11 actual two-port numerator factorization, using only controlled edges
01,02,12,13,23 in a full finite network. The arbitrary exterior remains in the
principal block of the full killed inverse; no global root star is assumed. -/

@[expose] public section

namespace CXS6106n.TwoPortPhysical
open Matrix CXS61.PhysicalResponse CXS61.PartialGreen
open CellObservationUniqueness PartialLocalFactors TwoPortForests
open scoped BigOperators
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- The source vertex of each edge in the restricted graph. -/
def tail : Fin 5 → Fin 4 := ![0,0,1,1,2]
/-- The destination vertex of each edge in the restricted graph. -/
def head : Fin 5 → Fin 4 := ![1,2,2,3,3]

/-- The directed rates on the selected two-port graph. -/
def localRates (f r : Fin 5 → ℝ) : Rates ℝ :=
  ⟨r 0,r 1,f 2,r 2,f 3,r 3,f 4,r 4⟩

omit [Fintype E] [DecidableEq E] in
lemma selected_incidence (src dst : E → Fin (n + 1)) (cell : Fin 5 → E)
    (w : Fin 3 → Fin n)
    (hs : ∀ e, src (cell e) = vertexMap w (tail e))
    (hd : ∀ e, dst (cell e) = vertexMap w (head e)) :
    (hiddenRows (edgeIncidence src dst (K:=ℝ))).submatrix id cell =
      injection w * (incidence (K:=ℝ)) := by
  ext i e
  change edgeIncidence src dst i.succ (cell e) =
    ∑ j : Fin 3, injection w i j * incidence (K:=ℝ) j e
  fin_cases e <;>
    simp [edgeIncidence, hs, hd, tail,
      head, vertexMap, injection, incidence, Fin.sum_univ_three] <;>
    split_ifs <;> norm_num

omit [Fintype E] [DecidableEq E] in
lemma selected_rate (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (cell : Fin 5 → E) (w : Fin 3 → Fin n)
    (hs : ∀ e, src (cell e) = vertexMap w (tail e))
    (hd : ∀ e, dst (cell e) = vertexMap w (head e)) :
    (hiddenCols (edgeRateTranspose src dst f r)).submatrix cell id =
      rateRows (localRates (f ∘ cell) (r ∘ cell)) * (injection w).transpose := by
  ext e i
  fin_cases e <;>
    simp [hiddenCols, edgeRateTranspose, Matrix.submatrix, hs, hd, tail,
      head, vertexMap, injection, rateRows, localRates, Matrix.mul_apply,
      Fin.sum_univ_three, eq_comm]

omit [DecidableEq E] in
/-- Full-network physical B factors with the original direct rates and only
T = the three selected hidden coordinates of the full killed inverse. -/
theorem actual_numerator_factor (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (cell : Fin 5 → E) (w : Fin 3 → Fin n)
    (hs : ∀ e, src (cell e) = vertexMap w (tail e))
    (hd : ∀ e, dst (cell e) = vertexMap w (head e)) :
    (physicalB src dst f r).submatrix cell cell =
      transfer (localRates (f ∘ cell) (r ∘ cell))
      (((killed (rateGenerator src dst f r))⁻¹).submatrix w w) := by
  unfold physicalB
  rw [Matrix.submatrix_mul _ _ cell id cell Function.bijective_id,
      Matrix.submatrix_mul _ _ cell id id Function.bijective_id]
  simp only [Matrix.submatrix_id_id]
  rw [selected_rate src dst f r cell w hs hd,
      selected_incidence src dst cell w hs hd]
  unfold transfer
  calc
    _ = rateRows (localRates (f ∘ cell) (r ∘ cell)) *
        ((injection w).transpose * (killed (rateGenerator src dst f r))⁻¹ * injection w) *
          (incidence (K:=ℝ)) := by
      simp only [rateGenerator, Matrix.mul_assoc]
    _ = _ := by rw [injection_green]

/-- Transfer positivity for any injectively selected Green block, with no
symmetry premise. This is just a reindexing of the principal-minor theorem. -/
theorem inverse_selected_det_pos {H J : Type*} [Fintype H] [DecidableEq H]
    [Fintype J] [DecidableEq J]
    (M : Matrix H H ℝ) (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (hcol : ∀ j, 0 ≤ ∑ i, M i j) (hreach : ReachesStrict M)
    (f : J → H) (hf : Function.Injective f) :
    0 < ((M⁻¹).submatrix f f).det := by
  classical
  let p : H → Prop := fun i => i ∈ Set.range f
  let _ : Fintype {i // p i} := Subtype.fintype p
  let e : J ≃ {i // p i} := Equiv.ofInjective f hf
  have hp := inverse_principal_det_pos M hoff hcol hreach p
  have he := Matrix.det_submatrix_equiv_self e
    ((M⁻¹).submatrix (Subtype.val : {i // p i} → H)
      (Subtype.val : {i // p i} → H))
  rw [← he] at hp
  exact hp

/-- Both matched Green determinants are positive for the same arbitrary
killed operator. Only injectivity of the three actual hidden labels is needed. -/
theorem selected_green_pos (M : Matrix (Fin n) (Fin n) ℝ)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hcol : ∀ j, 0 ≤ ∑ i, M i j)
    (hreach : ReachesStrict M) (w : Fin 3 → Fin n) (hw : Function.Injective w) :
    0 < green12 ((M⁻¹).submatrix w w) ∧ 0 < ((M⁻¹).submatrix w w).det := by
  have hv : Function.Injective (![0,1] : Fin 2 → Fin 3) := by decide
  have h2 := inverse_selected_det_pos M hoff hcol hreach (w ∘ (![0,1])) (hw.comp hv)
  exact ⟨h2, inverse_selected_det_pos M hoff hcol hreach w hw⟩

end
end CXS6106n.TwoPortPhysical
