/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.LocalGreenObservations
public import LeanPool.WeightedClockIdentifiability.CliqueTreeInverse

/-! Sparse observed-entry agreement determines the full physical Green matrix
on a supplied topology-only clique decomposition. The decomposition does not
contain any matrix equality. Generic chart nonemptiness is separate. -/

@[expose] public section

namespace CXS6106n.SparseObservationInverse
open Matrix CliqueTreeInverse SeparatorInverse
open CellObservationUniqueness PhysicalCellObservations StarGreenBlock
open ObservationSeparation
noncomputable section
universe u

/-- Recursive inverse reconstruction reads only allowed graph entries. -/
theorem reconstruct_congr_allowed {H : Type u} [fn : Fintype H] [dn : DecidableEq H]
    {R : H → H → Prop} (d : Decomposition H fn dn R)
    (G G' : Matrix H H ℝ) (h : ∀ i j, R i j → G i j = G' i j) :
    reconstruct d G = reconstruct d G' := by
  induction d with
  | clique R hc =>
    have hg : G = G' := by ext i j; exact h i j (hc i j)
    rw [hg]
  | @leaf a b s fa fb fs da db ds R hc hAB hBA rest ih =>
    have hleft : G.submatrix inclA inclA = G'.submatrix inclA inclA := by
      ext i j
      exact h _ _ (hc i j)
    have hsep : G.toBlocks₂₂ = G'.toBlocks₂₂ := by
      ext i j
      exact h _ _ (hc (Sum.inr i) (Sum.inr j))
    have hrest := ih (G.submatrix inclB inclB) (G'.submatrix inclB inclB)
      (fun i j hij => h _ _ hij)
    change embedA ((G.submatrix inclA inclA)⁻¹) +
      embedB (reconstruct rest (G.submatrix inclB inclB)) - embedS G.toBlocks₂₂⁻¹ = _
    rw [hleft,hrest,hsep]
    rfl
  | @relabel n m fn fm dn dm R e rest ih =>
    have he := ih (G.submatrix e e) (G'.submatrix e e) (fun i j hij => h _ _ hij)
    change (reconstruct rest (G.submatrix e e)).submatrix e.symm e.symm = _
    rw [he]
    rfl

/-- Two positive physical Green matrices with the same allowed-entry readings
and known rate-zero pattern have the same full Green matrix. -/
theorem positive_green_unique {H : Type*} [Fintype H] [DecidableEq H]
    {R : H → H → Prop} (d : Decomposition H inferInstance inferInstance R)
    (r r' : H → ℝ) (k k' : Matrix H H ℝ)
    (hr : ∀ i, 0 < r i) (hr' : ∀ i, 0 < r' i)
    (hk : ∀ i j, i ≠ j → 0 ≤ k i j) (hk' : ∀ i j, i ≠ j → 0 ≤ k' i j)
    (hz : ∀ i j, ¬R i j → k j i = 0) (hz' : ∀ i j, ¬R i j → k' j i = 0)
    (h : ∀ i j, R i j → PhysicalAffinity.green r k i j =
      PhysicalAffinity.green r' k' i j) :
    PhysicalAffinity.green r k = PhysicalAffinity.green r' k' := by
  have hc := reconstruct_congr_allowed d (PhysicalAffinity.green r k)
    (PhysicalAffinity.green r' k') h
  unfold PhysicalAffinity.green at hc
  rw [reconstruct_killedMatrix_star_eq_inverse d r k hr hk hz,
    reconstruct_killedMatrix_star_eq_inverse d r' k' hr' hk' hz'] at hc
  have hi := congrArg (fun M : Matrix H H ℝ => M⁻¹) hc
  have hU := PrincipalUnits.global _ (killedMatrix_star_principalUnits r k hr hk)
  have hU' := PrincipalUnits.global _ (killedMatrix_star_principalUnits r' k' hr' hk')
  cases hU.nonempty_invertible
  cases hU'.nonempty_invertible
  simpa only [Matrix.inv_inv_of_invertible,PhysicalAffinity.green] using hi

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

/-- End-to-end observation-to-sparse-inverse component. Each allowed hidden
entry has a pair of stars together in a supplied measured cell. All measured
raw readings and charts refer to the actual global positive model. No common
Green matrix, completion identity, or competitor chart is a premise. -/
theorem charted_observations_identify_green {C : Type*}
    (src dst : E → Fin (n + 1)) (f r f' r' : E → ℝ) (θ θ' : ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hf' : ∀ e, 0 < f' e) (hr' : ∀ e, 0 < r' e)
    (hθ : 0 < θ) (hθ' : 0 < θ') (star : RootStar src dst)
    (R : Fin n → Fin n → Prop) (d : Decomposition (Fin n) inferInstance inferInstance R)
    (hsupport : ∀ e i j, src e = i.succ → dst e = j.succ → R i j ∧ R j i)
    (cells : C → Fin 6 → E) (hc : ∀ c, Function.Injective (cells c))
    (vertices : C → Fin 4 → Fin (n + 1))
    (hsrc : ∀ c e, src (cells c e) = vertices c (CellFactorization.cellTail e))
    (hdst : ∀ c e, dst (cells c e) = vertices c (CellFactorization.cellHead e))
    (hbase : reading src dst f' r' θ' 0 = reading src dst f r θ 0)
    (hs : ∀ c i, ∀ δ ∈ ({1,2} : Finset ℝ),
      reading src dst f' r' θ' (SparseDeterminants.singletonIncrement (cells c i) δ) =
        reading src dst f r θ (SparseDeterminants.singletonIncrement (cells c i) δ))
    (hp : ∀ c i j, i ≠ j → ∀ δ ∈ ({1,2} : Finset ℝ),
      reading src dst f' r' θ' (SparseDeterminants.pairIncrement (cells c i) (cells c j) δ) =
        reading src dst f r θ (SparseDeterminants.pairIncrement (cells c i) (cells c j) δ))
    (hraw : ∀ c, NonflatTable (fun i j : Fin 6 => i ≠ j)
      (rawTable src dst f r θ (cells c)))
    (chartA : ∀ c, Chart ((physicalA src dst f r).submatrix (cells c) (cells c)))
    (chartB : ∀ c, Chart ((physicalB src dst f r).submatrix (cells c) (cells c)))
    (hcover : ∀ i j, R i j → ∃ c x y,
      cells c x = star.edge i ∧ cells c y = star.edge j) :
    PhysicalAffinity.green (CXS61.PositiveResponse.returns
      (CXS61.PhysicalResponse.rateGenerator src dst f r))
      (CXS61.PositiveResponse.hiddenRates (CXS61.PhysicalResponse.rateGenerator src dst f r)) =
    PhysicalAffinity.green (CXS61.PositiveResponse.returns
      (CXS61.PhysicalResponse.rateGenerator src dst f' r'))
      (CXS61.PositiveResponse.hiddenRates
        (CXS61.PhysicalResponse.rateGenerator src dst f' r')) := by
  have hsign := positive_actual_star_green src dst f r star hf hr
  have hsign' := positive_actual_star_green src dst f' r' star hf' hr'
  apply positive_green_unique d _ _ _ _ hsign.1 hsign'.1 hsign.2.1 hsign'.2.1
    (actual_hidden_rates_supported src dst f r R d.reflexive hsupport)
    (actual_hidden_rates_supported src dst f' r' R d.reflexive hsupport)
  intro i j hij
  obtain ⟨c,x,y,hx,hy⟩ := hcover i j hij
  have hcell := (PhysicalCellObservations.positive_raw_cell_observations_unique
    src dst f r f' r' θ θ' hf hr hf' hr' hθ hθ'
    (LocalGreenObservations.root_star_support src dst star) (cells c) (hc c)
    (vertices c) (hsrc c) (hdst c) hbase (hs c) (hp c) (hraw c) (chartA c) (chartB c)).2
  have hxy := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M x y) hcell
  have hg := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j)
    (actual_star_green src dst f r star)
  have hg' := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j)
    (actual_star_green src dst f' r' star)
  have hh : physicalB src dst f' r' (star.edge i) (star.edge j) =
      physicalB src dst f r (star.edge i) (star.edge j) := by
    simpa only [Matrix.submatrix_apply,hx,hy] using hxy
  exact hg.symm.trans (hh.symm.trans hg')

end
end CXS6106n.SparseObservationInverse
