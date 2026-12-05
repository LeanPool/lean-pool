/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109PhysicalReadout
public import LeanPool.WeightedClockIdentifiability.Headline.C109EnergyBranches

/-! Bind the all-length Appendix B.4 seed to the same physical generator
and normalized response used for the arbitrary exterior theorem. -/

@[expose] public section

open Matrix C109CycleReduction C109IsolatedIncidence C109IsolatedRates
open C109ControlledOrigin C109PhysicalReadout
open CXS61.PhysicalResponse CXS61.PositiveResponse CXS61.PhysicalRankOne
open CXS6106n.ActualRankOneOrigin CXS6106n.ConnectedEdgeResponse

namespace C109EnergyModel

/-- Identify the isolated core vertices with their standard finite coordinates. -/
abbrev vertexId (n : ℕ) : Vertex n ↪ Fin (n + 3) := Function.Embedding.refl _

/-- Forward rates in (B16)–(B18), indexed by the literal controlled channels. -/
noncomputable def forwardRates (n : ℕ) : Control n → ℝ
  | .inl i => ![injectA n, injectB n, chordForward n] i
  | .inr i => forward n i.val

/-- Literal reverse rates, including the two sensor-return coefficients. -/
noncomputable def reverseRates (n : ℕ) : Control n → ℝ
  | .inl i => ![returnA n, returnB n, 1] i
  | .inr _ => 1

theorem graph_connected (n : ℕ) : ConnectedToSensor (tail (vertexId n)) (head (vertexId n)) := by
  have hs (i : Vertex n) :
      Relation.ReflTransGen (EdgeAdjacent (tail (vertexId n)) (head (vertexId n))) i.succ 0 := by
    induction i using Fin.induction with
    | zero =>
      apply Relation.ReflTransGen.single
      exact ⟨Fin.succ_ne_zero _, a, Or.inr ⟨rfl,rfl⟩⟩
    | succ i ih =>
      apply Relation.ReflTransGen.head _ ih
      constructor
      · intro h
        have he := congrArg Fin.val h
        simp at he
      · exact ⟨path i, Or.inr ⟨rfl,rfl⟩⟩
  intro i
  refine Fin.cases ?_ hs i
  exact Relation.ReflTransGen.refl

/-- A connected positive physical model for every allowed cycle length. -/
noncomputable def seed (n : ℕ) : Model n (n + 3) (Control n) where
  src := tail (vertexId n)
  dst := head (vertexId n)
  layout := ⟨vertexId n, Function.Embedding.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩
  f := forwardRates n
  r := reverseRates n
  gain := 1
  hf := by
    intro e
    rcases e with e | e
    · fin_cases e
      · exact injectA_pos n
      · exact injectB_pos n
      · exact chordForward_pos n
    · exact forward_pos n e.val
  hr := by
    intro e
    rcases e with e | e
    · fin_cases e
      · exact returnA_pos n
      · exact returnB_pos n
      · exact zero_lt_one
    · exact zero_lt_one
  hg := zero_lt_one
  connected := graph_connected n

private noncomputable def L (n : ℕ) : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ :=
  rateGenerator (seed n).src (seed n).dst (seed n).f (seed n).r

private theorem insert_refl (n : ℕ) : insert (vertexId n) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [C109ControlledOrigin.insert, δ, Matrix.one_apply, h, eq_comm]

private theorem actual_incidence (n : ℕ) :
    hiddenRows (edgeIncidence (seed n).src (seed n).dst (K := ℝ)) = incidence n := by
  have hi := incidence_insert (seed n).layout
  change (hiddenRows (edgeIncidence (seed n).src (seed n).dst (K := ℝ))).submatrix id id =
    insert (vertexId n) * incidence n at hi
  simpa only [Matrix.submatrix_id_id, insert_refl, Matrix.one_mul] using hi

private theorem actual_rows (n : ℕ) :
    hiddenCols (edgeRateTranspose (seed n).src (seed n).dst (seed n).f (seed n).r) =
      rateRows n := by
  have hi := rows_insert (seed n).layout (seed n).f (seed n).r
  change (hiddenCols (edgeRateTranspose (seed n).src (seed n).dst (seed n).f (seed n).r)).submatrix
    id id = rateRows n * (insert (vertexId n))ᵀ at hi
  simpa only [Matrix.submatrix_id_id, insert_refl, transpose_one, Matrix.mul_one] using hi

private theorem actual_killed (n : ℕ) : killed (L n) = incidence n * rateRows n := by
  unfold L rateGenerator killed
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  exact congrArg₂ (· * ·) (actual_incidence n) (actual_rows n)

private theorem zero_ne_succ {N : ℕ} (i : Fin N) : (0 : Fin (N + 1)) ≠ i.succ :=
  (Fin.succ_ne_zero i).symm

private theorem actual_root_rate (n : ℕ) :
    rootRate (seed n).src (seed n).dst (seed n).f (seed n).r =
      fun e ↦ -(injectA n * δ a e + injectB n * δ b e) := by
  funext e
  rcases e with e | e
  · fin_cases e <;>
      simp [rootRate,edgeRateTranspose,seed,tail,head,forwardRates,reverseRates,δ,a,b]
  · simp [rootRate,edgeRateTranspose,seed,tail,head,forwardRates,reverseRates,δ,a,b,zero_ne_succ]

private theorem actual_injections (n : ℕ) :
    CXS61.PositiveResponse.injections (L n) = C109IsolatedStationary.injections n := by
  funext i
  change -(∑ e, hiddenRows (edgeIncidence (seed n).src (seed n).dst (K := ℝ)) i e *
    rootRate (seed n).src (seed n).dst (seed n).f (seed n).r e) = _
  rw [actual_incidence n, actual_root_rate n]
  simp [C109IsolatedStationary.injections,incidence,δ,a,b,Fintype.sum_sum_type,Fin.sum_univ_three]
  ring

private theorem solved_mass (n : ℕ) :
    (killed (L n))⁻¹ *ᵥ CXS61.PositiveResponse.injections (L n) =
      C109IsolatedStationary.hiddenMass n := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (C109IsolatedKernel.isolated_projection n).1
  rw [actual_killed, actual_injections, ← C109IsolatedStationary.stationary_solve,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

private theorem solved_time (n : ℕ) :
    returnTime (killed (L n)) = C109IsolatedStationary.backward n := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (C109IsolatedKernel.isolated_projection n).1
  have hq := C109IsolatedStationary.backward_solve n
  have h :
      ((C109IsolatedStationary.backward n ᵥ* (incidence n * rateRows n)) ᵥ*
        (incidence n * rateRows n)⁻¹) = C109IsolatedStationary.backward n := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
  rw [hq] at h
  rw [actual_killed]
  funext i
  have hv := congrFun h i
  change (∑ j, 1 * ((incidence n * rateRows n)⁻¹) j i) =
    C109IsolatedStationary.backward n i at hv
  simpa only [returnTime, one_mul] using hv

theorem seed_B (n : ℕ) : B (seed n) = C109IsolatedEnergyPattern.transfer n := by
  rw [B,numerator_eq (seed n).layout]
  change rateRows n * ((killed (L n))⁻¹).submatrix id id * incidence n = _
  rw [Matrix.submatrix_id_id,actual_killed]
  rfl

theorem seed_h (n : ℕ) : h (seed n) = C109IsolatedStationary.edgePotential n := by
  unfold h physicalPotential
  change returnTime (killed (L n)) ᵥ*
    hiddenRows (edgeIncidence (seed n).src (seed n).dst (K := ℝ)) = _
  rw [solved_time,actual_incidence,C109IsolatedStationary.potential_incidence]

theorem seed_j (n : ℕ) : j (seed n) = C109IsolatedEnergyPattern.current n := by
  unfold j physicalCurrent
  change -(normalizer (killed (L n)) (CXS61.PositiveResponse.injections (L n)))⁻¹ •
    (rootRate (seed n).src (seed n).dst (seed n).f (seed n).r +
     (hiddenCols (edgeRateTranspose (seed n).src (seed n).dst (seed n).f (seed n).r) *
      (killed (L n))⁻¹) *ᵥ CXS61.PositiveResponse.injections (L n)) = _
  rw [actual_rows,← Matrix.mulVec_mulVec,solved_mass,actual_root_rate]
  unfold normalizer injectionSolve
  rw [solved_mass]
  funext e
  change -(C109IsolatedEnergyPattern.totalMass n)⁻¹ *
    (-(injectA n * δ a e + injectB n * δ b e) +
      (rateRows n *ᵥ C109IsolatedStationary.hiddenMass n) e) = _
  unfold C109IsolatedEnergyPattern.current C109IsolatedStationary.rawCurrent
  rw [div_eq_mul_inv]
  ring

/-- Every literal seed control has a nonzero physical current and potential product. -/
theorem seed_signal (n : ℕ) (i : Control n) :
    CXS61.SharedRankOneCycles.signal (j (seed n)) (h (seed n)) i ≠ 0 := by
  rw [seed_j,seed_h]
  exact mul_ne_zero (C109IsolatedEnergyPattern.current_ne_zero n i)
    (C109IsolatedEnergyPattern.potential_ne_zero n i)

/-- The full physical normalization of the literal model is exactly the
already verified all-length energy pattern. -/
theorem seed_Z (n : ℕ) : Z (seed n) = C109IsolatedEnergyPattern.normalized n := by
  unfold Z C109IsolatedEnergyPattern.normalized
  rw [seed_B,seed_h,seed_j]

end C109EnergyModel

end
