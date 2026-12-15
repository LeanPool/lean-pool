/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109SubdivisionCoordinates

/-! The reindexed killed block of the actual subdivided path is the
transient Schur block, with both native labels and weights accounted for. -/

@[expose] public section

open Matrix C109CycleReduction C109ControlledOrigin C109IsolatedIncidence
open C109SubdivisionGraph C109SubdivisionCoordinates C109SubdivisionMatrix
open CXS61.PhysicalResponse CXS61.PositiveResponse
open CXS6106n.ActualRankOneOrigin

namespace C109SubdivisionBlock

noncomputable section

variable {n : ℕ}

/-- The literal source-model generator, for arbitrary isolated cycle rates. -/
def generator (n : ℕ) (f r : Control n → ℝ) : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ :=
  rateGenerator (coreTail n) (coreHead n) f r

/-- Remove precisely the old marked row/column rate contribution. -/
def static (i : Path n) (f r : Control n → ℝ) : Matrix (Vertex n) (Vertex n) ℝ :=
  Matrix.of fun u v ↦ ∑ e ∈ Finset.univ.erase (path i), U n u e * D n f r e v

/-- The carried marked edge is locally reversed when the original control
stays on the left. Flipping both factors preserves the generator. -/
def marked (left : Bool) (i : Path n) (f r : Control n → ℝ) :
    C109MarkedChart.Marked (Vertex n) (Control n) where
  S₀ := static i f r
  u := endpointU left i
  v := endpointV left i
  a := localA left i f r
  b := localB left i f r
  inj := injections (generator n f r)
  U := fun v e ↦ sign left i e * U n v e
  D := fun e v ↦ sign left i e * D n f r e v
  root := fun e ↦ sign left i e * rootRate (coreTail n) (coreHead n) f r e
  marked := path i

theorem killed_prod (n : ℕ) (f r : Control n → ℝ) :
    killed (generator n f r) = U n * D n f r := by
  unfold generator rateGenerator killed U D hiddenRows hiddenCols
  exact Matrix.submatrix_mul _ _ Fin.succ id Fin.succ Function.bijective_id

theorem old_incidence (left : Bool) (i : Path n) (f r : Control n → ℝ) (v : Vertex n) :
    (marked left i f r).U v (path i) = δ (endpointV left i) v - δ (endpointU left i) v := by
  cases left <;>
    simp [marked,sign,U,hiddenRows,Matrix.submatrix_apply,edgeIncidence,
      coreTail,coreHead,tail,head,endpointU,endpointV,δ,eq_comm]

theorem old_rates (left : Bool) (i : Path n) (f r : Control n → ℝ) (v : Vertex n) :
    (marked left i f r).D (path i) v =
      -localA left i f r * δ (endpointU left i) v + localB left i f r * δ (endpointV left i) v := by
  cases left <;>
    simp [marked,sign,D,hiddenCols,Matrix.submatrix_apply,edgeRateTranspose,
      coreTail,coreHead,tail,head,localA,localB,endpointU,endpointV,δ,eq_comm]
  split_ifs <;> ring

theorem sign_sq (left : Bool) (i : Path n) (e : Control n) :
    sign left i e * sign left i e = 1 := by
  unfold sign
  split_ifs <;> norm_num

/-- Zero scale of the regularized retained block is the genuine old killed matrix. -/
theorem old_killed (left : Bool) (i : Path n) (f r : Control n → ℝ) :
    C109MarkedChart.S (marked left i f r) = killed (generator n f r) := by
  rw [killed_prod]
  ext u v
  change static i f r u v +
    (δ (endpointU left i) u - δ (endpointV left i) u) *
      (localA left i f r * δ (endpointU left i) v -
        localB left i f r * δ (endpointV left i) v) / (1 + 0 * localA left i f r) =
    ∑ e, U n u e * D n f r e v
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (path i))]
  simp only [zero_mul,add_zero,div_one,static,Matrix.of_apply]
  congr 1
  have hs : (marked left i f r).U u (path i) * (marked left i f r).D (path i) v =
      U n u (path i) * D n f r (path i) v := by
    change (sign left i (path i) * U n u (path i)) *
      (sign left i (path i) * D n f r (path i) v) = _
    calc
      _ = (sign left i (path i) * sign left i (path i)) *
          (U n u (path i) * D n f r (path i) v) := by ring
      _ = _ := by rw [sign_sq,one_mul]
  rw [old_incidence,old_rates] at hs
  rw [← hs]
  ring

/-- Every reindexed entry is the inert contribution of the old unmarked
edges plus the two exact split edge contributions. -/
theorem split_product (left : Bool) (i : Path n) (f r : Control n → ℝ) (ε : ℝ)
    (u v : Vertex n ⊕ Unit) :
    let M := marked left i f r
    let C := C109MarkedChart.newIncidence M
    let V := C109MarkedChart.newRates M ε
    let sU := Sum.elim (fun w ↦ -δ M.u w) (fun _ ↦ 1)
    let sD := Sum.elim (fun w ↦ -δ M.u w / ε) (fun _ ↦ ε⁻¹ ^ 2)
    (killed (generator (n + 1) (forward left i f ε) (reverse left i r ε)))
          (hidden i u) (hidden i v) =
      (fromBlocks M.S₀ (0 : Matrix (Vertex n) Unit ℝ) 0 0) u v +
        C u M.marked * V M.marked v + sU u * sD v := by
  dsimp only
  let M := marked left i f r
  let D' := D (n + 1) (forward left i f ε) (reverse left i r ε)
  let Ψ := fun e ↦ U (n + 1) (hidden i u) e * D' e (hidden i v)
  rw [killed_prod]
  change (∑ e, Ψ e) = _
  rw [← (edges left i).sum_comp Ψ, Fintype.sum_sum_type]
  simp only [edges_old,Fintype.sum_unique,show (default : Unit) = () from rfl,edges_new]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (path i))]
  have hstatic :
      (∑ e ∈ Finset.univ.erase (path i), Ψ (edgeMap left i e)) =
        (fromBlocks M.S₀ (0 : Matrix (Vertex n) Unit ℝ) 0 0) u v := by
    have hj (e : Control n) (he : e ∈ Finset.univ.erase (path i)) :
        Ψ (edgeMap left i e) =
          Sum.elim (fun w ↦ U n w e) (fun _ ↦ 0) u *
            Sum.elim (D n f r e) (fun _ ↦ 0) v := by
      have hne := (Finset.mem_erase.mp he).1
      unfold Ψ D'
      rw [incidence_unchanged left i e hne, rates_unchanged left i e hne]
    simp only [Finset.sum_congr rfl hj]
    rcases u with u | u <;> rcases v with v | v <;>
      simp [M,marked,static]
  rw [hstatic]
  let σ : ℝ := if left then -1 else 1
  have hp (X Y : ℝ) : X * Y = (σ * X) * (σ * Y) := by
    cases left <;> simp [σ]
  have hu := incidence_split left i u
  have hv := rates_split left i f r ε v
  congr 1
  · congr 1
    unfold Ψ
    rw [hp,hu.1,hv.1]
    apply congrArg₂ (· * ·)
    · change _ = C109MarkedChart.newIncidence M u M.marked
      cases u with
      | inl k =>
        change δ (endpointV left i) k = C109MarkedChart.col M M.marked k
        simp [C109MarkedChart.col,M,marked]
      | inr k => simp [C109MarkedChart.newIncidence,C109MarkedChart.source]
    · change _ = C109MarkedChart.newRates M ε M.marked v
      simp only [C109MarkedChart.newRates,eq_self,ite_true]
      rfl
  · unfold Ψ
    rw [hp,hu.2,hv.2]
    rfl

/-- The exact physical killed matrix has both unmarked and marked contributions
in the block form used in the continuous extension. -/
theorem new_killed (left : Bool) (i : Path n) (f r : Control n → ℝ) (ε : ℝ) :
    let M := marked left i f r
    (killed (generator (n + 1) (forward left i f ε) (reverse left i r ε))).submatrix
      (hidden i) (hidden i) = subdivided M.S₀ M.u M.v ε M.a M.b := by
  dsimp only
  ext u v
  rw [Matrix.submatrix_apply, split_product]
  rcases u with u | u <;> rcases v with v | v <;>
    simp [subdivided,retained,sends,receives,transient,C109MarkedChart.newIncidence,
      C109MarkedChart.newRates,C109MarkedChart.col,C109MarkedChart.source,marked,div_eq_mul_inv] <;>
    ring

end

end C109SubdivisionBlock

end
