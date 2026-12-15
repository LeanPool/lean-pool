/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PartialStationarity
public import LeanPool.WeightedClockIdentifiability.CellObservationUniqueness

/-! Actual determinant responses on arbitrary finite connected bidirectional
edge networks. Connectivity is given by ordinary incidence-edge paths to the
sensor; no universal root star or stationary response formula is assumed. -/

@[expose] public section

namespace CXS6106n.ConnectedEdgeResponse
open Matrix CXS61.PhysicalResponse CXS61.PositiveResponse CXS61.PartialStationarity
open CellObservationUniqueness MatrixObservations SparseDeterminants
open scoped BigOperators
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Adjacency witnessed by a graph edge in one of its two orientations. -/
def EdgeAdjacent (src dst : E → Fin (n + 1)) (i j : Fin (n + 1)) : Prop :=
  i ≠ j ∧ ∃ e, (src e = i ∧ dst e = j) ∨ (src e = j ∧ dst e = i)
/-- Every vertex can reach the sensor at index zero along unoriented graph edges. -/
def ConnectedToSensor (src dst : E → Fin (n + 1)) : Prop :=
  ∀ i, Relation.ReflTransGen (EdgeAdjacent src dst) i 0

omit [DecidableEq E] in
theorem positive_paths (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hc : ConnectedToSensor src dst) :
    ∀ i : Fin n, Relation.ReflTransGen
      (fun i j => rateGenerator src dst f r j i < 0) i.succ 0 := by
  classical
  intro i
  apply Relation.ReflTransGen.mono (r := EdgeAdjacent src dst) ?_ i.succ 0 (hc i.succ)
  intro a b hab
  exact rateGenerator_offdiag_neg_of_edge src dst f r hf hr b a hab.1.symm hab.2

omit [DecidableEq E] in
theorem physical_prerequisites (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hc : ConnectedToSensor src dst) :
    (normalized (rateGenerator src dst f r)).det ≠ 0 ∧
    (killed (rateGenerator src dst f r)).det ≠ 0 ∧
    IsNormalizedStationary (rateGenerator src dst f r) (law (rateGenerator src dst f r)) ∧
    0 < law (rateGenerator src dst f r) 0 := by
  classical
  have hcol := rateGenerator_column_sum src dst f r
  have hoff := rateGenerator_offdiag_nonpos src dst f r
    (fun e => le_of_lt (hf e)) (fun e => le_of_lt (hr e))
  have hp := positive_paths src dst f r hf hr hc
  have hd := connected_determinants _ hcol hoff hp
  have hs := law_stationary_unique _ hcol hoff hp
  exact ⟨hd.1,hd.2.1,hs.1,hs.2.1⟩

omit [DecidableEq E] in
theorem selected_green_unit (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hc : ConnectedToSensor src dst) (w : Fin 3 → Fin n)
    (hw : Function.Injective w) :
    IsUnit (((killed (rateGenerator src dst f r))⁻¹).submatrix w w) := by
  classical
  let L := rateGenerator src dst f r
  have hcol := rateGenerator_column_sum src dst f r
  have hoff := rateGenerator_offdiag_nonpos src dst f r
    (fun e => le_of_lt (hf e)) (fun e => le_of_lt (hr e))
  have hs : ∀ i j : Fin n, i ≠ j → killed L i j ≤ 0 := by
    intro i j hij
    exact hoff i.succ j.succ (fun he => hij (Fin.succ_inj.mp he))
  have hsc : ∀ j : Fin n, 0 ≤ ∑ i : Fin n, killed L i j := by
    intro j
    have hh := hcol j.succ
    rw [Fin.sum_univ_succ] at hh
    have hn := hoff 0 j.succ (Fin.succ_ne_zero j).symm
    change 0 ≤ ∑ i : Fin n, L i.succ j.succ
    linarith
  exact CXS61.PartialGreen.inverse_selected_isUnit (killed L) hs hsc
    (CXS61.PartialGreen.killed_reachesStrict L hcol (positive_paths src dst f r hf hr hc)) w hw

/-- The scalar observation produced by the model for the given intervention. -/
noncomputable def reading (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (θ : ℝ) (c : E → ℝ) : ℝ :=
  θ * law (rateGenerator src dst (fun e => (1+c e)*f e) (fun e => (1+c e)*r e)) 0

omit [DecidableEq E] in
lemma baseline_reading (src dst : E → Fin (n + 1)) (f r : E → ℝ) (θ : ℝ) :
    reading src dst f r θ 0 = θ * law (rateGenerator src dst f r) 0 := by
  simp [reading]

theorem reading_response (src dst : E → Fin (n + 1)) (f r c : E → ℝ) (θ : ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (hb : ∀ e, 0 < 1 + c e)
    (hθ : 0 < θ) (hc : ConnectedToSensor src dst) :
    reading src dst f r θ c / reading src dst f r θ 0 =
      response (physicalA src dst f r) (physicalB src dst f r) c := by
  have hbase := physical_prerequisites src dst f r hf hr hc
  have hnow := physical_prerequisites src dst (fun e => (1+c e)*f e)
    (fun e => (1+c e)*r e) (fun e => mul_pos (hb e) (hf e))
    (fun e => mul_pos (hb e) (hr e)) hc
  have hd := edge_rate_response_determinants src dst f r (fun e => 1+c e)
    (law (rateGenerator src dst f r))
    (law (rateGenerator src dst (fun e => (1+c e)*f e) (fun e => (1+c e)*r e))) θ
    hbase.2.2.1 hnow.2.2.1 hbase.1 hnow.1 hbase.2.1 (ne_of_gt hθ)
  convert hd using 1 <;> simp [reading, response, physicalA, physicalB, rateGenerator]

theorem positive_denominator (src dst : E → Fin (n + 1)) (f r c : E → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (hb : ∀ e, 0 < 1 + c e)
    (hc : ConnectedToSensor src dst) :
    (1 + diagonal c * physicalA src dst f r).det ≠ 0 := by
  have hbase := (physical_prerequisites src dst f r hf hr hc).1
  have hnow := (physical_prerequisites src dst (fun e => (1+c e)*f e)
    (fun e => (1+c e)*r e) (fun e => mul_pos (hb e) (hf e))
    (fun e => mul_pos (hb e) (hr e)) hc).1
  have hupdate : (normalized (rateGenerator src dst
      (fun e => (1+c e)*f e) (fun e => (1+c e)*r e))).det =
      (normalized (rateGenerator src dst f r)).det *
        (1 + diagonal c * physicalA src dst f r).det := by
    rw [← symmetric_rate_barrier, generatorAt_update, normalized_update]
    simp only [add_sub_cancel_left]
    exact det_barrier_update _ _ _ _ hbase
  intro hz
  apply hnow
  rw [hupdate,hz,mul_zero]

theorem raw_agreement_response
    {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (src dst : E → Fin (n + 1)) (f r c : E → ℝ) (θ : ℝ)
    (src' dst' : E' → Fin (n' + 1)) (f' r' c' : E' → ℝ) (θ' : ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hf' : ∀ e, 0 < f' e) (hr' : ∀ e, 0 < r' e)
    (hb : ∀ e, 0 < 1 + c e) (hb' : ∀ e, 0 < 1 + c' e)
    (hθ : 0 < θ) (hθ' : 0 < θ')
    (hc : ConnectedToSensor src dst) (hc' : ConnectedToSensor src' dst')
    (hbase : reading src' dst' f' r' θ' 0 = reading src dst f r θ 0)
    (hobs : reading src' dst' f' r' θ' c' = reading src dst f r θ c) :
    response (physicalA src' dst' f' r') (physicalB src' dst' f' r') c' =
      response (physicalA src dst f r) (physicalB src dst f r) c := by
  rw [← reading_response src dst f r c θ hf hr hb hθ hc,
    ← reading_response src' dst' f' r' c' θ' hf' hr' hb' hθ' hc', hbase,hobs]

end
end CXS6106n.ConnectedEdgeResponse
