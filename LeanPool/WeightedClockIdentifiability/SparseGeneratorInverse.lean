/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.SparseObservationInverse
public import LeanPool.WeightedClockIdentifiability.ActualStarTransfer
public import LeanPool.WeightedClockIdentifiability.ActualHiddenTransfer
public import LeanPool.WeightedClockIdentifiability.NormalizedInverse
public import LeanPool.WeightedClockIdentifiability.PhysicalCellObservations

/-! Full normalized actual generator/dilution uniqueness from actual sparse
raw observations. Only the reference model is charted and driven. Topology
and experimental coverage are explicit certificates, not matrix identities. -/

@[expose] public section

namespace CXS6106n.SparseGeneratorInverse
open Matrix StarGreenBlock ActualStarTransfer ActualHiddenTransfer
open CellObservationUniqueness PhysicalCellObservations ObservationSeparation
open CXS61 PhysicalResponse PositiveResponse PhysicalInjection
open scoped BigOperators
noncomputable section
variable {n : ℕ} {E F C ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι]

/-- The diagonal and ordered hidden graph edges read by sparse completion. -/
def GraphEntries (G : SimpleGraph (Fin n)) (i j : Fin n) : Prop := i = j ∨ G.Adj i j

omit [DecidableEq E] in
/-- Actual graph coverage and positive directional rates imply positivity of
all extracted hidden transition rates on the known graph. -/
theorem positive_hidden_rates_of_cover (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hidden : HiddenEdges src dst F) (G : SimpleGraph (Fin n))
    (hcover : IsOrientedEdgeCover G hidden.tail hidden.head) :
    ∀ i j, G.Adj i j → 0 < hiddenRates (rateGenerator src dst f r) i j := by
  classical
  intro i j hij
  change 0 < -(rateGenerator src dst f r) j.succ i.succ
  apply neg_pos.mpr
  apply rateGenerator_offdiag_neg_of_edge src dst f r hf hr j.succ i.succ
  · intro h
    exact G.ne_of_adj hij (Fin.succ_inj.mp h).symm
  · obtain ⟨e,he⟩ := (hcover.2 i j hij).exists
    refine ⟨hidden.edge e, ?_⟩
    rcases he with ⟨ht,hh⟩ | ⟨ht,hh⟩
    · exact Or.inl ⟨(hidden.src_hidden e).trans (congrArg Fin.succ ht),
        (hidden.dst_hidden e).trans (congrArg Fin.succ hh)⟩
    · exact Or.inr ⟨(hidden.src_hidden e).trans (congrArg Fin.succ ht),
        (hidden.dst_hidden e).trans (congrArg Fin.succ hh)⟩

omit [DecidableEq E] in
/-- The absence of actual hidden edges outside the graph derives extracted
missing-edge rate zeros, in the source-row directional convention. -/
theorem extracted_hidden_missing_zero (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (G : SimpleGraph (Fin n))
    (hsupport : ∀ e i j, src e = i.succ → dst e = j.succ → G.Adj i j) :
    ∀ i j, i ≠ j → ¬G.Adj i j → hiddenRates (rateGenerator src dst f r) i j = 0 := by
  have hz := actual_hidden_rates_supported src dst f r (GraphEntries G)
    (fun i => Or.inl rfl) (fun e i j hs hd =>
      ⟨Or.inr (hsupport e i j hs hd),Or.inr (G.adj_symm (hsupport e i j hs hd))⟩)
  intro i j hij hnot
  apply hz j i
  rintro (h | h)
  · exact hij h.symm
  · exact hnot (G.adj_symm h)

omit [DecidableEq E] in
/-- Actual baseline reading in the extracted physical stationary coordinates. -/
theorem baseline_physical_coordinates (src dst : E → Fin (n + 1))
    (f r : E → ℝ) (θ : ℝ) :
    reading src dst f r θ 0 = θ * PhysicalStationarity.stationaryLaw
      (returns (rateGenerator src dst f r)) (hiddenRates (rateGenerator src dst f r))
      (injections (rateGenerator src dst f r)) (Sum.inl ()) := by
  rw [baseline_reading]
  rfl

omit [DecidableEq E] in
/-- Actual global root-star transfer-difference entry in physical coordinates. -/
theorem actual_delta_star_entry (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) (i j : Fin n) :
    (physicalA src dst f r - physicalB src dst f r) (star.edge i) (star.edge j) =
      PhysicalClocks.delta (returns (rateGenerator src dst f r))
        (injections (rateGenerator src dst f r)) (hiddenRates (rateGenerator src dst f r)) i j := by
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j)
    (actual_star_delta src dst f r star)

omit [Fintype E] [DecidableEq E] in
/-- Equality of chart-reconstructed cells transfers an actual covered entry
of the global A-B difference. -/
theorem covered_delta_entry {A B A' B' : Matrix E E ℝ} {cell : Fin 6 → E}
    (hA : A'.submatrix cell cell = A.submatrix cell cell)
    (hB : B'.submatrix cell cell = B.submatrix cell cell)
    (e f : E) (x y : Fin 6) (hx : cell x = e) (hy : cell y = f) :
    (A-B) e f = (A'-B') e f := by
  have ha := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M x y) hA
  have hb := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M x y) hB
  simp only [Matrix.submatrix_apply,hx,hy] at ha hb
  change A e f - B e f = A' e f - B' e f
  rw [ha,hb]

/-- MAIN NORMALIZED ACTUAL RAW-OBSERVATION UNIQUENESS. Against every positive
competitor in the same clock normalization, actual sparse charted raw readings
identify the complete actual rate generator and independent positive dilution.
All common Green and partial physical transfer equalities are derived. -/
theorem charted_raw_observations_identify_normalized_generator
    (src dst : E → Fin (n + 1)) (f r f' r' : E → ℝ) (θ θ' : ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hf' : ∀ e, 0 < f' e) (hr' : ∀ e, 0 < r' e)
    (hθ : 0 < θ) (hθ' : 0 < θ')
    (star : RootStar src dst) (hsimple : EndpointSimple src dst)
    (hidden : HiddenEdges src dst F) (G : SimpleGraph (Fin n))
    (hcover : IsOrientedEdgeCover G hidden.tail hidden.head)
    (hconn : ∀ i j, G.Reachable i j)
    (hsupport : ∀ e i j, src e = i.succ → dst e = j.succ → G.Adj i j)
    (d : CliqueTreeInverse.Decomposition (Fin n) inferInstance inferInstance (GraphEntries G))
    (clockRoot : Fin n)
    (hn : returns (rateGenerator src dst f r) clockRoot = 1)
    (hn' : returns (rateGenerator src dst f' r') clockRoot = 1)
    (v : ι → Fin n) (σ : Equiv.Perm ι)
    (hcycle : ∀ i, G.Adj (v i) (v (σ i)))
    (hdrive : (∏ i, hiddenRates (rateGenerator src dst f r) (v i) (v (σ i)) /
      hiddenRates (rateGenerator src dst f r) (v (σ i)) (v i)) ≠ 1)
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
    (hstars : ∀ i j, GraphEntries G i j → ∃ c x y,
      cells c x = star.edge i ∧ cells c y = star.edge j)
    (hdiag : ∀ i, (physicalA src dst f r - physicalB src dst f r)
      (star.edge i) (star.edge i) ≠ 0)
    (anchor : F → Fin n)
    (hrows : ∀ e, ∃ c x y, cells c x = hidden.edge e ∧ cells c y = star.edge (anchor e)) :
    rateGenerator src dst f' r' = rateGenerator src dst f r ∧ θ' = θ := by
  have hL := rateGenerator_positive_sensor src dst f r hf hr
    (LocalGreenObservations.root_star_support src dst star)
  have hL' := rateGenerator_positive_sensor src dst f' r' hf' hr'
    (LocalGreenObservations.root_star_support src dst star)
  obtain ⟨hret,hinj,hq⟩ := extracted_rate_signs _ hL
  obtain ⟨hret',hinj',hq'⟩ := extracted_rate_signs _ hL'
  have hsupportR : ∀ e i j, src e = i.succ → dst e = j.succ →
      GraphEntries G i j ∧ GraphEntries G j i := by
    intro e i j he1 he2
    exact ⟨Or.inr (hsupport e i j he1 he2),
      Or.inr (G.adj_symm (hsupport e i j he1 he2))⟩
  have hGreen := SparseObservationInverse.charted_observations_identify_green
    src dst f r f' r' θ θ' hf hr hf' hr' hθ hθ' star (GraphEntries G) d hsupportR
    cells hc vertices hsrc hdst hbase hs hp hraw chartA chartB hstars
  have hcells : ∀ c,
      (physicalA src dst f' r').submatrix (cells c) (cells c) =
        (physicalA src dst f r).submatrix (cells c) (cells c) ∧
      (physicalB src dst f' r').submatrix (cells c) (cells c) =
        (physicalB src dst f r).submatrix (cells c) (cells c) := by
    intro c
    exact positive_raw_cell_observations_unique src dst f r f' r' θ θ'
      hf hr hf' hr' hθ hθ' (LocalGreenObservations.root_star_support src dst star)
      (cells c) (hc c) (vertices c) (hsrc c) (hdst c) hbase (hs c) (hp c)
      (hraw c) (chartA c) (chartB c)
  have hdelta : ∀ i j, GraphEntries G i j →
      PhysicalClocks.delta (returns (rateGenerator src dst f r))
        (injections (rateGenerator src dst f r)) (hiddenRates (rateGenerator src dst f r)) i j =
      PhysicalClocks.delta (returns (rateGenerator src dst f' r'))
        (injections (rateGenerator src dst f' r'))
        (hiddenRates (rateGenerator src dst f' r')) i j := by
    intro i j hij
    obtain ⟨c,x,y,hx,hy⟩ := hstars i j hij
    have ha := covered_delta_entry (hcells c).1 (hcells c).2
      (star.edge i) (star.edge j) x y hx hy
    exact (actual_delta_star_entry src dst f r star i j).symm.trans
      (ha.trans (actual_delta_star_entry src dst f' r' star i j))
  have hnonzero : ∀ i, PhysicalClocks.delta (returns (rateGenerator src dst f r))
      (injections (rateGenerator src dst f r))
      (hiddenRates (rateGenerator src dst f r)) i i ≠ 0 := by
    intro i hz
    exact hdiag i ((actual_delta_star_entry src dst f r star i i).trans hz)
  have hsignal : ∀ e,
      hiddenSignal
        (PrincipalInverse.killedMatrix (returns (rateGenerator src dst f r))
          (hiddenRates (rateGenerator src dst f r)))
        (injections (rateGenerator src dst f r)) (returns (rateGenerator src dst f r))
        hidden.tail hidden.head (fun i j => hiddenRates (rateGenerator src dst f r) i j)
        (hiddenIncidence hidden.tail hidden.head) (anchor e) e =
      hiddenSignal
        (PrincipalInverse.killedMatrix (returns (rateGenerator src dst f' r'))
          (hiddenRates (rateGenerator src dst f' r')))
        (injections (rateGenerator src dst f' r')) (returns (rateGenerator src dst f' r'))
        hidden.tail hidden.head (fun i j => hiddenRates (rateGenerator src dst f' r') i j)
        (hiddenIncidence hidden.tail hidden.head) (anchor e) e := by
    intro e
    obtain ⟨c,x,y,hx,hy⟩ := hrows e
    have he := covered_delta_entry (hcells c).1 (hcells c).2
      (hidden.edge e) (star.edge (anchor e)) x y hx hy
    exact (actual_row_anchored_hidden_signal src dst f r star hsimple hidden anchor e).symm.trans
      (he.trans (actual_row_anchored_hidden_signal src dst f' r' star hsimple hidden anchor e))
  have hb : θ * PhysicalStationarity.stationaryLaw
      (returns (rateGenerator src dst f r)) (hiddenRates (rateGenerator src dst f r))
      (injections (rateGenerator src dst f r)) (Sum.inl ()) =
      θ' * PhysicalStationarity.stationaryLaw
      (returns (rateGenerator src dst f' r')) (hiddenRates (rateGenerator src dst f' r'))
      (injections (rateGenerator src dst f' r')) (Sum.inl ()) := by
    rw [← baseline_physical_coordinates,← baseline_physical_coordinates]
    exact hbase.symm
  obtain ⟨_,_,_,hgen,hθeq⟩ := NormalizedInverse.partial_transfers_identify_normalized_physical_model
    G clockRoot hconn hidden.tail hidden.head hcover v σ hcycle
    (returns (rateGenerator src dst f r)) (returns (rateGenerator src dst f' r'))
    (injections (rateGenerator src dst f r)) (injections (rateGenerator src dst f' r'))
    (hiddenRates (rateGenerator src dst f r)) (hiddenRates (rateGenerator src dst f' r'))
    hret hret' hinj hinj'
    (positive_hidden_rates_of_cover src dst f r hf hr hidden G hcover)
    (positive_hidden_rates_of_cover src dst f' r' hf' hr' hidden G hcover)
    (extracted_hidden_missing_zero src dst f r G hsupport)
    (extracted_hidden_missing_zero src dst f' r' G hsupport)
    hdrive hGreen hn hn' hnonzero
    (fun i => hdelta i i (Or.inl rfl)) (fun i j hij => hdelta i j (Or.inr hij))
    anchor hsignal θ θ' hb
  have hg : (rateGenerator src dst f' r').submatrix rootEquiv rootEquiv =
      (rateGenerator src dst f r).submatrix rootEquiv rootEquiv :=
    (generator_coordinates _ (rateGenerator_column_sum src dst f' r')).trans
      (hgen.trans (generator_coordinates _ (rateGenerator_column_sum src dst f r)).symm)
  refine ⟨?_,hθeq⟩
  ext i j
  have hh := congrArg (fun M : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ =>
    M (rootEquiv.symm i) (rootEquiv.symm j)) hg
  simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using hh

end
end CXS6106n.SparseGeneratorInverse
