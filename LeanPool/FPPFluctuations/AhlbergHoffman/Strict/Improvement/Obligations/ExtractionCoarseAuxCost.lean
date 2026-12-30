/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxStage
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxGeom
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RetainedCost
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RetainedCostAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.JointCutBound
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoundaryCuts

/-!
# Helpers for `extraction_coarse`: the count of bad pieces and the retained cost

`retainedCost` with `jointCutBound`, `pieceExcessLower` (as `PieceLowerProp`), the cell walk through
the
cuts and marks, the marked-cell count and the cut-excess tail on that walk.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The cuts of the coarse structure are strictly increasing and lie on the walk. -/
theorem c_facts {K Hw : ℕ} {z : ℤ × ℤ} {γ : grid.Walk 0 z} {m' : ℕ} {t c ea : ℕ → ℕ}
    (d : CoarseGeom g n K Hw γ m' t c ea) :
    (∀ i, i < m' → c i < c (i + 1)) ∧ (∀ i, i ≤ m' → c i < γ.support.length) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h1 := (d.cut_arc i (by omega)).2.1
    have h2 := d.after i hi
    have h3 := (d.cut_arc (i + 1) (by omega)).1
    omega
  · have h1 := (d.cut_arc i hi).2.1
    have h2 := mark_lt_support (K := K) γ (d.exit i hi)
    omega

/-- The joint cut bound (the proof of `jointCutBound`, which does not use its probabilistic
hypotheses).
-/
theorem joint_cut_bound_aux (π : RoadPair P g n) (ap : AccessParams) (hap : 0 < ap.aₙ) (b : ℤ × ℤ)
    (face : Face) (x : World π.U (Bool × ℤ)) (u u' : ℝ)
    (hu : u ∈ occurrenceWindow π ap.H b (selectedWall π ap b face x) x)
    (hu' : u' ∈ occurrenceWindow π ap.H b (selectedWall π ap b face x) x) :
    ENNReal.ofReal |gaugeAt π (gridRoad g n 0 (selectedWall π ap b face x)) x u +
        signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (selectedWall π ap b face x)) x) u u'| ≤
      ENNReal.ofReal ap.aₙ * cutExcess π ap b x := by
  have hcut : cutControl π ap.S ap.rObs ap.K ap.H ap.aₙ b (selectedWall π ap b face x) x ≤
      cutExcess π ap b x := by
    rw [cutExcess_eq_iSup_selected]
    exact le_iSup (fun face' => cutControl π ap.S ap.rObs ap.K ap.H ap.aₙ b
      (selectedWall π ap b face' x) x) face
  have hg : ENNReal.ofReal |gaugeAt π (gridRoad g n 0 (selectedWall π ap b face x)) x u| ≤
      ⨆ u ∈ occurrenceWindow π ap.H b (selectedWall π ap b face x) x,
        ENNReal.ofReal |gaugeAt π (gridRoad g n 0 (selectedWall π ap b face x)) x u| :=
    le_iSup₂ (f := fun u (_ : u ∈ occurrenceWindow π ap.H b (selectedWall π ap b face x) x) =>
      ENNReal.ofReal |gaugeAt π (gridRoad g n 0 (selectedWall π ap b face x)) x u|) u hu
  have hs : ENNReal.ofReal
        |signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (selectedWall π ap b face x)) x) u u'| ≤
      ⨆ u ∈ occurrenceWindow π ap.H b (selectedWall π ap b face x) x,
        ⨆ u' ∈ occurrenceWindow π ap.H b (selectedWall π ap b face x) x,
          ENNReal.ofReal |signedExcess f.h n x.1
            (copyWalk π (gridRoad g n 0 (selectedWall π ap b face x)) x) u u'| :=
    le_iSup₂_of_le u hu (le_iSup₂ (f := fun u' (_ : u' ∈
      occurrenceWindow π ap.H b (selectedWall π ap b face x) x) => ENNReal.ofReal
        |signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (selectedWall π ap b face x)) x) u u'|)
      u' hu')
  have hsum : ENNReal.ofReal |gaugeAt π (gridRoad g n 0 (selectedWall π ap b face x)) x u +
        signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (selectedWall π ap b face x)) x) u u'| ≤
      ENNReal.ofReal |gaugeAt π (gridRoad g n 0 (selectedWall π ap b face x)) x u| +
        ENNReal.ofReal
          |signedExcess f.h n x.1 (copyWalk π (gridRoad g n 0 (selectedWall π ap b face x)) x) u
            u'| :=
    (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ENNReal.ofReal_add_le
  have hinv : ENNReal.ofReal ap.aₙ * ENNReal.ofReal ap.aₙ⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hap.le, mul_inv_cancel₀ hap.ne', ENNReal.ofReal_one]
  calc _ ≤ _ := hsum.trans (add_le_add hg hs)
    _ = ENNReal.ofReal ap.aₙ * (ENNReal.ofReal ap.aₙ⁻¹ * _) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal ap.aₙ * cutControl π ap.S ap.rObs ap.K ap.H ap.aₙ b
        (selectedWall π ap b face x) x := by
        gcongr
        exact le_add_self
    _ ≤ _ := by gcongr

/-- The effective gauge at a cut is bounded by `aₙ` times the (finite) cut excess. -/
theorem gauge_bound_real (π : RoadPair P g n) (hβ : 1 ≤ π.value) (S rObs K Hw m : ℕ)
    (x : World π.U (Bool × ℤ)) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (t : ℕ) (ℓ : Bool × ℤ) (u : ℤ)
    (xbar : ℝ) (hface : ∃ face : Face,
      ℓ = selectedWall π (apOf π S rObs K Hw m) (cellOf g n (γ.support.getD t 0)) face x)
    (hwin : ((u : ℤ) : ℝ) ∈ occurrenceWindow π Hw (cellOf g n (γ.support.getD t 0)) ℓ x)
    (hxbar : xbar ∈ occurrenceWindow π Hw (cellOf g n (γ.support.getD t 0)) ℓ x)
    (hfin : cutExcess π (apOf π S rObs K Hw m) (cellOf g n (γ.support.getD t 0)) x ≠ ⊤) :
    |effectiveGauge π ℓ x xbar (u : ℝ)| ≤ (π.value + (n : ℝ) ^ (9 / 10 : ℝ)) *
      (cutExcess π (apOf π S rObs K Hw m) (cellOf g n (γ.support.getD t 0)) x).toReal := by
  obtain ⟨face, rfl⟩ := hface
  have han : 0 < (apOf π S rObs K Hw m).aₙ := by
    change 0 < π.value + (n : ℝ) ^ (9 / 10 : ℝ)
    have : 0 ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by positivity
    linarith
  have h := joint_cut_bound_aux π (apOf π S rObs K Hw m) han (cellOf g n (γ.support.getD t 0)) face
    x
    xbar (u : ℝ) hxbar hwin
  set C := cutExcess π (apOf π S rObs K Hw m) (cellOf g n (γ.support.getD t 0)) x with hC
  have hCe : ENNReal.ofReal C.toReal = C := ENNReal.ofReal_toReal hfin
  have han' : (0 : ℝ) ≤ (apOf π S rObs K Hw m).aₙ := han.le
  rw [← hCe, ← ENNReal.ofReal_mul han', ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h


private theorem coarse_cell_walk_length {Hw K m' Nn A length : ℕ} {Cm : ℝ}
    (hNnpos : 0 < (Nn : ℝ)) (hCm : ((m' + 1 : ℕ) : ℝ) ≤ Cm * (Nn : ℝ))
    (hA : 2 * ((2 * Hw + 6 * K + 4 : ℕ) : ℝ) * Cm ≤ (A : ℝ))
    (hβlen : length ≤ (2 * Hw + 6 * K + 4) * (2 * m' + 2)) :
    0 ≤ Cm ∧ length ≤ A * Nn := by
  have hCmnn : 0 ≤ Cm := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    have : Cm * (Nn : ℝ) < 0 := mul_neg_of_neg_of_pos hneg hNnpos
    have h1 : (0 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨hCmnn, ?_⟩
  refine hβlen.trans ?_
  have h1 : (((2 * Hw + 6 * K + 4) * (2 * m' + 2) : ℕ) : ℝ) ≤ ((A * Nn : ℕ) : ℝ) := by
    push_cast
    have h2 : (0 : ℝ) ≤ ((2 * Hw + 6 * K + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3 : (2 * (m' : ℝ) + 2) = 2 * ((m' + 1 : ℕ) : ℝ) := by push_cast; ring
    have h4 : ((2 * Hw + 6 * K + 4 : ℕ) : ℝ) = (2 * (Hw : ℝ) + 6 * (K : ℝ) + 4) := by
      push_cast
      ring
    rw [← h4, h3]
    calc ((2 * Hw + 6 * K + 4 : ℕ) : ℝ) * (2 * ((m' + 1 : ℕ) : ℝ))
        ≤ ((2 * Hw + 6 * K + 4 : ℕ) : ℝ) * (2 * (Cm * (Nn : ℝ))) := by gcongr
      _ = (2 * ((2 * Hw + 6 * K + 4 : ℕ) : ℝ) * Cm) * (Nn : ℝ) := by ring
      _ ≤ (A : ℝ) * (Nn : ℝ) := by gcongr
  exact_mod_cast h1

open scoped Classical in
private theorem retained_cost_part1 {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm}
    {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (hβ : (1 : ℝ) ≤ π.value)
    (S rObs K Hw m : ℕ) (x : World π.U (Bool × ℤ)) {z : ℤ × ℤ} (γ : grid.Walk (0 : ℤ × ℤ) z)
    (m' : ℕ) (t c ea : ℕ → ℕ) (ℓ : ℕ → Bool × ℤ) (u : ℕ → ℤ)
    (d : CoarseData π S rObs K Hw m x γ m' t c ea ℓ u) (θ' : ℝ) (CK : ℕ) (cs Ck Cf : ℝ)
    (hcs : (0 : ℝ) < cs) (hCk : (0 : ℝ) ≤ Ck) (hCf : (0 : ℝ) ≤ Cf)
    (hpe : PieceLowerProp g n K CK (coneSet g θ') cs Ck)
    (hfrag : ∀ (i j : ℕ), i ≤ j → abDist g n (γ.support.getD i (0 : ℤ × ℤ)) (γ.support.getD j (0 :
        ℤ × ℤ)) ≤ (3 : ℝ) * (↑K : ℝ) → -(Cf * (↑(↑n : ℕ) : ℝ)) ≤ segmentExcess f.h n x.1 γ i j)
    (R : Finset ℕ) (Crem : ℝ) (hCrem : (0 : ℝ) ≤ Crem) (hbadR : badSet g n θ' γ c m' ⊆ R)
    (hR : R ⊆ Finset.range m')
    (hRcard : (↑R.card : ℝ) ≤ Crem * (↑(badSet g n θ' γ c m').card : ℝ)) (M₀ : ℝ)
    (hmt : ∀ (z' : ℤ × ℤ), (↑{i ∈ Finset.range m' \ R | cellOf g n (γ.support.getD (t i) (0 : ℤ ×
        ℤ)) = z'}.card : ℝ) ≤ M₀)
    (hmt' : ∀ (z' : ℤ × ℤ), (↑{i ∈ Finset.range m' \ R | cellOf g n (γ.support.getD (t (i + (1 :
        ℕ))) (0 : ℤ × ℤ)) = z'}.card : ℝ) ≤ M₀) (Nn A : ℕ) (hNn : (1 : ℕ) ≤ Nn) (Cm : ℝ)
    (hCm : (↑(m' + (1 : ℕ)) : ℝ) ≤ Cm * (↑Nn : ℝ))
    (hQ : walkExcess f.h n x.1 γ ≤ (↑Nn : ℝ) / (↑(↑n : ℕ) : ℝ)) (τ D lam : ℝ) (hτ : (0 : ℝ) ≤ τ)
    (hD : (0 : ℝ) ≤ D) (hlam : (0 : ℝ) < lam)
    (hcond : ((↑(↑n : ℕ) : ℝ) ^ (9 / 10 : ℝ) + (2 : ℝ) * lam * (↑(↑n : ℕ) : ℝ)) * Crem ≤ cs *
        (↑(↑n : ℕ) : ℝ)) (hnpos : (0 : ℝ) < (↑(↑n : ℕ) : ℝ))
    (hen : (0 : ℝ) ≤ (↑(↑n : ℕ) : ℝ) ^ (9 / 10 : ℝ)) :
    let an : ℝ := π.value + (↑(↑n : ℕ) : ℝ) ^ (9 / 10 : ℝ)
    ∀
      (_htail : maxCutExcessTail π (apOf π S rObs K Hw m) x (lam * (↑(↑n : ℕ) : ℝ) / an) (A * Nn)
          ≤ ENNReal.ofReal (D * (↑Nn : ℝ) * π.value / an)) (_han : (0 : ℝ) < an)
      (_hc : ∀ i < m', c i < c (i + (1 : ℕ))) (_hcl : ∀ i ≤ m', c i < γ.support.length)
      (_hcle : ∀ i < m', c i ≤ c (i + (1 : ℕ))) (_hcm : c m' ≤ γ.length)
      (_hends : (∀ k ≤ c (0 : ℕ), abDist g n (γ.support.getD (0 : ℕ) (0 : ℤ × ℤ)) (γ.support.getD k
          (0 : ℤ × ℤ)) ≤ (3 : ℝ) * (↑K : ℝ)) ∧ ∀ (k : ℕ), c m' ≤ k → k < γ.support.length → abDist
          g n (γ.support.getD (c m') (0 : ℤ × ℤ)) (γ.support.getD k (0 : ℤ × ℤ)) ≤ (3 : ℝ) * (↑K :
          ℝ))
      (_hstart : abDist g n (γ.support.getD (0 : ℕ) (0 : ℤ × ℤ)) (γ.support.getD (c (0 : ℕ)) (0 :
          ℤ × ℤ)) ≤ (3 : ℝ) * (↑K : ℝ)) (y' : ℤ × ℤ) (β : grid.Walk (0 : ℤ × ℤ) y')
      (_hβcov : ∀ i ≤ m', cellOf g n (γ.support.getD (c i) (0 : ℤ × ℤ)) ∈ β.support ∧ cellOf g n
          (γ.support.getD (t i) (0 : ℤ × ℤ)) ∈ β.support) (_hβA : β.length ≤ A * Nn),
    let marked : Finset ℕ := {i ∈ Finset.range m' | IsMarkedCell g n CK (cellOf g n
        (γ.support.getD (c i) (0 : ℤ × ℤ))) x.1}
    ∀ (_hmarked_sub : marked ⊆ Finset.range m') (_hcellC : (0 : ℝ) < MarksOnPathAux.cellConst g),
    let Mk : ℝ := MarksOnPathAux.cellConst g * (↑(↑n : ℕ) : ℝ) ^ (2 : ℕ) * (τ * (↑Nn : ℝ) / (↑(↑n
        : ℕ) : ℝ) ^ (3 : ℕ))
    ∀ (_hmarkedcard : (↑marked.card : ℝ) ≤ Mk) (_hMk0 : (0 : ℝ) ≤ Mk),
    (↑(badSet g n θ' γ c m').card : ℝ) ≤ ((↑Nn : ℝ) / (↑(↑n : ℕ) : ℝ) + (2 : ℝ) * (Cf * (↑(↑n : ℕ)
        : ℝ)) + (↑(↑n : ℕ) : ℝ) ^ (9 / 10 : ℝ) * (Cm * (↑Nn : ℝ)) + (cs + Ck) * (↑(↑n : ℕ) : ℝ) *
        Mk) / (cs * (↑(↑n : ℕ) : ℝ)) ∧ ∀ (xbar : ℕ → ℝ), (∀ i ≤ m', xbar i ∈ occurrenceWindow π Hw
        (cellOf g n (γ.support.getD (t i) (0 : ℤ × ℤ))) (ℓ i) x) → ∑ i ∈ Finset.range m' \ R,
        pieceCost π γ (c i) (c (i + (1 : ℕ))) (ℓ i) (ℓ (i + (1 : ℕ))) x (↑(u i) : ℝ) (↑(u (i + (1
        : ℕ))) : ℝ) (xbar i) (xbar (i + (1 : ℕ))) ≤ (↑Nn : ℝ) / (↑(↑n : ℕ) : ℝ) + (2 : ℝ) * (Cf *
        (↑(↑n : ℕ) : ℝ)) + (cs + Ck) * (↑(↑n : ℕ) : ℝ) * Mk + (2 : ℝ) * lam * (↑(↑n : ℕ) : ℝ) + (2
        : ℝ) * M₀ * (D * (↑Nn : ℝ)) := by
  intro an htail han hc hcl hcle hcm hends hstart y' β hβcov hβA marked hmarked_sub hcellC Mk
    hmarkedcard hMk0
  set Q : ℕ → ℝ := fun i => segmentExcess f.h n x.1 γ (c i) (c (i + 1)) with hQdef
  have hpiece : ∀ i, i < m' → -(Ck * (n : ℝ)) ≤ Q i ∧
      (¬ IsMarkedCell g n CK (cellOf g n (γ.support.getD (c i) 0)) x.1 →
        -((n : ℝ) ^ (9 / 10 : ℝ)) ≤ Q i ∧
        (pieceDisp g n γ c i ∉ interior (coneSet g θ') → cs * (n : ℝ) ≤ Q i)) := by
    intro i hi
    have hj : c (i + 1) < γ.support.length := hcl (i + 1) hi
    obtain ⟨h1, h2, h3⟩ := d.geom.piece i hi
    exact hpe x.1 γ (c i) (c (i + 1)) (hc i hi) hj h1 h2 h3
  have hQ1 : ∀ i, i < m' → -(Ck * (n : ℝ)) ≤ Q i := fun i hi => (hpiece i hi).1
  have hQ2 : ∀ i, i < m' → i ∉ marked → -((n : ℝ) ^ (9 / 10 : ℝ)) ≤ Q i := by
    intro i hi hnm
    refine ((hpiece i hi).2 ?_).1
    intro hmk
    exact hnm (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hmk⟩)
  have hQ3 : ∀ i, i < m' → i ∉ marked → i ∈ badSet g n θ' γ c m' → cs * (n : ℝ) ≤ Q i := by
    intro i hi hnm hb
    refine (((hpiece i hi).2 ?_).2) (Finset.mem_filter.1 hb).2
    intro hmk
    exact hnm (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hmk⟩)
  -- the total excess
  have hQtot : ∑ i ∈ Finset.range m', Q i ≤ (Nn : ℝ) / (n : ℝ) + 2 * (Cf * (n : ℝ)) := by
    have hB0 : -(Cf * (n : ℝ)) ≤ segmentExcess f.h n x.1 γ 0 (c 0) :=
      hfrag 0 (c 0) (Nat.zero_le _) hstart
    have hB1 : -(Cf * (n : ℝ)) ≤ segmentExcess f.h n x.1 γ (c m') γ.length := by
      have hlt : γ.length < γ.support.length := by
        rw [SimpleGraph.Walk.length_support]; omega
      have h := hends.2 γ.length hcm hlt
      rw [getD_support_length] at h
      exact hfrag (c m') γ.length hcm (by rw [getD_support_length]; exact h)
    have h := sum_pieces_le f.h n x.1 γ m' c hcle hcm (Cf * (n : ℝ)) hB0 hB1
    linarith
  -- bad count
  have hbad_sub : badSet g n θ' γ c m' ⊆ Finset.range m' := Finset.filter_subset _ _
  have hlow := RetainedCostAux.sum_removed_lower Q (badSet g n θ' γ c m') (Finset.range m') marked
    (n : ℝ) ((n : ℝ) ^ (9 / 10 : ℝ)) cs Ck Mk hnpos hen hcs.le hCk hbad_sub hmarkedcard
    (fun i hi => hQ1 i (Finset.mem_range.1 hi))
    (fun i hi => hQ2 i (Finset.mem_range.1 hi))
    (fun i hi => hQ3 i (Finset.mem_range.1 hi))
  have hbadcount : ((badSet g n θ' γ c m').card : ℝ) ≤
      (((Nn : ℝ) / (n : ℝ) + 2 * (Cf * (n : ℝ))) + (n : ℝ) ^ (9 / 10 : ℝ) * (Cm * (Nn : ℝ)) +
          (cs + Ck) * (n : ℝ) * Mk) / (cs * (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hm'le : (m' : ℝ) ≤ Cm * (Nn : ℝ) := by
      have : (m' : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hcard : ((Finset.range m').card : ℝ) = m' := by simp
    rw [hcard] at hlow
    have h1 : (n : ℝ) ^ (9 / 10 : ℝ) * (m' : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) * (Cm * (Nn : ℝ)) := by
      gcongr
    nlinarith
  refine ⟨hbadcount, ?_⟩
  intro xbar hxbar
  have hβpos : 0 < π.value := by linarith
  have hu0 : 0 ≤ lam * (n : ℝ) / an := by positivity
  have hXt : 0 ≤ D * (Nn : ℝ) * π.value / an := by positivity
  obtain ⟨hfin, hsum⟩ := tail_finite_and_sum_le π (apOf π S rObs K Hw m) x (lam * (n : ℝ) / an) hu0
    β
    (A * Nn) hβA (D * (Nn : ℝ) * π.value / an) hXt htail
  set E : ℕ → ℝ := fun i =>
    (cutExcess π (apOf π S rObs K Hw m) (cellOf g n (γ.support.getD (t i) 0)) x).toReal with hE
  set ψ : ℕ → ℝ := fun i => effectiveGauge π (ℓ i) x (xbar i) (u i : ℝ) with hψ
  have hψb : ∀ i, i ≤ m' → |ψ i| ≤ an * E i := fun i hi =>
    gauge_bound_real π hβ S rObs K Hw m x γ (t i) (ℓ i) (u i) (xbar i) (d.face i hi) (d.win i hi)
      (hxbar i hi) (hfin _ (hβcov i hi).2)
  have hM0 : 0 ≤ M₀ := le_trans (Nat.cast_nonneg _) (hmt (0, 0))
  set b : ℕ → ℝ := fun i => if i < m' ∧ i ∉ R then 1 else 0 with hb
  set hfun : ℤ × ℤ → ℝ := fun z' =>
    if lam * (n : ℝ) < an * (cutExcess π (apOf π S rObs K Hw m) z' x).toReal then
      an * (cutExcess π (apOf π S rObs K Hw m) z' x).toReal else 0 with hfun_def
  have hhh : ∀ z', 0 ≤ hfun z' := by
    intro z'
    simp only [hfun_def]
    split_ifs
    · exact mul_nonneg han.le ENNReal.toReal_nonneg
    · exact le_rfl
  have hDt' := tail_mult m' R hR b (fun i => rfl) (fun i => cellOf g n (γ.support.getD (t i) 0)) M₀
    hmt hmt' β.support.toFinset
    (fun i hi => List.mem_toFinset.2 (hβcov i hi).2) hfun hhh
  have hZh : ∑ z' ∈ β.support.toFinset, hfun z' =
      an * ∑ z' ∈ β.support.toFinset,
        (if lam * (n : ℝ) / an < (cutExcess π (apOf π S rObs K Hw m) z' x).toReal then
          (cutExcess π (apOf π S rObs K Hw m) z' x).toReal else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z' _ => ?_
    simp only [hfun_def]
    by_cases hlt : lam * (n : ℝ) / an < (cutExcess π (apOf π S rObs K Hw m) z' x).toReal
    · have h2 : lam * (n : ℝ) < an * (cutExcess π (apOf π S rObs K Hw m) z' x).toReal := by
        rw [div_lt_iff₀ han] at hlt; linarith
      simp [hlt, h2]
    · have h2 : ¬ lam * (n : ℝ) < an * (cutExcess π (apOf π S rObs K Hw m) z' x).toReal := by
        intro h3; apply hlt; rw [div_lt_iff₀ han]; linarith
      simp [hlt, h2]
  have hZle : ∑ z' ∈ β.support.toFinset, hfun z' ≤ an * (D * (Nn : ℝ) * π.value / an) := by
    rw [hZh]; gcongr
  have hD : ∑ i ∈ (Finset.range (m' + 1)).filter
      (fun i => b i ≠ (if i = 0 then 0 else b (i - 1))),
        (if lam * (n : ℝ) < an * E i then an * E i else 0) ≤
      2 * (M₀ * (an * (D * (Nn : ℝ) * π.value / an))) := by
    refine hDt'.trans ?_
    gcongr
  have hrc := retainedCost m' Q ψ E (badSet g n θ' γ c m') R marked (n : ℝ) ((n : ℝ) ^ (9 / 10 :
    ℝ)) cs Ck
    lam an Crem ((Nn : ℝ) / (n : ℝ) + 2 * (Cf * (n : ℝ))) Mk
    (2 * (M₀ * (an * (D * (Nn : ℝ) * π.value / an)))) hnpos hen hcs.le hCk hlam.le han hCrem hbadR
      hR
    hRcard hmarked_sub hmarkedcard hQ1 hQ2 hQ3 hQtot (fun i => ENNReal.toReal_nonneg) hψb b
    (fun i => rfl) hD hcond
  have hpc : ∑ i ∈ Finset.range m' \ R, pieceCost π γ (c i) (c (i + 1)) (ℓ i) (ℓ (i + 1)) x
      (u i : ℝ) (u (i + 1) : ℝ) (xbar i) (xbar (i + 1)) =
      π.value⁻¹ * ∑ i ∈ Finset.range m' \ R, (Q i - ψ (i + 1) + ψ i) := by
    rw [Finset.mul_sum]
    rfl
  rw [hpc]
  have hDt_eq : 2 * (M₀ * (an * (D * (Nn : ℝ) * π.value / an))) =
      (2 * M₀ * (D * (Nn : ℝ))) * π.value := by
    field_simp
  rw [hDt_eq] at hrc
  have hZ0 : 0 ≤ ((Nn : ℝ) / (n : ℝ) + 2 * (Cf * (n : ℝ))) + (cs + Ck) * (n : ℝ) * Mk +
      2 * lam * (n : ℝ) := by positivity
  have hinv : π.value⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hβ
  have hDnn : 0 ≤ 2 * M₀ * (D * (Nn : ℝ)) := by positivity
  calc π.value⁻¹ * ∑ i ∈ Finset.range m' \ R, (Q i - ψ (i + 1) + ψ i)
      ≤ π.value⁻¹ * ((((Nn : ℝ) / (n : ℝ) + 2 * (Cf * (n : ℝ))) + (cs + Ck) * (n : ℝ) * Mk +
          2 * lam * (n : ℝ)) + (2 * M₀ * (D * (Nn : ℝ))) * π.value) := by
        gcongr
    _ = π.value⁻¹ * (((Nn : ℝ) / (n : ℝ) + 2 * (Cf * (n : ℝ))) + (cs + Ck) * (n : ℝ) * Mk +
          2 * lam * (n : ℝ)) + 2 * M₀ * (D * (Nn : ℝ)) := by
        field_simp
    _ ≤ (((Nn : ℝ) / (n : ℝ) + 2 * (Cf * (n : ℝ))) + (cs + Ck) * (n : ℝ) * Mk +
          2 * lam * (n : ℝ)) + 2 * M₀ * (D * (Nn : ℝ)) := by
        have := mul_le_of_le_one_left hZ0 hinv
        linarith

theorem retained_cost (π : RoadPair P g n) (hβ : 1 ≤ π.value) (S rObs K Hw m : ℕ)
    (_hHK : 4 * Hw + 8 ≤ K) (_hH : 1 ≤ Hw) (x : World π.U (Bool × ℤ)) {z : ℤ × ℤ}
    (γ : grid.Walk 0 z) (hγ : γ.IsPath) (m' : ℕ) (t c ea : ℕ → ℕ) (ℓ : ℕ → Bool × ℤ) (u : ℕ → ℤ)
    (d : CoarseData π S rObs K Hw m x γ m' t c ea ℓ u)
    (θ' : ℝ) (CK : ℕ) (_hCK : 3 * K ≤ CK) (cs Ck Cf : ℝ) (hcs : 0 < cs) (hCk : 0 ≤ Ck) (hCf : 0 ≤
      Cf)
    (hpe : PieceLowerProp g n K CK (coneSet g θ') cs Ck)
    (hfrag : ∀ i j : ℕ, i ≤ j → abDist g n (γ.support.getD i 0) (γ.support.getD j 0) ≤ 3 * (K : ℝ) →
      -(Cf * (n : ℝ)) ≤ segmentExcess f.h n x.1 γ i j)
    (R : Finset ℕ) (Crem : ℝ) (hCrem : 0 ≤ Crem) (hbadR : badSet g n θ' γ c m' ⊆ R)
    (hR : R ⊆ Finset.range m')
    (hRcard : (R.card : ℝ) ≤ Crem * ((badSet g n θ' γ c m').card : ℝ))
    (M₀ : ℝ)
    (hmt : ∀ z' : ℤ × ℤ, (((Finset.range m' \ R).filter
      (fun i => cellOf g n (γ.support.getD (t i) 0) = z')).card : ℝ) ≤ M₀)
    (hmt' : ∀ z' : ℤ × ℤ, (((Finset.range m' \ R).filter
      (fun i => cellOf g n (γ.support.getD (t (i + 1)) 0) = z')).card : ℝ) ≤ M₀)
    (Nn A : ℕ) (hNn : 1 ≤ Nn) (Cm : ℝ) (hCm : ((m' + 1 : ℕ) : ℝ) ≤ Cm * (Nn : ℝ))
    (hA : 2 * ((2 * Hw + 6 * K + 4 : ℕ) : ℝ) * Cm ≤ (A : ℝ))
    (hQ : walkExcess f.h n x.1 γ ≤ (Nn : ℝ) / (n : ℝ))
    (τ D lam : ℝ) (hτ : 0 ≤ τ) (hD : 0 ≤ D) (hlam : 0 < lam)
    (hmark : maxMarkedCells g n CK x.1 (A * Nn) ≤ ENNReal.ofReal (τ * (Nn : ℝ) / (n : ℝ) ^ 3))
    (htail : maxCutExcessTail π (apOf π S rObs K Hw m) x
        (lam * (n : ℝ) / (π.value + (n : ℝ) ^ (9 / 10 : ℝ))) (A * Nn) ≤
      ENNReal.ofReal (D * (Nn : ℝ) * π.value / (π.value + (n : ℝ) ^ (9 / 10 : ℝ))))
    (hcond : ((n : ℝ) ^ (9 / 10 : ℝ) + 2 * lam * (n : ℝ)) * Crem ≤ cs * (n : ℝ)) :
    ((badSet g n θ' γ c m').card : ℝ) ≤
        (((Nn : ℝ) / (n : ℝ) + 2 * (Cf * (n : ℝ))) + (n : ℝ) ^ (9 / 10 : ℝ) * (Cm * (Nn : ℝ)) +
          (cs + Ck) * (n : ℝ) * ((MarksOnPathAux.cellConst g * (n : ℝ) ^ 2) *
            (τ * (Nn : ℝ) / (n : ℝ) ^ 3))) / (cs * (n : ℝ)) ∧
      ∀ xbar : ℕ → ℝ, (∀ i, i ≤ m' → xbar i ∈
          occurrenceWindow π Hw (cellOf g n (γ.support.getD (t i) 0)) (ℓ i) x) →
        ∑ i ∈ Finset.range m' \ R, pieceCost π γ (c i) (c (i + 1)) (ℓ i) (ℓ (i + 1)) x
          (u i : ℝ) (u (i + 1) : ℝ) (xbar i) (xbar (i + 1)) ≤
        ((Nn : ℝ) / (n : ℝ) + 2 * (Cf * (n : ℝ))) +
          (cs + Ck) * (n : ℝ) * ((MarksOnPathAux.cellConst g * (n : ℝ) ^ 2) *
            (τ * (Nn : ℝ) / (n : ℝ) ^ 3)) + 2 * lam * (n : ℝ) + 2 * M₀ * (D * (Nn : ℝ)) := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hNnpos : (0 : ℝ) < (Nn : ℝ) := by exact_mod_cast hNn
  have hen : (0 : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by positivity
  set an : ℝ := π.value + (n : ℝ) ^ (9 / 10 : ℝ) with han_def
  have han : 0 < an := by linarith
  obtain ⟨hc, hcl⟩ := c_facts d.geom
  have hcle : ∀ i, i < m' → c i ≤ c (i + 1) := fun i hi => (hc i hi).le
  have hcm : c m' ≤ γ.length := by
    have := hcl m' le_rfl
    rw [SimpleGraph.Walk.length_support] at this
    omega
  have hends := d.geom.ends
  have hstart : abDist g n (γ.support.getD 0 0) (γ.support.getD (c 0) 0) ≤ 3 * (K : ℝ) :=
    hends.1 (c 0) le_rfl
  have hcc : ∀ i < m', abDist g n (γ.support.getD (c i) 0) (γ.support.getD (c (i + 1)) 0) ≤
    2 * (K : ℝ) :=
    fun i hi => (d.geom.piece i hi).2.1
  have hct : ∀ i, i ≤ m' → abDist g n (γ.support.getD (c i) 0) (γ.support.getD (t i) 0) < (Hw : ℝ)
    + 1 :=
    fun i hi => (d.geom.cut_arc i hi).2.2
  obtain ⟨y', β, hβlen, hβcov⟩ := cell_walk g n K Hw γ m' t c hstart hcc hct
  -- the walk is short enough
  obtain ⟨hCmnn, hβA⟩ := coarse_cell_walk_length hNnpos hCm hA hβlen
  -- marked pieces
  set marked : Finset ℕ := (Finset.range m').filter
    (fun i => IsMarkedCell g n CK (cellOf g n (γ.support.getD (c i) 0)) x.1) with hmarked_def
  have hmarked_sub : marked ⊆ Finset.range m' := Finset.filter_subset _ _
  have hcellC : 0 < MarksOnPathAux.cellConst g := MarksOnPathAux.cellConst_pos g
  have hXm : 0 ≤ τ * (Nn : ℝ) / (n : ℝ) ^ 3 := by positivity
  have hmarkedcard : (marked.card : ℝ) ≤
      (MarksOnPathAux.cellConst g * (n : ℝ) ^ 2) * (τ * (Nn : ℝ) / (n : ℝ) ^ 3) := by
    set F : ℕ → ℤ × ℤ := fun i => cellOf g n (γ.support.getD (c i) 0) with hF
    set Z' := marked.image F with hZ'
    have hZc : (Z'.card : ℝ) ≤ τ * (Nn : ℝ) / (n : ℝ) ^ 3 := by
      refine marked_card_le g n CK x.1 β (A * Nn) hβA _ hXm hmark Z' ?_
      intro z' hz'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz'
      have hi' := Finset.mem_filter.1 hi
      exact ⟨(hβcov i (Finset.mem_range.1 hi'.1).le).1, hi'.2⟩
    have hsum : marked.card = ∑ a ∈ Z', (marked.filter (fun i => F i = a)).card :=
      Finset.card_eq_sum_card_image F marked
    have hfib : ∀ a ∈ Z', ((marked.filter (fun i => F i = a)).card : ℝ) ≤
        MarksOnPathAux.cellConst g * (n : ℝ) ^ 2 := by
      intro a _
      refine le_trans ?_ (c_cell_card g n γ hγ m' c hc (hcl m' le_rfl) a)
      have : marked.filter (fun i => F i = a) ⊆
          (Finset.range (m' + 1)).filter (fun i => cellOf g n (γ.support.getD (c i) 0) = a) := by
        intro i hi
        have hi' := Finset.mem_filter.1 hi
        have := Finset.mem_range.1 (hmarked_sub hi'.1)
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hi'.2⟩
      exact_mod_cast Finset.card_le_card this
    calc (marked.card : ℝ) = ∑ a ∈ Z', ((marked.filter (fun i => F i = a)).card : ℝ) := by
          rw [hsum]; push_cast; rfl
      _ ≤ ∑ a ∈ Z', MarksOnPathAux.cellConst g * (n : ℝ) ^ 2 := Finset.sum_le_sum hfib
      _ = (Z'.card : ℝ) * (MarksOnPathAux.cellConst g * (n : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (τ * (Nn : ℝ) / (n : ℝ) ^ 3) * (MarksOnPathAux.cellConst g * (n : ℝ) ^ 2) := by
          gcongr
      _ = _ := by ring
  set Mk : ℝ := (MarksOnPathAux.cellConst g * (n : ℝ) ^ 2) * (τ * (Nn : ℝ) / (n : ℝ) ^ 3) with
    hMk_def
  have hMk0 : 0 ≤ Mk := by positivity
  -- piece lower bounds
  exact retained_cost_part1 π hβ S rObs K Hw m x γ m' t c ea ℓ u d θ' CK cs Ck Cf hcs hCk hCf hpe
    hfrag R Crem hCrem hbadR hR hRcard M₀ hmt hmt' Nn A hNn Cm hCm hQ τ D lam hτ hD hlam hcond
    hnpos hen htail han hc hcl hcle hcm hends hstart y' β hβcov hβA hmarked_sub hcellC hmarkedcard
    hMk0

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
