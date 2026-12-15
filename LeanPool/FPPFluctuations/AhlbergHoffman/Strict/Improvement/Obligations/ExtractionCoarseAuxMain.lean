/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxData
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxGeom
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxStage
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxCost
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxFrame
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxFine
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxExcess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PieceExcessLower
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarksOnPathAux

/-!
# Helpers for `extraction_coarse`: the deterministic stage

For a fixed scale, pair, world and comparison path, the coarse structure, the removed set, the
retained geometry and the
retained cost (all but the fine increments), with the error terms as explicit expressions bounded by
real parameters.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- Short steps: for `n ≥ stepConst`, consecutive vertices are at `(A,B)` distance at most `1`. -/
theorem hstep_of_large (g : RoadGeometry f) (n : ℕ+) {z : ℤ × ℤ} (γ : grid.Walk 0 z)
    (hstepn : MarksOnPathAux.stepConst g ≤ (n : ℝ)) :
    ∀ k, k < γ.length → abDist g n (γ.support.getD k 0) (γ.support.getD (k + 1) 0) ≤ 1 := by
  intro k hk
  have hadj := MarksOnPathAux.adj_getD γ (i := k) (by rw [SimpleGraph.Walk.length_support]; omega)
  have h1 := MarksOnPathAux.abDist_step_le g n hadj
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have h2 : MarksOnPathAux.stepConst g / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn]; exact hstepn
  exact h1.trans h2

/-- The first mark exists when the endpoint is far from the origin. -/
theorem first_mark_of_far (g : RoadGeometry f) (n : ℕ+) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (K : ℕ) (hK
  : 1 ≤ K)
    (hfar : (K : ℝ) ≤ abPos g n z 0) : ∃ t, exitMark g n (K : ℝ) γ 1 = some t := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hd : (K : ℝ) ≤ abDist g n (γ.support.getD 0 0) (γ.support.getD γ.length 0) := by
    rw [getD_support_zero, getD_support_length]
    unfold abDist
    rw [MarksOnPathAux.abPos_zero, sub_zero]
    have := norm_le_pi_norm (abPos g n z) 0
    rw [Real.norm_eq_abs] at this
    exact hfar.trans ((le_abs_self _).trans this)
  have hlen : 0 < γ.length := by
    by_contra h0
    have h0' : γ.length = 0 := by omega
    rw [h0', getD_support_zero] at hd
    rw [abDist_self] at hd
    linarith
  exact exitMark_one_isSome g n (K : ℝ) γ γ.length hlen (by
    rw [SimpleGraph.Walk.length_support]
    omega) hd

/-- The marks `0, t 0, …, t m'` as a function of the index. -/
theorem marks_fun_spec (g : RoadGeometry f) (n : ℕ+) (K : ℕ) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (m' :
  ℕ)
    (t : ℕ → ℕ) (hexit : ∀ i, i ≤ m' → exitMark g n (K : ℝ) γ (i + 1) = some (t i)) :
    ∀ i, i ≤ m' + 1 → exitMark g n (K : ℝ) γ i = some ((fun j => if j = 0 then 0 else t (j - 1)) i)
      := by
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [exitMark_zero]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simpa using hexit j (by omega)

/-- The number of marks is bounded by `Cm * Nn`. -/
theorem marks_count_bound (g : RoadGeometry f) (n : ℕ+) (K : ℕ) (hK : 1 ≤ K) {z : ℤ × ℤ} (γ :
  grid.Walk 0 z)
    (m' : ℕ) (t : ℕ → ℕ) (hexit : ∀ i, i ≤ m' → exitMark g n (K : ℝ) γ (i + 1) = some (t i))
    (C₀ : ℝ) (_hC₀ : 0 ≤ C₀) (Nn : ℕ) (hlen : (γ.length : ℝ) ≤ C₀ * (n : ℝ) * (Nn : ℝ)) :
    ((m' + 1 : ℕ) : ℝ) ≤ (MarksOnPathAux.stepConst g / (K : ℝ) * C₀) * (Nn : ℝ) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have h := MarksOnPathAux.mark_count_le g n (K : ℝ) γ (r := m' + 1)
    (m := fun j => if j = 0 then 0 else t (j - 1)) hKr (marks_fun_spec g n K γ m' t hexit)
  refine h.trans ?_
  have hM := MarksOnPathAux.stepConst_pos g
  rw [div_le_iff₀ hn]
  have : MarksOnPathAux.stepConst g / (K : ℝ) * (γ.length : ℝ) ≤
      MarksOnPathAux.stepConst g / (K : ℝ) * (C₀ * (n : ℝ) * (Nn : ℝ)) :=
    mul_le_mul_of_nonneg_left hlen (by positivity)
  calc _ ≤ _ := this
    _ = _ := by ring


/-- The deterministic stage: coarse structure, removed set, retained geometry and retained cost of
the comparison path,
with the error terms bounded by the real parameters `Eps1`, `Eps2`. -/
theorem stage2 (π : RoadPair P g n) (hβ : 1 ≤ π.value) (S rObs K Hw m : ℕ) (hm : 4 < m)
    (hHw : Hw = 4 * (m + 2)) (hK : 4 * Hw + 8 ≤ K) (x : World π.U (Bool × ℤ))
    (hx : CutProp π (apOf π S rObs K Hw m) x) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (hγ : γ.IsPath)
    (hstepn : MarksOnPathAux.stepConst g ≤ (n : ℝ))
    (θ θ' B₀ Crem : ℝ) (hs0 : 0 ≤ (g.s : ℝ)) (hs : (g.s : ℝ) < 1 / 4) (hθ' : 0 < θ') (hθθ' : θ' < θ)
    (hθ : θ ≤ 1 / 2) (hB₀ : (Hw : ℝ) + 2 + 2 * (K : ℝ) ≤ B₀)
    (hord : OrderedProp (g.s : ℝ) θ θ' (K : ℝ) B₀ Crem) (hCrem : 0 ≤ Crem)
    (Nn : ℕ) (δ : ℝ) (hzfar : (Nn : ℝ) / 2 - 1 ≤ abPos g n z 0) (hKN : (K : ℝ) ≤ (Nn : ℝ) / 2 - 1)
    (hz0 : (Einvm (g.s : ℝ) θ *ᵥ abPos g n z) 0 ≤ 3 * (Nn : ℝ) + 1)
    (hz1 : (Einvm (g.s : ℝ) θ *ᵥ abPos g n z) 1 ≤ δ * (Nn : ℝ) + 1)
    (Hord : ℝ) (m₀ : ℕ) (hHord : 30 * (K : ℝ) + 6 * B₀ + 1 ≤ Hord)
    (hm₀ : 1 + 16 * (6 * (K : ℝ) + 6 * B₀) / (K : ℝ) ≤ (m₀ : ℝ))
    (CK : ℕ) (hCK : 3 * K ≤ CK) (cs Ck Cf : ℝ) (hcs : 0 < cs) (hCk : 0 ≤ Ck) (hCf : 0 ≤ Cf)
    (hpe : PieceLowerProp g n K CK (coneSet g θ') cs Ck)
    (hfrag : ∀ i j : ℕ, i ≤ j → abDist g n (γ.support.getD i 0) (γ.support.getD j 0) ≤ 3 * (K : ℝ) →
      -(Cf * (n : ℝ)) ≤ segmentExcess f.h n x.1 γ i j)
    (A : ℕ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (hlen : (γ.length : ℝ) ≤ C₀ * (n : ℝ) * (Nn : ℝ))
    (hA : 2 * ((2 * Hw + 6 * K + 4 : ℕ) : ℝ) * (MarksOnPathAux.stepConst g / (K : ℝ) * C₀) ≤ (A :
    ℝ))
    (hQ : walkExcess f.h n x.1 γ ≤ (Nn : ℝ) / (n : ℝ))
    (τ D lam : ℝ) (hτ : 0 ≤ τ) (hD : 0 ≤ D) (hlam : 0 < lam)
    (hmark : maxMarkedCells g n CK x.1 (A * Nn) ≤ ENNReal.ofReal (τ * (Nn : ℝ) / (n : ℝ) ^ 3))
    (htail : maxCutExcessTail π (apOf π S rObs K Hw m) x
        (lam * (n : ℝ) / (π.value + (n : ℝ) ^ (9 / 10 : ℝ))) (A * Nn) ≤
      ENNReal.ofReal (D * (Nn : ℝ) * π.value / (π.value + (n : ℝ) ^ (9 / 10 : ℝ))))
    (hcond : ((n : ℝ) ^ (9 / 10 : ℝ) + 2 * lam * (n : ℝ)) * Crem ≤ cs * (n : ℝ))
    (Eps1 Eps2 : ℝ)
    (hEps1 : Crem *
        ((((Nn : ℝ) / (n : ℝ) + 2 * (Cf * (n : ℝ))) +
          (n : ℝ) ^ (9 / 10 : ℝ) * ((MarksOnPathAux.stepConst g / (K : ℝ) * C₀) * (Nn : ℝ)) +
          (cs + Ck) * (n : ℝ) * ((MarksOnPathAux.cellConst g * (n : ℝ) ^ 2) *
            (τ * (Nn : ℝ) / (n : ℝ) ^ 3))) / (cs * (n : ℝ))) ≤ Eps1)
    (hEps2 : ((Nn : ℝ) / (n : ℝ) + 2 * (Cf * (n : ℝ))) +
          (cs + Ck) * (n : ℝ) * ((MarksOnPathAux.cellConst g * (n : ℝ) ^ 2) *
            (τ * (Nn : ℝ) / (n : ℝ) ^ 3)) + 2 * lam * (n : ℝ) +
          2 * (m₀ : ℝ) * (D * (Nn : ℝ)) ≤ Eps2) :
    ∃ (m' : ℕ) (t c ea : ℕ → ℕ) (ℓ : ℕ → Bool × ℤ) (u : ℕ → ℤ) (R : Finset ℕ),
      CoarseData π S rObs K Hw m x γ m' t c ea ℓ u ∧ R ⊆ Finset.range m' ∧ (R.card : ℝ) ≤ Eps1 ∧
      (∃ l : List (ℤ × ℤ),
        l = ((List.range m').filter (fun i => i ∉ R)).map (fun i => cellOf g n (γ.support.getD (c i)
        0)) ∧
        (∀ k, l.count k ≤ m₀) ∧
        l.Pairwise (fun p₁ p₂ => ∀ i : Fin 2,
          -Hord ≤ (Einvm (g.s : ℝ) θ *ᵥ (cellCoord p₂ - cellCoord p₁)) i) ∧
        ∀ k ∈ l, -Hord ≤ (Einvm (g.s : ℝ) θ *ᵥ cellCoord k) 0 ∧
          (Einvm (g.s : ℝ) θ *ᵥ cellCoord k) 0 ≤ 3 * (Nn : ℝ) + Hord ∧
          -Hord ≤ (Einvm (g.s : ℝ) θ *ᵥ cellCoord k) 1 ∧
          (Einvm (g.s : ℝ) θ *ᵥ cellCoord k) 1 ≤ δ * (Nn : ℝ) + Hord) ∧
      (∀ xbar : ℕ → ℝ, (∀ i, i ≤ m' → xbar i ∈
          occurrenceWindow π Hw (cellOf g n (γ.support.getD (t i) 0)) (ℓ i) x) →
        ∑ i ∈ Finset.range m' \ R, pieceCost π γ (c i) (c (i + 1)) (ℓ i) (ℓ (i + 1)) x
          (u i : ℝ) (u (i + 1) : ℝ) (xbar i) (xbar (i + 1)) ≤ Eps2) := by
  have hH : 1 ≤ Hw := by omega
  have hK1 : 1 ≤ K := by omega
  have hstep := hstep_of_large g n γ hstepn
  have hKle : (K : ℝ) ≤ abPos g n z 0 := hKN.trans hzfar
  have hfirst := first_mark_of_far g n γ K hK1 hKle
  obtain ⟨m', t, c, ea, ℓ, u, d⟩ := coarse_data π S rObs K Hw m hm hHw hK x hx γ hstep hfirst
  have hg := d.geom
  have hNn : 1 ≤ Nn := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have h2 : (1 : ℝ) ≤ Nn := by linarith
    exact_mod_cast h2
  have hcm : ∀ i, i < m' → c i < c (i + 1) := by
    intro i hi
    have h1 := (hg.cut_arc i hi.le).2.1
    have h2 := hg.after i hi
    have h3 := (hg.cut_arc (i + 1) hi).1
    omega
  obtain ⟨R, hbadR, hR, hRcard, hgeo, hmt, hmt'⟩ :=
    retained_geometry g n K Hw hK hH γ hγ m' t c ea hg θ θ' B₀
      Crem hs0 hs hθ' hθθ' hθ hB₀ hord (Nn : ℝ) δ hz0 hz1 Hord m₀ hHord hm₀
  have hCm := marks_count_bound g n K hK1 γ m' t hg.exit C₀ hC₀ Nn hlen
  obtain ⟨hbad, hcost⟩ :=
    retained_cost π hβ S rObs K Hw m hK hH x γ hγ m' t c ea ℓ u d θ' CK hCK cs Ck Cf hcs hCk
      hCf hpe hfrag R Crem hCrem hbadR hR hRcard (m₀ : ℝ) hmt hmt' Nn A hNn
      (MarksOnPathAux.stepConst g / (K : ℝ) * C₀) hCm hA hQ τ D lam hτ hD hlam hmark htail hcond
  refine ⟨m', t, c, ea, ℓ, u, R, d, hR, ?_, hgeo, fun xbar hxbar => (hcost xbar hxbar).trans hEps2⟩
  calc (R.card : ℝ) ≤ Crem * ((badSet g n θ' γ c m').card : ℝ) := hRcard
    _ ≤ Crem * _ := mul_le_mul_of_nonneg_left hbad hCrem
    _ ≤ Eps1 := hEps1

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
