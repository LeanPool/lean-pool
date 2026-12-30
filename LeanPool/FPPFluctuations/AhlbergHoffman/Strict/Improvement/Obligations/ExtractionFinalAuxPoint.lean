/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionFinalAuxLower
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionFinalAuxStep
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionFinalAuxBasic
import Mathlib.Tactic

/-!
# The pointwise argument of `extraction_final`

For one world `x` in the almost sure event of the regular pieces (`PieceFact`, `WallFact`), of
`accounting` (`AccFact`) and of the
joint cut bound (`JointFact`), the data of the coarse and irregular parts give the final data.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.ExtractionFinalAux

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The retained geometry (the list of the cells of the retained cuts). -/
def RG (E : Matrix (Fin 2) (Fin 2) ℝ) (Hord a δ : ℝ) (Nn m₀ m' : ℕ) (R : Finset ℕ)
    (z : ℕ → ℤ × ℤ) : Prop :=
  ∃ l : List (ℤ × ℤ), l = ((List.range m').filter (fun i => i ∉ R)).map z ∧ (∀ k, l.count k ≤ m₀) ∧
    l.Pairwise (fun p₁ p₂ => ∀ i : Fin 2, -Hord ≤ (E⁻¹ *ᵥ (cellCoord p₂ - cellCoord p₁)) i) ∧
    ∀ k ∈ l, -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 0 ∧ (E⁻¹ *ᵥ cellCoord k) 0 ≤ a * Nn + Hord ∧
      -Hord ≤ (E⁻¹ *ᵥ cellCoord k) 1 ∧ (E⁻¹ *ᵥ cellCoord k) 1 ≤ δ * Nn + Hord

private theorem retained_cut_geometry (π : RoadPair P g n) (x : World π.U (Bool × ℤ))
    (K Hw m S rObs : ℕ) (hKH : Hw + 1 ≤ K)
    {ze : ℤ × ℤ} (γ : grid.Walk 0 ze) (m' jn : ℕ) (hjnpos : 0 < jn)
    (hjnze : jn = ⌊abPos g n ze 0 + 1 / 2⌋₊)
    (t c ea : ℕ → ℕ) (ℓ : ℕ → Bool × ℤ) (u V : ℕ → ℤ)
    (hVdef : ∀ h, V h = wallIdx g n (γ.support.getD (c h) 0))
    (hE1 : ∀ i, i ≤ m' → exitMark g n (K : ℝ) γ (i + 1) = some (t i))
    (hT : ∀ i, i ≤ m' → terminalArcStart g n (Hw : ℝ) γ (t i) = some (ea i))
    (hC' : ∀ i, i ≤ m' → ea i ≤ c i ∧ c i ≤ t i ∧
      abDist g n (γ.support.getD (c i) 0) (γ.support.getD (t i) 0) < (Hw : ℝ) + 1)
    (hTO : ∀ i, i < m' → t i < ea (i + 1))
    (hP : ∀ i < m', abDist g n (γ.support.getD (c i) 0)
      (γ.support.getD (c (i + 1)) 0) ≤ 2 * (K : ℝ))
    (hEnds : (∀ k, k ≤ c 0 → abDist g n (γ.support.getD 0 0) (γ.support.getD k 0) ≤ 3 * (K : ℝ)) ∧
      ∀ k, c m' ≤ k → k < γ.support.length →
        abDist g n (γ.support.getD (c m') 0) (γ.support.getD k 0) ≤ 3 * (K : ℝ))
    (hM : ∀ i, i ≤ m' →
      markCut π (apOf π S rObs K Hw m) γ (t i) x = some (c i) ∧
        markWall π (apOf π S rObs K Hw m) γ (t i) x = some (ℓ i) ∧
        markCutOccurrence π (apOf π S rObs K Hw m) γ (t i) (c i) (ℓ i) x = some (u i)) :
    (∀ h ≤ m', c h < γ.support.length) ∧
    (∀ i < m', c i < c (i + 1)) ∧
    (∀ h ≤ m', (copyWalk π (gridRoad g n 0 (ℓ h)) x).val.1 (u h) = γ.support.getD (c h) 0 ∧
      (u h : ℝ) ∈ occurrenceWindow π Hw (cellOf g n (γ.support.getD (t h) 0)) (ℓ h) x) ∧
    (∀ h ≤ m', ∃ face, markFace g n (Hw : ℝ) γ (t h) = some face ∧
      ℓ h = selectedWall π (apOf π S rObs K Hw m) (cellOf g n (γ.support.getD (t h) 0)) face x) ∧
    (∀ h ≤ m', markFace g n (Hw : ℝ) γ (t h) = some Face.plusXi₁ → (ℓ h).1 = true) ∧
    (∀ i < m', ∀ k, c i ≤ k → k ≤ c (i + 1) →
      abDist g n (γ.support.getD (c i) 0) (γ.support.getD k 0) ≤ 2 * (K : ℝ)) ∧
    (∀ i < m', |V (i + 1) - V i| ≤ ((3 * K : ℕ) : ℤ)) ∧
    |V 0| ≤ ((3 * K : ℕ) : ℤ) ∧ |V m' - (jn : ℤ)| ≤ ((3 * K : ℕ) : ℤ) := by
  -- the marks and the cuts
  have hlenT : ∀ h ≤ m', t h < γ.support.length := by
    intro h hh
    obtain ⟨_, _, _, hlen, _⟩ := exitMark_succ_spec g n (K : ℝ) γ (hE1 h hh)
    exact hlen
  have hlenC : ∀ h ≤ m', c h < γ.support.length := fun h hh =>
    lt_of_le_of_lt (hC' h hh).2.1 (hlenT h hh)
  have hcc : ∀ i < m', c i < c (i + 1) := by
    intro i hi
    have h1 := (hC' i hi.le).2.1
    have h2 := hTO i hi
    have h3 := (hC' (i + 1) hi).1
    omega
  have hocc : ∀ h ≤ m', (copyWalk π (gridRoad g n 0 (ℓ h)) x).val.1 (u h) = γ.support.getD (c h) 0 ∧
      (u h : ℝ) ∈ occurrenceWindow π Hw (cellOf g n (γ.support.getD (t h) 0)) (ℓ h) x := fun h hh =>
    occ_spec π (apOf π S rObs K Hw m) γ (t h) (c h) (ℓ h) x (u h) (hM h hh).2.2
  have hlab : ∀ h ≤ m', ∃ face, markFace g n (Hw : ℝ) γ (t h) = some face ∧
      ℓ h = selectedWall π (apOf π S rObs K Hw m) (cellOf g n (γ.support.getD (t h) 0)) face x :=
        fun h hh =>
    markWall_spec π (apOf π S rObs K Hw m) γ (t h) x (ℓ h) (hM h hh).2.1
  have hltrue : ∀ h ≤ m', markFace g n (Hw : ℝ) γ (t h) = some Face.plusXi₁ → (ℓ h).1 = true := by
    intro h hh hf
    obtain ⟨face, hface, hl⟩ := hlab h hh
    rw [hf] at hface
    obtain rfl := Option.some.inj hface
    rw [hl]
    exact selectedWall_plus π _ _ x
  have hdist : ∀ i < m', ∀ k, c i ≤ k → k ≤ c (i + 1) →
      abDist g n (γ.support.getD (c i) 0) (γ.support.getD k 0) ≤ 2 * (K : ℝ) := fun i hi =>
    piece_dist_le K Hw hKH γ i (t i) (t (i + 1)) (ea i) (c i) (c (i + 1)) (hE1 i hi.le) (hE1 (i +
      1) hi)
      (hT i hi.le) (hC' i hi.le) (hC' (i + 1) hi).2.1 (hP i hi)
  -- the integer walk of the wall indices and its jumps
  have hjump : ∀ i < m', |V (i + 1) - V i| ≤ ((3 * K : ℕ) : ℤ) := by
    intro i hi
    rw [hVdef, hVdef]
    unfold wallIdx
    refine floor_half_diff ?_
    have h1 := abPos_diff_le (g := g) (n := n) (γ.support.getD (c i) 0) (γ.support.getD (c (i + 1))
      0) 0
    have h2 := hP i hi
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    push_cast
    exact h1.trans (h2.trans (by linarith))
  have h0V : |V 0| ≤ ((3 * K : ℕ) : ℤ) := by
    rw [hVdef]
    have h1 := hEnds.1 (c 0) le_rfl
    rw [getD_zero] at h1
    have h2 := abPos_diff_le (g := g) (n := n) (0 : ℤ × ℤ) (γ.support.getD (c 0) 0) 0
    have h3 : |wallIdx g n (γ.support.getD (c 0) 0) - ⌊abPos g n (0 : ℤ × ℤ) 0 + 1 / 2⌋| ≤
      ((3 * K : ℕ) : ℤ) :=
      floor_half_diff (by push_cast; exact h2.trans h1)
    rw [abPos_zero] at h3
    have h4 : ⌊(0 : ℝ) + 1 / 2⌋ = 0 := by
      rw [Int.floor_eq_iff]; norm_num
    rw [h4] at h3
    simpa using h3
  have hjnz : (jn : ℤ) = ⌊abPos g n ze 0 + 1 / 2⌋ := by
    have h1 : 0 < ⌊abPos g n ze 0 + 1 / 2⌋₊ := hjnze ▸ hjnpos
    have h2 : 1 ≤ abPos g n ze 0 + 1 / 2 := Nat.floor_pos.1 h1
    rw [hjnze]
    exact Int.natCast_floor_eq_floor (by linarith)
  have hmV : |V m' - (jn : ℤ)| ≤ ((3 * K : ℕ) : ℤ) := by
    rw [hVdef, hjnz]
    have h1 := hEnds.2 (γ.support.length - 1) (by have := hlenC m' le_rfl; omega) (by
      have := hlenC m' le_rfl; omega)
    rw [getD_last] at h1
    have h2 := abPos_diff_le (g := g) (n := n) (γ.support.getD (c m') 0) ze 0
    have h3 : |⌊abPos g n ze 0 + 1 / 2⌋ - wallIdx g n (γ.support.getD (c m') 0)| ≤ ((3 * K : ℕ) :
      ℤ) :=
      floor_half_diff (by push_cast; exact h2.trans h1)
    rw [abs_sub_comm]
    exact h3
  exact ⟨hlenC, hcc, hocc, hlab, hltrue, hdist, hjump, h0V, hmV⟩

private theorem retained_cut_data (π : RoadPair P g n) (x : World π.U (Bool × ℤ))
    (Hw m' : ℕ) {ze : ℤ × ℤ} (γ : grid.Walk 0 ze) (t : ℕ → ℕ) (ℓ : ℕ → Bool × ℤ)
    (u V kr : ℕ → ℤ) (G : Finset ℕ) :
    let window h := occurrenceWindow π Hw (cellOf g n (γ.support.getD (t h) 0)) (ℓ h) x
    let clockError h (v : ℝ) := |(copyWalk π (gridRoad g n 0 (ℓ h)) x).val.2 v -
      (copyWalk π (gridRoad g n 0 (ℓ h)) x).val.2 (u h : ℝ)|
    (∀ h ≤ m', (u h : ℝ) ∈ window h) →
    (∀ i ∈ G, i + 1 ∈ G → kr (i + 1) = kr i) →
    (∀ i ∈ G, wallCenter π 0 (V i) (kr i) x ∈ window i ∧
      clockError i (wallCenter π 0 (V i) (kr i) x) ≤ 3 ∧
      wallCenter π 0 (V (i + 1)) (kr i) x ∈ window (i + 1) ∧
      clockError (i + 1) (wallCenter π 0 (V (i + 1)) (kr i) x) ≤ 3) →
    ∃ xbar : ℕ → ℝ, (∀ i ∈ G, xbar i = wallCenter π 0 (V i) (kr i) x) ∧
      (∀ i ∈ G, xbar (i + 1) = wallCenter π 0 (V (i + 1)) (kr i) x) ∧
      (∀ h ≤ m', xbar h ∈ window h) ∧ (∀ h ≤ m', clockError h (xbar h) ≤ 3) := by
  intro window clockError hOcc hNext hGood
  let xbar (h : ℕ) : ℝ :=
    if h ∈ G then wallCenter π 0 (V h) (kr h) x
    else if 1 ≤ h ∧ h - 1 ∈ G then wallCenter π 0 (V h) (kr (h - 1)) x else (u h : ℝ)
  have hxG0 (i : ℕ) (hi : i ∈ G) : xbar i = wallCenter π 0 (V i) (kr i) x := by
    simp only [xbar, hi, ↓reduceIte]
  have hxG1 (i : ℕ) (hi : i ∈ G) : xbar (i + 1) = wallCenter π 0 (V (i + 1)) (kr i) x := by
    by_cases h : i + 1 ∈ G
    · rw [hxG0 (i + 1) h, hNext i hi h]
    · simp [xbar, h, hi]
  have hx (h : ℕ) (hh : h ≤ m') : xbar h ∈ window h ∧ clockError h (xbar h) ≤ 3 := by
    by_cases h1 : h ∈ G
    · rw [hxG0 h h1]
      exact ⟨(hGood h h1).1, (hGood h h1).2.1⟩
    · by_cases h2 : 1 ≤ h ∧ h - 1 ∈ G
      · obtain ⟨i, rfl⟩ : ∃ i, h = i + 1 := ⟨h - 1, by omega⟩
        have hi : i ∈ G := by simpa using h2.2
        rw [hxG1 i hi]
        exact (hGood i hi).2.2
      · simp only [xbar, h1, h2, ↓reduceIte]
        exact ⟨hOcc h hh, by simp [clockError]⟩
  exact ⟨xbar, hxG0, hxG1, fun h hh => (hx h hh).1, fun h hh => (hx h hh).2⟩

private theorem pointwise_hUcard {μ : PlaneNorm} {f : FlatFace μ} (_g : RoadGeometry f) (_n : ℕ+)
    (K _Hw _Nn jn : ℕ) (_ze : ℤ × ℤ) (m' : ℕ) (R Irr : Finset ℕ) (V : ℕ → ℤ) (I : Finset ℕ) :
    let G : Finset ℕ := Finset.range m' \ (R ∪ I)
    ∀
      (_hGprop : ∀ i ∈ G, i ∉ Irr ∧ (1 : ℤ) ≤ V (i + (1 : ℕ)) - V i ∧ V (i + (1 : ℕ)) - V i ≤ (↑((2
          : ℕ) * K + (3 : ℕ)) : ℤ) ∧ (0 : ℤ) ≤ V i ∧ V (i + (1 : ℕ)) ≤ (↑jn : ℤ))
      (_hGinc : ∀ i ∈ G, ∀ i' ∈ G, i < i' → V (i + (1 : ℕ)) ≤ V i')
      (_hsepG : ∀ i ∈ G, ∀ i' ∈ G, i < i' → (V i).toNat + (V (i + (1 : ℕ)) - V i).toNat ≤ (V
          i').toNat),
    let U : Finset ℕ := G.biUnion fun (i : ℕ) ↦ Finset.Ico (V i).toNat ((V i).toNat + (V (i + (1 :
        ℕ)) - V i).toNat)
    ∀
      (_hU : U = G.biUnion fun (i : ℕ) ↦ Finset.Ico (V i).toNat ((V i).toNat + (V (i + (1 : ℕ)) -
          V i).toNat)),
    U.card = ∑ i ∈ G, (V (i + (1 : ℕ)) - V i).toNat := by
  intro G hGprop hGinc hsepG U hU
  rw [hU, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ => by simp
  · intro i hi i' hi' hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine Finset.disjoint_left.2 fun j hj hj' => ?_
      have h1 := Finset.mem_Ico.1 hj
      have h2 := Finset.mem_Ico.1 hj'
      have h3 := hsepG i hi i' hi' hlt
      omega
    · refine Finset.disjoint_left.2 fun j hj hj' => ?_
      have h1 := Finset.mem_Ico.1 hj
      have h2 := Finset.mem_Ico.1 hj'
      have h3 := hsepG i' hi' i hi hgt
      omega

private theorem pointwise_part2 {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm}
    {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (x : World π.U (Bool × ℤ))
    (K Hw : ℕ) (e₁ e₂ e₃ : ℝ) (Nn : ℕ) (_hNn : (0 : ℕ) < Nn)
    (_he₃ : lam K * (|e₁| + |e₂|) * (↑Nn : ℝ) + (2 : ℝ) * lam K ≤ e₃ * (↑Nn : ℝ)) {ze : ℤ × ℤ}
    (γ : grid.Walk (0 : ℤ × ℤ) ze) (m' : ℕ) (t c : ℕ → ℕ) (ℓ : ℕ → Bool × ℤ) (u : ℕ → ℤ)
    (R : Finset ℕ)
    (hRC : ∀ (xbar : ℕ → ℝ), (∀ i ≤ m', xbar i ∈ occurrenceWindow π Hw (cellOf g n (γ.support.getD
        (t i) (0 : ℤ × ℤ))) (ℓ i) x) → ∑ i ∈ Finset.range m' \ R, pieceCost π γ (c i) (c (i + (1 :
        ℕ))) (ℓ i) (ℓ (i + (1 : ℕ))) x (↑(u i) : ℝ) (↑(u (i + (1 : ℕ))) : ℝ) (xbar i) (xbar (i +
        (1 : ℕ))) ≤ e₁ * (↑Nn : ℝ)) (xbar : ℕ → ℝ)
    (hxwin : ∀ h ≤ m', xbar h ∈ (fun (h : ℕ) ↦ occurrenceWindow π Hw (cellOf g n (γ.support.getD
        (t h) (0 : ℤ × ℤ))) (ℓ h) x) h) (cost : ℕ → ℝ)
    (hcost : ∀ (i : ℕ), cost i = pieceCost π γ (c i) (c (i + (1 : ℕ))) (ℓ i) (ℓ (i + (1 : ℕ))) x
        (↑(u i) : ℝ) (↑(u (i + (1 : ℕ))) : ℝ) (xbar i) (xbar (i + (1 : ℕ))))
    (hNnR : (0 : ℝ) < (↑Nn : ℝ)) (hek : |e₁| + |e₂| ≤ e₃) :
    ∑ i ∈ Finset.range m' \ R, cost i ≤ e₃ * (↑Nn : ℝ) := by
  have h := hRC xbar hxwin
  have h2 : ∑ i ∈ Finset.range m' \ R, cost i = ∑ i ∈ Finset.range m' \ R,
      pieceCost π γ (c i) (c (i + 1)) (ℓ i) (ℓ (i + 1)) x (u i : ℝ) (u (i + 1) : ℝ) (xbar i)
        (xbar (i + 1)) :=
    Finset.sum_congr rfl fun i _ => hcost i
  rw [h2]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hNnR.le)
  have := abs_nonneg e₂
  linarith [le_abs_self e₁]

private theorem pointwise_part3 {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+}
    (K Hw : ℕ) (η cmin c₀ : ℝ)
    (hcmin : cmin + (((2 : ℝ) * (↑K : ℝ) + (5 : ℝ)) * ((3 : ℝ) * (↑K : ℝ) + (2 : ℝ)) / (8 : ℝ) +
        (3 : ℝ)) * η ≤ c₀ / (2 : ℝ)) (e₃ : ℝ) (Nn jn : ℕ) (_hNn : (0 : ℕ) < Nn)
    (hjn : c₀ * (↑Nn : ℝ) ≤ (↑jn : ℝ)) (he₃' : e₃ ≤ c₀ / (2 : ℝ)) {ze : ℤ × ℤ}
    (hjnze : jn = ⌊abPos g n ze (0 : Fin (2 : ℕ)) + (1 / 2 : ℝ)⌋₊) (m' : ℕ) (R Irr : Finset ℕ)
    (V : ℕ → ℤ) (I : Finset ℕ) :
    let G : Finset ℕ := Finset.range m' \ (R ∪ I)
    ∀
      (_hGprop : ∀ i ∈ G, i ∉ Irr ∧ (1 : ℤ) ≤ V (i + (1 : ℕ)) - V i ∧ V (i + (1 : ℕ)) - V i ≤ (↑((2
          : ℕ) * K + (3 : ℕ)) : ℤ) ∧ (0 : ℤ) ≤ V i ∧ V (i + (1 : ℕ)) ≤ (↑jn : ℤ))
      (_hGinc : ∀ i ∈ G, ∀ i' ∈ G, i < i' → V (i + (1 : ℕ)) ≤ V i')
      (_hsepG : ∀ i ∈ G, ∀ i' ∈ G, i < i' → (V i).toNat + (V (i + (1 : ℕ)) - V i).toNat ≤ (V
          i').toNat) (_hNnR : (0 : ℝ) < (↑Nn : ℝ)),
    let U : Finset ℕ := G.biUnion fun (i : ℕ) ↦ Finset.Ico (V i).toNat ((V i).toNat + (V (i + (1 :
        ℕ)) - V i).toNat)
    ∀
      (_hom : (↑(Finset.range jn \ U).card : ℝ) ≤ ((((2 : ℝ) * (↑K : ℝ) + (5 : ℝ)) * ((3 : ℝ) *
          (↑K : ℝ) + (2 : ℝ)) / (8 : ℝ) + (3 : ℝ)) * η + e₃) * (↑Nn : ℝ))
      (_hU : U = G.biUnion fun (i : ℕ) ↦ Finset.Ico (V i).toNat ((V i).toNat + (V (i + (1 : ℕ)) -
          V i).toNat)),
    cmin * (↑Nn : ℝ) ≤ (↑(∑ i ∈ Finset.range m' \ (R ∪ I), (fun (i : ℕ) ↦ (V (i + (1 : ℕ)) - V
        i).toNat) i) : ℝ) := by
  intro G hGprop hGinc hsepG hNnR U hom hU
  have hUsub : U ⊆ Finset.range jn := by
    intro j hj
    obtain ⟨i, hi, hji⟩ := Finset.mem_biUnion.1 hj
    obtain ⟨hnI, h1, h2, h0V', hjnV⟩ := hGprop i hi
    have := Finset.mem_Ico.1 hji
    rw [Finset.mem_range]
    omega
  have hUcard : U.card = ∑ i ∈ G, (V (i + 1) - V i).toNat := by
    exact pointwise_hUcard g n K Hw Nn jn ze m' R Irr V I hGprop hGinc hsepG hU
  have hsum : (Finset.range jn \ U).card + ∑ i ∈ G, (V (i + 1) - V i).toNat = jn := by
    rw [← hUcard]
    exact (Finset.card_sdiff_add_card_eq_card hUsub).trans (Finset.card_range jn)
  have hsumR : (((Finset.range jn \ U).card : ℕ) : ℝ) + ((∑ i ∈ G, (V (i + 1) - V i).toNat : ℕ) :
    ℝ) = jn := by
    exact_mod_cast hsum
  change cmin * (Nn : ℝ) ≤ ((∑ i ∈ G, (V (i + 1) - V i).toNat : ℕ) : ℝ)
  have hcm : cmin + ((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) * η + e₃ ≤ c₀ := by linarith
  have := mul_le_mul_of_nonneg_right hcm hNnR.le
  nlinarith [hom, hjn, hsumR]

private theorem pointwise_part4 {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm}
    {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (x : World π.U (Bool × ℤ))
    (_K _Hw _Nn _jn : ℕ) {ze : ℤ × ℤ} (γ : grid.Walk (0 : ℤ × ℤ) ze) (m' : ℕ) (c : ℕ → ℕ)
    (ℓ : ℕ → Bool × ℤ) (u : ℕ → ℤ) (R _Irr : Finset ℕ) (kr V : ℕ → ℤ) (I : Finset ℕ) :
    let G : Finset ℕ := Finset.range m' \ (R ∪ I)
    ∀ (xbar : ℕ → ℝ) (_hxG0 : ∀ i ∈ G, xbar i = wallCenter π (0 : ℝ) (V i) (kr i) x)
      (_hxG1 : ∀ i ∈ G, xbar (i + (1 : ℕ)) = wallCenter π (0 : ℝ) (V (i + (1 : ℕ))) (kr i) x)
      (cost : ℕ → ℝ)
      (_hcost : ∀ (i : ℕ), cost i = pieceCost π γ (c i) (c (i + (1 : ℕ))) (ℓ i) (ℓ (i + (1 : ℕ)))
          x (↑(u i) : ℝ) (↑(u (i + (1 : ℕ))) : ℝ) (xbar i) (xbar (i + (1 : ℕ)))) (i : ℕ)
      (_hi : i ∈ Finset.range m' \ (R ∪ I)) (_h1 : (1 : ℤ) ≤ V (i + (1 : ℕ)) - V i)
      (_h0V' : (0 : ℤ) ≤ V i) (q' : ℕ) (_hv : V (i + (1 : ℕ)) = V i + (↑q' : ℤ))
      (_hl : ∑ ν ∈ Finset.range q', link π (0 : ℝ) (V i + (↑ν : ℤ)) (kr i) x ≤ (↑(π.value *
          pieceCost π γ (c i) (c (i + (1 : ℕ))) (ℓ i) (ℓ (i + (1 : ℕ))) x (↑(u i) : ℝ) (↑(u (i +
          (1 : ℕ))) : ℝ) (wallCenter π (0 : ℝ) (V i) (kr i) x) (wallCenter π (0 : ℝ) (V (i + (1 :
          ℕ))) (kr i) x)) : EReal)) (_hqq : (V (i + (1 : ℕ)) - V i).toNat = q')
      (_hvi : (↑(V i).toNat : ℤ) = V i),
    ∑ ν ∈ Finset.range ((fun (i : ℕ) ↦ (V (i + (1 : ℕ)) - V i).toNat) i), link π (0 : ℝ) (↑((fun
        (i : ℕ) ↦ (V i).toNat) i + ν) : ℤ) (kr i) x ≤ (↑(π.value * cost i) : EReal) := by
  intro G xbar hxG0 hxG1 cost hcost i hi h1 h0V' q' hv hl hqq hvi
  change ∑ ν ∈ Finset.range (V (i + 1) - V i).toNat,
    link π 0 (((V i).toNat + ν : ℕ) : ℤ) (kr i) x ≤ ((π.value * cost i : ℝ) : EReal)
  rw [hqq, hcost, hxG0 i hi, hxG1 i hi]
  have : ∀ ν : ℕ, (((V i).toNat + ν : ℕ) : ℤ) = V i + (ν : ℤ) := fun ν => by rw [Nat.cast_add,
    hvi]
  simp only [this]
  exact hl

private theorem pointwise_part5 {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+}
    (K Hw : ℕ) (ϱ η : ℝ) (hη : (0 : ℝ) < η) (e₁ e₂ e₃ : ℝ) (Nn jn : ℕ) (_hNn : (0 : ℕ) < Nn)
    (_he₃ : lam K * (|e₁| + |e₂|) * (↑Nn : ℝ) + (2 : ℝ) * lam K ≤ e₃ * (↑Nn : ℝ)) {ze : ℤ × ℤ}
    (γ : grid.Walk (0 : ℤ × ℤ) ze) (m' : ℕ) (t c : ℕ → ℕ) (rf : ℕ) (R Irr : Finset ℕ)
    (kf kr : ℕ → ℤ) (aa : ℕ → ℕ)
    (hkf : (↑(|kf (0 : ℕ)| + ∑ i ∈ Finset.range (rf + (1 : ℕ)), |kf (i + (1 : ℕ)) - kf i|) : ℝ) ≤
        ((3 : ℝ) * η + e₂) * (↑Nn : ℝ))
    (hReg : ∀ i < m', i ∉ Irr → markFace g n (↑Hw : ℝ) γ (t i) = some Face.plusXi₁ ∧ markFace g n
        (↑Hw : ℝ) γ (t (i + (1 : ℕ))) = some Face.plusXi₁ ∧ aa i ≤ rf + (1 : ℕ) ∧ kr i = kf (aa i)
        ∧ (∀ (k : ℕ), c i ≤ k → k ≤ c (i + (1 : ℕ)) → |uyCoord g (((1 : ℝ) / (↑(↑n : ℕ) : ℝ)) •
        toPlane (γ.support.getD k (0 : ℤ × ℤ))) (1 : Fin (2 : ℕ)) - rowHeight g (kr i)| ≤
        bandWidth g / (2 : ℝ)) ∧ (∀ (k k' : ℕ), c i ≤ k → k ≤ k' → k' ≤ c (i + (1 : ℕ)) → abPos g
        n (γ.support.getD k (0 : ℤ × ℤ)) (0 : Fin (2 : ℕ)) - (4 : ℝ) * ϱ ≤ abPos g n
        (γ.support.getD k' (0 : ℤ × ℤ)) (0 : Fin (2 : ℕ))) ∧ (↑K : ℝ) - (2 : ℝ) * (↑Hw : ℝ) ≤
        abPos g n (γ.support.getD (c (i + (1 : ℕ))) (0 : ℤ × ℤ)) (0 : Fin (2 : ℕ)) - abPos g n
        (γ.support.getD (c i) (0 : ℤ × ℤ)) (0 : Fin (2 : ℕ))) (V : ℕ → ℤ) (I : Finset ℕ) :
    let G : Finset ℕ := Finset.range m' \ (R ∪ I)
    ∀
      (_hGprop : ∀ i ∈ G, i ∉ Irr ∧ (1 : ℤ) ≤ V (i + (1 : ℕ)) - V i ∧ V (i + (1 : ℕ)) - V i ≤
          (↑((2 : ℕ) * K + (3 : ℕ)) : ℤ) ∧ (0 : ℤ) ≤ V i ∧ V (i + (1 : ℕ)) ≤ (↑jn : ℤ))
      (_hGmem : ∀ i ∈ G, i < m' ∧ i ∉ R ∧ i ∉ I) (_hNnR : (0 : ℝ) < (↑Nn : ℝ))
      (_hek : |e₁| + |e₂| ≤ e₃),
    (↑(|(fun (j : ℕ) ↦ kf (heldIdx G (fun (i : ℕ) ↦ (V i).toNat) aa j)) (0 : ℕ)| + ∑ i ∈
        Finset.Ico (1 : ℕ) jn, |(fun (j : ℕ) ↦ kf (heldIdx G (fun (i : ℕ) ↦ (V i).toNat) aa j)) i
        - (fun (j : ℕ) ↦ kf (heldIdx G (fun (i : ℕ) ↦ (V i).toNat) aa j)) (i - (1 : ℕ))|) : ℝ) ≤
        ((((2 : ℝ) * (↑K : ℝ) + (5 : ℝ)) * ((3 : ℝ) * (↑K : ℝ) + (2 : ℝ)) / (8 : ℝ) + (3 : ℝ)) * η
        + e₃) * (↑Nn : ℝ) := by
  intro G hGprop hGmem hNnR hek
  have hA := rows_variation kf (heldIdx G (fun i => (V i).toNat) aa) (heldIdx_mono _ _ _) (rf + 1)
    (heldIdx_le G _ aa (rf + 1) (fun i hi => (hReg i (hGmem i hi).1 (hGprop i hi).1).2.2.1)) jn
  have hA' := Int.cast_le (R := ℝ) |>.2 hA
  have h3 : (3 : ℝ) ≤ (2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3 := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    nlinarith
  have h4 : (3 * η + e₂) * (Nn : ℝ) ≤ (((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) * η + e₃)
    * (Nn : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ hNnR.le
    have := abs_nonneg e₁
    have := le_abs_self e₂
    nlinarith
  exact hA'.trans (hkf.trans h4)

private theorem pointwise_part6 {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+}
    (K Hw : ℕ) (ϱ : ℝ) (_Nn jn : ℕ) {ze : ℤ × ℤ} (γ : grid.Walk (0 : ℤ × ℤ) ze)
    (hjnze : jn = ⌊abPos g n ze (0 : Fin (2 : ℕ)) + (1 / 2 : ℝ)⌋₊) (m' : ℕ) (t c : ℕ → ℕ) (rf : ℕ)
    (R Irr : Finset ℕ) (kf kr : ℕ → ℤ) (aa : ℕ → ℕ)
    (hReg : ∀ i < m', i ∉ Irr → markFace g n (↑Hw : ℝ) γ (t i) = some Face.plusXi₁ ∧ markFace g n
        (↑Hw : ℝ) γ (t (i + (1 : ℕ))) = some Face.plusXi₁ ∧ aa i ≤ rf + (1 : ℕ) ∧ kr i = kf (aa i)
        ∧ (∀ (k : ℕ), c i ≤ k → k ≤ c (i + (1 : ℕ)) → |uyCoord g (((1 : ℝ) / (↑(↑n : ℕ) : ℝ)) •
        toPlane (γ.support.getD k (0 : ℤ × ℤ))) (1 : Fin (2 : ℕ)) - rowHeight g (kr i)| ≤
        bandWidth g / (2 : ℝ)) ∧ (∀ (k k' : ℕ), c i ≤ k → k ≤ k' → k' ≤ c (i + (1 : ℕ)) → abPos g
        n (γ.support.getD k (0 : ℤ × ℤ)) (0 : Fin (2 : ℕ)) - (4 : ℝ) * ϱ ≤ abPos g n
        (γ.support.getD k' (0 : ℤ × ℤ)) (0 : Fin (2 : ℕ))) ∧ (↑K : ℝ) - (2 : ℝ) * (↑Hw : ℝ) ≤
        abPos g n (γ.support.getD (c (i + (1 : ℕ))) (0 : ℤ × ℤ)) (0 : Fin (2 : ℕ)) - abPos g n
        (γ.support.getD (c i) (0 : ℤ × ℤ)) (0 : Fin (2 : ℕ)))
    (_hAA : ∀ (i i' : ℕ), i < i' → i' < m' → i ∉ Irr → i' ∉ Irr → aa i ≤ aa i') (V : ℕ → ℤ)
    (I : Finset ℕ) :
    let G : Finset ℕ := Finset.range m' \ (R ∪ I)
    ∀
      (_hGprop : ∀ i ∈ G, i ∉ Irr ∧ (1 : ℤ) ≤ V (i + (1 : ℕ)) - V i ∧ V (i + (1 : ℕ)) - V i ≤ (↑((2
          : ℕ) * K + (3 : ℕ)) : ℤ) ∧ (0 : ℤ) ≤ V i ∧ V (i + (1 : ℕ)) ≤ (↑jn : ℤ))
      (_hGinc : ∀ i ∈ G, ∀ i' ∈ G, i < i' → V (i + (1 : ℕ)) ≤ V i')
      (_hGmem : ∀ i ∈ G, i < m' ∧ i ∉ R ∧ i ∉ I)
      (_hsepG : ∀ i ∈ G, ∀ i' ∈ G, i < i' → (V i).toNat + (V (i + (1 : ℕ)) - V i).toNat ≤ (V
          i').toNat) (_hmonoG : ∀ i ∈ G, ∀ i' ∈ G, i ≤ i' → aa i ≤ aa i') (i : ℕ)
      (_hi : i ∈ Finset.range m' \ (R ∪ I)) (_hi' : i < m') (_hnI : i ∉ Irr)
      (_h1 : (1 : ℤ) ≤ V (i + (1 : ℕ)) - V i) (_h0V' : (0 : ℤ) ≤ V i)
      (_hjnV : V (i + (1 : ℕ)) ≤ (↑jn : ℤ)) (q' : ℕ) (_hv : V (i + (1 : ℕ)) = V i + (↑q' : ℤ))
      (_hqq : (V (i + (1 : ℕ)) - V i).toNat = q') (_hvi : (↑(V i).toNat : ℤ) = V i),
    ∀ ν < (fun (i : ℕ) ↦ (V (i + (1 : ℕ)) - V i).toNat) i, (fun (i : ℕ) ↦ (V i).toNat) i + ν < jn
        ∧ (fun (j : ℕ) ↦ kf (heldIdx G (fun (i : ℕ) ↦ (V i).toNat) aa j)) ((fun (i : ℕ) ↦ (V
        i).toNat) i + ν) = kr i := by
  intro G hGprop hGinc hGmem hsepG hmonoG i hi hi' hnI h1 h0V' hjnV q' hv hqq hvi
  · intro ν hν
    have hν' : ν < (V (i + 1) - V i).toNat := hν
    have hlt : (V i).toNat + ν < jn := by omega
    refine ⟨hlt, ?_⟩
    change kf (heldIdx G (fun i => (V i).toNat) aa ((V i).toNat + ν)) = kr i
    rw [heldIdx_eq G (fun i => (V i).toNat) (fun i => (V (i + 1) - V i).toNat) aa hsepG hmonoG hi
      hν]
    exact ((hReg i hi' hnI).2.2.2.1).symm

private theorem pointwise_part7 {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm}
    {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (x : World π.U (Bool × ℤ))
    (K Hw m S rObs : ℕ) (hK1 : (1 : ℕ) ≤ K) (hKH : Hw + (1 : ℕ) ≤ K) (ϱ η cmin c₀ a Hord δ : ℝ)
    (m₀ : ℕ) (E : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) ℝ) (cS C : ℝ) (hC : C ≤ cS)
    (hη : (0 : ℝ) < η)
    (hcmin : cmin + (((2 : ℝ) * (↑K : ℝ) + (5 : ℝ)) * ((3 : ℝ) * (↑K : ℝ) + (2 : ℝ)) / (8 : ℝ) +
        (3 : ℝ)) * η ≤ c₀ / (2 : ℝ)) (e₁ e₂ e₃ : ℝ) (Nn jn : ℕ) (hNn : (0 : ℕ) < Nn)
    (hjn : c₀ * (↑Nn : ℝ) ≤ (↑jn : ℝ))
    (he₃ : lam K * (|e₁| + |e₂|) * (↑Nn : ℝ) + (2 : ℝ) * lam K ≤ e₃ * (↑Nn : ℝ))
    (he₃' : e₃ ≤ c₀ / (2 : ℝ)) (hPiece : PieceFact π x ϱ K Hw) (hWall : WallFact π x)
    (hAcc : AccFact π x S rObs K C) (hJ : JointFact π x S rObs K Hw m) {ze : ℤ × ℤ}
    (γ : grid.Walk (0 : ℤ × ℤ) ze) (hjnze : jn = ⌊abPos g n ze (0 : Fin (2 : ℕ)) + (1 / 2 : ℝ)⌋₊)
    (m' : ℕ) (t c ea : ℕ → ℕ) (ℓ : ℕ → Bool × ℤ) (u : ℕ → ℤ) (rf : ℕ) (R Irr : Finset ℕ)
    (kf kr : ℕ → ℤ) (aa : ℕ → ℕ)
    (hE1 : ∀ i ≤ m', exitMark g n (↑K : ℝ) γ (i + (1 : ℕ)) = some (t i))
    (hT : ∀ i ≤ m', terminalArcStart g n (↑Hw : ℝ) γ (t i) = some (ea i))
    (hC' : ∀ i ≤ m', ea i ≤ c i ∧ c i ≤ t i ∧ abDist g n (γ.support.getD (c i) (0 : ℤ × ℤ))
        (γ.support.getD (t i) (0 : ℤ × ℤ)) < (↑Hw : ℝ) + (1 : ℝ))
    (hTO : ∀ i < m', t i < ea (i + (1 : ℕ)))
    (hP : ∀ i < m', (↑K : ℝ) / (2 : ℝ) ≤ abDist g n (γ.support.getD (c i) (0 : ℤ × ℤ))
        (γ.support.getD (c (i + (1 : ℕ))) (0 : ℤ × ℤ)) ∧ abDist g n (γ.support.getD (c i) (0 : ℤ ×
        ℤ)) (γ.support.getD (c (i + (1 : ℕ))) (0 : ℤ × ℤ)) ≤ (2 : ℝ) * (↑K : ℝ) ∧ ∀ (k : ℕ), c i ≤
        k → k ≤ c (i + (1 : ℕ)) → abDist g n (γ.support.getD (c i) (0 : ℤ × ℤ)) (γ.support.getD k
        (0 : ℤ × ℤ)) ≤ (3 : ℝ) * (↑K : ℝ))
    (hEnds : (∀ k ≤ c (0 : ℕ), abDist g n (γ.support.getD (0 : ℕ) (0 : ℤ × ℤ)) (γ.support.getD k
        (0 : ℤ × ℤ)) ≤ (3 : ℝ) * (↑K : ℝ)) ∧ ∀ (k : ℕ), c m' ≤ k → k < γ.support.length → abDist g
        n (γ.support.getD (c m') (0 : ℤ × ℤ)) (γ.support.getD k (0 : ℤ × ℤ)) ≤ (3 : ℝ) * (↑K : ℝ))
    (hM : ∀ i ≤ m', markCut π (apOf π S rObs K Hw m) γ (t i) x = some (c i) ∧ markWall π (apOf π S
        rObs K Hw m) γ (t i) x = some (ℓ i) ∧ markCutOccurrence π (apOf π S rObs K Hw m) γ (t i)
        (c i) (ℓ i) x = some (u i)) (hR : R ⊆ Finset.range m' ∧ (↑R.card : ℝ) ≤ e₁ * (↑Nn : ℝ))
    (hRG : RG E Hord a δ Nn m₀ m' R fun (i : ℕ) ↦ cellOf g n (γ.support.getD (c i) (0 : ℤ × ℤ)))
    (hRC : ∀ (xbar : ℕ → ℝ), (∀ i ≤ m', xbar i ∈ occurrenceWindow π Hw (cellOf g n (γ.support.getD
        (t i) (0 : ℤ × ℤ))) (ℓ i) x) → ∑ i ∈ Finset.range m' \ R, pieceCost π γ (c i) (c (i + (1 :
        ℕ))) (ℓ i) (ℓ (i + (1 : ℕ))) x (↑(u i) : ℝ) (↑(u (i + (1 : ℕ))) : ℝ) (xbar i) (xbar (i +
        (1 : ℕ))) ≤ e₁ * (↑Nn : ℝ)) (hIrr1 : Irr ⊆ Finset.range m')
    (hIrr2 : (↑Irr.card : ℝ) ≤ (η / (8 : ℝ) + e₂) * (↑Nn : ℝ))
    (hkf : (↑(|kf (0 : ℕ)| + ∑ i ∈ Finset.range (rf + (1 : ℕ)), |kf (i + (1 : ℕ)) - kf i|) : ℝ) ≤
        ((3 : ℝ) * η + e₂) * (↑Nn : ℝ))
    (hReg : ∀ i < m', i ∉ Irr → markFace g n (↑Hw : ℝ) γ (t i) = some Face.plusXi₁ ∧ markFace g n
        (↑Hw : ℝ) γ (t (i + (1 : ℕ))) = some Face.plusXi₁ ∧ aa i ≤ rf + (1 : ℕ) ∧ kr i = kf (aa i)
        ∧ (∀ (k : ℕ), c i ≤ k → k ≤ c (i + (1 : ℕ)) → |uyCoord g (((1 : ℝ) / (↑(↑n : ℕ) : ℝ)) •
        toPlane (γ.support.getD k (0 : ℤ × ℤ))) (1 : Fin (2 : ℕ)) - rowHeight g (kr i)| ≤
        bandWidth g / (2 : ℝ)) ∧ (∀ (k k' : ℕ), c i ≤ k → k ≤ k' → k' ≤ c (i + (1 : ℕ)) → abPos g
        n (γ.support.getD k (0 : ℤ × ℤ)) (0 : Fin (2 : ℕ)) - (4 : ℝ) * ϱ ≤ abPos g n
        (γ.support.getD k' (0 : ℤ × ℤ)) (0 : Fin (2 : ℕ))) ∧ (↑K : ℝ) - (2 : ℝ) * (↑Hw : ℝ) ≤
        abPos g n (γ.support.getD (c (i + (1 : ℕ))) (0 : ℤ × ℤ)) (0 : Fin (2 : ℕ)) - abPos g n
        (γ.support.getD (c i) (0 : ℤ × ℤ)) (0 : Fin (2 : ℕ)))
    (hAA : ∀ (i i' : ℕ), i < i' → i' < m' → i ∉ Irr → i' ∉ Irr → aa i ≤ aa i')
    (hKR : ∀ (i : ℕ), i + (1 : ℕ) < m' → i ∉ Irr → i + (1 : ℕ) ∉ Irr → kr (i + (1 : ℕ)) = kr i)
    (hceil : ⌈(2 : ℝ) * (↑K : ℝ)⌉₊ = (2 : ℕ) * K) (V : ℕ → ℤ)
    (hVdef : ∀ (h : ℕ), V h = wallIdx g n (γ.support.getD (c h) (0 : ℤ × ℤ)))
    (hjnpos : (0 : ℕ) < jn) :
    ∃ (m'' : ℕ) (R' : Finset ℕ) (I : Finset ℕ) (v : ℕ → ℕ) (qq : ℕ → ℕ) (kk : ℕ → ℤ) (rows : ℕ →
        ℤ) (z : ℕ → ℤ × ℤ) (cost : ℕ → ℝ), R' ⊆ Finset.range m'' ∧ I ⊆ Finset.range m'' \ R' ∧ ∑ i
        ∈ Finset.range m'' \ R', cost i ≤ e₃ * (↑Nn : ℝ) ∧ RG E Hord a δ Nn m₀ m'' R' z ∧ (↑I.card
        : ℝ) ≤ ((((2 : ℝ) * (↑K : ℝ) + (5 : ℝ)) * ((3 : ℝ) * (↑K : ℝ) + (2 : ℝ)) / (8 : ℝ) + (3 :
        ℝ)) * η + e₃) * (↑Nn : ℝ) ∧ (∀ i ∈ Finset.range m'' \ (R' ∪ I), qq i ≤ ⌈(2 : ℝ) * (↑K :
        ℝ)⌉₊ + (3 : ℕ) ∧ ∑ ν ∈ Finset.range (qq i), link π (0 : ℝ) (↑(v i + ν) : ℤ) (kk i) x ≤
        (↑(π.value * cost i) : EReal) ∧ ∀ ν < qq i, v i + ν < jn ∧ rows (v i + ν) = kk i) ∧ (∀ i ∈
        Finset.range m'' \ (R' ∪ I), ∀ i' ∈ Finset.range m'' \ (R' ∪ I), i < i' → v i + qq i ≤ v
        i') ∧ cmin * (↑Nn : ℝ) ≤ (↑(∑ i ∈ Finset.range m'' \ (R' ∪ I), qq i) : ℝ) ∧
        (↑(Finset.range jn \ (Finset.range m'' \ (R' ∪ I)).biUnion fun (i : ℕ) ↦ Finset.Ico (v i)
        (v i + qq i)).card : ℝ) ≤ ((((2 : ℝ) * (↑K : ℝ) + (5 : ℝ)) * ((3 : ℝ) * (↑K : ℝ) + (2 :
        ℝ)) / (8 : ℝ) + (3 : ℝ)) * η + e₃) * (↑Nn : ℝ) ∧ (↑(|rows (0 : ℕ)| + ∑ i ∈ Finset.Ico (1 :
        ℕ) jn, |rows i - rows (i - (1 : ℕ))|) : ℝ) ≤ ((((2 : ℝ) * (↑K : ℝ) + (5 : ℝ)) * ((3 : ℝ) *
        (↑K : ℝ) + (2 : ℝ)) / (8 : ℝ) + (3 : ℝ)) * η + e₃) * (↑Nn : ℝ) ∧ ∀ i ∈ Finset.range m'' \
        R', ENNReal.ofReal (max (-cost i) (0 : ℝ)) ≤ ENNReal.ofReal (accessField π S rObs (z i) x)
        + ENNReal.ofReal cS + (2 : ℝ≥0∞) * ∑ b ∈ Finset.Icc ((z i).1 - (3 : ℤ) * (↑K : ℤ)) ((z
        i).1 + (3 : ℤ) * (↑K : ℤ)) ×ˢ Finset.Icc ((z i).2 - (3 : ℤ) * (↑K : ℤ)) ((z i).2 + (3 : ℤ)
        * (↑K : ℤ)), cutExcess π (apOf π S rObs K Hw m) b x := by
  obtain ⟨hlenC, hcc, hocc, hlab, hltrue, hdist, hjump, h0V, hmV⟩ :=
    retained_cut_geometry π x K Hw m S rObs hKH γ m' jn hjnpos hjnze t c ea ℓ u V hVdef
      hE1 hT hC' hTO (fun i hi => (hP i hi).2.1) hEnds hM
  -- the regular pieces
  have hstep : ∀ i < m', i ∉ Irr → ∃ q' : ℕ, ℓ i = (true, V i) ∧ ℓ (i + 1) = (true, V (i + 1)) ∧
      V (i + 1) = V i + (q' : ℤ) ∧ 1 ≤ q' ∧ q' ≤ 2 * K + 3 ∧
      |(copyWalk π (gridRoad g n 0 (ℓ i)) x).val.2 (wallCenter π 0 (V i) (kr i) x) -
          (copyWalk π (gridRoad g n 0 (ℓ i)) x).val.2 (u i : ℝ)| ≤ 3 ∧
      |(copyWalk π (gridRoad g n 0 (ℓ (i + 1))) x).val.2 (wallCenter π 0 (V (i + 1)) (kr i) x) -
          (copyWalk π (gridRoad g n 0 (ℓ (i + 1))) x).val.2 (u (i + 1) : ℝ)| ≤ 3 ∧
      wallCenter π 0 (V i) (kr i) x ∈ occurrenceWindow π Hw (cellOf g n (γ.support.getD (t i) 0))
        (ℓ i) x ∧
      wallCenter π 0 (V (i + 1)) (kr i) x ∈
        occurrenceWindow π Hw (cellOf g n (γ.support.getD (t (i + 1)) 0)) (ℓ (i + 1)) x ∧
      (∑ ν ∈ Finset.range q', link π 0 (V i + (ν : ℤ)) (kr i) x) ≤
        ((π.value * pieceCost π γ (c i) (c (i + 1)) (ℓ i) (ℓ (i + 1)) x (u i : ℝ) (u (i + 1) : ℝ)
          (wallCenter π 0 (V i) (kr i) x) (wallCenter π 0 (V (i + 1)) (kr i) x) : ℝ) : EReal) := by
    intro i hi hnI
    obtain ⟨hf0, hf1, -, -, hband, hdraw, hprog⟩ := hReg i hi hnI
    obtain ⟨q', hl0, hl1, hv, hq1, hq2, hc0, hc1, hw0, hw1, hl⟩ :=
      step_regular hPiece hWall γ (c i) (c (i + 1)) (t i) (t (i + 1)) (ℓ i) (ℓ (i + 1)) (u i) (u (i
        + 1)) (kr i)
        (hltrue i hi.le hf0) (hltrue (i + 1) hi hf1) (hcc i hi) (hlenC (i + 1) hi) (hocc i hi.le).1
        (hocc (i + 1) hi).1 hband hdraw hprog (hP i hi).2.1 (hC' i hi.le).2.2 (hC' (i + 1) hi).2.2
    rw [← hVdef, ← hVdef] at *
    exact ⟨q', hl0, hl1, hv, hq1, by rw [hceil] at hq2; exact hq2, hc0, hc1, hw0, hw1, hl⟩
  have hvreg : ∀ i < m', i ∉ Irr ∪ R → 1 ≤ V (i + 1) - V i ∧ V (i + 1) - V i ≤ ((2 * K + 3 : ℕ) :
    ℤ) := by
    intro i hi hnot
    obtain ⟨q', -, -, hv, hq1, hq2, -⟩ := hstep i hi (fun h => hnot (Finset.mem_union.2 (Or.inl h)))
    refine ⟨by omega, by push_cast; omega⟩
  -- the scan of the integer walk
  obtain ⟨I, hIsub, hIcard, hGprop, hGinc, hGom⟩ :=
    columns_abstract m' Irr R hIrr1 hR.1 V jn (2 * K + 3) (3 * K) (by omega) hvreg hjump h0V hmV
  set G : Finset ℕ := Finset.range m' \ (R ∪ I) with hG
  have hGmem : ∀ i ∈ G, i < m' ∧ i ∉ R ∧ i ∉ I := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
    exact ⟨Finset.mem_range.1 h1, fun h => h2 (Finset.mem_union.2 (Or.inl h)),
      fun h => h2 (Finset.mem_union.2 (Or.inr h))⟩
  obtain ⟨xbar, hxG0, hxG1, hxwin, hxclock⟩ :=
    retained_cut_data π x Hw m' γ t ℓ u V kr G (fun h hh => (hocc h hh).2)
      (fun i hi hi' => hKR i (hGmem (i + 1) hi').1 (hGprop i hi).1 (hGprop (i + 1) hi').1)
      (fun i hi => by
        obtain ⟨q', -, -, -, -, -, hc0, hc1, hw0, hw1, -⟩ :=
          hstep i (hGmem i hi).1 (hGprop i hi).1
        exact ⟨hw0, hc0, hw1, hc1⟩)
  obtain ⟨cost, hcost⟩ : ∃ cost : ℕ → ℝ, ∀ i, cost i = pieceCost π γ (c i) (c (i + 1)) (ℓ i) (ℓ (i
    + 1)) x
      (u i : ℝ) (u (i + 1) : ℝ) (xbar i) (xbar (i + 1)) := ⟨_, fun _ => rfl⟩
  -- the selected pieces
  have hsepG : ∀ i ∈ G, ∀ i' ∈ G, i < i' → (V i).toNat + (V (i + 1) - V i).toNat ≤ (V i').toNat :=
    by
    intro i hi i' hi' hlt
    have h1 := hGinc i hi i' hi' hlt
    have h2 := hGprop i hi
    have h3 := hGprop i' hi'
    omega
  have hmonoG : ∀ i ∈ G, ∀ i' ∈ G, i ≤ i' → aa i ≤ aa i' := by
    intro i hi i' hi' hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact hAA i i' hlt (hGmem i' hi').1 (hGprop i hi).1 (hGprop i' hi').1
  have hNnR : (0 : ℝ) < Nn := by exact_mod_cast hNn
  have hek := err_le hNnR he₃
  have hbU : ((Irr ∪ R).card : ℝ) ≤ (η / 8 + e₂ + e₁) * Nn := by
    have h1 : (Irr ∪ R).card ≤ Irr.card + R.card := Finset.card_union_le _ _
    have h1' : ((Irr ∪ R).card : ℝ) ≤ Irr.card + R.card := by exact_mod_cast h1
    nlinarith [hIrr2, hR.2]
  have hom : ((Finset.range jn \ G.biUnion (fun i => Finset.Ico (V i).toNat
      ((V i).toNat + (V (i + 1) - V i).toNat))).card : ℝ) ≤
      (((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) * η + e₃) * (Nn : ℝ) := by
    have h1 : ((Finset.range jn \ G.biUnion (fun i => Finset.Ico (V i).toNat
        ((V i).toNat + (V (i + 1) - V i).toNat))).card : ℝ) ≤
        ((2 * K + 3 : ℕ) : ℝ) * (((3 * K : ℕ) : ℝ) * (((Irr ∪ R).card : ℝ) + 2)) := by
      exact_mod_cast hGom
    push_cast at h1
    exact h1.trans (arith_om hη hNnR hbU he₃)
  refine ⟨m', R, I, fun i => (V i).toNat, fun i => (V (i + 1) - V i).toNat, kr,
    fun j => kf (heldIdx G (fun i => (V i).toNat) aa j), fun i => cellOf g n (γ.support.getD (c i)
      0), cost,
    hR.1, hIsub, ?_, hRG, ?_, ?_, hsepG, ?_, hom, ?_, ?_⟩
  · -- the cost of the retained pieces
    exact pointwise_part2 π x K Hw e₁ e₂ e₃ Nn hNn he₃ γ m' t c ℓ u R hRC xbar hxwin cost hcost
      hNnR hek
  · -- the irregular pieces
    have hI' : (I.card : ℝ) ≤ Irr.card + ((3 * K : ℕ) : ℝ) * (((Irr ∪ R).card : ℝ) + 2) := by
      exact_mod_cast hIcard
    push_cast at hI'
    exact hI'.trans (arith_I hη hNnR hIrr2 hbU he₃)
  · -- the links of the selected pieces
    intro i hi
    obtain ⟨hi', hiR, hiI⟩ := hGmem i hi
    obtain ⟨hnI, h1, h2, h0V', hjnV⟩ := hGprop i hi
    obtain ⟨q', hl0, hl1, hv, hq1, hq2, -, -, -, -, hl⟩ := hstep i hi' hnI
    have hqq : (V (i + 1) - V i).toNat = q' := by omega
    have hvi : (((V i).toNat : ℕ) : ℤ) = V i := Int.toNat_of_nonneg h0V'
    refine ⟨?_, ?_, ?_⟩
    · change (V (i + 1) - V i).toNat ≤ ⌈2 * (K : ℝ)⌉₊ + 3
      rw [hceil]
      omega
    · exact pointwise_part4 π x K Hw Nn jn γ m' c ℓ u R Irr kr V I xbar hxG0 hxG1 cost hcost i hi
        h1 h0V' q' hv hl hqq hvi
    exact pointwise_part6 K Hw ϱ Nn jn γ hjnze m' t c rf R Irr kf kr aa hReg hAA V I hGprop hGinc
      hGmem hsepG hmonoG i hi hi' hnI h1 h0V' hjnV q' hv hqq hvi
  · -- the number of selected columns
    set U := G.biUnion (fun i => Finset.Ico (V i).toNat ((V i).toNat + (V (i + 1) - V i).toNat))
      with hU
    exact pointwise_part3 K Hw η cmin c₀ hcmin e₃ Nn jn hNn hjn he₃' hjnze m' R Irr V I hGprop
      hGinc hsepG hNnR hom hU
  · -- the variation of the rows
    exact pointwise_part5 K Hw ϱ η hη e₁ e₂ e₃ Nn jn hNn he₃ γ m' t c rf R Irr kf kr aa hkf hReg V
      I hGprop hGmem hNnR hek
  · -- the lower bound of the costs
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
    have hi' : i < m' := Finset.mem_range.1 hi1
    obtain ⟨f0, -, hl0⟩ := hlab i hi'.le
    obtain ⟨f1, -, hl1⟩ := hlab (i + 1) hi'
    have hlow := lower_piece π x S rObs K Hw m hK1 hKH C cS hC hAcc hJ γ (c i) (c (i + 1)) (t i) (t
      (i + 1))
      (ℓ i) (ℓ (i + 1)) (u i) (u (i + 1)) (xbar i) (xbar (i + 1)) (hcc i hi').le (hlenC (i + 1) hi')
      (hocc i hi'.le).1 (hocc (i + 1) hi').1 (hdist i hi') (hC' i hi'.le).2.2 (hC' (i + 1) hi').2.2
      ⟨f0, hl0⟩ ⟨f1, hl1⟩ (hxclock i hi'.le) (hxclock (i + 1) hi')
    rw [hcost i]
    exact hlow

theorem pointwise (π : RoadPair P g n) (x : World π.U (Bool × ℤ))
    (K Hw m S rObs : ℕ) (hK1 : 1 ≤ K) (hKH : Hw + 1 ≤ K)
    (ϱ η cmin c₀ a Hord δ : ℝ) (m₀ : ℕ) (E : Matrix (Fin 2) (Fin 2) ℝ) (cS C : ℝ) (hC : C ≤ cS)
    (hη : 0 < η) (hc₀ : 0 < c₀) (hcmin : cmin + ((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) * η
      ≤ c₀ / 2)
    (e₁ e₂ e₃ : ℝ) (Nn jn : ℕ) (hNn : 0 < Nn) (hjn : c₀ * (Nn : ℝ) ≤ (jn : ℝ))
    (he₃ : lam K * (|e₁| + |e₂|) * (Nn : ℝ) + 2 * lam K ≤ e₃ * (Nn : ℝ)) (he₃' : e₃ ≤ c₀ / 2)
    (hPiece : PieceFact π x ϱ K Hw) (hWall : WallFact π x) (hAcc : AccFact π x S rObs K C)
    (hJ : JointFact π x S rObs K Hw m)
    {ze : ℤ × ℤ} (γ : grid.Walk 0 ze) (hjnze : jn = ⌊abPos g n ze 0 + 1 / 2⌋₊)
    (m' : ℕ) (t c ea : ℕ → ℕ) (ℓ : ℕ → Bool × ℤ) (u : ℕ → ℤ) (rf : ℕ) (R Irr : Finset ℕ)
    (kf kr : ℕ → ℤ) (aa : ℕ → ℕ)
    (hE1 : ∀ i, i ≤ m' → exitMark g n (K : ℝ) γ (i + 1) = some (t i))
    (hT : ∀ i, i ≤ m' → terminalArcStart g n (Hw : ℝ) γ (t i) = some (ea i))
    (hC' : ∀ i, i ≤ m' → ea i ≤ c i ∧ c i ≤ t i ∧
      abDist g n (γ.support.getD (c i) 0) (γ.support.getD (t i) 0) < (Hw : ℝ) + 1)
    (hTO : ∀ i, i < m' → t i < ea (i + 1))
    (hP : ∀ i, i < m' → (K : ℝ) / 2 ≤ abDist g n (γ.support.getD (c i) 0) (γ.support.getD (c (i +
      1)) 0) ∧
      abDist g n (γ.support.getD (c i) 0) (γ.support.getD (c (i + 1)) 0) ≤ 2 * (K : ℝ) ∧
      ∀ k, c i ≤ k → k ≤ c (i + 1) →
        abDist g n (γ.support.getD (c i) 0) (γ.support.getD k 0) ≤ 3 * (K : ℝ))
    (hEnds : (∀ k, k ≤ c 0 → abDist g n (γ.support.getD 0 0) (γ.support.getD k 0) ≤ 3 * (K : ℝ)) ∧
      ∀ k, c m' ≤ k → k < γ.support.length →
        abDist g n (γ.support.getD (c m') 0) (γ.support.getD k 0) ≤ 3 * (K : ℝ))
    (hM : ∀ i, i ≤ m' →
      markCut π (apOf π S rObs K Hw m) γ (t i) x = some (c i) ∧
        markWall π (apOf π S rObs K Hw m) γ (t i) x = some (ℓ i) ∧
        markCutOccurrence π (apOf π S rObs K Hw m) γ (t i) (c i) (ℓ i) x = some (u i))
    (hR : R ⊆ Finset.range m' ∧ (R.card : ℝ) ≤ e₁ * Nn)
    (hRG : RG E Hord a δ Nn m₀ m' R (fun i => cellOf g n (γ.support.getD (c i) 0)))
    (hRC : ∀ xbar : ℕ → ℝ, (∀ i, i ≤ m' → xbar i ∈
        occurrenceWindow π Hw (cellOf g n (γ.support.getD (t i) 0)) (ℓ i) x) →
      ∑ i ∈ Finset.range m' \ R, pieceCost π γ (c i) (c (i + 1)) (ℓ i) (ℓ (i + 1)) x
        (u i : ℝ) (u (i + 1) : ℝ) (xbar i) (xbar (i + 1)) ≤ e₁ * Nn)
    (hIrr1 : Irr ⊆ Finset.range m') (hIrr2 : (Irr.card : ℝ) ≤ (η / 8 + e₂) * Nn)
    (hkf : (((|kf 0| + ∑ i ∈ Finset.range (rf + 1), |kf (i + 1) - kf i| : ℤ)) : ℝ) ≤ (3 * η + e₂) *
      Nn)
    (hReg : ∀ i, i < m' → i ∉ Irr →
      markFace g n (Hw : ℝ) γ (t i) = some Face.plusXi₁ ∧ markFace g n (Hw : ℝ) γ (t (i + 1)) =
        some Face.plusXi₁ ∧
      aa i ≤ rf + 1 ∧ kr i = kf (aa i) ∧
      (∀ k, c i ≤ k → k ≤ c (i + 1) →
        |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 - rowHeight g (kr i)| ≤
          bandWidth g / 2) ∧
      (∀ k k', c i ≤ k → k ≤ k' → k' ≤ c (i + 1) →
        abPos g n (γ.support.getD k 0) 0 - 4 * ϱ ≤ abPos g n (γ.support.getD k' 0) 0) ∧
      (K : ℝ) - 2 * (Hw : ℝ) ≤
        abPos g n (γ.support.getD (c (i + 1)) 0) 0 - abPos g n (γ.support.getD (c i) 0) 0)
    (hAA : ∀ i i', i < i' → i' < m' → i ∉ Irr → i' ∉ Irr → aa i ≤ aa i')
    (hKR : ∀ i, i + 1 < m' → i ∉ Irr → i + 1 ∉ Irr → kr (i + 1) = kr i) :
    ∃ (m'' : ℕ) (R' I : Finset ℕ) (v qq : ℕ → ℕ) (kk rows : ℕ → ℤ) (z : ℕ → ℤ × ℤ) (cost : ℕ → ℝ),
      R' ⊆ Finset.range m'' ∧ I ⊆ Finset.range m'' \ R' ∧
      (∑ i ∈ Finset.range m'' \ R', cost i ≤ e₃ * (Nn : ℝ)) ∧
      RG E Hord a δ Nn m₀ m'' R' z ∧
      ((I.card : ℝ) ≤ (((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) * η + e₃) * (Nn : ℝ)) ∧
      (∀ i ∈ Finset.range m'' \ (R' ∪ I), qq i ≤ ⌈2 * (K : ℝ)⌉₊ + 3 ∧
        (∑ ν ∈ Finset.range (qq i), link π 0 ((v i + ν : ℕ) : ℤ) (kk i) x) ≤ ((π.value * cost i :
          ℝ) : EReal) ∧
        ∀ ν < qq i, v i + ν < jn ∧ rows (v i + ν) = kk i) ∧
      (∀ i ∈ Finset.range m'' \ (R' ∪ I), ∀ i' ∈ Finset.range m'' \ (R' ∪ I), i < i' → v i + qq i ≤
        v i') ∧
      (cmin * (Nn : ℝ) ≤ ((∑ i ∈ Finset.range m'' \ (R' ∪ I), qq i : ℕ) : ℝ)) ∧
      (((Finset.range jn \ (Finset.range m'' \ (R' ∪ I)).biUnion (fun i => Finset.Ico (v i) (v i +
        qq i))).card : ℝ) ≤
        (((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) * η + e₃) * (Nn : ℝ)) ∧
      (((|rows 0| + ∑ i ∈ Finset.Ico 1 jn, |rows i - rows (i - 1)| : ℤ) : ℝ) ≤
        (((2 * (K : ℝ) + 5) * (3 * (K : ℝ) + 2) / 8 + 3) * η + e₃) * (Nn : ℝ)) ∧
      (∀ i ∈ Finset.range m'' \ R', ENNReal.ofReal (max (-cost i) 0) ≤
        ENNReal.ofReal (accessField π S rObs (z i) x) + ENNReal.ofReal cS +
          2 * ∑ b ∈ Finset.Icc ((z i).1 - 3 * (K : ℤ)) ((z i).1 + 3 * (K : ℤ)) ×ˢ
              Finset.Icc ((z i).2 - 3 * (K : ℤ)) ((z i).2 + 3 * (K : ℤ)),
            cutExcess π (apOf π S rObs K Hw m) b x) := by
  classical
  have hceil : ⌈2 * (K : ℝ)⌉₊ = 2 * K := by
    have : (2 * (K : ℝ)) = ((2 * K : ℕ) : ℝ) := by push_cast; ring
    rw [this, Nat.ceil_natCast]
  obtain ⟨V, hVdef⟩ : ∃ V : ℕ → ℤ, ∀ h, V h = wallIdx g n (γ.support.getD (c h) 0) := ⟨_, fun _ =>
    rfl⟩
  have hjnpos : 0 < jn := by
    have h : (0 : ℝ) < jn := lt_of_lt_of_le (mul_pos hc₀ (by exact_mod_cast hNn)) hjn
    exact_mod_cast h
  exact pointwise_part7 π x K Hw m S rObs hK1 hKH ϱ η cmin c₀ a Hord δ m₀ E cS C hC hη hcmin e₁ e₂
    e₃ Nn jn hNn hjn he₃ he₃' hPiece hWall hAcc hJ γ hjnze m' t c ea ℓ u rf R Irr kf kr aa hE1 hT
    hC' hTO hP hEnds hM hR hRG hRC hIrr1 hIrr2 hkf hReg hAA hKR hceil V hVdef hjnpos

end AhlbergHoffman.Strict.Improvement.ExtractionFinalAux
