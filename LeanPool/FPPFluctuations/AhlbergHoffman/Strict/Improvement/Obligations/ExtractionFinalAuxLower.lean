/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionFinalAuxData
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.Accounting
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.JointCutBound
import Mathlib.Tactic

/-!
# The lower bound of the piece costs for `extraction_final`

Part V, Lemma 7.2 (`accounting`) and the joint cut bound (`jointCutBound`) give, for a piece within
`3K` of the cell of its initial cut
and for data within clock distance `3` of the cuts (Part V, Section 8.3), the bound
`(cost)⁻ ≤ Y_z + c_S + 2 ∑_{|b - z|_∞ ≤ 3K} E_b`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.ExtractionFinalAux

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}

/-- The access parameters of the extraction (the gauge scale is `β + n^{9/10}`). -/
noncomputable abbrev apOf {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (S rObs K Hw m : ℕ) :
  AccessParams :=
  ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩

/-- The conclusion of `accounting` for one world and every cell `z`. -/
def AccFact {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (x : World π.U (Bool × ℤ)) (S rObs K
  : ℕ) (C : ℝ) :
    Prop :=
  ∀ (z : ℤ × ℤ) (ℓ ℓ' : Bool × ℤ) (a a' : ℤ) (x₀ y₀ : ℝ)
    (γ : grid.Walk ((copyWalk π (gridRoad g n 0 ℓ) x).val.1 a) ((copyWalk π (gridRoad g n 0 ℓ')
      x).val.1 a')),
    (∀ v ∈ γ.support, ∀ i : Fin 2,
      |abCoord g ((1 / (n : ℝ)) • toPlane v) i - cellCoord z i| ≤ 3 * (K : ℝ)) →
    |(copyWalk π (gridRoad g n 0 ℓ) x).val.2 x₀ - (copyWalk π (gridRoad g n 0 ℓ) x).val.2 a| ≤ 3 →
    |(copyWalk π (gridRoad g n 0 ℓ') x).val.2 y₀ - (copyWalk π (gridRoad g n 0 ℓ') x).val.2 a'| ≤
        3 →
    max (-((correctedCost π (gridRoad g n 0 ℓ) x x₀ (a : ℝ) + walkExcess f.h n x.1 γ +
        gaugeAt π (gridRoad g n 0 ℓ) x (a : ℝ) - gaugeAt π (gridRoad g n 0 ℓ') x (a' : ℝ) +
        correctedCost π (gridRoad g n 0 ℓ') x (a' : ℝ) y₀) / π.value)) 0 ≤
      accessField π S rObs z x + wallBound π S rObs z ℓ x + wallBound π S rObs z ℓ' x + C

/-- The joint cut bound (`jointCutBound`) for one world. -/
def JointFact {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (x : World π.U (Bool × ℤ)) (S rObs
  K Hw m : ℕ) :
    Prop :=
  ∀ (b : ℤ × ℤ) (face : Face), ∀ z ∈ chebyshevBall b (4 * K),
    ENNReal.ofReal (wallBound π S rObs z (selectedWall π (apOf π S rObs K Hw m) b face x) x) ≤
      cutExcess π (apOf π S rObs K Hw m) b x

/-- The accounting expression is `β` times the piece cost. -/
theorem accounting_expr_eq {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (x : World π.U (Bool
  × ℤ))
    (ℓ ℓ' : Bool × ℤ) (a a' : ℤ) (x₀ y₀ : ℝ) {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) (i j : ℕ)
    (γ' : grid.Walk ((copyWalk π (gridRoad g n 0 ℓ) x).val.1 a) ((copyWalk π (gridRoad g n 0 ℓ')
      x).val.1 a'))
    (hwe : walkExcess f.h n x.1 γ' = segmentExcess f.h n x.1 γ i j) :
    (correctedCost π (gridRoad g n 0 ℓ) x x₀ (a : ℝ) + walkExcess f.h n x.1 γ' +
        gaugeAt π (gridRoad g n 0 ℓ) x (a : ℝ) - gaugeAt π (gridRoad g n 0 ℓ') x (a' : ℝ) +
        correctedCost π (gridRoad g n 0 ℓ') x (a' : ℝ) y₀) / π.value =
      pieceCost π γ i j ℓ ℓ' x (a : ℝ) (a' : ℝ) x₀ y₀ := by
  have hswap := PieceCostTelescopeAux.signedExcess_add_swap f.h n x.1
    (copyWalk π (gridRoad g n 0 ℓ') x) (a' : ℝ) y₀
  unfold pieceCost effectiveGauge correctedCost
  rw [div_eq_inv_mul, hwe]
  congr 1
  linarith only [hswap]

/-- **The lower bound of the cost of one piece** (Part V, Section 8.3): `accounting` with the datum
and the joint cut bound.
-/
theorem lower_piece {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (x : World π.U (Bool × ℤ))
    (S rObs K Hw m : ℕ) (hK1 : 1 ≤ K) (hKH : Hw + 1 ≤ K) (C cS : ℝ) (hC : C ≤ cS)
    (hAcc : AccFact π x S rObs K C) (hJ : JointFact π x S rObs K Hw m)
    {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) (c c' tp tp' : ℕ) (ℓ ℓ' : Bool × ℤ) (u u' : ℤ) (x₀ y₀ : ℝ)
    (hcc : c ≤ c') (hc' : c' < γ.support.length)
    (hu : (copyWalk π (gridRoad g n 0 ℓ) x).val.1 u = γ.support.getD c 0)
    (hu' : (copyWalk π (gridRoad g n 0 ℓ') x).val.1 u' = γ.support.getD c' 0)
    (hdist : ∀ k, c ≤ k → k ≤ c' → abDist g n (γ.support.getD c 0) (γ.support.getD k 0) ≤
      2 * (K : ℝ))
    (htp : abDist g n (γ.support.getD c 0) (γ.support.getD tp 0) < (Hw : ℝ) + 1)
    (htp' : abDist g n (γ.support.getD c' 0) (γ.support.getD tp' 0) < (Hw : ℝ) + 1)
    (hℓ : ∃ face, ℓ = selectedWall π (apOf π S rObs K Hw m) (cellOf g n (γ.support.getD tp 0)) face
      x)
    (hℓ' : ∃ face, ℓ' = selectedWall π (apOf π S rObs K Hw m) (cellOf g n (γ.support.getD tp' 0))
      face x)
    (hx₀ : |(copyWalk π (gridRoad g n 0 ℓ) x).val.2 x₀ - (copyWalk π (gridRoad g n 0 ℓ) x).val.2
        (u :
      ℝ)| ≤ 3)
    (hy₀ : |(copyWalk π (gridRoad g n 0 ℓ') x).val.2 y₀ - (copyWalk π (gridRoad g n 0 ℓ') x).val.2
        (u'
      : ℝ)| ≤ 3) :
    ENNReal.ofReal (max (-(pieceCost π γ c c' ℓ ℓ' x (u : ℝ) (u' : ℝ) x₀ y₀)) 0) ≤
      ENNReal.ofReal (accessField π S rObs (cellOf g n (γ.support.getD c 0)) x) + ENNReal.ofReal cS
        +
        2 * ∑ b ∈ Finset.Icc ((cellOf g n (γ.support.getD c 0)).1 - 3 * (K : ℤ))
              ((cellOf g n (γ.support.getD c 0)).1 + 3 * (K : ℤ)) ×ˢ
            Finset.Icc ((cellOf g n (γ.support.getD c 0)).2 - 3 * (K : ℤ))
              ((cellOf g n (γ.support.getD c 0)).2 + 3 * (K : ℤ)),
          cutExcess π (apOf π S rObs K Hw m) b x := by
  classical
  set z := cellOf g n (γ.support.getD c 0) with hz
  -- the subwalk
  obtain ⟨γ', hs, hd⟩ := AdmissibleSubwalkAux.slice_exists γ c c' hcc hc' _ _ hu hu'
  have hwe : walkExcess f.h n x.1 γ' = segmentExcess f.h n x.1 γ c c' := by
    unfold walkExcess segmentExcess
    rw [AdmissibleSubwalkAux.walkCost_eq_segmentCost x.1 γ c c' γ' hd, hu, hu']
  have hbox : ∀ v ∈ γ'.support, ∀ i : Fin 2,
      |abCoord g ((1 / (n : ℝ)) • toPlane v) i - cellCoord z i| ≤ 3 * (K : ℝ) := by
    intro v hv i
    obtain ⟨k, hk1, hk2, rfl⟩ := AdmissibleSubwalkAux.mem_of_support_eq γ γ' c c' hcc hc' hs v hv
    exact box_dist_le hK1 (hdist k hk1 hk2) i
  have hmain := hAcc z ℓ ℓ' u u' x₀ y₀ γ' hbox hx₀ hy₀
  rw [accounting_expr_eq π x ℓ ℓ' u u' x₀ y₀ γ c c' γ' hwe] at hmain
  -- the wall bounds
  have hK' : Hw + 1 ≤ 3 * K := by omega
  have hdisp : abDist g n (γ.support.getD c 0) (γ.support.getD c' 0) ≤ 2 * (K : ℝ) := hdist c' hcc
    le_rfl
  obtain ⟨face, hface⟩ := hℓ
  obtain ⟨face', hface'⟩ := hℓ'
  have hcell1 := cell_diff_le (g := g) (n := n) (γ.support.getD c 0) (γ.support.getD tp 0) (N :=
    Hw + 1)
    (by exact_mod_cast htp)
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hHR : ((Hw : ℝ) + 1) ≤ K := by exact_mod_cast hKH
  have hcell2 := cell_diff_le (g := g) (n := n) (γ.support.getD c 0) (γ.support.getD tp' 0) (N :=
    2 * K + Hw + 1)
    (by
      have := abDist_triangle (g := g) (n := n) (γ.support.getD c 0) (γ.support.getD c' 0)
        (γ.support.getD tp' 0)
      push_cast
      linarith)
  rw [← hz] at hcell1 hcell2
  have hw1 : ENNReal.ofReal (wallBound π S rObs z ℓ x) ≤
      cutExcess π (apOf π S rObs K Hw m) (cellOf g n (γ.support.getD tp 0)) x := by
    rw [hface]
    refine hJ _ face z ?_
    simp only [chebyshevBall, Set.mem_ofPred_eq]
    constructor
    · have hc := hcell1.1
      push_cast at hc ⊢
      omega
    · have hc := hcell1.2
      push_cast at hc ⊢
      omega
  have hw2 : ENNReal.ofReal (wallBound π S rObs z ℓ' x) ≤
      cutExcess π (apOf π S rObs K Hw m) (cellOf g n (γ.support.getD tp' 0)) x := by
    rw [hface']
    refine hJ _ face' z ?_
    simp only [chebyshevBall, Set.mem_ofPred_eq]
    constructor
    · have hc := hcell2.1
      push_cast at hc ⊢
      omega
    · have hc := hcell2.2
      push_cast at hc ⊢
      omega
  -- the cut excesses are terms of the sum
  have hb1 : cellOf g n (γ.support.getD tp 0) ∈
      Finset.Icc (z.1 - 3 * (K : ℤ)) (z.1 + 3 * (K : ℤ)) ×ˢ Finset.Icc (z.2 - 3 * (K : ℤ)) (z.2 + 3
        * (K : ℤ)) := by
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have h1 := abs_le.1 hcell1.1
    have h2 := abs_le.1 hcell1.2
    push_cast at h1 h2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega
  have hb2 : cellOf g n (γ.support.getD tp' 0) ∈
      Finset.Icc (z.1 - 3 * (K : ℤ)) (z.1 + 3 * (K : ℤ)) ×ˢ Finset.Icc (z.2 - 3 * (K : ℤ)) (z.2 + 3
        * (K : ℤ)) := by
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have h1 := abs_le.1 hcell2.1
    have h2 := abs_le.1 hcell2.2
    push_cast at h1 h2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega
  set SB := ∑ b ∈ Finset.Icc (z.1 - 3 * (K : ℤ)) (z.1 + 3 * (K : ℤ)) ×ˢ
      Finset.Icc (z.2 - 3 * (K : ℤ)) (z.2 + 3 * (K : ℤ)), cutExcess π (apOf π S rObs K Hw m) b x
        with hSB
  have hs1 : cutExcess π (apOf π S rObs K Hw m) (cellOf g n (γ.support.getD tp 0)) x ≤ SB :=
    Finset.single_le_sum (f := fun b => cutExcess π (apOf π S rObs K Hw m) b x) (fun _ _ =>
      zero_le) hb1
  have hs2 : cutExcess π (apOf π S rObs K Hw m) (cellOf g n (γ.support.getD tp' 0)) x ≤ SB :=
    Finset.single_le_sum (f := fun b => cutExcess π (apOf π S rObs K Hw m) b x) (fun _ _ =>
      zero_le) hb2
  -- assemble
  have hmax : max (-(pieceCost π γ c c' ℓ ℓ' x (u : ℝ) (u' : ℝ) x₀ y₀)) 0 ≤
      accessField π S rObs z x + wallBound π S rObs z ℓ x + wallBound π S rObs z ℓ' x + C := hmain
  calc ENNReal.ofReal (max (-(pieceCost π γ c c' ℓ ℓ' x (u : ℝ) (u' : ℝ) x₀ y₀)) 0)
      ≤ ENNReal.ofReal (accessField π S rObs z x + wallBound π S rObs z ℓ x + wallBound π S rObs z
        ℓ' x + C) :=
        ENNReal.ofReal_le_ofReal hmax
    _ ≤ ENNReal.ofReal (accessField π S rObs z x) + ENNReal.ofReal (wallBound π S rObs z ℓ x) +
          ENNReal.ofReal (wallBound π S rObs z ℓ' x) + ENNReal.ofReal C := by
        refine (ENNReal.ofReal_add_le).trans (add_le_add ?_ le_rfl)
        refine (ENNReal.ofReal_add_le).trans (add_le_add ?_ le_rfl)
        exact ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal (accessField π S rObs z x) + SB + SB + ENNReal.ofReal cS := by
        gcongr
        · exact hw1.trans hs1
        · exact hw2.trans hs2
    _ = ENNReal.ofReal (accessField π S rObs z x) + ENNReal.ofReal cS + 2 * SB := by
        rw [two_mul]; ring

end AhlbergHoffman.Strict.Improvement.ExtractionFinalAux
