/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxRouteBox
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxRouteGauge

/-!
# The entry and exit pieces of the competing walk

Source: Part V, Section 7.2. From `p_z` go on the perimeter to the intersection with `W` on the
entry side, then forward on
`W` to the cut `x`; after `π`, forward on `W'` to the intersection with the perimeter on the exit
side, then along the
perimeter to `q_z`. Here the roads are abstract: a wall `ℓ`, the perimeter road `ℓP` of the entry
side (the other
orientation, at longitudinal coordinate `z_∥ - S/2` of the wall), and the data of the two canonical
crossings.

* `entry_piece`: the walk from the entry corner to the cut of the wall, in the box, with its excess.
* `exit_piece`: the walk from the cut of the wall to the exit corner.
* `wall_bound`: the corrected cost between two occurrences of the wall with levels in the central
window is at most the
  wall sum.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman.Strict.Improvement.BoxExcessGePotentialAux (boxVertices)

namespace AhlbergHoffman.Strict.Improvement.AccountingAux

namespace RouteProof

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

theorem longitudinal_not (b : Bool) (z : ℤ × ℤ) : longitudinal (!b) z = transverse b z := by
  cases b <;> simp [longitudinal, transverse]

theorem transverse_not (b : Bool) (z : ℤ × ℤ) : transverse (!b) z = longitudinal b z := by
  cases b <;> simp [longitudinal, transverse]

/-- A vertex occurrence of a wall in the box of radius `3K` about `z`: its clock and its label are
near `z`.
-/
theorem clock_near (π : RoadPair P g n) (w : World π.U (Bool × ℤ)) (ℓ : Bool × ℤ) (hex :
  ExactShifts g n)
    (ht : Tracks π w ℓ) (z : ℤ × ℤ) (K : ℕ) (a : ℤ)
    (hγa : ∀ i : Fin 2, |abCoord g ((1 / (n : ℝ)) • toPlane ((copyWalk π (gridRoad g n 0 ℓ) w).val.1
      a)) i -
      cellCoord z i| ≤ 3 * (K : ℝ)) :
    |(copyWalk π (gridRoad g n 0 ℓ) w).val.2 a - (longitudinal ℓ.1 z : ℝ)| ≤ 3 * (K : ℝ) + 1 ∧
      |(ℓ.2 : ℝ) - (transverse ℓ.1 z : ℝ)| ≤ 3 * (K : ℝ) + 1 := by
  obtain ⟨h1, h2⟩ := vertex_ab π w ℓ hex ht a
  have hδ := delta_le_one g
  have e1 := hγa (cond ℓ.1 1 0)
  have e2 := hγa (cond ℓ.1 0 1)
  rw [cellCoord_long] at e1
  rw [cellCoord_trans] at e2
  rw [abs_le] at h1 h2 e1 e2 ⊢
  rw [abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2, e1.1, e1.2, e2.1, e2.2]

/-- The corrected cost between two occurrences of the wall `ℓ` with nominal levels in
`[z_∥ - S/2 - 1, z_∥ + S/2 + 4]` is at most the wall sum. -/
theorem wall_bound (π : RoadPair P g n) (w : World π.U (Bool × ℤ)) (ℓ : Bool × ℤ) (S : ℕ) (z : ℤ ×
ℤ) {u u' : ℝ}
    (h1 : (longitudinal ℓ.1 z : ℝ) - ((S / 2 : ℕ) : ℝ) - 1 ≤ (copyWalk π (gridRoad g n 0 ℓ) w).val.2
    u)
    (h2 : (copyWalk π (gridRoad g n 0 ℓ) w).val.2 u ≤ (longitudinal ℓ.1 z : ℝ) + ((S / 2 : ℕ) : ℝ) +
    4)
    (h3 : (longitudinal ℓ.1 z : ℝ) - ((S / 2 : ℕ) : ℝ) - 1 ≤ (copyWalk π (gridRoad g n 0 ℓ) w).val.2
    u')
    (h4 : (copyWalk π (gridRoad g n 0 ℓ) w).val.2 u' ≤ (longitudinal ℓ.1 z : ℝ) +
        ((S / 2 : ℕ) : ℝ) +
    4) :
    |correctedCost π (gridRoad g n 0 ℓ) w u u'| ≤ wallSum π S z ℓ w := by
  have key := abs_correctedCost_le_sum π (gridRoad g n 0 ℓ) w h1 h2 h3 h4
  refine key.trans ?_
  have e1 : (longitudinal ℓ.1 z : ℝ) - ((S / 2 : ℕ) : ℝ) - 1 =
      ((longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ) - 1 : ℤ) : ℝ) := by
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  have e2 : (longitudinal ℓ.1 z : ℝ) + ((S / 2 : ℕ) : ℝ) + 4 =
      ((longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ) + 4 : ℤ) : ℝ) := by
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
  rw [e1, e2, Int.floor_intCast, Int.floor_intCast]
  unfold wallSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
  intro j hj
  rw [Finset.mem_Icc] at hj ⊢
  omega

/-- The entry piece: forward along the perimeter road `ℓP` of the entry side from the corner
occurrence `kp` to its
crossing `ke` with the wall `ℓ` (the occurrence `me` of the wall), then forward along the wall to
  the occurrence `a`. -/
theorem entry_piece (π : RoadPair P g n) (w : World π.U (Bool × ℤ)) (hex : ExactShifts g n) (S K :
ℕ)
    (hKS : 3 * K + 10 ≤ S / 2) (z : ℤ × ℤ) (ℓ : Bool × ℤ) (hTW : Tracks π w ℓ)
    (hTP : Tracks π w (!ℓ.1, longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ)))
    (hτ : |(ℓ.2 : ℝ) - (transverse ℓ.1 z : ℝ)| ≤ 3 * (K : ℝ) + 1) {kp ke me a : ℤ} {pv : ℤ × ℤ}
    (hpv : (copyWalk π (gridRoad g n 0 (!ℓ.1, longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ))) w).val.1 kp =
    pv)
    (hrel : (copyWalk π (gridRoad g n 0 (!ℓ.1, longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ))) w).val.1 ke
        =
      (copyWalk π (gridRoad g n 0 ℓ) w).val.1 me)
    (hkp : |(copyWalk π (gridRoad g n 0 (!ℓ.1, longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ))) w).val.2 kp
        -
      ((transverse ℓ.1 z : ℝ) - ((S / 2 : ℕ) : ℝ))| ≤ 6 * ((g.s : ℝ) / 1000))
    (hke : |(copyWalk π (gridRoad g n 0 (!ℓ.1, longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ))) w).val.2 ke
        -
    ℓ.2| ≤
      6 * ((g.s : ℝ) / 1000))
    (hme : |(copyWalk π (gridRoad g n 0 ℓ) w).val.2 me - ((longitudinal ℓ.1 z : ℝ) - ((S / 2 : ℕ) :
    ℝ))| ≤
      6 * ((g.s : ℝ) / 1000))
    (hca : |(copyWalk π (gridRoad g n 0 ℓ) w).val.2 a - (longitudinal ℓ.1 z : ℝ)| ≤ 3 * (K : ℝ) +
        1) :
    kp ≤ ke ∧ me ≤ a ∧
      ∃ γ : grid.Walk pv ((copyWalk π (gridRoad g n 0 ℓ) w).val.1 a),
        (∀ d ∈ γ.darts, d.fst ∈ boxVertices g n S z ∧ d.snd ∈ boxVertices g n S z) ∧
        walkExcess f.h n w.1 γ =
          forwardExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (!ℓ.1, longitudinal ℓ.1 z - ((S / 2 :
          ℕ) : ℤ))) w)
              (kp : ℝ) (ke : ℝ) +
            forwardExcess f.h n w.1 (copyWalk π (gridRoad g n 0 ℓ) w) (me : ℝ) (a : ℝ) := by
  have h6 := six_delta_le g
  have hK : (3 * K + 10 : ℝ) ≤ ((S / 2 : ℕ) : ℝ) := by exact_mod_cast hKS
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hmonoP := (copyWalk π (gridRoad g n 0 (!ℓ.1, longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ)))
  w).property.2.1
  have hmonoW := (copyWalk π (gridRoad g n 0 ℓ) w).property.2.1
  rw [abs_le] at hkp hke hme hca hτ
  have hkpke : kp ≤ ke := by
    by_contra hlt
    push Not at hlt
    have := hmonoP (show (ke : ℝ) ≤ kp by exact_mod_cast hlt.le)
    linarith [hkp.1, hkp.2, hke.1, hke.2, hτ.1, hτ.2]
  have hmea : me ≤ a := by
    by_contra hlt
    push Not at hlt
    have := hmonoW (show (a : ℝ) ≤ me by exact_mod_cast hlt.le)
    linarith [hme.1, hme.2, hca.1, hca.2]
  refine ⟨hkpke, hmea, ?_⟩
  have hPbox := piece_mem_box π w (!ℓ.1, longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ)) hex hTP S z
    (a₁ := kp) (a₂ := ke) (L := (transverse ℓ.1 z : ℝ) - ((S / 2 : ℕ) : ℝ) - 6 * ((g.s : ℝ) / 1000))
    (U := ℓ.2 + 6 * ((g.s : ℝ) / 1000)) (by linarith [hkp.1]) (by linarith [hke.2])
    (by
      show _ ≤ _
      rw [longitudinal_not]
      linarith)
    (by
      show _ ≤ _
      rw [longitudinal_not]
      linarith [hτ.2])
    (by
      change |((longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ) : ℤ) : ℝ) - (transverse (!ℓ.1) z : ℝ)| ≤ _
      rw [transverse_not, abs_le]
      simp only [Int.cast_sub, Int.cast_natCast]
      constructor <;> linarith)
  have hWbox := piece_mem_box π w ℓ hex hTW S z (a₁ := me) (a₂ := a)
    (L := (longitudinal ℓ.1 z : ℝ) - ((S / 2 : ℕ) : ℝ) - 6 * ((g.s : ℝ) / 1000))
    (U := (longitudinal ℓ.1 z : ℝ) + 3 * (K : ℝ) + 1) (by linarith [hme.1]) (by linarith [hca.2])
    (by linarith) (by linarith) (by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2])
  obtain ⟨γ, hγ, hexc⟩ := twoPiece f.h n w.1
    (copyWalk π (gridRoad g n 0 (!ℓ.1, longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ))) w) (copyWalk π
    (gridRoad g n 0 ℓ) w)
    hkpke hmea hrel (boxVertices g n S z) (fun k h1 h2 => hPbox k h1 h2) (fun k h1 h2 => hWbox k h1
    h2)
  subst hpv
  exact ⟨γ, hγ, hexc⟩

/-- The exit piece: forward along the wall `ℓ'` from the occurrence `a'` to its crossing `me'` with
the perimeter road
`ℓQ` of the exit side (the occurrence `ke'` of the perimeter), then forward along the perimeter to
  the corner `kq`. -/
theorem exit_piece (π : RoadPair P g n) (w : World π.U (Bool × ℤ)) (hex : ExactShifts g n) (S K : ℕ)
    (hKS : 3 * K + 10 ≤ S / 2) (z : ℤ × ℤ) (ℓ : Bool × ℤ) (hTW : Tracks π w ℓ)
    (hTQ : Tracks π w (!ℓ.1, longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ)))
    (hτ : |(ℓ.2 : ℝ) - (transverse ℓ.1 z : ℝ)| ≤ 3 * (K : ℝ) + 1) {a me ke kq : ℤ} {qv : ℤ × ℤ}
    (hqv : (copyWalk π (gridRoad g n 0 (!ℓ.1, longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ))) w).val.1 kq =
    qv)
    (hrel : (copyWalk π (gridRoad g n 0 ℓ) w).val.1 me =
      (copyWalk π (gridRoad g n 0 (!ℓ.1, longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ))) w).val.1 ke)
    (hme : |(copyWalk π (gridRoad g n 0 ℓ) w).val.2 me - ((longitudinal ℓ.1 z : ℝ) + ((S / 2 : ℕ) :
    ℝ))| ≤
      6 * ((g.s : ℝ) / 1000))
    (hke : |(copyWalk π (gridRoad g n 0 (!ℓ.1, longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ))) w).val.2 ke
        -
    ℓ.2| ≤
      6 * ((g.s : ℝ) / 1000))
    (hkq : |(copyWalk π (gridRoad g n 0 (!ℓ.1, longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ))) w).val.2 kq
        -
      ((transverse ℓ.1 z : ℝ) + ((S / 2 : ℕ) : ℝ))| ≤ 6 * ((g.s : ℝ) / 1000))
    (hca : |(copyWalk π (gridRoad g n 0 ℓ) w).val.2 a - (longitudinal ℓ.1 z : ℝ)| ≤ 3 * (K : ℝ) +
        1) :
    a ≤ me ∧ ke ≤ kq ∧
      ∃ γ : grid.Walk ((copyWalk π (gridRoad g n 0 ℓ) w).val.1 a) qv,
        (∀ d ∈ γ.darts, d.fst ∈ boxVertices g n S z ∧ d.snd ∈ boxVertices g n S z) ∧
        walkExcess f.h n w.1 γ =
          forwardExcess f.h n w.1 (copyWalk π (gridRoad g n 0 ℓ) w) (a : ℝ) (me : ℝ) +
            forwardExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (!ℓ.1, longitudinal ℓ.1 z + ((S / 2
            : ℕ) : ℤ))) w)
              (ke : ℝ) (kq : ℝ) := by
  have h6 := six_delta_le g
  have hK : (3 * K + 10 : ℝ) ≤ ((S / 2 : ℕ) : ℝ) := by exact_mod_cast hKS
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hmonoQ := (copyWalk π (gridRoad g n 0 (!ℓ.1, longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ)))
  w).property.2.1
  have hmonoW := (copyWalk π (gridRoad g n 0 ℓ) w).property.2.1
  rw [abs_le] at hkq hke hme hca hτ
  have hame : a ≤ me := by
    by_contra hlt
    push Not at hlt
    have := hmonoW (show (me : ℝ) ≤ a by exact_mod_cast hlt.le)
    linarith [hme.1, hme.2, hca.1, hca.2]
  have hkekq : ke ≤ kq := by
    by_contra hlt
    push Not at hlt
    have := hmonoQ (show (kq : ℝ) ≤ ke by exact_mod_cast hlt.le)
    linarith [hkq.1, hkq.2, hke.1, hke.2, hτ.1, hτ.2]
  refine ⟨hame, hkekq, ?_⟩
  have hWbox := piece_mem_box π w ℓ hex hTW S z (a₁ := a) (a₂ := me)
    (L := (longitudinal ℓ.1 z : ℝ) - 3 * (K : ℝ) - 1)
    (U := (longitudinal ℓ.1 z : ℝ) + ((S / 2 : ℕ) : ℝ) + 6 * ((g.s : ℝ) / 1000)) (by linarith
    [hca.1])
    (by linarith [hme.2]) (by linarith) (by linarith)
    (by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2])
  have hQbox := piece_mem_box π w (!ℓ.1, longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ)) hex hTQ S z
    (a₁ := ke) (a₂ := kq) (L := ℓ.2 - 6 * ((g.s : ℝ) / 1000))
    (U := (transverse ℓ.1 z : ℝ) + ((S / 2 : ℕ) : ℝ) + 6 * ((g.s : ℝ) / 1000)) (by linarith [hke.1])
    (by linarith [hkq.2])
    (by
      show _ ≤ _
      rw [longitudinal_not]
      linarith [hτ.1])
    (by
      show _ ≤ _
      rw [longitudinal_not]
      linarith)
    (by
      change |((longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ) : ℤ) : ℝ) - (transverse (!ℓ.1) z : ℝ)| ≤ _
      rw [transverse_not, abs_le]
      simp only [Int.cast_add, Int.cast_natCast]
      constructor <;> linarith)
  obtain ⟨γ, hγ, hexc⟩ := twoPiece f.h n w.1 (copyWalk π (gridRoad g n 0 ℓ) w)
    (copyWalk π (gridRoad g n 0 (!ℓ.1, longitudinal ℓ.1 z + ((S / 2 : ℕ) : ℤ))) w)
    hame hkekq hrel (boxVertices g n S z) (fun k h1 h2 => hWbox k h1 h2) (fun k h1 h2 => hQbox k h1
    h2)
  subst hqv
  exact ⟨γ, hγ, hexc⟩

end RouteProof

end AhlbergHoffman.Strict.Improvement.AccountingAux
