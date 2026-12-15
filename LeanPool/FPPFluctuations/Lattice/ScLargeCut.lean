/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScCell.Defs
public import LeanPool.FPPFluctuations.Lattice.BK.Defs
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationRestricted
import Mathlib.Data.Nat.Find
import Mathlib.Order.Fin.Tuple

/-!
# Capped displacement cuts and strict path witnesses

From `paper/lattice/scales.tex`, lines 333 and 346.

The displacement cuts count the cap in full pieces, with a possible short terminal
piece in the uncapped case. Strict path witnesses use the actual endpoints of each piece.
-/

public section

namespace FPPLattice

open CurvatureVariance
open scoped NNReal BigOperators

private theorem sc_exists_index_cuts {a : ℝ} (ha : 0 < a) {len : ℕ}
    (d : ℕ → ℕ → ℝ) (hdiag : ∀ i, d i i = 0)
    (hadvance : ∀ i j, j < len → d i (j + 1) ≤ d i j + a / 10)
    (cap start : ℕ) (hstart : start ≤ len) :
    ∃ (m : ℕ) (cut : Fin (m + 1) → ℕ) (capped : Bool),
      m ≤ cap ∧ cut 0 = start ∧ StrictMono cut ∧ cut (Fin.last m) ≤ len ∧
      (if capped then m = cap else cut (Fin.last m) = len) ∧
      ∀ i : Fin m,
        d (cut i.castSucc) (cut i.succ) ≤ a + a / 10 ∧
          (a ≤ d (cut i.castSucc) (cut i.succ) ∨ (capped = false ∧ i.succ = Fin.last m)) := by
  induction cap generalizing start with
  | zero =>
    exact ⟨0, fun _ => start, true, le_rfl, rfl, Subsingleton.strictMono (fun _ : Fin 1 => start),
      hstart, rfl, fun i => Fin.elim0 i⟩
  | succ cap ih =>
    classical
    by_cases hcross : ∃ j, start < j ∧ j ≤ len ∧ a ≤ d start j
    · let j := Nat.find hcross
      obtain ⟨hsj, hjlen, hjfull⟩ := Nat.find_spec hcross
      change start < j at hsj
      change j ≤ len at hjlen
      change a ≤ d start j at hjfull
      have hjpred : j - 1 + 1 = j := by omega
      have hbefore : d start (j - 1) < a := by
        by_cases heq : j - 1 = start
        · rwa [heq, hdiag]
        · exact lt_of_not_ge fun h =>
            Nat.find_min hcross (show j - 1 < j by omega)
              ⟨by omega, by omega, h⟩
      have hjupper : d start j ≤ a + a / 10 := by
        have h := hadvance start (j - 1) (by omega)
        rw [hjpred] at h
        exact h.trans (add_le_add_left hbefore.le _)
      obtain ⟨m, cut, capped, hm, hzero, hmono, hend, hfinish, hpieces⟩ := ih j hjlen
      refine ⟨m + 1, Fin.cons start cut, capped, Nat.succ_le_succ hm, Fin.cons_zero ..,
        Fin.strictMono_cons.mpr ⟨?_, hmono⟩, ?_, ?_, ?_⟩
      · intro i
        have hi := hmono.monotone (Fin.zero_le i)
        rw [hzero] at hi
        exact hsj.trans_le hi
      · simpa only [Fin.cons_last] using hend
      · cases capped
        · change _ = len
          rw [Fin.cons_last]
          exact hfinish
        · exact congrArg Nat.succ (show m = cap from hfinish)
      · intro i
        cases i using Fin.cases with
        | zero =>
          rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hzero]
          exact ⟨hjupper, Or.inl hjfull⟩
        | succ i =>
          rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
          obtain ⟨hupper, hfull | ⟨hc, hlast⟩⟩ := hpieces i
          · exact ⟨hupper, Or.inl hfull⟩
          · exact ⟨hupper, Or.inr ⟨hc, congrArg Fin.succ hlast⟩⟩
    · by_cases heq : start = len
      · exact ⟨0, fun _ => start, false, Nat.zero_le _, rfl, Subsingleton.strictMono (fun _ : Fin 1
        => start),
          hstart, heq, fun i => Fin.elim0 i⟩
      · have hlt : start < len := lt_of_le_of_ne hstart heq
        have hshort : d start len < a := lt_of_not_ge fun h => hcross ⟨len, hlt, le_rfl, h⟩
        refine ⟨1, Fin.cons start (fun _ : Fin 1 => len), false, Nat.succ_le_succ (Nat.zero_le _),
          Fin.cons_zero .., Fin.strictMono_cons.mpr ⟨fun _ => hlt, Subsingleton.strictMono _⟩,
          ?_, ?_, ?_⟩
        · simp only [Fin.cons_last, le_rfl]
        · exact Fin.cons_last ..
        · intro i
          have hi : i = 0 := Subsingleton.elim _ _
          subst i
          exact ⟨hshort.le.trans (le_add_of_nonneg_right (by positivity)), Or.inr ⟨rfl, rfl⟩⟩

private theorem sc_displacement_add_le (n t w : ℝ) (x y : Vertex 1) :
    max |scCoordR n (x + y)| |scCoordY t w (x + y)| ≤
      max |scCoordR n x| |scCoordY t w x| + max |scCoordR n y| |scCoordY t w y| := by
  have hR : scCoordR n (x + y) = scCoordR n x + scCoordR n y := by
    simp only [scCoordR, Prod.fst_add, Int.cast_add, add_div]
  have hY : scCoordY t w (x + y) = scCoordY t w x + scCoordY t w y := by
    simp only [scCoordY, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add, ← add_div]
    congr 1
    ring
  rw [hR, hY]
  exact max_le
    ((abs_add_le ..).trans (add_le_add (le_max_left ..) (le_max_left ..)))
    ((abs_add_le ..).trans (add_le_add (le_max_right ..) (le_max_right ..)))

theorem sc_exists_displacement_cuts {n t w a : ℝ} (_hn : 0 < n) (_hw : 0 < w)
    (ha : 0 < a) {u v : Vertex 1}
    (γ : (latticeGraph 1).Walk u v)
    (hstep : ∀ i : ℕ, i < γ.length →
      let z := γ.getVert (i + 1) - γ.getVert i
      max |scCoordR n z| |scCoordY t w z| ≤ a / 10)
    (cap : ℕ) (_hcap : 1 ≤ cap) :
    ∃ (m : ℕ) (cut : Fin (m + 1) → ℕ) (capped : Bool),
      m ≤ cap ∧ cut 0 = 0 ∧ StrictMono cut ∧ cut (Fin.last m) ≤ γ.length ∧
      (if capped then m = cap else cut (Fin.last m) = γ.length) ∧
      ∀ i : Fin m,
        let z := γ.getVert (cut i.succ) - γ.getVert (cut i.castSucc)
        let d := max |scCoordR n z| |scCoordY t w z|
        d ≤ a + a / 10 ∧ (a ≤ d ∨ (capped = false ∧ i.succ = Fin.last m)) := by
  let d (i j : ℕ) :=
    max |scCoordR n (γ.getVert j - γ.getVert i)| |scCoordY t w (γ.getVert j - γ.getVert i)|
  refine sc_exists_index_cuts ha d ?_ ?_ cap 0 (Nat.zero_le _)
  · intro i
    simp [d, scCoordR, scCoordY]
  · intro i j hj
    have hz : γ.getVert (j + 1) - γ.getVert i =
        (γ.getVert j - γ.getVert i) + (γ.getVert (j + 1) - γ.getVert j) := by abel
    dsimp only [d]
    conv_lhs => rw [hz]
    exact (sc_displacement_add_le n t w _ _).trans (add_le_add_right (hstep j hj) _)

/-- Witnesses for a strict cheap self-avoiding step. The threshold may depend on its actual
displacement.
-/
@[expose] noncomputable def scStepWitness (S T : Set (Vertex 1)) (β : Vertex 1 → Vertex 1 → ℝ) :
    Set (Finset (Edge 1) × ℝ) :=
  {p | ∃ u ∈ S, ∃ v ∈ T, ∃ γ : (latticeGraph 1).Walk u v,
    γ.IsPath ∧ p.1 = (γ.darts.map (fun d => (⟨d.edge, d.edge_mem⟩ : Edge 1))).toFinset ∧ p.2 =
      β u v}

theorem sc_witnessEvent_step_subset (S T : Set (Vertex 1)) (β : Vertex 1 → Vertex 1 → ℝ) :
    witnessEvent (scStepWitness S T β) ⊆
      {ω | ∃ u ∈ S, ∃ v ∈ T, (passageTime ω u v : ℝ) < β u v} := by
  rintro ω ⟨p, hp, hsum⟩
  obtain ⟨u, hu, v, hv, γ, hpath, hedges, hthreshold⟩ := hp
  change p.1 = Infra.FPP.walkEdgeFinset γ at hedges
  rw [hedges, hthreshold, ← Infra.FPP.walkCost_eq_sum_walkEdgeFinset ω γ hpath] at hsum
  exact ⟨u, hu, v, hv, (NNReal.coe_le_coe.2 (Infra.FPP.passageTime_le_walkCost ω γ)).trans_lt hsum⟩

end FPPLattice
