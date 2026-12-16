/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxCone
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OrderedPieces
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConeConstants

/-!
# Helpers for `extraction_coarse`: the removed set and the retained geometry

The abstract form of `orderedPieces` with `coneConstants` for the cone matrices `Emat s θ`: for
points
`P i` of the `(A,B)` plane with consecutive displacements of max-norm in `[K/2, 2K]`, the
displacements outside the cone
`coneAB s θ'` being the bad ones, there is a removed set `R` containing the bad indices, of
cardinality at most
`Crem * #bad`, such that the retained cell corners are ordered in the `E_θ`-coordinates up to the
explicit error
`30 K + 6 B₀`, lie between the coordinates of the initial and terminal positions, and have bounded
multiplicity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux

theorem ordered_part {s θ θ' K B₀ : ℝ} (hs0 : 0 ≤ s) (hs : s < 1 / 4) (hθ' : 0 < θ') (hθθ' : θ' < θ)
    (hθ : θ ≤ 1 / 2) (hK : 1 ≤ K) (hB₀ : 0 ≤ B₀) :
    ∃ Crem : ℝ, 0 ≤ Crem ∧ ∀ (m' : ℕ) (P : ℕ → Fin 2 → ℝ),
      (∀ i < m', K / 2 ≤ ‖P (i + 1) - P i‖ ∧ ‖P (i + 1) - P i‖ ≤ 2 * K) →
      ∀ bad : Finset ℕ, bad ⊆ Finset.range m' →
      (∀ i < m', i ∉ bad → P (i + 1) - P i ∈ coneAB s θ') →
      ∃ R : Finset ℕ, bad ⊆ R ∧ R ⊆ Finset.range m' ∧ (R.card : ℝ) ≤ Crem * (bad.card : ℝ) ∧
        ∀ (Pend : Fin 2 → ℝ) (Cq : ℕ → ℤ × ℤ), ‖P 0‖ ≤ 3 * K → ‖P m' - Pend‖ ≤ 3 * K →
          (∀ i < m', ‖cellCoord (Cq i) - P i‖ ≤ B₀) →
          (∀ i ∈ Finset.range m' \ R, ∀ j ∈ Finset.range m' \ R, i < j → ∀ r : Fin 2,
              -(30 * K + 6 * B₀) ≤ (Einvm s θ *ᵥ (cellCoord (Cq j) - cellCoord (Cq i))) r) ∧
          (∀ i ∈ Finset.range m' \ R, ∀ r : Fin 2,
              -(30 * K + 6 * B₀) ≤ (Einvm s θ *ᵥ cellCoord (Cq i)) r ∧
              (Einvm s θ *ᵥ cellCoord (Cq i)) r ≤ (Einvm s θ *ᵥ Pend) r + (30 * K + 6 * B₀)) ∧
          (∀ z : ℤ × ℤ, (((Finset.range m' \ R).filter (fun i => Cq i = z)).card : ℝ) ≤
              1 + 16 * (6 * K + 6 * B₀) / K) := by
  have hKpos : 0 < K := by linarith
  have hθpos : 0 < θ := hθ'.trans hθθ'
  have hs2 : s ^ 2 ≠ 1 := by nlinarith
  have hθ2 : θ ^ 2 ≠ 1 := by nlinarith
  have hdet : (Emat s θ).det ≠ 0 :=
    det_ne_zero_of_mem_Efam hs2 _ (Emat_mem_Efam hθpos.le hθ)
  have hinv := Emat_inv hs2 hθ2
  obtain ⟨κ₀, hκ₀, hlow, -⟩ := coneConstants (Emat s θ) hdet (coneAB s θ') (isClosed_coneAB s θ')
    (coneAB_smul s θ') (by
      intro v hv hv0
      rw [hinv]
      exact Einvm_hint hs0 hs hθ' hθθ' hθ v hv hv0)
  rw [hinv] at hlow
  obtain ⟨ρ, hρ⟩ := orderedPieces K (κ₀ / 2) (1 / 4) 6 (3 * B₀) hKpos (by positivity) (by norm_num)
    (by norm_num) (by positivity)
  refine ⟨1 + 4 * 6 / (κ₀ / 2), by positivity, ?_⟩
  intro m' P hgap bad hbad hgood
  have hθ0 : 0 ≤ θ := hθpos.le
  have hb : ∀ (v : Fin 2 → ℝ) (r : Fin 2), |(Einvm s θ *ᵥ v) r| ≤ 3 * ‖v‖ :=
    fun v r => Einvm_bound hs0 hs hθ0 hθ v r
  have hsub : ∀ (u v : Fin 2 → ℝ) (r : Fin 2),
      (Einvm s θ *ᵥ u) r - (Einvm s θ *ᵥ v) r = (Einvm s θ *ᵥ (u - v)) r := by
    intro u v r
    rw [Matrix.mulVec_sub]
    rfl
  set p : ℕ → ℝ × ℝ := fun i => ((Einvm s θ *ᵥ P i) 0, (Einvm s θ *ᵥ P i) 1) with hp
  have h1 : ∀ i < m', |(p (i + 1)).1 - (p i).1| ≤ 6 * K ∧ |(p (i + 1)).2 - (p i).2| ≤ 6 * K := by
    intro i hi
    obtain ⟨-, h2K⟩ := hgap i hi
    have e0 := hb (P (i + 1) - P i) 0
    have e1 := hb (P (i + 1) - P i) 1
    rw [← hsub] at e0 e1
    exact ⟨by simp only [hp]; linarith, by simp only [hp]; linarith⟩
  have h2 : ∀ i < m', i ∉ bad → (κ₀ / 2) * K ≤ (p (i + 1)).1 - (p i).1 ∧
      (κ₀ / 2) * K ≤ (p (i + 1)).2 - (p i).2 ∧
      (1 / 4) * K ≤ ((p (i + 1)).1 - (p i).1) + ((p (i + 1)).2 - (p i).2) := by
    intro i hi hib
    obtain ⟨hlo, -⟩ := hgap i hi
    have hv : P (i + 1) - P i ∈ coneAB s θ' := hgood i hi hib
    have hvn : K / 2 ≤ ‖P (i + 1) - P i‖ := hlo
    obtain ⟨l0, l1⟩ := hlow _ hv
    have d0 := hsub (P (i + 1)) (P i) 0
    have d1 := hsub (P (i + 1)) (P i) 1
    have hw0 : 0 ≤ (Einvm s θ *ᵥ (P (i + 1) - P i)) 0 := by
      have : 0 ≤ κ₀ * ‖P (i + 1) - P i‖ := by positivity
      linarith
    have hw1 : 0 ≤ (Einvm s θ *ᵥ (P (i + 1) - P i)) 1 := by
      have : 0 ≤ κ₀ * ‖P (i + 1) - P i‖ := by positivity
      linarith
    have hE := Emat_bound hs0 hs hθ0 hθ (Einvm s θ *ᵥ (P (i + 1) - P i)) (fun r => by
      fin_cases r
      · exact hw0
      · exact hw1)
    rw [Emat_mulVec_Einvm hs2 hθ2] at hE
    have k1 : κ₀ / 2 * K ≤ κ₀ * ‖P (i + 1) - P i‖ := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · simp only [hp]; linarith
    · simp only [hp]; linarith
    · simp only [hp]; linarith
  obtain ⟨hbs, hRs, hcard, hq⟩ := hρ m' p bad hbad h1 h2
  refine ⟨ρ m' p bad, hbs, hRs, ?_, ?_⟩
  · have : (1 + 4 * 6 / (κ₀ / 2)) = 1 + 4 * 6 / (κ₀ / 2) := rfl
    exact hcard
  intro Pend Cq hP0 hPend hCq
  set q : ℕ → ℝ × ℝ := fun i =>
    ((Einvm s θ *ᵥ cellCoord (Cq i)) 0, (Einvm s θ *ᵥ cellCoord (Cq i)) 1) with hqd
  have hqp : ∀ i < m', |(q i).1 - (p i).1| ≤ 3 * B₀ ∧ |(q i).2 - (p i).2| ≤ 3 * B₀ := by
    intro i hi
    have e0 := hb (cellCoord (Cq i) - P i) 0
    have e1 := hb (cellCoord (Cq i) - P i) 1
    rw [← hsub] at e0 e1
    have := hCq i hi
    exact ⟨by simp only [hqd, hp]; linarith, by simp only [hqd, hp]; linarith⟩
  obtain ⟨hpair, hend, hmult⟩ := hq q hqp
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj hij r
    obtain ⟨a0, a1⟩ := hpair i hi j hj hij
    rw [Matrix.mulVec_sub]
    fin_cases r
    · simp only [hqd] at a0
      change -(30 * K + 6 * B₀) ≤
        (Einvm s θ *ᵥ cellCoord (Cq j)) 0 - (Einvm s θ *ᵥ cellCoord (Cq i))
        0
      linarith
    · simp only [hqd] at a1
      change -(30 * K + 6 * B₀) ≤
        (Einvm s θ *ᵥ cellCoord (Cq j)) 1 - (Einvm s θ *ᵥ cellCoord (Cq i))
        1
      linarith
  · intro i hi r
    obtain ⟨l0, l1, u0, u1⟩ := hend i hi
    have hl : ∀ r : Fin 2, -(6 * K + 3 * B₀) ≤
        (Einvm s θ *ᵥ cellCoord (Cq i)) r - (Einvm s θ *ᵥ P 0) r := by
      intro r
      fin_cases r
      · exact l0
      · exact l1
    have hu : ∀ r : Fin 2, -(6 * K + 3 * B₀) ≤
        (Einvm s θ *ᵥ P m') r - (Einvm s θ *ᵥ cellCoord (Cq i)) r := by
      intro r
      fin_cases r
      · exact u0
      · exact u1
    have hP0r := hb (P 0) r
    have hPe := hb (P m' - Pend) r
    rw [← hsub] at hPe
    have hP0' : |(Einvm s θ *ᵥ P 0) r| ≤ 9 * K := by linarith
    rw [abs_le] at hP0' hPe
    have hl' := hl r
    have hu' := hu r
    constructor <;> linarith [hP0'.1, hP0'.2, hPe.1, hPe.2]
  · intro z
    have hsubset : (Finset.range m' \ ρ m' p bad).filter (fun i => Cq i = z) ⊆
        (Finset.range m' \ ρ m' p bad).filter (fun i => q i = ((Einvm s θ *ᵥ cellCoord z) 0,
          (Einvm s θ *ᵥ cellCoord z) 1)) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      rw [← hi.2]
    have hc := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hsubset)
    refine hc.trans ((hmult _).trans (le_of_eq ?_))
    field_simp
    ring

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
