/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.FoldingBudget
public import LeanPool.Hilbert16.Proof.PositiveWord.ChartRepresentation

/-! # Folding Raw Taylor -/

@[expose] public section

namespace Hilbert16

open Set
open scoped Topology

/-- The literal raw states have the uniform C² Taylor expansion of source §3.3,
lines 343–350. Proof: package the three source word pairs and the coordinate pair
as analytic interval charts with global evaluator identities. Apply finite-path
regularity. Its state agrees with the raw state on the open target neighborhood;
for the zero prefix use the coordinate's right inverse. Its transported field is
exactly the displayed finite sum. Equality on this open neighborhood identifies
all ambient derivatives, including those at endpoints. Finally choose H so 1/h
is inside the common Taylor radius whenever h≥H. -/
theorem folding_raw_taylor
    (d : FoldingBudget.Data) (N n b m : ℕ)
    (L lower upper : ℝ) (hL : 0 < L) (hlower : 0 < lower) (hI : lower < upper)
    (hwords : FoldingBudget.InputWords d (Icc lower upper) n b) :
    let χ := FoldingBudget.coordinate d m L
    let χinv := FoldingBudget.coordinateInv d m L
    let J := χ '' Icc lower upper
    let G := fun j z ↦ deriv χ (χinv z) *
      (((FoldingBudget.steps d N).take j).map
        (fun s ↦ s.2 * WeightCoordinate.weight m (d.source s.1).eval (χinv z))).sum
    ∃ H : ℕ, 1 ≤ H ∧ ∃ A : ℝ, 0 ≤ A ∧
      (∀ j ≤ 2 * N + 2, ∀ z ∈ J, ContDiffAt ℝ 2 (G j) z) ∧
      (∀ h : ℕ, H ≤ h → ∀ j ≤ 2 * N + 2, ∀ z ∈ J,
        ContDiffAt ℝ 2 (FoldingBudget.state d N m L (h : ℝ)⁻¹ j) z) ∧
      (∀ h : ℕ, H ≤ h → ∀ j ≤ 2 * N + 2, ∀ k ≤ 2, ∀ z ∈ J,
        |iteratedDeriv k (fun y ↦ FoldingBudget.state d N m L (h : ℝ)⁻¹ j y - y +
          G j y / (h : ℝ)) z| ≤ A / (h : ℝ)^2) := by
  classical
  intro χ χinv J G
  have hsrc (r : Fin 3) := hwords.2.2.2.2.2.2 r
  have hex (r : Fin 3) := PositiveWord.exists_chart_representation
    (d.source r) (d.sourceInv r) lower upper hlower hI
    (hsrc r).2.2.1 (hsrc r).2.2.2.1 (hsrc r).2.2.2.2.1
  choose B hB hBe hBi using hex
  obtain ⟨e, hIe, _, _, he, hei, heW, heG, _⟩ :=
    FoldingBudget.coordinate_chart d n b m L lower upper hL hlower hI hwords
  have hX := heW.mono hIe
  have hY : (FoldingBudget.inverseCoordinateWord d m L hL).LegalOn
      ((FoldingBudget.coordinateWord d m L hL).eval '' Icc lower upper) := by
    apply heG.mono
    rintro y ⟨x, hx, rfl⟩
    rw [FoldingBudget.coordinateWord_eval, ← he]
    exact e.map_source (hIe hx)
  have hXi (x : ℝ) (hx : x ∈ Icc lower upper) :
      (FoldingBudget.inverseCoordinateWord d m L hL).eval
        ((FoldingBudget.coordinateWord d m L hL).eval x) = x := by
    rw [FoldingBudget.coordinateWord_eval, FoldingBudget.inverseCoordinateWord_eval,
      ← he, ← hei]
    exact e.left_inv (hIe hx)
  obtain ⟨X, hXrep, hXe, hXiEval⟩ := PositiveWord.exists_chart_representation
    _ _ lower upper hlower hI hX hY hXi
  have hχ : (fun x ↦ X x) = χ := hXe.trans
    (funext (FoldingBudget.coordinateWord_eval d m L hL))
  have hχinv : (fun x ↦ X.symm x) = χinv := hXiEval.trans
    (funext (FoldingBudget.inverseCoordinateWord_eval d m L hL))
  let c := FoldingBudget.steps d N
  have hlen : c.length = 2 * N + 2 := by simp [c, FoldingBudget.steps]; omega
  obtain ⟨ε, hε, U, hU, _, hJU, _, hUX, _, hreg, _, hfirst,
    A, hA, ρ, hρ, hρε, hTaylor⟩ :=
    FinitePathRegularity.finite_path_regularity m c B X d.source d.sourceInv
      _ _ lower upper hlower hI (fun s _ ↦ hB s.1) hXrep
  dsimp only at hreg hfirst hTaylor
  let E := fun j η z ↦ X ((c.take j).foldl
    (fun y s ↦ (B s.1).symm ((ExactPowerFlows.word m (-s.2) η).eval (B s.1 y)))
    (X.symm z))
  have hJsub : J ⊆ U := by simpa only [J, ← hχ] using hJU
  have hfield (j : ℕ) : (fun z ↦ deriv (fun x ↦ X x) (X.symm z) *
      ((c.take j).map (fun s ↦ s.2 * Real.rpow (B s.1 (X.symm z)) (-(m : ℝ)) /
        deriv (fun y ↦ B s.1 y) (X.symm z))).sum) = G j := by
    simp only [hχ, hχinv, hBe, G, WeightCoordinate.weight, mul_div_assoc, c]
  have hE (j : ℕ) (η : ℝ) : EqOn (E j η)
      (FoldingBudget.state d N m L η j) U := by
    intro z hz
    by_cases hj : j = 0
    · subst j
      simp only [E, List.take_zero, List.foldl_nil, FoldingBudget.state, ite_true]
      exact X.right_inv (hUX hz)
    · simp only [E, FoldingBudget.state, ite_eq_right (fun h ↦ (hj h).elim), hχ, hχinv, hBe, hBi,
        FoldingBudget.runSteps, FoldingBudget.sourceMap, ExactPowerFlows.conjugateWord,
        PositiveWord.eval_append, c]
      rfl
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hρ
  have hη (h : ℕ) (hh : t + 1 ≤ h) : |(h : ℝ)⁻¹| < ρ := by
    have hp : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    rw [abs_of_pos (inv_pos.mpr hp)]
    calc
      (h : ℝ)⁻¹ ≤ ((t : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (by exact_mod_cast hh)
      _ < ρ := by simpa only [one_div] using ht
  refine ⟨t + 1, by omega, A, hA, ?_, ?_, ?_⟩
  · intro j hj z hz
    have := (hfirst j (hlen ▸ hj)).2.1 z (hJsub hz)
    rw [hfield] at this
    exact this.contDiffAt
  · intro h hh j hj z hz
    have hr := (hreg j (hlen ▸ hj)).1 (h⁻¹, z)
      ⟨(abs_lt.mp ((hη h hh).trans hρε)), hJsub hz⟩
    have hc : ContDiffAt ℝ 2 (E j (h : ℝ)⁻¹) z :=
      (hr.comp (analyticAt_const.prod analyticAt_id)).contDiffAt
    exact hc.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (hU.mem_nhds (hJsub hz)) (fun y hy ↦ (hE j _ hy).symm))
  · intro h hh j hj k hk z hz
    have ht := hTaylor (h : ℝ)⁻¹ (hη h hh).le j (hlen ▸ hj) k hk z
      (by simpa only [J, ← hχ] using hz)
    have hfieldp (z : ℝ) := congrFun (hfield j) z
    simp_rw [hfieldp] at ht
    have heq : EqOn (fun y ↦ E j (h : ℝ)⁻¹ y - y + (h : ℝ)⁻¹ * G j y)
        (fun y ↦ FoldingBudget.state d N m L (h : ℝ)⁻¹ j y - y + G j y / (h : ℝ)) U := by
      intro y hy
      dsimp only
      rw [hE j _ hy]
      ring
    change |iteratedDeriv k (fun y ↦ E j (h : ℝ)⁻¹ y - y + (h : ℝ)⁻¹ * G j y) z| ≤ _ at ht
    rw [heq.iteratedDeriv_of_isOpen hU k (hJsub hz)] at ht
    simpa only [inv_pow, div_eq_mul_inv] using ht

end Hilbert16
