/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.SmoothAffine

/-! # Coefficientwise rational linear maps of trajectories

The map may depend on the degree. One denominator is cleared across all
degrees and both bases simultaneously. No bound is imposed on rational
numerators. The maps need not preserve brackets. -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.Transport

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s t D H q : ℕ} {F : NilpotentLieFiltration L s} {B : NilpotentLieFiltration M t}
    {e : Basis ι ℚ L} {f : Basis κ ℚ M}
    {a r : Orbit F.realification} {x y : Orbit B.realification} {N : ℝ}

/-- Definitionally the coefficient bounds on the full orbit logarithms,
including the constant term. -/
lemma Quality.presentation (hN : 0 < N) :
    Quality F e N D a r ↔
    (∀ α i, |(e.baseChange ℝ).repr (coefficients a.log α) i| ≤
      (D : ℝ) / monomialScale (fun _ : Unit => N) α) ∧
    ∃ q, 0 < q ∧ q ≤ D ∧ ∀ α,
      (fun i => (e.baseChange ℝ).repr (coefficients r.log α) i) ∈ realDenominatorGrid q := by
  unfold Quality Gridded realCoords
  rw [slow_iff hN]
  simp only [grid_iff, realCoords]

/-- Common allowance for coefficient size and denominator growth under the map. -/
def mapCap (s d m H D : ℕ) := max (d * H * D) (H ^ ((s + 1) * (d * m)) * D)

/-- Each coefficient is obtained from the input by the map assigned to its degree. -/
def ByDegree (S : ℕ → L →ₗ[ℚ] M) (a : Orbit F.realification)
    (x : Orbit B.realification) :=
  ∀ α, coefficients x.log α = (S (deg α)).baseChange ℝ (coefficients a.log α)

variable [Fintype ι]

lemma linear_formula (e : Basis ι ℚ L) (f : Basis κ ℚ M) (S : L →ₗ[ℚ] M)
    (v : ℝ ⊗[ℚ] L) (j : κ) :
    realCoords f (S.baseChange ℝ v) j =
      ∑ i, realCoords e v i * (f.repr (S (e i)) j : ℝ) := by
  conv_lhs => rw [← (e.baseChange ℝ).sum_repr v]
  unfold realCoords
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.baseChange_apply,
    LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul, Rat.smul_def, mul_one]

lemma Slow.by_degree (h : Slow F e N D a) (hN : 0 ≤ N) (S : ℕ → L →ₗ[ℚ] M)
    (hs : ∀ j, j ≤ s → ∀ i k, RationalHeightLE (f.repr (S j (e i)) k) H)
    (hx : ByDegree S a x) : Slow B f N (Fintype.card ι * H * D) x := by
  intro α
  rw [hx]
  by_cases ha : deg α ≤ s
  · have hu := matrix_smooth (fun i k => f.repr (S (deg α) (e i)) k)
      (hs _ ha) (linear_formula e f (S (deg α)) (coefficients a.log α)) le_rfl
      hN (Nat.cast_nonneg _) (h α)
    rw [Nat.cast_mul, Nat.cast_mul]
    exact hu
  · intro i
    rw [a.degreeLE α (lt_of_not_ge ha)]
    simpa [realCoords] using (Nat.cast_nonneg (α := ℝ) (Fintype.card ι * H * D))

variable [Fintype κ]

lemma Gridded.by_degree (h : Gridded F e q r) (hq : 0 < q)
    (S : ℕ → L →ₗ[ℚ] M)
    (hs : ∀ j, j ≤ s → ∀ i k, RationalHeightLE (f.repr (S j (e i)) k) H)
    (hy : ByDegree S r y) :
    ∃ l, 0 < l ∧ l ≤ H ^ ((s + 1) * (Fintype.card ι * Fintype.card κ)) * q ∧ Gridded B f l y := by
  let m : Fin (s + 1) × ι × κ → ℚ := fun z => f.repr (S z.1.val (e z.2.1)) z.2.2
  refine ⟨arrayDenominator m * q, Nat.mul_pos (arrayDenominator_pos _) hq, ?_, ?_⟩
  · apply Nat.mul_le_mul_right
    simpa only [Fintype.card_prod, Fintype.card_fin] using arrayDenominator_le m
      (H := H) (fun z => (hs z.1.val (Nat.le_of_lt_succ z.1.isLt) z.2.1 z.2.2).2)
  · intro α k
    rw [hy]
    by_cases ha : deg α ≤ s
    · rw [linear_formula e f, Finset.mul_sum, Nat.cast_mul]
      apply Whole.sum
      intro i _
      convert (h α i).mul (array_whole m (⟨deg α, Nat.lt_succ_of_le ha⟩, i, k)) using 1
      dsimp only [m]
      ring
    · rw [r.degreeLE α (lt_of_not_ge ha)]
      simp [realCoords, Whole.zero]

theorem Quality.by_degree (h : Quality F e N D a r) (hN : 0 ≤ N) (S : ℕ → L →ₗ[ℚ] M)
    (hs : ∀ j, j ≤ s → ∀ i k, RationalHeightLE (f.repr (S j (e i)) k) H)
    (hx : ByDegree S a x) (hy : ByDegree S r y) :
    Quality B f N (mapCap s (Fintype.card ι) (Fintype.card κ) H D) x y := by
  obtain ⟨ha, q, hq, hd, hr⟩ := h
  obtain ⟨l, hl, hld, hg⟩ := hr.by_degree hq S hs hy
  exact ⟨(ha.by_degree hN S hs hx).mono (le_max_left _ _), l, hl,
    hld.trans ((Nat.mul_le_mul_left _ hd).trans (le_max_right _ _)), hg⟩

theorem Quality.rebase (h : Quality F e N D a r) (hN : 0 ≤ N)
    (b : Basis κ ℚ L) (hb : ∀ i k, RationalHeightLE (b.repr (e i) k) H) :
    Quality F b N (mapCap s (Fintype.card ι) (Fintype.card κ) H D) a r := by
  apply h.by_degree hN (fun _ => LinearMap.id) (fun _ _ => hb)
  · intro α
    simp
  · intro α
    simp

end Chowla.Transport
