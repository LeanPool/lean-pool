/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109IsolatedIncidence

/-! Forward and backward generator equations for the literal positive seed. -/

@[expose] public section

open Matrix
open scoped BigOperators

namespace C109IsolatedStationary

open C109CycleReduction C109IsolatedRates C109IsolatedIncidence

/-- Unnormalized stationary masses indexed by the hidden vertices. -/
noncomputable def hiddenMass (n : ℕ) (i : Vertex n) : ℝ := mass n i.val
/-- Hidden-vertex potential row for the all-one killed-system equation. -/
noncomputable def backward (n : ℕ) (i : Vertex n) : ℝ := potential n i.val
/-- Sensor injection vector, supported on the first and second ports. -/
noncomputable def injections (n : ℕ) (i : Vertex n) : ℝ :=
  injectA n * δ 0 i + injectB n * δ (Fin.last (n + 2)) i

/-- Physical edge potentials in the displayed path orientation. -/
noncomputable def edgePotential (n : ℕ) (e : Control n) : ℝ :=
  match e with
  | .inl i => ![(n : ℝ) + 3, 1, -((n : ℝ) + 2)] i
  | .inr _ => -1

/-- Unnormalized physical edge currents. Stationarity is unchanged by the
common mass factor. -/
noncomputable def rawCurrent (n : ℕ) (e : Control n) : ℝ :=
  injectA n * δ a e + injectB n * δ b e - (rateRows n *ᵥ hiddenMass n) e

theorem mass_rate_path (n : ℕ) (i : Path n) :
    (rateRows n *ᵥ hiddenMass n) (path i) = -pathCurrent n := by
  rw [rate_mul_path]
  change -forward n i.val * mass n i.val + mass n (i.val + 1) = -pathCurrent n
  linear_combination -path_flux n i.val

/-- The exact positive site masses satisfy the stationary killed equation
with sensor mass one and the two injections from (B18). -/
theorem stationary_solve (n : ℕ) :
    (incidence n * rateRows n) *ᵥ hiddenMass n = injections n := by
  rw [← mulVec_mulVec]
  funext i
  have hA : (rateRows n *ᵥ hiddenMass n) a = returnA n := by
    rw [rate_mul_a]; simp [hiddenMass, mass]
  have hB : (rateRows n *ᵥ hiddenMass n) b = returnB n * (2 * d n) := by
    rw [rate_mul_b]
    simp [hiddenMass, endpoint_mass]
  have hC : (rateRows n *ᵥ hiddenMass n) c = -chordCurrent n := by
    rw [rate_mul_c]
    change -chordForward n * mass n 0 + mass n (n + 2) = _
    linear_combination -chord_flux n
  have hLast₀ : Fin.last (n + 2) ≠ (0 : Vertex n) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_zero] at hv
    omega
  rcases interior_or_endpoints i with rfl | rfl | ⟨j, rfl⟩
  · rw [left_flow, hA, hC, mass_rate_path]
    simp only [injections, δ, ite_true, mul_one, hLast₀, ite_false, mul_zero, add_zero]
    unfold injectA
    ring
  · rw [right_flow, hB, hC, mass_rate_path]
    simp only [injections, δ, ite_true, mul_one, Ne.symm (hLast₀), ite_false,
      mul_zero, zero_add]
    unfold injectB
    ring
  · have hin : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    have hn : j.castSucc.succ ≠ Fin.last (n + 2) := hin ▸ Fin.castSucc_ne_last _
    rw [interior_flow, mass_rate_path, mass_rate_path, sub_self]
    simp only [injections, δ, Ne.symm (Fin.succ_ne_zero _), hn.symm, ite_false, mul_zero, add_zero]

/-- The given backward potential gives the exact normalized edge differences,
before dividing by its first component. -/
theorem potential_incidence (n : ℕ) : backward n ᵥ* incidence n = edgePotential n := by
  funext e
  rcases e with i | i
  · fin_cases i
    · change (backward n ᵥ* incidence n) a = _
      simp [Matrix.vecMul, dotProduct, incidence, δ, edgePotential, backward, potential, mul_ite]
    · change (backward n ᵥ* incidence n) b = _
      norm_num [Matrix.vecMul, dotProduct, incidence, δ, edgePotential, backward, potential,
        mul_ite]
    · change (backward n ᵥ* incidence n) c = _
      simp [Matrix.vecMul, dotProduct, incidence, δ, edgePotential, backward, potential, mul_ite,
        mul_sub, Finset.sum_sub_distrib]
      ring
  · change (backward n ᵥ* incidence n) (path i) = _
    simpa [Matrix.vecMul, dotProduct, incidence, δ, edgePotential, backward, mul_ite, mul_sub,
      Finset.sum_sub_distrib] using potential_step n i.val

/-- The exact backward row solves the all-one killed-system equation. -/
theorem backward_solve (n : ℕ) :
    backward n ᵥ* (incidence n * rateRows n) = fun _ ↦ 1 := by
  rw [← vecMul_vecMul, potential_incidence]
  funext i
  have hx : (edgePotential n ᵥ* rateRows n) i =
      (((n : ℝ) + 3) * returnA n + ((n : ℝ) + 2) * chordForward n) * δ 0 i +
      (returnB n - ((n : ℝ) + 2)) * δ (Fin.last (n + 2)) i +
      (∑ j : Path n, (forward n j.val * δ j.castSucc i - δ j.succ i)) := by
    simp [Matrix.vecMul, dotProduct, rateRows, controlledRows, edgePotential, Fintype.sum_sum_type,
      Fin.sum_univ_three]
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  rw [hx]
  rcases interior_or_endpoints i with rfl | rfl | ⟨j, rfl⟩
  · simp [δ, Fin.castSucc_eq_zero_iff, mul_ite]
    have hl := left_backward n
    simp only [potential, Nat.cast_zero, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat, sub_zero]
      at hl
    linear_combination hl
  · have hlast (j : Path n) : j.succ = Fin.last (n + 2) ↔ j = Fin.last (n + 1) :=
      Fin.succ_eq_last_succ
    norm_num [δ, hlast, returnB]
  · have hin : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    have hn : j.castSucc.succ ≠ Fin.last (n + 2) := hin ▸ Fin.castSucc_ne_last _
    have hcast (l : Path n) : l.castSucc = j.castSucc.succ ↔ l = j.succ :=
      hin.symm ▸ Fin.castSucc_inj
    norm_num [δ, hn.symm, Ne.symm (Fin.succ_ne_zero _), hcast, mul_ite, Finset.sum_sub_distrib,
      forward]

/-- Exact signs and path constancy of the physical currents in (B16)–(B18). -/
theorem current_values (n : ℕ) :
    rawCurrent n a = chordCurrent n + pathCurrent n ∧
    rawCurrent n b = -chordCurrent n - pathCurrent n ∧
    rawCurrent n c = chordCurrent n ∧
    ∀ i, rawCurrent n (path i) = pathCurrent n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rawCurrent, rate_mul_a]
    simp [δ, hiddenMass, injectA, mass]
    ring
  · rw [rawCurrent, rate_mul_b]
    simp [δ, hiddenMass, endpoint_mass, injectB]
    ring
  · rw [rawCurrent, rate_mul_c]
    norm_num [δ, a, b, c, hiddenMass]
    have hc := chord_flux n
    linear_combination hc
  · intro i
    rw [rawCurrent, mass_rate_path]
    simp [δ]

end C109IsolatedStationary

end
