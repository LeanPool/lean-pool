/-
Copyright (c) 2026 Ben Cassie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ben Cassie
-/
/-
MIT License

Copyright (c) 2026 Ben Cassie

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.Kuramoto.Discrete
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Detuned fleet clocks and one local memory value

The drift floor for a locked, memoryless Kuramoto clock is a textbook Kuramoto
fact. The result here is the machine-checked **equilibrium-level separation**:
one local memory value per node permits zero-skew locked states for arbitrary
natural frequencies, while every locked memoryless state with unequal
frequencies has positive skew. No convergence of the memory protocol is claimed.
-/

@[expose] public section

namespace Kuramoto

open Finset Real

variable {N : ℕ} [NeZero N]

/-- The neighbour correction visible to node `i`. -/
noncomputable def localCoupling (W : Fin N → Fin N → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j, W i j * sin (θ j - θ i)

/-- A detuned Euler step with natural frequencies. -/
noncomputable def detunedStep (K h : ℝ) (W : Fin N → Fin N → ℝ)
    (ω θ : Fin N → ℝ) : Fin N → ℝ :=
  fun i => θ i + h * (ω i + K * localCoupling W θ i)

omit [NeZero N] in
/-- Zero natural frequencies recover the existing homogeneous Euler step. -/
lemma detunedStep_zero_eq_discreteStep (K h : ℝ) (W : Fin N → Fin N → ℝ)
    (θ : Fin N → ℝ) :
    detunedStep K h W (fun _ => 0) θ = discreteStep K h N W θ := by
  funext i
  simp [detunedStep, discreteStep, weightedKuramotoF, localCoupling]

/-- All phases advance by the same increment `h * Ω` in a locked state. -/
def DetunedLocked (K h : ℝ) (W : Fin N → Fin N → ℝ)
    (ω θ : Fin N → ℝ) (Ω : ℝ) : Prop :=
  ∀ i, detunedStep K h W ω θ i = θ i + h * Ω

/-- Local integral action: each node stores its own drift estimate `ν i` and
uses only its own phase and the phases of neighbours in its update. -/
noncomputable def memoryStep (K h γ : ℝ) (W : Fin N → Fin N → ℝ)
    (ω θ ν : Fin N → ℝ) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (fun i => θ i + h * (ω i - ν i + K * localCoupling W θ i),
   fun i => ν i - h * γ * K * localCoupling W θ i)

/-- A locked memory state advances all phases by `h * Ω` and leaves each
stored estimate unchanged. -/
def MemoryLocked (K h γ : ℝ) (W : Fin N → Fin N → ℝ)
    (ω θ ν : Fin N → ℝ) (Ω : ℝ) : Prop :=
  (∀ i, (memoryStep K h γ W ω θ ν).1 i = θ i + h * Ω) ∧
  (∀ i, (memoryStep K h γ W ω θ ν).2 i = ν i)

private lemma phase_diff_abs_le (θ : Fin N → ℝ) (i j : Fin N) :
    |θ j - θ i| ≤ diameter θ := by
  rw [abs_le]
  have hiU : θ i ≤ phaseMax θ := Finset.le_sup' θ (mem_univ i)
  have hjU : θ j ≤ phaseMax θ := Finset.le_sup' θ (mem_univ j)
  have hiL : phaseMin θ ≤ θ i := Finset.inf'_le θ (mem_univ i)
  have hjL : phaseMin θ ≤ θ j := Finset.inf'_le θ (mem_univ j)
  unfold diameter
  constructor <;> linarith

private lemma coupling_abs_le (K R : ℝ) (hK : 0 ≤ K)
    (W : Fin N → Fin N → ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (hrow : ∀ i, rowSum N W i ≤ R) (θ : Fin N → ℝ) (i : Fin N) :
    |K * localCoupling W θ i| ≤ K * R * diameter θ := by
  have hterm : ∀ j, |W i j * sin (θ j - θ i)| ≤ W i j * diameter θ := by
    intro j
    rw [abs_mul, abs_of_nonneg (hW i j)]
    apply mul_le_mul_of_nonneg_left _ (hW i j)
    exact Real.abs_sin_le_abs.trans (phase_diff_abs_le θ i j)
  have hcoupling : localCoupling W θ i =
      ∑ j ∈ univ.erase i, W i j * sin (θ j - θ i) := by
    unfold localCoupling
    exact (Finset.sum_erase (s := univ) (a := i)
      (f := fun j => W i j * sin (θ j - θ i)) (by simp)).symm
  have hsum : |localCoupling W θ i| ≤ rowSum N W i * diameter θ := by
    rw [hcoupling]
    unfold rowSum
    calc
      |∑ j ∈ univ.erase i, W i j * sin (θ j - θ i)|
          ≤ ∑ j ∈ univ.erase i, |W i j * sin (θ j - θ i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ univ.erase i, W i j * diameter θ :=
        Finset.sum_le_sum (fun j _ => hterm j)
      _ = (∑ j ∈ univ.erase i, W i j) * diameter θ := by rw [Finset.sum_mul]
  have hD : 0 ≤ diameter θ := by
    have iU : θ i ≤ phaseMax θ := Finset.le_sup' θ (mem_univ i)
    have iL : phaseMin θ ≤ θ i := Finset.inf'_le θ (mem_univ i)
    unfold diameter
    linarith
  calc
    |K * localCoupling W θ i| = K * |localCoupling W θ i| := by
      rw [abs_mul, abs_of_nonneg hK]
    _ ≤ K * (rowSum N W i * diameter θ) := mul_le_mul_of_nonneg_left hsum hK
    _ ≤ K * (R * diameter θ) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hrow i) hD) hK
    _ = K * R * diameter θ := by ring

omit [NeZero N] in
private lemma detuned_locked_balance (K h : ℝ) (hh : h ≠ 0)
    (W : Fin N → Fin N → ℝ) (ω θ : Fin N → ℝ) (Ω : ℝ)
    (hl : DetunedLocked K h W ω θ Ω) (i : Fin N) :
    Ω - ω i = K * localCoupling W θ i := by
  have hi := hl i
  unfold detunedStep at hi
  have hmul : h * (ω i + K * localCoupling W θ i) = h * Ω := by linarith
  have heq := mul_left_cancel₀ hh hmul
  linarith

/-- The textbook locked-state drift floor, stated without division. -/
theorem detuned_locked_drift_le (K h R : ℝ) (hK : 0 < K) (hh : h ≠ 0)
    (W : Fin N → Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hrow : ∀ i, rowSum N W i ≤ R)
    (ω θ : Fin N → ℝ) (Ω : ℝ) (hl : DetunedLocked K h W ω θ Ω) :
    phaseMax ω - phaseMin ω ≤ 2 * K * R * diameter θ := by
  obtain ⟨iM, _, hiM⟩ := Finset.exists_mem_eq_sup' univ_nonempty ω
  obtain ⟨im, _, him⟩ := Finset.exists_mem_eq_inf' univ_nonempty ω
  have hM := coupling_abs_le K R hK.le W hW hrow θ iM
  have hm := coupling_abs_le K R hK.le W hW hrow θ im
  rw [← detuned_locked_balance K h hh W ω θ Ω hl] at hM hm
  rw [abs_le] at hM hm
  unfold phaseMax phaseMin
  rw [hiM, him]
  linarith

/-- Positive drift spread forces a positive phase diameter in every
memoryless locked state. -/
theorem detuned_locked_diameter_ge (K h R : ℝ) (hK : 0 < K) (hh : h ≠ 0)
    (hR : 0 < R) (W : Fin N → Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hrow : ∀ i, rowSum N W i ≤ R)
    (ω θ : Fin N → ℝ) (Ω : ℝ) (hl : DetunedLocked K h W ω θ Ω) :
    (phaseMax ω - phaseMin ω) / (2 * K * R) ≤ diameter θ := by
  have hp : 0 < 2 * K * R := by positivity
  exact (div_le_iff₀ hp).2 (by nlinarith [detuned_locked_drift_le K h R hK hh W hW hrow ω θ Ω hl])

omit [NeZero N] in
private lemma memory_locked_coupling_zero (K h γ : ℝ)
    (hh : h ≠ 0) (hγ : γ ≠ 0) (hK : K ≠ 0)
    (W : Fin N → Fin N → ℝ) (ω θ ν : Fin N → ℝ) (Ω : ℝ)
    (hl : MemoryLocked K h γ W ω θ ν Ω) (i : Fin N) :
    localCoupling W θ i = 0 := by
  have hi := hl.2 i
  unfold memoryStep at hi
  have hp : h * γ * K ≠ 0 := mul_ne_zero (mul_ne_zero hh hγ) hK
  have hz : h * γ * K * localCoupling W θ i = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left hp

/-- At an open-half-circle equilibrium, a positive off-diagonal coupling
floor makes every phase equal. -/
theorem memory_locked_diameter_zero (K h γ : ℝ)
    (hK : 0 < K) (hh : h ≠ 0) (hγ : γ ≠ 0)
    (W : Fin N → Fin N → ℝ) (w_min : ℝ) (hw : 0 < w_min)
    (hWfloor : ∀ i j, i ≠ j → w_min ≤ W i j)
    (ω θ ν : Fin N → ℝ) (Ω : ℝ)
    (hl : MemoryLocked K h γ W ω θ ν Ω)
    (hhalf : diameter θ < π) : diameter θ = 0 := by
  obtain ⟨im, _, him⟩ := Finset.exists_mem_eq_inf' univ_nonempty θ
  obtain ⟨iM, _, hiM⟩ := Finset.exists_mem_eq_sup' univ_nonempty θ
  have hzero := memory_locked_coupling_zero K h γ hh hγ hK.ne' W ω θ ν Ω hl im
  have hmin : ∀ j, θ im ≤ θ j := by
    intro j
    rw [← him]
    exact Finset.inf'_le θ (mem_univ j)
  have hmax : ∀ j, θ j ≤ θ iM := by
    intro j
    rw [← hiM]
    exact Finset.le_sup' θ (mem_univ j)
  by_contra hne
  have hgap : 0 < θ iM - θ im := by
    have hD : 0 ≤ diameter θ := by
      unfold diameter phaseMax phaseMin
      rw [hiM, him]
      linarith [hmin iM]
    have hDpos : 0 < diameter θ := lt_of_le_of_ne hD (Ne.symm hne)
    unfold diameter phaseMax phaseMin at hDpos
    rw [hiM, him] at hDpos
    exact hDpos
  have hgap_pi : θ iM - θ im < π := by
    simpa [diameter, phaseMax, phaseMin, ← hiM, ← him] using hhalf
  have hterm_nn : ∀ j, 0 ≤ W im j * sin (θ j - θ im) := by
    intro j
    by_cases hj : j = im
    · subst j; simp
    · have hWij : 0 ≤ W im j := le_trans hw.le (hWfloor im j (Ne.symm hj))
      have hsin : 0 ≤ sin (θ j - θ im) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hmin j])
          (by linarith [hmax j, hgap_pi])
      exact mul_nonneg hWij hsin
  have hstrict : 0 < W im iM * sin (θ iM - θ im) := by
    have hdiff : im ≠ iM := by
      intro he; subst iM; linarith
    have hwpos : 0 < W im iM := lt_of_lt_of_le hw (hWfloor im iM hdiff)
    exact mul_pos hwpos (Real.sin_pos_of_pos_of_lt_pi hgap hgap_pi)
  have hle : W im iM * sin (θ iM - θ im) ≤ localCoupling W θ im := by
    unfold localCoupling
    exact Finset.single_le_sum (fun j _ => hterm_nn j) (mem_univ iM)
  linarith

/-- For arbitrary natural frequencies and any common phase, choosing the
stored estimate `ν i = ω i - Ω` yields a zero-skew locked state. -/
theorem memory_locked_exists (K h γ : ℝ) (W : Fin N → Fin N → ℝ)
    (ω : Fin N → ℝ) (a Ω : ℝ) :
    ∃ θ ν : Fin N → ℝ, MemoryLocked K h γ W ω θ ν Ω ∧ diameter θ = 0 := by
  refine ⟨fun _ => a, fun i => ω i - Ω, ?_, ?_⟩
  · constructor <;> intro i <;> simp [memoryStep, localCoupling]
  · simp [diameter, phaseMax, phaseMin]

/-- Unequal drifts exclude a zero-skew locked state of the memoryless clock. -/
theorem detuned_no_zero_skew_locked (K h R : ℝ) (hK : 0 < K) (hh : h ≠ 0)
    (W : Fin N → Fin N → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hrow : ∀ i, rowSum N W i ≤ R)
    (ω θ : Fin N → ℝ) (hspread : 0 < phaseMax ω - phaseMin ω)
    (hzero : diameter θ = 0) : ¬ ∃ Ω, DetunedLocked K h W ω θ Ω := by
  rintro ⟨Ω, hl⟩
  have hb := detuned_locked_drift_le K h R hK hh W hW hrow ω θ Ω hl
  rw [hzero] at hb
  nlinarith

/-- **Equilibrium-level separation (not a convergence theorem).** The drift
floor for the memoryless Kuramoto clock is textbook; the machine-checked
comparison shows that a single local memory value admits zero-skew locked
states for arbitrary `ω`, and all half-circle memory locked states have zero
skew. -/
theorem memory_separation (K h γ R : ℝ) (hK : 0 < K) (hh : h ≠ 0)
    (hγ : γ ≠ 0) (hR : 0 < R)
    (W : Fin N → Fin N → ℝ) (w_min : ℝ) (hw : 0 < w_min)
    (hWfloor : ∀ i j, i ≠ j → w_min ≤ W i j)
    (hW : ∀ i j, 0 ≤ W i j) (hrow : ∀ i, rowSum N W i ≤ R)
    (ω : Fin N → ℝ) (hspread : 0 < phaseMax ω - phaseMin ω) :
    (∀ θ Ω, DetunedLocked K h W ω θ Ω →
      0 < (phaseMax ω - phaseMin ω) / (2 * K * R) ∧
      (phaseMax ω - phaseMin ω) / (2 * K * R) ≤ diameter θ) ∧
    (∃ θ ν : Fin N → ℝ, MemoryLocked K h γ W ω θ ν 0 ∧ diameter θ = 0) ∧
    (∀ θ ν Ω, MemoryLocked K h γ W ω θ ν Ω → diameter θ < π → diameter θ = 0) := by
  refine ⟨?_, memory_locked_exists K h γ W ω 0 0, ?_⟩
  · intro θ Ω hl
    exact ⟨div_pos hspread (by positivity),
      detuned_locked_diameter_ge K h R hK hh hR W hW hrow ω θ Ω hl⟩
  · intro θ ν Ω hl hhalf
    exact memory_locked_diameter_zero K h γ hK hh hγ W w_min hw hWfloor ω θ ν Ω hl hhalf

/-! A two-node locked witness. Its diameter is `π/6`, only 5% above the
certified floor `1/2` (since `π < 3.15`). -/

/-- Unequal drifts `(-1/2, 1/2)` lock at phases `(0, π/6)` under unit coupling. -/
theorem two_node_detuned_locked :
    DetunedLocked 1 1 (fun _ _ => 1) ![-(1/2 : ℝ), 1/2] ![0, π/6] 0 := by
  intro i
  fin_cases i <;>
    simp [detunedStep, localCoupling, Fin.sum_univ_two, Real.sin_pi_div_six,
      Real.sin_neg, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The witness has positive drift spread and diameter at most `21/20` times
the lower bound `Δω/(2KR) = 1/2`. -/
theorem two_node_locked_near_floor :
    DetunedLocked 1 1 (fun _ _ => 1) ![-(1/2 : ℝ), 1/2] ![0, π/6] 0 ∧
    phaseMax (![-(1/2 : ℝ), 1/2] : Fin 2 → ℝ) -
      phaseMin (![-(1/2 : ℝ), 1/2] : Fin 2 → ℝ) = 1 ∧
    diameter (![0, π/6] : Fin 2 → ℝ) = π/6 ∧
    diameter (![0, π/6] : Fin 2 → ℝ) ≤ (21/20 : ℝ) * (1/2) ∧
    (∀ i : Fin 2, rowSum 2 (fun _ _ => (1 : ℝ)) i = 1) ∧
    (phaseMax (![-(1/2 : ℝ), 1/2] : Fin 2 → ℝ) -
      phaseMin (![-(1/2 : ℝ), 1/2] : Fin 2 → ℝ)) / (2 * 1 * 1) ≤
      diameter (![0, π/6] : Fin 2 → ℝ) := by
  have hωmax : phaseMax (![-(1/2 : ℝ), 1/2] : Fin 2 → ℝ) = 1/2 := by
    unfold phaseMax
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      fin_cases i <;> norm_num
    · exact (Finset.le_sup' (![-(1/2 : ℝ), 1/2] : Fin 2 → ℝ)
        (mem_univ (1 : Fin 2)))
  have hωmin : phaseMin (![-(1/2 : ℝ), 1/2] : Fin 2 → ℝ) = -(1/2) := by
    unfold phaseMin
    apply le_antisymm
    · exact (Finset.inf'_le (![-(1/2 : ℝ), 1/2] : Fin 2 → ℝ)
        (mem_univ (0 : Fin 2)))
    · apply Finset.le_inf'
      intro i _
      fin_cases i <;> norm_num
  have hθmax : phaseMax (![0, π/6] : Fin 2 → ℝ) = π/6 := by
    unfold phaseMax
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      fin_cases i
      · exact (by positivity : (0 : ℝ) ≤ π / 6)
      · exact le_rfl
    · exact (Finset.le_sup' (![0, π/6] : Fin 2 → ℝ)
        (mem_univ (1 : Fin 2)))
  have hθmin : phaseMin (![0, π/6] : Fin 2 → ℝ) = 0 := by
    unfold phaseMin
    apply le_antisymm
    · exact (Finset.inf'_le (![0, π/6] : Fin 2 → ℝ)
        (mem_univ (0 : Fin 2)))
    · apply Finset.le_inf'
      intro i _
      fin_cases i
      · exact le_rfl
      · exact (by positivity : (0 : ℝ) ≤ π / 6)
  have hπ := Real.pi_lt_d2
  have hrow : ∀ i : Fin 2, rowSum 2 (fun _ _ => (1 : ℝ)) i = 1 := by
    intro i
    fin_cases i <;> norm_num [rowSum, Fin.sum_univ_two]
  refine ⟨two_node_detuned_locked, ?_, ?_, ?_, hrow, ?_⟩
  · rw [hωmax, hωmin]; norm_num
  · simp [diameter, hθmax, hθmin]
  · rw [diameter, hθmax, hθmin]
    norm_num at hπ ⊢
    linarith
  · exact detuned_locked_diameter_ge 1 1 1 (by norm_num) (by norm_num)
      (by norm_num) (fun _ _ => 1) (by intros; norm_num)
      (fun i => (hrow i).le) _ _ 0 two_node_detuned_locked

/-- A zero-skew state with unequal natural frequencies violates the drift floor and
cannot be locked. This is a concrete control for the lockedness hypothesis. -/
theorem two_node_unlocked_violates_floor :
    ¬ (phaseMax (![-(1/2 : ℝ), 1/2] : Fin 2 → ℝ) -
      phaseMin (![-(1/2 : ℝ), 1/2] : Fin 2 → ℝ) ≤
      2 * 1 * 1 * diameter (![0, 0] : Fin 2 → ℝ)) ∧
    ¬ ∃ Ω, DetunedLocked 1 1 (fun _ _ => 1)
      ![-(1/2 : ℝ), 1/2] ![0, 0] Ω := by
  have hs := two_node_locked_near_floor.2.1
  have hz : diameter (![0, 0] : Fin 2 → ℝ) = 0 := by
    have heq : (![0, 0] : Fin 2 → ℝ) = fun _ => 0 := by
      funext i
      fin_cases i <;> rfl
    rw [heq]
    simp [diameter, phaseMax, phaseMin]
  have hrow : ∀ i : Fin 2, rowSum 2 (fun _ _ => (1 : ℝ)) i ≤ 1 := by
    intro i
    fin_cases i <;> norm_num [rowSum, Fin.sum_univ_two]
  have hnotlocked : ¬ ∃ Ω, DetunedLocked 1 1 (fun _ _ => 1)
      ![-(1/2 : ℝ), 1/2] ![0, 0] Ω := by
    apply detuned_no_zero_skew_locked 1 1 1 (by norm_num) (by norm_num)
      (fun _ _ => 1) (by intros; norm_num) hrow
      ![-(1/2 : ℝ), 1/2] ![0, 0]
    · rw [hs]; norm_num
    · exact hz
  constructor
  · intro hb
    rw [hs, hz] at hb
    norm_num at hb
  · exact hnotlocked

end Kuramoto
