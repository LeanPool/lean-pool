/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.WalkCovariance
public import LeanPool.EffectiveBGT.WalkOrbit

/-! Averaging increments over the successive positions of a walk.
Comparing two time windows avoids any positivity assumption on the
spectrum of the transition operator. -/

@[expose] public noncomputable section
namespace BGT.Walks.Orbit
open Finset Matrix Spectral Law
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
variable {P : Law G} {N : ℕ} {A δ : ℝ} (O : Orbit P ι N A δ)

open Classical in
/-- The increment after i previous steps. -/
def edge (i : ℕ) : Law (ι → ℝ) :=
  (P.walk i).bind fun x => P.push (fun s => O.U x *ᵥ O.b s)

open Classical in
theorem edge_avg (i : ℕ) (f : (ι → ℝ) → ℝ) :
    (O.edge i).avg f = (P.walk i).avg fun x => P.avg fun s => f (O.U x *ᵥ O.b s) := rfl

open Classical in
theorem at_one {y : G} (hy : y ∈ P.dom ^ (4 * N)) : O.U 1 *ᵥ O.b y = O.b y := by
  have t := O.diff (one_mem_pow O.unit) hy
  rw [one_mul, O.zero, sub_zero] at t
  exact t.symm

open Classical in
theorem edge_zero (f : (ι → ℝ) → ℝ) : (O.edge 0).avg f = P.avg (fun s => f (O.b s)) := by
  rw [edge_avg, P.walk_zero]
  exact P.congr fun s hs => congrArg f (O.at_one (O.base hs))

open Classical in
theorem edge_energy (i : ℕ) : (O.edge i).avg (fun w => len w ^ 2) = 1 := by
  simp only [edge_avg, O.isometry, O.energy, Law.const]

open Classical in
/-- At length zero use the first increment. The sum identity also holds then. -/
def sample (l : ℕ) : Law (ι → ℝ) :=
  if h : 0 < l then (uniform (range l) (nonempty_range_iff.mpr h.ne')).bind O.edge
  else O.edge 0

open Classical in
theorem sample_avg (l : ℕ) (f : (ι → ℝ) → ℝ) :
    (l : ℝ) * (O.sample l).avg f = ∑ i ∈ range l, (O.edge i).avg f := by
  by_cases h : 0 < l
  · rw [sample, dite_eq_left h]
    change (l : ℝ) * (((range l).card : ℝ)⁻¹ * ∑ i ∈ range l, (O.edge i).avg f) = _
    rw [card_range, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h.ne'), one_mul]
  simp [Nat.eq_zero_of_not_pos h]

open Classical in
theorem sample_energy (l : ℕ) : (O.sample l).avg (fun w => len w ^ 2) = 1 := by
  by_cases h : 0 < l
  · apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr h.ne' : (l : ℝ) ≠ 0)
    rw [O.sample_avg]
    simp [O.edge_energy]
  rw [sample, dite_eq_right h, O.edge_energy]

open Classical in
/-- The second-moment matrix of the sampled displacement at length `l`. -/
def M (l : ℕ) := (O.sample l).cov

open Classical in
theorem M_sym (l : ℕ) : (O.M l).IsHermitian := (O.sample l).cov_hermitian

open Classical in
theorem M_mass (l : ℕ) : mass (O.M l) ≤ 1 :=
  (O.sample l).cov_mass (O.sample_energy l)

open Classical in
theorem edge_next {i : ℕ} (hi : i ≤ 2 * N) (f : (ι → ℝ) → ℝ) :
    P.avg (fun s => (O.edge i).avg (fun v => f (O.U s *ᵥ v))) = (O.edge (i + 1)).avg f := by
  rw [edge_avg, P.walk_succ]
  apply P.congr
  intro s hs
  rw [edge_avg]
  apply Law.congr
  intro x hx
  rw [walk_dom] at hx
  apply P.congr
  intro t ht
  have le : 1 ≤ 2 * N := by have := O.pos; omega
  rw [O.act_act (in_power O.unit hs le) (O.pad hx hi) (in_power O.unit ht le)]

open Classical in
theorem telescope {l : ℕ} (hl : l ≤ 2 * N) (f : (ι → ℝ) → ℝ) :
    (l : ℝ) * P.avg (fun s => (O.sample l).avg (fun v => f (O.U s *ᵥ v))) + (O.edge 0).avg f =
      (l : ℝ) * (O.sample l).avg f + (O.edge l).avg f := by
  rw [← P.mul]
  simp_rw [O.sample_avg]
  rw [P.sum]
  have e : (∑ i ∈ range l, P.avg fun s => (O.edge i).avg fun v => f (O.U s *ᵥ v)) =
      ∑ i ∈ range l, (O.edge (i + 1)).avg f := by
    exact sum_congr rfl fun i hi => O.edge_next ((mem_range.mp hi).le.trans hl) f
  rw [e, ← sum_range_succ' (fun i => (O.edge i).avg f), sum_range_succ]

open Classical in
/-- Averaging the squared translation errors costs only the two endpoints.
The new endpoint has favourable sign. -/
theorem M_comm {l : ℕ} (hl : l ≤ 2 * N) :
    (l : ℝ) * P.avg (fun s => mass (O.U s * O.M l - O.M l * O.U s)) ≤ 2 := by
  let V := O.sample l
  let f := fun v : ι → ℝ => v ⬝ᵥ V.cov *ᵥ v
  have start : (O.edge 0).avg f ≤ 1 := by
    rw [show (O.edge 0).avg f = pairing V.cov (O.edge 0).cov from
      ((O.edge 0).pairing_cov V.cov).symm]
    simpa only [V, O.edge_energy, O.sample_energy, mul_one] using V.pairing_le (O.edge 0)
  have last : 0 ≤ (O.edge l).avg f := by
    rw [show (O.edge l).avg f = pairing V.cov (O.edge l).cov from
      ((O.edge l).pairing_cov V.cov).symm]
    exact V.pairing_nn _
  have mid : V.avg f = mass V.cov :=
    (V.pairing_cov V.cov).symm.trans (pairing_self _)
  have e := O.telescope hl f
  change _ + _ = (l : ℝ) * V.avg f + _ at e
  rw [mid] at e
  change (l : ℝ) * P.avg (fun s => mass (shift (O.act s) * V.cov - V.cov * shift (O.act s))) ≤ 2
  simp only [Law.cov_shift_energy, P.sub, P.const, P.mul]
  change (l : ℝ) * (2 * mass V.cov - 2 * P.avg (fun s => V.avg (fun v => f (O.U s *ᵥ v)))) ≤ 2
  change (l : ℝ) * P.avg (fun s => V.avg (fun v => f (O.U s *ᵥ v))) + _ = _ at e
  linarith only [e, start, last]

open Classical in
/-- The mean quadratic response of single steps to the given matrix. -/
def signal (M : Matrix ι ι ℝ) : ℝ := P.avg (fun s => O.b s ⬝ᵥ M *ᵥ O.b s)

open Classical in
theorem signal_nn (i : ℕ) : 0 ≤ O.signal (O.edge i).cov := by
  unfold signal
  simp only [cov_form]
  exact P.ge fun _ _ => (O.edge i).ge fun _ _ => sq_nonneg _

open Classical in
theorem signal_sum (l : ℕ) :
    (l : ℝ) * O.signal (O.M l) = ∑ i ∈ range l, O.signal (O.edge i).cov := by
  unfold signal M
  simp only [cov_form]
  rw [← P.mul]
  simp_rw [O.sample_avg]
  rw [P.sum]

open Classical in
theorem pair_edges (sym : P.Symm) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    pairing (O.edge i).cov (O.edge j).cov = O.signal (O.edge (j + i)).cov := by
  have e : ∀ y ∈ (P.walk j).dom, ∀ t ∈ P.dom, ∀ x ∈ (P.walk i).dom, ∀ s ∈ P.dom,
      ((O.U y *ᵥ O.b t) ⬝ᵥ (O.U x *ᵥ O.b s)) =
      O.b t ⬝ᵥ O.U (y⁻¹ * x) *ᵥ O.b s := by
    intro y hy t _ x hx s hs
    rw [walk_dom] at hx hy
    have le : 1 ≤ 2 * N := by have := O.pos; omega
    rw [← moved_dot (O.act y) (O.b t) (O.U (y⁻¹ * x) *ᵥ O.b s)]
    change _ = (O.U y *ᵥ O.b t) ⬝ᵥ (O.U y *ᵥ (O.U (y⁻¹ * x) *ᵥ O.b s))
    rw [← O.act_act (O.pad hy (by omega))
      (mem_power_le O.unit (inv_power O.inv hy) hx (by omega)) (in_power O.unit hs le),
      mul_inv_cancel_left]
  rw [overlap, edge_avg, signal]
  simp only [cov_form, edge_avg, walk_add]
  rw [P.swap (P.walk j) (fun t y => (P.walk i).avg fun x =>
    P.avg fun s => (O.b t ⬝ᵥ O.U (y * x) *ᵥ O.b s) ^ 2)]
  rw [← P.walk_symm sym j (fun y => P.avg fun t => (P.walk i).avg fun x =>
    P.avg fun s => (O.b t ⬝ᵥ O.U (y * x) *ᵥ O.b s) ^ 2)]
  exact (P.walk j).congr fun y hy => P.congr fun t ht =>
    (P.walk i).congr fun x hx => P.congr fun s hs => congrArg (· ^ 2) (e y hy t ht x hx s hs)

open Classical in
theorem pair_sample {l : ℕ} (i : ℕ) :
    (l : ℝ) * pairing (O.edge i).cov (O.M l) =
      ∑ j ∈ range l, pairing (O.edge i).cov (O.edge j).cov := by
  unfold M
  simp only [pairing_cov, O.sample_avg]

open Classical in
theorem pair_mass (l : ℕ) :
    (l : ℝ) * mass (O.M l) = ∑ i ∈ range l, pairing (O.edge i).cov (O.M l) := by
  have flip (B C : Matrix ι ι ℝ) : pairing B C = pairing C B := by
    unfold pairing
    simp_rw [mul_comm (B _ _) (C _ _)]
  rw [← pairing_self]
  conv_rhs => arg 2; ext i; rw [flip]
  unfold M
  simp only [pairing_cov, O.sample_avg]

open Classical in
/-- An appreciable covariance in one time window forces an appreciable
overlap with the initial increment in a window twice as long. -/
theorem double_signal (sym : P.Symm) {l : ℕ} (pos : 0 < l) (hl : l ≤ N) :
    mass (O.M l) ≤ 2 * O.signal (O.M (2 * l)) := by
  have b (i : ℕ) (hi : i ∈ range l) :
      (l : ℝ) * pairing (O.edge i).cov (O.M l) ≤ (l : ℝ) * (2 * O.signal (O.M (2 * l))) := by
    have hi' := mem_range.mp hi
    rw [O.pair_sample, ← mul_assoc, show (l : ℝ) * 2 = ↑(2 * l : ℕ) by push_cast; ring,
        O.signal_sum]
    calc
      _ = ∑ j ∈ (range l).image (· + i), O.signal (O.edge j).cov := by
        rw [sum_image (fun _ _ _ _ a => Nat.add_right_cancel a)]
        exact sum_congr rfl fun j hj => O.pair_edges sym (by omega)
          (by have := mem_range.mp hj; omega)
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
          rw [mem_range] at hk ⊢
          omega
        exact fun _ _ _ => O.signal_nn _
  have lp : 0 < (l : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ lp
  rw [O.pair_mass]
  have p := sum_le_sum (s := range l) (f := fun i => pairing (O.edge i).cov (O.M l))
    (g := fun _ => 2 * O.signal (O.M (2 * l))) (fun i hi => le_of_mul_le_mul_left (b i hi) lp)
  simpa only [sum_const, card_range, nsmul_eq_mul] using p

end BGT.Walks.Orbit
