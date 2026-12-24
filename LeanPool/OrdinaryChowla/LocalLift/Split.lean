/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Native
public import LeanPool.OrdinaryChowla.Vertical.Twist
public import LeanPool.OrdinaryChowla.Vertical.ExtractExp
public import LeanPool.OrdinaryChowla.StepDrop.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # An excess local average forces a proper subgroup

The selected test is a single vertical character on a subprogression.
The subgroup criterion applies at the ambient scale H even though
the exact length of the sampled line can differ from H.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.CircleFourier OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal BigOperators

namespace Chowla.LocalLift
open Law (primes mem_primes)
open Minimax (length lt_length)
open Vertical

variable {P H p Q : ℕ} {b : Fin p}

theorem line_lengths (hH : 2 ≤ H) (hp : p ∈ primes P) (b : Fin p) :
    p ≤ P * H ∧ H ≤ 4 * length (P * H) b ∧ length (P * H) b ≤ H := by
  obtain ⟨⟨h, h'⟩, _⟩ := mem_primes.mp hp
  have hP : 0 < P := by omega
  have hpn : p ≤ P * H := h'.le.trans ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ hH))
  have hl : 1 ≤ length (P * H) b := Minimax.length_pos hpn b
  refine ⟨hpn, ?_, not_lt.mp (fun hlt =>
    (Nat.mul_le_mul_right H h).not_gt (lt_of_le_of_lt (Nat.le_add_left _ _) (lt_length.mp hlt)))⟩
  let m := length (P * H) b
  have he : P * H ≤ b.val + p * m := not_lt.mp (fun h => (lt_length.mpr h).false)
  apply Nat.le_of_mul_le_mul_left _ hP
  calc
    _ ≤ b.val + p * m := he
    _ ≤ p * (1 + m) := by rw [mul_add, mul_one]; exact Nat.add_le_add_right b.isLt.le _
    _ ≤ (2 * P) * (2 * m) := Nat.mul_le_mul h'.le (by omega)
    _ = _ := by change 2 * P * (2 * m) = P * (4 * m); ring

private theorem nontrivial_angle {k : ℤ} (hk : k ≠ 0) :
    ∃ r : ℝ, character (k • (r : Angle)) ≠ 1 := by
  refine ⟨1 / 2 / k, ?_⟩
  rw [half_turn hk]
  norm_num

universe u
variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

theorem avoid_line (v : L) (hz : ∀ w : L, ⁅v, w⁆ = 0)
    {K : LieSubalgebra ℚ L} {T : D.Niltest StepDrop.wt} (h : StepDrop.Avoids D T K)
    {k : ℤ} (hk : k ≠ 0)
    (hf : let := D.metricSpace; ∀ (t : Angle) y, T.observable ((Central.action D v hz).act t y) =
      character (k • t) * T.observable y) : v ∉ K := by
  let := D.metricSpace
  intro hmem
  obtain ⟨r, hr⟩ := nontrivial_angle hk
  let z : D.RealGroup := realBCHLine (Central.direction D v) r
  have hm : z.coord ∈ realificationLieSubalgebra K := by
    change r • Central.direction D v ∈ realificationLieSubalgebra K
    rw [Central.direction_eq]
    exact (realificationLieSubalgebra K).smul_mem _ ((realificationLieSubalgebra K).smul_mem _
      ((rational_inclusion_mem_realificationLieSubalgebra_iff K v).mpr hmem))
  refine hr (h z hm (realBCHLine_commute _ (Central.direction_central D v hz) r) _ ?_)
  intro x
  have hact := hf (r : Angle) x
  rw [Central.action_coe] at hact
  exact hact

/-- Logarithmic size for a vertical test and its subprogression. -/
def verticalSize (u : ℝ) := 43 * (u ^ 2 + 3 * u)

private theorem line_exp {r : ℝ} (hr : 2 ≤ r) (hH : 2 ≤ H) (hp : p ∈ primes P)
    (b : Fin p) :
    Real.exp (-(43 * r)) * H ≤ Real.exp (-(41 * r)) * length (P * H) b := by
  obtain ⟨_, hl, _⟩ := line_lengths hH hp b
  have hf : (4 : ℝ) ≤ Real.exp (2 * r) := by linarith [Real.add_one_le_exp (2 * r)]
  have hc : Real.exp (-(43 * r)) * 4 ≤ Real.exp (-(41 * r)) := by
    refine (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ Real.exp (-(43 * r)) * (4 * (length (P * H) b : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (Real.exp_pos _).le
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

theorem split {C : ℕ} (crit : StepDrop.Criterion.{u} s C)
    (D : RationalFilteredNilmanifold L s d)
    (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j =
      Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (v : L) (hz : ∀ y : L, ⁅v, y⁆ = 0)
    {u T : ℝ} (hu : 2 ≤ u) (hD : D.GeometryComplexityLE u)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ u)
    (hQ : (Q : ℝ) ≤ Real.exp u) (hT : 1 ≤ T) (ht : T ≤ Real.exp u)
    (hroom : Real.exp ((verticalSize u + C) ^ C) ≤ H)
    (hH : 2 ≤ H) (hp : p ∈ primes P) (b : Fin p)
    (g : Transport.Orbit D.filtration.realification)
    (F : ℕ → D.Space → ℂ) :
    let := D.metricSpace
    let h : ℕ → D.Space := fun i =>
      OrbitNet.point D.filtration.realification D.realLattice g i
    LocalSieve.Allowed (P * H) Q dist F →
    along (P * H) b (family (Central.action D v hz) F) h + 1 / (2 * T)
      < along (P * H) b F h →
    ∃ K : LieSubalgebra ℚ L, StepDrop.Small D K ((verticalSize u + C) ^ C) ∧ v ∉ K ∧
      StepDrop.Split D (D.filtration.realification.polynomialOrbitCoordinates StepDrop.wt g)
        K H ((verticalSize u + C) ^ C) := by
  intro _ h hF hgap
  let r := u ^ 2 + 3 * u
  have hr : 2 ≤ r := by unfold r; nlinarith
  have hru : u + 1 ≤ r := by unfold r; nlinarith
  have hur : u ≤ r := by linarith
  have hq : (Q : ℝ) ≤ Real.exp r := hQ.trans (Real.exp_le_exp.mpr hur)
  have hbig : (2 : ℝ) * Real.exp u ≤ Real.exp r := by
    refine (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1] :
      (2 : ℝ) ≤ Real.exp 1) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp : Real.exp (-r) ≤ 1 / (2 * T) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) ((by linarith : 2 * T ≤ 2 * Real.exp u).trans hbig)
  obtain ⟨hpn, _, hlen⟩ := line_lengths hH hp b
  obtain ⟨a, M, q, m, f, hM, hq₀, hqQ, hm, hindices, hne, _, hl, hf, hchar, hbias⟩ :=
    extract_exp (Central.action D v hz) (D := ⟨Real.exp r, (Real.exp_pos _).le⟩)
      (Central.displacement D v hz hD hv) (b := b) hpn hF h _ le_rfl hr hq le_rfl
      (hexp.trans (by linarith only [hgap]))
  have hr43 : r ≤ verticalSize u := by change r ≤ 43 * r; linarith
  have he : u ≤ verticalSize u := hur.trans hr43
  let U : D.Niltest StepDrop.wt :=
    { orbit := g, observable := f, normBound := 1, lipBound := Q,
      norm_le := hf, lipschitz := hl }
  have hU : U.ComplexityLE (verticalSize u) := by
    refine ⟨hD.mono _ he, ?_⟩
    change Real.log (2 + ((1 : ℝ≥0) : ℝ) + ((Q : ℝ≥0) : ℝ)) ≤ _
    simp only [NNReal.coe_one, NNReal.coe_natCast]
    rw [Real.log_le_iff_le_exp (by positivity)]
    exact (by linarith only [Real.add_one_le_exp u, hu, hQ, hbig] :
      2 + 1 + (Q : ℝ) ≤ Real.exp r).trans (Real.exp_le_exp.mpr hr43)
  have hi (i : ℕ) (h : i < M) := (hindices i h).trans_le hlen
  have ha : a ≤ H := by simpa using (hi 0 hM).le
  have hm' : M ≤ H := not_lt.mp (fun h' =>
    ((Nat.le_mul_of_pos_left H hq₀).trans (Nat.le_add_left _ a)).not_gt (hi H h'))
  have hb : StepDrop.Bias D U a q M (verticalSize u) := by
    refine (Real.exp_le_exp.mpr (by change -(43 * r) ≤ -(41 * r); linarith)).trans ?_
    simpa only [U, h, RationalFilteredNilmanifold.Niltest.eval, OrbitNet.point, Nat.cast_add,
      Nat.cast_mul] using hbias
  have hmax : (H : ℝ) ≤ Real.exp (verticalSize u) * H :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_exp_iff.mpr (by linarith))
  obtain ⟨K, hsize, havoid, hfactor⟩ :=
    crit D w hw U a q M (verticalSize u) H (by linarith) hU hroom
      (by simpa using (Nat.cast_le.mpr ha).trans hmax) hq₀
      ((Nat.cast_le.mpr hqQ).trans (hQ.trans (Real.exp_le_exp.mpr he)))
      ((line_exp hr hH hp b).trans hm) ((Nat.cast_le.mpr hm').trans hmax) hb
  exact ⟨K, hsize, avoid_line v hz havoid hne hchar, hfactor⟩

end Chowla.LocalLift
