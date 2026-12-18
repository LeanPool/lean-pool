/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Lattices.ComparableResidueProgressionPartition
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestBasepointNormalization
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.RankPolynomialFactorization
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.ScaledPolynomialDualBounds
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Univariate polynomial orbits and frozen samples -/

@[expose] public section
noncomputable section

/-! ## Retention of complex correlation along a short progression

The residue classes modulo the fixed step are split into comparable
subprogressions. The last fragment is merged in each residue class.
-/

section

open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Freeze

variable {N m L : ℕ} {f g : ℕ → ℂ} {δ ε : ℝ}

private theorem sum_partition {α : Type} [AddCommMonoid α]
    (P : FiniteProgressionPartition N) (u : ℕ → α) :
    ∑ j ∈ range N, u j =
      ∑ i : P.Label, ∑ j ∈ range (P.length i), u (P.start i + P.step i * j) := by
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp P.equiv, Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range (fun j => u (P.start i + P.step i * j))]
  simp only [P.equiv_val]

private theorem norm_card (f : ℕ → ℂ) (n : ℕ) :
    ‖∑ i ∈ range n, f i‖ = (n : ℝ) * ‖𝔼 i ∈ range n, f i‖ := by
  rw [← card_mul_expect, norm_mul, card_range, Complex.norm_natCast]

theorem progression (hm : 0 < m) (hL : 0 < L) (hfit : m * L ≤ N)
    (hf : δ ≤ ‖𝔼 j ∈ range N, f j‖) :
    ∃ a n : ℕ, L ≤ n ∧ n < 2 * L ∧ a + m * (n - 1) < N ∧
      δ ≤ ‖𝔼 j ∈ range n, f (a + m * j)‖ := by
  obtain ⟨P, hstep, hlen⟩ :=
    FiniteProgressionPartition.exists_comparable_residue_partition N m L hm hL hfit
  have hN := (Nat.mul_pos hm hL).trans_le hfit
  have he : ∑ i : P.Label, (P.length i : ℝ) = N := by
    simpa only [sum_const, card_range, nsmul_eq_mul, mul_one] using
      (sum_partition P (fun _ => (1 : ℝ))).symm
  have : Nonempty P.Label := ⟨(P.equiv.symm ⟨0, hN⟩).1⟩
  by_contra! hno
  have hlt : ‖∑ j ∈ range N, f j‖ < (N : ℝ) * δ := by
    rw [sum_partition P f, ← he, sum_mul]
    refine (norm_sum_le _ _).trans_lt (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => ?_))
    have hpos := hL.trans_le (hlen i).1
    have hpt := P.point_lt i (show P.length i - 1 < P.length i by omega)
    rw [hstep i] at hpt ⊢
    rw [norm_card (fun j => f (P.start i + m * j))]
    exact mul_lt_mul_of_pos_left (hno (P.start i) (P.length i) (hlen i).1 (hlen i).2 hpt)
      (Nat.cast_pos.mpr hpos)
  rw [norm_card] at hlt
  exact (not_lt.mpr (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg N))) hlt

theorem retain (hN : 0 < N) (hf : δ ≤ ‖𝔼 j ∈ range N, f j‖)
    (hg : ∀ j < N, ‖f j - g j‖ ≤ ε) :
    δ - ε ≤ ‖𝔼 j ∈ range N, g j‖ := by
  have he : ‖𝔼 j ∈ range N, f j‖ - ‖𝔼 j ∈ range N, g j‖ ≤ ε := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [← expect_sub_distrib]
    exact (RCLike.norm_expect_le (K := ℂ)).trans
      (expect_le ⟨0, mem_range.mpr hN⟩ (fun i hi => hg _ (mem_range.mp hi)))
  linarith only [hf, he]

end Chowla.Freeze

end

/-! ## Freezing a slowly varying approximation on one residue class -/

section

open Finset
open scoped BigOperators

namespace Chowla.Freeze
variable {N m a n : ℕ} {H R V : ℝ} {f g : ℕ → ℂ}

/-- Long progression inside the window with small diameter and large mean signal. -/
structure Cell (N m : ℕ) (H R V : ℝ) (f : ℕ → ℂ) (a n : ℕ) : Prop where
  pos : 0 < n
  long : H / V ≤ n
  last : a + m * (n - 1) < N
  width : ∀ j < n, (m : ℝ) * j ≤ N * (1 / (2 * R ^ 2))
  signal : R⁻¹ ≤ ‖𝔼 j ∈ range n, f (a + m * j)‖

lemma Cell.lt (h : Cell N m H R V f a n) {j : ℕ} (hj : j < n) :
    a + m * j < N :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left m (show j ≤ n - 1 by omega)) a).trans_lt h.last

lemma Cell.start (h : Cell N m H R V f a n) : a < N :=
  (Nat.le_add_right _ _).trans_lt h.last

lemma Cell.distance (h : Cell N m H R V f a n) {j : ℕ} (hj : j < n) :
    |((a + m * j : ℕ) : ℝ) - a| ≤ N * (1 / (2 * R ^ 2)) := by
  rw [Nat.cast_add, Nat.cast_mul, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  exact h.width j hj

lemma Cell.retain (h : Cell N m H R V f a n) (hR : 1 ≤ R) (hV : 2 * R ≤ V)
    (hfg : ∀ j < n, ‖f (a + m * j) - g j‖ ≤ R * (1 / (2 * R ^ 2))) :
    V⁻¹ ≤ ‖𝔼 j ∈ range n, g j‖ := by
  have hr := zero_lt_one.trans_le hR
  refine le_trans ?_ (Freeze.retain h.pos h.signal hfg)
  rw [← one_div V]
  refine (one_div_le_one_div_of_le (by positivity) hV).trans_eq ?_
  field_simp
  ring

lemma big (hR : 1 ≤ R) (hV : 8 * R ^ 4 ≤ V) : 2 * R ≤ V := by
  have hr : R ≤ R ^ 4 := le_self_pow₀ hR (by decide)
  linarith

theorem exists_cell (hm : 0 < m) (hmb : (m : ℝ) ≤ R) (hR : 1 ≤ R)
    (hV : 8 * R ^ 4 ≤ V) (hH : V ≤ H) (hN : H ≤ N * R)
    (hf : R⁻¹ ≤ ‖𝔼 j ∈ range N, f j‖) :
    ∃ a n : ℕ, Cell N m H R V f a n := by
  have hr := zero_lt_one.trans_le hR
  have hv := lt_of_lt_of_le (by positivity : 0 < 8 * R ^ 4) hV
  have hh := hv.trans_le hH
  let L := ⌈H / V⌉₊
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hL' : (L : ℝ) ≤ 2 * (H / V) := by
    have h1 := (one_le_div hv).mpr hH
    have h2 : (L : ℝ) < H / V + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h1, h2]
  have hw : (m : ℝ) * (2 * L) ≤ N * (1 / (2 * R ^ 2)) := by
    calc
      _ ≤ R * (2 * (2 * (H / V))) :=
        mul_le_mul hmb (mul_le_mul_of_nonneg_left hL' (by norm_num)) (by positivity) hr.le
      _ ≤ R * (2 * (2 * ((N * R) / (8 * R ^ 4)))) := by
        gcongr
      _ = _ := by field_simp; ring
  have hfit : m * L ≤ N := by
    have h1 : 1 / (2 * R ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr
      (by nlinarith [one_le_pow₀ hR (n := 2)])
    have h2 := hw.trans (mul_le_of_le_one_right (Nat.cast_nonneg N) h1)
    exact_mod_cast (show (m : ℝ) * L ≤ N from (mul_le_mul_of_nonneg_left
      (show (L : ℝ) ≤ 2 * L by linarith [Nat.cast_nonneg (α := ℝ) L]) (by positivity)).trans h2)
  obtain ⟨a, n, hn, hn', hl, hs⟩ := progression hm hL hfit hf
  refine ⟨a, n, hL.trans_le hn, (Nat.le_ceil _).trans (Nat.cast_le.mpr hn), hl, ?_, hs⟩
  intro j hj
  exact (mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ 2 * L by exact_mod_cast (hj.trans hn').le)
    (Nat.cast_nonneg m)).trans hw

end Chowla.Freeze

end

open OAI.Erdos3 Finset
open scoped TensorProduct BigOperators

namespace Chowla.Freeze

/-- Unit weight for the single polynomial variable. -/
abbrev wt (_i : Unit) : ℕ := 1

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

/-- Group of adapted polynomials in one variable. -/
abbrev Poly := (D.filtration.realification.adaptedPolynomialFiltration wt).Group

/-- Integer values, viewed as a homomorphism on adapted logarithms. -/
def valAt (i : ℕ) : Poly D →* D.RealGroup :=
  (D.filtration.realification.polynomialOrbitEval wt (fun _ => (i : ℤ))).comp
    (D.filtration.realification.polynomialOrbitCoordinates wt).symm.toMonoidHom

/-- Every coordinate of the group element has absolute value at most `V`. -/
def Bounded (a : D.RealGroup) (V : ℝ) : Prop :=
  ∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ V

/-- The coordinates lie on a common denominator grid of order at most `V`. -/
def Rational (r : D.RealGroup) (V : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ V ∧
    (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q

/-- Observable evaluated along the orbit with fixed left and right multipliers. -/
def sample (Φ : D.Space → ℂ) (b : Poly D) (a₀ r₀ : D.RealGroup) (i : ℕ) : ℂ :=
  Φ (QuotientGroup.mk (a₀ * valAt D i b * r₀))

/-- A weighted orbit average stays large on a long progression after fixing the outer factors. -/
def Weighted (Φ : D.Space → ℂ) (b : Poly D) (H : ℝ) (ℓ : ℕ) (V : ℝ)
    (w : ℕ → ℂ) : Prop :=
  ∃ a₀ r₀ : D.RealGroup, Bounded D a₀ V ∧ Bounded D r₀ V ∧ Rational D r₀ V ∧
    ∃ a t n : ℕ, 0 < t ∧ (t : ℝ) ≤ V ∧ 0 < n ∧ a + t * (n - 1) < ℓ ∧ H / V ≤ n ∧
      V⁻¹ ≤ ‖𝔼 j ∈ range n, w (a + t * j) * sample D Φ b a₀ r₀ (a + t * j)‖

variable {D}
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

/-- A niltest retains a large mean on a long progression with bounded fixed outer factors. -/
def Conclusion (T : D.Niltest wt) (b : Poly D) (H : ℝ) (ℓ : ℕ) (V : ℝ) : Prop :=
  ∃ a₀ r₀ : D.RealGroup, Bounded D a₀ V ∧ Bounded D r₀ V ∧ Rational D r₀ V ∧
    ∃ a t n : ℕ, 0 < t ∧ (t : ℝ) ≤ V ∧ 0 < n ∧ a + t * (n - 1) < ℓ ∧ H / V ≤ n ∧
      V⁻¹ ≤ ‖𝔼 j ∈ range n, sample D T.observable b a₀ r₀ (a + t * j)‖

theorem unweighted {T : D.Niltest wt} {b : Poly D} {H V : ℝ} {ℓ : ℕ}
    (hw : Weighted D T.observable b H ℓ V (fun _ => 1)) :
    Conclusion T b H ℓ V := by
  simpa only [Weighted, Conclusion, one_mul] using hw

end Chowla.Freeze
