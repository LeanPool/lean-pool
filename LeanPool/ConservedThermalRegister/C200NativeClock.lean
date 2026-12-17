/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200JumpSemigroup
public import LeanPool.ConservedThermalRegister.C200SparseGap
public import Mathlib.Probability.Distributions.Uniform

/-! # Native Clock -/

@[expose] public section
noncomputable section
open scoped ENNReal NNReal
namespace C200.Physical.Jump
variable {X : Type*} [AddCommGroup X] {I : Type*}

/-- One equally oriented move. Opposite coincident directions add, rather than
being silently discarded in the attempt clock. -/
def pair (v : X) : PMF X :=
  ⟨fun z => (2 : ℝ≥0∞)⁻¹ * PMF.pure v z + 2⁻¹ * PMF.pure (-v) z,
    by
    apply CompleteLattice.summable.hasSum_iff.mpr
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    simp only [PMF.tsum_coe, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

/-- A signed legal move chosen with its normalized attempt frequency. -/
def proposal (w : PMF I) (v : I → X) :=
  w.bind (fun i => pair (v i))

/-- Signed increments give a symmetric displacement law, even with repeated columns. -/
theorem proposal_neg (w : PMF I) (v : I → X) (z : X) : proposal w v (-z) = proposal w v z :=
  by
  simp only [proposal, PMF.bind_apply]
  apply tsum_congr; intro i
  congr 1
  change
    _ * PMF.pure (v i) (-z) + _ * PMF.pure (-v i) (-z) =
      _ * PMF.pure (v i) z + _ * PMF.pure (-v i) z
  classical
  simp only [PMF.pure_apply, neg_eq_iff_eq_neg, neg_neg]
  rw [add_comm]

/-- Nonnegative expectation under an increment with orientation sampled equiprobably. -/
theorem pair_eval (v : X) (h : X → ℝ≥0∞) : ∑' z, pair v z * h z = 2⁻¹ * (h v + h (-v)) := by
  classical
  change ∑' z, ((2 : ℝ≥0∞)⁻¹ * PMF.pure v z + 2⁻¹ * PMF.pure (-v) z) * h z = _
  simp only [add_mul, tsum_add, mul_assoc, ENNReal.tsum_mul_left, PMF.pure_apply, ite_mul,
    one_mul, zero_mul, tsum_ite_eq, mul_add]

/-- Evaluate a nonnegative test on both directions of every actual column. -/
theorem proposal_eval (w : PMF I) (v : I → X) (h : X → ℝ≥0∞) :
    ∑' z, proposal w v z * h z = ∑' i, w i * (2⁻¹ * (h (v i) + h (-v i))) :=
  by
  simp only [proposal, PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]; apply tsum_congr; intro i; rw [ENNReal.tsum_mul_left, pair_eval]

/-- Exact accepted edge energy, including the rejection at the diagonal (zero
squared displacement). Valid on a countable group, with no boundedness of f. -/
theorem row_energy (μ : X → ℝ≥0∞) (w : PMF I) (v : I → X) (f : X → ℝ) (x : X) (hp : μ x ≠ 0)
    (hf : μ x ≠ ∞) :
    ∑' y, (μ x * row μ (proposal w v) x y) * Patch.grad f x y =
      ∑' i, w i * (2⁻¹ * (Patch.edge μ f x (x + v i) + Patch.edge μ f x (x - v i))) :=
  by
  let H (z : X) := Patch.edge μ f x (x + z)
  have change_sum :
    ∀ y,
      (μ x * row μ (proposal w v) x y) * Patch.grad f x y =
        (proposal w v) (y - x) * H (y - x) :=
    by
    intro y
    by_cases h : y = x
    · subst y; simp [H, Patch.edge, Patch.grad]
    · rw [row_off_diag μ (proposal w v) h]
      change (μ x * accept μ (proposal w v) x y) * _ = _
      rw [mass_accept μ _ x y hp hf, mul_assoc]
      simp [H, Patch.edge, Patch.edgeMass]
  simp_rw [change_sum]
  calc
    _ = ∑' z, proposal w v z * H z :=
      (Equiv.subRight x).tsum_eq (fun z => proposal w v z * H z)
    _ = _ := by rw [proposal_eval]; simp [H, sub_eq_add_neg]

/-- A complete finite move prescription on d-dimensional raw coordinates: e.g.
actual triples, both anchors, chosen dry contacts and any other allowed moves. -/
def nativeK {d : ℕ} (u T : ℝ) (w : PMF I) (v : I → Fin d → ℤ) :=
  row (gibbsProduct u T) (proposal w v)

/-- The original product Gibbs law is strictly positive and finite at each atom. -/
theorem gibbs_valid {d : ℕ} (u : ℝ) {T : ℝ} (hT : 0 < T) (x : Fin d → ℤ) :
    gibbsProduct u T x ≠ 0 ∧ gibbsProduct u T x ≠ ∞ :=
  by
  constructor
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => (thermalSite_pos u hT (x i)).ne')
  · exact ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)

/-- Exact physical jump heat kernel on the unbounded rotor registers: conserved
probability, reversibility, Gibbs stationarity, and the semigroup law all follow
from the signed legal proposal and actual Gaussian acceptance, not from a mixing hypothesis.
-/
theorem native_markov {d : ℕ} (u : ℝ) {T : ℝ} (hT : 0 < T) (w : PMF I) (v : I → Fin d → ℤ)
    (rate s t : ℝ≥0) (x y : Fin d → ℤ) :
    let K := nativeK u T w v
    (∑' z, heat K rate t x z) = 1 ∧
      gibbsProduct u T x * heat K rate t x y = gibbsProduct u T y * heat K rate t y x ∧
        (∑' z, gibbsProduct u T z * heat K rate t z y) = gibbsProduct u T y ∧
          heat K rate (s + t) x = (heat K rate s x).bind (heat K rate t) :=
  by
  let K := nativeK u T w v
  have h : ∀ x y, gibbsProduct u T x * K x y = gibbsProduct u T y * K y x :=
    row_balance _ _ (proposal_neg w v) (fun z => (gibbs_valid u hT z).1)
      (fun z => (gibbs_valid u hT z).2)
  exact
    ⟨heat_conservative K rate t x, heat_balance K _ h rate t x y,
      heat_stationary K _ h rate t y, heat_add K rate s t x⟩
end C200.Physical.Jump
