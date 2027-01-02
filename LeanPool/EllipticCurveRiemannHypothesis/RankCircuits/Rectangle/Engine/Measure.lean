/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Engine.Atlas
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # The finite measure on chips of an atlas -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

open DeskTheory FMeasure

lemma wt_total (k₀ : StationField) (p : Nat.Primes) :
    ∑ _v : FinEmb k₀.K p, wt k₀.K = 1 := by
  simp [wt, FinEmb, Embeddings.card, Module.finrank_pos.ne']

/-- The measure on chips: embedding `v` has weight `wt k₀.K`, and tile `i` has weight the cell's `b`
times `mu`. -/
def measure : FMeasure A.Chip :=
  ((count (Finset.univ : Finset (FinEmb k₀.K p))).density (fun _ => wt k₀.K)
    (by simp [wt])).bind fun v =>
    ((count Finset.univ).density (fun i => (A.g.cell i).b * (A.g.cell i).mu)
      (fun i _ => mul_nonneg (A.g.cell i).pos'.le (A.g.cell i).mu_pos.le)).map (Chip.mk v)

lemma measure_eval (f) : A.measure.eval f = ∑ v, wt k₀.K *
    ∑ i, ((A.g.cell i).b * (A.g.cell i).mu) * f ⟨v,i⟩ := by
  simp [measure]

lemma measure_vary (f : A.g.Tile → ℝ) :
    A.measure.eval (fun c => f c.i) = ∑ i, ((A.g.cell i).b * (A.g.cell i).mu) * f i := by
  rw [A.measure_eval]; dsimp; rw [← Finset.sum_mul, wt_total, one_mul]

lemma mass_est :
    ell p ≤ A.measure.mass ∧ A.measure.mass ≤ (1+A.g.err) * ell p := by
  rw [← A.measure.eval_one, A.measure_vary (fun _ => 1), ← A.g.shell_ell]
  simp only [mul_one, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun i _ => A.g.cell_upper i),
    Finset.sum_le_sum (fun i _ => A.g.cell_over i)⟩

end Atlas

namespace Params
variable (z : Params) {p : HPrime}

/-- The internal mesh error `g.err` of the atlas at `p`. -/
@[internal] def dust (p : HPrime) := ★[A := z.atlas p](A.g.err)
/-- The internal measure on the cells at the prime `p`. -/
@[internal] def cloud (p : HPrime) : HMeasure (z.chip p) := ★[A := z.atlas p](A.measure)

lemma inv_large (r : ℝˢ) :
    0 < r → (0 < hexp (-r) ∧ hexp (-r) ≤ r⁻¹) := by
  standardize
  intro h
  exact ⟨Real.exp_pos _,by
    rw [Real.exp_neg]; exact inv_anti₀ h (by linarith [Real.add_one_le_exp r])⟩

@[trop_trigger dust] lemma dust_fine (p : HPrime) :
    0 < z.dust p ∧ z.dust p ≤ hexp (-z.n) ∧ hexp (-z.n) ≤ (z.n:ℝˢ)⁻¹ := by
  rw [← and_assoc]; refine ⟨?_, (inv_large _ (by trop)).2⟩
  astd
  exact ⟨a₀.g.err_pos,a₀.fine⟩

open HMeasure

lemma mass_cloud (hp : z.Has p) :
    mass (z.cloud p) =ₐ[z.G.v] p.log := by
  obtain ⟨h,k⟩ : p.log ≤ mass (z.cloud p) ∧
      mass (z.cloud p) ≤ (1+z.dust p) * p.log := by astd; exact a₀.mass_est
  rw [add_mul] at k
  trop

lemma mod_cloud (hp : z.Has p) : z.G.ModMass (z.cloud p) :=
  ⟨by trop [z.mass_cloud hp]⟩

end Params
end OAI.NumberTheory.RankCircuits.Square
