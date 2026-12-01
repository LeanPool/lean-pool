/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/
module

public import LeanPool.CencovPetz.MonotoneMetric
public import LeanPool.CencovPetz.SimplexTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Continuity of finite monotone metrics

Monotonicity under Markov morphisms implies continuity of the metric on the open simplex.
For nearby points `p` and `q`, a Markov morphism sends `p` to `q` while scaling every tangent
vector by a factor close to one. The same construction in the reverse direction bounds each
diagonal metric evaluation from above and below. Polarization gives continuity for any fixed pair
of tangent vectors.

This proof is ported from [abenenson/cencov-petz#3](https://github.com/abenenson/cencov-petz/pull/3)
(merge commit `ae8cf0f14573d5cc112f65ed425596c99ccaa64c`).

## Main result

- `LeanPool.CencovPetz.MonotoneMetricFamily.continuous_g_apply`
-/

@[expose] public section

namespace LeanPool.CencovPetz
open scoped BigOperators

namespace MonotoneMetricFamily

universe u

variable {α : Type u} [Fintype α]

private noncomputable def mixingMorphism (p q : Simplex α) (t : ℝ) (ht : 0 < t)
    (h : ∀ b, t * p.p b ≤ q.p b) : MarkovMorphism α α := by
  classical
  refine ⟨fun a b => (if a = b then t else 0) + (q.p b - t * p.p b), ?_, ?_, ?_⟩
  · intro a b
    exact add_nonneg (by split <;> linarith) (sub_nonneg.mpr (h b))
  · intro a
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      p.sum_eq_one, q.sum_eq_one]
  · intro b
    refine ⟨b, ?_⟩
    simpa using (add_pos_of_pos_of_nonneg ht (sub_nonneg.mpr (h b)))

private theorem mixingMorphism_pushforward (p q : Simplex α) (t : ℝ) (ht : 0 < t)
    (h : ∀ b, t * p.p b ≤ q.p b) : (mixingMorphism p q t ht h).pushforward p = q := by
  classical
  ext b
  change (∑ a, p.p a * ((if a = b then t else 0) + (q.p b - t * p.p b))) = q.p b
  simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_eq_one]
  ring

private theorem mixingMorphism_tangentPushforward (p q : Simplex α) (t : ℝ) (ht : 0 < t)
    (h : ∀ b, t * p.p b ≤ q.p b) (w : tangentSpace (α := α)) :
    (mixingMorphism p q t ht h).tangentPushforward w = t • w := by
  classical
  have hw := (tangentSpace.mem_iff (α := α)).mp w.property
  apply Subtype.ext
  funext b
  change (∑ a, (w : α → ℝ) a * ((if a = b then t else 0) + (q.p b - t * p.p b))) =
    t * (w : α → ℝ) b
  simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw]
  ring

private theorem mixing_diagonal_squeeze (G : MonotoneMetricFamily.{u})
    (p q : Simplex α) (t : ℝ) (ht : 0 < t)
    (h₁ : ∀ b, t * p.p b ≤ q.p b) (h₂ : ∀ b, t * q.p b ≤ p.p b)
    (w : tangentSpace (α := α)) :
    t ^ 2 * G.g p w w ≤ G.g q w w ∧ t ^ 2 * G.g q w w ≤ G.g p w w := by
  have forward (p q : Simplex α) (h : ∀ b, t * p.p b ≤ q.p b) :
      t ^ 2 * G.g q w w ≤ G.g p w w := by
    have hmon := G.monotone (mixingMorphism p q t ht h) p w
    rw [mixingMorphism_pushforward, mixingMorphism_tangentPushforward] at hmon
    simpa [pow_two, mul_assoc] using hmon
  exact ⟨forward q p h₂, forward p q h₁⟩

private theorem continuous_diagonal (G : MonotoneMetricFamily.{u})
    (w : tangentSpace (α := α)) : Continuous fun p : Simplex α => G.g p w w := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro p
  -- A continuous bound for both coordinate ratios gives admissible kernels in both directions.
  let term (q : Simplex α) (a : α) : ℝ :=
    |q.p a / p.p a - 1| + |p.p a / q.p a - 1|
  let C (q : Simplex α) : ℝ := 1 + ∑ a, term q a
  have hterm (q : Simplex α) (a : α) : 0 ≤ term q a := by
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hC (q : Simplex α) : 0 < C q := by
    have hs : 0 ≤ ∑ a, term q a := Finset.sum_nonneg (fun a _ => hterm q a)
    dsimp [C]
    linarith
  have hCcont : Continuous C := by
    apply continuous_const.add
    apply continuous_finsetSum
    intro a _
    have he := Simplex.continuous_eval (α := α) a
    unfold term
    exact ((he.div_const _).sub continuous_const).abs.add
      (((continuous_const.div he (fun q => q.p_ne_zero a)).sub continuous_const).abs)
  have hCp : C p = 1 := by simp [C, term, div_self, p.p_ne_zero]
  have bounds (q : Simplex α) (a : α) :
      (C q)⁻¹ * p.p a ≤ q.p a ∧ (C q)⁻¹ * q.p a ≤ p.p a := by
    have hsingle : term q a ≤ ∑ b, term q b :=
      Finset.single_le_sum (fun b _ => hterm q b) (Finset.mem_univ a)
    have hb₁ : p.p a / q.p a ≤ C q := by
      have hx := le_abs_self (p.p a / q.p a - 1)
      have hy := abs_nonneg (q.p a / p.p a - 1)
      dsimp [term] at hsingle
      dsimp [C]
      linarith
    have hb₂ : q.p a / p.p a ≤ C q := by
      have hx := le_abs_self (q.p a / p.p a - 1)
      have hy := abs_nonneg (p.p a / q.p a - 1)
      dsimp [term] at hsingle
      dsimp [C]
      linarith
    exact ⟨(inv_mul_le_iff₀ (hC q)).mpr ((div_le_iff₀ (q.pos a)).mp hb₁),
      (inv_mul_le_iff₀ (hC q)).mpr ((div_le_iff₀ (p.pos a)).mp hb₂)⟩
  have lowerCont :
      Continuous (fun q : Simplex α => ((C q)⁻¹) ^ 2 * G.g p w w) :=
    ((hCcont.inv₀ (fun q => (hC q).ne')).pow 2).mul continuous_const
  have upperCont :
      Continuous (fun q : Simplex α => C q ^ 2 * G.g p w w) :=
    (hCcont.pow 2).mul continuous_const
  have lowerLimit :
      Filter.Tendsto (fun q : Simplex α => ((C q)⁻¹) ^ 2 * G.g p w w)
        (nhds p) (nhds (G.g p w w)) := by
    simpa [hCp] using (lowerCont.continuousAt (x := p)).tendsto
  have upperLimit :
      Filter.Tendsto (fun q : Simplex α => C q ^ 2 * G.g p w w)
        (nhds p) (nhds (G.g p w w)) := by
    simpa [hCp] using (upperCont.continuousAt (x := p)).tendsto
  have hq (q : Simplex α) :=
    mixing_diagonal_squeeze G p q (C q)⁻¹ (inv_pos.mpr (hC q))
      (fun a => (bounds q a).1) (fun a => (bounds q a).2) w
  exact lowerLimit.squeeze upperLimit (fun q => (hq q).1) (fun q => by
    apply (inv_mul_le_iff₀ (pow_pos (hC q) 2)).mp
    simpa only [inv_pow] using (hq q).2)

/-- For fixed tangent vectors, the bilinear form of a monotone metric family is continuous
in the base point of the finite open simplex. -/
theorem continuous_g_apply (G : MonotoneMetricFamily.{u})
    (v w : tangentSpace (α := α)) : Continuous fun p : Simplex α => G.g p v w := by
  have polar (p : Simplex α) :
      G.g p v w = (G.g p (v + w) (v + w) - G.g p v v - G.g p w w) / 2 := by
    simp [map_add, LinearMap.add_apply, G.symm p w v]
    ring
  simp_rw [polar]
  exact (((continuous_diagonal G (v + w)).sub (continuous_diagonal G v)).sub
    (continuous_diagonal G w)).div_const 2

end MonotoneMetricFamily
end LeanPool.CencovPetz
