/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Regular.Super
public import LeanPool.LiYau.Regular.Cut

/-! # Testing with a cutoff times a bounded function of the solution -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
namespace Regularity
variable {f g v w χ : X → ℝ} {U : Set X} {α β : ℝ}


/-- Global boundedness in absolute value. -/
def Bdd (v : X → ℝ) : Prop := ∃ B, ∀ x, |v x| ≤ B

omit [MetricSpace X] [MeasurableSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [BorelSpace X] in
theorem bdd_mul (a : ∀ x, χ x ∈ Icc 0 1) (b : Bdd v) : Bdd (fun x => χ x * v x) := by
  obtain ⟨B,hB⟩ := b
  exact ⟨B,fun x => by
    rw [abs_mul,abs_of_nonneg (a x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (a x).2).trans (hB x)⟩

theorem test (H : Super h d U f M) (l : D.LocalDomain univ χ)
    (a : ∀ x, χ x ∈ Icc 0 1) (s : ∀ x ∉ U, χ x = 0)
    (k : ∀ w : X → ℝ, HasCompactSupport (fun x => χ x * w x))
    (p : D.LocalDomain univ v) (b : Bdd v) (n : ∀ x, 0 ≤ v x) :
    let T := fun x => χ x * (χ x * v x)
    let J := fun x => h.localBilin d f T x + M*T x
    Integrable J μ ∧ 0 ≤ ∫ x, J x ∂μ ∧
    ∀ᵐ x ∂μ, J x = χ x ^ 2 * h.localBilin d f v x +
        2*χ x*v x*h.localBilin d f χ x + M*T x := by
  have B : Bdd χ := ⟨1,fun x => (abs_of_nonneg (a x).1).trans_le (a x).2⟩
  have L := h.local_product l p B b
  have q := bdd_mul a b
  obtain ⟨i,u⟩ := H.2.2.2.2 _ (h.local_product l L B q) (bdd_mul a q) (k _)
    (fun x => mul_nonneg (a x).1 (mul_nonneg (a x).1 (n x))) (fun x hx => by simp [s x hx])
  refine ⟨i,u,?_⟩
  filter_upwards [h.bounded_leibniz d H.1 l L B q,h.bounded_leibniz d H.1 l p B b] with x hx hy
  rw [hx,hy]
  ring

theorem product (l : D.LocalDomain univ χ) (a : Bdd χ)
    (p : D.LocalDomain univ v) (b : Bdd v) :
    ∀ᵐ x ∂μ, h.localGamma d (fun y => χ y * v y) x =
      χ x ^ 2 * h.localGamma d v x +
      2*χ x*v x*h.localBilin d v χ x + v x ^ 2 * h.localGamma d χ x := by
  let z := fun x => χ x * v x
  have L := h.local_product l p a b
  filter_upwards [h.localBilin_self d L,h.localBilin_self d l,h.localBilin_self d p,
    h.bounded_leibniz d L l p a b,h.bounded_leibniz d l l p a b,h.bounded_leibniz d p l p a b]
      with x hx ha hb h₀ h₁ h₂
  rw [← hx,h₀,h.localBilin_symm d z v,h.localBilin_symm d z χ,h₁,h₂,ha,hb,
    h.localBilin_symm d χ v]
  ring

/-- The positive part of the downward truncation at the specified level. -/
def low (f : X → ℝ) (k : ℝ) := fun x => max (k - f x) 0

theorem low_rule (hf : D.LocalDomain univ f) (hw : D.LocalDomain univ w) (k : ℝ) :
    D.LocalDomain univ (low f k) ∧
    ∀ᵐ x ∂μ, h.localBilin d w (low f k) x =
      if f x < k then -h.localBilin d w f x else 0 := by
  have p := affine h hf (-1) k
  have l : D.LocalDomain univ (low f k) := by
    unfold low
    simpa [low,sub_eq_neg_add] using h.local_max p (h.local_const _ 0)
  refine ⟨l,?_⟩
  filter_upwards [h.localBilin_values d hw l p,bilin_zero h d w l,
    bilin_affine h d hw hf (-1) k] with x hx hy hz
  split_ifs with i
  · rw [hx (by unfold low; rw [max_eq_left (sub_nonneg.mpr i.le), neg_one_mul, sub_eq_neg_add]),
      hz, neg_one_mul]
  exact hy (max_eq_right (sub_nonpos.mpr (le_of_not_gt i)))

end Regularity
end
end LiYau.FormData.IsDirichlet
