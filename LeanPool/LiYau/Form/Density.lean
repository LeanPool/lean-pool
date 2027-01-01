/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Multiplier

/-! # Spatial estimates for convergence of energy densities -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G : EnergyStructure X}
  {D : FormData G.μ F}

lemma Compatible.sqrt_diff (hc : Compatible G D) (a b : F) :
    ∀ᵐ x ∂G.μ, |Real.sqrt (G.Γ (D.j a) x) - Real.sqrt (G.Γ (D.j b) x)| ≤
      Real.sqrt (G.Γ (D.j (a-b)) x) := by
  have hf (w : F) := (hc.1 w _ EventuallyEq.rfl).1
  have step (u v : F) : ∀ᵐ x ∂G.μ, Real.sqrt (G.Γ (D.j u) x) ≤
      Real.sqrt (G.Γ (D.j (u-v)) x) + Real.sqrt (G.Γ (D.j v) x) := by
    have hh := G.tk_add_le isOpen_univ (hf (u-v)) (hf v)
    rw [Measure.restrict_univ] at hh
    have he := Lp.coeFn_add (D.j (u-v)) (D.j v)
    rw [← map_add,sub_add_cancel] at he
    filter_upwards [hh,G.Γ_congr _ _ he] with x h h'
    rw [h']
    exact h
  have hh := (G.tk_smul _ (-1) (hf (a-b))).2
  have he := Lp.coeFn_smul (-1:ℝ) (D.j (a-b))
  rw [← map_smul,neg_one_smul,neg_sub] at he
  filter_upwards [step a b,step b a,hh,G.Γ_congr _ _ he] with x h h' h1 h2
  have hx : G.Γ (D.j (b-a)) x = G.Γ (D.j (a-b)) x := by
    simpa only [neg_one_sq,one_mul] using h2.trans h1
  rw [hx] at h'
  rw [abs_le]
  constructor <;> linarith

private lemma weighted_diff {r s d a b B ε : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hd : |r - s| ≤ d) (ha : |a| ≤ B) (hab : |a - b| ≤ ε) (he : 0 < ε) :
    |a*r^2-b*s^2| ≤ B*(1+1/ε)*d^2 + (B+1)*ε*s^2 := by
  have hd' := (abs_nonneg _).trans hd
  have hB := (abs_nonneg _).trans ha
  have hy : 2*d*s ≤ 1/ε*d^2 + ε*s^2 := by
    field_simp
    linarith only [sq_nonneg (d-ε*s)]
  have h : |r^2-s^2| ≤ (1+1/ε)*d^2 + ε*s^2 := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hr hs),mul_comm]
    calc
      |r-s| * (r+s) ≤ d*(d+2*s) :=
        mul_le_mul hd (by linarith [(abs_le.mp hd).2]) (by positivity) hd'
      _ ≤ _ := by linarith
  rw [show a*r^2-b*s^2 = a*(r^2-s^2)+(a-b)*s^2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg s)]
  exact (add_le_add (mul_le_mul ha h (abs_nonneg _) hB)
    (mul_le_mul_of_nonneg_right hab (sq_nonneg s))).trans_eq (by ring)

lemma Compatible.weighted_L1 (hc : Compatible G D) (hd : D.IsDirichlet)
    {O : Set X} (ho : MeasurableSet O) (a b : F) {p q : X → ℝ} {B ε : ℝ}
    (hB : 0 ≤ B) (he : 0 < ε) (hp : ∀ x ∈ O, |p x| ≤ B)
    (heq : ∀ x ∈ O, |p x - q x| ≤ ε) :
    (∫⁻ x in O, ‖p x * G.Γ (D.j a) x - q x * G.Γ (D.j b) x‖ₑ ∂G.μ) ≤
      ENNReal.ofReal (B*(1+1/ε)*‖a-b‖^2 + (B+1)*ε*‖b‖^2) := by
  let C := B*(1+1/ε)
  let L := (B+1)*ε
  have hC : 0 ≤ C := by unfold C; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  let g := fun x => C*G.Γ (D.j (a-b)) x + L*G.Γ (D.j b) x
  have hi (z : F) := (hc.1 z _ EventuallyEq.rfl).2
  have hg : Integrable g G.μ := ((hi (a-b)).1.const_mul C).add ((hi b).1.const_mul L)
  have hn (x) : 0 ≤ g x := add_nonneg (mul_nonneg hC (G.Γ_nonneg _ _))
    (mul_nonneg hL (G.Γ_nonneg _ _))
  calc
    _ ≤ ∫⁻ x in O, ENNReal.ofReal (g x) ∂G.μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem ho,ae_restrict_of_ae (hc.sqrt_diff a b)] with x hx h
      rw [Real.eNorm_eq_ofReal_abs]
      apply ENNReal.ofReal_le_ofReal
      have hh := weighted_diff (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h (hp x hx) (heq x hx) he
      simp only [Real.sq_sqrt (G.Γ_nonneg _ _)] at hh
      exact hh
    _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂G.μ := lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hn)]
      unfold g
      rw [integral_add ((hi (a-b)).1.const_mul _) ((hi b).1.const_mul _),
        integral_const_mul,integral_const_mul,← (hi (a-b)).2,← (hi b).2]
      have h (z : F) : D.energy z z ≤ ‖z‖^2 :=
        by rw [hd.graph]; exact le_add_of_nonneg_left (sq_nonneg _)
      exact ENNReal.ofReal_le_ofReal (add_le_add
        (mul_le_mul_of_nonneg_left (h _) hC) (mul_le_mul_of_nonneg_left (h _) hL))

end LiYau.FormData
