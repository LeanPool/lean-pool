/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Tail
public import LeanPool.LiYau.Row.Volume

/-! # The distant part of a heat step with inverse-volume weights -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R C t s M : ℝ} {x y : X} {n : ℕ}

/-- A short-time Lipschitz estimate for heat-kernel averages of bounded supported data. -/
def rowLip (R C : ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ R ^ 2 → ∀ g : X → ℝ, Measurable g → ∀ M : ℝ,
    (∀ y, |g y| ≤ M) → HasCompactSupport g → ∀ x w : X,
    |(∫ y, G.p t x y * g y ∂G.μ) - ∫ y, G.p t w y * g y ∂G.μ| ≤ C/√t*M*dist x w

variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]
    {f : X → ℝ}

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [GeodesicSpace X] in
theorem rowLip_indicator (L : G.rowLip R C) (t : ℝ) (ht : 0 < t) (htR : t ≤ R ^ 2)
    (E : Set X) (hE : MeasurableSet E) (hEb : Bornology.IsBounded E) (x w : X) :
    |(∫ z in E, G.p t z x ∂G.μ) - ∫ z in E, G.p t z w ∂G.μ| ≤ C/√t*dist x w := by
  let g := E.indicator (fun _ => (1 : ℝ))
  have hgm : Measurable g := measurable_const.indicator hE
  have hgb : ∀ y, |g y| ≤ 1 := fun y => by
    by_cases hy : y ∈ E <;> simp [g,hy]
  have hgc : HasCompactSupport g :=
    HasCompactSupport.intro hEb.isCompact_closure fun y hy =>
      indicator_of_notMem (fun h => hy (subset_closure h)) _
  have e : ∀ v : X, (∫ z in E, G.p t z v ∂G.μ) = ∫ y, G.p t v y * g y ∂G.μ := by
    intro v
    have : (fun y => G.p t v y * g y) = E.indicator (fun y => G.p t y v) := by
      funext y; by_cases hy : y ∈ E <;> simp [g, hy, G.symm t v y]
    rw [this, integral_indicator hE]
  rw [e x, e w]
  have := L t ht htR g hgm 1 hgb hgc x w
  rwa [mul_one] at this

theorem row_ring {δ : ℝ} (hδ : 0 ≤ δ) (hc : 1 ≤ c) (D : G.rowVolume R c) (hC : 0 ≤ C)
  (L : G.rowLip R C)
    (hR : 0 < R) (ht : 0 < t) (j : t ≤ R ^ 2) (hm : 0 ≤ M)
    (b : ∀ y, f y ≤ M * G.rowWeight δ t y) (x : X) (hn : 2 ≤ n) :
    (∫⁻ y in ball x (((n:ℝ)+1)*√t) \ ball x ((n:ℝ)*√t),
      ENNReal.ofReal (G.p t x y * f y) ∂G.μ) ≤
      ENNReal.ofReal (M * G.rowWeight δ (2*t) x) * ENNReal.ofReal (rowTail c C n) := by
  let A := ball x (((n:ℝ)+1)*√t) \ ball x ((n:ℝ)*√t)
  have a := G.annulus_lint geo_step hc D hC (G.rowLip_indicator L) x ht hR j hn
  have cp : 0 ≤ c := by linarith
  have p := hδ.trans (G.rowWeight_lower δ (2*t) x)
  unfold rowTail
  rw [ENNReal.ofReal_mul (pow_nonneg cp _),← mul_assoc,← ENNReal.ofReal_mul
    (mul_nonneg hm p)]
  apply le_trans _ (mul_le_mul_right a _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet A from
    measurableSet_ball.diff measurableSet_ball)] with y hy
  rw [G.symm t y x,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm (G.p t x y)]
  apply mul_le_mul_of_nonneg_right _ (G.pos t ht x y).le
  have z := G.rowWeight_move hδ hc D ht ((sqrt_le_sqrt j).trans_eq (sqrt_sq hR.le))
    (n := n) (mem_ball.mp hy.1).le
  exact ((b y).trans (mul_le_mul_of_nonneg_left z hm)).trans_eq (by ring)

theorem row_far {δ : ℝ} (hδ : 0 ≤ δ) (hc : 1 ≤ c) (D : G.rowVolume R c) (hC : 0 ≤ C)
  (L : G.rowLip R C)
    (hR : 0 < R) (ht : 0 < t) (j : t ≤ R ^ 2) (hm : 0 ≤ M)
    (b : ∀ y, f y ≤ M * G.rowWeight δ t y) (x : X) (hn : 2 ≤ n)
    (u : ∀ y, 0 ≤ f y) (i : Integrable (fun y => G.p t x y * f y) G.μ)
    (q : (∑' j : ℕ, ENNReal.ofReal (rowTail c C (j + n))) ≤ ENNReal.ofReal (1 / 4)) :
    (∫ y in (ball x ((n:ℝ)*√t))ᶜ, G.p t x y * f y ∂G.μ) ≤ M * G.rowWeight δ (2*t) x * (1 / 4) := by
  have p := mul_nonneg hm (hδ.trans (G.rowWeight_lower δ (2*t) x))
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg p (by norm_num)),
    ofReal_integral_eq_lintegral_ofReal i.integrableOn (ae_of_all _ fun y =>
      mul_nonneg (G.pos t ht x y).le (u y)),ENNReal.ofReal_mul p]
  apply le_trans _ (mul_le_mul_right q _)
  rw [← ENNReal.tsum_mul_left]
  apply (lintegral_mono_set (cover_annuli x (sqrt_pos.mpr ht) n)).trans
  apply (lintegral_iUnion_le _ _).trans
  exact tsum_le_tsum (fun k => G.row_ring hδ hc D hC L hR ht j hm b x (by omega))

end ShortTimeKernel
end
end LiYau
