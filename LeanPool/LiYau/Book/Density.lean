/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Product

/-! # Recovery of the energy measure by Lipschitz tests -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff
open FormData.IsDirichlet
variable [NeZero N]

private theorem approx {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {f g : X → ℝ} (ν : Measure X) [IsFiniteMeasure ν] (c : Continuous f)
    (k : HasCompactSupport f) (p : Continuous g) (q : HasCompactSupport g)
    {ε : ℝ} (e : ∀ x, |g x - f x| < ε) :
    |(∫ x, g x ∂ν) - ∫ x, f x ∂ν| ≤ ε * ν.real univ := by
  rw [← integral_sub (p.integrable_of_hasCompactSupport q)
    (c.integrable_of_hasCompactSupport k),← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => (e x).le)

theorem lip_ext {ν ρ : Measure (Point N d)} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (e : ∀ (u : (form N d).coreSpace) (K : ℝ≥0), LipschitzWith K u.val →
      (∫ x, u.val x ∂ν) = ∫ x, u.val x ∂ρ) : ν = ρ := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  have t : Tendsto (fun ε : ℝ => ε * (ν.real univ + ρ.real univ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (α := ℝ) (x := 𝓝 0))
      (s := Ioi 0)).mul_const (ν.real univ + ρ.real univ)
  refine ge_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with ε h
  obtain ⟨g,K,l,k,b,_⟩ := Tree.lip_uniform f.continuous f.hasCompactSupport h
  obtain ⟨a,j,_⟩ := lip_mem l k
  let u : (form N d).coreSpace := ⟨⟨⟨g,l.continuous⟩,k⟩,a,j⟩
  have w : (∫ x, g x ∂ν) = ∫ x, g x ∂ρ := e u K l
  rw [mul_add]
  apply (abs_sub_le _ (∫ x, g x ∂ν) _).trans
  rw [abs_sub_comm (∫ x, f x ∂ν)]
  apply add_le_add (approx ν f.continuous f.hasCompactSupport l.continuous k b)
  rw [w]
  exact approx ρ f.continuous f.hasCompactSupport l.continuous k b

private theorem core_density_ae (u v : (form N d).coreSpace) (l : LipschitzWith K u.val)
    (m : LipschitzWith L v.val) :
    let h := dirichlet N d
    let w (a : (form N d).coreSpace) := slopeL N d (h.coreLift a)
    (fun x => inner ℝ (w u x) (w (h.coreProd u v) x) -
      inner ℝ (w (h.coreProd u u) x) (w v x) / 2) =ᵐ[μ N d]
      fun x => ‖w u x‖ ^ 2 * v.val x := by
  let h := dirichlet N d
  let w (a : (form N d).coreSpace) := slopeL N d (h.coreLift a)
  filter_upwards [core_product u v l m,core_product u u l l] with x a b
  change inner ℝ (w u x) (w (h.coreProd u v) x) -
    inner ℝ (w (h.coreProd u u) x) (w v x) / 2 = ‖w u x‖ ^ 2 * v.val x
  rw [a,b,inner_add_right,inner_add_left,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  ring

theorem core_integral (u v : (form N d).coreSpace) (l : LipschitzWith K u.val)
    (m : LipschitzWith L v.val) :
    (∫ x, v.val x ∂(dirichlet N d).coreMeasure u) =
      ∫ x, ‖slopeL N d ((dirichlet N d).coreLift u) x‖ ^ 2 * v.val x ∂μ N d := by
  let h := dirichlet N d
  let w (a : (form N d).coreSpace) := slopeL N d (h.coreLift a)
  have j (a b : (form N d).coreSpace) :
      Integrable (fun x => inner ℝ (w a x) (w b x)) (μ N d) := L2.integrable_inner _ _
  rw [h.coreMeasure_test,pairing,pairing,L2.inner_def,L2.inner_def,← integral_div,
    ← integral_sub (j _ _) ((j _ _).div_const _)]
  exact integral_congr_ae (core_density_ae u v l m)


theorem measure_eq (u : (form N d).coreSpace) (l : LipschitzWith K u.val) :
    (dirichlet N d).coreMeasure u = (μ N d).withDensity
      (fun x => ENNReal.ofReal (‖slopeL N d ((dirichlet N d).coreLift u) x‖ ^ 2)) := by
  have i := (Lp.memLp (slopeL N d ((dirichlet N d).coreLift u))).norm.integrable_sq
  have := density_finite i
  apply lip_ext
  intro v L m
  rw [core_integral u v l m,integral_withDensity_eq_integral_toReal_smul₀
    i.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

theorem realize (a : Space N d) (m : a.val ∈ core N d) :
    ∃ (u : (form N d).coreSpace) (K : ℝ≥0),
      LipschitzWith K u.val ∧ (dirichlet N d).coreLift u = a := by
  obtain ⟨f,⟨K,c⟩,k,j,_⟩ := m
  let u : (form N d).coreSpace := ⟨⟨⟨f,c.continuous⟩,k⟩,a,j⟩
  exact ⟨u,K,c,(dirichlet N d).rep_unique ((dirichlet N d).coreLift_ae u) j⟩

theorem dominant (N d : ℕ) [NeZero N] : (dirichlet N d).EnergyDominant := by
  intro u
  let h := dirichlet N d
  apply Measure.AbsolutelyContinuous.mk
  intro S _ j
  obtain ⟨w,m,t⟩ := seq (h.coreLift u)
  have z : (h.coreMeasure u).real S ≤ 0 := by
    have r := ((tendsto_const_nhds (x := h.coreLift u)).sub t).norm.pow 2
    have b := r.const_mul 2
    simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero] at b
    apply ge_of_tendsto b
    filter_upwards with n
    obtain ⟨v,K,l,e⟩ := realize (w n) (m n)
    have p : h.coreMeasure v S = 0 := by
      rw [measure_eq v l]
      exact withDensity_absolutelyContinuous _ _ j
    rw [← e]
    exact h.coreMeasure_small u v S p
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm z ENNReal.toReal_nonneg)
    |>.resolve_right (measure_ne_top _ _)

end
end LiYau.Book
