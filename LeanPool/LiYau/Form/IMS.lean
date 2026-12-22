/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.BilinearProduct
public import LeanPool.LiYau.Form.Exterior
public import LeanPool.LiYau.Form.Product

/-! # The localization identity for a single multiplier -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable {χ g : X → ℝ} {M r : ℝ} {z : X}

variable {f : X → ℝ} {a b c : F}

theorem localization_identity (l : D.LocalDomain univ χ) (k : Continuous χ)
    (u : Continuous f) (i : ⇑(D.j a) =ᵐ[μ] f) (j : ⇑(D.j b) =ᵐ[μ] fun x => χ x * f x)
    (e : ⇑(D.j c) =ᵐ[μ] fun x => χ x * (χ x * f x)) :
    Integrable (fun x => f x ^ 2 * h.localGamma d χ x) μ ∧
    D.energy b b - D.energy a c = ∫ x, f x ^ 2 * h.localGamma d χ x ∂μ := by
  let v := fun x => χ x * f x
  have p : D.LocalDomain univ f := LocalDomain.of_global i
  have q : D.LocalDomain univ v := LocalDomain.of_global j
  have H : (fun x => h.localBilin d v v x - h.localBilin d f (fun y => χ y * v y) x) =ᵐ[μ]
      fun x => f x ^ 2 * h.localGamma d χ x := by
    filter_upwards [(h.localBilin_product d q l p k u).2,
      (h.localBilin_product d p l q k (k.mul u)).2,
      (h.localBilin_product d l l p k u).2,h.localBilin_self d l] with x A B C D
    change h.localBilin _ v v x = _ at A
    change h.localBilin _ χ v x = _ at C
    rw [A,B,h.localBilin_symm d v χ,h.localBilin_symm d v f,C,D,h.localBilin_symm d f χ]
    unfold v
    ring
  obtain ⟨I,Q⟩ := h.localBilin_mass d j j
  obtain ⟨J,T⟩ := h.localBilin_mass d i e
  exact ⟨(I.sub J).congr H,by rw [← Q,← T,← integral_sub I J]; exact integral_congr_ae H⟩

private theorem localized_scalar {x y z g M : ℝ} (m : 0 ≤ M) (b : |x| ≤ 1) (c : |y| ≤ M)
    (j : |z| ≤ M) (i : g ≤ 1) :
    (x*y)^2 + y^2*g - z*(x*(x*y)) ≤ 3*M^2 := by
  have E : |x*y| ≤ M := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) b).trans c
  have H : |x*(x*y)| ≤ M := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) b).trans E
  have P : -(z*(x*(x*y))) ≤ M*M := (neg_le_abs (z*(x*(x*y)))).trans (by
    rw [abs_mul]; exact mul_le_mul j H (abs_nonneg _) m)
  nlinarith [sq_abs y,sq_abs (x*y),pow_le_pow_left₀ (abs_nonneg _) c 2,
    pow_le_pow_left₀ (abs_nonneg _) E 2,mul_le_of_le_one_right (sq_nonneg y) i]

theorem localized_norm {U : Set X} (o : IsOpen U) (v : μ U < ⊤)
    (l : D.LocalDomain univ χ) (k : Continuous χ)
    (z : ∀ x ∉ U, χ x = 0) (w : ∀ᵐ x ∂μ, x ∉ U → h.localGamma d χ x = 0)
    (B : ∀ x, |χ x| ≤ 1) (H : ∀ᵐ x ∂μ, h.localGamma d χ x ≤ 1)
    (u : Continuous f) (i : ⇑(D.j a) =ᵐ[μ] f) (j : ⇑(D.j b) =ᵐ[μ] fun x => χ x * f x)
    (e : ⇑(D.j c) =ᵐ[μ] fun x => χ x * (χ x * f x))
    {a' : F} (p : ⇑(D.j a') =ᵐ[μ] g) (q : D.energy a c = -D.mass c a')
    (m : 0 ≤ M) (hM : ∀ x ∈ U, |f x| ≤ M ∧ |g x| ≤ M) :
    ‖b‖ ≤ Real.sqrt (3*μ.real U) * M := by
  obtain ⟨I,E⟩ := h.localization_identity d l k u i j e
  obtain ⟨J,T⟩ := sq_L2 (D.j b) j
  have A : Integrable (fun x => D.j a' x * D.j c x) μ :=
    L2.integrable_inner (𝕜 := ℝ) (D.j c) (D.j a')
  have C : Integrable (U.indicator (fun _ => 3*M^2)) μ :=
    (integrable_indicator_iff o.measurableSet).mpr (integrableOn_const v.ne)
  apply le_of_sq_le_sq _ (by positivity)
  rw [h.graph,← T,show D.energy b b = (∫ x, f x ^ 2 * h.localGamma d χ x ∂μ) -
    D.mass c a' by linarith,D.mass_eq,← add_sub_assoc,← integral_add J I]
  erw [← integral_sub (J.add I) A]
  have L : (∫ x, U.indicator (fun _ => 3*M^2) x ∂μ) = (Real.sqrt (3*μ.real U)*M)^2 := by
    rw [integral_indicator o.measurableSet,setIntegral_const,smul_eq_mul,mul_pow,
      Real.sq_sqrt (by positivity)]
    ring
  rw [← L]
  apply integral_mono_ae ((J.add I).sub A) C
  filter_upwards [w,H,p,e] with x hx h1 hp he
  simp only [Pi.sub_apply,Pi.add_apply,hp,he]
  by_cases r : x ∈ U
  · rw [indicator_of_mem r]
    exact localized_scalar m (B x) (hM x r).1 (hM x r).2 h1
  · simp [hx r,z x r,r]
end
end LiYau.FormData.IsDirichlet
