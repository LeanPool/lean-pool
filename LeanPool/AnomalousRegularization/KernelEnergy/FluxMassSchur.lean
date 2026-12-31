/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Statements.Intermediate.CoupledEnergy.MassGradNormSq
public import LeanPool.AnomalousRegularization.Statements.Intermediate.CoupledEnergy.MassNormSq
public import LeanPool.AnomalousRegularization.Statements.Intermediate.KernelEnergy.KernelSchurMatrix
public import LeanPool.AnomalousRegularization.Statements.Intermediate.KernelEnergy.SchurBound
import LeanPool.AnomalousRegularization.KernelEnergy.TorusMultiplierCLM

/-! Schur estimates for kernel fluxes in the mass-weighted factorial Sobolev norm. -/

@[expose] public noncomputable section

open MeasureTheory Homogenization AVRegularity.Sobolev
namespace AVRegularity.KernelEnergy

/-- A finite sum of L² classes has the sum of their almost-everywhere representatives. -/
theorem coeFn_sum_ae_of_eventuallyEq {I X E : Type*} [Fintype I] [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : I → Lp E 2 μ} {g : I → X → E}
    (h : ∀ i, f i =ᵐ[μ] g i) :
    (∑ i, f i) =ᵐ[μ] fun x => ∑ i, g i x := by
  classical
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ f, ae_all_iff.2 h] with x hsum hx
  rw [hsum]
  exact Finset.sum_congr rfl fun i _ => hx i

/-- Cancel the adjacent positive mass ratios under the square roots. -/
theorem mass_sqrt_ratio_mul (pii pij z : ℝ) (hpii : 0 < pii) (hpij : 0 < pij) :
    Real.sqrt (pij / pii) * Real.sqrt (pij⁻¹ * z) =
      Real.sqrt (pii⁻¹) * Real.sqrt z := by
  have hratio : (pij / pii) * (pij⁻¹ * z) = pii⁻¹ * z := by
    field_simp [ne_of_gt hpii, ne_of_gt hpij]
  rw [← Real.sqrt_mul (div_nonneg hpij.le hpii.le) (pij⁻¹ * z), hratio,
    Real.sqrt_mul (inv_nonneg.mpr hpii.le) z]

/-- Express a scaled kernel term in the mass-weighted coordinates of the Schur test. -/
theorem kernel_flux_sqrt_scale (pii pij ν s c p n z : ℝ)
    (hpii : 0 < pii) (hpij : 0 < pij) (hν : 0 < ν) (hp : 0 < p) :
    Real.sqrt (pii⁻¹) * s * (c / p) * n * Real.sqrt z =
      ν * (Real.sqrt (pij / pii) * n * (s * c / (ν * p))) *
        Real.sqrt (pij⁻¹ * z) := by
  have hroot := mass_sqrt_ratio_mul pii pij z hpii hpij
  calc
    Real.sqrt (pii⁻¹) * s * (c / p) * n * Real.sqrt z =
        ν * (Real.sqrt (pii⁻¹) * Real.sqrt z) * n * (s * c / (ν * p)) := by
          field_simp [ne_of_gt hν, ne_of_gt hp]
    _ = ν * (Real.sqrt (pij / pii) * Real.sqrt (pij⁻¹ * z)) * n *
        (s * c / (ν * p)) := by rw [← hroot]
    _ = ν * (Real.sqrt (pij / pii) * n * (s * c / (ν * p))) *
        Real.sqrt (pij⁻¹ * z) := by ring

theorem kernel_flux_mass_schur_of_energy
    {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {Γ : ι → ι → Type*} [∀ i j, Fintype (Γ i j)]
    {G : ∀ i j, Γ i j → Type*} [∀ i j α, NormedAddCommGroup (G i j α)]
    [∀ i j α, InnerProductSpace ℝ (G i j α)]
    {μ : Measure (Vec 2)} (ρ ν θ : ℝ) (hν : 0 < ν) (k D : ℕ)
    (t₀ t₁ : ℝ) (π : ι → ℝ) (hπ : ∀ i, 0 < π i)
    (B : ∀ (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)), ℝ → Vec 2 →
      (PiLp 2 (fun _ : DerivativeWord2 (d.val - 1) => G i j α)) →L[ℝ]
        (PiLp 2 (fun _ : Fin 2 => E i)))
    (C : ∀ i j (α : Γ i j), E j →L[ℝ] G i j α)
    (c : ℕ → ℝ) (r : ∀ i j, Γ i j → ℝ) (hr : ∀ i j α, 0 < r i j α)
    (hc : ∀ (i j : ι) (_α : Γ i j) (m : ℕ), m + 2 ≤ D → 0 ≤ c m)
    (A : ∀ i, JetL2 μ k (PiLp 2 (fun _ : Fin 2 => E i)))
    (X : ι → ℝ) (hX : ∀ j, 0 ≤ X j)
    (T : ∀ i j (_α : Γ i j) (_d : ↥(Finset.Icc 2 D)),
      JetL2 μ k (PiLp 2 (fun _ : Fin 2 => E i)))
    (hA : ∀ i, A i = ∑ j : ι, ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D), T i j α d)
    (hTerm : ∀ (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)),
      Real.sqrt (factorialNormSq ρ (T i j α d)) ≤
        (coefficientSeminorm ρ k t₀ t₁ (B i j α d)).toReal *
          (c (d.val - 2) / r i j α ^ (d.val - 2)) * ‖C i j α‖ *
            Real.sqrt (X j))
    (hschur : SchurBound θ (kernelSchurMatrix ν ρ π k D t₀ t₁ c r C B)) :
    massNormSq (E := fun i => PiLp 2 (fun _ : Fin 2 => E i)) (K := fun _ => k)
        ρ π A ≤ (ν * θ) ^ 2 * ∑ j : ι, (π j)⁻¹ * X j := by
  classical
  let b : ι → ι → ℝ := kernelSchurMatrix ν ρ π k D t₀ t₁ c r C B
  let x (j : ι) : ℝ := Real.sqrt ((π j)⁻¹ * X j)
  let y (i : ι) : ℝ := Real.sqrt ((π i)⁻¹ * factorialNormSq ρ (A i))
  let σ (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)) : ℝ :=
    (coefficientSeminorm ρ k t₀ t₁ (B i j α d)).toReal
  let q (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)) : ℝ :=
    σ i j α d * c (d.val - 2) / (ν * r i j α ^ (d.val - 2))
  have hschur' : SchurBound θ b := by simpa only [b] using hschur
  rcases hschur' with ⟨hrow, hcol⟩
  have hb (i j : ι) : 0 ≤ b i j := by
    change 0 ≤ Real.sqrt (π j / π i) *
      ∑ α : Γ i j, ‖C i j α‖ * ∑ d : ↥(Finset.Icc 2 D), q i j α d
    apply mul_nonneg (Real.sqrt_nonneg _)
    apply Finset.sum_nonneg
    intro α _
    apply mul_nonneg (norm_nonneg _)
    apply Finset.sum_nonneg
    intro d _
    have hd := Finset.mem_Icc.1 d.property
    have hs : 0 ≤ σ i j α d := by dsimp [σ]; exact ENNReal.toReal_nonneg
    have hc' : 0 ≤ c (d.val - 2) := hc i j α (d.val - 2) (by omega)
    have hden : 0 < ν * r i j α ^ (d.val - 2) :=
      mul_pos hν (pow_pos (hr i j α) _)
    exact div_nonneg (mul_nonneg hs hc') hden.le
  have hroot (i : ι) :
      Real.sqrt (factorialNormSq ρ (A i)) ≤
        ∑ j : ι, ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
          (coefficientSeminorm ρ k t₀ t₁ (B i j α d)).toReal *
            (c (d.val - 2) / r i j α ^ (d.val - 2)) * ‖C i j α‖ *
              Real.sqrt (X j) := by
    calc
      _ = Real.sqrt (factorialNormSq ρ
            (∑ j : ι, ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D), T i j α d)) := by rw [hA i]
      _ ≤ ∑ j : ι, Real.sqrt (factorialNormSq ρ
            (∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D), T i j α d)) :=
        factorialNorm_root_sum_le ρ (Finset.univ : Finset ι)
          (fun j => ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D), T i j α d)
      _ ≤ ∑ j : ι, ∑ α : Γ i j, Real.sqrt (factorialNormSq ρ
            (∑ d : ↥(Finset.Icc 2 D), T i j α d)) := by
        apply Finset.sum_le_sum
        intro j _
        exact factorialNorm_root_sum_le ρ (Finset.univ : Finset (Γ i j))
          (fun α => ∑ d : ↥(Finset.Icc 2 D), T i j α d)
      _ ≤ ∑ j : ι, ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
            Real.sqrt (factorialNormSq ρ (T i j α d)) := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro α _
        exact factorialNorm_root_sum_le ρ (Finset.univ : Finset (↥(Finset.Icc 2 D)))
          (fun d => T i j α d)
      _ ≤ ∑ j : ι, ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
            (coefficientSeminorm ρ k t₀ t₁ (B i j α d)).toReal *
              (c (d.val - 2) / r i j α ^ (d.val - 2)) * ‖C i j α‖ *
                Real.sqrt (X j) := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro α _
        apply Finset.sum_le_sum
        intro d _
        exact hTerm i j α d
  have hscale (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)) :
      Real.sqrt ((π i)⁻¹) * σ i j α d *
          (c (d.val - 2) / r i j α ^ (d.val - 2)) * ‖C i j α‖ *
          Real.sqrt (X j) =
        ν * (Real.sqrt (π j / π i) * ‖C i j α‖ * q i j α d) * x j := by
    dsimp only [x, σ, q]
    exact kernel_flux_sqrt_scale (π i) (π j) ν (coefficientSeminorm ρ k t₀ t₁
      (B i j α d)).toReal (c (d.val - 2)) (r i j α ^ (d.val - 2))
      ‖C i j α‖ (X j) (hπ i) (hπ j) hν
      (pow_pos (hr i j α) _)
  have hpair (i j : ι) :
      Real.sqrt ((π i)⁻¹) *
          (∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
            (coefficientSeminorm ρ k t₀ t₁ (B i j α d)).toReal *
              (c (d.val - 2) / r i j α ^ (d.val - 2)) * ‖C i j α‖ *
                Real.sqrt (X j)) = ν * b i j * x j := by
    calc
      _ = ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
            Real.sqrt ((π i)⁻¹) * σ i j α d *
              (c (d.val - 2) / r i j α ^ (d.val - 2)) * ‖C i j α‖ *
              Real.sqrt (X j) := by
        simp_rw [Finset.mul_sum]
        dsimp only [σ]
        apply Finset.sum_congr rfl
        intro α _
        apply Finset.sum_congr rfl
        intro d _
        ring
      _ = ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
            ν * (Real.sqrt (π j / π i) * ‖C i j α‖ * q i j α d) * x j := by
        apply Finset.sum_congr rfl
        intro α _
        apply Finset.sum_congr rfl
        intro d _
        exact hscale i j α d
      _ = ν * (Real.sqrt (π j / π i) *
            ∑ α : Γ i j, ‖C i j α‖ * ∑ d : ↥(Finset.Icc 2 D), q i j α d) * x j := by
        calc
          _ = ∑ α : Γ i j, (ν * Real.sqrt (π j / π i) * x j * ‖C i j α‖) *
                ∑ d : ↥(Finset.Icc 2 D), q i j α d := by
            apply Finset.sum_congr rfl
            intro α _
            calc
              _ = ∑ d : ↥(Finset.Icc 2 D),
                    (ν * Real.sqrt (π j / π i) * x j * ‖C i j α‖) * q i j α d := by
                apply Finset.sum_congr rfl
                intro d _
                ring
              _ = _ := by rw [Finset.mul_sum]
          _ = (ν * Real.sqrt (π j / π i) * x j) *
                ∑ α : Γ i j, ‖C i j α‖ * ∑ d : ↥(Finset.Icc 2 D), q i j α d := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro α _
            ring
          _ = _ := by ring
      _ = ν * b i j * x j := by dsimp only [b, kernelSchurMatrix, q, σ]
  have hyBound (i : ι) : 0 ≤ y i ∧ y i ≤ ν * ∑ j : ι, b i j * x j := by
    constructor
    · exact Real.sqrt_nonneg _
    · have hInv : 0 ≤ (π i)⁻¹ := inv_nonneg.mpr (hπ i).le
      have hsplit : y i = Real.sqrt ((π i)⁻¹) * Real.sqrt (factorialNormSq ρ (A i)) := by
        dsimp [y]
        rw [Real.sqrt_mul hInv (factorialNormSq ρ (A i))]
      rw [hsplit]
      calc
        Real.sqrt ((π i)⁻¹) * Real.sqrt (factorialNormSq ρ (A i)) ≤
            Real.sqrt ((π i)⁻¹) *
              ∑ j : ι, ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
                (coefficientSeminorm ρ k t₀ t₁ (B i j α d)).toReal *
                  (c (d.val - 2) / r i j α ^ (d.val - 2)) * ‖C i j α‖ *
                    Real.sqrt (X j) :=
          mul_le_mul_of_nonneg_left (hroot i) (Real.sqrt_nonneg _)
        _ = ∑ j : ι, ν * b i j * x j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          exact hpair i j
        _ = ν * ∑ j : ι, b i j * x j := by
          symm
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
  have hfinite := AVRegularity.KernelEnergy.finiteRootSchur b x y ν θ hν
    hb hrow hcol hyBound
  have hxSq : (∑ j : ι, x j ^ 2) = ∑ j : ι, (π j)⁻¹ * X j := by
    unfold x
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (hπ j).le) (hX j))]
  have hySq : (∑ i : ι, y i ^ 2) = massNormSq
      (E := fun i => PiLp 2 (fun _ : Fin 2 => E i)) (K := fun _ => k) ρ π A := by
    unfold y massNormSq
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (hπ i).le)
      (factorialNormSq_nonneg ρ (A i)))]
  rw [← hySq]
  calc
    (∑ i : ι, y i ^ 2) ≤ (ν * θ) ^ 2 * ∑ j : ι, x j ^ 2 := hfinite
    _ = (ν * θ) ^ 2 * ∑ j : ι, (π j)⁻¹ * X j := by rw [hxSq]

/-- Apply the mass-weighted kernel Schur estimate to the factorial gradient energies. -/
theorem kernel_flux_mass_schur
    {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {Γ : ι → ι → Type*} [∀ i j, Fintype (Γ i j)]
    {G : ∀ i j, Γ i j → Type*} [∀ i j α, NormedAddCommGroup (G i j α)]
    [∀ i j α, InnerProductSpace ℝ (G i j α)]
    {μ : Measure (Vec 2)} (ρ ν θ : ℝ) (hν : 0 < ν) (k D : ℕ)
    (t₀ t₁ : ℝ) (π : ι → ℝ) (hπ : ∀ i, 0 < π i)
    (B : ∀ (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)), ℝ → Vec 2 →
      (PiLp 2 (fun _ : DerivativeWord2 (d.val - 1) => G i j α)) →L[ℝ]
        (PiLp 2 (fun _ : Fin 2 => E i)))
    (C : ∀ i j (α : Γ i j), E j →L[ℝ] G i j α)
    (c : ℕ → ℝ) (r : ∀ i j, Γ i j → ℝ) (hr : ∀ i j α, 0 < r i j α)
    (hc : ∀ (i j : ι) (_α : Γ i j) (m : ℕ), m + 2 ≤ D → 0 ≤ c m)
    (A : ∀ i, JetL2 μ k (PiLp 2 (fun _ : Fin 2 => E i)))
    (V : ∀ j, JetL2 μ (k + 1) (E j))
    (T : ∀ i j (_α : Γ i j) (_d : ↥(Finset.Icc 2 D)),
      JetL2 μ k (PiLp 2 (fun _ : Fin 2 => E i)))
    (hA : ∀ i, A i = ∑ j : ι, ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D), T i j α d)
    (hTerm : ∀ (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)),
      Real.sqrt (factorialNormSq ρ (T i j α d)) ≤
        (coefficientSeminorm ρ k t₀ t₁ (B i j α d)).toReal *
          (c (d.val - 2) / r i j α ^ (d.val - 2)) * ‖C i j α‖ *
            Real.sqrt (gradFactorialNormSq ρ (V j)))
    (hschur : SchurBound θ (kernelSchurMatrix ν ρ π k D t₀ t₁ c r C B)) :
    massNormSq (E := fun i => PiLp 2 (fun _ : Fin 2 => E i)) (K := fun _ => k)
        ρ π A ≤ (ν * θ) ^ 2 * massGradNormSq (E := E) (K := fun _ => k) ρ π V := by
  classical
  apply kernel_flux_mass_schur_of_energy ρ ν θ hν k D t₀ t₁ π hπ B C c r hr hc A
    (fun j => gradFactorialNormSq ρ (V j)) ?_ T hA hTerm hschur
  intro j
  unfold gradFactorialNormSq
  refine Finset.sum_nonneg fun n _ => mul_nonneg (factorialWeight_nonneg ρ n.val) ?_
  exact Finset.sum_nonneg fun word _ => sq_nonneg _

end AVRegularity.KernelEnergy
