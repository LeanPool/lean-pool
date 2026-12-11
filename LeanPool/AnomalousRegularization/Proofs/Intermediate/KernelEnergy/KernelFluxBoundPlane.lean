/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
module

public import LeanPool.AnomalousRegularization.Statements.Intermediate.KernelEnergy.KernelWeakSolutionTorus
public import LeanPool.AnomalousRegularization.Statements.Intermediate.CoupledEnergy.MassGradNormSq
public import LeanPool.AnomalousRegularization.KernelEnergy.PlaneFluxTerm
public import LeanPool.AnomalousRegularization.KernelEnergy.FluxMassSchur
import LeanPool.AnomalousRegularization.KernelEnergy.TorusFactorialReadout
public import LeanPool.AnomalousRegularization.Statements.Intermediate.KernelEnergy.SpatialRegularizer
import Mathlib.Algebra.Order.Star.Real

/-! Order consistency of the kernel-regularized system. A solution at order `k'`,
truncated, is a solution at every lower order `k ≤ k'`; with uniqueness at order `k` this identifies
it with the order-`k` solution. No analytic premises are needed. -/

section

@[expose] public section

open MeasureTheory Homogenization AVRegularity.Sobolev

namespace AVRegularity.Providers

private theorem truncate_valueIndex {m n : ℕ} (hmn : m ≤ n) :
    truncateJetIndex hmn (valueIndex2 m) = valueIndex2 n := by
  apply Sigma.ext
  · apply Fin.ext
    rfl
  · simp [truncateJetIndex, valueIndex2, valueIndex]

private theorem truncateTorus_toFunction_jet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {m n : ℕ} (hmn : m ≤ n) (f : TorusHk n E) (a : JetIndex2 m) :
    (truncateTorusHk hmn f).toFunction.jet a =
      f.toFunction.jet (truncateJetIndex hmn a) := by
  rfl

private theorem truncateTorus_toFunction_value {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {m n : ℕ} (hmn : m ≤ n) (f : TorusHk n E) :
    (truncateTorusHk hmn f).toFunction.jet (valueIndex2 m) =
      f.toFunction.jet (valueIndex2 n) := by
  rw [truncateTorus_toFunction_jet, truncate_valueIndex]

private theorem truncateTorus_toFunction_sameIndex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {m n : ℕ} (hmn : m ≤ n) (f : TorusHk n E) (a : JetIndex2 m) :
    (truncateTorusHk hmn f).toFunction.jet a =
      f.toFunction.jet ⟨⟨a.1.val, by omega⟩, a.2⟩ := by
  rw [truncateTorus_toFunction_jet]
  rfl


/-- Truncation of an order-`k'` kernel-regularized solution is an order-`k` solution (the
    consistency of orders behind the uniqueness in Proposition 7.3 of the paper). -/
theorem kernel_solution_truncate_torus (t₀ t₁ ν : ℝ) (v : ℝ → Vec 2 → Vec 2)
    (k k' D : ℕ) (hkk' : k ≤ k')
    {ι : Type*} [Fintype ι] {h : ι → Type*}
    [∀ i, NormedAddCommGroup (h i)] [∀ i, InnerProductSpace ℝ (h i)]
    [∀ i, FiniteDimensional ℝ (h i)]
    [∀ i, CompleteSpace (h i)]
    {Γ : ι → ι → Type*} [∀ i j, Fintype (Γ i j)]
    {G : ∀ i j, Γ i j → Type*} [∀ i j α, NormedAddCommGroup (G i j α)]
    [∀ i j α, InnerProductSpace ℝ (G i j α)]
    [∀ i j α, CompleteSpace (G i j α)]
    (B : ∀ (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)), ℝ → Vec 2 →
      (PiLp 2 (fun _ : DerivativeWord2 (d.1 - 1) => G i j α)) →L[ℝ]
        (PiLp 2 (fun _ : Fin 2 => h i)))
    (C : ∀ i j (α : Γ i j), h j →L[ℝ] G i j α)
    (S : ∀ i j (α : Γ i j), ℝ → (Lp (G i j α) 2 (volume.restrict AVenhance.unitCube)) →L[ℝ]
      (Lp (G i j α) 2 (volume.restrict AVenhance.unitCube)))
    (f : ∀ i, TorusHk k' (h i))
    (F : ∀ i, ℝ → TorusHk k' (PiLp 2 (fun _ : Fin 2 => h i)))
    (g : ∀ i, ℝ → TorusHk k' (h i))
    (u : ∀ i, ℝ → TorusHk k' (h i)) (w : ∀ i, ℝ → TorusHk (k' + 1) (h i))
    (y : ∀ i j (α : Γ i j), ℝ → TorusHk (k' + D - 1) (G i j α))
    (hsol : IsKernelWeakSolutionTorus ν t₀ t₁ v k' D B C S f F g u w y) :
    IsKernelWeakSolutionTorus ν t₀ t₁ v k D B C S
      (fun i => truncateTorusHk hkk' (f i))
      (fun i s => truncateTorusHk hkk' (F i s))
      (fun i s => truncateTorusHk hkk' (g i s))
      (fun i s => truncateTorusHk hkk' (u i s))
      (fun i s => truncateTorusHk (Nat.succ_le_succ hkk') (w i s))
      (fun i j α s => truncateTorusHk (by omega) (y i j α s)) :=
by
  classical
  rcases hsol with ⟨hu, hw, htrace, hinit, hyMem, hyValue, hweak⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (truncateTorusHk hkk').continuous.comp_continuousOn (hu i)
  · intro i
    exact (truncateTorusHk (Nat.succ_le_succ hkk')).comp_memLp' (hw i)
  · intro i
    filter_upwards [htrace i] with s hs
    apply TorusHk.ext_value
    have hs' := congrArg (fun z : TorusHk k' (h i) =>
      z.val (truncateJetIndex hkk' (valueIndex2 k))) hs
    simpa [truncateTorusHk_apply, truncate_valueIndex] using hs'
  · intro i
    exact congrArg (truncateTorusHk hkk') (hinit i)
  · intro i j α
    exact (truncateTorusHk (by omega : k + D - 1 ≤ k' + D - 1)).comp_memLp'
      (hyMem i j α)
  · intro i j α
    have hycut : k + D - 1 ≤ k' + D - 1 := by omega
    have hwcut : k + 1 ≤ k' + 1 := Nat.add_le_add_right hkk' 1
    have hyidx := truncate_valueIndex hycut
    have hwidx := truncate_valueIndex hwcut
    filter_upwards [hyValue i j α] with s hs
    simpa only [truncateTorusHk_apply, hyidx, hwidx] using hs
  · intro i t ht φ
    have hs := hweak i t ht φ
    have hcutW : k + 1 ≤ k' + 1 := Nat.add_le_add_right hkk' 1
    have hcutY : k + D - 1 ≤ k' + D - 1 := by omega
    have hu : (truncateTorusHk hkk' (u i t)).toFunction.jet (valueIndex2 k) =
        (u i t).toFunction.jet (valueIndex2 k') := truncateTorus_toFunction_value hkk' _
    have hf : (truncateTorusHk hkk' (f i)).toFunction.jet (valueIndex2 k) =
        (f i).toFunction.jet (valueIndex2 k') := truncateTorus_toFunction_value hkk' _
    have hF (s : ℝ) : (truncateTorusHk hkk' (F i s)).toFunction.jet (valueIndex2 k) =
        (F i s).toFunction.jet (valueIndex2 k') := truncateTorus_toFunction_value hkk' _
    have hg (s : ℝ) : (truncateTorusHk hkk' (g i s)).toFunction.jet (valueIndex2 k) =
        (g i s).toFunction.jet (valueIndex2 k') := truncateTorus_toFunction_value hkk' _
    have hw' (s : ℝ) (m : Fin 2) :
        (truncateTorusHk (Nat.succ_le_succ hkk') (w i s)).toFunction.jet
            ⟨⟨1, by omega⟩, fun _ => m⟩ =
          (w i s).toFunction.jet ⟨⟨1, by omega⟩, fun _ => m⟩ :=
      truncateTorus_toFunction_sameIndex hcutW _ _
    have hy' (j : ι) (α : Γ i j) (s : ℝ) (d : ↥(Finset.Icc 2 D))
        (a : DerivativeWord2 (d.1 - 1)) :
        (truncateTorusHk hcutY (y i j α s)).toFunction.jet
            ⟨⟨d.1 - 1, by have := Finset.mem_Icc.1 d.2; omega⟩, a⟩ =
          (y i j α s).toFunction.jet
            ⟨⟨d.1 - 1, by have := Finset.mem_Icc.1 d.2; omega⟩, a⟩ :=
      truncateTorus_toFunction_sameIndex hcutY _ _
    simpa only [hu, hf, hF, hg, hw', hy'] using hs

end AVRegularity.Providers
end
end

section
@[expose] public noncomputable section
open MeasureTheory Homogenization AVRegularity.Sobolev
open AVRegularity.CoupledEnergy.Galerkin
open AVRegularity.KernelEnergy
namespace AVRegularity.Providers

private theorem castJetIndex_truncate {L H J r : ℕ} (hLH : L = H) (hJL : J ≤ L)
    (hrH : r < H + 1) (hrJ : r < J + 1) (word : DerivativeWord2 r) :
    cast (congrArg JetIndex2 hLH.symm) (⟨⟨r, hrH⟩, word⟩ : JetIndex2 H) =
      truncateJetIndex hJL (⟨⟨r, hrJ⟩, word⟩ : JetIndex2 J) := by
  cases hLH
  apply Sigma.ext
  · apply Fin.ext
    rfl
  · rfl

private theorem planeHk_sum_value {α E : Type*} [Fintype α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {K : ℕ}
    (f : α → PlaneHk Set.univ K E) (a : JetIndex2 K) :
    ((∑ i, f i : PlaneHk Set.univ K E).val).ofLp a =
      ∑ i, ((f i).val).ofLp a := by
  change (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : JetIndex2 K =>
      Lp E 2 (volume.restrict Set.univ)) a)
      ((planeHkGraph (E := E) Set.univ K).toSubmodule.subtype (∑ i, f i)) = _
  rw [map_sum]
  rw [map_sum]
  rfl

private theorem planeKernelFluxTerm_root_le_of_lift (t₀ t₁ ρ : ℝ) (hρ : 0 < ρ)
    (k D : ℕ)
    {ι : Type*} {h : ι → Type*}
    [∀ i, NormedAddCommGroup (h i)] [∀ i, InnerProductSpace ℝ (h i)]
    [∀ i, CompleteSpace (h i)]
    {Γ : ι → ι → Type*}
    {G : ∀ i j, Γ i j → Type*} [∀ i j α, NormedAddCommGroup (G i j α)]
    [∀ i j α, InnerProductSpace ℝ (G i j α)] [∀ i j α, FiniteDimensional ℝ (G i j α)]
    [∀ i j α, CompleteSpace (G i j α)]
    (B : ∀ (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)), ℝ → Vec 2 →
      (PiLp 2 (fun _ : DerivativeWord2 (d.1 - 1) => G i j α)) →L[ℝ]
        (PiLp 2 (fun _ : Fin 2 => h i)))
    (hB_smooth : ∀ i j α d, ∀ t ∈ Set.Icc t₀ t₁, ContDiff ℝ (k : ℕ) (B i j α d t))
    (hB_fin : ∀ i j α d, coefficientSeminorm ρ k t₀ t₁ (B i j α d) ≠ ⊤)
    (C : ∀ i j (α : Γ i j), h j →L[ℝ] G i j α)
    (S : ∀ i j (α : Γ i j), ℝ →
      (Lp (G i j α) 2 (volume.restrict (Set.univ : Set (Vec 2)))) →L[ℝ]
      (Lp (G i j α) 2 (volume.restrict (Set.univ : Set (Vec 2)))))
    (c : ℕ → ℝ) (r : ∀ i j, Γ i j → ℝ) (hr : ∀ i j α, 0 < r i j α)
    (hS : ∀ i j α, IsSpatialRegularizer ρ k D t₀ t₁ c (r i j α) (S i j α))
    (t : ℝ) (ht_mem : t ∈ Set.Icc t₀ t₁)
    (V : ∀ i, PlaneHk Set.univ (k + 1) (h i)) :
    let highBase := k + (D - 2) + 1
    ∀ (Ybase : ∀ i j (α : Γ i j), PlaneHk Set.univ highBase (G i j α)),
    (∀ i j (α : Γ i j) q m, (hm : m + 2 ≤ D) → ∃ Z : PlaneHk Set.univ (k + m) (G i j α),
        Z.val (valueIndex2 (k + m)) = S i j α t
          ((C i j α).compLpL 2 (volume.restrict Set.univ)
            ((derivativePlaneHk (K := k) (r := 1) (fun _ : Fin 1 => q) (V j)).val
              (valueIndex2 k))) ∧
        derivFactorialNormSq m ρ Z.val ≤ (c m / r i j α ^ m) ^ 2 *
          factorialNormSq ρ ((mapPlaneHk (C i j α)
            (derivativePlaneHk (K := k) (r := 1) (fun _ : Fin 1 => q) (V j))).val) ∧
        truncatePlaneHk (by omega : k + m ≤ k + (D - 2))
          (derivativePlaneHk (K := k + (D - 2)) (r := 1) (fun _ : Fin 1 => q) (Ybase i j α)) = Z) →
    let lowJet (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)) :
        PlaneHk Set.univ (k + ((d.1 - 2) + 1)) (G i j α) :=
      truncatePlaneHk (by have := Finset.mem_Icc.1 d.2; dsimp [highBase]; omega)
        (Ybase i j α)
    let term (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)) :=
      planeKernelFluxTerm (K := k) (m := d.1 - 2) (r := d.1 - 1)
        (by have := Finset.mem_Icc.1 d.2; omega) ρ hρ t₀ t₁
        (B i j α d) (hB_fin i j α d) t ht_mem (hB_smooth i j α d t ht_mem)
        (lowJet i j α d)
    ∀ (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)),
      Real.sqrt (factorialNormSq ρ (term i j α d).val) ≤
        (coefficientSeminorm ρ k t₀ t₁ (B i j α d)).toReal *
          (c (d.1 - 2) / r i j α ^ (d.1 - 2)) * ‖C i j α‖ *
            Real.sqrt (gradFactorialNormSq ρ (V j).val) := by
  classical
  intro highBase Ybase hLiftGrad lowJet term i j α d
  have hd := Finset.mem_Icc.1 d.2
  let m := d.1 - 2
  have hm : m + 2 ≤ D := by dsimp [m]; omega
  have hKL : k + m ≤ k + (D - 2) := by dsimp [m]; omega
  have hZex : ∀ q : Fin 2, ∃ Z : PlaneHk Set.univ (k + m) (G i j α),
      derivFactorialNormSq m ρ Z.val ≤
        (c m / r i j α ^ m) ^ 2 * factorialNormSq ρ
          ((mapPlaneHk (C i j α)
            (derivativePlaneHk (K := k) (r := 1) (fun _ : Fin 1 => q) (V j))).val) ∧
      truncatePlaneHk hKL
        (derivativePlaneHk (K := k + (D - 2)) (r := 1)
          (fun _ : Fin 1 => q) (Ybase i j α)) = Z := by
    intro q
    obtain ⟨Z, _, hZnorm, hZtrunc⟩ := hLiftGrad i j α q m hm
    exact ⟨Z, hZnorm, hZtrunc⟩
  choose Z hZnorm hZtrunc using hZex
  have hderiv (q : Fin 2) :
      derivativePlaneHk (K := k + m) (r := 1) (fun _ : Fin 1 => q)
          (lowJet i j α d) = Z q := by
    have hcomm := truncatePlane_derivative_commute hKL (Ybase i j α) q
    simpa [lowJet, m] using hcomm.trans (hZtrunc q)
  have hshift := planeDerivFactorialNormSq_succ ρ (lowJet i j α d) Z hderiv
  have hc : 0 ≤ c m := (hS i j α).2.2.1 m hm
  have hγ : 0 ≤ c m / r i j α ^ m :=
    div_nonneg hc (pow_nonneg (hr i j α).le _)
  have hmapSum :
      (∑ q : Fin 2, factorialNormSq ρ
        ((mapPlaneHk (C i j α)
          (derivativePlaneHk (K := k) (r := 1) (fun _ : Fin 1 => q) (V j))).val)) ≤
      ‖C i j α‖ ^ 2 * gradFactorialNormSq ρ (V j).val := by
    calc
      _ ≤ ∑ q : Fin 2, ‖C i j α‖ ^ 2 * factorialNormSq ρ
          ((derivativePlaneHk (K := k) (r := 1)
            (fun _ : Fin 1 => q) (V j)).val) := by
        apply Finset.sum_le_sum
        intro q _
        exact mapPlaneHk_factorialNormSq_le ρ (C i j α)
          (derivativePlaneHk (K := k) (r := 1) (fun _ : Fin 1 => q) (V j))
      _ = ‖C i j α‖ ^ 2 * ∑ q : Fin 2, factorialNormSq ρ
          ((derivativePlaneHk (K := k) (r := 1)
            (fun _ : Fin 1 => q) (V j)).val) := by rw [← Finset.mul_sum]
      _ = ‖C i j α‖ ^ 2 * gradFactorialNormSq ρ (V j).val := by
        rw [planeGradientFactorialNormSq]
  have hYbound : derivFactorialNormSq (m + 1) ρ (lowJet i j α d).val ≤
      (c m / r i j α ^ m) ^ 2 * ‖C i j α‖ ^ 2 *
        gradFactorialNormSq ρ (V j).val := by
    rw [hshift]
    calc
      (∑ q : Fin 2, derivFactorialNormSq m ρ (Z q).val) ≤
          ∑ q : Fin 2, (c m / r i j α ^ m) ^ 2 *
            ‖C i j α‖ ^ 2 * factorialNormSq ρ
              ((derivativePlaneHk (K := k) (r := 1)
                (fun _ : Fin 1 => q) (V j)).val) := by
        apply Finset.sum_le_sum
        intro q _
        calc
          derivFactorialNormSq m ρ (Z q).val ≤
              (c m / r i j α ^ m) ^ 2 * factorialNormSq ρ
                ((mapPlaneHk (C i j α)
                  (derivativePlaneHk (K := k) (r := 1)
                    (fun _ : Fin 1 => q) (V j))).val) := hZnorm q
          _ ≤ (c m / r i j α ^ m) ^ 2 *
              (‖C i j α‖ ^ 2 * factorialNormSq ρ
                ((derivativePlaneHk (K := k) (r := 1)
                  (fun _ : Fin 1 => q) (V j)).val)) :=
            mul_le_mul_of_nonneg_left
              (mapPlaneHk_factorialNormSq_le ρ (C i j α)
                (derivativePlaneHk (K := k) (r := 1)
                  (fun _ : Fin 1 => q) (V j))) (sq_nonneg _)
          _ = _ := by ring
      _ = (c m / r i j α ^ m) ^ 2 * ‖C i j α‖ ^ 2 *
          (∑ q : Fin 2, factorialNormSq ρ
            ((derivativePlaneHk (K := k) (r := 1)
              (fun _ : Fin 1 => q) (V j)).val)) := by
        simp_rw [Finset.mul_sum]
      _ = (c m / r i j α ^ m) ^ 2 * ‖C i j α‖ ^ 2 *
          gradFactorialNormSq ρ (V j).val := by rw [planeGradientFactorialNormSq]
  have hCnonneg : 0 ≤ ‖C i j α‖ := norm_nonneg _
  have hgradNonneg : 0 ≤ gradFactorialNormSq ρ (V j).val := by
    unfold gradFactorialNormSq
    apply Finset.sum_nonneg
    intro q _
    apply mul_nonneg (factorialWeight_nonneg ρ q.val)
    apply Finset.sum_nonneg
    intro word _
    positivity
  have hrword : d.1 - 1 = m + 1 := by dsimp [m]; omega
  simpa [m] using planeKernelFluxTerm_factorialNorm_le
    (K := k) (m := m) (r := d.1 - 1) hrword ρ hρ t₀ t₁ (B i j α d)
    (hB_fin i j α d) t ht_mem (hB_smooth i j α d t ht_mem)
    (lowJet i j α d) (c m / r i j α ^ m) hγ ‖C i j α‖ hCnonneg
    (gradFactorialNormSq ρ (V j).val) hgradNonneg hYbound

private theorem planeKernelFluxTerm_base_ae_of_lift (t₀ t₁ ρ : ℝ) (hρ : 0 < ρ)
    (k D : ℕ)
    {ι : Type*} {h : ι → Type*}
    [∀ i, NormedAddCommGroup (h i)] [∀ i, InnerProductSpace ℝ (h i)]
    [∀ i, CompleteSpace (h i)]
    {Γ : ι → ι → Type*}
    {G : ∀ i j, Γ i j → Type*} [∀ i j α, NormedAddCommGroup (G i j α)]
    [∀ i j α, InnerProductSpace ℝ (G i j α)] [∀ i j α, FiniteDimensional ℝ (G i j α)]
    [∀ i j α, CompleteSpace (G i j α)]
    (B : ∀ (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)), ℝ → Vec 2 →
      (PiLp 2 (fun _ : DerivativeWord2 (d.1 - 1) => G i j α)) →L[ℝ]
        (PiLp 2 (fun _ : Fin 2 => h i)))
    (hB_smooth : ∀ i j α d, ∀ t ∈ Set.Icc t₀ t₁, ContDiff ℝ (k : ℕ) (B i j α d t))
    (hB_fin : ∀ i j α d, coefficientSeminorm ρ k t₀ t₁ (B i j α d) ≠ ⊤)
    (t : ℝ) (ht_mem : t ∈ Set.Icc t₀ t₁) :
    let highBase := k + (D - 2) + 1
    ∀ (hOrder : highBase = k + D - 1)
      (Ybase : ∀ i j (α : Γ i j), PlaneHk Set.univ highBase (G i j α)),
    let Y : ∀ i j (α : Γ i j), PlaneHk Set.univ (k + D - 1) (G i j α) :=
      fun i j α => castPlaneHk hOrder (Ybase i j α)
    let lowJet (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)) :
        PlaneHk Set.univ (k + ((d.1 - 2) + 1)) (G i j α) :=
      truncatePlaneHk (by have := Finset.mem_Icc.1 d.2; dsimp [highBase]; omega)
        (Ybase i j α)
    let term (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)) :=
      planeKernelFluxTerm (K := k) (m := d.1 - 2) (r := d.1 - 1)
        (by have := Finset.mem_Icc.1 d.2; omega) ρ hρ t₀ t₁
        (B i j α d) (hB_fin i j α d) t ht_mem (hB_smooth i j α d t ht_mem)
        (lowJet i j α d)
    ∀ (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)),
      (term i j α d).toFunction.jet (valueIndex2 k) =ᵐ[volume.restrict Set.univ]
        fun x => B i j α d t x (WithLp.toLp 2 fun word : DerivativeWord2 (d.1 - 1) =>
          (Y i j α).toFunction.jet
            ⟨⟨d.1 - 1, by have := Finset.mem_Icc.1 d.2; omega⟩, word⟩ x) := by
  classical
  intro highBase hOrder Ybase Y lowJet term i j α d
  have hd := Finset.mem_Icc.1 d.2
  have hm : d.1 - 1 = (d.1 - 2) + 1 := by omega
  let lowOrder := k + ((d.1 - 2) + 1)
  have hcut : lowOrder ≤ highBase := by dsimp [lowOrder, highBase]; omega
  let hiIdx (word : DerivativeWord2 (d.1 - 1)) : JetIndex2 (k + D - 1) :=
    ⟨⟨d.1 - 1, by have := Finset.mem_Icc.1 d.2; omega⟩, word⟩
  let loIdx (word : DerivativeWord2 (d.1 - 1)) : JetIndex2 lowOrder :=
    ⟨⟨d.1 - 1, by omega⟩, word⟩
  have hidx (word : DerivativeWord2 (d.1 - 1)) :
      cast (congrArg JetIndex2 hOrder.symm) (hiIdx word) =
        truncateJetIndex hcut (loIdx word) := by
    have hrHi : d.1 - 1 < (k + D - 1) + 1 := by
      have hd := Finset.mem_Icc.1 d.2
      omega
    have hrLo : d.1 - 1 < lowOrder + 1 := by
      dsimp [lowOrder]
      omega
    exact castJetIndex_truncate hOrder hcut hrHi hrLo word
  have hlow (word : DerivativeWord2 (d.1 - 1)) :
      (lowJet i j α d).toFunction.jet
          (loIdx word) =ᵐ[
            volume.restrict Set.univ]
        (Ybase i j α).toFunction.jet
          (truncateJetIndex hcut (loIdx word)) := by
    simpa [lowJet, lowOrder] using
      truncatePlaneHk_toFunction_jet_ae hcut (Ybase i j α) (loIdx word)
  have harray : (fun x => WithLp.toLp 2 fun word : DerivativeWord2 (d.1 - 1) =>
      (lowJet i j α d).toFunction.jet
        ⟨⟨d.1 - 1, by omega⟩, word⟩ x) =ᵐ[
          volume.restrict Set.univ]
      fun x => WithLp.toLp 2 fun word : DerivativeWord2 (d.1 - 1) =>
        (Y i j α).toFunction.jet
          ⟨⟨d.1 - 1, by have := Finset.mem_Icc.1 d.2; omega⟩, word⟩ x := by
    have hall : ∀ᵐ x ∂(volume.restrict Set.univ), ∀ word : DerivativeWord2 (d.1 - 1),
        (lowJet i j α d).toFunction.jet
            (loIdx word) x =
          (Y i j α).toFunction.jet
            (hiIdx word) x := by
      apply ae_all_iff.2
      intro word
      have hcast := castPlaneHk_toFunction_jet hOrder (Ybase i j α) (hiIdx word)
      filter_upwards [hlow word] with x hx
      calc
        (lowJet i j α d).toFunction.jet
            (loIdx word) x =
          (Ybase i j α).toFunction.jet
            (truncateJetIndex hcut (loIdx word)) x := hx
        _ = (Ybase i j α).toFunction.jet
            (cast (congrArg JetIndex2 hOrder.symm) (hiIdx word)) x := by
              rw [← hidx word]
        _ = (Y i j α).toFunction.jet
            (hiIdx word) x :=
          congrFun hcast.symm x
    filter_upwards [hall] with x hx
    apply PiLp.ext
    intro word
    exact hx word
  have hterm := planeKernelFluxTerm_base_ae hm ρ hρ t₀ t₁ (B i j α d)
    (hB_fin i j α d) t ht_mem (hB_smooth i j α d t ht_mem) (lowJet i j α d)
  filter_upwards [hterm, harray] with x htermx harrayx
  exact htermx.trans (congrArg (B i j α d t x) harrayx)

/-- **Kernel flux bound** on the plane. -/
theorem kernel_flux_bound_plane (t₀ t₁ : ℝ) (_ht : t₀ ≤ t₁) (ρ : ℝ) (hρ : 0 < ρ)
    (ν : ℝ) (hν : 0 < ν) (k : ℕ)
    (D : ℕ) (hD : 2 ≤ D)
    {ι : Type*} [Fintype ι] {h : ι → Type*}
    [∀ i, NormedAddCommGroup (h i)] [∀ i, InnerProductSpace ℝ (h i)]
    [∀ i, MeasurableSpace (h i)]
    [∀ i, CompleteSpace (h i)]
    {Γ : ι → ι → Type*} [∀ i j, Fintype (Γ i j)]
    {G : ∀ i j, Γ i j → Type*} [∀ i j α, NormedAddCommGroup (G i j α)]
    [∀ i j α, InnerProductSpace ℝ (G i j α)] [∀ i j α, FiniteDimensional ℝ (G i j α)]
    [∀ i j α, MeasurableSpace (G i j α)]
    [∀ i j α, CompleteSpace (G i j α)]
    (π : ι → ℝ) (hπ : ∀ i, 0 < π i)
    (B : ∀ (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)), ℝ → Vec 2 →
      (PiLp 2 (fun _ : DerivativeWord2 (d.1 - 1) => G i j α)) →L[ℝ]
        (PiLp 2 (fun _ : Fin 2 => h i)))
    (_hB_meas : ∀ i j α d, Measurable fun p : Set.Icc t₀ t₁ × Vec 2 =>
      B i j α d p.1 p.2)
    (hB_smooth : ∀ i j α d, ∀ t ∈ Set.Icc t₀ t₁, ContDiff ℝ (k : ℕ) (B i j α d t))
    (hB_fin : ∀ i j α d, coefficientSeminorm ρ k t₀ t₁ (B i j α d) ≠ ⊤)
    (C : ∀ i j (α : Γ i j), h j →L[ℝ] G i j α)
    (S : ∀ i j (α : Γ i j), ℝ →
      (Lp (G i j α) 2 (volume.restrict (Set.univ : Set (Vec 2)))) →L[ℝ]
      (Lp (G i j α) 2 (volume.restrict (Set.univ : Set (Vec 2)))))
    (c : ℕ → ℝ) (r : ∀ i j, Γ i j → ℝ) (hr : ∀ i j α, 0 < r i j α)
    (hS : ∀ i j α, IsSpatialRegularizer ρ k D t₀ t₁ c (r i j α) (S i j α))
    (θ : ℝ) (_hθ : θ ≤ 1 / 8)
    (hschur : SchurBound θ (kernelSchurMatrix ν ρ π k D t₀ t₁ c r C B))
    (t : ℝ) (ht_mem : t ∈ Set.Icc t₀ t₁)
    (V : ∀ i, PlaneHk Set.univ (k + 1) (h i)) :
    ∃ (Y : ∀ i j (α : Γ i j), PlaneHk Set.univ (k + D - 1) (G i j α))
      (A : ∀ i, PlaneHk Set.univ k (PiLp 2 (fun _ : Fin 2 => h i))),
      (∀ i j α, (Y i j α).val (valueIndex2 (k + D - 1)) =
          S i j α t ((C i j α).compLp ((V j).val (valueIndex2 (k + 1))))) ∧
      (∀ i, (A i).toFunction.jet (valueIndex2 k) =ᵐ[volume.restrict Set.univ]
          fun x => ∑ j : ι, ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
            B i j α d t x (WithLp.toLp 2 fun word : DerivativeWord2 (d.1 - 1) =>
              (Y i j α).toFunction.jet
                ⟨⟨d.1 - 1, by have := Finset.mem_Icc.1 d.2; omega⟩, word⟩ x)) ∧
      massNormSq (E := fun i => PiLp 2 (fun _ : Fin 2 => h i)) (K := fun _ => k) ρ π
          (fun i => (A i).val)
        ≤ (ν * θ) ^ 2 * massGradNormSq (E := h) (K := fun _ => k) ρ π
          (fun i => (V i).val) := by
  classical
  let highBase : ℕ := k + (D - 2) + 1
  have hOrder : highBase = k + D - 1 := by dsimp [highBase]; omega
  have hLift : ∀ i j α, ∃ Y : PlaneHk Set.univ highBase (G i j α),
      Y.val (valueIndex2 highBase) = S i j α t
        ((C i j α).compLpL 2 (volume.restrict Set.univ)
          ((V j).val (valueIndex2 (k + 1)))) ∧
      ∀ q m, (hm : m + 2 ≤ D) → ∃ Z : PlaneHk Set.univ (k + m) (G i j α),
        Z.val (valueIndex2 (k + m)) = S i j α t
          ((C i j α).compLpL 2 (volume.restrict Set.univ)
            ((derivativePlaneHk (K := k) (r := 1) (fun _ : Fin 1 => q) (V j)).val
              (valueIndex2 k))) ∧
        derivFactorialNormSq m ρ Z.val ≤ (c m / r i j α ^ m) ^ 2 *
          factorialNormSq ρ ((mapPlaneHk (C i j α)
            (derivativePlaneHk (K := k) (r := 1) (fun _ : Fin 1 => q) (V j))).val) ∧
        truncatePlaneHk (by omega : k + m ≤ k + (D - 2))
          (derivativePlaneHk (K := k + (D - 2)) (r := 1) (fun _ : Fin 1 => q) Y) = Z := by
    intro i j α
    simpa [highBase] using planeRegularizerLift ρ k D hD t₀ t₁ t ht_mem c
      (r i j α) (C i j α) (S i j α) (hS i j α) (V j)
  choose Ybase hYbase hLiftGrad using hLift
  let Y : ∀ i j (α : Γ i j), PlaneHk Set.univ (k + D - 1) (G i j α) :=
    fun i j α => castPlaneHk hOrder (Ybase i j α)
  let lowJet (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)) :
      PlaneHk Set.univ (k + ((d.1 - 2) + 1)) (G i j α) :=
    truncatePlaneHk (by have := Finset.mem_Icc.1 d.2; dsimp [highBase]; omega)
      (Ybase i j α)
  let term (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)) :=
    planeKernelFluxTerm (K := k) (m := d.1 - 2) (r := d.1 - 1)
      (by have := Finset.mem_Icc.1 d.2; omega) ρ hρ t₀ t₁
      (B i j α d) (hB_fin i j α d) t ht_mem (hB_smooth i j α d t ht_mem)
      (lowJet i j α d)
  let A : ∀ i, PlaneHk Set.univ k (PiLp 2 (fun _ : Fin 2 => h i)) :=
    fun i => ∑ j, ∑ α, ∑ d, term i j α d
  have hTermRoot :=
    planeKernelFluxTerm_root_le_of_lift t₀ t₁ ρ hρ k D B hB_smooth hB_fin
      C S c r hr hS t ht_mem V Ybase hLiftGrad
  have hTermAE :=
    planeKernelFluxTerm_base_ae_of_lift t₀ t₁ ρ hρ k D B hB_smooth hB_fin t ht_mem hOrder Ybase
  have hTermVal (i j : ι) (α : Γ i j) (d : ↥(Finset.Icc 2 D)) :
      (term i j α d).val (valueIndex2 k) =ᵐ[volume.restrict Set.univ]
        fun x => B i j α d t x (WithLp.toLp 2 fun word : DerivativeWord2 (d.1 - 1) =>
          (Y i j α).toFunction.jet
            ⟨⟨d.1 - 1, by have := Finset.mem_Icc.1 d.2; omega⟩, word⟩ x) := by
    exact (planeHk_toFunction_jet_ae (term i j α d) (valueIndex2 k)).symm.trans
      (hTermAE i j α d)
  have hInnerAE (i j : ι) (α : Γ i j) :
      (∑ d : ↥(Finset.Icc 2 D), (term i j α d).val (valueIndex2 k)) =ᵐ[
        volume.restrict Set.univ]
      fun x => ∑ d : ↥(Finset.Icc 2 D),
        B i j α d t x (WithLp.toLp 2 fun word : DerivativeWord2 (d.1 - 1) =>
          (Y i j α).toFunction.jet
            ⟨⟨d.1 - 1, by have := Finset.mem_Icc.1 d.2; omega⟩, word⟩ x) := by
    have hsum := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (↥(Finset.Icc 2 D)))
      (fun d => (term i j α d).val (valueIndex2 k))
    have hall : ∀ᵐ x ∂(volume.restrict Set.univ), ∀ d : ↥(Finset.Icc 2 D),
        (term i j α d).val (valueIndex2 k) x =
          B i j α d t x (WithLp.toLp 2 fun word : DerivativeWord2 (d.1 - 1) =>
            (Y i j α).toFunction.jet
              ⟨⟨d.1 - 1, by have := Finset.mem_Icc.1 d.2; omega⟩, word⟩ x) := by
      apply ae_all_iff.2
      intro d
      exact hTermVal i j α d
    filter_upwards [hsum, hall] with x hsumx hallx
    rw [hsumx]
    apply Finset.sum_congr rfl
    intro d hd
    exact hallx d
  have hMiddleAE (i j : ι) :
      (∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
          (term i j α d).val (valueIndex2 k)) =ᵐ[volume.restrict Set.univ]
        fun x => ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
          B i j α d t x (WithLp.toLp 2 fun word : DerivativeWord2 (d.1 - 1) =>
            (Y i j α).toFunction.jet
              ⟨⟨d.1 - 1, by have := Finset.mem_Icc.1 d.2; omega⟩, word⟩ x) := by
    have hsum := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Γ i j))
      (fun α => ∑ d : ↥(Finset.Icc 2 D), (term i j α d).val (valueIndex2 k))
    have hall : ∀ᵐ x ∂(volume.restrict Set.univ), ∀ α : Γ i j,
        (∑ d : ↥(Finset.Icc 2 D), (term i j α d).val (valueIndex2 k)) x =
          ∑ d : ↥(Finset.Icc 2 D),
            B i j α d t x (WithLp.toLp 2 fun word : DerivativeWord2 (d.1 - 1) =>
              (Y i j α).toFunction.jet
                ⟨⟨d.1 - 1, by have := Finset.mem_Icc.1 d.2; omega⟩, word⟩ x) := by
      apply ae_all_iff.2
      intro α
      exact hInnerAE i j α
    filter_upwards [hsum, hall] with x hsumx hallx
    rw [hsumx]
    apply Finset.sum_congr rfl
    intro α hα
    exact hallx α
  have hOuterAE (i : ι) :
      (∑ j : ι, ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
          (term i j α d).val (valueIndex2 k)) =ᵐ[volume.restrict Set.univ]
        fun x => ∑ j : ι, ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
          B i j α d t x (WithLp.toLp 2 fun word : DerivativeWord2 (d.1 - 1) =>
            (Y i j α).toFunction.jet
              ⟨⟨d.1 - 1, by have := Finset.mem_Icc.1 d.2; omega⟩, word⟩ x) := by
    have hsum := Lp.coeFn_fun_finsetSum (Finset.univ : Finset ι)
      (fun j => ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
        (term i j α d).val (valueIndex2 k))
    have hall : ∀ᵐ x ∂(volume.restrict Set.univ), ∀ j : ι,
        (∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
          (term i j α d).val (valueIndex2 k)) x =
          ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
            B i j α d t x (WithLp.toLp 2 fun word : DerivativeWord2 (d.1 - 1) =>
              (Y i j α).toFunction.jet
                ⟨⟨d.1 - 1, by have := Finset.mem_Icc.1 d.2; omega⟩, word⟩ x) := by
      apply ae_all_iff.2
      intro j
      exact hMiddleAE i j
    filter_upwards [hsum, hall] with x hsumx hallx
    rw [hsumx]
    apply Finset.sum_congr rfl
    intro j hj
    exact hallx j
  have hAfull (i : ι) : (A i).val =
      ∑ j : ι, ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D), (term i j α d).val := by
    change (planeHkGraph (E := PiLp 2 (fun _ : Fin 2 => h i)) Set.univ k).toSubmodule.subtype
      (∑ j : ι, ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D), term i j α d) = _
    simp only [map_sum]
    rfl
  refine ⟨Y, A, ?_, ?_, ?_⟩
  · intro i j α
    have hcomp : (C i j α).compLpL 2 (volume.restrict Set.univ)
          ((V j).val (valueIndex2 (k + 1))) =
        (C i j α).compLp ((V j).val (valueIndex2 (k + 1))) := by
      apply Lp.ext
      filter_upwards [ContinuousLinearMap.coeFn_compLpL (C i j α)
          ((V j).val (valueIndex2 (k + 1))),
        ContinuousLinearMap.coeFn_compLp (C i j α)
          ((V j).val (valueIndex2 (k + 1)))] with x hx hy
      exact hx.trans hy.symm
    simpa [Y, castPlaneHk_valueIndex] using
      (hYbase i j α).trans (congrArg (S i j α t) hcomp)
  · intro i
    have hAVal : (A i).val (valueIndex2 k) =
        ∑ j : ι, ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
          (term i j α d).val (valueIndex2 k) := by
      change (∑ j : ι, ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
        term i j α d).val (valueIndex2 k) = _
      calc
        _ = ∑ j : ι, (∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
              term i j α d).val (valueIndex2 k) :=
          planeHk_sum_value (f := fun j => ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
            term i j α d) (valueIndex2 k)
        _ = ∑ j : ι, ∑ α : Γ i j, (∑ d : ↥(Finset.Icc 2 D),
              term i j α d).val (valueIndex2 k) := by
          apply Finset.sum_congr rfl
          intro j _
          exact planeHk_sum_value
            (f := fun α => ∑ d : ↥(Finset.Icc 2 D), term i j α d) (valueIndex2 k)
        _ = ∑ j : ι, ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
              (term i j α d).val (valueIndex2 k) := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro α _
          exact planeHk_sum_value
            (f := fun d => term i j α d) (valueIndex2 k)
    have hvalAE := Lp.ext_iff.mp hAVal
    have hrep := planeHk_toFunction_jet_ae (A i) (valueIndex2 k)
    filter_upwards [hrep, hvalAE, hOuterAE i] with x hrep hval hall
    calc
      (A i).toFunction.jet (valueIndex2 k) x = (A i).val (valueIndex2 k) x := hrep
      _ = (∑ j : ι, ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
          (term i j α d).val (valueIndex2 k)) x := hval
      _ = ∑ j : ι, ∑ α : Γ i j, ∑ d : ↥(Finset.Icc 2 D),
          B i j α d t x (WithLp.toLp 2 fun word : DerivativeWord2 (d.1 - 1) =>
            (Y i j α).toFunction.jet
              ⟨⟨d.1 - 1, by have := Finset.mem_Icc.1 d.2; omega⟩, word⟩ x) := hall
  · exact AVRegularity.KernelEnergy.kernel_flux_mass_schur ρ ν θ hν k D t₀ t₁ π hπ B C c r hr
      (fun i j α m hm => (hS i j α).2.2.1 m hm)
      (fun i => (A i).val) (fun j => (V j).val)
      (fun i j α d => (term i j α d).val)
      (fun i => hAfull i) hTermRoot hschur

end AVRegularity.Providers
end
end
