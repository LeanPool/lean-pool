/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187OscillatorTrapLimit
public import LeanPool.C187.C187WeakGraphBilinear
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The common gradient graph and recovery of the genuine oscillator domain. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}

local notation "X" => Configuration N M
local notation "I" => (Fin (N + M) × Fin 2)
local notation "H" => OscillatorHilbertSpace N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "G₀" => oscillatorHilbertGraph N M 0 0
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "J₀" => oscillatorHilbertState N M 0 0

/-- The graph data with the trap component set to zero. -/
noncomputable def eraseTrapData (z : H) : H :=
  WithLp.toLp 2 (z.fst, WithLp.toLp 2 (z.snd.fst, 0))

theorem eraseTrapData_mem (z : G) : eraseTrapData z.val ∈ G₀ := by
  have hz := z.property
  change (z.val.fst, (z.val.snd.fst.ofLp, 0)) ∈ oscillatorGraph 0 0
  refine ⟨hz.1, ?_, hz.2.2⟩
  change (⇑(0 : ConfigurationL2 N M)) =ᵐ[volume]
    (fun x ↦ Real.sqrt (oscillatorWeight 0 0 x) * J z x)
  have hzero := Lp.coeFn_zero ℝ 2 (volume : Measure X)
  have he : (fun x : X => Real.sqrt (oscillatorWeight (N := N) (M := M) 0 0 x) * J z x) =
      (0 : X → ℝ) := by funext x; simp [oscillatorWeight]
  rw [he]
  exact hzero

/-- Erasing the trap multiplier preserves the state and every actual weak derivative. -/
noncomputable def oscillatorHilbertEraseTrap (N M : ℕ) (ωx ωy : ℝ) :
    oscillatorHilbertGraph N M ωx ωy →ₗ[ℝ] oscillatorHilbertGraph N M 0 0 :=
    { toFun := fun z ↦ ⟨eraseTrapData z.val, eraseTrapData_mem z⟩
      map_add' := fun x y ↦ by
        apply Subtype.ext
        change eraseTrapData (x.val + y.val) = eraseTrapData x.val + eraseTrapData y.val
        apply WithLp.ofLp_injective 2
        exact Prod.ext rfl (WithLp.ofLp_injective 2 (Prod.ext rfl (zero_add _).symm))
      map_smul' := fun c x ↦ by
        apply Subtype.ext
        change eraseTrapData (c • x.val) = c • eraseTrapData x.val
        apply WithLp.ofLp_injective 2
        exact Prod.ext rfl (WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero c).symm)) }

@[simp] theorem oscillatorHilbertEraseTrap_derivative (z : G) (i : I) :
    weakGraphDerivative i (oscillatorHilbertEraseTrap N M ωx ωy z) =
      weakGraphDerivative i z := rfl

@[simp] theorem oscillatorHilbertEraseTrap_trap (z : G) :
    ((oscillatorHilbertEraseTrap N M ωx ωy z).val.snd).snd = 0 := rfl

private theorem oscillatorHilbertData_injective :
    Function.Injective (oscillatorHilbertData N M) := by
  intro z y h
  exact congrArg (fun d : OscillatorGraphSpace N M ↦
    (WithLp.toLp 2 (d.1, WithLp.toLp 2 (WithLp.toLp 2 d.2.1, d.2.2)) : H)) h

/-- Uniform cutoff energy control restores a trapped graph point whose projection
is exactly the original zero-trap point, including each gradient component. -/
theorem exists_oscillatorHilbertEraseTrap_eq_of_bounded_trap_cutoffs
    (u : G₀) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hbound : ∀ n : ℕ, (∫⁻ x, ENNReal.ofReal (min (oscillatorWeight ωx ωy x) n *
      (J₀ u x) ^ 2)) ≤ K) :
    ∃ z : G, oscillatorHilbertEraseTrap N M ωx ωy z = u := by
  obtain ⟨d, hd, hstate⟩ := mem_oscillatorFormDomain_iff.mp
    (oscillatorFormDomain_of_bounded_trap_cutoffs u hK hbound)
  let z : G := ⟨WithLp.toLp 2 (d.1, WithLp.toLp 2 (WithLp.toLp 2 d.2.1, d.2.2)), hd⟩
  refine ⟨z, ?_⟩
  apply Subtype.ext
  apply oscillatorHilbertData_injective
  apply oscillatorGraph_fst_injective (oscillatorHilbertEraseTrap N M ωx ωy z).property u.property
  exact hstate

/-- Real quadratic cutoff bounds from the weak forms also restore the exact
trapped graph. The conversion uses the actual nonnegative integrals. -/
theorem exists_oscillatorHilbertEraseTrap_eq_of_bounded_trap_integrals
    (u : G₀) {K : ℝ}
    (hbound : ∀ n : ℕ, (∫ x, min (oscillatorWeight ωx ωy x) n * (J₀ u x) ^ 2) ≤ K) :
    ∃ z : G, oscillatorHilbertEraseTrap N M ωx ωy z = u := by
  apply exists_oscillatorHilbertEraseTrap_eq_of_bounded_trap_cutoffs u
    (K := ENNReal.ofReal K) ENNReal.ofReal_ne_top
  intro n
  let U := oscillatorWeight (N := N) (M := M) ωx ωy
  let f := J₀ u
  let F (x : X) := min (U x) n * (f x) ^ 2
  have hU : Measurable U := (continuous_oscillatorWeight ωx ωy).measurable
  have hfn : 0 ≤ᵐ[volume] F := ae_of_all _ fun x ↦ mul_nonneg
    (le_min (oscillatorWeight_nonneg ωx ωy x) (Nat.cast_nonneg n)) (sq_nonneg _)
  have hF : Integrable F := by
    refine ((Lp.memLp f).integrable_sq.const_mul (n : ℝ)).mono_nonneg
      (((hU.min measurable_const).aemeasurable.mul
        ((Lp.aestronglyMeasurable f).aemeasurable.pow_const 2)).aestronglyMeasurable) hfn ?_
    exact ae_of_all _ fun x ↦ mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  change (∫⁻ x, ENNReal.ofReal (F x)) ≤ ENNReal.ofReal K
  rw [← ofReal_integral_eq_lintegral_ofReal hF hfn]
  exact ENNReal.ofReal_le_ofReal (hbound n)

private theorem tendsto_clip_weight_mul {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {U p : Y → ℝ} (hU : Measurable U) (hU₀ : ∀ y, 0 ≤ U y)
    (hp : AEStronglyMeasurable p μ) (hI : Integrable (fun x => U x * p x) μ) :
    Tendsto (fun n : ℕ => ∫ x, min (U x) n * p x ∂μ) atTop
      (𝓝 (∫ x, U x * p x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => |U x * p x|)
  · intro n
    exact (hU.min measurable_const).aestronglyMeasurable.mul hp
  · exact hI.abs
  · intro n
    refine ae_of_all _ fun x => ?_
    have hmin : 0 ≤ min (U x) (n : ℝ) := le_min (hU₀ x) (Nat.cast_nonneg n)
    change |min (U x) (n : ℝ) * p x| ≤ |U x * p x|
    calc
      _ = min (U x) (n : ℝ) * |p x| := by rw [abs_mul, abs_of_nonneg hmin]
      _ ≤ U x * |p x| := mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      _ = _ := by rw [abs_mul, abs_of_nonneg (hU₀ x)]
  · refine ae_of_all _ fun x => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (U x)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    change U x * p x = min (U x) (n : ℝ) * p x
    rw [min_eq_left (hN.trans hnn)]

attribute [local irreducible] oscillatorWeight in
/-- The paired trap integrals converge on fixed states of the genuine oscillator graph. -/
theorem tendsto_paired_oscillatorTrap_cutoffs (z y : G) :
    Tendsto (fun n : ℕ ↦ ∫ x, min (oscillatorWeight ωx ωy x) n * J z x * J y x)
      atTop (𝓝 (∫ x, oscillatorWeight ωx ωy x * J z x * J y x)) := by
  let U := oscillatorWeight (N := N) (M := M) ωx ωy
  have hU : Measurable U := (continuous_oscillatorWeight ωx ωy).measurable
  have hU₀ (x : X) : 0 ≤ U x := oscillatorWeight_nonneg ωx ωy x
  have hz : J z ∈ oscillatorFormDomain ωx ωy :=
    mem_oscillatorFormDomain_iff.mpr ⟨oscillatorHilbertData N M z.val, z.property, rfl⟩
  have hy : J y ∈ oscillatorFormDomain ωx ωy :=
    mem_oscillatorFormDomain_iff.mpr ⟨oscillatorHilbertData N M y.val, y.property, rfl⟩
  have hI : Integrable (fun x ↦ U x * J z x * J y x) :=
    WeightFinite.integrable_mul hz.2.1 hy.2.1 hU.aemeasurable (Lp.memLp (J z)) (Lp.memLp (J y))
  change Tendsto (fun n : ℕ ↦ ∫ x, min (U x) n * J z x * J y x)
    atTop (𝓝 (∫ x, U x * J z x * J y x))
  let p (x : X) := J z x * J y x
  have hp : AEStronglyMeasurable p volume :=
    (Lp.aestronglyMeasurable (J z)).mul (Lp.aestronglyMeasurable (J y))
  have hIp : Integrable (fun x => U x * p x) := hI.congr (ae_of_all _ fun x =>
    mul_assoc (U x) (J z x) (J y x))
  have hlim := tendsto_clip_weight_mul hU hU₀ hp hIp
  simpa only [p, ← mul_assoc] using hlim

end C187.PassB
