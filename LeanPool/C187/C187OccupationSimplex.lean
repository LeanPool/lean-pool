/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianProduct
public import LeanPool.C187.C187TimeSimplex

/-!
# Physical Brownian occupation moments on the time simplex

Tonelli turns the power of the time integral into a time-cube integral
of the path product. Symmetry then gives the factorial times the strictly
ordered integral of expected path products.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace C187.PassB

private theorem lintegral_pi_repeated_product (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) (n : ℕ) :
    (∫⁻ z : Fin n → ℝ, ∏ j, g (z j) ∂Measure.pi (fun _ : Fin n => μ)) =
      (∫⁻ t, g t ∂μ) ^ n := by
  induction n with
  | zero =>
    have h : (fun z : Fin 0 → ℝ => ∏ j, g (z j)) = fun _ => 1 := by
      funext z
      simp
    rw [h, lintegral_const, Measure.pi_empty_univ, mul_one, pow_zero]
  | succ n ih =>
    let ν : Measure (Fin n → ℝ) := Measure.pi fun _ => μ
    let U : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ => μ
    let G (z : Fin n → ℝ) := ∏ j, g (z j)
    have hG : Measurable G := Finset.measurable_prod _ (fun j _ => hg.comp (measurable_pi_apply j))
    have hs : HasLaw (fun z : Fin (n + 1) → ℝ => (z 0, Fin.tail z)) (μ.prod ν) U :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).hasLaw
    calc
      _ = ∫⁻ z, g z.1 * G z.2 ∂μ.prod ν := by
        have hmeas : Measurable (fun z : ℝ × (Fin n → ℝ) => g z.1 * G z.2) :=
          (hg.comp measurable_fst).mul (hG.comp measurable_snd)
        rw [← hs.lintegral_comp hmeas.aemeasurable]
        exact lintegral_congr fun z => Fin.prod_univ_succ (fun j => g (z j))
      _ = (∫⁻ t, g t ∂μ) * ∫⁻ z, G z ∂ν := lintegral_prod_mul hg.aemeasurable hG.aemeasurable
      _ = _ := by rw [show (∫⁻ z, G z ∂ν) = _ from ih, pow_succ']

/-- The ENNReal moment of the actual configuration occupation is n! times
the ordered-time integral of expected path products. -/
theorem lintegral_configBrownianOccupation_pow_eq_factorial_simplex {L : ℕ}
    (a : KatoConfiguration L) (T : ℝ) (n : ℕ)
    (V : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V) :
    (∫⁻ ω, (∫⁻ t in Icc 0 T, V (configBrownian a t.toNNReal ω)) ^ n
      ∂configBrownianMeasure L) =
      (n.factorial : ℝ≥0∞) *
        (∫⁻ time in strictTimeSimplex n,
          (∫⁻ ω, ∏ j, V (configBrownian a (time j).toNNReal ω) ∂configBrownianMeasure L)
            ∂Measure.pi (fun _ : Fin n => volume.restrict (Icc 0 T))) := by
  let Ω := BrownianConfigurationPaths L
  let P : Measure Ω := configBrownianMeasure L
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ => μ
  let G (ω : Ω) (t : ℝ) := V (configBrownian a t.toNNReal ω)
  let H (ω : Ω) (time : Fin n → ℝ) := ∏ j, G ω (time j)
  let F (time : Fin n → ℝ) := ∫⁻ ω, H ω time ∂P
  let pullTime (p : Ω × ℝ) : ℝ≥0 × Ω := (p.2.toNNReal, p.1)
  have hpullTime : Measurable pullTime := measurable_snd.real_toNNReal.prodMk measurable_fst
  have hPath : Measurable (Function.uncurry (configBrownian a) ∘ pullTime) :=
    (measurable_configBrownian a).comp hpullTime
  have hG : Measurable (Function.uncurry G) := hV.comp hPath
  have hH : Measurable (Function.uncurry H) := by
    change Measurable (fun p : Ω × (Fin n → ℝ) => ∏ j, G p.1 (p.2 j))
    apply Finset.measurable_prod
    intro j _
    let pullCoord (p : Ω × (Fin n → ℝ)) : Ω × ℝ := (p.1, p.2 j)
    have hpullCoord : Measurable pullCoord :=
      measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
    have hc : Measurable (Function.uncurry G ∘ pullCoord) := hG.comp hpullCoord
    exact hc
  have hF : Measurable F := hH.lintegral_prod_left
  have hsymm (σ : Equiv.Perm (Fin n)) (time : Fin n → ℝ) :
      F (time ∘ σ) = F time := by
    apply lintegral_congr
    intro ω
    exact Equiv.prod_comp σ (fun j => G ω (time j))
  calc
    _ = ∫⁻ ω, ∫⁻ time, H ω time ∂ν ∂P :=
      lintegral_congr fun ω =>
        (lintegral_pi_repeated_product μ (G ω) (hG.of_uncurry_left (x := ω)) n).symm
    _ = ∫⁻ time, F time ∂ν := lintegral_lintegral_swap hH.aemeasurable
    _ = _ := lintegral_Icc_timeCube_eq_factorial_simplex T F hF hsymm


/-- Symmetric time products retain any common measurable nonnegative sample weight. -/
theorem lintegral_occupation_pathWeight_pow_eq_factorial_simplex
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (T : ℝ) (n : ℕ) (G : Ω → ℝ → ℝ≥0∞) (hG : Measurable (Function.uncurry G))
    (W : Ω → ℝ≥0∞) (hW : Measurable W) :
    (∫⁻ ω, (∫⁻ t in Icc 0 T, G ω t) ^ n * W ω ∂P) =
      (n.factorial : ℝ≥0∞) *
        (∫⁻ time in strictTimeSimplex n, (∫⁻ ω, (∏ j : Fin n, G ω (time j)) * W ω ∂P)
          ∂Measure.pi (fun _ : Fin n => volume.restrict (Icc 0 T))) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ => μ
  let pathProd (ω : Ω) (time : Fin n → ℝ) := ∏ j, G ω (time j)
  let H (ω : Ω) (time : Fin n → ℝ) := pathProd ω time * W ω
  let J (time : Fin n → ℝ) := ∫⁻ ω, H ω time ∂P
  have hprod : Measurable (Function.uncurry pathProd) := by
    change Measurable (fun p : Ω × (Fin n → ℝ) => ∏ j, G p.1 (p.2 j))
    apply Finset.measurable_prod
    intro j _
    let pullCoord (p : Ω × (Fin n → ℝ)) : Ω × ℝ := (p.1, p.2 j)
    have hpullCoord : Measurable pullCoord :=
      measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
    exact hG.comp hpullCoord
  have hH : Measurable (Function.uncurry H) := hprod.mul (hW.comp measurable_fst)
  have hJ : Measurable J := hH.lintegral_prod_left
  have hsymm (σ : Equiv.Perm (Fin n)) (time : Fin n → ℝ) :
      J (time ∘ σ) = J time := by
    apply lintegral_congr
    intro ω
    exact congrArg (fun q : ℝ≥0∞ => q * W ω) (Equiv.prod_comp σ (fun j => G ω (time j)))
  calc
    _ = ∫⁻ ω, ∫⁻ time, H ω time ∂ν ∂P := by
      apply lintegral_congr
      intro ω
      have hω : Measurable (pathProd ω) := hprod.of_uncurry_left (x := ω)
      have hPower : (∫⁻ t, G ω t ∂μ) ^ n = ∫⁻ time, pathProd ω time ∂ν :=
        (lintegral_pi_repeated_product μ (G ω) (hG.of_uncurry_left (x := ω)) n).symm
      calc
        _ = (∫⁻ time, pathProd ω time ∂ν) * W ω :=
          congrArg (fun q : ℝ≥0∞ => q * W ω) hPower
        _ = _ := (lintegral_mul_const (μ := ν) (W ω) hω).symm
    _ = ∫⁻ time, J time ∂ν := lintegral_lintegral_swap hH.aemeasurable
    _ = _ := lintegral_Icc_timeCube_eq_factorial_simplex T J hJ hsymm

/-- The actual native Brownian position tested by a nonnegative spatial weight. -/
noncomputable def configBrownianWeightAt {L : ℕ} (a : KatoConfiguration L)
    (V : KatoConfiguration L → ℝ≥0∞) (ω : BrownianConfigurationPaths L) (t : ℝ) : ℝ≥0∞ :=
  V (configBrownian a t.toNNReal ω)

/-- Measurability in the path and observation time. -/
theorem measurable_configBrownianWeightAt {L : ℕ} (a : KatoConfiguration L)
    (V : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V) :
    Measurable (Function.uncurry (configBrownianWeightAt a V)) := by
  let pull (p : BrownianConfigurationPaths L × ℝ) :
      ℝ≥0 × BrownianConfigurationPaths L := (p.2.toNNReal, p.1)
  have hp : Measurable pull := measurable_snd.real_toNNReal.prodMk measurable_fst
  have hpath : Measurable (Function.uncurry (configBrownian a) ∘ pull) :=
    (measurable_configBrownian a).comp hp
  change Measurable (V ∘ (Function.uncurry (configBrownian a) ∘ pull))
  exact hV.comp hpath

/-- The factorial simplex identity retains the same terminal observable on every
permutation of the occupation times. -/
theorem lintegral_configBrownianOccupation_terminal_pow_eq_factorial_simplex {L : ℕ}
    (a : KatoConfiguration L) (T : ℝ) (n : ℕ)
    (V F : KatoConfiguration L → ℝ≥0∞) (hV : Measurable V) (hF : Measurable F) :
    (∫⁻ ω, (∫⁻ t in Icc 0 T, configBrownianWeightAt a V ω t) ^ n *
        configBrownianWeightAt a F ω T ∂configBrownianMeasure L) =
      (n.factorial : ℝ≥0∞) *
        (∫⁻ time in strictTimeSimplex n,
          (∫⁻ ω, (∏ j : Fin n, configBrownianWeightAt a V ω (time j)) *
            configBrownianWeightAt a F ω T ∂configBrownianMeasure L)
            ∂Measure.pi (fun _ : Fin n => volume.restrict (Icc 0 T))) :=
  lintegral_occupation_pathWeight_pow_eq_factorial_simplex (configBrownianMeasure L) T n
    (configBrownianWeightAt a V) (measurable_configBrownianWeightAt a V hV)
    (fun ω => configBrownianWeightAt a F ω T)
    ((measurable_configBrownianWeightAt a F hF).of_uncurry_right (y := T))

end C187.PassB
