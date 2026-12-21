/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepToRbm.Colouring
public import Mathlib.Probability.ProductMeasure
import LeanPool.KPZDirectedLandscape.TASEP.Semigroup.Semigroup
import LeanPool.KPZDirectedLandscape.TASEP.Law.Mass
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.InfinitePi

/-!
# TASEP over independent blocks of attempts (packet PK4d, step T1)

`attemptBlockLaw N h` is the law of an i.i.d. sequence of words of attempts, one for each time
step of length `h`. The host's TASEP law at time `k h` is the law of the configuration after `k`
blocks (`law_eq_map_blockConfig`), and the attempt counts of all particles in all blocks are
independent Poisson(`h`) variables (`iIndepFun_blockCount`): TASEP is driven by independent
Poisson clocks, one per particle, read on the grid `h ℕ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory KPZDirectedLandscape
open scoped NNReal ENNReal BigOperators

namespace KPZIdentification.RBM.TasepToRbm

variable {N : ℕ} [Nonempty (Fin N)]

/-- The law of i.i.d. words of attempts over consecutive time steps of length `h`. -/
noncomputable def attemptBlockLaw (N : ℕ) [Nonempty (Fin N)] (h : ℝ≥0) :
    Measure (ℕ → List (Fin N)) :=
  Measure.infinitePi fun _ => attemptWordLaw N h

instance isProbabilityMeasure_attemptBlockLaw (h : ℝ≥0) :
    IsProbabilityMeasure (attemptBlockLaw N h) := by
  unfold attemptBlockLaw
  infer_instance

omit [Nonempty (Fin N)] in
private theorem blockConfig_congr (y : TASEP.Config N) {ω ω' : ℕ → List (Fin N)} {k : ℕ}
    (h : ∀ i < k, ω i = ω' i) : blockConfig y ω k = blockConfig y ω' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [blockConfig, blockConfig, h k k.lt_succ_self, ih fun i hi => h i (by omega)]

omit [Nonempty (Fin N)] in
theorem measurable_blockConfig (y : TASEP.Config N) (k : ℕ) :
    Measurable fun ω : ℕ → List (Fin N) => blockConfig y ω k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (Measurable.of_discrete (f := fun p : List (Fin N) × TASEP.Config N =>
      p.1.foldl TASEP.attempt p.2)).comp ((measurable_pi_apply k).prodMk ih)

private theorem indepFun_blockConfig (h : ℝ≥0) (y : TASEP.Config N) (k : ℕ) :
    IndepFun (fun ω : ℕ → List (Fin N) => blockConfig y ω k) (fun ω => ω k)
      (attemptBlockLaw N h) := by
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → List (Fin N)) => ω i) (attemptBlockLaw N h) :=
    iIndepFun_infinitePi (X := fun _ L => L) fun _ => measurable_id
  have h1 := hind.indepFun_finset (Finset.range k) {k} (by simp) fun i => measurable_pi_apply i
  let g : (Finset.range k → List (Fin N)) → TASEP.Config N := fun a =>
    blockConfig y (fun i => if hi : i ∈ Finset.range k then a ⟨i, hi⟩ else []) k
  have h2 := h1.comp (φ := g) (ψ := fun a => a ⟨k, Finset.mem_singleton_self k⟩)
    Measurable.of_discrete Measurable.of_discrete
  convert! h2 using 1
  funext ω
  exact blockConfig_congr y fun i hi => by simp [hi]

/-- **TASEP from blocks of attempts**: the host's law at time `k h` is the law of the
configuration after `k` independent blocks of duration `h`. -/
theorem law_eq_map_blockConfig (h : ℝ≥0) (y : TASEP.Config N) (k : ℕ) :
    TASEP.law (k * h) y = (attemptBlockLaw N h).map fun ω => blockConfig y ω k := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, TASEP.law_zero]
    simp only [blockConfig]
    rw [Measure.map_const, measure_univ, one_smul]
  | succ k ih =>
    have hm := measurable_blockConfig y k
    have hk : Measurable fun ω : ℕ → List (Fin N) => ω k := measurable_pi_apply k
    rw [Nat.cast_succ, add_mul, one_mul, ← TASEP.law_add, ih]
    have hlaw : (attemptBlockLaw N h).map (fun ω => (blockConfig y ω k, ω k)) =
        ((attemptBlockLaw N h).map fun ω => blockConfig y ω k).prod (attemptWordLaw N h) := by
      rw [(indepFun_blockConfig h y k).map_prod_eq_prod_map_map hm.aemeasurable hk.aemeasurable]
      congr 1
      exact Measure.infinitePi_map_eval _ k
    have hF : Measurable fun p : TASEP.Config N × List (Fin N) => p.2.foldl TASEP.attempt p.1 :=
      Measurable.of_discrete
    have hstep : (fun ω : ℕ → List (Fin N) => blockConfig y ω (k + 1)) =
        (fun p : TASEP.Config N × List (Fin N) => p.2.foldl TASEP.attempt p.1) ∘
          fun ω => (blockConfig y ω k, ω k) := rfl
    rw [hstep, ← Measure.map_map hF (hm.prodMk hk), hlaw]
    ext s hs
    rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs),
      Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [law_eq_map_attemptWordLaw, Measure.map_apply Measurable.of_discrete hs]
    rfl

/-- **Independent clocks**: the attempt counts over all particles and all blocks are
independent. -/
theorem iIndepFun_blockCount (h : ℝ≥0) :
    iIndepFun (fun (p : ℕ × Fin N) (ω : ℕ → List (Fin N)) => attemptCount p.2 (ω p.1))
      (attemptBlockLaw N h) := by
  suffices H : iIndepFun (fun (p : ℕ × Fin N) (ω : ℕ → List (Fin N)) =>
      (attemptCount p.2 (ω p.1) : ℝ)) (attemptBlockLaw N h) by
    have h1 := H.comp (fun _ => Nat.floor) fun _ => Nat.measurable_floor
    convert! h1 using 2
    funext ω
    simp
  refine iIndepFun_uncurry' (X := fun (b : ℕ) (n : Fin N) (ω : ℕ → List (Fin N)) =>
    (attemptCount n (ω b) : ℝ)) (fun b n => ?_) ?_ fun b => ?_
  · exact (Measurable.of_discrete (f := fun L : List (Fin N) => (attemptCount n L : ℝ))).comp
      (measurable_pi_apply b)
  · exact iIndepFun_infinitePi
      (X := fun _ (L : List (Fin N)) (n : Fin N) => (attemptCount n L : ℝ))
      fun _ => Measurable.of_discrete
  · have h1 := iIndepFun_attemptCount (N := N) h
    have h2 : (attemptBlockLaw N h).map (fun ω => ω b) = attemptWordLaw N h :=
      Measure.infinitePi_map_eval _ b
    have hb : Measurable fun ω : ℕ → List (Fin N) => ω b := measurable_pi_apply b
    have hc (n : Fin N) : Measurable fun L : List (Fin N) => (attemptCount n L : ℝ) :=
      Measurable.of_discrete
    rw [iIndepFun_iff_map_fun_eq_pi_map fun n => (hc n).aemeasurable, ← h2,
      Measure.map_map Measurable.of_discrete hb] at h1
    refine (iIndepFun_iff_map_fun_eq_pi_map fun n => ((hc n).comp hb).aemeasurable).mpr ?_
    refine h1.trans ?_
    congr 1
    funext n
    rw [Measure.map_map (hc n) hb]

/-- Every attempt count is Poisson(`h`). -/
theorem hasLaw_blockCount (h : ℝ≥0) (b : ℕ) (n : Fin N) :
    HasLaw (fun ω : ℕ → List (Fin N) => attemptCount n (ω b)) (poissonMeasure h)
      (attemptBlockLaw N h) :=
  (hasLaw_attemptCount h n).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ => attemptWordLaw N h) b).hasLaw

end KPZIdentification.RBM.TasepToRbm

end
