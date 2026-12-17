/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.NativeSource
public import LeanPool.OrdinaryChowla.Direct.Transfer
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.CyclicNiltestDetection

/-! # Cyclic and interval detectors for a frozen source -/

@[expose] public section

/-! ## Inverse witnesses with a finite number of frozen observables -/

section

open OAI.Erdos3 Real

namespace Chowla.Direct

attribute [local instance] Roster.fin

variable {s : ℕ} {p q : ℝ}

/-- Uniform approximation on all integers, before the input or its
length has been chosen. The complexity stays independent of the mesh. -/
theorem Roster.exists_frozen (B : Roster s q) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ S : B.Selection,
      ∀ u, B.Realizes u → ∃ w ∈ (B.source S).tests, ∀ n, ‖u n - w n‖ ≤ ε :=
  ModelFamily.exists_selection B.families hε hε1

/-- A single list and a single set of observables suffice for all
positive interval lengths. The factor of two is paid only once. -/
theorem Roster.exists_frozen_inverse (B : Roster s q) (hp : 0 ≤ p)
    (hB : ∀ u, NativeWord s p u → B.Realizes u) (δ : ℝ)
    (hinv : ∀ M : ℕ, 0 < M → Sieve.InverseOn (s + 1) M δ (exp (-p)) (NativeWord s p)) :
    ∃ A : Wave.Source, NativeSource s q A ∧
      ∀ M : ℕ, 0 < M → Sieve.InverseOn (s + 1) M δ (exp (-p) / 2) (fun u => u ∈ A.tests) := by
  have he : exp (-p) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hp)
  obtain ⟨S, hS⟩ := ModelFamily.exists_selection B.families
    (show 0 < exp (-p) / 2 by positivity) (by linarith)
  refine ⟨B.source S, ⟨B, S, rfl⟩, fun M hM => ?_⟩
  rw [show exp (-p) / 2 = exp (-p) - exp (-p) / 2 by ring]
  apply hS.inverseOn (s + 1) M hM
  intro f hf hG
  obtain ⟨u, hu, hc⟩ := hinv M hM f hf hG
  exact ⟨u, hB u hu, hc⟩

theorem NativeSource.bounds_of_cycle {A : Wave.Source}
    (hA : NativeSource s q A) (hs : 1 ≤ s) (hq : 0 ≤ q) {c : ℕ}
    (hcycle : ∀ r : ℝ, 0 ≤ r → ∀ u, NativeWord s r u → CyclicWitness s c r u) :
    SourceBounds s A := by
  obtain ⟨B, S, rfl⟩ := hA
  refine ModelFamily.source_bounds (c := c) (T := B.families) hs S
    (fun _ a => Geometry.word_codes a) q ?_
  intro r hr i a x
  exact hcycle r (hq.trans hr) _ ((Geometry.native_word a x).mono hr)

end Chowla.Direct

end

/-! ## Assembling a single fixed source from the native inputs

The direct estimate and the inverse need only agree on the degree.
Their complexity exponents, as well as the cost of passing to a finite
list of models, can be chosen independently.
-/

section

open OAI.Erdos3 Real
open scoped TensorProduct

namespace Chowla.Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- The cyclic detector uses a single input indexed by Fin 1. The
inverse uses Unit. The relabeling incurs no loss. -/
theorem NativeWord.fin {s : ℕ} {p : ℝ} {u : ℤ → ℂ} (hu : NativeWord s p u) :
    ∃ d, ∃ D : Geometry s d, ∃ T : D.model.Niltest (fun _ : Fin 1 => 1),
      T.ComplexityLE p ∧ (fun n : ℤ => T.eval (fun _ => n)) = u := by
  obtain ⟨d, D, T, hT, _, rfl⟩ := hu
  let f := fun _ : Unit => (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ)
  have hf (i) : f i ∈ weightedSupportLE (fun _ : Fin 1 => 1) 1 :=
    weightedSupportLE_X (fun _ : Fin 1 => 1) 0
  let F := D.model.filtration.realification
  let S : D.model.Niltest (fun _ : Fin 1 => 1) :=
    {T with orbit := F.polynomialOrbitSubstitute f hf T.orbit}
  refine ⟨d, D, S, hT, funext fun n => ?_⟩
  exact congrArg (fun z : F.Group => T.observable (QuotientGroup.mk z))
    (F.polynomialOrbitSubstitute_eval f hf T.orbit (fun _ => n) (fun _ => n)
      (fun _ => MvPolynomial.aeval_X _ _))

theorem source_of_native (s : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hδ : 0 < δ)
    (hinverse : ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p → ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s + 1) M (exp (-p)) (exp (-((p + C) ^ C)))
        (NativeWord s ((p + C) ^ C)))
    (hfinite : ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∃ B : Roster s ((p + C) ^ C),
      ∀ u, NativeWord s p u → B.Realizes u)
    (hdirect : ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p → ∀ u, NativeWord s p u →
      CyclicWitness s c p u) :
    ∃ (A : Wave.Source) (κ : ℝ), 0 < κ ∧
      (∀ M : ℕ, 0 < M → Sieve.InverseOn (s + 1) M δ κ (fun u => u ∈ A.tests)) ∧
      SourceBounds s A ∧ ∃ q : ℝ, 0 ≤ q ∧ NativeSource s q A := by
  obtain ⟨C, _, hinv⟩ := hinverse
  obtain ⟨D, _, hroster⟩ := hfinite
  obtain ⟨c, _, hcycle⟩ := hdirect
  let p := max 2 (-log δ)
  have hp : 2 ≤ p := le_max_left _ _
  have hp0 : 0 ≤ p := by linarith
  have hδ' : exp (-p) ≤ δ := by
    rw [← exp_log hδ, exp_le_exp]
    linarith [show -log δ ≤ p from le_max_right _ _]
  let r := (p + C) ^ C
  have hr : 0 ≤ r := by unfold r; positivity
  have hi (M : ℕ) (hM : 0 < M) :
      Sieve.InverseOn (s + 1) M δ (exp (-r)) (NativeWord s r) :=
    fun f hf hG => hinv p hp M hM f hf (hδ'.trans_lt hG)
  obtain ⟨B, hB⟩ := hroster r hr
  obtain ⟨A, hA, hI⟩ := B.exists_frozen_inverse hr hB δ hi
  have hq : 0 ≤ (r + D) ^ D := by positivity
  exact ⟨A, exp (-r) / 2, by positivity, hI, hA.bounds_of_cycle hs hq hcycle, _, hq, hA⟩

end Chowla.Direct

end

/-! ## Direct estimate for a nilsequence on a subinterval

This is the interval-cut direct estimate of Appendix A.8 for the
rational filtered nilmanifolds in the Progressions library. It uses the
library's cyclic niltest detector, with the cut removed by the preceding
transfer theorem. The estimate is uniform in the dimension, the
polynomial orbit, and the location of the cut.
-/

section

open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

/-- A correlation of size at least exp(−p) with an interval-cut niltest
of degree s and log-complexity at most p gives a quantitative lower
bound for the normalized Gowers norm of order s + 1. -/
theorem exists_cut_niltest_detection.{u} (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      0 ≤ p → ∀ w : Fin 1 → ℕ, (∀ i, 0 < w i) →
      ∀ T : D.Niltest w, T.ComplexityLE p →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ v : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => T.eval (fun _ => x) * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖ →
      Real.exp (-((p + C) ^ C)) ≤
        finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v := by
  obtain ⟨c, _, hdet⟩ := exists_cyclicNiltestDetection.{u} s
  obtain ⟨C, hC, htransfer⟩ := exists_cut_transfer s hs c
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D p hp w hw T hT
  apply htransfer p hp (fun x => T.eval (fun _ => x))
  exact hdet D (p + 8) (by linarith) w hw T (hT.mono (by linarith))

end Chowla.Direct

end

open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- Uniform cyclic detection for every native word of the given degree. -/
theorem exists_cyclic_native (s : ℕ) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p → ∀ u, NativeWord s p u → CyclicWitness s c p u := by
  obtain ⟨c, hc, hdet⟩ := exists_cyclicNiltestDetection.{0} s
  refine ⟨c, hc, ?_⟩
  intro p hp u hu
  obtain ⟨_, D, T, hT, rfl⟩ := hu.fin
  exact hdet D.model (p + 8) (by linarith) (fun _ => 1) (fun _ => by decide)
    T (hT.mono (by linarith))

theorem NativeSource.bounds {s : ℕ} {q : ℝ} {A : Wave.Source}
    (hA : NativeSource s q A) (hs : 1 ≤ s) (hq : 0 ≤ q) : SourceBounds s A := by
  obtain ⟨c, _, hcycle⟩ := exists_cyclic_native s
  exact hA.bounds_of_cycle hs hq hcycle

end Chowla.Direct
