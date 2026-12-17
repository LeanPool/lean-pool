/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Horizontal.Residue
public import LeanPool.OrdinaryChowla.Horizontal.Budget

/-! # Freezing and descending a single time cell and residue -/

@[expose] public noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct
namespace Chowla.Horizontal
open PrimeTwist.Spectrum Real

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
  {s d e u h k m A a : ℕ} {χ : L →ₗ[ℚ] ℚ} {U : L}
  {D : RationalFilteredNilmanifold L s d} {p q : ℝ}
  {hc : Subdirect.Horizontal χ}

/-- All image and complexity hypotheses hold on the same quotient
for the entire family of orbits. -/
structure Common (D : RationalFilteredNilmanifold L s d) (p : ℝ)
    (hc : Subdirect.Horizontal χ)
    (E : RationalFilteredNilmanifold (kernel hc) s e) : Prop where
  dim : e < d
  lattice : E.lattice ≤ D.lattice.comap (NilpotentLieBCHGroup.map
    (hnil := E.filtration.lowerCentralSeries_eq_bot) (kernel hc).incl)
  geometry : E.GeometryComplexityLE (kernelCost p)
  height : ∀ i j, rationalLogHeight (D.basis.repr (E.basis i : L) j) ≤ 4 * (p + 1) + 1

variable {E : RationalFilteredNilmanifold (kernel hc) s e}

theorem Common.comap (h : Common D p hc E) (r : ℕ) :
    (slowModel E r).lattice ≤ D.lattice.comap (mapOfSteps
      (hL := (slowModel E r).filtration.lowerCentralSeries_eq_bot) (kernel hc).incl) := by
  intro x hx
  exact h.lattice (slowModel_lattice E r hx)

theorem period_bound (hD : D.GeometryComplexityLE p)
    (hk : (k : ℝ) ≤ exp (p + 1)) (hm : (m : ℝ) ≤ exp p) :
    ((D.grid * k * m : ℕ) : ℝ) ≤ exp (3 * (p + 1)) := by
  push_cast
  apply (mul_le_mul (mul_le_mul hD.2.1 hk (Nat.cast_nonneg _) (exp_pos _).le)
    hm (Nat.cast_nonneg _) (by positivity)).trans
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] (kernel hc))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (kernel hc))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (kernel hc))] [T2Space (ℝ ⊗[ℚ] (kernel hc))]

theorem component (hE : Common D p hc E) (hp : 0 ≤ p) (hq : cost a (s + A) p ≤ q)
    (hL : PullBound D p a) (T : D.Niltest wt) (hT : T.ComplexityLE p)
    (hU : χ U = 1) (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    (hg : (fun i => D.basis.repr U i) ∈ denominatorGrid k) (hk : 0 < k)
    (hm : 0 < m) (hM : ((D.grid * k * m : ℕ) : ℝ) ≤ exp (3 * (p + 1)))
    (R : ℕ → ℤ) {P : Polynomial ℝ} (hP : P.natDegree ≤ s + A)
    (he : ∀ n : ℕ, P.eval (n : ℝ) =
      Subdirect.realForm χ (atN T.orbit n).coord - rightEval A R n / m)
    (hv : ∀ n ∈ Ico u (u + h), |P.eval (n : ℝ)| ≤ exp p)
    (i : ℕ × ℕ) :
    ∃ S : (slowModel E (s * (s + A + 1))).Niltest wt,
      S.ComplexityLE q ∧ S.normBound = T.normBound ∧
      ∀ n ∈ Ico u (u + h), bucket u h (parts (s + A) p) n = i.1 →
        n%(D.grid * k * m) = i.2 → ‖T.eval (fun _ => n) - S.eval (fun _ => n)‖ ≤ err p := by
  obtain ⟨c, hc', hfreeze⟩ := freeze hP (exp_pos p).le hv (exp_pos _) (parts_bound (s + A) p) i.1
  obtain ⟨b, hb, v, hv'⟩ := class_orbit hc E hU hg hk T.orbit R hm he i.2
  let r := s * (s + A + 1)
  let g := line D.filtration U (c + b)
  have hb' : |b| ≤ exp (3 * (p + 1)) := hb.trans hM
  obtain ⟨S, hS, hn, he'⟩ := pull_test (kernel hc).incl hp (hE.comap r)
    (slowModel_geometry E r hE.geometry) hE.dim.le hE.height hL T hT g
    (shift_bound hp hu hc' hb') v
  refine ⟨S, hS.mono (cost_lower hp hq).1, hn, fun n hmem hi hres => ?_⟩
  let z := inclusion D.filtration hc (slowModel E r).filtration (atN v n)
  rw [he']
  change ‖T.observable (QuotientGroup.mk (atN T.orbit n)) -
    T.observable (QuotientGroup.mk (g * z))‖ ≤ _
  rw [hv' n hres]
  refine (line_observable hp hT hu (P.eval (n : ℝ) + b) (c + b) z).trans ?_
  rw [add_sub_add_right_eq_sub, ← err_eq]
  exact mul_le_mul_of_nonneg_left (hfreeze n hmem hi) (exp_pos _).le

end Chowla.Horizontal
