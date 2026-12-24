/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.BilinearProduct
public import LeanPool.LiYau.Form.EnergyStructure

/-! # Exact Leibniz rule for bounded local elements without continuity -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable {f g χ : X → ℝ} {M Δ : ℝ} {U : Set X}

variable {v : X → ℝ}

theorem bilinear_remainder (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g)
    (hv : D.LocalDomain univ v) (bg : ∃ M, ∀ x, |g x| ≤ M) (bv : ∃ M, ∀ x, |v x| ≤ M)
    (a b : ℝ) :
    ∀ᵐ x ∂μ, |h.localBilin d f (fun y => g y * v y) x -
      (b * h.localBilin d f g x + a * h.localBilin d f v x)| ≤
      Real.sqrt (h.localGamma d f x) * (|g x + -a| * Real.sqrt (h.localGamma d v x) +
        |v x + -b| * Real.sqrt (h.localGamma d g x)) := by
  have sg : D.LocalDomain univ (fun y => g y + -a) := by
    simpa using hg.linear (h.local_const univ (-a)) 1 1
  have sv : D.LocalDomain univ (fun y => v y + -b) := by
    simpa using hv.linear (h.local_const univ (-b)) 1 1
  have p := h.local_product hg hv bg bv
  obtain ⟨M,j⟩ := bg
  obtain ⟨N,k⟩ := bv
  obtain ⟨_,q⟩ := h.localGamma_product d sg sv
    ⟨M+|-a|,fun x => (abs_add_le _ _).trans (add_le_add (j x) le_rfl)⟩
    ⟨N+|-b|,fun x => (abs_add_le _ _).trans (add_le_add (k x) le_rfl)⟩
  let w := fun y => 1 * (g y * v y) + (-1) * (b*g y+a*v y)
  have e : (fun y => (g y + -a)*(v y + -b)) = fun y => w y + a*b := by
    ext y
    unfold w
    ring
  rw [e,h.localGamma_add_const,h.localGamma_add_const,h.localGamma_add_const] at q
  filter_upwards [h.localBilin_cs d f w,q,h.localBilin_linear d hf p (hg.linear hv b a) 1 (-1),
    h.localBilin_linear d hf hg hv b a] with x hx he hi hj
  change h.localBilin d f w x = _ at hi
  rw [hi,hj,one_mul,neg_one_mul,← sub_eq_add_neg] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))

theorem bounded_leibniz (hf : D.LocalDomain univ f) (hg : D.LocalDomain univ g)
    (hv : D.LocalDomain univ v) (bg : ∃ M, ∀ x, |g x| ≤ M) (bv : ∃ M, ∀ x, |v x| ≤ M) :
    ∀ᵐ x ∂μ, h.localBilin d f (fun y => g y * v y) x =
      g x * h.localBilin d f v x + v x * h.localBilin d f g x := by
  let s := TopologicalSpace.denseSeq (ℝ × ℝ)
  filter_upwards [ae_all_iff.mpr (fun n =>
    h.bilinear_remainder d hf hg hv bg bv (s n).1 (s n).2)] with x hx
  let W := {r : ℝ × ℝ | |h.localBilin d f (fun y => g y * v y) x -
      (r.2 * h.localBilin d f g x + r.1 * h.localBilin d f v x)| ≤
      Real.sqrt (h.localGamma d f x) * (|g x + -r.1| * Real.sqrt (h.localGamma d v x) +
        |v x + -r.2| * Real.sqrt (h.localGamma d g x))}
  have j : IsClosed W := isClosed_le (by fun_prop) (by fun_prop)
  have q : (g x,v x) ∈ W := closure_minimal (show range s ⊆ W by
    rintro _ ⟨n,rfl⟩; exact hx n) j (TopologicalSpace.denseRange_denseSeq _ _)
  simpa [W,sub_eq_zero,add_comm] using q

end
end LiYau.FormData.IsDirichlet
