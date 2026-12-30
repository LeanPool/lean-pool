/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113BoundaryInterpolation
public import Mathlib.Analysis.Complex.Basic

/-! Complex boundary coefficients and the real fixed-form correspondence. -/

@[expose] public section

namespace C113

noncomputable section

open Polynomial
open scoped Polynomial

private theorem ofReal_eval_map (p : ℝ[X]) (x : ℝ) :
    (p.map Complex.ofRealHom).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) :=
  Polynomial.eval_map_apply (p := p) Complex.ofRealHom x

private def degreeLTComplex {q : ℕ} (p : degreeLT ℝ q) : degreeLT ℂ q :=
  ⟨p.val.map Complex.ofRealHom, mem_degreeLT.mpr
    (degree_map_le.trans_lt (mem_degreeLT.mp p.property))⟩

/-- Complex solutions to the homogeneous thermal boundary equations with
a prescribed nonzero value at the selected mode. -/
theorem boundaryInterpolation_noMissing_complex {ι : Type*} [Fintype ι] {q : ℕ}
    (hq : 2 ≤ q) (hcard : Fintype.card ι + 1 ≤ 2 * q)
    (node : ι → ℝ) (hnode : Function.Injective node) (j : ι) :
    ∃ f g : ℂ[X], f ∈ degreeLT ℂ q ∧ g ∈ degreeLT ℂ q ∧
      (∀ i, (Real.exp (-(node i)) : ℂ) * f.eval (node i : ℂ) =
        g.eval (node i : ℂ)) ∧ f.eval (node j : ℂ) = 1 := by
  obtain ⟨f, g, hf, hg, hfg, hj⟩ :=
    boundaryInterpolation_noMissing hq hcard node hnode j
  refine ⟨_, _, (degreeLTComplex ⟨f, hf⟩).property, (degreeLTComplex ⟨g, hg⟩).property, ?_, ?_⟩
  · intro i
    change (Real.exp (-(node i)) : ℂ) * (f.map Complex.ofRealHom).eval (node i : ℂ) =
      (g.map Complex.ofRealHom).eval (node i : ℂ)
    simpa [ofReal_eval_map] using congrArg Complex.ofReal (hfg i)
  · change (f.map Complex.ofRealHom).eval (node j : ℂ) = 1
    simpa [ofReal_eval_map] using congrArg Complex.ofReal hj

/-- The complex-linear version of the thermal evaluation in (B.3). -/
def boundaryEvaluationComplex (p q : ℕ) (nodes : Finset ℝ) :
    (degreeLT ℂ p × degreeLT ℂ q) →ₗ[ℂ] (nodes → ℂ) :=
  LinearMap.pi fun x =>
    (Real.exp (-(x : ℝ)) : ℂ) •
      ((leval ((x : ℝ) : ℂ)).comp ((degreeLT ℂ p).subtype.comp
        (LinearMap.fst ℂ (degreeLT ℂ p) (degreeLT ℂ q)))) -
      (leval ((x : ℝ) : ℂ)).comp ((degreeLT ℂ q).subtype.comp
        (LinearMap.snd ℂ (degreeLT ℂ p) (degreeLT ℂ q)))

theorem boundaryEvaluationComplex_apply (p q : ℕ) (nodes : Finset ℝ)
    (fg : degreeLT ℂ p × degreeLT ℂ q) (x : nodes) :
    boundaryEvaluationComplex p q nodes fg x =
      (Real.exp (-(x : ℝ)) : ℂ) * fg.1.val.eval ((x : ℝ) : ℂ) -
        fg.2.val.eval ((x : ℝ) : ℂ) :=
  rfl

private theorem boundaryEvaluationComplex_ofReal (p q : ℕ) (nodes : Finset ℝ)
    (fg : degreeLT ℝ p × degreeLT ℝ q) (x : nodes) :
    boundaryEvaluationComplex p q nodes (degreeLTComplex fg.1, degreeLTComplex fg.2) x =
      (boundaryEvaluation p q nodes fg x : ℂ) := by
  change (Real.exp (-(x : ℝ)) : ℂ) * (fg.1.val.map Complex.ofRealHom).eval ((x : ℝ) : ℂ) -
    (fg.2.val.map Complex.ofRealHom).eval ((x : ℝ) : ℂ) =
      ((Real.exp (-(x : ℝ)) * fg.1.val.eval (x : ℝ) - fg.2.val.eval (x : ℝ) : ℝ) : ℂ)
  simp [ofReal_eval_map]

/-- The complex thermal boundary evaluation has full row rank. -/
theorem boundaryEvaluationComplex_surjective {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (nodes : Finset ℝ) (hn : nodes.card ≤ p + q) :
    Function.Surjective (boundaryEvaluationComplex p q nodes) := by
  intro b
  have hs := boundaryEvaluation_surjective hp hq nodes hn
  obtain ⟨r, hr⟩ := hs fun x => (b x).re
  obtain ⟨i, hi⟩ := hs fun x => (b x).im
  refine ⟨(degreeLTComplex r.1, degreeLTComplex r.2) +
    Complex.I • (degreeLTComplex i.1, degreeLTComplex i.2), ?_⟩
  ext x
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    boundaryEvaluationComplex_ofReal, hr, hi]
  exact (mul_comm Complex.I _ ▸ Complex.re_add_im (b x))

/-- Rank-nullity gives the interpolation solution dimension in (B.4). -/
theorem finrank_boundaryEvaluationComplex_ker {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (nodes : Finset ℝ) (hn : nodes.card ≤ p + q) :
    Module.finrank ℂ (LinearMap.ker (boundaryEvaluationComplex p q nodes)) =
      p + q - nodes.card := by
  let (m : ℕ) : FiniteDimensional ℂ (degreeLT ℂ m) :=
    FiniteDimensional.of_injective (degreeLTEquiv ℂ m).toLinearMap
      (degreeLTEquiv ℂ m).injective
  have hd (m : ℕ) : Module.finrank ℂ (degreeLT ℂ m) = m := by
    rw [(degreeLTEquiv ℂ m).finrank_eq]
    simp
  have rankNullity := LinearMap.finrank_range_add_finrank_ker
    (boundaryEvaluationComplex p q nodes)
  rw [LinearMap.range_eq_top.mpr (boundaryEvaluationComplex_surjective hp hq nodes hn),
    finrank_top, Module.finrank_prod, hd, hd] at rankNullity
  have hcod : Module.finrank ℂ (nodes → ℂ) = nodes.card := by simp
  rw [hcod] at rankNullity
  omega

end

end C113
