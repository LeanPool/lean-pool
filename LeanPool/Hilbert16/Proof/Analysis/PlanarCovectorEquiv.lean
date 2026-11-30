/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Tactic.LinearCombination

/-!
# Independent covectors on the real plane

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
Lemma `lem:geom` (3)–(4), lines 187–193. DAG node: `G01Q_PlanarCovectorEquiv`.
This is the coordinate linear algebra behind the transverse local chart.
-/

@[expose] public section

namespace Hilbert16

/-- A nonzero coordinate determinant makes the pair of real planar covectors
an actual continuous linear equivalence with exactly the given forward map.

Source: the determinant-to-coordinate step omitted in source §2.1,
Lemma `lem:geom` (3)–(4), lines 187–193.

Proof: express each covector on `(x,y)` as `x*f(1,0)+y*f(0,1)`.
If the paired map kills `(x,y)`, eliminating the second coordinate gives
`δ*x=0` and eliminating the first gives `δ*y=0`, with
`δ=f(1,0)*g(0,1)-f(0,1)*g(1,0)`. Its nonvanishing forces `x=y=0`.
The kernel is trivial, so subtraction proves injectivity. The real pair
space is finite-dimensional; `LinearEquiv.ofInjectiveEndo` turns this
injective endomorphism into a linear equivalence with the same forward map.
`LinearEquiv.toContinuousLinearEquiv` supplies continuity of both directions.
This is equivalent to the explicit two-by-two inverse-matrix calculation.
-/
theorem planarCovectorEquiv (f g : (ℝ × ℝ) →L[ℝ] ℝ)
    (hdet : f (1, 0) * g (0, 1) - f (0, 1) * g (1, 0) ≠ 0) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = f.prod g := by
  let δ := f (1, 0) * g (0, 1) - f (0, 1) * g (1, 0)
  have hδ : δ ≠ 0 := hdet
  have hcoord (f : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) :
      f v = v.1 * f (1, 0) + v.2 * f (0, 1) := by
    calc
      f v = f (v.1 • (1, 0) + v.2 • (0, 1)) := by congr 1; ext <;> simp
      _ = _ := by rw [map_add, map_smul, map_smul]; rfl
  have hker (v : ℝ × ℝ) (hv : (f.prod g) v = 0) : v = 0 := by
    have h1 : v.1 * f (1, 0) + v.2 * f (0, 1) = 0 := by
      have hh : f v = 0 := congrArg Prod.fst hv
      rwa [hcoord] at hh
    have h2 : v.1 * g (1, 0) + v.2 * g (0, 1) = 0 := by
      have hh : g v = 0 := congrArg Prod.snd hv
      rwa [hcoord] at hh
    have hx : δ * v.1 = 0 := by
      dsimp [δ]
      linear_combination g (0, 1) * h1 - f (0, 1) * h2
    have hy : δ * v.2 = 0 := by
      dsimp [δ]
      linear_combination f (1, 0) * h2 - g (1, 0) * h1
    exact Prod.ext ((mul_eq_zero.mp hx).resolve_left hδ)
      ((mul_eq_zero.mp hy).resolve_left hδ)
  have hinj : Function.Injective (f.prod g) := by
    intro x y hxy
    exact sub_eq_zero.mp (hker (x - y) (by rw [map_sub, hxy, sub_self]))
  refine ⟨(LinearEquiv.ofInjectiveEndo (f.prod g).toLinearMap hinj).toContinuousLinearEquiv, ?_⟩
  rfl

end Hilbert16
