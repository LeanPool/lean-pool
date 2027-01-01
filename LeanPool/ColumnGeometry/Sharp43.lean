/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.CubicSpectrum
public import LeanPool.ColumnGeometry.PairObstruction
public import LeanPool.ColumnGeometry.Hyperplane28
public import LeanPool.ColumnGeometry.HyperCorrelation

/-!
# Excluding length 43 under projectivity

The two hyperplane conclusions contradict one another. The resulting obstruction
requires nonzero and pairwise distinct coordinate functionals.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry
open Finset Obstruction

open scoped Classical in
theorem spectrum_impossible {G : Type} [AddCommGroup G] [Fintype G]
    (e : ∀ x : G, x + x = 0) (n : Fintype.card G = 128)
    (c : Fin 43 → G →+ ZMod 2) (p : Spectrum c) : False := by
  have w := (weights28 p n e).1
  have q := mid_cube c p
  obtain ⟨H, hc, hn, incl⟩ := Low.Cubic28.hyperplane28 e n (mid c) q w
    (by simp [mid]) (period_free p n e)
  exact no_hyperplane p e n H hc hn incl (hyper_correlation e n (mid c) q w H hc hn incl)

open scoped Classical in
/-- No projective binary code of dimension seven on 43 coordinates has
all its nonzero weights among 20, 24 and 28. -/
theorem noProjective43 (C : Submodule (ZMod 2) (Fin 43 → ZMod 2))
    (dim : Module.finrank (ZMod 2) C = 7)
    (nz : ∀ i : Fin 43, ∃ x : C, x.val i ≠ 0)
    (sep : ∀ i j : Fin 43, i ≠ j → ∃ x : C, x.val i ≠ x.val j)
    (w : ∀ x : C, x ≠ 0 →
      let k := (univ.filter (fun i => x.val i ≠ 0)).card; k = 20 ∨ k = 24 ∨ k = 28) :
    False := by
  let c : Fin 43 → C →+ ZMod 2 := fun i => ⟨⟨fun x => x.val i, rfl⟩, fun _ _ => rfl⟩
  let : Fintype C := Fintype.ofFinite C
  have n : Fintype.card C = 128 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), dim, ZMod.card]
    decide
  have e (x : C) : x + x = 0 := by
    apply Subtype.ext
    funext i
    exact (by decide : ∀ a : ZMod 2, a + a = 0) (x.val i)
  refine spectrum_impossible e n c ⟨?_, ?_, ?_⟩
  · intro i a
    obtain ⟨x, hx⟩ := nz i
    exact hx (DFunLike.congr_fun a x)
  · intro i j h
    by_contra ne
    obtain ⟨x, hx⟩ := sep i j ne
    exact hx (DFunLike.congr_fun h x)
  · intro x hx
    have row (i : Fin 43) : sign (c i x) =
        1 - 2 * (if x.val i ≠ 0 then (1 : ℤ) else 0) := by
      change sign (x.val i) = _
      by_cases t : x.val i = 0 <;> simp [t, sign]
    have s : spec c x = 43 - 2 * ((univ.filter (fun i => x.val i ≠ 0)).card : ℤ) := by
      simp only [spec, row, sum_sub_distrib, ← mul_sum, sum_boole]
      simp
    have t := w x hx
    dsimp only at t
    omega

end LeanPool.ColumnGeometry
