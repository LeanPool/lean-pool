/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.PartB
public import LeanPool.DeBruijnNewman.PositiveTime

/-!
# The main theorem: `Λ = 0` under the Riemann hypothesis

The hypothesis is Mathlib's `RiemannHypothesis`.

* Part A (classical: Riemann 1859, Pólya 1927, de Bruijn 1950): RH holds if and only if `H_t` has
  only real zeros for every `t > 0`.
* Part B (Rodgers–Tao 2020, following Dobner's proof): for every `t < 0`, `H_t` has a nonreal
  zero. This part is unconditional.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace DBN

/-- **Λ = 0**, in the form that does not depend on the `sInf` convention: under RH, `H_t` has
only real zeros if and only if `t ≥ 0`. Part A gives one direction and Part B
(`newman_conjecture`, unconditional) the other. -/
theorem onlyRealZeros_H_iff (hRH : RiemannHypothesis) (t : ℝ) :
    OnlyRealZeros (H t) ↔ 0 ≤ t := by
  constructor
  · intro h
    by_contra hlt
    exact newman_conjecture (not_le.mp hlt) h
  · intro ht
    exact deBruijn ht (onlyRealZeros_H_zero hRH)

/-- **Λ = 0** under RH, for the constant defined as an infimum. -/
theorem deBruijnNewmanConstant_eq_zero (hRH : RiemannHypothesis) :
    deBruijnNewmanConstant = 0 := by
  have hset : {t : ℝ | OnlyRealZeros (H t)} = Ici 0 := by
    ext t
    simp [onlyRealZeros_H_iff hRH t]
  rw [deBruijnNewmanConstant, hset, csInf_Ici]

end DBN
