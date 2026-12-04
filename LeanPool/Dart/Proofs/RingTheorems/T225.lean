/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P9.Def
public import LeanPool.Dart.Proofs.RingProperties.P104.Def
public import LeanPool.Dart.Proofs.RingProperties.P105.Def

/-! # Database of Ring Theory logic entry 000225 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000225`: "ring is distributive on the right AND ring is prime ⟹ ring is uniform
on the right".

Sidedness: `PROP_000104` (distributive ideal lattice) and `PROP_000105` (uniform) are both
recorded by DART with `symmetric = false`, and both occur here on the *same* side, while
`PROP_000009` (prime) is symmetric. So per this repo's left-handed convention the rule
is formalized as `P104.left R ∧ P9 R → P105.left R`, over Mathlib's `Ideal R` (the *left*-ideal
lattice). DART's literal right-handed reading is this theorem instantiated at `R := Sᵐᵒᵖ`
(`.right S` is by definition `.left Sᵐᵒᵖ`, and `P9 Sᵐᵒᵖ ↔ P9 S` by `P9.symmetric_iff`).

The mathematical content. Let `I`, `J` be nonzero left ideals with `I ⊓ J = 0`. For `x ∈ I` and
`y ∈ J`, distributivity applied to `span {x + y} ⊓ (span {x} ⊔ span {y})` writes
`x + y = u + v` with `u ∈ span {x + y} ⊓ span {x} ⊆ I` and `v ∈ span {x + y} ⊓ span {y} ⊆ J`;
then `x - u = v - y` lies in `I ⊓ J = 0`, so `u = x`, i.e. `x ∈ span {x + y}`: there is `s` with
`s * (x + y) = x`. Splitting that, `x - s * x = s * y ∈ I ⊓ J = 0`, so

  `s * x = x`  and  `s * y = 0`.                                        (★)

Now pick `a ∈ I`, `b ∈ J` nonzero and let `r : R` be arbitrary. Since `J` is a *left* ideal,
`a * r * b ∈ J`, so (★) applied to `x := a`, `y := a * r * b` yields `s` with `s * a = a` and
`s * (a * r * b) = 0`; hence `a * r * b = (s * a) * r * b = s * (a * r * b) = 0`. As `r` was
arbitrary, primeness forces `a = 0` or `b = 0` — a contradiction. So `I ⊓ J ≠ 0`, i.e. `R` is
uniform. (This is the standard argument; cf. Stephenson, *Modules whose lattice of submodules is
distributive*, and Lam, *Lectures on Modules and Rings*, §3 on distributive/uniform rings.)

**Extra hypothesis: `[Nontrivial R]`.** DART's rule as stated does not mention nonzeroness, but
it is needed under these formalizations, exactly as in `T72`/`T182`. This repo's `P105` bundles
`Nontrivial R` (a uniform module is by definition nonzero), whereas both hypotheses hold
vacuously in the zero ring: its ideal lattice is a singleton, so `P104` is trivial, and `P9`'s
elementwise form is satisfied since every element is `0`. So the zero ring is a genuine
counterexample to the unrestricted implication. This is a convention mismatch rather than a
substantive DART error — the textbook definition of a prime ring requires the zero ideal to be a
*proper* prime ideal, which excludes the zero ring — and `P9/Def.lean` is a shared, reviewed
definition, so the nontriviality is carried as an explicit hypothesis here instead. -/
@[dart_ring_theorem]
theorem T225 [Nontrivial R] : P104.left R ∧ P9 R → P105.left R := by
  dsimp [P9, P104, P105]
  rintro ⟨hdist, hprime⟩
  refine ⟨inferInstance, fun I J hI hJ hIJ => ?_⟩
  -- An element of both `I` and `J` is zero.
  have hbot : ∀ z : R, z ∈ I → z ∈ J → z = 0 := by
    intro z hzI hzJ
    have hz : z ∈ I ⊓ J := ⟨hzI, hzJ⟩
    rw [hIJ] at hz
    simpa using hz
  -- (★): the key consequence of distributivity together with `I ⊓ J = 0`.
  have key : ∀ x ∈ I, ∀ y ∈ J, ∃ s : R, s * x = x ∧ s * y = 0 := by
    intro x hx y hy
    have hspx : Ideal.span {x} ≤ I := by
      rw [Ideal.span_le]; simpa using hx
    have hspy : Ideal.span {y} ≤ J := by
      rw [Ideal.span_le]; simpa using hy
    have hmem : x + y ∈ Ideal.span {x + y} ⊓ (Ideal.span {x} ⊔ Ideal.span {y}) :=
      ⟨Submodule.mem_span_singleton_self _,
        Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
          (Submodule.mem_span_singleton_self _)⟩
    rw [hdist] at hmem
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
    have hxy : x - u = v - y := by
      rw [sub_eq_sub_iff_add_eq_add, ← huv]
      exact add_comm u v
    have hxu : x - u = 0 :=
      hbot _ (sub_mem hx (hspx hu.2)) (by rw [hxy]; exact sub_mem (hspy hv.2) hy)
    have hxs : x ∈ Ideal.span ({x + y} : Set R) := by
      have hux : u = x := (sub_eq_zero.mp hxu).symm
      exact hux ▸ hu.1
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hxs
    rw [smul_eq_mul, mul_add] at hs
    -- `x - s * x = s * y` lies in `I ⊓ J`, hence is `0`.
    have hsy : s * y = 0 := by
      refine hbot _ ?_ (Ideal.mul_mem_left J _ hy)
      rw [eq_sub_of_add_eq' hs]
      exact sub_mem hx (Ideal.mul_mem_left I _ hx)
    refine ⟨s, ?_, hsy⟩
    rw [hsy, add_zero] at hs
    exact hs
  obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I).mp hI
  obtain ⟨b, hbJ, hb0⟩ := (Submodule.ne_bot_iff J).mp hJ
  have hzero : ∀ r : R, a * r * b = 0 := by
    intro r
    obtain ⟨s, hsa, hsb⟩ := key a haI (a * r * b) (Ideal.mul_mem_left J _ hbJ)
    calc a * r * b = s * a * r * b := by rw [hsa]
      _ = s * (a * r * b) := by simp [mul_assoc]
      _ = 0 := hsb
  rcases hprime a b hzero with h | h
  · exact ha0 h
  · exact hb0 h

end DartLean
