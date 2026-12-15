/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P81.Def

/-!
# The Kasch condition

`P81` ("Kasch on the left": every simple left module embeds in `_R R`) is defined in
`DartLean/Slop/RingProperties/P81/Def.lean`. This file collects consequences of it that are
stated purely in `R`, so that they can be reused on either side without unfolding the property.

Currently: the Kasch step of Nicholson–Yousif's Proposition 1.46, extracted from `T460`.
-/

@[expose] public section



universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- **The Kasch step of Nicholson–Yousif, *Quasi-Frobenius Rings*, Proposition 1.46 (p. 25).**

Let `e` be an idempotent and `a` an element with `a * e = a` whose right annihilator contains that
of `e` (`hann`).  If `R` is left Kasch then `e ∈ R ∙ a`.

N&Y's argument: if `e ∉ Ra`, then `K₀ = {r | r * e ∈ Ra}` is a proper left ideal (it is proper
exactly because `e ∉ Ra`), so it sits inside a maximal left ideal `K`, and `R ⧸ K` is a simple
left module.  The Kasch hypothesis embeds it in `_R R`; let `c` be the image of `1 + K`.  Both
`a` and `1 - e` lie in `K₀ ⊆ K` (because `a * e = a ∈ Ra` and `(1 - e) * e = 0 ∈ Ra`), so
`a * c = 0` and `e * c = c`.  Then `hann` gives `e * c = 0`, so `c = 0`, so `1 ∈ K` by
injectivity — contradicting `K ≠ ⊤`.

(N&Y phrase the maximal submodule as `Ra ⊆ M ⊆max Re`; passing to `K = {r | r * e ∈ Ra}` is the
same argument transported along `R ↠ Re`, `r ↦ r * e`, and avoids submodules of submodules.) -/
theorem exists_mul_eq_of_kasch (hkasch : P81.left R) {a e : R} (he : IsIdempotentElem e)
    (hae : a * e = a) (hann : ∀ x : R, a * x = 0 → e * x = 0) :
    ∃ b : R, b * a = e := by
  by_contra hcon
  push Not at hcon
  -- Right multiplication by `e` is left `R`-linear; `K₀` is the preimage of `R ∙ a` under it.
  let μ : R →ₗ[R] R :=
    { toFun := fun x => x * e
      map_add' := fun x y => add_mul x y e
      map_smul' := fun r x => by simp [smul_eq_mul, mul_assoc] }
  let K₀ : Ideal R := Submodule.comap μ (Ideal.span {a})
  have hmemK₀ : ∀ x : R, x ∈ K₀ ↔ x * e ∈ Ideal.span ({a} : Set R) := fun _ => Iff.rfl
  have hK₀top : K₀ ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ K₀ := by rw [htop]; trivial
    rw [hmemK₀, one_mul] at h1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp h1
    exact hcon b hb
  obtain ⟨K, hKmax, hK₀K⟩ := Ideal.exists_le_maximal K₀ hK₀top
  have hsimple : IsSimpleModule R (R ⧸ K) := isSimpleModule_iff_isCoatom.mpr hKmax.out
  obtain ⟨J, _, ⟨g⟩⟩ := hkasch (R ⧸ K) hsimple
  set c : R := ((g (Submodule.Quotient.mk 1) : J) : R) with hc
  have hg : ∀ r : R, ((g (Submodule.Quotient.mk r) : J) : R) = r * c := by
    intro r
    have hmk : (Submodule.Quotient.mk r : R ⧸ K) = r • (Submodule.Quotient.mk 1 : R ⧸ K) := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [hmk, map_smul, hc, Submodule.coe_smul, smul_eq_mul]
  have haK : a ∈ K := hK₀K (by rw [hmemK₀, hae]; exact Ideal.subset_span rfl)
  have honeK : (1 : R) - e ∈ K := hK₀K (by
    rw [hmemK₀, sub_mul, one_mul, he.eq, sub_self]
    exact Submodule.zero_mem _)
  have hac : a * c = 0 := by
    rw [← hg a, (Submodule.Quotient.mk_eq_zero K).mpr haK, map_zero, ZeroMemClass.coe_zero]
  have hec : e * c = c := by
    have h0 : (1 - e) * c = 0 := by
      rw [← hg (1 - e), (Submodule.Quotient.mk_eq_zero K).mpr honeK, map_zero,
        ZeroMemClass.coe_zero]
    rw [sub_mul, one_mul, sub_eq_zero] at h0
    exact h0.symm
  have hc0 : c = 0 := by rw [← hec]; exact hann c hac
  have hone : (Submodule.Quotient.mk 1 : R ⧸ K) = 0 := by
    refine g.map_eq_zero_iff.mp ?_
    exact Submodule.coe_eq_zero.mp (hc ▸ hc0)
  rw [Submodule.Quotient.mk_eq_zero] at hone
  exact hKmax.ne_top (Ideal.eq_top_iff_one K |>.mpr hone)

end DartLean
