/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.RingProperties.P84.Def
public import LeanPool.Dart.Proofs.RingProperties.P79.Def

/-! # `T100182` — a self-injective duo ring is FPF

**Citation** (`T100182/CITE.yaml`): C. Faith, *Algebra II: Ring Theory*, Grundlehren 191,
Springer (1976), Exercise 24.25R, p. 219: a right self-injective, strongly right bounded ring is
right FPF; a right duo ring is strongly right bounded.

**Scope.**  *Self-injective (right) ∧ duo (right) ⟹ FPF (right)*, proved on both sides.
Proof (left-handed): let `M = Σ R xᵢ` be finitely generated and faithful.
Each `ann(xᵢ)` is a left ideal, hence two-sided (duo), so `⋂ ann(xᵢ)` annihilates `M` and is `0`.
Thus `r ↦ (r xᵢ)ᵢ` embeds `R` into `Mⁿ`; `R` is injective, so it splits and `Mⁿ ↠ R`. -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- Left-handed core: a left self-injective left duo ring is left FPF. -/
theorem P79_left_of_P80_left_of_P84_left (hinj : P80.left R) (hduo : P84.left R) :
    P79.{u}.left R := by
  intro M _ _ hfin hfaith
  obtain ⟨n, x, hx⟩ := Module.Finite.exists_fin (R := R) (M := M)
  -- the embedding `R → Mⁿ`, `r ↦ (r • xᵢ)ᵢ`
  let φ : R →ₗ[R] (Fin n → M) := LinearMap.pi fun i => LinearMap.toSpanSingleton R M (x i)
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro r hr
    have hri : ∀ i, r ∈ LinearMap.ker (LinearMap.toSpanSingleton R M (x i)) := fun i => by
      have := congrFun (LinearMap.mem_ker.mp hr) i
      simpa [φ] using this
    have hall : ∀ m : M, ∀ t : R, (r * t) • m = 0 := by
      intro m
      have hm : m ∈ Submodule.span R (Set.range x) := hx ▸ Submodule.mem_top
      induction hm using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        intro t
        have := hduo (LinearMap.ker (LinearMap.toSpanSingleton R M (x i)))
        simpa using Ideal.mul_mem_right t _ (hri i)
      | zero => simp
      | add a b _ _ ha hb => intro t; rw [smul_add, ha, hb, add_zero]
      | smul a y _ hy => intro t; rw [smul_smul, mul_assoc, hy]
    exact (FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m => by
      simpa using hall m 1 : r = 0)
  obtain ⟨g, hg⟩ := hinj.out φ hφ LinearMap.id
  exact ⟨n, g, fun r => ⟨φ r, hg r⟩⟩

/-- **T100182** (DaRT side codes `3 ∧ 3 ⟹ 3`, mirror also proved): *self-injective ∧ duo ⟹ FPF*. -/
@[dart_ring_theorem]
theorem T100182 : P80.left R ∧ P84.left R → P79.{u}.left R :=
  fun h => P79_left_of_P80_left_of_P84_left h.1 h.2

end DartLean
