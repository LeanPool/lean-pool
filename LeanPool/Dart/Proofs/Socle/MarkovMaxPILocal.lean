/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Tactic.LinearCombination

/-! # Markov 1981, globalization over a von Neumann regular centre

V. T. Markov, *On B-rings with a polynomial identity*, J. Soviet Math. **31** (1985) 3238–3242,
proof of **Lemma 2.5** (and 2.7, 2.8): "Globalization [Bourbaki, Comm. Alg. II.3.1] shows that
`M = 0`".  When the centre `C` of `R` is von Neumann regular, the localization of `R` at a maximal
ideal `𝔪` of `C` is `R ⧸ 𝔪R` (Lemma 2.3), so the globalization step reads:

  *a nonzero `R`-module `M` has `M ≠ 𝔪 M` for some maximal ideal `𝔪` of `C`*

(`exists_isMaximal_centerSmul_ne_top`).  Then `M ⧸ 𝔪M` is a nonzero module over `R ⧸ 𝔪R`, and a
maximal submodule of it pulls back to `M`.  This is the reduction of Lemma 2.5 to the "local"
rings `R ⧸ 𝔪R`; no polynomial identity is involved.

Proof: for `x ≠ 0` take `𝔪 ⊇ ann_C(x)`; every element of `𝔪M` is fixed by an idempotent
`e ∈ 𝔪` (finitely many `cᵢ ∈ 𝔪` share a common idempotent "support" in a regular commutative
ring), so `x ∈ 𝔪M` would give `1 - e ∈ ann_C(x) ⊆ 𝔪`. -/

@[expose] public section

universe u v

namespace DartLean



namespace MarkovMaxPI

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- `𝔪 M` for an ideal `𝔪` of the centre: the `R`-span of `{c • y : c ∈ 𝔪}`. -/
def centerSmul (m : Ideal (Subring.center R)) (M : Type v) [AddCommGroup M] [Module R M] :
    Submodule R M :=
  Submodule.span R {x | ∃ c ∈ m, ∃ y : M, x = c • y}

theorem center_smul_comm (c : Subring.center R) (r : R) (x : M) : c • r • x = r • c • x := by
  rw [Subring.smul_def, Subring.smul_def, smul_smul, smul_smul,
    (Subring.mem_center_iff.mp c.property r)]

/-- Every element of `𝔪 M` is fixed by some idempotent of `𝔪` (regular centre). -/
theorem exists_idem_of_mem_centerSmul
    (hreg : ∀ c : Subring.center R, ∃ y : Subring.center R, c * y * c = c)
    {m : Ideal (Subring.center R)} {x : M} (hx : x ∈ centerSmul m M) :
    ∃ e ∈ m, e * e = e ∧ e • x = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, y, rfl⟩ := hx
    obtain ⟨z, hz⟩ := hreg c
    refine ⟨c * z, m.mul_mem_right z hc, ?_, ?_⟩
    · calc c * z * (c * z) = c * z * c * z := by ring
        _ = c * z := by rw [hz]
    · rw [smul_smul, hz]
  | zero => exact ⟨0, m.zero_mem, by simp, by simp⟩
  | add x₁ x₂ _ _ h₁ h₂ =>
    obtain ⟨e₁, he₁, hi₁, hx₁⟩ := h₁
    obtain ⟨e₂, he₂, hi₂, hx₂⟩ := h₂
    refine ⟨e₁ + e₂ - e₁ * e₂, m.sub_mem (m.add_mem he₁ he₂) (m.mul_mem_right e₂ he₁), ?_, ?_⟩
    · linear_combination (1 + e₂ * e₂ - 2 * e₂) * hi₁ + (1 - e₁) * hi₂
    · have h1 : (e₁ + e₂ - e₁ * e₂) • x₁ = x₁ := by
        rw [sub_smul, add_smul, hx₁, mul_comm, mul_smul, hx₁, add_sub_cancel_right]
      have h2 : (e₁ + e₂ - e₁ * e₂) • x₂ = x₂ := by
        rw [sub_smul, add_smul, hx₂, mul_smul, hx₂, add_sub_cancel_left]
      rw [smul_add, h1, h2]
  | smul r x _ h =>
    obtain ⟨e, he, hi, hx⟩ := h
    exact ⟨e, he, hi, by rw [center_smul_comm, hx]⟩

/-- **Markov's globalization step**: over a ring with von Neumann regular centre, a nonzero
module `M` satisfies `𝔪 M ≠ M` for some maximal ideal `𝔪` of the centre. -/
theorem exists_isMaximal_centerSmul_ne_top
    (hreg : ∀ c : Subring.center R, ∃ y : Subring.center R, c * y * c = c) [Nontrivial M] :
    ∃ m : Ideal (Subring.center R), m.IsMaximal ∧ centerSmul m M ≠ ⊤ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  set ann : Ideal (Subring.center R) := LinearMap.ker (LinearMap.toSpanSingleton _ M x)
  have hann : ann ≠ ⊤ := by
    intro h
    have : (1 : Subring.center R) ∈ ann := h ▸ Submodule.mem_top
    exact hx (by simpa [ann] using this)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal ann hann
  refine ⟨m, hm, fun htop => ?_⟩
  obtain ⟨e, he, -, hex⟩ :=
    exists_idem_of_mem_centerSmul hreg (htop ▸ Submodule.mem_top : x ∈ centerSmul m M)
  have h1e : 1 - e ∈ ann := by
    simp [ann, sub_smul, hex]
  exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by
    simpa using m.add_mem he (hle h1e)))

end MarkovMaxPI

end DartLean
