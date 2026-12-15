/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Gram
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Conic duality with a margin

Let `E = ℝ^J` for a finite `J`, `u : κ → κ → E` for a finite `κ`, `W ⊆ E` a subspace, and
`C = {∑_{a,c} Y_{ac} u_{ac} + w : Y ≥ 0, w ∈ W}` the convex cone of the positive semidefinite
combinations of the `u_{ac}`, up to `W`.

* **Conic duality with a margin** (`SoS.Duality.exists_posSemidef_of_forall_nonneg`): if a linear
  functional `ℓ₀` vanishes on `W` and has the margin `ℓ₀(∑_{a,c} xₐ x_c u_{ac}) ≥ τ ‖x‖²`,
  `τ > 0`, then every `g` with `ℓ(g) ≥ 0` for all linear functionals `ℓ` that vanish on `W` and
  are nonnegative on the generators `∑_{a,c} xₐ x_c u_{ac}` lies in `C`, with `τ tr Y ≤ ℓ₀(g)`.
* Entries and quadratic forms of positive semidefinite matrices
  (`SoS.Duality.posSemidef_apply_comm`, `SoS.Duality.posSemidef_sum_mul_nonneg`,
  `SoS.Duality.posSemidef_abs_apply_le`: `|Y_{ac}| ≤ (Y_{aa} + Y_{cc})/2`).

**Proof.** For `Y ≥ 0`, the Gram factorization `Y = ∑ₖ yₖ yₖᵀ` gives
`ℓ₀(∑ Y_{ac} u_{ac}) ≥ τ tr Y` and `|Y_{ac}| ≤ tr Y`. So near a point `c`, where `ℓ₀ < ℓ₀(c) + 1`,
`C` agrees with its part with `tr Y ≤ (ℓ₀(c) + 1) / τ`: the image of a compact set of `Y` plus the
closed subspace `W`, which is closed; hence `C` is closed. If `g ∉ C`, the separation theorem for
a point and a closed convex set (`geometric_hahn_banach_point_closed`) gives `ℓ` with
`ℓ(g) < s < ℓ(C)`; as `C` is a cone containing `W`, `ℓ ≥ 0` on `C`, `ℓ = 0` on `W`, and
`ℓ(g) < 0`, against the hypothesis.
-/

@[expose] public section

namespace SoS

namespace Duality

open Finset
open scoped Pointwise

variable {κ : Type*}

/-- The entries of a real positive semidefinite matrix are symmetric. -/
theorem posSemidef_apply_comm {Y : Matrix κ κ ℝ} (hY : Y.PosSemidef) (a c : κ) :
    Y a c = Y c a :=
  (hY.1.apply a c).symm.trans (star_trivial _)

/-- The quadratic form `∑ₐ ∑_c Y_{ac} xₐ x_c` of a positive semidefinite matrix is nonnegative. -/
theorem posSemidef_sum_mul_nonneg [Fintype κ] {Y : Matrix κ κ ℝ} (hY : Y.PosSemidef)
    (x : κ → ℝ) : 0 ≤ ∑ a, ∑ c, Y a c * (x a * x c) := by
  have h := hY.dotProduct_mulVec_nonneg x
  simp only [star_trivial, dotProduct, Matrix.mulVec, mul_sum] at h
  refine h.trans_eq (sum_congr rfl fun a _ ↦ sum_congr rfl fun c _ ↦ by ring)

/-- `|Y_{ac}| ≤ (Y_{aa} + Y_{cc}) / 2` for a real positive semidefinite matrix `Y`. -/
theorem posSemidef_abs_apply_le {Y : Matrix κ κ ℝ} (hY : Y.PosSemidef) (a c : κ) :
    |Y a c| ≤ (Y a a + Y c c) / 2 := by
  have key : ∀ s : ℝ, 0 ≤ Y a a + 2 * s * Y a c + s ^ 2 * Y c c := fun s ↦ by
    have := posSemidef_sum_mul_nonneg (hY.submatrix ![a, c]) ![1, s]
    simp [Fin.sum_univ_two, posSemidef_apply_comm hY c a] at this
    linarith
  rw [abs_le]
  constructor <;> nlinarith [key 1, key (-1)]

namespace Cone

variable [Fintype κ]

variable (κ) in
/-- The real kernels `K : κ → κ → ℝ` that are symmetric with a nonnegative quadratic form. -/
private def psdKernels : Set (κ → κ → ℝ) :=
  {K | (∀ a b, K a b = K b a) ∧ ∀ x : κ → ℝ, 0 ≤ ∑ a, ∑ b, K a b * (x a * x b)}

/-- The combination `∑_{a,c} K_{ac} u_{ac}`, as a linear map of the kernel `K`. -/
private def combination {J : Type*} (u : κ → κ → J → ℝ) : (κ → κ → ℝ) →ₗ[ℝ] J → ℝ where
  toFun K := ∑ a, ∑ c, K a c • u a c
  map_add' K L := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' t K := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply]

private theorem combination_apply {J : Type*} (u : κ → κ → J → ℝ) (K : κ → κ → ℝ) :
    combination u K = ∑ a, ∑ c, K a c • u a c :=
  rfl

private theorem posSemidef_of_mem_psdKernels {K : κ → κ → ℝ} (hK : K ∈ psdKernels κ) :
    (Matrix.of K).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun a b ↦ by simp [hK.1]) fun x ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, mul_sum]
  exact (hK.2 x).trans_eq (sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring)

private theorem mul_self_mem_psdKernels (x : κ → ℝ) : (fun a c ↦ x a * x c) ∈ psdKernels κ := by
  refine ⟨fun a b ↦ mul_comm _ _, fun y ↦ ?_⟩
  have h : ∑ a, ∑ b, x a * x b * (y a * y b) = (∑ a, x a * y a) ^ 2 := by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
  rw [h]
  positivity

private theorem zero_mem_psdKernels : (0 : κ → κ → ℝ) ∈ psdKernels κ :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ by simp⟩

private theorem add_mem_psdKernels {K L : κ → κ → ℝ} (hK : K ∈ psdKernels κ)
    (hL : L ∈ psdKernels κ) : K + L ∈ psdKernels κ := by
  refine ⟨fun a b ↦ by simp [hK.1 a b, hL.1 a b], fun x ↦ ?_⟩
  simpa only [Pi.add_apply, add_mul, sum_add_distrib] using add_nonneg (hK.2 x) (hL.2 x)

private theorem smul_mem_psdKernels {t : ℝ} (ht : 0 ≤ t) {K : κ → κ → ℝ}
    (hK : K ∈ psdKernels κ) : t • K ∈ psdKernels κ := by
  refine ⟨fun a b ↦ by simp [hK.1 a b], fun x ↦ ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum] using mul_nonneg ht (hK.2 x)

private theorem convex_psdKernels : Convex ℝ (psdKernels κ) :=
  fun _ hK _ hL _ _ ha hb _ ↦
    add_mem_psdKernels (smul_mem_psdKernels ha hK) (smul_mem_psdKernels hb hL)

private theorem isClosed_psdKernels : IsClosed (psdKernels κ) := by
  simp only [psdKernels, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_eq (by fun_prop)
    (by fun_prop)).inter (isClosed_iInter fun x ↦ isClosed_le continuous_const (by fun_prop))

/-- The entries of a positive semidefinite kernel are bounded by its trace. -/
private theorem abs_le_sum_diag {K : κ → κ → ℝ} (hK : K ∈ psdKernels κ) (a c : κ) :
    |K a c| ≤ ∑ b, K b b := by
  classical
  have h := posSemidef_abs_apply_le (posSemidef_of_mem_psdKernels hK) a c
  have hd : ∀ b, 0 ≤ K b b := fun b ↦ by
    simpa using (posSemidef_of_mem_psdKernels hK).diag_nonneg (i := b)
  simp only [Matrix.of_apply] at h
  rcases eq_or_ne a c with rfl | hac
  · have := single_le_sum (fun b _ ↦ hd b) (mem_univ a)
    linarith
  · have := sum_le_sum_of_subset_of_nonneg (subset_univ {a, c}) fun b _ _ ↦ hd b
    rw [sum_pair hac] at this
    linarith [hd a, hd c]

/-- The margin at a positive semidefinite kernel: `τ tr K ≤ ℓ₀(∑_{a,c} K_{ac} u_{ac})`. -/
private theorem mul_sum_diag_le {J : Type*} {u : κ → κ → J → ℝ} {ℓ₀ : (J → ℝ) →ₗ[ℝ] ℝ} {τ : ℝ}
    (hmargin : ∀ x : κ → ℝ, τ * ∑ a, x a ^ 2 ≤ ℓ₀ (∑ a, ∑ c, (x a * x c) • u a c))
    {K : κ → κ → ℝ} (hK : K ∈ psdKernels κ) : τ * ∑ a, K a a ≤ ℓ₀ (combination u K) := by
  obtain ⟨B, hB⟩ := exists_gram_of_nonneg hK.1 hK.2
  have h : combination u K = ∑ k, ∑ a, ∑ c, (B k a * B k c) • u a c := by
    simp only [combination_apply, hB, sum_smul]
    rw [sum_congr rfl fun a _ ↦ sum_comm, sum_comm]
  calc τ * ∑ a, K a a = ∑ k, τ * ∑ a, B k a ^ 2 := by
        simp_rw [← mul_sum, hB, sq]
        rw [sum_comm]
    _ ≤ ∑ k, ℓ₀ (∑ a, ∑ c, (B k a * B k c) • u a c) := sum_le_sum fun k _ ↦ hmargin (B k)
    _ = ℓ₀ (combination u K) := by rw [h, map_sum]

private theorem isCompact_psdKernels_inter (R : ℝ) :
    IsCompact (psdKernels κ ∩ {K | ∑ a, K a a ≤ R}) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_psdKernels.inter (isClosed_le (by fun_prop) continuous_const)) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨|R|, fun K hK ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun a ↦
    (pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun c ↦ ?_
  rw [Real.norm_eq_abs]
  exact ((abs_le_sum_diag hK.1 a c).trans hK.2).trans (le_abs_self R)

/-- The cone `{∑_{a,c} Y_{ac} u_{ac} + w : Y ≥ 0, w ∈ W}` is closed. -/
private theorem isClosed_cone {J : Type*} [Finite J] {u : κ → κ → J → ℝ}
    {W : Submodule ℝ (J → ℝ)} {ℓ₀ : (J → ℝ) →ₗ[ℝ] ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hW : ∀ w ∈ W, ℓ₀ w = 0)
    (hmargin : ∀ x : κ → ℝ, τ * ∑ a, x a ^ 2 ≤ ℓ₀ (∑ a, ∑ c, (x a * x c) • u a c)) :
    IsClosed (combination u '' psdKernels κ + (W : Set (J → ℝ))) := by
  set C := combination u '' psdKernels κ + (W : Set (J → ℝ))
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  set D := combination u '' (psdKernels κ ∩ {K | ∑ a, K a a ≤ (ℓ₀ y + 1) / τ}) +
    (W : Set (J → ℝ))
  have hD : IsClosed D := W.isClosed_of_finiteDimensional.add_left_of_isCompact
    ((isCompact_psdKernels_inter _).image (LinearMap.continuous_of_finiteDimensional _))
  have hsub : {z | ℓ₀ z < ℓ₀ y + 1} ∩ C ⊆ D := by
    rintro _ ⟨hz, _, ⟨K, hK, rfl⟩, w, hw, rfl⟩
    refine ⟨_, ⟨K, ⟨hK, ?_⟩, rfl⟩, w, hw, rfl⟩
    rw [Set.mem_ofPred_eq, le_div_iff₀ hτ, mul_comm]
    have := mul_sum_diag_le hmargin hK
    simp only [Set.mem_ofPred_eq, map_add, hW w hw, add_zero] at hz
    linarith
  have := closure_mono hsub ((isOpen_lt (LinearMap.continuous_of_finiteDimensional ℓ₀)
    continuous_const).inter_closure ⟨lt_add_one _, hy⟩)
  rw [hD.closure_eq] at this
  exact Set.add_subset_add (Set.image_mono Set.inter_subset_left) subset_rfl this

end Cone

open Cone in
/-- **Conic duality with a margin**: let `ℓ₀` vanish on the subspace `W` and satisfy
`ℓ₀(∑_{a,c} xₐ x_c u_{ac}) ≥ τ ‖x‖²` for some `τ > 0`. If `ℓ(g) ≥ 0` for every linear functional
`ℓ` that vanishes on `W` and is nonnegative at every `∑_{a,c} xₐ x_c u_{ac}`, then
`g = ∑_{a,c} Y_{ac} u_{ac} + w` for a positive semidefinite `Y` with `τ tr Y ≤ ℓ₀(g)` and some
`w ∈ W`. -/
theorem exists_posSemidef_of_forall_nonneg {J : Type*} [Finite J] [Fintype κ]
    (u : κ → κ → J → ℝ) (W : Submodule ℝ (J → ℝ)) (ℓ₀ : (J → ℝ) →ₗ[ℝ] ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hW : ∀ w ∈ W, ℓ₀ w = 0)
    (hmargin : ∀ x : κ → ℝ, τ * ∑ a, x a ^ 2 ≤ ℓ₀ (∑ a, ∑ c, (x a * x c) • u a c))
    {g : J → ℝ}
    (hg : ∀ ℓ : (J → ℝ) →ₗ[ℝ] ℝ, (∀ w ∈ W, ℓ w = 0) →
      (∀ x : κ → ℝ, 0 ≤ ℓ (∑ a, ∑ c, (x a * x c) • u a c)) → 0 ≤ ℓ g) :
    ∃ Y : Matrix κ κ ℝ, Y.PosSemidef ∧ τ * Y.trace ≤ ℓ₀ g ∧
      g - ∑ a, ∑ c, Y a c • u a c ∈ W := by
  set C := combination u '' psdKernels κ + (W : Set (J → ℝ))
  have hcone (z : J → ℝ) (hz : z ∈ C) (t : ℝ) (ht : 0 ≤ t) : t • z ∈ C := by
    obtain ⟨_, ⟨K, hK, rfl⟩, w, hw, rfl⟩ := hz
    exact ⟨_, ⟨t • K, smul_mem_psdKernels ht hK, rfl⟩, t • w, W.smul_mem t hw,
      by rw [map_smul, smul_add]⟩
  have hWC (w : J → ℝ) (hw : w ∈ W) : w ∈ C :=
    ⟨0, ⟨0, zero_mem_psdKernels, map_zero _⟩, w, hw, zero_add w⟩
  have hgC : g ∈ C := by
    by_contra hgC
    obtain ⟨f, s, hfg, hf⟩ := geometric_hahn_banach_point_closed
      ((convex_psdKernels.linear_image _).add W.convex) (isClosed_cone hτ hW hmargin) hgC
    have hs : s < 0 := by simpa using hf 0 (hWC 0 W.zero_mem)
    have hfC (z : J → ℝ) (hz : z ∈ C) : 0 ≤ f z := by
      by_contra! h
      have := hf _ (hcone z hz _ (div_nonneg_of_nonpos hs.le h.le))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne] at this
      exact lt_irrefl _ this
    have := hg f.toLinearMap
      (fun w hw ↦ le_antisymm (by simpa using hfC _ (hWC _ (W.neg_mem hw))) (hfC w (hWC w hw)))
      (fun x ↦ hfC _ ⟨_, ⟨_, mul_self_mem_psdKernels x, rfl⟩, 0, W.zero_mem, add_zero _⟩)
    simp only [ContinuousLinearMap.coe_coe] at this
    linarith
  obtain ⟨_, ⟨K, hK, rfl⟩, w, hw, rfl⟩ := hgC
  refine ⟨Matrix.of K, posSemidef_of_mem_psdKernels hK, ?_, ?_⟩
  · simpa [Matrix.trace, hW w hw] using mul_sum_diag_le hmargin hK
  · simpa [combination_apply] using hw

end Duality

end SoS
