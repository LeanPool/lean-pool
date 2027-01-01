/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Geometry.Reflection.Defs
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-!
# Even reflection across a flat face

In `ℝ^(k+1)` with the last coordinate `t` normal, let `R = reflectLast` and let `H` be an open set
with `R⁻¹(H) = H`, `H⁺ = H ∩ {t > 0}`. For `w = (u, G) ∈ W^{1,r}(H⁺)`, even reflection is
`Su = u` on `{t > 0}`, `u ∘ R` on `{t < 0}`, `0` on the face, and `SG = G` above,
`R (G ∘ R)` below (normal component reversed). `exists_evenReflection` shows that `S` is a
continuous linear map `W^{1,r}(H⁺) → W^{1,r}(H)` with `‖S w‖ = 2^(1/r) ‖w‖`.

* Measure theory. `R` is a coordinatewise map preserving `volume` (`measurePreserving_pi`), the
  face is null (`Measure.pi_hyperplane`), so `volume|H = volume|H⁺ + volume|R⁻¹(H⁺)`
  (`X4_restrict_eq`); integrals, lower integrals and a.e. statements over `H` split into two
  integrals over `H⁺` (`X4_integral_split`, `X4_lintegral_split`, `X4_ae_split`). Hence
  `∫_H |Sf|^r = 2 ∫_{H⁺} |f|^r` (`X4_lintegral_ext`), both components double and the norm
  identity follows (`X4_norm_S`).
* Weak gradient. For a test `φ` on `H` and a direction `i`, the two halves of `∫_H Su ∂ᵢφ` and
  `∫_H (SG)ᵢ φ` combine into the identity on `H⁺` for `ψ = φ + σᵢ φ ∘ R` (`σᵢ = -1` in the normal
  direction, `1` otherwise) (`X4_hasWeakGradient_ext`). `ψ` has compact support in `H` but not in
  `H⁺`; in the normal direction it vanishes on the face. The cut-off argument
  `X4_identity_cutoff` proves the identity for such `ψ` from the one on `H⁺`: test with
  `η((m + 1) t) ψ` and let `m → ∞` by dominated convergence; the extra term
  `u ψ ∂ₜη((m + 1) t)` is bounded by `2 L M |u|` (`|ψ| ≤ L t` near the face) and tends to `0`
  pointwise. The cutoff argument works for every `1 ≤ r < ∞`.
* Linearity and continuity: `S` respects a.e. equality, sums and scalar multiples
  (`x4Linear`), and `LinearMap.mkContinuous` with constant `2^(1/r)` gives the continuous map.
-/

public section

open MeasureTheory

namespace PLaplace

section X4Helpers

open Set Filter Topology
open scoped ContDiff

variable {k : ℕ}

theorem X4_reflectLast_apply (x : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    reflectLast x j = if j = Fin.last k then -x j else x j := by
  unfold reflectLast
  by_cases h : j = Fin.last k
  · subst h
    simp
  · simp [h]

theorem X4_reflectLast_last (x : Fin (k + 1) → ℝ) :
    reflectLast x (Fin.last k) = -x (Fin.last k) := by
  simp [X4_reflectLast_apply]

theorem X4_reflectLast_reflectLast (x : Fin (k + 1) → ℝ) : reflectLast (reflectLast x) = x := by
  funext j
  rw [X4_reflectLast_apply, X4_reflectLast_apply]
  split_ifs <;> simp

theorem X4_reflectLast_of_last_eq_zero {x : Fin (k + 1) → ℝ} (h : x (Fin.last k) = 0) :
    reflectLast x = x := by
  funext j
  rw [X4_reflectLast_apply]
  split_ifs with hj
  · subst hj
    simp [h]
  · rfl

/-- The reflection `R` as a continuous linear map. -/
noncomputable def x4ReflL (k : ℕ) : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    if j = Fin.last k then -ContinuousLinearMap.proj j else ContinuousLinearMap.proj j

theorem X4_reflL_apply (x : Fin (k + 1) → ℝ) : x4ReflL k x = reflectLast x := by
  funext j
  rw [X4_reflectLast_apply]
  simp only [x4ReflL, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

theorem X4_coe_reflL : (x4ReflL k : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) = reflectLast :=
  funext X4_reflL_apply

theorem X4_continuous_reflectLast :
    Continuous (reflectLast : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) := by
  rw [← X4_coe_reflL]
  exact (x4ReflL k).continuous

/-- The reflection `R` as a measurable equivalence. -/
noncomputable def x4ReflEquiv (k : ℕ) : (Fin (k + 1) → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) where
  toFun := reflectLast
  invFun := reflectLast
  left_inv := X4_reflectLast_reflectLast
  right_inv := X4_reflectLast_reflectLast
  measurable_toFun := X4_continuous_reflectLast.measurable
  measurable_invFun := X4_continuous_reflectLast.measurable

theorem X4_measurableEmbedding :
    MeasurableEmbedding (reflectLast : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) :=
  (x4ReflEquiv k).measurableEmbedding

theorem X4_measurePreserving :
    MeasurePreserving (reflectLast : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) volume volume := by
  have h : ∀ j : Fin (k + 1),
      MeasurePreserving (fun s : ℝ => if j = Fin.last k then -s else s) volume volume := by
    intro j
    by_cases hj : j = Fin.last k
    · simp only [hj, ite_true]
      exact ⟨measurable_neg, Measure.map_neg_eq_self _⟩
    · simp only [hj, ite_false]
      exact MeasurePreserving.id _
  have e : (reflectLast : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) =
      fun x j => if j = Fin.last k then -x j else x j :=
    funext fun x => funext fun j => X4_reflectLast_apply x j
  rw [e]
  exact measurePreserving_pi (fun _ => (volume : Measure ℝ)) (fun _ => volume) h

theorem X4_volume_face : volume {x : Fin (k + 1) → ℝ | x (Fin.last k) = 0} = 0 :=
  Measure.pi_hyperplane (fun _ => (volume : Measure ℝ)) (Fin.last k) 0

theorem X4_mem_Hp {H : TopologicalSpace.Opens (Fin (k + 1) → ℝ)} {y : Fin (k + 1) → ℝ} :
    y ∈ ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) : Set (Fin (k + 1) → ℝ)) ↔
      y ∈ (H : Set (Fin (k + 1) → ℝ)) ∧ 0 < y (Fin.last k) :=
  Iff.rfl

theorem X4_measurableSet_Hp (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) :
    MeasurableSet ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) :
      Set (Fin (k + 1) → ℝ)) :=
  (H ⊓ upperHalfSpace k).isOpen.measurableSet

theorem X4_Hp_subset (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) :
    ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) : Set (Fin (k + 1) → ℝ)) ⊆ H :=
  fun _ hy => (X4_mem_Hp.1 hy).1

theorem X4_preimage_preimage (s : Set (Fin (k + 1) → ℝ)) :
    reflectLast ⁻¹' (reflectLast ⁻¹' s) = s := by
  ext y
  simp [X4_reflectLast_reflectLast]

/-- `R` maps `H⁺` onto `R⁻¹(H⁺)`, preserving the restricted volume. -/
theorem X4_mp_upper (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) :
    MeasurePreserving reflectLast
      (volume.restrict ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) :
        Set (Fin (k + 1) → ℝ)))
      (volume.restrict (reflectLast ⁻¹' ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) :
        Set (Fin (k + 1) → ℝ)))) := by
  have h := X4_measurePreserving.restrict_preimage_emb X4_measurableEmbedding
    (reflectLast ⁻¹' ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) :
      Set (Fin (k + 1) → ℝ)))
  rwa [X4_preimage_preimage] at h

/-- Volume on an `R`-invariant open `H` splits into its parts on `H⁺` and on `R⁻¹(H⁺)`: the face
is null. -/
theorem X4_restrict_eq (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H) :
    volume.restrict (H : Set (Fin (k + 1) → ℝ)) =
      volume.restrict ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) :
        Set (Fin (k + 1) → ℝ)) +
      volume.restrict (reflectLast ⁻¹' ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) :
        Set (Fin (k + 1) → ℝ))) := by
  have hmem : ∀ y, reflectLast y ∈ (H : Set (Fin (k + 1) → ℝ)) ↔
      y ∈ (H : Set (Fin (k + 1) → ℝ)) := fun y => by
    rw [← Set.mem_preimage, hH]
  rw [← Measure.restrict_inter_add_sdiff (H : Set (Fin (k + 1) → ℝ)) (X4_measurableSet_Hp H)]
  congr 1
  · congr 1
    exact Set.inter_eq_right.2 (X4_Hp_subset H)
  · apply Measure.restrict_congr_set
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun y hy => ?_) X4_volume_face
      simp only [Set.mem_sdiff, Set.mem_preimage, X4_mem_Hp, hmem, not_and, not_lt,
        X4_reflectLast_last] at hy
      simp only [Set.mem_ofPred_eq]
      have h1 := hy.1.2 hy.1.1
      have h2 := hy.2 hy.1.1
      linarith
    · refine measure_mono_null (fun y hy => ?_) X4_volume_face
      simp only [Set.mem_sdiff, Set.mem_preimage, X4_mem_Hp, hmem, not_and, not_lt,
        X4_reflectLast_last] at hy
      exact absurd (fun _ => by linarith [hy.1.2]) (hy.2 hy.1.1)

/-- Lebesgue integrals over `H` split into the parts on `H⁺` and, reflected, again on `H⁺`. -/
theorem X4_lintegral_split (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H) (F : (Fin (k + 1) → ℝ) → ENNReal) :
    ∫⁻ y in (H : Set (Fin (k + 1) → ℝ)), F y =
      (∫⁻ y in ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) : Set (Fin (k + 1) → ℝ)), F y) +
      ∫⁻ y in ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) : Set (Fin (k + 1) → ℝ)),
        F (reflectLast y) := by
  rw [X4_restrict_eq H hH, lintegral_add_measure,
    (X4_mp_upper H).lintegral_comp_emb X4_measurableEmbedding F]

/-- Bochner integrals over `H` split into the parts on `H⁺` and, reflected, again on `H⁺`. -/
theorem X4_integral_split (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H) {F : (Fin (k + 1) → ℝ) → ℝ}
    (hF : Integrable F (volume.restrict (H : Set (Fin (k + 1) → ℝ)))) :
    ∫ y in (H : Set (Fin (k + 1) → ℝ)), F y =
      (∫ y in ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) : Set (Fin (k + 1) → ℝ)), F y) +
      ∫ y in ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) : Set (Fin (k + 1) → ℝ)),
        F (reflectLast y) := by
  rw [X4_restrict_eq H hH] at hF ⊢
  rw [integral_add_measure (integrable_add_measure.1 hF).1 (integrable_add_measure.1 hF).2,
    (X4_mp_upper H).integral_comp X4_measurableEmbedding F]

/-- Almost everywhere statements on `H` split into the parts on `H⁺` and, reflected, on `H⁺`. -/
theorem X4_ae_split (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H) {P : (Fin (k + 1) → ℝ) → Prop} :
    (∀ᵐ y ∂volume.restrict (H : Set (Fin (k + 1) → ℝ)), P y) ↔
      (∀ᵐ y ∂volume.restrict ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) :
        Set (Fin (k + 1) → ℝ)), P y) ∧
      (∀ᵐ y ∂volume.restrict ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) :
        Set (Fin (k + 1) → ℝ)), P (reflectLast y)) := by
  rw [X4_restrict_eq H hH, ae_add_measure_iff, ← (X4_mp_upper H).map_eq,
    X4_measurableEmbedding.ae_map_iff]

/-- Even extension from `H⁺`, with a pointwise twist `g` of the reflected values. -/
noncomputable def x4Ext {E : Type*} [Zero E] (g : E → E) (f : (Fin (k + 1) → ℝ) → E)
    (y : Fin (k + 1) → ℝ) : E :=
  if 0 < y (Fin.last k) then f y else if y (Fin.last k) < 0 then g (f (reflectLast y)) else 0

theorem X4_ext_of_pos {E : Type*} [Zero E] (g : E → E) (f : (Fin (k + 1) → ℝ) → E)
    {y : Fin (k + 1) → ℝ} (hy : 0 < y (Fin.last k)) : x4Ext g f y = f y := by
  simp [x4Ext, hy]

theorem X4_ext_reflect_of_pos {E : Type*} [Zero E] (g : E → E) (f : (Fin (k + 1) → ℝ) → E)
    {y : Fin (k + 1) → ℝ} (hy : 0 < y (Fin.last k)) : x4Ext g f (reflectLast y) = g (f y) := by
  have h1 : ¬ 0 < reflectLast y (Fin.last k) := by rw [X4_reflectLast_last]; linarith
  have h2 : reflectLast y (Fin.last k) < 0 := by rw [X4_reflectLast_last]; linarith
  simp [x4Ext, h1, h2, X4_reflectLast_reflectLast]

theorem X4_ext_add {E : Type*} [AddZeroClass E] {g : E → E} (hg : ∀ a b, g (a + b) = g a + g b)
    (f₁ f₂ : (Fin (k + 1) → ℝ) → E) :
    x4Ext g (f₁ + f₂) = x4Ext g f₁ + x4Ext g f₂ := by
  funext y
  simp only [x4Ext, Pi.add_apply]
  split_ifs <;> simp [hg]

theorem X4_ext_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {g : E → E}
    (hg : ∀ (c : ℝ) a, g (c • a) = c • g a) (c : ℝ) (f : (Fin (k + 1) → ℝ) → E) :
    x4Ext g (c • f) = c • x4Ext g f := by
  funext y
  simp only [x4Ext, Pi.smul_apply]
  split_ifs <;> simp [hg]

/-- The extension respects a.e. equality on `H⁺`. -/
theorem X4_ext_congr (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H) {E : Type*} [Zero E] (g : E → E)
    {f₁ f₂ : (Fin (k + 1) → ℝ) → E}
    (h : f₁ =ᵐ[volume.restrict ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) :
      Set (Fin (k + 1) → ℝ))] f₂) :
    x4Ext g f₁ =ᵐ[volume.restrict (H : Set (Fin (k + 1) → ℝ))] x4Ext g f₂ := by
  refine (X4_ae_split H hH).2 ⟨?_, ?_⟩
  · filter_upwards [h, ae_restrict_mem (X4_measurableSet_Hp H)] with y hy hm
    rw [X4_ext_of_pos g f₁ (X4_mem_Hp.1 hm).2, X4_ext_of_pos g f₂ (X4_mem_Hp.1 hm).2, hy]
  · filter_upwards [h, ae_restrict_mem (X4_measurableSet_Hp H)] with y hy hm
    rw [X4_ext_reflect_of_pos g f₁ (X4_mem_Hp.1 hm).2,
      X4_ext_reflect_of_pos g f₂ (X4_mem_Hp.1 hm).2, hy]

theorem X4_stronglyMeasurable_ext {E : Type*} [NormedAddCommGroup E] {g : E → E}
    (hg : Continuous g) {f : (Fin (k + 1) → ℝ) → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable (x4Ext g f) := by
  have hR : Measurable (reflectLast : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) :=
    X4_continuous_reflectLast.measurable
  have hlast : Measurable fun y : Fin (k + 1) → ℝ => y (Fin.last k) := measurable_pi_apply _
  exact StronglyMeasurable.ite (measurableSet_lt measurable_const hlast) hf
    (StronglyMeasurable.ite (measurableSet_lt hlast measurable_const)
      (hg.comp_stronglyMeasurable (hf.comp_measurable hR)) stronglyMeasurable_const)

/-- `∫_H ‖Ef‖^q = 2 ∫_{H⁺} ‖f‖^q` when the twist preserves norms. -/
theorem X4_lintegral_ext (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H) {E : Type*} [NormedAddCommGroup E]
    {g : E → E} (hg : ∀ a, ‖g a‖ = ‖a‖) (f : (Fin (k + 1) → ℝ) → E) (q : ℝ) :
    ∫⁻ y in (H : Set (Fin (k + 1) → ℝ)), ‖x4Ext g f y‖ₑ ^ q =
      2 * ∫⁻ y in ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) :
        Set (Fin (k + 1) → ℝ)), ‖f y‖ₑ ^ q := by
  rw [X4_lintegral_split H hH, two_mul]
  congr 1
  · refine setLIntegral_congr_fun (X4_measurableSet_Hp H) fun y hy => ?_
    rw [X4_ext_of_pos g f (X4_mem_Hp.1 hy).2]
  · refine setLIntegral_congr_fun (X4_measurableSet_Hp H) fun y hy => ?_
    rw [X4_ext_reflect_of_pos g f (X4_mem_Hp.1 hy).2, ← ofReal_norm, ← ofReal_norm, hg]

/-- `‖Ef‖_{Lʳ(H)} = 2^(1/r) ‖f‖_{Lʳ(H⁺)}` when the twist preserves norms. -/
theorem X4_eLpNorm_ext (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H) {E : Type*} [NormedAddCommGroup E]
    {g : E → E} (hgc : Continuous g) (hg : ∀ a, ‖g a‖ = ‖a‖) {f : (Fin (k + 1) → ℝ) → E}
    (hf : StronglyMeasurable f) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (x4Ext g f) (ENNReal.ofReal r) (volume.restrict (H : Set (Fin (k + 1) → ℝ))) =
      2 ^ (1 / r) * eLpNorm f (ENNReal.ofReal r)
        (volume.restrict ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) :
          Set (Fin (k + 1) → ℝ))) := by
  have hp0 : ENNReal.ofReal r ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have hrr : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal (by linarith)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (X4_stronglyMeasurable_ext hgc hf).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable, hrr,
    X4_lintegral_ext H hH hg, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

theorem X4_memLp_ext (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H) {E : Type*} [NormedAddCommGroup E]
    {g : E → E} (hgc : Continuous g) (hg : ∀ a, ‖g a‖ = ‖a‖) {f : (Fin (k + 1) → ℝ) → E}
    (hfs : StronglyMeasurable f) {r : ℝ} (hr : 1 ≤ r)
    (hf : MemLp f (ENNReal.ofReal r) (volume.restrict ((H ⊓ upperHalfSpace k :
      TopologicalSpace.Opens _) : Set (Fin (k + 1) → ℝ)))) :
    MemLp (x4Ext g f) (ENNReal.ofReal r) (volume.restrict (H : Set (Fin (k + 1) → ℝ))) := by
  rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 (by linarith)),
    X4_eLpNorm_ext H hH hgc hg hfs hr]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp))
    hf.eLpNorm_lt_top

/-- The reflection of a gradient vector: its normal component reversed. -/
noncomputable def x4ReflE (k : ℕ) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (reflectLast (WithLp.ofLp v))

theorem X4_reflE_apply (v : EuclideanSpace ℝ (Fin (k + 1))) (j : Fin (k + 1)) :
    x4ReflE k v j = if j = Fin.last k then -v j else v j := by
  simp only [x4ReflE, PiLp.toLp_apply, X4_reflectLast_apply]

theorem X4_norm_reflE (v : EuclideanSpace ℝ (Fin (k + 1))) : ‖x4ReflE k v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [X4_reflE_apply]
  split_ifs <;> simp

theorem X4_continuous_reflE : Continuous (x4ReflE k) := by
  unfold x4ReflE
  exact (PiLp.continuous_toLp ..).comp (X4_continuous_reflectLast.comp (PiLp.continuous_ofLp ..))

theorem X4_reflE_add (a b : EuclideanSpace ℝ (Fin (k + 1))) :
    x4ReflE k (a + b) = x4ReflE k a + x4ReflE k b := by
  simp only [x4ReflE, WithLp.ofLp_add, ← X4_reflL_apply, map_add, WithLp.toLp_add]

theorem X4_reflE_smul (c : ℝ) (a : EuclideanSpace ℝ (Fin (k + 1))) :
    x4ReflE k (c • a) = c • x4ReflE k a := by
  simp only [x4ReflE, WithLp.ofLp_smul, ← X4_reflL_apply, map_smul, WithLp.toLp_smul]

/-- An `Lʳ` function times a continuous function with compact support is integrable. -/
theorem X4_integrable_mul {A : Set (Fin (k + 1) → ℝ)} {r : ℝ} (hr : 1 ≤ r)
    {f : (Fin (k + 1) → ℝ) → ℝ} (hf : MemLp f (ENNReal.ofReal r) (volume.restrict A))
    {h : (Fin (k + 1) → ℝ) → ℝ} (hc : Continuous h) (hs : HasCompactSupport h) :
    Integrable (fun x => f x * h x) (volume.restrict A) := by
  have hK : IsCompact (tsupport h) := hs
  have : IsFiniteMeasure ((volume.restrict A).restrict (tsupport h)) :=
    isFiniteMeasure_restrict.2 ((Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top).ne
  have hfi : IntegrableOn f (tsupport h) (volume.restrict A) :=
    (hf.restrict (tsupport h)).integrable (ENNReal.one_le_ofReal.2 hr)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero
    (hfi.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hC)) fun x hx => ?_
  simp [image_eq_zero_of_notMem_tsupport hx]

/-- The smooth step `η(s)`: `0` for `s ≤ 1` and `1` for `s ≥ 2`. -/
noncomputable def x4Eta (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

theorem X4_eta_contDiff : ContDiff ℝ ∞ x4Eta :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem X4_eta_zero {s : ℝ} (hs : s ≤ 1) : x4Eta s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem X4_eta_one {s : ℝ} (hs : 2 ≤ s) : x4Eta s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem X4_abs_eta_le (s : ℝ) : |x4Eta s| ≤ 1 := by
  unfold x4Eta
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem X4_deriv_eta_of_two_lt {s : ℝ} (hs : 2 < s) : deriv x4Eta s = 0 := by
  have h : x4Eta =ᶠ[𝓝 s] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds hs] with t ht using X4_eta_one (le_of_lt ht)
  rw [h.deriv_eq, deriv_const]

theorem X4_deriv_eta_of_lt_one {s : ℝ} (hs : s < 1) : deriv x4Eta s = 0 := by
  have h : x4Eta =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hs] with t ht using X4_eta_zero (le_of_lt ht)
  rw [h.deriv_eq, deriv_const]

theorem X4_deriv_eta_bound : ∃ M, ∀ s, |deriv x4Eta s| ≤ M := by
  have hc : Continuous (deriv x4Eta) := X4_eta_contDiff.continuous_deriv (by simp)
  have hs : HasCompactSupport (deriv x4Eta) := by
    refine HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (1 : ℝ) 2)) fun s hs => ?_
    rcases lt_or_ge s 1 with h | h
    · exact X4_deriv_eta_of_lt_one h
    · exact X4_deriv_eta_of_two_lt (lt_of_not_ge fun h' => hs ⟨h, h'⟩)
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  exact ⟨M, fun s => by simpa [Real.norm_eq_abs] using hM s⟩

theorem X4_hasFDerivAt_chi (c : ℝ) (y : Fin (k + 1) → ℝ) :
    HasFDerivAt (fun y : Fin (k + 1) → ℝ => x4Eta (c * y (Fin.last k)))
      (deriv x4Eta (c * y (Fin.last k)) •
        (c • (ContinuousLinearMap.proj (Fin.last k) : (Fin (k + 1) → ℝ) →L[ℝ] ℝ))) y := by
  have h1 : HasFDerivAt (fun y : Fin (k + 1) → ℝ => c * y (Fin.last k))
      (c • (ContinuousLinearMap.proj (Fin.last k) : (Fin (k + 1) → ℝ) →L[ℝ] ℝ)) y :=
    (ContinuousLinearMap.proj (Fin.last k) : (Fin (k + 1) → ℝ) →L[ℝ] ℝ).hasFDerivAt.const_mul c
  exact ((X4_eta_contDiff.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt y h1

/-- Cut-off argument: the weak gradient identity on `H⁺` extends to smooth `ψ` with compact
support in `H` (not only in `H⁺`), provided `ψ` vanishes on the face when `i` is the normal
direction. Multiply `ψ` by `η((m + 1) t)` and let `m → ∞` (dominated convergence); in the normal
direction the derivative of the cut-off is `O(m)` on `{t ≤ 2/(m + 1)}`, where `|ψ| = O(t)`. -/
theorem X4_identity_cutoff (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) {r : ℝ} (hr : 1 ≤ r)
    {u : (Fin (k + 1) → ℝ) → ℝ} {Gf : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)} (i : Fin (k + 1))
    (hu : MemLp u (ENNReal.ofReal r) (volume.restrict ((H ⊓ upperHalfSpace k :
      TopologicalSpace.Opens _) : Set (Fin (k + 1) → ℝ))))
    (hG : MemLp (fun x => Gf x i) (ENNReal.ofReal r) (volume.restrict ((H ⊓ upperHalfSpace k :
      TopologicalSpace.Opens _) : Set (Fin (k + 1) → ℝ))))
    (hw : HasWeakGradient (H ⊓ upperHalfSpace k) u Gf)
    {ψ : (Fin (k + 1) → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ (H : Set (Fin (k + 1) → ℝ)))
    (hface : i = Fin.last k → ∀ y : Fin (k + 1) → ℝ, y (Fin.last k) = 0 → ψ y = 0) :
    ∫ x in ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) : Set (Fin (k + 1) → ℝ)),
        u x * fderiv ℝ ψ x (Pi.single i 1) =
      -∫ x in ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) : Set (Fin (k + 1) → ℝ)),
        Gf x i * ψ x := by
  set Hp : Set (Fin (k + 1) → ℝ) :=
    ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) : Set (Fin (k + 1) → ℝ)) with hHp
  have hHpm : MeasurableSet Hp := X4_measurableSet_Hp H
  have hK : IsCompact (tsupport ψ) := hc
  have hKm : MeasurableSet (tsupport ψ) := (isClosed_tsupport ψ).measurableSet
  have hfin : IsFiniteMeasure ((volume.restrict Hp).restrict (tsupport ψ)) :=
    isFiniteMeasure_restrict.2 ((Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top).ne
  have huK : IntegrableOn u (tsupport ψ) (volume.restrict Hp) :=
    (hu.restrict (tsupport ψ)).integrable (ENNReal.one_le_ofReal.2 hr)
  have hGK : IntegrableOn (fun x => Gf x i) (tsupport ψ) (volume.restrict Hp) :=
    (hG.restrict (tsupport ψ)).integrable (ENNReal.one_le_ofReal.2 hr)
  obtain ⟨M, hM⟩ := X4_deriv_eta_bound
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hψ (by simp)
  have hL0 : (0 : ℝ) ≤ L := L.val_nonneg
  have hdc : Continuous fun x => fderiv ℝ ψ x (Pi.single i 1) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C₁, hC₁⟩ := (hc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)).exists_bound_of_continuous hdc
  obtain ⟨C₂, hC₂⟩ := hc.exists_bound_of_continuous hψ.continuous
  -- the Lipschitz bound near the face, in the normal direction
  have hψface : i = Fin.last k → ∀ x : Fin (k + 1) → ℝ, |ψ x| ≤ L * |x (Fin.last k)| := by
    intro hi x
    have h0 : ψ (Function.update x (Fin.last k) 0) = 0 := hface hi _ (by simp)
    have hd : dist x (Function.update x (Fin.last k) 0) ≤ |x (Fin.last k)| := by
      refine (dist_pi_le_iff (abs_nonneg _)).2 fun j => ?_
      by_cases hj : j = Fin.last k
      · subst hj
        simp
      · simp [hj]
    calc |ψ x| = dist (ψ x) (ψ (Function.update x (Fin.last k) 0)) := by
          rw [h0, Real.dist_eq, sub_zero]
      _ ≤ L * dist x (Function.update x (Fin.last k) 0) := hL.dist_le_mul _ _
      _ ≤ L * |x (Fin.last k)| := by gcongr
  -- the cut-offs
  have hcpos : ∀ m : ℕ, (0 : ℝ) < (m : ℝ) + 1 := fun m => by positivity
  let ψm : ℕ → (Fin (k + 1) → ℝ) → ℝ := fun m y => x4Eta (((m : ℝ) + 1) * y (Fin.last k)) * ψ y
  have hψm_smooth : ∀ m, ContDiff ℝ ∞ (ψm m) := fun m =>
    (X4_eta_contDiff.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin (k + 1) => ℝ)
        (Fin.last k)))).mul hψ
  have hψm_cs : ∀ m, HasCompactSupport (ψm m) := fun m => hc.mul_left
  have hψm_ts : ∀ m, tsupport (ψm m) ⊆ Hp := by
    intro m y hy
    have hχs : tsupport (fun y : Fin (k + 1) → ℝ => x4Eta (((m : ℝ) + 1) * y (Fin.last k))) ⊆
        {y | 1 ≤ ((m : ℝ) + 1) * y (Fin.last k)} := by
      refine closure_minimal (fun y hy => ?_)
        (isClosed_le continuous_const (continuous_const.mul (continuous_apply _)))
      by_contra h
      exact hy (X4_eta_zero (le_of_lt (lt_of_not_ge h)))
    have h1 := hχs (tsupport_mul_subset_left hy)
    have h2 := hs (tsupport_mul_subset_right hy)
    refine X4_mem_Hp.2 ⟨h2, ?_⟩
    simp only [Set.mem_ofPred_eq] at h1
    by_contra h
    nlinarith [hcpos m]
  have hψmd : ∀ m y, fderiv ℝ (ψm m) y (Pi.single i 1) =
      x4Eta (((m : ℝ) + 1) * y (Fin.last k)) * fderiv ℝ ψ y (Pi.single i 1) +
        ψ y * (deriv x4Eta (((m : ℝ) + 1) * y (Fin.last k)) *
          (((m : ℝ) + 1) * (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) (Fin.last k))) := by
    intro m y
    have h := (X4_hasFDerivAt_chi ((m : ℝ) + 1) y).mul
      ((hψ.differentiable (by simp) y).hasFDerivAt)
    rw [show ψm m = (fun y : Fin (k + 1) → ℝ => x4Eta (((m : ℝ) + 1) * y (Fin.last k))) * ψ
      from rfl, h.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  -- the identity for each cut-off test
  have hwm : ∀ m, ∫ x in Hp, u x * fderiv ℝ (ψm m) x (Pi.single i 1) =
      -∫ x in Hp, Gf x i * ψm m x := fun m =>
    (hw i (ψm m) (hψm_smooth m) (hψm_cs m) (hψm_ts m)).2.2
  -- limit of the left side
  have hA : Tendsto (fun m : ℕ => ∫ x in Hp, u x * fderiv ℝ (ψm m) x (Pi.single i 1)) atTop
      (𝓝 (∫ x in Hp, u x * fderiv ℝ ψ x (Pi.single i 1))) := by
    refine tendsto_integral_of_dominated_convergence
      ((tsupport ψ).indicator fun x => (C₁ + 2 * L * M) * ‖u x‖) (fun m => ?_) ?_ (fun m => ?_) ?_
    · exact hu.aestronglyMeasurable.mul
        (((hψm_smooth m).continuous_fderiv (by simp)).clm_apply
            continuous_const).aestronglyMeasurable
    · exact (integrable_indicator_iff hKm).2 (huK.norm.const_mul _)
    · filter_upwards [ae_restrict_mem hHpm] with x hx
      have ht : 0 < x (Fin.last k) := (X4_mem_Hp.1 hx).2
      by_cases hxK : x ∈ tsupport ψ
      · rw [Set.indicator_of_mem hxK, hψmd, norm_mul, mul_comm _ ‖u x‖]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          calc |x4Eta (((m : ℝ) + 1) * x (Fin.last k))| * |fderiv ℝ ψ x (Pi.single i 1)|
              ≤ 1 * C₁ := mul_le_mul (X4_abs_eta_le _)
                (by simpa [Real.norm_eq_abs] using hC₁ x) (abs_nonneg _) zero_le_one
            _ = C₁ := one_mul _
        · by_cases hi : i = Fin.last k
          · subst hi
            rw [Pi.single_eq_same, mul_one]
            by_cases hct : 2 < ((m : ℝ) + 1) * x (Fin.last k)
            · rw [X4_deriv_eta_of_two_lt hct]
              simp only [zero_mul, mul_zero, abs_zero]
              positivity
            · rw [not_lt] at hct
              have h1 := hψface rfl x
              rw [abs_of_pos ht] at h1
              rw [abs_mul, abs_mul, abs_of_pos (hcpos m)]
              calc |ψ x| * (|deriv x4Eta (((m : ℝ) + 1) * x (Fin.last k))| * ((m : ℝ) + 1))
                  ≤ (L * x (Fin.last k)) * (M * ((m : ℝ) + 1)) := by
                    gcongr
                    exact hM _
                _ = L * M * (((m : ℝ) + 1) * x (Fin.last k)) := by ring
                _ ≤ L * M * 2 := by gcongr
                _ = 2 * L * M := by ring
          · rw [Pi.single_eq_of_ne' hi]
            simp only [mul_zero, abs_zero]
            positivity
      · rw [Set.indicator_of_notMem hxK, hψmd, image_eq_zero_of_notMem_tsupport hxK,
          fderiv_of_notMem_tsupport ℝ hxK]
        simp
    · filter_upwards [ae_restrict_mem hHpm] with x hx
      have ht : 0 < x (Fin.last k) := (X4_mem_Hp.1 hx).2
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / x (Fin.last k))
      refine tendsto_const_nhds.congr' ?_
      rw [EventuallyEq, eventually_atTop]
      refine ⟨N, fun m hm => ?_⟩
      have hct : 2 < ((m : ℝ) + 1) * x (Fin.last k) := by
        have h1 : (N : ℝ) ≤ m := by exact_mod_cast hm
        rw [div_lt_iff₀ ht] at hN
        nlinarith
      rw [hψmd, X4_eta_one hct.le, X4_deriv_eta_of_two_lt hct]
      ring
  -- limit of the right side
  have hB : Tendsto (fun m : ℕ => ∫ x in Hp, Gf x i * ψm m x) atTop
      (𝓝 (∫ x in Hp, Gf x i * ψ x)) := by
    refine tendsto_integral_of_dominated_convergence
      ((tsupport ψ).indicator fun x => C₂ * ‖Gf x i‖) (fun m => ?_) ?_ (fun m => ?_) ?_
    · exact hG.aestronglyMeasurable.mul (hψm_smooth m).continuous.aestronglyMeasurable
    · exact (integrable_indicator_iff hKm).2 (hGK.norm.const_mul _)
    · filter_upwards with x
      by_cases hxK : x ∈ tsupport ψ
      · rw [Set.indicator_of_mem hxK, norm_mul, mul_comm C₂]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [norm_mul]
        calc ‖x4Eta (((m : ℝ) + 1) * x (Fin.last k))‖ * ‖ψ x‖ ≤ 1 * C₂ :=
              mul_le_mul (by simpa [Real.norm_eq_abs] using X4_abs_eta_le _) (hC₂ x)
                (norm_nonneg _) zero_le_one
          _ = C₂ := one_mul _
      · rw [Set.indicator_of_notMem hxK]
        simp [ψm, image_eq_zero_of_notMem_tsupport hxK]
    · filter_upwards [ae_restrict_mem hHpm] with x hx
      have ht : 0 < x (Fin.last k) := (X4_mem_Hp.1 hx).2
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / x (Fin.last k))
      refine tendsto_const_nhds.congr' ?_
      rw [EventuallyEq, eventually_atTop]
      refine ⟨N, fun m hm => ?_⟩
      have hct : 2 < ((m : ℝ) + 1) * x (Fin.last k) := by
        have h1 : (N : ℝ) ≤ m := by exact_mod_cast hm
        rw [div_lt_iff₀ ht] at hN
        nlinarith
      simp only [ψm, X4_eta_one hct.le, one_mul]
  exact tendsto_nhds_unique hA (hB.neg.congr fun m => (hwm m).symm)

/-- `R e_i = σ_i e_i`, with `σ_i = -1` in the normal direction and `1` otherwise. -/
theorem X4_reflectLast_single (i : Fin (k + 1)) :
    reflectLast (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) =
      (if i = Fin.last k then (-1 : ℝ) else 1) • (Pi.single i 1 : Fin (k + 1) → ℝ) := by
  funext j
  rw [X4_reflectLast_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hj : j = i
  · subst hj
    split_ifs <;> simp
  · simp [hj]

/-- The reflection `R` as a homeomorphism. -/
noncomputable def x4ReflHomeo (k : ℕ) : (Fin (k + 1) → ℝ) ≃ₜ (Fin (k + 1) → ℝ) where
  toFun := reflectLast
  invFun := reflectLast
  left_inv := X4_reflectLast_reflectLast
  right_inv := X4_reflectLast_reflectLast
  continuous_toFun := X4_continuous_reflectLast
  continuous_invFun := X4_continuous_reflectLast

theorem X4_hasCompactSupport_comp {f : (Fin (k + 1) → ℝ) → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport fun x => f (reflectLast x) :=
  hf.comp_homeomorph (x4ReflHomeo k)

theorem X4_tsupport_comp_subset (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H) {f : (Fin (k + 1) → ℝ) → ℝ}
    (hf : tsupport f ⊆ (H : Set (Fin (k + 1) → ℝ))) :
    tsupport (fun x => f (reflectLast x)) ⊆ (H : Set (Fin (k + 1) → ℝ)) := by
  have h : tsupport (fun x => f (reflectLast x)) ⊆ reflectLast ⁻¹' tsupport f :=
    closure_minimal (fun x hx => subset_closure hx)
      ((isClosed_tsupport f).preimage X4_continuous_reflectLast)
  exact h.trans (fun x hx => by rw [← hH]; exact hf hx)

/-- The even extension of a weak-gradient pair on `H⁺` is a weak-gradient pair on `H`. -/
theorem X4_hasWeakGradient_ext (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H) {r : ℝ} (hr : 1 ≤ r)
    {u : (Fin (k + 1) → ℝ) → ℝ} {G : (Fin (k + 1) → ℝ) → EuclideanSpace ℝ (Fin (k + 1))}
    (hu : MemLp u (ENNReal.ofReal r) (volume.restrict ((H ⊓ upperHalfSpace k :
      TopologicalSpace.Opens _) : Set (Fin (k + 1) → ℝ))))
    (hG : MemLp G (ENNReal.ofReal r) (volume.restrict ((H ⊓ upperHalfSpace k :
      TopologicalSpace.Opens _) : Set (Fin (k + 1) → ℝ))))
    (hw : HasWeakGradient (H ⊓ upperHalfSpace k) u (fun x i => G x i))
    (hue : MemLp (x4Ext id u) (ENNReal.ofReal r) (volume.restrict (H : Set (Fin (k + 1) → ℝ))))
    (hGe : MemLp (x4Ext (x4ReflE k) G) (ENNReal.ofReal r)
      (volume.restrict (H : Set (Fin (k + 1) → ℝ)))) :
    HasWeakGradient H (x4Ext id u) (fun x i => x4Ext (x4ReflE k) G x i) := by
  intro i φ hφ hc hs
  set Hp : Set (Fin (k + 1) → ℝ) :=
    ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) : Set (Fin (k + 1) → ℝ)) with hHp
  have hHpm : MeasurableSet Hp := X4_measurableSet_Hp H
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  set σ : ℝ := if i = Fin.last k then -1 else 1 with hσ
  have hσσ : σ * σ = 1 := by
    rw [hσ]
    split_ifs <;> norm_num
  have hci : Continuous fun v : EuclideanSpace ℝ (Fin (k + 1)) => v i :=
    (continuous_apply i).comp (PiLp.continuous_ofLp ..)
  have hGi : MemLp (fun x => G x i) (ENNReal.ofReal r) (volume.restrict Hp) :=
    hG.of_le (hci.comp_aestronglyMeasurable hG.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (G x) i)
  have hGei : MemLp (fun x => x4Ext (x4ReflE k) G x i) (ENNReal.ofReal r)
      (volume.restrict (H : Set (Fin (k + 1) → ℝ))) :=
    hGe.of_le (hci.comp_aestronglyMeasurable hGe.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x4Ext (x4ReflE k) G x) i)
  -- the test, its reflection and their derivatives
  have hdφ : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφc : HasCompactSupport fun x => fderiv ℝ φ x (Pi.single i 1) :=
    hc.fderiv_apply (𝕜 := ℝ) _
  have hdφR : Continuous fun x => fderiv ℝ φ (reflectLast x) (Pi.single i 1) :=
    hdφ.comp X4_continuous_reflectLast
  have hdφRc : HasCompactSupport fun x => fderiv ℝ φ (reflectLast x) (Pi.single i 1) :=
    X4_hasCompactSupport_comp hdφc
  have hφR : ContDiff ℝ ∞ fun x => φ (reflectLast x) := by
    rw [← X4_coe_reflL]
    exact hφ.comp (x4ReflL k).contDiff
  have hφRc : HasCompactSupport fun x => φ (reflectLast x) := X4_hasCompactSupport_comp hc
  set ψ : (Fin (k + 1) → ℝ) → ℝ := fun x => φ x + σ * φ (reflectLast x) with hψdef
  have hψ : ContDiff ℝ ∞ ψ := hφ.add (contDiff_const.mul hφR)
  have hψc : HasCompactSupport ψ := hc.add hφRc.mul_left
  have hψs : tsupport ψ ⊆ (H : Set (Fin (k + 1) → ℝ)) := by
    refine (tsupport_add _ _).trans (Set.union_subset hs ?_)
    exact tsupport_mul_subset_right.trans (X4_tsupport_comp_subset H hH hs)
  have hface : i = Fin.last k → ∀ y : Fin (k + 1) → ℝ, y (Fin.last k) = 0 → ψ y = 0 := by
    intro hi y hy
    simp only [hψdef, hσ, hi, ite_true, X4_reflectLast_of_last_eq_zero hy]
    ring
  have hψd : ∀ y, fderiv ℝ ψ y (Pi.single i 1) =
      fderiv ℝ φ y (Pi.single i 1) + fderiv ℝ φ (reflectLast y) (Pi.single i 1) := by
    intro y
    have h2 : HasFDerivAt (fun x => φ (x4ReflL k x))
        ((fderiv ℝ φ (x4ReflL k y)).comp (x4ReflL k)) y :=
      (hφd _).hasFDerivAt.comp y (x4ReflL k).hasFDerivAt
    simp only [X4_reflL_apply] at h2
    have h3 := (hφd y).hasFDerivAt.add (h2.const_mul σ)
    rw [show ψ = φ + fun y => σ * φ (reflectLast y) from rfl, h3.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, X4_reflL_apply,
      X4_reflectLast_single, ← hσ, map_smul, smul_eq_mul]
    rw [← mul_assoc, hσσ, one_mul]
  -- the identity on `H⁺` for `ψ`
  have hcut := X4_identity_cutoff H hr i hu hGi hw hψ hψc hψs hface
  have e1 : ∫ x in Hp, u x * fderiv ℝ ψ x (Pi.single i 1) =
      (∫ x in Hp, u x * fderiv ℝ φ x (Pi.single i 1)) +
        ∫ x in Hp, u x * fderiv ℝ φ (reflectLast x) (Pi.single i 1) := by
    rw [← integral_add (X4_integrable_mul hr hu hdφ hdφc) (X4_integrable_mul hr hu hdφR hdφRc)]
    congr 1
    funext x
    rw [hψd]
    ring
  have e2 : ∫ x in Hp, G x i * ψ x =
      (∫ x in Hp, G x i * φ x) + ∫ x in Hp, σ * (G x i * φ (reflectLast x)) := by
    rw [← integral_add (X4_integrable_mul hr hGi hφ.continuous hc)
      ((X4_integrable_mul hr hGi hφR.continuous hφRc).const_mul σ)]
    congr 1
    funext x
    simp only [hψdef]
    ring
  -- the four pieces on `H`
  have i1 := X4_integrable_mul hr hue hdφ hdφc
  have i2 := X4_integrable_mul hr hGei hφ.continuous hc
  refine ⟨i1, i2, ?_⟩
  rw [X4_integral_split H hH i1, X4_integral_split H hH i2]
  have hL1 : ∫ y in Hp, x4Ext id u y * fderiv ℝ φ y (Pi.single i 1) =
      ∫ y in Hp, u y * fderiv ℝ φ y (Pi.single i 1) :=
    setIntegral_congr_fun hHpm fun y hy => by rw [X4_ext_of_pos _ _ (X4_mem_Hp.1 hy).2]
  have hL2 : ∫ y in Hp, x4Ext id u (reflectLast y) * fderiv ℝ φ (reflectLast y) (Pi.single i 1) =
      ∫ y in Hp, u y * fderiv ℝ φ (reflectLast y) (Pi.single i 1) :=
    setIntegral_congr_fun hHpm fun y hy => by
      rw [X4_ext_reflect_of_pos _ _ (X4_mem_Hp.1 hy).2]
      rfl
  have hR1 : ∫ y in Hp, x4Ext (x4ReflE k) G y i * φ y = ∫ y in Hp, G y i * φ y :=
    setIntegral_congr_fun hHpm fun y hy => by rw [X4_ext_of_pos _ _ (X4_mem_Hp.1 hy).2]
  have hR2 : ∫ y in Hp, x4Ext (x4ReflE k) G (reflectLast y) i * φ (reflectLast y) =
      ∫ y in Hp, σ * (G y i * φ (reflectLast y)) :=
    setIntegral_congr_fun hHpm fun y hy => by
      simp only
      rw [X4_ext_reflect_of_pos _ _ (X4_mem_Hp.1 hy).2, X4_reflE_apply, hσ]
      split_ifs <;> ring
  rw [hL1, hL2, hR1, hR2]
  linarith [hcut, e1, e2]

variable {r : ℝ} [Fact (1 ≤ r)]

/-- The pair of `Lʳ(H)` classes of the even extensions of `w` lies in `W^{1,r}(H)`. -/
theorem X4_mem (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H)
    (w : SobolevSpace (H ⊓ upperHalfSpace k) r)
    (a : Lp ℝ (ENNReal.ofReal r) (volume.restrict (H : Set (Fin (k + 1) → ℝ))))
    (b : Lp (EuclideanSpace ℝ (Fin (k + 1))) (ENNReal.ofReal r)
      (volume.restrict (H : Set (Fin (k + 1) → ℝ))))
    (ha : ⇑a =ᵐ[volume.restrict (H : Set (Fin (k + 1) → ℝ))] x4Ext id ⇑w.value)
    (hb : ⇑b =ᵐ[volume.restrict (H : Set (Fin (k + 1) → ℝ))] x4Ext (x4ReflE k) ⇑w.grad) :
    WithLp.toLp (ENNReal.ofReal r) (a, b) ∈ sobolevSubmodule H r := by
  have hr : 1 ≤ r := Fact.out
  have hue := X4_memLp_ext H hH continuous_id (fun _ => rfl) (Lp.stronglyMeasurable w.value) hr
    (Lp.memLp w.value)
  have hGe := X4_memLp_ext H hH X4_continuous_reflE X4_norm_reflE
    (Lp.stronglyMeasurable w.grad) hr (Lp.memLp w.grad)
  have h := X4_hasWeakGradient_ext H hH hr (Lp.memLp w.value) (Lp.memLp w.grad) w.property hue hGe
  change HasWeakGradient H ⇑a (fun x i => b x i)
  refine hasWeakGradient_congr_components ha.symm (fun i => ?_) h
  filter_upwards [hb] with x hx
  rw [hx]

theorem X4_memLp_value (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H)
    (w : SobolevSpace (H ⊓ upperHalfSpace k) r) :
    MemLp (x4Ext id ⇑w.value) (ENNReal.ofReal r)
      (volume.restrict (H : Set (Fin (k + 1) → ℝ))) :=
  X4_memLp_ext H hH continuous_id (fun _ => rfl) (Lp.stronglyMeasurable w.value) Fact.out
    (Lp.memLp w.value)

theorem X4_memLp_grad (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H)
    (w : SobolevSpace (H ⊓ upperHalfSpace k) r) :
    MemLp (x4Ext (x4ReflE k) ⇑w.grad) (ENNReal.ofReal r)
      (volume.restrict (H : Set (Fin (k + 1) → ℝ))) :=
  X4_memLp_ext H hH X4_continuous_reflE X4_norm_reflE (Lp.stronglyMeasurable w.grad) Fact.out
    (Lp.memLp w.grad)

/-- Even reflection of one element. -/
noncomputable def x4S (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H) (r : ℝ) [Fact (1 ≤ r)]
    (w : SobolevSpace (H ⊓ upperHalfSpace k) r) : SobolevSpace H r :=
  ⟨WithLp.toLp (ENNReal.ofReal r)
      ((X4_memLp_value H hH w).toLp _, (X4_memLp_grad H hH w).toLp _),
    X4_mem H hH w _ _ (MemLp.coeFn_toLp (X4_memLp_value H hH w))
      (MemLp.coeFn_toLp (X4_memLp_grad H hH w))⟩

theorem X4_S_value (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H)
    (w : SobolevSpace (H ⊓ upperHalfSpace k) r) :
    (x4S H hH r w).value =ᵐ[volume.restrict (H : Set (Fin (k + 1) → ℝ))]
      x4Ext id ⇑w.value :=
  MemLp.coeFn_toLp (X4_memLp_value H hH w)

theorem X4_S_grad (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H)
    (w : SobolevSpace (H ⊓ upperHalfSpace k) r) :
    (x4S H hH r w).grad =ᵐ[volume.restrict (H : Set (Fin (k + 1) → ℝ))]
      x4Ext (x4ReflE k) ⇑w.grad :=
  MemLp.coeFn_toLp (X4_memLp_grad H hH w)

theorem X4_norm_S_value (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H)
    (w : SobolevSpace (H ⊓ upperHalfSpace k) r) :
    ‖(x4S H hH r w).value‖ = 2 ^ (1 / r) * ‖w.value‖ := by
  have hr : 1 ≤ r := Fact.out
  rw [Lp.norm_def, eLpNorm_congr_ae (X4_S_value H hH w),
    X4_eLpNorm_ext H hH continuous_id (fun _ => rfl) (Lp.stronglyMeasurable _) hr,
    ENNReal.toReal_mul, ← Lp.norm_def, ← ENNReal.toReal_rpow]
  simp

theorem X4_norm_S_grad (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H)
    (w : SobolevSpace (H ⊓ upperHalfSpace k) r) :
    ‖(x4S H hH r w).grad‖ = 2 ^ (1 / r) * ‖w.grad‖ := by
  have hr : 1 ≤ r := Fact.out
  rw [Lp.norm_def, eLpNorm_congr_ae (X4_S_grad H hH w),
    X4_eLpNorm_ext H hH X4_continuous_reflE X4_norm_reflE (Lp.stronglyMeasurable _) hr,
    ENNReal.toReal_mul, ← Lp.norm_def, ← ENNReal.toReal_rpow]
  simp

/-- The `r`-product norm of `W^{1,r}(Ω)`. -/
theorem X4_norm_eq {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (v : SobolevSpace Ω r) :
    ‖v‖ = (‖v.value‖ ^ r + ‖v.grad‖ ^ r) ^ (1 / r) := by
  have hr : 1 ≤ r := Fact.out
  have hrr : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal (by linarith)
  have hp : 0 < (ENNReal.ofReal r).toReal := by
    rw [hrr]
    linarith
  rw [show ‖v‖ = ‖(v : WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
          (volume.restrict (Ω : Set (Fin n → ℝ)))))‖ from rfl,
    WithLp.prod_norm_eq_add hp, hrr]
  rfl

theorem X4_norm_S (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H)
    (w : SobolevSpace (H ⊓ upperHalfSpace k) r) :
    ‖x4S H hH r w‖ = 2 ^ (1 / r) * ‖w‖ := by
  have hr : 1 ≤ r := Fact.out
  have hc : ((2 : ℝ) ^ (1 / r)) ^ r = 2 := by
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one]
  rw [X4_norm_eq, X4_norm_eq, X4_norm_S_value, X4_norm_S_grad,
    Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow (by positivity) (norm_nonneg _),
    hc, ← mul_add, Real.mul_rpow (by norm_num) (by positivity)]

omit [Fact (1 ≤ r)] in
theorem X4_sobolev_ext {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {a b : SobolevSpace Ω r}
    (h1 : a.value = b.value) (h2 : a.grad = b.grad) : a = b := by
  apply Subtype.ext
  have h : WithLp.ofLp (a : WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
          (volume.restrict (Ω : Set (Fin n → ℝ))))) =
      WithLp.ofLp (b : WithLp (ENNReal.ofReal r)
        (Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
          Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
            (volume.restrict (Ω : Set (Fin n → ℝ))))) :=
    Prod.ext h1 h2
  simpa using congrArg (WithLp.toLp (ENNReal.ofReal r)) h

omit [Fact (1 ≤ r)] in
theorem X4_value_add {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (a b : SobolevSpace Ω r) :
    (a + b).value = a.value + b.value :=
  rfl

omit [Fact (1 ≤ r)] in
theorem X4_grad_add {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (a b : SobolevSpace Ω r) :
    (a + b).grad = a.grad + b.grad :=
  rfl

omit [Fact (1 ≤ r)] in
theorem X4_value_smul {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (c : ℝ)
    (a : SobolevSpace Ω r) : (c • a).value = c • a.value :=
  rfl

omit [Fact (1 ≤ r)] in
theorem X4_grad_smul {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (c : ℝ)
    (a : SobolevSpace Ω r) : (c • a).grad = c • a.grad :=
  rfl

/-- Even reflection as a linear map. -/
@[expose] noncomputable def x4Linear (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H) (r : ℝ) [Fact (1 ≤ r)] :
    SobolevSpace (H ⊓ upperHalfSpace k) r →ₗ[ℝ] SobolevSpace H r where
  toFun := x4S H hH r
  map_add' w₁ w₂ := by
    apply X4_sobolev_ext
    · apply Lp.ext
      rw [X4_value_add]
      filter_upwards [X4_S_value H hH (w₁ + w₂), X4_S_value H hH w₁, X4_S_value H hH w₂,
        Lp.coeFn_add (x4S H hH r w₁).value (x4S H hH r w₂).value,
        X4_ext_congr H hH id (Lp.coeFn_add w₁.value w₂.value)] with x h h1 h2 h3 h4
      rw [h3, Pi.add_apply, h, h1, h2, X4_value_add, h4, X4_ext_add (fun _ _ => rfl)]
      rfl
    · apply Lp.ext
      rw [X4_grad_add]
      filter_upwards [X4_S_grad H hH (w₁ + w₂), X4_S_grad H hH w₁, X4_S_grad H hH w₂,
        Lp.coeFn_add (x4S H hH r w₁).grad (x4S H hH r w₂).grad,
        X4_ext_congr H hH (x4ReflE k) (Lp.coeFn_add w₁.grad w₂.grad)] with x h h1 h2 h3 h4
      rw [h3, Pi.add_apply, h, h1, h2, X4_grad_add, h4, X4_ext_add X4_reflE_add]
      rfl
  map_smul' c w := by
    apply X4_sobolev_ext
    · apply Lp.ext
      rw [RingHom.id_apply, X4_value_smul]
      filter_upwards [X4_S_value H hH (c • w), X4_S_value H hH w,
        Lp.coeFn_smul c (x4S H hH r w).value,
        X4_ext_congr H hH id (Lp.coeFn_smul c w.value)] with x h h1 h3 h4
      rw [h3, h, Pi.smul_apply, h1, X4_value_smul, h4, X4_ext_smul (fun _ _ => rfl)]
      rfl
    · apply Lp.ext
      rw [RingHom.id_apply, X4_grad_smul]
      filter_upwards [X4_S_grad H hH (c • w), X4_S_grad H hH w,
        Lp.coeFn_smul c (x4S H hH r w).grad,
        X4_ext_congr H hH (x4ReflE k) (Lp.coeFn_smul c w.grad)] with x h h1 h3 h4
      rw [h3, h, Pi.smul_apply, h1, X4_grad_smul, h4, X4_ext_smul X4_reflE_smul]
      rfl

theorem X4_linear_apply (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H)
    (w : SobolevSpace (H ⊓ upperHalfSpace k) r) : x4Linear H hH r w = x4S H hH r w :=
  rfl

theorem X4_linear_bound (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H)
    (w : SobolevSpace (H ⊓ upperHalfSpace k) r) :
    ‖x4Linear H hH r w‖ ≤ (2 : ℝ) ^ (1 / r) * ‖w‖ := by
  rw [X4_linear_apply, X4_norm_S]

end X4Helpers

/-- On every open `H` invariant under the reflection `R`, even reflection from `H⁺ = H ∩ {t > 0}`
is a real linear map `W^{1,r}(H⁺) → W^{1,r}(H)`: its value is `w` above the face and `w ∘ R`
below, its gradient is that of `w` on `H⁺` and the reflected gradient (normal component reversed)
at reflected points, and it multiplies the norm by exactly `2^(1/r)`. -/
theorem exists_evenReflection {k : ℕ} (r : ℝ) [Fact (1 ≤ r)]
    (H : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hH : reflectLast ⁻¹' (H : Set (Fin (k + 1) → ℝ)) = H) :
    ∃ S : SobolevSpace (H ⊓ upperHalfSpace k) r →L[ℝ] SobolevSpace H r,
      ∀ w : SobolevSpace (H ⊓ upperHalfSpace k) r,
        (S w).value =ᵐ[volume.restrict (H : Set (Fin (k + 1) → ℝ))]
          (fun y => if 0 < y (Fin.last k) then w.value y
            else if y (Fin.last k) < 0 then w.value (reflectLast y) else 0) ∧
        (S w).grad =ᵐ[volume.restrict ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) :
          Set (Fin (k + 1) → ℝ))] w.grad ∧
        (∀ᵐ y ∂(volume.restrict ((H ⊓ upperHalfSpace k : TopologicalSpace.Opens _) :
            Set (Fin (k + 1) → ℝ))),
          WithLp.ofLp ((S w).grad (reflectLast y)) = reflectLast (WithLp.ofLp (w.grad y))) ∧
        ‖S w‖ = (2 : ℝ) ^ (1 / r) * ‖w‖ := by
  refine ⟨(x4Linear H hH r).mkContinuous ((2 : ℝ) ^ (1 / r)) (X4_linear_bound H hH),
    fun w => ?_⟩
  rw [LinearMap.mkContinuous_apply, X4_linear_apply]
  refine ⟨X4_S_value H hH w, ?_, ?_, X4_norm_S H hH w⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (X4_Hp_subset H) (X4_S_grad H hH w),
      ae_restrict_mem (X4_measurableSet_Hp H)] with y h1 h2
    exact h1.trans (X4_ext_of_pos _ _ (X4_mem_Hp.1 h2).2)
  · filter_upwards [((X4_ae_split H hH (P := fun y => (x4S H hH r w).grad y =
        x4Ext (x4ReflE k) (⇑w.grad) y)).1 (X4_S_grad H hH w)).2,
      ae_restrict_mem (X4_measurableSet_Hp H)] with y h1 h2
    exact congrArg WithLp.ofLp (h1.trans (X4_ext_reflect_of_pos _ _ (X4_mem_Hp.1 h2).2))

end PLaplace

end
