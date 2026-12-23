/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Sequences

/-!
# Uniform evaluation by compact loads, conditional on the library
(`lem:trunc-stab#compact-loads`)

The elementary fact `eq:compact-fact`: for a norm-compact set
`𝒦 ⊂ (W^{1,p}(Ω))'`, a bounded sequence `w_m` in `W^{1,p}(Ω)` with `w_m → 0` in `Lᵖ(Ω)` and
loads `G_m ∈ 𝒦`, one has `G_m(w_m) → 0`. The theorem
`PLaplace.Paper.lem_trunc_stab.compact_loads_of_inputs` proves it from three library statements
taken as premises:

* `h_complete` — `PLaplace.completeSpace_w1p`: supplies
  the `CompleteSpace` instance on `W^{1,p}(Ω)` that `h_subseq` requires (step 1).
* `h_reflexive` — `PLaplace.reflexive_w1p`: reflexivity
  of `W^{1,p}(Ω)` for `1 < p`, the hypothesis `_hX` of `h_subseq` (step 1).
* `h_subseq` — `PLaplace.exists_weakly_convergent_subseq`: every subsequence of `w_m` has a further
  subsequence converging weakly (step 1).

Step 1 (`A15_tendsto_dual_of_value`): `w_m ⇀ 0` weakly. A weak subsequential limit `x` has
`x.value = 0` by Hahn–Banach, since `‖(w m).value‖ → 0`; then `x = 0`
(`A15_eq_zero_of_value_eq_zero`: a weak gradient of the zero function vanishes a.e., by the
fundamental lemma of the calculus of variations). Subsequences give the whole sequence.
Step 2 (`A15_tendsto_of_isCompact`): uniformity over the compact `𝒦`, by extracting a norm
convergent subsequence `G_{m_j} → L` and splitting `G_{m_j}(w_{m_j}) = (G_{m_j} - L)(w_{m_j}) +
L(w_{m_j})`.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

section A15_helpers

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]

/-- The value map `W^{1,p}(Ω) → Lᵖ(Ω)`, `w ↦ w.value`, as a continuous linear map. -/
@[expose] noncomputable def A15_valueL :
    SobolevSpace Ω p →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv (ENNReal.ofReal p) ℝ _ _).toContinuousLinearMap.comp
      (Submodule.subtypeL _))

theorem A15_valueL_apply (w : SobolevSpace Ω p) : A15_valueL w = w.value := rfl

/-- An element of `W^{1,p}(Ω)` with zero value is zero: its weak gradient vanishes a.e. -/
theorem A15_eq_zero_of_value_eq_zero (x : SobolevSpace Ω p) (hx : x.value = 0) : x = 0 := by
  have hweak : HasWeakGradient Ω (⇑(WithLp.ofLp x.1).1)
      (fun y i => (WithLp.ofLp x.1).2 y i) := x.2
  have hcomp : ∀ i : Fin n, ∀ᵐ y ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (WithLp.ofLp x.1).2 y i = 0 := by
    intro i
    have hloc : LocallyIntegrableOn (fun y => (WithLp.ofLp x.1).2 y i) (Ω : Set (Fin n → ℝ))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := by
      have hm : MemLp (fun y => (WithLp.ofLp x.1).2 y i) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ))) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp (WithLp.ofLp x.1).2
      have h1 : (1 : ENNReal) ≤ ENNReal.ofReal p := Fact.out
      exact (hm.locallyIntegrable h1).locallyIntegrableOn _
    have hzero := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
    · filter_upwards [hzero, ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
      exact hy hyΩ
    · intro φ hφ hc hs
      obtain ⟨-, -, h3⟩ := hweak i φ hφ hc hs
      have hv : ⇑(WithLp.ofLp x.1).1 =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] 0 := by
        have : (WithLp.ofLp x.1).1 = 0 := hx
        rw [this]
        exact Lp.coeFn_zero _ _ _
      have hu : (fun y => (WithLp.ofLp x.1).1 y * fderiv ℝ φ y (Pi.single i 1))
          =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun _ => (0 : ℝ) := by
        filter_upwards [hv] with y hy
        rw [hy]
        simp
      rw [integral_congr_ae hu, integral_zero] at h3
      have h4 : ∫ y in (Ω : Set (Fin n → ℝ)), (WithLp.ofLp x.1).2 y i * φ y = 0 :=
        neg_eq_zero.mp h3.symm
      simp_rw [smul_eq_mul, mul_comm (φ _)]
      exact h4
  have hg : (WithLp.ofLp x.1).2 = 0 := by
    apply Lp.ext
    have hall : ∀ᵐ y ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        ∀ i, (WithLp.ofLp x.1).2 y i = 0 := ae_all_iff.2 hcomp
    filter_upwards [hall, Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ)))] with y hy h0
    rw [h0, Pi.zero_apply, ← WithLp.ofLp_eq_zero]
    funext i
    simpa using hy i
  apply Subtype.ext
  apply WithLp.ofLp_injective (ENNReal.ofReal p)
  exact Prod.ext hx hg

/-- Step 1: a bounded sequence in `W^{1,p}(Ω)` whose values tend to `0` in `Lᵖ(Ω)` converges
weakly to `0`, given weak sequential compactness of bounded sequences. -/
theorem A15_tendsto_dual_of_value
    (hsub : ∀ z : ℕ → SobolevSpace Ω p, (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
      ∃ x : SobolevSpace Ω p, ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ ℓ : StrongDual ℝ (SobolevSpace Ω p),
          Tendsto (fun j => ℓ (z (k j))) atTop (𝓝 (ℓ x)))
    (w : ℕ → SobolevSpace Ω p) (hwb : ∃ M : ℝ, ∀ m, ‖w m‖ ≤ M)
    (hw0 : Tendsto (fun m => ‖(w m).value‖) atTop (𝓝 0))
    (ℓ : StrongDual ℝ (SobolevSpace Ω p)) :
    Tendsto (fun m => ℓ (w m)) atTop (𝓝 0) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨M, hM⟩ := hwb
  obtain ⟨x, k, hk, hx⟩ := hsub (fun j => w (ns j)) ⟨M, fun j => hM _⟩
  have hnk : Tendsto (fun j => ns (k j)) atTop atTop := hns.comp hk.tendsto_atTop
  have hval : x.value = 0 := by
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro L
    have h1 := hx (L.comp A15_valueL)
    have h2 : Tendsto (fun j => (L.comp A15_valueL) (w (ns (k j)))) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun j => ‖L‖ * ‖(w (ns (k j))).value‖)
      · intro j
        exact L.le_opNorm _
      · have := (hw0.comp hnk).const_mul ‖L‖
        rw [mul_zero] at this
        exact this
    have := tendsto_nhds_unique h1 h2
    rw [ContinuousLinearMap.comp_apply, A15_valueL_apply] at this
    exact this
  have hx0 : x = 0 := A15_eq_zero_of_value_eq_zero x hval
  refine ⟨k, ?_⟩
  have := hx ℓ
  rw [hx0, map_zero] at this
  exact this

/-- Step 2: a bounded sequence converging weakly to `0` is evaluated uniformly to `0` by loads
from a norm-compact set of functionals. -/
theorem A15_tendsto_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝒦 : Set (StrongDual ℝ E)) (h𝒦 : IsCompact 𝒦)
    (w : ℕ → E) (hwb : ∃ M : ℝ, ∀ m, ‖w m‖ ≤ M)
    (hw : ∀ ℓ : StrongDual ℝ E, Tendsto (fun m => ℓ (w m)) atTop (𝓝 0))
    (G : ℕ → StrongDual ℝ E) (hG : ∀ m, G m ∈ 𝒦) :
    Tendsto (fun m => G m (w m)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hwb
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨L, -, φ, hφ, hL⟩ := h𝒦.tendsto_subseq (fun j => hG (ns j))
  refine ⟨φ, ?_⟩
  have hnφ : Tendsto (fun j => ns (φ j)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hdiff : Tendsto (fun j => (G (ns (φ j)) - L) (w (ns (φ j)))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun j => ‖G (ns (φ j)) - L‖ * M)
    · intro j
      exact ((G (ns (φ j)) - L).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
    · have h1 : Tendsto (fun j => ‖G (ns (φ j)) - L‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 hL
      have h2 := h1.mul_const M
      rw [zero_mul] at h2
      exact h2
  have hsum := hdiff.add ((hw L).comp hnφ)
  rw [add_zero] at hsum
  refine hsum.congr (fun j => ?_)
  simp

end A15_helpers

/-- Conditional version of `lem:trunc-stab#compact-loads`: the
statement, from three library statements taken as premises. -/
theorem lem_trunc_stab.compact_loads_of_inputs
    (h_complete : ∀ {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ)
      [Fact (1 ≤ r)], CompleteSpace (SobolevSpace Ω r))
    (h_reflexive : ∀ {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ)
      [Fact (1 ≤ r)] (_hr : 1 < r),
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (SobolevSpace Ω r)))
    (h_subseq : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [CompleteSpace X] (_hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
      (z : ℕ → X) (_hz : ∃ M : ℝ, ∀ j, ‖z j‖ ≤ M),
      ∃ x : X, ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ ℓ : StrongDual ℝ X, Tendsto (fun j => ℓ (z (k j))) atTop (𝓝 (ℓ x)))
    {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (𝒦 : Set (StrongDual ℝ (SobolevSpace Ω p))) (h𝒦 : IsCompact 𝒦)
    (w : ℕ → SobolevSpace Ω p) (hwb : ∃ M : ℝ, ∀ m, ‖w m‖ ≤ M)
    (hw0 : Tendsto (fun m => ‖(w m).value‖) atTop (𝓝 0))
    (G : ℕ → StrongDual ℝ (SobolevSpace Ω p)) (hG : ∀ m, G m ∈ 𝒦) :
    Tendsto (fun m => G m (w m)) atTop (𝓝 0) := by
  -- The domain hypotheses and `p < n` are not used by this elementary fact.
  have _unused : _ ∧ _ ∧ _ ∧ _ := ⟨hΩb, hΩc, hΩL, hpn⟩
  have : CompleteSpace (SobolevSpace Ω p) := h_complete Ω p
  have hrefl := h_reflexive Ω p (by linarith)
  exact A15_tendsto_of_isCompact 𝒦 h𝒦 w hwb
    (A15_tendsto_dual_of_value (fun z hz => h_subseq hrefl z hz) w hwb hw0) G hG

end PLaplace.Paper

end
