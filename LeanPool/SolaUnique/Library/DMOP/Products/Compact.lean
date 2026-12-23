/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import LeanPool.SolaUnique.Library.DMOP.Products.Defs
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
public import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
public import LeanPool.SolaUnique.Library.Capacity.Representative.Existence
public import LeanPool.SolaUnique.Library.Capacity.Representative.Subsequence
public import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension
public import LeanPool.SolaUnique.Library.Sobolev.Product.BoundedZero
public import LeanPool.SolaUnique.Library.Sobolev.Product.Global
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Vague
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevLattice
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-!
# Compact-value products of tail solutions

For a tail solution `(u, G, U)` (`IsTail`) and a Lipschitz `h` with `tsupport h ⊆ (-M, M)`, every
essentially bounded `b ∈ W^{1,p}(Ω)` with `h(u) b ∈ W^{1,p}_0(Ω)` and every quasi continuous
version `bt` of `b` on `Ω` give integrable terms and
`∫ h'(u) b a(x,G)·G + ∫ h(u) a(x,G)·Db = ∫ h(T_M U) bt dμd` (`compactProduct_of_isTail`).

Route.
* Let `v ∈ W^{1,p}_0(Ω)` be the truncation `T_M u` of `TruncationRep` and `f` a quasi continuous
  version of `v` on `Ω` (zero extension `exists_zeroExtension` and `exists_preciseRep`,
  `DF2_exists_qcRep`); then `f = T_M U` quasi everywhere on `Ω`.
* `F := h(f) bt` is quasi continuous on `Ω` (`DF2_isQuasiContinuousOn_comp_mul`; the exceptional
  open sets of the two factors are joined by the two-set subadditivity `DF2_capacity_union_le`,
  proved with the maximum of two tests, `exists_sobolev_max`, `sobolev_energy_le_of_ae_choice`),
  and `F = h(u) b = w`
  a.e. on `Ω` since `h ∘ T_M = h` (`DF2_comp_trunc`).
* `IsTail` with the test `w`, height `M`, `r = n + 1` and partners `0, 0` (`w = 0` on both tails
  since `h = 0` off `(-M, M)`) and the version `F` gives `∫ a(x,G)·Dw = ∫ F dμd`.
* `Dw = h(v) Db + b h'(v) Dv` a.e. (`lipschitz_comp_jet`, `bounded_mul_jet`, uniqueness of weak
  gradients `DF2_grad_ae_eq`), and `Dv = 1_{|u|<M} G`, `h'(T_M u) 1_{|u|<M} = h'(u)` since
  `h' = 0` off `(-M, M)`: the integrand splits into the two target integrands.
* `IsTail` with the test `v`, partners `M, -M` (`DF2_memSobolev_const`) gives integrability of
  `a(x,G)·Dv = 1_{|u|<M} a(x,G)·G`, hence of the first integrand; the second is a difference.
* `F = h(T_M U) bt` quasi everywhere on `Ω`, hence `|μd|`-a.e. (`ae_of_qe_of_diffuse`, `μd`
  diffuse), which transfers integrability and the integral.
-/

public section

section DF2Helpers

open MeasureTheory Filter Topology Set
open scoped ContDiff NNReal ENNReal

namespace PLaplace.DMOP

variable {n : ℕ}

/-- Finite subadditivity of the capacity for two sets: the maximum of two near-optimal tests is a
test for the union. -/
theorem DF2_capacity_union_le {p : ℝ} [Fact (1 ≤ p)] (A B : Set (Fin n → ℝ)) :
    capacity p (A ∪ B) ≤ capacity p A + capacity p B := by
  have hsub : ∀ G : Set (Fin n → ℝ),
      G ⊆ ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) := fun G => by
    rw [TopologicalSpace.Opens.coe_top]
    exact Set.subset_univ G
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hS => ?_
  have hε2 : ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (half_pos hε).ne'
  have hpick : ∀ C : Set (Fin n → ℝ), capacity p C ≠ ⊤ →
      ∃ w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p,
      ∃ G : Set (Fin n → ℝ), IsOpen G ∧ C ⊆ G ∧ (∀ᵐ x ∂(volume.restrict G), 1 ≤ w.value x) ∧
        ENNReal.ofReal (‖w‖ ^ p) ≤ capacity p C + ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by
    intro C hC
    have hlt : capacity p C < capacity p C + ((ε / 2 : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.lt_add_right hC hε2
    obtain ⟨w, hw⟩ := iInf_lt_iff.1 hlt
    obtain ⟨⟨G, hGo, hCG, hG⟩, hwlt⟩ := iInf_lt_iff.1 hw
    exact ⟨w, G, hGo, hCG, hG, hwlt.le⟩
  obtain ⟨w₁, G₁, hG₁, hAG, hw₁, hE₁⟩ :=
    hpick A (lt_of_le_of_lt le_self_add hS).ne
  obtain ⟨w₂, G₂, hG₂, hBG, hw₂, hE₂⟩ :=
    hpick B (lt_of_le_of_lt le_add_self hS).ne
  obtain ⟨z, hzv, hzg⟩ := exists_sobolev_max w₁ w₂
  have hz₁ : ∀ᵐ x ∂(volume.restrict G₁), 1 ≤ z.value x := by
    filter_upwards [hw₁, ae_restrict_of_ae_restrict_of_subset (hsub G₁) hzv] with x h1 h2
    rw [h2]
    exact h1.trans (le_max_left _ _)
  have hz₂ : ∀ᵐ x ∂(volume.restrict G₂), 1 ≤ z.value x := by
    filter_upwards [hw₂, ae_restrict_of_ae_restrict_of_subset (hsub G₂) hzv] with x h1 h2
    rw [h2]
    exact h1.trans (le_max_right _ _)
  have hE : ENNReal.ofReal (‖z‖ ^ p) ≤
      ENNReal.ofReal (‖w₁‖ ^ p) + ENNReal.ofReal (‖w₂‖ ^ p) := by
    refine sobolev_energy_le_of_ae_choice ?_ hzg
    filter_upwards [hzv] with x hx
    rw [hx]
    exact max_choice _ _
  calc capacity p (A ∪ B) ≤ ENNReal.ofReal (‖z‖ ^ p) :=
        iInf₂_le z ⟨G₁ ∪ G₂, hG₁.union hG₂, Set.union_subset_union hAG hBG,
          (ae_restrict_union_iff _ _ _).2 ⟨hz₁, hz₂⟩⟩
    _ ≤ (capacity p A + ((ε / 2 : ℝ≥0) : ℝ≥0∞)) +
          (capacity p B + ((ε / 2 : ℝ≥0) : ℝ≥0∞)) := hE.trans (add_le_add hE₁ hE₂)
    _ = capacity p A + capacity p B + ε := by
        rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]

/-- If `f` and `g` are quasi continuous on `S` and `h` is continuous, then `h(f) g` is quasi
continuous on `S`. -/
theorem DF2_isQuasiContinuousOn_comp_mul {p : ℝ} [Fact (1 ≤ p)] {S : Set (Fin n → ℝ)}
    {f g : (Fin n → ℝ) → ℝ} {h : ℝ → ℝ} (hf : IsQuasiContinuousOn p S f) (hh : Continuous h)
    (hg : IsQuasiContinuousOn p S g) :
    IsQuasiContinuousOn p S (fun x => h (f x) * g x) := by
  intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := by positivity
  obtain ⟨Gf, hGfo, hGfc, hfc⟩ := hf _ hε2
  obtain ⟨Gg, hGgo, hGgc, hgc⟩ := hg _ hε2
  refine ⟨Gf ∪ Gg, hGfo.union hGgo, ?_, ?_⟩
  · calc capacity p (Gf ∪ Gg) ≤ capacity p Gf + capacity p Gg := DF2_capacity_union_le Gf Gg
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hGfc hGgc
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]
  · exact (hh.comp_continuousOn (hfc.mono (Set.sdiff_subset_sdiff_right Set.subset_union_left))).mul
      (hgc.mono (Set.sdiff_subset_sdiff_right Set.subset_union_right))

/-- Every `v ∈ W^{1,p}_0(Ω)` has a quasi continuous version on `Ω`: the restriction of a quasi
continuous representative of its zero extension. -/
theorem DF2_exists_qcRep (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (v : SobolevSpace Ω p)
    (hv : v ∈ zeroTraceSubspace Ω p) :
    ∃ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) f ∧
      f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value := by
  obtain ⟨Z, hZ⟩ := exists_zeroExtension Ω p
  obtain ⟨f, -, ⟨hfq, hfae⟩, -⟩ := Capacity.exists_preciseRep hn hp (Z ⟨v, hv⟩)
  refine ⟨f, fun ε hε => ?_, ?_⟩
  · obtain ⟨G, hG, hc, hcont⟩ := hfq ε hε
    exact ⟨G, hG, hc, hcont.mono (Set.sdiff_subset_sdiff_left (Set.subset_univ _))⟩
  · have h1 : f =ᵐ[volume] (Ω : Set (Fin n → ℝ)).indicator v.value :=
      hfae.trans (hZ ⟨v, hv⟩).1
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [hx, Set.indicator_of_mem hxΩ]

/-- An element of `W^{1,p}(Ω)` as a function-level jet. -/
theorem DF2_memSobolev {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 ≤ p) (w : SobolevSpace Ω p) :
    MemSobolev Ω p hp (⇑w.value) (fun x => WithLp.ofLp (w.grad x)) :=
  ⟨Lp.memLp _, (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp w.grad, w.2⟩

/-- The zero function is in `W^{1,r}(Ω)` with gradient `0`. -/
theorem DF2_memSobolev_zero (Ω : TopologicalSpace.Opens (Fin n → ℝ)) {r : ℝ} (hr : 1 ≤ r) :
    MemSobolev Ω r hr 0 0 := by
  refine ⟨MemLp.zero, MemLp.zero, fun i φ _ _ _ => ?_⟩
  simp

/-- On a bounded open set, a constant is in `W^{1,r}(Ω)` with gradient `0`. -/
theorem DF2_memSobolev_const {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {r : ℝ} (hr : 1 ≤ r) (c : ℝ) :
    MemSobolev Ω r hr (fun _ => c) 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  refine ⟨memLp_const c, MemLp.zero, fun i φ hφ hc hs => ?_⟩
  have hdφ : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun x => c * fderiv ℝ φ x (Pi.single i 1)) :=
    (continuous_const.mul hdφ).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ _).mul_left (f := fun _ => c))
  have i2 : Integrable (fun x => fderiv ℝ (fun _ : Fin n → ℝ => c) x (Pi.single i 1) * φ x) := by
    simp
  have i3 : Integrable (fun x => c * φ x) :=
    (continuous_const.mul hφ.continuous).integrable_of_hasCompactSupport
      (hc.mul_left (f := fun _ => c))
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) i2 i1 i3
    (fun x _ => differentiableAt_const c) (fun x _ => hφ.differentiable (by simp) x)
  have hz : ∀ x, x ∉ (Ω : Set (Fin n → ℝ)) → c * fderiv ℝ φ x (Pi.single i 1) = 0 := by
    intro x hx
    have hx' : x ∉ tsupport (fderiv ℝ φ) := fun h => hx (hs (tsupport_fderiv_subset ℝ h))
    rw [image_eq_zero_of_notMem_tsupport hx']
    simp
  refine ⟨i1.restrict, by simp, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz, hibp]
  simp

/-- Weak gradients on `Ω` are unique a.e. among integrable fields. -/
theorem DF2_grad_ae_eq (Ω : TopologicalSpace.Opens (Fin n → ℝ)) {u : (Fin n → ℝ) → ℝ}
    {G H : (Fin n → ℝ) → (Fin n → ℝ)} (hG : HasWeakGradient Ω u G)
    (hH : HasWeakGradient Ω u H)
    (hGi : Integrable G (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hHi : Integrable H (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    G =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] H := by
  have hcoord : ∀ i : Fin n, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), G x i = H x i := by
    intro i
    have hint : Integrable (fun x => G x i - H x i) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      ((ContinuousLinearMap.proj (R := ℝ) i).integrable_comp hGi).sub
        ((ContinuousLinearMap.proj (R := ℝ) i).integrable_comp hHi)
    have h0 := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
      (f := fun x => G x i - H x i) (IntegrableOn.locallyIntegrableOn hint) (fun g hg hc hs => by
        obtain ⟨-, h1, h2⟩ := hG i g hg hc hs
        obtain ⟨-, h1', h2'⟩ := hH i g hg hc hs
        have hz : ∀ x, x ∉ (Ω : Set (Fin n → ℝ)) → g x • (G x i - H x i) = 0 := fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_smul]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
        have he : (fun x => g x • (G x i - H x i)) = fun x => G x i * g x - H x i * g x := by
          funext x
          rw [smul_eq_mul]
          ring
        rw [he, integral_sub h1 h1']
        linarith)
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).2 h0] with x hx
    exact sub_eq_zero.1 hx
  filter_upwards [ae_all_iff.2 hcoord] with x hx
  funext i
  exact hx i

/-- A function vanishing on a neighbourhood of the complement of `(-M, M)` vanishes there. -/
theorem DF2_eq_zero_of_notMem {h : ℝ → ℝ} {M : ℝ} (hs : tsupport h ⊆ Set.Ioo (-M) M) {t : ℝ}
    (ht : t ∉ Set.Ioo (-M) M) : h t = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => ht (hs h')

/-- The derivative of such a function vanishes off `(-M, M)`. -/
theorem DF2_deriv_eq_zero_of_notMem {h : ℝ → ℝ} {M : ℝ} (hs : tsupport h ⊆ Set.Ioo (-M) M)
    {t : ℝ} (ht : t ∉ Set.Ioo (-M) M) : deriv h t = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => ht (hs (tsupport_deriv_subset h'))

/-- `h ∘ T_M = h` when `h` vanishes off `(-M, M)`. -/
theorem DF2_comp_trunc {h : ℝ → ℝ} {M : ℝ} (hM : 0 < M) (hs : tsupport h ⊆ Set.Ioo (-M) M)
    (t : ℝ) : h (trunc M hM t) = h t := by
  by_cases ht : t ∈ Set.Ioo (-M) M
  · change h (max (-M) (min t M)) = h t
    rw [min_eq_left ht.2.le, max_eq_right ht.1.le]
  · rw [DF2_eq_zero_of_notMem hs ht]
    apply DF2_eq_zero_of_notMem hs
    change max (-M) (min t M) ∉ Set.Ioo (-M) M
    simp only [Set.mem_Ioo, not_and_or, not_lt] at ht ⊢
    rcases ht with ht | ht
    · exact Or.inl (max_le le_rfl ((min_le_left _ _).trans ht))
    · exact Or.inr (le_max_of_le_right (le_min ht le_rfl))

/-- The dot product against a product gradient `α d + β (γ g)`. -/
theorem DF2_dot_split (z g d : Fin n → ℝ) (α β γ : ℝ) :
    dot z (α • d + β • (γ • g)) = γ * β * dot z g + α * dot z d := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end PLaplace.DMOP

end DF2Helpers

open MeasureTheory Filter Topology
open scoped ContDiff BoundedContinuousFunction NNReal

namespace PLaplace.DMOP

/-- For a tail solution and a Lipschitz `h` with compact support in `(-M, M)`, every bounded
`b ∈ W^{1,p}(Ω)` with `h(u) b ∈ W^{1,p}_0(Ω)` and every quasi continuous version `bt` of `b` on `Ω`
give integrable terms and `∫ h'(u) b a(x,G)·G + ∫ h(u) a(x,G)·Db = ∫ h(T_M U) bt dμd`. -/
theorem compactProduct_of_isTail {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν Λ : ℝ) (k₀ : (Fin n → ℝ) → ℝ)
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hT : IsTail hn Ω hΩ p hp a μd μp μm u G U)
    (h : ℝ → ℝ) (hlip : ∃ L : ℝ≥0, LipschitzWith L h) (M : ℝ) (hM : 0 < M)
    (hs : tsupport h ⊆ Set.Ioo (-M) M) (b : SobolevSpace Ω p)
    (hb : MemLp b.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hz : ∃ w ∈ zeroTraceSubspace Ω p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (u x) * b.value x))
    (bt : (Fin n → ℝ) → ℝ) (hbt : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) bt)
    (hbtb : bt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] b.value) :
    Integrable (fun x => deriv h (u x) * b.value x * dot (a x (G x)) (G x))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => h (u x) * dot (a x (G x)) (WithLp.ofLp (b.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      μd.Integrable (fun x => h ((max ((-M : ℝ) : EReal)
        (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) * bt x) ∧
      (∫ x in (Ω : Set (Fin n → ℝ)), deriv h (u x) * b.value x * dot (a x (G x)) (G x)) +
          ∫ x in (Ω : Set (Fin n → ℝ)), h (u x) * dot (a x (G x)) (WithLp.ofLp (b.grad x)) =
        ∫ᵛ x, h ((max ((-M : ℝ) : EReal) (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) *
          bt x ∂<•μd := by
  -- the structure conditions on `a` and `p ≤ n` are not needed here
  have _ := hpn
  have _ := ha
  have _ := hν
  have _ := hΛ
  have _ := hk₀
  have _ := hfield
  obtain ⟨⟨hum, -, -, -, htr⟩, -, htest⟩ := hT
  obtain ⟨L, hL⟩ := hlip
  obtain ⟨v, hv0, hvv, hvg, hvqe⟩ := htr M hM
  obtain ⟨w, hw0, hwv⟩ := hz
  have hn0 : 0 < n := by omega
  have hp1 : (1 : ℝ) ≤ p := hp.le
  have hpE : (1 : ENNReal) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp1
  have hΩm : MeasurableSet (Ω : Set (Fin n → ℝ)) := Ω.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  -- a quasi continuous version of the truncation `v = T_M u`
  obtain ⟨f, hfq, hff⟩ := DF2_exists_qcRep hn0 hp Ω v hv0
  have hfU := hvqe f hfq hff
  -- bounds
  have hhc : HasCompactSupport h :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport h)
      (hs.trans Set.Ioo_subset_Icc_self)
  obtain ⟨Ch, hCh⟩ := hL.continuous.bounded_above_of_compact_support hhc
  have hCb := ae_le_lpNorm_exponent_top hb
  set Cb := lpNorm (⇑b.value) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) with hCbdef
  have hCh0 : 0 ≤ Ch := (norm_nonneg _).trans (hCh 0)
  -- the quasi continuous version `F = h(f) bt` of `w`
  set F : (Fin n → ℝ) → ℝ := fun x => h (f x) * bt x with hFdef
  have hFq : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) F :=
    DF2_isQuasiContinuousOn_comp_mul hfq hL.continuous hbt
  have hFw : F =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value := by
    filter_upwards [hff, hvv, hbtb, hwv] with x h1 h2 h3 h4
    rw [h4, hFdef]
    change h (f x) * bt x = h (u x) * b.value x
    rw [h1, h2, h3, DF2_comp_trunc hM hs]
  have hw_bdd : MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _) (Ch * Cb) ?_
    filter_upwards [hwv, hCb] with x h1 h2
    rw [h1, norm_mul]
    exact mul_le_mul (hCh _) h2 (norm_nonneg _) hCh0
  -- the tail identity for `w`, with partners `0`
  have hr : (n : ℝ) < n + 1 := by linarith
  obtain ⟨hint, hμF, -, -, heq⟩ := htest w hw0 hw_bdd M ((n : ℝ) + 1) 0 0 hM hr
    ⟨0, DF2_memSobolev_zero Ω _⟩ ⟨0, DF2_memSobolev_zero Ω _⟩ MemLp.zero MemLp.zero
    continuous_zero.continuousOn continuous_zero.continuousOn
    (by
      filter_upwards [hwv] with x hx hux
      rw [hx, DF2_eq_zero_of_notMem hs (fun h' => (not_lt.2 hux.le) h'.2), zero_mul, Pi.zero_apply])
    (by
      filter_upwards [hwv] with x hx hux
      rw [hx, DF2_eq_zero_of_notMem hs (fun h' => (not_lt.2 hux.le) h'.1), zero_mul, Pi.zero_apply])
    F hFq hFw
  simp only [Pi.zero_apply, integral_zero, add_zero, sub_zero] at heq
  -- the tail identity for `v`, with partners `M` and `-M`: integrability of `a(x,G)·Dv`
  have hv_bdd : MemLp v.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _) M ?_
    filter_upwards [hvv] with x hx
    rw [hx, Real.norm_eq_abs, abs_le]
    change -M ≤ max (-M) (min (u x) M) ∧ max (-M) (min (u x) M) ≤ M
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  obtain ⟨hintv, -, -, -, -⟩ := htest v hv0 hv_bdd M ((n : ℝ) + 1) (fun _ => M) (fun _ => -M)
    hM hr ⟨0, DF2_memSobolev_const hΩ _ M⟩ ⟨0, DF2_memSobolev_const hΩ _ (-M)⟩
    (memLp_const _) (memLp_const _) continuousOn_const continuousOn_const
    (by
      filter_upwards [hvv] with x hx hux
      rw [hx]
      change max (-M) (min (u x) M) = M
      rw [min_eq_right hux.le, max_eq_right (by linarith)])
    (by
      filter_upwards [hvv] with x hx hux
      rw [hx]
      change max (-M) (min (u x) M) = -M
      rw [min_eq_left (by linarith), max_eq_left hux.le])
    f hfq hff
  -- integrability of the first integrand
  have hdh : ∀ t, ‖deriv h t‖ ≤ L := fun t => norm_deriv_le_of_lipschitz hL
  have hI1 : Integrable (fun x => deriv h (u x) * b.value x * dot (a x (G x)) (G x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have hm : AEStronglyMeasurable (fun x => deriv h (u x) * b.value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      ((measurable_deriv h).comp_aemeasurable hum).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)
    refine (hintv.bdd_mul hm (c := L * Cb) ?_).congr ?_
    · filter_upwards [hCb] with x hx
      rw [norm_mul]
      exact mul_le_mul (hdh _) hx (norm_nonneg _) L.coe_nonneg
    · filter_upwards [hvg] with x hx
      rw [hx]
      by_cases hux : |u x| < M
      · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < M} from hux)]
      · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < M} from hux),
          DF2_deriv_eq_zero_of_notMem hs (fun h' => hux (abs_lt.2 h'))]
        simp
  -- the gradient of `w`
  have hvS := DF2_memSobolev hp1 v
  have hbS := DF2_memSobolev hp1 b
  have hwS := DF2_memSobolev hp1 w
  have hhv : MemLp (h ∘ ⇑v.value) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    MemLp.of_bound (hL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) Ch
      (Eventually.of_forall fun x => hCh _)
  have hhb : MemLp (h ∘ ⇑v.value) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (hL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) Ch
      (Eventually.of_forall fun x => hCh _)
  have hhS := lipschitz_comp_jet hp1 hvS hL hhv
  have hprod := (bounded_mul_jet hp1 hhS hbS hhb hb).1
  have hwg : HasWeakGradient Ω (fun x => (h ∘ ⇑v.value) x * b.value x)
      (fun x => WithLp.ofLp (w.grad x)) := by
    refine hasWeakGradient_congr_of_aeEq hwS.2.2 ?_ Filter.EventuallyEq.rfl
    filter_upwards [hwv, hvv] with x h1 h2
    rw [h1, Function.comp_apply, h2, DF2_comp_trunc hM hs]
  have hgrad := DF2_grad_ae_eq Ω hwg hprod.2.2 (hwS.2.1.integrable hpE)
    (hprod.2.1.integrable hpE)
  have hsplit : (fun x => dot (a x (G x)) (WithLp.ofLp (w.grad x)))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => deriv h (u x) * b.value x * dot (a x (G x)) (G x) +
        h (u x) * dot (a x (G x)) (WithLp.ofLp (b.grad x)) := by
    filter_upwards [hgrad, hvv, hvg] with x h1 h2 h3
    rw [h1, Function.comp_apply, h3, h2, DF2_comp_trunc hM hs, DF2_dot_split]
    by_cases hux : |u x| < M
    · have ht : trunc M hM (u x) = u x := by
        change max (-M) (min (u x) M) = u x
        rw [min_eq_left (abs_lt.1 hux).2.le, max_eq_right (abs_lt.1 hux).1.le]
      rw [Set.indicator_of_mem (show x ∈ {x | |u x| < M} from hux), ht]
    · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < M} from hux),
        DF2_deriv_eq_zero_of_notMem hs (fun h' => hux (abs_lt.2 h'))]
      simp [dot]
  have hI2 : Integrable (fun x => h (u x) * dot (a x (G x)) (WithLp.ofLp (b.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine (hint.sub hI1).congr ?_
    filter_upwards [hsplit] with x hx
    rw [Pi.sub_apply, hx]
    ring
  -- from quasi everywhere on `Ω` to `|μd|`-a.e.
  have hvar : μd.variation = μd.totalVariation :=
    (SignedMeasure.totalVariation_eq_variation μd).symm
  have hae : (fun x : ↥(Problem.dirichlet.carrier Ω) => F x) =ᵐ[μd.variation]
      fun x => h ((max ((-M : ℝ) : EReal) (min (M : EReal) (U (x : Fin n → ℝ)))).toReal) *
        bt x := by
    have hset : Subtype.val '' {x : ↥(Problem.dirichlet.carrier Ω) |
        ¬ f x = (max ((-M : ℝ) : EReal) (min (M : EReal) (U (x : Fin n → ℝ)))).toReal} =
        {y | y ∈ (Ω : Set (Fin n → ℝ)) ∧
          ¬ f y = (max ((-M : ℝ) : EReal) (min (M : EReal) (U y))).toReal} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, hx⟩
      · rintro ⟨hy, hne⟩
        exact ⟨⟨y, hy⟩, hne, rfl⟩
    have hq : IsPolar p (Subtype.val '' {x : ↥(Problem.dirichlet.carrier Ω) |
        ¬ f x = (max ((-M : ℝ) : EReal) (min (M : EReal) (U (x : Fin n → ℝ)))).toReal}) := by
      rw [hset]
      exact hfU
    have hae0 := Capacity.ae_of_qe_of_diffuse hp (Problem.dirichlet.carrier Ω) hΩm hd.2.1 hq
    rw [hvar]
    filter_upwards [hae0] with x hx
    rw [hFdef]
    change h (f x) * bt x = _
    rw [hx]
  refine ⟨hI1, hI2, MeasureTheory.Integrable.congr hμF hae, ?_⟩
  rw [← integral_add hI1 hI2, ← integral_congr_ae hsplit, heq]
  exact VectorMeasure.integral_congr_ae hae

end PLaplace.DMOP

end
