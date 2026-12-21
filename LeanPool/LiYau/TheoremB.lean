/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Integral.Prod
public import LeanPool.LiYau.WeightedPoincare

/-!
# Theorem B(b): the quasi Bakry–Émery estimate (short times)

`TKernel` adds the inputs of Lemma `kernel-gradient` (gradients of kernel integrals): a jointly
measurable version `G_t(z,y)` of `√Γ_z(p_t(z,y))` (part (a), group B), Lemma `kernel-L2`(a) in
energy form (`kernel_ucont`, group A) and closedness of the form (`tk_closed`, group B).

* `grad_rep_cpt` (**Lemma `kernel-gradient`(b)**): Riemann sums along partitions of `supp g`
  (`exists_partition`, `riemann_diff_energy`, `grad_rep_cpt_local`);
* `grad_rep` (**Lemma `kernel-gradient`(c)**): truncation along a compact exhaustion;

* `Gk_dom`: Lemma `bounded-data`(a) for `Λt ≤ 1`:
  `G_t(z,y) ≤ √C/√t · (1 + d(z,y)/√t) p_t(z,y)` for a.e. `z`, a.e. `y`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau



/-- A finite Borel partition of a compact set into pieces of diameter `< 2δ`, with centres in
the set. -/
theorem exists_partition {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {K : Set X} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (y : Fin N → X) (A : Fin N → Set X), (∀ i, MeasurableSet (A i)) ∧
      Pairwise (Disjoint on A) ∧ (∀ i, A i ⊆ K) ∧ (∀ i, ∀ z ∈ A i, dist z (y i) < δ) ∧
      (∀ i, y i ∈ K) ∧ (⋃ i, A i) = K := by
  classical
  obtain ⟨T, hTK, hTf, hcov⟩ := finite_cover_balls_of_compact hK hδ
  set l := hTf.toFinset.toList with hl
  refine ⟨l.length, fun i => l.get i, fun i => (K ∩ ball (l.get i) δ) \
    ⋃ j : Fin l.length, ⋃ (_ : j < i), ball (l.get j) δ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hK.isClosed.measurableSet.inter measurableSet_ball).diff
      (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_ball)
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro z hzi hzj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hzj.2 (mem_iUnion₂.2 ⟨i, h, hzi.1.2⟩)
    · exact hzi.2 (mem_iUnion₂.2 ⟨j, h, hzj.1.2⟩)
  · intro i z hz; exact hz.1.1
  · intro i z hz; exact hz.1.2
  · intro i
    have h1 : l.get i ∈ hTf.toFinset.toList := List.get_mem _ _
    exact hTK (hTf.mem_toFinset.1 (Finset.mem_toList.1 h1))
  · apply subset_antisymm
    · exact iUnion_subset fun i z hz => hz.1.1
    · intro z hz
      have hex : {i : Fin l.length | z ∈ ball (l.get i) δ}.Nonempty := by
        obtain ⟨c, hcT, hzc⟩ := mem_iUnion₂.1 (hcov hz)
        have hc : c ∈ l := Finset.mem_toList.2 (hTf.mem_toFinset.2 hcT)
        obtain ⟨i, hi⟩ := List.mem_iff_get.1 hc
        exact ⟨i, by change z ∈ ball (l.get i) δ; rw [hi]; exact hzc⟩
      obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min _ hex
      refine mem_iUnion.2 ⟨i, ⟨hz, hi⟩, fun h => ?_⟩
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 h
      exact hmin j hzj hj

/-- Weighted Cauchy–Schwarz: `(Σ cᵢxᵢ)² ≤ (Σ cᵢ)(Σ cᵢxᵢ²)` for `cᵢ ≥ 0`. -/
theorem sum_mul_sq_le_weighted {ι : Type*} (s : Finset ι) (c x : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) :
    (∑ i ∈ s, c i * x i) ^ 2 ≤ (∑ i ∈ s, c i) * ∑ i ∈ s, c i * x i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (c i))
    (fun i => Real.sqrt (c i) * x i)
  have e1 : ∑ i ∈ s, Real.sqrt (c i) * (Real.sqrt (c i) * x i) = ∑ i ∈ s, c i * x i :=
    Finset.sum_congr rfl fun i hi => by rw [← mul_assoc, Real.mul_self_sqrt (hc i hi)]
  have e2 : ∑ i ∈ s, Real.sqrt (c i) ^ 2 = ∑ i ∈ s, c i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hc i hi)
  have e3 : ∑ i ∈ s, (Real.sqrt (c i) * x i) ^ 2 = ∑ i ∈ s, c i * x i ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hc i hi)]
  rw [e1, e2, e3] at h; exact h

/-- `√x ≤ c x + 1/(4c)` for `x ≥ 0`, `c > 0`. -/
theorem sqrt_le_lin {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    Real.sqrt x ≤ c * x + 1 / (4 * c) := by
  have hss : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have key : Real.sqrt x ≤ c * Real.sqrt x ^ 2 + 1 / (4 * c) := by
    have h4 : c * Real.sqrt x ^ 2 + 1 / (4 * c) - Real.sqrt x =
        (2 * c * Real.sqrt x - 1) ^ 2 / (4 * c) := by field_simp; ring
    have : 0 ≤ (2 * c * Real.sqrt x - 1) ^ 2 / (4 * c) := by positivity
    linarith
  rwa [hss] at key

/-- The inputs of Theorem B(b). -/
structure TKernel (X : Type*) [MetricSpace X] [MeasurableSpace X] extends WKernel X where
  /-- Lemma `kernel-gradient`(a): the jointly measurable version `G_t(z,y) = √Γ_z(p_t(z,y))`. -/
  Gk : ℝ → X → X → ℝ
  Gk_meas : ∀ t > 0, Measurable (Function.uncurry (Gk t))
  Gk_version : ∀ t > 0, ∀ᵐ y ∂μ, ∀ᵐ z ∂μ, Gk t z y = Real.sqrt (Γ (fun w => p t w y) z)
  /-- Lemma `kernel-L2`(a): `y ↦ p_t(·,y)` is continuous from `X` into `𝓕` (form norm), hence
  uniformly continuous on compact sets: `∫ Γ(p_t(·,y) - p_t(·,y')) dμ ≤ ε` for `d(y,y') < δ`. -/
  kernel_ucont : ∀ t > 0, ∀ K : Set X, IsCompact K → ∀ ε > 0, ∃ δ > 0, ∀ y ∈ K, ∀ y' ∈ K,
    dist y y' < δ →
      ∫⁻ z, ENNReal.ofReal (Γ (fun z => p t z y - p t z y') z) ∂μ ≤ ENNReal.ofReal ε
  /-- Closedness of the form, localized to a bounded open `U` [FOT, §1.1, §3.2]: a uniformly
  bounded sequence in `𝓕_loc(U)`, converging pointwise on `U` and Cauchy in energy on `U`,
  converges in energy on `U` to its limit, which lies in `𝓕_loc(U)`. -/
  tk_closed : ∀ U : Set X, IsOpen U → Bornology.IsBounded U → ∀ (v : ℕ → X → ℝ) (w : X → ℝ),
    (∀ n, Floc U (v n)) → (∃ C, ∀ n, ∀ z ∈ U, |v n z| ≤ C) →
    (∀ z ∈ U, Tendsto (fun n => v n z) atTop (𝓝 (w z))) →
    (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ m,
      ∫⁻ z in U, ENNReal.ofReal (Γ (fun z => v n z - v m z) z) ∂μ ≤ ENNReal.ofReal ε) →
    Floc U w ∧ Tendsto (fun n => ∫⁻ z in U, ENNReal.ofReal (Γ (fun z => w z - v n z) z) ∂μ)
      atTop (𝓝 0)

namespace TKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : TKernel X)

omit [OpensMeasurableSpace X] [ProperSpace X] [GeodesicSpace X] in
theorem Gk_nonneg {t : ℝ} (ht : 0 < t) : ∀ᵐ z ∂G.μ, ∀ᵐ y ∂G.μ, 0 ≤ G.Gk t z y := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have h1 : ∀ᵐ y ∂G.μ, ∀ᵐ z ∂G.μ, 0 ≤ G.Gk t z y := by
    filter_upwards [G.Gk_version t ht] with y hy
    filter_upwards [hy] with z hz
    rw [hz]; exact Real.sqrt_nonneg _
  have hmeas : MeasurableSet {q : X × X | 0 ≤ G.Gk t q.2 q.1} :=
    measurableSet_le measurable_const ((G.Gk_meas t ht).comp measurable_swap)
  exact (Measure.ae_ae_comm hmeas).mp h1

section KernelGradB

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- Constants lie in `𝓕_loc` with zero energy density. -/
theorem floc_zero : G.Floc univ (fun _ => (0 : ℝ)) ∧ ∀ᵐ z ∂G.μ, G.Γ (fun _ => (0 : ℝ)) z = 0 := by
  have h := G.lipschitz isOpen_univ (LipschitzWith.const (α := X) (0 : ℝ)).lipschitzOnWith
  rw [Measure.restrict_univ] at h
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2] with z hz
  exact le_antisymm (by simpa using hz) (G.Γ_nonneg _ _)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- Finite sublinearity of `√Γ` on `𝓕_loc(X)`. -/
theorem sum_sqrt_le (hsmul : ∀ (f : X → ℝ) (a : ℝ), G.Floc univ f →
      G.Floc univ (fun z => a * f z) ∧ ∀ᵐ z ∂G.μ, G.Γ (fun z => a * f z) z = a ^ 2 * G.Γ f z)
    {ι : Type*} (s : Finset ι) (f : ι → X → ℝ) (c : ι → ℝ) (hf : ∀ i ∈ s, G.Floc univ (f i)) :
    G.Floc univ (fun z => ∑ i ∈ s, c i * f i z) ∧ ∀ᵐ z ∂G.μ,
      Real.sqrt (G.Γ (fun z => ∑ i ∈ s, c i * f i z) z) ≤
        ∑ i ∈ s, |c i| * Real.sqrt (G.Γ (f i) z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    obtain ⟨h0, h0'⟩ := G.floc_zero
    refine ⟨h0, ?_⟩
    filter_upwards [h0'] with z hz
    rw [hz, Real.sqrt_zero]
  | insert a s ha ih =>
    obtain ⟨hF, hΓ⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hFa, hΓa⟩ := hsmul (f a) (c a) (hf a (Finset.mem_insert_self a s))
    have e : (fun z => ∑ i ∈ insert a s, c i * f i z) =
        fun z => c a * f a z + ∑ i ∈ s, c i * f i z :=
      funext fun z => Finset.sum_insert ha
    rw [e]
    have hlin := G.tk_lin 1 1 hFa hF
    have e2 : (fun z => (1 : ℝ) * (c a * f a z) + 1 * ∑ i ∈ s, c i * f i z) =
        fun z => c a * f a z + ∑ i ∈ s, c i * f i z := funext fun z => by ring
    rw [e2] at hlin
    refine ⟨hlin, ?_⟩
    have hadd := G.tk_add_le isOpen_univ hFa hF
    rw [Measure.restrict_univ] at hadd
    filter_upwards [hΓ, hadd, hΓa] with z h1 h2 h3
    rw [Finset.sum_insert ha]
    rw [h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at h2
    linarith

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- Reverse triangle inequality: `√Γ(a) - √Γ(b) ≤ √Γ(a - b)`. -/
theorem sqrt_sub_le {a b : X → ℝ} (ha : G.Floc univ a) (hb : G.Floc univ b) :
    ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ a z) - Real.sqrt (G.Γ b z) ≤
      Real.sqrt (G.Γ (fun z => a z - b z) z) := by
  have hd := G.tk_lin 1 (-1) ha hb
  have e : (fun z => (1 : ℝ) * a z + -1 * b z) = fun z => a z - b z := funext fun z => by ring
  rw [e] at hd
  have h := G.tk_add_le isOpen_univ hb hd
  rw [Measure.restrict_univ] at h
  have e2 : (fun z => b z + (a z - b z)) = a := funext fun z => by ring
  filter_upwards [h] with z hz
  rw [e2] at hz
  linarith

variable (hsmul : ∀ (f : X → ℝ) (a : ℝ), G.Floc univ f →
      G.Floc univ (fun z => a * f z) ∧ ∀ᵐ z ∂G.μ, G.Γ (fun z => a * f z) z = a ^ 2 * G.Γ f z)

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- Differences of kernel sections lie in `𝓕_loc(X)`. -/
theorem floc_pdiff {t : ℝ} (ht : 0 < t) (y y' : X) :
    G.Floc univ (fun z => G.p t z y - G.p t z y') := by
  have hpF : ∀ y, G.Floc univ (fun z => G.p t z y) := fun y => by
    have e : (fun z => G.p t z y) = G.p t y := funext fun z => G.symm t z y
    rw [e]; exact G.kernel_Floc t ht y
  have h := G.tk_lin 1 (-1) (hpF y) (hpF y')
  have e : (fun z => (1 : ℝ) * G.p t z y + -1 * G.p t z y') = fun z => G.p t z y - G.p t z y' :=
    funext fun z => by ring
  rwa [e] at h

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
/-- Splitting an integral along a finite partition. -/
theorem integral_partition {N : ℕ} {A : Fin N → Set X} (hAm : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise (Disjoint on A)) {B : Set X} (hU : (⋃ i, A i) = B) {f : X → ℝ}
    (hf : Integrable f G.μ) : ∫ y in B, f y ∂G.μ = ∑ i, ∫ y in A i, f y ∂G.μ := by
  rw [← hU, integral_iUnion hAm hAd hf.integrableOn, tsum_fintype]

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
theorem lintegral_partition {N : ℕ} {A : Fin N → Set X} (hAm : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise (Disjoint on A)) {B : Set X} (hU : (⋃ i, A i) = B) (f : X → ℝ≥0∞) :
    ∫⁻ y in B, f y ∂G.μ = ∑ i, ∫⁻ y in A i, f y ∂G.μ := by
  rw [← hU, lintegral_iUnion hAm hAd, tsum_fintype]

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
include hsmul in
/-- **Energy of the difference of two Riemann sums** of `y ↦ g(y) p_t(·,y)`: if pieces that
meet have kernel sections at energy distance `≤ e`, the difference has energy
`≤ (∫|g|)² e` (finite sublinearity of `√Γ` and the weighted Cauchy–Schwarz inequality). -/
theorem riemann_diff_energy {t : ℝ} (ht : 0 < t) {K : Set X}
    (g : X → ℝ) (hgi : Integrable g G.μ) (hg0 : ∀ y, y ∉ K → g y = 0)
    {N1 N2 : ℕ} (y1 : Fin N1 → X) (y2 : Fin N2 → X) (A1 : Fin N1 → Set X) (A2 : Fin N2 → Set X)
    (hA1m : ∀ i, MeasurableSet (A1 i)) (hA1d : Pairwise (Disjoint on A1)) (hA1U : (⋃ i, A1 i) = K)
    (hA2m : ∀ j, MeasurableSet (A2 j)) (hA2d : Pairwise (Disjoint on A2)) (hA2U : (⋃ j, A2 j) = K)
    {e : ℝ} (_he : 0 ≤ e)
    (hclose : ∀ i j, (A1 i ∩ A2 j).Nonempty →
      ∫⁻ z, ENNReal.ofReal (G.Γ (fun z => G.p t z (y1 i) - G.p t z (y2 j)) z) ∂G.μ ≤
        ENNReal.ofReal e) :
    ∫⁻ z, ENNReal.ofReal (G.Γ (fun z => ∑ i, (∫ y in A1 i, g y ∂G.μ) * G.p t z (y1 i) -
      ∑ j, (∫ y in A2 j, g y ∂G.μ) * G.p t z (y2 j)) z) ∂G.μ ≤
      ENNReal.ofReal ((∫ y, |g y| ∂G.μ) * (∫ y, |g y| ∂G.μ) * e) := by
  set L := ∫ y, |g y| ∂G.μ with hLdef
  have hL0 : 0 ≤ L := integral_nonneg fun y => abs_nonneg _
  -- rows and columns of the common refinement
  have hrowU : ∀ i, (⋃ j, A1 i ∩ A2 j) = A1 i := fun i => by
    rw [← inter_iUnion, hA2U]
    exact inter_eq_left.2 (hA1U ▸ subset_iUnion A1 i)
  have hcolU : ∀ j, (⋃ i, A1 i ∩ A2 j) = A2 j := fun j => by
    rw [← iUnion_inter, hA1U]
    exact inter_eq_right.2 (hA2U ▸ subset_iUnion A2 j)
  have hrow : ∀ (f : X → ℝ), Integrable f G.μ → ∀ i,
      ∫ y in A1 i, f y ∂G.μ = ∑ j, ∫ y in A1 i ∩ A2 j, f y ∂G.μ := fun f hf i =>
    G.integral_partition (fun j => (hA1m i).inter (hA2m j))
      (fun j j' h => (hA2d h).mono inter_subset_right inter_subset_right) (hrowU i) hf
  have hcol : ∀ (f : X → ℝ), Integrable f G.μ → ∀ j,
      ∫ y in A2 j, f y ∂G.μ = ∑ i, ∫ y in A1 i ∩ A2 j, f y ∂G.μ := fun f hf j =>
    G.integral_partition (fun i => (hA1m i).inter (hA2m j))
      (fun i i' h => (hA1d h).mono inter_subset_left inter_subset_left) (hcolU j) hf
  obtain ⟨c, hc⟩ : ∃ c : Fin N1 → Fin N2 → ℝ,
      c = fun i j => ∫ y in A1 i ∩ A2 j, g y ∂G.μ := ⟨_, rfl⟩
  have hid : (fun z => ∑ i, (∫ y in A1 i, g y ∂G.μ) * G.p t z (y1 i) -
      ∑ j, (∫ y in A2 j, g y ∂G.μ) * G.p t z (y2 j)) =
      fun z => ∑ k : Fin N1 × Fin N2, c k.1 k.2 * (G.p t z (y1 k.1) - G.p t z (y2 k.2)) := by
    funext z
    rw [Fintype.sum_prod_type]
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrow g hgi i, Finset.sum_mul, hc]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcol g hgi j, Finset.sum_mul, hc]
  rw [hid]
  -- the sum of the coefficients
  have hcsum : ∑ k : Fin N1 × Fin N2, |c k.1 k.2| ≤ L := by
    have hKL : L = ∑ i, ∫ y in A1 i, |g y| ∂G.μ := by
      rw [hLdef, ← G.integral_partition hA1m hA1d hA1U hgi.abs,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hg0 y hy])]
    rw [hKL, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hrow _ hgi.abs i]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hc]; exact abs_integral_le_integral_abs
  have hc0 : 0 ≤ ∑ k : Fin N1 × Fin N2, |c k.1 k.2| := Finset.sum_nonneg fun k _ => abs_nonneg _
  obtain ⟨-, hSΓ⟩ := G.sum_sqrt_le hsmul Finset.univ
    (fun (k : Fin N1 × Fin N2) z => G.p t z (y1 k.1) - G.p t z (y2 k.2))
    (fun k : Fin N1 × Fin N2 => c k.1 k.2)
    (fun k _ => G.floc_pdiff ht _ _)
  have hmeasf : ∀ k : Fin N1 × Fin N2, Measurable fun z =>
      ENNReal.ofReal (G.Γ (fun z => G.p t z (y1 k.1) - G.p t z (y2 k.2)) z) :=
    fun k => (G.Γ_measurable _).ennreal_ofReal
  calc ∫⁻ z, ENNReal.ofReal (G.Γ (fun z => ∑ k : Fin N1 × Fin N2,
          c k.1 k.2 * (G.p t z (y1 k.1) - G.p t z (y2 k.2))) z) ∂G.μ
      ≤ ∫⁻ z, ENNReal.ofReal (∑ k : Fin N1 × Fin N2, |c k.1 k.2|) *
          ∑ k : Fin N1 × Fin N2, ENNReal.ofReal |c k.1 k.2| *
            ENNReal.ofReal (G.Γ (fun z => G.p t z (y1 k.1) - G.p t z (y2 k.2)) z) ∂G.μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hSΓ] with z hz
        have hR : ENNReal.ofReal (∑ k : Fin N1 × Fin N2, |c k.1 k.2|) *
            ∑ k : Fin N1 × Fin N2, ENNReal.ofReal |c k.1 k.2| *
              ENNReal.ofReal (G.Γ (fun z => G.p t z (y1 k.1) - G.p t z (y2 k.2)) z) =
            ENNReal.ofReal ((∑ k : Fin N1 × Fin N2, |c k.1 k.2|) * ∑ k : Fin N1 × Fin N2,
              |c k.1 k.2| * G.Γ (fun z => G.p t z (y1 k.1) - G.p t z (y2 k.2)) z) := by
          rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_sum_of_nonneg
            (fun k _ => mul_nonneg (abs_nonneg _) (G.Γ_nonneg _ _))]
          congr 1
          exact Finset.sum_congr rfl fun k _ => (ENNReal.ofReal_mul (abs_nonneg _)).symm
        rw [hR]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcs := sum_mul_sq_le_weighted Finset.univ (fun k : Fin N1 × Fin N2 => |c k.1 k.2|)
          (fun k => Real.sqrt (G.Γ (fun z => G.p t z (y1 k.1) - G.p t z (y2 k.2)) z))
          (fun k _ => abs_nonneg _)
        simp only [Real.sq_sqrt (G.Γ_nonneg _ _)] at hcs
        calc G.Γ (fun z => ∑ k : Fin N1 × Fin N2,
              c k.1 k.2 * (G.p t z (y1 k.1) - G.p t z (y2 k.2))) z
            = Real.sqrt (G.Γ (fun z => ∑ k : Fin N1 × Fin N2,
              c k.1 k.2 * (G.p t z (y1 k.1) - G.p t z (y2 k.2))) z) ^ 2 :=
              (Real.sq_sqrt (G.Γ_nonneg _ _)).symm
          _ ≤ (∑ k : Fin N1 × Fin N2, |c k.1 k.2| *
              Real.sqrt (G.Γ (fun z => G.p t z (y1 k.1) - G.p t z (y2 k.2)) z)) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2
          _ ≤ _ := hcs
    _ = ENNReal.ofReal (∑ k : Fin N1 × Fin N2, |c k.1 k.2|) *
          ∑ k : Fin N1 × Fin N2, ENNReal.ofReal |c k.1 k.2| *
            ∫⁻ z, ENNReal.ofReal (G.Γ (fun z => G.p t z (y1 k.1) - G.p t z (y2 k.2)) z) ∂G.μ := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => (hmeasf k).const_mul _),
          lintegral_finsetSum _ fun k _ => (hmeasf k).const_mul _]
        congr 1
        exact Finset.sum_congr rfl fun k _ => lintegral_const_mul _ (hmeasf k)
    _ ≤ ENNReal.ofReal (∑ k : Fin N1 × Fin N2, |c k.1 k.2|) *
          ∑ k : Fin N1 × Fin N2, ENNReal.ofReal |c k.1 k.2| * ENNReal.ofReal e := by
        refine mul_le_mul (le_refl _) (Finset.sum_le_sum fun k _ => ?_) bot_le bot_le
        by_cases hne : (A1 k.1 ∩ A2 k.2).Nonempty
        · exact mul_le_mul (le_refl _) (hclose k.1 k.2 hne) bot_le bot_le
        · have h0 : c k.1 k.2 = 0 := by
            rw [hc]; dsimp only
            rw [not_nonempty_iff_eq_empty.1 hne, Measure.restrict_empty, integral_zero_measure]
          simp [h0]
    _ = ENNReal.ofReal (∑ k : Fin N1 × Fin N2, |c k.1 k.2|) *
          (ENNReal.ofReal (∑ k : Fin N1 × Fin N2, |c k.1 k.2|) * ENNReal.ofReal e) := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun k _ => abs_nonneg _)]
    _ ≤ ENNReal.ofReal L * (ENNReal.ofReal L * ENNReal.ofReal e) := by
        gcongr
    _ = ENNReal.ofReal (L * L * e) := by
        rw [mul_assoc L L e, ENNReal.ofReal_mul hL0, ENNReal.ofReal_mul hL0]

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] in
private theorem gradient_bound_of_approximation {U : Set X} {P : X → ℝ} {S : ℕ → X → ℝ}
    {R : X → ℝ≥0∞} {E : ℕ → X → ℝ≥0∞} {L : ℝ}
    (hμU : G.μ U ≠ ⊤) (hRm : Measurable R) (hEm : ∀ n, Measurable (E n))
    (hlim : Tendsto (fun n => ∫⁻ z in U,
      ENNReal.ofReal (G.Γ (fun z => P z - S n z) z) ∂G.μ) atTop (𝓝 0))
    (stepA : ∀ n, ∀ᵐ z ∂G.μ.restrict U, ENNReal.ofReal (Real.sqrt (G.Γ P z)) ≤
      R z + E n z + ENNReal.ofReal (Real.sqrt (G.Γ (fun z => P z - S n z) z)))
    (stepB : ∀ n : ℕ, ∫⁻ z in U, E n z ∂G.μ ≤ ENNReal.ofReal L *
      (ENNReal.ofReal ((n : ℝ) + 1) * ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) +
        ENNReal.ofReal (1 / (4 * ((n : ℝ) + 1))) * G.μ U))
    (stepC : ∀ c : ℝ, 0 < c → ∀ n, ∫⁻ z in U,
      ENNReal.ofReal (Real.sqrt (G.Γ (fun z => P z - S n z) z)) ∂G.μ ≤
      ENNReal.ofReal c * ∫⁻ z in U, ENNReal.ofReal (G.Γ (fun z => P z - S n z) z) ∂G.μ +
        ENNReal.ofReal (1 / (4 * c)) * G.μ U) :
    ∀ᵐ z ∂G.μ.restrict U, ENNReal.ofReal (Real.sqrt (G.Γ P z)) ≤ R z := by
  obtain ⟨F, hF⟩ : ∃ F : X → ℝ≥0∞,
      F = fun z => ENNReal.ofReal (Real.sqrt (G.Γ P z)) - R z := ⟨_, rfl⟩
  have hFm' : Measurable F := by
    rw [hF]; exact (G.Γ_measurable P).sqrt.ennreal_ofReal.sub hRm
  have hFle : ∀ c : ℝ, 0 < c → ∀ n : ℕ, ∫⁻ z in U, F z ∂G.μ ≤
      ENNReal.ofReal L * (ENNReal.ofReal ((n : ℝ) + 1) * ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) +
        ENNReal.ofReal (1 / (4 * ((n : ℝ) + 1))) * G.μ U) +
      (ENNReal.ofReal c * ∫⁻ z in U, ENNReal.ofReal (G.Γ (fun z => P z - S n z) z) ∂G.μ +
        ENNReal.ofReal (1 / (4 * c)) * G.μ U) := by
    intro c hc n
    calc ∫⁻ z in U, F z ∂G.μ
        ≤ ∫⁻ z in U, (E n z + ENNReal.ofReal (Real.sqrt (G.Γ (fun z => P z - S n z) z))) ∂G.μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [stepA n] with z hz
          rw [hF]; dsimp only
          rw [tsub_le_iff_left, ← add_assoc]; exact hz
      _ = ∫⁻ z in U, E n z ∂G.μ +
            ∫⁻ z in U, ENNReal.ofReal (Real.sqrt (G.Γ (fun z => P z - S n z) z)) ∂G.μ :=
          lintegral_add_left (hEm n) _
      _ ≤ _ := add_le_add (stepB n) (stepC c hc n)
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [ENNReal.ofReal_zero] at this
  have e1 : ∀ n : ℕ, ENNReal.ofReal ((n : ℝ) + 1) * ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) =
      ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n => by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have e2 : ∀ n : ℕ, ENNReal.ofReal (1 / (4 * ((n : ℝ) + 1))) =
      ENNReal.ofReal (1 / 4) * ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n => by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    field_simp
  have hQlim : Tendsto (fun n : ℕ => ENNReal.ofReal L *
      (ENNReal.ofReal ((n : ℝ) + 1) * ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) +
        ENNReal.ofReal (1 / (4 * ((n : ℝ) + 1))) * G.μ U)) atTop (𝓝 0) := by
    simp_rw [e1, e2]
    have h2 := ENNReal.Tendsto.mul_const
      (ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.ofReal_ne_top (r := 1 / 4))))
      (Or.inr hμU)
    have h3 := ENNReal.Tendsto.const_mul (h1.add h2) (Or.inr (ENNReal.ofReal_ne_top (r := L)))
    simpa using h3
  have hcb : ∀ c : ℝ, 0 < c → ∫⁻ z in U, F z ∂G.μ ≤ ENNReal.ofReal (1 / (4 * c)) * G.μ U := by
    intro c hc
    have hT := hQlim.add ((ENNReal.Tendsto.const_mul hlim
      (Or.inr (ENNReal.ofReal_ne_top (r := c)))).add
        (tendsto_const_nhds (x := ENNReal.ofReal (1 / (4 * c)) * G.μ U)))
    have := ge_of_tendsto hT (Eventually.of_forall (hFle c hc))
    simpa using this
  have hzero : ∫⁻ z in U, F z ∂G.μ = 0 := by
    refine le_antisymm ?_ bot_le
    have h0 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1))) * G.μ U)
        atTop (𝓝 0) := by
      simp_rw [e2]
      have h2 := ENNReal.Tendsto.mul_const
        (ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.ofReal_ne_top (r := 1 / 4))))
        (Or.inr hμU)
      simpa using h2
    exact ge_of_tendsto h0 (Eventually.of_forall fun k => hcb _ (by positivity))
  have hae := (lintegral_eq_zero_iff hFm').1 hzero
  filter_upwards [hae] with z hz
  have hz2 : ENNReal.ofReal (Real.sqrt (G.Γ P z)) - R z = 0 := by
    rw [hF] at hz; simpa using hz
  exact tsub_eq_zero_iff_le.1 hz2

omit [OpensMeasurableSpace X] [ProperSpace X] [GeodesicSpace X] in
include hsmul in
private theorem gradient_bound_for_riemann_sums [IsLocallyFiniteMeasure G.μ]
    {t : ℝ} (ht : 0 < t)
    {U K : Set X} (hU : IsOpen U) (hμU : G.μ U ≠ ⊤)
    {g : X → ℝ} (hgm : Measurable g) (hgi : Integrable g G.μ) (hg0 : ∀ y, y ∉ K → g y = 0)
    {P : X → ℝ} {S : ℕ → X → ℝ} (hFP : G.Floc U P)
    (hlim : Tendsto (fun n => ∫⁻ z in U,
      ENNReal.ofReal (G.Γ (fun z => P z - S n z) z) ∂G.μ) atTop (𝓝 0))
    {N : ℕ → ℕ} {yc : (n : ℕ) → Fin (N n) → X} {A : (n : ℕ) → Fin (N n) → Set X}
    (hAm : ∀ n i, MeasurableSet (A n i)) (hAd : ∀ n, Pairwise (Disjoint on A n))
    (hAU : ∀ n, (⋃ i, A n i) = K)
    (hclose : ∀ n i y, y ∈ A n i →
      ∫⁻ z, ENNReal.ofReal (G.Γ (fun z => G.p t z (yc n i) - G.p t z y) z) ∂G.μ ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2))
    {a : (n : ℕ) → Fin (N n) → ℝ} (ha : a = fun n i => ∫ y in A n i, g y ∂G.μ)
    (hSn : ∀ n, S n = fun z => ∑ i, a n i * G.p t z (yc n i)) :
    ∀ᵐ z ∂G.μ.restrict U, ENNReal.ofReal (Real.sqrt (G.Γ P z)) ≤
      ∫⁻ y, ENNReal.ofReal (|g y| * G.Gk t z y) ∂G.μ := by
  have hpF : ∀ y, G.Floc univ (fun z => G.p t z y) := fun y => by
    have e : (fun z => G.p t z y) = G.p t y := funext fun z => G.symm t z y
    rw [e]
    exact G.kernel_Floc t ht y
  have hsum := fun n => G.sum_sqrt_le hsmul Finset.univ
    (fun (i : Fin (N n)) z => G.p t z (yc n i)) (a n) (fun i _ => hpF _)
  have hSF : ∀ n, G.Floc univ (S n) := fun n => by
    rw [hSn n]
    exact (hsum n).1
  set L := ∫ y, |g y| ∂G.μ with hLdef
  obtain ⟨R, hR⟩ : ∃ R : X → ℝ≥0∞,
      R = fun z => ∫⁻ y, ENNReal.ofReal (|g y| * G.Gk t z y) ∂G.μ := ⟨_, rfl⟩
  obtain ⟨sq, hsq⟩ : ∃ sq : (n : ℕ) → Fin (N n) → X → ℝ,
      sq = fun n i z => Real.sqrt (G.Γ (fun z => G.p t z (yc n i)) z) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ → X → ℝ≥0∞, E = fun n z => ∑ i, ∫⁻ y in A n i,
      ENNReal.ofReal (|g y| * max 0 (sq n i z - G.Gk t z y)) ∂G.μ := ⟨_, rfl⟩
  have hGm : Measurable (fun q : X × X => G.Gk t q.1 q.2) := G.Gk_meas t ht
  have hsqm : ∀ n i, Measurable (sq n i) := fun n i => by
    rw [hsq]; exact (G.Γ_measurable _).sqrt
  have hgam : Measurable (fun y => |g y|) := continuous_abs.measurable.comp hgm
  have hFm : ∀ n i, Measurable (fun q : X × X =>
      ENNReal.ofReal (|g q.2| * max 0 (sq n i q.1 - G.Gk t q.1 q.2))) := fun n i =>
    ((hgam.comp measurable_snd).mul
      (measurable_const.max (((hsqm n i).comp measurable_fst).sub hGm))).ennreal_ofReal
  have hEm : ∀ n, Measurable (E n) := fun n => by
    rw [hE]
    exact Finset.measurable_sum _ fun i _ =>
      (hFm n i).lintegral_prod_right' (ν := G.μ.restrict (A n i))
  have hRm : Measurable R := by
    rw [hR]
    exact ((hgam.comp measurable_snd).mul hGm).ennreal_ofReal.lintegral_prod_right'
  have hFD : ∀ n, G.Floc U (fun z => P z - S n z) := fun n => by
    have h := G.tk_lin 1 (-1) hFP (G.Floc_mono (subset_univ U) (hSF n))
    have e : (fun z => (1 : ℝ) * P z + -1 * S n z) = fun z => P z - S n z :=
      funext fun z => by ring
    rwa [e] at h
  -- Step A: the pointwise estimate
  have stepA : ∀ n, ∀ᵐ z ∂G.μ.restrict U, ENNReal.ofReal (Real.sqrt (G.Γ P z)) ≤
      R z + E n z + ENNReal.ofReal (Real.sqrt (G.Γ (fun z => P z - S n z) z)) := by
    intro n
    have hadd := G.tk_add_le hU (G.Floc_mono (subset_univ U) (hSF n)) (hFD n)
    have hs2 := (hsum n).2
    filter_upwards [hadd, ae_restrict_of_ae hs2] with z h1 h2
    have e1 : (fun z => S n z + (P z - S n z)) = P := funext fun z => by ring
    rw [e1] at h1
    rw [← hSn n] at h2
    have hpiece : ∀ i, ENNReal.ofReal (|a n i| * sq n i z) ≤
        ∫⁻ y in A n i, ENNReal.ofReal (|g y| * G.Gk t z y) ∂G.μ +
          ∫⁻ y in A n i, ENNReal.ofReal (|g y| * max 0 (sq n i z - G.Gk t z y)) ∂G.μ := by
      intro i
      have hs0 : 0 ≤ sq n i z := by rw [hsq]; exact Real.sqrt_nonneg _
      have hai : |a n i| ≤ ∫ y in A n i, |g y| ∂G.μ := by
        rw [ha]; exact abs_integral_le_integral_abs
      calc ENNReal.ofReal (|a n i| * sq n i z)
          ≤ ENNReal.ofReal ((∫ y in A n i, |g y| ∂G.μ) * sq n i z) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hai hs0)
        _ = ∫⁻ y in A n i, ENNReal.ofReal (|g y| * sq n i z) ∂G.μ := by
            rw [← integral_mul_const, ofReal_integral_eq_lintegral_ofReal
              (hgi.abs.mul_const _).integrableOn
              (ae_of_all _ fun y => mul_nonneg (abs_nonneg _) hs0)]
        _ ≤ ∫⁻ y in A n i, (ENNReal.ofReal (|g y| * G.Gk t z y) +
              ENNReal.ofReal (|g y| * max 0 (sq n i z - G.Gk t z y))) ∂G.μ := by
            refine lintegral_mono fun y => (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
            have h3 : sq n i z ≤ G.Gk t z y + max 0 (sq n i z - G.Gk t z y) := by
              have := le_max_right 0 (sq n i z - G.Gk t z y); linarith
            have := mul_le_mul_of_nonneg_left h3 (abs_nonneg (g y))
            linarith [mul_add (|g y|) (G.Gk t z y) (max 0 (sq n i z - G.Gk t z y))]
        _ = _ := lintegral_add_left
            ((hgam.mul (hGm.comp measurable_prodMk_left)).ennreal_ofReal) _
    have hsumP : ENNReal.ofReal (∑ i, |a n i| * sq n i z) ≤ R z + E n z := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (abs_nonneg _)
        (by rw [hsq]; exact Real.sqrt_nonneg _))]
      calc ∑ i, ENNReal.ofReal (|a n i| * sq n i z)
          ≤ ∑ i, (∫⁻ y in A n i, ENNReal.ofReal (|g y| * G.Gk t z y) ∂G.μ +
              ∫⁻ y in A n i, ENNReal.ofReal (|g y| * max 0 (sq n i z - G.Gk t z y)) ∂G.μ) :=
            Finset.sum_le_sum fun i _ => hpiece i
        _ = (∑ i, ∫⁻ y in A n i, ENNReal.ofReal (|g y| * G.Gk t z y) ∂G.μ) + E n z := by
            rw [Finset.sum_add_distrib, hE]
        _ ≤ R z + E n z := by
            gcongr
            rw [← G.lintegral_partition (hAm n) (hAd n) (hAU n), hR]
            exact setLIntegral_le_lintegral _ _
    have hsqS : Real.sqrt (G.Γ (S n) z) ≤ ∑ i, |a n i| * sq n i z := by
      rw [hsq]; exact h2
    calc ENNReal.ofReal (Real.sqrt (G.Γ P z))
        ≤ ENNReal.ofReal (∑ i, |a n i| * sq n i z +
            Real.sqrt (G.Γ (fun z => P z - S n z) z)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (∑ i, |a n i| * sq n i z) +
            ENNReal.ofReal (Real.sqrt (G.Γ (fun z => P z - S n z) z)) := ENNReal.ofReal_add_le
      _ ≤ R z + E n z + ENNReal.ofReal (Real.sqrt (G.Γ (fun z => P z - S n z) z)) := by
          gcongr
  -- Step B: the error term in `L¹(U)`
  have stepB : ∀ n : ℕ, ∫⁻ z in U, E n z ∂G.μ ≤ ENNReal.ofReal L *
      (ENNReal.ofReal ((n : ℝ) + 1) * ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) +
        ENNReal.ofReal (1 / (4 * ((n : ℝ) + 1))) * G.μ U) := by
    intro n
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0∞, Q = ENNReal.ofReal ((n : ℝ) + 1) *
        ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) +
          ENNReal.ofReal (1 / (4 * ((n : ℝ) + 1))) * G.μ U := ⟨_, rfl⟩
    rw [← hQ]
    have hcn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinner : ∀ i, ∀ᵐ y ∂G.μ.restrict (A n i),
        ∫⁻ z in U, ENNReal.ofReal (max 0 (sq n i z - G.Gk t z y)) ∂G.μ ≤ Q := by
      intro i
      filter_upwards [ae_restrict_mem (hAm n i), ae_restrict_of_ae (G.Gk_version t ht)]
        with y hy hver
      have hrev := G.sqrt_sub_le (hpF (yc n i)) (hpF y)
      calc ∫⁻ z in U, ENNReal.ofReal (max 0 (sq n i z - G.Gk t z y)) ∂G.μ
          ≤ ∫⁻ z in U, (ENNReal.ofReal ((n : ℝ) + 1) *
              ENNReal.ofReal (G.Γ (fun z => G.p t z (yc n i) - G.p t z y) z) +
                ENNReal.ofReal (1 / (4 * ((n : ℝ) + 1)))) ∂G.μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_of_ae hver, ae_restrict_of_ae hrev] with z hz1 hz2
            rw [← ENNReal.ofReal_mul hcn.le, ← ENNReal.ofReal_add
              (mul_nonneg hcn.le (G.Γ_nonneg _ _)) (by positivity)]
            refine ENNReal.ofReal_le_ofReal (max_le (add_nonneg
              (mul_nonneg hcn.le (G.Γ_nonneg _ _)) (by positivity)) ?_)
            simp only [hsq, hz1]
            exact hz2.trans (sqrt_le_lin (G.Γ_nonneg _ _) hcn)
        _ = ENNReal.ofReal ((n : ℝ) + 1) * ∫⁻ z in U,
              ENNReal.ofReal (G.Γ (fun z => G.p t z (yc n i) - G.p t z y) z) ∂G.μ +
                ENNReal.ofReal (1 / (4 * ((n : ℝ) + 1))) * G.μ U := by
            rw [lintegral_add_right _ measurable_const,
              lintegral_const_mul _ (G.Γ_measurable _).ennreal_ofReal, setLIntegral_const]
        _ ≤ Q := by
            rw [hQ]
            gcongr
            exact (setLIntegral_le_lintegral _ _).trans (hclose n i y hy)
    have hmz : ∀ i y, Measurable fun z => ENNReal.ofReal (max 0 (sq n i z - G.Gk t z y)) :=
      fun i y => (measurable_const.max ((hsqm n i).sub
        (hGm.comp (measurable_id.prodMk measurable_const)))).ennreal_ofReal
    calc ∫⁻ z in U, E n z ∂G.μ
        = ∑ i, ∫⁻ y in A n i, ENNReal.ofReal |g y| *
            ∫⁻ z in U, ENNReal.ofReal (max 0 (sq n i z - G.Gk t z y)) ∂G.μ ∂G.μ := by
          rw [hE]; dsimp only
          rw [lintegral_finsetSum _ fun i _ =>
            (hFm n i).lintegral_prod_right' (ν := G.μ.restrict (A n i))]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_lintegral_swap (hFm n i).aemeasurable]
          refine lintegral_congr fun y => ?_
          rw [← lintegral_const_mul _ (hmz i y)]
          refine lintegral_congr fun z => ?_
          rw [ENNReal.ofReal_mul (abs_nonneg _)]
      _ ≤ ∑ i, ∫⁻ y in A n i, ENNReal.ofReal |g y| * Q ∂G.μ := by
          refine Finset.sum_le_sum fun i _ => lintegral_mono_ae ?_
          filter_upwards [hinner i] with y hy
          exact mul_le_mul (le_refl _) hy bot_le bot_le
      _ = (∑ i, ∫⁻ y in A n i, ENNReal.ofReal |g y| ∂G.μ) * Q := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => lintegral_mul_const _ hgam.ennreal_ofReal
      _ = ENNReal.ofReal L * Q := by
          rw [← G.lintegral_partition (hAm n) (hAd n) (hAU n),
            setLIntegral_eq_of_support_subset (fun y hy => by
              by_contra hyK'
              exact hy (by simp [hg0 y hyK'])),
            hLdef, ofReal_integral_eq_lintegral_ofReal hgi.abs (ae_of_all _ fun _ => abs_nonneg _)]
  -- Step C: the energy term in `L¹(U)`
  have stepC : ∀ c : ℝ, 0 < c → ∀ n, ∫⁻ z in U,
      ENNReal.ofReal (Real.sqrt (G.Γ (fun z => P z - S n z) z)) ∂G.μ ≤
      ENNReal.ofReal c * ∫⁻ z in U, ENNReal.ofReal (G.Γ (fun z => P z - S n z) z) ∂G.μ +
        ENNReal.ofReal (1 / (4 * c)) * G.μ U := by
    intro c hc n
    calc ∫⁻ z in U, ENNReal.ofReal (Real.sqrt (G.Γ (fun z => P z - S n z) z)) ∂G.μ
        ≤ ∫⁻ z in U, (ENNReal.ofReal c * ENNReal.ofReal (G.Γ (fun z => P z - S n z) z) +
            ENNReal.ofReal (1 / (4 * c))) ∂G.μ := lintegral_mono fun z => by
          rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_add
            (mul_nonneg hc.le (G.Γ_nonneg _ _)) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (sqrt_le_lin (G.Γ_nonneg _ _) hc)
      _ = _ := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_const_mul _ (G.Γ_measurable _).ennreal_ofReal, setLIntegral_const]
  simpa only [hR] using G.gradient_bound_of_approximation hμU hRm hEm hlim stepA stepB stepC

omit [GeodesicSpace X] in
include hsmul in
/-- **Lemma `kernel-gradient`(b)** on a bounded open set `U`, from Lemma `kernel-L2`(a)
(`hucont`): Riemann sums `S_n` of `y ↦ g(y) p_t(·,y)` along partitions of `supp g` of mesh
`→ 0` converge pointwise to `P_t g`, are Cauchy in energy (`riemann_diff_energy`), so
`P_t g ∈ 𝓕_loc(U)` (`tk_closed`); `√Γ(S_n) ≤ Σ|aᵢ|√Γ(p_t(·,yᵢ))` and the error against
`∫|g|G_t` is controlled in `L¹(U)` by the energy modulus. -/
theorem grad_rep_cpt_local {t : ℝ} (ht : 0 < t)
    (hucont : ∀ K : Set X, IsCompact K → ∀ ε > 0, ∃ δ > 0, ∀ y ∈ K, ∀ y' ∈ K, dist y y' < δ →
      ∫⁻ z, ENNReal.ofReal (G.Γ (fun z => G.p t z y - G.p t z y') z) ∂G.μ ≤ ENNReal.ofReal ε)
    (g : X → ℝ) (hgm : Measurable g) (hgb : ∃ M, ∀ y, |g y| ≤ M) (hgc : HasCompactSupport g)
    (U : Set X) (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    G.Floc U (fun z => ∫ y, G.p t z y * g y ∂G.μ) ∧ ∀ᵐ z ∂G.μ.restrict U,
      ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z)) ≤
        ∫⁻ y, ENNReal.ofReal (|g y| * G.Gk t z y) ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  obtain ⟨M, hM⟩ := hgb
  set K := tsupport g with hKdef
  have hK : IsCompact K := hgc
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hg0 : ∀ y, y ∉ K → g y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hμK : G.μ K ≠ ⊤ := hK.measure_lt_top.ne
  have hμU : G.μ U ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hUb.isCompact_closure.measure_lt_top).ne
  have hgi : Integrable g G.μ := by
    refine Integrable.mono' ((integrableOn_const (C := M) hμK).integrable_indicator hKm)
      hgm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, Real.norm_eq_abs]; exact hM y
    · rw [indicator_of_notMem hy, hg0 y hy, norm_zero]
  set L := ∫ y, |g y| ∂G.μ with hLdef
  have hL0 : 0 ≤ L := integral_nonneg fun y => abs_nonneg _
  have hLK : ∀ {N : ℕ} {A : Fin N → Set X}, (∀ i, MeasurableSet (A i)) →
      Pairwise (Disjoint on A) → (⋃ i, A i) = K → ∑ i, ∫ y in A i, |g y| ∂G.μ = L :=
    fun hAm hAd hAU => by
      rw [← G.integral_partition hAm hAd hAU hgi.abs, hLdef,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hg0 y hy])]
  -- the kernel
  have hpc : Continuous (fun q : X × X => G.p t q.1 q.2) :=
    G.cont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun q => ⟨mem_Ioi.2 ht, mem_univ _⟩)
  have hpz : ∀ z, Continuous (fun y => G.p t z y) := fun z =>
    hpc.comp (continuous_const.prodMk continuous_id)
  have hpi : ∀ z, Integrable (fun y => G.p t z y * g y) G.μ := fun z =>
    (G.integrable t ht z).mul_bdd hgm.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM y)
  have hpF : ∀ y, G.Floc univ (fun z => G.p t z y) := fun y => by
    have e : (fun z => G.p t z y) = G.p t y := funext fun z => G.symm t z y
    rw [e]; exact G.kernel_Floc t ht y
  -- moduli and partitions
  have hδ'ex : ∀ k : ℕ, ∃ δ > 0, ∀ y ∈ K, ∀ y' ∈ K, dist y y' < δ →
      ∫⁻ z, ENNReal.ofReal (G.Γ (fun z => G.p t z y - G.p t z y') z) ∂G.μ ≤
        ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) := fun k => hucont K hK _ (by positivity)
  choose δ' hδ'0 hδ' using hδ'ex
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℕ → ℝ, δ = fun n => min (δ' n) (1 / ((n : ℝ) + 1)) / 2 := ⟨_, rfl⟩
  have hδ0 : ∀ n, 0 < δ n := fun n => by
    rw [hδdef]; exact half_pos (lt_min (hδ'0 n) (by positivity))
  have hδ1 : ∀ n, 2 * δ n ≤ δ' n := fun n => by
    rw [hδdef]; dsimp only; linarith [min_le_left (δ' n) (1 / ((n : ℝ) + 1))]
  have hδ2 : ∀ n, 2 * δ n ≤ 1 / ((n : ℝ) + 1) := fun n => by
    rw [hδdef]; dsimp only; linarith [min_le_right (δ' n) (1 / ((n : ℝ) + 1))]
  have hεmono : ∀ m n : ℕ, m ≤ n → 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / ((m : ℝ) + 1) ^ 2 :=
    fun m n h => one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1) 2)
  have hclose : ∀ m n : ℕ, m ≤ n → ∀ y ∈ K, ∀ y' ∈ K, dist y y' < δ n + δ m →
      ∫⁻ z, ENNReal.ofReal (G.Γ (fun z => G.p t z y - G.p t z y') z) ∂G.μ ≤
        ENNReal.ofReal (1 / ((m : ℝ) + 1) ^ 2) := by
    intro m n hmn y hy y' hy' hd
    rcases le_total (δ m) (δ n) with h | h
    · exact (hδ' n y hy y' hy' (by linarith [hδ1 n])).trans
        (ENNReal.ofReal_le_ofReal (hεmono m n hmn))
    · exact hδ' m y hy y' hy' (by linarith [hδ1 m])
  choose N yc A hAm hAd hAK hAδ hyK hAU using fun n => exists_partition hK (hδ0 n)
  -- Riemann sums
  obtain ⟨a, ha⟩ : ∃ a : (n : ℕ) → Fin (N n) → ℝ, a = fun n i => ∫ y in A n i, g y ∂G.μ :=
    ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → X → ℝ, S = fun n z => ∑ i, a n i * G.p t z (yc n i) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : X → ℝ, P = fun z => ∫ y, G.p t z y * g y ∂G.μ := ⟨_, rfl⟩
  rw [← hP]
  have hSn : ∀ n, S n = fun z => ∑ i, a n i * G.p t z (yc n i) := fun n => by rw [hS]
  have hsum := fun n => G.sum_sqrt_le hsmul Finset.univ
    (fun (i : Fin (N n)) z => G.p t z (yc n i)) (a n) (fun i _ => hpF _)
  have hSF : ∀ n, G.Floc univ (S n) := fun n => by rw [hSn n]; exact (hsum n).1
  have haL : ∀ n, ∑ i, |a n i| ≤ L := fun n => by
    rw [← hLK (hAm n) (hAd n) (hAU n), ha]
    exact Finset.sum_le_sum fun i _ => abs_integral_le_integral_abs
  -- pointwise convergence
  have hconv : ∀ z, Tendsto (fun n => S n z) atTop (𝓝 (P z)) := by
    intro z
    rw [Metric.tendsto_atTop]
    intro ε hε
    have huc := hK.uniformContinuousOn_of_continuous (hpz z).continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη, hηc⟩ := huc (ε / (L + 1)) (by positivity)
    obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt hη
    refine ⟨n0, fun n hn => ?_⟩
    have hPK : P z = ∑ i, ∫ y in A n i, G.p t z y * g y ∂G.μ := by
      rw [hP]; dsimp only
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
        (fun y hy => by simp [hg0 y hy]), G.integral_partition (hAm n) (hAd n) (hAU n) (hpi z)]
    have hSK : S n z = ∑ i, ∫ y in A n i, G.p t z (yc n i) * g y ∂G.μ := by
      rw [hSn n, ha]; dsimp only
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]; ring
    have hnη : 2 * δ n < η := by
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((n0 : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      linarith [hδ2 n]
    rw [dist_comm, Real.dist_eq, hPK, hSK, ← Finset.sum_sub_distrib]
    calc |∑ i, (∫ y in A n i, G.p t z y * g y ∂G.μ - ∫ y in A n i, G.p t z (yc n i) * g y ∂G.μ)|
        ≤ ∑ i, |∫ y in A n i, G.p t z y * g y ∂G.μ -
            ∫ y in A n i, G.p t z (yc n i) * g y ∂G.μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∫ y in A n i, ε / (L + 1) * |g y| ∂G.μ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← integral_sub (hpi z).integrableOn (hgi.const_mul _).integrableOn,
            ← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le (hgi.abs.const_mul _).integrableOn ?_
          filter_upwards [ae_restrict_mem (hAm n i)] with y hy
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hd : dist y (yc n i) < η := by linarith [hAδ n i y hy, hδ0 n]
          have := hηc y (hAK n i hy) (yc n i) (hyK n i) hd
          rw [Real.dist_eq] at this; exact this.le
      _ = ε / (L + 1) * L := by
          simp only [integral_const_mul, ← Finset.mul_sum]
          rw [hLK (hAm n) (hAd n) (hAU n)]
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  -- uniform bound on `U`
  obtain ⟨B, hB⟩ := (hUb.isCompact_closure.prod hK).exists_bound_of_continuousOn hpc.continuousOn
  have hbound : ∃ C, ∀ n, ∀ z ∈ U, |S n z| ≤ C := ⟨L * |B|, fun n z hz => by
    rw [hSn n]; dsimp only
    calc |∑ i, a n i * G.p t z (yc n i)| ≤ ∑ i, |a n i| * |B| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have := hB (z, yc n i) ⟨subset_closure hz, hyK n i⟩
          rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
      _ = (∑ i, |a n i|) * |B| := (Finset.sum_mul _ _ _).symm
      _ ≤ L * |B| := mul_le_mul_of_nonneg_right (haL n) (abs_nonneg _)⟩
  -- Cauchy in energy
  have hcauchy : ∀ ε > 0, ∃ N0, ∀ m ≥ N0, ∀ n ≥ m,
      ∫⁻ z in U, ENNReal.ofReal (G.Γ (fun z => S n z - S m z) z) ∂G.μ ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt (show 0 < ε / (L * L + 1) by positivity)
    refine ⟨N0, fun m hm n hn => ?_⟩
    have hE := G.riemann_diff_energy hsmul ht g hgi hg0 (yc n) (yc m) (A n) (A m) (hAm n) (hAd n)
      (hAU n) (hAm m) (hAd m) (hAU m) (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) ^ 2)
      (fun i j hne => by
        obtain ⟨w, hw1, hw2⟩ := hne
        refine hclose m n hn _ (hyK n i) _ (hyK m j) ?_
        calc dist (yc n i) (yc m j) ≤ dist w (yc n i) + dist w (yc m j) := dist_triangle_left _ _ _
          _ < δ n + δ m := add_lt_add (hAδ n i w hw1) (hAδ m j w hw2))
    have e : (fun z => S n z - S m z) = fun z => ∑ i, (∫ y in A n i, g y ∂G.μ) * G.p t z (yc n i) -
        ∑ j, (∫ y in A m j, g y ∂G.μ) * G.p t z (yc m j) := by
      rw [hSn n, hSn m, ha]
    rw [e]
    refine (setLIntegral_le_lintegral _ _).trans (hE.trans (ENNReal.ofReal_le_ofReal ?_))
    have h1 : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 / ((N0 : ℝ) + 1) := by
      have hm1 : (N0 : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
      calc 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by nlinarith)
        _ ≤ 1 / ((N0 : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hm1
    have h2 : L * L * (1 / ((m : ℝ) + 1) ^ 2) ≤ (L * L + 1) * (ε / (L * L + 1)) := by
      have := mul_le_mul_of_nonneg_left (h1.trans hN0.le) (by positivity : 0 ≤ L * L + 1)
      nlinarith [mul_nonneg hL0 hL0, (by positivity : (0:ℝ) ≤ 1 / ((m : ℝ) + 1) ^ 2)]
    rwa [mul_div_cancel₀ _ (by positivity : L * L + 1 ≠ 0)] at h2
  -- closedness
  obtain ⟨hFP, hlim⟩ := G.tk_closed U hU hUb S P (fun n => G.Floc_mono (subset_univ U) (hSF n))
    hbound (fun z _ => hconv z) hcauchy
  refine ⟨hFP, ?_⟩
  refine G.gradient_bound_for_riemann_sums hsmul ht hU hμU hgm hgi hg0 hFP hlim
    hAm hAd hAU (fun n i y hy => ?_) ha hSn
  have hd : dist (yc n i) y < δ' n := by
    rw [dist_comm]
    linarith [hAδ n i y hy, hδ1 n, hδ0 n]
  exact hδ' n (yc n i) (hyK n i) y (hAK n i hy) hd

end KernelGradB

omit [GeodesicSpace X] in
/-- **Lemma `kernel-gradient`(b)**: for bounded Borel `g` with compact support, `P_t g ∈ 𝓕_loc(X)`
and `√Γ(P_t g)(z) ≤ ∫|g(y)| G_t(z,y) dμ(y)` for a.e. `z` (from `grad_rep_cpt_local` on balls). -/
theorem grad_rep_cpt (t : ℝ) (ht : 0 < t) (g : X → ℝ) (hgm : Measurable g)
    (hgb : ∃ M, ∀ y, |g y| ≤ M) (hgc : HasCompactSupport g) :
    G.Floc univ (fun z => ∫ y, G.p t z y * g y ∂G.μ) ∧ ∀ᵐ z ∂G.μ,
      ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z)) ≤
        ∫⁻ y, ENNReal.ofReal (|g y| * G.Gk t z y) ∂G.μ := by
  have hloc := fun (U : Set X) (hU : IsOpen U) (hUb : Bornology.IsBounded U) =>
    G.grad_rep_cpt_local G.tk_smul ht (G.kernel_ucont t ht) g hgm hgb hgc U hU hUb
  constructor
  · have h := G.Floc_sUnion (S := range fun q : X × ℕ => ball q.1 (q.2 : ℝ))
      (f := fun z => ∫ y, G.p t z y * g y ∂G.μ)
      (by rintro _ ⟨q, rfl⟩; exact isOpen_ball)
      (by rintro _ ⟨q, rfl⟩; exact (hloc _ isOpen_ball isBounded_ball).1)
    have hU : ⋃₀ (range fun q : X × ℕ => ball q.1 (q.2 : ℝ)) = univ :=
      eq_univ_of_forall fun x => mem_sUnion.2 ⟨ball x ((1 : ℕ) : ℝ), ⟨(x, 1), rfl⟩,
        mem_ball_self (by norm_num)⟩
    rwa [hU] at h
  · rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
    · exact ae_of_all _ fun z => isEmptyElim z
    · have hcov : (⋃ n : ℕ, ball x0 (n : ℝ)) = univ :=
        eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_gt (dist x x0))
      have h : ∀ᵐ z ∂G.μ.restrict (⋃ n : ℕ, ball x0 (n : ℝ)),
          ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z)) ≤
            ∫⁻ y, ENNReal.ofReal (|g y| * G.Gk t z y) ∂G.μ :=
        (ae_restrict_iUnion_iff _ _).2 fun n => (hloc _ isOpen_ball isBounded_ball).2
      rwa [hcov, Measure.restrict_univ] at h

omit [GeodesicSpace X] in
/-- **Lemma `kernel-gradient`(c)** from (b): for bounded Borel `g`, a bounded open `U` and an
integrable domination `|g(y)| G_t(z,y) ≤ F(y)` (a.e. `z ∈ U`, a.e. `y`), `P_t g ∈ 𝓕_loc(U)` and
`√Γ(P_t g)(z) ≤ ∫ |g(y)| G_t(z,y) dμ(y)` for a.e. `z ∈ U`. Proof (paper): truncations
`g_n = g 1_{K_n}` along a compact exhaustion, (b) for `g_n - g_m`, closedness of the form. -/
theorem grad_rep (t : ℝ) (ht : 0 < t) (g : X → ℝ) (hgm : Measurable g)
    (hgb : ∃ M, ∀ y, |g y| ≤ M) (U : Set X) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (F : X → ℝ) (hF : Integrable F G.μ)
    (hdom : ∀ᵐ z ∂G.μ.restrict U, ∀ᵐ y ∂G.μ, |g y| * G.Gk t z y ≤ F y) :
    G.Floc U (fun z => ∫ y, G.p t z y * g y ∂G.μ) ∧
    ∀ᵐ z ∂G.μ.restrict U,
      Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) z) ≤ ∫ y, |g y| * G.Gk t z y ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  obtain ⟨M, hM⟩ := hgb
  set K := CompactExhaustion.choice X with hKdef
  obtain ⟨gn, hgn⟩ : ∃ gn : ℕ → X → ℝ, gn = fun n => (K n).indicator g := ⟨_, rfl⟩
  have hgnm : ∀ n, Measurable (gn n) := fun n => by
    rw [hgn]; exact hgm.indicator (K.isCompact n).measurableSet
  have hgnb : ∀ n y, |gn n y| ≤ |g y| := fun n y => by
    rw [hgn]; by_cases hy : y ∈ K n
    · simp [hy]
    · simp [hy]
  have hgnK : ∀ n, ∀ y ∈ K n, gn n y = g y := fun n y hy => by rw [hgn]; simp [hy]
  have hgnK' : ∀ n, ∀ y ∉ K n, gn n y = 0 := fun n y hy => by rw [hgn]; simp [hy]
  have hpi : ∀ z, ∀ f : X → ℝ, Measurable f → (∀ y, |f y| ≤ M) →
      Integrable (fun y => G.p t z y * f y) G.μ := fun z f hf hfb =>
    (G.integrable t ht z).mul_bdd hf.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hfb y)
  obtain ⟨P, hP⟩ : ∃ P : (X → ℝ) → X → ℝ, P = fun f z => ∫ y, G.p t z y * f y ∂G.μ := ⟨_, rfl⟩
  -- (b) for the differences
  have hdiff : ∀ m n, m ≤ n → G.Floc univ (P (fun y => gn n y - gn m y)) ∧
      ∀ᵐ z ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ (P (fun y => gn n y - gn m y)) z)) ≤
        ∫⁻ y, ENNReal.ofReal (|gn n y - gn m y| * G.Gk t z y) ∂G.μ := fun m n hmn => by
    rw [hP]
    refine G.grad_rep_cpt t ht _ ((hgnm n).sub (hgnm m)) ⟨2 * M, fun y => ?_⟩ ?_
    · have := abs_sub (gn n y) (gn m y)
      linarith [(hgnb n y).trans (hM y), (hgnb m y).trans (hM y)]
    · refine HasCompactSupport.intro (K.isCompact n) fun y hy => ?_
      have hy' : y ∉ K m := fun h => hy (K.subset hmn h)
      rw [hgnK' n y hy, hgnK' m y hy', sub_zero]
  have hcpt : ∀ n, G.Floc univ (P (gn n)) ∧ ∀ᵐ z ∂G.μ,
      ENNReal.ofReal (Real.sqrt (G.Γ (P (gn n)) z)) ≤
        ∫⁻ y, ENNReal.ofReal (|gn n y| * G.Gk t z y) ∂G.μ := fun n => by
    rw [hP]
    refine G.grad_rep_cpt t ht _ (hgnm n) ⟨M, fun y => (hgnb n y).trans (hM y)⟩ ?_
    exact HasCompactSupport.intro (K.isCompact n) fun y hy => hgnK' n y hy
  have hPsub : ∀ m n, P (fun y => gn n y - gn m y) = fun z => P (gn n) z - P (gn m) z :=
    fun m n => funext fun z => by
      rw [hP]; dsimp only
      rw [← integral_sub (hpi z _ (hgnm n) fun y => (hgnb n y).trans (hM y))
        (hpi z _ (hgnm m) fun y => (hgnb m y).trans (hM y))]
      congr 1; funext y; ring
  -- the tails `τ_m = ∫_{K_mᶜ} F`
  have hτ : Tendsto (fun m => ∫ y in (K m)ᶜ, |F y| ∂G.μ) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_antitone (μ := G.μ) (f := fun y => |F y|)
      (fun m => (K.isCompact m).measurableSet.compl)
      (fun a b hab => compl_subset_compl.mpr (K.subset hab)) ⟨0, hF.abs.integrableOn⟩
    have he : (⋂ m, (K m)ᶜ) = ∅ := by
      rw [← compl_iUnion, K.iUnion_eq, compl_univ]
    rwa [he, Measure.restrict_empty, integral_zero_measure] at h
  have hGk0 := G.Gk_nonneg ht
  have hgood : ∀ᵐ z ∂G.μ.restrict U, (∀ᵐ y ∂G.μ, |g y| * G.Gk t z y ≤ F y) ∧
      ∀ᵐ y ∂G.μ, 0 ≤ G.Gk t z y := by
    filter_upwards [hdom, ae_restrict_of_ae hGk0] with z h1 h2 using ⟨h1, h2⟩
  have hpt : ∀ m n, m ≤ n → ∀ᵐ z ∂G.μ.restrict U,
      Real.sqrt (G.Γ (fun z => P (gn n) z - P (gn m) z) z) ≤ ∫ y in (K m)ᶜ, |F y| ∂G.μ := by
    intro m n hmn
    filter_upwards [ae_restrict_of_ae (hdiff m n hmn).2, hgood] with z hz hz12
    obtain ⟨hz1, hz2⟩ := hz12
    rw [hPsub m n] at hz
    have hint0 : 0 ≤ ∫ y in (K m)ᶜ, |F y| ∂G.μ := integral_nonneg fun y => abs_nonneg _
    refine (ENNReal.ofReal_le_ofReal_iff hint0).1 (hz.trans ?_)
    rw [← integral_indicator (K.isCompact m).measurableSet.compl,
      ofReal_integral_eq_lintegral_ofReal (hF.abs.indicator (K.isCompact m).measurableSet.compl)
        (ae_of_all _ fun y => indicator_nonneg (fun _ _ => abs_nonneg _) _)]
    refine lintegral_mono_ae ?_
    filter_upwards [hz1, hz2] with y hy1 hy2
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hy : y ∈ K m
    · rw [hgnK m y hy, hgnK n y (K.subset hmn hy), sub_self, abs_zero, zero_mul]
      exact indicator_nonneg (fun _ _ => abs_nonneg _) _
    · rw [hgnK' m y hy, sub_zero, indicator_of_mem (show y ∈ (K m)ᶜ from hy)]
      exact ((mul_le_mul_of_nonneg_right (hgnb n y) hy2).trans hy1).trans (le_abs_self _)
  -- closedness
  have hμU : G.μ U ≠ ⊤ := by
    exact ((measure_mono subset_closure).trans_lt hUb.isCompact_closure.measure_lt_top).ne
  have hconv : ∀ z, Tendsto (fun n => P (gn n) z) atTop (𝓝 (P g z)) := fun z => by
    rw [hP]
    change Tendsto (fun n => ∫ y, G.p t z y * gn n y ∂G.μ) atTop (𝓝 (∫ y, G.p t z y * g y ∂G.μ))
    refine tendsto_integral_of_dominated_convergence (fun y => M * G.p t z y)
      (fun n => (hpi z _ (hgnm n) fun y => (hgnb n y).trans (hM y)).aestronglyMeasurable)
      ((G.integrable t ht z).const_mul M) (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.pos t ht z y)]
      have := (hgnb n y).trans (hM y); have hp := G.pos t ht z y; nlinarith
    · obtain ⟨N, hN⟩ := K.exists_mem y
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
      change G.p t z y * g y = G.p t z y * gn n y
      rw [hgnK n y (K.subset hn hN)]
  have hbound : ∀ n z, |P (gn n) z| ≤ M := fun n z => by
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z)
    rw [hP]; dsimp only
    calc |∫ y, G.p t z y * gn n y ∂G.μ| ≤ ∫ y, M * G.p t z y ∂G.μ := by
          rw [← Real.norm_eq_abs]
          refine norm_integral_le_of_norm_le ((G.integrable t ht z).const_mul M)
            (Eventually.of_forall fun y => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.pos t ht z y)]
          have := (hgnb n y).trans (hM y); have hp := G.pos t ht z y; nlinarith
      _ = M * ∫ y, G.p t z y ∂G.μ := integral_const_mul _ _
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (G.mass_le_one t ht z) hM0
      _ = M := mul_one M
  have hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ m,
      ∫⁻ z in U, ENNReal.ofReal (G.Γ (fun z => P (gn n) z - P (gn m) z) z) ∂G.μ ≤
        ENNReal.ofReal ε := by
    intro ε hε
    have h1 : Tendsto (fun m => ENNReal.ofReal ((∫ y in (K m)ᶜ, |F y| ∂G.μ) ^ 2) * G.μ U)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun m => ENNReal.ofReal ((∫ y in (K m)ᶜ, |F y| ∂G.μ) ^ 2)) atTop
        (𝓝 0) := by
        have := (ENNReal.continuous_ofReal.tendsto _).comp (hτ.pow 2)
        rw [show ((0 : ℝ) ^ 2) = 0 by norm_num, ENNReal.ofReal_zero] at this
        exact this
      have := ENNReal.Tendsto.mul_const h0 (Or.inr hμU)
      rwa [zero_mul] at this
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h1).2 _
      (ENNReal.ofReal_pos.mpr hε))
    refine ⟨N, fun m hm n hn => ?_⟩
    calc ∫⁻ z in U, ENNReal.ofReal (G.Γ (fun z => P (gn n) z - P (gn m) z) z) ∂G.μ
        ≤ ∫⁻ _ in U, ENNReal.ofReal ((∫ y in (K m)ᶜ, |F y| ∂G.μ) ^ 2) ∂G.μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hpt m n hn] with z hz
          refine ENNReal.ofReal_le_ofReal ?_
          calc G.Γ (fun z => P (gn n) z - P (gn m) z) z
              = Real.sqrt (G.Γ (fun z => P (gn n) z - P (gn m) z) z) ^ 2 :=
                (Real.sq_sqrt (G.Γ_nonneg _ _)).symm
            _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2
      _ = ENNReal.ofReal ((∫ y in (K m)ᶜ, |F y| ∂G.μ) ^ 2) * G.μ U := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ε := (hN m hm).le
  obtain ⟨hFw, hlim⟩ := G.tk_closed U hU hUb (fun n => P (gn n)) (P g)
    (fun n => G.Floc_mono (subset_univ U) (hcpt n).1) ⟨M, fun n z _ => hbound n z⟩
    (fun z _ => hconv z) hcauchy
  have hPg : P g = fun z => ∫ y, G.p t z y * g y ∂G.μ := by rw [hP]
  refine ⟨hPg ▸ hFw, ?_⟩
  rw [← hPg]
  -- the final estimate
  obtain ⟨E, hE⟩ : ∃ E : X → ℝ, E = fun z => max 0 (Real.sqrt (G.Γ (P g) z) -
      ∫ y, |g y| * G.Gk t z y ∂G.μ) := ⟨_, rfl⟩
  have key : ∀ n, ∀ᵐ z ∂G.μ.restrict U,
      E z ≤ Real.sqrt (G.Γ (fun z => P g z - P (gn n) z) z) := by
    intro n
    have hFn : G.Floc U (P (gn n)) := G.Floc_mono (subset_univ U) (hcpt n).1
    have hFd : G.Floc U (fun z => P g z - P (gn n) z) := by
      have h := G.tk_lin 1 (-1) hFw hFn
      have e : (fun z => P g z - P (gn n) z) = fun z => 1 * P g z + -1 * P (gn n) z :=
        funext fun z => by ring
      rw [e]; exact h
    filter_upwards [G.tk_add_le hU hFn hFd, ae_restrict_of_ae (hcpt n).2, hgood] with z h1 h2 h34
    obtain ⟨h3, h4⟩ := h34
    have he : (fun z => P (gn n) z + (P g z - P (gn n) z)) = P g := funext fun z => by ring
    rw [he] at h1
    have hint : Integrable (fun y => |g y| * G.Gk t z y) G.μ :=
      hF.mono' ((continuous_abs.measurable.comp hgm).mul
        ((G.Gk_meas t ht).comp measurable_prodMk_left)).aestronglyMeasurable
        (by filter_upwards [h3, h4] with y hy hy'
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hy')]; exact hy)
    have h25 : Real.sqrt (G.Γ (P (gn n)) z) ≤ ∫ y, |g y| * G.Gk t z y ∂G.μ := by
      have hI0 : 0 ≤ ∫ y, |g y| * G.Gk t z y ∂G.μ :=
        integral_nonneg_of_ae (by filter_upwards [h4] with y hy using mul_nonneg (abs_nonneg _) hy)
      refine (ENNReal.ofReal_le_ofReal_iff hI0).1 (h2.trans ?_)
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (by filter_upwards [h4] with y hy using mul_nonneg (abs_nonneg _) hy)]
      refine lintegral_mono_ae ?_
      filter_upwards [h4] with y hy
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hgnb n y) hy)
    rw [hE]
    exact max_le (Real.sqrt_nonneg _) (by linarith)
  have mE : AEMeasurable (fun z => ENNReal.ofReal (E z ^ 2)) (G.μ.restrict U) := by
    have hm2 : Measurable (fun q : X × X => |g q.2| * G.Gk t q.1 q.2) :=
      (continuous_abs.measurable.comp (hgm.comp measurable_snd)).mul (G.Gk_meas t ht)
    have hmI : Measurable (fun z => ∫ y, |g y| * G.Gk t z y ∂G.μ) :=
      (hm2.stronglyMeasurable.integral_prod_right' (ν := G.μ)).measurable
    rw [hE]
    exact (ENNReal.measurable_ofReal.comp ((measurable_const.max
      ((G.Γ_measurable _).sqrt.sub hmI)).pow_const 2)).aemeasurable
  have hle : ∫⁻ z in U, ENNReal.ofReal (E z ^ 2) ∂G.μ ≤ 0 := by
    refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    refine lintegral_mono_ae ?_
    filter_upwards [key n] with z hz
    refine ENNReal.ofReal_le_ofReal ?_
    have hE0 : 0 ≤ E z := by rw [hE]; exact le_max_left _ _
    calc E z ^ 2 ≤ Real.sqrt (G.Γ (fun z => P g z - P (gn n) z) z) ^ 2 :=
          pow_le_pow_left₀ hE0 hz 2
      _ = G.Γ (fun z => P g z - P (gn n) z) z := Real.sq_sqrt (G.Γ_nonneg _ _)
  have h0 := (lintegral_eq_zero_iff' mE).mp (le_antisymm hle bot_le)
  filter_upwards [h0] with z hz
  have hz' : E z ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hz
  have hE0 : 0 ≤ E z := by rw [hE]; exact le_max_left _ _
  have hEz : E z = 0 := by nlinarith
  have := le_max_right (0 : ℝ) (Real.sqrt (G.Γ (P g) z) - ∫ y, |g y| * G.Gk t z y ∂G.μ)
  rw [hE] at hEz
  simp only at hEz
  linarith

/-- Lemma `bounded-data`(a), for `Λt ≤ 1`:
`G_t(z,y) ≤ √C/√t · (1 + d(z,y)/√t) p_t(z,y)` for a.e. `z` and a.e. `y`. -/
theorem Gk_dom {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (hΛt : Λ * t ≤ 1) :
    ∀ᵐ z ∂G.μ, ∀ᵐ y ∂G.μ, G.Gk t z y ≤
      Real.sqrt (BKernel.Csc A δ θ) / Real.sqrt t * ((1 + dist z y / Real.sqrt t) * G.p t z y) := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hCs := Csc_nonneg (A := A) hA hδ hθ (by linarith)
  have h1 : ∀ᵐ y ∂G.μ, ∀ᵐ z ∂G.μ, G.Gk t z y ≤
      Real.sqrt (BKernel.Csc A δ θ) / Real.sqrt t * ((1 + dist z y / Real.sqrt t) * G.p t z y) := by
    filter_upwards [G.Gk_version t ht] with y hy
    filter_upwards [hy, G.chain_log t ht y,
      G.toBKernel.kernel_score_W hA hΛ hδ hθ hθ4 hθA hLY ht hΛt y] with z e1 e2 e3
    have e3' : t * G.Γ (fun w => Real.log (G.p t y w)) z ≤
        BKernel.Csc A δ θ * (1 + dist y z / Real.sqrt t) ^ 2 := e3
    have hW : 0 ≤ 1 + dist y z / Real.sqrt t := by
      have := div_nonneg (dist_nonneg (x := y) (y := z)) hs.le; linarith
    have hfun : (fun w => G.p t w y) = G.p t y := funext fun w => G.symm t w y
    have hρ := G.pos t ht y z
    rw [e1, hfun, e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ.le, G.symm t z y,
      dist_comm z y]
    have hq : Real.sqrt t * Real.sqrt (G.Γ (fun w => Real.log (G.p t y w)) z) ≤
        Real.sqrt (BKernel.Csc A δ θ) * (1 + dist y z / Real.sqrt t) := by
      have := Real.sqrt_le_sqrt e3'
      rwa [Real.sqrt_mul ht.le, Real.sqrt_mul hCs, Real.sqrt_sq hW] at this
    have hq' : Real.sqrt (G.Γ (fun w => Real.log (G.p t y w)) z) ≤
        Real.sqrt (BKernel.Csc A δ θ) * (1 + dist y z / Real.sqrt t) / Real.sqrt t := by
      rw [le_div_iff₀ hs]; linarith
    calc G.p t y z * Real.sqrt (G.Γ (fun w => Real.log (G.p t y w)) z)
        ≤ G.p t y z * (Real.sqrt (BKernel.Csc A δ θ) * (1 + dist y z / Real.sqrt t) /
            Real.sqrt t) := mul_le_mul_of_nonneg_left hq' hρ.le
      _ = _ := by ring
  have hpc : Continuous fun q : X × X => G.p t q.2 q.1 :=
    G.cont.comp_continuous (by fun_prop : Continuous fun q : X × X => ((t, q.2, q.1) : ℝ × X × X))
      (fun _ => ⟨ht, mem_univ _⟩)
  have hmeas : MeasurableSet {q : X × X | G.Gk t q.2 q.1 ≤
      Real.sqrt (BKernel.Csc A δ θ) / Real.sqrt t *
        ((1 + dist q.2 q.1 / Real.sqrt t) * G.p t q.2 q.1)} := by
    refine measurableSet_le ((G.Gk_meas t ht).comp measurable_swap) ?_
    refine (Continuous.measurable ?_)
    exact continuous_const.mul ((continuous_const.add
      ((continuous_snd.dist continuous_fst).div_const _)).mul hpc)
  exact (Measure.ae_ae_comm hmeas).mp h1

/-- Lemma `bounded-data`(b) for `g = f - a`, with `f` bounded: for a.e. `z`,
`√Γ(P_t f)(z) ≤ ∫ |f(y) - a| G_t(z,y) dμ(y)` (via Lemma `kernel-gradient`(c) on the balls
`B(o,√t)`, the kernel Harnack inequality and the first-moment bound at time `2t`). -/
theorem rep_const {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (hΛt : Λ * t ≤ 1) {f : X → ℝ} (hfm : Measurable f) {Mf : ℝ}
    (hMf : ∀ z, |f z| ≤ Mf) (a : ℝ) :
    ∀ᵐ z ∂G.μ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) z) ≤
      ∫ y, |f y - a| * G.Gk t z y ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have ht2 : 0 < 2 * t := by linarith
  set g : X → ℝ := fun y => f y - a with hg
  have hgb : ∀ y, |g y| ≤ Mf + |a| := fun y => (abs_sub _ _).trans (by linarith [hMf y])
  -- `P_t g = P_t f - a`
  have hPg : (fun z => ∫ y, G.p t z y * g y ∂G.μ) = fun z => (∫ y, G.p t z y * f y ∂G.μ) + -a := by
    funext z
    have hpi := G.integrable t ht z
    have hpf : Integrable (fun y => G.p t z y * f y) G.μ :=
      hpi.mul_bdd hfm.aestronglyMeasurable
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hMf y)
    have hcons := (G.toGradientKernel.moment hA hΛ hδ hLY ht z).1
    have e : (fun y => G.p t z y * g y) = fun y => G.p t z y * f y - a * G.p t z y := by
      funext y; simp only [hg]; ring
    rw [e, integral_sub hpf (hpi.const_mul a), integral_const_mul, hcons]; ring
  have hΓ : G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) = G.Γ (fun z => ∫ y, G.p t z y
    * f y ∂G.μ) := by
    rw [hPg, G.Γ_add_const]
  -- the Harnack constant
  set KH := 2 ^ (A / δ) * Real.exp (1 / δ + δ / 4) with hKH
  have hKH0 : 0 < KH := mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _)
  have hdom := G.Gk_dom hA hΛ hδ hθ hθ4 hθA hLY ht hΛt
  set Cg := Real.sqrt (BKernel.Csc A δ θ) / Real.sqrt t with hCg
  have hCg0 : 0 ≤ Cg := div_nonneg (Real.sqrt_nonneg _) hs.le
  -- the local statement on `B(o,√t)`
  have hloc : ∀ o : X, ∀ᵐ z ∂G.μ, z ∈ ball o (Real.sqrt t) →
      Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) z) ≤ ∫ y, |g y| * G.Gk t z y ∂G.μ := by
    intro o
    have hmom := (G.toGradientKernel.moment hA hΛ hδ hLY ht2 o).2.1
    set F : X → ℝ := fun y => (Mf + |a|) * Cg * KH *
      (2 * G.p (2 * t) o y + 1 / Real.sqrt t * (dist o y * G.p (2 * t) o y)) with hF
    have hFi : Integrable F G.μ :=
      (((G.integrable (2 * t) ht2 o).const_mul 2).add (hmom.const_mul _)).const_mul _
    have hdomU : ∀ᵐ z ∂G.μ.restrict (ball o (Real.sqrt t)), ∀ᵐ y ∂G.μ,
        |g y| * G.Gk t z y ≤ F y := by
      filter_upwards [ae_restrict_of_ae hdom, ae_restrict_mem measurableSet_ball] with z hz hzU
      filter_upwards [hz] with y hy
      have hzo : dist z o < Real.sqrt t := hzU
      have hMa : 0 ≤ Mf + |a| := by linarith [hMf z, abs_nonneg (f z), abs_nonneg a]
      have hH := G.toHeatKernelSpace.kernel_harnack_of_LY hδ hLY ht (by linarith : t < 2 * t) z o y
      have hp := G.pos t ht z y
      have hp2 := G.pos (2 * t) ht2 o y
      have hexp : Real.exp (Λ * (2 * t - t) / δ + δ * dist z o ^ 2 / (4 * (2 * t - t))) ≤
          Real.exp (1 / δ + δ / 4) := by
        refine Real.exp_le_exp.mpr ?_
        have e1 : Λ * (2 * t - t) / δ ≤ 1 / δ := div_le_div_of_nonneg_right (by nlinarith) hδ.le
        have hd2 : dist z o ^ 2 ≤ t := by
          have := mul_self_le_mul_self dist_nonneg hzo.le
          rw [Real.mul_self_sqrt ht.le] at this; nlinarith
        have e2 : δ * dist z o ^ 2 / (4 * (2 * t - t)) ≤ δ / 4 := by
          rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
        linarith
      have h2t : (2 * t / t) ^ (A / δ) = 2 ^ (A / δ) := by
        rw [mul_div_assoc, div_self ht.ne', mul_one]
      have hpH : G.p t z y ≤ KH * G.p (2 * t) o y := by
        rw [h2t] at hH
        calc G.p t z y ≤ G.p (2 * t) o y * 2 ^ (A / δ) *
              Real.exp (Λ * (2 * t - t) / δ + δ * dist z o ^ 2 / (4 * (2 * t - t))) := hH
          _ ≤ G.p (2 * t) o y * 2 ^ (A / δ) * Real.exp (1 / δ + δ / 4) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = KH * G.p (2 * t) o y := by rw [hKH]; ring
      have hW : 1 + dist z y / Real.sqrt t ≤ 2 + dist o y / Real.sqrt t := by
        have : dist z y ≤ Real.sqrt t + dist o y := by
          linarith [dist_triangle z o y, dist_comm z o]
        have : dist z y / Real.sqrt t ≤ 1 + dist o y / Real.sqrt t := by
          rw [div_le_iff₀ hs]
          calc dist z y ≤ Real.sqrt t + dist o y := this
            _ = (1 + dist o y / Real.sqrt t) * Real.sqrt t := by field_simp
        linarith
      have hW0 : 0 ≤ 1 + dist z y / Real.sqrt t := by
        have := div_nonneg (dist_nonneg (x := z) (y := y)) hs.le; linarith
      have hb0 : 0 ≤ (1 + dist z y / Real.sqrt t) * G.p t z y := mul_nonneg hW0 hp.le
      have hbound : Cg * ((1 + dist z y / Real.sqrt t) * G.p t z y) ≤
          Cg * ((2 + dist o y / Real.sqrt t) * (KH * G.p (2 * t) o y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hW hpH hp.le (by linarith)) hCg0
      calc |g y| * G.Gk t z y ≤ |g y| * (Cg * ((1 + dist z y / Real.sqrt t) * G.p t z y)) :=
            mul_le_mul_of_nonneg_left hy (abs_nonneg _)
        _ ≤ (Mf + |a|) * (Cg * ((1 + dist z y / Real.sqrt t) * G.p t z y)) :=
            mul_le_mul_of_nonneg_right (hgb y) (mul_nonneg hCg0 hb0)
        _ ≤ (Mf + |a|) * (Cg * ((2 + dist o y / Real.sqrt t) * (KH * G.p (2 * t) o y))) :=
            mul_le_mul_of_nonneg_left hbound hMa
        _ = F y := by rw [hF]; ring
    have hrep := (G.grad_rep t ht g (hfm.sub_const a) ⟨Mf + |a|, hgb⟩ (ball o (Real.sqrt t))
      isOpen_ball isBounded_ball F hFi hdomU).2
    rw [hΓ] at hrep
    exact (ae_restrict_iff' measurableSet_ball).mp hrep
  -- countable cover by balls `B(o,√t)`
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun o : X => ball o (Real.sqrt t)) (fun o => isOpen_ball)
  have : Countable T := hT.to_subtype
  have hall : ∀ᵐ z ∂G.μ, ∀ o : T, z ∈ ball (o : X) (Real.sqrt t) →
      Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) z) ≤ ∫ y, |g y| * G.Gk t z y ∂G.μ :=
    ae_all_iff.mpr fun o => hloc o
  filter_upwards [hall] with z hz
  have hzU : z ∈ ⋃ o ∈ T, ball o (Real.sqrt t) := by
    rw [hTU]; exact mem_iUnion.mpr ⟨z, mem_ball_self hs⟩
  obtain ⟨o, hoT, hzo⟩ := mem_iUnion₂.mp hzU
  exact hz ⟨o, hoT⟩ hzo

/-- `P_t f ∈ 𝓕_loc(X)` for bounded Borel `f` (Lemma `bounded-data`(b)). -/
theorem floc_P {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (hΛt : Λ * t ≤ 1) {f : X → ℝ} (hfm : Measurable f) {Mf : ℝ}
    (hMf : ∀ z, |f z| ≤ Mf) :
    G.Floc univ (fun z => ∫ y, G.p t z y * f y ∂G.μ) := by
  set a : ℝ := 0 with ha
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have ht2 : 0 < 2 * t := by linarith
  set g : X → ℝ := fun y => f y - a with hg
  have hgb : ∀ y, |g y| ≤ Mf + |a| := fun y => (abs_sub _ _).trans (by linarith [hMf y])
  -- `P_t g = P_t f - a`
  have hPg : (fun z => ∫ y, G.p t z y * g y ∂G.μ) = fun z => (∫ y, G.p t z y * f y ∂G.μ) + -a := by
    funext z
    have hpi := G.integrable t ht z
    have hpf : Integrable (fun y => G.p t z y * f y) G.μ :=
      hpi.mul_bdd hfm.aestronglyMeasurable
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hMf y)
    have hcons := (G.toGradientKernel.moment hA hΛ hδ hLY ht z).1
    have e : (fun y => G.p t z y * g y) = fun y => G.p t z y * f y - a * G.p t z y := by
      funext y; simp only [hg]; ring
    rw [e, integral_sub hpf (hpi.const_mul a), integral_const_mul, hcons]; ring
  have hΓ : G.Γ (fun z => ∫ y, G.p t z y * g y ∂G.μ) = G.Γ (fun z => ∫ y, G.p t z y
    * f y ∂G.μ) := by
    rw [hPg, G.Γ_add_const]
  -- the Harnack constant
  set KH := 2 ^ (A / δ) * Real.exp (1 / δ + δ / 4) with hKH
  have hKH0 : 0 < KH := mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _)
  have hdom := G.Gk_dom hA hΛ hδ hθ hθ4 hθA hLY ht hΛt
  set Cg := Real.sqrt (BKernel.Csc A δ θ) / Real.sqrt t with hCg
  have hCg0 : 0 ≤ Cg := div_nonneg (Real.sqrt_nonneg _) hs.le
  -- the local statement on `B(o,√t)`
  have hloc : ∀ o : X, G.Floc (ball o (Real.sqrt t)) (fun z => ∫ y, G.p t z y * f y ∂G.μ) := by
    intro o
    have hmom := (G.toGradientKernel.moment hA hΛ hδ hLY ht2 o).2.1
    set F : X → ℝ := fun y => (Mf + |a|) * Cg * KH *
      (2 * G.p (2 * t) o y + 1 / Real.sqrt t * (dist o y * G.p (2 * t) o y)) with hF
    have hFi : Integrable F G.μ :=
      (((G.integrable (2 * t) ht2 o).const_mul 2).add (hmom.const_mul _)).const_mul _
    have hdomU : ∀ᵐ z ∂G.μ.restrict (ball o (Real.sqrt t)), ∀ᵐ y ∂G.μ,
        |g y| * G.Gk t z y ≤ F y := by
      filter_upwards [ae_restrict_of_ae hdom, ae_restrict_mem measurableSet_ball] with z hz hzU
      filter_upwards [hz] with y hy
      have hzo : dist z o < Real.sqrt t := hzU
      have hMa : 0 ≤ Mf + |a| := by linarith [hMf z, abs_nonneg (f z), abs_nonneg a]
      have hH := G.toHeatKernelSpace.kernel_harnack_of_LY hδ hLY ht (by linarith : t < 2 * t) z o y
      have hp := G.pos t ht z y
      have hp2 := G.pos (2 * t) ht2 o y
      have hexp : Real.exp (Λ * (2 * t - t) / δ + δ * dist z o ^ 2 / (4 * (2 * t - t))) ≤
          Real.exp (1 / δ + δ / 4) := by
        refine Real.exp_le_exp.mpr ?_
        have e1 : Λ * (2 * t - t) / δ ≤ 1 / δ := div_le_div_of_nonneg_right (by nlinarith) hδ.le
        have hd2 : dist z o ^ 2 ≤ t := by
          have := mul_self_le_mul_self dist_nonneg hzo.le
          rw [Real.mul_self_sqrt ht.le] at this; nlinarith
        have e2 : δ * dist z o ^ 2 / (4 * (2 * t - t)) ≤ δ / 4 := by
          rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
        linarith
      have h2t : (2 * t / t) ^ (A / δ) = 2 ^ (A / δ) := by
        rw [mul_div_assoc, div_self ht.ne', mul_one]
      have hpH : G.p t z y ≤ KH * G.p (2 * t) o y := by
        rw [h2t] at hH
        calc G.p t z y ≤ G.p (2 * t) o y * 2 ^ (A / δ) *
              Real.exp (Λ * (2 * t - t) / δ + δ * dist z o ^ 2 / (4 * (2 * t - t))) := hH
          _ ≤ G.p (2 * t) o y * 2 ^ (A / δ) * Real.exp (1 / δ + δ / 4) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = KH * G.p (2 * t) o y := by rw [hKH]; ring
      have hW : 1 + dist z y / Real.sqrt t ≤ 2 + dist o y / Real.sqrt t := by
        have : dist z y ≤ Real.sqrt t + dist o y := by
          linarith [dist_triangle z o y, dist_comm z o]
        have : dist z y / Real.sqrt t ≤ 1 + dist o y / Real.sqrt t := by
          rw [div_le_iff₀ hs]
          calc dist z y ≤ Real.sqrt t + dist o y := this
            _ = (1 + dist o y / Real.sqrt t) * Real.sqrt t := by field_simp
        linarith
      have hW0 : 0 ≤ 1 + dist z y / Real.sqrt t := by
        have := div_nonneg (dist_nonneg (x := z) (y := y)) hs.le; linarith
      have hb0 : 0 ≤ (1 + dist z y / Real.sqrt t) * G.p t z y := mul_nonneg hW0 hp.le
      have hbound : Cg * ((1 + dist z y / Real.sqrt t) * G.p t z y) ≤
          Cg * ((2 + dist o y / Real.sqrt t) * (KH * G.p (2 * t) o y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hW hpH hp.le (by linarith)) hCg0
      calc |g y| * G.Gk t z y ≤ |g y| * (Cg * ((1 + dist z y / Real.sqrt t) * G.p t z y)) :=
            mul_le_mul_of_nonneg_left hy (abs_nonneg _)
        _ ≤ (Mf + |a|) * (Cg * ((1 + dist z y / Real.sqrt t) * G.p t z y)) :=
            mul_le_mul_of_nonneg_right (hgb y) (mul_nonneg hCg0 hb0)
        _ ≤ (Mf + |a|) * (Cg * ((2 + dist o y / Real.sqrt t) * (KH * G.p (2 * t) o y))) :=
            mul_le_mul_of_nonneg_left hbound hMa
        _ = F y := by rw [hF]; ring
    have hrep := (G.grad_rep t ht g (hfm.sub_const a) ⟨Mf + |a|, hgb⟩ (ball o (Real.sqrt t))
      isOpen_ball isBounded_ball F hFi hdomU).1
    rw [hPg] at hrep
    have e : (fun z => (∫ y, G.p t z y * f y ∂G.μ) + -a) = fun z => ∫ y, G.p t z y * f y ∂G.μ := by
      funext z; rw [ha]; ring
    rwa [e] at hrep
  have hU : ⋃₀ (Set.range fun o : X => ball o (Real.sqrt t)) = univ := by
    apply eq_univ_of_forall; intro z
    exact mem_sUnion.mpr ⟨ball z (Real.sqrt t), ⟨z, rfl⟩, mem_ball_self hs⟩
  rw [← hU]
  refine G.Floc_sUnion ?_ ?_
  · rintro _ ⟨o, rfl⟩; exact isOpen_ball
  · rintro _ ⟨o, rfl⟩; exact hloc o

/-- The constant of Theorem B(b) for `Λt ≤ 1` (it does not depend on `t`; the factors `√t`
cancel). -/
noncomputable def KB (A δ θ t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) / Real.sqrt t) *
    (ENNReal.ofReal (2 / (1 / (16 * δ))) * (ENNReal.ofReal (WKernel.C1w A δ θ * Real.sqrt t) +
      ENNReal.ofReal (WKernel.C1w A δ θ) *
        (ENNReal.ofReal ((2 ^ (A / δ) * Real.exp (1 / δ + δ)) /
          (θ ^ (A / δ) * Real.exp (-(1 / δ) - δ * WKernel.Rw A δ θ ^ 2 / 2) /
            (4 * Real.sqrt (vg A δ θ (1 + WKernel.Rw A δ θ) (1 + WKernel.Rw A δ θ))))) *
        ENNReal.ofReal (8 * (4 * (1 + 2 * Real.sqrt A) / m0 A δ) *
          (WKernel.Rw A δ θ * Real.sqrt t)) *
        (ENNReal.ofReal (vg A δ θ (12 * lam A δ * WKernel.Rw A δ θ) (3 * WKernel.Rw A δ θ)) *
          ENNReal.ofReal (vg A δ θ 2 (4 * WKernel.Rw A δ θ))))))

variable [BorelSpace X]

/-- **Theorem B(b) for `Λt ≤ 1`** (paper, Section 4.6, `sec:proof-B`, Steps 1–2),
for bounded measurable
`f ∈ 𝓕_loc(X)`: `√Γ(P_t f) ≤ K P_t(√Γ(f))` a.e., with `K = KB(A,δ,θ,t)` independent of `t`. -/
theorem quasiBE_short {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (hΛt : Λ * t ≤ 1) {f : X → ℝ} (hfm : Measurable f)
    (hfF : G.Floc univ f) {Mf : ℝ} (hMf : ∀ z, |f z| ≤ Mf) :
    ∀ᵐ x ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x)) ≤
      KB A δ θ t * ∫⁻ y, ENNReal.ofReal (G.p t x y)
        * ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1, ball_mem_nhds z one_pos, G.measure_ball_lt_top z 1⟩⟩
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  set Cg := Real.sqrt (BKernel.Csc A δ θ) / Real.sqrt t with hCg
  have hCg0 : 0 ≤ Cg := div_nonneg (Real.sqrt_nonneg _) hs.le
  have hrat : ∀ᵐ x ∂G.μ, ∀ q : ℚ, Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x) ≤
      ∫ y, |f y - q| * G.Gk t x y ∂G.μ :=
    ae_all_iff.mpr fun q => G.rep_const hA hΛ hδ hθ hθ4 hθA hLY ht hΛt hfm hMf q
  filter_upwards [hrat, G.Gk_dom hA hΛ hδ hθ hθ4 hθA hLY ht hΛt, G.Gk_nonneg ht] with x hq hd hn
  set Sx := Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x)
  have hmom := (G.toGradientKernel.moment hA hΛ hδ hLY ht x).2.1
  have hpi := G.integrable t ht x
  -- integrable majorant `Cg W ρ`
  have hBi : Integrable (fun y => Cg * (G.p t x y + 1 / Real.sqrt t * (dist x y * G.p t x y)))
      G.μ := (hpi.add (hmom.const_mul _)).const_mul _
  have hGm : Measurable fun y => G.Gk t x y :=
    (G.Gk_meas t ht).comp (measurable_const.prodMk measurable_id)
  have hGi : Integrable (fun y => G.Gk t x y) G.μ := by
    refine hBi.mono' hGm.aestronglyMeasurable ?_
    filter_upwards [hd, hn] with y h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg h2]
    calc G.Gk t x y ≤ Cg * ((1 + dist x y / Real.sqrt t) * G.p t x y) := h1
      _ = _ := by ring
  have hIi : ∀ b : ℝ, Integrable (fun y => |f y - b| * G.Gk t x y) G.μ := fun b =>
    hGi.bdd_mul (c := Mf + |b|) ((hfm.sub_const b).abs.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith [hMf y]))
  set J := ∫ y, G.Gk t x y ∂G.μ with hJ
  have hJ0 : 0 ≤ J := integral_nonneg_of_ae hn
  -- Lipschitz dependence on the constant
  have hlip : ∀ b c : ℝ, ∫ y, |f y - c| * G.Gk t x y ∂G.μ ≤
      ∫ y, |f y - b| * G.Gk t x y ∂G.μ + |c - b| * J := by
    intro b c
    rw [hJ, ← integral_const_mul, ← integral_add (hIi b) (hGi.const_mul _)]
    refine integral_mono_ae (hIi c) ((hIi b).add (hGi.const_mul _)) ?_
    filter_upwards [hn] with y hy
    have : |f y - c| ≤ |f y - b| + |c - b| := by
      have := abs_sub_le (f y) b c; rw [abs_sub_comm b c] at this; exact this
    nlinarith
  -- all real constants
  have hreal : ∀ b : ℝ, Sx ≤ ∫ y, |f y - b| * G.Gk t x y ∂G.μ := by
    intro b
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show b < b + ε / (2 * (J + 1)) by
      have : 0 < ε / (2 * (J + 1)) := by positivity
      linarith)
    have hqb : |(q : ℝ) - b| ≤ ε / (2 * (J + 1)) := by
      rw [abs_of_pos (by linarith)]; linarith
    have hqJ : |(q : ℝ) - b| * J < ε := by
      calc |(q : ℝ) - b| * J ≤ ε / (2 * (J + 1)) * J := mul_le_mul_of_nonneg_right hqb hJ0
        _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    calc Sx ≤ ∫ y, |f y - q| * G.Gk t x y ∂G.μ := hq q
      _ ≤ ∫ y, |f y - b| * G.Gk t x y ∂G.μ + |(q : ℝ) - b| * J := hlip b q
      _ < _ := by linarith
  -- choose `b = f_B`
  set B := ball x (WKernel.Rw A δ θ * Real.sqrt t)
  set b := ⨍ y in B, f y ∂G.μ
  have hWP := G.toWKernel.weighted_poincare hA hΛ hδ hθ hθ4 hθA hLY ht hΛt hfm hfF
    (G.Floc_mono (subset_univ _) hfF) hMf (x := x)
  have hW0 : ∀ y, 0 ≤ 1 + dist x y / Real.sqrt t := fun y => by
    have := div_nonneg (dist_nonneg (x := x) (y := y)) hs.le; linarith
  calc ENNReal.ofReal Sx ≤ ENNReal.ofReal (∫ y, |f y - b| * G.Gk t x y ∂G.μ) :=
        ENNReal.ofReal_le_ofReal (hreal b)
    _ = ∫⁻ y, ENNReal.ofReal (|f y - b| * G.Gk t x y) ∂G.μ :=
        ofReal_integral_eq_lintegral_ofReal (hIi b)
          (by filter_upwards [hn] with y hy; exact mul_nonneg (abs_nonneg _) hy)
    _ ≤ ∫⁻ y, ENNReal.ofReal Cg * (ENNReal.ofReal (1 + dist x y / Real.sqrt t) *
          ENNReal.ofReal |f y - b| * ENNReal.ofReal (G.p t x y)) ∂G.μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hd] with y hy
        rw [← ENNReal.ofReal_mul (hW0 y), ← ENNReal.ofReal_mul
          (mul_nonneg (hW0 y) (abs_nonneg _)), ← ENNReal.ofReal_mul hCg0]
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_left hy (abs_nonneg (f y - b))
        calc |f y - b| * G.Gk t x y ≤ |f y - b| * (Cg * ((1 + dist x y / Real.sqrt t) *
              G.p t x y)) := this
          _ = _ := by ring
    _ = ENNReal.ofReal Cg * ∫⁻ y, ENNReal.ofReal (1 + dist x y / Real.sqrt t) *
          ENNReal.ofReal |f y - b| * ENNReal.ofReal (G.p t x y) ∂G.μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        refine (mul_le_mul' le_rfl hWP).trans (le_of_eq ?_)
        rw [KB]; ring

/-- The `t`-independent form of `KB`. -/
noncomputable def KB0 (A δ θ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 / (1 / (16 * δ))) *
    (ENNReal.ofReal (WKernel.C1w A δ θ * Real.sqrt (BKernel.Csc A δ θ)) +
      ENNReal.ofReal (WKernel.C1w A δ θ) *
        ENNReal.ofReal ((2 ^ (A / δ) * Real.exp (1 / δ + δ)) /
          (θ ^ (A / δ) * Real.exp (-(1 / δ) - δ * WKernel.Rw A δ θ ^ 2 / 2) /
            (4 * Real.sqrt (vg A δ θ (1 + WKernel.Rw A δ θ) (1 + WKernel.Rw A δ θ))))) *
        ENNReal.ofReal (8 * (4 * (1 + 2 * Real.sqrt A) / m0 A δ) * WKernel.Rw A δ θ *
          Real.sqrt (BKernel.Csc A δ θ)) *
        (ENNReal.ofReal (vg A δ θ (12 * lam A δ * WKernel.Rw A δ θ) (3 * WKernel.Rw A δ θ)) *
          ENNReal.ofReal (vg A δ θ 2 (4 * WKernel.Rw A δ θ))))

/-- `KB` does not depend on `t > 0`. -/
theorem KB_eq (A δ θ : ℝ) {t : ℝ} (ht : 0 < t) : KB A δ θ t = KB0 A δ θ := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h0 : 0 ≤ Real.sqrt (BKernel.Csc A δ θ) / Real.sqrt t :=
    div_nonneg (Real.sqrt_nonneg _) hs.le
  have e1 : ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) / Real.sqrt t) *
      ENNReal.ofReal (WKernel.C1w A δ θ * Real.sqrt t) =
      ENNReal.ofReal (WKernel.C1w A δ θ * Real.sqrt (BKernel.Csc A δ θ)) := by
    rw [← ENNReal.ofReal_mul h0]; congr 1; field_simp
  have e2 : ENNReal.ofReal (Real.sqrt (BKernel.Csc A δ θ) / Real.sqrt t) *
      ENNReal.ofReal (8 * (4 * (1 + 2 * Real.sqrt A) / m0 A δ) *
          (WKernel.Rw A δ θ * Real.sqrt t)) =
      ENNReal.ofReal (8 * (4 * (1 + 2 * Real.sqrt A) / m0 A δ) * WKernel.Rw A δ θ *
          Real.sqrt (BKernel.Csc A δ θ)) := by
    rw [← ENNReal.ofReal_mul h0]; congr 1; field_simp
  unfold KB KB0
  rw [← e1, ← e2]
  ring

end TKernel

end LiYau
