/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Boxes
public import LeanPool.SolaUnique.Library.Sobolev.VectorChain.Extension
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import LeanPool.SolaUnique.Library.Common.Sobolev.CoordinateBoxes

/-!
# The vector chain rule for local Sobolev jets

This file proves `PLaplace.contDiffOn_comp_locJet`: for `m ≥ 1` local `W^{1,r}` components
`v_j` with gradients `g_j`, whose essential range lies in an open convex `U ⊆ ℝᵐ`, and an outer
`F` that is `C¹` on `U` with `|DF(z) b| ≤ M |b|`, the composition `F ∘ v` is a local `W^{1,r}`
jet with gradient `∑ⱼ ∂ⱼF(v) gⱼ`.

* The essential range hypothesis gives `v ∈ U` a.e. on `Ω` (`G2_ae_mem`, a countable cover of
  the complement of `U` by balls with null preimage).
* By the mean value inequality `F` is Lipschitz on `U` for the sup norm (`G2_lipschitzOnWith`),
  and McShane extends it to a globally Lipschitz `f` (`exists_lipschitz_extension_real`).
* Local `Lʳ` bounds: `|f ∘ v| ≤ |f 0| + K ∑ⱼ |vⱼ|` and `|∂ⱼF(v)| ≤ M` a.e. (`G2_memLp_comp`,
  `G2_memLp_grad`).
* On each compactly contained box, `f` composed with the vector of ACL representatives of the
  components (`locJet_iff_acl_on_boxes`) is absolutely continuous on a.e. line (`G2_ac_pi` and
  `LipschitzWith.comp_absolutelyContinuousOnInterval`). At a.e. parameter of a.e. line the
  representatives agree with `v` and `v ∈ U` (`ae_on_box_lines`), so the chain rule
  `HasFDerivAt.comp_hasDerivAt` gives the slice derivative `∑ⱼ ∂ⱼF(v) gⱼ · i`.
  `locJet_iff_acl_on_boxes` then gives the weak gradient. For `n = 0` the weak gradient identity
  is vacuous.
-/

public section

open MeasureTheory

namespace PLaplace

section G2Helpers

open Set Filter Topology

section Fubini

variable {n : ℕ}

end Fubini

section Range

variable {n m : ℕ}

/-- The Euclidean length of a coordinate unit vector is one. -/
theorem G2_len_single (j : Fin m) : len (Pi.single j (1 : ℝ) : Fin m → ℝ) = 1 := by
  have h : dot (Pi.single j (1 : ℝ) : Fin m → ℝ) (Pi.single j 1) = 1 := by
    unfold dot
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  rw [len, h, Real.sqrt_one]

/-- The Euclidean length is at most `m` times the sup norm. -/
theorem G2_len_le (hm : 1 ≤ m) (b : Fin m → ℝ) : len b ≤ (m : ℝ) * ‖b‖ := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : 0 ≤ (m : ℝ) * ‖b‖ := by positivity
  have hdot : dot b b ≤ ((m : ℝ) * ‖b‖) ^ 2 := by
    unfold dot
    calc ∑ i, b i * b i ≤ ∑ _i : Fin m, ‖b‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : |b i| ≤ ‖b‖ := by
            have := norm_le_pi_norm b i
            rwa [Real.norm_eq_abs] at this
          have h2 := mul_self_le_mul_self (abs_nonneg (b i)) h1
          rw [abs_mul_abs_self] at h2
          rw [sq]
          exact h2
      _ = (m : ℝ) * ‖b‖ ^ 2 := by simp
      _ ≤ ((m : ℝ) * ‖b‖) ^ 2 := by
          have hmm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hmm (sq_nonneg _)
  calc len b = Real.sqrt (dot b b) := rfl
    _ ≤ Real.sqrt (((m : ℝ) * ‖b‖) ^ 2) := Real.sqrt_le_sqrt hdot
    _ = (m : ℝ) * ‖b‖ := Real.sqrt_sq h0

/-- Mean value inequality: `F` is `M m`-Lipschitz on the convex open `U` for the sup norm. -/
theorem G2_lipschitzOnWith (hm : 1 ≤ m) {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hconv : Convex ℝ U) {F : (Fin m → ℝ) → ℝ} (hF : ContDiffOn ℝ 1 F U) {M : NNReal}
    (hM : ∀ z ∈ U, ∀ b : Fin m → ℝ, |fderiv ℝ F z b| ≤ (M : ℝ) * len b) :
    LipschitzOnWith (M * m) F U := by
  have hd : ∀ z ∈ U, DifferentiableAt ℝ F z := fun z hz =>
    (hF.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
  refine hconv.lipschitzOnWith_of_nnNorm_fderiv_le hd (fun z hz => ?_)
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun b => ?_
  rw [Real.norm_eq_abs]
  calc |fderiv ℝ F z b| ≤ (M : ℝ) * len b := hM z hz b
    _ ≤ (M : ℝ) * ((m : ℝ) * ‖b‖) := mul_le_mul_of_nonneg_left (G2_len_le hm b) M.val_nonneg
    _ = ((M * m : NNReal) : ℝ) * ‖b‖ := by push_cast; ring

/-- The essential range hypothesis: `v ∈ U` almost everywhere. -/
theorem G2_ae_mem {μ : Measure (Fin n → ℝ)} {v : (Fin n → ℝ) → (Fin m → ℝ)}
    {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hrange : ∀ z : Fin m → ℝ,
      (∀ ε : ℝ, 0 < ε → μ (v ⁻¹' {y | len (y - z) < ε}) ≠ 0) → z ∈ U) :
    ∀ᵐ x ∂μ, v x ∈ U := by
  have hcont : Continuous fun y : Fin m → ℝ => len y := by
    change Continuous fun y : Fin m → ℝ => Real.sqrt (∑ i, y i * y i)
    exact Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))
  have key : ∀ z : Fin m → ℝ, ∃ O ∈ 𝓝 z, μ (v ⁻¹' (O ∩ Uᶜ)) = 0 := by
    intro z
    by_cases hz : z ∈ U
    · exact ⟨U, hU.mem_nhds hz, by simp⟩
    · have hne : ¬ ∀ ε : ℝ, 0 < ε → μ (v ⁻¹' {y | len (y - z) < ε}) ≠ 0 :=
        fun h => hz (hrange z h)
      push Not at hne
      obtain ⟨ε, hε, h0⟩ := hne
      refine ⟨{y | len (y - z) < ε}, ?_, measure_mono_null (preimage_mono inter_subset_left) h0⟩
      have hc : Continuous fun y : Fin m → ℝ => len (y - z) :=
        hcont.comp (continuous_id.sub continuous_const)
      exact (isOpen_lt hc continuous_const).mem_nhds (by simpa [len, dot] using hε)
  choose O hO hO0 using key
  obtain ⟨s, hs, hsU⟩ := countable_cover_nhds hO
  rw [ae_iff]
  have hsub : {x | ¬ v x ∈ U} ⊆ ⋃ z ∈ s, v ⁻¹' (O z ∩ Uᶜ) := by
    intro x hx
    have hx' : v x ∈ ⋃ z ∈ s, O z := by rw [hsU]; trivial
    simp only [mem_iUnion] at hx' ⊢
    obtain ⟨z, hzs, hz⟩ := hx'
    exact ⟨z, hzs, hz, hx⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff hs).2 fun z _ => hO0 z)

/-- Vectors of absolutely continuous functions are absolutely continuous (sup norm). -/
theorem G2_ac_pi {φ : Fin m → ℝ → ℝ} {c d : ℝ}
    (h : ∀ j, AbsolutelyContinuousOnInterval (φ j) c d) :
    AbsolutelyContinuousOnInterval (fun t j => φ j t) c d := by
  unfold AbsolutelyContinuousOnInterval at h ⊢
  have hs := tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun j _ => h j
  simp only [Finset.sum_const_zero] at hs
  refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (fun E => ?_) hs
  calc ∑ i ∈ Finset.range E.1, dist (fun j => φ j (E.2 i).1) (fun j => φ j (E.2 i).2)
      ≤ ∑ i ∈ Finset.range E.1, ∑ j, dist (φ j (E.2 i).1) (φ j (E.2 i).2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (dist_pi_le_iff (Finset.sum_nonneg fun _ _ => dist_nonneg)).2 fun j => ?_
        exact Finset.single_le_sum (f := fun j => dist (φ j (E.2 i).1) (φ j (E.2 i).2))
          (fun _ _ => dist_nonneg) (Finset.mem_univ j)
    _ = _ := Finset.sum_comm

/-- Local `Lʳ` bound of the composition, through a Lipschitz extension. -/
theorem G2_memLp_comp {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] {p : ENNReal}
    {v : (Fin n → ℝ) → (Fin m → ℝ)} (hv : ∀ j, MemLp (fun x => v x j) p μ)
    {U : Set (Fin m → ℝ)} (hU : ∀ᵐ x ∂μ, v x ∈ U) {F f : (Fin m → ℝ) → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) (hFf : Set.EqOn F f U) : MemLp (F ∘ v) p μ := by
  have hvm : AEMeasurable v μ :=
    aemeasurable_pi_iff.2 fun j => (hv j).aestronglyMeasurable.aemeasurable
  have hfv : AEStronglyMeasurable (fun x => f (v x)) μ :=
    (hf.continuous.measurable.comp_aemeasurable hvm).aestronglyMeasurable
  have hbound : MemLp (fun x => ‖f 0‖ + (K : ℝ) * ∑ j, ‖v x j‖) p μ :=
    (memLp_const _).add ((memLp_finsetSum _ fun j _ => (hv j).norm).const_mul _)
  have hfvLp : MemLp (fun x => f (v x)) p μ := by
    refine hbound.of_le hfv (Eventually.of_forall fun x => ?_)
    have hsum : ‖v x‖ ≤ ∑ j, ‖v x j‖ :=
      (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun j =>
        Finset.single_le_sum (f := fun j => ‖v x j‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ j)
    have hlip : ‖f (v x) - f 0‖ ≤ (K : ℝ) * ‖v x‖ := by
      have := hf.dist_le_mul (v x) 0
      rwa [dist_eq_norm, dist_zero_right] at this
    have hnn : 0 ≤ ‖f 0‖ + (K : ℝ) * ∑ j, ‖v x j‖ := by positivity
    rw [Real.norm_of_nonneg hnn]
    calc ‖f (v x)‖ ≤ ‖f 0‖ + ‖f (v x) - f 0‖ := norm_le_insert' _ _
      _ ≤ ‖f 0‖ + (K : ℝ) * ‖v x‖ := by linarith
      _ ≤ ‖f 0‖ + (K : ℝ) * ∑ j, ‖v x j‖ := by gcongr
  refine hfvLp.ae_eq ?_
  filter_upwards [hU] with x hx
  exact (hFf hx).symm

/-- Local `Lʳ` bound of the chain-rule gradient, from `|∂ⱼF| ≤ M` on `U`. -/
theorem G2_memLp_grad {μ : Measure (Fin n → ℝ)} {p : ENNReal}
    {v : (Fin n → ℝ) → (Fin m → ℝ)} (hv : ∀ j, AEMeasurable (fun x => v x j) μ)
    {g : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} (hg : ∀ j, MemLp (g j) p μ)
    {U : Set (Fin m → ℝ)} (hU : ∀ᵐ x ∂μ, v x ∈ U) {F : (Fin m → ℝ) → ℝ} {M : NNReal}
    (hM : ∀ z ∈ U, ∀ b : Fin m → ℝ, |fderiv ℝ F z b| ≤ (M : ℝ) * len b) :
    MemLp (fun x => ∑ j : Fin m, fderiv ℝ F (v x) (Pi.single j 1) • g j x) p μ := by
  have hvm : AEMeasurable v μ := aemeasurable_pi_iff.2 hv
  refine memLp_finsetSum _ fun j _ => ?_
  have hd : AEStronglyMeasurable (fun x => fderiv ℝ F (v x) (Pi.single j 1)) μ :=
    ((measurable_fderiv_apply_const ℝ F (Pi.single j 1)).comp_aemeasurable
      hvm).aestronglyMeasurable
  refine (hg j).of_le_mul (c := (M : ℝ)) (hd.smul (hg j).aestronglyMeasurable) ?_
  filter_upwards [hU] with x hx
  rw [norm_smul, Real.norm_eq_abs]
  have h := hM (v x) hx (Pi.single j 1)
  rw [G2_len_single, mul_one] at h
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- The derivative of `F` in the direction of a vector, expanded in coordinates. -/
theorem G2_fderiv_expand (L : (Fin m → ℝ) →L[ℝ] ℝ) (c : Fin m → ℝ) :
    L c = ∑ j, L (Pi.single j 1) * c j := by
  have hc : c = ∑ j, c j • (Pi.single j (1 : ℝ) : Fin m → ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hc]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

end Range

end G2Helpers

/-- Chain rule for `m ≥ 1` local `W^{1,r}` components with essential range in an open convex
`U` and an outer `F` that is `C¹` on `U` with derivative bounded in Euclidean operator norm:
`F ∘ v` is a local `W^{1,r}` jet with gradient `∑ⱼ ∂ⱼF(v) gⱼ`. -/
theorem contDiffOn_comp_locJet {n m : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    (hr : 1 ≤ r) (hm : 1 ≤ m) {v : (Fin n → ℝ) → (Fin m → ℝ)}
    {g : Fin m → (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : ∀ j, MemSobolevLoc Ω r hr (fun x => v x j) (g j))
    (U : TopologicalSpace.Opens (Fin m → ℝ)) (hconv : Convex ℝ (U : Set (Fin m → ℝ)))
    (hrange : ∀ z : Fin m → ℝ,
      (∀ ε : ℝ, 0 < ε →
        volume.restrict (Ω : Set (Fin n → ℝ)) (v ⁻¹' {y | len (y - z) < ε}) ≠ 0) →
      z ∈ (U : Set (Fin m → ℝ)))
    (F : (Fin m → ℝ) → ℝ) (hF : ContDiffOn ℝ 1 F (U : Set (Fin m → ℝ)))
    (M : NNReal) (hM : ∀ z ∈ (U : Set (Fin m → ℝ)), ∀ b : Fin m → ℝ,
      |fderiv ℝ F z b| ≤ (M : ℝ) * len b) :
    MemSobolevLoc Ω r hr (F ∘ v)
      (fun x => ∑ j : Fin m, fderiv ℝ F (v x) (Pi.single j 1) • g j x) := by
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), v x ∈ (U : Set (Fin m → ℝ)) :=
    G2_ae_mem U.isOpen hrange
  obtain ⟨f, hf, hFf⟩ := exists_lipschitz_extension_real
    (G2_lipschitzOnWith hm U.isOpen hconv hF hM)
  have hLp : MemLpLoc Ω r hr (F ∘ v) := by
    intro V hVc hVΩ
    have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2
        ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
    exact G2_memLp_comp (fun j => (hv j).1 V hVc hVΩ)
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVΩ) hae) hf hFf
  have hGLp : MemLpLoc Ω r hr
      (fun x => ∑ j : Fin m, fderiv ℝ F (v x) (Pi.single j 1) • g j x) := by
    intro V hVc hVΩ
    exact G2_memLp_grad
      (fun j => ((hv j).1 V hVc hVΩ).aestronglyMeasurable.aemeasurable)
      (fun j => (hv j).2.1 V hVc hVΩ)
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVΩ) hae) hM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨hLp, hGLp, ?_⟩
    intro i
    exact i.elim0
  refine (locJet_iff_acl_on_boxes hn r hr Ω _ _).2 ⟨hLp, hGLp, ?_⟩
  intro a b hab hbox
  have hBΩ : (openBox a b : Set (Fin n → ℝ)) ⊆ Ω := subset_closure.trans hbox
  have hreps : ∀ j, ∃ w : (Fin n → ℝ) → ℝ,
      w =ᵐ[volume.restrict (openBox a b : Set (Fin n → ℝ))] (fun x => v x j) ∧
        IsACLRepOnBox a b w (g j) := fun j =>
    ((locJet_iff_acl_on_boxes hn r hr Ω _ _).1 (hv j)).2.2 a b hab hbox
  choose w hwv hwacl using hreps
  have hWv : ∀ᵐ y ∂volume.restrict (openBox a b : Set (Fin n → ℝ)),
      ∀ j, w j y = v y j := ae_all_iff.2 hwv
  have hUb : ∀ᵐ y ∂volume.restrict (openBox a b : Set (Fin n → ℝ)),
      v y ∈ (U : Set (Fin m → ℝ)) := ae_restrict_of_ae_restrict_of_subset hBΩ hae
  refine ⟨fun x => f (fun j => w j x), ?_, ?_⟩
  · filter_upwards [hWv, hUb] with x hx hxU
    have hW : (fun j => w j x) = v x := funext hx
    change f (fun j => w j x) = F (v x)
    rw [hW, hFf hxU]
  · intro i
    have hP : ∀ᵐ y ∂volume.restrict (openBox a b : Set (Fin n → ℝ)),
        v y ∈ (U : Set (Fin m → ℝ)) ∧ (fun j => w j y) = v y := by
      filter_upwards [hWv, hUb] with y hy hyU
      exact ⟨hyU, funext hy⟩
    filter_upwards [ae_all_iff.2 fun j => hwacl j i, ae_on_box_lines hab i hP] with x hx hxline
    refine ⟨fun c d hc hcd hd => ?_, ?_⟩
    · exact hf.comp_absolutelyContinuousOnInterval
        (G2_ac_pi (φ := fun j t => w j (Function.update x i t))
          fun j => (hx j).1 c d hc hcd hd)
    · filter_upwards [ae_all_iff.2 fun j => (hx j).2, hxline] with t ht htP
      obtain ⟨htU, htW⟩ := htP
      have hvec : HasDerivAt (fun s => fun j => w j (Function.update x i s))
          (fun j => g j (Function.update x i t) i) t := hasDerivAt_pi.2 ht
      have hdiff : DifferentiableAt ℝ F (v (Function.update x i t)) :=
        (hF.differentiableOn one_ne_zero _ htU).differentiableAt (U.isOpen.mem_nhds htU)
      have hFd : HasFDerivAt f (fderiv ℝ F (v (Function.update x i t)))
          (fun j => w j (Function.update x i t)) := by
        rw [htW]
        refine hdiff.hasFDerivAt.congr_of_eventuallyEq ?_
        filter_upwards [U.isOpen.mem_nhds htU] with z hz
        exact (hFf hz).symm
      have hcomp := HasFDerivAt.comp_hasDerivAt
        (f := fun s => fun j => w j (Function.update x i s)) t hFd hvec
      refine hcomp.congr_deriv ?_
      rw [G2_fderiv_expand (fderiv ℝ F (v (Function.update x i t)))
        (fun j => g j (Function.update x i t) i)]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end PLaplace

end
