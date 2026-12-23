/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Product.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Product.Local
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevProducts
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
public import LeanPool.SolaUnique.Library.Common.WeakGradient
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals

/-!
# Multiplication by a `W^{1,∞}` function

On an arbitrary open `Ω ⊆ ℝⁿ` and for `1 ≤ r < ∞`, multiplication by a function `η` with weak
gradient `H`, both essentially bounded on `Ω`, is a bounded linear map of the graph `W^{1,r}(Ω)`,
and the only map with value `η · val w` and gradient `η · grad w + val w · H` for every `w`
`exists_mul_w1infty`. The input `w` is arbitrary, possibly unbounded.

* Product rule (`P4_hasWeakGradient_mul`). For `k = m + 1`, the truncation `T_k u` is a locally
  bounded local jet with gradient `1_{|u| < k} G` (`trunc_locJet`), and `(η, H)` is a locally
  bounded local jet, so `bounded_mul_locJet` gives the weak identity of `(T_k u) η`. As `m → ∞`
  both integrands converge pointwise (they are eventually constant), dominated by
  `A |u ∂ᵢφ|` and `B |u φ| + A |Gᵢ φ|`, where `|η| ≤ A`, `|H| ≤ B` a.e.; `u φ` is integrable
  since `u` is locally integrable on `Ω` and `φ` has compact support.
* The graph element (`P4_exists_isMulOf_le`): value `η u` and gradient `η Dw + u H` in `Lʳ`
  (Hölder with `(∞, r, r)`), with norm at most `(2A + B) ‖w‖`, where now `B` bounds the
  Euclidean norm of `H`.
* Uniqueness (`eq_of_isMulOf`): `IsMulOf` determines both components, hence the element.
  Linearity of the map follows from uniqueness (`P4_isMulOf_add`, `P4_isMulOf_smul`).
-/

public section

open MeasureTheory

namespace PLaplace

section P4Helpers

open Filter Topology Set

variable {n : ℕ}

/-- An essentially bounded function is bounded a.e. in norm by a nonnegative constant. -/
theorem P4_ae_norm_le {E : Type*} [NormedAddCommGroup E] {μ : Measure (Fin n → ℝ)}
    {f : (Fin n → ℝ) → E} (hf : MemLp f ⊤ μ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  refine ⟨(eLpNorm f ⊤ μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
  have h := ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hx
  rwa [toReal_eNorm] at h

/-- Below the height, the truncation is the identity. -/
theorem P4_trunc_eq {k : ℝ} {hk : 0 < k} {t : ℝ} (ht : |t| < k) : trunc k hk t = t := by
  change max (-k) (min t k) = t
  rw [min_eq_left (abs_lt.1 ht).2.le, max_eq_right (abs_lt.1 ht).1.le]

/-- Lebesgue measure restricted to a set of compact closure is finite. -/
theorem P4_isFiniteMeasure_restrict {V : Set (Fin n → ℝ)} (hV : IsCompact (closure V)) :
    IsFiniteMeasure (volume.restrict V) :=
  isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hV.measure_lt_top).ne

/-- A global `W^{1,r}(Ω)` jet is a local one. -/
theorem P4_memSobolevLoc {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} (hr : 1 ≤ r)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemLp u (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hG : MemLp G (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (huG : HasWeakGradient Ω u G) : MemSobolevLoc Ω r hr u G :=
  ⟨fun _ _ hVΩ => hu.mono_measure (Measure.restrict_mono (subset_closure.trans hVΩ) le_rfl),
    fun _ _ hVΩ => hG.mono_measure (Measure.restrict_mono (subset_closure.trans hVΩ) le_rfl),
    huG⟩

/-- An `Lʳ(Ω)` function times a continuous compactly supported function is integrable on `Ω`. -/
theorem P4_integrable_mul_test {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} (hr : 1 ≤ r)
    {u φ : (Fin n → ℝ) → ℝ}
    (hu : MemLp u (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => u x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have h := LocallyIntegrable.integrable_smul_left_of_hasCompactSupport
    (hu.locallyIntegrable (ENNReal.one_le_ofReal.2 hr)) hφ hc
  have e : (fun x => u x * φ x) = fun x => φ x • u x :=
    funext fun x => by rw [smul_eq_mul, mul_comm]
  rw [e]
  exact h

/-- The elementary bound behind the domination of the gradient integrands. -/
theorem P4_abs_bound (a h e g φ u B A c : ℝ) (h1 : |a| ≤ |u|) (h2 : |h| ≤ B) (h3 : |e| ≤ A)
    (h4 : |g| ≤ |c|) : |(a * h + e * g) * φ| ≤ B * |u * φ| + A * |c * φ| := by
  rw [abs_mul, abs_mul, abs_mul]
  have hadd := abs_add_le (a * h) (e * g)
  rw [abs_mul, abs_mul] at hadd
  calc |a * h + e * g| * |φ| ≤ (|a| * |h| + |e| * |g|) * |φ| :=
        mul_le_mul_of_nonneg_right hadd (abs_nonneg _)
    _ ≤ (|u| * B + A * |c|) * |φ| :=
        mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _))
          (mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3))) (abs_nonneg _)
    _ = B * (|u| * |φ|) + A * (|c| * |φ|) := by ring

/-- Product rule for a `W^{1,r}(Ω)` jet `(u, G)` and a `W^{1,∞}(Ω)` jet `(η, H)`, with `u`
possibly unbounded: truncate `u`, apply `bounded_mul_locJet`, and pass to the limit by dominated
convergence. -/
theorem P4_hasWeakGradient_mul {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} (hr : 1 ≤ r)
    {u η : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemLp u (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hG : MemLp G (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (huG : HasWeakGradient Ω u G)
    (hη : MemLp η ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hH : MemLp H ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hηH : HasWeakGradient Ω η H) :
    HasWeakGradient Ω (fun x => η x * u x) (fun x => η x • G x + u x • H x) := by
  have hloc : MemSobolevLoc Ω r hr u G := P4_memSobolevLoc hr hu hG huG
  have bη : ∀ V : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (V : Set (Fin n → ℝ))) → closure (V : Set (Fin n → ℝ)) ⊆ Ω →
      MemLp η ⊤ (volume.restrict (V : Set (Fin n → ℝ))) := fun _ _ hVΩ =>
    hη.mono_measure (Measure.restrict_mono (subset_closure.trans hVΩ) le_rfl)
  have hηloc : MemSobolevLoc Ω r hr η H := by
    refine ⟨fun V hV hVΩ => ?_, fun V hV hVΩ => ?_, hηH⟩
    · have := P4_isFiniteMeasure_restrict hV
      exact (bη V hV hVΩ).mono_exponent le_top
    · have := P4_isFiniteMeasure_restrict hV
      exact (hH.mono_measure
        (Measure.restrict_mono (subset_closure.trans hVΩ) le_rfl)).mono_exponent le_top
  have hk : ∀ m : ℕ, (0 : ℝ) < m + 1 := fun m => by positivity
  have bT : ∀ m : ℕ, ∀ V : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (V : Set (Fin n → ℝ))) → closure (V : Set (Fin n → ℝ)) ⊆ Ω →
      MemLp (fun x => trunc (m + 1) (hk m) (u x)) ⊤ (volume.restrict (V : Set (Fin n → ℝ))) :=
    fun m V hV hVΩ => memLp_top_of_bound
      ((continuous_trunc _ (hk m)).comp_aestronglyMeasurable
        (hloc.1 V hV hVΩ).aestronglyMeasurable) (m + 1)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact abs_trunc_le_height _ (hk m) _)
  obtain ⟨A, -, hA⟩ := P4_ae_norm_le hη
  obtain ⟨B, -, hB⟩ := P4_ae_norm_le hH
  intro i φ hφ hc hs
  have key : ∀ m : ℕ,
      Integrable (fun x => trunc (m + 1) (hk m) (u x) * η x * fderiv ℝ φ x (Pi.single i 1))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => (trunc (m + 1) (hk m) (u x) • H x +
          η x • (if |u x| < m + 1 then G x else 0)) i * φ x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), trunc (m + 1) (hk m) (u x) * η x *
          fderiv ℝ φ x (Pi.single i 1) =
        -∫ x in (Ω : Set (Fin n → ℝ)), (trunc (m + 1) (hk m) (u x) • H x +
          η x • (if |u x| < m + 1 then G x else 0)) i * φ x := fun m =>
    (bounded_mul_locJet hr (trunc_locJet hr _ (hk m) hloc) hηloc (bT m) bη).1.2.2 i φ hφ hc hs
  obtain ⟨hI1, hI2, -⟩ := huG i φ hφ hc hs
  have hUφ : Integrable (fun x => u x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    P4_integrable_mul_test hr hu hφ.continuous hc
  have hev : ∀ x, ∀ᶠ m : ℕ in atTop, |u x| < (m : ℝ) + 1 := fun x => by
    obtain ⟨N, hN⟩ := exists_nat_gt |u x|
    refine eventually_atTop.2 ⟨N, fun m hm => ?_⟩
    have : (N : ℝ) ≤ m := Nat.cast_le.2 hm
    linarith
  have lim1 : ∀ x, Tendsto (fun m : ℕ => trunc (m + 1) (hk m) (u x) * η x *
      fderiv ℝ φ x (Pi.single i 1)) atTop (𝓝 (η x * u x * fderiv ℝ φ x (Pi.single i 1))) :=
    fun x => tendsto_const_nhds.congr' (by
      filter_upwards [hev x] with m hm
      rw [P4_trunc_eq hm]
      ring)
  have lim2 : ∀ x, Tendsto (fun m : ℕ => (trunc (m + 1) (hk m) (u x) • H x +
      η x • (if |u x| < m + 1 then G x else 0)) i * φ x) atTop
      (𝓝 ((η x • G x + u x • H x) i * φ x)) :=
    fun x => tendsto_const_nhds.congr' (by
      filter_upwards [hev x] with m hm
      rw [P4_trunc_eq hm, ite_eq_left_of_eq_true _ _ (eq_true hm), add_comm])
  have hHi : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |H x i| ≤ B := by
    filter_upwards [hB] with x hx
    have := (norm_le_pi_norm (H x) i).trans hx
    rwa [Real.norm_eq_abs] at this
  have bd1 : ∀ m : ℕ, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ‖trunc (m + 1) (hk m) (u x) * η x * fderiv ℝ φ x (Pi.single i 1)‖ ≤
        A * |u x * fderiv ℝ φ x (Pi.single i 1)| := fun m => by
    filter_upwards [hA] with x hx
    rw [Real.norm_eq_abs] at hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    calc |trunc (m + 1) (hk m) (u x)| * |η x| * |fderiv ℝ φ x (Pi.single i 1)|
        ≤ |u x| * A * |fderiv ℝ φ x (Pi.single i 1)| :=
          mul_le_mul_of_nonneg_right (mul_le_mul (abs_trunc_le _ (hk m) _) hx (abs_nonneg _)
            (abs_nonneg _)) (abs_nonneg _)
      _ = A * (|u x| * |fderiv ℝ φ x (Pi.single i 1)|) := by ring
  have bd2 : ∀ m : ℕ, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ‖(trunc (m + 1) (hk m) (u x) • H x +
        η x • (if |u x| < m + 1 then G x else 0)) i * φ x‖ ≤
        B * |u x * φ x| + A * |G x i * φ x| := fun m => by
    filter_upwards [hA, hHi] with x hx hxB
    rw [Real.norm_eq_abs] at hx ⊢
    have h3 : |(if |u x| < m + 1 then G x else 0) i| ≤ |G x i| := by
      split_ifs <;> simp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact P4_abs_bound _ _ _ _ _ _ _ _ _ (abs_trunc_le _ (hk m) _) hxB hx h3
  have hlim1 := tendsto_integral_of_dominated_convergence
    (fun x => A * |u x * fderiv ℝ φ x (Pi.single i 1)|)
    (fun m => (key m).1.aestronglyMeasurable) (hI1.abs.const_mul A) bd1
    (Eventually.of_forall lim1)
  have hlim2 := tendsto_integral_of_dominated_convergence
    (fun x => B * |u x * φ x| + A * |G x i * φ x|)
    (fun m => (key m).2.1.aestronglyMeasurable) ((hUφ.abs.const_mul B).add (hI2.abs.const_mul A))
    bd2 (Eventually.of_forall lim2)
  have int1 : Integrable (fun x => η x * u x * fderiv ℝ φ x (Pi.single i 1))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine (hI1.abs.const_mul A).mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun m => (key m).1.aestronglyMeasurable) (Eventually.of_forall lim1)) ?_
    filter_upwards [hA] with x hx
    rw [Real.norm_eq_abs] at hx
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have int2 : Integrable (fun x => (η x • G x + u x • H x) i * φ x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine ((hUφ.abs.const_mul B).add (hI2.abs.const_mul A)).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun m => (key m).2.1.aestronglyMeasurable) (Eventually.of_forall lim2)) ?_
    filter_upwards [hA, hHi] with x hx hxB
    rw [Real.norm_eq_abs] at hx ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_comm]
    exact P4_abs_bound _ _ _ _ _ _ _ _ _ le_rfl hxB hx le_rfl
  exact ⟨int1, int2, tendsto_nhds_unique (hlim1.congr fun m => (key m).2.2) hlim2.neg⟩

/-- Existence with a bound: if `‖η‖ ≤ A` and `‖H‖₂ ≤ B` a.e. on `Ω`, every `w ∈ W^{1,r}(Ω)` has
a graph element `z` with `IsMulOf η H w z` and `‖z‖ ≤ (2A + B) ‖w‖`. -/
theorem P4_exists_isMulOf_le {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    {η : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hη : MemLp η ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hH : MemLp H ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hηH : HasWeakGradient Ω η H) {A B : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ‖η x‖ ≤ A) (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (H x)‖ ≤ B)
    (w : SobolevSpace Ω r) :
    ∃ z : SobolevSpace Ω r, IsMulOf η H w z ∧ ‖z‖ ≤ (2 * A + B) * ‖w‖ := by
  have hr : 1 ≤ r := Fact.out
  have hG : MemLp (fun x i => w.grad x i) (ENNReal.ofReal r)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp w.grad
  have hHE : MemLp (fun x => (EuclideanSpace.equiv (Fin n) ℝ).symm (H x)) ⊤
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hH
  have hV : MemLp (η * ⇑w.value) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hη.mul (Lp.memLp w.value)
  have hP : MemLp (η • ⇑w.grad) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hη.smul (Lp.memLp w.grad)
  have hQ : MemLp (⇑w.value • fun x => (EuclideanSpace.equiv (Fin n) ℝ).symm (H x))
      (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.memLp w.value).smul hHE
  have hmem : HasWeakGradient Ω (⇑(hV.toLp _))
      (fun x i => (hP.toLp _ + hQ.toLp _ : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) x i) := by
    refine hasWeakGradient_congr_of_aeEq
      (P4_hasWeakGradient_mul hr (Lp.memLp w.value) hG w.2 hη hH hηH) ?_ ?_
    · filter_upwards [hV.coeFn_toLp] with x hx
      rw [hx]
      rfl
    · filter_upwards [Lp.coeFn_add (hP.toLp _) (hQ.toLp _), hP.coeFn_toLp, hQ.coeFn_toLp]
        with x h1 h2 h3
      funext i
      rw [h1]
      simp only [Pi.add_apply]
      rw [h2, h3]
      simp
  let z : SobolevSpace Ω r := ⟨WithLp.toLp _ (hV.toLp _, hP.toLp _ + hQ.toLp _), hmem⟩
  have hzv : z.value = hV.toLp _ := rfl
  have hzg : z.grad = hP.toLp _ + hQ.toLp _ := rfl
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · rw [hzv]
    exact hV.coeFn_toLp
  · rw [hzg]
    filter_upwards [Lp.coeFn_add (hP.toLp _) (hQ.toLp _), hP.coeFn_toLp, hQ.coeFn_toLp]
      with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    simp
  · have nV : ‖hV.toLp _‖ ≤ A * ‖w.value‖ := Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [hV.coeFn_toLp, hA] with x h1 h2
      rw [h1, Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have nP : ‖hP.toLp _‖ ≤ A * ‖w.grad‖ := Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [hP.coeFn_toLp, hA] with x h1 h2
      rw [h1, Pi.smul_apply', norm_smul]
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have nQ : ‖hQ.toLp _‖ ≤ B * ‖w.value‖ := Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [hQ.coeFn_toLp, hB] with x h1 h2
      rw [h1, Pi.smul_apply', norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have nv : ‖w.value‖ ≤ ‖w‖ :=
      WithLp.norm_fst_le _ (w : WithLp (ENNReal.ofReal r)
        (Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
          Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
            (volume.restrict (Ω : Set (Fin n → ℝ)))))
    have ng : ‖w.grad‖ ≤ ‖w‖ :=
      WithLp.norm_snd_le _ (w : WithLp (ENNReal.ofReal r)
        (Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
          Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
            (volume.restrict (Ω : Set (Fin n → ℝ)))))
    calc ‖z‖ ≤ ‖hV.toLp _‖ + ‖hP.toLp _ + hQ.toLp _‖ := PLaplace.norm_withLp_prod_le _ _
      _ ≤ ‖hV.toLp _‖ + (‖hP.toLp _‖ + ‖hQ.toLp _‖) := add_le_add le_rfl (norm_add_le _ _)
      _ ≤ A * ‖w‖ + (A * ‖w‖ + B * ‖w‖) :=
          add_le_add (nV.trans (mul_le_mul_of_nonneg_left nv hA0))
            (add_le_add (nP.trans (mul_le_mul_of_nonneg_left ng hA0))
              (nQ.trans (mul_le_mul_of_nonneg_left nv hB0)))
      _ = (2 * A + B) * ‖w‖ := by ring

/-- The product relation is additive. -/
theorem P4_isMulOf_add {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    {η : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)} {w w' z z' : SobolevSpace Ω r}
    (hz : IsMulOf η H w z) (hz' : IsMulOf η H w' z') : IsMulOf η H (w + w') (z + z') := by
  have e1 : (z + z').value = z.value + z'.value := rfl
  have e2 : (w + w').value = w.value + w'.value := rfl
  have e3 : (z + z').grad = z.grad + z'.grad := rfl
  have e4 : (w + w').grad = w.grad + w'.grad := rfl
  refine ⟨?_, ?_⟩
  · rw [e1, e2]
    filter_upwards [Lp.coeFn_add z.value z'.value, Lp.coeFn_add w.value w'.value, hz.1, hz'.1]
      with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
    ring
  · rw [e3, e4, e2]
    filter_upwards [Lp.coeFn_add z.grad z'.grad, Lp.coeFn_add w.grad w'.grad,
      Lp.coeFn_add w.value w'.value, hz.2, hz'.2] with x h1 h2 h5 h3 h4
    rw [h1, h2, h5, Pi.add_apply, Pi.add_apply, Pi.add_apply, WithLp.ofLp_add, WithLp.ofLp_add,
      h3, h4]
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The product relation is homogeneous. -/
theorem P4_isMulOf_smul {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    {η : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)} {w z : SobolevSpace Ω r} (c : ℝ)
    (hz : IsMulOf η H w z) : IsMulOf η H (c • w) (c • z) := by
  have e1 : (c • z).value = c • z.value := rfl
  have e2 : (c • w).value = c • w.value := rfl
  have e3 : (c • z).grad = c • z.grad := rfl
  have e4 : (c • w).grad = c • w.grad := rfl
  refine ⟨?_, ?_⟩
  · rw [e1, e2]
    filter_upwards [Lp.coeFn_smul c z.value, Lp.coeFn_smul c w.value, hz.1] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3, smul_eq_mul, smul_eq_mul]
    ring
  · rw [e3, e4, e2]
    filter_upwards [Lp.coeFn_smul c z.grad, Lp.coeFn_smul c w.grad, Lp.coeFn_smul c w.value,
      hz.2] with x h1 h2 h5 h3
    rw [h1, h2, h5, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, WithLp.ofLp_smul,
      WithLp.ofLp_smul, h3]
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

end P4Helpers

/-- Multiplication by a `W^{1,∞}(Ω)` function `η` (gradient `H`) is a bounded linear map of
`W^{1,r}(Ω)`, `1 ≤ r < ∞`, on an arbitrary open `Ω`, and the only one with value `η · val w` and
gradient `η · grad w + val w · H` for every `w`. -/
theorem exists_mul_w1infty {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)] {η : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hη : MemLp η ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hH : MemLp H ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hηH : HasWeakGradient Ω η H) :
    ∃! M : SobolevSpace Ω r →L[ℝ] SobolevSpace Ω r, ∀ w, IsMulOf η H w (M w) := by
  obtain ⟨A, hA0, hA⟩ := P4_ae_norm_le hη
  obtain ⟨B, hB0, hB⟩ := P4_ae_norm_le
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hH)
  have hex : ∀ w : SobolevSpace Ω r, ∃ z : SobolevSpace Ω r,
      IsMulOf η H w z ∧ ‖z‖ ≤ (2 * A + B) * ‖w‖ :=
    P4_exists_isMulOf_le hη hH hηH hA0 hA hB0 hB
  choose f hf using hex
  let L : SobolevSpace Ω r →ₗ[ℝ] SobolevSpace Ω r :=
    { toFun := f
      map_add' := fun w w' => eq_of_isMulOf (hf (w + w')).1 (P4_isMulOf_add (hf w).1 (hf w').1)
      map_smul' := fun c w => eq_of_isMulOf (hf (c • w)).1 (P4_isMulOf_smul c (hf w).1) }
  refine ⟨L.mkContinuous (2 * A + B) fun w => (hf w).2, fun w => (hf w).1, fun M hM => ?_⟩
  exact ContinuousLinearMap.ext fun w => eq_of_isMulOf (hM w) (hf w).1

end PLaplace

end
