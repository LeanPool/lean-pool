/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Product.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Products of locally bounded local Sobolev jets

On an open `Ω ⊆ ℝⁿ` and for `1 ≤ r < ∞`, two local `W^{1,r}` jets `(u, G)`, `(v, H)` with `u`, `v`
locally essentially bounded give the local jet `(u v, u H + v G)`, and `u v` is locally
essentially bounded (`bounded_mul_locJet`).

* Bounds. On each open `V` with compact closure in `Ω`, `u v ∈ L^∞(V)` by `MemLp.mul`, hence in
  `Lʳ(V)` (finite measure), and `u H + v G ∈ Lʳ(V)` by `MemLp.smul` (`P1_memLp_mul`).
* Weak gradient. Given a test function `φ`, pick an open `V ⊇ tsupport φ` with compact closure
  in `Ω`, and `M > ‖u‖_{∞,V} + ‖v‖_{∞,V}`. The clamped square `F t = (max (-M) (min t M))²` is
  `2M`-Lipschitz (`P1_lipschitz_clampSq`), equals `t²` with `deriv F t = 2t` on `(-M, M)`
  (`P1_clampSq_eq`, `P1_deriv_clampSq`). The chain rule `lipschitz_comp_locJet` on `Ω`, applied
  to the jets of `u ± v` (`P1_lincomb_locJet`), gives the weak identities for `F ∘ (u ± v)`
  tested against `φ`. A.e. on `Ω` the polarized integrands `¼ (F(u+v) - F(u-v)) ∂ᵢφ` and
  `¼ (F'(u+v)(G+H) - F'(u-v)(G-H))ᵢ φ` equal `u v ∂ᵢφ` and `(u H + v G)ᵢ φ`: on `V` because
  `|u ± v| < M` a.e. there, off `V` because `φ` and `Dφ` vanish off `tsupport φ`.
* `P1_locJet_restrict` (not used here) restricts a local jet on `Ω` to any open `V ⊆ Ω`.
-/

public section

open MeasureTheory

namespace PLaplace

section P1Helpers

open Filter Topology Set

variable {n : ℕ}

/-- An essentially bounded real function is bounded a.e. by a nonnegative constant. -/
theorem P1_ae_abs_le {μ : Measure (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hf : MemLp f ⊤ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, |f x| ≤ C := by
  refine ⟨(eLpNorm f ⊤ μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
  have h := ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hx
  rwa [toReal_eNorm, Real.norm_eq_abs] at h

/-- The clamp `t ↦ max (-M) (min t M)` is `1`-Lipschitz. -/
theorem P1_abs_clamp_sub (M x y : ℝ) :
    |max (-M) (min x M) - max (-M) (min y M)| ≤ |x - y| := by
  rw [max_comm (-M), max_comm (-M)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max x M y M).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]

/-- The clamped square `t ↦ (max (-M) (min t M))²` is `2M`-Lipschitz. -/
theorem P1_lipschitz_clampSq {M : ℝ} (hM : 0 ≤ M) :
    LipschitzWith (2 * M).toNNReal (fun t : ℝ => (max (-M) (min t M)) ^ 2) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have hab := P1_abs_clamp_sub M x y
  have ha : |max (-M) (min x M)| ≤ M :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hb : |max (-M) (min y M)| ≤ M :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  calc |max (-M) (min x M) ^ 2 - max (-M) (min y M) ^ 2|
      = |max (-M) (min x M) + max (-M) (min y M)| *
          |max (-M) (min x M) - max (-M) (min y M)| := by
        rw [← abs_mul]; congr 1; ring
    _ ≤ (2 * M) * |x - y| :=
        mul_le_mul (by linarith [abs_add_le (max (-M) (min x M)) (max (-M) (min y M))]) hab
          (abs_nonneg _) (by positivity)

/-- On `(-M, M)` the clamped square is the square. -/
theorem P1_clampSq_eq {M t : ℝ} (ht : |t| < M) : (max (-M) (min t M)) ^ 2 = t ^ 2 := by
  rw [min_eq_left (abs_lt.1 ht).2.le, max_eq_right (abs_lt.1 ht).1.le]

/-- On `(-M, M)` Mathlib's totalized derivative of the clamped square is `2t`. -/
theorem P1_deriv_clampSq {M t : ℝ} (ht : |t| < M) :
    deriv (fun s : ℝ => (max (-M) (min s M)) ^ 2) t = 2 * t := by
  have hev : (fun s : ℝ => (max (-M) (min s M)) ^ 2) =ᶠ[𝓝 t] fun s => s ^ 2 := by
    filter_upwards [Ioo_mem_nhds (abs_lt.1 ht).1 (abs_lt.1 ht).2] with s hs
    exact P1_clampSq_eq (abs_lt.2 hs)
  rw [hev.deriv_eq, (hasDerivAt_pow 2 t).deriv]
  norm_num

/-- Linear combinations of locally `Lʳ` functions are locally `Lʳ`. -/
theorem P1_memLpLoc_lincomb {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} {hr : 1 ≤ r} {f g : (Fin n → ℝ) → F}
    (hf : MemLpLoc Ω r hr f) (hg : MemLpLoc Ω r hr g) (a b : ℝ) :
    MemLpLoc Ω r hr (fun x => a • f x + b • g x) :=
  fun V hV hVΩ => ((hf V hV hVΩ).const_smul a).add ((hg V hV hVΩ).const_smul b)

/-- Linear combinations of weak gradient pairs are weak gradient pairs. -/
theorem P1_hasWeakGradient_lincomb {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)} (hu : HasWeakGradient Ω u G)
    (hv : HasWeakGradient Ω v H) (a b : ℝ) :
    HasWeakGradient Ω (fun x => a * u x + b * v x) (fun x => a • G x + b • H x) := by
  intro i φ hφ hc hs
  obtain ⟨hu1, hu2, hu3⟩ := hu i φ hφ hc hs
  obtain ⟨hv1, hv2, hv3⟩ := hv i φ hφ hc hs
  have e1 : (fun x => (a * u x + b * v x) * fderiv ℝ φ x (Pi.single i 1)) =
      fun x => a * (u x * fderiv ℝ φ x (Pi.single i 1)) +
        b * (v x * fderiv ℝ φ x (Pi.single i 1)) := by
    funext x; ring
  have e2 : (fun x => (a • G x + b • H x) i * φ x) =
      fun x => a * (G x i * φ x) + b * (H x i * φ x) := by
    funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e1, e2]
  refine ⟨(hu1.const_mul a).add (hv1.const_mul b), (hu2.const_mul a).add (hv2.const_mul b), ?_⟩
  rw [integral_add (hu1.const_mul a) (hv1.const_mul b),
    integral_add (hu2.const_mul a) (hv2.const_mul b), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, hu3, hv3]
  ring

/-- Linear combinations of local `W^{1,r}` jets are local `W^{1,r}` jets. -/
theorem P1_lincomb_locJet {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} {hr : 1 ≤ r}
    {u v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolevLoc Ω r hr u G) (hv : MemSobolevLoc Ω r hr v H) (a b : ℝ) :
    MemSobolevLoc Ω r hr (fun x => a * u x + b * v x) (fun x => a • G x + b • H x) :=
  ⟨P1_memLpLoc_lincomb hu.1 hv.1 a b, P1_memLpLoc_lincomb hu.2.1 hv.2.1 a b,
    P1_hasWeakGradient_lincomb hu.2.2 hv.2.2 a b⟩

/-- On a finite measure, `L^∞` functions `u, v` and `Lʳ` fields `G, H` give `u v ∈ L^∞ ∩ Lʳ`
and `u H + v G ∈ Lʳ`. -/
theorem P1_memLp_mul {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] {p : ENNReal}
    {u v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)} (hu : MemLp u ⊤ μ)
    (hv : MemLp v ⊤ μ) (hG : MemLp G p μ) (hH : MemLp H p μ) :
    MemLp (fun x => u x * v x) ⊤ μ ∧ MemLp (fun x => u x * v x) p μ ∧
      MemLp (fun x => u x • H x + v x • G x) p μ := by
  have h : MemLp (fun x => u x * v x) ⊤ μ := hu.mul hv
  exact ⟨h, h.mono_exponent le_top, (hu.smul hH).add (hv.smul hG)⟩

/-- Restriction: a local `W^{1,r}` jet on `Ω` is a local `W^{1,r}` jet on every open `V ⊆ Ω`.
The integrands of the weak gradient identity vanish off `tsupport φ ⊆ V`. -/
theorem P1_locJet_restrict {Ω V : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} {hr : 1 ≤ r}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} (h : MemSobolevLoc Ω r hr u G)
    (hVΩ : (V : Set (Fin n → ℝ)) ⊆ Ω) : MemSobolevLoc V r hr u G := by
  refine ⟨fun W hW hWV => h.1 W hW (hWV.trans hVΩ), fun W hW hWV => h.2.1 W hW (hWV.trans hVΩ),
    fun i φ hφ hc hs => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2.2 i φ hφ hc (hs.trans hVΩ)
  refine ⟨IntegrableOn.mono_set h1 hVΩ, IntegrableOn.mono_set h2 hVΩ, ?_⟩
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hVΩ
      fun x hx => by rw [fderiv_of_notMem_tsupport ℝ fun h => hx.2 (hs h)]; simp,
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hVΩ
      fun x hx => by rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hs h)]; simp]
  exact h3

end P1Helpers

/-- Local algebra: two local `W^{1,r}` jets that are locally essentially bounded have a locally
essentially bounded local `W^{1,r}` product with gradient `u H + v G`, including `r = 1`. -/
theorem bounded_mul_locJet {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    (hr : 1 ≤ r) {u v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolevLoc Ω r hr u G) (hv : MemSobolevLoc Ω r hr v H)
    (bu : ∀ V : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (V : Set (Fin n → ℝ))) → closure (V : Set (Fin n → ℝ)) ⊆ Ω →
      MemLp u ⊤ (volume.restrict (V : Set (Fin n → ℝ))))
    (bv : ∀ V : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (V : Set (Fin n → ℝ))) → closure (V : Set (Fin n → ℝ)) ⊆ Ω →
      MemLp v ⊤ (volume.restrict (V : Set (Fin n → ℝ)))) :
    MemSobolevLoc Ω r hr (fun x => u x * v x) (fun x => u x • H x + v x • G x) ∧
      ∀ V : TopologicalSpace.Opens (Fin n → ℝ),
        IsCompact (closure (V : Set (Fin n → ℝ))) → closure (V : Set (Fin n → ℝ)) ⊆ Ω →
        MemLp (fun x => u x * v x) ⊤ (volume.restrict (V : Set (Fin n → ℝ))) := by
  have hL : ∀ V : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (V : Set (Fin n → ℝ))) → closure (V : Set (Fin n → ℝ)) ⊆ Ω →
      MemLp (fun x => u x * v x) ⊤ (volume.restrict (V : Set (Fin n → ℝ))) ∧
        MemLp (fun x => u x * v x) (ENNReal.ofReal r) (volume.restrict (V : Set (Fin n → ℝ))) ∧
        MemLp (fun x => u x • H x + v x • G x) (ENNReal.ofReal r)
          (volume.restrict (V : Set (Fin n → ℝ))) := by
    intro V hV hVΩ
    have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hV.measure_lt_top⟩
    exact P1_memLp_mul (bu V hV hVΩ) (bv V hV hVΩ) (hu.2.1 V hV hVΩ) (hv.2.1 V hV hVΩ)
  refine ⟨⟨fun V hV hVΩ => (hL V hV hVΩ).2.1, fun V hV hVΩ => (hL V hV hVΩ).2.2, ?_⟩,
    fun V hV hVΩ => (hL V hV hVΩ).1⟩
  intro i φ hφ hc hs
  obtain ⟨V₀, hVo, hφV, hVΩ, hVc⟩ :=
    exists_open_between_and_isCompact_closure hc Ω.isOpen hs
  let V : TopologicalSpace.Opens (Fin n → ℝ) := ⟨V₀, hVo⟩
  obtain ⟨Cu, hCu0, hCu⟩ := P1_ae_abs_le (bu V hVc hVΩ)
  obtain ⟨Cv, hCv0, hCv⟩ := P1_ae_abs_le (bv V hVc hVΩ)
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = Cu + Cv + 1 := ⟨_, rfl⟩
  have hM : 0 ≤ M := by rw [hMdef]; linarith
  have hF := P1_lipschitz_clampSq hM
  obtain ⟨i1, g1, e1⟩ :=
    (lipschitz_comp_locJet hr (P1_lincomb_locJet hu hv 1 1) hF).2.2 i φ hφ hc hs
  obtain ⟨i2, g2, e2⟩ :=
    (lipschitz_comp_locJet hr (P1_lincomb_locJet hu hv 1 (-1)) hF).2.2 i φ hφ hc hs
  simp only [Function.comp_apply] at i1 i2 g1 g2 e1 e2
  have hbd : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      x ∈ V₀ → |u x| ≤ Cu ∧ |v x| ≤ Cv := by
    have h1 := (ae_restrict_iff' hVo.measurableSet).1 hCu
    have h2 := (ae_restrict_iff' hVo.measurableSet).1 hCv
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2] with x hx1 hx2 hx
    exact ⟨hx1 hx, hx2 hx⟩
  have hpm : ∀ x, |u x| ≤ Cu → |v x| ≤ Cv →
      |1 * u x + 1 * v x| < M ∧ |1 * u x + -1 * v x| < M := by
    intro x h1 h2
    obtain ⟨h1a, h1b⟩ := abs_le.1 h1
    obtain ⟨h2a, h2b⟩ := abs_le.1 h2
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have hA : (fun x => 1 / 4 * ((max (-M) (min (1 * u x + 1 * v x) M)) ^ 2 *
        fderiv ℝ φ x (Pi.single i 1)) -
        1 / 4 * ((max (-M) (min (1 * u x + -1 * v x) M)) ^ 2 *
        fderiv ℝ φ x (Pi.single i 1))) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => u x * v x * fderiv ℝ φ x (Pi.single i 1) := by
    filter_upwards [hbd] with x hx
    by_cases hxV : x ∈ V₀
    · obtain ⟨h1, h2⟩ := hx hxV
      obtain ⟨hp, hm⟩ := hpm x h1 h2
      rw [P1_clampSq_eq hp, P1_clampSq_eq hm]
      ring
    · have h0 : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ fun h => hxV (hφV h)
      simp [h0]
  have hB : (fun x => 1 / 4 * ((deriv (fun s : ℝ => (max (-M) (min s M)) ^ 2)
        (1 * u x + 1 * v x) • ((1 : ℝ) • G x + (1 : ℝ) • H x)) i * φ x) -
        1 / 4 * ((deriv (fun s : ℝ => (max (-M) (min s M)) ^ 2)
        (1 * u x + -1 * v x) • ((1 : ℝ) • G x + (-1 : ℝ) • H x)) i * φ x))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => (u x • H x + v x • G x) i * φ x := by
    filter_upwards [hbd] with x hx
    by_cases hxV : x ∈ V₀
    · obtain ⟨h1, h2⟩ := hx hxV
      obtain ⟨hp, hm⟩ := hpm x h1 h2
      rw [P1_deriv_clampSq hp, P1_deriv_clampSq hm]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxV (hφV h)
      simp [h0]
  have iA := ((i1.const_mul (1 / 4)).sub (i2.const_mul (1 / 4))).congr hA
  have iB := ((g1.const_mul (1 / 4)).sub (g2.const_mul (1 / 4))).congr hB
  refine ⟨iA, iB, ?_⟩
  rw [← integral_congr_ae hA, ← integral_congr_ae hB,
    integral_sub (i1.const_mul (1 / 4)) (i2.const_mul (1 / 4)),
    integral_sub (g1.const_mul (1 / 4)) (g2.const_mul (1 / 4)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, e1, e2]
  ring

end PLaplace

end
