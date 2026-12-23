/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ApproximateData
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.ConcentrationLimits
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation

/-!
# Concentration of the singular densities

The positive and negative approximate measures concentrate where the
solution values tend to positive and negative infinity, respectively.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

private theorem DE1_choose_tail_cutoffs {n : ℕ} (hn : 2 ≤ n)
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} (hΛ : 0 < Λ) {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {f : (Fin n → ℝ) → ℝ} (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {w : ℕ → SobolevSpace Ω p}
    {C : ℝ}
    (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((w j).grad x)) atTop (𝓝 (G x)))
    (hUg : ∀ k : ℝ, 0 < k → ∃ V : SobolevSpace Ω p,
      (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator G)
    {Eg : (Fin n → ℝ) → ℝ} (hEg : Integrable Eg (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgl : MemLp (fun x => len (g x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hum : AEStronglyMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    {K : Set (Fin n → ℝ)} (hKc : IsCompact K)
    (hK0 : (volume.restrict (Ω : Set (Fin n → ℝ))) K = 0)
    {χ : (Fin n → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχb : ∀ x, |χ x| ≤ 1) {r : ℝ} (hr : 0 < r)
    (hrΩ : Metric.thickening r K ⊆ (Ω : Set (Fin n → ℝ)))
    {ψs : ℕ → (Fin n → ℝ) → ℝ}
    (hψs : ∀ m, ContDiff ℝ ∞ (ψs m) ∧ HasCompactSupport (ψs m) ∧
      tsupport (ψs m) ⊆ Metric.thickening (r / ((m : ℝ) + 1)) K ∧
      (∀ x, 0 ≤ ψs m x ∧ ψs m x ≤ 1) ∧
      (∀ x ∈ K, ψs m x = 1) ∧
      ∫⁻ x, ENNReal.ofReal (len (fun i => fderiv ℝ (ψs m) x (Pi.single i 1)) ^ p) ≤
        ENNReal.ofReal (1 / ((m : ℝ) + 1)))
    {M η : ℝ} (hM0 : 0 < M) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∃ ψ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Metric.thickening r K ∧
      tsupport ψ ⊆ (Ω : Set (Fin n → ℝ)) ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      (∀ x ∈ K, ψ x = 1) ∧
      (∀ N : ℕ, Continuous (fun t : ℝ => max (-1) (min 0 (t + (N : ℝ))))) ∧
      (∀ (N : ℕ) (t : ℝ), |max (-1) (min 0 (t + (N : ℝ)))| ≤ 1) ∧
      Continuous (fun t : ℝ => max 0 (min (min 1 (t + (N₀ : ℝ) + 2)) (M + 1 - t))) ∧
      (∀ t, |max 0 (min (min 1 (t + (N₀ : ℝ) + 2)) (M + 1 - t))| ≤ 1) ∧
      |((∫ x in (Ω : Set (Fin n → ℝ)), f x * (max (-1) (min 0 (u x + (N₀ : ℝ))) * χ x)) +
        (∫ x in (Ω : Set (Fin n → ℝ)), max (-1) (min 0 (u x + (N₀ : ℝ))) *
          dot (g x - a x (G x)) (fun i => fderiv ℝ χ x (Pi.single i 1))) +
        ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (1 - (N₀ : ℝ) - u x)) * Eg x)| < η ∧
      |((∫ x in (Ω : Set (Fin n → ℝ)), f x * (max (-1) (min 0 (u x + ((N₀ : ℝ) + 1))) * χ x)) +
        (∫ x in (Ω : Set (Fin n → ℝ)), max (-1) (min 0 (u x + ((N₀ : ℝ) + 1))) *
          dot (g x - a x (G x)) (fun i => fderiv ℝ χ x (Pi.single i 1))) +
        ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (1 - ((N₀ : ℝ) + 1) - u x)) * Eg x)| < η ∧
      |((∫ x in (Ω : Set (Fin n → ℝ)), ψ x * Eg x) +
        (∫ x in (Ω : Set (Fin n → ℝ)),
          max 0 (min (min 1 (u x + (N₀ : ℝ) + 2)) (M + 1 - u x)) *
            dot (a x (G x) - g x) (fun i => fderiv ℝ ψ x (Pi.single i 1)))) -
        ∫ x in (Ω : Set (Fin n → ℝ)),
          f x * (max 0 (min (min 1 (u x + (N₀ : ℝ) + 2)) (M + 1 - u x)) * ψ x)| < η := by
  -- the far-tail level `L = N₀`
  obtain ⟨hIχ, -, -⟩ := DE1_tendsto_flux_sub hn hΩ hp hpn ha hΛ hk₀ hgrow hC hu hG hg
    (h := fun _ => (1 : ℝ)) continuous_const (Ch := 1) (fun _ => by norm_num) hχ hχc
  have hIχ' : Integrable (fun x => dot (g x - a x (G x)) (fun i => fderiv ℝ χ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hIχ.neg.congr (Eventually.of_forall fun x => by
      simp only [Pi.neg_apply]
      rw [dot_sub_left, dot_sub_left]
      ring)
  have hfχ : Integrable (fun x => f x * χ x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hf hχ.continuous.aestronglyMeasurable
      (Eventually.of_forall hχb)).congr (Eventually.of_forall fun x => by ring)
  have hθc : ∀ N : ℕ, Continuous (fun t : ℝ => max (-1) (min 0 (t + (N : ℝ)))) := fun N =>
    continuous_const.max (continuous_const.min (continuous_id.add continuous_const))
  have hθb : ∀ (N : ℕ) (t : ℝ), |max (-1) (min 0 (t + (N : ℝ)))| ≤ 1 := fun N t =>
    abs_le.2 ⟨((DE1_theta N).2.2.1 t).1, by linarith [((DE1_theta N).2.2.1 t).2]⟩
  have hR : Tendsto (fun N : ℕ =>
      (∫ x in (Ω : Set (Fin n → ℝ)), f x * (max (-1) (min 0 (u x + (N : ℝ))) * χ x)) +
      (∫ x in (Ω : Set (Fin n → ℝ)), max (-1) (min 0 (u x + (N : ℝ))) *
        dot (g x - a x (G x)) (fun i => fderiv ℝ χ x (Pi.single i 1))) +
      ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (1 - (N : ℝ) - u x)) * Eg x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => ∫ x in (Ω : Set (Fin n → ℝ)),
        max (-1) (min 0 (u x + (N : ℝ))) * (f x * χ x)) atTop (𝓝 0) :=
      DE1_tendsto_vanish (hN := fun N t => max (-1) (min 0 (t + (N : ℝ)))) hum hθc hθb
        DE1_theta_tendsto hfχ
    have h2 : Tendsto (fun N : ℕ => ∫ x in (Ω : Set (Fin n → ℝ)),
        max (-1) (min 0 (u x + (N : ℝ))) *
          dot (g x - a x (G x)) (fun i => fderiv ℝ χ x (Pi.single i 1))) atTop (𝓝 0) :=
      DE1_tendsto_vanish (hN := fun N t => max (-1) (min 0 (t + (N : ℝ)))) hum hθc hθb
        DE1_theta_tendsto hIχ'
    have h3 : Tendsto (fun N : ℕ => ∫ x in (Ω : Set (Fin n → ℝ)),
        max 0 (min 1 (1 - (N : ℝ) - u x)) * Eg x) atTop (𝓝 0) :=
      DE1_tendsto_vanish (hN := fun N t => max 0 (min 1 (1 - (N : ℝ) - t))) hum
        (fun N => (DE1_mcut N).1)
        (fun N t => abs_le.2 ⟨by linarith [((DE1_mcut N).2.1 t).1], ((DE1_mcut N).2.1 t).2⟩)
        DE1_mcut_tendsto hEg
    have h4 := (h1.add h2).add h3
    rw [add_zero, add_zero] at h4
    refine h4.congr fun N => ?_
    have e : ∫ x in (Ω : Set (Fin n → ℝ)), max (-1) (min 0 (u x + (N : ℝ))) * (f x * χ x) =
        ∫ x in (Ω : Set (Fin n → ℝ)), f x * (max (-1) (min 0 (u x + (N : ℝ))) * χ x) :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [e]
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hR) η hη
  have hR0 := hN₀ N₀ le_rfl
  have hR1 := hN₀ (N₀ + 1) (by omega)
  rw [Real.dist_eq, sub_zero] at hR0 hR1
  push_cast at hR1
  have hL0 : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg _
  -- the capacity cutoff `ψ`
  obtain ⟨hSl, hSb, -, hSK0, hSk0, -⟩ := DE1_scut hL0 hM0
  have hSc : Continuous (fun t : ℝ => max 0 (min (min 1 (t + (N₀ : ℝ) + 2)) (M + 1 - t))) :=
    hSl.continuous
  have hSabs : ∀ t, |max 0 (min (min 1 (t + (N₀ : ℝ) + 2)) (M + 1 - t))| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [(hSb t).1], (hSb t).2⟩
  have hk : (0 : ℝ) < (N₀ : ℝ) + M + 2 := by linarith
  obtain ⟨Vk, hVk⟩ := hUg _ hk
  have hA : MemLp (fun x => len (a x (WithLp.ofLp (Vk.grad x))) + len (g x))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_memLp_flux hp ha hk₀ hgrow Vk).add hgl
  have hA0 : ∀ x, 0 ≤ len (a x (WithLp.ofLp (Vk.grad x))) + len (g x) := fun x =>
    add_nonneg (len_nonneg _) (len_nonneg _)
  have hDψc : ∀ m, Continuous fun x =>
      (fun i => fderiv ℝ (ψs m) x (Pi.single i 1) : Fin n → ℝ) := fun m =>
    continuous_pi fun i => ((hψs m).1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDψs : ∀ m, HasCompactSupport fun x =>
      (fun i => fderiv ℝ (ψs m) x (Pi.single i 1) : Fin n → ℝ) := fun m =>
    ((hψs m).2.1.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ => fun i => L (Pi.single i 1)) (by
        funext i
        simp)
  have hlen0 : len (fun _ : Fin n => (0 : ℝ)) = 0 := by
    have h := DE1_len_smul 0 (fun _ : Fin n => (0 : ℝ))
    rw [abs_zero, zero_mul] at h
    convert h using 2
    funext i
    simp
  have hΦ : ∀ m, MemLp (fun x => len (fun i => fderiv ℝ (ψs m) x (Pi.single i 1)))
      (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun m =>
    ((DE1_continuous_len.comp (hDψc m)).memLp_of_hasCompactSupport
      ((hDψs m).comp_left (g := fun v : Fin n → ℝ => len v) hlen0)).restrict _
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    ((Real.HolderConjugate.conjExponent hp).symm).ennrealOfReal
  have hGm : AEStronglyMeasurable G (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (PiLp.continuous_ofLp 2
        _).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _)) hG
  have haGm : AEStronglyMeasurable (fun x => a x (G x) - g x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (aestronglyMeasurable_caratheodory_comp ha hGm).sub hg.aestronglyMeasurable
  have hZ2 : Tendsto (fun m => ∫ x in (Ω : Set (Fin n → ℝ)),
      max 0 (min (min 1 (u x + (N₀ : ℝ) + 2)) (M + 1 - u x)) *
        dot (a x (G x) - g x) (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))) atTop (𝓝 0) := by
    have hH : Tendsto (fun m => ∫ x in (Ω : Set (Fin n → ℝ)),
        (len (a x (WithLp.ofLp (Vk.grad x))) + len (g x)) *
          len (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))) atTop (𝓝 0) :=
      DE1_tendsto_holder hp hA hA0 hΦ (fun m x => len_nonneg _)
        (fun m => (hψs m).2.2.2.2.2)
    refine squeeze_zero_norm (fun m => ?_) hH
    have hmeas : AEStronglyMeasurable (fun x =>
        max 0 (min (min 1 (u x + (N₀ : ℝ) + 2)) (M + 1 - u x)) *
          dot (a x (G x) - g x) (fun i => fderiv ℝ (ψs m) x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (hSc.comp_aestronglyMeasurable hum).mul (continuous_dot.comp_aestronglyMeasurable
        (haGm.prodMk (hDψc m).aestronglyMeasurable))
    have hpt : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        ‖max 0 (min (min 1 (u x + (N₀ : ℝ) + 2)) (M + 1 - u x)) *
          dot (a x (G x) - g x) (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))‖ ≤
        (len (a x (WithLp.ofLp (Vk.grad x))) + len (g x)) *
          len (fun i => fderiv ℝ (ψs m) x (Pi.single i 1)) := by
      filter_upwards [hVk] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hux : |u x| < (N₀ : ℝ) + M + 2
      · have hGx : G x = WithLp.ofLp (Vk.grad x) := by
          rw [hx, Set.indicator_of_mem (show x ∈ {x | |u x| < (N₀ : ℝ) + M + 2} from hux)]
        rw [hGx]
        have h1 := hSabs (u x)
        have h2 := abs_dot_le (a x (WithLp.ofLp (Vk.grad x)) - g x)
          (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))
        have h3 := DE1_len_sub_le (a x (WithLp.ofLp (Vk.grad x))) (g x)
        calc |max 0 (min (min 1 (u x + (N₀ : ℝ) + 2)) (M + 1 - u x))| *
              |dot (a x (WithLp.ofLp (Vk.grad x)) - g x)
                (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))|
            ≤ 1 * ((len (a x (WithLp.ofLp (Vk.grad x))) + len (g x)) *
              len (fun i => fderiv ℝ (ψs m) x (Pi.single i 1))) :=
              mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_right h3 (len_nonneg _)))
                (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      · have hS0 : max 0 (min (min 1 (u x + (N₀ : ℝ) + 2)) (M + 1 - u x)) = 0 := by
          rcases le_abs'.1 (not_lt.1 hux) with h | h
          · exact hSk0 _ (by linarith)
          · exact hSK0 _ h
        rw [hS0, abs_zero, zero_mul]
        exact mul_nonneg (hA0 x) (len_nonneg _)
    have hAΦ := hA.integrable_mul (hΦ m)
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (hAΦ.mono' hmeas.norm (hpt.mono fun x hx => by rwa [norm_norm])) hAΦ hpt)
  have hZ1 : Tendsto (fun m => ∫ x in (Ω : Set (Fin n → ℝ)), ψs m x * Eg x) atTop (𝓝 0) :=
    DE1_tendsto_psi_int hKc.isClosed hK0 hr (fun m => (hψs m).1.continuous)
      (fun m => (hψs m).2.2.1) (fun m => (hψs m).2.2.2.1) hEg
  have hfS : Integrable (fun x => f x * max 0 (min (min 1 (u x + (N₀ : ℝ) + 2)) (M + 1 - u x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hf (hSc.comp_aestronglyMeasurable hum)
      (Eventually.of_forall fun x => hSabs (u x))).congr (Eventually.of_forall fun x => by
        simp only
        ring)
  have hZ3 : Tendsto (fun m => ∫ x in (Ω : Set (Fin n → ℝ)),
      f x * (max 0 (min (min 1 (u x + (N₀ : ℝ) + 2)) (M + 1 - u x)) * ψs m x)) atTop (𝓝 0) := by
    have h := DE1_tendsto_psi_int hKc.isClosed hK0 hr (fun m => (hψs m).1.continuous)
      (fun m => (hψs m).2.2.1) (fun m => (hψs m).2.2.2.1) hfS
    refine h.congr fun m => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  have hZ := (hZ1.add hZ2).sub hZ3
  rw [add_zero, sub_zero] at hZ
  obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.1 hZ) η hη
  have hZ0 := hm₀ m₀ le_rfl
  rw [Real.dist_eq, sub_zero] at hZ0
  obtain ⟨hψ, hψc, hψsupp, hψ01, hψK, -⟩ := hψs m₀
  set ψ := ψs m₀ with hψdef
  have hψth : tsupport ψ ⊆ Metric.thickening r K := hψsupp.trans (Metric.thickening_mono
    (div_le_self hr.le (by linarith [(Nat.cast_nonneg m₀ : (0 : ℝ) ≤ m₀)])) K)
  have hψΩ : tsupport ψ ⊆ (Ω : Set (Fin n → ℝ)) := hψth.trans hrΩ
  exact ⟨N₀, ψ, hψ, hψc, hψth, hψΩ, hψ01, hψK, hθc, hθb, hSc, hSabs, hR0, hR1, hZ0⟩

private theorem DE1_cutoff_integral_bound {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {μ : Measure ↥(Problem.dirichlet.carrier Ω)} [IsFiniteMeasure μ] {S : Set (Fin n → ℝ)}
    {η : ℝ} (hη : 0 ≤ η) (hSm : MeasurableSet S)
    {φ : (Fin n → ℝ) → ℝ} (hφ : Continuous φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (hφS : ∀ x ∉ S, φ x = 0)
    (hμ : μ (Subtype.val ⁻¹' S) ≤ ENNReal.ofReal η) :
    (∫ x, φ (x : Fin n → ℝ) ∂μ) ≤ η := by
  have hS : MeasurableSet (Subtype.val ⁻¹' S : Set ↥(Problem.dirichlet.carrier Ω)) :=
    hSm.preimage measurable_subtype_coe
  calc
    _ ≤ ∫ x, (Subtype.val ⁻¹' S : Set ↥(Problem.dirichlet.carrier Ω)).indicator 1 x ∂μ := by
      refine integral_mono (Integrable.of_bound
        (hφ.comp continuous_subtype_val).aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hφ0 _)]; exact hφ1 _))
        ((integrable_const 1).indicator hS) (fun x => ?_)
      by_cases hx : (x : Fin n → ℝ) ∈ S
      · rw [Set.indicator_of_mem (show x ∈ Subtype.val ⁻¹' S from hx)]
        exact hφ1 _
      · rw [Set.indicator_of_notMem (show x ∉ Subtype.val ⁻¹' S from hx), hφS _ hx]
    _ = μ.real (Subtype.val ⁻¹' S) := integral_indicator_one hS
    _ ≤ η := ENNReal.toReal_le_of_le_ofReal hη hμ

/-- Concentration of the positive approximate densities, for an abstract approximating scheme:
`∫_{w_j < M} ρP_j → 0` for every `M > 0`. For `η > 0` take a compact polar `K` carrying `μp` up to
`η`, with a neighbourhood of `μm`-measure `≤ η`, the smooth cutoff `χ` around `K` there, a far-tail
level `L` (`DE1_tail_le` at `L` and `L + 1`, whose limits tend to `∫ χ dμm` as `L → ∞`) and a
capacity cutoff `ψ ≤ χ` of `K` (`DE1_mid_le`, whose limit terms tend to `0` with the energy of
`ψ`); `DE1_bad_le` bounds the bad mass by a sequence whose limit is at most `7 η`. -/
theorem DE1_conc_pos {n : ℕ} (hn : 2 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      ν * len z ^ p ≤ dot (a x z) z)
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {f : (Fin n → ℝ) → ℝ} (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    {fj : ℕ → (Fin n → ℝ) → ℝ}
    (hfjm : ∀ j, AEStronglyMeasurable (fj j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfjle : ∀ j x, |fj j x| ≤ |f x|)
    (hfjlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => fj j x) atTop (𝓝 (f x)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {ρP ρM : ℕ → (Fin n → ℝ) → NNReal}
    (hρPm : ∀ j, Measurable (ρP j)) (hρMm : ∀ j, Measurable (ρM j))
    (hiP : ∀ j, Integrable (fun x => (ρP j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hiM : ∀ j, Integrable (fun x => (ρM j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hP : Tendsto (fun j => DE1_densityMeasure (ρP j) (hiP j)) atTop (𝓝 μp))
    (hM : Tendsto (fun j => DE1_densityMeasure (ρM j) (hiM j)) atTop (𝓝 μm))
    {w : ℕ → SobolevSpace Ω p}
    (hw : ∀ j (z : SobolevSpace Ω p), z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), (fj j x + (ρP j x : ℝ) - (ρM j x : ℝ)) * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    {C : ℝ}
    (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((w j).grad x)) atTop (𝓝 (G x)))
    (hUg : ∀ k : ℝ, 0 < k → ∃ V : SobolevSpace Ω p,
      (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator G)
    (hcar : ∀ η : ℝ, 0 < η → ∃ K : Set (Fin n → ℝ), IsCompact K ∧
      K ⊆ (Ω : Set (Fin n → ℝ)) ∧ IsPolar p K ∧
      (μp : Measure ↥(Problem.dirichlet.carrier Ω)) (Subtype.val ⁻¹' K)ᶜ ≤ ENNReal.ofReal η ∧
      ∃ V : Set (Fin n → ℝ), IsOpen V ∧ K ⊆ V ∧
        (μm : Measure ↥(Problem.dirichlet.carrier Ω)) (Subtype.val ⁻¹' V) ≤ ENNReal.ofReal η)
    {M : ℝ} (hM0 : 0 < M) :
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      {x | (w j).value x < M}.indicator (fun x => (ρP j x : ℝ)) x) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hn0 : 0 < n := by omega
  have hp0 : 0 < p := by linarith
  -- the Young correction `E_g = c |g|^{p'}`
  obtain ⟨cY, hcY0, hcY⟩ := DE1_young_eps hp hν
  set Eg : (Fin n → ℝ) → ℝ := fun x => cY * len (g x) ^ (p / (p - 1)) with hEgdef
  have hEg0 : ∀ x, 0 ≤ Eg x := fun x => mul_nonneg hcY0 (Real.rpow_nonneg (len_nonneg _) _)
  have hgl : MemLp (fun x => len (g x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have hE := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hg
    exact hE.norm.ae_eq (Eventually.of_forall fun x => by
      simp only
      rw [norm_ofLp_eq_len]
      rfl)
  have hEg : Integrable Eg (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have h1 := hgl.integrable_norm_rpow (ENNReal.ofReal_pos.2 (by
      have : 0 < p - 1 := by linarith
      positivity)).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by
      have : 0 < p - 1 := by linarith
      positivity)] at h1
    exact (h1.const_mul cY).congr (Eventually.of_forall fun x => by
      simp only [hEgdef, norm_len])
  have hY : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      0 ≤ dot (a x z) z - dot (g x) z + Eg x := by
    filter_upwards [hcoer] with x hx z
    have h1 := hx z
    have h2 := (abs_le.1 (abs_dot_le (g x) z)).2
    have h3 := hcY (len z) (len (g x)) (len_nonneg _) (len_nonneg _)
    simp only [hEgdef]
    nlinarith
  have hfj : ∀ j, Integrable (fj j) (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    hf.abs.mono' (hfjm j) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hfjle j x)
  have hT : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) :=
    fun j k hk => by
    obtain ⟨v, hv0, hvv, -⟩ := hC j k hk
    exact ⟨v, hv0, hvv⟩
  have hwm : ∀ j, AEStronglyMeasurable (fun x => (w j).value x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j => Lp.aestronglyMeasurable _
  have hum : AEStronglyMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop hwm hu
  -- reduction to `∀ ε > 0, eventually < ε`
  have hnn : ∀ j, 0 ≤ ∫ x in (Ω : Set (Fin n → ℝ)),
      {x | (w j).value x < M}.indicator (fun x => (ρP j x : ℝ)) x := fun j =>
    integral_nonneg fun x => Set.indicator_nonneg (fun x _ => (ρP j x).2) x
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun j => lt_of_lt_of_le hb (hnn j),
    fun ε hε => ?_⟩
  set η : ℝ := ε / 8 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨K, hKc, hKΩ, hKp, hKμp, V, hVo, hKV, hVμm⟩ := hcar η hη
  obtain ⟨χ, hχ, hχc, hχs, hχ01, r, hr, hχ1⟩ :=
    DE1_exists_chi hKc (hVo.inter Ω.isOpen) (Set.subset_inter hKV hKΩ)
  have hrΩ : Metric.thickening r K ⊆ (Ω : Set (Fin n → ℝ)) := fun x hx =>
    (hχs (subset_tsupport _ (by
      rw [Function.mem_support, hχ1 x hx]
      norm_num))).2
  obtain ⟨ψs, hψs⟩ := DE1_exists_psi hn0 hp hΩ hKc hKp hr hrΩ
  have hK0 : (volume.restrict (Ω : Set (Fin n → ℝ))) K = 0 :=
    measure_mono_null_ae (Eventually.of_forall fun _ h => h)
      (Measure.restrict_le_self.absolutelyContinuous (DE1_volume_eq_zero_of_isPolar hKp))
  have hχb : ∀ x, |χ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [hχ01 x], (hχ01 x).2⟩
  obtain ⟨N₀, ψ, hψ, hψc, hψth, hψΩ, hψ01, hψK, hθc, hθb, hSc, hSabs, hR0, hR1, hZ0⟩ :=
    DE1_choose_tail_cutoffs hn hΩ hp hpn ha hΛ hk₀ hgrow hf hg hC hu hG hUg
      hEg hgl hum hKc hK0 hχ hχc hχb hr hrΩ hψs hM0 hη
  have hL0 : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg _
  have hψχ : ∀ x, ψ x ≤ χ x := fun x => by
    by_cases hx : x ∈ tsupport ψ
    · rw [hχ1 x (hψth hx)]
      exact (hψ01 x).2
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact (hχ01 x).1
  have hψb : ∀ x, |ψ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [hψ01 x], (hψ01 x).2⟩
  -- the measure side
  have hT1 := DE1_cutoff_integral_bound (φ := fun x => 1 - ψ x) hη.le
    hKc.isClosed.measurableSet.compl
    (continuous_const.sub hψ.continuous) (fun x => by linarith [(hψ01 x).2])
    (fun x => by linarith [(hψ01 x).1])
    (fun x hx => sub_eq_zero.mpr (hψK x (by simpa using hx)).symm)
    hKμp
  have hχμ := DE1_cutoff_integral_bound hη.le hVo.measurableSet hχ.continuous
    (fun x => (hχ01 x).1) (fun x => (hχ01 x).2)
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hχs h).1)) hVμm
  have hψμ : ∫ x, ψ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)) ≤
      ∫ x, χ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)) :=
    integral_mono (Integrable.of_bound ((hψ.continuous.comp
        continuous_subtype_val).aestronglyMeasurable)
      1 (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hψb _))
      (Integrable.of_bound ((hχ.continuous.comp continuous_subtype_val).aestronglyMeasurable)
      1 (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hχb _))
      fun x => hψχ _
  -- the limits of the terms of the bound
  have t1 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), (ρP j x : ℝ) * (1 - ψ x)) atTop
      (𝓝 (∫ x, (1 - ψ (x : Fin n → ℝ)) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω)))) :=
    DE1_tendsto_narrow hρPm hiP hP (φ := fun x => 1 - ψ x) (continuous_const.sub hψ.continuous)
      (C := 1) (fun x => abs_le.2 ⟨by linarith [hψ01 x], by linarith [hψ01 x]⟩)
  have x2 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), (ρM j x : ℝ) * χ x) atTop
      (𝓝 (∫ x, χ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)))) :=
    DE1_tendsto_narrow hρMm hiM hM hχ.continuous hχb
  have t8 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), (ρM j x : ℝ) * ψ x) atTop
      (𝓝 (∫ x, ψ (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)))) :=
    DE1_tendsto_narrow hρMm hiM hM hψ.continuous hψb
  have hθc' : Continuous (fun t : ℝ => max (-1) (min 0 (t + ((N₀ : ℝ) + 1)))) :=
    continuous_const.max (continuous_const.min (continuous_id.add continuous_const))
  have hθb' : ∀ t : ℝ, |max (-1) (min 0 (t + ((N₀ : ℝ) + 1)))| ≤ 1 := fun t =>
    abs_le.2 ⟨((DE1_theta ((N₀ : ℝ) + 1)).2.2.1 t).1,
      by linarith [((DE1_theta ((N₀ : ℝ) + 1)).2.2.1 t).2]⟩
  have hmb : ∀ (L t : ℝ), |max 0 (min 1 (1 - L - t))| ≤ 1 := fun L t =>
    abs_le.2 ⟨by linarith [((DE1_mcut L).2.1 t).1], ((DE1_mcut L).2.1 t).2⟩
  have x1 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      fj j x * (max (-1) (min 0 ((w j).value x + (N₀ : ℝ))) * χ x)) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), f x * (max (-1) (min 0 (u x + (N₀ : ℝ))) * χ x))) :=
    DE1_tendsto_fj_mul hf hfjm hfjle hfjlim hwm hu (h := fun t => max (-1) (min 0 (t + (N₀ : ℝ))))
      (hθc N₀) (hθb N₀) hχ.continuous.aestronglyMeasurable hχb
  have y1 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      fj j x * (max (-1) (min 0 ((w j).value x + ((N₀ : ℝ) + 1))) * χ x)) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)),
        f x * (max (-1) (min 0 (u x + ((N₀ : ℝ) + 1))) * χ x))) :=
    DE1_tendsto_fj_mul hf hfjm hfjle hfjlim hwm hu
      (h := fun t => max (-1) (min 0 (t + ((N₀ : ℝ) + 1)))) hθc' hθb'
      hχ.continuous.aestronglyMeasurable hχb
  have x3 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      max (-1) (min 0 ((w j).value x + (N₀ : ℝ))) *
        dot (g x - a x (WithLp.ofLp ((w j).grad x))) (fun i => fderiv ℝ χ x (Pi.single i 1)))
      atTop (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), max (-1) (min 0 (u x + (N₀ : ℝ))) *
        dot (g x - a x (G x)) (fun i => fderiv ℝ χ x (Pi.single i 1)))) :=
    (DE1_tendsto_flux_sub hn hΩ hp hpn ha hΛ hk₀ hgrow hC hu hG hg
      (h := fun t => max (-1) (min 0 (t + (N₀ : ℝ)))) (hθc N₀) (hθb N₀) hχ hχc).2.2
  have y3 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      max (-1) (min 0 ((w j).value x + ((N₀ : ℝ) + 1))) *
        dot (g x - a x (WithLp.ofLp ((w j).grad x))) (fun i => fderiv ℝ χ x (Pi.single i 1)))
      atTop (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), max (-1) (min 0 (u x + ((N₀ : ℝ) + 1))) *
        dot (g x - a x (G x)) (fun i => fderiv ℝ χ x (Pi.single i 1)))) :=
    (DE1_tendsto_flux_sub hn hΩ hp hpn ha hΛ hk₀ hgrow hC hu hG hg
      (h := fun t => max (-1) (min 0 (t + ((N₀ : ℝ) + 1)))) hθc' hθb' hχ hχc).2.2
  have x4 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      max 0 (min 1 (1 - (N₀ : ℝ) - (w j).value x)) * Eg x) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (1 - (N₀ : ℝ) - u x)) * Eg x)) :=
    DE1_tendsto_comp_mul hwm hu (h := fun t => max 0 (min 1 (1 - (N₀ : ℝ) - t)))
      (DE1_mcut _).1 (hmb _) hEg
  have y4 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      max 0 (min 1 (1 - ((N₀ : ℝ) + 1) - (w j).value x)) * Eg x) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (1 - ((N₀ : ℝ) + 1) - u x)) * Eg x)) :=
    DE1_tendsto_comp_mul hwm hu (h := fun t => max 0 (min 1 (1 - ((N₀ : ℝ) + 1) - t)))
      (DE1_mcut _).1 (hmb _) hEg
  have t6 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      max 0 (min (min 1 ((w j).value x + (N₀ : ℝ) + 2)) (M + 1 - (w j).value x)) *
        dot (a x (WithLp.ofLp ((w j).grad x)) - g x) (fun i => fderiv ℝ ψ x (Pi.single i 1)))
      atTop (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)),
        max 0 (min (min 1 (u x + (N₀ : ℝ) + 2)) (M + 1 - u x)) *
          dot (a x (G x) - g x) (fun i => fderiv ℝ ψ x (Pi.single i 1)))) :=
    (DE1_tendsto_flux_sub hn hΩ hp hpn ha hΛ hk₀ hgrow hC hu hG hg
      (h := fun t => max 0 (min (min 1 (t + (N₀ : ℝ) + 2)) (M + 1 - t))) hSc hSabs hψ hψc).2.1
  have t7 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      fj j x * (max 0 (min (min 1 ((w j).value x + (N₀ : ℝ) + 2)) (M + 1 - (w j).value x)) *
        ψ x)) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)),
        f x * (max 0 (min (min 1 (u x + (N₀ : ℝ) + 2)) (M + 1 - u x)) * ψ x))) :=
    DE1_tendsto_fj_mul hf hfjm hfjle hfjlim hwm hu
      (h := fun t => max 0 (min (min 1 (t + (N₀ : ℝ) + 2)) (M + 1 - t))) hSc hSabs
      hψ.continuous.aestronglyMeasurable hψb
  have hb := (((((t1.add (((x1.add x2).add x3).add x4)).add (((y1.add x2).add y3).add y4)).add
    (tendsto_const_nhds (x := ∫ x in (Ω : Set (Fin n → ℝ)), ψ x * Eg x))).add t6).sub t7).add t8
  refine (hb.eventually (gt_mem_nhds ?_)).mono fun j hj => lt_of_le_of_lt
    (DE1_bad_le hΩ hp ha hk₀ hgrow hg hEg hEg0 hY (hfj j) (hiP j) (hiM j) (w j) (hw j) (hT j)
      hχ hχc (hχs.trans Set.inter_subset_right) hχ01 hψ hψc hψΩ hψ01 hψχ hL0 hM0) hj
  rw [abs_lt] at hR0 hR1 hZ0
  linarith [hR0.2, hR1.2, hZ0.2, hηdef]

/-- `dot (-ξ) η = -dot ξ η`. -/
theorem DE1_dot_neg_left {n : ℕ} (ξ η : Fin n → ℝ) : dot (-ξ) η = -dot ξ η := by
  rw [← neg_one_smul ℝ ξ, DE1_dot_smul_left]
  ring

/-- `dot ξ (-η) = -dot ξ η`. -/
theorem DE1_dot_neg_right {n : ℕ} (ξ η : Fin n → ℝ) : dot ξ (-η) = -dot ξ η := by
  rw [← neg_one_smul ℝ η, dot_smul]
  ring

/-- `len (-ξ) = len ξ`. -/
theorem DE1_len_neg {n : ℕ} (ξ : Fin n → ℝ) : len (-ξ) = len ξ := by
  rw [← neg_one_smul ℝ ξ, DE1_len_smul, abs_neg, abs_one, one_mul]

/-- The truncation is odd. -/
theorem DE1_trunc_neg (k : ℝ) (hk : 0 < k) (t : ℝ) : trunc k hk (-t) = -trunc k hk t := by
  unfold trunc
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- Concentration of the negative densities on the large negative values: the reflection
`w ↦ -w`, `a(x, z) ↦ -a(x, -z)`, `(f, g, ρP, ρM, μp, μm) ↦ (-f, -g, ρM, ρP, μm, μp)` of
`DE1_conc_pos`. -/
theorem DE1_conc_neg {n : ℕ} (hn : 2 ≤ n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ)) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      ν * len z ^ p ≤ dot (a x z) z)
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {f : (Fin n → ℝ) → ℝ} (hf : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    {fj : ℕ → (Fin n → ℝ) → ℝ}
    (hfjm : ∀ j, AEStronglyMeasurable (fj j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfjle : ∀ j x, |fj j x| ≤ |f x|)
    (hfjlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => fj j x) atTop (𝓝 (f x)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {ρP ρM : ℕ → (Fin n → ℝ) → NNReal}
    (hρPm : ∀ j, Measurable (ρP j)) (hρMm : ∀ j, Measurable (ρM j))
    (hiP : ∀ j, Integrable (fun x => (ρP j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hiM : ∀ j, Integrable (fun x => (ρM j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hP : Tendsto (fun j => DE1_densityMeasure (ρP j) (hiP j)) atTop (𝓝 μp))
    (hM : Tendsto (fun j => DE1_densityMeasure (ρM j) (hiM j)) atTop (𝓝 μm))
    {w : ℕ → SobolevSpace Ω p}
    (hw : ∀ j (z : SobolevSpace Ω p), z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), (fj j x + (ρP j x : ℝ) - (ρM j x : ℝ)) * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    {C : ℝ}
    (hC : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w j).value x) atTop (𝓝 (u x)))
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((w j).grad x)) atTop (𝓝 (G x)))
    (hUg : ∀ k : ℝ, 0 < k → ∃ V : SobolevSpace Ω p,
      (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator G)
    (hcar : ∀ η : ℝ, 0 < η → ∃ K : Set (Fin n → ℝ), IsCompact K ∧
      K ⊆ (Ω : Set (Fin n → ℝ)) ∧ IsPolar p K ∧
      (μm : Measure ↥(Problem.dirichlet.carrier Ω)) (Subtype.val ⁻¹' K)ᶜ ≤ ENNReal.ofReal η ∧
      ∃ V : Set (Fin n → ℝ), IsOpen V ∧ K ⊆ V ∧
        (μp : Measure ↥(Problem.dirichlet.carrier Ω)) (Subtype.val ⁻¹' V) ≤ ENNReal.ofReal η)
    {M : ℝ} (hM0 : 0 < M) :
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      {x | -M < (w j).value x}.indicator (fun x => (ρM j x : ℝ)) x) atTop (𝓝 0) := by
  -- the reflected objects
  have hval : ∀ y : SobolevSpace Ω p, (-y).value = -y.value := fun y => rfl
  have hgrad : ∀ y : SobolevSpace Ω p, (-y).grad = -y.grad := fun y => rfl
  have hvn : ∀ y : SobolevSpace Ω p, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (-y).value x = -y.value x := fun y => by
    rw [hval]
    exact Lp.coeFn_neg _
  have hgn : ∀ y : SobolevSpace Ω p, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      WithLp.ofLp ((-y).grad x) = -WithLp.ofLp (y.grad x) := fun y => by
    filter_upwards [(hgrad y) ▸ Lp.coeFn_neg y.grad] with x hx
    rw [hx]
    rfl
  have ha' : IsCaratheodory Ω (fun x z => -a x (-z)) :=
    ⟨fun z => (ha.1 (-z)).neg, ha.2.mono fun x hx => (hx.comp continuous_neg).neg⟩
  have hcoer' : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      ν * len z ^ p ≤ dot ((fun x z => -a x (-z)) x z) z := by
    filter_upwards [hcoer] with x hx z
    have h := hx (-z)
    rw [DE1_len_neg] at h
    rw [DE1_dot_neg_left, ← DE1_dot_neg_right]
    exact h
  have hgrow' : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len ((fun x z => -a x (-z)) x z) ≤ Λ * (k₀ x + len z ^ (p - 1)) := by
    filter_upwards [hgrow] with x hx
    refine ⟨hx.1, fun z => ?_⟩
    have h := hx.2 (-z)
    rw [DE1_len_neg] at h
    rw [DE1_len_neg]
    exact h
  have hw' : ∀ j (z : SobolevSpace Ω p), z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot ((fun x z => -a x (-z)) x (WithLp.ofLp ((-w j).grad x)))
        (WithLp.ofLp (z.grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot ((fun x z => -a x (-z)) x (WithLp.ofLp ((-w j).grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), ((fun j x => -fj j x) j x + (ρM j x : ℝ) - (ρP j x : ℝ)) *
          z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot ((fun x => -g x) x) (WithLp.ofLp (z.grad x)) := by
    intro j z hz
    obtain ⟨hI, hE⟩ := hw j z hz
    have hae : (fun x => dot ((fun x z => -a x (-z)) x (WithLp.ofLp ((-w j).grad x)))
        (WithLp.ofLp (z.grad x))) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => -dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)) := by
      filter_upwards [hgn (w j)] with x hx
      rw [hx, neg_neg, DE1_dot_neg_left]
    refine ⟨hI.neg.congr (hae.mono fun x hx => hx.symm), ?_⟩
    rw [integral_congr_ae hae, integral_neg, hE, neg_add]
    congr 1
    · rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
    · rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        simp only
        rw [DE1_dot_neg_left])
  have hC' : ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk ((-w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(-w j).value x| < k then (-w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k := by
    intro j k hk
    obtain ⟨v, hv0, hvv, hvg, hvn'⟩ := hC j k hk
    refine ⟨-v, neg_mem hv0, ?_, ?_, ?_⟩
    · filter_upwards [hvn v, hvn (w j), hvv] with x h1 h2 h3
      rw [h1, h2, h3, DE1_trunc_neg]
    · filter_upwards [(hgrad v) ▸ Lp.coeFn_neg v.grad, (hgrad (w j)) ▸ Lp.coeFn_neg (w j).grad,
        hvn (w j), hvg] with x h1 h2 h3 h4
      rw [h1, Pi.neg_apply, h4, h3, abs_neg, h2, Pi.neg_apply]
      split_ifs <;> simp
    · rw [hgrad, norm_neg]
      exact hvn'
  have hu' : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (-w j).value x) atTop (𝓝 (-u x)) := by
    filter_upwards [hu, ae_all_iff.2 fun j => hvn (w j)] with x h1 h2
    exact h1.neg.congr fun j => (h2 j).symm
  have hG' : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((-w j).grad x)) atTop (𝓝 (-G x)) := by
    filter_upwards [hG, ae_all_iff.2 fun j => hgn (w j)] with x h1 h2
    exact h1.neg.congr fun j => (h2 j).symm
  have hUg' : ∀ k : ℝ, 0 < k → ∃ V : SobolevSpace Ω p,
      (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |(fun x => -u x) x| < k}.indicator (fun x => -G x) := by
    intro k hk
    obtain ⟨V, hV⟩ := hUg k hk
    refine ⟨-V, ?_⟩
    filter_upwards [hgn V, hV] with x h1 h2
    rw [h1, h2]
    simp only [abs_neg]
    by_cases hx : |u x| < k
    · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx),
        Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx)]
    · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx),
        Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx), neg_zero]
  have h := DE1_conc_pos hn hΩ hp hpn ha' hν hΛ hk₀ hcoer' hgrow' hf.neg
    (fj := fun j x => -fj j x) (fun j => (hfjm j).neg)
    (fun j x => by simp only [abs_neg, Pi.neg_apply]; exact hfjle j x)
    (hfjlim.mono fun x hx => hx.neg) hg.neg hρMm hρPm hiM hiP hM hP hw' hC' hu' hG' hUg' hcar hM0
  refine h.congr fun j => integral_congr_ae ?_
  filter_upwards [hvn (w j)] with x hx
  by_cases h1 : -M < (w j).value x
  · rw [Set.indicator_of_mem (show x ∈ {x | (-w j).value x < M} by
      simp only [Set.mem_ofPred_eq]
      rw [hx]
      linarith), Set.indicator_of_mem (show x ∈ {x | -M < (w j).value x} from h1)]
  · rw [Set.indicator_of_notMem (show x ∉ {x | (-w j).value x < M} by
      simp only [Set.mem_ofPred_eq, not_lt]
      rw [hx]
      linarith [not_lt.1 h1]),
      Set.indicator_of_notMem (show x ∉ {x | -M < (w j).value x} from h1)]

theorem DE1_concentration_of_approx {n : ℕ} (hn : 2 ≤ n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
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
    (f : (Fin n → ℝ) → ℝ) (g : (Fin n → ℝ) → (Fin n → ℝ))
    (ρP ρM : ℕ → (Fin n → ℝ) → NNReal)
    (hiP : ∀ j, Integrable (fun x => (ρP j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hiM : ∀ j, Integrable (fun x => (ρM j x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (w : ℕ → SobolevSpace Ω p)
    (h1 : Measurable f) (h2 : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))))
    (h3 : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (h4 : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      μd.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      Integrable (fun x => f x * φ x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μd =
        (∫ x in (Ω : Set (Fin n → ℝ)), f x * φ x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (fun i => fderiv ℝ φ x (Pi.single i 1)))
    (h5 : ∀ j, Measurable (ρP j) ∧ Measurable (ρM j))
    (h6 : ∀ j, ∃ C : ℝ, ∀ x, (ρP j x : ℝ) ≤ C ∧ (ρM j x : ℝ) ≤ C)
    (h7 : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (ρP j x : ℝ) ≤ (μp.mass : ℝ) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), (ρM j x : ℝ) ≤ (μm.mass : ℝ))
    (h8 : Tendsto (fun j => DE1_densityMeasure (ρP j) (hiP j)) atTop (𝓝 μp))
    (h9 : Tendsto (fun j => DE1_densityMeasure (ρM j) (hiM j)) atTop (𝓝 μm))
    (h10 : ∀ j, w j ∈ zeroTraceSubspace Ω p)
    (h11 : ∀ j (z : SobolevSpace Ω p), z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((w j).grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)),
          (trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (f x) + (ρP j x : ℝ) - (ρM j x : ℝ)) *
            z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    (h12 : ∃ C : ℝ, ∀ j (k : ℝ) (hk : 0 < k), ∃ v : SobolevSpace Ω p, v ∈ zeroTraceSubspace Ω p ∧
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => trunc k hk ((w j).value x)) ∧
      ⇑v.grad =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x => if |(w j).value x| < k then (w j).grad x else 0) ∧
      ‖v.grad‖ ^ p ≤ C * k)
    (σ : ℕ → ℕ) (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (U : (Fin n → ℝ) → EReal) (hσ : StrictMono σ)
    (hu : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (w (σ j)).value x) atTop (𝓝 (u x)))
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => WithLp.ofLp ((w (σ j)).grad x)) atTop (𝓝 (G x)))
    (hU : TruncationRep hn Ω hΩ p hp u G U)
    (hmom : ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
      MemLp (fun x => len (G x) ^ (p - 1)) (ENNReal.ofReal q)
        (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∀ M : ℝ, 0 < M →
      Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
        {x | (w (σ j)).value x < M}.indicator (fun x => (ρP (σ j) x : ℝ)) x) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
        {x | -M < (w (σ j)).value x}.indicator (fun x => (ρM (σ j) x : ℝ)) x) atTop (𝓝 0) := by
  have _u := And.intro h4 (And.intro h6 (And.intro h7 (And.intro h10 hmom)))
  intro M hM
  obtain ⟨C, hC⟩ := h12
  have hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ z : Fin n → ℝ,
      ν * len z ^ p ≤ dot (a x z) z := hfield.mono fun x hx z => (hx.2.1 z).1
  have hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)) :=
    hfield.mono fun x hx => ⟨hx.1, fun z => (hx.2.1 z).2⟩
  have hfjm : ∀ j, AEStronglyMeasurable
      (fun x => trunc ((σ j : ℝ) + 1) (Nat.cast_add_one_pos (σ j)) (f x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    ((continuous_trunc _ _).measurable.comp h1).aestronglyMeasurable
  have hfjle : ∀ j x, |trunc ((σ j : ℝ) + 1) (Nat.cast_add_one_pos (σ j)) (f x)| ≤ |f x| :=
    fun j x => (abs_trunc_le_both _ _ _).1
  have hfjlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => trunc ((σ j : ℝ) + 1) (Nat.cast_add_one_pos (σ j)) (f x)) atTop
        (𝓝 (f x)) := Eventually.of_forall fun x => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|f x|⌉₊] with j hj
    have h1' : |f x| ≤ (σ j : ℝ) + 1 := by
      have e1 : |f x| ≤ (⌈|f x|⌉₊ : ℝ) := Nat.le_ceil _
      have e2 : (⌈|f x|⌉₊ : ℝ) ≤ (σ j : ℝ) := by exact_mod_cast hj.trans (hσ.id_le j)
      linarith
    exact (DE1_trunc_of_abs_le _ h1').symm
  have hUg : ∀ k : ℝ, 0 < k → ∃ V : SobolevSpace Ω p,
      (fun x => WithLp.ofLp (V.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator G := fun k hk => by
    obtain ⟨v, -, -, hvg, -⟩ := hU.2.2.2.2 k hk
    exact ⟨v, hvg⟩
  refine ⟨DE1_conc_pos hn hΩ hp hpn ha hν hΛ hk₀ hcoer hgrow h2
    (fj := fun j x => trunc ((σ j : ℝ) + 1) (Nat.cast_add_one_pos (σ j)) (f x)) hfjm hfjle
    hfjlim h3 (ρP := fun j => ρP (σ j)) (ρM := fun j => ρM (σ j)) (fun j => (h5 (σ j)).1)
    (fun j => (h5 (σ j)).2) (fun j => hiP (σ j)) (fun j => hiM (σ j))
    (h8.comp hσ.tendsto_atTop) (h9.comp hσ.tendsto_atTop) (w := fun j => w (σ j))
    (fun j z hz => h11 (σ j) z hz) (C := C) (fun j k hk => hC (σ j) k hk) hu hG hUg
    (fun η hη => DE1_exists_carrier μp μm hd.2.2.1 hd.2.2.2.1 hη) hM, ?_⟩
  exact DE1_conc_neg hn hΩ hp hpn ha hν hΛ hk₀ hcoer hgrow h2
    (fj := fun j x => trunc ((σ j : ℝ) + 1) (Nat.cast_add_one_pos (σ j)) (f x)) hfjm hfjle
    hfjlim h3 (ρP := fun j => ρP (σ j)) (ρM := fun j => ρM (σ j)) (fun j => (h5 (σ j)).1)
    (fun j => (h5 (σ j)).2) (fun j => hiP (σ j)) (fun j => hiM (σ j))
    (h8.comp hσ.tendsto_atTop) (h9.comp hσ.tendsto_atTop) (w := fun j => w (σ j))
    (fun j z hz => h11 (σ j) z hz) (C := C) (fun j k hk => hC (σ j) k hk) hu hG hUg
    (fun η hη => DE1_exists_carrier μm μp hd.2.2.1.symm hd.2.2.2.2 hη) hM

end PLaplace.DMOP

end
