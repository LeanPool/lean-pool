/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.BPsi
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls
public import LeanPool.SolaUnique.Library.Common.Sobolev.DomainRestriction
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation

/-! # Patch: Boundary Sobolev -/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PLaplace.Paper

private theorem sobolev_on {n : ℕ} {Ω Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {s : ℝ} {hs : 1 ≤ s} {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : MemSobolev Ω s hs v G) (hQ : Q ≤ Ω) : MemSobolevLoc Q s hs v G := by
  refine ⟨fun V _ hV => hv.1.mono_measure ?_, fun V _ hV => hv.2.1.mono_measure ?_,
    hasWeakGradient_restrict hQ hv.2.2 EventuallyEq.rfl (Eventually.of_forall fun _ _ => rfl)⟩
  all_goals exact Measure.restrict_mono (subset_closure.trans (hV.trans hQ)) le_rfl
private theorem len_tendsto {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {s : ℝ≥0∞} {F : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hFm : ∀ j, AEStronglyMeasurable (F j) μ)
    (hF : Tendsto (fun j => eLpNorm (F j) s μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun x => len (F j x)) s μ) atTop (𝓝 0) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  have hbound (j : ℕ) :
      eLpNorm (fun x => len (F j x)) s μ ≤ ENNReal.ofReal ‖e‖ * eLpNorm (F j) s μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (continuous_len.comp_aestronglyMeasurable (hFm j))
      (Eventually.of_forall fun x => ?_) s
    rw [Real.norm_eq_abs, abs_of_nonneg (len_nonneg _), ← norm_symm_eq_len]
    exact e.le_opNorm (F j x)
  have hc : Tendsto (fun j => ENNReal.ofReal ‖e‖ * eLpNorm (F j) s μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖e‖) hF (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le) hbound
private theorem sobolev_restrict_patch {n : ℕ} {Ω Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {s : ℝ} {hs : 1 ≤ s} {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : MemSobolev Ω s hs v G) (hQ : Q ≤ Ω) : MemSobolev Q s hs v G := by
  have hμ : volume.restrict (Q : Set (Fin n → ℝ)) ≤ volume.restrict (Ω : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hQ le_rfl
  exact ⟨hv.1.mono_measure hμ, hv.2.1.mono_measure hμ,
    hasWeakGradient_restrict hQ hv.2.2 EventuallyEq.rfl (Eventually.of_forall fun _ _ => rfl)⟩
private theorem sobolev_lower_exponent {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p s : ℝ} {hp : 1 ≤ p} {hs : 1 ≤ s}
    (hsp : s ≤ p) {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolev Ω p hp v G) : MemSobolev Ω s hs v G := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  exact ⟨h.1.mono_exponent (ENNReal.ofReal_le_ofReal hsp),
    h.2.1.mono_exponent (ENNReal.ofReal_le_ofReal hsp), h.2.2⟩
private theorem sobolev_sub_patch {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {s : ℝ} {hs : 1 ≤ s} {v w : (Fin n → ℝ) → ℝ}
    {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : MemSobolev Q s hs v G) (hw : MemSobolev Q s hs w H) :
    MemSobolev Q s hs (v - w) (G - H) :=
  ⟨hv.1.sub hw.1, hv.2.1.sub hw.2.1, hasWeakGradient_sub hv.2.2 hw.2.2⟩
private theorem sobolev_gradient_ae_eq {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {s t : ℝ} {hs : 1 ≤ s} {ht : 1 ≤ t} {v w : (Fin n → ℝ) → ℝ}
    {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : MemSobolev Q s hs v G) (hw : MemSobolev Q t ht w H)
    (h : v =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w) :
    G =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] H := by
  have hv' : MemSobolev Q s hs w G :=
    ⟨MemLp.ae_eq h hv.1, hv.2.1, hasWeakGradient_congr_ae hv.2.2 h EventuallyEq.rfl⟩
  exact weakGradient_ae_eq_of_memLpLoc (sobolev_on hv' le_rfl) (sobolev_on hw le_rfl)
private theorem sobolev_congr_gradient {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {s : ℝ} {hs : 1 ≤ s} {v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : MemSobolev Q s hs v G) (h : G =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] H) :
    MemSobolev Q s hs v H :=
  ⟨hv.1, MemLp.ae_eq h hv.2.1, hasWeakGradient_congr_ae hv.2.2 EventuallyEq.rfl h⟩
private theorem fold_sub {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    (v w : (Fin (k + 1) → ℝ) → ℝ) :
    foldFunction Ω Ψ O hO (v - w) = foldFunction Ω Ψ O hO v - foldFunction Ω Ψ O hO w := by
  classical
  funext y
  by_cases hy : y ∈ foldedPatch Ω Ψ O hO <;>
    by_cases h : 0 ≤ y (Fin.last k) <;> simp [foldFunction, hy, h]
private theorem norm_len_bridge {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {p : ℝ} (hp : 0 < p) {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : AEStronglyMeasurable G μ) :
    eLpNorm (fun x => len (G x)) (ENNReal.ofReal p) μ =
      (∫⁻ x, ENNReal.ofReal (len (G x) ^ p) ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top (continuous_len.comp_aestronglyMeasurable hG), ENNReal.toReal_ofReal
        hp.le]
  congr 1
  apply lintegral_congr
  intro x
  rw [← ofReal_norm, Real.norm_of_nonneg (len_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (len_nonneg _) hp.le]
private theorem len_norm_le {n : ℕ} (p : ℝ) (μ : Measure (Fin n → ℝ))
    (G : (Fin n → ℝ) → (Fin n → ℝ)) (hG : AEStronglyMeasurable G μ) :
    eLpNorm G (ENNReal.ofReal p) μ ≤ eLpNorm (fun x => len (G x)) (ENNReal.ofReal p) μ := by
  exact eLpNorm_mono_ae hG (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (len_nonneg _)]
    exact norm_le_len _)
private theorem norm_len_le_mul {n : ℕ} {μ : Measure (Fin n → ℝ)} (p : ℝ)
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : AEStronglyMeasurable G μ) :
    eLpNorm (fun x => len (G x)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ‖(EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap‖ *
        eLpNorm G (ENNReal.ofReal p) μ := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (continuous_len.comp_aestronglyMeasurable hG)
    (Eventually.of_forall fun x => ?_) _
  rw [Real.norm_of_nonneg (len_nonneg _), ← norm_symm_eq_len]
  exact ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap).le_opNorm _
private theorem sobolev_truncation {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (U : SobolevSpace Ω p) (t : ℝ) (ht : 0 < t) :
    MemSobolev Ω p Fact.out (fun x => trunc t ht (U.value x))
      (fun x => if |U.value x| < t then WithLp.ofLp (U.grad x) else 0) := by
  obtain ⟨z, hz, _⟩ := exists_truncation t ht U
  have hw := memSobolev_of_sobolevSpace z
  have hzG : (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => if |U.value x| < t then WithLp.ofLp (U.grad x) else 0) := by
    filter_upwards [hz.2] with x hx
    change z.grad x = (if |U.value x| < t then U.grad x else 0) at hx
    by_cases h : |U.value x| < t
    · rw [ite_eq_left h] at hx ⊢
      exact congrArg WithLp.ofLp hx
    · rw [ite_eq_right h] at hx ⊢
      simpa only [WithLp.ofLp_zero] using congrArg WithLp.ofLp hx
  exact ⟨MemLp.ae_eq hz.1 hw.1, MemLp.ae_eq hzG hw.2.1,
    hasWeakGradient_congr_ae hw.2.2 hz.1 hzG⟩
/-- `lem:patch#boundary`: folding preserves the convergences in (L3)
and transfers the uniform interior truncation energy bounds to the folded patch. -/
theorem lem_patch.boundary_sobolev {k : ℕ} {Ω OΩ Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ))) (hOΩ : OΩ ≤ Ω)
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    (hQb : Bornology.IsBounded (Q : Set (Fin (k + 1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    (U : ℕ → SobolevSpace Ω p)
    (u : (Fin (k + 1) → ℝ) → ℝ) (G : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (hconv : ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar (k + 1) p hp hpn →
      MemSobolev Ω s hs u G ∧
      Tendsto (fun j => eLpNorm (fun x => (U j).value x - u x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin (k + 1) → ℝ)))) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U j).grad x) - G x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin (k + 1) → ℝ)))) atTop (𝓝 0))
    (hT : ∃ C : ℝ, ∀ j t, 0 < t → (∫⁻ x in (Ω : Set (Fin (k + 1) → ℝ)),
      ENNReal.ofReal (len (if |(U j).value x| < t then WithLp.ofLp ((U j).grad x) else 0) ^ p))
        ≤ ENNReal.ofReal (C * (1 + t)))
    (hFold : ∀ (s : ℝ) (hs : 1 ≤ s), ∃ c : ℝ,
      ∀ (w : (Fin (k + 1) → ℝ) → ℝ) (Dw : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)),
        MemSobolev OΩ s hs w Dw →
        ∃ DwΨ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ),
          MemSobolev Q s hs (foldFunction Ω Ψ O hO w) DwΨ ∧
          eLpNorm (foldFunction Ω Ψ O hO w) (ENNReal.ofReal s)
              (volume.restrict (Q : Set (Fin (k + 1) → ℝ))) +
            eLpNorm DwΨ (ENNReal.ofReal s) (volume.restrict (Q : Set (Fin (k + 1) → ℝ))) ≤
            ENNReal.ofReal c *
              (eLpNorm w (ENNReal.ofReal s) (volume.restrict (OΩ : Set (Fin (k + 1) → ℝ))) +
                eLpNorm Dw (ENNReal.ofReal s) (volume.restrict (OΩ : Set (Fin (k + 1) → ℝ)))))
    (hFoldT : ∀ (t : ℝ) (ht : 0 < t) (w : (Fin (k + 1) → ℝ) → ℝ), ∀ y ∈ (Q : Set _),
      foldFunction Ω Ψ O hO (trunc t ht ∘ w) y = trunc t ht (foldFunction Ω Ψ O hO w y)) :
    let v := fun j => foldFunction Ω Ψ O hO (fun x => (U j).value x)
    let w := foldFunction Ω Ψ O hO u
    ∃ (D : ℕ → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
      (H : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)),
      (∀ j, MemSobolev Q p Fact.out (v j) (D j)) ∧
      (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar (k + 1) p hp hpn →
        MemSobolevLoc Q s hs w H ∧
        ∀ V : TopologicalSpace.Opens (Fin (k + 1) → ℝ),
          IsCompact (closure (V : Set (Fin (k + 1) → ℝ))) → closure (V : Set (Fin (k + 1) → ℝ))
              ⊆ Q →
          let μ := volume.restrict (V : Set (Fin (k + 1) → ℝ))
          Tendsto (fun j => eLpNorm (v j - w) (ENNReal.ofReal s) μ) atTop (𝓝 0) ∧
          Tendsto (fun j => eLpNorm (fun x => len (D j x - H x)) (ENNReal.ofReal s) μ) atTop (𝓝
              0)) ∧
      ∀ (t : ℝ), 0 < t → ∀ (y : Fin (k + 1) → ℝ) (ρ : ℝ), 0 < ρ →
        closure (euclidBall y ρ : Set (Fin (k + 1) → ℝ)) ⊆ Q →
        (⨆ j : ℕ, ∫⁻ x in (euclidBall y ρ : Set (Fin (k + 1) → ℝ)),
          ENNReal.ofReal (len (if |v j x| < t then D j x else 0) ^ p)) < ⊤ := by
  classical
  dsimp only
  let X := Fin (k + 1) → ℝ
  let v : ℕ → X → ℝ := fun j x => (U j).value x
  let D : ℕ → X → X := fun j x => WithLp.ofLp ((U j).grad x)
  let vΨ := fun j => foldFunction Ω Ψ O hO (v j)
  let uΨ := foldFunction Ω Ψ O hO u
  let μ : Measure X := volume.restrict (Ω : Set X)
  let μO : Measure X := volume.restrict (OΩ : Set X)
  let μQ : Measure X := volume.restrict (Q : Set X)
  have hμ : μO ≤ μ := Measure.restrict_mono hOΩ le_rfl
  have hΩO : Bornology.IsBounded (OΩ : Set X) := hΩb.subset hOΩ
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  obtain ⟨cp, hcp⟩ := hFold p hp1
  have hv (j : ℕ) : MemSobolev Ω p hp1 (v j) (D j) := memSobolev_of_sobolevSpace (U j)
  choose DΨ hDΨ _ using fun j => hcp _ _ (sobolev_restrict_patch (hv j) hOΩ)
  have hs₁ : 1 < sStar (k + 1) p hp hpn := by
    have := (sStar_spec (k + 1) p hp hpn).1
    linarith
  obtain ⟨c₁, hc₁⟩ := hFold 1 le_rfl
  obtain ⟨H, hH, _⟩ := hc₁ u G (sobolev_restrict_patch (hconv 1 le_rfl hs₁).1 hOΩ)
  refine ⟨DΨ, H, hDΨ, ?_, ?_⟩
  · intro s hs hs'
    obtain ⟨c, hc⟩ := hFold s hs
    obtain ⟨hu, huv, hug⟩ := hconv s hs hs'
    obtain ⟨H', hH', _⟩ := hc u G (sobolev_restrict_patch hu hOΩ)
    have hHeq := sobolev_gradient_ae_eq hH' hH EventuallyEq.rfl
    have huΨ := sobolev_congr_gradient hH' hHeq
    have hsP := (hs'.trans (sStar_spec (k + 1) p hp hpn).2).le
    have hDj (j : ℕ) := sobolev_lower_exponent hQb (hs := hs) hsP (hDΨ j)
    have hvj (j : ℕ) := sobolev_lower_exponent hΩb (hs := hs) hsP (hv j)
    have hbound (j : ℕ) :
        eLpNorm (vΨ j - uΨ) (ENNReal.ofReal s) μQ +
          eLpNorm (DΨ j - H) (ENNReal.ofReal s) μQ ≤
          ENNReal.ofReal c * (eLpNorm (v j - u) (ENNReal.ofReal s) μO +
            eLpNorm (D j - G) (ENNReal.ofReal s) μO) := by
      obtain ⟨J, hJ, hnorm⟩ := hc _ _
        (sobolev_restrict_patch (sobolev_sub_patch (hvj j) hu) hOΩ)
      rw [fold_sub] at hJ hnorm
      have hJeq := sobolev_gradient_ae_eq hJ (sobolev_sub_patch (hDj j) huΨ) EventuallyEq.rfl
      rw [eLpNorm_congr_ae hJeq] at hnorm
      exact hnorm
    have hlim1 : Tendsto (fun j => eLpNorm (v j - u) (ENNReal.ofReal s) μO) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds huv (fun _ => bot_le)
        (fun _ => eLpNorm_mono_measure _ hμ)
    have hlim2 : Tendsto (fun j => eLpNorm (D j - G) (ENNReal.ofReal s) μO) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hug (fun _ => bot_le)
        (fun _ => eLpNorm_mono_measure _ hμ)
    have hlim : Tendsto (fun j => ENNReal.ofReal c * (eLpNorm (v j - u) (ENNReal.ofReal s) μO +
        eLpNorm (D j - G) (ENNReal.ofReal s) μO)) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using ENNReal.Tendsto.const_mul
        (hlim1.add hlim2) (a := ENNReal.ofReal c) (Or.inr ENNReal.ofReal_ne_top)
    refine ⟨sobolev_on huΨ le_rfl, fun V _ hV => ?_⟩
    have hle : volume.restrict (V : Set X) ≤ μQ :=
      Measure.restrict_mono (subset_closure.trans hV) le_rfl
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
      (fun j => (eLpNorm_mono_measure _ hle).trans (le_self_add.trans (hbound j))), ?_⟩
    apply len_tendsto (F := fun j => DΨ j - H)
    · exact fun j => ((hDΨ j).2.1.aestronglyMeasurable.sub
        huΨ.2.1.aestronglyMeasurable).mono_measure hle
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
        (fun j => (eLpNorm_mono_measure _ hle).trans (le_add_self.trans (hbound j)))
  · intro t ht y ρ _ hB
    obtain ⟨C, hC⟩ := hT
    let T := trunc t ht
    let DT (j : ℕ) (x : X) := if |v j x| < t then D j x else 0
    let DTΨ (j : ℕ) (x : X) := if |vΨ j x| < t then DΨ j x else 0
    have hDT (j : ℕ) : MemSobolev OΩ p hp1 (T ∘ v j) (DT j) :=
      sobolev_restrict_patch (sobolev_truncation (U j) t ht) hOΩ
    have hnormD (j : ℕ) : eLpNorm (DT j) (ENNReal.ofReal p) μO ≤
        (ENNReal.ofReal (C * (1 + t))) ^ (1 / p) := by
      refine (len_norm_le p μO (DT j) (hDT j).2.1.aestronglyMeasurable).trans ?_
      rw [norm_len_bridge hp0 (hDT j).2.1.aestronglyMeasurable]
      exact ENNReal.rpow_le_rpow
        ((lintegral_mono' hμ le_rfl).trans (hC j t ht)) (by positivity)
    have hm : IsFiniteMeasure μO := isFiniteMeasure_restrict.2 hΩO.measure_lt_top.ne
    let A := eLpNorm (fun _ : X => t) (ENNReal.ofReal p) μO
    have hA : A ≠ ⊤ := (memLp_const t).eLpNorm_ne_top
    have hnormT (j : ℕ) : eLpNorm (T ∘ v j) (ENNReal.ofReal p) μO ≤ A :=
      eLpNorm_mono_ae (hDT j).1.aestronglyMeasurable (Eventually.of_forall fun x => by
        simpa [T, Real.norm_eq_abs, abs_of_pos ht] using abs_trunc_le_height t ht (v j x))
    let S := ENNReal.ofReal cp * (A + (ENNReal.ofReal (C * (1 + t))) ^ (1 / p))
    have hS : S ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hA, ENNReal.rpow_ne_top_of_nonneg (by positivity)
          ENNReal.ofReal_ne_top⟩)
    have hbound (j : ℕ) :
        eLpNorm (DTΨ j) (ENNReal.ofReal p) μQ ≤ S ∧ AEStronglyMeasurable (DTΨ j) μQ := by
      obtain ⟨J, hJ, hnorm⟩ := hcp _ _ (hDT j)
      have hloc := trunc_locJet hp1 t ht (sobolev_on (hDΨ j) le_rfl)
      have heq : foldFunction Ω Ψ O hO (T ∘ v j) =ᵐ[μQ] (T ∘ vΨ j) :=
        (ae_restrict_mem Q.isOpen.measurableSet).mono fun x hx => hFoldT t ht (v j) x hx
      have hJ' : MemSobolev Q p hp1 (T ∘ vΨ j) J :=
        ⟨MemLp.ae_eq heq hJ.1, hJ.2.1, hasWeakGradient_congr_ae hJ.2.2 heq EventuallyEq.rfl⟩
      have hj := weakGradient_ae_eq_of_memLpLoc (sobolev_on hJ' le_rfl) hloc
      exact ⟨(eLpNorm_congr_ae hj.symm).trans_le
        (le_add_self.trans (hnorm.trans (mul_le_mul_right (add_le_add (hnormT j) (hnormD j)) _))),
        (hJ.2.1.aestronglyMeasurable.congr hj)⟩
    let M := ENNReal.ofReal ‖(EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.toContinuousLinearMap‖ * S
    have hM : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS
    refine lt_of_le_of_lt (iSup_le (fun j => ?_)) (lt_top_iff_ne_top.mpr
      (ENNReal.rpow_ne_top_of_nonneg hp0.le hM))
    have hNorm : eLpNorm (fun x => len (DTΨ j x)) (ENNReal.ofReal p) μQ ≤ M :=
      (norm_len_le_mul p (hbound j).2).trans (mul_le_mul_right (hbound j).1 _)
    rw [norm_len_bridge hp0 (hbound j).2, ← ENNReal.rpow_le_rpow_iff hp0] at hNorm
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one] at hNorm
    exact (lintegral_mono_set (subset_closure.trans hB)).trans hNorm
end PLaplace.Paper

end
