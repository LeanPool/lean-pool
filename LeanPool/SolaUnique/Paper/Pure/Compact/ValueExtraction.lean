/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.Rellich
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.Common.Sobolev.EnergyNorms
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph

/-! # Compact: Value Extraction -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `lem:compact#value-extraction`: every subsequence of
the values with the bounds of (cp1) has a further subsequence converging in `L¹` and a.e. -/
theorem lem_compact.value_extraction {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (U : ℕ → SobolevSpace Ω p)
    (hW : ∀ s : ℝ, 1 ≤ s → s < sStar n p hp hpn →
      (⨆ j, eLpNorm (⇑(U j).value) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) +
        eLpNorm (⇑(U j).grad) (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ)))) < ⊤) :
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ u : (Fin n → ℝ) → ℝ,
        MemLp u 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        Tendsto (fun j => eLpNorm (fun x => (U (φ (ψ j))).value x - u x) 1
          (volume.restrict (Ω : Set (Fin n → ℝ)))) atTop (𝓝 0) ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
          Tendsto (fun j => (U (φ (ψ j))).value x) atTop (𝓝 (u x)) := by
  intro φ _
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  have hs : 1 < sStar n p hp hpn :=
    (show 1 < p - 1 by linarith).trans (sStar_spec n p hp hpn).1
  have h1p : (ENNReal.ofReal 1) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_le_ofReal Fact.out
  have hu (j : ℕ) : MemSobolev Ω 1 le_rfl (⇑(U (φ j)).value)
      (fun x => WithLp.ofLp ((U (φ j)).grad x)) := by
    obtain ⟨hv, hg, hw⟩ := memSobolev_of_sobolevSpace (U (φ j))
    exact ⟨hv.mono_exponent h1p, hg.mono_exponent h1p, hw⟩
  choose v hv hg using fun j => exists_sobolev_of_memSobolev le_rfl (hu j)
  let M := ⨆ j, eLpNorm (⇑(U j).value) (ENNReal.ofReal 1) μ +
    eLpNorm (⇑(U j).grad) (ENNReal.ofReal 1) μ
  have hM : M < ⊤ := hW 1 le_rfl hs
  have hvg (j : ℕ) : ⇑(v j).grad =ᵐ[μ] ⇑(U (φ j)).grad :=
    (hg j).mono fun _ hx => WithLp.ofLp_injective _ hx
  have hNorm : ∃ C : ℝ, ∀ j, ‖v j‖ ≤ C := by
    refine ⟨M.toReal, fun j => (sobolev_norm_le_add (v j)).trans ?_⟩
    have hle : ‖(v j).value‖ₑ + ‖(v j).grad‖ₑ ≤ M := by
      rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae (hv j), eLpNorm_congr_ae (hvg j)]
      exact le_iSup (fun i => eLpNorm (⇑(U i).value) (ENNReal.ofReal 1) μ +
        eLpNorm (⇑(U i).grad) (ENNReal.ofReal 1) μ) (φ j)
    simpa only [← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ENNReal.toReal_ofReal (add_nonneg (norm_nonneg _) (norm_nonneg _))] using
      ENNReal.toReal_mono hM.ne hle
  have hn : 2 ≤ n := by exact_mod_cast (hp.trans hpn).le
  have hn' : 1 < (n : ℝ) := by linarith
  obtain ⟨ψ, u, hψ, -, hAE, hLp⟩ :=
    exists_subseq_ae_all_subcritical hn Ω hΩb hΩL 1 hn' v hNorm
  have hq : (1 : ℝ) < (n : ℝ) * 1 / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ (sub_pos.2 hn')]
    linarith
  obtain ⟨-, hMem, hStrong⟩ := hLp 1 le_rfl hq
  refine ⟨ψ, hψ, u, by simpa only [ENNReal.ofReal_one] using hMem, ?_, ?_⟩
  · refine hStrong.congr fun j => ?_
    calc
      _ = eLpNorm ((⇑(U (φ (ψ j))).value) - u) (ENNReal.ofReal 1) μ :=
        eLpNorm_congr_ae ((hv (ψ j)).sub (EventuallyEq.refl _ _))
      _ = _ := congrArg (fun q => eLpNorm ((⇑(U (φ (ψ j))).value) - u) q μ)
        ENNReal.ofReal_one
  · filter_upwards [hAE, ae_all_iff.2 hv] with x hx he
    simpa only [he] using hx

end PLaplace.Paper

end
