/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsDMOPRenormalizedSolution
public import LeanPool.SolaUnique.Paper.Prelim.DMOPStructure
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.LimitOfTruncations
import LeanPool.SolaUnique.Library.DMOP.Predicates.Energy
import LeanPool.SolaUnique.Library.DMOP.Predicates.Representatives

/-! # Thm DMOP: Energy -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- At almost every point the gradients of the integer truncations eventually equal `G`. -/
private theorem aeStronglyMeasurable_of_truncation_gradients {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]
    (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (htr : ∀ (k : ℝ) (hk : 0 < k), ∃ z ∈ zeroTraceSubspace Ω p,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (v x)) ∧
      (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |v x| < k}.indicator G) :
    AEStronglyMeasurable G (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  choose z _ _ hz using fun j : ℕ => htr ((j : ℝ) + 1) (Nat.cast_add_one_pos j)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (z j).grad)) ?_
  filter_upwards [ae_all_iff.2 hz] with x hx
  obtain ⟨j, hj⟩ := exists_nat_gt |v x|
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop j] with i hi
  have hxi : x ∈ {y | |v y| < (i : ℝ) + 1} := by
    have hji : (j : ℝ) ≤ i := Nat.cast_le.mpr hi
    change |v x| < (i : ℝ) + 1
    linarith
  exact ((hx i).trans (Set.indicator_of_mem hxi G)).symm

/-- `thm:DMOP#energy`.
Testing with `T_k v` and tail partners `k` and `-k` bounds the energy of every positive
truncation. Every representative consistent with the quasi continuous truncations is finite
quasi everywhere in `Ω`. -/
theorem thm_DMOP.energy {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (a₀ : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ν₀ Λ₀ : ℝ) (κ₀ : (Fin n → ℝ) → ℝ)
    (ha₀ : SatisfiesDMOPStructure Ω p hp hpn a₀ ν₀ Λ₀ κ₀)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (v : (Fin n → ℝ) → ℝ) (hv : IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a₀ μ v) :
    (∀ (k : ℝ) (hk : 0 < k) (H : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolev Ω p (by linarith) (fun x => trunc k hk (v x)) H →
      ν₀ * ∫ x in (Ω : Set (Fin n → ℝ)), len (H x) ^ p ≤
        k * μ.totalVariation.real Set.univ) ∧
    ∀ U : (Fin n → ℝ) → EReal,
      (∀ (k : ℝ) (hk : 0 < k) (wt : (Fin n → ℝ) → ℝ),
        IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt →
        wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (v x)) →
        QuasiEverywhereOn p (Ω : Set (Fin n → ℝ))
          (fun x => wt x = (max ((-k : ℝ) : EReal) (min (k : EReal) (U x))).toReal)) →
      QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => U x ≠ ⊤ ∧ U x ≠ ⊥) := by
  have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hn₀ : 0 < n := by omega
  have hp₁ : 1 < p := by linarith
  obtain ⟨ha, hν, hνΛ, hκ, hfield⟩ := ha₀
  obtain ⟨-, -, hvm, G, μd, μp, μm, hd, htr, hmom, hid⟩ := hv
  obtain ⟨U₀, hrep⟩ := DMOP.DE1_truncationRep_of_limit hn Ω hΩb p hp₁ hvm
    (aeStronglyMeasurable_of_truncation_gradients Ω p v G htr) htr
  have htail : DMOP.IsTail hn Ω hΩb p hp₁ a₀ μd μp μm v G U₀ := by
    refine ⟨hrep, hmom, ?_⟩
    intro w hw hwb k r wp wm hk hr hwp hwm hwpb hwmb hwpc hwmc hpos hneg wt hwt hwte
    refine hid w hw hwb k r wp wm hk hr hwp hwm hwpb hwmb hwpc hwmc hpos hneg wt
      ⟨hwt, hwte, ?_⟩
    intro W F hW hF
    exact Capacity.qe_eq_of_ae_eq hp₁ Ω hwt (DMOP.DP1_qc_mono hF.1 (Set.subset_univ _))
      (hwte.trans (hW.symm.trans (hF.2.symm.filter_mono ae_restrict_le)))
  obtain ⟨henergy, hfinite⟩ := DMOP.energy_and_qe_finite_of_isTail hn Ω hΩb p hp₁ hpn.le a₀
    ν₀ Λ₀ κ₀ ha hν (hν.trans_le hνΛ) hκ hfield μ μd μp μm hd htail
  constructor
  · intro k hk H hH
    obtain ⟨z, hz, hzv, -, -⟩ := hrep.2.2.2.2 k hk
    obtain ⟨w, hwv, hwg⟩ := exists_sobolev_of_memSobolev_fact hH
    have hgrad := (sobolev_ofLp_grad_ae_eq (hzv.trans hwv.symm)).trans hwg
    rw [← integral_congr_ae (hgrad.mono fun _ hx => congrArg (fun y => len y ^ p) hx)]
    exact henergy k hk z hz hzv
  · intro U hU
    have hclip (j : ℕ) :
        QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x =>
          (max ((-((j : ℝ) + 1) : ℝ) : EReal) (min (((j : ℝ) + 1 : ℝ) : EReal) (U₀ x))).toReal =
          (max ((-((j : ℝ) + 1) : ℝ) : EReal) (min (((j : ℝ) + 1 : ℝ) : EReal) (U x))).toReal) := by
      have hj : 0 < (j : ℝ) + 1 := Nat.cast_add_one_pos j
      obtain ⟨z, hz, hzv, -, hzq⟩ := hrep.2.2.2.2 _ hj
      obtain ⟨-, zt, -, -, hzt, hztz⟩ := exists_quasiContinuous_zeroTrace_extension hn₀ hp₁ Ω
          ⟨z, hz⟩
      have hq₀ := hzq zt hzt hztz
      have hq := hU _ hj zt hzt (hztz.trans hzv)
      refine isPolar_mono ?_ (isPolar_union hp₁ hq₀ hq)
      rintro x ⟨hx, hne⟩
      by_cases he : zt x = (max ((-((j : ℝ) + 1) : ℝ) : EReal)
          (min (((j : ℝ) + 1 : ℝ) : EReal) (U₀ x))).toReal
      · exact Or.inr ⟨hx, fun he' => hne (he.symm.trans he')⟩
      · exact Or.inl ⟨hx, he⟩
    have hEq : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => U₀ x = U x) := by
      refine isPolar_mono ?_ (isPolar_iUnion hp₁ hclip)
      rintro x ⟨hx, hne⟩
      by_contra hnmem
      exact hne (DMOP.DP1_eq_of_clip fun j => by
        by_contra hne'
        exact hnmem (Set.mem_iUnion.2 ⟨j, hx, hne'⟩))
    refine isPolar_mono ?_ (isPolar_union hp₁ hEq hfinite)
    rintro x ⟨hx, hne⟩
    by_cases he : U₀ x = U x
    · refine Or.inr ⟨hx, fun hf => hne ?_⟩
      change U x ≠ ⊤ ∧ U x ≠ ⊥
      rw [← he]
      exact hf.symm
    · exact Or.inl ⟨hx, he⟩

end PLaplace.Paper

end
