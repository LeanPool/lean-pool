/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# Real-height data from integer-height data (`locexlem#integer-truncations`)

From `T_j w ∈ W^{1,p}(Q)` with `∫_Q |DT_j w|^p ≤ C j` for every integer `j ≥ 1` we derive
`T_k w ∈ W^{1,p}_loc(Q)` for every real `k > 0`, and `∫_K |G|^p ≤ max(C, 0) (1 + k)` for every
compact `K ⊆ Q`, real `k ≥ 1` and every local weak gradient `G` of `T_k w`
`locexlem.integer_truncations`.

For `j = ⌈k⌉` we have `k ≤ j ≤ k + 1` and `T_k ∘ T_j = T_k` (`A21_trunc_trunc`). The global jet
of `T_j w` is a local one (`A21_memLpLoc_of_memLp`), and the library truncation rule
`trunc_locJet` at height `k` gives the local jet `(T_k w, 1_{|T_j w| < k} G_j)`
`A21_memSobolevLoc_trunc`. Any other local weak gradient of `T_k w` agrees with it a.e. on `Q`
(`weakGradient_ae_eq`, with local integrability from `A21_memLpLoc_apply` and
`A21_locallyIntegrableOn`). The bound follows from `|1_{|T_j w| < k} G_j| ≤ |G_j|`, and
`|G_j|^p` is integrable on `Q` since `|z| ≤ √n ‖z‖` (`A21_len_le`, `A21_integrable_len_rpow`).
-/

public section

open MeasureTheory

namespace PLaplace.Paper

section A21Helpers

open Filter

/-- For `0 < k ≤ j`, `T_k ∘ T_j = T_k`. -/
theorem A21_trunc_trunc {k j : ℝ} (hk : 0 < k) (hj : 0 < j) (hkj : k ≤ j) (t : ℝ) :
    trunc k hk (trunc j hj t) = trunc k hk t := by
  simp only [trunc, max_def, min_def]
  split_ifs <;> linarith

/-- `|0| = 0`. -/
theorem A21_len_zero {n : ℕ} : len (0 : Fin n → ℝ) = 0 :=
  PLaplace.len_zero

/-- `|z| ≥ 0`. -/
theorem A21_len_nonneg {n : ℕ} (z : Fin n → ℝ) : 0 ≤ len z :=
  PLaplace.len_nonneg z

/-- The Euclidean length is at most `√n` times the supremum norm. -/
theorem A21_len_le {n : ℕ} (z : Fin n → ℝ) : len z ≤ Real.sqrt n * ‖z‖ :=
  PLaplace.len_le_sqrt_mul_norm z

/-- The Euclidean length is continuous. -/
theorem A21_continuous_len {n : ℕ} : Continuous (len : (Fin n → ℝ) → ℝ) :=
  PLaplace.continuous_len

/-- For `G ∈ Lᵖ(μ)`, `p > 0`, the function `|G|^p` is integrable. -/
theorem A21_integrable_len_rpow {n : ℕ} {μ : Measure (Fin n → ℝ)} {p : ℝ} (hp : 0 < p)
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : MemLp G (ENNReal.ofReal p) μ) :
    Integrable (fun x => len (G x) ^ p) μ := by
  have h1 := hG.integrable_norm_rpow (by simp [hp]) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h1
  refine (h1.const_mul (Real.sqrt n ^ p)).mono'
    (((Real.continuous_rpow_const hp.le).comp A21_continuous_len).comp_aestronglyMeasurable
      hG.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (A21_len_nonneg _) p),
    ← Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
  exact Real.rpow_le_rpow (A21_len_nonneg _) (A21_len_le _) hp.le

/-- A function in `Lʳ(Ω)` lies in `Lʳ_loc(Ω)`. -/
theorem A21_memLpLoc_of_memLp {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} (hr : 1 ≤ r) {f : (Fin n → ℝ) → F}
    (hf : MemLp f (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    MemLpLoc Ω r hr f := fun _ _ hV =>
  hf.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl)

/-- Each coordinate of a field in `Lʳ_loc(Ω; ℝⁿ)` lies in `Lʳ_loc(Ω)`. -/
theorem A21_memLpLoc_apply {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    {hr : 1 ≤ r} {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : MemLpLoc Ω r hr G) (i : Fin n) :
    MemLpLoc Ω r hr (fun x => G x i) := fun V hc hV =>
  (hG V hc hV).of_le ((continuous_apply i).comp_aestronglyMeasurable
    (hG V hc hV).aestronglyMeasurable) (Eventually.of_forall fun x => norm_le_pi_norm (G x) i)

/-- A function in `Lʳ_loc(Ω)`, `r ≥ 1`, is locally integrable on `Ω`. -/
theorem A21_locallyIntegrableOn {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} {hr : 1 ≤ r} {f : (Fin n → ℝ) → F}
    (hf : MemLpLoc Ω r hr f) : LocallyIntegrableOn f (Ω : Set (Fin n → ℝ)) volume := by
  intro x hx
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  let V : TopologicalSpace.Opens (Fin n → ℝ) := ⟨Metric.ball x (ε / 2), Metric.isOpen_ball⟩
  have hcl : closure (V : Set (Fin n → ℝ)) ⊆ Metric.closedBall x (ε / 2) :=
    Metric.closure_ball_subset_closedBall
  have hV := hf V ((isCompact_closedBall x (ε / 2)).of_isClosed_subset isClosed_closure hcl)
    (hcl.trans ((Metric.closedBall_subset_ball (by linarith)).trans hεΩ))
  have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  exact ⟨V, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (by linarith)),
    hV.integrable (ENNReal.one_le_ofReal.2 hr)⟩

/-- For `0 < k ≤ j`, a global jet `(T_j w, G)` gives the local jet
`(T_k w, 1_{|T_j w| < k} G)`. -/
theorem A21_memSobolevLoc_trunc {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    (hr : 1 ≤ r) {k j : ℝ} (hk : 0 < k) (hj : 0 < j) (hkj : k ≤ j) {w : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (h : MemSobolev Q r hr (fun x => trunc j hj (w x)) G) :
    MemSobolevLoc Q r hr (fun x => trunc k hk (w x))
      (fun x => if |trunc j hj (w x)| < k then G x else 0) := by
  have key := trunc_locJet hr k hk
    (⟨A21_memLpLoc_of_memLp hr h.1, A21_memLpLoc_of_memLp hr h.2.1, h.2.2⟩ :
      MemSobolevLoc Q r hr (fun x => trunc j hj (w x)) G)
  rw [show (fun x => trunc k hk (w x)) = fun x => trunc k hk (trunc j hj (w x)) from
    funext fun x => (A21_trunc_trunc hk hj hkj (w x)).symm]
  exact key

end A21Helpers

/-- `locexlem#integer-truncations`: integer-height truncation
bounds on a bounded open `Q` give real-height local Sobolev membership and the local linear-growth
bound `∫_K |DT_k w|^p ≤ C_K (1 + k)`, `k ≥ 1`, required by the local clause of `lem:finite`. -/
theorem locexlem.integer_truncations {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (hQ : Bornology.IsBounded (Q : Set (Fin n → ℝ))) (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (w : (Fin n → ℝ) → ℝ) (hw : Integrable w (volume.restrict (Q : Set (Fin n → ℝ))))
    (C : ℝ)
    (hT : ∀ (j : ℕ) (hj : (0 : ℝ) < j), ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      MemSobolev Q p (by linarith) (fun x => trunc j hj (w x)) G ∧
        ∫ x in (Q : Set (Fin n → ℝ)), len (G x) ^ p ≤ C * j) :
    (∀ (k : ℝ) (hk : 0 < k), ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      MemSobolevLoc Q p (by linarith) (fun x => trunc k hk (w x)) G) ∧
    ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q : Set (Fin n → ℝ)) → ∃ CK : ℝ,
      ∀ (k : ℝ) (hk : 0 < k), 1 ≤ k → ∀ G : (Fin n → ℝ) → (Fin n → ℝ),
        MemSobolevLoc Q p (by linarith) (fun x => trunc k hk (w x)) G →
        ∫ x in K, len (G x) ^ p ≤ CK * (1 + k) := by
  -- The boundedness of `Q`, `p < n` and `w ∈ L¹(Q)` are not needed in this step.
  have _ := hQ
  have _ := hpn
  have _ := hw
  have hp1 : (1 : ℝ) ≤ p := by linarith
  refine ⟨fun k hk => ?_, fun K _ hKQ => ⟨max C 0, fun k hk hk1 G hG => ?_⟩⟩
  · have hkj : k ≤ (⌈k⌉₊ : ℝ) := Nat.le_ceil k
    have hj : (0 : ℝ) < (⌈k⌉₊ : ℕ) := hk.trans_le hkj
    obtain ⟨Gj, hGj, -⟩ := hT ⌈k⌉₊ hj
    exact ⟨_, A21_memSobolevLoc_trunc hp1 hk hj hkj hGj⟩
  · have hkj : k ≤ (⌈k⌉₊ : ℝ) := Nat.le_ceil k
    have hj : (0 : ℝ) < (⌈k⌉₊ : ℕ) := hk.trans_le hkj
    obtain ⟨Gj, hGj, hbd⟩ := hT ⌈k⌉₊ hj
    have hH := A21_memSobolevLoc_trunc hp1 hk hj hkj hGj
    have hae : G =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
        fun x => if |trunc _ hj (w x)| < k then Gj x else 0 :=
      weakGradient_ae_eq (fun i => A21_locallyIntegrableOn (A21_memLpLoc_apply hG.2.1 i))
        (fun i => A21_locallyIntegrableOn (A21_memLpLoc_apply hH.2.1 i))
        (fun i φ hφ hc hs => neg_inj.1
          ((hG.2.2 i φ hφ hc hs).2.2.symm.trans (hH.2.2 i φ hφ hc hs).2.2))
    have hint : IntegrableOn (fun x => len (Gj x) ^ p) (Q : Set (Fin n → ℝ)) volume :=
      A21_integrable_len_rpow (by linarith) hGj.2.1
    have hnn : ∀ x, 0 ≤ len (Gj x) ^ p := fun x => Real.rpow_nonneg (A21_len_nonneg _) p
    have hj1 : ((⌈k⌉₊ : ℕ) : ℝ) ≤ 1 + k := by linarith [Nat.ceil_lt_add_one hk.le (R := ℝ)]
    calc ∫ x in K, len (G x) ^ p
        = ∫ x in K, len (if |trunc _ hj (w x)| < k then Gj x else 0) ^ p := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hKQ hae] with x hx
          rw [hx]
      _ ≤ ∫ x in K, len (Gj x) ^ p := by
          refine integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (A21_len_nonneg _) p)
            (hint.mono_set hKQ) (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          split_ifs
          · exact le_rfl
          · rw [A21_len_zero, Real.zero_rpow (by linarith)]
            exact hnn x
      _ ≤ ∫ x in (Q : Set (Fin n → ℝ)), len (Gj x) ^ p :=
          setIntegral_mono_set hint (Filter.Eventually.of_forall hnn) (ae_of_all _ hKQ)
      _ ≤ C * ((⌈k⌉₊ : ℕ) : ℝ) := hbd
      _ ≤ max C 0 * ((⌈k⌉₊ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
      _ ≤ max C 0 * (1 + k) := mul_le_mul_of_nonneg_left hj1 (le_max_right _ _)

end PLaplace.Paper

end
