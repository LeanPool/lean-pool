/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.Trace.Defs
public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Jacobian
public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Integral
public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Sobolev
public import LeanPool.SolaUnique.Library.Geometry.Reflection.Even
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Charts
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.AmbientDensity
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Boxes
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import LeanPool.SolaUnique.Library.Common.Sobolev.BoundaryCharts
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals

/-!
# The boundary trace operator

`existsUnique_trace`: on a bounded Lipschitz domain `Ω ⊆ ℝⁿ`, `n ≥ 2`, `1 ≤ s < ∞`, there is a
unique bounded real linear `T: W^{1,s}(Ω) → Lˢ(σ)`, `σ = surfaceMeasure Ω`, with
`IsTraceOperator hn Ω hb hΩ s T`.

Route. The key estimate is the trace inequality for representatives continuous on `closure Ω`
(`DT1_trace_ineq`): if `u ∈ W^{1,s}(Ω)` and `f` is continuous on `closure Ω` with `u = f` a.e. on
`Ω`, then `f ∈ Lˢ(σ)` and `‖f‖_{Lˢ(σ)} ≤ C ‖u‖_{W^{1,s}(Ω)}`, with `C` independent of `u`, `f`.

* Flat estimate (`DT1_flat`): on the half-cube
  `(-1, 1)^k × (0, 1)` (`DT1_half`), for `w ∈ W^{1,s}` and `F` a.e. equal to `w` and continuous on
  `[0, 1)` along a.e. normal line,
  `∫_{(-1,1)^k} |F(y, 0)|ˢ ≤ 2^(s-1) (4ˢ ∫ |w|ˢ + ∫ |∇w|ˢ)`.
  On a.e. normal line the absolutely continuous representatives on the inner boxes `DT1_inner`
  agree with
  `F`, and the fundamental theorem of calculus for absolutely continuous functions gives the
  pointwise endpoint bound `|F(y, 0)| ≤ 4 ∫₀¹ |w(y, t)| dt + ∫₀¹ |∇w(y, t)| dt` (`DT1_line`);
  Jensen (`DT1_jensen`) and Fubini (`DT1_slice`, `lintegral_openBox_insertLast`) integrate it.
* Charts: the Lipschitz chart theorem gives finitely many bi-Lipschitz charts `Ψ_j` from the cube
with a common constant
  `A`, mapping the upper half-cube into `Ω` and the face onto the covered part of the frontier.
  The restriction of `u` to the image of the half-cube (`DT1_restrict`, `DT1_restr_chart`) is
  pulled back in the Sobolev graph, its value agreeing with `f ∘ Ψ_j` a.e. by `DT1_ae_comp`. On
  the covered
  part of the frontier, `σ` is at most `A^k` times the chart image of Lebesgue measure on the face
  (`surfaceMeasure_lintegral_le`), by the Lipschitz image bound for the Hausdorff measure and
  `μHE[k] = volume` on `EuclideanSpace ℝ (Fin k)`. Summing over the charts gives the inequality.
* Operator: the classes with a representative continuous on `closure Ω` form a subspace `DT1_D`,
  dense by `DT1_dense`; continuous representatives of one class agree on `closure Ω`
  (`DT1_eqOn_closure`), so `u ↦ [f]` is a well-defined linear map `DT1_T0`, bounded by the trace
  inequality. Its extension `LinearMap.extendOfNorm` is the trace; two trace operators agree on
  the dense subspace, hence everywhere (`LinearMap.extendOfNorm_unique`).
-/

public section

open MeasureTheory
open scoped ContDiff NNReal

namespace PLaplace

section DT1Helpers

open Set Filter Topology
open scoped ENNReal

/-- Two representatives continuous on `closure Ω` that agree a.e. on `Ω` agree on `closure Ω`. -/
theorem DT1_eqOn_closure {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f g : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (Fin n → ℝ))))
    (hg : ContinuousOn g (closure (Ω : Set (Fin n → ℝ))))
    (h : f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] g) :
    EqOn f g (closure (Ω : Set (Fin n → ℝ))) :=
  (Measure.eqOn_open_of_ae_eq h Ω.isOpen (hf.mono subset_closure)
    (hg.mono subset_closure)).of_subset_closure hf hg subset_closure subset_rfl

/-- Two representatives continuous on `closure Ω` of the same class agree `σ`-a.e. -/
theorem DT1_ae_eq_of_rep {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ}
    [Fact (1 ≤ s)] {u : SobolevSpace Ω s} {f g : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (Fin n → ℝ))))
    (huf : u.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f)
    (hg : ContinuousOn g (closure (Ω : Set (Fin n → ℝ))))
    (hug : u.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] g) :
    f =ᵐ[surfaceMeasure Ω] g := by
  have hE := DT1_eqOn_closure hf hg (huf.symm.trans hug)
  rw [surfaceMeasure, Filter.EventuallyEq, ae_restrict_iff' isClosed_frontier.measurableSet]
  exact Eventually.of_forall fun x hx => hE (frontier_subset_closure hx)

/-- The margin `1 / (m + 5)` of the `m`-th inner box. -/
@[expose] noncomputable def DT1_δ (m : ℕ) : ℝ := 1 / ((m : ℝ) + 5)

theorem DT1_δ_pos (m : ℕ) : 0 < DT1_δ m :=
  one_div_pos.2 (by positivity)

theorem DT1_δ_le (m : ℕ) : DT1_δ m ≤ 1 / 5 := by
  unfold DT1_δ
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem DT1_tendsto_δ : Tendsto DT1_δ atTop (𝓝 0) := by
  change Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 5)) atTop (𝓝 0)
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 5 tendsto_natCast_atTop_atTop)

/-- A function absolutely continuous on every compact subinterval of `(a, b)` is continuous on
`(a, b)`. -/
theorem DT1_continuousOn_of_ac {v : ℝ → ℝ} {a b : ℝ}
    (h : ∀ c d, a < c → c ≤ d → d < b → AbsolutelyContinuousOnInterval v c d) :
    ContinuousOn v (Ioo a b) := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  have hc := (h ((a + x) / 2) ((x + b) / 2) (by linarith) (by linarith) (by linarith)).continuousOn
  rw [uIcc_of_le (by linarith)] at hc
  exact (hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

/-- The one-dimensional endpoint estimate: a function continuous on `[0, 1)` which agrees a.e. on
`(0, 1)` with `ψ`, where `ψ` has absolutely continuous representatives with derivative `g` on the
inner intervals, satisfies `|φ 0| ≤ 4 ∫₀¹ |ψ| + ∫₀¹ |g|`. -/
theorem DT1_line {φ ψ g : ℝ → ℝ} (hφ : ContinuousOn φ (Ico 0 1))
    (hψ : ψ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] φ)
    (hacl : ∀ᶠ m : ℕ in atTop, ∃ v : ℝ → ℝ,
      v =ᵐ[volume.restrict (Ioo (DT1_δ m) (1 - DT1_δ m))] ψ ∧
      (∀ c d, DT1_δ m < c → c ≤ d → d < 1 - DT1_δ m → AbsolutelyContinuousOnInterval v c d) ∧
      ∀ᵐ t ∂volume.restrict (Ioo (DT1_δ m) (1 - DT1_δ m)), HasDerivAt v (g t) t) :
    ‖φ 0‖ₑ ≤ 4 * (∫⁻ t in Ioo (0 : ℝ) 1, ‖ψ t‖ₑ) + ∫⁻ t in Ioo (0 : ℝ) 1, ‖g t‖ₑ := by
  set P := ∫⁻ t in Ioo (0 : ℝ) 1, ‖ψ t‖ₑ
  set G := ∫⁻ t in Ioo (0 : ℝ) 1, ‖g t‖ₑ
  have key : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ‖φ t‖ₑ ≤ 4 * P + G := by
    intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    obtain ⟨m, hm, hmt⟩ := (hacl.and (DT1_tendsto_δ.eventually (gt_mem_nhds
      (half_pos ht0)))).exists
    obtain ⟨v, hvψ, hac, hder⟩ := hm
    have hδ0 := DT1_δ_pos m
    have hδ1 := DT1_δ_le m
    set δ := DT1_δ m
    have hsub : Ioo δ (1 - δ) ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hδ0.le (by linarith)
    have hvφ : EqOn v φ (Ioo δ (1 - δ)) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo (DT1_continuousOn_of_ac hac)
        (hφ.mono (hsub.trans Ioo_subset_Ico_self))
      exact hvψ.trans (ae_restrict_of_ae_restrict_of_subset hsub hψ)
    have htI : t ∈ Ioo δ (1 - δ) := ⟨by linarith, by linarith⟩
    -- the pointwise comparison with `τ ∈ [1/2, 3/4]`
    have hτ : ∀ τ ∈ Ioo (1 / 2 : ℝ) (3 / 4), ‖φ t‖ₑ ≤ ‖φ τ‖ₑ + G := by
      intro τ hτ
      obtain ⟨hτ0, hτ1⟩ := hτ
      have hτI : τ ∈ Ioo δ (1 - δ) := ⟨by linarith, by linarith⟩
      have hftc := (hac t τ (by linarith) (by linarith) (by linarith)).integral_deriv_eq_sub
      have hle : ‖v τ - v t‖ₑ ≤ G := by
        rw [← hftc, intervalIntegral.integral_of_le (by linarith)]
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        have hsub' : Ioc t τ ⊆ Ioo δ (1 - δ) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hae : ∀ᵐ x ∂volume.restrict (Ioc t τ), ‖deriv v x‖ₑ = ‖g x‖ₑ := by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub' hder] with x hx
          rw [hx.deriv]
        rw [lintegral_congr_ae hae]
        exact lintegral_mono_set (hsub'.trans hsub)
      calc ‖φ t‖ₑ = ‖v t‖ₑ := by rw [hvφ htI]
        _ = ‖v τ - (v τ - v t)‖ₑ := by rw [sub_sub_cancel]
        _ ≤ ‖v τ‖ₑ + ‖v τ - v t‖ₑ := eNorm_sub_le
        _ ≤ ‖v τ‖ₑ + G := by gcongr
        _ = ‖φ τ‖ₑ + G := by rw [hvφ hτI]
    -- average over `τ`
    have hq : ENNReal.ofReal (1 / 4) * 4 = 1 := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hav : ‖φ t‖ₑ * ENNReal.ofReal (1 / 4) ≤ P + G * ENNReal.ofReal (1 / 4) := by
      have hvol : volume (Ioo (1 / 2 : ℝ) (3 / 4)) = ENNReal.ofReal (1 / 4) := by
        rw [Real.volume_Ioo]; norm_num
      calc ‖φ t‖ₑ * ENNReal.ofReal (1 / 4) = ∫⁻ _τ in Ioo (1 / 2 : ℝ) (3 / 4), ‖φ t‖ₑ := by
            rw [setLIntegral_const, hvol]
        _ ≤ ∫⁻ τ in Ioo (1 / 2 : ℝ) (3 / 4), (‖φ τ‖ₑ + G) :=
            setLIntegral_mono' measurableSet_Ioo hτ
        _ = (∫⁻ τ in Ioo (1 / 2 : ℝ) (3 / 4), ‖φ τ‖ₑ) + G * ENNReal.ofReal (1 / 4) := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvol]
        _ ≤ P + G * ENNReal.ofReal (1 / 4) := by
            gcongr
            have hsub2 : Ioo (1 / 2 : ℝ) (3 / 4) ⊆ Ioo 0 1 :=
              Ioo_subset_Ioo (by norm_num) (by norm_num)
            have hae : ∀ᵐ τ ∂volume.restrict (Ioo (1 / 2 : ℝ) (3 / 4)), ‖φ τ‖ₑ = ‖ψ τ‖ₑ := by
              filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub2 hψ] with τ hτ
              rw [hτ]
            rw [lintegral_congr_ae hae]
            exact lintegral_mono_set hsub2
    calc ‖φ t‖ₑ = ‖φ t‖ₑ * ENNReal.ofReal (1 / 4) * 4 := by rw [mul_assoc, hq, mul_one]
      _ ≤ (P + G * ENNReal.ofReal (1 / 4)) * 4 := by gcongr
      _ = 4 * P + G := by rw [add_mul, mul_assoc, hq, mul_one, mul_comm]
  -- let `t → 0⁺`
  have hcont : Tendsto (fun t => ‖φ t‖ₑ) (𝓝[>] 0) (𝓝 ‖φ 0‖ₑ) := by
    have h1 : ContinuousWithinAt φ (Ico 0 1) 0 := hφ 0 ⟨le_rfl, by norm_num⟩
    have h2 : Ico (0 : ℝ) 1 ∈ 𝓝[>] 0 :=
      mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) Ioo_subset_Ico_self
    exact (continuous_eNorm.tendsto _).comp (h1.mono_of_mem_nhdsWithin h2)
  refine le_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  exact key t ht

/-- Fubini slicing of an a.e. statement on a box along the last coordinate. -/
theorem DT1_slice {k : ℕ} {α β : ℝ} {a b : Fin k → ℝ} {R : ℝ → (Fin k → ℝ) → Prop}
    (h : ∀ᵐ x ∂volume.restrict (openBox (Fin.insertNth (Fin.last k) α a)
        (Fin.insertNth (Fin.last k) β b) : Set (Fin (k + 1) → ℝ)),
      R (x (Fin.last k)) (Fin.removeNth (Fin.last k) x)) :
    ∀ᵐ y ∂volume.restrict (openBox a b : Set (Fin k → ℝ)),
      ∀ᵐ t ∂volume.restrict (Ioo α β), R t y := by
  rw [ae_restrict_iff' (openBox _ _).isOpen.measurableSet] at h
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm
  have h2 := hmp.quasiMeasurePreserving.ae h
  have h3 := (Measure.measurePreserving_swap (μ := (volume : Measure (Fin k → ℝ)))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h2
  have h4 := Measure.ae_ae_of_ae_prod h3
  filter_upwards [ae_restrict_of_ae h4, ae_restrict_mem (openBox a b).isOpen.measurableSet]
    with y hy hyB
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hy] with t ht htI
  have := ht ((insertLast_mem_openBox t α β y a b).2 ⟨htI, hyB⟩)
  change R ((Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ) (Fin.last k))
    (Fin.removeNth (Fin.last k) (Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ)) at this
  rwa [Fin.insertNth_apply_same, Fin.removeNth_insertNth] at this

/-- A statement holding for a.e. `t` of a nondegenerate interval holds. -/
theorem DT1_of_ae_Ioo {α β : ℝ} (hαβ : α < β) {P : Prop}
    (h : ∀ᵐ _t ∂volume.restrict (Ioo α β), P) : P := by
  have : (ae (volume.restrict (Ioo α β))).NeBot :=
    ae_restrict_neBot.2 (by rw [Real.volume_Ioo]; simpa using hαβ)
  obtain ⟨_, ht⟩ := h.exists
  exact ht

/-- Restricting an a.e. statement from a smaller set. -/
theorem DT1_ae_of_subset {m : ℕ} {S S' : Set (Fin m → ℝ)} (hS : MeasurableSet S)
    {P : (Fin m → ℝ) → Prop} (h : ∀ᵐ y ∂volume.restrict S, P y) :
    ∀ᵐ y ∂volume.restrict S', y ∈ S → P y :=
  ae_restrict_of_ae ((ae_restrict_iff' hS).1 h)

/-- The closure of an open box lies in a strictly larger box. -/
theorem DT1_closure_box_subset {m : ℕ} {a b a' b' : Fin m → ℝ} (hab : ∀ i, a i < b i)
    (ha : ∀ i, a' i < a i) (hb : ∀ i, b i < b' i) :
    closure (openBox a b : Set (Fin m → ℝ)) ⊆ openBox a' b' := by
  simp only [openBox, TopologicalSpace.Opens.coe_mk, closure_pi_set]
  intro x hx i _
  have hxi : x i ∈ closure (Ioo (a i) (b i)) := hx i (Set.mem_univ i)
  rw [closure_Ioo (hab i).ne] at hxi
  exact ⟨(ha i).trans_le hxi.1, hxi.2.trans_lt (hb i)⟩

/-- A point of the open cube lies in the `m`-th inner cube for all large `m`. -/
theorem DT1_eventually_mem {k : ℕ} {y : Fin k → ℝ}
    (hy : y ∈ (openBox (fun _ : Fin k => (-1 : ℝ)) (fun _ => 1) : Set (Fin k → ℝ))) :
    ∀ᶠ m in atTop, y ∈ (openBox (fun _ : Fin k => -1 + DT1_δ m) (fun _ => 1 - DT1_δ m) :
      Set (Fin k → ℝ)) := by
  simp only [openBox, TopologicalSpace.Opens.coe_mk, Set.mem_pi, Set.mem_univ, true_imp_iff,
    mem_Ioo] at hy ⊢
  refine eventually_all.2 fun i => ?_
  obtain ⟨h1, h2⟩ := hy i
  filter_upwards [DT1_tendsto_δ.eventually (gt_mem_nhds (show (0 : ℝ) < min (y i + 1) (1 - y i)
    from lt_min (by linarith) (by linarith)))] with m hm
  exact ⟨by linarith [min_le_left (y i + 1) (1 - y i)],
    by linarith [min_le_right (y i + 1) (1 - y i)]⟩

/-- Jensen's inequality on the unit interval. -/
theorem DT1_jensen {s : ℝ} (hs : 1 ≤ s) {h : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioo (0 : ℝ) 1))) :
    (∫⁻ t in Ioo (0 : ℝ) 1, h t) ^ s ≤ ∫⁻ t in Ioo (0 : ℝ) 1, h t ^ s := by
  have hs0 : 0 < s := by linarith
  have hH := ENNReal.lintegral_mul_norm_pow_le (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (f := fun t => h t ^ s) (g := fun _ => 1) (hh.pow_const s) aemeasurable_const
    (p := 1 / s) (q := 1 - 1 / s) (by positivity)
    (by rw [sub_nonneg, div_le_one hs0]; exact hs) (by ring)
  have e : ∀ t, (h t ^ s) ^ (1 / s) = h t := fun t => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
  simp only [ENNReal.one_rpow, mul_one, e, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at hH
  calc (∫⁻ t in Ioo (0 : ℝ) 1, h t) ^ s
      ≤ ((∫⁻ t in Ioo (0 : ℝ) 1, h t ^ s) ^ (1 / s)) ^ s := ENNReal.rpow_le_rpow hH hs0.le
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, h t ^ s := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one]

/-- The face `(-1, 1)^k`. -/
abbrev DT1_face (k : ℕ) : TopologicalSpace.Opens (Fin k → ℝ) := cubeFace k

/-- The half-cube `(-1, 1)^k × (0, 1)`, last coordinate normal. -/
abbrev DT1_half (k : ℕ) : TopologicalSpace.Opens (Fin (k + 1) → ℝ) :=
  openBox (Fin.insertNth (Fin.last k) 0 fun _ => -1) (Fin.insertNth (Fin.last k) 1 fun _ => 1)

/-- The `m`-th inner box of the half-cube. -/
noncomputable abbrev DT1_inner (k m : ℕ) : TopologicalSpace.Opens (Fin (k + 1) → ℝ) :=
  openBox (Fin.insertNth (Fin.last k) (DT1_δ m) fun _ => -1 + DT1_δ m)
    (Fin.insertNth (Fin.last k) (1 - DT1_δ m) fun _ => 1 - DT1_δ m)

/-- A coordinatewise relation between two split points. -/
theorem DT1_forall_ins {k : ℕ} {P : ℝ → ℝ → Prop} {x x' : ℝ} {y y' : Fin k → ℝ}
    (h1 : P x x') (h2 : ∀ j, P (y j) (y' j)) :
    ∀ i, P ((Fin.insertNth (Fin.last k) x y : Fin (k + 1) → ℝ) i)
      ((Fin.insertNth (Fin.last k) x' y' : Fin (k + 1) → ℝ) i) := by
  refine (Fin.forall_iff_succAbove (Fin.last k)).2 ⟨?_, fun j => ?_⟩
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]; exact h1
  · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; exact h2 j

theorem DT1_measurable_ins (k : ℕ) :
    Measurable fun p : (Fin k → ℝ) × ℝ =>
      (Fin.insertNth (Fin.last k) p.2 p.1 : Fin (k + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)).symm.measurable.comp
    measurable_swap

/-- The flat trace estimate on the half-cube, for a representative continuous up to the face. -/
theorem DT1_flat {k : ℕ} {s : ℝ} [Fact (1 ≤ s)] (O : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hO : O = DT1_half k) (w : SobolevSpace O s) (F : (Fin (k + 1) → ℝ) → ℝ)
    (hF : ∀ y ∈ (DT1_face k : Set (Fin k → ℝ)),
      ContinuousOn (fun t => F (Fin.insertNth (Fin.last k) t y)) (Ico 0 1))
    (hwF : w.value =ᵐ[volume.restrict (O : Set (Fin (k + 1) → ℝ))] F) :
    ∫⁻ y in (DT1_face k : Set (Fin k → ℝ)), ‖F (Fin.insertNth (Fin.last k) 0 y)‖ₑ ^ s ≤
      2 ^ (s - 1) * (4 ^ s * (∫⁻ x in (O : Set (Fin (k + 1) → ℝ)), ‖w.value x‖ₑ ^ s) +
        ∫⁻ x in (O : Set (Fin (k + 1) → ℝ)), ‖w.grad x‖ₑ ^ s) := by
  subst hO
  have hs : 1 ≤ s := Fact.out
  have hs0 : 0 < s := by linarith
  set G : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun x i => w.grad x i with hG
  have hmem : MemSobolev (DT1_half k) s hs (⇑w.value) G := by
    refine ⟨Lp.memLp _, ?_, w.2⟩
    exact (EuclideanSpace.equiv (Fin (k + 1)) ℝ).toContinuousLinearMap.comp_memLp'
      (Lp.memLp w.grad)
  have hacl := ((jet_iff_acl_on_boxes (by omega) s hs _ _ _).1 hmem).2.2
  have hδ0 := DT1_δ_pos
  have hδ1 := DT1_δ_le
  have hbox : ∀ m, ∃ v : (Fin (k + 1) → ℝ) → ℝ,
      v =ᵐ[volume.restrict (DT1_inner k m : Set (Fin (k + 1) → ℝ))] ⇑w.value ∧
      IsACLRepOnBox (Fin.insertNth (Fin.last k) (DT1_δ m) fun _ => -1 + DT1_δ m)
        (Fin.insertNth (Fin.last k) (1 - DT1_δ m) fun _ => 1 - DT1_δ m) v G := by
    intro m
    have h1 := hδ0 m
    have h2 := hδ1 m
    refine hacl _ _ (DT1_forall_ins (P := (· < ·)) (by linarith) fun _ => by linarith) ?_
    refine DT1_closure_box_subset (DT1_forall_ins (P := (· < ·)) (by linarith)
      fun _ => by linarith) (DT1_forall_ins (P := (· < ·)) h1 fun _ => by linarith)
      (DT1_forall_ins (P := (· < ·)) (by linarith) fun _ => by linarith)
  choose v hv using hbox
  -- the three slicings
  have S1 : ∀ m, ∀ᵐ y ∂volume.restrict
      (openBox (fun _ : Fin k => -1 + DT1_δ m) (fun _ => 1 - DT1_δ m) : Set (Fin k → ℝ)),
      (∀ c d, DT1_δ m < c → c ≤ d → d < 1 - DT1_δ m →
        AbsolutelyContinuousOnInterval (fun t => v m (Fin.insertNth (Fin.last k) t y)) c d) ∧
      ∀ᵐ t ∂volume.restrict (Ioo (DT1_δ m) (1 - DT1_δ m)),
        HasDerivAt (fun r => v m (Fin.insertNth (Fin.last k) r y))
          (G (Fin.insertNth (Fin.last k) t y) (Fin.last k)) t := by
    intro m
    have h := (hv m).2 (Fin.last k)
    have h' := DT1_slice (R := fun (_ : ℝ) (y : Fin k → ℝ) =>
      (∀ c d, DT1_δ m < c → c ≤ d → d < 1 - DT1_δ m →
        AbsolutelyContinuousOnInterval (fun t => v m (Fin.insertNth (Fin.last k) t y)) c d) ∧
      ∀ᵐ t ∂volume.restrict (Ioo (DT1_δ m) (1 - DT1_δ m)),
        HasDerivAt (fun r => v m (Fin.insertNth (Fin.last k) r y))
          (G (Fin.insertNth (Fin.last k) t y) (Fin.last k)) t) (by
      filter_upwards [h] with x hx
      simp only [Fin.insertNth_apply_same] at hx
      simp only [Fin.insertNth_removeNth]
      exact hx)
    filter_upwards [h'] with y hy
    exact DT1_of_ae_Ioo (by linarith [hδ0 m, hδ1 m]) hy
  have S2 : ∀ m, ∀ᵐ y ∂volume.restrict
      (openBox (fun _ : Fin k => -1 + DT1_δ m) (fun _ => 1 - DT1_δ m) : Set (Fin k → ℝ)),
      ∀ᵐ t ∂volume.restrict (Ioo (DT1_δ m) (1 - DT1_δ m)),
        v m (Fin.insertNth (Fin.last k) t y) = w.value (Fin.insertNth (Fin.last k) t y) := by
    intro m
    refine DT1_slice (R := fun t y => v m (Fin.insertNth (Fin.last k) t y) =
      w.value (Fin.insertNth (Fin.last k) t y)) ?_
    filter_upwards [(hv m).1] with x hx
    simp only [Fin.insertNth_self_removeNth]
    exact hx
  have S3 : ∀ᵐ y ∂volume.restrict (DT1_face k : Set (Fin k → ℝ)),
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        w.value (Fin.insertNth (Fin.last k) t y) = F (Fin.insertNth (Fin.last k) t y) := by
    refine DT1_slice (R := fun t y => w.value (Fin.insertNth (Fin.last k) t y) =
      F (Fin.insertNth (Fin.last k) t y)) ?_
    filter_upwards [hwF] with x hx
    simp only [Fin.insertNth_self_removeNth]
    exact hx
  have hgood : ∀ᵐ y ∂volume.restrict (DT1_face k : Set (Fin k → ℝ)),
      ∀ m, y ∈ (openBox (fun _ : Fin k => -1 + DT1_δ m) (fun _ => 1 - DT1_δ m) :
        Set (Fin k → ℝ)) →
        ((∀ c d, DT1_δ m < c → c ≤ d → d < 1 - DT1_δ m →
          AbsolutelyContinuousOnInterval (fun t => v m (Fin.insertNth (Fin.last k) t y)) c d) ∧
        ∀ᵐ t ∂volume.restrict (Ioo (DT1_δ m) (1 - DT1_δ m)),
          HasDerivAt (fun r => v m (Fin.insertNth (Fin.last k) r y))
            (G (Fin.insertNth (Fin.last k) t y) (Fin.last k)) t) ∧
        ∀ᵐ t ∂volume.restrict (Ioo (DT1_δ m) (1 - DT1_δ m)),
          v m (Fin.insertNth (Fin.last k) t y) = w.value (Fin.insertNth (Fin.last k) t y) := by
    rw [ae_all_iff]
    intro m
    filter_upwards [DT1_ae_of_subset (openBox _ _).isOpen.measurableSet (S1 m),
      DT1_ae_of_subset (openBox _ _).isOpen.measurableSet (S2 m)] with y h1 h2 hy
    exact ⟨h1 hy, h2 hy⟩
  -- the pointwise bound on a.e. normal line
  have hpt : ∀ᵐ y ∂volume.restrict (DT1_face k : Set (Fin k → ℝ)),
      ‖F (Fin.insertNth (Fin.last k) 0 y)‖ₑ ≤
        4 * (∫⁻ t in Ioo (0 : ℝ) 1, ‖w.value (Fin.insertNth (Fin.last k) t y)‖ₑ) +
          ∫⁻ t in Ioo (0 : ℝ) 1, ‖w.grad (Fin.insertNth (Fin.last k) t y)‖ₑ := by
    filter_upwards [hgood, S3, ae_restrict_mem (DT1_face k).isOpen.measurableSet]
      with y hm hF' hy
    refine (DT1_line (φ := fun t => F (Fin.insertNth (Fin.last k) t y))
      (ψ := fun t => w.value (Fin.insertNth (Fin.last k) t y))
      (g := fun t => G (Fin.insertNth (Fin.last k) t y) (Fin.last k)) (hF y hy) hF' ?_).trans ?_
    · filter_upwards [DT1_eventually_mem hy] with m hym
      obtain ⟨⟨hac, hder⟩, hvw⟩ := hm m hym
      exact ⟨fun t => v m (Fin.insertNth (Fin.last k) t y), hvw, hac, hder⟩
    · gcongr with t
      exact PiLp.eNorm_apply_le _ _
  -- raise to the power `s` and integrate
  have hins := DT1_measurable_ins k
  have hvm : Measurable fun x => ‖w.value x‖ₑ := (Lp.stronglyMeasurable w.value).measurable.eNorm
  have hgm : Measurable fun x => ‖w.grad x‖ₑ := (Lp.stronglyMeasurable w.grad).measurable.eNorm
  have hline : ∀ H : (Fin (k + 1) → ℝ) → ℝ≥0∞, Measurable H → ∀ y : Fin k → ℝ,
      Measurable fun t : ℝ => H (Fin.insertNth (Fin.last k) t y) :=
    fun H hH y => hH.comp (hins.comp (measurable_const.prodMk measurable_id))
  have hint : ∀ H : (Fin (k + 1) → ℝ) → ℝ≥0∞, Measurable H →
      Measurable fun y : Fin k → ℝ =>
        ∫⁻ t in Ioo (0 : ℝ) 1, H (Fin.insertNth (Fin.last k) t y) :=
    fun H hH => (hH.comp hins).lintegral_prod_right'
  have hpt2 : ∀ᵐ y ∂volume.restrict (DT1_face k : Set (Fin k → ℝ)),
      ‖F (Fin.insertNth (Fin.last k) 0 y)‖ₑ ^ s ≤
        2 ^ (s - 1) * (4 ^ s *
          (∫⁻ t in Ioo (0 : ℝ) 1, ‖w.value (Fin.insertNth (Fin.last k) t y)‖ₑ ^ s) +
          ∫⁻ t in Ioo (0 : ℝ) 1, ‖w.grad (Fin.insertNth (Fin.last k) t y)‖ₑ ^ s) := by
    filter_upwards [hpt] with y hy
    calc _ ≤ (4 * (∫⁻ t in Ioo (0 : ℝ) 1, ‖w.value (Fin.insertNth (Fin.last k) t y)‖ₑ) +
          ∫⁻ t in Ioo (0 : ℝ) 1, ‖w.grad (Fin.insertNth (Fin.last k) t y)‖ₑ) ^ s :=
          ENNReal.rpow_le_rpow hy hs0.le
      _ ≤ 2 ^ (s - 1) *
          ((4 * (∫⁻ t in Ioo (0 : ℝ) 1, ‖w.value (Fin.insertNth (Fin.last k) t y)‖ₑ)) ^ s +
          (∫⁻ t in Ioo (0 : ℝ) 1, ‖w.grad (Fin.insertNth (Fin.last k) t y)‖ₑ) ^ s) :=
          ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hs
      _ ≤ _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le]
          gcongr
          · exact DT1_jensen hs (h := fun t => ‖w.value (Fin.insertNth (Fin.last k) t y)‖ₑ)
              (hline _ hvm y).aemeasurable
          · exact DT1_jensen hs (h := fun t => ‖w.grad (Fin.insertNth (Fin.last k) t y)‖ₑ)
              (hline _ hgm y).aemeasurable
  have hA := hint _ (hvm.pow_const s)
  have hB := hint _ (hgm.pow_const s)
  have e1 : ∫⁻ y in (DT1_face k : Set (Fin k → ℝ)),
      ∫⁻ t in Ioo (0 : ℝ) 1, ‖w.value (Fin.insertNth (Fin.last k) t y)‖ₑ ^ s =
      ∫⁻ x in (DT1_half k : Set (Fin (k + 1) → ℝ)), ‖w.value x‖ₑ ^ s :=
    lintegral_openBox_insertLast (H := fun x => ‖w.value x‖ₑ ^ s) (hvm.pow_const s)
  have e2 : ∫⁻ y in (DT1_face k : Set (Fin k → ℝ)),
      ∫⁻ t in Ioo (0 : ℝ) 1, ‖w.grad (Fin.insertNth (Fin.last k) t y)‖ₑ ^ s =
      ∫⁻ x in (DT1_half k : Set (Fin (k + 1) → ℝ)), ‖w.grad x‖ₑ ^ s :=
    lintegral_openBox_insertLast (H := fun x => ‖w.grad x‖ₑ ^ s) (hgm.pow_const s)
  refine (lintegral_mono_ae hpt2).trans (le_of_eq ?_)
  have h2 : (2 : ℝ≥0∞) ^ (s - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  have h4 : (4 : ℝ≥0∞) ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofNat_ne_top
  rw [lintegral_const_mul' _ _ h2, lintegral_add_left (hA.const_mul _),
    lintegral_const_mul' _ _ h4, e1, e2]

/-- The norm of the restriction of an `Lᵖ` class to a smaller set. -/
theorem DT1_norm_restrict_le {n : ℕ} {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {S S' : Set (Fin n → ℝ)} (hS : S' ⊆ S) (f : Lp E p (volume.restrict S))
    (hf : MemLp f p (volume.restrict S')) : ‖hf.toLp f‖ ≤ ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_measure _ (Measure.restrict_mono hS le_rfl))

/-- The restriction of a Sobolev class to an open subset. -/
theorem DT1_restrict {n : ℕ} {Ω V : TopologicalSpace.Opens (Fin n → ℝ)}
    (hV : (V : Set (Fin n → ℝ)) ⊆ Ω) {s : ℝ} [Fact (1 ≤ s)] (u : SobolevSpace Ω s) :
    ∃ w : SobolevSpace V s, w.value =ᵐ[volume.restrict (V : Set (Fin n → ℝ))] u.value ∧
      ‖w‖ ≤ ‖u‖ := by
  have hle : volume.restrict (V : Set (Fin n → ℝ)) ≤ volume.restrict (Ω : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hV le_rfl
  have hv : MemLp (⇑u.value) (ENNReal.ofReal s) (volume.restrict (V : Set (Fin n → ℝ))) :=
    (Lp.memLp u.value).mono_measure hle
  have hg : MemLp (⇑u.grad) (ENNReal.ofReal s) (volume.restrict (V : Set (Fin n → ℝ))) :=
    (Lp.memLp u.grad).mono_measure hle
  have hu : HasWeakGradient Ω (⇑u.value) (fun x i => u.grad x i) := u.2
  have hW : HasWeakGradient V (⇑(hv.toLp _)) (fun x i => (hg.toLp _) x i) := by
    intro i φ hφ hφc hφV
    obtain ⟨h1, h2, h3⟩ := hu i φ hφ hφc (hφV.trans hV)
    have hφ0 : ∀ x, x ∉ (V : Set (Fin n → ℝ)) → φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hφV h)
    have hdφ0 : ∀ x, x ∉ (V : Set (Fin n → ℝ)) → fderiv ℝ φ x (Pi.single i 1) = 0 := by
      intro x hx
      refine image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ φ x (Pi.single i 1))
        fun h => hx (hφV ?_)
      refine (closure_mono fun y hy => ?_).trans (tsupport_fderiv_subset ℝ) h
      intro h0
      apply hy
      simp [h0]
    have e1 : (fun x => (hv.toLp _) x * fderiv ℝ φ x (Pi.single i 1))
        =ᵐ[volume.restrict (V : Set (Fin n → ℝ))]
        fun x => u.value x * fderiv ℝ φ x (Pi.single i 1) := by
      filter_upwards [hv.coeFn_toLp] with x hx
      rw [hx]
    have e2 : (fun x => (hg.toLp _) x i * φ x) =ᵐ[volume.restrict (V : Set (Fin n → ℝ))]
        fun x => u.grad x i * φ x := by
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]
    refine ⟨(h1.mono_measure hle).congr e1.symm, (h2.mono_measure hle).congr e2.symm, ?_⟩
    have k1 : ∫ x in (V : Set (Fin n → ℝ)), u.value x * fderiv ℝ φ x (Pi.single i 1) =
        ∫ x in (Ω : Set (Fin n → ℝ)), u.value x * fderiv ℝ φ x (Pi.single i 1) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hdφ0 x hx]),
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => by simp [hdφ0 x fun h => hx (hV h)])]
    have k2 : ∫ x in (V : Set (Fin n → ℝ)), u.grad x i * φ x =
        ∫ x in (Ω : Set (Fin n → ℝ)), u.grad x i * φ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hφ0 x hx]),
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => by simp [hφ0 x fun h => hx (hV h)])]
    rw [integral_congr_ae e1, integral_congr_ae e2, k1, k2]
    exact h3
  refine ⟨⟨WithLp.toLp (ENNReal.ofReal s) (hv.toLp _, hg.toLp _), hW⟩, hv.coeFn_toLp, ?_⟩
  have hp : 0 < (ENNReal.ofReal s).toReal := by
    rw [ENNReal.toReal_ofReal (by linarith [(Fact.out : 1 ≤ s)])]
    linarith [(Fact.out : 1 ≤ s)]
  change ‖WithLp.toLp (ENNReal.ofReal s) (hv.toLp _, hg.toLp _)‖ ≤ ‖u.1‖
  rw [WithLp.prod_norm_eq_add hp, WithLp.prod_norm_eq_add hp]
  refine Real.rpow_le_rpow (by positivity) (add_le_add ?_ ?_) (by positivity)
  · exact Real.rpow_le_rpow (norm_nonneg _)
      (DT1_norm_restrict_le hV u.value hv) hp.le
  · exact Real.rpow_le_rpow (norm_nonneg _)
      (DT1_norm_restrict_le hV u.grad hg) hp.le

/-- The half-cube lies in the cube, above the face. -/
theorem DT1_half_sub {k : ℕ} {x : Fin (k + 1) → ℝ} (hx : x ∈ (DT1_half k : Set _)) :
    x ∈ (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∧
      0 < x (Fin.last k) := by
  rw [← Fin.insertNth_self_removeNth (Fin.last k) x] at hx ⊢
  obtain ⟨ht, hy⟩ := (insertLast_mem_openBox _ _ _ _ _ _).1 hx
  refine ⟨(insertLast_mem_openCube _ _).2 ⟨⟨by linarith [ht.1], ht.2⟩, hy⟩, ?_⟩
  rw [Fin.insertNth_apply_same]
  exact ht.1

/-- An a.e. equality on the target of a bi-Lipschitz chart pulls back to its source. -/
theorem DT1_ae_comp {n : ℕ} {Φ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {L : ℝ≥0}
    (h : LipPair Φ L L) {a b : (Fin n → ℝ) → ℝ} (hab : a =ᵐ[volume.restrict Φ.target] b) :
    (fun y => a (Φ y)) =ᵐ[volume.restrict Φ.source] fun y => b (Φ y) := by
  obtain ⟨-, hnull, -⟩ := jacobian_inverse_ae h
  rw [EventuallyEq, ae_restrict_iff' Φ.open_target.measurableSet, ae_iff] at hab
  rw [EventuallyEq, ae_restrict_iff' Φ.open_source.measurableSet, ae_iff]
  refine measure_mono_null ?_ (hnull _ ?_ hab)
  · intro y hy
    simp only [Set.mem_ofPred_eq, Classical.not_imp] at hy
    refine ⟨Φ y, ?_, Φ.left_inv hy.1⟩
    simp only [Set.mem_ofPred_eq, Classical.not_imp]
    exact ⟨Φ.map_source hy.1, hy.2⟩
  · intro x hx
    simp only [Set.mem_ofPred_eq, Classical.not_imp] at hx
    exact hx.1

/-- The restriction of a boundary chart to the half-cube, with target inside `Ω`. -/
theorem DT1_restr_chart {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) (A : ℝ≥0)
    (hsrc : Ψ.source =
      (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)))
    (hlip : LipPair Ψ A A)
    (hup : ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
        Set (Fin (k + 1) → ℝ)) ∩ {y | 0 < y (Fin.last k)}) = Ψ.target ∩ Ω) :
    ∃ Φ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ),
      Φ.source = (DT1_half k : Set (Fin (k + 1) → ℝ)) ∧
      Φ.target ⊆ (Ω : Set (Fin (k + 1) → ℝ)) ∧ ⇑Φ = ⇑Ψ ∧ LipPair Φ A A := by
  refine ⟨Ψ.restrOpen (DT1_half k : Set (Fin (k + 1) → ℝ)) (DT1_half k).isOpen, ?_, ?_, rfl, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source, hsrc]
    exact Set.inter_eq_right.2 fun x hx => (DT1_half_sub hx).1
  · intro x hx
    have hxt : x ∈ Ψ.target := hx.1
    have hxs' : Ψ.symm x ∈ (DT1_half k : Set (Fin (k + 1) → ℝ)) := hx.2
    have hmem : Ψ (Ψ.symm x) ∈ ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1)
        (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∩ {y | 0 < y (Fin.last k)}) :=
      ⟨_, ⟨(DT1_half_sub hxs').1, (DT1_half_sub hxs').2⟩, rfl⟩
    rw [hup, Ψ.right_inv hxt] at hmem
    exact hmem.2
  · exact ⟨fun x hx y hy => hlip.1 x hx.1 y hy.1, fun x hx y hy => hlip.2 x hx.1 y hy.1⟩

/-- The trace estimate on the part of the frontier covered by one boundary chart. -/
theorem DT1_chart_bound {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) {s : ℝ}
    [Fact (1 ≤ s)] (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) (A : ℝ≥0)
    {C3 : ℝ} (hC3 : 0 < C3)
    (hsrc : Ψ.source =
      (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)))
    (hlip : LipPair Ψ A A)
    (hup : ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
        Set (Fin (k + 1) → ℝ)) ∩ {y | 0 < y (Fin.last k)}) = Ψ.target ∩ Ω)
    (hface : ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
        Set (Fin (k + 1) → ℝ)) ∩ {y | y (Fin.last k) = 0}) =
      Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)))
    (hX3 : ∀ Φ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ), LipPair Φ A A →
      ∃ B : SobolevSpace ⟨Φ.target, Φ.open_target⟩ s → SobolevSpace ⟨Φ.source, Φ.open_source⟩ s,
        ∀ w, (B w).value =ᵐ[volume.restrict Φ.source] (fun y => w.value (Φ y)) ∧
          ‖B w‖ ≤ C3 * ‖w‖)
    (u : SobolevSpace Ω s) (f : (Fin (k + 1) → ℝ) → ℝ)
    (hf : ContinuousOn f (closure (Ω : Set (Fin (k + 1) → ℝ))))
    (huf : u.value =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))] f) :
    ∫⁻ x in Ψ.target, ‖f x‖ₑ ^ s ∂surfaceMeasure Ω ≤
      (A : ℝ≥0∞) ^ k * (2 ^ (s - 1) * (4 ^ s + 1)) * ENNReal.ofReal (C3 * ‖u‖) ^ s := by
  have hs0 : 0 < s := by linarith [(Fact.out : 1 ≤ s)]
  obtain ⟨Φ, hΦs, hΦt, hΦe, hΦlip⟩ := DT1_restr_chart Ω Ψ A hsrc hlip hup
  obtain ⟨B, hB⟩ := hX3 Φ hΦlip
  obtain ⟨w, hwv, hwn⟩ := DT1_restrict (V := ⟨Φ.target, Φ.open_target⟩) hΦt u
  have hwf : w.value =ᵐ[volume.restrict Φ.target] f :=
    hwv.trans (ae_restrict_of_ae_restrict_of_subset hΦt huf)
  have hBF : (B w).value =ᵐ[volume.restrict Φ.source] fun y => f (Ψ y) := by
    rw [← hΦe]
    exact (hB w).1.trans (DT1_ae_comp hΦlip hwf)
  -- continuity up to the face along normal lines
  have hFc : ∀ y ∈ (DT1_face k : Set (Fin k → ℝ)),
      ContinuousOn (fun t => f (Ψ (Fin.insertNth (Fin.last k) t y))) (Ico 0 1) := by
    intro y hy
    have hin : ∀ t ∈ Ico (0 : ℝ) 1,
        (Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ) ∈ Ψ.source := fun t ht => by
      rw [hsrc]; exact (insertLast_mem_openCube t y).2 ⟨⟨by linarith [ht.1], ht.2⟩, hy⟩
    have hcl : ∀ t ∈ Ico (0 : ℝ) 1, Ψ (Fin.insertNth (Fin.last k) t y) ∈
        closure (Ω : Set (Fin (k + 1) → ℝ)) := by
      intro t ht
      have hQ := hin t ht
      rw [hsrc] at hQ
      have hlast : (Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ) (Fin.last k) = t :=
        Fin.insertNth_apply_same _ _ _
      rcases ht.1.lt_or_eq with htp | ht0
      · have hmem : Ψ (Fin.insertNth (Fin.last k) t y) ∈ ⇑Ψ ''
            ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∩
              {y | 0 < y (Fin.last k)}) :=
          ⟨_, ⟨hQ, show 0 < _ by rw [hlast]; exact htp⟩, rfl⟩
        rw [hup] at hmem
        exact subset_closure hmem.2
      · have hmem : Ψ (Fin.insertNth (Fin.last k) t y) ∈ ⇑Ψ ''
            ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∩
              {y | y (Fin.last k) = 0}) :=
          ⟨_, ⟨hQ, show _ = 0 by rw [hlast]; exact ht0.symm⟩, rfl⟩
        rw [hface] at hmem
        exact frontier_subset_closure hmem.2
    have hc : Continuous fun t : ℝ => (Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ) :=
      Continuous.finInsertNth (Fin.last k) continuous_id continuous_const
    exact hf.comp (Ψ.continuousOn.comp hc.continuousOn hin) hcl
  have hflat := DT1_flat (s := s) ⟨Φ.source, Φ.open_source⟩
    (TopologicalSpace.Opens.ext hΦs) (B w) (fun y => f (Ψ y)) hFc hBF
  have hsurf := surfaceMeasure_lintegral_le Ω Ψ A hsrc hlip hface (fun x => ‖f x‖ₑ ^ s)
  -- the norms
  have hnorm : ENNReal.ofReal ‖B w‖ ≤ ENNReal.ofReal (C3 * ‖u‖) :=
    ENNReal.ofReal_le_ofReal ((hB w).2.trans (mul_le_mul_of_nonneg_left hwn hC3.le))
  have hI1 : ∫⁻ x in Φ.source, ‖(B w).value x‖ₑ ^ s ≤ ENNReal.ofReal (C3 * ‖u‖) ^ s := by
    rw [lintegral_enorm_rpow_eq hs0]
    exact ENNReal.rpow_le_rpow
      ((ENNReal.ofReal_le_ofReal (WithLp.norm_fst_le _ _)).trans hnorm) hs0.le
  have hI2 : ∫⁻ x in Φ.source, ‖(B w).grad x‖ₑ ^ s ≤ ENNReal.ofReal (C3 * ‖u‖) ^ s := by
    rw [lintegral_enorm_rpow_eq hs0]
    exact ENNReal.rpow_le_rpow
      ((ENNReal.ofReal_le_ofReal (WithLp.norm_snd_le _ _)).trans hnorm) hs0.le
  calc ∫⁻ x in Ψ.target, ‖f x‖ₑ ^ s ∂surfaceMeasure Ω
      ≤ (A : ℝ≥0∞) ^ k * ∫⁻ y in (DT1_face k : Set (Fin k → ℝ)),
          ‖f (Ψ (Fin.insertNth (Fin.last k) 0 y))‖ₑ ^ s := hsurf
    _ ≤ (A : ℝ≥0∞) ^ k * (2 ^ (s - 1) *
          (4 ^ s * ENNReal.ofReal (C3 * ‖u‖) ^ s + ENNReal.ofReal (C3 * ‖u‖) ^ s)) := by
        gcongr
        refine hflat.trans ?_
        gcongr
        · exact hI1
        · exact hI2
    _ = (A : ℝ≥0∞) ^ k * (2 ^ (s - 1) * (4 ^ s + 1)) * ENNReal.ofReal (C3 * ‖u‖) ^ s := by
        ring

/-- The trace inequality on a bounded Lipschitz domain, for representatives continuous on
`closure Ω`. -/
theorem DT1_trace_ineq {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)] :
    ∃ C : ℝ, ∀ (u : SobolevSpace Ω s) (f : (Fin n → ℝ) → ℝ),
      ContinuousOn f (closure (Ω : Set (Fin n → ℝ))) →
      u.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f →
      MemLp f (ENNReal.ofReal s) (surfaceMeasure Ω) ∧
      ∀ hm : MemLp f (ENNReal.ofReal s) (surfaceMeasure Ω), ‖hm.toLp f‖ ≤ C * ‖u‖ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hs0 : 0 < s := by linarith [(Fact.out : 1 ≤ s)]
  obtain ⟨m, Ψ, A, hcov, hΨ⟩ := exists_boundary_charts Ω hb hΩ
  obtain ⟨C3, hC3, hX3⟩ := exists_pullbackEquiv (n := k + 1) s A A
  have hX3' : ∀ Φ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ), LipPair Φ A A →
      ∃ B : SobolevSpace ⟨Φ.target, Φ.open_target⟩ s →
        SobolevSpace ⟨Φ.source, Φ.open_source⟩ s,
        ∀ w, (B w).value =ᵐ[volume.restrict Φ.source] (fun y => w.value (Φ y)) ∧
          ‖B w‖ ≤ C3 * ‖w‖ := by
    intro Φ hΦ
    obtain ⟨B, hB, -, hBn, -⟩ := hX3 Φ hΦ
    exact ⟨B, fun w => ⟨(hB w).1, hBn w⟩⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0∞,
      M = (m : ℝ≥0∞) * ((A : ℝ≥0∞) ^ k * (2 ^ (s - 1) * (4 ^ s + 1))) := ⟨_, rfl⟩
  have hMt : M ≠ ⊤ := hM ▸
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top ENNReal.coe_ne_top) (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by linarith [(Fact.out : 1 ≤ s)]) ENNReal.ofNat_ne_top)
        (ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofNat_ne_top,
          ENNReal.one_ne_top⟩)))
  refine ⟨(M ^ (1 / s)).toReal * C3, fun u f hf huf => ?_⟩
  have hfm : AEStronglyMeasurable f (surfaceMeasure Ω) :=
    (hf.mono frontier_subset_closure).aestronglyMeasurable isClosed_frontier.measurableSet
  have hae : ∀ᵐ x ∂surfaceMeasure Ω, x ∈ ⋃ j, (Ψ j).target := by
    filter_upwards [ae_restrict_mem (μ := (Measure.euclideanHausdorffMeasure (k + 1 - 1) :
      Measure (EuclideanSpace ℝ (Fin (k + 1)))).map WithLp.ofLp)
      isClosed_frontier.measurableSet] with x hx
    exact hcov hx
  have hI : ∫⁻ x, ‖f x‖ₑ ^ s ∂surfaceMeasure Ω ≤ M * ENNReal.ofReal (C3 * ‖u‖) ^ s := by
    calc ∫⁻ x, ‖f x‖ₑ ^ s ∂surfaceMeasure Ω
        = ∫⁻ x in ⋃ j, (Ψ j).target, ‖f x‖ₑ ^ s ∂surfaceMeasure Ω := by
          rw [Measure.restrict_eq_self_of_ae_mem hae]
      _ ≤ ∫⁻ x, ‖f x‖ₑ ^ s ∂(Measure.sum fun j => (surfaceMeasure Ω).restrict (Ψ j).target) :=
          lintegral_mono' Measure.restrict_iUnion_le le_rfl
      _ = ∑ j, ∫⁻ x in (Ψ j).target, ‖f x‖ₑ ^ s ∂surfaceMeasure Ω := by
          rw [lintegral_sum_measure, tsum_fintype]
      _ ≤ ∑ _j : Fin m, (A : ℝ≥0∞) ^ k * (2 ^ (s - 1) * (4 ^ s + 1)) *
            ENNReal.ofReal (C3 * ‖u‖) ^ s := by
          refine Finset.sum_le_sum fun j _ => ?_
          obtain ⟨hsrc, hlip, hup, hface, -⟩ := hΨ j
          exact DT1_chart_bound Ω (Ψ j) A hC3 hsrc hlip hup hface hX3' u f hf huf
      _ = M * ENNReal.ofReal (C3 * ‖u‖) ^ s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hM]
          ring
  have hp0 : ENNReal.ofReal s ≠ 0 := by simpa using hs0
  have hbound : eLpNorm f (ENNReal.ofReal s) (surfaceMeasure Ω) ≤
      M ^ (1 / s) * ENNReal.ofReal (C3 * ‖u‖) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hfm,
      ENNReal.toReal_ofReal hs0.le]
    calc (∫⁻ x, ‖f x‖ₑ ^ s ∂surfaceMeasure Ω) ^ (1 / s)
        ≤ (M * ENNReal.ofReal (C3 * ‖u‖) ^ s) ^ (1 / s) :=
          ENNReal.rpow_le_rpow hI (by positivity)
      _ = M ^ (1 / s) * ENNReal.ofReal (C3 * ‖u‖) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
  have hfin : M ^ (1 / s) * ENNReal.ofReal (C3 * ‖u‖) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hMt) ENNReal.ofReal_ne_top
  refine ⟨lt_of_le_of_lt hbound (lt_top_iff_ne_top.2 hfin), fun hm => ?_⟩
  rw [Lp.norm_toLp]
  calc (eLpNorm f (ENNReal.ofReal s) (surfaceMeasure Ω)).toReal
      ≤ (M ^ (1 / s) * ENNReal.ofReal (C3 * ‖u‖)).toReal := ENNReal.toReal_mono hfin hbound
    _ = (M ^ (1 / s)).toReal * C3 * ‖u‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_assoc]

/-- The classes with a representative continuous on `closure Ω`. -/
noncomputable def DT1_D {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (s : ℝ)
    [Fact (1 ≤ s)] : Submodule ℝ (SobolevSpace Ω s) where
  carrier := {u | ∃ f : (Fin n → ℝ) → ℝ, ContinuousOn f (closure (Ω : Set (Fin n → ℝ))) ∧
    u.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f}
  zero_mem' := ⟨0, continuousOn_const, by
    change (0 : Lp ℝ (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ)))) =ᵐ[_] _
    exact Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro u v ⟨f, hf, huf⟩ ⟨g, hg, hvg⟩
    refine ⟨f + g, hf.add hg, ?_⟩
    change ⇑(u.value + v.value) =ᵐ[_] _
    filter_upwards [Lp.coeFn_add u.value v.value, huf, hvg] with x hx h1 h2
    rw [hx, Pi.add_apply, h1, h2, Pi.add_apply]
  smul_mem' := by
    rintro c u ⟨f, hf, huf⟩
    refine ⟨c • f, hf.const_smul c, ?_⟩
    change ⇑(c • u.value) =ᵐ[_] _
    filter_upwards [Lp.coeFn_smul c u.value, huf] with x hx h1
    rw [hx, Pi.smul_apply, h1, Pi.smul_apply]

/-- A chosen representative continuous on `closure Ω`. -/
noncomputable def DT1_rep {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ}
    [Fact (1 ≤ s)] (u : DT1_D Ω s) : (Fin n → ℝ) → ℝ :=
  Classical.choose u.2

theorem DT1_rep_spec {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ}
    [Fact (1 ≤ s)] (u : DT1_D Ω s) :
    ContinuousOn (DT1_rep u) (closure (Ω : Set (Fin n → ℝ))) ∧
      (u : SobolevSpace Ω s).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] DT1_rep u :=
  Classical.choose_spec u.2

theorem DT1_memLp {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)] (u : DT1_D Ω s) :
    MemLp (DT1_rep u) (ENNReal.ofReal s) (surfaceMeasure Ω) :=
  ((Classical.choose_spec (DT1_trace_ineq hn Ω hb hΩ s)) u
    (DT1_rep u) (DT1_rep_spec u).1 (DT1_rep_spec u).2).1

theorem DT1_rep_add {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (u v : DT1_D Ω s) : DT1_rep (u + v) =ᵐ[surfaceMeasure Ω] DT1_rep u + DT1_rep v := by
  have h1 := DT1_rep_spec u
  have h2 := DT1_rep_spec v
  have h3 := DT1_rep_spec (u + v)
  refine DT1_ae_eq_of_rep h3.1 h3.2 (h1.1.add h2.1) ?_
  change ⇑((u : SobolevSpace Ω s).value + (v : SobolevSpace Ω s).value) =ᵐ[_] _
  filter_upwards [Lp.coeFn_add (u : SobolevSpace Ω s).value (v : SobolevSpace Ω s).value,
    h1.2, h2.2] with x hx e1 e2
  rw [hx, Pi.add_apply, e1, e2, Pi.add_apply]

theorem DT1_rep_smul {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (c : ℝ) (u : DT1_D Ω s) : DT1_rep (c • u) =ᵐ[surfaceMeasure Ω] c • DT1_rep u := by
  have h1 := DT1_rep_spec u
  have h3 := DT1_rep_spec (c • u)
  refine DT1_ae_eq_of_rep h3.1 h3.2 (h1.1.const_smul c) ?_
  change ⇑(c • (u : SobolevSpace Ω s).value) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul c (u : SobolevSpace Ω s).value, h1.2] with x hx e1
  rw [hx, Pi.smul_apply, e1, Pi.smul_apply]

/-- The trace on the classes with a continuous representative. -/
noncomputable def DT1_T0 {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)] :
    DT1_D Ω s →ₗ[ℝ] Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω) where
  toFun u := (DT1_memLp hn Ω hb hΩ s u).toLp _
  map_add' u v := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (DT1_memLp hn Ω hb hΩ s (u + v)),
      Lp.coeFn_add ((DT1_memLp hn Ω hb hΩ s u).toLp _) ((DT1_memLp hn Ω hb hΩ s v).toLp _),
      MemLp.coeFn_toLp (DT1_memLp hn Ω hb hΩ s u), MemLp.coeFn_toLp (DT1_memLp hn Ω hb hΩ s v),
      DT1_rep_add u v] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  map_smul' c u := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (DT1_memLp hn Ω hb hΩ s (c • u)),
      Lp.coeFn_smul c ((DT1_memLp hn Ω hb hΩ s u).toLp _),
      MemLp.coeFn_toLp (DT1_memLp hn Ω hb hΩ s u), DT1_rep_smul c u] with x h1 h2 h3 h5
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h5, Pi.smul_apply]

theorem DT1_T0_bound {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)] :
    ∃ C, ∀ u : DT1_D Ω s, ‖DT1_T0 hn Ω hb hΩ s u‖ ≤ C * ‖(DT1_D Ω s).subtype u‖ :=
  ⟨_, fun u => ((Classical.choose_spec (DT1_trace_ineq hn Ω hb hΩ s)) u
    (DT1_rep u) (DT1_rep_spec u).1 (DT1_rep_spec u).2).2 (DT1_memLp hn Ω hb hΩ s u)⟩

theorem DT1_T0_ae {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (u : DT1_D Ω s) (f : (Fin n → ℝ) → ℝ) (hf : ContinuousOn f (closure (Ω : Set (Fin n → ℝ))))
    (huf : (u : SobolevSpace Ω s).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f) :
    DT1_T0 hn Ω hb hΩ s u =ᵐ[surfaceMeasure Ω] f :=
  (MemLp.coeFn_toLp (DT1_memLp hn Ω hb hΩ s u)).trans
    (DT1_ae_eq_of_rep (DT1_rep_spec u).1 (DT1_rep_spec u).2 hf huf)

/-- The classes with a continuous representative are dense, by ambient smooth approximation. -/
theorem DT1_dense {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)] :
    DenseRange (DT1_D Ω s).subtype := by
  intro u
  obtain ⟨φ, _wExt, _sw, t, hφ, _, _, ht, _⟩ := exists_ambient_smooth_approx Ω hb hΩ s u
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun j => ?_)
  exact ⟨⟨t j, φ j, (hφ j).1.continuous.continuousOn, (hφ j).2.2.2.2.1⟩, rfl⟩

end DT1Helpers

/-- On a bounded Lipschitz domain, `n ≥ 2`, `1 ≤ s < ∞`, there is a unique bounded real linear
trace `W^{1,s}(Ω) → Lˢ(σ)` agreeing with the boundary values of every representative continuous
on `closure Ω`. -/
theorem existsUnique_trace {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)] :
    ∃! T : SobolevSpace Ω s →L[ℝ] Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω),
      IsTraceOperator hn Ω hb hΩ s T := by
  obtain ⟨C, hC⟩ := DT1_T0_bound hn Ω hb hΩ s
  have hd := DT1_dense Ω hb hΩ s
  refine ⟨(DT1_T0 hn Ω hb hΩ s).extendOfNorm (DT1_D Ω s).subtype, ?_, fun T' hT' => ?_⟩
  · intro u f hf huf
    have hu : u ∈ DT1_D Ω s := ⟨f, hf, huf⟩
    change (DT1_T0 hn Ω hb hΩ s).extendOfNorm (DT1_D Ω s).subtype
      ((DT1_D Ω s).subtype ⟨u, hu⟩) =ᵐ[surfaceMeasure Ω] f
    rw [LinearMap.extendOfNorm_eq hd ⟨C, hC⟩ ⟨u, hu⟩]
    exact DT1_T0_ae hn Ω hb hΩ s ⟨u, hu⟩ f hf huf
  · refine (LinearMap.extendOfNorm_unique hd C hC T' ?_).symm
    refine LinearMap.ext fun u => Lp.ext ?_
    have h := DT1_rep_spec u
    exact (hT' u (DT1_rep u) h.1 h.2).trans (DT1_T0_ae hn Ω hb hΩ s u _ h.1 h.2).symm

end PLaplace

end
