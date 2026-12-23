/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import LeanPool.SolaUnique.Library.DMOP.Predicates.Narrow
public import LeanPool.SolaUnique.Library.Capacity.MeasurePairing.QE
public import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
public import LeanPool.SolaUnique.Library.Capacity.Outer.Null
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.ZeroTrace
public import LeanPool.SolaUnique.Library.Capacity.Outer.ZeroTrace
public import LeanPool.SolaUnique.Library.Capacity.Representative.Obstacle
public import LeanPool.SolaUnique.Library.Sobolev.Product.BoundedZero
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Library.Capacity.Representative.Existence
public import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Common.ScalarComposition
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-!
# From the level formulation to the tail formulation

`isTail_of_isLevel`: under the DMOP field hypotheses, a solution `(u, G, U)` in the level
formulation (`IsLevel`, DMOP Definition 2.29) for the capacitary decomposition `(μd, μp, μm)` of `μ`
is a solution in the tail formulation (`IsTail`, Definition 2.13) with the same `u, G, U`.

* Quasi continuity toolkit. The capacity is monotone and subadditive on two sets
  (`DR1_capacity_union_le`, by the maximum of two competitors, `DR1_exists_max`, built with the
  chain rule `lipschitz_comp_jet`); polar sets lie in open sets of small capacity. Hence continuous
  functions of one or two quasi continuous functions are quasi continuous, and so is a function
  agreeing quasi everywhere with a quasi continuous one. Every `v ∈ W^{1,p}_0(Ω)` has a quasi
  continuous version on `Ω` (`DR1_exists_rep`: zero extension and precise representative), so the
  truncations `T_m U` are quasi continuous (`DR1_tau_qc`).
* Step 1 (`DR1_energy`, `DR1_isPolar_infinite`). The level identity at height `k` tested with
  `T_k u` and coercivity give `ν ∫|D T_k u|^p ≤ k (|μd|(Ω) + βp_k(Ω) + βm_k(Ω))`; the level masses
  are bounded by narrow convergence. Since a quasi continuous version of `±T_k u / k` is `1` q.e. on
  `{U = ±∞}`, the condenser obstacle bound gives `condenser{U = ±∞} ≤ C k^{1-p} → 0`, so these sets
  are polar and `|μd|`-null.
* Step 2 (`DR1_qe_eq_on`). For `k < k'`, with the cutoff `ψ(t) = max 0 (min 1 ((t-k)/(k'-k)))`,
  the quasi continuous function `ψ(T_{k'} U)(wt - wp)` vanishes a.e. (on `{ψ(T_{k'} u) ≠ 0}` one has
  `u > k`), hence q.e.; on `{U = k'}` the cutoff is `1`, so `wt = wp` there q.e., hence
  `βp_{k'}`-a.e. Likewise `wt = wm` `βm_{k'}`-a.e. on `{U = -k'}`.
* Integrability of the flux (`DR1_integrable_flux`). Locality of weak gradients
  (`DR1_grad_eq_zero`, from the chain rule for `max(·,0)`, `min(·,0)` and uniqueness of weak
  gradients) gives `Dw = Dwp` a.e. on `{u > k}` and `Dw = Dwm` on `{u < -k}`; Hölder with
  `|G|^{p-1} ∈ L^{r'}` there and `G = D T_{k+1} u ∈ Lᵖ` on `{|u| < k + 1}` bound `|a(x,G)·Dw|`.
* Step 3. Along `k_j = k + 1 + j`: dominated convergence for the flux, dominated convergence for
  the diffuse term (`wt` bounded q.e., `U` finite `|μd|`-a.e.), and the narrow limits
  `∫ wp dβp_{k_j} → ∫ wp dμp`, `∫ wm dβm_{k_j} → ∫ wm dμm` (`tendsto_iff_forall_integral_tendsto`
  with the bounded continuous `wp`, `wm`). The limit of the level identities is the tail identity.

The proof uses `PLaplace.exists_zeroExtension` and
`PLaplace.Capacity.exists_preciseRep`, used only in `DR1_exists_rep`, for a quasi continuous
representative of the zero extension of a `W^{1,p}_0(Ω)` class; `condenser_le_of_qe_one` takes these
as hypotheses.
-/

public section

section DR1Capacity

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PLaplace.DMOP

variable {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]

/-- The empty set has capacity zero. -/
theorem DR1_capacity_empty (hp : 1 < p) : capacity p (∅ : Set (Fin n → ℝ)) = 0 := by
  refine le_antisymm ?_ zero_le
  refine (iInf₂_le (0 : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
    ⟨∅, isOpen_empty, subset_rfl, by simp⟩).trans ?_
  rw [norm_zero, Real.zero_rpow (by linarith), ENNReal.ofReal_zero]

/-- The derivative of `t ↦ max t 0` is `1` at positive points and `0` elsewhere. -/
theorem DR1_deriv_max (t : ℝ) :
    deriv (fun s : ℝ => max s 0) t = if 0 < t then 1 else 0 := by
  split_ifs with ht
  · have hev : (fun s : ℝ => max s 0) =ᶠ[𝓝 t] fun s => s := by
      filter_upwards [eventually_gt_nhds ht] with s hs using max_eq_left hs.le
    rw [hev.deriv_eq, deriv_id'']
  · rcases lt_or_eq_of_le (not_lt.1 ht) with ht' | ht'
    · have hev : (fun s : ℝ => max s 0) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds ht'] with s hs using max_eq_right hs.le
      rw [hev.deriv_eq, deriv_const]
    · subst ht'
      exact deriv_posPart_zero

/-- A function-level `W^{1,p}(Ω)` jet is represented by an element of `W^{1,p}(Ω)`. -/
theorem DR1_exists_of_jet {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {Gu : (Fin n → ℝ) → (Fin n → ℝ)} (h : MemSobolev Ω p Fact.out u Gu) :
    ∃ z : SobolevSpace Ω p, z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u ∧
      (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] Gu := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hgE : MemLp (fun x => e.symm (Gu x)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    e.symm.toContinuousLinearMap.comp_memLp' h.2.1
  have hmem : HasWeakGradient Ω (⇑(h.1.toLp _)) (fun x i => (hgE.toLp _) x i) := by
    refine PLaplace.hasWeakGradient_congr_ae h.2.2 h.1.coeFn_toLp.symm ?_
    filter_upwards [hgE.coeFn_toLp] with x hx
    funext i
    rw [hx]
    rfl
  refine ⟨⟨WithLp.toLp _ (h.1.toLp _, hgE.toLp _), hmem⟩, h.1.coeFn_toLp, ?_⟩
  filter_upwards [hgE.coeFn_toLp] with x hx
  change WithLp.ofLp ((hgE.toLp _) x) = Gu x
  rw [hx]
  rfl

/-- `‖w‖ᵖ = ‖w‖ᵖ_{Lᵖ} + ‖Dw‖ᵖ_{Lᵖ}` for the `p`-product norm of `W^{1,p}(Ω)`. -/
theorem DR1_norm_rpow_split (hp : 1 < p) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (w : SobolevSpace Ω p) : ‖w‖ ^ p = ‖w.value‖ ^ p + ‖w.grad‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have h := WithLp.prod_norm_eq_add (p := ENNReal.ofReal p) (by rw [hpt]; exact hp0) w.1
  rw [hpt] at h
  have h' : ‖w‖ = (‖w.value‖ ^ p + ‖w.grad‖ ^ p) ^ (1 / p) := h
  rw [h', one_div, Real.rpow_inv_rpow (by positivity) hp0.ne']

/-- `‖f‖ᵖ = ∫ ‖f‖ᵖ` for `f ∈ Lᵖ`. -/
theorem DR1_norm_rpow_eq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {q : ℝ} (hq : 0 < q) (f : Lp E (ENNReal.ofReal q) μ) :
    ‖f‖ ^ q = ∫ x, ‖f x‖ ^ q ∂μ := by
  have h0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
  have hint : 0 ≤ ∫ x, ‖f x‖ ^ q ∂μ := integral_nonneg fun x => by positivity
  rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm h0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal (Real.rpow_nonneg hint _),
    Real.rpow_inv_rpow hint hq.ne']

/-- The `p`-th power of the norm of an `Lᵖ` function is integrable. -/
theorem DR1_integrable_norm_rpow {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {q : ℝ} (hq : 0 < q) (f : Lp E (ENNReal.ofReal q) μ) :
    Integrable (fun x => ‖f x‖ ^ q) μ := by
  have := (Lp.memLp f).integrable_norm_rpow (by simpa using hq) ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hq.le] at this

/-- The pointwise maximum of two elements of `W^{1,p}(ℝⁿ)`: its value is the maximum of the
values and its `p`-th power norm is at most the sum of theirs. -/
theorem DR1_exists_max (hp : 1 < p)
    (w₁ w₂ : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) :
    ∃ w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p,
      w.value =ᵐ[volume.restrict (((⊤ : TopologicalSpace.Opens (Fin n → ℝ))) : Set (Fin n → ℝ))]
        (fun x => max (w₁.value x) (w₂.value x)) ∧ ‖w‖ ^ p ≤ ‖w₁‖ ^ p + ‖w₂‖ ^ p := by
  have hp0 : 0 < p := by linarith
  set d := w₂ - w₁ with hddef
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hd : MemSobolev (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p Fact.out ⇑d.value
      (fun x => WithLp.ofLp (d.grad x)) :=
    ⟨Lp.memLp _, e.toContinuousLinearMap.comp_memLp' (Lp.memLp _), d.2⟩
  set F : ℝ → ℝ := fun t => max t 0 with hFdef
  have hF : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul fun a b => by
    simpa [F, Real.dist_eq] using abs_max_sub_max_le_abs a b 0
  have hv : MemLp (F ∘ ⇑d.value) (ENNReal.ofReal p)
      (volume.restrict (((⊤ : TopologicalSpace.Opens (Fin n → ℝ))) : Set (Fin n → ℝ))) :=
    (Lp.memLp d.value).of_le (hF.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x => by
        simp only [Function.comp_apply, Real.norm_eq_abs, F]
        rcases le_total (d.value x) 0 with h | h
        · rw [max_eq_right h, abs_zero]
          exact abs_nonneg _
        · rw [max_eq_left h])
  obtain ⟨z, hzv, hzg⟩ := DR1_exists_of_jet (lipschitz_comp_jet Fact.out hd hF hv)
  have hsv : (w₁ + z).value = w₁.value + z.value := rfl
  have hsg : (w₁ + z).grad = w₁.grad + z.grad := rfl
  have hdv : d.value = w₂.value - w₁.value := rfl
  have hdg : d.grad = w₂.grad - w₁.grad := rfl
  refine ⟨w₁ + z, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add w₁.value z.value, hzv, Lp.coeFn_sub w₂.value w₁.value]
      with x h1 h2 h3
    rw [hsv, h1, Pi.add_apply, h2, Function.comp_apply, hdv, h3, Pi.sub_apply]
    simp only [F]
    rcases le_total (w₂.value x) (w₁.value x) with h | h
    · rw [max_eq_right (by linarith), max_eq_left h, add_zero]
    · rw [max_eq_left (by linarith), max_eq_right h]
      ring
  · -- the value part
    have hval : ‖(w₁ + z).value‖ ^ p ≤ ‖w₁.value‖ ^ p + ‖w₂.value‖ ^ p := by
      rw [DR1_norm_rpow_eq hp0, DR1_norm_rpow_eq hp0, DR1_norm_rpow_eq hp0,
        ← integral_add (DR1_integrable_norm_rpow hp0 _) (DR1_integrable_norm_rpow hp0 _)]
      refine integral_mono_ae (DR1_integrable_norm_rpow hp0 _)
        ((DR1_integrable_norm_rpow hp0 _).add (DR1_integrable_norm_rpow hp0 _)) ?_
      filter_upwards [Lp.coeFn_add w₁.value z.value, hzv, Lp.coeFn_sub w₂.value w₁.value]
        with x h1 h2 h3
      have hmx : (w₁ + z).value x = w₁.value x ∨ (w₁ + z).value x = w₂.value x := by
        rw [hsv, h1, Pi.add_apply, h2, Function.comp_apply, hdv, h3, Pi.sub_apply]
        simp only [F]
        rcases le_total (w₂.value x - w₁.value x) 0 with h | h
        · left
          rw [max_eq_right h, add_zero]
        · right
          rw [max_eq_left h]
          ring
      have h0 : ∀ y : ℝ, 0 ≤ ‖y‖ ^ p := fun y => Real.rpow_nonneg (norm_nonneg _) _
      rcases hmx with h | h <;> rw [h] <;> linarith [h0 (w₁.value x), h0 (w₂.value x)]
    -- the gradient part
    have hgrad : ‖(w₁ + z).grad‖ ^ p ≤ ‖w₁.grad‖ ^ p + ‖w₂.grad‖ ^ p := by
      rw [DR1_norm_rpow_eq hp0, DR1_norm_rpow_eq hp0, DR1_norm_rpow_eq hp0,
        ← integral_add (DR1_integrable_norm_rpow hp0 _) (DR1_integrable_norm_rpow hp0 _)]
      refine integral_mono_ae (DR1_integrable_norm_rpow hp0 _)
        ((DR1_integrable_norm_rpow hp0 _).add (DR1_integrable_norm_rpow hp0 _)) ?_
      filter_upwards [Lp.coeFn_add w₁.grad z.grad, hzg, Lp.coeFn_sub w₂.grad w₁.grad]
        with x h1 h2 h3
      have hz : z.grad x = deriv F (d.value x) • d.grad x := by
        apply WithLp.ofLp_injective
        rw [WithLp.ofLp_smul, h2]
      have hmx : (w₁ + z).grad x = w₁.grad x ∨ (w₁ + z).grad x = w₂.grad x := by
        rw [hsg, h1, Pi.add_apply, hz, hdg, h3, Pi.sub_apply]
        simp only [F]
        rw [DR1_deriv_max]
        split_ifs
        · right
          rw [one_smul]
          abel
        · left
          rw [zero_smul, add_zero]
      have h0 : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ ‖y‖ ^ p :=
        fun y => Real.rpow_nonneg (norm_nonneg _) _
      rcases hmx with h | h <;> rw [h] <;> linarith [h0 (w₁.grad x), h0 (w₂.grad x)]
    rw [DR1_norm_rpow_split hp, DR1_norm_rpow_split hp, DR1_norm_rpow_split hp]
    linarith

/-- Finite subadditivity of the capacity for two sets, by taking the maximum of two
competitors. -/
theorem DR1_capacity_union_le (hp : 1 < p) (A B : Set (Fin n → ℝ)) :
    capacity p (A ∪ B) ≤ capacity p A + capacity p B := by
  have hp0 : 0 < p := by linarith
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt => ?_
  have hε2 : ((ε / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    have : (0 : ℝ≥0) < ε / 2 := by positivity
    exact_mod_cast this.ne'
  have hA : capacity p A < capacity p A + ((ε / 2 : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.lt_add_right (ENNReal.add_lt_top.1 hlt).1.ne hε2
  have hB : capacity p B < capacity p B + ((ε / 2 : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.lt_add_right (ENNReal.add_lt_top.1 hlt).2.ne hε2
  obtain ⟨w₁, hw₁⟩ := iInf_lt_iff.1 (show (⨅ (w : SobolevSpace
      (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) (_ : ∃ G : Set (Fin n → ℝ), IsOpen G ∧
        A ⊆ G ∧ ∀ᵐ x ∂(volume.restrict G), 1 ≤ w.value x), ENNReal.ofReal (‖w‖ ^ p)) <
      capacity p A + ((ε / 2 : ℝ≥0) : ℝ≥0∞) from hA)
  obtain ⟨⟨G₁, hG₁, hAG₁, h₁⟩, hlt₁⟩ := iInf_lt_iff.1 hw₁
  obtain ⟨w₂, hw₂⟩ := iInf_lt_iff.1 (show (⨅ (w : SobolevSpace
      (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) (_ : ∃ G : Set (Fin n → ℝ), IsOpen G ∧
        B ⊆ G ∧ ∀ᵐ x ∂(volume.restrict G), 1 ≤ w.value x), ENNReal.ofReal (‖w‖ ^ p)) <
      capacity p B + ((ε / 2 : ℝ≥0) : ℝ≥0∞) from hB)
  obtain ⟨⟨G₂, hG₂, hBG₂, h₂⟩, hlt₂⟩ := iInf_lt_iff.1 hw₂
  obtain ⟨w, hwv, hwn⟩ := DR1_exists_max hp w₁ w₂
  have hwv' := (ae_restrict_iff'
    (⊤ : TopologicalSpace.Opens (Fin n → ℝ)).isOpen.measurableSet).1 hwv
  have hmem : ∀ x : Fin n → ℝ, x ∈ (((⊤ : TopologicalSpace.Opens (Fin n → ℝ))) :
      Set (Fin n → ℝ)) := fun x => by
    rw [TopologicalSpace.Opens.coe_top]
    exact Set.mem_univ x
  have hadm : ∀ᵐ x ∂(volume.restrict (G₁ ∪ G₂)), 1 ≤ w.value x := by
    refine (ae_restrict_union_iff _ _ _).2 ⟨?_, ?_⟩
    · filter_upwards [h₁, ae_restrict_of_ae hwv'] with x h hx
      rw [hx (hmem x)]
      exact le_max_of_le_left h
    · filter_upwards [h₂, ae_restrict_of_ae hwv'] with x h hx
      rw [hx (hmem x)]
      exact le_max_of_le_right h
  calc capacity p (A ∪ B) ≤ ENNReal.ofReal (‖w‖ ^ p) :=
        iInf₂_le w ⟨G₁ ∪ G₂, hG₁.union hG₂, Set.union_subset_union hAG₁ hBG₂, hadm⟩
    _ ≤ ENNReal.ofReal (‖w₁‖ ^ p + ‖w₂‖ ^ p) := ENNReal.ofReal_le_ofReal hwn
    _ = ENNReal.ofReal (‖w₁‖ ^ p) + ENNReal.ofReal (‖w₂‖ ^ p) :=
        ENNReal.ofReal_add (by positivity) (by positivity)
    _ ≤ (capacity p A + ((ε / 2 : ℝ≥0) : ℝ≥0∞)) + (capacity p B + ((ε / 2 : ℝ≥0) : ℝ≥0∞)) :=
        add_le_add hlt₁.le hlt₂.le
    _ = capacity p A + capacity p B + ε := by
        rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]

/-- Two sets of capacity `< ε/2` have a union of capacity `< ε`. -/
theorem DR1_capacity_union_lt (hp : 1 < p) {A B : Set (Fin n → ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hA : capacity p A < ENNReal.ofReal (ε / 2)) (hB : capacity p B < ENNReal.ofReal (ε / 2)) :
    capacity p (A ∪ B) < ENNReal.ofReal ε := by
  calc capacity p (A ∪ B) ≤ capacity p A + capacity p B := DR1_capacity_union_le hp A B
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hA hB
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- A polar set lies in open sets of arbitrarily small capacity. -/
theorem DR1_exists_open_of_polar {N : Set (Fin n → ℝ)} (hN : IsPolar p N) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ O : Set (Fin n → ℝ), IsOpen O ∧ N ⊆ O ∧ capacity p O < ENNReal.ofReal ε := by
  have hlt : capacity p N < ENNReal.ofReal ε := by
    rw [show capacity p N = 0 from hN]
    exact ENNReal.ofReal_pos.2 hε
  unfold capacity at hlt
  obtain ⟨w, hw⟩ := iInf_lt_iff.1 hlt
  obtain ⟨⟨O, hO, hNO, hwO⟩, hlt'⟩ := iInf_lt_iff.1 hw
  exact ⟨O, hO, hNO, lt_of_le_of_lt (iInf₂_le w ⟨O, hO, subset_rfl, hwO⟩) hlt'⟩

/-- Quasi continuity on a set passes to subsets. -/
theorem DR1_qc_mono {S T : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : IsQuasiContinuousOn p S f) (hTS : T ⊆ S) : IsQuasiContinuousOn p T f := by
  intro ε hε
  obtain ⟨O, hO, hc, hcont⟩ := hf ε hε
  exact ⟨O, hO, hc, hcont.mono (Set.sdiff_subset_sdiff_left hTS)⟩

/-- A function continuous on `S` is quasi continuous on `S`. -/
theorem DR1_qc_of_continuousOn (hp : 1 < p) {S : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f S) : IsQuasiContinuousOn p S f := by
  intro ε hε
  refine ⟨∅, isOpen_empty, ?_, by simpa using hf⟩
  rw [DR1_capacity_empty hp]
  exact ENNReal.ofReal_pos.2 hε

/-- A continuous function of a quasi continuous function is quasi continuous. -/
theorem DR1_qc_comp {S : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {F : ℝ → ℝ}
    (hF : Continuous F) (hf : IsQuasiContinuousOn p S f) :
    IsQuasiContinuousOn p S (fun x => F (f x)) := by
  intro ε hε
  obtain ⟨O, hO, hc, hcont⟩ := hf ε hε
  exact ⟨O, hO, hc, hF.comp_continuousOn hcont⟩

/-- A continuous function of two quasi continuous functions is quasi continuous. -/
theorem DR1_qc_comp₂ (hp : 1 < p) {S : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) (hf : IsQuasiContinuousOn p S f)
    (hg : IsQuasiContinuousOn p S g) : IsQuasiContinuousOn p S (fun x => F (f x) (g x)) := by
  intro ε hε
  obtain ⟨O₁, hO₁, hc₁, h₁⟩ := hf (ε / 2) (by positivity)
  obtain ⟨O₂, hO₂, hc₂, h₂⟩ := hg (ε / 2) (by positivity)
  refine ⟨O₁ ∪ O₂, hO₁.union hO₂, DR1_capacity_union_lt hp hε hc₁ hc₂, ?_⟩
  have h₁' : ContinuousOn f (S \ (O₁ ∪ O₂)) :=
    h₁.mono (Set.sdiff_subset_sdiff_right Set.subset_union_left)
  have h₂' : ContinuousOn g (S \ (O₁ ∪ O₂)) :=
    h₂.mono (Set.sdiff_subset_sdiff_right Set.subset_union_right)
  exact hF.comp_continuousOn (h₁'.prodMk h₂')

/-- A function agreeing quasi everywhere on `S` with a quasi continuous function is quasi
continuous on `S`. -/
theorem DR1_qc_congr (hp : 1 < p) {S : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsQuasiContinuousOn p S f) (hfg : QuasiEverywhereOn p S (fun x => f x = g x)) :
    IsQuasiContinuousOn p S g := by
  intro ε hε
  obtain ⟨O₁, hO₁, hc₁, hcont⟩ := hf (ε / 2) (by positivity)
  obtain ⟨O₂, hO₂, hN, hc₂⟩ := DR1_exists_open_of_polar hfg (by positivity : 0 < ε / 2)
  refine ⟨O₁ ∪ O₂, hO₁.union hO₂, DR1_capacity_union_lt hp hε hc₁ hc₂, ?_⟩
  refine (hcont.mono (Set.sdiff_subset_sdiff_right Set.subset_union_left)).congr fun x hx => ?_
  by_contra hne
  exact hx.2 (Or.inr (hN ⟨hx.1, fun h => hne h.symm⟩))

/-- Every element of `W^{1,p}_0(Ω)` has a zero extension to `ℝⁿ` with a quasi continuous
representative. -/
theorem DR1_exists_rep (hn : 0 < n) (hp : 1 < p) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (w : zeroTraceSubspace Ω p) :
    ∃ wExt : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p,
      wExt.value =ᵐ[volume] (Ω : Set (Fin n → ℝ)).indicator ⇑(w : SobolevSpace Ω p).value ∧
      ∃ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousRep p wExt f := by
  obtain ⟨Z, hZ⟩ := PLaplace.exists_zeroExtension Ω p
  obtain ⟨f, -, hf, -⟩ := PLaplace.Capacity.exists_preciseRep hn hp (Z w)
  exact ⟨Z w, (hZ w).1, f, hf⟩

/-- Every element of `W^{1,p}_0(Ω)` has a quasi continuous version on `Ω`. -/
theorem DR1_exists_qc (hn : 0 < n) (hp : 1 < p) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (w : zeroTraceSubspace Ω p) :
    ∃ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) f ∧
      f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (w : SobolevSpace Ω p).value := by
  obtain ⟨wExt, hwExt, f, hfq, hfa⟩ := DR1_exists_rep hn hp Ω w
  refine ⟨f, DR1_qc_mono hfq (Set.subset_univ _), ?_⟩
  have h1 : f =ᵐ[volume] (Ω : Set (Fin n → ℝ)).indicator ⇑(w : SobolevSpace Ω p).value :=
    hfa.trans hwExt
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  rw [hx, Set.indicator_of_mem hxΩ]

end PLaplace.DMOP

end DR1Capacity

section DR1Analysis

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace PLaplace.DMOP

variable {n : ℕ}

/-- Cauchy–Schwarz for `dot` and `len`. -/
theorem DR1_abs_dot_le (z y : Fin n → ℝ) : |dot z y| ≤ len z * len y := by
  rw [PLaplace.len_eq_euclideanNorm, PLaplace.len_eq_euclideanNorm]
  have h : dot z y = inner ℝ (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))
      (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) := by
    simp [dot, PiLp.inner_apply, mul_comm]
  rw [h]
  exact abs_real_inner_le_norm _ _

/-- The length of a coordinate field in `Lˢ` is in `Lˢ`. -/
theorem DR1_memLp_len {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : ℝ≥0∞}
    {G : α → (Fin n → ℝ)} (hG : MemLp G s μ) : MemLp (fun x => len (G x)) s μ := by
  have h := ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hG).norm
  have heq : (fun x => len (G x)) =
      fun x => ‖((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap ∘ G) x‖ := by
    funext x
    rw [PLaplace.len_eq_euclideanNorm]
    rfl
  rw [heq]
  exact h

/-- Weak gradients add. -/
theorem DR1_hasWeakGradient_add {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)} (hu : HasWeakGradient Ω u G)
    (hv : HasWeakGradient Ω v H) :
    HasWeakGradient Ω (fun x => u x + v x) (fun x => G x + H x) := by
  intro i φ hφ hc hs
  obtain ⟨h1, h2, h3⟩ := hu i φ hφ hc hs
  obtain ⟨h1', h2', h3'⟩ := hv i φ hφ hc hs
  refine ⟨?_, ?_, ?_⟩
  · exact (h1.add h1').congr (Eventually.of_forall fun x => by simp [add_mul])
  · exact (h2.add h2').congr (Eventually.of_forall fun x => by simp [add_mul])
  · simp only [add_mul, Pi.add_apply]
    rw [integral_add h1 h1', integral_add h2 h2', h3, h3']
    ring

/-- Weak gradients subtract. -/
theorem DR1_hasWeakGradient_sub {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)} (hu : HasWeakGradient Ω u G)
    (hv : HasWeakGradient Ω v H) :
    HasWeakGradient Ω (fun x => u x - v x) (fun x => G x - H x) := by
  intro i φ hφ hc hs
  obtain ⟨h1, h2, h3⟩ := hu i φ hφ hc hs
  obtain ⟨h1', h2', h3'⟩ := hv i φ hφ hc hs
  refine ⟨?_, ?_, ?_⟩
  · exact (h1.sub h1').congr (Eventually.of_forall fun x => by simp [sub_mul])
  · exact (h2.sub h2').congr (Eventually.of_forall fun x => by simp [sub_mul])
  · simp only [sub_mul, Pi.sub_apply]
    rw [integral_sub h1 h1', integral_sub h2 h2', h3, h3']
    ring

/-- Two integrable weak gradients of one function agree a.e. -/
theorem DR1_weakGradient_ae_eq {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)} (hG : HasWeakGradient Ω f G)
    (hH : HasWeakGradient Ω f H) (hGi : Integrable G (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hHi : Integrable H (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    G =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] H := by
  have hi : ∀ i, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), G x i = H x i := by
    intro i
    have hGi' : Integrable (fun x => G x i) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp hGi
    have hHi' : Integrable (fun x => H x i) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp hHi
    have h0 := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (μ := volume.restrict (Ω : Set (Fin n → ℝ))) (f := fun x => G x i - H x i)
      ((hGi'.sub hHi').locallyIntegrable.locallyIntegrableOn _) (fun g hg hgc hgs => by
        obtain ⟨-, hGg, hGe⟩ := hG i g hg hgc hgs
        obtain ⟨-, hHg, hHe⟩ := hH i g hg hgc hgs
        have heq : ∫ x in (Ω : Set (Fin n → ℝ)), G x i * g x =
            ∫ x in (Ω : Set (Fin n → ℝ)), H x i * g x := by linarith
        calc ∫ x, g x • (G x i - H x i) ∂(volume.restrict (Ω : Set (Fin n → ℝ))) =
            ∫ x in (Ω : Set (Fin n → ℝ)), (G x i * g x - H x i * g x) :=
              integral_congr_ae (Eventually.of_forall fun x => by
                simp only [smul_eq_mul]
                ring)
          _ = 0 := by rw [integral_sub hGg hHg, heq, sub_self])
    filter_upwards [h0, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    exact sub_eq_zero.1 (hx hxΩ)
  filter_upwards [ae_all_iff.2 hi] with x hx
  funext i
  exact hx i

/-- Locality of the weak gradient: a `W^{1,1}(Ω)` function has gradient zero a.e. on its zero
set. -/
theorem DR1_grad_eq_zero {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    {Df : (Fin n → ℝ) → (Fin n → ℝ)} (hf : MemSobolev Ω 1 le_rfl f Df) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), f x = 0 → Df x = 0 := by
  set F₁ : ℝ → ℝ := fun t => max t 0 with hF₁
  set F₂ : ℝ → ℝ := fun t => min t 0 with hF₂
  have hL₁ : LipschitzWith 1 F₁ := LipschitzWith.of_dist_le_mul fun a b => by
    simpa [F₁, Real.dist_eq] using abs_max_sub_max_le_abs a b 0
  have hL₂ : LipschitzWith 1 F₂ := LipschitzWith.of_dist_le_mul fun a b => by
    simpa [F₂, Real.dist_eq] using abs_min_sub_min_le_max a 0 b 0
  have hm₁ : MemLp (F₁ ∘ f) (ENNReal.ofReal 1) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hf.1.of_le (hL₁.continuous.comp_aestronglyMeasurable hf.1.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        simp only [Function.comp_apply, Real.norm_eq_abs, F₁]
        rcases le_total (f x) 0 with h | h
        · rw [max_eq_right h, abs_zero]
          exact abs_nonneg _
        · rw [max_eq_left h])
  have hm₂ : MemLp (F₂ ∘ f) (ENNReal.ofReal 1) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hf.1.of_le (hL₂.continuous.comp_aestronglyMeasurable hf.1.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        simp only [Function.comp_apply, Real.norm_eq_abs, F₂]
        rcases le_total (f x) 0 with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, abs_zero]
          exact abs_nonneg _)
  have h₁ := lipschitz_comp_jet le_rfl hf hL₁ hm₁
  have h₂ := lipschitz_comp_jet le_rfl hf hL₂ hm₂
  have hsum := DR1_hasWeakGradient_add h₁.2.2 h₂.2.2
  have hfun : (fun x => (F₁ ∘ f) x + (F₂ ∘ f) x) = f := by
    funext x
    simp only [Function.comp_apply, F₁, F₂]
    have := max_add_min (f x) 0
    linarith
  rw [hfun] at hsum
  have hone : ENNReal.ofReal 1 = 1 := ENNReal.ofReal_one
  have hDi : Integrable Df (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_one_iff_integrable.1 (hone ▸ hf.2.1)
  have hSi : Integrable (fun x => deriv F₁ (f x) • Df x + deriv F₂ (f x) • Df x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (memLp_one_iff_integrable.1 (hone ▸ h₁.2.1)).add
      (memLp_one_iff_integrable.1 (hone ▸ h₂.2.1))
  filter_upwards [DR1_weakGradient_ae_eq hf.2.2 hsum hDi hSi] with x hx h0
  rw [hx, h0]
  have e₁ : deriv F₁ 0 = 0 := deriv_posPart_zero
  have e₂ : deriv F₂ 0 = 0 := deriv_negPart_zero
  rw [e₁, e₂]
  simp

end PLaplace.DMOP

end DR1Analysis

section DR1Levels

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PLaplace.DMOP

variable {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]

/-- The clamp of a real value at height `m` is its truncation. -/
theorem DR1_clamp_coe (m : ℝ) (hm : 0 < m) (t : ℝ) :
    (max ((-m : ℝ) : EReal) (min (m : EReal) (t : EReal))).toReal = trunc m hm t := by
  unfold trunc
  rcases le_total t m with h1 | h1
  · rw [min_eq_right (EReal.coe_le_coe_iff.2 h1), min_eq_left h1]
    rcases le_total (-m) t with h2 | h2
    · rw [max_eq_right (EReal.coe_le_coe_iff.2 h2), max_eq_right h2, EReal.toReal_coe]
    · rw [max_eq_left (EReal.coe_le_coe_iff.2 h2), max_eq_left h2, EReal.toReal_coe]
  · rw [min_eq_left (EReal.coe_le_coe_iff.2 h1), min_eq_right h1,
      max_eq_right (EReal.coe_le_coe_iff.2 (by linarith : -m ≤ m)),
      max_eq_right (by linarith : -m ≤ m), EReal.toReal_coe]

/-- The clamp at `+∞` is the height. -/
theorem DR1_clamp_top (m : ℝ) (hm : 0 < m) :
    (max ((-m : ℝ) : EReal) (min (m : EReal) ⊤)).toReal = m := by
  rw [min_eq_left le_top, max_eq_right (EReal.coe_le_coe_iff.2 (by linarith : -m ≤ m)),
    EReal.toReal_coe]

/-- The clamp of the height itself. -/
theorem DR1_clamp_self (m : ℝ) (hm : 0 < m) :
    (max ((-m : ℝ) : EReal) (min (m : EReal) (m : EReal))).toReal = m := by
  rw [DR1_clamp_coe m hm, trunc, min_self, max_eq_right (by linarith)]

/-- The clamp of minus the height. -/
theorem DR1_clamp_neg_self (m : ℝ) (hm : 0 < m) :
    (max ((-m : ℝ) : EReal) (min (m : EReal) ((-m : ℝ) : EReal))).toReal = -m := by
  rw [DR1_clamp_coe m hm, trunc, min_eq_left (by linarith), max_self]

/-- The cutoff `t ↦ max 0 (min 1 ((t - k) / (k' - k)))` vanishes for `t ≤ k`. -/
theorem DR1_cut_ne_zero {k k' t : ℝ} (hkk : k < k')
    (h : max 0 (min 1 ((t - k) / (k' - k))) ≠ 0) : k < t := by
  by_contra ht
  have h1 : (t - k) / (k' - k) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 ht]) (by linarith)
  exact h (max_eq_left ((min_le_right _ _).trans h1))

/-- The cutoff equals one at `k'`. -/
theorem DR1_cut_one {k k' : ℝ} (hkk : k < k') :
    max 0 (min 1 ((k' - k) / (k' - k))) = (1 : ℝ) := by
  rw [div_self (by linarith : k' - k ≠ 0), min_self, max_eq_right zero_le_one]

/-- A truncation above a positive level below the height forces the value above the level. -/
theorem DR1_trunc_gt {k m t : ℝ} (hm : 0 < m) (hk : 0 < k) (h : k < trunc m hm t) : k < t := by
  unfold trunc at h
  rcases lt_max_iff.1 h with h1 | h1
  · linarith
  · exact (lt_min_iff.1 h1).1

/-- A truncation below minus a positive level forces the value below minus the level. -/
theorem DR1_trunc_lt {k m t : ℝ} (hm : 0 < m) (hk : 0 < k) (h : trunc m hm t < -k) : t < -k := by
  unfold trunc at h
  rcases min_lt_iff.1 (max_lt_iff.1 h).2 with h1 | h1
  · exact h1
  · linarith

/-- The clamp is bounded by the height. -/
theorem DR1_abs_clamp_le (m : ℝ) (hm : 0 < m) (e : EReal) :
    |(max ((-m : ℝ) : EReal) (min (m : EReal) e)).toReal| ≤ m := by
  induction e using EReal.rec with
  | bot => rw [ereal_clamp_bot_toReal, abs_neg, abs_of_pos hm]
  | top => rw [DR1_clamp_top m hm, abs_of_pos hm]
  | coe t =>
    rw [DR1_clamp_coe m hm, trunc]
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- The truncation `T_m U` of a compatible representative is quasi continuous on `Ω`. -/
theorem DR1_tau_qc {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} (hp : 1 < p) {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hT : TruncationRep hn Ω hΩ p hp u G U) (m : ℝ) (hm : 0 < m) :
    IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ))
      (fun x => (max ((-m : ℝ) : EReal) (min (m : EReal) (U x))).toReal) := by
  obtain ⟨v, hv, -, -, hqe⟩ := hT.2.2.2.2 m hm
  obtain ⟨vt, hvtq, hvta⟩ := DR1_exists_qc (by omega) hp Ω ⟨v, hv⟩
  exact DR1_qc_congr hp hvtq (hqe vt hvtq hvta)

/-- `T_m U = T_m u` a.e. on `Ω`. -/
theorem DR1_tau_ae {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} {hp : 1 < p} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hT : TruncationRep hn Ω hΩ p hp u G U) (m : ℝ) (hm : 0 < m) :
    (fun x => (max ((-m : ℝ) : EReal) (min (m : EReal) (U x))).toReal)
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc m hm (u x) := by
  filter_upwards [hT.2.2.2.1] with x hx
  rw [hx, DR1_clamp_coe m hm]

/-- Tail agreement upgraded from a.e. to q.e.: if `wt` is quasi continuous, `wq` continuous on
`Ω`, `τ` quasi continuous with `τ = g` a.e., and `wt = wq` a.e. where `ψ ∘ g ≠ 0`, then
`wt = wq` q.e. where `ψ ∘ τ = 1`. -/
theorem DR1_qe_eq_on (hp : 1 < p) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {τ g wt wq : (Fin n → ℝ) → ℝ} {ψ : ℝ → ℝ}
    (hτ : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) τ)
    (hτg : τ =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] g) (hψ : Continuous ψ)
    (hwt : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt)
    (hwq : ContinuousOn wq (Ω : Set (Fin n → ℝ)))
    (hae : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ψ (g x) ≠ 0 → wt x = wq x) :
    QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => ψ (τ x) = 1 → wt x = wq x) := by
  have hd : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) (fun x => wt x - wq x) :=
    DR1_qc_comp₂ hp (F := fun a b => a - b) continuous_sub hwt (DR1_qc_of_continuousOn hp hwq)
  have hc : Continuous (Function.uncurry fun a b : ℝ => ψ a * b) :=
    (hψ.comp continuous_fst).mul continuous_snd
  have hh : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ))
      (fun x => ψ (τ x) * (wt x - wq x)) :=
    DR1_qc_comp₂ hp (F := fun a b => ψ a * b) hc hτ hd
  have h0 : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) (fun _ => (0 : ℝ)) :=
    DR1_qc_of_continuousOn hp continuousOn_const
  have hae0 : (fun x => ψ (τ x) * (wt x - wq x))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun _ => (0 : ℝ) := by
    filter_upwards [hτg, hae] with x h1 h2
    rw [h1]
    by_cases hψ0 : ψ (g x) = 0
    · rw [hψ0, zero_mul]
    · rw [h2 hψ0, sub_self, mul_zero]
  have hq := PLaplace.Capacity.qe_eq_of_ae_eq hp Ω hh h0 hae0
  refine isPolar_of_subset hq ?_
  rintro x ⟨hxΩ, hx⟩
  refine ⟨hxΩ, fun h => hx fun h1 => ?_⟩
  have h' : ψ (τ x) * (wt x - wq x) = 0 := h
  rw [h1, one_mul] at h'
  exact sub_eq_zero.1 h'

/-- A quasi continuous version of an a.e. bounded function is bounded quasi everywhere. -/
theorem DR1_qe_bound (hp : 1 < p) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {wt g : (Fin n → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hwt : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt)
    (hwg : wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] g)
    (hg : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), |g x| ≤ M) :
    QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => |wt x| ≤ M) := by
  set c : ℝ → ℝ := fun t => max (-M) (min t M) with hcdef
  have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcM : ∀ t, |c t| ≤ M := fun t =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcq : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) (fun x => c (wt x)) :=
    DR1_qc_comp hcc hwt
  have hae : wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => c (wt x) := by
    filter_upwards [hwg, hg] with x h1 h2
    rw [h1]
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    simp only [c]
    rw [min_eq_left h4, max_eq_right h3]
  refine isPolar_of_subset (PLaplace.Capacity.qe_eq_of_ae_eq hp Ω hwt hcq hae) ?_
  rintro x ⟨hxΩ, hx⟩
  refine ⟨hxΩ, fun h => hx ?_⟩
  have h' : wt x = c (wt x) := h
  change |wt x| ≤ M
  rw [h']
  exact hcM _

/-- A function continuous on the open `Ω` and essentially bounded on `Ω` is bounded on `Ω`. -/
theorem DR1_bound_of_continuousOn {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f (Ω : Set (Fin n → ℝ)))
    (hb : MemLp f ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ (Ω : Set (Fin n → ℝ)), |f x| ≤ C := by
  set C := lpNorm f ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))
  refine ⟨C, lpNorm_nonneg, fun x hx => ?_⟩
  by_contra hlt'
  have hlt : C < |f x| := not_le.1 hlt'
  have hA : IsOpen ((Ω : Set (Fin n → ℝ)) ∩ f ⁻¹' {y | C < |y|}) :=
    hf.isOpen_inter_preimage Ω.isOpen (isOpen_lt continuous_const continuous_abs)
  have hpos := hA.measure_pos volume ⟨x, hx, hlt⟩
  have hae := ae_le_lpNorm_exponent_top hb
  rw [ae_iff, Measure.restrict_apply' Ω.isOpen.measurableSet] at hae
  refine (ne_of_gt hpos) (measure_mono_null (fun y hy => ?_) hae)
  refine ⟨?_, hy.1⟩
  change ¬ ‖f y‖ ≤ C
  rw [Real.norm_eq_abs]
  exact not_le.2 hy.2

/-- A quasi-everywhere statement on `Ω` holds a.e. for a measure on `Ω` charging no polar
Borel set. -/
theorem DR1_ae_of_qe (hp : 1 < p) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {m : Measure ↥(Problem.dirichlet.carrier Ω)}
    (hm : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → m E = 0)
    {P : (Fin n → ℝ) → Prop} (hq : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) P) :
    ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω)) ∂m, P x :=
  PLaplace.Capacity.ae_of_qe_of_diffuse hp _ Ω.isOpen.measurableSet hm
    (P₀ := fun x => P (x : Fin n → ℝ))
    (isPolar_of_subset hq (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.2, hx⟩))

/-- The restriction to `Ω` of a quasi continuous representative of a zero extension. -/
theorem DR1_rep_restrict {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (w : zeroTraceSubspace Ω p)
    {wExt : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p}
    (hwExt : wExt.value =ᵐ[volume]
      (Ω : Set (Fin n → ℝ)).indicator ⇑(w : SobolevSpace Ω p).value)
    {f : (Fin n → ℝ) → ℝ} (hf : IsQuasiContinuousRep p wExt f) :
    IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) f ∧
      f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (w : SobolevSpace Ω p).value := by
  refine ⟨DR1_qc_mono hf.1 (Set.subset_univ _), ?_⟩
  have h1 : f =ᵐ[volume] (Ω : Set (Fin n → ℝ)).indicator ⇑(w : SobolevSpace Ω p).value :=
    hf.2.trans hwExt
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  rw [hx, Set.indicator_of_mem hxΩ]

omit [Fact (1 ≤ p)] in
/-- The value of a scalar multiple. -/
theorem DR1_value_smul {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (c : ℝ) (v : SobolevSpace Ω p) :
    (c • v).value = c • v.value := rfl

omit [Fact (1 ≤ p)] in
/-- The gradient of a scalar multiple. -/
theorem DR1_grad_smul {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (c : ℝ) (v : SobolevSpace Ω p) :
    (c • v).grad = c • v.grad := rfl

/-- Energy estimate from the level identity at height `k` tested with `T_k u`. -/
theorem DR1_energy {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ}
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    {βp βm : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hLL : LevelLaws hn Ω hΩ p hp a μd μp μm u G U βp βm)
    (hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z)
    (hdiff : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → μd.variation E = 0)
    [IsFiniteMeasure μd.variation]
    {k : ℝ} (hk : 0 < k) {v : SobolevSpace Ω p} (hv : v ∈ zeroTraceSubspace Ω p)
    (hval : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)))
    (hgrad : (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < k}.indicator G)
    (hqe : ∀ vt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) vt →
      vt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value →
      QuasiEverywhereOn p (Ω : Set (Fin n → ℝ))
        (fun x => vt x = (max ((-k : ℝ) : EReal) (min (k : EReal) (U x))).toReal)) :
    ν * ‖v.grad‖ ^ p ≤ k * (μd.variation.real Set.univ +
      (βp k : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ +
      (βm k : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ) := by
  have hn0 : 0 < n := by omega
  have hp0 : 0 < p := by linarith
  obtain ⟨vt, hvtq, hvta⟩ := DR1_exists_qc hn0 hp Ω ⟨v, hv⟩
  have hvq := hqe vt hvtq hvta
  have hbq : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => |vt x| ≤ k) := by
    refine isPolar_of_subset hvq ?_
    rintro x ⟨hx, h⟩
    refine ⟨hx, fun h' => h ?_⟩
    have h'' : vt x = (max ((-k : ℝ) : EReal) (min (k : EReal) (U x))).toReal := h'
    change |vt x| ≤ k
    rw [h'']
    exact DR1_abs_clamp_le k hk _
  have hβ := (hLL.2.1 k hk).1
  have hbd : ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω)) ∂μd.variation, |vt x| ≤ k :=
    DR1_ae_of_qe hp hdiff hbq
  have hbp : ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω))
      ∂(βp k : Measure ↥(Problem.dirichlet.carrier Ω)), |vt x| ≤ k :=
    DR1_ae_of_qe hp (fun E hE hE' => (hβ E hE hE').1) hbq
  have hbm : ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω))
      ∂(βm k : Measure ↥(Problem.dirichlet.carrier Ω)), |vt x| ≤ k :=
    DR1_ae_of_qe hp (fun E hE hE' => (hβ E hE hE').2) hbq
  have hvb : MemLp v.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _) k (hval.mono fun x hx => ?_)
    rw [hx, Real.norm_eq_abs]
    unfold trunc
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  obtain ⟨h1, h2, h3, h4, hEq⟩ := hLL.2.2.2.2 k hk v hv hvb vt hvtq hvta
  -- the flux term dominates the energy
  have hI : Integrable (fun x => ‖v.grad x‖ ^ p) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have := (Lp.memLp v.grad).integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at this
  have hlow : ν * ∫ x in (Ω : Set (Fin n → ℝ)), ‖v.grad x‖ ^ p ≤
      ∫ x in (Ω : Set (Fin n → ℝ)), {x | |u x| < k}.indicator
        (fun x => dot (a x (G x)) (WithLp.ofLp (v.grad x))) x := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hI.const_mul ν) h1 ?_
    filter_upwards [hgrad, hcoer] with x hg hc
    by_cases hx : |u x| < k
    · have hx' : x ∈ {x | |u x| < k} := hx
      rw [Set.indicator_of_mem hx']
      rw [Set.indicator_of_mem hx'] at hg
      have hn : ‖v.grad x‖ = len (G x) := by
        rw [PLaplace.len_eq_euclideanNorm, ← hg]
      rw [hn, hg]
      exact hc (G x)
    · have hx' : x ∉ {x | |u x| < k} := hx
      rw [Set.indicator_of_notMem hx']
      rw [Set.indicator_of_notMem hx'] at hg
      have hn : ‖v.grad x‖ = 0 := by
        rw [norm_eq_zero]
        exact (WithLp.ofLp_eq_zero _).1 hg
      rw [hn, Real.zero_rpow hp0.ne', mul_zero]
  -- the right-hand side is at most `k` times the masses
  set S := {x : ↥(Problem.dirichlet.carrier Ω) | ((-k : ℝ) : EReal) < U (x : Fin n → ℝ) ∧
    U (x : Fin n → ℝ) < (k : EReal)}
  have hD : ∫ᵛ x, vt (x : Fin n → ℝ) ∂<•(μd.restrict S) ≤ k * μd.variation.real Set.univ := by
    have hle : (μd.restrict S).variation ≤ μd.variation :=
      VectorMeasure.variation_restrict_le.trans Measure.restrict_le_self
    have hb' : ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω)) ∂(μd.restrict S).variation,
        ‖vt x‖ ≤ k :=
      (ae_mono hle) (hbd.mono fun x hx => by rwa [Real.norm_eq_abs])
    have hnorm := VectorMeasure.norm_integral_le_of_norm_le_const
      (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip) hb'
    have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ ≤ 1 := by
      rw [ContinuousLinearMap.opNorm_flip]
      exact ContinuousLinearMap.opNorm_lsmul_le
    have hV : (μd.restrict S).variation.real Set.univ ≤ μd.variation.real Set.univ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.1 hle _)
    have hV0 : 0 ≤ (μd.restrict S).variation.real Set.univ := measureReal_nonneg
    calc ∫ᵛ x, vt (x : Fin n → ℝ) ∂<•(μd.restrict S)
        ≤ ‖∫ᵛ x, vt (x : Fin n → ℝ) ∂<•(μd.restrict S)‖ := Real.le_norm_self _
      _ ≤ k * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ *
          (μd.restrict S).variation.real Set.univ := hnorm
      _ ≤ k * 1 * μd.variation.real Set.univ := by gcongr
      _ = k * μd.variation.real Set.univ := by ring
  have hP : ∫ x, vt (x : Fin n → ℝ) ∂(βp k : Measure ↥(Problem.dirichlet.carrier Ω)) ≤
      k * (βp k : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ := by
    calc ∫ x, vt (x : Fin n → ℝ) ∂(βp k : Measure ↥(Problem.dirichlet.carrier Ω))
        ≤ ∫ _x, k ∂(βp k : Measure ↥(Problem.dirichlet.carrier Ω)) :=
          integral_mono_ae h3 (integrable_const k) (hbp.mono fun x hx => (abs_le.1 hx).2)
      _ = k * (βp k : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  have hM : -∫ x, vt (x : Fin n → ℝ) ∂(βm k : Measure ↥(Problem.dirichlet.carrier Ω)) ≤
      k * (βm k : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ := by
    rw [← integral_neg]
    calc ∫ x, -vt (x : Fin n → ℝ) ∂(βm k : Measure ↥(Problem.dirichlet.carrier Ω))
        ≤ ∫ _x, k ∂(βm k : Measure ↥(Problem.dirichlet.carrier Ω)) :=
          integral_mono_ae h4.neg (integrable_const k)
            (hbm.mono fun x hx => by linarith [(abs_le.1 hx).1])
      _ = k * (βm k : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  rw [DR1_norm_rpow_eq hp0 v.grad]
  have hEq' := hEq
  linarith [hlow, hD, hP, hM, hEq']

/-- A set on which a multiple of the clamp of `U` equals one has condenser capacity at most the
gradient energy of the same multiple of the truncation. -/
theorem DR1_condenser_le (hn0 : 0 < n) {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (hp : 1 < p)
    {U : (Fin n → ℝ) → EReal} {k : ℝ} {v : SobolevSpace Ω p} (hv : v ∈ zeroTraceSubspace Ω p)
    (hqe : ∀ vt : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) vt →
      vt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value →
      QuasiEverywhereOn p (Ω : Set (Fin n → ℝ))
        (fun x => vt x = (max ((-k : ℝ) : EReal) (min (k : EReal) (U x))).toReal))
    {c : ℝ} (hc : c ≠ 0) {E : Set (Fin n → ℝ)} (hEΩ : E ⊆ (Ω : Set (Fin n → ℝ)))
    (hE : ∀ x ∈ E, c * (max ((-k : ℝ) : EReal) (min (k : EReal) (U x))).toReal = 1) :
    PLaplace.Capacity.condenser Ω p E ≤ ENNReal.ofReal ((|c| * ‖v.grad‖) ^ p) := by
  set w : zeroTraceSubspace Ω p := c • ⟨v, hv⟩ with hwdef
  obtain ⟨wExt, hwExt, f, hf⟩ := DR1_exists_rep hn0 hp Ω w
  obtain ⟨hfq, hfa⟩ := DR1_rep_restrict w hwExt hf
  have hwv : (w : SobolevSpace Ω p) = c • v := rfl
  have hvq : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) (fun x => c⁻¹ * f x) :=
    DR1_qc_comp (continuous_const.mul continuous_id) hfq
  have hva : (fun x => c⁻¹ * f x) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v.value := by
    filter_upwards [hfa, Lp.coeFn_smul c v.value] with x h1 h2
    rw [h1, hwv, DR1_value_smul, h2, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hc, one_mul]
  have hq := hqe _ hvq hva
  have h1 : QuasiEverywhereOn p E (fun x => 1 ≤ f x) := by
    refine isPolar_of_subset hq ?_
    rintro x ⟨hxE, hx⟩
    refine ⟨hEΩ hxE, fun h => hx ?_⟩
    have h' : c⁻¹ * f x = (max ((-k : ℝ) : EReal) (min (k : EReal) (U x))).toReal := h
    have h'' := hE x hxE
    rw [← h', ← mul_assoc, mul_inv_cancel₀ hc, one_mul] at h''
    exact h''.ge
  have hle := PLaplace.Capacity.condenser_le_of_qe_one hn0 hp Ω hΩ hEΩ w wExt hwExt hf h1
  rw [hwv, DR1_grad_smul, norm_smul, Real.norm_eq_abs] at hle
  exact hle

/-- Polarity of the infinity sets of `U` (route step 1): the energy estimate makes the condenser
capacity of `{U = ±∞}` at most `C k^{1-p}` for large `k`. -/
theorem DR1_isPolar_infinite {hn : 2 ≤ n} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))} (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ} (hν : 0 < ν)
    {μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    {βp βm : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω)}
    (hT : TruncationRep hn Ω hΩ p hp u G U)
    (hLL : LevelLaws hn Ω hΩ p hp a μd μp μm u G U βp βm)
    (hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z)
    (hdiff : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → μd.variation E = 0)
    {s : EReal} (hs : s = ⊤ ∨ s = ⊥) :
    IsPolar p {x | x ∈ (Ω : Set (Fin n → ℝ)) ∧ U x = s} := by
  have hn0 : 0 < n := by omega
  have : IsFiniteMeasure μd.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  set E :={x | x ∈ (Ω : Set (Fin n → ℝ)) ∧ U x = s} with hEdef
  have hEΩ : E ⊆ (Ω : Set (Fin n → ℝ)) := fun x hx => hx.1
  have hmass : ∀ (β : ℝ → FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
      (m : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)), Tendsto β atTop (𝓝 m) →
      ∀ᶠ k in atTop, (β k : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ ≤
        (m : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ + 1 := by
    intro β m hβ
    have h := (tendsto_iff_forall_integral_tendsto Ω β m).1 hβ
      (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul,
      mul_one] at h
    exact h.eventually (ge_mem_nhds (lt_add_one _))
  set C := μd.variation.real Set.univ +
    ((μp : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ + 1) +
    ((μm : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ + 1) with hCdef
  refine (PLaplace.Capacity.condenser_eq_zero_iff hn0 hp Ω hΩ hEΩ).1 ?_
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  have ht : Tendsto (fun k : ℝ => k ^ (-(p - 1)) * (C / ν)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)).mul_const (C / ν)
  obtain ⟨k, hk0, hkp, hkm, hkε⟩ := ((eventually_gt_atTop 0).and
    ((hmass βp μp hLL.2.2.1).and ((hmass βm μm hLL.2.2.2.1).and
      (ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε from hε)))))).exists
  obtain ⟨v, hv, hval, hgrad, hqe⟩ := hT.2.2.2.2 k hk0
  have hen := DR1_energy hp hLL hcoer hdiff hk0 hv hval hgrad hqe
  obtain ⟨c, hc, hcabs, hcE⟩ : ∃ c : ℝ, c ≠ 0 ∧ |c| = k⁻¹ ∧ ∀ x ∈ E,
      c * (max ((-k : ℝ) : EReal) (min (k : EReal) (U x))).toReal = 1 := by
    rcases hs with rfl | rfl
    · exact ⟨k⁻¹, inv_ne_zero hk0.ne', abs_of_pos (inv_pos.2 hk0), fun x hx => by
        rw [hx.2, DR1_clamp_top k hk0, inv_mul_cancel₀ hk0.ne']⟩
    · exact ⟨-k⁻¹, neg_ne_zero.2 (inv_ne_zero hk0.ne'), by
        rw [abs_neg, abs_of_pos (inv_pos.2 hk0)], fun x hx => by
        rw [hx.2, ereal_clamp_bot_toReal, neg_mul_neg, inv_mul_cancel₀ hk0.ne']⟩
  refine (DR1_condenser_le hn0 hΩ hp hv hqe hc hEΩ hcE).trans ?_
  rw [hcabs, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  set N := ‖v.grad‖ with hNdef
  have hkC : k * (μd.variation.real Set.univ +
      (βp k : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ +
      (βm k : Measure ↥(Problem.dirichlet.carrier Ω)).real Set.univ) ≤ k * C :=
    mul_le_mul_of_nonneg_left (by linarith) hk0.le
  have hN : N ^ p ≤ k * C / ν := by
    rw [le_div_iff₀ hν]
    linarith
  have e1 : (k⁻¹ * N) ^ p = (k⁻¹) ^ p * N ^ p :=
    Real.mul_rpow (inv_nonneg.2 hk0.le) (norm_nonneg _)
  have e2 : (k⁻¹) ^ p * k = k ^ (-(p - 1)) := by
    rw [Real.inv_rpow hk0.le, ← Real.rpow_neg hk0.le, ← Real.rpow_add_one hk0.ne']
    congr 1
    ring
  have hkp0 : 0 ≤ (k⁻¹) ^ p := Real.rpow_nonneg (inv_nonneg.2 hk0.le) _
  calc (k⁻¹ * N) ^ p = (k⁻¹) ^ p * N ^ p := e1
    _ ≤ (k⁻¹) ^ p * (k * C / ν) := mul_le_mul_of_nonneg_left hN hkp0
    _ = ((k⁻¹) ^ p * k) * (C / ν) := by ring
    _ = k ^ (-(p - 1)) * (C / ν) := by rw [e2]
    _ ≤ ε := hkε.le

/-- Where a Sobolev function agrees a.e. with a `W^{1,r}(Ω)` function, so do the gradients. -/
theorem DR1_grad_eq_on {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {r : ℝ} (hr1 : 1 ≤ r)
    (w : SobolevSpace Ω p) {wq : (Fin n → ℝ) → ℝ} {Gq : (Fin n → ℝ) → (Fin n → ℝ)}
    (hGq : MemSobolev Ω r hr1 wq Gq) {A : (Fin n → ℝ) → Prop}
    (hA : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), A x → w.value x = wq x) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), A x → WithLp.ofLp (w.grad x) = Gq x := by
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have h1p : ENNReal.ofReal 1 ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hp1
  have h1r : ENNReal.ofReal 1 ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hr1
  have hgw : MemLp (fun x => WithLp.ofLp (w.grad x)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' (Lp.memLp w.grad)
  have hS : MemSobolev Ω 1 le_rfl (fun x => w.value x - wq x)
      (fun x => WithLp.ofLp (w.grad x) - Gq x) :=
    ⟨((Lp.memLp w.value).mono_exponent h1p).sub (hGq.1.mono_exponent h1r),
      (hgw.mono_exponent h1p).sub (hGq.2.1.mono_exponent h1r),
      DR1_hasWeakGradient_sub w.2 hGq.2.2⟩
  filter_upwards [DR1_grad_eq_zero hS, hA] with x h0 hx hAx
  exact sub_eq_zero.1 (h0 (sub_eq_zero.2 (hx hAx)))

omit [Fact (1 ≤ p)] in
/-- Integrability of the flux `a(x, G) · Dw` on `Ω`: on `{|u| < k + 1}` the field `G` is the
gradient of a truncation, and on the tails `Dw` is the gradient of a `W^{1,r}` partner. -/
theorem DR1_integrable_flux {Ω : TopologicalSpace.Opens (Fin n → ℝ)} (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {Λ : ℝ} (hΛ : 0 < Λ)
    {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {k r : ℝ} (hr : 1 < r)
    (hGq : MemLp (fun x => len (G x) ^ (p - 1)) (ENNReal.ofReal (r / (r - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (v w : SobolevSpace Ω p)
    (hgv : (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < k + 1}.indicator G)
    {Gp Gm : (Fin n → ℝ) → (Fin n → ℝ)}
    (hGp : MemLp (fun x => len (Gp x)) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hGm : MemLp (fun x => len (Gm x)) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hDp : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), k < u x →
      WithLp.ofLp (w.grad x) = Gp x)
    (hDm : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), u x < -k →
      WithLp.ofLp (w.grad x) = Gm x)
    (hmeas : AEStronglyMeasurable (fun x => dot (a x (G x)) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    Integrable (fun x => dot (a x (G x)) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have hp0 : 0 < p - 1 := by linarith
  have hpc : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have hrc : r.HolderConjugate (r / (r - 1)) := Real.HolderConjugate.conjExponent hr
  have hw : MemLp (fun x => ‖w.grad x‖) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := (Lp.memLp w.grad).norm
  have hv : MemLp (fun x => ‖v.grad x‖ ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have := (Lp.memLp v.grad).norm_rpow_div (ENNReal.ofReal (p - 1))
    rwa [ENNReal.toReal_ofReal hp0.le, ← ENNReal.ofReal_div_of_pos hp0] at this
  have i1 : Integrable (fun x => k₀ x * ‖w.grad x‖) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have := hpc.symm.ennrealOfReal
    exact hk₀.integrable_mul hw
  have i2 : Integrable (fun x => ‖v.grad x‖ ^ (p - 1) * ‖w.grad x‖)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have := hpc.symm.ennrealOfReal
    exact hv.integrable_mul hw
  have i3 : Integrable (fun x => len (G x) ^ (p - 1) * len (Gp x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have := hrc.symm.ennrealOfReal
    exact hGq.integrable_mul hGp
  have i4 : Integrable (fun x => len (G x) ^ (p - 1) * len (Gm x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have := hrc.symm.ennrealOfReal
    exact hGq.integrable_mul hGm
  refine ((i1.const_mul Λ).add (((i2.add i3).add i4).const_mul Λ)).mono' hmeas ?_
  filter_upwards [hb, hgv, hDp, hDm] with x hbx hgx hpx hmx
  have hlen0 : ∀ z : Fin n → ℝ, 0 ≤ len z := fun z => Real.sqrt_nonneg _
  have hL : len (WithLp.ofLp (w.grad x)) = ‖w.grad x‖ := by
    rw [PLaplace.len_eq_euclideanNorm]
  set L := ‖w.grad x‖ with hLdef
  set g := len (G x) ^ (p - 1) with hgdef
  have hg0 : 0 ≤ g := Real.rpow_nonneg (hlen0 _) _
  have hL0 : 0 ≤ L := norm_nonneg _
  have t2 : 0 ≤ ‖v.grad x‖ ^ (p - 1) * L := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hL0
  have t3 : 0 ≤ g * len (Gp x) := mul_nonneg hg0 (hlen0 _)
  have t4 : 0 ≤ g * len (Gm x) := mul_nonneg hg0 (hlen0 _)
  have key : g * L ≤ ‖v.grad x‖ ^ (p - 1) * L + g * len (Gp x) + g * len (Gm x) := by
    by_cases h1 : |u x| < k + 1
    · have h1' : x ∈ {x | |u x| < k + 1} := h1
      rw [Set.indicator_of_mem h1'] at hgx
      have hvn : ‖v.grad x‖ = len (G x) := by
        rw [PLaplace.len_eq_euclideanNorm, ← hgx]
      rw [hvn]
      linarith
    · rcases lt_or_ge k (u x) with h2 | h2
      · have hLp : L = len (Gp x) := by rw [← hL, hpx h2]
        rw [← hLp]
        linarith
      · have h3 : u x < -k := by
          rcases abs_lt.not.1 h1 |> not_and_or.1 with h4 | h4 <;> push Not at h4 <;> linarith
        have hLm : L = len (Gm x) := by rw [← hL, hmx h3]
        rw [← hLm]
        linarith
  have hdot := DR1_abs_dot_le (a x (G x)) (WithLp.ofLp (w.grad x))
  rw [hL] at hdot
  have ha := hbx.2 (G x)
  have hk0 := hbx.1
  rw [Real.norm_eq_abs]
  calc |dot (a x (G x)) (WithLp.ofLp (w.grad x))| ≤ len (a x (G x)) * L := hdot
    _ ≤ Λ * (k₀ x + g) * L := mul_le_mul_of_nonneg_right ha hL0
    _ = Λ * (k₀ x * L) + Λ * (g * L) := by ring
    _ ≤ Λ * (k₀ x * L) + Λ * (‖v.grad x‖ ^ (p - 1) * L + g * len (Gp x) + g * len (Gm x)) := by
      gcongr
    _ = _ := rfl

end PLaplace.DMOP

end DR1Levels

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

/-- Under the DMOP field hypotheses, a solution in the level formulation (DMOP Definition 2.29:
compatible truncation representatives, the gradient moments and level identities at every height
with separately narrowly convergent diffuse level measures) for the capacitary decomposition of
`μ` is a solution in the tail formulation (Definition 2.13) with the same `u, G, U`, for every
admissible pair of tail partners. -/
theorem isTail_of_isLevel {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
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
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hL : IsLevel hn Ω hΩ p hp a μd μp μm u G U) :
    IsTail hn Ω hΩ p hp a μd μp μm u G U := by
  -- the Carathéodory property is not needed: measurability of the flux comes from the level laws
  have _ := ha
  obtain ⟨hT, hM, βp, βm, hLL⟩ := hL
  have hdiff : ∀ E : Set ↥(Problem.dirichlet.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → μd.variation E = 0 := fun E hE hE' => by
    rw [← SignedMeasure.totalVariation_eq_variation]
    exact hd.2.1 E hE hE'
  have hfinV : IsFiniteMeasure μd.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z :=
    hfield.mono fun x hx z => (hx.2.1 z).1
  -- step 1: `U` is finite quasi everywhere, hence `|μd|`-a.e.
  have hinf : ∀ s : EReal, s = ⊤ ∨ s = ⊥ →
      ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω)) ∂μd.variation, U x ≠ s := by
    intro s hs
    have hpol := DR1_isPolar_infinite hp hν hT hLL hcoer hdiff hs
    have hq : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun y => U y ≠ s) := by
      refine isPolar_of_subset hpol ?_
      rintro x ⟨hx, h⟩
      exact ⟨hx, not_not.1 h⟩
    exact DR1_ae_of_qe hp hdiff (P := fun y => U y ≠ s) hq
  have hfinU : ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω)) ∂μd.variation, U x ≠ ⊤ ∧ U x ≠ ⊥ := by
    filter_upwards [hinf ⊤ (Or.inl rfl), hinf ⊥ (Or.inr rfl)] with x h1 h2
    exact ⟨h1, h2⟩
  refine ⟨hT, hM, ?_⟩
  intro w hw hwb k r wp wm hk hr hGp' hGm' hwpb hwmb hwpc hwmc hwp hwm wt hwtq hwtw
  obtain ⟨Gp, hGp⟩ := hGp'
  obtain ⟨Gm, hGm⟩ := hGm'
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr1 : (1 : ℝ) < r := by linarith
  -- bounds
  obtain ⟨M, hM0, hMq⟩ : ∃ M : ℝ, 0 ≤ M ∧
      QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => |wt x| ≤ M) :=
    ⟨_, lpNorm_nonneg, DR1_qe_bound hp lpNorm_nonneg hwtq hwtw
      ((ae_le_lpNorm_exponent_top hwb).mono fun x hx => by rwa [Real.norm_eq_abs] at hx)⟩
  have hMd : ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω)) ∂μd.variation, |wt x| ≤ M :=
    DR1_ae_of_qe hp hdiff hMq
  obtain ⟨Cp, -, hCp⟩ := DR1_bound_of_continuousOn hwpc hwpb
  obtain ⟨Cm, -, hCm⟩ := DR1_bound_of_continuousOn hwmc hwmb
  let φp : BoundedContinuousFunction ↥(Problem.dirichlet.carrier Ω) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : ↥(Problem.dirichlet.carrier Ω) => wp x) hwpc.domRestrict Cp
      (fun x => by
        rw [Real.norm_eq_abs]
        exact hCp x x.2)
  let φm : BoundedContinuousFunction ↥(Problem.dirichlet.carrier Ω) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : ↥(Problem.dirichlet.carrier Ω) => wm x) hwmc.domRestrict Cm
      (fun x => by
        rw [Real.norm_eq_abs]
        exact hCm x x.2)
  -- the heights `k + 1 + j`
  set kj : ℕ → ℝ := fun j => k + 1 + j with hkjdef
  have hkjk : ∀ j, k < kj j := fun j => by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    simp only [kj]
    linarith
  have hkj0 : ∀ j, 0 < kj j := fun j => hk.trans (hkjk j)
  have hkjt : Tendsto kj atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hev : ∀ t : ℝ, ∀ᶠ j in atTop, t < kj j := fun t => hkjt.eventually (eventually_gt_atTop t)
  have hlev := fun j => hLL.2.2.2.2 (kj j) (hkj0 j) w hw hwb wt hwtq hwtw
  -- step 2: on the level measures the version agrees with the tail partners
  have hP : ∀ j, ∫ x, wt (x : Fin n → ℝ) ∂(βp (kj j) : Measure ↥(Problem.dirichlet.carrier Ω)) =
      ∫ x, wp (x : Fin n → ℝ) ∂(βp (kj j) : Measure ↥(Problem.dirichlet.carrier Ω)) := by
    intro j
    have hk' := hkjk j
    have hk'0 := hkj0 j
    set k' := kj j
    have hψ : Continuous fun t : ℝ => max 0 (min 1 ((t - k) / (k' - k))) :=
      continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))
    have hae : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        max 0 (min 1 ((trunc k' hk'0 (u x) - k) / (k' - k))) ≠ 0 → wt x = wp x := by
      filter_upwards [hwtw, hwp] with x h1 h2 h3
      rw [h1]
      exact h2 (DR1_trunc_gt hk'0 hk (DR1_cut_ne_zero hk' h3))
    have hq := DR1_qe_eq_on hp (DR1_tau_qc hp hT k' hk'0) (DR1_tau_ae hT k' hk'0) hψ hwtq hwpc hae
    have h1 := DR1_ae_of_qe hp (fun E hE hE' => ((hLL.2.1 k' hk'0).1 E hE hE').1) hq
    have h2 : ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω))
        ∂(βp k' : Measure ↥(Problem.dirichlet.carrier Ω)), U x = (k' : EReal) :=
      ae_iff.2 (hLL.2.1 k' hk'0).2.1
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with x hx hU
    apply hx
    rw [hU, DR1_clamp_self k' hk'0, DR1_cut_one hk']
  have hMm : ∀ j, ∫ x, wt (x : Fin n → ℝ) ∂(βm (kj j) : Measure ↥(Problem.dirichlet.carrier Ω)) =
      ∫ x, wm (x : Fin n → ℝ) ∂(βm (kj j) : Measure ↥(Problem.dirichlet.carrier Ω)) := by
    intro j
    have hk' := hkjk j
    have hk'0 := hkj0 j
    set k' := kj j
    have hψ : Continuous fun t : ℝ => max 0 (min 1 ((-t - k) / (k' - k))) :=
      continuous_const.max
        (continuous_const.min ((continuous_neg.sub continuous_const).div_const _))
    have hae : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        max 0 (min 1 ((-trunc k' hk'0 (u x) - k) / (k' - k))) ≠ 0 → wt x = wm x := by
      filter_upwards [hwtw, hwm] with x h1 h2 h3
      rw [h1]
      exact h2 (DR1_trunc_lt hk'0 hk (by linarith [DR1_cut_ne_zero hk' h3]))
    have hq := DR1_qe_eq_on hp (DR1_tau_qc hp hT k' hk'0) (DR1_tau_ae hT k' hk'0) hψ hwtq hwmc hae
    have h1 := DR1_ae_of_qe hp (fun E hE hE' => ((hLL.2.1 k' hk'0).1 E hE hE').2) hq
    have h2 : ∀ᵐ (x : ↥(Problem.dirichlet.carrier Ω))
        ∂(βm k' : Measure ↥(Problem.dirichlet.carrier Ω)), U x = ((-k' : ℝ) : EReal) :=
      ae_iff.2 (hLL.2.1 k' hk'0).2.2
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with x hx hU
    apply hx
    rw [hU, DR1_clamp_neg_self k' hk'0, neg_neg, DR1_cut_one hk']
  -- step 3a: the flux term
  have hind : ∀ x, Tendsto (fun j => {x | |u x| < kj j}.indicator
      (fun x => dot (a x (G x)) (WithLp.ofLp (w.grad x))) x) atTop
      (𝓝 (dot (a x (G x)) (WithLp.ofLp (w.grad x)))) := fun x =>
    tendsto_const_nhds.congr' ((hev |u x|).mono fun j hj =>
      (Set.indicator_of_mem (show x ∈ {x | |u x| < kj j} from hj) _).symm)
  have hmeas : AEStronglyMeasurable (fun x => dot (a x (G x)) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hlev j).1.aestronglyMeasurable)
      (ae_of_all _ hind)
  obtain ⟨v, -, -, hgrad, -⟩ := hT.2.2.2.2 (k + 1) (by linarith)
  have hDp := DR1_grad_eq_on hΩ _ w hGp hwp
  have hDm := DR1_grad_eq_on hΩ _ w hGm hwm
  have hq1 : 1 ≤ r / (r - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hq2 : r / (r - 1) < (n : ℝ) / ((n : ℝ) - 1) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hflux := DR1_integrable_flux hp hΛ hk₀
    (hfield.mono fun x hx => ⟨hx.1, fun z => (hx.2.1 z).2⟩) hr1 (hM _ hq1 hq2) v w hgrad
        (DR1_memLp_len hGp.2.1) (DR1_memLp_len hGm.2.1) hDp hDm hmeas
  have hL1 : Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), {x | |u x| < kj j}.indicator
      (fun x => dot (a x (G x)) (WithLp.ofLp (w.grad x))) x) atTop
      (𝓝 (∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (G x)) (WithLp.ofLp (w.grad x)))) :=
    tendsto_integral_of_dominated_convergence (fun x => ‖dot (a x (G x)) (WithLp.ofLp (w.grad x))‖)
      (fun j => (hlev j).1.aestronglyMeasurable) hflux.norm
      (fun j => ae_of_all _ fun x => norm_indicator_le_norm_self _ _) (ae_of_all _ hind)
  -- step 3b: the diffuse term
  set S : ℕ → Set ↥(Problem.dirichlet.carrier Ω) := fun j =>
    {x | ((-(kj j) : ℝ) : EReal) < U (x : Fin n → ℝ) ∧ U (x : Fin n → ℝ) < (kj j : EReal)}
    with hSdef
  have hSm : ∀ j, MeasurableSet (S j) := fun j => hLL.1 measurableSet_Ioo
  have hFm : ∀ j, AEStronglyMeasurable ((S j).indicator fun x => wt (x : Fin n → ℝ))
      μd.variation := fun j => by
    refine (aestronglyMeasurable_indicator_iff (hSm j)).2 ?_
    have h := (hlev j).2.1.aestronglyMeasurable
    rwa [VectorMeasure.variation_restrict (hSm j)] at h
  have hlimD : ∀ᵐ x ∂μd.variation, Tendsto (fun j => (S j).indicator
      (fun x => wt (x : Fin n → ℝ)) x) atTop (𝓝 (wt (x : Fin n → ℝ))) := by
    filter_upwards [hfinU] with x hx
    have ht : (((U x).toReal : ℝ) : EReal) = U x := EReal.coe_toReal hx.1 hx.2
    refine tendsto_const_nhds.congr' ((hev |(U x).toReal|).mono fun j hj => ?_)
    have hxS : x ∈ S j := by
      refine ⟨?_, ?_⟩
      · rw [← ht]
        exact EReal.coe_lt_coe_iff.2 (by linarith [neg_abs_le (U x).toReal])
      · rw [← ht]
        exact EReal.coe_lt_coe_iff.2 (by linarith [le_abs_self (U x).toReal])
    change wt (x : Fin n → ℝ) =
      (S j).indicator (fun y : ↥(Problem.dirichlet.carrier Ω) => wt (y : Fin n → ℝ)) x
    exact (Set.indicator_of_mem hxS
      (fun y : ↥(Problem.dirichlet.carrier Ω) => wt (y : Fin n → ℝ))).symm
  have hL2 : Tendsto (fun j => ∫ᵛ x, wt (x : Fin n → ℝ) ∂<•(μd.restrict (S j))) atTop
      (𝓝 (∫ᵛ x, wt (x : Fin n → ℝ) ∂<•μd)) := by
    have h := VectorMeasure.tendsto_integral_of_dominated_convergence
      (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip) (fun _ => M) hFm
      (integrable_const M) (fun j => hMd.mono fun x hx => (norm_indicator_le_norm_self _ _).trans
        (by rwa [Real.norm_eq_abs])) hlimD
    refine h.congr fun j => ?_
    exact VectorMeasure.integral_indicator (hSm j)
  have hmeasD : AEStronglyMeasurable (fun x : ↥(Problem.dirichlet.carrier Ω) => wt x)
      μd.variation := aestronglyMeasurable_of_tendsto_ae atTop hFm hlimD
  have hintD : μd.Integrable (fun x => wt (x : Fin n → ℝ)) :=
    (integrable_const M).mono' hmeasD (hMd.mono fun x hx => by rwa [Real.norm_eq_abs])
  -- step 3c: the concentrated terms, by narrow convergence
  have hL3 : Tendsto (fun j => ∫ x, wt (x : Fin n → ℝ)
      ∂(βp (kj j) : Measure ↥(Problem.dirichlet.carrier Ω))) atTop
      (𝓝 (∫ x, wp (x : Fin n → ℝ) ∂(μp : Measure ↥(Problem.dirichlet.carrier Ω)))) := by
    have h := ((tendsto_iff_forall_integral_tendsto Ω βp μp).1 hLL.2.2.1 φp).comp hkjt
    refine h.congr fun j => ?_
    rw [Function.comp_apply, hP j]
    rfl
  have hL4 : Tendsto (fun j => ∫ x, wt (x : Fin n → ℝ)
      ∂(βm (kj j) : Measure ↥(Problem.dirichlet.carrier Ω))) atTop
      (𝓝 (∫ x, wm (x : Fin n → ℝ) ∂(μm : Measure ↥(Problem.dirichlet.carrier Ω)))) := by
    have h := ((tendsto_iff_forall_integral_tendsto Ω βm μm).1 hLL.2.2.2.1 φm).comp hkjt
    refine h.congr fun j => ?_
    rw [Function.comp_apply, hMm j]
    rfl
  have hintp : Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wp x)
      (μp : Measure ↥(Problem.dirichlet.carrier Ω)) :=
    φp.integrable (μ := (μp : Measure ↥(Problem.dirichlet.carrier Ω)))
  have hintm : Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => wm x)
      (μm : Measure ↥(Problem.dirichlet.carrier Ω)) :=
    φm.integrable (μ := (μm : Measure ↥(Problem.dirichlet.carrier Ω)))
  -- pass to the limit in the level identities
  have hR := (hL2.add hL3).sub hL4
  have hEq := tendsto_nhds_unique (hL1.congr fun j => (hlev j).2.2.2.2) hR
  exact ⟨hflux, hintD, hintp, hintm, hEq⟩

end PLaplace.DMOP

end
