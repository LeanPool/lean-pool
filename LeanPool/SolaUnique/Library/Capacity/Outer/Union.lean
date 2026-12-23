/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Subsequence
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Liminf
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevLattice

/-!
# Countable subadditivity of the whole-space capacity

For `1 < p`, `capacity p (⋃ j, A j) ≤ ∑' j, capacity p (A j)` (`wholeCap_iUnion_le`).

* Maximum (`exists_sobolev_max`). `max u v = u + (v - u)₊`, and the chain rule
`lipschitz_comp_jet` with
  `F t = max t 0` (`exists_sobolev_lipschitz_comp`) puts it in the graph `W^{1,r}(Ω)`. Mathlib's
  totalized
  derivative of `F` is `1` on `(0, ∞)` and `0` elsewhere, also at the kink
  (`deriv_posPart`), so at a.e. point the gradient of the maximum is `Du` or `Dv`.
* Energies. `‖w‖ʳ = ∫ |w|ʳ + ∫ |Dw|ʳ` for the `r`-product norm (`sobolev_energy_eq`); hence a
pointwise
  choice of value and gradient between `u` and `v` has energy at most the sum
  (`sobolev_energy_le_of_ae_choice`), and partial maxima `m k` of a sequence `w j` satisfy `w j ≤
  m k` a.e.
  for `j ≤ k` and `‖m k‖ʳ ≤ ∑_{j ≤ k} ‖w j‖ʳ` (`Q2_partialMax`).
* Weak limits. The set of `w` with `w ≥ 1` a.e. on `G` is convex and norm closed
  (`Q2_convex_ge_one`, `Q2_isClosed_ge_one`, through an a.e. convergent subsequence), so by
  Hahn–Banach separation it contains the weak limit of any sequence eventually in it
  (`Q2_mem_of_weakLim`, `Q2_ge_one_of_weakLim`).
* Main proof. For finite `S = ∑' j, capacity p (A j)` and `ε > 0`, choose tolerances `δ j > 0`
  with `∑' j, δ j < ε` (`ENNReal.exists_pos_sum_of_countable`) and admissible `(w j, G j)` with
  `‖w j‖ᵖ ≤ capacity p (A j) + δ j`. The partial maxima `m k` have `‖m k‖ᵖ ≤ S + ε`, so a
  subsequence converges weakly (`reflexive_w1p`, `exists_weakly_convergent_subseq`) to some `x`;
  `x ≥ 1` a.e. on every `G j`, hence on the open set `⋃ j, G j ⊇ ⋃ j, A j`, and
  `‖x‖ᵖ ≤ S + ε` by weak lower semicontinuity (`enorm_map_le_liminf_of_weakLim` with `A = id`).
  Clipping to `[0, 1]` and the identification of the weak limit with `sup_j w j`, steps of the
  usual proof, are not needed.
-/

public section

section Q2Helpers

open MeasureTheory Filter Topology Set

namespace PLaplace.Capacity

variable {n : ℕ}

/-- Partial maxima (step 3 of the route): for a sequence `w j` in `W^{1,r}(Ω)` there are `m k`
with `w j ≤ m k` a.e. in `Ω` for `j ≤ k`, and `‖m k‖ʳ ≤ ∑_{j ≤ k} ‖w j‖ʳ`. -/
theorem Q2_partialMax {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (w : ℕ → SobolevSpace Ω r) :
    ∃ m : ℕ → SobolevSpace Ω r,
      (∀ j k, j ≤ k → ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
        (w j).value x ≤ (m k).value x) ∧
      ∀ k, ENNReal.ofReal (‖m k‖ ^ r) ≤
        ∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (‖w j‖ ^ r) := by
  choose mx hmv hmg using fun u v : SobolevSpace Ω r => exists_sobolev_max u v
  have hle1 : ∀ u v, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      u.value x ≤ (mx u v).value x := fun u v => by
    filter_upwards [hmv u v] with x hx
    rw [hx]
    exact le_max_left _ _
  have hle2 : ∀ u v, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      v.value x ≤ (mx u v).value x := fun u v => by
    filter_upwards [hmv u v] with x hx
    rw [hx]
    exact le_max_right _ _
  have hE : ∀ u v, ENNReal.ofReal (‖mx u v‖ ^ r) ≤
      ENNReal.ofReal (‖u‖ ^ r) + ENNReal.ofReal (‖v‖ ^ r) := fun u v => by
    refine sobolev_energy_le_of_ae_choice ?_ (hmg u v)
    filter_upwards [hmv u v] with x hx
    rw [hx]
    exact max_choice _ _
  let m : ℕ → SobolevSpace Ω r := fun k =>
    Nat.rec (motive := fun _ => SobolevSpace Ω r) (w 0) (fun k mk => mx mk (w (k + 1))) k
  have hm0 : m 0 = w 0 := rfl
  have hms : ∀ k, m (k + 1) = mx (m k) (w (k + 1)) := fun _ => rfl
  refine ⟨m, ?_, ?_⟩
  · have hmono : ∀ j k, j ≤ k → ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
        (m j).value x ≤ (m k).value x := by
      intro j k hjk
      induction hjk with
      | refl => exact Eventually.of_forall fun x => le_rfl
      | step _ ih =>
        rw [hms]
        filter_upwards [ih, hle1 (m _) (w _)] with x h1 h2
        exact h1.trans h2
    intro j k hjk
    have hwj : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), (w j).value x ≤ (m j).value x := by
      cases j with
      | zero => exact Eventually.of_forall fun x => le_rfl
      | succ j =>
        rw [hms]
        exact hle2 _ _
    filter_upwards [hwj, hmono j k hjk] with x h1 h2
    exact h1.trans h2
  · intro k
    induction k with
    | zero => simp [hm0]
    | succ k ih =>
      rw [hms, Finset.sum_range_succ]
      exact (hE _ _).trans (add_le_add_left ih _)

/-- The elements of `W^{1,r}(Ω)` with value `≥ 1` a.e. on `G ⊆ Ω` form a convex set. -/
theorem Q2_convex_ge_one {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    {G : Set (Fin n → ℝ)} (hG : G ⊆ Ω) :
    Convex ℝ {w : SobolevSpace Ω r | ∀ᵐ y ∂volume.restrict G, 1 ≤ w.value y} := by
  intro u hu v hv a b ha hb hab
  have hval : (a • u + b • v).value = a • u.value + b • v.value := rfl
  have he : ∀ᵐ y ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      (a • u + b • v).value y = a * u.value y + b * v.value y := by
    filter_upwards [Lp.coeFn_add (a • u.value) (b • v.value), Lp.coeFn_smul a u.value,
      Lp.coeFn_smul b v.value] with y h1 h2 h3
    rw [hval, h1, Pi.add_apply, h2, h3]
    rfl
  change ∀ᵐ y ∂volume.restrict G, 1 ≤ (a • u + b • v).value y
  filter_upwards [hu, hv, ae_restrict_of_ae_restrict_of_subset hG he] with y h1 h2 h3
  rw [h3]
  nlinarith

/-- The elements of `W^{1,r}(Ω)` with value `≥ 1` a.e. on `G ⊆ Ω` form a closed set. -/
theorem Q2_isClosed_ge_one {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    {G : Set (Fin n → ℝ)} (hG : G ⊆ Ω) :
    IsClosed {w : SobolevSpace Ω r | ∀ᵐ y ∂volume.restrict G, 1 ≤ w.value y} := by
  refine IsSeqClosed.isClosed fun z w hz hzw => ?_
  have hc : Continuous fun w : SobolevSpace Ω r => w.value :=
    (WithLp.continuous_fst ..).comp continuous_subtype_val
  have hm := tendstoInMeasure_of_tendsto_Lp ((hc.tendsto w).comp hzw)
  obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
  have hall : ∀ᵐ y ∂volume.restrict G, ∀ i, 1 ≤ (z (ns i)).value y :=
    ae_all_iff.2 fun i => hz (ns i)
  change ∀ᵐ y ∂volume.restrict G, 1 ≤ w.value y
  filter_upwards [hall, ae_restrict_of_ae_restrict_of_subset hG hns] with y h1 h2
  exact ge_of_tendsto' h2 h1

/-- A weak limit of a sequence that eventually lies in a closed convex set lies in that set
(Hahn–Banach separation). -/
theorem Q2_mem_of_weakLim {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    (hK : Convex ℝ K) (hKc : IsClosed K) {z : ℕ → X} {x : X} (hz : ∀ᶠ i in atTop, z i ∈ K)
    (hzx : ∀ ℓ : StrongDual ℝ X, Tendsto (fun i => ℓ (z i)) atTop (𝓝 (ℓ x))) : x ∈ K := by
  by_contra hx
  obtain ⟨f, c, hfK, hfx⟩ := geometric_hahn_banach_closed_point hK hKc hx
  have : f x ≤ c := le_of_tendsto (hzx f) (hz.mono fun i hi => (hfK _ hi).le)
  linarith

/-- A weak limit of elements of `W^{1,r}(Ω)` that are eventually `≥ 1` a.e. on `G ⊆ Ω` is
`≥ 1` a.e. on `G`. -/
theorem Q2_ge_one_of_weakLim {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    {G : Set (Fin n → ℝ)} (hG : G ⊆ Ω) {z : ℕ → SobolevSpace Ω r} {x : SobolevSpace Ω r}
    (hz : ∀ᶠ i in atTop, ∀ᵐ y ∂volume.restrict G, 1 ≤ (z i).value y)
    (hzx : ∀ ℓ : StrongDual ℝ (SobolevSpace Ω r),
      Tendsto (fun i => ℓ (z i)) atTop (𝓝 (ℓ x))) :
    ∀ᵐ y ∂volume.restrict G, 1 ≤ x.value y :=
  Q2_mem_of_weakLim (K := {w : SobolevSpace Ω r | ∀ᵐ y ∂volume.restrict G, 1 ≤ w.value y})
    (Q2_convex_ge_one hG) (Q2_isClosed_ge_one hG) hz hzx

/-- A bound `‖w‖ʳ ≤ B` with `B` finite bounds `‖w‖` by `1 + B`. -/
theorem Q2_norm_le {X : Type*} [NormedAddCommGroup X] {r : ℝ} (hr : 1 ≤ r) {B : ENNReal}
    (hB : B ≠ ⊤) {w : X} (hw : ENNReal.ofReal (‖w‖ ^ r) ≤ B) : ‖w‖ ≤ 1 + B.toReal := by
  have h1 : ‖w‖ ^ r ≤ B.toReal := (ENNReal.ofReal_le_iff_le_toReal hB).1 hw
  have h0 : 0 ≤ B.toReal := ENNReal.toReal_nonneg
  rcases le_total ‖w‖ 1 with h | h
  · linarith
  · have : ‖w‖ ≤ ‖w‖ ^ r := by
      calc ‖w‖ = ‖w‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ‖w‖ ^ r := Real.rpow_le_rpow_of_exponent_le h hr
    linarith

end PLaplace.Capacity

end Q2Helpers

open MeasureTheory
open scoped ContDiff ENNReal

namespace PLaplace.Capacity

/-- Countable subadditivity of the whole-space capacity. -/
theorem wholeCap_iUnion_le {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (A : ℕ → Set (Fin n → ℝ)) :
    capacity p (⋃ j, A j) ≤ ∑' j, capacity p (A j) := by
  have hp0 : 0 < p := by linarith
  have hsub : ∀ G : Set (Fin n → ℝ),
      G ⊆ ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) := fun G => by
    rw [TopologicalSpace.Opens.coe_top]
    exact Set.subset_univ G
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hS => ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  have hpick : ∀ j, ∃ w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p,
      ∃ G : Set (Fin n → ℝ), IsOpen G ∧ A j ⊆ G ∧ (∀ᵐ x ∂(volume.restrict G), 1 ≤ w.value x) ∧
        ENNReal.ofReal (‖w‖ ^ p) ≤ capacity p (A j) + δ j := by
    intro j
    have hne : capacity p (A j) ≠ ⊤ := ne_top_of_tsum_ne_top hS.ne j
    have hlt : capacity p (A j) < capacity p (A j) + δ j :=
      ENNReal.lt_add_right hne (by simpa using (hδ j).ne')
    obtain ⟨w, hw⟩ := iInf_lt_iff.1 hlt
    obtain ⟨⟨G, hGo, hAG, hG⟩, hwlt⟩ := iInf_lt_iff.1 hw
    exact ⟨w, G, hGo, hAG, hG, hwlt.le⟩
  choose w G hGo hAG hwG hwE using hpick
  obtain ⟨m, hmw, hmE⟩ := Q2_partialMax w
  have hsum : ∀ k, ENNReal.ofReal (‖m k‖ ^ p) ≤ (∑' j, capacity p (A j)) + ε := by
    intro k
    calc ENNReal.ofReal (‖m k‖ ^ p)
        ≤ ∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (‖w j‖ ^ p) := hmE k
      _ ≤ ∑' j, ENNReal.ofReal (‖w j‖ ^ p) := sum_le_tsum _
      _ ≤ ∑' j, (capacity p (A j) + δ j) := tsum_le_tsum hwE
      _ = (∑' j, capacity p (A j)) + ∑' j, (δ j : ℝ≥0∞) := tsum_add
      _ ≤ (∑' j, capacity p (A j)) + ε := by gcongr
  have hB : (∑' j, capacity p (A j)) + (ε : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hS.ne, ENNReal.coe_ne_top⟩
  obtain ⟨x, φ, hφ, hx⟩ := exists_weakly_convergent_subseq (reflexive_w1p _ p hp) m
    ⟨_, fun k => Q2_norm_le hp.le hB (hsum k)⟩
  have hC : ∀ k, ‖m k‖ₑ ≤ ((∑' j, capacity p (A j)) + ε) ^ p⁻¹ := by
    intro k
    have h := hsum k
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm] at h
    calc ‖m k‖ₑ = (‖m k‖ₑ ^ p) ^ p⁻¹ := (ENNReal.rpow_rpow_inv hp0.ne' _).symm
      _ ≤ _ := ENNReal.rpow_le_rpow h (inv_nonneg.2 hp0.le)
  have hlsc := enorm_map_le_liminf_of_weakLim (ContinuousLinearMap.id ℝ _) hx
  simp only [ContinuousLinearMap.coe_id', id] at hlsc
  have hxC : ‖x‖ₑ ≤ ((∑' j, capacity p (A j)) + ε) ^ p⁻¹ :=
    hlsc.trans (Filter.liminf_le_of_frequently_le'
      (Filter.Frequently.of_forall fun j => hC (φ j)))
  have hxG : ∀ j, ∀ᵐ y ∂volume.restrict (G j), 1 ≤ x.value y := by
    intro j
    refine Q2_ge_one_of_weakLim (hsub (G j)) (Filter.eventually_atTop.2 ⟨j, fun i hi => ?_⟩) hx
    filter_upwards [hwG j, ae_restrict_of_ae_restrict_of_subset (hsub (G j))
      (hmw j (φ i) (hi.trans (hφ.id_le i)))] with y h1 h2
    exact h1.trans h2
  calc capacity p (⋃ j, A j) ≤ ENNReal.ofReal (‖x‖ ^ p) :=
        iInf₂_le x ⟨⋃ j, G j, isOpen_iUnion hGo, Set.iUnion_mono hAG,
          (ae_restrict_iUnion_iff _ _).2 hxG⟩
    _ = ‖x‖ₑ ^ p := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    _ ≤ (((∑' j, capacity p (A j)) + ε) ^ p⁻¹) ^ p := ENNReal.rpow_le_rpow hxC hp0.le
    _ = (∑' j, capacity p (A j)) + ε := ENNReal.rpow_inv_rpow hp0.ne' _

end PLaplace.Capacity

end
