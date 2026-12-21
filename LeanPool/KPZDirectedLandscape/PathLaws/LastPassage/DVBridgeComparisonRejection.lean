/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.Analysis.Complex.ExponentialBounds
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVBridgeComparisonRejectionObservation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVConditionedBridgeLogModulus
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHActualAiryPathLimit

/-! The exterior and conditional rejection estimates in Dauvergne–Virág
Lemma 7.3 and the proof of Theorem 7.2. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set PathLaws.DL PathLaws.BrownianBridgeGibbs
open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeConcatenatedLaw
open PathLaws.LastPassage.AiryBridgeRepresentationLaw
open PathLaws.LastPassage.DVAiryActualGridGibbs
open PathLaws.LastPassage.DVBridgeSpliceEvents
open PathLaws.LastPassage.DVBridgeSpliceProjection
open scoped ENNReal NNReal Topology

namespace PathLaws.LastPassage

noncomputable section

/-- DV (66)–(67) for a strict-pin wall-free component on its elapsed clock. -/
theorem dv_bridge_channel_component_exit :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ (n : ℕ) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : {z : Fin (n + 1) → ℝ // StrictMono z}) (i : Fin (n + 1))
    (δ : ℝ), 0 < δ →
    varianceTwoBridgeLaw T hT x y {z | ∃ u,
      δ / 2 ≤ |z i u - (x.val i + u.val / T * (y.val i - x.val i))|} ≤
      ENNReal.ofReal (Real.exp (C * (n + 1 : ℝ) - d * (δ ^ 2 / T))) := by
  obtain ⟨_, _, C, D, _, _, hC, hD, hmod⟩ := dv_varianceTwo_bridge_log_modulus
  refine ⟨C, D / 32, hC, by positivity, ?_⟩
  intro n T hT x y i δ hδ
  let S := Real.sqrt (2 * (T : ℝ))
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
  let m := δ / (4 * S)
  have hm : 0 < m := by positivity
  obtain ⟨M, _, hMpos, hbound, htail⟩ := hmod T hT x y i
  -- Use the initial pin in the logarithmic modulus and charge an exit to its tail.
  have hsub : {z | ∃ u : Icc (0 : ℝ) (T : ℝ),
      δ / 2 ≤ |z i u - (x.val i + u.val / T * (y.val i - x.val i))|} ≤ᵐ[varianceTwoBridgeLaw T hT x
        y]
        {z | m < M z} := by
    filter_upwards [hbound, ae_varianceTwoBridgeLaw T hT x y] with z hz hp
    rintro ⟨u, hu⟩
    let o : Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, hT.le⟩
    have hpos : 0 < u.val := by
      by_contra! hn
      have he : u = o := Subtype.ext (le_antisymm hn u.property.1)
      subst u
      have hi := hp.1 i
      change δ / 2 ≤ |z i o - (x.val i + (0 : ℝ) / T * (y.val i - x.val i))| at hu
      rw [hi, zero_div, zero_mul, add_zero, sub_self, abs_zero] at hu
      linarith only [hu, hδ]
    have hb := hz o u hpos
    have hi := hp.1 i
    change z i o = x.val i at hi
    rw [hi] at hb
    change |z i u - x.val i - (y.val i - x.val i) * (u.val - 0) / T| ≤ _ at hb
    rw [sub_zero] at hb
    have he : z i u - x.val i - (y.val i - x.val i) * u.val / T =
        z i u - (x.val i + u.val / T * (y.val i - x.val i)) := by ring
    rw [he] at hb
    have hb' : δ / 2 ≤ M z * Real.sqrt (u.val * Real.log (2 * T / u.val)) := by
      exact hu.trans hb
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 2 * (T : ℝ) / u.val by positivity)
    have harg : u.val * Real.log (2 * T / u.val) ≤ 2 * (T : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hlog hpos.le
      rw [mul_sub, mul_one, ← mul_div_assoc, mul_div_cancel_left₀ _ hpos.ne'] at hh
      linarith only [hh, hpos]
    have hamp := hb'.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg) (hMpos z))
    change m < M z
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * S)).2
    nlinarith only [hamp, hδ]
  refine (measure_mono_ae hsub).trans ((htail m hm).trans ?_)
  have hSsq : S ^ 2 = 2 * (T : ℝ) := Real.sq_sqrt (by positivity)
  have he : m ^ 2 = δ ^ 2 / (32 * (T : ℝ)) := by
    dsimp only [m]
    rw [div_pow, mul_pow, hSsq]
    ring
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply le_of_eq
  ring

-- Monotonicity of the adjacency cutoff lifts along each walk.
private theorem componentRows_cutoff_mono {n ℓ : ℕ} {d D : ℝ} (hd : d ≤ D)
    (x : Fin n → Fin (ℓ + 1) → ℝ) (v : Vertex n ℓ) :
    componentRows (adjacency d x) v ⊆ componentRows (adjacency D x) v := by
  classical
  intro i hi
  simp only [componentRows, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ hi
  have h := of_decide_eq_true hab
  apply decide_eq_true
  exact ⟨h.1, h.2.imp
      (fun ⟨hr, he⟩ => ⟨hr, he.imp (·.trans hd) (·.trans hd)⟩)
      (fun ⟨hr, he⟩ => ⟨hr, he.imp (·.trans hd) (·.trans hd)⟩)⟩

/-- The physical per-row estimate in DV (67), with the common component cap
and squared mesh spacing evaluated on the actual splice law. -/
theorem dv_bridge_channel_row_exit :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ {k ℓ : ℕ} (hk : 3 ≤ k) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (γ : ℝ)
    (hmesh : t * (k : ℝ) ^ ((2 : ℝ) / 3 + γ) ≤ ℓ)
    (h : {h // h ∈ legalObservations k ℓ t ht hℓ (by omega : 0 < k)})
    (_ : h ∈ dvBridgeGood t ht hℓ (by omega) γ) (r : Fin ℓ),
    let δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
    let U := (k : ℝ) ^ (γ / 12)
    ∀ (i : {i : Fin (2 * k) // i.val < spliceCut δ (by omega) r h.val.1}),
    DVBridgeSpliceKernel.spliceKernel t ht hℓ δ (by omega) h
      {z | ∃ u, δ / 2 ≤ |z r i.val u - cellChord t r h.val.1 i.val u|} ≤
      ENNReal.ofReal (Real.exp (C * U - d * U ^ 6)) := by
  obtain ⟨C, d, hC, hd, htail⟩ := dv_bridge_channel_component_exit
  refine ⟨C, d, hC, hd, ?_⟩
  intro k ℓ hk t ht hℓ γ hmesh h hg r δ U i
  have hk0 : 0 < k := by omega
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by exact_mod_cast hk0) _
  have hU : 0 ≤ U := (Real.rpow_pos_of_pos (by exact_mod_cast hk0) _).le
  let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
  have hT : (0 : ℝ) < T := div_pos ht (Nat.cast_pos.mpr hℓ)
  let g := adjacency δ h.val.1
  let x : LegalFiber δ g := ⟨h.val.1, rfl, h.property.1⟩
  let j := prefixIndexEquiv δ hδ hk0 r h.val.1 h.property.1 i
  let v := j.1.val.val
  let N := (componentRows g v).card
  let pins := componentEndpointPair g v x
  let K := DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk0 h
  let L := varianceTwoBridgeLaw T hT pins.1 pins.2
  let F := fun z : DVPhysicalCells k ℓ t =>
    ((z r i.val).comp (dvSuffixCellTime t ℓ r) : BridgePath T)
  let E : Set (BridgePath T) := {p | ∃ u,
    δ / 2 ≤ |p u - (h.val.1 i.val r.castSucc +
      u.val / T * (h.val.1 i.val r.succ - h.val.1 i.val r.castSucc))|}
  have hF : Measurable F :=
    (ContinuousMap.continuous_precomp _).measurable.comp
      ((measurable_pi_apply i.val).comp (measurable_pi_apply r))
  have hE : MeasurableSet E := by
    have hc : IsClosed {p : BridgePath T × Icc (0 : ℝ) (T : ℝ) |
        δ / 2 ≤ |p.1 p.2 - (h.val.1 i.val r.castSucc +
          p.2.val / T * (h.val.1 i.val r.succ - h.val.1 i.val r.castSucc))|} :=
      isClosed_le continuous_const (by fun_prop)
    convert (isClosedMap_fst_of_compactSpace _ hc).measurableSet using 1
    ext p
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨(p, u), hu, rfl⟩
    · rintro ⟨⟨p, u⟩, hu, rfl⟩
      exact ⟨u, hu⟩
  have hchord (u : Icc (0 : ℝ) (T : ℝ)) :
      cellChord t r h.val.1 i.val (dvSuffixCellTime t ℓ r u) =
        h.val.1 i.val r.castSucc +
          u.val / T * (h.val.1 i.val r.succ - h.val.1 i.val r.castSucc) := by
    simp only [cellChord, dvSuffixCellTime, ContinuousMap.coe_mk,
      meshTime_succ_sub_castSucc, add_sub_cancel_left]
    change (1 - u.val / (T : ℝ)) * _ + u.val / (T : ℝ) * _ = _
    ring
  have hpre : {z | ∃ u, δ / 2 ≤ |z r i.val u - cellChord t r h.val.1 i.val u|} = F ⁻¹' E := by
    ext z
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨meshCellClock t ℓ r u, ?_⟩
      have he := hchord (meshCellClock t ℓ r u)
      rw [(dv_suffix_cell_clocks t ℓ r).2 u] at he
      change δ / 2 ≤ |z r i.val (dvSuffixCellTime t ℓ r (meshCellClock t ℓ r u)) - _|
      rw [(dv_suffix_cell_clocks t ℓ r).2 u, ← he]
      exact hu
    · rintro ⟨u, hu⟩
      refine ⟨dvSuffixCellTime t ℓ r u, ?_⟩
      rw [hchord]
      exact hu
  -- Apply the wall-free component law at the retained rank and its original pins.
  have hlaw : K.map F = L.map (fun z => z j.2) :=
    dv_splice_retained_elapsed_law t ht hℓ δ hδ hk0 r h i
  have hrow := prefixIndexEquiv_row δ hδ hk0 r h.val.1 h.property.1 i
  have hcell : v.2 = r := j.1.property.1
  have hleft : pins.1.val j.2 = h.val.1 i.val r.castSucc := by
    change h.val.1 (componentRowEnumeration g v j.2) ⟨v.2.val, by omega⟩ = _
    rw [show componentRowEnumeration g v j.2 = i.val from hrow]
    congr 1
  have hright : pins.2.val j.2 = h.val.1 i.val r.succ := by
    change h.val.1 (componentRowEnumeration g v j.2) ⟨v.2.val + 1, by omega⟩ = _
    rw [show componentRowEnumeration g v j.2 = i.val from hrow]
    congr 1
  have htailN : ∀ (n : ℕ)
      (p q : {z : Fin n → ℝ // StrictMono z}) (l : Fin n),
      varianceTwoBridgeLaw T hT p q {z | ∃ u,
      δ / 2 ≤ |z l u - (p.val l + u.val / T * (q.val l - p.val l))|} ≤
      ENNReal.ofReal (Real.exp (C * (n : ℝ) - d * (δ ^ 2 / T))) := by
    intro n
    cases n with
    | zero => intro _ _ l; exact l.elim0
    | succ n => intro p q l; simpa only [Nat.cast_succ] using htail n T hT p q l δ hδ
  have hbound : L ((fun z => z j.2) ⁻¹' E) ≤
      ENNReal.ofReal (Real.exp (C * (N : ℝ) - d * (δ ^ 2 / T))) := by
    have hb := htailN N pins.1 pins.2 j.2
    rw [hleft, hright] at hb
    exact hb
  -- The good observation caps the component term, and the mesh sets the decay rate.
  have hcap : N ≤ Nat.floor U := by
    have hmono := componentRows_cutoff_mono (show δ ≤ 5 * δ by linarith only [hδ]) h.val.1 v
    exact (Finset.card_le_card hmono).trans (hg.2.2 v)
  have hNU : (N : ℝ) ≤ U :=
    (Nat.cast_le.mpr hcap).trans (Nat.floor_le hU)
  have hmesh' : U ^ 6 ≤ δ ^ 2 / T := (dv_bridge_mesh_scale hk ht hmesh).2.2
  change K _ ≤ _
  rw [hpre, ← Measure.map_apply hF hE, hlaw, Measure.map_apply (measurable_pi_apply j.2) hE]
  refine hbound.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  exact sub_le_sub (mul_le_mul_of_nonneg_left hNU hC.le)
    (mul_le_mul_of_nonneg_left hmesh' hd.le)

/-- The channel union in DV (68) has at most `2 * k * ℓ` row-cell terms. -/
theorem dv_bridge_channel_grid_exit :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ {k ℓ : ℕ} (hk : 3 ≤ k) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (γ : ℝ)
    (hmesh : t * (k : ℝ) ^ ((2 : ℝ) / 3 + γ) ≤ ℓ)
    (h : {h // h ∈ legalObservations k ℓ t ht hℓ (by omega : 0 < k)})
    (_ : h ∈ dvBridgeGood t ht hℓ (by omega) γ),
    let δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
    let U := (k : ℝ) ^ (γ / 12)
    DVBridgeSpliceKernel.spliceKernel t ht hℓ δ (by omega) h
      (Prod.mk h.val ⁻¹' channelExit t δ (by omega)) ≤
      ENNReal.ofReal (2 * (k : ℝ) * ℓ * Real.exp (C * U - d * U ^ 6)) := by
  obtain ⟨C, d, hC, hd, hrow⟩ := dv_bridge_channel_row_exit
  refine ⟨C, d, hC, hd, ?_⟩
  intro k ℓ hk t ht hℓ γ hmesh h hg δ U
  let K := DVBridgeSpliceKernel.spliceKernel t ht hℓ δ (by omega) h
  let A (v : Fin (2 * k) × Fin ℓ) : Set (DVPhysicalCells k ℓ t) :=
    {z | v.1.val < spliceCut δ (by omega) v.2 h.val.1 ∧
      ∃ u, δ / 2 ≤ |z v.2 v.1 u - cellChord t v.2 h.val.1 v.1 u|}
  have hsub : (Prod.mk h.val ⁻¹' channelExit t δ (by omega)) ⊆ ⋃ v, A v := by
    rintro z ⟨r, i, u, hi, hu⟩
    exact mem_iUnion.mpr ⟨(i, r), hi, u, hu⟩
  have hA (v : Fin (2 * k) × Fin ℓ) :
      K (A v) ≤ ENNReal.ofReal (Real.exp (C * U - d * U ^ 6)) := by
    by_cases hv : v.1.val < spliceCut δ (by omega) v.2 h.val.1
    · refine (measure_mono ?_).trans (hrow hk t ht hℓ γ hmesh h hg v.2 ⟨v.1, hv⟩)
      intro z hz
      exact hz.2
    · have he : A v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hz => hv hz.1
      rw [he, measure_empty]
      exact zero_le
  calc
    _ ≤ K (⋃ v, A v) := measure_mono hsub
    _ ≤ ∑' v, K (A v) := measure_iUnion_le A
    _ ≤ ∑' _ : Fin (2 * k) × Fin ℓ, ENNReal.ofReal (Real.exp (C * U - d * U ^ 6)) :=
      tsum_le_tsum hA
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (k : ℝ) * ℓ),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (k : ℝ)),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      norm_num

/-- The conditional clearance estimate of DV Lemma 7.3 (56) and (61) sums
over the mesh to bound the strict failure event in (63). -/
theorem dv_bridge_clearance_grid_failure :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (hk : 3 ≤ k) (t : ℝ) (ht : 0 < t) (γ : ℝ),
    c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ → γ ≤ 2 →
    ∀ (ℓ : ℕ) (hmesh : t * (k : ℝ) ^ ((2 : ℝ) / 3 + γ) ≤ ℓ),
    let hℓ := (dv_bridge_mesh_scale hk ht hmesh).1
    let δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
    let U := (k : ℝ) ^ (γ / 12)
    ∀ (h : {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ (by omega : 0 < k)}),
    h ∈ dvBridgeGood t ht hℓ (by omega) γ →
    DVBridgeSpliceKernel.spliceKernel t ht hℓ δ (by omega) h
      (Prod.mk h.val ⁻¹' DVBridgeSpliceEvents.badClearance t δ (by omega)) ≤
      ENNReal.ofReal (8 * (k : ℝ) * ℓ * Real.exp (-(U ^ 4) / 64)) := by
  obtain ⟨c, hc, hs⟩ := dv_bridge_clearance_scales
  refine ⟨c, hc, ?_⟩
  intro k hk t ht γ hcγ hγupper ℓ hmesh hℓ δ U h hg
  let J (r : Fin ℓ) := AiryBridgeSeparatingRank.maximalCut δ
    (DVBridgeSpliceEvents.endpointColumns r h.val.1) (by omega)
  let i (r : Fin ℓ) : Fin (2 * k) := ⟨(J r).val - 1, by have := (J r).isLt; omega⟩
  let A (r : Fin ℓ) : Set ((r : Fin ℓ) → Fin (2 * k) →
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) :=
    {z | ∃ u, DVBridgeSpliceEvents.cellChord t r h.val.1 (i r) u - z r (J r) u < δ}
  let K := DVBridgeSpliceKernel.spliceKernel t ht hℓ δ (by omega) h
  have hscales := hs k γ hk hγupper hcγ
  have hcut (r : Fin ℓ) : DVBridgeSpliceEvents.spliceCut δ (by omega) r h.val.1 = (J r).val :=
    (dvBridgeGood_spliceCut t ht hℓ hk γ h hg hscales.2.2.1 r).1
  have hsub : (Prod.mk h.val ⁻¹' DVBridgeSpliceEvents.badClearance t δ (by omega)) ⊆ ⋃ r, A r := by
    rintro z ⟨r, j, u, hj, p, hp, hu⟩
    have hJ : j = J r := Fin.ext (hj.trans (hcut r))
    subst j
    have hp' : p = i r := Fin.ext (by change p.val = (J r).val - 1; omega)
    subst p
    exact mem_iUnion.mpr ⟨r, u, hu⟩
  have hA (r : Fin ℓ) : K (A r) ≤ (2 * k : ℕ) * ENNReal.ofReal (4 * Real.exp (-(U ^ 4) / 64)) := by
    calc
      _ ≤ (2 * k - (J r).val : ℕ) * ENNReal.ofReal (4 * Real.exp (-(U ^ 4) / 64)) :=
        dv_bridge_clearance_cell_failure hk t ht hℓ γ hγupper (dv_bridge_cell_time hk ht hmesh)
          h hg hscales r
      _ ≤ _ := mul_le_mul_left (Nat.cast_le.mpr (Nat.sub_le _ _)) _
  calc
    _ ≤ K (⋃ r, A r) := measure_mono hsub
    _ ≤ ∑' r, K (A r) := measure_iUnion_le A
    _ ≤ ∑' _ : Fin ℓ, (2 * k : ℕ) * ENNReal.ofReal (4 * Real.exp (-(U ^ 4) / 64)) :=
      tsum_le_tsum hA
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * (k : ℝ) * ℓ),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * (k : ℝ)),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
      norm_num
      ring

/-- DV (65), (67)–(68). The splice restriction gives full mass to its
acceptance event. The strict clearance and off-channel budgets then sum
to the rejection estimate on each good observation. -/
theorem dv_bridge_splice_rejection :
    ∃ c C d₁ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₁ ∧
    ∀ (k : ℕ) (hk : 3 ≤ k) (t : ℝ) (ht : 0 < t) (γ : ℝ),
    c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ → γ ≤ 2 →
    ∀ (ℓ : ℕ) (hmesh : t * (k : ℝ) ^ ((2 : ℝ) / 3 + γ) ≤ ℓ),
    let hℓ := (dv_bridge_mesh_scale hk ht hmesh).1
    let δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
    let U := (k : ℝ) ^ (γ / 12)
    ∀ (h : {h // h ∈ legalObservations k ℓ t ht hℓ (by omega : 0 < k)}),
    h ∈ dvBridgeGood t ht hℓ (by omega) γ →
    let K := DVBridgeSpliceKernel.spliceKernel t ht hℓ δ (by omega) h
    let G := Prod.mk h.val ⁻¹' physicalAcceptance t ht hℓ
    let b := 8 * (k : ℝ) * ℓ * Real.exp (-(U ^ 4) / 64) +
      2 * (k : ℝ) * ℓ * Real.exp (C * U - d₁ * U ^ 6)
    K.real Gᶜ ≤ b ∧ K Gᶜ ≤ ENNReal.ofReal b := by
  obtain ⟨c₀, hc₀, hclear⟩ := dv_bridge_clearance_grid_failure
  obtain ⟨c₁, hc₁, hscales⟩ := dv_bridge_clearance_scales
  obtain ⟨C, d, hC, hd, hchannel⟩ := dv_bridge_channel_grid_exit
  let c := max c₀ c₁
  refine ⟨c, C, d, hc₀.trans_le (le_max_left _ _), hC, hd, ?_⟩
  intro k hk t ht γ hcut hγ ℓ hmesh hℓ δ U h hg K G b
  have hk0 : 0 < k := by omega
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by exact_mod_cast hk0) _
  have hlog : 1 < Real.log (k : ℝ) := by
    have h3 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).2
      Real.exp_one_lt_three
    exact h3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  have htransfer {a : ℝ} (ha : a ≤ c) :
      a * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Real.log_pos hlog).le)
      (zero_le_one.trans hlog.le)).trans_lt hcut
  have hgood (r : Fin ℓ) : spliceCut δ hk0 r h.val.1 < 2 * k := by
    have hs := hscales k γ hk hγ (htransfer (le_max_right _ _))
    rw [(dvBridgeGood_spliceCut t ht hℓ hk γ h hg hs.2.2.1 r).1]
    exact Fin.isLt _
  let A := Prod.mk h.val ⁻¹' spliceAcceptance t ht hℓ δ hk0
  let R := Prod.mk h.val ⁻¹' badClearance t δ hk0
  let E := Prod.mk h.val ⁻¹' channelExit t δ hk0
  have hA : MeasurableSet A := (measurableSet_spliceAcceptance t ht hℓ δ hk0).preimage
    (measurable_const.prodMk measurable_id)
  -- Splice acceptance holds almost surely under the normalized restriction.
  have hae : ∀ᵐ z ∂K, z ∈ A := by
    let μ := Measure.pi fun r => DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h.val
    change ∀ᵐ z ∂cond μ A, z ∈ A
    exact Measure.ae_smul_measure (ae_restrict_mem hA) (μ A)⁻¹
  have hsub : Gᶜ ≤ᵐ[K] R ∪ E := by
    filter_upwards [hae] with z hz hG
    exact splice_rejection_subset t ht hℓ δ hδ hk0 (h.val, z) h.property hgood hz hG
  have hR := hclear k hk t ht γ (htransfer (le_max_left _ _)) hγ ℓ hmesh h hg
  have hE := hchannel hk t ht hℓ γ hmesh h hg
  have hK : IsProbabilityMeasure K := inferInstanceAs
    (IsProbabilityMeasure (DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk0 h))
  -- Sum the two failure probabilities as reals before converting the result.
  have hRreal : K.real R ≤ 8 * (k : ℝ) * ℓ * Real.exp (-(U ^ 4) / 64) := by
    have hh := (ENNReal.toReal_le_toReal (measure_ne_top K R) ENNReal.ofReal_ne_top).mpr hR
    rwa [ENNReal.toReal_ofReal (by positivity)] at hh
  have hEreal : K.real E ≤ 2 * (k : ℝ) * ℓ * Real.exp (C * U - d * U ^ 6) := by
    have hh := (ENNReal.toReal_le_toReal (measure_ne_top K E) ENNReal.ofReal_ne_top).mpr hE
    rwa [ENNReal.toReal_ofReal (by positivity)] at hh
  have hr : K.real Gᶜ ≤ b :=
    ((ENNReal.toReal_le_toReal (measure_ne_top K Gᶜ) (measure_ne_top K (R ∪ E))).mpr
      (measure_mono_ae hsub)).trans ((measureReal_union_le R E).trans (add_le_add hRreal hEreal))
  refine ⟨hr, ?_⟩
  rw [← ofReal_measureReal (measure_ne_top K Gᶜ)]
  exact ENNReal.ofReal_le_ofReal hr

local macro "AiryRectangularLimit(" P:term ")" : term =>
  `(∀ (k r N : ℕ) (y : Fin k → ℝ), StrictMono y →
    ∀ (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
      Tendsto (orderedRectangleLaw y rank hN) atTop
        (𝓝 (($P : ProbabilityMeasure LineEnsemble).map (fun f (i : Fin (k * r)) =>
          f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
            (y (finProdFinEquiv.symm i).1)))))

/-- The good-observation and conditional rejection estimates in
Dauvergne–Virág Lemma 7.3 and (63), (65)–(68) on the actual padded limit. -/
theorem dv_bridge_comparison_rejection :
    ∃ c d₀ C d₁ : ℝ, 0 < c ∧ 0 < d₀ ∧ 0 < C ∧ 0 < d₁ ∧
    ∀ (Q : ℕ → ProbabilityMeasure LineEnsemble)
      (_ : ∀ n, (Q n : Measure LineEnsemble) =
        (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
          (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
      (P : ProbabilityMeasure LineEnsemble) (_ : Tendsto Q atTop (𝓝 P))
      (_ : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ s : ℝ, StrictAnti (fun i : ℕ => L i s))
      (_ : AiryRectangularLimit(P))
      (k : ℕ) (hk : 3 ≤ k) (t : ℝ) (ht : 0 < t) (γ : ℝ),
      c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ → γ ≤ 2 →
      ∀ (ℓ : ℕ) (hmesh : t * (k : ℝ) ^ ((2 : ℝ) / 3 + γ) ≤ ℓ),
        let hℓ := (dv_bridge_mesh_scale hk ht hmesh).1
        let δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
        let U := (k : ℝ) ^ (γ / 12)
        let S := legalObservations k ℓ t ht hℓ (by omega)
        let Good := dvBridgeGood t ht hℓ (by omega) γ
        let ν := ((P : Measure LineEnsemble).map (DVAiryActualGridGibbs.gridObservation k ℓ
          t)).comap
          (Subtype.val : S → _)
        MeasurableSet Good ∧
          ν Goodᶜ ≤ ENNReal.ofReal ((ℓ : ℝ) * Real.exp (-d₀ * γ * U)) ∧
          ∀ (h : S), h ∈ Good →
            let K := DVBridgeSpliceKernel.spliceKernel t ht hℓ δ (by omega) h
            let G := Prod.mk h.val ⁻¹' physicalAcceptance t ht hℓ
            let b := 8 * (k : ℝ) * ℓ * Real.exp (-(U ^ 4) / 64) +
              2 * (k : ℝ) * ℓ * Real.exp (C * U - d₁ * U ^ 6)
            K.real Gᶜ ≤ b ∧ K Gᶜ ≤ ENNReal.ofReal b := by
  obtain ⟨ca, d₀, hca, hd₀, ha⟩ := dv_bridge_good_exterior_probability
  obtain ⟨cb, C, d₁, _, hC, hd₁, hb⟩ := dv_bridge_splice_rejection
  let c := max ca cb
  refine ⟨c, d₀, C, d₁, hca.trans_le (le_max_left _ _), hd₀, hC, hd₁, ?_⟩
  intro Q hQ P hP hstrict hrect k hk t ht γ hcut hγ ℓ hmesh hℓ δ U S Good ν
  have hlog : 1 < Real.log (k : ℝ) := by
    have h3 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).2
      Real.exp_one_lt_three
    exact h3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  have htransfer {a : ℝ} (hle : a ≤ c) :
      a * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.log_pos hlog).le)
      (zero_le_one.trans hlog.le)).trans_lt hcut
  exact ⟨measurableSet_dvBridgeGood t ht hℓ (by omega) γ,
    ha Q hQ P hP hstrict hrect k hk t ht γ (htransfer (le_max_left _ _)) hγ ℓ hmesh,
    hb k hk t ht γ (htransfer (le_max_right _ _)) hγ ℓ hmesh⟩

/-- The bounds hold on a single actual Airy law for every admissible grid.
The ordered padded limit supplies the path and clock hypotheses of the
DV (63) observation estimate. -/
theorem dv_bridge_comparison_actual :
    ∃ P : ProbabilityMeasure LineEnsemble,
      Tendsto (fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
        (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0)) atTop (𝓝 P) ∧
      ∃ c d₀ C d₁ : ℝ, 0 < c ∧ 0 < d₀ ∧ 0 < C ∧ 0 < d₁ ∧
      ∀ (k : ℕ) (hk : 3 ≤ k) (t : ℝ) (ht : 0 < t) (γ : ℝ),
        c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ → γ ≤ 2 →
        ∀ (ℓ : ℕ) (hmesh : t * (k : ℝ) ^ ((2 : ℝ) / 3 + γ) ≤ ℓ),
          let hℓ := (dv_bridge_mesh_scale hk ht hmesh).1
          let δ := (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)
          let U := (k : ℝ) ^ (γ / 12)
          let S := legalObservations k ℓ t ht hℓ (by omega)
          let Good := dvBridgeGood t ht hℓ (by omega) γ
          let ν := ((P : Measure LineEnsemble).map (DVAiryActualGridGibbs.gridObservation k ℓ
            t)).comap
            (Subtype.val : S → _)
          MeasurableSet Good ∧ ν Goodᶜ ≤ ENNReal.ofReal ((ℓ : ℝ) * Real.exp (-d₀ * γ * U)) ∧
            ∀ (h : S), h ∈ Good →
              let K := DVBridgeSpliceKernel.spliceKernel t ht hℓ δ (by omega) h
              let G := Prod.mk h.val ⁻¹' physicalAcceptance t ht hℓ
              let b := 8 * (k : ℝ) * ℓ * Real.exp (-(U ^ 4) / 64) +
                2 * (k : ℝ) * ℓ * Real.exp (C * U - d₁ * U ^ 6)
              K.real Gᶜ ≤ b ∧ K Gᶜ ≤ ENNReal.ofReal b := by
  let Q (n : ℕ) : ProbabilityMeasure LineEnsemble :=
    (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
      (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0)
  have hQ (n : ℕ) : (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).toMeasure.map
        (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0) := rfl
  obtain ⟨P, hP, hs, hr⟩ := rescaledMelon_actual_ordered_padded_path_limit Q hQ
  obtain ⟨c, d₀, C, d₁, hc, hd₀, hC, hd₁, hb⟩ := dv_bridge_comparison_rejection
  exact ⟨P, hP, c, d₀, C, d₁, hc, hd₀, hC, hd₁, hb Q hQ P hP hs hr⟩

end
end PathLaws.LastPassage
