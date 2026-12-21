/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVConditionedIncrementComparison
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianCoalescedBridgeWeakLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHBridgeMaximumReflection
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba

/-! # Coalesced comparisons for strictly pinned ordered bridges -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter PathLaws.BrownianBridgeGibbs
open scoped NNReal ENNReal Topology

namespace PathLaws.DL

/-- Continuous real paths on the closed bridge interval `[0, T]`. -/
abbrev BridgePath (T : ℝ≥0) := C(Icc (0 : ℝ) (T : ℝ), ℝ)

/-- The affine chord used to adjust the initial and terminal pins of a bridge. -/
noncomputable def pinChord (T : ℝ≥0) (a b : ℝ) : BridgePath T :=
  ⟨fun u => a + (u : ℝ) / T * (b - a), by fun_prop⟩
/-- Adding a chord shifts both bridge pins for any driving law, as used in DV (63). -/
theorem map_bridge_add_chord (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y a b : ℝ) {W : ProbabilityMeasure C(ℝ≥0, ℝ)} :
    (brownianBridgeLaw hT x y W : Measure (BridgePath T)).map
      (fun p => p + pinChord T a b) =
    brownianBridgeLaw hT (x + a) (y + b) W := by
  change ((W : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath hT x y)).map _ = _
  rw [Measure.map_map (by fun_prop) (measurable_brownianBridgePath hT x y)]
  change Measure.map _ _ = Measure.map (brownianBridgePath hT (x + a) (y + b)) _
  congr 1
  funext w
  ext u
  simp only [Function.comp_apply, pinChord, brownianBridgePath,
    ContinuousMap.add_apply, ContinuousMap.coe_mk]
  ring
theorem map_ordered_transport {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y x' y' : Fin n → ℝ) (hy : StrictMono y) (hy' : StrictMono y')
    (R : (Fin n → BridgePath T) → (Fin n → BridgePath T)) (hR : Measurable R)
    (horder : ∀ X, (∀ u, StrictMono (fun i => R X i u)) ↔
      (∀ u, StrictMono (fun i => X i u)))
    (hprod : (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
        standardWienerPathLaw : Measure (BridgePath T))).map R =
      Measure.pi fun i => (brownianBridgeLaw hT (x' i) (y' i)
        standardWienerPathLaw : Measure (BridgePath T))) :
    (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map R =
      orderedBrownianBridgeKernel T hT x' ⟨y', hy'⟩ := by
  let A : Set (Fin n → BridgePath T) := {X | ∀ u, StrictMono (fun i => X i u)}
  have hA : R ⁻¹' A = A := Set.ext horder
  -- Transport restriction to ordered paths and preserve its normalizing mass.
  have hrest : (orderedBridgeRestricted T hT x y).map R =
      orderedBridgeRestricted T hT x' y' := by
    change (Measure.restrict _ A).map R = Measure.restrict _ A
    rw [← hA, ← Measure.restrict_map hR (measurableSet_ordered_paths : MeasurableSet A), hprod, hA]
  have hm : orderedBridgeRestricted T hT x y univ =
      orderedBridgeRestricted T hT x' y' univ := by
    rw [← hrest, Measure.map_apply hR MeasurableSet.univ, preimage_univ]
  change ((orderedBridgeRestricted T hT x y univ)⁻¹ • orderedBridgeRestricted T hT x y).map R =
    (orderedBridgeRestricted T hT x' y' univ)⁻¹ • orderedBridgeRestricted T hT x' y'
  rw [Measure.map_smul, hm, hrest]
  exact hR.aemeasurable
theorem map_ordered_add_chord {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin n → ℝ) (hy : StrictMono y) (a b : ℝ) :
    (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map
      (fun X i => X i + pinChord T a b) =
    orderedBrownianBridgeKernel T hT (fun i => x i + a)
      ⟨fun i => y i + b, fun _ _ hij => add_lt_add_left (hy hij) b⟩ := by
  apply map_ordered_transport T hT
  · fun_prop
  · intro X
    simp only [ContinuousMap.add_apply, StrictMono, add_lt_add_iff_right]
  · rw [Measure.pi_map_pi (fun _ => (by fun_prop :
      Measurable (fun p : BridgePath T => p + pinChord T a b)).aemeasurable)]
    simp only [map_bridge_add_chord]

private noncomputable def ununitTime (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    C(Icc (0 : ℝ) (T : ℝ), Icc (0 : ℝ) 1) :=
  ⟨fun u => ⟨(u : ℝ) / T, div_nonneg u.2.1 hT.le, (div_le_one hT).2 u.2.2⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
private theorem bridgeUnitTime_ununitTime (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (u : Icc (0 : ℝ) (T : ℝ)) :
    bridgeUnitTime hT (ununitTime T hT u) = u := by
  apply Subtype.ext
  change 0 + ((T : ℝ) - 0) * ((u : ℝ) / T) = (u : ℝ)
  rw [zero_add, sub_zero, mul_div_cancel₀ _ hT.ne']
private theorem isClosed_bridge_order (T : ℝ≥0) :
    IsClosed {z : BridgePath T × BridgePath T | ∀ u, z.1 u ≤ z.2 u} := by
  have he : {z : BridgePath T × BridgePath T | ∀ u, z.1 u ≤ z.2 u} =
      ⋂ u, {z | z.1 u ≤ z.2 u} := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter]
  rw [he]
  exact isClosed_iInter fun u => isClosed_le
    ((continuous_eval_const u).comp continuous_fst)
    ((continuous_eval_const u).comp continuous_snd)

/-- The law of the ordered bridges with endpoints spaced by `ε`. -/
noncomputable def spacedBridge {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (ε : Ioi (0 : ℝ)) : ProbabilityMeasure (Fin n → BridgePath T) :=
  ⟨orderedBrownianBridgeKernel T hT (fun i => (ε : ℝ) * (i : ℝ))
    ⟨_, strictMono_spaced_start ε.2⟩,
    (orderedBrownianBridgeKernel_isMarkov T hT _ (strictMono_spaced_start ε.2)).isProbabilityMeasure
      _⟩
private theorem tendsto_bridge_add_constant (T : ℝ≥0)
    (L : ℕ → ProbabilityMeasure (BridgePath T)) (B : ProbabilityMeasure (BridgePath T))
    (hL : Tendsto L atTop (𝓝 B)) (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun j => (L j).map (fun p => p + ContinuousMap.const _ (c j))) atTop (𝓝 B) := by
  -- Incorporate the vanishing shifts by pairing with their deterministic laws.
  let F := fun z : BridgePath T × ℝ => z.1 + ContinuousMap.const _ z.2
  have hF : Continuous F := by
    apply continuous_fst.add
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.comp continuous_fst
  have ht := ProbabilityMeasure.continuous_prod.tendsto (B, diracProba (0 : ℝ)) |>.comp
    (hL.prodMk_nhds ((continuous_diracProba.tendsto (0 : ℝ)).comp hc))
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hF
  have he (P : ProbabilityMeasure (BridgePath T)) (a : ℝ) :
      (P.prod (diracProba a)).map F = P.map (fun p => p + ContinuousMap.const _ a) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((P : Measure _).prod (Measure.dirac a)).map F = _
    rw [Measure.prod_dirac, Measure.map_map hF.measurable (by fun_prop)]
    rfl
  change Tendsto (fun j => ((L j).prod (diracProba (c j))).map F) atTop
    (𝓝 ((B.prod (diracProba (0 : ℝ))).map F)) at h
  have hid : B.map (fun p : BridgePath T => p) = B := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id
  simp only [he, ContinuousMap.const_zero, add_zero, hid] at h
  exact h
private theorem coalesced_projected_upper {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (r : Fin (n + 1))
    (B : ProbabilityMeasure (Fin (r.val + 1) → BridgePath T))
    (hB : Tendsto (spacedBridge T hT) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 B))
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    ∃ Q : ProbabilityMeasure (BridgePath T × BridgePath T),
      (Q.map Prod.fst : Measure _) =
        (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map (fun X => X r) ∧
      (Q.map Prod.snd : Measure _) = (B : Measure (Fin (r.val + 1) → BridgePath T)).map
        (fun X => X (Fin.last r.val) + pinChord T (x r) (y r)) ∧
      (Q : Measure (BridgePath T × BridgePath T)) {z | ∀ u, z.1 u ≤ z.2 u} = 1 := by
  classical
  obtain ⟨δ, hδ, hcouple⟩ := lower_spaced_projected_limit_coupling T hT x y hx hy r
  -- Choose positive spacings within the common gap bound and tending to zero.
  let ε : ℕ → Ioi (0 : ℝ) := fun j =>
    ⟨δ * (1 / ((j : ℝ) + 2)), mul_pos hδ (by positivity)⟩
  have hεδ (j : ℕ) : (ε j : ℝ) < δ := by
    change δ * (1 / ((j : ℝ) + 2)) < δ
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact mul_lt_of_lt_one_right hδ ((div_lt_one (by positivity)).2 (by linarith))
  have hε0 : Tendsto (fun j => (ε j : ℝ)) atTop (𝓝 0) := by
    have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hs := ht.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two,
      mul_zero] using hs.const_mul δ
  have hε : Tendsto ε atTop (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) :=
    tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
      ⟨hε0, Eventually.of_forall fun j => (ε j).2⟩)
  choose hb U hU₁ hU₂ hUord using fun j => hcouple (ε j) (ε j).2 (hεδ j)
  simp only [ProbabilityMeasure.toMeasure_map] at hU₁ hU₂
  -- Undo the exact duration-T unit clock in both marginals.
  let I := fun p : C(Icc (0 : ℝ) 1, ℝ) => p.comp (ununitTime T hT)
  have hI : Continuous I := ContinuousMap.continuous_precomp (ununitTime T hT)
  have hIT (p : BridgePath T) : I (bridgeTimeChange hT p) = p := by
    ext u
    exact congrArg p (bridgeUnitTime_ununitTime T hT u)
  let J := fun z : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ) => (I z.1, I z.2)
  have hJ : Measurable J := (hI.measurable.comp measurable_fst).prodMk
    (hI.measurable.comp measurable_snd)
  let Q := fun j => (U j).map J
  have hQ₁ (j : ℕ) : ((Q j).map Prod.fst : Measure _) =
      (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map (fun X => X r) := by
    simp only [Q, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst hJ]
    change Measure.map (I ∘ Prod.fst) (U j : Measure (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1,
      ℝ))) = _
    rw [← Measure.map_map hI.measurable measurable_fst, hU₁ j,
      Measure.map_map hI.measurable (show Measurable (fun p : Fin (n + 1) → BridgePath T
        => bridgeTimeChange hT (p r)) from
        (continuous_bridgeTimeChange hT).measurable.comp (measurable_pi_apply r))]
    simp only [Function.comp_def, hIT]
  have hQord (j : ℕ) : (Q j : Measure (BridgePath T × BridgePath T)) {z | ∀ u, z.1 u ≤ z.2 u} = 1
    := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply
      hJ
      (isClosed_bridge_order T).measurableSet]
    apply le_antisymm
    · exact (measure_mono (subset_univ _)).trans_eq (by simp)
    · rw [← hUord j]
      exact measure_mono (fun z hz u => hz (ununitTime T hT u))
  -- The retained pins are the spaced pins plus the common chord and offset.
  let L := fun j => (spacedBridge (n := r.val + 1) T hT (ε j)).map
    (fun X => X (Fin.last r.val))
  let c := fun j => -(ε j : ℝ) * (r : ℝ)
  let S := fun p : BridgePath T => p + pinChord T (x r) (y r)
  have hS : Continuous S := by fun_prop
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa only [neg_zero, zero_mul] using hε0.neg.mul_const (r : ℝ)
  have hproj := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (hB.comp hε) (continuous_apply (Fin.last r.val))
  have hshift := tendsto_bridge_add_constant T L (B.map (fun X => X (Fin.last r.val))) hproj c hc
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hshift hS
  have hQ₂ (j : ℕ) : (Q j).map Prod.snd =
      (((L j).map (fun p => p + ContinuousMap.const _ (c j))).map S) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Q, L, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_snd hJ]
    change Measure.map (I ∘ Prod.snd) (U j : Measure (C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1,
      ℝ))) = _
    rw [← Measure.map_map hI.measurable measurable_snd, hU₂ j,
      Measure.map_map hI.measurable (show Measurable (fun p : Fin (r.val + 1) → BridgePath T =>
        bridgeTimeChange hT (p (Fin.last r.val))) from
        (continuous_bridgeTimeChange hT).measurable.comp (measurable_pi_apply _))]
    simp only [Function.comp_def, hIT]
    have hl := map_ordered_add_chord T hT
      (fun i : Fin (r.val + 1) => (ε j : ℝ) * (i : ℝ))
      (fun i => (ε j : ℝ) * (i : ℝ)) (strictMono_spaced_start (ε j).2)
      (x r + c j) (y r + c j)
    have hx' (i : Fin (r.val + 1)) :
        (ε j : ℝ) * (i : ℝ) + (x r + c j) =
          x r - (ε j : ℝ) * ((r : ℝ) - (i : ℝ)) := by dsimp [c]; ring
    have hy' (i : Fin (r.val + 1)) :
        (ε j : ℝ) * (i : ℝ) + (y r + c j) =
          y r - (ε j : ℝ) * ((r : ℝ) - (i : ℝ)) := by dsimp [c]; ring
    simp only [hx', hy'] at hl
    rw [← hl]
    have hA : Measurable (fun X : Fin (r.val + 1) → BridgePath T =>
        fun i => X i + pinChord T (x r + c j) (y r + c j)) := by fun_prop
    rw [Measure.map_map (measurable_pi_apply _) hA,
      Measure.map_map hS.measurable (by fun_prop)]
    have hmC : Measurable (fun p : BridgePath T => p + ContinuousMap.const _ (c j)) := by fun_prop
    erw [Measure.map_map (hS.measurable.comp hmC) (measurable_pi_apply (Fin.last r.val))]
    congr 1
    funext X
    ext u
    simp only [Function.comp_apply, S, pinChord, ContinuousMap.add_apply,
      ContinuousMap.const_apply, ContinuousMap.coe_mk]
    ring
  have hfirst (j : ℕ) : (Q j).map Prod.fst = (Q 0).map Prod.fst := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [hQ₁ j, hQ₁ 0]
  -- Closed order survives the coalescing limit, with both marginals identified.
  obtain ⟨R, hR₁, hR₂, hRo⟩ := exists_closed_coupling_of_marginal_tendsto Q
    ((Q 0).map Prod.fst) ((B.map (fun X => X (Fin.last r.val))).map S)
    (tendsto_const_nhds.congr (fun j => (hfirst j).symm))
    (hlim.congr (fun j => (hQ₂ j).symm)) _ (isClosed_bridge_order T) hQord
  refine ⟨R, ?_, ?_, hRo⟩
  · rw [hR₁, hQ₁ 0]
  · rw [hR₂, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hS.measurable (measurable_pi_apply (Fin.last r.val))]
    rfl

private theorem map_bridge_neg (T : ℝ≥0) (hT : (0 : ℝ) < T) (x y : ℝ) :
    (brownianBridgeLaw hT x y standardWienerPathLaw : Measure (BridgePath T)).map
      (fun p => -p) = brownianBridgeLaw hT (-x) (-y) standardWienerPathLaw := by
  -- Remove the pin chord, reflect the centered law, and restore the reflected chord.
  let μ : Measure (BridgePath T) := brownianBridgeLaw hT 0 0 standardWienerPathLaw
  let N := fun p : BridgePath T => -p
  have hN : Measurable N := by fun_prop
  have h₁ : μ.map (fun p => p + pinChord T x y) =
      brownianBridgeLaw hT x y standardWienerPathLaw := by
    simpa only [zero_add] using map_bridge_add_chord T hT 0 0 x y
  have h₂ : μ.map (fun p => p + pinChord T (-x) (-y)) =
      brownianBridgeLaw hT (-x) (-y) standardWienerPathLaw := by
    simpa only [zero_add] using map_bridge_add_chord T hT 0 0 (-x) (-y)
  have hn : μ.map N = μ := ch_centered_bridge_negation T hT
  rw [← h₁, ← h₂, Measure.map_map hN (by fun_prop)]
  conv_rhs => rw [← hn, Measure.map_map (by fun_prop) hN]
  congr 1
  funext p
  ext u
  simp only [Function.comp_apply, N, pinChord, ContinuousMap.neg_apply,
    ContinuousMap.add_apply, ContinuousMap.coe_mk]
  ring
private theorem strictMono_neg_rev {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    StrictMono (fun i : Fin n => -x i.rev) :=
  fun _ _ hij => neg_lt_neg (hx (Fin.rev_lt_rev.mpr hij))
private theorem map_ordered_reflect {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin n → ℝ) (hy : StrictMono y) :
    (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map (fun X i => -X i.rev) =
      orderedBrownianBridgeKernel T hT (fun i => -x i.rev)
        ⟨fun i => -y i.rev, strictMono_neg_rev y hy⟩ := by
  apply map_ordered_transport T hT
  · fun_prop
  · intro X
    constructor
    · intro h u i j hij
      have hh := h u (Fin.rev_lt_rev.mpr hij)
      simpa only [ContinuousMap.neg_apply, Fin.rev_rev, neg_lt_neg_iff] using hh
    · intro h u
      exact strictMono_neg_rev (fun i => X i u) (h u)
  · -- Reverse the finite product indices, then push each factor through negation.
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => BridgePath T) Fin.revPerm
    have he : (fun X : Fin n → BridgePath T => fun i => -X i.rev) =
        (fun X : Fin n → BridgePath T => fun i => -X i) ∘ e := by
      funext X i
      change -X i.rev = -(e X i)
      dsimp only [e]
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
      rfl
    have hp : (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
        standardWienerPathLaw : Measure (BridgePath T))).map e =
        Measure.pi fun i => (brownianBridgeLaw hT (x i.rev) (y i.rev)
          standardWienerPathLaw : Measure (BridgePath T)) := by
      have h := Measure.pi_map_piCongrLeft Fin.revPerm
        (fun i => (brownianBridgeLaw hT (x i.rev) (y i.rev)
          standardWienerPathLaw : Measure (BridgePath T)))
      simpa [e, Fin.revPerm] using h
    rw [he, ← Measure.map_map (by fun_prop) e.measurable, hp,
      Measure.pi_map_pi (fun _ => (by fun_prop :
        Measurable (fun p : BridgePath T => -p)).aemeasurable)]
    simp only [map_bridge_neg]

private theorem coalesced_neg_top_eq_bottom {k : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (B : ProbabilityMeasure (Fin (k + 1) → BridgePath T))
    (hB : Tendsto (spacedBridge T hT) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 B)) :
    B.map (fun X => -X (Fin.last k)) = B.map (fun X => X 0) := by
  let ε : ℕ → Ioi (0 : ℝ) := fun j => ⟨1 / ((j : ℝ) + 1), by
    change 0 < 1 / ((j : ℝ) + 1)
    positivity⟩
  have hε0 : Tendsto (fun j => (ε j : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hε : Tendsto ε atTop (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) :=
    tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
      ⟨hε0, Eventually.of_forall fun j => (ε j).2⟩)
  let L := fun j => (spacedBridge (n := k + 1) T hT (ε j)).map (fun X => X 0)
  let c := fun j => -(ε j : ℝ) * (k : ℝ)
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa only [neg_zero, zero_mul] using hε0.neg.mul_const (k : ℝ)
  have hn := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hB.comp hε)
    (show Continuous (fun X : Fin (k + 1) → BridgePath T => -X (Fin.last k)) by fun_prop)
  have hp : Tendsto L atTop (𝓝 (B.map (fun X => X 0))) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hB.comp hε)
      (continuous_apply 0)
  have hs := tendsto_bridge_add_constant T L _ hp c hc
  -- Reflected spaced pins agree with the original spaced pins plus one constant.
  have he (j : ℕ) : ((spacedBridge (n := k + 1) T hT (ε j)).map
      (fun X => -X (Fin.last k))) =
      (L j).map (fun p => p + ContinuousMap.const _ (c j)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [L, ProbabilityMeasure.toMeasure_map]
    change Measure.map _ (orderedBrownianBridgeKernel T hT _ _) =
      Measure.map _ (Measure.map _ (orderedBrownianBridgeKernel T hT _ _))
    let a := fun i : Fin (k + 1) => (ε j : ℝ) * (i : ℝ)
    have hrev (i : Fin (k + 1)) : -a i.rev = a i + c j := by
      dsimp only [a, c]
      have hi : ((i.rev : Fin (k + 1)) : ℝ) = (k : ℝ) - (i : ℝ) := by
        rw [show i.rev.val = k - i.val by rw [Fin.val_rev]; omega,
          Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
      rw [hi]
      ring
    have hR := map_ordered_reflect T hT a a (strictMono_spaced_start (ε j).2)
    have hS := map_ordered_add_chord T hT a a (strictMono_spaced_start (ε j).2) (c j) (c j)
    simp only [hrev] at hR
    rw [← hS] at hR
    have hmR : Measurable (fun X : Fin (k + 1) → BridgePath T => fun i : Fin (k + 1) => -X i.rev)
      := by
      fun_prop
    have hmS : Measurable (fun X : Fin (k + 1) → BridgePath T =>
        fun i => X i + pinChord T (c j) (c j)) := by fun_prop
    have h := congrArg (Measure.map (fun X : Fin (k + 1) → BridgePath T => X 0)) hR
    rw [Measure.map_map (measurable_pi_apply 0) hmR,
      Measure.map_map (measurable_pi_apply 0) hmS] at h
    have hmC : Measurable (fun p : BridgePath T => p + ContinuousMap.const _ (c j)) := by fun_prop
    rw [Measure.map_map hmC
      (show Measurable (fun X : Fin (k + 1) → BridgePath T => X 0) from measurable_pi_apply 0)]
    have hch : pinChord T (c j) (c j) = ContinuousMap.const _ (c j) := by
      ext u
      simp [pinChord]
    simpa only [Function.comp_def, Fin.rev_zero, hch, a] using h
  exact tendsto_nhds_unique hn (hs.congr (fun j => (he j).symm))
private theorem coalesced_projected_lower {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (r : Fin (n + 1))
    (B : ProbabilityMeasure (Fin (r.rev.val + 1) → BridgePath T))
    (hB : Tendsto (spacedBridge T hT) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 B))
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    ∃ Q : ProbabilityMeasure (BridgePath T × BridgePath T),
      (Q.map Prod.fst : Measure _) =
        (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map (fun X => X r) ∧
      (Q.map Prod.snd : Measure _) = (B : Measure (Fin (r.rev.val + 1) → BridgePath T)).map
        (fun X => X 0 + pinChord T (x r) (y r)) ∧
      (Q : Measure (BridgePath T × BridgePath T)) {z | ∀ u, z.2 u ≤ z.1 u} = 1 := by
  -- Reflect ranks and values before the upper comparison, then reflect both paths back.
  let a := fun i : Fin (n + 1) => -x i.rev
  let b := fun i : Fin (n + 1) => -y i.rev
  obtain ⟨U, hU₁, hU₂, hUo⟩ := coalesced_projected_upper T hT r.rev B hB a b
    (strictMono_neg_rev x hx) (strictMono_neg_rev y hy)
  let N := fun p : BridgePath T => -p
  let J := fun z : BridgePath T × BridgePath T => (N z.1, N z.2)
  have hN : Measurable N := by fun_prop
  have hJ : Measurable J := by fun_prop
  refine ⟨U.map J, ?_, ?_, ?_⟩
  · simp only [ProbabilityMeasure.toMeasure_map] at hU₁ ⊢
    rw [Measure.map_map measurable_fst hJ]
    change Measure.map (N ∘ Prod.fst) (U : Measure (BridgePath T × BridgePath T)) = _
    rw [← Measure.map_map hN measurable_fst, hU₁,
      ← map_ordered_reflect T hT x y hy]
    have hmR : Measurable (fun X : Fin (n + 1) → BridgePath T =>
        fun i : Fin (n + 1) => -X i.rev) := by fun_prop
    rw [Measure.map_map hN (show Measurable (fun X : Fin (n + 1) → BridgePath T =>
      X r.rev) from measurable_pi_apply r.rev)]
    erw [Measure.map_map (hN.comp (measurable_pi_apply r.rev)) hmR]
    simp only [Function.comp_def, N, Fin.rev_rev, neg_neg]
  · simp only [ProbabilityMeasure.toMeasure_map] at hU₂ ⊢
    rw [Measure.map_map measurable_snd hJ]
    change Measure.map (N ∘ Prod.snd) (U : Measure (BridgePath T × BridgePath T)) = _
    rw [← Measure.map_map hN measurable_snd, hU₂, Measure.map_map hN (by fun_prop)]
    have he : N ∘ (fun X : Fin (r.rev.val + 1) → BridgePath T =>
        X (Fin.last r.rev.val) + pinChord T (a r.rev) (b r.rev)) =
        (fun p : BridgePath T => p + pinChord T (x r) (y r)) ∘
          (fun X => -X (Fin.last r.rev.val)) := by
      funext X
      ext u
      simp only [Function.comp_apply, N, pinChord, a, b, Fin.rev_rev, ContinuousMap.neg_apply,
        ContinuousMap.add_apply, ContinuousMap.coe_mk]
      ring
    rw [he, ← Measure.map_map (by fun_prop) (by fun_prop)]
    have hsym := congrArg ProbabilityMeasure.toMeasure (coalesced_neg_top_eq_bottom T hT B hB)
    simp only [ProbabilityMeasure.toMeasure_map] at hsym
    rw [hsym, Measure.map_map (by fun_prop)
      (show Measurable (fun X : Fin (r.rev.val + 1) → BridgePath T => X 0) from measurable_pi_apply
        0)]
    rfl
  · have hclosed : IsClosed {z : BridgePath T × BridgePath T | ∀ u, z.2 u ≤ z.1 u} :=
      (isClosed_bridge_order T).preimage continuous_swap
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hJ hclosed.measurableSet]
    have he : J ⁻¹' {z | ∀ u, z.2 u ≤ z.1 u} = {z | ∀ u, z.1 u ≤ z.2 u} := by
      ext z
      simp only [mem_preimage, mem_ofPred_eq, J, N, ContinuousMap.neg_apply, neg_le_neg_iff]
    rwa [he]
theorem tendsto_dvCoalescedBridge (n : ℕ) (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    Tendsto (spacedBridge T hT) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (dvCoalescedBridge n T hT)) := by
  let H := exists_brownianCoalescedBridgePathLaw n hT
  obtain ⟨_, _, hP, _, _, _, _, _, _, _, _, hB⟩ := H.choose_spec.choose_spec
  exact brownianCoalescedBridgePathLaw_tendsto T hT H.choose _ hP hB

/-- The physical-clock path comparisons used in Dauvergne–Virág Lemma 3.2,
equations (17)–(18). The upper comparison uses the top of the coalesced lower
block, and the lower comparison uses the bottom of the coalesced upper block.
Both comparator laws are obtained from `exists_brownianCoalescedBridgePathLaw`
and fixed before the strict endpoint vectors are supplied. -/
theorem dv_coalesced_projected_couplings {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (r : Fin (n + 1)) :
    let A := C(Icc (0 : ℝ) (T : ℝ), ℝ)
    let chord := fun a b : ℝ => (⟨fun u => a + (u : ℝ) / T * (b - a), by fun_prop⟩ : A)
    let Bup := dvCoalescedBridge (r.val + 1) T hT
    let Bdown := dvCoalescedBridge (r.rev.val + 1) T hT
    ∀ (x y : Fin (n + 1) → ℝ), StrictMono x → ∀ hy : StrictMono y,
      (∃ Q : ProbabilityMeasure (A × A),
        (Q.map Prod.fst : Measure A) =
          (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map (fun X => X r) ∧
        (Q.map Prod.snd : Measure A) = (Bup : Measure (Fin (r.val + 1) → A)).map
          (fun X => X (Fin.last r.val) + chord (x r) (y r)) ∧
        (Q : Measure (A × A)) {z | ∀ u, z.1 u ≤ z.2 u} = 1) ∧
      (∃ Q : ProbabilityMeasure (A × A),
        (Q.map Prod.fst : Measure A) =
          (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map (fun X => X r) ∧
        (Q.map Prod.snd : Measure A) = (Bdown : Measure (Fin (r.rev.val + 1) → A)).map
          (fun X => X 0 + chord (x r) (y r)) ∧
        (Q : Measure (A × A)) {z | ∀ u, z.2 u ≤ z.1 u} = 1) := by
  intro A chord Bup Bdown x y hx hy
  exact ⟨coalesced_projected_upper T hT r Bup (tendsto_dvCoalescedBridge _ T hT) x y hx hy,
    coalesced_projected_lower T hT r Bdown (tendsto_dvCoalescedBridge _ T hT) x y hx hy⟩
private theorem dv_centered_eval_le {n k : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin (n + 1) → ℝ) (hy : StrictMono y) (r : Fin (n + 1))
    (B : ProbabilityMeasure (Fin (k + 1) → BridgePath T)) (i : Fin (k + 1))
    (σ : ℝ) (u : Icc (0 : ℝ) (T : ℝ))
    (Q : ProbabilityMeasure (BridgePath T × BridgePath T))
    (h₁ : (Q.map Prod.fst : Measure (BridgePath T)) =
      (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map (fun X => X r))
    (h₂ : (Q.map Prod.snd : Measure (BridgePath T)) =
      (B : Measure (Fin (k + 1) → BridgePath T)).map
        (fun X => X i + pinChord T (x r) (y r)))
    (ho : ∀ᵐ z ∂(Q : Measure (BridgePath T × BridgePath T)), σ * z.1 u ≤ σ * z.2 u)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hm : Monotone f) :
    (∫⁻ X, f (σ * (X r u - pinChord T (x r) (y r) u))
        ∂orderedBrownianBridgeKernel T hT x ⟨y, hy⟩) ≤
      ∫⁻ a, f a ∂(B.map (fun X => σ * X i u) : Measure ℝ) := by
  let F := fun p : BridgePath T => f (σ * (p u - pinChord T (x r) (y r) u))
  have hF : Measurable F := hf.comp (measurable_const.mul
    ((ContinuousMap.measurable_eval u).sub measurable_const))
  have h := dv_lintegral_le_of_path_coupling Q _ _ h₁ h₂ F F hF hF
    (ho.mono fun z hz => hm (by linarith))
  rw [lintegral_map hF (measurable_pi_apply r), lintegral_map hF (by fun_prop)] at h
  have he : Measurable (fun X : Fin (k + 1) → BridgePath T => σ * X i u) :=
    measurable_const.mul ((ContinuousMap.measurable_eval u).comp (measurable_pi_apply i))
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map hf he]
  simpa only [F, ContinuousMap.add_apply, add_sub_cancel_right] using h
private theorem dv_centered_eval_upper {n : ℕ} (r : Fin (n + 1)) (L : ℝ≥0) (hL : (0 : ℝ) < L) (a b :
  Fin (n + 1) → ℝ)
    (ha : StrictMono a) (hb : StrictMono b) (t : Icc (0 : ℝ) (L : ℝ))
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hgm : Monotone g) :
    (∫⁻ X, g (1 * (X r t - pinChord L (a r) (b r) t))
        ∂orderedBrownianBridgeKernel L hL a ⟨b, hb⟩) ≤
      ∫⁻ c, g c ∂((dvCoalescedBridge (r.val + 1) L hL).map
        (fun X => 1 * X (Fin.last r.val) t) : Measure ℝ) := by
  obtain ⟨R, hR₁, hR₂, hRo⟩ := coalesced_projected_upper L hL r _
    (tendsto_dvCoalescedBridge (r.val + 1) L hL) a b ha hb
  have ho : ∀ᵐ z ∂(R : Measure (BridgePath L × BridgePath L)), ∀ u, z.1 u ≤ z.2 u :=
    (mem_ae_iff_prob_eq_one (isClosed_bridge_order L).measurableSet).mpr hRo
  exact dv_centered_eval_le L hL a b hb r _ (Fin.last r.val) 1 t R hR₁ hR₂
    (ho.mono fun z hz => by simpa only [one_mul] using hz t) g hg hgm
private theorem dv_centered_eval_lower {n : ℕ} (r : Fin (n + 1)) (L : ℝ≥0) (hL : (0 : ℝ) < L) (a b :
  Fin (n + 1) → ℝ)
    (ha : StrictMono a) (hb : StrictMono b) (t : Icc (0 : ℝ) (L : ℝ))
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hgm : Monotone g) :
    (∫⁻ X, g (-1 * (X r t - pinChord L (a r) (b r) t))
        ∂orderedBrownianBridgeKernel L hL a ⟨b, hb⟩) ≤
      ∫⁻ c, g c ∂((dvCoalescedBridge (r.rev.val + 1) L hL).map
        (fun X => -1 * X 0 t) : Measure ℝ) := by
  obtain ⟨R, hR₁, hR₂, hRo⟩ := coalesced_projected_lower L hL r _
    (tendsto_dvCoalescedBridge (r.rev.val + 1) L hL) a b ha hb
  have hclosed : IsClosed {z : BridgePath L × BridgePath L | ∀ u, z.2 u ≤ z.1 u} :=
    (isClosed_bridge_order L).preimage continuous_swap
  have ho : ∀ᵐ z ∂(R : Measure (BridgePath L × BridgePath L)), ∀ u, z.2 u ≤ z.1 u :=
    (mem_ae_iff_prob_eq_one hclosed.measurableSet).mpr hRo
  exact dv_centered_eval_le L hL a b hb r _ 0 (-1) t R hR₁ hR₂
    (ho.mono fun z hz => by simpa only [neg_mul, one_mul, neg_le_neg_iff] using hz t) g hg hgm

/-- The interior-cut signed increment comparison of Dauvergne–Virág (17)–(18).
For each sign the upper bound is an independent sum. The first summand uses
the opposite sign and the complementary block at the cut time, and the
second uses the chosen sign at elapsed time `h` in the suffix. -/
theorem dv_conditioned_signed_increment_le {n : ℕ} (T s : ℝ≥0) (hT : (0 : ℝ) < T)
    (hs : (0 : ℝ) < s) (hsT : s < T) (h : ℝ) (hh : 0 < h) (ht : (s : ℝ) + h ≤ T)
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (r : Fin (n + 1)) (upper : Bool) (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hm : Monotone f) :
    let q := T - s
    let hq : (0 : ℝ) < q := by exact_mod_cast tsub_pos_iff_lt.mpr hsT
    let u : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.coe_nonneg, hsT.le⟩
    let v : Icc (0 : ℝ) (T : ℝ) := ⟨(s : ℝ) + h, by positivity, ht⟩
    let w : Icc (0 : ℝ) (q : ℝ) := ⟨h, hh.le, by rw [NNReal.coe_sub hsT.le]; linarith⟩
    let σ : ℝ := if upper then 1 else -1
    let D : ProbabilityMeasure ℝ := if upper then
      (dvCoalescedBridge (r.rev.val + 1) T hT).map (fun X => -X 0 u)
      else (dvCoalescedBridge (r.val + 1) T hT).map (fun X => X (Fin.last r.val) u)
    let C : ProbabilityMeasure ℝ := if upper then
      (dvCoalescedBridge (r.val + 1) q hq).map (fun X => X (Fin.last r.val) w)
      else (dvCoalescedBridge (r.rev.val + 1) q hq).map (fun X => -X 0 w)
    (∫⁻ X, f (σ * (X r v - X r u - (y r - x r) * h / T))
        ∂orderedBrownianBridgeKernel T hT x ⟨y, hy⟩) ≤
      ∫⁻ p, f (h / (q : ℝ) * p.1 + p.2) ∂((D : Measure ℝ).prod (C : Measure ℝ)) := by
  intro q hq u v w σ D C
  -- Choose the same suffix comparator for every possible strict cut vector.
  apply dv_signed_suffix_lintegral_le T s hT hs hsT h hh ht x y hx hy r σ D C _ _ f hf hm
  · intro z g hg hgm
    cases upper
    · simpa only [σ, C, Bool.false_eq_true, ite_false, pinChord, ContinuousMap.coe_mk,
        w, neg_mul, one_mul] using dv_centered_eval_lower r q hq z.1 y z.2 hy w g hg hgm
    · simpa only [σ, C, ite_true, pinChord, ContinuousMap.coe_mk, w, one_mul] using
        dv_centered_eval_upper r q hq z.1 y z.2 hy w g hg hgm
  · intro g hg hgm
    cases upper
    · simpa only [σ, D, Bool.false_eq_true, ite_false, neg_neg, one_mul, pinChord,
        ContinuousMap.coe_mk, u] using dv_centered_eval_upper r T hT x y hx hy u g hg hgm
    · simpa only [σ, D, ite_true, neg_mul, one_mul, pinChord, ContinuousMap.coe_mk, u] using
        dv_centered_eval_lower r T hT x y hx hy u g hg hgm

/-- At the left endpoint in Dauvergne–Virág Lemma 3.2, the centered row starts
at zero. The full bridge comparison supplies the signed increment bound. -/
theorem dv_conditioned_initial_increment_le {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin (n + 1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (r : Fin (n + 1)) (t : Icc (0 : ℝ) (T : ℝ)) (upper : Bool)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hm : Monotone f) :
    let σ : ℝ := if upper then 1 else -1
    let C : ProbabilityMeasure ℝ := if upper then
      (dvCoalescedBridge (r.val + 1) T hT).map (fun X => X (Fin.last r.val) t)
      else (dvCoalescedBridge (r.rev.val + 1) T hT).map (fun X => -X 0 t)
    (∫⁻ X, f (σ * (X r t - x r - (y r - x r) * (t : ℝ) / T))
        ∂orderedBrownianBridgeKernel T hT x ⟨y, hy⟩) ≤ ∫⁻ c, f c ∂(C : Measure ℝ) := by
  intro σ C
  have hsub (p : ℝ) :
      p - pinChord T (x r) (y r) t = p - x r - (y r - x r) * (t : ℝ) / T := by
    change p - (x r + (t : ℝ) / T * (y r - x r)) = _
    ring
  cases upper
  · simpa only [σ, C, Bool.false_eq_true, ite_false, neg_mul, one_mul, hsub] using
      dv_centered_eval_lower r T hT x y hx hy t f hf hm
  · simpa only [σ, C, ite_true, one_mul, hsub] using
      dv_centered_eval_upper r T hT x y hx hy t f hf hm

/-- The zero pins in the comparator of Dauvergne–Virág (18), from
`exists_brownianCoalescedBridgePathLaw`. -/
theorem dvCoalescedBridge_ae_endpoints (n : ℕ) (T : ℝ≥0) (hT : (0 : ℝ) < T) (i : Fin n) :
    ∀ᵐ X ∂(dvCoalescedBridge n T hT : Measure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ))),
      X i ⟨0, le_rfl, hT.le⟩ = 0 ∧ X i ⟨T, T.coe_nonneg, le_rfl⟩ = 0 := by
  let H := exists_brownianCoalescedBridgePathLaw n hT
  obtain ⟨_, E, _, _, _, hE, hEnd, hStart, _, _, hmap, _⟩ := H.choose_spec.choose_spec
  unfold dvCoalescedBridge
  rw [hmap, ae_map_iff hE.aemeasurable]
  · exact Eventually.of_forall fun X => ⟨hStart X i, hEnd X i⟩
  · exact (measurableSet_eq_fun ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i))
      measurable_const).inter (measurableSet_eq_fun
        ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)) measurable_const)

/-- Value and rank reflection exchanges the negative bottom and top readouts in
Dauvergne–Virág (18), by the spaced-law reflection and its coalescing limit. -/
theorem dvCoalescedBridge_neg_bottom_map (k : ℕ) (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    (dvCoalescedBridge (k + 1) T hT).map (fun X => -X 0) =
      (dvCoalescedBridge (k + 1) T hT).map (fun X => X (Fin.last k)) := by
  have he := congrArg (fun μ : ProbabilityMeasure (BridgePath T) => μ.map (fun p => -p))
    (coalesced_neg_top_eq_bottom T hT (dvCoalescedBridge (k + 1) T hT)
      (tendsto_dvCoalescedBridge (k + 1) T hT))
  apply ProbabilityMeasure.toMeasure_injective
  have h := congrArg ProbabilityMeasure.toMeasure he.symm
  simp only [ProbabilityMeasure.toMeasure_map] at h ⊢
  have hN : Measurable (fun p : BridgePath T => -p) := by fun_prop
  rw [Measure.map_map hN (measurable_pi_apply 0), Measure.map_map hN (by fun_prop)] at h
  simpa only [Function.comp_def, neg_neg] using h

end PathLaws.DL
