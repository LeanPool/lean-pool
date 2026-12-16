/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntEpigraph.Geometry
public import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.Monotone

/-!
Finite fibers, compact-window events, and the planar inequality for limiting epigraphs.
The convergence and symmetry arguments follow intrinsic.tex, lines 397–399 and 514–519;
the compact projection is the one used in lines 419–425.
-/

public section

open Filter Set TopologicalSpace Topology
open scoped ENNReal Topology

namespace FPPLattice

/-- The infimum of all finite levels in the fiber, in the extended real line. -/
@[expose] noncomputable def intEpiCost (K : intEpiSpace) (x y : ℝ) : EReal :=
  sInf ((fun z : ℝ => (z : EReal)) '' {z | intEpiReach K x y z})

/-- The starting positions reaching the tilted level with terminal position in `Y`. -/
@[expose] def intZeroProjection (K : intEpiSpace) (Y : Set ℝ) (γ : ℝ) : Set ℝ :=
  {x | ∃ y ∈ Y, intEpiReach K x y (γ * (y - x))}

/-- The planar inequality on certified finite levels. -/
@[expose] def intEpiMonge (K : intEpiSpace) : Prop :=
  ∀ x x' y y' z z' : ℝ, x < x' → y < y' →
    intEpiReach K x y' z → intEpiReach K x' y z' →
    ∃ a a' : ℝ, intEpiReach K x y a ∧ intEpiReach K x' y' a' ∧ a + a' ≤ z + z'

/-- Simultaneous translation of both endpoint coordinates. -/
@[expose] noncomputable def intTranslateEpi (d : ℝ) (K : intEpiSpace) : intEpiSpace where
  carrier := closure (OnePoint.map (fun p : ℝ × ℝ × ℝ => (p.1 + d, p.2.1 + d, p.2.2)) ''
    (K : Set (OnePoint (ℝ × ℝ × ℝ))))
  isCompact' := isClosed_closure.isCompact
  nonempty' := (K.nonempty.image _).mono subset_closure

/-- Half-turn reversal interchanges and negates the endpoint coordinates. -/
@[expose] noncomputable def intReverseEpi (K : intEpiSpace) : intEpiSpace where
  carrier := closure (OnePoint.map (fun p : ℝ × ℝ × ℝ => (-p.2.1, -p.1, p.2.2)) ''
    (K : Set (OnePoint (ℝ × ℝ × ℝ))))
  isCompact' := isClosed_closure.isCompact
  nonempty' := (K.nonempty.image _).mono subset_closure

/-- Epigraphs missing a specified set of finite triples. -/
@[expose] def intMiss (U : Set (ℝ × ℝ × ℝ)) : Set intEpiSpace :=
  {E | ∀ p ∈ U, ¬ intEpiReach E p.1 p.2.1 p.2.2}

theorem int_isClosed_epiFiber (K : intEpiSpace) (x y : ℝ) :
    IsClosed {z | intEpiReach K x y z} := by
  let f : ℝ → OnePoint (ℝ × ℝ × ℝ) := fun z => ↑((x, y, z) : ℝ × ℝ × ℝ)
  exact K.isCompact.isClosed.preimage
    (OnePoint.continuous_coe.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      : Continuous f)

theorem int_epiCost_eq_top_iff (K : intEpiSpace) (x y : ℝ) :
    intEpiCost K x y = ⊤ ↔ ¬ ∃ z, intEpiReach K x y z := by
  constructor
  · intro h ⟨z, hz⟩
    have hle : intEpiCost K x y ≤ (z : EReal) := sInf_le ⟨z, hz, rfl⟩
    exact (EReal.coe_lt_top z).not_ge (h ▸ hle)
  · intro h
    have hempty : {z | intEpiReach K x y z} = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun z hz => h ⟨z, hz⟩
    simp [intEpiCost, hempty]

theorem int_epiCost_eq_bot_iff (K : intEpiSpace) (x y : ℝ) :
    intEpiCost K x y = ⊥ ↔ ¬ BddBelow {z | intEpiReach K x y z} := by
  constructor
  · intro h ⟨b, hb⟩
    have hle : (b : EReal) ≤ intEpiCost K x y :=
      le_sInf (by rintro _ ⟨z, hz, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hb hz))
    exact (EReal.bot_lt_coe b).not_ge (h ▸ hle)
  · intro h
    apply eq_bot_iff.mpr
    induction e : intEpiCost K x y using EReal.rec with
    | bot => exact le_rfl
    | top =>
        exfalso
        exact h ⟨0, fun z hz => False.elim ((int_epiCost_eq_top_iff K x y).mp e ⟨z, hz⟩)⟩
    | coe b =>
        exfalso
        refine h ⟨b, fun z hz => EReal.coe_le_coe_iff.mp ?_⟩
        rw [← e]
        exact sInf_le ⟨z, hz, rfl⟩

/-- For an upward-closed fiber, the extended infimum recovers every finite level. -/
theorem int_epiReach_iff_epiCost_le (K : intEpiSpace) (x y z : ℝ)
    (hup : ∀ a b, intEpiReach K x y a → a ≤ b → intEpiReach K x y b) :
    intEpiReach K x y z ↔ intEpiCost K x y ≤ (z : EReal) := by
  constructor
  · intro hz
    exact sInf_le ⟨z, hz, rfl⟩
  · intro hz
    let S : Set ℝ := {a | intEpiReach K x y a}
    by_cases hB : BddBelow S
    · have hS : S.Nonempty := by
        by_contra hn
        have htop : intEpiCost K x y = ⊤ :=
          (int_epiCost_eq_top_iff K x y).mpr hn
        exact (EReal.coe_lt_top z).not_ge (htop ▸ hz)
      have hm : sInf S ∈ S := (int_isClosed_epiFiber K x y).csInf_mem hS hB
      have hle : (↑(sInf S) : EReal) ≤ intEpiCost K x y := by
        apply le_sInf
        rintro _ ⟨a, ha, rfl⟩
        exact EReal.coe_le_coe_iff.mpr (csInf_le hB ha)
      exact hup _ _ hm (EReal.coe_le_coe_iff.mp (hle.trans hz))
    · by_contra hmiss
      exact hB ⟨z, fun a ha => le_of_not_gt fun hlt => hmiss (hup a z ha hlt.le)⟩

theorem int_isClosed_zeroProjection (K : intEpiSpace) (Y : Set ℝ) (hY : IsCompact Y) (γ : ℝ) :
    IsClosed (intZeroProjection K Y γ) := by
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  let f : ℝ × Y → OnePoint (ℝ × ℝ × ℝ) := fun p =>
    ↑((p.1, (p.2 : ℝ), γ * ((p.2 : ℝ) - p.1)) : ℝ × ℝ × ℝ)
  have hy : Continuous (fun p : ℝ × Y => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hf : Continuous f := OnePoint.continuous_coe.comp
    (continuous_fst.prodMk (hy.prodMk (continuous_const.mul (hy.sub continuous_fst))))
  have heq : intZeroProjection K Y γ = Prod.fst '' (f ⁻¹' (K : Set _)) := by
    ext x
    constructor
    · rintro ⟨y, hyY, hxy⟩
      exact ⟨(x, ⟨y, hyY⟩), hxy, rfl⟩
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      exact ⟨y, y.property, hxy⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ (K.isCompact.isClosed.preimage hf)

theorem int_isOpen_miss {U : Set (ℝ × ℝ × ℝ)} (hU : IsCompact U) :
    IsOpen (intMiss U) := by
  let C := ((↑) : ℝ × ℝ × ℝ → OnePoint (ℝ × ℝ × ℝ)) '' U
  have heq : intMiss U = {K : intEpiSpace | (K : Set _) ⊆ Cᶜ} := by
    ext K
    constructor
    · rintro h _ hp ⟨⟨x, y, z⟩, hU', rfl⟩
      exact h (x, y, z) hU' hp
    · intro h p hp hreach
      exact h hreach ⟨p, hp, rfl⟩
  rw [heq]
  exact NonemptyCompacts.isOpen_subsets_of_isOpen
    (hU.image OnePoint.continuous_coe).isClosed.isOpen_compl

private def intTranslateTriple (d : ℝ) : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
  (Homeomorph.addRight d).prodCongr ((Homeomorph.addRight d).prodCongr (Homeomorph.refl ℝ))

private def intReverseTriple : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun p := (-p.2.1, -p.1, p.2.2)
  invFun p := (-p.2.1, -p.1, p.2.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem int_translateEpi_carrier (d : ℝ) (K : intEpiSpace) :
    (intTranslateEpi d K : Set (OnePoint (ℝ × ℝ × ℝ))) =
      OnePoint.map (fun p : ℝ × ℝ × ℝ => (p.1 + d, p.2.1 + d, p.2.2)) '' (K : Set _) := by
  change closure ((intTranslateTriple d).onePointCongr '' (K : Set _)) = _
  exact (K.isCompact.image (intTranslateTriple d).onePointCongr.continuous).isClosed.closure_eq

theorem int_reverseEpi_carrier (K : intEpiSpace) :
    (intReverseEpi K : Set (OnePoint (ℝ × ℝ × ℝ))) =
      OnePoint.map (fun p : ℝ × ℝ × ℝ => (-p.2.1, -p.1, p.2.2)) '' (K : Set _) := by
  change closure (intReverseTriple.onePointCongr '' (K : Set _)) = _
  exact (K.isCompact.image intReverseTriple.onePointCongr.continuous).isClosed.closure_eq

private theorem int_continuous_translatePoint :
    Continuous (fun p : ℝ × OnePoint (ℝ × ℝ × ℝ) =>
      OnePoint.map (fun q : ℝ × ℝ × ℝ => (q.1 + p.1, q.2.1 + p.1, q.2.2)) p.2) := by
  let c : ℝ × ℝ × ℝ → OnePoint (ℝ × ℝ × ℝ) := (↑)
  let f : ℝ × OnePoint (ℝ × ℝ × ℝ) → OnePoint (ℝ × ℝ × ℝ) :=
    fun p => OnePoint.map (fun q : ℝ × ℝ × ℝ => (q.1 + p.1, q.2.1 + p.1, q.2.2)) p.2
  change Continuous f
  rw [continuous_iff_continuousAt]
  rintro ⟨d, p⟩
  induction p using OnePoint.rec with
  | coe p =>
      have he : IsOpenEmbedding (Prod.map (id : ℝ → ℝ) c) :=
        (Homeomorph.refl ℝ).isOpenEmbedding.prodMap OnePoint.isOpenEmbedding_coe
      apply (he.continuousAt_iff (g := f) (x := (d, p))).mp
      change ContinuousAt (fun q : ℝ × (ℝ × ℝ × ℝ) =>
        c (q.2.1 + q.1, q.2.2.1 + q.1, q.2.2.2)) (d, p)
      exact OnePoint.continuous_coe.continuousAt.comp (by fun_prop)
  | infty =>
      change Tendsto f (𝓝 (d, OnePoint.infty)) (𝓝 OnePoint.infty)
      apply OnePoint.le_nhds_infty.mpr
      intro S _ hS
      let I := Icc (d - 1) (d + 1)
      let back : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ :=
        fun q => (q.2.1 - q.1, q.2.2.1 - q.1, q.2.2.2)
      let C := back '' (I ×ˢ S)
      have hC : IsCompact C := (isCompact_Icc.prod hS).image (by fun_prop)
      have hI : I ∈ 𝓝 d := Icc_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_one _)
      have hN : c '' Cᶜ ∪ {OnePoint.infty} ∈ 𝓝 (OnePoint.infty : OnePoint (ℝ × ℝ × ℝ)) :=
        OnePoint.hasBasis_nhds_infty.mem_iff.mpr ⟨C, ⟨hC.isClosed, hC⟩, Subset.rfl⟩
      change f ⁻¹' (c '' Sᶜ ∪ {OnePoint.infty}) ∈ 𝓝 (d, OnePoint.infty)
      refine mem_of_superset (prod_mem_nhds hI hN) ?_
      rintro ⟨e, point⟩ ⟨he, ⟨p, hp, rfl⟩ | hinfty⟩
      · change c (p.1 + e, p.2.1 + e, p.2.2) ∈ c '' Sᶜ ∪ {OnePoint.infty}
        refine Or.inl ⟨_, ?_, rfl⟩
        intro hsp
        apply hp
        exact ⟨(e, (p.1 + e, p.2.1 + e, p.2.2)), ⟨he, hsp⟩, by simp [back]⟩
      · change OnePoint.map (fun q : ℝ × ℝ × ℝ => (q.1 + e, q.2.1 + e, q.2.2)) point ∈
          c '' Sᶜ ∪ {OnePoint.infty}
        have hpoint : point = OnePoint.infty := hinfty
        rw [hpoint]
        exact Or.inr rfl

/-- Translation is continuous jointly in the offset and the compactified epigraph. -/
theorem int_continuous_translateEpi_prod :
    Continuous (fun p : ℝ × intEpiSpace => intTranslateEpi p.1 p.2) := by
  have heq : (fun p : ℝ × intEpiSpace => intTranslateEpi p.1 p.2) =
      fun p => p.2.map ((intTranslateTriple p.1).onePointCongr)
        (intTranslateTriple p.1).onePointCongr.continuous := by
    funext p
    exact NonemptyCompacts.ext (int_translateEpi_carrier p.1 p.2)
  rw [heq]
  apply continuous_snd.nonemptyCompacts_map'
  exact int_continuous_translatePoint.comp (continuous_fst.fst.prodMk continuous_snd)

theorem int_continuous_translateEpi (d : ℝ) : Continuous (intTranslateEpi d) :=
  int_continuous_translateEpi_prod.comp (continuous_const.prodMk continuous_id)

theorem int_continuous_reverseEpi : Continuous intReverseEpi := by
  let e := intReverseTriple.onePointCongr
  have heq : intReverseEpi = NonemptyCompacts.map e e.continuous := by
    funext K
    exact NonemptyCompacts.ext (int_reverseEpi_carrier K)
  rw [heq]
  exact e.continuous.nonemptyCompacts_map

/-- Incidence in the compactification is a closed relation on a set and a point. -/
theorem int_isClosed_epiIncidence :
    IsClosed {p : intEpiSpace × OnePoint (ℝ × ℝ × ℝ) | p.2 ∈ (p.1 : Set _)} := by
  let f : intEpiSpace × OnePoint (ℝ × ℝ × ℝ) → intEpiSpace × intEpiSpace :=
    fun p => (p.1, {p.2})
  have hf : Continuous f := continuous_fst.prodMk
    (NonemptyCompacts.continuous_singleton.comp continuous_snd)
  apply isOpen_compl_iff.mp
  simpa only [f, preimage_ofPred_eq, compl_ofPred, NonemptyCompacts.coe_singleton,
    disjoint_singleton_right] using
    (NonemptyCompacts.isOpen_setOfPred_disjoint_coe.preimage hf)

private theorem int_epiReach_of_tendsto {K : intEpiSpace} {Kj : ℕ → intEpiSpace}
    {p : ℝ × ℝ × ℝ} {pj : ℕ → ℝ × ℝ × ℝ}
    (hK : Tendsto Kj atTop (𝓝 K)) (hp : Tendsto pj atTop (𝓝 p))
    (hmem : ∀ᶠ j in atTop, intEpiReach (Kj j) (pj j).1 (pj j).2.1 (pj j).2.2) :
    intEpiReach K p.1 p.2.1 p.2.2 :=
  int_isClosed_epiIncidence.mem_of_tendsto
    (hK.prodMk_nhds (OnePoint.continuous_coe.continuousAt.tendsto.comp hp)) hmem

private theorem int_exists_epiReach_tendsto {K : intEpiSpace} {Kj : ℕ → intEpiSpace}
    (hK : Tendsto Kj atTop (𝓝 K)) {p : ℝ × ℝ × ℝ}
    (hp : intEpiReach K p.1 p.2.1 p.2.2) :
    ∃ pj : ℕ → ℝ × ℝ × ℝ, Tendsto pj atTop (𝓝 p) ∧
      ∀ᶠ j in atTop, intEpiReach (Kj j) (pj j).1 (pj j).2.1 (pj j).2.2 := by
  let c : ℝ × ℝ × ℝ → OnePoint (ℝ × ℝ × ℝ) := (↑)
  let : MetricSpace (OnePoint (ℝ × ℝ × ℝ)) := metrizableSpaceMetric _
  choose q hq hmin using fun j => (Kj j).isCompact.exists_isMinOn (Kj j).nonempty
    (continuous_id.dist continuous_const : Continuous (fun a => dist a (c p))).continuousOn
  have hlim : Tendsto q atTop (𝓝 (c p)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hopen := NonemptyCompacts.isOpen_inter_nonempty_of_isOpen
      (Metric.isOpen_ball : IsOpen (Metric.ball (c p) ε))
    have hhit := hK.eventually (hopen.eventually_mem
      (show ((K : Set _) ∩ Metric.ball (c p) ε).Nonempty from
        ⟨c p, hp, Metric.mem_ball_self hε⟩))
    filter_upwards [hhit] with j hj
    obtain ⟨a, ha, hball⟩ := hj
    exact (hmin j ha).trans_lt (Metric.mem_ball.mp hball)
  let pj : ℕ → ℝ × ℝ × ℝ := fun j => OnePoint.rec p id (q j)
  have heq : (c ∘ pj) =ᶠ[atTop] q := by
    filter_upwards [hlim.eventually (OnePoint.isOpen_range_coe.eventually_mem
      (mem_range_self p))] with j hj
    obtain ⟨a, ha⟩ := hj
    change c (OnePoint.rec p id (q j)) = q j
    rw [← ha]
    rfl
  refine ⟨pj, OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr
    (hlim.congr' heq.symm), ?_⟩
  filter_upwards [heq] with j hj
  change c (pj j) ∈ (Kj j : Set _)
  change c (pj j) = q j at hj
  rw [hj]
  exact hq j

private theorem int_eventually_epiReach_lower {K : intEpiSpace} {Kj : ℕ → intEpiSpace}
    (hK : Tendsto Kj atTop (𝓝 K)) {b A : ℝ}
    (hlower : ∀ u v z : ℝ, |u| ≤ b → |v| ≤ b → intEpiReach K u v z → A ≤ z)
    (hup : ∀ j u v z z', intEpiReach (Kj j) u v z → z ≤ z' → intEpiReach (Kj j) u v z') :
    ∀ᶠ j in atTop, ∀ u v z : ℝ, |u| ≤ b → |v| ≤ b → intEpiReach (Kj j) u v z →
      A - 1 ≤ z := by
  let U : Set (ℝ × ℝ × ℝ) := Icc (-b) b ×ˢ (Icc (-b) b ×ˢ {A - 1})
  have hU : IsCompact U := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  have hmiss : K ∈ intMiss U := by
    rintro ⟨u, v, z⟩ ⟨hu, hv, hz⟩ hr
    have hAz := hlower u v z (abs_le.mpr hu) (abs_le.mpr hv) hr
    have hz' : z = A - 1 := hz
    linarith
  filter_upwards [hK.eventually ((int_isOpen_miss hU).eventually_mem hmiss)] with j hj
  intro u v z hu hv hr
  by_contra! hlt
  exact hj (u, v, A - 1) ⟨abs_le.mp hu, abs_le.mp hv, rfl⟩ (hup j u v z _ hr hlt.le)

private theorem int_eventually_abs_le_of_tendsto {f : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hab : |a| < b) : ∀ᶠ j in atTop, |f j| ≤ b :=
  ((hf.abs).eventually_lt_const hab).mono fun _ hj => hj.le

theorem int_epigraph_monge_of_grid_limit {K : intEpiSpace} {Kj : ℕ → intEpiSpace}
    (hK : Tendsto Kj atTop (𝓝 K))
    (hMonge : ∀ j, intEpiMonge (Kj j))
    (hlower : ∀ b : ℝ, 0 < b → ∃ A : ℝ, ∀ u v z : ℝ,
      |u| ≤ b → |v| ≤ b → intEpiReach K u v z → A ≤ z)
    (hup : ∀ j u v z z', intEpiReach (Kj j) u v z → z ≤ z' → intEpiReach (Kj j) u v z') :
    intEpiMonge K := by
  intro x x' y y' z z' hx hy hz hz'
  obtain ⟨p, hp, hpm⟩ := int_exists_epiReach_tendsto hK (p := (x, y', z)) hz
  obtain ⟨q, hq, hqm⟩ := int_exists_epiReach_tendsto hK (p := (x', y, z')) hz'
  have hpx : Tendsto (fun j => (p j).1) atTop (𝓝 x) := hp.fst_nhds
  have hpy : Tendsto (fun j => (p j).2.1) atTop (𝓝 y') := hp.snd_nhds.fst_nhds
  have hpz : Tendsto (fun j => (p j).2.2) atTop (𝓝 z) := hp.snd_nhds.snd_nhds
  have hqx : Tendsto (fun j => (q j).1) atTop (𝓝 x') := hq.fst_nhds
  have hqy : Tendsto (fun j => (q j).2.1) atTop (𝓝 y) := hq.snd_nhds.fst_nhds
  have hqz : Tendsto (fun j => (q j).2.2) atTop (𝓝 z') := hq.snd_nhds.snd_nhds
  let b := |x| + |x'| + |y| + |y'| + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hxB : |x| < b := by dsimp [b]; linarith [abs_nonneg x', abs_nonneg y, abs_nonneg y']
  have hx'B : |x'| < b := by dsimp [b]; linarith [abs_nonneg x, abs_nonneg y, abs_nonneg y']
  have hyB : |y| < b := by dsimp [b]; linarith [abs_nonneg x, abs_nonneg x', abs_nonneg y']
  have hy'B : |y'| < b := by dsimp [b]; linarith [abs_nonneg x, abs_nonneg x', abs_nonneg y]
  obtain ⟨A, hA⟩ := hlower b hb
  let s : ℕ → ℝ := fun j => (p j).2.2 + (q j).2.2
  have hs : Tendsto s atTop (𝓝 (z + z')) := hpz.add hqz
  let J := Icc (A - 1) (z + z' + 1 - (A - 1))
  have hex : ∀ᶠ j in atTop, ∃ w ∈ J ×ˢ J,
      intEpiReach (Kj j) (p j).1 (q j).2.1 w.1 ∧
      intEpiReach (Kj j) (q j).1 (p j).2.1 w.2 ∧ w.1 + w.2 ≤ s j := by
    filter_upwards [hpm, hqm, hpx.eventually_lt hqx hx, hqy.eventually_lt hpy hy,
      int_eventually_abs_le_of_tendsto hpx hxB, int_eventually_abs_le_of_tendsto hqx hx'B,
      int_eventually_abs_le_of_tendsto hqy hyB, int_eventually_abs_le_of_tendsto hpy hy'B,
      int_eventually_epiReach_lower hK hA hup, hs.eventually_lt_const (lt_add_one (z + z'))]
        with j hpj hqj hxj hyj hpxj hqxj hqyj hpyj hlow hsj
    obtain ⟨a, a', ha, ha', hsum⟩ := hMonge j _ _ _ _ _ _ hxj hyj hpj hqj
    have hla := hlow _ _ _ hpxj hqyj ha
    have hla' := hlow _ _ _ hqxj hpyj ha'
    refine ⟨(a, a'), ⟨⟨hla, ?_⟩, ⟨hla', ?_⟩⟩, ha, ha', hsum⟩ <;> dsimp [J] <;> linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hex
  choose w hw hwa hwa' hws using fun j : ℕ => hN (N + j) (Nat.le_add_right N j)
  obtain ⟨a, _, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hw
  let i : ℕ → ℕ := fun j => N + φ j
  have hi : Tendsto i atTop atTop :=
    (show StrictMono i from fun _ _ h => Nat.add_lt_add_left (hφ h) N).tendsto_atTop
  refine ⟨a.1, a.2, ?_, ?_, ?_⟩
  · exact int_epiReach_of_tendsto (hK.comp hi)
      ((hpx.comp hi).prodMk_nhds ((hqy.comp hi).prodMk_nhds hlim.fst_nhds))
      (Eventually.of_forall fun j => hwa (φ j))
  · exact int_epiReach_of_tendsto (hK.comp hi)
      ((hqx.comp hi).prodMk_nhds ((hpy.comp hi).prodMk_nhds hlim.snd_nhds))
      (Eventually.of_forall fun j => hwa' (φ j))
  · exact le_of_tendsto_of_tendsto (hlim.fst_nhds.add hlim.snd_nhds) (hs.comp hi)
      (Eventually.of_forall fun j => hws (φ j))

end FPPLattice
