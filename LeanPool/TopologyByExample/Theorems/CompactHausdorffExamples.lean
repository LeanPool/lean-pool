/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.TietzeExtension
import LeanPool.TopologyByExample.Spaces.CantorSet
import LeanPool.TopologyByExample.Spaces.Circle
public import LeanPool.TopologyByExample.Spaces.CompactUncountableStar
public import LeanPool.TopologyByExample.Spaces.ConcentricCircles
public import LeanPool.TopologyByExample.Spaces.ContinuumCube
import LeanPool.TopologyByExample.Spaces.LongCircle
import LeanPool.TopologyByExample.Spaces.LongRay
public import LeanPool.TopologyByExample.Spaces.OmegaOne
import LeanPool.TopologyByExample.Spaces.OmegaOnePlusOne
public import LeanPool.TopologyByExample.Spaces.OmegaOnePlusOnePlusReverseOmega
import LeanPool.TopologyByExample.Spaces.StoneCechNaturals
import LeanPool.TopologyByExample.Spaces.StoneCechRemainder
import LeanPool.TopologyByExample.Spaces.TychonoffPlank
public import LeanPool.TopologyByExample.Spaces.UncountablePetalBouquet
import LeanPool.TopologyByExample.Spaces.UnitInterval
import LeanPool.TopologyByExample.Theorems.BiconnectedBridgeParacompact
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffTransfers
import LeanPool.TopologyByExample.Theorems.FortSpaces

/-!
# Evaluations of Compact Hausdorff spaces on the study properties

This file establishes the study properties for the core compact Hausdorff spaces in the library:

* `onePoint_not_hereditarilyParacompact_of_not_paracompact`: transfer showing that a one-point
  compactification of a non-paracompact space is not hereditarily paracompact.
* `unitInterval_linearlyOrderable`, `circle_not_linearlyOrderable`: orderability of `[0, 1]` and
  `S¹`.
* `fort_eberleinCompact`, `fort_hereditarilyParacompact`: one-point compactification of any
  discrete space (in particular `fort-uncountable`).
* `continuumCube_dyadic`, `continuumCube_containsBetaNat`: `[0, 1]^𝔠`.
* `stoneCechRemainder_fSpace`, `stoneCechRemainder_weightAtMostContinuum`: `βℕ \ ℕ`.
* `omegaOnePlusOne_cardinalityAtMostContinuum`,
  `omegaOnePlusOnePlusReverseOmega_cardinalityAtMostContinuum`,
  `omegaOnePlusOnePlusReverseOmega_not_hereditarilyParacompact`,
  `tychonoffPlank_not_countablyTight`.
* `concentricCircles_eberleinCompact`, `concentricCircles_hereditarilyParacompact`,
  `concentricCircles_not_linearlyOrderable`.
* `compactUncountableStar_*` and `uncountablePetalBouquet_*`: Eberlein compactness, cardinality
  `≤ 𝔠`, failure of ccc and first countability, and hereditary paracompactness.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology Cardinal TopologicalSpace Function OnePoint

namespace TopologyByExample.CompactHausdorff

universe u

/-! ### Helper for `not_countable_real` and `OnePoint` embeddings -/

private theorem not_countable_real : ¬Countable ℝ := fun _ ↦
  Cardinal.aleph0_lt_continuum.not_ge (Cardinal.mk_real ▸ Cardinal.mk_le_aleph0)

/-! ### One-point compactification transfer for hereditary paracompactness -/

/-- If `X` is not paracompact, then its one-point compactification `OnePoint X` is not
hereditarily paracompact (since `X` embeds into `OnePoint X`). -/
theorem onePoint_not_hereditarilyParacompact_of_not_paracompact
    {X : Type u} [TopologicalSpace X] (h : ¬ParacompactSpace X) :
    ¬HereditarilyParacompactSpace (OnePoint X) := fun ⟨hHP⟩ ↦ by
  have : ParacompactSpace (range (OnePoint.some : X → OnePoint X)) := hHP _
  let e : X ≃ₜ (range (OnePoint.some : X → OnePoint X)) :=
    (OnePoint.isOpenEmbedding_coe (X := X)).isEmbedding.toHomeomorph
  exact h ((Homeomorph.paracompactSpace_iff e).2 inferInstance)

/-- Characterization of open sets in `WithTop ℕ` with its order topology. -/
private theorem isOpen_withTopNat_iff (U : Set (WithTop ℕ)) :
    @IsOpen (WithTop ℕ) (Preorder.topology (WithTop ℕ)) U ↔
      (⊤ ∈ U → {n : ℕ | (n : WithTop ℕ) ∉ U}.Finite) := by
  let _ : TopologicalSpace (WithTop ℕ) := Preorder.topology (WithTop ℕ)
  have : OrderTopology (WithTop ℕ) := ⟨rfl⟩
  constructor
  · intro hUo htop
    have hnhds : U ∈ 𝓝 (⊤ : WithTop ℕ) := hUo.mem_nhds htop
    rw [nhds_top_order] at hnhds
    have hbas : (⨅ l ∈ (Iio (⊤ : WithTop ℕ)), 𝓟 (Ioi l)).HasBasis (· ∈ Iio (⊤ : WithTop ℕ)) Ioi :=
      Filter.hasBasis_biInf_principal
        (fun a ha b hb ↦ ⟨max a b, mem_Iio.2 (max_lt (mem_Iio.1 ha) (mem_Iio.1 hb)),
          Ioi_subset_Ioi le_sup_left, Ioi_subset_Ioi le_sup_right⟩)
        ⟨((0 : ℕ) : WithTop ℕ), mem_Iio.2 (WithTop.coe_lt_top 0)⟩
    obtain ⟨a, ha_lt, ha_sub⟩ := hbas.mem_iff.1 hnhds
    rcases a with _ | N
    · exact False.elim (lt_irrefl (⊤ : WithTop ℕ) ha_lt)
    · refine (finite_Iic N).subset fun n hn ↦ ?_
      change n ≤ N
      by_contra hgt
      have hlt : ((N : ℕ) : WithTop ℕ) < (n : WithTop ℕ) :=
        WithTop.coe_lt_coe.2 (lt_of_not_ge hgt)
      exact hn (ha_sub hlt)
  · intro hfin
    rw [isOpen_iff_forall_mem_open]
    intro x hxU
    cases x with
    | top =>
      let F : Set ℕ := {n : ℕ | (n : WithTop ℕ) ∉ U}
      have hFfin : F.Finite := hfin hxU
      let N : ℕ := hFfin.toFinset.sup id
      refine ⟨Ioi (N : WithTop ℕ), ?_, isOpen_Ioi, WithTop.coe_lt_top N⟩
      intro y hy
      cases y with
      | top => exact hxU
      | coe m =>
        have hlt : N < m := WithTop.coe_lt_coe.1 hy
        by_contra hm
        have hle : m ≤ N := Finset.le_sup (f := id) (hFfin.mem_toFinset.2 hm)
        exact not_lt_of_ge hle hlt
    | coe n =>
      cases n with
      | zero =>
        refine ⟨Iio ((1 : ℕ) : WithTop ℕ), ?_, isOpen_Iio, WithTop.coe_lt_coe.2 Nat.zero_lt_one⟩
        intro y hy
        cases y with
        | top => exact False.elim ((WithTop.coe_lt_top 1).not_gt hy)
        | coe m =>
          have hm : m = 0 := Nat.lt_one_iff.1 (WithTop.coe_lt_coe.1 hy)
          subst hm
          exact hxU
      | succ k =>
        refine ⟨Ioo ((k : ℕ) : WithTop ℕ) ((k + 2 : ℕ) : WithTop ℕ), ?_, isOpen_Ioo,
          ⟨WithTop.coe_lt_coe.2 (Nat.lt_succ_self k),
            WithTop.coe_lt_coe.2 (Nat.lt_succ_self (k + 1))⟩⟩
        intro y hy
        cases y with
        | top => exact False.elim ((WithTop.coe_lt_top (k + 2)).not_gt hy.2)
        | coe m =>
          have h1 : k < m := WithTop.coe_lt_coe.1 hy.1
          have h2 : m < k + 2 := WithTop.coe_lt_coe.1 hy.2
          have hm : m = k + 1 := by omega
          subst hm
          exact hxU

/-- The one-point compactification of a countable discrete space is linearly orderable. -/
theorem onePoint_countable_discrete_linearlyOrderable
    {X : Type u} [TopologicalSpace X] [Countable X] [DiscreteTopology X] :
    ∃ o : LinearOrder (OnePoint X), @OrderTopology (OnePoint X) _ o.toPreorder := by
  by_cases hfin : Finite X
  · have : Finite (OnePoint X) := inferInstanceAs (Finite (Option X))
    have : T1Space (OnePoint X) := inferInstance
    exact finite_t1_linearlyOrderable
  · have : Infinite X := not_finite_iff_infinite.1 hfin
    have hcard : #X = #(ULift.{u} ℕ) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
      exact le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk X)
    obtain ⟨eU⟩ := Cardinal.eq.1 hcard
    let eX : X ≃ ℕ := eU.trans Equiv.ulift
    let _ : TopologicalSpace (WithTop ℕ) := Preorder.topology (WithTop ℕ)
    have : OrderTopology (WithTop ℕ) := ⟨rfl⟩
    let e : OnePoint X ≃ₜ WithTop ℕ :=
      { toFun := fun z ↦ match z with
          | ∞ => ⊤
          | OnePoint.some x => (eX x : WithTop ℕ)
        invFun := fun w ↦ match w with
          | ⊤ => ∞
          | (n : ℕ) => OnePoint.some (eX.symm n)
        left_inv := fun z ↦ by
          cases z with
          | infty => rfl
          | coe x => simp [eX.symm_apply_apply]
        right_inv := fun w ↦ by
          cases w with
          | top => rfl
          | coe n => simp [eX.apply_symm_apply]
        continuous_toFun := by
          rw [continuous_def]
          intro U hUo
          have hUfin : ⊤ ∈ U → {n : ℕ | (n : WithTop ℕ) ∉ U}.Finite :=
            (isOpen_withTopNat_iff U).1 hUo
          by_cases htop : ⊤ ∈ U
          · rw [OnePoint.isOpen_iff_of_mem (show ∞ ∈ (fun z ↦ match z with
                | ∞ => ⊤ | OnePoint.some x => (eX x : WithTop ℕ)) ⁻¹' U from htop)]
            refine ⟨isClosed_discrete _, ?_⟩
            have hfin' : ((OnePoint.some ⁻¹' (fun z ↦ match z with
                | ∞ => ⊤ | OnePoint.some x => (eX x : WithTop ℕ)) ⁻¹' U)ᶜ : Set X).Finite := by
              have heq : (OnePoint.some ⁻¹' (fun z ↦ match z with
                  | ∞ => ⊤ | OnePoint.some x => (eX x : WithTop ℕ)) ⁻¹' U)ᶜ =
                  eX.symm '' {n : ℕ | (n : WithTop ℕ) ∉ U} := by
                ext x
                simp only [mem_compl_iff, mem_preimage, mem_image, mem_ofPred_eq]
                constructor
                · intro hx; exact ⟨eX x, hx, eX.symm_apply_apply x⟩
                · rintro ⟨n, hn, rfl⟩; simpa [eX.apply_symm_apply] using hn
              rw [heq]
              exact (hUfin htop).image _
            exact hfin'.isCompact
          · rw [OnePoint.isOpen_iff_of_notMem (show ∞ ∉ (fun z ↦ match z with
                | ∞ => ⊤ | OnePoint.some x => (eX x : WithTop ℕ)) ⁻¹' U from htop)]
            exact isOpen_discrete _
        continuous_invFun := by
          rw [continuous_def]
          intro V hVo
          rw [isOpen_withTopNat_iff]
          intro hinf
          have hinf' : ∞ ∈ V := hinf
          have hcomp : IsCompact (OnePoint.some ⁻¹' V)ᶜ :=
            ((OnePoint.isOpen_iff_of_mem hinf').1 hVo).2
          have hfinX : ((OnePoint.some ⁻¹' V)ᶜ : Set X).Finite := hcomp.finite_of_discrete
          have heq : {n : ℕ | (n : WithTop ℕ) ∉ (fun w ↦ match w with
              | ⊤ => ∞ | (n : ℕ) => OnePoint.some (eX.symm n)) ⁻¹' V} =
              eX '' (OnePoint.some ⁻¹' V)ᶜ := by
            ext n
            simp only [mem_ofPred_eq, mem_preimage, mem_image, mem_compl_iff]
            constructor
            · intro hn; exact ⟨eX.symm n, hn, eX.apply_symm_apply n⟩
            · rintro ⟨x, hx, rfl⟩; simpa [eX.symm_apply_apply] using hx
          rw [heq]
          exact hfinX.image _ }
    exact (Homeomorph.linearlyOrderable_iff e).2 ⟨inferInstance, inferInstance⟩

/-! ### Unit interval, Cantor set, and Circle -/

/-- The unit interval `[0, 1]` is linearly orderable. -/
theorem unitInterval_linearlyOrderable :
    ∃ o : LinearOrder unitInterval, @OrderTopology unitInterval _ o.toPreorder :=
  ⟨inferInstance, inferInstance⟩

/-- If a space contains a connected subspace `C` with at least three points such that `C \ {b}`
is connected for every `b ∈ C`, then the space is not linearly orderable. -/
theorem not_linearlyOrderable_of_connected_no_cutPoint {X : Type u} [TopologicalSpace X]
    {C : Set X} {a b c : X} (haC : a ∈ C) (hbC : b ∈ C) (hcC : c ∈ C)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hcut : ∀ p ∈ C, IsPreconnected (C \ {p})) :
    ¬∃ o : LinearOrder X, letI := o; OrderTopology X := by
  rintro ⟨o, hOrd⟩
  let _ : LinearOrder X := o
  have : OrderTopology X := hOrd
  have hmid : ∃ l m r, l ∈ C ∧ m ∈ C ∧ r ∈ C ∧ l < m ∧ m < r := by
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3
    · exact ⟨a, b, c, haC, hbC, hcC, h1, h2⟩
    · exact False.elim (lt_asymm (h1.trans h2) h3)
    · exact ⟨a, c, b, haC, hcC, hbC, h3, h2⟩
    · exact ⟨c, a, b, hcC, haC, hbC, h3, h1⟩
    · exact ⟨b, a, c, hbC, haC, hcC, h1, h3⟩
    · exact ⟨b, c, a, hbC, hcC, haC, h2, h3⟩
    · exact False.elim (lt_asymm (h2.trans h1) h3)
    · exact ⟨c, b, a, hcC, hbC, haC, h2, h1⟩
  obtain ⟨l, m, r, hlC, hmC, hrC, hlm, hmr⟩ := hmid
  have hconn := hcut m hmC
  have hcov : C \ {m} ⊆ Iio m ∪ Ioi m := fun x hx ↦
    lt_or_gt_of_ne (by simpa only [Set.mem_sdiff, mem_singleton_iff] using hx.2)
  have hne1 : ((C \ {m}) ∩ Iio m).Nonempty := ⟨l, ⟨hlC, ne_of_lt hlm⟩, hlm⟩
  have hne2 : ((C \ {m}) ∩ Ioi m).Nonempty := ⟨r, ⟨hrC, ne_of_gt hmr⟩, hmr⟩
  obtain ⟨x, _, hlt, hgt⟩ := hconn (Iio m) (Ioi m) isOpen_Iio isOpen_Ioi hcov hne1 hne2
  exact lt_asymm hlt hgt

/-- Helper: `Circle.exp x = Circle.exp y` implies `∃ k : ℤ, x - y = k * (2 * π)`. -/
private theorem circle_exp_eq_iff (x y : ℝ) :
    Circle.exp x = Circle.exp y ↔ ∃ k : ℤ, x = y + (k : ℝ) * (2 * Real.pi) := by
  constructor
  · intro h
    have h1 : Complex.exp (x * Complex.I) = Complex.exp (y * Complex.I) := congrArg Subtype.val h
    rw [Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    have him' : x = y + (k : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im] using him
    exact him'
  · rintro ⟨k, rfl⟩
    apply Subtype.ext
    change Complex.exp (((y + (k : ℝ) * (2 * Real.pi)) : ℝ) * Complex.I) =
      Complex.exp (y * Complex.I)
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨k, ?_⟩
    push_cast
    ring

/-- Removing any point from `Circle` leaves a connected subspace. -/
private theorem isPreconnected_circle_sdiff_singleton (p : Circle) :
    IsPreconnected ((Set.univ : Set Circle) \ {p}) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective p
  let f : Set.Ioo (θ : ℝ) (θ + 2 * Real.pi) → Circle := fun t ↦ Circle.exp t.val
  have hf_cont : Continuous f := Circle.exp.continuous.comp continuous_subtype_val
  have hf_range : range f = (Set.univ : Set Circle) \ {Circle.exp θ} := by
    ext z
    constructor
    · rintro ⟨⟨t, ht1, ht2⟩, rfl⟩
      refine ⟨trivial, fun h ↦ ?_⟩
      obtain ⟨k, hk⟩ := (circle_exp_eq_iff t θ).1 h
      have hpos : (0 : ℝ) < (k : ℝ) * (2 * Real.pi) := by linarith
      have hlt : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
      have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have hk1 : (0 : ℤ) < k := Int.cast_pos.1 hk_pos
      have hk2 : k < (1 : ℤ) := Int.cast_lt.1 (by simpa using hk_lt)
      omega
    · rintro ⟨_, hne⟩
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective z
      let k : ℤ := Int.floor ((φ - θ) / (2 * Real.pi))
      let t : ℝ := φ - (k : ℝ) * (2 * Real.pi)
      have hpi2 : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
      have hfloor_le : (k : ℝ) ≤ (φ - θ) / (2 * Real.pi) := Int.floor_le _
      have hlt_floor : (φ - θ) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have ht_ge : θ ≤ t := by
        have := (le_div_iff₀ hpi2).1 hfloor_le
        linarith
      have ht_lt : t < θ + 2 * Real.pi := by
        have := (div_lt_iff₀ hpi2).1 hlt_floor
        linarith
      have hexp : Circle.exp t = Circle.exp φ :=
        (circle_exp_eq_iff t φ).2 ⟨-k, by push_cast; ring⟩
      have ht_gt : θ < t := by
        refine lt_of_le_of_ne ht_ge fun heq ↦ hne ?_
        change Circle.exp φ = Circle.exp θ
        rw [← hexp, ← heq]
      exact ⟨⟨t, ht_gt, ht_lt⟩, hexp⟩
  rw [← hf_range]
  have hIoo_conn : IsPreconnected (Set.Ioo (θ : ℝ) (θ + 2 * Real.pi)) := isPreconnected_Ioo
  have : PreconnectedSpace (Set.Ioo (θ : ℝ) (θ + 2 * Real.pi)) :=
    Subtype.preconnectedSpace hIoo_conn
  have hImg := (isPreconnected_univ (α := Set.Ioo (θ : ℝ) (θ + 2 * Real.pi))).image
    f hf_cont.continuousOn
  rw [image_univ] at hImg
  exact hImg

private theorem circle_three_distinct :
    Circle.exp 0 ≠ Circle.exp (2 * Real.pi / 3) ∧
    Circle.exp (2 * Real.pi / 3) ≠ Circle.exp (4 * Real.pi / 3) ∧
    Circle.exp 0 ≠ Circle.exp (4 * Real.pi / 3) := by
  have hne : ∀ a b : ℝ, 0 < b - a → b - a < 2 * Real.pi → Circle.exp a ≠ Circle.exp b := by
    intro a b h1 h2 h
    obtain ⟨k, hk⟩ := (circle_exp_eq_iff a b).1 h
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hk1 : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have hk2 : (k : ℝ) < 0 := by nlinarith
    have h1' : (-1 : ℤ) < k := by exact_mod_cast hk1
    have h2' : k < (0 : ℤ) := by exact_mod_cast hk2
    omega
  exact ⟨hne _ _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    hne _ _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    hne _ _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])⟩

/-- The circle `S¹` is not linearly orderable. -/
theorem circle_not_linearlyOrderable :
    ¬∃ o : LinearOrder Circle, letI := o; OrderTopology Circle := by
  obtain ⟨h1, h2, h3⟩ := circle_three_distinct
  exact not_linearlyOrderable_of_connected_no_cutPoint (C := Set.univ)
    trivial trivial trivial h1 h2 h3 (fun p _ ↦ isPreconnected_circle_sdiff_singleton p)

/-! ### Fort spaces (`OnePoint` of any discrete space, including `fort-uncountable`) -/

/-- The one-point compactification of any discrete space is Eberlein compact (embedding into
`c₀(X)` via `some x ↦ e_x`, `∞ ↦ 0`). -/
theorem fort_eberleinCompact {X : Type u} [TopologicalSpace X] [DiscreteTopology X] :
    EberleinCompactSpace (OnePoint X) := by
  classical
  have : CompactSpace (OnePoint X) := inferInstance
  have : T2Space (OnePoint X) := inferInstance
  let e : OnePoint X → (X → ℝ) := fun z x ↦ match z with
    | OnePoint.infty => 0
    | OnePoint.some a => if a = x then 1 else 0
  have he_cont : Continuous e := by
    refine continuous_pi fun x ↦ ?_
    rw [continuous_iff_continuousAt]
    rintro (_ | a)
    · have hopen : IsOpen ({OnePoint.some x}ᶜ : Set (OnePoint X)) :=
        isClosed_singleton.isOpen_compl
      have hinf : (OnePoint.infty : OnePoint X) ∈ ({OnePoint.some x}ᶜ : Set (OnePoint X)) :=
        fun h ↦ OnePoint.coe_ne_infty x h.symm
      have hev : (fun z ↦ e z x) =ᶠ[𝓝 (OnePoint.infty : OnePoint X)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hinf] with z hz
        cases z with
        | infty => rfl
        | coe b =>
          have hbx : b ≠ x := fun h ↦ hz (congrArg OnePoint.some h)
          simp only [e, hbx, ite_false]
      exact continuousAt_const.congr hev.symm
    · have hopen : IsOpen ({OnePoint.some a} : Set (OnePoint X)) := by
        have h1 := OnePoint.isOpenEmbedding_coe.isOpenMap ({a} : Set X) (isOpen_discrete {a})
        simpa only [image_singleton] using h1
      have hev : (fun z ↦ e z x) =ᶠ[𝓝 (OnePoint.some a)] fun _ ↦ e (OnePoint.some a) x := by
        filter_upwards [hopen.mem_nhds rfl] with z hz
        rw [mem_singleton_iff.1 hz]
      exact continuousAt_const.congr hev.symm
  have he_inj : Injective e := by
    rintro (_ | a) (_ | b) h
    · rfl
    · have := congrFun h b
      simp only [e, ite_true] at this
      exact False.elim (zero_ne_one this)
    · have := congrFun h a
      simp only [e, ite_true] at this
      exact False.elim (one_ne_zero this)
    · by_contra hne
      have hab : a ≠ b := fun h' ↦ hne (congrArg OnePoint.some h')
      have := congrFun h a
      simp only [e, ite_true, hab.symm, ite_false] at this
      exact one_ne_zero this
  have hc0 : ∀ (z : OnePoint X) (ε : ℝ), 0 < ε → {x | ε ≤ |e z x|}.Finite := by
    rintro (_ | a) ε hε
    · refine finite_empty.subset fun x hx ↦ ?_
      have : ε ≤ |(0 : ℝ)| := hx
      rw [abs_zero] at this
      exact False.elim (not_lt_of_ge this hε)
    · refine (finite_singleton a).subset fun x hx ↦ ?_
      by_contra hne
      have hax : a ≠ x := Ne.symm hne
      have : ε ≤ |(0 : ℝ)| := by simpa only [mem_ofPred_eq, e, hax, ite_false] using hx
      rw [abs_zero] at this
      exact not_lt_of_ge this hε
  exact ⟨⟨inferInstance, inferInstance, X, e,
    (he_cont.isClosedEmbedding he_inj).isEmbedding, hc0⟩⟩

/-- The one-point compactification of any discrete space is hereditarily paracompact: every
subspace is either discrete (if it omits `∞`) or compact (if it contains `∞`). -/
theorem fort_hereditarilyParacompact {X : Type u} [TopologicalSpace X] [DiscreteTopology X] :
    HereditarilyParacompactSpace (OnePoint X) := ⟨fun S ↦ by
  classical
  by_cases hinf : (OnePoint.infty : OnePoint X) ∈ S
  · have hcomp : IsCompact S := by
      rw [isCompact_iff_finite_subcover]
      intro ι U hUo hUcov
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hUcov hinf)
      have hfin : (S \ U i₀).Finite := by
        have hKc : IsCompact ((OnePoint.some : X → OnePoint X) ⁻¹' (U i₀)ᶜ) :=
          ((OnePoint.isOpen_iff_of_mem hi₀).1 (hUo i₀)).2
        have hfin_pre : ((OnePoint.some : X → OnePoint X) ⁻¹' (U i₀)ᶜ).Finite :=
          hKc.finite_of_discrete
        refine (hfin_pre.image OnePoint.some).subset ?_
        rintro (_ | a) ⟨_, haU⟩
        · exact False.elim (haU hi₀)
        · exact ⟨a, haU, rfl⟩
      have hcov_rem : ∀ x ∈ S \ U i₀, ∃ i, x ∈ U i := fun x hx ↦ mem_iUnion.1 (hUcov hx.1)
      choose idx hidx using hcov_rem
      let F : Finset ι := insert i₀ (hfin.toFinset.attach.image fun x ↦
        idx x.val (hfin.mem_toFinset.1 x.property))
      refine ⟨F, fun x hxS ↦ ?_⟩
      by_cases hx0 : x ∈ U i₀
      · exact mem_iUnion₂.2 ⟨i₀, Finset.mem_insert_self _ _, hx0⟩
      · have hxm : x ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨hxS, hx0⟩
        exact mem_iUnion₂.2 ⟨idx x ⟨hxS, hx0⟩,
          Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨x, hxm⟩, Finset.mem_attach _ _, rfl⟩),
          hidx x ⟨hxS, hx0⟩⟩
    have : CompactSpace S := isCompact_iff_compactSpace.1 hcomp
    infer_instance
  · have hdiscS : DiscreteTopology S := by
      rw [discreteTopology_iff_isOpen_singleton]
      rintro ⟨_ | a, haS⟩
      · exact False.elim (hinf haS)
      · rw [isOpen_induced_iff]
        refine ⟨{OnePoint.some a}, ?_, ?_⟩
        · have h1 := OnePoint.isOpenEmbedding_coe.isOpenMap ({a} : Set X) (isOpen_discrete {a})
          simpa only [image_singleton] using h1
        · ext ⟨z, hz⟩
          change z ∈ ({OnePoint.some a} : Set (OnePoint X)) ↔
            (⟨z, hz⟩ : S) ∈ ({⟨OnePoint.some a, haS⟩} : Set S)
          simp only [mem_singleton_iff, Subtype.ext_iff]
    refine paracompactSpace_iff_sets.2 fun U _ hUcov ↦ ?_
    refine ⟨(fun s : S ↦ {s}) '' Set.univ,
      by rintro _ ⟨s, _, rfl⟩; exact isOpen_discrete _,
      by ext s; exact ⟨fun _ ↦ trivial, fun _ ↦ mem_sUnion.2 ⟨{s}, ⟨s, trivial, rfl⟩, rfl⟩⟩,
      fun s ↦ ⟨{s}, (isOpen_discrete _).mem_nhds rfl,
        ((Set.finite_singleton ({s} : Set S)).preimage Subtype.val_injective.injOn).subset
          fun ⟨v, t, _, hvt⟩ ⟨x, hxv, hxs⟩ ↦ by
            have hv' : {t} = v := hvt
            have hxv' : x ∈ v := hxv
            rw [← hv'] at hxv'
            have hts : t = s := (mem_singleton_iff.1 hxv').symm.trans (mem_singleton_iff.1 hxs)
            change v = {s}
            rw [← hv', hts]⟩,
      by
        rintro _ ⟨s, _, rfl⟩
        have hs : s ∈ ⋃₀ U := by rw [hUcov]; trivial
        obtain ⟨u, huU, hsu⟩ := mem_sUnion.1 hs
        exact ⟨u, huU, singleton_subset_iff.2 hsu⟩⟩⟩

/-! ### Continuum cube (`[0, 1]^𝔠`) -/

/-- The continuum cube `[0, 1]^𝔠` is dyadic. -/
theorem continuumCube_dyadic : DyadicSpace ContinuumCube := by
  have hI : DyadicSpace unitInterval := compact_metrizable_dyadic
  obtain ⟨_, _, hdyad⟩ := hI.out
  rcases hdyad with hemp | ⟨ι, g, hg_cont, hg_surj⟩
  · exact False.elim (hemp.false 0)
  let f : ((unitInterval × ι) → Bool) → ContinuumCube := fun h t ↦ g (fun i ↦ h (t, i))
  have hf_cont : Continuous f :=
    continuous_pi fun t ↦ hg_cont.comp (continuous_pi fun i ↦ continuous_apply (t, i))
  have hf_surj : Surjective f := fun φ ↦ by
    choose ψ hψ using fun t : unitInterval ↦ hg_surj (φ t)
    exact ⟨fun p ↦ ψ p.fst p.snd, funext hψ⟩
  exact ⟨⟨inferInstance, inferInstance, Or.inr ⟨unitInterval × ι, f, hf_cont, hf_surj⟩⟩⟩

/-- The continuum cube `[0, 1]^𝔠` contains a copy of `βℕ`. -/
theorem continuumCube_containsBetaNat : ContainsBetaNat ContinuumCube := by
  classical
  have hcard : #(Set ℕ) = #unitInterval := by
    rw [Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0, mk_unitInterval]
  obtain ⟨eIdx⟩ := Cardinal.eq.1 hcard
  let emb : Ultrafilter ℕ → ContinuumCube :=
    fun u t ↦ if eIdx.symm t ∈ u then (1 : unitInterval) else 0
  have hemb_cont : Continuous emb := by
    refine continuous_pi fun t ↦ ?_
    let S : Set ℕ := eIdx.symm t
    have hclopen : IsClopen {u : Ultrafilter ℕ | S ∈ u} :=
      ⟨ultrafilter_isClosed_basic S, ultrafilter_isOpen_basic S⟩
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : S ∈ u
    · have hev : (fun v ↦ emb v t) =ᶠ[𝓝 u] fun _ ↦ (1 : unitInterval) := by
        filter_upwards [hclopen.isOpen.mem_nhds hu] with v hv
        simp only [emb, S, hv, ite_true]
      exact continuousAt_const.congr hev.symm
    · have hev : (fun v ↦ emb v t) =ᶠ[𝓝 u] fun _ ↦ (0 : unitInterval) := by
        filter_upwards [hclopen.isClosed.isOpen_compl.mem_nhds hu] with v hv
        have hv' : eIdx.symm t ∉ v := hv
        simp only [emb, hv', ite_false]
      exact continuousAt_const.congr hev.symm
  have hemb_inj : Injective emb := by
    intro u v huv
    apply Ultrafilter.coe_injective
    ext S
    have hval := congrFun huv (eIdx S)
    simp only [emb, Equiv.symm_apply_apply] at hval
    by_cases hu : S ∈ u <;> by_cases hv : S ∈ v
    · exact iff_of_true hu hv
    · simp only [hu, hv, ite_true, ite_false] at hval
      exact False.elim (one_ne_zero (congrArg Subtype.val hval))
    · simp only [hu, hv, ite_true, ite_false] at hval
      exact False.elim (zero_ne_one (congrArg Subtype.val hval))
    · exact iff_of_false hu hv
  exact ⟨⟨emb, (hemb_cont.isClosedEmbedding hemb_inj).isEmbedding⟩⟩

/-! ### Stone–Čech remainder `βℕ \ ℕ` -/

/-- Every closed subspace of a normal F-space is an F-space (by Tietze extension of `|f| - |g|`). -/
theorem closed_fSpace_of_normal_fSpace {X : Type u} [TopologicalSpace X] [NormalSpace X]
    [FSpace X] {F : Set X} (hFc : IsClosed F) : FSpace F := ⟨fun f g hdisj ↦ by
  let h : C(F, ℝ) := ⟨fun x ↦ |f x| - |g x|, f.continuous.abs.sub g.continuous.abs⟩
  obtain ⟨H, _, hHext⟩ := h.exists_restrict_eq_forall_mem_of_closed (t := Set.univ)
    (fun _ ↦ trivial) ⟨0, trivial⟩ hFc
  let Fext : C(X, ℝ) := ⟨fun x ↦ max (H x) 0, H.continuous.max continuous_const⟩
  let Gext : C(X, ℝ) := ⟨fun x ↦ max (-H x) 0, H.continuous.neg.max continuous_const⟩
  have hdisj_ext : Disjoint {x : X | Fext x ≠ 0} {x : X | Gext x ≠ 0} := by
    rw [disjoint_left]
    intro x hxF hxG
    have hpos : 0 < H x := by
      by_contra hle
      exact hxF (max_eq_right (not_lt.1 hle))
    have hneg : 0 < -H x := by
      by_contra hle
      exact hxG (max_eq_right (not_lt.1 hle))
    linarith
  have hcl_disj := FSpace.out Fext Gext hdisj_ext
  have hsubF : Subtype.val '' {x : F | f x ≠ 0} ⊆ {x : X | Fext x ≠ 0} := by
    rintro _ ⟨x, hfx, rfl⟩
    have hgx : g x = 0 := by
      by_contra hne
      exact (disjoint_left.1 hdisj) hfx hne
    have hHx : H x.val = |f x| := by
      have h1 : H x.val = h x := congrArg (fun φ : C(F, ℝ) ↦ φ x) hHext
      simpa only [h, ContinuousMap.coe_mk, hgx, abs_zero, sub_zero] using h1
    have hpos : 0 < H x.val := by rw [hHx]; exact abs_pos.2 hfx
    change max (H x.val) 0 ≠ 0
    rw [max_eq_left (le_of_lt hpos)]
    exact ne_of_gt hpos
  have hsubG : Subtype.val '' {x : F | g x ≠ 0} ⊆ {x : X | Gext x ≠ 0} := by
    rintro _ ⟨x, hgx, rfl⟩
    have hfx : f x = 0 := by
      by_contra hne
      exact (disjoint_left.1 hdisj) hne hgx
    have hHx : H x.val = -|g x| := by
      have h1 : H x.val = h x := congrArg (fun φ : C(F, ℝ) ↦ φ x) hHext
      simpa only [h, ContinuousMap.coe_mk, hfx, abs_zero, zero_sub] using h1
    have hpos : 0 < -H x.val := by rw [hHx, neg_neg]; exact abs_pos.2 hgx
    change max (-H x.val) 0 ≠ 0
    rw [max_eq_left (le_of_lt hpos)]
    exact ne_of_gt hpos
  rw [disjoint_left]
  intro x hx1 hx2
  have hsubInd : IsInducing (Subtype.val : F → X) := IsInducing.subtypeVal
  have hcl1 := hsubInd.closure_eq_preimage_closure_image (s := {z : F | f z ≠ 0})
  have hcl2 := hsubInd.closure_eq_preimage_closure_image (s := {z : F | g z ≠ 0})
  rw [hcl1] at hx1
  rw [hcl2] at hx2
  have h1 : x.val ∈ closure {y : X | Fext y ≠ 0} := closure_mono hsubF hx1
  have h2 : x.val ∈ closure {y : X | Gext y ≠ 0} := closure_mono hsubG hx2
  exact (disjoint_left.1 hcl_disj) h1 h2⟩

/-- `βℕ \ ℕ` is an F-space (it is a closed subspace of the normal F-space `βℕ`). -/
theorem stoneCechRemainder_fSpace : FSpace StoneCechRemainder := by
  have : ExtremallyDisconnected (Ultrafilter ℕ) := StoneCechNaturals.extremallyDisconnected
  have : FSpace (Ultrafilter ℕ) := extremallyDisconnected_fSpace
  have hopen : IsOpen (range (pure : ℕ → Ultrafilter ℕ)) := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨n, rfl⟩
    refine ⟨{u : Ultrafilter ℕ | ({n} : Set ℕ) ∈ u}, ?_, ultrafilter_isOpen_basic {n}, ?_⟩
    · intro u hu
      have heq : u = pure n := Ultrafilter.eq_of_le (Filter.le_pure_iff.2 hu)
      exact ⟨n, heq.symm⟩
    · exact mem_singleton n
  exact closed_fSpace_of_normal_fSpace hopen.isClosed_compl

/-- `βℕ \ ℕ` has weight at most `𝔠`. -/
theorem stoneCechRemainder_weightAtMostContinuum : WeightAtMostContinuum StoneCechRemainder := by
  have : SeparableSpace (Ultrafilter ℕ) := StoneCechNaturals.separableSpace
  have hβ : WeightAtMostContinuum (Ultrafilter ℕ) := separable_regular_weightAtMostContinuum
  obtain ⟨B, hB, hBc⟩ := hβ.out
  refine ⟨⟨(fun U ↦ Subtype.val ⁻¹' U) '' B, ?_, Cardinal.mk_image_le.trans hBc⟩⟩
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨U, hUB, rfl⟩
    exact (hB.isOpen hUB).preimage continuous_subtype_val
  · intro x W hxW hWo
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.1 hWo
    obtain ⟨U, hUB, hxU, hUV⟩ := hB.isOpen_iff.1 hVo x.val hxW
    exact ⟨Subtype.val ⁻¹' U, ⟨U, hUB, rfl⟩, hxU, preimage_mono hUV⟩

/-! ### Ordinal spaces and Tychonoff plank -/

/-- `|ω₁ + 1| ≤ 𝔠` (in ZFC, `ℵ₁ ≤ 𝔠`). -/
theorem omegaOnePlusOne_cardinalityAtMostContinuum :
    #(OnePoint OmegaOne) ≤ 𝔠 := by
  have hω1 : #OmegaOne = Cardinal.aleph 1 := by
    change Cardinal.mk (Ordinal.omega 1 : Ordinal.{0}).ToType = Cardinal.aleph 1
    rw [Cardinal.mk_toType, Ordinal.card_omega]
  have h1 : #(OnePoint OmegaOne) = Cardinal.aleph 1 + 1 := by
    have heq : OnePoint OmegaOne ≃ Option OmegaOne := Equiv.refl _
    rw [Cardinal.mk_congr heq, Cardinal.mk_option, hω1]
  rw [h1]
  have hle : Cardinal.aleph 1 ≤ 𝔠 := Cardinal.aleph_one_le_continuum
  have h1c : (1 : Cardinal) ≤ 𝔠 :=
    le_of_lt (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum)
  exact (add_le_add hle h1c).trans
    (by rw [Cardinal.add_eq_self (le_of_lt Cardinal.aleph0_lt_continuum)])

/-- `|ω₁ + 1 + ω*| ≤ 𝔠`. -/
theorem omegaOnePlusOnePlusReverseOmega_cardinalityAtMostContinuum :
    #OmegaOnePlusOnePlusReverseOmega ≤ 𝔠 := by
  have hω1 : #(WithTop OmegaOne) ≤ 𝔠 := omegaOnePlusOne_cardinalityAtMostContinuum
  have hnat : #ℕᵒᵈ ≤ 𝔠 := by
    rw [Cardinal.mk_congr OrderDual.ofDual, Cardinal.mk_nat]
    exact le_of_lt Cardinal.aleph0_lt_continuum
  have heq : OmegaOnePlusOnePlusReverseOmega ≃ WithTop OmegaOne ⊕ ℕᵒᵈ := Equiv.refl _
  rw [Cardinal.mk_congr heq]
  exact cardinalityAtMostContinuum_sum_iff.2 ⟨hω1, hnat⟩

/-- `ω₁ + 1 + ω*` is not hereditarily paracompact (it contains `ω₁` as an open subspace). -/
theorem omegaOnePlusOnePlusReverseOmega_not_hereditarilyParacompact :
    ¬HereditarilyParacompactSpace OmegaOnePlusOnePlusReverseOmega := fun ⟨hHP⟩ ↦ by
  classical
  let emb : OmegaOne → OmegaOnePlusOnePlusReverseOmega := fun α ↦
    OmegaOnePlusOnePlusReverseOmega.ofTop (α : WithTop OmegaOne)
  have hemb_inj : Injective emb := fun α β h ↦ by
    have h1 := OmegaOnePlusOnePlusReverseOmega.ofTop_inj.1 h
    exact WithTop.coe_injective h1
  have hcont : Continuous emb := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨a, rfl | rfl⟩
    · rcases OmegaOnePlusOnePlusReverseOmega.eq_ofTop_or_eq_ofNat a with ⟨b, rfl⟩ | ⟨n, rfl⟩
      · cases b with
        | top =>
          have : emb ⁻¹' Ioi (OmegaOnePlusOnePlusReverseOmega.ofTop ⊤) = ∅ := by
            ext α
            simp only [emb, mem_preimage, mem_Ioi, OmegaOnePlusOnePlusReverseOmega.ofTop_lt_ofTop,
              not_top_lt, mem_empty_iff_false]
          rw [this]; exact isOpen_empty
        | coe β =>
          have : emb ⁻¹' Ioi (OmegaOnePlusOnePlusReverseOmega.ofTop (β : WithTop OmegaOne)) =
              Ioi β := by
            ext α
            simp only [emb, mem_preimage, mem_Ioi, OmegaOnePlusOnePlusReverseOmega.ofTop_lt_ofTop,
              WithTop.coe_lt_coe]
          rw [this]; exact isOpen_Ioi
      · have : emb ⁻¹' Ioi (OmegaOnePlusOnePlusReverseOmega.ofNat n) = ∅ := by
          ext α
          simp only [emb, mem_preimage, mem_Ioi,
            OmegaOnePlusOnePlusReverseOmega.not_ofNat_lt_ofTop, mem_empty_iff_false]
        rw [this]; exact isOpen_empty
    · rcases OmegaOnePlusOnePlusReverseOmega.eq_ofTop_or_eq_ofNat a with ⟨b, rfl⟩ | ⟨n, rfl⟩
      · cases b with
        | top =>
          have : emb ⁻¹' Iio (OmegaOnePlusOnePlusReverseOmega.ofTop ⊤) = Set.univ := by
            ext α
            simp only [emb, mem_preimage, mem_Iio, OmegaOnePlusOnePlusReverseOmega.ofTop_lt_ofTop,
              WithTop.coe_lt_top, mem_univ]
          rw [this]; exact isOpen_univ
        | coe β =>
          have : emb ⁻¹' Iio (OmegaOnePlusOnePlusReverseOmega.ofTop (β : WithTop OmegaOne)) =
              Iio β := by
            ext α
            simp only [emb, mem_preimage, mem_Iio, OmegaOnePlusOnePlusReverseOmega.ofTop_lt_ofTop,
              WithTop.coe_lt_coe]
          rw [this]; exact isOpen_Iio
      · have : emb ⁻¹' Iio (OmegaOnePlusOnePlusReverseOmega.ofNat n) = Set.univ := by
          ext α
          simp only [emb, mem_preimage, mem_Iio, OmegaOnePlusOnePlusReverseOmega.ofTop_lt_ofNat,
            mem_univ]
        rw [this]; exact isOpen_univ
  have hopen : IsOpenMap emb := by
    intro U hUo
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨α, hαU, rfl⟩
    have hbas := isTopologicalBasis_of_subbasis
      (OrderTopology.topology_eq_generate_intervals (α := OmegaOne))
    obtain ⟨t, ⟨S, ⟨hSf, hSr⟩, rfl⟩, hαt, htU⟩ := hbas.isOpen_iff.1 hUo α hαU
    let liftRay : Set OmegaOne → Set OmegaOnePlusOnePlusReverseOmega := fun r ↦
      if h : ∃ β, r = Ioi β then Ioi (emb h.choose)
      else if h' : ∃ β, r = Iio β then Iio (emb h'.choose)
      else Set.univ
    let W : Set OmegaOnePlusOnePlusReverseOmega :=
      Iio (OmegaOnePlusOnePlusReverseOmega.ofTop ⊤) ∩ ⋂ r ∈ hSf.toFinset, liftRay r
    have hWo : IsOpen W :=
      isOpen_Iio.inter (isOpen_biInter_finset fun r _ ↦ by
        dsimp only [liftRay]
        split_ifs
        · exact isOpen_Ioi
        · exact isOpen_Iio
        · exact isOpen_univ)
    have hαW : emb α ∈ W := by
      refine ⟨?_, mem_iInter₂.2 fun r hrF ↦ ?_⟩
      · exact OmegaOnePlusOnePlusReverseOmega.ofTop_lt_ofTop.2 (WithTop.coe_lt_top α)
      · have hrS : r ∈ S := hSf.mem_toFinset.1 hrF
        have hαr : α ∈ r := mem_sInter.1 hαt r hrS
        dsimp only [liftRay]
        split_ifs with h1 h2
        · rw [h1.choose_spec] at hαr
          exact OmegaOnePlusOnePlusReverseOmega.ofTop_lt_ofTop.2 (WithTop.coe_lt_coe.2 hαr)
        · rw [h2.choose_spec] at hαr
          exact OmegaOnePlusOnePlusReverseOmega.ofTop_lt_ofTop.2 (WithTop.coe_lt_coe.2 hαr)
        · trivial
    refine Filter.mem_of_superset (hWo.mem_nhds hαW) ?_
    intro x hx
    rcases OmegaOnePlusOnePlusReverseOmega.eq_ofTop_or_eq_ofNat x with ⟨b, rfl⟩ | ⟨n, rfl⟩
    · cases b with
      | top =>
        have hlt : OmegaOnePlusOnePlusReverseOmega.ofTop ⊤ <
            OmegaOnePlusOnePlusReverseOmega.ofTop ⊤ := hx.1
        exact False.elim (lt_irrefl _ hlt)
      | coe γ =>
        refine ⟨γ, htU fun r hrS ↦ ?_, rfl⟩
        have hγ := mem_iInter₂.1 hx.2 r (hSf.mem_toFinset.2 hrS)
        dsimp only [liftRay] at hγ
        split_ifs at hγ with h1 h2
        · have hlt : h1.choose < γ :=
            WithTop.coe_lt_coe.1 (OmegaOnePlusOnePlusReverseOmega.ofTop_lt_ofTop.1 hγ)
          have : γ ∈ Ioi h1.choose := hlt
          rwa [← h1.choose_spec] at this
        · have hlt : γ < h2.choose :=
            WithTop.coe_lt_coe.1 (OmegaOnePlusOnePlusReverseOmega.ofTop_lt_ofTop.1 hγ)
          have : γ ∈ Iio h2.choose := hlt
          rwa [← h2.choose_spec] at this
        · rcases hSr hrS with ⟨β, rfl | rfl⟩
          · exact False.elim (h1 ⟨β, rfl⟩)
          · exact False.elim (h2 ⟨β, rfl⟩)
    · exact False.elim (not_lt_of_ge (le_of_lt (OmegaOnePlusOnePlusReverseOmega.ofTop_lt_ofNat ⊤ n))
        hx.1)
  have hemb : IsEmbedding emb :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hemb_inj hopen).isEmbedding
  have : ParacompactSpace (range emb) := hHP _
  have : ParacompactSpace OmegaOne :=
    (Homeomorph.paracompactSpace_iff hemb.toHomeomorph).2 inferInstance
  have : CountablyCompactSpace OmegaOne := inferInstance
  exact OmegaOne.not_compactSpace compactSpace_of_paracompactSpace_of_countablyCompactSpace

/-- The Tychonoff plank `(ω₁ + 1) × (ω + 1)` does not have countable tightness. -/
theorem tychonoffPlank_not_countablyTight :
    ¬CountablyTightSpace (OnePoint OmegaOne × Set.Iio (Ordinal.omega0 + 1 : Ordinal.{0})) := by
  intro ⟨hCT⟩
  let y₀ : Set.Iio (Ordinal.omega0 + 1 : Ordinal.{0}) :=
    ⟨0, Ordinal.omega0_pos.trans OrdinalSpace.omega0_lt_omega0_add_one⟩
  let A : Set (OnePoint OmegaOne × Set.Iio (Ordinal.omega0 + 1 : Ordinal.{0})) :=
    (fun α : OmegaOne ↦ (OnePoint.some α, y₀)) '' Set.univ
  have hmem : (OnePoint.infty, y₀) ∈ closure A := by
    rw [mem_closure_iff]
    intro U hUo hU
    obtain ⟨V, W, hVo, hWo, hVinf, hyW, hVW⟩ := isOpen_prod_iff.1 hUo OnePoint.infty y₀ hU
    have hcomp : IsCompact ((OnePoint.some : OmegaOne → OnePoint OmegaOne) ⁻¹' Vᶜ) :=
      ((OnePoint.isOpen_iff_of_mem hVinf).1 hVo).2
    have hne : ((OnePoint.some : OmegaOne → OnePoint OmegaOne) ⁻¹' V).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have huniv : ((OnePoint.some : OmegaOne → OnePoint OmegaOne) ⁻¹' Vᶜ) = Set.univ := by
        ext α
        simp only [mem_preimage, mem_compl_iff, mem_univ, iff_true]
        intro hαV
        exact absurd (show α ∈ (OnePoint.some ⁻¹' V) from hαV) (by rw [hemp]; exact notMem_empty α)
      have : CompactSpace OmegaOne := ⟨huniv ▸ hcomp⟩
      exact OmegaOne.not_compactSpace this
    obtain ⟨α, hαV⟩ := hne
    exact ⟨(OnePoint.some α, y₀), hVW ⟨hαV, hyW⟩, ⟨α, trivial, rfl⟩⟩
  obtain ⟨C, hCsub, hCc, hinfC⟩ := hCT A (OnePoint.infty, y₀) hmem
  let S : Set OmegaOne := {α | (OnePoint.some α, y₀) ∈ C}
  have hSc : S.Countable := hCc.preimage (fun _ _ h ↦ OnePoint.coe_injective (Prod.mk.inj h).1)
  obtain ⟨β, hβ⟩ := OmegaOne.bddAbove_of_countable hSc
  let V : Set (OnePoint OmegaOne) := (OnePoint.some '' Iic β)ᶜ
  have hVo : IsOpen V :=
    ((OmegaOne.isCompact_Iic β).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hVinf : (OnePoint.infty : OnePoint OmegaOne) ∈ V := by
    rintro ⟨α, _, h⟩; exact OnePoint.coe_ne_infty α h
  obtain ⟨p, hpU, hpC⟩ := mem_closure_iff.1 hinfC (V ×ˢ Set.univ) (hVo.prod isOpen_univ)
    ⟨hVinf, trivial⟩
  obtain ⟨α, _, rfl⟩ := hCsub hpC
  exact hpU.1 ⟨α, hβ hpC, rfl⟩

/-! ### Concentric circles (Alexandroff duplicate of `S¹`) -/

/-- Concentric circles is not linearly orderable (it contains a copy of `S¹`). -/
theorem concentricCircles_not_linearlyOrderable :
    ¬∃ o : LinearOrder ConcentricCircles, letI := o; OrderTopology ConcentricCircles := by
  intro ⟨o, hOrd⟩
  let _ : LinearOrder ConcentricCircles := o
  have : OrderTopology ConcentricCircles := hOrd
  let emb : Circle → ConcentricCircles := AlexandroffDuplicate.inner
  have hemb : IsEmbedding emb :=
    (AlexandroffDuplicate.continuous_inner.isClosedEmbedding fun _ _ h ↦
      AlexandroffDuplicate.inner_inj.1 h).isEmbedding
  let C : Set ConcentricCircles := range emb
  obtain ⟨hc1, hc2, hc3⟩ := circle_three_distinct
  have h1 : emb (Circle.exp 0) ≠ emb (Circle.exp (2 * Real.pi / 3)) :=
    fun h ↦ hc1 (hemb.injective h)
  have h2 : emb (Circle.exp (2 * Real.pi / 3)) ≠ emb (Circle.exp (4 * Real.pi / 3)) :=
    fun h ↦ hc2 (hemb.injective h)
  have h3 : emb (Circle.exp 0) ≠ emb (Circle.exp (4 * Real.pi / 3)) :=
    fun h ↦ hc3 (hemb.injective h)
  refine not_linearlyOrderable_of_connected_no_cutPoint (C := C)
    ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ h1 h2 h3 ?_ ⟨o, hOrd⟩
  rintro _ ⟨p, rfl⟩
  have heq : C \ {emb p} = emb '' ((Set.univ : Set Circle) \ {p}) := by
    ext z
    constructor
    · rintro ⟨⟨q, rfl⟩, hne⟩
      exact ⟨q, ⟨trivial, fun hqp ↦ hne (congrArg emb hqp)⟩, rfl⟩
    · rintro ⟨q, ⟨_, hne⟩, rfl⟩
      exact ⟨⟨q, rfl⟩, fun h ↦ hne (hemb.injective h)⟩
  rw [heq]
  exact (isPreconnected_circle_sdiff_singleton p).image emb hemb.continuous.continuousOn

/-- Concentric circles is Eberlein compact: map `inner p` to `(re p, im p, 0)` and `outer p`
to `(re p, im p, e_p)` in `c₀(Fin 2 ⊕ Circle)`. -/
theorem concentricCircles_eberleinCompact : EberleinCompactSpace ConcentricCircles := by
  classical
  have : CompactSpace ConcentricCircles := ConcentricCircles.compactSpace
  have : T2Space ConcentricCircles := ConcentricCircles.t2Space
  let e : ConcentricCircles → (Fin 2 ⊕ Circle → ℝ) := fun z k ↦ match k with
    | Sum.inl 0 => ((AlexandroffDuplicate.fst z : Circle) : ℂ).re
    | Sum.inl 1 => ((AlexandroffDuplicate.fst z : Circle) : ℂ).im
    | Sum.inr q => if z = AlexandroffDuplicate.outer q then 1 else 0
  have he_cont : Continuous e := by
    refine continuous_pi fun k ↦ ?_
    cases k with
    | inl i =>
      fin_cases i
      · exact Complex.continuous_re.comp (continuous_subtype_val.comp
          AlexandroffDuplicate.continuous_fst)
      · exact Complex.continuous_im.comp (continuous_subtype_val.comp
          AlexandroffDuplicate.continuous_fst)
    | inr q =>
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hzq : z = AlexandroffDuplicate.outer q
      · subst hzq
        have hev : (fun w ↦ e w (Sum.inr q)) =ᶠ[𝓝 (AlexandroffDuplicate.outer q)]
            fun _ ↦ (1 : ℝ) := by
          filter_upwards [(AlexandroffDuplicate.isOpen_singleton_outer q).mem_nhds rfl] with w hw
          have hw' : w = AlexandroffDuplicate.outer q := hw
          simp only [e, hw', ite_true]
        exact continuousAt_const.congr hev.symm
      · have hev : (fun w ↦ e w (Sum.inr q)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(AlexandroffDuplicate.isOpen_compl_singleton_outer q).mem_nhds hzq]
            with w hw
          have hw' : w ≠ AlexandroffDuplicate.outer q := hw
          simp only [e, hw', ite_false]
        exact continuousAt_const.congr hev.symm
  have he_inj : Injective e := by
    intro z₁ z₂ h
    have hre : ((AlexandroffDuplicate.fst z₁ : Circle) : ℂ).re =
        ((AlexandroffDuplicate.fst z₂ : Circle) : ℂ).re := congrFun h (Sum.inl 0)
    have him : ((AlexandroffDuplicate.fst z₁ : Circle) : ℂ).im =
        ((AlexandroffDuplicate.fst z₂ : Circle) : ℂ).im := congrFun h (Sum.inl 1)
    have hfst : AlexandroffDuplicate.fst z₁ = AlexandroffDuplicate.fst z₂ :=
      Subtype.ext (Complex.ext hre him)
    revert h hfst
    refine AlexandroffDuplicate.induction (fun p₁ ↦ ?_) (fun p₁ ↦ ?_) z₁
    · refine AlexandroffDuplicate.induction (fun p₂ h hfst ↦ ?_) (fun p₂ h hfst ↦ ?_) z₂
      · exact congrArg AlexandroffDuplicate.inner hfst
      · have hp : p₁ = p₂ := hfst
        subst hp
        have hq := congrFun h (Sum.inr p₁)
        have h1 : e (AlexandroffDuplicate.inner p₁) (Sum.inr p₁) = 0 := by
          simp only [e, AlexandroffDuplicate.inner_ne_outer, ite_false]
        have h2 : e (AlexandroffDuplicate.outer p₁) (Sum.inr p₁) = 1 := by
          simp only [e, ite_true]
        rw [h1, h2] at hq
        exact False.elim (zero_ne_one hq)
    · refine AlexandroffDuplicate.induction (fun p₂ h hfst ↦ ?_) (fun p₂ h hfst ↦ ?_) z₂
      · have hp : p₁ = p₂ := hfst
        subst hp
        have hq := congrFun h (Sum.inr p₁)
        have h1 : e (AlexandroffDuplicate.outer p₁) (Sum.inr p₁) = 1 := by
          simp only [e, ite_true]
        have h2 : e (AlexandroffDuplicate.inner p₁) (Sum.inr p₁) = 0 := by
          simp only [e, AlexandroffDuplicate.inner_ne_outer, ite_false]
        rw [h1, h2] at hq
        exact False.elim (one_ne_zero hq)
      · exact congrArg AlexandroffDuplicate.outer hfst
  have hc0 : ∀ (z : ConcentricCircles) (ε : ℝ), 0 < ε → {k | ε ≤ |e z k|}.Finite := by
    intro z ε hε
    let F : Set (Fin 2 ⊕ Circle) := {Sum.inl 0, Sum.inl 1, Sum.inr (AlexandroffDuplicate.fst z)}
    have hFf : F.Finite := ((finite_singleton _).insert _).insert _
    refine hFf.subset ?_
    rintro (i | q) hk
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · by_contra hnot
      have hne : z ≠ AlexandroffDuplicate.outer q := fun heq ↦
        hnot (Or.inr (Or.inr (by rw [heq]; rfl)))
      have : ε ≤ |(0 : ℝ)| := by simpa only [mem_ofPred_eq, e, hne, ite_false] using hk
      rw [abs_zero] at this
      exact not_lt_of_ge this hε
  exact ⟨⟨inferInstance, inferInstance, Fin 2 ⊕ Circle, e,
    (he_cont.isClosedEmbedding he_inj).isEmbedding, hc0⟩⟩

/-- Concentric circles is hereditarily paracompact (via Michael's σ-locally finite criterion). -/
theorem concentricCircles_hereditarilyParacompact :
    HereditarilyParacompactSpace ConcentricCircles := ⟨fun S ↦ by
  classical
  have : CompactSpace ConcentricCircles := ConcentricCircles.compactSpace
  have : T2Space ConcentricCircles := ConcentricCircles.t2Space
  have : RegularSpace S := inferInstance
  refine paracompactSpace_of_sigma_locallyFinite fun U hUo hUcov ↦ ?_
  let innerS : Set S := {s : S | ∃ p : Circle, s.val = AlexandroffDuplicate.inner p}
  have hemb_inner : IsEmbedding (AlexandroffDuplicate.inner : Circle → ConcentricCircles) :=
    (AlexandroffDuplicate.continuous_inner.isClosedEmbedding fun _ _ h ↦
      AlexandroffDuplicate.inner_inj.1 h).isEmbedding
  have hinner_emb : IsEmbedding (fun s : innerS ↦ AlexandroffDuplicate.fst s.val.val) := by
    have heq : (AlexandroffDuplicate.inner : Circle → ConcentricCircles) ∘
        (fun s : innerS ↦ AlexandroffDuplicate.fst s.val.val) =
        (Subtype.val : S → ConcentricCircles) ∘ (Subtype.val : innerS → S) := by
      funext ⟨s, p, hp⟩
      change AlexandroffDuplicate.inner (AlexandroffDuplicate.fst s.val) = s.val
      rw [hp]
      rfl
    have hcomp : IsEmbedding ((AlexandroffDuplicate.inner : Circle → ConcentricCircles) ∘
        (fun s : innerS ↦ AlexandroffDuplicate.fst s.val.val)) := by
      rw [heq]
      exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact hemb_inner.of_comp_iff.1 hcomp
  have : SecondCountableTopology innerS := hinner_emb.isInducing.secondCountableTopology
  have : LindelofSpace innerS := inferInstance
  have hinner_lin : IsLindelof innerS := isLindelof_iff_lindelofSpace.2 inferInstance
  obtain ⟨Usub, hUsub_sub, hUsub_c, hUsub_cov⟩ :=
    hinner_lin.elim_countable_subcover_image (c := id) hUo (by
      simpa only [id_eq, ← sUnion_eq_biUnion, hUcov] using subset_univ innerS)
  have hUsub_cov' : innerS ⊆ ⋃₀ Usub := by
    simpa only [id_eq, ← sUnion_eq_biUnion] using hUsub_cov
  let covered : Set S := ⋃₀ Usub
  let outRem : Set S := {s : S | s ∉ covered}
  have hout_iso : ∀ s ∈ outRem, IsOpen ({s} : Set S) := by
    rintro ⟨z, hzS⟩ hs
    revert hzS hs
    refine AlexandroffDuplicate.induction (fun p hzS hs ↦ ?_) (fun p hzS hs ↦ ?_) z
    · exact False.elim (hs (hUsub_cov' ⟨p, rfl⟩))
    · rw [isOpen_induced_iff]
      refine ⟨{AlexandroffDuplicate.outer p}, AlexandroffDuplicate.isOpen_singleton_outer p, ?_⟩
      ext ⟨w, hwS⟩
      change w ∈ ({AlexandroffDuplicate.outer p} : Set ConcentricCircles) ↔
        (⟨w, hwS⟩ : S) ∈ ({⟨AlexandroffDuplicate.outer p, hzS⟩} : Set S)
      simp only [mem_singleton_iff, Subtype.ext_iff]
  let V : ℕ → Set (Set S) := fun n ↦ match n with
    | 0 => (fun s : S ↦ {s}) '' outRem
    | k + 1 =>
      if h : Usub.Nonempty then {((hUsub_c.exists_surjective h).choose k).val} else ∅
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro n W hW
    cases n with
    | zero =>
      obtain ⟨s, hs, rfl⟩ := hW
      exact hout_iso s hs
    | succ k =>
      by_cases h : Usub.Nonempty
      · simp only [V, h, dite_true, mem_singleton_iff] at hW
        rw [hW]
        exact hUo _ (hUsub_sub ((hUsub_c.exists_surjective h).choose k).property)
      · simp only [V, h, dite_false, mem_empty_iff_false] at hW
  · ext s
    simp only [mem_iUnion, mem_sUnion, mem_univ, iff_true]
    by_cases hs : s ∈ covered
    · obtain ⟨u, huUsub, hsu⟩ := mem_sUnion.1 hs
      have hne : Usub.Nonempty := ⟨u, huUsub⟩
      obtain ⟨k, hk⟩ := (hUsub_c.exists_surjective hne).choose_spec ⟨u, huUsub⟩
      refine ⟨k + 1, u, ?_, hsu⟩
      have hkeq : ((hUsub_c.exists_surjective hne).choose k).val = u := congrArg Subtype.val hk
      simp only [V, hne, dite_true, mem_singleton_iff, hkeq]
    · exact ⟨0, {s}, ⟨s, hs, rfl⟩, rfl⟩
  · intro n s
    cases n with
    | zero =>
      by_cases hs : s ∈ covered
      · obtain ⟨u, huUsub, hsu⟩ := mem_sUnion.1 hs
        refine ⟨u, (hUo u (hUsub_sub huUsub)).mem_nhds hsu, finite_empty.subset ?_⟩
        rintro ⟨W, t, ht, rfl⟩ ⟨x, hxt, hxu⟩
        rw [mem_singleton_iff.1 hxt] at hxu
        exact ht (mem_sUnion.2 ⟨u, huUsub, hxu⟩)
      · refine ⟨{s}, (hout_iso s hs).mem_nhds rfl, ?_⟩
        have hsub : {v : V 0 | (v.val ∩ {s}).Nonempty} ⊆
            {v : V 0 | v.val = {s}} := by
          rintro ⟨W, t, _, rfl⟩ ⟨x, hxt, hxs⟩
          change ({t} : Set S) = {s}
          rw [mem_singleton_iff.1 hxt] at hxs
          rw [mem_singleton_iff.1 hxs]
        refine Set.Finite.subset ?_ hsub
        exact (Set.finite_singleton ({s} : Set S)).preimage Subtype.val_injective.injOn
    | succ k =>
      refine ⟨Set.univ, Filter.univ_mem, ?_⟩
      by_cases h : Usub.Nonempty
      · refine ((Set.finite_singleton
            (((hUsub_c.exists_surjective h).choose k).val)).preimage
            Subtype.val_injective.injOn).subset fun v _ ↦ by
            have hv := v.property
            change v.val = ((hUsub_c.exists_surjective h).choose k).val
            simpa only [V, h, dite_true, mem_singleton_iff] using hv
      · exact finite_empty.subset fun v _ ↦ by
          have hv := v.property
          simp only [V, h, dite_false, mem_empty_iff_false] at hv
  · intro n W hW
    cases n with
    | zero =>
      obtain ⟨s, _, rfl⟩ := hW
      have hs : s ∈ ⋃₀ U := by rw [hUcov]; trivial
      obtain ⟨u, huU, hsu⟩ := mem_sUnion.1 hs
      exact ⟨u, huU, singleton_subset_iff.2 hsu⟩
    | succ k =>
      by_cases h : Usub.Nonempty
      · simp only [V, h, dite_true, mem_singleton_iff] at hW
        rw [hW]
        exact ⟨_, hUsub_sub ((hUsub_c.exists_surjective h).choose k).property, Subset.rfl⟩
      · simp only [V, h, dite_false, mem_empty_iff_false] at hW⟩

/-! ### Compact uncountable star & uncountable petal bouquet -/

/-- The compact uncountable star is Eberlein compact (`some (r, t) ↦ (1 - t) · e_r`, `∞ ↦ 0`). -/
theorem compactUncountableStar_eberleinCompact :
    EberleinCompactSpace CompactUncountableStar := by
  classical
  have hdisc : DiscreteTopology (WithTopology ℝ ⊥) := ⟨rfl⟩
  have : CompactSpace CompactUncountableStar := CompactUncountableStar.compactSpace
  have : T2Space CompactUncountableStar := CompactUncountableStar.t2Space
  let toR : WithTopology ℝ ⊥ ≃ ℝ := WithTopology.equiv ℝ ⊥
  let e : CompactUncountableStar → (ℝ → ℝ) := fun z γ ↦ match z with
    | OnePoint.infty => 0
    | OnePoint.some ⟨r, t⟩ => if toR r = γ then 1 - t.val else 0
  have he_cont : Continuous e := by
    refine continuous_pi fun γ ↦ ?_
    rw [continuous_iff_continuousAt]
    rintro (_ | ⟨r, t⟩)
    · change Tendsto (fun z ↦ e z γ) (𝓝 OnePoint.infty) (𝓝 (e OnePoint.infty γ))
      rw [tendsto_nhds]
      intro U hUo h0U
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo 0 h0U
      let J : Set (Set.Ico (0 : ℝ) 1) := {b | b.val ≤ 1 - ε / 2}
      have hJc : IsCompact J := by
        have hsub : Subtype.val '' J = Set.Icc 0 (1 - ε / 2) := by
          ext x
          simp only [J, mem_image, mem_ofPred_eq, mem_Icc, Subtype.exists, mem_Ico]
          constructor
          · rintro ⟨a, ⟨ha0, _⟩, ha1, rfl⟩; exact ⟨ha0, ha1⟩
          · rintro ⟨hx0, hx1⟩; exact ⟨x, ⟨hx0, by linarith⟩, hx1, rfl⟩
        rw [IsInducing.subtypeVal.isCompact_iff, hsub]
        exact isCompact_Icc
      let K : Set UncountableHalfOpenIntervals := ({toR.symm γ} : Set (WithTopology ℝ ⊥)) ×ˢ J
      have hKc : IsCompact K := isCompact_singleton.prod hJc
      let W : Set CompactUncountableStar := (OnePoint.some '' K)ᶜ
      have hWo : IsOpen W := (hKc.image OnePoint.continuous_coe).isClosed.isOpen_compl
      have hWinf : (OnePoint.infty : CompactUncountableStar) ∈ W := by
        rintro ⟨p, _, h⟩; exact OnePoint.coe_ne_infty p h
      refine Filter.mem_of_superset (hWo.mem_nhds hWinf) ?_
      rintro (_ | ⟨a, b⟩) hw
      · exact h0U
      · by_cases hαγ : toR a = γ
        · have ha_eq : a = toR.symm γ := by rw [← hαγ, Equiv.symm_apply_apply]
          have hgt : 1 - ε / 2 < b.val := by
            by_contra hle
            exact hw ⟨(a, b), ⟨ha_eq, not_lt.1 hle⟩, rfl⟩
          have hval : e (OnePoint.some (a, b)) γ = 1 - b.val := by
            simp only [e, hαγ, ite_true]
          change e (OnePoint.some (a, b)) γ ∈ U
          rw [hval]
          refine hball ?_
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith [b.property.2])]
          linarith
        · have hval : e (OnePoint.some (a, b)) γ = 0 := by
            simp only [e, hαγ, ite_false]
          change e (OnePoint.some (a, b)) γ ∈ U
          rw [hval]
          exact h0U
    · have hcomp : ContinuousAt (fun p : UncountableHalfOpenIntervals ↦ e (OnePoint.some p) γ)
          (r, t) := by
        have hopenP : IsOpen (({r} : Set (WithTopology ℝ ⊥)) ×ˢ
            (Set.univ : Set (Set.Ico (0 : ℝ) 1))) :=
          (isOpen_discrete {r}).prod isOpen_univ
        have hev : (fun p : UncountableHalfOpenIntervals ↦ e (OnePoint.some p) γ) =ᶠ[𝓝 (r, t)]
            fun p ↦ if toR r = γ then 1 - p.snd.val else 0 := by
          filter_upwards [hopenP.mem_nhds ⟨rfl, trivial⟩] with ⟨a, b⟩ ⟨har, _⟩
          have ha : a = r := har
          rw [ha]
        refine ContinuousAt.congr ?_ hev.symm
        by_cases hrg : toR r = γ
        · simp only [hrg, ite_true]
          exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).continuousAt
        · simp only [hrg, ite_false]
          exact continuousAt_const
      exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff (x := (r, t))).1 hcomp
  have he_inj : Injective e := by
    rintro (_ | ⟨r₁, t₁⟩) (_ | ⟨r₂, t₂⟩) h
    · rfl
    · have h0 := congrFun h (toR r₂)
      simp only [e, ite_true] at h0
      linarith [t₂.property.2]
    · have h0 := congrFun h (toR r₁)
      simp only [e, ite_true] at h0
      linarith [t₁.property.2]
    · have h1 := congrFun h (toR r₁)
      simp only [e, ite_true] at h1
      have hr : toR r₁ = toR r₂ := by
        by_contra hne
        simp only [Ne.symm hne, ite_false] at h1
        linarith [t₁.property.2]
      have hr' : r₁ = r₂ := toR.injective hr
      have ht : t₁ = t₂ := by
        simp only [hr.symm, ite_true] at h1
        exact Subtype.ext (by linarith)
      rw [hr', ht]
  have hc0 : ∀ (z : CompactUncountableStar) (ε : ℝ), 0 < ε → {γ | ε ≤ |e z γ|}.Finite := by
    rintro (_ | ⟨r, t⟩) ε hε
    · refine finite_empty.subset fun γ hγ ↦ ?_
      have : ε ≤ |(0 : ℝ)| := hγ
      rw [abs_zero] at this
      exact False.elim (not_lt_of_ge this hε)
    · refine (finite_singleton (toR r)).subset fun γ hγ ↦ ?_
      by_contra hne
      have : ε ≤ |(0 : ℝ)| := by
        simpa only [mem_ofPred_eq, e, Ne.symm hne, ite_false] using hγ
      rw [abs_zero] at this
      exact not_lt_of_ge this hε
  exact ⟨⟨inferInstance, inferInstance, ℝ, e,
    (he_cont.isClosedEmbedding he_inj).isEmbedding, hc0⟩⟩

/-- The compact uncountable star has cardinality at most `𝔠`. -/
theorem compactUncountableStar_cardinalityAtMostContinuum :
    #CompactUncountableStar ≤ 𝔠 := by
  have h1 : #(WithTopology ℝ ⊥) ≤ 𝔠 := by
    rw [Cardinal.mk_congr (WithTopology.equiv ℝ ⊥), Cardinal.mk_real]
  have h2 : #(Set.Ico (0 : ℝ) 1) ≤ 𝔠 :=
    (Cardinal.mk_le_of_injective Subtype.val_injective).trans (by rw [Cardinal.mk_real])
  have hprod : #UncountableHalfOpenIntervals ≤ 𝔠 :=
    cardinalityAtMostContinuum_prod h1 h2
  have heq : CompactUncountableStar ≃ Option UncountableHalfOpenIntervals := Equiv.refl _
  rw [Cardinal.mk_congr heq, Cardinal.mk_option]
  have h1c : (1 : Cardinal) ≤ 𝔠 :=
    le_of_lt (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum)
  exact (add_le_add hprod h1c).trans
    (by rw [Cardinal.add_eq_self (le_of_lt Cardinal.aleph0_lt_continuum)])

/-- The compact uncountable star does not satisfy the countable chain condition. -/
theorem compactUncountableStar_not_ccc :
    ¬∀ S : Set (Set CompactUncountableStar),
      (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable := fun hccc ↦ by
  have hdisc : DiscreteTopology (WithTopology ℝ ⊥) := ⟨rfl⟩
  let toR : WithTopology ℝ ⊥ ≃ ℝ := WithTopology.equiv ℝ ⊥
  let U : ℝ → Set CompactUncountableStar := fun r ↦
    OnePoint.some '' (({toR.symm r} : Set (WithTopology ℝ ⊥)) ×ˢ Set.univ)
  have hU_inj : Injective U := by
    intro r₁ r₂ h
    have hmem : OnePoint.some (toR.symm r₁, ⟨0, left_mem_Ico.2 zero_lt_one⟩) ∈ U r₂ := by
      rw [← h]
      exact ⟨(toR.symm r₁, ⟨0, left_mem_Ico.2 zero_lt_one⟩), ⟨rfl, trivial⟩, rfl⟩
    obtain ⟨⟨a, _⟩, ⟨ha, _⟩, heq⟩ := hmem
    have h1 : a = toR.symm r₁ := (Prod.mk.inj (OnePoint.coe_injective heq)).1
    exact toR.symm.injective (h1.symm.trans ha)
  have hS_c : (range U).Countable := by
    refine hccc (range U) ?_ ?_
    · rintro _ ⟨r, rfl⟩
      refine ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ ((isOpen_discrete {toR.symm r}).prod
        isOpen_univ),
        ⟨OnePoint.some (toR.symm r, ⟨0, left_mem_Ico.2 zero_lt_one⟩),
          ⟨(toR.symm r, ⟨0, left_mem_Ico.2 zero_lt_one⟩), ⟨rfl, trivial⟩, rfl⟩⟩⟩
    · rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ hne
      rw [Function.onFun, id_eq, id_eq, disjoint_left]
      rintro _ ⟨⟨a, _⟩, ⟨ha, _⟩, rfl⟩ ⟨⟨c, _⟩, ⟨hc, _⟩, heq⟩
      have hac : c = a := (Prod.mk.inj (OnePoint.coe_injective heq)).1
      exact hne (congrArg U (toR.symm.injective (ha.symm.trans (hac.symm.trans hc))))
  have hU_univ : (Set.univ : Set ℝ).Countable := by
    simpa only [preimage_range] using hS_c.preimage hU_inj
  exact not_countable_real (Set.countable_univ_iff.1 hU_univ)

/-- The compact uncountable star is not first countable (at `∞`). -/
theorem compactUncountableStar_not_firstCountable :
    ¬FirstCountableTopology CompactUncountableStar := fun _ ↦ by
  have hdisc : DiscreteTopology (WithTopology ℝ ⊥) := ⟨rfl⟩
  let toR : WithTopology ℝ ⊥ ≃ ℝ := WithTopology.equiv ℝ ⊥
  obtain ⟨S, hS_bas, _⟩ := Filter.exists_antitone_basis
    (𝓝 (OnePoint.infty : CompactUncountableStar))
  have hfin : ∀ n : ℕ, ∃ F : Finset ℝ,
      ∀ r : ℝ, r ∉ F →
        OnePoint.some (toR.symm r, ⟨0, left_mem_Ico.2 zero_lt_one⟩) ∈ S n := by
    intro n
    obtain ⟨U, hUS, hUo, hinfU⟩ := mem_nhds_iff.1 (hS_bas.mem_of_mem (i := n) trivial)
    have hKc : IsCompact
        ((OnePoint.some : UncountableHalfOpenIntervals → CompactUncountableStar) ⁻¹' Uᶜ) :=
      ((OnePoint.isOpen_iff_of_mem hinfU).1 hUo).2
    have hfin_set : (toR '' (Prod.fst '' ((OnePoint.some : UncountableHalfOpenIntervals →
        CompactUncountableStar) ⁻¹' Uᶜ))).Finite :=
      ((hKc.image continuous_fst).finite_of_discrete).image toR
    refine ⟨hfin_set.toFinset, fun r hr ↦ hUS ?_⟩
    by_contra hnot
    refine hr (hfin_set.mem_toFinset.2 ⟨toR.symm r,
      ⟨(toR.symm r, ⟨0, left_mem_Ico.2 zero_lt_one⟩), hnot, rfl⟩, Equiv.apply_symm_apply _ _⟩)
  choose F hF using hfin
  have hUc : (⋃ n : ℕ, (F n : Set ℝ)).Countable :=
    countable_iUnion fun n ↦ (F n).countable_toSet
  have hne : ((⋃ n : ℕ, (F n : Set ℝ))ᶜ).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    exact not_countable_real (Set.countable_univ_iff.1 (hemp ▸ hUc))
  obtain ⟨r, hr⟩ := hne
  let p : UncountableHalfOpenIntervals := (toR.symm r, ⟨0, left_mem_Ico.2 zero_lt_one⟩)
  let W : Set CompactUncountableStar := ({OnePoint.some p})ᶜ
  have hWo : IsOpen W := isClosed_singleton.isOpen_compl
  have hWinf : (OnePoint.infty : CompactUncountableStar) ∈ W := fun h ↦
    OnePoint.coe_ne_infty p h.symm
  obtain ⟨n, _, hnW⟩ := hS_bas.mem_iff.1 (hWo.mem_nhds hWinf)
  have hrFn : r ∉ F n := fun h ↦ hr (mem_iUnion.2 ⟨n, h⟩)
  exact hnW (hF n r hrFn) rfl

/-- The compact uncountable star is hereditarily paracompact. -/
theorem compactUncountableStar_hereditarilyParacompact :
    HereditarilyParacompactSpace CompactUncountableStar := ⟨fun S ↦ by
  classical
  have hdisc : DiscreteTopology (WithTopology ℝ ⊥) := ⟨rfl⟩
  have : CompactSpace CompactUncountableStar := CompactUncountableStar.compactSpace
  have : T2Space CompactUncountableStar := CompactUncountableStar.t2Space
  have : RegularSpace S := inferInstance
  refine paracompactSpace_of_sigma_locallyFinite fun U hUo hUcov ↦ ?_
  by_cases hinf : (OnePoint.infty : CompactUncountableStar) ∈ S
  · have hmem_inf : (⟨OnePoint.infty, hinf⟩ : S) ∈ ⋃₀ U := by rw [hUcov]; trivial
    obtain ⟨u₀, hu₀U, hinf_u₀⟩ := mem_sUnion.1 hmem_inf
    obtain ⟨W, hWo, hWeq⟩ := isOpen_induced_iff.1 (hUo u₀ hu₀U)
    have hinfW : (OnePoint.infty : CompactUncountableStar) ∈ W := by
      have : (⟨OnePoint.infty, hinf⟩ : S) ∈ Subtype.val ⁻¹' W := hWeq.symm ▸ hinf_u₀
      exact this
    have hKc : IsCompact (OnePoint.some ⁻¹' Wᶜ : Set UncountableHalfOpenIntervals) :=
      ((OnePoint.isOpen_iff_of_mem hinfW).1 hWo).2
    have hF_fin : (Prod.fst '' (OnePoint.some ⁻¹' Wᶜ : Set UncountableHalfOpenIntervals)).Finite :=
      (hKc.image continuous_fst).finite_of_discrete
    let F : Finset (WithTopology ℝ ⊥) := hF_fin.toFinset
    let R : Set S := {s : S | ∃ r ∈ F, ∃ t : Set.Ico (0 : ℝ) 1, s.val = OnePoint.some (r, t)}
    have hrem_sub : u₀ᶜ ⊆ R := by
      rintro ⟨_ | ⟨r, t⟩, hs⟩ hnot
      · exact False.elim (hnot hinf_u₀)
      · have hnotW : OnePoint.some (r, t) ∉ W := fun hW ↦ hnot (by
          change (⟨OnePoint.some (r, t), hs⟩ : S) ∈ u₀
          rw [← hWeq]; exact hW)
        exact ⟨r, hF_fin.mem_toFinset.2 ⟨(r, t), hnotW, rfl⟩, t, rfl⟩
    let proj : R → (F × Set.Ico (0 : ℝ) 1) := fun x ↦
      ⟨⟨x.property.choose, x.property.choose_spec.1⟩, x.property.choose_spec.2.choose⟩
    have hproj_emb : IsEmbedding proj := by
      let back : (F × Set.Ico (0 : ℝ) 1) → CompactUncountableStar :=
        fun p ↦ OnePoint.some (p.fst.val, p.snd)
      have hback : back ∘ proj = fun x : R ↦ x.val.val := by
        funext x; exact x.property.choose_spec.2.choose_spec.symm
      have hemb_back : IsEmbedding back :=
        OnePoint.isOpenEmbedding_coe.isEmbedding.comp
          (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)
      have hcomp_emb : IsEmbedding (back ∘ proj) := by
        rw [hback]; exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
      exact hemb_back.of_comp_iff.1 hcomp_emb
    have : SecondCountableTopology R := hproj_emb.isInducing.secondCountableTopology
    have : LindelofSpace R := inferInstance
    have hR_lin : IsLindelof R := isLindelof_iff_lindelofSpace.2 inferInstance
    obtain ⟨Usub, hUsub_sub, hUsub_c, hUsub_cov⟩ :=
      hR_lin.elim_countable_subcover_image (c := id) hUo (by
        simpa only [id_eq, ← sUnion_eq_biUnion, hUcov] using subset_univ R)
    have hUsub_cov' : R ⊆ ⋃₀ Usub := by
      simpa only [id_eq, ← sUnion_eq_biUnion] using hUsub_cov
    let Usub' : Set (Set S) := insert u₀ Usub
    have hUsub'_c : Usub'.Countable := hUsub_c.insert u₀
    have hUsub'_ne : Usub'.Nonempty := ⟨u₀, mem_insert _ _⟩
    let V : ℕ → Set (Set S) := fun n ↦ {((hUsub'_c.exists_surjective hUsub'_ne).choose n).val}
    refine ⟨V, ?_, ?_, ?_, ?_⟩
    · intro n v hv
      rw [mem_singleton_iff.1 hv]
      have hmem := ((hUsub'_c.exists_surjective hUsub'_ne).choose n).property
      rcases mem_insert_iff.1 hmem with hmem0 | hmem'
      · rw [hmem0]; exact hUo u₀ hu₀U
      · exact hUo _ (hUsub_sub hmem')
    · ext s
      simp only [mem_iUnion, mem_sUnion, mem_univ, iff_true]
      by_cases hs0 : s ∈ u₀
      · obtain ⟨n, hn⟩ := (hUsub'_c.exists_surjective hUsub'_ne).choose_spec ⟨u₀, mem_insert _ _⟩
        exact ⟨n, u₀, by simp [V, congrArg Subtype.val hn], hs0⟩
      · obtain ⟨u, huUsub, hsu⟩ := mem_sUnion.1 (hUsub_cov' (hrem_sub hs0))
        obtain ⟨n, hn⟩ := (hUsub'_c.exists_surjective hUsub'_ne).choose_spec
          ⟨u, mem_insert_of_mem _ huUsub⟩
        exact ⟨n, u, by simp [V, congrArg Subtype.val hn], hsu⟩
    · intro n s
      refine ⟨Set.univ, Filter.univ_mem, ?_⟩
      exact ((Set.finite_singleton
        (((hUsub'_c.exists_surjective hUsub'_ne).choose n).val)).preimage
        Subtype.val_injective.injOn).subset fun v _ ↦ by
          change v.val = ((hUsub'_c.exists_surjective hUsub'_ne).choose n).val
          exact v.property
    · intro n v hv
      rw [mem_singleton_iff.1 hv]
      have hmem := ((hUsub'_c.exists_surjective hUsub'_ne).choose n).property
      rcases mem_insert_iff.1 hmem with hmem0 | hmem'
      · rw [hmem0]; exact ⟨u₀, hu₀U, Subset.rfl⟩
      · exact ⟨_, hUsub_sub hmem', Subset.rfl⟩
  · let ray : WithTopology ℝ ⊥ → Set S := fun r ↦ {s : S | ∃ t : Set.Ico (0 : ℝ) 1,
      s.val = OnePoint.some (r, t)}
    have hray_open : ∀ r, IsOpen (ray r) := fun r ↦ by
      rw [isOpen_induced_iff]
      refine ⟨OnePoint.some '' (({r} : Set (WithTopology ℝ ⊥)) ×ˢ Set.univ),
        OnePoint.isOpenEmbedding_coe.isOpenMap _ ((isOpen_discrete {r}).prod isOpen_univ), ?_⟩
      ext ⟨z, hs⟩
      cases z with
      | none =>
        simp only [ray, mem_preimage, mem_ofPred_eq]
        constructor
        · rintro ⟨p, _, h⟩; exact False.elim (OnePoint.coe_ne_infty p h)
        · rintro ⟨t, h⟩; exact False.elim (OnePoint.coe_ne_infty _ h.symm)
      | some p =>
        rcases p with ⟨a, b⟩
        simp only [ray, mem_preimage, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨c, d⟩, ⟨hcr, _⟩, h⟩
          have h' := Prod.mk.inj (OnePoint.coe_injective h)
          have hcr' : c = r := hcr
          exact ⟨b, congrArg OnePoint.some (Prod.ext (h'.1.symm.trans hcr') rfl)⟩
        · rintro ⟨t, h⟩
          have h' := Prod.mk.inj (OnePoint.coe_injective h)
          exact ⟨(r, t), ⟨rfl, trivial⟩, congrArg OnePoint.some (Prod.ext h'.1.symm h'.2.symm)⟩
    have hray_lin : ∀ r, IsLindelof (ray r) := fun r ↦ by
      let proj : ray r → Set.Ico (0 : ℝ) 1 := fun x ↦ x.property.choose
      have hproj_emb : IsEmbedding proj := by
        have hback : (fun t : Set.Ico (0 : ℝ) 1 ↦ OnePoint.some (r, t)) ∘ proj =
            fun x : ray r ↦ x.val.val := by
          funext x; exact x.property.choose_spec.symm
        have hemb_back : IsEmbedding (fun t : Set.Ico (0 : ℝ) 1 ↦ OnePoint.some (r, t)) :=
          OnePoint.isOpenEmbedding_coe.isEmbedding.comp (isEmbedding_prodMkRight r)
        have hcomp : IsEmbedding ((fun t : Set.Ico (0 : ℝ) 1 ↦ OnePoint.some (r, t)) ∘ proj) := by
          rw [hback]; exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
        exact hemb_back.of_comp_iff.1 hcomp
      have : SecondCountableTopology (ray r) := hproj_emb.isInducing.secondCountableTopology
      have : LindelofSpace (ray r) := inferInstance
      exact isLindelof_iff_lindelofSpace.2 inferInstance
    let subCover := fun r ↦ (hray_lin r).elim_countable_subcover_image (c := id) hUo
      (by simpa only [id_eq, ← sUnion_eq_biUnion, hUcov] using subset_univ (ray r))
    have hSubNe : ∀ r, (ray r).Nonempty → (subCover r).choose.Nonempty := fun r ⟨s, hs⟩ ↦ by
      obtain ⟨u, hu, _⟩ := mem_iUnion₂.1 ((subCover r).choose_spec.2.2 hs)
      exact ⟨u, hu⟩
    let pick (r : WithTopology ℝ ⊥) (hne : (ray r).Nonempty) (n : ℕ) : Set S :=
      (((subCover r).choose_spec.2.1.exists_surjective (hSubNe r hne)).choose n).val
    let V : ℕ → Set (Set S) := fun n ↦
      {W | ∃ r : WithTopology ℝ ⊥, ∃ hne : (ray r).Nonempty, W = ray r ∩ pick r hne n}
    refine ⟨V, ?_, ?_, ?_, ?_⟩
    · rintro n _ ⟨r, hne, rfl⟩
      exact (hray_open r).inter (hUo _ ((subCover r).choose_spec.1
        (((subCover r).choose_spec.2.1.exists_surjective (hSubNe r hne)).choose n).property))
    · ext s
      simp only [mem_iUnion, mem_sUnion, mem_univ, iff_true]
      rcases s with ⟨z, hs⟩
      cases z with
      | none => exact False.elim (hinf hs)
      | some p =>
        rcases p with ⟨r, t⟩
        have hsr : (⟨OnePoint.some (r, t), hs⟩ : S) ∈ ray r := ⟨t, rfl⟩
        have hne : (ray r).Nonempty := ⟨_, hsr⟩
        obtain ⟨u, hu, hsu⟩ := mem_iUnion₂.1 ((subCover r).choose_spec.2.2 hsr)
        obtain ⟨n, hn⟩ :=
          ((subCover r).choose_spec.2.1.exists_surjective (hSubNe r hne)).choose_spec ⟨u, hu⟩
        refine ⟨n, ray r ∩ u, ⟨r, hne, ?_⟩, ⟨hsr, hsu⟩⟩
        have hpeq : pick r hne n = u := congrArg Subtype.val hn
        rw [hpeq]
    · intro n s
      rcases s with ⟨z, hs⟩
      cases z with
      | none => exact False.elim (hinf hs)
      | some p =>
        rcases p with ⟨r, t⟩
        refine ⟨ray r, (hray_open r).mem_nhds ⟨t, rfl⟩, ?_⟩
        have hsub : {v : V n | (v.val ∩ ray r).Nonempty} ⊆
            {v : V n | ∃ hne : (ray r).Nonempty, v.val = ray r ∩ pick r hne n} := by
          rintro ⟨W, r', hne', rfl⟩ ⟨⟨z', _⟩, ⟨⟨_, heq1⟩, _⟩, ⟨_, heq2⟩⟩
          have hrr' : r' = r :=
            (Prod.mk.inj (OnePoint.coe_injective (heq1.symm.trans heq2))).1
          subst hrr'
          exact ⟨hne', rfl⟩
        refine Set.Finite.subset ?_ hsub
        have hfin_set :
            {W : Set S | ∃ hne : (ray r).Nonempty, W = ray r ∩ pick r hne n}.Finite := by
          by_cases hne : (ray r).Nonempty
          · refine (Set.finite_singleton (ray r ∩ pick r hne n)).subset ?_
            rintro W ⟨_, rfl⟩
            rfl
          · exact finite_empty.subset fun W ⟨h, _⟩ ↦ hne h
        exact hfin_set.preimage Subtype.val_injective.injOn
    · rintro n _ ⟨r, hne, rfl⟩
      exact ⟨pick r hne n, (subCover r).choose_spec.1
        (((subCover r).choose_spec.2.1.exists_surjective (hSubNe r hne)).choose n).property,
        inter_subset_right⟩⟩

/-- The uncountable petal bouquet is Eberlein compact (`some ⟨α, t⟩ ↦ t · e_α`, `∞ ↦ 0`). -/
theorem uncountablePetalBouquet_eberleinCompact :
    EberleinCompactSpace UncountablePetalBouquet := by
  classical
  have : CompactSpace UncountablePetalBouquet := UncountablePetalBouquet.compactSpace
  have : T2Space UncountablePetalBouquet := UncountablePetalBouquet.t2Space
  let e : UncountablePetalBouquet → (OmegaOne → ℝ) := fun z γ ↦ match z with
    | OnePoint.infty => 0
    | OnePoint.some ⟨α, t⟩ => if α = γ then t.val else 0
  have he_cont : Continuous e := by
    refine continuous_pi fun γ ↦ ?_
    rw [continuous_iff_continuousAt]
    rintro (_ | ⟨α, t⟩)
    · change Tendsto (fun z ↦ e z γ) (𝓝 OnePoint.infty) (𝓝 (e OnePoint.infty γ))
      rw [tendsto_nhds]
      intro U hUo h0U
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo 0 h0U
      let J : Set (Ioc (0 : ℝ) 1) := {b | ε / 2 ≤ b.val}
      have hJc : IsCompact J := by
        have hsub : Subtype.val '' J = Set.Icc (ε / 2) 1 := by
          ext x
          simp only [J, mem_image, mem_ofPred_eq, mem_Icc, Subtype.exists, mem_Ioc]
          constructor
          · rintro ⟨a, ⟨_, ha1⟩, ha0, rfl⟩; exact ⟨ha0, ha1⟩
          · rintro ⟨hx0, hx1⟩; exact ⟨x, ⟨by linarith, hx1⟩, hx0, rfl⟩
        rw [IsInducing.subtypeVal.isCompact_iff, hsub]
        exact isCompact_Icc
      let K : Set PetalBase := (UncountablePetalBouquet.petalMk γ) '' J
      have hKc : IsCompact K := hJc.image
        (@Topology.IsOpenEmbedding.sigmaMk OmegaOne (fun _ ↦ Ioc (0 : ℝ) 1) _ γ).continuous
      let W : Set UncountablePetalBouquet := (OnePoint.some '' K)ᶜ
      have hWo : IsOpen W := (hKc.image OnePoint.continuous_coe).isClosed.isOpen_compl
      have hWinf : (OnePoint.infty : UncountablePetalBouquet) ∈ W := by
        rintro ⟨p, _, h⟩; exact OnePoint.coe_ne_infty p h
      refine Filter.mem_of_superset (hWo.mem_nhds hWinf) ?_
      rintro (_ | ⟨a, b⟩) hw
      · exact h0U
      · by_cases ha : a = γ
        · subst ha
          have hlt : b.val < ε / 2 := by
            by_contra hge
            exact hw ⟨⟨a, b⟩, ⟨b, not_lt.1 hge, rfl⟩, rfl⟩
          have hval : e (OnePoint.some ⟨a, b⟩) a = b.val := by simp [e]
          change e (OnePoint.some ⟨a, b⟩) a ∈ U
          rw [hval]
          refine hball ?_
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos b.property.1]
          linarith
        · have hval : e (OnePoint.some ⟨a, b⟩) γ = 0 := by simp [e, ha]
          change e (OnePoint.some ⟨a, b⟩) γ ∈ U
          rw [hval]
          exact h0U
    · have hcomp : ContinuousAt (fun p : PetalBase ↦ e (OnePoint.some p) γ) ⟨α, t⟩ := by
        have hopenP : IsOpen (range (UncountablePetalBouquet.petalMk α)) :=
          (@Topology.IsOpenEmbedding.sigmaMk OmegaOne (fun _ ↦ Ioc (0 : ℝ) 1) _ α).isOpen_range
        have hev : (fun p : PetalBase ↦ e (OnePoint.some p) γ) =ᶠ[𝓝 ⟨α, t⟩]
            fun p ↦ if α = γ then p.snd.val else 0 := by
          filter_upwards [hopenP.mem_nhds ⟨t, rfl⟩] with p ⟨b, hb⟩
          subst hb
          rfl
        refine ContinuousAt.congr ?_ hev.symm
        by_cases hαγ : α = γ
        · simp only [hαγ, ite_true]
          have hc : Continuous (fun p : PetalBase ↦ p.snd.val) :=
            continuous_sigma_iff.2 fun _ ↦ continuous_subtype_val
          exact hc.continuousAt
        · simp only [hαγ, ite_false]
          exact continuousAt_const
      exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff (x := (⟨α, t⟩ : PetalBase))).1 hcomp
  have he_inj : Injective e := by
    rintro (_ | ⟨α₁, t₁⟩) (_ | ⟨α₂, t₂⟩) h
    · rfl
    · have h0 := congrFun h α₂
      simp only [e, ite_true] at h0
      linarith [t₂.property.1]
    · have h0 := congrFun h α₁
      simp only [e, ite_true] at h0
      linarith [t₁.property.1]
    · have h1 := congrFun h α₁
      simp only [e, ite_true] at h1
      have hα : α₁ = α₂ := by
        by_contra hne
        simp only [Ne.symm hne, ite_false] at h1
        linarith [t₁.property.1]
      subst hα
      simp only [ite_true] at h1
      exact congrArg OnePoint.some (Sigma.ext rfl (heq_of_eq (Subtype.ext h1)))
  have hc0 : ∀ (z : UncountablePetalBouquet) (ε : ℝ), 0 < ε → {γ | ε ≤ |e z γ|}.Finite := by
    rintro (_ | ⟨α, t⟩) ε hε
    · refine finite_empty.subset fun γ hγ ↦ ?_
      have : ε ≤ |(0 : ℝ)| := hγ
      rw [abs_zero] at this
      exact False.elim (not_lt_of_ge this hε)
    · refine (finite_singleton α).subset fun γ hγ ↦ ?_
      by_contra hne
      have : ε ≤ |(0 : ℝ)| := by simpa only [mem_ofPred_eq, e, Ne.symm hne, ite_false] using hγ
      rw [abs_zero] at this
      exact not_lt_of_ge this hε
  exact ⟨⟨inferInstance, inferInstance, OmegaOne, e,
    (he_cont.isClosedEmbedding he_inj).isEmbedding, hc0⟩⟩

/-- The uncountable petal bouquet has cardinality at most `𝔠`. -/
theorem uncountablePetalBouquet_cardinalityAtMostContinuum :
    #UncountablePetalBouquet ≤ 𝔠 := by
  have hω1 : #OmegaOne ≤ 𝔠 := by
    change Cardinal.mk (Ordinal.omega 1 : Ordinal.{0}).ToType ≤ 𝔠
    rw [Cardinal.mk_toType, Ordinal.card_omega]
    exact Cardinal.aleph_one_le_continuum
  have hI : #(Ioc (0 : ℝ) 1) ≤ 𝔠 :=
    (Cardinal.mk_le_of_injective Subtype.val_injective).trans (by rw [Cardinal.mk_real])
  have hbase : #PetalBase ≤ 𝔠 := by
    have heq : PetalBase ≃ OmegaOne × Ioc (0 : ℝ) 1 := Equiv.sigmaEquivProd _ _
    rw [Cardinal.mk_congr heq]
    exact cardinalityAtMostContinuum_prod hω1 hI
  have heq : UncountablePetalBouquet ≃ Option PetalBase := Equiv.refl _
  rw [Cardinal.mk_congr heq, Cardinal.mk_option]
  have h1c : (1 : Cardinal) ≤ 𝔠 :=
    le_of_lt (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum)
  exact (add_le_add hbase h1c).trans
    (by rw [Cardinal.add_eq_self (le_of_lt Cardinal.aleph0_lt_continuum)])

/-- The uncountable petal bouquet does not satisfy the countable chain condition. -/
theorem uncountablePetalBouquet_not_ccc :
    ¬∀ S : Set (Set UncountablePetalBouquet),
      (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id → S.Countable := fun hccc ↦ by
  let U : OmegaOne → Set UncountablePetalBouquet := fun α ↦
    OnePoint.some '' range (UncountablePetalBouquet.petalMk α)
  have hU_inj : Injective U := by
    intro α₁ α₂ h
    have hmem : OnePoint.some (⟨α₁, ⟨1, right_mem_Ioc.2 zero_lt_one⟩⟩ : PetalBase) ∈ U α₂ := by
      rw [← h]
      exact ⟨⟨α₁, ⟨1, right_mem_Ioc.2 zero_lt_one⟩⟩, ⟨_, rfl⟩, rfl⟩
    obtain ⟨_, ⟨_, rfl⟩, heq⟩ := hmem
    exact (congrArg Sigma.fst (OnePoint.coe_injective heq)).symm
  have hS_c : (range U).Countable := by
    refine hccc (range U) ?_ ?_
    · rintro _ ⟨α, rfl⟩
      refine ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _
          (@Topology.IsOpenEmbedding.sigmaMk OmegaOne (fun _ ↦ Ioc (0 : ℝ) 1) _ α).isOpen_range,
        ⟨OnePoint.some ⟨α, ⟨1, right_mem_Ioc.2 zero_lt_one⟩⟩,
          ⟨⟨α, ⟨1, right_mem_Ioc.2 zero_lt_one⟩⟩, ⟨_, rfl⟩, rfl⟩⟩⟩
    · rintro _ ⟨α₁, rfl⟩ _ ⟨α₂, rfl⟩ hne
      rw [Function.onFun, id_eq, id_eq, disjoint_left]
      rintro _ ⟨_, ⟨_, rfl⟩, rfl⟩ ⟨_, ⟨_, rfl⟩, heq⟩
      exact hne (congrArg U (congrArg Sigma.fst (OnePoint.coe_injective heq)).symm)
  have hU_univ : (Set.univ : Set OmegaOne).Countable := by
    simpa only [preimage_range] using hS_c.preimage hU_inj
  exact (not_countable_iff.2 OmegaOne.instUncountable) (Set.countable_univ_iff.1 hU_univ)

/-- The uncountable petal bouquet is not first countable (at `∞`). -/
theorem uncountablePetalBouquet_not_firstCountable :
    ¬FirstCountableTopology UncountablePetalBouquet := fun _ ↦ by
  obtain ⟨S, hS_bas, _⟩ := Filter.exists_antitone_basis
    (𝓝 (OnePoint.infty : UncountablePetalBouquet))
  have hfin : ∀ n : ℕ, ∃ F : Finset OmegaOne,
      ∀ α : OmegaOne, α ∉ F →
        OnePoint.some (⟨α, ⟨1, right_mem_Ioc.2 zero_lt_one⟩⟩ : PetalBase) ∈ S n := by
    intro n
    obtain ⟨U, hUS, hUo, hinfU⟩ := mem_nhds_iff.1 (hS_bas.mem_of_mem (i := n) trivial)
    have hKc : IsCompact ((OnePoint.some : PetalBase → UncountablePetalBouquet) ⁻¹' Uᶜ) :=
      ((OnePoint.isOpen_iff_of_mem hinfU).1 hUo).2
    have hfin_set :
        (Sigma.fst '' ((OnePoint.some : PetalBase → UncountablePetalBouquet) ⁻¹' Uᶜ)).Finite := by
      obtain ⟨F, hFcov⟩ := hKc.elim_finite_subcover
        (fun α : OmegaOne ↦ range (UncountablePetalBouquet.petalMk α))
        (fun α ↦
          (@Topology.IsOpenEmbedding.sigmaMk OmegaOne (fun _ ↦ Ioc (0 : ℝ) 1) _ α).isOpen_range)
        (fun ⟨α, t⟩ _ ↦ mem_iUnion.2 ⟨α, ⟨t, rfl⟩⟩)
      refine F.finite_toSet.subset ?_
      rintro _ ⟨⟨α, t⟩, hp, rfl⟩
      obtain ⟨β, hβF, ⟨_, hEq⟩⟩ := mem_iUnion₂.1 (hFcov hp)
      have hαβ : β = α := congrArg Sigma.fst hEq
      exact hαβ ▸ hβF
    refine ⟨hfin_set.toFinset, fun α hα ↦ hUS ?_⟩
    by_contra hnot
    exact hα (hfin_set.mem_toFinset.2 ⟨⟨α, ⟨1, right_mem_Ioc.2 zero_lt_one⟩⟩, hnot, rfl⟩)
  choose F hF using hfin
  have hUc : (⋃ n : ℕ, (F n : Set OmegaOne)).Countable :=
    countable_iUnion fun n ↦ (F n).countable_toSet
  have hne : ((⋃ n : ℕ, (F n : Set OmegaOne))ᶜ).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    have hc : Countable OmegaOne := Set.countable_univ_iff.1 (hemp ▸ hUc)
    exact (not_countable_iff.2 OmegaOne.instUncountable) hc
  obtain ⟨α, hα⟩ := hne
  let p : PetalBase := ⟨α, ⟨1, right_mem_Ioc.2 zero_lt_one⟩⟩
  let W : Set UncountablePetalBouquet := ({OnePoint.some p})ᶜ
  have hWo : IsOpen W := isClosed_singleton.isOpen_compl
  have hWinf : (OnePoint.infty : UncountablePetalBouquet) ∈ W := fun h ↦
    OnePoint.coe_ne_infty p h.symm
  obtain ⟨n, _, hnW⟩ := hS_bas.mem_iff.1 (hWo.mem_nhds hWinf)
  have hαFn : α ∉ F n := fun h ↦ hα (mem_iUnion.2 ⟨n, h⟩)
  exact hnW (hF n α hαFn) rfl

private theorem uncountablePetalBouquet_subspace_paracompact_of_mem_infty
    (S : Set UncountablePetalBouquet) (hinf : (OnePoint.infty : UncountablePetalBouquet) ∈ S) :
    ParacompactSpace S := by
  classical
  have : CompactSpace UncountablePetalBouquet := UncountablePetalBouquet.compactSpace
  have : T2Space UncountablePetalBouquet := UncountablePetalBouquet.t2Space
  have : RegularSpace S := inferInstance
  refine paracompactSpace_of_sigma_locallyFinite fun U hUo hUcov ↦ ?_
  have hmem_inf : (⟨OnePoint.infty, hinf⟩ : S) ∈ ⋃₀ U := by rw [hUcov]; trivial
  obtain ⟨u₀, hu₀U, hinf_u₀⟩ := mem_sUnion.1 hmem_inf
  obtain ⟨W, hWo, hWeq⟩ := isOpen_induced_iff.1 (hUo u₀ hu₀U)
  have hinfW : (OnePoint.infty : UncountablePetalBouquet) ∈ W := by
    have : (⟨OnePoint.infty, hinf⟩ : S) ∈ Subtype.val ⁻¹' W := hWeq.symm ▸ hinf_u₀
    exact this
  have hKc : IsCompact (OnePoint.some ⁻¹' Wᶜ : Set PetalBase) :=
    ((OnePoint.isOpen_iff_of_mem hinfW).1 hWo).2
  obtain ⟨F, hFcov⟩ := hKc.elim_finite_subcover
    (fun α : OmegaOne ↦ range (UncountablePetalBouquet.petalMk α))
    (fun α ↦
      (@Topology.IsOpenEmbedding.sigmaMk OmegaOne (fun _ ↦ Ioc (0 : ℝ) 1) _ α).isOpen_range)
    (fun ⟨α, t⟩ _ ↦ mem_iUnion.2 ⟨α, ⟨t, rfl⟩⟩)
  let R : Set S := {s : S | ∃ α ∈ F, ∃ t : Ioc (0 : ℝ) 1,
    s.val = OnePoint.some ⟨α, t⟩}
  have hrem_sub : u₀ᶜ ⊆ R := by
    rintro ⟨_ | ⟨α, t⟩, hs⟩ hnot
    · exact False.elim (hnot hinf_u₀)
    · have hnotW : OnePoint.some ⟨α, t⟩ ∉ W := fun hW ↦ hnot (by
        change (⟨OnePoint.some ⟨α, t⟩, hs⟩ : S) ∈ u₀
        rw [← hWeq]; exact hW)
      obtain ⟨β, hβF, ⟨_, hEq⟩⟩ := mem_iUnion₂.1 (hFcov hnotW)
      have hαβ : β = α := congrArg Sigma.fst hEq
      exact ⟨α, hαβ ▸ hβF, t, rfl⟩
  let proj : R → (F × Ioc (0 : ℝ) 1) := fun x ↦
    ⟨⟨x.property.choose, x.property.choose_spec.1⟩, x.property.choose_spec.2.choose⟩
  have hproj_emb : IsEmbedding proj := by
    let back : (F × Ioc (0 : ℝ) 1) → UncountablePetalBouquet :=
      fun p ↦ OnePoint.some ⟨p.fst.val, p.snd⟩
    have hback : back ∘ proj = fun x : R ↦ x.val.val := by
      funext x; exact x.property.choose_spec.2.choose_spec.symm
    have hemb_back : IsEmbedding back := by
      refine OnePoint.isOpenEmbedding_coe.isEmbedding.comp ?_
      have hcont : Continuous (fun p : F × Ioc (0 : ℝ) 1 ↦ (⟨p.fst.val, p.snd⟩ : PetalBase)) := by
        rw [continuous_iff_continuousAt]
        rintro ⟨⟨α, hαF⟩, t⟩
        have hopen : IsOpen (({⟨α, hαF⟩} : Set F) ×ˢ (Set.univ : Set (Ioc (0 : ℝ) 1))) :=
          (isOpen_discrete _).prod isOpen_univ
        have hev : (fun p : F × Ioc (0 : ℝ) 1 ↦ (⟨p.fst.val, p.snd⟩ : PetalBase)) =ᶠ[𝓝
            (⟨α, hαF⟩, t)] fun p ↦ ⟨α, p.snd⟩ := by
          filter_upwards [hopen.mem_nhds ⟨rfl, trivial⟩] with ⟨a, b⟩ ⟨ha, _⟩
          have ha' : a = ⟨α, hαF⟩ := ha
          rw [ha']
        exact (continuous_sigmaMk.comp continuous_snd).continuousAt.congr hev.symm
      have hopen : IsOpenMap (fun p : F × Ioc (0 : ℝ) 1 ↦ (⟨p.fst.val, p.snd⟩ : PetalBase)) := by
        intro V hVo
        rw [isOpen_sigma_iff]
        intro α
        by_cases hαF : α ∈ F
        · have : (UncountablePetalBouquet.petalMk α) ⁻¹'
              ((fun p : F × Ioc (0 : ℝ) 1 ↦ (⟨p.fst.val, p.snd⟩ : PetalBase)) '' V) =
              (fun t ↦ (⟨α, hαF⟩, t)) ⁻¹' V := by
            ext t
            simp only [mem_preimage, mem_image]
            constructor
            · rintro ⟨⟨⟨β, hβF⟩, s⟩, hmem, hEq⟩
              have hβα : β = α := congrArg Sigma.fst hEq
              subst hβα
              have hst : s = t := eq_of_heq (Sigma.mk.inj_iff.1 hEq).2
              subst hst
              exact hmem
            · intro hmem
              exact ⟨(⟨α, hαF⟩, t), hmem, rfl⟩
          change IsOpen ((UncountablePetalBouquet.petalMk α) ⁻¹' _)
          rw [this]
          exact hVo.preimage (continuous_const.prodMk continuous_id)
        · have : (UncountablePetalBouquet.petalMk α) ⁻¹'
              ((fun p : F × Ioc (0 : ℝ) 1 ↦ (⟨p.fst.val, p.snd⟩ : PetalBase)) '' V) = ∅ := by
            ext t
            simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
            rintro ⟨⟨⟨β, hβF⟩, _⟩, _, hEq⟩
            have hβα : β = α := congrArg Sigma.fst hEq
            exact hαF (hβα ▸ hβF)
          change IsOpen ((UncountablePetalBouquet.petalMk α) ⁻¹' _)
          rw [this]
          exact isOpen_empty
      have hinj : Injective (fun p : F × Ioc (0 : ℝ) 1 ↦ (⟨p.fst.val, p.snd⟩ : PetalBase)) := by
        rintro ⟨⟨α₁, _⟩, t₁⟩ ⟨⟨α₂, _⟩, t₂⟩ hEq
        have hα : α₁ = α₂ := congrArg Sigma.fst hEq
        subst hα
        have ht : t₁ = t₂ := eq_of_heq (Sigma.mk.inj_iff.1 hEq).2
        rw [ht]
      exact (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        hcont hinj hopen).isEmbedding
    have hcomp : IsEmbedding (back ∘ proj) := by
      rw [hback]; exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact hemb_back.of_comp_iff.1 hcomp
  have : SecondCountableTopology R := hproj_emb.isInducing.secondCountableTopology
  have : LindelofSpace R := inferInstance
  have hR_lin : IsLindelof R := isLindelof_iff_lindelofSpace.2 inferInstance
  obtain ⟨Usub, hUsub_sub, hUsub_c, hUsub_cov⟩ :=
    hR_lin.elim_countable_subcover_image (c := id) hUo (by
      simpa only [id_eq, ← sUnion_eq_biUnion, hUcov] using subset_univ R)
  have hUsub_cov' : R ⊆ ⋃₀ Usub := by
    simpa only [id_eq, ← sUnion_eq_biUnion] using hUsub_cov
  let Usub' : Set (Set S) := insert u₀ Usub
  have hUsub'_c : Usub'.Countable := hUsub_c.insert u₀
  have hUsub'_ne : Usub'.Nonempty := ⟨u₀, mem_insert _ _⟩
  let V : ℕ → Set (Set S) := fun n ↦ {((hUsub'_c.exists_surjective hUsub'_ne).choose n).val}
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro n v hv
    rw [mem_singleton_iff.1 hv]
    have hmem := ((hUsub'_c.exists_surjective hUsub'_ne).choose n).property
    rcases mem_insert_iff.1 hmem with hmem0 | hmem'
    · rw [hmem0]; exact hUo u₀ hu₀U
    · exact hUo _ (hUsub_sub hmem')
  · ext s
    simp only [mem_iUnion, mem_sUnion, mem_univ, iff_true]
    by_cases hs0 : s ∈ u₀
    · obtain ⟨n, hn⟩ := (hUsub'_c.exists_surjective hUsub'_ne).choose_spec ⟨u₀, mem_insert _ _⟩
      exact ⟨n, u₀, by simp [V, congrArg Subtype.val hn], hs0⟩
    · obtain ⟨u, huUsub, hsu⟩ := mem_sUnion.1 (hUsub_cov' (hrem_sub hs0))
      obtain ⟨n, hn⟩ := (hUsub'_c.exists_surjective hUsub'_ne).choose_spec
        ⟨u, mem_insert_of_mem _ huUsub⟩
      exact ⟨n, u, by simp [V, congrArg Subtype.val hn], hsu⟩
  · intro n s
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    exact ((Set.finite_singleton
      (((hUsub'_c.exists_surjective hUsub'_ne).choose n).val)).preimage
      Subtype.val_injective.injOn).subset fun v _ ↦ by
        change v.val = ((hUsub'_c.exists_surjective hUsub'_ne).choose n).val
        exact v.property
  · intro n v hv
    rw [mem_singleton_iff.1 hv]
    have hmem := ((hUsub'_c.exists_surjective hUsub'_ne).choose n).property
    rcases mem_insert_iff.1 hmem with hmem0 | hmem'
    · rw [hmem0]; exact ⟨u₀, hu₀U, Subset.rfl⟩
    · exact ⟨_, hUsub_sub hmem', Subset.rfl⟩

private theorem uncountablePetalBouquet_subspace_paracompact_of_notMem_infty
    (S : Set UncountablePetalBouquet) (hinf : (OnePoint.infty : UncountablePetalBouquet) ∉ S) :
    ParacompactSpace S := by
  classical
  have : CompactSpace UncountablePetalBouquet := UncountablePetalBouquet.compactSpace
  have : T2Space UncountablePetalBouquet := UncountablePetalBouquet.t2Space
  have : RegularSpace S := inferInstance
  refine paracompactSpace_of_sigma_locallyFinite fun U hUo hUcov ↦ ?_
  let petal : OmegaOne → Set S := fun α ↦ {s : S | ∃ t : Ioc (0 : ℝ) 1,
    s.val = OnePoint.some ⟨α, t⟩}
  have hpetal_open : ∀ α, IsOpen (petal α) := fun α ↦ by
    rw [isOpen_induced_iff]
    refine ⟨OnePoint.some '' range (UncountablePetalBouquet.petalMk α),
      OnePoint.isOpenEmbedding_coe.isOpenMap _
        (@Topology.IsOpenEmbedding.sigmaMk OmegaOne (fun _ ↦ Ioc (0 : ℝ) 1) _ α).isOpen_range,
      ?_⟩
    ext ⟨z, hs⟩
    cases z with
    | none =>
      simp only [petal, mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨p, _, h⟩; exact False.elim (OnePoint.coe_ne_infty p h)
      · rintro ⟨t, h⟩; exact False.elim (OnePoint.coe_ne_infty _ h.symm)
    | some p =>
      rcases p with ⟨β, t⟩
      simp only [petal, mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨s, rfl⟩, h⟩
        have h' := OnePoint.coe_injective h
        exact ⟨s, congrArg OnePoint.some h'.symm⟩
      · rintro ⟨s, h⟩
        exact ⟨UncountablePetalBouquet.petalMk α s, ⟨s, rfl⟩, h.symm⟩
  have hpetal_lin : ∀ α, IsLindelof (petal α) := fun α ↦ by
    let proj : petal α → Ioc (0 : ℝ) 1 := fun x ↦ x.property.choose
    have hproj_emb : IsEmbedding proj := by
      have hback : (fun t : Ioc (0 : ℝ) 1 ↦ OnePoint.some (⟨α, t⟩ : PetalBase)) ∘ proj =
          fun x : petal α ↦ x.val.val := by
        funext x; exact x.property.choose_spec.symm
      have hemb_back :
          IsEmbedding (fun t : Ioc (0 : ℝ) 1 ↦ OnePoint.some (⟨α, t⟩ : PetalBase)) :=
        OnePoint.isOpenEmbedding_coe.isEmbedding.comp
          (@Topology.IsOpenEmbedding.sigmaMk OmegaOne (fun _ ↦ Ioc (0 : ℝ) 1) _ α).isEmbedding
      have hcomp : IsEmbedding ((fun t : Ioc (0 : ℝ) 1 ↦ OnePoint.some (⟨α, t⟩ : PetalBase)) ∘
          proj) := by
        rw [hback]; exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
      exact hemb_back.of_comp_iff.1 hcomp
    have : SecondCountableTopology (petal α) := hproj_emb.isInducing.secondCountableTopology
    have : LindelofSpace (petal α) := inferInstance
    exact isLindelof_iff_lindelofSpace.2 inferInstance
  let subCover := fun α ↦ (hpetal_lin α).elim_countable_subcover_image (c := id) hUo
    (by simpa only [id_eq, ← sUnion_eq_biUnion, hUcov] using subset_univ (petal α))
  have hSubNe : ∀ α, (petal α).Nonempty → (subCover α).choose.Nonempty := fun α ⟨s, hs⟩ ↦ by
    obtain ⟨u, hu, _⟩ := mem_iUnion₂.1 ((subCover α).choose_spec.2.2 hs)
    exact ⟨u, hu⟩
  let pick (α : OmegaOne) (hne : (petal α).Nonempty) (n : ℕ) : Set S :=
    (((subCover α).choose_spec.2.1.exists_surjective (hSubNe α hne)).choose n).val
  let V : ℕ → Set (Set S) := fun n ↦
    {W | ∃ α : OmegaOne, ∃ hne : (petal α).Nonempty, W = petal α ∩ pick α hne n}
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · rintro n _ ⟨α, hne, rfl⟩
    exact (hpetal_open α).inter (hUo _ ((subCover α).choose_spec.1
      (((subCover α).choose_spec.2.1.exists_surjective (hSubNe α hne)).choose n).property))
  · ext s
    simp only [mem_iUnion, mem_sUnion, mem_univ, iff_true]
    rcases s with ⟨z, hs⟩
    cases z with
    | none => exact False.elim (hinf hs)
    | some p =>
      rcases p with ⟨α, t⟩
      have hsp : (⟨OnePoint.some ⟨α, t⟩, hs⟩ : S) ∈ petal α := ⟨t, rfl⟩
      have hne : (petal α).Nonempty := ⟨_, hsp⟩
      obtain ⟨u, hu, hsu⟩ := mem_iUnion₂.1 ((subCover α).choose_spec.2.2 hsp)
      obtain ⟨n, hn⟩ :=
        ((subCover α).choose_spec.2.1.exists_surjective (hSubNe α hne)).choose_spec ⟨u, hu⟩
      refine ⟨n, petal α ∩ u, ⟨α, hne, ?_⟩, ⟨hsp, hsu⟩⟩
      have hpeq : pick α hne n = u := congrArg Subtype.val hn
      rw [hpeq]
  · intro n s
    rcases s with ⟨z, hs⟩
    cases z with
    | none => exact False.elim (hinf hs)
    | some p =>
      rcases p with ⟨α, t⟩
      refine ⟨petal α, (hpetal_open α).mem_nhds ⟨t, rfl⟩, ?_⟩
      have hsub : {v : V n | (v.val ∩ petal α).Nonempty} ⊆
          {v : V n | ∃ hne : (petal α).Nonempty, v.val = petal α ∩ pick α hne n} := by
        rintro ⟨W, α', hne', rfl⟩ ⟨⟨z', _⟩, ⟨⟨_, heq1⟩, _⟩, ⟨_, heq2⟩⟩
        have hα' : α' = α :=
          congrArg Sigma.fst (OnePoint.coe_injective (heq1.symm.trans heq2))
        subst hα'
        exact ⟨hne', rfl⟩
      refine Set.Finite.subset ?_ hsub
      have hfin_set :
          {W : Set S | ∃ hne : (petal α).Nonempty, W = petal α ∩ pick α hne n}.Finite := by
        by_cases hne : (petal α).Nonempty
        · refine (Set.finite_singleton (petal α ∩ pick α hne n)).subset ?_
          rintro W ⟨_, rfl⟩
          rfl
        · exact finite_empty.subset fun W ⟨h, _⟩ ↦ hne h
      exact hfin_set.preimage Subtype.val_injective.injOn
  · rintro n _ ⟨α, hne, rfl⟩
    exact ⟨pick α hne n, (subCover α).choose_spec.1
      (((subCover α).choose_spec.2.1.exists_surjective (hSubNe α hne)).choose n).property,
      inter_subset_right⟩

/-- The uncountable petal bouquet is hereditarily paracompact. -/
theorem uncountablePetalBouquet_hereditarilyParacompact :
    HereditarilyParacompactSpace UncountablePetalBouquet := ⟨fun S ↦ by
  by_cases hinf : (OnePoint.infty : UncountablePetalBouquet) ∈ S
  · exact uncountablePetalBouquet_subspace_paracompact_of_mem_infty S hinf
  · exact uncountablePetalBouquet_subspace_paracompact_of_notMem_infty S hinf⟩

end TopologyByExample.CompactHausdorff
