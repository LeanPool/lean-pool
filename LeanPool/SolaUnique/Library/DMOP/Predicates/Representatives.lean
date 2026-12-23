/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
public import LeanPool.SolaUnique.Library.Capacity.Representative.Existence
public import LeanPool.SolaUnique.Library.Capacity.Outer.Union
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.Weak.ZeroExtension
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Order.Real
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph

/-!
# Truncation representatives

An a.e.-measurable `u` on the bounded open `Ω` all of whose truncations `T_k u`, `k > 0`, have
`W^{1,p}_0(Ω)` classes has compatible truncation representatives `G`, `U` (step-0
`TruncationRep`), with `G` unique a.e. and `U` unique quasi everywhere on `Ω`
`exists_truncationRep`.

Route. Let `v_m` be the classes of `T_{m+1} u`, `m ∈ ℕ`.
* Gradients (`DP1_grad_trunc`): if `v` has value `T_k u` and `w` value `T_m u`, `k ≤ m`, the
  truncation `T_k w` (`exists_truncation`) has value `T_k T_m u = T_k u`, so by uniqueness of
  weak gradients (`sobolev_ofLp_grad_ae_eq`, from `weakGradient_ae_eq`) `Dv = 1_{|u| < k} Dw` a.e.
  `G(x) := Dv_{⌊|u'(x)|⌋}(x)` for a measurable version `u'` of `u` is Borel, and the clause
  `Dv = 1_{|u| < k} G` follows by comparing `v` with each `v_j`.
* Values: `f_m` is a Borel quasi continuous representative (`exists_preciseRep`) of the zero
  extension (`exists_zeroExtension`) of `v_m`. For `j ≤ m`, `T_{j+1} ∘ f_m` and `f_j` are quasi
  continuous and agree a.e., so they agree off a polar set (`qe_eq_of_ae_eq`); the union `B` of
  these sets is polar (`wholeCap_iUnion_le`) and Lebesgue null. `U := limsup_m f_m` (in `EReal`)
  is Borel; off `B` the clip of `U` at height `k ≤ m + 1` is `T_k ∘ f_m` (`DP1_clip_limsup`, a
  monotone continuous map commutes with `limsup`), and a.e. on `Ω` the sequence `f_m = T_{m+1} u`
  is eventually `u`, so `U = u` a.e. Any quasi continuous version of the class of `T_k u` agrees
  with `T_k ∘ f_m` quasi everywhere on `Ω` (`qe_eq_of_ae_eq`), hence with the clip of `U`.
* Uniqueness: the gradient clauses of two representative pairs at the heights `j + 1` give
  `1_{|u| < j+1} G = 1_{|u| < j+1} G'` a.e.; testing the quasi-continuity clauses of both pairs
  with `f_j` gives equal clips of `U` and `U'` at every height `j + 1` quasi everywhere on `Ω`, and
  extended reals with equal clips at all integer heights are equal (`DP1_eq_of_clip`).
-/

public section

section DP1Helpers

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

/-- Truncating at a larger height first does not change a truncation: `T_k ∘ T_m = T_k` for
`k ≤ m`. -/
theorem DP1_trunc_trunc {k m : ℝ} (hk : 0 < k) (hm : 0 < m) (hkm : k ≤ m) (t : ℝ) :
    trunc k hk (trunc m hm t) = trunc k hk t := by
  simp only [trunc, max_def, min_def]
  split_ifs <;> linarith

/-- For `k ≤ m`, `|T_m t| < k` iff `|t| < k`. -/
theorem DP1_abs_trunc_lt_iff {k m : ℝ} (_hk : 0 < k) (hm : 0 < m) (hkm : k ≤ m) (t : ℝ) :
    |trunc m hm t| < k ↔ |t| < k := by
  simp only [trunc, max_def, min_def, abs_lt]
  split_ifs <;> constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A truncation fixes the points strictly below its height. -/
theorem DP1_trunc_eq_self {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : |t| < k) : trunc k hk t = t := by
  rw [abs_lt] at ht
  simp only [trunc]
  rw [min_eq_left ht.2.le, max_eq_right ht.1.le]

/-- A truncation fixes `0`. -/
theorem DP1_trunc_zero {k : ℝ} (hk : 0 < k) : trunc k hk 0 = 0 := by
  simp only [trunc]
  rw [min_eq_left hk.le, max_eq_right (by linarith)]

/-- A truncation is continuous. -/
theorem DP1_continuous_trunc {k : ℝ} (hk : 0 < k) : Continuous (trunc k hk) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- The extended-real clip of a real number is the real truncation. -/
theorem DP1_clip_coe {k : ℝ} (hk : 0 < k) (t : ℝ) :
    max ((-k : ℝ) : EReal) (min (k : EReal) (t : EReal)) = ((trunc k hk t : ℝ) : EReal) := by
  rw [trunc, EReal.coe_strictMono.monotone.map_max, EReal.coe_strictMono.monotone.map_min,
    min_comm]

/-- The extended-real clip at a height `k ≥ 0` is finite. -/
theorem DP1_clip_coe_toReal {k : ℝ} (hk : 0 ≤ k) (y : EReal) :
    (((max ((-k : ℝ) : EReal) (min (k : EReal) y)).toReal : ℝ) : EReal) =
      max ((-k : ℝ) : EReal) (min (k : EReal) y) := by
  refine EReal.coe_toReal ?_ ?_
  · refine ne_top_of_le_ne_top (EReal.coe_ne_top k) (max_le ?_ (min_le_left _ _))
    exact EReal.coe_le_coe_iff.2 (by linarith)
  · exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-k)) (le_max_left _ _)

/-- Two extended reals whose clips agree at every integer height `m + 1` are equal. -/
theorem DP1_eq_of_clip {a b : EReal}
    (h : ∀ m : ℕ, (max ((-((m : ℝ) + 1) : ℝ) : EReal) (min (((m : ℝ) + 1 : ℝ) : EReal) a)).toReal =
      (max ((-((m : ℝ) + 1) : ℝ) : EReal) (min (((m : ℝ) + 1 : ℝ) : EReal) b)).toReal) :
    a = b := by
  have key : ∀ a b : EReal, a < b → ∃ m : ℕ,
      max ((-((m : ℝ) + 1) : ℝ) : EReal) (min (((m : ℝ) + 1 : ℝ) : EReal) a) <
        max ((-((m : ℝ) + 1) : ℝ) : EReal) (min (((m : ℝ) + 1 : ℝ) : EReal) b) := by
    intro a b hab
    obtain ⟨r, har, hrb⟩ := EReal.lt_iff_exists_real_btwn.1 hab
    obtain ⟨m, hm⟩ := exists_nat_gt |r|
    have h1 : -((m : ℝ) + 1) < r := by
      have := neg_abs_le r
      linarith
    have h2 : r < (m : ℝ) + 1 := by
      have := le_abs_self r
      linarith
    refine ⟨m, lt_of_lt_of_le (b := (r : EReal)) ?_ ?_⟩
    · exact max_lt (EReal.coe_lt_coe_iff.2 h1) (lt_of_le_of_lt (min_le_right _ _) har)
    · exact le_trans (le_of_lt (lt_min (EReal.coe_lt_coe_iff.2 h2) hrb)) (le_max_right _ _)
  have hpos : ∀ m : ℕ, (0 : ℝ) ≤ (m : ℝ) + 1 := fun m => by positivity
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hab
  · obtain ⟨m, hm⟩ := key a b hab
    rw [← DP1_clip_coe_toReal (hpos m) a, ← DP1_clip_coe_toReal (hpos m) b, h m] at hm
    exact lt_irrefl _ hm
  · obtain ⟨m, hm⟩ := key b a hab
    rw [← DP1_clip_coe_toReal (hpos m) a, ← DP1_clip_coe_toReal (hpos m) b, h m] at hm
    exact lt_irrefl _ hm

/-- The clip at height `k` of the `limsup` of a sequence compatible under truncation is the
truncation at height `k` of any term of index `m` with `k ≤ m + 1`. -/
theorem DP1_clip_limsup {s : ℕ → ℝ}
    (hs : ∀ j m : ℕ, j ≤ m →
      trunc ((j : ℝ) + 1) (Nat.cast_add_one_pos j) (s m) = s j)
    {k : ℝ} (hk : 0 < k) {m : ℕ} (hkm : k ≤ (m : ℝ) + 1) :
    (max ((-k : ℝ) : EReal) (min (k : EReal) (limsup (fun i => (s i : EReal)) atTop))).toReal =
      trunc k hk (s m) := by
  have hmono : Monotone (fun y : EReal => max ((-k : ℝ) : EReal) (min (k : EReal) y)) :=
    fun a b hab => max_le_max le_rfl (min_le_min le_rfl hab)
  have hcont : Continuous (fun y : EReal => max ((-k : ℝ) : EReal) (min (k : EReal) y)) :=
    continuous_const.max (continuous_const.min continuous_id)
  rw [hmono.map_limsup_of_continuousAt _ hcont.continuousAt]
  have hev : ∀ᶠ i in atTop,
      ((fun y : EReal => max ((-k : ℝ) : EReal) (min (k : EReal) y)) ∘
        (fun i => (s i : EReal))) i = ((trunc k hk (s m) : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop m] with i hi
    simp only [Function.comp_apply]
    rw [DP1_clip_coe hk, ← hs m i hi, DP1_trunc_trunc hk _ hkm]
  rw [Filter.limsup_congr hev, limsup_const, EReal.toReal_coe]

/-- A continuous function of a quasi continuous function is quasi continuous on every subset. -/
theorem DP1_qc_comp {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {S T : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {g : ℝ → ℝ} (hf : IsQuasiContinuousOn p T f) (hST : S ⊆ T)
    (hg : Continuous g) : IsQuasiContinuousOn p S (fun x => g (f x)) := by
  intro ε hε
  obtain ⟨O, hO, hcap, hcont⟩ := hf ε hε
  exact ⟨O, hO, hcap, hg.comp_continuousOn (hcont.mono (Set.sdiff_subset_sdiff_left hST))⟩

/-- A function quasi continuous on a set is quasi continuous on every subset. -/
theorem DP1_qc_mono {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {S T : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : IsQuasiContinuousOn p T f) (hST : S ⊆ T) :
    IsQuasiContinuousOn p S f := by
  intro ε hε
  obtain ⟨O, hO, hcap, hcont⟩ := hf ε hε
  exact ⟨O, hO, hcap, hcont.mono (Set.sdiff_subset_sdiff_left hST)⟩

/-- Two functions quasi continuous on `ℝⁿ` that agree a.e. differ only on a polar set. -/
theorem DP1_isPolar_ne {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {f h : (Fin n → ℝ) → ℝ} (hf : IsQuasiContinuousOn p Set.univ f)
    (hh : IsQuasiContinuousOn p Set.univ h) (he : f =ᵐ[volume] h) :
    IsPolar p {x | f x ≠ h x} := by
  have hq := Capacity.qe_eq_of_ae_eq hp (⊤ : TopologicalSpace.Opens (Fin n → ℝ))
    (f := f) (h := h) (by rwa [TopologicalSpace.Opens.coe_top])
    (by rwa [TopologicalSpace.Opens.coe_top])
    (by rwa [TopologicalSpace.Opens.coe_top, Measure.restrict_univ])
  refine isPolar_mono (fun x hx => ?_) hq
  exact ⟨by simp, hx⟩

/-- Gradient of a lower truncation: if `v` has value `T_k u` and `w` has value `T_m u`,
`k ≤ m`, then `Dv = 1_{|u| < k} Dw` a.e. on `Ω`. -/
theorem DP1_grad_trunc {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {u : (Fin n → ℝ) → ℝ} {k m : ℝ} (hk : 0 < k) (hm : 0 < m) (hkm : k ≤ m)
    {v w : SobolevSpace Ω p}
    (hv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x))
    (hw : w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc m hm (u x)) :
    (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => if |u x| < k then WithLp.ofLp (w.grad x) else 0 := by
  obtain ⟨z, hz, -⟩ := exists_truncation k hk w
  have hzv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] z.value := by
    filter_upwards [hz.1, hv, hw] with x h1 h2 h3
    rw [h1, h2, h3, DP1_trunc_trunc hk hm hkm]
  filter_upwards [sobolev_ofLp_grad_ae_eq hzv, hz.2, hw] with x h1 h2 h3
  rw [h1, h2, h3]
  by_cases hx : |u x| < k
  · simp [hx, (DP1_abs_trunc_lt_iff hk hm hkm (u x)).2 hx]
  · simp [hx, mt (DP1_abs_trunc_lt_iff hk hm hkm (u x)).1 hx]

end PLaplace.DMOP

end DP1Helpers

open MeasureTheory Filter Topology
open scoped ContDiff BoundedContinuousFunction

namespace PLaplace.DMOP

/-- An a.e.-measurable `u` on the bounded open `Ω` all of whose truncations `T_k u`, `k > 0`, lie
in `W^{1,p}_0(Ω)` has compatible truncation representatives `G`, `U`; `G` is unique a.e. on `Ω` and
`U` quasi everywhere on `Ω`. -/
theorem exists_truncationRep {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (u : (Fin n → ℝ) → ℝ) (hu : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hT : ∀ (k : ℝ) (hk : 0 < k), ∃ v ∈ zeroTraceSubspace Ω p,
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x))) :
    ∃ (G : (Fin n → ℝ) → (Fin n → ℝ)) (U : (Fin n → ℝ) → EReal),
      TruncationRep hn Ω hΩ p hp u G U ∧
      ∀ (G' : (Fin n → ℝ) → (Fin n → ℝ)) (U' : (Fin n → ℝ) → EReal),
        TruncationRep hn Ω hΩ p hp u G' U' →
        G =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] G' ∧
          QuasiEverywhereOn p (Ω : Set (Fin n → ℝ)) (fun x => U x = U' x) := by
  classical
  have hn0 : 0 < n := by omega
  have hΩm : MeasurableSet (Ω : Set (Fin n → ℝ)) := Ω.isOpen.measurableSet
  have hpos : ∀ m : ℕ, (0 : ℝ) < (m : ℝ) + 1 := fun m => Nat.cast_add_one_pos m
  -- the classes `v_m` of the integer truncations `T_{m+1} u`
  choose V hVmem hVval using fun m : ℕ => hT ((m : ℝ) + 1) (hpos m)
  -- Borel quasi continuous representatives `f m` of their zero extensions
  obtain ⟨Z, hZ⟩ := exists_zeroExtension Ω p
  have hfex : ∀ m : ℕ, ∃ g : (Fin n → ℝ) → ℝ,
      Measurable g ∧ IsQuasiContinuousRep p (Z ⟨V m, hVmem m⟩) g := fun m => by
    obtain ⟨g, h1, h2, -⟩ := Capacity.exists_preciseRep hn0 hp (Z ⟨V m, hVmem m⟩)
    exact ⟨g, h1, h2⟩
  choose f hfm hfq using hfex
  have hfΩ : ∀ m : ℕ, ∀ᵐ x ∂volume, (x ∈ (Ω : Set (Fin n → ℝ)) →
      f m x = trunc ((m : ℝ) + 1) (hpos m) (u x)) ∧ (x ∉ (Ω : Set (Fin n → ℝ)) → f m x = 0) := by
    intro m
    have h1 := (ae_restrict_iff' hΩm).1 (hVval m)
    filter_upwards [(hfq m).2, (hZ ⟨V m, hVmem m⟩).1, h1] with x hx1 hx2 hx3
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [hx1, hx2, Set.indicator_of_mem hx]
      exact hx3 hx
    · rw [hx1, hx2, Set.indicator_of_notMem hx]
  have hfΩ' : ∀ m : ℕ, f m =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => trunc ((m : ℝ) + 1) (hpos m) (u x) := by
    intro m
    filter_upwards [ae_restrict_of_ae (hfΩ m), ae_restrict_mem hΩm] with x hx hxΩ
    exact hx.1 hxΩ
  -- compatibility of the representatives, a.e. and then quasi everywhere
  have hcae : ∀ j m : ℕ, j ≤ m →
      (fun x => trunc ((j : ℝ) + 1) (hpos j) (f m x)) =ᵐ[volume] f j := by
    intro j m hjm
    have hle : (j : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      have : (j : ℝ) ≤ m := Nat.cast_le.2 hjm
      linarith
    filter_upwards [hfΩ m, hfΩ j] with x hm hj
    by_cases hx : x ∈ (Ω : Set (Fin n → ℝ))
    · rw [hm.1 hx, hj.1 hx, DP1_trunc_trunc (hpos j) (hpos m) hle]
    · rw [hm.2 hx, hj.2 hx, DP1_trunc_zero]
  have hcqe : ∀ j m : ℕ,
      IsPolar p {x | j ≤ m ∧ trunc ((j : ℝ) + 1) (hpos j) (f m x) ≠ f j x} := by
    have h0 : ∀ j m : ℕ, j ≤ m →
        IsPolar p {x | trunc ((j : ℝ) + 1) (hpos j) (f m x) ≠ f j x} := fun j m hjm =>
      DP1_isPolar_ne hp (DP1_qc_comp (hfq m).1 subset_rfl (DP1_continuous_trunc (hpos j)))
        (hfq j).1 (hcae j m hjm)
    intro j m
    by_cases hjm : j ≤ m
    · exact isPolar_mono (fun x hx => hx.2) (h0 j m hjm)
    · exact isPolar_mono (fun x hx => absurd hx.1 hjm) (h0 0 0 le_rfl)
  obtain ⟨B, hBdef⟩ : ∃ B : Set (Fin n → ℝ), B = ⋃ j : ℕ, ⋃ m : ℕ,
      {x | j ≤ m ∧ trunc ((j : ℝ) + 1) (hpos j) (f m x) ≠ f j x} := ⟨_, rfl⟩
  have hB : IsPolar p B := by
    rw [hBdef]
    exact isPolar_iUnion hp fun j => isPolar_iUnion hp fun m => hcqe j m
  have hgood : ∀ x, x ∉ B → ∀ j m : ℕ, j ≤ m →
      trunc ((j : ℝ) + 1) (hpos j) (f m x) = f j x := by
    intro x hx j m hjm
    by_contra hne
    rw [hBdef] at hx
    exact hx (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨m, hjm, hne⟩⟩)
  -- the extended-real representative `U`
  obtain ⟨U, hUdef⟩ : ∃ U : (Fin n → ℝ) → EReal,
      U = fun x => limsup (fun m => ((f m x : ℝ) : EReal)) atTop := ⟨_, rfl⟩
  have hUm : Measurable U := by
    rw [hUdef]
    exact Measurable.limsup fun m => measurable_coe_real_ereal.comp (hfm m)
  have hUclip : ∀ x, x ∉ B → ∀ (k : ℝ) (hk : 0 < k) (m : ℕ), k ≤ (m : ℝ) + 1 →
      (max ((-k : ℝ) : EReal) (min (k : EReal) (U x))).toReal = trunc k hk (f m x) := by
    intro x hx k hk m hkm
    rw [hUdef]
    exact DP1_clip_limsup (s := fun i => f i x) (hgood x hx) hk hkm
  have hUae : U =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => ((u x : ℝ) : EReal) := by
    filter_upwards [ae_restrict_of_ae (ae_all_iff.2 hfΩ), ae_restrict_mem hΩm] with x hx hxΩ
    obtain ⟨N, hN⟩ := exists_nat_gt |u x|
    have hev : ∀ᶠ m in atTop, ((f m x : ℝ) : EReal) = ((u x : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop N] with m hm
      have hNm : (N : ℝ) ≤ m := Nat.cast_le.2 hm
      rw [(hx m).1 hxΩ, DP1_trunc_eq_self (hpos m) (by linarith)]
    rw [hUdef]
    exact (Filter.limsup_congr hev).trans (limsup_const _)
  -- the glued gradient `G`
  obtain ⟨u', hu'm, huu'⟩ : ∃ u' : (Fin n → ℝ) → ℝ, Measurable u' ∧
      u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u' :=
    ⟨hu.mk u, hu.measurable_mk, hu.ae_eq_mk⟩
  obtain ⟨G, hGdef⟩ : ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      G = fun x => WithLp.ofLp ((V ⌊|u' x|⌋₊).grad x) := ⟨_, rfl⟩
  have hGm : Measurable G := by
    have hF : Measurable (fun q : (Fin n → ℝ) × ℕ => WithLp.ofLp ((V q.2).grad q.1)) :=
      measurable_from_prod_countable_left fun j =>
        (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).measurable.comp
          (Lp.stronglyMeasurable (V j).grad).measurable
    rw [hGdef]
    exact hF.comp (measurable_id.prodMk (continuous_abs.measurable.comp hu'm).nat_floor)
  have hgrad : ∀ (k : ℝ) (hk : 0 < k) (v : SobolevSpace Ω p),
      v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        {x | |u x| < k}.indicator G := by
    intro k hk v hv
    have hcomp : ∀ j : ℕ, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        |u x| < k → |u x| < (j : ℝ) + 1 →
          WithLp.ofLp (v.grad x) = WithLp.ofLp ((V j).grad x) := by
      intro j
      rcases le_total k ((j : ℝ) + 1) with hkj | hjk
      · filter_upwards [DP1_grad_trunc hk (hpos j) hkj hv (hVval j)] with x hx h1 _
        rw [hx]
        simp [h1]
      · filter_upwards [DP1_grad_trunc (hpos j) hk hjk (hVval j) hv] with x hx _ h2
        rw [hx]
        simp [h2]
    filter_upwards [ae_all_iff.2 hcomp, DP1_grad_trunc hk hk le_rfl hv hv, huu'] with x h1 h2 h3
    by_cases hx : |u x| < k
    · rw [Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx), hGdef]
      refine h1 _ hx ?_
      rw [h3]
      exact Nat.lt_floor_add_one |u' x|
    · rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx), h2]
      simp [hx]
  have hrep : TruncationRep hn Ω hΩ p hp u G U := by
    refine ⟨hu, hGm.aestronglyMeasurable, hUm, hUae, fun k hk => ?_⟩
    obtain ⟨v, hv, hvval⟩ := hT k hk
    refine ⟨v, hv, hvval, hgrad k hk v hvval, fun vt hvt hvtae => ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_ge k
    have hkm : k ≤ (m : ℝ) + 1 := by linarith
    have hq : QuasiEverywhereOn p (Ω : Set (Fin n → ℝ))
        (fun x => vt x = trunc k hk (f m x)) := by
      refine Capacity.qe_eq_of_ae_eq hp Ω hvt
        (DP1_qc_comp (hfq m).1 (Set.subset_univ _) (DP1_continuous_trunc hk)) ?_
      filter_upwards [hvtae, hvval, hfΩ' m] with x h1 h2 h3
      rw [h1, h2, h3, DP1_trunc_trunc hk (hpos m) hkm]
    unfold QuasiEverywhereOn at hq ⊢
    refine isPolar_mono ?_ (isPolar_union hp hq hB)
    rintro x ⟨hxΩ, hne⟩
    by_cases hxB : x ∈ B
    · exact Or.inr hxB
    · refine Or.inl ⟨hxΩ, fun h => hne ?_⟩
      change vt x = _
      rw [hUclip x hxB k hk m hkm]
      exact h
  refine ⟨G, U, hrep, fun G' U' hrep' => ⟨?_, ?_⟩⟩
  · -- `G` is unique a.e. on `Ω`
    have hj : ∀ j : ℕ, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        {x | |u x| < (j : ℝ) + 1}.indicator G x = {x | |u x| < (j : ℝ) + 1}.indicator G' x := by
      intro j
      obtain ⟨va, -, hva, hga, -⟩ := hrep.2.2.2.2 ((j : ℝ) + 1) (hpos j)
      obtain ⟨vb, -, hvb, hgb, -⟩ := hrep'.2.2.2.2 ((j : ℝ) + 1) (hpos j)
      filter_upwards [hga, hgb, sobolev_ofLp_grad_ae_eq (hva.trans hvb.symm)] with x h1 h2 h3
      rw [← h1, ← h2]
      exact h3
    filter_upwards [ae_all_iff.2 hj] with x hx
    obtain ⟨j, hjx⟩ := exists_nat_gt |u x|
    have hmem : x ∈ {x | |u x| < (j : ℝ) + 1} := by
      change |u x| < (j : ℝ) + 1
      linarith
    have h := hx j
    rwa [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem] at h
  · -- `U` is unique quasi everywhere on `Ω`
    have hj : ∀ j : ℕ, IsPolar p
        ({x | x ∈ (Ω : Set (Fin n → ℝ)) ∧ ¬ f j x = (max ((-((j : ℝ) + 1) : ℝ) : EReal)
            (min (((j : ℝ) + 1 : ℝ) : EReal) (U x))).toReal} ∪
          {x | x ∈ (Ω : Set (Fin n → ℝ)) ∧ ¬ f j x = (max ((-((j : ℝ) + 1) : ℝ) : EReal)
            (min (((j : ℝ) + 1 : ℝ) : EReal) (U' x))).toReal}) := by
      intro j
      obtain ⟨va, -, hva, -, hqa⟩ := hrep.2.2.2.2 ((j : ℝ) + 1) (hpos j)
      obtain ⟨vb, -, hvb, -, hqb⟩ := hrep'.2.2.2.2 ((j : ℝ) + 1) (hpos j)
      have hqc : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) (f j) :=
        DP1_qc_mono (hfq j).1 (Set.subset_univ _)
      exact isPolar_union hp (hqa (f j) hqc ((hfΩ' j).trans hva.symm))
        (hqb (f j) hqc ((hfΩ' j).trans hvb.symm))
    unfold QuasiEverywhereOn
    refine isPolar_mono ?_ (isPolar_iUnion hp hj)
    rintro x ⟨hxΩ, hne⟩
    by_contra hx
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_and,
      not_not] at hx
    exact hne (DP1_eq_of_clip fun j => ((hx j).1 hxΩ).symm.trans ((hx j).2 hxΩ))

end PLaplace.DMOP

end
