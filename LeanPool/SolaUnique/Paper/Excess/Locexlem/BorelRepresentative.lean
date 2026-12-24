/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.Locexlem.IntegerTruncations
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Precise
public import LeanPool.SolaUnique.Library.Sobolev.Weak.MeyersSerrin

/-!
# locexlem#borel-representative

Localize each truncation on a compact exhaustion. The global precise representatives on
these patches are Borel. A diagonal limit recovers the given representative outside the
same polar exceptional set used for all the Lebesgue point assertions.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace

namespace PLaplace.Paper.locexlem

variable {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] {Q : Opens (Fin n → ℝ)}

/-- The ambient Euclidean ball, as a set. -/
abbrev ball (x : Fin n → ℝ) (r : ℝ) := (euclidBall x r : Set (Fin n → ℝ))

/-- The integer Sobolev jets and the given representative. -/
structure Truncations (p : ℝ) [Fact (1 ≤ p)] (Q : Opens (Fin n → ℝ))
    (w wt : (Fin n → ℝ) → ℝ) (G : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (Cw : ℝ) : Prop where
  jet : ∀ (j : ℕ) (hj : (0 : ℝ) < j),
    MemSobolev Q p Fact.out (fun x => trunc j hj (w x)) (G j)
  energy : ∀ j : ℕ, 1 ≤ j → ∫ x in (Q : Set (Fin n → ℝ)), len (G j x) ^ p ≤ Cw * j
  rep : ∀ (j : ℕ) (hj : (0 : ℝ) < j),
    IsQuasiContinuousOn p Q (fun x => trunc j hj (wt x)) ∧
      (fun x => trunc j hj (wt x)) =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
        fun x => trunc j hj (w x)

/-- A common set of precise points for all integer heights, equation (le-leb). -/
def PreciseOff (Q : Opens (Fin n → ℝ)) (w wt : (Fin n → ℝ) → ℝ) (N : Set Q) : Prop :=
  ∀ x : Q, x ∉ N → ∀ (j : ℕ) (hj : (0 : ℝ) < j), Tendsto
    (fun r : ℝ => ⨍ y in ball x.val r, |trunc j hj (w y) - trunc j hj (wt x)|)
    (𝓝[>] 0) (𝓝 0)

/-- The level sets in (P2), with the exceptional set removed. -/
def carrier (N : Set Q) (g : Q → ℝ) (b : Bool) (l : ℕ) : Set Q :=
  {x | x ∉ N ∧ (if b then (l : ℝ) ≤ g x else g x ≤ -(l : ℝ))}

private theorem patch (hn : 0 < n) (hp : 1 < p) {v u : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → (Fin n → ℝ)} (hv : MemSobolev Q p Fact.out v H)
    (hu : IsQuasiContinuousOn p Q u) (he : u =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] v)
    {K : Set (Fin n → ℝ)} (hc : IsCompact K) (hs : K ⊆ Q) :
    ∃ (E : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ), IsPolar p E ∧ Measurable f ∧
      ∀ x ∈ K, x ∉ E → f x = u x ∧
        Tendsto (fun r : ℝ => ⨍ y in ball x r, |v y - u x|) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D, ho, hKD, hDQ, hDc⟩ :=
    exists_open_between_and_isCompact_closure hc Q.isOpen hs
  have hloc : MemSobolevLoc Q p Fact.out v H :=
    ⟨A21_memLpLoc_of_memLp Fact.out hv.1, A21_memLpLoc_of_memLp Fact.out hv.2.1, hv.2.2⟩
  obtain ⟨U, hU, hDU, z, hz⟩ := Positive.UT5_exists_sobolev_rep hloc ⟨D, ho⟩ hDc hDQ
  obtain ⟨f, hf, ⟨hfq, hfe⟩, hmean⟩ := Capacity.exists_preciseRep hn hp z
  have hd : D ⊆ (Q : Set (Fin n → ℝ)) := subset_closure.trans hDQ
  have hqe := Capacity.qe_eq_of_ae_eq hp ⟨D, ho⟩ (f := f) (h := u)
    (fun ε hε => by
      obtain ⟨A, hA, hcap, ha⟩ := hfq ε hε
      exact ⟨A, hA, hcap, ha.mono (Set.sdiff_subset_sdiff_left (Set.subset_univ D))⟩)
    (fun ε hε => by
      obtain ⟨A, hA, hcap, ha⟩ := hu ε hε
      exact ⟨A, hA, hcap, ha.mono (Set.sdiff_subset_sdiff_left hd)⟩)
    (by
      filter_upwards [ae_restrict_of_ae hfe, ae_restrict_of_ae_restrict_of_subset hDU hz,
        ae_restrict_of_ae_restrict_of_subset hd he] with y hy hy' hy''
      exact hy.trans (hy'.trans hy''.symm))
  unfold QuasiEverywhereOn at hqe hmean
  refine ⟨_, f, isPolar_union hp hqe hmean, hf, fun x hx hxE => ?_⟩
  have hfx : f x = u x := Classical.byContradiction fun h => hxE (.inl ⟨hKD hx, h⟩)
  refine ⟨hfx, ?_⟩
  have hlim : Tendsto (fun r : ℝ => ⨍ y in ball x r, |z.value y - f x|)
      (𝓝[>] 0) (𝓝 0) := Classical.byContradiction fun h => hxE (.inr ⟨Set.mem_univ _, h⟩)
  obtain ⟨t, ht, hsub⟩ := exists_euclidBall_sub hU (hDU (hKD hx))
  apply hlim.congr'
  filter_upwards [(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with r hr
  apply average_congr
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    ((euclidBall_mono x hr.le).trans hsub) hz] with y hy
  rw [hy, hfx]


variable {w wt : (Fin n → ℝ) → ℝ} {G : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {Cw : ℝ}

private theorem common_set (hp : 2 < p) (hpn : p < n) (h : Truncations p Q w wt G Cw) :
    ∃ (N : Set Q) (g : Q → ℝ), MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
      Measurable g ∧ (∀ x : Q, x ∉ N → g x = wt x) ∧ PreciseOff Q w wt N := by
  classical
  have hn : 0 < n := Nat.cast_pos.mp (lt_trans (by linarith) hpn)
  have hp1 : 1 < p := by linarith
  obtain ⟨K, hc, hs, hi, hcov⟩ := W2_exists_exhaustion Q
  have hm : Monotone K := monotone_nat_of_le_succ fun i => (hi i).trans interior_subset
  have hj (i : ℕ) : (0 : ℝ) < ↑(i+1) := by positivity
  choose E f hpE hf hlim using fun (i k : ℕ) =>
    patch hn hp1 (h.jet (i+1) (hj i)) (h.rep (i+1) (hj i)).1
      (h.rep (i+1) (hj i)).2 (hc k) (hs k)
  obtain ⟨A, hA, ha, hap⟩ := Capacity.exists_polar_borel_superset hp1
    (isPolar_iUnion hp1 fun i => isPolar_iUnion hp1 (hpE i))
  let N : Set Q := Subtype.val ⁻¹' A
  have hN : MeasurableSet N := ha.preimage measurable_subtype_coe
  have hgood (x : Q) (hx : x ∉ N) (i k : ℕ) : x.val ∉ E i k :=
    fun he => hx (hA (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨k, he⟩⟩))
  let g : Q → ℝ := Nᶜ.indicator (fun x : Q => wt x)
  refine ⟨N, g, hN, isPolar_mono (Set.image_preimage_subset _ _) hap, ?_,
    fun x hx => Set.indicator_of_mem (show x ∈ Nᶜ from hx) _, ?_⟩
  · apply measurable_of_tendsto_metrizable
      (f := fun i : ℕ => Nᶜ.indicator (fun x : Q => f i i x))
      (fun i => ((hf i i).comp measurable_subtype_coe).indicator hN.compl)
    apply tendsto_pi_nhds.2
    intro x
    apply tendsto_const_nhds.congr'
    obtain ⟨k, hk⟩ := hcov x x.property
    obtain ⟨m, hm'⟩ := exists_nat_gt |wt x|
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop m] with i hki hmi
    by_cases hx : x ∈ Nᶜ
    · have hlt : |wt x| < ((i+1 : ℕ) : ℝ) :=
        hm'.trans_le (Nat.cast_le.2 (by omega))
      simp only [g, Set.indicator_of_mem hx, (hlim i i x (hm hki hk) (hgood x hx i i)).1,
        trunc, min_eq_left (abs_lt.mp hlt).2.le, max_eq_right (abs_lt.mp hlt).1.le]
    · simp only [g, Set.indicator_of_notMem hx]
  · intro x hx j hj'
    obtain ⟨k, hk⟩ := hcov x x.property
    cases j with
    | zero => simp at hj'
    | succ i => exact (hlim i k x hk (hgood x hx i k)).2

/-- `locexlem#borel-representative`. The same polar Borel
exception works for all the mean limits, the Borel version, and both families of sinks. -/
theorem borel_representative (hp : 2 < p) (hpn : p < n) (h : Truncations p Q w wt G Cw)
    (sp sm : ℕ → Measure Q)
    (hpolar : ∀ l : ℕ, 1 ≤ l → ∀ E : Set Q, MeasurableSet E →
      IsPolar p (Subtype.val '' E) → sp l E = 0 ∧ sm l E = 0)
    (hcar : ∀ l : ℕ, 1 ≤ l →
      sp l {x | wt x.val < l} = 0 ∧ sm l {x | -(l : ℝ) < wt x.val} = 0) :
    ∃ (N : Set Q) (g : Q → ℝ), MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
      PreciseOff Q w wt N ∧ Measurable g ∧ (∀ x : Q, x ∉ N → g x = wt x) ∧
      ∀ l : ℕ, 1 ≤ l → MeasurableSet (carrier N g true l) ∧
        MeasurableSet (carrier N g false l) ∧ sp l (carrier N g true l)ᶜ = 0 ∧
          sm l (carrier N g false l)ᶜ = 0 := by
  obtain ⟨N, g, hN, hpol, hg, he, hprec⟩ := common_set hp hpn h
  refine ⟨N, g, hN, hpol, hprec, hg, he, fun l hl => ?_⟩
  obtain ⟨hpN, hmN⟩ := hpolar l hl N hN hpol
  obtain ⟨hpL, hmL⟩ := hcar l hl
  refine ⟨hN.compl.inter (measurableSet_le measurable_const hg),
    hN.compl.inter (measurableSet_le hg measurable_const),
    measure_mono_null ?_ (measure_union_null hpN hpL),
    measure_mono_null ?_ (measure_union_null hmN hmL)⟩
  · intro x hx
    by_cases h : x ∈ N
    · exact .inl h
    · exact .inr (lt_of_not_ge fun hle => hx ⟨h, by simpa [he x h] using hle⟩)
  · intro x hx
    by_cases h : x ∈ N
    · exact .inl h
    · exact .inr (lt_of_not_ge fun hle => hx ⟨h, by simpa [he x h] using hle⟩)

end PLaplace.Paper.locexlem

end
