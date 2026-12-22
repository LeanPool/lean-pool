/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: CyclicWedge, WedgeDisjoint
module

public import LeanPool.Kepler.Text.Fan.Fan
public import Mathlib.Order.Interval.Set.Nat

/-!
# Kepler.Text.Fan.Topology.CyclicWedge

Orbit counting, azimuth monotonicity, single-cyclicity (`key_lemma_cyclic_fan`),
winding-angle sums, and `wedge2Fan` decomposition for fans in `ℝ³`.

HOL provenance: `fan/topology.hl:1-1234`.
-/

@[expose] public section

/-! ### Section: `CyclicWedge` -/
section
namespace Kepler.Text

open Kepler.Geom
open Kepler.Text.Fan
open Complex

variable {x v u w : V3} {V : Set V3} {E : Set (Set V3)}

/-- HOL topology.hl:17 `CARD_SIGMA_FAN`. -/
theorem card_sigmaFan_image (hfan : FAN x V E) (v : V3) :
    ((sigmaFan x V E v) '' (setOfEdge v V E)).ncard = (setOfEdge v V E).ncard :=
  Set.InjOn.ncard_image (fun _ ha _ hb heq => mono_sigma_fan hfan ha hb heq)

/-- HOL topology.hl:35 `MONO_AZIM_SIGMA_FAN`. -/
theorem mono_azim_sigmaFan (hfan : FAN x V E) (hu : {v, u} ∈ E)
    (hw : {v, w} ∈ E) (hne : sigmaFan x V E v w ≠ u) :
    azim x v u w ≤ azim x v u (sigmaFan x V E v w) := by
  have hu1 := (properties_of_setOfEdge_fan x V E v u hfan).mp hu
  have hw1 := (properties_of_setOfEdge_fan x V E v w hfan).mp hw
  have hσedge : {v, sigmaFan x V E v w} ∈ E := (sigma_fan_in_setOfEdge hfan hw1).1
  by_cases huw : u = w
  · rw [huw, azim_self]; exact azim_nonneg _ _ _ _
  · have hne1 : setOfEdge v V E ≠ {w} := fun h => huw (Set.mem_singleton_iff.mp (h ▸ hu1))
    have hσ3u := (SIGMA_FAN hne1 hfan hw1).2.2 u hu1 huw
    have hsum := sum2_azim_fan hfan hw hσedge hu hσ3u
    have hσu_ne : azim x v (sigmaFan x V E v w) u ≠ 0 := fun h0 =>
      hne (unique_azim0_point_fan hfan hσedge hu h0)
    rw [azim_compl (fan_not_collinear hfan hw) (fan_not_collinear hfan hu),
      azim_compl (fan_not_collinear hfan hσedge) (fan_not_collinear hfan hu)]
    simp only [hσu_ne, ↓reduceIte]
    split_ifs
    · linarith [azim_lt_two_pi x v (sigmaFan x V E v w) u]
    · linarith [azim_nonneg x v w (sigmaFan x V E v w)]

/-! ## Affine Complements and `ifAzimsFan` (`topology.hl:239-285`) -/

/-- Points outside the affine line through the two axis points. -/
def complementSet (x v : V3) : Set V3 := {y | y ∉ (affineSpan ℝ ({x, v} : Set V3) : Set V3)}

theorem subset_aff (x v : V3) :
    (affineSpan ℝ ({x, v} : Set V3) : Set V3) ⊆ (Set.univ : Set V3) := Set.subset_univ _

theorem union_aff (x v : V3) :
    (Set.univ : Set V3) = (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∪ complementSet x v :=
  (Set.eq_univ_of_forall fun y => em (y ∈ (affineSpan ℝ ({x, v} : Set V3) : Set V3))).symm

/-- Azimuth from the initial edge to the indexed successor, using 2π at the full turn. -/
noncomputable def ifAzimsFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) (i : ℕ) : ℝ :=
  if i = (setOfEdge v V E).ncard then 2 * Real.pi else azim x v u ((sigmaFan x V E v)^[i] u)

theorem ifAzimsFan_mem (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) (i : ℕ) :
    0 ≤ ifAzimsFan x V E v u i ∧ ifAzimsFan x V E v u i ≤ 2 * Real.pi := by
  unfold ifAzimsFan; split_ifs
  · exact ⟨by positivity, le_rfl⟩
  · exact ⟨azim_nonneg x v u _, (azim_lt_two_pi x v u _).le⟩

/-- Points reached by iterating the fan successor around the designated vertex. -/
def setOfOrbitsPointsFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) : Set V3 :=
  {y | ∃ i : ℕ, (sigmaFan x V E v)^[i] u = y}

/-- Cardinality of the successor orbit through the given neighbor. -/
noncomputable def numberOfOrbitsFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) : ℕ :=
  (setOfOrbitsPointsFan x V E v u).ncard

theorem addition_sigmaFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) (m n : ℕ) :
    (sigmaFan x V E v)^[m + n] u = (sigmaFan x V E v)^[m] ((sigmaFan x V E v)^[n] u) :=
  Function.iterate_add_apply _ m n u

theorem image_power_map_points (hfan : FAN x V E) (hvu : {v, u} ∈ E) (i : ℕ) :
    (sigmaFan x V E v)^[i] u ∈ setOfEdge v V E := by
  induction i with
  | zero => exact (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  | succ i ih => rw [Function.iterate_succ']; exact sigma_fan_in_setOfEdge hfan ih

/-! ## Basic Orbit Properties (`topology.hl:295-360`) -/

theorem fix_point_sigmaFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3)
    (q i : ℕ) (h : (sigmaFan x V E v)^[i] u = u) : (sigmaFan x V E v)^[q * i] u = u := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, h, ih]

theorem iterates_mem_orbits (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) (i : ℕ) :
    (sigmaFan x V E v)^[i] u ∈ setOfOrbitsPointsFan x V E v u := ⟨i, rfl⟩

theorem mem_orbits_self (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) :
    u ∈ setOfOrbitsPointsFan x V E v u := ⟨0, rfl⟩

theorem sigma_mem_orbits (x : V3) (V : Set V3) (E : Set (Set V3)) (v u w : V3)
    (hw : w ∈ setOfOrbitsPointsFan x V E v u) :
    sigmaFan x V E v w ∈ setOfOrbitsPointsFan x V E v u := by
  obtain ⟨i, rfl⟩ := hw; exact ⟨i + 1, Function.iterate_succ_apply' _ i u⟩

theorem orbits_subset_setOfEdge (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    setOfOrbitsPointsFan x V E v u ⊆ setOfEdge v V E :=
  fun _ ⟨i, hi⟩ => hi ▸ image_power_map_points hfan hvu i

theorem card_orbits_le_setOfEdge (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (setOfOrbitsPointsFan x V E v u).ncard ≤ (setOfEdge v V E).ncard :=
  Set.ncard_le_ncard (orbits_subset_setOfEdge hfan hvu) (remark_finite_fan1 v V E hfan.2.2.1.1)

theorem finite_orbits_sigmaFan (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (setOfOrbitsPointsFan x V E v u).Finite :=
  (remark_finite_fan1 v V E hfan.2.2.1.1).subset (orbits_subset_setOfEdge hfan hvu)

theorem orbits_eq_series (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3)
    (i : ℕ) (h : (sigmaFan x V E v)^[i] u = u) (hi : i ≠ 0) :
    setOfOrbitsPointsFan x V E v u = {y | ∃ j : ℕ, j < i ∧ (sigmaFan x V E v)^[j] u = y} := by
  ext y; refine ⟨fun ⟨i', hi'⟩ => ?_, fun ⟨j, _, hj⟩ => ⟨j, hj⟩⟩
  refine ⟨i' % i, Nat.mod_lt _ (Nat.pos_of_ne_zero hi), ?_⟩
  rw [← hi']
  conv_rhs => rw [← Nat.mod_add_div i' i]
  rw [Function.iterate_add_apply, Nat.mul_comm i (i' / i),
    fix_point_sigmaFan x V E v u (i' / i) i h]

theorem card_orbits_le_period (x : V3) (V : Set V3) (E : Set (Set V3))
    (v u : V3) (i : ℕ) (h : (sigmaFan x V E v)^[i] u = u) (hi : i ≠ 0) :
    (setOfOrbitsPointsFan x V E v u).ncard ≤ i := by
  have himg : setOfOrbitsPointsFan x V E v u =
      (fun j : ℕ => (sigmaFan x V E v)^[j] u) '' Set.Iio i := by
    rw [orbits_eq_series x V E v u i h hi]; ext y; simp
  rw [himg]; exact (Set.ncard_image_le (Set.finite_Iio i)).trans (Set.ncard_Iio_nat i).le

/-- The complement of the oriented azimuth in a full turn. -/
noncomputable def azim1 (x v u w : V3) : ℝ := 2 * Real.pi - azim x v u w

theorem exists_inverse_in_orbits (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (y : V3) (hy : y ∉ setOfOrbitsPointsFan x V E v u) :
    ∃ w ∈ setOfOrbitsPointsFan x V E v u, w ≠ y ∧
      ∀ w1 ∈ setOfOrbitsPointsFan x V E v u, w1 ≠ y →
        azim1 x v y w ≤ azim1 x v y w1 := by
  obtain ⟨w, hw, hmin⟩ := Set.exists_min_image _ (azim1 x v y)
    (finite_orbits_sigmaFan hfan hvu) ⟨u, mem_orbits_self x V E v u⟩
  exact ⟨w, hw, fun hwy => hy (hwy ▸ hw), fun w1 hw1 _ => hmin w1 hw1⟩

/-! ## Single-Cyclicity (`topology.hl:490-700`, `key_lemma_cyclic_fan`) -/

theorem iterates_mem_setOfEdge (hfan : FAN x V E) (v w : V3)
    (hw : w ∈ setOfEdge v V E) (m : ℕ) : (sigmaFan x V E v)^[m] w ∈ setOfEdge v V E := by
  induction m with
  | zero => exact hw
  | succ m ih => rw [Function.iterate_succ']; exact sigma_fan_in_setOfEdge hfan ih

theorem iterates_injOn_setOfEdge (hfan : FAN x V E) (v : V3) (m : ℕ) :
    Set.InjOn (sigmaFan x V E v)^[m] (setOfEdge v V E) := by
  induction m with
  | zero => intro _ _ _ _ h; exact h
  | succ m ih =>
    intro a ha b hb heq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
    exact ih ha hb (mono_sigma_fan hfan (iterates_mem_setOfEdge hfan v a ha m)
      (iterates_mem_setOfEdge hfan v b hb m) heq)

theorem orbit_eq_setOfEdge (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    setOfOrbitsPointsFan x V E v u = setOfEdge v V E := by
  refine Set.Subset.antisymm (orbits_subset_setOfEdge hfan hvu) fun a ha_soe => by_contra fun ha_not
    => ?_
  have h_a_edge := (properties_of_setOfEdge_fan x V E v a hfan).mpr ha_soe
  have hu_soe := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  have hcl : sigmaFan x V E v '' setOfOrbitsPointsFan x V E v u ⊆ setOfOrbitsPointsFan x V E v u :=
    fun _ ⟨b, hb, h⟩ => h ▸ sigma_mem_orbits x V E v u b hb
  have hinj_o : Set.InjOn (sigmaFan x V E v) (setOfOrbitsPointsFan x V E v u) := fun _ hb _ hc =>
    mono_sigma_fan hfan (orbits_subset_setOfEdge hfan hvu hb) (orbits_subset_setOfEdge hfan hvu hc)
  have himg_eq : sigmaFan x V E v '' setOfOrbitsPointsFan x V E v u = setOfOrbitsPointsFan x V E v u
    :=
    by_contra fun hne2 => by
      have hss := Set.ncard_lt_ncard (lt_of_le_of_ne hcl hne2) (finite_orbits_sigmaFan hfan hvu)
      rw [Set.InjOn.ncard_image hinj_o] at hss; omega
  have hnot_orbit : ∀ k : ℕ, (sigmaFan x V E v)^[k] a ∉ setOfOrbitsPointsFan x V E v u := fun k =>
    by
    induction k with
    | zero => exact ha_not
    | succ k ih =>
      intro hk; rw [Function.iterate_succ_apply', ← himg_eq] at hk
      obtain ⟨b, hb, hb_eq⟩ := hk
      have hkey := mono_sigma_fan hfan (orbits_subset_setOfEdge hfan hvu hb)
        (iterates_mem_setOfEdge hfan v a ha_soe k) hb_eq
      exact ih (hkey ▸ hb)
  have hnot_u : ∀ k : ℕ, (sigmaFan x V E v)^[k] a ≠ u := fun k he =>
    hnot_orbit k (he ▸ mem_orbits_self x V E v u)
  have hstrict : ∀ k : ℕ,
      azim x v u ((sigmaFan x V E v)^[k] a) < azim x v u ((sigmaFan x V E v)^[k + 1] a) := fun k =>
        by
    have h1 := iterates_mem_setOfEdge hfan v a ha_soe k
    have h1e := (properties_of_setOfEdge_fan x V E v _ hfan).mpr h1
    have h2e := (properties_of_setOfEdge_fan x V E v _ hfan).mpr (iterates_mem_setOfEdge hfan v a
      ha_soe (k + 1))
    have hle := mono_azim_sigmaFan hfan hvu h1e fun he => hnot_u (k + 1) (by rwa
      [Function.iterate_succ_apply'])
    rw [← Function.iterate_succ_apply' (sigmaFan x V E v) k a] at hle
    refine hle.lt_of_ne fun heq => ?_
    have hpt := unique_azim_point_fan hfan hvu h1e h2e heq
    rw [Function.iterate_succ_apply'] at hpt
    have hne_soe : setOfEdge v V E ≠ {(sigmaFan x V E v)^[k] a} := fun h =>
      hnot_u k (Set.mem_singleton_iff.mp (h ▸ hu_soe)).symm
    exact (SIGMA_FAN hne_soe hfan h1).2.1 hpt.symm
  have hchain : ∀ i j : ℕ, i < j →
      azim x v u ((sigmaFan x V E v)^[i] a) < azim x v u ((sigmaFan x V E v)^[j] a) := fun i j hij
        => by
    induction j with
    | zero => omega
    | succ j ihj =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | heq
      · exact (ihj h).trans (hstrict j)
      · rw [heq]; exact hstrict j
  have hrep : ∃ i j : ℕ, i < j ∧ (sigmaFan x V E v)^[i] a = (sigmaFan x V E v)^[j] a := by
    by_contra hno; push Not at hno
    have hinj_seq : Function.Injective fun k : ℕ => (sigmaFan x V E v)^[k] a := fun i j hij => by
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (hno i j h)
      · exact h
      · exact absurd hij.symm (hno j i h)
    exact ((Set.infinite_range_iff hinj_seq).mpr inferInstance).not_finite
      (finite_orbits_sigmaFan hfan h_a_edge)
  obtain ⟨i, j, hij, heq⟩ := hrep
  exact lt_irrefl _ (heq ▸ hchain i j hij)

theorem card_orbits_eq_setOfEdge (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (setOfOrbitsPointsFan x V E v u).ncard = (setOfEdge v V E).ncard := by
  rw [orbit_eq_setOfEdge hfan hvu]

theorem key_lemma_cyclic (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E)
    (i : ℕ) (hi : 0 < i) (hin : i < (setOfEdge v V E).ncard) :
    (sigmaFan x V E v)^[i] u ≠ u := fun h0 => by
  have hcard := card_orbits_le_period x V E v u i h0 hi.ne'
  rw [orbit_eq_setOfEdge hfan hvu] at hcard; omega

theorem cyclic_power_sigmaFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E)
    (i j : ℕ) (hin : i < (setOfEdge v V E).ncard) (hij : j < i) :
    (sigmaFan x V E v)^[i] u ≠ (sigmaFan x V E v)^[j] u := fun heq => by
  have hu_soe := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  have hstep : (sigmaFan x V E v)^[j] ((sigmaFan x V E v)^[i - j] u) = (sigmaFan x V E v)^[j] u :=
    by
    rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact heq
  exact key_lemma_cyclic x V E hfan hvu (i - j) (by omega) (by omega)
    (iterates_injOn_setOfEdge hfan v j (iterates_mem_setOfEdge hfan v u hu_soe (i - j)) hu_soe
      hstep)

theorem order_power_sigmaFan {n : ℕ} (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E)
    (hn : n = (setOfEdge v V E).ncard) : (sigmaFan x V E v)^[n] u = u := by
  have hu_soe := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  have hseg : (fun k : ℕ => (sigmaFan x V E v)^[k] u) '' Set.Iio n ⊆ setOfEdge v V E :=
    fun _ ⟨k, _, h⟩ => h ▸ iterates_mem_setOfEdge hfan v u hu_soe k
  have hinj_seg : Set.InjOn (fun k : ℕ => (sigmaFan x V E v)^[k] u) (Set.Iio n) := fun k hk l hl heq
    => by
    rcases lt_trichotomy k l with h | h | h
    · exact absurd heq.symm (cyclic_power_sigmaFan x V E hfan hvu l k (by rw [← hn]; exact hl) h)
    · exact h
    · exact absurd heq (cyclic_power_sigmaFan x V E hfan hvu k l (by rw [← hn]; exact hk) h)
  have hseg_eq : (fun k : ℕ => (sigmaFan x V E v)^[k] u) '' Set.Iio n = setOfEdge v V E :=
    by_contra fun hne => by
      have hss := Set.ncard_lt_ncard (lt_of_le_of_ne hseg hne) (remark_finite_fan1 v V E
        hfan.2.2.1.1)
      rw [Set.InjOn.ncard_image hinj_seg, Set.ncard_Iio_nat] at hss; omega
  obtain ⟨k, hk, hk_eq⟩ : (sigmaFan x V E v)^[n] u ∈
      (fun k : ℕ => (sigmaFan x V E v)^[k] u) '' Set.Iio n :=
    hseg_eq ▸ iterates_mem_setOfEdge hfan v u hu_soe n
  have hkn : k < n := hk
  rcases Nat.eq_zero_or_pos k with rfl | h0k
  · exact hk_eq.symm
  · have heq2 : (sigmaFan x V E v)^[k] u = (sigmaFan x V E v)^[k] ((sigmaFan x V E v)^[n - k] u) :=
    by
      rw [← Function.iterate_add_apply, show k + (n - k) = n by omega]; exact hk_eq
    exact absurd (iterates_injOn_setOfEdge hfan v k hu_soe
      (iterates_mem_setOfEdge hfan v u hu_soe (n - k)) heq2).symm
      (key_lemma_cyclic x V E hfan hvu (n - k) (by omega) (by omega))

theorem iterates_mem_sigmaFan (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E)
    {w : V3} (hw : w ∈ setOfEdge v V E) :
    ∃ j, j < (setOfEdge v V E).ncard ∧ (sigmaFan x V E v)^[j] u = w := by
  have hu_soe := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  obtain ⟨i, hi⟩ : w ∈ setOfOrbitsPointsFan x V E v u := (orbit_eq_setOfEdge hfan hvu).symm ▸ hw
  set n := (setOfEdge v V E).ncard
  have hn_pos : 0 < n := (Set.ncard_pos (remark_finite_fan1 v V E hfan.2.2.1.1)).mpr ⟨u, hu_soe⟩
  have hmod_eq : (sigmaFan x V E v)^[i] u = (sigmaFan x V E v)^[i % n] u := by
    conv_lhs => rw [← Nat.mod_add_div i n]
    rw [Function.iterate_add_apply, Nat.mul_comm n (i / n),
      fix_point_sigmaFan x V E v u (i / n) n (order_power_sigmaFan x V E hfan hvu rfl)]
  exact ⟨i % n, Nat.mod_lt _ hn_pos, hmod_eq ▸ hi⟩

/-! ## Winding-Angle Sum (`topology.hl:793-850`) -/

/-- Azimuth increment between two successive neighbors in the orbit. -/
noncomputable def azimIfan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) (i : ℕ) : ℝ :=
  azim x v ((sigmaFan x V E v)^[i] u) ((sigmaFan x V E v)^[i + 1] u)

theorem mono_azim_power_sigmaFan (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (i : ℕ) (hne : (sigmaFan x V E v)^[i + 1] u ≠ u) :
    azim x v u ((sigmaFan x V E v)^[i] u) ≤ azim x v u ((sigmaFan x V E v)^[i + 1] u) := by
  have h1 := (properties_of_setOfEdge_fan x V E v _ hfan).mpr
    (iterates_mem_setOfEdge hfan v u ((properties_of_setOfEdge_fan x V E v u hfan).mp hvu) i)
  rw [Function.iterate_succ_apply'] at hne ⊢
  exact mono_azim_sigmaFan hfan hvu h1 hne

theorem azim_lt_power_sigmaFan (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hne_u : setOfEdge v V E ≠ {u})
    (i j : ℕ) (hji : j < i) (hin : i < (setOfEdge v V E).ncard) :
    azim x v u ((sigmaFan x V E v)^[j] u) < azim x v u ((sigmaFan x V E v)^[i] u) := by
  have hu_soe := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  have hstrict1 : ∀ k : ℕ, k + 1 < (setOfEdge v V E).ncard →
      azim x v u ((sigmaFan x V E v)^[k] u) < azim x v u ((sigmaFan x V E v)^[k + 1] u) := fun k hk
        => by
    have hle := mono_azim_power_sigmaFan hfan hvu k (key_lemma_cyclic x V E hfan hvu (k + 1) (by
      omega) hk)
    refine hle.lt_of_ne fun heq => ?_
    have h1e := (properties_of_setOfEdge_fan x V E v _ hfan).mpr (iterates_mem_setOfEdge hfan v u
      hu_soe k)
    have h2e := (properties_of_setOfEdge_fan x V E v _ hfan).mpr (iterates_mem_setOfEdge hfan v u
      hu_soe (k + 1))
    have hpt := unique_azim_point_fan hfan hvu h1e h2e heq
    rw [Function.iterate_succ_apply'] at hpt
    have hne_soe : setOfEdge v V E ≠ {(sigmaFan x V E v)^[k] u} := fun h => by
      rcases Nat.eq_zero_or_pos k with rfl | h0k
      · exact hne_u h
      · exact key_lemma_cyclic x V E hfan hvu k h0k (by omega) (Set.mem_singleton_iff.mp (h ▸
        hu_soe)).symm
    exact (SIGMA_FAN hne_soe hfan (iterates_mem_setOfEdge hfan v u hu_soe k)).2.1 hpt.symm
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hji with h | heq
    · exact (ih h (by omega)).trans (hstrict1 i hin)
    · rw [heq]; exact hstrict1 i hin

theorem two_le_ncard_of_ne (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hne_u : setOfEdge v V E ≠ {u}) : (2 : ℕ) ≤ (setOfEdge v V E).ncard := by
  have hu_soe := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  obtain ⟨w, hw_soe, hwu⟩ : ∃ w ∈ setOfEdge v V E, w ≠ u := by
    by_contra hall; push Not at hall
    exact hne_u (Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨⟨u, hu_soe⟩, hall⟩)
  have hle := Set.ncard_le_ncard (Set.pair_subset hu_soe hw_soe) (remark_finite_fan1 v V E
    hfan.2.2.1.1)
  rw [Set.ncard_pair hwu.symm] at hle; exact hle

theorem sum_if_azims (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (i : ℕ) (hi1 : 0 < i) (hin : i < (setOfEdge v V E).ncard) :
    ifAzimsFan x V E v u (i + 1) = ifAzimsFan x V E v u i + azimIfan x V E v u i := by
  have hu_soe := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  have hpmi_edge := (properties_of_setOfEdge_fan x V E v _ hfan).mpr (iterates_mem_setOfEdge hfan v
    u hu_soe i)
  simp only [ifAzimsFan, Nat.ne_of_lt hin, ↓reduceIte]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hin) with h1n | h1n
  · have hpm := order_power_sigmaFan x V E hfan hvu rfl
    have h0 : azim x v u ((sigmaFan x V E v)^[i] u) ≠ 0 := fun h0 =>
      key_lemma_cyclic x V E hfan hvu i hi1 hin (unique_azim0_point_fan hfan hvu hpmi_edge h0).symm
    have h1n' : i + 1 = (setOfEdge v V E).ncard := by omega
    simp only [h1n', ↓reduceIte, azimIfan, hpm,
      azim_compl (fan_not_collinear hfan hvu) (fan_not_collinear hfan hpmi_edge), h0]
    ring
  · have hpm1_edge := (properties_of_setOfEdge_fan x V E v _ hfan).mpr (iterates_mem_setOfEdge hfan
    v u hu_soe (i + 1))
    have hle := mono_azim_power_sigmaFan hfan hvu i (key_lemma_cyclic x V E hfan hvu (i + 1) (by
      omega) h1n)
    simp only [show i + 1 ≠ (setOfEdge v V E).ncard by omega, ↓reduceIte, azimIfan]
    exact sum2_azim_fan hfan hvu hpmi_edge hpm1_edge hle

theorem sum_eq_if_azims (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hne_u : setOfEdge v V E ≠ {u}) (i : ℕ) (hin : i < (setOfEdge v V E).ncard) :
    ∑ k ∈ Finset.range (i + 1), azimIfan x V E v u k = ifAzimsFan x V E v u (i + 1) := by
  induction i with
  | zero =>
    have h1n : (1 : ℕ) ≠ (setOfEdge v V E).ncard := by
      have := two_le_ncard_of_ne hfan hvu hne_u
      omega
    simp [azimIfan, ifAzimsFan, h1n]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih (by omega), sum_if_azims hfan hvu (i + 1) (by omega) hin]

theorem sum_azims_eq_2pi (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hne_u : setOfEdge v V E ≠ {u}) :
    ∑ k ∈ Finset.range (setOfEdge v V E).ncard, azimIfan x V E v u k = 2 * Real.pi := by
  have h1n := two_le_ncard_of_ne hfan hvu hne_u
  have h := sum_eq_if_azims hfan hvu hne_u ((setOfEdge v V E).ncard - 1) (by omega)
  rw [show (setOfEdge v V E).ncard - 1 + 1 = (setOfEdge v V E).ncard by omega] at h
  simp [h, ifAzimsFan]

theorem sum_azim_power_sigmaFan (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hne_u : setOfEdge v V E ≠ {u})
    (i j : ℕ) (hji : j < i) (hin : i < (setOfEdge v V E).ncard) :
    azim x v u ((sigmaFan x V E v)^[i] u) =
      azim x v u ((sigmaFan x V E v)^[j] u) +
        azim x v ((sigmaFan x V E v)^[j] u) ((sigmaFan x V E v)^[i] u) := by
  have hu_soe := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  exact sum2_azim_fan hfan hvu
    ((properties_of_setOfEdge_fan x V E v _ hfan).mpr (iterates_mem_setOfEdge hfan v u hu_soe j))
    ((properties_of_setOfEdge_fan x V E v _ hfan).mpr (iterates_mem_setOfEdge hfan v u hu_soe i))
    (azim_lt_power_sigmaFan hfan hvu hne_u i j hji hin).le

theorem sum1_ifAzimsFan (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hne_u : setOfEdge v V E ≠ {u})
    (i j : ℕ) (hji : j < i) (hin : i < (setOfEdge v V E).ncard) :
    ifAzimsFan x V E v u i =
      ifAzimsFan x V E v u j +
        azim x v ((sigmaFan x V E v)^[j] u) ((sigmaFan x V E v)^[i] u) := by
  simp only [ifAzimsFan, show i ≠ (setOfEdge v V E).ncard by omega,
    show j ≠ (setOfEdge v V E).ncard by omega, ↓reduceIte]
  exact sum_azim_power_sigmaFan hfan hvu hne_u i j hji hin

theorem ulekuub (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hne_u : setOfEdge v V E ≠ {u}) (_h1n : (1 : ℕ) < (setOfEdge v V E).ncard) :
    (∀ i j : ℕ, j < i → i < (setOfEdge v V E).ncard →
      ifAzimsFan x V E v u i =
        ifAzimsFan x V E v u j +
          azim x v ((sigmaFan x V E v)^[j] u) ((sigmaFan x V E v)^[i] u)) ∧
    (∑ k ∈ Finset.range (setOfEdge v V E).ncard, azimIfan x V E v u k = 2 * Real.pi) :=
  ⟨fun i j hji hin => sum1_ifAzimsFan hfan hvu hne_u i j hji hin, sum_azims_eq_2pi hfan hvu hne_u⟩

/-! ## Wedge Decomposition (`topology.hl:996-1234`) -/

/-- Points off the axis whose azimuth equals the indexed fan boundary angle. -/
noncomputable def wedge2Fan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) (i : ℕ) : Set V3 :=
  {y | ifAzimsFan x V E v u i = azim x v u y ∧ y ∈ complementSet x v}

theorem affine_hull_2_fan (x v : V3) :
    (affineSpan ℝ ({x, v} : Set V3) : Set V3) =
      {y | ∃ t1 t2 : ℝ, t1 + t2 = 1 ∧ y = t1 • x + t2 • v} := by
  ext y; constructor
  · intro hy
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
    refine ⟨1 - r, r, by ring, ?_⟩
    rw [← hr]; simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module
  · rintro ⟨t1, t2, ht, rfl⟩
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t2, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, show t1 = 1 - t2 by linarith]; module

theorem collinear3_iff_mem_affineSpan {v0 v1 y : V3} (hv0v1 : v0 ≠ v1) :
    Collinear3 v0 v1 y ↔ y ∈ (affineSpan ℝ ({v0, v1} : Set V3) : Set V3) := by
  constructor
  · intro hc
    obtain ⟨c, hsmul⟩ := (collinear3_iff_smul (w := v1) (v := v0) hv0v1.symm).mp hc
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨c, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    exact (sub_eq_iff_eq_add.mp hsmul).symm
  · intro hy
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
    refine (collinear3_iff_smul (w := v1) (v := v0) hv0v1.symm).mpr ⟨r, ?_⟩
    rw [← hr]; simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]

theorem affGt_of_triple {x v w y : V3} (t1 t2 t3 : ℝ) (ht3 : 0 < t3)
    (ht : t1 + t2 + t3 = 1) (hy : y = t1 • x + t2 • v + t3 • w)
    (hxv : x ≠ v) (hxw : x ≠ w) (hvw : v ≠ w) : y ∈ affGt {x, v} {w} :=
  (affGt_pair_iff hxv hxw.symm hvw.symm).mpr
    ⟨t3, ht3, t2, by rw [hy, show t1 = 1 - t2 - t3 by linarith]; module⟩

theorem complementSet_noncollinear {x v y : V3} (hxv : x ≠ v)
    (hy : y ∈ complementSet x v) : ¬ Collinear3 x v y :=
  fun hc => hy ((collinear3_iff_mem_affineSpan hxv).mp hc)

theorem complementSet_of_combo {x v w y : V3} (t1 t2 t3 : ℝ)
    (hw : w ∉ (affineSpan ℝ ({x, v} : Set V3) : Set V3))
    (ht3 : t3 ≠ 0) (ht : t1 + t2 + t3 = 1) (hy : y = t1 • x + t2 • v + t3 • w) :
    y ∈ complementSet x v := fun hyaff => by
  rw [affine_hull_2_fan] at hyaff; obtain ⟨s1, s2, hs, hcombo⟩ := hyaff
  have hq : t3 • w = (s1 - t1) • x + (s2 - t2) • v := by
    rw [hy] at hcombo
    linear_combination (norm := module) hcombo
  have hsub : w = ((s1 - t1) / t3) • x + ((s2 - t2) / t3) • v := by
    apply smul_right_injective V3 ht3
    simp only [hq, smul_add, smul_smul, mul_div_cancel₀ _ ht3]
  apply hw
  rw [affine_hull_2_fan]
  refine ⟨(s1 - t1) / t3, (s2 - t2) / t3, ?_, hsub⟩
  field_simp
  linarith

theorem azim_of_affGt_combo {y : V3} (hu : ¬ Collinear3 x v u) (hw : ¬ Collinear3 x v w)
    (t1 t2 t3 : ℝ) (ht3 : 0 < t3) (ht : t1 + t2 + t3 = 1)
    (hy : y = t1 • x + t2 • v + t3 • w) : azim x v u w = azim x v u y := by
  have hxv : x ≠ v := fun he => hw (collinear3_of_eq he.symm)
  have hxw : x ≠ w := fun he => hw (collinear3_pair_left he.symm)
  have hvw : v ≠ w := fun he => hw (he ▸ collinear3_pair_right rfl)
  have hyncol : ¬ Collinear3 x v y := complementSet_noncollinear hxv <|
    complementSet_of_combo t1 t2 t3 (fun h => hw ((collinear3_iff_mem_affineSpan hxv).mpr h))
      ht3.ne' ht hy
  exact (azim_eq_azim_iff hu hw hyncol).mpr (affGt_of_triple t1 t2 t3 ht3 ht hy hxv hxw hvw)

theorem affGt_subset_wedge2Fan (_hfan : FAN x V E) (_hvu : {v, u} ∈ E)
    (i : ℕ) (hin : i ≠ (setOfEdge v V E).ncard)
    (hncu : ¬ Collinear3 x v u) (hncw : ¬ Collinear3 x v ((sigmaFan x V E v)^[i] u)) :
    affGt {x, v} {(sigmaFan x V E v)^[i] u} ⊆ wedge2Fan x V E v u i := fun y hy => by
  have hxv : x ≠ v := fun he => hncw (collinear3_of_eq he.symm)
  have hxw : x ≠ (sigmaFan x V E v)^[i] u := fun he => hncw (collinear3_pair_left he.symm)
  have hvw : v ≠ (sigmaFan x V E v)^[i] u := fun he => hncw (collinear3_pair_right he.symm)
  obtain ⟨c, hc, hh, hcoeff⟩ := (affGt_pair_iff hxv hxw.symm hvw.symm).mp hy
  have hcombo : y = (1 - c - hh) • x + hh • v + c • (sigmaFan x V E v)^[i] u := by
    rw [sub_eq_iff_eq_add] at hcoeff; rw [hcoeff]; module
  refine ⟨?_, complementSet_of_combo (1 - c - hh) hh c
    (fun hwa => hncw ((collinear3_iff_mem_affineSpan hxv).mpr hwa)) hc.ne' (by ring) hcombo⟩
  simp only [ifAzimsFan, hin, ↓reduceIte]
  exact azim_of_affGt_combo hncu hncw (1 - c - hh) hh c hc (by ring) hcombo

theorem wedge2Fan_subset_affGt (_hfan : FAN x V E) (_hvu : {v, u} ∈ E)
    (i : ℕ) (hin : i ≠ (setOfEdge v V E).ncard)
    (hncu : ¬ Collinear3 x v u) (hncw : ¬ Collinear3 x v ((sigmaFan x V E v)^[i] u)) :
    wedge2Fan x V E v u i ⊆ affGt {x, v} {(sigmaFan x V E v)^[i] u} := fun y ⟨haz, hcomp⟩ => by
  have hxv : x ≠ v := fun he => hncu (collinear3_of_eq he.symm)
  simp only [ifAzimsFan, hin, ↓reduceIte] at haz
  exact (azim_eq_azim_iff hncu hncw (complementSet_noncollinear hxv hcomp)).mp haz

theorem wedge2Fan_eq_affGt (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (i : ℕ) (hin : i ≠ (setOfEdge v V E).ncard)
    (hncu : ¬ Collinear3 x v u) (hncw : ¬ Collinear3 x v ((sigmaFan x V E v)^[i] u)) :
    wedge2Fan x V E v u i = affGt {x, v} {(sigmaFan x V E v)^[i] u} :=
  Set.Subset.antisymm (wedge2Fan_subset_affGt hfan hvu i hin hncu hncw)
    (affGt_subset_wedge2Fan hfan hvu i hin hncu hncw)

theorem wedge2Fan_eq_affGt_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (i : ℕ) (hin : i ≠ (setOfEdge v V E).ncard) :
    wedge2Fan x V E v u i = affGt {x, v} {(sigmaFan x V E v)^[i] u} :=
  wedge2Fan_eq_affGt hfan hvu i hin (fan_not_collinear hfan hvu) <|
    fan_not_collinear hfan ((properties_of_setOfEdge_fan x V E v _ hfan).mpr
      (iterates_mem_setOfEdge hfan v u ((properties_of_setOfEdge_fan x V E v u hfan).mp hvu) i))

end Kepler.Text
end

/-! ### Section: `WedgeDisjoint` -/
section
/-!
# Kepler.Text.Fan.Topology.WedgeDisjoint

`wedge3Fan` orbit wedges, pairwise disjointness of `aff` / `affGt` regions,
`VBTIKLP`, `IBZWFFH`, and `aff_ge_inter_aff_ge` (`fan/topology.hl:1237-2288`).
-/


namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Complex

namespace TopologyInternal
end TopologyInternal
open TopologyInternal

variable {x v u w : V3} {V : Set V3} {E : Set (Set V3)} {w1 w2 : V3}

/-! ## `wedge3Fan` and Orbit Wedges (`topology.hl:1237-1343`) -/

theorem in2_orbits_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E) (i : ℕ) :
    {v, (sigmaFan x V E v)^[i] u} ∈ E :=
  (properties_of_setOfEdge_fan x V E v _ hfan).mpr
    (iterates_mem_setOfEdge hfan v u ((properties_of_setOfEdge_fan x V E v u hfan).mp hvu) i)

theorem TopologyInternal.fan_x_ne_v (hfan : FAN x V E) (hvu : {v, u} ∈ E) : x ≠ v :=
  fun he => fan_not_collinear hfan hvu (collinear3_of_eq he.symm)

theorem remark_power_map_points (hfan : FAN x V E) (hvu : {v, u} ∈ E) (i : ℕ) :
    (sigmaFan x V E v)^[i] u ∈ setOfEdge v V E ∧
    {v, (sigmaFan x V E v)^[i] u} ∈ E ∧
    ¬ Collinear3 x v ((sigmaFan x V E v)^[i] u) ∧
    x ≠ (sigmaFan x V E v)^[i] u ∧
    v ≠ (sigmaFan x V E v)^[i] u ∧
    (sigmaFan x V E v)^[i] u ∉ (affineSpan ℝ ({x, v} : Set V3) : Set V3) := by
  have hw_edge := in2_orbits_fan hfan hvu i
  have hncw := fan_not_collinear hfan hw_edge
  exact ⟨(properties_of_setOfEdge_fan x V E v _ hfan).mp hw_edge, hw_edge, hncw,
    fun he => hncw (collinear3_pair_left he.symm),
    fun he => hncw (collinear3_pair_right he.symm),
    fun hwa => hncw ((collinear3_iff_mem_affineSpan (fan_x_ne_v hfan hvu)).mpr hwa)⟩

private theorem azim_sum_core (hxv : v ≠ x) (hncu : ¬ Collinear3 x v u)
    (hnc1 : ¬ Collinear3 x v w1) (hnc2 : ¬ Collinear3 x v w2) :
    ∃ n : ℤ, azim x v u w2 = azim x v u w1 + azim x v w1 w2 + (n : ℝ) * (2 * Real.pi) := by
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (v - x) (sub_ne_zero.mpr hxv)
  have hax : (v - x : V3) = dist v x • f3 := dist_eq_norm v x ▸ halign
  obtain ⟨ψ, ru, r1, hru, hr1, hzu, hzw1⟩ := azim_frame_spec hncu hnc1 hon hax hxv
  obtain ⟨ψ2, ru2, r2, hru2, hr2, hzu2, hzw2⟩ := azim_frame_spec hncu hnc2 hon hax hxv
  obtain ⟨ψ', r1', r2', hr1', hr2', hzw1', hzw2'⟩ := azim_frame_spec hnc1 hnc2 hon hax hxv
  have hψu := exp_pos_mul_eq hru hru2 (hzu.symm.trans hzu2)
  have hE2 := exp_pos_mul_eq hr1 hr1' (hzw1.symm.trans hzw1')
  have hE1' := exp_pos_mul_eq hr2 hr2' (hzw2.symm.trans hzw2')
  rw [exp_add_I, exp_add_I, ← hψu] at hE1'
  rw [exp_add_I] at hE2
  rw [← hE2] at hE1'
  have hE3 : Complex.exp (((azim x v u w2 : ℝ) : ℂ) * I) =
      Complex.exp ((((azim x v u w1 + azim x v w1 w2 : ℝ) : ℂ)) * I) :=
    mul_left_cancel₀ (Complex.exp_ne_zero _) (by rw [hE1', mul_assoc, ← exp_add_I])
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE3
  refine ⟨n, ?_⟩
  have hc2 : ((azim x v u w2 : ℝ) : ℂ) * I =
      (((azim x v u w1 + azim x v w1 w2 + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * I := by
    rw [hn]; push_cast; ring
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hc2

private theorem eq_of_add_int_two_pi {a b : ℝ} {n : ℤ}
    (h : a = b + (n : ℝ) * (2 * Real.pi)) (hlo : -(2 * Real.pi) < a - b)
    (hhi : a - b < 2 * Real.pi) : a = b := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rcases Int.lt_trichotomy n 0 with hneg | rfl | hpos
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    nlinarith
  · simpa using h
  · have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith

theorem sum4_azim_fan (hxv : v ≠ x) (hncu : ¬ Collinear3 x v u)
    (hnc1 : ¬ Collinear3 x v w1) (hnc2 : ¬ Collinear3 x v w2)
    (hle : azim x v u w1 ≤ azim x v u w2) :
    azim x v u w2 = azim x v u w1 + azim x v w1 w2 := by
  obtain ⟨n, hn⟩ := azim_sum_core hxv hncu hnc1 hnc2
  have := azim_nonneg x v u w1; have := azim_nonneg x v w1 w2
  have := azim_lt_two_pi x v u w2; have := azim_lt_two_pi x v w1 w2
  exact eq_of_add_int_two_pi hn (by linarith) (by linarith)

theorem sum3_azim_fan (hxv : v ≠ x) (hncu : ¬ Collinear3 x v u)
    (hnc1 : ¬ Collinear3 x v w1) (hnc2 : ¬ Collinear3 x v w2)
    (hlt : azim x v u w1 + azim x v w1 w2 < 2 * Real.pi) :
    azim x v u w2 = azim x v u w1 + azim x v w1 w2 := by
  obtain ⟨n, hn⟩ := azim_sum_core hxv hncu hnc1 hnc2
  have := azim_nonneg x v u w1; have := azim_nonneg x v w1 w2
  have := azim_nonneg x v u w2; have := azim_lt_two_pi x v u w2
  exact eq_of_add_int_two_pi hn (by linarith) (by linarith)

/-- Open sector off the axis between two successive fan boundary angles. -/
noncomputable def wedge3Fan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3)
    (i : ℕ) : Set V3 :=
  {y | ifAzimsFan x V E v u i < azim x v u y ∧
    azim x v u y < ifAzimsFan x V E v u (i + 1) ∧ y ∈ complementSet x v}

theorem sum5_azim_fan (hxv : v ≠ x) (hncu : ¬ Collinear3 x v u)
    (hnc1 : ¬ Collinear3 x v w1) (hnc2 : ¬ Collinear3 x v w2)
    (hle : azim x v w1 w2 ≤ azim x v u w2) :
    azim x v u w2 = azim x v u w1 + azim x v w1 w2 := by
  obtain ⟨n, hn⟩ := azim_sum_core hxv hncu hnc1 hnc2
  have := azim_nonneg x v u w1; have := azim_nonneg x v w1 w2
  have := azim_lt_two_pi x v u w1; have := azim_lt_two_pi x v u w2
  exact eq_of_add_int_two_pi hn (by linarith) (by linarith)

theorem ifAzimsFan_eq_azim (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3)
    (i : ℕ) (hin : i < (setOfEdge v V E).ncard) :
    ifAzimsFan x V E v u i = azim x v u ((sigmaFan x V E v)^[i] u) := by
  simp [ifAzimsFan, Nat.ne_of_lt hin]

theorem wDartFan_of_ncard_gt_one (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E)
    (hcard : 1 < (setOfEdge v V E).ncard) (i : ℕ) :
    wDartFan x V E (x, v, (sigmaFan x V E v)^[i] u, (sigmaFan x V E v)^[i + 1] u)
      = wedge x v ((sigmaFan x V E v)^[i] u) ((sigmaFan x V E v)^[i + 1] u) := by
  have _ := hfan; have _ := hvu
  simp [wDartFan, hcard, Function.iterate_succ_apply']

private theorem mem_complementSet_iff_noncollinear (hfan : FAN x V E)
    (hvu : {v, u} ∈ E) (y : V3) :
    y ∈ complementSet x v ↔ ¬ Collinear3 x v y :=
  ⟨complementSet_noncollinear (fan_x_ne_v hfan hvu),
   fun hnc hyaff => hnc ((collinear3_iff_mem_affineSpan (fan_x_ne_v hfan hvu)).mpr hyaff)⟩

private theorem ncard_pos_of_edge (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    0 < (setOfEdge v V E).ncard :=
  (Set.ncard_pos (remark_finite_fan1 v V E hfan.2.2.1.1)).mpr
    ⟨u, (properties_of_setOfEdge_fan x V E v u hfan).mp hvu⟩

private theorem setOfEdge_eq_singleton_of_ncard_one (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hcard : (setOfEdge v V E).ncard = 1) : setOfEdge v V E = {u} := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard
  have hu : u = a := Set.mem_singleton_iff.mp (ha ▸ (properties_of_setOfEdge_fan x V E v u hfan).mp
    hvu)
  exact ha.trans (by rw [hu])

private theorem ncard_gt_one_of_ne_edges (hfan : FAN x V E) (hvw : {v, w} ∈ E)
    (hvw1 : {v, w1} ∈ E) (hne : w ≠ w1) : 1 < (setOfEdge v V E).ncard := by
  have hpos := ncard_pos_of_edge hfan hvw
  by_contra hle
  have h1 : (setOfEdge v V E).ncard = 1 := by omega
  have hsoe := setOfEdge_eq_singleton_of_ncard_one hfan hvw h1
  have hw1 : w1 = w := Set.mem_singleton_iff.mp (hsoe ▸ (properties_of_setOfEdge_fan x V E v w1
    hfan).mp hvw1)
  exact hne hw1.symm

private theorem ifAzimsFan_succ_eq_add {i : ℕ} (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hcard : 1 < (setOfEdge v V E).ncard) (hin : i < (setOfEdge v V E).ncard) :
    ifAzimsFan x V E v u (i + 1) =
      azim x v u ((sigmaFan x V E v)^[i] u) +
        azim x v ((sigmaFan x V E v)^[i] u) ((sigmaFan x V E v)^[i + 1] u) := by
  have hne_u : setOfEdge v V E ≠ {u} := fun he => by rw [he] at hcard; simp at hcard
  by_cases hne_i : i + 1 = (setOfEdge v V E).ncard
  · have hpm : (sigmaFan x V E v)^[i + 1] u = u := order_power_sigmaFan x V E hfan hvu hne_i
    have hθ0 : azim x v u ((sigmaFan x V E v)^[i] u) ≠ 0 := fun hθ =>
      key_lemma_cyclic x V E hfan hvu i (by omega) hin
        (unique_azim0_point_fan hfan hvu (in2_orbits_fan hfan hvu i) hθ).symm
    have hcomp := azim_compl (fan_not_collinear hfan hvu) (remark_power_map_points hfan hvu i).2.2.1
    simp only [hθ0, ↓reduceIte] at hcomp
    rw [hpm, hcomp]; simp only [ifAzimsFan, hne_i, ↓reduceIte]; ring
  · have hsuc : i + 1 < (setOfEdge v V E).ncard := by omega
    rw [ifAzimsFan_eq_azim x V E v u (i + 1) hsuc]
    exact sum_azim_power_sigmaFan hfan hvu hne_u (i + 1) i (by omega) hsuc

theorem wDart_eq_wedge3_fan {i : ℕ} (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hin : i < (setOfEdge v V E).ncard) (hcard : 1 < (setOfEdge v V E).ncard) :
    wDartFan x V E (x, v, (sigmaFan x V E v)^[i] u, (sigmaFan x V E v)^[i + 1] u)
      = wedge3Fan x V E v u i := by
  rw [wDartFan_of_ncard_gt_one hfan hvu hcard i]
  have hsucc := ifAzimsFan_succ_eq_add hfan hvu hcard hin
  have hcur := ifAzimsFan_eq_azim x V E v u i hin
  have hle2pi : ifAzimsFan x V E v u (i + 1) ≤ 2 * Real.pi := by
    by_cases h : i + 1 = (setOfEdge v V E).ncard
    · simp [ifAzimsFan, h]
    · rw [ifAzimsFan_eq_azim x V E v u (i + 1) (by omega)]
      exact (azim_lt_two_pi _ _ _ _).le
  have hncu := fan_not_collinear hfan hvu
  have hncpm := (remark_power_map_points hfan hvu i).2.2.1
  have hvx := (fan_x_ne_v hfan hvu).symm
  ext y; rw [wedge, wedge3Fan]
  constructor
  · rintro ⟨hnc, hlo, hhi⟩
    have htrans := sum3_azim_fan hvx hncu hncpm hnc (by linarith)
    exact ⟨by linarith, by linarith, (mem_complementSet_iff_noncollinear hfan hvu y).mpr hnc⟩
  · rintro ⟨hlo, hhi, hcomp⟩
    have hnc := (mem_complementSet_iff_noncollinear hfan hvu y).mp hcomp
    have htrans := sum4_azim_fan hvx hncu hncpm hnc (by linarith)
    exact ⟨hnc, by linarith, by linarith⟩

theorem aff_subset_aff_ge {x v w : V3} (hdisj : Disjoint ({x, v} : Set V3) {w}) :
    (affineSpan ℝ ({x, v} : Set V3) : Set V3) ⊆ affGe {x, v} {w} := by
  intro y hy
  rw [affine_hull_2_fan] at hy
  obtain ⟨a, b, hab, rfl⟩ := hy
  have hfin : ({x, v} ∪ {w} : Set V3).Finite := Set.toFinite _
  by_cases hvx : v = x
  · subst hvx
    have hxw : v ≠ w := Set.disjoint_iff_forall_ne.mp hdisj (Or.inl rfl) rfl
    have h2 : hfin.toFinset = ({v, w} : Finset V3) := by ext z; simp; tauto
    refine ⟨fun z => if z = v then 1 else 0, hfin, ?_, fun z hz => ?_, ?_⟩
    · rw [h2, Finset.sum_pair hxw]; simp [hxw.symm, ← add_smul, hab]
    · rcases Set.mem_singleton_iff.mp hz with rfl; simp [hxw.symm]
    · rw [h2, Finset.sum_pair hxw]; simp [hxw.symm]
  · have hxw : x ≠ w := Set.disjoint_iff_forall_ne.mp hdisj (Or.inl rfl) rfl
    have hvw : v ≠ w := Set.disjoint_iff_forall_ne.mp hdisj (Or.inr rfl) rfl
    have h3 : hfin.toFinset = ({x, v, w} : Finset V3) := by ext z; simp; tauto
    have hxnm : x ∉ ({v, w} : Finset V3) := by simp [Ne.symm hvx, hxw]
    refine ⟨fun z => if z = x then a else if z = v then b else 0, hfin, ?_, fun z hz => ?_, ?_⟩
    · rw [h3, Finset.sum_insert hxnm, Finset.sum_pair hvw]; simp [hvx, hxw.symm, hvw.symm]
    · rcases Set.mem_singleton_iff.mp hz with rfl; simp [hxw.symm, hvw.symm]
    · rw [h3, Finset.sum_insert hxnm, Finset.sum_pair hvw]; simp [hvx, hxw.symm, hvw.symm, hab]

theorem UNION_FAN (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (Set.univ : Set V3) =
      (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∪
      (⋃ i ∈ {i | 0 ≤ i ∧ i < (setOfEdge v V E).ncard}, wedge3Fan x V E v u i) ∪
      (⋃ i ∈ {i | 0 ≤ i ∧ i < (setOfEdge v V E).ncard}, wedge2Fan x V E v u i) := by
  ext y; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, true_iff]
  have hn_pos := ncard_pos_of_edge hfan hvu
  by_cases hcoll : Collinear3 x v y
  · exact Or.inl (Or.inl ((collinear3_iff_mem_affineSpan (fan_x_ne_v hfan hvu)).mp hcoll))
  · have hcomp := (mem_complementSet_iff_noncollinear hfan hvu y).mpr hcoll
    have hif0 : ifAzimsFan x V E v u 0 = 0 := by
      rw [ifAzimsFan_eq_azim x V E v u 0 hn_pos]; exact azim_self x v u
    have h_exists : ∃ i, i ≤ (setOfEdge v V E).ncard ∧ ifAzimsFan x V E v u i > azim x v u y :=
      ⟨(setOfEdge v V E).ncard, le_rfl, by simp [ifAzimsFan, azim_lt_two_pi]⟩
    set i := Nat.find h_exists
    obtain ⟨hi_bound, hi_gt⟩ := Nat.find_spec h_exists
    have hi0 : 0 < i := Nat.pos_of_ne_zero fun h => by
      have hi_gt' : ifAzimsFan x V E v u i > azim x v u y := hi_gt
      have := azim_nonneg x v u y; rw [h, hif0] at hi_gt'; linarith
    have hle_prev : ifAzimsFan x V E v u (i - 1) ≤ azim x v u y := by
      by_contra hgt
      exact Nat.find_min h_exists (by omega : i - 1 < i) ⟨by omega, lt_of_not_ge hgt⟩
    rcases eq_or_lt_of_le hle_prev with heq | hlt
    · exact Or.inr ⟨i - 1, ⟨Nat.zero_le _, by omega⟩, heq, hcomp⟩
    · exact Or.inl (Or.inr ⟨i - 1, ⟨Nat.zero_le _, by omega⟩, hlt,
        by rwa [show i - 1 + 1 = i by omega], hcomp⟩)

theorem wDart_eq_wedge3_of_ncard_eq_one (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hcard : (setOfEdge v V E).ncard = 1) :
    wDartFan x V E (x, v, u, sigmaFan x V E v u) = wedge3Fan x V E v u 0 := by
  have hsoe := setOfEdge_eq_singleton_of_ncard_one hfan hvu hcard
  have hncu := fan_not_collinear hfan hvu
  have hxv := fan_x_ne_v hfan hvu
  have hxu : x ≠ u := fun he => hncu (collinear3_pair_left he.symm)
  have hvu' : v ≠ u := fun he => hncu (collinear3_pair_right he.symm)
  have hdisj : Disjoint ({x, v} : Set V3) {u} := by
    rw [Set.disjoint_singleton_right]; simp [hxu.symm, hvu'.symm]
  have key : ∀ y : V3, ¬ Collinear3 x v y → (y ∈ affGe {x, v} {u} ↔ azim x v u y = 0) := by
    intro y hyncol
    constructor
    · rintro ⟨f, hfin, hsum, hpos, hone⟩
      have h3 : hfin.toFinset = ({x, v, u} : Finset V3) := by ext z; simp; tauto
      have hxnm : x ∉ ({v, u} : Finset V3) := by simp [hxv, hxu]
      rw [h3, Finset.sum_insert hxnm, Finset.sum_pair hvu'] at hsum hone
      have hfu0 : f u ≠ 0 := fun h0 => hyncol ((collinear3_iff_mem_affineSpan hxv).mpr (by
        rw [affine_hull_2_fan]
        exact ⟨f x, f v, by linarith, by rw [hsum, h0, zero_smul, add_zero]⟩))
      have hfu : 0 < f u := lt_of_le_of_ne (hpos u rfl) hfu0.symm
      exact (azim_eq_zero_iff_alt hncu hyncol).mpr
        ((affGt_pair_iff hxv hxu.symm hvu'.symm).mpr
          ⟨f u, hfu, f v, by rw [hsum, show f x = 1 - f v - f u by linarith]; module⟩)
    · intro h0
      obtain ⟨f, hfin, hsum, hpos, hone⟩ := (azim_eq_zero_iff_alt hncu hyncol).mp h0
      exact ⟨f, hfin, hsum, fun w hw => (hpos w hw).le, hone⟩
  have hif0 : ifAzimsFan x V E v u 0 = 0 := by simp [ifAzimsFan, hcard, azim_self]
  have hif1 : ifAzimsFan x V E v u (0 + 1) = 2 * Real.pi := by simp [ifAzimsFan, hcard]
  have hunfold : wDartFan x V E (x, v, u, sigmaFan x V E v u) = Set.univ \ affGe {x, v} {u} := by
    simp [wDartFan, hsoe]
  rw [hunfold, wedge3Fan, hif0, hif1]
  ext y; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · intro hy
    have hyaff : y ∉ (affineSpan ℝ ({x, v} : Set V3) : Set V3) := fun h => hy (aff_subset_aff_ge
      hdisj h)
    have hyncol : ¬ Collinear3 x v y := fun hc => hyaff ((collinear3_iff_mem_affineSpan hxv).mp hc)
    have haz : azim x v u y ≠ 0 := fun h0 => hy ((key y hyncol).mpr h0)
    exact ⟨lt_of_le_of_ne (azim_nonneg x v u y) haz.symm, azim_lt_two_pi x v u y, hyaff⟩
  · rintro ⟨hlo, _, hycomp⟩ hyge
    have hyncol : ¬ Collinear3 x v y := fun hc => hycomp ((collinear3_iff_mem_affineSpan hxv).mp hc)
    exact hlo.ne' ((key y hyncol).mp hyge)

theorem eq_set_wdart_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (fun w : V3 => wDartFan x V E (x, v, w, sigmaFan x V E v w)) '' {w | {v, w} ∈ E} =
      (fun i : ℕ => wedge3Fan x V E v u i) '' {i | 0 ≤ i ∧ i < (setOfEdge v V E).ncard} := by
  have hn_pos := ncard_pos_of_edge hfan hvu
  by_cases hcard : 1 < (setOfEdge v V E).ncard
  · ext y; constructor
    · rintro ⟨w, hwE, rfl⟩
      obtain ⟨j, hj, rfl⟩ := iterates_mem_sigmaFan hfan hvu ((properties_of_setOfEdge_fan x V E v w
        hfan).mp hwE)
      have h := wDart_eq_wedge3_fan hfan hvu hj hcard
      rw [Function.iterate_succ_apply'] at h
      exact ⟨j, ⟨Nat.zero_le _, hj⟩, h.symm⟩
    · rintro ⟨i, ⟨_, hi⟩, rfl⟩
      have h := wDart_eq_wedge3_fan hfan hvu hi hcard
      rw [Function.iterate_succ_apply'] at h
      exact ⟨_, in2_orbits_fan hfan hvu i, h⟩
  · have hcard1 : (setOfEdge v V E).ncard = 1 := by omega
    have hsoe := setOfEdge_eq_singleton_of_ncard_one hfan hvu hcard1
    ext y; constructor
    · rintro ⟨w, hwE, rfl⟩
      have hwu : w = u := Set.mem_singleton_iff.mp (hsoe ▸ (properties_of_setOfEdge_fan x V E v w
        hfan).mp hwE)
      subst hwu
      exact ⟨0, ⟨le_rfl, hn_pos⟩, (wDart_eq_wedge3_of_ncard_eq_one hfan hvu hcard1).symm⟩
    · rintro ⟨i, ⟨_, hi⟩, rfl⟩
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨u, hvu, wDart_eq_wedge3_of_ncard_eq_one hfan hvu hcard1⟩

theorem eq_set_aff_gt (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (fun w : V3 => affGt {x, v} {w}) '' {w | {v, w} ∈ E} =
      (fun i : ℕ => wedge2Fan x V E v u i) '' {i | 0 ≤ i ∧ i < (setOfEdge v V E).ncard} := by
  ext y; constructor
  · rintro ⟨w, hwE, rfl⟩
    obtain ⟨j, hj, rfl⟩ := iterates_mem_sigmaFan hfan hvu ((properties_of_setOfEdge_fan x V E v w
      hfan).mp hwE)
    exact ⟨j, ⟨Nat.zero_le _, hj⟩, wedge2Fan_eq_affGt_fan hfan hvu j (Nat.ne_of_lt hj)⟩
  · rintro ⟨i, ⟨_, hi⟩, rfl⟩
    exact ⟨_, in2_orbits_fan hfan hvu i, (wedge2Fan_eq_affGt_fan hfan hvu i (Nat.ne_of_lt hi)).symm⟩

theorem UNION1_FAN (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (Set.univ : Set V3) =
      (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∪
      (⋃ w ∈ {w | {v, w} ∈ E}, wDartFan x V E (x, v, w, sigmaFan x V E v w)) ∪
      (⋃ w ∈ {w | {v, w} ∈ E}, affGt {x, v} {w}) := by
  have h1 := UNION_FAN hfan hvu
  rw [← Set.sUnion_image, ← Set.sUnion_image, ← eq_set_wdart_fan hfan hvu,
    ← eq_set_aff_gt hfan hvu, Set.sUnion_image, Set.sUnion_image] at h1
  exact h1

theorem disjoint_wedge3_aff (x v u : V3) (V : Set V3) (E : Set (Set V3)) (i : ℕ) :
    wedge3Fan x V E v u i ∩ affineSpan ℝ {x, v} = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨⟨_, _, hc⟩, h⟩ => hc h

theorem disjoint_fan1 (hfan : FAN x V E) (hvw : {v, w} ∈ E) :
    wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩
      (affineSpan ℝ ({x, v} : Set V3) : Set V3) = ∅ := by
  have hncw := fan_not_collinear hfan hvw
  unfold wDartFan; dsimp only
  split_ifs with hcard hsoe hsoe0
  · exact Set.eq_empty_of_forall_notMem fun y ⟨hy, hyaff⟩ =>
      (mem_complementSet_iff_noncollinear hfan hvw y).mpr hy.1 hyaff
  · have hdisj : Disjoint ({x, v} : Set V3) {w} := by
      rw [Set.disjoint_singleton_right]
      exact fun hm => hm.elim (fun he => hncw (collinear3_pair_left he)) (fun he => hncw
        (collinear3_pair_right he))
    exact Set.eq_empty_of_forall_notMem fun _ ⟨hyge, hyaff⟩ => hyge.2 (aff_subset_aff_ge hdisj
      hyaff)
  · exact Set.eq_empty_of_forall_notMem fun _ ⟨h1, h2⟩ => h1.2 h2
  · exact Set.empty_inter _

theorem TopologyInternal.affGt_subset_affGe (s t : Set V3) : affGt s t ⊆ affGe s t :=
  fun _ ⟨f, hfin, hsum, hpos, hone⟩ => ⟨f, hfin, hsum, fun w hw => (hpos w hw).le, hone⟩

theorem disjoint_set_fan (hfan : FAN x V E) (hvw : {v, w} ∈ E) (hvw1 : {v, w1} ∈ E) :
    wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩ affGt {x, v} {w1} = ∅ := by
  have hn_pos := ncard_pos_of_edge hfan hvw
  by_cases hww1 : w = w1
  · subst hww1
    by_cases hcard : 1 < (setOfEdge v V E).ncard
    · have hwDart0 := wDart_eq_wedge3_fan hfan hvw hn_pos hcard
      rw [Function.iterate_succ_apply', Function.iterate_zero_apply] at hwDart0
      have hgt0 := (wedge2Fan_eq_affGt_fan hfan hvw 0 (Nat.ne_of_lt hn_pos)).symm
      rw [Function.iterate_zero_apply] at hgt0
      rw [hwDart0, hgt0]
      refine Set.eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨hlo, -, -⟩, ⟨hz, -⟩⟩; linarith
    · have hsoe := setOfEdge_eq_singleton_of_ncard_one hfan hvw (by omega)
      have hunfold : wDartFan x V E (x, v, w, sigmaFan x V E v w) = Set.univ \ affGe {x, v} {w} :=
        by
        simp [wDartFan, hsoe]
      rw [hunfold]
      exact Set.eq_empty_of_forall_notMem fun _ ⟨hyge, hygt⟩ => hyge.2 (affGt_subset_affGe _ _ hygt)
  · have hcard := ncard_gt_one_of_ne_edges hfan hvw hvw1 hww1
    have hne_u : setOfEdge v V E ≠ {w} := fun he => by rw [he] at hcard; simp at hcard
    obtain ⟨j, hj, rfl⟩ := iterates_mem_sigmaFan hfan hvw ((properties_of_setOfEdge_fan x V E v w1
      hfan).mp hvw1)
    have hne_j0 : j ≠ 0 := fun he => hww1 (by simp [he])
    have hwDart0 := wDart_eq_wedge3_fan hfan hvw hn_pos hcard
    rw [Function.iterate_succ_apply', Function.iterate_zero_apply] at hwDart0
    rw [hwDart0, (wedge2Fan_eq_affGt_fan hfan hvw j (Nat.ne_of_lt hj)).symm]
    refine Set.eq_empty_of_forall_notMem ?_
    rintro y ⟨⟨_, hhi, -⟩, hweq, -⟩
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hne_j0) with rfl | h1j
    · linarith
    · have hstr := azim_lt_power_sigmaFan hfan hvw hne_u j 1 h1j hj
      rw [← ifAzimsFan_eq_azim x V E v w 1 hcard, ← ifAzimsFan_eq_azim x V E v w j hj] at hstr
      linarith

theorem disjoint_fan2 (hfan : FAN x V E) (hvw : {v, w} ∈ E)
    (hvw1 : {v, w1} ∈ E) (hw1ne : w ≠ w1) :
    wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩
    wDartFan x V E (x, v, w1, sigmaFan x V E v w1) = ∅ := by
  have hcard := ncard_gt_one_of_ne_edges hfan hvw hvw1 hw1ne
  have hne_u : setOfEdge v V E ≠ {w} := fun he => by rw [he] at hcard; simp at hcard
  obtain ⟨j, hj, rfl⟩ := iterates_mem_sigmaFan hfan hvw ((properties_of_setOfEdge_fan x V E v w1
    hfan).mp hvw1)
  have hne_j0 : j ≠ 0 := fun he => hw1ne (by simp [he])
  have hwDart0 := wDart_eq_wedge3_fan hfan hvw (i := 0) (by omega) hcard
  rw [Function.iterate_succ_apply', Function.iterate_zero_apply] at hwDart0
  have hwDartj := wDart_eq_wedge3_fan hfan hvw hj hcard
  rw [Function.iterate_succ_apply'] at hwDartj
  rw [hwDart0, hwDartj]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro y ⟨⟨_, hhi, -⟩, ⟨hloj, -, -⟩⟩
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hne_j0) with rfl | h1j
  · linarith
  · have hstr := azim_lt_power_sigmaFan hfan hvw hne_u j 1 h1j hj
    rw [← ifAzimsFan_eq_azim x V E v w 1 hcard, ← ifAzimsFan_eq_azim x V E v w j hj] at hstr
    linarith

/-! ## Disjointness Family and `VBTIKLP` (`topology.hl:2033-2288`) -/

theorem mem_affGe_pair {x v w : V3} (hdisj : Disjoint ({x, v} : Set V3) {w})
    (hxv : x ≠ v) {y : V3} :
    y ∈ affGe {x, v} {w} ↔
      ∃ t1 t2 t3 : ℝ, 0 ≤ t3 ∧ t1 + t2 + t3 = 1 ∧ y = t1 • x + t2 • v + t3 • w := by
  have hxw : x ≠ w := Set.disjoint_iff_forall_ne.mp hdisj (Or.inl rfl) rfl
  have hvw' : v ≠ w := Set.disjoint_iff_forall_ne.mp hdisj (Or.inr rfl) rfl
  have hxnm : x ∉ ({v, w} : Finset V3) := by simp [hxv, hxw]
  constructor
  · rintro ⟨f, hfin, hsum, hpos, hone⟩
    have h3 : hfin.toFinset = ({x, v, w} : Finset V3) := by ext z; simp; tauto
    rw [h3, Finset.sum_insert hxnm, Finset.sum_pair hvw'] at hsum hone
    exact ⟨f x, f v, f w, hpos w rfl, by linarith, by rw [hsum]; module⟩
  · rintro ⟨t1, t2, t3, ht3, hsum, hy⟩
    have hfin : ({x, v} ∪ {w} : Set V3).Finite := Set.toFinite _
    have h3 : hfin.toFinset = ({x, v, w} : Finset V3) := by ext z; simp; tauto
    refine ⟨fun z => if z = w then t3 else if z = v then t2 else t1, hfin, ?_, fun z hz => ?_, ?_⟩
    · rw [h3, Finset.sum_insert hxnm, Finset.sum_pair hvw']
      simp only [hxv, hxw, hvw', ↓reduceIte, hy]; module
    · rcases Set.mem_singleton_iff.mp hz with rfl; simpa using ht3
    · rw [h3, Finset.sum_insert hxnm, Finset.sum_pair hvw']
      simp only [hxv, hxw, hvw', ↓reduceIte]; linarith

theorem mem_affGe_singleton_pair {x v w : V3}
    (hdisj : Disjoint ({x} : Set V3) {v, w}) (hvw' : v ≠ w) {y : V3} :
    y ∈ affGe {x} {v, w} ↔
      ∃ t1 t2 t3 : ℝ, 0 ≤ t2 ∧ 0 ≤ t3 ∧ t1 + t2 + t3 = 1 ∧ y = t1 • x + t2 • v + t3 • w := by
  have hxv : x ≠ v := Set.disjoint_iff_forall_ne.mp hdisj rfl (Or.inl rfl)
  have hxw : x ≠ w := Set.disjoint_iff_forall_ne.mp hdisj rfl (Or.inr rfl)
  constructor
  · rintro ⟨f, hfin, hsum, hpos, hone⟩
    have h3 : hfin.toFinset = ({x, v, w} : Finset V3) := by ext z; simp; tauto
    have hxnm : x ∉ ({v, w} : Finset V3) := by simp [hxv, hxw]
    rw [h3, Finset.sum_insert hxnm, Finset.sum_pair hvw'] at hsum hone
    refine ⟨f x, f v, f w, hpos v (Or.inl rfl), hpos w (Or.inr rfl), by linarith, ?_⟩
    rw [hsum]
    module
  · rintro ⟨t1, t2, t3, ht2, ht3, hsum, hy⟩
    rw [show t1 = 1 - t2 - t3 by linarith] at hy
    exact Affsign.of_triple t2 t3 ht2 ht3 hy hxv hxw hvw'

theorem disjoint_fan3 (hfan : FAN x V E) (hvw : {v, w} ∈ E) :
    (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∩ affGt {x, v} {w} = ∅ := by
  have hncw := fan_not_collinear hfan hvw
  have hxv := fan_x_ne_v hfan hvw
  have hxw : x ≠ w := fun he => hncw (collinear3_pair_left he.symm)
  have hvw' : v ≠ w := fun he => hncw (collinear3_pair_right he.symm)
  refine Set.eq_empty_of_forall_notMem fun y ⟨hyaff, hygt⟩ => ?_
  rw [affine_hull_2_fan] at hyaff
  obtain ⟨t1, t2, ht, rfl⟩ := hyaff
  obtain ⟨c, hc, h, hy⟩ := (affGt_pair_iff hxv hxw.symm hvw'.symm).mp hygt
  have h1 : c • (w - x) = (t1 - 1 + h) • x + (t2 - h) • v := by
    have : c • (w - x) = t1 • x + t2 • v - x - h • (v - x) := by rw [hy]; module
    rw [this]; module
  refine hncw ((collinear3_iff_mem_affineSpan hxv).mpr (by
    rw [affine_hull_2_fan]
    refine ⟨1 + c⁻¹ * (t1 - 1 + h), c⁻¹ * (t2 - h),
      by linear_combination c⁻¹ * ht, ?_⟩
    have h3 : w = x + c⁻¹ • (c • (w - x)) := by rw [inv_smul_smul₀ hc.ne']; module
    rw [h3, h1]; module))

theorem remark3_fan (hfan : FAN x V E) (hvw : {v, w} ∈ E)
    (hvw1 : {v, w1} ∈ E) (hww1 : w ≠ w1) :
    affGt {x, v} {w} ∩ affGt {x, v} {w1} = ∅ := by
  obtain ⟨i, hi, rfl⟩ := iterates_mem_sigmaFan hfan hvw ((properties_of_setOfEdge_fan x V E v w1
    hfan).mp hvw1)
  have hn_pos : 0 < (setOfEdge v V E).ncard := by omega
  have hgt0 := (wedge2Fan_eq_affGt_fan hfan hvw 0 (Nat.ne_of_lt hn_pos)).symm
  rw [Function.iterate_zero_apply] at hgt0
  rw [hgt0, (wedge2Fan_eq_affGt_fan hfan hvw i (Nat.ne_of_lt hi)).symm]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨⟨hz0, -⟩, ⟨hzi, -⟩⟩
  rw [ifAzimsFan_eq_azim x V E v w 0 hn_pos, Function.iterate_zero_apply, azim_self] at hz0
  rw [ifAzimsFan_eq_azim x V E v w i hi] at hzi
  exact hww1 (unique_azim0_point_fan hfan hvw hvw1 (hzi.trans hz0.symm))

theorem VBTIKLP (hfan : FAN x V E) :
    (∀ v u : V3, {v, u} ∈ E →
      (Set.univ : Set V3) =
        (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∪
        (⋃ w ∈ {w | {v, w} ∈ E}, wDartFan x V E (x, v, w, sigmaFan x V E v w)) ∪
        (⋃ w ∈ {w | {v, w} ∈ E}, affGt {x, v} {w})) ∧
    (∀ v w : V3, {v, w} ∈ E →
      wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩
        (affineSpan ℝ ({x, v} : Set V3) : Set V3) = ∅) ∧
    (∀ v w w1 : V3, {v, w} ∈ E → {v, w1} ∈ E →
      wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩ affGt {x, v} {w1} = ∅) ∧
    (∀ v w w1 : V3, {v, w} ∈ E → {v, w1} ∈ E → w ≠ w1 →
      wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩
      wDartFan x V E (x, v, w1, sigmaFan x V E v w1) = ∅) ∧
    (∀ v w w1 : V3, {v, w} ∈ E → {v, w1} ∈ E → w ≠ w1 →
      affGt {x, v} {w} ∩ affGt {x, v} {w1} = ∅) ∧
    (∀ v w : V3, {v, w} ∈ E →
      (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∩ affGt {x, v} {w} = ∅) :=
  ⟨fun _ _ h => UNION1_FAN hfan h, fun _ _ h => disjoint_fan1 hfan h,
   fun _ _ _ h h1 => disjoint_set_fan hfan h h1, fun _ _ _ h h1 hne => disjoint_fan2 hfan h h1 hne,
   fun _ _ _ h h1 hne => remark3_fan hfan h h1 hne, fun _ _ h => disjoint_fan3 hfan h⟩

theorem disjiont_union_fan (hfan : FAN x V E) (hvw : {v, w} ∈ E) (hvw1 : {v, w1} ∈ E) :
    wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩
      ((affineSpan ℝ ({x, v} : Set V3) : Set V3) ∪ affGt {x, v} {w1}) = ∅ := by
  rw [Set.inter_union_distrib_left, disjoint_set_fan hfan hvw hvw1,
    disjoint_fan1 hfan hvw, Set.union_empty]

theorem aff_ge_subset_aff_gt_union_aff (hfan : FAN x V E) (hvw : {v, w} ∈ E) :
    affGe {x} {v, w} ⊆ affGt {x, v} {w} ∪ (affineSpan ℝ ({x, v} : Set V3) : Set V3) := by
  have hncw := fan_not_collinear hfan hvw
  have hxv := fan_x_ne_v hfan hvw
  have hxw : x ≠ w := fun he => hncw (collinear3_pair_left he.symm)
  have hvw' : v ≠ w := fun he => hncw (collinear3_pair_right he.symm)
  have hdisj : Disjoint ({x} : Set V3) {v, w} := by rw [Set.disjoint_singleton_left]; simp [hxv,
    hxw]
  intro y hy
  obtain ⟨t1, t2, t3, _, ht3, hsum, rfl⟩ := (mem_affGe_singleton_pair hdisj hvw').mp hy
  rcases eq_or_lt_of_le ht3 with rfl | ht3pos
  · exact Or.inr (by rw [affine_hull_2_fan]; exact ⟨t1, t2, by linarith, by simp⟩)
  · exact Or.inl ((affGt_pair_iff hxv hxw.symm hvw'.symm).mpr
      ⟨t3, ht3pos, t2, by rw [show t1 = 1 - t2 - t3 by linarith]; module⟩)

theorem IBZWFFH (hfan : FAN x V E) (hvw : {v, w} ∈ E) (hvw1 : {v, w1} ∈ E) :
    wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩ affGe {x} {v, w1} = ∅ :=
  Set.eq_empty_of_subset_empty
    ((Set.inter_subset_inter_right _ (Set.union_comm _ _ ▸ aff_ge_subset_aff_gt_union_aff hfan
      hvw1)).trans
      (disjiont_union_fan hfan hvw hvw1).subset)

theorem aff_ge_inter_aff_ge {x v w : V3} (hnc : ¬ Collinear3 x v w) :
    affGe {x} {v, w} = affGe {x, v} {w} ∩ affGe {x, w} {v} := by
  have hxv : x ≠ v := fun he => hnc (collinear3_of_eq he.symm)
  have hxw : x ≠ w := fun he => hnc (collinear3_pair_left he.symm)
  have hvw' : v ≠ w := fun he => hnc (collinear3_pair_right he.symm)
  have hdisj1 : Disjoint ({x} : Set V3) {v, w} := by rw [Set.disjoint_singleton_left]; simp [hxv,
    hxw]
  have hdisj2 : Disjoint ({x, v} : Set V3) {w} := by rw [Set.disjoint_singleton_right]; simp
    [hxw.symm, hvw'.symm]
  have hdisj3 : Disjoint ({x, w} : Set V3) {v} := by rw [Set.disjoint_singleton_right]; simp
    [hxv.symm, hvw']
  ext y; constructor
  · intro hy
    obtain ⟨t1, t2, t3, ht2, ht3, hsum, rfl⟩ := (mem_affGe_singleton_pair hdisj1 hvw').mp hy
    exact ⟨(mem_affGe_pair hdisj2 hxv).mpr ⟨t1, t2, t3, ht3, hsum, rfl⟩,
      (mem_affGe_pair hdisj3 hxw).mpr ⟨t1, t3, t2, ht2, by linarith, by module⟩⟩
  · rintro ⟨hy1, hy2⟩
    obtain ⟨t1, t2, t3, ht3, hsum1, hy1⟩ := (mem_affGe_pair hdisj2 hxv).mp hy1
    obtain ⟨t1', t2', t3', ht3', hsum2, hy2⟩ := (mem_affGe_pair hdisj3 hxw).mp hy2
    have hsub : (t3 - t2') • w = (t1' - t1) • x + (t3' - t2) • v := by
      have h12 : t1 • x + t2 • v + t3 • w = t1' • x + t2' • w + t3' • v := hy1.symm.trans hy2
      calc (t3 - t2') • w = (t1 • x + t2 • v + t3 • w) - (t1 • x + t2 • v + t2' • w) := by module
        _ = (t1' • x + t2' • w + t3' • v) - (t1 • x + t2 • v + t2' • w) := by rw [h12]
        _ = (t1' - t1) • x + (t3' - t2) • v := by module
    by_cases hz : t3 - t2' = 0
    · exact (mem_affGe_singleton_pair hdisj1 hvw').mpr
        ⟨t1', t3', t2', ht3', by linarith, by linarith, by rw [hy2]; module⟩
    · exfalso
      refine hnc ((collinear3_iff_mem_affineSpan hxv).mpr (by
        rw [affine_hull_2_fan]
        refine ⟨(t3 - t2')⁻¹ * (t1' - t1), (t3 - t2')⁻¹ * (t3' - t2), ?_, ?_⟩
        · rw [← mul_add, show t1' - t1 + (t3' - t2) = t3 - t2' by linarith, inv_mul_cancel₀ hz]
        · rw [← inv_smul_smul₀ hz w, hsub]; module))

end Kepler.Text
end
