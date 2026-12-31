/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: LeafRank, LeafOrder
module

public import LeanPool.Kepler.Text.Packing.Ox3q1h.Defs

/-!
# Leaf Ranking Around a Spine Edge (`Kepler.Text.Packing.Ox3q1h.LeafRank`)

Establishes finiteness, boundedness, symmetry, and azimuth-ordered periodic
enumeration (`LEAF_RANKING_LEMMA`) of the leaf set `s_leaf V [u0, u1]` around a
packing spine edge, together with wedge containment (`MCELL_IN_WEDGE`), cell
avoidance (`MCELL_AVOID_LEAVES`), and the `LEAF_RANK_GG_SUM` cluster sum identity
for Flyspeck `OXLZLEZ`.
-/

@[expose] public section

/-! ### Section: `LeafRank` -/
section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Pointwise

theorem LEAF_RANKING_LEMMA (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ)
    (hn : 0 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V ul) n) (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) :
    ∃ f : ℕ → V3, f '' (univ : Set ℕ) = sLeaf V ul ∧ (∀ i, f (i + n) = f i) ∧
      (∀ i j, i < n → j < n → i < j →
        azim (elV ul 0) (elV ul 1) w0 (f i) < azim (elV ul 0) (elV ul 1) w0 (f j)) := by
  classical
  obtain ⟨g, himg, hmono⟩ := STRICT_SORT_FINITE (α := V3)
    (lt := fun v w => azim (elV ul 0) (elV ul 1) w0 v ≤ azim (elV ul 0) (elV ul 1) w0 w)
    (sLeaf V ul) n
    (fun x y hx hy h1 h2 => p25_leaf_azim_inj V ul w0 x y hp hs hnc hx hy (le_antisymm h1 h2))
    (fun _ _ _ _ _ _ => le_trans) hsize
  refine ⟨fun i => g (i % n + 1), ?_, fun i => by simp [Nat.add_mod_right], fun i j hi hj hij => ?_⟩
  · ext q; rw [himg]; constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨i % n + 1, ⟨by omega, by have := Nat.mod_lt i hn; omega⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      refine ⟨k - 1, Set.mem_univ _, ?_⟩
      simp [Nat.mod_eq_of_lt (by omega : k - 1 < n), Nat.sub_add_cancel hk1]
  · simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using
      not_le.mp (hmono (i + 1) (j + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega))

theorem S_LEAF_SET (V : Set V3) (ul : List V3) :
    sLeaf V ul = {u | leaf V [elV ul 0, elV ul 1, u] ∧
      (ccKe V [elV ul 0, elV ul 1, u] = 4 ∨ ccKe V [elV ul 1, elV ul 0, u] = 4)} := rfl

theorem LEAF_RANK_COLLINEAR (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (k : ℕ) (hp : Packing V) (hs : saturated V) (hr : leafRank V ul w0 n f) :
    ¬ Collinear3 (elV ul 0) (elV ul 1) (f k) :=
  s_leaf_collinear V ul (f k) hp hs (hr.1 ▸ ⟨k, Set.mem_univ _, rfl⟩)

theorem S_LEAF_SUBSET_PACKING (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) : sLeaf V ul ⊆ V := by
  let _ := hp; let _ := hs
  intro x hx
  exact (hx.1.1.2 [elV ul 0, elV ul 1, x] ⟨⟨[], rfl⟩, by simp⟩).2.1 (by simp)

theorem p25_not_affdep3 {a b x : V3} (hab : a ≠ b) (hax : a ≠ x) (_hbx : b ≠ x)
    (hcol : ¬ Collinear3 a b x) : ¬ affineDependent ({a, b, x} : Set V3) := by
  intro haff
  refine haff ((affineIndependent_set_iff_linearIndependent_vsub (k := ℝ) (by simp : a ∈ ({a, b, x}
    : Set V3))).mpr ?_)
  have hdiff : (({a, b, x} : Set V3) \ {a}) = ({b, x} : Set V3) := by
    ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩ <;> tauto
    · rintro (rfl | rfl) <;> [exact ⟨Or.inr (Or.inl rfl), hab.symm⟩; exact ⟨Or.inr (Or.inr rfl),
      hax.symm⟩]
  have himg : ((fun p : V3 => p -ᵥ a) '' ({b, x} : Set V3)) = ({b - a, x - a} : Set V3) := by
    rw [Set.image_insert_eq, Set.image_singleton]; rfl
  rw [hdiff, himg]
  refine linearIndependent_subtype_iff.mpr <| LinearIndepOn.id_insert
    (LinearIndepOn.singleton (sub_ne_zero.mpr hax.symm)) fun hm => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  by_cases hc0 : c = 0
  · rw [hc0, zero_smul] at hc; exact hab (sub_eq_zero.mp hc.symm).symm
  · exact hcol ((collinear3_iff_smul (hw := hab.symm)).mpr ⟨c⁻¹, by
      rw [hc.symm, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩)

theorem S_LEAF_BOUNDED (V : Set V3) (ul : List V3) (hp : Packing V) (hs : saturated V) :
    sLeaf V ul ⊆ Metric.ball (elV ul 0) (2 * Real.sqrt 2) := by
  intro x hx
  have hnc := s_leaf_collinear V ul x hp hs hx
  have haff := p25_not_affdep3 (ne₁₂_of_not_collinear hnc) (ne₁₃_of_not_collinear hnc)
    (ne₂₃_of_not_collinear hnc) hnc
  have hradlt : radV ({elV ul 0, elV ul 1, x} : Set V3) < Real.sqrt 2 := by
    have h2 := hx.1.2
    rw [hl] at h2
    simpa using h2
  have d0 := OAPVION2_concl ({elV ul 0, elV ul 1, x} : Set V3) haff (elV ul 0) (by simp)
  have d1 := OAPVION2_concl ({elV ul 0, elV ul 1, x} : Set V3) haff x (by simp)
  have htri := dist_triangle (elV ul 0) (circumcenter ({elV ul 0, elV ul 1, x} : Set V3)) x
  rw [dist_comm (elV ul 0) (circumcenter _), ← d0, ← d1] at htri
  rw [Metric.mem_ball, dist_comm]; linarith

theorem S_LEAF_FINITE (V : Set V3) (ul : List V3) (hp : Packing V) (hs : saturated V) :
    (sLeaf V ul).Finite :=
  (hp.finite_inter_ball (2 * Real.sqrt 2 + ‖(elV ul 0 : V3)‖ + 1)).subset fun x hx => by
    have hbc := S_LEAF_BOUNDED V ul hp hs hx
    simp only [Metric.mem_ball, dist_eq_norm] at hbc
    refine ⟨S_LEAF_SUBSET_PACKING V ul hp hs hx, ?_⟩
    have hdist : ‖x‖ ≤ ‖x - elV ul 0‖ + ‖elV ul 0‖ := by
      simpa using norm_add_le (x - elV ul 0) (elV ul 0)
    simp only [Metric.mem_ball, dist_zero_right]; linarith

theorem S_LEAF_SYM (V : Set V3) (u0 u1 : V3) (hp : Packing V) (hs : saturated V) :
    sLeaf V [u1, u0] = sLeaf V [u0, u1] := by
  ext u
  change (leaf V [u1, u0, u] ∧ (ccKe V [u1, u0, u] = 4 ∨ ccKe V [u0, u1, u] = 4)) ↔
    (leaf V [u0, u1, u] ∧ (ccKe V [u0, u1, u] = 4 ∨ ccKe V [u1, u0, u] = 4))
  exact ⟨fun ⟨h, hc⟩ => ⟨(ZASUVOR hp hs h).1, hc.symm⟩, fun ⟨h, hc⟩ => ⟨(ZASUVOR hp hs h).1,
    hc.symm⟩⟩

theorem MCELL_AVOID_LEAVES (V : Set V3) (ul : List V3) (X : Set V3) (hp : Packing V)
    (hs : saturated V) (hn : ¬ nullSet X) (hm : X ∈ mcellSet V) :
    ∃ v, v ∈ X ∧ ∀ u, u ∈ sLeaf V ul → ¬ v ∈ affGe {elV ul 0, elV ul 1} {u} := by
  let _ := hm
  by_contra hcon; push Not at hcon
  apply hn
  refine measure_mono_null ?_ ((measure_biUnion_null_iff (S_LEAF_FINITE V ul hp hs).countable).mpr
    fun u _ => NULLSET_AFF_2_1 (elV ul 0) (elV ul 1) u)
  intro v hv
  obtain ⟨u, hu, hvu⟩ := hcon v hv
  exact Set.mem_biUnion hu hvu

private theorem p25w3_wedge_bounds {x y z p u u' : V3} (hxy : y ≠ x)
    (hz : ¬ Collinear3 x y z) (hp : ¬ Collinear3 x y p) (hu : ¬ Collinear3 x y u)
    (hu' : ¬ Collinear3 x y u') (hpw : p ∈ wedge x y u u') (hord : azim x y z u ≤ azim x y z u') :
    azim x y z u < azim x y z p ∧ azim x y z p < azim x y z u' := by
  have hdec := sum4_azim_fan hxy hz hu hu' hord
  obtain ⟨-, hpa, hpb⟩ := hpw
  rcases le_total (azim x y z u) (azim x y z p) with hc | hc
  · have hcp := sum4_azim_fan hxy hz hu hp hc; exact ⟨by linarith, by linarith⟩
  · exfalso
    have hcp := sum4_azim_fan hxy hz hp hu hc
    have hcomp := azim_compl hp hu
    split_ifs at hcomp with h0
    · linarith
    · linarith [azim_lt_two_pi x y z u', azim_nonneg x y z p]

private theorem p25w3_wedge_disjoint_aux (x y z : V3) (n : ℕ) (g : ℕ → V3)
    (h1 : ¬ Collinear3 x y z) (h2 : ∀ i : ℕ, i ∈ Finset.Icc 1 n → ¬ Collinear3 x y (g i))
    (h3 : g (n + 1) = g 1)
    (h4 : ∀ j k : ℕ, j ∈ Finset.Icc 1 n → k ∈ Finset.Icc 1 n → j < k → azim x y z (g j) < azim x y z
      (g k))
    {j k : ℕ} (hjk : j < k) (hjn : j ∈ Finset.Icc 1 n) (hkn : k ∈ Finset.Icc 1 n) :
    (wedge x y (g j) (g (j + 1)) ∩ wedge x y (g k) (g (k + 1))) = ∅ := by
  have hxy : y ≠ x := fun h => h1 (by rw [h]; exact collinear3_of_eq rfl)
  have hjn' := Finset.mem_Icc.mp hjn; have hkn' := Finset.mem_Icc.mp hkn
  have h1I : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hnI : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hmem_j1 : (j + 1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hordj := (h4 j (j + 1) hjn hmem_j1 (by omega)).le
  have hA1j : azim x y z (g 1) ≤ azim x y z (g j) := by
    rcases eq_or_lt_of_le hjn'.1 with rfl | hlt
    · exact le_rfl
    · exact (h4 1 j h1I hjn hlt).le
  have hAn := h4 1 n h1I hnI (by omega)
  have hstepAn := sum4_azim_fan hxy h1 (h2 1 h1I) (h2 n hnI) hAn.le
  have hcomp1 : azim x y (g n) (g 1) = 2 * Real.pi - (azim x y z (g n) - azim x y z (g 1)) := by
    have h := azim_compl (h2 1 h1I) (h2 n hnI)
    split_ifs at h with h0 <;> linarith
  rw [Set.eq_empty_iff_forall_notMem]
  rintro p ⟨hp1, hp2⟩
  have ⟨hb11, hb12⟩ := p25w3_wedge_bounds hxy h1 hp1.1 (h2 j hjn) (h2 (j + 1) hmem_j1) hp1 hordj
  rcases Nat.lt_or_ge k n with hklt | hkeq
  · have hmem_k1 : (k + 1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have ⟨hb21, _⟩ := p25w3_wedge_bounds hxy h1 hp1.1 (h2 k hkn) (h2 (k + 1) hmem_k1) hp2
      (h4 k (k + 1) hkn hmem_k1 (by omega)).le
    have hmid : azim x y z (g (j + 1)) ≤ azim x y z (g k) := by
      rcases eq_or_lt_of_le (by omega : j + 1 ≤ k) with h | h
      · rw [h]
      · exact (h4 _ _ hmem_j1 hkn h).le
    linarith
  · have hkeq' : k = n := by omega
    rw [hkeq', h3] at hp2
    obtain ⟨-, hlow2, hhigh2⟩ := hp2
    have hmid : azim x y z (g (j + 1)) ≤ azim x y z (g n) := by
      rcases eq_or_lt_of_le (by omega : j + 1 ≤ n) with h | h
      · rw [h]
      · exact (h4 _ _ hmem_j1 hnI h).le
    have hstepP := sum4_azim_fan hxy h1 hp1.1 (h2 n hnI) (by linarith)
    have hcomp2 := azim_compl hp1.1 (h2 n hnI)
    split_ifs at hcomp2 with h0 <;> linarith

private theorem p25w3_wedge_disjoint_leaves (V : Set V3) (ul : List V3) (w0 : V3)
    (n : ℕ) (f : ℕ → V3) (hp : Packing V) (hs : saturated V)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hr : leafRank V ul w0 n f) :
    ∀ i j, i < n → j < n → i ≠ j →
      (wedge (elV ul 0) (elV ul 1) (f i) (f (i + 1)) ∩
        wedge (elV ul 0) (elV ul 1) (f j) (f (j + 1))) = ∅ := by
  set g : ℕ → V3 := fun k => f (k - 1)
  have h2 : ∀ i ∈ Finset.Icc 1 n, ¬ Collinear3 (elV ul 0) (elV ul 1) (g i) := fun i _ =>
    LEAF_RANK_COLLINEAR V ul w0 n f (i - 1) hp hs hr
  have h3 : g (n + 1) = g 1 := by simpa [g] using hr.2.1 0
  have h4 : ∀ j k, j ∈ Finset.Icc 1 n → k ∈ Finset.Icc 1 n → j < k →
      azim (elV ul 0) (elV ul 1) w0 (g j) < azim (elV ul 0) (elV ul 1) w0 (g k) :=
    fun j k hj hk hjk => by
      have hj' := Finset.mem_Icc.mp hj; have hk' := Finset.mem_Icc.mp hk
      exact hr.2.2 (j - 1) (k - 1) (by omega) (by omega) (by omega)
  intro i j hi hj hij
  have hi' : i + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hj' : j + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rcases lt_trichotomy i j with hlt | heq | hgt
  · simpa [g] using p25w3_wedge_disjoint_aux _ _ w0 n g hnc h2 h3 h4 (by omega) hi' hj'
  · exact absurd heq hij
  · rw [Set.inter_comm]
    simpa [g] using p25w3_wedge_disjoint_aux _ _ w0 n g hnc h2 h3 h4 (by omega) hj' hi'

theorem MCELL_WEDGE_UNIQUE (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (X : Set V3) (hp : Packing V) (hs : saturated V) (hsize : HasSizeP25 (sLeaf V ul) n)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hr : leafRank V ul w0 n f)
    (hm : X ∈ mcellSet V) (hn : ¬ nullSet X) (he : {elV ul 0, elV ul 1} ∈ edgeX V X) :
    ∀ i j, i < n → j < n →
      X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) →
      X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f j) (f (j + 1)) → i = j := by
  let _ := hm; let _ := he; let _ := hsize
  have hcol : ∀ k, ¬ Collinear3 (elV ul 0) (elV ul 1) (f k) := fun k =>
    LEAF_RANK_COLLINEAR V ul w0 n f k hp hs hr
  intro i j hi hj hWi hWj; by_contra hne
  have hdis := p25w3_wedge_disjoint_leaves V ul w0 n f hp hs hnc hr i j hi hj hne
  have hsub : X ⊆ affGe ({elV ul 0, elV ul 1} : Set V3) {f i} ∪
      affGe ({elV ul 0, elV ul 1} : Set V3) {f (i + 1)} ∪
      affGe ({elV ul 0, elV ul 1} : Set V3) {f j} ∪
      affGe ({elV ul 0, elV ul 1} : Set V3) {f (j + 1)} := fun z hz => by
    rcases WEDGE_WEDGE_GE _ _ _ _ (hcol i) (hcol (i + 1)) (hWi hz) with (hw1 | hA) | hB
    · rcases WEDGE_WEDGE_GE _ _ _ _ (hcol j) (hcol (j + 1)) (hWj hz) with (hw2 | hAj) | hBj
      · have hmem : z ∈ wedge (elV ul 0) (elV ul 1) (f i) (f (i + 1)) ∩
            wedge (elV ul 0) (elV ul 1) (f j) (f (j + 1)) := ⟨hw1, hw2⟩
        rw [hdis] at hmem; exact absurd hmem (Set.notMem_empty z)
      · exact Or.inl (Or.inr hAj)
      · exact Or.inr hBj
    · exact Or.inl (Or.inl (Or.inl hA))
    · exact Or.inl (Or.inl (Or.inr hB))
  refine hn (measure_mono_null hsub ?_)
  exact measure_union_null (measure_union_null (measure_union_null
    (NULLSET_AFF_2_1 _ _ _) (NULLSET_AFF_2_1 _ _ _)) (NULLSET_AFF_2_1 _ _ _)) (NULLSET_AFF_2_1 _ _
      _)

theorem LEAF_RANK_PERIODIC (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hr : leafRank V ul w0 n f) : periodic f n := hr.2.1

theorem LEAF_RANK_AZIM_INJ (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i j : ℕ) (hs : saturated V) (hp : Packing V) (hn : n ≠ 0)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hr : leafRank V ul w0 n f) :
    (azim (elV ul 0) (elV ul 1) (f i) (f j) = 0 ↔ i % n = j % n) := by
  have hper := LEAF_RANK_PERIODIC V ul w0 n f hr
  have hcol := fun k => LEAF_RANK_COLLINEAR V ul w0 n f k hp hs hr
  refine ⟨fun h0 => ?_, fun hm => by rw [PERIODIC_EQ_IMAGE hn hper hm, azim_self]⟩
  by_contra hne
  have hlt1 := Nat.mod_lt i (Nat.pos_of_ne_zero hn); have hlt2 := Nat.mod_lt j (Nat.pos_of_ne_zero
    hn)
  have hfi := p25_f_mod hper i; have hfj := p25_f_mod hper j
  rcases lt_trichotomy (i % n) (j % n) with hlt | heq | hgt
  · have hord := hr.2.2 _ _ hlt1 hlt2 hlt; rw [hfi, hfj] at hord
    have := ((azim_eq_azim_iff hnc (hcol i) (hcol j)).trans (azim_eq_zero_iff_alt (hcol i) (hcol
      j)).symm).mpr h0
    linarith
  · exact hne heq
  · have hord := hr.2.2 _ _ hlt2 hlt1 hgt; rw [hfj, hfi] at hord
    have := ((azim_eq_azim_iff hnc (hcol j) (hcol i)).trans (azim_eq_zero_iff (hcol i) (hcol
      j)).symm).mpr h0
    linarith

theorem LEAF_RANK_AZIM_NZ (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hs : saturated V) (hp : Packing V) (hr : leafRank V ul w0 n f)
    (hn : 1 < n) (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) :
    ¬ (azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) = 0) := by
  rw [LEAF_RANK_AZIM_INJ V ul w0 n f i (i + 1) hs hp (by omega) hnc hr]
  exact MOD_INJ1_ALT_p25 (by omega) (by omega) (by norm_num) i

theorem p25w5_collinear3_line_affGe {v0 v1 w x : V3} (hcolx : Collinear3 v0 v1 x)
    (hw : ¬Collinear3 v0 v1 w) : x ∈ affGe ({v0, v1} : Set V3) ({w} : Set V3) := by
  have h01 := ne₁₂_of_not_collinear hw; have h0w := ne₁₃_of_not_collinear hw; have h1w :=
    ne₂₃_of_not_collinear hw
  have hfin : ({v0, v1} ∪ {w} : Set V3).Finite := by simp
  have hT : hfin.toFinset = ({v0, v1, w} : Finset V3) := by ext z; simp; tauto
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := v0) (w := v1) h01.symm).1 hcolx
  refine ⟨fun z => if z = v0 then 1 - c else if z = v1 then c else 0, hfin, ?_, ?_, ?_⟩
  · rw [hT, Finset.sum_insert (by simp [h01, h0w]), Finset.sum_insert (by simp [h1w]),
    Finset.sum_singleton]
    simp [h01.symm, h0w.symm, h1w.symm]; linear_combination (norm := module) hc
  · rintro z rfl; simp [h0w.symm, h1w.symm]
  · rw [hT, Finset.sum_insert (by simp [h01, h0w]), Finset.sum_insert (by simp [h1w]),
    Finset.sum_singleton]
    simp [h01.symm, h0w.symm, h1w.symm]

theorem p25w5_affGt_le_affGe (s t : Set V3) : affGt s t ⊆ affGe s t :=
  fun _ ⟨f, hf, hvec, hpos, hone⟩ => ⟨f, hf, hvec, fun w hw => (hpos w hw).le, hone⟩

theorem MCELL_IN_WEDGE (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (X : Set V3) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V ul) n) (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0)
    (hr : leafRank V ul w0 n f) (hm : X ∈ mcellSet V) (hnn : ¬ nullSet X)
    (he : {elV ul 0, elV ul 1} ∈ edgeX V X) :
    ∃ i, i < n ∧ X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by
  classical
  let _ := hsize
  have hfleaf : ∀ j, f j ∈ sLeaf V ul := fun j => hr.1 ▸ ⟨j, Set.mem_univ _, rfl⟩
  have hleaf : ∀ j, leaf V [elV ul 0, elV ul 1, f j] := fun j => s_leaf_leaf V ul (f j) (hfleaf j)
  have hcol : ∀ j, ¬ Collinear3 (elV ul 0) (elV ul 1) (f j) := fun j =>
    LEAF_RANK_COLLINEAR V ul w0 n f j hp hs hr
  have hfper0 : f n = f 0 := by simpa using hr.2.1 0
  obtain ⟨v, hvX, hvavoid⟩ := MCELL_AVOID_LEAVES V ul X hp hs hnn hm
  have hncv : ¬ Collinear3 (elV ul 0) (elV ul 1) v := fun hcolv =>
    hvavoid (f 0) (hfleaf 0) (p25w5_collinear3_line_affGe hcolv (hcol 0))
  have key : ∃ i, i < n ∧ v ∈ wedge (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by
    by_cases htop : v ∈ wedge (elV ul 0) (elV ul 1) (f (n - 1)) (f 0)
    · exact ⟨n - 1, by omega, by rwa [show n - 1 + 1 = n by omega, hfper0]⟩
    · have hz0 : azim (elV ul 0) (elV ul 1) (f (n - 1)) (f 0) ≠ 0 := fun h0 => by
        have hmod := (LEAF_RANK_AZIM_INJ V ul w0 n f (n - 1) 0 hs hp (by omega) hnc hr).1 h0
        rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hmod; omega
      have hvmem : v ∈ wedgeGe (elV ul 0) (elV ul 1) (f 0) (f (n - 1)) := by
        rw [← WEDGE_COMPLEMENT _ _ _ _ hz0]; exact ⟨Set.mem_univ v, htop⟩
      have hv0lt : 0 < azim (elV ul 0) (elV ul 1) (f 0) v :=
        lt_of_le_of_ne hvmem.1 fun hz =>
          hvavoid (f 0) (hfleaf 0) (p25w5_affGt_le_affGe _ _ ((azim_eq_zero_iff_alt (hcol 0) hncv).1
            hz.symm))
      set S := (Finset.Ico 0 n).filter fun i =>
        azim (elV ul 0) (elV ul 1) (f 0) (f i) < azim (elV ul 0) (elV ul 1) (f 0) v
      have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, by
        rwa [azim_self]⟩⟩
      set m := S.max' hS
      have hm_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
      have hm_lt : m < n := (Finset.mem_Ico.mp hm_mem.1).2
      have hm_az := hm_mem.2
      have hm_ub : ∀ j < n, azim (elV ul 0) (elV ul 1) (f 0) (f j) < azim (elV ul 0) (elV ul 1) (f
        0) v → j ≤ m :=
        fun j hj hjaz => Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le
          _, hj⟩, hjaz⟩)
      have hSUCm : m + 1 < n := by
        by_contra hcon
        have hmeq : m = n - 1 := by omega
        change azim (elV ul 0) (elV ul 1) (f 0) (f m) < azim (elV ul 0) (elV ul 1) (f 0) v at hm_az
        rw [hmeq] at hm_az; linarith [hvmem.2]
      have hv1 : 0 < azim (elV ul 0) (elV ul 1) (f m) v := by
        have h := AZIM_BASE_SHIFT_LE _ _ (f 0) (f m) (f m) v (hcol 0) (hcol m) (hcol m) hncv le_rfl
          hm_az.le
        rw [azim_self] at h; linarith
      have hvSle : azim (elV ul 0) (elV ul 1) (f 0) v ≤ azim (elV ul 0) (elV ul 1) (f 0) (f (m + 1))
        :=
        not_lt.mp fun hcon => absurd (hm_ub (m + 1) hSUCm hcon) (by omega)
      have h5w : azim (elV ul 0) (elV ul 1) w0 (f 0) ≤ azim (elV ul 0) (elV ul 1) w0 (f m) := by
        rcases Nat.eq_zero_or_pos m with hm0 | hm0
        · rw [hm0]
        · exact (hr.2.2 0 m (by omega) hm_lt hm0).le
      have hshift2 := AZIM_BASE_SHIFT_LE _ _ w0 (f 0) (f m) (f (m + 1)) hnc (hcol 0) (hcol m) (hcol
        (m + 1))
        h5w (hr.2.2 0 (m + 1) (by omega) hSUCm (by omega)).le
      have h6' : azim (elV ul 0) (elV ul 1) (f 0) (f m) ≤ azim (elV ul 0) (elV ul 1) (f 0) (f (m +
        1)) := by
        linarith [hr.2.2 m (m + 1) hm_lt hSUCm (by omega)]
      have hne : azim (elV ul 0) (elV ul 1) (f 0) (f (m + 1)) ≠ azim (elV ul 0) (elV ul 1) (f 0) v
        := fun heq => by
        have h1 := ((azim_eq_azim_iff (hcol 0) (hcol (m + 1)) hncv).trans
          (azim_eq_zero_iff_alt (hcol (m + 1)) hncv).symm).1 heq
        have h2 : azim (elV ul 0) (elV ul 1) v (f (m + 1)) = 0 := by
          rw [azim_compl (hcol (m + 1)) hncv]
          simp [h1]
        exact hvavoid (f (m + 1)) (hfleaf (m + 1))
          (p25w5_affGt_le_affGe _ _ ((azim_eq_zero_iff hncv (hcol (m + 1))).1 h2))
      have hshiftO := AZIM_BASE_SHIFT_LE _ _ (f 0) (f m) v (f (m + 1))
        (hcol 0) (hcol m) hncv (hcol (m + 1)) hm_az.le h6'
      exact ⟨m, hm_lt, hncv, hv1, by linarith [lt_of_le_of_ne hvSle hne.symm]⟩
  obtain ⟨i, hi, hvw⟩ := key
  exact ⟨i, hi, BDXKHTW hs hp (hleaf i) (hleaf (i + 1)) hm he
    (LEAF_RANK_AZIM_NZ V ul w0 n f i hs hp hr hn hnc) ⟨v, hvX, hvw⟩⟩

theorem LEAF_RANK_REUHADY (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hn : 1 < n) (hp : Packing V) (hs : saturated V) (hsize : HasSizeP25 (sLeaf V ul) n)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hr : leafRank V ul w0 n f) :
    azimMcell V f (elV ul 0) (elV ul 1) i = azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by
  let _ := hsize
  have hleaf : ∀ j, leaf V [elV ul 0, elV ul 1, f j] := fun j =>
    (show f j ∈ sLeaf V ul from hr.1 ▸ ⟨j, Set.mem_univ _, rfl⟩).1
  have hvne : f i ≠ f (i + 1) := fun h => by
    have := LEAF_RANK_AZIM_NZ V ul w0 n f i hs hp hr hn hnc; rw [h] at this; exact this (azim_self _
      _ _)
  exact REUHADY V (elV ul 0) (elV ul 1) (f i) (f (i + 1)) hs hp (hleaf i) (hleaf (i + 1)) hvne

theorem LEAF_RANK_GG_SUM (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (sLeaf V ul) n) (h0 : elV ul 0 ∈ V) (h1 : elV ul 1 ∈ V)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hr : leafRank V ul w0 n f) :
    ∑ i ∈ Finset.Icc 0 (n - 1), ggMcell V f (elV ul 0) (elV ul 1) i =
      setSum {X | X ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V X} fun X =>
        gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {elV ul 0, elV ul 1} X := by
  classical
  let _ := h0; let _ := h1
  set F : Set V3 → ℝ := fun X =>
    gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {elV ul 0, elV ul 1} X
  set S : ℕ → Set (Set V3) := fun i =>
    {X | X ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V X ∧
      X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))}
  have hSfin : ({X : Set V3 | X ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V X}).Finite :=
    FINITE_EDGE_X2 V {elV ul 0, elV ul 1} (elV ul 0) (elV ul 1) hp hs rfl
  have hnotnull : ∀ Y : Set V3, {elV ul 0, elV ul 1} ∈ edgeX V Y → ¬ nullSet Y :=
    fun Y ⟨_, _, _, ha, _, _⟩ hnull => by simp [VX, hnull] at ha
  have hdisj : ∀ i j, i < n → j < n → i ≠ j → S i ∩ S j = ∅ := fun i j hi hj hij =>
    Set.eq_empty_iff_forall_notMem.mpr fun X ⟨⟨hXm, hXe, hXW⟩, ⟨_, _, hXW'⟩⟩ =>
      hij (MCELL_WEDGE_UNIQUE V ul w0 n f X hp hs hsize hnc hr hXm (hnotnull X hXe) hXe i j hi hj
        hXW hXW')
  have hsum_union : ∀ A B : Set (Set V3), A.Finite → B.Finite → A ∩ B = ∅ →
      setSum (A ∪ B) F = setSum A F + setSum B F := fun A B hA hB hAB => by
    have hU := hA.union hB
    simp only [setSum, hU, hA, hB, ↓reduceDIte, Set.Finite.toFinset_union hA hB hU]
    exact Finset.sum_union (Finset.disjoint_iff_inter_eq_empty.mpr <|
      Finset.eq_empty_iff_forall_notMem.mpr
      fun x hx => by
        rw [Finset.mem_inter] at hx
        have hmem : x ∈ A ∩ B := ⟨hA.mem_toFinset.mp hx.1, hB.mem_toFinset.mp hx.2⟩
        rw [hAB] at hmem; exact hmem)
  have key : ∀ t : Finset ℕ, (∀ i ∈ t, i < n) → ∑ i ∈ t, setSum (S i) F = setSum (⋃ i ∈ (t : Set ℕ),
    S i) F := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _; simp [setSum]
    | insert a t ha ih =>
      intro ht
      rw [Finset.sum_insert ha, ih fun i hi => ht i (Finset.mem_insert_of_mem hi),
        Finset.coe_insert, Set.biUnion_insert]
      have hAf : (S a).Finite := hSfin.subset fun _ hX => ⟨hX.1, hX.2.1⟩
      have hBfin : (⋃ i ∈ (t : Set ℕ), S i).Finite := hSfin.subset fun _ hX => by
        simp only [Set.mem_iUnion] at hX; obtain ⟨_, _, hXi⟩ := hX; exact ⟨hXi.1, hXi.2.1⟩
      have hAB : S a ∩ (⋃ i ∈ (t : Set ℕ), S i) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun X
        ⟨hXa, hXU⟩ => by
        simp only [Set.mem_iUnion] at hXU; obtain ⟨i, hit, hXi⟩ := hXU
        exact (Set.eq_empty_iff_forall_notMem.mp <|
          hdisj a i (ht a (Finset.mem_insert_self a t)) (ht i (Finset.mem_insert_of_mem hit)) (fun h
            => ha (h ▸ hit))) X ⟨hXa, hXi⟩
      exact (hsum_union _ _ hAf hBfin hAB).symm
  have hcover : (⋃ i ∈ ((Finset.Icc 0 (n - 1) : Finset ℕ) : Set ℕ), S i) =
      {X : Set V3 | X ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V X} := by
    ext X; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_Icc]
    refine ⟨fun ⟨_, _, hX⟩ => ⟨hX.1, hX.2.1⟩, fun hX => ?_⟩
    obtain ⟨i, hi, hWi⟩ := MCELL_IN_WEDGE V ul w0 n f X hn hp hs hsize hnc hr hX.1 (hnotnull X hX.2)
      hX.2
    exact ⟨i, ⟨Nat.zero_le _, by omega⟩, hX.1, hX.2, hWi⟩
  change ∑ i ∈ Finset.Icc 0 (n - 1), setSum (S i) F = _
  rw [key _ (fun i hi => by rw [Finset.mem_Icc] at hi; omega), hcover]

private theorem p25_dihV_ne_zero_of_not_coplanar (v0 v1 w1 w2 : V3)
    (hnc : ¬ Coplanar ({v0, v1, w1, w2} : Set V3)) : dihV v0 v1 w1 w2 ≠ 0 := by
  have copPlane : ∀ x y : V3, Collinear3 v0 v1 x → Coplanar ({v0, v1, x, y} : Set V3) := fun x y hx
    => by
    have hv : v1 ≠ v0 := fun he => hnc (by
      rw [show ({v0, v1, w1, w2} : Set V3) = {v0, w1, w2} by rw [he]; ext; simp]
      exact coplanar_triple v0 w1 w2)
    obtain ⟨c, hc⟩ := (collinear3_iff_smul hv).mp hx
    refine ⟨v0, v1, y, ?_⟩
    rintro p (rfl | rfl | rfl | rfl)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · have hmem := smul_vsub_vadd_mem_affineSpan_pair (k := ℝ) (p₁ := v0) (p₂ := v1) (r := c)
      rw [show (c • (v1 -ᵥ v0) +ᵥ v0 : V3) = p by rw [vadd_eq_add, vsub_eq_sub, ← hc]; abel] at hmem
      apply affineSpan_mono ℝ ?_ hmem
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
      tauto
    · exact mem_affineSpan ℝ (by simp)
  have h1 : ¬ Collinear3 v0 v1 w1 := fun hc => hnc (copPlane w1 w2 hc)
  have h2 : ¬ Collinear3 v0 v1 w2 := fun hc =>
    hnc (by rw [show ({v0, v1, w1, w2} : Set V3) = {v0, v1, w2, w1} by ext; simp; tauto]; exact
      copPlane w2 w1 hc)
  intro hdih
  rcases lt_or_ge (azim v0 v1 w1 w2) Real.pi with hlt | hge
  · have hw1gt := (azim_eq_zero_iff h1 h2).mp (by rw [azim_dihv_same h1 h2 hlt]; exact hdih)
    obtain ⟨c, -, h, hcomb⟩ := (affGt_pair_iff (ne₁₂_of_not_collinear h1)
      (ne₁₃_of_not_collinear h2).symm (ne₂₃_of_not_collinear h2).symm).mp hw1gt
    refine hnc ⟨v0, v1, w2, ?_⟩
    rintro p (rfl | rfl | rfl | rfl)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · have hvv : (p - w2 : V3) ∈ vectorSpan ℝ ({v0, v1, w2} : Set V3) := by
        rw [show (p - w2 : V3) = (1 - c - h) • (v0 - w2) + h • (v1 - w2) by
          rw [show (p : V3) = v0 + (p - v0) by abel, hcomb]; module]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp) (by
          simp)))
          (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp) (by simp)))
      simpa [vadd_eq_add] using vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan
        (mem_affineSpan ℝ (by simp : w2 ∈ ({v0, v1, w2} : Set V3))) hvv
    · exact mem_affineSpan ℝ (by simp)
  · linarith [azim_dihv_compl h1 h2 hge, azim_lt_two_pi v0 v1 w1 w2]

theorem MCELL2_DIHX_POS (V : Set V3) (X : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell2 V ul)
    (he : {elV ul 0, elV ul 1} ∈ edgeX V X) :
    0 < dihX V X (elV ul 0, elV ul 1) := by
  subst hX
  have hn : ¬ nullSet (mcell2 V ul) := fun hnull => by
    have hempt := BumpP4.RIJRIED V ul 2 (BumpP4.MCELL2 V ul ▸ hnull)
    rw [BumpP4.MCELL2, hempt] at he; exact Set.notMem_empty _ he
  rw [MCELL2_DIHX V _ ul hs hp hb rfl hn]
  exact lt_of_le_of_ne (Real.arccos_nonneg _)
    (p25_dihV_ne_zero_of_not_coplanar _ _ _ _ (NOT_COPLANAR_EXTREME_MCELL2 V ul hp hs hb hn)).symm

private theorem p25_null_conv3 (a b c : V3) :
    nullSet (convexHull ℝ ({a, b, c} : Set V3)) :=
  measure_mono_null (convexHull_subset_affineSpan (s := ({a, b, c} : Set V3)))
    (Measure.addHaar_affineSubspace volume _ (p25_affineSpan_three_ne_top a b c))

private theorem p25_set4_dedup {α : Type*} {a b c d : α}
    (h : Set.ncard ({a, b, c, d} : Set α) ≠ 4) :
    ({a, b, c, d} : Set α) ⊆ ({a, c, d} : Set α) ∨ ({a, b, c, d} : Set α) ⊆ ({a, b, d} : Set α) ∨
      ({a, b, c, d} : Set α) ⊆ ({a, b, c} : Set α) ∨ ({a, b, c, d} : Set α) ⊆ ({b, c, d} : Set α) :=
        by
  have hdup : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
    by_contra hall; push Not at hall
    apply h
    rw [Set.ncard_insert_of_notMem (by simp [hall.1, hall.2.1, hall.2.2.1]),
      Set.ncard_insert_of_notMem (by simp [hall.2.2.2.1, hall.2.2.2.2.1]),
      Set.ncard_insert_of_notMem (by simp [hall.2.2.2.2.2]), Set.ncard_singleton]
  rcases hdup with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl fun _ hq => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢; tauto
  · exact Or.inr <| Or.inl fun _ hq => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
      tauto
  · exact Or.inr <| Or.inr <| Or.inl fun _ hq => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
      tauto
  · exact Or.inr <| Or.inl fun _ hq => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
      tauto
  · exact Or.inr <| Or.inr <| Or.inl fun _ hq => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
      tauto
  · exact Or.inr <| Or.inr <| Or.inl fun _ hq => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
      tauto

theorem MCELL3_CONVEX_HULL (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (hn : ¬ nullSet (mcell3 V ul)) :
    mcell3 V ul = convexHull ℝ ({elV ul 0, elV ul 1, elV ul 2, mxi V ul} : Set V3) := by
  let _ := hp; let _ := hs
  by_cases hlt : hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul
  · rw [mcell3, ite_eq_left_iff.mpr fun h => absurd hlt h, BARV3_TRUNC2 hb]
    congr 1; ext q; simp [elV]; tauto
  · exfalso; apply hn; simp [mcell3, hlt, nullSet]

theorem MCELL3_DIHX_POS (V : Set V3) (X : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell3 V ul)
    (he : {elV ul 0, elV ul 1} ∈ edgeX V X) :
    0 < dihX V X (elV ul 0, elV ul 1) := by
  subst hX
  have hn : ¬ nullSet (mcell3 V ul) := fun hnull => by
    have hempt := BumpP4.RIJRIED V ul 3 (BumpP4.MCELL3 V ul ▸ hnull)
    rw [BumpP4.MCELL3, hempt] at he; exact Set.notMem_empty _ he
  obtain ⟨vl, hbv, hu0, hu1, hXv⟩ := MCELL3_EDGE_FIRST hs hp hb he
  have hini' : initialSublist [elV ul 0, elV ul 1] vl := by
    have e0 : elV ul 0 = elV vl 0 := hu0; have e1 : elV ul 1 = elV vl 1 := hu1
    rw [show [elV ul 0, elV ul 1] = [elV vl 0, elV vl 1] by rw [e0, e1]]
    exact INITIAL_SUBLIST_2 vl (by simpa using hbv.1)
  have hXeq : mcell3 V ul = mcell 3 V vl := by rw [hXv, BumpP4.MCELL3]
  have hq1 : (cellParamsD V (mcell3 V ul) [elV ul 0, elV ul 1]).1 = 3 :=
    MCELL_CELL_PARAMETERS_D_EXIST V vl [elV ul 0, elV ul 1] 3 (mcell3 V ul) (by norm_num) hp hs hXeq
      hbv hini' hn
  have heps := Classical.epsilon_spec (p := fun p : ℕ × List V3 =>
    p.1 ≤ 4 ∧ barV V 3 p.2 ∧ mcell3 V ul = mcell p.1 V p.2 ∧ initialSublist [elV ul 0, elV ul 1]
      p.2)
    ⟨(3, vl), by norm_num, hbv, hXeq, hini'⟩
  have hb1 : barV V 3 (cellParamsD V (mcell3 V ul) [elV ul 0, elV ul 1]).2 := heps.2.1
  have hXw : mcell3 V ul = mcell (cellParamsD V (mcell3 V ul) [elV ul 0, elV ul 1]).1
      V (cellParamsD V (mcell3 V ul) [elV ul 0, elV ul 1]).2 := heps.2.2.1
  have hnq2 : ¬ nullSet (mcell3 V (cellParamsD V (mcell3 V ul) [elV ul 0, elV ul 1]).2) := by
    rw [BumpP4.MCELL3, ← hq1, ← hXw]; exact hn
  simp only [dihX, hn, ↓reduceIte, hq1, dihu3]
  refine lt_of_le_of_ne (Real.arccos_nonneg _) (p25_dihV_ne_zero_of_not_coplanar _ _ _ _ fun ⟨a, b,
    c, hsub⟩ => ?_).symm
  refine hnq2 ?_
  rw [MCELL3_CONVEX_HULL V _ hp hs hb1 hnq2]
  exact measure_mono_null (convexHull_min hsub (AffineSubspace.convex _))
    (Measure.addHaar_affineSubspace volume _ (p25_affineSpan_three_ne_top a b c))

theorem MCELL3_DOMAIN (V : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hn : ¬ nullSet (mcell3 V ul)) :
    ¬ Collinear3 (elV ul 0) (elV ul 1) (elV ul 2) ∧
      2 ≤ dist (elV ul 1) (elV ul 2) ∧ 2 ≤ dist (elV ul 0) (elV ul 2) ∧ 2 ≤ dist (elV ul 0) (elV ul
        1) ∧
      dist (elV ul 1) (elV ul 2) < 2 * Real.sqrt 2 ∧ dist (elV ul 0) (elV ul 2) < 2 * Real.sqrt 2 ∧
      dist (elV ul 0) (elV ul 1) < 2 * Real.sqrt 2 ∧
      etaAtEdgeLengths (dist (elV ul 0) (elV ul 1)) (dist (elV ul 0) (elV ul 2))
        (dist (elV ul 1) (elV ul 2)) <
        Real.sqrt 2 := by
  have hmc : hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul := by
    by_contra h; exact hn (by simp [mcell3, h, nullSet])
  set a := elV ul 0; set b := elV ul 1; set c := elV ul 2
  have hl3 : leaf V [a, b, c] := by
    have htr : truncateSimplex 2 ul = [a, b, c] := by rw [BARV3_TRUNC2 hb]; rfl
    exact htr ▸ ⟨TRUNCATE_SIMPLEX_BARV V 2 3 ul hb (by omega), hmc.1⟩
  have hnc : ¬ Collinear3 a b c := fun hcol => GBEWYFX hp hs hl3 (by simpa using hcol)
  have hab := ne₁₂_of_not_collinear hnc; have hac := ne₁₃_of_not_collinear hnc; have hbc :=
    ne₂₃_of_not_collinear hnc
  have haff := p25_not_affdep3 hab hac hbc hnc
  have hset : ([a, b, c].toFinset : Set V3) = ({a, b, c} : Set V3) := by ext; simp
  have hrad : radV ({a, b, c} : Set V3) < Real.sqrt 2 := by simpa [hl, hset] using hl3.2
  have hdist_lt : ∀ p q : V3, p ∈ ({a, b, c} : Set V3) → q ∈ ({a, b, c} : Set V3) → dist p q < 2 *
    Real.sqrt 2 :=
    fun p q hp' hq' => by
      have dp := OAPVION2_concl ({a, b, c} : Set V3) haff p hp'
      have dq := OAPVION2_concl ({a, b, c} : Set V3) haff q hq'
      have htri := dist_triangle p (circumcenter ({a, b, c} : Set V3)) q
      rw [dist_comm p (circumcenter _), ← dp, ← dq] at htri; linarith
  have hmemV : ∀ p ∈ ({a, b, c} : Set V3), p ∈ V := fun _ hp' => BARV_SUBSET V 2 [a, b, c] hl3.1
    (hset.symm ▸ hp')
  exact ⟨hnc, hp.dist_ge_two (hmemV b (by simp)) (hmemV c (by simp)) hbc,
    hp.dist_ge_two (hmemV a (by simp)) (hmemV c (by simp)) hac,
    hp.dist_ge_two (hmemV a (by simp)) (hmemV b (by simp)) hab,
    hdist_lt b c (by simp) (by simp), hdist_lt a c (by simp) (by simp), hdist_lt a b (by simp) (by
      simp),
    by rwa [← RADV_ETAY a b c hnc]⟩

/-- HOL `TSKAJXY_3`: nonnegativity `gammaX V X lmfun ≥ 0` on non-null 3-cells `mcell3 V ul`. -/
theorem TSKAJXY_3 (V : Set V3) (X : Set V3) (ul : List V3)
    (hnl : packNonlinearNonOx3q1h) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hX : X = mcell3 V ul) (hn : ¬ nullSet X) :
    gammaX V X lmfun ≥ 0 := by
  let _ := hn
  exact TSKAJXY034W2.p21h_cell3_branch (V := V) (X := X) hs hp
    (cell3_from_ineq_thm hnl.1) hb (i := 3) rfl (by rw [hX, BumpP4.MCELL3])

theorem MCELL4_LEAF2 (V : Set V3) (ul : List V3) (hp : Packing V) (hs : saturated V)
    (hb : barV V 3 ul) (hn : ¬ nullSet (mcell4 V ul)) :
    leaf V [elV ul 0, elV ul 1, elV ul 2] := by
  let _ := hs
  have hlt : hl ul < Real.sqrt 2 := by by_contra h; exact hn (by simp [mcell4, h, nullSet])
  have hbar := TRUNCATE_SIMPLEX_BARV V 2 3 ul hb (by omega)
  have hdec := HL_DECREASE V ul 3 2 hp hb (by omega)
  rw [BARV3_TRUNC2 hb] at hbar hdec
  exact ⟨hbar, lt_of_le_of_lt hdec hlt⟩

theorem MCELL4_CONVEX_HULL (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (hn : ¬ nullSet (mcell4 V ul)) :
    mcell4 V ul = convexHull ℝ ({elV ul 0, elV ul 1, elV ul 2, elV ul 3} : Set V3) := by
  let _ := hs
  have hlt : hl ul < Real.sqrt 2 := by by_contra h; exact hn (by simp [mcell4, h, nullSet])
  simp only [mcell4, hlt, ↓reduceIte, BARV3_SET_OF_LIST4 V ul hp hb]

theorem MCELL4_CARD4 (V : Set V3) (ul : List V3) (hp : Packing V) (hs : saturated V)
    (hb : barV V 3 ul) (hn : ¬ nullSet (mcell4 V ul)) :
    Set.ncard ({elV ul 0, elV ul 1, elV ul 2, elV ul 3} : Set V3) = 4 := by
  by_contra hcon
  refine hn ?_; rw [MCELL4_CONVEX_HULL V ul hp hs hb hn]
  rcases p25_set4_dedup hcon with hsub | hsub | hsub | hsub <;>
    exact measure_mono_null (convexHull_mono hsub) (p25_null_conv3 _ _ _)

theorem MCELL4_LEAF3 (V : Set V3) (ul : List V3) (hp : Packing V) (hs : saturated V)
    (hb : barV V 3 ul) (hn : ¬ nullSet (mcell4 V ul)) :
    leaf V [elV ul 0, elV ul 1, elV ul 3] := by
  have hlt : hl ul < Real.sqrt 2 := by by_contra h; exact hn (by simp [mcell4, h, nullSet])
  have hwl : leftActionList (Equiv.swap (2 : ℕ) 3) ul = [elV ul 0, elV ul 1, elV ul 3, elV ul 2] :=
    by
    simp [leftActionList, hb.1, show List.range 4 = [0, 1, 2, 3] by decide, Equiv.swap_apply_def,
      elV]
  have hperm : permutes (Equiv.swap (2 : ℕ) 3) (Set.Icc 0 3) := fun x => by
    simp only [Set.mem_Icc, Equiv.swap_apply_def]; split_ifs <;> omega
  have hfix : ∀ j, 4 ≤ j → Equiv.swap (2 : ℕ) 3 j = j := fun j hj => by
    simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  have hbP := YIFVQDV_1 V ul 3 (Equiv.swap (2 : ℕ) 3) hp hb hlt hperm
  have hmc : mcell4 V (leftActionList (Equiv.swap (2 : ℕ) 3) ul) = mcell4 V ul :=
    RVFXZBU_p14 (i := 4) (by simp) hs hp hb hperm hfix
  simpa [hwl, elV] using MCELL4_LEAF2 V _ hp hs hbP (hmc.symm ▸ hn)

theorem p25m_card4_ne {a b c d : V3} (h : Set.ncard ({a, b, c, d} : Set V3) = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have ne12 : ∀ p q r s : V3, ({p, q, r, s} : Set V3) = {a, b, c, d} → p ≠ q := fun p q r s heq he
    => by
    rw [← heq, he] at h
    have hsub : ({q, q, r, s} : Set V3) ⊆ {q, r, s} := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h3 : ({q, r, s} : Set V3).ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans <| Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by
        simp)) 1
    omega
  refine ⟨ne12 a b c d rfl, ne12 a c b d ?_, ne12 a d b c ?_, ne12 b c a d ?_, ne12 b d a c ?_, ne12
    c d a b ?_⟩
  all_goals ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

theorem MCELL4_LEAF_S_LEAF (V : Set V3) (ul : List V3) (u : V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (hn : ¬ nullSet (mcell4 V ul))
    (hl' : leaf V [elV ul 0, elV ul 1, u]) (hu : u ∈ ({elV ul 2, elV ul 3} : Set V3)) :
    u ∈ sLeaf V [elV ul 0, elV ul 1] := by
  have hne' : mcell4 V ul ≠ ∅ := fun h0 => hn (h0 ▸ measure_empty)
  have htr : ((truncateSimplex 3 ul).toFinset : Set V3) = ({elV ul 0, elV ul 1, elV ul 2, elV ul 3}
    : Set V3) := by
    have hul4 : ul = [elV ul 0, elV ul 1, elV ul 2, elV ul 3] := by
      have h4 := hb.1
      rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp_all [elV]
    conv_lhs => rw [hul4]
    rw [TRUNCATE_SIMPLEX_EXPLICIT_3]; ext; simp
  have hVX4 : VX V (mcell4 V ul) = ({elV ul 0, elV ul 1, elV ul 2, elV ul 3} : Set V3) := by
    rw [HDTFNFZ (X := mcell4 V ul) (v := elV ul 0) (k := 4) hs hp hb rfl hn, BumpP4.MCELL4,
      LEPJBDJ V ul 4 hs hp hb (by omega) (by omega) hne', htr]
  have hdd := p25m_card4_ne (MCELL4_CARD4 V ul hp hs hb hn)
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH (V := V) (ul := [elV ul 0, elV ul 1, u]) hp hs hl'
  have hedge : ({(ccUh V [elV ul 0, elV ul 1, u]).getD 0 0,
      (ccUh V [elV ul 0, elV ul 1, u]).getD 1 0} : Set V3) ∈ edgeX V (mcell4 V ul) := by
    rw [e0, e1]; exact ⟨elV ul 0, elV ul 1, rfl, by rw [hVX4]; simp, by rw [hVX4]; simp, hdd.1⟩
  have hX : mcell4 V ul ∈ mcellSet V := ⟨4, ul, BumpP4.MCELL4 V ul, hb⟩
  have hA : mcell4 V ul ∩ ccA0 [elV ul 0, elV ul 1, u] ≠ ∅ :=
    Set.Nonempty.ne_empty ⟨u,
      (by rw [MCELL4_CONVEX_HULL V ul hp hs hb hn]; exact subset_convexHull ℝ _ (by rcases hu with
        rfl | rfl <;> simp)),
      (by
        unfold ccA0
        have hU := U2_IN_AFF_GT (V := V) (ul := [elV ul 0, elV ul 1, u]) hp hs hl'
        rwa [e0, e1, e2] at hU)⟩
  have ke4_of_eq : ∀ wl : List V3, leaf V wl → mcell4 V ul = ccCell V wl → ccKe V wl = 4 := fun wl
    hlw hEq => by
    obtain ⟨hij, -⟩ := AJRIPQN V ul (ccUh V wl) 4 (ccKe V wl) hs hp hb
      ((Classical.choose_spec (cc_uh_exists V wl) hp hs hlw).1) (by simp)
      (by rcases CC_KE_34 V wl with h | h <;> simp [h])
      (by rw [← BumpP4.MCELL4, show mcell (ccKe V wl) V (ccUh V wl) = ccCell V wl from rfl, ← hEq,
        Set.inter_self]; exact hn)
    exact hij.symm
  by_cases hEq : mcell4 V ul = ccCell V [elV ul 0, elV ul 1, u]
  · exact ⟨hl', Or.inl (ke4_of_eq _ hl' hEq)⟩
  · have hEq0 :=
      CFFONNL (V := V) (ul := [elV ul 0, elV ul 1, u]) (X := mcell4 V ul) hp hs hl' hX hedge hA hEq
    rw [e1, e0, e2] at hEq0
    exact ⟨hl', Or.inr (ke4_of_eq _ (ZASUVOR hp hs hl').1 hEq0)⟩

theorem S_LEAF_CARD2 (V : Set V3) (ul : List V3) (hp : Packing V) (hs : saturated V)
    (hb : barV V 3 ul) (hn : ¬ nullSet (mcell4 V ul)) :
    2 ≤ Set.ncard (sLeaf V [elV ul 0, elV ul 1]) := by
  have h23 := (p25m_card4_ne (MCELL4_CARD4 V ul hp hs hb hn)).2.2.2.2.2
  have hsub : ({elV ul 2, elV ul 3} : Set V3) ⊆ sLeaf V [elV ul 0, elV ul 1] := by
    rintro x (rfl | rfl)
    · exact MCELL4_LEAF_S_LEAF V ul _ hp hs hb hn (MCELL4_LEAF2 V ul hp hs hb hn) (by simp)
    · exact MCELL4_LEAF_S_LEAF V ul _ hp hs hb hn (MCELL4_LEAF3 V ul hp hs hb hn) (by simp)
  rw [← Set.ncard_pair h23]
  exact Set.ncard_le_ncard hsub (S_LEAF_FINITE V [elV ul 0, elV ul 1] hp hs)

end Kepler.Text
end

/-! ### Section: `LeafOrder` -/
section
/-!
# Leaf Cyclic Ordering and 4-Cell Wedge Matching (`Kepler.Text.Packing.Ox3q1h.LeafOrder`)

Proves surjectivity and cardinality properties of the azimuth-ranked leaf sequence
(`LEAF_RANK_ONTO`, `LEAF_RANK_HAS_SIZE`), shows non-null 4-cells around the spine
span full consecutive leaf wedges with dihedral angle `< π` (`MCELL4_FULL_WEDGE`,
`MCELL4_DIHX_AZIM`), and identifies the unique cell-cluster cell in each wedge
(`CC_CELL_SUBSET_WEDGE`, `WEDGE_UNIQUE_CC_CELL`).
-/

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Pointwise

private theorem p25_el2_ne_el3 {V : Set V3} {ul : List V3} (hp : Packing V) (hs : saturated V)
    (hb : barV V 3 ul) (hnn : ¬ nullSet (mcell4 V ul)) : (elV ul 2 : V3) ≠ elV ul 3 := by
  intro he
  have hcard := MCELL4_CARD4 V ul hp hs hb hnn
  have hle : ({elV ul 0, elV ul 1, elV ul 2} : Set V3).ncard ≤ 3 :=
    (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le _ _).trans (by simp)) 1)
  rw [show ({elV ul 0, elV ul 1, elV ul 2, elV ul 3} : Set V3) = {elV ul 0, elV ul 1, elV ul 2} by
    ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, he]; tauto] at hcard
  omega

private theorem p25_elV_mem {ul : List V3} {j : ℕ} (hj : j < ul.length) :
    elV ul j ∈ (ul.toFinset : Set V3) := by
  rw [Finset.mem_coe, List.mem_toFinset]
  change ul.getD j 0 ∈ ul
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

theorem LEAF_RANK_ONTO (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (u : V3) (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hr : leafRank V [elV ul 0, elV ul 1] w0 n f) (hn : n ≠ 0)
    (hnn : ¬ nullSet (mcell4 V ul)) (hu : u ∈ ({elV ul 2, elV ul 3} : Set V3)) :
    ∃ i, i < n ∧ u = f i := by
  have hleaf : leaf V [elV ul 0, elV ul 1, u] := by
    rcases hu with rfl | rfl
    · exact MCELL4_LEAF2 V ul hp hs hb hnn
    · exact MCELL4_LEAF3 V ul hp hs hb hnn
  have hmem := MCELL4_LEAF_S_LEAF V ul u hp hs hb hnn hleaf hu
  rw [← hr.1] at hmem
  obtain ⟨j, -, rfl⟩ := hmem
  exact ⟨j % n, Nat.mod_lt j (by omega), (p25_f_mod (LEAF_RANK_PERIODIC _ _ _ _ _ hr) j).symm⟩

theorem S_LEAF_IN_WEDGE_GE (V : Set V3) (ul : List V3) (u w0 : V3) (n : ℕ)
    (f : ℕ → V3) (j i' : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leafRank V [elV ul 0, elV ul 1] w0 n f)
    (_hl' : leaf V [elV ul 0, elV ul 1, u])
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hu : u = f i') (hi' : i' < n)
    (hw : u ∈ wedgeGe (elV ul 0) (elV ul 1) (f j) (f (j + 1))) :
    u = f j ∨ u = f (j + 1) := by
  obtain ⟨k, hk, hjk, hjk1⟩ := PERIODIC_REDUCE_MOD (by omega) hr.2.1 j
  rw [hjk, hjk1] at hw ⊢
  have hcol : ∀ m, ¬ Collinear3 (elV ul 0) (elV ul 1) (f m) :=
    fun m => LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f m hp hs hr
  have hlt_az : ∀ p q, p < n → q < n → p < q →
      azim (elV ul 0) (elV ul 1) w0 (f p) < azim (elV ul 0) (elV ul 1) w0 (f q) := hr.2.2
  have key : ∀ p q, p < q → q < n →
      azim (elV ul 0) (elV ul 1) (f p) (f q) =
        azim (elV ul 0) (elV ul 1) w0 (f q) - azim (elV ul 0) (elV ul 1) w0 (f p) := fun p q hpq hqn
          => by
    have h := AZIM_BASE_SHIFT_LE (elV ul 0) (elV ul 1) w0 (f p) (f p) (f q)
      hnc (hcol p) (hcol p) (hcol q) le_rfl (hlt_az p q (by omega) hqn hpq).le
    rw [azim_self] at h; linarith
  have comp : ∀ p q, p < q → q < n →
      azim (elV ul 0) (elV ul 1) (f q) (f p) =
        2 * Real.pi - (azim (elV ul 0) (elV ul 1) w0 (f q) - azim (elV ul 0) (elV ul 1) w0 (f p)) :=
    fun p q hpq hqn => by
      have hpos : 0 < azim (elV ul 0) (elV ul 1) (f p) (f q) := by
        rw [key p q hpq hqn]; linarith [hlt_az p q (by omega) hqn hpq]
      have hc := azim_compl (hcol p) (hcol q)
      simp only [hpos.ne', ↓reduceIte] at hc
      rwa [key p q hpq hqn] at hc
  simp only [wedgeGe, Set.mem_ofPred_eq, hu] at hw
  rcases Nat.lt_or_ge k (n - 1) with hklt | hkge
  · have hk1 : k + 1 < n := by omega
    rcases Nat.lt_trichotomy i' k with hlt | rfl | hgt
    · exfalso
      have hw2 := hw.2
      rw [comp i' k hlt hk, key k (k + 1) (Nat.lt_succ_self k) hk1] at hw2
      linarith [hlt_az k (k + 1) hk hk1 (Nat.lt_succ_self k),
        azim_lt_two_pi (elV ul 0) (elV ul 1) w0 (f (k + 1)),
        azim_nonneg (elV ul 0) (elV ul 1) w0 (f i')]
    · exact Or.inl hu
    · by_cases heq1 : i' = k + 1
      · exact Or.inr (heq1 ▸ hu)
      · exfalso
        have hw2 := hw.2
        rw [key k i' (by omega) hi', key k (k + 1) (Nat.lt_succ_self k) hk1] at hw2
        linarith [hlt_az (k + 1) i' hk1 hi' (by omega)]
  · have hk_eq : k = n - 1 := by omega
    have hfn0 : f (k + 1) = f 0 := by rw [show k + 1 = n by omega]; simpa using hr.2.1 0
    by_cases hi0 : i' = 0
    · exact Or.inr (by rw [hu, hi0, hfn0])
    · by_cases hin1 : i' = n - 1
      · exact Or.inl (by rw [hu, hin1, hk_eq])
      · exfalso
        have hw2 := hw.2
        rw [hfn0, hk_eq, comp i' (n - 1) (by omega) (by omega),
          comp 0 (n - 1) (by omega) (by omega)] at hw2
        linarith [hlt_az 0 i' (by omega) hi' (by omega)]

theorem LEAF_IN_WEDGE_GE (V : Set V3) (ul : List V3) (u w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leafRank V [elV ul 0, elV ul 1] w0 n f)
    (hl' : leaf V [elV ul 0, elV ul 1, u]) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul)) (hu : u ∈ ({elV ul 2, elV ul 3} : Set V3))
    (hw : u ∈ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    u = f i ∨ u = f (i + 1) := by
  obtain ⟨i', hi', rfl⟩ := LEAF_RANK_ONTO V ul w0 n f u hp hs hb hr (by omega) hnn hu
  exact S_LEAF_IN_WEDGE_GE V ul (f i') w0 n f i i' hp hs hr hl' hnc hn rfl hi' hw

theorem MCELL4_FI_EL (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leafRank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    ({elV ul 2, elV ul 3} : Set V3) = {f i, f (i + 1)} := by
  have hcv := MCELL4_CONVEX_HULL V ul hp hs hb hnn
  have hne23 := p25_el2_ne_el3 hp hs hb hnn
  have hmem : ∀ x ∈ ({elV ul 2, elV ul 3} : Set V3), x = f i ∨ x = f (i + 1) := fun x hx => by
    have hxleaf : leaf V [elV ul 0, elV ul 1, x] := by
      rcases hx with rfl | rfl
      · exact MCELL4_LEAF2 V ul hp hs hb hnn
      · exact MCELL4_LEAF3 V ul hp hs hb hnn
    have hxin : x ∈ mcell4 V ul := hcv ▸ subset_convexHull ℝ _ (by rcases hx with rfl | rfl <;>
      simp)
    exact LEAF_IN_WEDGE_GE V ul x w0 n f i hp hs hr hxleaf hb hnc hn hnn hx (hw hxin)
  rcases hmem (elV ul 2) (by simp) with h2 | h2 <;> rcases hmem (elV ul 3) (by simp) with h3 | h3
  · exact absurd (h2.trans h3.symm) hne23
  · rw [h2, h3]
  · rw [h2, h3, Set.pair_comm]
  · exact absurd (h2.trans h3.symm) hne23

theorem MCELL4_FI (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leafRank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    mcell4 V ul = convexHull ℝ ({elV ul 0, elV ul 1, f i, f (i + 1)} : Set V3) := by
  have hsplit : ({elV ul 0, elV ul 1, elV ul 2, elV ul 3} : Set V3) =
      {elV ul 0, elV ul 1} ∪ {elV ul 2, elV ul 3} := by ext; simp; tauto
  have hjoin : ({elV ul 0, elV ul 1} ∪ {f i, f (i + 1)} : Set V3) =
      {elV ul 0, elV ul 1, f i, f (i + 1)} := by ext; simp; tauto
  rw [MCELL4_CONVEX_HULL V ul hp hs hb hnn, hsplit,
    MCELL4_FI_EL V ul w0 n f i hp hs hr hb hnc hn hnn hw, hjoin]

private theorem p25_list4_eq (ul : List V3) (h : ul.length = 4) :
    ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0, ul.getD 3 0] := by
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp_all

theorem MCELL4_BARV_FI (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leafRank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    barV V 3 [elV ul 0, elV ul 1, f i, f (i + 1)] ∧
      mcell4 V ul = mcell4 V [elV ul 0, elV ul 1, f i, f (i + 1)] := by
  have hfe := MCELL4_FI_EL V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have hlt : hl ul < Real.sqrt 2 := by
    by_contra hcon; exact hnn (by simp only [mcell4, hcon, ↓reduceIte]; exact measure_empty)
  rcases Set.pair_eq_pair_iff.mp hfe with ⟨e2, e3⟩ | ⟨e2, e3⟩
  · have hul : ul = [elV ul 0, elV ul 1, f i, f (i + 1)] := by
      rw [← e2, ← e3]; exact p25_list4_eq ul hb.1
    exact hul ▸ ⟨hb, rfl⟩
  · have hwl : leftActionList (Equiv.swap (2 : ℕ) 3) ul = [elV ul 0, elV ul 1, f i, f (i + 1)] := by
      rw [leftActionList, hb.1, show List.range 4 = [0, 1, 2, 3] from rfl]
      simp only [List.map_cons, List.map_nil, Equiv.symm_swap, Equiv.swap_apply_def]
      change [elV ul 0, elV ul 1, elV ul 3, elV ul 2] = _
      rw [e2, e3]
    have hperm : permutes (Equiv.swap (2 : ℕ) 3) (Set.Icc 0 3) := fun x => by
      simp only [Set.mem_Icc, Equiv.swap_apply_def]; split_ifs <;> omega
    have hfix : ∀ j, 4 ≤ j → Equiv.swap (2 : ℕ) 3 j = j := fun j hj => by
      simp only [Equiv.swap_apply_def]; split_ifs <;> omega
    rw [← hwl]
    exact ⟨YIFVQDV_1 V ul 3 (Equiv.swap 2 3) hp hb hlt hperm,
      (RVFXZBU_p14 (i := 4) (by simp) hs hp hb hperm hfix).symm⟩

private theorem p25h4_azim0_of_affGe {v0 v1 w z : V3} (hw : ¬ Collinear3 v0 v1 w)
    (hv0v1 : v0 ≠ v1) (hw0 : w ≠ v0) (hw1 : w ≠ v1) (t1 t2 t3 : ℝ) (ht3 : 0 ≤ t3)
    (hsum : t1 + t2 + t3 = 1) (hz : z = t1 • v0 + t2 • v1 + t3 • w) :
    azim v0 v1 w z = 0 := by
  by_cases hcolz : Collinear3 v0 v1 z
  · simp only [azim, Or.inr hcolz, ↓reduceIte]
  · have ht3pos : 0 < t3 := lt_of_le_of_ne ht3 fun ht3z => hcolz <|
      (collinear3_iff_smul hv0v1.symm).mpr ⟨t2, by
        rw [hz, ← ht3z, zero_smul, add_zero, show t1 = 1 - t2 by linarith]; module⟩
    exact (azim_eq_zero_iff_alt hw hcolz).mpr <| (affGt_pair_iff hv0v1 hw0 hw1).mpr
      ⟨t3, ht3pos, t2, by rw [hz, show t1 = 1 - t2 - t3 by linarith]; module⟩

private theorem p25h4_affGe22_coeffs {a b x y z : V3}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (hz : z ∈ affGe ({a, b} : Set V3) ({x, y} : Set V3)) :
    ∃ aa bb xx yy : ℝ, 0 ≤ xx ∧ 0 ≤ yy ∧ aa + bb + xx + yy = 1 ∧
      z = aa • a + bb • b + xx • x + yy • y := by
  obtain ⟨f, hfin, hval, hpos, hone⟩ := hz
  have hT : hfin.toFinset = {a, b, x, y} := by ext; simp; tauto
  rw [hT, Finset.sum_insert (by simp [hax, hay, hab]), Finset.sum_insert (by simp [hbx, hby]),
    Finset.sum_insert (by simp [hxy]), Finset.sum_singleton] at hval hone
  exact ⟨f a, f b, f x, f y, hpos x (by simp), hpos y (by simp), by linarith, by rw [hval]; abel⟩

private theorem p25h4_mem_affGt22 {a b x y z : V3}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (aa bb xx yy : ℝ) (hxx : 0 < xx) (hyy : 0 < yy) (hsum : aa + bb + xx + yy = 1)
    (hz : z = aa • a + bb • b + xx • x + yy • y) :
    z ∈ affGt ({a, b} : Set V3) ({x, y} : Set V3) := by
  have hfin : (({a, b} : Set V3) ∪ {x, y}).Finite := by simp
  have hT : hfin.toFinset = {a, b, x, y} := by ext; simp; tauto
  refine ⟨fun w => if w = x then xx else if w = y then yy else if w = b then bb else aa,
    hfin, ?_, ?_, ?_⟩
  · rw [hT, hz, Finset.sum_insert (by simp [hax, hay, hab]), Finset.sum_insert (by simp [hbx, hby]),
      Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
    simp only [hax, hay, hab, hbx, hby, hxy.symm, ↓reduceIte]; abel
  · rintro _ (rfl | rfl) <;> simp [hxy.symm, hxx, hyy]
  · rw [hT, Finset.sum_insert (by simp [hax, hay, hab]), Finset.sum_insert (by simp [hbx, hby]),
      Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
    simp only [hax, hay, hab, hbx, hby, hxy.symm, ↓reduceIte]; linarith

private theorem p25h4_affGe22_subset_wedgeGe (u0 u1 w1 w2 : V3)
    (hw1 : ¬ Collinear3 u0 u1 w1) (hw2 : ¬ Collinear3 u0 u1 w2)
    (hpos : 0 < azim u0 u1 w1 w2) (hpi : azim u0 u1 w1 w2 < Real.pi) :
    affGe ({u0, u1} : Set V3) ({w1, w2} : Set V3) ⊆ wedgeGe u0 u1 w1 w2 := by
  have hu0u1 : u0 ≠ u1 := fun he => hw1 (collinear3_of_eq he.symm)
  have hw1v0 : w1 ≠ u0 := fun he => hw1 (collinear3_pair_left he)
  have hw1v1 : w1 ≠ u1 := fun he => hw1 (collinear3_pair_right he)
  have hw2v0 : w2 ≠ u0 := fun he => hw2 (collinear3_pair_left he)
  have hw2v1 : w2 ≠ u1 := fun he => hw2 (collinear3_pair_right he)
  have hw1w2 : w1 ≠ w2 := fun he => by subst he; rw [azim_self] at hpos; exact lt_irrefl 0 hpos
  intro z hz
  obtain ⟨aa, bb, xx, yy, hxx0, hyy0, hone, hzy⟩ :=
    p25h4_affGe22_coeffs hu0u1 hw1w2 hw1v0.symm hw2v0.symm hw1v1.symm hw2v1.symm hz
  rw [wedgeGe, Set.mem_ofPred_eq]
  by_cases hyyz : yy = 0
  · have hz0 := p25h4_azim0_of_affGe hw1 hu0u1 hw1v0 hw1v1 aa bb xx hxx0
      (by linarith) (by simpa [hyyz] using hzy)
    exact ⟨azim_nonneg _ _ _ _, hz0 ▸ azim_nonneg _ _ _ _⟩
  · have hyypos : 0 < yy := lt_of_le_of_ne hyy0 (Ne.symm hyyz)
    by_cases hxxz : xx = 0
    · have hzy2 : z - u0 = yy • (w2 - u0) + bb • (u1 - u0) := by
        rw [hzy, hxxz, show aa = 1 - bb - yy by linarith]; module
      have hzGt : z ∈ affGt ({u0, u1} : Set V3) {w2} :=
        (affGt_pair_iff hu0u1 hw2v0 hw2v1).mpr ⟨yy, hyypos, bb, hzy2⟩
      have hncz : ¬ Collinear3 u0 u1 z := fun hcol => by
        obtain ⟨t, ht⟩ := (collinear3_iff_smul hu0u1.symm).mp hcol
        have hstep : yy • (w2 - u0) = ((t - bb) • (u1 - u0) : V3) := by
          rw [hzy2] at ht; rw [sub_smul]; linear_combination (norm := module) ht
        exact hw2 ((collinear3_iff_smul hu0u1.symm).mpr ⟨(t - bb) / yy,
          smul_right_injective _ hyypos.ne' (by
            dsimp only; rw [smul_smul, mul_div_cancel₀ _ hyypos.ne']; exact hstep)⟩)
      exact ⟨azim_nonneg _ _ _ _, le_of_eq ((azim_eq_azim_iff_alt hw1 hncz hw2).mpr hzGt)⟩
    · exact WEDGE_SUBSET_WEDGE_GE u0 u1 w1 w2 (by
        change z ∈ Kepler.Geom.wedge u0 u1 w1 w2
        rw [wedge_eq_affGt hw1 hw2 hpos hpi]
        exact p25h4_mem_affGt22 hu0u1 hw1w2 hw1v0.symm hw2v0.symm hw1v1.symm hw2v1.symm
          aa bb xx yy (lt_of_le_of_ne hxx0 (Ne.symm hxxz)) hyypos hone hzy)

theorem p25h4_coplanar_hull_null {t : Set V3} (hcop : Coplanar t) :
    nullSet (convexHull ℝ t) := by
  obtain ⟨u, v, w, hsp⟩ := hcop
  exact measure_mono_null ((convexHull_subset_affineSpan (s := t)).trans
    (affineSpan_le_of_subset_coe hsp))
    (Measure.addHaar_affineSubspace volume _ (p25_affineSpan_three_ne_top u v w))

private theorem p25h4_wedge_ge_almost_disjoint (u0 u1 v1 v2 : V3)
    (h1 : ¬ Collinear3 u0 u1 v1) (h2 : ¬ Collinear3 u0 u1 v2) :
    wedgeGe u0 u1 v1 v2 ∩ wedgeGe u0 u1 v2 v1 ⊆
      affGe ({u0, u1} : Set V3) {v1} ∪ affGe ({u0, u1} : Set V3) {v2} := by
  have hu1u0 : u1 ≠ u0 := fun he => h1 (collinear3_of_eq he)
  rintro z ⟨ha1, ha2⟩
  simp only [wedgeGe, Set.mem_ofPred_eq] at ha1 ha2
  have hzero : ∀ v, ¬ Collinear3 u0 u1 v → azim u0 u1 v z = 0 →
      z ∈ affGe ({u0, u1} : Set V3) {v} := fun v hv h0 => by
    by_cases hcolz : Collinear3 u0 u1 z
    · exact p25w5_collinear3_line_affGe hcolz hv
    · exact p25w5_affGt_le_affGe _ _ ((azim_eq_zero_iff_alt hv hcolz).mp h0)
  by_cases hcolz : Collinear3 u0 u1 z
  · exact Or.inl (hzero v1 h1 (by simp only [azim, Or.inr hcolz, ↓reduceIte]))
  by_cases hθ0 : azim u0 u1 v1 v2 = 0
  · exact Or.inl (hzero v1 h1 (le_antisymm (ha1.2.trans hθ0.le) (azim_nonneg _ _ _ _)))
  by_cases hφ0 : azim u0 u1 v1 z = 0
  · exact Or.inl (hzero v1 h1 hφ0)
  by_cases hψ0 : azim u0 u1 v2 z = 0
  · exact Or.inr (hzero v2 h2 hψ0)
  have hcomplC : azim u0 u1 z v1 = 2 * Real.pi - azim u0 u1 v1 z := by
    simp only [azim_compl h1 hcolz, hφ0, ↓reduceIte]
  have hcomplD : azim u0 u1 z v2 = 2 * Real.pi - azim u0 u1 v2 z := by
    simp only [azim_compl h2 hcolz, hψ0, ↓reduceIte]
  have hcomplDC : azim u0 u1 v2 v1 = 2 * Real.pi - azim u0 u1 v1 v2 := by
    simp only [azim_compl h1 h2, hθ0, ↓reduceIte]
  by_cases hle : azim u0 u1 z v2 ≤ azim u0 u1 z v1
  · have hfan := sum4_azim_fan hu1u0 hcolz h2 h1 hle
    rw [hcomplC, hcomplD, hcomplDC] at hfan; exact absurd (by linarith) hφ0
  · have hfan := sum4_azim_fan hu1u0 hcolz h1 h2 (not_le.mp hle).le
    rw [hcomplD, hcomplC] at hfan; exact absurd (by linarith) hψ0

theorem MCELL4_AZIM_LT_PI (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leafRank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) < Real.pi := by
  have hfi := MCELL4_FI V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have hnc1 : ¬ Collinear3 (elV ul 0) (elV ul 1) (f i) :=
    LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f i hp hs hr
  have hnc2 : ¬ Collinear3 (elV ul 0) (elV ul 1) (f (i + 1)) :=
    LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f (i + 1) hp hs hr
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with heq | hpi
  · exact hnn (hfi ▸ p25h4_coplanar_hull_null (AZIM_EQ_0_PI_IMP_COPLANAR _ _ _ _ (Or.inr heq.symm)))
  · have hA0 : 0 < azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := lt_trans Real.pi_pos hpi
    have hsum := AZIM_POS_IMP_SUM_2PI_ALT _ _ _ _ hA0
    have hrevpos : 0 < azim (elV ul 0) (elV ul 1) (f (i + 1)) (f i) := by
      linarith [azim_lt_two_pi (elV ul 0) (elV ul 1) (f i) (f (i + 1))]
    have hrevpi : azim (elV ul 0) (elV ul 1) (f (i + 1)) (f i) < Real.pi := by linarith
    have hsub2 : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f (i + 1)) (f i) := by
      have h4' : convexHull ℝ ({elV ul 0, elV ul 1, f i, f (i + 1)} : Set V3) ⊆
          affGe ({elV ul 0, elV ul 1} : Set V3) {f (i + 1), f i} := by
        rw [Set.pair_comm (f (i + 1)) (f i)]
        exact CONVEX_HULL_4_SUBSET_AFF_GE_2_2 (elV ul 0) (elV ul 1) (f i) (f (i + 1))
      rw [hfi]
      exact h4'.trans (p25h4_affGe22_subset_wedgeGe _ _ _ _ hnc2 hnc1 hrevpos hrevpi)
    exact hnn (measure_mono_null (fun z hz => p25h4_wedge_ge_almost_disjoint _ _ _ _ hnc1 hnc2
      ⟨hw hz, hsub2 hz⟩) (measure_union_null (NULLSET_AFF_2_1 _ _ _) (NULLSET_AFF_2_1 _ _ _)))

theorem MCELL4_DIHX_AZIM (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leafRank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    dihX V (mcell4 V ul) (elV ul 0, elV ul 1) = azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by
  have hnc1 : ¬ Collinear3 (elV ul 0) (elV ul 1) (f i) :=
    LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f i hp hs hr
  have hnc2 : ¬ Collinear3 (elV ul 0) (elV ul 1) (f (i + 1)) :=
    LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f (i + 1) hp hs hr
  have hlt := MCELL4_AZIM_LT_PI V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have hbarFI := MCELL4_BARV_FI V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have hD1 := (DIHX_DIH_Y_lemma V (mcell4 V ul) [elV ul 0, elV ul 1, f i, f (i + 1)]
      (elV ul 0) (elV ul 1) (f i) (f (i + 1)) 4
      (dist (elV ul 0) (elV ul 1)) (dist (elV ul 0) (f i)) (dist (elV ul 0) (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist (elV ul 1) (f (i + 1))) (dist (elV ul 1) (f i))
      hs hp hbarFI.1 (by norm_num) (hbarFI.2.trans (BumpP4.MCELL4 V _)) hnn
      rfl rfl rfl rfl rfl rfl rfl).1
  rw [hD1, ← DIHV_EQ_DIH_Y_4PT_B _ _ _ _ hnc1 hnc2, ← azim_dihv_same hnc1 hnc2 hlt]

theorem LEAF_RANK_HAS_SIZE (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hn : n ≠ 0) (_hp : Packing V) (_hs : saturated V) (hr : leafRank V ul w0 n f)
    (_hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) :
    HasSizeP25 (sLeaf V ul) n := by
  have himg : f '' {i : ℕ | i < n} = sLeaf V ul :=
    (PERIODIC_IMAGE hn (LEAF_RANK_PERIODIC V ul w0 n f hr)).trans hr.1
  have hinj : Set.InjOn f {i : ℕ | i < n} := fun i hi j hj hij => by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (hr.2.2 i j hi hj hlt) (by rw [hij]; exact lt_irrefl _)
    · rfl
    · exact absurd (hr.2.2 j i hj hi hgt) (by rw [hij]; exact lt_irrefl _)
  refine ⟨himg ▸ (Set.finite_Iio n).image f, ?_⟩
  rw [← himg, hinj.ncard_image]
  exact Set.ncard_Iio_nat n

private theorem p25_sum_le_of_subset {α : Type*} {s t : Set α} (hs : s.Finite)
    (ht : t.Finite) (hsub : s ⊆ t) (f : α → ℝ)
    (hnn : ∀ a ∈ t, 0 ≤ f a) : setSum s f ≤ setSum t f := by
  simp only [setSum, hs, ht, ↓reduceDIte]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ht.mem_toFinset.mpr (hsub
    (hs.mem_toFinset.mp ha)))
    fun a ha _ => hnn a (ht.mem_toFinset.mp ha)

private theorem p25_setSum_pair {α : Type*} {a b : α} (hab : a ≠ b) (f : α → ℝ) :
    setSum {a, b} f = f a + f b := by
  classical
  have hfin : ({a, b} : Set α).Finite := by simp
  simp only [setSum, hfin, ↓reduceDIte, show hfin.toFinset = ({a, b} : Finset α) by ext; simp]
  rw [Finset.sum_pair hab]

theorem MCELL4_FULL_WEDGE (V : Set V3) (X : Set V3) (ul : List V3) (w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leafRank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul)) (hm : X ∈ mcellSet V)
    (hX : X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)))
    (he : {elV ul 0, elV ul 1} ∈ edgeX V X)
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    X = mcell4 V ul := by
  obtain ⟨k, ul', hXk, hbul'⟩ := hm
  by_contra hne
  rcases Nat.lt_or_ge k 2 with hkle | _
  · rw [hXk, BumpP4.EDGE_IMP_K2 V ul' k hs hp hbul' (by omega)] at he; exact he
  have hreu : setSum
      {Y | Y ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V Y ∧
        Y ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))}
      (fun Y => dihX V Y (elV ul 0, elV ul 1)) =
      azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) :=
    LEAF_RANK_REUHADY V [elV ul 0, elV ul 1] w0 n f i hn hp hs
      (LEAF_RANK_HAS_SIZE V _ w0 n f (by omega) hp hs hr hnc) hnc hr
  have hM4in : mcell4 V ul ∈ {Y | Y ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V Y ∧
      Y ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))} :=
    ⟨⟨4, ul, BumpP4.MCELL4 V ul, hb⟩,
      (BumpP4.MCELL4_EDGE V ul (elV ul 0) (elV ul 1) hp hs hnn hb).2
        ⟨ne₁₂_of_not_collinear hnc, by
          rintro _ (rfl | rfl)
          · exact p25_elV_mem (by have := hb.1; omega)
          · exact p25_elV_mem (by have := hb.1; omega)⟩, hw⟩
  have hAfin : ({Y | Y ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V Y ∧
      Y ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))} : Set (Set V3)).Finite :=
    (FINITE_EDGE_X2 V {elV ul 0, elV ul 1} (elV ul 0) (elV ul 1) hp hs rfl).subset fun _ hz =>
      ⟨hz.1, hz.2.1⟩
  have hle0 : dihX V X (elV ul 0, elV ul 1) ≤ 0 := by
    have hchain := p25_sum_le_of_subset (Set.toFinite {X, mcell4 V ul}) hAfin
      (by
        rintro _ (rfl | rfl)
        · exact ⟨⟨k, ul', hXk, hbul'⟩, he, hX⟩
        · exact hM4in)
      (fun Y => dihX V Y (elV ul 0, elV ul 1)) (fun z _ => (DIHX_RANGE V z _ _).1)
    have hangle := MCELL4_DIHX_AZIM V ul w0 n f i hp hs hr hb hnc hn hnn hw
    rw [p25_setSum_pair hne, hreu, hangle] at hchain
    linarith
  rcases Nat.lt_or_ge k 3 with hk3 | _
  · have hX2 : X = mcell2 V ul' := by
      rw [show k = 2 by omega] at hXk; exact hXk.trans (BumpP4.MCELL2 V ul').symm
    obtain ⟨vl, hbv, hu0, hu1, hxv⟩ := MCELL2_EDGE_FIRST hs hp hbul' (hX2 ▸ he)
    have e0 : elV vl 0 = elV ul 0 := hu0.symm; have e1 : elV vl 1 = elV ul 1 := hu1.symm
    have hpos : 0 < dihX V X (elV ul 0, elV ul 1) := by
      rw [hX2, hxv, ← e0, ← e1]
      exact MCELL2_DIHX_POS V (mcell2 V vl) vl hs hp hbv rfl (by rw [e0, e1, ← hxv, ← hX2]; exact
        he)
    linarith
  rcases Nat.lt_or_ge k 4 with hk4 | _
  · have hX3 : X = mcell3 V ul' := by
      rw [show k = 3 by omega] at hXk; exact hXk.trans (BumpP4.MCELL3 V ul').symm
    obtain ⟨vl, hbv, hu0, hu1, hxv⟩ := MCELL3_EDGE_FIRST hs hp hbul' (hX3 ▸ he)
    have e0 : elV vl 0 = elV ul 0 := hu0.symm; have e1 : elV vl 1 = elV ul 1 := hu1.symm
    have hpos : 0 < dihX V X (elV ul 0, elV ul 1) := by
      rw [hX3, hxv, ← e0, ← e1]
      exact MCELL3_DIHX_POS V (mcell3 V vl) vl hs hp hbv rfl (by rw [e0, e1, ← hxv, ← hX3]; exact
        he)
    linarith
  have hX4 : X = mcell4 V ul' := hXk.trans (by unfold mcell; split_ifs <;> first | omega | rfl)
  have he4 : {elV ul 0, elV ul 1} ∈ edgeX V (mcell4 V ul') := hX4 ▸ he
  have hnn4 : ¬ nullSet (mcell4 V ul') := fun hnull => by
    have hempt := BumpP4.RIJRIED V ul' 4 (BumpP4.MCELL4 V ul' ▸ hnull)
    rw [← BumpP4.MCELL4] at hempt; rw [hempt] at he4; exact he4
  obtain ⟨vl, hbv, hu0, hu1, hxv⟩ := MCELL4_EDGE_FIRST hs hp hbul' he4
  have e0 : elV vl 0 = elV ul 0 := hu0.symm; have e1 : elV vl 1 = elV ul 1 := hu1.symm
  have hfiul := MCELL4_FI V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have hfivl := MCELL4_FI V vl w0 n f i hp hs (by rw [e0, e1]; exact hr) hbv
    (by rw [e0, e1]; exact hnc) hn (hxv ▸ hnn4) (by rw [e0, e1, ← hxv, ← hX4]; exact hX)
  exact hne (hX4.trans (hxv.trans (by rw [hfivl, hfiul, e0, e1])))

private theorem p25r_list4_nodup {ul : List V3} (hlen : ul.length = 4)
    (hc : Set.ncard (ul.toFinset : Set V3) = 4) : ul.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  by_contra hne
  have hdist := CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT ul
    (by rw [Nat.card_coe_set_eq, hc, hlen]) i.val j.val i.isLt j.isLt (fun h => hne (Fin.ext h))
  exact hdist (by simp only [elV, List.getD_eq_getElem _ _ i.isLt,
                    List.getD_eq_getElem _ _ j.isLt]; exact
    hij)

private theorem p25r_getD_idxOf {l : List V3} {x : V3} (hx : x ∈ l) :
    l.getD (l.idxOf x) 0 = x := by
  have hlt := List.idxOf_lt_length_iff.mpr hx
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]

private theorem p25r_idxOf_getD {l : List V3} (hn : l.Nodup) {j : ℕ} (hj : j < l.length) :
    l.idxOf (l.getD j 0) = j := by
  have hlt := List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp (Finset.mem_coe.mp (p25_elV_mem
    hj)))
  exact (hn.getElem_inj_iff (hi := hlt) (hj := hj)).mp (by
    rw [List.getElem_idxOf hlt]; exact List.getD_eq_getElem _ _ hj)

private noncomputable def p25r_idxMap (ul vl : List V3) (j : ℕ) : ℕ :=
  if j < 4 then vl.idxOf (ul.getD j 0) else j

private theorem p25r_idxMap_comp {ul vl : List V3} (hul : ul.length = 4) (hvl : vl.length = 4)
    (hset : (ul.toFinset : Set V3) = (vl.toFinset : Set V3)) (hnu : ul.Nodup) (j : ℕ) :
    p25r_idxMap vl ul (p25r_idxMap ul vl j) = j := by
  by_cases hj : j < 4
  · have hmem : ul.getD j 0 ∈ vl := List.mem_toFinset.mp (Finset.mem_coe.mp (hset ▸ p25_elV_mem (hul
    ▸ hj)))
    have hlt : vl.idxOf (ul.getD j 0) < 4 := hvl ▸ List.idxOf_lt_length_iff.mpr hmem
    simp only [p25r_idxMap, hj, hlt, ↓reduceIte, p25r_getD_idxOf hmem]
    exact p25r_idxOf_getD hnu (hul ▸ hj)
  · simp only [p25r_idxMap, hj, ↓reduceIte]

theorem MCELL4_REPARAM (V : Set V3) (ul vl : List V3) (hp : Packing V)
    (hs : saturated V) (hc : Set.ncard (ul.toFinset : Set V3) = 4)
    (hs' : (ul.toFinset : Set V3) = (vl.toFinset : Set V3)) (hl : vl.length = 4)
    (hnn : ¬ nullSet (mcell4 V ul)) (hb : barV V 3 ul) :
    mcell4 V ul = mcell4 V vl ∧ barV V 3 vl := by
  have hnu := p25r_list4_nodup hb.1 hc
  have hnv := p25r_list4_nodup hl (hs' ▸ hc)
  have hgf := p25r_idxMap_comp hb.1 hl hs' hnu
  have hfg := p25r_idxMap_comp hl hb.1 hs'.symm hnv
  let p : Equiv.Perm ℕ := Equiv.ofBijective (p25r_idxMap ul vl)
    ⟨fun a b hab => by rw [← hgf a, hab, hgf b], fun b => ⟨p25r_idxMap vl ul b, hfg b⟩⟩
  have hperm : permutes p (Set.Icc 0 3) := fun x => by
    change x ∈ Set.Icc 0 3 ↔ p25r_idxMap ul vl x ∈ Set.Icc 0 3
    by_cases hx : x < 4
    · have hm : ul.getD x 0 ∈ vl := List.mem_toFinset.mp (Finset.mem_coe.mp (hs' ▸ p25_elV_mem (hb.1
      ▸ hx)))
      have hlt : vl.idxOf (ul.getD x 0) < 4 := hl ▸ List.idxOf_lt_length_iff.mpr hm
      simp only [p25r_idxMap, hx, ↓reduceIte, Set.mem_Icc]; omega
    · simp only [p25r_idxMap, hx, ↓reduceIte]
  have hfix : ∀ j, 4 ≤ j → p j = j := fun j hj => by
    change p25r_idxMap ul vl j = j; simp only [p25r_idxMap, show ¬(j < 4) by omega, ↓reduceIte]
  have hqget : ∀ i, i < 4 → ul.getD (p.symm i) 0 = vl.getD i 0 := fun i hi => by
    rw [(Equiv.symm_apply_eq p).mpr (hfg i).symm]
    simp only [p25r_idxMap, hi, ↓reduceIte]
    have hm : vl.getD i 0 ∈ ul := List.mem_toFinset.mp (Finset.mem_coe.mp (hs'.symm ▸ p25_elV_mem
      (hl ▸ hi)))
    exact p25r_getD_idxOf hm
  have hleft : leftActionList p ul = vl := by
    rw [leftActionList, hb.1, show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil]
    change [ul.getD (p.symm 0) 0, ul.getD (p.symm 1) 0, ul.getD (p.symm 2) 0, ul.getD (p.symm 3) 0]
      = vl
    rw [hqget 0 (by omega), hqget 1 (by omega), hqget 2 (by omega), hqget 3 (by omega)]
    exact (p25_list4_eq vl hl).symm
  have hlt : Kepler.Text.hl ul < Real.sqrt 2 := by
    by_contra hcon; exact hnn (by simp only [mcell4, hcon, ↓reduceIte]; exact measure_empty)
  have hmc : mcell4 V ul = mcell4 V vl := by
    have hhl : Kepler.Text.hl vl = Kepler.Text.hl ul := by unfold Kepler.Text.hl; rw [hs']
    simp only [mcell4, hlt, hhl, hs', ↓reduceIte]
  have hne4 : mcell 4 V ul ≠ ∅ := fun h0 =>
    hnn (by change nullSet (mcell 4 V ul); rw [h0]; exact measure_empty)
  exact ⟨hmc, QZKSYKG1 (k := 4) hs hp hb (by norm_num) hne4 hperm hfix hleft.symm⟩

theorem p25w3_setSum_congr {α : Type*} {s t : Set α} {g : α → ℝ} (h : s = t) :
    setSum s g = setSum t g := by rw [h]

theorem p25w3_dist_of_pair {a b c d : V3}
    (h : ({a, b} : Set V3) = {c, d}) : dist a b = dist c d := by
  rcases Set.pair_eq_pair_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact dist_comm _ _

theorem MCELL4_GG (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V)
    (hr : leafRank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (_hX : mcell4 V ul = mcell4 V ul) (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    ggMcell V f (elV ul 0) (elV ul 1) i =
      gammaX V (mcell4 V ul) lmfun * criticalWeight V (mcell4 V ul) +
        betaBumpV1 V {elV ul 0, elV ul 1} (mcell4 V ul) := by
  have he4 : ({elV ul 0, elV ul 1} : Set V3) ∈ edgeX V (mcell4 V ul) :=
    (BumpP4.MCELL4_EDGE V ul (elV ul 0) (elV ul 1) hp hs hnn hb).2
      ⟨ne₁₂_of_not_collinear hnc, by
        rintro _ (rfl | rfl)
        · exact p25_elV_mem (by have := hb.1; omega)
        · exact p25_elV_mem (by have := hb.1; omega)⟩
  have hset : ({Y | Y ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V Y ∧
      Y ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))} : Set (Set V3)) = {mcell4 V ul} := by
    ext Y; exact ⟨fun ⟨hm, he, hsub⟩ => MCELL4_FULL_WEDGE V Y ul w0 n f i hp hs hr hb hnc hn hnn hm
      hsub he hw,
      fun h => h ▸ ⟨⟨4, ul, BumpP4.MCELL4 V ul, hb⟩, he4, hw⟩⟩
  unfold ggMcell
  rw [hset]
  have hfin := Set.finite_singleton (mcell4 V ul)
  simp [setSum, hfin]

theorem LEAF_RANK_S_LEAF (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hr : leafRank V ul w0 n f) : f i ∈ sLeaf V ul :=
  hr.1 ▸ ⟨i, Set.mem_univ _, rfl⟩

theorem CC_CELL_SUBSET_WEDGE (V : Set V3) (ul : List V3) (u0 u1 w0 : V3) (n : ℕ)
    (f : ℕ → V3) (j : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leafRank V [elV ul 0, elV ul 1] w0 n f) (hn : 1 < n)
    (he : ({u0, u1} : Set V3) = {elV ul 0, elV ul 1})
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) :
    ccCell V [u0, u1, f j] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f j) (f (j + 1)) ∨
      ccCell V [u0, u1, f j] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f (j + (n - 1))) (f j) := by
  have hn0 : n ≠ 0 := by omega
  have feq : ∀ a b, a % n = b % n → f a = f b := fun a b hab => by
    rw [← p25_f_mod hr.2.1 a, ← p25_f_mod hr.2.1 b, hab]
  set i := j % n
  have hi : i < n := Nat.mod_lt j (by omega)
  rw [feq j i (Nat.mod_mod j n).symm,
    feq (j + 1) (i + 1) (by simp only [i, Nat.add_mod, Nat.mod_mod]),
    feq (j + (n - 1)) (i + (n - 1)) (by simp only [i, Nat.add_mod, Nat.mod_mod])]
  have core : ∀ b b' : V3, leaf V [b, b', f i] → ({b, b'} : Set V3) = {elV ul 0, elV ul 1} →
      ccCell V [b, b', f i] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) ∨
        ccCell V [b, b', f i] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f (i + (n - 1))) (f i) :=
    fun b b' hlL hbset => by
      have hel := EL_CC_UH (V := V) (ul := [b, b', f i]) hp hs hlL
      have hstem : ({elV ul 0, elV ul 1} : Set V3) ∈ edgeX V (ccCell V [b, b', f i]) := by
        have hsE := STEM_EDGEX (V := V) (ul := [b, b', f i]) hp hs hlL
        rw [hel.1, hel.2.1] at hsE; exact hbset ▸ hsE
      obtain ⟨i', hi'', hsub⟩ := MCELL_IN_WEDGE V [elV ul 0, elV ul 1] w0 n f (ccCell V [b, b', f
        i])
        hn hp hs (LEAF_RANK_HAS_SIZE V _ w0 n f hn0 hp hs hr hnc) hnc hr
        (CC_CELL_IN_MCELL_SET hs hp hlL) (CC_CELL_NOT_NULLSET hp hs hlL) hstem
      have hu2 : f i ∈ ccCell V [b, b', f i] := by
        have h2u := U2_IN_CC_CELL (V := V) (ul := [b, b', f i]) hp hs hlL
        rwa [hel.2.2] at h2u
      rcases S_LEAF_IN_WEDGE_GE V [elV ul 0, elV ul 1] (f i) w0 n f i' i hp hs hr
          (s_leaf_leaf V _ _ (LEAF_RANK_S_LEAF V _ w0 n f i hr)) hnc hn rfl hi (hsub hu2) with hc |
            hc
      · left
        have hem := (LEAF_RANK_AZIM_INJ V [elV ul 0, elV ul 1] w0 n f i i' hs hp hn0 hnc hr).1
          (by rw [hc]; exact azim_self _ _ _)
        rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi''] at hem
        exact hem ▸ hsub
      · right
        have hem := (LEAF_RANK_AZIM_INJ V [elV ul 0, elV ul 1] w0 n f i (i' + 1) hs hp hn0 hnc hr).1
          (by rw [hc]; exact azim_self _ _ _)
        have hmod2 : i' % n = (i + (n - 1)) % n := by
          rcases Nat.lt_or_ge (i' + 1) n with hlt | _
          · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hlt] at hem
            rw [hem, show i' + 1 + (n - 1) = i' + n by omega, Nat.add_mod_right]
          · have hi1 : i' + 1 = n := by omega
            rw [Nat.mod_eq_of_lt hi, hi1, Nat.mod_self] at hem
            rw [hem, Nat.zero_add, show i' = n - 1 by omega]
        rw [← hc] at hsub; exact feq (i + (n - 1)) i' hmod2.symm ▸ hsub
  have hlA := s_leaf_leaf V [elV ul 0, elV ul 1] (f i) (LEAF_RANK_S_LEAF V _ w0 n f i hr)
  rcases Set.pair_eq_pair_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact core _ _ hlA rfl
  · exact core _ _ (ZASUVOR hp hs hlA).1 (Set.pair_comm _ _)

theorem WEDGE_UNIQUE_CC_CELL (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i j : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leafRank V [elV ul 0, elV ul 1] w0 n f) (hn : 1 < n)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) :
    ¬ (ccCell V [elV ul 0, elV ul 1, f j] ⊆
          wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) ∧
        ccCell V [elV ul 1, elV ul 0, f j] ⊆
          wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) := by
  rintro ⟨hA, hB⟩
  have h01 : elV ul 0 ≠ elV ul 1 := fun h => hnc (collinear3_of_eq h.symm)
  have core : ∀ u0 u1 : V3, ({u0, u1} : Set V3) = {elV ul 0, elV ul 1} →
      leaf V [u0, u1, f j] → ccKe V [u0, u1, f j] = 4 →
      ccCell V [u0, u1, f j] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) →
      ccCell V [u1, u0, f j] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) → False :=
    fun u0 u1 hpair hlf hke4 hsub1 hsub2 => by
      have hu01 : u0 ≠ u1 := fun h => by
        subst h
        rcases Set.pair_eq_pair_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h01 (h1.symm.trans h2)
        · exact h01 (h2.symm.trans h1)
      have hleafB := (ZASUVOR hp hs hlf).1
      obtain ⟨e0, e1, e2⟩ := EL_CC_UH (V := V) (ul := [u0, u1, f j]) hp hs hlf
      have hbaruh : barV V 3 (ccUh V [u0, u1, f j]) :=
        (Classical.choose_spec (cc_uh_exists V [u0, u1, f j]) hp hs hlf).1
      have hccA : ccCell V [u0, u1, f j] = mcell4 V (ccUh V [u0, u1, f j]) := by
        change mcell (ccKe V [u0, u1, f j]) V _ = _
        simp [hke4, mcell]
      have hnn : ¬ nullSet (mcell4 V (ccUh V [u0, u1, f j])) :=
        hccA ▸ CC_CELL_NOT_NULLSET hp hs hlf
      have hstemE : ({u0, u1} : Set V3) ∈ edgeX V (mcell4 V (ccUh V [u0, u1, f j])) := by
        have hsE := STEM_EDGEX (V := V) (ul := [u0, u1, f j]) hp hs hlf
        rw [hccA, e0, e1] at hsE; exact hsE
      obtain ⟨vl, hbv, he0, he1, heq4⟩ := MCELL4_EDGE_FIRST hs hp hbaruh (hpair ▸ hstemE)
      have c0 : elV vl 0 = elV ul 0 := he0.symm; have c1 : elV vl 1 = elV ul 1 := he1.symm
      have hEv : ({elV vl 0, elV vl 1} : Set V3) ∈ edgeX V (ccCell V [u1, u0, f j]) := by
        have hEB := STEM_EDGEX (V := V) (ul := [u1, u0, f j]) hp hs hleafB
        obtain ⟨f0, f1, -⟩ := EL_CC_UH (V := V) (ul := [u1, u0, f j]) hp hs hleafB
        rw [f0, f1] at hEB
        rwa [c0, c1, ← hpair, Set.pair_comm]
      have hBW := MCELL4_FULL_WEDGE V (ccCell V [u1, u0, f j]) vl w0 n f i hp hs
        (by rw [c0, c1]; exact hr) hbv (by rw [c0, c1]; exact hnc) hn (heq4 ▸ hnn)
        (CC_CELL_IN_MCELL_SET hs hp hleafB) (by rw [c0, c1]; exact hsub2) hEv
        (by rw [c0, c1, ← heq4, ← hccA]; exact hsub1)
      have hfue := FUEIMOV_4 hs hp hlf hleafB (hccA.trans (heq4.trans hBW.symm))
        (ZASUVOR hp hs hlf).2 hke4 (fun h => hu01 (List.cons.inj h).1)
      have hB2 := EL_CC_UH (V := V) (ul := [u1, u0, f j]) hp hs hleafB
      rw [hfue] at hB2
      have hcard := CC_CELL_EXTREME_CARD (pp := (ccUh V [u0, u1, f j]).getD 3 0) hp hs hlf
        (by simp [hke4])
      have hdist := CARD4_ALL_DISTINCT hcard
      have h2c : (ccUh V [u0, u1, f j]).getD 2 0 = f j := by simpa using e2
      have h3c : (ccUh V [u0, u1, f j]).getD 3 0 = f j := by simpa using hB2.2.2
      exact hdist.2.2.2.2.2 (h2c.trans h3c.symm)
  have hmem := LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f j hr
  have hlA := s_leaf_leaf V [elV ul 0, elV ul 1] (f j) hmem
  rw [S_LEAF_SET, Set.mem_ofPred_eq] at hmem
  rcases hmem.2 with hd | hd
  · exact core (elV ul 0) (elV ul 1) rfl hlA hd hA hB
  · exact core (elV ul 1) (elV ul 0) (Set.pair_comm _ _) (ZASUVOR hp hs hlA).1 hd hB hA

theorem p25h4_collinear3_zero_sub {x a b : V3} :
    Collinear3 x a b ↔ Collinear3 0 (a - x) (b - x) := by
  by_cases ha : a = x
  · subst ha; simp only [sub_self]; exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq
    rfl⟩
  · rw [collinear3_iff_smul ha, collinear3_iff_smul (sub_ne_zero.mpr ha)]; simp only [sub_zero]

end Kepler.Text
end
